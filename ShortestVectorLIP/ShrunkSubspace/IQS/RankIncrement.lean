import ShortestVectorLIP.ShrunkSubspace.IQS.LinAlgF
import ShortestVectorLIP.ShrunkSubspace.IQS.PathExtraction
import ShortestVectorLIP.ShrunkSubspace.IQS.Pencil
import ShortestVectorLIP.ShrunkSubspace.IQS.BlowUpIndex

/-!
# The rank-increment step ([IQS18] Thm. 5.1, first part; [IQS17] Algorithm 2, lines 1–25)

Input: a family `A : ι → Matrix m n K` spanning `𝒜`, a matrix `A₀ ∈ 𝒜`, a blow-up size `d'` and a list `S` of scalars.
Output (`incrementRank`, computable given a `MaxMinorFinder`):

* `certificate gens` if the second Wong sequence of `(A₀, 𝒜)` stays in `im A₀` (lines 1–8); then `gens` spans
  `A₀⁻¹ W∞`, the smallest shrunk subspace of `𝒜` ([FSG23] Lemma 6.3, `isSmallestShrunk_comap_wongLimit`);
* `increment B` otherwise, with `B ∈ 𝒜^{d'}` of rank `> d' rk A₀` (lines 9–25 without the final rounding, line 26,
  which is the constructive regularity lemma, stage S3.7);
* `failure` only if a hypothesis fails: the Wong path is longer than `d'`, or `S` is too small.

The steps:

1. `wongGens`: spanning lists of `W_k` ([IKQS15] proof of Lemma 10: preimages via the pseudo-inverse of a maximal
   minor plus kernel vectors), reduced to bases; `searchNat` finds the first `ℓ ≤ rk A₀ + 1` with `W_ℓ ⊄ im A₀`
   ([IQS17] lines 1–6). If there is none, the sequence has stabilized inside `im A₀`
   (`wongLimit_eq_wong_of_le_range`), so the certificate holds (lines 7–8).
2. `backwardSelect`: line 9, choosing `C_ℓ, …, C₁` among the family members backwards (`PathExtraction`).
3. `pathPencil`: `C' = Σ_t C_t ⊗ Z_t` with `Z_t = E_{t+1, t}` (cyclically, lines 13–20), `A' = A₀ ⊗ I_{d'}` (line 19).
4. Line 21–22: if `rk C' > d' rk A₀`, return `C'`; otherwise lines 24–25: `findLambda` searches `λ ∈ S` with
   `rk (A' + λ C') > d' rk A₀`.

Lines 10–12 (the vectors `v_i`) do not influence the output; they are used in the proof that some `λ ∈ S` works:
`exists_path_vectors` builds them (`PathExtraction.forward_base`, `forward_step`), `v_t ⊗ e_t` is a Wong path of the
pencil leaving `im A'`, and the pencil lemma (`Pencil.findLambda_spec`, replacing [IQS18] Fact 1.4) applies.

Main results: `incrementRank_certificate`, `incrementRank_increment`, `incrementRank_ne_failure`,
`exists_incrementRank_eq_certificate_iff`. For blow-ups `𝒜 = ℬ^{d}` with `rk A₀ = r d` and `d' = r + 1`
(`incrementRank_blowup`): the Wong path has length `ℓ ≤ r + 1` because the dimensions of the Wong members are multiples
of `d` ([IQS17] p. 18, "Line 3"; `exit_index_mul_le`), and the output lies in `(ℬ^{d})^{d'} ≅ ℬ^{dd'}`.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module
open scoped Kronecker

/-! ### Spans of lists -/

section ListSpan

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem listSpan_append (l₁ l₂ : List V) :
    Submodule.span K {v | v ∈ l₁ ++ l₂} = Submodule.span K {v | v ∈ l₁} ⊔ Submodule.span K {v | v ∈ l₂} := by
  rw [← Submodule.span_union]
  congr 1
  ext v
  simp [List.mem_append]

omit [AddCommGroup V] [AddCommGroup W] in
theorem setOf_mem_list_map (g : V → W) (l : List V) : {w | w ∈ l.map g} = g '' {v | v ∈ l} := by
  ext w
  simp [List.mem_map]

theorem listSpan_map (f : V →ₗ[K] W) (l : List V) :
    Submodule.span K {w | w ∈ l.map f} = (Submodule.span K {v | v ∈ l}).map f := by
  rw [Submodule.map_span, setOf_mem_list_map]

theorem listSpan_flatMap_toList {ι : Type*} [FinEnum ι] (f : ι → List V) :
    Submodule.span K {v | v ∈ (FinEnum.toList ι).flatMap f} = ⨆ i, Submodule.span K {v | v ∈ f i} := by
  rw [← Submodule.span_iUnion]
  congr 1
  ext v
  simp [List.mem_flatMap, FinEnum.mem_toList]

end ListSpan

/-! ### Stabilization inside the image -/

section Stabilization

variable {K : Type*} [Field K] {ι m n : Type*} [Fintype m] [Fintype n] {A₀ : Matrix m n K} {A : ι → Matrix m n K}

/-- If `W_k ⊆ im A₀` for `k ≤ rk A₀ + 1`, two consecutive members among `W₀, …, W_{rk A₀ + 1}` agree. -/
theorem exists_wong_succ_eq_of_le_range
    (h : ∀ k, k ≤ A₀.rank + 1 → wong A₀ A k ≤ LinearMap.range A₀.mulVecLin) :
    ∃ j ≤ A₀.rank, wong A₀ A (j + 1) = wong A₀ A j := by
  by_contra hcon'
  have hcon : ∀ j ≤ A₀.rank, wong A₀ A (j + 1) ≠ wong A₀ A j := fun j hj e => hcon' ⟨j, hj, e⟩
  have key : ∀ j ≤ A₀.rank + 1, j ≤ finrank K (wong A₀ A j) := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro hj
      have hlt : wong A₀ A j < wong A₀ A (j + 1) :=
        lt_of_le_of_ne (wong_le_wong_succ A₀ A j) (hcon j (by omega)).symm
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      have h2 := ih (by omega)
      omega
  have h1 := key (A₀.rank + 1) le_rfl
  have h2 := Submodule.finrank_mono (h (A₀.rank + 1) le_rfl)
  change _ ≤ A₀.rank at h2
  omega

/-- **Stabilization inside the image** ([IQS17] Algorithm 2, lines 3 and 7): if `W_k ⊆ im A₀` for
`k ≤ rk A₀ + 1`, then `W∞ = W_{rk A₀ + 1}`; in particular the Wong certificate holds. -/
theorem wongLimit_eq_wong_of_le_range
    (h : ∀ k, k ≤ A₀.rank + 1 → wong A₀ A k ≤ LinearMap.range A₀.mulVecLin) :
    wongLimit A₀ A = wong A₀ A (A₀.rank + 1) := by
  obtain ⟨j, hj, he⟩ := exists_wong_succ_eq_of_le_range h
  refine le_antisymm (iSup_le fun l => ?_) (wong_le_wongLimit _)
  calc wong A₀ A l ≤ wong A₀ A (l + (A₀.rank + 1)) := wong_mono (Nat.le_add_right _ _)
    _ = wong A₀ A j := wong_eq_of_wong_succ_eq he (by omega)
    _ = wong A₀ A (A₀.rank + 1) := (wong_eq_of_wong_succ_eq he (by omega)).symm

/-- **The length of the Wong path** ([IQS17] p. 18, "Line 3"): if `d` divides the dimension of every `W_j`,
`W_j ⊆ im A₀` for `j < ℓ` and `W_ℓ ⊄ im A₀`, then `(ℓ − 1) d ≤ rk A₀`. -/
theorem exit_index_mul_le {d : ℕ} (hdvd : ∀ j, d ∣ finrank K (wong A₀ A j)) {ℓ : ℕ}
    (hW : ∀ j, j < ℓ → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin)
    (hℓ : ¬ wong A₀ A ℓ ≤ LinearMap.range A₀.mulVecLin) : (ℓ - 1) * d ≤ A₀.rank := by
  have hne : ∀ j, j < ℓ → wong A₀ A (j + 1) ≠ wong A₀ A j := by
    intro j hj he
    apply hℓ
    rw [wong_eq_of_wong_succ_eq he (by omega : j ≤ ℓ)]
    exact hW j hj
  have key : ∀ j, j < ℓ → j * d ≤ finrank K (wong A₀ A j) := by
    intro j
    induction j with
    | zero => exact fun _ => by simp
    | succ j ih =>
      intro hj
      have hlt : wong A₀ A j < wong A₀ A (j + 1) :=
        lt_of_le_of_ne (wong_le_wong_succ A₀ A j) (hne j (by omega)).symm
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      have h2 := ih (by omega)
      obtain ⟨a, ha⟩ := hdvd j
      obtain ⟨b, hb⟩ := hdvd (j + 1)
      rw [ha] at h1 h2
      rw [hb] at h1 ⊢
      have hab : a < b := Nat.lt_of_mul_lt_mul_left h1
      nlinarith
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · simp
  · have h1 := key (ℓ - 1) (by omega)
    have h2 := Submodule.finrank_mono (hW (ℓ - 1) (by omega))
    change _ ≤ A₀.rank at h2
    omega

end Stabilization

/-! ### The vectors `v₁, …, v_ℓ` (lines 10–12) -/

section PathVectors

variable {K : Type*} [Field K] {ι m n : Type*} [Fintype m] [Fintype n] {A₀ : Matrix m n K} {A : ι → Matrix m n K}

omit [Fintype m] [Fintype n] in
theorem getD_map_family_eq {l : List ι} {t : ℕ} (h : t < l.length) : (l.map A).getD t 0 = A l[t] := by
  simp [List.getD_eq_getElem?_getD, h]

omit [Fintype m] in
/-- **[IQS17] Algorithm 2, lines 10–12**: from a list `cs` of `ℓ ≥ 1` family indices with `pathMap cs 0 ⊄ im A₀`
(line 9), when `W_j ⊆ im A₀` for `j < ℓ`, there are vectors `v_t` with `A₀ v₀ = 0`, `A₀ v_{t+1} = C_t v_t` and
`C_{ℓ−1} v_{ℓ−1} ∉ im A₀`, where `C_t = A cs[t]`. -/
theorem exists_path_vectors {ℓ : ℕ} (hW : ∀ j, j < ℓ → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin) (cs : List ι)
    (hlen : cs.length = ℓ) (hℓ : 0 < ℓ) (hcs : ¬ pathMap A₀ A cs ⊥ ≤ LinearMap.range A₀.mulVecLin) :
    ∃ v : ℕ → n → K, A₀ *ᵥ v 0 = 0 ∧
      (∀ t, t + 1 < ℓ → A₀ *ᵥ v (t + 1) = (cs.map A).getD t 0 *ᵥ v t) ∧
      (cs.map A).getD (ℓ - 1) 0 *ᵥ v (ℓ - 1) ∉ LinearMap.range A₀.mulVecLin := by
  classical
  set R := LinearMap.range A₀.mulVecLin with hR
  obtain ⟨c₀, rest, rfl⟩ : ∃ c₀ rest, cs = c₀ :: rest := by
    cases cs with
    | nil => simp at hlen; omega
    | cons c rest => exact ⟨c, rest, rfl⟩
  simp only [List.length_cons] at hlen
  obtain ⟨j, hj⟩ := forward_base hW c₀ rest hlen hcs (fun x : LinearMap.ker A₀.mulVecLin => (x : n → K))
    (by rw [Subtype.range_coe_subtype]; exact Submodule.span_eq _)
  have hj0 : A₀ *ᵥ (j : n → K) = 0 := LinearMap.mem_ker.mp j.2
  set C : ℕ → Matrix m n K := fun t => ((c₀ :: rest).map A).getD t 0 with hC
  let pre : (m → K) → (n → K) := fun w => if h : w ∈ R then h.choose else 0
  have hpre : ∀ w ∈ R, A₀ *ᵥ pre w = w := by
    intro w hw
    have e : pre w = hw.choose := by simp [pre, hw]
    rw [e]
    exact hw.choose_spec
  let v : ℕ → n → K := fun t => Nat.rec (motive := fun _ => n → K) (j : n → K) (fun t vt => pre (C t *ᵥ vt)) t
  have hv0 : v 0 = j := rfl
  have hvs : ∀ t, v (t + 1) = pre (C t *ᵥ v t) := fun t => rfl
  -- the forward invariant
  have inv : ∀ t, t < ℓ → A₀ *ᵥ v t ∈ wong A₀ A t ∧
      ¬ pathMap A₀ A ((c₀ :: rest).drop (t + 1)) (K ∙ (C t *ᵥ v t)) ≤ R := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [hv0, hj0]
        exact zero_mem _
      · simpa [hC, hv0] using hj
    | succ t ih =>
      intro ht
      obtain ⟨hu, h⟩ := ih (by omega)
      have hlt : t + 1 < (c₀ :: rest).length := by simp; omega
      have hdrop : (c₀ :: rest).drop (t + 1) = (c₀ :: rest)[t + 1] :: (c₀ :: rest).drop (t + 2) :=
        List.drop_eq_getElem_cons hlt
      have hCt : C t = A (c₀ :: rest)[t] := getD_map_family_eq (by omega)
      have hCt1 : C (t + 1) = A (c₀ :: rest)[t + 1] := getD_map_family_eq hlt
      have hmem : C t *ᵥ v t ∈ R := by
        rw [hCt]
        exact hW (t + 1) ht (map_comap_le_wong_succ _ le_rfl ⟨v t, hu, rfl⟩)
      have hu' : A₀ *ᵥ v (t + 1) = A (c₀ :: rest)[t] *ᵥ v t := by
        rw [hvs, hpre _ hmem, hCt]
      rw [hdrop, hCt] at h
      have hk : t + 1 + (((c₀ :: rest).drop (t + 2)).length + 1) = ℓ := by
        simp only [List.length_drop, List.length_cons]
        omega
      obtain ⟨h1, h2⟩ := forward_step hW _ _ _ t hk hu hu' h
      exact ⟨h1, by rwa [hCt1]⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [hv0]
    exact hj0
  · intro t ht
    obtain ⟨hu, _⟩ := inv t (by omega)
    have hlt : t < (c₀ :: rest).length := by simp; omega
    have hCt : C t = A (c₀ :: rest)[t] := getD_map_family_eq hlt
    have hmem : C t *ᵥ v t ∈ R := by
      rw [hCt]
      exact hW (t + 1) ht (map_comap_le_wong_succ _ le_rfl ⟨v t, hu, rfl⟩)
    rw [hvs, hpre _ hmem]
  · obtain ⟨_, h⟩ := inv (ℓ - 1) (by omega)
    rw [show ℓ - 1 + 1 = (c₀ :: rest).length by simp; omega, List.drop_length, pathMap_nil,
      Submodule.span_singleton_le_iff_mem] at h
    exact h

end PathVectors

/-! ### The algorithm -/

section Algorithm

variable {K : Type} [Field K] [DecidableEq K] (F : MaxMinorFinder K) {ι m n : Type} [Fintype m] [Fintype n]
  [FinEnum m] [FinEnum n] [DecidableEq m] [DecidableEq n] [FinEnum ι] (A₀ : Matrix m n K) (A : ι → Matrix m n K)

/-- Spanning lists of the second Wong sequence ([IKQS15] proof of Lemma 10; [IQS17] Algorithm 2, line 5): `W_{k+1}` is
spanned by the vectors `A_i v`, `v` running over preimages of the spanning vectors of `W_k` and over spanning vectors
of `ker A₀`. Each list is reduced to a basis. -/
def wongGens : ℕ → List (m → K)
  | 0 => []
  | k + 1 => F.basisList ((FinEnum.toList ι).flatMap fun i =>
      ((wongGens k).map (F.pre A₀) ++ F.kerList A₀).map fun v => A i *ᵥ v)

/-- Spanning lists of `pathMap cs (span L) = C_last A₀⁻¹ ⋯ C_first A₀⁻¹ (span L)`. -/
def pathMapGens : List ι → List (m → K) → List (m → K)
  | [], L => L
  | c :: cs, L => pathMapGens cs ((L.map (F.pre A₀) ++ F.kerList A₀).map fun v => A c *ᵥ v)

/-- **[IQS17] Algorithm 2, line 9**: choose `C_ℓ, …, C₁` backwards among the family members. `backwardSelect i cs`
prepends `i` indices to the suffix `cs`, each time the first index `y` (in the enumeration of `ι`) with
`pathMap (y :: cs) W_{i−1} ⊄ im A₀`. -/
def backwardSelect : ℕ → List ι → Option (List ι)
  | 0, cs => some cs
  | i + 1, cs =>
    match (FinEnum.toList ι).find?
        (fun y => !F.spanInRange A₀ (pathMapGens F A₀ A (y :: cs) (wongGens F A₀ A i))) with
    | some y => backwardSelect i (y :: cs)
    | none => none

omit [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] [DecidableEq m] [DecidableEq n] [FinEnum ι] in
/-- The cyclic successor `t ↦ t + 1` in `Fin d'`, with `d' − 1 ↦ 0` ([IQS17] Algorithm 2, lines 15–18). -/
def nextIdx {d' : ℕ} (t : Fin d') : Fin d' := if h : t.val + 1 < d' then ⟨t.val + 1, h⟩ else ⟨0, by omega⟩

omit [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] [DecidableEq m] [DecidableEq n] [FinEnum ι] in
/-- The matrix `C' = Σ_t C_t ⊗ Z_t` of [IQS17] Algorithm 2, line 20 ([IQS18] p. 14, `B̂`), with
`Z_t = E_{next(t), t}` and `C_t = A cs[t]` (`C_t = 0` for `t ≥ |cs|`). -/
def pathPencil (cs : List ι) (d' : ℕ) : Matrix (m × Fin d') (n × Fin d') K :=
  ∑ t : Fin d', (cs.map A).getD t.val 0 ⊗ₖ Matrix.single (nextIdx t) t (1 : K)

/-- The result of the rank-increment step. -/
inductive IncrementResult (K : Type) (m n : Type) (d' : ℕ) where
  /-- The Wong certificate holds; the list spans `A₀⁻¹ W∞`. -/
  | certificate (gens : List (n → K))
  /-- A matrix of the blow-up `𝒜^{d'}` of rank `> d' rk A₀`. -/
  | increment (B : Matrix (m × Fin d') (n × Fin d') K)
  /-- A hypothesis failed (path longer than `d'`, or `S` too small). -/
  | failure

/-- [IQS17] Algorithm 2, lines 19–25, from the matrices `C_t = A cs[t]` of line 9: `C'` if `rk C' > d' rk A₀`
(lines 21–22), otherwise `A' + λ C'` for the first `λ ∈ S` with `rk (A' + λ C') > d' rk A₀` (lines 24–25), where
`A' = A₀ ⊗ I_{d'}`. -/
def incrementFromPath (cs : List ι) (d' : ℕ) (S : List K) : IncrementResult K m n d' :=
  if d' * F.rk A₀ < F.rk (pathPencil A cs d') then .increment (pathPencil A cs d')
  else
    match findLambda F.rk (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') K)) (pathPencil A cs d') (d' * F.rk A₀) S with
    | some c => .increment (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') K) + c • pathPencil A cs d')
    | none => .failure

/-- [IQS17] Algorithm 2, lines 9–25, once the first index `ℓ` with `W_ℓ ⊄ im A₀` is known. -/
def incrementFromExit (ℓ d' : ℕ) (S : List K) : IncrementResult K m n d' :=
  if ℓ ≤ d' then
    match backwardSelect F A₀ A ℓ [] with
    | some cs => incrementFromPath F A₀ A cs d' S
    | none => .failure
  else .failure

/-- The test of [IQS17] Algorithm 2, line 3: `W_k ⊄ im A₀`. -/
def wongExitTest (k : ℕ) : Bool := !F.spanInRange A₀ (wongGens F A₀ A k)

/-- **The rank-increment step** ([IQS18] Thm. 5.1, first part; [IQS17] Algorithm 2, lines 1–25). -/
def incrementRank (d' : ℕ) (S : List K) : IncrementResult K m n d' :=
  match searchNat (wongExitTest F A₀ A) 0 (F.rk A₀ + 1) with
  | none => .certificate ((wongGens F A₀ A (F.rk A₀ + 1)).map (F.pre A₀) ++ F.kerList A₀)
  | some ℓ => incrementFromExit F A₀ A ℓ d' S

/-! #### Correctness of the pieces -/

omit [DecidableEq K] in
/-- `wongGens k` spans `W_k`, as long as `W_j ⊆ im A₀` for `j < k`. -/
theorem span_wongGens : ∀ (k : ℕ), (∀ j, j < k → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin) →
    Submodule.span K {v | v ∈ wongGens F A₀ A k} = wong A₀ A k
  | 0, _ => by simp [wongGens]
  | k + 1, hk => by
    have ih := span_wongGens k fun j hj => hk j (by omega)
    have hpre : ∀ w ∈ {v | v ∈ wongGens F A₀ A k}, A₀.mulVecLin (F.pre A₀ w) = w := fun w hw =>
      F.mulVec_pre (hk k (by omega) (ih ▸ Submodule.subset_span hw))
    rw [wongGens, F.span_basisList, listSpan_flatMap_toList, wong_succ, matImage, ← ih]
    refine iSup_congr fun i => ?_
    change Submodule.span K {w | w ∈ List.map (A i).mulVecLin _} = _
    rw [listSpan_map, listSpan_append, setOf_mem_list_map, F.span_kerList,
      comap_span_eq_span_image_sup_ker _ _ _ hpre]

omit [DecidableEq K] [FinEnum ι] in
/-- `pathMapGens cs L` spans `pathMap cs (span L)` when `span L ⊆ W_k` and `W_j ⊆ im A₀` for `j < k + |cs|`. -/
theorem span_pathMapGens : ∀ (cs : List ι) {k : ℕ} (L : List (m → K)),
    Submodule.span K {v | v ∈ L} ≤ wong A₀ A k →
    (∀ j, j < k + cs.length → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin) →
    Submodule.span K {v | v ∈ pathMapGens F A₀ A cs L} = pathMap A₀ A cs (Submodule.span K {v | v ∈ L})
  | [], _, _, _, _ => rfl
  | c :: cs, k, L, hL, hW => by
    have hk : wong A₀ A k ≤ LinearMap.range A₀.mulVecLin := hW k (by simp)
    have hpre : ∀ w ∈ {v | v ∈ L}, A₀.mulVecLin (F.pre A₀ w) = w := fun w hw =>
      F.mulVec_pre (hk (hL (Submodule.subset_span hw)))
    have e : Submodule.span K {v | v ∈ (L.map (F.pre A₀) ++ F.kerList A₀).map fun v => A c *ᵥ v} =
        ((Submodule.span K {v | v ∈ L}).comap A₀.mulVecLin).map (A c).mulVecLin := by
      change Submodule.span K {w | w ∈ List.map (A c).mulVecLin _} = _
      rw [listSpan_map, listSpan_append, setOf_mem_list_map, F.span_kerList,
        comap_span_eq_span_image_sup_ker _ _ _ hpre]
    rw [pathMapGens, pathMap_cons, span_pathMapGens cs _ (e.le.trans (map_comap_le_wong_succ c hL))
      (fun j hj => hW j (by simp only [List.length_cons]; omega)), e]

/-- **Line 9 is never stuck**: started with `i + |cs| = ℓ` and `pathMap cs W_i ⊄ im A₀`, `backwardSelect` returns a
list of length `ℓ` with `pathMap cs' 0 ⊄ im A₀`. -/
theorem backwardSelect_spec {ℓ : ℕ} (hW : ∀ j, j < ℓ → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin) :
    ∀ (i : ℕ) (cs : List ι), i + cs.length = ℓ →
      ¬ pathMap A₀ A cs (wong A₀ A i) ≤ LinearMap.range A₀.mulVecLin →
      ∃ cs', backwardSelect F A₀ A i cs = some cs' ∧ cs'.length = ℓ ∧
        ¬ pathMap A₀ A cs' ⊥ ≤ LinearMap.range A₀.mulVecLin
  | 0, cs, hlen, h => ⟨cs, rfl, by omega, by simpa using h⟩
  | i + 1, cs, hlen, h => by
    have htest : ∀ y, (!F.spanInRange A₀ (pathMapGens F A₀ A (y :: cs) (wongGens F A₀ A i))) = true ↔
        ¬ pathMap A₀ A (y :: cs) (wong A₀ A i) ≤ LinearMap.range A₀.mulVecLin := by
      intro y
      have hg := span_wongGens F A₀ A i fun j hj => hW j (by omega)
      rw [Bool.not_eq_true', ← Bool.not_eq_true, F.spanInRange_iff,
        span_pathMapGens F A₀ A (y :: cs) _ hg.le (fun j hj => hW j (by simp only [List.length_cons] at hj; omega)),
        hg]
    obtain ⟨y, hy⟩ := backward_step hW cs i (by omega) h
    cases hfind : (FinEnum.toList ι).find?
        (fun y => !F.spanInRange A₀ (pathMapGens F A₀ A (y :: cs) (wongGens F A₀ A i))) with
    | none =>
      rw [List.find?_eq_none] at hfind
      exact absurd ((htest y).2 hy) (by simpa using hfind y (FinEnum.mem_toList y))
    | some y' =>
      have hy'0 := List.find?_some hfind
      have hy' := (htest y').1 hy'0
      obtain ⟨cs', h1, h2, h3⟩ := backwardSelect_spec hW i (y' :: cs) (by simp only [List.length_cons]; omega) hy'
      refine ⟨cs', ?_, h2, h3⟩
      rw [backwardSelect, hfind]
      exact h1

omit [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] [DecidableEq m] [DecidableEq n] [FinEnum ι] [DecidableEq K] in
/-- `C'(v ⊗ e_t) = (C_t v) ⊗ e_{next(t)}`. -/
theorem pathPencil_mulVec_tensorWith [Fintype n] (cs : List ι) {d' : ℕ} (t : Fin d') (v : n → K) :
    pathPencil A cs d' *ᵥ tensorWith t v = tensorWith (nextIdx t) ((cs.map A).getD t.val 0 *ᵥ v) := by
  rw [pathPencil, Matrix.sum_mulVec]
  simp [kronecker_single_mulVec_tensorWith]

omit [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] [DecidableEq m] [DecidableEq n] [FinEnum ι] [DecidableEq K] in
/-- `C' ∈ 𝒜^{d'}`. -/
theorem pathPencil_mem_span (cs : List ι) (d' : ℕ) :
    pathPencil A cs d' ∈ Submodule.span K (Set.range (blowup A d')) := by
  refine Submodule.sum_mem _ fun t _ => kronecker_mem_span_blowup ?_ _
  rw [List.getD_eq_getElem?_getD]
  cases h : (cs.map A)[t.val]? with
  | none => exact zero_mem _
  | some B =>
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    exact Submodule.subset_span ⟨i, rfl⟩

/-! #### Correctness of the algorithm -/

/-- If the search for an exit index fails, all Wong members up to `rk A₀ + 1` lie in `im A₀`. -/
theorem wong_le_range_of_searchNat_eq_none (h : searchNat (wongExitTest F A₀ A) 0 (F.rk A₀ + 1) = none) :
    ∀ k, k ≤ A₀.rank + 1 → wong A₀ A k ≤ LinearMap.range A₀.mulVecLin := by
  have hrk := F.rk_eq A₀
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hfalse := searchNat_eq_none h k (Nat.zero_le _) (by omega)
    have hin : F.spanInRange A₀ (wongGens F A₀ A k) = true := by simpa [wongExitTest] using hfalse
    rw [F.spanInRange_iff, span_wongGens F A₀ A k (fun j hj => ih j hj (by omega))] at hin
    exact hin

/-- A successful search returns the first index `ℓ` with `W_ℓ ⊄ im A₀`. -/
theorem exit_of_searchNat_eq_some {ℓ : ℕ} (h : searchNat (wongExitTest F A₀ A) 0 (F.rk A₀ + 1) = some ℓ) :
    (∀ j, j < ℓ → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin) ∧ ¬ wong A₀ A ℓ ≤ LinearMap.range A₀.mulVecLin := by
  obtain ⟨-, -, hℓ, hbefore⟩ := searchNat_eq_some h
  have hW : ∀ j, j < ℓ → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have hin : F.spanInRange A₀ (wongGens F A₀ A j) = true := by
        simpa [wongExitTest] using hbefore j (Nat.zero_le _) hj
      rw [F.spanInRange_iff, span_wongGens F A₀ A j (fun i hi => ih i hi (by omega))] at hin
      exact hin
  refine ⟨hW, fun hle => ?_⟩
  have hout : F.spanInRange A₀ (wongGens F A₀ A ℓ) = true := by
    rw [F.spanInRange_iff, span_wongGens F A₀ A ℓ hW]
    exact hle
  simp [wongExitTest, hout] at hℓ

omit [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] [DecidableEq m] [DecidableEq n] [FinEnum ι] [DecidableEq K] in
theorem nextIdx_of_lt {d' t : ℕ} (h : t + 1 < d') : nextIdx (⟨t, by omega⟩ : Fin d') = ⟨t + 1, h⟩ := by
  simp [nextIdx, h]

omit [DecidableEq m] [DecidableEq n] [FinEnum ι] in
/-- **The pencil step** ([IQS18] p. 14–15; [IQS17] Algorithm 2, lines 13–25): if the list `cs` of `ℓ ≤ d'` family
indices comes from line 9 (`pathMap cs 0 ⊄ im A₀`, with `W_j ⊆ im A₀` for `j < ℓ`) and `S` has more than
`d' rk A₀ + 1` distinct elements, then `incrementFromPath` does not fail. -/
theorem incrementFromPath_ne_failure {ℓ d' : ℕ} (cs : List ι) (S : List K)
    (hW : ∀ j, j < ℓ → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin) (hlen : cs.length = ℓ) (hℓ : 0 < ℓ)
    (hℓd : ℓ ≤ d') (hcs : ¬ pathMap A₀ A cs ⊥ ≤ LinearMap.range A₀.mulVecLin)
    (hS : d' * A₀.rank + 1 < S.toFinset.card) : incrementFromPath F A₀ A cs d' S ≠ .failure := by
  unfold incrementFromPath
  split_ifs with h1
  · exact fun h => by cases h
  obtain ⟨v, hv0, hvs, hvl⟩ := exists_path_vectors hW cs hlen hℓ hcs
  let w : ℕ → (n × Fin d') → K := fun t => if h : t < d' then tensorWith ⟨t, h⟩ (v t) else 0
  have hw : ∀ t (h : t < d'), w t = tensorWith ⟨t, h⟩ (v t) := fun t h => by simp [w, h]
  have hw0 : (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') K)) *ᵥ w 0 = 0 := by
    rw [hw 0 (by omega), kronecker_one_mulVec_tensorWith, hv0, map_zero]
  have hws : ∀ t, t + 1 < ℓ → (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') K)) *ᵥ w (t + 1) = pathPencil A cs d' *ᵥ w t := by
    intro t ht
    rw [hw (t + 1) (by omega), hw t (by omega), kronecker_one_mulVec_tensorWith, pathPencil_mulVec_tensorWith,
      nextIdx_of_lt (by omega), hvs t ht]
  have hwl : pathPencil A cs d' *ᵥ w (ℓ - 1) ∉ LinearMap.range (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') K)).mulVecLin := by
    rw [hw (ℓ - 1) (by omega), pathPencil_mulVec_tensorWith, range_kronecker_one, tensorWith_mem_tensorUp_iff]
    exact hvl
  have hrA' : (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') K)).rank = d' * A₀.rank := rank_kronecker_one A₀ d'
  classical
  obtain ⟨c, hc, -, -⟩ := findLambda_spec F.rk F.rk_eq _ _ w hℓ hw0 hws hwl S (by rw [hrA']; exact hS)
  rw [hrA', ← F.rk_eq A₀] at hc
  rw [hc]
  exact fun h => by cases h

omit [DecidableEq K] [DecidableEq m] [DecidableEq n] [FinEnum ι] in
/-- **Soundness of lines 19–25**: an output of `incrementFromPath` lies in `𝒜^{d'}` and has rank `> d' rk A₀`. -/
theorem incrementFromPath_increment {cs : List ι} {d' : ℕ} {S : List K} {B : Matrix (m × Fin d') (n × Fin d') K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) (h : incrementFromPath F A₀ A cs d' S = .increment B) :
    B ∈ Submodule.span K (Set.range (blowup A d')) ∧ d' * A₀.rank < B.rank := by
  have hrk := F.rk_eq A₀
  unfold incrementFromPath at h
  split_ifs at h with h1
  · cases h
    exact ⟨pathPencil_mem_span A cs d', by rw [← hrk, ← F.rk_eq]; exact h1⟩
  · split at h
    · rename_i c hc
      cases h
      refine ⟨add_mem (kronecker_mem_span_blowup hA₀ 1) (Submodule.smul_mem _ c (pathPencil_mem_span A cs d')), ?_⟩
      have := List.find?_some hc
      simp only [decide_eq_true_eq] at this
      rw [← hrk, ← F.rk_eq]
      exact this
    · cases h

omit [DecidableEq K] [DecidableEq m] [DecidableEq n] [FinEnum ι] in
theorem incrementFromPath_ne_certificate (cs : List ι) (d' : ℕ) (S : List K) (gens : List (n → K)) :
    incrementFromPath F A₀ A cs d' S ≠ .certificate gens := by
  unfold incrementFromPath
  split_ifs
  · exact fun h => by cases h
  · split <;> exact fun h => by cases h

theorem incrementFromExit_ne_certificate (ℓ d' : ℕ) (S : List K) (gens : List (n → K)) :
    incrementFromExit F A₀ A ℓ d' S ≠ .certificate gens := by
  unfold incrementFromExit
  split_ifs
  · split
    · exact incrementFromPath_ne_certificate F A₀ A _ d' S gens
    · exact fun h => by cases h
  · exact fun h => by cases h

/-- **[IQS17] Algorithm 2, lines 7–8; [IQS18] Thm. 5.1, first alternative**: in the certificate case the Wong
certificate `W∞ ⊆ im A₀` holds and the output spans `A₀⁻¹ W∞`, which is then the smallest shrunk subspace of `𝒜`
(`isSmallestShrunk_comap_wongLimit`). -/
theorem incrementRank_certificate {d' : ℕ} {S : List K} {gens : List (n → K)}
    (h : incrementRank F A₀ A d' S = .certificate gens) :
    IsWongCertificate A₀ A ∧ Submodule.span K {v | v ∈ gens} = (wongLimit A₀ A).comap A₀.mulVecLin := by
  unfold incrementRank at h
  split at h
  · rename_i hs
    cases h
    have hrk := F.rk_eq A₀
    have hW := wong_le_range_of_searchNat_eq_none F A₀ A hs
    have hlim := wongLimit_eq_wong_of_le_range hW
    have hg := span_wongGens F A₀ A (F.rk A₀ + 1) (fun j hj => hW j (by omega))
    have hpre : ∀ w ∈ {v | v ∈ wongGens F A₀ A (F.rk A₀ + 1)}, A₀.mulVecLin (F.pre A₀ w) = w := fun w hw =>
      F.mulVec_pre (hW (F.rk A₀ + 1) (by omega) (hg ▸ Submodule.subset_span hw))
    refine ⟨?_, ?_⟩
    · rw [IsWongCertificate, hlim]
      exact hW _ le_rfl
    · rw [listSpan_append, setOf_mem_list_map, F.span_kerList, ← comap_span_eq_span_image_sup_ker _ _ _ hpre, hg,
        hlim, hrk]
  · exact absurd h (incrementFromExit_ne_certificate F A₀ A _ d' S gens)

/-- **[IQS18] Thm. 5.1, second alternative, before rounding** ([IQS17] Algorithm 2, lines 9–25): an output matrix
lies in `𝒜^{d'}` and has rank `> d' rk A₀` ([IQS18] p. 15: "`A' + μB̂` has rank strictly bigger than `rdd'`"). -/
theorem incrementRank_increment {d' : ℕ} {S : List K} {B : Matrix (m × Fin d') (n × Fin d') K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) (h : incrementRank F A₀ A d' S = .increment B) :
    B ∈ Submodule.span K (Set.range (blowup A d')) ∧ d' * A₀.rank < B.rank := by
  unfold incrementRank at h
  split at h
  · cases h
  · unfold incrementFromExit at h
    split_ifs at h
    · split at h
      · exact incrementFromPath_increment F A₀ A hA₀ h
      · cases h

/-- **Completeness**: `incrementRank` does not fail if the Wong path fits in the blow-up size `d'` and `S` has more
than `d' rk A₀ + 1` distinct elements. -/
theorem incrementRank_ne_failure {d' : ℕ} {S : List K} (hS : d' * A₀.rank + 1 < S.toFinset.card)
    (hd' : ∀ ℓ, (∀ j, j < ℓ → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin) →
      ¬ wong A₀ A ℓ ≤ LinearMap.range A₀.mulVecLin → ℓ ≤ d') :
    incrementRank F A₀ A d' S ≠ .failure := by
  unfold incrementRank
  split
  · exact fun h => by cases h
  · rename_i ℓ hs
    obtain ⟨hW, hℓW⟩ := exit_of_searchNat_eq_some F A₀ A hs
    have hℓd := hd' ℓ hW hℓW
    have hℓ : 0 < ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | h
      · simp at hℓW
      · exact h
    obtain ⟨cs, hcs, hlen, hcs'⟩ := backwardSelect_spec F A₀ A hW ℓ [] (by simp) (by simpa using hℓW)
    unfold incrementFromExit
    rw [ite_eq_left hℓd, hcs]
    exact incrementFromPath_ne_failure F A₀ A cs S hW hlen hℓ hℓd hcs' hS

/-- The certificate branch is taken exactly when the Wong certificate holds. -/
theorem exists_incrementRank_eq_certificate_iff {d' : ℕ} {S : List K} :
    (∃ gens, incrementRank F A₀ A d' S = .certificate gens) ↔ IsWongCertificate A₀ A := by
  refine ⟨fun ⟨gens, h⟩ => (incrementRank_certificate F A₀ A h).1, fun hc => ?_⟩
  unfold incrementRank
  split
  · exact ⟨_, rfl⟩
  · rename_i ℓ hs
    exact absurd ((wong_le_wongLimit ℓ).trans hc) (exit_of_searchNat_eq_some F A₀ A hs).2

end Algorithm

/-! ### The blow-up case ([IQS18] Thm. 5.1) -/

section BlowUpCase

variable {K : Type} [Field K] {ι m n : Type} [Fintype m] [Fintype n]

/-- The exit index is at most `rk A₀ + 1` (dimensions of the Wong members strictly increase inside `im A₀`). -/
theorem exit_le_of_rank_lt {A₀ : Matrix m n K} {A : ι → Matrix m n K} {d' : ℕ} (hd' : A₀.rank < d') :
    ∀ ℓ, (∀ j, j < ℓ → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin) →
      ¬ wong A₀ A ℓ ≤ LinearMap.range A₀.mulVecLin → ℓ ≤ d' := by
  intro ℓ hW hℓ
  have := exit_index_mul_le (d := 1) (fun j => one_dvd _) hW hℓ
  omega

/-- **The Wong path in a blow-up has length at most `r + 1`** ([IQS17] p. 18, "Line 3"; [IQS18] p. 14): for
`𝒜 = ℬ^{d}`, `d > 0`, and `rk A₀ ≤ r d`, the exit index is at most `r + 1`, because the dimensions of the Wong
members are multiples of `d` (`dvd_finrank_wong_blowup`). -/
theorem exit_le_of_blowup {κ m₀ n₀ : Type} [Fintype m₀] [Fintype n₀] (B : κ → Matrix m₀ n₀ K) {d r d' : ℕ}
    (hd : 0 < d) {A₀ : Matrix (m₀ × Fin d) (n₀ × Fin d) K} (hr : A₀.rank ≤ r * d) (hd' : r + 1 ≤ d') :
    ∀ ℓ, (∀ j, j < ℓ → wong A₀ (blowup B d) j ≤ LinearMap.range A₀.mulVecLin) →
      ¬ wong A₀ (blowup B d) ℓ ≤ LinearMap.range A₀.mulVecLin → ℓ ≤ d' := by
  intro ℓ hW hℓ
  have h := exit_index_mul_le (fun j => dvd_finrank_wong_blowup B A₀ j) hW hℓ
  have : ℓ - 1 ≤ r := Nat.le_of_mul_le_mul_right (h.trans hr) hd
  omega

variable [DecidableEq K] (F : MaxMinorFinder K) {κ m₀ n₀ : Type} [Fintype m₀] [Fintype n₀] [FinEnum m₀] [FinEnum n₀]
  [DecidableEq m₀] [DecidableEq n₀] [FinEnum κ]

/-- **[IQS18] Thm. 5.1, first part** (before the rounding of [IQS18] Lemma 4.1; [IQS17] Thm. 5.10 and Algorithm 2,
lines 1–25). Let `ℬ = ⟨B_k⟩`, `𝒜 = ℬ^{d}` with `d > 0`, `A₀ ∈ 𝒜` of rank `r d`, `d' = r + 1`, and let `S` have more than
`(r + 1) r d + 1` distinct elements ([IQS18]: `rdd' + 2` scalars). Then `incrementRank` does not fail, and

* in the certificate case its output spans the smallest shrunk subspace `U` of `𝒜`, of shrinkage `(n − r) d`, whose
  slice is the smallest shrunk subspace of `ℬ`, of shrinkage `n − r` ([IQS17] Prop. 5.2; [FSG23] Lemmas 6.3, 6.6);
* in the other case its output, reindexed by `(𝒜^{d})^{d'} ≅ ℬ^{dd'}`, lies in `ℬ^{d(r+1)}` and has rank
  `> r d (r + 1)`.
-/
theorem incrementRank_blowup (B : κ → Matrix m₀ n₀ K) {d r : ℕ} (hd : 0 < d)
    {A₀ : Matrix (m₀ × Fin d) (n₀ × Fin d) K} (hA₀ : A₀ ∈ Submodule.span K (Set.range (blowup B d)))
    (hr : A₀.rank = r * d) {S : List K} (hS : (r + 1) * (r * d) + 1 < S.toFinset.card) :
    incrementRank F A₀ (blowup B d) (r + 1) S ≠ .failure ∧
    (∀ gens, incrementRank F A₀ (blowup B d) (r + 1) S = .certificate gens →
      IsSmallestShrunk (blowup B d) (Submodule.span K {v | v ∈ gens}) ∧
      shrinkage (blowup B d) (Submodule.span K {v | v ∈ gens}) = ((Fintype.card n₀ : ℤ) - r) * d ∧
      IsSmallestShrunk B (slice (Submodule.span K {v | v ∈ gens})) ∧
      shrinkage B (slice (Submodule.span K {v | v ∈ gens})) = (Fintype.card n₀ : ℤ) - r) ∧
    (∀ B', incrementRank F A₀ (blowup B d) (r + 1) S = .increment B' →
      Matrix.reindex (blowupAssoc m₀ d (r + 1)) (blowupAssoc n₀ d (r + 1)) B' ∈
        Submodule.span K (Set.range (blowup B (d * (r + 1)))) ∧
      r * d * (r + 1) < (Matrix.reindex (blowupAssoc m₀ d (r + 1)) (blowupAssoc n₀ d (r + 1)) B').rank) := by
  refine ⟨incrementRank_ne_failure F A₀ (blowup B d) (by rw [hr]; exact hS)
    (exit_le_of_blowup B hd hr.le le_rfl), fun gens h => ?_, fun B' h => ?_⟩
  · obtain ⟨hc, hspan⟩ := incrementRank_certificate F A₀ (blowup B d) h
    rw [hspan]
    have hsm := isSmallestShrunk_comap_wongLimit hA₀ hc
    have hker : (finrank K (LinearMap.ker A₀.mulVecLin) : ℤ) = ((Fintype.card n₀ : ℤ) - r) * d := by
      have h1 := LinearMap.finrank_range_add_finrank_ker A₀.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h1
      change A₀.rank + _ = _ at h1
      rw [hr] at h1
      have h2 : (finrank K (LinearMap.ker A₀.mulVecLin) : ℤ) = (Fintype.card n₀ * d : ℕ) - (r * d : ℕ) := by omega
      rw [h2]
      push_cast
      ring
    have hshr := (shrinkage_comap_wongLimit_of_isWongCertificate hc).trans hker
    have hsl := hsm.of_blowup hd
    refine ⟨hsm, hshr, hsl, ?_⟩
    have e := shrinkage_blowup_tensorUp B (slice ((wongLimit A₀ (blowup B d)).comap A₀.mulVecLin)) d
    rw [← hsm.eq_tensorUp_slice, hshr] at e
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    have e' : (d : ℤ) * ((Fintype.card n₀ : ℤ) - r) =
        d * shrinkage B (slice ((wongLimit A₀ (blowup B d)).comap A₀.mulVecLin)) := by
      rw [← e]
      ring
    exact (mul_left_cancel₀ hd' e').symm
  · obtain ⟨hmem, hrk⟩ := incrementRank_increment F A₀ (blowup B d) hA₀ h
    refine ⟨(mem_span_blowup_blowup_iff B d (r + 1) B').1 hmem, ?_⟩
    rw [Matrix.rank_reindex, ← hr, mul_comm]
    exact hrk

end BlowUpCase

end ShortestVectorLIP.ShrunkSubspace
