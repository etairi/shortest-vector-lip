import ShortestVectorLIP.ShrunkSubspace.Wong

/-!
# Path extraction from a failed Wong certificate ([IQS17] Algorithm 2, lines 9–12)

Let `A₀ ∈ 𝒜 = ⟨A_i⟩` and let `W₀ = 0`, `W_{k+1} = 𝒜(A₀⁻¹ W_k)` be the second Wong sequence. Suppose
`W_j ⊆ im A₀` for `j < ℓ` and `W_ℓ ⊄ im A₀` (`ℓ` is the first index leaving the image). [IQS17] Algorithm 2 then finds
family members `C₁, …, C_ℓ` and vectors `v₁, …, v_ℓ` with `A₀ v₁ = 0`, `A₀ v_{i+1} = C_i v_i` and `C_ℓ v_ℓ ∉ im A₀`:

* (line 9, backwards) choose `C_ℓ, C_{ℓ−1}, …, C₁` among the family members so that
  `C_ℓ A₀⁻¹ C_{ℓ−1} A₀⁻¹ ⋯ C_i A₀⁻¹ W_{i−1} ⊄ im A₀` at each step;
* (line 10) choose `v₁ ∈ ker A₀` with `C_ℓ A₀⁻¹ ⋯ C₂ A₀⁻¹ (C₁ v₁) ⊄ im A₀`;
* (lines 11–12, forwards) take any `v_{i+1} ∈ A₀⁻¹(C_i v_i)`.

This is the repair of the backward walk in the proof of [IQS18] Thm. 5.1 recorded as slip S-1 in `M8-S0.md` §6: that
walk asks for a single `B(v) = A(v_l)`, which need not exist. Here vectors are indexed from `0` and the matrices are
given by a list `cs` of family indices; `pathMap cs S = C_last A₀⁻¹ ⋯ C_first A₀⁻¹ S` is the subspace map of line 9.

The argument rests on additivity: `A₀⁻¹(Σ S_b) = Σ A₀⁻¹ S_b + ker A₀` when every `S_b ⊆ im A₀`
(`comap_iSup_eq_of_le_range`). Every intermediate subspace lies in some `W_j ⊆ im A₀` with `j < ℓ`
(`pathMap_le_wong`), which gives `pathMap_iSup_le`. The kernel contributions land in `W_{ℓ−1} ⊆ im A₀`, which is why
any choice of preimages works in the forward phase (`M8-S0.md` §3.2).

* `backward_step`, `exists_backward` (line 9), `forward_base` (line 10), `forward_step` (lines 11–12). The vectors are
  assembled in `RankIncrement.exists_path_vectors`.
* `comap_span_eq_span_image_sup_ker`: preimages of spans from preimages of the spanning vectors and a spanning family
  of `ker A₀`; `RankIncrement.span_pathMapGens` uses it to evaluate the tests of line 9 on spanning lists.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module

section Comap

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **Additivity of preimages on the image**: if every `S_b ⊆ im f`, then `f⁻¹(Σ_b S_b) = Σ_b f⁻¹(S_b) + ker f`. -/
theorem comap_iSup_eq_of_le_range (f : V →ₗ[K] W) {β : Type*} (S : β → Submodule K W)
    (hS : ∀ b, S b ≤ LinearMap.range f) :
    (⨆ b, S b).comap f = (⨆ b, (S b).comap f) ⊔ LinearMap.ker f := by
  have h : (⨆ b, S b) = (⨆ b, (S b).comap f).map f := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun b => (Submodule.map_comap_eq_self (hS b)).symm
  rw [h, Submodule.comap_map_eq]

/-- Preimages of spans: if `f (pre w) = w` for every `w ∈ L`, then `f⁻¹(span L) = span (pre L) + ker f`. -/
theorem comap_span_eq_span_image_sup_ker (f : V →ₗ[K] W) (L : Set W) (pre : W → V) (hpre : ∀ w ∈ L, f (pre w) = w) :
    (Submodule.span K L).comap f = Submodule.span K (pre '' L) ⊔ LinearMap.ker f := by
  have h : Submodule.span K L = (Submodule.span K (pre '' L)).map f := by
    rw [Submodule.map_span, ← Set.image_comp]
    congr 1
    exact (Set.image_congr fun w hw => hpre w hw).trans (Set.image_id L) |>.symm
  rw [h, Submodule.comap_map_eq]

end Comap

section PathMap

variable {K : Type*} [Field K] {ι m n : Type*} [Fintype n]

/-- The subspace map of [IQS17] Algorithm 2, line 9: `pathMap [c₁, …, c_k] S = C_k A₀⁻¹ ⋯ C₁ A₀⁻¹ S`, where
`C_j = A c_j`. -/
def pathMap (A₀ : Matrix m n K) (A : ι → Matrix m n K) : List ι → Submodule K (m → K) → Submodule K (m → K)
  | [], S => S
  | c :: cs, S => pathMap A₀ A cs ((S.comap A₀.mulVecLin).map (A c).mulVecLin)

variable {A₀ : Matrix m n K} {A : ι → Matrix m n K}

@[simp] theorem pathMap_nil (S : Submodule K (m → K)) : pathMap A₀ A [] S = S := rfl

theorem pathMap_cons (c : ι) (cs : List ι) (S : Submodule K (m → K)) :
    pathMap A₀ A (c :: cs) S = pathMap A₀ A cs ((S.comap A₀.mulVecLin).map (A c).mulVecLin) := rfl

/-- `pathMap cs` is monotone. -/
theorem pathMap_mono (cs : List ι) {S T : Submodule K (m → K)} (h : S ≤ T) : pathMap A₀ A cs S ≤ pathMap A₀ A cs T := by
  induction cs generalizing S T with
  | nil => exact h
  | cons c cs ih => exact ih (Submodule.map_mono (Submodule.comap_mono h))

/-- One step `S ↦ C A₀⁻¹ S` maps `W_k` into `W_{k+1}`. -/
theorem map_comap_le_wong_succ (c : ι) {k : ℕ} {S : Submodule K (m → K)} (h : S ≤ wong A₀ A k) :
    (S.comap A₀.mulVecLin).map (A c).mulVecLin ≤ wong A₀ A (k + 1) := by
  rw [wong_succ, matImage]
  exact le_iSup_of_le c (Submodule.map_mono (Submodule.comap_mono h))

/-- `pathMap cs` maps `W_k` into `W_{k + |cs|}`. -/
theorem pathMap_le_wong (cs : List ι) {k : ℕ} {S : Submodule K (m → K)} (h : S ≤ wong A₀ A k) :
    pathMap A₀ A cs S ≤ wong A₀ A (k + cs.length) := by
  induction cs generalizing k S with
  | nil => simpa using h
  | cons c cs ih =>
    rw [pathMap_cons, List.length_cons, show k + (cs.length + 1) = (k + 1) + cs.length by omega]
    exact ih (map_comap_le_wong_succ c h)

/-- **Subadditivity of `pathMap`** under the condition that the intermediate Wong members lie in `im A₀`:
`pathMap cs (Σ_b S_b) ⊆ pathMap cs 0 + Σ_b pathMap cs S_b` for subspaces `S_b ⊆ W_k`, if `W_j ⊆ im A₀` for
`j < k + |cs|`. -/
theorem pathMap_iSup_le (cs : List ι) {k : ℕ} {β : Type*} (S : β → Submodule K (m → K))
    (hS : ∀ b, S b ≤ wong A₀ A k)
    (hW : ∀ j, j < k + cs.length → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin) :
    pathMap A₀ A cs (⨆ b, S b) ≤ pathMap A₀ A cs ⊥ ⊔ ⨆ b, pathMap A₀ A cs (S b) := by
  induction cs generalizing k β S with
  | nil => exact le_sup_right
  | cons c cs ih =>
    have hk : wong A₀ A k ≤ LinearMap.range A₀.mulVecLin := hW k (by simp)
    rw [pathMap_cons, pathMap_cons, comap_iSup_eq_of_le_range _ S fun b => (hS b).trans hk, Submodule.map_sup,
      Submodule.map_iSup]
    set T : Option β → Submodule K (m → K) := fun o =>
      o.elim (((⊥ : Submodule K (m → K)).comap A₀.mulVecLin).map (A c).mulVecLin)
        fun b => ((S b).comap A₀.mulVecLin).map (A c).mulVecLin with hTdef
    have hT : (⨆ b, ((S b).comap A₀.mulVecLin).map (A c).mulVecLin) ⊔
        (LinearMap.ker A₀.mulVecLin).map (A c).mulVecLin ≤ ⨆ o, T o := by
      rw [iSup_option]
      exact sup_le (le_sup_of_le_right le_rfl) (le_sup_of_le_left le_rfl)
    have hTle : ∀ o, T o ≤ wong A₀ A (k + 1) := by
      rintro (_ | b)
      · exact map_comap_le_wong_succ c bot_le
      · exact map_comap_le_wong_succ c (hS b)
    have hW' : ∀ j, j < (k + 1) + cs.length → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin :=
      fun j hj => hW j (by simp only [List.length_cons]; omega)
    calc pathMap A₀ A cs ((⨆ b, ((S b).comap A₀.mulVecLin).map (A c).mulVecLin) ⊔
          (LinearMap.ker A₀.mulVecLin).map (A c).mulVecLin)
        ≤ pathMap A₀ A cs (⨆ o, T o) := pathMap_mono cs hT
      _ ≤ pathMap A₀ A cs ⊥ ⊔ ⨆ o, pathMap A₀ A cs (T o) := ih T hTle hW'
      _ ≤ pathMap A₀ A cs (T none) ⊔ ⨆ b, pathMap A₀ A cs (T (some b)) := by
        rw [iSup_option]
        exact sup_le (le_sup_of_le_left (pathMap_mono cs bot_le)) le_rfl
      _ = _ := rfl

/-- The binary case of `pathMap_iSup_le`. -/
theorem pathMap_sup_le (cs : List ι) {k : ℕ} {S T : Submodule K (m → K)} (hS : S ≤ wong A₀ A k)
    (hT : T ≤ wong A₀ A k) (hW : ∀ j, j < k + cs.length → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin) :
    pathMap A₀ A cs (S ⊔ T) ≤ pathMap A₀ A cs ⊥ ⊔ (pathMap A₀ A cs S ⊔ pathMap A₀ A cs T) := by
  have h := pathMap_iSup_le cs (fun b : Bool => cond b S T) (fun b => by cases b <;> assumption) hW
  rw [iSup_bool_eq, iSup_bool_eq] at h
  exact h

end PathMap

section Extraction

variable {K : Type*} [Field K] {ι m n : Type*} [Fintype n] {A₀ : Matrix m n K} {A : ι → Matrix m n K}
  {ℓ : ℕ}

/-- **[IQS17] Algorithm 2, line 9, one backward step.** If `W_j ⊆ im A₀` for `j < ℓ`, `(k + 1) + |cs| = ℓ` and
`pathMap cs W_{k+1} ⊄ im A₀`, then some family member `y` has `pathMap (y :: cs) W_k ⊄ im A₀`. -/
theorem backward_step (hW : ∀ j, j < ℓ → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin) (cs : List ι) (k : ℕ)
    (hk : k + 1 + cs.length = ℓ) (h : ¬ pathMap A₀ A cs (wong A₀ A (k + 1)) ≤ LinearMap.range A₀.mulVecLin) :
    ∃ y, ¬ pathMap A₀ A (y :: cs) (wong A₀ A k) ≤ LinearMap.range A₀.mulVecLin := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  apply h
  have hsplit := pathMap_iSup_le (A₀ := A₀) (A := A) cs (k := k + 1)
    (fun y => ((wong A₀ A k).comap A₀.mulVecLin).map (A y).mulVecLin)
    (fun y => map_comap_le_wong_succ y le_rfl) (fun j hj => hW j (by omega))
  have hbot : pathMap A₀ A cs ⊥ ≤ LinearMap.range A₀.mulVecLin :=
    (pathMap_le_wong cs (k := 0) bot_le).trans (hW (0 + cs.length) (by omega))
  rw [wong_succ, matImage]
  exact hsplit.trans (sup_le hbot (iSup_le fun y => hcon y))

/-- **[IQS17] Algorithm 2, line 9.** If `W_j ⊆ im A₀` for `j < ℓ` and `W_ℓ ⊄ im A₀`, then for every `s ≤ ℓ` there is a
list `cs` of `s` family indices with `pathMap cs W_{ℓ−s} ⊄ im A₀`; for `s = ℓ`, `pathMap cs 0 ⊄ im A₀`. -/
theorem exists_backward (hW : ∀ j, j < ℓ → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin)
    (hℓ : ¬ wong A₀ A ℓ ≤ LinearMap.range A₀.mulVecLin) :
    ∀ s, s ≤ ℓ → ∃ cs : List ι, cs.length = s ∧
      ¬ pathMap A₀ A cs (wong A₀ A (ℓ - s)) ≤ LinearMap.range A₀.mulVecLin := by
  intro s
  induction s with
  | zero => exact fun _ => ⟨[], rfl, by simpa using hℓ⟩
  | succ s ih =>
    intro hs
    obtain ⟨cs, hlen, hcs⟩ := ih (by omega)
    obtain ⟨y, hy⟩ := backward_step hW cs (ℓ - s - 1) (by omega)
      (by rwa [show ℓ - s - 1 + 1 = ℓ - s by omega])
    exact ⟨y :: cs, by simp [hlen], by rwa [show ℓ - (s + 1) = ℓ - s - 1 by omega]⟩

/-- **[IQS17] Algorithm 2, line 10.** If `pathMap (c :: cs) 0 ⊄ im A₀` with `|c :: cs| = ℓ` and `W_j ⊆ im A₀` for
`j < ℓ`, then for every family `κ` spanning `ker A₀` some `κ_j` has `pathMap cs (span {C κ_j}) ⊄ im A₀`, `C = A c`. -/
theorem forward_base (hW : ∀ j, j < ℓ → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin) (c : ι) (cs : List ι)
    (hlen : cs.length + 1 = ℓ) (h : ¬ pathMap A₀ A (c :: cs) ⊥ ≤ LinearMap.range A₀.mulVecLin) {β : Type*}
    (κ : β → n → K) (hκ : Submodule.span K (Set.range κ) = LinearMap.ker A₀.mulVecLin) :
    ∃ j, ¬ pathMap A₀ A cs (K ∙ (A c *ᵥ κ j)) ≤ LinearMap.range A₀.mulVecLin := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  apply h
  have e : ((⊥ : Submodule K (m → K)).comap A₀.mulVecLin).map (A c).mulVecLin = ⨆ j, K ∙ (A c *ᵥ κ j) := by
    rw [Submodule.comap_bot, ← hκ, Submodule.span_range_eq_iSup, Submodule.map_iSup]
    refine iSup_congr fun j => ?_
    rw [Submodule.map_span, Set.image_singleton, Matrix.mulVecLin_apply]
  have hle : ∀ j, K ∙ (A c *ᵥ κ j) ≤ wong A₀ A 1 := by
    intro j
    calc K ∙ (A c *ᵥ κ j) ≤ ⨆ j, K ∙ (A c *ᵥ κ j) := le_iSup (fun j => K ∙ (A c *ᵥ κ j)) j
      _ = ((⊥ : Submodule K (m → K)).comap A₀.mulVecLin).map (A c).mulVecLin := e.symm
      _ ≤ wong A₀ A (0 + 1) := map_comap_le_wong_succ (k := 0) c bot_le
  have hsplit := pathMap_iSup_le (A₀ := A₀) (A := A) cs (k := 1) (fun j => K ∙ (A c *ᵥ κ j)) hle
    (fun j hj => hW j (by omega))
  have hbot : pathMap A₀ A cs ⊥ ≤ LinearMap.range A₀.mulVecLin :=
    (pathMap_le_wong cs (k := 0) bot_le).trans (hW (0 + cs.length) (by omega))
  rw [pathMap_cons, e]
  exact hsplit.trans (sup_le hbot (iSup_le fun j => hcon j))

/-- **[IQS17] Algorithm 2, lines 11–12, one forward step.** Let `W_j ⊆ im A₀` for `j < ℓ`, let `A₀ u ∈ W_k`, and
suppose `pathMap (c' :: cs) (span {C u}) ⊄ im A₀` with `(k + 1) + |c' :: cs| = ℓ`, `C = A c`. Then for ANY `u'` with
`A₀ u' = C u`: `A₀ u' ∈ W_{k+1}` and `pathMap cs (span {C' u'}) ⊄ im A₀`, `C' = A c'`. -/
theorem forward_step (hW : ∀ j, j < ℓ → wong A₀ A j ≤ LinearMap.range A₀.mulVecLin) (c c' : ι) (cs : List ι) (k : ℕ)
    (hk : k + 1 + (cs.length + 1) = ℓ) {u u' : n → K} (hu : A₀ *ᵥ u ∈ wong A₀ A k) (hu' : A₀ *ᵥ u' = A c *ᵥ u)
    (h : ¬ pathMap A₀ A (c' :: cs) (K ∙ (A c *ᵥ u)) ≤ LinearMap.range A₀.mulVecLin) :
    A₀ *ᵥ u' ∈ wong A₀ A (k + 1) ∧ ¬ pathMap A₀ A cs (K ∙ (A c' *ᵥ u')) ≤ LinearMap.range A₀.mulVecLin := by
  have hu'W : A₀ *ᵥ u' ∈ wong A₀ A (k + 1) := by
    rw [hu']
    exact map_comap_le_wong_succ c le_rfl ⟨u, hu, rfl⟩
  refine ⟨hu'W, fun hcon => h ?_⟩
  have e : ((K ∙ (A c *ᵥ u)).comap A₀.mulVecLin).map (A c').mulVecLin =
      (K ∙ (A c' *ᵥ u')) ⊔ (LinearMap.ker A₀.mulVecLin).map (A c').mulVecLin := by
    have e1 : K ∙ (A c *ᵥ u) = (K ∙ u').map A₀.mulVecLin := by
      rw [Submodule.map_span, Set.image_singleton, Matrix.mulVecLin_apply, hu']
    rw [e1, Submodule.comap_map_eq, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
      Matrix.mulVecLin_apply]
  have hS : K ∙ (A c' *ᵥ u') ≤ wong A₀ A (k + 2) := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact map_comap_le_wong_succ c' le_rfl ⟨u', hu'W, rfl⟩
  have hT : (LinearMap.ker A₀.mulVecLin).map (A c').mulVecLin ≤ wong A₀ A (k + 2) := by
    rw [← Submodule.comap_bot]
    exact (map_comap_le_wong_succ (k := 0) c' bot_le).trans (wong_mono (by omega : 0 + 1 ≤ k + 2))
  have hsplit := pathMap_sup_le cs hS hT (fun j hj => hW j (by omega))
  have hbot : pathMap A₀ A cs ⊥ ≤ LinearMap.range A₀.mulVecLin :=
    (pathMap_le_wong cs (k := 0) bot_le).trans (hW (0 + cs.length) (by omega))
  have hker : pathMap A₀ A cs ((LinearMap.ker A₀.mulVecLin).map (A c').mulVecLin) ≤ LinearMap.range A₀.mulVecLin := by
    rw [← Submodule.comap_bot]
    exact (pathMap_le_wong cs (map_comap_le_wong_succ c' (k := 0) bot_le)).trans (hW (0 + 1 + cs.length) (by omega))
  rw [pathMap_cons, e]
  exact hsplit.trans (sup_le hbot (sup_le hcon hker))

end Extraction

end ShortestVectorLIP.ShrunkSubspace
