import ShortestVectorLIP.ShrunkSubspace.Defs

/-!
# The second Wong sequence and the smallest shrunk subspace

For a family `A : ι → Matrix m n K` spanning a matrix space `𝒜` and a matrix `A₀ ∈ 𝒜`, this file proves the
properties of the second Wong sequence `W₀ = 0`, `W_{k+1} = 𝒜(A₀⁻¹ W_k)` that [FSG23] §6.1 uses to find the smallest
shrunk subspace exactly ([IKQS15] §§2–3.1). Everything is over an arbitrary field.

* `matImage_congr_span`, `shrinkage_congr_span`, `isSmallestShrunk_congr_span`: `𝒜(U)` depends only on the span `𝒜`
  of the family.
* `shrinkage_le_finrank_ker` (weak duality, [IKQS15] proof of Lemma 9): `dim U − dim 𝒜U ≤ dim ker A₀` for `A₀ ∈ 𝒜`.
* `wong_mono`, `wongLimit_eq_wong`: the sequence is nondecreasing and constant from step `card m` on ([FSG23] Lemma
  6.2(1); [IKQS15] Prop. 7(1) and the remark before it).
* `matImage_comap_wongLimit`, `wongLimit_le_of_matImage_comap_le`: `W∞` is the smallest `T` with `𝒜(A₀⁻¹ T) ⊆ T`, i.e.
  with `A₀⁻¹ T ⊆ 𝒜⁻¹ T` ([IKQS15] Prop. 7(2)). [FSG23] Lemma 6.2(3),(4) print these inclusions reversed; the proof of
  [FSG23] Lemma 6.3 uses the direction proved here.
* `shrinkage_comap_wongLimit`, `isSmallestShrunk_comap_wongLimit` ([FSG23] Lemma 6.3; [IKQS15] Lemma 9, "if"): under
  the Wong certificate `W∞ ⊆ im A₀`, the subspace `A₀⁻¹ W∞` has shrinkage `dim ker A₀` and is the smallest shrunk
  subspace.
* `isWongCertificate_of_shrinkage_eq`, `isWongCertificate_iff` ([IKQS15] Lemma 9, "only if").
* `IsSmallestShrunk.unique`, `IsSmallestShrunk.eq_comap_wongLimit`, `rank_le_of_isWongCertificate`.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module

section RankNullity

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K W] in
/-- Rank–nullity for the restriction of a linear map to a subspace: `dim f(p) + dim (p ∩ ker f) = dim p`. -/
theorem finrank_map_add_finrank_inf_ker_eq (f : V →ₗ[K] W) (p : Submodule K V) :
    finrank K (p.map f) + finrank K (p ⊓ LinearMap.ker f : Submodule K V) = finrank K p := by
  have h := LinearMap.lift_rank_map_add_rank_inf_ker f p
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h
  simp only [Cardinal.lift_natCast] at h
  exact_mod_cast h

/-- The dimension of a preimage: `dim f⁻¹(p) = dim (im f ∩ p) + dim ker f`. -/
theorem finrank_comap_eq_finrank_range_inf_add_finrank_ker (f : V →ₗ[K] W) (p : Submodule K W) :
    finrank K (p.comap f) =
      finrank K (LinearMap.range f ⊓ p : Submodule K W) + finrank K (LinearMap.ker f) := by
  have h := LinearMap.lift_rank_comap f p
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h
  simp only [Cardinal.lift_natCast] at h
  exact_mod_cast h

end RankNullity

section MatImage

variable {K : Type*} [Field K] {ι κ m n : Type*} [Fintype n]

/-- `Aᵢ u ∈ 𝒜(U)` for `u ∈ U`. -/
theorem mulVec_mem_matImage (A : ι → Matrix m n K) {U : Submodule K (n → K)} (i : ι) {u : n → K}
    (hu : u ∈ U) : A i *ᵥ u ∈ matImage A U :=
  le_iSup (fun i => U.map (A i).mulVecLin) i (Submodule.mem_map_of_mem hu)

/-- `𝒜(U)` is monotone in `U`. -/
theorem matImage_mono {A : ι → Matrix m n K} {U U' : Submodule K (n → K)} (h : U ≤ U') :
    matImage A U ≤ matImage A U' :=
  iSup_mono fun _ => Submodule.map_mono h

/-- `U ↦ 𝒜(U)` is monotone. -/
theorem matImage_monotone (A : ι → Matrix m n K) : Monotone (matImage A) :=
  fun _ _ h => matImage_mono h

/-- A matrix `A₀` of the span `𝒜` maps `U` into `𝒜(U)` ([IKQS15] §2: `𝒜(U)` is spanned by the images of `U` under
all of `𝒜`). -/
theorem map_le_matImage_of_mem_span {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) (U : Submodule K (n → K)) :
    U.map A₀.mulVecLin ≤ matImage A U := by
  suffices h : ∀ u ∈ U, A₀ *ᵥ u ∈ matImage A U by
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  induction hA₀ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨i, rfl⟩ := hB
    exact fun u hu => mulVec_mem_matImage A i hu
  | zero =>
    intro u _
    rw [Matrix.zero_mulVec]
    exact zero_mem _
  | add B C _ _ hB hC =>
    intro u hu
    rw [Matrix.add_mulVec]
    exact add_mem (hB u hu) (hC u hu)
  | smul c B _ hB =>
    intro u hu
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ c (hB u hu)

/-- `𝒜(U) ⊆ ℬ(U)` when the span of the first family lies in the span of the second. -/
theorem matImage_le_of_span_le {A : ι → Matrix m n K} {B : κ → Matrix m n K}
    (h : Submodule.span K (Set.range A) ≤ Submodule.span K (Set.range B)) (U : Submodule K (n → K)) :
    matImage A U ≤ matImage B U :=
  iSup_le fun i => map_le_matImage_of_mem_span (h (Submodule.subset_span ⟨i, rfl⟩)) U

/-- `𝒜(U)` depends only on the span `𝒜` of the family. -/
theorem matImage_congr_span {A : ι → Matrix m n K} {B : κ → Matrix m n K}
    (h : Submodule.span K (Set.range A) = Submodule.span K (Set.range B)) (U : Submodule K (n → K)) :
    matImage A U = matImage B U :=
  le_antisymm (matImage_le_of_span_le h.le U) (matImage_le_of_span_le h.ge U)

/-- The shrinkage depends only on the span `𝒜` of the family. -/
theorem shrinkage_congr_span {A : ι → Matrix m n K} {B : κ → Matrix m n K}
    (h : Submodule.span K (Set.range A) = Submodule.span K (Set.range B)) (U : Submodule K (n → K)) :
    shrinkage A U = shrinkage B U := by
  rw [shrinkage, shrinkage, matImage_congr_span h U]

/-- Being the smallest shrunk subspace depends only on the span `𝒜` of the family. -/
theorem isSmallestShrunk_congr_span {A : ι → Matrix m n K} {B : κ → Matrix m n K}
    (h : Submodule.span K (Set.range A) = Submodule.span K (Set.range B)) (U : Submodule K (n → K)) :
    IsSmallestShrunk A U ↔ IsSmallestShrunk B U := by
  simp only [IsSmallestShrunk, shrinkage_congr_span h]

/-- The smallest shrunk subspace is unique. -/
theorem IsSmallestShrunk.unique {A : ι → Matrix m n K} {U U' : Submodule K (n → K)}
    (h : IsSmallestShrunk A U) (h' : IsSmallestShrunk A U') : U = U' := by
  have e : shrinkage A U' = shrinkage A U := le_antisymm (h.1 U') (h'.1 U)
  exact le_antisymm (h.2 U' e) (h'.2 U e.symm)

end MatImage

section WongSequence

variable {K : Type*} [Field K] {ι m n : Type*} [Fintype n]

/-- One step of the second Wong sequence does not decrease it. -/
theorem wong_le_wong_succ (A₀ : Matrix m n K) (A : ι → Matrix m n K) (k : ℕ) :
    wong A₀ A k ≤ wong A₀ A (k + 1) := by
  induction k with
  | zero =>
    rw [wong_zero]
    exact bot_le
  | succ k ih =>
    rw [wong_succ A₀ A k, wong_succ A₀ A (k + 1)]
    exact matImage_mono (Submodule.comap_mono ih)

/-- The second Wong sequence is nondecreasing ([FSG23] Lemma 6.2(1); [IKQS15] Prop. 7(1)). -/
theorem wong_mono {A₀ : Matrix m n K} {A : ι → Matrix m n K} : Monotone (wong A₀ A) :=
  monotone_nat_of_le_succ (wong_le_wong_succ A₀ A)

/-- Every member of the second Wong sequence lies in its limit. -/
theorem wong_le_wongLimit {A₀ : Matrix m n K} {A : ι → Matrix m n K} (k : ℕ) :
    wong A₀ A k ≤ wongLimit A₀ A :=
  le_iSup (wong A₀ A) k

/-- Once two consecutive members of the second Wong sequence agree, it is constant from there on. -/
theorem wong_eq_of_wong_succ_eq {A₀ : Matrix m n K} {A : ι → Matrix m n K} {j : ℕ}
    (h : wong A₀ A (j + 1) = wong A₀ A j) {l : ℕ} (hl : j ≤ l) : wong A₀ A l = wong A₀ A j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  induction t with
  | zero => rfl
  | succ t ih => rw [← add_assoc, wong_succ, ih, ← wong_succ, h]

/-- Among the first `card m + 1` members of the second Wong sequence, two consecutive ones agree (a strictly
increasing chain of subspaces of `Kᵐ` has length at most `m`). -/
theorem exists_wong_succ_eq [Fintype m] (A₀ : Matrix m n K) (A : ι → Matrix m n K) :
    ∃ j ≤ Fintype.card m, wong A₀ A (j + 1) = wong A₀ A j := by
  by_contra hcon'
  have hcon : ∀ j ≤ Fintype.card m, wong A₀ A (j + 1) ≠ wong A₀ A j := fun j hj h => hcon' ⟨j, hj, h⟩
  have key : ∀ j ≤ Fintype.card m + 1, j ≤ finrank K (wong A₀ A j) := by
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
  have h1 := key (Fintype.card m + 1) le_rfl
  have h2 := Submodule.finrank_le (wong A₀ A (Fintype.card m + 1))
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

/-- The second Wong sequence stabilizes after at most `card m` steps: `W∞ = W_k` for every `k ≥ card m` ([IKQS15]
§2, remark before Prop. 7). -/
theorem wongLimit_eq_wong [Fintype m] {A₀ : Matrix m n K} {A : ι → Matrix m n K} {k : ℕ}
    (hk : Fintype.card m ≤ k) : wongLimit A₀ A = wong A₀ A k := by
  obtain ⟨j, hj, h⟩ := exists_wong_succ_eq A₀ A
  refine le_antisymm (iSup_le fun l => ?_) (wong_le_wongLimit k)
  calc wong A₀ A l ≤ wong A₀ A (l + k) := wong_mono (Nat.le_add_right l k)
    _ = wong A₀ A j := wong_eq_of_wong_succ_eq h (by omega)
    _ = wong A₀ A k := (wong_eq_of_wong_succ_eq h (by omega)).symm

/-- The limit of the second Wong sequence is a fixed point of `T ↦ 𝒜(A₀⁻¹ T)`: `𝒜(A₀⁻¹ W∞) = W∞`; equivalently
`A₀⁻¹ W∞ ⊆ 𝒜⁻¹ W∞` ([IKQS15] Prop. 7(1) at the stable index; the correct direction of the misprinted [FSG23]
Lemma 6.2(3)). -/
theorem matImage_comap_wongLimit [Fintype m] (A₀ : Matrix m n K) (A : ι → Matrix m n K) :
    matImage A ((wongLimit A₀ A).comap A₀.mulVecLin) = wongLimit A₀ A := by
  have h1 : wongLimit A₀ A = wong A₀ A (Fintype.card m) := wongLimit_eq_wong le_rfl
  have h2 : wongLimit A₀ A = wong A₀ A (Fintype.card m + 1) := wongLimit_eq_wong (Nat.le_succ _)
  rw [h1, ← wong_succ, ← h2, h1]

/-- Minimality of the limit: `W∞ ⊆ T` for every `T` with `𝒜(A₀⁻¹ T) ⊆ T` ([IKQS15] Prop. 7(2); this is the correct
direction of the misprinted [FSG23] Lemma 6.2(4)). -/
theorem wongLimit_le_of_matImage_comap_le {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    {T : Submodule K (m → K)} (hT : matImage A (T.comap A₀.mulVecLin) ≤ T) : wongLimit A₀ A ≤ T := by
  refine iSup_le fun k => ?_
  induction k with
  | zero =>
    rw [wong_zero]
    exact bot_le
  | succ k ih =>
    rw [wong_succ]
    exact (matImage_mono (Submodule.comap_mono ih)).trans hT

end WongSequence

section Certificate

variable {K : Type*} [Field K] {ι m n : Type*} [Fintype m] [Fintype n]

/-- Weak duality: `dim U − dim 𝒜U ≤ dim ker A₀` for `A₀ ∈ 𝒜`, because `dim U − dim 𝒜U ≤ dim U − dim A₀U =
dim (U ∩ ker A₀)` ([IKQS15] proof of Lemma 9; [FSG23] proof of Lemma 6.3). -/
theorem shrinkage_le_finrank_ker {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) (U : Submodule K (n → K)) :
    shrinkage A U ≤ finrank K (LinearMap.ker A₀.mulVecLin) := by
  have h1 := finrank_map_add_finrank_inf_ker_eq A₀.mulVecLin U
  have h2 := Submodule.finrank_mono (map_le_matImage_of_mem_span hA₀ U)
  have h3 := Submodule.finrank_mono (inf_le_right : U ⊓ LinearMap.ker A₀.mulVecLin ≤ _)
  rw [shrinkage]
  omega

/-- In the equality case of weak duality, `A₀ U = 𝒜 U` ([FSG23] proof of Lemma 6.3; [IKQS15] proof of Lemma 9). -/
theorem map_eq_matImage_of_shrinkage_eq {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) {U : Submodule K (n → K)}
    (hU : shrinkage A U = finrank K (LinearMap.ker A₀.mulVecLin)) :
    U.map A₀.mulVecLin = matImage A U := by
  have h1 := finrank_map_add_finrank_inf_ker_eq A₀.mulVecLin U
  have hle := map_le_matImage_of_mem_span hA₀ U
  have h2 := Submodule.finrank_mono hle
  have h3 := Submodule.finrank_mono (inf_le_right : U ⊓ LinearMap.ker A₀.mulVecLin ≤ _)
  rw [shrinkage] at hU
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- In the equality case of weak duality, `ker A₀ ⊆ U` ([FSG23] proof of Lemma 6.3; [IKQS15] proof of Lemma 9). -/
theorem ker_le_of_shrinkage_eq {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) {U : Submodule K (n → K)}
    (hU : shrinkage A U = finrank K (LinearMap.ker A₀.mulVecLin)) : LinearMap.ker A₀.mulVecLin ≤ U := by
  have h1 := finrank_map_add_finrank_inf_ker_eq A₀.mulVecLin U
  have h2 := Submodule.finrank_mono (map_le_matImage_of_mem_span hA₀ U)
  have h3 := Submodule.finrank_mono (inf_le_right : U ⊓ LinearMap.ker A₀.mulVecLin ≤ _)
  rw [shrinkage] at hU
  have h4 : U ⊓ LinearMap.ker A₀.mulVecLin = LinearMap.ker A₀.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
  exact inf_eq_right.1 h4

/-- In the equality case of weak duality, `U = A₀⁻¹(A₀ U)`. -/
theorem comap_map_eq_of_shrinkage_eq {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) {U : Submodule K (n → K)}
    (hU : shrinkage A U = finrank K (LinearMap.ker A₀.mulVecLin)) :
    (U.map A₀.mulVecLin).comap A₀.mulVecLin = U := by
  rw [Submodule.comap_map_eq, sup_eq_left.2 (ker_le_of_shrinkage_eq hA₀ hU)]

/-- `W∞ ⊆ A₀ U` for every `U` of shrinkage `dim ker A₀` ([IKQS15] proof of Lemma 9). -/
theorem wongLimit_le_map_of_shrinkage_eq {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) {U : Submodule K (n → K)}
    (hU : shrinkage A U = finrank K (LinearMap.ker A₀.mulVecLin)) :
    wongLimit A₀ A ≤ U.map A₀.mulVecLin := by
  refine wongLimit_le_of_matImage_comap_le ?_
  rw [comap_map_eq_of_shrinkage_eq hA₀ hU, map_eq_matImage_of_shrinkage_eq hA₀ hU]

/-- `A₀⁻¹ W∞ ⊆ U` for every `U` of shrinkage `dim ker A₀` ([FSG23] proof of Lemma 6.3). -/
theorem comap_wongLimit_le_of_shrinkage_eq {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) {U : Submodule K (n → K)}
    (hU : shrinkage A U = finrank K (LinearMap.ker A₀.mulVecLin)) :
    (wongLimit A₀ A).comap A₀.mulVecLin ≤ U :=
  calc (wongLimit A₀ A).comap A₀.mulVecLin ≤ (U.map A₀.mulVecLin).comap A₀.mulVecLin :=
        Submodule.comap_mono (wongLimit_le_map_of_shrinkage_eq hA₀ hU)
    _ = U := comap_map_eq_of_shrinkage_eq hA₀ hU

/-- Under the Wong certificate, `dim A₀⁻¹ W∞ = dim W∞ + dim ker A₀` ([IKQS15] proof of Lemma 9). -/
theorem finrank_comap_wongLimit {A₀ : Matrix m n K} {A : ι → Matrix m n K} (hc : IsWongCertificate A₀ A) :
    finrank K ((wongLimit A₀ A).comap A₀.mulVecLin) =
      finrank K (wongLimit A₀ A) + finrank K (LinearMap.ker A₀.mulVecLin) := by
  rw [finrank_comap_eq_finrank_range_inf_add_finrank_ker, inf_eq_right.2 hc]

/-- Under the Wong certificate, `A₀⁻¹ W∞` has shrinkage `dim ker A₀`; no membership `A₀ ∈ 𝒜` is needed for this
equality ([IKQS15] proof of Lemma 9). -/
theorem shrinkage_comap_wongLimit_of_isWongCertificate {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hc : IsWongCertificate A₀ A) :
    shrinkage A ((wongLimit A₀ A).comap A₀.mulVecLin) = finrank K (LinearMap.ker A₀.mulVecLin) := by
  rw [shrinkage, matImage_comap_wongLimit, finrank_comap_wongLimit hc]
  push_cast
  ring

/-- [FSG23] Lemma 6.3, first half ([IKQS15] Lemma 9, "if"): under the Wong certificate `W∞ ⊆ im A₀`, the subspace
`A₀⁻¹ W∞` has shrinkage `dim ker A₀`. The hypothesis `_hA₀` is not needed (see
`shrinkage_comap_wongLimit_of_isWongCertificate`); it is kept for a uniform interface. -/
theorem shrinkage_comap_wongLimit {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (_hA₀ : A₀ ∈ Submodule.span K (Set.range A)) (hc : IsWongCertificate A₀ A) :
    shrinkage A ((wongLimit A₀ A).comap A₀.mulVecLin) = finrank K (LinearMap.ker A₀.mulVecLin) :=
  shrinkage_comap_wongLimit_of_isWongCertificate hc

/-- [FSG23] Lemma 6.3 ([IKQS15] Lemma 9): for `A₀ ∈ 𝒜` with the Wong certificate `W∞ ⊆ im A₀`, the subspace
`A₀⁻¹ W∞` is the smallest shrunk subspace of `𝒜`. -/
theorem isSmallestShrunk_comap_wongLimit {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) (hc : IsWongCertificate A₀ A) :
    IsSmallestShrunk A ((wongLimit A₀ A).comap A₀.mulVecLin) := by
  have hs := shrinkage_comap_wongLimit_of_isWongCertificate hc
  refine ⟨fun U' => ?_, fun U' hU' => comap_wongLimit_le_of_shrinkage_eq hA₀ (hU'.trans hs)⟩
  rw [hs]
  exact shrinkage_le_finrank_ker hA₀ U'

/-- [IKQS15] Lemma 9, "only if": if some subspace has shrinkage `dim ker A₀` (for `A₀ ∈ 𝒜`), then the Wong
certificate `W∞ ⊆ im A₀` holds. -/
theorem isWongCertificate_of_shrinkage_eq {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) {U : Submodule K (n → K)}
    (hU : shrinkage A U = finrank K (LinearMap.ker A₀.mulVecLin)) : IsWongCertificate A₀ A :=
  (wongLimit_le_map_of_shrinkage_eq hA₀ hU).trans LinearMap.map_le_range

/-- [IKQS15] Lemma 9: for `A₀ ∈ 𝒜`, the Wong certificate `W∞ ⊆ im A₀` holds iff some subspace has shrinkage
`dim ker A₀`. -/
theorem isWongCertificate_iff {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) :
    IsWongCertificate A₀ A ↔ ∃ U, shrinkage A U = finrank K (LinearMap.ker A₀.mulVecLin) :=
  ⟨fun hc => ⟨_, shrinkage_comap_wongLimit_of_isWongCertificate hc⟩,
    fun ⟨_, hU⟩ => isWongCertificate_of_shrinkage_eq hA₀ hU⟩

/-- Under the Wong certificate, every smallest shrunk subspace equals `A₀⁻¹ W∞` ([FSG23] Lemma 6.3: in particular the
answer does not depend on the choice of `A₀`). -/
theorem IsSmallestShrunk.eq_comap_wongLimit {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) (hc : IsWongCertificate A₀ A) {U : Submodule K (n → K)}
    (hU : IsSmallestShrunk A U) : U = (wongLimit A₀ A).comap A₀.mulVecLin :=
  hU.unique (isSmallestShrunk_comap_wongLimit hA₀ hc)

/-- Under the Wong certificate, `A₀` has maximal rank in `𝒜` ([IKQS15] Lemma 9): `rank B ≤ rank A₀` for every
`B ∈ 𝒜`. The hypothesis `_hA₀` is not needed; it is kept for a uniform interface. -/
theorem rank_le_of_isWongCertificate {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (_hA₀ : A₀ ∈ Submodule.span K (Set.range A)) (hc : IsWongCertificate A₀ A) {B : Matrix m n K}
    (hB : B ∈ Submodule.span K (Set.range A)) : B.rank ≤ A₀.rank := by
  have h1 := shrinkage_le_finrank_ker hB ((wongLimit A₀ A).comap A₀.mulVecLin)
  rw [shrinkage_comap_wongLimit_of_isWongCertificate hc] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have h3 := LinearMap.finrank_range_add_finrank_ker A₀.mulVecLin
  rw [Matrix.rank, Matrix.rank]
  omega

end Certificate

end ShortestVectorLIP.ShrunkSubspace
