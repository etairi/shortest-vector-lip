import ShortestVectorLIP.ShrunkSubspace.BlowUp

/-!
# Zero padding and reindexing of matrix spaces

[IQS18] Thm. 1.5 is stated for square spaces `ℬ ≤ M(n, F)`; rectangular spaces are reduced to square ones by
padding with zero rows and columns ([IQS18] proof of Lemma 4.1, p. 13; [IKQS15] §3.1, p. 9). This file shows that zero
padding, `M ↦ [[M, 0], [0, 0]]` (`padMatrix`), and reindexing of rows and columns change neither ranks nor Wong
certificates, so a certificate found for the padded square space is one for the original space.

* `rank_padMatrix`, `padMatrix_mem_span`.
* `isWongCertificate_padMatrix_iff`: for `A₀ ∈ 𝒜`, the Wong certificate holds for the padded data iff it holds for
  the original data. The proof goes through the characterization by shrinkage ([IKQS15] Lemma 9,
  `isWongCertificate_iff`): `U ↦ U ⊕ K^{n₀}` and `Ũ ↦ π(Ũ)` move between maximizers, adding or removing `|n₀|` to the
  shrinkage.
* `isWongCertificate_reindex_iff`: Wong sequences and certificates are invariant under reindexing.
* `reindex_blowup_padMatrix`, `reindex_blowupMatrix_padMatrix`, `isWongCertificate_blowup_padMatrix_iff`: the blow-up of
  the padded family is the padded blow-up, up to `(m ⊕ m₀) × Fin d ≃ m × Fin d ⊕ m₀ × Fin d`; hence a certificate
  `Σᵢ (pad Aᵢ) ⊗ Xᵢ` for the padded space gives the certificate `Σᵢ Aᵢ ⊗ Xᵢ` with the same `X`.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module

section Pad

variable {K : Type*} [Field K] {ι m n m₀ n₀ : Type*}

/-- Zero padding `M ↦ [[M, 0], [0, 0]]`. -/
def padMatrix (m₀ n₀ : Type*) (M : Matrix m n K) : Matrix (m ⊕ m₀) (n ⊕ n₀) K := Matrix.fromBlocks M 0 0 0

/-- The embedding `y ↦ (y, 0)`. -/
def padInl (m₀ : Type*) : (m → K) →ₗ[K] (m ⊕ m₀ → K) where
  toFun y := Sum.elim y 0
  map_add' _ _ := by
    funext x
    cases x <;> simp
  map_smul' _ _ := by
    funext x
    cases x <;> simp

theorem padInl_injective : Function.Injective (padInl (K := K) (m := m) m₀) := fun _ _ h =>
  funext fun i => congrFun h (Sum.inl i)

/-- The projection `x ↦ x ∘ inl`. -/
abbrev padProj (n₀ : Type*) : (n ⊕ n₀ → K) →ₗ[K] (n → K) := LinearMap.funLeft K K Sum.inl

theorem padProj_surjective : Function.Surjective (padProj (K := K) (n := n) n₀) :=
  LinearMap.funLeft_surjective_of_injective _ _ _ Sum.inl_injective

variable [Fintype n] [Fintype n₀]

/-- `[[M, 0], [0, 0]] x = (M (x ∘ inl), 0)`. -/
theorem padMatrix_mulVec (M : Matrix m n K) (x : n ⊕ n₀ → K) :
    padMatrix m₀ n₀ M *ᵥ x = padInl m₀ (M *ᵥ padProj n₀ x) := by
  rw [padMatrix, Matrix.fromBlocks_mulVec]
  funext i
  cases i <;> simp [padInl, LinearMap.funLeft]

theorem mulVecLin_padMatrix (M : Matrix m n K) :
    (padMatrix m₀ n₀ M).mulVecLin = padInl m₀ ∘ₗ M.mulVecLin ∘ₗ padProj n₀ :=
  LinearMap.ext fun x => padMatrix_mulVec M x

theorem range_padMatrix (M : Matrix m n K) :
    LinearMap.range (padMatrix m₀ n₀ M).mulVecLin = (LinearMap.range M.mulVecLin).map (padInl m₀) := by
  rw [mulVecLin_padMatrix, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr padProj_surjective)]

/-- Zero padding does not change the rank. -/
theorem rank_padMatrix (M : Matrix m n K) : (padMatrix m₀ n₀ M).rank = M.rank := by
  rw [Matrix.rank, Matrix.rank, range_padMatrix]
  exact (Submodule.equivMapOfInjective _ padInl_injective _).finrank_eq.symm

omit [Fintype n] [Fintype n₀] in
/-- Zero padding is linear. -/
def padLin (m₀ n₀ : Type*) : Matrix m n K →ₗ[K] Matrix (m ⊕ m₀) (n ⊕ n₀) K where
  toFun := padMatrix m₀ n₀
  map_add' M N := by
    rw [padMatrix, padMatrix, padMatrix, Matrix.fromBlocks_add]
    simp
  map_smul' c M := by
    rw [padMatrix, padMatrix, Matrix.fromBlocks_smul]
    simp

omit [Fintype n] [Fintype n₀] in
/-- `A₀ ∈ 𝒜 ⇒ pad A₀ ∈ pad 𝒜`. -/
theorem padMatrix_mem_span {A₀ : Matrix m n K} {A : ι → Matrix m n K} (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) :
    padMatrix m₀ n₀ A₀ ∈ Submodule.span K (Set.range fun i => padMatrix m₀ n₀ (A i)) := by
  have h := Submodule.mem_map_of_mem (f := padLin (K := K) m₀ n₀) hA₀
  rwa [Submodule.map_span, ← Set.range_comp] at h

/-- The image of the padded space: `(pad 𝒜)(Ũ) = (𝒜(π Ũ), 0)`. -/
theorem matImage_padMatrix (A : ι → Matrix m n K) (U : Submodule K (n ⊕ n₀ → K)) :
    matImage (fun i => padMatrix m₀ n₀ (A i)) U = (matImage A (U.map (padProj n₀))).map (padInl m₀) := by
  rw [matImage, matImage, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  rw [mulVecLin_padMatrix, Submodule.map_comp, Submodule.map_comp]

omit [Fintype n] in
theorem finrank_map_padInl [Fintype m] (W : Submodule K (m → K)) :
    finrank K (W.map (padInl m₀)) = finrank K W :=
  (Submodule.equivMapOfInjective _ padInl_injective _).finrank_eq.symm

theorem finrank_ker_padProj : finrank K (LinearMap.ker (padProj (K := K) (n := n) n₀)) = Fintype.card n₀ := by
  have h := LinearMap.finrank_range_add_finrank_ker (padProj (K := K) (n := n) n₀)
  rw [LinearMap.range_eq_top.mpr padProj_surjective, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h
  omega

/-- `dim (U ⊕ K^{n₀}) = dim U + |n₀|`. -/
theorem finrank_comap_padProj (U : Submodule K (n → K)) :
    finrank K (U.comap (padProj n₀)) = finrank K U + Fintype.card n₀ := by
  have h := finrank_map_add_finrank_inf_ker_eq (padProj (K := K) (n := n) n₀) (U.comap (padProj n₀))
  rw [Submodule.map_comap_eq_of_surjective padProj_surjective,
    inf_eq_right.mpr (LinearMap.ker_le_comap _), finrank_ker_padProj] at h
  omega

/-- `dim Ũ ≤ dim π(Ũ) + |n₀|`. -/
theorem finrank_le_finrank_map_padProj_add (U : Submodule K (n ⊕ n₀ → K)) :
    finrank K U ≤ finrank K (U.map (padProj n₀)) + Fintype.card n₀ := by
  have h := finrank_map_add_finrank_inf_ker_eq (padProj (K := K) (n := n) n₀) U
  have h2 := Submodule.finrank_mono (inf_le_right : U ⊓ LinearMap.ker (padProj (K := K) (n := n) n₀) ≤ _)
  rw [finrank_ker_padProj] at h2
  omega

/-- `dim ker (pad A₀) = dim ker A₀ + |n₀|`. -/
theorem finrank_ker_padMatrix (M : Matrix m n K) :
    finrank K (LinearMap.ker (padMatrix m₀ n₀ M).mulVecLin) =
      finrank K (LinearMap.ker M.mulVecLin) + Fintype.card n₀ := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (padMatrix m₀ n₀ M).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h3 := rank_padMatrix (m₀ := m₀) (n₀ := n₀) M
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h1
  rw [Module.finrank_fintype_fun_eq_card] at h2
  change (padMatrix m₀ n₀ M).rank + _ = _ at h1
  change M.rank + _ = _ at h2
  omega

/-- **Zero padding preserves Wong certificates** ([IQS18] p. 13; [IKQS15] §3.1): for `A₀ ∈ 𝒜`, the certificate holds
for `(pad A₀, pad 𝒜)` iff it holds for `(A₀, 𝒜)`. -/
theorem isWongCertificate_padMatrix_iff [Fintype m] [Fintype m₀] {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) :
    IsWongCertificate (padMatrix m₀ n₀ A₀) (fun i => padMatrix m₀ n₀ (A i)) ↔ IsWongCertificate A₀ A := by
  rw [isWongCertificate_iff (padMatrix_mem_span hA₀), isWongCertificate_iff hA₀]
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨U.map (padProj n₀), le_antisymm (shrinkage_le_finrank_ker hA₀ _) ?_⟩
    have h1 := finrank_le_finrank_map_padProj_add U
    rw [shrinkage, matImage_padMatrix, finrank_map_padInl, finrank_ker_padMatrix] at hU
    rw [shrinkage]
    omega
  · rintro ⟨U, hU⟩
    refine ⟨U.comap (padProj n₀), ?_⟩
    rw [shrinkage, matImage_padMatrix, finrank_map_padInl, Submodule.map_comap_eq_of_surjective padProj_surjective,
      finrank_comap_padProj, finrank_ker_padMatrix]
    rw [shrinkage] at hU
    push_cast
    linarith

end Pad

section Reindex

variable {K : Type*} [Field K] {ι m n m' n' : Type*} [Fintype n] [Fintype n']

/-- `reindex e f M = Φ_m ∘ M ∘ Φ_n⁻¹` as linear maps, with `Φ x = x ∘ e⁻¹`. -/
theorem mulVecLin_reindex_eq (e : m ≃ m') (f : n ≃ n') (M : Matrix m n K) :
    (Matrix.reindex e f M).mulVecLin =
      (LinearEquiv.funCongrLeft K K e.symm : (m → K) →ₗ[K] (m' → K)) ∘ₗ M.mulVecLin ∘ₗ
        ((LinearEquiv.funCongrLeft K K f.symm).symm : (n' → K) →ₗ[K] (n → K)) := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Matrix.mulVecLin_apply,
    Matrix.reindex_apply, LinearEquiv.funCongrLeft_symm]
  rw [Matrix.submatrix_mulVec_equiv]
  rfl

/-- Wong sequences are invariant under reindexing. -/
theorem wong_reindex (e : m ≃ m') (f : n ≃ n') (A₀ : Matrix m n K) (A : ι → Matrix m n K) (k : ℕ) :
    wong (Matrix.reindex e f A₀) (fun i => Matrix.reindex e f (A i)) k =
      (wong A₀ A k).map (LinearEquiv.funCongrLeft K K e.symm : (m → K) →ₗ[K] (m' → K)) := by
  set Φm := LinearEquiv.funCongrLeft K K e.symm with hΦm
  set Φn := LinearEquiv.funCongrLeft K K f.symm with hΦn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wong_succ, wong_succ, ih, matImage, matImage, Submodule.map_iSup]
    refine iSup_congr fun i => ?_
    have hc : ((wong A₀ A k).map (Φm : (m → K) →ₗ[K] (m' → K))).comap (Matrix.reindex e f A₀).mulVecLin =
        ((wong A₀ A k).comap A₀.mulVecLin).map (Φn : (n → K) →ₗ[K] (n' → K)) := by
      rw [mulVecLin_reindex_eq, Submodule.comap_comp, Submodule.comap_comp,
        Submodule.comap_map_eq_of_injective Φm.injective]
      exact Submodule.comap_equiv_eq_map_symm Φn.symm _
    rw [hc, mulVecLin_reindex_eq, Submodule.map_comp, Submodule.map_comp,
      Submodule.map_equiv_eq_comap_symm Φn.symm, LinearEquiv.symm_symm,
      Submodule.comap_map_eq_of_injective Φn.injective]

/-- **Wong certificates are invariant under reindexing.** -/
theorem isWongCertificate_reindex_iff (e : m ≃ m') (f : n ≃ n') {A₀ : Matrix m n K} {A : ι → Matrix m n K} :
    IsWongCertificate (Matrix.reindex e f A₀) (fun i => Matrix.reindex e f (A i)) ↔ IsWongCertificate A₀ A := by
  set Φm := LinearEquiv.funCongrLeft K K e.symm with hΦm
  have hlim : wongLimit (Matrix.reindex e f A₀) (fun i => Matrix.reindex e f (A i)) =
      (wongLimit A₀ A).map (Φm : (m → K) →ₗ[K] (m' → K)) := by
    rw [wongLimit, wongLimit, Submodule.map_iSup]
    exact iSup_congr fun k => wong_reindex e f A₀ A k
  have hrange : LinearMap.range (Matrix.reindex e f A₀).mulVecLin =
      (LinearMap.range A₀.mulVecLin).map (Φm : (m → K) →ₗ[K] (m' → K)) := by
    rw [mulVecLin_reindex_eq, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearEquiv.range _)]
  rw [IsWongCertificate, IsWongCertificate, hlim, hrange]
  exact Submodule.map_le_map_iff_of_injective Φm.injective _ _

end Reindex

section BlowUpPad

variable {K : Type*} [Field K] {ι m n m₀ n₀ : Type*}

/-- The blow-up of the padded family is the padded blow-up, after `(m ⊕ m₀) × Fin d ≃ m × Fin d ⊕ m₀ × Fin d`. -/
theorem reindex_blowup_padMatrix (A : ι → Matrix m n K) (d : ℕ) (x : ι × Fin d × Fin d) :
    Matrix.reindex (Equiv.sumProdDistrib m m₀ (Fin d)) (Equiv.sumProdDistrib n n₀ (Fin d))
        (blowup (fun i => padMatrix m₀ n₀ (A i)) d x) =
      padMatrix (m₀ × Fin d) (n₀ × Fin d) (blowup A d x) := by
  ext (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) <;>
    simp [blowup, padMatrix, Matrix.reindex_apply, Matrix.kroneckerMap_apply]

/-- The blow-up matrix of the padded family is the padded blow-up matrix, after reindexing. -/
theorem reindex_blowupMatrix_padMatrix [Fintype ι] (A : ι → Matrix m n K) {d : ℕ} (X : ι → Matrix (Fin d) (Fin d) K) :
    Matrix.reindex (Equiv.sumProdDistrib m m₀ (Fin d)) (Equiv.sumProdDistrib n n₀ (Fin d))
        (blowupMatrix (fun i => padMatrix m₀ n₀ (A i)) X) =
      padMatrix (m₀ × Fin d) (n₀ × Fin d) (blowupMatrix A X) := by
  ext (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) <;>
    simp [blowupMatrix, padMatrix, Matrix.reindex_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply]

/-- **A certificate for the padded space is one for the original space**: with the same blow-up coefficients `X`,
`Σᵢ (pad Aᵢ) ⊗ Xᵢ` has the Wong certificate in `(pad 𝒜)^{d}` iff `Σᵢ Aᵢ ⊗ Xᵢ` has it in `𝒜^{d}`. -/
theorem isWongCertificate_blowup_padMatrix_iff [Fintype ι] [Fintype m] [Fintype n] [Fintype m₀] [Fintype n₀]
    (A : ι → Matrix m n K) {d : ℕ} (X : ι → Matrix (Fin d) (Fin d) K) :
    IsWongCertificate (blowupMatrix (fun i => padMatrix m₀ n₀ (A i)) X) (blowup (fun i => padMatrix m₀ n₀ (A i)) d) ↔
      IsWongCertificate (blowupMatrix A X) (blowup A d) := by
  rw [← isWongCertificate_reindex_iff (Equiv.sumProdDistrib m m₀ (Fin d)) (Equiv.sumProdDistrib n n₀ (Fin d)),
    reindex_blowupMatrix_padMatrix]
  have hfam : (fun x => Matrix.reindex (Equiv.sumProdDistrib m m₀ (Fin d)) (Equiv.sumProdDistrib n n₀ (Fin d))
      (blowup (fun i => padMatrix m₀ n₀ (A i)) d x)) = fun x => padMatrix (m₀ × Fin d) (n₀ × Fin d) (blowup A d x) :=
    funext fun x => reindex_blowup_padMatrix A d x
  rw [hfam]
  exact isWongCertificate_padMatrix_iff (blowupMatrix_mem_span A X)

end BlowUpPad

end ShortestVectorLIP.ShrunkSubspace
