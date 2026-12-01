import ShortestVectorLIP.ShrunkSubspace.BlowUp

/-!
# Mechanical facts about blow-ups for [IQS18] Thm. 5.1 and Lemma 4.1

Blow-ups are `𝒜^{d} = 𝒜 ⊗ M(d)` with the blow-up factor second (`ShrunkSubspace.Defs`), so vectors of the blown-up
space are functions on `n × Fin d`. This file adds the facts used by the rank-increment step ([IQS18] Thm. 5.1,
[IQS17] Algorithm 2) and by the window procedure and the blow-up reduction ([IQS18] Lemma 4.1, Lemma 5.2).

* `kronecker_mulVec_tensorWith`, `kronecker_one_mulVec_tensorWith`, `kronecker_single_mulVec_tensorWith`:
  `(M ⊗ Y)(v ⊗ e_c) = (M v) ⊗ (Y e_c)`.
* `range_kronecker_one`, `rank_kronecker_one`: `im (A ⊗ I_{d'}) = im A ⊗ K^{d'}`, so `rk (A ⊗ I_{d'}) = d' rk A`
  ([IQS18] p. 14: "`A' = A ⊗ I_{d'}` is a matrix of rank `rdd'`").
* `kronecker_mem_span_blowup`: `A ∈ 𝒜 ⇒ A ⊗ Y ∈ 𝒜^{d'}`, in particular `A ⊗ I_{d'} ∈ 𝒜^{d'}`.
* `blowupAssoc`, `reindex_blowup_blowup`, `mem_span_blowup_blowup_iff`: the reindexing `(𝒜^{d})^{d'} ≅ 𝒜^{dd'}`
  ([IQS18] p. 14: "`A' ∈ 𝒜^{d'} = ℬ^{dd'}`"), via `(m × Fin d) × Fin d' ≃ m × Fin (d d')`;
  `reindex_blowupMatrix_kronecker` gives the coefficients, and `mem_span_blowup_iff_exists_blowupMatrix` says that every
  matrix of a blow-up is of the form `Σᵢ Aᵢ ⊗ Xᵢ`.
* `blowupMatrix_submatrix`, `submatrix_mem_span_blowup`: windows and restrictions of blow-up matrices are blow-up
  matrices of the restricted spaces ([IQS18] p. 12–13 windows; Lemma 5.2: the `(d − 1)n × (d − 1)n` sub-matrix
  corresponding to `ℬ^{d−1}`).
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module
open scoped Kronecker

section KroneckerMulVec

variable {K : Type*} [Field K] {m n : Type*} [Fintype n] {d : ℕ}

/-- `(M ⊗ Y)(v ⊗ e_c) = (M v) ⊗ Y e_c`, coordinatewise. -/
theorem kronecker_mulVec_tensorWith (M : Matrix m n K) (Y : Matrix (Fin d) (Fin d) K) (c : Fin d) (v : n → K) :
    (M ⊗ₖ Y) *ᵥ tensorWith c v = fun x => Y x.2 c * (M *ᵥ v) x.1 := by
  funext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, tensorWith, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single c (fun k _ hk => by simp [hk]) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [ite_true]
  ring

/-- `(M ⊗ I)(v ⊗ e_c) = (M v) ⊗ e_c`. -/
theorem kronecker_one_mulVec_tensorWith (M : Matrix m n K) (c : Fin d) (v : n → K) :
    (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) K)) *ᵥ tensorWith c v = tensorWith c (M *ᵥ v) := by
  rw [kronecker_mulVec_tensorWith]
  funext ⟨a, b⟩
  by_cases h : b = c
  · subst h
    simp [tensorWith]
  · simp [tensorWith, h, Matrix.one_apply_ne h]

/-- `(M ⊗ E_{ab})(v ⊗ e_c) = (M v) ⊗ e_a` if `b = c`, and `0` otherwise. -/
theorem kronecker_single_mulVec_tensorWith (M : Matrix m n K) (a b c : Fin d) (v : n → K) :
    (M ⊗ₖ Matrix.single a b (1 : K)) *ᵥ tensorWith c v = if b = c then tensorWith a (M *ᵥ v) else 0 := by
  rw [kronecker_mulVec_tensorWith]
  funext ⟨x, y⟩
  by_cases hbc : b = c
  · subst hbc
    by_cases hy : y = a
    · subst hy
      simp [tensorWith]
    · simp [tensorWith, hy, Ne.symm hy]
  · simp [hbc]

/-- `(M ⊗ I) w = Σ_k (M w(·, k)) ⊗ e_k`. -/
theorem kronecker_one_mulVec (M : Matrix m n K) (w : n × Fin d → K) :
    (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) K)) *ᵥ w = ∑ k, tensorWith k (M *ᵥ sliceMap k w) := by
  conv_lhs => rw [← sum_tensorWith_sliceMap w]
  rw [Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun k _ => kronecker_one_mulVec_tensorWith M k _

/-- `im (A ⊗ I_d) = im A ⊗ K^d`. -/
theorem range_kronecker_one [Fintype m] (M : Matrix m n K) (d : ℕ) :
    LinearMap.range (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) K)).mulVecLin = tensorUp (LinearMap.range M.mulVecLin) d := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, kronecker_one_mulVec]
    exact Submodule.sum_mem _ fun k _ => tensorWith_mem_tensorUp k ⟨sliceMap k w, rfl⟩
  · intro w hw
    have hk : ∀ k, ∃ u, M *ᵥ u = sliceMap k w := fun k => sliceMap_mem_of_mem_tensorUp hw k
    choose u hu using hk
    refine ⟨∑ k, tensorWith k (u k), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_sum]
    conv_rhs => rw [← sum_tensorWith_sliceMap w]
    exact Finset.sum_congr rfl fun k _ => by rw [kronecker_one_mulVec_tensorWith, hu]

/-- `rk (A ⊗ I_d) = d · rk A` ([IQS18] p. 14). -/
theorem rank_kronecker_one [Fintype m] (M : Matrix m n K) (d : ℕ) :
    (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) K)).rank = d * M.rank := by
  rw [Matrix.rank, range_kronecker_one, finrank_tensorUp, Matrix.rank]

/-- `u ⊗ e_c ∈ U ⊗ K^d` iff `u ∈ U`. -/
theorem tensorWith_mem_tensorUp_iff {U : Submodule K (m → K)} (c : Fin d) (u : m → K) :
    tensorWith c u ∈ tensorUp U d ↔ u ∈ U := by
  refine ⟨fun h => ?_, tensorWith_mem_tensorUp c⟩
  have := sliceMap_mem_of_mem_tensorUp h c
  rwa [sliceMap_tensorWith_self] at this

end KroneckerMulVec

section Span

variable {K : Type*} [Field K] {ι m n : Type*}

/-- `A₀ ∈ 𝒜 ⇒ A₀ ⊗ Y ∈ 𝒜^{d}` for every `Y ∈ M(d)`; in particular `A₀ ⊗ I_d ∈ 𝒜^{d}` ([IQS18] p. 14). -/
theorem kronecker_mem_span_blowup {A : ι → Matrix m n K} {A₀ : Matrix m n K} (hA₀ : A₀ ∈ Submodule.span K (Set.range A))
    {d : ℕ} (Y : Matrix (Fin d) (Fin d) K) : A₀ ⊗ₖ Y ∈ Submodule.span K (Set.range (blowup A d)) := by
  induction hA₀ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨i, rfl⟩ := hB
    rw [kronecker_eq_sum_smul_blowup]
    exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j, k), rfl⟩)
  | zero =>
    rw [zero_kronecker]
    exact zero_mem _
  | add B C _ _ hB hC =>
    rw [add_kronecker]
    exact add_mem hB hC
  | smul c B _ hB =>
    rw [smul_kronecker]
    exact Submodule.smul_mem _ c hB

end Span

section Reindex

variable {K : Type*} [Field K] {ι m n : Type*}

/-- The reindexing `(m × Fin d) × Fin d' ≃ m × Fin (d d')` of a double blow-up. -/
def blowupAssoc (m : Type*) (d d' : ℕ) : (m × Fin d) × Fin d' ≃ m × Fin (d * d') :=
  (Equiv.prodAssoc m (Fin d) (Fin d')).trans (Equiv.prodCongr (Equiv.refl m) finProdFinEquiv)

/-- The reindexing of the spanning family: `((i, j, k), j', k') ↦ (i, (j, j'), (k, k'))`. -/
def blowupFamilyAssoc (ι : Type*) (d d' : ℕ) :
    (ι × Fin d × Fin d) × Fin d' × Fin d' ≃ ι × Fin (d * d') × Fin (d * d') where
  toFun x := (x.1.1, finProdFinEquiv (x.1.2.1, x.2.1), finProdFinEquiv (x.1.2.2, x.2.2))
  invFun y := ((y.1, (finProdFinEquiv.symm y.2.1).1, (finProdFinEquiv.symm y.2.2).1),
    (finProdFinEquiv.symm y.2.1).2, (finProdFinEquiv.symm y.2.2).2)
  left_inv x := by
    obtain ⟨⟨i, j, k⟩, j', k'⟩ := x
    simp only [Equiv.symm_apply_apply]
  right_inv y := by
    obtain ⟨i, b, c⟩ := y
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

omit [Field K] in
/-- `E_{jk}(b₁, c₁) E_{j'k'}(b₂, c₂) = E_{(j,j'),(k,k')}((b₁,b₂), (c₁,c₂))`. -/
theorem single_mul_single_finProdFinEquiv [Field K] {d d' : ℕ} (j k b₁ c₁ : Fin d) (j' k' b₂ c₂ : Fin d') :
    Matrix.single j k (1 : K) b₁ c₁ * Matrix.single j' k' (1 : K) b₂ c₂ =
      Matrix.single (finProdFinEquiv (j, j')) (finProdFinEquiv (k, k')) (1 : K) (finProdFinEquiv (b₁, b₂))
        (finProdFinEquiv (c₁, c₂)) := by
  simp only [Matrix.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h1 : j = b₁ <;> by_cases h2 : k = c₁ <;> by_cases h3 : j' = b₂ <;> by_cases h4 : k' = c₂ <;>
    simp [h1, h2, h3, h4]

/-- The blow-up of a blow-up is a blow-up: `(Aᵢ ⊗ E_{jk}) ⊗ E_{j'k'} = Aᵢ ⊗ E_{(j,j'),(k,k')}` after reindexing
`(m × Fin d) × Fin d' ≃ m × Fin (d d')`. -/
theorem reindex_blowup_blowup (A : ι → Matrix m n K) (d d' : ℕ) (x : (ι × Fin d × Fin d) × Fin d' × Fin d') :
    Matrix.reindex (blowupAssoc m d d') (blowupAssoc n d d') (blowup (blowup A d) d' x) =
      blowup A (d * d') (blowupFamilyAssoc ι d d' x) := by
  obtain ⟨⟨i, j, k⟩, j', k'⟩ := x
  ext ⟨a, b⟩ ⟨a', c⟩
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨c₁, c₂⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blowup, blowupAssoc, blowupFamilyAssoc, Equiv.coe_fn_mk,
    Matrix.kroneckerMap_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.symm_apply_apply, Equiv.prodAssoc_symm_apply]
  rw [mul_assoc, single_mul_single_finProdFinEquiv]

/-- **`(𝒜^{d})^{d'} ≅ 𝒜^{dd'}`** ([IQS18] p. 14): a matrix lies in the double blow-up iff its reindexing lies in the
`dd'` blow-up. -/
theorem mem_span_blowup_blowup_iff (A : ι → Matrix m n K) (d d' : ℕ)
    (B : Matrix ((m × Fin d) × Fin d') ((n × Fin d) × Fin d') K) :
    B ∈ Submodule.span K (Set.range (blowup (blowup A d) d')) ↔
      Matrix.reindex (blowupAssoc m d d') (blowupAssoc n d d') B ∈
        Submodule.span K (Set.range (blowup A (d * d'))) := by
  set R := Matrix.reindexLinearEquiv K K (blowupAssoc m d d') (blowupAssoc n d d') with hR
  have hfam : (fun x => R (blowup (blowup A d) d' x)) = blowup A (d * d') ∘ blowupFamilyAssoc ι d d' := by
    funext x
    exact reindex_blowup_blowup A d d' x
  have hspan : Submodule.span K (Set.range (blowup A (d * d'))) =
      (Submodule.span K (Set.range (blowup (blowup A d) d'))).map (R : _ →ₗ[K] _) := by
    rw [Submodule.map_span, ← Set.range_comp]
    change _ = Submodule.span K (Set.range fun x => R (blowup (blowup A d) d' x))
    rw [hfam, Set.range_comp, (blowupFamilyAssoc ι d d').range_eq_univ, Set.image_univ]
  rw [hspan, Submodule.mem_map_equiv]
  change _ ↔ R.symm (R B) ∈ _
  rw [LinearEquiv.symm_apply_apply]

/-- **Coefficients after reindexing**: `(Σᵢ Aᵢ ⊗ Xᵢ) ⊗ Y`, reindexed to `ℬ^{dd'}`, is `Σᵢ Aᵢ ⊗ (Xᵢ ⊗ Y)` with
`Xᵢ ⊗ Y ∈ M(d d')` reindexed by `Fin d × Fin d' ≃ Fin (d d')`. -/
theorem reindex_blowupMatrix_kronecker [Fintype ι] (A : ι → Matrix m n K) {d d' : ℕ}
    (X : ι → Matrix (Fin d) (Fin d) K) (Y : Matrix (Fin d') (Fin d') K) :
    Matrix.reindex (blowupAssoc m d d') (blowupAssoc n d d') (blowupMatrix A X ⊗ₖ Y) =
      blowupMatrix A (fun i => Matrix.reindex finProdFinEquiv finProdFinEquiv (X i ⊗ₖ Y)) := by
  ext ⟨a, b⟩ ⟨a', c⟩
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨c₁, c₂⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blowupMatrix, blowupAssoc, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
    Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.symm_apply_apply, Equiv.prodAssoc_symm_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

/-- **Every matrix of the blow-up is a blow-up matrix**: `M ∈ 𝒜^{d}` iff `M = Σᵢ Aᵢ ⊗ Xᵢ` for some `X`. -/
theorem mem_span_blowup_iff_exists_blowupMatrix [Fintype ι] (A : ι → Matrix m n K) {d : ℕ}
    (M : Matrix (m × Fin d) (n × Fin d) K) :
    M ∈ Submodule.span K (Set.range (blowup A d)) ↔ ∃ X : ι → Matrix (Fin d) (Fin d) K, M = blowupMatrix A X := by
  classical
  refine ⟨fun hM => ?_, fun ⟨X, hX⟩ => hX ▸ blowupMatrix_mem_span A X⟩
  induction hM using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨⟨i, j, k⟩, rfl⟩ := hB
    refine ⟨Pi.single i (Matrix.single j k 1), ?_⟩
    rw [blowupMatrix, Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp [blowup]
  | zero => exact ⟨0, by simp [blowupMatrix]⟩
  | add B C _ _ hB hC =>
    obtain ⟨X, rfl⟩ := hB
    obtain ⟨Y, rfl⟩ := hC
    exact ⟨X + Y, by simp [blowupMatrix, Matrix.kronecker_add, Finset.sum_add_distrib]⟩
  | smul c B _ hB =>
    obtain ⟨X, rfl⟩ := hB
    exact ⟨c • X, by simp [blowupMatrix, Matrix.kronecker_smul, Finset.smul_sum]⟩

end Reindex

section Windows

variable {K : Type*} [Field K] {ι m n m' n' : Type*} [Fintype ι] {d d₀ : ℕ}

/-- **Windows and restrictions are blow-ups of restricted spaces.** Restricting the rows to `f × g` and the columns to
`f' × g` (`g : Fin d₀ → Fin d`) of `Σᵢ Aᵢ ⊗ Xᵢ` gives `Σᵢ Aᵢ[f, f'] ⊗ Xᵢ[g, g]`. -/
theorem blowupMatrix_submatrix (A : ι → Matrix m n K) (X : ι → Matrix (Fin d) (Fin d) K) (f : m' → m) (f' : n' → n)
    (g : Fin d₀ → Fin d) :
    (blowupMatrix A X).submatrix (Prod.map f g) (Prod.map f' g) =
      blowupMatrix (fun i => (A i).submatrix f f') (fun i => (X i).submatrix g g) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [blowupMatrix, Matrix.sum_apply]

omit [Fintype ι] in
/-- A restriction of a matrix of the blow-up `𝒜^{d}` (rows `f × g`, columns `f' × g`) lies in the blow-up `𝒜'^{d₀}` of
the restricted space `𝒜' = ⟨Aᵢ[f, f']⟩`. -/
theorem submatrix_mem_span_blowup (A : ι → Matrix m n K) {B : Matrix (m × Fin d) (n × Fin d) K}
    (hB : B ∈ Submodule.span K (Set.range (blowup A d))) (f : m' → m) (f' : n' → n) (g : Fin d₀ → Fin d) :
    B.submatrix (Prod.map f g) (Prod.map f' g) ∈
      Submodule.span K (Set.range (blowup (fun i => (A i).submatrix f f') d₀)) := by
  induction hB using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨⟨i, j, k⟩, rfl⟩ := hB
    have e : (blowup A d (i, j, k)).submatrix (Prod.map f g) (Prod.map f' g) =
        (A i).submatrix f f' ⊗ₖ (Matrix.single j k (1 : K)).submatrix g g := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp [blowup]
    rw [e]
    exact kronecker_mem_span_blowup (Submodule.subset_span ⟨i, rfl⟩) _
  | zero =>
    rw [Matrix.submatrix_zero]
    exact zero_mem _
  | add B C _ _ hB hC =>
    rw [Matrix.submatrix_add]
    exact add_mem hB hC
  | smul c B _ hB =>
    rw [Matrix.submatrix_smul]
    exact Submodule.smul_mem _ c hB

end Windows

end ShortestVectorLIP.ShrunkSubspace
