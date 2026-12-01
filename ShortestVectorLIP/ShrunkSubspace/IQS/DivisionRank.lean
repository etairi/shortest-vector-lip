import ShortestVectorLIP.ShrunkSubspace.IQS.CyclicAlgebra

/-!
# Block expansions over a division ring have rank divisible by `d` ([IQS17] Claim 5.5)

Let `D` be a division ring and `ψ : D →+* M(d, K)` a ring homomorphism into the `d × d` matrices over a field `K`.
The *block expansion* `blockMat ψ N` of a matrix `N` over `D` replaces every entry `N a b` by the `d × d` block
`ψ (N a b)`. We prove that its `K`-rank is `d` times the rank of `N` over `D` (`rank_blockMat`); in particular it is
divisible by `d` (`dvd_rank_blockMat`).

This is the generic core of [IQS17] Claim 5.5 (Ivanyos–Qiao–Subrahmanyam, arXiv 1508.00690, p. 16–17, in the proof of
Lemma 5.4): "Every matrix in `M(n, 𝔽) ⊗ D′ ⊂ M(d, 𝕂(Y))` has rank (as a matrix over `𝕂(Y)`) divisible by `d`", where
`D′` is a central division algebra given inside `M(d, 𝕂(Y))` and the tensor product sits in
`M(n, 𝔽) ⊗ M(d, 𝕂(Y)) = M(nd, 𝕂(Y))`. The paper deduces the claim from `D′ ⊗ D′ᵒᵖ ≅ M(d², 𝕂(Z))`
([Lam91, Cor. 15.5]), which makes the image of the matrix a `D′ᵒᵖ`-module. We replace that citation by a rank
factorization over the division ring `D`, which needs neither the centrality nor the finite dimensionality of `D`:

* `blockMat_mul`, `blockMat_one`: the block expansion is multiplicative and unital (and additive: `blockMat_zero`,
  `blockMat_add`).
* `rankD`: the rank of a matrix over `D`, the dimension of the left `D`-span of its rows; `rankD_eq_rank`: over a
  field it is `Matrix.rank`.
* `exists_rank_factorization`: with `s = rankD N`, there are matrices `T`, `M₀`, `T'`, `R` with `N = T * M₀`,
  `M₀ = T' * N` and `M₀ * R = 1`, where `M₀` has `s` rows (a basis of the row space).
* `rank_blockMat`: `rank (blockMat ψ N) = d * rankD N`. The block expansion of `M₀` has `s d` rows and a right
  inverse `blockMat ψ R`, so its rank is `s d`; and `blockMat ψ N = blockMat ψ T * blockMat ψ M₀`,
  `blockMat ψ M₀ = blockMat ψ T' * blockMat ψ N` show that `blockMat ψ N` has the same rank.
* `dvd_rank_blockMat`: `d ∣ rank (blockMat ψ N)`.

## [IQS17] Claim 5.5 for the explicit cyclic division algebra

The last section applies this to the division algebra `D'` of `CyclicAlgebra.lean` (the `K(Z)`-span of the
explicit basis `Γ` of [IQS17] Prop. 4.4, with the division ring structure `iqsD'DivisionRing`) and the inclusion
`D' ↪ M(d, K(Y))`:

* `iqs_claim55`: a matrix over `K(Y)` all of whose `d × d` blocks lie in `D'` has `K(Y)`-rank divisible by `d`;
* `iqs_claim55_kronecker`: the same for `Σᵢ Bᵢ ⊗ Cᵢ` with `Bᵢ` over `K(Z)` and `Cᵢ ∈ D'` (the paper's
  `M(n, F) ⊗ D′`);
* `iqs_claim55_gamma`: the form used in [IQS17] Lemma 5.4 (Algorithm 1, line 5): `Σᵢ Σ_p μ_{ip} Bᵢ ⊗ Γ_p` with
  `Bᵢ` and `μ_{ip}` in `K(Z)` (e.g. rational numbers) has rank divisible by `d`, hence at least `r d` as soon as
  it exceeds `(r − 1) d` (`iqs_le_rank_of_claim55`).
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module

variable {D : Type*} [DivisionRing D] {K : Type*} [Field K] {d : ℕ}

section BlockMat

/-- The block expansion of a matrix over `D` under `ψ`: its `(a, b)` block is `ψ (N a b)`. -/
def blockMat (ψ : D →+* Matrix (Fin d) (Fin d) K) {m n : Type*} (N : Matrix m n D) :
    Matrix (m × Fin d) (n × Fin d) K :=
  Matrix.of fun p q => ψ (N p.1 q.1) p.2 q.2

/-- The entry of a block expansion at `((a, k), (b, l))` is the `(k, l)` entry of `ψ (N a b)`. -/
@[simp]
theorem blockMat_apply (ψ : D →+* Matrix (Fin d) (Fin d) K) {m n : Type*} (N : Matrix m n D)
    (p : m × Fin d) (q : n × Fin d) : blockMat ψ N p q = ψ (N p.1 q.1) p.2 q.2 :=
  rfl

/-- The block expansion is multiplicative. -/
theorem blockMat_mul (ψ : D →+* Matrix (Fin d) (Fin d) K) {m n o : Type*} [Fintype n]
    (N : Matrix m n D) (N' : Matrix n o D) : blockMat ψ (N * N') = blockMat ψ N * blockMat ψ N' := by
  ext p q
  simp only [blockMat_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply, Fintype.sum_prod_type]

/-- The block expansion of the identity matrix is the identity matrix. -/
theorem blockMat_one (ψ : D →+* Matrix (Fin d) (Fin d) K) {m : Type*} [Fintype m] [DecidableEq m] :
    blockMat ψ (1 : Matrix m m D) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [blockMat_apply]
  by_cases h : i = j
  · subst h
    simp [Matrix.one_apply]
  · simp [h]

/-- The block expansion of the zero matrix is zero. -/
@[simp]
theorem blockMat_zero (ψ : D →+* Matrix (Fin d) (Fin d) K) {m n : Type*} :
    blockMat ψ (0 : Matrix m n D) = 0 := by
  ext p q
  simp

/-- The block expansion is additive. -/
@[simp]
theorem blockMat_add (ψ : D →+* Matrix (Fin d) (Fin d) K) {m n : Type*} (N N' : Matrix m n D) :
    blockMat ψ (N + N') = blockMat ψ N + blockMat ψ N' := by
  ext p q
  simp

end BlockMat

section RankD

/-- The rank of a matrix over a division ring: the dimension of the left `D`-span of its rows. -/
noncomputable def rankD {m n : Type*} [Fintype m] (N : Matrix m n D) : ℕ :=
  finrank D (LinearMap.range (Matrix.vecMulLinear N))

/-- Over a field, `rankD` is the usual rank of a matrix. -/
theorem rankD_eq_rank {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n] (N : Matrix m n F) :
    rankD N = N.rank := by
  rw [rankD, range_vecMulLinear, Matrix.rank_eq_finrank_span_row]

/-- Rank factorization over a division ring (the rank normal form in factored form). With `s = rankD N`, the
rows of `M₀` (an `s × n` matrix) form a basis of the left row space of `N`: `N = T * M₀` expresses the rows of `N`
in this basis, `M₀ = T' * N` expresses the basis through the rows of `N`, and `M₀ * R = 1` because the rows of `M₀`
are linearly independent. -/
theorem exists_rank_factorization {m n : Type*} [Fintype m] [Fintype n] (N : Matrix m n D) :
    ∃ (T : Matrix m (Fin (rankD N)) D) (M₀ : Matrix (Fin (rankD N)) n D)
      (T' : Matrix (Fin (rankD N)) m D) (R : Matrix n (Fin (rankD N)) D),
      N = T * M₀ ∧ M₀ = T' * N ∧ M₀ * R = 1 := by
  classical
  -- a basis of the row space `W` of `N`
  let b : Basis (Fin (rankD N)) D (LinearMap.range (Matrix.vecMulLinear N)) :=
    Module.finBasis D (LinearMap.range (Matrix.vecMulLinear N))
  have hrow : ∀ a, N.row a ∈ LinearMap.range (Matrix.vecMulLinear N) := fun a =>
    LinearMap.mem_range.mpr ⟨Pi.single a 1, single_one_vecMul a N⟩
  have hb : ∀ t, ∃ v : m → D, v ᵥ* N = (b t : n → D) := fun t => LinearMap.mem_range.mp (b t).2
  -- the rows of `M₀` are the basis vectors, the rows of `T` the coordinates of the rows of `N`
  let M₀ : Matrix (Fin (rankD N)) n D := Matrix.of fun t => (b t : n → D)
  let T : Matrix m (Fin (rankD N)) D := Matrix.of fun a t => b.repr ⟨N.row a, hrow a⟩ t
  let T' : Matrix (Fin (rankD N)) m D := Matrix.of fun t => (hb t).choose
  -- `v ↦ v ᵥ* M₀` is injective, so it has a left inverse `g`
  have hli : LinearIndependent D M₀.row := by
    have h := b.linearIndependent.map' (LinearMap.range (Matrix.vecMulLinear N)).subtype
      (Submodule.ker_subtype _)
    have e : M₀.row = (LinearMap.range (Matrix.vecMulLinear N)).subtype ∘ b := rfl
    rw [e]
    exact h
  have hinj : LinearMap.ker (Matrix.vecMulLinear M₀) = ⊥ := by
    rw [LinearMap.ker_eq_bot, Matrix.coe_vecMulLinear]
    exact Matrix.vecMul_injective_iff.mpr hli
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  refine ⟨T, M₀, T', LinearMap.toMatrixRight' g, ?_, ?_, ?_⟩
  · ext a j
    have h := congrArg (fun w : LinearMap.range (Matrix.vecMulLinear N) => (w : n → D) j)
      (b.sum_repr ⟨N.row a, hrow a⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_apply]
    simp only [T, M₀, Matrix.of_apply]
    exact h.symm
  · ext t j
    rw [Matrix.mul_apply]
    simp only [T', M₀, Matrix.of_apply]
    exact (congrFun (hb t).choose_spec j).symm
  · apply Matrix.toLinearMapRight'.injective
    have h1 : Matrix.toLinearMapRight' (LinearMap.toMatrixRight' g) = g :=
      LinearMap.toMatrixRight'.symm_apply_apply g
    have h2 : Matrix.toLinearMapRight' M₀ = Matrix.vecMulLinear M₀ := LinearMap.ext fun _ => rfl
    rw [Matrix.toLinearMapRight'_mul, h1, h2, hg, Matrix.toLinearMapRight'_one]

end RankD

section RankBlockMat

/-- **[IQS17] Claim 5.5, generic form.** The `K`-rank of the block expansion of a matrix over a division ring `D`
under a ring homomorphism `ψ : D →+* M(d, K)` is `d` times its rank over `D`. -/
theorem rank_blockMat (ψ : D →+* Matrix (Fin d) (Fin d) K) {m n : Type*} [Fintype m] [Fintype n]
    (N : Matrix m n D) : (blockMat ψ N).rank = d * rankD N := by
  obtain ⟨T, M₀, T', R, h1, h2, h3⟩ := exists_rank_factorization N
  have e1 : blockMat ψ N = blockMat ψ T * blockMat ψ M₀ := by rw [← blockMat_mul, ← h1]
  have e2 : blockMat ψ M₀ = blockMat ψ T' * blockMat ψ N := by rw [← blockMat_mul, ← h2]
  have e3 : blockMat ψ M₀ * blockMat ψ R = 1 := by rw [← blockMat_mul, h3, blockMat_one]
  have hcard : Fintype.card (Fin (rankD N) × Fin d) = d * rankD N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  have hN1 : (blockMat ψ N).rank ≤ (blockMat ψ M₀).rank := by
    rw [e1]
    exact Matrix.rank_mul_le_right _ _
  have hN2 : (blockMat ψ M₀).rank ≤ (blockMat ψ N).rank := by
    rw [e2]
    exact Matrix.rank_mul_le_right _ _
  apply le_antisymm
  · calc (blockMat ψ N).rank ≤ (blockMat ψ M₀).rank := hN1
      _ ≤ Fintype.card (Fin (rankD N) × Fin d) := Matrix.rank_le_card_height _
      _ = d * rankD N := hcard
  · calc d * rankD N = Fintype.card (Fin (rankD N) × Fin d) := hcard.symm
      _ = (blockMat ψ M₀ * blockMat ψ R).rank := by rw [e3, Matrix.rank_one]
      _ ≤ (blockMat ψ M₀).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (blockMat ψ N).rank := hN2

/-- **[IQS17] Claim 5.5.** The `K`-rank of the block expansion of a matrix over a division ring under a ring
homomorphism `ψ : D →+* M(d, K)` is divisible by `d`. -/
theorem dvd_rank_blockMat (ψ : D →+* Matrix (Fin d) (Fin d) K) {m n : Type*} [Fintype m] [Fintype n]
    (N : Matrix m n D) : d ∣ (blockMat ψ N).rank :=
  ⟨rankD N, rank_blockMat ψ N⟩

end RankBlockMat

/-! ### [IQS17] Claim 5.5 for the explicit cyclic division algebra `D'` -/

section Claim55

open scoped Kronecker

variable {F' : Type*} [Field F'] {d' : ℕ} [NeZero d'] {ζ : F'} (hζ : IsPrimitiveRoot ζ d')

/-- **[IQS17] Claim 5.5.** A matrix over `K(Y)` all of whose `d × d` blocks lie in the division algebra `D'` has
`K(Y)`-rank divisible by `d`. -/
theorem iqs_claim55 {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix (m × Fin d') (n × Fin d') (RatFunc (RatFunc F')))
    (hM : ∀ a b, (Matrix.of fun i j => M (a, i) (b, j)) ∈ iqsD' hζ) : d' ∣ M.rank := by
  let _ := iqsD'DivisionRing hζ
  let N : Matrix m n (iqsD' hζ) := Matrix.of fun a b => ⟨Matrix.of fun i j => M (a, i) (b, j), hM a b⟩
  have hN : blockMat (iqsD' hζ).val.toRingHom N = M := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rfl
  rw [← hN]
  exact dvd_rank_blockMat _ N

omit [NeZero d'] in
/-- The blocks of a Kronecker product `B ⊗ C` are the multiples `B a b • C`. -/
theorem iqs_kronecker_block {m n : Type*} {R : Type*} [CommSemiring R] (B : Matrix m n R)
    (C : Matrix (Fin d') (Fin d') R) (a : m) (b : n) :
    (Matrix.of fun i j => (B ⊗ₖ C) (a, i) (b, j)) = B a b • C := by
  ext i j
  rfl

/-- **[IQS17] Claim 5.5, tensor form**: for matrices `Bᵢ` with entries in `K(Z)` and `Cᵢ ∈ D'`, the `K(Y)`-rank of
`Σᵢ Bᵢ ⊗ Cᵢ ∈ M(n, K(Z)) ⊗ D'` is divisible by `d`. -/
theorem iqs_claim55_kronecker {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    (B : ι → Matrix m n (RatFunc (RatFunc F'))) (hB : ∀ i a b, B i a b ∈ iqsKZ F' d')
    (C : ι → Matrix (Fin d') (Fin d') (RatFunc (RatFunc F'))) (hC : ∀ i, C i ∈ iqsD' hζ) :
    d' ∣ (∑ i, B i ⊗ₖ C i).rank := by
  refine iqs_claim55 hζ _ fun a b => ?_
  have h : (Matrix.of fun i j => (∑ k, B k ⊗ₖ C k) (a, i) (b, j)) = ∑ k, B k a b • C k := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  rw [h]
  exact Subalgebra.sum_mem _ fun k _ => (iqsSpan hζ).smul_mem (⟨B k a b, hB k a b⟩ : iqsKZ F' d') (hC k)

/-- `K(Z)`-combinations of `Γ` lie in `D'`. -/
theorem iqs_sum_smul_gamma_mem (μ : Fin d' × Fin d' → RatFunc (RatFunc F')) (hμ : ∀ p, μ p ∈ iqsKZ F' d') :
    ∑ p, μ p • iqsGammaMat hζ p ∈ iqsD' hζ :=
  Subalgebra.sum_mem _ fun p _ =>
    (iqsSpan hζ).smul_mem (⟨μ p, hμ p⟩ : iqsKZ F' d') (iqsGammaMat_mem_iqsSpan hζ p)

/-- **[IQS17] Claim 5.5 in the form used by Lemma 5.4** (Algorithm 1, line 5): for matrices `Bᵢ` and coefficients
`μ_{ip}` in `K(Z)` (for instance rational numbers), the `K(Y)`-rank of `Σᵢ Σ_p μ_{ip} Bᵢ ⊗ Γ_p` is divisible by
`d`. -/
theorem iqs_claim55_gamma {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    (B : ι → Matrix m n (RatFunc (RatFunc F'))) (hB : ∀ i a b, B i a b ∈ iqsKZ F' d')
    (μ : ι → Fin d' × Fin d' → RatFunc (RatFunc F')) (hμ : ∀ i p, μ i p ∈ iqsKZ F' d') :
    d' ∣ (∑ i, ∑ p, μ i p • (B i ⊗ₖ iqsGammaMat hζ p)).rank := by
  have h : (∑ i, ∑ p, μ i p • (B i ⊗ₖ iqsGammaMat hζ p)) = ∑ i, B i ⊗ₖ ∑ p, μ i p • iqsGammaMat hζ p := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [h]
  exact iqs_claim55_kronecker hζ B hB _ fun i => iqs_sum_smul_gamma_mem hζ (μ i) (hμ i)

omit [NeZero d'] in
/-- Rounding up ([IQS17] Lemma 5.4): a rank divisible by `d` that exceeds `(r − 1) d` is at least `r d`. -/
theorem iqs_le_rank_of_dvd {ρ r : ℕ} (hdvd : d' ∣ ρ) (hρ : (r - 1) * d' < ρ) : r * d' ≤ ρ := by
  obtain ⟨t, rfl⟩ := hdvd
  rcases Nat.eq_zero_or_pos r with hr | hr
  · rw [hr, zero_mul]
    exact Nat.zero_le _
  · have h1 : (r - 1) * d' < t * d' := by rwa [mul_comm d' t] at hρ
    have h2 : r - 1 < t := Nat.lt_of_mul_lt_mul_right h1
    rw [mul_comm d' t]
    exact Nat.mul_le_mul_right _ (by omega)

/-- **[IQS17] Lemma 5.4, rounding step**: if `Σᵢ Σ_p μ_{ip} Bᵢ ⊗ Γ_p` (coefficients in `K(Z)`) has `K(Y)`-rank
greater than `(r − 1) d`, its rank is at least `r d`. -/
theorem iqs_le_rank_of_claim55 {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    (B : ι → Matrix m n (RatFunc (RatFunc F'))) (hB : ∀ i a b, B i a b ∈ iqsKZ F' d')
    (μ : ι → Fin d' × Fin d' → RatFunc (RatFunc F')) (hμ : ∀ i p, μ i p ∈ iqsKZ F' d') {r : ℕ}
    (hr : (r - 1) * d' < (∑ i, ∑ p, μ i p • (B i ⊗ₖ iqsGammaMat hζ p)).rank) :
    r * d' ≤ (∑ i, ∑ p, μ i p • (B i ⊗ₖ iqsGammaMat hζ p)).rank :=
  iqs_le_rank_of_dvd (iqs_claim55_gamma hζ B hB μ hμ) hr

end Claim55

end ShortestVectorLIP.ShrunkSubspace
