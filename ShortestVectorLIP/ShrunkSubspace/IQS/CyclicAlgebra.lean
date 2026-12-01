import ShortestVectorLIP.ShrunkSubspace.IQS.Kummer

/-!
# The explicit cyclic division algebra of [IQS17] Prop. 4.4 and Lemma 4.5

Let `F'` be a field with a primitive `d`-th root of unity `ζ`, `K = F'(X)`, and let `L = F'(Y₁) ⊇ K`, `X = Y₁^d`, be
the Kummer extension of [IQS17] Lemma 4.1 (`Kummer.lean`), with basis `A_k = Y₁^k` (`k < d`), structure constants
`γ_{kij}` (`A_k A_i = Σ_j γ_{kij} A_j`) and the matrices `δ_{ℓij}` of the powers of `σ : Y₁ ↦ ζ Y₁`
(`σ^ℓ(A_i) = Σ_j δ_{ℓij} A_j`). Let `Y` be a new variable and `Z = Y^d`. [IQS17] Prop. 4.4 (= [IQS18] Prop. 4.2),
specialized to this `L` in [IQS17] Lemma 4.5, constructs a `K(Y)`-basis `Γ` of `M(d, K(Y))` whose `K(Z)`-span is a
central division algebra of index `d` over `K(Z)`:

> the matrix of the action of `A_k` has entries `γ_{kij}` and the matrix of the action of `U^ℓ` has entries
> `Y^ℓ δ_{ℓij}`. Then the action of `U^ℓ A_k` can be obtained as the product of these two matrices. Let `Γ` consist
> of all such `d²` products.

We define `Γ` by exactly these formulas (`iqsActA`, `iqsActU`, `iqsGammaMat`), for `ℓ, k ∈ {0, …, d−1}`. (The paper
lets `ℓ` run over `1, …, d`; since `U^d = Z` acts as the central unit `Y^d`, the two families have the same `K(Z)`-span
and the same `K(Y)`-span.)

The paper derives the properties of `Γ` from the abstract cyclic algebra `D = (L(Z)/K(Z), σ, Z)` and its
representation on a left ideal, and proves that `D` is a division algebra by citing Wedderburn's theorem
([IQS17] Fact 4.3, citing [Lam91, Thm. 14.9 and p. 221]), which we do not have. We prove everything directly for the
matrices, replacing the citation by the skew-polynomial domain argument of `M8-S0.md` §2:

* With `P = leftMulMatrix(Y₁)` (the companion matrix of `T^d − X`) and `Δ = diag(1, ζ, …, ζ^{d−1})`, `Γ_{ℓ,k} =
  Y^ℓ Δ^ℓ P^k` (`iqsGammaMat_eq`), and `Δ P = ζ P Δ`, `Δ^d = 1`, `P^d = X` (`iqsDelta_mul_iqsP`, `iqsDelta_pow_d`,
  `iqsP_pow_d`). Hence the `K(Z)`-span `D'` of `Γ` is closed under products and contains `1` (`iqsD'`, a
  `K(Z)`-subalgebra of `M(d, K(Y))`).
* `Γ` is linearly independent over `K(Y)` by a Vandermonde argument in the distinct `ζ^j`
  (`iqsGammaMat_linearIndependent`); hence it is a `K(Y)`-basis of `M(d, K(Y))` (`iqsGammaBasis`) and a `K(Z)`-basis
  of `D'`, which has dimension `d²` over `K(Z)` (`finrank_iqsD'`, index `d`).
* **Domain.** After clearing a central denominator from `K[Z]`, an element of `D'` is `Σ_{ℓ,k} g_{ℓk}(Y^d) Y^ℓ Δ^ℓ P^k`
  with `g_{ℓk} ∈ K[T]`, a polynomial in `Y` with coefficients in `M(d, K)`. Its coefficient of `Y^e` is
  `Δ^{e mod d} · leftMulMatrix(a)` for an element `a` of the field `L`, hence is zero or invertible
  (`isUnit_or_eq_zero_coeff_iqsNumer`). This is the matrix form of "the leading coefficients of skew polynomials in
  `L[U; σ]` multiply". So leading coefficients of products are products of leading coefficients, and `D'` has no
  zero divisors (`iqsD'_mul_ne_zero`).
* A finite-dimensional algebra without zero divisors over a field is a division ring
  (`divisionRingOfFiniteDimensional`): `iqsD'DivisionRing`. Every nonzero element of `D'` is an invertible matrix
  whose inverse lies in `D'` (`iqsD'_exists_inv`).
* `D'` is central: its centre is `K(Z)` (`iqsD'_mem_center_iff`).

## Main definitions

* `iqsKZ F' d`: the field `K(Z) = K(Y^d)` inside `K(Y) = RatFunc (RatFunc F')`.
* `iqsGamma`, `iqsDelta`: the structure constants `γ_{kij}` and `δ_{ℓij}` of [IQS17] Prop. 4.4.
* `iqsActA`, `iqsActU`, `iqsGammaMat`: the matrices of the actions of `A_k`, `U^ℓ`, `U^ℓ A_k`.
* `iqsD'`: the `K(Z)`-span of `Γ`, as a `K(Z)`-subalgebra of `M(d, K(Y))`.
* `iqsGammaBasis`: `Γ` as a `K(Y)`-basis of `M(d, K(Y))`; `iqsGammaCoord`: its coordinates, by an explicit inverse
  discrete Fourier transform (`iqsGammaCoord_spec`, `iqsGammaBasis_repr`, `kronecker_eq_sum_iqsGammaCoord`: the
  expansion of line 4 of Algorithm 1 of [IQS17]).
* For rank computations by specialization ([IQS17] Prop. 4.8): the injective evaluation
  `iqsMvEval : F'[Y, X] → K(Y)` (`iqsMvEval_injective`), `Γ` over `F'[Y, X]` (`iqsGammaMv`, `iqsGammaMv_map`,
  entries of total degree `≤ d`), and the cleared coordinates `d X Y^{d−1} c_{ℓ,k}(M)` of a matrix over `F'`
  (`iqsCoordNumMv`, `iqsMvEval_iqsCoordNumMv`, total degree `≤ d`).

## References

* [IQS17] G. Ivanyos, Y. Qiao, K. V. Subrahmanyam, *Non-commutative Edmonds' problem and matrix semi-invariants*,
  arXiv:1508.00690v2, §4.3, Fact 4.3, Prop. 4.4, Lemma 4.5.
* [IQS18] G. Ivanyos, Y. Qiao, K. V. Subrahmanyam, *Constructive non-commutative rank computation is in deterministic
  polynomial time*, arXiv:1512.03531v6, Prop. 4.2.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Polynomial Module Matrix

variable {F' : Type*} [Field F'] {d : ℕ} [NeZero d] {ζ : F'}

/-! ### The structure constants and the matrices of [IQS17] Prop. 4.4 -/

section Defs

/-- The structure constants `γ_{kij}` of `L` in the basis `A_k = Y₁^k`: `A_k A_i = Σ_j γ_{kij} A_j`. -/
noncomputable def iqsGamma (hζ : IsPrimitiveRoot ζ d) (k i j : Fin d) : RatFunc F' :=
  (kummerBasis hζ).repr (kummerBasis hζ k * kummerBasis hζ i) j

/-- The entries `δ_{ℓij}` of the matrix of `σ^ℓ` in the basis `A_k = Y₁^k`: `σ^ℓ(A_i) = Σ_j δ_{ℓij} A_j`. -/
noncomputable def iqsDelta (hζ : IsPrimitiveRoot ζ d) (ℓ : ℕ) (i j : Fin d) : RatFunc F' :=
  (kummerBasis hζ).repr ((kummerSigma hζ ^ ℓ) (kummerBasis hζ i)) j

/-- The matrix of the action of `A_k` on the left ideal `D''E` of [IQS17] Prop. 4.4: its `(j, i)` entry is
`γ_{kij}`. -/
noncomputable def iqsActA (hζ : IsPrimitiveRoot ζ d) (k : Fin d) : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F')) :=
  Matrix.of fun j i => algebraMap (RatFunc F') (RatFunc (RatFunc F')) (iqsGamma hζ k i j)

/-- The matrix of the action of `U^ℓ` on the left ideal `D''E` of [IQS17] Prop. 4.4: its `(j, i)` entry is
`Y^ℓ δ_{ℓij}`. -/
noncomputable def iqsActU (hζ : IsPrimitiveRoot ζ d) (ℓ : ℕ) : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F')) :=
  Matrix.of fun j i => RatFunc.X ^ ℓ * algebraMap (RatFunc F') (RatFunc (RatFunc F')) (iqsDelta hζ ℓ i j)

/-- The family `Γ` of [IQS17] Prop. 4.4: the matrices of the actions of `U^ℓ A_k`, `ℓ, k < d`, as products of the
matrices of `U^ℓ` and of `A_k`. -/
noncomputable def iqsGammaMat (hζ : IsPrimitiveRoot ζ d) (p : Fin d × Fin d) :
    Matrix (Fin d) (Fin d) (RatFunc (RatFunc F')) :=
  iqsActU hζ p.1 * iqsActA hζ p.2

/-- The matrix `P` of multiplication by `Y₁` on `L`, in the basis `A_k = Y₁^k`: the companion matrix of `T^d − X`. -/
noncomputable def iqsP (hζ : IsPrimitiveRoot ζ d) : Matrix (Fin d) (Fin d) (RatFunc F') :=
  Algebra.leftMulMatrix (kummerBasis hζ) (kummerY F' d)

/-- The diagonal matrix `Δ = diag(1, ζ, …, ζ^{d−1})`, the matrix of `σ`. -/
noncomputable def iqsDiag (ζ : F') (d : ℕ) : Matrix (Fin d) (Fin d) (RatFunc F') :=
  Matrix.diagonal fun i => algebraMap F' (RatFunc F') (ζ ^ (i : ℕ))

end Defs

/-! ### Explicit formulas -/

section Formulas

variable (hζ : IsPrimitiveRoot ζ d)

/-- `γ_{kij}` explicitly: `1` or `X` when `j = k + i` in `ℤ/d`, else `0`. -/
theorem iqsGamma_eq (k i j : Fin d) :
    iqsGamma hζ k i j = if j = k + i then (if (k : ℕ) + i < d then 1 else RatFunc.X) else 0 := by
  rw [iqsGamma, kummerBasis_mul_repr]
  have hk := k.isLt
  have hi := i.isLt
  have hval : ((k + i : Fin d) : ℕ) = if (k : ℕ) + i < d then (k : ℕ) + i else (k : ℕ) + i - d := by
    rw [Fin.val_add]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (not_lt.1 h), Nat.mod_eq_of_lt (by omega)]
  by_cases h : (k : ℕ) + i < d
  · have e : ((k + i : Fin d) : ℕ) = k + i := by rw [hval, ite_eq_left h]
    simp only [h, ↓reduceIte, Fin.ext_iff, e]
  · have e : ((k + i : Fin d) : ℕ) = k + i - d := by rw [hval, ite_eq_right h]
    simp only [h, ↓reduceIte, Fin.ext_iff, e]
    by_cases hj : (j : ℕ) + d = k + i
    · rw [ite_eq_left hj, ite_eq_left (by omega)]
    · rw [ite_eq_right hj, ite_eq_right (by omega)]

/-- `δ_{ℓij} = ζ^{ℓ i} [i = j]`. -/
theorem iqsDelta_eq (ℓ : ℕ) (i j : Fin d) :
    iqsDelta hζ ℓ i j = if j = i then algebraMap F' (RatFunc F') (ζ ^ (ℓ * i)) else 0 :=
  kummerSigma_pow_repr hζ ℓ i j

/-- `P^k` is the matrix of multiplication by `A_k = Y₁^k`. -/
theorem iqsP_pow (k : ℕ) :
    iqsP hζ ^ k = Algebra.leftMulMatrix (kummerBasis hζ) (kummerY F' d ^ k) := by
  rw [iqsP, map_pow]

/-- The matrix of the action of `A_k` is `P^k`. -/
theorem iqsActA_eq (k : Fin d) :
    iqsActA hζ k = (iqsP hζ ^ (k : ℕ)).map (algebraMap (RatFunc F') (RatFunc (RatFunc F'))) := by
  ext j i
  rw [iqsActA, iqsP_pow, ← kummerBasis_apply hζ k, Matrix.of_apply, Matrix.map_apply,
    Algebra.leftMulMatrix_eq_repr_mul, iqsGamma]

omit [NeZero d] in
/-- `Δ^ℓ = diag(ζ^{ℓ i})`. -/
theorem iqsDiag_pow (ℓ : ℕ) :
    iqsDiag ζ d ^ ℓ = Matrix.diagonal fun i : Fin d => algebraMap F' (RatFunc F') (ζ ^ (ℓ * (i : ℕ))) := by
  rw [iqsDiag, diagonal_pow]
  congr 1
  funext i
  rw [Pi.pow_apply, ← map_pow, ← pow_mul, mul_comm]

/-- The matrix of the action of `U^ℓ` is `Y^ℓ Δ^ℓ`. -/
theorem iqsActU_eq (ℓ : ℕ) :
    iqsActU hζ ℓ =
      (RatFunc.X : RatFunc (RatFunc F')) ^ ℓ • (iqsDiag ζ d ^ ℓ).map (algebraMap (RatFunc F') (RatFunc (RatFunc F'))) := by
  ext j i
  rw [iqsActU, iqsDiag_pow, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, iqsDelta_eq, diagonal_apply,
    smul_eq_mul]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- `Γ_{ℓ,k} = Y^ℓ Δ^ℓ P^k`. -/
theorem iqsGammaMat_eq (p : Fin d × Fin d) :
    iqsGammaMat hζ p = (RatFunc.X : RatFunc (RatFunc F')) ^ (p.1 : ℕ) •
      (iqsDiag ζ d ^ (p.1 : ℕ) * iqsP hζ ^ (p.2 : ℕ)).map (algebraMap (RatFunc F') (RatFunc (RatFunc F'))) := by
  rw [iqsGammaMat, iqsActU_eq, iqsActA_eq, smul_mul_assoc, Matrix.map_mul]

end Formulas

/-! ### The relations `Δ P = ζ P Δ`, `Δ^d = 1`, `P^d = X` -/

section Relations

variable (hζ : IsPrimitiveRoot ζ d)

/-- `Y₁ A_i = A_{i+1}` for `i + 1 < d`, and `Y₁ A_{d−1} = X A₀`. -/
theorem kummerY_mul_kummerBasis (i : Fin d) :
    kummerY F' d * kummerBasis hζ i =
      if h : (i : ℕ) + 1 < d then kummerBasis hζ ⟨i + 1, h⟩
      else algebraMap (RatFunc F') (KummerField F' d) RatFunc.X * kummerBasis hζ ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ := by
  rw [kummerBasis_apply, ← pow_succ']
  split_ifs with h
  · rw [kummerBasis_apply]
  · rw [kummerBasis_apply, pow_zero, mul_one, ← kummerY_pow_eq]
    congr 1
    have := i.isLt
    omega

/-- The entries of `P`: `P_{i+1,i} = 1` for `i + 1 < d`, `P_{0,d−1} = X`, and `0` elsewhere. -/
theorem iqsP_apply (j i : Fin d) :
    iqsP hζ j i = if (i : ℕ) + 1 < d then (if (j : ℕ) = i + 1 then 1 else 0)
      else (if (j : ℕ) = 0 then RatFunc.X else 0) := by
  rw [iqsP, Algebra.leftMulMatrix_eq_repr_mul, kummerY_mul_kummerBasis]
  split_ifs with h hj hj
  · rw [Basis.repr_self, Finsupp.single_apply, ite_eq_left (Fin.ext hj.symm)]
  · rw [Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun e => hj (by rw [← e]))]
  · rw [← Algebra.smul_def, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      ite_eq_left (Fin.ext hj.symm), smul_eq_mul, mul_one]
  · rw [← Algebra.smul_def, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      ite_eq_right (fun e => hj (by rw [← e])), smul_zero]

/-- `Δ P = ζ P Δ`: the matrix form of `σ(Y₁) = ζ Y₁`. -/
theorem iqsDiag_mul_iqsP : iqsDiag ζ d * iqsP hζ = ζ • (iqsP hζ * iqsDiag ζ d) := by
  ext j i
  rw [iqsDiag, diagonal_mul, Matrix.smul_apply, mul_diagonal, iqsP_apply, Algebra.smul_def, ← mul_assoc,
    mul_comm (algebraMap F' (RatFunc F') ζ), mul_assoc, ← map_mul]
  have hi := i.isLt
  split_ifs with h hj hj
  · rw [hj, pow_succ, mul_comm (ζ ^ (i : ℕ)) ζ, mul_one, one_mul]
  · rw [mul_zero, zero_mul]
  · have hi' : (i : ℕ) = d - 1 := by omega
    rw [hj, pow_zero, map_one, one_mul, hi', ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d)),
      hζ.pow_eq_one, map_one, mul_one]
  · rw [mul_zero, zero_mul]

omit [NeZero d] in
/-- `Δ^d = 1`. -/
theorem iqsDiag_pow_d (hζ : IsPrimitiveRoot ζ d) : iqsDiag ζ d ^ d = 1 := by
  rw [iqsDiag_pow, ← diagonal_one]
  congr 1
  funext i
  rw [pow_mul, hζ.pow_eq_one, one_pow, map_one]

/-- `P^d = X`. -/
theorem iqsP_pow_d : iqsP hζ ^ d = algebraMap (RatFunc F') _ RatFunc.X := by
  rw [iqsP_pow, kummerY_pow_eq, AlgHom.commutes]

/-- `Δ P^b = ζ^b P^b Δ`. -/
theorem iqsDiag_mul_iqsP_pow (b : ℕ) : iqsDiag ζ d * iqsP hζ ^ b = (ζ ^ b) • (iqsP hζ ^ b * iqsDiag ζ d) := by
  induction b with
  | zero => rw [pow_zero, pow_zero, one_smul, mul_one, one_mul]
  | succ b ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, iqsDiag_mul_iqsP hζ, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

/-- `Δ^a P^b = ζ^{ab} P^b Δ^a`. -/
theorem iqsDiag_pow_mul_iqsP_pow (a b : ℕ) :
    iqsDiag ζ d ^ a * iqsP hζ ^ b = (ζ ^ (a * b)) • (iqsP hζ ^ b * iqsDiag ζ d ^ a) := by
  induction a with
  | zero => rw [pow_zero, zero_mul, pow_zero, one_smul, mul_one, one_mul]
  | succ a ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, iqsDiag_mul_iqsP_pow hζ, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ', ← pow_add, add_mul, one_mul, add_comm (a * b) b]

end Relations

/-! ### The field `K(Z)`, `Z = Y^d`, and the subalgebra `D'` -/

section Span

/-- The field `K(Z) = K(Y^d) ⊆ K(Y)` of [IQS17] Prop. 4.4, as the image of `Y ↦ Y^d`. -/
noncomputable def iqsKZ (F' : Type*) [Field F'] (d : ℕ) [NeZero d] :
    IntermediateField (RatFunc F') (RatFunc (RatFunc F')) :=
  (kummerExpand (F' := RatFunc F') d).fieldRange

/-- `Z = Y^d ∈ K(Z)`. -/
theorem iqsKZ_Z_mem : (RatFunc.X : RatFunc (RatFunc F')) ^ d ∈ iqsKZ F' d :=
  AlgHom.mem_fieldRange.2 ⟨RatFunc.X, kummerExpand_X d⟩

/-- `K ⊆ K(Z)`. -/
theorem iqsKZ_algebraMap_mem (c : RatFunc F') : algebraMap (RatFunc F') (RatFunc (RatFunc F')) c ∈ iqsKZ F' d :=
  IntermediateField.algebraMap_mem _ c

/-- `F' ⊆ K(Z)`. -/
theorem iqsKZ_algebraMap_F'_mem (c : F') : algebraMap F' (RatFunc (RatFunc F')) c ∈ iqsKZ F' d := by
  rw [IsScalarTower.algebraMap_apply F' (RatFunc F') (RatFunc (RatFunc F'))]
  exact iqsKZ_algebraMap_mem _

/-- Rational numbers lie in `K(Z)` (for the coefficients `μ ∈ S ⊆ ℚ` of [IQS17] Algorithm 1). -/
theorem iqsKZ_ratCast_mem (q : ℚ) : (q : RatFunc (RatFunc F')) ∈ iqsKZ F' d :=
  SubfieldClass.ratCast_mem _ q

/-- The matrices `Y^a Δ^a P^b` for arbitrary exponents `a, b`. -/
noncomputable def iqsGammaN (hζ : IsPrimitiveRoot ζ d) (a b : ℕ) : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F')) :=
  (RatFunc.X : RatFunc (RatFunc F')) ^ a • (iqsDiag ζ d ^ a * iqsP hζ ^ b).map
    (algebraMap (RatFunc F') (RatFunc (RatFunc F')))

variable (hζ : IsPrimitiveRoot ζ d)

/-- `Γ_{ℓ,k} = Y^ℓ Δ^ℓ P^k` with `ℓ, k < d`. -/
theorem iqsGammaMat_eq_iqsGammaN (p : Fin d × Fin d) : iqsGammaMat hζ p = iqsGammaN hζ p.1 p.2 :=
  iqsGammaMat_eq hζ p

omit [NeZero d] in
/-- Mapping a matrix from `K` to `K(Y)` commutes with scalars from `F'`. -/
theorem iqs_map_smul (c : F') (M : Matrix (Fin d) (Fin d) (RatFunc F')) :
    (c • M).map (algebraMap (RatFunc F') (RatFunc (RatFunc F'))) =
      c • M.map (algebraMap (RatFunc F') (RatFunc (RatFunc F'))) :=
  Matrix.map_smul _ c (fun a => by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]) M

/-- Products of the `Y^a Δ^a P^b`: `(Y^a Δ^a P^b)(Y^{a'} Δ^{a'} P^{b'}) = ζ^{−a'b} Y^{a+a'} Δ^{a+a'} P^{b+b'}`. -/
theorem iqsGammaN_mul (a b a' b' : ℕ) :
    iqsGammaN hζ a b * iqsGammaN hζ a' b' = (ζ ^ (a' * b))⁻¹ • iqsGammaN hζ (a + a') (b + b') := by
  have hz : ζ ^ (a' * b) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (NeZero.ne d))
  have hcomm : iqsP hζ ^ b * iqsDiag ζ d ^ a' = (ζ ^ (a' * b))⁻¹ • (iqsDiag ζ d ^ a' * iqsP hζ ^ b) := by
    rw [iqsDiag_pow_mul_iqsP_pow hζ, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hM : iqsDiag ζ d ^ a * iqsP hζ ^ b * (iqsDiag ζ d ^ a' * iqsP hζ ^ b') =
      (ζ ^ (a' * b))⁻¹ • (iqsDiag ζ d ^ (a + a') * iqsP hζ ^ (b + b')) := by
    rw [mul_assoc, ← mul_assoc (iqsP hζ ^ b), hcomm, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_assoc,
      ← pow_add, mul_assoc, ← pow_add]
  rw [iqsGammaN, iqsGammaN, iqsGammaN, smul_mul_smul_comm, ← Matrix.map_mul, hM, iqs_map_smul, smul_comm, ← pow_add]

/-- The `K(Z)`-span `D'` of `Γ`, as a submodule. -/
noncomputable def iqsSpan : Submodule (iqsKZ F' d) (Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))) :=
  Submodule.span (iqsKZ F' d) (Set.range (iqsGammaMat hζ))

/-- The members of `Γ` lie in `D'`. -/
theorem iqsGammaMat_mem_iqsSpan (p : Fin d × Fin d) : iqsGammaMat hζ p ∈ iqsSpan hζ :=
  Submodule.subset_span ⟨p, rfl⟩

/-- `K(Z)`-multiples stay in `D'`. -/
theorem smul_mem_iqsSpan {c : RatFunc (RatFunc F')} (hc : c ∈ iqsKZ F' d)
    {x : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))} (hx : x ∈ iqsSpan hζ) : c • x ∈ iqsSpan hζ :=
  (iqsSpan hζ).smul_mem (⟨c, hc⟩ : iqsKZ F' d) hx

/-- `Y^a Δ^a P^b ∈ D'` for all exponents (reduce with `Δ^d = 1`, `P^d = X`, `Y^d = Z`). -/
theorem iqsGammaN_mem (a b : ℕ) : iqsGammaN hζ a b ∈ iqsSpan hζ := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hY : (RatFunc.X : RatFunc (RatFunc F')) ^ a =
      ((RatFunc.X : RatFunc (RatFunc F')) ^ d) ^ (a / d) * RatFunc.X ^ (a % d) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hΔ : iqsDiag ζ d ^ a = iqsDiag ζ d ^ (a % d) := by
    conv_lhs => rw [← Nat.div_add_mod a d, pow_add, pow_mul, iqsDiag_pow_d hζ, one_pow, one_mul]
  have hP : iqsP hζ ^ b = (RatFunc.X ^ (b / d) : RatFunc F') • iqsP hζ ^ (b % d) := by
    conv_lhs => rw [← Nat.div_add_mod b d, pow_add, pow_mul, iqsP_pow_d hζ, ← map_pow, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  have key : iqsGammaN hζ a b =
      (((RatFunc.X : RatFunc (RatFunc F')) ^ d) ^ (a / d) *
        algebraMap (RatFunc F') (RatFunc (RatFunc F')) (RatFunc.X ^ (b / d))) • iqsGammaN hζ (a % d) (b % d) := by
    rw [iqsGammaN, iqsGammaN, hΔ, hP, mul_smul_comm, Matrix.map_smul' _ _ _ (fun x y => map_mul _ x y), smul_smul,
      smul_smul, hY]
    congr 1
    ring
  have hmem : iqsGammaN hζ (a % d) (b % d) ∈ iqsSpan hζ := by
    have h := iqsGammaMat_mem_iqsSpan hζ (⟨a % d, Nat.mod_lt a hd⟩, ⟨b % d, Nat.mod_lt b hd⟩)
    rwa [iqsGammaMat_eq_iqsGammaN] at h
  rw [key]
  exact smul_mem_iqsSpan hζ (mul_mem (pow_mem iqsKZ_Z_mem _) (iqsKZ_algebraMap_mem _)) hmem

/-- `1 ∈ D'`. -/
theorem one_mem_iqsSpan : (1 : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))) ∈ iqsSpan hζ := by
  have h := iqsGammaN_mem hζ 0 0
  rwa [iqsGammaN, pow_zero, pow_zero, pow_zero, one_smul, mul_one, Matrix.map_one _ (map_zero _) (map_one _)] at h

/-- Products of members of `Γ` lie in `D'`. -/
theorem iqsGammaMat_mul_mem (p q : Fin d × Fin d) : iqsGammaMat hζ p * iqsGammaMat hζ q ∈ iqsSpan hζ := by
  rw [iqsGammaMat_eq_iqsGammaN, iqsGammaMat_eq_iqsGammaN, iqsGammaN_mul, ← algebraMap_smul (RatFunc (RatFunc F'))]
  exact smul_mem_iqsSpan hζ (iqsKZ_algebraMap_F'_mem _) (iqsGammaN_mem hζ _ _)

/-- `D'` is closed under products. -/
theorem mul_mem_iqsSpan {x y : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))} (hx : x ∈ iqsSpan hζ)
    (hy : y ∈ iqsSpan hζ) : x * y ∈ iqsSpan hζ := by
  induction hx using Submodule.span_induction generalizing y with
  | mem x hx' =>
    obtain ⟨p, rfl⟩ := hx'
    induction hy using Submodule.span_induction with
    | mem y hy' =>
      obtain ⟨q, rfl⟩ := hy'
      exact iqsGammaMat_mul_mem hζ p q
    | zero => rw [mul_zero]; exact zero_mem _
    | add y₁ y₂ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | smul c y _ h => rw [mul_smul_comm]; exact (iqsSpan hζ).smul_mem c h
  | zero => rw [zero_mul]; exact zero_mem _
  | add x₁ x₂ _ _ h₁ h₂ => rw [add_mul]; exact add_mem (h₁ hy) (h₂ hy)
  | smul c x _ h => rw [smul_mul_assoc]; exact (iqsSpan hζ).smul_mem c (h hy)

/-- The `K(Z)`-span `D'` of `Γ` is a `K(Z)`-subalgebra of `M(d, K(Y))` ([IQS17] Prop. 4.4). -/
noncomputable def iqsD' : Subalgebra (iqsKZ F' d) (Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))) :=
  (iqsSpan hζ).toSubalgebra (one_mem_iqsSpan hζ) fun _ _ => mul_mem_iqsSpan hζ

/-- Membership in the subalgebra `D'` is membership in the span of `Γ`. -/
theorem mem_iqsD' {x : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))} : x ∈ iqsD' hζ ↔ x ∈ iqsSpan hζ :=
  Iff.rfl

/-- The members of `Γ` lie in the subalgebra `D'`. -/
theorem iqsGammaMat_mem_iqsD' (p : Fin d × Fin d) : iqsGammaMat hζ p ∈ iqsD' hζ :=
  iqsGammaMat_mem_iqsSpan hζ p

end Span

/-! ### `Γ` is a `K(Y)`-basis of `M(d, K(Y))` (Vandermonde) -/

section Basis

variable (hζ : IsPrimitiveRoot ζ d)

/-- The entries of `P^k` are the structure constants: `(P^k)_{ji} = γ_{kij}`. -/
theorem iqsP_pow_apply (k : Fin d) (j i : Fin d) : (iqsP hζ ^ (k : ℕ)) j i = iqsGamma hζ k i j := by
  rw [iqsP_pow, ← kummerBasis_apply hζ k, Algebra.leftMulMatrix_eq_repr_mul, iqsGamma]

/-- **[IQS17] Lemma 4.5, explicitly**: the entry `(j, i)` of `Γ_{ℓ,k}` is the monomial `ζ^{ℓ j} Y^ℓ` or
`ζ^{ℓ j} X Y^ℓ` if `j = k + i` in `ℤ/d` (the second one when `k + i ≥ d`), and `0` otherwise. In particular the
entries are polynomials in `F'[X, Y]` of degree at most `1` in `X` and less than `d` in `Y`. -/
theorem iqsGammaMat_apply (p : Fin d × Fin d) (j i : Fin d) :
    iqsGammaMat hζ p j i =
      if j = p.2 + i then
        RatFunc.X ^ (p.1 : ℕ) * algebraMap F' (RatFunc (RatFunc F')) (ζ ^ ((p.1 : ℕ) * j)) *
          algebraMap (RatFunc F') (RatFunc (RatFunc F')) (if (p.2 : ℕ) + i < d then 1 else RatFunc.X)
      else 0 := by
  rw [iqsGammaMat_eq, Matrix.smul_apply, Matrix.map_apply, iqsDiag_pow, diagonal_mul, iqsP_pow_apply, iqsGamma_eq,
    smul_eq_mul]
  split_ifs with h1 h2 <;>
    simp [IsScalarTower.algebraMap_apply F' (RatFunc F') (RatFunc (RatFunc F')), mul_assoc]

/-- **`Γ` is linearly independent over `K(Y)`** (Vandermonde in the distinct `ζ^j`). -/
theorem iqsGammaMat_linearIndependent : LinearIndependent (RatFunc (RatFunc F')) (iqsGammaMat hζ) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne d)
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  obtain ⟨ℓ₀, k₀⟩ := p
  have hinj : Function.Injective fun j : Fin d => algebraMap F' (RatFunc (RatFunc F')) (ζ ^ (j : ℕ)) := by
    intro j₁ j₂ h
    exact Fin.ext (hζ.pow_inj j₁.isLt j₂.isLt ((algebraMap F' (RatFunc (RatFunc F'))).injective h))
  have key : ∀ j : Fin d, ∑ ℓ : Fin d, c (ℓ, k₀) * RatFunc.X ^ (ℓ : ℕ) *
      algebraMap F' (RatFunc (RatFunc F')) (ζ ^ (j : ℕ)) ^ (ℓ : ℕ) = 0 := by
    intro j
    have h := congrFun (congrFun hc j) (j - k₀)
    rw [Matrix.sum_apply, Fintype.sum_prod_type] at h
    simp only [Matrix.smul_apply, smul_eq_mul, iqsGammaMat_apply, Matrix.zero_apply] at h
    have hsingle : ∀ ℓ : Fin d, (∑ k : Fin d, c (ℓ, k) *
        (if j = k + (j - k₀) then RatFunc.X ^ (ℓ : ℕ) * algebraMap F' (RatFunc (RatFunc F')) (ζ ^ ((ℓ : ℕ) * j)) *
          algebraMap (RatFunc F') (RatFunc (RatFunc F')) (if (k : ℕ) + (j - k₀ : Fin d) < d then 1 else RatFunc.X)
        else 0)) =
        c (ℓ, k₀) * (RatFunc.X ^ (ℓ : ℕ) * algebraMap F' (RatFunc (RatFunc F')) (ζ ^ ((ℓ : ℕ) * j)) *
          algebraMap (RatFunc F') (RatFunc (RatFunc F'))
            (if (k₀ : ℕ) + (j - k₀ : Fin d) < d then 1 else RatFunc.X)) := by
      intro ℓ
      rw [Finset.sum_eq_single k₀]
      · rw [ite_eq_left (by abel)]
      · intro k _ hk
        rw [ite_eq_right (fun e => hk (by
          have e' : k + (j - k₀) = k₀ + (j - k₀) := by rw [← e]; abel
          exact add_right_cancel e')), mul_zero]
      · intro h'
        exact absurd (Finset.mem_univ k₀) h'
    simp only [hsingle] at h
    set w := algebraMap (RatFunc F') (RatFunc (RatFunc F'))
      (if (k₀ : ℕ) + (j - k₀ : Fin d) < d then 1 else RatFunc.X) with hw
    have hw0 : w ≠ 0 := by
      rw [hw, _root_.map_ne_zero]
      split_ifs
      · exact one_ne_zero
      · exact RatFunc.X_ne_zero
    have h' : (∑ ℓ : Fin d, c (ℓ, k₀) * RatFunc.X ^ (ℓ : ℕ) *
        algebraMap F' (RatFunc (RatFunc F')) (ζ ^ (j : ℕ)) ^ (ℓ : ℕ)) * w = 0 := by
      rw [Finset.sum_mul, ← h]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [← map_pow, ← pow_mul, mul_comm (j : ℕ) (ℓ : ℕ)]
      ring
    exact (mul_eq_zero.1 h').resolve_right hw0
  have hv := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hinj key
  have h0 := congrFun hv ℓ₀
  simp only [Pi.zero_apply] at h0
  exact (mul_eq_zero.1 h0).resolve_right (pow_ne_zero _ RatFunc.X_ne_zero)

/-- **[IQS17] Prop. 4.4**: `Γ` is a `K(Y)`-basis of `M(d, K(Y))`. -/
noncomputable def iqsGammaBasis : Basis (Fin d × Fin d) (RatFunc (RatFunc F')) (Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))) :=
  haveI : Nonempty (Fin d × Fin d) := ⟨(⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)⟩
  basisOfLinearIndependentOfCardEqFinrank (iqsGammaMat_linearIndependent hζ)
    (by rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_fin, mul_one])

@[simp] theorem iqsGammaBasis_apply (p : Fin d × Fin d) : iqsGammaBasis hζ p = iqsGammaMat hζ p := by
  simp [iqsGammaBasis]

/-- `Γ` is linearly independent over `K(Z)`. -/
theorem iqsGammaMat_linearIndependent_KZ : LinearIndependent (iqsKZ F' d) (iqsGammaMat hζ) :=
  (iqsGammaMat_linearIndependent hζ).restrict_scalars (by
    intro a b h
    have h' : ((a : RatFunc (RatFunc F')) • (1 : RatFunc (RatFunc F'))) = (b : RatFunc (RatFunc F')) • 1 := h
    rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h'
    exact Subtype.ext h')

/-- `Γ` as a `K(Z)`-basis of `D'`. -/
noncomputable def iqsGammaBasisKZ : Basis (Fin d × Fin d) (iqsKZ F' d) (iqsSpan hζ) :=
  Basis.span (iqsGammaMat_linearIndependent_KZ hζ)

/-- **Index `d`**: `dim_{K(Z)} D' = d²`. -/
theorem finrank_iqsSpan : finrank (iqsKZ F' d) (iqsSpan hζ) = d ^ 2 := by
  rw [finrank_eq_card_basis (iqsGammaBasisKZ hζ), Fintype.card_prod, Fintype.card_fin, sq]

/-- **Index `d`**: the subalgebra `D'` has dimension `d²` over `K(Z)`. -/
theorem finrank_iqsD' : finrank (iqsKZ F' d) (iqsD' hζ) = d ^ 2 := by
  rw [← Subalgebra.finrank_toSubmodule, iqsD', Submodule.toSubalgebra_toSubmodule, finrank_iqsSpan]

/-- `D'` is finite-dimensional over `K(Z)`. -/
instance iqsSpan_finiteDimensional : FiniteDimensional (iqsKZ F' d) (iqsSpan hζ) :=
  FiniteDimensional.span_of_finite _ (Set.finite_range _)

/-- The subalgebra `D'` is finite-dimensional over `K(Z)`. -/
theorem iqsD'_finiteDimensional : FiniteDimensional (iqsKZ F' d) (iqsD' hζ) := by
  rw [← Subalgebra.finiteDimensional_toSubmodule, iqsD', Submodule.toSubalgebra_toSubmodule]
  exact iqsSpan_finiteDimensional hζ

end Basis

/-! ### `D'` is a division algebra: the skew-polynomial domain argument

This replaces [IQS17] Fact 4.3 (which cites [Lam91, Thm. 14.9 and p. 221]). -/

section Domain

variable (hζ : IsPrimitiveRoot ζ d)

/-- `Γ_{ℓ,k} = Y^ℓ Δ^ℓ P^k` over the polynomial ring `K[Y]`. -/
noncomputable def iqsGammaPoly (p : Fin d × Fin d) : Matrix (Fin d) (Fin d) (RatFunc F')[X] :=
  (X : (RatFunc F')[X]) ^ (p.1 : ℕ) • (iqsDiag ζ d ^ (p.1 : ℕ) * iqsP hζ ^ (p.2 : ℕ)).map C

/-- `Γ` over `K[Y]` maps to `Γ` over `K(Y)`. -/
theorem iqsGammaPoly_map (p : Fin d × Fin d) :
    (iqsGammaPoly hζ p).map (algebraMap (RatFunc F')[X] (RatFunc (RatFunc F'))) = iqsGammaMat hζ p := by
  rw [iqsGammaMat_eq, iqsGammaPoly, Matrix.map_smul' _ _ _ (fun x y => map_mul _ x y), Matrix.map_map, map_pow,
    RatFunc.algebraMap_X]
  congr 2

/-- The numerators `Σ_{ℓ,k} g_{ℓk}(Y^d) Y^ℓ Δ^ℓ P^k`, matrices over `K[Y]`: the elements of `D'` with denominators
cleared (the image of the skew polynomial ring `L[U; σ]` under `U ↦ YΔ`). -/
noncomputable def iqsNumer (g : Fin d × Fin d → (RatFunc F')[X]) : Matrix (Fin d) (Fin d) (RatFunc F')[X] :=
  ∑ p, expand (RatFunc F') d (g p) • iqsGammaPoly hζ p

omit [NeZero d] in
/-- The coefficients of `expand d g · Y^ℓ` for `ℓ < d`: only the exponents `e ≡ ℓ (mod d)` occur. -/
theorem iqs_coeff_expand_mul_X_pow {R : Type*} [CommSemiring R] (hd : 0 < d) (g : R[X]) {ℓ : ℕ} (hℓ : ℓ < d)
    (e : ℕ) : (expand R d g * X ^ ℓ).coeff e = if ℓ = e % d then g.coeff (e / d) else 0 := by
  rw [coeff_mul_X_pow', coeff_expand hd]
  by_cases h : ℓ = e % d
  · have h1 : ℓ ≤ e := h ▸ Nat.mod_le e d
    have h2 : e - ℓ = d * (e / d) := by
      have := Nat.div_add_mod e d
      omega
    rw [ite_eq_left h1, h2, ite_eq_left (dvd_mul_right d _), ite_eq_left h,
      Nat.mul_div_cancel_left _ hd]
  · rw [ite_eq_right h]
    by_cases h1 : ℓ ≤ e
    · rw [ite_eq_left h1, ite_eq_right]
      rintro ⟨t, ht⟩
      apply h
      have he : e = ℓ + d * t := by omega
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓ]
    · rw [ite_eq_right h1]

/-- **The coefficients of a numerator** (as a polynomial in `Y` with matrix coefficients): the coefficient of `Y^e`
is `Δ^{e mod d} · leftMulMatrix(a)` with `a = Σ_k [Y^{e div d}] g_{e mod d, k} · Y₁^k ∈ L`. -/
theorem coeff_matPolyEquiv_iqsNumer (g : Fin d × Fin d → (RatFunc F')[X]) (e : ℕ) :
    (matPolyEquiv (iqsNumer hζ g)).coeff e =
      iqsDiag ζ d ^ (e % d) * Algebra.leftMulMatrix (kummerBasis hζ)
        (∑ k : Fin d, (g (⟨e % d, Nat.mod_lt e (Nat.pos_of_ne_zero (NeZero.ne d))⟩, k)).coeff (e / d) •
          kummerBasis hζ k) := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  ext j i
  rw [matPolyEquiv_coeff_apply, iqsNumer, Matrix.sum_apply, finsetSum_coeff, Fintype.sum_prod_type]
  have hterm : ∀ (ℓ k : Fin d), (((expand (RatFunc F') d) (g (ℓ, k)) • iqsGammaPoly hζ (ℓ, k)) j i).coeff e =
      (iqsDiag ζ d ^ (ℓ : ℕ) * iqsP hζ ^ (k : ℕ)) j i *
        (if (ℓ : ℕ) = e % d then (g (ℓ, k)).coeff (e / d) else 0) := by
    intro ℓ k
    rw [Matrix.smul_apply, iqsGammaPoly, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      coeff_mul_C, iqs_coeff_expand_mul_X_pow hd _ ℓ.isLt, mul_comm]
  simp only [hterm]
  rw [Finset.sum_eq_single (⟨e % d, Nat.mod_lt e hd⟩ : Fin d)]
  · simp only [↓reduceIte]
    rw [map_sum, Matrix.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, mul_smul_comm, Matrix.smul_apply, smul_eq_mul, kummerBasis_apply, ← iqsP_pow, mul_comm]
  · intro ℓ _ hℓ
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right (fun h => hℓ (Fin.ext h)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [NeZero d] in
/-- `Δ` is invertible. -/
theorem isUnit_iqsDiag (hζ : IsPrimitiveRoot ζ d) (hd : d ≠ 0) : IsUnit (iqsDiag ζ d) :=
  Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ =>
    ((_root_.map_ne_zero _).2 (pow_ne_zero _ (hζ.ne_zero hd))).isUnit)

/-- **Every coefficient of a numerator is zero or invertible**: the matrix form of "leading coefficients of skew
polynomials in `L[U; σ]` are units of the field `L`". -/
theorem isUnit_or_eq_zero_coeff_iqsNumer (g : Fin d × Fin d → (RatFunc F')[X]) (e : ℕ) :
    IsUnit ((matPolyEquiv (iqsNumer hζ g)).coeff e) ∨ (matPolyEquiv (iqsNumer hζ g)).coeff e = 0 := by
  rw [coeff_matPolyEquiv_iqsNumer]
  set a := ∑ k : Fin d, (g (⟨e % d, Nat.mod_lt e (Nat.pos_of_ne_zero (NeZero.ne d))⟩, k)).coeff (e / d) •
    kummerBasis hζ k
  by_cases ha : a = 0
  · right
    rw [ha, map_zero, mul_zero]
  · left
    exact ((isUnit_iqsDiag hζ (NeZero.ne d)).pow _).mul ((Ne.isUnit ha).map (Algebra.leftMulMatrix (kummerBasis hζ)))

/-- Numerators are additive and linear over `K[Z]` (through `T ↦ Y^d`). -/
theorem iqsNumer_add_smul (a b : (RatFunc F')[X]) (g h : Fin d × Fin d → (RatFunc F')[X]) :
    iqsNumer hζ (fun p => a * g p + b * h p) = expand (RatFunc F') d a • iqsNumer hζ g +
      expand (RatFunc F') d b • iqsNumer hζ h := by
  simp only [iqsNumer, Finset.smul_sum, ← Finset.sum_add_distrib, map_add, map_mul, add_smul, mul_smul]

/-- The numerator of an indicator is the corresponding member of `Γ` over `K[Y]`. -/
theorem iqsNumer_single (p : Fin d × Fin d) : iqsNumer hζ (Pi.single p 1) = iqsGammaPoly hζ p := by
  rw [iqsNumer, Finset.sum_eq_single p]
  · rw [Pi.single_eq_same, map_one, one_smul]
  · intro q _ hq
    rw [Pi.single_eq_of_ne hq, map_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- Elements of `K(Z)` are quotients `a(Y^d) / b(Y^d)` with `a, b ∈ K[T]`, `b ≠ 0`. -/
theorem iqsKZ_eq_div {c : RatFunc (RatFunc F')} (hc : c ∈ iqsKZ F' d) :
    ∃ a b : (RatFunc F')[X], b ≠ 0 ∧
      c = algebraMap _ (RatFunc (RatFunc F')) (expand (RatFunc F') d a) /
        algebraMap _ (RatFunc (RatFunc F')) (expand (RatFunc F') d b) := by
  obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hc
  refine ⟨f.num, f.denom, f.denom_ne_zero, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [map_div₀, kummerExpand_algebraMap, kummerExpand_algebraMap]

/-- **Clearing denominators**: for `x ∈ D'` there are `M ≠ 0` and `g` with `M(Y^d) · x = Σ g_{ℓk}(Y^d) Y^ℓ Δ^ℓ P^k`
(the central localization of `L[U; σ]` at `K[Z] ∖ 0`). -/
theorem exists_iqsNumer {x : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))} (hx : x ∈ iqsSpan hζ) :
    ∃ (M : (RatFunc F')[X]) (g : Fin d × Fin d → (RatFunc F')[X]), M ≠ 0 ∧
      algebraMap _ (RatFunc (RatFunc F')) (expand (RatFunc F') d M) • x =
        (iqsNumer hζ g).map (algebraMap (RatFunc F')[X] (RatFunc (RatFunc F'))) := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨p, rfl⟩ := hx'
    exact ⟨1, Pi.single p 1, one_ne_zero, by rw [map_one, map_one, one_smul, iqsNumer_single, iqsGammaPoly_map]⟩
  | zero =>
    refine ⟨1, 0, one_ne_zero, ?_⟩
    rw [smul_zero, iqsNumer, Finset.sum_eq_zero (fun p _ => by rw [Pi.zero_apply, map_zero, zero_smul]),
      Matrix.map_zero _ (map_zero _)]
  | add x y _ _ hx hy =>
    obtain ⟨M₁, g₁, hM₁, h₁⟩ := hx
    obtain ⟨M₂, g₂, hM₂, h₂⟩ := hy
    refine ⟨M₁ * M₂, fun p => M₂ * g₁ p + M₁ * g₂ p, mul_ne_zero hM₁ hM₂, ?_⟩
    rw [iqsNumer_add_smul, Matrix.map_add _ (fun a b => map_add _ a b), Matrix.map_smul' _ _ _ (fun a b => map_mul _ a b),
      Matrix.map_smul' _ _ _ (fun a b => map_mul _ a b), ← h₁, ← h₂, smul_add, map_mul, map_mul, smul_smul, smul_smul,
      mul_comm (algebraMap _ _ (expand (RatFunc F') d M₁))]
  | smul c x _ hx =>
    obtain ⟨M, g, hM, h⟩ := hx
    obtain ⟨a, b, hb, hc⟩ := iqsKZ_eq_div c.2
    have hb' : algebraMap _ (RatFunc (RatFunc F')) (expand (RatFunc F') d b) ≠ 0 := by
      rw [_root_.map_ne_zero_iff _ (RatFunc.algebraMap_injective _)]
      exact fun h0 => hb (expand_injective (Nat.pos_of_ne_zero (NeZero.ne d)) (by rw [h0, map_zero]))
    refine ⟨b * M, fun p => a * g p, mul_ne_zero hb hM, ?_⟩
    have hnum : iqsNumer hζ (fun p => a * g p) = expand (RatFunc F') d a • iqsNumer hζ g := by
      simp only [iqsNumer, Finset.smul_sum, map_mul, mul_smul]
    rw [hnum, Matrix.map_smul' _ _ _ (fun a b => map_mul _ a b), ← h, Subalgebra.smul_def, smul_smul, smul_smul,
      hc, map_mul, map_mul]
    congr 1
    field_simp

/-- **`D'` has no zero divisors.** -/
theorem iqsSpan_mul_ne_zero {x y : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))} (hx : x ∈ iqsSpan hζ)
    (hy : y ∈ iqsSpan hζ) (hx0 : x ≠ 0) (hy0 : y ≠ 0) : x * y ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  obtain ⟨M₁, g₁, hM₁, h₁⟩ := exists_iqsNumer hζ hx
  obtain ⟨M₂, g₂, hM₂, h₂⟩ := exists_iqsNumer hζ hy
  have hι := RatFunc.algebraMap_injective (RatFunc F')
  have hne : ∀ M : (RatFunc F')[X], M ≠ 0 → algebraMap _ (RatFunc (RatFunc F')) (expand (RatFunc F') d M) ≠ 0 :=
    fun M hM h0 => hM (expand_injective (Nat.pos_of_ne_zero (NeZero.ne d)) (by rw [hι (h0.trans (map_zero _).symm),
      map_zero]))
  have hN : ∀ (g : Fin d × Fin d → (RatFunc F')[X]) (M : (RatFunc F')[X]) (z : Matrix (Fin d) (Fin d) _),
      M ≠ 0 → z ≠ 0 → algebraMap _ (RatFunc (RatFunc F')) (expand (RatFunc F') d M) • z =
        (iqsNumer hζ g).map (algebraMap (RatFunc F')[X] (RatFunc (RatFunc F'))) → iqsNumer hζ g ≠ 0 := by
    intro g M z hM hz h h0
    rw [h0, Matrix.map_zero _ (map_zero _)] at h
    exact hz ((smul_eq_zero.1 h).resolve_left (hne M hM))
  have hN₁ := hN g₁ M₁ x hM₁ hx0 h₁
  have hN₂ := hN g₂ M₂ y hM₂ hy0 h₂
  intro hxy
  have hprod : iqsNumer hζ g₁ * iqsNumer hζ g₂ = 0 := by
    apply Matrix.map_injective hι
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_zero _ (map_zero _), ← h₁, ← h₂, smul_mul_smul_comm, hxy, smul_zero]
  have hp₁ : matPolyEquiv (iqsNumer hζ g₁) ≠ 0 := (map_ne_zero_iff _ matPolyEquiv.injective).2 hN₁
  have hp₂ : matPolyEquiv (iqsNumer hζ g₂) ≠ 0 := (map_ne_zero_iff _ matPolyEquiv.injective).2 hN₂
  have hl₁ : IsUnit (matPolyEquiv (iqsNumer hζ g₁)).leadingCoeff :=
    (isUnit_or_eq_zero_coeff_iqsNumer hζ g₁ _).resolve_right (leadingCoeff_ne_zero.2 hp₁)
  have hl₂ : IsUnit (matPolyEquiv (iqsNumer hζ g₂)).leadingCoeff :=
    (isUnit_or_eq_zero_coeff_iqsNumer hζ g₂ _).resolve_right (leadingCoeff_ne_zero.2 hp₂)
  have hlc := leadingCoeff_mul' (hl₁.mul hl₂).ne_zero
  rw [← map_mul, hprod, map_zero, leadingCoeff_zero] at hlc
  exact (hl₁.mul hl₂).ne_zero hlc.symm

/-- `D'` as a ring has no zero divisors. -/
theorem iqsD'_noZeroDivisors : NoZeroDivisors (iqsD' hζ) :=
  ⟨fun {x y} h => by
    by_contra hne
    rw [not_or] at hne
    exact iqsSpan_mul_ne_zero hζ x.2 y.2 (fun h0 => hne.1 (Subtype.ext h0)) (fun h0 => hne.2 (Subtype.ext h0))
      (congrArg Subtype.val h)⟩

/-- **[IQS17] Prop. 4.4 / Lemma 4.5: `D'` is a division algebra.** The division ring structure on the `K(Z)`-span of
`Γ`: a finite-dimensional `K(Z)`-algebra without zero divisors. -/
@[instance_reducible]
noncomputable def iqsD'DivisionRing : DivisionRing (iqsD' hζ) :=
  haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  haveI := iqsD'_noZeroDivisors hζ
  haveI := NoZeroDivisors.to_isDomain (iqsD' hζ)
  haveI := iqsD'_finiteDimensional hζ
  divisionRingOfFiniteDimensional (iqsKZ F' d) (iqsD' hζ)

/-- Every nonzero element of `D'` is an invertible matrix whose inverse lies in `D'`. -/
theorem iqsD'_exists_inv {x : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))} (hx : x ∈ iqsD' hζ) (hx0 : x ≠ 0) :
    ∃ y ∈ iqsD' hζ, x * y = 1 ∧ y * x = 1 := by
  let _ := iqsD'DivisionRing hζ
  have hx0' : (⟨x, hx⟩ : iqsD' hζ) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  refine ⟨((⟨x, hx⟩ : iqsD' hζ)⁻¹ : iqsD' hζ), Subtype.prop _, ?_, ?_⟩
  · exact congrArg Subtype.val (mul_inv_cancel₀ hx0')
  · exact congrArg Subtype.val (inv_mul_cancel₀ hx0')

end Domain

/-! ### The coordinates of a matrix in the basis `Γ` (an inverse discrete Fourier transform)

For the expansion `A = Σ λ_{ij} Bᵢ ⊗ Cⱼ` in line 4 of Algorithm 1 of [IQS17] (proof of Lemma 5.4). -/

section Coord

/-- The nonzero entry `w_{j,k} = (P^k)_{j, j−k}` of the `k`-th cyclic diagonal of `P^k`: `1` if `k ≤ j`, `X`
otherwise. -/
noncomputable def iqsWeight {d : ℕ} (j k : Fin d) : RatFunc F' := if (k : ℕ) ≤ j then 1 else RatFunc.X

omit [NeZero d] in
/-- The weights `w_{j,k}` are nonzero. -/
theorem iqsWeight_ne_zero (j k : Fin d) : iqsWeight (F' := F') j k ≠ 0 := by
  unfold iqsWeight
  split_ifs
  · exact one_ne_zero
  · exact RatFunc.X_ne_zero

/-- **The coordinates of `M` in the basis `Γ`**: `c_{ℓ,k}(M) = d⁻¹ Y^{−ℓ} Σ_j ζ^{−ℓ j} M_{j, j−k} / w_{j,k}`. -/
noncomputable def iqsGammaCoord (ζ : F') (M : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))) (p : Fin d × Fin d) :
    RatFunc (RatFunc F') :=
  ((d : RatFunc (RatFunc F')) * RatFunc.X ^ (p.1 : ℕ))⁻¹ *
    ∑ j : Fin d, algebraMap F' (RatFunc (RatFunc F')) (ζ⁻¹ ^ ((p.1 : ℕ) * j)) * M j (j - p.2) /
      algebraMap (RatFunc F') (RatFunc (RatFunc F')) (iqsWeight j p.2)

variable (hζ : IsPrimitiveRoot ζ d)

omit [NeZero d] in
/-- The column index `j − k` of the `k`-th cyclic diagonal: `k + (j − k) < d` iff `k ≤ j`. -/
theorem iqs_add_sub_lt_iff (j k : Fin d) : (k : ℕ) + ((j - k : Fin d) : ℕ) < d ↔ (k : ℕ) ≤ j := by
  have hj := j.isLt
  have hk := k.isLt
  constructor
  · intro h
    by_contra hkj
    rw [not_le] at hkj
    have e : ((j - k : Fin d) : ℕ) = d + j - k := Fin.coe_sub_iff_lt.2 hkj
    omega
  · intro hkj
    rw [Fin.coe_sub_iff_le.2 hkj]
    omega

/-- Orthogonality of the characters `ℓ ↦ ζ^{ℓ j}` of `ℤ/d`. -/
theorem iqs_sum_pow_eq {R : Type*} [Field R] {ω : R} (hω : IsPrimitiveRoot ω d) (j j₀ : Fin d) :
    ∑ ℓ : Fin d, (ω ^ (j₀ : ℕ) * (ω ^ (j : ℕ))⁻¹) ^ (ℓ : ℕ) = if j = j₀ then (d : R) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun ℓ => (ω ^ (j₀ : ℕ) * (ω ^ (j : ℕ))⁻¹) ^ ℓ) d]
  have hω0 : ω ≠ 0 := hω.ne_zero (NeZero.ne d)
  by_cases h : j = j₀
  · subst h
    rw [ite_eq_left rfl, mul_inv_cancel₀ (pow_ne_zero _ hω0)]
    simp
  · rw [ite_eq_right h]
    have hu : ω ^ (j₀ : ℕ) * (ω ^ (j : ℕ))⁻¹ ≠ 1 := by
      intro hu
      rw [mul_inv_eq_one₀ (pow_ne_zero _ hω0)] at hu
      exact h (Fin.ext (hω.pow_inj j.isLt j₀.isLt hu.symm))
    rw [geom_sum_eq hu, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (j₀ : ℕ), mul_comm (j : ℕ), pow_mul,
      pow_mul, hω.pow_eq_one, one_pow, one_pow, inv_one, mul_one, sub_self, zero_div]

/-- `d ≠ 0` in `K(Y)`: the characteristic does not divide `d`, since `ζ` is a primitive `d`-th root of unity. -/
theorem iqs_natCast_ne_zero (hζ : IsPrimitiveRoot ζ d) : (d : RatFunc (RatFunc F')) ≠ 0 := by
  have := hζ.neZero'
  rw [← map_natCast (algebraMap F' (RatFunc (RatFunc F'))) d]
  exact (_root_.map_ne_zero _).2 (NeZero.ne _)

/-- The inverse discrete Fourier transform over `ℤ/d`. -/
theorem iqs_dft_inv {R : Type*} [Field R] {ω : R} (hω : IsPrimitiveRoot ω d) (hd : (d : R) ≠ 0) (v : Fin d → R)
    (j₀ : Fin d) :
    ∑ ℓ : Fin d, ((d : R)⁻¹ * ∑ j : Fin d, (ω ^ (j : ℕ))⁻¹ ^ (ℓ : ℕ) * v j) * ω ^ ((ℓ : ℕ) * j₀) = v j₀ := by
  have e : ∀ ℓ : Fin d, ((d : R)⁻¹ * ∑ j : Fin d, (ω ^ (j : ℕ))⁻¹ ^ (ℓ : ℕ) * v j) * ω ^ ((ℓ : ℕ) * j₀) =
      (d : R)⁻¹ * ∑ j : Fin d, v j * (ω ^ (j₀ : ℕ) * (ω ^ (j : ℕ))⁻¹) ^ (ℓ : ℕ) := by
    intro ℓ
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm (j₀ : ℕ) (ℓ : ℕ)]
    ring
  simp only [e, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, iqs_sum_pow_eq hω, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  field_simp

/-- **The coordinates are correct**: `M = Σ_{ℓ,k} c_{ℓ,k}(M) Γ_{ℓ,k}` for every `M ∈ M(d, K(Y))`. -/
theorem iqsGammaCoord_spec (M : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))) :
    ∑ p, iqsGammaCoord ζ M p • iqsGammaMat hζ p = M := by
  set ω := algebraMap F' (RatFunc (RatFunc F')) ζ with hωdef
  have hω : IsPrimitiveRoot ω d := hζ.map_of_injective (algebraMap F' (RatFunc (RatFunc F'))).injective
  have hd0 := iqs_natCast_ne_zero hζ
  ext j₀ i₀
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Matrix.smul_apply, smul_eq_mul, iqsGammaMat_apply]
  set k₀ := j₀ - i₀ with hk₀
  have hi₀ : j₀ - k₀ = i₀ := by rw [hk₀, sub_sub_cancel]
  have hc : ((k₀ : ℕ) + i₀ < d) ↔ ((k₀ : ℕ) ≤ j₀) := by
    rw [← hi₀]
    exact iqs_add_sub_lt_iff j₀ k₀
  set w₀ := algebraMap (RatFunc F') (RatFunc (RatFunc F')) (iqsWeight j₀ k₀) with hw₀
  have hinner : ∀ ℓ : Fin d, (∑ k : Fin d, iqsGammaCoord ζ M (ℓ, k) *
      (if j₀ = k + i₀ then RatFunc.X ^ (ℓ : ℕ) * algebraMap F' (RatFunc (RatFunc F')) (ζ ^ ((ℓ : ℕ) * j₀)) *
        algebraMap (RatFunc F') (RatFunc (RatFunc F')) (if (k : ℕ) + i₀ < d then 1 else RatFunc.X) else 0)) =
      iqsGammaCoord ζ M (ℓ, k₀) * (RatFunc.X ^ (ℓ : ℕ) * ω ^ ((ℓ : ℕ) * j₀) * w₀) := by
    intro ℓ
    rw [Finset.sum_eq_single k₀]
    · rw [ite_eq_left (by rw [hk₀, sub_add_cancel]), map_pow, hw₀, iqsWeight, ← hωdef]
      simp only [hc]
    · intro k _ hk
      rw [ite_eq_right (fun e => hk (by rw [hk₀, e, add_sub_cancel_right])), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k₀) h
  simp only [hinner]
  set v : Fin d → RatFunc (RatFunc F') := fun j => M j (j - k₀) /
    algebraMap (RatFunc F') (RatFunc (RatFunc F')) (iqsWeight j k₀) with hv
  have hw0 : w₀ ≠ 0 := (_root_.map_ne_zero _).2 (iqsWeight_ne_zero j₀ k₀)
  have hcoord : ∀ ℓ : Fin d, iqsGammaCoord ζ M (ℓ, k₀) * RatFunc.X ^ (ℓ : ℕ) =
      (d : RatFunc (RatFunc F'))⁻¹ * ∑ j : Fin d, (ω ^ (j : ℕ))⁻¹ ^ (ℓ : ℕ) * v j := by
    intro ℓ
    have hX : (RatFunc.X : RatFunc (RatFunc F')) ^ (ℓ : ℕ) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    have hsum : (∑ j : Fin d, algebraMap F' (RatFunc (RatFunc F')) (ζ⁻¹ ^ ((ℓ : ℕ) * j)) * M j (j - k₀) /
        algebraMap (RatFunc F') (RatFunc (RatFunc F')) (iqsWeight j k₀)) =
        ∑ j : Fin d, (ω ^ (j : ℕ))⁻¹ ^ (ℓ : ℕ) * v j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hv, mul_div_assoc, map_pow, map_inv₀, ← hωdef, inv_pow, inv_pow, ← pow_mul, mul_comm (j : ℕ) (ℓ : ℕ)]
    have e : iqsGammaCoord ζ M (ℓ, k₀) = ((d : RatFunc (RatFunc F')) * RatFunc.X ^ (ℓ : ℕ))⁻¹ *
        ∑ j : Fin d, algebraMap F' (RatFunc (RatFunc F')) (ζ⁻¹ ^ ((ℓ : ℕ) * j)) * M j (j - k₀) /
          algebraMap (RatFunc F') (RatFunc (RatFunc F')) (iqsWeight j k₀) := rfl
    rw [e, hsum]
    field_simp
  calc ∑ ℓ : Fin d, iqsGammaCoord ζ M (ℓ, k₀) * (RatFunc.X ^ (ℓ : ℕ) * ω ^ ((ℓ : ℕ) * j₀) * w₀)
      = (∑ ℓ : Fin d, (iqsGammaCoord ζ M (ℓ, k₀) * RatFunc.X ^ (ℓ : ℕ)) * ω ^ ((ℓ : ℕ) * j₀)) * w₀ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        ring
    _ = (∑ ℓ : Fin d, ((d : RatFunc (RatFunc F'))⁻¹ * ∑ j : Fin d, (ω ^ (j : ℕ))⁻¹ ^ (ℓ : ℕ) * v j) *
          ω ^ ((ℓ : ℕ) * j₀)) * w₀ := by simp only [hcoord]
    _ = v j₀ * w₀ := by rw [iqs_dft_inv hω hd0 v j₀]
    _ = M j₀ i₀ := by
        rw [hv]
        simp only
        rw [hi₀, div_mul_cancel₀ _ hw0]

/-- The coordinates of the basis `Γ` are the explicit `iqsGammaCoord`. -/
theorem iqsGammaBasis_repr (M : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))) (p : Fin d × Fin d) :
    (iqsGammaBasis hζ).repr M p = iqsGammaCoord ζ M p := by
  conv_lhs => rw [← iqsGammaCoord_spec hζ M]
  simp only [← iqsGammaBasis_apply hζ]
  rw [Basis.repr_sum_self]

open scoped Kronecker in
/-- **Expansion in the basis `{B ⊗ C : C ∈ Γ}`** ([IQS17] Algorithm 1, line 4): `B ⊗ M = Σ_p c_p(M) (B ⊗ Γ_p)`. -/
theorem kronecker_eq_sum_iqsGammaCoord {m n : Type*} (B : Matrix m n (RatFunc (RatFunc F')))
    (M : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))) :
    B ⊗ₖ M = ∑ p, iqsGammaCoord ζ M p • (B ⊗ₖ iqsGammaMat hζ p) := by
  conv_lhs => rw [← iqsGammaCoord_spec hζ M]
  ext x y
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

end Coord

/-! ### `Γ` and the cleared coordinates over `F'[Y, X] = MvPolynomial (Fin 2) F'`

For the rank computations of [IQS17] Prop. 4.8 by specialization on a grid, which apply to matrices over
`MvPolynomial σ F'` mapped injectively into a field. -/

section Mv

/-- The evaluation `F'[Y, X] → K(Y)` sending variable `0` to `Y` and variable `1` to `X`. -/
noncomputable def iqsMvEval (F' : Type*) [Field F'] : MvPolynomial (Fin 2) F' →ₐ[F'] RatFunc (RatFunc F') :=
  MvPolynomial.aeval ![RatFunc.X, algebraMap (RatFunc F') (RatFunc (RatFunc F')) RatFunc.X]

/-- `iqsMvEval` sends variable `0` to `Y`. -/
theorem iqsMvEval_X0 : iqsMvEval F' (MvPolynomial.X 0) = RatFunc.X := by
  simp [iqsMvEval]

/-- `iqsMvEval` sends variable `1` to `X`. -/
theorem iqsMvEval_X1 :
    iqsMvEval F' (MvPolynomial.X 1) = algebraMap (RatFunc F') (RatFunc (RatFunc F')) RatFunc.X := by
  simp [iqsMvEval]

/-- `iqsMvEval` is the inclusion on constants. -/
theorem iqsMvEval_C (c : F') : iqsMvEval F' (MvPolynomial.C c) = algebraMap F' (RatFunc (RatFunc F')) c :=
  MvPolynomial.aeval_C _ c

/-- `X` and `Y` are algebraically independent over `F'`: the evaluation `F'[Y, X] → K(Y)` is injective. -/
theorem iqsMvEval_injective : Function.Injective (iqsMvEval F') := by
  let e₁ : MvPolynomial (Fin 1) F' ≃ₐ[F'] F'[X] :=
    (MvPolynomial.finSuccEquiv F' 0).trans (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv F' (Fin 0)))
  let ψ : MvPolynomial (Fin 1) F' →ₐ[F'] RatFunc F' := (IsScalarTower.toAlgHom F' F'[X] (RatFunc F')).comp e₁.toAlgHom
  have hψ : Function.Injective ψ := (RatFunc.algebraMap_injective F').comp e₁.injective
  let Φ : Polynomial (MvPolynomial (Fin 1) F') →ₐ[F'] RatFunc (RatFunc F') :=
    (IsScalarTower.toAlgHom F' (RatFunc F')[X] (RatFunc (RatFunc F'))).comp (Polynomial.mapAlgHom ψ)
  have hΦ : Function.Injective Φ :=
    (RatFunc.algebraMap_injective (RatFunc F')).comp (Polynomial.map_injective ψ.toRingHom hψ)
  have he₁ : e₁ (MvPolynomial.X 0) = Polynomial.X := by
    simp [e₁, MvPolynomial.finSuccEquiv_X_zero]
  have key : ∀ a, iqsMvEval F' a = Φ (MvPolynomial.finSuccEquiv F' 1 a) := by
    have h : iqsMvEval F' = Φ.comp (MvPolynomial.finSuccEquiv F' 1 : MvPolynomial (Fin 2) F' →ₐ[F'] _) := by
      apply MvPolynomial.algHom_ext
      intro i
      show iqsMvEval F' (MvPolynomial.X i) = Φ (MvPolynomial.finSuccEquiv F' 1 (MvPolynomial.X i))
      rcases i with ⟨_ | _ | n, hi⟩
      · have e0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
        rw [e0, MvPolynomial.finSuccEquiv_X_zero, iqsMvEval_X0]
        simp [Φ, RatFunc.algebraMap_X]
      · have e1 : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
        have e1' : (⟨1, hi⟩ : Fin 2) = 1 := rfl
        rw [e1', iqsMvEval_X1, e1, MvPolynomial.finSuccEquiv_X_succ]
        simp [Φ, ψ, he₁, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
      · omega
    intro a
    rw [h]
    rfl
  intro a b h
  rw [key, key] at h
  exact (MvPolynomial.finSuccEquiv F' 1).injective (hΦ h)

/-- `Γ_{ℓ,k}` over `F'[Y, X]` (variable `0` is `Y`, variable `1` is `X`): entries `ζ^{ℓ j} Y^ℓ` or `ζ^{ℓ j} Y^ℓ X`
on the `k`-th cyclic diagonal ([IQS17] Lemma 4.5). -/
noncomputable def iqsGammaMv (ζ : F') (d : ℕ) (p : Fin d × Fin d) : Matrix (Fin d) (Fin d) (MvPolynomial (Fin 2) F') :=
  Matrix.of fun j i =>
    if j = p.2 + i then
      MvPolynomial.C (ζ ^ ((p.1 : ℕ) * j)) * MvPolynomial.X 0 ^ (p.1 : ℕ) *
        (if (p.2 : ℕ) + i < d then 1 else MvPolynomial.X 1)
    else 0

/-- `Γ` over `F'[Y, X]` evaluates to `Γ` over `K(Y)`. -/
theorem iqsGammaMv_map (hζ : IsPrimitiveRoot ζ d) (p : Fin d × Fin d) :
    (iqsGammaMv ζ d p).map (iqsMvEval F') = iqsGammaMat hζ p := by
  ext j i
  rw [Matrix.map_apply, iqsGammaMat_apply, iqsGammaMv, Matrix.of_apply]
  split_ifs with h1 h2
  · simp only [map_mul, map_one, map_pow, iqsMvEval_X0, iqsMvEval_C]
    ring
  · simp only [map_mul, map_pow, iqsMvEval_X0, iqsMvEval_X1, iqsMvEval_C]
    ring
  · rw [map_zero]

omit [NeZero d] in
/-- The entries of `Γ` over `F'[Y, X]` have total degree at most `d`. -/
theorem totalDegree_iqsGammaMv_le (p : Fin d × Fin d) (j i : Fin d) : (iqsGammaMv ζ d p j i).totalDegree ≤ d := by
  rw [iqsGammaMv, Matrix.of_apply]
  have hℓ := p.1.isLt
  split_ifs with h1 h2
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_one, add_zero]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow]
    omega
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
    refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) 1).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow]
    omega
  · rw [MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

/-- The cleared coordinates `d X Y^{d−1} c_{ℓ,k}(M)` of a matrix `M` over `F'`, as polynomials in `F'[Y, X]`
(`iqsMvEval_iqsCoordNumMv`): `Y^{d−1−ℓ} Σ_j ζ^{−ℓ j} M_{j, j−k} X^{[k ≤ j]}`. -/
noncomputable def iqsCoordNumMv (ζ : F') (M : Matrix (Fin d) (Fin d) F') (p : Fin d × Fin d) :
    MvPolynomial (Fin 2) F' :=
  MvPolynomial.X 0 ^ (d - 1 - (p.1 : ℕ)) * ∑ j : Fin d, MvPolynomial.C (ζ⁻¹ ^ ((p.1 : ℕ) * j) * M j (j - p.2)) *
    (if (p.2 : ℕ) ≤ j then MvPolynomial.X 1 else 1)

/-- The cleared coordinates evaluate to `d X Y^{d−1}` times the coordinates in the basis `Γ`. -/
theorem iqsMvEval_iqsCoordNumMv (hζ : IsPrimitiveRoot ζ d) (M : Matrix (Fin d) (Fin d) F') (p : Fin d × Fin d) :
    iqsMvEval F' (iqsCoordNumMv ζ M p) =
      (d : RatFunc (RatFunc F')) * algebraMap (RatFunc F') (RatFunc (RatFunc F')) RatFunc.X * RatFunc.X ^ (d - 1) *
        iqsGammaCoord ζ (M.map (algebraMap F' (RatFunc (RatFunc F')))) p := by
  have hd0 := iqs_natCast_ne_zero hζ
  have hX : (RatFunc.X : RatFunc (RatFunc F')) ≠ 0 := RatFunc.X_ne_zero
  have hXK : algebraMap (RatFunc F') (RatFunc (RatFunc F')) RatFunc.X ≠ 0 :=
    (_root_.map_ne_zero _).2 RatFunc.X_ne_zero
  have hℓ := p.1.isLt
  have hpow : (RatFunc.X : RatFunc (RatFunc F')) ^ (d - 1) = RatFunc.X ^ (d - 1 - (p.1 : ℕ)) * RatFunc.X ^ (p.1 : ℕ) := by
    rw [← pow_add]
    congr 1
    omega
  unfold iqsCoordNumMv iqsGammaCoord
  rw [map_mul, map_pow, iqsMvEval_X0, map_sum, hpow]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, iqsMvEval_C, Matrix.map_apply, map_mul]
  by_cases hkj : (p.2 : ℕ) ≤ j
  · rw [ite_eq_left hkj, iqsMvEval_X1, iqsWeight, ite_eq_left hkj, map_one, div_one]
    field_simp
  · rw [ite_eq_right hkj, map_one, iqsWeight, ite_eq_right hkj]
    field_simp

omit [NeZero d] in
/-- The cleared coordinates have total degree at most `d`. -/
theorem totalDegree_iqsCoordNumMv_le (M : Matrix (Fin d) (Fin d) F') (p : Fin d × Fin d) :
    (iqsCoordNumMv ζ M p).totalDegree ≤ d := by
  rw [iqsCoordNumMv]
  have hℓ := p.1.isLt
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  have hs : (∑ j : Fin d, MvPolynomial.C (ζ⁻¹ ^ ((p.1 : ℕ) * j) * M j (j - p.2)) *
      (if (p.2 : ℕ) ≤ j then MvPolynomial.X 1 else (1 : MvPolynomial (Fin 2) F'))).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    split_ifs
    · rw [MvPolynomial.totalDegree_X]
    · rw [MvPolynomial.totalDegree_one]
      exact Nat.zero_le _
  omega

end Mv

/-! ### `D'` is central -/

section Center

variable (hζ : IsPrimitiveRoot ζ d)

/-- `Y^0 Δ^0 P^0 = 1`. -/
theorem iqsGammaN_zero_zero : iqsGammaN hζ 0 0 = 1 := by
  rw [iqsGammaN, pow_zero, pow_zero, pow_zero, one_smul, mul_one, Matrix.map_one _ (map_zero _) (map_one _)]

/-- `Γ_{ℓ,k} U = ζ^{−k} U Γ_{ℓ,k}` for `U = Y Δ` (the matrix of `U`). -/
theorem iqsGammaMat_mul_U (p : Fin d × Fin d) :
    iqsGammaMat hζ p * iqsGammaN hζ 1 0 = (ζ ^ (p.2 : ℕ))⁻¹ • (iqsGammaN hζ 1 0 * iqsGammaMat hζ p) := by
  rw [iqsGammaMat_eq_iqsGammaN, iqsGammaN_mul, iqsGammaN_mul, one_mul, mul_zero, pow_zero, inv_one, one_smul,
    add_zero, zero_add, Nat.add_comm (p.1 : ℕ) 1]

/-- `V Γ_{ℓ,k} = ζ^{−ℓ} Γ_{ℓ,k} V` for `V = P` (the matrix of `Y₁`). -/
theorem V_mul_iqsGammaMat (p : Fin d × Fin d) :
    iqsGammaN hζ 0 1 * iqsGammaMat hζ p = (ζ ^ (p.1 : ℕ))⁻¹ • (iqsGammaMat hζ p * iqsGammaN hζ 0 1) := by
  rw [iqsGammaMat_eq_iqsGammaN, iqsGammaN_mul, iqsGammaN_mul, mul_one, zero_mul, pow_zero, inv_one, one_smul,
    add_zero, zero_add, Nat.add_comm 1 (p.2 : ℕ)]

/-- The matrix `U = YΔ` of `U` is nonzero. -/
theorem iqsGammaN_one_zero_ne_zero : iqsGammaN hζ 1 0 ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  rw [iqsGammaN, pow_one, pow_one, pow_zero, mul_one, Matrix.smul_apply, Matrix.map_apply, iqsDiag,
    diagonal_apply_eq, smul_eq_mul, Matrix.zero_apply] at h00
  simp only [pow_zero, map_one, mul_one] at h00
  exact RatFunc.X_ne_zero h00

/-- The matrix `P` of `Y₁` is nonzero (as `P^d = X`). -/
theorem iqsGammaN_zero_one_ne_zero : iqsGammaN hζ 0 1 ≠ 0 := by
  intro h
  rw [iqsGammaN, pow_zero, pow_zero, one_smul, one_mul, pow_one] at h
  have hP : iqsP hζ = 0 := by
    apply Matrix.map_injective (algebraMap (RatFunc F') (RatFunc (RatFunc F'))).injective
    beta_reduce
    rw [h, Matrix.map_zero _ (map_zero _)]
  have hPd := iqsP_pow_d hζ
  rw [hP, zero_pow (NeZero.ne d)] at hPd
  have h00 := congrFun (congrFun hPd ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  rw [Matrix.zero_apply, Matrix.algebraMap_matrix_apply, ite_eq_left rfl] at h00
  exact RatFunc.X_ne_zero h00.symm

/-- Left cancellation in `D'` by a nonzero element (no zero divisors). -/
theorem iqsSpan_eq_zero_of_mul_eq_zero {u z : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))} (hu : u ∈ iqsSpan hζ)
    (hz : z ∈ iqsSpan hζ) (hu0 : u ≠ 0) (h : u * z = 0) : z = 0 := by
  by_contra hz0
  exact iqsSpan_mul_ne_zero hζ hu hz hu0 hz0 h

/-- Right cancellation in `D'` by a nonzero element (no zero divisors). -/
theorem iqsSpan_eq_zero_of_mul_eq_zero' {u z : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))} (hu : u ∈ iqsSpan hζ)
    (hz : z ∈ iqsSpan hζ) (hu0 : u ≠ 0) (h : z * u = 0) : z = 0 := by
  by_contra hz0
  exact iqsSpan_mul_ne_zero hζ hz hu hz0 hu0 h

/-- `K(Y)`-combinations of `Γ` with coefficients in `K(Z)` lie in `D'`. -/
theorem iqsSpan_sum_mem (a : Fin d × Fin d → RatFunc (RatFunc F')) (ha : ∀ p, a p ∈ iqsKZ F' d) :
    ∑ p, a p • iqsGammaMat hζ p ∈ iqsSpan hζ :=
  Submodule.sum_mem _ fun p _ => smul_mem_iqsSpan hζ (ha p) (iqsGammaMat_mem_iqsSpan hζ p)

/-- **`D'` is central** ([IQS17] Prop. 4.4, "a central division algebra over `K(Y^d)`"): an element of `D'`
commuting with `D'` is a `K(Z)`-multiple of the identity. -/
theorem iqsD'_center {x : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))} (hx : x ∈ iqsD' hζ)
    (hcomm : ∀ y ∈ iqsD' hζ, x * y = y * x) : ∃ c ∈ iqsKZ F' d, x = c • 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
  set a : Fin d × Fin d → RatFunc (RatFunc F') := fun p => (c p : RatFunc (RatFunc F')) with ha
  have ha_mem : ∀ p, a p ∈ iqsKZ F' d := fun p => (c p).2
  have hxa : x = ∑ p, a p • iqsGammaMat hζ p := by
    rw [← hc]
    rfl
  have hli := Fintype.linearIndependent_iff.1 (iqsGammaMat_linearIndependent hζ)
  have hU := iqsGammaN_mem hζ 1 0
  have hV := iqsGammaN_mem hζ 0 1
  -- commuting with `U = YΔ` kills the coordinates with `k ≠ 0`
  have hk : ∀ p : Fin d × Fin d, (p.2 : ℕ) ≠ 0 → a p = 0 := by
    have hz : iqsGammaN hζ 1 0 *
        ∑ p, (a p * (algebraMap F' (RatFunc (RatFunc F')) (ζ ^ (p.2 : ℕ))⁻¹ - 1)) • iqsGammaMat hζ p = 0 := by
      have h := hcomm _ hU
      rw [hxa, Finset.sum_mul, Finset.mul_sum] at h
      simp only [smul_mul_assoc, mul_smul_comm, iqsGammaMat_mul_U hζ] at h
      rw [Finset.mul_sum, ← sub_eq_zero.2 h, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_smul_comm, mul_sub, mul_one, sub_smul, mul_smul, algebraMap_smul]
    have hz' := iqsSpan_eq_zero_of_mul_eq_zero hζ hU
      (iqsSpan_sum_mem hζ _ fun p => mul_mem (ha_mem p) (sub_mem (iqsKZ_algebraMap_F'_mem _) (one_mem _)))
      (iqsGammaN_one_zero_ne_zero hζ) hz
    intro p hp
    have h0 := hli _ hz' p
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · exfalso
      rw [sub_eq_zero, map_inv₀, inv_eq_one, ← map_one (algebraMap F' (RatFunc (RatFunc F'))),
        (algebraMap F' (RatFunc (RatFunc F'))).injective.eq_iff] at h
      exact hp (Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one _ h) p.2.isLt)
  -- commuting with `V = P` kills the coordinates with `ℓ ≠ 0`
  have hl : ∀ p : Fin d × Fin d, (p.1 : ℕ) ≠ 0 → a p = 0 := by
    have hz : (∑ p, (a p * (algebraMap F' (RatFunc (RatFunc F')) (ζ ^ (p.1 : ℕ))⁻¹ - 1)) • iqsGammaMat hζ p) *
        iqsGammaN hζ 0 1 = 0 := by
      have h := (hcomm _ hV).symm
      rw [hxa, Finset.sum_mul, Finset.mul_sum] at h
      simp only [mul_smul_comm, smul_mul_assoc, V_mul_iqsGammaMat hζ] at h
      rw [Finset.sum_mul, ← sub_eq_zero.2 h, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_mul_assoc, mul_sub, mul_one, sub_smul, mul_smul, algebraMap_smul]
    have hz' := iqsSpan_eq_zero_of_mul_eq_zero' hζ hV
      (iqsSpan_sum_mem hζ _ fun p => mul_mem (ha_mem p) (sub_mem (iqsKZ_algebraMap_F'_mem _) (one_mem _)))
      (iqsGammaN_zero_one_ne_zero hζ) hz
    intro p hp
    have h0 := hli _ hz' p
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · exfalso
      rw [sub_eq_zero, map_inv₀, inv_eq_one, ← map_one (algebraMap F' (RatFunc (RatFunc F'))),
        (algebraMap F' (RatFunc (RatFunc F'))).injective.eq_iff] at h
      exact hp (Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one _ h) p.1.isLt)
  set p₀ : Fin d × Fin d := (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)
  refine ⟨a p₀, ha_mem p₀, ?_⟩
  rw [hxa, Finset.sum_eq_single p₀]
  · rw [iqsGammaMat_eq_iqsGammaN]
    exact congrArg _ (iqsGammaN_zero_zero hζ)
  · intro p _ hp
    have hp' : (p.1 : ℕ) ≠ 0 ∨ (p.2 : ℕ) ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hp (Prod.ext (Fin.ext hcon.1) (Fin.ext hcon.2))
    rcases hp' with h | h
    · rw [hl p h, zero_smul]
    · rw [hk p h, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ p₀) h

/-- The centre of `D'` is `K(Z)`. -/
theorem iqsD'_mem_center_iff {x : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F'))} (hx : x ∈ iqsD' hζ) :
    (∀ y ∈ iqsD' hζ, x * y = y * x) ↔ ∃ c ∈ iqsKZ F' d, x = c • 1 := by
  refine ⟨iqsD'_center hζ hx, ?_⟩
  rintro ⟨c, _, rfl⟩ y _
  rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

end Center

end ShortestVectorLIP.ShrunkSubspace
