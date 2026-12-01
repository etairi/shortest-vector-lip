import Mathlib

/-!
# The Kummer extension of [IQS17] Lemma 4.1

Let `F'` be a field containing a primitive `d`-th root of unity `ζ` and let `K = F'(X)`. [IQS17] Lemma 4.1 (= the
characteristic-zero part of [IQS18] Lemma 3.2) constructs a cyclic extension of degree `d` of `K`:

> *Proof.* Put `L = F'(Y₁)` where `X = Y₁^d`. Then `1, Y₁, …, Y₁^{d−1}` are a `F'(X)`-basis for `L` with
> `Y₁^i Y₁^j = Y₁^{i+j}` if `i + j < d` and `X Y₁^{i+j−d}` otherwise. Further note that the linear extension `σ`
> of the map sending `Y₁^j` to `ζ^j Y₁^j` is a `K`-automorphism of degree `d`.

(The paper prints `i + j ≤ d`; the boundary case `i + j = d` belongs to the second case, slip S-4 of `M8-S0.md`.)
The facts behind the proof, `[L : K] = d` and that `σ` generates the Galois group, are standard Kummer theory and are
not proved in [IQS17] or [IQS18]. We prove them here with Artin's theorem (`IntermediateField.finrank_fixedField_eq_card`,
which rests on `FixedPoints.finrank_eq_card`).

## Main definitions

* `kummerExpand d : F'(X) →ₐ[F'] F'(X)`, the substitution `X ↦ X^d`.
* `KummerField F' d`: the field `L = F'(Y₁)` (a type synonym for `RatFunc F'`), an algebra over `K = RatFunc F'`
  through `X ↦ Y₁^d`; `kummerY F' d = Y₁`.
* `kummerSigma hζ : L ≃ₐ[K] L`, the `K`-automorphism with `σ(Y₁) = ζ Y₁`.
* `kummerBasis F' d : Basis (Fin d) K L`, the basis `1, Y₁, …, Y₁^{d−1}` of [IQS17] Lemma 4.1.

## Main results

* `kummerY_pow_eq`: `Y₁^d = X`.
* `kummerSigma_pow_apply_kummerY`, `orderOf_kummerSigma`: `σ^j(Y₁) = ζ^j Y₁`, and `σ` has order `d`.
* `finrank_kummerField`: `[L : K] = d` (Artin's theorem).
* `fixedField_zpowers_kummerSigma`: the fixed field of `⟨σ⟩` is `K`; `isGalois_kummerField`,
  `zpowers_kummerSigma_eq_top`, `isCyclic_kummerField`: `L / K` is a cyclic Galois extension with group `⟨σ⟩`.
* `kummerBasis_apply`, `kummerBasis_mul_repr` (the structure constants `γ_{kij}`: `0`, `1` or `X`),
  `kummerSigma_pow_kummerBasis` and `kummerSigma_pow_repr` (the matrix `δ_{ℓij} = ζ^{ℓi} [i = j]` of `σ^ℓ`), which are
  the output of [IQS17] Lemma 4.1. They are polynomials in `X` of degree at most `1`.

## References

* [IQS17] G. Ivanyos, Y. Qiao, K. V. Subrahmanyam, *Non-commutative Edmonds' problem and matrix semi-invariants*,
  Comput. Complexity 26 (2017); arXiv:1508.00690v2, §4.2, Lemma 4.1.
* [IQS18] G. Ivanyos, Y. Qiao, K. V. Subrahmanyam, *Constructive non-commutative rank computation is in deterministic
  polynomial time*, Comput. Complexity 27 (2018); arXiv:1512.03531v6, Lemma 3.2.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Polynomial Module

variable {F' : Type*} [Field F']

/-! ### The substitution `X ↦ X^d` -/

section Expand

variable (d : ℕ) [NeZero d]

/-- The substitution `X ↦ X^d` on `F'(X)`, extending `Polynomial.expand`. -/
noncomputable def kummerExpand : RatFunc F' →ₐ[F'] RatFunc F' :=
  RatFunc.mapAlgHom (expand F' d)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (expand_injective (Nat.pos_of_ne_zero (NeZero.ne d))))

/-- On polynomials, `X ↦ X^d` is `Polynomial.expand`. -/
theorem kummerExpand_algebraMap (p : F'[X]) :
    kummerExpand d (algebraMap F'[X] (RatFunc F') p) = algebraMap F'[X] (RatFunc F') (expand F' d p) := by
  have h := RatFunc.map_apply_div (expand F' d)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (expand_injective (Nat.pos_of_ne_zero (NeZero.ne d))))
    p 1
  rw [map_one, map_one, div_one, map_one, div_one] at h
  exact h

/-- `X ↦ X^d` sends `X` to `X^d`. -/
theorem kummerExpand_X : kummerExpand d (RatFunc.X : RatFunc F') = RatFunc.X ^ d := by
  rw [← RatFunc.algebraMap_X, kummerExpand_algebraMap, expand_X, map_pow]

/-- The substitution `X ↦ X^d` is injective. -/
theorem kummerExpand_injective : Function.Injective (kummerExpand (F' := F') d) :=
  (kummerExpand d).toRingHom.injective

end Expand

/-! ### The Kummer field `L = F'(Y₁)` over `K = F'(X)` -/

/-- The Kummer field `L = F'(Y₁)` of [IQS17] Lemma 4.1: a type synonym for `RatFunc F'` (the variable is called
`Y₁`), made an algebra over `K = F'(X)` through `X ↦ Y₁^d`. -/
def KummerField (F' : Type*) [Field F'] (_d : ℕ) : Type _ := RatFunc F'

namespace KummerField

variable (d : ℕ)

/-- The field structure of `L = F'(Y₁)`. -/
noncomputable instance : Field (KummerField F' d) := inferInstanceAs (Field (RatFunc F'))

/-- `L` is an `F'`-algebra. -/
noncomputable instance : Algebra F' (KummerField F' d) := inferInstanceAs (Algebra F' (RatFunc F'))

variable [NeZero d]

/-- `L` is a `K`-algebra through `X ↦ Y₁^d`. -/
noncomputable instance : Algebra (RatFunc F') (KummerField F' d) :=
  RingHom.toAlgebra (show RatFunc F' →+* RatFunc F' from (kummerExpand d).toRingHom)

/-- The algebra map `K → L` is the substitution `X ↦ Y₁^d`. -/
theorem algebraMap_eq (f : RatFunc F') :
    algebraMap (RatFunc F') (KummerField F' d) f = (kummerExpand d f : RatFunc F') := rfl

/-- `F' → K → L` is a scalar tower. -/
instance : IsScalarTower F' (RatFunc F') (KummerField F' d) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [algebraMap_eq]
    exact ((kummerExpand d).commutes c).symm

end KummerField

/-- The generator `Y₁` of the Kummer field. -/
noncomputable def kummerY (F' : Type*) [Field F'] (d : ℕ) : KummerField F' d := (RatFunc.X : RatFunc F')

section Field

variable (d : ℕ)

/-- `Y₁ ≠ 0`. -/
theorem kummerY_ne_zero : kummerY F' d ≠ 0 :=
  RatFunc.X_ne_zero (K := F')

/-- `F'`-polynomials evaluated at `Y₁` are the polynomials of `RatFunc F'`. -/
theorem aeval_kummerY (p : F'[X]) :
    aeval (kummerY F' d) p = (algebraMap F'[X] (RatFunc F') p : RatFunc F') :=
  RatFunc.aeval_X_left_eq_algebraMap p

/-- Two `F'`-algebra maps out of `F'(X)` that agree on `X` are equal. -/
theorem ratFunc_algHom_ext {E : Type*} [Semiring E] [Algebra F' E] {f g : RatFunc F' →ₐ[F'] E}
    (h : f RatFunc.X = g RatFunc.X) : f = g := by
  have hpoly : (f : RatFunc F' →+* E).comp (algebraMap F'[X] (RatFunc F')) =
      (g : RatFunc F' →+* E).comp (algebraMap F'[X] (RatFunc F')) := by
    have : (f.comp (IsScalarTower.toAlgHom F' F'[X] (RatFunc F'))) =
        g.comp (IsScalarTower.toAlgHom F' F'[X] (RatFunc F')) :=
      Polynomial.algHom_ext (by simpa [RatFunc.algebraMap_X] using h)
    exact congrArg AlgHom.toRingHom this
  exact AlgHom.toRingHom_injective (IsLocalization.ringHom_ext (nonZeroDivisors F'[X]) hpoly)

variable [NeZero d]

/-- `Y₁^d = X` in `L`. -/
theorem kummerY_pow_eq :
    kummerY F' d ^ d = algebraMap (RatFunc F') (KummerField F' d) RatFunc.X := by
  rw [KummerField.algebraMap_eq, kummerExpand_X]
  rfl

/-- `F'` sits in `L` through `K`: the constants of `K` are the constants of `L`. -/
theorem kummer_algebraMap_C (c : F') :
    algebraMap (RatFunc F') (KummerField F' d) (algebraMap F' (RatFunc F') c) = algebraMap F' (KummerField F' d) c :=
  (IsScalarTower.algebraMap_apply F' (RatFunc F') (KummerField F' d) c).symm

/-- Two `K`-algebra endomorphisms of `L` that agree on `Y₁` are equal. -/
theorem kummer_algHom_ext {f g : KummerField F' d →ₐ[RatFunc F'] KummerField F' d}
    (h : f (kummerY F' d) = g (kummerY F' d)) : f = g := by
  have h' : (f.restrictScalars F' : RatFunc F' →ₐ[F'] KummerField F' d) =
      (g.restrictScalars F' : RatFunc F' →ₐ[F'] KummerField F' d) :=
    ratFunc_algHom_ext h
  ext x
  exact congrArg (fun φ : RatFunc F' →ₐ[F'] KummerField F' d => φ x) h'

end Field

/-! ### The automorphism `σ : Y₁ ↦ ζ Y₁` -/

section Sigma

/-- The substitution `X ↦ ζ X` on `F'[X]`. -/
noncomputable def kummerSubst (ζ : F') : F'[X] →ₐ[F'] F'[X] := aeval (C ζ * X)

/-- The substitution `X ↦ ζ X` is injective for `ζ ≠ 0`. -/
theorem kummerSubst_injective {ζ : F'} (hζ : ζ ≠ 0) : Function.Injective (kummerSubst ζ) := by
  have hinv : ∀ p : F'[X], (kummerSubst ζ⁻¹) (kummerSubst ζ p) = p := by
    intro p
    simp only [kummerSubst, ← comp_eq_aeval]
    rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hζ, C_1, one_mul,
      comp_X]
  intro p q hpq
  rw [← hinv p, ← hinv q, hpq]

variable {ζ : F'}

/-- The `F'`-automorphism `Y₁ ↦ ζ Y₁` of `F'(Y₁)`, as an algebra map. -/
noncomputable def kummerSigmaAux (hζ : ζ ≠ 0) : RatFunc F' →ₐ[F'] RatFunc F' :=
  RatFunc.mapAlgHom (kummerSubst ζ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (kummerSubst_injective hζ))

/-- `σ(Y₁) = ζ Y₁`. -/
theorem kummerSigmaAux_X (hζ : ζ ≠ 0) :
    kummerSigmaAux hζ RatFunc.X = algebraMap F' (RatFunc F') ζ * RatFunc.X := by
  have hφ := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (kummerSubst_injective hζ)
  have h := RatFunc.map_apply_div (kummerSubst ζ) hφ X 1
  rw [map_one, map_one, div_one, map_one, div_one] at h
  have e : kummerSigmaAux hζ (algebraMap F'[X] (RatFunc F') X) =
      RatFunc.map (kummerSubst ζ) hφ (algebraMap F'[X] (RatFunc F') X) := rfl
  rw [← RatFunc.algebraMap_X, e, h, kummerSubst, aeval_X, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rfl

variable (d : ℕ) [NeZero d]

/-- `σ` fixes `K = F'(Y₁^d)` when `ζ^d = 1`. -/
theorem kummerSigmaAux_comp_expand (hζ : ζ ≠ 0) (hζd : ζ ^ d = 1) :
    (kummerSigmaAux hζ).comp (kummerExpand d) = kummerExpand d := by
  apply ratFunc_algHom_ext
  rw [AlgHom.comp_apply, kummerExpand_X, map_pow, kummerSigmaAux_X, mul_pow, ← map_pow, hζd, map_one,
    one_mul]

/-- The automorphism `σ` as a `K`-algebra map of `L`. -/
noncomputable def kummerSigmaHom (hζ : IsPrimitiveRoot ζ d) :
    KummerField F' d →ₐ[RatFunc F'] KummerField F' d :=
  { (kummerSigmaAux (hζ.ne_zero (NeZero.ne d)) : RatFunc F' →+* RatFunc F') with
    commutes' := fun f => congrArg (fun φ : RatFunc F' →ₐ[F'] RatFunc F' => φ f)
      (kummerSigmaAux_comp_expand d (hζ.ne_zero (NeZero.ne d)) hζ.pow_eq_one) }

variable {d}

/-- `σ(Y₁) = ζ Y₁`. -/
theorem kummerSigmaHom_kummerY (hζ : IsPrimitiveRoot ζ d) :
    kummerSigmaHom d hζ (kummerY F' d) = algebraMap F' (KummerField F' d) ζ * kummerY F' d :=
  kummerSigmaAux_X (hζ.ne_zero (NeZero.ne d))

/-- `σ` fixes the constants `F'`. -/
theorem kummerSigmaHom_algebraMap (hζ : IsPrimitiveRoot ζ d) (c : F') :
    kummerSigmaHom d hζ (algebraMap F' (KummerField F' d) c) = algebraMap F' (KummerField F' d) c := by
  rw [← kummer_algebraMap_C, AlgHom.commutes]

/-- `σ^j(Y₁) = ζ^j Y₁`. -/
theorem kummerSigmaHom_pow_kummerY (hζ : IsPrimitiveRoot ζ d) (j : ℕ) :
    (kummerSigmaHom d hζ ^ j) (kummerY F' d) = algebraMap F' (KummerField F' d) (ζ ^ j) * kummerY F' d := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, map_mul, kummerSigmaHom_algebraMap, kummerSigmaHom_kummerY, pow_succ',
      map_mul]
    ring

/-- `σ^d = 1`. -/
theorem kummerSigmaHom_pow_d (hζ : IsPrimitiveRoot ζ d) : kummerSigmaHom d hζ ^ d = 1 := by
  apply kummer_algHom_ext
  rw [kummerSigmaHom_pow_kummerY, hζ.pow_eq_one, map_one, one_mul]
  rfl

/-- The `K`-automorphism `σ : Y₁ ↦ ζ Y₁` of `L` ([IQS17] Lemma 4.1). -/
noncomputable def kummerSigma (hζ : IsPrimitiveRoot ζ d) : KummerField F' d ≃ₐ[RatFunc F'] KummerField F' d :=
  AlgEquiv.ofAlgHom (kummerSigmaHom d hζ) (kummerSigmaHom d hζ ^ (d - 1))
    (by
      apply AlgHom.ext
      intro x
      have h := congrArg (fun φ : KummerField F' d →ₐ[RatFunc F'] KummerField F' d => φ x)
        (kummerSigmaHom_pow_d hζ)
      have e : kummerSigmaHom d hζ ^ d = kummerSigmaHom d hζ * kummerSigmaHom d hζ ^ (d - 1) := by
        rw [← pow_succ']
        congr 1
        have := NeZero.ne d
        omega
      rw [e, AlgHom.mul_apply, AlgHom.one_apply] at h
      exact h)
    (by
      apply AlgHom.ext
      intro x
      have h := congrArg (fun φ : KummerField F' d →ₐ[RatFunc F'] KummerField F' d => φ x)
        (kummerSigmaHom_pow_d hζ)
      have e : kummerSigmaHom d hζ ^ d = kummerSigmaHom d hζ ^ (d - 1) * kummerSigmaHom d hζ := by
        rw [← pow_succ]
        congr 1
        have := NeZero.ne d
        omega
      rw [e, AlgHom.mul_apply, AlgHom.one_apply] at h
      exact h)

/-- The automorphism `σ` acts as the algebra map `kummerSigmaHom`. -/
theorem kummerSigma_apply (hζ : IsPrimitiveRoot ζ d) (x : KummerField F' d) :
    kummerSigma hζ x = kummerSigmaHom d hζ x := rfl

/-- The powers of the automorphism `σ` act as the powers of `kummerSigmaHom`. -/
theorem kummerSigma_pow_apply (hζ : IsPrimitiveRoot ζ d) (j : ℕ) (x : KummerField F' d) :
    (kummerSigma hζ ^ j) x = (kummerSigmaHom d hζ ^ j) x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, pow_succ', AlgHom.mul_apply, kummerSigma_apply]

/-- `σ^j(Y₁) = ζ^j Y₁`. -/
theorem kummerSigma_pow_apply_kummerY (hζ : IsPrimitiveRoot ζ d) (j : ℕ) :
    (kummerSigma hζ ^ j) (kummerY F' d) = algebraMap F' (KummerField F' d) (ζ ^ j) * kummerY F' d := by
  rw [kummerSigma_pow_apply, kummerSigmaHom_pow_kummerY]

/-- `σ` has order `d` ([IQS17] Lemma 4.1: "a `K`-automorphism of degree `d`"). -/
theorem orderOf_kummerSigma (hζ : IsPrimitiveRoot ζ d) : orderOf (kummerSigma hζ) = d := by
  rw [orderOf_eq_iff (Nat.pos_of_ne_zero (NeZero.ne d))]
  refine ⟨?_, fun m hm hm0 h => ?_⟩
  · ext x
    rw [kummerSigma_pow_apply, kummerSigmaHom_pow_d]
    rfl
  · have hY := kummerSigma_pow_apply_kummerY hζ m
    rw [h, AlgEquiv.one_apply] at hY
    have h1 : algebraMap F' (KummerField F' d) (ζ ^ m) = 1 := by
      have hY' := hY.symm
      rw [mul_eq_right₀ (kummerY_ne_zero d)] at hY'
      exact hY'
    rw [map_eq_one_iff _ (algebraMap F' (KummerField F' d)).injective] at h1
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0.ne') (hζ.dvd_of_pow_eq_one m h1)) (not_le.2 hm)

end Sigma

/-! ### `[L : K] = d` by Artin's theorem, and the basis `1, Y₁, …, Y₁^{d−1}` -/

section Degree

open IntermediateField

variable (d : ℕ) [NeZero d]

/-- `Y₁` is a root of the monic polynomial `T^d − X` over `K`. -/
theorem kummerY_isIntegral : IsIntegral (RatFunc F') (kummerY F' d) :=
  ⟨X ^ d - C RatFunc.X, monic_X_pow_sub_C _ (NeZero.ne d), by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, kummerY_pow_eq, sub_self]⟩

/-- `L = K(Y₁)`: every element of `F'(Y₁)` is a quotient of polynomials in `Y₁` with coefficients in `F' ⊆ K`. -/
theorem adjoin_kummerY_eq_top : adjoin (RatFunc F') {kummerY F' d} = ⊤ := by
  refine eq_top_iff.2 fun g _ => (mem_adjoin_simple_iff _ _).2
    ⟨(RatFunc.num (g : RatFunc F')).map (algebraMap F' (RatFunc F')),
      (RatFunc.denom (g : RatFunc F')).map (algebraMap F' (RatFunc F')), ?_⟩
  rw [aeval_map_algebraMap, aeval_map_algebraMap, aeval_kummerY, aeval_kummerY]
  exact (RatFunc.num_div_denom (g : RatFunc F')).symm

/-- `[L : K]` is the degree of the minimal polynomial of `Y₁` (as `L = K(Y₁)`). -/
theorem finrank_kummerField_eq_natDegree_minpoly :
    finrank (RatFunc F') (KummerField F' d) = (minpoly (RatFunc F') (kummerY F' d)).natDegree := by
  rw [← adjoin.finrank (kummerY_isIntegral d), adjoin_kummerY_eq_top, finrank_top']

/-- `L` is finite-dimensional over `K`. -/
instance : FiniteDimensional (RatFunc F') (KummerField F' d) :=
  Module.finite_of_finrank_pos (by
    rw [finrank_kummerField_eq_natDegree_minpoly]
    exact minpoly.natDegree_pos (kummerY_isIntegral d))

/-- `[L : K] ≤ d`, since `Y₁` is a root of `T^d − X`. -/
theorem finrank_kummerField_le : finrank (RatFunc F') (KummerField F' d) ≤ d := by
  rw [finrank_kummerField_eq_natDegree_minpoly]
  have h := minpoly.min (RatFunc F') (kummerY F' d) (monic_X_pow_sub_C (RatFunc.X : RatFunc F') (NeZero.ne d))
    (by rw [map_sub, map_pow, aeval_X, aeval_C, kummerY_pow_eq, sub_self])
  rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero (NeZero.ne d))] at h
  exact natDegree_le_of_degree_le h

variable {d} {ζ : F'}

/-- Artin's theorem for `⟨σ⟩`: `[L : L^{⟨σ⟩}] = |⟨σ⟩| = d`. -/
theorem finrank_fixedField_zpowers_kummerSigma (hζ : IsPrimitiveRoot ζ d) :
    finrank (fixedField (Subgroup.zpowers (kummerSigma hζ))) (KummerField F' d) = d := by
  rw [finrank_fixedField_eq_card, Nat.card_zpowers, orderOf_kummerSigma]

/-- `[L : K] = d` ([IQS17] Lemma 4.1). -/
theorem finrank_kummerField (hζ : IsPrimitiveRoot ζ d) : finrank (RatFunc F') (KummerField F' d) = d := by
  refine le_antisymm (finrank_kummerField_le d) ?_
  rw [← Module.finrank_mul_finrank (RatFunc F') (fixedField (Subgroup.zpowers (kummerSigma hζ))) (KummerField F' d),
    finrank_fixedField_zpowers_kummerSigma hζ]
  exact Nat.le_mul_of_pos_left _ Module.finrank_pos

/-- The fixed field of `⟨σ⟩` is `K`. -/
theorem fixedField_zpowers_kummerSigma (hζ : IsPrimitiveRoot ζ d) :
    fixedField (Subgroup.zpowers (kummerSigma hζ)) = ⊥ := by
  have h := Module.finrank_mul_finrank (RatFunc F') (fixedField (Subgroup.zpowers (kummerSigma hζ)))
    (KummerField F' d)
  rw [finrank_fixedField_zpowers_kummerSigma hζ, finrank_kummerField hζ] at h
  refine finrank_eq_one_iff.1 (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne d)) ?_)
  rw [h, one_mul]

/-- `L / K` is a Galois extension. -/
theorem isGalois_kummerField (hζ : IsPrimitiveRoot ζ d) : IsGalois (RatFunc F') (KummerField F' d) :=
  IsGalois.of_fixedField_eq_bot _ _
    (eq_bot_iff.2 ((fixedField_le le_top).trans (fixedField_zpowers_kummerSigma hζ).le))

/-- `σ` generates the Galois group of `L / K`. -/
theorem zpowers_kummerSigma_eq_top (hζ : IsPrimitiveRoot ζ d) : Subgroup.zpowers (kummerSigma hζ) = ⊤ := by
  rw [← fixingSubgroup_fixedField (Subgroup.zpowers (kummerSigma hζ)), fixedField_zpowers_kummerSigma hζ,
    fixingSubgroup_bot]

/-- `L / K` is a cyclic extension ([IQS17] Lemma 4.1). -/
theorem isCyclic_kummerField (hζ : IsPrimitiveRoot ζ d) : IsCyclic (KummerField F' d ≃ₐ[RatFunc F'] KummerField F' d) :=
  isCyclic_iff_exists_zpowers_eq_top.2 ⟨kummerSigma hζ, zpowers_kummerSigma_eq_top hζ⟩

/-- `1, Y₁, …, Y₁^{d−1}` are linearly independent over `K`. -/
theorem linearIndependent_kummerY_pow (hζ : IsPrimitiveRoot ζ d) :
    LinearIndependent (RatFunc F') (fun i : Fin d => kummerY F' d ^ (i : ℕ)) := by
  have hdeg : (minpoly (RatFunc F') (kummerY F' d)).natDegree = d := by
    rw [← finrank_kummerField_eq_natDegree_minpoly, finrank_kummerField hζ]
  exact (linearIndependent_pow (K := RatFunc F') (kummerY F' d)).comp (Fin.cast hdeg.symm) (Fin.cast_injective _)

/-- The basis `1, Y₁, …, Y₁^{d−1}` of `L` over `K` ([IQS17] Lemma 4.1). -/
noncomputable def kummerBasis (hζ : IsPrimitiveRoot ζ d) : Basis (Fin d) (RatFunc F') (KummerField F' d) :=
  haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_kummerY_pow hζ)
    (by rw [Fintype.card_fin, finrank_kummerField hζ])

/-- The `i`-th vector of `kummerBasis` is `Y₁^i`. -/
theorem kummerBasis_apply (hζ : IsPrimitiveRoot ζ d) (i : Fin d) : kummerBasis hζ i = kummerY F' d ^ (i : ℕ) := by
  simp [kummerBasis]

/-- The products of basis vectors: `Y₁^k Y₁^i = Y₁^{k+i}` if `k + i < d`, and `X Y₁^{k+i−d}` otherwise
([IQS17] Lemma 4.1, with the boundary case corrected). -/
theorem kummerBasis_mul (hζ : IsPrimitiveRoot ζ d) (k i : Fin d) :
    kummerBasis hζ k * kummerBasis hζ i =
      if h : (k : ℕ) + i < d then kummerBasis hζ ⟨k + i, h⟩
      else algebraMap (RatFunc F') (KummerField F' d) RatFunc.X *
        kummerBasis hζ ⟨k + i - d, by have := k.isLt; have := i.isLt; omega⟩ := by
  simp only [kummerBasis_apply, ← pow_add]
  split_ifs with h
  · rfl
  · rw [← kummerY_pow_eq, ← pow_add]
    congr 1
    omega

/-- The structure constants `γ_{kij}` of `L` in the basis `1, Y₁, …, Y₁^{d−1}`: they are `0`, `1` or `X`
([IQS17] Lemma 4.1). -/
theorem kummerBasis_mul_repr (hζ : IsPrimitiveRoot ζ d) (k i j : Fin d) :
    (kummerBasis hζ).repr (kummerBasis hζ k * kummerBasis hζ i) j =
      if (k : ℕ) + i < d then (if (j : ℕ) = k + i then 1 else 0)
      else (if (j : ℕ) + d = k + i then RatFunc.X else 0) := by
  rw [kummerBasis_mul]
  split_ifs with h hj hj
  · rw [Basis.repr_self, Finsupp.single_apply, ite_eq_left (Fin.ext hj.symm)]
  · rw [Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun e => hj (by rw [← e]))]
  · rw [← Algebra.smul_def, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      ite_eq_left (Fin.ext (by simp only; omega)), smul_eq_mul, mul_one]
  · rw [← Algebra.smul_def, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      ite_eq_right (fun e => hj (by rw [← e]; simp only; omega)), smul_zero]

/-- `σ^ℓ(Y₁^i) = ζ^{ℓ i} Y₁^i`. -/
theorem kummerSigma_pow_kummerBasis (hζ : IsPrimitiveRoot ζ d) (ℓ : ℕ) (i : Fin d) :
    (kummerSigma hζ ^ ℓ) (kummerBasis hζ i) =
      algebraMap F' (RatFunc F') (ζ ^ (ℓ * i)) • kummerBasis hζ i := by
  rw [kummerBasis_apply, map_pow, kummerSigma_pow_apply_kummerY, mul_pow, ← map_pow, ← pow_mul, Algebra.smul_def,
    kummer_algebraMap_C]

/-- The matrix `δ_{ℓij}` of `σ^ℓ` in the basis `1, Y₁, …, Y₁^{d−1}`: diagonal with entries `ζ^{ℓ i}`
([IQS17] Lemma 4.1 and the proof of Prop. 4.4). -/
theorem kummerSigma_pow_repr (hζ : IsPrimitiveRoot ζ d) (ℓ : ℕ) (i j : Fin d) :
    (kummerBasis hζ).repr ((kummerSigma hζ ^ ℓ) (kummerBasis hζ i)) j =
      if j = i then algebraMap F' (RatFunc F') (ζ ^ (ℓ * i)) else 0 := by
  rw [kummerSigma_pow_kummerBasis, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [mul_zero]

end Degree

end ShortestVectorLIP.ShrunkSubspace
