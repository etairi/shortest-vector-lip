import SingleExponentialLIP.Groups.CentralSimpleIndex
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Module.Rat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Field

/-!
# The double centralizer of a simple subalgebra of `End_F(T)` (Lemma 14, homogeneous case)

This module formalizes the algebraic facts used in the homogeneous case of Lemma 14 (*Halving
the permutation domain*, §5.1) of the paper *Lattice Isomorphism in Single-Exponential Time via
the Geometry of Shortest Vectors*:

> On the resulting homogeneous module set `A = ℚ[ρ(N₁)]` and `B = End_A(T)`. These are mutually
> centralizing simple algebras with common center `K`. […] There exist a central division
> `K`-algebra `Δ` of degree `s` and positive integers `a, t` such that `A ≃ M_a(Δ)`,
> `B ≃ M_t(Δ^op)`, `dim_ℚ T = [K : ℚ] a t s²`, `r = s min(a, t) ≤ √w`. These identities follow
> by writing `T` as `t` copies of the simple `A`-module `Δ^a` [Voi21, Sec. 7.7]. Choose `J` to be
> the smaller of `A, B` in rational dimension, taking `A` at equality. Since both rational
> dimensions are `[K : ℚ]` times the square of their respective matrix degrees, `J` has degree
> `r`.

## Setting

`F` is a field, `T` a finite-dimensional `F`-vector space and `A ≤ End_F(T)` a simple
`F`-subalgebra (`A : Subalgebra F (Module.End F T)` with `[IsSimpleRing A]`). Its centralizer
`B = Subalgebra.centralizer F A` is the algebra `End_A(T)` of `A`-linear endomorphisms
(`centralizerAlgEquiv`), and `K = commonCenter A = A ⊓ B`. In the paper `F = ℚ`, `A` is the image
of a group algebra on an isotypic summand (Lemma 15, `SingleExponentialLIP.Algorithm.Isotypic`,
`isSimpleRing_isotypicSummand_of_finite`) and `dim T ≤ w`. The field `K` is a `Field` instance on
`commonCenter A`, and `A`, `B` are `K`-algebras (instances `commonCenter.instField`,
`commonCenter.instAlgebraLeft`, `commonCenter.instAlgebraCentralizer`). Over `ℚ`, `K` is a number
field (`commonCenter.numberField`).

## Main results

All are in namespace `SingleExponentialLIP`.

* `isSemisimpleModule_of_isSimpleRing_subalgebra`, `exists_linearEquiv_pi_simple`: `T` is a
  semisimple `A`-module, `T ≃ Sᵗ` and `A ≃ Sᵃ` for one simple `A`-submodule `S ≤ T`, `a, t ≥ 1`.
* `centralizer_centralizer_of_isSimpleRing`: **double centralizer**, `C(B) = A`.
* `isSimpleRing_centralizer` (instance): `B` is simple.
* `map_center_eq_commonCenter`, `map_center_centralizer_eq_commonCenter`,
  `commonCenter_centralizer`: `A` and `B` have the same center `K = A ∩ B`, and
  `isField_commonCenter`: it is a field. `commonCenter.isCentral_left`,
  `commonCenter.isCentral_centralizer`: `A` and `B` are central `K`-algebras.
* `exists_matrix_structure_of_isSimpleRing`: a central division `K`-algebra `Δ` of degree `s` and
  `a, t ≥ 1` with `A ≃ₐ[K] M_a(Δ)`, `B ≃ₐ[K] M_t(Δᵐᵒᵖ)`, `dim_F T = [K : F] a t s²`,
  `dim_F A = [K : F] (as)²` and `dim_F B = [K : F] (ts)²`.
* `exists_degree_of_isSimpleRing`: with `r = s min(a, t)`, `r² ≤ dim_F T`, and the algebra `J` of
  smaller `F`-dimension (`A` at equality) has `dim_K J = r²`, so it is central simple over `K`
  of degree `r`; `inf_centralizer_eq_map_center`: `A ∩ B = Z(A) = K`.
* `exists_matrix_structure_degree_of_isSimpleRing`: all of the above with the same `Δ, s, a, t`.
* `lemma14_homogeneous_rat`: the statement for `F = ℚ`, with `K` a number field.

## Proof

* `T` is a module over the simple Artinian ring `A`, hence semisimple and isotypic (Mathlib's
  Wedderburn–Artin file), so `T ≃ Sᵗ` and `A ≃ Sᵃ` for any simple submodule `S ≤ T`.
* Double centralizer: an element `g` of `C(B)` is an endomorphism of `T` as a module over
  `End_A(T) ≃ B`; by the Jacobson density theorem (Mathlib,
  `Module.Finite.toModuleEnd_moduleEnd_surjective`) it is the action of some `a ∈ A`.
* With `E = End_A(S)` (a division ring by Schur's lemma) and `Δ = Eᵒᵖ`:
  `A ≃ End_A(A)ᵒᵖ ≃ End_A(Sᵃ)ᵒᵖ ≃ M_a(E)ᵒᵖ ≃ M_a(Δ)` (`algEquivMatrixOfLinearEquiv`, the
  argument of Mathlib's Wedderburn–Artin theorem) and `B ≃ End_A(T) ≃ End_A(Sᵗ) ≃ M_t(E) ≃
  M_t(Δᵒᵖ)` (`centralizerAlgEquivMatrixOfLinearEquiv`), all `K`-linear. Then `Δ` is central over
  `K` because `A` is (`isCentral_of_isCentral_matrix`), and `B ≃ M_t(Δᵒᵖ)` is simple.
* `dim_K Δ = s²` (`exists_finrank_eq_sq_of_isCentral`): `L ⊗_K Δ` is simple for `L` an algebraic
  closure of `K` (`isSimpleRing_tensorProduct_of_isCentral` of
  `SingleExponentialLIP.Groups.CentralSimpleIndex`), hence `≃ M_s(L)`.
* Dimensions: `dim_K A = a² s²`, `dim_K B = t² s²`, the tower law gives `dim_F A`, `dim_F B`, and
  `dim_F A = a dim_F S`, `dim_F T = t dim_F S` give `dim_F S = [K : F] a s²` and
  `dim_F T = [K : F] a t s²`. The degree statements are arithmetic (`lemma14_degree_arith`).

No hypothesis is assumed: everything is proved from Mathlib (and
`isSimpleRing_tensorProduct_of_isCentral`).

## Findings

* No gap: every identity in the quoted passage holds as stated, for any field `F` in place of `ℚ`.
* The pointer [Voi21, Sec. 7.7] is imprecise. The decomposition "`T` is `t` copies of the simple
  `A`-module" is [Voi21, Corollary 7.3.9] (§7.3, p. 102), and `A ≃ M_a(Δ)` is Wedderburn–Artin,
  [Voi21, Main Theorem 7.3.10 and Corollary 7.3.12] (§7.3, pp. 102–103). Section 7.7 contains
  the double centralizer theorem, [Voi21, Proposition 7.7.8] (p. 110: `C_B(A)` simple,
  `dim B = dim A · dim C_B(A)`, `C_B(C_B(A)) = A`), applied with Voight's `B := End_ℚ(T)`; its
  proof (p. 111) contains `End_{M_n(D)}(V^r) ≃ M_r(D^op)`, the step behind `B ≃ M_t(Δ^op)`. That
  `dim_K Δ` is a square (the degree `s`) is not in §7.7; it follows from [Voi21, Proposition
  7.5.3(b)] (p. 105), Wedderburn–Artin and [Voi21, Exercise 2.9(b)] (p. 32; also Exercise 7.17,
  p. 119), as in the proof of [Voi21, Proposition 7.6.1, (ii) ⇒ (iv)] (p. 108). The common
  center and `dim_ℚ T = [K : ℚ] a t s²` are not stated by Voight; they follow from Proposition
  7.7.8(c) and from the computation `dim_F V^r = r n dim_F D` in the proof of Proposition
  7.7.8(b) (p. 111).
* To apply these results to the image algebra `(restrictAlg gens V hV).range` of
  `SingleExponentialLIP.Algorithm.Isotypic` outside that file, the binder
  `[IsSimpleRing (restrictAlg gens V hV).range]` needs the same local instance
  `addCommGroupSubspace` (or the instance supplied by `isSimpleRing_isotypicSummand_of_finite`);
  with it, every theorem here applies with `T = V`.

## References

* [Voi21] J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021:
  Exercise 2.9 (p. 32), Corollary 7.2.13 (p. 99), 7.2.16 (p. 100), Lemmas 7.3.5 and 7.3.7
  (p. 101), Corollary 7.3.9 (p. 102), Main Theorem 7.3.10 (pp. 102–103), Corollary 7.3.12
  (p. 103), Example 7.5.2 and Proposition 7.5.3 (p. 105), Proposition 7.6.1 (pp. 107–108),
  Proposition 7.7.8 (pp. 110–111), Exercises 7.5 (p. 117) and 7.17 (p. 119). Edition note: the
  Chapter 7 page numbers here are 1–2 higher than in the author's PDF v1.0.7u (for example
  Corollary 7.3.9 on p. 100 and Proposition 7.7.8 on p. 108 there), presumably because they
  follow the 2021 Springer edition; the statement numbers agree, and Exercise 2.9(b) is on p. 32
  in both.
-/

universe u v

namespace SingleExponentialLIP

open Module
open scoped TensorProduct

/-! ## Facts on central simple algebras and dimensions -/

section CentralSimple

/-- If the matrix algebra `M_n(D)` (`n ≥ 1`) is central over `K`, then so is `D`: a central
element `z` of `D` gives the central scalar matrix `z · 1` ([Voi21, Exercise 7.5(b)], p. 117:
`Z(M_n(R)) = Z(R)`). -/
theorem isCentral_of_isCentral_matrix (K D : Type*) [CommSemiring K] [Semiring D] [Algebra K D]
    (n : ℕ) [NeZero n] [Algebra.IsCentral K (Matrix (Fin n) (Fin n) D)] :
    Algebra.IsCentral K D where
  out z hz := by
    have hmem : Matrix.scalar (Fin n) (z : D) ∈
        Subalgebra.center K (Matrix (Fin n) (Fin n) D) := by
      rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]
      exact Subalgebra.mem_map.2 ⟨z, hz, rfl⟩
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out hmem)
    refine Algebra.mem_bot.2 ⟨c, ?_⟩
    have h := congrFun (congrFun hc 0) 0
    simpa [Matrix.algebraMap_matrix_apply] using h

/-- **A central simple algebra has square dimension** (its degree `s`): for `L` an algebraic
closure of `K`, `L ⊗_K D` is simple (`isSimpleRing_tensorProduct_of_isCentral`, [Voi21,
Proposition 7.5.3(b)], p. 105), hence `≃ M_s(L)` by Wedderburn–Artin over an algebraically closed
field ([Voi21, Exercise 2.9(b)], p. 32: "if `F = F^al` is algebraically closed, then `D = F`"; also
Exercise 7.17, p. 119), and `dim_K D = dim_L (L ⊗_K D) = s²`. This is the argument of [Voi21,
proof of Proposition 7.6.1, (ii) ⇒ (iv)] (p. 108). -/
theorem exists_finrank_eq_sq_of_isCentral (K D : Type*) [Field K] [Ring D] [Algebra K D]
    [Algebra.IsCentral K D] [IsSimpleRing D] [FiniteDimensional K D] :
    ∃ s : ℕ, 0 < s ∧ finrank K D = s ^ 2 := by
  have : IsSimpleRing (AlgebraicClosure K ⊗[K] D) :=
    isSimpleRing_tensorProduct_of_isCentral K (AlgebraicClosure K) D
  obtain ⟨n, hn, ⟨ψ⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed (AlgebraicClosure K)
      (AlgebraicClosure K ⊗[K] D)
  refine ⟨n, Nat.pos_of_ne_zero hn.out, ?_⟩
  have h1 := ψ.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin,
    mul_one] at h1
  rw [h1, sq]

/-- If `M ≃ Nⁿ` as modules over an `F`-algebra `R`, then `dim_F M = n dim_F N`. -/
theorem finrank_eq_mul_of_linearEquiv_pi {F R M N : Type*} [Field F] [Ring R] [Algebra F R]
    [AddCommGroup M] [AddCommGroup N] [Module F M] [Module F N] [Module R M] [Module R N]
    [IsScalarTower F R M] [IsScalarTower F R N] [Module.Finite F N] {n : ℕ}
    (e : M ≃ₗ[R] (Fin n → N)) : finrank F M = n * finrank F N := by
  rw [(e.restrictScalars F).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The arithmetic of Lemma 14: if `dim T = k a t s²`, `dim A = k (as)²` and `dim B = k (ts)²`
with `k, s ≥ 1`, then `r = s min(a, t)` satisfies `r² ≤ dim T`, and the smaller of `A, B` (`A` at
equality) has matrix degree `r`. -/
theorem lemma14_degree_arith {k s a t dT dA dB : ℕ} (hk : 0 < k) (hs : 0 < s)
    (hT : dT = k * a * t * s ^ 2) (hA : dA = k * (a * s) ^ 2) (hB : dB = k * (t * s) ^ 2) :
    (s * min a t) ^ 2 ≤ dT ∧ (dA ≤ dB → (a * s) ^ 2 = (s * min a t) ^ 2) ∧
      (dB < dA → (t * s) ^ 2 = (s * min a t) ^ 2) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have hmin : min a t * min a t ≤ a * t := Nat.mul_le_mul (min_le_left a t) (min_le_right a t)
    calc (s * min a t) ^ 2 = 1 * (min a t * min a t) * s ^ 2 := by ring
      _ ≤ k * (a * t) * s ^ 2 := by gcongr; exact hk
      _ = dT := by rw [hT]; ring
  · rw [hA, hB] at h
    have h1 : (a * s) ^ 2 ≤ (t * s) ^ 2 := Nat.le_of_mul_le_mul_left h hk
    have h2 : a * s ≤ t * s := (Nat.pow_le_pow_iff_left two_ne_zero).1 h1
    rw [min_eq_left (Nat.le_of_mul_le_mul_right h2 hs), mul_comm s a]
  · rw [hA, hB] at h
    have h1 : (t * s) ^ 2 < (a * s) ^ 2 := Nat.lt_of_mul_lt_mul_left h
    have h2 : t * s < a * s := (Nat.pow_lt_pow_iff_left two_ne_zero).1 h1
    rw [min_eq_right (Nat.lt_of_mul_lt_mul_right h2).le, mul_comm s t]

end CentralSimple

variable {F : Type v} [Field F] {T : Type u} [AddCommGroup T] [Module F T]

/-- The common center `K = A ∩ C(A)` of a subalgebra `A ≤ End_F(T)` and its centralizer
`C(A) = End_A(T)`. For a simple `A` it is the center of both (`map_center_eq_commonCenter`,
`map_center_centralizer_eq_commonCenter`). -/
def commonCenter (A : Subalgebra F (Module.End F T)) : Subalgebra F (Module.End F T) :=
  A ⊓ Subalgebra.centralizer F (A : Set (Module.End F T))

/-! ## The common center, the centralizer, and the `K`-algebra structures -/

section Basic

variable (A : Subalgebra F (Module.End F T))

theorem mem_commonCenter_iff {x : Module.End F T} :
    x ∈ commonCenter A ↔ x ∈ A ∧ ∀ y ∈ A, y * x = x * y :=
  Iff.rfl

theorem commonCenter_le : commonCenter A ≤ A := inf_le_left

theorem commonCenter_le_centralizer :
    commonCenter A ≤ Subalgebra.centralizer F (A : Set (Module.End F T)) :=
  inf_le_right

/-- `A ∩ B = K`, by definition of `K`. -/
theorem inf_centralizer_eq_commonCenter :
    A ⊓ Subalgebra.centralizer F (A : Set (Module.End F T)) = commonCenter A :=
  rfl

/-- **`K` is the center of `A`**: the image of `Z(A)` in `End_F(T)` is `A ∩ C(A)`. -/
theorem map_center_eq_commonCenter : (Subalgebra.center F A).map A.val = commonCenter A := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_commonCenter_iff A).2 ⟨y.2, fun g hg =>
      congrArg Subtype.val (Subalgebra.mem_center_iff.1 hy ⟨g, hg⟩)⟩
  · intro hx
    obtain ⟨hxA, hxc⟩ := (mem_commonCenter_iff A).1 hx
    exact ⟨⟨x, hxA⟩, Subalgebra.mem_center_iff.2 fun g => Subtype.ext (hxc g g.2), rfl⟩

/-- **`A ∩ B = Z(A) = K`** (Lemma 14, case `J = A`: "`ρ(N₁ ∩ P₁) ⊆ A ∩ B = K`"). -/
theorem inf_centralizer_eq_map_center :
    A ⊓ Subalgebra.centralizer F (A : Set (Module.End F T)) = (Subalgebra.center F A).map A.val :=
  (map_center_eq_commonCenter A).symm

variable [IsSimpleRing A]

/-- **The common center of a simple subalgebra is a field** ([Voi21, Example 7.5.2], p. 105:
"The center `Z(B)` of a simple `F`-algebra is a field"), through Mathlib's
`IsSimpleRing.isField_center`. -/
theorem isField_commonCenter : IsField (commonCenter A) where
  exists_pair_ne := by
    refine ⟨0, 1, fun h => ?_⟩
    have h1 : ((1 : commonCenter A) : Module.End F T) = 0 := by rw [← h]; rfl
    have h2 : ((1 : A) : Module.End F T) = ((0 : A) : Module.End F T) := h1
    exact one_ne_zero (Subtype.ext h2)
  mul_comm x y := Subtype.ext
    (((mem_commonCenter_iff A).1 x.2).2 y ((mem_commonCenter_iff A).1 y.2).1).symm
  mul_inv_cancel := by
    intro x hx
    have hxA := ((mem_commonCenter_iff A).1 x.2).1
    have hxc := ((mem_commonCenter_iff A).1 x.2).2
    let x' : Subring.center A := ⟨⟨x, hxA⟩, Subring.mem_center_iff.2 fun g =>
      Subtype.ext (hxc g g.2)⟩
    have hx' : x' ≠ 0 := by
      intro h
      apply hx
      exact Subtype.ext (congrArg (fun z : Subring.center A => ((z : A) : Module.End F T)) h)
    obtain ⟨y', hy'⟩ := (IsSimpleRing.isField_center A).mul_inv_cancel hx'
    refine ⟨⟨((y' : A) : Module.End F T), (mem_commonCenter_iff A).2
      ⟨(y' : A).2, fun g hg => ?_⟩⟩, ?_⟩
    · exact congrArg Subtype.val (Subring.mem_center_iff.1 y'.2 ⟨g, hg⟩)
    · exact Subtype.ext (congrArg (fun z : Subring.center A => ((z : A) : Module.End F T)) hy')

/-- The field structure on `K` (its ring structure is that of the subalgebra). -/
noncomputable instance commonCenter.instField : Field (commonCenter A) :=
  (isField_commonCenter A).toField

/-- `A` is a `K`-algebra (`K` is central in `A`). -/
noncomputable instance commonCenter.instAlgebraLeft : Algebra (commonCenter A) A :=
  RingHom.toAlgebra' (Subalgebra.inclusion (commonCenter_le A)).toRingHom fun c x =>
    Subtype.ext (((mem_commonCenter_iff A).1 c.2).2 x x.2).symm

/-- `B = C(A)` is a `K`-algebra (`K ⊆ A` commutes with `B`). -/
noncomputable instance commonCenter.instAlgebraCentralizer :
    Algebra (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) :=
  RingHom.toAlgebra' (Subalgebra.inclusion (commonCenter_le_centralizer A)).toRingHom fun c x =>
    Subtype.ext (x.2 c ((mem_commonCenter_iff A).1 c.2).1)

theorem commonCenter.algebraMap_left_coe (c : commonCenter A) :
    ((algebraMap (commonCenter A) A c : A) : Module.End F T) = c :=
  rfl

theorem commonCenter.algebraMap_centralizer_coe (c : commonCenter A) :
    ((algebraMap (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) c :
      Subalgebra.centralizer F (A : Set (Module.End F T))) : Module.End F T) = c :=
  rfl

instance commonCenter.isScalarTower_left : IsScalarTower F (commonCenter A) A :=
  ⟨fun f c x => Subtype.ext (smul_mul_assoc f (c : Module.End F T) (x : Module.End F T))⟩

instance commonCenter.isScalarTower_centralizer :
    IsScalarTower F (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) :=
  ⟨fun f c x => Subtype.ext (smul_mul_assoc f (c : Module.End F T) (x : Module.End F T))⟩

instance commonCenter.isScalarTower_module : IsScalarTower (commonCenter A) A T :=
  ⟨fun _ _ _ => rfl⟩

instance commonCenter.smulCommClass_module : SMulCommClass A (commonCenter A) T :=
  ⟨fun a c x =>
    congrArg (fun φ : Module.End F T => φ x) (((mem_commonCenter_iff A).1 c.2).2 a a.2)⟩

instance commonCenter.smulCommClass_module' : SMulCommClass (commonCenter A) A T :=
  SMulCommClass.symm _ _ _

/-- `A` is a central `K`-algebra: an element of `A` commuting with `A` lies in `A ∩ C(A)`. -/
instance commonCenter.isCentral_left : Algebra.IsCentral (commonCenter A) A where
  out z hz := Algebra.mem_bot.2 ⟨⟨z, (mem_commonCenter_iff A).2 ⟨z.2, fun g hg =>
    congrArg Subtype.val (Subalgebra.mem_center_iff.1 hz ⟨g, hg⟩)⟩⟩, rfl⟩

/-- **`B = End_A(T)`**: the centralizer of `A` is the algebra of `A`-linear endomorphisms of `T`,
as `K`-algebras. -/
noncomputable def centralizerAlgEquiv :
    Subalgebra.centralizer F (A : Set (Module.End F T)) ≃ₐ[commonCenter A] Module.End A T where
  toFun f :=
    { toFun := fun x => (f : Module.End F T) x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun a x => (congrArg (fun φ : Module.End F T => φ x) (f.2 a a.2)).symm }
  invFun φ := ⟨φ.restrictScalars F, fun a ha => LinearMap.ext fun y => (φ.map_smul ⟨a, ha⟩ y).symm⟩
  left_inv _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  right_inv _ := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => rfl
  map_add' _ _ := LinearMap.ext fun _ => rfl
  commutes' _ := LinearMap.ext fun _ => rfl

theorem centralizerAlgEquiv_apply (f : Subalgebra.centralizer F (A : Set (Module.End F T)))
    (x : T) : centralizerAlgEquiv A f x = (f : Module.End F T) x :=
  rfl

end Basic

/-- A simple subalgebra acts on a nonzero space. -/
theorem nontrivial_of_isSimpleRing_subalgebra (A : Subalgebra F (Module.End F T))
    [IsSimpleRing A] : Nontrivial T := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact one_ne_zero (Subtype.ext (LinearMap.ext fun x => Subsingleton.elim _ _) : (1 : A) = 0)

/-! ## Matrix forms from a simple module -/

section SimpleModule

variable (A : Subalgebra F (Module.End F T)) [IsSimpleRing A]
  {S : Type u} [AddCommGroup S] [Module A S] [Module (commonCenter A) S]
  [IsScalarTower (commonCenter A) A S]

/-- `A ≃ M_a(End_A(S)ᵒᵖ)` as `K`-algebras, from `A ≃ Sᵃ` as left `A`-modules:
`A ≃ End_A(A)ᵒᵖ ≃ End_A(Sᵃ)ᵒᵖ ≃ M_a(End_A(S))ᵒᵖ ≃ M_a(End_A(S)ᵒᵖ)`. This is the argument of
Wedderburn–Artin ([Voi21, proof of Main Theorem 7.3.10], pp. 102–103; Mathlib's
`IsSimpleRing.exists_algEquiv_matrix_end_mulOpposite`). -/
noncomputable def algEquivMatrixOfLinearEquiv {a : ℕ} (ea : A ≃ₗ[A] (Fin a → S)) :
    A ≃ₐ[commonCenter A] Matrix (Fin a) (Fin a) (Module.End A S)ᵐᵒᵖ :=
  (AlgEquiv.opOp (commonCenter A) A).trans <| (AlgEquiv.op
    ((AlgEquiv.moduleEndSelf (commonCenter A)).trans ((ea.conjAlgEquiv (commonCenter A)).trans
      (endVecAlgEquivMatrixEnd (Fin a) (commonCenter A) A S)))).trans AlgEquiv.mopMatrix.symm

/-- `B ≃ M_t(End_A(S)) ≃ M_t(End_A(S)ᵒᵖᵒᵖ)` as `K`-algebras, from `T ≃ Sᵗ` as `A`-modules:
`B ≃ End_A(T) ≃ End_A(Sᵗ) ≃ M_t(End_A(S))`. This is the computation
"`End_{M_n(D)}(V^r) ≃ M_r(End_{M_n(D)}(V)) ≃ M_r(D^op)`" of [Voi21, proof of Proposition
7.7.8(a)] (p. 111), see also [Voi21, 7.2.16] (p. 100). -/
noncomputable def centralizerAlgEquivMatrixOfLinearEquiv {t : ℕ} (et : T ≃ₗ[A] (Fin t → S)) :
    Subalgebra.centralizer F (A : Set (Module.End F T)) ≃ₐ[commonCenter A]
      Matrix (Fin t) (Fin t) (Module.End A S)ᵐᵒᵖᵐᵒᵖ :=
  (centralizerAlgEquiv A).trans <| (et.conjAlgEquiv (commonCenter A)).trans <|
    (endVecAlgEquivMatrixEnd (Fin t) (commonCenter A) A S).trans
      (AlgEquiv.mapMatrix (AlgEquiv.opOp (commonCenter A) (Module.End A S)))

/-- `dim_K A = a² dim_K End_A(S)ᵒᵖ` when `A ≃ Sᵃ`. -/
theorem finrank_left_eq_of_linearEquiv {a : ℕ} (ea : A ≃ₗ[A] (Fin a → S)) :
    finrank (commonCenter A) A = a ^ 2 * finrank (commonCenter A) (Module.End A S)ᵐᵒᵖ := by
  rw [(algEquivMatrixOfLinearEquiv A ea).toLinearEquiv.finrank_eq, Module.finrank_matrix,
    Fintype.card_fin, sq]

/-- `dim_K B = t² dim_K End_A(S)ᵒᵖ` when `T ≃ Sᵗ`. -/
theorem finrank_centralizer_eq_of_linearEquiv {t : ℕ} (et : T ≃ₗ[A] (Fin t → S)) :
    finrank (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) =
      t ^ 2 * finrank (commonCenter A) (Module.End A S)ᵐᵒᵖ := by
  rw [(centralizerAlgEquivMatrixOfLinearEquiv A et).toLinearEquiv.finrank_eq,
    Module.finrank_matrix, Fintype.card_fin,
    ← (MulOpposite.opLinearEquiv (commonCenter A) (M := (Module.End A S)ᵐᵒᵖ)).finrank_eq, sq]

/-- `End_A(S)ᵒᵖ` is central over `K` when `A ≃ Sᵃ`, `a ≥ 1`, since `A ≃ M_a(End_A(S)ᵒᵖ)` is. -/
theorem isCentral_end_mulOpposite {a : ℕ} (ha : 0 < a) (ea : A ≃ₗ[A] (Fin a → S)) :
    Algebra.IsCentral (commonCenter A) (Module.End A S)ᵐᵒᵖ := by
  have : NeZero a := ⟨ha.ne'⟩
  have : Algebra.IsCentral (commonCenter A) (Matrix (Fin a) (Fin a) (Module.End A S)ᵐᵒᵖ) :=
    Algebra.IsCentral.of_algEquiv _ _ _ (algEquivMatrixOfLinearEquiv A ea)
  exact isCentral_of_isCentral_matrix _ _ a

end SimpleModule

/-- For a simple module `S`, `End_A(S)ᵒᵖ` is a division ring (Schur's lemma, [Voi21, Corollary
7.2.13], p. 99), hence a simple ring. -/
theorem isSimpleRing_end_mulOpposite {R S : Type*} [Ring R] [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] : IsSimpleRing (Module.End R S)ᵐᵒᵖ :=
  @DivisionRing.isSimpleRing (Module.End R S)ᵐᵒᵖ MulOpposite.instDivisionRing

/-! ## Finite dimension: semisimplicity, double centralizer, structure theorem -/

section FiniteDimensional

variable [FiniteDimensional F T] (A : Subalgebra F (Module.End F T))

theorem isArtinianRing_subalgebra_end : IsArtinianRing A := IsArtinianRing.of_finite F A

attribute [local instance] isArtinianRing_subalgebra_end

theorem moduleFinite_subalgebra_end : Module.Finite A T :=
  Module.Finite.of_restrictScalars_finite F A T

attribute [local instance] moduleFinite_subalgebra_end

variable [IsSimpleRing A]

/-- **`T` is a semisimple `A`-module**: `A` is simple and Artinian, hence semisimple
([Voi21, Lemma 7.3.7], p. 101), and every module over a semisimple ring is semisimple
([Voi21, Lemma 7.3.5(c)], p. 101). -/
theorem isSemisimpleModule_of_isSimpleRing_subalgebra : IsSemisimpleModule A T := inferInstance

attribute [local instance] isSemisimpleModule_of_isSimpleRing_subalgebra

/-- **`T` is `t` copies of the simple `A`-module** ([Voi21, Corollary 7.3.9], p. 102: "Let `B` be a
simple `F`-algebra and let `V` be a left `B`-module. Then `V ≃ I^{⊕n}` for some `n ≥ 1`, where `I`
is a simple left `B`-module", here for `V = T ≠ 0` and for `V = A`): there are a simple
`A`-submodule `S ≤ T` and `a, t ≥ 1` with `A ≃ Sᵃ` and `T ≃ Sᵗ` as `A`-modules. -/
theorem exists_linearEquiv_pi_simple :
    ∃ (S : Submodule A T) (_ : IsSimpleModule A S) (a t : ℕ), 0 < a ∧ 0 < t ∧
      Nonempty (A ≃ₗ[A] (Fin a → S)) ∧ Nonempty (T ≃ₗ[A] (Fin t → S)) := by
  have := nontrivial_of_isSimpleRing_subalgebra A
  obtain ⟨t, ht, S, hS, ⟨et⟩⟩ := (IsSimpleRing.isIsotypic A T).linearEquiv_fun
  obtain ⟨a, ⟨ea⟩⟩ := ((IsSimpleRing.isIsotypic A A).isIsotypicOfType A S).linearEquiv_fun
  refine ⟨S, hS, a, t, Nat.pos_of_ne_zero fun h0 => ?_, Nat.pos_of_ne_zero ht.out, ⟨ea⟩, ⟨et⟩⟩
  subst h0
  exact not_subsingleton A ea.injective.subsingleton

/-- **Double centralizer theorem**: `C(C(A)) = A` ([Voi21, Proposition 7.7.8(c)], p. 110, with
Voight's central simple algebra `B := End_F(T)`: "`C_B(C_B(A)) = A`"). Proof: an element of
`C(C(A))` is an endomorphism of `T` over `End_A(T) = C(A)`, hence the action of an element of
`A` by the Jacobson density theorem (`Module.Finite.toModuleEnd_moduleEnd_surjective`), in
place of Voight's dimension count. -/
theorem centralizer_centralizer_of_isSimpleRing :
    Subalgebra.centralizer F
      (Subalgebra.centralizer F (A : Set (Module.End F T)) : Set (Module.End F T)) = A := by
  refine le_antisymm (fun g hg => ?_) (Subalgebra.le_centralizer_centralizer F)
  have : Module.Finite (Module.End A T) T := Module.Finite.of_restrictScalars_finite F _ T
  let g' : Module.End (Module.End A T) T :=
    { toFun := g
      map_add' := map_add g
      map_smul' := fun φ x => by
        have hφ : (φ.restrictScalars F : Module.End F T) ∈
            Subalgebra.centralizer F (A : Set (Module.End F T)) := by
          intro a ha
          ext y
          exact (φ.map_smul ⟨a, ha⟩ y).symm
        exact (congrArg (fun ψ : Module.End F T => ψ x) (hg _ hφ)).symm }
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective g'
  have : (a : Module.End F T) = g := by
    ext x
    exact congrArg (fun ψ : Module.End (Module.End A T) T => ψ x) ha
  exact this ▸ a.2

/-- **`K` is the center of `B`**: the image of `Z(B)` in `End_F(T)` is `A ∩ C(A)` (from the
double centralizer theorem). -/
theorem map_center_centralizer_eq_commonCenter :
    (Subalgebra.center F (Subalgebra.centralizer F (A : Set (Module.End F T)))).map
      (Subalgebra.centralizer F (A : Set (Module.End F T))).val = commonCenter A := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine (mem_commonCenter_iff A).2 ⟨(centralizer_centralizer_of_isSimpleRing A).le ?_, y.2⟩
    exact fun g hg => congrArg Subtype.val (Subalgebra.mem_center_iff.1 hy ⟨g, hg⟩)
  · intro hx
    obtain ⟨hxA, hxc⟩ := (mem_commonCenter_iff A).1 hx
    refine ⟨⟨x, hxc⟩, Subalgebra.mem_center_iff.2 fun g => Subtype.ext ?_, rfl⟩
    exact (g.2 x hxA).symm

/-- **`A` and `B` have the same common center**: `B ∩ C(B) = A ∩ C(A)`. -/
theorem commonCenter_centralizer :
    commonCenter (Subalgebra.centralizer F (A : Set (Module.End F T))) = commonCenter A := by
  rw [commonCenter, centralizer_centralizer_of_isSimpleRing A, commonCenter, inf_comm]

/-- `B` is a central `K`-algebra. -/
instance commonCenter.isCentral_centralizer :
    Algebra.IsCentral (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) where
  out z hz := by
    have hzA : (z : Module.End F T) ∈ A := (centralizer_centralizer_of_isSimpleRing A).le
      fun g hg => congrArg Subtype.val (Subalgebra.mem_center_iff.1 hz ⟨g, hg⟩)
    exact Algebra.mem_bot.2 ⟨⟨z, (mem_commonCenter_iff A).2 ⟨hzA, z.2⟩⟩, rfl⟩

instance commonCenter.finiteDimensional_left : FiniteDimensional (commonCenter A) A :=
  Module.Finite.of_restrictScalars_finite F _ _

instance commonCenter.finiteDimensional_centralizer :
    FiniteDimensional (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) :=
  Module.Finite.of_restrictScalars_finite F _ _

/-- The tower law `dim_F A = [K : F] dim_K A`. -/
theorem finrank_left_eq_finrank_mul :
    finrank F A = finrank F (commonCenter A) * finrank (commonCenter A) A :=
  (Module.finrank_mul_finrank F (commonCenter A) A).symm

/-- The tower law `dim_F B = [K : F] dim_K B`. -/
theorem finrank_centralizer_eq_finrank_mul :
    finrank F (Subalgebra.centralizer F (A : Set (Module.End F T))) =
      finrank F (commonCenter A) *
        finrank (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) := by
  have : Module.Free (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) :=
    Module.Free.of_divisionRing _ _
  exact (Module.finrank_mul_finrank F (commonCenter A) _).symm

section SimpleModule

variable {S : Type u} [AddCommGroup S] [Module A S] [Module (commonCenter A) S]
  [IsScalarTower (commonCenter A) A S] [IsSimpleModule A S] [Module F S] [IsScalarTower F A S]
  [Module.Finite F S]

/-- **Structure theorem for a given simple module.** Let `S` be a simple `A`-module with `A ≃ Sᵃ`
and `T ≃ Sᵗ`, `a ≥ 1`. With `Δ = End_A(S)ᵒᵖ` (central over `K`, `isCentral_end_mulOpposite`),
`dim_K Δ = s²` for some `s ≥ 1`, and `dim_K A = (as)²`, `dim_K B = (ts)²`,
`dim_F T = [K : F] a t s²`, `dim_F A = [K : F] (as)²`, `dim_F B = [K : F] (ts)²`. -/
theorem exists_finrank_structure_of_linearEquiv {a t : ℕ} (ha : 0 < a)
    (ea : A ≃ₗ[A] (Fin a → S)) (et : T ≃ₗ[A] (Fin t → S)) :
    ∃ s : ℕ, 0 < s ∧ finrank (commonCenter A) (Module.End A S)ᵐᵒᵖ = s ^ 2 ∧
      finrank (commonCenter A) A = (a * s) ^ 2 ∧
      finrank (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) =
        (t * s) ^ 2 ∧
      finrank F T = finrank F (commonCenter A) * a * t * s ^ 2 ∧
      finrank F A = finrank F (commonCenter A) * (a * s) ^ 2 ∧
      finrank F (Subalgebra.centralizer F (A : Set (Module.End F T))) =
        finrank F (commonCenter A) * (t * s) ^ 2 := by
  have : IsSimpleRing (Module.End A S)ᵐᵒᵖ := isSimpleRing_end_mulOpposite
  have := isCentral_end_mulOpposite A ha ea
  have : FiniteDimensional (commonCenter A) (Module.End A S)ᵐᵒᵖ := by
    have : Module.Finite (commonCenter A) (Matrix (Fin a) (Fin a) (Module.End A S)ᵐᵒᵖ) :=
      Module.Finite.equiv (algEquivMatrixOfLinearEquiv A ea).toLinearEquiv
    exact Module.Finite.of_surjective
      (Matrix.entryLinearMap (commonCenter A) _ (⟨0, ha⟩ : Fin a) (⟨0, ha⟩ : Fin a))
      fun x => ⟨fun _ _ => x, rfl⟩
  obtain ⟨s, hs, hsq⟩ := exists_finrank_eq_sq_of_isCentral (commonCenter A) (Module.End A S)ᵐᵒᵖ
  have hKA : finrank (commonCenter A) A = (a * s) ^ 2 := by
    rw [finrank_left_eq_of_linearEquiv A ea, hsq, mul_pow]
  have hKB : finrank (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) =
      (t * s) ^ 2 := by
    rw [finrank_centralizer_eq_of_linearEquiv A et, hsq, mul_pow]
  have hFA : finrank F A = finrank F (commonCenter A) * (a * s) ^ 2 := by
    rw [← hKA, finrank_left_eq_finrank_mul]
  have hFB : finrank F (Subalgebra.centralizer F (A : Set (Module.End F T))) =
      finrank F (commonCenter A) * (t * s) ^ 2 := by
    rw [← hKB, finrank_centralizer_eq_finrank_mul]
  have hAS : finrank F A = a * finrank F S :=
    finrank_eq_mul_of_linearEquiv_pi (F := F) (R := A) (M := A) (N := S) ea
  have hTS : finrank F T = t * finrank F S :=
    finrank_eq_mul_of_linearEquiv_pi (F := F) (R := A) (M := T) (N := S) et
  have hS : finrank F S = finrank F (commonCenter A) * a * s ^ 2 := by
    refine Nat.eq_of_mul_eq_mul_left ha ?_
    rw [← hAS, hFA]
    ring
  refine ⟨s, hs, hsq, hKA, hKB, ?_, hFA, hFB⟩
  rw [hTS, hS]
  ring

/-- **Structure theorem for a given simple module**, with `Δ = End_A(S)ᵒᵖ` packaged
existentially, together with the degree statements of Lemma 14 (`lemma14_degree_arith`). -/
theorem exists_matrix_structure_degree_of_linearEquiv {a t : ℕ} (ha : 0 < a)
    (ea : A ≃ₗ[A] (Fin a → S)) (et : T ≃ₗ[A] (Fin t → S)) :
    ∃ (Δ : Type u) (_ : DivisionRing Δ) (_ : Algebra (commonCenter A) Δ),
      Algebra.IsCentral (commonCenter A) Δ ∧ FiniteDimensional (commonCenter A) Δ ∧
      ∃ s : ℕ, 0 < s ∧ finrank (commonCenter A) Δ = s ^ 2 ∧
        Nonempty (A ≃ₐ[commonCenter A] Matrix (Fin a) (Fin a) Δ) ∧
        Nonempty (Subalgebra.centralizer F (A : Set (Module.End F T)) ≃ₐ[commonCenter A]
          Matrix (Fin t) (Fin t) Δᵐᵒᵖ) ∧
        finrank F T = finrank F (commonCenter A) * a * t * s ^ 2 ∧
        finrank F A = finrank F (commonCenter A) * (a * s) ^ 2 ∧
        finrank F (Subalgebra.centralizer F (A : Set (Module.End F T))) =
          finrank F (commonCenter A) * (t * s) ^ 2 ∧
        finrank (commonCenter A) A = (a * s) ^ 2 ∧
        finrank (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) =
          (t * s) ^ 2 ∧
        (s * min a t) ^ 2 ≤ finrank F T ∧
        (finrank F A ≤ finrank F (Subalgebra.centralizer F (A : Set (Module.End F T))) →
          finrank (commonCenter A) A = (s * min a t) ^ 2) ∧
        (finrank F (Subalgebra.centralizer F (A : Set (Module.End F T))) < finrank F A →
          finrank (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) =
            (s * min a t) ^ 2) := by
  obtain ⟨s, hs, hsq, hKA, hKB, hT, hFA, hFB⟩ :=
    exists_finrank_structure_of_linearEquiv A ha ea et
  have hk : 0 < finrank F (commonCenter A) := Module.finrank_pos
  obtain ⟨h1, h2, h3⟩ := lemma14_degree_arith hk hs hT hFA hFB
  refine ⟨(Module.End A S)ᵐᵒᵖ, MulOpposite.instDivisionRing, MulOpposite.instAlgebra,
    isCentral_end_mulOpposite A ha ea, ?_, s, hs, hsq, ⟨algEquivMatrixOfLinearEquiv A ea⟩,
    ⟨centralizerAlgEquivMatrixOfLinearEquiv A et⟩, hT, hFA, hFB, hKA, hKB, h1,
    fun h => hKA.trans (h2 h), fun h => hKB.trans (h3 h)⟩
  have : Module.Finite (commonCenter A) (Matrix (Fin a) (Fin a) (Module.End A S)ᵐᵒᵖ) :=
    Module.Finite.equiv (algEquivMatrixOfLinearEquiv A ea).toLinearEquiv
  exact Module.Finite.of_surjective
    (Matrix.entryLinearMap (commonCenter A) _ (⟨0, ha⟩ : Fin a) (⟨0, ha⟩ : Fin a))
    fun x => ⟨fun _ _ => x, rfl⟩

end SimpleModule

/-- **Lemma 14, homogeneous case: the structure of `A` and `B = C(A)`, with the degree
statements.** For a simple subalgebra `A ≤ End_F(T)` with common center `K = A ∩ C(A)` (a field),
there are a central division `K`-algebra `Δ` of degree `s` and `a, t ≥ 1` such that
`A ≃ₐ[K] M_a(Δ)`, `C(A) ≃ₐ[K] M_t(Δᵒᵖ)`, `dim_F T = [K : F] a t s²`, `dim_F A = [K : F] (as)²`,
`dim_F C(A) = [K : F] (ts)²`, `dim_K A = (as)²`, `dim_K C(A) = (ts)²`, and with `r = s min(a, t)`:
`r² ≤ dim_F T`, and the smaller of `A, C(A)` in `F`-dimension (`A` at equality) has `K`-dimension
`r²`. -/
theorem exists_matrix_structure_degree_of_isSimpleRing :
    ∃ (Δ : Type u) (_ : DivisionRing Δ) (_ : Algebra (commonCenter A) Δ),
      Algebra.IsCentral (commonCenter A) Δ ∧ FiniteDimensional (commonCenter A) Δ ∧
      ∃ s a t : ℕ, 0 < s ∧ 0 < a ∧ 0 < t ∧ finrank (commonCenter A) Δ = s ^ 2 ∧
        Nonempty (A ≃ₐ[commonCenter A] Matrix (Fin a) (Fin a) Δ) ∧
        Nonempty (Subalgebra.centralizer F (A : Set (Module.End F T)) ≃ₐ[commonCenter A]
          Matrix (Fin t) (Fin t) Δᵐᵒᵖ) ∧
        finrank F T = finrank F (commonCenter A) * a * t * s ^ 2 ∧
        finrank F A = finrank F (commonCenter A) * (a * s) ^ 2 ∧
        finrank F (Subalgebra.centralizer F (A : Set (Module.End F T))) =
          finrank F (commonCenter A) * (t * s) ^ 2 ∧
        finrank (commonCenter A) A = (a * s) ^ 2 ∧
        finrank (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) =
          (t * s) ^ 2 ∧
        (s * min a t) ^ 2 ≤ finrank F T ∧
        (finrank F A ≤ finrank F (Subalgebra.centralizer F (A : Set (Module.End F T))) →
          finrank (commonCenter A) A = (s * min a t) ^ 2) ∧
        (finrank F (Subalgebra.centralizer F (A : Set (Module.End F T))) < finrank F A →
          finrank (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) =
            (s * min a t) ^ 2) := by
  have := nontrivial_of_isSimpleRing_subalgebra A
  obtain ⟨t, ht, S, hS, ⟨et⟩⟩ := (IsSimpleRing.isIsotypic A T).linearEquiv_fun
  obtain ⟨a, ⟨ea⟩⟩ := ((IsSimpleRing.isIsotypic A A).isIsotypicOfType A S).linearEquiv_fun
  have ha : 0 < a := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    exact not_subsingleton A ea.injective.subsingleton
  have : Module.Finite F S :=
    Module.Finite.of_injective (S.subtype.restrictScalars F) Subtype.val_injective
  obtain ⟨Δ, i1, i2, hc, hf, s, hs, hsq, hA, hB, hT, hFA, hFB, hKA, hKB, h1, h2, h3⟩ :=
    exists_matrix_structure_degree_of_linearEquiv A ha ea et
  exact ⟨Δ, i1, i2, hc, hf, s, a, t, hs, ha, Nat.pos_of_ne_zero ht.out, hsq, hA, hB, hT, hFA, hFB,
    hKA, hKB, h1, h2, h3⟩

/-- **Lemma 14, homogeneous case: the structure theorem** ("There exist a central division
`K`-algebra `Δ` of degree `s` and positive integers `a, t` such that `A ≃ M_a(Δ)`,
`B ≃ M_t(Δ^op)`, `dim_ℚ T = [K : ℚ] a t s²`"), for any field `F` in place of `ℚ`, with also
`dim_F A = [K : F] (as)²` and `dim_F B = [K : F] (ts)²`. Here `K = commonCenter A` is the common
center of `A` and `B`. The paper cites [Voi21, Sec. 7.7]: see the module docstring for the precise
statements used (Corollary 7.3.9, Main Theorem 7.3.10, Corollary 7.3.12, Proposition 7.7.8 and
its proof). -/
theorem exists_matrix_structure_of_isSimpleRing :
    ∃ (Δ : Type u) (_ : DivisionRing Δ) (_ : Algebra (commonCenter A) Δ),
      Algebra.IsCentral (commonCenter A) Δ ∧ FiniteDimensional (commonCenter A) Δ ∧
      ∃ s a t : ℕ, 0 < s ∧ 0 < a ∧ 0 < t ∧ finrank (commonCenter A) Δ = s ^ 2 ∧
        Nonempty (A ≃ₐ[commonCenter A] Matrix (Fin a) (Fin a) Δ) ∧
        Nonempty (Subalgebra.centralizer F (A : Set (Module.End F T)) ≃ₐ[commonCenter A]
          Matrix (Fin t) (Fin t) Δᵐᵒᵖ) ∧
        finrank F T = finrank F (commonCenter A) * a * t * s ^ 2 ∧
        finrank F A = finrank F (commonCenter A) * (a * s) ^ 2 ∧
        finrank F (Subalgebra.centralizer F (A : Set (Module.End F T))) =
          finrank F (commonCenter A) * (t * s) ^ 2 := by
  obtain ⟨Δ, i1, i2, hc, hf, s, a, t, hs, ha, ht, hsq, hA, hB, hT, hFA, hFB, -⟩ :=
    exists_matrix_structure_degree_of_isSimpleRing A
  exact ⟨Δ, i1, i2, hc, hf, s, a, t, hs, ha, ht, hsq, hA, hB, hT, hFA, hFB⟩

/-- **Lemma 14, homogeneous case: the degree** ("`r = s min(a, t) ≤ √w`. […] Choose `J` to be the
smaller of `A, B` in rational dimension, taking `A` at equality. […] `J` has degree `r`"). There
are `s, a, t ≥ 1` with `dim_F T = [K : F] a t s²`, `dim_K A = (as)²`, `dim_K B = (ts)²`, such
that `r = s min(a, t)` satisfies `r² ≤ dim_F T` (so `r ≤ √w` when `dim T ≤ w`), and
`dim_K J = r²` for `J = A` if `dim_F A ≤ dim_F B` and `J = B` otherwise. Both `A` and `B` are
central simple `K`-algebras (`commonCenter.isCentral_left`, `commonCenter.isCentral_centralizer`,
`isSimpleRing_centralizer`, `commonCenter.finiteDimensional_left`,
`commonCenter.finiteDimensional_centralizer`), so `J` is central simple of degree `r`. -/
theorem exists_degree_of_isSimpleRing :
    ∃ s a t : ℕ, 0 < s ∧ 0 < a ∧ 0 < t ∧
      finrank F T = finrank F (commonCenter A) * a * t * s ^ 2 ∧
      finrank (commonCenter A) A = (a * s) ^ 2 ∧
      finrank (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) =
        (t * s) ^ 2 ∧
      (s * min a t) ^ 2 ≤ finrank F T ∧
      (finrank F A ≤ finrank F (Subalgebra.centralizer F (A : Set (Module.End F T))) →
        finrank (commonCenter A) A = (s * min a t) ^ 2) ∧
      (finrank F (Subalgebra.centralizer F (A : Set (Module.End F T))) < finrank F A →
        finrank (commonCenter A) (Subalgebra.centralizer F (A : Set (Module.End F T))) =
          (s * min a t) ^ 2) := by
  obtain ⟨Δ, i1, i2, hc, hf, s, a, t, hs, ha, ht, hsq, hA, hB, hT, hFA, hFB, hKA, hKB, h1, h2,
    h3⟩ := exists_matrix_structure_degree_of_isSimpleRing A
  exact ⟨s, a, t, hs, ha, ht, hT, hKA, hKB, h1, h2, h3⟩

/-- **The centralizer of a simple subalgebra is simple** ([Voi21, Proposition 7.7.8(a)], p. 110,
with Voight's `B := End_F(T)`: "`C_B(A)` is a simple `F`-algebra"): `C(A) ≃ M_t(Δᵒᵖ)` with `Δ` a
division ring. -/
instance isSimpleRing_centralizer :
    IsSimpleRing (Subalgebra.centralizer F (A : Set (Module.End F T))) := by
  obtain ⟨Δ, _, _, -, -, s, a, t, -, -, ht, -, -, ⟨φB⟩, -⟩ :=
    exists_matrix_structure_of_isSimpleRing A
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  exact IsSimpleRing.of_ringEquiv φB.symm.toRingEquiv inferInstance

end FiniteDimensional

/-! ## The rational case -/

section Rat

variable {V : Type u} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  (A : Subalgebra ℚ (Module.End ℚ V)) [IsSimpleRing A]

/-- **Over `ℚ`, the common center `K` is a number field.** -/
instance commonCenter.numberField : NumberField (commonCenter A) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (commonCenter A)).injective
  to_finiteDimensional := by
    have h := FiniteDimensional.finiteDimensional_subalgebra (F := ℚ) (commonCenter A)
    convert h
    exact Subsingleton.elim _ _

/-- Over `ℚ`, `[K : ℚ]` does not depend on the `ℚ`-module structure of `K`: the one of the field
`K` (used by `Module.finrank ℚ (commonCenter A)`) and the one of the subalgebra `K ≤ End_ℚ(V)`
(used, for `F = ℚ`, in the statements above) agree, as do all `ℚ`-module structures. -/
theorem finrank_rat_commonCenter_eq_toSubmodule :
    finrank ℚ (commonCenter A) = finrank ℚ (Subalgebra.toSubmodule (commonCenter A)) := by
  rw [Subalgebra.finrank_toSubmodule]
  congr! 1
  exact Subsingleton.elim _ _

/-- **Lemma 14, homogeneous case, over `ℚ`.** For a simple subalgebra `A ≤ End_ℚ(V)`
(`V` finite-dimensional) and `B = C(A)`: `B` is simple, `C(B) = A`, `A ∩ B = K` is the center of
`A` and of `B` and a number field, and there are a central division `K`-algebra `Δ` of degree `s`
and `a, t ≥ 1` with `A ≃ₐ[K] M_a(Δ)`, `B ≃ₐ[K] M_t(Δᵒᵖ)`, `dim_ℚ V = [K : ℚ] a t s²`, such that
`r = s min(a, t)` satisfies `r² ≤ dim_ℚ V`, and the smaller of `A, B` in rational dimension
(`A` at equality) has `K`-dimension `r²`. -/
theorem lemma14_homogeneous_rat :
    IsSimpleRing (Subalgebra.centralizer ℚ (A : Set (Module.End ℚ V))) ∧
      Subalgebra.centralizer ℚ
        (Subalgebra.centralizer ℚ (A : Set (Module.End ℚ V)) : Set (Module.End ℚ V)) = A ∧
      A ⊓ Subalgebra.centralizer ℚ (A : Set (Module.End ℚ V)) = commonCenter A ∧
      (Subalgebra.center ℚ A).map A.val = commonCenter A ∧
      (Subalgebra.center ℚ (Subalgebra.centralizer ℚ (A : Set (Module.End ℚ V)))).map
        (Subalgebra.centralizer ℚ (A : Set (Module.End ℚ V))).val = commonCenter A ∧
      NumberField (commonCenter A) ∧
      ∃ (Δ : Type u) (_ : DivisionRing Δ) (_ : Algebra (commonCenter A) Δ),
        Algebra.IsCentral (commonCenter A) Δ ∧
        ∃ s a t : ℕ, 0 < s ∧ 0 < a ∧ 0 < t ∧ finrank (commonCenter A) Δ = s ^ 2 ∧
          Nonempty (A ≃ₐ[commonCenter A] Matrix (Fin a) (Fin a) Δ) ∧
          Nonempty (Subalgebra.centralizer ℚ (A : Set (Module.End ℚ V)) ≃ₐ[commonCenter A]
            Matrix (Fin t) (Fin t) Δᵐᵒᵖ) ∧
          finrank ℚ V = finrank ℚ (commonCenter A) * a * t * s ^ 2 ∧
          (s * min a t) ^ 2 ≤ finrank ℚ V ∧
          (finrank ℚ A ≤ finrank ℚ (Subalgebra.centralizer ℚ (A : Set (Module.End ℚ V))) →
            finrank (commonCenter A) A = (s * min a t) ^ 2) ∧
          (finrank ℚ (Subalgebra.centralizer ℚ (A : Set (Module.End ℚ V))) < finrank ℚ A →
            finrank (commonCenter A) (Subalgebra.centralizer ℚ (A : Set (Module.End ℚ V))) =
              (s * min a t) ^ 2) := by
  obtain ⟨Δ, i1, i2, hc, -, s, a, t, hs, ha, ht, hsq, hA, hB, hT, -, -, -, -, h1, h2, h3⟩ :=
    exists_matrix_structure_degree_of_isSimpleRing A
  refine ⟨inferInstance, centralizer_centralizer_of_isSimpleRing A, rfl,
    map_center_eq_commonCenter A, map_center_centralizer_eq_commonCenter A, inferInstance,
    Δ, i1, i2, hc, s, a, t, hs, ha, ht, hsq, hA, hB, ?_, h1, h2, h3⟩
  rw [finrank_rat_commonCenter_eq_toSubmodule, Subalgebra.finrank_toSubmodule]
  exact hT

end Rat

end SingleExponentialLIP
