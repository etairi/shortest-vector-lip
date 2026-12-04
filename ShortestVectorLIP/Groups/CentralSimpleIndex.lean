import ShortestVectorLIP.Groups.AbelianSections
import ShortestVectorLIP.Cited.Structural
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basis
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The pointwise stabilizer of a central simple algebra

This module formalizes the second part of Lemma 12 (*Indices controlled by the permutation
action*, §5.1) of the paper *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors*:

> Suppose `P' ≤ P` normalizes a central simple `K`-algebra `J` of degree `r` acting on `T`, and
> fixes the number field `K` pointwise under conjugation. The subgroup of `P'` fixing `J`
> pointwise has index at most `2^{O(r log(2r))} 2w² 3^{m/3}`.

## Abstract form

The finite group `P'` is an abstract finite group `G`, and its conjugation action on `J` is a
homomorphism `α : G →* (J ≃ₐ[K] J)`: conjugation maps `J` to itself and fixes `K` pointwise, so
it acts by `K`-algebra automorphisms. The subgroup of `G` fixing `J` pointwise is `α.ker`
(`mem_ker_algEquiv_iff`), and its index is `|I|` for the image `I = α.range`
(`Subgroup.index_ker`). The algebra `J` is a ring with `[Algebra K J]`, `[Algebra.IsCentral K J]`,
`[IsSimpleRing J]`, `[FiniteDimensional K J]` and `finrank K J = r²` (degree `r`), and `K` is a
field with an embedding `ι : K →+* ℂ` (every number field has one).

## The paper's proof, step by step

"Choose an embedding `K ↪ ℂ`. Since `J ⊗_K ℂ ≃ M_r(ℂ)`, the conjugation image `I` on `J` embeds
in `PGL_r(ℂ)` [Voi21, Sec. 7.7]. The inverse image of `I` in `SL_r(ℂ)` is finite with kernel of
order `r`. Jordan's theorem gives an abelian subgroup `I₀ ≤ I` of index `2^{O(r log(2r))}` by
taking the image of an abelian subgroup of this lift [Col07]. The preimage of `I₀` in `P'`
exhibits `I₀` as an abelian section of `P`. Multiplying `[I : I₀]` by the bound for `|I₀|` in
(22) proves the assertion."

1. `ℂ ⊗_K J` is a simple ring: [Voi21, Proposition 7.5.3(b)], proved here for `L ⊗_K J` with
   `L` any division algebra over `K` (`isSimpleRing_tensorProduct_of_isCentral`), by Voight's
   argument with a nonzero element of an ideal having the fewest nonzero coefficients.
2. `ℂ ⊗_K J ≃ M_r(ℂ)`: Mathlib's Wedderburn–Artin theorem over algebraically closed fields
   (`IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed`) and a dimension count
   (`nonempty_algEquiv_matrix_of_isCentral`, for any algebraically closed `L ⊇ K`).
3. `Aut(M_n(F)) ≃ GL_n(F)/F^× = PGL_n(F)` [Voi21, Main Theorem 7.7.1 (Skolem–Noether) and
   Example 7.7.5]: conjugation `matrixConj` is surjective (`exists_matrixConj_eq`, an elementary
   proof with matrix units) and its kernel consists of the scalar matrices
   (`mem_ker_matrixConj_iff`). Base change `f ↦ id ⊗ f` is injective (`baseChangeAut_injective`),
   so `Aut_K(J)` embeds in `Aut_ℂ(M_r(ℂ)) ≃ PGL_r(ℂ)` (`exists_injective_algEquiv_matrix`).
4. The inverse image `slPreimage I` of a group `I` of automorphisms of `M_r(ℂ)` in `SL_r(ℂ)`
   maps onto `I` (`slPreimageToAut_surjective`), its kernel has exactly `r` elements, the scalar
   matrices `ζ · 1` with `ζ^r = 1` (`card_ker_slPreimageToAut`), and it is finite when `I` is
   (`finite_slPreimage`); `|slPreimage I| = r |I|` (`card_slPreimage`).
5. Jordan's theorem [Col07], through `collins_uniform` (from the hypotheses `CollinsTheoremA` and
   `CollinsCorollary3` of `ShortestVectorLIP.Cited.Structural`), gives the lift an abelian
   normal subgroup of index at most `(2r)^{Cr} = 2^{C r log₂(2r)}`, and its image in `I` is an
   abelian normal subgroup `I₀` of index at most `(2r)^{Cr}` (`hasAbelianNormalOfIndexLE_matrixAut`,
   `hasAbelianNormalOfIndexLE_algEquiv`).
6. `U = α⁻¹(I₀)` contains `V = ker α` with `U/V ≃ I₀` abelian, and
   `[G : ker α] = [G : U] [U : ker α] = [I : I₀] |U/V|` (`exists_abelianSection_index_ker_eq`).

No fact about central simple algebras is assumed: steps 1–4 are proved from Mathlib. The only
cited result used is Jordan's theorem in the form of [Col07] (step 5). Its part
`CollinsCorollary3` is proved, with Müller's bound `25^{n²}` (`collinsCorollary3_holds`,
`ShortestVectorLIP.Groups.Jordan`); only `CollinsTheoremA` remains cited. The sharp bound (22) for
the abelian section comes from Kovács–Praeger [KP89, Corollary], which is proved
(`kovacsPraeger`, in `ShortestVectorLIP.Groups.KovacsPraeger.Corollary`; used through
`card_quotient_cube_le_of_field` of `ShortestVectorLIP.Groups.AbelianSections`). The sharp
statements (`card_quotient_cube_le_of_subgroup`, `index_ker_cube_le_of_field`,
`index_ker_le_of_field`, `index_ker_le_of_numberField`) are not used by Theorem 1: Lemma 14
(`Halving.lemma12_index_le`) bounds the abelian section by the weak form
`card_quotient_le_two_pow` of `ShortestVectorLIP.Groups.AbelianQuotientBound`, which suffices
there.

## Findings

* No gap was found: every step of the paper's argument is formalized here, including "kernel of
  order `r`" (`card_ker_slPreimageToAut`) and the passage from `I₀ ≤ I` to an abelian section of
  `P'` (step 6, where `V = ker α` is normal in `U` and `U/V ≃ I₀`). The hypothesis that `P'` fixes
  `K` pointwise is what makes the action `K`-linear, hence `ℂ`-linear after base change. That `K`
  is a number field is used only to embed `K` in `ℂ`.
* Citation detail: [Voi21, §7.7] contains Skolem–Noether (Main Theorem 7.7.1), `Aut(B) ≃ B^×/F^×`
  (Corollary 7.7.4) and `Aut(M_n(F)) ≃ PGL_n(F)` (Example 7.7.5), which give the embedding into
  `PGL_r(ℂ)`. The splitting `J ⊗_K ℂ ≃ M_r(ℂ)` is not in §7.7: it follows from
  Proposition 7.5.3(b) (§7.5) and Wedderburn–Artin (§7.3), as in the proof of
  Proposition 7.6.1, (ii) ⇒ (iv) (§7.6, p. 108). Voight's chapter assumes finite-dimensional
  algebras ("Throughout this chapter, let `B` be a finite-dimensional `F`-algebra", p. 97), while
  `ℂ` is infinite-dimensional over `K`; the proof of Proposition 7.5.3 does not use the
  assumption, and Voight himself applies it to `B ⊗_F F^al` (p. 108). Step 1 is proved here
  without any dimension assumption on `L`.

## Main results

All are in namespace `ShortestVectorLIP`.

* `isSimpleRing_tensorProduct_of_isCentral`: `L ⊗_K A` is simple for `A` central simple over `K`
  and `L` a division algebra over `K` ([Voi21, Prop. 7.5.3(b)]).
* `exists_matrixConj_eq`, `mem_ker_matrixConj_iff`: Skolem–Noether for `M_n(F)` and the kernel of
  conjugation ([Voi21, Ex. 7.7.5]).
* `nonempty_algEquiv_matrix_of_isCentral`: `L ⊗_K J ≃ M_r(L)` for `L` algebraically closed.
* `exists_injective_algEquiv_matrix`: `Aut_K(J) ↪ Aut_L(M_r(L))`.
* `card_ker_slPreimageToAut`, `finite_slPreimage`, `card_slPreimage`: the lift to `SL_r(ℂ)` is
  finite with kernel of order `r`.
* `hasAbelianNormalOfIndexLE_algEquiv`: a finite group of automorphisms of a central simple
  algebra of degree `r` (over a subfield of `ℂ`) has an abelian normal subgroup of index at most
  `(2r)^{Cr}`, given [Col07].
* `exists_abelianSection_index_ker_eq`: `[G : ker α] = [G : U] |U/V|` for an abelian section
  `U/V` of `G` with `[G : U] ≤ (2r)^{Cr}`.
* `index_ker_le_of_abelianSections`: **Lemma 12, second part**, with a parameter `A` bounding the
  orders of abelian sections: `[G : ker α] ≤ (2r)^{Cr} A`.
* `card_quotient_cube_le_of_subgroup`: (22) for every abelian section of `G` (cubed form).
* `index_ker_cube_le_of_field`, `index_ker_le_of_field`, `index_ker_le_of_numberField`: the same
  with (22), i.e. `[G : ker α] ≤ (2r)^{Cr} · 2w² · 3^{m/3}` (cubed in `ℕ`, and in `ℝ`), given
  [Col07] ([KP89] is proved). These four are not used by Theorem 1.

## References

* [Voi21] J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021:
  Proposition 7.5.3 (p. 105), Main Theorem 7.7.1 (p. 108), Corollary 7.7.4 and Example 7.7.5
  (p. 109). Edition note: these page numbers are 1–2 higher than in the author's PDF v1.0.7u
  (Proposition 7.5.3 on p. 104, Main Theorem 7.7.1 and Corollary 7.7.4 on p. 107, Example 7.7.5
  on p. 108), presumably because they follow the 2021 Springer edition; the statement numbers
  agree.
* [Col07] M. J. Collins, *On Jordan's theorem for complex linear groups*, J. Group Theory 10
  (2007), 411–423.
* [KP89] L. G. Kovács and C. E. Praeger, *Finite permutation groups with large abelian
  quotients*, Pacific J. Math. 136 (1989), 283–292 (proved in
  `ShortestVectorLIP.Groups.KovacsPraeger.Corollary`).
-/

universe u v w x

namespace ShortestVectorLIP

open TensorProduct

/-! ## Step 1: base change of a central simple algebra is simple -/

section BaseChangeSimple

variable {K : Type*} [Field K] {L : Type*} [DivisionRing L] [Algebra K L]
  {A : Type*} [Ring A] [Algebra K A]

/-- In coordinates `x = ∑ᵢ bᵢ ⊗ aᵢ` for a basis `b` of `L`, left multiplication by `1 ⊗ a`
multiplies every coefficient on the left by `a`. -/
theorem equivFinsuppOfBasisLeft_one_tmul_mul {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι K L) (a : A) (x : L ⊗[K] A) (i : ι) :
    equivFinsuppOfBasisLeft b ((1 : L) ⊗ₜ[K] a * x) i = a * equivFinsuppOfBasisLeft b x i := by
  induction x using TensorProduct.inductionOn with
  | tmul ℓ a' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, equivFinsuppOfBasisLeft_apply_tmul_apply,
      equivFinsuppOfBasisLeft_apply_tmul_apply, mul_smul_comm]
  | add x y hx hy =>
    rw [mul_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy, mul_add]

/-- In coordinates `x = ∑ᵢ bᵢ ⊗ aᵢ` for a basis `b` of `L`, right multiplication by `1 ⊗ a`
multiplies every coefficient on the right by `a`. -/
theorem equivFinsuppOfBasisLeft_mul_one_tmul {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι K L) (a : A) (x : L ⊗[K] A) (i : ι) :
    equivFinsuppOfBasisLeft b (x * (1 : L) ⊗ₜ[K] a) i = equivFinsuppOfBasisLeft b x i * a := by
  induction x using TensorProduct.inductionOn with
  | tmul ℓ a' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, equivFinsuppOfBasisLeft_apply_tmul_apply,
      equivFinsuppOfBasisLeft_apply_tmul_apply, smul_mul_assoc]
  | add x y hx hy =>
    rw [add_mul, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy, add_mul]

variable (K L A) in
/-- **[Voi21, Proposition 7.5.3(b)]** for `L ⊗_K A`: if `A` is a central simple `K`-algebra and
`L` is a division algebra over `K` (for example a field extension of `K`), then `L ⊗_K A` is a
simple ring. Neither algebra needs to be finite-dimensional.

Voight's proof: let `I` be a nonzero two-sided ideal. Write elements as `∑ᵢ bᵢ ⊗ aᵢ` for a
`K`-basis `(bᵢ)` of `L`, and pick `x ∈ I ∖ {0}` with the fewest nonzero coefficients, supported
on `S`, and `i₀ ∈ S`. The coefficients at `i₀` of the elements of `I` supported in `S` form a
nonzero two-sided ideal of `A`, hence contain `1`; let `y` be such an element. For `a ∈ A`, the
element `(1 ⊗ a) y - y (1 ⊗ a)` of `I` is supported in `S ∖ {i₀}`, so it vanishes by minimality.
Thus every coefficient of `y` is central, i.e. lies in `K`, and `y = ℓ ⊗ 1` with `ℓ ≠ 0`. Then
`1 = (ℓ⁻¹ ⊗ 1) y ∈ I`. -/
theorem isSimpleRing_tensorProduct_of_isCentral [Algebra.IsCentral K A] [IsSimpleRing A] :
    IsSimpleRing (L ⊗[K] A) := by
  classical
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rcases eq_or_ne I ⊥ with hI | hI
  · exact Or.inl hI
  right
  let b := Module.Basis.ofVectorSpace K L
  let e := equivFinsuppOfBasisLeft (N := A) b
  -- a nonzero element of `I` with the fewest nonzero coefficients
  have hex : ∃ n, ∃ x ∈ I, x ≠ 0 ∧ (e x).support.card = n := by
    obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra h
      exact hI (eq_bot_iff.2 fun x hx => (TwoSidedIdeal.mem_bot _).2
        (not_not.1 fun hx0 => h ⟨x, hx, hx0⟩))
    exact ⟨_, x, hxI, hx0, rfl⟩
  obtain ⟨x, hxI, hx0, hxn⟩ := Nat.find_spec hex
  have hmin : ∀ y ∈ I, y ≠ 0 → Nat.find hex ≤ (e y).support.card :=
    fun y hy hy0 => Nat.find_min' hex ⟨y, hy, hy0, rfl⟩
  set S := (e x).support with hS
  obtain ⟨i₀, hi₀⟩ : S.Nonempty := by
    rw [hS, Finsupp.support_nonempty_iff]
    exact fun h => hx0 (e.map_eq_zero_iff.mp h)
  -- the coefficients at `i₀` of the elements of `I` supported in `S` form a two-sided ideal
  let T : TwoSidedIdeal A := TwoSidedIdeal.mk' {a | ∃ y ∈ I, (e y).support ⊆ S ∧ e y i₀ = a}
    ⟨0, I.zero_mem, by simp, by simp⟩
    (by
      rintro _ _ ⟨y, hy, hyS, rfl⟩ ⟨z, hz, hzS, rfl⟩
      refine ⟨y + z, I.add_mem hy hz, ?_, by simp⟩
      rw [map_add]
      exact Finsupp.support_add.trans (Finset.union_subset hyS hzS))
    (by
      rintro _ ⟨y, hy, hyS, rfl⟩
      refine ⟨-y, I.neg_mem hy, ?_, by simp⟩
      rw [map_neg, Finsupp.support_neg]
      exact hyS)
    (by
      rintro a _ ⟨y, hy, hyS, rfl⟩
      refine ⟨(1 : L) ⊗ₜ[K] a * y, I.mul_mem_left _ _ hy, fun j hj => hyS ?_,
        equivFinsuppOfBasisLeft_one_tmul_mul b a y i₀⟩
      rw [Finsupp.mem_support_iff] at hj ⊢
      intro h
      exact hj (by rw [equivFinsuppOfBasisLeft_one_tmul_mul, h, mul_zero]))
    (by
      rintro _ a ⟨y, hy, hyS, rfl⟩
      refine ⟨y * (1 : L) ⊗ₜ[K] a, I.mul_mem_right _ _ hy, fun j hj => hyS ?_,
        equivFinsuppOfBasisLeft_mul_one_tmul b a y i₀⟩
      rw [Finsupp.mem_support_iff] at hj ⊢
      intro h
      exact hj (by rw [equivFinsuppOfBasisLeft_mul_one_tmul, h, zero_mul]))
  have hT : T = ⊤ := by
    refine (eq_bot_or_eq_top T).resolve_left fun hT => ?_
    have hmem : e x i₀ ∈ T := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 ⟨x, hxI, le_rfl, rfl⟩
    rw [hT, TwoSidedIdeal.mem_bot] at hmem
    exact (Finsupp.mem_support_iff.mp hi₀) hmem
  obtain ⟨y, hyI, hyS, hy1⟩ : ∃ y ∈ I, (e y).support ⊆ S ∧ e y i₀ = (1 : A) := by
    have h1 : (1 : A) ∈ T := by rw [hT]; exact TwoSidedIdeal.mem_top A
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 h1
  -- every coefficient of `y` is central
  have hcen : ∀ i, ∀ a : A, a * e y i = e y i * a := by
    intro i a
    set z := (1 : L) ⊗ₜ[K] a * y - y * (1 : L) ⊗ₜ[K] a with hz
    have hzI : z ∈ I := I.sub_mem (I.mul_mem_left _ _ hyI) (I.mul_mem_right _ _ hyI)
    have hzc : ∀ j, e z j = a * e y j - e y j * a := fun j => by
      rw [hz, map_sub, Finsupp.sub_apply, equivFinsuppOfBasisLeft_one_tmul_mul,
        equivFinsuppOfBasisLeft_mul_one_tmul]
    have hzS : (e z).support ⊆ S.erase i₀ := by
      intro j hj
      rw [Finsupp.mem_support_iff, hzc] at hj
      refine Finset.mem_erase.2 ⟨fun hji => hj (by rw [hji, hy1, mul_one, one_mul, sub_self]),
        hyS (Finsupp.mem_support_iff.2 fun h => hj (by rw [h, mul_zero, zero_mul, sub_self]))⟩
    have hz0 : z = 0 := by
      by_contra hz0
      have h1 := hmin z hzI hz0
      have h2 := Finset.card_le_card hzS
      rw [Finset.card_erase_of_mem hi₀, hxn] at h2
      have h3 : 0 < S.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
      rw [hxn] at h3
      omega
    have := hzc i
    rw [hz0, map_zero, Finsupp.zero_apply] at this
    exact sub_eq_zero.mp this.symm
  have hK : ∀ i, ∃ c : K, e y i = algebraMap K A c := fun i =>
    (Algebra.IsCentral.mem_center_iff K).1 (Subalgebra.mem_center_iff.2 fun a => hcen i a)
  choose c hc using hK
  -- so `y = ℓ ⊗ 1` with `ℓ ≠ 0`
  set ℓ : L := (e y).sum fun i _ => c i • b i with hℓ
  have hyℓ : y = ℓ ⊗ₜ[K] (1 : A) := by
    conv_lhs => rw [← e.symm_apply_apply y]
    rw [equivFinsuppOfBasisLeft_symm_apply, hℓ, Finsupp.sum, Finsupp.sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have hℓ0 : ℓ ≠ 0 := by
    intro h
    have : e y = 0 := by rw [hyℓ, h, TensorProduct.zero_tmul, map_zero]
    have h1 := hy1
    rw [this, Finsupp.zero_apply] at h1
    exact zero_ne_one h1
  rw [← TwoSidedIdeal.one_mem_iff]
  have : ℓ⁻¹ ⊗ₜ[K] (1 : A) * y = 1 := by
    rw [hyℓ, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hℓ0, one_mul,
      Algebra.TensorProduct.one_def]
  exact this ▸ I.mul_mem_left _ _ hyI

end BaseChangeSimple

/-! ## Step 3, first half: automorphisms of matrix algebras (Skolem–Noether) -/

section SkolemNoether

open Matrix

variable {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation `X ↦ P X P⁻¹` by an invertible matrix `P`, as an `F`-algebra automorphism of
`M_n(F)`. -/
noncomputable def matrixConj (n : Type*) [Fintype n] [DecidableEq n] (F : Type*) [Field F] :
    GL n F →* (Matrix n n F ≃ₐ[F] Matrix n n F) :=
  (MulSemiringAction.toAlgAut (ConjAct (GL n F)) F (Matrix n n F)).comp
    ConjAct.toConjAct.toMonoidHom

theorem matrixConj_apply (P : GL n F) (X : Matrix n n F) :
    matrixConj n F P X = (P : Matrix n n F) * X * ((P⁻¹ : GL n F) : Matrix n n F) :=
  rfl

/-- Matrix units stay matrix units under an algebra automorphism:
`φ(E_ij) φ(E_kl) = δ_jk φ(E_il)`. -/
theorem algEquiv_single_mul_single (φ : Matrix n n F ≃ₐ[F] Matrix n n F) (i j k l : n) :
    φ (single i j 1) * φ (single k l 1) = if j = k then φ (single i l 1) else 0 := by
  rw [← map_mul]
  split_ifs with h
  · rw [h, single_mul_single_same, one_mul]
  · rw [single_mul_single_of_ne _ _ _ _ h, map_zero]

/-- **Skolem–Noether for `M_n(F)`** ([Voi21, Main Theorem 7.7.1 and Example 7.7.5]): every
`F`-algebra automorphism of `M_n(F)` (`n` nonempty) is conjugation by an invertible matrix.

Elementary proof with matrix units `E_ij`: fix `i₀` and an entry `(a, b)` with
`φ(E_{i₀i₀})_{ab} ≠ 0`. Then `A = ∑ᵢ φ(E_{ii₀}) E_{bi}` satisfies `φ(E_kl) A = A E_kl` for all
`k, l`, hence `φ(X) A = A X` for all `X`, and `B = φ(E_{i₀i₀})_{ab}⁻¹ ∑ⱼ E_{ja} φ(E_{i₀j})`
satisfies `B A = 1`. -/
theorem exists_matrixConj_eq [Nonempty n] (φ : Matrix n n F ≃ₐ[F] Matrix n n F) :
    ∃ P : GL n F, matrixConj n F P = φ := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  set p := φ (single i₀ i₀ 1) with hp
  obtain ⟨a, b, hab⟩ : ∃ a b, p a b ≠ 0 := by
    by_contra h
    have hp0 : p = 0 := Matrix.ext fun a b => not_not.1 fun hne => h ⟨a, b, hne⟩
    have h1 : single i₀ i₀ (1 : F) = 0 := φ.injective (by rw [← hp, hp0, map_zero])
    have h2 := congrFun (congrFun h1 i₀) i₀
    rw [single_apply_same, Matrix.zero_apply] at h2
    exact one_ne_zero h2
  set A : Matrix n n F := ∑ i, φ (single i i₀ 1) * single b i 1 with hA
  set B : Matrix n n F := (p a b)⁻¹ • ∑ j, single j a 1 * φ (single i₀ j 1) with hB
  have hBA : B * A = 1 := by
    have hterm : ∀ j i, single j a (1 : F) * φ (single i₀ j 1) *
        (φ (single i i₀ 1) * single b i 1) = if j = i then single j j (p a b) else 0 := by
      intro j i
      rw [mul_assoc, ← mul_assoc (φ _), algEquiv_single_mul_single]
      split_ifs with h
      · subst h
        rw [← mul_assoc, single_mul_mul_single, one_mul, mul_one]
      · rw [zero_mul, mul_zero]
    rw [hB, hA, smul_mul_assoc, Finset.sum_mul_sum]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.smul_sum,
      smul_single, smul_eq_mul, inv_mul_cancel₀ hab, sum_single_one]
  have hunit : ∀ k l, φ (single k l 1) * A = A * single k l 1 := by
    intro k l
    have h1 : ∀ i, φ (single k l 1) * (φ (single i i₀ 1) * single b i 1) =
        if l = i then φ (single k i₀ 1) * single b l 1 else 0 := by
      intro i
      rw [← mul_assoc, algEquiv_single_mul_single]
      split_ifs with h
      · rw [h]
      · rw [zero_mul]
    have h2 : ∀ i, φ (single i i₀ 1) * single b i 1 * single k l (1 : F) =
        if i = k then φ (single k i₀ 1) * single b l 1 else 0 := by
      intro i
      rw [mul_assoc]
      split_ifs with h
      · rw [h, single_mul_single_same, one_mul]
      · rw [single_mul_single_of_ne _ _ _ _ h, mul_zero]
    rw [hA, Finset.mul_sum, Finset.sum_mul]
    simp only [h1, h2, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcomm : ∀ X, φ X * A = A * X := by
    intro X
    refine Matrix.induction_on' X (by rw [map_zero, zero_mul, mul_zero])
      (fun p q hp hq => ?_) (fun i j x => ?_)
    · rw [map_add, add_mul, mul_add, hp, hq]
    · have hx : single i j x = x • single i j (1 : F) := by
        rw [smul_single, smul_eq_mul, mul_one]
      rw [hx, map_smul, smul_mul_assoc, hunit, mul_smul_comm]
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  refine ⟨⟨A, B, hAB, hBA⟩, AlgEquiv.ext fun X => ?_⟩
  rw [matrixConj_apply, Units.inv_mk, Units.val_mk, Units.val_mk, ← hcomm, mul_assoc, hAB, mul_one]

/-- Conjugation by a scalar matrix is trivial. -/
theorem matrixConj_scalar (u : Fˣ) : matrixConj n F (GeneralLinearGroup.scalar n u) = 1 := by
  refine AlgEquiv.ext fun X => ?_
  have h : ((GeneralLinearGroup.scalar n u : GL n F) : Matrix n n F) * X =
      X * (GeneralLinearGroup.scalar n u : GL n F) := by
    rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_comm _ (fun _ => Commute.all _ _)]
  rw [matrixConj_apply, AlgEquiv.one_apply, h, mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, mul_one]

/-- **The kernel of conjugation** ([Voi21, Corollary 7.7.4 and Example 7.7.5]): conjugation by
`P` is trivial if and only if `P` is a scalar matrix. With `exists_matrixConj_eq`, this gives
`Aut(M_n(F)) ≃ GL_n(F)/F^× = PGL_n(F)`. -/
theorem mem_ker_matrixConj_iff {P : GL n F} :
    P ∈ (matrixConj n F).ker ↔ ∃ c : F, (P : Matrix n n F) = Matrix.scalar n c := by
  refine ⟨fun hP => ?_, fun ⟨c, hc⟩ => ?_⟩
  · have hcomm : ∀ X, (P : Matrix n n F) * X = X * P := by
      intro X
      have h := congrArg (fun φ => φ X) (MonoidHom.mem_ker.1 hP)
      simp only [matrixConj_apply, AlgEquiv.one_apply] at h
      calc (P : Matrix n n F) * X
          = (P : Matrix n n F) * X * ((P⁻¹ : GL n F) : Matrix n n F) * P := by
            rw [mul_assoc _ ((P⁻¹ : GL n F) : Matrix n n F), ← Units.val_mul, inv_mul_cancel,
              Units.val_one, mul_one]
        _ = X * P := by rw [h]
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := (P : Matrix n n F))
      fun i j _ => (hcomm _).symm
    exact ⟨c, hc.symm⟩
  · refine MonoidHom.mem_ker.2 (AlgEquiv.ext fun X => ?_)
    have h : (P : Matrix n n F) * X = X * P := by
      rw [hc, Matrix.scalar_comm _ (fun _ => Commute.all _ _)]
    rw [matrixConj_apply, AlgEquiv.one_apply, h, mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]

end SkolemNoether

/-! ## Steps 4 and 5 for `M_r(ℂ)`: the lift to `SL_r(ℂ)` and Jordan's theorem -/

section Lift

open Matrix

variable {r : ℕ}

/-- The inverse image in `SL_r(ℂ)` of a group `I` of `ℂ`-algebra automorphisms of `M_r(ℂ)`: the
invertible matrices of determinant `1` whose conjugation lies in `I`. -/
noncomputable def slPreimage
    (I : Subgroup (Matrix (Fin r) (Fin r) ℂ ≃ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)) :
    Subgroup (GL (Fin r) ℂ) :=
  GeneralLinearGroup.det.ker ⊓ I.comap (matrixConj (Fin r) ℂ)

/-- Conjugation maps `slPreimage I` to `I`. -/
noncomputable def slPreimageToAut
    (I : Subgroup (Matrix (Fin r) (Fin r) ℂ ≃ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)) :
    slPreimage I →* I :=
  ((matrixConj (Fin r) ℂ).comp (slPreimage I).subtype).codRestrict I fun P => P.2.2

/-- Every automorphism in `I` is conjugation by a matrix of determinant `1`: by Skolem–Noether it
is conjugation by some `P`, and `c P` with `c^r = det(P)⁻¹` has determinant `1` (`ℂ` is
algebraically closed). -/
theorem slPreimageToAut_surjective (hr : 0 < r)
    (I : Subgroup (Matrix (Fin r) (Fin r) ℂ ≃ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)) :
    Function.Surjective (slPreimageToAut I) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rintro ⟨φ, hφ⟩
  obtain ⟨P, rfl⟩ := exists_matrixConj_eq φ
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((GeneralLinearGroup.det P)⁻¹ : ℂˣ).val hr
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hr.ne'] at hc
    exact (Units.ne_zero _) hc.symm
  let Q : GL (Fin r) ℂ := GeneralLinearGroup.scalar (Fin r) (Units.mk0 c hc0) * P
  have hQconj : matrixConj (Fin r) ℂ Q = matrixConj (Fin r) ℂ P := by
    rw [map_mul, matrixConj_scalar, one_mul]
  have hQdet : GeneralLinearGroup.det Q = 1 := by
    rw [map_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin]
    ext
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, hc, ← Units.val_mul,
      inv_mul_cancel]
  exact ⟨⟨Q, hQdet, show matrixConj (Fin r) ℂ Q ∈ I from hQconj ▸ hφ⟩, Subtype.ext hQconj⟩

/-- An element of the kernel of `slPreimageToAut I` is a scalar matrix `c · 1` with `c^r = 1`. -/
theorem exists_scalar_of_mem_ker_slPreimageToAut
    {I : Subgroup (Matrix (Fin r) (Fin r) ℂ ≃ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)}
    {Q : slPreimage I} (hQ : Q ∈ (slPreimageToAut I).ker) :
    ∃ c : ℂ, c ^ r = 1 ∧
      ((Q : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = Matrix.scalar (Fin r) c := by
  obtain ⟨c, hc⟩ := mem_ker_matrixConj_iff.1
    (MonoidHom.mem_ker.2 (congrArg Subtype.val (MonoidHom.mem_ker.1 hQ)))
  refine ⟨c, ?_, hc⟩
  have h := congrArg Units.val (show GeneralLinearGroup.det (Q : GL (Fin r) ℂ) = 1 from Q.2.1)
  rw [GeneralLinearGroup.val_det_apply, hc, Matrix.scalar_apply, Matrix.det_diagonal,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Units.val_one] at h
  exact h

/-- **The kernel of the lift has order `r`** (the paper: "The inverse image of `I` in `SL_r(ℂ)`
is finite with kernel of order `r`"): it consists of the scalar matrices `ζ · 1` with `ζ^r = 1`,
in bijection with the `r`-th roots of unity in `ℂ`. -/
theorem card_ker_slPreimageToAut (hr : 0 < r)
    (I : Subgroup (Matrix (Fin r) (Fin r) ℂ ≃ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)) :
    Nat.card (slPreimageToAut I).ker = r := by
  have : NeZero r := ⟨hr.ne'⟩
  let i₀ : Fin r := ⟨0, hr⟩
  let f : rootsOfUnity r ℂ → (slPreimageToAut I).ker := fun ζ =>
    ⟨⟨GeneralLinearGroup.scalar (Fin r) (ζ : ℂˣ),
        show GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin r) (ζ : ℂˣ)) = 1 by
          rw [GeneralLinearGroup.det_scalar, Fintype.card_fin]
          exact (mem_rootsOfUnity r _).1 ζ.2,
        show matrixConj (Fin r) ℂ (GeneralLinearGroup.scalar (Fin r) (ζ : ℂˣ)) ∈ I by
          rw [matrixConj_scalar]
          exact I.one_mem⟩,
      MonoidHom.mem_ker.2 (Subtype.ext (matrixConj_scalar _))⟩
  have hf : Function.Bijective f := by
    refine ⟨fun ζ₁ ζ₂ h => ?_, fun Q => ?_⟩
    · have h1 := congrArg (fun Q : (slPreimageToAut I).ker =>
        (((Q : slPreimage I) : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) i₀ i₀) h
      simp only [f, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
        at h1
      exact Subtype.ext (Units.ext h1)
    · obtain ⟨c, hc1, hcQ⟩ := exists_scalar_of_mem_ker_slPreimageToAut Q.2
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_pow hr.ne'] at hc1
        exact zero_ne_one hc1
      refine ⟨⟨Units.mk0 c hc0, (mem_rootsOfUnity r _).2 (Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_mk0, hc1, Units.val_one]))⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      apply Units.ext
      rw [hcQ]
      rfl
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (Complex.card_rootsOfUnity r)

/-- `|slPreimage I| = r |I|`. -/
theorem card_slPreimage (hr : 0 < r)
    (I : Subgroup (Matrix (Fin r) (Fin r) ℂ ≃ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)) :
    Nat.card (slPreimage I) = r * Nat.card I := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (slPreimageToAut I).ker,
    card_ker_slPreimageToAut hr,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
      (slPreimageToAut_surjective hr I)).toEquiv, mul_comm]

/-- The inverse image in `SL_r(ℂ)` of a finite group of automorphisms of `M_r(ℂ)` is finite. -/
theorem finite_slPreimage (hr : 0 < r)
    (I : Subgroup (Matrix (Fin r) (Fin r) ℂ ≃ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)) [Finite I] :
    Finite (slPreimage I) := by
  have : Finite (slPreimageToAut I).ker :=
    Nat.finite_of_card_ne_zero (by rw [card_ker_slPreimageToAut hr]; exact hr.ne')
  have : Finite (slPreimage I ⧸ (slPreimageToAut I).ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective _
      (slPreimageToAut_surjective hr I)).symm.toEquiv
  exact Finite.of_subgroup_quotient (slPreimageToAut I).ker

/-- **Jordan's theorem for automorphism groups of `M_r(ℂ)`, for a given constant** `C` of the
uniform form of Jordan's theorem (`collins_uniform`): every finite group of `ℂ`-algebra
automorphisms of `M_r(ℂ)` (`r ≥ 1`) has an abelian normal subgroup of index at most `(2r)^{Cr}`,
the image of an abelian normal subgroup of the finite lift `slPreimage I ≤ GL_r(ℂ)`. -/
theorem hasAbelianNormalOfIndexLE_matrixAut_of {C : ℕ}
    (hC : ∀ n : ℕ, ∀ G : Subgroup (GL (Fin n) ℂ), Finite G →
      HasAbelianNormalOfIndexLE G ((2 * n) ^ (C * n))) {r : ℕ} (hr : 0 < r)
    (I : Subgroup (Matrix (Fin r) (Fin r) ℂ ≃ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)) (_ : Finite I) :
    HasAbelianNormalOfIndexLE I ((2 * r) ^ (C * r)) := by
  have := finite_slPreimage hr I
  exact (hC r (slPreimage I) this).map (slPreimageToAut I) (slPreimageToAut_surjective hr I)

/-- **Jordan's theorem for automorphism groups of `M_r(ℂ)`.** Given [Col07], there is `C` such
that every finite group of `ℂ`-algebra automorphisms of `M_r(ℂ)` (`r ≥ 1`) has an abelian normal
subgroup of index at most `(2r)^{Cr}`: the image of an abelian normal subgroup of the finite lift
`slPreimage I ≤ GL_r(ℂ)`. -/
theorem hasAbelianNormalOfIndexLE_matrixAut (hA : CollinsTheoremA) (h3 : CollinsCorollary3) :
    ∃ C : ℕ, ∀ {r : ℕ}, 0 < r →
      ∀ I : Subgroup (Matrix (Fin r) (Fin r) ℂ ≃ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ), Finite I →
        HasAbelianNormalOfIndexLE I ((2 * r) ^ (C * r)) := by
  obtain ⟨C, hC⟩ := collins_uniform hA h3
  exact ⟨C, fun {_} hr I hI => hasAbelianNormalOfIndexLE_matrixAut_of hC hr I hI⟩

end Lift

/-! ## Step 2 and step 3, second half: `Aut_K(J)` embeds in `Aut_L(M_r(L))` -/

section Transfer

variable (K L J : Type*) [Field K] [Field L] [Algebra K L] [Ring J] [Algebra K J]

/-- Base change `f ↦ id_L ⊗ f` of `K`-algebra automorphisms of `J` to `L`-algebra automorphisms
of `L ⊗_K J`. -/
noncomputable def baseChangeAut : (J ≃ₐ[K] J) →* ((L ⊗[K] J) ≃ₐ[L] (L ⊗[K] J)) where
  toFun f := Algebra.TensorProduct.congr AlgEquiv.refl f
  map_one' := Algebra.TensorProduct.congr_refl
  map_mul' f g := by
    refine AlgEquiv.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [AlgEquiv.mul_apply, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Base change of automorphisms is injective, since `J → L ⊗_K J`, `x ↦ 1 ⊗ x`, is. -/
theorem baseChangeAut_injective : Function.Injective (baseChangeAut K L J) := by
  rw [injective_iff_map_eq_one]
  intro f hf
  refine AlgEquiv.ext fun x => ?_
  have h := congrArg (fun g => g ((1 : L) ⊗ₜ[K] x)) hf
  simp only [baseChangeAut, MonoidHom.coe_mk, OneHom.coe_mk, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.one_apply] at h
  exact Algebra.TensorProduct.includeRight_injective (A := L)
    (FaithfulSMul.algebraMap_injective K L) h

variable {K L J}

/-- **Splitting over an algebraically closed field.** If `J` is a central simple `K`-algebra of
degree `r` and `L ⊇ K` is algebraically closed, then `L ⊗_K J ≃ M_r(L)`: `L ⊗_K J` is simple
(`isSimpleRing_tensorProduct_of_isCentral`), hence a matrix algebra over `L` by Wedderburn–Artin,
of size `r` because `dim_L (L ⊗_K J) = dim_K J = r²`. -/
theorem nonempty_algEquiv_matrix_of_isCentral [IsAlgClosed L] [Algebra.IsCentral K J]
    [IsSimpleRing J] [FiniteDimensional K J] {r : ℕ} (hr : Module.finrank K J = r ^ 2) :
    Nonempty ((L ⊗[K] J) ≃ₐ[L] Matrix (Fin r) (Fin r) L) := by
  have : IsSimpleRing (L ⊗[K] J) := isSimpleRing_tensorProduct_of_isCentral K L J
  obtain ⟨n, _, ⟨ψ⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed L (L ⊗[K] J)
  have hnr : n = r := by
    have h1 := ψ.toLinearEquiv.finrank_eq
    rw [Module.finrank_baseChange, hr, Module.finrank_matrix, Module.finrank_self,
      Fintype.card_fin, mul_one, sq] at h1
    exact (Nat.mul_self_inj.1 h1).symm
  subst hnr
  exact ⟨ψ⟩

/-- **`Aut_K(J)` embeds in `Aut_L(M_r(L)) ≃ PGL_r(L)`** (the paper: "the conjugation image `I` on
`J` embeds in `PGL_r(ℂ)`"): compose base change with the isomorphism `L ⊗_K J ≃ M_r(L)`. -/
theorem exists_injective_algEquiv_matrix [IsAlgClosed L] [Algebra.IsCentral K J]
    [IsSimpleRing J] [FiniteDimensional K J] {r : ℕ} (hr : Module.finrank K J = r ^ 2) :
    ∃ Φ : (J ≃ₐ[K] J) →* (Matrix (Fin r) (Fin r) L ≃ₐ[L] Matrix (Fin r) (Fin r) L),
      Function.Injective Φ := by
  obtain ⟨ψ⟩ := nonempty_algEquiv_matrix_of_isCentral (L := L) hr
  exact ⟨(AlgEquiv.autCongr ψ).toMonoidHom.comp (baseChangeAut K L J),
    (AlgEquiv.autCongr ψ).injective.comp (baseChangeAut_injective K L J)⟩

end Transfer

/-! ## Step 5 for `J`: Jordan's theorem for automorphisms of a central simple algebra -/

/-- A central simple algebra of degree `r` has `r ≥ 1`. -/
theorem pos_of_finrank_eq_sq {K : Type*} [Field K] {J : Type*} [Ring J] [Algebra K J]
    [IsSimpleRing J] [FiniteDimensional K J] {r : ℕ} (hr : Module.finrank K J = r ^ 2) :
    0 < r := by
  have h := Module.finrank_pos (R := K) (M := J)
  rw [hr] at h
  exact Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_pow two_ne_zero] at h
    exact lt_irrefl 0 h

/-- **Jordan's theorem for automorphism groups of central simple algebras, for a given
constant** `C` of the uniform form of Jordan's theorem (`collins_uniform`): for a field `K` with an
embedding `K ↪ ℂ` and a central simple `K`-algebra `J` of degree `r`, every finite group of
`K`-algebra automorphisms of `J` has an abelian normal subgroup of index at most `(2r)^{Cr}`. -/
theorem hasAbelianNormalOfIndexLE_algEquiv_of {C : ℕ}
    (hC : ∀ n : ℕ, ∀ G : Subgroup (GL (Fin n) ℂ), Finite G →
      HasAbelianNormalOfIndexLE G ((2 * n) ^ (C * n)))
    {K : Type u} [Field K] (ι : K →+* ℂ) {J : Type v} [Ring J] [Algebra K J]
    [Algebra.IsCentral K J] [IsSimpleRing J] [FiniteDimensional K J] {r : ℕ}
    (hr : Module.finrank K J = r ^ 2) (I : Subgroup (J ≃ₐ[K] J)) (_ : Finite I) :
    HasAbelianNormalOfIndexLE I ((2 * r) ^ (C * r)) := by
  let : Algebra K ℂ := ι.toAlgebra
  obtain ⟨Φ, hΦ⟩ := exists_injective_algEquiv_matrix (L := ℂ) hr
  have : Finite (I.map Φ) := Finite.of_equiv _ (I.equivMapOfInjective Φ hΦ).toEquiv
  exact (hasAbelianNormalOfIndexLE_matrixAut_of hC (pos_of_finrank_eq_sq hr) (I.map Φ)
    this).of_mulEquiv (I.equivMapOfInjective Φ hΦ)

/-- **Jordan's theorem for automorphism groups of central simple algebras.** Given [Col07], there
is `C` such that, for a field `K` with an embedding `K ↪ ℂ` and a central simple `K`-algebra `J`
of degree `r`, every finite group of `K`-algebra automorphisms of `J` has an abelian normal
subgroup of index at most `(2r)^{Cr} = 2^{C r log₂(2r)}`. -/
theorem hasAbelianNormalOfIndexLE_algEquiv (hA : CollinsTheoremA) (h3 : CollinsCorollary3) :
    ∃ C : ℕ, ∀ {K : Type u} [Field K] (_ : K →+* ℂ) {J : Type v} [Ring J] [Algebra K J]
      [Algebra.IsCentral K J] [IsSimpleRing J] [FiniteDimensional K J] {r : ℕ},
      Module.finrank K J = r ^ 2 → ∀ I : Subgroup (J ≃ₐ[K] J), Finite I →
        HasAbelianNormalOfIndexLE I ((2 * r) ^ (C * r)) := by
  obtain ⟨C, hC⟩ := collins_uniform hA h3
  exact ⟨C, fun {_} _ ι {_} _ _ _ _ _ _ hr I hI =>
    hasAbelianNormalOfIndexLE_algEquiv_of hC ι hr I hI⟩

/-! ## Step 6: the abelian section and the index -/

/-- The subgroup of `G` fixing `J` pointwise is the kernel of the action `α`. -/
theorem mem_ker_algEquiv_iff {K : Type*} [CommSemiring K] {J : Type*} [Semiring J] [Algebra K J]
    {G : Type*} [Group G] (α : G →* (J ≃ₐ[K] J)) (g : G) : g ∈ α.ker ↔ ∀ x : J, α g x = x :=
  ⟨fun hg x => by rw [MonoidHom.mem_ker.1 hg, AlgEquiv.one_apply],
    fun hg => MonoidHom.mem_ker.2 (AlgEquiv.ext hg)⟩

/-- **Lemma 12, second part: the abelian section, for a given constant** `C` of the uniform form
of Jordan's theorem (`collins_uniform`). Let `K` be a field with an embedding `K ↪ ℂ`, `J` a
central simple `K`-algebra of degree `r`, and `α : G →* Aut_K(J)` an action of a finite group `G`.
Then there are `U ≤ G` and `V ⊴ U` with `U/V` abelian, `[G : U] ≤ (2r)^{Cr}` and
`[G : ker α] = [G : U] |U/V|` (see `exists_abelianSection_index_ker_eq`). -/
theorem exists_abelianSection_index_ker_eq_of {C : ℕ}
    (hC : ∀ n : ℕ, ∀ G : Subgroup (GL (Fin n) ℂ), Finite G →
      HasAbelianNormalOfIndexLE G ((2 * n) ^ (C * n)))
    {K : Type u} [Field K] (ι : K →+* ℂ) {J : Type v} [Ring J] [Algebra K J]
    [Algebra.IsCentral K J] [IsSimpleRing J] [FiniteDimensional K J] {r : ℕ}
    (hr : Module.finrank K J = r ^ 2) {G : Type w} [Group G] [Finite G] (α : G →* (J ≃ₐ[K] J)) :
    ∃ (U : Subgroup G) (V : Subgroup U) (_ : V.Normal), (∀ a b : U ⧸ V, a * b = b * a) ∧
      U.index ≤ (2 * r) ^ (C * r) ∧ α.ker.index = U.index * Nat.card (U ⧸ V) := by
  have : Finite α.range := Finite.of_surjective _ α.rangeRestrict_surjective
  obtain ⟨I₀, _, hI₀c, hI₀k⟩ := hasAbelianNormalOfIndexLE_algEquiv_of hC ι hr α.range inferInstance
  let U : Subgroup G := I₀.comap α.rangeRestrict
  have hkerU : α.ker ≤ U := fun g hg => by
    have : α.rangeRestrict g = 1 := Subtype.ext (MonoidHom.mem_ker.1 hg)
    show α.rangeRestrict g ∈ I₀
    rw [this]
    exact I₀.one_mem
  have hUindex : U.index = I₀.index := I₀.index_comap_of_surjective α.rangeRestrict_surjective
  refine ⟨U, α.ker.subgroupOf U, Subgroup.normal_subgroupOf, fun a b => ?_, hUindex ▸ hI₀k, ?_⟩
  · induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf,
      MonoidHom.mem_ker]
    have hab := congrArg Subtype.val
      ((isMulCommutative_iff.1 hI₀c) ⟨α.rangeRestrict a, a.2⟩ ⟨α.rangeRestrict b, b.2⟩)
    have hab' : α a * α b = α b * α a := congrArg Subtype.val hab
    simp only [Subgroup.coe_inv, Subgroup.coe_mul, map_mul, map_inv, hab', inv_mul_cancel]
  · rw [← Subgroup.relIndex_mul_index hkerU, mul_comm]
    rfl

/-- **Lemma 12, second part: the abelian section.** Given [Col07], there is `C` such that the
following holds. Let `K` be a field with an embedding `K ↪ ℂ`, `J` a central simple `K`-algebra
of degree `r`, and `α : G →* Aut_K(J)` an action of a finite group `G`. Then there are `U ≤ G`
and `V ⊴ U` with `U/V` abelian, `[G : U] ≤ (2r)^{Cr}` and `[G : ker α] = [G : U] |U/V|`.

Here `I₀` is an abelian normal subgroup of `I = α(G)` of index at most `(2r)^{Cr}`
(`hasAbelianNormalOfIndexLE_algEquiv`), `U = α⁻¹(I₀)` and `V = ker α`, so `U/V ≃ I₀` and
`[G : U] = [I : I₀]`. -/
theorem exists_abelianSection_index_ker_eq (hA : CollinsTheoremA) (h3 : CollinsCorollary3) :
    ∃ C : ℕ, ∀ {K : Type u} [Field K] (_ : K →+* ℂ) {J : Type v} [Ring J] [Algebra K J]
      [Algebra.IsCentral K J] [IsSimpleRing J] [FiniteDimensional K J] {r : ℕ},
      Module.finrank K J = r ^ 2 → ∀ {G : Type w} [Group G] [Finite G] (α : G →* (J ≃ₐ[K] J)),
        ∃ (U : Subgroup G) (V : Subgroup U) (_ : V.Normal), (∀ a b : U ⧸ V, a * b = b * a) ∧
          U.index ≤ (2 * r) ^ (C * r) ∧ α.ker.index = U.index * Nat.card (U ⧸ V) := by
  obtain ⟨C, hC⟩ := collins_uniform hA h3
  exact ⟨C, fun {_} _ ι {_} _ _ _ _ _ _ hr {_} _ _ α =>
    exists_abelianSection_index_ker_eq_of hC ι hr α⟩

/-- **Lemma 12, second part, with a parameter for (22).** Given [Col07], there is `C` such that
the following holds. Let `K` be a field with an embedding `K ↪ ℂ`, `J` a central simple
`K`-algebra of degree `r`, `G` a finite group acting on `J` by `K`-algebra automorphisms through
`α`, and `A` a bound for the orders of the abelian sections `U/V` of `G` (`U ≤ G`, `V ⊴ U`,
`U/V` abelian). Then the subgroup of `G` fixing `J` pointwise has index
`[G : ker α] ≤ (2r)^{Cr} A = 2^{C r log₂(2r)} A`. -/
theorem index_ker_le_of_abelianSections (hA : CollinsTheoremA) (h3 : CollinsCorollary3) :
    ∃ C : ℕ, ∀ {K : Type u} [Field K] (_ : K →+* ℂ) {J : Type v} [Ring J] [Algebra K J]
      [Algebra.IsCentral K J] [IsSimpleRing J] [FiniteDimensional K J] {r : ℕ},
      Module.finrank K J = r ^ 2 → ∀ {G : Type w} [Group G] [Finite G] (α : G →* (J ≃ₐ[K] J))
      (A : ℕ), (∀ (U : Subgroup G) (V : Subgroup U) [V.Normal],
        (∀ a b : U ⧸ V, a * b = b * a) → Nat.card (U ⧸ V) ≤ A) →
        α.ker.index ≤ (2 * r) ^ (C * r) * A := by
  obtain ⟨C, hC⟩ := exists_abelianSection_index_ker_eq.{u, v, w} hA h3
  refine ⟨C, fun {K} _ ι {J} _ _ _ _ _ r hr {G} _ _ α A hAb => ?_⟩
  obtain ⟨U, V, _, hV, hU, hidx⟩ := hC ι hr α
  rw [hidx]
  exact Nat.mul_le_mul hU (hAb U V hV)

/-- The bound (22) for every abelian section of `G`, in cubed form: if `σ : G →* Sym(m)` has a
kernel embedding into the units of a field `F` of characteristic zero with `[F : ℚ] ≤ w`, then
`|U/V|³ ≤ (2w²)³ 3^m` for `U ≤ G`, `V ⊴ U`, `U/V` abelian (from
`card_quotient_cube_le_of_field`, applied to the restriction of `σ` to `U`), by [KP89]. Not
used by Theorem 1. -/
theorem card_quotient_cube_le_of_subgroup {G : Type*} [Group G] [Finite G]
    {m w : ℕ} (σ : G →* Equiv.Perm (Fin m)) {F : Type*} [Field F] [CharZero F]
    [FiniteDimensional ℚ F] (hF : Module.finrank ℚ F ≤ w) (ρ : σ.ker →* Fˣ)
    (hρ : Function.Injective ρ) (U : Subgroup G) (V : Subgroup U) [V.Normal]
    (hV : ∀ a b : U ⧸ V, a * b = b * a) : Nat.card (U ⧸ V) ^ 3 ≤ (2 * w ^ 2) ^ 3 * 3 ^ m := by
  let σU : U →* Equiv.Perm (Fin m) := σ.comp U.subtype
  let ιU : σU.ker →* σ.ker :=
    (U.subtype.comp σU.ker.subtype).codRestrict σ.ker fun x => MonoidHom.mem_ker.2
      (MonoidHom.mem_ker.1 x.2)
  have hιU : Function.Injective ιU := fun x y hxy => by
    have h := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext h)
  exact card_quotient_cube_le_of_field σU V hV hF (ρ.comp ιU) (hρ.comp hιU)

/-- **Lemma 12, second part** (cubed form, as in `card_quotient_cube_le_of_field`). Given [Col07]
(and by [KP89], which is proved), there is `C` such that the following holds. Let `K` be a field
with an embedding `K ↪ ℂ`, `J` a central simple `K`-algebra of degree `r`, and `G` a finite group
acting on `J` by `K`-algebra automorphisms through `α`. Suppose `σ : G →* Sym(m)` is a permutation
action whose kernel embeds into the units of a field `F` of characteristic zero with
`[F : ℚ] ≤ w` (for the paper's `P' ≤ P`: `σ` is the permutation projection restricted to `P'`,
and `ρ` the matrix projection on `ker σ`, with image in `C ≤ F^×`, as in (21)). Then the subgroup
of `G` fixing `J` pointwise satisfies `[G : ker α]³ ≤ ((2r)^{Cr})³ (2w²)³ 3^m`, i.e.
`[G : ker α] ≤ (2r)^{Cr} · 2w² · 3^{m/3}`. Not used by Theorem 1, whose Lemma 14 uses the weak
form `Halving.lemma12_index_le` (with `2^m` in place of `3^{m/3}`). -/
theorem index_ker_cube_le_of_field (hA : CollinsTheoremA) (h3 : CollinsCorollary3) :
    ∃ C : ℕ, ∀ {K : Type u} [Field K] (_ : K →+* ℂ) {J : Type v} [Ring J] [Algebra K J]
      [Algebra.IsCentral K J] [IsSimpleRing J] [FiniteDimensional K J] {r : ℕ},
      Module.finrank K J = r ^ 2 → ∀ {G : Type w} [Group G] [Finite G] (α : G →* (J ≃ₐ[K] J))
      {m w : ℕ} (σ : G →* Equiv.Perm (Fin m)) {F : Type x} [Field F] [CharZero F]
      [FiniteDimensional ℚ F], Module.finrank ℚ F ≤ w → ∀ ρ : σ.ker →* Fˣ,
        Function.Injective ρ →
          α.ker.index ^ 3 ≤ ((2 * r) ^ (C * r)) ^ 3 * ((2 * w ^ 2) ^ 3 * 3 ^ m) := by
  obtain ⟨C, hC⟩ := exists_abelianSection_index_ker_eq.{u, v, w} hA h3
  refine ⟨C, fun {K} _ ι {J} _ _ _ _ _ r hr {G} _ _ α m w σ F _ _ _ hF ρ hρ => ?_⟩
  obtain ⟨U, V, _, hV, hU, hidx⟩ := hC ι hr α
  rw [hidx, mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hU 3)
    (card_quotient_cube_le_of_subgroup σ hF ρ hρ U V hV)

/-- Cube roots: `x³ ≤ y³ 3^m` implies `x ≤ y · 3^{m/3}` in `ℝ`. -/
theorem le_mul_rpow_of_pow_three_le {x y m : ℕ} (h : x ^ 3 ≤ y ^ 3 * 3 ^ m) :
    (x : ℝ) ≤ y * (3 : ℝ) ^ ((m : ℝ) / 3) := by
  have hz : (0 : ℝ) ≤ y * (3 : ℝ) ^ ((m : ℝ) / 3) := by positivity
  have hcube : ((y : ℝ) * (3 : ℝ) ^ ((m : ℝ) / 3)) ^ 3 = (y : ℝ) ^ 3 * 3 ^ m := by
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3), Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), Real.rpow_natCast]
  refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg x) hz (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
  rw [hcube]
  exact_mod_cast h

/-- **Lemma 12, second part.** Given [Col07] (and by [KP89], which is proved), there is `C` such
that, in the setting of `index_ker_cube_le_of_field`, the subgroup of `G` fixing `J` pointwise has
index `[G : ker α] ≤ (2r)^{Cr} · 2w² · 3^{m/3} = 2^{C r log₂(2r)} 2w² 3^{m/3}`. Not used by
Theorem 1. -/
theorem index_ker_le_of_field (hA : CollinsTheoremA) (h3 : CollinsCorollary3) :
    ∃ C : ℕ, ∀ {K : Type u} [Field K] (_ : K →+* ℂ) {J : Type v} [Ring J] [Algebra K J]
      [Algebra.IsCentral K J] [IsSimpleRing J] [FiniteDimensional K J] {r : ℕ},
      Module.finrank K J = r ^ 2 → ∀ {G : Type w} [Group G] [Finite G] (α : G →* (J ≃ₐ[K] J))
      {m w : ℕ} (σ : G →* Equiv.Perm (Fin m)) {F : Type x} [Field F] [CharZero F]
      [FiniteDimensional ℚ F], Module.finrank ℚ F ≤ w → ∀ ρ : σ.ker →* Fˣ,
        Function.Injective ρ →
          (α.ker.index : ℝ) ≤ ((2 * r) ^ (C * r) * (2 * w ^ 2) : ℕ) * (3 : ℝ) ^ ((m : ℝ) / 3) := by
  obtain ⟨C, hC⟩ := index_ker_cube_le_of_field.{u, v, w, x} hA h3
  refine ⟨C, fun {K} _ ι {J} _ _ _ _ _ r hr {G} _ _ α m w σ F _ _ _ hF ρ hρ => ?_⟩
  refine le_mul_rpow_of_pow_three_le ?_
  rw [mul_pow, mul_assoc]
  exact hC ι hr α σ hF ρ hρ

/-- **Lemma 12, second part, for a number field `K`** (the paper's statement): the embedding
`K ↪ ℂ` exists. Given [Col07] ([KP89] is proved); not used by Theorem 1. -/
theorem index_ker_le_of_numberField (hA : CollinsTheoremA) (h3 : CollinsCorollary3) :
    ∃ C : ℕ, ∀ {K : Type u} [Field K] [NumberField K] {J : Type v} [Ring J] [Algebra K J]
      [Algebra.IsCentral K J] [IsSimpleRing J] [FiniteDimensional K J] {r : ℕ},
      Module.finrank K J = r ^ 2 → ∀ {G : Type w} [Group G] [Finite G] (α : G →* (J ≃ₐ[K] J))
      {m w : ℕ} (σ : G →* Equiv.Perm (Fin m)) {F : Type x} [Field F] [CharZero F]
      [FiniteDimensional ℚ F], Module.finrank ℚ F ≤ w → ∀ ρ : σ.ker →* Fˣ,
        Function.Injective ρ →
          (α.ker.index : ℝ) ≤ ((2 * r) ^ (C * r) * (2 * w ^ 2) : ℕ) * (3 : ℝ) ^ ((m : ℝ) / 3) := by
  obtain ⟨C, hC⟩ := index_ker_le_of_field.{u, v, w, x} hA h3
  refine ⟨C, fun {K} _ _ {J} _ _ _ _ _ r hr {G} _ _ α m w σ F _ _ _ hF ρ hρ => ?_⟩
  obtain ⟨ι⟩ : Nonempty (K →+* ℂ) := inferInstance
  exact hC ι hr α σ hF ρ hρ

end ShortestVectorLIP
