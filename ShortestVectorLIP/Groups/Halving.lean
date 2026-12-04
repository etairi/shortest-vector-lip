import ShortestVectorLIP.Groups.DoubleCentralizer
import ShortestVectorLIP.Groups.CentralSimpleIndex
import ShortestVectorLIP.Groups.AbelianQuotientBound
import ShortestVectorLIP.Groups.ScalarCommutators
import ShortestVectorLIP.Groups.CyclotomicBounds
import ShortestVectorLIP.Algorithm.Isotypic
import ShortestVectorLIP.Cited.Structural

/-!
# Halving the permutation domain (Lemma 14)

This module formalizes the mathematics of Lemma 14 (*Halving the permutation domain*, §5.1) of the
paper *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*:

> Suppose a state satisfies (21) and `m ≥ 2`. Write `L(m, w) = m + √w log(2w) + log²(2w)`. One can
> either return a subgroup of `Γ` of index `2^{O(L(m,w)+w)}` fixing a balanced subspace, or pass at
> index `2^{O(L(m,w))}` to a state satisfying (21) with at most `⌈m/2⌉` symbols.

## States

The paper's state is `Γ ≤ G ≤ O(E)`, a `Γ`-set `Ω` of `m` symbols and a `Γ`-invariant `T ≤ E` with
`dim T > 2w/3` (`w = dim E`); its paired image `P = {(g|_Ω, g|_T)}` has projections `σ, ρ`, and
(21) requires `F = ℚ[ρ(ker σ)]` to be a field. Subgroups of `P` are lifted to `Γ` with the same
index, so we work in `Γ` directly:

* `IsHalvingState ρ σ w`: a finite group `G` acting on `Fin m` through `σ` and linearly on `V` (the
  paper's `T`, abstractly) through `ρ`, with `dim V ≤ w`, `2w < 3 dim V`, and
  `kernelAlgebra ρ σ = ℚ[ρ(ker σ)]` a field. No faithfulness is assumed (`ker σ ∩ ker ρ` may be
  nontrivial), which is more general than the paired image.
* `IsSubspaceState π σ T`: the paper's form, with `T ≤ E` invariant under `π : G →* End_ℚ(E)`,
  `2 dim E < 3 dim T`, and (21) for the action on `T` (`restrictRep`).
* The two conclusions: `StabilizesBalanced ρ H w` (an `H`-invariant `S` with
  `w/3 ≤ dim S ≤ 2w/3`) and `HasStateOn ρ H w k` (a state satisfying (21) on an `H`-invariant
  subspace with at most `k` symbols).

## Main results

* `halving_step`: Lemma 14 with the explicit constant `c = C + 21`, for every `C` for which
  Jordan's theorem holds in the form `JordanSectionBound C` (the Jordan step of Lemma 12, from
  [Col07]). The index is at most `2^{c (L + w)}` in case (a) and `2^{c L}` in case (b), where
  `L = halvingL m w = m + ⌊√w⌋ ⌈log₂(2w)⌉ + ⌈log₂(2w)⌉²`.
* `exists_halving_step`: the same with `∃ c`, from `CollinsTheoremA` and `CollinsCorollary3`.
* `halving_step_subspace`, `exists_halving_step_subspace`: the paper's formulation, with
  `T ≤ E`, `S ≤ T` in case (a) and `T' ≤ T` in case (b).
* `exists_halving_step_subspace_real`: the paper's formulation with the paper's real
  `L(m, w) = m + √w log₂(2w) + log₂²(2w)` (`halvingLReal`), using
  `Halving.halvingL_le_four_mul : L ≤ 4 L_ℝ`.
* `Halving.halving_homogeneous`: the homogeneous case (after restricting to the large
  `N₁`-isotypic summand): (25), Lemma 12, Case `J = A` and Case `J = B`.

## Proof

It follows the paper.
1. `Ω₁ = {0, …, ⌊m/2⌋ - 1}`. `P₀` is the setwise stabilizer of `Ω₁` (index `≤ 2^m`,
   `Halving.index_finsetStab_le`) intersected with the centralizer of `F` (index
   `≤ |Aut(F)| ≤ [F : ℚ] ≤ dim T`, `Halving.index_ker_conjOn_le`, `Halving.finrank_le_of_isField`);
   `ker σ ≤ P₀`.
2. `N₁ = ker(P₀ → Sym(Ω₁))` and `A = ℚ[ρ(N₁)]` is semisimple (Maschke,
   `Halving.isSemisimpleRing_adjoin_image`). Its isotypic summands are the ranges of the primitive
   idempotents of its center (`Halving.summands`, independent and spanning:
   `Halving.disjoint_summands`, `Halving.iSup_summands`); they are permuted by the normalizer
   (`Halving.map_mem_summands`) and the image algebras on them are simple
   (`Halving.isSimpleRing_range_restrictAlg`). Either a balanced subfamily exists, whose
   stabilizer has index `≤ 2^{#summands} ≤ 2^w` (`Halving.index_subspaceStab_le`), or the unique
   summand of dimension `> 2w/3` (`Halving.eq_of_large`) is `P₀`-invariant and we restrict to it
   (`Halving.isField_kernelAlgebra_restrictRep`: the field restricts injectively).
3. In the homogeneous case, `B = C(A)` and `K = A ∩ B`
   (`ShortestVectorLIP.Groups.DoubleCentralizer`), `F ⊆ K` by (24); centralize `K` (index
   `≤ [K : ℚ]`); (25) gives `J` of degree `r` with `r² ≤ w` (`exists_degree_of_isSimpleRing`);
   centralize `J` (`Halving.lemma12_index_le`, Lemma 12 through the image of `(σ, ρ)`), giving
   `P₁`.
   * Case `J = A`: `ρ(N₁ ∩ P₁) ⊆ A ∩ B = K`, so the state on `(Ω₁, T)` satisfies (21).
   * Case `J = B`: `D = ρ(N₂ ∩ P₁) ⊆ Aˣ` (double centralizer), its commutators with `ρ(N₁)` lie in
     `Kˣ` (`Halving.commutator_mem_ker`), so `|D| ≤ (dim_K A) |D ∩ Kˣ| ≤ 2w⁴`
     (`Halving.card_le_of_scalarCommutators`: Lemma 13 and the cyclotomic bound). `P₂` is the
     centralizer of `D` in `P₁`, of index `≤ |D|^k` with `2^k ≤ |D|`
     (`Halving.index_centralizerOf_le_pow`, from generating sets of size `≤ log₂ |D|`). Then
     `D' = ρ(N₂ ∩ P₂)` is central in `ρ(P₂)`, `ℚ[D']` is commutative and semisimple, its summands
     are `P₂`-invariant with fields as image algebras (`Halving.isField_range_restrictAlg`): a
     balanced sum, or the state on `(Ω₂, T')`.
4. The indices (`Halving.halving_bound_homogeneous`, `Halving.halving_bound_main`,
   `Halving.halving_bound_balanced`), with `ℓ = ⌈log₂(2w)⌉`: `[K : ℚ] ≤ 2^ℓ`,
   `(2r)^{Cr} ≤ 2^{C ℓ ⌊√w⌋}`, `2w² ≤ 2^{2ℓ}`, `(2w⁴)^k ≤ 2^{16 ℓ²}`; the abelian section of
   Lemma 12 contributes `2^m` directly (`card_quotient_le_two_pow`).

## Cited inputs

Only that of Lemma 12: Jordan's theorem `CollinsTheoremA`, `CollinsCorollary3` [Col07] (through
`exists_abelianSection_index_ker_eq` of `ShortestVectorLIP.Groups.CentralSimpleIndex`), as
hypotheses. Of the two, `CollinsCorollary3` is proved, with Müller's bound `25^{n²}`
(`collinsCorollary3_holds`, `ShortestVectorLIP.Groups.Jordan`), and the final theorem takes it from
there; only `CollinsTheoremA` remains cited. The abelian section bound (22) of Lemma 12 is used in
the weak form `|U/V| ≤ |ker σ| · 2^m` (`card_quotient_le_two_pow`, proved by an elementary
argument in `ShortestVectorLIP.Groups.AbelianQuotientBound`): Lemma 14 uses the paper's `3^{m/3}`
only through `3^{m/3} ≤ 2^m`. The sharp form of (22), from Kovács–Praeger [KP89, Corollary], is
also proved (`kovacsPraeger`, `card_quotient_cube_le_of_field`) but not needed here. Everything
else (Maschke, the double centralizer theorem and (25), Lemma 13, the cyclotomic bounds,
`|Aut(F)| ≤ [F : ℚ]`, the abelian section bound) is proved.

## Findings

* No gap: every step of the paper's proof is formalized as written, including (24), the field
  property in Case `J = A`, and the use of Lemma 13 in Case `J = B` (its hypotheses hold: `A` is
  simple with center `K`, `ρ(N₁)` generates `A`, `D` is finite, the commutators lie in `Kˣ`).
* Lemma 12 is stated for the paired image, which changes when `T` is restricted (the paper: "take
  the new paired image"). Here the kernel `ker σ ∩ ker ρ` is handled once, inside
  `Halving.lemma12_index_le`, by passing to the image of `(σ, ρ)`.
* `|D| ≤ (dim_K A) |μ(K)|` is used in the form `|D| ≤ (dim_K A) |D ∩ Kˣ|` with
  `|D ∩ Kˣ| ≤ 2 [K : ℚ]²` (a finite subgroup of `Kˣ`), and `dim_K A ≤ (dim T)² ≤ w²`.
* The hypothesis `m ≥ 2` is not used for the index bounds (it only ensures `⌈m/2⌉ < m`).

## References

* [Col07] M. J. Collins, *On Jordan's theorem for complex linear groups*, J. Group Theory 10
  (2007), 411–423.
* [KP89] L. G. Kovács and C. E. Praeger, *Finite permutation groups with large abelian
  quotients*, Pacific J. Math. 136 (1989), 283–292 (proved in
  `ShortestVectorLIP.Groups.KovacsPraeger.Corollary`; its sharp bound is not needed here, see
  *Cited inputs*).
* [Voi21] J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021.
-/

open Module

universe u w

namespace ShortestVectorLIP

/-! ## Definitions: states, conclusions -/

section Defs

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The restriction of a linear action `ρ` to an invariant subspace `W`. -/
def restrictRep {G : Type*} [Monoid G] (ρ : G →* Module.End ℚ V) (W : Submodule ℚ V)
    (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W) : G →* Module.End ℚ W where
  toFun g := (ρ g).restrict (hW g)
  map_one' := by
    ext v
    simp [LinearMap.restrict_apply]
  map_mul' g h := by
    ext v
    simp [LinearMap.restrict_apply]

/-- The restricted action acts as the original one. -/
theorem restrictRep_apply_coe {G : Type*} [Monoid G] (ρ : G →* Module.End ℚ V)
    (W : Submodule ℚ V) (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W) (g : G) (v : W) :
    ((restrictRep ρ W hW g v : W) : V) = ρ g v :=
  rfl

variable {G : Type*} [Group G]

/-- The algebra `F = ℚ[ρ(ker σ)] ⊆ End_ℚ(V)` of (21): generated by the matrix images of the
elements acting trivially on the symbols. -/
def kernelAlgebra (ρ : G →* Module.End ℚ V) {m : ℕ} (σ : G →* Equiv.Perm (Fin m)) :
    Subalgebra ℚ (Module.End ℚ V) :=
  Algebra.adjoin ℚ (ρ '' (σ.ker : Set G))

/-- **A state satisfying (21).** A finite group `G` acts on `m` symbols through `σ` and linearly
on the rational space `V` (the paper's `T`) through `ρ`; `w` is the dimension of the ambient space
`E`. The state requires `dim V ≤ w`, `dim V > 2w/3`, and the invariant that `F = ℚ[ρ(ker σ)]` is a
field. -/
structure IsHalvingState (ρ : G →* Module.End ℚ V) {m : ℕ} (σ : G →* Equiv.Perm (Fin m))
    (w : ℕ) : Prop where
  finrank_le : finrank ℚ V ≤ w
  lt_finrank : 2 * w < 3 * finrank ℚ V
  isField : IsField (kernelAlgebra ρ σ)

/-- Conclusion (a) of Lemma 14: `H` leaves invariant a balanced subspace `S`
(`w/3 ≤ dim S ≤ 2w/3`). -/
def StabilizesBalanced (ρ : G →* Module.End ℚ V) (H : Subgroup G) (w : ℕ) : Prop :=
  ∃ S : Submodule ℚ V, (∀ h ∈ H, ∀ v ∈ S, ρ h v ∈ S) ∧ w ≤ 3 * finrank ℚ S ∧
    3 * finrank ℚ S ≤ 2 * w

/-- Conclusion (b) of Lemma 14: `H` carries a state satisfying (21) on an `H`-invariant subspace
`W` with at most `k` symbols. -/
def HasStateOn (ρ : G →* Module.End ℚ V) (H : Subgroup G) (w k : ℕ) : Prop :=
  ∃ (m' : ℕ) (_ : m' ≤ k) (σ' : H →* Equiv.Perm (Fin m')) (W : Submodule ℚ V)
    (hW : ∀ h : H, ∀ v ∈ W, ρ h v ∈ W),
    IsHalvingState (restrictRep (ρ.comp H.subtype) W hW) σ' w

end Defs

/-- The quantity `L(m, w) = m + √w log(2w) + log²(2w)` of Lemma 14, with `⌊√w⌋` and
`⌈log₂(2w)⌉`. -/
def halvingL (m w : ℕ) : ℕ := m + Nat.sqrt w * Nat.clog 2 (2 * w) + Nat.clog 2 (2 * w) ^ 2

/-- The paper's `L(m, w) = m + √w log₂(2w) + log₂²(2w)`, over `ℝ`. -/
noncomputable def halvingLReal (m w : ℕ) : ℝ :=
  m + Real.sqrt w * Real.logb 2 (2 * w) + Real.logb 2 (2 * w) ^ 2

/-- **Jordan's theorem in the form used by Lemma 12**, for a fixed constant `C`: every action `α`
of a finite group `G` by `K`-algebra automorphisms on a central simple `K`-algebra `J` of degree
`r` (with `K ↪ ℂ`) has an abelian section `U/V` with `[G : U] ≤ (2r)^{Cr}` and
`[G : ker α] = [G : U] |U/V|`. This is the conclusion of `exists_abelianSection_index_ker_eq`
(from [Col07]); see `exists_jordanSectionBound`. -/
def JordanSectionBound (C : ℕ) : Prop :=
  ∀ {K : Type u} [Field K] (_ : K →+* ℂ) {J : Type u} [Ring J] [Algebra K J]
    [Algebra.IsCentral K J] [IsSimpleRing J] [FiniteDimensional K J] {r : ℕ},
    Module.finrank K J = r ^ 2 → ∀ {G : Type u} [Group G] [Finite G] (α : G →* (J ≃ₐ[K] J)),
      ∃ (U : Subgroup G) (V : Subgroup U) (_ : V.Normal), (∀ a b : U ⧸ V, a * b = b * a) ∧
        U.index ≤ (2 * r) ^ (C * r) ∧ α.ker.index = U.index * Nat.card (U ⧸ V)

/-- Given [Col07], Jordan's theorem holds in the form `JordanSectionBound C` for some `C`. -/
theorem exists_jordanSectionBound (hA : CollinsTheoremA) (h3 : CollinsCorollary3) :
    ∃ C : ℕ, JordanSectionBound.{u} C :=
  exists_abelianSection_index_ker_eq.{u, u, u} hA h3

/-- Every constant `C` of the uniform form of Jordan's theorem (`collins_uniform`, explicitly
`collins_uniform_of`) is a Jordan constant, `JordanSectionBound C`
(`exists_abelianSection_index_ker_eq_of`). -/
theorem jordanSectionBound_of {C : ℕ}
    (hC : ∀ n : ℕ, ∀ G : Subgroup (GL (Fin n) ℂ), Finite G →
      HasAbelianNormalOfIndexLE G ((2 * n) ^ (C * n))) : JordanSectionBound.{u} C := by
  intro K _ ι J _ _ _ _ _ r hr G _ _ α
  exact exists_abelianSection_index_ker_eq_of.{u, u, u} hC ι hr α

/-- **A state of the construction (21)**, in the paper's form: a finite group `G` acts linearly on
the ambient space `E` through `π` and on `m` symbols through `σ`, `T ≤ E` is `G`-invariant with
`dim T > 2 dim E / 3`, and `F = ℚ[ρ(ker σ)]` is a field for the action `ρ` on `T`. -/
structure IsSubspaceState {G : Type*} [Group G] {E : Type*} [AddCommGroup E] [Module ℚ E]
    (π : G →* Module.End ℚ E) {m : ℕ} (σ : G →* Equiv.Perm (Fin m)) (T : Submodule ℚ E) :
    Prop where
  mapsTo : ∀ g, ∀ v ∈ T, π g v ∈ T
  lt_finrank : 2 * finrank ℚ E < 3 * finrank ℚ T
  isField : IsField (kernelAlgebra (restrictRep π T mapsTo) σ)

namespace Halving

/-! ## Conjugation actions on normalized subalgebras -/

section Conj

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- `ρ g ρ g⁻¹ = 1`. -/
theorem map_mul_map_inv (ρ : G →* Module.End ℚ V) (g : G) : ρ g * ρ g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-- `ρ g⁻¹ ρ g = 1`. -/
theorem map_inv_mul_map (ρ : G →* Module.End ℚ V) (g : G) : ρ g⁻¹ * ρ g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

/-- `ρ g (ρ g⁻¹ v) = v`. -/
theorem map_apply_map_inv (ρ : G →* Module.End ℚ V) (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  rw [← mul_apply_eq_comp, map_mul_map_inv, one_apply_eq_self]

/-- `ρ g⁻¹ (ρ g v) = v`. -/
theorem map_inv_apply_map (ρ : G →* Module.End ℚ V) (g : G) (v : V) : ρ g⁻¹ (ρ g v) = v := by
  rw [← mul_apply_eq_comp, map_inv_mul_map, one_apply_eq_self]

/-- Conjugation by `ρ g` on a subalgebra `L` normalized by `ρ`, as `K`-algebra automorphisms of
`L` (for a `K`-algebra structure on `L` whose scalars commute with `ρ`). -/
def conjOnAlg (ρ : G →* Module.End ℚ V) (L : Subalgebra ℚ (Module.End ℚ V))
    (hL : ∀ g, ∀ x ∈ L, ρ g * x * ρ g⁻¹ ∈ L) (K : Type*) [CommSemiring K] [Algebra K L]
    (hK : ∀ g (c : K), ρ g * ((algebraMap K L c : L) : Module.End ℚ V) =
      ((algebraMap K L c : L) : Module.End ℚ V) * ρ g) :
    G →* (L ≃ₐ[K] L) where
  toFun g :=
    { toFun := fun x => ⟨ρ g * x * ρ g⁻¹, hL g x x.2⟩
      invFun := fun x => ⟨ρ g⁻¹ * x * ρ g⁻¹⁻¹, hL g⁻¹ x x.2⟩
      left_inv := fun x => Subtype.ext (by
        show ρ g⁻¹ * (ρ g * (x : Module.End ℚ V) * ρ g⁻¹) * ρ g⁻¹⁻¹ = x
        rw [inv_inv, ← mul_assoc, ← mul_assoc, map_inv_mul_map, one_mul, mul_assoc,
          map_inv_mul_map, mul_one])
      right_inv := fun x => Subtype.ext (by
        show ρ g * (ρ g⁻¹ * (x : Module.End ℚ V) * ρ g⁻¹⁻¹) * ρ g⁻¹ = x
        rw [inv_inv, ← mul_assoc, ← mul_assoc, map_mul_map_inv, one_mul, mul_assoc,
          map_mul_map_inv, mul_one])
      map_mul' := fun x y => Subtype.ext (by
        show ρ g * ((x : Module.End ℚ V) * y) * ρ g⁻¹ =
          (ρ g * (x : Module.End ℚ V) * ρ g⁻¹) * (ρ g * (y : Module.End ℚ V) * ρ g⁻¹)
        calc ρ g * ((x : Module.End ℚ V) * y) * ρ g⁻¹
            = ρ g * (x : Module.End ℚ V) * 1 * y * ρ g⁻¹ := by simp only [mul_one, mul_assoc]
          _ = ρ g * (x : Module.End ℚ V) * (ρ g⁻¹ * ρ g) * y * ρ g⁻¹ := by
              rw [map_inv_mul_map]
          _ = _ := by simp only [mul_assoc])
      map_add' := fun x y => Subtype.ext (by
        show ρ g * ((x : Module.End ℚ V) + y) * ρ g⁻¹ =
          ρ g * (x : Module.End ℚ V) * ρ g⁻¹ + ρ g * (y : Module.End ℚ V) * ρ g⁻¹
        rw [mul_add, add_mul])
      commutes' := fun c => Subtype.ext (by
        show ρ g * ((algebraMap K L c : L) : Module.End ℚ V) * ρ g⁻¹ =
          ((algebraMap K L c : L) : Module.End ℚ V)
        rw [hK g c, mul_assoc, map_mul_map_inv, mul_one]) }
  map_one' := AlgEquiv.ext fun x => Subtype.ext (by
    show ρ 1 * (x : Module.End ℚ V) * ρ 1⁻¹ = x
    rw [inv_one, map_one, one_mul, mul_one])
  map_mul' g h := AlgEquiv.ext fun x => Subtype.ext (by
    show ρ (g * h) * (x : Module.End ℚ V) * ρ (g * h)⁻¹ =
      ρ g * (ρ h * (x : Module.End ℚ V) * ρ h⁻¹) * ρ g⁻¹
    rw [mul_inv_rev, map_mul, map_mul]
    simp only [mul_assoc])

/-- The conjugation action is `x ↦ ρ g x ρ g⁻¹`. -/
theorem conjOnAlg_apply_coe (ρ : G →* Module.End ℚ V) (L : Subalgebra ℚ (Module.End ℚ V))
    (hL : ∀ g, ∀ x ∈ L, ρ g * x * ρ g⁻¹ ∈ L) (K : Type*) [CommSemiring K] [Algebra K L]
    (hK : ∀ g (c : K), ρ g * ((algebraMap K L c : L) : Module.End ℚ V) =
      ((algebraMap K L c : L) : Module.End ℚ V) * ρ g) (g : G) (x : L) :
    ((conjOnAlg ρ L hL K hK g x : L) : Module.End ℚ V) = ρ g * x * ρ g⁻¹ :=
  rfl

/-- The kernel of the conjugation action is the centralizer of `L`. -/
theorem mem_ker_conjOnAlg (ρ : G →* Module.End ℚ V) (L : Subalgebra ℚ (Module.End ℚ V))
    (hL : ∀ g, ∀ x ∈ L, ρ g * x * ρ g⁻¹ ∈ L) (K : Type*) [CommSemiring K] [Algebra K L]
    (hK : ∀ g (c : K), ρ g * ((algebraMap K L c : L) : Module.End ℚ V) =
      ((algebraMap K L c : L) : Module.End ℚ V) * ρ g) (g : G) :
    g ∈ (conjOnAlg ρ L hL K hK).ker ↔ ∀ x ∈ L, ρ g * x = x * ρ g := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h x hx
    have h1 := congrArg (fun φ : L ≃ₐ[K] L => ((φ ⟨x, hx⟩ : L) : Module.End ℚ V)) h
    simp only [conjOnAlg_apply_coe, AlgEquiv.one_apply] at h1
    calc ρ g * x = ρ g * x * (ρ g⁻¹ * ρ g) := by rw [map_inv_mul_map, mul_one]
      _ = (ρ g * x * ρ g⁻¹) * ρ g := by simp only [mul_assoc]
      _ = x * ρ g := by rw [h1]
  · intro h
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    show ρ g * (x : Module.End ℚ V) * ρ g⁻¹ = x
    rw [h x x.2, mul_assoc, map_mul_map_inv, mul_one]

/-- Conjugation by `ρ g` on a normalized subalgebra, as `ℚ`-algebra automorphisms. -/
def conjOn (ρ : G →* Module.End ℚ V) (L : Subalgebra ℚ (Module.End ℚ V))
    (hL : ∀ g, ∀ x ∈ L, ρ g * x * ρ g⁻¹ ∈ L) : G →* (L ≃ₐ[ℚ] L) :=
  conjOnAlg ρ L hL ℚ fun g c => by
    rw [Subalgebra.coe_algebraMap]
    exact (Algebra.commutes c (ρ g)).symm

/-- The kernel of the conjugation action is the centralizer of `L`. -/
theorem mem_ker_conjOn (ρ : G →* Module.End ℚ V) (L : Subalgebra ℚ (Module.End ℚ V))
    (hL : ∀ g, ∀ x ∈ L, ρ g * x * ρ g⁻¹ ∈ L) (g : G) :
    g ∈ (conjOn ρ L hL).ker ↔ ∀ x ∈ L, ρ g * x = x * ρ g :=
  mem_ker_conjOnAlg ρ L hL ℚ _ g

/-- **The centralizer of a normalized field has index at most its degree**: the conjugation
action lands in `Aut_ℚ(L)`, which has at most `[L : ℚ]` elements. -/
theorem index_ker_conjOn_le [FiniteDimensional ℚ V] (ρ : G →* Module.End ℚ V)
    (L : Subalgebra ℚ (Module.End ℚ V)) (hL : ∀ g, ∀ x ∈ L, ρ g * x * ρ g⁻¹ ∈ L)
    (hF : IsField L) : (conjOn ρ L hL).ker.index ≤ finrank ℚ L := by
  let _ : Field L := hF.toField
  rw [Subgroup.index_ker]
  calc Nat.card (conjOn ρ L hL).range ≤ Nat.card (L ≃ₐ[ℚ] L) := Subgroup.card_le_card_group _
    _ = Nat.card (L →ₐ[ℚ] L) := Nat.card_congr (algEquivEquivAlgHom ℚ L).toEquiv
    _ = Fintype.card (L →ₐ[ℚ] L) := Nat.card_eq_fintype_card
    _ ≤ finrank ℚ L := AlgHom.card_le

end Conj

/-! ## Field subalgebras -/

section Fields

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A field of endomorphisms of a nonzero space has degree at most the dimension: `x ↦ x v` is
injective for `v ≠ 0`. -/
theorem finrank_le_of_isField [FiniteDimensional ℚ V] [Nontrivial V]
    (L : Subalgebra ℚ (Module.End ℚ V)) (hL : IsField L) : finrank ℚ L ≤ finrank ℚ V := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : L →ₗ[ℚ] V := (LinearMap.applyₗ (R := ℚ) v).comp L.val.toLinearMap
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    obtain ⟨y, hy⟩ := hL.mul_inv_cancel hx0
    apply hv
    have hyx : y * x = 1 := (hL.mul_comm y x).trans hy
    have h1 := congrArg (fun z : L => (z : Module.End ℚ V) v) hyx
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one, mul_apply_eq_comp,
      one_apply_eq_self] at h1
    have hx' : (x : Module.End ℚ V) v = 0 := hx
    rw [← h1, hx', map_zero]
  exact LinearMap.finrank_le_finrank_of_injective hf

/-- A finite-dimensional subalgebra of a field of endomorphisms is a field. -/
theorem isField_of_le [FiniteDimensional ℚ V] {L L' : Subalgebra ℚ (Module.End ℚ V)}
    (h : L' ≤ L) (hL : IsField L) : IsField L' := by
  let ι : L' →ₐ[ℚ] L := Subalgebra.inclusion h
  have hι : Function.Injective ι := Subalgebra.inclusion_injective h
  refine ⟨⟨0, 1, fun h01 => ?_⟩, fun x y => hι ?_, fun {x} hx => ?_⟩
  · obtain ⟨a, b, hab⟩ := hL.exists_pair_ne
    have h01' : (0 : L) = 1 := by rw [← map_zero ι, h01, map_one]
    exact hab (by rw [← mul_one a, ← mul_one b, ← h01', mul_zero, mul_zero])
  · rw [map_mul, map_mul]
    exact hL.mul_comm _ _
  · have hx' : ι x ≠ 0 := fun h0 => hx (hι (by rw [h0, map_zero]))
    obtain ⟨y, hy⟩ := hL.mul_inv_cancel hx'
    have hinj : Function.Injective (LinearMap.mulLeft ℚ x) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      have hz' : x * z = 0 := hz
      apply hι
      rw [map_zero]
      calc ι z = y * (ι x * ι z) := by rw [← mul_assoc, hL.mul_comm y, hy, one_mul]
        _ = 0 := by rw [← map_mul, hz', map_zero, mul_zero]
    obtain ⟨y', hy'⟩ := LinearMap.injective_iff_surjective.1 hinj 1
    exact ⟨y', hy'⟩

/-- Transport of the field condition along a linear equivalence. -/
theorem isField_adjoin_congr {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂]
    [Module ℚ V₂] (e : V₁ ≃ₗ[ℚ] V₂) (X₁ : Set (Module.End ℚ V₁)) (X₂ : Set (Module.End ℚ V₂))
    (h : (e.conjAlgEquiv ℚ) '' X₁ = X₂) :
    IsField (Algebra.adjoin ℚ X₁) ↔ IsField (Algebra.adjoin ℚ X₂) := by
  have hmap : (Algebra.adjoin ℚ X₁).map (e.conjAlgEquiv ℚ).toAlgHom = Algebra.adjoin ℚ X₂ := by
    rw [AlgHom.map_adjoin, ← h]
    rfl
  rw [← hmap]
  exact MulEquiv.isField_congr (Subalgebra.equivMapOfInjective (Algebra.adjoin ℚ X₁)
    (e.conjAlgEquiv ℚ).toAlgHom (e.conjAlgEquiv ℚ).injective).toMulEquiv

end Fields

/-! ## Stabilizers and their indices -/

section Stabilizers

/-- An orbit inside a finite set bounds the index of a stabilizer. -/
theorem index_le_ncard_of_orbit_subset {G X : Type*} [Group G] [MulAction G X] (x : X)
    (H : Subgroup G) (hH : ∀ g, g ∈ H ↔ g • x = x) (Y : Set X) (hY : Y.Finite)
    (hxY : ∀ g : G, g • x ∈ Y) : H.index ≤ Y.ncard := by
  have hHs : H = MulAction.stabilizer G x := by
    ext g
    rw [hH, MulAction.mem_stabilizer_iff]
  rw [hHs, MulAction.index_stabilizer]
  refine Set.ncard_le_ncard ?_ hY
  rintro _ ⟨g, rfl⟩
  exact hxY g

variable {G : Type*} [Group G]

/-- The setwise stabilizer of a set of symbols. -/
def finsetStab {m : ℕ} (σ : G →* Equiv.Perm (Fin m)) (s : Finset (Fin m)) : Subgroup G where
  carrier := {g | ∀ i, σ g i ∈ s ↔ i ∈ s}
  mul_mem' := by
    intro a b ha hb i
    rw [map_mul, Equiv.Perm.mul_apply]
    exact (ha _).trans (hb i)
  one_mem' := by
    intro i
    rw [map_one, Equiv.Perm.one_apply]
  inv_mem' := by
    intro a ha i
    have h := ha ((σ a)⁻¹ i)
    rw [show (σ a) ((σ a)⁻¹ i) = i from (σ a).apply_symm_apply i] at h
    rw [map_inv]
    exact h.symm

/-- Membership in the setwise stabilizer. -/
theorem mem_finsetStab {m : ℕ} (σ : G →* Equiv.Perm (Fin m)) (s : Finset (Fin m)) (g : G) :
    g ∈ finsetStab σ s ↔ ∀ i, σ g i ∈ s ↔ i ∈ s :=
  Iff.rfl

open scoped Pointwise in
/-- **The setwise stabilizer of a set of symbols has index at most `2^m`.** -/
theorem index_finsetStab_le {m : ℕ} (σ : G →* Equiv.Perm (Fin m)) (s : Finset (Fin m)) :
    (finsetStab σ s).index ≤ 2 ^ m := by
  let _ : MulAction G (Finset (Fin m)) := MulAction.compHom _ σ
  have hsmul : ∀ (g : G) (t : Finset (Fin m)), g • t = σ g • t := fun _ _ => rfl
  have h := index_le_ncard_of_orbit_subset (G := G) s (finsetStab σ s) (fun g => ?_)
    Set.univ Set.finite_univ (fun _ => Set.mem_univ _)
  · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin] at h
    exact h
  · rw [mem_finsetStab, hsmul]
    constructor
    · intro hg
      ext j
      rw [Finset.mem_smul_finset]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (hg i).2 hi
      · intro hj
        refine ⟨(σ g)⁻¹ j, (hg _).1 ?_, ?_⟩
        · show σ g ((σ g)⁻¹ j) ∈ s
          rw [show (σ g) ((σ g)⁻¹ j) = j from (σ g).apply_symm_apply j]
          exact hj
        · show σ g ((σ g)⁻¹ j) = j
          exact (σ g).apply_symm_apply j
    · intro hg i
      constructor
      · intro hi
        rw [← hg] at hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_smul_finset.1 hi
        have : j = i := (σ g).injective hji
        rw [← this]
        exact hj
      · intro hi
        rw [← hg]
        exact Finset.smul_mem_smul_finset hi

/-- The permutation action on a stabilized set of symbols, renumbered by `Fin s.card`. -/
noncomputable def permOn {m : ℕ} (σ : G →* Equiv.Perm (Fin m)) (s : Finset (Fin m))
    (hs : ∀ g, ∀ i, σ g i ∈ s ↔ i ∈ s) : G →* Equiv.Perm (Fin s.card) where
  toFun g := s.equivFin.permCongr ((σ g).subtypePerm (hs g))
  map_one' := by
    ext i
    simp [Equiv.permCongr_apply]
  map_mul' a b := by
    ext i
    simp [Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply]

/-- The kernel of the action on `s` is the pointwise stabilizer of `s`. -/
theorem mem_ker_permOn {m : ℕ} (σ : G →* Equiv.Perm (Fin m)) (s : Finset (Fin m))
    (hs : ∀ g, ∀ i, σ g i ∈ s ↔ i ∈ s) (g : G) :
    g ∈ (permOn σ s hs).ker ↔ ∀ i ∈ s, σ g i = i := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h i hi
    have h1 := congrArg (fun π : Equiv.Perm (Fin s.card) => π (s.equivFin ⟨i, hi⟩)) h
    simp only [permOn, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, Equiv.Perm.one_apply] at h1
    have h2 := congrArg (fun x => (s.equivFin.symm x : Fin m)) h1
    simpa [Equiv.Perm.subtypePerm_apply] using h2
  · intro h
    ext i
    simp only [permOn, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
      Equiv.Perm.one_apply]
    have h1 : (σ g).subtypePerm (hs g) (s.equivFin.symm i) = s.equivFin.symm i :=
      Subtype.ext (h _ (s.equivFin.symm i).2)
    rw [h1, Equiv.apply_symm_apply]

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The stabilizer of a subspace. -/
def subspaceStab (ρ : G →* Module.End ℚ V) (S : Submodule ℚ V) : Subgroup G where
  carrier := {g | S.map (ρ g) = S}
  mul_mem' := by
    intro a b ha hb
    show S.map (ρ (a * b)) = S
    rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]
    rw [show S.map (ρ b) = S from hb]
    exact ha
  one_mem' := by
    show S.map (ρ 1) = S
    rw [map_one, Module.End.one_eq_id, Submodule.map_id]
  inv_mem' := by
    intro a ha
    show S.map (ρ a⁻¹) = S
    have ha' : S.map (ρ a) = S := ha
    conv_lhs => rw [← ha']
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, map_inv_mul_map, Module.End.one_eq_id,
      Submodule.map_id]

/-- An element of the stabilizer of `S` maps `S` into itself. -/
theorem mapsTo_of_mem_subspaceStab (ρ : G →* Module.End ℚ V) (S : Submodule ℚ V) {g : G}
    (hg : g ∈ subspaceStab ρ S) {v : V} (hv : v ∈ S) : ρ g v ∈ S := by
  have hg' : S.map (ρ g) = S := hg
  rw [← hg']
  exact Submodule.mem_map_of_mem hv

/-- The action of `G` on subspaces through `ρ`. -/
abbrev subspaceAction (ρ : G →* Module.End ℚ V) : MulAction G (Submodule ℚ V) where
  smul g S := S.map (ρ g)
  one_smul S := by
    show S.map (ρ 1) = S
    rw [map_one, Module.End.one_eq_id, Submodule.map_id]
  mul_smul a b S := by
    show S.map (ρ (a * b)) = (S.map (ρ b)).map (ρ a)
    rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]

/-- **The stabilizer of a subspace whose orbit lies in a finite set `Y` has index at most
`|Y|`.** -/
theorem index_subspaceStab_le (ρ : G →* Module.End ℚ V) (S : Submodule ℚ V)
    (Y : Finset (Submodule ℚ V)) (hY : ∀ g, S.map (ρ g) ∈ Y) :
    (subspaceStab ρ S).index ≤ Y.card := by
  let _ := subspaceAction ρ
  have h := index_le_ncard_of_orbit_subset (G := G) S (subspaceStab ρ S) (fun g => Iff.rfl)
    (Y : Set (Submodule ℚ V)) Y.finite_toSet hY
  rwa [Set.ncard_coe_finset] at h

/-- The elements whose matrices commute with a set `X` of endomorphisms. -/
def centralizerOf (ρ : G →* Module.End ℚ V) (X : Set (Module.End ℚ V)) : Subgroup G where
  carrier := {g | ∀ x ∈ X, ρ g * x = x * ρ g}
  mul_mem' := by
    intro a b ha hb x hx
    rw [map_mul, mul_assoc, hb x hx, ← mul_assoc, ha x hx, mul_assoc]
  one_mem' := by
    intro x _
    rw [map_one, one_mul, mul_one]
  inv_mem' := by
    intro a ha x hx
    calc ρ a⁻¹ * x = ρ a⁻¹ * x * (ρ a * ρ a⁻¹) := by rw [map_mul_map_inv, mul_one]
      _ = ρ a⁻¹ * (ρ a * x) * ρ a⁻¹ := by rw [ha x hx]; simp only [mul_assoc]
      _ = x * ρ a⁻¹ := by rw [← mul_assoc, map_inv_mul_map, one_mul]

/-- Membership in `centralizerOf`. -/
theorem mem_centralizerOf (ρ : G →* Module.End ℚ V) (X : Set (Module.End ℚ V)) (g : G) :
    g ∈ centralizerOf ρ X ↔ ∀ x ∈ X, ρ g * x = x * ρ g :=
  Iff.rfl

/-- The kernel of the conjugation action on `L` is `centralizerOf ρ L`. -/
theorem ker_conjOn_eq (ρ : G →* Module.End ℚ V) (L : Subalgebra ℚ (Module.End ℚ V))
    (hL : ∀ g, ∀ x ∈ L, ρ g * x * ρ g⁻¹ ∈ L) :
    (conjOn ρ L hL).ker = centralizerOf ρ L := by
  ext g
  rw [mem_ker_conjOn, mem_centralizerOf]
  rfl

/-- The conjugation action of `G` on endomorphisms through `ρ`. -/
abbrev conjAction (ρ : G →* Module.End ℚ V) : MulAction G (Module.End ℚ V) where
  smul g x := ρ g * x * ρ g⁻¹
  one_smul x := by
    show ρ 1 * x * ρ 1⁻¹ = x
    rw [inv_one, map_one, one_mul, mul_one]
  mul_smul a b x := by
    show ρ (a * b) * x * ρ (a * b)⁻¹ = ρ a * (ρ b * x * ρ b⁻¹) * ρ a⁻¹
    rw [mul_inv_rev, map_mul, map_mul]
    simp only [mul_assoc]

/-- **Centralizing one element of a finite normalized set `Y` costs index at most `|Y|`.** -/
theorem index_centralizerOf_singleton_le (ρ : G →* Module.End ℚ V) (x : Module.End ℚ V)
    (Y : Finset (Module.End ℚ V)) (hY : ∀ g, ρ g * x * ρ g⁻¹ ∈ Y) :
    (centralizerOf ρ {x}).index ≤ Y.card := by
  let _ := conjAction ρ
  have h := index_le_ncard_of_orbit_subset (G := G) x (centralizerOf ρ {x}) (fun g => ?_)
    (Y : Set (Module.End ℚ V)) Y.finite_toSet hY
  · rwa [Set.ncard_coe_finset] at h
  · rw [mem_centralizerOf]
    show (∀ y ∈ ({x} : Set (Module.End ℚ V)), ρ g * y = y * ρ g) ↔ ρ g * x * ρ g⁻¹ = x
    simp only [Set.mem_singleton_iff, forall_eq]
    constructor
    · intro h
      rw [h, mul_assoc, map_mul_map_inv, mul_one]
    · intro h
      calc ρ g * x = ρ g * x * (ρ g⁻¹ * ρ g) := by rw [map_inv_mul_map, mul_one]
        _ = (ρ g * x * ρ g⁻¹) * ρ g := by simp only [mul_assoc]
        _ = x * ρ g := by rw [h]

end Stabilizers

/-! ## Isotypic summands as ranges of primitive central idempotents -/

section Idempotents

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- `e` is a primitive idempotent of the common center `A ∩ C(A)` (the center of `A`). Their
ranges are the isotypic summands of `V` for a semisimple `A`. -/
def IsPrimCentralIdem (A : Subalgebra ℚ (Module.End ℚ V)) (e : Module.End ℚ V) : Prop :=
  e ∈ commonCenter A ∧ IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ f ∈ commonCenter A, IsIdempotentElem f → f * e = f → f = 0 ∨ f = e

variable {A : Subalgebra ℚ (Module.End ℚ V)}

/-- Elements of the center `A ∩ C(A)` commute. -/
theorem commonCenter_comm {x y : Module.End ℚ V} (hx : x ∈ commonCenter A)
    (hy : y ∈ commonCenter A) : x * y = y * x :=
  ((mem_commonCenter_iff A).1 hy).2 x ((mem_commonCenter_iff A).1 hx).1

/-- Distinct primitive central idempotents are orthogonal. -/
theorem IsPrimCentralIdem.mul_eq_zero {e f : Module.End ℚ V} (he : IsPrimCentralIdem A e)
    (hf : IsPrimCentralIdem A f) (hne : e ≠ f) : e * f = 0 := by
  have hcomm : e * f = f * e := commonCenter_comm he.1 hf.1
  have hgZ : e * f ∈ commonCenter A := Subalgebra.mul_mem _ he.1 hf.1
  have hg : IsIdempotentElem (e * f) := he.2.1.mul_of_commute hcomm hf.2.1
  have hge : e * f * e = e * f := by
    rw [mul_assoc, ← hcomm, ← mul_assoc, he.2.1.eq]
  have hgf : e * f * f = e * f := by rw [mul_assoc, hf.2.1.eq]
  rcases he.2.2.2 _ hgZ hg hge with h1 | h1
  · exact h1
  · rcases hf.2.2.2 _ hgZ hg hgf with h2 | h2
    · exact h2
    · exact absurd (h1.symm.trans h2) hne

/-- Below every nonzero central idempotent lies a primitive one. -/
theorem exists_isPrimCentralIdem_mul_eq [FiniteDimensional ℚ V] :
    ∀ (n : ℕ) (e : Module.End ℚ V), finrank ℚ (LinearMap.range e) = n → e ∈ commonCenter A →
      IsIdempotentElem e → e ≠ 0 → ∃ f, IsPrimCentralIdem A f ∧ f * e = f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e hn heZ he he0
    by_cases hprim : ∀ f ∈ commonCenter A, IsIdempotentElem f → f * e = f → f = 0 ∨ f = e
    · exact ⟨e, ⟨heZ, he, he0, hprim⟩, he.eq⟩
    · push Not at hprim
      obtain ⟨g, hgZ, hg, hge, hg0, hgne⟩ := hprim
      have heg : e * g = g := by rw [commonCenter_comm heZ hgZ, hge]
      have hle : LinearMap.range g ≤ LinearMap.range e := by
        rintro _ ⟨v, rfl⟩
        exact ⟨g v, by rw [← mul_apply_eq_comp, heg]⟩
      have hne : LinearMap.range g ≠ LinearMap.range e := by
        intro hge'
        apply hgne
        ext v
        obtain ⟨u, hu⟩ : e v ∈ LinearMap.range g := hge' ▸ LinearMap.mem_range_self e v
        have h1 : g (e v) = e v := by rw [← hu, ← mul_apply_eq_comp, hg.eq]
        rw [← h1, ← mul_apply_eq_comp, hge]
      have hlt : finrank ℚ (LinearMap.range g) < n :=
        hn ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
      obtain ⟨f, hf, hfg⟩ := ih _ hlt g rfl hgZ hg hg0
      refine ⟨f, hf, ?_⟩
      calc f * e = f * g * e := by rw [hfg]
        _ = f * g := by rw [mul_assoc, hge]
        _ = f := hfg

/-- The primitive central idempotents are linearly independent. -/
theorem linearIndependent_isPrimCentralIdem :
    LinearIndependent ℚ fun x : {e | IsPrimCentralIdem A e} => (x : Module.End ℚ V) := by
  rw [linearIndependent_iff']
  intro s c hs j hj
  have h1 : (j : Module.End ℚ V) * ∑ i ∈ s, c i • (i : Module.End ℚ V) = c j • j := by
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single j]
    · rw [mul_smul_comm, j.2.2.1.eq]
    · intro i _ hij
      rw [mul_smul_comm, j.2.mul_eq_zero i.2 (fun h => hij (Subtype.ext h.symm)), smul_zero]
    · intro h
      exact absurd hj h
  rw [hs, mul_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_right j.2.2.2.1

/-- There are finitely many primitive central idempotents. -/
theorem finite_setOf_isPrimCentralIdem [FiniteDimensional ℚ V] :
    {e | IsPrimCentralIdem A e}.Finite :=
  linearIndependent_isPrimCentralIdem.setFinite

/-- The primitive central idempotents, as a finset. -/
noncomputable def primIdems [FiniteDimensional ℚ V] (A : Subalgebra ℚ (Module.End ℚ V)) :
    Finset (Module.End ℚ V) :=
  (finite_setOf_isPrimCentralIdem (A := A)).toFinset

/-- Membership in `primIdems`. -/
theorem mem_primIdems [FiniteDimensional ℚ V] {e : Module.End ℚ V} :
    e ∈ primIdems A ↔ IsPrimCentralIdem A e :=
  Set.Finite.mem_toFinset _

/-- A primitive central idempotent absorbs the sum of all of them. -/
theorem mul_sum_primIdems [FiniteDimensional ℚ V] {f : Module.End ℚ V}
    (hf : IsPrimCentralIdem A f) : f * ∑ e ∈ primIdems A, e = f := by
  rw [Finset.mul_sum, Finset.sum_eq_single f]
  · exact hf.2.1.eq
  · intro e he hef
    exact hf.mul_eq_zero (mem_primIdems.1 he) (Ne.symm hef)
  · intro h
    exact absurd (mem_primIdems.2 hf) h

/-- **The primitive central idempotents sum to `1`.** -/
theorem sum_primIdems [FiniteDimensional ℚ V] : ∑ e ∈ primIdems A, e = 1 := by
  have hsZ : ∑ e ∈ primIdems A, e ∈ commonCenter A :=
    Subalgebra.sum_mem _ fun e he => (mem_primIdems.1 he).1
  have hsid : IsIdempotentElem (∑ e ∈ primIdems A, e) := by
    unfold IsIdempotentElem
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e he => mul_sum_primIdems (mem_primIdems.1 he)
  set s := ∑ e ∈ primIdems A, e with hs
  by_contra hne
  have h1 : (1 : Module.End ℚ V) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  obtain ⟨f, hf, hf1⟩ := exists_isPrimCentralIdem_mul_eq _ (1 - s) rfl
    (Subalgebra.sub_mem _ (Subalgebra.one_mem _) hsZ) hsid.one_sub h1
  have : f * (1 - s) = 0 := by rw [mul_sub, mul_one, mul_sum_primIdems hf, sub_self]
  exact hf.2.2.1 (hf1.symm.trans this)

/-- An idempotent acts as the identity on its range. -/
theorem IsPrimCentralIdem.apply_of_mem_range {e : Module.End ℚ V} (he : IsPrimCentralIdem A e)
    {v : V} (hv : v ∈ LinearMap.range e) : e v = v := by
  obtain ⟨u, rfl⟩ := hv
  rw [← mul_apply_eq_comp, he.2.1.eq]

/-- If `e f = 0`, the range of `f` lies in the kernel of `e`. -/
theorem range_le_ker_of_mul_eq_zero {e f : Module.End ℚ V} (h : e * f = 0) :
    LinearMap.range f ≤ LinearMap.ker e := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker, ← mul_apply_eq_comp, h, LinearMap.zero_apply]

/-- The ranges of distinct primitive central idempotents are distinct. -/
theorem IsPrimCentralIdem.eq_of_range_eq {e f : Module.End ℚ V} (he : IsPrimCentralIdem A e)
    (hf : IsPrimCentralIdem A f) (h : LinearMap.range e = LinearMap.range f) : e = f := by
  by_contra hne
  apply he.2.2.1
  ext v
  have h1 : e v ∈ LinearMap.ker e :=
    range_le_ker_of_mul_eq_zero (he.mul_eq_zero hf hne) (h ▸ LinearMap.mem_range_self e v)
  rw [LinearMap.mem_ker] at h1
  rw [← he.apply_of_mem_range (LinearMap.mem_range_self e v), h1]
  rfl

/-- The isotypic summands: ranges of the primitive central idempotents. -/
noncomputable def summands [FiniteDimensional ℚ V] (A : Subalgebra ℚ (Module.End ℚ V)) :
    Finset (Submodule ℚ V) :=
  (primIdems A).image LinearMap.range

/-- Membership in `summands`. -/
theorem mem_summands [FiniteDimensional ℚ V] {W : Submodule ℚ V} :
    W ∈ summands A ↔ ∃ e, IsPrimCentralIdem A e ∧ W = LinearMap.range e := by
  rw [summands, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, mem_primIdems.1 he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, mem_primIdems.2 he, rfl⟩

/-- The summands are nonzero. -/
theorem summands_ne_bot [FiniteDimensional ℚ V] {W : Submodule ℚ V} (hW : W ∈ summands A) :
    W ≠ ⊥ := by
  obtain ⟨e, he, rfl⟩ := mem_summands.1 hW
  intro h
  apply he.2.2.1
  ext v
  have : e v ∈ (⊥ : Submodule ℚ V) := h ▸ LinearMap.mem_range_self e v
  rw [Submodule.mem_bot] at this
  rw [this]
  rfl

/-- **The summands are independent.** -/
theorem disjoint_summands [FiniteDimensional ℚ V] {W : Submodule ℚ V} (hW : W ∈ summands A) :
    Disjoint W (⨆ W' ∈ (summands A).erase W, W') := by
  obtain ⟨e, he, rfl⟩ := mem_summands.1 hW
  have hle : (⨆ W' ∈ (summands A).erase (LinearMap.range e), W') ≤ LinearMap.ker e := by
    refine iSup₂_le fun W' hW' => ?_
    obtain ⟨hne, hW'⟩ := Finset.mem_erase.1 hW'
    obtain ⟨f, hf, rfl⟩ := mem_summands.1 hW'
    have hef : e ≠ f := fun h => hne (by rw [h])
    exact range_le_ker_of_mul_eq_zero (he.mul_eq_zero hf hef)
  refine Disjoint.mono_right hle ?_
  rw [Submodule.disjoint_def]
  intro v hv hv'
  rw [LinearMap.mem_ker] at hv'
  rw [← he.apply_of_mem_range hv, hv']

/-- **The summands span `V`.** -/
theorem iSup_summands [FiniteDimensional ℚ V] : (⨆ W ∈ summands A, W) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = ∑ e ∈ primIdems A, e v := by
    rw [← LinearMap.sum_apply, sum_primIdems, one_apply_eq_self]
  rw [hv]
  refine Submodule.sum_mem _ fun e he => ?_
  have hW : LinearMap.range e ∈ summands A := Finset.mem_image_of_mem _ he
  exact (le_biSup (fun W => W) hW) (LinearMap.mem_range_self e v)

/-- The summands are invariant under `A`. -/
theorem mapsTo_summands [FiniteDimensional ℚ V] {W : Submodule ℚ V} (hW : W ∈ summands A)
    {a : Module.End ℚ V} (ha : a ∈ A) {v : V} (hv : v ∈ W) : a v ∈ W := by
  obtain ⟨e, he, rfl⟩ := mem_summands.1 hW
  obtain ⟨u, rfl⟩ := hv
  refine ⟨a u, ?_⟩
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ((mem_commonCenter_iff A).1 he.1).2 a ha]

/-- The summands are invariant under every endomorphism commuting with `A`. -/
theorem mapsTo_summands_of_commute [FiniteDimensional ℚ V] {W : Submodule ℚ V}
    (hW : W ∈ summands A) {u : Module.End ℚ V} (hu : ∀ a ∈ A, u * a = a * u) {v : V}
    (hv : v ∈ W) : u v ∈ W := by
  obtain ⟨e, he, rfl⟩ := mem_summands.1 hW
  obtain ⟨x, rfl⟩ := hv
  refine ⟨u x, ?_⟩
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hu e ((mem_commonCenter_iff A).1 he.1).1]

/-- **Normalizing maps permute the summands.** -/
theorem map_mem_summands [FiniteDimensional ℚ V] {W : Submodule ℚ V} (hW : W ∈ summands A)
    {u u' : Module.End ℚ V} (huu' : u * u' = 1) (hu'u : u' * u = 1)
    (hA : ∀ a ∈ A, u * a * u' ∈ A) (hA' : ∀ a ∈ A, u' * a * u ∈ A) :
    W.map u ∈ summands A := by
  obtain ⟨e, he, rfl⟩ := mem_summands.1 hW
  have hconjZ : ∀ x ∈ commonCenter A, u * x * u' ∈ commonCenter A := by
    intro x hx
    refine (mem_commonCenter_iff A).2 ⟨hA x ((mem_commonCenter_iff A).1 hx).1, fun a ha => ?_⟩
    have h1 := ((mem_commonCenter_iff A).1 hx).2 (u' * a * u) (hA' a ha)
    calc a * (u * x * u') = u * (u' * a * u) * x * u' := by
          simp only [← mul_assoc, huu', one_mul]
      _ = u * x * (u' * a * u) * u' := by rw [mul_assoc u, h1, ← mul_assoc]
      _ = u * x * u' * a := by simp only [mul_assoc, huu', mul_one]
  have hconjZ' : ∀ x ∈ commonCenter A, u' * x * u ∈ commonCenter A := by
    intro x hx
    refine (mem_commonCenter_iff A).2 ⟨hA' x ((mem_commonCenter_iff A).1 hx).1, fun a ha => ?_⟩
    have h1 := ((mem_commonCenter_iff A).1 hx).2 (u * a * u') (hA a ha)
    calc a * (u' * x * u) = u' * (u * a * u') * x * u := by
          simp only [← mul_assoc, hu'u, one_mul]
      _ = u' * x * (u * a * u') * u := by rw [mul_assoc u', h1, ← mul_assoc]
      _ = u' * x * u * a := by simp only [mul_assoc, hu'u, mul_one]
  have hprim : IsPrimCentralIdem A (u * e * u') := by
    refine ⟨hconjZ e he.1, ?_, ?_, ?_⟩
    · unfold IsIdempotentElem
      calc u * e * u' * (u * e * u') = u * (e * (u' * u) * e) * u' := by
            simp only [mul_assoc]
        _ = u * e * u' := by rw [hu'u, mul_one, he.2.1.eq, mul_assoc]
    · intro h0
      apply he.2.2.1
      calc e = u' * (u * e * u') * u := by
            simp only [← mul_assoc, hu'u, one_mul]
            rw [mul_assoc, hu'u, mul_one]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    · intro f hfZ hf hfe
      have hf' : IsIdempotentElem (u' * f * u) := by
        unfold IsIdempotentElem
        calc u' * f * u * (u' * f * u) = u' * (f * (u * u') * f) * u := by simp only [mul_assoc]
          _ = u' * f * u := by rw [huu', mul_one, hf.eq, mul_assoc]
      have hfe' : u' * f * u * e = u' * f * u := by
        calc u' * f * u * e = u' * (f * (u * e * u')) * u := by
              simp only [mul_assoc, hu'u, mul_one]
          _ = u' * f * u := by rw [hfe, mul_assoc]
      have hback : ∀ y, u * (u' * y * u) * u' = y := fun y => by
        simp only [← mul_assoc, huu', one_mul]
        rw [mul_assoc, huu', mul_one]
      rcases he.2.2.2 _ (hconjZ' f hfZ) hf' hfe' with h | h
      · left
        rw [← hback f, h, mul_zero, zero_mul]
      · right
        rw [← hback f, h]
  have hsurj : LinearMap.range u' = ⊤ := by
    refine eq_top_iff.2 fun v _ => ⟨u v, ?_⟩
    rw [← mul_apply_eq_comp, hu'u, one_apply_eq_self]
  have hrange : (LinearMap.range e).map u = LinearMap.range (u * e * u') := by
    rw [Module.End.mul_eq_comp (u * e) u', LinearMap.range_comp_of_range_eq_top _ hsurj,
      Module.End.mul_eq_comp, LinearMap.range_comp]
  rw [hrange]
  exact mem_summands.2 ⟨_, hprim, rfl⟩

end Idempotents

/-! ## The image algebra on a summand -/

section Restriction

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The restriction to an invariant subspace `W` of a subalgebra `A` of endomorphisms. -/
def restrictAlg (A : Subalgebra ℚ (Module.End ℚ V)) (W : Submodule ℚ V)
    (hW : ∀ a ∈ A, ∀ v ∈ W, a v ∈ W) : A →ₐ[ℚ] Module.End ℚ W where
  toFun a := (a : Module.End ℚ V).restrict (hW a a.2)
  map_one' := by
    ext v
    simp [LinearMap.restrict_apply]
  map_mul' a b := by
    ext v
    simp [LinearMap.restrict_apply]
  map_zero' := by
    ext v
    simp [LinearMap.restrict_apply]
  map_add' a b := by
    ext v
    simp [LinearMap.restrict_apply]
  commutes' r := by
    ext v
    simp [LinearMap.restrict_apply, Algebra.algebraMap_eq_smul_one]

/-- The restricted algebra acts as the original one. -/
theorem restrictAlg_apply_coe (A : Subalgebra ℚ (Module.End ℚ V)) (W : Submodule ℚ V)
    (hW : ∀ a ∈ A, ∀ v ∈ W, a v ∈ W) (a : A) (v : W) :
    ((restrictAlg A W hW a v : W) : V) = (a : Module.End ℚ V) v :=
  rfl

/-- Two restrictions agree if and only if the endomorphisms agree on `W`. -/
theorem restrictAlg_eq_iff (A : Subalgebra ℚ (Module.End ℚ V)) (W : Submodule ℚ V)
    (hW : ∀ a ∈ A, ∀ v ∈ W, a v ∈ W) (a b : A) :
    restrictAlg A W hW a = restrictAlg A W hW b ↔
      ∀ v ∈ W, (a : Module.End ℚ V) v = (b : Module.End ℚ V) v := by
  constructor
  · intro h v hv
    have := congrArg (fun φ : Module.End ℚ W => ((φ ⟨v, hv⟩ : W) : V)) h
    simpa only [restrictAlg_apply_coe] using this
  · intro h
    ext v
    rw [restrictAlg_apply_coe, restrictAlg_apply_coe, h v v.2]

variable {A : Subalgebra ℚ (Module.End ℚ V)}

/-- **The image algebra on a summand is simple** (for a semisimple `A`). -/
theorem isSimpleRing_range_restrictAlg [IsSemisimpleRing A] {e : Module.End ℚ V}
    (he : IsPrimCentralIdem A e)
    (hW : ∀ a ∈ A, ∀ v ∈ LinearMap.range e, a v ∈ LinearMap.range e) :
    IsSimpleRing (restrictAlg A (LinearMap.range e) hW).range := by
  obtain ⟨heZ, hidem, hne, hprim⟩ := he
  have heA : e ∈ A := ((mem_commonCenter_iff A).1 heZ).1
  have hecomm : ∀ x ∈ A, x * e = e * x := ((mem_commonCenter_iff A).1 heZ).2
  have hev : ∀ v ∈ LinearMap.range e, e v = v := fun v hv =>
    IsPrimCentralIdem.apply_of_mem_range (A := A) ⟨heZ, hidem, hne, hprim⟩ hv
  have hzero : ∀ M : Module.End ℚ V, (∀ v ∈ LinearMap.range e, M v = 0) ↔ M * e = 0 := by
    intro M
    constructor
    · intro h
      ext y
      rw [mul_apply_eq_comp, LinearMap.zero_apply]
      exact h _ (LinearMap.mem_range_self e y)
    · intro h v hv
      rw [← hev v hv, ← mul_apply_eq_comp, h, LinearMap.zero_apply]
  set ρ := restrictAlg A (LinearMap.range e) hW with hρ
  let eA : A := ⟨e, heA⟩
  have hρe : ρ eA = 1 := by
    rw [← map_one ρ, restrictAlg_eq_iff]
    intro v hv
    rw [Subalgebra.coe_one, one_apply_eq_self]
    exact hev v hv
  have hss : IsSemisimpleRing ρ.range :=
    RingHom.isSemisimpleRing_of_surjective ρ.rangeRestrict.toRingHom ρ.rangeRestrict_surjective
  have hVne : ∃ v ∈ LinearMap.range e, v ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext y
    exact h _ (LinearMap.mem_range_self e y)
  have hnt : Nontrivial ρ.range := by
    refine nontrivial_of_ne 1 0 fun h => ?_
    obtain ⟨v, hv, hv0⟩ := hVne
    have h1 := congrArg (fun φ : ρ.range =>
      (((φ : Module.End ℚ (LinearMap.range e)) ⟨v, hv⟩ : LinearMap.range e) : V)) h
    simp only [OneMemClass.coe_one, ZeroMemClass.coe_zero, one_apply_eq_self,
      LinearMap.zero_apply] at h1
    exact hv0 h1
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J => ?_
  obtain ⟨c, hcJ, hcc, hxc⟩ :=
    Algorithm.Isotypic.exists_central_idempotent_of_isSemisimpleRing J
  obtain ⟨a, ha⟩ := (AlgHom.mem_range ρ).1 c.2
  let m : Module.End ℚ V := (a : Module.End ℚ V) * e
  have hmA : m ∈ A := A.mul_mem a.2 heA
  have hρa_comm : ∀ b : A, ((a : Module.End ℚ V) * b - b * a) * e = 0 := by
    intro b
    rw [← hzero]
    have h1 : ρ (a * b) = ρ (b * a) := by
      rw [map_mul, map_mul, ha]
      exact congrArg Subtype.val (hcc ⟨ρ b, AlgHom.mem_range_self ρ b⟩)
    rw [restrictAlg_eq_iff] at h1
    intro v hv
    rw [LinearMap.sub_apply, sub_eq_zero]
    exact h1 v hv
  have hmZ : m ∈ commonCenter A := by
    refine (mem_commonCenter_iff A).2 ⟨hmA, fun g hg => ?_⟩
    have h1 := hρa_comm ⟨g, hg⟩
    rw [sub_mul, sub_eq_zero] at h1
    change g * ((a : Module.End ℚ V) * e) = (a : Module.End ℚ V) * e * g
    rw [mul_assoc, ← hecomm g hg, ← mul_assoc, ← mul_assoc, h1]
  have hcidem : c * c = c := hxc c hcJ
  have hmidem : IsIdempotentElem m := by
    have h1 : ρ (a * a) = ρ a := by rw [map_mul, ha]; exact congrArg Subtype.val hcidem
    rw [restrictAlg_eq_iff] at h1
    have h2 : ((a : Module.End ℚ V) * a - a) * e = 0 := by
      rw [← hzero]
      intro v hv
      rw [LinearMap.sub_apply, sub_eq_zero]
      exact h1 v hv
    rw [sub_mul, sub_eq_zero] at h2
    unfold IsIdempotentElem
    change (a : Module.End ℚ V) * e * ((a : Module.End ℚ V) * e) = (a : Module.End ℚ V) * e
    rw [mul_assoc, ← mul_assoc e, ← hecomm _ a.2, mul_assoc, hidem.eq, ← mul_assoc, h2]
  have hme : m * e = m := by
    change (a : Module.End ℚ V) * e * e = (a : Module.End ℚ V) * e
    rw [mul_assoc, hidem.eq]
  have hρm : ∀ v ∈ LinearMap.range e, (a : Module.End ℚ V) v = m v := by
    intro v hv
    change (a : Module.End ℚ V) v = ((a : Module.End ℚ V) * e) v
    rw [mul_apply_eq_comp, hev v hv]
  rcases hprim m hmZ hmidem hme with h | h
  · left
    have hc0 : c = 0 := by
      apply Subtype.ext
      rw [← ha, ZeroMemClass.coe_zero, ← map_zero ρ, restrictAlg_eq_iff]
      intro v hv
      rw [hρm v hv, ZeroMemClass.coe_zero, LinearMap.zero_apply, h, LinearMap.zero_apply]
    rw [eq_bot_iff]
    intro x hx
    rw [TwoSidedIdeal.mem_bot, ← hxc x hx, hc0, mul_zero]
  · right
    have hc1 : c = 1 := by
      apply Subtype.ext
      rw [← ha, OneMemClass.coe_one, ← hρe, restrictAlg_eq_iff]
      intro v hv
      rw [hρm v hv, h]
    rw [← TwoSidedIdeal.one_mem_iff, ← hc1]
    exact hcJ

/-- **The image of a commutative semisimple algebra on a summand is a field.** -/
theorem isField_range_restrictAlg [IsSemisimpleRing A] {e : Module.End ℚ V}
    (he : IsPrimCentralIdem A e)
    (hW : ∀ a ∈ A, ∀ v ∈ LinearMap.range e, a v ∈ LinearMap.range e)
    (hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) :
    IsField (restrictAlg A (LinearMap.range e) hW).range := by
  have hs := isSimpleRing_range_restrictAlg he hW
  set R := (restrictAlg A (LinearMap.range e) hW).range
  have hRc : ∀ x y : R, x * y = y * x := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    apply Subtype.ext
    show restrictAlg A _ hW a * restrictAlg A _ hW b = restrictAlg A _ hW b * restrictAlg A _ hW a
    rw [← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext (hcomm _ a.2 _ b.2)
  have hf := IsSimpleRing.isField_center R
  let e : R ≃* Subring.center R :=
    { toFun := fun x => ⟨x, Subring.mem_center_iff.2 fun y => hRc y x⟩
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact MulEquiv.isField hf e

end Restriction

/-! ## Maschke: image algebras of finite groups are semisimple -/

section Maschke

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {G : Type*} [Group G]

/-- **Maschke.** The algebra generated by the image of a finite group is semisimple. -/
theorem isSemisimpleRing_adjoin_image [Finite G] (ρ : G →* Module.End ℚ V) (N : Subgroup G) :
    IsSemisimpleRing (Algebra.adjoin ℚ (ρ '' (N : Set G))) := by
  have : Fintype N := Fintype.ofFinite N
  let f : MonoidAlgebra ℚ N →ₐ[ℚ] Module.End ℚ V :=
    MonoidAlgebra.lift ℚ (Module.End ℚ V) N (ρ.comp N.subtype)
  have hf : ∀ n : N, f (MonoidAlgebra.of ℚ N n) = ρ n := fun n => by
    simp [f]
  have hrange : f.range = Algebra.adjoin ℚ (ρ '' (N : Set G)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change f x ∈ _
      induction x using MonoidAlgebra.induction_on with
      | of n =>
        rw [hf]
        exact Algebra.subset_adjoin ⟨n, n.2, rfl⟩
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx r
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨n, hn, rfl⟩
      exact ⟨MonoidAlgebra.of ℚ N ⟨n, hn⟩, hf ⟨n, hn⟩⟩
  let ψ : MonoidAlgebra ℚ N →ₐ[ℚ] Algebra.adjoin ℚ (ρ '' (N : Set G)) :=
    f.codRestrict _ fun x => hrange ▸ AlgHom.mem_range_self f x
  have hψ : Function.Surjective ψ := by
    rintro ⟨x, hx⟩
    rw [← hrange] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, Subtype.ext hy⟩
  exact RingHom.isSemisimpleRing_of_surjective ψ.toRingHom hψ

end Maschke

/-! ## Balanced sums or a large summand -/

section Dichotomy

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- Dimensions add up over an independent finite family. -/
theorem finrank_biSup_eq_sum (𝒮 : Finset (Submodule ℚ V))
    (hind : ∀ W ∈ 𝒮, Disjoint W (⨆ W' ∈ 𝒮.erase W, W')) :
    ∀ 𝒥 ⊆ 𝒮, finrank ℚ ↥(⨆ W ∈ 𝒥, W) = ∑ W ∈ 𝒥, finrank ℚ W := by
  intro 𝒥
  induction 𝒥 using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert W 𝒥 hW ih =>
    intro h𝒥
    rw [Finset.iSup_insert, Finset.sum_insert hW]
    have hW𝒮 : W ∈ 𝒮 := h𝒥 (Finset.mem_insert_self W 𝒥)
    have hsub : 𝒥 ⊆ 𝒮.erase W := fun x hx =>
      Finset.mem_erase.2 ⟨fun h => hW (h ▸ hx), h𝒥 (Finset.mem_insert_of_mem hx)⟩
    have hdisj : Disjoint W (⨆ W' ∈ 𝒥, W') :=
      (hind W hW𝒮).mono_right (biSup_mono fun x hx => hsub hx)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (⨆ W' ∈ 𝒥, W')
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
    rw [h1, ih (fun x hx => h𝒥 (Finset.mem_insert_of_mem hx))]

/-- Accumulating small weights until a third of the total is reached. -/
theorem exists_subset_sum_between {α : Type*} [DecidableEq α] (d : α → ℕ) (w : ℕ) :
    ∀ s : Finset α, (∀ a ∈ s, 3 * d a < w) → w ≤ 3 * ∑ a ∈ s, d a →
      ∃ t ⊆ s, w ≤ 3 * ∑ a ∈ t, d a ∧ 3 * ∑ a ∈ t, d a ≤ 2 * w := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ h
    refine ⟨∅, Finset.empty_subset _, h, ?_⟩
    simp only [Finset.sum_empty] at h ⊢
    omega
  | insert a s ha ih =>
    intro hsmall htot
    by_cases h : w ≤ 3 * ∑ x ∈ s, d x
    · obtain ⟨t, hts, ht⟩ := ih (fun x hx => hsmall x (Finset.mem_insert_of_mem hx)) h
      exact ⟨t, hts.trans (Finset.subset_insert a s), ht⟩
    · refine ⟨insert a s, subset_refl _, htot, ?_⟩
      rw [Finset.sum_insert ha]
      have := hsmall a (Finset.mem_insert_self a s)
      omega

/-- **Balanced sum or a large summand** (Lemma 14: "If all dimensions are at most `2w/3`, choose a
summand of dimension at least `w/3`, or accumulate summands of dimension below `w/3` until their
sum reaches `w/3`. […] Otherwise the unique summand of dimension `> 2w/3` […]"). -/
theorem balanced_or_large (𝒮 : Finset (Submodule ℚ V))
    (hind : ∀ W ∈ 𝒮, Disjoint W (⨆ W' ∈ 𝒮.erase W, W')) (htop : (⨆ W ∈ 𝒮, W) = ⊤) {w : ℕ}
    (hlt : 2 * w < 3 * finrank ℚ V) :
    (∃ 𝒥 ⊆ 𝒮, w ≤ 3 * finrank ℚ ↥(⨆ W ∈ 𝒥, W) ∧ 3 * finrank ℚ ↥(⨆ W ∈ 𝒥, W) ≤ 2 * w) ∨
      ∃ W ∈ 𝒮, 2 * w < 3 * finrank ℚ W := by
  by_cases hbig : ∃ W ∈ 𝒮, 2 * w < 3 * finrank ℚ W
  · exact Or.inr hbig
  left
  push Not at hbig
  by_cases hmid : ∃ W ∈ 𝒮, w ≤ 3 * finrank ℚ W
  · obtain ⟨W, hW, hwW⟩ := hmid
    refine ⟨{W}, Finset.singleton_subset_iff.2 hW, ?_⟩
    rw [Finset.iSup_singleton]
    exact ⟨hwW, hbig W hW⟩
  push Not at hmid
  have htot : finrank ℚ V = ∑ W ∈ 𝒮, finrank ℚ W := by
    rw [← finrank_biSup_eq_sum 𝒮 hind 𝒮 (subset_refl _), htop, finrank_top]
  obtain ⟨t, ht𝒮, ht⟩ := exists_subset_sum_between (fun W : Submodule ℚ V => finrank ℚ W) w 𝒮
    hmid (by rw [← htot]; omega)
  refine ⟨t, ht𝒮, ?_⟩
  rw [finrank_biSup_eq_sum 𝒮 hind t ht𝒮]
  exact ht

/-- **The large summand is unique.** -/
theorem eq_of_large (𝒮 : Finset (Submodule ℚ V))
    (hind : ∀ W ∈ 𝒮, Disjoint W (⨆ W' ∈ 𝒮.erase W, W')) {w : ℕ} (hw : finrank ℚ V ≤ w)
    {W W' : Submodule ℚ V} (hW : W ∈ 𝒮) (hW' : W' ∈ 𝒮) (h1 : 2 * w < 3 * finrank ℚ W)
    (h2 : 2 * w < 3 * finrank ℚ W') : W = W' := by
  by_contra hne
  have hdisj : Disjoint W W' :=
    (hind W hW).mono_right (le_biSup (fun x => x) (Finset.mem_erase.2 ⟨Ne.symm hne, hW'⟩))
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq W W'
  rw [hdisj.eq_bot, finrank_bot, add_zero] at h3
  have h4 := Submodule.finrank_le (W ⊔ W')
  omega

/-- The number of summands is at most the dimension. -/
theorem card_le_finrank (𝒮 : Finset (Submodule ℚ V))
    (hind : ∀ W ∈ 𝒮, Disjoint W (⨆ W' ∈ 𝒮.erase W, W')) (htop : (⨆ W ∈ 𝒮, W) = ⊤)
    (hne : ∀ W ∈ 𝒮, W ≠ ⊥) : 𝒮.card ≤ finrank ℚ V := by
  have htot : finrank ℚ V = ∑ W ∈ 𝒮, finrank ℚ W := by
    rw [← finrank_biSup_eq_sum 𝒮 hind 𝒮 (subset_refl _), htop, finrank_top]
  rw [htot]
  have h := Finset.card_nsmul_le_sum 𝒮 (fun W : Submodule ℚ V => finrank ℚ W) 1 fun W hW =>
    Nat.one_le_iff_ne_zero.2 fun h0 => hne W hW (Submodule.finrank_eq_zero.1 h0)
  simpa using h

end Dichotomy

/-! ## Algebras generated by images -/

section Adjoin

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Conjugation by `ρ g` preserves the algebra generated by the image of a normal subgroup. -/
theorem conj_mem_adjoin_image (ρ : G →* Module.End ℚ V) (N : Subgroup G) [N.Normal] (g : G)
    {a : Module.End ℚ V} (ha : a ∈ Algebra.adjoin ℚ (ρ '' (N : Set G))) :
    ρ g * a * ρ g⁻¹ ∈ Algebra.adjoin ℚ (ρ '' (N : Set G)) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    refine Algebra.subset_adjoin ⟨g * n * g⁻¹, (inferInstance : N.Normal).conj_mem n hn g, ?_⟩
    rw [map_mul, map_mul]
  | algebraMap r =>
    rw [← Algebra.commutes, mul_assoc, map_mul_map_inv, mul_one]
    exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    have h : ρ g * (x * y) * ρ g⁻¹ = (ρ g * x * ρ g⁻¹) * (ρ g * y * ρ g⁻¹) := by
      calc ρ g * (x * y) * ρ g⁻¹ = ρ g * x * 1 * y * ρ g⁻¹ := by simp only [mul_one, mul_assoc]
        _ = ρ g * x * (ρ g⁻¹ * ρ g) * y * ρ g⁻¹ := by rw [map_inv_mul_map]
        _ = _ := by simp only [mul_assoc]
    rw [h]
    exact Subalgebra.mul_mem _ hx hy

/-- An endomorphism commuting with a set commutes with the algebra it generates. -/
theorem commute_of_mem_adjoin {X : Set (Module.End ℚ V)} {u : Module.End ℚ V}
    (hu : ∀ x ∈ X, u * x = x * u) {a : Module.End ℚ V} (ha : a ∈ Algebra.adjoin ℚ X) :
    u * a = a * u := by
  have hle : Algebra.adjoin ℚ X ≤ Subalgebra.centralizer ℚ {u} := by
    refine Algebra.adjoin_le fun x hx => ?_
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact hu x hx
  exact (Subalgebra.mem_centralizer_iff ℚ).1 (hle ha) u rfl

/-- The algebra generated by pairwise commuting endomorphisms is commutative. -/
theorem adjoin_comm {X : Set (Module.End ℚ V)} (hX : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x)
    {a b : Module.End ℚ V} (ha : a ∈ Algebra.adjoin ℚ X) (hb : b ∈ Algebra.adjoin ℚ X) :
    a * b = b * a := by
  have h1 : ∀ x ∈ X, x * b = b * x := fun x hx => commute_of_mem_adjoin (hX x hx) hb
  exact (commute_of_mem_adjoin (fun x hx => (h1 x hx).symm) ha).symm

/-- Endomorphisms preserving `W` generate an algebra preserving `W`. -/
theorem mapsTo_of_mem_adjoin {X : Set (Module.End ℚ V)} {W : Submodule ℚ V}
    (hX : ∀ x ∈ X, ∀ v ∈ W, x v ∈ W) {a : Module.End ℚ V} (ha : a ∈ Algebra.adjoin ℚ X) :
    ∀ v ∈ W, a v ∈ W := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hX x hx
  | algebraMap r =>
    intro v hv
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
    exact W.smul_mem r hv
  | add x y _ _ hx hy =>
    intro v hv
    rw [LinearMap.add_apply]
    exact W.add_mem (hx v hv) (hy v hv)
  | mul x y _ _ hx hy =>
    intro v hv
    rw [mul_apply_eq_comp]
    exact hx _ (hy v hv)

/-- The restricted generators generate the restricted algebra. -/
theorem adjoin_restrictRep_image (ρ : G →* Module.End ℚ V) (N : Subgroup G) (W : Submodule ℚ V)
    (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W)
    (hWA : ∀ a ∈ Algebra.adjoin ℚ (ρ '' (N : Set G)), ∀ v ∈ W, a v ∈ W) :
    Algebra.adjoin ℚ ((restrictRep ρ W hW) '' (N : Set G)) =
      (restrictAlg (Algebra.adjoin ℚ (ρ '' (N : Set G))) W hWA).range := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨⟨ρ n, Algebra.subset_adjoin ⟨n, hn, rfl⟩⟩, LinearMap.ext fun v => rfl⟩
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    change restrictAlg _ W hWA ⟨a, ha⟩ ∈ _
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨n, hn, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨n, hn, LinearMap.ext fun v => rfl⟩
    | algebraMap r =>
      have : (⟨algebraMap ℚ (Module.End ℚ V) r, Subalgebra.algebraMap_mem _ r⟩ :
          Algebra.adjoin ℚ (ρ '' (N : Set G))) = algebraMap ℚ _ r := rfl
      rw [this, AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ r
    | add x y hx' hy' hx hy =>
      have : (⟨x + y, Subalgebra.add_mem _ hx' hy'⟩ : Algebra.adjoin ℚ (ρ '' (N : Set G))) =
          ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
      rw [this, map_add]
      exact Subalgebra.add_mem _ hx hy
    | mul x y hx' hy' hx hy =>
      have : (⟨x * y, Subalgebra.mul_mem _ hx' hy'⟩ : Algebra.adjoin ℚ (ρ '' (N : Set G))) =
          ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
      rw [this, map_mul]
      exact Subalgebra.mul_mem _ hx hy

end Adjoin

/-! ## Fields of endomorphisms under restriction -/

section RestrictField

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

omit [FiniteDimensional ℚ V] in
/-- A field of endomorphisms restricts injectively to a nonzero invariant subspace, so its image
is a field ("The scalar field restricts injectively since its homomorphism on the nonzero summand
is unital"). -/
theorem isField_range_restrictAlg_of_isField (L : Subalgebra ℚ (Module.End ℚ V)) (hL : IsField L)
    (W : Submodule ℚ V) (hW : ∀ a ∈ L, ∀ v ∈ W, a v ∈ W) (hW0 : W ≠ ⊥) :
    IsField (restrictAlg L W hW).range := by
  have hinj : Function.Injective (restrictAlg L W hW) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨y, hy⟩ := hL.mul_inv_cancel hx0
    apply hW0
    rw [eq_bot_iff]
    intro v hv
    have h0 : (x : Module.End ℚ V) v = 0 := by
      have := congrArg (fun φ : Module.End ℚ W => ((φ ⟨v, hv⟩ : W) : V)) hx
      simpa only [restrictAlg_apply_coe, map_zero, LinearMap.zero_apply,
        ZeroMemClass.coe_zero] using this
    have hyx : y * x = 1 := (hL.mul_comm y x).trans hy
    have h1 := congrArg (fun z : L => (z : Module.End ℚ V) v) hyx
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one, mul_apply_eq_comp,
      one_apply_eq_self] at h1
    rw [Submodule.mem_bot, ← h1, h0, map_zero]
  exact MulEquiv.isField hL (AlgEquiv.ofInjective _ hinj).symm.toMulEquiv

/-- **The field invariant passes to an invariant subspace** on which a field containing the kernel
images acts. -/
theorem isField_kernelAlgebra_restrictRep {G : Type*} [Group G] (ρ : G →* Module.End ℚ V) {m : ℕ}
    (σ : G →* Equiv.Perm (Fin m)) (L : Subalgebra ℚ (Module.End ℚ V)) (hL : IsField L)
    (hσL : ∀ g ∈ σ.ker, ρ g ∈ L) (W : Submodule ℚ V) (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W)
    (hWL : ∀ a ∈ L, ∀ v ∈ W, a v ∈ W) (hW0 : W ≠ ⊥) :
    IsField (kernelAlgebra (restrictRep ρ W hW) σ) := by
  refine isField_of_le ?_ (isField_range_restrictAlg_of_isField L hL W hWL hW0)
  refine Algebra.adjoin_le ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨⟨ρ g, hσL g hg⟩, LinearMap.ext fun v => rfl⟩

end RestrictField

/-! ## Finite groups of units in a field of endomorphisms -/

section Units

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- A finite group of units lying in a field `L` of endomorphisms has at most `2 [L : ℚ]²`
elements (the cyclotomic bound `k ≤ 2 φ(k)²`, as in Lemma 12). -/
theorem card_le_two_mul_finrank_sq_of_isField (L : Subalgebra ℚ (Module.End ℚ V))
    (hL : IsField L) (C : Subgroup (Module.End ℚ V)ˣ) [Finite C]
    (hC : ∀ c ∈ C, (c : Module.End ℚ V) ∈ L) : Nat.card C ≤ 2 * finrank ℚ L ^ 2 := by
  have hfd : FiniteDimensional ℚ L := inferInstance
  let ι : Lˣ →* (Module.End ℚ V)ˣ := Units.map L.val.toMonoidHom
  have hι : Function.Injective ι :=
    Units.map_injective (f := L.val.toMonoidHom) Subtype.val_injective
  let C' : Subgroup Lˣ := C.comap ι
  have hCC' : C'.map ι = C := by
    rw [Subgroup.map_comap_eq]
    refine inf_eq_right.2 fun c hc => ?_
    exact ⟨⟨⟨c, hC c hc⟩, ⟨(c⁻¹ : (Module.End ℚ V)ˣ), hC _ (C.inv_mem hc)⟩,
      Subtype.ext c.mul_inv, Subtype.ext c.inv_mul⟩, Units.ext rfl⟩
  have hcard : Nat.card C = Nat.card C' := by
    rw [← Subgroup.card_map_of_injective hι, hCC']
  have : Finite C' := Nat.finite_of_card_ne_zero (by rw [← hcard]; exact Nat.card_pos.ne')
  let _ : Field L := hL.toField
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hfd' : FiniteDimensional ℚ L := by convert hfd; exact Subsingleton.elim _ _
  rw [hcard]
  convert card_le_two_mul_finrank_sq C' using 3
  congr 1
  exact Subsingleton.elim _ _

end Units

/-! ## Generating sets and centralizers -/

section Generators

/-- **A finite group is generated by at most `log₂ |D|` elements** ("a generating tuple has length
at most `log₂ |D|` by successive strict enlargements"). -/
theorem exists_closure_eq_top_two_pow_le (D : Type*) [Group D] [Finite D] :
    ∃ s : Finset D, Subgroup.closure (s : Set D) = ⊤ ∧ 2 ^ s.card ≤ Nat.card D := by
  classical
  have key : ∀ n : ℕ, ∀ H : Subgroup D, Nat.card D - Nat.card H = n →
      ∃ s : Finset D, H ⊔ Subgroup.closure (s : Set D) = ⊤ ∧
        2 ^ s.card * Nat.card H ≤ Nat.card D := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro H hn
      by_cases hH : H = ⊤
      · refine ⟨∅, by rw [hH, top_sup_eq], ?_⟩
        rw [Finset.card_empty, pow_zero, one_mul, hH, Subgroup.card_top]
      · obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
          by_contra h
          push Not at h
          exact hH (eq_top_iff.2 fun g _ => h g)
        set H' := H ⊔ Subgroup.closure {g} with hH'
        have hle : H ≤ H' := le_sup_left
        have hgH' : g ∈ H' := Subgroup.mem_sup_right (Subgroup.subset_closure rfl)
        have hlt : Nat.card H < Nat.card H' := by
          by_contra h
          push Not at h
          exact hg ((Subgroup.eq_of_le_of_card_ge hle h) ▸ hgH')
        have h2 : 2 * Nat.card H ≤ Nat.card H' := by
          obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hle
          rw [hk] at hlt ⊢
          have hk2 : 2 ≤ k := by
            by_contra hk2
            push Not at hk2
            have : Nat.card H * k ≤ Nat.card H * 1 := Nat.mul_le_mul_left _ (by omega)
            omega
          calc 2 * Nat.card H = Nat.card H * 2 := mul_comm _ _
            _ ≤ Nat.card H * k := Nat.mul_le_mul_left _ hk2
        have hH'D : Nat.card H' ≤ Nat.card D := Subgroup.card_le_card_group H'
        obtain ⟨s', hs', hcard⟩ := ih (Nat.card D - Nat.card H') (by omega) H' rfl
        refine ⟨insert g s', ?_, ?_⟩
        · rw [eq_top_iff, ← hs']
          refine sup_le (sup_le le_sup_left (le_sup_of_le_right (Subgroup.closure_mono ?_)))
            (le_sup_of_le_right (Subgroup.closure_mono ?_))
          · intro x hx
            rw [Set.mem_singleton_iff] at hx
            rw [hx, Finset.coe_insert]
            exact Set.mem_insert g _
          · rw [Finset.coe_insert]
            exact Set.subset_insert g _
        · calc 2 ^ (insert g s').card * Nat.card H ≤ 2 ^ (s'.card + 1) * Nat.card H :=
                Nat.mul_le_mul_right _
                  (Nat.pow_le_pow_right (by norm_num) (Finset.card_insert_le g s'))
            _ = 2 ^ s'.card * (2 * Nat.card H) := by ring
            _ ≤ 2 ^ s'.card * Nat.card H' := Nat.mul_le_mul_left _ h2
            _ ≤ Nat.card D := hcard
  obtain ⟨s, hs, hcard⟩ := key _ ⊥ rfl
  refine ⟨s, ?_, ?_⟩
  · rwa [bot_sup_eq] at hs
  · simpa using hcard

/-- The index of a finite intersection is at most the product of the indices. -/
theorem index_biInf_le {G ι : Type*} [Group G] [DecidableEq ι] (f : ι → Subgroup G) (B : ℕ) :
    ∀ s : Finset ι, (∀ i ∈ s, (f i).index ≤ B) → (⨅ i ∈ s, f i).index ≤ B ^ s.card := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert i s hi ih =>
    intro hf
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hi, pow_succ]
    calc (f i ⊓ ⨅ j ∈ s, f j).index ≤ (f i).index * (⨅ j ∈ s, f j).index :=
          Subgroup.index_inf_le
      _ ≤ B * B ^ s.card :=
          Nat.mul_le_mul (hf i (Finset.mem_insert_self i s))
            (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
      _ = B ^ s.card * B := mul_comm _ _

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **Centralizing a finite normalized group of units `D` costs index at most `|D|^k` with
`2^k ≤ |D|`** (Lemma 14, Case `J = B`: "a generating tuple has length at most `log₂ |D|` by
successive strict enlargements, so its orbit gives `log₂ [P₁ : P₂] ≤ (log₂ |D|)²`"). -/
theorem index_centralizerOf_le_pow [Finite G] (ρ : G →* Module.End ℚ V)
    (D : Subgroup (Module.End ℚ V)ˣ) [Finite D]
    (hD : ∀ g, ∀ d ∈ D, ρ g * (d : Module.End ℚ V) * ρ g⁻¹ ∈
      ((↑) : (Module.End ℚ V)ˣ → Module.End ℚ V) '' (D : Set (Module.End ℚ V)ˣ)) :
    ∃ k, 2 ^ k ≤ Nat.card D ∧
      (centralizerOf ρ (((↑) : (Module.End ℚ V)ˣ → Module.End ℚ V) ''
        (D : Set (Module.End ℚ V)ˣ))).index ≤ Nat.card D ^ k := by
  classical
  obtain ⟨s, hs, hcard⟩ := exists_closure_eq_top_two_pow_le D
  have : Fintype D := Fintype.ofFinite D
  let Y : Finset (Module.End ℚ V) :=
    Finset.univ.image fun d : D => ((d : (Module.End ℚ V)ˣ) : Module.End ℚ V)
  have hY : Y.card ≤ Nat.card D := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_image_le
  let f : D → Subgroup G := fun d => centralizerOf ρ {((d : (Module.End ℚ V)ˣ) : Module.End ℚ V)}
  have hf : ∀ d ∈ s, (f d).index ≤ Nat.card D := by
    intro d _
    refine (index_centralizerOf_singleton_le ρ _ Y fun g => ?_).trans hY
    obtain ⟨d', hd', hdd'⟩ := hD g d d.2
    rw [← hdd']
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨d', hd'⟩ : D))
  have hle : (⨅ d ∈ s, f d) ≤ centralizerOf ρ (((↑) : (Module.End ℚ V)ˣ → Module.End ℚ V) ''
      (D : Set (Module.End ℚ V)ˣ)) := by
    intro g hg
    rw [mem_centralizerOf]
    rintro _ ⟨d, hd, rfl⟩
    let U : (Module.End ℚ V)ˣ := ρ.toHomUnits g
    have hgen : (s.image (fun x : D => (x : (Module.End ℚ V)ˣ)) : Set (Module.End ℚ V)ˣ) ⊆
        Subgroup.centralizer {U} := by
      intro x hx
      rw [Finset.coe_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      apply Units.ext
      have := (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg y) hy)
      rw [mem_centralizerOf] at this
      exact this _ rfl
    have hDle : D ≤ Subgroup.centralizer {U} := by
      have h1 := Subgroup.closure_le (K := Subgroup.centralizer {U}) |>.2 hgen
      have h2 : Subgroup.closure ((s.image (fun x : D => (x : (Module.End ℚ V)ˣ)) :
          Set (Module.End ℚ V)ˣ)) = D := by
        rw [Finset.coe_image]
        change Subgroup.closure (D.subtype '' (s : Set D)) = D
        rw [← MonoidHom.map_closure, hs, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      rw [h2] at h1
      exact h1
    have := Subgroup.mem_centralizer_iff.1 (hDle hd) U rfl
    exact congrArg Units.val this
  have hpos : (⨅ d ∈ s, f d).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  refine ⟨s.card, hcard, ?_⟩
  calc (centralizerOf ρ _).index ≤ (⨅ d ∈ s, f d).index :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) (Subgroup.index_dvd_of_le hle)
    _ ≤ Nat.card D ^ s.card := index_biInf_le f (Nat.card D) s hf

end Generators

/-! ## Lemma 12 for a group acting with a kernel -/

section Lemma12

/-- **Lemma 12, second part, for a group acting with a kernel.** Let `C` be a constant for
Jordan's theorem in the form `JordanSectionBound C` (from [Col07]). Let `G` act on symbols through
`σ` and on `V` through `ρ`, with `ρ(ker σ)` inside a field `L` of endomorphisms, and let `α` be an
action of `G` on a central simple `K`-algebra `J` of degree `r` (`K ↪ ℂ`) trivial on
`ker σ ∩ ker ρ`. Then `[G : ker α] ≤ (2r)^{Cr} · 2 [L : ℚ]² · 2^m`. The paper applies Lemma 12 to
the paired image, where `ker σ ∩ ker ρ = 1`; here this is achieved by passing to the image of
`(σ, ρ)` in `Sym(m) × GL(V)`. The abelian section is bounded by `card_quotient_le_two_pow`
(`|U/V| ≤ |ker σ| · 2^m`, proved in `ShortestVectorLIP.Groups.AbelianQuotientBound`), the weak
form of (22) that suffices here; the paper's `3^{m/3}` from [KP89] (proved, `kovacsPraeger`) is not
needed. -/
theorem lemma12_index_le {C : ℕ} (hC : JordanSectionBound.{u} C)
    {V : Type u} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {G : Type w} [Group G] [Finite G] (ρ : G →* Module.End ℚ V) {m : ℕ}
    (σ : G →* Equiv.Perm (Fin m)) (L : Subalgebra ℚ (Module.End ℚ V)) (hL : IsField L)
    (hσL : ∀ g ∈ σ.ker, ρ g ∈ L) {K : Type u} [Field K] (ι : K →+* ℂ) {J : Type u} [Ring J]
    [Algebra K J] [Algebra.IsCentral K J] [IsSimpleRing J] [FiniteDimensional K J] {r : ℕ}
    (hr : Module.finrank K J = r ^ 2) (α : G →* (J ≃ₐ[K] J))
    (hα : ∀ g, σ g = 1 → ρ g = 1 → α g = 1) :
    α.ker.index ≤ (2 * r) ^ (C * r) * (2 * finrank ℚ L ^ 2 * 2 ^ m) := by
  let φ : G →* Equiv.Perm (Fin m) × (Module.End ℚ V)ˣ := σ.prod ρ.toHomUnits
  let Q := φ.range
  have : Finite Q := Finite.of_surjective _ φ.rangeRestrict_surjective
  let φ' : G →* Q := φ.rangeRestrict
  have hφ' : Function.Surjective φ' := φ.rangeRestrict_surjective
  have hker : φ'.ker ≤ α.ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    have h1 : φ g = 1 := congrArg Subtype.val hg
    have hσ : σ g = 1 := congrArg Prod.fst h1
    have hρ : ρ g = 1 := congrArg (fun p => (p.2 : Module.End ℚ V)) h1
    exact hα g hσ hρ
  let α' : Q →* (J ≃ₐ[K] J) :=
    φ'.liftOfRightInverse (Function.surjInv hφ') (Function.rightInverse_surjInv hφ') ⟨α, hker⟩
  have hα' : ∀ g, α' (φ' g) = α g := fun g =>
    φ'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hφ') ⟨α, hker⟩ g
  have hindex : α.ker.index = α'.ker.index := by
    have : α.ker = α'.ker.comap φ' := by
      ext g
      rw [Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.mem_ker, hα']
    rw [this, Subgroup.index_comap_of_surjective _ hφ']
  obtain ⟨U, V', _, hV', hU, hidx⟩ := hC ι hr α'
  let σQ : Q →* Equiv.Perm (Fin m) := (MonoidHom.fst _ _).comp Q.subtype
  have hquot := card_quotient_le_two_pow (σQ.comp U.subtype) V' hV'
  -- the kernel of the permutation action on `U` embeds into the units of `L`
  set Kq := (σQ.comp U.subtype).ker with hKq
  let ψ : Kq →* (Module.End ℚ V)ˣ :=
    (MonoidHom.snd _ _).comp (Q.subtype.comp (U.subtype.comp Kq.subtype))
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have h1 : (σQ.comp U.subtype) x = 1 := x.2
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext h1 hx
  have hψL : ∀ c ∈ ψ.range, (c : Module.End ℚ V) ∈ L := by
    rintro _ ⟨x, rfl⟩
    have hxQ := (((x : U) : Q)).2
    obtain ⟨g, hg⟩ := hxQ
    have h1 : (σQ.comp U.subtype) x = 1 := x.2
    have hσg : σ g = 1 := by
      have := congrArg Prod.fst hg
      exact this.trans h1
    have hρg : (ρ.toHomUnits g : Module.End ℚ V) = (ψ x : Module.End ℚ V) :=
      congrArg (fun p => (p.2 : Module.End ℚ V)) hg
    rw [← hρg]
    exact hσL g hσg
  have : Finite ψ.range := Finite.of_surjective _ ψ.rangeRestrict_surjective
  have hKcard : Nat.card Kq ≤ 2 * finrank ℚ L ^ 2 := by
    rw [Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv]
    exact card_le_two_mul_finrank_sq_of_isField L hL ψ.range hψL
  have hUV : Nat.card (U ⧸ V') ≤ 2 * finrank ℚ L ^ 2 * 2 ^ m :=
    hquot.trans (Nat.mul_le_mul_right _ hKcard)
  rw [hindex, hidx]
  exact Nat.mul_le_mul hU hUV

end Lemma12

/-! ## Lemma 13 in the homogeneous case -/

section Lemma13

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- **Lemma 13 with the bounds of Lemma 14, Case `J = B`.** For a simple `A ≤ End_ℚ(V)` with
center `K`, a subgroup `N ≤ Aˣ` generating `A`, and a finite `D ≤ Aˣ` whose commutators with `N`
lie in `K`: `|D| ≤ (dim_K A) |μ(K)| ≤ 2 (dim V)⁴`. -/
theorem card_le_of_scalarCommutators (A : Subalgebra ℚ (Module.End ℚ V)) [IsSimpleRing A]
    (N D : Subgroup Aˣ) [Finite D]
    (hN : Algebra.adjoin ℚ ((fun u : Aˣ => ((u : A) : Module.End ℚ V)) '' (N : Set Aˣ)) = A)
    (hcomm : ∀ g ∈ N, ∀ v ∈ D,
      (((g * v * g⁻¹ * v⁻¹ : Aˣ) : A) : Module.End ℚ V) ∈ commonCenter A) :
    Nat.card D ≤ 2 * finrank ℚ V ^ 4 := by
  have hnt : Nontrivial V := nontrivial_of_isSimpleRing_subalgebra A
  set S : Set A := (fun u : Aˣ => (u : A)) '' (N : Set Aˣ) with hS
  have hSQ : Algebra.adjoin ℚ S = ⊤ := by
    apply Subalgebra.map_injective (f := A.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, hS, Set.image_image]
    exact hN
  have hsub : ∀ x, x ∈ Algebra.adjoin ℚ S → x ∈ Algebra.adjoin (commonCenter A) S := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin hy
    | algebraMap r =>
      have h1 : algebraMap ℚ A r = algebraMap (commonCenter A) A
          ⟨algebraMap ℚ (Module.End ℚ V) r, Subalgebra.algebraMap_mem _ r⟩ := Subtype.ext rfl
      rw [h1]
      exact Subalgebra.algebraMap_mem _ _
    | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
    | mul y z _ _ hy hz => exact Subalgebra.mul_mem _ hy hz
  have hSK : Algebra.adjoin (commonCenter A) S = ⊤ :=
    eq_top_iff.2 fun x _ => hsub x (hSQ ▸ Algebra.mem_top)
  have hcommK : ∀ g ∈ N, ∀ v ∈ D,
      (g * v * g⁻¹ * v⁻¹ : Aˣ) ∈ scalarUnits (commonCenter A) A := by
    intro g hg v hv
    exact ⟨⟨_, hcomm g hg v hv⟩, Subtype.ext rfl⟩
  have h1 := card_le_finrank_mul_card_scalar N D hSK hcommK
  -- `dim_K A ≤ dim_ℚ A ≤ (dim V)²`
  have h2 : finrank (commonCenter A) A ≤ finrank ℚ V ^ 2 := by
    have hA := finrank_left_eq_finrank_mul A
    have hApos : 0 < finrank ℚ A := Module.finrank_pos
    have hdvd : finrank (commonCenter A) A ∣ finrank ℚ A := Dvd.intro_left _ hA.symm
    have hAle : finrank ℚ A ≤ finrank ℚ V ^ 2 := by
      have h := Submodule.finrank_le (Subalgebra.toSubmodule A)
      rw [Subalgebra.finrank_toSubmodule, Module.finrank_linearMap, ← sq] at h
      exact h
    exact (Nat.le_of_dvd hApos hdvd).trans hAle
  -- the scalar part is a finite group of units of the field `K`
  have h3 : Nat.card ((scalarUnits (commonCenter A) A).subgroupOf D) ≤ 2 * finrank ℚ V ^ 2 := by
    set Hs := (scalarUnits (commonCenter A) A).subgroupOf D
    let f : D →* (Module.End ℚ V)ˣ := (Units.map A.val.toMonoidHom).comp D.subtype
    have hf : Function.Injective f :=
      (Units.map_injective (f := A.val.toMonoidHom) Subtype.val_injective).comp
        Subtype.val_injective
    have : Finite (Hs.map f) := Finite.of_surjective _ (Hs.equivMapOfInjective f hf).surjective
    have hC : ∀ c ∈ Hs.map f, (c : Module.End ℚ V) ∈ commonCenter A := by
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨k, hk⟩ := mem_scalarUnits.1 (Subgroup.mem_subgroupOf.1 hh)
      have : (f h : Module.End ℚ V) = ((h : Aˣ) : A) := rfl
      rw [this, hk]
      exact k.2
    have hcard := card_le_two_mul_finrank_sq_of_isField (commonCenter A)
      (isField_commonCenter A) (Hs.map f) hC
    rw [Subgroup.card_map_of_injective hf] at hcard
    exact hcard.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
      (finrank_le_of_isField (commonCenter A) (isField_commonCenter A)) 2))
  calc Nat.card D
      ≤ finrank (commonCenter A) A * Nat.card ((scalarUnits (commonCenter A) A).subgroupOf D) := h1
    _ ≤ finrank ℚ V ^ 2 * (2 * finrank ℚ V ^ 2) := Nat.mul_le_mul h2 h3
    _ = 2 * finrank ℚ V ^ 4 := by ring

end Lemma13

/-! ## The commutator inclusion of (24) -/

/-- Permutations supported on complementary sets commute ("the commutator inclusion follows from
the disjoint supports of `σ(N₁)` and `σ(N₂)`"). -/
theorem perm_commute_of_disjoint {m : ℕ} (s : Finset (Fin m)) (a b : Equiv.Perm (Fin m))
    (ha : ∀ i ∈ s, a i = i) (hb : ∀ i ∉ s, b i = i) (hsa : ∀ i, a i ∈ s ↔ i ∈ s)
    (hsb : ∀ i, b i ∈ s ↔ i ∈ s) : a * b = b * a := by
  ext i
  simp only [Equiv.Perm.mul_apply]
  by_cases hi : i ∈ s
  · rw [ha _ ((hsb i).2 hi), ha i hi]
  · rw [hb i hi, hb _ (fun h => hi ((hsa i).1 h))]

/-- **(24): `[N₁, N₂] ⊆ ker σ`.** -/
theorem commutator_mem_ker {G : Type*} [Group G] {m : ℕ} (σ : G →* Equiv.Perm (Fin m))
    (s : Finset (Fin m)) (hs : ∀ g, ∀ i, σ g i ∈ s ↔ i ∈ s)
    (hsc : ∀ g, ∀ i, σ g i ∈ sᶜ ↔ i ∈ sᶜ) {n p : G} (hn : n ∈ (permOn σ s hs).ker)
    (hp : p ∈ (permOn σ sᶜ hsc).ker) : n * p * n⁻¹ * p⁻¹ ∈ σ.ker := by
  rw [mem_ker_permOn] at hn hp
  have hc : σ n * σ p = σ p * σ n :=
    perm_commute_of_disjoint s (σ n) (σ p) hn
      (fun i hi => hp i (Finset.mem_compl.2 hi)) (hs n) (hs p)
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, hc]
  group

/-! ## Arithmetic of the index bounds -/

section Arith

/-- `⌈log₂(2w)⌉ ≥ 1` for `w ≥ 1`. -/
theorem one_le_clog {w : ℕ} (hw : 1 ≤ w) : 1 ≤ Nat.clog 2 (2 * w) :=
  Nat.clog_pos (by norm_num) (by omega)

/-- `2w ≤ 2^{⌈log₂(2w)⌉}`. -/
theorem two_mul_le_two_pow_clog (w : ℕ) : 2 * w ≤ 2 ^ Nat.clog 2 (2 * w) :=
  Nat.le_pow_clog (by norm_num) _

/-- **The index bound of the homogeneous case.** With `ℓ = ⌈log₂(2w)⌉`:
`a ≤ w ≤ 2^ℓ` (centralizing `K`), `(2r)^{Cr} ≤ 2^{C ℓ ⌊√w⌋}` (Lemma 12 with `r ≤ √w`),
`2w² ≤ 2^{2ℓ}`, `3^{m/3} ≤ 2^m`, and `(2w⁴)^k ≤ 2^{16 ℓ²}` for `2^k ≤ 2w⁴` (centralizing `D`). -/
theorem halving_bound_homogeneous {m w r C a k : ℕ} (hw : 1 ≤ w) (hr : r ^ 2 ≤ w) (ha : a ≤ w)
    (hk : 2 ^ k ≤ 2 * w ^ 4) :
    a * ((2 * r) ^ (C * r) * (2 * w ^ 2 * 2 ^ m)) * (2 * w ^ 4) ^ k ≤
      2 ^ ((C + 19) * halvingL m w) := by
  set ℓ := Nat.clog 2 (2 * w) with hℓ
  have h2w : 2 * w ≤ 2 ^ ℓ := two_mul_le_two_pow_clog w
  have hℓ1 : 1 ≤ ℓ := one_le_clog hw
  have hℓℓ : ℓ ≤ ℓ ^ 2 := Nat.le_self_pow two_ne_zero ℓ
  have hwℓ : w ≤ 2 ^ ℓ := by omega
  have hrs : r ≤ Nat.sqrt w := Nat.le_sqrt'.2 hr
  have hrw : r ≤ w := le_trans (Nat.le_self_pow two_ne_zero r) hr
  have b1 : a ≤ 2 ^ ℓ := ha.trans hwℓ
  have b2 : (2 * r) ^ (C * r) ≤ 2 ^ (C * (Nat.sqrt w * ℓ)) := by
    calc (2 * r) ^ (C * r) ≤ (2 ^ ℓ) ^ (C * r) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (ℓ * (C * r)) := by rw [← pow_mul]
      _ ≤ 2 ^ (C * (Nat.sqrt w * ℓ)) := by
          apply Nat.pow_le_pow_right (by norm_num)
          calc ℓ * (C * r) = C * (r * ℓ) := by ring
            _ ≤ C * (Nat.sqrt w * ℓ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hrs)
  have b3 : 2 * w ^ 2 ≤ 2 ^ (2 * ℓ) := by
    calc 2 * w ^ 2 ≤ (2 * w) ^ 2 := by nlinarith
      _ ≤ (2 ^ ℓ) ^ 2 := Nat.pow_le_pow_left h2w 2
      _ = 2 ^ (2 * ℓ) := by rw [← pow_mul, mul_comm]
  have h4 : 2 * w ^ 4 ≤ 2 ^ (4 * ℓ) := by
    calc 2 * w ^ 4 ≤ (2 * w) ^ 4 := by nlinarith
      _ ≤ (2 ^ ℓ) ^ 4 := Nat.pow_le_pow_left h2w 4
      _ = 2 ^ (4 * ℓ) := by rw [← pow_mul, mul_comm]
  have hk' : k ≤ 4 * ℓ := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hk.trans h4)
  have b4 : (2 * w ^ 4) ^ k ≤ 2 ^ (16 * ℓ ^ 2) := by
    calc (2 * w ^ 4) ^ k ≤ (2 ^ (4 * ℓ)) ^ k := Nat.pow_le_pow_left h4 k
      _ = 2 ^ (4 * ℓ * k) := by rw [← pow_mul]
      _ ≤ 2 ^ (16 * ℓ ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  calc a * ((2 * r) ^ (C * r) * (2 * w ^ 2 * 2 ^ m)) * (2 * w ^ 4) ^ k
      ≤ 2 ^ ℓ * (2 ^ (C * (Nat.sqrt w * ℓ)) * (2 ^ (2 * ℓ) * 2 ^ m)) * 2 ^ (16 * ℓ ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul b1 (Nat.mul_le_mul b2 (Nat.mul_le_mul b3 le_rfl))) b4
    _ = 2 ^ (ℓ + C * (Nat.sqrt w * ℓ) + 2 * ℓ + m + 16 * ℓ ^ 2) := by
        simp only [pow_add]
        ring
    _ ≤ 2 ^ ((C + 19) * halvingL m w) := by
        apply Nat.pow_le_pow_right (by norm_num)
        unfold halvingL
        rw [← hℓ]
        nlinarith

/-- The index of the first steps (`2^m` for the symbol set, `w` for centralizing `F`) is absorbed:
`2^m w 2^{cL} ≤ 2^{(c+2)L}`. -/
theorem halving_bound_main {m w c : ℕ} (hw : 1 ≤ w) :
    2 ^ m * w * 2 ^ (c * halvingL m w) ≤ 2 ^ ((c + 2) * halvingL m w) := by
  set ℓ := Nat.clog 2 (2 * w) with hℓ
  have h2w : 2 * w ≤ 2 ^ ℓ := two_mul_le_two_pow_clog w
  have hℓℓ : ℓ ≤ ℓ ^ 2 := Nat.le_self_pow two_ne_zero ℓ
  have hwℓ : w ≤ 2 ^ ℓ := by omega
  calc 2 ^ m * w * 2 ^ (c * halvingL m w) ≤ 2 ^ m * 2 ^ ℓ * 2 ^ (c * halvingL m w) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwℓ)
    _ = 2 ^ (m + ℓ + c * halvingL m w) := by rw [pow_add, pow_add]
    _ ≤ 2 ^ ((c + 2) * halvingL m w) := by
        apply Nat.pow_le_pow_right (by norm_num)
        unfold halvingL
        rw [← hℓ]
        nlinarith

/-- The index in the first balanced case: `2^m w 2^w ≤ 2^{(c+2)(L + w)}`. -/
theorem halving_bound_balanced {m w c : ℕ} (hw : 1 ≤ w) :
    2 ^ w * (2 ^ m * w) ≤ 2 ^ ((c + 2) * (halvingL m w + w)) := by
  set ℓ := Nat.clog 2 (2 * w) with hℓ
  have h2w : 2 * w ≤ 2 ^ ℓ := two_mul_le_two_pow_clog w
  have hℓℓ : ℓ ≤ ℓ ^ 2 := Nat.le_self_pow two_ne_zero ℓ
  have hwℓ : w ≤ 2 ^ ℓ := by omega
  calc 2 ^ w * (2 ^ m * w) ≤ 2 ^ w * (2 ^ m * 2 ^ ℓ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hwℓ)
    _ = 2 ^ (w + m + ℓ) := by rw [pow_add, pow_add, mul_assoc]
    _ ≤ 2 ^ ((c + 2) * (halvingL m w + w)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h1 : w + m + ℓ ≤ halvingL m w + w := by
          unfold halvingL
          rw [← hℓ]
          linarith [Nat.zero_le (Nat.sqrt w * ℓ)]
        calc w + m + ℓ ≤ 1 * (halvingL m w + w) := by rw [one_mul]; exact h1
          _ ≤ (c + 2) * (halvingL m w + w) := Nat.mul_le_mul_right _ (by omega)

end Arith

/-! ## The paper's real `L(m, w)` -/

section RealBounds

/-- `log₂(2w) ≥ 1` for `w ≥ 1`. -/
theorem one_le_logb_two_mul {w : ℕ} (hw : 1 ≤ w) : 1 ≤ Real.logb 2 (2 * w) := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  linarith

/-- `⌈log₂(2w)⌉ ≤ 2 log₂(2w)` for `w ≥ 1`. -/
theorem clog_le_two_mul_logb {w : ℕ} (hw : 1 ≤ w) :
    (Nat.clog 2 (2 * w) : ℝ) ≤ 2 * Real.logb 2 (2 * w) := by
  have hpos : 0 < Nat.clog 2 (2 * w) := Nat.clog_pos (by norm_num) (by omega)
  have hlt := Nat.pow_pred_clog_lt_self (b := 2) (x := 2 * w) (by omega)
  have h1 : ((Nat.clog 2 (2 * w)).pred : ℝ) < Real.logb 2 (2 * w) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast hlt
  have h2 : ((Nat.clog 2 (2 * w)).pred : ℝ) = (Nat.clog 2 (2 * w) : ℝ) - 1 := by
    rw [Nat.pred_eq_sub_one, Nat.cast_sub hpos, Nat.cast_one]
  have h3 := one_le_logb_two_mul hw
  linarith

/-- `L(m, w)` with `⌊√w⌋` and `⌈log₂(2w)⌉` is at most four times the paper's real `L(m, w)`. -/
theorem halvingL_le_four_mul {m w : ℕ} (hw : 1 ≤ w) :
    (halvingL m w : ℝ) ≤ 4 * halvingLReal m w := by
  unfold halvingL halvingLReal
  push_cast
  have hs : (Nat.sqrt w : ℝ) ≤ Real.sqrt w := Real.nat_sqrt_le_real_sqrt
  have hc := clog_le_two_mul_logb hw
  have hc0 : (0 : ℝ) ≤ Nat.clog 2 (2 * w) := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ Real.logb 2 (2 * w) := (by norm_num : (0 : ℝ) ≤ 1).trans
    (one_le_logb_two_mul hw)
  have hsq0 : (0 : ℝ) ≤ Real.sqrt w := Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have e1 : (Nat.sqrt w : ℝ) * Nat.clog 2 (2 * w) ≤ Real.sqrt w * (2 * Real.logb 2 (2 * w)) :=
    mul_le_mul hs hc hc0 hsq0
  have e2 : (Nat.clog 2 (2 * w) : ℝ) ^ 2 ≤ (2 * Real.logb 2 (2 * w)) ^ 2 :=
    pow_le_pow_left₀ hc0 hc 2
  nlinarith

/-- Conversion of the index bounds to the paper's `L(m, w)`: if `x ≤ L(m, w) + y` (with
`⌊√w⌋`, `⌈log₂(2w)⌉`), then `2^{c x} ≤ 2^{4c (L_ℝ(m, w) + y)}`. -/
theorem cast_two_pow_le_rpow {c m w y : ℕ} (hw : 1 ≤ w) {x : ℕ} (hx : x ≤ halvingL m w + y) :
    ((2 ^ (c * x) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((4 * c : ℕ) : ℝ) * (halvingLReal m w + y)) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h1 := halvingL_le_four_mul (m := m) hw
  have hx' : (x : ℝ) ≤ halvingL m w + y := by exact_mod_cast hx
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  push_cast
  nlinarith

end RealBounds

/-! ## Transport of the conclusions to the ambient group and space -/

section Transport

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Conclusion (a) transported from `(P, W)` to `(G, V)`. -/
theorem stabilizesBalanced_map (ρ : G →* Module.End ℚ V) (P : Subgroup G) (W : Submodule ℚ V)
    (hW : ∀ g : P, ∀ v ∈ W, ρ g v ∈ W) {H : Subgroup P} {w : ℕ}
    (h : StabilizesBalanced (restrictRep (ρ.comp P.subtype) W hW) H w) :
    StabilizesBalanced ρ (H.map P.subtype) w := by
  obtain ⟨S, hS, h1, h2⟩ := h
  refine ⟨S.map W.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩ _ ⟨v, hv, rfl⟩
    exact ⟨_, hS h hh v hv, rfl⟩
  · rwa [Submodule.finrank_map_subtype_eq]
  · rwa [Submodule.finrank_map_subtype_eq]

/-- Conclusion (b) transported from `(P, W₀)` to `(G, V)`. -/
theorem hasStateOn_map (ρ : G →* Module.End ℚ V) (P : Subgroup G) (W₀ : Submodule ℚ V)
    (hW₀ : ∀ g : P, ∀ v ∈ W₀, ρ g v ∈ W₀) {H : Subgroup P} {w k : ℕ}
    (h : HasStateOn (restrictRep (ρ.comp P.subtype) W₀ hW₀) H w k) :
    HasStateOn ρ (H.map P.subtype) w k := by
  obtain ⟨m', hm', σ', W₁, hW₁, hst⟩ := h
  set ρ₀ := restrictRep (ρ.comp P.subtype) W₀ hW₀
  let e : H ≃* H.map P.subtype := H.equivMapOfInjective P.subtype P.subtype_injective
  have he : ∀ h : H, ((e h : H.map P.subtype) : G) = ((h : P) : G) := fun _ => rfl
  let σ'' : H.map P.subtype →* Equiv.Perm (Fin m') := σ'.comp e.symm.toMonoidHom
  set W' := W₁.map W₀.subtype
  have hW' : ∀ g : H.map P.subtype, ∀ v ∈ W', ρ g v ∈ W' := by
    intro g v hv
    obtain ⟨x, hx, rfl⟩ := hv
    have hg : (g : G) = (((e.symm g : H) : P) : G) := by
      rw [← he, MulEquiv.apply_symm_apply]
    have := hW₁ (e.symm g) x hx
    refine ⟨_, this, ?_⟩
    simp only [Submodule.coe_subtype]
    rw [hg]
    rfl
  refine ⟨m', hm', σ'', W', hW', ⟨?_, ?_, ?_⟩⟩
  · rw [Submodule.finrank_map_subtype_eq]
    exact hst.finrank_le
  · rw [Submodule.finrank_map_subtype_eq]
    exact hst.lt_finrank
  · have hfield := hst.isField
    let ψ : W₁ ≃ₗ[ℚ] W' := Submodule.equivMapOfInjective W₀.subtype Subtype.val_injective W₁
    set ρ₁ := restrictRep (ρ₀.comp H.subtype) W₁ hW₁
    set ρ₂ := restrictRep (ρ.comp (H.map P.subtype).subtype) W' hW'
    have key : ∀ h : H, (ψ.conjAlgEquiv ℚ) (ρ₁ h) = ρ₂ (e h) := by
      intro h
      ext y
      rw [LinearEquiv.conjAlgEquiv_apply]
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      have hy : (((ψ.symm y : W₁) : W₀) : V) = (y : V) := by
        have h1 : ((ψ (ψ.symm y) : W') : V) = (((ψ.symm y : W₁) : W₀) : V) :=
          Submodule.coe_equivMapOfInjective_apply _ _ _ _
        rw [← h1, LinearEquiv.apply_symm_apply]
      show (((ψ (ρ₁ h (ψ.symm y)) : W') : V)) = ρ ((e h : H.map P.subtype) : G) (y : V)
      rw [he, ← hy]
      rfl
    unfold kernelAlgebra at hfield ⊢
    refine (isField_adjoin_congr ψ _ _ ?_).1 hfield
    ext x
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      refine ⟨e h, ?_, (key h).symm⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker] at hh ⊢
      show σ' (e.symm (e h)) = 1
      rw [MulEquiv.symm_apply_apply]
      exact hh
    · rintro ⟨g, hg, rfl⟩
      refine ⟨ρ₁ (e.symm g), ⟨e.symm g, hg, rfl⟩, ?_⟩
      rw [key, MulEquiv.apply_symm_apply]

end Transport

/-- **Lemma 14, homogeneous case.** Let `C` satisfy `JordanSectionBound C` ([Col07]). Let `G` act
on symbols through `σ` and on `V` through `ρ`, forming a state satisfying (21) relative to `w`,
and suppose that `G` stabilizes the set `s = Ω₁`, centralizes
`F = ℚ[ρ(ker σ)]`, and that `A = ℚ[ρ(N₁)]` is simple, where `N₁` is the kernel of the action on
`Ω₁` (the homogeneous situation). Then some `H ≤ G` of index at most `2^{(C + 19) L(m,w)}` either
stabilizes a balanced subspace or carries a state satisfying (21) with `|Ω₁|` or `|Ω₂|` symbols.
The proof follows the paper: `B = End_A(V)`, `K = A ∩ B`, (25), `J` the smaller of `A, B`;
centralize `K` and `J` (Lemma 12); Case `J = A`; Case `J = B` with Lemma 13, centralizing `D`, and
the `D'`-isotypic decomposition. -/
theorem halving_homogeneous {C : ℕ} (hC : JordanSectionBound.{u} C)
    {G : Type w} [Group G] [Finite G] {V : Type u} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (ρ : G →* Module.End ℚ V) {m w : ℕ} (σ : G →* Equiv.Perm (Fin m))
    (s : Finset (Fin m)) (hs : ∀ g, ∀ i, σ g i ∈ s ↔ i ∈ s) (hst : IsHalvingState ρ σ w)
    (hcen : ∀ g, ∀ x ∈ kernelAlgebra ρ σ, ρ g * x = x * ρ g)
    (hsimple : IsSimpleRing (Algebra.adjoin ℚ (ρ '' ((permOn σ s hs).ker : Set G)))) :
    ∃ H : Subgroup G, H.index ≤ 2 ^ ((C + 19) * halvingL m w) ∧
      (StabilizesBalanced ρ H w ∨ HasStateOn ρ H w (max s.card (m - s.card))) := by
  classical
  have hVpos : 0 < finrank ℚ V := by
    have := hst.lt_finrank
    omega
  have hVnt : Nontrivial V := Module.nontrivial_of_finrank_pos hVpos
  have hw1 : 1 ≤ w := by
    have := hst.lt_finrank
    have := hst.finrank_le
    omega
  have hsc : ∀ g, ∀ i, σ g i ∈ sᶜ ↔ i ∈ sᶜ := fun g i => by
    rw [Finset.mem_compl, Finset.mem_compl]
    exact not_congr (hs g i)
  set N₁ := (permOn σ s hs).ker with hN₁
  set N₂ := (permOn σ sᶜ hsc).ker with hN₂
  set A := Algebra.adjoin ℚ (ρ '' (N₁ : Set G)) with hAdef
  have : IsSimpleRing A := hsimple
  set B := Subalgebra.centralizer ℚ (A : Set (Module.End ℚ V)) with hBdef
  -- `ρ(G)` normalizes `A`, `B` and `K = A ∩ B`
  have hnormA : ∀ g, ∀ a ∈ A, ρ g * a * ρ g⁻¹ ∈ A := fun g a ha =>
    conj_mem_adjoin_image ρ N₁ g ha
  have hnormB : ∀ g, ∀ b ∈ B, ρ g * b * ρ g⁻¹ ∈ B := by
    intro g b hb
    rw [Subalgebra.mem_centralizer_iff ℚ]
    intro a ha
    have ha' : ρ g⁻¹ * a * ρ g ∈ A := by simpa using hnormA g⁻¹ a ha
    have hb' := (Subalgebra.mem_centralizer_iff ℚ).1 hb _ ha'
    calc a * (ρ g * b * ρ g⁻¹) = ρ g * (ρ g⁻¹ * a * ρ g) * b * ρ g⁻¹ := by
          simp only [← mul_assoc, map_mul_map_inv, one_mul]
      _ = ρ g * b * (ρ g⁻¹ * a * ρ g) * ρ g⁻¹ := by
          rw [mul_assoc (ρ g) (ρ g⁻¹ * a * ρ g) b, hb', ← mul_assoc]
      _ = ρ g * b * ρ g⁻¹ * a := by simp only [mul_assoc, map_mul_map_inv, mul_one]
  set K := commonCenter A with hKdef
  have hnormK : ∀ g, ∀ x ∈ K, ρ g * x * ρ g⁻¹ ∈ K := fun g x hx =>
    (mem_commonCenter_iff A).2 ⟨hnormA g x ((mem_commonCenter_iff A).1 hx).1,
      (Subalgebra.mem_centralizer_iff ℚ).1
        (hnormB g x ((Subalgebra.mem_centralizer_iff ℚ).2 ((mem_commonCenter_iff A).1 hx).2))⟩
  -- `ρ(ker σ) ⊆ K`, by (24)
  have hkerN₁ : σ.ker ≤ N₁ := fun c hc =>
    (mem_ker_permOn σ s hs c).2 fun i _ => by rw [MonoidHom.mem_ker.1 hc]; rfl
  have hkerK : ∀ c ∈ σ.ker, ρ c ∈ K := by
    intro c hc
    have hcA : ρ c ∈ A := Algebra.subset_adjoin ⟨c, hkerN₁ hc, rfl⟩
    have hcF : ρ c ∈ kernelAlgebra ρ σ := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    refine (mem_commonCenter_iff A).2 ⟨hcA, ?_⟩
    intro a ha
    refine (commute_of_mem_adjoin (X := ρ '' (N₁ : Set G)) (u := ρ c) ?_ ha).symm
    rintro _ ⟨n, _, rfl⟩
    exact (hcen n (ρ c) hcF).symm
  have hKfield := isField_commonCenter A
  have hKw := (finrank_le_of_isField K hKfield).trans hst.finrank_le
  -- centralize `K` (index at most `[K : ℚ] ≤ w`)
  set P₀' := (conjOn ρ K hnormK).ker with hP₀'def
  have hP₀' : P₀'.index ≤ w := (index_ker_conjOn_le ρ K hnormK hKfield).trans hKw
  have hP₀'K : ∀ g ∈ P₀', ∀ x ∈ K, ρ g * x = x * ρ g := fun g hg =>
    (mem_ker_conjOn ρ K hnormK g).1 hg
  -- the structure (25)
  obtain ⟨s', a, t, -, -, -, -, -, -, hr2, hJA, hJB⟩ := exists_degree_of_isSimpleRing A
  have hrw : (s' * min a t) ^ 2 ≤ w := hr2.trans hst.finrank_le
  obtain ⟨ι⟩ : Nonempty (K →+* ℂ) := inferInstance
  have hσ' : ∀ g ∈ (σ.comp P₀'.subtype).ker, (ρ.comp P₀'.subtype) g ∈ K := fun g hg =>
    hkerK g hg
  by_cases hAB : finrank ℚ A ≤ finrank ℚ B
  · /- Case `J = A`. -/
    have hrA := hJA hAB
    let αA : P₀' →* (A ≃ₐ[K] A) :=
      conjOnAlg (ρ.comp P₀'.subtype) A (fun g a ha => hnormA g a ha) K
        (fun g c => hP₀'K g g.2 c c.2)
    have hidx := lemma12_index_le hC (ρ.comp P₀'.subtype) (σ.comp P₀'.subtype) K hKfield hσ'
      ι hrA αA
      (fun g _ hρ => MonoidHom.mem_ker.1 ((mem_ker_conjOnAlg _ _ _ _ _ g).2 fun x _ => by
        rw [hρ, one_mul, mul_one]))
    set P₁ := αA.ker.map P₀'.subtype with hP₁def
    have hP₁cen : ∀ g ∈ P₁, ∀ x ∈ A, ρ g * x = x * ρ g := by
      rintro _ ⟨g, hg, rfl⟩ x hx
      exact (mem_ker_conjOnAlg _ _ _ _ _ g).1 hg x hx
    refine ⟨P₁, ?_, Or.inr ?_⟩
    · rw [hP₁def, Subgroup.index_map_subtype]
      calc αA.ker.index * P₀'.index
          ≤ ((2 * (s' * min a t)) ^ (C * (s' * min a t)) * (2 * w ^ 2 * 2 ^ m)) * w :=
            Nat.mul_le_mul (hidx.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hKw 2))))) hP₀'
        _ = w * ((2 * (s' * min a t)) ^ (C * (s' * min a t)) * (2 * w ^ 2 * 2 ^ m)) *
              (2 * w ^ 4) ^ 0 := by ring
        _ ≤ 2 ^ ((C + 19) * halvingL m w) :=
            halving_bound_homogeneous hw1 hrw le_rfl (by
              rw [pow_zero]
              have := Nat.one_le_pow 4 w hw1
              omega)
    · refine ⟨s.card, le_max_left _ _, (permOn σ s hs).comp P₁.subtype, ⊤,
        fun _ _ _ => Submodule.mem_top, ⟨?_, ?_, ?_⟩⟩
      · rw [finrank_top]
        exact hst.finrank_le
      · rw [finrank_top]
        exact hst.lt_finrank
      · refine isField_kernelAlgebra_restrictRep (ρ.comp P₁.subtype) _ K hKfield ?_ ⊤ _
          (fun _ _ _ _ => Submodule.mem_top) top_ne_bot
        intro g hg
        have hgN₁ : (g : G) ∈ N₁ := hg
        refine (mem_commonCenter_iff A).2 ⟨Algebra.subset_adjoin ⟨g, hgN₁, rfl⟩, ?_⟩
        intro x hx
        exact (hP₁cen g g.2 x hx).symm
  · /- Case `J = B`. -/
    have hBA : finrank ℚ B < finrank ℚ A := lt_of_not_ge hAB
    have hrB := hJB hBA
    let αB : P₀' →* (B ≃ₐ[K] B) :=
      conjOnAlg (ρ.comp P₀'.subtype) B (fun g b hb => hnormB g b hb) K
        (fun g c => hP₀'K g g.2 c c.2)
    have hidx := lemma12_index_le hC (ρ.comp P₀'.subtype) (σ.comp P₀'.subtype) K hKfield hσ'
      ι hrB αB
      (fun g _ hρ => MonoidHom.mem_ker.1 ((mem_ker_conjOnAlg _ _ _ _ _ g).2 fun x _ => by
        rw [hρ, one_mul, mul_one]))
    set P₁ := αB.ker.map P₀'.subtype with hP₁def
    have hP₁A : ∀ g ∈ P₁, ρ g ∈ A := by
      rintro _ ⟨g, hg, rfl⟩
      rw [← centralizer_centralizer_of_isSimpleRing A, Subalgebra.mem_centralizer_iff ℚ]
      intro b hb
      exact ((mem_ker_conjOnAlg _ _ _ _ _ g).1 hg b hb).symm
    -- the group `D = ρ(N₂ ∩ P₁) ≤ Aˣ`
    let ρA : P₁ →* Aˣ :=
      { toFun := fun g => ⟨⟨ρ g, hP₁A g g.2⟩, ⟨ρ (g : G)⁻¹, hP₁A _ (P₁.inv_mem g.2)⟩,
          Subtype.ext (map_mul_map_inv ρ g), Subtype.ext (map_inv_mul_map ρ g)⟩
        map_one' := Units.ext (Subtype.ext (by simp))
        map_mul' := fun g h => Units.ext (Subtype.ext (by simp)) }
    let ρN : N₁ →* Aˣ :=
      { toFun := fun n => ⟨⟨ρ n, Algebra.subset_adjoin ⟨n, n.2, rfl⟩⟩,
          ⟨ρ (n : G)⁻¹, Algebra.subset_adjoin ⟨_, N₁.inv_mem n.2, rfl⟩⟩,
          Subtype.ext (map_mul_map_inv ρ n), Subtype.ext (map_inv_mul_map ρ n)⟩
        map_one' := Units.ext (Subtype.ext (by simp))
        map_mul' := fun g h => Units.ext (Subtype.ext (by simp)) }
    set DA : Subgroup Aˣ := (N₂.subgroupOf P₁).map ρA with hDAdef
    have : Finite DA :=
      Finite.of_surjective (fun x : N₂.subgroupOf P₁ => (⟨ρA x, x, x.2, rfl⟩ : DA))
        (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    have hNgen : Algebra.adjoin ℚ ((fun u : Aˣ => ((u : A) : Module.End ℚ V)) ''
        (ρN.range : Set Aˣ)) = A := by
      refine Eq.trans (congrArg (Algebra.adjoin ℚ) ?_) hAdef.symm
      ext x
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, n.2, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨ρN ⟨n, hn⟩, ⟨_, rfl⟩, rfl⟩
    have hcommDA : ∀ g ∈ ρN.range, ∀ v ∈ DA,
        (((g * v * g⁻¹ * v⁻¹ : Aˣ) : A) : Module.End ℚ V) ∈ commonCenter A := by
      rintro _ ⟨n, rfl⟩ _ ⟨p, hp, rfl⟩
      have hp' : (p : G) ∈ N₂ := Subgroup.mem_subgroupOf.1 hp
      have h1 : (((ρN n * ρA p * (ρN n)⁻¹ * (ρA p)⁻¹ : Aˣ) : A) : Module.End ℚ V) =
          ρ ((n : G) * p * (n : G)⁻¹ * (p : G)⁻¹) := by
        rw [← map_inv ρN, ← map_inv ρA]
        show ρ n * ρ p * ρ ((n⁻¹ : N₁) : G) * ρ ((p⁻¹ : P₁) : G) = _
        rw [Subgroup.coe_inv, Subgroup.coe_inv, map_mul, map_mul, map_mul]
      rw [h1]
      exact hkerK _ (commutator_mem_ker σ s hs hsc n.2 hp')
    have hDA := card_le_of_scalarCommutators A ρN.range DA hNgen hcommDA
    -- `D` as a group of units of `End V`
    let ιA : Aˣ →* (Module.End ℚ V)ˣ := Units.map A.val.toMonoidHom
    have hιA : Function.Injective ιA :=
      Units.map_injective (f := A.val.toMonoidHom) Subtype.val_injective
    set Du := DA.map ιA with hDudef
    have : Finite Du := Finite.of_surjective _ (DA.equivMapOfInjective ιA hιA).surjective
    have hDucard : Nat.card Du = Nat.card DA := Subgroup.card_map_of_injective hιA
    have hDuset : ((↑) : (Module.End ℚ V)ˣ → Module.End ℚ V) '' (Du : Set (Module.End ℚ V)ˣ) =
        ρ '' ((N₂ ⊓ P₁ : Subgroup G) : Set G) := by
      ext x
      constructor
      · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
        exact ⟨p, Subgroup.mem_inf.2 ⟨Subgroup.mem_subgroupOf.1 hp, p.2⟩, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        obtain ⟨hgN, hgP⟩ := Subgroup.mem_inf.1 hg
        exact ⟨_, ⟨_, ⟨⟨g, hgP⟩, Subgroup.mem_subgroupOf.2 hgN, rfl⟩, rfl⟩, rfl⟩
    have hDnorm : ∀ g : P₁, ∀ d ∈ Du, (ρ.comp P₁.subtype) g * (d : Module.End ℚ V) *
        (ρ.comp P₁.subtype) g⁻¹ ∈
          ((↑) : (Module.End ℚ V)ˣ → Module.End ℚ V) '' (Du : Set (Module.End ℚ V)ˣ) := by
      intro g d hd
      have hd' : (d : Module.End ℚ V) ∈ ρ '' ((N₂ ⊓ P₁ : Subgroup G) : Set G) :=
        hDuset ▸ ⟨d, hd, rfl⟩
      obtain ⟨p, hp, hpd⟩ := hd'
      obtain ⟨hpN, hpP⟩ := Subgroup.mem_inf.1 hp
      rw [hDuset, ← hpd]
      refine ⟨(g : G) * p * (g : G)⁻¹, Subgroup.mem_inf.2
        ⟨(inferInstance : N₂.Normal).conj_mem p hpN g,
          P₁.mul_mem (P₁.mul_mem g.2 hpP) (P₁.inv_mem g.2)⟩, ?_⟩
      show ρ ((g : G) * p * (g : G)⁻¹) = ρ g * ρ p * ρ ((g⁻¹ : P₁) : G)
      rw [Subgroup.coe_inv, map_mul, map_mul]
    obtain ⟨k, hk, hP₂'⟩ := index_centralizerOf_le_pow (ρ.comp P₁.subtype) Du hDnorm
    set P₂' := centralizerOf (ρ.comp P₁.subtype)
      (((↑) : (Module.End ℚ V)ˣ → Module.End ℚ V) '' (Du : Set (Module.End ℚ V)ˣ)) with hP₂'def
    set P₂ := P₂'.map P₁.subtype with hP₂def
    have hP₂P₁ : P₂ ≤ P₁ := by
      rintro _ ⟨g, _, rfl⟩
      exact g.2
    have hP₂cen : ∀ g ∈ P₂, ∀ p ∈ N₂ ⊓ P₁, ρ g * ρ p = ρ p * ρ g := by
      rintro _ ⟨g, hg, rfl⟩ p hp
      have hpD : ρ p ∈ ((↑) : (Module.End ℚ V)ˣ → Module.End ℚ V) ''
          (Du : Set (Module.End ℚ V)ˣ) := hDuset ▸ ⟨p, hp, rfl⟩
      exact (mem_centralizerOf _ _ g).1 hg _ hpD
    -- `D' = ρ(N₂ ∩ P₂)` is central in `ρ(P₂)`; its algebra `A'` is commutative and semisimple
    set A' := Algebra.adjoin ℚ (ρ '' ((N₂ ⊓ P₂ : Subgroup G) : Set G)) with hA'def
    have hA'ss : IsSemisimpleRing A' := isSemisimpleRing_adjoin_image ρ (N₂ ⊓ P₂)
    have hA'comm : ∀ x ∈ A', ∀ y ∈ A', x * y = y * x := by
      intro x hx y hy
      refine adjoin_comm ?_ hx hy
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      obtain ⟨hpN, hpP⟩ := Subgroup.mem_inf.1 hp
      obtain ⟨hqN, hqP⟩ := Subgroup.mem_inf.1 hq
      exact hP₂cen p hpP q (Subgroup.mem_inf.2 ⟨hqN, hP₂P₁ hqP⟩)
    have hcomP₂ : ∀ g ∈ P₂, ∀ x ∈ A', ρ g * x = x * ρ g := by
      intro g hg x hx
      refine commute_of_mem_adjoin ?_ hx
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨hpN, hpP⟩ := Subgroup.mem_inf.1 hp
      exact hP₂cen g hg p (Subgroup.mem_inf.2 ⟨hpN, hP₂P₁ hpP⟩)
    have hinv : ∀ g ∈ P₂, ∀ W ∈ summands A', ∀ v ∈ W, ρ g v ∈ W := fun g hg W hW v hv =>
      mapsTo_summands_of_commute hW (hcomP₂ g hg) hv
    -- the index
    have hidxP₂ : P₂.index ≤ 2 ^ ((C + 19) * halvingL m w) := by
      have hDw : Nat.card Du ≤ 2 * w ^ 4 := by
        rw [hDucard]
        exact hDA.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hst.finrank_le 4))
      have hP₁idx : P₁.index = αB.ker.index * P₀'.index := Subgroup.index_map_subtype _
      rw [hP₂def, Subgroup.index_map_subtype, hP₁idx]
      calc P₂'.index * (αB.ker.index * P₀'.index)
          ≤ (2 * w ^ 4) ^ k *
            (((2 * (s' * min a t)) ^ (C * (s' * min a t)) * (2 * w ^ 2 * 2 ^ m)) * w) :=
            Nat.mul_le_mul (hP₂'.trans (Nat.pow_le_pow_left hDw k))
              (Nat.mul_le_mul (hidx.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hKw 2))))) hP₀')
        _ = w * ((2 * (s' * min a t)) ^ (C * (s' * min a t)) * (2 * w ^ 2 * 2 ^ m)) *
              (2 * w ^ 4) ^ k := by ring
        _ ≤ 2 ^ ((C + 19) * halvingL m w) :=
            halving_bound_homogeneous hw1 hrw le_rfl (hk.trans hDw)
    -- the `D'`-isotypic decomposition: a balanced sum or a large summand
    rcases balanced_or_large (summands A') (fun W hW => disjoint_summands hW) iSup_summands
        hst.lt_finrank with ⟨𝒥, h𝒥, hb1, hb2⟩ | ⟨W, hW, hWl⟩
    · refine ⟨P₂, hidxP₂, Or.inl ⟨⨆ W ∈ 𝒥, W, ?_, hb1, hb2⟩⟩
      intro h hh v hv
      have hle : (⨆ W ∈ 𝒥, W) ≤ (⨆ W ∈ 𝒥, W).comap (ρ h) := by
        refine iSup₂_le fun W hW x hx => ?_
        rw [Submodule.mem_comap]
        exact (le_biSup (fun W => W) hW) (hinv h hh W (h𝒥 hW) x hx)
      exact hle hv
    · obtain ⟨e, he, rfl⟩ := mem_summands.1 hW
      have hW' : ∀ g : P₂, ∀ v ∈ LinearMap.range e, (ρ.comp P₂.subtype) g v ∈ LinearMap.range e :=
        fun g v hv => hinv g g.2 _ hW v hv
      have hWA' : ∀ x ∈ A', ∀ v ∈ LinearMap.range e, x v ∈ LinearMap.range e :=
        fun x hx v hv => mapsTo_summands hW hx hv
      refine ⟨P₂, hidxP₂, Or.inr ⟨sᶜ.card, ?_, (permOn σ sᶜ hsc).comp P₂.subtype,
        LinearMap.range e, hW', ⟨?_, hWl, ?_⟩⟩⟩
      · rw [Finset.card_compl, Fintype.card_fin]
        exact le_max_right _ _
      · exact (Submodule.finrank_le _).trans hst.finrank_le
      · refine isField_of_le ?_ (isField_range_restrictAlg he hWA' hA'comm)
        refine Algebra.adjoin_le ?_
        rintro _ ⟨g, hg, rfl⟩
        have hgN : (g : G) ∈ N₂ := hg
        have hgA' : ρ g ∈ A' := Algebra.subset_adjoin ⟨g, Subgroup.mem_inf.2 ⟨hgN, g.2⟩, rfl⟩
        exact ⟨⟨ρ g, hgA'⟩, LinearMap.ext fun v => rfl⟩

end Halving

open Halving

/-- **Lemma 14 (Halving the permutation domain).** Let `C` be a constant for Jordan's theorem in
the form `JordanSectionBound C` ([Col07], the cited input of Lemma 12); put `c = C + 21`. Let a
finite group `G` act on `m ≥ 2` symbols through `σ` and linearly on a finite-dimensional rational
space `V` (the paper's `T`) through `ρ`, forming a state satisfying (21) relative to the ambient
dimension `w` (`dim V ≤ w`, `dim V > 2w/3`, `ℚ[ρ(ker σ)]` a field).
Then there is `H ≤ G` such that either
* `[G : H] ≤ 2^{c (L(m,w) + w)}` and `H` leaves invariant a balanced subspace
  (`w/3 ≤ dim S ≤ 2w/3`), or
* `[G : H] ≤ 2^{c L(m,w)}` and `H` carries a state satisfying (21) on an `H`-invariant subspace
  with at most `⌈m/2⌉` symbols,

where `L(m, w) = m + ⌊√w⌋ ⌈log₂(2w)⌉ + ⌈log₂(2w)⌉²` (`halvingL`). The hypothesis `2 ≤ m` is not
needed by the proof (it only ensures progress, `⌈m/2⌉ < m`). -/
theorem halving_step {C : ℕ} (hC : JordanSectionBound.{u} C)
    {G : Type w} [Group G] [Finite G] {V : Type u} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (ρ : G →* Module.End ℚ V) {m w : ℕ} (σ : G →* Equiv.Perm (Fin m))
    (_hm : 2 ≤ m) (hst : IsHalvingState ρ σ w) :
    ∃ H : Subgroup G,
      (H.index ≤ 2 ^ ((C + 21) * (halvingL m w + w)) ∧ StabilizesBalanced ρ H w) ∨
        (H.index ≤ 2 ^ ((C + 21) * halvingL m w) ∧ HasStateOn ρ H w ((m + 1) / 2)) := by
  classical
  have hVpos : 0 < finrank ℚ V := by
    have := hst.lt_finrank
    omega
  have hVnt : Nontrivial V := Module.nontrivial_of_finrank_pos hVpos
  have hw1 : 1 ≤ w := by
    have := hst.lt_finrank
    have := hst.finrank_le
    omega
  -- the ordered partition `Ω = Ω₁ ⊔ Ω₂` with `|Ω₁| = ⌊m/2⌋` and `|Ω₂| = ⌈m/2⌉`
  set s : Finset (Fin m) := Finset.univ.image (Fin.castLE (Nat.div_le_self m 2)) with hsdef
  have hscard : s.card = m / 2 := by
    rw [hsdef, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
      Fintype.card_fin]
  have hmax : max s.card (m - s.card) = (m + 1) / 2 := by
    rw [hscard, max_eq_right (by omega)]
    omega
  -- stabilize `Ω₁` (index `≤ 2^m`) and centralize `F` (index `≤ [F : ℚ] ≤ w`)
  set F := kernelAlgebra ρ σ with hFdef
  have hnormF : ∀ g, ∀ x ∈ F, ρ g * x * ρ g⁻¹ ∈ F := fun g x hx =>
    conj_mem_adjoin_image ρ σ.ker g hx
  have hFw := (finrank_le_of_isField F hst.isField).trans hst.finrank_le
  set P₀ := finsetStab σ s ⊓ (conjOn ρ F hnormF).ker with hP₀def
  have hP₀idx : P₀.index ≤ 2 ^ m * w :=
    Subgroup.index_inf_le.trans (Nat.mul_le_mul (index_finsetStab_le σ s)
      ((index_ker_conjOn_le ρ F hnormF hst.isField).trans hFw))
  have hP₀s : ∀ g ∈ P₀, ∀ i, σ g i ∈ s ↔ i ∈ s := fun g hg =>
    (mem_finsetStab σ s g).1 (Subgroup.mem_inf.1 hg).1
  have hP₀F : ∀ g ∈ P₀, ∀ x ∈ F, ρ g * x = x * ρ g := fun g hg =>
    (mem_ker_conjOn ρ F hnormF g).1 (Subgroup.mem_inf.1 hg).2
  -- the original `ker σ` lies in `P₀`
  have hkerP₀ : σ.ker ≤ P₀ := by
    intro c hc
    refine Subgroup.mem_inf.2 ⟨(mem_finsetStab σ s c).2 fun i => by
      rw [MonoidHom.mem_ker.1 hc]; rfl, (mem_ker_conjOn ρ F hnormF c).2 fun x hx => ?_⟩
    have hcF : ρ c ∈ F := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    exact congrArg Subtype.val (hst.isField.mul_comm ⟨ρ c, hcF⟩ ⟨x, hx⟩)
  -- the data on `P₀`
  set ρ₀ := ρ.comp P₀.subtype with hρ₀
  set σ₀ := σ.comp P₀.subtype with hσ₀
  have hs₀ : ∀ g : P₀, ∀ i, σ₀ g i ∈ s ↔ i ∈ s := fun g => hP₀s g g.2
  set N₁ := (permOn σ₀ s hs₀).ker with hN₁
  set A := Algebra.adjoin ℚ (ρ₀ '' (N₁ : Set P₀)) with hAdef
  have hAss : IsSemisimpleRing A := isSemisimpleRing_adjoin_image ρ₀ N₁
  have hnormA : ∀ g : P₀, ∀ a ∈ A, ρ₀ g * a * ρ₀ g⁻¹ ∈ A := fun g a ha =>
    conj_mem_adjoin_image ρ₀ N₁ g ha
  -- the `N₁`-isotypic summands are permuted by `P₀`
  have hperm : ∀ g : P₀, ∀ W ∈ summands A, W.map (ρ₀ g) ∈ summands A := fun g W hW =>
    map_mem_summands hW (map_mul_map_inv ρ₀ g) (map_inv_mul_map ρ₀ g) (hnormA g)
      (fun a ha => by simpa using hnormA g⁻¹ a ha)
  -- `F ≤ A`, since `ker σ ≤ N₁`
  have hFA : F ≤ A := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨c, hc, rfl⟩
    have hcN : (⟨c, hkerP₀ hc⟩ : P₀) ∈ N₁ := (mem_ker_permOn σ₀ s hs₀ _).2 fun i _ => by
      show σ c i = i
      rw [MonoidHom.mem_ker.1 hc]
      rfl
    exact Algebra.subset_adjoin ⟨⟨c, hkerP₀ hc⟩, hcN, rfl⟩
  rcases balanced_or_large (summands A) (fun W hW => disjoint_summands hW) iSup_summands
      hst.lt_finrank with ⟨𝒥, h𝒥, hb1, hb2⟩ | ⟨W, hW, hWl⟩
  · /- A balanced sum of summands: its stabilizer has index at most `2^w`. -/
    set S := ⨆ W ∈ 𝒥, W with hSdef
    set Y := (summands A).powerset.image (fun 𝒦 : Finset (Submodule ℚ V) => ⨆ W ∈ 𝒦, W)
      with hYdef
    have hY : ∀ g : P₀, S.map (ρ₀ g) ∈ Y := by
      intro g
      refine Finset.mem_image.2 ⟨𝒥.image (Submodule.map (ρ₀ g)), Finset.mem_powerset.2 ?_, ?_⟩
      · intro W' hW'
        obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hW'
        exact hperm g W (h𝒥 hW)
      · show (⨆ W ∈ 𝒥.image (Submodule.map (ρ₀ g)), W) = (⨆ W ∈ 𝒥, W).map (ρ₀ g)
        rw [Finset.iSup_finset_image]
        simp only [Submodule.map_iSup]
    have hH₀ : (subspaceStab ρ₀ S).index ≤ 2 ^ w := by
      refine (index_subspaceStab_le ρ₀ S Y hY).trans ?_
      calc Y.card ≤ (summands A).powerset.card := Finset.card_image_le
        _ = 2 ^ (summands A).card := Finset.card_powerset _
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num)
            ((card_le_finrank _ (fun W hW => disjoint_summands hW) iSup_summands
              (fun W hW => summands_ne_bot hW)).trans hst.finrank_le)
    refine ⟨(subspaceStab ρ₀ S).map P₀.subtype, Or.inl ⟨?_, S, ?_, hb1, hb2⟩⟩
    · rw [Subgroup.index_map_subtype]
      calc (subspaceStab ρ₀ S).index * P₀.index ≤ 2 ^ w * (2 ^ m * w) :=
            Nat.mul_le_mul hH₀ hP₀idx
        _ ≤ 2 ^ ((C + 19 + 2) * (halvingL m w + w)) := halving_bound_balanced hw1
        _ = 2 ^ ((C + 21) * (halvingL m w + w)) := by rw [show C + 19 + 2 = C + 21 by omega]
    · rintro _ ⟨g, hg, rfl⟩ v hv
      exact mapsTo_of_mem_subspaceStab ρ₀ S hg hv
  · /- The unique summand of dimension `> 2w/3` is invariant: pass to the homogeneous case. -/
    obtain ⟨e, he, rfl⟩ := mem_summands.1 hW
    have hWinv : ∀ g : P₀, ∀ v ∈ LinearMap.range e, ρ₀ g v ∈ LinearMap.range e := by
      intro g v hv
      have hinj : Function.Injective (ρ₀ g) := fun x y hxy => by
        have := congrArg (ρ₀ g⁻¹) hxy
        rwa [map_inv_apply_map, map_inv_apply_map] at this
      have huniq : (LinearMap.range e).map (ρ₀ g) = LinearMap.range e := by
        refine eq_of_large (summands A) (fun W hW => disjoint_summands hW) hst.finrank_le
          (hperm g _ hW) hW ?_ hWl
        rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq]
        exact hWl
      rw [← huniq]
      exact Submodule.mem_map_of_mem hv
    have hWA : ∀ a ∈ A, ∀ v ∈ LinearMap.range e, a v ∈ LinearMap.range e :=
      fun a ha v hv => mapsTo_summands hW ha hv
    set ρW := restrictRep ρ₀ (LinearMap.range e) hWinv with hρW
    have hstW : IsHalvingState ρW σ₀ w := by
      refine ⟨(Submodule.finrank_le _).trans hst.finrank_le, hWl, ?_⟩
      exact isField_kernelAlgebra_restrictRep ρ₀ σ₀ F hst.isField
        (fun g hg => Algebra.subset_adjoin ⟨g, hg, rfl⟩) _ hWinv
        (fun a ha v hv => hWA a (hFA ha) v hv) (summands_ne_bot hW)
    have hcenW : ∀ g : P₀, ∀ x ∈ kernelAlgebra ρW σ₀, ρW g * x = x * ρW g := by
      intro g x hx
      refine commute_of_mem_adjoin ?_ hx
      rintro _ ⟨c, hc, rfl⟩
      have hcF : ρ c ∈ F := Algebra.subset_adjoin ⟨(c : G), hc, rfl⟩
      have h1 := hP₀F g g.2 (ρ c) hcF
      refine LinearMap.ext fun v => Subtype.ext ?_
      exact congrArg (fun φ : Module.End ℚ V => φ (v : V)) h1
    have hsimpleW : IsSimpleRing (Algebra.adjoin ℚ (ρW '' ((permOn σ₀ s hs₀).ker : Set P₀))) := by
      rw [hρW, adjoin_restrictRep_image ρ₀ N₁ (LinearMap.range e) hWinv hWA]
      exact isSimpleRing_range_restrictAlg he hWA
    obtain ⟨H₀, hH₀, hconc⟩ := halving_homogeneous hC ρW σ₀ s hs₀ hstW hcenW hsimpleW
    have hidx : (H₀.map P₀.subtype).index ≤ 2 ^ ((C + 21) * halvingL m w) := by
      rw [Subgroup.index_map_subtype]
      calc H₀.index * P₀.index ≤ 2 ^ ((C + 19) * halvingL m w) * (2 ^ m * w) :=
            Nat.mul_le_mul hH₀ hP₀idx
        _ = 2 ^ m * w * 2 ^ ((C + 19) * halvingL m w) := by ring
        _ ≤ 2 ^ ((C + 19 + 2) * halvingL m w) := halving_bound_main hw1
        _ = 2 ^ ((C + 21) * halvingL m w) := by rw [show C + 19 + 2 = C + 21 by omega]
    refine ⟨H₀.map P₀.subtype, ?_⟩
    rcases hconc with hb | hs
    · left
      refine ⟨hidx.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))),
        stabilizesBalanced_map ρ P₀ _ hWinv hb⟩
    · right
      refine ⟨hidx, ?_⟩
      have := hasStateOn_map ρ P₀ _ hWinv hs
      rwa [hmax] at this

/-- **Lemma 14**, with a uniform constant: given [Col07] (`CollinsTheoremA`,
`CollinsCorollary3`), there is `c` such that every state satisfying (21) with `m ≥ 2` symbols has a
subgroup `H` with either `[G : H] ≤ 2^{c (L(m,w) + w)}` and a balanced `H`-invariant subspace, or
`[G : H] ≤ 2^{c L(m,w)}` and a state satisfying (21) with at most `⌈m/2⌉` symbols. -/
theorem exists_halving_step (hA : CollinsTheoremA) (h3 : CollinsCorollary3) :
    ∃ c : ℕ, ∀ {G : Type w} [Group G] [Finite G] {V : Type u} [AddCommGroup V] [Module ℚ V]
      [FiniteDimensional ℚ V] (ρ : G →* Module.End ℚ V) {m w : ℕ} (σ : G →* Equiv.Perm (Fin m)),
      2 ≤ m → IsHalvingState ρ σ w →
      ∃ H : Subgroup G,
        (H.index ≤ 2 ^ (c * (halvingL m w + w)) ∧ StabilizesBalanced ρ H w) ∨
          (H.index ≤ 2 ^ (c * halvingL m w) ∧ HasStateOn ρ H w ((m + 1) / 2)) := by
  obtain ⟨C, hC⟩ := exists_jordanSectionBound.{u} hA h3
  exact ⟨C + 21, fun {G} _ _ {V} _ _ _ ρ m w σ hm hst => halving_step hC ρ σ hm hst⟩

/-- **Lemma 14, in the paper's formulation.** Let `C` satisfy `JordanSectionBound C` ([Col07]),
and put `c = C + 21` and `w = dim E`. For a state `(G, Ω, T)` satisfying (21)
(`IsSubspaceState`) with `m ≥ 2` symbols there is `H ≤ G` such that either
`[G : H] ≤ 2^{c (L(m,w) + w)}` and `H` leaves invariant a balanced `S ≤ T`, or
`[G : H] ≤ 2^{c L(m,w)}` and `H` carries a state satisfying (21) on some `T' ≤ T` with at most
`⌈m/2⌉` symbols. -/
theorem halving_step_subspace {C : ℕ} (hC : JordanSectionBound.{u} C)
    {G : Type w} [Group G] [Finite G] {E : Type u} [AddCommGroup E] [Module ℚ E]
    [FiniteDimensional ℚ E] (π : G →* Module.End ℚ E) {m : ℕ} (σ : G →* Equiv.Perm (Fin m))
    (T : Submodule ℚ E) (hm : 2 ≤ m) (hst : IsSubspaceState π σ T) :
    ∃ H : Subgroup G,
      (H.index ≤ 2 ^ ((C + 21) * (halvingL m (finrank ℚ E) + finrank ℚ E)) ∧
        ∃ S : Submodule ℚ E, S ≤ T ∧ (∀ h ∈ H, ∀ v ∈ S, π h v ∈ S) ∧
          finrank ℚ E ≤ 3 * finrank ℚ S ∧ 3 * finrank ℚ S ≤ 2 * finrank ℚ E) ∨
      (H.index ≤ 2 ^ ((C + 21) * halvingL m (finrank ℚ E)) ∧
        ∃ (m' : ℕ) (_ : m' ≤ (m + 1) / 2) (σ' : H →* Equiv.Perm (Fin m')) (T' : Submodule ℚ E),
          T' ≤ T ∧ IsSubspaceState (π.comp H.subtype) σ' T') := by
  have hst' : IsHalvingState (restrictRep π T hst.mapsTo) σ (finrank ℚ E) :=
    ⟨Submodule.finrank_le T, hst.lt_finrank, hst.isField⟩
  obtain ⟨H, h | h⟩ := halving_step hC (restrictRep π T hst.mapsTo) σ hm hst'
  · obtain ⟨hidx, S₀, hS₀, h1, h2⟩ := h
    refine ⟨H, Or.inl ⟨hidx, S₀.map T.subtype, Submodule.map_subtype_le _ _, ?_, ?_, ?_⟩⟩
    · rintro h hh _ ⟨v, hv, rfl⟩
      exact ⟨_, hS₀ h hh v hv, rfl⟩
    · rwa [Submodule.finrank_map_subtype_eq]
    · rwa [Submodule.finrank_map_subtype_eq]
  · obtain ⟨hidx, m', hm', σ', W, hW, hstW⟩ := h
    have hW' : ∀ g, ∀ v ∈ W.map T.subtype, (π.comp H.subtype) g v ∈ W.map T.subtype := by
      rintro g _ ⟨v, hv, rfl⟩
      exact ⟨_, hW g v hv, rfl⟩
    refine ⟨H, Or.inr ⟨hidx, m', hm', σ', W.map T.subtype, Submodule.map_subtype_le _ _,
      ⟨hW', ?_, ?_⟩⟩⟩
    · rw [Submodule.finrank_map_subtype_eq]
      exact hstW.lt_finrank
    · have hfield := hstW.isField
      let ψ : W ≃ₗ[ℚ] W.map T.subtype :=
        Submodule.equivMapOfInjective T.subtype Subtype.val_injective W
      have key : ∀ h : H, (ψ.conjAlgEquiv ℚ)
          (restrictRep ((restrictRep π T hst.mapsTo).comp H.subtype) W hW h) =
            restrictRep (π.comp H.subtype) (W.map T.subtype) hW' h := by
        intro h
        ext y
        rw [LinearEquiv.conjAlgEquiv_apply]
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
        have hy : (((ψ.symm y : W) : T) : E) = (y : E) := by
          have h1 : ((ψ (ψ.symm y) : W.map T.subtype) : E) = (((ψ.symm y : W) : T) : E) :=
            Submodule.coe_equivMapOfInjective_apply _ _ _ _
          rw [← h1, LinearEquiv.apply_symm_apply]
        show (((ψ (restrictRep ((restrictRep π T hst.mapsTo).comp H.subtype) W hW h
          (ψ.symm y)) : W.map T.subtype)) : E) = π (h : G) (y : E)
        rw [← hy]
        rfl
      unfold kernelAlgebra at hfield ⊢
      refine (Halving.isField_adjoin_congr ψ _ _ ?_).1 hfield
      rw [Set.image_image]
      exact Set.image_congr fun h _ => key h

/-- **Lemma 14, in the paper's formulation, with a uniform constant** (from [Col07]). -/
theorem exists_halving_step_subspace (hA : CollinsTheoremA) (h3 : CollinsCorollary3) :
    ∃ c : ℕ, ∀ {G : Type w} [Group G] [Finite G] {E : Type u} [AddCommGroup E] [Module ℚ E]
      [FiniteDimensional ℚ E] (π : G →* Module.End ℚ E) {m : ℕ} (σ : G →* Equiv.Perm (Fin m))
      (T : Submodule ℚ E), 2 ≤ m → IsSubspaceState π σ T →
      ∃ H : Subgroup G,
        (H.index ≤ 2 ^ (c * (halvingL m (finrank ℚ E) + finrank ℚ E)) ∧
          ∃ S : Submodule ℚ E, S ≤ T ∧ (∀ h ∈ H, ∀ v ∈ S, π h v ∈ S) ∧
            finrank ℚ E ≤ 3 * finrank ℚ S ∧ 3 * finrank ℚ S ≤ 2 * finrank ℚ E) ∨
        (H.index ≤ 2 ^ (c * halvingL m (finrank ℚ E)) ∧
          ∃ (m' : ℕ) (_ : m' ≤ (m + 1) / 2) (σ' : H →* Equiv.Perm (Fin m'))
            (T' : Submodule ℚ E), T' ≤ T ∧ IsSubspaceState (π.comp H.subtype) σ' T') := by
  obtain ⟨C, hC⟩ := exists_jordanSectionBound.{u} hA h3
  exact ⟨C + 21, fun {G} _ _ {E} _ _ _ π m σ T hm hst =>
    halving_step_subspace hC π σ T hm hst⟩


/-- **Lemma 14, in the paper's formulation, with the paper's `L(m, w)`** (real exponents):
given [Col07] there is `c` such that, with `w = dim E` and
`L(m, w) = m + √w log₂(2w) + log₂²(2w)` (`halvingLReal`), every state `(G, Ω, T)` satisfying (21)
with `m ≥ 2` symbols has `H ≤ G` with either `[G : H] ≤ 2^{c (L(m,w) + w)}` and a balanced
`H`-invariant `S ≤ T`, or `[G : H] ≤ 2^{c L(m,w)}` and a state satisfying (21) on some `T' ≤ T`
with at most `⌈m/2⌉` symbols. -/
theorem exists_halving_step_subspace_real (hA : CollinsTheoremA) (h3 : CollinsCorollary3) :
    ∃ c : ℕ, ∀ {G : Type w} [Group G] [Finite G] {E : Type u} [AddCommGroup E] [Module ℚ E]
      [FiniteDimensional ℚ E] (π : G →* Module.End ℚ E) {m : ℕ} (σ : G →* Equiv.Perm (Fin m))
      (T : Submodule ℚ E), 2 ≤ m → IsSubspaceState π σ T →
      ∃ H : Subgroup G,
        ((H.index : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * (halvingLReal m (finrank ℚ E) + finrank ℚ E)) ∧
          ∃ S : Submodule ℚ E, S ≤ T ∧ (∀ h ∈ H, ∀ v ∈ S, π h v ∈ S) ∧
            finrank ℚ E ≤ 3 * finrank ℚ S ∧ 3 * finrank ℚ S ≤ 2 * finrank ℚ E) ∨
        ((H.index : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * halvingLReal m (finrank ℚ E)) ∧
          ∃ (m' : ℕ) (_ : m' ≤ (m + 1) / 2) (σ' : H →* Equiv.Perm (Fin m'))
            (T' : Submodule ℚ E), T' ≤ T ∧ IsSubspaceState (π.comp H.subtype) σ' T') := by
  obtain ⟨C, hC⟩ := exists_jordanSectionBound.{u} hA h3
  refine ⟨4 * (C + 21), fun {G} _ _ {E} _ _ _ π m σ T hm hst => ?_⟩
  have hw : 1 ≤ finrank ℚ E := by
    have h1 := hst.lt_finrank
    have h2 := Submodule.finrank_le T
    omega
  obtain ⟨H, ⟨hidx, hS⟩ | ⟨hidx, hT⟩⟩ := halving_step_subspace hC π σ T hm hst
  · refine ⟨H, Or.inl ⟨?_, hS⟩⟩
    calc (H.index : ℝ)
        ≤ ((2 ^ ((C + 21) * (halvingL m (finrank ℚ E) + finrank ℚ E)) : ℕ) : ℝ) := by
          exact_mod_cast hidx
      _ ≤ _ := Halving.cast_two_pow_le_rpow hw le_rfl
  · refine ⟨H, Or.inr ⟨?_, hT⟩⟩
    have h := Halving.cast_two_pow_le_rpow (c := C + 21) (y := 0) hw
      (x := halvingL m (finrank ℚ E)) (by rw [add_zero])
    rw [Nat.cast_zero, add_zero] at h
    calc (H.index : ℝ) ≤ ((2 ^ ((C + 21) * halvingL m (finrank ℚ E)) : ℕ) : ℝ) := by
          exact_mod_cast hidx
      _ ≤ _ := h

end ShortestVectorLIP
