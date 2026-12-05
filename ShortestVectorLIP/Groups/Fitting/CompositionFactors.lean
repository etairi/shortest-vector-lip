import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import ShortestVectorLIP.Cited.Structural
import ShortestVectorLIP.Groups.Fitting.Components

/-!
# Closure properties of `CompositionFactorsSatisfy`

`CompositionFactorsSatisfy G P` (`ShortestVectorLIP.Cited.Structural`) states that every simple
quotient `X ⧸ Y` with `X` subnormal in `G` satisfies `P`. For a property `P` invariant under
isomorphism this file proves the closure properties used by the induction of
`docs/notes/M10-study.md`, §5 (work package A, item 4): the class of finite groups whose
composition factors satisfy `P` is closed under subnormal (in particular normal) subgroups and under
quotients (surjective images); together with `CompositionFactorsSatisfy.of_normal` (extensions)
and `CompositionFactorsSatisfy.of_mulEquiv` (isomorphisms) it is a class "closed under
isomorphism, normal subgroups and quotients", as §5.1 requires.

The class is **not** closed under arbitrary subgroups: `not_forall_subgroup` exhibits the
alternating group `A₅` (simple, so its only composition factor is `A₅`), the property `|Q| ≠ 2`,
and a subgroup of order `2`. (The study's properties are not subgroup-closed either: for example
`PSL₁₀₀(2)`, a simple group that is not alternating, contains `A₁₀₀` through its permutation
matrices; this example is recalled, not formalized.) Nothing in §5 needs subgroups.

## Main results

* `CompositionFactorsSatisfy.subnormal`, `.normal`: subnormal and normal subgroups.
* `CompositionFactorsSatisfy.of_surjective`, `.quotient`: surjective images and quotients.
* `CompositionFactorsSatisfy.quotient_center_of_isSubnormal`: for a subnormal quasisimple
  subgroup `L` (a component), `P (L ⧸ Z(L))`; `.quotient_center_of_isComponentFamily`: the same for
  the components `Lᵢ` of `⁅M, M⁆` when `M ◁ G` (so the simple factor `X ≅ Lᵢ ⧸ Z(Lᵢ)` of
  `M ⧸ Z ≅ X^t` satisfies `P`).
* `CompositionFactorsSatisfy.not_forall_subgroup`: the counterexample for subgroups.
-/

namespace ShortestVectorLIP

open Subgroup

universe u

namespace CompositionFactorsSatisfy

variable {G : Type u} [Group G] {P : ∀ (Q : Type u) [Group Q], Prop}

/-- **Subnormal subgroups.** Every composition factor of a subnormal subgroup `H` is one of `G`:
a subnormal subgroup of `H` is subnormal in `G`. -/
theorem subnormal (h : CompositionFactorsSatisfy G P)
    (hP : ∀ (Q Q' : Type u) [Group Q] [Group Q'], (Q ≃* Q') → P Q → P Q')
    {H : Subgroup G} (hH : H.IsSubnormal) : CompositionFactorsSatisfy H P := by
  intro X Y _ hX hS
  have hX' : (X.map H.subtype).IsSubnormal := hX.trans' hH
  let e : X ≃* X.map H.subtype := X.equivMapOfInjective H.subtype H.subtype_injective
  have : (Y.map (e : X →* X.map H.subtype)).Normal :=
    Subgroup.Normal.map inferInstance _ e.surjective
  let eQ : X ⧸ Y ≃* X.map H.subtype ⧸ Y.map (e : X →* X.map H.subtype) :=
    QuotientGroup.congr Y _ e rfl
  have : IsSimpleGroup (X ⧸ Y) := hS
  exact hP _ _ eQ.symm (h _ _ hX' eQ.symm.isSimpleGroup)

/-- **Normal subgroups.** -/
theorem normal (h : CompositionFactorsSatisfy G P)
    (hP : ∀ (Q Q' : Type u) [Group Q] [Group Q'], (Q ≃* Q') → P Q → P Q')
    (N : Subgroup G) [N.Normal] : CompositionFactorsSatisfy N P :=
  h.subnormal hP (Normal.isSubnormal inferInstance)

/-- **Surjective images.** Every composition factor of a quotient of `G` is one of `G`: the
preimage of a subnormal subgroup is subnormal, with the same simple quotient. -/
theorem of_surjective (h : CompositionFactorsSatisfy G P)
    (hP : ∀ (Q Q' : Type u) [Group Q] [Group Q'], (Q ≃* Q') → P Q → P Q')
    {G' : Type u} [Group G'] (f : G →* G') (hf : Function.Surjective f) :
    CompositionFactorsSatisfy G' P := by
  intro X Y _ hX hS
  have hX' : (X.comap f).IsSubnormal := hX.comap f
  let φ : X.comap f →* X := (f.comp (X.comap f).subtype).codRestrict X fun x => x.2
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨g, hg⟩ := hf x
    have hgX : g ∈ X.comap f := by
      rw [mem_comap, hg]
      exact x.2
    exact ⟨⟨g, hgX⟩, Subtype.ext hg⟩
  let ψ : X.comap f →* X ⧸ Y := (QuotientGroup.mk' Y).comp φ
  have hψ : Function.Surjective ψ := (QuotientGroup.mk'_surjective Y).comp hφ
  have : (Y.comap φ).Normal := Subgroup.Normal.comap inferInstance φ
  have hker : ψ.ker = Y.comap φ := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  let e : X.comap f ⧸ Y.comap φ ≃* X ⧸ Y :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ)
  have : IsSimpleGroup (X ⧸ Y) := hS
  exact hP _ _ e (h _ _ hX' e.isSimpleGroup)

/-- **Quotients.** -/
theorem quotient (h : CompositionFactorsSatisfy G P)
    (hP : ∀ (Q Q' : Type u) [Group Q] [Group Q'], (Q ≃* Q') → P Q → P Q')
    (N : Subgroup G) [N.Normal] : CompositionFactorsSatisfy (G ⧸ N) P :=
  h.of_surjective hP (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- **Components.** For a subnormal quasisimple subgroup `L` (a component of `G`), the simple
group `L ⧸ Z(L)` is a composition factor of `G`, so it satisfies `P`. -/
theorem quotient_center_of_isSubnormal (h : CompositionFactorsSatisfy G P) {L : Subgroup G}
    (hL : L.IsSubnormal) (hq : IsQuasisimple L) : P (L ⧸ center L) :=
  h L (center L) hL hq.isSimpleGroup

/-- **Components of `⁅M, M⁆`.** If `M ◁ G` and `L` is a component family of `M` over `Z`, then
every `Lᵢ ⧸ Z(Lᵢ)` satisfies `P`. -/
theorem quotient_center_of_isComponentFamily (h : CompositionFactorsSatisfy G P)
    {Z M : Subgroup G} [M.Normal] {ι : Type*} {L : ι → Subgroup G}
    (hL : IsComponentFamily Z M L) (i : ι) : P (L i ⧸ center (L i)) :=
  h.quotient_center_of_isSubnormal (hL.isSubnormal i) (hL.isQuasisimple i)

/-- **Not closed under subgroups.** For the alternating group `A₅`, the isomorphism-invariant
property `|Q| ≠ 2` holds for every composition factor of `A₅` (only `A₅` itself, of order `60`),
but not for the composition factor of a subgroup of order `2`. -/
theorem not_forall_subgroup :
    ¬ ∀ (G : Type) [Group G] [Finite G] (P : ∀ (Q : Type) [Group Q], Prop),
      (∀ (Q Q' : Type) [Group Q] [Group Q'], (Q ≃* Q') → P Q → P Q') →
        CompositionFactorsSatisfy G P → ∀ H : Subgroup G, CompositionFactorsSatisfy H P := by
  intro hall
  let P : ∀ (Q : Type) [Group Q], Prop := fun Q _ => Nat.card Q ≠ 2
  have hP : ∀ (Q Q' : Type) [Group Q] [Group Q'], (Q ≃* Q') → P Q → P Q' := by
    intro Q Q' _ _ e hQ
    change Nat.card Q' ≠ 2
    rw [← Nat.card_congr e.toEquiv]
    exact hQ
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hcard : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [Nat.card_eq_fintype_card]
    have h := two_mul_card_alternatingGroup (α := Fin 5)
    rw [Fintype.card_perm, Fintype.card_fin] at h
    have h5 : Nat.factorial 5 = 120 := rfl
    omega
  have hA5 : CompositionFactorsSatisfy (alternatingGroup (Fin 5)) P := by
    refine CompositionFactorsSatisfy.of_isSimpleGroup hP ?_
    change Nat.card (alternatingGroup (Fin 5)) ≠ 2
    rw [hcard]
    decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (G := alternatingGroup (Fin 5)) 2
    (by rw [hcard]; decide)
  have hH := hall _ P hP hA5 (zpowers σ)
  have hcardH : Nat.card (zpowers σ) = 2 := by rw [Nat.card_zpowers, hσ]
  have : IsSimpleGroup (zpowers σ) := isSimpleGroup_of_prime_card hcardH
  let e : (⊤ : Subgroup (zpowers σ)) ⧸ (⊥ : Subgroup (⊤ : Subgroup (zpowers σ))) ≃* zpowers σ :=
    QuotientGroup.quotientBot.trans Subgroup.topEquiv
  have hfac := hH ⊤ ⊥ IsSubnormal.top e.isSimpleGroup
  apply hfac
  rw [Nat.card_congr e.toEquiv, hcardH]

end CompositionFactorsSatisfy

end ShortestVectorLIP
