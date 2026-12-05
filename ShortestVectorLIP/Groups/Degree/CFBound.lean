import ShortestVectorLIP.Groups.Degree.Transport
import ShortestVectorLIP.Groups.TheoremE.Interfaces
import ShortestVectorLIP.Groups.Fitting.Quasisimple

/-!
# From degree bounds to the input `CFQ6`, one simple group at a time

`CFQ6` (`Groups/TheoremE/Interfaces.lean`) says: for every finite quasisimple group `L` whose
central quotient is not an alternating group of degree greater than six, and every faithful
irreducible complex representation `ρ` of `L` of degree `d`, at most `60^(d−1)` automorphisms of
`L` fix `ρ` up to conjugation. This file splits it into one statement per simple group `X`,
`CFBound X` (`cfQ6_of_cfBound`), and proves `CFBound X` in the two ways the data plan uses
(`docs/notes/M10-data-plan.md`, §7):

* from a degree bound `DegreeBound X R` (`Groups/Degree/Transport.lean`) and
  `|Aut X| ≤ 60^(R−1)` (`cfBound_of_degreeBound`): the stabilizer is a subgroup of `Aut(L)`,
  which embeds into `Aut(L ⧸ Z(L)) ≅ Aut(X)` because `L` is perfect
  (`mulAutQuotientCenter_injective`), and `R ≤ d`;
* vacuously for an abelian `X` (`cfBound_of_commute`): the central quotient of a quasisimple
  group is not abelian.

Everything here is classification-free; the dispatch over the classification is done in the CFSG
build.

## Main definitions and results

* `CFBound X`: the bound of `CFQ6` for the quasisimple groups with central quotient `X`.
* `cfQ6_of_cfBound`: `CFQ6` from `CFBound X` for every finite simple `X` that is not an
  alternating group of degree greater than six.
* `cfBound_of_degreeBound`, `cfBound_of_commute`, `CFBound.of_mulEquiv`.
* `natCard_repStabilizer_le_natCard_mulAut`: `|Stab(ρ)| ≤ |Aut(L ⧸ Z(L))|` for quasisimple `L`.
-/

namespace ShortestVectorLIP.Degree

open TheoremE

/-- **The input (CF_{Q₆,60}) for one simple group `X`**: for every finite quasisimple `L` with
`L ⧸ Z(L) ≃* X` and every faithful irreducible `ρ : L →* GL (Fin d) ℂ`, at most `60^(d−1)`
automorphisms of `L` fix `ρ` up to conjugation. -/
def CFBound (X : Type) [Group X] : Prop :=
  ∀ (L : Type) [Group L] [Finite L], IsQuasisimple L → Nonempty (L ⧸ Subgroup.center L ≃* X) →
    ∀ (d : ℕ) (ρ : L →* GL (Fin d) ℂ), Function.Injective ρ →
      HM16.IsIrreducibleLin (HM16.mapGL ρ.range) → Nat.card (repStabilizer ρ) ≤ 60 ^ (d - 1)

/-- `CFBound` transports along isomorphisms. -/
theorem CFBound.of_mulEquiv {X X' : Type} [Group X] [Group X'] (h : CFBound X) (e : X ≃* X') :
    CFBound X' :=
  fun L _ _ hL ⟨f⟩ d ρ hρ hirr => h L hL ⟨f.trans e.symm⟩ d ρ hρ hirr

/-- `CFBound` is invariant under isomorphism. -/
theorem cfBound_congr {X X' : Type} [Group X] [Group X'] (e : X ≃* X') :
    CFBound X ↔ CFBound X' :=
  ⟨fun h => h.of_mulEquiv e, fun h => h.of_mulEquiv e.symm⟩

/-- **`CFQ6` from the bound for each simple group.** -/
theorem cfQ6_of_cfBound
    (h : ∀ (X : Type) [Group X] [Finite X], IsSimpleGroup X → NotAlternatingAbove 6 X →
      CFBound X) : CFQ6 := by
  intro L _ _ hL hX d ρ hρ hirr
  exact h (L ⧸ Subgroup.center L) hL.isSimpleGroup hX L hL ⟨MulEquiv.refl _⟩ d ρ hρ hirr

/-- The automorphism group of a finite group is finite. -/
theorem finite_mulAut (G : Type*) [Group G] [Finite G] : Finite (MulAut G) :=
  Finite.of_injective _ MulEquiv.toEquiv_injective

/-- **The stabilizer of a representation of a quasisimple group is at most `|Aut X|`**: it is a
subgroup of `Aut(L)`, and `Aut(L)` embeds into `Aut(L ⧸ Z(L)) ≅ Aut(X)` since `L` is perfect. -/
theorem natCard_repStabilizer_le_natCard_mulAut {X : Type} [Group X] {L : Type} [Group L]
    [Finite L] (hL : IsQuasisimple L) (e : L ⧸ Subgroup.center L ≃* X) {M : Type*} [Group M]
    (ρ : L →* M) : Nat.card (repStabilizer ρ) ≤ Nat.card (MulAut X) := by
  have : Group.IsPerfect L := hL.isPerfect
  have := finite_mulAut L
  have := finite_mulAut (L ⧸ Subgroup.center L)
  calc Nat.card (repStabilizer ρ) ≤ Nat.card (MulAut L) := Subgroup.card_le_card_group _
    _ ≤ Nat.card (MulAut (L ⧸ Subgroup.center L)) :=
        Nat.card_le_card_of_injective _ mulAutQuotientCenter_injective
    _ = Nat.card (MulAut X) := Nat.card_congr (MulAut.congr e).toEquiv

/-- **`CFBound` from a degree bound**: if every faithful irreducible complex representation of
every perfect central extension of `X` has degree at least `R`, and `|Aut X| ≤ 60^(R−1)`, then
`CFBound X`. -/
theorem cfBound_of_degreeBound {X : Type} [Group X] {R : ℕ} (hD : DegreeBound X R)
    (hA : Nat.card (MulAut X) ≤ 60 ^ (R - 1)) : CFBound X := by
  intro L _ _ hL ⟨e⟩ d ρ hρ hirr
  have hRd : R ≤ d := hD.le_of_quasisimple_GL hL e ρ hρ hirr
  calc Nat.card (repStabilizer ρ) ≤ Nat.card (MulAut X) :=
        natCard_repStabilizer_le_natCard_mulAut hL e ρ
    _ ≤ 60 ^ (R - 1) := hA
    _ ≤ 60 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The central quotient of a quasisimple group is not abelian.** -/
theorem not_commute_quotient_center {L : Type*} [Group L] (hL : IsQuasisimple L) :
    ¬ ∀ a b : L ⧸ Subgroup.center L, a * b = b * a := by
  intro hcomm
  have : Group.IsPerfect L := hL.isPerfect
  have := hL.isSimpleGroup
  have hle : commutator L ≤ Subgroup.center L := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    rw [← QuotientGroup.eq_one_iff, commutatorElement_def, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv,
      hcomm (g₁ : L ⧸ Subgroup.center L)]
    group
  rw [Group.IsPerfect.commutator_eq_top] at hle
  obtain ⟨a, ha⟩ := exists_ne (1 : L ⧸ Subgroup.center L)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  exact ha ((QuotientGroup.eq_one_iff x).mpr (hle (Subgroup.mem_top x)))

/-- **`CFBound` holds vacuously for an abelian `X`**: no quasisimple group has an abelian central
quotient. -/
theorem cfBound_of_commute {X : Type} [Group X] (hX : ∀ a b : X, a * b = b * a) :
    CFBound X := by
  intro L _ _ hL ⟨e⟩ d ρ hρ hirr
  exact absurd (fun a b => e.injective (by rw [map_mul, map_mul, hX]))
    (not_commute_quotient_center hL)

end ShortestVectorLIP.Degree
