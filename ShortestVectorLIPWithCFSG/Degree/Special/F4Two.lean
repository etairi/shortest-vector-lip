import ShortestVectorLIPWithCFSG.Degree.Special.E6Twisted2Model
import ShortestVectorLIPWithCFSG.Degree.Bridges
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut
import CFSG.Monster.B.E6.StdF4Degree
import CFSG.Monster.B.E6.StandardSimple
import CFSG.Adapters.TauCetiExceptional.BridgeTransport
import ShortestVectorLIP.Groups.Degree.Arith.Special

/-!
# `CFBound` for `F₄(2)` (M10 data plan §5, row `F₄(2)`, D5)

TauCeti's catalog group `F₄(2)` (index `F4 q` with `q.card = 2`) is isomorphic to AxiomMath/CFSG's
`groupJ ≤ ²E₆(2)` (`CFSG.Monster.B.E6.StdF4Radical.nonempty_groupJ_mulEquiv_F4`, the adjoint
Chevalley group over `ZMod 2`, and cf-d1's `nonempty_adjointGroup_mulEquiv_F4`). In `groupJ` the
`3³:13` certificate gives `DegreeBound groupJ 13` for every cover
(`E6TwistedCert.degreeBound_groupJ`, the affine Frobenius lemma); `13 ≥ 10 = R₆₀(F₄(2))`, and
`|Aut F₄(2)| ≤ 60^9` (cf-arith's `need_F4_2`, cf-assembly's `natCard_mulAut_F4_le`).
No Schur multiplier and no family bound are used.

## Main results

* `nonempty_groupJ_mulEquiv_F4_two`: `groupJ ≃* (CFSGIndex.lie ⟨F4 q, hv⟩).Group`.
* `degreeBound_F4_two`: `DegreeBound (CFSGIndex.lie ⟨F4 q, hv⟩).Group 13`.
* **`cfBound_F4_two : ∀ (q : PrimePower) (hv : (LieTypeIndex.F4 q).Valid), q.card = 2 →
  CFBound (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group`**.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley.C2E6Std
  CFSG.Monster.B.E6.StdF4Radical

/-- A field with two elements is isomorphic to `ZMod 2`. -/
theorem nonempty_zmodTwo_ringEquiv_of_natCard {F : Type} [Field F] (h : Nat.card F = 2) :
    Nonempty (ZMod 2 ≃+* F) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
  have := Fintype.ofFinite F
  exact ⟨FiniteField.ringEquivOfCardEq (K := ZMod 2) (K' := F)
    (by rw [ZMod.card, ← Nat.card_eq_fintype_card, h])⟩

/-- `F₄(2) = groupJ` is finite (a subgroup of the finite `²E₆(2) = stdGroup`). -/
theorem finite_groupJ : Finite groupJ :=
  have : Finite stdGroup := CFSG.Monster.B.E6.standard_twisted_e6_group_simple.1
  Finite.of_injective (Subgroup.inclusion groupJ_le_stdGroup) (Subgroup.inclusion_injective _)

/-- **TauCeti's `F₄(2)` is the library's `groupJ`.** -/
theorem nonempty_groupJ_mulEquiv_F4_two (q : PrimePower) (hv : (LieTypeIndex.F4 q).Valid)
    (hq : q.card = 2) : Nonempty (groupJ ≃* (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group) := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  obtain ⟨e₁⟩ := nonempty_groupJ_mulEquiv_F4
  obtain ⟨f⟩ := nonempty_zmodTwo_ringEquiv_of_natCard (F := GaloisField q.p q.exponent)
    (by rw [GaloisField.card _ _ q.exponent_pos.ne', ← PrimePower.card_def, hq])
  obtain ⟨e₃⟩ := nonempty_adjointGroup_mulEquiv_F4 q hv
  exact ⟨(e₁.trans (CFSG.TauCetiBridge.adjointGroupCongr (τ := .F4) f)).trans e₃⟩

/-- **`DegreeBound F₄(2) 13`**, for every cover. -/
theorem degreeBound_F4_two (q : PrimePower) (hv : (LieTypeIndex.F4 q).Valid) (hq : q.card = 2) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group 13 := by
  obtain ⟨e⟩ := nonempty_groupJ_mulEquiv_F4_two q hv hq
  exact E6TwistedCert.degreeBound_groupJ.of_mulEquiv e

/-- **`CFBound` for `F₄(2)`**: the input (CF_{Q₆,60}) for every quasisimple group with central
quotient `F₄(2)`. -/
theorem cfBound_F4_two : ∀ (q : PrimePower) (hv : (LieTypeIndex.F4 q).Valid), q.card = 2 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group := by
  intro q hv hq
  obtain ⟨e⟩ := nonempty_groupJ_mulEquiv_F4_two q hv hq
  have : Finite groupJ := finite_groupJ
  have : Finite (CFSGIndex.lie ⟨LieTypeIndex.F4 q, hv⟩).Group := Finite.of_equiv _ e.toEquiv
  obtain ⟨hp, he⟩ := (Nat.Prime.pow_eq_iff Nat.prime_two).mp
    (show q.p ^ q.exponent = 2 by rw [← PrimePower.card_def, hq])
  refine cfBound_of_degreeBound (degreeBound_F4_two q hv hq)
    ((natCard_mulAut_F4_le q hv).trans ?_)
  rw [hq, hp, he]
  exact need_F4_2.1.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))

end ShortestVectorLIP.Degree
