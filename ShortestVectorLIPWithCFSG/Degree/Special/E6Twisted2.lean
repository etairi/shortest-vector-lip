import ShortestVectorLIPWithCFSG.Degree.Special.E6Twisted2Model
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut
import CFSG.Adapters.TauCetiExceptional.EvenB1
import CFSG.Monster.B.E6.StandardSimple
import ShortestVectorLIP.Groups.Degree.Arith.Special

/-!
# `CFBound` for `²E₆(2)` (M10 data plan §5, row `²E₆(2)`, D5)

TauCeti's catalog group `²E₆(2)` (index `twistedE6 q` with `q.card = 2`) is isomorphic to
AxiomMath/CFSG's model `C2E6Std.stdGroup` (`MatrixModel.nonempty_mulEquiv_stdGroup_of_lieModel`,
fed with the even-characteristic catalogue bridge
`CFSG.TauCetiBridge.Even.twistedModel_of_bridgeEven`). In `stdGroup` the `3`-local certificate
gives `DegreeBound stdGroup 15` (`E6TwistedCert.degreeBound_stdGroup`): for a cover whose kernel
has order divisible by `3`, the affine Frobenius lemma gives `d ≥ 13` and the center lemma
`3 ∣ d`; otherwise the lifted `3^{1+4}` with an element inverting its center gives `d ≥ 18`. With
`|Aut ²E₆(2)| ≤ 60^14` (cf-arith's `need_twistedE6_2`, cf-assembly's
`natCard_mulAut_twistedE6_le`) this is `CFBound`. No Schur multiplier is used; this settles the
plan's open cases `|Z| = 2, 6` at `β = 60`.

## Main results

* `nonempty_mulEquiv_stdGroup_twistedE6_two`:
  `(CFSGIndex.lie ⟨twistedE6 q, hv⟩).Group ≃* stdGroup`.
* `degreeBound_twistedE6_two`: `DegreeBound (CFSGIndex.lie ⟨twistedE6 q, hv⟩).Group 15`.
* **`cfBound_twistedE6_two : ∀ (q : PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid),
  q.card = 2 → CFBound (CFSGIndex.lie ⟨LieTypeIndex.twistedE6 q, hv⟩).Group`**.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley.C2E6Std

/-- **TauCeti's `²E₆(2)` is the library's `stdGroup`.** -/
theorem nonempty_mulEquiv_stdGroup_twistedE6_two (q : PrimePower)
    (hv : (LieTypeIndex.twistedE6 q).Valid) (hq : q.card = 2) :
    Nonempty ((CFSGIndex.lie ⟨LieTypeIndex.twistedE6 q, hv⟩).Group ≃* stdGroup) := by
  obtain ⟨hp, he⟩ := (Nat.Prime.pow_eq_iff Nat.prime_two).mp
    (show q.p ^ q.exponent = 2 by rw [← PrimePower.card_def, hq])
  have hTw := CFSG.TauCetiBridge.Even.twistedModel_of_bridgeEven
    CFSG.TauCetiBridge.Even.chevalleyBridgesEven.twistedE6 q hv hp (by decide)
    (MulEquiv.refl (CFSGIndex.lie ⟨LieTypeIndex.twistedE6 q, hv⟩).Group)
  rw [hp, he] at hTw
  exact MatrixModel.nonempty_mulEquiv_stdGroup_of_lieModel
    (Or.inr (Or.inl ⟨rfl, by decide, ⟨Nat.prime_two, le_rfl, rfl⟩, hTw⟩))

/-- **`DegreeBound ²E₆(2) 15`**, for every cover. -/
theorem degreeBound_twistedE6_two (q : PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid)
    (hq : q.card = 2) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.twistedE6 q, hv⟩).Group 15 := by
  obtain ⟨e⟩ := nonempty_mulEquiv_stdGroup_twistedE6_two q hv hq
  exact E6TwistedCert.degreeBound_stdGroup.of_mulEquiv e.symm

/-- **`CFBound` for `²E₆(2)`**: the input (CF_{Q₆,60}) for every quasisimple group with central
quotient `²E₆(2)`. -/
theorem cfBound_twistedE6_two :
    ∀ (q : PrimePower) (hv : (LieTypeIndex.twistedE6 q).Valid), q.card = 2 →
      CFBound (CFSGIndex.lie ⟨LieTypeIndex.twistedE6 q, hv⟩).Group := by
  intro q hv hq
  obtain ⟨e⟩ := nonempty_mulEquiv_stdGroup_twistedE6_two q hv hq
  have : Finite stdGroup := CFSG.Monster.B.E6.standard_twisted_e6_group_simple.1
  have : Finite (CFSGIndex.lie ⟨LieTypeIndex.twistedE6 q, hv⟩).Group :=
    Finite.of_equiv _ e.symm.toEquiv
  obtain ⟨-, he⟩ := (Nat.Prime.pow_eq_iff Nat.prime_two).mp
    (show q.p ^ q.exponent = 2 by rw [← PrimePower.card_def, hq])
  refine cfBound_of_degreeBound (degreeBound_twistedE6_two q hv hq)
    ((natCard_mulAut_twistedE6_le q hv).trans ?_)
  rw [hq, he]
  exact need_twistedE6_2.1

end ShortestVectorLIP.Degree
