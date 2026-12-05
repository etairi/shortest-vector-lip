import CFSG.RankThree.PartTwo.Census.Carrier.SpinBBridge
import CFSG.Adapters.TauCetiLieModels
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut
import ShortestVectorLIPWithCFSG.Degree.Special.Base
import ShortestVectorLIP.Groups.Degree.Special.Sp6Two
import ShortestVectorLIP.Groups.Degree.Special.SmallFields

/-!
# (CF_{Q₆,60}) for `Sp₆(2)` (M10 data plan §5, row `Sp₆(2)`)

The catalog group `B 3 q`, `q = 2`, is isomorphic to AxiomMath/CFSG's `StatedProj (StatedSp 3 K)`
over the fixed field `K` of order `2`
(`CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj`). The PN certificate
`7:6` of `Groups/Degree/Special/Sp6Two.lean` gives `DegreeBound 6` for every cover, and
`|Aut Sp₆(2)| ≤ |Sp₆(2)| · tmLieOut = 1451520 ≤ 60⁵` (cf-assembly's `cfBound_lie_of_degreeBound`).

## Main results

* `degreeBound_Sp6_2`: `DegreeBound (CFSGIndex.lie ⟨B 3 q, hv⟩).Group 6` for `q.card = 2`.
* `cfBound_Sp6_2`: `CFBound (CFSGIndex.lie ⟨B 3 q, hv⟩).Group` for `q.card = 2`.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.Open CFSG.StandardType.FrameRoute
  CFSG.HardMathSupport.Solomon.Coordinator.I1420

/-- **`Sp₆(2)`: every faithful irreducible complex representation of every cover of the catalog
group has degree at least `6`**, with the catalog group finite. -/
theorem degreeBound_Sp6_2 (q : PrimePower) (hv : (LieTypeIndex.B 3 q).Valid) (hq : q.card = 2) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.B 3 q, hv⟩).Group 6 ∧
      Finite (CFSGIndex.lie ⟨LieTypeIndex.B 3 q, hv⟩).Group := by
  obtain ⟨hp, he⟩ := special_primePower_eq Nat.prime_two one_pos (hq.trans (pow_one 2).symm)
  have : Finite ↥(ValidLieTypeIndex.fixedField ⟨.B 3 q, hv⟩) :=
    CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField _
  have hK : Nat.card ↥(ValidLieTypeIndex.fixedField ⟨.B 3 q, hv⟩) = 2 := by
    rw [CFSG.Models.card_fixedField_of (LieTypeIndex.characteristic_B 3 q)
      (LieTypeIndex.fieldExponent_B 3 q), hp, he, pow_one]
  let σ : ZMod 2 →+* ↥(ValidLieTypeIndex.fixedField ⟨.B 3 q, hv⟩) :=
    (ringEquivOfNatCardEq (ZMod 2) _ (by rw [Nat.card_zmod, hK])).toRingHom
  let e := CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj 3 q hv hp le_rfl
  have hD : DegreeBound (StatedProj (StatedSp 3 ↥(ValidLieTypeIndex.fixedField ⟨.B 3 q, hv⟩)))
      6 :=
    degreeBound_sp6Two σ _ _ (fun A hA => Subgroup.subset_closure hA)
      (special_statedScalars_offDiag (by decide))
  have := special_finite_statedProj (StatedSp 3 ↥(ValidLieTypeIndex.fixedField ⟨.B 3 q, hv⟩))
  exact ⟨hD.of_mulEquiv e.symm, Finite.of_equiv _ e.symm.toEquiv⟩

/-- **(CF_{Q₆,60}) for `Sp₆(2)`.** -/
theorem cfBound_Sp6_2 (q : PrimePower) (hv : (LieTypeIndex.B 3 q).Valid) (hq : q.card = 2) :
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.B 3 q, hv⟩).Group := by
  obtain ⟨hD, hfin⟩ := degreeBound_Sp6_2 q hv hq
  obtain ⟨hp, he⟩ := special_primePower_eq Nat.prime_two one_pos (hq.trans (pow_one 2).symm)
  refine cfBound_lie_of_degreeBound ⟨_, hv⟩ hD ?_
  simp only [lieOrderFormula, tmLieOut, hq, hp, he]
  decide

end ShortestVectorLIP.Degree
