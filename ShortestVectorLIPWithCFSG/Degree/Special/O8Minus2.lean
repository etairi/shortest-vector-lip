import CFSG.RankThree.PartTwo.Census.Carrier.SpinTDOdd
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut
import ShortestVectorLIP.Groups.Degree.Special.OrthogonalTwo
import ShortestVectorLIP.Groups.Degree.Arith.Special

/-!
# (CF_{Q₆,60}) for `O⁻₈(2) = ²D₄(2)` (M10 data plan §5, work package D5)

TauCeti's catalog group `twistedD 4 q`, `q = 2`, is `PΩ⁻₈(2) = Ω⁻₈(2)`, one of the three arithmetic
exceptions of the family bounds (`docs/notes/CF-arith-handoff.md`: the `²D` bound `q^{2r−6} = 4`
is below `R₆₀ = 6`). The plan's PN `17:8` is not available (`N(17) = 17:4`,
`docs/notes/M10-phase0b.md`, item 1); instead the `2³:7` of
`Groups/Degree/Special/OrthogonalTwo.lean` (affine Frobenius lemma, toolkit T7, inside the
hyperbolic `6`-space, acting trivially on the anisotropic plane) bounds every faithful
irreducible complex representation of every perfect central extension by `7 ≥ 6 = R₆₀`
(`need_O8minus_2`). The Schur multiplier is not used.

* `degreeBound_O8minus_2`: `DegreeBound X 7`, through the library's bridge
  `CFSG.RankThree.PartTwo.Census.Carrier.SpinD.exists_typeTwistedDGroupEquivStatedProj_of_valid`
  to `StatedProj (StatedOmega (StatedQuadMinus 4 K b c))` (any `b`, `c`).
* `cfBound_O8minus_2`: the field `O8minus_2` of `CFQ6Inputs`.

## References

* `docs/notes/M10-data-plan.md`, §1.2, §5; `docs/notes/M10-phase0b.md`, item 1, Table B.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.Open

/-- **`O⁻₈(2)`: degree at least `7` for every cover** (T7 with `2³:7`). -/
theorem degreeBound_O8minus_2 (q : PrimePower) (hv : (LieTypeIndex.twistedD 4 q).Valid)
    (hq : q.card = 2) : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.twistedD 4 q, hv⟩).Group 7 := by
  obtain ⟨b, c, -, ⟨e⟩⟩ :=
    CFSG.RankThree.PartTwo.Census.Carrier.SpinD.exists_typeTwistedDGroupEquivStatedProj_of_valid
      4 q hv
  have :=
    CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨LieTypeIndex.twistedD 4 q, hv⟩
  let _ : Fintype ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.twistedD 4 q, hv⟩) :=
    Fintype.ofFinite _
  have hcard :
      Fintype.card ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.twistedD 4 q, hv⟩) = 2 := by
    rw [Fintype.card_eq_nat_card, ValidLieTypeIndex.card_fixedField]
    change (LieTypeIndex.twistedD 4 q).fieldOrder = 2
    rw [LieTypeIndex.fieldOrder_twistedD, hq]
  have : CharP ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.twistedD 4 q, hv⟩) 2 :=
    charP_of_card_eq_prime hcard
  exact (degreeBound_seven_omegaMinus_four b c
    (N := StatedScalars (Fin 3 ⊕ Fin 3 ⊕ Fin 2)
      ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.twistedD 4 q, hv⟩))
    (fun _ hx => exists_eq_scalar_of_mem_range_scalar hx)).of_mulEquiv e.symm

/-- **(CF_{Q₆,60}) for `O⁻₈(2)`** (the field `CFQ6Inputs.O8minus_2`). -/
theorem cfBound_O8minus_2 : ∀ (q : PrimePower) (hv : (LieTypeIndex.twistedD 4 q).Valid),
    q.card = 2 → CFBound (CFSGIndex.lie ⟨LieTypeIndex.twistedD 4 q, hv⟩).Group := by
  intro q hv hq
  have hpe : q.p = 2 ∧ q.exponent = 1 := Nat.prime_two.pow_eq_iff.mp (q.card_def.symm.trans hq)
  obtain ⟨b, c, -, ⟨e⟩⟩ :=
    CFSG.RankThree.PartTwo.Census.Carrier.SpinD.exists_typeTwistedDGroupEquivStatedProj_of_valid
      4 q hv
  have :=
    CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨LieTypeIndex.twistedD 4 q, hv⟩
  let _ : Fintype ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.twistedD 4 q, hv⟩) :=
    Fintype.ofFinite _
  have : Finite (CFSGIndex.lie ⟨LieTypeIndex.twistedD 4 q, hv⟩).Group :=
    Finite.of_equiv _ e.symm.toEquiv
  refine cfBound_of_degreeBound ((degreeBound_O8minus_2 q hv hq).mono (by norm_num : 6 ≤ 7)) ?_
  calc Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.twistedD 4 q, hv⟩).Group)
      ≤ ordTwistedD 4 q.card * outTwistedD 4 q.card q.exponent :=
        natCard_mulAut_twistedD_le 4 q hv
    _ = ordTwistedD 4 2 * outTwistedD 4 2 1 := by rw [hq, hpe.2]
    _ ≤ 60 ^ (6 - 1) := need_O8minus_2.1

end ShortestVectorLIP.Degree
