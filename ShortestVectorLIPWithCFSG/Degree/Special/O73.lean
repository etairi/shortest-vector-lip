import CFSG.RankThree.PartTwo.Census.Carrier.SpinBOdd
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut
import ShortestVectorLIP.Groups.Degree.Special.OrthogonalThree
import ShortestVectorLIP.Groups.Degree.Arith.Special

/-!
# (CF_{Q₆,60}) for `O₇(3)` (M10 data plan §5, work package D5)

TauCeti's catalog group `B 3 q`, `q = 3`, is `PΩ₇(3) = Ω₇(3)` (Schur multiplier of order `6`).
The `2³:7 ≤ A₈ ≤ Ω₇(3)` of `Groups/Degree/Special/OrthogonalThree.lean` (affine Frobenius lemma,
toolkit T7) bounds **every** faithful irreducible complex representation of **every** perfect
central extension by `7 = R₆₀(O₇(3))` (`need_O7_3`), so neither the multiplier nor the
family's Heisenberg bound for covers of order prime to `3` is needed.

* `degreeBound_O7_3`: `DegreeBound X 7`, through the library's bridge
  `CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj_odd` to
  `StatedProj (StatedOmega (StatedQuadOdd 3 K))`, `|K| = 3`.
* `cfBound_O7_3`: the field `O7_3` of `CFQ6Inputs`.

## References

* `docs/notes/M10-data-plan.md`, §1.2, §5; `docs/notes/M10-phase0b.md`, Table B.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.Open

/-- **`O₇(3)`: degree at least `7` for every cover** (T7 with `2³:7`). -/
theorem degreeBound_O7_3 (q : PrimePower) (hv : (LieTypeIndex.B 3 q).Valid) (hq : q.card = 3) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.B 3 q, hv⟩).Group 7 := by
  have hpe : q.p = 3 ∧ q.exponent = 1 :=
    Nat.prime_three.pow_eq_iff.mp (q.card_def.symm.trans hq)
  have := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨LieTypeIndex.B 3 q, hv⟩
  let _ : Fintype ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B 3 q, hv⟩) := Fintype.ofFinite _
  have hcard : Fintype.card ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B 3 q, hv⟩) = 3 := by
    rw [Fintype.card_eq_nat_card, ValidLieTypeIndex.card_fixedField]
    change (LieTypeIndex.B 3 q).fieldOrder = 3
    rw [LieTypeIndex.fieldOrder_B, hq]
  have : CharP ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B 3 q, hv⟩) 3 :=
    charP_of_card_eq_prime hcard
  exact (degreeBound_seven_omegaOdd_three
    (N := StatedScalars (Fin 3 ⊕ Fin 3 ⊕ Unit)
      ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B 3 q, hv⟩))
    (fun _ hx => exists_eq_scalar_of_mem_range_scalar hx)).of_mulEquiv
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj_odd 3 q hv
      (by omega) le_rfl).symm

/-- **(CF_{Q₆,60}) for `O₇(3)`** (the field `CFQ6Inputs.O7_3`). -/
theorem cfBound_O7_3 : ∀ (q : PrimePower) (hv : (LieTypeIndex.B 3 q).Valid), q.card = 3 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.B 3 q, hv⟩).Group := by
  intro q hv hq
  have hpe : q.p = 3 ∧ q.exponent = 1 :=
    Nat.prime_three.pow_eq_iff.mp (q.card_def.symm.trans hq)
  have := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨LieTypeIndex.B 3 q, hv⟩
  let _ : Fintype ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B 3 q, hv⟩) := Fintype.ofFinite _
  have : Finite (CFSGIndex.lie ⟨LieTypeIndex.B 3 q, hv⟩).Group := Finite.of_equiv _
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj_odd 3 q hv
      (by omega) le_rfl).symm.toEquiv
  refine cfBound_of_degreeBound (degreeBound_O7_3 q hv hq) ?_
  calc Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.B 3 q, hv⟩).Group)
      ≤ ordBC 3 q.card * outB 3 q.card q.p q.exponent := natCard_mulAut_typeB_le 3 q hv
    _ = ordBC 3 3 * outB 3 3 3 1 := by rw [hq, hpe.1, hpe.2]
    _ ≤ 60 ^ (7 - 1) := need_O7_3.1

end ShortestVectorLIP.Degree
