import CFSG.RankThree.PartTwo.Census.Carrier.SpinDOdd
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut
import ShortestVectorLIP.Groups.Degree.Special.OrthogonalTwo
import ShortestVectorLIP.Groups.Degree.Arith.Special

/-!
# (CF_{Q₆,60}) for `O⁺₈(2)` (M10 data plan §5, work package D5)

TauCeti's catalog group `D 4 q`, `q = 2`, is `PΩ⁺₈(2) = Ω⁺₈(2)`. Its covers (Schur multiplier
`2²`) need no case distinction: the `2³:7` of `Groups/Degree/Special/OrthogonalTwo.lean`
(affine Frobenius lemma, toolkit T7) bounds **every** faithful irreducible complex representation
of **every** perfect central extension by `7 = R₆₀(O⁺₈(2))` (`Arith/Special.lean`,
`need_O8plus_2`), so the multiplier is not used.

* `degreeBound_O8plus_2`: `DegreeBound X 7`, through the library's bridge
  `CFSG.RankThree.PartTwo.Census.Carrier.SpinD.typeDGroupEquivStatedProj_of_valid` to
  `StatedProj (StatedOmega (StatedQuadPlus 4 K))`, `K` the field of definition (`|K| = 2`).
* `cfBound_O8plus_2`: the field `O8plus_2` of `CFQ6Inputs`
  (`ShortestVectorLIPWithCFSG/Degree/Assembly/Inputs.lean`), with `|Aut X| ≤ |X| · tmLieOut`
  (`natCard_mulAut_typeD_le`) and `need_O8plus_2`.

## References

* `docs/notes/M10-data-plan.md`, §1.2, §5; `docs/notes/M10-phase0b.md`, Table B.
-/

namespace ShortestVectorLIP.Degree

open TauCeti CFSG.Open

/-- **`O⁺₈(2)`: degree at least `7` for every cover** (T7 with `2³:7`). -/
theorem degreeBound_O8plus_2 (q : PrimePower) (hv : (LieTypeIndex.D 4 q).Valid)
    (hq : q.card = 2) : DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.D 4 q, hv⟩).Group 7 := by
  have := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨LieTypeIndex.D 4 q, hv⟩
  let _ : Fintype ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.D 4 q, hv⟩) := Fintype.ofFinite _
  have hcard : Fintype.card ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.D 4 q, hv⟩) = 2 := by
    rw [Fintype.card_eq_nat_card, ValidLieTypeIndex.card_fixedField]
    change (LieTypeIndex.D 4 q).fieldOrder = 2
    rw [LieTypeIndex.fieldOrder_D, hq]
  have : CharP ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.D 4 q, hv⟩) 2 :=
    charP_of_card_eq_prime hcard
  exact (degreeBound_seven_omegaPlus_four
    (N := StatedScalars (Fin 4 ⊕ Fin 4) ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.D 4 q, hv⟩))
    (fun _ hx => exists_eq_scalar_of_mem_range_scalar hx)).of_mulEquiv
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinD.typeDGroupEquivStatedProj_of_valid 4 q hv).symm

/-- **(CF_{Q₆,60}) for `O⁺₈(2)`** (the field `CFQ6Inputs.O8plus_2`). -/
theorem cfBound_O8plus_2 : ∀ (q : PrimePower) (hv : (LieTypeIndex.D 4 q).Valid), q.card = 2 →
    CFBound (CFSGIndex.lie ⟨LieTypeIndex.D 4 q, hv⟩).Group := by
  intro q hv hq
  have hpe : q.p = 2 ∧ q.exponent = 1 := Nat.prime_two.pow_eq_iff.mp (q.card_def.symm.trans hq)
  have := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨LieTypeIndex.D 4 q, hv⟩
  let _ : Fintype ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.D 4 q, hv⟩) := Fintype.ofFinite _
  have : Finite (CFSGIndex.lie ⟨LieTypeIndex.D 4 q, hv⟩).Group := Finite.of_equiv _
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinD.typeDGroupEquivStatedProj_of_valid 4 q
      hv).symm.toEquiv
  refine cfBound_of_degreeBound (degreeBound_O8plus_2 q hv hq) ?_
  calc Nat.card (MulAut (CFSGIndex.lie ⟨LieTypeIndex.D 4 q, hv⟩).Group)
      ≤ ordD 4 q.card * outD 4 q.card q.exponent := natCard_mulAut_typeD_le 4 q hv
    _ = ordD 4 2 * outD 4 2 1 := by rw [hq, hpe.2]
    _ ≤ 60 ^ (7 - 1) := need_O8plus_2.1

end ShortestVectorLIP.Degree
