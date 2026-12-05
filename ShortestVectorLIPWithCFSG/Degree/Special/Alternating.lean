import CFSG.Quasithin.H13.KG14726Alt
import CFSG.LargeExtraspecial.S12TriG2
import ShortestVectorLIP.Groups.Degree.Special.Alternating

/-!
# (CF_{Q₆,60}) for `A₅` and `A₆` (M10 data plan §5, rows `A₅`, `A₆`)

TauCeti's catalog groups for the alternating groups of degree `5` and `6` are
`alternatingGroup (Fin 5)` and `alternatingGroup (Fin 6)` (`CFSGIndex.alternating n _`). The
classification-free arguments are in `Groups/Degree/Special/Alternating.lean`; here AxiomMath/CFSG
supplies the orders of the automorphism groups:

* `|Aut A₅| = 5! = 120` (`CFSG.Quasithin.H13.KG14726.card_mulAut_alternatingGroup`);
* `|Aut A₆| ≤ 1440` (`CFSG.LargeExtraspecial.S12Tri.card_mulAut_alternatingGroup_six_le`).

## Main results

* `cfBound_A5 : CFBound (alternatingGroup (Fin 5))` (degree `2` by the stabilizer argument for
  `SL₂(5)`, degree `≥ 3` by `|Aut A₅| ≤ 60²`).
* `cfBound_A6 : CFBound (alternatingGroup (Fin 6))` (`DegreeBound 3`, `|Aut A₆| ≤ 60²`).
-/

namespace ShortestVectorLIP.Degree

/-- **(CF_{Q₆,60}) for `A₅`.** -/
theorem cfBound_A5 : CFBound (alternatingGroup (Fin 5)) :=
  cfBound_alternatingGroup_five_of_card_mulAut_le (by
    rw [CFSG.Quasithin.H13.KG14726.card_mulAut_alternatingGroup (by norm_num) (by norm_num)]
    decide)

/-- **(CF_{Q₆,60}) for `A₆`.** -/
theorem cfBound_A6 : CFBound (alternatingGroup (Fin 6)) :=
  cfBound_alternatingGroup_six_of_card_mulAut_le
    (CFSG.LargeExtraspecial.S12Tri.card_mulAut_alternatingGroup_six_le.trans (by norm_num))

end ShortestVectorLIP.Degree
