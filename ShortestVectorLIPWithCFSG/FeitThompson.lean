import ShortestVectorLIP.Cited.GroupFacts
import CFSG.FeitThompson.OddOrderTheorem

/-!
# The Feit–Thompson theorem (AxiomMath/CFSG)

`FeitThompson` (`Cited/GroupFacts.lean`), a hypothesis of the default build through
`CFSGConsequences`, is AxiomMath's `CFSG.FeitThompson.isSolvable_of_odd_natCard` (module
`CFSG.FeitThompson.OddOrderTheorem` of AxiomMath/CFSG, commit `b74053f`) at universe `0`: every
finite group of odd order is solvable.

## Main results

* `feitThompson_holds`: the Feit–Thompson theorem.
-/

namespace ShortestVectorLIP

/-- **The Feit–Thompson theorem**: every finite group of odd order is solvable
(AxiomMath/CFSG, `CFSG.FeitThompson.isSolvable_of_odd_natCard`). -/
theorem feitThompson_holds : FeitThompson := fun G _ _ hG =>
  CFSG.FeitThompson.isSolvable_of_odd_natCard G hG

end ShortestVectorLIP
