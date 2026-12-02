import ShortestVectorLIP.WordRAM.SW19.CoCostBound
import ShortestVectorLIP.WordRAM.SW19.CoHyper

/-!
# [SW19, Lemmas 12, 15] on the word RAM: the calls facts of CL_Hyper and CL_Set (M9, W7)

The calls facts `CostCallsOK` (`WordRAM/SW19/CoCostBound.lean`) of the Level-F coroutines of
CL_Hyper (`hyperProc`, `WordRAM/SW19/CoHyper.lean`) and CL_Set (`setProc`,
`WordRAM/SW19/CoSet.lean`): they issue exactly F8's requests `sw19Calls` (`calls_hyperCo`,
`calls_setCo_eq_sw19Calls`). Their cost facts `CostProcOK` need the word-RAM transitions, which are
written elsewhere. It proves no numbered statement of [SW19] or of the paper.

## Main results

* `costCallsOK_hyper`, `costCallsOK_set`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

variable {O : MembershipOracle}

/-- **The calls of CL_Hyper** are the exact requests. -/
theorem costCallsOK_hyper : CostCallsOK O 3 (hyperProc O).co (hyperProc O).bound := by
  intro f r hr
  cases r with
  | hyper N x D => exact calls_hyperCo f N x D
  | point N v D => simp [Req.rank] at hr
  | diag n A D => simp [Req.rank] at hr
  | int N T D => simp [Req.rank] at hr
  | set N x D => simp [Req.rank] at hr
  | obj N X D => simp [Req.rank] at hr

/-- **The calls of CL_Set** are the exact requests. -/
theorem costCallsOK_set : CostCallsOK O 4 (setProc O).co (setProc O).bound := by
  intro f r hr
  cases r with
  | set N x D => exact calls_setCo_eq_sw19Calls f N x D
  | point N v D => simp [Req.rank] at hr
  | diag n A D => simp [Req.rank] at hr
  | int N T D => simp [Req.rank] at hr
  | hyper N x D => simp [Req.rank] at hr
  | obj N X D => simp [Req.rank] at hr

end ShortestVectorLIP.WordRAM.SW19W
