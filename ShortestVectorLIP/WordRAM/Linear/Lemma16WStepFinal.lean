import ShortestVectorLIP.WordRAM.Linear.Lemma16WFinal
import ShortestVectorLIP.WordRAM.Linear.Lemma16WStep8

/-!
# Lemma 16 on the word RAM for the final theorem, with the halving step implemented

The balanced split of the final theorem is `h.BS = guardedBS (balancedSplitOf …)` for the cited
results `h : CitedResults` (`Final.lean`; *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors*, Lemma 16). `CitedResults.bsCodeOfStep h SC`
(`WordRAM/Linear/Lemma16WFinal.lean`) gives its word-RAM contract `BalancedSplitCode h.BS` from a
code `SC` of one halving step (Lemma 14). This file supplies that code: the step code
`stepCode h.MC h.CQ h.CF` of `WordRAM/Linear/Lemma16WStep8.lean` (constructive membership, [LST26]
through Lemma 10's action, [LLL82] through Lemma 15's summands). No numbered statement of the paper
is proved here.

* `CitedResults.stepCodeW h : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL`, with
  `stepCodeW_code` (`rfl`: the program `StepW.step h.MC h.CQ h.CF` depends only on the cited codes).
* **`CitedResults.bsCodeW h : BalancedSplitCode h.BS`** (`h.bsCodeOfStep h.stepCodeW`), with
  `bsCodeW_code` (`rfl`: the program is `Lemma16CodeW.program h.lemma10Codes (stepCode h.MC h.CQ
  h.CF) (termCode h.MC)`, independent of the instance and of the Jordan constant).
-/

namespace ShortestVectorLIP.CitedResults

open WordRAM Lemma16W

variable (h : CitedResults)

/-- **The halving step of Lemma 16 on the word RAM for the final theorem** (`stepCode` from the
membership code, the [LST26] code and the [LLL82] code of the cited results). -/
noncomputable def stepCodeW : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL :=
  stepCode h.MC h.CQ h.CF

/-- **The program of `h.stepCodeW`** depends only on the cited codes (`rfl`). -/
theorem stepCodeW_code : h.stepCodeW.code = StepW.step h.MC h.CQ h.CF :=
  rfl

/-- **Lemma 16 on the word RAM for the final theorem** (`BalancedSplitCode h.BS`), with the halving
step implemented: `h.bsCodeOfStep h.stepCodeW`. -/
noncomputable def bsCodeW : BalancedSplitCode h.BS :=
  h.bsCodeOfStep h.stepCodeW

/-- **The program of `h.bsCodeW`** depends only on the cited codes (`rfl`). -/
theorem bsCodeW_code :
    h.bsCodeW.code = Lemma16CodeW.program h.lemma10Codes (stepCode h.MC h.CQ h.CF) (termCode h.MC) :=
  rfl

end ShortestVectorLIP.CitedResults
