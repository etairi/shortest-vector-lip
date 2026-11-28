import SingleExponentialLIP.WordRAM.Linear.Lemma16WCode
import SingleExponentialLIP.WordRAM.Linear.Lemma16WTerm2

/-!
# Lemma 16 on the word RAM for the final theorem

The balanced split of the final theorem is `h.BS = guardedBS (balancedSplitOf …)` for the cited
results `h : CitedResults` (`Final.lean`; *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors*, Lemma 16). This file specializes the word-RAM contract
`Lemma16CodeW.balancedSplitCodeOf` of `WordRAM/Linear/Lemma16WCode.lean` to `h.BS`, relative to a
step code and a terminal code (`WordRAM/Linear/Lemma16WLoop.lean`). No numbered statement of the
paper is proved here.

* **`CitedResults.bsCode h SC TC : BalancedSplitCode h.BS`**, from the codes of Lemma 10
  `h.lemma10Codes`, [KP89], the chosen Jordan constant `h.jordanConst`, [HM16], [GK00], [Rob24];
* `CitedResults.bsCode_code`: its program is `Lemma16CodeW.program h.lemma10Codes SC TC` (`rfl`), so
  it does not depend on the instance nor on the Jordan constant.
* **`CitedResults.bsCodeOfStep h SC`**: the same with the terminal code `termCode h.MC`
  (`WordRAM/Linear/Lemma16WTerm2.lean`), so only the step code `SC` remains a parameter;
  `bsCodeOfStep_code` (`rfl`).
-/

namespace SingleExponentialLIP.CitedResults

open WordRAM Lemma16W

variable (h : CitedResults)

/-- **Lemma 16 on the word RAM for the final theorem** (`BalancedSplitCode h.BS`), relative to a
step code `SC` and a terminal code `TC`. -/
noncomputable def bsCode (SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL)
    (TC : TermCode h.MO) : BalancedSplitCode h.BS :=
  Lemma16CodeW.balancedSplitCodeOf h.lemma10Codes SC TC h.kovacsPraeger h.jordanConst
    h.jordanConst_spec h.halasiMaroti h.guralnickKantor h.robinson

/-- **The program of `h.bsCode`** is `Lemma16CodeW.program h.lemma10Codes SC TC` (`rfl`): it depends
only on the cited codes and the two codes `SC`, `TC`. -/
theorem bsCode_code (SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) (TC : TermCode h.MO) :
    (h.bsCode SC TC).code = Lemma16CodeW.program h.lemma10Codes SC TC :=
  rfl

/-- **Lemma 16 on the word RAM for the final theorem, relative to the halving step only**: `h.bsCode`
with the terminal code `termCode h.MC` (from the membership code). -/
noncomputable def bsCodeOfStep (SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) :
    BalancedSplitCode h.BS :=
  h.bsCode SC (termCode h.MC)

/-- The program of `h.bsCodeOfStep SC` depends only on the cited codes and `SC` (`rfl`). -/
theorem bsCodeOfStep_code (SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) :
    (h.bsCodeOfStep SC).code = Lemma16CodeW.program h.lemma10Codes SC (termCode h.MC) :=
  rfl

end SingleExponentialLIP.CitedResults
