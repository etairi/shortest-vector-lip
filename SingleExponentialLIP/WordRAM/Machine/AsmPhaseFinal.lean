import SingleExponentialLIP.WordRAM.Machine.AsmPhaseAll
import SingleExponentialLIP.WordRAM.Linear.Lemma16WFinal

/-!
# Lemma 18 on the word RAM for the final theorem

The phases of the assembly (`AsmPhaseW.phasesOf`, `Machine/AsmPhaseAll.lean`) for the cited results
`h : CitedResults` (`Final.lean`; Lemma 18 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors*, §5.2), relative to a halving-step code `SC` of Lemma 16
(`WordRAM/Linear/Lemma16WFinal.lean`). No numbered statement of the paper is proved here.

* **`CitedResults.phases h SC : AsmCoW.Phases h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O)`**: the
  phases with the normal form code `h.CH`, the membership code `h.MC`, the gluing codes
  `h.glueCodes` and the balanced split code `h.bsCodeOfStep SC`; `phases_eq` (`rfl`).
* **`CitedResults.asmCode h SC`**: the assembly code `AsmCoW.assemblyCodeOfPhases (h.phases SC)`;
  `asmCode_code`: its program is `AsmCoW.Inst.program (AsmCoW.transitionData (h.phases SC))`
  (`rfl`).
-/

namespace SingleExponentialLIP.CitedResults

open WordRAM Lemma16W

variable (h : CitedResults)

/-- **The phases of the assembly for the final theorem**, relative to a halving-step code `SC`. -/
noncomputable def phases (SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) :
    AsmCoW.Phases h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O) :=
  AsmPhaseW.phasesOf h.CH h.MC h.glueCodes (h.bsCodeOfStep SC)

/-- The phases of the final theorem are `phasesOf` at the cited codes. -/
theorem phases_eq (SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) :
    h.phases SC = AsmPhaseW.phasesOf h.CH h.MC h.glueCodes (h.bsCodeOfStep SC) :=
  rfl

/-- **Lemma 18 on the word RAM for the final theorem**, relative to a halving-step code `SC`: the
assembly code of `h.phases SC`. -/
noncomputable def asmCode (SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) :
    Step4CoW.AssemblyCode h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O) :=
  AsmCoW.assemblyCodeOfPhases (h.phases SC)

/-- The program of `h.asmCode SC` depends only on the cited codes and `SC` (`rfl`). -/
theorem asmCode_code (SC : StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) :
    (h.asmCode SC).code = AsmCoW.Inst.program (AsmCoW.transitionData (h.phases SC)) :=
  rfl

end SingleExponentialLIP.CitedResults
