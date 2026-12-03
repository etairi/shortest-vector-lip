import ShortestVectorLIP.WordRAM.KL90.PNSWTestAct
import ShortestVectorLIP.WordRAM.KL90.PNSWStep3
import ShortestVectorLIP.WordRAM.KL90.PNSWStep4
import ShortestVectorLIP.WordRAM.KL90.PNSWStep6
import ShortestVectorLIP.WordRAM.KL90.PNSWLoopCost

/-!
# [KL90] stage W4 on the word RAM: the concrete program of Luks's simplicity test

The TEST_ACTION codes of Luks's simplicity test (`Algorithm/KL90/PNSRound.lean`, Luk87, p. 95)
as instances of the generic `TestActW.testCode` (`PNSWTestAct.lean`): on points (`finRep`, Step 1),
on sets of pairs (`finsetPairRep`, Step 4), on cosets (`permRep` with `cosetEqCode C`, Step 5) and on
sets of points (`finsetRep`, Step 6); the codes of Steps 2–7 and of one round; and the program
`PnsW.program (roundCode C) C` of Luks's test (`PNSWLoop.lean`). The programs depend only on the
membership code `C` (one fixed program). No result of the paper is proved here.

## Main definitions

* `PnsConcreteW.ptTest C`, `pairSetTest C`, `cosetTest C`, `setTest C` (TEST_ACTION codes);
* `PnsConcreteW.restCode C : PnsRestCode O`, `PnsConcreteW.roundCode C : PnsRoundCode O`;
* `PnsConcreteW.program C` and `program_eq` (rfl), the round code's `code` (rfl).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90 PairStabW
open scoped Pointwise

namespace PnsConcreteW

variable {O : MembershipOracle} (C : MembershipCode O)

/-- TEST_ACTION on points (Step 1 of a round). -/
def ptTest : PnsRoundW.PtTestCode O :=
  TestActW.testCode finActCode finEqCode C (fun _ _ => rfl) (fun _ => rfl)

/-- TEST_ACTION on sets of pairs (Step 4). -/
def pairSetTest : PairSetTestCode O :=
  TestActW.testCode finsetPairActCode finsetPairEqCode C (fun _ _ => rfl) (fun _ => rfl)

/-- TEST_ACTION on cosets (Step 5). -/
def cosetTest : CosetTestCode O :=
  TestActW.testCode elemActCode (cosetEqCode C) C (fun _ _ => rfl) (fun _ => rfl)

/-- TEST_ACTION on sets of points (Step 6). -/
def setTest : SetTestCode O :=
  TestActW.testCode finsetActCode finsetEqCode C (fun _ _ => rfl) (fun _ => rfl)

/-- **Steps 2–7 of a round.** -/
def restCode : PnsRestCode O :=
  PnsRestW.restCode C (PnsStep3W.stepCode C) (PnsStep4W.stepCode C (pairSetTest C))
    (PnsStep5W.stepCode C (cosetTest C)) (PnsStep6W.stepCode (setTest C))

/-- **One round of Luks's simplicity test.** -/
def roundCode : PnsRoundCode O := PnsRoundW.roundCode (ptTest C) (restCode C) C

/-- **The program of Luks's simplicity test** (`pns O T`). -/
abbrev program : Code .standard (14 + (PnsTransW.pnsCodeData (roundCode C)).r + 16 + PnsW.eb C) :=
  PnsW.program (roundCode C) C

/-- The round code is one fixed program built from `C`. -/
theorem roundCode_code :
    (roundCode C).code = PnsRoundW.code (ptTest C) (restCode C) C := rfl

/-- Steps 2–7 are one fixed program built from `C`. -/
theorem restCode_code :
    (restCode C).code = PnsRestW.code C (PnsStep3W.stepCode C)
      (PnsStep4W.stepCode C (pairSetTest C)) (PnsStep5W.stepCode C (cosetTest C))
      (PnsStep6W.stepCode (setTest C)) := rfl

end PnsConcreteW

end ShortestVectorLIP.WordRAM.KL90W
