import SingleExponentialLIP.WordRAM.Machine.Step5Tuples5
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples6

/-!
# Step 5 of `Shell_D`: the tuple phase with the implemented routines

The tuple code of Step 5 (`tupleCodeOf`, `WordRAM/Machine/Step5Tuples4.lean`) of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* (§3.3) is built from
the contracts `TupSpec PF MO O G G' D` of three routines. This file plugs in the routines of
`WordRAM/Machine/Step5Tuples5.lean` (the coset `C_w`, `cosetData`, `cosetSpec`) and
`WordRAM/Machine/Step5Tuples6.lean` (the data of a frame, `ctxData`, `ctxSpec`), leaving the table
routine (`MTabData`, `MTabSpec`) as a parameter:

* `tupDataOf K DM` (the code part: a function of the cited codes `K` and of `DM` only) and
  `tupSpecOf K G G' SM` (the contracts);
* `step5Code K G G' SM`, the Step 5 `TransitionCode` for the shared representations
  `LatticeCoW.coRep G G'`, and `codeData_step5Code`: its code part is that of the reference code
  with `tupleDataOf (tupDataOf K DM)`, the same term for every instance.

No numbered statement of the paper is proved here.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace Step5TuplesW

open Algorithm

variable {n n' : ℕ} {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-- **The code part of the tuple phase** with the routines of the coset `C_w` and of the data of
a frame implemented, and a table routine with code part `DM`: a function of `K` and `DM` only. -/
def tupDataOf (K : GlueW.GlueCodes PF MO O) (DM : MTabData) : TupData PF MO O :=
  ⟨K, ctxData K, DM, cosetData K⟩

/-- **The contracts of the tuple phase** for the instance `G`, `G'`, given the contract `SM` of a
table routine with code part `DM`. -/
def tupSpecOf (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {DM : MTabData}
    (SM : MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM) : TupSpec PF MO O G G' (tupDataOf K DM) :=
  ⟨ctxSpec K G G', SM, cosetSpec K G G'⟩

/-- **Step 5 of `Shell_D` on the word RAM** for the shared representations `LatticeCoW.coRep G G'`
(`TransitionCode` of `step5Co PF MO (hermiteOf O) G G'`). -/
def step5Code (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {DM : MTabData}
    (SM : MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM) :
    TransitionCode (LatticeCoW.coRep G G') (step5Co PF MO (LatticeCoW.hermiteOf O) G G') :=
  coRepTransitionCode (tupSpecOf K G G' SM)

/-- `step5Code` is `transitionCode` at the shared representations. -/
theorem step5Code_eq (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {DM : MTabData}
    (SM : MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM) :
    step5Code K G G' SM = transitionCode (Step5CoW.compat_coRep G G') (tupSpecOf K G G' SM) :=
  rfl

/-- **The Step 5 code does not depend on the instance**: its code part is that of the reference
code with `tupleDataOf (tupDataOf K DM)`, a term depending on `K` and `DM` only. -/
theorem codeData_step5Code (K : GlueW.GlueCodes PF MO O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) {DM : MTabData}
    (SM : MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM) :
    TopLevelW.codeData (step5Code K G G' SM) =
      TopLevelW.codeData (Step5TriplesW.transitionCode TopLevelW.refRep_compat5
        (TopLevelW.refTuple PF MO (LatticeCoW.hermiteOf O) (tupleDataOf (tupDataOf K DM)))) :=
  codeData_transitionCode (Step5CoW.compat_coRep G G') (tupSpecOf K G G' SM)

end Step5TuplesW

end SingleExponentialLIP.WordRAM
