import ShortestVectorLIP.WordRAM.SW19.CoCostFinal
import ShortestVectorLIP.WordRAM.SW19.CoCostHyper
import ShortestVectorLIP.WordRAM.SW19.CoCostSet2
import ShortestVectorLIP.WordRAM.SW19.CoCostSetFin

/-!
# [SW19, Theorem 17] on the word RAM: the instantiated code (M9, W7)

The word-RAM transitions of the six procedures of [SW19] for a membership code `C` of the oracle
`O` (CL_Point `pointTrans C`, CL_Diag `diagTrans C`, CL_Int `intTrans C`, CL_Hyper `hyperTrans C`,
CL_Set `setTrans C`, CL_Object `objTransFull C = objTrans (objSetFin C)`), their cost facts
(`costProcOK_point`, `costProcOK_diag`, `costProcOK_int`, `costProcOK_hyper`, `costProcOK_set`,
`costProcOK_objFull`), and the assembled contract `CanonLabelingCode` of
`WordRAM/SW19/CoCostFinal.lean` with no remaining parameter: for every membership code `C`
(`sw19CodeAllOf C`), and for the Schreier–Sims code (`sw19CodeAll : CanonLabelingCode sw19Oracle`).
Its program is `Sw19CodeW.program` of the code part of the transitions (proof `rfl`), which depends
only on the membership code: one fixed program. It proves no numbered statement of [SW19] or of the
paper.

## Main results

* `sw19DispFam C`: the transitions of the six procedures; `sw19DispFam_eq`.
* `sw19CertAll C`: the time certificate `Sw19CodeW.Sw19Cert (sw19DispFam C)` of stage W7.
* **`sw19CodeAllOf C : CanonLabelingCode (sw19OracleOf O)`**, `sw19CodeAllOf_code` (proof `rfl`).
* **`sw19CodeAll : CanonLabelingCode sw19Oracle`** (`O = schreierSimsOracle`,
  `C = schreierSimsCode`), `sw19CodeAll_code` (proof `rfl`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

variable {O : MembershipOracle}

/-- **The word-RAM transitions of the six procedures** of [SW19] for the membership code `C`. -/
def sw19DispFam (C : MembershipCode O) :
    DispFam (pointProc O) (diagProc O) (intProc O) (hyperProc O) (setProc O) (objProc O) :=
  costDispFam C (hyperTrans C) (setTrans C) (objSetFin C)

/-- The transitions, spelled out (proof `rfl`). -/
theorem sw19DispFam_eq (C : MembershipCode O) :
    sw19DispFam C =
      ⟨pointTrans C, diagTrans C, intTrans C, hyperTrans C, setTrans C, objTransFull C⟩ :=
  rfl

/-- **The time certificate of stage W7** for the transitions `sw19DispFam C`, from the cost facts
of the six procedures. -/
noncomputable def sw19CertAll (C : MembershipCode O) : Sw19CodeW.Sw19Cert (sw19DispFam C) :=
  costCertOf C (hyperTrans C) (setTrans C) (objSetFin C) (costProcOK_hyper C) (costProcOK_set C)
    (costSetFinOK_objSetFin C)

/-- **[SW19, Theorem 17] on the word RAM** (`CanonLabelingCode (sw19OracleOf O)`) for the
membership code `C` of `O`. -/
noncomputable def sw19CodeAllOf (C : MembershipCode O) : CanonLabelingCode (sw19OracleOf O) :=
  sw19CodeOfCost C (hyperTrans C) (setTrans C) (objSetFin C) (costProcOK_hyper C)
    (costProcOK_set C) (costSetFinOK_objSetFin C)

/-- **One fixed program**: the program of `sw19CodeAllOf C` is `Sw19CodeW.program` of the code part
of the transitions `sw19DispFam C` (proof `rfl`). -/
theorem sw19CodeAllOf_code (C : MembershipCode O) :
    (sw19CodeAllOf C).code = Sw19CodeW.program (Sw19CodeW.codeD (sw19DispFam C)) :=
  rfl

/-- The code is assembled from the certificate `sw19CertAll C` (proof `rfl`). -/
theorem sw19CodeAllOf_eq (C : MembershipCode O) :
    sw19CodeAllOf C = sw19CodeOf (sw19DispFam C) (sw19CertAll C) :=
  rfl

/-- **The word-RAM code of [SW19] with Schreier–Sims membership** (`CanonLabelingCode sw19Oracle`),
with all six procedures and their cost facts instantiated. -/
noncomputable def sw19CodeAll : CanonLabelingCode sw19Oracle :=
  sw19CodeCost (hyperTrans schreierSimsCode) (setTrans schreierSimsCode)
    (objSetFin schreierSimsCode) (costProcOK_hyper schreierSimsCode)
    (costProcOK_set schreierSimsCode) (costSetFinOK_objSetFin schreierSimsCode)

/-- **One fixed program**: the program of `sw19CodeAll` is `Sw19CodeW.program` of the code part of
the transitions `sw19DispFam schreierSimsCode` (proof `rfl`). -/
theorem sw19CodeAll_code :
    sw19CodeAll.code = Sw19CodeW.program (Sw19CodeW.codeD (sw19DispFam schreierSimsCode)) :=
  rfl

/-- The code is assembled from the certificate `sw19CertAll schreierSimsCode` (proof `rfl`). -/
theorem sw19CodeAll_eq :
    sw19CodeAll = sw19Code (sw19DispFam schreierSimsCode) (sw19CertAll schreierSimsCode) :=
  rfl

end ShortestVectorLIP.WordRAM.SW19W
