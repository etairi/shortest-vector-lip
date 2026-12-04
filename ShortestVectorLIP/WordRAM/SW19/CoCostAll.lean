import ShortestVectorLIP.WordRAM.SW19.CoCostFinal
import ShortestVectorLIP.WordRAM.SW19.CoCostHyper
import ShortestVectorLIP.WordRAM.SW19.CoCostSet2
import ShortestVectorLIP.WordRAM.SW19.CoCostSetFin
import ShortestVectorLIP.Tools.ExtractWitness

/-!
# [SW19, Theorem 17] on the word RAM: the instantiated code (M9, W7)

The word-RAM transitions of the six procedures of [SW19] for a membership code `C` of the oracle
`O` (CL_Point `pointTrans C`, CL_Diag `diagTrans C`, CL_Int `intTrans C`, CL_Hyper `hyperTrans C`,
CL_Set `setTrans C`, CL_Object `objTransFull C = objTrans (objSetFin C)`), their cost facts
(`costProcOK_point`, `costProcOK_diag`, `costProcOK_int`, `costProcOK_hyper`, `costProcOK_set`,
`costProcOK_objFull`), the time certificate of stage W7 (`cost_exists_cert` of
`WordRAM/SW19/CoCostBound.lean`, whose constant `sw19Const C` is read off the proof by
`extract_witness`, `Tools/ExtractWitness.lean`, so that it is a computable term in `C`), and the
assembled contract `CanonLabelingCode` (`sw19CodeOf`, `WordRAM/SW19/CoCode.lean`) with no remaining
parameter: for every membership code `C` (`sw19CodeAllOf C`), and for the Schreier–Sims code
(`sw19CodeAll : CanonLabelingCode sw19Oracle`).
Its program is `Sw19CodeW.program` of the code part of the transitions (proof `rfl`), which depends
only on the membership code: one fixed program. It proves no numbered statement of [SW19] or of the
paper.

## Main results

* `sw19DispFam C`: the transitions of the six procedures; `sw19DispFam_eq`.
* `sw19Const C` and `sw19Const_spec`: the constant of the time bound and its certificate facts;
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

/-- **The constant of the time bound of stage W7** for the transitions `sw19DispFam C`: the
witness of `cost_exists_cert` at the calls facts and the cost facts of the six procedures, read off
its proof by `extract_witness` (a computable term in `C`); `sw19Const_spec` gives `2 ≤ sw19Const C`
and the fuel and time bounds. -/
extract_witness sw19Const (C : MembershipCode O) :=
  cost_exists_cert (sw19DispFam C) costCallsOK_point costCallsOK_diag costCallsOK_int
    costCallsOK_hyper costCallsOK_set costCallsOK_obj (costProcOK_point C) (costProcOK_diag C)
    (costProcOK_int C) (costProcOK_hyper C) (costProcOK_set C)
    (costProcOK_obj (objSetFin C) (costSetFinOK_objSetFin C))

/-- **The time certificate of stage W7** for the transitions `sw19DispFam C`, from the cost facts
of the six procedures, with the constant `sw19Const C`. -/
def sw19CertAll (C : MembershipCode O) : Sw19CodeW.Sw19Cert (sw19DispFam C) where
  c := sw19Const C
  two_le := (sw19Const_spec C).1
  fuel_le := fun X S => (sw19Const_spec C).2.1 X S
  time_le := fun w {_} X ρ S hw hfuel => (sw19Const_spec C).2.2 w X ρ S hw hfuel

/-- **[SW19, Theorem 17] on the word RAM** (`CanonLabelingCode (sw19OracleOf O)`) for the
membership code `C` of `O`. -/
def sw19CodeAllOf (C : MembershipCode O) : CanonLabelingCode (sw19OracleOf O) :=
  sw19CodeOf (sw19DispFam C) (sw19CertAll C)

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
def sw19CodeAll : CanonLabelingCode sw19Oracle :=
  sw19Code (sw19DispFam schreierSimsCode) (sw19CertAll schreierSimsCode)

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
