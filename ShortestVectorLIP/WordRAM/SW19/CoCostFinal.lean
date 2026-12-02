import ShortestVectorLIP.WordRAM.SW19.CoCostObj
import ShortestVectorLIP.WordRAM.SW19.CoCostCalls
import ShortestVectorLIP.WordRAM.Groups.SchreierSimsW6

/-!
# [SW19, Theorem 17] on the word RAM: the assembled code with its time certificate (M9, W7)

The contract `CanonLabelingCode` of the canonical labeling of [SW19] (`sw19CodeOf`,
`WordRAM/SW19/CoCode.lean`) from the word-RAM transitions of the six procedures and the time
certificate of stage W7 (`costCert`, `WordRAM/SW19/CoCostBound.lean`). The transitions of CL_Point,
CL_Diag, CL_Int and CL_Object are fixed (`pointTrans C`, `diagTrans C`, `intTrans C`, `objTrans sf`)
and their cost facts are proved (`WordRAM/SW19/CoCostProcs.lean`, `CoCostObj.lean`); this file is
parametric in the transitions `T₃`, `T₄` of CL_Hyper and CL_Set, the set-final program `sf` of
CL_Object, and their cost facts. It proves no numbered statement of [SW19] or of the paper.

## Main results

* `costDispFam C T₃ T₄ sf`: the transitions of the six procedures.
* **`sw19CodeOfCost`**: `CanonLabelingCode (sw19OracleOf O)` from the membership code `C` of `O`,
  `T₃`, `T₄`, `sf` and the cost facts `CostProcOK` of `T₃`, `T₄` and `CostSetFinOK sf`;
  `sw19CodeOfCost_code` (proof `rfl`): its program is `Sw19CodeW.program` of the code part of
  the transitions only (one fixed program).
* **`sw19CodeCost`**: the same for `O = schreierSimsOracle` and `C = schreierSimsCode`
  (`CanonLabelingCode sw19Oracle`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open ShortestVectorLIP.WordRAM Algorithm Algorithm.SW19

variable {O : MembershipOracle}

/-- **The transitions of the six procedures** for the membership code `C`: CL_Point, CL_Diag,
CL_Int and CL_Object (with the set-final program `sf`) fixed, CL_Hyper and CL_Set given. -/
def costDispFam (C : MembershipCode O) (T₃ : ProcTrans 3 (hyperProc O).co)
    (T₄ : ProcTrans 4 (setProc O).co) (sf : ObjSetFin O) :
    DispFam (pointProc O) (diagProc O) (intProc O) (hyperProc O) (setProc O) (objProc O) :=
  ⟨pointTrans C, diagTrans C, intTrans C, T₃, T₄, objTrans sf⟩

/-- **The time certificate of the assembled transitions**, from the cost facts of CL_Hyper, CL_Set
and the set-final program of CL_Object (those of the other procedures are proved). -/
noncomputable def costCertOf (C : MembershipCode O) (T₃ : ProcTrans 3 (hyperProc O).co)
    (T₄ : ProcTrans 4 (setProc O).co) (sf : ObjSetFin O)
    (h₃ : CostProcOK O (hyperProc O).bound T₃) (h₄ : CostProcOK O (setProc O).bound T₄)
    (hsf : CostSetFinOK sf) : Sw19CodeW.Sw19Cert (costDispFam C T₃ T₄ sf) :=
  costCert (costDispFam C T₃ T₄ sf) costCallsOK_point costCallsOK_diag costCallsOK_int
    costCallsOK_hyper costCallsOK_set costCallsOK_obj (costProcOK_point C) (costProcOK_diag C)
    (costProcOK_int C) h₃ h₄ (costProcOK_obj sf hsf)

/-- **[SW19, Theorem 17] on the word RAM** (`CanonLabelingCode (sw19OracleOf O)`), for the
membership code `C` of `O`, from the transitions of CL_Hyper and CL_Set, the set-final program of
CL_Object and their cost facts. -/
noncomputable def sw19CodeOfCost (C : MembershipCode O) (T₃ : ProcTrans 3 (hyperProc O).co)
    (T₄ : ProcTrans 4 (setProc O).co) (sf : ObjSetFin O)
    (h₃ : CostProcOK O (hyperProc O).bound T₃) (h₄ : CostProcOK O (setProc O).bound T₄)
    (hsf : CostSetFinOK sf) : CanonLabelingCode (sw19OracleOf O) :=
  sw19CodeOf (costDispFam C T₃ T₄ sf) (costCertOf C T₃ T₄ sf h₃ h₄ hsf)

/-- **One fixed program**: the program of `sw19CodeOfCost` is `Sw19CodeW.program` of the code part
of the transitions, independent of the certificate (proof `rfl`). -/
theorem sw19CodeOfCost_code (C : MembershipCode O) (T₃ : ProcTrans 3 (hyperProc O).co)
    (T₄ : ProcTrans 4 (setProc O).co) (sf : ObjSetFin O)
    (h₃ : CostProcOK O (hyperProc O).bound T₃) (h₄ : CostProcOK O (setProc O).bound T₄)
    (hsf : CostSetFinOK sf) :
    (sw19CodeOfCost C T₃ T₄ sf h₃ h₄ hsf).code =
      Sw19CodeW.program (Sw19CodeW.codeD (costDispFam C T₃ T₄ sf)) :=
  rfl

/-- **The word-RAM code of [SW19] with Schreier–Sims membership** (`CanonLabelingCode sw19Oracle`),
from the transitions of CL_Hyper and CL_Set, the set-final program of CL_Object and their cost
facts. -/
noncomputable def sw19CodeCost (T₃ : ProcTrans 3 (hyperProc schreierSimsOracle).co)
    (T₄ : ProcTrans 4 (setProc schreierSimsOracle).co) (sf : ObjSetFin schreierSimsOracle)
    (h₃ : CostProcOK schreierSimsOracle (hyperProc schreierSimsOracle).bound T₃)
    (h₄ : CostProcOK schreierSimsOracle (setProc schreierSimsOracle).bound T₄)
    (hsf : CostSetFinOK sf) : CanonLabelingCode sw19Oracle :=
  sw19Code (costDispFam schreierSimsCode T₃ T₄ sf) (costCertOf schreierSimsCode T₃ T₄ sf h₃ h₄ hsf)

end ShortestVectorLIP.WordRAM.SW19W
