import ShortestVectorLIP.WordRAM.SW19.CoCostObj
import ShortestVectorLIP.WordRAM.SW19.CoCostCalls
import ShortestVectorLIP.WordRAM.Groups.SchreierSimsW6

/-!
# [SW19, Theorem 17] on the word RAM: the transitions of the six procedures (M9, W7)

The transitions of the six procedures of [SW19] for the membership code `C`, from which the
contract `CanonLabelingCode` of the canonical labeling (`sw19CodeOf`, `WordRAM/SW19/CoCode.lean`)
is assembled with the time certificate of stage W7 in `WordRAM/SW19/CoCostAll.lean`. The
transitions of CL_Point, CL_Diag, CL_Int and CL_Object are fixed (`pointTrans C`, `diagTrans C`,
`intTrans C`, `objTrans sf`) and their cost facts are proved (`WordRAM/SW19/CoCostProcs.lean`,
`CoCostObj.lean`); this file is parametric in the transitions `T₃`, `T₄` of CL_Hyper and CL_Set and
the set-final program `sf` of CL_Object. (The certificate is built in `CoCostAll.lean` from the
instantiated cost facts, whose constant is read off the proofs; a certificate from cost facts of
`T₃`, `T₄`, `sf` given only as propositions would need a choice of the constant.) It proves no
numbered statement of [SW19] or of the paper.

## Main results

* `costDispFam C T₃ T₄ sf`: the transitions of the six procedures.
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

end ShortestVectorLIP.WordRAM.SW19W
