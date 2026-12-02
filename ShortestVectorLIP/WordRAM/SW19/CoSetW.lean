import ShortestVectorLIP.WordRAM.SW19.CoSetStart12C

/-!
# [SW19, Lemma 15] on the word RAM: the transitions of CL_Set (M9, W5)

`setTrans C : ProcTrans 4 (setCo O)`, for the oracle `O` of the membership code `C`: the states
`setStateRep O` (`WordRAM/SW19/CoSetLayout.lean`), the first transition `SetStartW.startCode C`
(`SetStartW.exec`, `WordRAM/SW19/CoSetStart12C.lean`) and the resumption
`SetResumeW.resumeCode C` (`SetResumeW.resume_exec`, `WordRAM/SW19/CoSetResume.lean`), both run on
one register file of `7 + (rkS C + rkR C)` registers through the embeddings `regEmb` (the roles
`0–6` fixed, `citedRun_regEmb`). It proves no numbered statement of [SW19] or of the paper.

* `setTrans_codeData`: one fixed program (the codes depend only on `C`).
* `setTrans_startTime`, `setTrans_resumeTime`: the bounds `SetStartW.startCost C x` and
  `SetResumeW.resumeCost C s a`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace CoSet

variable {O : MembershipOracle}

/-- The registers of the transitions of CL_Set beyond the seven roles. -/
abbrev setRk (C : MembershipCode O) : ℕ := SetStartW.rkS C + SetResumeW.rkR C

theorem rkS_le_setRk (C : MembershipCode O) : SetStartW.rkS C ≤ setRk C :=
  Nat.le_add_right _ _

theorem rkR_le_setRk (C : MembershipCode O) : SetResumeW.rkR C ≤ setRk C :=
  Nat.le_add_left _ _

/-- The first transition of CL_Set on the joint register file. -/
def setStartCode (C : MembershipCode O) : Code .standard (7 + setRk C) :=
  (SetStartW.startCode C).rename (regEmb (rkS_le_setRk C))

/-- The resumption of CL_Set on the joint register file. -/
def setResumeCode (C : MembershipCode O) : Code .standard (7 + setRk C) :=
  (SetResumeW.resumeCode C).rename (regEmb (rkR_le_setRk C))

/-- **The first transition of CL_Set on the joint register file**, in the shape of
`ProcTrans.exec_start`. -/
theorem setStart_exec (C : MembershipCode O) {w : ℕ} (x : Data (7 + setRk C)) {f N : ℕ}
    {xs : SetInst N} {D : LCoset N} (hw : 2 ≤ w) (hbeta : x.regs coBeta = radix w)
    (hhalf : x.regs coHalf = w / 2) (hf : x.regs coFr = f)
    (hq : CoReqAt w x.mem (x.regs coPa) (.set N xs D) f)
    (hfit : Fits w (f + SetStartW.startCost C xs)) :
    CitedRun w (setStartCode C) x coFr [coEnv, coBeta, coHalf] f (SetStartW.startCost C xs)
      fun y => GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes)
        (setCoStart O (.set N xs D)) (y.regs coFr) :=
  citedRun_regEmb (rkS_le_setRk C)
    (P := fun m p q => GYieldAt coRep (setStateRep O) w m p (setCoStart O (.set N xs D)) q)
    (SetStartW.exec C hw (x.comap (regEmb (rkS_le_setRk C))) hbeta hhalf hf hq hfit)

/-- **The resumption of CL_Set on the joint register file**, in the shape of
`ProcTrans.exec_resume`. -/
theorem setResume_exec (C : MembershipCode O) {w : ℕ} (x : Data (7 + setRk C)) {f : ℕ}
    {s : SetCoSt} {a : Ans} (hw : 2 ≤ w) (hbeta : x.regs coBeta = radix w)
    (hhalf : x.regs coHalf = w / 2) (hf : x.regs coFr = f)
    (hs : (setStateRep O).At w x.mem (x.regs coPa) s f) (ha : CoAnsAt w x.mem (x.regs coPb) a f)
    (hfit : Fits w (f + SetResumeW.resumeCost C s a)) :
    CitedRun w (setResumeCode C) x coFr [coEnv, coBeta, coHalf] f (SetResumeW.resumeCost C s a)
      fun y => GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes) (setCoResume O s a)
        (y.regs coFr) :=
  citedRun_regEmb (rkR_le_setRk C)
    (P := fun m p q => GYieldAt coRep (setStateRep O) w m p (setCoResume O s a) q)
    (SetResumeW.resume_exec C hw (x.comap (regEmb (rkR_le_setRk C))) hbeta hhalf hf hs ha hfit)

end CoSet

open CoSet

/-- **The transitions of CL_Set** (procedure `4`), for the oracle `O` of the membership code `C`:
the states `setStateRep O`, the first transition `SetStartW.startCode C` (`SetStartW.exec`) and the
resumption `SetResumeW.resumeCode C` (`SetResumeW.resume_exec`), embedded into one register file,
with the bounds `SetStartW.startCost C x` and `SetResumeW.resumeCost C s a`. -/
def setTrans {O : MembershipOracle} (C : MembershipCode O) : ProcTrans 4 (setCo O) where
  StateAt := setStateRep O
  state_tag := fun h => SetStateAt.tag h
  rk := setRk C
  startCode := setStartCode C
  resumeCode := setResumeCode C
  startTime := fun _ q => match q with
    | .set _ x _ => SetStartW.startCost C x
    | _ => 0
  resumeTime := fun _ s a => SetResumeW.resumeCost C s a
  exec_start := fun {_} x {_} {q} hq hw hbeta hhalf hf hreq hfit => by
    cases q with
    | set N xs D => exact setStart_exec C x hw hbeta hhalf hf hreq hfit
    | point N v D => simp [Req.rank] at hq
    | diag n A D => simp [Req.rank] at hq
    | int N T D => simp [Req.rank] at hq
    | hyper N x D => simp [Req.rank] at hq
    | obj N X D => simp [Req.rank] at hq
  exec_resume := fun {_} x {_} {_} {_} hw hbeta hhalf hf hs ha hfit =>
    setResume_exec C x hw hbeta hhalf hf hs ha hfit

/-- **One fixed program**: the codes and the register count of CL_Set depend only on the
membership code `C` (no instance data). -/
theorem setTrans_codeData {O : MembershipOracle} (C : MembershipCode O) :
    (setTrans C).rk = SetStartW.rkS C + SetResumeW.rkR C ∧
      (setTrans C).startCode = (SetStartW.startCode C).rename (regEmb (rkS_le_setRk C)) ∧
      (setTrans C).resumeCode = (SetResumeW.resumeCode C).rename (regEmb (rkR_le_setRk C)) :=
  ⟨rfl, rfl, rfl⟩

/-- The start time of CL_Set on its requests. -/
theorem setTrans_startTime {O : MembershipOracle} (C : MembershipCode O) (w N : ℕ)
    (x : SetInst N) (D : LCoset N) :
    (setTrans C).startTime w (.set N x D) = SetStartW.startCost C x :=
  rfl

/-- The resumption time of CL_Set. -/
theorem setTrans_resumeTime {O : MembershipOracle} (C : MembershipCode O) (w : ℕ) (s : SetCoSt)
    (a : Ans) : (setTrans C).resumeTime w s a = SetResumeW.resumeCost C s a :=
  rfl

end ShortestVectorLIP.WordRAM.SW19W
