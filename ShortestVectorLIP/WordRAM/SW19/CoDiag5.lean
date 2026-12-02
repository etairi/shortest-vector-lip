import ShortestVectorLIP.WordRAM.SW19.CoDiag4

/-!
# [SW19, Lemma 5] on the word RAM: the resumption of CL_Diag and its transitions (M9, W3)

The resumption `diagResume O` of the coroutine of CL_Diag (`WordRAM/SW19/CoDiag.lean`) on the
word RAM, and the transitions of procedure `1` (`diagTrans C : ProcTrans 1 (diagCo O)`), with the
first transition of `WordRAM/SW19/CoDiag4.lean`. It proves no numbered statement of [SW19] or of
the paper.

## The resumption (`DiagW.resumeCode C`)

The kind cell of the state record (`diagStateRep O`) selects the case:

* kind `0` (`final n`): `Λ = a.get (n + n)` (`AnsGetW`), the done record (`finalCode`);
* kind `1` (`second n A₂`): `Λ₁ = a.get (n + n)`, the request `[1, n, →A₂, →Λ₁]`, the frame
  `[1, 0, n]` (`secondCode`);
* kind `2` (`branch st`): one resumption of the branch loop, `BranchResumeW C diagObjBuilder 1 2`
  (`branchCode`).

`resume_exec`: the outcome record of `diagResume O s a` within `resumeCost C s a` instructions and
cells. `diagTrans C`: the transitions of procedure `1`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace DiagW

variable {O : MembershipOracle}

section Roles

variable {C : MembershipCode O}

/-- `AnsGetW.pa` in the bank. -/
abbrev gPa : Fin (7 + (33 + bkD C)) := b28 C AnsGetW.pa
/-- `AnsGetW.nd` in the bank. -/
abbrev gNd : Fin (7 + (33 + bkD C)) := b28 C AnsGetW.nd
/-- `AnsGetW.frontier` in the bank. -/
abbrev gFr : Fin (7 + (33 + bkD C)) := b28 C AnsGetW.frontier
/-- `AnsGetW.res` in the bank. -/
abbrev gRes : Fin (7 + (33 + bkD C)) := b28 C AnsGetW.res
/-- `BranchResumeW.pf` in the bank. -/
abbrev rPf : Fin (7 + (33 + bkD C)) := brs C BranchResumeW.pf
/-- `BranchResumeW.pa` in the bank. -/
abbrev rPa : Fin (7 + (33 + bkD C)) := brs C BranchResumeW.pa
/-- `BranchResumeW.beta` in the bank. -/
abbrev rBeta : Fin (7 + (33 + bkD C)) := brs C BranchResumeW.beta
/-- `BranchResumeW.half` in the bank. -/
abbrev rHalf : Fin (7 + (33 + bkD C)) := brs C BranchResumeW.half
/-- `BranchResumeW.frontier` in the bank. -/
abbrev rFr : Fin (7 + (33 + bkD C)) := brs C BranchResumeW.frontier
/-- `BranchResumeW.res` in the bank. -/
abbrev rRes : Fin (7 + (33 + bkD C)) := brs C BranchResumeW.res

end Roles

/-- The input registers of `AnsGetW` and `BranchResumeW` in the bank are distinct. -/
theorem roles3 (C : MembershipCode O) :
    (gPa (C := C)) ≠ gNd ∧ (gPa (C := C)) ≠ gFr ∧ (gNd (C := C)) ≠ gFr ∧
    (rPf (C := C)) ≠ rPa ∧ (rPf (C := C)) ≠ rBeta ∧ (rPf (C := C)) ≠ rHalf ∧
    (rPf (C := C)) ≠ rFr ∧ (rPa (C := C)) ≠ rBeta ∧ (rPa (C := C)) ≠ rHalf ∧
    (rPa (C := C)) ≠ rFr ∧ (rBeta (C := C)) ≠ rHalf ∧ (rBeta (C := C)) ≠ rFr ∧
    (rHalf (C := C)) ≠ rFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

/-! ### The programs -/

section Program

variable (C : MembershipCode O)

/-- `AnsGetW` in the bank. -/
def getCode : Code .standard (7 + (33 + bkD C)) := AnsGetW.program.rename (b28 C)
/-- `BranchResumeW` (procedure `1`, kind `2`, builder `diagObjBuilder`) in the bank. -/
def bresCode : Code .standard (7 + (33 + bkD C)) :=
  (BranchResumeW.program C diagObjBuilder 1 2).rename (brs C)

/-- **Kind `0`**: `Λ = a.get (n + n)`, the done record. -/
def finalCode : Code .standard (7 + (33 + bkD C)) := ram[
  rt ← coPa + rone; rt ← rt + rone; rn ← *rt; rnn ← rn + rn;
  gPa ← coPb; gNd ← rnn; gFr ← coFr; ⟪getCode C⟫; rlam ← gRes; coFr ← gFr;
  coRes ← coFr; *coRes ← rone; rt ← coRes + rone; *rt ← rlam; rt ← rt + rone; coFr ← rt ]

/-- **Kind `1`**: `Λ₁ = a.get (n + n)`, the request `[1, n, →A₂, →Λ₁]`, the frame `[1, 0, n]`. -/
def secondCode : Code .standard (7 + (33 + bkD C)) := ram[
  rt ← coPa + rone; rt ← rt + rone; rn ← *rt; rt ← rt + rone; rA2 ← *rt; rnn ← rn + rn;
  gPa ← coPb; gNd ← rnn; gFr ← coFr; ⟪getCode C⟫; rlam ← gRes; coFr ← gFr;
  rq ← coFr; *rq ← rone; rt ← rq + rone; *rt ← rn; rt ← rt + rone; *rt ← rA2; rt ← rt + rone;
  *rt ← rlam;
  rfr ← rt + rone; *rfr ← rone; rt ← rfr + rone; *rt ← rzero; rt ← rt + rone; *rt ← rn;
  coRes ← rt + rone; *coRes ← rzero; rt ← coRes + rone; *rt ← rq; rt ← rt + rone; *rt ← rfr;
  rt ← rt + rone; coFr ← rt ]

/-- **Kind `2`**: one resumption of the branch loop. -/
def branchCode : Code .standard (7 + (33 + bkD C)) := ram[
  rPf ← coPa; rPa ← coPb; rBeta ← coBeta; rHalf ← coHalf; rFr ← coFr; ⟪bresCode C⟫;
  coRes ← rRes; coFr ← rFr ]

/-- **The resumption of CL_Diag.** -/
def resumeCode : Code .standard (7 + (33 + bkD C)) := ram[
  rone ← #1; rzero ← #0; rt ← coPa + rone; rkd ← *rt;
  if rkd = rzero then [ ⟪finalCode C⟫ ] else [
    if rkd = rone then [ ⟪secondCode C⟫ ] else [ ⟪branchCode C⟫ ] ] ]

end Program

/-! ### Costs -/

section Costs

variable (C : MembershipCode O)

/-- The instruction bound of kind `0`. -/
def finalTime (n : ℕ) : ℕ := AnsGetW.time (n + n) + 20
/-- The instruction bound of kind `1`. -/
def secondTime (n : ℕ) : ℕ := AnsGetW.time (n + n) + 40
/-- The instruction bound of kind `2`. -/
def branchTime (st : BranchSt) (a : Ans) : ℕ := BranchResumeW.time C diagObjBuilder st a + 10

/-- **The bound charged to the resumption** (instructions and cells) of the state `s` with the
answer `a`. -/
def resumeCost : DiagSt → Ans → ℕ
  | .final n, _ => finalTime n + AnsGetW.alloc (n + n) + 10
  | .second n _, _ => secondTime n + AnsGetW.alloc (n + n) + 20
  | .branch st, a => branchTime C st a + BranchResumeW.alloc C diagObjBuilder st a + 10

end Costs

/-! ### The cases -/

section Cases

variable (C : MembershipCode O)

set_option maxHeartbeats 4000000 in
/-- **Kind `0`**: the done record of `⟨n + n, a.get (n + n)⟩`. -/
theorem final_exec {w : ℕ} (x : Data (7 + (33 + bkD C))) {f P n0 : ℕ} {a : Ans}
    (hf : x.regs coFr = f) (hP : x.regs coPa = P) (hone : x.regs rone = 1)
    (hn : x.mem (P + 2) = n0) (hPf : P + 2 < f) (ha : CoAnsAt w x.mem (x.regs coPb) a f)
    (hfit : Fits w (f + AnsGetW.alloc (n0 + n0) + 2)) :
    ∃ y, ExecWithin w (finalCode C) x y (finalTime n0) ∧
      GYieldAt coRep (diagStateRep O) w y.mem (y.regs coRes) (.done ⟨n0 + n0, a.get (n0 + n0)⟩)
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + AnsGetW.alloc (n0 + n0) + 2 ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (33 + bkD C)), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  have hGA : AnsGetW.alloc (n0 + n0) = n0 + n0 + 5 := rfl
  obtain ⟨dg1, dg2, dg3, -, -, -, -, -, -, -, -, -, -⟩ := roles3 C
  obtain ⟨Pa, hPa⟩ : ∃ v, x.regs coPb = v := ⟨_, rfl⟩
  rw [hPa] at ha
  have fP : Fits w (P + 2) := hfit.of_le (by omega)
  have fn : Fits w (n0 + n0) := hfit.of_le (by omega)
  unfold finalCode
  wram_exec [hP, hone, hn, hPa, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (AnsGetW.exec (z₁.comap (b28 C)) (M := n0 + n0) (f := f) (a := a)
      (by show z₁.regs gFr = f; subst hz₁; wram_simp)
      (by show z₁.regs gNd = n0 + n0; subst hz₁; wram_simp)
      (by show CoAnsAt w z₁.mem (z₁.regs gPa) a f; rw [em₁]; subst hz₁; wram_simp; exact ha)
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨hΛ₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (33 + bkD C)), j.val < 40 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hΛ₁' : LCosetAt w u₁.mem (u₁.regs gRes) (a.get (n0 + n0)) (u₁.regs gFr) := hΛ₁
  have hlo₁' : f ≤ u₁.regs gFr := hlo₁
  have hhi₁' : u₁.regs gFr ≤ f + AnsGetW.alloc (n0 + n0) := hhi₁
  obtain ⟨L, hL⟩ : ∃ v, u₁.regs gRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs gFr = v := ⟨_, rfl⟩
  rw [hL, hF₁] at hΛ₁'
  rw [hF₁] at hlo₁' hhi₁'
  have u₁one : u₁.regs rone = 1 := by rw [k₁ rone (by simp)]; subst hz₁; wram_simp [hone]
  have fF : Fits w (F₁ + 2) := hfit.of_le (by omega)
  wram_exec [hL, hF₁, u₁one]
  refine ⟨by unfold finalTime; omega, ⟨by wram_simp; omega, by wram_simp, ?_⟩, by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_, fun j hj h₁ h₂ => ?_⟩
  · show LCosetAt w _ _ (a.get (n0 + n0)) _
    wram_simp
    refine (hΛ₁'.mono_mem fun c hc => ?_).mono (by omega)
    sw19co_upd
  · wram_simp; rw [hmem₁ c hc, em₁]
  · wram_simp; rw [k₁ j (by omega)]; subst hz₁; wram_simp

set_option maxHeartbeats 4000000 in
/-- **Kind `1`**: the request `(A₂, a.get (n + n))`, the frame `final n`, the call record. -/
theorem second_exec {w : ℕ} (x : Data (7 + (33 + bkD C))) {f P n0 : ℕ} {A₂ : Finset (Fin n0)}
    {a : Ans} (hf : x.regs coFr = f) (hP : x.regs coPa = P) (hone : x.regs rone = 1)
    (hzero : x.regs rzero = 0) (hn : x.mem (P + 2) = n0) (hPf : P + 3 < f)
    (hA₂ : VSetAt w x.mem (x.mem (P + 3)) A₂ f) (ha : CoAnsAt w x.mem (x.regs coPb) a f)
    (hfit : Fits w (f + AnsGetW.alloc (n0 + n0) + 11)) :
    ∃ y, ExecWithin w (secondCode C) x y (secondTime n0) ∧
      GYieldAt coRep (diagStateRep O) w y.mem (y.regs coRes)
        (.call (.diag n0 A₂ (a.get (n0 + n0))) (.final n0)) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + AnsGetW.alloc (n0 + n0) + 11 ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (33 + bkD C)), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  have hGA : AnsGetW.alloc (n0 + n0) = n0 + n0 + 5 := rfl
  have hr1 : (Req.diag n0 A₂ (a.get (n0 + n0))).rank = 1 := rfl
  have hN1 : reqN (Req.diag n0 A₂ (a.get (n0 + n0))) = n0 := rfl
  obtain ⟨dg1, dg2, dg3, -, -, -, -, -, -, -, -, -, -⟩ := roles3 C
  obtain ⟨Pa, hPa⟩ : ∃ v, x.regs coPb = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, x.mem (P + 3) = v := ⟨_, rfl⟩
  rw [hPa] at ha
  rw [hQ] at hA₂
  have fP : Fits w (P + 3) := hfit.of_le (by omega)
  have fn : Fits w (n0 + n0) := hfit.of_le (by omega)
  unfold secondCode
  wram_exec [hP, hone, hn, hQ, hPa, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (AnsGetW.exec (z₁.comap (b28 C)) (M := n0 + n0) (f := f) (a := a)
      (by show z₁.regs gFr = f; subst hz₁; wram_simp)
      (by show z₁.regs gNd = n0 + n0; subst hz₁; wram_simp)
      (by show CoAnsAt w z₁.mem (z₁.regs gPa) a f; rw [em₁]; subst hz₁; wram_simp; exact ha)
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨hΛ₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (33 + bkD C)), j.val < 40 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hΛ₁' : LCosetAt w u₁.mem (u₁.regs gRes) (a.get (n0 + n0)) (u₁.regs gFr) := hΛ₁
  have hlo₁' : f ≤ u₁.regs gFr := hlo₁
  have hhi₁' : u₁.regs gFr ≤ f + AnsGetW.alloc (n0 + n0) := hhi₁
  obtain ⟨L, hL⟩ : ∃ v, u₁.regs gRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs gFr = v := ⟨_, rfl⟩
  rw [hL, hF₁] at hΛ₁'
  rw [hF₁] at hlo₁' hhi₁'
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hA₂₁ : VSetAt w u₁.mem Q A₂ f := hA₂.mono_mem u₁low
  have u₁one : u₁.regs rone = 1 := by rw [k₁ rone (by simp)]; subst hz₁; wram_simp [hone]
  have u₁zero : u₁.regs rzero = 0 := by rw [k₁ rzero (by simp)]; subst hz₁; wram_simp [hzero]
  have u₁n : u₁.regs rn = n0 := by rw [k₁ rn (by simp)]; subst hz₁; wram_simp
  have u₁A2 : u₁.regs rA2 = Q := by rw [k₁ rA2 (by simp)]; subst hz₁; wram_simp
  have fF : Fits w (F₁ + 11) := hfit.of_le (by omega)
  wram_exec [hL, hF₁, u₁one, u₁zero, u₁n, u₁A2]
  refine ⟨by unfold secondTime; omega, ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩,
    by wram_simp; omega, by wram_simp; omega, fun c hc => ?_, fun j hj h₁ h₂ => ?_⟩
  · refine ⟨by wram_simp; omega, by wram_simp [hr1], by wram_simp [hN1], ?_, ?_⟩
    · show VSetAt w _ _ A₂ _
      wram_simp
      refine (hA₂₁.mono_mem fun c hc => ?_).mono (by omega)
      sw19co_upd
    · show LCosetAt w _ _ (a.get (n0 + n0)) _
      wram_simp
      refine (hΛ₁'.mono_mem fun c hc => ?_).mono (by omega)
      sw19co_upd
  · exact ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp⟩
  · wram_simp; rw [u₁low c hc]
  · wram_simp; rw [k₁ j (by omega)]; subst hz₁; wram_simp

set_option maxHeartbeats 4000000 in
/-- **Kind `2`**: one resumption of the branch loop (`BranchResumeW`). -/
theorem branch_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (33 + bkD C))) {f : ℕ} {st : BranchSt}
    {a : Ans} (hf : x.regs coFr = f) (hbeta : x.regs coBeta = radix w)
    (hhalf : x.regs coHalf = w / 2)
    (hst : (branchRankRep O 1 2 1).At w x.mem (x.regs coPa) st f)
    (ha : CoAnsAt w x.mem (x.regs coPb) a f)
    (hfit : Fits w (f + BranchResumeW.alloc C diagObjBuilder st a)) :
    ∃ y, ExecWithin w (branchCode C) x y (branchTime C st a) ∧
      GYieldAt coRep (diagStateRep O) w y.mem (y.regs coRes)
        (coMapSt DiagSt.branch (branchResume O st a)) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + BranchResumeW.alloc C diagObjBuilder st a ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (33 + bkD C)), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  obtain ⟨-, -, -, dr1, dr2, dr3, dr4, dr5, dr6, dr7, dr8, dr9, dr10⟩ := roles3 C
  obtain ⟨P, hP⟩ : ∃ v, x.regs coPa = v := ⟨_, rfl⟩
  obtain ⟨Pa, hPa⟩ : ∃ v, x.regs coPb = v := ⟨_, rfl⟩
  rw [hP] at hst
  rw [hPa] at ha
  unfold branchCode
  wram_exec [hP, hPa, hbeta, hhalf, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  have f12 : Fits w 2 := hfit.of_le (by have := hst.1.1; omega)
  wram_call (BranchResumeW.exec C diagObjBuilder 1 2 hw (z₁.comap (brs C)) (f := f) (st := st)
      (a := a)
      (by show z₁.regs rFr = f; subst hz₁; wram_simp)
      (by show z₁.regs rBeta = radix w; subst hz₁; wram_simp)
      (by show z₁.regs rHalf = w / 2; subst hz₁; wram_simp)
      (by show (branchRankRep O 1 2 1).At w z₁.mem (z₁.regs rPf) st f
          rw [em₁]; subst hz₁; wram_simp; exact hst)
      (by show CoAnsAt w z₁.mem (z₁.regs rPa) a f; rw [em₁]; subst hz₁; wram_simp; exact ha)
      (f12.of_le (by omega)) f12 hfit)
    renamed (abank_injective C _) with u₁ ⟨⟨hY₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (33 + bkD C)), j.val < 40 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hY₁' : GYieldAt coRep (branchRankRep O 1 2 1) w u₁.mem (u₁.regs rRes) (branchResume O st a)
      (u₁.regs rFr) := hY₁
  have hlo₁' : f ≤ u₁.regs rFr := hlo₁
  have hhi₁' : u₁.regs rFr ≤ f + BranchResumeW.alloc C diagObjBuilder st a := hhi₁
  have hY₂ := gYieldAt_coMapSt (g := DiagSt.branch) (S' := diagStateRep O) (fun hs => hs) hY₁'
  wram_exec
  refine ⟨by unfold branchTime; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => ?_, fun j hj h₁ h₂ => ?_⟩
  · wram_simp; exact hY₂
  · wram_simp; rw [hmem₁ c hc, em₁]
  · wram_simp; rw [k₁ j (by omega)]; subst hz₁; wram_simp

end Cases

/-! ### The resumption -/

section Main

variable (C : MembershipCode O)

set_option maxHeartbeats 4000000 in
/-- **The resumption of CL_Diag on the word RAM** (refines `diagResume O`, `O` the oracle of `C`),
as a contract in the shape of `ProcTrans`: with a state `s` at `coPa` (`diagStateRep O`) and an
answer `a` at `coPb` (`CoAnsAt`), below the frontier `f`, `radix w` in `coBeta`, `w / 2` in
`coHalf`, and `f + resumeCost C s a` fitting a word, the program writes the outcome record of
`diagResume O s a` at the address in `coRes`, within `resumeCost C s a` instructions. -/
theorem resume_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (33 + bkD C))) {f : ℕ} {s : DiagSt}
    {a : Ans} (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2)
    (hf : x.regs coFr = f) (hs : (diagStateRep O).At w x.mem (x.regs coPa) s f)
    (ha : CoAnsAt w x.mem (x.regs coPb) a f) (hfit : Fits w (f + resumeCost C s a)) :
    CitedRun w (resumeCode C) x coFr [coEnv, coBeta, coHalf] f (resumeCost C s a)
      fun y => GYieldAt coRep (diagStateRep O) w y.mem (y.regs coRes) (diagResume O s a)
        (y.regs coFr) := by
  obtain ⟨P, hP⟩ : ∃ v, x.regs coPa = v := ⟨_, rfl⟩
  have hs₀ := hs
  rw [hP] at hs₀
  obtain ⟨hPf, -⟩ := diagStateRep_tag hs₀
  have f1 : Fits w (P + 1) := hfit.of_le (by omega)
  have hkeep : ∀ y y₁ : Data (7 + (33 + bkD C)),
      (∀ j : Fin (7 + (33 + bkD C)), j.val < 7 → y₁.regs j = x.regs j) →
      (∀ j : Fin (7 + (33 + bkD C)), j.val < 7 → j ≠ coFr → j ≠ coRes →
        y.regs j = y₁.regs j) →
      ∀ i ∈ [coEnv, coBeta, coHalf], y.regs i = x.regs i := by
    intro y y₁ h₁ hy i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      rw [hy _ (by simp) (by simp) (by simp), h₁ _ (by simp)]
  unfold CitedRun resumeCode
  apply WP.exists_execWithin
  cases s with
  | final n0 =>
    have hs₁ : DiagFrameAt O w x.mem P (.final n0) f := hs₀
    obtain ⟨hPf', -, hk, hn⟩ := hs₁
    have hc : resumeCost C (.final n0) a = finalTime n0 + AnsGetW.alloc (n0 + n0) + 10 := rfl
    wram_exec [hP, hk]
    refine WP.name fun y₁ hy₁ => ?_
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      final_exec C y₁ (n0 := n0) (a := a) (by subst hy₁; wram_simp [hf])
        (by subst hy₁; wram_simp [hP]) (by subst hy₁; wram_simp)
        (by subst hy₁; wram_simp [hn]) hPf'
        (by rw [show y₁.mem = x.mem by subst hy₁; rfl, show y₁.regs coPb = x.regs coPb by
          subst hy₁; wram_simp]; exact ha)
        (hfit.of_le (by omega))
    have hy₁m : y₁.mem = x.mem := by subst hy₁; rfl
    refine WP.of_execWithin hy₂ ⟨by rw [hc]; omega, hY₂, hlo₂, by omega,
      fun c hc' => by rw [hmem₂ c hc', hy₁m], hkeep y₂ y₁ (fun j hj => ?_) hkeep₂⟩
    subst hy₁; wram_simp
  | second n0 A₂ =>
    have hs₁ : DiagFrameAt O w x.mem P (.second n0 A₂) f := hs₀
    obtain ⟨hPf', -, hk, hn, hA₂⟩ := hs₁
    have hc : resumeCost C (.second n0 A₂) a = secondTime n0 + AnsGetW.alloc (n0 + n0) + 20 :=
      rfl
    wram_exec [hP, hk]
    refine WP.name fun y₁ hy₁ => ?_
    have hy₁m : y₁.mem = x.mem := by subst hy₁; rfl
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      second_exec C y₁ (n0 := n0) (A₂ := A₂) (a := a) (by subst hy₁; wram_simp [hf])
        (by subst hy₁; wram_simp [hP]) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
        (by rw [hy₁m]; exact hn) hPf' (by rw [hy₁m]; exact hA₂)
        (by rw [hy₁m, show y₁.regs coPb = x.regs coPb by subst hy₁; wram_simp]; exact ha)
        (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ⟨by rw [hc]; omega, hY₂, hlo₂, by omega,
      fun c hc' => by rw [hmem₂ c hc', hy₁m], hkeep y₂ y₁ (fun j hj => ?_) hkeep₂⟩
    subst hy₁; wram_simp
  | branch st =>
    have hs₁ : (branchRankRep O 1 2 1).At w x.mem P st f := hs₀
    have hk : x.mem (P + 1) = 2 := hs₁.1.2.2.1
    have hc : resumeCost C (.branch st) a =
        branchTime C st a + BranchResumeW.alloc C diagObjBuilder st a + 10 := rfl
    wram_exec [hP, hk]
    refine WP.name fun y₁ hy₁ => ?_
    have hy₁m : y₁.mem = x.mem := by subst hy₁; rfl
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      branch_exec C hw y₁ (f := f) (st := st) (a := a) (by subst hy₁; wram_simp [hf])
        (by subst hy₁; wram_simp [hbeta]) (by subst hy₁; wram_simp [hhalf])
        (by rw [hy₁m, show y₁.regs coPa = P by subst hy₁; wram_simp [hP]]; exact hs₁)
        (by rw [hy₁m, show y₁.regs coPb = x.regs coPb by subst hy₁; wram_simp]; exact ha)
        (hfit.of_le (by omega))
    refine WP.of_execWithin hy₂ ⟨by rw [hc]; omega, hY₂, hlo₂, by omega,
      fun c hc' => by rw [hmem₂ c hc', hy₁m], hkeep y₂ y₁ (fun j hj => ?_) hkeep₂⟩
    subst hy₁; wram_simp

end Main

end DiagW

/-! ### The transitions of CL_Diag -/

/-- **The transitions of CL_Diag** (procedure `1`), for the oracle `O` of the membership code `C`:
the states `diagStateRep O`, the first transition `DiagW.startCode C` (`DiagW.exec`) and the
resumption `DiagW.resumeCode C` (`DiagW.resume_exec`), with the bounds
`DiagW.startCost C n |D.2| (diagEll D A)` and `DiagW.resumeCost C s a`. -/
def diagTrans {O : MembershipOracle} (C : MembershipCode O) : ProcTrans 1 (diagCo O) where
  StateAt := diagStateRep O
  state_tag := fun h => diagStateRep_tag h
  rk := 33 + DiagW.bkD C
  startCode := DiagW.startCode C
  resumeCode := DiagW.resumeCode C
  startTime := fun _ q => match q with
    | .diag n A D => DiagW.startCost C n D.2.length (diagEll D A)
    | _ => 0
  resumeTime := fun _ s a => DiagW.resumeCost C s a
  exec_start := fun {w} x {f} {q} hq hw hbeta hhalf hf hreq hfit => by
    cases q with
    | diag n A D => exact DiagW.exec C hw x hbeta hhalf hf hreq hfit
    | point N v D => simp [Req.rank] at hq
    | int N T D => simp [Req.rank] at hq
    | hyper N x D => simp [Req.rank] at hq
    | set N x D => simp [Req.rank] at hq
    | obj N X D => simp [Req.rank] at hq
  exec_resume := fun {w} x {f} {s} {a} hw hbeta hhalf hf hs ha hfit =>
    DiagW.resume_exec C hw x hbeta hhalf hf hs ha hfit

end ShortestVectorLIP.WordRAM.SW19W
