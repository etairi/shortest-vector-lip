import ShortestVectorLIP.WordRAM.SW19.CoHyperResumeW

/-!
# [SW19, Lemma 12] on the word RAM: the transitions of CL_Hyper (M9, W4)

The resumption contract `HyperW.resume_exec` and **`hyperTrans C : ProcTrans 3 (hyperCo O)`**, the
word-RAM transitions of CL_Hyper (procedure `3`) for the oracle `O` of the membership code `C`:
`startTime = HyperW.startCost C N |D.2| |K| (hyperEll D A)` and
`resumeTime = HyperW.hyperResumeTime C s a`. It proves no numbered statement of [SW19] or of the
paper.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace HyperW

variable {O : MembershipOracle}

section Main

variable (C : MembershipCode O)

set_option maxHeartbeats 16000000 in
/-- **The resumption of CL_Hyper on the word RAM** (refines `hyperResume O`), as a contract in the
shape of `ProcTrans`. -/
theorem resume_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (41 + bkH C))) {f : ℕ} {s : HyperSt}
    {a : Ans} (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2)
    (hf : x.regs coFr = f) (hs : (hyperStateAt O).At w x.mem (x.regs coPa) s f)
    (ha : CoAnsAt w x.mem (x.regs coPb) a f) (hfit : Fits w (f + hyperResumeTime C s a)) :
    CitedRun w (resumeCode C) x coFr [coEnv, coBeta, coHalf] f (hyperResumeTime C s a)
      fun y => GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes) (hyperResume O s a)
        (y.regs coFr) := by
  obtain ⟨P, hP⟩ : ∃ v, x.regs coPa = v := ⟨_, rfl⟩
  rw [hP] at hs
  obtain ⟨hP1, hkd⟩ := hyperStateAt_kind hs
  have fP : Fits w (P + 1) := hfit.of_le (by omega)
  have hkeep : ∀ z y : Data (7 + (41 + bkH C)),
      (∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → z.regs j = x.regs j) →
      (∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → j ≠ coRes →
        y.regs j = z.regs j) →
      ∀ i ∈ [coEnv, coBeta, coHalf], y.regs i = x.regs i := by
    intro z y hz hy i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      rw [hy _ (by simp) (by simp) (by simp), hz _ (by simp) (by simp)]
  unfold CitedRun resumeCode resLoadCode
  apply WP.exists_execWithin
  cases s with
  | final N =>
    have hk : x.mem (P + 1) = 0 := hkd
    have hT : hyperResumeTime C (.final N) a = finalTime N + finalAlloc N + 20 := rfl
    wram_exec [hP, hk]
    refine WP.name fun z hz => ?_
    obtain ⟨y, hy, hY, hlo, hhi, hmem, hk₂⟩ :=
      final_exec (O := O) C z (f := f) (P := P) (N := N) (a := a)
        (by subst hz; wram_simp [hf]) (by subst hz; wram_simp [hP]) (by subst hz; wram_simp)
        (by subst hz; wram_simp) (by subst hz; exact hs) (by subst hz; wram_simp; exact ha)
        (hfit.of_le (by omega))
    refine WP.of_execWithin hy ⟨by omega, hY, hlo, by omega,
      fun c hc => by rw [hmem c hc]; subst hz; rfl,
      hkeep z y (fun j hj h => by subst hz; wram_simp) hk₂⟩
  | iterInt N rest =>
    have hk : x.mem (P + 1) = 1 := hkd
    have hT : hyperResumeTime C (.iterInt N rest) a = iterTime N + iterAlloc N + 20 := rfl
    wram_exec [hP, hk]
    refine WP.name fun z hz => ?_
    obtain ⟨y, hy, hY, hlo, hhi, hmem, hk₂⟩ :=
      iterInt_exec (O := O) C z (f := f) (P := P) (N := N) (rest := rest) (a := a)
        (by subst hz; wram_simp [hf]) (by subst hz; wram_simp [hP]) (by subst hz; wram_simp)
        (by subst hz; wram_simp) (by subst hz; wram_simp) (by subst hz; wram_simp)
        (by subst hz; exact hs) (by subst hz; wram_simp; exact ha) (hfit.of_le (by omega))
    refine WP.of_execWithin hy ⟨by omega, hY, hlo, by omega,
      fun c hc => by rw [hmem c hc]; subst hz; rfl,
      hkeep z y (fun j hj h => by subst hz; wram_simp) hk₂⟩
  | iterHyp N rest =>
    have hk : x.mem (P + 1) = 2 := hkd
    have hT : hyperResumeTime C (.iterHyp N rest) a = iterTime N + iterAlloc N + 20 := rfl
    wram_exec [hP, hk]
    refine WP.name fun z hz => ?_
    obtain ⟨y, hy, hY, hlo, hhi, hmem, hk₂⟩ :=
      iterHyp_exec (O := O) C z (f := f) (P := P) (N := N) (rest := rest) (a := a)
        (by subst hz; wram_simp [hf]) (by subst hz; wram_simp [hP]) (by subst hz; wram_simp)
        (by subst hz; wram_simp) (by subst hz; wram_simp) (by subst hz; wram_simp)
        (by subst hz; exact hs) (by subst hz; wram_simp; exact ha) (hfit.of_le (by omega))
    refine WP.of_execWithin hy ⟨by omega, hY, hlo, by omega,
      fun c hc => by rw [hmem c hc]; subst hz; rfl,
      hkeep z y (fun j hj h => by subst hz; wram_simp) hk₂⟩
  | branch st =>
    have hk : x.mem (P + 1) = 3 := hkd
    have hT : hyperResumeTime C (.branch st) a = BranchResumeW.time C hyperObjW st a +
        BranchResumeW.alloc C hyperObjW st a + 30 := rfl
    wram_exec [hP, hk]
    refine WP.name fun z hz => ?_
    obtain ⟨y, hy, hY, hlo, hhi, hmem, hk₂⟩ :=
      branch_exec (O := O) C hw z (f := f) (P := P) (st := st) (a := a)
        (by subst hz; wram_simp [hf]) (by subst hz; wram_simp [hP])
        (by subst hz; wram_simp [hbeta]) (by subst hz; wram_simp [hhalf])
        (by subst hz; exact hs) (by subst hz; wram_simp; exact ha) (hfit.of_le (by omega))
    refine WP.of_execWithin hy ⟨by omega, hY, hlo, by omega,
      fun c hc => by rw [hmem c hc]; subst hz; rfl,
      hkeep z y (fun j hj h => by subst hz; wram_simp) hk₂⟩
  | bund N D A₁ A₂ bs j acc =>
    have hk : x.mem (P + 1) = 4 := hkd
    have hT : hyperResumeTime C (.bund N D A₁ A₂ bs j acc) a = bundLoadTime N + bundLoadAlloc N +
        bundNextTime + bundNextAlloc + mixedTime C A₂ bs + mixedAlloc C A₂ bs + 30 := rfl
    wram_exec [hP, hk]
    refine WP.name fun z hz => ?_
    obtain ⟨y, hy, hY, hlo, hhi, hmem, hk₂⟩ :=
      bund_exec (O := O) C hw z (f := f) (P := P) (a := a)
        (by subst hz; wram_simp [hf]) (by subst hz; wram_simp [hP]) (by subst hz; wram_simp)
        (by subst hz; wram_simp) (by subst hz; wram_simp) (by subst hz; wram_simp)
        (by subst hz; wram_simp) (by subst hz; wram_simp [hbeta]) (by subst hz; wram_simp [hhalf])
        (by subst hz; exact hs) (by subst hz; wram_simp; exact ha) (hfit.of_le (by omega))
    refine WP.of_execWithin hy ⟨by omega, hY, hlo, by omega,
      fun c hc => by rw [hmem c hc]; subst hz; rfl,
      hkeep z y (fun j hj h => by subst hz; wram_simp) hk₂⟩

end Main

end HyperW

/-! ### The transitions of CL_Hyper -/

/-- **The transitions of CL_Hyper** (procedure `3`), for the oracle `O` of the membership code
`C`: the first transition `HyperW.startCode C` and the resumption `HyperW.resumeCode C`, on the
states `hyperStateAt O`. -/
def hyperTrans {O : MembershipOracle} (C : MembershipCode O) : ProcTrans 3 (hyperCo O) where
  StateAt := hyperStateAt O
  state_tag := fun h => hyperStateAt_tag h
  rk := 41 + HyperW.bkH C
  startCode := HyperW.startCode C
  resumeCode := HyperW.resumeCode C
  startTime := fun _ q => match q with
    | .hyper N x D => HyperW.startCost C N D.2.length x.K.length (HyperW.hyperEll D x.A)
    | _ => 0
  resumeTime := fun _ s a => HyperW.hyperResumeTime C s a
  exec_start := fun {w} x {f} {q} hq hw hbeta hhalf hf hreq hfit => by
    cases q with
    | hyper N xi D => exact HyperW.start_exec C hw x hbeta hhalf hf hreq hfit
    | point N v D => simp [Req.rank] at hq
    | diag n A D => simp [Req.rank] at hq
    | int N T D => simp [Req.rank] at hq
    | set N x D => simp [Req.rank] at hq
    | obj N X D => simp [Req.rank] at hq
  exec_resume := fun {_} x {_} {_} {_} hw hbeta hhalf hf hs ha hfit =>
    HyperW.resume_exec C hw x hbeta hhalf hf hs ha hfit

/-- **One fixed program**: the codes and the register count of CL_Hyper depend only on the
membership code `C` (no instance data). -/
theorem hyperTrans_codeData {O : MembershipOracle} (C : MembershipCode O) :
    (hyperTrans C).rk = 41 + HyperW.bkH C ∧ (hyperTrans C).startCode = HyperW.startCode C ∧
      (hyperTrans C).resumeCode = HyperW.resumeCode C :=
  ⟨rfl, rfl, rfl⟩

/-- The start time of CL_Hyper on its requests. -/
theorem hyperTrans_startTime {O : MembershipOracle} (C : MembershipCode O) (w N : ℕ)
    (x : HyperInst N) (D : LCoset N) :
    (hyperTrans C).startTime w (.hyper N x D) =
      HyperW.startCost C N D.2.length x.K.length (HyperW.hyperEll D x.A) :=
  rfl

/-- The resumption time of CL_Hyper. -/
theorem hyperTrans_resumeTime {O : MembershipOracle} (C : MembershipCode O) (w : ℕ) (s : HyperSt)
    (a : Ans) : (hyperTrans C).resumeTime w s a = HyperW.hyperResumeTime C s a :=
  rfl

/-- The resumption time of the branch states: one resumption of the branch loop plus a constant. -/
theorem hyperTrans_resumeTime_branch {O : MembershipOracle} (C : MembershipCode O) (w : ℕ)
    (st : BranchSt) (a : Ans) :
    (hyperTrans C).resumeTime w (.branch st) a = BranchResumeW.time C hyperObjW st a +
      BranchResumeW.alloc C hyperObjW st a + 30 :=
  rfl

end ShortestVectorLIP.WordRAM.SW19W
