import ShortestVectorLIP.WordRAM.SW19.CoHyperState

/-!
# [SW19, Lemma 12] on the word RAM: the resumptions of CL_Hyper, kinds 0–3 and the bundle step (M9, W4)

The code segments of the resumption of CL_Hyper (`hyperResume O`, `WordRAM/SW19/CoHyper.lean`) on
the states of kinds `0`–`3`, and the step of the bundle loop of kind `4` before its last bundle.
The register file and the frames are those of `WordRAM/SW19/CoHyperState.lean`. It proves no
numbered statement of [SW19] or of the paper.

* `finalCode` (`final N`): `Λ = a.get N` (`AnsGetW`), the done record `[1, →Λ]`.
* `iterIntCode` (`iterInt N rest`): `Λ = a.get N`; no coset left: the done record; otherwise the
  request `[2, N, →T, →Λ]` of CL_Int on the next coset `T` and the frame
  `[3, 1, N, →next, |rest| - 1]`.
* `iterHypCode` (`iterHyp N rest`): the same with the request `[3, N, →x, →Λ]` of CL_Hyper and
  the kind `2`.
* `branchCode` (`branch st`): `BranchResumeW C hyperObjW 3 3` in the shared bank.
* `bundLoadCode` (`bund N D A₁ A₂ bs j acc`): the cells of the frame, `Λ = a.get N`, the new chain
  cell `[→Λ, →acc]`, `|bs|` and `j + 1`; `bundNextCode` (`j + 1 < |bs|`): the record
  `[→bs[j+1], →A₂]`, the request `[3, N, →record, →D]`, the frame of bundle `j + 1`, the call
  record.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace HyperW

variable {O : MembershipOracle}

/-- The bank registers of `AnsGetW` and `BranchResumeW` set by the resumption are distinct. -/
theorem resRoles (C : MembershipCode O) :
    (gPa (C := C)) ≠ gNd ∧ (gPa (C := C)) ≠ gFr ∧ (gNd (C := C)) ≠ gFr ∧
    (zPf (C := C)) ≠ zPa ∧ (zPf (C := C)) ≠ zBeta ∧ (zPf (C := C)) ≠ zHalf ∧
    (zPf (C := C)) ≠ zFr ∧ (zPa (C := C)) ≠ zBeta ∧ (zPa (C := C)) ≠ zHalf ∧
    (zPa (C := C)) ≠ zFr ∧ (zBeta (C := C)) ≠ zHalf ∧ (zBeta (C := C)) ≠ zFr ∧
    (zHalf (C := C)) ≠ zFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

section Program

variable (C : MembershipCode O)

/-- `AnsGetW` in the bank. -/
def getCode : Code .standard (7 + (41 + bkH C)) := AnsGetW.program.rename (b28 C)

/-- `BranchResumeW C hyperObjW 3 3` in the bank. -/
def bresCode : Code .standard (7 + (41 + bkH C)) :=
  (BranchResumeW.program C hyperObjW 3 3).rename (brs C)

/-- **Kind `0`**: the done record of `a.get N`. -/
def finalCode : Code .standard (7 + (41 + bkH C)) := ram[
  rt ← coPa + rtwo; rN ← *rt;
  gPa ← coPb; gNd ← rN; gFr ← coFr; ⟪getCode C⟫; rlam ← gRes; coFr ← gFr;
  coRes ← coFr; *coRes ← rone; rt ← coRes + rone; *rt ← rlam; rt ← rt + rone; coFr ← rt ]

/-- **Kind `1`**: the next coset of the iterated instance of CL_Int, or the done record. -/
def iterIntCode : Code .standard (7 + (41 + bkH C)) := ram[
  rt ← coPa + rtwo; rN ← *rt; rt ← rt + rone; rch ← *rt; rt ← rt + rone; rlen ← *rt;
  gPa ← coPb; gNd ← rN; gFr ← coFr; ⟪getCode C⟫; rlam ← gRes; coFr ← gFr;
  if rlen = rzero then [
    coRes ← coFr; *coRes ← rone; rt ← coRes + rone; *rt ← rlam; rt ← rt + rone; coFr ← rt ]
  else [
    ru ← *rch; rnx ← rch + rone; rnx ← *rnx;
    rq ← coFr; *rq ← rtwo; rt ← rq + rone; *rt ← rN; rt ← rt + rone; *rt ← ru; rt ← rt + rone;
    *rt ← rlam;
    rfr ← rt + rone; *rfr ← rthree; rt ← rfr + rone; *rt ← rone; rt ← rt + rone; *rt ← rN;
    rt ← rt + rone; *rt ← rnx; rt ← rt + rone; rlen ← rlen - rone; *rt ← rlen;
    coRes ← rt + rone; *coRes ← rzero; rt ← coRes + rone; *rt ← rq; rt ← rt + rone; *rt ← rfr;
    rt ← rt + rone; coFr ← rt ] ]

/-- **Kind `2`**: the next instance of the iterated instance of CL_Hyper, or the done record. -/
def iterHypCode : Code .standard (7 + (41 + bkH C)) := ram[
  rt ← coPa + rtwo; rN ← *rt; rt ← rt + rone; rch ← *rt; rt ← rt + rone; rlen ← *rt;
  gPa ← coPb; gNd ← rN; gFr ← coFr; ⟪getCode C⟫; rlam ← gRes; coFr ← gFr;
  if rlen = rzero then [
    coRes ← coFr; *coRes ← rone; rt ← coRes + rone; *rt ← rlam; rt ← rt + rone; coFr ← rt ]
  else [
    ru ← *rch; rnx ← rch + rone; rnx ← *rnx;
    rq ← coFr; *rq ← rthree; rt ← rq + rone; *rt ← rN; rt ← rt + rone; *rt ← ru; rt ← rt + rone;
    *rt ← rlam;
    rfr ← rt + rone; *rfr ← rthree; rt ← rfr + rone; *rt ← rtwo; rt ← rt + rone; *rt ← rN;
    rt ← rt + rone; *rt ← rnx; rt ← rt + rone; rlen ← rlen - rone; *rt ← rlen;
    coRes ← rt + rone; *coRes ← rzero; rt ← coRes + rone; *rt ← rq; rt ← rt + rone; *rt ← rfr;
    rt ← rt + rone; coFr ← rt ] ]

/-- **Kind `3`**: one resumption of the branch loop. -/
def branchCode : Code .standard (7 + (41 + bkH C)) := ram[
  zPf ← coPa; zPa ← coPb; zBeta ← coBeta; zHalf ← coHalf; zFr ← coFr; ⟪bresCode C⟫;
  coRes ← zRes; coFr ← zFr ]

/-- **Kind `4`, first part**: the cells of the frame, `Λ = a.get N`, the chain cell `[→Λ, →acc]`,
`|bs|` and `j + 1`. -/
def bundLoadCode : Code .standard (7 + (41 + bkH C)) := ram[
  rt ← coPa + rtwo; rN ← *rt; rt ← rt + rone; rD ← *rt; rt ← rt + rone; rA1 ← *rt;
  rt ← rt + rone; rA2 ← *rt; rt ← rt + rone; rL ← *rt; rt ← rt + rone; rj ← *rt;
  rt ← rt + rone; rch ← *rt;
  gPa ← coPb; gNd ← rN; gFr ← coFr; ⟪getCode C⟫; rlam ← gRes; coFr ← gFr;
  rcur ← coFr; *rcur ← rlam; rt ← rcur + rone; *rt ← rch; rt ← rt + rone; coFr ← rt;
  rs ← *rL; rj ← rj + rone ]

/-- **Kind `4`, next bundle**: the record `[→bs[j+1], →A₂]`, the request, the frame, the call
record. -/
def bundNextCode : Code .standard (7 + (41 + bkH C)) := ram[
  rt ← rL + rone; rt ← rt + rj; ru ← *rt; rX ← coFr; *rX ← ru; rt ← rX + rone; *rt ← rA2;
  rq ← rt + rone; *rq ← rthree; rt ← rq + rone; *rt ← rN; rt ← rt + rone; *rt ← rX;
  rt ← rt + rone; *rt ← rD;
  rfr ← rt + rone; *rfr ← rthree; rt ← rfr + rone; *rt ← rfour; rt ← rt + rone; *rt ← rN;
  rt ← rt + rone; *rt ← rD; rt ← rt + rone; *rt ← rA1; rt ← rt + rone; *rt ← rA2;
  rt ← rt + rone; *rt ← rL; rt ← rt + rone; *rt ← rj; rt ← rt + rone; *rt ← rcur;
  coRes ← rt + rone; *coRes ← rzero; rt ← coRes + rone; *rt ← rq; rt ← rt + rone; *rt ← rfr;
  rt ← rt + rone; coFr ← rt ]

end Program

/-! ### Costs -/

/-- The instruction bound of `finalCode`. -/
def finalTime (N : ℕ) : ℕ := AnsGetW.time N + 20
/-- The cells of `finalCode`. -/
def finalAlloc (N : ℕ) : ℕ := AnsGetW.alloc N + 2
/-- The instruction bound of `iterIntCode` and `iterHypCode`. -/
def iterTime (N : ℕ) : ℕ := AnsGetW.time N + 50
/-- The cells of `iterIntCode` and `iterHypCode`. -/
def iterAlloc (N : ℕ) : ℕ := AnsGetW.alloc N + 12
/-- The instruction bound of `bundLoadCode`. -/
def bundLoadTime (N : ℕ) : ℕ := AnsGetW.time N + 40
/-- The cells of `bundLoadCode`. -/
def bundLoadAlloc (N : ℕ) : ℕ := AnsGetW.alloc N + 2
/-- The instruction bound of `bundNextCode`. -/
def bundNextTime : ℕ := 60
/-- The cells of `bundNextCode`. -/
def bundNextAlloc : ℕ := 18

theorem finalTime_mono {N N' : ℕ} (h : N ≤ N') : finalTime N ≤ finalTime N' := by
  unfold finalTime; have := AnsGetW.time_mono h; omega
theorem finalAlloc_mono {N N' : ℕ} (h : N ≤ N') : finalAlloc N ≤ finalAlloc N' := by
  unfold finalAlloc; have := AnsGetW.alloc_mono h; omega
theorem iterTime_mono {N N' : ℕ} (h : N ≤ N') : iterTime N ≤ iterTime N' := by
  unfold iterTime; have := AnsGetW.time_mono h; omega
theorem iterAlloc_mono {N N' : ℕ} (h : N ≤ N') : iterAlloc N ≤ iterAlloc N' := by
  unfold iterAlloc; have := AnsGetW.alloc_mono h; omega
theorem bundLoadTime_mono {N N' : ℕ} (h : N ≤ N') : bundLoadTime N ≤ bundLoadTime N' := by
  unfold bundLoadTime; have := AnsGetW.time_mono h; omega
theorem bundLoadAlloc_mono {N N' : ℕ} (h : N ≤ N') : bundLoadAlloc N ≤ bundLoadAlloc N' := by
  unfold bundLoadAlloc; have := AnsGetW.alloc_mono h; omega

/-! ### The segments -/

section Segments

variable (C : MembershipCode O)

set_option maxHeartbeats 4000000 in
/-- **Kind `0`**: the done record of `a.get N`. -/
theorem final_exec {w : ℕ} (x : Data (7 + (41 + bkH C))) {f P N : ℕ} {a : Ans}
    (hf : x.regs coFr = f) (hP : x.regs coPa = P) (hone : x.regs rone = 1)
    (htwo : x.regs rtwo = 2) (hs : HyperFrameAt O w x.mem P (.final N) f)
    (ha : CoAnsAt w x.mem (x.regs coPb) a f) (hfit : Fits w (f + finalAlloc N)) :
    ∃ y, ExecWithin w (finalCode C) x y (finalTime N) ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes) (hyperResume O (.final N) a)
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + finalAlloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → j ≠ coRes →
        y.regs j = x.regs j := by
  obtain ⟨Pb, hPb⟩ : ∃ v, x.regs coPb = v := ⟨_, rfl⟩
  rw [hPb] at ha
  obtain ⟨hPf, -, -, hN⟩ := hs
  have hal : finalAlloc N = AnsGetW.alloc N + 2 := rfl
  have htm : finalTime N = AnsGetW.time N + 20 := rfl
  have fP : Fits w (P + 2) := hfit.of_le (by omega)
  obtain ⟨dg1, dg2, dg3, -⟩ := resRoles C
  unfold finalCode
  wram_exec [hP, htwo, hN, hPb, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (AnsGetW.exec (z₁.comap (b28 C)) (M := N) (a := a) (f := f)
      (by show z₁.regs gFr = f; subst hz₁; wram_simp)
      (by show z₁.regs gNd = N; subst hz₁; wram_simp)
      (by show CoAnsAt w z₁.mem (z₁.regs gPa) a f; rw [em₁]; subst hz₁; wram_simp; exact ha)
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨hout₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hout₁' : LCosetAt w u₁.mem (u₁.regs gRes) (a.get N) (u₁.regs gFr) := hout₁
  have hlo₁' : f ≤ u₁.regs gFr := hlo₁
  have hhi₁' : u₁.regs gFr ≤ f + AnsGetW.alloc N := hhi₁
  obtain ⟨L, hL⟩ : ∃ v, u₁.regs gRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs gFr = v := ⟨_, rfl⟩
  rw [hL, hF₁] at hout₁'
  rw [hF₁] at hlo₁' hhi₁'
  have u₁one : u₁.regs rone = 1 := by rw [k₁ rone (by simp)]; subst hz₁; wram_simp [hone]
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have fE : Fits w (F₁ + 2) := hfit.of_le (by omega)
  wram_exec [hL, hF₁, u₁one]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp; rw [u₁low c hc],
    fun j hj h₁ h₂ => ?_⟩
  · show GYieldAt coRep (hyperStateAt O) w _ _ (.done ⟨N, a.get N⟩) _
    refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
    show LCosetAt w _ _ (a.get N) _
    wram_simp
    exact (hout₁'.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · wram_simp
    rw [k₁ j (by omega)]; subst hz₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **Kind `1`**: the next coset of the iterated instance of CL_Int, or the done record. -/
theorem iterInt_exec {w : ℕ} (x : Data (7 + (41 + bkH C))) {f P N : ℕ} {rest : List (LCoset N)}
    {a : Ans} (hf : x.regs coFr = f) (hP : x.regs coPa = P) (hone : x.regs rone = 1)
    (hzero : x.regs rzero = 0) (htwo : x.regs rtwo = 2) (hthree : x.regs rthree = 3)
    (hs : HyperFrameAt O w x.mem P (.iterInt N rest) f)
    (ha : CoAnsAt w x.mem (x.regs coPb) a f) (hfit : Fits w (f + iterAlloc N)) :
    ∃ y, ExecWithin w (iterIntCode C) x y (iterTime N) ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes) (hyperResume O (.iterInt N rest) a)
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + iterAlloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → j ≠ coRes →
        y.regs j = x.regs j := by
  obtain ⟨Pb, hPb⟩ : ∃ v, x.regs coPb = v := ⟨_, rfl⟩
  rw [hPb] at ha
  obtain ⟨hPf, -, -, hN, hch, hlen, hlenf⟩ := hs
  obtain ⟨Q, hQ⟩ : ∃ v, x.mem (P + 3) = v := ⟨_, rfl⟩
  rw [hQ] at hch
  have hal : iterAlloc N = AnsGetW.alloc N + 12 := rfl
  have htm : iterTime N = AnsGetW.time N + 50 := rfl
  have fP : Fits w (P + 4) := hfit.of_le (by omega)
  obtain ⟨dg1, dg2, dg3, -⟩ := resRoles C
  unfold iterIntCode
  wram_exec [hP, htwo, hone, hN, hQ, hlen, hPb, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (AnsGetW.exec (z₁.comap (b28 C)) (M := N) (a := a) (f := f)
      (by show z₁.regs gFr = f; subst hz₁; wram_simp)
      (by show z₁.regs gNd = N; subst hz₁; wram_simp)
      (by show CoAnsAt w z₁.mem (z₁.regs gPa) a f; rw [em₁]; subst hz₁; wram_simp; exact ha)
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨hout₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hout₁' : LCosetAt w u₁.mem (u₁.regs gRes) (a.get N) (u₁.regs gFr) := hout₁
  have hlo₁' : f ≤ u₁.regs gFr := hlo₁
  have hhi₁' : u₁.regs gFr ≤ f + AnsGetW.alloc N := hhi₁
  obtain ⟨L, hL⟩ : ∃ v, u₁.regs gRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs gFr = v := ⟨_, rfl⟩
  rw [hL, hF₁] at hout₁'
  rw [hF₁] at hlo₁' hhi₁'
  have u₁one : u₁.regs rone = 1 := by rw [k₁ rone (by simp)]; subst hz₁; wram_simp [hone]
  have u₁zero : u₁.regs rzero = 0 := by rw [k₁ rzero (by simp)]; subst hz₁; wram_simp [hzero]
  have u₁two : u₁.regs rtwo = 2 := by rw [k₁ rtwo (by simp)]; subst hz₁; wram_simp [htwo]
  have u₁three : u₁.regs rthree = 3 := by rw [k₁ rthree (by simp)]; subst hz₁; wram_simp [hthree]
  have u₁N : u₁.regs rN = N := by rw [k₁ rN (by simp)]; subst hz₁; wram_simp
  have u₁ch : u₁.regs rch = Q := by rw [k₁ rch (by simp)]; subst hz₁; wram_simp
  have u₁len : u₁.regs rlen = rest.length := by rw [k₁ rlen (by simp)]; subst hz₁; wram_simp
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hch₁ : MatchChainAt w u₁.mem Q rest F₁ := (hch.mono_mem u₁low).mono hlo₁'
  have fE : Fits w (F₁ + 12) := hfit.of_le (by omega)
  have hres : hyperResume O (.iterInt N rest) a = hyperIterIntStart N rest (a.get N) := rfl
  rw [hres]
  cases rest with
  | nil =>
    have h0 : u₁.regs rlen = 0 := by rw [u₁len]; rfl
    wram_exec [hL, hF₁, u₁one, u₁zero, h0]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; rw [u₁low c hc], fun j hj h₁ h₂ => ?_⟩
    · show GYieldAt coRep (hyperStateAt O) w _ _ (.done ⟨N, a.get N⟩) _
      refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
      show LCosetAt w _ _ (a.get N) _
      wram_simp
      exact (hout₁'.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      rw [k₁ j (by omega)]; subst hz₁; wram_simp
  | cons T rest' =>
    have hne : u₁.regs rlen = rest'.length + 1 := by rw [u₁len]; rfl
    obtain ⟨hQf, hT, hnext⟩ := hch₁
    obtain ⟨Tp, hTp⟩ : ∃ v, u₁.mem Q = v := ⟨_, rfl⟩
    obtain ⟨Nx, hNx⟩ : ∃ v, u₁.mem (Q + 1) = v := ⟨_, rfl⟩
    rw [hTp] at hT
    rw [hNx] at hnext
    have fQ : Fits w (Q + 1) := hfit.of_le (by omega)
    have fl : Fits w (rest'.length + 1) := hfit.of_le (by simp at hlenf; omega)
    have hFa : u₁.regs (abank C (le_28 C) AnsGetW.frontier) = F₁ := hF₁
    have hLa : u₁.regs (abank C (le_28 C) AnsGetW.res) = L := hL
    wram_exec [hL, hF₁, hFa, hLa, u₁one, u₁zero, u₁two, u₁three, u₁N, u₁ch, hne, hTp, hNx]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; rw [u₁low c hc], fun j hj h₁ h₂ => ?_⟩
    · show GYieldAt coRep (hyperStateAt O) w _ _ (.call (.int N T (a.get N)) (.iterInt N rest')) _
      refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
      · refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
        · show LCosetAt w _ _ T _
          wram_simp
          exact (hT.mono_mem fun c hc => by sw19co_upd).mono (by omega)
        · show LCosetAt w _ _ (a.get N) _
          wram_simp
          exact (hout₁'.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp, ?_, by wram_simp,
          by wram_simp [hFa]; simp at hlenf; omega⟩
        wram_simp
        exact (hnext.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      rw [k₁ j (by omega)]; subst hz₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **Kind `2`**: the next instance of the iterated instance of CL_Hyper, or the done record. -/
theorem iterHyp_exec {w : ℕ} (x : Data (7 + (41 + bkH C))) {f P N : ℕ}
    {rest : List (HyperInst N)} {a : Ans} (hf : x.regs coFr = f) (hP : x.regs coPa = P)
    (hone : x.regs rone = 1) (hzero : x.regs rzero = 0) (htwo : x.regs rtwo = 2)
    (hthree : x.regs rthree = 3) (hs : HyperFrameAt O w x.mem P (.iterHyp N rest) f)
    (ha : CoAnsAt w x.mem (x.regs coPb) a f) (hfit : Fits w (f + iterAlloc N)) :
    ∃ y, ExecWithin w (iterHypCode C) x y (iterTime N) ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes) (hyperResume O (.iterHyp N rest) a)
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + iterAlloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → j ≠ coRes →
        y.regs j = x.regs j := by
  obtain ⟨Pb, hPb⟩ : ∃ v, x.regs coPb = v := ⟨_, rfl⟩
  rw [hPb] at ha
  obtain ⟨hPf, -, -, hN, hch, hlen, hlenf⟩ := hs
  obtain ⟨Q, hQ⟩ : ∃ v, x.mem (P + 3) = v := ⟨_, rfl⟩
  rw [hQ] at hch
  have hal : iterAlloc N = AnsGetW.alloc N + 12 := rfl
  have htm : iterTime N = AnsGetW.time N + 50 := rfl
  have fP : Fits w (P + 4) := hfit.of_le (by omega)
  obtain ⟨dg1, dg2, dg3, -⟩ := resRoles C
  unfold iterHypCode
  wram_exec [hP, htwo, hone, hN, hQ, hlen, hPb, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (AnsGetW.exec (z₁.comap (b28 C)) (M := N) (a := a) (f := f)
      (by show z₁.regs gFr = f; subst hz₁; wram_simp)
      (by show z₁.regs gNd = N; subst hz₁; wram_simp)
      (by show CoAnsAt w z₁.mem (z₁.regs gPa) a f; rw [em₁]; subst hz₁; wram_simp; exact ha)
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨hout₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hout₁' : LCosetAt w u₁.mem (u₁.regs gRes) (a.get N) (u₁.regs gFr) := hout₁
  have hlo₁' : f ≤ u₁.regs gFr := hlo₁
  have hhi₁' : u₁.regs gFr ≤ f + AnsGetW.alloc N := hhi₁
  obtain ⟨L, hL⟩ : ∃ v, u₁.regs gRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs gFr = v := ⟨_, rfl⟩
  rw [hL, hF₁] at hout₁'
  rw [hF₁] at hlo₁' hhi₁'
  have u₁one : u₁.regs rone = 1 := by rw [k₁ rone (by simp)]; subst hz₁; wram_simp [hone]
  have u₁zero : u₁.regs rzero = 0 := by rw [k₁ rzero (by simp)]; subst hz₁; wram_simp [hzero]
  have u₁two : u₁.regs rtwo = 2 := by rw [k₁ rtwo (by simp)]; subst hz₁; wram_simp [htwo]
  have u₁three : u₁.regs rthree = 3 := by rw [k₁ rthree (by simp)]; subst hz₁; wram_simp [hthree]
  have u₁N : u₁.regs rN = N := by rw [k₁ rN (by simp)]; subst hz₁; wram_simp
  have u₁ch : u₁.regs rch = Q := by rw [k₁ rch (by simp)]; subst hz₁; wram_simp
  have u₁len : u₁.regs rlen = rest.length := by rw [k₁ rlen (by simp)]; subst hz₁; wram_simp
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hch₁ : HyperInstChainAt w u₁.mem Q rest F₁ := (hch.mono_mem u₁low).mono hlo₁'
  have fE : Fits w (F₁ + 12) := hfit.of_le (by omega)
  have hres : hyperResume O (.iterHyp N rest) a = hyperIterHypStart N rest (a.get N) := rfl
  rw [hres]
  cases rest with
  | nil =>
    have h0 : u₁.regs rlen = 0 := by rw [u₁len]; rfl
    wram_exec [hL, hF₁, u₁one, u₁zero, h0]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; rw [u₁low c hc], fun j hj h₁ h₂ => ?_⟩
    · show GYieldAt coRep (hyperStateAt O) w _ _ (.done ⟨N, a.get N⟩) _
      refine ⟨by wram_simp; omega, by wram_simp, ?_⟩
      show LCosetAt w _ _ (a.get N) _
      wram_simp
      exact (hout₁'.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      rw [k₁ j (by omega)]; subst hz₁; wram_simp
  | cons y rest' =>
    have hne : u₁.regs rlen = rest'.length + 1 := by rw [u₁len]; rfl
    obtain ⟨hQf, hy, hnext⟩ := hch₁
    obtain ⟨Yp, hYp⟩ : ∃ v, u₁.mem Q = v := ⟨_, rfl⟩
    obtain ⟨Nx, hNx⟩ : ∃ v, u₁.mem (Q + 1) = v := ⟨_, rfl⟩
    rw [hYp] at hy
    rw [hNx] at hnext
    have fQ : Fits w (Q + 1) := hfit.of_le (by omega)
    have fl : Fits w (rest'.length + 1) := hfit.of_le (by simp at hlenf; omega)
    have hFa : u₁.regs (abank C (le_28 C) AnsGetW.frontier) = F₁ := hF₁
    have hLa : u₁.regs (abank C (le_28 C) AnsGetW.res) = L := hL
    wram_exec [hL, hF₁, hFa, hLa, u₁one, u₁zero, u₁two, u₁three, u₁N, u₁ch, hne, hYp, hNx]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; rw [u₁low c hc], fun j hj h₁ h₂ => ?_⟩
    · show GYieldAt coRep (hyperStateAt O) w _ _
        (.call (.hyper N y (a.get N)) (.iterHyp N rest')) _
      refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
      · refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
        · show HyperInstAt w _ _ y _
          wram_simp
          exact (hy.mono_mem fun c hc => by sw19co_upd).mono (by omega)
        · show LCosetAt w _ _ (a.get N) _
          wram_simp
          exact (hout₁'.mono_mem fun c hc => by sw19co_upd).mono (by omega)
      · refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp, ?_, by wram_simp,
          by wram_simp [hFa]; simp at hlenf; omega⟩
        wram_simp
        exact (hnext.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      rw [k₁ j (by omega)]; subst hz₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **Kind `3`**: one resumption of the branch loop (`BranchResumeW C hyperObjW 3 3`). -/
theorem branch_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + (41 + bkH C))) {f P : ℕ}
    {st : BranchSt} {a : Ans} (hf : x.regs coFr = f) (hP : x.regs coPa = P)
    (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2)
    (hs : HyperFrameAt O w x.mem P (.branch st) f) (ha : CoAnsAt w x.mem (x.regs coPb) a f)
    (hfit : Fits w (f + BranchResumeW.alloc C hyperObjW st a)) :
    ∃ y, ExecWithin w (branchCode C) x y (BranchResumeW.time C hyperObjW st a + 10) ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes) (hyperResume O (.branch st) a)
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + BranchResumeW.alloc C hyperObjW st a ∧
      (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + (41 + bkH C)), j.val < 7 → j ≠ coFr → j ≠ coRes →
        y.regs j = x.regs j := by
  obtain ⟨Pb, hPb⟩ : ∃ v, x.regs coPb = v := ⟨_, rfl⟩
  rw [hPb] at ha
  obtain ⟨-, -, -, dz1, dz2, dz3, dz4, dz5, dz6, dz7, dz8, dz9, dz10⟩ := resRoles C
  have f3 : Fits w 3 := hfit.of_le (by
    unfold BranchResumeW.alloc BranchResumeW.allocA BranchResumeW.allocFinalOf; omega)
  unfold branchCode
  wram_exec [hP, hPb, hbeta, hhalf, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (BranchResumeW.exec (O := O) (i := 3) C hyperObjW 3 3 hw (z₁.comap (brs C))
      (f := f) (st := st) (a := a)
      (by show z₁.regs zFr = f; subst hz₁; wram_simp)
      (by show z₁.regs zBeta = radix w; subst hz₁; wram_simp)
      (by show z₁.regs zHalf = w / 2; subst hz₁; wram_simp)
      (by show (branchRankRep O 3 3 3).At w z₁.mem (z₁.regs zPf) st f
          rw [em₁]; subst hz₁; wram_simp; exact hs)
      (by show CoAnsAt w z₁.mem (z₁.regs zPa) a f; rw [em₁]; subst hz₁; wram_simp; exact ha)
      (f3.of_le (by omega)) (f3.of_le (by omega)) hfit)
    renamed (abank_injective C _) with u₁ ⟨⟨hY₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hY₁' : GYieldAt coRep (branchRankRep O 3 3 3) w u₁.mem (u₁.regs zRes)
      (branchResume O st a) (u₁.regs zFr) := hY₁
  have hlo₁' : f ≤ u₁.regs zFr := hlo₁
  have hhi₁' : u₁.regs zFr ≤ f + BranchResumeW.alloc C hyperObjW st a := hhi₁
  have hY₂ := gYieldAt_coMapSt (g := HyperSt.branch) (S' := hyperStateAt O) (fun hs => hs) hY₁'
  wram_exec
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
    fun c hc => by wram_simp; rw [hmem₁ c hc, em₁], fun j hj h₁ h₂ => ?_⟩
  · wram_simp; exact hY₂
  · wram_simp
    rw [k₁ j (by omega)]; subst hz₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **Kind `4`, first part**: the cells of the frame, `Λ = a.get N`, the chain cell
`[→Λ, →acc]` (the answers so far, most recent first), `|bs|` and `j + 1`. -/
theorem bundLoad_exec {w : ℕ} (x : Data (7 + (41 + bkH C))) {f P N : ℕ} {D : LCoset N}
    {A₁ A₂ : Finset (Fin N)} {bs : List (List (LCoset N × Finset (Fin N)))} {j : ℕ}
    {acc : List (LCoset N)} {a : Ans} (hf : x.regs coFr = f) (hP : x.regs coPa = P)
    (hone : x.regs rone = 1) (htwo : x.regs rtwo = 2)
    (hs : HyperFrameAt O w x.mem P (.bund N D A₁ A₂ bs j acc) f)
    (ha : CoAnsAt w x.mem (x.regs coPb) a f) (hfit : Fits w (f + bundLoadAlloc N)) :
    ∃ y, ExecWithin w (bundLoadCode C) x y (bundLoadTime N) ∧
      y.regs rN = N ∧ LCosetAt w y.mem (y.regs rD) D (y.regs coFr) ∧
      VSetAt w y.mem (y.regs rA1) A₁ (y.regs coFr) ∧
      VSetAt w y.mem (y.regs rA2) A₂ (y.regs coFr) ∧
      HyperListListAt w y.mem (y.regs rL) bs (y.regs coFr) ∧ y.regs rj = j + 1 ∧
      y.regs rs = bs.length ∧
      MatchChainAt w y.mem (y.regs rcur) (a.get N :: acc) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + bundLoadAlloc N ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (7 + (41 + bkH C)), r.val < 7 ∨ (14 ≤ r.val ∧ r.val < 19) → r ≠ coFr →
        y.regs r = x.regs r := by
  obtain ⟨Pb, hPb⟩ : ∃ v, x.regs coPb = v := ⟨_, rfl⟩
  rw [hPb] at ha
  obtain ⟨hPf, -, -, hN, hD, hA₁, hA₂, hbs, hj, hjlt, -, hacc, -⟩ := hs
  obtain ⟨Pd, hPd⟩ : ∃ v, x.mem (P + 3) = v := ⟨_, rfl⟩
  obtain ⟨Pa1, hPa1⟩ : ∃ v, x.mem (P + 4) = v := ⟨_, rfl⟩
  obtain ⟨Pa2, hPa2⟩ : ∃ v, x.mem (P + 5) = v := ⟨_, rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ v, x.mem (P + 6) = v := ⟨_, rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ v, x.mem (P + 8) = v := ⟨_, rfl⟩
  rw [hPd] at hD
  rw [hPa1] at hA₁
  rw [hPa2] at hA₂
  rw [hPl] at hbs
  rw [hPc] at hacc
  have hbsf := hbs.1
  have hbslen := hbs.2.1
  have hal : bundLoadAlloc N = AnsGetW.alloc N + 2 := rfl
  have htm : bundLoadTime N = AnsGetW.time N + 40 := rfl
  have fP : Fits w (P + 8) := hfit.of_le (by omega)
  obtain ⟨dg1, dg2, dg3, -⟩ := resRoles C
  unfold bundLoadCode
  wram_exec [hP, htwo, hone, hN, hPd, hPa1, hPa2, hPl, hj, hPc, hPb, hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (AnsGetW.exec (z₁.comap (b28 C)) (M := N) (a := a) (f := f)
      (by show z₁.regs gFr = f; subst hz₁; wram_simp)
      (by show z₁.regs gNd = N; subst hz₁; wram_simp)
      (by show CoAnsAt w z₁.mem (z₁.regs gPa) a f; rw [em₁]; subst hz₁; wram_simp; exact ha)
      (hfit.of_le (by omega)))
    renamed (abank_injective C _) with u₁ ⟨⟨hout₁, hlo₁, hhi₁, hmem₁, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + (41 + bkH C)), j.val < 48 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hout₁' : LCosetAt w u₁.mem (u₁.regs gRes) (a.get N) (u₁.regs gFr) := hout₁
  have hlo₁' : f ≤ u₁.regs gFr := hlo₁
  have hhi₁' : u₁.regs gFr ≤ f + AnsGetW.alloc N := hhi₁
  obtain ⟨L, hL⟩ : ∃ v, u₁.regs gRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs gFr = v := ⟨_, rfl⟩
  rw [hL, hF₁] at hout₁'
  rw [hF₁] at hlo₁' hhi₁'
  have u₁one : u₁.regs rone = 1 := by rw [k₁ rone (by simp)]; subst hz₁; wram_simp [hone]
  have u₁N : u₁.regs rN = N := by rw [k₁ rN (by simp)]; subst hz₁; wram_simp
  have u₁D : u₁.regs rD = Pd := by rw [k₁ rD (by simp)]; subst hz₁; wram_simp
  have u₁A1 : u₁.regs rA1 = Pa1 := by rw [k₁ rA1 (by simp)]; subst hz₁; wram_simp
  have u₁A2 : u₁.regs rA2 = Pa2 := by rw [k₁ rA2 (by simp)]; subst hz₁; wram_simp
  have u₁L : u₁.regs rL = Pl := by rw [k₁ rL (by simp)]; subst hz₁; wram_simp
  have u₁j : u₁.regs rj = j := by rw [k₁ rj (by simp)]; subst hz₁; wram_simp
  have u₁ch : u₁.regs rch = Pc := by rw [k₁ rch (by simp)]; subst hz₁; wram_simp
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hPl₁ : u₁.mem Pl = bs.length := by rw [u₁low Pl (by omega), hbslen]
  have fE : Fits w (F₁ + 2) := hfit.of_le (by omega)
  have fj : Fits w (j + 1) := hfit.of_le (by omega)
  have hFa : u₁.regs (abank C (le_28 C) AnsGetW.frontier) = F₁ := hF₁
  have hLa : u₁.regs (abank C (le_28 C) AnsGetW.res) = L := hL
  have hD₁ : LCosetAt w u₁.mem Pd D F₁ := (hD.mono_mem u₁low).mono hlo₁'
  have hA₁₁ : VSetAt w u₁.mem Pa1 A₁ F₁ := (hA₁.mono_mem u₁low).mono hlo₁'
  have hA₂₁ : VSetAt w u₁.mem Pa2 A₂ F₁ := (hA₂.mono_mem u₁low).mono hlo₁'
  have hbs₁ : HyperListListAt w u₁.mem Pl bs F₁ := (hbs.mono_mem u₁low).mono hlo₁'
  have hacc₁ : MatchChainAt w u₁.mem Pc acc F₁ := (hacc.mono_mem u₁low).mono hlo₁'
  wram_exec [hL, hF₁, hFa, hLa, u₁one, u₁ch, u₁L, u₁j]
  refine ⟨by wram_simp [u₁N], ?_, ?_, ?_, ?_, by wram_simp, ?_, ?_,
    by wram_simp [hFa]; omega, by wram_simp [hFa]; omega,
    fun c hc => by wram_simp; rw [u₁low c hc],
    fun r hr h₁ => ?_⟩
  · wram_simp [u₁D]
    exact (hD₁.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · wram_simp [u₁A1]
    exact (hA₁₁.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · wram_simp [u₁A2]
    exact (hA₂₁.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · wram_simp [u₁L]
    exact (hbs₁.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · wram_simp
    rw [hPl₁]
  · wram_simp
    refine ⟨by omega, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact (hout₁'.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · rw [Function.update_self]
      exact (hacc₁.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · wram_simp
    rw [k₁ r (by omega)]; subst hz₁; wram_simp

set_option maxHeartbeats 8000000 in
/-- **Kind `4`, next bundle** (`j + 1 < |bs|`): the record `[→bs[j+1], →A₂]`, the request of the
bundle `j + 1`, the frame of the bundle state `j + 1` with the chain of the answers, the call
record. -/
theorem bundNext_exec {w : ℕ} (x : Data (7 + (41 + bkH C))) {f N : ℕ} {D : LCoset N}
    {A₁ A₂ : Finset (Fin N)} {bs : List (List (LCoset N × Finset (Fin N)))} {j : ℕ}
    {acc : List (LCoset N)} {Λ : LCoset N} (hjs : j + 1 < bs.length)
    (hne : ∀ b ∈ bs, b ≠ []) (hacc : acc.length = j)
    (hf : x.regs coFr = f) (hone : x.regs rone = 1) (hzero : x.regs rzero = 0)
    (hthree : x.regs rthree = 3) (hfour : x.regs rfour = 4) (hN : x.regs rN = N)
    (hD : LCosetAt w x.mem (x.regs rD) D f) (hA₁ : VSetAt w x.mem (x.regs rA1) A₁ f)
    (hA₂ : VSetAt w x.mem (x.regs rA2) A₂ f) (hbs : HyperListListAt w x.mem (x.regs rL) bs f)
    (hj : x.regs rj = j + 1) (hch : MatchChainAt w x.mem (x.regs rcur) (Λ :: acc) f)
    (hfit : Fits w (f + bundNextAlloc)) :
    ∃ y, ExecWithin w (bundNextCode C) x y bundNextTime ∧
      GYieldAt coRep (hyperStateAt O) w y.mem (y.regs coRes)
        (.call (.hyper N ⟨bs[j + 1], A₂⟩ D) (.bund N D A₁ A₂ bs (j + 1) (Λ :: acc)))
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + bundNextAlloc ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ r : Fin (7 + (41 + bkH C)), r.val < 7 → r ≠ coFr → r ≠ coRes →
        y.regs r = x.regs r := by
  obtain ⟨Pd, hPd⟩ : ∃ v, x.regs rD = v := ⟨_, rfl⟩
  obtain ⟨Pa1, hPa1⟩ : ∃ v, x.regs rA1 = v := ⟨_, rfl⟩
  obtain ⟨Pa2, hPa2⟩ : ∃ v, x.regs rA2 = v := ⟨_, rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ v, x.regs rL = v := ⟨_, rfl⟩
  obtain ⟨Pc, hPc⟩ : ∃ v, x.regs rcur = v := ⟨_, rfl⟩
  rw [hPd] at hD
  rw [hPa1] at hA₁
  rw [hPa2] at hA₂
  rw [hPl] at hbs
  rw [hPc] at hch
  obtain ⟨hbsf, hbslen, hbsK⟩ := hbs
  have hK := hbsK (j + 1) hjs
  obtain ⟨Kb, hKb⟩ : ∃ v, x.mem (Pl + 1 + (j + 1)) = v := ⟨_, rfl⟩
  rw [hKb] at hK
  have hal : bundNextAlloc = 18 := rfl
  have htm : bundNextTime = 60 := rfl
  have fE : Fits w (f + 18) := hfit.of_le (by omega)
  have fL : Fits w (Pl + 1 + (j + 1)) := hfit.of_le (by omega)
  have fj : Fits w (j + 1) := hfit.of_le (by omega)
  unfold bundNextCode
  wram_exec [hPl, hj, hKb, hf, hone, hzero, hthree, hfour, hN, hPd, hPa1, hPa2, hPc]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun c hc => by wram_simp,
    fun r hr h₁ h₂ => by wram_simp⟩
  show GYieldAt coRep (hyperStateAt O) w _ _
    (.call (.hyper N ⟨bs[j + 1], A₂⟩ D) (.bund N D A₁ A₂ bs (j + 1) (Λ :: acc))) _
  refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
  · refine ⟨by wram_simp; omega, by wram_simp; rfl, by wram_simp; rfl, ?_, ?_⟩
    · show HyperInstAt w _ _ ⟨bs[j + 1], A₂⟩ _
      wram_simp
      refine ⟨by omega, ?_, ?_⟩
      · sw19co_upd
        rw [hyperUpd_eq _ (by omega)]
        refine (hK.mono_mem ?_).mono ?_
        · intro c hc; sw19co_upd
        · omega
      · sw19co_upd
        rw [hyperUpd_eq _ (by omega)]
        refine (hA₂.mono_mem ?_).mono ?_
        · intro c hc; sw19co_upd
        · omega
    · show LCosetAt w _ _ D _
      wram_simp
      exact (hD.mono_mem fun c hc => by sw19co_upd).mono (by omega)
  · refine ⟨by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp, ?_, ?_, ?_, ?_,
      by wram_simp, hjs, hne, ?_, by simp [hacc]⟩
    · wram_simp
      exact (hD.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      exact (hA₁.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      exact (hA₂.mono_mem fun c hc => by sw19co_upd).mono (by omega)
    · wram_simp
      exact (HyperListListAt.mono_mem ⟨hbsf, hbslen, hbsK⟩ fun c hc => by sw19co_upd).mono
        (by omega)
    · wram_simp
      exact (hch.mono_mem fun c hc => by sw19co_upd).mono (by omega)

end Segments

end HyperW

end ShortestVectorLIP.WordRAM.SW19W
