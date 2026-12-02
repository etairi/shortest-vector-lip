import ShortestVectorLIP.WordRAM.SW19.CoSetCollect2

/-!
# [SW19, Lemma 15] on the word RAM: the resumption of CL_Set (M9, W5)

The resumption `setCoResume O` of the coroutine of CL_Set (`WordRAM/SW19/CoSet.lean`) on the word
RAM, in the register roles of `ProcTrans` (`coPa 0` the state, `coPb 1` the answer, `coEnv 2`,
`coBeta 3`, `coHalf 4`, `coFr 5`, `coRes 6`; `WordRAM/SW19/CoApiLayout.lean`). The kind cell of the
frame (`SetStateAt.kind`) selects the case; each case runs in one shared bank at `40 + j`:

* kinds `0`, `1`, `2` (`iterInt`, `iterSet`, `iterHyper`): `IterResumeW` (`CoSetIter.lean`);
* kind `3` (`trans`): `TransResumeW C` (`CoSetTrans.lean`);
* kinds `4`, `5` (`eqMix`, `ne`): `CollectResumeW.program4 C`, `program5 C` (`CoSetCollect2.lean`).

It proves no numbered statement of [SW19] or of the paper.

## Main results

* `SetResumeW.resumeCode C : Code .standard (7 + rkR C)`, `SetResumeW.resumeCost C s a`;
* **`SetResumeW.resume_exec`**: in the shape of `ProcTrans.exec_resume`, the outcome record of
  `setCoResume O s a` within `resumeCost C s a` instructions and cells.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace CoSet

namespace SetResumeW

variable {O : MembershipOracle}

/-- The registers of the bank: those of `TransResumeW` and `CollectResumeW`. -/
abbrev bkR (C : MembershipCode O) : ℕ := 40 + BranchResumeW.bkB C setObjW

/-- The registers beyond the seven roles. -/
abbrev rkR (C : MembershipCode O) : ℕ := 33 + bkR C

/-! ### Registers -/

/-- Constant one. -/
abbrev rone {M : ℕ} : Fin (7 + (33 + M)) := ⟨7, by omega⟩
/-- Address scratch. -/
abbrev rt {M : ℕ} : Fin (7 + (33 + M)) := ⟨8, by omega⟩
/-- The kind of the state. -/
abbrev rkd {M : ℕ} : Fin (7 + (33 + M)) := ⟨9, by omega⟩
/-- Constant `0`. -/
abbrev c0 {M : ℕ} : Fin (7 + (33 + M)) := ⟨10, by omega⟩
/-- Constant `1`. -/
abbrev c1 {M : ℕ} : Fin (7 + (33 + M)) := ⟨11, by omega⟩
/-- Constant `2`. -/
abbrev c2 {M : ℕ} : Fin (7 + (33 + M)) := ⟨12, by omega⟩
/-- Constant `3`. -/
abbrev c3 {M : ℕ} : Fin (7 + (33 + M)) := ⟨13, by omega⟩
/-- Constant `4`. -/
abbrev c4 {M : ℕ} : Fin (7 + (33 + M)) := ⟨14, by omega⟩

section Banks

variable (C : MembershipCode O)

/-- The shared bank: register `j` of a routine with at most `bkR C` registers is register `40 + j`. -/
def abank {kk : ℕ} (hk : kk ≤ bkR C) (j : Fin kk) : Fin (7 + rkR C) :=
  ⟨40 + j.val, by have := j.2; have := hk; unfold rkR; omega⟩

theorem abank_injective {kk : ℕ} (hk : kk ≤ bkR C) : (abank C hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [abank] at this; exact Fin.ext (by omega)

theorem abank_ne {kk : ℕ} (hk : kk ≤ bkR C) (j : Fin kk) (r : Fin (7 + rkR C))
    (hr : r.val < 40) : abank C hk j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [abank] at this; omega

theorem le_44 : 44 ≤ bkR C := by unfold bkR BranchResumeW.bkB; omega
theorem le_big : 40 + BranchResumeW.bkB C setObjW ≤ bkR C := le_refl _

/-- The bank of the iterated instances (`IterResumeW`, 44 registers). -/
abbrev bsm : Fin 44 → Fin (7 + rkR C) := abank C (le_44 C)
/-- The bank of `TransResumeW` and `CollectResumeW`. -/
abbrev bbig : Fin (40 + BranchResumeW.bkB C setObjW) → Fin (7 + rkR C) := abank C (le_big C)

end Banks

section Roles

variable {C : MembershipCode O}

/-- `IterResumeW.pf` in the bank. -/
abbrev sPf : Fin (7 + rkR C) := bsm C IterResumeW.pf
/-- `IterResumeW.pa` in the bank. -/
abbrev sPa : Fin (7 + rkR C) := bsm C IterResumeW.pa
/-- `IterResumeW.beta` in the bank. -/
abbrev sBeta : Fin (7 + rkR C) := bsm C IterResumeW.beta
/-- `IterResumeW.half` in the bank. -/
abbrev sHalf : Fin (7 + rkR C) := bsm C IterResumeW.half
/-- `IterResumeW.frontier` in the bank. -/
abbrev sFr : Fin (7 + rkR C) := bsm C IterResumeW.frontier
/-- `IterResumeW.res` in the bank. -/
abbrev sRes : Fin (7 + rkR C) := bsm C IterResumeW.res
/-- `CollectResumeW.pf` (and `BranchResumeW.pf`) in the bank. -/
abbrev bPf : Fin (7 + rkR C) := bbig C CollectResumeW.pf
/-- `CollectResumeW.pa` in the bank. -/
abbrev bPa : Fin (7 + rkR C) := bbig C CollectResumeW.pa
/-- `CollectResumeW.beta` in the bank. -/
abbrev bBeta : Fin (7 + rkR C) := bbig C CollectResumeW.beta
/-- `CollectResumeW.half` in the bank. -/
abbrev bHalf : Fin (7 + rkR C) := bbig C CollectResumeW.half
/-- `CollectResumeW.frontier` in the bank. -/
abbrev bFr : Fin (7 + rkR C) := bbig C CollectResumeW.frontier
/-- `CollectResumeW.res` in the bank. -/
abbrev bRes : Fin (7 + rkR C) := bbig C CollectResumeW.res

end Roles

/-- The input registers of the routines in the bank are distinct. -/
theorem roles (C : MembershipCode O) :
    (sPf (C := C)) ≠ sPa ∧ (sPf (C := C)) ≠ sBeta ∧ (sPf (C := C)) ≠ sHalf ∧
    (sPf (C := C)) ≠ sFr ∧ (sPa (C := C)) ≠ sBeta ∧ (sPa (C := C)) ≠ sHalf ∧
    (sPa (C := C)) ≠ sFr ∧ (sBeta (C := C)) ≠ sHalf ∧ (sBeta (C := C)) ≠ sFr ∧
    (sHalf (C := C)) ≠ sFr ∧
    (bPf (C := C)) ≠ bPa ∧ (bPf (C := C)) ≠ bBeta ∧ (bPf (C := C)) ≠ bHalf ∧
    (bPf (C := C)) ≠ bFr ∧ (bPa (C := C)) ≠ bBeta ∧ (bPa (C := C)) ≠ bHalf ∧
    (bPa (C := C)) ≠ bFr ∧ (bBeta (C := C)) ≠ bHalf ∧ (bBeta (C := C)) ≠ bFr ∧
    (bHalf (C := C)) ≠ bFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [abank] at this

/-! ### Programs -/

section Program

variable (C : MembershipCode O)

/-- **An iterated instance** (`IterResumeW rk kd`) in the bank. -/
def smallCode (rk kd : ℕ) : Code .standard (7 + rkR C) := ram[
  sPf ← coPa; sPa ← coPb; sBeta ← coBeta; sHalf ← coHalf; sFr ← coFr;
  ⟪(IterResumeW.program rk kd).rename (bsm C)⟫; coRes ← sRes; coFr ← sFr ]

/-- **A resumption with the register file of `CollectResumeW`** (the code `code`) in the bank. -/
def bigCode (code : Code .standard (40 + BranchResumeW.bkB C setObjW)) :
    Code .standard (7 + rkR C) := ram[
  bPf ← coPa; bPa ← coPb; bBeta ← coBeta; bHalf ← coHalf; bFr ← coFr;
  ⟪code.rename (bbig C)⟫; coRes ← bRes; coFr ← bFr ]

/-- **The resumption of CL_Set**: the kind cell of the frame selects the case. -/
def resumeCode : Code .standard (7 + rkR C) := ram[
  rone ← #1; c0 ← #0; c1 ← #1; c2 ← #2; c3 ← #3; c4 ← #4; rt ← coPa + rone; rkd ← *rt;
  if rkd = c0 then [ ⟪smallCode C 2 0⟫ ] else [
    if rkd = c1 then [ ⟪smallCode C 4 1⟫ ] else [
      if rkd = c2 then [ ⟪smallCode C 3 2⟫ ] else [
        if rkd = c3 then [ ⟪bigCode C (TransResumeW.program C)⟫ ] else [
          if rkd = c4 then [ ⟪bigCode C (CollectResumeW.program4 C)⟫ ] else [
            ⟪bigCode C (CollectResumeW.program5 C)⟫ ] ] ] ] ] ]

end Program

/-! ### Costs -/

/-- **The bound charged to the resumption** (instructions and cells) of the state `s` with the
answer `a`. -/
def resumeCost (C : MembershipCode O) : SetCoSt → Ans → ℕ
  | .iterInt N _ _, _ => IterResumeW.time N + IterResumeW.alloc N + 30
  | .iterSet N _ _, _ => IterResumeW.time N + IterResumeW.alloc N + 30
  | .iterHyper N _ _, _ => IterResumeW.time N + IterResumeW.alloc N + 30
  | .trans N x D ys i acc, a =>
    TransResumeW.time C (.trans N x D ys i acc) a + TransResumeW.alloc C (.trans N x D ys i acc) a +
      30
  | .eqMix N x D bs i acc, a =>
    CollectResumeW.time4 C (.eqMix N x D bs i acc) a +
      CollectResumeW.alloc4 C (.eqMix N x D bs i acc) a + 30
  | .ne N x D bs i acc, a =>
    CollectResumeW.time5 C (.ne N x D bs i acc) a + CollectResumeW.alloc5 C (.ne N x D bs i acc) a +
      30

/-! ### The cases -/

section Cases

variable (C : MembershipCode O)

set_option maxHeartbeats 4000000 in
/-- **An iterated instance in the bank**: a run of `IterResumeW rk kd` (`hsub`) from the state at
`coPa` and the answer at `coPb` gives the outcome record at `coRes`. -/
theorem small_exec (rk kd : ℕ) {w : ℕ} (x : Data (7 + rkR C)) {f T A : ℕ} {s : SetCoSt}
    {a : Ans} (hf : x.regs coFr = f)
    (hsub : ∀ z : Data 44, z.regs IterResumeW.frontier = f → z.regs IterResumeW.pf = x.regs coPa →
      z.regs IterResumeW.pa = x.regs coPb → z.mem = x.mem →
      ∃ y, ExecWithin w (IterResumeW.program rk kd) z y T ∧
        GYieldAt coRep (setStateRep O) w y.mem (y.regs IterResumeW.res) (setCoResume O s a)
          (y.regs IterResumeW.frontier) ∧
        f ≤ y.regs IterResumeW.frontier ∧ y.regs IterResumeW.frontier ≤ f + A ∧
        (∀ c < f, y.mem c = z.mem c)) :
    ∃ y, ExecWithin w (smallCode C rk kd) x y (T + 10) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes) (setCoResume O s a) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + A ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + rkR C), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, -⟩ := roles C
  unfold smallCode
  wram_exec [hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (hsub (z₁.comap (bsm C)) (by show z₁.regs sFr = f; subst hz₁; wram_simp)
      (by show z₁.regs sPf = x.regs coPa; subst hz₁; wram_simp)
      (by show z₁.regs sPa = x.regs coPb; subst hz₁; wram_simp) (by show z₁.mem = x.mem; exact em₁))
    renamed (abank_injective C _) with u₁ ⟨⟨hY₁, hlo₁, hhi₁, hmem₁⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + rkR C), j.val < 40 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hY₁' : GYieldAt coRep (setStateRep O) w u₁.mem (u₁.regs sRes) (setCoResume O s a)
      (u₁.regs sFr) := hY₁
  have hlo₁' : f ≤ u₁.regs sFr := hlo₁
  have hhi₁' : u₁.regs sFr ≤ f + A := hhi₁
  wram_exec
  refine ⟨?_, by wram_simp; exact hlo₁', by wram_simp; exact hhi₁',
    fun c hc => by wram_simp; rw [hmem₁ c hc, em₁], fun j hj h₁ h₂ => ?_⟩
  · wram_simp; exact hY₁'
  · wram_simp; rw [k₁ j (by omega)]; subst hz₁; wram_simp

set_option maxHeartbeats 4000000 in
/-- **A resumption with the register file of `CollectResumeW` in the bank**: a run of `code`
(`hsub`) from the state at `coPa` and the answer at `coPb`, with `radix w`, `w / 2`, gives the
outcome record at `coRes`. -/
theorem big_exec (code : Code .standard (40 + BranchResumeW.bkB C setObjW)) {w : ℕ}
    (x : Data (7 + rkR C)) {f T A : ℕ} {s : SetCoSt} {a : Ans} (hf : x.regs coFr = f)
    (hsub : ∀ z : Data (40 + BranchResumeW.bkB C setObjW), z.regs CollectResumeW.frontier = f →
      z.regs CollectResumeW.pf = x.regs coPa → z.regs CollectResumeW.pa = x.regs coPb →
      z.regs CollectResumeW.beta = x.regs coBeta → z.regs CollectResumeW.half = x.regs coHalf →
      z.mem = x.mem →
      ∃ y, ExecWithin w code z y T ∧
        GYieldAt coRep (setStateRep O) w y.mem (y.regs CollectResumeW.res) (setCoResume O s a)
          (y.regs CollectResumeW.frontier) ∧
        f ≤ y.regs CollectResumeW.frontier ∧ y.regs CollectResumeW.frontier ≤ f + A ∧
        (∀ c < f, y.mem c = z.mem c)) :
    ∃ y, ExecWithin w (bigCode C code) x y (T + 10) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes) (setCoResume O s a) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + A ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin (7 + rkR C), j.val < 7 → j ≠ coFr → j ≠ coRes → y.regs j = x.regs j := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := roles C
  unfold bigCode
  wram_exec [hf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (hsub (z₁.comap (bbig C)) (by show z₁.regs bFr = f; subst hz₁; wram_simp)
      (by show z₁.regs bPf = x.regs coPa; subst hz₁; wram_simp)
      (by show z₁.regs bPa = x.regs coPb; subst hz₁; wram_simp)
      (by show z₁.regs bBeta = x.regs coBeta; subst hz₁; wram_simp)
      (by show z₁.regs bHalf = x.regs coHalf; subst hz₁; wram_simp) (by show z₁.mem = x.mem; exact em₁))
    renamed (abank_injective C _) with u₁ ⟨⟨hY₁, hlo₁, hhi₁, hmem₁⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + rkR C), j.val < 40 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => abank_ne C _ l j hj
  have hY₁' : GYieldAt coRep (setStateRep O) w u₁.mem (u₁.regs bRes) (setCoResume O s a)
      (u₁.regs bFr) := hY₁
  have hlo₁' : f ≤ u₁.regs bFr := hlo₁
  have hhi₁' : u₁.regs bFr ≤ f + A := hhi₁
  wram_exec
  refine ⟨?_, by wram_simp; exact hlo₁', by wram_simp; exact hhi₁',
    fun c hc => by wram_simp; rw [hmem₁ c hc, em₁], fun j hj h₁ h₂ => ?_⟩
  · wram_simp; exact hY₁'
  · wram_simp; rw [k₁ j (by omega)]; subst hz₁; wram_simp

end Cases

/-! ### The resumption -/

section Main

variable (C : MembershipCode O)

set_option maxHeartbeats 16000000 in
/-- **The resumption of CL_Set on the word RAM** (refines `setCoResume O`, `O` the oracle of `C`),
as a contract in the shape of `ProcTrans.exec_resume`: with a state `s` at `coPa`
(`setStateRep O`) and an answer `a` at `coPb` (`CoAnsAt`), below the frontier `f`, `radix w` in
`coBeta`, `w / 2` in `coHalf`, and `f + resumeCost C s a` fitting a word, the program writes the
outcome record of `setCoResume O s a` at the address in `coRes`, within `resumeCost C s a`
instructions; `coEnv`, `coBeta`, `coHalf` are kept. -/
theorem resume_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (7 + rkR C)) {f : ℕ} {s : SetCoSt} {a : Ans}
    (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2) (hf : x.regs coFr = f)
    (hs : (setStateRep O).At w x.mem (x.regs coPa) s f)
    (ha : CoAnsAt w x.mem (x.regs coPb) a f) (hfit : Fits w (f + resumeCost C s a)) :
    CitedRun w (resumeCode C) x coFr [coEnv, coBeta, coHalf] f (resumeCost C s a)
      fun y => GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes) (setCoResume O s a)
        (y.regs coFr) := by
  obtain ⟨P, hP⟩ : ∃ v, x.regs coPa = v := ⟨_, rfl⟩
  have hs₀ : SetStateAt O w x.mem P s f := by rw [← hP]; exact hs
  obtain ⟨hPf, -⟩ := hs₀.tag
  have hkind := hs₀.kind
  have f1 : Fits w (P + 1) := hfit.of_le (by omega)
  have f4 : Fits w 4 := hfit.of_le (by cases s <;> simp only [resumeCost] <;> omega)
  have hkeep : ∀ y y₁ : Data (7 + rkR C),
      (∀ j : Fin (7 + rkR C), j.val < 7 → y₁.regs j = x.regs j) →
      (∀ j : Fin (7 + rkR C), j.val < 7 → j ≠ coFr → j ≠ coRes →
        y.regs j = y₁.regs j) →
      ∀ i ∈ [coEnv, coBeta, coHalf], y.regs i = x.regs i := by
    intro y y₁ h₁ hy i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      rw [hy _ (by simp) (by simp) (by simp), h₁ _ (by simp)]
  unfold CitedRun resumeCode
  apply WP.exists_execWithin
  cases s with
  | iterInt N xs i =>
    have hk : x.mem (P + 1) = 0 := hkind
    have hc : resumeCost C (.iterInt N xs i) a = IterResumeW.time N + IterResumeW.alloc N + 30 :=
      rfl
    wram_exec [hP, hk]
    refine WP.name fun y₁ hy₁ => ?_
    have hy₁m : y₁.mem = x.mem := by subst hy₁; rfl
    have hy₁a : y₁.regs coPa = P := by subst hy₁; wram_simp [hP]
    have hy₁b : y₁.regs coPb = x.regs coPb := by subst hy₁; wram_simp
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      small_exec C 2 0 y₁ (f := f) (T := IterResumeW.time N) (A := IterResumeW.alloc N)
        (s := .iterInt N xs i) (a := a) (by subst hy₁; wram_simp [hf])
        (fun z h1 h2 h3 h4 => by
          obtain ⟨y, hy, hY, hlo, hhi, hmem, -⟩ := IterResumeW.exec_iterInt (O := O) z h1
            (by rw [h2, h4, hy₁m, hy₁a]; exact hs₀) (by rw [h3, h4, hy₁m, hy₁b]; exact ha)
            (hfit.of_le (by rw [hc]; omega))
          exact ⟨y, hy, hY, hlo, hhi, hmem⟩)
    refine WP.of_execWithin hy₂ ⟨by rw [hc]; omega, hY₂, hlo₂, by rw [hc]; omega,
      fun c hc' => by rw [hmem₂ c hc', hy₁m], hkeep y₂ y₁ (fun j hj => ?_) hkeep₂⟩
    subst hy₁; wram_simp
  | iterSet N ys i =>
    have hk : x.mem (P + 1) = 1 := hkind
    have hc : resumeCost C (.iterSet N ys i) a = IterResumeW.time N + IterResumeW.alloc N + 30 :=
      rfl
    wram_exec [hP, hk]
    refine WP.name fun y₁ hy₁ => ?_
    have hy₁m : y₁.mem = x.mem := by subst hy₁; rfl
    have hy₁a : y₁.regs coPa = P := by subst hy₁; wram_simp [hP]
    have hy₁b : y₁.regs coPb = x.regs coPb := by subst hy₁; wram_simp
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      small_exec C 4 1 y₁ (f := f) (T := IterResumeW.time N) (A := IterResumeW.alloc N)
        (s := .iterSet N ys i) (a := a) (by subst hy₁; wram_simp [hf])
        (fun z h1 h2 h3 h4 => by
          obtain ⟨y, hy, hY, hlo, hhi, hmem, -⟩ := IterResumeW.exec_iterSet (O := O) z h1
            (by rw [h2, h4, hy₁m, hy₁a]; exact hs₀) (by rw [h3, h4, hy₁m, hy₁b]; exact ha)
            (hfit.of_le (by rw [hc]; omega))
          exact ⟨y, hy, hY, hlo, hhi, hmem⟩)
    refine WP.of_execWithin hy₂ ⟨by rw [hc]; omega, hY₂, hlo₂, by rw [hc]; omega,
      fun c hc' => by rw [hmem₂ c hc', hy₁m], hkeep y₂ y₁ (fun j hj => ?_) hkeep₂⟩
    subst hy₁; wram_simp
  | iterHyper N hs' i =>
    have hk : x.mem (P + 1) = 2 := hkind
    have hc : resumeCost C (.iterHyper N hs' i) a =
        IterResumeW.time N + IterResumeW.alloc N + 30 := rfl
    wram_exec [hP, hk]
    refine WP.name fun y₁ hy₁ => ?_
    have hy₁m : y₁.mem = x.mem := by subst hy₁; rfl
    have hy₁a : y₁.regs coPa = P := by subst hy₁; wram_simp [hP]
    have hy₁b : y₁.regs coPb = x.regs coPb := by subst hy₁; wram_simp
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      small_exec C 3 2 y₁ (f := f) (T := IterResumeW.time N) (A := IterResumeW.alloc N)
        (s := .iterHyper N hs' i) (a := a) (by subst hy₁; wram_simp [hf])
        (fun z h1 h2 h3 h4 => by
          obtain ⟨y, hy, hY, hlo, hhi, hmem, -⟩ := IterResumeW.exec_iterHyper (O := O) z h1
            (by rw [h2, h4, hy₁m, hy₁a]; exact hs₀) (by rw [h3, h4, hy₁m, hy₁b]; exact ha)
            (hfit.of_le (by rw [hc]; omega))
          exact ⟨y, hy, hY, hlo, hhi, hmem⟩)
    refine WP.of_execWithin hy₂ ⟨by rw [hc]; omega, hY₂, hlo₂, by rw [hc]; omega,
      fun c hc' => by rw [hmem₂ c hc', hy₁m], hkeep y₂ y₁ (fun j hj => ?_) hkeep₂⟩
    subst hy₁; wram_simp
  | trans N xs D ys i acc =>
    have hk : x.mem (P + 1) = 3 := hkind
    have hc : resumeCost C (.trans N xs D ys i acc) a =
        TransResumeW.time C (.trans N xs D ys i acc) a +
          TransResumeW.alloc C (.trans N xs D ys i acc) a + 30 := rfl
    wram_exec [hP, hk]
    refine WP.name fun y₁ hy₁ => ?_
    have hy₁m : y₁.mem = x.mem := by subst hy₁; rfl
    have hy₁a : y₁.regs coPa = P := by subst hy₁; wram_simp [hP]
    have hy₁b : y₁.regs coPb = x.regs coPb := by subst hy₁; wram_simp
    have hy₁β : y₁.regs coBeta = radix w := by subst hy₁; wram_simp [hbeta]
    have hy₁h : y₁.regs coHalf = w / 2 := by subst hy₁; wram_simp [hhalf]
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      big_exec C (TransResumeW.program C) y₁ (f := f)
        (T := TransResumeW.time C (.trans N xs D ys i acc) a)
        (A := TransResumeW.alloc C (.trans N xs D ys i acc) a)
        (s := .trans N xs D ys i acc) (a := a) (by subst hy₁; wram_simp [hf])
        (fun z h1 h2 h3 h4 h5 h6 => by
          obtain ⟨y, hy, hY, hlo, hhi, hmem, -⟩ := TransResumeW.exec C hw z h1
            (by rw [show z.regs BranchResumeW.beta = z.regs CollectResumeW.beta from rfl, h4,
              hy₁β])
            (by rw [show z.regs BranchResumeW.half = z.regs CollectResumeW.half from rfl, h5,
              hy₁h])
            (by rw [show z.regs BranchResumeW.pf = z.regs CollectResumeW.pf from rfl, h2, h6, hy₁m,
              hy₁a]; exact hs₀)
            (by rw [show z.regs BranchResumeW.pa = z.regs CollectResumeW.pa from rfl, h3, h6, hy₁m,
              hy₁b]; exact ha)
            (hfit.of_le (by rw [hc]; omega))
          exact ⟨y, hy, hY, hlo, hhi, hmem⟩)
    refine WP.of_execWithin hy₂ ⟨by rw [hc]; omega, hY₂, hlo₂, by rw [hc]; omega,
      fun c hc' => by rw [hmem₂ c hc', hy₁m], hkeep y₂ y₁ (fun j hj => ?_) hkeep₂⟩
    subst hy₁; wram_simp
  | eqMix N xs D bs i acc =>
    have hk : x.mem (P + 1) = 4 := hkind
    have hc : resumeCost C (.eqMix N xs D bs i acc) a =
        CollectResumeW.time4 C (.eqMix N xs D bs i acc) a +
          CollectResumeW.alloc4 C (.eqMix N xs D bs i acc) a + 30 := rfl
    wram_exec [hP, hk]
    refine WP.name fun y₁ hy₁ => ?_
    have hy₁m : y₁.mem = x.mem := by subst hy₁; rfl
    have hy₁a : y₁.regs coPa = P := by subst hy₁; wram_simp [hP]
    have hy₁b : y₁.regs coPb = x.regs coPb := by subst hy₁; wram_simp
    have hy₁β : y₁.regs coBeta = radix w := by subst hy₁; wram_simp [hbeta]
    have hy₁h : y₁.regs coHalf = w / 2 := by subst hy₁; wram_simp [hhalf]
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      big_exec C (CollectResumeW.program4 C) y₁ (f := f)
        (T := CollectResumeW.time4 C (.eqMix N xs D bs i acc) a)
        (A := CollectResumeW.alloc4 C (.eqMix N xs D bs i acc) a)
        (s := .eqMix N xs D bs i acc) (a := a) (by subst hy₁; wram_simp [hf])
        (fun z h1 h2 h3 h4 h5 h6 => by
          obtain ⟨y, hy, hY, hlo, hhi, hmem, -⟩ := CollectResumeW.exec4 C hw z h1
            (by rw [h4, hy₁β]) (by rw [h5, hy₁h]) (by rw [h2, h6, hy₁m, hy₁a]; exact hs₀)
            (by rw [h3, h6, hy₁m, hy₁b]; exact ha) (hfit.of_le (by rw [hc]; omega))
          exact ⟨y, hy, hY, hlo, hhi, hmem⟩)
    refine WP.of_execWithin hy₂ ⟨by rw [hc]; omega, hY₂, hlo₂, by rw [hc]; omega,
      fun c hc' => by rw [hmem₂ c hc', hy₁m], hkeep y₂ y₁ (fun j hj => ?_) hkeep₂⟩
    subst hy₁; wram_simp
  | ne N xs D bs i acc =>
    have hk : x.mem (P + 1) = 5 := hkind
    have hc : resumeCost C (.ne N xs D bs i acc) a =
        CollectResumeW.time5 C (.ne N xs D bs i acc) a +
          CollectResumeW.alloc5 C (.ne N xs D bs i acc) a + 30 := rfl
    wram_exec [hP, hk]
    refine WP.name fun y₁ hy₁ => ?_
    have hy₁m : y₁.mem = x.mem := by subst hy₁; rfl
    have hy₁a : y₁.regs coPa = P := by subst hy₁; wram_simp [hP]
    have hy₁b : y₁.regs coPb = x.regs coPb := by subst hy₁; wram_simp
    have hy₁β : y₁.regs coBeta = radix w := by subst hy₁; wram_simp [hbeta]
    have hy₁h : y₁.regs coHalf = w / 2 := by subst hy₁; wram_simp [hhalf]
    obtain ⟨y₂, hy₂, hY₂, hlo₂, hhi₂, hmem₂, hkeep₂⟩ :=
      big_exec C (CollectResumeW.program5 C) y₁ (f := f)
        (T := CollectResumeW.time5 C (.ne N xs D bs i acc) a)
        (A := CollectResumeW.alloc5 C (.ne N xs D bs i acc) a)
        (s := .ne N xs D bs i acc) (a := a) (by subst hy₁; wram_simp [hf])
        (fun z h1 h2 h3 h4 h5 h6 => by
          obtain ⟨y, hy, hY, hlo, hhi, hmem, -⟩ := CollectResumeW.exec5 C hw z h1
            (by rw [h4, hy₁β]) (by rw [h5, hy₁h]) (by rw [h2, h6, hy₁m, hy₁a]; exact hs₀)
            (by rw [h3, h6, hy₁m, hy₁b]; exact ha) (hfit.of_le (by rw [hc]; omega))
          exact ⟨y, hy, hY, hlo, hhi, hmem⟩)
    refine WP.of_execWithin hy₂ ⟨by rw [hc]; omega, hY₂, hlo₂, by rw [hc]; omega,
      fun c hc' => by rw [hmem₂ c hc', hy₁m], hkeep y₂ y₁ (fun j hj => ?_) hkeep₂⟩
    subst hy₁; wram_simp

end Main

end SetResumeW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
