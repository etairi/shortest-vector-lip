import ShortestVectorLIP.WordRAM.SW19.CoApiLayout

/-!
# [SW19] on the word RAM: the dispatcher of the six procedures (M9, W6)

The one coroutine `sw19Co P₀ … P₅` of [SW19] (`WordRAM/SW19/CoApi.lean`) starts a request with the
procedure of its rank and resumes a state `⟨i, s⟩` with procedure `i`. Given word-RAM transitions
`ProcTrans i (Pᵢ).co` of the six procedures (`WordRAM/SW19/CoApiLayout.lean`), this file builds the
word-RAM transition code `GTransitionCode coRep (sw19Co P₀ … P₅)` of the generic driver
(`WordRAM/Machine/GDriver.lean`): it reads the first cell of the request (its rank, `CoReqAt.tag`)
or of the state (its procedure, `ProcTrans.state_tag`) and runs the code of that procedure. It is
written for an arbitrary family of transitions, so it does not depend on how the procedures are
implemented. It proves no numbered statement of [SW19] or of the paper.

## The registers and the program

The register file is `Fin (7 + (M + 2))` with `M` the largest register count `rk` of the six
procedures: the roles `coPa, …, coRes` (`0–6`) of all procedures, their own registers from `7`
on (one shared bank: procedure `i` runs on the first `7 + rkᵢ` registers, `Fin.castLE`), and two
scratch registers `dT = 7 + M` (the tag) and `dZ = 7 + M + 1` (the constants `0` and `1`). The
dispatch compares the tag with `0` and decrements it, at most five times, so only the constants `0`
and `1` are written (they fit every word width `w ≥ 1`).

## Main definitions and results

* `DispFam P₀ … P₅`: a transition code of each procedure; `DispFam.trans F i` the family indexed
  by `ℕ` (with a null transition code, never run, at the indices `≥ 6`).
* `dispCode c₀ … c₅`: the dispatch on the first cell of the record at `coPa`;
  `dispCode_reach`: it runs `cₜ` on a record with first cell `t ≤ 5`, within `dispκ = 24` more
  instructions, with the memory and the registers below `7 + M` unchanged.
* **`Disp.code F : GTransitionCode coRep (sw19Co P₀ … P₅)`** with `ArgAt := coReqRep`,
  `StateAt := sumStateRep (fun i => (F.trans i).StateAt)`, the roles `0–6`,
  `startTime w r = (F.trans r.rank).startTime w r + dispκ` and
  `resumeTime w ⟨i, s⟩ a = (F.trans i).resumeTime w s a + dispκ`.
* `Disp.codeData_code`: the code part mentions only the six programs and register counts.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

namespace Disp

/-! ### The null transitions (indices `≥ 6`, never run) -/

/-- The representation of the states of `nullCo` (there are none). -/
def nullStateRep : MemRep nullCo.σ :=
  ⟨fun _ _ _ s _ => s.elim, fun h _ => h, fun h _ => h⟩

/-- **The transitions of the unused indices** `i ≥ 6`: no request has rank `i` (`rank_le_five`)
and `nullCo` has no state, so the contracts are vacuous. -/
def nullTrans (i : ℕ) (hi : 6 ≤ i) : ProcTrans i nullCo where
  StateAt := nullStateRep
  state_tag := fun {_ _ _ s _} _ => s.elim
  rk := 0
  startCode := .op (.copy coRes coRes)
  resumeCode := .op (.copy coRes coRes)
  startTime := fun _ _ => 0
  resumeTime := fun _ _ _ => 0
  exec_start := fun {_} _ {_} {q} hq => absurd hq (by have := rank_le_five q; omega)
  exec_resume := fun {_} _ {_} {s} => s.elim

end Disp

/-! ### The family of transitions -/

variable {O : MembershipOracle} {P₀ : ProcCo O 0} {P₁ : ProcCo O 1} {P₂ : ProcCo O 2}
  {P₃ : ProcCo O 3} {P₄ : ProcCo O 4} {P₅ : ProcCo O 5}

/-- **Word-RAM transitions of the six procedures** of [SW19] (CL_Point, CL_Diag, CL_Int, CL_Hyper,
CL_Set, CL_Object), for the procedures `P₀, …, P₅`. -/
structure DispFam (P₀ : ProcCo O 0) (P₁ : ProcCo O 1) (P₂ : ProcCo O 2) (P₃ : ProcCo O 3)
    (P₄ : ProcCo O 4) (P₅ : ProcCo O 5) where
  /-- CL_Point. -/
  t0 : ProcTrans 0 P₀.co
  /-- CL_Diag. -/
  t1 : ProcTrans 1 P₁.co
  /-- CL_Int. -/
  t2 : ProcTrans 2 P₂.co
  /-- CL_Hyper. -/
  t3 : ProcTrans 3 P₃.co
  /-- CL_Set. -/
  t4 : ProcTrans 4 P₄.co
  /-- CL_Object. -/
  t5 : ProcTrans 5 P₅.co

namespace DispFam

/-- **The family indexed by `ℕ`**: procedure `i ≤ 5`, and the null transitions beyond. -/
def trans (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) :
    ∀ i, ProcTrans i (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co i)
  | 0 => F.t0
  | 1 => F.t1
  | 2 => F.t2
  | 3 => F.t3
  | 4 => F.t4
  | 5 => F.t5
  | i + 6 => Disp.nullTrans (i + 6) (by omega)

/-- The largest register count of the six procedures. -/
def maxRk (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) : ℕ :=
  max F.t0.rk (max F.t1.rk (max F.t2.rk (max F.t3.rk (max F.t4.rk F.t5.rk))))

theorem rk0_le (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) : F.t0.rk ≤ F.maxRk + 2 := by
  unfold maxRk; omega
theorem rk1_le (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) : F.t1.rk ≤ F.maxRk + 2 := by
  unfold maxRk; omega
theorem rk2_le (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) : F.t2.rk ≤ F.maxRk + 2 := by
  unfold maxRk; omega
theorem rk3_le (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) : F.t3.rk ≤ F.maxRk + 2 := by
  unfold maxRk; omega
theorem rk4_le (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) : F.t4.rk ≤ F.maxRk + 2 := by
  unfold maxRk; omega
theorem rk5_le (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅) : F.t5.rk ≤ F.maxRk + 2 := by
  unfold maxRk; omega

end DispFam

namespace Disp

/-! ### The dispatch -/

variable {M : ℕ}

/-- Scratch: the tag. -/
abbrev dT : Fin (7 + (M + 2)) := ⟨7 + M, by omega⟩
/-- Scratch: the constants `0`, then `1`. -/
abbrev dZ : Fin (7 + (M + 2)) := ⟨7 + M + 1, by omega⟩

/-- The code of procedure `k ≤ M + 2` in the shared bank (its first `7 + k` registers). -/
def rn {k : ℕ} (h : k ≤ M + 2) : Fin (7 + k) → Fin (7 + (M + 2)) :=
  Fin.castLE (by omega)

theorem rn_injective {k : ℕ} (h : k ≤ M + 2) : (rn h).Injective :=
  Fin.castLE_injective _

/-- Selection of one of six values by a tag (`5` beyond). -/
def sel {α : Type} (a₀ a₁ a₂ a₃ a₄ a₅ : α) : ℕ → α
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂
  | 3 => a₃
  | 4 => a₄
  | _ + 5 => a₅

/-- The instructions of the dispatch, at most. -/
def dispκ : ℕ := 24

/-- **The dispatch** on the first cell `t` of the record at `coPa`: `c₀` if `t = 0`, else `t` is
decremented and compared again, …, `c₅` after five decrements. -/
def dispCode (c₀ c₁ c₂ c₃ c₄ c₅ : Code .standard (7 + (M + 2))) : Code .standard (7 + (M + 2)) :=
  ram[
  dT ← *coPa; dZ ← #0;
  if dT = dZ then [ ⟪c₀⟫ ] else [
    dZ ← #1; dT ← dT - dZ; dZ ← #0;
    if dT = dZ then [ ⟪c₁⟫ ] else [
      dZ ← #1; dT ← dT - dZ; dZ ← #0;
      if dT = dZ then [ ⟪c₂⟫ ] else [
        dZ ← #1; dT ← dT - dZ; dZ ← #0;
        if dT = dZ then [ ⟪c₃⟫ ] else [
          dZ ← #1; dT ← dT - dZ; dZ ← #0;
          if dT = dZ then [ ⟪c₄⟫ ] else [ ⟪c₅⟫ ] ] ] ] ] ]

set_option maxHeartbeats 800000 in
/-- **The dispatch reaches the code of the tag**: on a record whose first cell is `t ≤ 5`, if `cₜ`
leads from every data with the same memory and the same registers below `7 + M` to some `y` with
`P y` within `T` instructions, then so does the dispatch within `T + dispκ`. -/
theorem dispCode_reach {c₀ c₁ c₂ c₃ c₄ c₅ : Code .standard (7 + (M + 2))} {w : ℕ}
    (x : Data (7 + (M + 2))) (t : ℕ) (ht : t ≤ 5) (htag : x.mem (x.regs coPa) = t)
    (hf4 : Fits w 4) {T : ℕ} {P : Data (7 + (M + 2)) → Prop}
    (h : ∀ x' : Data (7 + (M + 2)), x'.mem = x.mem →
      (∀ j : Fin (7 + (M + 2)), j.val < 7 + M → x'.regs j = x.regs j) →
      ∃ y, ExecWithin w (sel c₀ c₁ c₂ c₃ c₄ c₅ t) x' y T ∧ P y) :
    ∃ y, ExecWithin w (dispCode c₀ c₁ c₂ c₃ c₄ c₅) x y (T + dispκ) ∧ P y := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs coPa = p := ⟨_, rfl⟩
  rw [hPA] at htag
  have hf1 : Fits w 1 := hf4.of_le (by omega)
  have hf2 : Fits w 2 := hf4.of_le (by omega)
  have hf3 : Fits w 3 := hf4.of_le (by omega)
  have hk : ∀ x' : Data (7 + (M + 2)), (∀ j : Fin (7 + (M + 2)), j ≠ dT → j ≠ dZ →
      x'.regs j = x.regs j) → x'.mem = x.mem → ∀ j : Fin (7 + (M + 2)), j.val < 7 + M →
      x'.regs j = x.regs j := by
    intro x' hx' hm j hj
    exact hx' j (fun e => by rw [e] at hj; simp at hj) (fun e => by rw [e] at hj; simp at hj)
  unfold dispCode dispκ
  interval_cases t
  · wram_exec [hPA, htag]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨y, hy, hP⟩ := h x₁ (by subst hx₁; rfl)
      (hk x₁ (fun j h1 h2 => by subst hx₁; wram_simp) (by subst hx₁; rfl))
    exact WP.of_execWithin hy ⟨by omega, hP⟩
  · wram_exec [hPA, htag]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨y, hy, hP⟩ := h x₁ (by subst hx₁; rfl)
      (hk x₁ (fun j h1 h2 => by subst hx₁; wram_simp) (by subst hx₁; rfl))
    exact WP.of_execWithin hy ⟨by omega, hP⟩
  · wram_exec [hPA, htag]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨y, hy, hP⟩ := h x₁ (by subst hx₁; rfl)
      (hk x₁ (fun j h1 h2 => by subst hx₁; wram_simp) (by subst hx₁; rfl))
    exact WP.of_execWithin hy ⟨by omega, hP⟩
  · wram_exec [hPA, htag]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨y, hy, hP⟩ := h x₁ (by subst hx₁; rfl)
      (hk x₁ (fun j h1 h2 => by subst hx₁; wram_simp) (by subst hx₁; rfl))
    exact WP.of_execWithin hy ⟨by omega, hP⟩
  · wram_exec [hPA, htag]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨y, hy, hP⟩ := h x₁ (by subst hx₁; rfl)
      (hk x₁ (fun j h1 h2 => by subst hx₁; wram_simp) (by subst hx₁; rfl))
    exact WP.of_execWithin hy ⟨by omega, hP⟩
  · wram_exec [hPA, htag]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨y, hy, hP⟩ := h x₁ (by subst hx₁; rfl)
      (hk x₁ (fun j h1 h2 => by subst hx₁; wram_simp) (by subst hx₁; rfl))
    exact WP.of_execWithin hy ⟨by omega, hP⟩

/-- A `CitedRun` with a weaker postcondition. -/
theorem citedRun_imp {r w : ℕ} {code : Code .standard r} {x : Data r} {fr : Fin r}
    {keep : List (Fin r)} {f T : ℕ} {P Q : Data r → Prop} (h : CitedRun w code x fr keep f T P)
    (hPQ : ∀ y, P y → Q y) : CitedRun w code x fr keep f T Q := by
  obtain ⟨y, hy, hP, h1, h2, h3, h4⟩ := h
  exact ⟨y, hy, hPQ y hP, h1, h2, h3, h4⟩

/-! ### One procedure in the shared bank -/

/-- **The start code of a procedure in the shared bank**, from its contract: on data whose roles
hold the inputs, the renamed start code writes the outcome of `c.start q`. -/
theorem start_renamed {i : ℕ} {c : GStepCo Req Req Ans} (Ti : ProcTrans i c) (hrk : Ti.rk ≤ M + 2)
    {w : ℕ} (x : Data (7 + (M + 2))) {f : ℕ} {q : Req} (hq : q.rank = i) (hw : 2 ≤ w)
    (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2) (hf : x.regs coFr = f)
    (hreq : CoReqAt w x.mem (x.regs coPa) q f) (hfit : Fits w (f + Ti.startTime w q)) :
    ∃ y, ExecWithin w (Ti.startCode.rename (rn hrk)) x y (Ti.startTime w q) ∧
      GYieldAt coRep Ti.StateAt w y.mem (y.regs coRes) (c.start q) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + Ti.startTime w q ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs coEnv = x.regs coEnv ∧ y.regs coBeta = x.regs coBeta ∧
      y.regs coHalf = x.regs coHalf := by
  obtain ⟨y, hy, hout, h1, h2, hmem, hkeep, -⟩ :=
    (Ti.exec_start (x.comap (rn hrk)) hq hw hbeta hhalf hf hreq hfit).rename (rn_injective hrk)
  exact ⟨y, hy, hout, h1, h2, hmem, hkeep coEnv (by simp), hkeep coBeta (by simp),
    hkeep coHalf (by simp)⟩

/-- **The resume code of a procedure in the shared bank**, from its contract. -/
theorem resume_renamed {i : ℕ} {c : GStepCo Req Req Ans} (Ti : ProcTrans i c)
    (hrk : Ti.rk ≤ M + 2) {w : ℕ} (x : Data (7 + (M + 2))) {f : ℕ} {s : c.σ} {a : Ans}
    (hw : 2 ≤ w) (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2)
    (hf : x.regs coFr = f) (hst : Ti.StateAt.At w x.mem (x.regs coPa) s f)
    (hans : CoAnsAt w x.mem (x.regs coPb) a f) (hfit : Fits w (f + Ti.resumeTime w s a)) :
    ∃ y, ExecWithin w (Ti.resumeCode.rename (rn hrk)) x y (Ti.resumeTime w s a) ∧
      GYieldAt coRep Ti.StateAt w y.mem (y.regs coRes) (c.resume s a) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + Ti.resumeTime w s a ∧
      (∀ b < f, y.mem b = x.mem b) ∧
      y.regs coEnv = x.regs coEnv ∧ y.regs coBeta = x.regs coBeta ∧
      y.regs coHalf = x.regs coHalf := by
  obtain ⟨y, hy, hout, h1, h2, hmem, hkeep, -⟩ :=
    (Ti.exec_resume (x.comap (rn hrk)) hw hbeta hhalf hf hst hans hfit).rename
      (rn_injective hrk)
  exact ⟨y, hy, hout, h1, h2, hmem, hkeep coEnv (by simp), hkeep coBeta (by simp),
    hkeep coHalf (by simp)⟩

/-- **The dispatch to a start code**: if the code selected by the tag `i` of a request of rank `i`
is the start code of `Ti` in the shared bank, the dispatch writes the outcome of `c.start q`
within `Ti.startTime w q + dispκ` instructions. -/
theorem start_of {c₀ c₁ c₂ c₃ c₄ c₅ : Code .standard (7 + (M + 2))} {i : ℕ} (hi : i ≤ 5)
    {c : GStepCo Req Req Ans} (Ti : ProcTrans i c) (hrk : Ti.rk ≤ M + 2)
    (hsel : sel c₀ c₁ c₂ c₃ c₄ c₅ i = Ti.startCode.rename (rn hrk)) {w : ℕ}
    (x : Data (7 + (M + 2))) {f : ℕ} {q : Req} (hq : q.rank = i) (hw : 2 ≤ w)
    (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2) (hf : x.regs coFr = f)
    (hreq : CoReqAt w x.mem (x.regs coPa) q f)
    (hfit : Fits w (f + (Ti.startTime w q + dispκ))) :
    CitedRun w (dispCode c₀ c₁ c₂ c₃ c₄ c₅) x coFr [coEnv, coBeta, coHalf] f
      (Ti.startTime w q + dispκ)
      fun y => GYieldAt coRep Ti.StateAt w y.mem (y.regs coRes) (c.start q) (y.regs coFr) := by
  have hf4 : Fits w 4 := hfit.of_le (by unfold dispκ; omega)
  have htag : x.mem (x.regs coPa) = i := by rw [hreq.tag, hq]
  obtain ⟨y, hy, hout, h1, h2, hmem, he, hb, hh⟩ :
      ∃ y, ExecWithin w (dispCode c₀ c₁ c₂ c₃ c₄ c₅) x y (Ti.startTime w q + dispκ) ∧
        (GYieldAt coRep Ti.StateAt w y.mem (y.regs coRes) (c.start q) (y.regs coFr) ∧
        f ≤ y.regs coFr ∧ y.regs coFr ≤ f + Ti.startTime w q ∧ (∀ a < f, y.mem a = x.mem a) ∧
        y.regs coEnv = x.regs coEnv ∧ y.regs coBeta = x.regs coBeta ∧
        y.regs coHalf = x.regs coHalf) := by
    refine dispCode_reach x i hi htag hf4 fun x' hm hr => ?_
    rw [hsel]
    have hr' : ∀ j : Fin (7 + (M + 2)), j.val < 7 → x'.regs j = x.regs j :=
      fun j hj => hr j (by omega)
    have e₀ : x'.regs coPa = x.regs coPa := hr' coPa (by simp)
    have e₂ : x'.regs coEnv = x.regs coEnv := hr' coEnv (by simp)
    have e₃ : x'.regs coBeta = x.regs coBeta := hr' coBeta (by simp)
    have e₄ : x'.regs coHalf = x.regs coHalf := hr' coHalf (by simp)
    have e₅ : x'.regs coFr = x.regs coFr := hr' coFr (by simp)
    obtain ⟨y, hy, hout, h1, h2, hmem, he, hb, hh⟩ :=
      start_renamed Ti hrk x' hq hw (by rw [e₃, hbeta]) (by rw [e₄, hhalf]) (by rw [e₅, hf])
        (by rw [e₀, hm]; exact hreq) (hfit.of_le (by omega))
    exact ⟨y, hy, hout, h1, h2, fun a ha => by rw [hmem a ha, hm], by rw [he, e₂],
      by rw [hb, e₃], by rw [hh, e₄]⟩
  refine ⟨y, hy, hout, h1, by omega, hmem, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact he
  · exact hb
  · exact hh

/-- **The dispatch to a resume code**: the same for a state record whose first cell is `i`. -/
theorem resume_of {c₀ c₁ c₂ c₃ c₄ c₅ : Code .standard (7 + (M + 2))} {i : ℕ} (hi : i ≤ 5)
    {c : GStepCo Req Req Ans} (Ti : ProcTrans i c) (hrk : Ti.rk ≤ M + 2)
    (hsel : sel c₀ c₁ c₂ c₃ c₄ c₅ i = Ti.resumeCode.rename (rn hrk)) {w : ℕ}
    (x : Data (7 + (M + 2))) {f : ℕ} {s : c.σ} {a : Ans} (hw : 2 ≤ w)
    (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2) (hf : x.regs coFr = f)
    (hst : Ti.StateAt.At w x.mem (x.regs coPa) s f) (hans : CoAnsAt w x.mem (x.regs coPb) a f)
    (hfit : Fits w (f + (Ti.resumeTime w s a + dispκ))) :
    CitedRun w (dispCode c₀ c₁ c₂ c₃ c₄ c₅) x coFr [coEnv, coBeta, coHalf] f
      (Ti.resumeTime w s a + dispκ)
      fun y => GYieldAt coRep Ti.StateAt w y.mem (y.regs coRes) (c.resume s a)
        (y.regs coFr) := by
  have hf4 : Fits w 4 := hfit.of_le (by unfold dispκ; omega)
  have htag : x.mem (x.regs coPa) = i := (Ti.state_tag hst).2
  obtain ⟨y, hy, hout, h1, h2, hmem, he, hb, hh⟩ :
      ∃ y, ExecWithin w (dispCode c₀ c₁ c₂ c₃ c₄ c₅) x y (Ti.resumeTime w s a + dispκ) ∧
        (GYieldAt coRep Ti.StateAt w y.mem (y.regs coRes) (c.resume s a) (y.regs coFr) ∧
        f ≤ y.regs coFr ∧ y.regs coFr ≤ f + Ti.resumeTime w s a ∧
        (∀ b < f, y.mem b = x.mem b) ∧
        y.regs coEnv = x.regs coEnv ∧ y.regs coBeta = x.regs coBeta ∧
        y.regs coHalf = x.regs coHalf) := by
    refine dispCode_reach x i hi htag hf4 fun x' hm hr => ?_
    rw [hsel]
    have hr' : ∀ j : Fin (7 + (M + 2)), j.val < 7 → x'.regs j = x.regs j :=
      fun j hj => hr j (by omega)
    have e₀ : x'.regs coPa = x.regs coPa := hr' coPa (by simp)
    have e₁ : x'.regs coPb = x.regs coPb := hr' coPb (by simp)
    have e₂ : x'.regs coEnv = x.regs coEnv := hr' coEnv (by simp)
    have e₃ : x'.regs coBeta = x.regs coBeta := hr' coBeta (by simp)
    have e₄ : x'.regs coHalf = x.regs coHalf := hr' coHalf (by simp)
    have e₅ : x'.regs coFr = x.regs coFr := hr' coFr (by simp)
    obtain ⟨y, hy, hout, h1, h2, hmem, he, hb, hh⟩ :=
      resume_renamed Ti hrk x' hw (by rw [e₃, hbeta]) (by rw [e₄, hhalf]) (by rw [e₅, hf])
        (by rw [e₀, hm]; exact hst) (by rw [e₁, hm]; exact hans) (hfit.of_le (by omega))
    exact ⟨y, hy, hout, h1, h2, fun b hb => by rw [hmem b hb, hm], by rw [he, e₂],
      by rw [hb, e₃], by rw [hh, e₄]⟩
  refine ⟨y, hy, hout, h1, by omega, hmem, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact he
  · exact hb
  · exact hh

/-! ### The transition code of the one coroutine -/

variable (F : DispFam P₀ P₁ P₂ P₃ P₄ P₅)

/-- The start code: the dispatch to the six start codes in the shared bank. -/
def startCode : Code .standard (7 + (F.maxRk + 2)) :=
  dispCode (F.t0.startCode.rename (rn F.rk0_le)) (F.t1.startCode.rename (rn F.rk1_le))
    (F.t2.startCode.rename (rn F.rk2_le)) (F.t3.startCode.rename (rn F.rk3_le))
    (F.t4.startCode.rename (rn F.rk4_le)) (F.t5.startCode.rename (rn F.rk5_le))

/-- The resume code: the dispatch to the six resume codes in the shared bank. -/
def resumeCode : Code .standard (7 + (F.maxRk + 2)) :=
  dispCode (F.t0.resumeCode.rename (rn F.rk0_le)) (F.t1.resumeCode.rename (rn F.rk1_le))
    (F.t2.resumeCode.rename (rn F.rk2_le)) (F.t3.resumeCode.rename (rn F.rk3_le))
    (F.t4.resumeCode.rename (rn F.rk4_le)) (F.t5.resumeCode.rename (rn F.rk5_le))

/-- The representation of the states of the one coroutine. -/
def stateRep : MemRep (sw19Co P₀ P₁ P₂ P₃ P₄ P₅).σ :=
  sumStateRep fun i => (F.trans i).StateAt

/-- The start time: that of the procedure of the request, plus the dispatch. -/
def startTime (w : ℕ) (q : Req) : ℕ :=
  (F.trans q.rank).startTime w q + dispκ

/-- The resume time: that of the procedure of the state, plus the dispatch. -/
def resumeTime (w : ℕ) (s : (sw19Co P₀ P₁ P₂ P₃ P₄ P₅).σ) (a : Ans) : ℕ :=
  (F.trans s.1).resumeTime w s.2 a + dispκ

set_option maxHeartbeats 800000 in
/-- **The start code computes the start of the one coroutine.** -/
theorem exec_start {w : ℕ} (x : Data (7 + (F.maxRk + 2))) {f : ℕ} {q : Req} (hw : 2 ≤ w)
    (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2) (hf : x.regs coFr = f)
    (hreq : CoReqAt w x.mem (x.regs coPa) q f) (hfit : Fits w (f + startTime F w q)) :
    CitedRun w (startCode F) x coFr [coEnv, coBeta, coHalf] f (startTime F w q)
      fun y => GYieldAt coRep (stateRep F) w y.mem (y.regs coRes)
        ((sw19Co P₀ P₁ P₂ P₃ P₄ P₅).start q) (y.regs coFr) := by
  cases q with
  | point N v D =>
    exact citedRun_imp (start_of (i := 0) (by omega) F.t0 F.rk0_le rfl x rfl hw hbeta hhalf hf
      hreq hfit) fun y h => gYieldAt_sumCo (S := fun i => (F.trans i).StateAt) 0 h
  | diag n A D =>
    exact citedRun_imp (start_of (i := 1) (by omega) F.t1 F.rk1_le rfl x rfl hw hbeta hhalf hf
      hreq hfit) fun y h => gYieldAt_sumCo (S := fun i => (F.trans i).StateAt) 1 h
  | int N T D =>
    exact citedRun_imp (start_of (i := 2) (by omega) F.t2 F.rk2_le rfl x rfl hw hbeta hhalf hf
      hreq hfit) fun y h => gYieldAt_sumCo (S := fun i => (F.trans i).StateAt) 2 h
  | hyper N y D =>
    exact citedRun_imp (start_of (i := 3) (by omega) F.t3 F.rk3_le rfl x rfl hw hbeta hhalf hf
      hreq hfit) fun y h => gYieldAt_sumCo (S := fun i => (F.trans i).StateAt) 3 h
  | set N y D =>
    exact citedRun_imp (start_of (i := 4) (by omega) F.t4 F.rk4_le rfl x rfl hw hbeta hhalf hf
      hreq hfit) fun y h => gYieldAt_sumCo (S := fun i => (F.trans i).StateAt) 4 h
  | obj N X D =>
    exact citedRun_imp (start_of (i := 5) (by omega) F.t5 F.rk5_le rfl x rfl hw hbeta hhalf hf
      hreq hfit) fun y h => gYieldAt_sumCo (S := fun i => (F.trans i).StateAt) 5 h

set_option maxHeartbeats 800000 in
/-- **The resume code computes the resumption of the one coroutine.** -/
theorem exec_resume {w : ℕ} (x : Data (7 + (F.maxRk + 2))) {f : ℕ}
    {st : (sw19Co P₀ P₁ P₂ P₃ P₄ P₅).σ} {a : Ans} (hw : 2 ≤ w)
    (hbeta : x.regs coBeta = radix w) (hhalf : x.regs coHalf = w / 2) (hf : x.regs coFr = f)
    (hst : (stateRep F).At w x.mem (x.regs coPa) st f) (hans : CoAnsAt w x.mem (x.regs coPb) a f)
    (hfit : Fits w (f + resumeTime F w st a)) :
    CitedRun w (resumeCode F) x coFr [coEnv, coBeta, coHalf] f (resumeTime F w st a)
      fun y => GYieldAt coRep (stateRep F) w y.mem (y.regs coRes)
        ((sw19Co P₀ P₁ P₂ P₃ P₄ P₅).resume st a) (y.regs coFr) := by
  obtain ⟨i, s⟩ := st
  match i, s, hst, hfit with
  | 0, s, hst, hfit =>
    exact citedRun_imp (resume_of (i := 0) (by omega) F.t0 F.rk0_le rfl x hw hbeta hhalf hf hst
      hans hfit) fun y h => gYieldAt_sumCo (S := fun i => (F.trans i).StateAt) 0 h
  | 1, s, hst, hfit =>
    exact citedRun_imp (resume_of (i := 1) (by omega) F.t1 F.rk1_le rfl x hw hbeta hhalf hf hst
      hans hfit) fun y h => gYieldAt_sumCo (S := fun i => (F.trans i).StateAt) 1 h
  | 2, s, hst, hfit =>
    exact citedRun_imp (resume_of (i := 2) (by omega) F.t2 F.rk2_le rfl x hw hbeta hhalf hf hst
      hans hfit) fun y h => gYieldAt_sumCo (S := fun i => (F.trans i).StateAt) 2 h
  | 3, s, hst, hfit =>
    exact citedRun_imp (resume_of (i := 3) (by omega) F.t3 F.rk3_le rfl x hw hbeta hhalf hf hst
      hans hfit) fun y h => gYieldAt_sumCo (S := fun i => (F.trans i).StateAt) 3 h
  | 4, s, hst, hfit =>
    exact citedRun_imp (resume_of (i := 4) (by omega) F.t4 F.rk4_le rfl x hw hbeta hhalf hf hst
      hans hfit) fun y h => gYieldAt_sumCo (S := fun i => (F.trans i).StateAt) 4 h
  | 5, s, hst, hfit =>
    exact citedRun_imp (resume_of (i := 5) (by omega) F.t5 F.rk5_le rfl x hw hbeta hhalf hf hst
      hans hfit) fun y h => gYieldAt_sumCo (S := fun i => (F.trans i).StateAt) 5 h
  | _ + 6, s, _, _ => exact s.elim

/-- The register roles are distinct. -/
theorem roles_nodup :
    ([coPa, coPb, coEnv, coBeta, coHalf, coFr, coRes] : List (Fin (7 + (F.maxRk + 2)))).Nodup := by
  simp

/-- **The word-RAM transition code of the one coroutine of [SW19]**, from transitions of its six
procedures: the requests are the arguments (`coReqRep`), a state `⟨i, s⟩` is the state `s` of
procedure `i`, and each transition dispatches on the first cell of its input record. -/
def code : GTransitionCode coRep (sw19Co P₀ P₁ P₂ P₃ P₄ P₅) where
  ArgAt := coReqRep
  StateAt := stateRep F
  r := 7 + (F.maxRk + 2)
  startCode := startCode F
  resumeCode := resumeCode F
  pa := coPa
  pb := coPb
  env := coEnv
  beta := coBeta
  half := coHalf
  frontier := coFr
  res := coRes
  roles_nodup := roles_nodup F
  startTime := startTime F
  resumeTime := resumeTime F
  exec_start := fun {_} x {_} {_} hw hbeta hhalf hf _ harg hfit =>
    exec_start F x hw hbeta hhalf hf harg hfit
  exec_resume := fun {_} x {_} {_} {_} hw hbeta hhalf hf _ hst hans hfit =>
    exec_resume F x hw hbeta hhalf hf hst hans hfit

/-- The start time of the transition code. -/
theorem code_startTime (w : ℕ) (q : Req) :
    (code F).startTime w q = (F.trans q.rank).startTime w q + dispκ :=
  rfl

/-- The resume time of the transition code. -/
theorem code_resumeTime (w i : ℕ) (s : (procFamily P₀.co P₁.co P₂.co P₃.co P₄.co P₅.co i).σ)
    (a : Ans) : (code F).resumeTime w ⟨i, s⟩ a = (F.trans i).resumeTime w s a + dispκ :=
  rfl

/-- **One fixed program**: the code part of the transition code mentions only the six programs
of the procedures and their register counts. -/
theorem codeData_code : (code F).codeData =
    ⟨7 + (F.maxRk + 2), startCode F, resumeCode F, coPa, coPb, coEnv, coBeta, coHalf, coFr, coRes,
      roles_nodup F⟩ :=
  rfl

end Disp

end ShortestVectorLIP.WordRAM.SW19W
