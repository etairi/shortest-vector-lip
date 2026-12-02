import ShortestVectorLIP.WordRAM.SW19.CoSetStart3
import ShortestVectorLIP.WordRAM.SW19.CoSetIter

/-!
# [SW19, Lemma 15] on the word RAM: the phases of the first transition of CL_Set, part 1 (M9, W5)

The first transition of CL_Set (`setCoStart`) runs one phase per case of `clSet`. Each phase is a
program on `64 + bkP C` registers with the interface below; its exec lemma gives the outcome record
of the case. It proves no numbered statement of [SW19] or of the paper.

## The interface of a phase (`CoSet.PhaseW`)

`qR 0` the request record, `qN 1` the degree `N`, `qL 2`, `qA 3`, `qC 4` the instance
`x = (L, A, C)`, `qD 5` the allowed coset `Δρ`, `qBeta 6`, `qHalf 7`, `qFr 8` the frontier,
`qRes 9` the outcome record, `qX 10`, `qY 11` extra inputs; own registers `12–63`; one shared bank
at `64 + j` (`pb`).

## Contents

* `CoSet.CollStartW kd` (16 registers): the first request of a collection (kinds `4`, `5`): the
  request `[4, N, →bis[0], →D]`, the frame `[4, kd, →r, →bis, 0, 0, →X, →Y]`, the call record.
* `CoSet.NilP C`: the case `|L| = 0`: `liftLabel A`, `liftLabel C` (`LiftLabelW`), the array of the
  two, `IterStepW 2 0`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

/-! ### `CollStartW`: the first request of a collection -/

namespace CollStartW

/-- Input: the request record of the instance (kept). -/
abbrev pr : Fin 16 := 0
/-- Input: the bundle instances (kept). -/
abbrev pbis : Fin 16 := 1
/-- Input: the first extra pointer of the frame (kept). -/
abbrev pX : Fin 16 := 2
/-- Input: the second extra pointer of the frame (kept). -/
abbrev pY : Fin 16 := 3
/-- Input: the degree (kept). -/
abbrev nn : Fin 16 := 4
/-- Input: the allowed coset (kept). -/
abbrev pD : Fin 16 := 5
/-- The frontier. -/
abbrev frontier : Fin 16 := 6
/-- Output: the outcome record. -/
abbrev res : Fin 16 := 7
/-- Constant one. -/
abbrev one : Fin 16 := 8
/-- Address scratch. -/
abbrev t : Fin 16 := 9
/-- Value scratch. -/
abbrev u : Fin 16 := 10
/-- The request record. -/
abbrev rq : Fin 16 := 11
/-- The frame. -/
abbrev fr : Fin 16 := 12
/-- Constant zero. -/
abbrev zero : Fin 16 := 13

/-- **The first request of a collection** of kind `kd`. -/
def program (kd : ℕ) : Code .standard 16 := ram[
  one ← #1; zero ← #0; rq ← frontier; u ← #4; *rq ← u; t ← rq + one; *t ← nn; t ← t + one;
  u ← pbis + one; u ← *u; *t ← u; t ← t + one; *t ← pD;
  fr ← t + one; u ← #4; *fr ← u; t ← fr + one; u ← #kd; *t ← u; t ← t + one; *t ← pr;
  t ← t + one; *t ← pbis; t ← t + one; *t ← zero; t ← t + one; *t ← zero; t ← t + one; *t ← pX;
  t ← t + one; *t ← pY;
  res ← t + one; *res ← zero; t ← res + one; *t ← rq; t ← t + one; *t ← fr; frontier ← t + one ]

/-- The instruction bound. -/
def time : ℕ := 50

/-- The cells written. -/
def alloc : ℕ := 15

variable {O : MembershipOracle}

set_option maxHeartbeats 8000000 in
/-- **The first request of a collection on the word RAM**, generic in the request `rq` and the
state `st`: the outcome record `call rq st`, from the facts that the written cells make `rq` a
request and `st` a state. -/
theorem exec (kd : ℕ) (hkd : kd ≤ 5) {w : ℕ} (x : Data 16) {f Bi : ℕ} {rqv : Req} {st : SetCoSt}
    (hf : x.regs frontier = f) (hbis : x.regs pbis + 1 < f) (hbi : x.mem (x.regs pbis + 1) = Bi)
    (hreq : ∀ (m : ℕ → ℕ) (p F' : ℕ), p = f → F' = f + alloc → (∀ a < f, m a = x.mem a) →
      m p = 4 → m (p + 1) = x.regs nn → m (p + 2) = Bi → m (p + 3) = x.regs pD →
      CoReqAt w m p rqv F')
    (hst : ∀ (m : ℕ → ℕ) (p F' : ℕ), p = f + 4 → F' = f + alloc → (∀ a < f, m a = x.mem a) →
      m p = 4 → m (p + 1) = kd → m (p + 2) = x.regs pr → m (p + 3) = x.regs pbis →
      m (p + 4) = 0 → m (p + 6) = x.regs pX → m (p + 7) = x.regs pY → SetStateAt O w m p st F')
    (hfit : Fits w (f + alloc)) :
    ∃ y, ExecWithin w (program kd) x y time ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs res) (.call rqv st) (y.regs frontier) ∧
      y.regs frontier = f + alloc ∧ (∀ c < f, y.mem c = x.mem c) := by
  have hal : alloc = 15 := rfl
  have f5 : Fits w 5 := hfit.of_le (by omega)
  have f4 : Fits w 4 := hfit.of_le (by omega)
  have fkd : Fits w kd := f5.of_le hkd
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f0 : Fits w 0 := hfit.of_le (by omega)
  have fb : Fits w (x.regs pbis + 1) := hfit.of_le (by omega)
  have fF : Fits w (f + 15) := by rw [← hal]; exact hfit
  unfold program
  wram_exec [hf, hbi]
  refine ⟨⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩, by wram_simp; omega,
    fun c hc => by wram_simp⟩
  · exact hreq _ _ _ (by wram_simp) (by wram_simp; omega) (fun a ha => by wram_simp)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
  · exact hst _ _ _ (by wram_simp) (by wram_simp; omega) (fun a ha => by wram_simp)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
      (by wram_simp)

end CollStartW

/-! ### The interface and the bank of the phases -/

namespace PhaseW

variable {O : MembershipOracle}

/-- The registers of the shared bank of the phases. -/
abbrev bkP (C : MembershipCode O) : ℕ :=
  (32 + KeyBody.bkK C) + 80 + 48 + 40 + (26 + LiftLabelW.bk C) + 30 + 16 + 12

section Regs

variable {M : ℕ}

/-- The request record. -/
abbrev qR : Fin (64 + M) := ⟨0, by omega⟩
/-- The degree `N`. -/
abbrev qN : Fin (64 + M) := ⟨1, by omega⟩
/-- The list `L`. -/
abbrev qL : Fin (64 + M) := ⟨2, by omega⟩
/-- The set `A`. -/
abbrev qA : Fin (64 + M) := ⟨3, by omega⟩
/-- The set `C`. -/
abbrev qC : Fin (64 + M) := ⟨4, by omega⟩
/-- The allowed coset `Δρ`. -/
abbrev qD : Fin (64 + M) := ⟨5, by omega⟩
/-- `radix w`. -/
abbrev qBeta : Fin (64 + M) := ⟨6, by omega⟩
/-- `w / 2`. -/
abbrev qHalf : Fin (64 + M) := ⟨7, by omega⟩
/-- The frontier. -/
abbrev qFr : Fin (64 + M) := ⟨8, by omega⟩
/-- The outcome record. -/
abbrev qRes : Fin (64 + M) := ⟨9, by omega⟩
/-- Extra input. -/
abbrev qX : Fin (64 + M) := ⟨10, by omega⟩
/-- Extra input. -/
abbrev qY : Fin (64 + M) := ⟨11, by omega⟩
/-- Constant one. -/
abbrev pone : Fin (64 + M) := ⟨12, by omega⟩
/-- Constant two. -/
abbrev ptwo : Fin (64 + M) := ⟨13, by omega⟩
/-- Constant zero. -/
abbrev pzero : Fin (64 + M) := ⟨14, by omega⟩
/-- Address scratch. -/
abbrev pt : Fin (64 + M) := ⟨15, by omega⟩
/-- Result scratch. -/
abbrev p1 : Fin (64 + M) := ⟨16, by omega⟩
/-- Result scratch. -/
abbrev p2 : Fin (64 + M) := ⟨17, by omega⟩
/-- Result scratch. -/
abbrev p3 : Fin (64 + M) := ⟨18, by omega⟩
/-- Result scratch. -/
abbrev p4 : Fin (64 + M) := ⟨19, by omega⟩
/-- Result scratch. -/
abbrev p5 : Fin (64 + M) := ⟨20, by omega⟩
/-- Result scratch. -/
abbrev p6 : Fin (64 + M) := ⟨21, by omega⟩

end Regs

section Banks

variable (C : MembershipCode O)

/-- The shared bank of the phases: register `j` of a routine is register `64 + j`. -/
def pb {kk : ℕ} (hk : kk ≤ bkP C) (j : Fin kk) : Fin (64 + bkP C) :=
  ⟨64 + j.val, by have := j.2; omega⟩

theorem pb_injective {kk : ℕ} (hk : kk ≤ bkP C) : (pb C hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [pb] at this; exact Fin.ext (by omega)

theorem pb_ne {kk : ℕ} (hk : kk ≤ bkP C) (j : Fin kk) (r : Fin (64 + bkP C)) (hr : r.val < 64) :
    pb C hk j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [pb] at this; omega

theorem le_map : 16 + (16 + KeyBody.bkK C) ≤ bkP C := by unfold bkP; omega
theorem le_80 : 80 ≤ bkP C := by unfold bkP; omega
theorem le_48 : 48 ≤ bkP C := by unfold bkP; omega
theorem le_40 : 40 ≤ bkP C := by unfold bkP; omega
theorem le_ll : 26 + LiftLabelW.bk C ≤ bkP C := by unfold bkP; omega
theorem le_30 : 30 ≤ bkP C := by unfold bkP; omega
theorem le_16 : 16 ≤ bkP C := by unfold bkP; omega
theorem le_12 : 12 ≤ bkP C := by unfold bkP; omega

/-- A map loop in the bank. -/
abbrev bmap : Fin (16 + (16 + KeyBody.bkK C)) → Fin (64 + bkP C) := pb C (le_map C)
/-- An 80-register routine in the bank. -/
abbrev b80 : Fin 80 → Fin (64 + bkP C) := pb C (le_80 C)
/-- A 48-register routine in the bank. -/
abbrev b48 : Fin 48 → Fin (64 + bkP C) := pb C (le_48 C)
/-- A 40-register routine in the bank. -/
abbrev b40 : Fin 40 → Fin (64 + bkP C) := pb C (le_40 C)
/-- `LiftLabelW` in the bank. -/
abbrev bll : Fin (26 + LiftLabelW.bk C) → Fin (64 + bkP C) := pb C (le_ll C)
/-- A 30-register routine in the bank. -/
abbrev b30 : Fin 30 → Fin (64 + bkP C) := pb C (le_30 C)
/-- A 16-register routine in the bank. -/
abbrev b16 : Fin 16 → Fin (64 + bkP C) := pb C (le_16 C)
/-- A 12-register routine in the bank. -/
abbrev b12 : Fin 12 → Fin (64 + bkP C) := pb C (le_12 C)

end Banks

section Roles

variable {C : MembershipCode O}

/-- `LiftLabelW.pS` in the bank. -/
abbrev llS : Fin (64 + bkP C) := bll C LiftLabelW.pS
/-- `LiftLabelW.beta` in the bank. -/
abbrev llBeta : Fin (64 + bkP C) := bll C LiftLabelW.beta
/-- `LiftLabelW.half` in the bank. -/
abbrev llHalf : Fin (64 + bkP C) := bll C LiftLabelW.half
/-- `LiftLabelW.frontier` in the bank. -/
abbrev llFr : Fin (64 + bkP C) := bll C LiftLabelW.frontier
/-- `LiftLabelW.res` in the bank. -/
abbrev llRes : Fin (64 + bkP C) := bll C LiftLabelW.res
/-- `IterStepW.nn` in the bank. -/
abbrev itN : Fin (64 + bkP C) := b16 C IterStepW.nn
/-- `IterStepW.pxs` in the bank. -/
abbrev itXs : Fin (64 + bkP C) := b16 C IterStepW.pxs
/-- `IterStepW.idx` in the bank. -/
abbrev itIdx : Fin (64 + bkP C) := b16 C IterStepW.idx
/-- `IterStepW.pD` in the bank. -/
abbrev itD : Fin (64 + bkP C) := b16 C IterStepW.pD
/-- `IterStepW.frontier` in the bank. -/
abbrev itFr : Fin (64 + bkP C) := b16 C IterStepW.frontier
/-- `IterStepW.res` in the bank. -/
abbrev itRes : Fin (64 + bkP C) := b16 C IterStepW.res

end Roles

/-- The inputs of `LiftLabelW` and `IterStepW` in the bank are distinct. -/
theorem roles (C : MembershipCode O) :
    (llS (C := C)) ≠ llBeta ∧ (llS (C := C)) ≠ llHalf ∧ (llS (C := C)) ≠ llFr ∧
    (llBeta (C := C)) ≠ llHalf ∧ (llBeta (C := C)) ≠ llFr ∧ (llHalf (C := C)) ≠ llFr ∧
    (itN (C := C)) ≠ itXs ∧ (itN (C := C)) ≠ itIdx ∧ (itN (C := C)) ≠ itD ∧
    (itN (C := C)) ≠ itFr ∧ (itXs (C := C)) ≠ itIdx ∧ (itXs (C := C)) ≠ itD ∧
    (itXs (C := C)) ≠ itFr ∧ (itIdx (C := C)) ≠ itD ∧ (itIdx (C := C)) ≠ itFr ∧
    (itD (C := C)) ≠ itFr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [pb] at this

section Codes

variable (C : MembershipCode O)

/-- `LiftLabelW` in the bank. -/
def llCode : Code .standard (64 + bkP C) := (LiftLabelW.program C).rename (bll C)
/-- `IterStepW rk kd` in the bank. -/
def iterCode (rk kd : ℕ) : Code .standard (64 + bkP C) := (IterStepW.program rk kd).rename (b16 C)

end Codes

end PhaseW

open PhaseW

/-! ### The case `|L| = 0` -/

namespace NilP

variable {O : MembershipOracle} (C : MembershipCode O)

/-- **The case `|L| = 0`**: `CL_Int(liftLabel A, liftLabel C; Δρ)`. -/
def program : Code .standard (64 + bkP C) := ram[
  pone ← #1; ptwo ← #2; pzero ← #0;
  llS ← qA; llBeta ← qBeta; llHalf ← qHalf; llFr ← qFr; ⟪llCode C⟫; p1 ← llRes; qFr ← llFr;
  llS ← qC; llBeta ← qBeta; llHalf ← qHalf; llFr ← qFr; ⟪llCode C⟫; p2 ← llRes; qFr ← llFr;
  p3 ← qFr; *p3 ← ptwo; pt ← p3 + pone; *pt ← p1; pt ← pt + pone; *pt ← p2; pt ← pt + pone;
  qFr ← pt;
  itN ← qN; itXs ← p3; itIdx ← pzero; itD ← qD; itFr ← qFr; ⟪iterCode C 2 0⟫; qRes ← itRes;
  qFr ← itFr ]

/-- The instruction bound. -/
def time (N : ℕ) : ℕ := LiftLabelW.time C N + LiftLabelW.time C N + IterStepW.time + 60

/-- The cells allocated. -/
def alloc (N : ℕ) : ℕ := LiftLabelW.alloc C N + LiftLabelW.alloc C N + 3 + IterStepW.alloc

set_option maxHeartbeats 16000000 in
/-- **The case `|L| = 0` on the word RAM**: the outcome record of the iterated CL_Int instance on
`liftLabel A`, `liftLabel C` with `Δρ`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data (64 + bkP C)) {N f : ℕ} {A Cs : Finset (Fin N)}
    {D : LCoset N} (hf : x.regs qFr = f) (hN : x.regs qN = N)
    (hA : VSetAt w x.mem (x.regs qA) A f) (hC : VSetAt w x.mem (x.regs qC) Cs f)
    (hD : LCosetAt w x.mem (x.regs qD) D f)
    (hbeta : x.regs qBeta = radix w) (hhalf : x.regs qHalf = w / 2)
    (hfit : Fits w (f + alloc C N)) :
    ∃ y, ExecWithin w (program C) x y (time C N) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs qRes)
        (iterStep (intMk N) [liftLabel O A, liftLabel O Cs]
          (.iterInt N [liftLabel O A, liftLabel O Cs]) 0 D) (y.regs qFr) ∧
      f ≤ y.regs qFr ∧ y.regs qFr ≤ f + alloc C N ∧ (∀ c < f, y.mem c = x.mem c) := by
  obtain ⟨Ap, hAp⟩ : ∃ v, x.regs qA = v := ⟨_, rfl⟩
  obtain ⟨Cp, hCp⟩ : ∃ v, x.regs qC = v := ⟨_, rfl⟩
  obtain ⟨Dp, hDp⟩ : ∃ v, x.regs qD = v := ⟨_, rfl⟩
  rw [hAp] at hA
  rw [hCp] at hC
  rw [hDp] at hD
  have hal : alloc C N = LiftLabelW.alloc C N + LiftLabelW.alloc C N + 3 + IterStepW.alloc := rfl
  have hia : IterStepW.alloc = 12 := rfl
  have f2 : Fits w 2 := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16⟩ := roles C
  unfold program
  wram_exec [hAp, hf, hbeta, hhalf]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = x.mem := by subst hz₁; rfl
  wram_call (LiftLabelW.exec C hw (z₁.comap (bll C)) (N := N) (S := A) (f := f)
      (by show z₁.regs llFr = f; subst hz₁; wram_simp)
      (by show z₁.regs llBeta = radix w; subst hz₁; wram_simp)
      (by show z₁.regs llHalf = w / 2; subst hz₁; wram_simp)
      (by show VSetAt w z₁.mem (z₁.regs llS) A f
          have e : z₁.regs llS = Ap := by subst hz₁; wram_simp
          rw [em₁, e]; exact hA)
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₁ ⟨⟨hres₁, hΛ₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => pb_ne C _ l j hj
  have hΛ₁' : LCosetAt w u₁.mem (u₁.regs llRes) (liftLabel O A) (u₁.regs llFr) := hΛ₁
  have hlo₁' : f ≤ u₁.regs llFr := hlo₁
  have hhi₁' : u₁.regs llFr ≤ f + LiftLabelW.alloc C N := hhi₁
  obtain ⟨X₁, hX₁⟩ : ∃ v, u₁.regs llRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs llFr = v := ⟨_, rfl⟩
  rw [hX₁, hF₁] at hΛ₁'
  rw [hF₁] at hlo₁' hhi₁'
  have u₁low : ∀ c < f, u₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have u₁C : u₁.regs qC = Cp := by rw [k₁ qC (by simp)]; subst hz₁; wram_simp [hCp]
  have u₁beta : u₁.regs qBeta = radix w := by
    rw [k₁ qBeta (by simp)]; subst hz₁; wram_simp [hbeta]
  have u₁half : u₁.regs qHalf = w / 2 := by
    rw [k₁ qHalf (by simp)]; subst hz₁; wram_simp [hhalf]
  wram_exec [hX₁, hF₁, u₁C, u₁beta, u₁half]
  refine WP.name fun z₂ hz₂ => ?_
  have em₂ : z₂.mem = u₁.mem := by subst hz₂; rfl
  wram_call (LiftLabelW.exec C hw (z₂.comap (bll C)) (N := N) (S := Cs) (f := F₁)
      (by show z₂.regs llFr = F₁; subst hz₂; wram_simp)
      (by show z₂.regs llBeta = radix w; subst hz₂; wram_simp)
      (by show z₂.regs llHalf = w / 2; subst hz₂; wram_simp)
      (by show VSetAt w z₂.mem (z₂.regs llS) Cs F₁
          have e : z₂.regs llS = Cp := by subst hz₂; wram_simp
          rw [em₂, e]; exact (hC.mono_mem u₁low).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₂ ⟨⟨hres₂, hΛ₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hframe₂⟩
  have k₂ : ∀ j : Fin (64 + bkP C), j.val < 64 → u₂.regs j = z₂.regs j :=
    fun j hj => hframe₂ j fun l => pb_ne C _ l j hj
  have hΛ₂' : LCosetAt w u₂.mem (u₂.regs llRes) (liftLabel O Cs) (u₂.regs llFr) := hΛ₂
  have hlo₂' : F₁ ≤ u₂.regs llFr := hlo₂
  have hhi₂' : u₂.regs llFr ≤ F₁ + LiftLabelW.alloc C N := hhi₂
  obtain ⟨X₂, hX₂⟩ : ∃ v, u₂.regs llRes = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, u₂.regs llFr = v := ⟨_, rfl⟩
  rw [hX₂, hF₂] at hΛ₂'
  rw [hF₂] at hlo₂' hhi₂'
  have u₂low : ∀ c < F₁, u₂.mem c = u₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have u₂one : u₂.regs pone = 1 := by
    rw [k₂ pone (by simp)]; subst hz₂; wram_simp; rw [k₁ pone (by simp)]; subst hz₁; wram_simp
  have u₂two : u₂.regs ptwo = 2 := by
    rw [k₂ ptwo (by simp)]; subst hz₂; wram_simp; rw [k₁ ptwo (by simp)]; subst hz₁; wram_simp
  have u₂zero : u₂.regs pzero = 0 := by
    rw [k₂ pzero (by simp)]; subst hz₂; wram_simp; rw [k₁ pzero (by simp)]; subst hz₁; wram_simp
  have u₂p1 : u₂.regs p1 = X₁ := by
    rw [k₂ p1 (by simp)]; subst hz₂; wram_simp
  have u₂N : u₂.regs qN = N := by
    rw [k₂ qN (by simp)]; subst hz₂; wram_simp; rw [k₁ qN (by simp)]; subst hz₁; wram_simp [hN]
  have u₂D : u₂.regs qD = Dp := by
    rw [k₂ qD (by simp)]; subst hz₂; wram_simp; rw [k₁ qD (by simp)]; subst hz₁; wram_simp [hDp]
  have fF₂ : Fits w (F₂ + 3) := hfit.of_le (by omega)
  have hlowA : ∀ c < f, u₂.mem c = x.mem c := fun c hc => by
    rw [u₂low c (by omega), u₁low c hc]
  wram_exec [hX₂, hF₂, u₂one, u₂two, u₂zero, u₂p1, u₂N, u₂D]
  refine WP.name fun z₃ hz₃ => ?_
  have hlow₃ : ∀ c < F₂, z₃.mem c = u₂.mem c := fun c hc => by
    have c1 : c ≠ F₂ := by omega
    have c2 : c ≠ F₂ + 1 := by omega
    have c3 : c ≠ F₂ + 1 + 1 := by omega
    subst hz₃; wram_simp [c1, c2, c3]
  have hxs : LCosetListAt w z₃.mem F₂ [liftLabel O A, liftLabel O Cs] (F₂ + 1 + 1 + 1) := by
    have e2 : z₃.mem F₂ = 2 := by subst hz₃; wram_simp
    refine ⟨by simp only [List.length_cons, List.length_nil]; omega, by rw [e2]; rfl,
      fun k hk => ?_⟩
    simp only [List.length_cons, List.length_nil] at hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · have e : z₃.mem (F₂ + 1 + 0) = X₁ := by subst hz₃; wram_simp
      rw [e]
      exact ((hΛ₁'.mono_mem fun c hc => by rw [hlow₃ c (by omega), u₂low c hc]).mono
        (by omega))
    · have e : z₃.mem (F₂ + 1 + 1) = X₂ := by subst hz₃; wram_simp
      rw [e]
      exact ((hΛ₂'.mono_mem hlow₃).mono (by omega))
  obtain ⟨hint1, hint2⟩ := IterStepW.int_hyps (O := O) (w := w) [liftLabel O A, liftLabel O Cs] D
  wram_call (IterStepW.exec (O := O) 2 0 (by omega) (by omega) (z₃.comap (b16 C)) (f := F₂ + 1 + 1 + 1)
      (i := 0) (mk := intMk N) (xs := [liftLabel O A, liftLabel O Cs])
      (emb := SetCoSt.iterInt N [liftLabel O A, liftLabel O Cs]) (Λ := D)
      (fun m q f => LCosetListAt w m q [liftLabel O A, liftLabel O Cs] f)
      (fun h hm => h.mono_mem hm) (fun h hf => h.mono hf) (fun h => ⟨h.1, h.2.1⟩) hint1 hint2
      (by show z₃.regs itFr = _; subst hz₃; wram_simp)
      (by show z₃.regs itN = N; subst hz₃; wram_simp)
      (by show LCosetListAt w z₃.mem (z₃.regs itXs) _ _
          have e : z₃.regs itXs = F₂ := by subst hz₃; wram_simp
          rw [e]; exact hxs)
      (by show z₃.regs itIdx = 0; subst hz₃; wram_simp)
      (by show LCosetAt w z₃.mem (z₃.regs itD) D _
          have e : z₃.regs itD = Dp := by subst hz₃; wram_simp
          rw [e]
          exact (hD.mono_mem fun c hc => by
            rw [hlow₃ c (by omega), hlowA c (by omega)]).mono (by omega))
      (hfit.of_le (by omega)))
    renamed (pb_injective C _) with u₃ ⟨⟨hY₃, hlo₃, hhi₃, hmem₃⟩, hframe₃⟩
  have hY₃' : GYieldAt coRep (setStateRep O) w u₃.mem (u₃.regs itRes)
      (iterStep (intMk N) [liftLabel O A, liftLabel O Cs]
        (.iterInt N [liftLabel O A, liftLabel O Cs]) 0 D) (u₃.regs itFr) := hY₃
  have hlo₃' : F₂ + 1 + 1 + 1 ≤ u₃.regs itFr := hlo₃
  have hhi₃' : u₃.regs itFr ≤ F₂ + 1 + 1 + 1 + IterStepW.alloc := hhi₃
  wram_exec
  refine ⟨by unfold time; omega, by wram_simp; exact hY₃', by wram_simp; omega,
    by wram_simp; omega, fun c hc => ?_⟩
  wram_simp
  rw [hmem₃ c (by omega), hlow₃ c (by omega), hlowA c (by omega)]

end NilP

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
