import ShortestVectorLIP.WordRAM.SW19.CoSetW1
import ShortestVectorLIP.WordRAM.SW19.CoDiag3

/-!
# [SW19, Lemma 15] on the word RAM: the first transition of CL_Set, the dispatcher (M9, W5)

The program of the first transition of CL_Set (`setCoStart`), generic in the codes `cs`, `ct` of the
phases of the cases `|A| ≤ 1` and "transitive". Registers `7 + rkS C`: the roles `0–6` of the W-API,
own registers `7–63`, one shared bank at `64 + j` for the phases (`64 + bkP C` registers each,
`WordRAM/SW19/CoSetStart4.lean` …) and `DiagScanW`, `MinOrbitW`, `DiagEqW`. The phases clobber the
bank, so the phase interface is set again before every phase (`setupCode`). It proves no numbered
statement of [SW19] or of the paper.

* `CoSet.SetStartW.leaf_exec`: a phase that writes an outcome record, followed by the copy of its
  outcome and frontier into the roles, in the contract shape of `ProcTrans`.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19 Algorithm.SW19.CLSet

namespace CoSet

namespace SetStartW

open PhaseW

variable {O : MembershipOracle}

/-- The registers beyond the seven roles. -/
abbrev rkS (C : MembershipCode O) : ℕ := 57 + (64 + bkP C)

section Regs

variable {M : ℕ}

/-- The degree `N`. -/
abbrev sN : Fin (7 + (57 + M)) := ⟨7, by omega⟩
/-- The instance `x`. -/
abbrev sX : Fin (7 + (57 + M)) := ⟨8, by omega⟩
/-- The allowed coset `Δρ`. -/
abbrev sD : Fin (7 + (57 + M)) := ⟨9, by omega⟩
/-- The list `L`. -/
abbrev sL : Fin (7 + (57 + M)) := ⟨10, by omega⟩
/-- The set `A`. -/
abbrev sA : Fin (7 + (57 + M)) := ⟨11, by omega⟩
/-- The set `C`. -/
abbrev sC : Fin (7 + (57 + M)) := ⟨12, by omega⟩
/-- `|L|`. -/
abbrev sLen : Fin (7 + (57 + M)) := ⟨13, by omega⟩
/-- `|A|`. -/
abbrev sCnt : Fin (7 + (57 + M)) := ⟨14, by omega⟩
/-- Constant one. -/
abbrev sone : Fin (7 + (57 + M)) := ⟨15, by omega⟩
/-- Constant two. -/
abbrev stwo : Fin (7 + (57 + M)) := ⟨16, by omega⟩
/-- Address scratch. -/
abbrev st : Fin (7 + (57 + M)) := ⟨17, by omega⟩
/-- The keys of the canonical triples. -/
abbrev sK : Fin (7 + (57 + M)) := ⟨18, by omega⟩
/-- The number of classes of canonical triples. -/
abbrev sc1 : Fin (7 + (57 + M)) := ⟨19, by omega⟩
/-- `A₁`. -/
abbrev sA1 : Fin (7 + (57 + M)) := ⟨20, by omega⟩
/-- The flag `A₁ ≠ A`. -/
abbrev sNeq : Fin (7 + (57 + M)) := ⟨21, by omega⟩
/-- The canonical orbits. -/
abbrev sOs : Fin (7 + (57 + M)) := ⟨22, by omega⟩
/-- The number of distinct canonical orbits. -/
abbrev sd1 : Fin (7 + (57 + M)) := ⟨23, by omega⟩
/-- The bundles. -/
abbrev sQ : Fin (7 + (57 + M)) := ⟨24, by omega⟩
/-- `A₁ ∪ C`. -/
abbrev sB : Fin (7 + (57 + M)) := ⟨25, by omega⟩
/-- `A ∖ A₁`. -/
abbrev sA2 : Fin (7 + (57 + M)) := ⟨26, by omega⟩
/-- The number of bundles. -/
abbrev sNb : Fin (7 + (57 + M)) := ⟨27, by omega⟩
/-- Constant zero. -/
abbrev szero : Fin (7 + (57 + M)) := ⟨28, by omega⟩
/-- The first coset `Θ₀`. -/
abbrev sTh : Fin (7 + (57 + M)) := ⟨29, by omega⟩

end Regs

section Banks

variable (C : MembershipCode O)

/-- The shared bank: register `j` of a routine is register `64 + j`. -/
def sb {kk : ℕ} (hk : kk ≤ 64 + bkP C) (j : Fin kk) : Fin (7 + rkS C) :=
  ⟨64 + j.val, by have := j.2; simp only [rkS]; omega⟩

theorem sb_injective {kk : ℕ} (hk : kk ≤ 64 + bkP C) : (sb C hk).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [sb] at this; exact Fin.ext (by omega)

theorem sb_ne {kk : ℕ} (hk : kk ≤ 64 + bkP C) (j : Fin kk) (r : Fin (7 + rkS C)) (hr : r.val < 64) :
    sb C hk j ≠ r := by
  intro e; have := congrArg Fin.val e; simp only [sb] at this; omega

theorem le_ph : 64 + bkP C ≤ 64 + bkP C := le_rfl
theorem le_12 : 12 ≤ 64 + bkP C := by omega
theorem le_82 : 82 ≤ 64 + bkP C := by unfold bkP KeyBody.bkK; omega

/-- A phase in the bank. -/
abbrev sph : Fin (64 + bkP C) → Fin (7 + rkS C) := sb C (le_ph C)
/-- A 12-register routine in the bank. -/
abbrev s12 : Fin 12 → Fin (7 + rkS C) := sb C (le_12 C)
/-- `MinOrbitW` in the bank. -/
abbrev s82 : Fin 82 → Fin (7 + rkS C) := sb C (le_82 C)

end Banks

section Roles

variable {C : MembershipCode O}

/-- `qR` of a phase. -/
abbrev φR : Fin (7 + rkS C) := sph C qR
/-- `qN` of a phase. -/
abbrev φN : Fin (7 + rkS C) := sph C qN
/-- `qL` of a phase. -/
abbrev φL : Fin (7 + rkS C) := sph C qL
/-- `qA` of a phase. -/
abbrev φA : Fin (7 + rkS C) := sph C qA
/-- `qC` of a phase. -/
abbrev φC : Fin (7 + rkS C) := sph C qC
/-- `qD` of a phase. -/
abbrev φD : Fin (7 + rkS C) := sph C qD
/-- `qBeta` of a phase. -/
abbrev φBeta : Fin (7 + rkS C) := sph C qBeta
/-- `qHalf` of a phase. -/
abbrev φHalf : Fin (7 + rkS C) := sph C qHalf
/-- `qFr` of a phase. -/
abbrev φFr : Fin (7 + rkS C) := sph C qFr
/-- `qRes` of a phase. -/
abbrev φRes : Fin (7 + rkS C) := sph C qRes
/-- `qX` of a phase. -/
abbrev φX : Fin (7 + rkS C) := sph C qX
/-- `qY` of a phase. -/
abbrev φY : Fin (7 + rkS C) := sph C qY
/-- `p1` of a phase. -/
abbrev φp1 : Fin (7 + rkS C) := sph C p1
/-- `p2` of a phase. -/
abbrev φp2 : Fin (7 + rkS C) := sph C p2
/-- `p3` of a phase. -/
abbrev φp3 : Fin (7 + rkS C) := sph C p3
/-- `DiagScanW.pA` in the bank. -/
abbrev dsA : Fin (7 + rkS C) := s12 C DiagScanW.pA
/-- `DiagScanW.cnt` in the bank. -/
abbrev dsCnt : Fin (7 + rkS C) := s12 C DiagScanW.cnt
/-- `DiagEqW.pX` in the bank. -/
abbrev deX : Fin (7 + rkS C) := s12 C DiagEqW.pX
/-- `DiagEqW.pY` in the bank. -/
abbrev deY : Fin (7 + rkS C) := s12 C DiagEqW.pY
/-- `DiagEqW.neq` in the bank. -/
abbrev deNeq : Fin (7 + rkS C) := s12 C DiagEqW.neq
/-- `MinOrbitW.pD` in the bank. -/
abbrev moD : Fin (7 + rkS C) := s82 C MinOrbitW.pD
/-- `MinOrbitW.pA` in the bank. -/
abbrev moA : Fin (7 + rkS C) := s82 C MinOrbitW.pA
/-- `MinOrbitW.frontier` in the bank. -/
abbrev moFr : Fin (7 + rkS C) := s82 C MinOrbitW.frontier
/-- `MinOrbitW.res` in the bank. -/
abbrev moRes : Fin (7 + rkS C) := s82 C MinOrbitW.res

end Roles

section Codes

variable (C : MembershipCode O)

/-- A phase in the bank. -/
def phCode (c : Code .standard (64 + bkP C)) : Code .standard (7 + rkS C) := c.rename (sph C)
/-- `DiagScanW` in the bank. -/
def scanCode : Code .standard (7 + rkS C) := DiagScanW.program.rename (s12 C)
/-- `MinOrbitW` in the bank. -/
def orbCode : Code .standard (7 + rkS C) := MinOrbitW.program.rename (s82 C)
/-- `DiagEqW` in the bank. -/
def eqCode : Code .standard (7 + rkS C) := DiagEqW.program.rename (s12 C)

/-- **The phase interface**: the request, `N`, `L`, `A`, `C`, `Δρ`, `radix w`, `w / 2`, the
frontier. -/
def setupCode : Code .standard (7 + rkS C) := ram[
  φR ← coPa; φN ← sN; φL ← sL; φA ← sA; φC ← sC; φD ← sD; φBeta ← coBeta; φHalf ← coHalf;
  φFr ← coFr ]

/-- A phase and the copy of its outcome record and frontier into the roles. -/
def leafCode (c : Code .standard (64 + bkP C)) : Code .standard (7 + rkS C) := ram[
  ⟪phCode C c⟫; coRes ← φRes; coFr ← φFr ]

end Codes

/-- The phase interface registers in the bank are distinct. -/
theorem sroles (C : MembershipCode O) :
    (φR (C := C)) ≠ φN ∧
    (φR (C := C)) ≠ φL ∧
    (φR (C := C)) ≠ φA ∧
    (φR (C := C)) ≠ φC ∧
    (φR (C := C)) ≠ φD ∧
    (φR (C := C)) ≠ φBeta ∧
    (φR (C := C)) ≠ φHalf ∧
    (φR (C := C)) ≠ φFr ∧
    (φR (C := C)) ≠ φX ∧
    (φR (C := C)) ≠ φY ∧
    (φN (C := C)) ≠ φL ∧
    (φN (C := C)) ≠ φA ∧
    (φN (C := C)) ≠ φC ∧
    (φN (C := C)) ≠ φD ∧
    (φN (C := C)) ≠ φBeta ∧
    (φN (C := C)) ≠ φHalf ∧
    (φN (C := C)) ≠ φFr ∧
    (φN (C := C)) ≠ φX ∧
    (φN (C := C)) ≠ φY ∧
    (φL (C := C)) ≠ φA ∧
    (φL (C := C)) ≠ φC ∧
    (φL (C := C)) ≠ φD ∧
    (φL (C := C)) ≠ φBeta ∧
    (φL (C := C)) ≠ φHalf ∧
    (φL (C := C)) ≠ φFr ∧
    (φL (C := C)) ≠ φX ∧
    (φL (C := C)) ≠ φY ∧
    (φA (C := C)) ≠ φC ∧
    (φA (C := C)) ≠ φD ∧
    (φA (C := C)) ≠ φBeta ∧
    (φA (C := C)) ≠ φHalf ∧
    (φA (C := C)) ≠ φFr ∧
    (φA (C := C)) ≠ φX ∧
    (φA (C := C)) ≠ φY ∧
    (φC (C := C)) ≠ φD ∧
    (φC (C := C)) ≠ φBeta ∧
    (φC (C := C)) ≠ φHalf ∧
    (φC (C := C)) ≠ φFr ∧
    (φC (C := C)) ≠ φX ∧
    (φC (C := C)) ≠ φY ∧
    (φD (C := C)) ≠ φBeta ∧
    (φD (C := C)) ≠ φHalf ∧
    (φD (C := C)) ≠ φFr ∧
    (φD (C := C)) ≠ φX ∧
    (φD (C := C)) ≠ φY ∧
    (φBeta (C := C)) ≠ φHalf ∧
    (φBeta (C := C)) ≠ φFr ∧
    (φBeta (C := C)) ≠ φX ∧
    (φBeta (C := C)) ≠ φY ∧
    (φHalf (C := C)) ≠ φFr ∧
    (φHalf (C := C)) ≠ φX ∧
    (φHalf (C := C)) ≠ φY ∧
    (φFr (C := C)) ≠ φX ∧
    (φFr (C := C)) ≠ φY ∧
    (φX (C := C)) ≠ φY := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have := congrArg Fin.val e
    simp [sb] at this

/-! ### A phase writing the outcome -/

set_option maxHeartbeats 4000000 in
/-- **A phase writing the outcome record**, followed by the copy of the outcome and the frontier
into the roles. -/
theorem leaf_exec (C : MembershipCode O) {w : ℕ} (c : Code .standard (64 + bkP C))
    (z : Data (7 + rkS C)) {f T A : ℕ} {Y : GYield SetCoSt Req Ans}
    (hc : ∃ y, ExecWithin w c (z.comap (sph C)) y T ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs qRes) Y (y.regs qFr) ∧ f ≤ y.regs qFr ∧
      y.regs qFr ≤ f + A ∧ (∀ a < f, y.mem a = z.mem a)) :
    ∃ y, ExecWithin w (leafCode C c) z y (T + 2) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes) Y (y.regs coFr) ∧ f ≤ y.regs coFr ∧
      y.regs coFr ≤ f + A ∧ (∀ a < f, y.mem a = z.mem a) ∧
      ∀ j : Fin (7 + rkS C), j.val < 64 → j ≠ coRes → j ≠ coFr → y.regs j = z.regs j := by
  unfold leafCode phCode
  wram_exec
  wram_call hc renamed (sb_injective C _) with u ⟨⟨hY, hlo, hhi, hmem⟩, hframe⟩
  have k : ∀ j : Fin (7 + rkS C), j.val < 64 → u.regs j = z.regs j :=
    fun j hj => hframe j fun l => sb_ne C _ l j hj
  have hY' : GYieldAt coRep (setStateRep O) w u.mem (u.regs φRes) Y (u.regs φFr) := hY
  have hlo' : f ≤ u.regs φFr := hlo
  have hhi' : u.regs φFr ≤ f + A := hhi
  wram_exec
  refine ⟨by wram_simp; exact hY', by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmem a ha, fun j hj h₁ h₂ => ?_⟩
  wram_simp [h₁, h₂]
  exact k j hj

/-! ### The context of the case distinction -/

/-- **The facts held during the case distinction**: the request `.set N x D` at `coPa`, its
fields in the own registers, the constants, the frontier `f`. -/
structure Ctx (C : MembershipCode O) (w : ℕ) (z : Data (7 + rkS C)) {N : ℕ} (xs : SetInst N)
    (D : LCoset N) (f : ℕ) : Prop where
  req : CoReqAt w z.mem (z.regs coPa) (.set N xs D) f
  n : z.regs sN = N
  l : SetListAt w z.mem (z.regs sL) xs.L f
  a : VSetAt w z.mem (z.regs sA) xs.A f
  c : VSetAt w z.mem (z.regs sC) xs.C f
  d : LCosetAt w z.mem (z.regs sD) D f
  beta : z.regs coBeta = radix w
  half : z.regs coHalf = w / 2
  fr : z.regs coFr = f
  one : z.regs sone = 1
  two : z.regs stwo = 2
  zero : z.regs szero = 0
  len : z.regs sLen = xs.L.length

/-- The context survives a step that keeps memory below `f` and the registers of the context. -/
theorem Ctx.of_regs {C : MembershipCode O} {w : ℕ} {z z' : Data (7 + rkS C)} {N : ℕ}
    {xs : SetInst N} {D : LCoset N} {f f' : ℕ} (h : Ctx C w z xs D f) (hf : f ≤ f')
    (hm : ∀ a < f, z'.mem a = z.mem a) (hr : ∀ j : Fin (7 + rkS C), (j.val < 17 ∨ j.val = 28) →
      j ≠ coFr → z'.regs j = z.regs j) (hfr : z'.regs coFr = f') : Ctx C w z' xs D f' := by
  have e : ∀ j : Fin (7 + rkS C), (j.val < 17 ∨ j.val = 28) → j ≠ coFr → z'.regs j = z.regs j := hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfr, ?_, ?_, ?_, ?_⟩
  · rw [e coPa (by simp) (by simp)]; exact (h.req.mono_mem hm).mono hf
  · rw [e sN (by simp) (by simp)]; exact h.n
  · rw [e sL (by simp) (by simp)]; exact (h.l.mono_mem hm).mono hf
  · rw [e sA (by simp) (by simp)]; exact (h.a.mono_mem hm).mono hf
  · rw [e sC (by simp) (by simp)]; exact (h.c.mono_mem hm).mono hf
  · rw [e sD (by simp) (by simp)]; exact (h.d.mono_mem hm).mono hf
  · rw [e coBeta (by simp) (by simp)]; exact h.beta
  · rw [e coHalf (by simp) (by simp)]; exact h.half
  · rw [e sone (by simp) (by simp)]; exact h.one
  · rw [e stwo (by simp) (by simp)]; exact h.two
  · rw [e szero (by simp) (by simp)]; exact h.zero
  · rw [e sLen (by simp) (by simp)]; exact h.len

/-! ### The subcases of "all `A_{i,1}` equal" -/

section Sub

variable (C : MembershipCode O)

/-- One instance `⟨L, A', C'⟩` (`A'`, `C'` in the registers `a`, `b`). -/
def singleCode (a b : Fin (7 + rkS C)) : Code .standard (7 + rkS C) := ram[
  ⟪setupCode C⟫; φX ← a; φY ← b; ⟪leafCode C (SingleP.program C)⟫ ]

/-- The subcase `1 < s < t`. -/
def mixCode : Code .standard (7 + rkS C) := ram[
  ⟪setupCode C⟫; φL ← sQ; φA ← sA2; φC ← sB; φX ← sA1; ⟪leafCode C (EqMixP.program C)⟫ ]

set_option maxHeartbeats 16000000 in
/-- **One instance on the word RAM**, from the context. -/
theorem single_exec {w : ℕ} (z : Data (7 + rkS C)) {N f : ℕ} {xs : SetInst N} {D : LCoset N}
    {A' C' : Finset (Fin N)} (a b : Fin (7 + rkS C)) (ha : a.val < 64) (hb : b.val < 64)
    (hz : Ctx C w z xs D f) (hA : VSetAt w z.mem (z.regs a) A' f)
    (hC : VSetAt w z.mem (z.regs b) C' f) (hfit : Fits w (f + SingleP.alloc)) :
    ∃ y, ExecWithin w (singleCode C a b) z y (SingleP.time + 20) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes)
        (iterStep (setMk N) [⟨xs.L, A', C'⟩] (.iterSet N [⟨xs.L, A', C'⟩]) 0 D) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + SingleP.alloc ∧ (∀ c < f, y.mem c = z.mem c) ∧
      ∀ j : Fin (7 + rkS C), j.val < 5 → y.regs j = z.regs j := by
  have na : ∀ j : Fin (64 + bkP C), sph C j ≠ a := fun j => sb_ne C _ j a ha
  have nb : ∀ j : Fin (64 + bkP C), sph C j ≠ b := fun j => sb_ne C _ j b hb
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54⟩ := sroles C
  unfold singleCode setupCode
  wram_exec
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := leaf_exec C (SingleP.program C) z₁ (f := f)
    (SingleP.exec C (z₁.comap (sph C)) (N := N) (f := f) (L := xs.L) (A' := A') (C' := C') (D := D)
      (by show z₁.regs φFr = f; subst hz₁; wram_simp [hz.fr])
      (by show z₁.regs φN = N; subst hz₁; wram_simp [hz.n])
      (by show SetListAt w z₁.mem (z₁.regs φL) xs.L f
          rw [em₁]; subst hz₁; wram_simp; exact hz.l)
      (by show VSetAt w z₁.mem (z₁.regs φX) A' f
          rw [em₁]; subst hz₁; wram_simp [na]; exact hA)
      (by show VSetAt w z₁.mem (z₁.regs φY) C' f
          rw [em₁]; subst hz₁; wram_simp [nb]; exact hC)
      (by show LCosetAt w z₁.mem (z₁.regs φD) D f
          rw [em₁]; subst hz₁; wram_simp; exact hz.d)
      hfit)
  refine WP.of_execWithin hy ⟨by omega, hY, hlo, hhi, fun c hc => by rw [hmem c hc, em₁],
    fun j hj => ?_⟩
  rw [hk j (by omega) (fun e => by subst e; simp at hj) (fun e => by subst e; simp at hj)]
  subst hz₁
  have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
  wram_simp [e1]

set_option maxHeartbeats 16000000 in
/-- **The subcase `1 < s < t` on the word RAM**, from the context, the bundles at `sQ`,
`A ∖ A₁` at `sA2`, `A₁ ∪ C` at `sB`, `A₁` at `sA1`. -/
theorem mix_exec {w : ℕ} (hw : 2 ≤ w) (z : Data (7 + rkS C)) {N f : ℕ} {xs : SetInst N}
    {D : LCoset N} {bs : List (List (LCoset N × LCoset N))} (hz : Ctx C w z xs D f)
    (hbs : SetListListAt w z.mem (z.regs sQ) bs f)
    (hA2 : VSetAt w z.mem (z.regs sA2) (xs.A \ eqA1 minOrbit xs) f)
    (hB : VSetAt w z.mem (z.regs sB) (eqA1 minOrbit xs ∪ xs.C) f)
    (hA1 : VSetAt w z.mem (z.regs sA1) (eqA1 minOrbit xs) f)
    (hbs0 : 0 < bs.length) (hbne : ∀ k (hk : k < bs.length), bs[k] ≠ [])
    (hfit : Fits w (f + EqMixP.alloc C bs)) :
    ∃ y, ExecWithin w (mixCode C) z y (EqMixP.time C bs + 20) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes)
        (collectStep (bs.map fun b => setMk N (eqBundleInst minOrbit xs b) D)
          (.eqMix N xs D bs) (setEqFin O xs D bs) 0 []) (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + EqMixP.alloc C bs ∧ (∀ c < f, y.mem c = z.mem c) ∧
      ∀ j : Fin (7 + rkS C), j.val < 5 → y.regs j = z.regs j := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54⟩ := sroles C
  unfold mixCode setupCode
  wram_exec
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := leaf_exec C (EqMixP.program C) z₁ (f := f)
    (EqMixP.exec C hw (z₁.comap (sph C)) (N := N) (f := f) (xs := xs) (D := D) (bs := bs)
      (by show z₁.regs φFr = f; subst hz₁; wram_simp [hz.fr])
      (by show z₁.regs φN = N; subst hz₁; wram_simp [hz.n])
      (by show CoReqAt w z₁.mem (z₁.regs φR) _ f
          rw [em₁]; subst hz₁; wram_simp; exact hz.req)
      (by show SetListListAt w z₁.mem (z₁.regs φL) bs f
          rw [em₁]; subst hz₁; wram_simp; exact hbs)
      (by show VSetAt w z₁.mem (z₁.regs φA) _ f
          rw [em₁]; subst hz₁; wram_simp; exact hA2)
      (by show VSetAt w z₁.mem (z₁.regs φC) _ f
          rw [em₁]; subst hz₁; wram_simp; exact hB)
      (by show VSetAt w z₁.mem (z₁.regs φX) _ f
          rw [em₁]; subst hz₁; wram_simp; exact hA1)
      (by show LCosetAt w z₁.mem (z₁.regs φD) D f
          rw [em₁]; subst hz₁; wram_simp; exact hz.d)
      (by show z₁.regs φBeta = radix w; subst hz₁; wram_simp [hz.beta])
      (by show z₁.regs φHalf = w / 2; subst hz₁; wram_simp [hz.half])
      hbs0 hbne hfit)
  refine WP.of_execWithin hy ⟨by omega, hY, hlo, hhi, fun c hc => by rw [hmem c hc, em₁],
    fun j hj => ?_⟩
  rw [hk j (by omega) (fun e => by subst e; simp at hj) (fun e => by subst e; simp at hj)]
  subst hz₁
  have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
  wram_simp [e1]

end Sub

/-! ### The case "all `A_{i,1}` equal" -/

section EqAll

variable (C : MembershipCode O)

/-- **The case "all `A_{i,1}` equal"**: the common part, then one of the three subcases. -/
def eqAllCode : Code .standard (7 + rkS C) := ram[
  ⟪setupCode C⟫; φX ← sA1; ⟪phCode C (EqCommonP.program C)⟫; sQ ← φRes; sB ← φp1; sA2 ← φp2;
  coFr ← φFr; sNb ← *sQ;
  if sNb = sLen then [ ⟪singleCode C sA1 sC⟫ ]
  else [ if sNb = sone then [ ⟪singleCode C sA2 sB⟫ ] else [ ⟪mixCode C⟫ ] ] ]

/-- The bound of `eqAllCode` (instructions and cells). -/
def eqAllCost {N : ℕ} (xs : SetInst N) : ℕ :=
  EqCommonP.time C xs.L (eqA1 minOrbit xs ∪ xs.C)
      (keyMax (xs.L.map (eqKey minOrbit (liftRestr O) (ser O) xs))) +
    EqCommonP.alloc C xs.L (eqA1 minOrbit xs ∪ xs.C) +
    (SingleP.time + SingleP.alloc) +
    EqMixP.time C (eqBundles minOrbit (liftRestr O) (ser O) xs) +
    EqMixP.alloc C (eqBundles minOrbit (liftRestr O) (ser O) xs) + 100

set_option maxHeartbeats 32000000 in
/-- **The case "all `A_{i,1}` equal" on the word RAM**, from the context and `A₁` at `sA1`: the
outcome record of the corresponding branch of `setCoStart`. -/
theorem eqAll_exec {w : ℕ} (hw : 2 ≤ w) (z : Data (7 + rkS C)) {N f : ℕ} {xs : SetInst N}
    {D : LCoset N} (hz : Ctx C w z xs D f)
    (hA1 : VSetAt w z.mem (z.regs sA1) (eqA1 minOrbit xs) f) (hne : xs.L ≠ [])
    (hfit : Fits w (f + eqAllCost C xs)) :
    ∃ y, ExecWithin w (eqAllCode C) z y (eqAllCost C xs) ∧
      GYieldAt coRep (setStateRep O) w y.mem (y.regs coRes)
        (if (eqBundles minOrbit (liftRestr O) (ser O) xs).length = xs.L.length then
          iterStep (setMk N) [eqInstT minOrbit xs] (.iterSet N [eqInstT minOrbit xs]) 0 D
        else if (eqBundles minOrbit (liftRestr O) (ser O) xs).length = 1 then
          iterStep (setMk N) [eqInstOne minOrbit xs] (.iterSet N [eqInstOne minOrbit xs]) 0 D
        else
          collectStep ((eqBundles minOrbit (liftRestr O) (ser O) xs).map
              fun b => setMk N (eqBundleInst minOrbit xs b) D)
            (.eqMix N xs D (eqBundles minOrbit (liftRestr O) (ser O) xs))
            (setEqFin O xs D (eqBundles minOrbit (liftRestr O) (ser O) xs)) 0 [])
        (y.regs coFr) ∧
      f ≤ y.regs coFr ∧ y.regs coFr ≤ f + eqAllCost C xs ∧ (∀ c < f, y.mem c = z.mem c) ∧
      ∀ j : Fin (7 + rkS C), j.val < 5 → y.regs j = z.regs j := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54⟩ := sroles C
  set bs := eqBundles minOrbit (liftRestr O) (ser O) xs with hbsdef
  have hbs0 : 0 < bs.length := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil xs.L hne
    obtain ⟨c, hc, -⟩ := exists_mem_bundles
      (key := eqKey minOrbit (liftRestr O) (ser O) xs) hp
    exact List.length_pos_of_mem hc
  have hbne : ∀ k (hk : k < bs.length), bs[k] ≠ [] := fun k hk =>
    ne_nil_of_mem_bundles (List.getElem_mem hk)
  have hc : eqAllCost C xs = EqCommonP.time C xs.L (eqA1 minOrbit xs ∪ xs.C)
      (keyMax (xs.L.map (eqKey minOrbit (liftRestr O) (ser O) xs))) +
    EqCommonP.alloc C xs.L (eqA1 minOrbit xs ∪ xs.C) + (SingleP.time + SingleP.alloc) +
    EqMixP.time C bs + EqMixP.alloc C bs + 100 := rfl
  unfold eqAllCode setupCode
  wram_exec
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  wram_call (EqCommonP.exec C hw (z₁.comap (sph C)) (N := N) (f := f) (xs := xs)
      (by show z₁.regs φFr = f; subst hz₁; wram_simp [hz.fr])
      (by show SetListAt w z₁.mem (z₁.regs φL) xs.L f
          rw [em₁]; subst hz₁; wram_simp; exact hz.l)
      (by show VSetAt w z₁.mem (z₁.regs φA) xs.A f
          rw [em₁]; subst hz₁; wram_simp; exact hz.a)
      (by show VSetAt w z₁.mem (z₁.regs φC) xs.C f
          rw [em₁]; subst hz₁; wram_simp; exact hz.c)
      (by show VSetAt w z₁.mem (z₁.regs φX) _ f
          rw [em₁]; subst hz₁; wram_simp; exact hA1)
      (by show z₁.regs φBeta = radix w; subst hz₁; wram_simp [hz.beta])
      (by show z₁.regs φHalf = w / 2; subst hz₁; wram_simp [hz.half])
      (hfit.of_le (by omega)))
    renamed (sb_injective C _) with u₁ ⟨⟨hbs₁, hB₁, hA2₁, hlo₁, hhi₁, hmem₁⟩, hframe₁⟩
  have k₁ : ∀ j : Fin (7 + rkS C), j.val < 64 → u₁.regs j = z₁.regs j :=
    fun j hj => hframe₁ j fun l => sb_ne C _ l j hj
  obtain ⟨Q, hQ⟩ : ∃ v, u₁.regs φRes = v := ⟨_, rfl⟩
  obtain ⟨Bv, hBv⟩ : ∃ v, u₁.regs φp1 = v := ⟨_, rfl⟩
  obtain ⟨A2v, hA2v⟩ : ∃ v, u₁.regs φp2 = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, u₁.regs φFr = v := ⟨_, rfl⟩
  have hbs₁' : SetListListAt w u₁.mem Q bs F₁ := by rw [← hQ, ← hF₁]; exact hbs₁
  have hB₁' : VSetAt w u₁.mem Bv (eqA1 minOrbit xs ∪ xs.C) F₁ := by rw [← hBv, ← hF₁]; exact hB₁
  have hA2₁' : VSetAt w u₁.mem A2v (xs.A \ eqA1 minOrbit xs) F₁ := by
    rw [← hA2v, ← hF₁]; exact hA2₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + EqCommonP.alloc C xs.L (eqA1 minOrbit xs ∪ xs.C) := by
    rw [← hF₁]; exact hhi₁
  have hQc : u₁.mem Q = bs.length := hbs₁'.2.1
  have u₁low : ∀ c < f, u₁.mem c = z.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  have hCtx₁ : Ctx C w u₁ xs D f := hz.of_regs le_rfl u₁low (fun j hj h => by
    rw [k₁ j (by omega)]; subst hz₁
    have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
    wram_simp [e1]) (by rw [k₁ coFr (by simp)]; subst hz₁; wram_simp [hz.fr])
  have u₁A1 : u₁.regs sA1 = z.regs sA1 := by
    rw [k₁ sA1 (by simp)]; subst hz₁
    have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ sA1 := fun k => sb_ne C _ k sA1 (by simp)
    wram_simp [e1]
  have hfin : ∀ (z₂ : Data (7 + rkS C)), z₂ = (((((u₁.set sQ Q).set sB Bv).set sA2 A2v).set coFr
      F₁).set sNb bs.length) → Ctx C w z₂ xs D F₁ ∧
      SetListListAt w z₂.mem (z₂.regs sQ) bs F₁ ∧
      VSetAt w z₂.mem (z₂.regs sB) (eqA1 minOrbit xs ∪ xs.C) F₁ ∧
      VSetAt w z₂.mem (z₂.regs sA2) (xs.A \ eqA1 minOrbit xs) F₁ ∧
      VSetAt w z₂.mem (z₂.regs sA1) (eqA1 minOrbit xs) F₁ ∧
      VSetAt w z₂.mem (z₂.regs sC) xs.C F₁ ∧ (∀ c < f, z₂.mem c = z.mem c) := by
    intro z₂ hz₂
    have em : z₂.mem = u₁.mem := by subst hz₂; rfl
    refine ⟨hCtx₁.of_regs hlo₁' (fun c hc => by rw [em]) (fun j hj h => ?_)
      (by subst hz₂; wram_simp), ?_, ?_, ?_, ?_, ?_, fun c hc => by rw [em, u₁low c hc]⟩
    · subst hz₂
      have j1 : j ≠ sQ := fun e => by subst e; simp at hj
      have j2 : j ≠ sB := fun e => by subst e; simp at hj
      have j3 : j ≠ sA2 := fun e => by subst e; simp at hj
      have j4 : j ≠ sNb := fun e => by subst e; simp at hj
      wram_simp [j1, j2, j3, j4, h]
    · rw [em]; subst hz₂; wram_simp; exact hbs₁'
    · rw [em]; subst hz₂; wram_simp; exact hB₁'
    · rw [em]; subst hz₂; wram_simp; exact hA2₁'
    · rw [em]; subst hz₂; wram_simp [u₁A1]
      exact (hA1.mono_mem u₁low).mono hlo₁'
    · rw [em]; subst hz₂; wram_simp
      exact hCtx₁.c.mono hlo₁'
  have hLen₁ : u₁.regs sLen = xs.L.length := hCtx₁.len
  have hone₁ : u₁.regs sone = 1 := hCtx₁.one
  by_cases h1 : bs.length = xs.L.length
  · rw [ite_eq_left h1]
    wram_exec [hQ, hBv, hA2v, hF₁, hQc, hLen₁, h1]
    refine WP.name fun z₂ hz₂ => ?_
    obtain ⟨c₂, -, -, -, a1₂, cc₂, low₂⟩ := hfin z₂ (by rw [hz₂, h1])
    obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := single_exec C z₂ sA1 sC (by simp) (by simp) c₂ a1₂
      cc₂ (hfit.of_le (by omega))
    refine WP.of_execWithin hy ⟨by omega, hY, by omega, by omega,
      fun c hc => by rw [hmem c (by omega), low₂ c hc], fun j hj => ?_⟩
    rw [hk j hj]; subst hz₂; wram_simp
    rw [k₁ j (by omega)]; subst hz₁
    have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
    wram_simp [e1]
  · rw [ite_eq_right h1]
    by_cases h2 : bs.length = 1
    · rw [ite_eq_left h2]
      wram_exec [hQ, hBv, hA2v, hF₁, hQc, hLen₁, h1, h2, hone₁]
      refine WP.name fun z₂ hz₂ => ?_
      obtain ⟨c₂, -, b₂, a2₂, -, -, low₂⟩ := hfin z₂ (by rw [hz₂, h2])
      obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := single_exec C z₂ sA2 sB (by simp) (by simp) c₂
        a2₂ b₂ (hfit.of_le (by omega))
      refine WP.of_execWithin hy ⟨by omega, hY, by omega, by omega,
        fun c hc => by rw [hmem c (by omega), low₂ c hc], fun j hj => ?_⟩
      rw [hk j hj]; subst hz₂; wram_simp
      rw [k₁ j (by omega)]; subst hz₁
      have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
      wram_simp [e1]
    · rw [ite_eq_right h2]
      wram_exec [hQ, hBv, hA2v, hF₁, hQc, hLen₁, h1, h2, hone₁]
      refine WP.name fun z₂ hz₂ => ?_
      obtain ⟨c₂, q₂, b₂, a2₂, a1₂, -, low₂⟩ := hfin z₂ (by rw [hz₂])
      obtain ⟨y, hy, hY, hlo, hhi, hmem, hk⟩ := mix_exec C hw z₂ c₂ q₂ a2₂ b₂ a1₂ hbs0 hbne
        (hfit.of_le (by omega))
      refine WP.of_execWithin hy ⟨by omega, hY, by omega, by omega,
        fun c hc => by rw [hmem c (by omega), low₂ c hc], fun j hj => ?_⟩
      rw [hk j hj]; subst hz₂; wram_simp
      rw [k₁ j (by omega)]; subst hz₁
      have e1 : ∀ k : Fin (64 + bkP C), sph C k ≠ j := fun k => sb_ne C _ k j (by omega)
      wram_simp [e1]

end EqAll

end SetStartW

end CoSet

end ShortestVectorLIP.WordRAM.SW19W
