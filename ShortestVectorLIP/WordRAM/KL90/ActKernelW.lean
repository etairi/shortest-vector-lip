import ShortestVectorLIP.WordRAM.KL90.ActImagesW
import ShortestVectorLIP.WordRAM.KL90.KernelsW

/-!
# [KL90] toolkit on the word RAM (stage W1): kernels of induced actions

Word-RAM (Level W) refinement of `actKernel O S r pts = kernelGens O S (actImages r pts S)` of
`Algorithm/KL90/Action.lean`: the images of the generators under the induced action
(`ActImagesW`), then the kernel of the action given on generators (`KernelGensW`). No result of
the paper is proved here.

## Programs

* `ActKernelW` (`16 + (48 + bk Ca Ce) + (16 + KernelGensW.bk C)` registers: own registers below
  `16`, `ActImagesW` in a bank at `16`, `KernelGensW` in a bank after it; inputs `pS 0`, `pP 1`,
  `pc 2`, `nn 3`, `beta 4`, `half 5`, `frontier 6`, output `res 7`): the generators of
  `kernelGens O S (S.map (permOfFn ∘ inducedFunA act (rel c) pts))`, which is
  `KL90.actKernel O S (rel c) pts` for `act g x = g • x` (`actKernel_eq`);
  `time = ActImagesW.time … + KernelGensW.time C N |pts| |S| + 30`,
  `alloc = ActImagesW.alloc … + KernelGensW.alloc C N |pts| |S|`.
* `ActStabW` (`16 + (48 + bk Ca Ce) + (32 + HomStabW.bk C)` registers, the same inputs and the index
  `i` of a representative in `ix 10`): the generators of
  `homStab O S (S.map (permOfFn ∘ inducedFunA act (rel c) pts)) [i]`, which is
  `KL90.actStab O S (rel c) pts i` for `act g x = g • x` (`actStab_eq`);
  `time = ActImagesW.time … + HomStabW.time C N |pts| |S| 1 + 40`,
  `alloc = ActImagesW.alloc … + 1 + HomStabW.alloc C N |pts| |S| 1`.

Both have `exec` and `exec_rename`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm PairStabW

/-- **The kernel of an induced action** in the form computed by `ActKernelW`. -/
theorem actKernel_eq {N : ℕ} {X : Type*} [MulAction (Equiv.Perm (Fin N)) X]
    (O : MembershipOracle) (act : Equiv.Perm (Fin N) → X → X) (hact : ∀ g x, act g x = g • x)
    (r : X → X → Bool) (pts : List X) (S : List (Equiv.Perm (Fin N))) :
    KL90.kernelGens O S (S.map fun g => KL90.permOfFn (inducedFunA act r pts g)) =
      KL90.actKernel O S r pts := by
  rw [map_inducedFunA_eq act hact]
  rfl

namespace ActKernelW

variable {X : ℕ → Type} {R : PtRep X} {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N}
  {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}
  {O : MembershipOracle}

section Regs

variable {B KK : ℕ}

/-- Input: the generators (preserved). -/
abbrev pS : Fin (16 + (48 + B) + (16 + KK)) := ⟨0, by omega⟩
/-- Input: the points (`PtsAt`; preserved). -/
abbrev pP : Fin (16 + (48 + B) + (16 + KK)) := ⟨1, by omega⟩
/-- Input: the context of the test (preserved). -/
abbrev pc : Fin (16 + (48 + B) + (16 + KK)) := ⟨2, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin (16 + (48 + B) + (16 + KK)) := ⟨3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + (48 + B) + (16 + KK)) := ⟨4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + (48 + B) + (16 + KK)) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + (48 + B) + (16 + KK)) := ⟨6, by omega⟩
/-- Output: the kernel generators (`PermListAt`). -/
abbrev res : Fin (16 + (48 + B) + (16 + KK)) := ⟨7, by omega⟩
/-- The number of points. -/
abbrev mm : Fin (16 + (48 + B) + (16 + KK)) := ⟨8, by omega⟩
/-- The images of the generators. -/
abbrev img : Fin (16 + (48 + B) + (16 + KK)) := ⟨9, by omega⟩
/-- `ActImagesW.pS` in the bank. -/
abbrev aS : Fin (16 + (48 + B) + (16 + KK)) := ⟨16, by omega⟩
/-- `ActImagesW.pP` in the bank. -/
abbrev aP : Fin (16 + (48 + B) + (16 + KK)) := ⟨17, by omega⟩
/-- `ActImagesW.pc` in the bank. -/
abbrev aC : Fin (16 + (48 + B) + (16 + KK)) := ⟨18, by omega⟩
/-- `ActImagesW.nn` in the bank. -/
abbrev aN : Fin (16 + (48 + B) + (16 + KK)) := ⟨19, by omega⟩
/-- `ActImagesW.beta` in the bank. -/
abbrev aB : Fin (16 + (48 + B) + (16 + KK)) := ⟨20, by omega⟩
/-- `ActImagesW.half` in the bank. -/
abbrev aH : Fin (16 + (48 + B) + (16 + KK)) := ⟨21, by omega⟩
/-- `ActImagesW.frontier` in the bank. -/
abbrev aF : Fin (16 + (48 + B) + (16 + KK)) := ⟨22, by omega⟩
/-- `ActImagesW.res` in the bank. -/
abbrev aR : Fin (16 + (48 + B) + (16 + KK)) := ⟨23, by omega⟩
/-- `KernelGensW.pS` in the bank. -/
abbrev kS : Fin (16 + (48 + B) + (16 + KK)) := ⟨16 + (48 + B), by omega⟩
/-- `KernelGensW.pT` in the bank. -/
abbrev kT : Fin (16 + (48 + B) + (16 + KK)) := ⟨16 + (48 + B) + 1, by omega⟩
/-- `KernelGensW.nn` in the bank. -/
abbrev kN : Fin (16 + (48 + B) + (16 + KK)) := ⟨16 + (48 + B) + 2, by omega⟩
/-- `KernelGensW.mm` in the bank. -/
abbrev kM : Fin (16 + (48 + B) + (16 + KK)) := ⟨16 + (48 + B) + 3, by omega⟩
/-- `KernelGensW.beta` in the bank. -/
abbrev kB : Fin (16 + (48 + B) + (16 + KK)) := ⟨16 + (48 + B) + 4, by omega⟩
/-- `KernelGensW.half` in the bank. -/
abbrev kH : Fin (16 + (48 + B) + (16 + KK)) := ⟨16 + (48 + B) + 5, by omega⟩
/-- `KernelGensW.frontier` in the bank. -/
abbrev kF : Fin (16 + (48 + B) + (16 + KK)) := ⟨16 + (48 + B) + 6, by omega⟩
/-- `KernelGensW.res` in the bank. -/
abbrev kR : Fin (16 + (48 + B) + (16 + KK)) := ⟨16 + (48 + B) + 7, by omega⟩

end Regs

/-- The bank of `ActImagesW`: register `j` is register `16 + j`. -/
def ab {B KK : ℕ} (j : Fin (48 + B)) : Fin (16 + (48 + B) + (16 + KK)) :=
  ⟨16 + j.val, by have := j.2; omega⟩

/-- The bank of `KernelGensW`: register `j` is register `16 + (48 + B) + j`. -/
def kb {B KK : ℕ} (j : Fin (16 + KK)) : Fin (16 + (48 + B) + (16 + KK)) :=
  ⟨16 + (48 + B) + j.val, by have := j.2; omega⟩

theorem ab_injective {B KK : ℕ} : (ab (B := B) (KK := KK)).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ab] at this; exact Fin.ext (by omega)

theorem kb_injective {B KK : ℕ} : (kb (B := B) (KK := KK)).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [kb] at this; exact Fin.ext (by omega)

theorem ab_ne {B KK : ℕ} (j : Fin (48 + B)) (i : Fin (16 + (48 + B) + (16 + KK)))
    (hi : i.val < 16 ∨ 16 + (48 + B) ≤ i.val) : ab j ≠ i := by
  intro e; have h₁ := congrArg Fin.val e; have h₂ := j.2; simp only [ab] at h₁; omega

theorem kb_ne {B KK : ℕ} (j : Fin (16 + KK)) (i : Fin (16 + (48 + B) + (16 + KK)))
    (hi : i.val < 16 + (48 + B)) : kb j ≠ i := by
  intro e; have h₁ := congrArg Fin.val e; simp only [kb] at h₁; omega

/-- **The kernel of the induced action**: the images (`ActImagesW`), then `KernelGensW`. -/
def program (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O) :
    Code .standard (16 + (48 + ActOrbitW.bk Ca Ce) + (16 + KernelGensW.bk C)) := ram[
  aS ← pS; aP ← pP; aC ← pc; aN ← nn; aB ← beta; aH ← half; aF ← frontier;
  ⟪(ActImagesW.program Ca Ce).rename ab⟫; img ← aR; frontier ← aF; mm ← *pP;
  kS ← pS; kT ← img; kN ← nn; kM ← mm; kB ← beta; kH ← half; kF ← frontier;
  ⟪(KernelGensW.program C).rename kb⟫; res ← kR; frontier ← kF ]

/-- The instruction bound. -/
def time (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O)
    (N ns m cs s : ℕ) : ℕ :=
  ActImagesW.time Ca Ce N ns m cs s + KernelGensW.time C N m ns + 30

/-- The cells used. -/
def alloc (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O)
    (N ns m cs s : ℕ) : ℕ :=
  ActImagesW.alloc Ca Ce N ns m cs s + KernelGensW.alloc C N m ns

set_option maxHeartbeats 4000000 in
/-- **The kernel of an induced action on the word RAM.** With the generators `S` at `pS`
(`PermListAt`), the points `pts` at `pP` (`PtsAt`, all of size `s`) and the context `c` at `pc`
below the frontier `f`, `N` in `nn`, `radix w` in `beta`, `w / 2` in `half`, the program writes
`kernelGens O S (S.map (permOfFn ∘ inducedFunA act (rel c) pts))` (`PermListAt`; it is
`KL90.actKernel O S (rel c) pts` by `actKernel_eq`) at the address in `res`, within `time`
instructions and `alloc` cells. Memory below `f` and the inputs are unchanged. -/
theorem exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (16 + (48 + ActOrbitW.bk Ca Ce) + (16 + KernelGensW.bk C))) {N f : ℕ}
    {S : List (Equiv.Perm (Fin N))} {c : Cx N} {pts : List (X N)} {s : ℕ}
    (hf : x.regs frontier = f) (hn : x.regs nn = N) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hP : PtsAt R w x.mem (x.regs pP) pts f) (hc : RC.At w x.mem (x.regs pc) c f)
    (hsz : ∀ q ∈ pts, R.size q = s)
    (hfit : Fits w (f + alloc Ca Ce C N S.length pts.length (RC.size c) s)) :
    ∃ y, ExecWithin w (program Ca Ce C) x y (time Ca Ce C N S.length pts.length (RC.size c) s) ∧
      PermListAt w y.mem (y.regs res)
        (KL90.kernelGens O S (S.map fun g => KL90.permOfFn (inducedFunA act (rel c) pts g)))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc Ca Ce C N S.length pts.length (RC.size c) s ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs pP = x.regs pP ∧
      y.regs pc = x.regs pc ∧ y.regs nn = N ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  set T := S.map fun g => KL90.permOfFn (inducedFunA act (rel c) pts g) with hT
  have hTl : min S.length T.length = S.length := by rw [hT, List.length_map, min_self]
  have hAl : alloc Ca Ce C N S.length pts.length (RC.size c) s =
      ActImagesW.alloc Ca Ce N S.length pts.length (RC.size c) s +
        KernelGensW.alloc C N pts.length S.length := rfl
  have hAA : 1 + S.length + S.length * (3 * pts.length + 2) ≤
      ActImagesW.alloc Ca Ce N S.length pts.length (RC.size c) s := by
    unfold ActImagesW.alloc; omega
  have hPl := hP.2.1
  have hPq := hP.1
  unfold program
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ j : Fin (16 + (48 + ActOrbitW.bk Ca Ce) + (16 + KernelGensW.bk C)), j.val < 16 →
      x₁.regs j = x.regs j := by
    intro j hj
    have n₁ : j ≠ aS := fun e => by subst e; simp at hj
    have n₂ : j ≠ aP := fun e => by subst e; simp at hj
    have n₃ : j ≠ aC := fun e => by subst e; simp at hj
    have n₄ : j ≠ aN := fun e => by subst e; simp at hj
    have n₅ : j ≠ aB := fun e => by subst e; simp at hj
    have n₆ : j ≠ aH := fun e => by subst e; simp at hj
    have n₇ : j ≠ aF := fun e => by subst e; simp at hj
    subst hx₁
    simp only [Data.set, Function.update_of_ne n₁, Function.update_of_ne n₂, Function.update_of_ne n₃,
      Function.update_of_ne n₄, Function.update_of_ne n₅, Function.update_of_ne n₆,
      Function.update_of_ne n₇]
  wram_call (ActImagesW.exec Ca Ce hw (x₁.comap ab) (N := N) (f := f) (S := S) (c := c)
      (pts := pts) (s := s)
      (by show x₁.regs aF = f; subst hx₁; wram_simp [hf])
      (by show x₁.regs aN = N; subst hx₁; wram_simp [hn])
      (by show x₁.regs aB = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs aH = w / 2; subst hx₁; wram_simp [hhalf])
      (by show PermListAt w x₁.mem (x₁.regs aS) S f; rw [em₁]; subst hx₁; wram_simp; exact hS)
      (by show PtsAt R w x₁.mem (x₁.regs aP) pts f; rw [em₁]; subst hx₁; wram_simp; exact hP)
      (by show RC.At w x₁.mem (x₁.regs aC) c f; rw [em₁]; subst hx₁; wram_simp; exact hc)
      hsz (hfit.of_le (by rw [hAl]; omega)))
    renamed ab_injective with y₁ ⟨⟨hres₁, hL₁, hfr₁, hmem₁, -, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs aR = f := hres₁
  have hfr₁' : y₁.regs aF = f + 1 + S.length + S.length * (3 * pts.length + 2) := hfr₁
  set F₁ := f + 1 + S.length + S.length * (3 * pts.length + 2) with hF₁
  have hL₁' : PermListAt w y₁.mem f T F₁ := by rw [← hfr₁']; exact hL₁
  have k₂ : ∀ j : Fin (16 + (48 + ActOrbitW.bk Ca Ce) + (16 + KernelGensW.bk C)), j.val < 16 →
      y₁.regs j = x.regs j := fun j hj =>
    (hout₁ j fun l => ab_ne l j (Or.inl hj)).trans (k₁ j hj)
  have m₂ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁pP : y₁.regs pP = x.regs pP := k₂ pP (by simp)
  have hreadP : y₁.mem (x.regs pP) = pts.length := by rw [m₂ _ (by omega), hPl]
  wram_exec [hres₁', hfr₁', y₁pP, hreadP]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
  wram_call (KernelGensW.exec C hw (y₂.comap kb) (n := N) (m := pts.length) (f := F₁) (S := S)
      (T := T)
      (by show y₂.regs kF = F₁; subst hy₂; wram_simp)
      (by show y₂.regs kN = N; subst hy₂; wram_simp; rw [k₂ nn (by simp), hn])
      (by show y₂.regs kM = pts.length; subst hy₂; wram_simp)
      (by show y₂.regs kB = radix w; subst hy₂; wram_simp; rw [k₂ beta (by simp), hbeta])
      (by show y₂.regs kH = w / 2; subst hy₂; wram_simp; rw [k₂ half (by simp), hhalf])
      (by
        show PermListAt w y₂.mem (y₂.regs kS) S F₁
        rw [em₂]; subst hy₂; wram_simp; rw [k₂ pS (by simp)]
        exact (hS.mono_mem m₂).mono (by omega))
      (by
        show PermListAt w y₂.mem (y₂.regs kT) T F₁
        rw [em₂]; subst hy₂; wram_simp; exact hL₁')
      (by rw [hTl]; exact hfit.of_le (by rw [hAl]; omega)))
    renamed kb_injective with y₃ ⟨⟨hL₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -, -⟩, hout₃⟩
  rw [hTl] at hhi₃
  have k₃ : ∀ j : Fin (16 + (48 + ActOrbitW.bk Ca Ce) + (16 + KernelGensW.bk C)), j.val < 16 →
      y₃.regs j = y₂.regs j := fun j hj => hout₃ j fun l => kb_ne l j (by omega)
  obtain ⟨F₃, hF₃⟩ : ∃ F₃, y₃.regs kF = F₃ := ⟨_, rfl⟩
  have hL₃' : PermListAt w y₃.mem (y₃.regs kR) (KL90.kernelGens O S T) F₃ := by
    rw [← hF₃]; exact hL₃
  have hlo₃' : F₁ ≤ y₃.regs kR := hlo₃
  have hhi₃' : F₃ ≤ F₁ + KernelGensW.alloc C N pts.length S.length := by rw [← hF₃]; exact hhi₃
  have hq₃ := hL₃'.1
  have r₃ : ∀ j : Fin (16 + (48 + ActOrbitW.bk Ca Ce) + (16 + KernelGensW.bk C)), j.val < 16 →
      j ≠ frontier → j ≠ img → j ≠ mm → y₃.regs j = x.regs j := by
    intro j hj h₁ h₂ h₃
    rw [k₃ j hj]
    subst hy₂
    have n₁ : j ≠ kS := fun e => by subst e; simp at hj
    have n₂ : j ≠ kT := fun e => by subst e; simp at hj; omega
    have n₃ : j ≠ kN := fun e => by subst e; simp at hj; omega
    have n₄ : j ≠ kM := fun e => by subst e; simp at hj; omega
    have n₅ : j ≠ kB := fun e => by subst e; simp at hj; omega
    have n₆ : j ≠ kH := fun e => by subst e; simp at hj; omega
    have n₇ : j ≠ kF := fun e => by subst e; simp at hj; omega
    simp only [Data.set, Function.update_of_ne n₁, Function.update_of_ne n₂,
      Function.update_of_ne n₃, Function.update_of_ne n₄, Function.update_of_ne n₅,
      Function.update_of_ne n₆, Function.update_of_ne n₇, Function.update_of_ne h₁,
      Function.update_of_ne h₂, Function.update_of_ne h₃]
    exact k₂ j hj
  wram_exec [hF₃]
  refine ⟨by unfold time; rw [hTl] at *; omega, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; exact hL₃'
  · wram_simp; omega
  · wram_simp; rw [hAl]; omega
  · wram_simp; rw [hmem₃ a (by omega), em₂, m₂ a ha]
  · wram_simp; exact r₃ pS (by simp) (by simp) (by simp) (by simp)
  · wram_simp; exact r₃ pP (by simp) (by simp) (by simp) (by simp)
  · wram_simp; exact r₃ pc (by simp) (by simp) (by simp) (by simp)
  · wram_simp; rw [r₃ nn (by simp) (by simp) (by simp) (by simp), hn]
  · wram_simp; rw [r₃ beta (by simp) (by simp) (by simp) (by simp), hbeta]
  · wram_simp; rw [r₃ half (by simp) (by simp) (by simp) (by simp), hhalf]

/-- `ActKernelW.exec` on injectively renamed registers. -/
theorem exec_rename (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O) {r' w : ℕ}
    (g : Fin (16 + (48 + ActOrbitW.bk Ca Ce) + (16 + KernelGensW.bk C)) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ} {S : List (Equiv.Perm (Fin N))}
    {c : Cx N} {pts : List (X N)} {s : ℕ}
    (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hS : PermListAt w x.mem (x.regs (g pS)) S f)
    (hP : PtsAt R w x.mem (x.regs (g pP)) pts f) (hc : RC.At w x.mem (x.regs (g pc)) c f)
    (hsz : ∀ q ∈ pts, R.size q = s)
    (hfit : Fits w (f + alloc Ca Ce C N S.length pts.length (RC.size c) s)) :
    ∃ y, ExecWithin w ((program Ca Ce C).rename g) x y
        (time Ca Ce C N S.length pts.length (RC.size c) s) ∧
      PermListAt w y.mem (y.regs (g res))
        (KL90.kernelGens O S (S.map fun σ => KL90.permOfFn (inducedFunA act (rel c) pts σ)))
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc Ca Ce C N S.length pts.length (RC.size c) s ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pS) = x.regs (g pS) ∧
      y.regs (g pP) = x.regs (g pP) ∧ y.regs (g pc) = x.regs (g pc) ∧ y.regs (g nn) = N ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec Ca Ce C hw (x.comap g) hf hn hbeta hhalf hS hP hc hsz hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end ActKernelW

/-- **The stabilizer of a representative** in the form computed by `ActStabW`. -/
theorem actStab_eq {N : ℕ} {X : Type*} [MulAction (Equiv.Perm (Fin N)) X]
    (O : MembershipOracle) (act : Equiv.Perm (Fin N) → X → X) (hact : ∀ g x, act g x = g • x)
    (r : X → X → Bool) (pts : List X) (S : List (Equiv.Perm (Fin N))) (i : Fin pts.length) :
    KL90.homStab O S (S.map fun g => KL90.permOfFn (inducedFunA act r pts g)) [i] =
      KL90.actStab O S r pts i := by
  rw [KL90.actStab, ← map_inducedFunA_eq act hact]

namespace ActStabW

variable {X : ℕ → Type} {R : PtRep X} {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N}
  {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}
  {O : MembershipOracle}

section Regs

variable {B KK : ℕ}

/-- Input: the generators (preserved). -/
abbrev pS : Fin (16 + (48 + B) + (32 + KK)) := ⟨0, by omega⟩
/-- Input: the points (`PtsAt`; preserved). -/
abbrev pP : Fin (16 + (48 + B) + (32 + KK)) := ⟨1, by omega⟩
/-- Input: the context of the test (preserved). -/
abbrev pc : Fin (16 + (48 + B) + (32 + KK)) := ⟨2, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn : Fin (16 + (48 + B) + (32 + KK)) := ⟨3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + (48 + B) + (32 + KK)) := ⟨4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + (48 + B) + (32 + KK)) := ⟨5, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + (48 + B) + (32 + KK)) := ⟨6, by omega⟩
/-- Output: the kernel generators (`PermListAt`). -/
abbrev res : Fin (16 + (48 + B) + (32 + KK)) := ⟨7, by omega⟩
/-- The number of points. -/
abbrev mm : Fin (16 + (48 + B) + (32 + KK)) := ⟨8, by omega⟩
/-- The images of the generators. -/
abbrev img : Fin (16 + (48 + B) + (32 + KK)) := ⟨9, by omega⟩
/-- Input: the index `i` of the representative (preserved). -/
abbrev ix : Fin (16 + (48 + B) + (32 + KK)) := ⟨10, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + (48 + B) + (32 + KK)) := ⟨11, by omega⟩
/-- The point array `[i]`. -/
abbrev pb : Fin (16 + (48 + B) + (32 + KK)) := ⟨12, by omega⟩
/-- `ActImagesW.pS` in the bank. -/
abbrev aS : Fin (16 + (48 + B) + (32 + KK)) := ⟨16, by omega⟩
/-- `ActImagesW.pP` in the bank. -/
abbrev aP : Fin (16 + (48 + B) + (32 + KK)) := ⟨17, by omega⟩
/-- `ActImagesW.pc` in the bank. -/
abbrev aC : Fin (16 + (48 + B) + (32 + KK)) := ⟨18, by omega⟩
/-- `ActImagesW.nn` in the bank. -/
abbrev aN : Fin (16 + (48 + B) + (32 + KK)) := ⟨19, by omega⟩
/-- `ActImagesW.beta` in the bank. -/
abbrev aB : Fin (16 + (48 + B) + (32 + KK)) := ⟨20, by omega⟩
/-- `ActImagesW.half` in the bank. -/
abbrev aH : Fin (16 + (48 + B) + (32 + KK)) := ⟨21, by omega⟩
/-- `ActImagesW.frontier` in the bank. -/
abbrev aF : Fin (16 + (48 + B) + (32 + KK)) := ⟨22, by omega⟩
/-- `ActImagesW.res` in the bank. -/
abbrev aR : Fin (16 + (48 + B) + (32 + KK)) := ⟨23, by omega⟩
/-- `HomStabW.pS` in the bank. -/
abbrev kS : Fin (16 + (48 + B) + (32 + KK)) := ⟨16 + (48 + B), by omega⟩
/-- `HomStabW.pT` in the bank. -/
abbrev kT : Fin (16 + (48 + B) + (32 + KK)) := ⟨16 + (48 + B) + 1, by omega⟩
/-- `HomStabW.nn` in the bank. -/
abbrev kN : Fin (16 + (48 + B) + (32 + KK)) := ⟨16 + (48 + B) + 2, by omega⟩
/-- `HomStabW.mm` in the bank. -/
abbrev kM : Fin (16 + (48 + B) + (32 + KK)) := ⟨16 + (48 + B) + 3, by omega⟩
/-- `HomStabW.pB` in the bank. -/
abbrev kP : Fin (16 + (48 + B) + (32 + KK)) := ⟨16 + (48 + B) + 4, by omega⟩
/-- `HomStabW.nb` in the bank. -/
abbrev kL : Fin (16 + (48 + B) + (32 + KK)) := ⟨16 + (48 + B) + 5, by omega⟩
/-- `HomStabW.beta` in the bank. -/
abbrev kB : Fin (16 + (48 + B) + (32 + KK)) := ⟨16 + (48 + B) + 6, by omega⟩
/-- `HomStabW.half` in the bank. -/
abbrev kH : Fin (16 + (48 + B) + (32 + KK)) := ⟨16 + (48 + B) + 7, by omega⟩
/-- `HomStabW.frontier` in the bank. -/
abbrev kF : Fin (16 + (48 + B) + (32 + KK)) := ⟨16 + (48 + B) + 8, by omega⟩
/-- `HomStabW.res` in the bank. -/
abbrev kR : Fin (16 + (48 + B) + (32 + KK)) := ⟨16 + (48 + B) + 9, by omega⟩

end Regs

/-- The bank of `ActImagesW`: register `j` is register `16 + j`. -/
def ab {B KK : ℕ} (j : Fin (48 + B)) : Fin (16 + (48 + B) + (32 + KK)) :=
  ⟨16 + j.val, by have := j.2; omega⟩

/-- The bank of `HomStabW`: register `j` is register `16 + (48 + B) + j`. -/
def kb {B KK : ℕ} (j : Fin (32 + KK)) : Fin (16 + (48 + B) + (32 + KK)) :=
  ⟨16 + (48 + B) + j.val, by have := j.2; omega⟩

theorem ab_injective {B KK : ℕ} : (ab (B := B) (KK := KK)).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ab] at this; exact Fin.ext (by omega)

theorem kb_injective {B KK : ℕ} : (kb (B := B) (KK := KK)).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [kb] at this; exact Fin.ext (by omega)

theorem ab_ne {B KK : ℕ} (j : Fin (48 + B)) (i : Fin (16 + (48 + B) + (32 + KK)))
    (hi : i.val < 16 ∨ 16 + (48 + B) ≤ i.val) : ab j ≠ i := by
  intro e; have h₁ := congrArg Fin.val e; have h₂ := j.2; simp only [ab] at h₁; omega

theorem kb_ne {B KK : ℕ} (j : Fin (32 + KK)) (i : Fin (16 + (48 + B) + (32 + KK)))
    (hi : i.val < 16 + (48 + B)) : kb j ≠ i := by
  intro e; have h₁ := congrArg Fin.val e; simp only [kb] at h₁; omega

/-- **The stabilizer of a representative**: the images (`ActImagesW`), the array `[i]`, then
`HomStabW`. -/
def program (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O) :
    Code .standard (16 + (48 + ActOrbitW.bk Ca Ce) + (32 + HomStabW.bk C)) := ram[
  aS ← pS; aP ← pP; aC ← pc; aN ← nn; aB ← beta; aH ← half; aF ← frontier;
  ⟪(ActImagesW.program Ca Ce).rename ab⟫; img ← aR; frontier ← aF; mm ← *pP; one ← #1;
  pb ← frontier; *pb ← ix; frontier ← pb + one;
  kS ← pS; kT ← img; kN ← nn; kM ← mm; kP ← pb; kL ← one; kB ← beta; kH ← half; kF ← frontier;
  ⟪(HomStabW.program C).rename kb⟫; res ← kR; frontier ← kF ]

/-- The instruction bound. -/
def time (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O)
    (N ns m cs s : ℕ) : ℕ :=
  ActImagesW.time Ca Ce N ns m cs s + HomStabW.time C N m ns 1 + 40

/-- The cells used. -/
def alloc (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O)
    (N ns m cs s : ℕ) : ℕ :=
  ActImagesW.alloc Ca Ce N ns m cs s + 1 + HomStabW.alloc C N m ns 1


set_option maxHeartbeats 4000000 in
/-- **The stabilizer of a representative on the word RAM.** As `ActKernelW.exec`, with the index
`i` of a representative in `ix`: the program writes
`homStab O S (S.map (permOfFn ∘ inducedFunA act (rel c) pts)) [i]` (`PermListAt`; it is
`KL90.actStab O S (rel c) pts i` by `actStab_eq`) at the address in `res`. -/
theorem exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (16 + (48 + ActOrbitW.bk Ca Ce) + (32 + HomStabW.bk C))) {N f : ℕ}
    {S : List (Equiv.Perm (Fin N))} {c : Cx N} {pts : List (X N)} {s : ℕ} (i : Fin pts.length)
    (hix : x.regs ix = i) (hf : x.regs frontier = f) (hn : x.regs nn = N) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hP : PtsAt R w x.mem (x.regs pP) pts f) (hc : RC.At w x.mem (x.regs pc) c f)
    (hsz : ∀ q ∈ pts, R.size q = s)
    (hfit : Fits w (f + alloc Ca Ce C N S.length pts.length (RC.size c) s)) :
    ∃ y, ExecWithin w (program Ca Ce C) x y (time Ca Ce C N S.length pts.length (RC.size c) s) ∧
      PermListAt w y.mem (y.regs res)
        (KL90.homStab O S (S.map fun g => KL90.permOfFn (inducedFunA act (rel c) pts g)) [i])
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc Ca Ce C N S.length pts.length (RC.size c) s ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs pP = x.regs pP ∧
      y.regs pc = x.regs pc ∧ y.regs nn = N ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs ix = x.regs ix := by
  set T := S.map fun g => KL90.permOfFn (inducedFunA act (rel c) pts g) with hT
  have hTl : min S.length T.length = S.length := by rw [hT, List.length_map, min_self]
  have hAl : alloc Ca Ce C N S.length pts.length (RC.size c) s =
      ActImagesW.alloc Ca Ce N S.length pts.length (RC.size c) s +
        1 + HomStabW.alloc C N pts.length S.length 1 := rfl
  have hAA : 1 + S.length + S.length * (3 * pts.length + 2) ≤
      ActImagesW.alloc Ca Ce N S.length pts.length (RC.size c) s := by
    unfold ActImagesW.alloc; omega
  have hPl := hP.2.1
  have hPq := hP.1
  unfold program
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ j : Fin (16 + (48 + ActOrbitW.bk Ca Ce) + (32 + HomStabW.bk C)), j.val < 16 →
      x₁.regs j = x.regs j := by
    intro j hj
    have n₁ : j ≠ aS := fun e => by subst e; simp at hj
    have n₂ : j ≠ aP := fun e => by subst e; simp at hj
    have n₃ : j ≠ aC := fun e => by subst e; simp at hj
    have n₄ : j ≠ aN := fun e => by subst e; simp at hj
    have n₅ : j ≠ aB := fun e => by subst e; simp at hj
    have n₆ : j ≠ aH := fun e => by subst e; simp at hj
    have n₇ : j ≠ aF := fun e => by subst e; simp at hj
    subst hx₁
    simp only [Data.set, Function.update_of_ne n₁, Function.update_of_ne n₂, Function.update_of_ne n₃,
      Function.update_of_ne n₄, Function.update_of_ne n₅, Function.update_of_ne n₆,
      Function.update_of_ne n₇]
  wram_call (ActImagesW.exec Ca Ce hw (x₁.comap ab) (N := N) (f := f) (S := S) (c := c)
      (pts := pts) (s := s)
      (by show x₁.regs aF = f; subst hx₁; wram_simp [hf])
      (by show x₁.regs aN = N; subst hx₁; wram_simp [hn])
      (by show x₁.regs aB = radix w; subst hx₁; wram_simp [hbeta])
      (by show x₁.regs aH = w / 2; subst hx₁; wram_simp [hhalf])
      (by show PermListAt w x₁.mem (x₁.regs aS) S f; rw [em₁]; subst hx₁; wram_simp; exact hS)
      (by show PtsAt R w x₁.mem (x₁.regs aP) pts f; rw [em₁]; subst hx₁; wram_simp; exact hP)
      (by show RC.At w x₁.mem (x₁.regs aC) c f; rw [em₁]; subst hx₁; wram_simp; exact hc)
      hsz (hfit.of_le (by rw [hAl]; omega)))
    renamed ab_injective with y₁ ⟨⟨hres₁, hL₁, hfr₁, hmem₁, -, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs aR = f := hres₁
  have hfr₁' : y₁.regs aF = f + 1 + S.length + S.length * (3 * pts.length + 2) := hfr₁
  set F₁ := f + 1 + S.length + S.length * (3 * pts.length + 2) with hF₁
  have hL₁' : PermListAt w y₁.mem f T F₁ := by rw [← hfr₁']; exact hL₁
  have k₂ : ∀ j : Fin (16 + (48 + ActOrbitW.bk Ca Ce) + (32 + HomStabW.bk C)), j.val < 16 →
      y₁.regs j = x.regs j := fun j hj =>
    (hout₁ j fun l => ab_ne l j (Or.inl hj)).trans (k₁ j hj)
  have m₂ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁pP : y₁.regs pP = x.regs pP := k₂ pP (by simp)
  have hreadP : y₁.mem (x.regs pP) = pts.length := by rw [m₂ _ (by omega), hPl]
  have y₁ix : y₁.regs ix = i := (k₂ ix (by simp)).trans hix
  have f₁ : Fits w (F₁ + 1) := hfit.of_le (by rw [hAl]; omega)
  wram_exec [hres₁', hfr₁', y₁pP, hreadP, y₁ix]
  refine WP.name fun y₂ hy₂ => ?_
  have em₂ : y₂.mem = Function.update y₁.mem F₁ i := by subst hy₂; rfl
  have m₂' : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by
    rw [em₂, Function.update_of_ne (by omega)]
  wram_call (HomStabW.exec C hw (y₂.comap kb) (n := N) (m := pts.length) (f := F₁ + 1) (S := S)
      (T := T) (βs := [i])
      (by show y₂.regs kF = F₁ + 1; subst hy₂; wram_simp)
      (by show y₂.regs kN = N; subst hy₂; wram_simp; rw [k₂ nn (by simp), hn])
      (by show y₂.regs kM = pts.length; subst hy₂; wram_simp)
      (by show y₂.regs kB = radix w; subst hy₂; wram_simp; rw [k₂ beta (by simp), hbeta])
      (by show y₂.regs kH = w / 2; subst hy₂; wram_simp; rw [k₂ half (by simp), hhalf])
      (by
        show PermListAt w y₂.mem (y₂.regs kS) S (F₁ + 1)
        have e : y₂.regs kS = x.regs pS := by subst hy₂; wram_simp; rw [k₂ pS (by simp)]
        rw [e]
        exact (hS.mono_mem fun a ha => by rw [m₂' a (by omega), m₂ a ha]).mono (by omega))
      (by
        show PermListAt w y₂.mem (y₂.regs kT) T (F₁ + 1)
        have e : y₂.regs kT = f := by subst hy₂; wram_simp
        rw [e]
        exact (hL₁'.mono_mem m₂').mono (by omega))
      (by
        show WordsAt y₂.mem (y₂.regs kP) ([i].map Fin.val) (F₁ + 1)
        have e : y₂.regs kP = F₁ := by subst hy₂; wram_simp
        rw [e]
        refine ⟨by simp, fun a ha => ?_⟩
        simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at ha
        obtain rfl : a = 0 := by omega
        rw [em₂, Nat.add_zero, Function.update_self]
        rfl)
      (by show y₂.regs kL = [i].length; subst hy₂; wram_simp; rfl)
      (by rw [hTl, List.length_singleton]; exact hfit.of_le (by rw [hAl]; omega)))
    renamed kb_injective with y₃ ⟨⟨hL₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -, -, -, -⟩, hout₃⟩
  rw [hTl, List.length_singleton] at hhi₃
  have k₃ : ∀ j : Fin (16 + (48 + ActOrbitW.bk Ca Ce) + (32 + HomStabW.bk C)), j.val < 16 →
      y₃.regs j = y₂.regs j := fun j hj => hout₃ j fun l => kb_ne l j (by omega)
  obtain ⟨F₃, hF₃⟩ : ∃ F₃, y₃.regs kF = F₃ := ⟨_, rfl⟩
  have hL₃' : PermListAt w y₃.mem (y₃.regs kR) (KL90.homStab O S T [i]) F₃ := by
    rw [← hF₃]; exact hL₃
  have hlo₃' : F₁ + 1 ≤ y₃.regs kR := hlo₃
  have hhi₃' : F₃ ≤ F₁ + 1 + HomStabW.alloc C N pts.length S.length 1 := by
    rw [← hF₃]; exact hhi₃
  have hq₃ := hL₃'.1
  have r₃ : ∀ j : Fin (16 + (48 + ActOrbitW.bk Ca Ce) + (32 + HomStabW.bk C)), j.val < 16 →
      j ≠ frontier → j ≠ img → j ≠ mm → j ≠ one → j ≠ pb → y₃.regs j = x.regs j := by
    intro j hj h₁ h₂ h₃ h₄ h₅
    rw [k₃ j hj]
    subst hy₂
    have n₁ : j ≠ kS := fun e => by subst e; simp at hj
    have n₂ : j ≠ kT := fun e => by subst e; simp at hj; omega
    have n₃ : j ≠ kN := fun e => by subst e; simp at hj; omega
    have n₄ : j ≠ kM := fun e => by subst e; simp at hj; omega
    have n₅ : j ≠ kB := fun e => by subst e; simp at hj; omega
    have n₆ : j ≠ kH := fun e => by subst e; simp at hj; omega
    have n₇ : j ≠ kF := fun e => by subst e; simp at hj; omega
    have n₈ : j ≠ kP := fun e => by subst e; simp at hj; omega
    have n₉ : j ≠ kL := fun e => by subst e; simp at hj; omega
    simp only [Data.set, Data.write_regs, Function.update_of_ne n₁, Function.update_of_ne n₂,
      Function.update_of_ne n₃, Function.update_of_ne n₄, Function.update_of_ne n₅,
      Function.update_of_ne n₆, Function.update_of_ne n₇, Function.update_of_ne n₈,
      Function.update_of_ne n₉, Function.update_of_ne h₁, Function.update_of_ne h₂,
      Function.update_of_ne h₃, Function.update_of_ne h₄, Function.update_of_ne h₅]
    exact k₂ j hj
  wram_exec [hF₃]
  refine ⟨by unfold time; rw [hTl, List.length_singleton] at *; omega, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · wram_simp; exact hL₃'
  · wram_simp; omega
  · wram_simp; rw [hAl]; omega
  · wram_simp; rw [hmem₃ a (by omega), m₂' a (by omega), m₂ a ha]
  · wram_simp; exact r₃ pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · wram_simp; exact r₃ pP (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · wram_simp; exact r₃ pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · wram_simp; rw [r₃ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hn]
  · wram_simp; rw [r₃ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hbeta]
  · wram_simp; rw [r₃ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hhalf]
  · wram_simp; exact r₃ ix (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- `ActStabW.exec` on injectively renamed registers. -/
theorem exec_rename (Ca : ActCode R act) (Ce : EqvCode R RC rel) (C : MembershipCode O) {r' w : ℕ}
    (g : Fin (16 + (48 + ActOrbitW.bk Ca Ce) + (32 + HomStabW.bk C)) → Fin r')
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ} {S : List (Equiv.Perm (Fin N))}
    {c : Cx N} {pts : List (X N)} {s : ℕ} (i : Fin pts.length) (hix : x.regs (g ix) = i)
    (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hS : PermListAt w x.mem (x.regs (g pS)) S f)
    (hP : PtsAt R w x.mem (x.regs (g pP)) pts f) (hc : RC.At w x.mem (x.regs (g pc)) c f)
    (hsz : ∀ q ∈ pts, R.size q = s)
    (hfit : Fits w (f + alloc Ca Ce C N S.length pts.length (RC.size c) s)) :
    ∃ y, ExecWithin w ((program Ca Ce C).rename g) x y
        (time Ca Ce C N S.length pts.length (RC.size c) s) ∧
      PermListAt w y.mem (y.regs (g res))
        (KL90.homStab O S (S.map fun σ => KL90.permOfFn (inducedFunA act (rel c) pts σ)) [i])
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc Ca Ce C N S.length pts.length (RC.size c) s ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pS) = x.regs (g pS) ∧
      y.regs (g pP) = x.regs (g pP) ∧ y.regs (g pc) = x.regs (g pc) ∧ y.regs (g nn) = N ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g ix) = x.regs (g ix) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec Ca Ce C hw (x.comap g) i hix hf hn hbeta hhalf hS hP hc hsz hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end ActStabW


end ShortestVectorLIP.WordRAM.KL90W
