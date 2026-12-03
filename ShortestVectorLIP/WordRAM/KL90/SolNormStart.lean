import ShortestVectorLIP.WordRAM.KL90.SolNormCodes

/-!
# [KL90] stage W3 on the word RAM: the start transition of SOL-NORM

The first transition `solStart O S` of the coroutine `solCo O` (`Algorithm/KL90/SolNorm.lean`):
if `⟨S⟩` is solvable (`solvB O S`: the `n²`-th derived subgroup is trivial), finish with `none` for
`S` trivial and with `S` otherwise; else run Lemma 9.3′ and finish with `none` or request
SOL-NORM(`N`). No result of the paper is proved here.

## The register file of the transitions (`16 + K C L Z` registers)

Own registers `pa 0, pb 1, env 2, beta 3, half 4, frontier 5, res 6, nn 7, one 8, zero 9, t 10,
u1 11, u2 12, u3 13, fl 14, kd 15`, and one bank at `16` shared (at different times) by
`DerivedIterW C`, `TrivBW`, the Lemma-9.3′ code `L`, `NormalClosureW C` and the centralizer code
`Z`. Both transitions (start here, resume in `SolNormResume.lean`) use this file.

## The start code (`startCode C L Z`)

`solvPart`: `n ← *env`, `DerivedIterW` at `n²`, `TrivBW` (`fl = solvB O S`). Then:
* solvable: `TrivBW` on `S`; trivial → `RecW.doneNone`, else `RecW.doneSome` with the pointer to `S`;
* not solvable: `L.code`; `flag = 0` → `RecW.doneNone`, else `RecW.callN` (state `afterN S N`,
  request `N`).

`start_exec`: the contract of `GTransitionCode.exec_start` for `solRep n`, `solStateRep n`, with
the bound `startTime C L n |S|`.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace SolW

variable {O : MembershipOracle}

/-- The size of the shared bank. -/
abbrev K (C : MembershipCode O) (L : Lemma93Code O) (Z : CentralizerCodeW O) : ℕ :=
  max (max (16 + DerivedIterW.bk C) (32 + NormalClosureW.bk C)) (max L.r Z.r)

section Banks

variable {C : MembershipCode O} {L : Lemma93Code O} {Z : CentralizerCodeW O}

theorem le_K_di : 16 + DerivedIterW.bk C ≤ K C L Z :=
  le_trans (le_max_left _ _) (le_max_left _ _)
theorem le_K_nc : 32 + NormalClosureW.bk C ≤ K C L Z :=
  le_trans (le_max_right _ _) (le_max_left _ _)
theorem le_K_l : L.r ≤ K C L Z := le_trans (le_max_left _ _) (le_max_right _ _)
theorem le_K_z : Z.r ≤ K C L Z := le_trans (le_max_right _ _) (le_max_right _ _)
theorem le_K_tb : 16 ≤ K C L Z := le_trans (by omega) (le_K_di (C := C) (L := L) (Z := Z))

end Banks

variable (C : MembershipCode O) (L : Lemma93Code O) (Z : CentralizerCodeW O)

/-- The bank of `DerivedIterW`. -/
def diB (j : Fin (16 + DerivedIterW.bk C)) : Fin (16 + K C L Z) :=
  ⟨16 + j.val, by have := j.2; have := le_K_di (C := C) (L := L) (Z := Z); omega⟩
/-- The bank of `TrivBW`. -/
def tbB (j : Fin 16) : Fin (16 + K C L Z) :=
  ⟨16 + j.val, by have := j.2; have := le_K_tb (C := C) (L := L) (Z := Z); omega⟩
/-- The bank of the Lemma-9.3′ code. -/
def lB (j : Fin L.r) : Fin (16 + K C L Z) :=
  ⟨16 + j.val, by have := j.2; have := le_K_l (C := C) (L := L) (Z := Z); omega⟩
/-- The bank of `NormalClosureW`. -/
def ncB (j : Fin (32 + NormalClosureW.bk C)) : Fin (16 + K C L Z) :=
  ⟨16 + j.val, by have := j.2; have := le_K_nc (C := C) (L := L) (Z := Z); omega⟩
/-- The bank of the centralizer code. -/
def zB (j : Fin Z.r) : Fin (16 + K C L Z) :=
  ⟨16 + j.val, by have := j.2; have := le_K_z (C := C) (L := L) (Z := Z); omega⟩

theorem diB_injective : (diB C L Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [diB] at this; exact Fin.ext (by omega)
theorem tbB_injective : (tbB C L Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [tbB] at this; exact Fin.ext (by omega)
theorem lB_injective : (lB C L Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [lB] at this; exact Fin.ext (by omega)
theorem ncB_injective : (ncB C L Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [ncB] at this; exact Fin.ext (by omega)
theorem zB_injective : (zB C L Z).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [zB] at this; exact Fin.ext (by omega)

theorem diB_ne (j : Fin (16 + DerivedIterW.bk C)) (i : Fin (16 + K C L Z)) (hi : i.val < 16) :
    diB C L Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [diB] at this; omega
theorem tbB_ne (j : Fin 16) (i : Fin (16 + K C L Z)) (hi : i.val < 16) : tbB C L Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [tbB] at this; omega
theorem lB_ne (j : Fin L.r) (i : Fin (16 + K C L Z)) (hi : i.val < 16) : lB C L Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [lB] at this; omega
theorem ncB_ne (j : Fin (32 + NormalClosureW.bk C)) (i : Fin (16 + K C L Z)) (hi : i.val < 16) :
    ncB C L Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [ncB] at this; omega
theorem zB_ne (j : Fin Z.r) (i : Fin (16 + K C L Z)) (hi : i.val < 16) : zB C L Z j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [zB] at this; omega

section Regs

variable {M : ℕ}

/-- First input: the request (start) or the state (resume). -/
abbrev pa : Fin (16 + M) := ⟨0, by omega⟩
/-- Second input: the answer (resume). -/
abbrev pb : Fin (16 + M) := ⟨1, by omega⟩
/-- The environment (the cell holding `n`). -/
abbrev env : Fin (16 + M) := ⟨2, by omega⟩
/-- Holds `radix w`. -/
abbrev beta : Fin (16 + M) := ⟨3, by omega⟩
/-- Holds `w / 2`. -/
abbrev half : Fin (16 + M) := ⟨4, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + M) := ⟨5, by omega⟩
/-- Output: the outcome record. -/
abbrev res : Fin (16 + M) := ⟨6, by omega⟩
/-- The degree `n`. -/
abbrev nn : Fin (16 + M) := ⟨7, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + M) := ⟨8, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (16 + M) := ⟨9, by omega⟩
/-- Scratch of the record writers. -/
abbrev t : Fin (16 + M) := ⟨10, by omega⟩
/-- Scratch (start: `n²`; resume: the pointer to `S`). -/
abbrev u1 : Fin (16 + M) := ⟨11, by omega⟩
/-- Scratch (start: the derived list; resume: the answer list or `N`). -/
abbrev u2 : Fin (16 + M) := ⟨12, by omega⟩
/-- Scratch (start: the list `N`; resume: the new list). -/
abbrev u3 : Fin (16 + M) := ⟨13, by omega⟩
/-- A flag. -/
abbrev fl : Fin (16 + M) := ⟨14, by omega⟩
/-- The kind of a state (resume). -/
abbrev kd : Fin (16 + M) := ⟨15, by omega⟩
end Regs

section BRegs

variable {C : MembershipCode O} {L : Lemma93Code O} {Z : CentralizerCodeW O}

/-- Bank register 0. -/
abbrev b0 : Fin (16 + K C L Z) := ⟨16, by have := le_K_tb (C := C) (L := L) (Z := Z); omega⟩
/-- Bank register 1. -/
abbrev b1 : Fin (16 + K C L Z) := ⟨17, by have := le_K_tb (C := C) (L := L) (Z := Z); omega⟩
/-- Bank register 2. -/
abbrev b2 : Fin (16 + K C L Z) := ⟨18, by have := le_K_tb (C := C) (L := L) (Z := Z); omega⟩
/-- Bank register 3. -/
abbrev b3 : Fin (16 + K C L Z) := ⟨19, by have := le_K_tb (C := C) (L := L) (Z := Z); omega⟩
/-- Bank register 4. -/
abbrev b4 : Fin (16 + K C L Z) := ⟨20, by have := le_K_tb (C := C) (L := L) (Z := Z); omega⟩
/-- Bank register 5. -/
abbrev b5 : Fin (16 + K C L Z) := ⟨21, by have := le_K_tb (C := C) (L := L) (Z := Z); omega⟩
/-- Bank register 6. -/
abbrev b6 : Fin (16 + K C L Z) := ⟨22, by have := le_K_tb (C := C) (L := L) (Z := Z); omega⟩

end BRegs

/-! ### The solvability test -/

/-- `fl ← solvB O S`: `n ← *env`, the `n²`-th derived subgroup (`DerivedIterW`: `pX 0, nn 1,
beta 2, half 3, frontier 4, res 5, kr 6`), its triviality (`TrivBW`: `pL 0, nn 1, flag 2`). -/
def solvPart : Code .standard (16 + K C L Z) := ram[
  one ← #1; zero ← #0; nn ← *env; u1 ← nn * nn;
  b0 ← pa; b1 ← nn; b2 ← beta; b3 ← half; b4 ← frontier; b6 ← u1;
  ⟪(DerivedIterW.program C).rename (diB C L Z)⟫; u2 ← b5; frontier ← b4;
  b0 ← u2; b1 ← nn; ⟪TrivBW.program.rename (tbB C L Z)⟫; fl ← b2 ]

/-- The instruction bound of `solvPart`. -/
def solvTime (n s : ℕ) : ℕ :=
  DerivedIterW.time C n s (n * n) + TrivBW.time n (max s (n * n)) + 20

/-- The cells allocated by `solvPart`. -/
def solvAlloc (n s : ℕ) : ℕ := DerivedIterW.alloc C n s (n * n)

set_option maxHeartbeats 4000000 in
/-- **The solvability test.** -/
theorem solv_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + K C L Z)) {n f : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = f)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (henv : x.regs env < f ∧ x.mem (x.regs env) = n)
    (hS : PermListAt w x.mem (x.regs pa) S f)
    (hfit : Fits w (f + solvAlloc C n S.length + TrivBW.time n (max S.length (n * n)) + n)) :
    ∃ y, ExecWithin w (solvPart C L Z) x y (solvTime C n S.length) ∧
      y.regs fl = (if solvB O S = true then 1 else 0) ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
      y.regs nn = n ∧ f ≤ y.regs frontier ∧ y.regs frontier ≤ f + solvAlloc C n S.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin (16 + K C L Z), q.val < 7 → q ≠ res → q ≠ frontier → y.regs q = x.regs q := by
  obtain ⟨hev, hen⟩ := henv
  have hTB : n ≤ TrivBW.time n (max S.length (n * n)) + n := by omega
  have f0 : Fits w 1 := hfit.of_le (by unfold TrivBW.time; omega)
  have fn : Fits w n := hfit.of_le (by omega)
  have hnn2 : n * n ≤ DerivedIterW.time C n S.length (n * n) := by
    unfold DerivedIterW.time
    nlinarith
  have hnn3 : n * n ≤ TrivBW.time n (max S.length (n * n)) := by
    unfold TrivBW.time
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have h1 : n * n ≤ max S.length (n * n) * n :=
        le_trans (Nat.le_mul_of_pos_right _ h) (Nat.mul_le_mul_right n (le_max_right _ _))
      omega
  have fnn : Fits w (n * n) := hfit.of_le (by omega)
  unfold solvPart solvTime
  wram_exec [hen, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (DerivedIterW.exec C hw (y₁.comap (diB C L Z)) (n := n) (f := f) (k := n * n) (X := S)
      (by show y₁.regs b4 = f; subst hy₁; wram_simp [hf])
      (by show y₁.regs b1 = n; subst hy₁; wram_simp [hen])
      (by show y₁.regs b2 = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs b3 = w / 2; subst hy₁; wram_simp [hhalf])
      (by show y₁.regs b6 = n * n; subst hy₁; wram_simp [hen])
      (by show PermListAt w y₁.mem (y₁.regs b0) S f; subst hy₁; wram_simp; exact hS)
      (by unfold solvAlloc at hfit; exact hfit.of_le (by omega)))
    renamed (diB_injective C L Z) with y₂ ⟨⟨hD₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have k₂ : ∀ q : Fin (16 + K C L Z), q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => diB_ne C L Z k q hq
  obtain ⟨D, hD⟩ : ∃ v, y₂.regs b5 = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs b4 = v := ⟨_, rfl⟩
  have hD₂' : PermListAt w y₂.mem D (derivedIter O S (n * n)) F₁ := by
    rw [← hD, ← hF₁]; exact hD₂
  have hF₁lo : f ≤ F₁ := by rw [← hF₁]; exact hlo₂
  have hF₁hi : F₁ ≤ f + solvAlloc C n S.length := by rw [← hF₁]; exact hhi₂
  have hlenD := length_derivedIter_le O S (n * n)
  have hDn : (derivedIter O S (n * n)).length * n ≤ TrivBW.time n (max S.length (n * n)) := by
    unfold TrivBW.time
    have := Nat.mul_le_mul_right n hlenD
    omega
  have y₂nn : y₂.regs nn = n := by rw [k₂ nn (by simp)]; subst hy₁; wram_simp [hen]
  wram_exec [hD, hF₁, y₂nn]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (TrivBW.exec (w := w) (y₃.comap (tbB C L Z)) (N := n) (f := F₁)
      (L := derivedIter O S (n * n))
      (by show PermListAt w y₃.mem (y₃.regs b0) _ F₁; subst hy₃; wram_simp; exact hD₂')
      (by show y₃.regs b1 = n; subst hy₃; wram_simp [y₂nn])
      (hfit.of_le (by omega)))
    renamed (tbB_injective C L Z) with y₄ ⟨⟨hfl₄, hmem₄, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin (16 + K C L Z), q.val < 16 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun k => tbB_ne C L Z k q hq
  obtain ⟨Fl, hFl⟩ : ∃ v, y₄.regs b2 = v := ⟨_, rfl⟩
  have hFl' : Fl = if trivB (derivedIter O S (n * n)) = true then 1 else 0 := by
    rw [← hFl]; exact hfl₄
  wram_exec [hFl]
  have back : ∀ q : Fin (16 + K C L Z), q.val < 16 → q ≠ u2 → q ≠ frontier →
      y₄.regs q = y₂.regs q := by
    intro q hq e1 e2
    rw [k₄ q hq]
    have e3 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e4 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    subst hy₃; wram_simp
  have back₁ : ∀ q : Fin (16 + K C L Z), q.val < 7 → q ≠ res → q ≠ frontier →
      y₁.regs q = x.regs q := by
    intro q hq e1 e2
    have e3 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 8; omega)
    have e4 : q ≠ zero := Fin.ne_of_val_ne (by show q.val ≠ 9; omega)
    have e5 : q ≠ nn := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    have e6 : q ≠ u1 := Fin.ne_of_val_ne (by show q.val ≠ 11; omega)
    have e7 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e8 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e9 : q ≠ b2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e10 : q ≠ b3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have e11 : q ≠ b4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    have e12 : q ≠ b6 := Fin.ne_of_val_ne (by show q.val ≠ 22; omega)
    subst hy₁; wram_simp
  have hone : y₄.regs one = 1 := by
    rw [back one (by simp) (by simp) (by simp), k₂ one (by simp)]; subst hy₁; wram_simp
  have hzero : y₄.regs zero = 0 := by
    rw [back zero (by simp) (by simp) (by simp), k₂ zero (by simp)]; subst hy₁; wram_simp
  have hnn : y₄.regs nn = n := by
    rw [back nn (by simp) (by simp) (by simp)]; exact y₂nn
  have hTBm : TrivBW.time n (derivedIter O S (n * n)).length ≤
      TrivBW.time n (max S.length (n * n)) := by
    unfold TrivBW.time; have := Nat.mul_le_mul_right n hlenD; omega
  have hfr : y₄.regs frontier = F₁ := by
    rw [k₄ frontier (by simp)]; subst hy₃; wram_simp [hF₁]
  refine ⟨by omega, ?_, by wram_simp [hone], by wram_simp [hzero], by wram_simp [hnn],
    by wram_simp [hfr]; omega, by wram_simp [hfr]; omega, fun a ha => ?_, fun q hq e1 e2 => ?_⟩
  · wram_simp [hFl']
    rfl
  · wram_simp
    rw [hmem₄, em₃, hmem₂ a ha, em₁]
  · have e3 : q ≠ fl := Fin.ne_of_val_ne (by show q.val ≠ 14; omega)
    have e4 : q ≠ u2 := Fin.ne_of_val_ne (by show q.val ≠ 12; omega)
    wram_simp
    rw [back q (by omega) e4 e2, k₂ q (by omega)]
    exact back₁ q hq e1 e2

/-! ### The start transition -/

section LRegs

variable {C : MembershipCode O} {L : Lemma93Code O} {Z : CentralizerCodeW O}

/-- Bank register `L.pS`. -/
abbrev lpS : Fin (16 + K C L Z) := lB C L Z L.pS
/-- Bank register `L.nn`. -/
abbrev lnn : Fin (16 + K C L Z) := lB C L Z L.nn
/-- Bank register `L.beta`. -/
abbrev lbeta : Fin (16 + K C L Z) := lB C L Z L.beta
/-- Bank register `L.half`. -/
abbrev lhalf : Fin (16 + K C L Z) := lB C L Z L.half
/-- Bank register `L.frontier`. -/
abbrev lfr : Fin (16 + K C L Z) := lB C L Z L.frontier
/-- Bank register `L.flag`. -/
abbrev lflag : Fin (16 + K C L Z) := lB C L Z L.flag
/-- Bank register `L.res`. -/
abbrev lres : Fin (16 + K C L Z) := lB C L Z L.res

end LRegs

/-- **The start transition** `solStart O S`. -/
def startCode : Code .standard (16 + K C L Z) := ram[
  ⟪solvPart C L Z⟫;
  if fl = one then [
    b0 ← pa; b1 ← nn; ⟪TrivBW.program.rename (tbB C L Z)⟫; fl ← b2;
    if fl = one then [ ⟪RecW.doneNone frontier res t one zero⟫ ]
    else [ ⟪RecW.doneSome frontier res t one pa⟫ ] ]
  else [
    lpS ← pa; lnn ← nn; lbeta ← beta; lhalf ← half; lfr ← frontier;
    ⟪L.code.rename (lB C L Z)⟫; fl ← lflag; u3 ← lres; frontier ← lfr;
    if fl = zero then [ ⟪RecW.doneNone frontier res t one zero⟫ ]
    else [ ⟪RecW.callN frontier res t one zero pa u3⟫ ] ] ]

/-- The instruction bound of the start transition for degree `n` and `s` generators. -/
def startTime (n s : ℕ) : ℕ :=
  solvTime C n s + solvAlloc C n s + TrivBW.time n (max s (n * n)) + L.time n s + n + 40

/-- The register roles of the Lemma-9.3′ code are distinct. -/
theorem lemma93Code_roles_ne :
    L.pS ≠ L.nn ∧ L.pS ≠ L.beta ∧ L.pS ≠ L.half ∧ L.pS ≠ L.frontier ∧ L.pS ≠ L.flag ∧
    L.pS ≠ L.res ∧ L.nn ≠ L.beta ∧ L.nn ≠ L.half ∧ L.nn ≠ L.frontier ∧ L.nn ≠ L.flag ∧
    L.nn ≠ L.res ∧ L.beta ≠ L.half ∧ L.beta ≠ L.frontier ∧ L.beta ≠ L.flag ∧ L.beta ≠ L.res ∧
    L.half ≠ L.frontier ∧ L.half ≠ L.flag ∧ L.half ≠ L.res ∧ L.frontier ≠ L.flag ∧
    L.frontier ≠ L.res ∧ L.flag ≠ L.res := by
  have h := L.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

set_option maxHeartbeats 8000000 in
/-- **The start transition.** From a request `S` (`PermListAt`) at `pa` and the environment cell
`n` at `env`, the code writes the outcome `solStart O S` (`GYieldAt` for `solRep n`) at `res`,
within `startTime C L n |S|` instructions, in the shape of `GTransitionCode.exec_start`. -/
theorem start_exec {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + K C L Z)) {n f : ℕ}
    {S : List (Equiv.Perm (Fin n))} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (henv : x.regs env < f ∧ x.mem (x.regs env) = n)
    (hS : PermListAt w x.mem (x.regs pa) S f) (hfit : Fits w (f + startTime C L n S.length)) :
    CitedRun w (startCode C L Z) x frontier [env, beta, half] f (startTime C L n S.length)
      fun y => GYieldAt (solRep n) (solStateRep n) w y.mem (y.regs res) (solStart O S)
        (y.regs frontier) := by
  have hSf := hS.1
  obtain ⟨y₁, hy₁, hfl₁, h1₁, h0₁, hnn₁, hlo₁, hhi₁, hm₁, hk₁⟩ :=
    solv_exec C L Z hw x hf hbeta hhalf henv hS
      (hfit.of_le (by unfold startTime; omega))
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs frontier = v := ⟨_, rfl⟩
  rw [hF₁] at hlo₁ hhi₁
  have hpa₁ : y₁.regs pa = x.regs pa := hk₁ pa (by simp) (by simp) (by simp)
  have henv₁ : y₁.regs env = x.regs env := hk₁ env (by simp) (by simp) (by simp)
  have hbeta₁ : y₁.regs beta = radix w := (hk₁ beta (by simp) (by simp) (by simp)).trans hbeta
  have hhalf₁ : y₁.regs half = w / 2 := (hk₁ half (by simp) (by simp) (by simp)).trans hhalf
  have hS₁ : PermListAt w y₁.mem (x.regs pa) S F₁ := (hS.mono_mem hm₁).mono hlo₁
  have hTBS : S.length * n ≤ TrivBW.time n (max S.length (n * n)) := by
    unfold TrivBW.time
    have := Nat.mul_le_mul_right n (le_max_left S.length (n * n))
    omega
  have hstT : startTime C L n S.length = solvTime C n S.length + solvAlloc C n S.length +
      TrivBW.time n (max S.length (n * n)) + L.time n S.length + n + 40 := rfl
  unfold CitedRun startCode
  refine WP.exists_execWithin ?_
  refine WP.seq (WP.of_execWithin hy₁ ?_)
  by_cases hsolv : solvB O S = true
  · -- solvable
    rw [ite_eq_left hsolv] at hfl₁
    wram_exec [hfl₁, h1₁, hpa₁, hnn₁]
    refine WP.name fun y₂ hy₂ => ?_
    wram_call (TrivBW.exec (w := w) (y₂.comap (tbB C L Z)) (N := n) (f := F₁) (L := S)
        (by show PermListAt w y₂.mem (y₂.regs b0) S F₁; subst hy₂; wram_simp [hpa₁]; exact hS₁)
        (by show y₂.regs b1 = n; subst hy₂; wram_simp [hnn₁])
        (hfit.of_le (by omega)))
      renamed (tbB_injective C L Z) with y₃ ⟨⟨hfl₃, hmem₃, -, -⟩, hout₃⟩
    have k₃ : ∀ q : Fin (16 + K C L Z), q.val < 16 → y₃.regs q = y₂.regs q :=
      fun q hq => hout₃ q fun k => tbB_ne C L Z k q hq
    have e₂ : ∀ q : Fin (16 + K C L Z), q.val < 16 → y₂.regs q = y₁.regs q := by
      intro q hq
      have e3 : q ≠ b0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
      have e4 : q ≠ b1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
      subst hy₂; wram_simp
    have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
    have r₃ : ∀ q : Fin (16 + K C L Z), q.val < 16 → y₃.regs q = y₁.regs q :=
      fun q hq => (k₃ q hq).trans (e₂ q hq)
    obtain ⟨Fl, hFl⟩ : ∃ v, y₃.regs b2 = v := ⟨_, rfl⟩
    have hsolS : solStart O S = .done (if trivB S = true then none else some S) := by
      unfold solStart; rw [ite_eq_left hsolv]
    have hfl₃' : y₃.regs b2 = if trivB S = true then 1 else 0 := hfl₃
    have hTBm : TrivBW.time n S.length ≤ TrivBW.time n (max S.length (n * n)) := by
      unfold TrivBW.time; have := Nat.mul_le_mul_right n (le_max_left S.length (n * n)); omega
    have m₃ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a _ => by rw [hmem₃, em₂]
    by_cases htriv : trivB S = true
    · have hFl1 : Fl = 1 := by rw [← hFl, hfl₃', ite_eq_left htriv]
      wram_exec [hFl, hFl1, r₃ one (by simp), h1₁]
      refine WP.name fun y₄ hy₄ => ?_
      have r₄ : ∀ q : Fin (16 + K C L Z), q.val < 16 → q ≠ fl → y₄.regs q = y₁.regs q := by
        intro q hq e; rw [← r₃ q hq]; subst hy₄; wram_simp
      have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
      wram_call (RecW.doneNone_exec (w := w) (frontier := frontier) (res := res) (t := t)
          (one := one) (zero := zero) (by simp) y₄ (F := F₁)
          (by rw [r₄ frontier (by simp) (by simp), hF₁])
          (by rw [r₄ one (by simp) (by simp), h1₁])
          (by rw [r₄ zero (by simp) (by simp), h0₁])
          (hfit.of_le (by omega)))
        with y₅ ⟨hres₅, hfr₅, hc0, hc1, hc2, hmem₅, hk₅⟩
      refine ⟨by rw [hstT]; omega, ?_, by rw [hfr₅]; omega, by rw [hfr₅, hstT]; omega,
        fun a ha => ?_, fun q hq => ?_⟩
      · rw [hsolS, ite_eq_left htriv, hres₅, hfr₅]
        exact gYieldAt_doneNone hc0 hc1 hc2
      · rw [hmem₅ a (by omega), em₄, m₃ a (by omega), hm₁ a ha]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;>
          rw [hk₅ _ (by simp) (by simp) (by simp), r₄ _ (by simp) (by simp)]
        · exact henv₁
        · exact hbeta₁.trans hbeta.symm
        · exact hhalf₁.trans hhalf.symm
    · have hFl0 : Fl = 0 := by rw [← hFl, hfl₃', ite_eq_right htriv]
      wram_exec [hFl, hFl0, r₃ one (by simp), h1₁]
      refine WP.name fun y₄ hy₄ => ?_
      have r₄ : ∀ q : Fin (16 + K C L Z), q.val < 16 → q ≠ fl → y₄.regs q = y₁.regs q := by
        intro q hq e; rw [← r₃ q hq]; subst hy₄; wram_simp
      have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
      wram_call (RecW.doneSome_exec (w := w) (frontier := frontier) (res := res) (t := t)
          (one := one) (a := pa) (by simp) y₄ (F := F₁)
          (by rw [r₄ frontier (by simp) (by simp), hF₁])
          (by rw [r₄ one (by simp) (by simp), h1₁])
          (hfit.of_le (by omega)))
        with y₅ ⟨hres₅, hfr₅, hc0, hc1, hc2, hc3, hmem₅, hk₅⟩
      refine ⟨by rw [hstT]; omega, ?_, by rw [hfr₅]; omega, by rw [hfr₅, hstT]; omega,
        fun a ha => ?_, fun q hq => ?_⟩
      · rw [hsolS, ite_eq_right htriv, hres₅, hfr₅]
        refine gYieldAt_doneSome hc0 (hc1.trans ((r₄ pa (by simp) (by simp)).trans hpa₁)) hc2 hc3 ?_
        refine ((hS.mono_mem fun a ha => ?_).mono (by omega))
        rw [hmem₅ a (by omega), em₄, m₃ a (by omega), hm₁ a ha]
      · rw [hmem₅ a (by omega), em₄, m₃ a (by omega), hm₁ a ha]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;>
          rw [hk₅ _ (by simp) (by simp) (by simp), r₄ _ (by simp) (by simp)]
        · exact henv₁
        · exact hbeta₁.trans hbeta.symm
        · exact hhalf₁.trans hhalf.symm
  · -- not solvable: Lemma 9.3′
    rw [ite_eq_right hsolv] at hfl₁
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18,
      d19, d20, d21⟩ := lemma93Code_roles_ne L
    have hLi := lB_injective C L Z
    have l1 : lpS (C := C) (L := L) (Z := Z) ≠ lnn := fun e => d1 (hLi e)
    have l2 : lpS (C := C) (L := L) (Z := Z) ≠ lbeta := fun e => d2 (hLi e)
    have l3 : lpS (C := C) (L := L) (Z := Z) ≠ lhalf := fun e => d3 (hLi e)
    have l4 : lpS (C := C) (L := L) (Z := Z) ≠ lfr := fun e => d4 (hLi e)
    have l7 : lnn (C := C) (L := L) (Z := Z) ≠ lbeta := fun e => d7 (hLi e)
    have l8 : lnn (C := C) (L := L) (Z := Z) ≠ lhalf := fun e => d8 (hLi e)
    have l9 : lnn (C := C) (L := L) (Z := Z) ≠ lfr := fun e => d9 (hLi e)
    have l12 : lbeta (C := C) (L := L) (Z := Z) ≠ lhalf := fun e => d12 (hLi e)
    have l13 : lbeta (C := C) (L := L) (Z := Z) ≠ lfr := fun e => d13 (hLi e)
    have l16 : lhalf (C := C) (L := L) (Z := Z) ≠ lfr := fun e => d16 (hLi e)
    have o0 : ∀ j, lB C L Z j ≠ pa := fun j => lB_ne C L Z j pa (by simp)
    have o1 : ∀ j, lB C L Z j ≠ nn := fun j => lB_ne C L Z j nn (by simp)
    have o2 : ∀ j, lB C L Z j ≠ beta := fun j => lB_ne C L Z j beta (by simp)
    have o3 : ∀ j, lB C L Z j ≠ half := fun j => lB_ne C L Z j half (by simp)
    have o4 : ∀ j, lB C L Z j ≠ frontier := fun j => lB_ne C L Z j frontier (by simp)
    wram_exec [hfl₁, h1₁]
    refine WP.name fun y₂ hy₂ => ?_
    have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
    have hfit₂ : Fits w (F₁ + L.time n S.length) := hfit.of_le (by omega)
    obtain ⟨y₃, hy₃, hout₃, hlo₃, hhi₃, hmem₃, -, hframe₃⟩ :=
      L.exec_rename hLi y₂ hw
        (by show y₂.regs lbeta = radix w; subst hy₂; wram_simp [hbeta₁])
        (by show y₂.regs lhalf = w / 2; subst hy₂; wram_simp [hhalf₁])
        (by show y₂.regs lfr = F₁; subst hy₂; wram_simp [hF₁])
        (by show y₂.regs lnn = n; subst hy₂; wram_simp [hnn₁])
        (by show PermListAt w y₂.mem (y₂.regs lpS) S F₁; rw [em₂]; subst hy₂; wram_simp [hpa₁]
            exact hS₁)
        hfit₂
    refine WP.of_execWithin hy₃ ?_
    have r₃ : ∀ q : Fin (16 + K C L Z), q.val < 16 → y₃.regs q = y₁.regs q := by
      intro q hq
      rw [hframe₃ q fun k => lB_ne C L Z k q hq]
      subst hy₂; wram_simp
    obtain ⟨F₂, hF₂⟩ : ∃ v, y₃.regs lfr = v := ⟨_, rfl⟩
    have hlo₃' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₃
    have hhi₃' : F₂ ≤ F₁ + L.time n S.length := by rw [← hF₂]; exact hhi₃
    have m₃ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [hmem₃ a ha, em₂]
    cases h93 : lemma93 O S with
    | none =>
      simp only [h93] at hout₃
      have hfl₃ : y₃.regs lflag = 0 := hout₃
      wram_exec [hfl₃, hF₂, r₃ zero (by simp), h0₁]
      refine WP.name fun y₄ hy₄ => ?_
      have r₄ : ∀ q : Fin (16 + K C L Z), q.val < 16 → q ≠ fl → q ≠ u3 → q ≠ frontier →
          y₄.regs q = y₁.regs q := by
        intro q hq e1 e2 e3; rw [← r₃ q hq]; subst hy₄; wram_simp
      have hfr₄ : y₄.regs frontier = F₂ := by subst hy₄; wram_simp [hF₂]
      have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
      wram_call (RecW.doneNone_exec (w := w) (frontier := frontier) (res := res) (t := t)
          (one := one) (zero := zero) (by simp) y₄ (F := F₂) hfr₄
          (by rw [r₄ one (by simp) (by simp) (by simp) (by simp), h1₁])
          (by rw [r₄ zero (by simp) (by simp) (by simp) (by simp), h0₁])
          (hfit.of_le (by omega)))
        with y₅ ⟨hres₅, hfr₅, hc0, hc1, hc2, hmem₅, hk₅⟩
      refine ⟨by rw [hstT]; omega, ?_, by rw [hfr₅]; omega, by rw [hfr₅, hstT]; omega,
        fun a ha => ?_, fun q hq => ?_⟩
      · have hs : solStart O S = .done none := by unfold solStart; rw [ite_eq_right hsolv, h93]
        rw [hs, hres₅, hfr₅]
        exact gYieldAt_doneNone hc0 hc1 hc2
      · rw [hmem₅ a (by omega), em₄, m₃ a (by omega), hm₁ a ha]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;>
          rw [hk₅ _ (by simp) (by simp) (by simp), r₄ _ (by simp) (by simp) (by simp) (by simp)]
        · exact henv₁
        · exact hbeta₁.trans hbeta.symm
        · exact hhalf₁.trans hhalf.symm
    | some N =>
      simp only [h93] at hout₃
      obtain ⟨hfl₃, hN₃⟩ := hout₃
      have hfl₃' : y₃.regs lflag = 1 := hfl₃
      obtain ⟨P, hP⟩ : ∃ v, y₃.regs lres = v := ⟨_, rfl⟩
      have hN₃' : PermListAt w y₃.mem P N F₂ := by rw [← hP, ← hF₂]; exact hN₃
      wram_exec [hfl₃', hF₂, hP, r₃ zero (by simp), h0₁]
      refine WP.name fun y₄ hy₄ => ?_
      have r₄ : ∀ q : Fin (16 + K C L Z), q.val < 16 → q ≠ fl → q ≠ u3 → q ≠ frontier →
          y₄.regs q = y₁.regs q := by
        intro q hq e1 e2 e3; rw [← r₃ q hq]; subst hy₄; wram_simp
      have hfr₄ : y₄.regs frontier = F₂ := by subst hy₄; wram_simp [hF₂]
      have hu₄ : y₄.regs u3 = P := by subst hy₄; wram_simp [hP]
      have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
      wram_call (RecW.callN_exec (w := w) (frontier := frontier) (res := res) (t := t)
          (one := one) (zero := zero) (a := pa) (b := u3) (by simp) y₄ (F := F₂) hfr₄
          (by rw [r₄ one (by simp) (by simp) (by simp) (by simp), h1₁])
          (by rw [r₄ zero (by simp) (by simp) (by simp) (by simp), h0₁])
          (hfit.of_le (by omega)))
        with y₅ ⟨hres₅, hfr₅, hc0, hc1, hc2, hc3, hc4, hc5, hmem₅, hk₅⟩
      have m₅ : ∀ a < F₂, y₅.mem a = y₃.mem a := fun a ha => by rw [hmem₅ a ha, em₄]
      refine ⟨by rw [hstT]; omega, ?_, by rw [hfr₅]; omega, by rw [hfr₅, hstT]; omega,
        fun a ha => ?_, fun q hq => ?_⟩
      · have hs : solStart O S = .call N (.afterN S N) := by
          unfold solStart; rw [ite_eq_right hsolv, h93]
        rw [hs, hres₅, hfr₅]
        refine gYieldAt_callN hc0
          (hc1.trans ((r₄ pa (by simp) (by simp) (by simp) (by simp)).trans hpa₁))
          (hc2.trans hu₄) hc3 (hc4.trans hu₄) hc5 ?_ ?_
        · refine (hS.mono_mem fun a ha => ?_).mono (by omega)
          rw [m₅ a (by omega), m₃ a (by omega), hm₁ a ha]
        · exact (hN₃'.mono_mem m₅).mono (by omega)
      · rw [m₅ a (by omega), m₃ a (by omega), hm₁ a ha]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;>
          rw [hk₅ _ (by simp) (by simp) (by simp), r₄ _ (by simp) (by simp) (by simp) (by simp)]
        · exact henv₁
        · exact hbeta₁.trans hbeta.symm
        · exact hhalf₁.trans hhalf.symm

end SolW

end ShortestVectorLIP.WordRAM.KL90W
