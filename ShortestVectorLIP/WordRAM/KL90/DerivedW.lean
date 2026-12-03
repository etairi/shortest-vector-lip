import ShortestVectorLIP.WordRAM.KL90.NormalClosureW

/-!
# [KL90] toolkit on the word RAM (stage W1): the derived subgroup

Word-RAM (Level W) refinement of `derivedGens O X` of `Algorithm/KL90/NormalClosure.lean`
(Luk93, (3.12)): the normal closure in `⟨X⟩` of the commutators of the generators. No result of the
paper is proved here.

* `DerivedW C` (`16 + (32 + (48 + (C.r + 16)))` registers; `TableW` and `NormalClosureW` share the
  bank `16 + j`): the commutators (`TableW`, mode `1`, both lists `X`), then `NormalClosureW`:
  **`derivedGens O X` exactly** (`commGens_eq_tableF`).
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

namespace DerivedW

variable {O : MembershipOracle}

/-- The size of the bank (that of `NormalClosureW`). -/
abbrev bk (C : MembershipCode O) : ℕ := 32 + NormalClosureW.bk C

/-- The bank of `NormalClosureW`: register `j` is register `16 + j`. -/
def nbank (C : MembershipCode O) (j : Fin (bk C)) : Fin (16 + bk C) := ⟨16 + j.val, by omega⟩

/-- The bank of `TableW` (the same cells). -/
def tbank (C : MembershipCode O) (j : Fin 32) : Fin (16 + bk C) :=
  ⟨16 + j.val, by have := j.2; unfold bk; omega⟩

theorem nbank_injective (C : MembershipCode O) : (nbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [nbank] at this; exact Fin.ext (by omega)

theorem tbank_injective (C : MembershipCode O) : (tbank C).Injective := by
  intro a b e; have := congrArg Fin.val e; simp only [tbank] at this; exact Fin.ext (by omega)

theorem nbank_ne (C : MembershipCode O) (j : Fin (bk C)) (i : Fin (16 + bk C)) (hi : i.val < 16) :
    nbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [nbank] at this; omega

theorem tbank_ne (C : MembershipCode O) (j : Fin 32) (i : Fin (16 + bk C)) (hi : i.val < 16) :
    tbank C j ≠ i := by
  intro e; have := congrArg Fin.val e; simp only [tbank] at this; omega

section Regs

variable {M : ℕ}

/-- Input: the generators `X` (preserved). -/
abbrev pX : Fin (16 + M) := ⟨0, by omega⟩
/-- Input: the degree `n` (preserved). -/
abbrev nn : Fin (16 + M) := ⟨1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin (16 + M) := ⟨2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin (16 + M) := ⟨3, by omega⟩
/-- The frontier. -/
abbrev frontier : Fin (16 + M) := ⟨4, by omega⟩
/-- Output: the address of `derivedGens O X`. -/
abbrev res : Fin (16 + M) := ⟨5, by omega⟩
/-- Constant one. -/
abbrev one : Fin (16 + M) := ⟨6, by omega⟩
/-- The address of the commutators. -/
abbrev pK : Fin (16 + M) := ⟨7, by omega⟩
/-- Bank register `TableW.pX`, `NormalClosureW.pX`. -/
abbrev d0 {C : MembershipCode O} : Fin (16 + bk C) := ⟨16, by unfold bk; omega⟩
/-- Bank register `TableW.pL`, `NormalClosureW.pY`. -/
abbrev d1 {C : MembershipCode O} : Fin (16 + bk C) := ⟨17, by unfold bk; omega⟩
/-- Bank register `TableW.frontier`, `NormalClosureW.nn`. -/
abbrev d2 {C : MembershipCode O} : Fin (16 + bk C) := ⟨18, by unfold bk; omega⟩
/-- Bank register `TableW.res`, `NormalClosureW.beta`. -/
abbrev d3 {C : MembershipCode O} : Fin (16 + bk C) := ⟨19, by unfold bk; omega⟩
/-- Bank register `NormalClosureW.half`. -/
abbrev d4 {C : MembershipCode O} : Fin (16 + bk C) := ⟨20, by unfold bk; omega⟩
/-- Bank register `NormalClosureW.frontier`. -/
abbrev d5 {C : MembershipCode O} : Fin (16 + bk C) := ⟨21, by unfold bk; omega⟩
/-- Bank register `NormalClosureW.res`. -/
abbrev d6 {C : MembershipCode O} : Fin (16 + bk C) := ⟨22, by unfold bk; omega⟩
/-- Bank register `TableW.md`. -/
abbrev d10 {C : MembershipCode O} : Fin (16 + bk C) := ⟨26, by unfold bk; omega⟩

end Regs

/-- **The derived subgroup**: the commutators of `X`, then their normal closure in `⟨X⟩`. -/
def program (C : MembershipCode O) : Code .standard (16 + bk C) := ram[
  one ← #1; d0 ← pX; d1 ← pX; d2 ← frontier; d10 ← one; ⟪TableW.program.rename (tbank C)⟫;
  pK ← d3; frontier ← d2;
  d0 ← pX; d1 ← pK; d2 ← nn; d3 ← beta; d4 ← half; d5 ← frontier;
  ⟪(NormalClosureW.program C).rename (nbank C)⟫; res ← d6; frontier ← d5 ]

/-- The instruction bound for degree `n` and `a = |X|` generators. -/
def time (C : MembershipCode O) (n a : ℕ) : ℕ :=
  TableW.time n (a * a) + NormalClosureW.time C n a (a * a) + 20

/-- The cells allocated. -/
def alloc (C : MembershipCode O) (n a : ℕ) : ℕ :=
  TableW.alloc n (a * a) + NormalClosureW.alloc C n a (a * a)

set_option maxHeartbeats 2000000 in
/-- **The derived subgroup.** For `w ≥ 2`, the radix in `beta`, `w / 2` in `half`, generators `X`
(degree `n`) at `pX` below the frontier `f`, `n` in `nn`, and `f + alloc C n |X|` fitting a word, the
program writes `derivedGens O X` (`PermListAt`) at the address in `res`, within `time C n |X|`
instructions. Memory below `f` and the inputs are unchanged. -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (16 + bk C)) {n f : ℕ}
    {X : List (Equiv.Perm (Fin n))} (hf : x.regs frontier = f) (hnn : x.regs nn = n)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hX : PermListAt w x.mem (x.regs pX) X f) (hfit : Fits w (f + alloc C n X.length)) :
    ∃ y, ExecWithin w (program C) x y (time C n X.length) ∧
      PermListAt w y.mem (y.regs res) (derivedGens O X) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc C n X.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pX = x.regs pX ∧ y.regs nn = n ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 := by
  have hal : alloc C n X.length =
      TableW.alloc n (X.length * X.length) + NormalClosureW.alloc C n X.length (X.length * X.length) :=
    rfl
  have hTA : 1 ≤ TableW.alloc n (X.length * X.length) := by unfold TableW.alloc; omega
  have f0 : Fits w 1 := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (TableW.exec (y₁.comap (tbank C)) (n := n) (f := f) (M := 1) (X := X) (L := X)
      (by show y₁.regs d2 = f; subst hy₁; wram_simp [hf])
      (by show PermListAt w y₁.mem (y₁.regs d0) X f; subst hy₁; wram_simp; exact hX)
      (by show PermListAt w y₁.mem (y₁.regs d1) X f; subst hy₁; wram_simp; exact hX)
      (by show y₁.regs d10 = 1; subst hy₁; wram_simp)
      (hfit.of_le (by omega)))
    renamed (tbank_injective C) with y₂ ⟨⟨hres₂, hT₂, hfr₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs d2 = v := ⟨_, rfl⟩
  have hT₂' : PermListAt w y₂.mem f (tableF 1 X X) F₁ := by rw [← hF₁]; exact hT₂
  have hF₁hi : F₁ ≤ f + TableW.alloc n (X.length * X.length) := by rw [← hF₁]; exact hfr₂
  have hF₁lo : f ≤ F₁ := by have := hT₂'.1; omega
  have k₂ : ∀ q : Fin (16 + bk C), q.val < 16 → y₂.regs q = y₁.regs q :=
    fun q hq => hout₂ q fun k => tbank_ne C k q hq
  have hres₂' : y₂.regs d3 = f := hres₂
  have keep₂ : ∀ q : Fin (16 + bk C), q.val < 4 → y₂.regs q = x.regs q := by
    intro q hq
    rw [k₂ q (by omega)]
    have e1 : q ≠ one := Fin.ne_of_val_ne (by show q.val ≠ 6; omega)
    have e2 : q ≠ d0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e3 : q ≠ d1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e4 : q ≠ d2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e5 : q ≠ d10 := Fin.ne_of_val_ne (by show q.val ≠ 26; omega)
    subst hy₁; wram_simp
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have hlen : (tableF 1 X X).length = X.length * X.length := length_tableF 1 X X
  wram_exec [hres₂', hF₁, keep₂ pX (by simp), keep₂ nn (by simp), keep₂ beta (by simp),
    keep₂ half (by simp), hnn, hbeta, hhalf]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (NormalClosureW.exec C hw (y₃.comap (nbank C)) (n := n) (f := F₁) (X := X)
      (Y := tableF 1 X X)
      (by show y₃.regs d5 = F₁; subst hy₃; wram_simp)
      (by show y₃.regs d2 = n; subst hy₃; wram_simp)
      (by show y₃.regs d3 = radix w; subst hy₃; wram_simp)
      (by show y₃.regs d4 = w / 2; subst hy₃; wram_simp)
      (by show PermListAt w y₃.mem (y₃.regs d0) X F₁; subst hy₃; wram_simp
          exact (hX.mono_mem m₂).mono hF₁lo)
      (by show PermListAt w y₃.mem (y₃.regs d1) _ F₁; subst hy₃; wram_simp; exact hT₂')
      (by rw [hlen]; exact hfit.of_le (by omega)))
    renamed (nbank_injective C) with y₄ ⟨⟨hL₄, hlo₄, hfr₄, hmem₄, -, -, -, -, -⟩, hout₄⟩
  have k₄ : ∀ q : Fin (16 + bk C), q.val < 16 → y₄.regs q = y₃.regs q :=
    fun q hq => hout₄ q fun k => nbank_ne C k q hq
  obtain ⟨R, hR⟩ : ∃ v, y₄.regs d6 = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₄.regs d5 = v := ⟨_, rfl⟩
  have hL₄' : PermListAt w y₄.mem R (derivedGens O X) F₂ := by
    rw [derivedGens, commGens_eq_tableF, ← hR, ← hF₂]; exact hL₄
  have hF₂hi : F₂ ≤ F₁ + NormalClosureW.alloc C n X.length (X.length * X.length) := by
    rw [← hF₂, ← hlen]; exact hfr₄
  have hF₂lo : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₄
  have hNT : NormalClosureW.time C n X.length (tableF 1 X X).length =
      NormalClosureW.time C n X.length (X.length * X.length) := by rw [hlen]
  wram_exec [hR, hF₂]
  have back : ∀ q : Fin (16 + bk C), q.val < 4 → y₄.regs q = x.regs q := by
    intro q hq
    rw [k₄ q (by omega)]
    have e1 : q ≠ pK := Fin.ne_of_val_ne (by show q.val ≠ 7; omega)
    have e2 : q ≠ frontier := Fin.ne_of_val_ne (by show q.val ≠ 4; omega)
    have e3 : q ≠ d0 := Fin.ne_of_val_ne (by show q.val ≠ 16; omega)
    have e4 : q ≠ d1 := Fin.ne_of_val_ne (by show q.val ≠ 17; omega)
    have e5 : q ≠ d2 := Fin.ne_of_val_ne (by show q.val ≠ 18; omega)
    have e6 : q ≠ d3 := Fin.ne_of_val_ne (by show q.val ≠ 19; omega)
    have e7 : q ≠ d4 := Fin.ne_of_val_ne (by show q.val ≠ 20; omega)
    have e8 : q ≠ d5 := Fin.ne_of_val_ne (by show q.val ≠ 21; omega)
    subst hy₃; wram_simp
    exact keep₂ q hq
  refine ⟨by wram_simp; exact hL₄', by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    by wram_simp [back pX (by simp)], by wram_simp [back nn (by simp), hnn],
    by wram_simp [back beta (by simp), hbeta], by wram_simp [back half (by simp), hhalf]⟩
  wram_simp
  rw [hmem₄ a (by omega), em₃, m₂ a ha]

/-- **The derived subgroup on renamed registers.** -/
theorem exec_rename (C : MembershipCode O) {r w : ℕ} (gr : Fin (16 + bk C) → Fin r)
    (hgr : gr.Injective) (hw : 2 ≤ w) (x : Data r) {n f : ℕ} {X : List (Equiv.Perm (Fin n))}
    (hf : x.regs (gr frontier) = f) (hnn : x.regs (gr nn) = n)
    (hbeta : x.regs (gr beta) = radix w) (hhalf : x.regs (gr half) = w / 2)
    (hX : PermListAt w x.mem (x.regs (gr pX)) X f) (hfit : Fits w (f + alloc C n X.length)) :
    ∃ y, ExecWithin w ((program C).rename gr) x y (time C n X.length) ∧
      PermListAt w y.mem (y.regs (gr res)) (derivedGens O X) (y.regs (gr frontier)) ∧
      f ≤ y.regs (gr frontier) ∧ y.regs (gr frontier) ≤ f + alloc C n X.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (gr pX) = x.regs (gr pX) ∧ y.regs (gr nn) = n ∧ y.regs (gr beta) = radix w ∧
      y.regs (gr half) = w / 2 ∧ ∀ j, (∀ k, gr k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hgr (exec C hw (x.comap gr) hf hnn hbeta hhalf hX hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end DerivedW

end ShortestVectorLIP.WordRAM.KL90W
