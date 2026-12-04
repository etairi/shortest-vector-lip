import ShortestVectorLIP.WordRAM.Bab16.WWalk
import ShortestVectorLIP.WordRAM.Bignum.Shift
import ShortestVectorLIP.WordRAM.Bignum.Compare
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# [Bab16], route A, stage 2: words and blocks

Conversions between words and multi-word blocks (`docs/notes/Bab16-comp-handoff.md`, §3), used for
counts and indices: the sizes of arrays and lengths of lists are words (their cells lie below the
frontier), while the cost language's natural numbers are blocks.

* `toWordC`: the block at `t9`, whose value fits a word, as a word in `t8` (Horner's rule from the
  top digit; `toWordC_spec`).
* `ofWordC`: the word in `t9` as a fresh block at the frontier, its address in `t8` (the library
  routine `NatOfWord` in the scratch bank; `ofWordC_spec`).
* `cmpC`: the comparison code (`0`, `1`, `2`) of the blocks at `k0` and `k1`, in `t8` (the library
  routine `NatCmp`; `cmpC_spec`).

The scratch bank `k0, …, k15` holds the registers of the library routines (`natBank`); every
register from `16` on is outside it. No numbered lemma of the paper corresponds to this file; it
serves the removal of the cited algorithm [Bab16].
-/

namespace ShortestVectorLIP.WordRAM.Bab16

open Cslib.WordRAM Cslib.WordRAM.Multiword GraphIso.Cost

/-- Simplify the register and memory reads of a goal (with the given lemmas), then try `omega`. -/
syntax "wfin" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| wfin) => `(tactic| ((try wram_simp) <;> (try omega)))
  | `(tactic| wfin [$ls,*]) => `(tactic| ((try wram_simp [$ls,*]) <;> (try omega)))

/-! ### The scratch bank -/

/-- Bank register `0`. -/
abbrev k0 : Fin R := 0
/-- Bank register `1`. -/
abbrev k1 : Fin R := 1
/-- Bank register `2`. -/
abbrev k2 : Fin R := 2
/-- Bank register `3`. -/
abbrev k3 : Fin R := 3
/-- Bank register `4`. -/
abbrev k4 : Fin R := 4

/-- The scratch bank of `k ≤ 16` registers: the registers `0, …, k - 1`. -/
def bank {k : ℕ} (h : k ≤ R) : Fin k → Fin R := Fin.castLE h

theorem bank_injective {k : ℕ} (h : k ≤ R) : (bank h).Injective := Fin.castLE_injective h

/-- Registers from `16` on lie outside a bank of at most `16` registers. -/
theorem bank_ne {k : ℕ} (h : k ≤ R) (hk : k ≤ 16) {j : Fin R} (hj : 16 ≤ j.val) (i : Fin k) :
    bank h i ≠ j := by
  intro hij
  have h1 := congrArg Fin.val hij
  rw [bank, Fin.val_castLE] at h1
  have := i.2
  omega

/-- A register from `16` on differs from every bank register. -/
theorem ne_bank {j : Fin R} (hj : 16 ≤ j.val) (k : Fin R) (hk : k.val < 16 := by decide) :
    j ≠ k := by
  intro h
  rw [h] at hj
  omega

/-! ### A block as a word -/

/-- The block at `t9` as a word in `t8`, by Horner's rule from the top digit (`t7` counts the
digits left, `t6`, `t5` scratch). -/
def toWordC : Code .standard R := ram[
  t7 ← *t9; t8 ← #0;
  while zero < t7 do [ t6 ← t9 + t7; t5 ← *t6; t8 ← t8 * beta; t8 ← t8 + t5; t7 ← t7 - one ] ]

/-- The loop invariant of `toWordC`: `i` digits left, the value of the top digits in `t8`. -/
private def ToWordInv (w p N : ℕ) (m : ℕ → ℕ) (x y : Data R) : Prop :=
  y.mem = m ∧ y.regs t9 = p ∧ y.regs t7 ≤ digitLen w N ∧ y.regs t8 = N / radix w ^ y.regs t7 ∧
    ∀ j, j ≠ t5 → j ≠ t6 → j ≠ t7 → j ≠ t8 → y.regs j = x.regs j

/-- **A block as a word.** If the block at `t9` stores `N` below the frontier and `N` fits a
word, then `toWordC` leaves `N` in `t8`, within `7 ℓ + 4` instructions for the digit count `ℓ`,
without changing memory or registers other than `t5, …, t8`. -/
theorem toWordC_spec {w : ℕ} (hw : 2 ≤ w) {x : Data R} {N : ℕ} (hg : Glob w x)
    (hN : NatAt w x.mem (x.regs t9) N (x.regs frontier)) (hfitN : Fits w N)
    (hfit : Fits w (x.regs frontier)) :
    ∃ y, ExecWithin w toWordC x y (7 * digitLen w N + 4) ∧ y.regs t8 = N ∧ y.mem = x.mem ∧
      ∀ j, j ≠ t5 → j ≠ t6 → j ≠ t7 → j ≠ t8 → y.regs j = x.regs j := by
  obtain ⟨hb, ho, hz, -⟩ := hg
  obtain ⟨p, hp⟩ : ∃ p, x.regs t9 = p := ⟨_, rfl⟩
  rw [hp] at hN
  obtain ⟨hH, hend⟩ := hN
  have hH' := (holds_iff hw).1 hH
  have hβ := one_lt_radix hw
  unfold toWordC
  wram_exec [hp, hH.1]
  refine WP.name fun x₀ hx₀ => ?_
  have hI₀ : ToWordInv w p N x.mem x x₀ := by
    subst hx₀
    refine ⟨rfl, by wram_simp [hp], by wram_simp [le_refl], ?_,
      fun j h5 h6 h7 h8 => by wram_simp⟩
    wram_simp
    exact ((Nat.div_eq_zero_iff_lt (Nat.pow_pos (by omega))).2
      (lt_radix_pow_digitLen hw N)).symm
  have hstep : ∀ y, ToWordInv w p N x.mem x y → (Cond.lt zero t7).Holds y →
      ∃ z, ExecWithin w ram[ t6 ← t9 + t7; t5 ← *t6; t8 ← t8 * beta; t8 ← t8 + t5;
        t7 ← t7 - one ] y z 5 ∧ ToWordInv w p N x.mem x z ∧ z.regs t7 < y.regs t7 := by
    intro y ⟨hym, hyp, hyi, hyv, hyr⟩ hc
    have hyz : y.regs zero = 0 := by rw [hyr zero (by decide) (by decide) (by decide) (by decide),
      hz]
    have hyo : y.regs one = 1 := by rw [hyr one (by decide) (by decide) (by decide) (by decide),
      ho]
    have hyb : y.regs beta = radix w := by
      rw [hyr beta (by decide) (by decide) (by decide) (by decide), hb]
    obtain ⟨i, hi⟩ : ∃ i, y.regs t7 = i := ⟨_, rfl⟩
    rw [hi] at hyi hyv
    have hi0 : 0 < i := by simp only [Cond.holds_lt, hyz, hi] at hc; exact hc
    have hdig : x.mem (p + 1 + (i - 1)) = N / radix w ^ (i - 1) % radix w :=
      hH'.2 (i - 1) (by omega)
    have haddr : p + i = p + 1 + (i - 1) := by omega
    have hsplit : N / radix w ^ (i - 1) = N / radix w ^ i * radix w +
        N / radix w ^ (i - 1) % radix w := by
      have h := (Nat.div_add_mod (N / radix w ^ (i - 1)) (radix w)).symm
      rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel hi0] at h
      rw [mul_comm]
      exact h
    have hle1 : N / radix w ^ (i - 1) ≤ N := Nat.div_le_self _ _
    have hf1 : Fits w (p + i) := hfit.of_le (by unfold blockEnd at hend; omega)
    have hf2 : Fits w (N / radix w ^ i * radix w) := hfitN.of_le (by omega)
    have hf3 : Fits w (N / radix w ^ (i - 1)) := hfitN.of_le hle1
    have hf4 : Fits w (i - 1) := hfit.of_le (by unfold blockEnd at hend; omega)
    wram_exec [hyp, hi, hym, hyb, hyv, hyo, haddr, hdig]
    refine ⟨⟨by wram_simp [hym], by wram_simp [hyp], by wram_simp; omega, ?_, ?_⟩, ?_⟩
    · wram_simp
      exact hsplit.symm
    · intro j h5 h6 h7 h8
      wram_simp [hyr j h5 h6 h7 h8]
    · wram_simp
      omega
  have h07 : x₀.regs t7 = digitLen w N := by subst hx₀; wram_simp
  obtain ⟨y, hrun, ⟨hym, -, -, hyv, hyr⟩, hc⟩ := ExecWithin.loop_invariant
    (ToWordInv w p N x.mem x) (fun y => y.regs t7) hstep hI₀
  rw [h07] at hrun
  have hyz : y.regs zero = 0 := by rw [hyr zero (by decide) (by decide) (by decide) (by decide), hz]
  have hy7 : y.regs t7 = 0 := by simp only [Cond.holds_lt, hyz] at hc; omega
  refine WP.of_execWithin hrun ⟨by omega, ?_, hym, fun j h5 h6 h7 h8 => hyr j h5 h6 h7 h8⟩
  rw [hyv, hy7, pow_zero, Nat.div_one]

/-! ### A word as a block -/

/-- The bank map of `NatOfWord`. -/
abbrev bank10 : Fin 10 → Fin R := bank (by decide)

/-- The word in `t9` as a fresh block at the frontier, its address in `t8`. -/
def ofWordC : Code .standard R := ram[
  k0 ← t9; k1 ← beta; k2 ← frontier; ⟪NatOfWord.program.rename bank10⟫; t8 ← k3;
  frontier ← k2 ]

/-- **A word as a block.** `ofWordC` writes the word `v` of `t9` as a block at the frontier `f`,
its address in `t8`, within `40` instructions, advancing the frontier by at most `4`. -/
theorem ofWordC_spec {w : ℕ} (hw : 2 ≤ w) {x : Data R} {v : ℕ} (hg : Glob w x)
    (hv : x.regs t9 = v) (hfitv : Fits w v) (hfit : Fits w (x.regs frontier + 4)) :
    ∃ y, ExecWithin w ofWordC x y 40 ∧ y.regs t8 = x.regs frontier ∧
      NatAt w y.mem (x.regs frontier) v (y.regs frontier) ∧
      x.regs frontier < y.regs frontier ∧ y.regs frontier ≤ x.regs frontier + 4 ∧
      (∀ a < x.regs frontier, y.mem a = x.mem a) ∧
      ∀ j : Fin R, 16 ≤ j.val → j ≠ t8 → j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨hb, -, -, -⟩ := hg
  obtain ⟨f, hf⟩ : ∃ f, x.regs frontier = f := ⟨_, rfl⟩
  rw [hf] at hfit ⊢
  have hd3 := digitLen_le_three hw hfitv
  unfold ofWordC
  wram_exec [hv, hb, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (NatOfWord.exec hw (y₁.comap bank10) (f := f)
    (by show y₁.regs k1 = radix w; subst hy₁; wram_simp)
    (by show y₁.regs k2 = f; subst hy₁; wram_simp)
    (by show Fits w (y₁.regs k0); subst hy₁; wram_simp; exact hfitv)
    (by show Fits w (f + NatOfWord.alloc (digitLen w (y₁.regs k0)))
        subst hy₁; wram_simp; exact hfit.of_le (by unfold NatOfWord.alloc; omega)))
    renamed (bank_injective (k := 10) (by decide)) with
    y ⟨⟨hres, hH, hlo, hhi, hmem, -, -⟩, hout⟩
  have hk0 : y₁.regs (bank10 NatOfWord.vv) = v := by show y₁.regs k0 = v; subst hy₁; wram_simp
  rw [hk0] at hH hlo hhi ⊢
  replace hres : y.regs k3 = f := hres
  replace hlo : blockEnd w f v ≤ y.regs k2 := hlo
  replace hhi : y.regs k2 ≤ f + NatOfWord.alloc (digitLen w v) := hhi
  wram_exec [hres]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold NatOfWord.time
    omega
  · wram_simp [hres]
  · wram_simp
    exact ⟨hH, hlo⟩
  · wram_simp
    unfold blockEnd at hlo
    omega
  · wram_simp
    unfold NatOfWord.alloc at hhi
    omega
  · intro a ha
    wram_simp [hmem a ha, em₁]
  · intro j hj h8 hfr
    have h1 := hout j (bank_ne (by decide) (by decide) hj)
    have e0 := ne_bank hj k0
    have e1 := ne_bank hj k1
    have e2 := ne_bank hj k2
    wram_simp [h1, hy₁]

/-! ### Comparison -/

/-- The bank map of `NatCmp`. -/
abbrev bank12 : Fin 12 → Fin R := bank (by decide)

/-- The comparison code of the blocks at `k0` and `k1` in `t8`: `0` if the first is smaller, `1`
if they are equal, `2` otherwise. -/
def cmpC : Code .standard R := ram[
  k2 ← beta; k3 ← frontier; ⟪NatCmp.program.rename bank12⟫; t8 ← k4 ]

/-- **Comparison.** For blocks of `A` at `k0` and `B` at `k1` below the frontier, `cmpC` leaves
the comparison code in `t8`, within `6 (ℓ_A + ℓ_B) + 14` instructions, without changing memory or
the registers from `16` on other than `t8`. -/
theorem cmpC_spec {w : ℕ} (hw : 2 ≤ w) {x : Data R} {A B : ℕ}
    (hA : NatAt w x.mem (x.regs k0) A (x.regs frontier))
    (hB : NatAt w x.mem (x.regs k1) B (x.regs frontier)) (hfit : Fits w (x.regs frontier)) :
    ∃ y, ExecWithin w cmpC x y (6 * (digitLen w A + digitLen w B) + 14) ∧
      y.regs t8 = (if A < B then 0 else if A = B then 1 else 2) ∧ y.mem = x.mem ∧
      ∀ j : Fin R, 16 ≤ j.val → j ≠ t8 → y.regs j = x.regs j := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs k0 = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs k1 = p := ⟨_, rfl⟩
  rw [hpA] at hA
  rw [hpB] at hB
  unfold cmpC
  wram_exec
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (NatCmp.exec hw (y₁.comap bank12) (A := A) (B := B)
    (by show Holds w y₁.mem (y₁.regs k0) A; rw [em₁]; subst hy₁; wram_simp [hpA]; exact hA.1)
    (by show Holds w y₁.mem (y₁.regs k1) B; rw [em₁]; subst hy₁; wram_simp [hpB]; exact hB.1)
    (by show Fits w (blockEnd w (y₁.regs k0) A); subst hy₁; wram_simp [hpA]
        exact hfit.of_le hA.2)
    (by show Fits w (blockEnd w (y₁.regs k1) B); subst hy₁; wram_simp [hpB]
        exact hfit.of_le hB.2))
    renamed (bank_injective (k := 12) (by decide)) with
    y ⟨⟨hord, hmem, -, -, -, -⟩, hout⟩
  replace hord : y.regs k4 = (if A < B then 0 else if A = B then 1 else 2) := hord
  wram_exec [hord]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold NatCmp.time
    omega
  · wram_simp [hord]
  · wram_simp [hmem, em₁]
  · intro j hj h8
    have h1 := hout j (bank_ne (by decide) (by decide) hj)
    have e2 := ne_bank hj k2
    have e3 := ne_bank hj k3
    wram_simp [h1, hy₁]

end ShortestVectorLIP.WordRAM.Bab16
