import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Multiword
import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Multi-word natural numbers on the word RAM: representation and conventions

The algorithm handles numbers of `2^{O(n)} poly(b)` bits on a word RAM of width
`w ≥ k (n + log b + 1)`, so numbers span many words. This module fixes how a natural number is
stored, and the conventions shared by all multi-word routines of `SingleExponentialLIP/WordRAM`.

## Representation

The digits are the half-word digits of cslib-frontier's multiword arithmetic: base
`β = radix w = 2^{⌊w/2⌋}`, so that a product of two digits plus two digits fits a word
(`Cslib.WordRAM.Multiword.limb_update_fits`). A number `N` is stored at address `p` as the block

`mem p = ℓ`, `mem (p + 1 + i) = dᵢ` for `i < ℓ`,

where `d₀, …, d_{ℓ-1}` are the base-`β` digits of `N`, least significant first, without leading
zeros: `Nat.digits β N` (`Holds`). The representation is canonical, `ℓ = digitLen w N`, and
`N = 0` is the block `[0]`. The block occupies `[p, p + 1 + ℓ)` (`blockEnd`).

## Conventions for routines

* **Allocation.** Routines never modify memory below the *frontier* (a register holding the
  first free address); they write their results as fresh blocks at the frontier and advance it.
  Every live number therefore stays valid (`Holds.of_eqOn`), and memory used is bounded by the
  instructions executed.
* **Radix.** Routines read `β` from a register holding `radix w` (computed once by the caller,
  for instance with `Cslib.WordRAM.Multiword.LimbUpdate.setup`).
* **Costs** are stated in digit counts; `digitLen_le_log` converts them into bit lengths, which
  do not depend on the word size, as the headline bound requires.
* **Width.** Routines assume `2 ≤ w` and that every address they touch fits a word.

## Main definitions

* `SingleExponentialLIP.WordRAM.digitsOf`, `digitLen`: the base-`radix w` digits of `N`.
* `SingleExponentialLIP.WordRAM.Holds`: the block at `p` stores `N`.
* `SingleExponentialLIP.WordRAM.blockEnd`: the first address after the block.

## Main results

* `Holds.of_eqOn`: the frame property.
* `Holds.unique`: a block stores at most one number.
* `Holds.of_digits`: building a block from a digit list without leading zeros.
* `digitLen_le_log`: `ℓ ≤ ⌊log₂ N⌋ + 1`, uniformly in the width.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-- The base-`radix w` digits of `N`, least significant first, without leading zeros. -/
def digitsOf (w N : ℕ) : List ℕ := Nat.digits (radix w) N

/-- The number of base-`radix w` digits of `N`. -/
def digitLen (w N : ℕ) : ℕ := (digitsOf w N).length

/-- The block at address `p` stores `N`: its first cell holds the digit count and the following
cells hold the digits of `N`, least significant first. -/
def Holds (w : ℕ) (m : ℕ → ℕ) (p N : ℕ) : Prop :=
  m p = digitLen w N ∧ ∀ i < digitLen w N, m (p + 1 + i) = (digitsOf w N).getD i 0

/-- The first address after the block of `N` at `p`. -/
def blockEnd (w p N : ℕ) : ℕ := p + 1 + digitLen w N

@[simp] theorem digitsOf_zero (w : ℕ) : digitsOf w 0 = [] := by simp [digitsOf]

@[simp] theorem digitLen_zero (w : ℕ) : digitLen w 0 = 0 := by simp [digitLen]

theorem ofDigits_digitsOf (w N : ℕ) : Nat.ofDigits (radix w) (digitsOf w N) = N :=
  Nat.ofDigits_digits _ _

/-- Every digit is below the radix. -/
theorem lt_radix_of_mem_digitsOf {w N d : ℕ} (hw : 2 ≤ w) (hd : d ∈ digitsOf w N) :
    d < radix w :=
  Nat.digits_lt_base (one_lt_radix hw) hd

theorem getD_digitsOf_lt_radix {w : ℕ} (hw : 2 ≤ w) (N i : ℕ) :
    (digitsOf w N).getD i 0 < radix w := by
  rcases lt_or_ge i (digitsOf w N).length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact lt_radix_of_mem_digitsOf hw (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]
    exact Nat.zero_lt_of_lt (one_lt_radix hw)

/-- The digit count is at most the bit length `⌊log₂ N⌋ + 1`, for every width `w ≥ 2`. -/
theorem digitLen_le_log {w : ℕ} (hw : 2 ≤ w) (N : ℕ) : digitLen w N ≤ Nat.log 2 N + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [digitLen, digitsOf, Nat.length_digits _ _ (one_lt_radix hw) hN.ne']
    exact Nat.succ_le_succ (Nat.log_anti_left (by norm_num) (one_lt_radix hw))

theorem digitLen_pos {w N : ℕ} (hw : 2 ≤ w) (hN : 0 < N) : 0 < digitLen w N := by
  rw [digitLen, digitsOf, Nat.length_digits _ _ (one_lt_radix hw) hN.ne']
  exact Nat.succ_pos _

/-- **Frame.** A block stays valid when the memory is unchanged on it. -/
theorem Holds.of_eqOn {w : ℕ} {m m' : ℕ → ℕ} {p N : ℕ} (h : Holds w m p N)
    (hmm' : ∀ a, p ≤ a → a < blockEnd w p N → m' a = m a) : Holds w m' p N := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hmm' p le_rfl (by unfold blockEnd; omega), h0]
  · rw [hmm' (p + 1 + i) (by omega) (by unfold blockEnd; omega), h1 i hi]

/-- A block stores at most one number. -/
theorem Holds.unique {w : ℕ} {m : ℕ → ℕ} {p N N' : ℕ} (h : Holds w m p N)
    (h' : Holds w m p N') : N = N' := by
  obtain ⟨h0, h1⟩ := h
  obtain ⟨h0', h1'⟩ := h'
  have hlen : digitLen w N = digitLen w N' := h0.symm.trans h0'
  have hdig : digitsOf w N = digitsOf w N' := by
    apply List.ext_getElem hlen
    intro i hi hi'
    have e1 := h1 i hi
    have e2 := h1' i (hlen ▸ hi)
    rw [List.getD_eq_getElem _ _ hi] at e1
    rw [List.getD_eq_getElem _ _ hi'] at e2
    exact e1.symm.trans e2
  rw [← ofDigits_digitsOf w N, ← ofDigits_digitsOf w N', hdig]

/-- **Building a block.** If the memory holds a digit list without leading zeros, all of whose
digits are below the radix, then the block stores the number with these digits. -/
theorem Holds.of_digits {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p : ℕ} (ds : List ℕ)
    (hlt : ∀ d ∈ ds, d < radix w) (hlast : ∀ h : ds ≠ [], ds.getLast h ≠ 0)
    (h0 : m p = ds.length) (h1 : ∀ i < ds.length, m (p + 1 + i) = ds.getD i 0) :
    Holds w m p (Nat.ofDigits (radix w) ds) := by
  have hds : digitsOf w (Nat.ofDigits (radix w) ds) = ds :=
    Nat.digits_ofDigits _ (one_lt_radix hw) ds hlt hlast
  refine ⟨?_, fun i hi => ?_⟩
  · rw [h0, digitLen, hds]
  · rw [digitLen, hds] at hi
    rw [h1 i hi, hds]

/-- The empty block stores `0`. -/
theorem holds_zero {w : ℕ} {m : ℕ → ℕ} {p : ℕ} (h : m p = 0) : Holds w m p 0 :=
  ⟨by rw [h, digitLen_zero], fun i hi => by simp at hi⟩

/-! ### Allocating zero -/

namespace NatZero

/-- The frontier: the first free address. -/
abbrev frontier : Fin 4 := 0
/-- The result: the address of the new block. -/
abbrev result : Fin 4 := 1
/-- Constant zero. -/
abbrev zero : Fin 4 := 2
/-- Constant one. -/
abbrev one : Fin 4 := 3

/-- Allocate the block `[0]` storing `0` at the frontier. -/
def program : Code .standard 4 := ram[
  zero ← #0; one ← #1; result ← frontier; *frontier ← zero; frontier ← frontier + one ]

/-- **Zero.** The program stores `0` in a fresh one-cell block at the frontier, within
`5` instructions, leaving all other memory unchanged. -/
theorem exec {w : ℕ} (x : Data 4) {f : ℕ} (hf : x.regs frontier = f) (hfit : Fits w (f + 1)) :
    ∃ y, ExecWithin w program x y 5 ∧ y.regs result = f ∧ y.regs frontier = f + 1 ∧
      Holds w y.mem f 0 ∧ (∀ a, a ≠ f → y.mem a = x.mem a) := by
  unfold program
  wram_exec [hf]
  wram_simp [hf, Data.write_mem, Data.set_mem]
  refine ⟨holds_zero (by simp), fun a ha => ?_⟩
  rw [Function.update_of_ne ha]

end NatZero

end SingleExponentialLIP.WordRAM
