import SingleExponentialLIP.WordRAM.Numbers
import SingleExponentialLIP.WordRAM.Bignum.Compare
import SingleExponentialLIP.WordRAM.Bignum.Add
import SingleExponentialLIP.WordRAM.Bignum.Sub
import SingleExponentialLIP.WordRAM.Bignum.Mul
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Signed multi-word integers on the word RAM

Arithmetic on integers stored as in `SingleExponentialLIP.WordRAM.IntAt` (`WordRAM/Numbers.lean`):
the cell `p` holds the sign, `1` for a negative integer and `0` otherwise (so `0` has sign `0`),
and the canonical block of the magnitude `|z|` follows at `p + 1`. Every routine that produces an
integer writes it as a fresh integer at the frontier `f`, the sign cell at `f` and the magnitude
block at `f + 1`, and follows the allocation discipline of `Bignum/Basic.lean`: memory below `f` is
unchanged and the frontier advances past the result.

The magnitudes are computed by the natural-number routines `NatCopy`, `NatCmp` (`Compare.lean`),
`NatAdd` (`Add.lean`), `NatSub` (`Sub.lean`) and `NatMul` (`Mul.lean`). They run in a bank of low
registers (`natBank`): the arguments are copied into the bank (for a routine that allocates, the
frontier `f + 1`), the routine is called through `Code.rename` (`ExecWithin.rename_post`,
`wram_call`), and its results are read back from the bank. The integer routines keep their own
registers above the bank, which the calls leave unchanged. The sign cell at `f` is written before
the call (`IntOfNat`, `IntNeg`) or after it (`IntAdd`, `IntSub`, `IntMul`); the natural-number
routines never write below their frontier `f + 1`, so either order leaves both parts intact.

* `IntOfNat`: `(A : ℤ)` for a natural number `A`: the sign `0` and a copy of the block of `A`.
* `IntNeg`: `-z`: a copy of the magnitude, with sign `min(ℓ, 1) - s` for the sign `s` and the digit
  count `ℓ` of `|z|`, which flips the sign unless `z = 0`.
* `IntAdd`: `z₁ + z₂`. Its part `IntAdd.core` adds the integers given by sign registers and
  magnitudes: for equal signs it adds the magnitudes and keeps the sign; for different signs it
  compares the magnitudes (`NatCmp`) and subtracts the smaller from the larger (`NatSub`), with the
  sign of the larger, or sign `0` if they are equal.
* `IntSub`: `z₁ - z₂`, as `IntAdd.core` with the sign of `z₂` read into a register and flipped
  there; `z₂` is not copied. For `z₂ = 0` the flipped sign `1` is not canonical, and
  `IntAdd.core_exec` needs only the first operand to be canonical.
* `IntCmp`: `0`, `1` or `2` in a register for `z₁ < z₂`, `z₁ = z₂`, `z₁ > z₂`, decided by the signs
  and, for equal signs, by a comparison of the magnitudes, in reverse order for negative integers.
  Memory is unchanged.
* `IntMul`: `z₁ z₂`, with magnitude `|z₁| |z₂|` (`NatMul`) and sign `1` exactly when the signs
  differ and the product is nonzero, computed without branches from the two signs and the digit
  count of the product.

Integers are the numerators of the rationals of `RatAt`, and so of the entries of the rational
matrices with which the algorithm of the paper is to be run on the word RAM. No numbered lemma of
the paper corresponds to this file.

## Main definitions

* `natBank`: the low registers in which the natural-number routines run.
* `signed s N`: the integer with sign cell `s` and magnitude `N`.
* `IntOfNat.program`, `IntNeg.program`, `IntAdd.program`, `IntSub.program`, `IntCmp.program`,
  `IntMul.program`, with their instruction bounds `time` and allocations `alloc`.

## Main results

* `IntAt.of_natAt`, `NatAt.update_of_lt`: assembling an integer from its sign cell and the block of
  its magnitude.
* `natAbs_signed_add_same`, `natAbs_signed_add_of_lt`, `natAbs_signed_add_of_eq`,
  `natAbs_signed_add_of_gt`: magnitude and sign of a sum, by the signs and the order of the
  magnitudes.
* `IntOfNat.exec`, `IntNeg.exec`, `IntAdd.exec`, `IntSub.exec`, `IntCmp.exec`, `IntMul.exec`, and
  their `exec_rename` forms on injectively renamed registers.
* `IntAdd.core_exec`: the addition of two integers given by sign registers and magnitude blocks.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### The subroutine bank -/

/-- The registers `0, …, k - 1` of a file of `n ≥ k` registers, in which the integer routines
run the natural-number routines. -/
def natBank {k n : ℕ} (h : k ≤ n) : Fin k → Fin n := Fin.castLE h

theorem natBank_injective {k n : ℕ} (h : k ≤ n) : (natBank h).Injective :=
  Fin.castLE_injective h

/-- A register at or above `k` lies outside the bank. -/
theorem natBank_ne {k n : ℕ} (h : k ≤ n) {j : Fin n} (hj : k ≤ j.val) (i : Fin k) :
    natBank h i ≠ j := by
  intro hij
  have h1 := congrArg Fin.val hij
  rw [natBank, Fin.val_castLE] at h1
  omega

/-! ### Signs and magnitudes -/

/-- A number has no digits exactly when it is `0`. -/
theorem digitLen_eq_zero_iff {w N : ℕ} (hw : 2 ≤ w) : digitLen w N = 0 ↔ N = 0 := by
  constructor
  · intro h
    by_contra hN
    have := digitLen_pos hw (Nat.pos_of_ne_zero hN)
    omega
  · rintro rfl
    exact digitLen_zero w

/-- The integer with sign cell `s` and magnitude `N`: `-N` if `s = 1`, and `N` otherwise. -/
def signed (s N : ℕ) : ℤ := if s = 1 then -(N : ℤ) else N

/-- An integer is its magnitude with its sign cell. -/
theorem signed_sign_natAbs (z : ℤ) : signed (if z < 0 then 1 else 0) z.natAbs = z := by
  unfold signed
  by_cases h : z < 0
  · rw [ite_eq_left h, ite_eq_left rfl]
    omega
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    omega

/-- Flipping the sign cell of `z` gives `-z`. For `z = 0` the flipped cell `1` is not the
canonical sign of `-z = 0`, but `signed 1 0 = 0` still holds. -/
theorem signed_flip_natAbs (z : ℤ) : signed (1 - if z < 0 then 1 else 0) z.natAbs = -z := by
  unfold signed
  by_cases h : z < 0
  · rw [ite_eq_left h, ite_eq_right (by omega)]
    omega
  · rw [ite_eq_right h, ite_eq_left rfl]
    omega

/-- A sign cell is `0` or `1`. -/
theorem signCell_le_one {z : ℤ} {s : ℕ} (hs : (if z < 0 then 1 else 0) = s) : s ≤ 1 := by
  subst hs
  split_ifs <;> omega

/-- The sign cell `1` marks a negative integer, whose magnitude is positive. -/
theorem natAbs_pos_of_signCell_eq_one {z : ℤ} {s : ℕ} (hs : (if z < 0 then 1 else 0) = s)
    (h1 : s = 1) : 0 < z.natAbs := by
  subst h1
  by_cases hz : z < 0
  · omega
  · rw [ite_eq_right hz] at hs
    omega

/-- **Equal signs.** The magnitudes add and the sign is kept, provided that a negative sign comes
with a positive magnitude. -/
theorem natAbs_signed_add_same {s A B : ℕ} (hs : s ≤ 1) (hA : s = 1 → 0 < A) :
    (signed s A + signed s B).natAbs = A + B ∧
      (if signed s A + signed s B < 0 then 1 else 0) = s := by
  unfold signed
  split_ifs <;> omega

/-- **Different signs, the second magnitude larger.** The magnitude is `B - A` and the sign is
the second one. -/
theorem natAbs_signed_add_of_lt {s t A B : ℕ} (hs : s ≤ 1) (ht : t ≤ 1) (hst : s ≠ t)
    (hAB : A < B) :
    (signed s A + signed t B).natAbs = B - A ∧
      (if signed s A + signed t B < 0 then 1 else 0) = t := by
  unfold signed
  split_ifs <;> omega

/-- **Different signs, equal magnitudes.** The sum is `0`. -/
theorem natAbs_signed_add_of_eq {s t A : ℕ} (hs : s ≤ 1) (ht : t ≤ 1) (hst : s ≠ t) :
    (signed s A + signed t A).natAbs = A - A ∧
      (if signed s A + signed t A < 0 then 1 else 0) = 0 := by
  unfold signed
  split_ifs <;> omega

/-- **Different signs, the first magnitude larger.** The magnitude is `A - B` and the sign is
the first one. -/
theorem natAbs_signed_add_of_gt {s t A B : ℕ} (hs : s ≤ 1) (ht : t ≤ 1) (hst : s ≠ t)
    (hAB : B < A) :
    (signed s A + signed t B).natAbs = A - B ∧
      (if signed s A + signed t B < 0 then 1 else 0) = s := by
  unfold signed
  split_ifs <;> omega

/-- The sign cell of `-z` is `min(ℓ, 1) - s`, written `ℓ - (ℓ - 1) - s`, for the sign cell `s`
and the digit count `ℓ` of `|z|`. -/
theorem neg_signCell_eq {w : ℕ} (hw : 2 ≤ w) {z : ℤ} {s ℓ : ℕ} (hs : (if z < 0 then 1 else 0) = s)
    (hℓ : digitLen w z.natAbs = ℓ) : ℓ - (ℓ - 1) - s = if -z < 0 then 1 else 0 := by
  have h0 : ℓ = 0 ↔ z = 0 := by rw [← hℓ, digitLen_eq_zero_iff hw, Int.natAbs_eq_zero]
  split_ifs at hs ⊢ <;> omega

/-- The sign cell of `z₁ z₂` is `(|s₁ - s₂| + min(ℓ, 1)) - 1`, written with truncated
subtractions, for the sign cells `s₁`, `s₂` of `z₁`, `z₂` and the digit count `ℓ` of the
product of the magnitudes: it is `1` exactly when the signs differ and the product is nonzero. -/
theorem mul_signCell_eq {z₁ z₂ : ℤ} {s₁ s₂ ℓ : ℕ} (h₁ : (if z₁ < 0 then 1 else 0) = s₁)
    (h₂ : (if z₂ < 0 then 1 else 0) = s₂) (hℓ : ℓ = 0 ↔ z₁ * z₂ = 0) :
    s₁ - s₂ + (s₂ - s₁) + (ℓ - (ℓ - 1)) - 1 = if z₁ * z₂ < 0 then 1 else 0 := by
  simp only [mul_neg_iff]
  rw [mul_eq_zero] at hℓ
  split_ifs at h₁ h₂ ⊢ <;> omega

/-- The code of the order of `c` and `d` is that of `a` and `b` when the comparisons agree. -/
private theorem ord_code_congr {a b : ℕ} {c d : ℤ} (hlt : a < b ↔ c < d) (heq : a = b ↔ c = d) :
    (if a < b then 0 else if a = b then 1 else 2) =
      (if c < d then 0 else if c = d then 1 else 2 : ℕ) := by
  by_cases h₁ : a < b
  · rw [ite_eq_left h₁, ite_eq_left (hlt.1 h₁)]
  · rw [ite_eq_right h₁, ite_eq_right (mt hlt.2 h₁)]
    by_cases h₂ : a = b
    · rw [ite_eq_left h₂, ite_eq_left (heq.1 h₂)]
    · rw [ite_eq_right h₂, ite_eq_right (mt heq.2 h₂)]

/-- **Assembling an integer** from its sign cell and the block of its magnitude. -/
theorem IntAt.of_natAt {w : ℕ} {m : ℕ → ℕ} {p f N : ℕ} {z : ℤ}
    (hs : m p = if z < 0 then 1 else 0) (hN : z.natAbs = N) (h : NatAt w m (p + 1) N f) :
    IntAt w m p z f := by
  subst hN
  exact ⟨hs, h⟩

/-- A write below a block keeps it valid. -/
theorem NatAt.update_of_lt {w : ℕ} {m : ℕ → ℕ} {p N f a v : ℕ} (h : NatAt w m p N f)
    (ha : a < p) : NatAt w (Function.update m a v) p N f :=
  ⟨h.1.of_eqOn fun _ hb _ => Function.update_of_ne (by omega) _ _, h.2⟩

/-! ### From a natural number -/

namespace IntOfNat

/-- The source pointer of the copy (bank register `NatCopy.pa`). -/
abbrev copyPa : Fin 17 := 0
/-- The radix of the copy (bank register `NatCopy.beta`). -/
abbrev copyBeta : Fin 17 := 1
/-- The frontier of the copy (bank register `NatCopy.frontier`). -/
abbrev copyFrontier : Fin 17 := 2
/-- Address of the block of the natural number `A` (preserved). -/
abbrev pa : Fin 17 := 11
/-- The radix (preserved). -/
abbrev beta : Fin 17 := 12
/-- The frontier, advanced past the new integer. -/
abbrev frontier : Fin 17 := 13
/-- The result: the address of the new integer, the initial frontier. -/
abbrev res : Fin 17 := 14
/-- Constant one. -/
abbrev one : Fin 17 := 15
/-- Constant zero, the sign. -/
abbrev zero : Fin 17 := 16

/-- Write the sign `0` at the frontier and copy the block of `A` after it. -/
def program : Code .standard 17 := ram[
  one ← #1; zero ← #0; res ← frontier; *res ← zero;
  copyPa ← pa; copyBeta ← beta; copyFrontier ← frontier + one;
  ⟪NatCopy.program.rename (natBank (by norm_num))⟫;
  frontier ← copyFrontier ]

/-- The instruction bound, for the digit count `la` of `A`. -/
def time (la : ℕ) : ℕ := 7 * la + 18

/-- The cells allocated at the frontier: the sign cell and the block of `A`. -/
def alloc (la : ℕ) : ℕ := la + 2

/-- **From a natural number.** For the block of `A` at `pa` below the frontier `f`, the program
writes the integer `A` at `f` (sign `0`, then a copy of the block), leaves `f` in `res` and advances
the frontier past it, at most to `f + la + 2`, within `7 la + 18` instructions, where `la` is the
digit count of `A`. Memory below `f`, the radix and `pa` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 17) {A f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : NatAt w x.mem (x.regs pa) A f) (hfit : Fits w (f + alloc (digitLen w A))) :
    ∃ y, ExecWithin w program x y (time (digitLen w A)) ∧
      y.regs res = f ∧ IntAt w y.mem f (A : ℤ) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (digitLen w A) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa := by
  obtain ⟨hH, hE⟩ := hpa
  have hE' := hE
  unfold blockEnd at hE'
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := fits_one (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁pa : x₁.regs copyPa = x.regs pa := by subst hx₁; wram_simp
  have hx₁beta : x₁.regs copyBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have hx₁f : x₁.regs copyFrontier = f + 1 := by subst hx₁; wram_simp [hf]
  have hx₁m : ∀ a, a ≠ f → x₁.mem a = x.mem a := by
    intro a ha
    subst hx₁
    wram_simp [hf]
  have hx₁mf : x₁.mem f = 0 := by subst hx₁; wram_simp [hf]
  have hx₁H : Holds w x₁.mem (x₁.regs copyPa) A := by
    rw [hx₁pa]
    exact hH.of_eqOn fun a _ ha => hx₁m a (by unfold blockEnd at ha; omega)
  wram_call (NatCopy.exec hw (x₁.comap (natBank (k := 11) (n := 17) (by norm_num))) (A := A)
    (f := f + 1) hx₁beta hx₁f hx₁H
    (by show blockEnd w (x₁.regs copyPa) A ≤ f + 1; rw [hx₁pa]; unfold blockEnd; omega)
    (by unfold NatCopy.alloc; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y ⟨⟨-, hHy, hlo, hhi, hmem, -, -⟩, hout⟩
  have hyf : y.regs copyFrontier ≤ f + 1 + NatCopy.alloc (digitLen w A) := hhi
  have hylo : blockEnd w (f + 1) A ≤ y.regs copyFrontier := hlo
  have hyres : y.regs res = f := by
    rw [hout res (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hf]
  have hybeta : y.regs beta = radix w := by
    rw [hout beta (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hbeta]
  have hypa : y.regs pa = x.regs pa := by
    rw [hout pa (natBank_ne _ (by decide))]; subst hx₁; wram_simp
  wram_exec
  wram_simp [hyres, hybeta, hypa]
  unfold NatCopy.alloc at hyf
  refine ⟨by unfold NatCopy.time; omega, ⟨?_, ?_, ?_⟩, by omega, fun a ha => ?_⟩
  · rw [hmem f (by omega), hx₁mf, ite_eq_right (by omega)]
  · rw [Int.natAbs_natCast]; exact hHy
  · rw [Int.natAbs_natCast]; exact hylo
  · rw [hmem a (by omega), hx₁m a (by omega)]

/-- **From a natural number, on renamed registers.** `IntOfNat.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 17 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {A f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : NatAt w x.mem (x.regs (g pa)) A f) (hfit : Fits w (f + alloc (digitLen w A))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (digitLen w A)) ∧
      y.regs (g res) = f ∧ IntAt w y.mem f (A : ℤ) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc (digitLen w A) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end IntOfNat

/-! ### Negation -/

namespace IntNeg

/-- The source pointer of the copy (bank register `NatCopy.pa`). -/
abbrev copyPa : Fin 20 := 0
/-- The radix of the copy (bank register `NatCopy.beta`). -/
abbrev copyBeta : Fin 20 := 1
/-- The frontier of the copy (bank register `NatCopy.frontier`). -/
abbrev copyFrontier : Fin 20 := 2
/-- Address of the integer `z` (preserved). -/
abbrev pa : Fin 20 := 11
/-- The radix (preserved). -/
abbrev beta : Fin 20 := 12
/-- The frontier, advanced past the new integer. -/
abbrev frontier : Fin 20 := 13
/-- The result: the address of the new integer, the initial frontier. -/
abbrev res : Fin 20 := 14
/-- Constant one. -/
abbrev one : Fin 20 := 15
/-- The sign of `z`. -/
abbrev sgn : Fin 20 := 16
/-- The digit count of `|z|`. -/
abbrev len : Fin 20 := 17
/-- Scratch, then the sign of `-z`. -/
abbrev t : Fin 20 := 18
/-- The address `pa + 1` of the magnitude block of `z`. -/
abbrev qa : Fin 20 := 19

/-- Write the sign of `-z`, `min(ℓ, 1) - s` for the sign `s` and the digit count `ℓ` of `|z|`, at
the frontier, and copy the magnitude block of `z` after it. -/
def program : Code .standard 20 := ram[
  one ← #1; res ← frontier; sgn ← *pa; qa ← pa + one; len ← *qa;
  t ← len - one; t ← len - t; t ← t - sgn; *res ← t;
  copyPa ← qa; copyBeta ← beta; copyFrontier ← frontier + one;
  ⟪NatCopy.program.rename (natBank (by norm_num))⟫;
  frontier ← copyFrontier ]

/-- The instruction bound, for the digit count `la` of `|z|`. -/
def time (la : ℕ) : ℕ := 7 * la + 23

/-- The cells allocated at the frontier: the sign cell and the magnitude block. -/
def alloc (la : ℕ) : ℕ := la + 2

/-- **Negation.** For the integer `z` at `pa` below the frontier `f`, the program writes `-z` at
`f`, leaves `f` in `res` and advances the frontier past it, at most to `f + la + 2`, within
`7 la + 23` instructions, where `la` is the digit count of `|z|`. Memory below `f`, the radix and
`pa` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 20) {z : ℤ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : IntAt w x.mem (x.regs pa) z f) (hfit : Fits w (f + alloc (digitLen w z.natAbs))) :
    ∃ y, ExecWithin w program x y (time (digitLen w z.natAbs)) ∧
      y.regs res = f ∧ IntAt w y.mem f (-z) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (digitLen w z.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hpA] at hpa ⊢
  obtain ⟨hs, hH, hE⟩ := hpa
  obtain ⟨s, hsdef⟩ : ∃ s, (if z < 0 then 1 else 0) = s := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, digitLen w z.natAbs = ℓ := ⟨_, rfl⟩
  rw [hsdef] at hs
  have hlen : x.mem (pA + 1) = ℓ := hH.1.trans hℓ
  have hE' : pA + 1 + 1 + ℓ ≤ f := by unfold blockEnd at hE; omega
  unfold alloc at hfit ⊢
  unfold time
  rw [hℓ] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hfℓ : Fits w ℓ := hfit.of_le (by omega)
  have hfp : Fits w (pA + 1) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hpA, hs, hlen]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁pa : x₁.regs copyPa = pA + 1 := by subst hx₁; wram_simp
  have hx₁beta : x₁.regs copyBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have hx₁f : x₁.regs copyFrontier = f + 1 := by subst hx₁; wram_simp [hf]
  have hx₁m : ∀ a, a ≠ f → x₁.mem a = x.mem a := by
    intro a ha
    subst hx₁
    wram_simp [hf]
  have hx₁mf : x₁.mem f = ℓ - (ℓ - 1) - s := by subst hx₁; wram_simp [hf]
  have hx₁H : Holds w x₁.mem (x₁.regs copyPa) z.natAbs := by
    rw [hx₁pa]
    exact hH.of_eqOn fun a _ ha => hx₁m a (by unfold blockEnd at ha; omega)
  wram_call (NatCopy.exec hw (x₁.comap (natBank (k := 11) (n := 20) (by norm_num)))
    (A := z.natAbs) (f := f + 1) hx₁beta hx₁f hx₁H
    (by show blockEnd w (x₁.regs copyPa) z.natAbs ≤ f + 1; rw [hx₁pa]; unfold blockEnd; omega)
    (by unfold NatCopy.alloc; rw [hℓ]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y ⟨⟨-, hHy, hlo, hhi, hmem, -, -⟩, hout⟩
  have hyf : y.regs copyFrontier ≤ f + 1 + NatCopy.alloc (digitLen w z.natAbs) := hhi
  have hylo : blockEnd w (f + 1) z.natAbs ≤ y.regs copyFrontier := hlo
  have hyres : y.regs res = f := by
    rw [hout res (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hf]
  have hybeta : y.regs beta = radix w := by
    rw [hout beta (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hbeta]
  have hypa : y.regs pa = pA := by
    rw [hout pa (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpA]
  wram_exec
  wram_simp [hyres, hybeta, hypa]
  unfold NatCopy.alloc at hyf
  refine ⟨by unfold NatCopy.time; omega,
    IntAt.of_natAt ?_ (Int.natAbs_neg z) ⟨hHy, hylo⟩, by omega, fun a ha => ?_⟩
  · rw [hmem f (by omega), hx₁mf]
    exact neg_signCell_eq hw hsdef hℓ
  · rw [hmem a (by omega), hx₁m a (by omega)]

/-- **Negation on renamed registers.** `IntNeg.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 20 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {z : ℤ} {f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : IntAt w x.mem (x.regs (g pa)) z f)
    (hfit : Fits w (f + alloc (digitLen w z.natAbs))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (digitLen w z.natAbs)) ∧
      y.regs (g res) = f ∧ IntAt w y.mem f (-z) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc (digitLen w z.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end IntNeg

/-! ### Addition -/

namespace IntAdd

/-- The first operand of `NatAdd` (bank register `NatAdd.pa`). -/
abbrev addPa : Fin 30 := 0
/-- The second operand of `NatAdd` (bank register `NatAdd.pb`). -/
abbrev addPb : Fin 30 := 1
/-- The radix of `NatAdd` (bank register `NatAdd.beta`). -/
abbrev addBeta : Fin 30 := 2
/-- The frontier of `NatAdd` (bank register `NatAdd.frontier`). -/
abbrev addFrontier : Fin 30 := 3
/-- The first operand of `NatCmp` (bank register `NatCmp.pa`). -/
abbrev cmpPa : Fin 30 := 0
/-- The second operand of `NatCmp` (bank register `NatCmp.pb`). -/
abbrev cmpPb : Fin 30 := 1
/-- The answer of `NatCmp` (bank register `NatCmp.ord`). -/
abbrev cmpOrd : Fin 30 := 4
/-- The frontier of `NatSub` (bank register `NatSub.frontier`). -/
abbrev subFrontier : Fin 30 := 0
/-- The minuend of `NatSub` (bank register `NatSub.pa`). -/
abbrev subPa : Fin 30 := 2
/-- The subtrahend of `NatSub` (bank register `NatSub.pb`). -/
abbrev subPb : Fin 30 := 3
/-- The radix of `NatSub` (bank register `NatSub.beta`). -/
abbrev subBeta : Fin 30 := 4
/-- Address of the first integer `z₁` (preserved). -/
abbrev pa : Fin 30 := 16
/-- Address of the second integer `z₂` (preserved). -/
abbrev pb : Fin 30 := 17
/-- The radix (preserved). -/
abbrev beta : Fin 30 := 18
/-- The frontier, advanced past the new integer. -/
abbrev frontier : Fin 30 := 19
/-- The result: the address of the new integer, the initial frontier. -/
abbrev res : Fin 30 := 20
/-- The sign of the first operand. -/
abbrev sa : Fin 30 := 21
/-- The sign of the second operand. -/
abbrev sb : Fin 30 := 22
/-- The address of the magnitude block of the first operand. -/
abbrev qa : Fin 30 := 23
/-- The address of the magnitude block of the second operand. -/
abbrev qb : Fin 30 := 24
/-- Constant one. -/
abbrev one : Fin 30 := 25
/-- Constant zero. -/
abbrev zero : Fin 30 := 26
/-- The minuend block of the subtraction. -/
abbrev ua : Fin 30 := 27
/-- The subtrahend block of the subtraction. -/
abbrev ub : Fin 30 := 28
/-- The sign of the result of the subtraction; scratch in `IntSub`. -/
abbrev sg : Fin 30 := 29

/-- Subtract the block at `ub` from the block at `ua` with `NatSub` at `f + 1`, advance the
frontier past the difference, and write the sign `sg` at `f`. -/
def subTail : Code .standard 30 := ram[
  subFrontier ← frontier + one; subPa ← ua; subPb ← ub; subBeta ← beta;
  ⟪NatSub.program.rename (natBank (by norm_num))⟫;
  frontier ← subFrontier; *res ← sg ]

/-- **Signed addition.** Add the integers with signs `sa`, `sb` and magnitude blocks at `qa`, `qb`:
for equal signs add the magnitudes and keep the sign; otherwise compare the magnitudes and
subtract the smaller from the larger, with the sign of the larger, or the sign `0` if they are
equal. The result is written at the frontier, which `res` points to. -/
def core : Code .standard 30 := ram[
  res ← frontier; zero ← #0;
  if sa = sb then [
    addPa ← qa; addPb ← qb; addBeta ← beta; addFrontier ← frontier + one;
    ⟪NatAdd.program.rename (natBank (by norm_num))⟫;
    frontier ← addFrontier; *res ← sa ] else [
    cmpPa ← qa; cmpPb ← qb;
    ⟪NatCmp.program.rename (natBank (by norm_num))⟫;
    if cmpOrd < one then [ ua ← qb; ub ← qa; sg ← sb ] else [
      ua ← qa; ub ← qb; if cmpOrd = one then [ sg ← zero ] else [ sg ← sa ] ];
    ⟪subTail⟫ ] ]

/-- Load the signs, point at the magnitude blocks, and run `core`. -/
def program : Code .standard 30 := ram[
  one ← #1; sa ← *pa; sb ← *pb; qa ← pa + one; qb ← pb + one; ⟪core⟫ ]

/-- The instruction bound of `core`, in the digit counts of the magnitudes. -/
def coreTime (la lb : ℕ) : ℕ := 28 * (la + lb) + 52

/-- The instruction bound, in the digit counts of the magnitudes. -/
def time (la lb : ℕ) : ℕ := 28 * (la + lb) + 60

/-- The cells allocated at the frontier: the sign cell and the magnitude block. -/
def alloc (la lb : ℕ) : ℕ := max la lb + 3

/-- The subtraction tail: the difference `U - V` of the blocks at `ua` and `ub` at `f + 1`, and
the sign `g` of `sg` at `f`. -/
private theorem subTail_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 30) {U V pU pV g f : ℕ}
    (hVU : V ≤ U) (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hone : x.regs one = 1) (hres : x.regs res = f) (hua : x.regs ua = pU)
    (hub : x.regs ub = pV) (hsg : x.regs sg = g)
    (hU : NatAt w x.mem pU U f) (hV : NatAt w x.mem pV V f)
    (hfit : Fits w (f + digitLen w U + 2)) :
    ∃ y, ExecWithin w subTail x y (NatSub.time (digitLen w U) (digitLen w V) + 6) ∧
      y.mem f = g ∧ NatAt w y.mem (f + 1) (U - V) (y.regs frontier) ∧
      y.regs frontier ≤ f + digitLen w U + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs res = f ∧ y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  obtain ⟨hHU, hEU⟩ := hU
  obtain ⟨hHV, hEV⟩ := hV
  have h1 : Fits w 1 := fits_one (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold subTail
  wram_exec [hf, hone, hua, hub, hbeta]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs subFrontier = f + 1 := by subst hx₁; wram_simp [hf, hone]
  have e₂ : x₁.regs subPa = pU := by subst hx₁; wram_simp [hua]
  have e₃ : x₁.regs subPb = pV := by subst hx₁; wram_simp [hub]
  have e₄ : x₁.regs subBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have em : x₁.mem = x.mem := by subst hx₁; wram_simp
  wram_call (NatSub.exec hw (x₁.comap (natBank (k := 16) (n := 30) (by norm_num)))
    (A := U) (B := V) (f := f + 1) e₄ e₁
    (by show Holds w x₁.mem (x₁.regs subPa) U; rw [e₂, em]; exact hHU)
    (by show blockEnd w (x₁.regs subPa) U ≤ f + 1; rw [e₂]; omega)
    (by show Holds w x₁.mem (x₁.regs subPb) V; rw [e₃, em]; exact hHV)
    (by show blockEnd w (x₁.regs subPb) V ≤ f + 1; rw [e₃]; omega)
    hVU (by unfold NatSub.alloc; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y ⟨⟨-, hH, hlo, hhi, hmem, -, -, -⟩, hout⟩
  have hylo : blockEnd w (f + 1) (U - V) ≤ y.regs subFrontier := hlo
  have hyhi : y.regs subFrontier ≤ f + 1 + NatSub.alloc (digitLen w U) (digitLen w V) := hhi
  unfold NatSub.alloc at hyhi
  have hyres : y.regs res = f := by
    rw [hout res (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hres]
  have hysg : y.regs sg = g := by
    rw [hout sg (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hsg]
  have hybeta : y.regs beta = radix w := by
    rw [hout beta (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hbeta]
  have hypa : y.regs pa = x.regs pa := by
    rw [hout pa (natBank_ne _ (by decide))]; subst hx₁; wram_simp
  have hypb : y.regs pb = x.regs pb := by
    rw [hout pb (natBank_ne _ (by decide))]; subst hx₁; wram_simp
  wram_exec [hyres, hysg]
  wram_simp [hyres, hybeta, hypa, hypb]
  refine ⟨NatAt.update_of_lt ⟨hH, hylo⟩ (by omega), by omega, fun a ha => ?_⟩
  simp only [Data.write_mem, Data.set_mem]
  rw [Function.update_of_ne (by omega), hmem a (by omega), em]

/-- **Signed addition of sign registers and magnitude blocks.** Let `sa` and `sb` hold signs
`s, t ≤ 1` and `qa`, `qb` the addresses of blocks of `A` and `B` below the frontier `f`, where a
negative first sign comes with `A > 0`. Then `core` writes the integer
`signed s A + signed t B` at `f`, leaves `f` in `res` and advances the frontier past it, at most
to `f + max la lb + 3`, within `28 (la + lb) + 52` instructions, for the digit counts `la`, `lb` of
`A` and `B`. Memory below `f`, the radix, `pa` and `pb` are unchanged. The second operand need not
be canonical: `t = 1` with `B = 0` is allowed. -/
theorem core_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 30) {A B qA qB s t f : ℕ}
    (hs : s ≤ 1) (ht : t ≤ 1) (hsA : s = 1 → 0 < A)
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hone : x.regs one = 1)
    (hsa : x.regs sa = s) (hsb : x.regs sb = t) (hqa : x.regs qa = qA) (hqb : x.regs qb = qB)
    (hA : NatAt w x.mem qA A f) (hB : NatAt w x.mem qB B f)
    (hfit : Fits w (f + alloc (digitLen w A) (digitLen w B))) :
    ∃ y, ExecWithin w core x y (coreTime (digitLen w A) (digitLen w B)) ∧
      y.regs res = f ∧ IntAt w y.mem f (signed s A + signed t B) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (digitLen w A) (digitLen w B) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨hHA, hEA⟩ := hA
  obtain ⟨hHB, hEB⟩ := hB
  have hEA' := hEA
  have hEB' := hEB
  unfold blockEnd at hEA' hEB'
  have hLA : digitLen w A ≤ max (digitLen w A) (digitLen w B) := le_max_left _ _
  have hLB : digitLen w B ≤ max (digitLen w A) (digitLen w B) := le_max_right _ _
  unfold alloc at hfit ⊢
  unfold coreTime
  have h1 : Fits w 1 := fits_one (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfA : Fits w (blockEnd w qA A) := hfit.of_le (by omega)
  have hfB : Fits w (blockEnd w qB B) := hfit.of_le (by omega)
  unfold core
  by_cases hst : s = t
  · -- Equal signs: add the magnitudes.
    subst hst
    have hval := natAbs_signed_add_same (B := B) hs hsA
    wram_exec [hf, hsa, hsb, hqa, hqb, hbeta, hone]
    refine WP.name fun x₁ hx₁ => ?_
    have e₁ : x₁.regs addPa = qA := by subst hx₁; wram_simp [hqa]
    have e₂ : x₁.regs addPb = qB := by subst hx₁; wram_simp [hqb]
    have e₃ : x₁.regs addBeta = radix w := by subst hx₁; wram_simp [hbeta]
    have e₄ : x₁.regs addFrontier = f + 1 := by subst hx₁; wram_simp [hf, hone]
    have em : x₁.mem = x.mem := by subst hx₁; wram_simp
    wram_call (NatAdd.exec hw (x₁.comap (natBank (k := 14) (n := 30) (by norm_num)))
      (A := A) (B := B) (f := f + 1) e₃ e₄
      (by show Holds w x₁.mem (x₁.regs addPa) A; rw [e₁, em]; exact hHA)
      (by show blockEnd w (x₁.regs addPa) A ≤ f + 1; rw [e₁]; omega)
      (by show Holds w x₁.mem (x₁.regs addPb) B; rw [e₂, em]; exact hHB)
      (by show blockEnd w (x₁.regs addPb) B ≤ f + 1; rw [e₂]; omega)
      (by unfold NatAdd.alloc; exact hfit.of_le (by omega)))
      renamed (natBank_injective _) with y ⟨⟨-, hH, hlo, hhi, hmem, -, -, -⟩, hout⟩
    have hylo : blockEnd w (f + 1) (A + B) ≤ y.regs addFrontier := hlo
    have hyhi : y.regs addFrontier ≤ f + 1 + NatAdd.alloc (digitLen w A) (digitLen w B) := hhi
    unfold NatAdd.alloc at hyhi
    have hyres : y.regs res = f := by
      rw [hout res (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hf]
    have hysa : y.regs sa = s := by
      rw [hout sa (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hsa]
    have hybeta : y.regs beta = radix w := by
      rw [hout beta (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hbeta]
    have hypa : y.regs pa = x.regs pa := by
      rw [hout pa (natBank_ne _ (by decide))]; subst hx₁; wram_simp
    have hypb : y.regs pb = x.regs pb := by
      rw [hout pb (natBank_ne _ (by decide))]; subst hx₁; wram_simp
    wram_exec [hyres, hysa]
    wram_simp [hyres, hybeta, hypa, hypb]
    refine ⟨by unfold NatAdd.time; omega,
      IntAt.of_natAt (by rw [Function.update_self, hval.2]) hval.1
        (NatAt.update_of_lt ⟨hH, hylo⟩ (by omega)), by omega, fun a ha => ?_⟩
    simp only [Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), hmem a (by omega), em]
  · -- Different signs: compare the magnitudes, then subtract.
    wram_exec [hf, hsa, hsb, hqa, hqb, hst]
    refine WP.name fun x₁ hx₁ => ?_
    have e₁ : x₁.regs cmpPa = qA := by subst hx₁; wram_simp [hqa]
    have e₂ : x₁.regs cmpPb = qB := by subst hx₁; wram_simp [hqb]
    have em : x₁.mem = x.mem := by subst hx₁; wram_simp
    wram_call (NatCmp.exec hw (x₁.comap (natBank (k := 12) (n := 30) (by norm_num)))
      (A := A) (B := B)
      (by show Holds w x₁.mem (x₁.regs cmpPa) A; rw [e₁, em]; exact hHA)
      (by show Holds w x₁.mem (x₁.regs cmpPb) B; rw [e₂, em]; exact hHB)
      (by show Fits w (blockEnd w (x₁.regs cmpPa) A); rw [e₁]; exact hfA)
      (by show Fits w (blockEnd w (x₁.regs cmpPb) B); rw [e₂]; exact hfB))
      renamed (natBank_injective _) with y₁ ⟨⟨hord, hmem₁, -, -, -, -⟩, hout₁⟩
    have hord' : y₁.regs cmpOrd = if A < B then 0 else if A = B then 1 else 2 := hord
    have g_one : y₁.regs one = 1 := by
      rw [hout₁ one (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hone]
    have g_zero : y₁.regs zero = 0 := by
      rw [hout₁ zero (natBank_ne _ (by decide))]; subst hx₁; wram_simp
    have g_qa : y₁.regs qa = qA := by
      rw [hout₁ qa (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hqa]
    have g_qb : y₁.regs qb = qB := by
      rw [hout₁ qb (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hqb]
    have g_sa : y₁.regs sa = s := by
      rw [hout₁ sa (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hsa]
    have g_sb : y₁.regs sb = t := by
      rw [hout₁ sb (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hsb]
    have g_f : y₁.regs frontier = f := by
      rw [hout₁ frontier (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hf]
    have g_res : y₁.regs res = f := by
      rw [hout₁ res (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hf]
    have g_beta : y₁.regs beta = radix w := by
      rw [hout₁ beta (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hbeta]
    have g_pa : y₁.regs pa = x.regs pa := by
      rw [hout₁ pa (natBank_ne _ (by decide))]; subst hx₁; wram_simp
    have g_pb : y₁.regs pb = x.regs pb := by
      rw [hout₁ pb (natBank_ne _ (by decide))]; subst hx₁; wram_simp
    have g_mem : y₁.mem = x.mem := by rw [hmem₁, em]
    rcases lt_trichotomy A B with hAB | hAB | hAB
    · -- `A < B`: the result is `B - A` with the second sign.
      have ho : y₁.regs cmpOrd = 0 := by rw [hord', ite_eq_left hAB]
      have hval := natAbs_signed_add_of_lt hs ht hst hAB
      wram_exec [ho, g_one, g_qa, g_qb, g_sb]
      refine WP.name fun x₂ hx₂ => ?_
      have hx₂m : x₂.mem = x.mem := by subst hx₂; wram_simp [g_mem]
      have hx₂pa : x₂.regs pa = x.regs pa := by subst hx₂; wram_simp [g_pa]
      have hx₂pb : x₂.regs pb = x.regs pb := by subst hx₂; wram_simp [g_pb]
      wram_call (subTail_exec hw x₂ (U := B) (V := A) (pU := qB) (pV := qA) (g := t) (f := f)
        hAB.le (by subst hx₂; wram_simp [g_beta]) (by subst hx₂; wram_simp [g_f])
        (by subst hx₂; wram_simp [g_one]) (by subst hx₂; wram_simp [g_res])
        (by subst hx₂; wram_simp [g_qb]) (by subst hx₂; wram_simp [g_qa])
        (by subst hx₂; wram_simp [g_sb]) (by rw [hx₂m]; exact ⟨hHB, hEB⟩)
        (by rw [hx₂m]; exact ⟨hHA, hEA⟩) (hfit.of_le (by omega)))
        with y ⟨hyf, hyN, hyhi, hymem, hyres, hyβ, hypa, hypb⟩
      refine ⟨by unfold NatCmp.time NatSub.time; omega, hyres,
        IntAt.of_natAt (by rw [hyf, hval.2]) hval.1 hyN, by omega,
        fun a ha => by rw [hymem a ha, hx₂m], hyβ, by rw [hypa, hx₂pa], by rw [hypb, hx₂pb]⟩
    · -- `A = B`: the result is `0`.
      subst hAB
      have ho : y₁.regs cmpOrd = 1 := by rw [hord']; simp
      have hval := natAbs_signed_add_of_eq (A := A) hs ht hst
      wram_exec [ho, g_one, g_qa, g_qb, g_zero]
      refine WP.name fun x₂ hx₂ => ?_
      have hx₂m : x₂.mem = x.mem := by subst hx₂; wram_simp [g_mem]
      have hx₂pa : x₂.regs pa = x.regs pa := by subst hx₂; wram_simp [g_pa]
      have hx₂pb : x₂.regs pb = x.regs pb := by subst hx₂; wram_simp [g_pb]
      wram_call (subTail_exec hw x₂ (U := A) (V := A) (pU := qA) (pV := qB) (g := 0) (f := f)
        le_rfl (by subst hx₂; wram_simp [g_beta]) (by subst hx₂; wram_simp [g_f])
        (by subst hx₂; wram_simp [g_one]) (by subst hx₂; wram_simp [g_res])
        (by subst hx₂; wram_simp [g_qa]) (by subst hx₂; wram_simp [g_qb])
        (by subst hx₂; wram_simp [g_zero]) (by rw [hx₂m]; exact ⟨hHA, hEA⟩)
        (by rw [hx₂m]; exact ⟨hHB, hEB⟩) (hfit.of_le (by omega)))
        with y ⟨hyf, hyN, hyhi, hymem, hyres, hyβ, hypa, hypb⟩
      refine ⟨by unfold NatCmp.time NatSub.time; omega, hyres,
        IntAt.of_natAt (by rw [hyf, hval.2]) hval.1 hyN, by omega,
        fun a ha => by rw [hymem a ha, hx₂m], hyβ, by rw [hypa, hx₂pa], by rw [hypb, hx₂pb]⟩
    · -- `B < A`: the result is `A - B` with the first sign.
      have ho : y₁.regs cmpOrd = 2 := by
        rw [hord', ite_eq_right (by omega), ite_eq_right (by omega)]
      have hval := natAbs_signed_add_of_gt hs ht hst hAB
      wram_exec [ho, g_one, g_qa, g_qb, g_sa]
      refine WP.name fun x₂ hx₂ => ?_
      have hx₂m : x₂.mem = x.mem := by subst hx₂; wram_simp [g_mem]
      have hx₂pa : x₂.regs pa = x.regs pa := by subst hx₂; wram_simp [g_pa]
      have hx₂pb : x₂.regs pb = x.regs pb := by subst hx₂; wram_simp [g_pb]
      wram_call (subTail_exec hw x₂ (U := A) (V := B) (pU := qA) (pV := qB) (g := s) (f := f)
        hAB.le (by subst hx₂; wram_simp [g_beta]) (by subst hx₂; wram_simp [g_f])
        (by subst hx₂; wram_simp [g_one]) (by subst hx₂; wram_simp [g_res])
        (by subst hx₂; wram_simp [g_qa]) (by subst hx₂; wram_simp [g_qb])
        (by subst hx₂; wram_simp [g_sa]) (by rw [hx₂m]; exact ⟨hHA, hEA⟩)
        (by rw [hx₂m]; exact ⟨hHB, hEB⟩) (hfit.of_le (by omega)))
        with y ⟨hyf, hyN, hyhi, hymem, hyres, hyβ, hypa, hypb⟩
      refine ⟨by unfold NatCmp.time NatSub.time; omega, hyres,
        IntAt.of_natAt (by rw [hyf, hval.2]) hval.1 hyN, by omega,
        fun a ha => by rw [hymem a ha, hx₂m], hyβ, by rw [hypa, hx₂pa], by rw [hypb, hx₂pb]⟩

/-- **Addition.** For integers `z₁` at `pa` and `z₂` at `pb` below the frontier `f`, and the radix
in `beta`, the program writes `z₁ + z₂` at `f`, leaves `f` in `res` and advances the frontier past
it, at most to `f + max la lb + 3`, within `28 (la + lb) + 60` instructions, where `la` and `lb` are
the digit counts of `|z₁|` and `|z₂|`. Memory below `f`, the radix, `pa` and `pb` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 30) {z₁ z₂ : ℤ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : IntAt w x.mem (x.regs pa) z₁ f) (hpb : IntAt w x.mem (x.regs pb) z₂ f)
    (hfit : Fits w (f + alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs))) :
    ∃ y, ExecWithin w program x y (time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs)) ∧
      y.regs res = f ∧ IntAt w y.mem f (z₁ + z₂) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa ⊢
  rw [hpB] at hpb ⊢
  obtain ⟨hs₁, hN₁⟩ := hpa
  obtain ⟨hs₂, hN₂⟩ := hpb
  obtain ⟨s₁, hs₁d⟩ : ∃ s, (if z₁ < 0 then 1 else 0) = s := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂d⟩ : ∃ s, (if z₂ < 0 then 1 else 0) = s := ⟨_, rfl⟩
  rw [hs₁d] at hs₁
  rw [hs₂d] at hs₂
  have hE₁ := hN₁.2
  have hE₂ := hN₂.2
  unfold blockEnd at hE₁ hE₂
  unfold alloc at hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have hfA : Fits w (pA + 1) := hfit.of_le (by omega)
  have hfB : Fits w (pB + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpA, hpB, hs₁, hs₂]
  refine WP.name fun x₁ hx₁ => ?_
  wram_call (core_exec hw x₁ (A := z₁.natAbs) (B := z₂.natAbs) (qA := pA + 1) (qB := pB + 1)
    (s := s₁) (t := s₂) (f := f) (signCell_le_one hs₁d) (signCell_le_one hs₂d)
    (natAbs_pos_of_signCell_eq_one hs₁d)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp [hpA])
    (by subst hx₁; wram_simp [hpB]) (by subst hx₁; wram_simp; exact hN₁)
    (by subst hx₁; wram_simp; exact hN₂) (by unfold alloc; exact hfit))
    with y ⟨hyres, hint, hyhi, hymem, hyβ, hypa, hypb⟩
  rw [← hs₁d, ← hs₂d, signed_sign_natAbs, signed_sign_natAbs] at hint
  refine ⟨by unfold coreTime time; omega, hyres, hint, hyhi, fun a ha => ?_, hyβ, ?_, ?_⟩
  · rw [hymem a ha]; subst hx₁; wram_simp
  · rw [hypa]; subst hx₁; wram_simp [hpA]
  · rw [hypb]; subst hx₁; wram_simp [hpB]

/-- **Addition on renamed registers.** `IntAdd.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 30 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {z₁ z₂ : ℤ} {f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : IntAt w x.mem (x.regs (g pa)) z₁ f) (hpb : IntAt w x.mem (x.regs (g pb)) z₂ f)
    (hfit : Fits w (f + alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs)) ∧
      y.regs (g res) = f ∧ IntAt w y.mem f (z₁ + z₂) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hpb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end IntAdd

/-! ### Subtraction -/

namespace IntSub

/-- Address of the first integer `z₁` (preserved). -/
abbrev pa : Fin 30 := IntAdd.pa
/-- Address of the second integer `z₂` (preserved). -/
abbrev pb : Fin 30 := IntAdd.pb
/-- The radix (preserved). -/
abbrev beta : Fin 30 := IntAdd.beta
/-- The frontier, advanced past the new integer. -/
abbrev frontier : Fin 30 := IntAdd.frontier
/-- The result: the address of the new integer, the initial frontier. -/
abbrev res : Fin 30 := IntAdd.res
/-- The sign of `z₁`. -/
abbrev sa : Fin 30 := IntAdd.sa
/-- The flipped sign of `z₂`. -/
abbrev sb : Fin 30 := IntAdd.sb
/-- The address of the magnitude block of `z₁`. -/
abbrev qa : Fin 30 := IntAdd.qa
/-- The address of the magnitude block of `z₂`. -/
abbrev qb : Fin 30 := IntAdd.qb
/-- Constant one. -/
abbrev one : Fin 30 := IntAdd.one
/-- The sign of `z₂`, before it is flipped. -/
abbrev sg : Fin 30 := IntAdd.sg

/-- Load the sign of `z₁` and the flipped sign of `z₂`, point at the magnitude blocks, and run
`IntAdd.core`. -/
def program : Code .standard 30 := ram[
  one ← #1; sa ← *pa; sg ← *pb; sb ← one - sg; qa ← pa + one; qb ← pb + one; ⟪IntAdd.core⟫ ]

/-- The instruction bound, in the digit counts of the magnitudes. -/
def time (la lb : ℕ) : ℕ := 28 * (la + lb) + 60

/-- The cells allocated at the frontier: the sign cell and the magnitude block. -/
def alloc (la lb : ℕ) : ℕ := max la lb + 3

/-- **Subtraction.** For integers `z₁` at `pa` and `z₂` at `pb` below the frontier `f`, and the
radix in `beta`, the program writes `z₁ - z₂` at `f`, leaves `f` in `res` and advances the frontier
past it, at most to `f + max la lb + 3`, within `28 (la + lb) + 60` instructions, where `la` and
`lb` are the digit counts of `|z₁|` and `|z₂|`. Memory below `f`, the radix, `pa` and `pb` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 30) {z₁ z₂ : ℤ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : IntAt w x.mem (x.regs pa) z₁ f) (hpb : IntAt w x.mem (x.regs pb) z₂ f)
    (hfit : Fits w (f + alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs))) :
    ∃ y, ExecWithin w program x y (time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs)) ∧
      y.regs res = f ∧ IntAt w y.mem f (z₁ - z₂) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa ⊢
  rw [hpB] at hpb ⊢
  obtain ⟨hs₁, hN₁⟩ := hpa
  obtain ⟨hs₂, hN₂⟩ := hpb
  obtain ⟨s₁, hs₁d⟩ : ∃ s, (if z₁ < 0 then 1 else 0) = s := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂d⟩ : ∃ s, (if z₂ < 0 then 1 else 0) = s := ⟨_, rfl⟩
  rw [hs₁d] at hs₁
  rw [hs₂d] at hs₂
  have hs₂1 : s₂ ≤ 1 := signCell_le_one hs₂d
  have hE₁ := hN₁.2
  have hE₂ := hN₂.2
  unfold blockEnd at hE₁ hE₂
  unfold alloc at hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have hfA : Fits w (pA + 1) := hfit.of_le (by omega)
  have hfB : Fits w (pB + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpA, hpB, hs₁, hs₂]
  refine WP.name fun x₁ hx₁ => ?_
  wram_call (IntAdd.core_exec hw x₁ (A := z₁.natAbs) (B := z₂.natAbs) (qA := pA + 1)
    (qB := pB + 1) (s := s₁) (t := 1 - s₂) (f := f) (signCell_le_one hs₁d) (by omega)
    (natAbs_pos_of_signCell_eq_one hs₁d)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp [hpA])
    (by subst hx₁; wram_simp [hpB]) (by subst hx₁; wram_simp; exact hN₁)
    (by subst hx₁; wram_simp; exact hN₂) (by unfold IntAdd.alloc; exact hfit))
    with y ⟨hyres, hint, hyhi, hymem, hyβ, hypa, hypb⟩
  rw [← hs₁d, ← hs₂d, signed_sign_natAbs, signed_flip_natAbs, ← sub_eq_add_neg] at hint
  refine ⟨by unfold IntAdd.coreTime time; omega, hyres, hint, hyhi, fun a ha => ?_, hyβ, ?_, ?_⟩
  · rw [hymem a ha]; subst hx₁; wram_simp
  · rw [hypa]; subst hx₁; wram_simp [hpA]
  · rw [hypb]; subst hx₁; wram_simp [hpB]

/-- **Subtraction on renamed registers.** `IntSub.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 30 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {z₁ z₂ : ℤ} {f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : IntAt w x.mem (x.regs (g pa)) z₁ f) (hpb : IntAt w x.mem (x.regs (g pb)) z₂ f)
    (hfit : Fits w (f + alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs)) ∧
      y.regs (g res) = f ∧ IntAt w y.mem f (z₁ - z₂) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hpb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end IntSub

/-! ### Comparison -/

namespace IntCmp

/-- The first operand of `NatCmp` (bank register `NatCmp.pa`). -/
abbrev cmpPa : Fin 18 := 0
/-- The second operand of `NatCmp` (bank register `NatCmp.pb`). -/
abbrev cmpPb : Fin 18 := 1
/-- The answer of `NatCmp` (bank register `NatCmp.ord`). -/
abbrev cmpOrd : Fin 18 := 4
/-- Address of the first integer `z₁` (preserved). -/
abbrev pa : Fin 18 := 12
/-- Address of the second integer `z₂` (preserved). -/
abbrev pb : Fin 18 := 13
/-- The answer: `0` if `z₁ < z₂`, `1` if `z₁ = z₂`, `2` if `z₁ > z₂`. -/
abbrev ord : Fin 18 := 14
/-- The sign of `z₁`. -/
abbrev sa : Fin 18 := 15
/-- The sign of `z₂`. -/
abbrev sb : Fin 18 := 16
/-- Constant one. -/
abbrev one : Fin 18 := 17

/-- Compare `z₁` and `z₂`: by their signs, and for equal signs by their magnitudes, in reverse
order for negative integers. -/
def program : Code .standard 18 := ram[
  one ← #1; sa ← *pa; sb ← *pb;
  if sa < sb then [ ord ← #2 ] else [
    if sb < sa then [ ord ← #0 ] else [
      if sa < one then [ cmpPa ← pa + one; cmpPb ← pb + one ]
        else [ cmpPa ← pb + one; cmpPb ← pa + one ];
      ⟪NatCmp.program.rename (natBank (by norm_num))⟫;
      ord ← cmpOrd ] ] ]

/-- The instruction bound, in the digit counts of the magnitudes. -/
def time (la lb : ℕ) : ℕ := 6 * (la + lb) + 23

/-- **Comparison.** For integers `z₁` at `pa` and `z₂` at `pb` below an address `f` that fits a
word, the program leaves `0`, `1` or `2` in `ord` for `z₁ < z₂`, `z₁ = z₂` and `z₁ > z₂`, within
`6 (la + lb) + 23` instructions, where `la` and `lb` are the digit counts of `|z₁|` and `|z₂|`.
Memory, `pa` and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 18) {z₁ z₂ : ℤ} {f : ℕ}
    (hpa : IntAt w x.mem (x.regs pa) z₁ f) (hpb : IntAt w x.mem (x.regs pb) z₂ f)
    (hfit : Fits w f) :
    ∃ y, ExecWithin w program x y (time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs)) ∧
      y.regs ord = (if z₁ < z₂ then 0 else if z₁ = z₂ then 1 else 2) ∧ y.mem = x.mem ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa ⊢
  rw [hpB] at hpb ⊢
  obtain ⟨hs₁, hH₁, hE₁⟩ := hpa
  obtain ⟨hs₂, hH₂, hE₂⟩ := hpb
  have hE₁' := hE₁
  have hE₂' := hE₂
  unfold blockEnd at hE₁' hE₂'
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfA : Fits w (pA + 1) := hfit.of_le (by omega)
  have hfB : Fits w (pB + 1) := hfit.of_le (by omega)
  unfold program time
  rcases lt_or_ge z₁ 0 with hz₁ | hz₁ <;> rcases lt_or_ge z₂ 0 with hz₂ | hz₂
  · -- Both negative: `z₁ < z₂` exactly when `|z₂| < |z₁|`.
    rw [ite_eq_left hz₁] at hs₁
    rw [ite_eq_left hz₂] at hs₂
    wram_exec [hpA, hpB, hs₁, hs₂]
    refine WP.name fun x₁ hx₁ => ?_
    have e₁ : x₁.regs cmpPa = pB + 1 := by subst hx₁; wram_simp [hpB]
    have e₂ : x₁.regs cmpPb = pA + 1 := by subst hx₁; wram_simp [hpA]
    have em : x₁.mem = x.mem := by subst hx₁; wram_simp
    wram_call (NatCmp.exec hw (x₁.comap (natBank (k := 12) (n := 18) (by norm_num)))
      (A := z₂.natAbs) (B := z₁.natAbs)
      (by show Holds w x₁.mem (x₁.regs cmpPa) _; rw [e₁, em]; exact hH₂)
      (by show Holds w x₁.mem (x₁.regs cmpPb) _; rw [e₂, em]; exact hH₁)
      (by show Fits w (blockEnd w (x₁.regs cmpPa) _); rw [e₁]; exact hfit.of_le hE₂)
      (by show Fits w (blockEnd w (x₁.regs cmpPb) _); rw [e₂]; exact hfit.of_le hE₁))
      renamed (natBank_injective _) with y ⟨⟨hord, hmem, -, -, -, -⟩, hout⟩
    have hord' : y.regs cmpOrd = if z₂.natAbs < z₁.natAbs then 0
        else if z₂.natAbs = z₁.natAbs then 1 else 2 := hord
    have hypa : y.regs pa = pA := by
      rw [hout pa (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpA]
    have hypb : y.regs pb = pB := by
      rw [hout pb (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpB]
    wram_exec [hord']
    wram_simp [hypa, hypb, hmem, em]
    refine ⟨by unfold NatCmp.time; omega, ?_⟩
    exact ord_code_congr (by omega) (by omega)
  · -- `z₁ < 0 ≤ z₂`.
    rw [ite_eq_left hz₁] at hs₁
    rw [ite_eq_right (by omega)] at hs₂
    wram_exec [hpA, hpB, hs₁, hs₂]
    wram_simp [hpA, hpB]
    rw [ite_eq_left (by omega)]
  · -- `z₂ < 0 ≤ z₁`.
    rw [ite_eq_right (by omega)] at hs₁
    rw [ite_eq_left hz₂] at hs₂
    wram_exec [hpA, hpB, hs₁, hs₂]
    wram_simp [hpA, hpB]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · -- Both nonnegative: `z₁ < z₂` exactly when `|z₁| < |z₂|`.
    rw [ite_eq_right (by omega)] at hs₁
    rw [ite_eq_right (by omega)] at hs₂
    wram_exec [hpA, hpB, hs₁, hs₂]
    refine WP.name fun x₁ hx₁ => ?_
    have e₁ : x₁.regs cmpPa = pA + 1 := by subst hx₁; wram_simp [hpA]
    have e₂ : x₁.regs cmpPb = pB + 1 := by subst hx₁; wram_simp [hpB]
    have em : x₁.mem = x.mem := by subst hx₁; wram_simp
    wram_call (NatCmp.exec hw (x₁.comap (natBank (k := 12) (n := 18) (by norm_num)))
      (A := z₁.natAbs) (B := z₂.natAbs)
      (by show Holds w x₁.mem (x₁.regs cmpPa) _; rw [e₁, em]; exact hH₁)
      (by show Holds w x₁.mem (x₁.regs cmpPb) _; rw [e₂, em]; exact hH₂)
      (by show Fits w (blockEnd w (x₁.regs cmpPa) _); rw [e₁]; exact hfit.of_le hE₁)
      (by show Fits w (blockEnd w (x₁.regs cmpPb) _); rw [e₂]; exact hfit.of_le hE₂))
      renamed (natBank_injective _) with y ⟨⟨hord, hmem, -, -, -, -⟩, hout⟩
    have hord' : y.regs cmpOrd = if z₁.natAbs < z₂.natAbs then 0
        else if z₁.natAbs = z₂.natAbs then 1 else 2 := hord
    have hypa : y.regs pa = pA := by
      rw [hout pa (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpA]
    have hypb : y.regs pb = pB := by
      rw [hout pb (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpB]
    wram_exec [hord']
    wram_simp [hypa, hypb, hmem, em]
    refine ⟨by unfold NatCmp.time; omega, ?_⟩
    exact ord_code_congr (by omega) (by omega)

/-- **Comparison on renamed registers.** `IntCmp.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 18 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {z₁ z₂ : ℤ} {f : ℕ} (hpa : IntAt w x.mem (x.regs (g pa)) z₁ f)
    (hpb : IntAt w x.mem (x.regs (g pb)) z₂ f) (hfit : Fits w f) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs)) ∧
      y.regs (g ord) = (if z₁ < z₂ then 0 else if z₁ = z₂ then 1 else 2) ∧ y.mem = x.mem ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hpa hpb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, hframe⟩

end IntCmp

/-! ### Multiplication -/

namespace IntMul

/-- The first operand of `NatMul` (bank register `NatMul.pa`). -/
abbrev mulPa : Fin 36 := 0
/-- The second operand of `NatMul` (bank register `NatMul.pb`). -/
abbrev mulPb : Fin 36 := 1
/-- The radix of `NatMul` (bank register `NatMul.beta`). -/
abbrev mulBeta : Fin 36 := 2
/-- The frontier of `NatMul` (bank register `NatMul.frontier`). -/
abbrev mulFrontier : Fin 36 := 3
/-- The result of `NatMul` (bank register `NatMul.res`). -/
abbrev mulRes : Fin 36 := 4
/-- Address of the first integer `z₁` (preserved). -/
abbrev pa : Fin 36 := 25
/-- Address of the second integer `z₂` (preserved). -/
abbrev pb : Fin 36 := 26
/-- The radix (preserved). -/
abbrev beta : Fin 36 := 27
/-- The frontier, advanced past the new integer. -/
abbrev frontier : Fin 36 := 28
/-- The result: the address of the new integer, the initial frontier. -/
abbrev res : Fin 36 := 29
/-- Constant one. -/
abbrev one : Fin 36 := 30
/-- The sign of `z₁`. -/
abbrev sa : Fin 36 := 31
/-- The sign of `z₂`. -/
abbrev sb : Fin 36 := 32
/-- Scratch, then the sign of the product. -/
abbrev t : Fin 36 := 33
/-- The digit count of the product, then `min(ℓ, 1)`. -/
abbrev u : Fin 36 := 34
/-- Scratch. -/
abbrev v : Fin 36 := 35

/-- Multiply the magnitudes with `NatMul` at `f + 1`, advance the frontier past the product, and
write the sign `(|s₁ - s₂| + min(ℓ, 1)) - 1` at `f`, for the signs `s₁`, `s₂` and the digit
count `ℓ` of the product. -/
def program : Code .standard 36 := ram[
  one ← #1; res ← frontier; sa ← *pa; sb ← *pb;
  mulPa ← pa + one; mulPb ← pb + one; mulBeta ← beta; mulFrontier ← frontier + one;
  ⟪NatMul.program.rename (natBank (by norm_num))⟫;
  frontier ← mulFrontier; u ← *mulRes; v ← u - one; u ← u - v;
  t ← sa - sb; v ← sb - sa; t ← t + v; t ← t + u; t ← t - one; *res ← t ]

/-- The instruction bound, in the digit counts of the magnitudes. -/
def time (la lb : ℕ) : ℕ := 13 * la * lb + 17 * (la + lb) + 44

/-- The cells allocated at the frontier: the sign cell and the magnitude block. -/
def alloc (la lb : ℕ) : ℕ := la + lb + 2

/-- **Multiplication.** For integers `z₁` at `pa` and `z₂` at `pb` below the frontier `f`, and the
radix in `beta`, the program writes `z₁ z₂` at `f`, leaves `f` in `res` and advances the frontier
past it, at most to `f + la + lb + 2`, within `13 la lb + 17 (la + lb) + 44` instructions, where
`la` and `lb` are the digit counts of `|z₁|` and `|z₂|`. Memory below `f`, the radix, `pa` and `pb`
are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 36) {z₁ z₂ : ℤ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : IntAt w x.mem (x.regs pa) z₁ f) (hpb : IntAt w x.mem (x.regs pb) z₂ f)
    (hfit : Fits w (f + alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs))) :
    ∃ y, ExecWithin w program x y (time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs)) ∧
      y.regs res = f ∧ IntAt w y.mem f (z₁ * z₂) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa ⊢
  rw [hpB] at hpb ⊢
  obtain ⟨hs₁, hH₁, hE₁⟩ := hpa
  obtain ⟨hs₂, hH₂, hE₂⟩ := hpb
  obtain ⟨s₁, hs₁d⟩ : ∃ s, (if z₁ < 0 then 1 else 0) = s := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂d⟩ : ∃ s, (if z₂ < 0 then 1 else 0) = s := ⟨_, rfl⟩
  rw [hs₁d] at hs₁
  rw [hs₂d] at hs₂
  have hs₁1 : s₁ ≤ 1 := signCell_le_one hs₁d
  have hs₂1 : s₂ ≤ 1 := signCell_le_one hs₂d
  have hE₁' := hE₁
  have hE₂' := hE₂
  unfold blockEnd at hE₁' hE₂'
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfA : Fits w (pA + 1) := hfit.of_le (by omega)
  have hfB : Fits w (pB + 1) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hpA, hpB, hs₁, hs₂, hbeta]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs mulPa = pA + 1 := by subst hx₁; wram_simp [hpA]
  have e₂ : x₁.regs mulPb = pB + 1 := by subst hx₁; wram_simp [hpB]
  have e₃ : x₁.regs mulBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs mulFrontier = f + 1 := by subst hx₁; wram_simp [hf]
  have em : x₁.mem = x.mem := by subst hx₁; wram_simp
  wram_call (NatMul.exec hw (x₁.comap (natBank (k := 25) (n := 36) (by norm_num)))
    (A := z₁.natAbs) (B := z₂.natAbs) (f := f + 1) e₃ e₄
    (by show Holds w x₁.mem (x₁.regs mulPa) _; rw [e₁, em]; exact hH₁)
    (by show blockEnd w (x₁.regs mulPa) _ ≤ f + 1; rw [e₁]; omega)
    (by show Holds w x₁.mem (x₁.regs mulPb) _; rw [e₂, em]; exact hH₂)
    (by show blockEnd w (x₁.regs mulPb) _ ≤ f + 1; rw [e₂]; omega)
    (by unfold NatMul.alloc; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y ⟨⟨hres, hH, hlo, hhi, hmem, -, -, -⟩, hout⟩
  have hyres' : y.regs mulRes = f + 1 := hres
  have hylo : blockEnd w (f + 1) (z₁.natAbs * z₂.natAbs) ≤ y.regs mulFrontier := hlo
  have hyhi : y.regs mulFrontier ≤
      f + 1 + NatMul.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) := hhi
  unfold NatMul.alloc at hyhi
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, digitLen w (z₁.natAbs * z₂.natAbs) = ℓ := ⟨_, rfl⟩
  have hylen : y.mem (f + 1) = ℓ := hH.1.trans hℓ
  have hℓlo : f + 1 + 1 + ℓ ≤ y.regs mulFrontier := by unfold blockEnd at hylo; omega
  have hfℓ : Fits w ℓ := hfit.of_le (by omega)
  have hℓ0 : ℓ = 0 ↔ z₁ * z₂ = 0 := by
    rw [← hℓ, digitLen_eq_zero_iff hw, ← Int.natAbs_mul, Int.natAbs_eq_zero]
  have hyres : y.regs res = f := by
    rw [hout res (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hf]
  have hyone : y.regs one = 1 := by
    rw [hout one (natBank_ne _ (by decide))]; subst hx₁; wram_simp
  have hysa : y.regs sa = s₁ := by
    rw [hout sa (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hs₁]
  have hysb : y.regs sb = s₂ := by
    rw [hout sb (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hs₂]
  have hybeta : y.regs beta = radix w := by
    rw [hout beta (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hbeta]
  have hypa : y.regs pa = pA := by
    rw [hout pa (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpA]
  have hypb : y.regs pb = pB := by
    rw [hout pb (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpB]
  wram_exec [hyres', hylen, hyone, hysa, hysb, hyres]
  wram_simp [hyres, hybeta, hypa, hypb]
  refine ⟨by unfold NatMul.time; omega,
    IntAt.of_natAt (by rw [Function.update_self]; exact mul_signCell_eq hs₁d hs₂d hℓ0)
      (Int.natAbs_mul z₁ z₂) (NatAt.update_of_lt ⟨hH, hylo⟩ (by omega)),
    by omega, fun a ha => ?_⟩
  simp only [Data.write_mem, Data.set_mem]
  rw [Function.update_of_ne (by omega), hmem a (by omega), em]

/-- **Multiplication on renamed registers.** `IntMul.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 36 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {z₁ z₂ : ℤ} {f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : IntAt w x.mem (x.regs (g pa)) z₁ f) (hpb : IntAt w x.mem (x.regs (g pb)) z₂ f)
    (hfit : Fits w (f + alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs)) ∧
      y.regs (g res) = f ∧ IntAt w y.mem f (z₁ * z₂) (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hpb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end IntMul

end SingleExponentialLIP.WordRAM
