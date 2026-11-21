import SingleExponentialLIP.WordRAM.Bignum.Gcd
import SingleExponentialLIP.WordRAM.Bignum.IntDiv
import Mathlib.Tactic.FieldSimp

/-!
# Rationals in lowest terms on the word RAM

Arithmetic on rationals stored as in `SingleExponentialLIP.WordRAM.RatAt` (`WordRAM/Numbers.lean`):
the cells `p` and `p + 1` hold pointers to the numerator `q.num` (an integer, `IntAt`: the sign
cell, then the block of the magnitude) and to the denominator `q.den > 0` (a block, `NatAt`) of
`q` in lowest terms, Mathlib's normalized `Rat`. Section 2.1 of the paper measures rationals by the
height of their lowest-terms form; this file provides the exact rational arithmetic with which the
algorithm of the paper is to be run on the word RAM. No numbered statement of the paper is proved
here.

Every routine that produces a rational follows the allocation discipline of `Bignum/Basic.lean`:
it reserves the two pointer cells at the initial frontier `f` (the result register `res` holds
`f`), writes the numerator, the denominator and all scratch above them, so that the numerator and
the denominator lie at or above `f + 2`, writes the two pointers last, advances the frontier past
the result and leaves memory below `f` unchanged.

## Algorithms

* `RatMake`: `z / d` in lowest terms, for an integer `z` and a natural number `d > 0`:
  `g = gcd (|z|, d)` (`NatGcd`), the integer `g` (`IntOfNat`), the numerator `z / g`
  (`IntDivExact`) and the denominator `d / g` (`NatDivMod`). By `Rat.num_mkRat` and
  `Rat.den_mkRat` these are the numerator and the denominator of `z / d`
  (`num_den_div_natCast`).
* `RatOfInt`: `(z : ℚ)`: a copy of `z` (its sign cell, then `NatCopy`) and the block of `1`.
* `RatNeg`: `-q`: the negated numerator (`IntNeg`) and a copy of the denominator (`NatCopy`), by
  `Rat.num_neg_eq_neg_num` and `Rat.den_neg_eq_den`.
* `RatAdd`, `RatSub`: `a / b ± c / d = (a d ± c b) / (b d)` (`rat_add_eq`, `rat_sub_eq`), with
  `IntOfNat`, `IntMul`, `IntAdd` or `IntSub` and `NatMul`, then `RatMake`. Both run
  `RatAdd.core`, which takes the integer operation as a parameter.
* `RatMul`: `(a / b) (c / d) = (a c) / (b d)` (`rat_mul_eq`), with `IntMul` and `NatMul`, then
  `RatMake`.
* `RatDiv`: for `c ≠ 0`, `(a / b) / (c / d) = (a (± d)) / (b |c|)` with the sign of `c`
  (`rat_div_eq`), so that the denominator is positive: the integer `d` (`IntOfNat`) receives the
  sign cell of `c` (`IntAt.resign`), then `IntMul`, and `NatMul` on the magnitude block of `c`,
  then `RatMake`.
* `RatCmp`: `0`, `1` or `2` for `q₁ < q₂`, `q₁ = q₂`, `q₁ > q₂`, by comparing `a d` and `c b`
  (`IntOfNat`, `IntMul`, `IntCmp`; `rat_ord_code`, from `Rat.lt_iff` and
  `Rat.eq_iff_mul_eq_mul`). The integers it writes are scratch at and above the frontier, which it
  restores; memory below the frontier is unchanged.

The built routines run in a bank of low registers through `Code.rename` and are used through their
`exec` specifications (`wram_call … renamed`), without being re-proved. `RatMake` has its own
`57` registers. The other routines share the register file of `RatArith` (`77` registers: the bank
`0, …, 56`, large enough for `RatMake`, and the registers `57, …, 76` of the routines, which every
call leaves unchanged) and call the subroutines through the wrappers `RatArith.natCopyAt`,
`RatArith.intCopyAt`, `RatArith.intOfNatAt`, `RatArith.intNegAt`, `RatArith.intMulAt`,
`RatArith.natMulAt`, `RatArith.intOpAt`, `RatArith.intCmpAt` and `RatArith.makeAt`, each with its
specification. `RatArith.makeAt` reduces a fraction with `RatMake` at the frontier and copies its
two pointer cells into the cells reserved below the frontier.

## Sizes and costs

The bounds `time` and `alloc` are explicit polynomials in the bit lengths `⌊log₂ N⌋ + 1` and the
digit counts of the numerators and the denominators. For `RatMake` they are
`time n l = n (400 l + 500) + 100 l + 300` and `alloc n l = n (8 l + 16) + 4 l + 20` for
`n = (log₂ |z| + 1) + (log₂ d + 1)` and `l = ℓ_z + ℓ_d`; for two rationals the arguments are
`n = ratBits q₁ + ratBits q₂` and `l = ratDigits w q₁ + ratDigits w q₂`. The sizes of the
intermediate numbers are bounded by `log_mul_le`, `log_add_le`, `digitLen_add_le` and
`NatMul.digitLen_mul_le` (`sizes_add`, `sizes_mul`). The only width hypotheses are `2 ≤ w` and
`Fits w (f + alloc …)` on the largest address.

## Main definitions

* `ratBits`, `ratDigits`: the bit lengths and the digit counts of the numerator and the
  denominator of a rational in lowest terms.
* `RatMake.program`, `RatOfInt.program`, `RatNeg.program`, `RatAdd.program`, `RatSub.program`,
  `RatMul.program`, `RatDiv.program`, `RatCmp.program`, each with its bounds `time` and `alloc`.
* `RatArith`: the shared register file, the wrappers of the subroutine calls, and
  `RatArith.OpSpec`, the specification of `IntAdd` for an arbitrary operation.

## Main results

* `RatMake.exec`, `RatOfInt.exec`, `RatNeg.exec`, `RatAdd.exec`, `RatSub.exec`, `RatMul.exec`,
  `RatDiv.exec`, `RatCmp.exec`, and their `exec_rename` forms on injectively renamed registers.
* `num_den_div_natCast`: the lowest terms of `z / d`.
* `rat_add_eq`, `rat_sub_eq`, `rat_mul_eq`, `rat_div_eq`, `rat_ord_code`: the arithmetic of the
  numerators and the denominators.
* `IntAt.update_of_lt`, `IntAt.resign`: an integer under a write below it, and with a new sign
  cell.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Arithmetic -/

/-- **Lowest terms.** For `d > 0`, the numerator and the denominator of `z / d` in lowest terms are
`z / g` and `d / g` for `g = gcd (|z|, d)`. -/
theorem num_den_div_natCast (z : ℤ) {d : ℕ} (hd : 0 < d) :
    ((z : ℚ) / d).num = z / ((Nat.gcd z.natAbs d : ℕ) : ℤ) ∧
      ((z : ℚ) / d).den = d / Nat.gcd z.natAbs d := by
  rw [← Rat.mkRat_eq_div, Rat.num_mkRat, Rat.den_mkRat, ite_eq_right (by omega),
    ite_eq_right (by omega), Nat.gcd_comm]
  exact ⟨rfl, rfl⟩

/-- A write below an integer keeps it valid. -/
theorem IntAt.update_of_lt {w : ℕ} {m : ℕ → ℕ} {p f a v : ℕ} {z : ℤ} (h : IntAt w m p z f)
    (ha : a < p) : IntAt w (Function.update m a v) p z f :=
  ⟨by rw [Function.update_of_ne (by omega)]; exact h.1, NatAt.update_of_lt h.2 (by omega)⟩

/-- **Changing the sign.** Writing the sign cell of `c` over the sign cell of the integer `d > 0`
gives the integer `± d` with the sign of `c`. -/
theorem IntAt.resign {w : ℕ} {m : ℕ → ℕ} {p f d : ℕ} {c : ℤ} (h : IntAt w m p (d : ℤ) f)
    (hd : 0 < d) :
    IntAt w (Function.update m p (if c < 0 then 1 else 0)) p
      (if c < 0 then -(d : ℤ) else d) f := by
  obtain ⟨-, hN⟩ := h
  rw [Int.natAbs_natCast] at hN
  have habs : (if c < 0 then -(d : ℤ) else d).natAbs = d := by split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · rw [Function.update_self]
    split_ifs <;> omega
  · rw [habs]
    exact NatAt.update_of_lt hN (by omega)

/-- **Sum.** `a / b + c / d = (a d + c b) / (b d)`, for the numerators and denominators in lowest
terms. -/
theorem rat_add_eq (q₁ q₂ : ℚ) :
    (((q₁.num * q₂.den + q₂.num * q₁.den : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ)) = q₁ + q₂ := by
  rw [Rat.add_def', Rat.mkRat_eq_div]

/-- **Difference.** `a / b - c / d = (a d - c b) / (b d)`. -/
theorem rat_sub_eq (q₁ q₂ : ℚ) :
    (((q₁.num * q₂.den - q₂.num * q₁.den : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ)) = q₁ - q₂ := by
  rw [Rat.sub_def', Rat.mkRat_eq_div]

/-- **Product.** `(a / b) (c / d) = (a c) / (b d)`. -/
theorem rat_mul_eq (q₁ q₂ : ℚ) :
    (((q₁.num * q₂.num : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ)) = q₁ * q₂ := by
  rw [Rat.mul_def', Rat.mkRat_eq_div]

/-- **Quotient.** For `c / d ≠ 0`, `(a / b) / (c / d) = (a (± d)) / (b |c|)`, the sign `±` being
that of `c`. -/
theorem rat_div_eq (q₁ q₂ : ℚ) (h : q₂ ≠ 0) :
    (((q₁.num * (if q₂.num < 0 then -(q₂.den : ℤ) else q₂.den) : ℤ) : ℚ) /
      ((q₁.den * q₂.num.natAbs : ℕ) : ℚ)) = q₁ / q₂ := by
  have hc : q₂.num ≠ 0 := Rat.num_ne_zero.2 h
  have hb : (q₁.den : ℚ) ≠ 0 := by positivity
  have hd : (q₂.den : ℚ) ≠ 0 := by positivity
  have hc' : (q₂.num : ℚ) ≠ 0 := by exact_mod_cast hc
  conv_rhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
  split_ifs with hneg
  · have e : ((q₂.num.natAbs : ℕ) : ℚ) = -(q₂.num : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hneg)]
    push_cast [e]
    field_simp
  · have e : ((q₂.num.natAbs : ℕ) : ℚ) = (q₂.num : ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast (not_lt.1 hneg))]
    push_cast [e]
    field_simp

/-- **Order.** The code `0`, `1`, `2` of the order of `a d` and `c b` is that of `a / b` and
`c / d`. -/
theorem rat_ord_code (q₁ q₂ : ℚ) :
    (if q₁.num * q₂.den < q₂.num * q₁.den then 0
      else if q₁.num * q₂.den = q₂.num * q₁.den then 1 else 2 : ℕ) =
      (if q₁ < q₂ then 0 else if q₁ = q₂ then 1 else 2) := by
  have hlt := Rat.lt_iff q₁ q₂
  have heq : q₁ = q₂ ↔ q₁.num * q₂.den = q₂.num * q₁.den := Rat.eq_iff_mul_eq_mul
  by_cases h₁ : q₁ < q₂
  · rw [ite_eq_left (hlt.1 h₁), ite_eq_left h₁]
  · rw [ite_eq_right (mt hlt.2 h₁), ite_eq_right h₁]
    by_cases h₂ : q₁ = q₂
    · rw [ite_eq_left (heq.1 h₂), ite_eq_left h₂]
    · rw [ite_eq_right (mt heq.2 h₂), ite_eq_right h₂]

/-! ### Sizes -/

/-- The bit lengths `⌊log₂ |num|⌋ + 1` and `⌊log₂ den⌋ + 1` of the numerator and the denominator
of `q` in lowest terms, together. -/
def ratBits (q : ℚ) : ℕ := Nat.log 2 q.num.natAbs + 1 + (Nat.log 2 q.den + 1)

/-- The digit counts of the magnitude of the numerator and of the denominator of `q` in lowest
terms, together. -/
def ratDigits (w : ℕ) (q : ℚ) : ℕ := digitLen w q.num.natAbs + digitLen w q.den

/-- The bit length of a product is at most the sum of the bit lengths. -/
theorem log_mul_le (A B : ℕ) : Nat.log 2 (A * B) + 1 ≤ Nat.log 2 A + 1 + (Nat.log 2 B + 1) := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  have hA' := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) A
  have hB' := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) B
  have h : A * B < 2 ^ (Nat.log 2 A + 1 + (Nat.log 2 B + 1)) := by
    rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hA' hB'
  have := Nat.log_lt_of_lt_pow (Nat.mul_ne_zero hA.ne' hB.ne') h
  omega

/-- The bit length of a sum is at most the sum of the bit lengths. -/
theorem log_add_le (A B : ℕ) : Nat.log 2 (A + B) + 1 ≤ Nat.log 2 A + 1 + (Nat.log 2 B + 1) := by
  rcases Nat.eq_zero_or_pos (A + B) with h | h
  · rw [h, Nat.log_zero_right]; omega
  have hA' := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) A
  have hB' := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) B
  have hX : 2 ≤ 2 ^ (Nat.log 2 A + 1) := Nat.le_self_pow (by omega) 2
  have hY : 2 ≤ 2 ^ (Nat.log 2 B + 1) := Nat.le_self_pow (by omega) 2
  have h2 : 2 ^ (Nat.log 2 A + 1) + 2 ^ (Nat.log 2 B + 1) ≤
      2 ^ (Nat.log 2 A + 1 + (Nat.log 2 B + 1)) := by
    rw [pow_add (2 : ℕ) (Nat.log 2 A + 1) (Nat.log 2 B + 1)]
    generalize 2 ^ (Nat.log 2 A + 1) = X at *
    generalize 2 ^ (Nat.log 2 B + 1) = Y at *
    nlinarith
  have := Nat.log_lt_of_lt_pow h.ne' (show A + B < 2 ^ (Nat.log 2 A + 1 + (Nat.log 2 B + 1)) by
    simp only [Nat.succ_eq_add_one] at hA' hB'
    omega)
  omega

/-- A sum has at most one digit more than the larger summand. -/
theorem digitLen_add_le {w : ℕ} (hw : 2 ≤ w) (A B : ℕ) :
    digitLen w (A + B) ≤ max (digitLen w A) (digitLen w B) + 1 := by
  rw [digitLen_le_iff hw, pow_succ]
  have hA := lt_radix_pow_digitLen hw A
  have hB := lt_radix_pow_digitLen hw B
  have h0 := one_lt_radix hw
  have h1 : radix w ^ digitLen w A ≤ radix w ^ max (digitLen w A) (digitLen w B) :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : radix w ^ digitLen w B ≤ radix w ^ max (digitLen w A) (digitLen w B) :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * radix w ^ max (digitLen w A) (digitLen w B) ≤
      radix w ^ max (digitLen w A) (digitLen w B) * radix w := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ h0
  omega

/-- **Sizes of `(a d ± c b) / (b d)`.** For `S ≤ A D + C B`, the bit lengths of `S` and `B D`
together are at most twice those of `A`, `B`, `C`, `D`, and their digit counts at most twice
those of `A`, `B`, `C`, `D`, plus one. -/
theorem sizes_add {w : ℕ} (hw : 2 ≤ w) {A B C D S : ℕ} (hS : S ≤ A * D + C * B) :
    Nat.log 2 S + 1 + (Nat.log 2 (B * D) + 1) ≤
      2 * (Nat.log 2 A + 1 + (Nat.log 2 B + 1) + (Nat.log 2 C + 1 + (Nat.log 2 D + 1))) ∧
    digitLen w S + digitLen w (B * D) ≤
      2 * (digitLen w A + digitLen w B + (digitLen w C + digitLen w D)) + 1 := by
  have h₁ := Nat.log_mono_right (b := 2) hS
  have h₂ := log_add_le (A * D) (C * B)
  have h₃ := log_mul_le A D
  have h₄ := log_mul_le C B
  have h₅ := log_mul_le B D
  have k₁ : digitLen w S ≤ digitLen w (A * D + C * B) := digitLen_mono hS
  have k₂ := digitLen_add_le hw (A * D) (C * B)
  have k₃ := NatMul.digitLen_mul_le hw A D
  have k₄ := NatMul.digitLen_mul_le hw C B
  have k₅ := NatMul.digitLen_mul_le hw B D
  omega

/-- **Sizes of `(A C) / (B D)`.** The bit lengths of `A C` and `B D` together are at most those
of `A`, `B`, `C`, `D`, and likewise for the digit counts. -/
theorem sizes_mul {w : ℕ} (hw : 2 ≤ w) (A B C D : ℕ) :
    Nat.log 2 (A * C) + 1 + (Nat.log 2 (B * D) + 1) ≤
      Nat.log 2 A + 1 + (Nat.log 2 B + 1) + (Nat.log 2 C + 1 + (Nat.log 2 D + 1)) ∧
    digitLen w (A * C) + digitLen w (B * D) ≤
      digitLen w A + digitLen w B + (digitLen w C + digitLen w D) := by
  have h₁ := log_mul_le A C
  have h₂ := log_mul_le B D
  have k₁ := NatMul.digitLen_mul_le hw A C
  have k₂ := NatMul.digitLen_mul_le hw B D
  omega

/-! ### Making a rational in lowest terms -/

namespace RatMake

/-- The first operand of `NatGcd` (bank register `NatGcd.pa`). -/
abbrev gcdPa : Fin 57 := 16
/-- The second operand of `NatGcd` (bank register `NatGcd.pb`). -/
abbrev gcdPb : Fin 57 := 17
/-- The radix of `NatGcd` (bank register `NatGcd.beta`). -/
abbrev gcdBeta : Fin 57 := 18
/-- The half width of `NatGcd` (bank register `NatGcd.half`). -/
abbrev gcdHalf : Fin 57 := 19
/-- The frontier of `NatGcd` (bank register `NatGcd.frontier`). -/
abbrev gcdFrontier : Fin 57 := 20
/-- The result of `NatGcd` (bank register `NatGcd.res`). -/
abbrev gcdRes : Fin 57 := 21
/-- The operand of `IntOfNat` (bank register `IntOfNat.pa`). -/
abbrev ionPa : Fin 57 := 11
/-- The radix of `IntOfNat` (bank register `IntOfNat.beta`). -/
abbrev ionBeta : Fin 57 := 12
/-- The frontier of `IntOfNat` (bank register `IntOfNat.frontier`). -/
abbrev ionFrontier : Fin 57 := 13
/-- The result of `IntOfNat` (bank register `IntOfNat.res`). -/
abbrev ionRes : Fin 57 := 14
/-- The dividend of `IntDiv` (bank register `IntDiv.pa`). -/
abbrev divPa : Fin 57 := 27
/-- The divisor of `IntDiv` (bank register `IntDiv.pb`). -/
abbrev divPb : Fin 57 := 28
/-- The radix of `IntDiv` (bank register `IntDiv.beta`). -/
abbrev divBeta : Fin 57 := 29
/-- The half width of `IntDiv` (bank register `IntDiv.half`). -/
abbrev divHalf : Fin 57 := 30
/-- The frontier of `IntDiv` (bank register `IntDiv.frontier`). -/
abbrev divFrontier : Fin 57 := 31
/-- The quotient of `IntDiv` (bank register `IntDiv.resq`). -/
abbrev divResq : Fin 57 := 32
/-- The dividend of `NatDivMod` (bank register `NatDivMod.pa`). -/
abbrev ndPa : Fin 57 := 16
/-- The divisor of `NatDivMod` (bank register `NatDivMod.pb`). -/
abbrev ndPb : Fin 57 := 17
/-- The radix of `NatDivMod` (bank register `NatDivMod.beta`). -/
abbrev ndBeta : Fin 57 := 18
/-- The half width of `NatDivMod` (bank register `NatDivMod.half`). -/
abbrev ndHalf : Fin 57 := 19
/-- The frontier of `NatDivMod` (bank register `NatDivMod.frontier`). -/
abbrev ndFrontier : Fin 57 := 20
/-- The quotient of `NatDivMod` (bank register `NatDivMod.resq`). -/
abbrev ndResq : Fin 57 := 21
/-- Address of the integer `z` (preserved). -/
abbrev pa : Fin 57 := 45
/-- Address of the block of the natural number `d > 0` (preserved). -/
abbrev pb : Fin 57 := 46
/-- The radix (preserved). -/
abbrev beta : Fin 57 := 47
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 57 := 48
/-- The frontier, advanced past the new rational. -/
abbrev frontier : Fin 57 := 49
/-- The result: the address of the two pointer cells of the new rational, the initial frontier. -/
abbrev res : Fin 57 := 50
/-- Constant one. -/
abbrev one : Fin 57 := 51
/-- The address of the block of `g = gcd (|z|, d)`. -/
abbrev gp : Fin 57 := 52
/-- The address of the integer `g`. -/
abbrev gi : Fin 57 := 53
/-- The address of the numerator `z / g`. -/
abbrev np : Fin 57 := 54
/-- The address of the denominator `d / g`. -/
abbrev dp : Fin 57 := 55
/-- Scratch. -/
abbrev t : Fin 57 := 56

/-- Reserve the two pointer cells at the frontier, compute `g = gcd (|z|, d)` (`NatGcd`), the
integer `g` (`IntOfNat`), the numerator `z / g` (`IntDiv`, exact), the denominator `d / g`
(`NatDivMod`), and write the pointers to the numerator and to the denominator. -/
def program : Code .standard 57 := ram[
  one ← #1; res ← frontier; t ← one + one; frontier ← frontier + t;
  gcdPa ← pa + one; gcdPb ← pb; gcdBeta ← beta; gcdHalf ← half; gcdFrontier ← frontier;
  ⟪NatGcd.program.rename (natBank (by norm_num))⟫;
  gp ← gcdRes; frontier ← gcdFrontier;
  ionPa ← gp; ionBeta ← beta; ionFrontier ← frontier;
  ⟪IntOfNat.program.rename (natBank (by norm_num))⟫;
  gi ← ionRes; frontier ← ionFrontier;
  divPa ← pa; divPb ← gi; divBeta ← beta; divHalf ← half; divFrontier ← frontier;
  ⟪IntDiv.program.rename (natBank (by norm_num))⟫;
  np ← divResq; frontier ← divFrontier;
  ndPa ← pb; ndPb ← gp; ndBeta ← beta; ndHalf ← half; ndFrontier ← frontier;
  ⟪NatDivMod.program.rename (natBank (by norm_num))⟫;
  dp ← ndResq; frontier ← ndFrontier;
  *res ← np; t ← res + one; *t ← dp ]

/-- The instruction bound, for the bit lengths `n = (log₂ |z| + 1) + (log₂ d + 1)` and the digit
counts `l = ℓ_z + ℓ_d` of `|z|` and `d`. -/
def time (n l : ℕ) : ℕ := n * (400 * l + 500) + 100 * l + 300

/-- The cells allocated at the frontier, for the bit lengths `n = (log₂ |z| + 1) + (log₂ d + 1)`
and the digit counts `l = ℓ_z + ℓ_d` of `|z|` and `d`. -/
def alloc (n l : ℕ) : ℕ := n * (8 * l + 16) + 4 * l + 20

/-- The subroutines and the `33` instructions around them are within `time`. -/
theorem time_le {a b lz ld l₁ l₂ l₃ : ℕ} (h₁ : l₁ ≤ ld) (h₂ : l₂ ≤ ld) (h₃ : l₃ ≤ ld) :
    NatGcd.time (a + b + 2) (lz + ld) + IntOfNat.time l₁ + IntDiv.time (a + 1) lz l₂ +
      NatDivMod.time (b + 1) ld l₃ + 33 ≤ time (a + 1 + (b + 1)) (lz + ld) := by
  unfold NatGcd.time IntOfNat.time IntDiv.time NatDivMod.time time
  have k₁ : (a + 1) * (70 * (lz + l₂) + 160) ≤ (a + 1) * (140 * (lz + ld) + 160) :=
    Nat.mul_le_mul_left _ (by omega)
  have k₂ : (b + 1) * (70 * (ld + l₃) + 160) ≤ (b + 1) * (140 * (lz + ld) + 160) :=
    Nat.mul_le_mul_left _ (by omega)
  have k₃ : 0 ≤ (a + 1) * (lz + ld) := Nat.zero_le _
  have k₄ : 0 ≤ (b + 1) * (lz + ld) := Nat.zero_le _
  linarith

/-- The subroutines and the two pointer cells are within `alloc`. -/
theorem alloc_le {a b lz ld l₁ l₂ l₃ : ℕ} (h₁ : l₁ ≤ ld) (h₂ : l₂ ≤ ld) (h₃ : l₃ ≤ ld) :
    2 + NatGcd.alloc (a + b + 2) (lz + ld) + IntOfNat.alloc l₁ + IntDiv.alloc (a + 1) lz l₂ +
      NatDivMod.alloc (b + 1) ld l₃ ≤ alloc (a + 1 + (b + 1)) (lz + ld) := by
  unfold NatGcd.alloc IntOfNat.alloc IntDiv.alloc NatDivMod.alloc alloc
  have k₁ : (a + 1) * (lz + 2 * l₂ + 6) ≤ (a + 1) * (3 * (lz + ld) + 6) :=
    Nat.mul_le_mul_left _ (by omega)
  have k₂ : (b + 1) * (ld + 2 * l₃ + 6) ≤ (b + 1) * (3 * (lz + ld) + 6) :=
    Nat.mul_le_mul_left _ (by omega)
  have k₃ : 0 ≤ (a + 1) * (lz + ld) := Nat.zero_le _
  have k₄ : 0 ≤ (b + 1) * (lz + ld) := Nat.zero_le _
  linarith

/-- `time` is monotone. -/
theorem time_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') : time n l ≤ time n' l' := by
  unfold time
  gcongr

/-- `alloc` is monotone. -/
theorem alloc_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') : alloc n l ≤ alloc n' l' := by
  unfold alloc
  gcongr

/-- **Making a rational in lowest terms.** For `w ≥ 2`, an integer `z` at `pa` and a natural number
`d > 0` at `pb` below the frontier `f`, the radix in `beta`, the half width `w / 2` in `half`, and
the largest address `f + alloc n l` fitting a word, where `n = (log₂ |z| + 1) + (log₂ d + 1)` and
`l = ℓ_z + ℓ_d` for the digit counts `ℓ_z`, `ℓ_d` of `|z|` and `d`, the program writes the rational
`z / d` in lowest terms at `f` (`RatAt`: the two pointer cells at `f`, pointing to the numerator
and the denominator at or above `f + 2`), leaves `f` in `res` and advances the frontier past it, at
most to `f + alloc n l`, within `time n l` instructions. Memory below `f`, the radix, `half`, `pa`
and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 57) {z : ℤ} {d f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpa : IntAt w x.mem (x.regs pa) z f) (hpb : NatAt w x.mem (x.regs pb) d f) (hd : 0 < d)
    (hfit : Fits w (f + alloc (Nat.log 2 z.natAbs + 1 + (Nat.log 2 d + 1))
      (digitLen w z.natAbs + digitLen w d))) :
    ∃ y, ExecWithin w program x y
        (time (Nat.log 2 z.natAbs + 1 + (Nat.log 2 d + 1)) (digitLen w z.natAbs + digitLen w d)) ∧
      y.regs res = f ∧ RatAt w y.mem f ((z : ℚ) / d) (y.regs frontier) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs frontier ≤ f + alloc (Nat.log 2 z.natAbs + 1 + (Nat.log 2 d + 1))
        (digitLen w z.natAbs + digitLen w d) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa ⊢
  rw [hpB] at hpb ⊢
  obtain ⟨g, hg⟩ : ∃ g, Nat.gcd z.natAbs d = g := ⟨_, rfl⟩
  have hg0 : 0 < g := hg ▸ Nat.gcd_pos_of_pos_right _ hd
  have hgd : g ≤ d := hg ▸ Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)
  have hlg : digitLen w g ≤ digitLen w d := digitLen_mono hgd
  have hlg' : digitLen w (g : ℤ).natAbs ≤ digitLen w d := by rw [Int.natAbs_natCast]; exact hlg
  have hgz : (g : ℤ) ∣ z := by rw [← hg]; exact Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
  obtain ⟨hnum, hden⟩ := num_den_div_natCast z hd
  rw [hg] at hnum hden
  have hal := alloc_le (a := Nat.log 2 z.natAbs) (b := Nat.log 2 d) (lz := digitLen w z.natAbs)
    hlg hlg' hlg
  have htl := time_le (a := Nat.log 2 z.natAbs) (b := Nat.log 2 d) (lz := digitLen w z.natAbs)
    hlg hlg' hlg
  have hzE := hpa.2.2
  have hdE := hpb.2
  unfold blockEnd at hzE hdE
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hpA1 : Fits w (pA + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hpA, hpB, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  -- `g = gcd (|z|, d)` at `f + 2`
  have e₁ : x₁.regs gcdPa = pA + 1 := by subst hx₁; wram_simp [hpA]
  have e₂ : x₁.regs gcdPb = pB := by subst hx₁; wram_simp [hpB]
  have e₃ : x₁.regs gcdBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs gcdHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₅ : x₁.regs gcdFrontier = f + 2 := by subst hx₁; wram_simp [hf]
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (NatGcd.exec hw (x₁.comap (natBank (k := 32) (n := 57) (by norm_num)))
    (A := z.natAbs) (B := d) (f := f + 2) e₃ e₄ e₅
    (by show Holds w x₁.mem (x₁.regs gcdPa) _; rw [e₁, em₁]; exact hpa.2.1)
    (by show blockEnd w (x₁.regs gcdPa) _ ≤ f + 2; rw [e₁]; unfold blockEnd; omega)
    (by show Holds w x₁.mem (x₁.regs gcdPb) _; rw [e₂, em₁]; exact hpb.1)
    (by show blockEnd w (x₁.regs gcdPb) _ ≤ f + 2; rw [e₂]; unfold blockEnd; omega)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hH₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  rw [hg] at hH₁ hlo₁
  have hres₁' : y₁.regs gcdRes = f + 2 := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs gcdFrontier = F := ⟨_, rfl⟩
  have hlo₁' : blockEnd w (f + 2) g ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + 2 + NatGcd.alloc (Nat.log 2 z.natAbs + Nat.log 2 d + 2)
      (digitLen w z.natAbs + digitLen w d) := hF₁ ▸ hhi₁
  have hE₁ := hlo₁'
  unfold blockEnd at hE₁
  have k₁ (j : Fin 57) (hj : 45 ≤ j.val) : y₁.regs j = x₁.regs j :=
    hout₁ j (natBank_ne _ (by omega))
  have m₁ : ∀ a < f + 2, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  wram_exec [hres₁', hF₁]
  refine WP.name fun x₂ hx₂ => ?_
  -- the integer `g` at `F₁`
  have e₆ : x₂.regs ionPa = f + 2 := by subst hx₂; wram_simp [hres₁']
  have e₇ : x₂.regs ionBeta = radix w := by
    subst hx₂; wram_simp; rw [k₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have e₈ : x₂.regs ionFrontier = F₁ := by subst hx₂; wram_simp [hF₁]
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IntOfNat.exec hw (x₂.comap (natBank (k := 17) (n := 57) (by norm_num)))
    (A := g) (f := F₁) e₇ e₈
    (by show NatAt w x₂.mem (x₂.regs ionPa) g F₁; rw [e₆, em₂]; exact ⟨hH₁, hlo₁'⟩)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hI₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  have hres₂' : y₂.regs ionRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs ionFrontier = F := ⟨_, rfl⟩
  have hI₂' : IntAt w y₂.mem F₁ (g : ℤ) F₂ := hF₂ ▸ hI₂
  have hhi₂' : F₂ ≤ F₁ + IntOfNat.alloc (digitLen w g) := hF₂ ▸ hhi₂
  have hF₁F₂ : F₁ < F₂ := by have := hI₂'.2.lt; omega
  have k₂ (j : Fin 57) (hj : 45 ≤ j.val) : y₂.regs j = x₂.regs j :=
    hout₂ j (natBank_ne _ (by omega))
  have m₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  wram_exec [hres₂', hF₂]
  refine WP.name fun x₃ hx₃ => ?_
  -- the numerator `z / g` at the address in `resq`
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have e₉ : x₃.regs divPa = pA := by
    subst hx₃; wram_simp; rw [k₂ pa (by decide)]; subst hx₂; wram_simp
    rw [k₁ pa (by decide)]; subst hx₁; wram_simp [hpA]
  have e₁₀ : x₃.regs divPb = F₁ := by subst hx₃; wram_simp [hres₂']
  have e₁₁ : x₃.regs divBeta = radix w := by
    subst hx₃; wram_simp; rw [k₂ beta (by decide)]; subst hx₂; wram_simp
    rw [k₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have e₁₂ : x₃.regs divHalf = w / 2 := by
    subst hx₃; wram_simp; rw [k₂ half (by decide)]; subst hx₂; wram_simp
    rw [k₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have e₁₃ : x₃.regs divFrontier = F₂ := by subst hx₃; wram_simp [hF₂]
  have hz₃ : IntAt w x₃.mem pA z F₂ := by
    refine (hpa.mono_mem fun a ha => ?_).mono (by omega)
    rw [em₃, m₂ a (by omega), m₁ a (by omega)]
  wram_call (IntDivExact.exec hw (x₃.comap (natBank (k := 45) (n := 57) (by norm_num)))
    (z := z) (d := (g : ℤ)) (f := F₂) e₁₁ e₁₂ e₁₃
    (by show IntAt w x₃.mem (x₃.regs divPa) z F₂; rw [e₉]; exact hz₃)
    (by show IntAt w x₃.mem (x₃.regs divPb) (g : ℤ) F₂; rw [e₁₀, em₃]; exact hI₂')
    (by exact_mod_cast hg0.ne') hgz (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hq₃, hI₃, -, -, -, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  obtain ⟨P₃, hP₃⟩ : ∃ P, y₃.regs divResq = P := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs divFrontier = F := ⟨_, rfl⟩
  have hq₃' : F₂ ≤ P₃ := hP₃ ▸ hq₃
  have hI₃' : IntAt w y₃.mem P₃ (z / (g : ℤ)) F₃ := hP₃ ▸ hF₃ ▸ hI₃
  have hhi₃' : F₃ ≤ F₂ + IntDiv.alloc (Nat.log 2 z.natAbs + 1) (digitLen w z.natAbs)
      (digitLen w (g : ℤ).natAbs) := hF₃ ▸ hhi₃
  have hP₃F₃ : P₃ < F₃ := hI₃'.lt
  have k₃ (j : Fin 57) (hj : 45 ≤ j.val) : y₃.regs j = x₃.regs j :=
    hout₃ j (natBank_ne _ (by omega))
  have m₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  wram_exec [hP₃, hF₃]
  refine WP.name fun x₄ hx₄ => ?_
  -- the denominator `d / g` at the address in `resq`
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have e₁₄ : x₄.regs ndPa = pB := by
    subst hx₄; wram_simp; rw [k₃ pb (by decide)]; subst hx₃; wram_simp
    rw [k₂ pb (by decide)]; subst hx₂; wram_simp
    rw [k₁ pb (by decide)]; subst hx₁; wram_simp [hpB]
  have e₁₅ : x₄.regs ndPb = f + 2 := by
    subst hx₄; wram_simp; rw [k₃ gp (by decide)]; subst hx₃; wram_simp
    rw [k₂ gp (by decide)]; subst hx₂; wram_simp [hres₁']
  have e₁₆ : x₄.regs ndBeta = radix w := by
    subst hx₄; wram_simp; rw [k₃ beta (by decide)]; subst hx₃; wram_simp
    rw [k₂ beta (by decide)]; subst hx₂; wram_simp
    rw [k₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have e₁₇ : x₄.regs ndHalf = w / 2 := by
    subst hx₄; wram_simp; rw [k₃ half (by decide)]; subst hx₃; wram_simp
    rw [k₂ half (by decide)]; subst hx₂; wram_simp
    rw [k₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have e₁₈ : x₄.regs ndFrontier = F₃ := by subst hx₄; wram_simp [hF₃]
  have hgH₄ : Holds w x₄.mem (f + 2) g := by
    refine hH₁.of_eqOn fun a _ ha => ?_
    unfold blockEnd at ha
    rw [em₄, m₃ a (by omega), m₂ a (by omega)]
  have hdH₄ : Holds w x₄.mem pB d := by
    refine hpb.1.of_eqOn fun a _ ha => ?_
    unfold blockEnd at ha
    rw [em₄, m₃ a (by omega), m₂ a (by omega), m₁ a (by omega)]
  wram_call (NatDivMod.exec hw (x₄.comap (natBank (k := 27) (n := 57) (by norm_num)))
    (A := d) (B := g) (f := F₃) e₁₆ e₁₇ e₁₈
    (by show Holds w x₄.mem (x₄.regs ndPa) d; rw [e₁₄]; exact hdH₄)
    (by show blockEnd w (x₄.regs ndPa) d ≤ F₃; rw [e₁₄]; unfold blockEnd; omega)
    (by show Holds w x₄.mem (x₄.regs ndPb) g; rw [e₁₅]; exact hgH₄)
    (by show blockEnd w (x₄.regs ndPb) g ≤ F₃; rw [e₁₅]; unfold blockEnd; omega)
    hg0 (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hr₄, -, hrq₄, hH₄, hqF₄, hhi₄, hmem₄, -, -, -, -⟩,
      hout₄⟩
  obtain ⟨R₄, hR₄⟩ : ∃ P, y₄.regs (natBank (k := 27) (n := 57) (by norm_num) NatDivMod.resr) = P :=
    ⟨_, rfl⟩
  obtain ⟨P₄, hP₄⟩ : ∃ P, y₄.regs ndResq = P := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs ndFrontier = F := ⟨_, rfl⟩
  have hr₄' : F₃ ≤ R₄ := hR₄ ▸ hr₄
  have hrq₄' : blockEnd w R₄ (d % g) ≤ P₄ := hR₄ ▸ hP₄ ▸ hrq₄
  have hH₄' : Holds w y₄.mem P₄ (d / g) := hP₄ ▸ hH₄
  have hqF₄' : blockEnd w P₄ (d / g) ≤ F₄ := hP₄ ▸ hF₄ ▸ hqF₄
  have hhi₄' : F₄ ≤ F₃ + NatDivMod.alloc (Nat.log 2 d + 1) (digitLen w d) (digitLen w g) :=
    hF₄ ▸ hhi₄
  have hP₄F₃ : F₃ < P₄ := by unfold blockEnd at hrq₄'; omega
  have k₄ (j : Fin 57) (hj : 45 ≤ j.val) : y₄.regs j = x₄.regs j :=
    hout₄ j (natBank_ne _ (by omega))
  have m₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  -- registers kept through the calls
  have r_res : y₄.regs res = f := by
    rw [k₄ res (by decide)]; subst hx₄; wram_simp; rw [k₃ res (by decide)]; subst hx₃; wram_simp
    rw [k₂ res (by decide)]; subst hx₂; wram_simp
    rw [k₁ res (by decide)]; subst hx₁; wram_simp [hf]
  have r_one : y₄.regs one = 1 := by
    rw [k₄ one (by decide)]; subst hx₄; wram_simp; rw [k₃ one (by decide)]; subst hx₃; wram_simp
    rw [k₂ one (by decide)]; subst hx₂; wram_simp
    rw [k₁ one (by decide)]; subst hx₁; wram_simp
  have r_np : y₄.regs np = P₃ := by
    rw [k₄ np (by decide)]; subst hx₄; wram_simp [hP₃]
  have r_beta : y₄.regs beta = radix w := by
    rw [k₄ beta (by decide)]; subst hx₄; wram_simp; rw [k₃ beta (by decide)]; subst hx₃; wram_simp
    rw [k₂ beta (by decide)]; subst hx₂; wram_simp
    rw [k₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have r_half : y₄.regs half = w / 2 := by
    rw [k₄ half (by decide)]; subst hx₄; wram_simp; rw [k₃ half (by decide)]; subst hx₃; wram_simp
    rw [k₂ half (by decide)]; subst hx₂; wram_simp
    rw [k₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have r_pa : y₄.regs pa = pA := by
    rw [k₄ pa (by decide)]; subst hx₄; wram_simp; rw [k₃ pa (by decide)]; subst hx₃; wram_simp
    rw [k₂ pa (by decide)]; subst hx₂; wram_simp
    rw [k₁ pa (by decide)]; subst hx₁; wram_simp [hpA]
  have r_pb : y₄.regs pb = pB := by
    rw [k₄ pb (by decide)]; subst hx₄; wram_simp; rw [k₃ pb (by decide)]; subst hx₃; wram_simp
    rw [k₂ pb (by decide)]; subst hx₂; wram_simp
    rw [k₁ pb (by decide)]; subst hx₁; wram_simp [hpB]
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  wram_exec [hP₄, hF₄, r_res, r_one, r_np]
  have hqE := hqF₄'
  unfold blockEnd at hqE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [r_res]
  · wram_simp
    refine ⟨by omega, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self, hnum]
      exact (((hI₃'.mono_mem fun a ha => m₄ a ha).update_of_lt (by omega)).update_of_lt
        (by omega)).mono (by omega)
    · rw [Function.update_self, hden]
      exact NatAt.update_of_lt (NatAt.update_of_lt ⟨hH₄', hqF₄'⟩ (by omega)) (by omega)
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    omega
  · intro a ha
    wram_simp
    rw [m₄ a (by omega), m₃ a (by omega), m₂ a (by omega), m₁ a (by omega)]
  · wram_simp [r_beta]
  · wram_simp [r_half]
  · wram_simp [r_pa]
  · wram_simp [r_pb]

/-- **Making a rational on renamed registers.** `RatMake.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 57 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {z : ℤ} {d f : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpa : IntAt w x.mem (x.regs (g pa)) z f)
    (hpb : NatAt w x.mem (x.regs (g pb)) d f) (hd : 0 < d)
    (hfit : Fits w (f + alloc (Nat.log 2 z.natAbs + 1 + (Nat.log 2 d + 1))
      (digitLen w z.natAbs + digitLen w d))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time (Nat.log 2 z.natAbs + 1 + (Nat.log 2 d + 1)) (digitLen w z.natAbs + digitLen w d)) ∧
      y.regs (g res) = f ∧ RatAt w y.mem f ((z : ℚ) / d) (y.regs (g frontier)) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs (g frontier) ≤ f + alloc (Nat.log 2 z.natAbs + 1 + (Nat.log 2 d + 1))
        (digitLen w z.natAbs + digitLen w d) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpa hpb hd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end RatMake

/-! ### The register file of the rational routines and its calls -/

namespace RatArith

/-- The source pointer of `NatCopy` (bank register `NatCopy.pa`). -/
abbrev copyPa : Fin 77 := 0
/-- The radix of `NatCopy` (bank register `NatCopy.beta`). -/
abbrev copyBeta : Fin 77 := 1
/-- The frontier of `NatCopy` (bank register `NatCopy.frontier`). -/
abbrev copyFrontier : Fin 77 := 2
/-- The result of `NatCopy` (bank register `NatCopy.res`). -/
abbrev copyRes : Fin 77 := 3
/-- The first operand of `NatMul` (bank register `NatMul.pa`). -/
abbrev nmPa : Fin 77 := 0
/-- The second operand of `NatMul` (bank register `NatMul.pb`). -/
abbrev nmPb : Fin 77 := 1
/-- The radix of `NatMul` (bank register `NatMul.beta`). -/
abbrev nmBeta : Fin 77 := 2
/-- The frontier of `NatMul` (bank register `NatMul.frontier`). -/
abbrev nmFrontier : Fin 77 := 3
/-- The result of `NatMul` (bank register `NatMul.res`). -/
abbrev nmRes : Fin 77 := 4
/-- The operand of `IntOfNat` and of `IntNeg` (bank register `IntOfNat.pa`, `IntNeg.pa`). -/
abbrev unPa : Fin 77 := 11
/-- The radix of `IntOfNat` and of `IntNeg` (bank register `IntOfNat.beta`, `IntNeg.beta`). -/
abbrev unBeta : Fin 77 := 12
/-- The frontier of `IntOfNat` and of `IntNeg` (bank register `IntOfNat.frontier`,
`IntNeg.frontier`). -/
abbrev unFrontier : Fin 77 := 13
/-- The result of `IntOfNat` and of `IntNeg` (bank register `IntOfNat.res`, `IntNeg.res`). -/
abbrev unRes : Fin 77 := 14
/-- The first operand of `IntCmp` (bank register `IntCmp.pa`). -/
abbrev icPa : Fin 77 := 12
/-- The second operand of `IntCmp` (bank register `IntCmp.pb`). -/
abbrev icPb : Fin 77 := 13
/-- The answer of `IntCmp` (bank register `IntCmp.ord`). -/
abbrev icOrd : Fin 77 := 14
/-- The first operand of `IntAdd` and of `IntSub` (bank register `IntAdd.pa`). -/
abbrev opPa : Fin 77 := 16
/-- The second operand of `IntAdd` and of `IntSub` (bank register `IntAdd.pb`). -/
abbrev opPb : Fin 77 := 17
/-- The radix of `IntAdd` and of `IntSub` (bank register `IntAdd.beta`). -/
abbrev opBeta : Fin 77 := 18
/-- The frontier of `IntAdd` and of `IntSub` (bank register `IntAdd.frontier`). -/
abbrev opFrontier : Fin 77 := 19
/-- The result of `IntAdd` and of `IntSub` (bank register `IntAdd.res`). -/
abbrev opRes : Fin 77 := 20
/-- The first operand of `IntMul` (bank register `IntMul.pa`). -/
abbrev imPa : Fin 77 := 25
/-- The second operand of `IntMul` (bank register `IntMul.pb`). -/
abbrev imPb : Fin 77 := 26
/-- The radix of `IntMul` (bank register `IntMul.beta`). -/
abbrev imBeta : Fin 77 := 27
/-- The frontier of `IntMul` (bank register `IntMul.frontier`). -/
abbrev imFrontier : Fin 77 := 28
/-- The result of `IntMul` (bank register `IntMul.res`). -/
abbrev imRes : Fin 77 := 29
/-- The integer of `RatMake` (bank register `RatMake.pa`). -/
abbrev mkPa : Fin 77 := 45
/-- The natural number of `RatMake` (bank register `RatMake.pb`). -/
abbrev mkPb : Fin 77 := 46
/-- The radix of `RatMake` (bank register `RatMake.beta`). -/
abbrev mkBeta : Fin 77 := 47
/-- The half width of `RatMake` (bank register `RatMake.half`). -/
abbrev mkHalf : Fin 77 := 48
/-- The frontier of `RatMake` (bank register `RatMake.frontier`). -/
abbrev mkFrontier : Fin 77 := 49
/-- The result of `RatMake` (bank register `RatMake.res`). -/
abbrev mkRes : Fin 77 := 50
/-- Address of the first operand (preserved). -/
abbrev pa : Fin 77 := 57
/-- Address of the second operand (preserved). -/
abbrev pb : Fin 77 := 58
/-- The radix (preserved). -/
abbrev beta : Fin 77 := 59
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 77 := 60
/-- The frontier. -/
abbrev frontier : Fin 77 := 61
/-- The result: the address of the new rational, the initial frontier. -/
abbrev res : Fin 77 := 62
/-- Constant one. -/
abbrev one : Fin 77 := 63
/-- The answer of a comparison. -/
abbrev ord : Fin 77 := 64
/-- Scratch. -/
abbrev t : Fin 77 := 65
/-- Scratch. -/
abbrev u : Fin 77 := 66
/-- A pointer: the numerator of the first operand. -/
abbrev r₀ : Fin 77 := 67
/-- A pointer: the denominator of the first operand. -/
abbrev r₁ : Fin 77 := 68
/-- A pointer: the numerator of the second operand. -/
abbrev r₂ : Fin 77 := 69
/-- A pointer: the denominator of the second operand. -/
abbrev r₃ : Fin 77 := 70
/-- A pointer to an intermediate result. -/
abbrev r₄ : Fin 77 := 71
/-- A pointer to an intermediate result. -/
abbrev r₅ : Fin 77 := 72
/-- A pointer to an intermediate result. -/
abbrev r₆ : Fin 77 := 73
/-- A pointer to an intermediate result. -/
abbrev r₇ : Fin 77 := 74
/-- A pointer to the numerator to reduce. -/
abbrev r₈ : Fin 77 := 75
/-- A pointer to the denominator to reduce. -/
abbrev r₉ : Fin 77 := 76

/-- A register at or above `57` is not a register of the subroutine banks. -/
theorem ne_of_val_lt {j i : Fin 77} (hj : 57 ≤ j.val) (hi : i.val < 57) : j ≠ i := fun h => by
  rw [h] at hj; omega

/-! #### The calls -/

/-- Copy the block at `src` to the frontier with `NatCopy`; its address goes to `dst`. -/
def natCopyAt (src dst : Fin 77) : Code .standard 77 := ram[
  copyPa ← src; copyBeta ← beta; copyFrontier ← frontier;
  ⟪NatCopy.program.rename (natBank (by norm_num))⟫;
  dst ← copyRes; frontier ← copyFrontier ]

/-- **Copy.** `natCopyAt src dst` writes a copy of the block of `A` at the address in `src` at the
frontier `F`, puts `F` into `dst` and advances the frontier past the copy. Memory below `F` and
the registers `≥ 57` other than the frontier and `dst` are unchanged. -/
theorem natCopyAt_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {src dst : Fin 77}
    (hdst : 57 ≤ dst.val) (hdf : dst ≠ frontier) {A F : ℕ}
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F)
    (hA : NatAt w x.mem (x.regs src) A F) (hfit : Fits w (F + NatCopy.alloc (digitLen w A))) :
    ∃ y, ExecWithin w (natCopyAt src dst) x y (NatCopy.time (digitLen w A) + 5) ∧
      y.regs dst = F ∧ NatAt w y.mem F A (y.regs frontier) ∧
      y.regs frontier ≤ F + NatCopy.alloc (digitLen w A) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 77, 57 ≤ j.val → j ≠ frontier → j ≠ dst → y.regs j = x.regs j := by
  unfold natCopyAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs copyPa = x.regs src := by subst hx₁; wram_simp
  have e₂ : x₁.regs copyBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₃ : x₁.regs copyFrontier = F := by subst hx₁; wram_simp [hF]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 77) (hj : 57 ≤ j.val) : x₁.regs j = x.regs j := by
    have h₀ := ne_of_val_lt hj (i := copyPa) (by decide)
    have h₁ := ne_of_val_lt hj (i := copyBeta) (by decide)
    have h₂ := ne_of_val_lt hj (i := copyFrontier) (by decide)
    subst hx₁; wram_simp
  wram_call (NatCopy.exec hw (x₁.comap (natBank (k := 11) (n := 77) (by norm_num))) (A := A)
    (f := F) e₂ e₃ (by show Holds w x₁.mem (x₁.regs copyPa) A; rw [e₁, em]; exact hA.1)
    (by show blockEnd w (x₁.regs copyPa) A ≤ F; rw [e₁]; exact hA.2) hfit)
    renamed (natBank_injective _) with y ⟨⟨hres, hH, hlo, hhi, hmem, -, -⟩, hout⟩
  have hres' : y.regs copyRes = F := hres
  have hd₂ : dst ≠ copyFrontier := ne_of_val_lt hdst (by decide)
  wram_exec [hres']
  refine ⟨by wram_simp, ⟨by wram_simp; exact hH, by wram_simp; exact hlo⟩,
    by wram_simp; exact hhi, fun a ha => by wram_simp; rw [hmem a ha, em], fun j hj hjf hjd => ?_⟩
  wram_simp
  rw [hout j (natBank_ne _ (by omega)), hx₁j j hj]

/-- Copy the integer at `src` to the frontier: its sign cell, then its magnitude block with
`NatCopy`; its address goes to `dst`. -/
def intCopyAt (src dst : Fin 77) : Code .standard 77 := ram[
  u ← *src; *frontier ← u; copyPa ← src + one; copyBeta ← beta; copyFrontier ← frontier + one;
  ⟪NatCopy.program.rename (natBank (by norm_num))⟫;
  dst ← frontier; frontier ← copyFrontier ]

/-- **Copy of an integer.** `intCopyAt src dst` writes a copy of the integer `z` at the address in
`src` at the frontier `F`, puts `F` into `dst` and advances the frontier past the copy. Memory
below `F` and the registers `≥ 57` other than the frontier, `dst` and `u` are unchanged. -/
theorem intCopyAt_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {src dst : Fin 77}
    (hsu : src ≠ u) (hdst : 57 ≤ dst.val) (hdf : dst ≠ frontier) {z : ℤ} {F : ℕ}
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F) (hone : x.regs one = 1)
    (hz : IntAt w x.mem (x.regs src) z F) (hfit : Fits w (F + digitLen w z.natAbs + 2)) :
    ∃ y, ExecWithin w (intCopyAt src dst) x y (NatCopy.time (digitLen w z.natAbs) + 7) ∧
      y.regs dst = F ∧ IntAt w y.mem F z (y.regs frontier) ∧
      y.regs frontier ≤ F + digitLen w z.natAbs + 2 ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 77, 57 ≤ j.val → j ≠ frontier → j ≠ dst → j ≠ u → y.regs j = x.regs j := by
  obtain ⟨pz, hpz⟩ : ∃ p, x.regs src = p := ⟨_, rfl⟩
  rw [hpz] at hz
  obtain ⟨hs, hH, hE⟩ := hz
  have hE' := hE
  unfold blockEnd at hE'
  have h1 : Fits w 1 := fits_one (by omega)
  have hF1 : Fits w (F + 1) := hfit.of_le (by omega)
  have hp1 : Fits w (pz + 1) := hfit.of_le (by omega)
  unfold intCopyAt
  wram_exec [hpz, hF, hone]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs copyPa = pz + 1 := by subst hx₁; wram_simp [hpz, hone]
  have e₂ : x₁.regs copyBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₃ : x₁.regs copyFrontier = F + 1 := by subst hx₁; wram_simp [hF, hone]
  have em : ∀ a, a ≠ F → x₁.mem a = x.mem a := by intro a ha; subst hx₁; wram_simp [hF]
  have emF : x₁.mem F = if z < 0 then 1 else 0 := by subst hx₁; wram_simp [hpz, hF, hs]
  have hx₁j (j : Fin 77) (hj : 57 ≤ j.val) (hju : j ≠ u) : x₁.regs j = x.regs j := by
    have h₀ := ne_of_val_lt hj (i := copyPa) (by decide)
    have h₁ := ne_of_val_lt hj (i := copyBeta) (by decide)
    have h₂ := ne_of_val_lt hj (i := copyFrontier) (by decide)
    subst hx₁; wram_simp
  wram_call (NatCopy.exec hw (x₁.comap (natBank (k := 11) (n := 77) (by norm_num)))
    (A := z.natAbs) (f := F + 1) e₂ e₃
    (by show Holds w x₁.mem (x₁.regs copyPa) _; rw [e₁]
        exact hH.of_eqOn fun a _ ha => em a (by unfold blockEnd at ha; omega))
    (by show blockEnd w (x₁.regs copyPa) _ ≤ F + 1; rw [e₁]; unfold blockEnd; omega)
    (by unfold NatCopy.alloc; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y ⟨⟨-, hH', hlo, hhi, hmem, -, -⟩, hout⟩
  have hyF : y.regs frontier = F := by
    rw [hout frontier (natBank_ne _ (by decide)), hx₁j frontier (by decide) (by decide), hF]
  have hd₂ : dst ≠ copyFrontier := ne_of_val_lt hdst (by decide)
  have hlo' : blockEnd w (F + 1) z.natAbs ≤ y.regs copyFrontier := hlo
  have hhi' : y.regs copyFrontier ≤ F + 1 + NatCopy.alloc (digitLen w z.natAbs) := hhi
  unfold NatCopy.alloc at hhi'
  wram_exec [hyF]
  refine ⟨by wram_simp, ⟨by wram_simp; rw [hmem F (by omega), emF], by wram_simp; exact hH',
    by wram_simp; exact hlo'⟩, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem a (by omega), em a (by omega)],
    fun j hj hjf hjd hju => ?_⟩
  wram_simp
  rw [hout j (natBank_ne _ (by omega)), hx₁j j hj hju]

/-- The integer `A` for the block at `src`, at the frontier, with `IntOfNat`; its address goes to
`dst`. -/
def intOfNatAt (src dst : Fin 77) : Code .standard 77 := ram[
  unPa ← src; unBeta ← beta; unFrontier ← frontier;
  ⟪IntOfNat.program.rename (natBank (by norm_num))⟫;
  dst ← unRes; frontier ← unFrontier ]

/-- **From a natural number.** `intOfNatAt src dst` writes the integer `A` for the block of `A` at
the address in `src` at the frontier `F`, puts `F` into `dst` and advances the frontier past it.
Memory below `F` and the registers `≥ 57` other than the frontier and `dst` are unchanged. -/
theorem intOfNatAt_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {src dst : Fin 77}
    (hdst : 57 ≤ dst.val) (hdf : dst ≠ frontier) {A F : ℕ}
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F)
    (hA : NatAt w x.mem (x.regs src) A F) (hfit : Fits w (F + IntOfNat.alloc (digitLen w A))) :
    ∃ y, ExecWithin w (intOfNatAt src dst) x y (IntOfNat.time (digitLen w A) + 5) ∧
      y.regs dst = F ∧ IntAt w y.mem F (A : ℤ) (y.regs frontier) ∧
      y.regs frontier ≤ F + IntOfNat.alloc (digitLen w A) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 77, 57 ≤ j.val → j ≠ frontier → j ≠ dst → y.regs j = x.regs j := by
  unfold intOfNatAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs unPa = x.regs src := by subst hx₁; wram_simp
  have e₂ : x₁.regs unBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₃ : x₁.regs unFrontier = F := by subst hx₁; wram_simp [hF]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 77) (hj : 57 ≤ j.val) : x₁.regs j = x.regs j := by
    have h₀ := ne_of_val_lt hj (i := unPa) (by decide)
    have h₁ := ne_of_val_lt hj (i := unBeta) (by decide)
    have h₂ := ne_of_val_lt hj (i := unFrontier) (by decide)
    subst hx₁; wram_simp
  wram_call (IntOfNat.exec hw (x₁.comap (natBank (k := 17) (n := 77) (by norm_num))) (A := A)
    (f := F) e₂ e₃ (by show NatAt w x₁.mem (x₁.regs unPa) A F; rw [e₁, em]; exact hA) hfit)
    renamed (natBank_injective _) with y ⟨⟨hres, hI, hhi, hmem, -, -⟩, hout⟩
  have hres' : y.regs unRes = F := hres
  have hd₂ : dst ≠ unFrontier := ne_of_val_lt hdst (by decide)
  wram_exec [hres']
  refine ⟨by wram_simp, by wram_simp; exact hI, by wram_simp; exact hhi,
    fun a ha => by wram_simp; rw [hmem a ha, em], fun j hj hjf hjd => ?_⟩
  wram_simp
  rw [hout j (natBank_ne _ (by omega)), hx₁j j hj]

/-- The negation of the integer at `src`, at the frontier, with `IntNeg`; its address goes to
`dst`. -/
def intNegAt (src dst : Fin 77) : Code .standard 77 := ram[
  unPa ← src; unBeta ← beta; unFrontier ← frontier;
  ⟪IntNeg.program.rename (natBank (by norm_num))⟫;
  dst ← unRes; frontier ← unFrontier ]

/-- **Negation.** `intNegAt src dst` writes `-z` for the integer `z` at the address in `src` at the
frontier `F`, puts `F` into `dst` and advances the frontier past it. Memory below `F` and the
registers `≥ 57` other than the frontier and `dst` are unchanged. -/
theorem intNegAt_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {src dst : Fin 77}
    (hdst : 57 ≤ dst.val) (hdf : dst ≠ frontier) {z : ℤ} {F : ℕ}
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F)
    (hz : IntAt w x.mem (x.regs src) z F)
    (hfit : Fits w (F + IntNeg.alloc (digitLen w z.natAbs))) :
    ∃ y, ExecWithin w (intNegAt src dst) x y (IntNeg.time (digitLen w z.natAbs) + 5) ∧
      y.regs dst = F ∧ IntAt w y.mem F (-z) (y.regs frontier) ∧
      y.regs frontier ≤ F + IntNeg.alloc (digitLen w z.natAbs) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 77, 57 ≤ j.val → j ≠ frontier → j ≠ dst → y.regs j = x.regs j := by
  unfold intNegAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs unPa = x.regs src := by subst hx₁; wram_simp
  have e₂ : x₁.regs unBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₃ : x₁.regs unFrontier = F := by subst hx₁; wram_simp [hF]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 77) (hj : 57 ≤ j.val) : x₁.regs j = x.regs j := by
    have h₀ := ne_of_val_lt hj (i := unPa) (by decide)
    have h₁ := ne_of_val_lt hj (i := unBeta) (by decide)
    have h₂ := ne_of_val_lt hj (i := unFrontier) (by decide)
    subst hx₁; wram_simp
  wram_call (IntNeg.exec hw (x₁.comap (natBank (k := 20) (n := 77) (by norm_num))) (z := z)
    (f := F) e₂ e₃ (by show IntAt w x₁.mem (x₁.regs unPa) z F; rw [e₁, em]; exact hz) hfit)
    renamed (natBank_injective _) with y ⟨⟨hres, hI, hhi, hmem, -, -⟩, hout⟩
  have hres' : y.regs unRes = F := hres
  have hd₂ : dst ≠ unFrontier := ne_of_val_lt hdst (by decide)
  wram_exec [hres']
  refine ⟨by wram_simp, by wram_simp; exact hI, by wram_simp; exact hhi,
    fun a ha => by wram_simp; rw [hmem a ha, em], fun j hj hjf hjd => ?_⟩
  wram_simp
  rw [hout j (natBank_ne _ (by omega)), hx₁j j hj]

/-- The product of the integers at `s₁` and `s₂`, at the frontier, with `IntMul`; its address goes
to `dst`. -/
def intMulAt (s₁ s₂ dst : Fin 77) : Code .standard 77 := ram[
  imPa ← s₁; imPb ← s₂; imBeta ← beta; imFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  dst ← imRes; frontier ← imFrontier ]

/-- **Multiplication.** `intMulAt s₁ s₂ dst` writes `z₁ z₂` for the integers `z₁`, `z₂` at the
addresses in `s₁`, `s₂` at the frontier `F`, puts `F` into `dst` and advances the frontier past
it. Memory below `F` and the registers `≥ 57` other than the frontier and `dst` are unchanged. -/
theorem intMulAt_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {s₁ s₂ dst : Fin 77}
    (hs₂ : 57 ≤ s₂.val) (hdst : 57 ≤ dst.val) (hdf : dst ≠ frontier) {z₁ z₂ : ℤ} {F : ℕ}
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F)
    (h₁ : IntAt w x.mem (x.regs s₁) z₁ F) (h₂ : IntAt w x.mem (x.regs s₂) z₂ F)
    (hfit : Fits w (F + IntMul.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs))) :
    ∃ y, ExecWithin w (intMulAt s₁ s₂ dst) x y
        (IntMul.time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) + 6) ∧
      y.regs dst = F ∧ IntAt w y.mem F (z₁ * z₂) (y.regs frontier) ∧
      y.regs frontier ≤ F + IntMul.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 77, 57 ≤ j.val → j ≠ frontier → j ≠ dst → y.regs j = x.regs j := by
  have hs₂' := ne_of_val_lt hs₂ (i := imPa) (by decide)
  unfold intMulAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs imPa = x.regs s₁ := by subst hx₁; wram_simp
  have e₂ : x₁.regs imPb = x.regs s₂ := by subst hx₁; wram_simp
  have e₃ : x₁.regs imBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs imFrontier = F := by subst hx₁; wram_simp [hF]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 77) (hj : 57 ≤ j.val) : x₁.regs j = x.regs j := by
    have h₀ := ne_of_val_lt hj (i := imPa) (by decide)
    have h₁ := ne_of_val_lt hj (i := imPb) (by decide)
    have h₂ := ne_of_val_lt hj (i := imBeta) (by decide)
    have h₃ := ne_of_val_lt hj (i := imFrontier) (by decide)
    subst hx₁; wram_simp
  wram_call (IntMul.exec hw (x₁.comap (natBank (k := 36) (n := 77) (by norm_num))) (z₁ := z₁)
    (z₂ := z₂) (f := F) e₃ e₄ (by show IntAt w x₁.mem (x₁.regs imPa) z₁ F; rw [e₁, em]; exact h₁)
    (by show IntAt w x₁.mem (x₁.regs imPb) z₂ F; rw [e₂, em]; exact h₂) hfit)
    renamed (natBank_injective _) with y ⟨⟨hres, hI, hhi, hmem, -, -, -⟩, hout⟩
  have hres' : y.regs imRes = F := hres
  have hd₂ : dst ≠ imFrontier := ne_of_val_lt hdst (by decide)
  wram_exec [hres']
  refine ⟨by wram_simp, by wram_simp; exact hI, by wram_simp; exact hhi,
    fun a ha => by wram_simp; rw [hmem a ha, em], fun j hj hjf hjd => ?_⟩
  wram_simp
  rw [hout j (natBank_ne _ (by omega)), hx₁j j hj]

/-- The product of the blocks at `s₁` and `s₂`, at the frontier, with `NatMul`; its address goes
to `dst`. -/
def natMulAt (s₁ s₂ dst : Fin 77) : Code .standard 77 := ram[
  nmPa ← s₁; nmPb ← s₂; nmBeta ← beta; nmFrontier ← frontier;
  ⟪NatMul.program.rename (natBank (by norm_num))⟫;
  dst ← nmRes; frontier ← nmFrontier ]

/-- **Multiplication of natural numbers.** `natMulAt s₁ s₂ dst` writes `A B` for the blocks of `A`,
`B` at the addresses in `s₁`, `s₂` at the frontier `F`, puts `F` into `dst` and advances the
frontier past it. Memory below `F` and the registers `≥ 57` other than the frontier and `dst` are
unchanged. -/
theorem natMulAt_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {s₁ s₂ dst : Fin 77}
    (hs₂ : 57 ≤ s₂.val) (hdst : 57 ≤ dst.val) (hdf : dst ≠ frontier) {A B F : ℕ}
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F)
    (h₁ : NatAt w x.mem (x.regs s₁) A F) (h₂ : NatAt w x.mem (x.regs s₂) B F)
    (hfit : Fits w (F + NatMul.alloc (digitLen w A) (digitLen w B))) :
    ∃ y, ExecWithin w (natMulAt s₁ s₂ dst) x y (NatMul.time (digitLen w A) (digitLen w B) + 6) ∧
      y.regs dst = F ∧ NatAt w y.mem F (A * B) (y.regs frontier) ∧
      y.regs frontier ≤ F + NatMul.alloc (digitLen w A) (digitLen w B) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 77, 57 ≤ j.val → j ≠ frontier → j ≠ dst → y.regs j = x.regs j := by
  have hs₂' := ne_of_val_lt hs₂ (i := nmPa) (by decide)
  unfold natMulAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs nmPa = x.regs s₁ := by subst hx₁; wram_simp
  have e₂ : x₁.regs nmPb = x.regs s₂ := by subst hx₁; wram_simp
  have e₃ : x₁.regs nmBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs nmFrontier = F := by subst hx₁; wram_simp [hF]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 77) (hj : 57 ≤ j.val) : x₁.regs j = x.regs j := by
    have h₀ := ne_of_val_lt hj (i := nmPa) (by decide)
    have h₁ := ne_of_val_lt hj (i := nmPb) (by decide)
    have h₂ := ne_of_val_lt hj (i := nmBeta) (by decide)
    have h₃ := ne_of_val_lt hj (i := nmFrontier) (by decide)
    subst hx₁; wram_simp
  wram_call (NatMul.exec hw (x₁.comap (natBank (k := 25) (n := 77) (by norm_num))) (A := A)
    (B := B) (f := F) e₃ e₄ (by show Holds w x₁.mem (x₁.regs nmPa) A; rw [e₁, em]; exact h₁.1)
    (by show blockEnd w (x₁.regs nmPa) A ≤ F; rw [e₁]; exact h₁.2)
    (by show Holds w x₁.mem (x₁.regs nmPb) B; rw [e₂, em]; exact h₂.1)
    (by show blockEnd w (x₁.regs nmPb) B ≤ F; rw [e₂]; exact h₂.2) hfit)
    renamed (natBank_injective _) with y ⟨⟨hres, hH, hlo, hhi, hmem, -, -, -⟩, hout⟩
  have hres' : y.regs nmRes = F := hres
  have hd₂ : dst ≠ nmFrontier := ne_of_val_lt hdst (by decide)
  wram_exec [hres']
  refine ⟨by wram_simp, ⟨by wram_simp; exact hH, by wram_simp; exact hlo⟩,
    by wram_simp; exact hhi, fun a ha => by wram_simp; rw [hmem a ha, em], fun j hj hjf hjd => ?_⟩
  wram_simp
  rw [hout j (natBank_ne _ (by omega)), hx₁j j hj]

/-- `op` (`IntAdd.program` or `IntSub.program`) on the integers at `s₁` and `s₂`, at the
frontier; the address of the result goes to `dst`. -/
def intOpAt (op : Code .standard 30) (s₁ s₂ dst : Fin 77) : Code .standard 77 := ram[
  opPa ← s₁; opPb ← s₂; opBeta ← beta; opFrontier ← frontier;
  ⟪op.rename (natBank (by norm_num))⟫;
  dst ← opRes; frontier ← opFrontier ]

/-- The specification of `IntAdd.program` (`IntAdd.exec`) for an operation `F` on integers in
place of `+`; `IntSub.program` satisfies it for `-` (`IntSub.exec`). -/
def OpSpec (w : ℕ) (op : Code .standard 30) (F : ℤ → ℤ → ℤ) : Prop :=
  ∀ (x : Data 30) {z₁ z₂ : ℤ} {f : ℕ}, x.regs IntAdd.beta = radix w →
    x.regs IntAdd.frontier = f → IntAt w x.mem (x.regs IntAdd.pa) z₁ f →
    IntAt w x.mem (x.regs IntAdd.pb) z₂ f →
    Fits w (f + IntAdd.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs)) →
    ∃ y, ExecWithin w op x y (IntAdd.time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs)) ∧
      y.regs IntAdd.res = f ∧ IntAt w y.mem f (F z₁ z₂) (y.regs IntAdd.frontier) ∧
      y.regs IntAdd.frontier ≤ f + IntAdd.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs IntAdd.beta = radix w ∧ y.regs IntAdd.pa = x.regs IntAdd.pa ∧
      y.regs IntAdd.pb = x.regs IntAdd.pb

/-- `IntAdd.program` adds. -/
theorem opSpec_add {w : ℕ} (hw : 2 ≤ w) : OpSpec w IntAdd.program (· + ·) :=
  fun x _ _ _ hb hf h₁ h₂ hfit => IntAdd.exec hw x hb hf h₁ h₂ hfit

/-- `IntSub.program` subtracts. -/
theorem opSpec_sub {w : ℕ} (hw : 2 ≤ w) : OpSpec w IntSub.program (· - ·) :=
  fun x _ _ _ hb hf h₁ h₂ hfit => IntSub.exec hw x hb hf h₁ h₂ hfit

/-- **Addition or subtraction.** For `op` satisfying `OpSpec w op F`, `intOpAt op s₁ s₂ dst` writes
`F z₁ z₂` for the integers `z₁`, `z₂` at the addresses in `s₁`, `s₂` at the frontier `F`, puts `F`
into `dst` and advances the frontier past it. Memory below `F` and the registers `≥ 57` other than
the frontier and `dst` are unchanged. -/
theorem intOpAt_exec {w : ℕ} {op : Code .standard 30} {G : ℤ → ℤ → ℤ} (hop : OpSpec w op G)
    (x : Data 77) {s₁ s₂ dst : Fin 77} (hs₂ : 57 ≤ s₂.val) (hdst : 57 ≤ dst.val)
    (hdf : dst ≠ frontier) {z₁ z₂ : ℤ} {F : ℕ} (hbeta : x.regs beta = radix w)
    (hF : x.regs frontier = F)
    (h₁ : IntAt w x.mem (x.regs s₁) z₁ F) (h₂ : IntAt w x.mem (x.regs s₂) z₂ F)
    (hfit : Fits w (F + IntAdd.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs))) :
    ∃ y, ExecWithin w (intOpAt op s₁ s₂ dst) x y
        (IntAdd.time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) + 6) ∧
      y.regs dst = F ∧ IntAt w y.mem F (G z₁ z₂) (y.regs frontier) ∧
      y.regs frontier ≤ F + IntAdd.alloc (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 77, 57 ≤ j.val → j ≠ frontier → j ≠ dst → y.regs j = x.regs j := by
  have hs₂' := ne_of_val_lt hs₂ (i := opPa) (by decide)
  unfold intOpAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs opPa = x.regs s₁ := by subst hx₁; wram_simp
  have e₂ : x₁.regs opPb = x.regs s₂ := by subst hx₁; wram_simp
  have e₃ : x₁.regs opBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs opFrontier = F := by subst hx₁; wram_simp [hF]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 77) (hj : 57 ≤ j.val) : x₁.regs j = x.regs j := by
    have h₀ := ne_of_val_lt hj (i := opPa) (by decide)
    have h₁ := ne_of_val_lt hj (i := opPb) (by decide)
    have h₂ := ne_of_val_lt hj (i := opBeta) (by decide)
    have h₃ := ne_of_val_lt hj (i := opFrontier) (by decide)
    subst hx₁; wram_simp
  wram_call (hop (x₁.comap (natBank (k := 30) (n := 77) (by norm_num))) (z₁ := z₁)
    (z₂ := z₂) (f := F) e₃ e₄ (by show IntAt w x₁.mem (x₁.regs opPa) z₁ F; rw [e₁, em]; exact h₁)
    (by show IntAt w x₁.mem (x₁.regs opPb) z₂ F; rw [e₂, em]; exact h₂) hfit)
    renamed (natBank_injective _) with y ⟨⟨hres, hI, hhi, hmem, -, -, -⟩, hout⟩
  have hres' : y.regs opRes = F := hres
  have hd₂ : dst ≠ opFrontier := ne_of_val_lt hdst (by decide)
  wram_exec [hres']
  refine ⟨by wram_simp, by wram_simp; exact hI, by wram_simp; exact hhi,
    fun a ha => by wram_simp; rw [hmem a ha, em], fun j hj hjf hjd => ?_⟩
  wram_simp
  rw [hout j (natBank_ne _ (by omega)), hx₁j j hj]

/-- Compare the integers at `s₁` and `s₂` with `IntCmp`; the answer goes to `ord`. -/
def intCmpAt (s₁ s₂ : Fin 77) : Code .standard 77 := ram[
  icPa ← s₁; icPb ← s₂; ⟪IntCmp.program.rename (natBank (by norm_num))⟫; ord ← icOrd ]

/-- **Comparison.** `intCmpAt s₁ s₂` leaves `0`, `1` or `2` in `ord` for `z₁ < z₂`, `z₁ = z₂` and
`z₁ > z₂`, for the integers `z₁`, `z₂` at the addresses in `s₁`, `s₂` below an address `F` that
fits a word. Memory and the registers `≥ 57` other than `ord` are unchanged. -/
theorem intCmpAt_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {s₁ s₂ : Fin 77}
    (hs₂ : 57 ≤ s₂.val) {z₁ z₂ : ℤ} {F : ℕ}
    (h₁ : IntAt w x.mem (x.regs s₁) z₁ F) (h₂ : IntAt w x.mem (x.regs s₂) z₂ F)
    (hfit : Fits w F) :
    ∃ y, ExecWithin w (intCmpAt s₁ s₂) x y
        (IntCmp.time (digitLen w z₁.natAbs) (digitLen w z₂.natAbs) + 3) ∧
      y.regs ord = (if z₁ < z₂ then 0 else if z₁ = z₂ then 1 else 2) ∧ y.mem = x.mem ∧
      ∀ j : Fin 77, 57 ≤ j.val → j ≠ ord → y.regs j = x.regs j := by
  have hs₂' := ne_of_val_lt hs₂ (i := icPa) (by decide)
  unfold intCmpAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs icPa = x.regs s₁ := by subst hx₁; wram_simp
  have e₂ : x₁.regs icPb = x.regs s₂ := by subst hx₁; wram_simp
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 77) (hj : 57 ≤ j.val) : x₁.regs j = x.regs j := by
    have h₀ := ne_of_val_lt hj (i := icPa) (by decide)
    have h₁ := ne_of_val_lt hj (i := icPb) (by decide)
    subst hx₁; wram_simp
  wram_call (IntCmp.exec hw (x₁.comap (natBank (k := 18) (n := 77) (by norm_num))) (z₁ := z₁)
    (z₂ := z₂) (f := F) (by show IntAt w x₁.mem (x₁.regs icPa) z₁ F; rw [e₁, em]; exact h₁)
    (by show IntAt w x₁.mem (x₁.regs icPb) z₂ F; rw [e₂, em]; exact h₂) hfit)
    renamed (natBank_injective _) with y ⟨⟨hord, hmem, -, -⟩, hout⟩
  have hord' : y.regs icOrd = if z₁ < z₂ then 0 else if z₁ = z₂ then 1 else 2 := hord
  wram_exec [hord']
  refine ⟨by wram_simp, by wram_simp; rw [hmem, em], fun j hj hjo => ?_⟩
  wram_simp
  rw [hout j (natBank_ne _ (by omega)), hx₁j j hj]

/-- Reduce the fraction of the integer at `sz` and the block at `sd` with `RatMake` at the
frontier, and copy its two pointer cells to the cells at the addresses `res` and `res + 1`,
reserved below the frontier. -/
def makeAt (sz sd : Fin 77) : Code .standard 77 := ram[
  mkPa ← sz; mkPb ← sd; mkBeta ← beta; mkHalf ← half; mkFrontier ← frontier;
  ⟪RatMake.program.rename (natBank (by norm_num))⟫;
  frontier ← mkFrontier;
  u ← *mkRes; *res ← u; t ← mkRes + one; u ← *t; t ← res + one; *t ← u ]

/-- **Reducing a fraction into reserved cells.** For the integer `z` at the address in `sz` and the
block of `d > 0` at the address in `sd`, below the frontier `F`, and two reserved cells `p`,
`p + 1` below `F` (`p` in `res`), `makeAt sz sd` writes `z / d` in lowest terms (`RatMake`) at the
frontier and its two pointers into the cells `p` and `p + 1`, which then hold the rational
`z / d`, whose numerator and denominator lie at or above `F + 2`. Memory below `F` other than the
two reserved cells, and the registers `≥ 57` other than the frontier, `t` and `u`, are
unchanged. -/
theorem makeAt_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {sz sd : Fin 77} (hsd : 57 ≤ sd.val)
    {z : ℤ} {d F p : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hF : x.regs frontier = F)
    (hone : x.regs one = 1) (hres : x.regs res = p) (hp : p + 1 < F)
    (hz : IntAt w x.mem (x.regs sz) z F) (hd : NatAt w x.mem (x.regs sd) d F) (hd0 : 0 < d)
    (hfit : Fits w (F + RatMake.alloc (Nat.log 2 z.natAbs + 1 + (Nat.log 2 d + 1))
      (digitLen w z.natAbs + digitLen w d))) :
    ∃ y, ExecWithin w (makeAt sz sd) x y
        (RatMake.time (Nat.log 2 z.natAbs + 1 + (Nat.log 2 d + 1))
          (digitLen w z.natAbs + digitLen w d) + 12) ∧
      RatAt w y.mem p ((z : ℚ) / d) (y.regs frontier) ∧ F + 2 ≤ y.mem p ∧
      F + 2 ≤ y.mem (p + 1) ∧
      y.regs frontier ≤ F + RatMake.alloc (Nat.log 2 z.natAbs + 1 + (Nat.log 2 d + 1))
        (digitLen w z.natAbs + digitLen w d) ∧
      (∀ a < F, a ≠ p → a ≠ p + 1 → y.mem a = x.mem a) ∧
      ∀ j : Fin 77, 57 ≤ j.val → j ≠ frontier → j ≠ t → j ≠ u → y.regs j = x.regs j := by
  have hal : 20 ≤ RatMake.alloc (Nat.log 2 z.natAbs + 1 + (Nat.log 2 d + 1))
      (digitLen w z.natAbs + digitLen w d) := by unfold RatMake.alloc; omega
  have h1 : Fits w 1 := fits_one (by omega)
  have hF1 : Fits w (F + 1) := hfit.of_le (by omega)
  have hp1 : Fits w (p + 1) := hfit.of_le (by omega)
  have hsd' := ne_of_val_lt hsd (i := mkPa) (by decide)
  unfold makeAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs mkPa = x.regs sz := by subst hx₁; wram_simp
  have e₂ : x₁.regs mkPb = x.regs sd := by subst hx₁; wram_simp
  have e₃ : x₁.regs mkBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs mkHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₅ : x₁.regs mkFrontier = F := by subst hx₁; wram_simp [hF]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 77) (hj : 57 ≤ j.val) : x₁.regs j = x.regs j := by
    have h₀ := ne_of_val_lt hj (i := mkPa) (by decide)
    have h₁ := ne_of_val_lt hj (i := mkPb) (by decide)
    have h₂ := ne_of_val_lt hj (i := mkBeta) (by decide)
    have h₃ := ne_of_val_lt hj (i := mkHalf) (by decide)
    have h₄ := ne_of_val_lt hj (i := mkFrontier) (by decide)
    subst hx₁; wram_simp
  wram_call (RatMake.exec hw (x₁.comap (natBank (k := 57) (n := 77) (by norm_num))) (z := z)
    (d := d) (f := F) e₃ e₄ e₅ (by show IntAt w x₁.mem (x₁.regs mkPa) z F; rw [e₁, em]; exact hz)
    (by show NatAt w x₁.mem (x₁.regs mkPb) d F; rw [e₂, em]; exact hd) hd0 hfit)
    renamed (natBank_injective _) with y ⟨⟨hres', hR, hnF, hdF, hhi, hmem, -, -, -, -⟩, hout⟩
  have hres'' : y.regs mkRes = F := hres'
  have hyone : y.regs one = 1 := by
    rw [hout one (natBank_ne _ (by decide)), hx₁j one (by decide), hone]
  have hyres : y.regs res = p := by
    rw [hout res (natBank_ne _ (by decide)), hx₁j res (by decide), hres]
  obtain ⟨F', hF'⟩ : ∃ F', y.regs mkFrontier = F' := ⟨_, rfl⟩
  have hR' : RatAt w y.mem F ((z : ℚ) / d) F' := hF' ▸ hR
  have hhi' : F' ≤ F + RatMake.alloc (Nat.log 2 z.natAbs + 1 + (Nat.log 2 d + 1))
      (digitLen w z.natAbs + digitLen w d) := hF' ▸ hhi
  obtain ⟨hFF', hRn, hRd⟩ := hR'
  wram_exec [hres'', hyone, hyres, hF']
  refine ⟨?_, ?_, ?_, by wram_simp; exact hhi', fun a ha hap hap1 => ?_, fun j hj hjf hjt hju => ?_⟩
  · wram_simp
    refine ⟨by omega, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact (hRn.update_of_lt (by omega)).update_of_lt (by omega)
    · rw [Function.update_self]
      exact NatAt.update_of_lt (NatAt.update_of_lt hRd (by omega)) (by omega)
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    rw [hmem a ha, em]
  · wram_simp
    rw [hout j (natBank_ne _ (by omega)), hx₁j j hj]

end RatArith

/-! ### From an integer -/

namespace RatOfInt

open RatArith

/-- Reserve the two pointer cells at the frontier, copy the integer `z` after them
(`RatArith.intCopyAt`), write the block `[1, 1]` of the denominator `1`, and the two pointers. -/
def program : Code .standard 77 := ram[
  one ← #1; res ← frontier; t ← one + one; frontier ← frontier + t;
  ⟪intCopyAt pa r₀⟫;
  r₁ ← frontier; *r₁ ← one; t ← r₁ + one; *t ← one; t ← one + one; frontier ← frontier + t;
  *res ← r₀; t ← res + one; *t ← r₁ ]

/-- The instruction bound, for the digit count `l` of `|z|`. -/
def time (l : ℕ) : ℕ := 7 * l + 30

/-- The cells allocated at the frontier, for the digit count `l` of `|z|`: the two pointer cells,
the integer `z` and the block of `1`. -/
def alloc (l : ℕ) : ℕ := l + 6

/-- **From an integer.** For an integer `z` at `pa` below the frontier `f` and the radix in
`beta`, the program writes the rational `z` (numerator `z`, denominator `1`) at `f`, with its
numerator and denominator at or above `f + 2`, leaves `f` in `res` and advances the frontier past
it, at most to `f + ℓ + 6`, within `7 ℓ + 30` instructions, for the digit count `ℓ` of `|z|`.
Memory below `f`, the radix and `pa` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {z : ℤ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : IntAt w x.mem (x.regs pa) z f) (hfit : Fits w (f + alloc (digitLen w z.natAbs))) :
    ∃ y, ExecWithin w program x y (time (digitLen w z.natAbs)) ∧
      y.regs res = f ∧ RatAt w y.mem f (z : ℚ) (y.regs frontier) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs frontier ≤ f + alloc (digitLen w z.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa := by
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g_beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_f : x₁.regs frontier = f + 2 := by subst hx₁; wram_simp [hf]
  have g_one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have g_res : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have g_pa : x₁.regs pa = x.regs pa := by subst hx₁; wram_simp
  wram_call (intCopyAt_exec hw x₁ (src := pa) (dst := r₀) (by decide) (by decide) (by decide)
    (z := z) (F := f + 2) g_beta g_f g_one
    (by rw [g_pa, em₁]; exact hpa.mono (by omega)) (hfit.of_le (by omega)))
    with y₁ ⟨hy₁d, hy₁I, hy₁f, hy₁m, hy₁j⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hy₁I hy₁f
  have hfF₁ : f + 2 < F₁ := by have := hy₁I.2.lt; omega
  have k_one : y₁.regs one = 1 := by
    rw [hy₁j one (by decide) (by decide) (by decide) (by decide), g_one]
  have k_res : y₁.regs res = f := by
    rw [hy₁j res (by decide) (by decide) (by decide) (by decide), g_res]
  have k_beta : y₁.regs beta = radix w := by
    rw [hy₁j beta (by decide) (by decide) (by decide) (by decide), g_beta]
  have k_pa : y₁.regs pa = x.regs pa := by
    rw [hy₁j pa (by decide) (by decide) (by decide) (by decide), g_pa]
  have hF₁1 : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have hF₁2 : Fits w (F₁ + 2) := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hl1 := NatAddBit.digitLen_one hw
  have hT : NatCopy.time (digitLen w z.natAbs) = 7 * digitLen w z.natAbs + 10 := rfl
  wram_exec [hF₁, k_one, k_res, hy₁d]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [k_res]
  · wram_simp
    refine ⟨by omega, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self, Rat.num_intCast]
      refine ((IntAt.mono_mem hy₁I fun a ha => ?_).update_of_lt (by omega)).update_of_lt
        (by omega) |>.mono (by omega)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [Function.update_self, Rat.den_intCast]
      refine ⟨NatAddBit.holds_one hw ?_ ?_, by unfold blockEnd; omega⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    omega
  · intro a ha
    wram_simp
    rw [hy₁m a (by omega), em₁]
  · wram_simp [k_beta]
  · wram_simp [k_pa]

/-- **From an integer, on renamed registers.** `RatOfInt.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 77 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {z : ℤ} {f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : IntAt w x.mem (x.regs (g pa)) z f) (hfit : Fits w (f + alloc (digitLen w z.natAbs))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (digitLen w z.natAbs)) ∧
      y.regs (g res) = f ∧ RatAt w y.mem f (z : ℚ) (y.regs (g frontier)) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs (g frontier) ≤ f + alloc (digitLen w z.natAbs) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end RatOfInt

/-! ### Negation -/

namespace RatNeg

open RatArith

/-- Reserve the two pointer cells at the frontier, load the pointers of `q = a / b`, write `-a`
(`RatArith.intNegAt`) and a copy of `b` (`RatArith.natCopyAt`), and the two pointers. -/
def program : Code .standard 77 := ram[
  one ← #1; res ← frontier; t ← one + one; frontier ← frontier + t;
  r₀ ← *pa; t ← pa + one; r₁ ← *t;
  ⟪intNegAt r₀ r₂⟫; ⟪natCopyAt r₁ r₃⟫;
  *res ← r₂; t ← res + one; *t ← r₃ ]

/-- The instruction bound, for the digit counts `l` of the numerator and the denominator. -/
def time (l : ℕ) : ℕ := 7 * l + 60

/-- The cells allocated at the frontier, for the digit counts `l` of the numerator and the
denominator. -/
def alloc (l : ℕ) : ℕ := l + 5

/-- **Negation.** For a rational `q` at `pa` below the frontier `f` and the radix in `beta`, the
program writes `-q` at `f`, with its numerator and denominator at or above `f + 2`, leaves `f` in
`res` and advances the frontier past it, at most to `f + ℓ + 5`, within `7 ℓ + 60` instructions,
for the digit counts `ℓ = ratDigits w q` of the numerator and the denominator. Memory below `f`,
the radix and `pa` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {q : ℚ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : RatAt w x.mem (x.regs pa) q f) (hfit : Fits w (f + alloc (ratDigits w q))) :
    ∃ y, ExecWithin w program x y (time (ratDigits w q)) ∧
      y.regs res = f ∧ RatAt w y.mem f (-q) (y.regs frontier) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs frontier ≤ f + alloc (ratDigits w q) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hpA] at hpa ⊢
  obtain ⟨hpA1, hna, hda⟩ := hpa
  unfold alloc ratDigits at hfit ⊢
  unfold time
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hpA1' : Fits w (pA + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hpA]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g_beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_f : x₁.regs frontier = f + 2 := by subst hx₁; wram_simp [hf]
  have g_one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have g_res : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have g_pa : x₁.regs pa = pA := by subst hx₁; wram_simp [hpA]
  have g₀ : x₁.regs r₀ = x.mem pA := by subst hx₁; wram_simp [hpA]
  have g₁ : x₁.regs r₁ = x.mem (pA + 1) := by subst hx₁; wram_simp [hpA]
  wram_call (intNegAt_exec hw x₁ (src := r₀) (dst := r₂) (by decide) (by decide) (z := q.num)
    (F := f + 2) g_beta g_f (by rw [g₀, em₁]; exact hna.mono (by omega))
    (hfit.of_le (by unfold IntNeg.alloc; omega)))
    with y₁ ⟨hy₁d, hy₁I, hy₁f, hy₁m, hy₁j⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hy₁I hy₁f
  unfold IntNeg.alloc at hy₁f
  have hfF₁ : f + 2 < F₁ := by have := hy₁I.2.lt; omega
  wram_exec
  wram_call (natCopyAt_exec hw y₁ (src := r₁) (dst := r₃) (by decide) (by decide) (A := q.den)
    (F := F₁) (by rw [hy₁j beta (by decide) (by decide) (by decide), g_beta]) hF₁
    (by
      rw [hy₁j r₁ (by decide) (by decide) (by decide), g₁]
      exact (hda.mono_mem fun a ha => by rw [hy₁m a (by omega), em₁]).mono (by omega))
    (hfit.of_le (by unfold NatCopy.alloc; omega)))
    with y₂ ⟨hy₂d, hy₂N, hy₂f, hy₂m, hy₂j⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hy₂N hy₂f
  unfold NatCopy.alloc at hy₂f
  have hF₁F₂ : F₁ < F₂ := by have := hy₂N.2; unfold blockEnd at this; omega
  have k_res : y₂.regs res = f := by
    rw [hy₂j res (by decide) (by decide) (by decide), hy₁j res (by decide) (by decide) (by decide),
      g_res]
  have k_one : y₂.regs one = 1 := by
    rw [hy₂j one (by decide) (by decide) (by decide), hy₁j one (by decide) (by decide) (by decide),
      g_one]
  have k_r₂ : y₂.regs r₂ = f + 2 := by
    rw [hy₂j r₂ (by decide) (by decide) (by decide), hy₁d]
  have k_beta : y₂.regs beta = radix w := by
    rw [hy₂j beta (by decide) (by decide) (by decide),
      hy₁j beta (by decide) (by decide) (by decide), g_beta]
  have k_pa : y₂.regs pa = pA := by
    rw [hy₂j pa (by decide) (by decide) (by decide), hy₁j pa (by decide) (by decide) (by decide),
      g_pa]
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hT₁ : IntNeg.time (digitLen w q.num.natAbs) = 7 * digitLen w q.num.natAbs + 23 := rfl
  have hT₂ : NatCopy.time (digitLen w q.den) = 7 * digitLen w q.den + 10 := rfl
  wram_exec [k_res, k_one, k_r₂, hy₂d]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [k_res]
  · wram_simp [hF₂]
    refine ⟨by omega, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self, Rat.num_neg_eq_neg_num]
      exact (((hy₁I.mono_mem fun a ha => hy₂m a ha).update_of_lt (by omega)).update_of_lt
        (by omega)).mono (by omega)
    · rw [Function.update_self, Rat.den_neg_eq_den]
      exact NatAt.update_of_lt (NatAt.update_of_lt hy₂N (by omega)) (by omega)
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp [hF₂]
    omega
  · intro a ha
    wram_simp
    rw [hy₂m a (by omega), hy₁m a (by omega), em₁]
  · wram_simp [k_beta]
  · wram_simp [k_pa]

/-- **Negation on renamed registers.** `RatNeg.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 77 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {q : ℚ} {f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : RatAt w x.mem (x.regs (g pa)) q f) (hfit : Fits w (f + alloc (ratDigits w q))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (ratDigits w q)) ∧
      y.regs (g res) = f ∧ RatAt w y.mem f (-q) (y.regs (g frontier)) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs (g frontier) ≤ f + alloc (ratDigits w q) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end RatNeg

/-! ### Addition and subtraction -/

namespace RatAdd

open RatArith

/-- Reserve the two pointer cells at the frontier, load the pointers of `q₁ = a / b` and
`q₂ = c / d`, write the integers `b` and `d` (`RatArith.intOfNatAt`), the products `a d` and `c b`
(`RatArith.intMulAt`), their combination `G (a d) (c b)` by `op` (`RatArith.intOpAt`) and the
product `b d` (`RatArith.natMulAt`), and reduce the fraction into the reserved cells
(`RatArith.makeAt`). -/
def core (op : Code .standard 30) : Code .standard 77 := ram[
  one ← #1; res ← frontier; t ← one + one; frontier ← frontier + t;
  r₀ ← *pa; t ← pa + one; r₁ ← *t; r₂ ← *pb; t ← pb + one; r₃ ← *t;
  ⟪intOfNatAt r₁ r₄⟫; ⟪intOfNatAt r₃ r₅⟫; ⟪intMulAt r₀ r₅ r₆⟫; ⟪intMulAt r₂ r₄ r₇⟫;
  ⟪intOpAt op r₆ r₇ r₈⟫; ⟪natMulAt r₁ r₃ r₉⟫; ⟪makeAt r₈ r₉⟫ ]

/-- Addition: `core` with `IntAdd`. -/
def program : Code .standard 77 := core IntAdd.program

/-- The instruction bound, for the bit lengths `n = ratBits q₁ + ratBits q₂` and the digit counts
`l = ratDigits w q₁ + ratDigits w q₂` of the numerators and the denominators. -/
def time (n l : ℕ) : ℕ := n * (1600 * l + 1800) + 13 * l * l + 300 * l + 1000

/-- The cells allocated at the frontier, for the bit lengths `n = ratBits q₁ + ratBits q₂` and
the digit counts `l = ratDigits w q₁ + ratDigits w q₂` of the numerators and the denominators. -/
def alloc (n l : ℕ) : ℕ := n * (32 * l + 48) + 12 * l + 40

/-- The calls and the `56` instructions around them are within `time`. -/
theorem time_le {la lb lc ld m₁ m₂ k₁ k₂ n n' l' : ℕ} (hm₁ : m₁ ≤ ld) (hm₂ : m₂ ≤ lb)
    (hk₁ : k₁ ≤ la + ld) (hk₂ : k₂ ≤ lc + lb) (hn' : n' ≤ 2 * n)
    (hl' : l' ≤ 2 * (la + lb + (lc + ld)) + 1) :
    IntOfNat.time lb + IntOfNat.time ld + IntMul.time la m₁ + IntMul.time lc m₂ +
      IntAdd.time k₁ k₂ + NatMul.time lb ld + RatMake.time n' l' + 56 ≤
      time n (la + lb + (lc + ld)) := by
  have hR := RatMake.time_mono hn' hl'
  unfold IntOfNat.time IntMul.time IntAdd.time NatMul.time RatMake.time time at *
  have p₁ : la * m₁ ≤ la * ld := Nat.mul_le_mul_left _ hm₁
  have p₂ : lc * m₂ ≤ lc * lb := Nat.mul_le_mul_left _ hm₂
  have p₃ : la * ld + lc * lb + lb * ld ≤ (la + lb + (lc + ld)) * (la + lb + (lc + ld)) := by
    nlinarith
  nlinarith

/-- The calls and the two pointer cells are within `alloc`. -/
theorem alloc_le {la lb lc ld m₁ m₂ k₁ k₂ n n' l' : ℕ} (hm₁ : m₁ ≤ ld) (hm₂ : m₂ ≤ lb)
    (hk₁ : k₁ ≤ la + ld) (hk₂ : k₂ ≤ lc + lb) (hn' : n' ≤ 2 * n)
    (hl' : l' ≤ 2 * (la + lb + (lc + ld)) + 1) :
    2 + IntOfNat.alloc lb + IntOfNat.alloc ld + IntMul.alloc la m₁ + IntMul.alloc lc m₂ +
      IntAdd.alloc k₁ k₂ + NatMul.alloc lb ld + RatMake.alloc n' l' ≤
      alloc n (la + lb + (lc + ld)) := by
  have hR := RatMake.alloc_mono hn' hl'
  have hmax : max k₁ k₂ ≤ la + lb + (lc + ld) := by omega
  unfold IntOfNat.alloc IntMul.alloc IntAdd.alloc NatMul.alloc RatMake.alloc alloc at *
  nlinarith

/-- **Addition or subtraction.** For `op` satisfying `RatArith.OpSpec w op G` with
`|G z₁ z₂| ≤ |z₁| + |z₂|`, rationals `q₁ = a / b` at `pa` and `q₂ = c / d` at `pb` below the
frontier `f`, the radix in `beta` and the half width `w / 2` in `half`, `core op` writes the
rational `G (a d) (c b) / (b d)` at `f`, with its numerator and denominator at or above `f + 2`,
leaves `f` in `res` and advances the frontier past it, at most to `f + alloc n l`, within
`time n l` instructions, for `n = ratBits q₁ + ratBits q₂` and
`l = ratDigits w q₁ + ratDigits w q₂`.
Memory below `f`, the radix, `half`, `pa` and `pb` are unchanged. -/
theorem core_exec {w : ℕ} (hw : 2 ≤ w) {op : Code .standard 30} {G : ℤ → ℤ → ℤ}
    (hop : OpSpec w op G) (hG : ∀ z₁ z₂, (G z₁ z₂).natAbs ≤ z₁.natAbs + z₂.natAbs)
    (x : Data 77) {q₁ q₂ : ℚ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpa : RatAt w x.mem (x.regs pa) q₁ f) (hpb : RatAt w x.mem (x.regs pb) q₂ f)
    (hfit : Fits w (f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂))) :
    ∃ y, ExecWithin w (core op) x y
        (time (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂)) ∧
      y.regs res = f ∧
      RatAt w y.mem f (((G (q₁.num * q₂.den) (q₂.num * q₁.den) : ℤ) : ℚ) /
        ((q₁.den * q₂.den : ℕ) : ℚ)) (y.regs frontier) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs frontier ≤ f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa ⊢
  rw [hpB] at hpb ⊢
  obtain ⟨hpA1, hna, hda⟩ := hpa
  obtain ⟨hpB1, hnb, hdb⟩ := hpb
  -- the sizes
  have hb0 := q₁.den_pos
  have hd0 := q₂.den_pos
  have hS : (G (q₁.num * q₂.den) (q₂.num * q₁.den)).natAbs ≤
      q₁.num.natAbs * q₂.den + q₂.num.natAbs * q₁.den := by
    have := hG (q₁.num * q₂.den) (q₂.num * q₁.den)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
    exact this
  obtain ⟨hsb, hsd⟩ := sizes_add hw hS
  have hm₁ : digitLen w (q₂.den : ℤ).natAbs ≤ digitLen w q₂.den := by rw [Int.natAbs_natCast]
  have hm₂ : digitLen w (q₁.den : ℤ).natAbs ≤ digitLen w q₁.den := by rw [Int.natAbs_natCast]
  have hk₁ : digitLen w (q₁.num * q₂.den).natAbs ≤
      digitLen w q₁.num.natAbs + digitLen w q₂.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]; exact NatMul.digitLen_mul_le hw _ _
  have hk₂ : digitLen w (q₂.num * q₁.den).natAbs ≤
      digitLen w q₂.num.natAbs + digitLen w q₁.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]; exact NatMul.digitLen_mul_le hw _ _
  have htl : _ ≤ time (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) :=
    time_le hm₁ hm₂ hk₁ hk₂ hsb hsd
  have hal : _ ≤ alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) :=
    alloc_le hm₁ hm₂ hk₁ hk₂ hsb hsd
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hpA1' : Fits w (pA + 1) := hfit.of_le (by omega)
  have hpB1' : Fits w (pB + 1) := hfit.of_le (by omega)
  unfold core
  wram_exec [hf, hpA, hpB]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g_beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have g_f : x₁.regs frontier = f + 2 := by subst hx₁; wram_simp [hf]
  have g_one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have g_res : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have g_pa : x₁.regs pa = pA := by subst hx₁; wram_simp [hpA]
  have g_pb : x₁.regs pb = pB := by subst hx₁; wram_simp [hpB]
  have g₀ : x₁.regs r₀ = x.mem pA := by subst hx₁; wram_simp [hpA]
  have g₁ : x₁.regs r₁ = x.mem (pA + 1) := by subst hx₁; wram_simp [hpA]
  have g₂ : x₁.regs r₂ = x.mem pB := by subst hx₁; wram_simp [hpB]
  have g₃ : x₁.regs r₃ = x.mem (pB + 1) := by subst hx₁; wram_simp [hpB]
  -- 1. the integer `b` at `f + 2`
  wram_call (intOfNatAt_exec hw x₁ (src := r₁) (dst := r₄) (by decide) (by decide)
    (A := q₁.den) (F := f + 2) g_beta g_f (by rw [g₁, em₁]; exact hda.mono (by omega))
    (hfit.of_le (by omega)))
    with y₁ ⟨e₁d, e₁I, e₁f, e₁m, e₁j⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at e₁I e₁f
  have l₁ : f + 2 < F₁ := by have := e₁I.2.lt; omega
  have m₁ : ∀ a < f + 2, y₁.mem a = x.mem a := fun a ha => by rw [e₁m a ha, em₁]
  -- 2. the integer `d` at `F₁`
  wram_exec
  wram_call (intOfNatAt_exec hw y₁ (src := r₃) (dst := r₅) (by decide) (by decide)
    (A := q₂.den) (F := F₁) (by simp (disch := decide) only [e₁j, g_beta]) hF₁
    (by
      simp (disch := decide) only [e₁j, g₃]
      exact (hdb.mono_mem fun a ha => m₁ a (by omega)).mono (by omega))
    (hfit.of_le (by omega)))
    with y₂ ⟨e₂d, e₂I, e₂f, e₂m, e₂j⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at e₂I e₂f
  have l₂ : F₁ < F₂ := by have := e₂I.2.lt; omega
  have m₂ : ∀ a < f + 2, y₂.mem a = x.mem a := fun a ha => by rw [e₂m a (by omega), m₁ a ha]
  -- 3. `a d` at `F₂`
  wram_exec
  wram_call (intMulAt_exec hw y₂ (s₁ := r₀) (s₂ := r₅) (dst := r₆) (by decide) (by decide)
    (by decide) (z₁ := q₁.num) (z₂ := (q₂.den : ℤ)) (F := F₂)
    (by simp (disch := decide) only [e₂j, e₁j, g_beta]) hF₂
    (by
      simp (disch := decide) only [e₂j, e₁j, g₀]
      exact (hna.mono_mem fun a ha => m₂ a (by omega)).mono (by omega))
    (by rw [e₂d]; exact e₂I) (hfit.of_le (by omega)))
    with y₃ ⟨e₃d, e₃I, e₃f, e₃m, e₃j⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at e₃I e₃f
  have l₃ : F₂ < F₃ := by have := e₃I.2.lt; omega
  have m₃ : ∀ a < f + 2, y₃.mem a = x.mem a := fun a ha => by rw [e₃m a (by omega), m₂ a ha]
  -- 4. `c b` at `F₃`
  wram_exec
  wram_call (intMulAt_exec hw y₃ (s₁ := r₂) (s₂ := r₄) (dst := r₇) (by decide) (by decide)
    (by decide) (z₁ := q₂.num) (z₂ := (q₁.den : ℤ)) (F := F₃)
    (by simp (disch := decide) only [e₃j, e₂j, e₁j, g_beta]) hF₃
    (by
      simp (disch := decide) only [e₃j, e₂j, e₁j, g₂]
      exact (hnb.mono_mem fun a ha => m₃ a (by omega)).mono (by omega))
    (by
      simp (disch := decide) only [e₃j, e₂j, e₁d]
      exact (e₁I.mono_mem fun a ha => by rw [e₃m a (by omega), e₂m a ha]).mono (by omega))
    (hfit.of_le (by omega)))
    with y₄ ⟨e₄d, e₄I, e₄f, e₄m, e₄j⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
  rw [hF₄] at e₄I e₄f
  have l₄ : F₃ < F₄ := by have := e₄I.2.lt; omega
  have m₄ : ∀ a < f + 2, y₄.mem a = x.mem a := fun a ha => by rw [e₄m a (by omega), m₃ a ha]
  -- 5. `G (a d) (c b)` at `F₄`
  wram_exec
  wram_call (intOpAt_exec hop y₄ (s₁ := r₆) (s₂ := r₇) (dst := r₈) (by decide) (by decide)
    (by decide) (z₁ := q₁.num * q₂.den) (z₂ := q₂.num * q₁.den) (F := F₄)
    (by simp (disch := decide) only [e₄j, e₃j, e₂j, e₁j, g_beta]) hF₄
    (by
      simp (disch := decide) only [e₄j, e₃d]
      exact (e₃I.mono_mem fun a ha => e₄m a ha).mono (by omega))
    (by rw [e₄d]; exact e₄I) (hfit.of_le (by omega)))
    with y₅ ⟨e₅d, e₅I, e₅f, e₅m, e₅j⟩
  obtain ⟨F₅, hF₅⟩ : ∃ F, y₅.regs frontier = F := ⟨_, rfl⟩
  rw [hF₅] at e₅I e₅f
  have l₅ : F₄ < F₅ := by have := e₅I.2.lt; omega
  have m₅ : ∀ a < f + 2, y₅.mem a = x.mem a := fun a ha => by rw [e₅m a (by omega), m₄ a ha]
  -- 6. `b d` at `F₅`
  wram_exec
  wram_call (natMulAt_exec hw y₅ (s₁ := r₁) (s₂ := r₃) (dst := r₉) (by decide) (by decide)
    (by decide) (A := q₁.den) (B := q₂.den) (F := F₅)
    (by simp (disch := decide) only [e₅j, e₄j, e₃j, e₂j, e₁j, g_beta]) hF₅
    (by
      simp (disch := decide) only [e₅j, e₄j, e₃j, e₂j, e₁j, g₁]
      exact (hda.mono_mem fun a ha => m₅ a (by omega)).mono (by omega))
    (by
      simp (disch := decide) only [e₅j, e₄j, e₃j, e₂j, e₁j, g₃]
      exact (hdb.mono_mem fun a ha => m₅ a (by omega)).mono (by omega))
    (hfit.of_le (by omega)))
    with y₆ ⟨e₆d, e₆N, e₆f, e₆m, e₆j⟩
  obtain ⟨F₆, hF₆⟩ : ∃ F, y₆.regs frontier = F := ⟨_, rfl⟩
  rw [hF₆] at e₆N e₆f
  have l₆ : F₅ < F₆ := by have := e₆N.2; unfold blockEnd at this; omega
  have m₆ : ∀ a < f + 2, y₆.mem a = x.mem a := fun a ha => by rw [e₆m a (by omega), m₅ a ha]
  -- 7. the fraction in lowest terms, into the cells `f` and `f + 1`
  wram_call (makeAt_exec hw y₆ (sz := r₈) (sd := r₉) (by decide)
    (z := G (q₁.num * q₂.den) (q₂.num * q₁.den)) (d := q₁.den * q₂.den) (F := F₆) (p := f)
    (by simp (disch := decide) only [e₆j, e₅j, e₄j, e₃j, e₂j, e₁j, g_beta])
    (by simp (disch := decide) only [e₆j, e₅j, e₄j, e₃j, e₂j, e₁j, g_half]) hF₆
    (by simp (disch := decide) only [e₆j, e₅j, e₄j, e₃j, e₂j, e₁j, g_one])
    (by simp (disch := decide) only [e₆j, e₅j, e₄j, e₃j, e₂j, e₁j, g_res]) (by omega)
    (by
      simp (disch := decide) only [e₆j, e₅d]
      exact (e₅I.mono_mem fun a ha => e₆m a ha).mono (by omega))
    (by rw [e₆d]; exact e₆N) (Nat.mul_pos hb0 hd0) (hfit.of_le (by omega)))
    with y₇ ⟨e₇R, e₇p, e₇p1, e₇f, e₇m, e₇j⟩
  refine ⟨by omega, ?_, e₇R, by omega, by omega, by omega, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [e₇j, e₆j, e₅j, e₄j, e₃j, e₂j, e₁j, g_res]
  · rw [e₇m a (by omega) (by omega) (by omega), m₆ a (by omega)]
  · simp (disch := decide) only [e₇j, e₆j, e₅j, e₄j, e₃j, e₂j, e₁j, g_beta]
  · simp (disch := decide) only [e₇j, e₆j, e₅j, e₄j, e₃j, e₂j, e₁j, g_half]
  · simp (disch := decide) only [e₇j, e₆j, e₅j, e₄j, e₃j, e₂j, e₁j, g_pa]
  · simp (disch := decide) only [e₇j, e₆j, e₅j, e₄j, e₃j, e₂j, e₁j, g_pb]

/-- **Addition.** For rationals `q₁` at `pa` and `q₂` at `pb` below the frontier `f`, the radix
in `beta` and the half width `w / 2` in `half`, the program writes `q₁ + q₂` (in lowest terms)
at `f`, with its numerator and denominator at or above `f + 2`, leaves `f` in `res` and advances
the frontier past it, at most to `f + alloc n l`, within `time n l` instructions, for the bit
lengths `n = ratBits q₁ + ratBits q₂` and the digit counts `l = ratDigits w q₁ + ratDigits w q₂`
of the numerators and the denominators. Memory below `f`, the radix, `half`, `pa` and `pb` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {q₁ q₂ : ℚ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpa : RatAt w x.mem (x.regs pa) q₁ f) (hpb : RatAt w x.mem (x.regs pb) q₂ f)
    (hfit : Fits w (f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂))) :
    ∃ y, ExecWithin w program x y
        (time (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂)) ∧
      y.regs res = f ∧ RatAt w y.mem f (q₁ + q₂) (y.regs frontier) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs frontier ≤ f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  obtain ⟨y, hy, h₁, h₂, h₃⟩ := core_exec hw (opSpec_add hw) (fun z₁ z₂ => Int.natAbs_add_le z₁ z₂)
    x hbeta hhalf hf hpa hpb hfit
  rw [rat_add_eq] at h₂
  exact ⟨y, hy, h₁, h₂, h₃⟩

/-- **Addition on renamed registers.** `RatAdd.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 77 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {q₁ q₂ : ℚ} {f : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpa : RatAt w x.mem (x.regs (g pa)) q₁ f)
    (hpb : RatAt w x.mem (x.regs (g pb)) q₂ f)
    (hfit : Fits w (f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂)) ∧
      y.regs (g res) = f ∧ RatAt w y.mem f (q₁ + q₂) (y.regs (g frontier)) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs (g frontier) ≤
        f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpa hpb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end RatAdd

namespace RatSub

open RatArith

/-- Subtraction: `RatAdd.core` with `IntSub`. -/
def program : Code .standard 77 := RatAdd.core IntSub.program

/-- The instruction bound, for the bit lengths `n = ratBits q₁ + ratBits q₂` and the digit counts
`l = ratDigits w q₁ + ratDigits w q₂` of the numerators and the denominators. -/
def time (n l : ℕ) : ℕ := n * (1600 * l + 1800) + 13 * l * l + 300 * l + 1000

/-- The cells allocated at the frontier, for the bit lengths `n = ratBits q₁ + ratBits q₂` and
the digit counts `l = ratDigits w q₁ + ratDigits w q₂` of the numerators and the denominators. -/
def alloc (n l : ℕ) : ℕ := n * (32 * l + 48) + 12 * l + 40

/-- **Subtraction.** For rationals `q₁` at `pa` and `q₂` at `pb` below the frontier `f`, the
radix in `beta` and the half width `w / 2` in `half`, the program writes `q₁ - q₂` (in lowest
terms) at `f`, with its numerator and denominator at or above `f + 2`, leaves `f` in `res` and
advances the frontier past it, at most to `f + alloc n l`, within `time n l` instructions, for the
bit lengths `n = ratBits q₁ + ratBits q₂` and the digit counts `l = ratDigits w q₁ + ratDigits w q₂`
of the numerators and the denominators. Memory below `f`, the radix, `half`, `pa` and `pb` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {q₁ q₂ : ℚ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpa : RatAt w x.mem (x.regs pa) q₁ f) (hpb : RatAt w x.mem (x.regs pb) q₂ f)
    (hfit : Fits w (f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂))) :
    ∃ y, ExecWithin w program x y
        (time (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂)) ∧
      y.regs res = f ∧ RatAt w y.mem f (q₁ - q₂) (y.regs frontier) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs frontier ≤ f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  obtain ⟨y, hy, h₁, h₂, h₃⟩ := RatAdd.core_exec hw (opSpec_sub hw)
    (fun z₁ z₂ => Int.natAbs_sub_le z₁ z₂) x hbeta hhalf hf hpa hpb hfit
  rw [rat_sub_eq] at h₂
  exact ⟨y, hy, h₁, h₂, h₃⟩

/-- **Subtraction on renamed registers.** `RatSub.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 77 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {q₁ q₂ : ℚ} {f : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpa : RatAt w x.mem (x.regs (g pa)) q₁ f)
    (hpb : RatAt w x.mem (x.regs (g pb)) q₂ f)
    (hfit : Fits w (f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂)) ∧
      y.regs (g res) = f ∧ RatAt w y.mem f (q₁ - q₂) (y.regs (g frontier)) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs (g frontier) ≤
        f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpa hpb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end RatSub

/-! ### Multiplication and division -/

namespace RatMul

open RatArith

/-- Reserve the two pointer cells at the frontier, load the pointers of `q₁ = a / b` and
`q₂ = c / d`, write the products `a c` (`RatArith.intMulAt`) and `b d` (`RatArith.natMulAt`), and
reduce the fraction into the reserved cells (`RatArith.makeAt`). -/
def program : Code .standard 77 := ram[
  one ← #1; res ← frontier; t ← one + one; frontier ← frontier + t;
  r₀ ← *pa; t ← pa + one; r₁ ← *t; r₂ ← *pb; t ← pb + one; r₃ ← *t;
  ⟪intMulAt r₀ r₂ r₈⟫; ⟪natMulAt r₁ r₃ r₉⟫; ⟪makeAt r₈ r₉⟫ ]

/-- The instruction bound, for the bit lengths `n = ratBits q₁ + ratBits q₂` and the digit counts
`l = ratDigits w q₁ + ratDigits w q₂` of the numerators and the denominators. -/
def time (n l : ℕ) : ℕ := n * (400 * l + 500) + 13 * l * l + 120 * l + 450

/-- The cells allocated at the frontier, for the bit lengths `n = ratBits q₁ + ratBits q₂` and
the digit counts `l = ratDigits w q₁ + ratDigits w q₂` of the numerators and the denominators. -/
def alloc (n l : ℕ) : ℕ := n * (8 * l + 16) + 5 * l + 25

/-- The calls and the `34` instructions around them are within `time`. -/
theorem time_le {la lb lc ld n n' l' : ℕ} (hn' : n' ≤ n) (hl' : l' ≤ la + lb + (lc + ld)) :
    IntMul.time la lc + NatMul.time lb ld + RatMake.time n' l' + 34 ≤
      time n (la + lb + (lc + ld)) := by
  have hR := RatMake.time_mono hn' hl'
  unfold IntMul.time NatMul.time RatMake.time time at *
  have p₃ : la * lc + lb * ld ≤ (la + lb + (lc + ld)) * (la + lb + (lc + ld)) := by nlinarith
  nlinarith

/-- The calls and the two pointer cells are within `alloc`. -/
theorem alloc_le {la lb lc ld n n' l' : ℕ} (hn' : n' ≤ n) (hl' : l' ≤ la + lb + (lc + ld)) :
    2 + IntMul.alloc la lc + NatMul.alloc lb ld + RatMake.alloc n' l' ≤
      alloc n (la + lb + (lc + ld)) := by
  have hR := RatMake.alloc_mono hn' hl'
  unfold IntMul.alloc NatMul.alloc RatMake.alloc alloc at *
  nlinarith

/-- **Multiplication.** For rationals `q₁` at `pa` and `q₂` at `pb` below the frontier `f`, the
radix in `beta` and the half width `w / 2` in `half`, the program writes `q₁ q₂` (in lowest terms)
at `f`, with its numerator and denominator at or above `f + 2`, leaves `f` in `res` and advances
the frontier past it, at most to `f + alloc n l`, within `time n l` instructions, for the bit
lengths `n = ratBits q₁ + ratBits q₂` and the digit counts `l = ratDigits w q₁ + ratDigits w q₂`
of the numerators and the denominators. Memory below `f`, the radix, `half`, `pa` and `pb` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {q₁ q₂ : ℚ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpa : RatAt w x.mem (x.regs pa) q₁ f) (hpb : RatAt w x.mem (x.regs pb) q₂ f)
    (hfit : Fits w (f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂))) :
    ∃ y, ExecWithin w program x y
        (time (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂)) ∧
      y.regs res = f ∧ RatAt w y.mem f (q₁ * q₂) (y.regs frontier) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs frontier ≤ f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa ⊢
  rw [hpB] at hpb ⊢
  obtain ⟨hpA1, hna, hda⟩ := hpa
  obtain ⟨hpB1, hnb, hdb⟩ := hpb
  have hb0 := q₁.den_pos
  have hd0 := q₂.den_pos
  obtain ⟨hsb, hsd⟩ := sizes_mul hw q₁.num.natAbs q₁.den q₂.num.natAbs q₂.den
  rw [← Int.natAbs_mul] at hsb hsd
  have htl : _ ≤ time (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) :=
    time_le hsb hsd
  have hal : _ ≤ alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) :=
    alloc_le hsb hsd
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hpA1' : Fits w (pA + 1) := hfit.of_le (by omega)
  have hpB1' : Fits w (pB + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hpA, hpB]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g_beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have g_f : x₁.regs frontier = f + 2 := by subst hx₁; wram_simp [hf]
  have g_one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have g_res : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have g_pa : x₁.regs pa = pA := by subst hx₁; wram_simp [hpA]
  have g_pb : x₁.regs pb = pB := by subst hx₁; wram_simp [hpB]
  have g₀ : x₁.regs r₀ = x.mem pA := by subst hx₁; wram_simp [hpA]
  have g₁ : x₁.regs r₁ = x.mem (pA + 1) := by subst hx₁; wram_simp [hpA]
  have g₂ : x₁.regs r₂ = x.mem pB := by subst hx₁; wram_simp [hpB]
  have g₃ : x₁.regs r₃ = x.mem (pB + 1) := by subst hx₁; wram_simp [hpB]
  -- 1. `a c` at `f + 2`
  wram_call (intMulAt_exec hw x₁ (s₁ := r₀) (s₂ := r₂) (dst := r₈) (by decide) (by decide)
    (by decide) (z₁ := q₁.num) (z₂ := q₂.num) (F := f + 2) g_beta g_f
    (by rw [g₀, em₁]; exact hna.mono (by omega)) (by rw [g₂, em₁]; exact hnb.mono (by omega))
    (hfit.of_le (by omega)))
    with y₁ ⟨e₁d, e₁I, e₁f, e₁m, e₁j⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at e₁I e₁f
  have l₁ : f + 2 < F₁ := by have := e₁I.2.lt; omega
  have m₁ : ∀ a < f + 2, y₁.mem a = x.mem a := fun a ha => by rw [e₁m a ha, em₁]
  -- 2. `b d` at `F₁`
  wram_exec
  wram_call (natMulAt_exec hw y₁ (s₁ := r₁) (s₂ := r₃) (dst := r₉) (by decide) (by decide)
    (by decide) (A := q₁.den) (B := q₂.den) (F := F₁)
    (by simp (disch := decide) only [e₁j, g_beta]) hF₁
    (by
      simp (disch := decide) only [e₁j, g₁]
      exact (hda.mono_mem fun a ha => m₁ a (by omega)).mono (by omega))
    (by
      simp (disch := decide) only [e₁j, g₃]
      exact (hdb.mono_mem fun a ha => m₁ a (by omega)).mono (by omega))
    (hfit.of_le (by omega)))
    with y₂ ⟨e₂d, e₂N, e₂f, e₂m, e₂j⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at e₂N e₂f
  have l₂ : F₁ < F₂ := by have := e₂N.2; unfold blockEnd at this; omega
  have m₂ : ∀ a < f + 2, y₂.mem a = x.mem a := fun a ha => by rw [e₂m a (by omega), m₁ a ha]
  -- 3. the fraction in lowest terms, into the cells `f` and `f + 1`
  wram_call (makeAt_exec hw y₂ (sz := r₈) (sd := r₉) (by decide)
    (z := q₁.num * q₂.num) (d := q₁.den * q₂.den) (F := F₂) (p := f)
    (by simp (disch := decide) only [e₂j, e₁j, g_beta])
    (by simp (disch := decide) only [e₂j, e₁j, g_half]) hF₂
    (by simp (disch := decide) only [e₂j, e₁j, g_one])
    (by simp (disch := decide) only [e₂j, e₁j, g_res]) (by omega)
    (by
      simp (disch := decide) only [e₂j, e₁d]
      exact (e₁I.mono_mem fun a ha => e₂m a ha).mono (by omega))
    (by rw [e₂d]; exact e₂N) (Nat.mul_pos hb0 hd0) (hfit.of_le (by omega)))
    with y₃ ⟨e₃R, e₃p, e₃p1, e₃f, e₃m, e₃j⟩
  rw [rat_mul_eq] at e₃R
  refine ⟨by omega, ?_, e₃R, by omega, by omega, by omega, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [e₃j, e₂j, e₁j, g_res]
  · rw [e₃m a (by omega) (by omega) (by omega), m₂ a (by omega)]
  · simp (disch := decide) only [e₃j, e₂j, e₁j, g_beta]
  · simp (disch := decide) only [e₃j, e₂j, e₁j, g_half]
  · simp (disch := decide) only [e₃j, e₂j, e₁j, g_pa]
  · simp (disch := decide) only [e₃j, e₂j, e₁j, g_pb]

/-- **Multiplication on renamed registers.** `RatMul.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 77 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {q₁ q₂ : ℚ} {f : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpa : RatAt w x.mem (x.regs (g pa)) q₁ f)
    (hpb : RatAt w x.mem (x.regs (g pb)) q₂ f)
    (hfit : Fits w (f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂)) ∧
      y.regs (g res) = f ∧ RatAt w y.mem f (q₁ * q₂) (y.regs (g frontier)) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs (g frontier) ≤
        f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpa hpb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end RatMul

namespace RatDiv

open RatArith

/-- Reserve the two pointer cells at the frontier, load the pointers of `q₁ = a / b` and
`q₂ = c / d`, write the integer `d` (`RatArith.intOfNatAt`) and give it the sign of `c` by copying
the sign cell of `c` over its sign cell, write the products `a (± d)` (`RatArith.intMulAt`) and
`b |c|` (`RatArith.natMulAt`, on the magnitude block of `c`), and reduce the fraction into the
reserved cells (`RatArith.makeAt`). -/
def program : Code .standard 77 := ram[
  one ← #1; res ← frontier; t ← one + one; frontier ← frontier + t;
  r₀ ← *pa; t ← pa + one; r₁ ← *t; r₂ ← *pb; t ← pb + one; r₃ ← *t;
  ⟪intOfNatAt r₃ r₅⟫; u ← *r₂; *r₅ ← u; r₇ ← r₂ + one;
  ⟪intMulAt r₀ r₅ r₈⟫; ⟪natMulAt r₁ r₇ r₉⟫; ⟪makeAt r₈ r₉⟫ ]

/-- The instruction bound, for the bit lengths `n = ratBits q₁ + ratBits q₂` and the digit counts
`l = ratDigits w q₁ + ratDigits w q₂` of the numerators and the denominators. -/
def time (n l : ℕ) : ℕ := n * (400 * l + 500) + 13 * l * l + 130 * l + 450

/-- The cells allocated at the frontier, for the bit lengths `n = ratBits q₁ + ratBits q₂` and
the digit counts `l = ratDigits w q₁ + ratDigits w q₂` of the numerators and the denominators. -/
def alloc (n l : ℕ) : ℕ := n * (8 * l + 16) + 6 * l + 30

/-- The calls and the `42` instructions around them are within `time`. -/
theorem time_le {la lb lc ld m n n' l' : ℕ} (hm : m ≤ ld) (hn' : n' ≤ n)
    (hl' : l' ≤ la + lb + (lc + ld)) :
    IntOfNat.time ld + IntMul.time la m + NatMul.time lb lc + RatMake.time n' l' + 42 ≤
      time n (la + lb + (lc + ld)) := by
  have hR := RatMake.time_mono hn' hl'
  unfold IntOfNat.time IntMul.time NatMul.time RatMake.time time at *
  have p₁ : la * m ≤ la * ld := Nat.mul_le_mul_left _ hm
  have p₃ : la * ld + lb * lc ≤ (la + lb + (lc + ld)) * (la + lb + (lc + ld)) := by nlinarith
  nlinarith

/-- The calls and the two pointer cells are within `alloc`. -/
theorem alloc_le {la lb lc ld m n n' l' : ℕ} (hm : m ≤ ld) (hn' : n' ≤ n)
    (hl' : l' ≤ la + lb + (lc + ld)) :
    2 + IntOfNat.alloc ld + IntMul.alloc la m + NatMul.alloc lb lc + RatMake.alloc n' l' ≤
      alloc n (la + lb + (lc + ld)) := by
  have hR := RatMake.alloc_mono hn' hl'
  unfold IntOfNat.alloc IntMul.alloc NatMul.alloc RatMake.alloc alloc at *
  nlinarith

/-- **Division.** For rationals `q₁` at `pa` and `q₂ ≠ 0` at `pb` below the frontier `f`, the
radix in `beta` and the half width `w / 2` in `half`, the program writes `q₁ / q₂` (in lowest
terms) at `f`, with its numerator and denominator at or above `f + 2`, leaves `f` in `res` and
advances the frontier past it, at most to `f + alloc n l`, within `time n l` instructions, for the
bit lengths `n = ratBits q₁ + ratBits q₂` and the digit counts `l = ratDigits w q₁ + ratDigits w q₂`
of the numerators and the denominators. Memory below `f`, the radix, `half`, `pa` and `pb` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {q₁ q₂ : ℚ} {f : ℕ} (hq₂ : q₂ ≠ 0)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpa : RatAt w x.mem (x.regs pa) q₁ f) (hpb : RatAt w x.mem (x.regs pb) q₂ f)
    (hfit : Fits w (f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂))) :
    ∃ y, ExecWithin w program x y
        (time (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂)) ∧
      y.regs res = f ∧ RatAt w y.mem f (q₁ / q₂) (y.regs frontier) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs frontier ≤ f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa ⊢
  rw [hpB] at hpb ⊢
  obtain ⟨hpA1, hna, hda⟩ := hpa
  obtain ⟨hpB1, hnb, hdb⟩ := hpb
  have hb0 := q₁.den_pos
  have hd0 := q₂.den_pos
  have hc0 : 0 < q₂.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hq₂)
  -- the divisor `± d`, with the sign of `c`
  obtain ⟨D, hD⟩ : ∃ D : ℤ, (if q₂.num < 0 then -(q₂.den : ℤ) else q₂.den) = D := ⟨_, rfl⟩
  have hDabs : D.natAbs = q₂.den := by rw [← hD]; split_ifs <;> simp
  obtain ⟨hsb, hsd⟩ := sizes_mul hw q₁.num.natAbs q₁.den q₂.den q₂.num.natAbs
  rw [← hDabs, ← Int.natAbs_mul] at hsb hsd
  rw [hDabs] at hsb hsd
  have hm : digitLen w D.natAbs ≤ digitLen w q₂.den := by rw [hDabs]
  have hsb' : Nat.log 2 (q₁.num * D).natAbs + 1 + (Nat.log 2 (q₁.den * q₂.num.natAbs) + 1) ≤
      ratBits q₁ + ratBits q₂ := by unfold ratBits; omega
  have hsd' : digitLen w (q₁.num * D).natAbs + digitLen w (q₁.den * q₂.num.natAbs) ≤
      ratDigits w q₁ + ratDigits w q₂ := by unfold ratDigits; omega
  have htl : _ ≤ time (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) :=
    time_le hm hsb' hsd'
  have hal : _ ≤ alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) :=
    alloc_le hm hsb' hsd'
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hpA1' : Fits w (pA + 1) := hfit.of_le (by omega)
  have hpB1' : Fits w (pB + 1) := hfit.of_le (by omega)
  have hnbE := hnb.lt
  have hpC1 : Fits w (x.mem pB + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hpA, hpB]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g_beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have g_f : x₁.regs frontier = f + 2 := by subst hx₁; wram_simp [hf]
  have g_one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have g_res : x₁.regs res = f := by subst hx₁; wram_simp [hf]
  have g_pa : x₁.regs pa = pA := by subst hx₁; wram_simp [hpA]
  have g_pb : x₁.regs pb = pB := by subst hx₁; wram_simp [hpB]
  have g₀ : x₁.regs r₀ = x.mem pA := by subst hx₁; wram_simp [hpA]
  have g₁ : x₁.regs r₁ = x.mem (pA + 1) := by subst hx₁; wram_simp [hpA]
  have g₂ : x₁.regs r₂ = x.mem pB := by subst hx₁; wram_simp [hpB]
  have g₃ : x₁.regs r₃ = x.mem (pB + 1) := by subst hx₁; wram_simp [hpB]
  -- 1. the integer `d` at `f + 2`, then with the sign of `c`
  wram_call (intOfNatAt_exec hw x₁ (src := r₃) (dst := r₅) (by decide) (by decide)
    (A := q₂.den) (F := f + 2) g_beta g_f (by rw [g₃, em₁]; exact hdb.mono (by omega))
    (hfit.of_le (by omega)))
    with y₁ ⟨e₁d, e₁I, e₁f, e₁m, e₁j⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at e₁I e₁f
  have l₁ : f + 2 < F₁ := by have := e₁I.2.lt; omega
  have m₁ : ∀ a < f + 2, y₁.mem a = x.mem a := fun a ha => by rw [e₁m a ha, em₁]
  have k₂ : y₁.regs r₂ = x.mem pB := by simp (disch := decide) only [e₁j, g₂]
  have k_one : y₁.regs one = 1 := by simp (disch := decide) only [e₁j, g_one]
  have hsc : y₁.mem (x.mem pB) = if q₂.num < 0 then 1 else 0 := by
    rw [m₁ _ (by omega), hnb.1]
  wram_exec [k₂, e₁d, hsc, k_one]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = Function.update y₁.mem (f + 2) (if q₂.num < 0 then 1 else 0) := by
    subst hx₂; wram_simp
  have hx₂j (j : Fin 77) (hj : j ≠ u) (hj' : j ≠ r₇) : x₂.regs j = y₁.regs j := by
    subst hx₂; wram_simp
  have g₇ : x₂.regs r₇ = x.mem pB + 1 := by subst hx₂; wram_simp [k₂]
  have hDI : IntAt w x₂.mem (f + 2) D F₁ := by
    rw [em₂, ← hD]; exact e₁I.resign hd0
  have m₂ : ∀ a < f + 2, x₂.mem a = x.mem a := fun a ha => by
    rw [em₂, Function.update_of_ne (by omega), m₁ a ha]
  -- 2. `a (± d)` at `F₁`
  wram_call (intMulAt_exec hw x₂ (s₁ := r₀) (s₂ := r₅) (dst := r₈) (by decide) (by decide)
    (by decide) (z₁ := q₁.num) (z₂ := D) (F := F₁)
    (by rw [hx₂j beta (by decide) (by decide)]; simp (disch := decide) only [e₁j, g_beta])
    (by rw [hx₂j frontier (by decide) (by decide), hF₁])
    (by
      rw [hx₂j r₀ (by decide) (by decide)]
      simp (disch := decide) only [e₁j, g₀]
      exact (hna.mono_mem fun a ha => m₂ a (by omega)).mono (by omega))
    (by rw [hx₂j r₅ (by decide) (by decide), e₁d]; exact hDI) (hfit.of_le (by omega)))
    with y₃ ⟨e₃d, e₃I, e₃f, e₃m, e₃j⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at e₃I e₃f
  have l₃ : F₁ < F₃ := by have := e₃I.2.lt; omega
  have m₃ : ∀ a < f + 2, y₃.mem a = x.mem a := fun a ha => by rw [e₃m a (by omega), m₂ a ha]
  -- 3. `b |c|` at `F₃`
  wram_exec
  wram_call (natMulAt_exec hw y₃ (s₁ := r₁) (s₂ := r₇) (dst := r₉) (by decide) (by decide)
    (by decide) (A := q₁.den) (B := q₂.num.natAbs) (F := F₃)
    (by
      rw [e₃j beta (by decide) (by decide) (by decide), hx₂j beta (by decide) (by decide)]
      simp (disch := decide) only [e₁j, g_beta]) hF₃
    (by
      rw [e₃j r₁ (by decide) (by decide) (by decide), hx₂j r₁ (by decide) (by decide)]
      simp (disch := decide) only [e₁j, g₁]
      exact (hda.mono_mem fun a ha => m₃ a (by omega)).mono (by omega))
    (by
      rw [e₃j r₇ (by decide) (by decide) (by decide), g₇]
      exact (hnb.2.mono_mem fun a ha => m₃ a (by omega)).mono (by omega))
    (hfit.of_le (by omega)))
    with y₄ ⟨e₄d, e₄N, e₄f, e₄m, e₄j⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
  rw [hF₄] at e₄N e₄f
  have l₄ : F₃ < F₄ := by have := e₄N.2; unfold blockEnd at this; omega
  have m₄ : ∀ a < f + 2, y₄.mem a = x.mem a := fun a ha => by rw [e₄m a (by omega), m₃ a ha]
  -- 4. the fraction in lowest terms, into the cells `f` and `f + 1`
  wram_call (makeAt_exec hw y₄ (sz := r₈) (sd := r₉) (by decide)
    (z := q₁.num * D) (d := q₁.den * q₂.num.natAbs) (F := F₄) (p := f)
    (by
      rw [e₄j beta (by decide) (by decide) (by decide),
        e₃j beta (by decide) (by decide) (by decide), hx₂j beta (by decide) (by decide)]
      simp (disch := decide) only [e₁j, g_beta])
    (by
      rw [e₄j half (by decide) (by decide) (by decide),
        e₃j half (by decide) (by decide) (by decide), hx₂j half (by decide) (by decide)]
      simp (disch := decide) only [e₁j, g_half]) hF₄
    (by
      rw [e₄j one (by decide) (by decide) (by decide), e₃j one (by decide) (by decide) (by decide),
        hx₂j one (by decide) (by decide)]
      simp (disch := decide) only [e₁j, g_one])
    (by
      rw [e₄j res (by decide) (by decide) (by decide), e₃j res (by decide) (by decide) (by decide),
        hx₂j res (by decide) (by decide)]
      simp (disch := decide) only [e₁j, g_res]) (by omega)
    (by
      rw [e₄j r₈ (by decide) (by decide) (by decide), e₃d]
      exact (e₃I.mono_mem fun a ha => e₄m a ha).mono (by omega))
    (by rw [e₄d]; exact e₄N) (Nat.mul_pos hb0 hc0) (hfit.of_le (by omega)))
    with y₅ ⟨e₅R, e₅p, e₅p1, e₅f, e₅m, e₅j⟩
  rw [← hD, rat_div_eq q₁ q₂ hq₂] at e₅R
  have keep (j : Fin 77) (hj : 57 ≤ j.val) (hjf : j ≠ frontier) (hjt : j ≠ t) (hju : j ≠ u)
      (h₅ : j ≠ r₅) (h₇ : j ≠ r₇) (h₈ : j ≠ r₈) (h₉ : j ≠ r₉) : y₅.regs j = x₁.regs j := by
    rw [e₅j j hj hjf hjt hju, e₄j j hj hjf h₉, e₃j j hj hjf h₈, hx₂j j hju h₇, e₁j j hj hjf h₅]
  refine ⟨by omega, ?_, e₅R, by omega, by omega, by omega, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · rw [keep res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_res]
  · rw [e₅m a (by omega) (by omega) (by omega), m₄ a (by omega)]
  · rw [keep beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_beta]
  · rw [keep half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_half]
  · rw [keep pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_pa]
  · rw [keep pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_pb]

/-- **Division on renamed registers.** `RatDiv.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 77 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {q₁ q₂ : ℚ} {f : ℕ} (hq₂ : q₂ ≠ 0) (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hpa : RatAt w x.mem (x.regs (g pa)) q₁ f) (hpb : RatAt w x.mem (x.regs (g pb)) q₂ f)
    (hfit : Fits w (f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂)) ∧
      y.regs (g res) = f ∧ RatAt w y.mem f (q₁ / q₂) (y.regs (g frontier)) ∧
      f + 2 ≤ y.mem f ∧ f + 2 ≤ y.mem (f + 1) ∧
      y.regs (g frontier) ≤
        f + alloc (ratBits q₁ + ratBits q₂) (ratDigits w q₁ + ratDigits w q₂) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hq₂ hbeta hhalf hf hpa hpb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end RatDiv

/-! ### Comparison -/

namespace RatCmp

open RatArith

/-- Keep the frontier in `u`, load the pointers of `q₁ = a / b` and `q₂ = c / d`, write the
integers `b` and `d` and the products `a d` and `c b` as scratch at the frontier, compare the
products (`RatArith.intCmpAt`), and restore the frontier. -/
def program : Code .standard 77 := ram[
  one ← #1; u ← frontier;
  r₀ ← *pa; t ← pa + one; r₁ ← *t; r₂ ← *pb; t ← pb + one; r₃ ← *t;
  ⟪intOfNatAt r₁ r₄⟫; ⟪intOfNatAt r₃ r₅⟫; ⟪intMulAt r₀ r₅ r₆⟫; ⟪intMulAt r₂ r₄ r₇⟫;
  ⟪intCmpAt r₆ r₇⟫; frontier ← u ]

/-- The instruction bound, for the digit counts `l = ratDigits w q₁ + ratDigits w q₂` of the
numerators and the denominators. -/
def time (l : ℕ) : ℕ := 13 * l * l + 40 * l + 200

/-- The scratch cells used at the frontier, for the digit counts
`l = ratDigits w q₁ + ratDigits w q₂` of the numerators and the denominators. -/
def alloc (l : ℕ) : ℕ := 2 * l + 8

/-- The calls and the `34` instructions around them are within `time`. -/
theorem time_le {la lb lc ld m₁ m₂ k₁ k₂ : ℕ} (hm₁ : m₁ ≤ ld) (hm₂ : m₂ ≤ lb)
    (hk₁ : k₁ ≤ la + ld) (hk₂ : k₂ ≤ lc + lb) :
    IntOfNat.time lb + IntOfNat.time ld + IntMul.time la m₁ + IntMul.time lc m₂ +
      IntCmp.time k₁ k₂ + 34 ≤ time (la + lb + (lc + ld)) := by
  unfold IntOfNat.time IntMul.time IntCmp.time time
  have p₁ : la * m₁ ≤ la * ld := Nat.mul_le_mul_left _ hm₁
  have p₂ : lc * m₂ ≤ lc * lb := Nat.mul_le_mul_left _ hm₂
  have p₃ : la * ld + lc * lb ≤ (la + lb + (lc + ld)) * (la + lb + (lc + ld)) := by nlinarith
  nlinarith

/-- The calls are within `alloc`. -/
theorem alloc_le {la lb lc ld m₁ m₂ : ℕ} (hm₁ : m₁ ≤ ld) (hm₂ : m₂ ≤ lb) :
    IntOfNat.alloc lb + IntOfNat.alloc ld + IntMul.alloc la m₁ + IntMul.alloc lc m₂ ≤
      alloc (la + lb + (lc + ld)) := by
  unfold IntOfNat.alloc IntMul.alloc alloc
  omega

/-- **Comparison.** For rationals `q₁` at `pa` and `q₂` at `pb` below the frontier `f`, the radix
in `beta`, and the address `f + alloc l` fitting a word, the program leaves `0`, `1` or `2` in
`ord` for `q₁ < q₂`, `q₁ = q₂` and `q₁ > q₂`, within `time l` instructions, for the digit counts
`l = ratDigits w q₁ + ratDigits w q₂` of the numerators and the denominators. It writes its
intermediate integers as scratch at and above `f` and leaves the frontier at `f`, so they are
released; memory below `f`, the radix, `pa` and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {q₁ q₂ : ℚ} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : RatAt w x.mem (x.regs pa) q₁ f) (hpb : RatAt w x.mem (x.regs pb) q₂ f)
    (hfit : Fits w (f + alloc (ratDigits w q₁ + ratDigits w q₂))) :
    ∃ y, ExecWithin w program x y (time (ratDigits w q₁ + ratDigits w q₂)) ∧
      y.regs ord = (if q₁ < q₂ then 0 else if q₁ = q₂ then 1 else 2) ∧
      y.regs frontier = f ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa ⊢
  rw [hpB] at hpb ⊢
  obtain ⟨hpA1, hna, hda⟩ := hpa
  obtain ⟨hpB1, hnb, hdb⟩ := hpb
  have hm₁ : digitLen w (q₂.den : ℤ).natAbs ≤ digitLen w q₂.den := by rw [Int.natAbs_natCast]
  have hm₂ : digitLen w (q₁.den : ℤ).natAbs ≤ digitLen w q₁.den := by rw [Int.natAbs_natCast]
  have hk₁ : digitLen w (q₁.num * q₂.den).natAbs ≤
      digitLen w q₁.num.natAbs + digitLen w q₂.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]; exact NatMul.digitLen_mul_le hw _ _
  have hk₂ : digitLen w (q₂.num * q₁.den).natAbs ≤
      digitLen w q₂.num.natAbs + digitLen w q₁.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]; exact NatMul.digitLen_mul_le hw _ _
  have htl : _ ≤ time (ratDigits w q₁ + ratDigits w q₂) := time_le hm₁ hm₂ hk₁ hk₂
  have hal : _ ≤ alloc (ratDigits w q₁ + ratDigits w q₂) :=
    alloc_le (la := digitLen w q₁.num.natAbs) (lc := digitLen w q₂.num.natAbs) hm₁ hm₂
  have h1 : Fits w 1 := fits_one (by omega)
  have hpA1' : Fits w (pA + 1) := hfit.of_le (by omega)
  have hpB1' : Fits w (pB + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hpA, hpB]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g_beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_f : x₁.regs frontier = f := by subst hx₁; wram_simp [hf]
  have g_u : x₁.regs u = f := by subst hx₁; wram_simp [hf]
  have g_pa : x₁.regs pa = pA := by subst hx₁; wram_simp [hpA]
  have g_pb : x₁.regs pb = pB := by subst hx₁; wram_simp [hpB]
  have g₀ : x₁.regs r₀ = x.mem pA := by subst hx₁; wram_simp [hpA]
  have g₁ : x₁.regs r₁ = x.mem (pA + 1) := by subst hx₁; wram_simp [hpA]
  have g₂ : x₁.regs r₂ = x.mem pB := by subst hx₁; wram_simp [hpB]
  have g₃ : x₁.regs r₃ = x.mem (pB + 1) := by subst hx₁; wram_simp [hpB]
  -- 1. the integer `b` at `f`
  wram_call (intOfNatAt_exec hw x₁ (src := r₁) (dst := r₄) (by decide) (by decide)
    (A := q₁.den) (F := f) g_beta g_f (by rw [g₁, em₁]; exact hda) (hfit.of_le (by omega)))
    with y₁ ⟨e₁d, e₁I, e₁f, e₁m, e₁j⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at e₁I e₁f
  have l₁ : f < F₁ := e₁I.lt
  have m₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [e₁m a ha, em₁]
  -- 2. the integer `d` at `F₁`
  wram_exec
  wram_call (intOfNatAt_exec hw y₁ (src := r₃) (dst := r₅) (by decide) (by decide)
    (A := q₂.den) (F := F₁) (by simp (disch := decide) only [e₁j, g_beta]) hF₁
    (by
      simp (disch := decide) only [e₁j, g₃]
      exact (hdb.mono_mem fun a ha => m₁ a ha).mono (by omega))
    (hfit.of_le (by omega)))
    with y₂ ⟨e₂d, e₂I, e₂f, e₂m, e₂j⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at e₂I e₂f
  have l₂ : F₁ < F₂ := by have := e₂I.2.lt; omega
  have m₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [e₂m a (by omega), m₁ a ha]
  -- 3. `a d` at `F₂`
  wram_exec
  wram_call (intMulAt_exec hw y₂ (s₁ := r₀) (s₂ := r₅) (dst := r₆) (by decide) (by decide)
    (by decide) (z₁ := q₁.num) (z₂ := (q₂.den : ℤ)) (F := F₂)
    (by simp (disch := decide) only [e₂j, e₁j, g_beta]) hF₂
    (by
      simp (disch := decide) only [e₂j, e₁j, g₀]
      exact (hna.mono_mem fun a ha => m₂ a ha).mono (by omega))
    (by rw [e₂d]; exact e₂I) (hfit.of_le (by omega)))
    with y₃ ⟨e₃d, e₃I, e₃f, e₃m, e₃j⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at e₃I e₃f
  have l₃ : F₂ < F₃ := by have := e₃I.2.lt; omega
  have m₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by rw [e₃m a (by omega), m₂ a ha]
  -- 4. `c b` at `F₃`
  wram_exec
  wram_call (intMulAt_exec hw y₃ (s₁ := r₂) (s₂ := r₄) (dst := r₇) (by decide) (by decide)
    (by decide) (z₁ := q₂.num) (z₂ := (q₁.den : ℤ)) (F := F₃)
    (by simp (disch := decide) only [e₃j, e₂j, e₁j, g_beta]) hF₃
    (by
      simp (disch := decide) only [e₃j, e₂j, e₁j, g₂]
      exact (hnb.mono_mem fun a ha => m₃ a ha).mono (by omega))
    (by
      simp (disch := decide) only [e₃j, e₂j, e₁d]
      exact (e₁I.mono_mem fun a ha => by rw [e₃m a (by omega), e₂m a ha]).mono (by omega))
    (hfit.of_le (by omega)))
    with y₄ ⟨e₄d, e₄I, e₄f, e₄m, e₄j⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
  rw [hF₄] at e₄I e₄f
  have l₄ : F₃ < F₄ := by have := e₄I.2.lt; omega
  have m₄ : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by rw [e₄m a (by omega), m₃ a ha]
  -- 5. compare `a d` and `c b`
  wram_exec
  wram_call (intCmpAt_exec hw y₄ (s₁ := r₆) (s₂ := r₇) (by decide)
    (z₁ := q₁.num * q₂.den) (z₂ := q₂.num * q₁.den) (F := F₄)
    (by
      simp (disch := decide) only [e₄j, e₃d]
      exact (e₃I.mono_mem fun a ha => e₄m a ha).mono (by omega))
    (by rw [e₄d]; exact e₄I) (hfit.of_le (by omega)))
    with y₅ ⟨e₅o, e₅m, e₅j⟩
  have k_u : y₅.regs u = f := by simp (disch := decide) only [e₅j, e₄j, e₃j, e₂j, e₁j, g_u]
  wram_exec [k_u]
  refine ⟨?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
  · wram_simp [e₅o]
    exact rat_ord_code q₁ q₂
  · wram_simp
  · wram_simp
    rw [e₅m, m₄ a ha]
  · wram_simp
    simp (disch := decide) only [e₅j, e₄j, e₃j, e₂j, e₁j, g_beta]
  · wram_simp
    simp (disch := decide) only [e₅j, e₄j, e₃j, e₂j, e₁j, g_pa]
  · wram_simp
    simp (disch := decide) only [e₅j, e₄j, e₃j, e₂j, e₁j, g_pb]

/-- **Comparison on renamed registers.** `RatCmp.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 77 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {q₁ q₂ : ℚ} {f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : RatAt w x.mem (x.regs (g pa)) q₁ f) (hpb : RatAt w x.mem (x.regs (g pb)) q₂ f)
    (hfit : Fits w (f + alloc (ratDigits w q₁ + ratDigits w q₂))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (ratDigits w q₁ + ratDigits w q₂)) ∧
      y.regs (g ord) = (if q₁ < q₂ then 0 else if q₁ = q₂ then 1 else 2) ∧
      y.regs (g frontier) = f ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hpb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end RatCmp

end SingleExponentialLIP.WordRAM
