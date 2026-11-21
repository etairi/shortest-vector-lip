import SingleExponentialLIP.WordRAM.Bignum.Compare
import SingleExponentialLIP.WordRAM.Bignum.Sub
import SingleExponentialLIP.WordRAM.Bignum.Shift

/-!
# Division with remainder of multi-word natural numbers on the word RAM

Binary long division `A = (A / B) * B + A % B` for `B > 0`, in the block representation
`SingleExponentialLIP.WordRAM.Holds` of `Bignum/Basic.lean`. It belongs to the multi-word
arithmetic with which the algorithm of the paper is run on the word RAM, for its bit-cost bound
(Theorem 1, and the exact arithmetic of Lemma 1 and Theorem 3); no statement of the paper is proved
here.

This is the first composite routine of the library. It runs the built routines `NatZero`,
`NatBitLen`, `NatShl1`, `NatTestBit`, `NatCmp` and `NatSub` on its low registers (`Code.rename`),
copies their arguments in and their results out, and uses their `exec` and `exec_rename`
specifications without re-proving them.

## Algorithm

Let `L = Nat.log 2 A + 1` be the bit length of `A` (`L = 0` for `A = 0`, `NatBitLen`). Start from
the blocks `r = 0` and `q = 0` (`NatZero`) and, for `i = L - 1, …, 0`:

1. `r := 2 r` (`NatShl1`), then add bit `i` of `A` (`NatTestBit`) to the new block in place
   (`NatAddBit`);
2. compare `r` with `B` (`NatCmp`); if `r ≥ B`, set `r := r - B` (`NatSub`) and `c := 1`, and
   otherwise `c := 0`;
3. `q := 2 q` (`NatShl1`), then add `c` to the new block in place (`NatAddBit`).

When the bits `L - 1, …, i` have been processed, the remainder block holds `⌊A / 2^i⌋ % B` and the
quotient block holds `⌊A / 2^i⌋ / B` (the invariant `Inv`). A round rests on
`⌊A / 2^i⌋ = 2 ⌊A / 2^(i+1)⌋ + bit i of A` (`NatDivMod.div_two_pow_eq_two_mul_add`) and on
`2 P + b = (2 (P % B) + b) + 2 (P / B) B` with `2 (P % B) + b < 2 B` (`NatDivMod.div_mod_step`).
Since `A < 2 ^ L`, the blocks start correct, and at `i = 0` they hold `A % B` and `A / B`.

`NatAddBit` writes into a block in place: it adds a bit `b ≤ 1` to an even number `E`. For
`E ≠ 0` this changes only the lowest digit (`NatAddBit.holds_add_bit`); for the block `[0]` of
`0` it writes `b` into the cells `ptr` and `ptr + 1`, which gives the block `[1, 1]` of `1` when
`b = 1`, and sets the frontier to `ptr + 2`. The division applies it only to the block that
`NatShl1` has just written at the frontier, which lies above the initial frontier and is not yet
referenced elsewhere.

## Allocation and cost

Every intermediate block is fresh. With `la` and `lb` the digit counts of `A` and `B`, the
remainder has at most `lb` digits and the quotient at most `la` (`NatDivMod.digitLen_mod_le`,
`NatDivMod.digitLen_div_le`), the doubled remainder plus a bit at most `lb + 1`
(`NatDivMod.digitLen_two_mul_add_le`). A round therefore allocates at most `la + 2 lb + 6` cells
and runs within `11 la + 67 lb + 150` instructions, and the division within
`(log₂ A + 1) (70 (la + lb) + 160) + 40` instructions and `(log₂ A + 1) (la + 2 lb + 6) + 2`
cells. No cell below the initial frontier `f` changes. There are two results, so they cannot both
start at `f`: the remainder block starts at or above `f`, the quotient block after it, and the
frontier after both.

The only width hypothesis is `Fits w (f + alloc …)` on the largest address. The bound
`Fits w (Nat.log 2 A + 1)` that `NatBitLen` and `NatTestBit` need follows from it, since `alloc`
is at least the bit length.

## Main definitions

* `NatAddBit.program`, `NatAddBit.time`: adding a bit to an even number in place, within `9`
  instructions.
* `NatDivMod.program`, `NatDivMod.time`, `NatDivMod.alloc`: long division.

## Main results

* `NatAddBit.exec`, `NatAddBit.exec_rename`: the bit added in place.
* `NatDivMod.exec`, `NatDivMod.exec_rename`: the quotient `A / B` and the remainder `A % B` as
  fresh canonical blocks, with memory below the frontier, the inputs, `beta` and `half` unchanged.
* `NatDivMod.div_two_pow_eq_two_mul_add`, `NatDivMod.div_mod_step`: the arithmetic of one round.

## Implementation notes

The program has `27` registers: the subroutines run on the low registers `0, …, 15`
(`NatDivMod.low`), and the registers `16, …, 26` of the division lie outside every subroutine bank,
so that each call leaves them unchanged (`NatDivMod.low_ne`). Each call is wrapped with the copies
of its arguments and results (`NatDivMod.dbl`, `NatDivMod.addLow`, `NatDivMod.test`,
`NatDivMod.compare`, `NatDivMod.reduce`, `NatDivMod.zeroAt`, `NatDivMod.bitLen`), each with its own
specification, and the rounds are composed from these with `ExecWithin.seq`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Adding a bit to an even number in place -/

namespace NatAddBit

/-- The radix `2 ^ (w / 2)` is even for `w ≥ 2`. -/
theorem radix_mod_two {w : ℕ} (hw : 2 ≤ w) : radix w % 2 = 0 := by
  unfold radix
  obtain ⟨k, hk⟩ : ∃ k, w / 2 = k + 1 := ⟨w / 2 - 1, by omega⟩
  rw [hk, pow_succ, Nat.mul_mod_left]

/-- Adding a bit to an even nonzero number changes only its lowest digit. -/
theorem digitsOf_add_bit {w E b : ℕ} (hw : 2 ≤ w) (hE : E % 2 = 0) (hb : b ≤ 1)
    (hE0 : E ≠ 0) : digitsOf w (E + b) = (E % radix w + b) :: digitsOf w (E / radix w) := by
  have hβ := one_lt_radix hw
  have hβ2 := radix_mod_two hw
  have hd : E % radix w % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hβ2)]
    exact hE
  have hlt : E % radix w < radix w := Nat.mod_lt _ (by omega)
  have hlt' : E % radix w + b < radix w := by omega
  have hsplit : E + b = (E % radix w + b) + radix w * (E / radix w) := by
    have := Nat.mod_add_div E (radix w)
    omega
  unfold digitsOf
  rw [Nat.digits_def' hβ (by omega)]
  congr 1
  · rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
  · rw [hsplit, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt', Nat.zero_add]

/-- Adding a bit to an even nonzero number keeps its digit count. -/
theorem digitLen_add_bit {w E b : ℕ} (hw : 2 ≤ w) (hE : E % 2 = 0) (hb : b ≤ 1)
    (hE0 : E ≠ 0) : digitLen w (E + b) = digitLen w E := by
  have hd' : digitsOf w E = E % radix w :: digitsOf w (E / radix w) :=
    Nat.digits_def' (one_lt_radix hw) (Nat.pos_of_ne_zero hE0)
  simp only [digitLen, digitsOf_add_bit hw hE hb hE0, hd', List.length_cons]

/-- **Adding a bit in place.** If the block at `p` stores an even nonzero `E`, then writing
`E % radix w + b` into its lowest digit cell `p + 1` makes it store `E + b`, for `b ≤ 1`. -/
theorem holds_add_bit {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p E b : ℕ} (h : Holds w m p E)
    (hE : E % 2 = 0) (hb : b ≤ 1) (hE0 : E ≠ 0) :
    Holds w (Function.update m (p + 1) (E % radix w + b)) p (E + b) := by
  have hd := digitsOf_add_bit hw hE hb hE0
  have hd' : digitsOf w E = E % radix w :: digitsOf w (E / radix w) :=
    Nat.digits_def' (one_lt_radix hw) (Nat.pos_of_ne_zero hE0)
  have hlen := digitLen_add_bit hw hE hb hE0
  obtain ⟨h0, h1⟩ := h
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Function.update_of_ne (by omega), h0, hlen]
  · rw [hlen] at hi
    rcases i with _ | i
    · rw [Nat.add_zero, Function.update_self, hd, List.getD_cons_zero]
    · rw [Function.update_of_ne (by omega), h1 _ hi, hd, hd', List.getD_cons_succ,
        List.getD_cons_succ]

/-- The number `1` has one digit. -/
theorem digitLen_one {w : ℕ} (hw : 2 ≤ w) : digitLen w 1 = 1 := by
  rw [digitLen, digitsOf, Nat.digits_of_lt _ 1 one_ne_zero (one_lt_radix hw),
    List.length_singleton]

/-- The block `[1, 1]` stores `1`. -/
theorem holds_one {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p : ℕ} (h0 : m p = 1) (h1 : m (p + 1) = 1) :
    Holds w m p 1 := by
  refine ⟨by rw [h0, digitLen_one hw], fun i hi => ?_⟩
  rw [digitLen_one hw] at hi
  obtain rfl : i = 0 := by omega
  rw [Nat.add_zero, h1, digitsOf, Nat.digits_of_lt _ 1 one_ne_zero (one_lt_radix hw)]
  rfl

/-- The address of the block (preserved). -/
abbrev ptr : Fin 8 := 0
/-- The bit `b ≤ 1` to add (preserved). -/
abbrev bit : Fin 8 := 1
/-- The frontier, moved to `ptr + 2` when the block is the empty block of `0`. -/
abbrev frontier : Fin 8 := 2
/-- The digit count of the block. -/
abbrev len : Fin 8 := 3
/-- Address scratch. -/
abbrev addr : Fin 8 := 4
/-- The lowest digit. -/
abbrev dig : Fin 8 := 5
/-- Constant one. -/
abbrev one : Fin 8 := 6
/-- Constant zero. -/
abbrev zero : Fin 8 := 7

/-- Add the bit `b` to the even number stored at `ptr`, in place: add it to the lowest digit of a
nonempty block; for the empty block of `0`, write `b` into the cells `ptr` and `ptr + 1` and set
the frontier to `ptr + 2`. -/
def program : Code .standard 8 := ram[
  one ← #1; zero ← #0; len ← *ptr;
  if zero < len then [ addr ← ptr + one; dig ← *addr; dig ← dig + bit; *addr ← dig ]
  else [ *ptr ← bit; addr ← ptr + one; *addr ← bit; frontier ← addr + one ] ]

/-- The instruction bound. -/
def time : ℕ := 9

/-- **Adding a bit in place.** If the block at `ptr` stores an even number `E`, ends at or below
the frontier, and `ptr + 2` fits a word, then the program makes it store `E + b` for the bit
`b ≤ 1` in `bit`, within `9` instructions. Only the cells `ptr` and `ptr + 1` change; the frontier
ends past the block and at most at `max frontier (ptr + 2)`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 8) {E : ℕ}
    (hpa : Holds w x.mem (x.regs ptr) E) (hE : E % 2 = 0) (hb : x.regs bit ≤ 1)
    (hend : blockEnd w (x.regs ptr) E ≤ x.regs frontier) (hfit : Fits w (x.regs ptr + 2)) :
    ∃ y, ExecWithin w program x y time ∧
      Holds w y.mem (x.regs ptr) (E + x.regs bit) ∧
      (∀ a, a ≠ x.regs ptr → a ≠ x.regs ptr + 1 → y.mem a = x.mem a) ∧
      blockEnd w (x.regs ptr) (E + x.regs bit) ≤ y.regs frontier ∧
      y.regs frontier ≤ max (x.regs frontier) (x.regs ptr + 2) ∧
      y.regs ptr = x.regs ptr ∧ y.regs bit = x.regs bit := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs ptr = p := ⟨_, rfl⟩
  obtain ⟨b, hbv⟩ : ∃ b, x.regs bit = b := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, x.regs frontier = F := ⟨_, rfl⟩
  rw [hp] at hpa hend hfit ⊢
  rw [hbv] at hb ⊢
  rw [hF] at hend ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hβ := one_lt_radix hw
  have hβfit := radix_fits hw
  have hp1 : Fits w (p + 1) := hfit.of_le (by omega)
  have hlen := hpa.1
  unfold program time
  by_cases hE0 : E = 0
  · -- the empty block: write `[b, b]`
    subst hE0
    rw [digitLen_zero] at hlen
    wram_exec [hp, hbv, hF, hlen]
    have hbl : digitLen w b ≤ 1 := (digitLen_le_iff hw).2 (by rw [pow_one]; omega)
    refine ⟨?_, fun a ha₁ ha₂ => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Data.set_mem, Data.write_mem]
      rw [Nat.zero_add]
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · exact holds_zero (by rw [Function.update_of_ne (by omega), Function.update_self])
      · exact holds_one hw (by rw [Function.update_of_ne (by omega), Function.update_self])
          (by rw [Function.update_self])
    · simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne ha₂, Function.update_of_ne ha₁]
    · wram_simp
      unfold blockEnd
      omega
    · wram_simp
      omega
    · wram_simp [hp]
    · wram_simp [hbv]
  · -- a nonempty block: add the bit to the lowest digit
    have hpos := digitLen_pos hw (Nat.pos_of_ne_zero hE0)
    have hd0 : x.mem (p + 1) = E % radix w := by
      have := hpa.2 0 hpos
      rw [Nat.add_zero] at this
      rw [this, getD_digitsOf hw, pow_zero, Nat.div_one]
    have hdfit : Fits w (E % radix w + b) :=
      hβfit.of_le (by have := Nat.mod_lt E (show 0 < radix w by omega); omega)
    wram_exec [hp, hbv, hF, hlen, hd0]
    refine ⟨?_, fun a _ ha₂ => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Data.set_mem, Data.write_mem]
      exact holds_add_bit hw hpa hE hb hE0
    · simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne ha₂]
    · wram_simp [hF]
      unfold blockEnd at hend ⊢
      rw [digitLen_add_bit hw hE hb hE0]
      exact hend
    · wram_simp [hF]
      omega
    · wram_simp [hp]
    · wram_simp [hbv]

/-- **Adding a bit in place** on any injectively chosen registers; the registers outside the bank
are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 8 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {E : ℕ} (hpa : Holds w x.mem (x.regs (g ptr)) E) (hE : E % 2 = 0)
    (hb : x.regs (g bit) ≤ 1) (hend : blockEnd w (x.regs (g ptr)) E ≤ x.regs (g frontier))
    (hfit : Fits w (x.regs (g ptr) + 2)) :
    ∃ y, ExecWithin w (program.rename g) x y time ∧
      Holds w y.mem (x.regs (g ptr)) (E + x.regs (g bit)) ∧
      (∀ a, a ≠ x.regs (g ptr) → a ≠ x.regs (g ptr) + 1 → y.mem a = x.mem a) ∧
      blockEnd w (x.regs (g ptr)) (E + x.regs (g bit)) ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ max (x.regs (g frontier)) (x.regs (g ptr) + 2) ∧
      y.regs (g ptr) = x.regs (g ptr) ∧ y.regs (g bit) = x.regs (g bit) ∧
      ∀ i, (∀ j, g j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h1, h2, h3, h4, h5, h6⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hpa hE hb hend hfit)
  exact ⟨y, hy, h1, h2, h3, h4, h5, h6, hframe⟩

end NatAddBit

/-! ### Long division -/

namespace NatDivMod

/-! #### The arithmetic of one round -/

/-- **Peeling off a bit.** `⌊A / 2^i⌋ = 2 ⌊A / 2^(i+1)⌋ + bit i of A`. -/
theorem div_two_pow_eq_two_mul_add (A i : ℕ) :
    A / 2 ^ i = 2 * (A / 2 ^ (i + 1)) + (if A.testBit i then 1 else 0) := by
  have h1 : A / 2 ^ (i + 1) = A / 2 ^ i / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have h2 := Nat.div_add_mod (A / 2 ^ i) 2
  rw [h1]
  by_cases hb : A.testBit i
  · rw [ite_eq_left hb]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
    omega
  · rw [ite_eq_right hb]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
    omega

/-- **One round of long division.** With `P = ⌊A / 2^(k+1)⌋` and `b` the bit `k` of `A`, the
remainder and the quotient of `⌊A / 2^k⌋ = 2 P + b` by `B` come from those of `P`: the remainder is
that of `2 (P % B) + b`, and the quotient is `2 (P / B)` plus the quotient of `2 (P % B) + b`. -/
theorem div_mod_step (A B k : ℕ) (hB : 0 < B) :
    A / 2 ^ k % B = (2 * (A / 2 ^ (k + 1) % B) + (if A.testBit k then 1 else 0)) % B ∧
      A / 2 ^ k / B = 2 * (A / 2 ^ (k + 1) / B) +
        (2 * (A / 2 ^ (k + 1) % B) + (if A.testBit k then 1 else 0)) / B := by
  rw [div_two_pow_eq_two_mul_add A k]
  generalize A / 2 ^ (k + 1) = P
  generalize (if A.testBit k then 1 else 0) = b
  have h1 := Nat.div_add_mod P B
  have h2 : B * (2 * (P / B)) = 2 * (B * (P / B)) := by ring
  have h : 2 * P + b = (2 * (P % B) + b) + B * (2 * (P / B)) := by omega
  constructor
  · rw [h, Nat.add_mul_mod_self_left]
  · rw [h, Nat.add_mul_div_left _ _ hB]
    ring

/-- The remainder has at most as many digits as the divisor. -/
theorem digitLen_mod_le (w A : ℕ) {B : ℕ} (hB : 0 < B) : digitLen w (A % B) ≤ digitLen w B :=
  digitLen_mono (Nat.mod_lt A hB).le

/-- The quotient has at most as many digits as the dividend. -/
theorem digitLen_div_le (w A B : ℕ) : digitLen w (A / B) ≤ digitLen w A :=
  digitLen_mono (Nat.div_le_self A B)

/-- A doubled remainder plus a bit has at most one digit more than the divisor. -/
theorem digitLen_two_mul_add_le {w r B b : ℕ} (hw : 2 ≤ w) (hr : r < B) (hb : b ≤ 1) :
    digitLen w (2 * r + b) ≤ digitLen w B + 1 := by
  rw [digitLen_le_iff hw, pow_succ]
  have h1 := lt_radix_pow_digitLen hw B
  have h2 := one_lt_radix hw
  have h3 : 2 * radix w ^ digitLen w B ≤ radix w ^ digitLen w B * radix w := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ h2
  omega

/-! #### Registers -/

/-- The subroutines run on the low registers `0, …, k - 1` (`k ≤ 16`), below the registers of the
division. -/
def low {k : ℕ} (hk : k ≤ 16) : Fin k → Fin 27 := Fin.castLE (by omega)

/-- The low bank is injective. -/
theorem low_injective {k : ℕ} (hk : k ≤ 16) : (low hk).Injective := Fin.castLE_injective _

/-- A register `≥ 16` lies outside every subroutine bank. -/
theorem low_ne {k : ℕ} (hk : k ≤ 16) {j : Fin 27} (hj : 16 ≤ j.val) (i : Fin k) :
    low hk i ≠ j := fun h => by
  have := congrArg Fin.val h
  dsimp [low] at this
  omega

/-- Low register `0`: argument and result of the subroutines. -/
abbrev s0 : Fin 27 := 0
/-- Low register `1`: argument and result of the subroutines. -/
abbrev s1 : Fin 27 := 1
/-- Low register `2`: argument and result of the subroutines. -/
abbrev s2 : Fin 27 := 2
/-- Low register `3`: argument and result of the subroutines. -/
abbrev s3 : Fin 27 := 3
/-- Low register `4`: argument and result of the subroutines. -/
abbrev s4 : Fin 27 := 4
/-- The address of the block of the dividend `A` (preserved). -/
abbrev pa : Fin 27 := 16
/-- The address of the block of the divisor `B` (preserved). -/
abbrev pb : Fin 27 := 17
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 27 := 18
/-- The half width `w / 2` (preserved), for `NatBitLen` and `NatTestBit`. -/
abbrev half : Fin 27 := 19
/-- The frontier: the first free address. -/
abbrev frontier : Fin 27 := 20
/-- The address of the quotient block. -/
abbrev resq : Fin 27 := 21
/-- The address of the remainder block. -/
abbrev resr : Fin 27 := 22
/-- The number of bits of `A` still to process. -/
abbrev idx : Fin 27 := 23
/-- Constant one. -/
abbrev one : Fin 27 := 24
/-- Constant zero. -/
abbrev zero : Fin 27 := 25
/-- The quotient bit of the current round. -/
abbrev cbit : Fin 27 := 26

/-- A register `≥ 16` differs from every low register. -/
theorem ne_low {j : Fin 27} (hj : 16 ≤ j.val) {i : Fin 27} (hi : i.val < 16) : j ≠ i :=
  fun h => by subst h; omega

/-! #### Calls -/

/-- `NatShl1` on the low registers. -/
def callShl1 : Code .standard 27 := NatShl1.program.rename (low (by norm_num))

/-- `NatAddBit` on the low registers. -/
def callAddBit : Code .standard 27 := NatAddBit.program.rename (low (by norm_num))

/-- `NatTestBit` on the low registers. -/
def callTestBit : Code .standard 27 := NatTestBit.program.rename (low (by norm_num))

/-- `NatCmp` on the low registers. -/
def callCmp : Code .standard 27 := NatCmp.program.rename (low (by norm_num))

/-- `NatSub` on the low registers. -/
def callSub : Code .standard 27 := NatSub.program.rename (low (by norm_num))

/-- `NatZero` on the low registers. -/
def callZero : Code .standard 27 := NatZero.program.rename (low (by norm_num))

/-- `NatBitLen` on the low registers. -/
def callBitLen : Code .standard 27 := NatBitLen.program.rename (low (by norm_num))

/-- Double the number at `p` into a fresh block at the frontier, and point `p` at it. -/
def dbl (p : Fin 27) : Code .standard 27 :=
  ram[ s0 ← p; s1 ← beta; s2 ← frontier; ⟪callShl1⟫; p ← s3; frontier ← s2 ]

/-- Add the bit in `bsrc` to the even number at `p`, in place. -/
def addLow (p bsrc : Fin 27) : Code .standard 27 :=
  ram[ s1 ← bsrc; s0 ← p; s2 ← frontier; ⟪callAddBit⟫; frontier ← s2 ]

/-- Put bit `idx` of `A` into `s3`. -/
def test : Code .standard 27 := ram[ s0 ← pa; s1 ← half; s2 ← idx; ⟪callTestBit⟫ ]

/-- Compare the remainder with `B`, with the answer in `s4`. -/
def compare : Code .standard 27 := ram[ s0 ← resr; s1 ← pb; ⟪callCmp⟫ ]

/-- Subtract `B` from the remainder into a fresh block at the frontier, and point `resr` at it. -/
def reduce : Code .standard 27 :=
  ram[ s0 ← frontier; s2 ← resr; s3 ← pb; s4 ← beta; ⟪callSub⟫; resr ← s1; frontier ← s0 ]

/-- Write a fresh block of `0` at the frontier, and point `p` at it. -/
def zeroAt (p : Fin 27) : Code .standard 27 :=
  ram[ s0 ← frontier; ⟪callZero⟫; p ← s1; frontier ← s0 ]

/-- Put the bit length of `A` into `idx`. -/
def bitLen : Code .standard 27 := ram[ s0 ← pa; s1 ← half; ⟪callBitLen⟫; idx ← s2 ]

/-- **Doubling.** `dbl p` writes `2 N` as a fresh block at the frontier `F` for the number `N` at
`p`, points `p` at it and advances the frontier past it. Memory below `F` and the registers `≥ 16`
other than `p` and the frontier are unchanged. -/
theorem dbl_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 27) {p : Fin 27} (hp : 16 ≤ p.val)
    (hpf : p ≠ frontier) {N F : ℕ} (hbeta : x.regs beta = radix w)
    (hF : x.regs frontier = F) (hN : Holds w x.mem (x.regs p) N)
    (hNF : blockEnd w (x.regs p) N ≤ F) (hfit : Fits w (F + NatShl1.alloc (digitLen w N))) :
    ∃ y, ExecWithin w (dbl p) x y (NatShl1.time (digitLen w N) + 5) ∧
      y.regs p = F ∧ Holds w y.mem F (2 * N) ∧ blockEnd w F (2 * N) ≤ y.regs frontier ∧
      y.regs frontier ≤ F + NatShl1.alloc (digitLen w N) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 27, 16 ≤ j.val → j ≠ p → j ≠ frontier → y.regs j = x.regs j := by
  have h0p : s0 ≠ p := (ne_low hp (by decide)).symm
  have h1p : s1 ≠ p := (ne_low hp (by decide)).symm
  have h2p : s2 ≠ p := (ne_low hp (by decide)).symm
  have h3p : s3 ≠ p := (ne_low hp (by decide)).symm
  unfold dbl
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁0 : x₁.regs s0 = x.regs p := by subst hx₁; wram_simp
  have hx₁1 : x₁.regs s1 = radix w := by subst hx₁; wram_simp [hbeta]
  have hx₁2 : x₁.regs s2 = F := by subst hx₁; wram_simp [hF]
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 27) (hj : 16 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ s0 := ne_low hj (by decide)
    have hj1 : j ≠ s1 := ne_low hj (by decide)
    have hj2 : j ≠ s2 := ne_low hj (by decide)
    subst hx₁; wram_simp
  unfold callShl1
  obtain ⟨y, hy, hres, hH, hlo, hhi, hmem, -, -, hframe⟩ :=
    NatShl1.exec_rename (low (k := 13) (by norm_num)) (low_injective _) hw x₁ (A := N) (f := F)
      hx₁1 hx₁2 (by show Holds w x₁.mem (x₁.regs s0) N; rw [hx₁m, hx₁0]; exact hN)
      (by show blockEnd w (x₁.regs s0) N ≤ F; rw [hx₁0]; exact hNF) hfit
  change y.regs s3 = F at hres
  change blockEnd w F (2 * N) ≤ y.regs s2 at hlo
  change y.regs s2 ≤ F + NatShl1.alloc (digitLen w N) at hhi
  refine WP.of_execWithin hy ?_
  wram_exec [hres]
  refine ⟨by wram_simp, by simpa only [Data.set_mem] using hH, by wram_simp; exact hlo,
    by wram_simp; exact hhi, fun a ha => ?_, fun j hj hjp hjf => ?_⟩
  · simp only [Data.set_mem]
    rw [hmem a ha, hx₁m]
  · wram_simp
    rw [hframe j (fun k => low_ne _ hj k), hx₁j j hj]

/-- **Adding a bit in place.** `addLow p bsrc` adds the bit `b ≤ 1` in `bsrc` to the even number
`E` at the address `P` in `p`, whose block ends at or below the frontier `F`. Memory below `P`
and the registers `≥ 16` other than the frontier are unchanged, and the frontier ends past the
block and at most at `max F (P + 2)`. -/
theorem addLow_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 27) {p bsrc : Fin 27} (hp : 16 ≤ p.val)
    {E b P F : ℕ} (hP : x.regs p = P) (hF : x.regs frontier = F)
    (hb : x.regs bsrc = b) (hb1 : b ≤ 1) (hE : Holds w x.mem P E) (hE2 : E % 2 = 0)
    (hEF : blockEnd w P E ≤ F) (hfit : Fits w (P + 2)) :
    ∃ y, ExecWithin w (addLow p bsrc) x y (NatAddBit.time + 4) ∧
      Holds w y.mem P (E + b) ∧ (∀ a < P, y.mem a = x.mem a) ∧
      blockEnd w P (E + b) ≤ y.regs frontier ∧ y.regs frontier ≤ max F (P + 2) ∧
      ∀ j : Fin 27, 16 ≤ j.val → j ≠ frontier → y.regs j = x.regs j := by
  have hp1 : p ≠ s1 := ne_low hp (by decide)
  unfold addLow
  wram_exec [hb]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁0 : x₁.regs s0 = P := by subst hx₁; wram_simp [hP]
  have hx₁1 : x₁.regs s1 = b := by subst hx₁; wram_simp
  have hx₁2 : x₁.regs s2 = F := by subst hx₁; wram_simp [hF]
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 27) (hj : 16 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ s0 := ne_low hj (by decide)
    have hj1 : j ≠ s1 := ne_low hj (by decide)
    have hj2 : j ≠ s2 := ne_low hj (by decide)
    subst hx₁; wram_simp
  unfold callAddBit
  obtain ⟨y, hy, hH, hmem, hlo, hhi, -, -, hframe⟩ :=
    NatAddBit.exec_rename (low (k := 8) (by norm_num)) (low_injective _) hw x₁ (E := E)
      (by show Holds w x₁.mem (x₁.regs s0) E; rw [hx₁m, hx₁0]; exact hE) hE2
      (by show x₁.regs s1 ≤ 1; rw [hx₁1]; exact hb1)
      (by show blockEnd w (x₁.regs s0) E ≤ x₁.regs s2; rw [hx₁0, hx₁2]; exact hEF)
      (by show Fits w (x₁.regs s0 + 2); rw [hx₁0]; exact hfit)
  change Holds w y.mem (x₁.regs s0) (E + x₁.regs s1) at hH
  change ∀ a, a ≠ x₁.regs s0 → a ≠ x₁.regs s0 + 1 → y.mem a = x₁.mem a at hmem
  change blockEnd w (x₁.regs s0) (E + x₁.regs s1) ≤ y.regs s2 at hlo
  change y.regs s2 ≤ max (x₁.regs s2) (x₁.regs s0 + 2) at hhi
  rw [hx₁0, hx₁1] at hH hlo
  rw [hx₁0, hx₁2] at hhi
  rw [hx₁0, hx₁m] at hmem
  refine WP.of_execWithin hy ?_
  wram_exec
  refine ⟨by simpa only [Data.set_mem] using hH, fun a ha => ?_, by wram_simp; exact hlo,
    by wram_simp; exact hhi, fun j hj hjf => ?_⟩
  · simp only [Data.set_mem]
    exact hmem a (by omega) (by omega)
  · wram_simp
    rw [hframe j (fun k => low_ne _ hj k), hx₁j j hj]

/-- **Testing a bit.** `test` puts bit `i` of `A` into `s3`, for `i` in `idx`, without changing
memory or the registers `≥ 16`. -/
theorem test_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 27) {A pA i : ℕ} (hpa : x.regs pa = pA)
    (hhalf : x.regs half = w / 2) (hidx : x.regs idx = i) (hi : Fits w i)
    (hA : Holds w x.mem pA A) (hAf : Fits w (blockEnd w pA A)) :
    ∃ y, ExecWithin w test x y (NatTestBit.time + 3) ∧
      y.regs s3 = (if A.testBit i then 1 else 0) ∧ y.mem = x.mem ∧
      ∀ j : Fin 27, 16 ≤ j.val → y.regs j = x.regs j := by
  unfold test
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁0 : x₁.regs s0 = pA := by subst hx₁; wram_simp [hpa]
  have hx₁1 : x₁.regs s1 = w / 2 := by subst hx₁; wram_simp [hhalf]
  have hx₁2 : x₁.regs s2 = i := by subst hx₁; wram_simp [hidx]
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 27) (hj : 16 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ s0 := ne_low hj (by decide)
    have hj1 : j ≠ s1 := ne_low hj (by decide)
    have hj2 : j ≠ s2 := ne_low hj (by decide)
    subst hx₁; wram_simp
  unfold callTestBit
  obtain ⟨y, hy, hbit, hmem, -, -, -, hframe⟩ :=
    NatTestBit.exec_rename (low (k := 11) (by norm_num)) (low_injective _) hw x₁ (A := A)
      hx₁1 (by show Fits w (x₁.regs s2); rw [hx₁2]; exact hi)
      (by show Holds w x₁.mem (x₁.regs s0) A; rw [hx₁m, hx₁0]; exact hA)
      (by show Fits w (blockEnd w (x₁.regs s0) A); rw [hx₁0]; exact hAf)
  change y.regs s3 = if A.testBit (x₁.regs s2) then 1 else 0 at hbit
  rw [hx₁2] at hbit
  refine WP.of_execWithin hy ⟨by omega, hbit, by rw [hmem, hx₁m], fun j hj => ?_⟩
  rw [hframe j (fun k => low_ne _ hj k), hx₁j j hj]

/-- **Comparing with `B`.** `compare` puts `0`, `1` or `2` into `s4` for `R < B`, `R = B` and
`R > B`, for the number `R` at `resr` and `B` at `pb`, without changing memory or the registers
`≥ 16`. -/
theorem compare_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 27) {R B pR pB : ℕ}
    (hr : x.regs resr = pR) (hpb : x.regs pb = pB)
    (hR : Holds w x.mem pR R) (hB : Holds w x.mem pB B)
    (hRf : Fits w (blockEnd w pR R)) (hBf : Fits w (blockEnd w pB B)) :
    ∃ y, ExecWithin w compare x y (NatCmp.time (digitLen w R) (digitLen w B) + 2) ∧
      y.regs s4 = (if R < B then 0 else if R = B then 1 else 2) ∧ y.mem = x.mem ∧
      ∀ j : Fin 27, 16 ≤ j.val → y.regs j = x.regs j := by
  unfold compare
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁0 : x₁.regs s0 = pR := by subst hx₁; wram_simp [hr]
  have hx₁1 : x₁.regs s1 = pB := by subst hx₁; wram_simp [hpb]
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 27) (hj : 16 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ s0 := ne_low hj (by decide)
    have hj1 : j ≠ s1 := ne_low hj (by decide)
    subst hx₁; wram_simp
  unfold callCmp
  obtain ⟨y, hy, hord, hmem, -, -, -, -, hframe⟩ :=
    NatCmp.exec_rename (low (k := 12) (by norm_num)) (low_injective _) hw x₁ (A := R) (B := B)
      (by show Holds w x₁.mem (x₁.regs s0) R; rw [hx₁m, hx₁0]; exact hR)
      (by show Holds w x₁.mem (x₁.regs s1) B; rw [hx₁m, hx₁1]; exact hB)
      (by show Fits w (blockEnd w (x₁.regs s0) R); rw [hx₁0]; exact hRf)
      (by show Fits w (blockEnd w (x₁.regs s1) B); rw [hx₁1]; exact hBf)
  change y.regs s4 = _ at hord
  refine WP.of_execWithin hy ⟨by omega, hord, by rw [hmem, hx₁m], fun j hj => ?_⟩
  rw [hframe j (fun k => low_ne _ hj k), hx₁j j hj]

/-- **Subtracting `B`.** For `B ≤ R`, `reduce` writes `R - B` as a fresh block at the frontier
`F`, for the number `R` at `resr` and `B` at `pb`, points `resr` at it and advances the frontier
past it. Memory below `F` and the registers `≥ 16` other than `resr` and the frontier are
unchanged. -/
theorem reduce_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 27) {R B pR pB F : ℕ}
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F) (hr : x.regs resr = pR)
    (hpb : x.regs pb = pB) (hR : Holds w x.mem pR R) (hRf : blockEnd w pR R ≤ F)
    (hB : Holds w x.mem pB B) (hBf : blockEnd w pB B ≤ F) (hBR : B ≤ R)
    (hfit : Fits w (F + NatSub.alloc (digitLen w R) (digitLen w B))) :
    ∃ y, ExecWithin w reduce x y (NatSub.time (digitLen w R) (digitLen w B) + 6) ∧
      y.regs resr = F ∧ Holds w y.mem F (R - B) ∧ blockEnd w F (R - B) ≤ y.regs frontier ∧
      y.regs frontier ≤ F + NatSub.alloc (digitLen w R) (digitLen w B) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 27, 16 ≤ j.val → j ≠ resr → j ≠ frontier → y.regs j = x.regs j := by
  unfold reduce
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁0 : x₁.regs s0 = F := by subst hx₁; wram_simp [hF]
  have hx₁2 : x₁.regs s2 = pR := by subst hx₁; wram_simp [hr]
  have hx₁3 : x₁.regs s3 = pB := by subst hx₁; wram_simp [hpb]
  have hx₁4 : x₁.regs s4 = radix w := by subst hx₁; wram_simp [hbeta]
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 27) (hj : 16 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ s0 := ne_low hj (by decide)
    have hj2 : j ≠ s2 := ne_low hj (by decide)
    have hj3 : j ≠ s3 := ne_low hj (by decide)
    have hj4 : j ≠ s4 := ne_low hj (by decide)
    subst hx₁; wram_simp
  unfold callSub
  obtain ⟨y, hy, hres, hH, hlo, hhi, hmem, -, -, -, hframe⟩ :=
    NatSub.exec_rename (low (k := 16) le_rfl) (low_injective _) hw x₁ (A := R) (B := B) (f := F)
      hx₁4 hx₁0 (by show Holds w x₁.mem (x₁.regs s2) R; rw [hx₁m, hx₁2]; exact hR)
      (by show blockEnd w (x₁.regs s2) R ≤ F; rw [hx₁2]; exact hRf)
      (by show Holds w x₁.mem (x₁.regs s3) B; rw [hx₁m, hx₁3]; exact hB)
      (by show blockEnd w (x₁.regs s3) B ≤ F; rw [hx₁3]; exact hBf) hBR hfit
  change y.regs s1 = F at hres
  change blockEnd w F (R - B) ≤ y.regs s0 at hlo
  change y.regs s0 ≤ F + NatSub.alloc (digitLen w R) (digitLen w B) at hhi
  refine WP.of_execWithin hy ?_
  wram_exec [hres]
  refine ⟨by wram_simp, by simpa only [Data.set_mem] using hH, by wram_simp; exact hlo,
    by wram_simp; exact hhi, fun a ha => ?_, fun j hj hjr hjf => ?_⟩
  · simp only [Data.set_mem]
    rw [hmem a ha, hx₁m]
  · wram_simp
    rw [hframe j (fun k => low_ne _ hj k), hx₁j j hj]

/-- **A fresh zero.** `zeroAt p` writes the block `[0]` of `0` at the frontier `F`, points `p` at
it and sets the frontier to `F + 1`. Only the cell `F` and, among the registers `≥ 16`, only `p` and
the frontier change. -/
theorem zeroAt_exec {w : ℕ} (x : Data 27) {p : Fin 27} (hp : 16 ≤ p.val) (hpf : p ≠ frontier)
    {F : ℕ} (hF : x.regs frontier = F) (hfit : Fits w (F + 1)) :
    ∃ y, ExecWithin w (zeroAt p) x y 8 ∧ y.regs p = F ∧ y.regs frontier = F + 1 ∧
      Holds w y.mem F 0 ∧ (∀ a, a ≠ F → y.mem a = x.mem a) ∧
      ∀ j : Fin 27, 16 ≤ j.val → j ≠ p → j ≠ frontier → y.regs j = x.regs j := by
  have h0p : s0 ≠ p := (ne_low hp (by decide)).symm
  have h1p : s1 ≠ p := (ne_low hp (by decide)).symm
  unfold zeroAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁0 : x₁.regs s0 = F := by subst hx₁; wram_simp [hF]
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 27) (hj : 16 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ s0 := ne_low hj (by decide)
    subst hx₁; wram_simp
  unfold callZero
  obtain ⟨y, hy, ⟨hres, hfr, hH, hmem⟩, hframe⟩ :=
    ExecWithin.rename_post (low_injective (k := 4) (by norm_num))
      (NatZero.exec (x₁.comap (low (k := 4) (by norm_num))) (f := F) hx₁0 hfit)
  change y.regs s1 = F at hres
  change y.regs s0 = F + 1 at hfr
  change ∀ a, a ≠ F → y.mem a = x₁.mem a at hmem
  change Holds w y.mem F 0 at hH
  refine WP.of_execWithin hy ?_
  wram_exec [hres, hfr]
  refine ⟨by wram_simp, by wram_simp, by simpa only [Data.set_mem] using hH, fun a ha => ?_,
    fun j hj hjp hjf => ?_⟩
  · simp only [Data.set_mem]
    rw [hmem a ha, hx₁m]
  · wram_simp
    rw [hframe j (fun k => low_ne _ hj k), hx₁j j hj]

/-- **The bit length.** `bitLen` puts `Nat.log 2 A + 1` into `idx`, and `0` for `A = 0`, without
changing memory or the registers `≥ 16` other than `idx`. -/
theorem bitLen_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 27) {A pA : ℕ} (hpa : x.regs pa = pA)
    (hhalf : x.regs half = w / 2) (hA : Holds w x.mem pA A) (hAf : Fits w (blockEnd w pA A))
    (hbits : Fits w (Nat.log 2 A + 1)) :
    ∃ y, ExecWithin w bitLen x y (NatBitLen.time (Nat.log 2 A + 1) + 3) ∧
      y.regs idx = (if A = 0 then 0 else Nat.log 2 A + 1) ∧ y.mem = x.mem ∧
      ∀ j : Fin 27, 16 ≤ j.val → j ≠ idx → y.regs j = x.regs j := by
  unfold bitLen
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁0 : x₁.regs s0 = pA := by subst hx₁; wram_simp [hpa]
  have hx₁1 : x₁.regs s1 = w / 2 := by subst hx₁; wram_simp [hhalf]
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 27) (hj : 16 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ s0 := ne_low hj (by decide)
    have hj1 : j ≠ s1 := ne_low hj (by decide)
    subst hx₁; wram_simp
  unfold callBitLen
  obtain ⟨y, hy, hout, hmem, -, -, hframe⟩ :=
    NatBitLen.exec_rename (low (k := 9) (by norm_num)) (low_injective _) hw x₁ (A := A)
      hx₁1 (by show Holds w x₁.mem (x₁.regs s0) A; rw [hx₁m, hx₁0]; exact hA)
      (by show Fits w (blockEnd w (x₁.regs s0) A); rw [hx₁0]; exact hAf) hbits
  change y.regs s2 = _ at hout
  refine WP.of_execWithin hy ?_
  wram_exec [hout]
  refine ⟨by wram_simp, by simp only [Data.set_mem, hmem, hx₁m], fun j hj hji => ?_⟩
  wram_simp
  rw [hframe j (fun k => low_ne _ hj k), hx₁j j hj]

/-! #### One round -/

/-- The remainder half of a round: `r := 2 r + bit idx of A`, and if `r ≥ B`, `r := r - B` with
quotient bit `cbit = 1`, otherwise `cbit = 0`. -/
def stepR : Code .standard 27 := ram[
  ⟪dbl resr⟫; ⟪test⟫; ⟪addLow resr s3⟫; ⟪compare⟫;
  if zero < s4 then [ ⟪reduce⟫; cbit ← one ] else [ cbit ← zero ] ]

/-- The quotient half of a round: `q := 2 q + cbit`. -/
def stepQ : Code .standard 27 := ram[ ⟪dbl resq⟫; ⟪addLow resq cbit⟫ ]

/-- One round: move to the next lower bit of `A`, then update the remainder and the quotient. -/
def body : Code .standard 27 := ram[ idx ← idx - one; ⟪stepR⟫; ⟪stepQ⟫ ]

/-- The quotient half of a round, within `11 ℓ_q + 32` instructions and `ℓ_q + 2` cells. -/
private theorem stepQ_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 27) {Q c F : ℕ}
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F) (hc : x.regs cbit = c)
    (hc1 : c ≤ 1) (hq : Holds w x.mem (x.regs resq) Q) (hqF : blockEnd w (x.regs resq) Q ≤ F)
    (hfit : Fits w (F + digitLen w Q + 2)) :
    ∃ y, ExecWithin w stepQ x y (11 * digitLen w Q + 32) ∧
      y.regs resq = F ∧ Holds w y.mem F (2 * Q + c) ∧
      blockEnd w F (2 * Q + c) ≤ y.regs frontier ∧ y.regs frontier ≤ F + digitLen w Q + 2 ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 27, 16 ≤ j.val → j ≠ resq → j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨y₁, hrun₁, h1p, h1H, h1lo, h1hi, h1m, h1j⟩ :=
    dbl_exec hw x (p := resq) (by decide) (by decide) hbeta hF hq hqF
      (by unfold NatShl1.alloc; rw [← Nat.add_assoc]; exact hfit)
  unfold NatShl1.alloc at h1hi
  have h1c : y₁.regs cbit = c := (h1j cbit (by decide) (by decide) (by decide)).trans hc
  obtain ⟨y₂, hrun₂, h2H, h2m, h2lo, h2hi, h2j⟩ :=
    addLow_exec hw y₁ (p := resq) (bsrc := cbit) (by decide) h1p rfl h1c hc1 h1H (by omega)
      h1lo (hfit.of_le (by omega))
  refine ⟨y₂, ?_, (h2j resq (by decide) (by decide)).trans h1p, h2H, h2lo, by omega,
    fun a ha => (h2m a ha).trans (h1m a ha), fun j hj hjq hjf => ?_⟩
  · unfold stepQ
    exact (hrun₁.seq hrun₂).mono (by unfold NatShl1.time NatAddBit.time; omega)
  · exact (h2j j hj hjf).trans (h1j j hj hjq hjf)

/-- The remainder half of a round, for a remainder `r < B` at `resr` and bit `i` of `A`: the
remainder block receives `(2 r + bit) % B` and `cbit` the quotient `(2 r + bit) / B`, within
`67 ℓ_B + 117` instructions and `2 ℓ_B + 4` cells. -/
private theorem stepR_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 27) {A B r pA pB i F : ℕ}
    (hpa : x.regs pa = pA) (hpb : x.regs pb = pB) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hone : x.regs one = 1) (hzero : x.regs zero = 0)
    (hidx : x.regs idx = i) (hF : x.regs frontier = F)
    (hA : Holds w x.mem pA A) (hAf : blockEnd w pA A ≤ F)
    (hB : Holds w x.mem pB B) (hBf : blockEnd w pB B ≤ F)
    (hr : Holds w x.mem (x.regs resr) r) (hrF : blockEnd w (x.regs resr) r ≤ F) (hrB : r < B)
    (hfit : Fits w (F + 2 * digitLen w B + 4)) (hi : Fits w i) :
    ∃ y, ExecWithin w stepR x y (67 * digitLen w B + 117) ∧
      F ≤ y.regs resr ∧
      Holds w y.mem (y.regs resr) ((2 * r + (if A.testBit i then 1 else 0)) % B) ∧
      blockEnd w (y.regs resr) ((2 * r + (if A.testBit i then 1 else 0)) % B) ≤
        y.regs frontier ∧
      y.regs frontier ≤ F + 2 * digitLen w B + 4 ∧
      y.regs cbit = (2 * r + (if A.testBit i then 1 else 0)) / B ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 27, 16 ≤ j.val → j ≠ resr → j ≠ frontier → j ≠ cbit → y.regs j = x.regs j := by
  obtain ⟨b, hbdef⟩ : ∃ b, (if A.testBit i then 1 else 0) = b := ⟨_, rfl⟩
  rw [hbdef]
  have hb1 : b ≤ 1 := by rw [← hbdef]; split_ifs <;> omega
  have hlr : digitLen w r ≤ digitLen w B := digitLen_mono hrB.le
  have hl3 : digitLen w (2 * r + b) ≤ digitLen w B + 1 := digitLen_two_mul_add_le hw hrB hb1
  have hAf' : Fits w (blockEnd w pA A) := hfit.of_le (by omega)
  have hBf' : Fits w (blockEnd w pB B) := hfit.of_le (by omega)
  -- double the remainder
  obtain ⟨y₁, hrun₁, h1p, h1H, h1lo, h1hi, h1m, h1j⟩ :=
    dbl_exec hw x (p := resr) (by decide) (by decide) hbeta hF hr hrF
      (hfit.of_le (by unfold NatShl1.alloc; omega))
  unfold NatShl1.alloc at h1hi
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, y₁.regs frontier = F₁ := ⟨_, rfl⟩
  rw [hF₁] at h1lo h1hi
  have h1A : Holds w y₁.mem pA A := hA.of_eqOn fun a _ ha => h1m a (by omega)
  -- the bit of `A`
  obtain ⟨y₂, hrun₂, h2s3, h2m, h2j⟩ :=
    test_exec hw y₁ (A := A) ((h1j pa (by decide) (by decide) (by decide)).trans hpa)
      ((h1j half (by decide) (by decide) (by decide)).trans hhalf)
      ((h1j idx (by decide) (by decide) (by decide)).trans hidx) hi h1A hAf'
  rw [hbdef] at h2s3
  -- add the bit in place
  obtain ⟨y₃, hrun₃, h3H, h3m, h3lo, h3hi, h3j⟩ :=
    addLow_exec hw y₂ (p := resr) (bsrc := s3) (by decide)
      ((h2j resr (by decide)).trans h1p) ((h2j frontier (by decide)).trans hF₁) h2s3 hb1
      (h2m ▸ h1H) (by omega) h1lo (hfit.of_le (by omega))
  obtain ⟨F₃, hF₃⟩ : ∃ F₃, y₃.regs frontier = F₃ := ⟨_, rfl⟩
  rw [hF₃] at h3lo h3hi
  have hF₃le : F₃ ≤ F + digitLen w B + 2 := by omega
  have hFF₃ : F ≤ F₃ := le_trans (by unfold blockEnd; omega) h3lo
  have h3j' (j : Fin 27) (hj : 16 ≤ j.val) (hjr : j ≠ resr) (hjf : j ≠ frontier) :
      y₃.regs j = x.regs j :=
    (h3j j hj hjf).trans ((h2j j hj).trans (h1j j hj hjr hjf))
  have h3m' (a : ℕ) (ha : a < F) : y₃.mem a = x.mem a := by
    rw [h3m a ha, h2m, h1m a ha]
  have h3B : Holds w y₃.mem pB B := hB.of_eqOn fun a _ ha => h3m' a (by omega)
  have h3r : y₃.regs resr = F :=
    (h3j resr (by decide) (by decide)).trans ((h2j resr (by decide)).trans h1p)
  -- compare with `B`
  obtain ⟨y₄, hrun₄, h4s4, h4m, h4j⟩ :=
    compare_exec hw y₃ (R := 2 * r + b) (B := B) h3r
      ((h3j' pb (by decide) (by decide) (by decide)).trans hpb) h3H h3B
      (hfit.of_le (by omega)) hBf'
  have h4j' (j : Fin 27) (hj : 16 ≤ j.val) (hjr : j ≠ resr) (hjf : j ≠ frontier) :
      y₄.regs j = x.regs j := (h4j j hj).trans (h3j' j hj hjr hjf)
  have h4zero : y₄.regs zero = 0 := (h4j' zero (by decide) (by decide) (by decide)).trans hzero
  have hB0 : 0 < B := by omega
  by_cases hlt : 2 * r + b < B
  · -- below `B`: keep the remainder, quotient bit `0`
    have hnc : ¬(Cond.lt zero s4).Holds y₄ := by
      simp only [Cond.holds_lt, h4zero, h4s4, ite_eq_left hlt]
      omega
    refine ⟨y₄.set cbit (y₄.regs zero), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold stepR
      exact (hrun₁.seq (hrun₂.seq (hrun₃.seq (hrun₄.seq
        (ExecWithin.branch_neg hnc ExecWithin.copy))))).mono
        (by unfold NatShl1.time NatTestBit.time NatAddBit.time NatCmp.time; omega)
    · rw [Data.set_regs_of_ne (by decide), h4j resr (by decide), h3r]
    · rw [Data.set_regs_of_ne (by decide), h4j resr (by decide), h3r, Data.set_mem, h4m,
        Nat.mod_eq_of_lt hlt]
      exact h3H
    · rw [Data.set_regs_of_ne (by decide), h4j resr (by decide), h3r,
        Data.set_regs_of_ne (by decide), h4j frontier (by decide), hF₃, Nat.mod_eq_of_lt hlt]
      exact h3lo
    · rw [Data.set_regs_of_ne (by decide), h4j frontier (by decide), hF₃]
      omega
    · rw [Data.set_regs_self, h4zero, Nat.div_eq_of_lt hlt]
    · intro a ha
      rw [Data.set_mem, h4m, h3m' a ha]
    · intro j hj hjr hjf hjc
      rw [Data.set_regs_of_ne hjc, h4j' j hj hjr hjf]
  · -- at least `B`: subtract `B`, quotient bit `1`
    have hge : B ≤ 2 * r + b := by omega
    have hc : (Cond.lt zero s4).Holds y₄ := by
      simp only [Cond.holds_lt, h4zero, h4s4, ite_eq_right hlt]
      split_ifs <;> omega
    obtain ⟨y₅, hrun₅, h5r, h5H, h5lo, h5hi, h5m, h5j⟩ :=
      reduce_exec hw y₄ (R := 2 * r + b) (B := B) (F := F₃)
        ((h4j' beta (by decide) (by decide) (by decide)).trans hbeta)
        ((h4j frontier (by decide)).trans hF₃) ((h4j resr (by decide)).trans h3r)
        ((h4j' pb (by decide) (by decide) (by decide)).trans hpb) (h4m ▸ h3H) h3lo
        (h4m ▸ h3B) (by omega) hge (hfit.of_le (by unfold NatSub.alloc; omega))
    unfold NatSub.alloc at h5hi
    have h5j' (j : Fin 27) (hj : 16 ≤ j.val) (hjr : j ≠ resr) (hjf : j ≠ frontier) :
        y₅.regs j = x.regs j := (h5j j hj hjr hjf).trans (h4j' j hj hjr hjf)
    have hmod : (2 * r + b) % B = 2 * r + b - B := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (2 * r + b) / B = 1 := by
      rw [Nat.div_eq_sub_div hB0 hge, Nat.div_eq_of_lt (by omega)]
    refine ⟨y₅.set cbit (y₅.regs one), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold stepR
      exact (hrun₁.seq (hrun₂.seq (hrun₃.seq (hrun₄.seq
        (ExecWithin.branch_pos hc (hrun₅.seq ExecWithin.copy)))))).mono
        (by unfold NatShl1.time NatTestBit.time NatAddBit.time NatCmp.time NatSub.time; omega)
    · rw [Data.set_regs_of_ne (by decide), h5r]
      exact hFF₃
    · rw [Data.set_regs_of_ne (by decide), h5r, Data.set_mem, hmod]
      exact h5H
    · rw [Data.set_regs_of_ne (by decide), h5r, Data.set_regs_of_ne (by decide), hmod]
      exact h5lo
    · rw [Data.set_regs_of_ne (by decide)]
      omega
    · rw [Data.set_regs_self, h5j' one (by decide) (by decide) (by decide), hone, hdiv]
    · intro a ha
      rw [Data.set_mem, h5m a (by omega), h4m, h3m' a ha]
    · intro j hj hjr hjf hjc
      rw [Data.set_regs_of_ne hjc, h5j' j hj hjr hjf]

/-! #### The division -/

/-- Compute the bit length `L` of `A`, allocate the blocks `r = 0` and `q = 0`, and run `L`
rounds of long division, from the top bit of `A` down. -/
def program : Code .standard 27 := ram[
  one ← #1; zero ← #0; ⟪bitLen⟫; ⟪zeroAt resr⟫; ⟪zeroAt resq⟫;
  while zero < idx do [ ⟪body⟫ ] ]

/-- The instruction bound of one round, for the digit counts `la` and `lb` of `A` and `B`. -/
def bodyTime (la lb : ℕ) : ℕ := 11 * la + 67 * lb + 150

/-- The cells one round allocates, for the digit counts `la` and `lb` of `A` and `B`. -/
def roundAlloc (la lb : ℕ) : ℕ := la + 2 * lb + 6

/-- The instruction bound of the division, for `nbits = Nat.log 2 A + 1` and the digit counts
`la` and `lb` of `A` and `B`. -/
def time (nbits la lb : ℕ) : ℕ := nbits * (70 * (la + lb) + 160) + 40

/-- The cells the division allocates, for `nbits = Nat.log 2 A + 1` and the digit counts `la` and
`lb` of `A` and `B`. -/
def alloc (nbits la lb : ℕ) : ℕ := nbits * (la + 2 * lb + 6) + 2

/-- The loop invariant, with `i` the number of bits still to process: the registers keep their
roles, the remainder and quotient blocks store `⌊A / 2^i⌋ % B` and `⌊A / 2^i⌋ / B`, lie in order
in `[f, frontier)`, the frontier has used at most `C` cells per processed bit beyond the two initial
cells, and memory below `f` is that of `m₀`. -/
private def Inv (w A B pA pB f L C : ℕ) (m₀ : ℕ → ℕ) (y : Data 27) : Prop :=
  y.regs pa = pA ∧ y.regs pb = pB ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs idx ≤ L ∧ f ≤ y.regs resr ∧
    Holds w y.mem (y.regs resr) (A / 2 ^ y.regs idx % B) ∧
    blockEnd w (y.regs resr) (A / 2 ^ y.regs idx % B) ≤ y.regs resq ∧
    Holds w y.mem (y.regs resq) (A / 2 ^ y.regs idx / B) ∧
    blockEnd w (y.regs resq) (A / 2 ^ y.regs idx / B) ≤ y.regs frontier ∧
    y.regs frontier + y.regs idx * C ≤ f + 2 + L * C ∧
    ∀ a < f, y.mem a = m₀ a

/-- One round keeps the invariant and processes one bit, within `bodyTime` instructions. -/
private theorem body_step {w A B pA pB f L : ℕ} {m₀ : ℕ → ℕ} (hw : 2 ≤ w)
    (hA : Holds w m₀ pA A) (hAf : blockEnd w pA A ≤ f)
    (hB : Holds w m₀ pB B) (hBf : blockEnd w pB B ≤ f) (hB0 : 0 < B)
    (hfit : Fits w (f + 2 + L * roundAlloc (digitLen w A) (digitLen w B)))
    (y : Data 27) (hy : Inv w A B pA pB f L (roundAlloc (digitLen w A) (digitLen w B)) m₀ y)
    (hc : (Cond.lt zero idx).Holds y) :
    ∃ z, ExecWithin w body y z (bodyTime (digitLen w A) (digitLen w B)) ∧
      Inv w A B pA pB f L (roundAlloc (digitLen w A) (digitLen w B)) m₀ z ∧
      z.regs idx < y.regs idx := by
  obtain ⟨hpa, hpb, hbeta, hhalf, hone, hzero, hidxL, hfr, hrH, hrq, hqH, hqF, hFb, hmem⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k, y.regs idx = k + 1 :=
    ⟨y.regs idx - 1, by simp only [Cond.holds_lt, hzero] at hc; omega⟩
  rw [hk] at hidxL hrH hrq hqH hqF hFb
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hqF hFb
  obtain ⟨C, hC⟩ : ∃ C, roundAlloc (digitLen w A) (digitLen w B) = C := ⟨_, rfl⟩
  rw [hC] at hfit hFb ⊢
  have hCdef : C = digitLen w A + 2 * digitLen w B + 6 := by rw [← hC]; rfl
  have hv := div_mod_step A B k hB0
  obtain ⟨P, hP⟩ : ∃ P, A / 2 ^ (k + 1) = P := ⟨_, rfl⟩
  rw [hP] at hrH hrq hqH hqF hv
  obtain ⟨b, hbdef⟩ : ∃ b, (if A.testBit k then 1 else 0) = b := ⟨_, rfl⟩
  rw [hbdef] at hv
  have hb1 : b ≤ 1 := by rw [← hbdef]; split_ifs <;> omega
  have hPA : P ≤ A := hP ▸ Nat.div_le_self _ _
  have hlq : digitLen w (P / B) ≤ digitLen w A :=
    (digitLen_div_le w P B).trans (digitLen_mono hPA)
  have hrB : P % B < B := Nat.mod_lt _ hB0
  have hc1 : (2 * (P % B) + b) / B ≤ 1 := by
    have : (2 * (P % B) + b) / B < 2 := (Nat.div_lt_iff_lt_mul hB0).2 (by omega)
    omega
  have hC1 : (k + 1) * C = k * C + C := by ring
  have hLC : L ≤ L * C := Nat.le_mul_of_pos_right _ (by omega)
  have hfF : f ≤ F := by unfold blockEnd at hrq hqF; omega
  have hkfit : Fits w k := hfit.of_le (by omega)
  have hAy : Holds w y.mem pA A := hA.of_eqOn fun a _ ha => hmem a (by omega)
  have hBy : Holds w y.mem pB B := hB.of_eqOn fun a _ ha => hmem a (by omega)
  -- the decrement
  have hdec : ExecWithin w (ram[ idx ← idx - one ]) y (y.set idx k) 1 := by
    have h := ExecWithin.bin (w := w) (f := BinOp.sub) (d := idx) (i := idx) (j := one) (x := y)
      (by show Fits w (y.regs idx - y.regs one); rw [hk, hone, Nat.add_sub_cancel]; exact hkfit)
    have he : BinOp.eval .sub (y.regs idx) (y.regs one) = k := by
      show y.regs idx - y.regs one = k
      rw [hk, hone, Nat.add_sub_cancel]
    rwa [he] at h
  have hx₁j (j : Fin 27) (hj : j ≠ idx) : (y.set idx k).regs j = y.regs j :=
    Data.set_regs_of_ne hj k
  -- the remainder half
  obtain ⟨x₂, hrun₂, h2r, h2H, h2lo, h2hi, h2c, h2m, h2j⟩ :=
    stepR_exec hw (y.set idx k) (A := A) (B := B) (r := P % B) (i := k) (F := F)
      ((hx₁j pa (by decide)).trans hpa) ((hx₁j pb (by decide)).trans hpb)
      ((hx₁j beta (by decide)).trans hbeta) ((hx₁j half (by decide)).trans hhalf)
      ((hx₁j one (by decide)).trans hone) ((hx₁j zero (by decide)).trans hzero)
      (Data.set_regs_self y idx k) ((hx₁j frontier (by decide)).trans hF)
      hAy (by omega) hBy (by omega)
      (by rw [hx₁j resr (by decide)]; exact hrH)
      (by rw [hx₁j resr (by decide)]; unfold blockEnd at hrq hqF ⊢; omega) hrB
      (hfit.of_le (by omega)) hkfit
  rw [hbdef] at h2H h2lo h2c
  obtain ⟨F₂, hF₂⟩ : ∃ F₂, x₂.regs frontier = F₂ := ⟨_, rfl⟩
  rw [hF₂] at h2lo h2hi
  have hFF₂ : F ≤ F₂ := le_trans (by unfold blockEnd; omega) h2lo
  have h2q : x₂.regs resq = y.regs resq :=
    (h2j resq (by decide) (by decide) (by decide) (by decide)).trans (hx₁j resq (by decide))
  -- the quotient half
  obtain ⟨x₃, hrun₃, h3q, h3H, h3lo, h3hi, h3m, h3j⟩ :=
    stepQ_exec hw x₂ (Q := P / B) (c := (2 * (P % B) + b) / B) (F := F₂)
      ((h2j beta (by decide) (by decide) (by decide) (by decide)).trans
        ((hx₁j beta (by decide)).trans hbeta)) hF₂ h2c hc1
      (by rw [h2q]; exact hqH.of_eqOn fun a _ ha => (h2m a (by omega)))
      (by rw [h2q]; omega) (hfit.of_le (by omega))
  have hx₃j (j : Fin 27) (hj : 16 ≤ j.val) (hjq : j ≠ resq) (hjr : j ≠ resr)
      (hjf : j ≠ frontier) (hjc : j ≠ cbit) (hji : j ≠ idx) : x₃.regs j = y.regs j :=
    (h3j j hj hjq hjf).trans ((h2j j hj hjr hjf hjc).trans (hx₁j j hji))
  have hx₃idx : x₃.regs idx = k :=
    (h3j idx (by decide) (by decide) (by decide)).trans
      ((h2j idx (by decide) (by decide) (by decide) (by decide)).trans
        (Data.set_regs_self y idx k))
  have hx₃r : x₃.regs resr = x₂.regs resr := h3j resr (by decide) (by decide) (by decide)
  refine ⟨x₃, ?_, ?_, by rw [hx₃idx, hk]; omega⟩
  · unfold body
    exact (hdec.seq (hrun₂.seq hrun₃)).mono (by unfold bodyTime; omega)
  · unfold Inv
    rw [hx₃idx, hx₃r, h3q, hv.1, hv.2]
    refine ⟨(hx₃j pa (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hpa,
      (hx₃j pb (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hpb,
      (hx₃j beta (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hbeta,
      (hx₃j half (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hhalf,
      (hx₃j one (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hone,
      (hx₃j zero (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hzero,
      by omega, by omega, ?_, by omega, h3H, h3lo, by omega, ?_⟩
    · exact h2H.of_eqOn fun a _ ha => h3m a (by omega)
    · intro a ha
      rw [h3m a (by omega), h2m a (by omega)]
      exact hmem a ha

/-- The loop runs one round per remaining bit and ends with no bit left. -/
private theorem loop_exec {w A B pA pB f L : ℕ} {m₀ : ℕ → ℕ} (hw : 2 ≤ w)
    (hA : Holds w m₀ pA A) (hAf : blockEnd w pA A ≤ f)
    (hB : Holds w m₀ pB B) (hBf : blockEnd w pB B ≤ f) (hB0 : 0 < B)
    (hfit : Fits w (f + 2 + L * roundAlloc (digitLen w A) (digitLen w B)))
    (x : Data 27) (hx : Inv w A B pA pB f L (roundAlloc (digitLen w A) (digitLen w B)) m₀ x) :
    ∃ y, ExecWithin w (.loop (.lt zero idx) body) x y
        (x.regs idx * (bodyTime (digitLen w A) (digitLen w B) + 2) + 2) ∧
      Inv w A B pA pB f L (roundAlloc (digitLen w A) (digitLen w B)) m₀ y ∧ y.regs idx = 0 := by
  obtain ⟨y, hy, hI, hc⟩ := ExecWithin.loop_invariant (cond := .lt zero idx) (body := body)
    (Inv w A B pA pB f L (roundAlloc (digitLen w A) (digitLen w B)) m₀) (fun y => y.regs idx)
    (body_step hw hA hAf hB hBf hB0 hfit) hx
  refine ⟨y, hy, hI, ?_⟩
  have hz : y.regs zero = 0 := hI.2.2.2.2.2.1
  simp only [Cond.holds_lt, hz] at hc
  omega

/-- **Division with remainder.** For `w ≥ 2` and `B > 0`, with the blocks of `A` at `pa` and `B`
at `pb` ending at or below the frontier `f`, the radix in `beta`, the half width `w / 2` in `half`,
and the largest address `f + alloc (log₂ A + 1) ℓ_A ℓ_B` fitting a word, the program writes the
remainder `A % B` and the quotient `A / B` as fresh canonical blocks at the addresses in `resr` and
`resq`, in this order in `[f, frontier)`, within `time (log₂ A + 1) ℓ_A ℓ_B` instructions. Memory
below `f` and the registers `beta`, `half`, `pa` and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 27) {A B f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpa : Holds w x.mem (x.regs pa) A) (hpaf : blockEnd w (x.regs pa) A ≤ f)
    (hpb : Holds w x.mem (x.regs pb) B) (hpbf : blockEnd w (x.regs pb) B ≤ f) (hB : 0 < B)
    (hfit : Fits w (f + alloc (Nat.log 2 A + 1) (digitLen w A) (digitLen w B))) :
    ∃ y, ExecWithin w program x y (time (Nat.log 2 A + 1) (digitLen w A) (digitLen w B)) ∧
      f ≤ y.regs resr ∧ Holds w y.mem (y.regs resr) (A % B) ∧
      blockEnd w (y.regs resr) (A % B) ≤ y.regs resq ∧
      Holds w y.mem (y.regs resq) (A / B) ∧
      blockEnd w (y.regs resq) (A / B) ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc (Nat.log 2 A + 1) (digitLen w A) (digitLen w B) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ v, x.regs pb = v := ⟨_, rfl⟩
  rw [hpA] at hpa hpaf ⊢
  rw [hpB] at hpb hpbf ⊢
  obtain ⟨n, hn⟩ : ∃ n, Nat.log 2 A + 1 = n := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, (if A = 0 then 0 else Nat.log 2 A + 1) = L := ⟨_, rfl⟩
  have hLn : L ≤ n := by rw [← hL, ← hn]; split_ifs <;> omega
  have hAL : A < 2 ^ L := by
    rw [← hL]
    split_ifs with hA0
    · rw [hA0]; norm_num
    · exact Nat.lt_pow_succ_log_self (by norm_num) A
  have hA0 : A / 2 ^ L = 0 := Nat.div_eq_of_lt hAL
  rw [hn] at hfit ⊢
  have hLC : L * roundAlloc (digitLen w A) (digitLen w B) + 2 ≤
      alloc n (digitLen w A) (digitLen w B) := by
    unfold alloc roundAlloc
    have := Nat.mul_le_mul_right (digitLen w A + 2 * digitLen w B + 6) hLn
    omega
  have hnalloc : n ≤ alloc n (digitLen w A) (digitLen w B) := by
    unfold alloc
    have := Nat.le_mul_of_pos_right n (show 0 < digitLen w A + 2 * digitLen w B + 6 by omega)
    omega
  have hfit' : Fits w (f + 2 + L * roundAlloc (digitLen w A) (digitLen w B)) :=
    hfit.of_le (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  -- the constants
  have hrun₀ : ExecWithin w (ram[ one ← #1 ] : Code .standard 27) x (x.set one 1) 1 :=
    ExecWithin.const h1
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, (x.set one 1).set zero 0 = x₁ := ⟨_, rfl⟩
  have hrun₁ : ExecWithin w (ram[ zero ← #0 ] : Code .standard 27) (x.set one 1) x₁ 1 :=
    hx₁ ▸ ExecWithin.const (fits_zero w)
  have hx₁j (j : Fin 27) (hj1 : j ≠ one) (hj0 : j ≠ zero) : x₁.regs j = x.regs j := by
    rw [← hx₁, Data.set_regs_of_ne hj0, Data.set_regs_of_ne hj1]
  have hx₁one : x₁.regs one = 1 := by
    rw [← hx₁, Data.set_regs_of_ne (by decide), Data.set_regs_self]
  have hx₁zero : x₁.regs zero = 0 := by rw [← hx₁, Data.set_regs_self]
  have hx₁m : x₁.mem = x.mem := by rw [← hx₁]; rfl
  -- the bit length
  obtain ⟨x₂, hrun₂, h2idx, h2m, h2j⟩ :=
    bitLen_exec hw x₁ (A := A) (pA := pA) ((hx₁j pa (by decide) (by decide)).trans hpA)
      ((hx₁j half (by decide) (by decide)).trans hhalf) (hx₁m ▸ hpa)
      (hfit.of_le (by omega)) (hn ▸ hfit.of_le (by omega))
  rw [hL] at h2idx
  -- the zero remainder and the zero quotient
  obtain ⟨x₃, hrun₃, h3r, h3f, h3H, h3m, h3j⟩ :=
    zeroAt_exec x₂ (p := resr) (by decide) (by decide) (F := f)
      ((h2j frontier (by decide) (by decide)).trans
        ((hx₁j frontier (by decide) (by decide)).trans hf)) (hfit'.of_le (by omega))
  obtain ⟨x₄, hrun₄, h4q, h4f, h4H, h4m, h4j⟩ :=
    zeroAt_exec x₃ (p := resq) (by decide) (by decide) (F := f + 1) h3f
      (hfit'.of_le (by omega))
  have hx₄j (j : Fin 27) (hj : 16 ≤ j.val) (hjq : j ≠ resq) (hjr : j ≠ resr)
      (hjf : j ≠ frontier) (hji : j ≠ idx) (hj1 : j ≠ one) (hj0 : j ≠ zero) :
      x₄.regs j = x.regs j :=
    (h4j j hj hjq hjf).trans ((h3j j hj hjr hjf).trans ((h2j j hj hji).trans (hx₁j j hj1 hj0)))
  have h4idx : x₄.regs idx = L :=
    (h4j idx (by decide) (by decide) (by decide)).trans
      ((h3j idx (by decide) (by decide) (by decide)).trans h2idx)
  have h4r : x₄.regs resr = f := (h4j resr (by decide) (by decide) (by decide)).trans h3r
  have h4one : x₄.regs one = 1 :=
    (h4j one (by decide) (by decide) (by decide)).trans
      ((h3j one (by decide) (by decide) (by decide)).trans
        ((h2j one (by decide) (by decide)).trans hx₁one))
  have h4zero : x₄.regs zero = 0 :=
    (h4j zero (by decide) (by decide) (by decide)).trans
      ((h3j zero (by decide) (by decide) (by decide)).trans
        ((h2j zero (by decide) (by decide)).trans hx₁zero))
  have hInv : Inv w A B pA pB f L (roundAlloc (digitLen w A) (digitLen w B)) x.mem x₄ := by
    unfold Inv
    rw [h4idx, h4r, h4q, h4f, hA0, Nat.zero_mod, Nat.zero_div]
    refine ⟨(hx₄j pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hpA,
      (hx₄j pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hpB,
      (hx₄j beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hbeta,
      (hx₄j half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hhalf,
      h4one, h4zero, le_rfl, le_rfl,
      h3H.of_eqOn fun a _ ha => h4m a (by unfold blockEnd at ha; simp at ha; omega),
      by unfold blockEnd; simp, h4H, by unfold blockEnd; simp, by omega, fun a ha => ?_⟩
    rw [h4m a (by omega), h3m a (by omega), h2m, hx₁m]
  -- the loop
  obtain ⟨y, hloop, hI, hy0⟩ := loop_exec hw hpa hpaf hpb hpbf hB hfit' x₄ hInv
  obtain ⟨hypa, hypb, hybeta, hyhalf, -, -, -, hyfr, hyrH, hyrq, hyqH, hyqF, hyFb, hymem⟩ := hI
  rw [hy0, pow_zero, Nat.div_one] at hyrH hyrq hyqH hyqF
  rw [hy0, Nat.zero_mul, Nat.add_zero] at hyFb
  refine ⟨y, ?_, hyfr, hyrH, hyrq, hyqH, hyqF, by omega, hymem, hybeta, hyhalf, hypa, hypb⟩
  have ht1 : L * (bodyTime (digitLen w A) (digitLen w B) + 2) ≤
      n * (bodyTime (digitLen w A) (digitLen w B) + 2) := Nat.mul_le_mul_right _ hLn
  have ht2 : n * (bodyTime (digitLen w A) (digitLen w B) + 2 + 4) ≤
      n * (70 * (digitLen w A + digitLen w B) + 160) :=
    Nat.mul_le_mul_left n (by unfold bodyTime; omega)
  have ht3 : n * (bodyTime (digitLen w A) (digitLen w B) + 2 + 4) =
      n * (bodyTime (digitLen w A) (digitLen w B) + 2) + 4 * n := by ring
  unfold program
  exact (hrun₀.seq (hrun₁.seq (hrun₂.seq (hrun₃.seq (hrun₄.seq hloop))))).mono
    (by rw [h4idx]; unfold time NatBitLen.time; omega)

/-- **Division with remainder** on any injectively chosen registers; the registers outside the
bank are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 27 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {A B f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpa : Holds w x.mem (x.regs (g pa)) A) (hpaf : blockEnd w (x.regs (g pa)) A ≤ f)
    (hpb : Holds w x.mem (x.regs (g pb)) B) (hpbf : blockEnd w (x.regs (g pb)) B ≤ f)
    (hB : 0 < B) (hfit : Fits w (f + alloc (Nat.log 2 A + 1) (digitLen w A) (digitLen w B))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time (Nat.log 2 A + 1) (digitLen w A) (digitLen w B)) ∧
      f ≤ y.regs (g resr) ∧ Holds w y.mem (y.regs (g resr)) (A % B) ∧
      blockEnd w (y.regs (g resr)) (A % B) ≤ y.regs (g resq) ∧
      Holds w y.mem (y.regs (g resq)) (A / B) ∧
      blockEnd w (y.regs (g resq)) (A / B) ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (Nat.log 2 A + 1) (digitLen w A) (digitLen w B) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ i, (∀ j, g j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpa hpaf hpb hpbf hB hfit)
  exact ⟨y, hy, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hframe⟩

end NatDivMod

end SingleExponentialLIP.WordRAM
