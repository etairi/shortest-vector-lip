import SingleExponentialLIP.WordRAM.Bignum.Basic
import Mathlib.Data.Nat.Size

/-!
# Bit-level routines on multi-word natural numbers

Routines on the blocks of `SingleExponentialLIP.WordRAM.Holds` that work bit by bit, as binary
long division and the binary gcd will need: doubling, halving, testing a bit, storing one word as
a block, and the bit length. They are building blocks for the exact integer arithmetic that the
paper's cost analysis assumes (Lemma 1, Theorem 3); nothing in this file proves a statement of
the paper.

Every routine follows the conventions of `SingleExponentialLIP/WordRAM/Bignum/Basic.lean`. A
result block is written fresh at the frontier `f`, the result pointer holds `f`, the frontier
advances to the end of the block, and no cell below `f` changes. The only width hypotheses are
`2 ≤ w` and one `Fits` bound on the largest address, except for input words held in registers
(`NatTestBit`, `NatOfWord`) and the output of `NatBitLen`. Instruction counts are explicit linear
functions (`time`) of the digit count, except for `NatBitLen`, whose count is linear in the bit
length `Nat.log 2 A + 1`: its loop runs over the bits of the top digit.

## Main definitions

* `NatShl1.program`: `2 * A`, one pass over the digits propagating a carry bit.
* `NatShr1.program`: `A / 2`, one pass from the top digit down propagating a remainder bit.
* `NatTestBit.program`: bit `k` of `A`, read from digit `k / (w / 2)`.
* `NatOfWord.program`: a word as a block, by repeated division by the radix.
* `NatBitLen.program`: `Nat.log 2 A + 1`, and `0` for `A = 0`.

## Main results

* `NatShl1.exec`, `NatShr1.exec`, `NatOfWord.exec`: the fresh result block, the frontier and the
  frame below it, within `time` instructions and `alloc` cells.
* `NatTestBit.exec`, `NatBitLen.exec`: the answer in a register, with memory unchanged.
* `exec_rename` for each routine: the same on injectively renamed registers, with the registers
  outside the bank unchanged.
* `holds_iff`, `digitLen_le_iff`, `lt_digitLen_iff`: blocks and digit counts in terms of the
  quotients `N / β ^ i % β` and the powers of the radix, in which all proofs here are written;
  `digitLen_add_le`: a sum has at most one digit more than the larger summand.
* `digitLen_le_three`, `digitLen_le_two_of_even`, `digitLen_eq_three_of_odd`: a word has at most
  three digits, at most two for even `w`, and `2 ^ w - 1` has three for every odd `w ≥ 3`.

## Implementation notes

* `NatTestBit` and `NatBitLen` read the half width `w / 2` from a register `half`, as all
  routines read `radix w` from `beta`, so no routine reads the word size.
* `NatOfWord` loops over the digits: for odd `w` a word may need a third digit
  (`digitLen_eq_three_of_odd`), so writing only `v % β` and `v / β` would be wrong.
* `NatBitLen` needs its answer to fit a word (`hbits`). This does not follow from the addresses:
  the bit length is about `w / 2` times the digit count, which the addresses only bound by `2 ^ w`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Digits as quotients and remainders -/

/-- The `i`-th base-`radix w` digit of `N`, for every `i` (zero past the top digit). -/
theorem getD_digitsOf {w : ℕ} (hw : 2 ≤ w) (N i : ℕ) :
    (digitsOf w N).getD i 0 = N / radix w ^ i % radix w :=
  Nat.getD_digits N i (one_lt_radix hw)

/-- The digit count is at most `L` exactly when `N < radix w ^ L`. -/
theorem digitLen_le_iff {w : ℕ} (hw : 2 ≤ w) {N L : ℕ} : digitLen w N ≤ L ↔ N < radix w ^ L :=
  Nat.digits_length_le_iff (one_lt_radix hw) N

/-- The digit count exceeds `L` exactly when `radix w ^ L ≤ N`. -/
theorem lt_digitLen_iff {w : ℕ} (hw : 2 ≤ w) {N L : ℕ} : L < digitLen w N ↔ radix w ^ L ≤ N :=
  Nat.lt_digits_length_iff (one_lt_radix hw) N

/-- A number is below the radix to the power of its digit count. -/
theorem lt_radix_pow_digitLen {w : ℕ} (hw : 2 ≤ w) (N : ℕ) : N < radix w ^ digitLen w N :=
  (digitLen_le_iff hw).1 le_rfl

/-- The digit count is monotone. -/
theorem digitLen_mono {w N M : ℕ} (h : N ≤ M) : digitLen w N ≤ digitLen w M :=
  Nat.le_length_digits_le _ _ _ h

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

/-- **Blocks by quotients.** The block at `p` stores `N` exactly when its first cell holds the
digit count and the following cells hold the digits `N / β ^ i % β`. -/
theorem holds_iff {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p N : ℕ} :
    Holds w m p N ↔ m p = digitLen w N ∧
      ∀ i < digitLen w N, m (p + 1 + i) = N / radix w ^ i % radix w := by
  simp only [Holds, getD_digitsOf hw]

/-- Twice the radix fits a word. -/
theorem two_mul_radix_le {w : ℕ} (hw : 2 ≤ w) : 2 * radix w ≤ 2 ^ w := by
  have h1 := one_lt_radix hw
  have h2 := radix_sq_le w
  nlinarith

/-! ### Doubling -/

namespace NatShl1

/-- Pointer to the input block (preserved). -/
abbrev pa : Fin 13 := 0
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 13 := 1
/-- The frontier: the first free address. -/
abbrev frontier : Fin 13 := 2
/-- The result: the address of the new block. -/
abbrev res : Fin 13 := 3
/-- The digit count of the input. -/
abbrev len : Fin 13 := 4
/-- Loop index. -/
abbrev idx : Fin 13 := 5
/-- The address of the first input digit. -/
abbrev ab : Fin 13 := 6
/-- The address of the first result digit. -/
abbrev rb : Fin 13 := 7
/-- Address scratch. -/
abbrev addr : Fin 13 := 8
/-- Value scratch. -/
abbrev tmp : Fin 13 := 9
/-- Output digit. -/
abbrev dig : Fin 13 := 10
/-- The carry, `0` or `1`. -/
abbrev carry : Fin 13 := 11
/-- Constant one. -/
abbrev one : Fin 13 := 12

/-- One digit: `t := a_i + a_i + carry`, digit `t % β`, carry `t / β`. -/
def body : Code .standard 13 := ram[
  addr ← ab + idx; tmp ← *addr; tmp ← tmp + tmp; tmp ← tmp + carry; dig ← tmp % beta;
  carry ← tmp / beta; addr ← rb + idx; *addr ← dig; idx ← idx + one ]

/-- Double the number at `pa` into a fresh block at the frontier. -/
def program : Code .standard 13 := ram[
  one ← #1; len ← *pa; res ← frontier; ab ← pa + one; rb ← res + one; carry ← #0; idx ← #0;
  while idx < len do [ ⟪body⟫ ];
  addr ← rb + len; *addr ← carry; tmp ← len + carry; *res ← tmp; frontier ← rb + tmp ]

/-- The instruction bound, in the digit count `la` of the input. -/
def time (la : ℕ) : ℕ := 11 * la + 14

/-- The cells allocated, in the digit count `la` of the input. -/
def alloc (la : ℕ) : ℕ := la + 2

/-- One doubling step on quotients. -/
private theorem step_arith {β A j c : ℕ} (hβ : 0 < β)
    (hc : 2 * A / β ^ j = 2 * (A / β ^ j) + c) :
    (A / β ^ j % β + A / β ^ j % β + c) % β = 2 * A / β ^ j % β ∧
      2 * A / β ^ (j + 1) =
        2 * (A / β ^ (j + 1)) + (A / β ^ j % β + A / β ^ j % β + c) / β := by
  have hQ := Nat.mod_add_div (A / β ^ j) β
  have hdiv : ∀ M, M / β ^ (j + 1) = M / β ^ j / β := fun M => by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have key : 2 * A / β ^ j =
      (A / β ^ j % β + A / β ^ j % β + c) + β * (2 * (A / β ^ j / β)) := by
    have : β * (2 * (A / β ^ j / β)) = 2 * (β * (A / β ^ j / β)) := by ring
    omega
  constructor
  · rw [key, Nat.add_mul_mod_self_left]
  · rw [hdiv, key, Nat.add_mul_div_left _ _ hβ, hdiv]
    ring

/-- The digit count of the double. -/
private theorem len_arith {w A la c : ℕ} (hw : 2 ≤ w) (hla : digitLen w A = la)
    (hc : 2 * A / radix w ^ la = c) (hc1 : c ≤ 1) : digitLen w (2 * A) = la + c := by
  have hβ := one_lt_radix hw
  have hpos : 0 < radix w ^ la := Nat.pow_pos (by omega)
  have hA : A < radix w ^ la := hla ▸ lt_radix_pow_digitLen hw A
  rcases Nat.lt_or_ge c 1 with h0 | h1
  · have hc0 : c = 0 := by omega
    subst hc0
    have h2A : 2 * A < radix w ^ la := by
      have := (Nat.div_lt_iff_lt_mul hpos).1 (show 2 * A / radix w ^ la < 1 by omega)
      omega
    have hle : digitLen w (2 * A) ≤ la := (digitLen_le_iff hw).2 h2A
    have hge : la ≤ digitLen w (2 * A) := hla ▸ digitLen_mono (by omega)
    omega
  · have hc1' : c = 1 := by omega
    subst hc1'
    have hge : radix w ^ la ≤ 2 * A := by
      have := (Nat.le_div_iff_mul_le hpos).1 (show 1 ≤ 2 * A / radix w ^ la by omega)
      omega
    have hlt : 2 * A < radix w ^ (la + 1) := by
      rw [pow_succ]
      have : radix w ^ la * 2 ≤ radix w ^ la * radix w := Nat.mul_le_mul_left _ (by omega)
      omega
    have h1 := (lt_digitLen_iff hw).2 hge
    have h2 := (digitLen_le_iff hw).2 hlt
    omega

/-- The loop invariant after `j` digits: the registers are set up, the carry is the top part of
`2 * A / β ^ j`, the first `j` result digits are written, and no other cell has changed. -/
def Inv (w A p f la : ℕ) (m₀ : ℕ → ℕ) (j : ℕ) (y : Data 13) : Prop :=
  y.regs pa = p ∧ y.regs beta = radix w ∧ y.regs res = f ∧ y.regs len = la ∧
    y.regs ab = p + 1 ∧ y.regs rb = f + 1 ∧ y.regs one = 1 ∧ y.regs carry ≤ 1 ∧
    2 * A / radix w ^ j = 2 * (A / radix w ^ j) + y.regs carry ∧
    (∀ k < j, y.mem (f + 1 + k) = 2 * A / radix w ^ k % radix w) ∧
    (∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + j) → y.mem a = m₀ a)

private theorem step {w A p f la : ℕ} {m₀ : ℕ → ℕ} (hw : 2 ≤ w)
    (hfit : Fits w (f + (la + 2))) (hpf : p + 1 + la ≤ f)
    (hdig : ∀ k < la, m₀ (p + 1 + k) = A / radix w ^ k % radix w)
    (y : Data 13) (hy : Inv w A p f la m₀ (y.regs idx) y) (hlt : y.regs idx < la) :
    ∃ z, ExecWithin w body y z 9 ∧ Inv w A p f la m₀ (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨hyp, hyb, hyr, hyl, hyab, hyrb, hyo, hyc1, hyc, hym, hyf⟩ := hy
  have hβ := one_lt_radix hw
  have h2β := two_mul_radix_le hw
  obtain ⟨hs1, hs2⟩ := step_arith (A := A) (j := y.regs idx) (c := y.regs carry) (by omega) hyc
  obtain ⟨a, ha⟩ : ∃ a, A / radix w ^ y.regs idx % radix w = a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, y.regs carry = c := ⟨_, rfl⟩
  rw [ha, hc] at hs1 hs2
  rw [hc] at hyc1
  have halt : a < radix w := ha ▸ Nat.mod_lt _ (by omega)
  have hread : y.mem (p + 1 + y.regs idx) = a := by
    rw [hyf _ (by omega), hdig _ hlt, ha]
  have hmod : (a + a + c) % radix w < radix w := Nat.mod_lt _ (by omega)
  have hdiv : (a + a + c) / radix w ≤ 1 := by
    have : (a + a + c) / radix w < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    omega
  have hz := prefix_write_step (m₀ := m₀) (e := fun k => 2 * A / radix w ^ k % radix w) hym hyf rfl
  unfold body
  wram_exec [hyab, hyrb, hyo, hyb, hread, hc]
  simp only [Inv]
  wram_simp [hyp, hyb, hyr, hyl, hyab, hyrb, hyo, Data.write_mem, Data.set_mem, hs1]
  exact ⟨hdiv, hs2, hz.1, hz.2⟩

/-- **Doubling.** The program writes `2 * A` as a fresh block at the frontier, within
`time (digitLen w A)` instructions, using at most `alloc (digitLen w A)` cells, and changes no
cell below the frontier. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 13) {A f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : Holds w x.mem (x.regs pa) A) (hpaf : blockEnd w (x.regs pa) A ≤ f)
    (hfit : Fits w (f + alloc (digitLen w A))) :
    ∃ y, ExecWithin w program x y (time (digitLen w A)) ∧
      y.regs res = f ∧ Holds w y.mem f (2 * A) ∧
      blockEnd w f (2 * A) ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc (digitLen w A) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hp] at hpa hpaf ⊢
  obtain ⟨hpa0, hpa1⟩ := (holds_iff hw).1 hpa
  obtain ⟨la, hla⟩ : ∃ la, digitLen w A = la := ⟨_, rfl⟩
  rw [hla] at hpa0 hpa1
  unfold blockEnd at hpaf
  unfold alloc at hfit ⊢
  rw [hla] at hpaf hfit ⊢
  unfold time
  have hβ := one_lt_radix hw
  unfold program
  wram_exec [hbeta, hf, hp, hpa0]
  refine WP.name fun x₀ hx₀ => ?_
  have hi₀ : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w A p f la x.mem (x₀.regs idx) x₀ := by
    subst hx₀
    simp only [Inv]
    wram_simp [hbeta, hf, hp, hpa0]
    simp
  obtain ⟨y, hrun, hPy, hyidx⟩ := ExecWithin.loop_count (Inv w A p f la x.mem)
    (fun _ hy => hy.2.2.2.1) (step hw hfit hpaf hpa1) (by omega) hx₀P
  refine WP.of_execWithin hrun ?_
  obtain ⟨hyp, hyb, hyr, hyl, hyab, hyrb, hyo, hyc1, hyc, hym, hyf⟩ := hPy
  obtain ⟨c, hc⟩ : ∃ c, y.regs carry = c := ⟨_, rfl⟩
  wram_exec [hyp, hyb, hyr, hyl, hyab, hyrb, hyo, hc]
  have hc' : 2 * A / radix w ^ la = c := by
    have hA : A < radix w ^ la := hla ▸ lt_radix_pow_digitLen hw A
    rw [hyc, Nat.div_eq_of_lt hA, hc, Nat.mul_zero, Nat.zero_add]
  have hlen := len_arith hw hla hc' (hc ▸ hyc1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [hyr]
  · rw [holds_iff hw, hlen]
    simp only [Data.set_mem, Data.write_mem]
    refine ⟨by simp, fun k hk => ?_⟩
    rw [Function.update_of_ne (by omega)]
    by_cases hk' : k = la
    · subst hk'
      rw [Function.update_self, hc', Nat.mod_eq_of_lt (by omega)]
    · rw [Function.update_of_ne (by omega), hym k (by omega)]
  · wram_simp
    unfold blockEnd
    rw [hlen]
  · wram_simp
    omega
  · intro a ha
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hyf a (by omega)]
  · wram_simp [hyb]
  · wram_simp [hyp]

/-- **Doubling** on any injectively chosen registers; the registers outside the bank are
unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 13 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {A f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : Holds w x.mem (x.regs (g pa)) A) (hpaf : blockEnd w (x.regs (g pa)) A ≤ f)
    (hfit : Fits w (f + alloc (digitLen w A))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (digitLen w A)) ∧
      y.regs (g res) = f ∧ Holds w y.mem f (2 * A) ∧
      blockEnd w f (2 * A) ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (digitLen w A) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      ∀ i, (∀ j, g j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hpaf hfit)
  exact ⟨y, hy, h1, h2, h3, h4, h5, h6, h7, hframe⟩

end NatShl1

/-! ### Halving -/

namespace NatShr1

/-- Pointer to the input block (preserved). -/
abbrev pa : Fin 16 := 0
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 16 := 1
/-- The frontier: the first free address. -/
abbrev frontier : Fin 16 := 2
/-- The result: the address of the new block. -/
abbrev res : Fin 16 := 3
/-- The digit count of the input. -/
abbrev len : Fin 16 := 4
/-- Loop index, counting down. -/
abbrev idx : Fin 16 := 5
/-- The address of the first input digit. -/
abbrev ab : Fin 16 := 6
/-- The address of the first result digit. -/
abbrev rb : Fin 16 := 7
/-- Address scratch. -/
abbrev addr : Fin 16 := 8
/-- Value scratch. -/
abbrev tmp : Fin 16 := 9
/-- Second value scratch. -/
abbrev aux : Fin 16 := 10
/-- Output digit. -/
abbrev dig : Fin 16 := 11
/-- The remainder bit carried down. -/
abbrev rem : Fin 16 := 12
/-- Constant one. -/
abbrev one : Fin 16 := 13
/-- Constant two. -/
abbrev two : Fin 16 := 14
/-- Constant zero. -/
abbrev zero : Fin 16 := 15

/-- One digit, from the top: `t := rem * β + a_i`, digit `t / 2`, remainder `t % 2`. -/
def body : Code .standard 16 := ram[
  idx ← idx - one; addr ← ab + idx; tmp ← *addr; aux ← rem * beta; tmp ← aux + tmp;
  dig ← tmp / two; rem ← tmp % two; addr ← rb + idx; *addr ← dig ]

/-- Halve the number at `pa` into a fresh block at the frontier. The length cell first receives
`0`, so that the final test of the top digit reads `0` when the input is `0`; the length then
drops by one exactly when the top digit of the result is `0`. -/
def program : Code .standard 16 := ram[
  one ← #1; two ← #2; zero ← #0; len ← *pa; res ← frontier; *res ← zero; ab ← pa + one;
  rb ← res + one; rem ← #0; idx ← len;
  while zero < idx do [ ⟪body⟫ ];
  addr ← res + len; tmp ← *addr; aux ← one - tmp; tmp ← len - aux; *res ← tmp;
  frontier ← rb + tmp ]

/-- The instruction bound, in the digit count `la` of the input. -/
def time (la : ℕ) : ℕ := 11 * la + 18

/-- The cells allocated, in the digit count `la` of the input. -/
def alloc (la : ℕ) : ℕ := la + 1

/-- One halving step on quotients, from the top digit down. -/
private theorem step_arith {β A j : ℕ} (hβ : 0 < β) :
    (A / β ^ (j + 1) % 2 * β + A / β ^ j % β) / 2 = A / 2 / β ^ j % β ∧
      (A / β ^ (j + 1) % 2 * β + A / β ^ j % β) % 2 = A / β ^ j % 2 := by
  have hdiv : A / β ^ (j + 1) = A / β ^ j / β := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have hdiv2 : A / 2 / β ^ j = A / β ^ j / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [hdiv, hdiv2]
  generalize A / β ^ j = Q
  have hQ := Nat.mod_add_div Q β
  have hR := Nat.mod_add_div (Q / β) 2
  have hlt : Q % β < β := Nat.mod_lt _ hβ
  have hr : Q / β % 2 * β ≤ β := by
    have : Q / β % 2 ≤ 1 := by omega
    calc Q / β % 2 * β ≤ 1 * β := Nat.mul_le_mul_right _ this
      _ = β := Nat.one_mul _
  have e1 : β * (Q / β) = β * (Q / β % 2) + 2 * (β * (Q / β / 2)) := by
    conv_lhs => rw [← hR]
    ring
  have e2 : Q / β % 2 * β = β * (Q / β % 2) := Nat.mul_comm _ _
  have key : Q = (Q / β % 2 * β + Q % β) + 2 * (β * (Q / β / 2)) := by omega
  constructor
  · have h1 : Q / 2 = (Q / β % 2 * β + Q % β) / 2 + β * (Q / β / 2) := by omega
    have h2 : (Q / β % 2 * β + Q % β) / 2 < β := by omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · omega

/-- The digit count of the half: one less than that of `A` exactly when the top digit of the
half is `0` (with `top = 0` for `A = 0`). -/
private theorem len_arith {w A la top : ℕ} (hw : 2 ≤ w) (hla : digitLen w A = la)
    (htop : (la = 0 ∧ top = 0) ∨ (0 < la ∧ top = A / 2 / radix w ^ (la - 1) % radix w)) :
    digitLen w (A / 2) = la - (1 - top) := by
  have hβ := one_lt_radix hw
  have hA : A < radix w ^ la := hla ▸ lt_radix_pow_digitLen hw A
  rcases htop with ⟨rfl, rfl⟩ | ⟨hla0, rfl⟩
  · have : A = 0 := by simpa using hA
    subst this
    simp
  · have hpow : radix w ^ la = radix w * radix w ^ (la - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hlow : radix w ^ (la - 1) ≤ A := (lt_digitLen_iff hw).1 (by omega)
    have hpos : 0 < radix w ^ (la - 1) := Nat.pow_pos (by omega)
    have hhalf : A / 2 < radix w ^ la := by omega
    have htlt : A / 2 / radix w ^ (la - 1) < radix w :=
      (Nat.div_lt_iff_lt_mul hpos).2 (by rw [← hpow]; exact hhalf)
    rw [Nat.mod_eq_of_lt htlt]
    have hle : digitLen w (A / 2) ≤ la := (digitLen_le_iff hw).2 hhalf
    rcases Nat.eq_zero_or_pos (A / 2 / radix w ^ (la - 1)) with h0 | h1
    · rw [h0]
      have hlt : A / 2 < radix w ^ (la - 1) := by
        have := (Nat.div_lt_iff_lt_mul hpos).1 (show A / 2 / radix w ^ (la - 1) < 1 by omega)
        omega
      have hle' : digitLen w (A / 2) ≤ la - 1 := (digitLen_le_iff hw).2 hlt
      rcases Nat.lt_or_ge la 2 with h2 | h2
      · omega
      · have hpow' : radix w ^ (la - 1) = radix w * radix w ^ (la - 2) := by
          rw [← pow_succ']; congr 1; omega
        have h2le : 2 * radix w ^ (la - 2) ≤ radix w * radix w ^ (la - 2) :=
          Nat.mul_le_mul_right _ (by omega)
        have hge : radix w ^ (la - 2) ≤ A / 2 := by omega
        have := (lt_digitLen_iff hw).2 hge
        omega
    · have hge : radix w ^ (la - 1) ≤ A / 2 := by
        have := (Nat.le_div_iff_mul_le hpos).1 (show 1 ≤ A / 2 / radix w ^ (la - 1) by omega)
        omega
      have := (lt_digitLen_iff hw).2 hge
      omega

/-- The loop invariant with `i` digits left: the registers are set up, the remainder bit is
`A / β ^ i % 2`, the result digits from `i` on are written, the length cell holds `0`, and no
cell below the frontier has changed. -/
def Inv (w A p f la : ℕ) (m₀ : ℕ → ℕ) (y : Data 16) : Prop :=
  y.regs pa = p ∧ y.regs beta = radix w ∧ y.regs res = f ∧ y.regs len = la ∧
    y.regs ab = p + 1 ∧ y.regs rb = f + 1 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs zero = 0 ∧ y.regs idx ≤ la ∧ y.regs rem = A / radix w ^ y.regs idx % 2 ∧
    (∀ k, y.regs idx ≤ k → k < la → y.mem (f + 1 + k) = A / 2 / radix w ^ k % radix w) ∧
    y.mem f = 0 ∧ (∀ a < f, y.mem a = m₀ a)

private theorem step {w A p f la : ℕ} {m₀ : ℕ → ℕ} (hw : 2 ≤ w)
    (hfit : Fits w (f + (la + 1))) (hpf : p + 1 + la ≤ f)
    (hdig : ∀ k < la, m₀ (p + 1 + k) = A / radix w ^ k % radix w)
    (y : Data 16) (hy : Inv w A p f la m₀ y) (hc : (Cond.lt zero idx).Holds y) :
    ∃ z, ExecWithin w body y z 9 ∧ Inv w A p f la m₀ z ∧ z.regs idx < y.regs idx := by
  obtain ⟨hyp, hyb, hyr, hyl, hyab, hyrb, hyo, hyt, hyz, hyi, hyrem, hym, hy0, hyf⟩ := hy
  have hpos : 0 < y.regs idx := by simpa only [Cond.holds_lt, hyz] using hc
  obtain ⟨j, hj⟩ : ∃ j, y.regs idx = j + 1 := ⟨y.regs idx - 1, by omega⟩
  have hβ := one_lt_radix hw
  have h2β := two_mul_radix_le hw
  obtain ⟨hs1, hs2⟩ := step_arith (A := A) (j := j) (β := radix w) (by omega)
  obtain ⟨a, ha⟩ : ∃ a, A / radix w ^ j % radix w = a := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, A / radix w ^ (j + 1) % 2 = r := ⟨_, rfl⟩
  rw [ha, hr] at hs1 hs2
  have halt : a < radix w := ha ▸ Nat.mod_lt _ (by omega)
  have hr1 : r ≤ 1 := hr ▸ Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have hrβ : r * radix w ≤ radix w := by
    calc r * radix w ≤ 1 * radix w := Nat.mul_le_mul_right _ hr1
      _ = radix w := Nat.one_mul _
  have hread : y.mem (p + 1 + j) = a := by
    rw [hyf _ (by omega), hdig _ (by omega), ha]
  have hrem : y.regs rem = r := by rw [hyrem, hj, hr]
  unfold body
  wram_exec [hyab, hyrb, hyo, hyb, hyt, hj, hread, hrem, Nat.add_sub_cancel]
  simp only [Inv]
  wram_simp [hyp, hyb, hyr, hyl, hyab, hyrb, hyo, hyt, hyz, Data.write_mem, Data.set_mem]
  refine ⟨⟨by omega, hs2, fun k hk1 hk2 => ?_, ?_, fun b hb => ?_⟩, by omega⟩
  · by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self, hs1]
    · rw [Function.update_of_ne (by omega), hym k (by omega) hk2]
  · rw [Function.update_of_ne (by omega), hy0]
  · rw [Function.update_of_ne (by omega), hyf b hb]

/-- **Halving.** The program writes `A / 2` as a fresh block at the frontier, within
`time (digitLen w A)` instructions, using at most `alloc (digitLen w A)` cells, and changes no
cell below the frontier. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 16) {A f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : Holds w x.mem (x.regs pa) A) (hpaf : blockEnd w (x.regs pa) A ≤ f)
    (hfit : Fits w (f + alloc (digitLen w A))) :
    ∃ y, ExecWithin w program x y (time (digitLen w A)) ∧
      y.regs res = f ∧ Holds w y.mem f (A / 2) ∧
      blockEnd w f (A / 2) ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc (digitLen w A) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hp] at hpa hpaf ⊢
  obtain ⟨hpa0, hpa1⟩ := (holds_iff hw).1 hpa
  obtain ⟨la, hla⟩ : ∃ la, digitLen w A = la := ⟨_, rfl⟩
  rw [hla] at hpa0 hpa1
  unfold blockEnd at hpaf
  unfold alloc at hfit ⊢
  rw [hla] at hpaf hfit ⊢
  unfold time
  have hβ := one_lt_radix hw
  unfold program
  wram_exec [hbeta, hf, hp, hpa0]
  refine WP.name fun x₀ hx₀ => ?_
  have hi₀ : x₀.regs idx = la := by subst hx₀; wram_simp
  have hx₀I : Inv w A p f la x.mem x₀ := by
    subst hx₀
    simp only [Inv]
    wram_simp [hbeta, hf, hp, hpa0, Data.write_mem, Data.set_mem]
    have hA : A < radix w ^ la := hla ▸ lt_radix_pow_digitLen hw A
    refine ⟨le_rfl, by rw [Nat.div_eq_of_lt hA, Nat.zero_mod],
      fun k hk1 hk2 => absurd hk2 (by omega), Function.update_self ..,
      fun a ha => Function.update_of_ne (by omega) ..⟩
  obtain ⟨y, hrun, hIy, hcy⟩ := ExecWithin.loop_invariant (Inv w A p f la x.mem)
    (fun y => y.regs idx) (step hw hfit hpaf hpa1) hx₀I
  refine WP.of_execWithin hrun ?_
  obtain ⟨hyp, hyb, hyr, hyl, hyab, hyrb, hyo, hyt, hyz, hyi, hyrem, hym, hy0, hyf⟩ := hIy
  have hyi0 : y.regs idx = 0 := by simp only [Cond.holds_lt, hyz] at hcy; omega
  obtain ⟨top, htop_def⟩ : ∃ top,
      top = (if la = 0 then 0 else A / 2 / radix w ^ (la - 1) % radix w) := ⟨_, rfl⟩
  have htop' : (la = 0 ∧ top = 0) ∨ (0 < la ∧ top = A / 2 / radix w ^ (la - 1) % radix w) := by
    rcases Nat.eq_zero_or_pos la with h0 | h0
    · exact Or.inl ⟨h0, by rw [htop_def, ite_eq_left h0]⟩
    · exact Or.inr ⟨h0, by rw [htop_def, ite_eq_right (by omega)]⟩
  have htop : y.mem (f + la) = top := by
    rcases htop' with ⟨h0, ht⟩ | ⟨h0, ht⟩
    · rw [h0, Nat.add_zero, hy0, ht]
    · rw [show f + la = f + 1 + (la - 1) by omega, hym _ (by omega) (by omega), ht]
  have hlen := len_arith hw hla htop'
  wram_exec [hyr, hyl, hyo, hyrb, htop]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [hyr]
  · rw [holds_iff hw, hlen]
    simp only [Data.set_mem, Data.write_mem]
    refine ⟨Function.update_self .., fun k hk => ?_⟩
    rw [Function.update_of_ne (by omega), hym k (by omega) (by omega)]
  · wram_simp
    unfold blockEnd
    rw [hlen]
  · wram_simp
    omega
  · intro a ha
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), hyf a ha]
  · wram_simp [hyb]
  · wram_simp [hyp]

/-- **Halving** on any injectively chosen registers; the registers outside the bank are
unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {A f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : Holds w x.mem (x.regs (g pa)) A) (hpaf : blockEnd w (x.regs (g pa)) A ≤ f)
    (hfit : Fits w (f + alloc (digitLen w A))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (digitLen w A)) ∧
      y.regs (g res) = f ∧ Holds w y.mem f (A / 2) ∧
      blockEnd w f (A / 2) ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (digitLen w A) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      ∀ i, (∀ j, g j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hpaf hfit)
  exact ⟨y, hy, h1, h2, h3, h4, h5, h6, h7, hframe⟩

end NatShr1

/-! ### Testing a bit -/

namespace NatTestBit

/-- Pointer to the input block (preserved). -/
abbrev pa : Fin 11 := 0
/-- The half width `w / 2`, the number of bits per digit (preserved). -/
abbrev half : Fin 11 := 1
/-- The bit index `k` (preserved). -/
abbrev kk : Fin 11 := 2
/-- The answer: bit `k` of the input. -/
abbrev bit : Fin 11 := 3
/-- The digit index `k / (w / 2)`. -/
abbrev q : Fin 11 := 4
/-- The bit position `k % (w / 2)` inside the digit. -/
abbrev s : Fin 11 := 5
/-- The digit count of the input. -/
abbrev len : Fin 11 := 6
/-- Address scratch. -/
abbrev addr : Fin 11 := 7
/-- The digit holding the bit. -/
abbrev dig : Fin 11 := 8
/-- Constant one. -/
abbrev one : Fin 11 := 9
/-- Constant two. -/
abbrev two : Fin 11 := 10

/-- Bit `k` is bit `k % (w / 2)` of digit `k / (w / 2)`, and `0` past the top digit. -/
def program : Code .standard 11 := ram[
  one ← #1; two ← #2; q ← kk / half; s ← kk % half; len ← *pa;
  if q < len then [ addr ← pa + one; addr ← addr + q; dig ← *addr; dig ← dig >>> s;
    bit ← dig % two ] else [ bit ← #0 ] ]

/-- The instruction bound. -/
def time : ℕ := 11

/-- Bit `k` of `A` is bit `k % h` of its base-`2 ^ h` digit `k / h`. -/
theorem testBit_eq_testBit_digit {h : ℕ} (hh : 0 < h) (A k : ℕ) :
    A.testBit k = (A / (2 ^ h) ^ (k / h) % 2 ^ h).testBit (k % h) := by
  rw [Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow, Nat.mod_add_div]
  simp [Nat.mod_lt _ hh]

private theorem shiftRight_mod_two (d s : ℕ) : d >>> s % 2 = if d.testBit s then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (d / 2 ^ s) with h | h <;> simp [h]

/-- **Testing a bit.** With the half width `w / 2` in `half` and `k` in `kk`, the program sets
`bit` to `1` if bit `k` of the number `A` at `pa` is set and to `0` otherwise, within `time`
instructions, without changing memory. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 11) {A : ℕ}
    (hhalf : x.regs half = w / 2) (hk : Fits w (x.regs kk))
    (hpa : Holds w x.mem (x.regs pa) A) (hfit : Fits w (blockEnd w (x.regs pa) A)) :
    ∃ y, ExecWithin w program x y time ∧
      y.regs bit = (if A.testBit (x.regs kk) then 1 else 0) ∧ y.mem = x.mem ∧
      y.regs pa = x.regs pa ∧ y.regs half = x.regs half ∧ y.regs kk = x.regs kk := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨k, hkk⟩ : ∃ k, x.regs kk = k := ⟨_, rfl⟩
  rw [hp] at hpa hfit ⊢
  rw [hkk] at hk ⊢
  obtain ⟨hpa0, hpa1⟩ := (holds_iff hw).1 hpa
  obtain ⟨la, hla⟩ : ∃ la, digitLen w A = la := ⟨_, rfl⟩
  rw [hla] at hpa0 hpa1
  unfold blockEnd at hfit
  rw [hla] at hfit
  have hβ := one_lt_radix hw
  have hβfit := radix_fits hw
  have h2 : Fits w 2 := hβfit.of_le (by omega)
  have hh0 : 0 < w / 2 := by omega
  obtain ⟨d0, hd0⟩ : ∃ d0, A / radix w ^ (k / (w / 2)) % radix w = d0 := ⟨_, rfl⟩
  have hd0lt : d0 < radix w := hd0 ▸ Nat.mod_lt _ (by omega)
  have hread : k / (w / 2) < la → x.mem (p + 1 + k / (w / 2)) = d0 := fun h => by
    rw [hpa1 _ h, hd0]
  have hsh : Fits w (d0 >>> (k % (w / 2))) := by
    have : d0 >>> (k % (w / 2)) ≤ d0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
    exact hβfit.of_le (by omega)
  have hq : Fits w (k / (w / 2)) := hk.of_le (Nat.div_le_self _ _)
  have hs : Fits w (k % (w / 2)) := hk.of_le (Nat.mod_le _ _)
  unfold program time
  wram_exec [hhalf, hp, hkk, hpa0, hread]
  · wram_simp [hp, hkk]
    rw [shiftRight_mod_two, ← hd0, testBit_eq_testBit_digit hh0 A k]
    rfl
  · wram_simp [hp, hkk]
    have hA : A < radix w ^ la := hla ▸ lt_radix_pow_digitLen hw A
    have h1 : radix w ^ la ≤ radix w ^ (k / (w / 2)) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2' : radix w ^ (k / (w / 2)) ≤ 2 ^ k := by
      rw [radix, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le k (w / 2))
    have hlt : A < 2 ^ k := by omega
    simp [Nat.testBit_lt_two_pow hlt]

/-- **Testing a bit** on any injectively chosen registers; the registers outside the bank are
unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 11 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {A : ℕ} (hhalf : x.regs (g half) = w / 2) (hk : Fits w (x.regs (g kk)))
    (hpa : Holds w x.mem (x.regs (g pa)) A) (hfit : Fits w (blockEnd w (x.regs (g pa)) A)) :
    ∃ y, ExecWithin w (program.rename g) x y time ∧
      y.regs (g bit) = (if A.testBit (x.regs (g kk)) then 1 else 0) ∧ y.mem = x.mem ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g half) = x.regs (g half) ∧
      y.regs (g kk) = x.regs (g kk) ∧ ∀ i, (∀ j, g j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h1, h2, h3, h4, h5⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hhalf hk hpa hfit)
  exact ⟨y, hy, h1, h2, h3, h4, h5, hframe⟩

end NatTestBit

/-! ### A word as a block -/

/-- A word has at most three digits. -/
theorem digitLen_le_three {w v : ℕ} (hw : 2 ≤ w) (hv : Fits w v) : digitLen w v ≤ 3 := by
  rw [digitLen_le_iff hw]
  calc v < 2 ^ w := hv
    _ ≤ 2 ^ (w / 2 * 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = radix w ^ 3 := by rw [radix, ← pow_mul]

/-- For even `w`, a word has at most two digits. -/
theorem digitLen_le_two_of_even {w v : ℕ} (hw : 2 ≤ w) (heven : w % 2 = 0) (hv : Fits w v) :
    digitLen w v ≤ 2 := by
  rw [digitLen_le_iff hw]
  calc v < 2 ^ w := hv
    _ = radix w ^ 2 := by rw [radix, ← pow_mul]; congr 1; omega

/-- For odd `w ≥ 3`, the word `2 ^ w - 1` has three digits, so a word does not always fit in two
half-word digits. -/
theorem digitLen_eq_three_of_odd {w : ℕ} (hw : 3 ≤ w) (hodd : w % 2 = 1) :
    digitLen w (2 ^ w - 1) = 3 := by
  have hw2 : 2 ≤ w := by omega
  have hfit : Fits w (2 ^ w - 1) := by
    unfold Fits
    have := Nat.two_pow_pos w
    omega
  have hle := digitLen_le_three hw2 hfit
  have hgt : 2 < digitLen w (2 ^ w - 1) := by
    rw [lt_digitLen_iff hw2, radix, ← pow_mul]
    have h1 : 2 ^ (w / 2 * 2) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  omega

namespace NatOfWord

/-- The word `v` to store (preserved). -/
abbrev vv : Fin 10 := 0
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 10 := 1
/-- The frontier: the first free address. -/
abbrev frontier : Fin 10 := 2
/-- The result: the address of the new block. -/
abbrev res : Fin 10 := 3
/-- The remaining value `v / β ^ i`. -/
abbrev cur : Fin 10 := 4
/-- The number `i` of digits written. -/
abbrev cnt : Fin 10 := 5
/-- The address of the next digit. -/
abbrev addr : Fin 10 := 6
/-- Output digit. -/
abbrev dig : Fin 10 := 7
/-- Constant one. -/
abbrev one : Fin 10 := 8
/-- Constant zero. -/
abbrev zero : Fin 10 := 9

/-- Write the low digit of the remaining value and divide it by the radix. -/
def body : Code .standard 10 := ram[
  dig ← cur % beta; *addr ← dig; addr ← addr + one; cur ← cur / beta; cnt ← cnt + one ]

/-- Write the word in `vv` as a fresh block at the frontier: digits are written while the
remaining value is positive, so the block has no leading zeros. -/
def program : Code .standard 10 := ram[
  one ← #1; zero ← #0; cnt ← #0; cur ← vv; res ← frontier; addr ← res + one;
  while zero < cur do [ ⟪body⟫ ];
  *res ← cnt; frontier ← addr ]

/-- The instruction bound, in the digit count `ℓ ≤ 3` of the word. -/
def time (ℓ : ℕ) : ℕ := 7 * ℓ + 10

/-- The cells allocated, in the digit count `ℓ ≤ 3` of the word. -/
def alloc (ℓ : ℕ) : ℕ := ℓ + 1

/-- The loop invariant after `i` digits: the registers are set up, the remaining value is
`v / β ^ i`, the first `i` digits are written, and no other cell has changed. -/
def Inv (w v f ℓ : ℕ) (m₀ : ℕ → ℕ) (y : Data 10) : Prop :=
  y.regs vv = v ∧ y.regs beta = radix w ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs cnt ≤ ℓ ∧ y.regs addr = f + 1 + y.regs cnt ∧ y.regs cur = v / radix w ^ y.regs cnt ∧
    (∀ k < y.regs cnt, y.mem (f + 1 + k) = v / radix w ^ k % radix w) ∧
    (∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + y.regs cnt) → y.mem a = m₀ a)

private theorem step {w v f ℓ : ℕ} {m₀ : ℕ → ℕ} (hw : 2 ≤ w) (hℓ : digitLen w v = ℓ)
    (hv : Fits w v) (hfit : Fits w (f + (ℓ + 1)))
    (y : Data 10) (hy : Inv w v f ℓ m₀ y) (hc : (Cond.lt zero cur).Holds y) :
    ∃ z, ExecWithin w body y z 5 ∧ Inv w v f ℓ m₀ z ∧ ℓ - z.regs cnt < ℓ - y.regs cnt := by
  obtain ⟨hyv, hyb, hyr, hyo, hyz, hyc, hya, hycur, hym, hyf⟩ := hy
  have hβ := one_lt_radix hw
  have hpos : 0 < y.regs cur := by simpa only [Cond.holds_lt, hyz] using hc
  have hlt : y.regs cnt < ℓ := by
    rw [← hℓ, lt_digitLen_iff hw]
    have hpow : 0 < radix w ^ y.regs cnt := Nat.pow_pos (by omega)
    have := (Nat.le_div_iff_mul_le hpow).1 (show 1 ≤ v / radix w ^ y.regs cnt by omega)
    omega
  have hcv : v / radix w ^ y.regs cnt ≤ v := Nat.div_le_self _ _
  have hfm : Fits w (v / radix w ^ y.regs cnt % radix w) :=
    hv.of_le ((Nat.mod_le _ _).trans hcv)
  have hfd : Fits w (v / radix w ^ y.regs cnt / radix w) :=
    hv.of_le ((Nat.div_le_self _ _).trans hcv)
  have hz := prefix_write_step (m₀ := m₀) (e := fun k => v / radix w ^ k % radix w) hym hyf rfl
  unfold body
  wram_exec [hya, hyb, hyo, hycur]
  simp only [Inv]
  wram_simp [hyv, hyb, hyr, hyo, hyz, Data.write_mem, Data.set_mem]
  refine ⟨⟨by omega, by omega, by rw [pow_succ, Nat.div_div_eq_div_mul], hz.1, hz.2⟩, by omega⟩

/-- **A word as a block.** The program writes the word `v` held in `vv` as a fresh block at the
frontier, within `time (digitLen w v)` instructions (at most `31`, as `digitLen w v ≤ 3`), using
at most `alloc (digitLen w v)` cells, and changes no cell below the frontier. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 10) {f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hv : Fits w (x.regs vv))
    (hfit : Fits w (f + alloc (digitLen w (x.regs vv)))) :
    ∃ y, ExecWithin w program x y (time (digitLen w (x.regs vv))) ∧
      y.regs res = f ∧ Holds w y.mem f (x.regs vv) ∧
      blockEnd w f (x.regs vv) ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc (digitLen w (x.regs vv)) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs vv = x.regs vv := by
  obtain ⟨v, hvv⟩ : ∃ v, x.regs vv = v := ⟨_, rfl⟩
  rw [hvv] at hv hfit ⊢
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, digitLen w v = ℓ := ⟨_, rfl⟩
  unfold alloc at hfit ⊢
  rw [hℓ] at hfit ⊢
  unfold time
  have hβ := one_lt_radix hw
  unfold program
  wram_exec [hbeta, hf, hvv]
  refine WP.name fun x₀ hx₀ => ?_
  have hc₀ : x₀.regs cnt = 0 := by subst hx₀; wram_simp
  have hx₀I : Inv w v f ℓ x.mem x₀ := by
    subst hx₀
    simp only [Inv]
    wram_simp [hbeta, hf, hvv]
    simp
  obtain ⟨y, hrun, hIy, hcy⟩ := ExecWithin.loop_invariant (Inv w v f ℓ x.mem)
    (fun y => ℓ - y.regs cnt) (step hw hℓ hv hfit) hx₀I
  refine WP.of_execWithin hrun ?_
  obtain ⟨hyv, hyb, hyr, hyo, hyz, hyc, hya, hycur, hym, hyf⟩ := hIy
  have hyc' : y.regs cnt = ℓ := by
    have h0 : v / radix w ^ y.regs cnt = 0 := by
      simp only [Cond.holds_lt, hyz] at hcy; omega
    have hpow : 0 < radix w ^ y.regs cnt := Nat.pow_pos (by omega)
    have hlt : v < radix w ^ y.regs cnt := by
      have := (Nat.div_lt_iff_lt_mul hpow).1 (show v / radix w ^ y.regs cnt < 1 by omega)
      omega
    have := (digitLen_le_iff hw).2 hlt
    omega
  wram_exec [hyr, hya, hyc']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [hyr]
  · rw [holds_iff hw, hℓ]
    simp only [Data.set_mem, Data.write_mem]
    refine ⟨Function.update_self .., fun k hk => ?_⟩
    rw [Function.update_of_ne (by omega), hym k (by omega)]
  · wram_simp [hya, hyc']
    unfold blockEnd
    rw [hℓ]
  · wram_simp [hya, hyc']
    omega
  · intro a ha
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), hyf a (by omega)]
  · wram_simp [hyb]
  · wram_simp [hyv]

/-- **A word as a block** on any injectively chosen registers; the registers outside the bank
are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 10 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hv : Fits w (x.regs (g vv))) (hfit : Fits w (f + alloc (digitLen w (x.regs (g vv))))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (digitLen w (x.regs (g vv)))) ∧
      y.regs (g res) = f ∧ Holds w y.mem f (x.regs (g vv)) ∧
      blockEnd w f (x.regs (g vv)) ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (digitLen w (x.regs (g vv))) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g vv) = x.regs (g vv) ∧
      ∀ i, (∀ j, g j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hv hfit)
  exact ⟨y, hy, h1, h2, h3, h4, h5, h6, h7, hframe⟩

end NatOfWord

/-! ### Bit length -/

/-- The bit length is the binary logarithm plus one, for positive numbers. -/
theorem size_eq_log_add_one {n : ℕ} (hn : n ≠ 0) : n.size = Nat.log 2 n + 1 :=
  le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) n))
    (Nat.lt_size.2 (Nat.pow_log_le_self 2 hn))

/-- The bit length is `Nat.log 2 n + 1`, and `0` for `n = 0`. -/
theorem size_eq_ite (n : ℕ) : n.size = if n = 0 then 0 else Nat.log 2 n + 1 := by
  split_ifs with h
  · rw [h]; rfl
  · exact size_eq_log_add_one h

namespace NatBitLen

/-- Pointer to the input block (preserved). -/
abbrev pa : Fin 9 := 0
/-- The half width `w / 2`, the number of bits per digit (preserved). -/
abbrev half : Fin 9 := 1
/-- The answer: the bit length of the input. -/
abbrev out : Fin 9 := 2
/-- The digit count of the input. -/
abbrev len : Fin 9 := 3
/-- Address scratch. -/
abbrev addr : Fin 9 := 4
/-- The top digit, shifted right. -/
abbrev top : Fin 9 := 5
/-- The number of bits of the top digit counted so far. -/
abbrev nb : Fin 9 := 6
/-- Constant one. -/
abbrev one : Fin 9 := 7
/-- Constant zero. -/
abbrev zero : Fin 9 := 8

/-- Count one bit of the top digit. -/
def body : Code .standard 9 := ram[ top ← top >>> one; nb ← nb + one ]

/-- The bit length `(la - 1) * (w / 2) + size (top digit)`. The cell `pa + la` is the top digit
when `la > 0` and the length cell `0` when `la = 0`, so no case split is needed. The loop runs
over the bits of the top digit only, at most `Nat.log 2 A + 1` times. -/
def program : Code .standard 9 := ram[
  one ← #1; zero ← #0; len ← *pa; addr ← pa + len; top ← *addr; nb ← #0;
  while zero < top do [ ⟪body⟫ ];
  out ← len - one; out ← out * half; out ← out + nb ]

/-- The instruction bound, in the bit length `nbits = Nat.log 2 A + 1` of the input. -/
def time (nbits : ℕ) : ℕ := 4 * nbits + 11

/-- The bit length from the digit count and the top digit. -/
private theorem size_arith {w A la : ℕ} (hw : 2 ≤ w) (hla : digitLen w A = la) (hla0 : 0 < la) :
    (la - 1) * (w / 2) + (A / radix w ^ (la - 1)).size = A.size := by
  have hβ := one_lt_radix hw
  have hB2 : radix w ^ (la - 1) = 2 ^ ((la - 1) * (w / 2)) := by
    rw [radix, ← pow_mul, Nat.mul_comm]
  have hBpos : 0 < radix w ^ (la - 1) := Nat.pow_pos (by omega)
  have hlow : radix w ^ (la - 1) ≤ A := (lt_digitLen_iff hw).1 (by omega)
  have ht1 : 1 ≤ A / radix w ^ (la - 1) := (Nat.le_div_iff_mul_le hBpos).2 (by omega)
  have hspos : 0 < (A / radix w ^ (la - 1)).size := Nat.size_pos.2 (by omega)
  apply le_antisymm
  · have h1 : 2 ^ ((A / radix w ^ (la - 1)).size - 1) ≤ A / radix w ^ (la - 1) :=
      Nat.lt_size.1 (by omega)
    have h2 : 2 ^ ((la - 1) * (w / 2) + ((A / radix w ^ (la - 1)).size - 1)) ≤ A := by
      rw [pow_add, ← hB2]
      calc radix w ^ (la - 1) * 2 ^ ((A / radix w ^ (la - 1)).size - 1)
          ≤ radix w ^ (la - 1) * (A / radix w ^ (la - 1)) := Nat.mul_le_mul_left _ h1
        _ ≤ A := Nat.mul_div_le A _
    have := Nat.lt_size.2 h2
    omega
  · rw [Nat.size_le, pow_add, ← hB2]
    calc A < radix w ^ (la - 1) * (A / radix w ^ (la - 1) + 1) := Nat.lt_mul_div_succ A hBpos
      _ ≤ radix w ^ (la - 1) * 2 ^ (A / radix w ^ (la - 1)).size :=
        Nat.mul_le_mul_left _ (Nat.lt_size_self _)

/-- The loop invariant: the registers are set up, memory is unchanged, and `nb` bits of the top
digit `t₀` are counted, with `t₀ / 2 ^ nb` left. -/
def Inv (w p la t₀ : ℕ) (m₀ : ℕ → ℕ) (y : Data 9) : Prop :=
  y.regs pa = p ∧ y.regs half = w / 2 ∧ y.regs len = la ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.mem = m₀ ∧ y.regs nb ≤ t₀.size ∧ y.regs top = t₀ / 2 ^ y.regs nb

private theorem step {w p la t₀ : ℕ} {m₀ : ℕ → ℕ} (ht : Fits w t₀) (hs : Fits w t₀.size)
    (y : Data 9) (hy : Inv w p la t₀ m₀ y) (hc : (Cond.lt zero top).Holds y) :
    ∃ z, ExecWithin w body y z 2 ∧ Inv w p la t₀ m₀ z ∧
      t₀.size - z.regs nb < t₀.size - y.regs nb := by
  obtain ⟨hyp, hyh, hyl, hyo, hyz, hym, hyn, hyt⟩ := hy
  have hpos : 0 < t₀ / 2 ^ y.regs nb := by simpa only [Cond.holds_lt, hyz, hyt] using hc
  have hlt : y.regs nb < t₀.size := by
    rw [Nat.lt_size]
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).1 (show 1 ≤ t₀ / 2 ^ y.regs nb by omega)
    omega
  have hsh : (t₀ / 2 ^ y.regs nb) >>> 1 = t₀ / 2 ^ (y.regs nb + 1) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  have hfsh : Fits w (t₀ / 2 ^ (y.regs nb + 1)) := ht.of_le (Nat.div_le_self _ _)
  unfold body
  wram_exec [hyt, hyo, hsh]
  simp only [Inv]
  wram_simp [hyp, hyh, hyl, hyo, hyz, hym]
  exact ⟨by omega, by omega⟩

/-- **Bit length.** With the half width `w / 2` in `half`, the program sets `out` to
`Nat.log 2 A + 1` for the number `A > 0` at `pa`, and to `0` for `A = 0`, within
`time (Nat.log 2 A + 1)` instructions, without changing memory. The bit length must fit a word
(`hbits`): it is not bounded by the addresses, since a block of `la < 2 ^ w` digits has up to
`la * (w / 2)` bits. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 9) {A : ℕ} (hhalf : x.regs half = w / 2)
    (hpa : Holds w x.mem (x.regs pa) A) (hfit : Fits w (blockEnd w (x.regs pa) A))
    (hbits : Fits w (Nat.log 2 A + 1)) :
    ∃ y, ExecWithin w program x y (time (Nat.log 2 A + 1)) ∧
      y.regs out = (if A = 0 then 0 else Nat.log 2 A + 1) ∧ y.mem = x.mem ∧
      y.regs pa = x.regs pa ∧ y.regs half = x.regs half := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hp] at hpa hfit ⊢
  obtain ⟨hpa0, hpa1⟩ := (holds_iff hw).1 hpa
  obtain ⟨la, hla⟩ : ∃ la, digitLen w A = la := ⟨_, rfl⟩
  rw [hla] at hpa0 hpa1
  unfold blockEnd at hfit
  rw [hla] at hfit
  have hβ := one_lt_radix hw
  have hβfit := radix_fits hw
  have hA : A < radix w ^ la := hla ▸ lt_radix_pow_digitLen hw A
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, x.mem (p + la) = t₀ := ⟨_, rfl⟩
  have hcases : (la = 0 ∧ A = 0 ∧ t₀ = 0) ∨
      (0 < la ∧ A ≠ 0 ∧ t₀ = A / radix w ^ (la - 1) ∧ t₀ < radix w) := by
    rcases Nat.eq_zero_or_pos la with h0 | h0
    · refine Or.inl ⟨h0, ?_, ?_⟩
      · rw [h0, pow_zero] at hA
        omega
      · rw [← ht₀, h0, Nat.add_zero, hpa0, h0]
    · have hpos : 0 < radix w ^ (la - 1) := Nat.pow_pos (by omega)
      have hpow : radix w ^ la = radix w ^ (la - 1) * radix w := by
        rw [← pow_succ]; congr 1; omega
      have hlt : A / radix w ^ (la - 1) < radix w :=
        (Nat.div_lt_iff_lt_mul hpos).2 (by rw [Nat.mul_comm, ← hpow]; exact hA)
      have hlow := (lt_digitLen_iff hw).1 (show la - 1 < digitLen w A by omega)
      have ht : t₀ = A / radix w ^ (la - 1) := by
        rw [← ht₀, show p + la = p + 1 + (la - 1) by omega, hpa1 _ (by omega),
          Nat.mod_eq_of_lt hlt]
      exact Or.inr ⟨h0, by omega, ht, ht ▸ hlt⟩
  have hkey : (la - 1) * (w / 2) + t₀.size = A.size := by
    rcases hcases with ⟨h0, hA0, ht⟩ | ⟨h0, -, ht, -⟩
    · rw [h0, hA0, ht]
      simp
    · rw [ht]
      exact size_arith hw hla h0
  have hsizeA : A.size ≤ Nat.log 2 A + 1 := by
    rw [size_eq_ite]
    split_ifs <;> omega
  have ht₀fit : Fits w t₀ := by
    rcases hcases with ⟨-, -, ht⟩ | ⟨-, -, -, ht⟩
    · rw [ht]; exact fits_zero w
    · exact hβfit.of_le ht.le
  have hsfit : Fits w t₀.size := hbits.of_le (by omega)
  have hmulfit : Fits w ((la - 1) * (w / 2)) := hbits.of_le (by omega)
  have hsumfit : Fits w ((la - 1) * (w / 2) + t₀.size) := hbits.of_le (by omega)
  unfold program time
  wram_exec [hhalf, hp, hpa0, ht₀]
  refine WP.name fun x₀ hx₀ => ?_
  have hn₀ : x₀.regs nb = 0 := by subst hx₀; wram_simp
  have hx₀I : Inv w p la t₀ x.mem x₀ := by
    subst hx₀
    simp only [Inv]
    wram_simp [hhalf, hp, hpa0, ht₀]
    simp
  obtain ⟨y, hrun, hIy, hcy⟩ := ExecWithin.loop_invariant (Inv w p la t₀ x.mem)
    (fun y => t₀.size - y.regs nb) (step ht₀fit hsfit) hx₀I
  refine WP.of_execWithin hrun ?_
  obtain ⟨hyp, hyh, hyl, hyo, hyz, hym, hyn, hyt⟩ := hIy
  have hyn' : y.regs nb = t₀.size := by
    have h0 : t₀ / 2 ^ y.regs nb = 0 := by
      simp only [Cond.holds_lt, hyz, hyt] at hcy
      omega
    have hlt : t₀ < 2 ^ y.regs nb := by
      have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1
        (show t₀ / 2 ^ y.regs nb < 1 by omega)
      omega
    have := Nat.size_le.2 hlt
    omega
  wram_exec [hyl, hyo, hyh, hyn']
  refine ⟨?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hkey, size_eq_ite]
  · wram_simp [hym]
  · wram_simp [hyp]
  · wram_simp [hyh, hhalf]

/-- **Bit length** on any injectively chosen registers; the registers outside the bank are
unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 9 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {A : ℕ} (hhalf : x.regs (g half) = w / 2)
    (hpa : Holds w x.mem (x.regs (g pa)) A) (hfit : Fits w (blockEnd w (x.regs (g pa)) A))
    (hbits : Fits w (Nat.log 2 A + 1)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (Nat.log 2 A + 1)) ∧
      y.regs (g out) = (if A = 0 then 0 else Nat.log 2 A + 1) ∧ y.mem = x.mem ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g half) = x.regs (g half) ∧
      ∀ i, (∀ j, g j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h1, h2, h3, h4⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hhalf hpa hfit hbits)
  exact ⟨y, hy, h1, h2, h3, h4, hframe⟩

end NatBitLen

end SingleExponentialLIP.WordRAM
