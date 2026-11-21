import SingleExponentialLIP.WordRAM.Bignum.Basic
import SingleExponentialLIP.WordRAM.Bignum.Add
import Mathlib.Tactic.LinearCombination

/-!
# Schoolbook multiplication of multi-word natural numbers on the word RAM

This file is part of the word-RAM realization of the algorithm of Theorem 1 of the paper: the
bignum layer (`SingleExponentialLIP/WordRAM/Bignum/Basic.lean`) on which the arithmetic of the
algorithm runs. `NatMul.program` multiplies two numbers stored as canonical blocks (`Holds`) and
writes the product as a fresh canonical block at the frontier `f`: memory below `f` never changes,
the result block starts at `f`, and the frontier advances to `f + 1 + la + lb`, where `la` and `lb`
are the digit counts of the factors.

## Algorithm

If `la = 0` or `lb = 0`, the product is `0` and the program writes the block `[0]`. Otherwise it
clears the `la + lb` result digits `r₀, …, r_{la+lb-1}` at `f + 1` (fresh memory is not assumed to
be zero), and for each row `i < la` and column `j < lb` performs the multiply-add
`(r_{i+j}, c) := aᵢ bⱼ + r_{i+j} + c` with cslib-frontier's
`Cslib.WordRAM.Multiword.LimbUpdate.program`, run on renamed registers (`NatMul.limb`), storing
the final carry of row `i` in `r_{i+lb}`. The product of an `la`-digit and an `lb`-digit number
has `la + lb` or `la + lb - 1` digits, so a single test of the top digit gives the digit count
(`NatMul.holds_mul`).

## Correctness

After `i` rows the result digits have value `Aᵢ · B`, where `Aᵢ` is the value of the first `i`
digits of `A`, they are all digits, and those from index `i + lb` on are zero (`NatMul.RowInv`).
Within row `i`, after `j` columns with carry `c`, the result digits plus `c · β^{i+j}` have value
`Aᵢ · B + aᵢ · Bⱼ · β^i`, where `Bⱼ` is the value of the first `j` digits of `B`
(`NatMul.ColInv`). The block is then built with `Holds.of_digits` (`NatMul.holds_of_cells`).
The digit helpers `NatAdd.digitAt`, `NatAdd.sum_digitAt` and `NatAdd.ofDigits_map_range` of
`SingleExponentialLIP/WordRAM/Bignum/Add.lean` are reused.

## Main definitions

* `NatMul.program`: the multiplication routine, on 25 registers.
* `NatMul.time`, `NatMul.alloc`: its instruction bound `13 la lb + 17 (la + lb) + 26` and the
  `la + lb + 1` cells it allocates at the frontier.

## Main results

* `NatMul.exec`: the specification, in the shape of `docs/BIGNUM_BRIEF.md`.
* `NatMul.exec_rename`: the same on injectively renamed registers, with the register frame.
* `NatMul.holds_of_cells`, `NatMul.holds_mul`, `NatMul.digitLen_mul_le`: blocks built from
  memory cells, and digit counts of products.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace NatMul

/-! ### Digit sums -/

/-- `∑_{k < n} g k · β^k`, the value in base `β` of the digits `g 0, …, g (n - 1)`. -/
def digitSum (β : ℕ) (g : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, g k * β ^ k

/-- The empty digit sum is zero. -/
@[simp] theorem digitSum_zero (β : ℕ) (g : ℕ → ℕ) : digitSum β g 0 = 0 := by
  simp [digitSum]

/-- Adding a most significant digit. -/
theorem digitSum_succ (β : ℕ) (g : ℕ → ℕ) (n : ℕ) :
    digitSum β g (n + 1) = digitSum β g n + g n * β ^ n :=
  Finset.sum_range_succ _ _

/-- Zero digits have value zero. -/
theorem digitSum_eq_zero {β : ℕ} {g : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, g k = 0) :
    digitSum β g n = 0 :=
  Finset.sum_eq_zero fun k hk => by rw [h k (Finset.mem_range.mp hk), zero_mul]

/-- `n` digits below `β` have value below `β^n`. -/
theorem digitSum_lt {β : ℕ} {g : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, g k < β) :
    digitSum β g n < β ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun k hk => h k (by omega)
    have h2 := Nat.mul_le_mul_right (β ^ n) (show g n + 1 ≤ β from h n (by omega))
    rw [digitSum_succ, pow_succ]
    calc digitSum β g n + g n * β ^ n < β ^ n + g n * β ^ n := by omega
      _ = (g n + 1) * β ^ n := by ring
      _ ≤ β * β ^ n := h2
      _ = β ^ n * β := by ring

/-- Changing the digit at index `k < n` changes the digit sum accordingly. -/
theorem digitSum_update {β : ℕ} {m : ℕ → ℕ} {p n k : ℕ} (hk : k < n) (v : ℕ) :
    digitSum β (fun k' => Function.update m (p + k) v (p + k')) n + m (p + k) * β ^ k =
      digitSum β (fun k' => m (p + k')) n + v * β ^ k := by
  have hk' : k ∈ Finset.range n := Finset.mem_range.mpr hk
  have hrest : ∑ k' ∈ (Finset.range n).erase k, Function.update m (p + k) v (p + k') * β ^ k' =
      ∑ k' ∈ (Finset.range n).erase k, m (p + k') * β ^ k' :=
    Finset.sum_congr rfl fun k' hk'' => by
      rw [Function.update_of_ne (by have := Finset.ne_of_mem_erase hk''; omega)]
  have h1 := Finset.add_sum_erase (Finset.range n)
    (fun k' => Function.update m (p + k) v (p + k') * β ^ k') hk'
  have h2 := Finset.add_sum_erase (Finset.range n) (fun k' => m (p + k') * β ^ k') hk'
  rw [Function.update_self] at h1
  unfold digitSum
  rw [← h1, ← h2, hrest]
  ring

/-! ### Digit counts -/

/-- A positive number with `ℓ` digits is at least `β^{ℓ-1}`. -/
theorem radix_pow_le {w N : ℕ} (hw : 2 ≤ w) (hN : 0 < N) : radix w ^ (digitLen w N - 1) ≤ N := by
  rw [digitLen, digitsOf, Nat.length_digits _ _ (one_lt_radix hw) hN.ne', Nat.add_sub_cancel]
  exact Nat.pow_log_le_self _ hN.ne'

/-- Only `0` has no digits. -/
theorem eq_zero_of_digitLen_eq_zero {w N : ℕ} (hw : 2 ≤ w) (h : digitLen w N = 0) : N = 0 := by
  by_contra hN
  have := digitLen_pos hw (Nat.pos_of_ne_zero hN)
  omega

/-- A product has at most as many digits as its two factors together. -/
theorem digitLen_mul_le {w : ℕ} (hw : 2 ≤ w) (A B : ℕ) :
    digitLen w (A * B) ≤ digitLen w A + digitLen w B := by
  have hb := one_lt_radix hw
  unfold digitLen digitsOf
  rw [Nat.digits_length_le_iff hb, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_base_pow_length_digits hb)
    (Nat.lt_base_pow_length_digits hb)

/-! ### Blocks built from memory cells -/

/-- **Building a block from memory cells.** If the `len` cells after `f` hold digits and, when
`len ≠ 0`, the last of them is nonzero, then writing `len` at `f` makes the block at `f` store the
value of these digits. -/
theorem holds_of_cells {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {f len : ℕ}
    (hlt : ∀ k < len, m (f + 1 + k) < radix w) (hlast : len ≠ 0 → m (f + len) ≠ 0) :
    Holds w (Function.update m f len) f (digitSum (radix w) (fun k => m (f + 1 + k)) len) := by
  rw [digitSum, ← NatAdd.ofDigits_map_range]
  apply Holds.of_digits hw
  · intro d hd
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
    exact hlt k (List.mem_range.mp hk)
  · intro hne
    have hlen : len ≠ 0 := by
      rintro rfl
      exact hne (by simp)
    rw [List.getLast_map, List.getLast_range, show f + 1 + (len - 1) = f + len by omega]
    exact hlast hlen
  · rw [Function.update_self, List.length_map, List.length_range]
  · intro k hk
    rw [List.length_map, List.length_range] at hk
    rw [Function.update_of_ne (by omega), List.getD_eq_getElem _ _ (by simpa using hk),
      List.getElem_map, List.getElem_range]

/-- **The digit count of a product.** If the `la + lb` cells after `f` hold digits of value
`A * B`, where `A` and `B` have `la ≠ 0` and `lb ≠ 0` digits, then writing `la + lb - 1` or
`la + lb` at `f`, according to whether the top cell is zero, makes the block at `f` store `A * B`:
one test suffices, since `β^{la+lb-2} ≤ A * B`. -/
theorem holds_mul {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {f la lb A B len : ℕ}
    (hA : digitLen w A = la) (hB : digitLen w B = lb) (hla : la ≠ 0) (hlb : lb ≠ 0)
    (hlt : ∀ k < la + lb, m (f + 1 + k) < radix w)
    (hval : digitSum (radix w) (fun k => m (f + 1 + k)) (la + lb) = A * B)
    (hlen : (m (f + (la + lb)) = 0 ∧ len = la + lb - 1) ∨
      (m (f + (la + lb)) ≠ 0 ∧ len = la + lb)) :
    Holds w (Function.update m f len) f (A * B) := by
  have hA0 : 0 < A := Nat.pos_of_ne_zero fun h => hla (by rw [← hA, h, digitLen_zero])
  have hB0 : 0 < B := Nat.pos_of_ne_zero fun h => hlb (by rw [← hB, h, digitLen_zero])
  obtain ⟨n', hn'⟩ : ∃ n', la + lb = n' + 1 + 1 := ⟨la + lb - 2, by omega⟩
  rcases hlen with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
  · have e2 : m (f + 1 + (n' + 1)) = 0 := by
      rw [show f + 1 + (n' + 1) = f + (la + lb) by omega]
      exact h0
    have hsum : digitSum (radix w) (fun k => m (f + 1 + k)) (la + lb - 1) = A * B := by
      rw [← hval, hn', Nat.add_sub_cancel, digitSum_succ (n := n' + 1), e2, zero_mul, add_zero]
    have hlast : la + lb - 1 ≠ 0 → m (f + (la + lb - 1)) ≠ 0 := by
      intro _ hg
      have e1 : m (f + 1 + n') = 0 := by
        rw [show f + 1 + n' = f + (la + lb - 1) by omega]
        exact hg
      have hhigh : digitSum (radix w) (fun k => m (f + 1 + k)) (la + lb) < radix w ^ n' := by
        rw [hn', digitSum_succ, digitSum_succ, e1, e2]
        simp only [zero_mul, add_zero]
        exact digitSum_lt fun k hk => hlt k (by omega)
      have hlow : radix w ^ n' ≤ A * B := by
        have h := Nat.mul_le_mul (radix_pow_le hw hA0) (radix_pow_le hw hB0)
        rwa [← pow_add, hA, hB, show la - 1 + (lb - 1) = n' by omega] at h
      omega
    have h := holds_of_cells hw (m := m) (f := f) (len := la + lb - 1)
      (fun k hk => hlt k (by omega)) hlast
    rwa [hsum] at h
  · have h := holds_of_cells hw (m := m) (f := f) (len := la + lb) hlt (fun _ => h1)
    rwa [hval] at h

/-! ### The program -/

/-- Address of the block of the first factor `A` (preserved). -/
abbrev pa : Fin 25 := 0
/-- Address of the block of the second factor `B` (preserved). -/
abbrev pb : Fin 25 := 1
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 25 := 2
/-- The frontier: the first free address. -/
abbrev frontier : Fin 25 := 3
/-- The result: the address of the new block. -/
abbrev res : Fin 25 := 4
/-- The digit count `la` of `A`. -/
abbrev lenA : Fin 25 := 5
/-- The digit count `lb` of `B`. -/
abbrev lenB : Fin 25 := 6
/-- The number `la + lb` of result digits computed. -/
abbrev lenR : Fin 25 := 7
/-- Constant one. -/
abbrev one : Fin 25 := 8
/-- Constant zero. -/
abbrev zero : Fin 25 := 9
/-- The address `f + 1` of the first result digit. -/
abbrev dst : Fin 25 := 10
/-- The address of the first digit of `A`. -/
abbrev srcA : Fin 25 := 11
/-- The address of the first digit of `B`. -/
abbrev srcB : Fin 25 := 12
/-- The row index `i`, also the index of the clearing loop. -/
abbrev row : Fin 25 := 13
/-- The column index `j`. -/
abbrev col : Fin 25 := 14
/-- The address of the result digit `rᵢ`, where row `i` starts. -/
abbrev rowDst : Fin 25 := 15
/-- Address scratch. -/
abbrev addr : Fin 25 := 16
/-- The digit `aᵢ` of `A` (the limb update's `left`). -/
abbrev aDigit : Fin 25 := 17
/-- The digit `bⱼ` of `B` (the limb update's `right`). -/
abbrev bDigit : Fin 25 := 18
/-- The result digit `r_{i+j}` before the update (the limb update's `addend`). -/
abbrev rDigit : Fin 25 := 19
/-- The carry. -/
abbrev carry : Fin 25 := 20
/-- Workspace of the limb update. -/
abbrev total : Fin 25 := 21
/-- The updated result digit. -/
abbrev digit : Fin 25 := 22
/-- The top computed digit `r_{la+lb-1}`. -/
abbrev top : Fin 25 := 23
/-- The digit count of the product. -/
abbrev len : Fin 25 := 24

/-- The registers of `LimbUpdate.program`, in its order `left`, `right`, `addend`, `carry`,
`base`, `total`, `digit`. -/
def limbBank : Fin 7 → Fin 25 := ![aDigit, bDigit, rDigit, carry, beta, total, digit]

/-- The limb registers are distinct. -/
theorem limbBank_injective : limbBank.Injective := by decide

/-- One schoolbook multiply-add `(digit, carry) := aᵢ bⱼ + r_{i+j} + carry`: cslib-frontier's
`LimbUpdate.program` on the registers `limbBank`. -/
def limb : Code .standard 25 := LimbUpdate.program.rename limbBank

/-- Clear one result digit. -/
def clearBody : Code .standard 25 := ram[ addr ← dst + row; *addr ← zero; row ← row + one ]

/-- Column `j` of row `i`: update the result digit `r_{i+j}` and the carry. -/
def colBody : Code .standard 25 := ram[
  addr ← srcB + col; bDigit ← *addr; addr ← rowDst + col; rDigit ← *addr; ⟪limb⟫;
  *addr ← digit; col ← col + one ]

/-- Row `i`: add `aᵢ · B · β^i` into the result digits, storing the final carry in `r_{i+lb}`. -/
def rowBody : Code .standard 25 := ram[
  addr ← srcA + row; aDigit ← *addr; rowDst ← dst + row; carry ← #0; col ← #0;
  while col < lenB do [ ⟪colBody⟫ ];
  addr ← rowDst + lenB; *addr ← carry; row ← row + one ]

/-- The product of two nonzero numbers: clear the `la + lb` result digits, add the `la` rows, and
write the digit count, `la + lb - 1` if the top digit is zero and `la + lb` otherwise. -/
def core : Code .standard 25 := ram[
  srcA ← pa + one; srcB ← pb + one;
  row ← #0; while row < lenR do [ ⟪clearBody⟫ ];
  row ← #0; while row < lenA do [ ⟪rowBody⟫ ];
  addr ← res + lenR; top ← *addr;
  if top = zero then [ len ← lenR - one ] else [ len ← lenR ];
  *res ← len ]

/-- **Multiplication.** Write `A * B` as a fresh block at the frontier, for the blocks of `A` at
`pa` and of `B` at `pb`, and advance the frontier past the `la + lb` digit cells. -/
def program : Code .standard 25 := ram[
  one ← #1; zero ← #0; lenA ← *pa; lenB ← *pb; res ← frontier; dst ← res + one;
  lenR ← lenA + lenB;
  if lenA = zero then [ *res ← zero ] else [
    if lenB = zero then [ *res ← zero ] else [ ⟪core⟫ ] ];
  frontier ← dst + lenR ]

/-- The instruction bound of `program` for factors of `la` and `lb` digits. -/
def time (la lb : ℕ) : ℕ := 13 * la * lb + 17 * (la + lb) + 26

/-- The cells `program` allocates at the frontier: the length cell and `la + lb` digit cells. -/
def alloc (la lb : ℕ) : ℕ := la + lb + 1

/-! ### Invariants -/

/-- The memory during the computation, relative to the initial memory `m₀`: it agrees with `m₀`
below the frontier `f`, the `n` cells after `f` hold digits, and those from index `z` on are
zero. -/
structure MemInv (w : ℕ) (m₀ m : ℕ → ℕ) (f n z : ℕ) : Prop where
  /-- Below the frontier the memory is unchanged. -/
  frame : ∀ a < f, m a = m₀ a
  /-- The result cells hold digits. -/
  digit_lt : ∀ k < n, m (f + 1 + k) < radix w
  /-- The result cells from index `z` on are zero. -/
  zero_of_le : ∀ k, z ≤ k → k < n → m (f + 1 + k) = 0

/-- Writing a digit at index `k < z'` keeps the memory invariant, with zeros from `z' ≥ z` on. -/
theorem MemInv.update {w : ℕ} {m₀ m : ℕ → ℕ} {f n z z' k v : ℕ} (h : MemInv w m₀ m f n z)
    (hk : k < n) (hv : v < radix w) (hkz : k < z') (hzz : z ≤ z') :
    MemInv w m₀ (Function.update m (f + 1 + k) v) f n z' where
  frame a ha := by
    rw [Function.update_of_ne (by omega)]
    exact h.frame a ha
  digit_lt k' hk' := by
    by_cases hkk : k' = k
    · subst hkk
      rw [Function.update_self]
      exact hv
    · rw [Function.update_of_ne (by omega)]
      exact h.digit_lt k' hk'
  zero_of_le k' hk' hk'n := by
    rw [Function.update_of_ne (by omega)]
    exact h.zero_of_le k' (by omega) hk'n

/-- The value `∑_{k < n} m (f + 1 + k) · β^k` of the `n` cells after `f`. -/
def cellVal (w : ℕ) (m : ℕ → ℕ) (f n : ℕ) : ℕ := digitSum (radix w) (fun k => m (f + 1 + k)) n

/-- Changing the cell `f + 1 + k`, for `k < n`, changes `cellVal` accordingly. -/
theorem cellVal_update {w : ℕ} {m : ℕ → ℕ} {f n k : ℕ} (hk : k < n) (v : ℕ) :
    cellVal w (Function.update m (f + 1 + k) v) f n + m (f + 1 + k) * radix w ^ k =
      cellVal w m f n + v * radix w ^ k :=
  digitSum_update hk v

/-- The state in row `i` after `j` columns, for `n` result digits, `B` with `lb` digits `bd` at
`q + 1`, and `S = Aᵢ · B` the value before the row: the registers of the row, a carry `c` below
the radix, the memory invariant, and the value equation `r + c · β^{i+j} = S + aᵢ · Bⱼ · β^i`. -/
structure ColInv (w f n lb q i ai S : ℕ) (m₀ bd : ℕ → ℕ) (j : ℕ) (y : Data 25) : Prop where
  /-- The address of the first digit of `B`. -/
  hsrcB : y.regs srcB = q + 1
  /-- The address of the result digit `rᵢ`. -/
  hrowDst : y.regs rowDst = f + 1 + i
  /-- The digit count of `B`, the bound of the column loop. -/
  hlenB : y.regs lenB = lb
  /-- Constant one. -/
  hone : y.regs one = 1
  /-- The radix. -/
  hbeta : y.regs beta = radix w
  /-- The digit `aᵢ`. -/
  haDigit : y.regs aDigit = ai
  /-- The carry is a digit. -/
  hcarry : y.regs carry < radix w
  /-- The memory invariant, with zeros from `r_{i+lb}` on. -/
  hmem : MemInv w m₀ y.mem f n (i + lb)
  /-- The value equation of the row. -/
  hval : cellVal w y.mem f n + y.regs carry * radix w ^ (i + j) =
    S + ai * digitSum (radix w) bd j * radix w ^ i

/-- The state after `i` rows, for `n` result digits, `A` with `la` digits `ad` at `p + 1` and `B`
with `lb` digits at `q + 1`: the registers of the loop, the memory invariant, and the value
`Aᵢ · B` of the result digits. -/
structure RowInv (w f n la lb p q B : ℕ) (m₀ ad : ℕ → ℕ) (i : ℕ) (y : Data 25) : Prop where
  /-- The address of the first digit of `A`. -/
  hsrcA : y.regs srcA = p + 1
  /-- The address of the first digit of `B`. -/
  hsrcB : y.regs srcB = q + 1
  /-- The address of the first result digit. -/
  hdst : y.regs dst = f + 1
  /-- The digit count of `A`, the bound of the row loop. -/
  hlenA : y.regs lenA = la
  /-- The digit count of `B`. -/
  hlenB : y.regs lenB = lb
  /-- Constant one. -/
  hone : y.regs one = 1
  /-- The radix. -/
  hbeta : y.regs beta = radix w
  /-- The memory invariant, with zeros from `r_{i+lb}` on. -/
  hmem : MemInv w m₀ y.mem f n (i + lb)
  /-- The result digits have value `Aᵢ · B`. -/
  hval : cellVal w y.mem f n = digitSum (radix w) ad i * B

/-! ### Loop bodies -/

/-- One iteration of the clearing loop: the cleared prefix of the `n` result cells grows by one. -/
private theorem clear_step {w f n : ℕ} {m₀ : ℕ → ℕ} (hfit : Fits w (f + 1 + n)) (y : Data 25)
    (hy : y.regs dst = f + 1 ∧ y.regs lenR = n ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
      ∀ a, y.mem a = if f + 1 ≤ a ∧ a < f + 1 + y.regs row then 0 else m₀ a)
    (hc : y.regs row < n) :
    ∃ z, ExecWithin w clearBody y z 3 ∧
      (z.regs dst = f + 1 ∧ z.regs lenR = n ∧ z.regs one = 1 ∧ z.regs zero = 0 ∧
        ∀ a, z.mem a = if f + 1 ≤ a ∧ a < f + 1 + (y.regs row + 1) then 0 else m₀ a) ∧
      z.regs row = y.regs row + 1 := by
  obtain ⟨hyd, hyr, hyo, hyz, hym⟩ := hy
  unfold clearBody
  wram_exec [hyd, hyr, hyo, hyz]
  wram_simp [hyd, hyr, hyo, hyz, Data.write_mem, Data.set_mem]
  intro a
  rw [Function.update_apply, hym]
  split_ifs <;> first | rfl | omega

/-- One column: the multiply-add of `aᵢ bⱼ` into `r_{i+j}` keeps the row invariant. -/
private theorem col_step {w f n lb q i ai S : ℕ} {m₀ bd : ℕ → ℕ}
    (hqf : q + 1 + lb ≤ f) (hfit : Fits w (f + 1 + n)) (hin : i + lb ≤ n)
    (hB : ∀ k < lb, m₀ (q + 1 + k) = bd k) (hbd : ∀ k, bd k < radix w) (hai : ai < radix w)
    (y : Data 25) (hy : ColInv w f n lb q i ai S m₀ bd (y.regs col) y) (hc : y.regs col < lb) :
    ∃ z, ExecWithin w colBody y z 11 ∧ ColInv w f n lb q i ai S m₀ bd (y.regs col + 1) z ∧
      z.regs col = y.regs col + 1 := by
  obtain ⟨hyB, hyR, hyl, hyo, hyβ, hya, hyc, hym, hyv⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, y.regs col = j := ⟨_, rfl⟩
  rw [hj] at hyv hc ⊢
  obtain ⟨c, hc'⟩ : ∃ c, y.regs carry = c := ⟨_, rfl⟩
  rw [hc'] at hyv hyc
  have hbj : y.mem (q + 1 + j) = bd j := (hym.frame _ (by omega)).trans (hB j hc)
  have hd : y.mem (f + 1 + i + j) < radix w := by
    rw [Nat.add_assoc (f + 1) i j]
    exact hym.digit_lt (i + j) (by omega)
  unfold colBody
  wram_exec [hyB, hyR, hj, hbj]
  refine WP.name fun y₁ hy₁ => ?_
  have hβ₁ : y₁.regs beta = radix w := by subst hy₁; wram_simp [hyβ]
  have ha₁ : y₁.regs aDigit = ai := by subst hy₁; wram_simp [hya]
  have hb₁ : y₁.regs bDigit = bd j := by subst hy₁; wram_simp
  have hd₁ : y₁.regs rDigit = y.mem (f + 1 + i + j) := by subst hy₁; wram_simp
  have hc₁ : y₁.regs carry = c := by subst hy₁; wram_simp [hc']
  have hm₁ : y₁.mem = y.mem := by subst hy₁; rfl
  obtain ⟨z, hz, ⟨hzd, hzc, hzeq, hzm, hzl, -, -, hzb⟩, hzf⟩ :=
    ExecWithin.rename_post limbBank_injective
      (LimbUpdate.exec (w := w) (y₁.comap limbBank) hβ₁
        (show y₁.regs aDigit < radix w by rw [ha₁]; exact hai)
        (show y₁.regs bDigit < radix w by rw [hb₁]; exact hbd j)
        (show y₁.regs rDigit < radix w by rw [hd₁]; exact hd)
        (show y₁.regs carry < radix w by rw [hc₁]; exact hyc))
  have hzaddr : z.regs addr = f + 1 + i + j :=
    (hzf addr (by decide)).trans (by subst hy₁; wram_simp)
  have hzcol : z.regs col = j := (hzf col (by decide)).trans (by subst hy₁; wram_simp [hj])
  have hzo : z.regs one = 1 := (hzf one (by decide)).trans (by subst hy₁; wram_simp [hyo])
  have hzB : z.regs srcB = q + 1 :=
    (hzf srcB (by decide)).trans (by subst hy₁; wram_simp [hyB])
  have hzR : z.regs rowDst = f + 1 + i :=
    (hzf rowDst (by decide)).trans (by subst hy₁; wram_simp [hyR])
  have hzl' : z.regs lenB = lb := (hzf lenB (by decide)).trans (by subst hy₁; wram_simp [hyl])
  have hzβ : z.regs beta = radix w := hzb.trans hβ₁
  have hza : z.regs aDigit = ai := hzl.trans ha₁
  have hzmem : z.mem = y.mem := hzm.trans hm₁
  have hzd' : z.regs digit < radix w := hzd
  have hzc' : z.regs carry < radix w := hzc
  have hzeq' : ai * bd j + y.mem (f + 1 + (i + j)) + c =
      z.regs digit + radix w * z.regs carry := by
    rw [← Nat.add_assoc (f + 1) i j, ← ha₁, ← hb₁, ← hd₁, ← hc₁]
    exact hzeq
  refine WP.of_execWithin hz ?_
  wram_exec [hzaddr, hzcol, hzo]
  have hupd := cellVal_update (w := w) (m := y.mem) (f := f) (n := n) (k := i + j) (by omega)
    (z.regs digit)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · wram_simp [hzB]
  · wram_simp [hzR]
  · wram_simp [hzl']
  · wram_simp [hzo]
  · wram_simp [hzβ]
  · wram_simp [hza]
  · wram_simp
    exact hzc'
  · wram_simp
    rw [hzmem, Nat.add_assoc (f + 1) i j]
    exact hym.update (by omega) hzd' (by omega) le_rfl
  · wram_simp
    rw [hzmem, Nat.add_assoc (f + 1) i j, digitSum_succ]
    linear_combination hupd + hyv - radix w ^ (i + j) * hzeq'
  · wram_simp

/-- One row: adding `aᵢ · B · β^i` turns the invariant for `Aᵢ · B` into the one for
`Aᵢ₊₁ · B`. -/
private theorem row_step {w f n la lb p q B : ℕ} {m₀ ad bd : ℕ → ℕ} (hw : 2 ≤ w)
    (hpf : p + 1 + la ≤ f) (hqf : q + 1 + lb ≤ f) (hfit : Fits w (f + 1 + n))
    (hn : n = la + lb) (hA : ∀ k < la, m₀ (p + 1 + k) = ad k)
    (hB : ∀ k < lb, m₀ (q + 1 + k) = bd k) (had : ∀ k, ad k < radix w)
    (hbd : ∀ k, bd k < radix w) (hBv : digitSum (radix w) bd lb = B)
    (y : Data 25) (hy : RowInv w f n la lb p q B m₀ ad (y.regs row) y) (hc : y.regs row < la) :
    ∃ z, ExecWithin w rowBody y z (13 * lb + 10) ∧
      RowInv w f n la lb p q B m₀ ad (y.regs row + 1) z ∧ z.regs row = y.regs row + 1 := by
  obtain ⟨hyA, hyB, hyd, hyla, hylb, hyo, hyβ, hym, hyv⟩ := hy
  obtain ⟨i, hi⟩ : ∃ i, y.regs row = i := ⟨_, rfl⟩
  rw [hi] at hym hyv hc ⊢
  have hai : y.mem (p + 1 + i) = ad i := (hym.frame _ (by omega)).trans (hA i hc)
  unfold rowBody
  wram_exec [hyA, hi, hai, hyd]
  refine WP.name fun y₁ hy₁ => ?_
  have hcol₁ : y₁.regs col = 0 := by subst hy₁; wram_simp
  have hP₁ : ColInv w f n lb q i (ad i) (digitSum (radix w) ad i * B) m₀ bd (y₁.regs col) y₁ := by
    subst hy₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hyB]
    · wram_simp
    · wram_simp [hylb]
    · wram_simp [hyo]
    · wram_simp [hyβ]
    · wram_simp
    · wram_simp
      exact Nat.zero_lt_of_lt (one_lt_radix hw)
    · wram_simp
      exact hym
    · wram_simp
      simp only [digitSum_zero, zero_mul, mul_zero, add_zero]
      exact hyv
  obtain ⟨y₂, hrun₂, hP₂, -⟩ := ExecWithin.loop_count
    (ColInv w f n lb q i (ad i) (digitSum (radix w) ad i * B) m₀ bd)
    (fun _ h => h.hlenB) (col_step hqf hfit (by omega) hB hbd (had i)) (by omega) hP₁
  have hA₂ : y₂.regs srcA = p + 1 :=
    (hrun₂.regs_eq (by decide)).trans (by subst hy₁; wram_simp [hyA])
  have hd₂ : y₂.regs dst = f + 1 :=
    (hrun₂.regs_eq (by decide)).trans (by subst hy₁; wram_simp [hyd])
  have hla₂ : y₂.regs lenA = la :=
    (hrun₂.regs_eq (by decide)).trans (by subst hy₁; wram_simp [hyla])
  have hrow₂ : y₂.regs row = i :=
    (hrun₂.regs_eq (by decide)).trans (by subst hy₁; wram_simp [hi])
  obtain ⟨hB₂, hR₂, hl₂, ho₂, hβ₂, -, hc₂, hm₂, hv₂⟩ := hP₂
  refine WP.of_execWithin hrun₂ ?_
  wram_exec [hR₂, hl₂, hrow₂, ho₂]
  have hz0 : y₂.mem (f + 1 + (i + lb)) = 0 := hm₂.zero_of_le (i + lb) le_rfl (by omega)
  have hupd := cellVal_update (w := w) (m := y₂.mem) (f := f) (n := n) (k := i + lb) (by omega)
    (y₂.regs carry)
  rw [hz0, zero_mul, add_zero] at hupd
  rw [hBv] at hv₂
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · wram_simp [hA₂]
  · wram_simp [hB₂]
  · wram_simp [hd₂]
  · wram_simp [hla₂]
  · wram_simp [hl₂]
  · wram_simp [ho₂]
  · wram_simp [hβ₂]
  · wram_simp
    rw [Nat.add_assoc (f + 1) i lb]
    exact hm₂.update (by omega) hc₂ (by omega) (by omega)
  · wram_simp
    rw [Nat.add_assoc (f + 1) i lb, hupd, digitSum_succ]
    linear_combination hv₂
  · wram_simp

/-! ### The product of nonzero numbers -/

/-- The product of two nonzero numbers, from the state after the setup of `program`. -/
private theorem core_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 25) {A B f p q la lb : ℕ}
    (hpa : x.regs pa = p) (hpb : x.regs pb = q) (hone : x.regs one = 1)
    (hzero : x.regs zero = 0) (hres : x.regs res = f) (hdst : x.regs dst = f + 1)
    (hlA : x.regs lenA = la) (hlB : x.regs lenB = lb) (hlR : x.regs lenR = la + lb)
    (hβ : x.regs beta = radix w)
    (hA : Holds w x.mem p A) (hla : digitLen w A = la) (hpf : p + 1 + la ≤ f)
    (hB : Holds w x.mem q B) (hlb : digitLen w B = lb) (hqf : q + 1 + lb ≤ f)
    (hla0 : la ≠ 0) (hlb0 : lb ≠ 0) (hfit : Fits w (f + 1 + (la + lb))) :
    ∃ y, ExecWithin w core x y (13 * la * lb + 17 * la + 5 * lb + 14) ∧
      Holds w y.mem f (A * B) ∧ ∀ a < f, y.mem a = x.mem a := by
  have hAd : ∀ k < la, x.mem (p + 1 + k) = NatAdd.digitAt w A k :=
    fun k hk => hA.2 k (by omega)
  have hBd : ∀ k < lb, x.mem (q + 1 + k) = NatAdd.digitAt w B k :=
    fun k hk => hB.2 k (by omega)
  have hAv : digitSum (radix w) (NatAdd.digitAt w A) la = A := NatAdd.sum_digitAt hla.le
  have hBv : digitSum (radix w) (NatAdd.digitAt w B) lb = B := NatAdd.sum_digitAt hlb.le
  unfold core
  wram_exec [hpa, hpb, hone]
  refine WP.name fun x₀ hx₀ => ?_
  have hrow₀ : x₀.regs row = 0 := by subst hx₀; wram_simp
  let Clear (k : ℕ) (z : Data 25) : Prop := z.regs dst = f + 1 ∧ z.regs lenR = la + lb ∧
    z.regs one = 1 ∧ z.regs zero = 0 ∧
    ∀ a, z.mem a = if f + 1 ≤ a ∧ a < f + 1 + k then 0 else x.mem a
  have hx₀C : Clear (x₀.regs row) x₀ := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, fun a => ?_⟩
    · wram_simp [hdst]
    · wram_simp [hlR]
    · wram_simp [hone]
    · wram_simp [hzero]
    · wram_simp
      split_ifs <;> first | rfl | omega
  obtain ⟨x₁, hrun₁, ⟨hd₁, hlR₁, ho₁, hz₁, hm₁⟩, -⟩ := ExecWithin.loop_count Clear
    (fun _ h => h.2.1) (clear_step (m₀ := x.mem) hfit) (by omega) hx₀C
  have hA₁ : x₁.regs srcA = p + 1 :=
    (hrun₁.regs_eq (by decide)).trans (by subst hx₀; wram_simp [hpa, hone])
  have hB₁ : x₁.regs srcB = q + 1 :=
    (hrun₁.regs_eq (by decide)).trans (by subst hx₀; wram_simp [hpb, hone])
  have hlA₁ : x₁.regs lenA = la :=
    (hrun₁.regs_eq (by decide)).trans (by subst hx₀; wram_simp [hlA])
  have hlB₁ : x₁.regs lenB = lb :=
    (hrun₁.regs_eq (by decide)).trans (by subst hx₀; wram_simp [hlB])
  have hβ₁ : x₁.regs beta = radix w :=
    (hrun₁.regs_eq (by decide)).trans (by subst hx₀; wram_simp [hβ])
  have hres₁ : x₁.regs res = f :=
    (hrun₁.regs_eq (by decide)).trans (by subst hx₀; wram_simp [hres])
  refine WP.of_execWithin hrun₁ ?_
  wram_exec
  refine WP.name fun x₂ hx₂ => ?_
  have hrow₂ : x₂.regs row = 0 := by subst hx₂; wram_simp
  have hx₂R : RowInv w f (la + lb) la lb p q B x.mem (NatAdd.digitAt w A)
      (x₂.regs row) x₂ := by
    subst hx₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hA₁]
    · wram_simp [hB₁]
    · wram_simp [hd₁]
    · wram_simp [hlA₁]
    · wram_simp [hlB₁]
    · wram_simp [ho₁]
    · wram_simp [hβ₁]
    · wram_simp
      refine ⟨fun a ha => ?_, fun k hk => ?_, fun k _ hk => ?_⟩
      · rw [hm₁, ite_eq_right (by omega)]
      · rw [hm₁, ite_eq_left (by omega)]
        exact Nat.zero_lt_of_lt (one_lt_radix hw)
      · rw [hm₁, ite_eq_left (by omega)]
    · wram_simp
      rw [digitSum_zero, zero_mul]
      exact digitSum_eq_zero fun k hk => by rw [hm₁, ite_eq_left (by omega)]
  obtain ⟨x₃, hrun₃, hR₃, -⟩ := ExecWithin.loop_count
    (RowInv w f (la + lb) la lb p q B x.mem (NatAdd.digitAt w A))
    (fun _ h => h.hlenA)
    (row_step hw hpf hqf hfit rfl hAd hBd (NatAdd.digitAt_lt hw A) (NatAdd.digitAt_lt hw B) hBv)
    (by omega) hx₂R
  have hrun₃' : ExecWithin w (.loop (.lt row lenA) rowBody) x₂ x₃ (13 * la * lb + 12 * la + 2) :=
    hrun₃.mono (by rw [hrow₂, Nat.sub_zero]; exact Nat.le_of_eq (by ring))
  have hres₃ : x₃.regs res = f :=
    (hrun₃.regs_eq (by decide)).trans (by subst hx₂; wram_simp [hres₁])
  have hlR₃ : x₃.regs lenR = la + lb :=
    (hrun₃.regs_eq (by decide)).trans (by subst hx₂; wram_simp [hlR₁])
  have hz₃ : x₃.regs zero = 0 :=
    (hrun₃.regs_eq (by decide)).trans (by subst hx₂; wram_simp [hz₁])
  have ho₃ : x₃.regs one = 1 := hR₃.hone
  have hval₃ : digitSum (radix w) (fun k => x₃.mem (f + 1 + k)) (la + lb) = A * B := by
    have h := hR₃.hval
    rw [hAv] at h
    exact h
  refine WP.of_execWithin hrun₃' ?_
  wram_exec [hres₃, hlR₃, hz₃, ho₃]
  · refine ⟨?_, fun a ha => ?_⟩
    · wram_simp
      exact holds_mul hw hla hlb hla0 hlb0 hR₃.hmem.digit_lt hval₃ (Or.inl ⟨hc, rfl⟩)
    · wram_simp
      exact hR₃.hmem.frame a ha
  · refine ⟨?_, fun a ha => ?_⟩
    · wram_simp
      exact holds_mul hw hla hlb hla0 hlb0 hR₃.hmem.digit_lt hval₃ (Or.inr ⟨hc, rfl⟩)
    · wram_simp
      exact hR₃.hmem.frame a ha

/-! ### Specification -/

/-- **Multiplication.** For blocks of `A` at `pa` and `B` at `pb` below the frontier `f`, with the
radix in `beta` and the last allocated address `f + la + lb + 1` fitting a word, the program
writes `A * B` as a fresh block at `f`, within `time la lb` instructions, where `la` and `lb` are
the digit counts of `A` and `B`. It advances the frontier past the block, by at most
`alloc la lb = la + lb + 1` cells, changes no memory below `f`, and preserves `beta`, `pa` and
`pb`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 25) {A B f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : Holds w x.mem (x.regs pa) A) (hpaf : blockEnd w (x.regs pa) A ≤ f)
    (hpb : Holds w x.mem (x.regs pb) B) (hpbf : blockEnd w (x.regs pb) B ≤ f)
    (hfit : Fits w (f + alloc (digitLen w A) (digitLen w B))) :
    ∃ y, ExecWithin w program x y (time (digitLen w A) (digitLen w B)) ∧
      y.regs res = f ∧ Holds w y.mem f (A * B) ∧
      blockEnd w f (A * B) ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc (digitLen w A) (digitLen w B) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨p, hp⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, x.regs pb = q := ⟨_, rfl⟩
  obtain ⟨la, hla⟩ : ∃ la, digitLen w A = la := ⟨_, rfl⟩
  obtain ⟨lb, hlb⟩ : ∃ lb, digitLen w B = lb := ⟨_, rfl⟩
  rw [hp] at hpa hpaf ⊢
  rw [hq] at hpb hpbf ⊢
  rw [hla, hlb] at hfit ⊢
  unfold blockEnd at hpaf hpbf ⊢
  rw [hla] at hpaf
  rw [hlb] at hpbf
  unfold alloc at hfit ⊢
  unfold time
  have hmA : x.mem p = la := hpa.1.trans hla
  have hmB : x.mem q = lb := hpb.1.trans hlb
  unfold program
  wram_exec [hp, hq, hf, hmA, hmB, hbeta]
  · -- `la = 0`: the product is `0`.
    have hA0 : A = 0 := eq_zero_of_digitLen_eq_zero hw (hla.trans hc)
    rw [hA0, zero_mul]
    refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · wram_simp
    · wram_simp
      exact holds_zero (Function.update_self _ _ _)
    · have := digitLen_zero w
      wram_simp
      omega
    · wram_simp
      omega
    · wram_simp
    · wram_simp [hbeta]
    · wram_simp [hp]
    · wram_simp [hq]
  · -- `lb = 0`: the product is `0`.
    have hB0 : B = 0 := eq_zero_of_digitLen_eq_zero hw (hlb.trans hc)
    rw [hB0, mul_zero]
    refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · wram_simp
    · wram_simp
      exact holds_zero (Function.update_self _ _ _)
    · have := digitLen_zero w
      wram_simp
      omega
    · wram_simp
      omega
    · wram_simp
    · wram_simp [hbeta]
    · wram_simp [hp]
    · wram_simp [hq]
  · -- Both factors are nonzero.
    refine WP.name fun y₀ hy₀ => ?_
    have hy₀m : y₀.mem = x.mem := by subst hy₀; rfl
    obtain ⟨z, hz, hzH, hzm⟩ := core_exec hw y₀ (A := A) (B := B) (f := f) (p := p) (q := q)
      (la := la) (lb := lb) (by subst hy₀; wram_simp [hp]) (by subst hy₀; wram_simp [hq])
      (by subst hy₀; wram_simp) (by subst hy₀; wram_simp) (by subst hy₀; wram_simp [hf])
      (by subst hy₀; wram_simp [hf]) (by subst hy₀; wram_simp) (by subst hy₀; wram_simp)
      (by subst hy₀; wram_simp) (by subst hy₀; wram_simp [hbeta])
      (by rw [hy₀m]; exact hpa) hla hpaf (by rw [hy₀m]; exact hpb) hlb hpbf
      (by assumption) (by assumption) (hfit.of_le (by omega))
    have hzd : z.regs dst = f + 1 :=
      (hz.regs_eq (by decide)).trans (by subst hy₀; wram_simp [hf])
    have hzR : z.regs lenR = la + lb := (hz.regs_eq (by decide)).trans (by subst hy₀; wram_simp)
    have hzres : z.regs res = f := (hz.regs_eq (by decide)).trans (by subst hy₀; wram_simp [hf])
    have hzβ : z.regs beta = radix w :=
      (hz.regs_eq (by decide)).trans (by subst hy₀; wram_simp [hbeta])
    have hzpa : z.regs pa = p := (hz.regs_eq (by decide)).trans (by subst hy₀; wram_simp [hp])
    have hzpb : z.regs pb = q := (hz.regs_eq (by decide)).trans (by subst hy₀; wram_simp [hq])
    refine WP.of_execWithin hz ?_
    wram_exec [hzd, hzR]
    refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · wram_simp [hzres]
    · wram_simp
      exact hzH
    · wram_simp
      have := digitLen_mul_le hw A B
      omega
    · wram_simp
      omega
    · wram_simp
      rw [hzm a ha, hy₀m]
    · wram_simp [hzβ]
    · wram_simp [hzpa]
    · wram_simp [hzpb]

/-- **Multiplication on renamed registers.** `exec` for the program run on the registers chosen by
an injective `g`; the registers outside the bank keep their contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 25 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {A B f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : Holds w x.mem (x.regs (g pa)) A) (hpaf : blockEnd w (x.regs (g pa)) A ≤ f)
    (hpb : Holds w x.mem (x.regs (g pb)) B) (hpbf : blockEnd w (x.regs (g pb)) B ≤ f)
    (hfit : Fits w (f + alloc (digitLen w A) (digitLen w B))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (digitLen w A) (digitLen w B)) ∧
      y.regs (g res) = f ∧ Holds w y.mem f (A * B) ∧
      blockEnd w f (A * B) ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (digitLen w A) (digitLen w B) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ i, (∀ j, g j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hpaf hpb hpbf hfit)
  exact ⟨y, hy, h1, h2, h3, h4, h5, h6, h7, h8, hframe⟩

end NatMul

end SingleExponentialLIP.WordRAM
