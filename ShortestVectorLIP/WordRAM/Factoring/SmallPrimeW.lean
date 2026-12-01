import ShortestVectorLIP.WordRAM.Bignum.DivMod
import ShortestVectorLIP.WordRAM.Bignum.Int
import ShortestVectorLIP.Factoring.SmallPrime

/-!
# The smallest prime not dividing an integer, on the word RAM

The second step of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82, Sect. 3] takes
the smallest prime `p` not dividing the resultant `R(f, f′)`. The module
`ShortestVectorLIP/Factoring/SmallPrime.lean` defines it as the Level-F function `smallPrime N`
(the first `q` among `2, …, primeSearchBound N + 1` with
`primeSearchPred N q = primeTest q && N % q != 0`, and `0` if there is none), with the
trial-division test `primeTest`. This file runs both on cslib-frontier's
word RAM: the programs are fixed (they read `N` and `q` from memory and registers), and their
`exec` theorems state that they compute exactly `primeTest q` and `smallPrime N`, for every input
(including `q < 2` and `N = 0`), within explicit instruction and cell bounds polynomial in the bit
length of `N`. No numbered statement of the paper is proved here.

## The programs

* `PrimeTestW.program` (6 registers, no memory): trial division. For `q` in `qq`, the answer
  `out` starts as `[2 ≤ q] = 1 - (2 - q)`, and for `d = 2, …, q - 1` it becomes
  `out - (1 - q % d)`, which clears it exactly when `d ∣ q` (truncated subtractions, no branch).
  After the divisors below `d` the answer is `PrimeTestW.prefixTest q d`, which is `primeTest q`
  at the end of the loop (`d = max 2 q`).
* `SmallPrimeW.program` (42 registers): `N` is the canonical block (`Holds`) at the address in
  `pn`, ending at or below the frontier `f`.
  1. `SmallPrimeW.bound`: the bit length `bl` of `N` (`NatBitLen`, `0` for `N = 0`) gives
     `⌊log₂ N⌋ = bl - 1` (also for `N = 0`), and `lim = 289 + ((2 ⌊log₂ N⌋ + 2) - 289) + 2`
     is `primeSearchBound N + 2`.
  2. A full scan of the candidates `q = 2, …, B + 1`, `B = primeSearchBound N`, with a flag
     `found`: `pt = [primeTest q]` (`PrimeTestW`); `q` is written as a block at `f` (`NatOfWord`),
     `N` is divided by it at the frontier after that block (`NatDivMod`), and
     `zr = [q ∣ N] = 1 - ℓ` for the digit count `ℓ` of the remainder, read from its length cell;
     then `hit = pt - zr - found`, `res := res + hit · q`, `found := found + hit`.
  The invariant `SmallPrimeW.ScanInv` states that `found` and `res` record
  `SmallPrimeW.scan N q = (List.range' 2 (q - 2)).find? (primeSearchPred N)`
  (`SmallPrimeW.update_eq`), and `scan N (B + 2)` is the `find?` of `smallPrime N`
  (`SmallPrimeW.scan_getD_bound`), so `res = smallPrime N` at the end.

## Layout and registers

* `PrimeTestW`: input `qq = 0` (preserved), output `out = 1`, scratch `dd`, `tmp`, `one`, `two`.
* `SmallPrimeW`: the subroutines run in the bank `0, …, 26` (`natBank`): `PrimeTestW` in
  `0, …, 5`, `NatBitLen` in `0, …, 8`, `NatOfWord` in `0, …, 9`, `NatDivMod` in `0, …, 26`. The
  registers `27, …, 41` lie outside every bank: inputs `pn = 27` (the address of the block of `N`),
  `beta = 28` (`radix w`), `half = 29` (`w / 2`), `frontier = 30` (`f`), all preserved; output
  `res = 31`; scratch `one`, `two`, `found`, `cand`, `lim`, `pt`, `zr`, `hit`, `t`, `addr`.
* Memory: nothing below `f` is written. Every candidate writes its block of `q` at `f` and the
  blocks of `NatDivMod` after it, so all candidates reuse the scratch cells `[f, f + alloc N)`;
  the frontier register is never advanced and is `f` at the end.

## Costs

With `n = ⌊log₂ N⌋ + 1` and `B = primeSearchBound N = max 289 (2 ⌊log₂ N⌋ + 2)`:

* one candidate `q ≤ B + 1`: `PrimeTestW` within `6 q + 7`, `NatOfWord` within `31` (a word has at
  most three digits), `NatDivMod` within `n (70 (n + 3) + 160) + 40` (the digit count of `N` is at
  most `n`), and the glue; in all at most `SmallPrimeW.iterTime n B = 6 B + n (70 n + 370) + 110`;
* the search: `SmallPrimeW.time N = B (iterTime n B + 2) + 4 n + 40`, and
  `time N ≤ 150 (⌊log₂ N⌋ + 300)³` (`SmallPrimeW.time_le`);
* the cells: `SmallPrimeW.alloc N = B + n (n + 13) + 8 ≤ (⌊log₂ N⌋ + 300)²`
  (`SmallPrimeW.alloc_le`). One candidate uses at most `4` cells for `q` and `n (n + 12) + 2`
  for the division; the summand `B` makes every value written to a register (`B + 2`, `289`,
  `n`, the candidates) fit a word, so that the only width hypotheses are `2 ≤ w` and
  `Fits w (f + alloc N)`.

Both bounds are polynomial in the bit length of `N`, as the rule "time bounds in bit lengths"
requires; only `PrimeTestW.time q` is linear in its word-sized argument `q ≤ B + 1`.

## Main results

* `PrimeTestW.exec`, `PrimeTestW.exec_rename`: `out = [primeTest q]`, memory unchanged.
* `SmallPrimeW.exec`, `SmallPrimeW.exec_rename`: `res = smallPrime N`, the frontier back at `f`,
  memory below `f` and the inputs unchanged.
* `SmallPrimeW.time_le`, `SmallPrimeW.alloc_le`: the polynomial bounds.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534, Sect. 3.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

/-! ### Trial division -/

namespace PrimeTestW

/-- The candidate `q` (preserved). -/
abbrev qq : Fin 6 := 0
/-- The answer: `1` if `primeTest q`, and `0` otherwise. -/
abbrev out : Fin 6 := 1
/-- The trial divisor `d`. -/
abbrev dd : Fin 6 := 2
/-- Scratch: `2 - q` at the start, then `[d ∣ q] = 1 - q % d`. -/
abbrev tmp : Fin 6 := 3
/-- Constant one. -/
abbrev one : Fin 6 := 4
/-- Constant two. -/
abbrev two : Fin 6 := 5

/-- One trial division: clear the answer if `d` divides `q`, as `out - (1 - q % d)` (truncated
subtraction), and move to `d + 1`. -/
def body : Code .standard 6 := ram[
  tmp ← qq % dd; tmp ← one - tmp; out ← out - tmp; dd ← dd + one ]

/-- Trial division: the answer starts as `[2 ≤ q] = 1 - (2 - q)` and is cleared by every divisor
`d ∈ [2, q)` of `q`. -/
def program : Code .standard 6 := ram[
  one ← #1; two ← #2; tmp ← two - qq; out ← one - tmp; dd ← #2;
  while dd < qq do [ ⟪body⟫ ] ]

/-- The instruction bound, for the candidate `q`. -/
def time (q : ℕ) : ℕ := 6 * q + 7

/-- The answer after the trial divisors `2, …, d - 1`. -/
def prefixTest (q d : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range' 2 (d - 2)).all (fun e => q % e != 0)

/-- Before the first trial divisor the answer is `[2 ≤ q]`. -/
theorem prefixTest_two (q : ℕ) : prefixTest q 2 = decide (2 ≤ q) := by
  simp [prefixTest]

/-- The trial divisor `d ≥ 2` clears the answer exactly when it divides `q`. -/
theorem prefixTest_succ (q d : ℕ) (hd : 2 ≤ d) :
    prefixTest q (d + 1) = (prefixTest q d && q % d != 0) := by
  unfold prefixTest
  rw [show d + 1 - 2 = d - 2 + 1 by omega, List.range'_1_concat, List.all_append,
    show 2 + (d - 2) = d by omega]
  simp [Bool.and_assoc]

/-- After the trial divisors `2, …, q - 1` the answer is `primeTest q`. -/
theorem prefixTest_of_sub_eq {q d : ℕ} (h : d - 2 = q - 2) : prefixTest q d = primeTest q := by
  unfold prefixTest primeTest
  rw [h]

/-- Clearing the flag `[b]` by `1 - r` leaves `[b ∧ r ≠ 0]`. -/
theorem flag_sub (b : Bool) (r : ℕ) :
    (if b = true then 1 else 0) - (1 - r) = if (b && r != 0) = true then 1 else 0 := by
  have h : ((b && r != 0) = true) ↔ (b = true ∧ r ≠ 0) := by simp
  by_cases hb : b = true <;> by_cases hr : r = 0
  · rw [ite_eq_left hb, ite_eq_right (by rw [h]; tauto)]
    omega
  · rw [ite_eq_left hb, ite_eq_left (by rw [h]; tauto)]
    omega
  · rw [ite_eq_right hb, ite_eq_right (by rw [h]; tauto), Nat.zero_sub]
  · rw [ite_eq_right hb, ite_eq_right (by rw [h]; tauto), Nat.zero_sub]

/-- The initial flag `1 - (2 - q) = [2 ≤ q]`. -/
theorem flag_two_le (q : ℕ) : 1 - (2 - q) = if decide (2 ≤ q) = true then 1 else 0 := by
  by_cases h : 2 ≤ q
  · simp only [h, decide_true, ite_true]; omega
  · simp only [h, decide_false, ite_false, Bool.false_eq_true]; omega

/-- The loop invariant: the candidate, the constant one and memory are unchanged, the trial divisor
`d` lies in `[2, max 2 q]`, and the answer is `prefixTest q d`. -/
def Inv (q : ℕ) (m₀ : ℕ → ℕ) (y : Data 6) : Prop :=
  y.regs qq = q ∧ y.regs one = 1 ∧ y.mem = m₀ ∧ 2 ≤ y.regs dd ∧ y.regs dd ≤ max 2 q ∧
    y.regs out = if prefixTest q (y.regs dd) then 1 else 0

private theorem step {w q : ℕ} {m₀ : ℕ → ℕ} (hq : Fits w q) (y : Data 6) (hy : Inv q m₀ y)
    (hc : (Cond.lt dd qq).Holds y) :
    ∃ z, ExecWithin w body y z 4 ∧ Inv q m₀ z ∧ q - z.regs dd < q - y.regs dd := by
  obtain ⟨hyq, hyo, hym, hd2, hdq, hout⟩ := hy
  obtain ⟨d, hd⟩ : ∃ d, y.regs dd = d := ⟨_, rfl⟩
  rw [hd] at hd2 hdq hout
  obtain ⟨o, ho⟩ : ∃ o, (if prefixTest q d then 1 else 0) = o := ⟨_, rfl⟩
  rw [ho] at hout
  have ho1 : o ≤ 1 := by rw [← ho]; split_ifs <;> omega
  have hlt : d < q := by simpa only [Cond.holds_lt, hd, hyq] using hc
  have hfm : Fits w (q % d) := hq.of_le (Nat.mod_le _ _)
  have hfd : Fits w (d + 1) := hq.of_le hlt
  have hf1 : Fits w 1 := hq.of_le (by omega)
  unfold body
  wram_exec [hd, hyq, hyo, hout]
  simp only [Inv]
  wram_simp [hyq, hyo, hym, hd]
  refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
  rw [prefixTest_succ q d hd2, ← flag_sub, ho]

/-- **Trial division.** For a candidate `q` in `qq` that fits a word, the program sets `out` to
`1` if `primeTest q` (`q` is prime) and to `0` otherwise, within `time q = 6 q + 7` instructions,
without changing memory or `qq`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 6) {q : ℕ} (hq : x.regs qq = q) (hfit : Fits w q) :
    ∃ y, ExecWithin w program x y (time q) ∧
      y.regs out = (if primeTest q then 1 else 0) ∧ y.mem = x.mem ∧ y.regs qq = q := by
  have hf2 : Fits w 2 := by
    unfold Fits
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hf1 : Fits w 1 := hf2.of_le (by omega)
  unfold program time
  wram_exec [hq]
  refine WP.name fun x₀ hx₀ => ?_
  have hd₀ : x₀.regs dd = 2 := by subst hx₀; wram_simp
  have hx₀I : Inv q x.mem x₀ := by
    subst hx₀
    simp only [Inv]
    wram_simp [hq]
    refine ⟨by omega, ?_⟩
    rw [prefixTest_two, flag_two_le]
  obtain ⟨y, hrun, hIy, hcy⟩ := ExecWithin.loop_invariant (Inv q x.mem)
    (fun y => q - y.regs dd) (step hfit) hx₀I
  refine WP.of_execWithin hrun ?_
  obtain ⟨hyq, hyo, hym, hd2, hdq, hout⟩ := hIy
  have hge : q ≤ y.regs dd := by
    simp only [Cond.holds_lt, hyq, not_lt] at hcy
    exact hcy
  refine ⟨by omega, ?_, hym, hyq⟩
  rw [hout, prefixTest_of_sub_eq (by omega)]

/-- **Trial division** on any injectively chosen registers; the registers outside the bank are
unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 6 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {q : ℕ} (hq : x.regs (g qq) = q) (hfit : Fits w q) :
    ∃ y, ExecWithin w (program.rename g) x y (time q) ∧
      y.regs (g out) = (if primeTest q then 1 else 0) ∧ y.mem = x.mem ∧ y.regs (g qq) = q ∧
      ∀ i, (∀ j, g j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h1, h2, h3⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hq hfit)
  exact ⟨y, hy, h1, h2, h3, hframe⟩

end PrimeTestW

/-! ### The smallest prime not dividing `N` -/

namespace SmallPrimeW

/-! #### Registers -/

/-- The candidate of `PrimeTestW` (bank register `PrimeTestW.qq`). -/
abbrev ptQ : Fin 42 := 0
/-- The answer of `PrimeTestW` (bank register `PrimeTestW.out`). -/
abbrev ptOut : Fin 42 := 1
/-- The input pointer of `NatBitLen` (bank register `NatBitLen.pa`). -/
abbrev blPa : Fin 42 := 0
/-- The half width of `NatBitLen` (bank register `NatBitLen.half`). -/
abbrev blHalf : Fin 42 := 1
/-- The answer of `NatBitLen` (bank register `NatBitLen.out`). -/
abbrev blOut : Fin 42 := 2
/-- The word of `NatOfWord` (bank register `NatOfWord.vv`). -/
abbrev owV : Fin 42 := 0
/-- The radix of `NatOfWord` (bank register `NatOfWord.beta`). -/
abbrev owBeta : Fin 42 := 1
/-- The frontier of `NatOfWord` (bank register `NatOfWord.frontier`). -/
abbrev owFrontier : Fin 42 := 2
/-- The new block of `NatOfWord` (bank register `NatOfWord.res`). -/
abbrev owRes : Fin 42 := 3
/-- The dividend of `NatDivMod` (bank register `NatDivMod.pa`). -/
abbrev dmPa : Fin 42 := 16
/-- The divisor of `NatDivMod` (bank register `NatDivMod.pb`). -/
abbrev dmPb : Fin 42 := 17
/-- The radix of `NatDivMod` (bank register `NatDivMod.beta`). -/
abbrev dmBeta : Fin 42 := 18
/-- The half width of `NatDivMod` (bank register `NatDivMod.half`). -/
abbrev dmHalf : Fin 42 := 19
/-- The frontier of `NatDivMod` (bank register `NatDivMod.frontier`). -/
abbrev dmFrontier : Fin 42 := 20
/-- The remainder of `NatDivMod` (bank register `NatDivMod.resr`). -/
abbrev dmResr : Fin 42 := 22
/-- Input: the address of the block of `N` (preserved). -/
abbrev pn : Fin 42 := 27
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 42 := 28
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 42 := 29
/-- The frontier `f` (preserved: the scratch blocks of every candidate start at `f`). -/
abbrev frontier : Fin 42 := 30
/-- Output: `smallPrime N`. -/
abbrev res : Fin 42 := 31
/-- Constant one. -/
abbrev one : Fin 42 := 32
/-- Constant two. -/
abbrev two : Fin 42 := 33
/-- `1` once a candidate has been recorded, `0` before. -/
abbrev found : Fin 42 := 34
/-- The candidate `q`. -/
abbrev cand : Fin 42 := 35
/-- The end `B + 2` of the candidates, for `B = primeSearchBound N`. -/
abbrev lim : Fin 42 := 36
/-- `[primeTest q]`. -/
abbrev pt : Fin 42 := 37
/-- `[q ∣ N]`. -/
abbrev zr : Fin 42 := 38
/-- `[q is recorded]`, and the constant `289` while the bound is computed. -/
abbrev hit : Fin 42 := 39
/-- Scratch. -/
abbrev t : Fin 42 := 40
/-- Address scratch. -/
abbrev addr : Fin 42 := 41

/-! #### The program -/

/-- `pt := [primeTest q]`, by `PrimeTestW` in the bank. -/
def testPart : Code .standard 42 := ram[
  ptQ ← cand; ⟪PrimeTestW.program.rename (natBank (by norm_num))⟫; pt ← ptOut ]

/-- `zr := [q ∣ N]`: write `q` as a block at the frontier (`NatOfWord`), divide `N` by it at the
frontier after it (`NatDivMod`), and read the digit count `ℓ` of the remainder: `zr = 1 - ℓ`. -/
def remPart : Code .standard 42 := ram[
  owV ← cand; owBeta ← beta; owFrontier ← frontier;
  ⟪NatOfWord.program.rename (natBank (by norm_num))⟫;
  dmPb ← owRes; dmFrontier ← owFrontier; dmPa ← pn; dmBeta ← beta; dmHalf ← half;
  ⟪NatDivMod.program.rename (natBank (by norm_num))⟫;
  addr ← dmResr; t ← *addr; zr ← one - t ]

/-- Record `q` if it is the first hit: `hit = pt - zr - found` (truncated subtractions of flags),
`res := res + hit · q`, `found := found + hit`; then move to `q + 1`. -/
def update : Code .standard 42 := ram[
  hit ← pt - zr; hit ← hit - found; t ← hit * cand; res ← res + t; found ← found + hit;
  cand ← cand + one ]

/-- One candidate. -/
def body : Code .standard 42 := ram[ ⟪testPart⟫; ⟪remPart⟫; ⟪update⟫ ]

/-- `lim := primeSearchBound N + 2`, from the bit length `bl` of `N` (`NatBitLen`):
`⌊log₂ N⌋ = bl - 1` (also for `N = 0`, where `bl = 0`), and `max 289 b = 289 + (b - 289)`. -/
def bound : Code .standard 42 := ram[
  blPa ← pn; blHalf ← half; ⟪NatBitLen.program.rename (natBank (by norm_num))⟫;
  t ← blOut - one; t ← t + t; t ← t + two; hit ← #289; lim ← t - hit; lim ← hit + lim;
  lim ← lim + two ]

/-- **The smallest prime not dividing `N`**: scan the candidates `q = 2, …, B + 1`,
`B = primeSearchBound N`, and record the first that is prime and does not divide `N`. -/
def program : Code .standard 42 := ram[
  one ← #1; two ← #2; ⟪bound⟫; res ← #0; found ← #0; cand ← #2;
  while cand < lim do [ ⟪body⟫ ] ]

/-! #### Costs -/

/-- The instruction bound of the remainder test of one candidate, for `n = ⌊log₂ N⌋ + 1`. -/
def remTime (n : ℕ) : ℕ := n * (70 * n + 370) + 82

/-- The instruction bound of one candidate, for `n = ⌊log₂ N⌋ + 1` and `B = primeSearchBound N`. -/
def iterTime (n B : ℕ) : ℕ := 6 * B + n * (70 * n + 370) + 110

/-- The instruction bound of the search, polynomial in `⌊log₂ N⌋` (`time_le`). -/
def time (N : ℕ) : ℕ :=
  primeSearchBound N * (iterTime (Nat.log 2 N + 1) (primeSearchBound N) + 2) +
    4 * (Nat.log 2 N + 1) + 40

/-- The scratch cells at the frontier, which also bound the register values: every value written
is below `f + alloc N` (`alloc_le`). -/
def alloc (N : ℕ) : ℕ := primeSearchBound N + (Nat.log 2 N + 1) * (Nat.log 2 N + 13) + 8

/-! #### The scan -/

/-- The scan of the candidates `2, …, k - 1`: the first of them that is prime and does not divide
`N`, if any. -/
def scan (N k : ℕ) : Option ℕ := (List.range' 2 (k - 2)).find? (primeSearchPred N)

/-- Nothing is recorded before the first candidate. -/
theorem scan_two (N : ℕ) : scan N 2 = none := by simp [scan]

/-- The candidate `k ≥ 2` is recorded exactly when it is the first hit. -/
theorem scan_succ (N k : ℕ) (hk : 2 ≤ k) :
    scan N (k + 1) = (scan N k).or (if primeSearchPred N k then some k else none) := by
  unfold scan
  rw [show k + 1 - 2 = k - 2 + 1 by omega, List.range'_1_concat, List.find?_append,
    List.find?_singleton, show 2 + (k - 2) = k by omega]

/-- The full scan is `smallPrime N`. -/
theorem scan_getD_bound (N : ℕ) : (scan N (primeSearchBound N + 2)).getD 0 = smallPrime N := by
  unfold scan smallPrime
  rw [Nat.add_sub_cancel]

/-- A recorded candidate is below the current one. -/
theorem scan_lt {N k a : ℕ} (h : scan N k = some a) : a < k := by
  unfold scan at h
  have hm := List.mem_of_find?_eq_some h
  rw [List.mem_range'_1] at hm
  omega

/-- The recorded candidate, or `0`, is below the current one. -/
theorem scan_getD_lt (N k : ℕ) (hk : 0 < k) : (scan N k).getD 0 < k := by
  rcases h : scan N k with _ | a
  · simpa using hk
  · simpa using scan_lt h

/-- **One candidate in closed form.** With the flags `[primeTest k]`, `[k ∣ N]` and
`[scan N k ≠ none]`, the hit `[primeTest k] - [k ∣ N] - [found]` (truncated subtractions) records
`k` exactly when it is the first prime not dividing `N`. -/
theorem update_eq (N k : ℕ) (hk : 2 ≤ k) :
    (scan N k).getD 0 + ((if primeTest k then 1 else 0) - (if N % k = 0 then 1 else 0) -
        (if (scan N k).isSome then 1 else 0)) * k = (scan N (k + 1)).getD 0 ∧
      (if (scan N k).isSome then 1 else 0) + ((if primeTest k then 1 else 0) -
        (if N % k = 0 then 1 else 0) - (if (scan N k).isSome then 1 else 0)) =
        (if (scan N (k + 1)).isSome then 1 else 0) := by
  rw [scan_succ N k hk]
  have hpred : primeSearchPred N k = (primeTest k && N % k != 0) := rfl
  rcases h : scan N k with _ | a <;> by_cases hp : primeTest k = true <;>
    by_cases hz : N % k = 0 <;> simp [hp, hz, hpred]

/-! #### The parts -/

/-- **The prime test of the candidate.** `testPart` sets `pt` to `[primeTest k]` for the candidate
`k` in `cand`, without changing memory or the registers `≥ 27` other than `pt`. -/
theorem testPart_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 42) {k : ℕ} (hk : x.regs cand = k)
    (hkfit : Fits w k) :
    ∃ y, ExecWithin w testPart x y (PrimeTestW.time k + 2) ∧
      y.regs pt = (if primeTest k then 1 else 0) ∧ y.mem = x.mem ∧
      ∀ j : Fin 42, 27 ≤ j.val → j ≠ pt → y.regs j = x.regs j := by
  unfold testPart
  wram_exec [hk]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs ptQ = k := by subst hx₁; wram_simp [hk]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 42) (hj : 27 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ ptQ := fun h => by rw [h] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  wram_call (PrimeTestW.exec hw (x₁.comap (natBank (k := 6) (n := 42) (by norm_num))) (q := k)
    e₁ hkfit)
    renamed (natBank_injective _) with y ⟨⟨hout, hmem, -⟩, hframe⟩
  have hout' : y.regs ptOut = if primeTest k then 1 else 0 := hout
  wram_exec [hout']
  refine ⟨by wram_simp, by simp only [Data.set_mem, hmem, em], fun j hj hjp => ?_⟩
  wram_simp
  rw [hframe j (natBank_ne _ (by omega)), hx₁j j hj]

/-- **The remainder test of the candidate.** For the block of `N` at `pN` below the frontier `f`
and the candidate `k ≥ 2` in `cand`, `remPart` writes `k` as a block at `f` (`NatOfWord`), divides
`N` by it at the frontier after it (`NatDivMod`), and sets `zr` to `[k ∣ N] = 1 - ℓ` for the digit
count `ℓ` of the remainder, within `remTime (⌊log₂ N⌋ + 1)` instructions. Memory below `f` and the
registers `≥ 27` other than `zr`, `t` and `addr` are unchanged. -/
theorem remPart_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 42) {N pN f k : ℕ}
    (hpn : x.regs pn = pN) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hone : x.regs one = 1) (hk : x.regs cand = k) (hk2 : 2 ≤ k)
    (hN : Holds w x.mem pN N) (hNf : blockEnd w pN N ≤ f) (hkfit : Fits w k)
    (hfit : Fits w (f + (Nat.log 2 N + 1) * (Nat.log 2 N + 13) + 6)) :
    ∃ y, ExecWithin w remPart x y (remTime (Nat.log 2 N + 1)) ∧
      y.regs zr = (if N % k = 0 then 1 else 0) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin 42, 27 ≤ j.val → j ≠ zr → j ≠ t → j ≠ addr → y.regs j = x.regs j := by
  have hlk : digitLen w k ≤ 3 := digitLen_le_three hw hkfit
  have hlN : digitLen w N ≤ Nat.log 2 N + 1 := digitLen_le_log hw N
  have hk0 : 0 < k := by omega
  unfold remPart remTime
  wram_exec [hk, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs owV = k := by subst hx₁; wram_simp [hk]
  have e₂ : x₁.regs owBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₃ : x₁.regs owFrontier = f := by subst hx₁; wram_simp [hf]
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 42) (hj : 27 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ owV := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj1 : j ≠ owBeta := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj2 : j ≠ owFrontier := fun h => by rw [h] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  have hfit₁ : Fits w (f + NatOfWord.alloc (digitLen w k)) :=
    hfit.of_le (by unfold NatOfWord.alloc; omega)
  -- the candidate as a block at `f`
  obtain ⟨y₁, hy₁, ⟨hres₁, hH₁, hlo₁, hhi₁, hmem₁, -, -⟩, hout₁⟩ :=
    ExecWithin.rename_post (natBank_injective (k := 10) (n := 42) (by norm_num))
      (NatOfWord.exec hw (x₁.comap (natBank (k := 10) (n := 42) (by norm_num))) (f := f) e₂ e₃
        (by show Fits w (x₁.regs owV); rw [e₁]; exact hkfit)
        (by show Fits w (f + NatOfWord.alloc (digitLen w (x₁.regs owV))); rw [e₁]; exact hfit₁))
  have hres₁' : y₁.regs owRes = f := hres₁
  have hH₁' : Holds w y₁.mem f k := by
    have h : Holds w y₁.mem f (x₁.regs owV) := hH₁
    rwa [e₁] at h
  have hlo₁' : blockEnd w f k ≤ y₁.regs owFrontier := by
    have h : blockEnd w f (x₁.regs owV) ≤ y₁.regs owFrontier := hlo₁
    rwa [e₁] at h
  have hhi₁' : y₁.regs owFrontier ≤ f + NatOfWord.alloc (digitLen w k) := by
    have h : y₁.regs owFrontier ≤ f + NatOfWord.alloc (digitLen w (x₁.regs owV)) := hhi₁
    rwa [e₁] at h
  have hmem₁' : ∀ a < f, y₁.mem a = x₁.mem a := hmem₁
  have hy₁' : ExecWithin w (NatOfWord.program.rename (natBank (k := 10) (n := 42)
      (by norm_num))) x₁ y₁ 31 :=
    hy₁.mono (by
      show NatOfWord.time (digitLen w (x₁.regs owV)) ≤ 31
      rw [e₁]
      unfold NatOfWord.time
      omega)
  refine WP.of_execWithin hy₁' ?_
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs owFrontier = F := ⟨_, rfl⟩
  rw [hF₁] at hlo₁' hhi₁'
  have hfF₁ : f < F₁ := by
    have h := hlo₁'
    unfold blockEnd at h
    omega
  have hF₁le : F₁ ≤ f + 4 := by
    unfold NatOfWord.alloc at hhi₁'
    omega
  have g₁ (j : Fin 42) (hj : 27 ≤ j.val) : y₁.regs j = x.regs j := by
    rw [hout₁ j (natBank_ne _ (by omega)), hx₁j j hj]
  have k₁pn : y₁.regs pn = pN := by rw [g₁ pn (by decide), hpn]
  have k₁beta : y₁.regs beta = radix w := by rw [g₁ beta (by decide), hbeta]
  have k₁half : y₁.regs half = w / 2 := by rw [g₁ half (by decide), hhalf]
  wram_exec [hres₁', hF₁, k₁pn, k₁beta, k₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have e₄ : x₂.regs dmPa = pN := by subst hx₂; wram_simp [k₁pn]
  have e₅ : x₂.regs dmPb = f := by subst hx₂; wram_simp [hres₁']
  have e₆ : x₂.regs dmBeta = radix w := by subst hx₂; wram_simp [k₁beta]
  have e₇ : x₂.regs dmHalf = w / 2 := by subst hx₂; wram_simp [k₁half]
  have e₈ : x₂.regs dmFrontier = F₁ := by subst hx₂; wram_simp [hF₁]
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hx₂j (j : Fin 42) (hj : 27 ≤ j.val) : x₂.regs j = y₁.regs j := by
    have hj0 : j ≠ dmPa := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj1 : j ≠ dmPb := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj2 : j ≠ dmBeta := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj3 : j ≠ dmHalf := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj4 : j ≠ dmFrontier := fun h => by rw [h] at hj; exact absurd hj (by decide)
    subst hx₂; wram_simp
  have hN₂ : Holds w x₂.mem pN N := by
    rw [em₂]
    exact hN.of_eqOn fun a _ ha => by rw [hmem₁' a (by omega), em₁]
  have hfit₂ : Fits w (F₁ + NatDivMod.alloc (Nat.log 2 N + 1) (digitLen w N) (digitLen w k)) := by
    refine hfit.of_le ?_
    unfold NatDivMod.alloc
    have h1 : (Nat.log 2 N + 1) * (digitLen w N + 2 * digitLen w k + 6) ≤
        (Nat.log 2 N + 1) * (Nat.log 2 N + 13) := Nat.mul_le_mul_left _ (by omega)
    omega
  -- the division of `N` by the candidate
  wram_call (NatDivMod.exec hw (x₂.comap (natBank (k := 27) (n := 42) (by norm_num)))
    (A := N) (B := k) (f := F₁) e₆ e₇ e₈
    (by show Holds w x₂.mem (x₂.regs dmPa) N; rw [e₄]; exact hN₂)
    (by show blockEnd w (x₂.regs dmPa) N ≤ F₁; rw [e₄]; omega)
    (by show Holds w x₂.mem (x₂.regs dmPb) k; rw [e₅, em₂]; exact hH₁')
    (by show blockEnd w (x₂.regs dmPb) k ≤ F₁; rw [e₅]; exact hlo₁')
    hk0 hfit₂)
    renamed (natBank_injective _) with y₂ ⟨⟨-, hrH₂, -, -, -, -, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨R, hR⟩ : ∃ R, y₂.regs dmResr = R := ⟨_, rfl⟩
  have hrH₂' : Holds w y₂.mem R (N % k) := by
    have h : Holds w y₂.mem (y₂.regs dmResr) (N % k) := hrH₂
    rwa [hR] at h
  have hlen : y₂.mem R = digitLen w (N % k) := hrH₂'.1
  have hmem₂' : ∀ a < F₁, y₂.mem a = x₂.mem a := hmem₂
  have g₂ (j : Fin 42) (hj : 27 ≤ j.val) : y₂.regs j = x.regs j := by
    rw [hout₂ j (natBank_ne _ hj), hx₂j j hj, g₁ j hj]
  have k₂one : y₂.regs one = 1 := by rw [g₂ one (by decide), hone]
  have hdt : NatDivMod.time (Nat.log 2 N + 1) (digitLen w N) (digitLen w k) ≤
      (Nat.log 2 N + 1) * (70 * (Nat.log 2 N + 1) + 370) + 40 := by
    unfold NatDivMod.time
    have := Nat.mul_le_mul_left (Nat.log 2 N + 1)
      (show 70 * (digitLen w N + digitLen w k) + 160 ≤ 70 * (Nat.log 2 N + 1) + 370 by omega)
    omega
  wram_exec [hR, hlen, k₂one]
  refine ⟨?_, fun a ha => ?_, fun j hj hjz hjt hja => ?_⟩
  · wram_simp
    by_cases h0 : N % k = 0
    · rw [ite_eq_left h0, h0, digitLen_zero]
    · rw [ite_eq_right h0]
      have := digitLen_pos hw (Nat.pos_of_ne_zero h0)
      omega
  · wram_simp
    rw [hmem₂' a (by omega), em₂, hmem₁' a ha, em₁]
  · wram_simp
    exact g₂ j hj

/-- **The search bound.** `bound` sets `lim` to `primeSearchBound N + 2` for the block of `N` at
`pN`, from its bit length (`NatBitLen`), without changing memory or the registers `≥ 27` other
than `lim`, `t` and `hit`. -/
theorem bound_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 42) {N pN : ℕ} (hpn : x.regs pn = pN)
    (hhalf : x.regs half = w / 2) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hN : Holds w x.mem pN N) (hNf : Fits w (blockEnd w pN N))
    (hB : Fits w (primeSearchBound N + 2)) :
    ∃ y, ExecWithin w bound x y (NatBitLen.time (Nat.log 2 N + 1) + 10) ∧
      y.regs lim = primeSearchBound N + 2 ∧ y.mem = x.mem ∧
      ∀ j : Fin 42, 27 ≤ j.val → j ≠ lim → j ≠ t → j ≠ hit → y.regs j = x.regs j := by
  have hB1 : 289 ≤ primeSearchBound N := le_max_left _ _
  have hB2 : 2 * Nat.log 2 N + 2 ≤ primeSearchBound N := le_max_right _ _
  have hlog : Fits w (Nat.log 2 N + 1) := hB.of_le (by omega)
  unfold bound
  wram_exec [hpn, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs blPa = pN := by subst hx₁; wram_simp [hpn]
  have e₂ : x₁.regs blHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 42) (hj : 27 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ blPa := fun h => by rw [h] at hj; exact absurd hj (by decide)
    have hj1 : j ≠ blHalf := fun h => by rw [h] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  wram_call (NatBitLen.exec hw (x₁.comap (natBank (k := 9) (n := 42) (by norm_num))) (A := N)
    e₂ (by show Holds w x₁.mem (x₁.regs blPa) N; rw [e₁, em]; exact hN)
    (by show Fits w (blockEnd w (x₁.regs blPa) N); rw [e₁]; exact hNf) hlog)
    renamed (natBank_injective _) with y ⟨⟨hout, hmem, -, -⟩, hframe⟩
  obtain ⟨L, hL⟩ : ∃ L, (if N = 0 then 0 else Nat.log 2 N + 1) = L := ⟨_, rfl⟩
  have hout' : y.regs blOut = L := by
    have h : y.regs blOut = if N = 0 then 0 else Nat.log 2 N + 1 := hout
    rw [h, hL]
  have hL1 : L - 1 = Nat.log 2 N := by
    rw [← hL]
    split_ifs with h
    · rw [h, Nat.log_zero_right]
    · omega
  have g (j : Fin 42) (hj : 27 ≤ j.val) : y.regs j = x.regs j := by
    rw [hframe j (natBank_ne _ (by omega)), hx₁j j hj]
  have k_one : y.regs one = 1 := by rw [g one (by decide), hone]
  have k_two : y.regs two = 2 := by rw [g two (by decide), htwo]
  wram_exec [hout', hL1, k_one, k_two]
  refine ⟨?_, by simp only [Data.set_mem, hmem, em], fun j hj hjl hjt hjh => ?_⟩
  · wram_simp
    unfold primeSearchBound
    omega
  · wram_simp
    exact g j hj

/-! #### The scan loop -/

/-- The invariant of the scan before the candidate `k`: the registers keep their roles, memory
below `f` is that of `m₀`, and `found` and `res` record the scan of `2, …, k - 1`. -/
def ScanInv (w N pN f B : ℕ) (m₀ : ℕ → ℕ) (k : ℕ) (y : Data 42) : Prop :=
  y.regs pn = pN ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs frontier = f ∧
    y.regs one = 1 ∧ y.regs lim = B + 2 ∧ (∀ a < f, y.mem a = m₀ a) ∧ 2 ≤ k ∧
    y.regs found = (if (scan N k).isSome then 1 else 0) ∧ y.regs res = (scan N k).getD 0

/-- One candidate keeps the invariant, within `iterTime` instructions. -/
private theorem scan_step {w N pN f B : ℕ} {m₀ : ℕ → ℕ} (hw : 2 ≤ w)
    (hN : Holds w m₀ pN N) (hNf : blockEnd w pN N ≤ f) (hB : primeSearchBound N = B)
    (hfit : Fits w (f + alloc N)) (y : Data 42)
    (hy : ScanInv w N pN f B m₀ (y.regs cand) y) (hlt : y.regs cand < B + 2) :
    ∃ z, ExecWithin w body y z (iterTime (Nat.log 2 N + 1) B) ∧
      ScanInv w N pN f B m₀ (y.regs cand + 1) z ∧ z.regs cand = y.regs cand + 1 := by
  obtain ⟨hpn, hbeta, hhalf, hfr, hone, hlim, hmem, hk2, hfound, hres⟩ := hy
  obtain ⟨k, hk⟩ : ∃ k, y.regs cand = k := ⟨_, rfl⟩
  rw [hk] at hk2 hfound hres hlt ⊢
  unfold alloc at hfit
  rw [hB] at hfit
  have hkfit : Fits w k := hfit.of_le (by omega)
  -- the prime test
  obtain ⟨y₁, h₁, hpt₁, hm₁, hr₁⟩ := testPart_exec hw y hk hkfit
  -- the remainder test
  have hNy₁ : Holds w y₁.mem pN N := by
    rw [hm₁]
    exact hN.of_eqOn fun a _ ha => hmem a (by omega)
  obtain ⟨y₂, h₂, hzr₂, hm₂, hr₂⟩ := remPart_exec hw y₁ (N := N) (pN := pN) (f := f) (k := k)
    (by rw [hr₁ pn (by decide) (by decide), hpn])
    (by rw [hr₁ beta (by decide) (by decide), hbeta])
    (by rw [hr₁ half (by decide) (by decide), hhalf])
    (by rw [hr₁ frontier (by decide) (by decide), hfr])
    (by rw [hr₁ one (by decide) (by decide), hone])
    (by rw [hr₁ cand (by decide) (by decide), hk]) hk2 hNy₁ hNf hkfit
    (hfit.of_le (by omega))
  have g₂ (j : Fin 42) (hj : 27 ≤ j.val) (hjp : j ≠ pt) (hjz : j ≠ zr) (hjt : j ≠ t)
      (hja : j ≠ addr) : y₂.regs j = y.regs j := by
    rw [hr₂ j hj hjz hjt hja, hr₁ j hj hjp]
  -- the update
  obtain ⟨P, hP⟩ : ∃ P, (if primeTest k then 1 else 0) = P := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, (if N % k = 0 then 1 else 0) = Z := ⟨_, rfl⟩
  obtain ⟨Fd, hFd⟩ : ∃ F, (if (scan N k).isSome then 1 else 0) = F := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, (scan N k).getD 0 = R := ⟨_, rfl⟩
  have hP1 : P ≤ 1 := by rw [← hP]; split_ifs <;> omega
  have hZ1 : Z ≤ 1 := by rw [← hZ]; split_ifs <;> omega
  have hF1 : Fd ≤ 1 := by rw [← hFd]; split_ifs <;> omega
  obtain ⟨H, hH⟩ : ∃ H, P - Z - Fd = H := ⟨_, rfl⟩
  have hH1 : H ≤ 1 := by omega
  obtain ⟨hres', hfound'⟩ := update_eq N k hk2
  rw [hP, hZ, hFd, hR, hH] at hres'
  rw [hP, hZ, hFd, hH] at hfound'
  have hle : (scan N (k + 1)).getD 0 ≤ k := Nat.lt_succ_iff.1 (scan_getD_lt N (k + 1) (by omega))
  have hHk : H * k ≤ k := by
    have := Nat.mul_le_mul_right k hH1
    omega
  have hfHk : Fits w (H * k) := hkfit.of_le hHk
  have hfR : Fits w (R + H * k) := hkfit.of_le (by rw [hres']; exact hle)
  have hf1 : Fits w 1 := hkfit.of_le (by omega)
  have hfk1 : Fits w (k + 1) := hfit.of_le (by omega)
  have hy₂pt : y₂.regs pt = P := by
    rw [hr₂ pt (by decide) (by decide) (by decide) (by decide), hpt₁, hP]
  have hy₂zr : y₂.regs zr = Z := by rw [hzr₂, hZ]
  have hy₂found : y₂.regs found = Fd := by
    rw [g₂ found (by decide) (by decide) (by decide) (by decide) (by decide), hfound, hFd]
  have hy₂res : y₂.regs res = R := by
    rw [g₂ res (by decide) (by decide) (by decide) (by decide) (by decide), hres, hR]
  have hy₂cand : y₂.regs cand = k := by
    rw [g₂ cand (by decide) (by decide) (by decide) (by decide) (by decide), hk]
  have hy₂one : y₂.regs one = 1 := by
    rw [g₂ one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  obtain ⟨y₃, h₃, k₃res, k₃found, k₃cand, k₃mem, k₃j⟩ : ∃ y₃, ExecWithin w update y₂ y₃ 6 ∧
      y₃.regs res = R + H * k ∧ y₃.regs found = Fd + H ∧ y₃.regs cand = k + 1 ∧
      y₃.mem = y₂.mem ∧
      ∀ j : Fin 42, j ≠ hit → j ≠ t → j ≠ res → j ≠ found → j ≠ cand → y₃.regs j = y₂.regs j := by
    unfold update
    wram_exec [hy₂pt, hy₂zr, hy₂found, hy₂res, hy₂cand, hy₂one, hH]
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun j h1 h2 h3 h4 h5 => by wram_simp⟩
  have g₃ (j : Fin 42) (hj : 27 ≤ j.val) (hjp : j ≠ pt) (hjz : j ≠ zr) (hjt : j ≠ t)
      (hja : j ≠ addr) (hjh : j ≠ hit) (hjr : j ≠ res) (hjf : j ≠ found) (hjc : j ≠ cand) :
      y₃.regs j = y.regs j := by
    rw [k₃j j hjh hjt hjr hjf hjc, g₂ j hj hjp hjz hjt hja]
  refine ⟨y₃, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, by omega, ?_, ?_⟩, k₃cand⟩
  · unfold body
    refine (h₁.seq (h₂.seq h₃)).mono ?_
    unfold PrimeTestW.time remTime iterTime
    omega
  · rw [g₃ pn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hpn]
  · rw [g₃ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hbeta]
  · rw [g₃ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hhalf]
  · rw [g₃ frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hfr]
  · rw [g₃ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hone]
  · rw [g₃ lim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hlim]
  · rw [k₃mem, hm₂ a ha, hm₁, hmem a ha]
  · rw [k₃found, hfound']
  · rw [k₃res, hres']

/-! #### The search -/

/-- **The smallest prime not dividing `N` on the word RAM.** For `w ≥ 2`, the block of `N` at
`pn` ending at or below the frontier `f`, the radix in `beta`, the half width `w / 2` in `half`,
and `f + alloc N` fitting a word, the program sets `res` to `smallPrime N` (the first prime in
`2, …, primeSearchBound N + 1` not dividing `N`, and `0` if there is none, which happens only for
`N = 0`), within `time N` instructions. It uses the cells `[f, f + alloc N)` as scratch and leaves
the frontier at `f`; memory below `f` and the registers `pn`, `beta` and `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 42) {N f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpn : Holds w x.mem (x.regs pn) N) (hpnf : blockEnd w (x.regs pn) N ≤ f)
    (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w program x y (time N) ∧ y.regs res = smallPrime N ∧
      y.regs frontier = f ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pn = x.regs pn ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨pN, hpN⟩ : ∃ p, x.regs pn = p := ⟨_, rfl⟩
  rw [hpN] at hpn hpnf ⊢
  obtain ⟨B, hB⟩ : ∃ B, primeSearchBound N = B := ⟨_, rfl⟩
  have hB1 : 289 ≤ B := hB ▸ le_max_left _ _
  have hfB : Fits w (B + 2) := hfit.of_le (by unfold alloc; rw [hB]; omega)
  have h1 : Fits w 1 := hfB.of_le (by omega)
  have h2 : Fits w 2 := hfB.of_le (by omega)
  unfold program time
  rw [hB]
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs pn = pN := by subst hx₁; wram_simp [hpN]
  have e₂ : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₃ : x₁.regs one = 1 := by subst hx₁; wram_simp
  have e₄ : x₁.regs two = 2 := by subst hx₁; wram_simp
  have e₅ : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₆ : x₁.regs frontier = f := by subst hx₁; wram_simp [hf]
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (bound_exec hw x₁ (N := N) e₁ e₂ e₃ e₄ (by rw [em₁]; exact hpn)
    (hfit.of_le (by omega)) (by rw [hB]; exact hfB))
    with x₂ ⟨hlim₂, hm₂, hr₂⟩
  have k₂lim : x₂.regs lim = B + 2 := by rw [hlim₂, hB]
  wram_exec
  refine WP.name fun x₃ hx₃ => ?_
  have hc₃ : x₃.regs cand = 2 := by subst hx₃; wram_simp
  have hI : ScanInv w N pN f B x.mem (x₃.regs cand) x₃ := by
    rw [hc₃]
    subst hx₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a _ => ?_, le_rfl, ?_, ?_⟩
    · wram_simp
      rw [hr₂ pn (by decide) (by decide) (by decide) (by decide), e₁]
    · wram_simp
      rw [hr₂ beta (by decide) (by decide) (by decide) (by decide), e₅]
    · wram_simp
      rw [hr₂ half (by decide) (by decide) (by decide) (by decide), e₂]
    · wram_simp
      rw [hr₂ frontier (by decide) (by decide) (by decide) (by decide), e₆]
    · wram_simp
      rw [hr₂ one (by decide) (by decide) (by decide) (by decide), e₃]
    · wram_simp
      exact k₂lim
    · simp only [Data.set_mem]
      rw [hm₂, em₁]
    · wram_simp
      simp [scan_two]
    · wram_simp
      simp [scan_two]
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := cand) (limit := lim) (N := B + 2)
    (T := iterTime (Nat.log 2 N + 1) B) (body := body)
    (ScanInv w N pN f B x.mem) (fun y hy => hy.2.2.2.2.2.1)
    (fun y hy hk => scan_step hw hpn hpnf hB hfit y hy hk) (by rw [hc₃]; omega) hI
  rw [hc₃, Nat.add_sub_cancel] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hypn, hybeta, hyhalf, hyfr, -, -, hymem, -, -, hyres⟩ := hyI
  refine ⟨?_, ?_, hyfr, hymem, hypn, hybeta, hyhalf⟩
  · unfold NatBitLen.time
    omega
  · rw [hyres, ← hB, scan_getD_bound]

/-- **The smallest prime not dividing `N`** on any injectively chosen registers; the registers
outside the bank are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 42 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {N f : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpn : Holds w x.mem (x.regs (g pn)) N)
    (hpnf : blockEnd w (x.regs (g pn)) N ≤ f) (hfit : Fits w (f + alloc N)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N) ∧ y.regs (g res) = smallPrime N ∧
      y.regs (g frontier) = f ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pn) = x.regs (g pn) ∧ y.regs (g beta) = radix w ∧
      y.regs (g half) = w / 2 ∧ ∀ i, (∀ j, g j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h1, h2, h3, h4, h5, h6⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpn hpnf hfit)
  exact ⟨y, hy, h1, h2, h3, h4, h5, h6, hframe⟩

/-! #### Polynomial bounds -/

/-- `primeSearchBound N ≤ 2 ⌊log₂ N⌋ + 289`. -/
theorem primeSearchBound_le (N : ℕ) : primeSearchBound N ≤ 2 * Nat.log 2 N + 289 := by
  unfold primeSearchBound
  omega

/-- **The cells are polynomial in the bit length**: `alloc N ≤ (⌊log₂ N⌋ + 300)²`. -/
theorem alloc_le (N : ℕ) : alloc N ≤ (Nat.log 2 N + 300) ^ 2 := by
  unfold alloc
  have hB := primeSearchBound_le N
  obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 N = L := ⟨_, rfl⟩
  rw [hL] at hB ⊢
  nlinarith

/-- **The instructions are polynomial in the bit length**: `time N ≤ 150 (⌊log₂ N⌋ + 300)³`. -/
theorem time_le (N : ℕ) : time N ≤ 150 * (Nat.log 2 N + 300) ^ 3 := by
  unfold time iterTime
  have hB := primeSearchBound_le N
  obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 N = L := ⟨_, rfl⟩
  obtain ⟨B, hB'⟩ : ∃ B, primeSearchBound N = B := ⟨_, rfl⟩
  rw [hL, hB'] at hB ⊢
  have h1 : 6 * B + (L + 1) * (70 * (L + 1) + 370) + 110 + 2 ≤ 70 * (L + 300) ^ 2 := by
    nlinarith
  have h2 : B * (6 * B + (L + 1) * (70 * (L + 1) + 370) + 110 + 2) ≤
      (2 * (L + 300)) * (70 * (L + 300) ^ 2) := Nat.mul_le_mul (by omega) h1
  nlinarith

end SmallPrimeW

end ShortestVectorLIP.WordRAM
