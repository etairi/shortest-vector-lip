import SingleExponentialLIP.WordRAM.Bignum.Compare
import SingleExponentialLIP.WordRAM.Bignum.Sub
import SingleExponentialLIP.WordRAM.Bignum.Shift

/-!
# The greatest common divisor of multi-word natural numbers on the word RAM

`NatGcd.program` computes `Nat.gcd A B` for the multi-word natural numbers of
`SingleExponentialLIP.WordRAM.Holds` by the binary gcd algorithm (Stein's algorithm), and writes it
as a fresh canonical block at the frontier `f`, following the allocation discipline of
`Bignum/Basic.lean`. Rationals are stored in lowest terms (`RatAt`; the heights of Section 2.1 of
the paper are defined in lowest terms), and reducing a fraction needs the gcd of its numerator and
denominator, so this routine belongs to the exact arithmetic of Lemma 1 and of the bit-cost bound
of Theorem 3. No numbered statement of the paper is proved here.

The routine is composite: it runs the built routines `NatCopy`, `NatCmp` (`Compare.lean`),
`NatSub` (`Sub.lean`), `NatShr1`, `NatShl1` and `NatTestBit` (`Shift.lean`) on its low registers
`0, …, 15` (`NatGcd.low`, `Code.rename`) and uses their `exec_rename` specifications without
re-proving them. Each call is wrapped with the copies of its arguments and results
(`NatGcd.halve`, `NatGcd.dbl`, `NatGcd.parity`, `NatGcd.compare`, `NatGcd.subtract`,
`NatGcd.copyOut`), as in `Bignum/DivMod.lean`.

## Algorithm

1. If `A = 0` the result is a copy of `B`, and if `B = 0` a copy of `A`; both are tested on the
   length cells, and the copy is `NatCopy`.
2. Otherwise reserve the `ℓ_A + 1` cells `[f, F₀)`, `F₀ = f + ℓ_A + 1`, for the result, which has
   at most `ℓ_A` digits. Start from `a = A`, `b = B` and `k = 0`, and while `a` and `b` are both
   even (bit `0`, `NatTestBit`), halve both (`NatShr1`) and count `k` (`NatGcd.twoStep`). Then
   `a = A / 2^k`, `b = B / 2^k`, `gcd A B = gcd a b · 2^k`, and `a` or `b` is odd.
3. If `a` is even, exchange the pointers, so that `a` is odd.
4. While `b ≠ 0` (`NatGcd.oddStep`): if `b` is even, halve it (`gcd a (b / 2) = gcd a b` for odd
   `a`, `NatGcd.gcd_div_two`); otherwise compare the two (`NatCmp`), exchange the pointers if
   `a > b`, and replace `b` by `b - a` (`NatSub`, `Nat.gcd_sub_self_right`), which is even. At the
   end `b = 0` and `a · 2^k = gcd A B`.
5. Double `a` `k` times (`NatShl1`, `NatGcd.dblStep`).
6. Copy the block of `a · 2^k` down to the reserved cells at `f` (`NatGcd.moveDown`) and set the
   frontier to the end of the copy, which releases the scratch cells.

Step 3 replaces the loop "while `a` is even, halve `a`" of the textbook formulation by one
exchange: the even number is then halved in the first rounds of step 4, so the halvings are the
same. Step 4 is the textbook double loop ("while `b` is even, halve `b`; order the pair;
subtract") flattened into one loop that either halves or subtracts.

## Termination, cost and allocation

The loops run with a ghost state, the numbers stored in the blocks (`NatGcd.loop_ghost`). Their
measures are `log₂ A - k` for step 2; `oddMeasure a b = 2 (log₂ a + log₂ b) + b % 2` for step 4,
which halving an even `b ≥ 2` lowers by at least one, and so does a subtraction, which keeps
`log₂ a + log₂ b` from rising and makes `b` even; and `k` for step 5. So the loops run at most
`log₂ A`, `2 (log₂ A + log₂ B) + 1` and `log₂ A` rounds, at most `4 n` in all for
`n = log₂ A + log₂ B + 2`. Every number in use is at most `max A B` (in step 5 at most
`gcd A B ≤ A`), so it has at most `d = ℓ_A + ℓ_B` digits, and one round runs within
`bodyTime d = 56 d + 80` instructions and allocates at most `cells d = d + 2` fresh cells. This
gives `time n d = 4 n (56 d + 82)` and `alloc n d = 4 n (d + 2) + d + 1`, which depend on `w` only
through the digit counts.

## Implementation notes

* The result must start at `f`, but every built routine writes at its frontier and reads only
  blocks below it, so the last doubling ends above all scratch cells. The routine therefore
  reserves `[f, F₀)` first and at the end copies the result down with its own loop
  `NatGcd.moveDown`: `NatCopy` requires its source below its frontier. Every block in use lies
  below `f` (the inputs) or at or above `F₀` (`NatGcd.Placed`), so the copy does not overlap its
  source.
* `NatTestBit` needs the half width `w / 2` in the register `half`.
* The only width hypotheses are `2 ≤ w` and `Fits w (f + alloc n d)`: the counter `k ≤ log₂ A`
  and every address are below `f + alloc n d`, so no bound on the bit lengths is assumed.
* The program has `32` registers. The subroutines use the low registers `0, …, 15`; the
  registers `16, …, 31` of the routine lie outside every subroutine bank, so the calls leave them
  unchanged.

## Main definitions

* `NatGcd.program`, `NatGcd.time`, `NatGcd.alloc`: the binary gcd and its bounds.
* `NatGcd.twoStep`, `NatGcd.oddStep`, `NatGcd.dblStep`, `NatGcd.moveDown`: the rounds of the three
  loops, and the final copy.
* `NatGcd.TwoInv`, `NatGcd.OddInv`, `NatGcd.DblInv`: the loop invariants, built from
  `NatGcd.Fixed` (the registers and memory every phase keeps) and `NatGcd.Placed` (a block in use).

## Main results

* `NatGcd.exec`, `NatGcd.exec_rename`: `Nat.gcd A B` as a fresh canonical block at the frontier.
* `NatGcd.main_exec`: the case `A > 0`, with the frontier exactly at the end of the result.
* `NatGcd.loop_ghost`: the loop rule with a ghost state carrying the measure.
* `NatGcd.moveDown_exec`: copying a block to the reserved cells below it.
* `NatGcd.gcd_div_two`, `NatGcd.log_div_two`: the arithmetic of a halving.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace NatGcd

/-! ### Arithmetic -/

/-- An odd number is coprime to `2`. -/
theorem coprime_two_of_odd {a : ℕ} (ha : a % 2 = 1) : Nat.Coprime 2 a := by
  unfold Nat.Coprime
  rw [Nat.gcd_rec, ha, Nat.gcd_one_left]

/-- Halving an even second argument keeps the gcd with an odd first argument. -/
theorem gcd_div_two {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 0) :
    Nat.gcd a (b / 2) = Nat.gcd a b := by
  have h := (coprime_two_of_odd ha).gcd_mul_left_cancel_right (b / 2)
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hb)] at h
  exact h.symm

/-- Halving lowers `Nat.log 2` by one, from `2` on. -/
theorem log_div_two {b : ℕ} (hb : 2 ≤ b) : Nat.log 2 (b / 2) + 1 = Nat.log 2 b := by
  rw [Nat.log_div_base]
  have := Nat.log_pos (b := 2) (by norm_num) hb
  omega

/-- Bit `0` is the parity. -/
theorem ite_testBit_zero (N : ℕ) : (if N.testBit 0 then 1 else 0) = N % 2 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one N with h | h <;> simp [h]

/-- A number at most `max A B` has at most `ℓ_A + ℓ_B` digits. -/
theorem digitLen_le_add {w A B N : ℕ} (h : N ≤ max A B) :
    digitLen w N ≤ digitLen w A + digitLen w B := by
  rcases le_total A B with hAB | hAB
  · have := digitLen_mono (w := w) (h.trans (max_eq_right hAB).le)
    omega
  · have := digitLen_mono (w := w) (h.trans (max_eq_left hAB).le)
    omega

/-! ### Registers -/

/-- The subroutines run on the low registers `0, …, k - 1` (`k ≤ 16`). -/
def low {k : ℕ} (hk : k ≤ 16) : Fin k → Fin 32 := Fin.castLE (by omega)

/-- The low bank is injective. -/
theorem low_injective {k : ℕ} (hk : k ≤ 16) : (low hk).Injective := Fin.castLE_injective _

/-- A register `≥ 16` lies outside every subroutine bank. -/
theorem low_ne {k : ℕ} (hk : k ≤ 16) {j : Fin 32} (hj : 16 ≤ j.val) (i : Fin k) :
    low hk i ≠ j := fun h => by
  have := congrArg Fin.val h
  dsimp [low] at this
  omega

/-- Low register `0`. -/
abbrev s0 : Fin 32 := 0
/-- Low register `1`. -/
abbrev s1 : Fin 32 := 1
/-- Low register `2`. -/
abbrev s2 : Fin 32 := 2
/-- Low register `3`. -/
abbrev s3 : Fin 32 := 3
/-- Low register `4`. -/
abbrev s4 : Fin 32 := 4
/-- Low register `5`. -/
abbrev s5 : Fin 32 := 5
/-- The address of the block of `A` (preserved). -/
abbrev pa : Fin 32 := 16
/-- The address of the block of `B` (preserved). -/
abbrev pb : Fin 32 := 17
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 32 := 18
/-- The half width `w / 2` (preserved), for `NatTestBit`. -/
abbrev half : Fin 32 := 19
/-- The frontier: the first free address. -/
abbrev frontier : Fin 32 := 20
/-- The result: the address of the gcd block, the initial frontier. -/
abbrev res : Fin 32 := 21
/-- The address of the current first number `a`. -/
abbrev ua : Fin 32 := 22
/-- The address of the current second number `b`. -/
abbrev ub : Fin 32 := 23
/-- The number `k` of factors `2` removed from both numbers. -/
abbrev kc : Fin 32 := 24
/-- The parity of `a`. -/
abbrev bA : Fin 32 := 25
/-- The parity of `b`. -/
abbrev bB : Fin 32 := 26
/-- The sum of the parities. -/
abbrev sb : Fin 32 := 27
/-- A digit count: of `A`, of `B`, then of `b`, then of the result. -/
abbrev len : Fin 32 := 28
/-- Constant one. -/
abbrev one : Fin 32 := 29
/-- Constant zero. -/
abbrev zero : Fin 32 := 30
/-- Scratch: the reservation, and the swap. -/
abbrev tmp : Fin 32 := 31

/-- A register `≥ 16` differs from every low register. -/
theorem ne_low {j : Fin 32} (hj : 16 ≤ j.val) {i : Fin 32} (hi : i.val < 16) : j ≠ i :=
  fun h => by subst h; omega

/-! ### Calls -/

/-- `NatShr1` on the low registers. -/
def callShr1 : Code .standard 32 := NatShr1.program.rename (low (by norm_num))

/-- `NatShl1` on the low registers. -/
def callShl1 : Code .standard 32 := NatShl1.program.rename (low (by norm_num))

/-- `NatTestBit` on the low registers. -/
def callTestBit : Code .standard 32 := NatTestBit.program.rename (low (by norm_num))

/-- `NatCmp` on the low registers. -/
def callCmp : Code .standard 32 := NatCmp.program.rename (low (by norm_num))

/-- `NatSub` on the low registers. -/
def callSub : Code .standard 32 := NatSub.program.rename (low (by norm_num))

/-- `NatCopy` on the low registers. -/
def callCopy : Code .standard 32 := NatCopy.program.rename (low (by norm_num))

/-- Halve the number at `p` into a fresh block at the frontier, and point `p` at it. -/
def halve (p : Fin 32) : Code .standard 32 :=
  ram[ s0 ← p; s1 ← beta; s2 ← frontier; ⟪callShr1⟫; p ← s3; frontier ← s2 ]

/-- Double the number at `p` into a fresh block at the frontier, and point `p` at it. -/
def dbl (p : Fin 32) : Code .standard 32 :=
  ram[ s0 ← p; s1 ← beta; s2 ← frontier; ⟪callShl1⟫; p ← s3; frontier ← s2 ]

/-- Put the parity of the number at `p` (its bit `0`) into `d`. -/
def parity (p d : Fin 32) : Code .standard 32 :=
  ram[ s0 ← p; s1 ← half; s2 ← #0; ⟪callTestBit⟫; d ← s3 ]

/-- Compare the numbers at `ua` and `ub`, with the answer in `s4`. -/
def compare : Code .standard 32 := ram[ s0 ← ua; s1 ← ub; ⟪callCmp⟫ ]

/-- Subtract the number at `ua` from the number at `ub` into a fresh block at the frontier, and
point `ub` at it. -/
def subtract : Code .standard 32 :=
  ram[ s0 ← frontier; s2 ← ub; s3 ← ua; s4 ← beta; ⟪callSub⟫; ub ← s1; frontier ← s0 ]

/-- Copy the number at `p` into a fresh block at the frontier, and point `res` at it. -/
def copyOut (p : Fin 32) : Code .standard 32 :=
  ram[ s0 ← p; s1 ← beta; s2 ← frontier; ⟪callCopy⟫; res ← s3; frontier ← s2 ]

/-- Exchange the pointers `ua` and `ub`. -/
def swap : Code .standard 32 := ram[ tmp ← ua; ua ← ub; ub ← tmp ]

/-- **Halving.** `halve p` writes `N / 2` as a fresh block at the frontier `F` for the number `N`
at `p`, points `p` at it and advances the frontier past it. Memory below `F` and the registers
`≥ 16` other than `p` and the frontier are unchanged. -/
theorem halve_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 32) {p : Fin 32} (hp : 16 ≤ p.val)
    (hpf : p ≠ frontier) {N F : ℕ} (hbeta : x.regs beta = radix w)
    (hF : x.regs frontier = F) (hN : Holds w x.mem (x.regs p) N)
    (hNF : blockEnd w (x.regs p) N ≤ F) (hfit : Fits w (F + NatShr1.alloc (digitLen w N))) :
    ∃ y, ExecWithin w (halve p) x y (NatShr1.time (digitLen w N) + 5) ∧
      y.regs p = F ∧ Holds w y.mem F (N / 2) ∧ blockEnd w F (N / 2) ≤ y.regs frontier ∧
      y.regs frontier ≤ F + NatShr1.alloc (digitLen w N) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 32, 16 ≤ j.val → j ≠ p → j ≠ frontier → y.regs j = x.regs j := by
  have h0p : s0 ≠ p := (ne_low hp (by decide)).symm
  have h1p : s1 ≠ p := (ne_low hp (by decide)).symm
  have h2p : s2 ≠ p := (ne_low hp (by decide)).symm
  have h3p : s3 ≠ p := (ne_low hp (by decide)).symm
  unfold halve
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁0 : x₁.regs s0 = x.regs p := by subst hx₁; wram_simp
  have hx₁1 : x₁.regs s1 = radix w := by subst hx₁; wram_simp [hbeta]
  have hx₁2 : x₁.regs s2 = F := by subst hx₁; wram_simp [hF]
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 32) (hj : 16 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ s0 := ne_low hj (by decide)
    have hj1 : j ≠ s1 := ne_low hj (by decide)
    have hj2 : j ≠ s2 := ne_low hj (by decide)
    subst hx₁; wram_simp
  unfold callShr1
  obtain ⟨y, hy, hres, hH, hlo, hhi, hmem, -, -, hframe⟩ :=
    NatShr1.exec_rename (low (k := 16) le_rfl) (low_injective _) hw x₁ (A := N) (f := F)
      hx₁1 hx₁2 (by show Holds w x₁.mem (x₁.regs s0) N; rw [hx₁m, hx₁0]; exact hN)
      (by show blockEnd w (x₁.regs s0) N ≤ F; rw [hx₁0]; exact hNF) hfit
  change y.regs s3 = F at hres
  change blockEnd w F (N / 2) ≤ y.regs s2 at hlo
  change y.regs s2 ≤ F + NatShr1.alloc (digitLen w N) at hhi
  refine WP.of_execWithin hy ?_
  wram_exec [hres]
  refine ⟨by wram_simp, by simpa only [Data.set_mem] using hH, by wram_simp; exact hlo,
    by wram_simp; exact hhi, fun c hc => ?_, fun j hj hjp hjf => ?_⟩
  · simp only [Data.set_mem]
    rw [hmem c hc, hx₁m]
  · wram_simp
    rw [hframe j (fun k => low_ne _ hj k), hx₁j j hj]

/-- **Doubling.** `dbl p` writes `2 N` as a fresh block at the frontier `F` for the number `N` at
`p`, points `p` at it and advances the frontier past it. Memory below `F` and the registers `≥ 16`
other than `p` and the frontier are unchanged. -/
theorem dbl_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 32) {p : Fin 32} (hp : 16 ≤ p.val)
    (hpf : p ≠ frontier) {N F : ℕ} (hbeta : x.regs beta = radix w)
    (hF : x.regs frontier = F) (hN : Holds w x.mem (x.regs p) N)
    (hNF : blockEnd w (x.regs p) N ≤ F) (hfit : Fits w (F + NatShl1.alloc (digitLen w N))) :
    ∃ y, ExecWithin w (dbl p) x y (NatShl1.time (digitLen w N) + 5) ∧
      y.regs p = F ∧ Holds w y.mem F (2 * N) ∧ blockEnd w F (2 * N) ≤ y.regs frontier ∧
      y.regs frontier ≤ F + NatShl1.alloc (digitLen w N) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 32, 16 ≤ j.val → j ≠ p → j ≠ frontier → y.regs j = x.regs j := by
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
  have hx₁j (j : Fin 32) (hj : 16 ≤ j.val) : x₁.regs j = x.regs j := by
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
    by wram_simp; exact hhi, fun c hc => ?_, fun j hj hjp hjf => ?_⟩
  · simp only [Data.set_mem]
    rw [hmem c hc, hx₁m]
  · wram_simp
    rw [hframe j (fun k => low_ne _ hj k), hx₁j j hj]

/-- **Parity.** `parity p d` puts `N % 2` into `d` for the number `N` at `p`, without changing
memory or the registers `≥ 16` other than `d`. -/
theorem parity_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 32) {p d : Fin 32} (hd : 16 ≤ d.val) {N : ℕ}
    (hhalf : x.regs half = w / 2) (hN : Holds w x.mem (x.regs p) N)
    (hNf : Fits w (blockEnd w (x.regs p) N)) :
    ∃ y, ExecWithin w (parity p d) x y (NatTestBit.time + 4) ∧
      y.regs d = N % 2 ∧ y.mem = x.mem ∧
      ∀ j : Fin 32, 16 ≤ j.val → j ≠ d → y.regs j = x.regs j := by
  have h3d : s3 ≠ d := (ne_low hd (by decide)).symm
  unfold parity
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁0 : x₁.regs s0 = x.regs p := by subst hx₁; wram_simp
  have hx₁1 : x₁.regs s1 = w / 2 := by subst hx₁; wram_simp [hhalf]
  have hx₁2 : x₁.regs s2 = 0 := by subst hx₁; wram_simp
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 32) (hj : 16 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ s0 := ne_low hj (by decide)
    have hj1 : j ≠ s1 := ne_low hj (by decide)
    have hj2 : j ≠ s2 := ne_low hj (by decide)
    subst hx₁; wram_simp
  unfold callTestBit
  obtain ⟨y, hy, hbit, hmem, -, -, -, hframe⟩ :=
    NatTestBit.exec_rename (low (k := 11) (by norm_num)) (low_injective _) hw x₁ (A := N)
      hx₁1 (by show Fits w (x₁.regs s2); rw [hx₁2]; exact fits_zero w)
      (by show Holds w x₁.mem (x₁.regs s0) N; rw [hx₁m, hx₁0]; exact hN)
      (by show Fits w (blockEnd w (x₁.regs s0) N); rw [hx₁0]; exact hNf)
  change y.regs s3 = if N.testBit (x₁.regs s2) then 1 else 0 at hbit
  rw [hx₁2, ite_testBit_zero] at hbit
  refine WP.of_execWithin hy ?_
  wram_exec [hbit]
  refine ⟨by wram_simp, by simp only [Data.set_mem, hmem, hx₁m], fun j hj hjd => ?_⟩
  wram_simp
  rw [hframe j (fun k => low_ne _ hj k), hx₁j j hj]

/-- **Comparison.** `compare` puts `0`, `1` or `2` into `s4` for `a < b`, `a = b` and `a > b`, for
the numbers `a` at `ua` and `b` at `ub`, without changing memory or the registers `≥ 16`. -/
theorem compare_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 32) {a b : ℕ}
    (ha : Holds w x.mem (x.regs ua) a) (hb : Holds w x.mem (x.regs ub) b)
    (haf : Fits w (blockEnd w (x.regs ua) a)) (hbf : Fits w (blockEnd w (x.regs ub) b)) :
    ∃ y, ExecWithin w compare x y (NatCmp.time (digitLen w a) (digitLen w b) + 2) ∧
      y.regs s4 = (if a < b then 0 else if a = b then 1 else 2) ∧ y.mem = x.mem ∧
      ∀ j : Fin 32, 16 ≤ j.val → y.regs j = x.regs j := by
  unfold compare
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁0 : x₁.regs s0 = x.regs ua := by subst hx₁; wram_simp
  have hx₁1 : x₁.regs s1 = x.regs ub := by subst hx₁; wram_simp
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 32) (hj : 16 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ s0 := ne_low hj (by decide)
    have hj1 : j ≠ s1 := ne_low hj (by decide)
    subst hx₁; wram_simp
  unfold callCmp
  obtain ⟨y, hy, hord, hmem, -, -, -, -, hframe⟩ :=
    NatCmp.exec_rename (low (k := 12) (by norm_num)) (low_injective _) hw x₁ (A := a) (B := b)
      (by show Holds w x₁.mem (x₁.regs s0) a; rw [hx₁m, hx₁0]; exact ha)
      (by show Holds w x₁.mem (x₁.regs s1) b; rw [hx₁m, hx₁1]; exact hb)
      (by show Fits w (blockEnd w (x₁.regs s0) a); rw [hx₁0]; exact haf)
      (by show Fits w (blockEnd w (x₁.regs s1) b); rw [hx₁1]; exact hbf)
  change y.regs s4 = _ at hord
  refine WP.of_execWithin hy ⟨by omega, hord, by rw [hmem, hx₁m], fun j hj => ?_⟩
  rw [hframe j (fun k => low_ne _ hj k), hx₁j j hj]

/-- **Subtraction.** For `a ≤ b`, `subtract` writes `b - a` as a fresh block at the frontier `F`,
for the numbers `a` at `ua` and `b` at `ub`, points `ub` at it and advances the frontier past it.
Memory below `F` and the registers `≥ 16` other than `ub` and the frontier are unchanged. -/
theorem subtract_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 32) {a b F : ℕ}
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F)
    (hb : Holds w x.mem (x.regs ub) b) (hbF : blockEnd w (x.regs ub) b ≤ F)
    (ha : Holds w x.mem (x.regs ua) a) (haF : blockEnd w (x.regs ua) a ≤ F) (hab : a ≤ b)
    (hfit : Fits w (F + NatSub.alloc (digitLen w b) (digitLen w a))) :
    ∃ y, ExecWithin w subtract x y (NatSub.time (digitLen w b) (digitLen w a) + 6) ∧
      y.regs ub = F ∧ Holds w y.mem F (b - a) ∧ blockEnd w F (b - a) ≤ y.regs frontier ∧
      y.regs frontier ≤ F + NatSub.alloc (digitLen w b) (digitLen w a) ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ j : Fin 32, 16 ≤ j.val → j ≠ ub → j ≠ frontier → y.regs j = x.regs j := by
  unfold subtract
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁0 : x₁.regs s0 = F := by subst hx₁; wram_simp [hF]
  have hx₁2 : x₁.regs s2 = x.regs ub := by subst hx₁; wram_simp
  have hx₁3 : x₁.regs s3 = x.regs ua := by subst hx₁; wram_simp
  have hx₁4 : x₁.regs s4 = radix w := by subst hx₁; wram_simp [hbeta]
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 32) (hj : 16 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ s0 := ne_low hj (by decide)
    have hj2 : j ≠ s2 := ne_low hj (by decide)
    have hj3 : j ≠ s3 := ne_low hj (by decide)
    have hj4 : j ≠ s4 := ne_low hj (by decide)
    subst hx₁; wram_simp
  unfold callSub
  obtain ⟨y, hy, hres, hH, hlo, hhi, hmem, -, -, -, hframe⟩ :=
    NatSub.exec_rename (low (k := 16) le_rfl) (low_injective _) hw x₁ (A := b) (B := a) (f := F)
      hx₁4 hx₁0 (by show Holds w x₁.mem (x₁.regs s2) b; rw [hx₁m, hx₁2]; exact hb)
      (by show blockEnd w (x₁.regs s2) b ≤ F; rw [hx₁2]; exact hbF)
      (by show Holds w x₁.mem (x₁.regs s3) a; rw [hx₁m, hx₁3]; exact ha)
      (by show blockEnd w (x₁.regs s3) a ≤ F; rw [hx₁3]; exact haF) hab hfit
  change y.regs s1 = F at hres
  change blockEnd w F (b - a) ≤ y.regs s0 at hlo
  change y.regs s0 ≤ F + NatSub.alloc (digitLen w b) (digitLen w a) at hhi
  refine WP.of_execWithin hy ?_
  wram_exec [hres]
  refine ⟨by wram_simp, by simpa only [Data.set_mem] using hH, by wram_simp; exact hlo,
    by wram_simp; exact hhi, fun c hc => ?_, fun j hj hjr hjf => ?_⟩
  · simp only [Data.set_mem]
    rw [hmem c hc, hx₁m]
  · wram_simp
    rw [hframe j (fun k => low_ne _ hj k), hx₁j j hj]

/-- **Copy.** `copyOut p` writes a copy of the number `N` at `p` as a fresh block at the frontier
`F`, points `res` at it and advances the frontier past it. Memory below `F` and the registers
`≥ 16` other than `res` and the frontier are unchanged. -/
theorem copyOut_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 32) {p : Fin 32} {N F : ℕ}
    (hbeta : x.regs beta = radix w) (hF : x.regs frontier = F)
    (hN : Holds w x.mem (x.regs p) N) (hNF : blockEnd w (x.regs p) N ≤ F)
    (hfit : Fits w (F + NatCopy.alloc (digitLen w N))) :
    ∃ y, ExecWithin w (copyOut p) x y (NatCopy.time (digitLen w N) + 5) ∧
      y.regs res = F ∧ Holds w y.mem F N ∧ blockEnd w F N ≤ y.regs frontier ∧
      y.regs frontier ≤ F + NatCopy.alloc (digitLen w N) ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ j : Fin 32, 16 ≤ j.val → j ≠ res → j ≠ frontier → y.regs j = x.regs j := by
  unfold copyOut
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁0 : x₁.regs s0 = x.regs p := by subst hx₁; wram_simp
  have hx₁1 : x₁.regs s1 = radix w := by subst hx₁; wram_simp [hbeta]
  have hx₁2 : x₁.regs s2 = F := by subst hx₁; wram_simp [hF]
  have hx₁m : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁j (j : Fin 32) (hj : 16 ≤ j.val) : x₁.regs j = x.regs j := by
    have hj0 : j ≠ s0 := ne_low hj (by decide)
    have hj1 : j ≠ s1 := ne_low hj (by decide)
    have hj2 : j ≠ s2 := ne_low hj (by decide)
    subst hx₁; wram_simp
  unfold callCopy
  obtain ⟨y, hy, hres, hH, hlo, hhi, hmem, -, -, hframe⟩ :=
    NatCopy.exec_rename (low (k := 11) (by norm_num)) (low_injective _) hw x₁ (A := N) (f := F)
      hx₁1 hx₁2 (by show Holds w x₁.mem (x₁.regs s0) N; rw [hx₁m, hx₁0]; exact hN)
      (by show blockEnd w (x₁.regs s0) N ≤ F; rw [hx₁0]; exact hNF) hfit
  change y.regs s3 = F at hres
  change blockEnd w F N ≤ y.regs s2 at hlo
  change y.regs s2 ≤ F + NatCopy.alloc (digitLen w N) at hhi
  refine WP.of_execWithin hy ?_
  wram_exec [hres]
  refine ⟨by wram_simp, by simpa only [Data.set_mem] using hH, by wram_simp; exact hlo,
    by wram_simp; exact hhi, fun c hc => ?_, fun j hj hjr hjf => ?_⟩
  · simp only [Data.set_mem]
    rw [hmem c hc, hx₁m]
  · wram_simp
    rw [hframe j (fun k => low_ne _ hj k), hx₁j j hj]

/-- **Exchange.** `swap` exchanges `ua` and `ub` through `tmp`, without changing memory. -/
theorem swap_exec {w : ℕ} (x : Data 32) :
    ∃ y, ExecWithin w swap x y 3 ∧ y.regs ua = x.regs ub ∧ y.regs ub = x.regs ua ∧
      y.mem = x.mem ∧ ∀ j : Fin 32, j ≠ ua → j ≠ ub → j ≠ tmp → y.regs j = x.regs j := by
  unfold swap
  wram_exec
  exact ⟨by wram_simp, by wram_simp, rfl, fun j h1 h2 h3 => by wram_simp⟩

/-- **Conditional exchange.** The branch `if i < j then [swap] else [tmp ← ua]` exchanges `ua`
and `ub` exactly when `regs i < regs j`, within `4` instructions, without changing memory. -/
theorem condSwap_exec {w : ℕ} (x : Data 32) (i j : Fin 32) :
    ∃ y, ExecWithin w (.branch (.lt i j) swap (ram[ tmp ← ua ])) x y 4 ∧
      (x.regs i < x.regs j → y.regs ua = x.regs ub ∧ y.regs ub = x.regs ua) ∧
      (¬x.regs i < x.regs j → y.regs ua = x.regs ua ∧ y.regs ub = x.regs ub) ∧
      y.mem = x.mem ∧ ∀ k : Fin 32, k ≠ ua → k ≠ ub → k ≠ tmp → y.regs k = x.regs k := by
  by_cases hc : x.regs i < x.regs j
  · obtain ⟨y, hy, h1, h2, h3, h4⟩ := swap_exec (w := w) x
    exact ⟨y, ExecWithin.branch_pos hc hy, fun _ => ⟨h1, h2⟩, fun h => absurd hc h, h3, h4⟩
  · refine ⟨x.set tmp (x.regs ua),
      (ExecWithin.branch_neg (show ¬(Cond.lt i j).Holds x from hc) ExecWithin.copy).mono
        (by omega),
      fun h => absurd h hc, fun _ => ⟨?_, ?_⟩, rfl, fun k _ _ h3 => ?_⟩
    · exact Data.set_regs_of_ne (by decide) _
    · exact Data.set_regs_of_ne (by decide) _
    · exact Data.set_regs_of_ne h3 _

/-- Addition of two registers, within one instruction. -/
theorem exec_add {w : ℕ} (x : Data 32) (d i j : Fin 32) (h : Fits w (x.regs i + x.regs j)) :
    ExecWithin w (ram[ d ← i + j ]) x (x.set d (x.regs i + x.regs j)) 1 :=
  ExecWithin.bin (f := .add) h

/-- Truncated subtraction of two registers, within one instruction. -/
theorem exec_sub {w : ℕ} (x : Data 32) (d i j : Fin 32) (h : Fits w (x.regs i - x.regs j)) :
    ExecWithin w (ram[ d ← i - j ]) x (x.set d (x.regs i - x.regs j)) 1 :=
  ExecWithin.bin (f := .sub) h

/-! ### Moving the result down -/

/-- Copy the cell at `s0 + s3` to `s1 + s3`, and advance `s3`. -/
def moveBody : Code .standard 32 := ram[
  s4 ← s0 + s3; s5 ← *s4; s4 ← s1 + s3; *s4 ← s5; s3 ← s3 + one ]

/-- Copy the block at `ua` to the address in `res`, cell by cell from the lowest, and set the
frontier to the end of the copy. -/
def moveDown : Code .standard 32 := ram[
  s0 ← ua; s1 ← res; len ← *ua; s2 ← len + one; s3 ← #0;
  while s3 < s2 do [ ⟪moveBody⟫ ];
  frontier ← s1 + s2 ]

/-- **Moving a block.** For the block of `G` at the address `p` in `ua`, disjoint from the
`ℓ_G + 1` cells at the address `f` in `res`, `moveDown` copies it to `f` and sets the frontier to
the end of the copy, within `7 ℓ_G + 15` instructions. The source may lie above `f`, which
`NatCopy` does not allow (cslib-frontier's `ArrayCopy.exec_of_separated_or_eq` does, but its
module is not in the shared build). Memory below `f` and the registers `≥ 16` other than `len`
and the frontier are unchanged. -/
theorem moveDown_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 32) {G p f : ℕ} (hua : x.regs ua = p)
    (hres : x.regs res = f) (hone : x.regs one = 1) (hG : Holds w x.mem p G)
    (hdisj : blockEnd w p G ≤ f ∨ blockEnd w f G ≤ p)
    (hfp : Fits w (blockEnd w p G)) (hff : Fits w (blockEnd w f G)) :
    ∃ y, ExecWithin w moveDown x y (7 * digitLen w G + 15) ∧ Holds w y.mem f G ∧
      y.regs frontier = blockEnd w f G ∧ (∀ c < f, y.mem c = x.mem c) ∧
      ∀ j : Fin 32, 16 ≤ j.val → j ≠ len → j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, digitLen w G = ℓ := ⟨_, rfl⟩
  have hG0 : x.mem p = ℓ := hG.1.trans hℓ
  unfold blockEnd at hdisj hfp hff ⊢
  rw [hℓ] at hdisj hfp hff ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hℓ1 : Fits w (ℓ + 1) := hff.of_le (by omega)
  have hf1 : Fits w (f + (ℓ + 1)) := hff.of_le (by omega)
  unfold moveDown
  wram_exec [hua, hres, hone, hG0]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀3 : x₀.regs s3 = 0 := by subst hx₀; wram_simp
  let P (j : ℕ) (y : Data 32) : Prop :=
    y.regs s0 = p ∧ y.regs s1 = f ∧ y.regs s2 = ℓ + 1 ∧ y.regs one = 1 ∧
      (∀ i < j, y.mem (f + i) = x.mem (p + i)) ∧
      (∀ c, ¬(f ≤ c ∧ c < f + j) → y.mem c = x.mem c) ∧
      ∀ k : Fin 32, 16 ≤ k.val → y.regs k = x₀.regs k
  have hx₀P : P (x₀.regs s3) x₀ := by
    rw [hx₀3]
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hone], fun i hi => absurd hi (Nat.not_lt_zero i),
      fun c _ => by subst hx₀; rfl, fun k _ => rfl⟩
  have hstep : ∀ y, P (y.regs s3) y → y.regs s3 < ℓ + 1 →
      ∃ z, ExecWithin w moveBody y z 5 ∧ P (y.regs s3 + 1) z ∧ z.regs s3 = y.regs s3 + 1 := by
    intro y hy hlt
    obtain ⟨hy0, hy1, hy2, hyo, hcop, hrest, hyk⟩ := hy
    obtain ⟨j, hj⟩ : ∃ j, y.regs s3 = j := ⟨_, rfl⟩
    rw [hj] at hcop hrest hlt ⊢
    have hread : y.mem (p + j) = x.mem (p + j) :=
      hrest _ (by rcases hdisj with h | h <;> omega)
    have hfa : Fits w (p + j) := hfp.of_le (by omega)
    have hfb : Fits w (f + j) := hff.of_le (by omega)
    have hfc : Fits w (j + 1) := hff.of_le (by omega)
    obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun i => x.mem (p + i)) hcop hrest rfl
    unfold moveBody
    wram_exec [hy0, hy1, hj, hyo, hread]
    refine ⟨⟨by wram_simp [hy0], by wram_simp [hy1], by wram_simp [hy2], by wram_simp [hyo],
      hc', hr', fun k hk => ?_⟩, by wram_simp⟩
    have hk3 : k ≠ s3 := ne_low hk (by decide)
    have hk4 : k ≠ s4 := ne_low hk (by decide)
    have hk5 : k ≠ s5 := ne_low hk (by decide)
    wram_simp
    exact hyk k hk
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := s3) (limit := s2)
    (body := moveBody) P (fun y hy => hy.2.2.1) hstep (by omega) hx₀P
  rw [hx₀3] at hrun
  obtain ⟨hy0, hy1, hy2, -, hcop, hrest, hyk⟩ := hPy
  refine WP.of_execWithin hrun ?_
  wram_exec [hy1, hy2]
  refine ⟨⟨?_, fun i hi => ?_⟩, by wram_simp; omega, fun c hc => ?_, fun j hj hjl hjf => ?_⟩
  · simp only [Data.set_mem]
    have := hcop 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at this
    rw [this, hG0, hℓ]
  · simp only [Data.set_mem]
    rw [hℓ] at hi
    have := hcop (1 + i) (by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at this
    rw [this, hG.2 i (by omega)]
  · simp only [Data.set_mem]
    exact hrest c (by omega)
  · wram_simp
    rw [hyk j hj]
    have hj0 : j ≠ s0 := ne_low hj (by decide)
    have hj1 : j ≠ s1 := ne_low hj (by decide)
    have hj2 : j ≠ s2 := ne_low hj (by decide)
    have hj3 : j ≠ s3 := ne_low hj (by decide)
    subst hx₀
    wram_simp

/-! ### Loops with ghost state -/

/-- **Loop rule with ghost state.** As `ExecWithin.loop_invariant`, with the invariant and the
measure on a ghost state `s` that each round may change; here, the numbers stored in the blocks.
This is `ExecWithin.loop_invariant_state` of cslib-frontier's `GhostLoop` module, which the shared
build of the dependencies does not include. -/
theorem loop_ghost {r w T : ℕ} {σ : Type} (I : σ → Data r → Prop) (μ : σ → ℕ)
    {cond : Cond r} {body : Code .standard r}
    (hbody : ∀ s x, I s x → cond.Holds x →
      ∃ s' y, ExecWithin w body x y T ∧ I s' y ∧ μ s' < μ s)
    {s : σ} {x : Data r} (hx : I s x) :
    ∃ s' y, ExecWithin w (.loop cond body) x y (μ s * (T + 2) + 2) ∧ I s' y ∧
      ¬cond.Holds y := by
  induction hm : μ s using Nat.strong_induction_on generalizing s x with
  | _ m ih =>
    subst hm
    by_cases hc : cond.Holds x
    · obtain ⟨s', y, hy, hIy, hμ⟩ := hbody s x hx hc
      obtain ⟨s'', z, hz, hIz, hcz⟩ := ih (μ s') hμ hIy rfl
      refine ⟨s'', z, (ExecWithin.loop_iter hc hy hz).mono ?_, hIz, hcz⟩
      have := Nat.mul_le_mul_right (T + 2) (Nat.succ_le_of_lt hμ)
      rw [Nat.succ_mul] at this
      omega
    · exact ⟨s, x, (ExecWithin.loop_exit hc).mono (by omega), hx, hc⟩

/-! ### Invariants -/

/-- The registers that keep their values through the computation, and the memory below the
initial frontier `f`, which is that of `m₀`. -/
def Fixed (w pA pB f : ℕ) (m₀ : ℕ → ℕ) (y : Data 32) : Prop :=
  y.regs pa = pA ∧ y.regs pb = pB ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs res = f ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ ∀ c < f, y.mem c = m₀ c

/-- The registers of `Fixed`. -/
def IsFixed (j : Fin 32) : Prop :=
  j = pa ∨ j = pb ∨ j = beta ∨ j = half ∨ j = res ∨ j = one ∨ j = zero

/-- The registers of `Fixed` are none of the registers that change. -/
theorem IsFixed.props {j : Fin 32} (h : IsFixed j) :
    16 ≤ j.val ∧ j ≠ frontier ∧ j ≠ ua ∧ j ≠ ub ∧ j ≠ kc ∧ j ≠ bA ∧ j ≠ bB ∧ j ≠ sb ∧
      j ≠ len ∧ j ≠ tmp := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `Fixed` holds after a run that keeps the registers of `Fixed` and the memory below `f`. -/
theorem Fixed.of_regs {w pA pB f : ℕ} {m₀ : ℕ → ℕ} {y z : Data 32}
    (h : Fixed w pA pB f m₀ y) (hregs : ∀ j, IsFixed j → z.regs j = y.regs j)
    (hmem : ∀ c < f, z.mem c = y.mem c) : Fixed w pA pB f m₀ z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨(hregs pa (by unfold IsFixed; decide)).trans h1,
    (hregs pb (by unfold IsFixed; decide)).trans h2,
    (hregs beta (by unfold IsFixed; decide)).trans h3,
    (hregs half (by unfold IsFixed; decide)).trans h4,
    (hregs res (by unfold IsFixed; decide)).trans h5,
    (hregs one (by unfold IsFixed; decide)).trans h6,
    (hregs zero (by unfold IsFixed; decide)).trans h7,
    fun c hc => (hmem c hc).trans (h8 c hc)⟩

/-- The block at register `p` stores `N`, ends at or below the frontier, and lies below `f` or at
or above `F₀`: outside the cells `[f, F₀)` reserved for the result. -/
def Placed (w f F₀ : ℕ) (y : Data 32) (p : Fin 32) (N : ℕ) : Prop :=
  Holds w y.mem (y.regs p) N ∧ blockEnd w (y.regs p) N ≤ y.regs frontier ∧
    (blockEnd w (y.regs p) N ≤ f ∨ F₀ ≤ y.regs p)

/-- A placed block stays placed, under another register holding its address, when the frontier
does not decrease and memory below it is unchanged. -/
theorem Placed.transfer {w f F₀ : ℕ} {y z : Data 32} {p q : Fin 32} {N : ℕ}
    (h : Placed w f F₀ y p N) (hq : z.regs q = y.regs p)
    (hfr : y.regs frontier ≤ z.regs frontier)
    (hmem : ∀ c < y.regs frontier, z.mem c = y.mem c) : Placed w f F₀ z q N := by
  obtain ⟨hH, hE, hD⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [hq]; exact hH.of_eqOn fun c _ hc => hmem c (by omega)
  · rw [hq]; omega
  · rw [hq]; exact hD

/-- A fresh block at an address `F ≥ F₀` is placed. -/
theorem Placed.fresh {w f F₀ F : ℕ} {z : Data 32} {q : Fin 32} {N : ℕ} (hq : z.regs q = F)
    (hH : Holds w z.mem F N) (hE : blockEnd w F N ≤ z.regs frontier) (hF : F₀ ≤ F) :
    Placed w f F₀ z q N :=
  ⟨by rw [hq]; exact hH, by rw [hq]; exact hE, Or.inr (by rw [hq]; exact hF)⟩

/-- The instruction bound of one round of each of the three loops, for `d = ℓ_A + ℓ_B`. -/
def bodyTime (d : ℕ) : ℕ := 56 * d + 80

/-- The cells one round of each of the three loops allocates, for `d = ℓ_A + ℓ_B`. -/
def cells (d : ℕ) : ℕ := d + 2

/-! ### The first loop: the common factors `2` -/

/-- One round of the first loop: halve both numbers, count the round, and recompute the
parities. -/
def twoStep : Code .standard 32 := ram[
  ⟪halve ua⟫; ⟪halve ub⟫; kc ← kc + one; ⟪parity ua bA⟫; ⟪parity ub bB⟫; sb ← bA + bB ]

/-- The invariant of the first loop after `k` rounds: the blocks at `ua` and `ub` store `A / 2^k`
and `B / 2^k`, where `2^k` divides `A` and `B`; `bA`, `bB` and `sb` hold their parities and the
sum of these; and the frontier is at least `F₀` and leaves `C` cells for each of the at most
`log₂ A - k` remaining rounds below `F₀ + C log₂ A`. -/
def TwoInv (w A B pA pB f F₀ C : ℕ) (m₀ : ℕ → ℕ) (k : ℕ) (y : Data 32) : Prop :=
  Fixed w pA pB f m₀ y ∧ y.regs kc = k ∧ 2 ^ k ∣ A ∧ 2 ^ k ∣ B ∧ F₀ ≤ y.regs frontier ∧
    y.regs frontier + (Nat.log 2 A - k) * C ≤ F₀ + Nat.log 2 A * C ∧
    Placed w f F₀ y ua (A / 2 ^ k) ∧ Placed w f F₀ y ub (B / 2 ^ k) ∧
    y.regs bA = A / 2 ^ k % 2 ∧ y.regs bB = B / 2 ^ k % 2 ∧
    y.regs sb = y.regs bA + y.regs bB

/-- One round of the first loop, run while both numbers are even, keeps its invariant and counts
one more common factor `2`, within `bodyTime d` instructions. -/
theorem twoStep_step {w A B pA pB f F₀ d : ℕ} {m₀ : ℕ → ℕ} (hw : 2 ≤ w) (hA0 : 0 < A)
    (hfF₀ : f ≤ F₀) (hd : digitLen w A + digitLen w B ≤ d)
    (hfit : Fits w (F₀ + Nat.log 2 A * cells d)) (k : ℕ) (y : Data 32)
    (hy : TwoInv w A B pA pB f F₀ (cells d) m₀ k y) (hc : (Cond.lt sb one).Holds y) :
    ∃ k' z, ExecWithin w twoStep y z (bodyTime d) ∧ TwoInv w A B pA pB f F₀ (cells d) m₀ k' z ∧
      Nat.log 2 A - k' < Nat.log 2 A - k := by
  obtain ⟨hfix, hkc, hdA, hdB, hF₀, hbud, hPa, hPb, hbA, hbB, hsb⟩ := hy
  have hfix' := hfix
  obtain ⟨-, -, hbeta, hhalf, -, hone, -, -⟩ := hfix'
  obtain ⟨C, hC⟩ : ∃ C, cells d = C := ⟨_, rfl⟩
  rw [hC] at hfit hbud ⊢
  have hCd : C = d + 2 := by rw [← hC]; rfl
  obtain ⟨a, ha⟩ : ∃ a, A / 2 ^ k = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, B / 2 ^ k = b := ⟨_, rfl⟩
  rw [ha] at hPa hbA
  rw [hb] at hPb hbB
  have hc' : y.regs sb < 1 := by
    have h : y.regs sb < y.regs one := hc
    omega
  have ha2 : a % 2 = 0 := by omega
  have hb2 : b % 2 = 0 := by omega
  have hAa : A = a * 2 ^ k := by rw [← ha]; exact (Nat.div_mul_cancel hdA).symm
  have hBb : B = b * 2 ^ k := by rw [← hb]; exact (Nat.div_mul_cancel hdB).symm
  have hdA' : 2 ^ (k + 1) ∣ A := by
    obtain ⟨c, hc2⟩ := Nat.dvd_of_mod_eq_zero ha2
    exact ⟨c, by rw [hAa, hc2, pow_succ]; ring⟩
  have hdB' : 2 ^ (k + 1) ∣ B := by
    obtain ⟨c, hc2⟩ := Nat.dvd_of_mod_eq_zero hb2
    exact ⟨c, by rw [hBb, hc2, pow_succ]; ring⟩
  have hk1 : k + 1 ≤ Nat.log 2 A :=
    Nat.le_log_of_pow_le (by norm_num) (Nat.le_of_dvd hA0 hdA')
  have hqa : a / 2 = A / 2 ^ (k + 1) := by rw [← ha, pow_succ, Nat.div_div_eq_div_mul]
  have hqb : b / 2 = B / 2 ^ (k + 1) := by rw [← hb, pow_succ, Nat.div_div_eq_div_mul]
  have hla : digitLen w a ≤ digitLen w A :=
    digitLen_mono (by rw [← ha]; exact Nat.div_le_self _ _)
  have hlb : digitLen w b ≤ digitLen w B :=
    digitLen_mono (by rw [← hb]; exact Nat.div_le_self _ _)
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF₀ hbud
  have hsplit : (Nat.log 2 A - k) * C = (Nat.log 2 A - (k + 1)) * C + C := by
    rw [show Nat.log 2 A - k = Nat.log 2 A - (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have hround : F + C ≤ F₀ + Nat.log 2 A * C := by omega
  have hLC : Nat.log 2 A ≤ Nat.log 2 A * C := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨hHa, hEa, -⟩ := hPa
  obtain ⟨hHb, hEb, -⟩ := hPb
  rw [hF] at hEa hEb
  -- halve `a`
  obtain ⟨y₁, r₁, h1p, h1H, h1lo, h1hi, h1m, h1j⟩ :=
    halve_exec hw y (p := ua) (by decide) (by decide) hbeta hF hHa hEa
      (hfit.of_le (by unfold NatShr1.alloc; omega))
  unfold NatShr1.alloc at h1hi
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, y₁.regs frontier = F₁ := ⟨_, rfl⟩
  rw [hF₁] at h1lo h1hi
  have hFF₁ : F ≤ F₁ := le_trans (by unfold blockEnd; omega) h1lo
  have h1ub : y₁.regs ub = y.regs ub := h1j ub (by decide) (by decide) (by decide)
  have h1beta : y₁.regs beta = radix w :=
    (h1j beta (by decide) (by decide) (by decide)).trans hbeta
  -- halve `b`
  obtain ⟨y₂, r₂, h2p, h2H, h2lo, h2hi, h2m, h2j⟩ :=
    halve_exec hw y₁ (p := ub) (by decide) (by decide) h1beta hF₁
      (by rw [h1ub]; exact hHb.of_eqOn fun c _ hc => h1m c (by omega))
      (by rw [h1ub]; omega) (hfit.of_le (by unfold NatShr1.alloc; omega))
  unfold NatShr1.alloc at h2hi
  obtain ⟨F₂, hF₂⟩ : ∃ F₂, y₂.regs frontier = F₂ := ⟨_, rfl⟩
  rw [hF₂] at h2lo h2hi
  have hF₁F₂ : F₁ ≤ F₂ := le_trans (by unfold blockEnd; omega) h2lo
  have h2j' (j : Fin 32) (hj : 16 ≤ j.val) (hja : j ≠ ua) (hjb : j ≠ ub) (hjf : j ≠ frontier) :
      y₂.regs j = y.regs j := (h2j j hj hjb hjf).trans (h1j j hj hja hjf)
  -- count the round
  have h2kc : y₂.regs kc = k :=
    (h2j' kc (by decide) (by decide) (by decide) (by decide)).trans hkc
  have h2one : y₂.regs one = 1 :=
    (h2j' one (by decide) (by decide) (by decide) (by decide)).trans hone
  have r₃ := exec_add (w := w) y₂ kc kc one (by rw [h2kc, h2one]; exact hfit.of_le (by omega))
  obtain ⟨y₃, hy₃⟩ : ∃ y₃, y₂.set kc (y₂.regs kc + y₂.regs one) = y₃ := ⟨_, rfl⟩
  rw [hy₃] at r₃
  have h3j (j : Fin 32) (hj : j ≠ kc) : y₃.regs j = y₂.regs j := by
    rw [← hy₃]; exact Data.set_regs_of_ne hj _
  have h3m : y₃.mem = y₂.mem := by rw [← hy₃]; rfl
  have h3kc : y₃.regs kc = k + 1 := by rw [← hy₃, Data.set_regs_self, h2kc, h2one]
  have h3ua : y₃.regs ua = F :=
    (h3j ua (by decide)).trans ((h2j ua (by decide) (by decide) (by decide)).trans h1p)
  have h3ub : y₃.regs ub = F₁ := (h3j ub (by decide)).trans h2p
  have h3half : y₃.regs half = w / 2 :=
    (h3j half (by decide)).trans
      ((h2j' half (by decide) (by decide) (by decide) (by decide)).trans hhalf)
  have h3Ha : Holds w y₃.mem F (a / 2) := by
    rw [h3m]; exact h1H.of_eqOn fun c _ hc => h2m c (by omega)
  have h3Hb : Holds w y₃.mem F₁ (b / 2) := by rw [h3m]; exact h2H
  -- the parities
  obtain ⟨y₄, r₄, h4b, h4m, h4j⟩ := parity_exec hw y₃ (p := ua) (d := bA) (by decide)
    (N := a / 2) h3half (by rw [h3ua]; exact h3Ha) (by rw [h3ua]; exact hfit.of_le (by omega))
  have h4ub : y₄.regs ub = F₁ := (h4j ub (by decide) (by decide)).trans h3ub
  have h4half : y₄.regs half = w / 2 := (h4j half (by decide) (by decide)).trans h3half
  obtain ⟨y₅, r₅, h5b, h5m, h5j⟩ := parity_exec hw y₄ (p := ub) (d := bB) (by decide)
    (N := b / 2) h4half (by rw [h4ub, h4m]; exact h3Hb)
    (by rw [h4ub]; exact hfit.of_le (by omega))
  have h5bA : y₅.regs bA = a / 2 % 2 := (h5j bA (by decide) (by decide)).trans h4b
  have h2w : Fits w 2 := (fits_self w).of_le hw
  have r₆ := exec_add (w := w) y₅ sb bA bB (by rw [h5bA, h5b]; exact h2w.of_le (by omega))
  have h5j' (j : Fin 32) (hj : 16 ≤ j.val) (hjA : j ≠ bA) (hjB : j ≠ bB) (hjk : j ≠ kc) :
      y₅.regs j = y₂.regs j :=
    (h5j j hj hjB).trans ((h4j j hj hjA).trans (h3j j hjk))
  have h5fr : y₅.regs frontier = F₂ :=
    (h5j' frontier (by decide) (by decide) (by decide) (by decide)).trans hF₂
  have h5mem : y₅.mem = y₂.mem := by rw [h5m, h4m, h3m]
  refine ⟨k + 1, y₅.set sb (y₅.regs bA + y₅.regs bB), ?_, ?_, by omega⟩
  · unfold twoStep
    exact (r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq r₆))))).mono
      (by unfold bodyTime NatShr1.time NatTestBit.time; omega)
  · refine ⟨Fixed.of_regs hfix (fun j hj => ?_) (fun c hc => ?_), ?_, hdA', hdB', ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨h16, hjf, hjua, hjub, hjkc, hjbA, hjbB, hjsb, -, -⟩ := hj.props
      rw [Data.set_regs_of_ne hjsb, h5j' j h16 hjbA hjbB hjkc, h2j' j h16 hjua hjub hjf]
    · show y₅.mem c = y.mem c
      rw [h5mem, h2m c (by omega), h1m c (by omega)]
    · rw [Data.set_regs_of_ne (by decide), h5j kc (by decide) (by decide),
        h4j kc (by decide) (by decide), h3kc]
    · rw [Data.set_regs_of_ne (by decide), h5fr]; omega
    · rw [Data.set_regs_of_ne (by decide), h5fr]; omega
    · refine Placed.fresh (F := F) ?_ ?_ ?_ (by omega)
      · rw [Data.set_regs_of_ne (by decide), h5j ua (by decide) (by decide),
          h4j ua (by decide) (by decide), h3ua]
      · show Holds w y₅.mem F _
        rw [← hqa, h5m, h4m]; exact h3Ha
      · rw [Data.set_regs_of_ne (by decide), h5fr, ← hqa]; omega
    · refine Placed.fresh (F := F₁) ?_ ?_ ?_ (by omega)
      · rw [Data.set_regs_of_ne (by decide), h5j ub (by decide) (by decide), h4ub]
      · show Holds w y₅.mem F₁ _
        rw [← hqb, h5m, h4m]; exact h3Hb
      · rw [Data.set_regs_of_ne (by decide), h5fr, ← hqb]; exact h2lo
    · rw [Data.set_regs_of_ne (by decide), h5bA, hqa]
    · rw [Data.set_regs_of_ne (by decide), h5b, hqb]
    · rw [Data.set_regs_self, Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide)]

/-! ### The second loop: subtracting with `a` odd -/

/-- The measure of the second loop: twice the sum of the logarithms, plus the parity of `b`.
Halving an even `b ≥ 2` lowers `log₂ b` by one, and a subtraction keeps the sum of the logarithms
and makes `b` even. -/
def oddMeasure (a b : ℕ) : ℕ := 2 * (Nat.log 2 a + Nat.log 2 b) + b % 2

/-- One round of the second loop: halve an even `b`; for an odd `b`, exchange the pointers if
`a > b`, and replace `b` by `b - a`. -/
def oddStep : Code .standard 32 := ram[
  ⟪parity ub bB⟫;
  if bB < one then [ ⟪halve ub⟫ ] else [
    ⟪compare⟫; if one < s4 then [ ⟪swap⟫ ] else [ tmp ← ua ]; ⟪subtract⟫ ];
  len ← *ub ]

/-- The invariant of the second loop for the numbers `a` at `ua` and `b` at `ub`: `a` is odd,
both are at most `max A B`, `gcd a b 2^k = gcd A B`, `len` holds the digit count of `b`, and the
frontier leaves `C` cells for each of the at most `oddMeasure a b` remaining rounds below `F₄`. -/
def OddInv (w A B pA pB f F₀ C k F₄ : ℕ) (m₀ : ℕ → ℕ) (a b : ℕ) (y : Data 32) : Prop :=
  Fixed w pA pB f m₀ y ∧ y.regs kc = k ∧ F₀ ≤ y.regs frontier ∧
    y.regs frontier + oddMeasure a b * C ≤ F₄ ∧ Placed w f F₀ y ua a ∧ Placed w f F₀ y ub b ∧
    a % 2 = 1 ∧ a ≤ max A B ∧ b ≤ max A B ∧ Nat.gcd a b * 2 ^ k = Nat.gcd A B ∧
    y.regs len = digitLen w b

/-- One round of the second loop, run while `b > 0`, keeps its invariant and lowers
`oddMeasure`, within `bodyTime d` instructions. -/
theorem oddStep_step {w A B pA pB f F₀ d k F₄ : ℕ} {m₀ : ℕ → ℕ} (hw : 2 ≤ w)
    (hfF₀ : f ≤ F₀) (hd : digitLen w A + digitLen w B ≤ d) (hfit : Fits w F₄) (a b : ℕ)
    (y : Data 32)
    (hy : OddInv w A B pA pB f F₀ (cells d) k F₄ m₀ a b y) (hc : (Cond.lt zero len).Holds y) :
    ∃ a' b' z, ExecWithin w oddStep y z (bodyTime d) ∧
      OddInv w A B pA pB f F₀ (cells d) k F₄ m₀ a' b' z ∧ oddMeasure a' b' < oddMeasure a b := by
  obtain ⟨hfix, hkc, hF₀, hbud, hPa, hPb, ha1, haM, hbM, hg, hlen⟩ := hy
  have hfix' := hfix
  obtain ⟨-, -, hbeta, hhalf, -, hone, hzero, -⟩ := hfix'
  obtain ⟨C, hC⟩ : ∃ C, cells d = C := ⟨_, rfl⟩
  rw [hC] at hbud ⊢
  have hCd : C = d + 2 := by rw [← hC]; rfl
  have hla : digitLen w a ≤ d := (digitLen_le_add haM).trans hd
  have hlb : digitLen w b ≤ d := (digitLen_le_add hbM).trans hd
  have hb0 : 0 < b := by
    have h : y.regs zero < y.regs len := hc
    rw [hzero, hlen] at h
    rcases Nat.eq_zero_or_pos b with hb | hb
    · rw [hb, digitLen_zero] at h; omega
    · exact hb
  have hμ1 : 1 ≤ oddMeasure a b := by
    unfold oddMeasure
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · have := Nat.log_pos (b := 2) (n := b) (by norm_num) (by omega)
      omega
    · omega
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  have hPa' := hPa
  have hPb' := hPb
  rw [hF] at hF₀ hbud
  have hround : F + C ≤ F₄ := by
    have := Nat.mul_le_mul_right C hμ1
    omega
  obtain ⟨hHa, hEa, -⟩ := hPa
  obtain ⟨hHb, hEb, -⟩ := hPb
  rw [hF] at hEa hEb
  -- the parity of `b`
  obtain ⟨y₁, r₁, h1b, h1m, h1j⟩ := parity_exec hw y (p := ub) (d := bB) (by decide) (N := b)
    hhalf hHb (hfit.of_le (by omega))
  have h1one : y₁.regs one = 1 := (h1j one (by decide) (by decide)).trans hone
  have h1fr : y₁.regs frontier = F := (h1j frontier (by decide) (by decide)).trans hF
  have h1beta : y₁.regs beta = radix w := (h1j beta (by decide) (by decide)).trans hbeta
  have h1ua : y₁.regs ua = y.regs ua := h1j ua (by decide) (by decide)
  have h1ub : y₁.regs ub = y.regs ub := h1j ub (by decide) (by decide)
  by_cases hbe : b % 2 = 0
  · -- `b` even: halve it
    have hcond : (Cond.lt bB one).Holds y₁ := by
      show y₁.regs bB < y₁.regs one
      omega
    obtain ⟨y₂, r₂, h2p, h2H, h2lo, h2hi, h2m, h2j⟩ :=
      halve_exec hw y₁ (p := ub) (by decide) (by decide) h1beta h1fr
        (by rw [h1ub, h1m]; exact hHb) (by rw [h1ub]; exact hEb)
        (hfit.of_le (by unfold NatShr1.alloc; omega))
    unfold NatShr1.alloc at h2hi
    obtain ⟨F₂, hF₂⟩ : ∃ F₂, y₂.regs frontier = F₂ := ⟨_, rfl⟩
    rw [hF₂] at h2lo h2hi
    have hFF₂ : F ≤ F₂ := le_trans (by unfold blockEnd; omega) h2lo
    have r₃ : ExecWithin w (ram[ len ← *ub ] : Code .standard 32) y₂
        (y₂.set len (y₂.mem (y₂.regs ub))) 1 :=
      ExecWithin.load
    have hl2 : Nat.log 2 (b / 2) + 1 = Nat.log 2 b := log_div_two (by omega)
    have hμ' : oddMeasure a (b / 2) + 1 ≤ oddMeasure a b := by
      unfold oddMeasure
      have := Nat.mod_lt (b / 2) (show 0 < 2 by norm_num)
      omega
    have hμC := Nat.mul_le_mul_right C hμ'
    rw [Nat.add_mul, Nat.one_mul] at hμC
    refine ⟨a, b / 2, y₂.set len (y₂.mem (y₂.regs ub)), ?_, ?_, by omega⟩
    · unfold oddStep
      exact (r₁.seq ((ExecWithin.branch_pos hcond r₂).seq r₃)).mono
        (by unfold bodyTime NatShr1.time NatTestBit.time; omega)
    · refine ⟨Fixed.of_regs hfix (fun j hj => ?_) (fun c hc => ?_), ?_, ?_, ?_, ?_, ?_, ha1,
        haM, (Nat.div_le_self b 2).trans hbM, by rw [gcd_div_two ha1 hbe]; exact hg, ?_⟩
      · obtain ⟨h16, hjf, -, hjub, -, -, hjbB, -, hjlen, -⟩ := hj.props
        rw [Data.set_regs_of_ne hjlen, h2j j h16 hjub hjf, h1j j h16 hjbB]
      · show y₂.mem c = y.mem c
        rw [h2m c (by omega), h1m]
      · rw [Data.set_regs_of_ne (by decide), h2j kc (by decide) (by decide) (by decide),
          h1j kc (by decide) (by decide), hkc]
      · rw [Data.set_regs_of_ne (by decide), hF₂]; omega
      · rw [Data.set_regs_of_ne (by decide), hF₂]; omega
      · refine hPa'.transfer ?_ ?_ ?_
        · rw [Data.set_regs_of_ne (by decide), h2j ua (by decide) (by decide) (by decide), h1ua]
        · rw [Data.set_regs_of_ne (by decide), hF₂, hF]; exact hFF₂
        · intro c hc
          show y₂.mem c = y.mem c
          rw [hF] at hc
          rw [h2m c hc, h1m]
      · refine Placed.fresh (F := F) ?_ ?_ ?_ (by omega)
        · rw [Data.set_regs_of_ne (by decide), h2p]
        · exact h2H
        · rw [Data.set_regs_of_ne (by decide), hF₂]; exact h2lo
      · rw [Data.set_regs_self, h2p]; exact h2H.1
  · -- `b` odd: order the pair and subtract
    have hbo : b % 2 = 1 := by omega
    have hcond : ¬(Cond.lt bB one).Holds y₁ := by
      show ¬y₁.regs bB < y₁.regs one
      omega
    obtain ⟨y₂, r₂, h2s4, h2m, h2j⟩ := compare_exec hw y₁ (a := a) (b := b)
      (by rw [h1m, h1ua]; exact hHa) (by rw [h1m, h1ub]; exact hHb)
      (by rw [h1ua]; exact hfit.of_le (by omega)) (by rw [h1ub]; exact hfit.of_le (by omega))
    have h2one : y₂.regs one = 1 := (h2j one (by decide)).trans h1one
    have h2fr : y₂.regs frontier = F := (h2j frontier (by decide)).trans h1fr
    have h2ua : y₂.regs ua = y.regs ua := (h2j ua (by decide)).trans h1ua
    have h2ub : y₂.regs ub = y.regs ub := (h2j ub (by decide)).trans h1ub
    have h2mem : y₂.mem = y.mem := h2m.trans h1m
    obtain ⟨y₃, r₃, h3pos, h3neg, h3m, h3j⟩ := condSwap_exec (w := w) y₂ one s4
    have h3fr : y₃.regs frontier = F :=
      (h3j frontier (by decide) (by decide) (by decide)).trans h2fr
    have h3mem : y₃.mem = y.mem := h3m.trans h2mem
    have hfr3 : y.regs frontier ≤ y₃.regs frontier := le_of_eq (by rw [h3fr, hF])
    have hm3 : ∀ c < y.regs frontier, y₃.mem c = y.mem c := fun c _ => by rw [h3mem]
    obtain ⟨a₁, b₁, hQa, hQb, hab₁, ha₁, hb₁, hg₁, hlog₁, haM₁, hbM₁⟩ : ∃ a₁ b₁,
        Placed w f F₀ y₃ ua a₁ ∧ Placed w f F₀ y₃ ub b₁ ∧ a₁ ≤ b₁ ∧ a₁ % 2 = 1 ∧
          b₁ % 2 = 1 ∧ Nat.gcd a₁ b₁ = Nat.gcd a b ∧
          Nat.log 2 a₁ + Nat.log 2 b₁ = Nat.log 2 a + Nat.log 2 b ∧ a₁ ≤ max A B ∧
          b₁ ≤ max A B := by
      by_cases hba : b < a
      · obtain ⟨hu, hv⟩ := h3pos (by
          rw [h2one, h2s4, ite_eq_right (by omega), ite_eq_right (by omega)]; omega)
        exact ⟨b, a, hPb'.transfer (by rw [hu, h2ub]) hfr3 hm3,
          hPa'.transfer (by rw [hv, h2ua]) hfr3 hm3, hba.le, hbo, ha1, Nat.gcd_comm b a,
          by omega, hbM, haM⟩
      · obtain ⟨hu, hv⟩ := h3neg (by rw [h2one, h2s4]; split_ifs <;> omega)
        exact ⟨a, b, hPa'.transfer (by rw [hu, h2ua]) hfr3 hm3,
          hPb'.transfer (by rw [hv, h2ub]) hfr3 hm3, by omega, ha1, hbo, rfl, rfl, haM, hbM⟩
    have h3beta : y₃.regs beta = radix w :=
      (h3j beta (by decide) (by decide) (by decide)).trans ((h2j beta (by decide)).trans h1beta)
    have hQa' := hQa
    obtain ⟨hHa₁, hEa₁, -⟩ := hQa'
    obtain ⟨hHb₁, hEb₁, -⟩ := hQb
    rw [h3fr] at hEa₁ hEb₁
    have hla₁ : digitLen w a₁ ≤ d := (digitLen_le_add haM₁).trans hd
    have hlb₁ : digitLen w b₁ ≤ d := (digitLen_le_add hbM₁).trans hd
    obtain ⟨y₄, r₄, h4p, h4H, h4lo, h4hi, h4m, h4j⟩ := subtract_exec hw y₃ (a := a₁) (b := b₁)
      h3beta h3fr hHb₁ hEb₁ hHa₁ hEa₁ hab₁ (hfit.of_le (by unfold NatSub.alloc; omega))
    unfold NatSub.alloc at h4hi
    obtain ⟨F₂, hF₂⟩ : ∃ F₂, y₄.regs frontier = F₂ := ⟨_, rfl⟩
    rw [hF₂] at h4lo h4hi
    have hFF₂ : F ≤ F₂ := le_trans (by unfold blockEnd; omega) h4lo
    have r₅ : ExecWithin w (ram[ len ← *ub ] : Code .standard 32) y₄
        (y₄.set len (y₄.mem (y₄.regs ub))) 1 :=
      ExecWithin.load
    have hμ' : oddMeasure a₁ (b₁ - a₁) + 1 ≤ oddMeasure a b := by
      unfold oddMeasure
      have h1 : Nat.log 2 (b₁ - a₁) ≤ Nat.log 2 b₁ := Nat.log_mono_right (Nat.sub_le _ _)
      have h2 : (b₁ - a₁) % 2 = 0 := by omega
      omega
    have hμC := Nat.mul_le_mul_right C hμ'
    rw [Nat.add_mul, Nat.one_mul] at hμC
    refine ⟨a₁, b₁ - a₁, y₄.set len (y₄.mem (y₄.regs ub)), ?_, ?_, by omega⟩
    · unfold oddStep
      exact (r₁.seq ((ExecWithin.branch_neg hcond (r₂.seq (r₃.seq r₄))).seq r₅)).mono
        (by unfold bodyTime NatCmp.time NatSub.time NatTestBit.time; omega)
    · refine ⟨Fixed.of_regs hfix (fun j hj => ?_) (fun c hc => ?_), ?_, ?_, ?_, ?_, ?_, ha₁,
        haM₁, (Nat.sub_le b₁ a₁).trans hbM₁,
        by rw [Nat.gcd_sub_self_right hab₁, hg₁]; exact hg, ?_⟩
      · obtain ⟨h16, hjf, hjua, hjub, -, -, hjbB, -, hjlen, hjtmp⟩ := hj.props
        rw [Data.set_regs_of_ne hjlen, h4j j h16 hjub hjf, h3j j hjua hjub hjtmp,
          h2j j h16, h1j j h16 hjbB]
      · show y₄.mem c = y.mem c
        rw [h4m c (by omega), h3mem]
      · rw [Data.set_regs_of_ne (by decide), h4j kc (by decide) (by decide) (by decide),
          h3j kc (by decide) (by decide) (by decide), h2j kc (by decide),
          h1j kc (by decide) (by decide), hkc]
      · rw [Data.set_regs_of_ne (by decide), hF₂]; omega
      · rw [Data.set_regs_of_ne (by decide), hF₂]; omega
      · refine hQa.transfer ?_ ?_ ?_
        · rw [Data.set_regs_of_ne (by decide), h4j ua (by decide) (by decide) (by decide)]
        · rw [Data.set_regs_of_ne (by decide), hF₂, h3fr]; exact hFF₂
        · intro c hc
          show y₄.mem c = y₃.mem c
          rw [h3fr] at hc
          exact h4m c hc
      · refine Placed.fresh (F := F) ?_ ?_ ?_ (by omega)
        · rw [Data.set_regs_of_ne (by decide), h4p]
        · exact h4H
        · rw [Data.set_regs_of_ne (by decide), hF₂]; exact h4lo
      · rw [Data.set_regs_self, h4p]; exact h4H.1

/-! ### The third loop: the factors `2` back -/

/-- One round of the third loop: double `a` and count down. -/
def dblStep : Code .standard 32 := ram[ ⟪dbl ua⟫; kc ← kc - one ]

/-- The invariant of the third loop with `j ≤ k` doublings left: the block at `ua` stores
`g 2^(k - j)`, and the frontier leaves `C` cells for each remaining round below `F₅`. -/
def DblInv (w pA pB f F₀ C g k F₅ : ℕ) (m₀ : ℕ → ℕ) (j : ℕ) (y : Data 32) : Prop :=
  Fixed w pA pB f m₀ y ∧ y.regs kc = j ∧ j ≤ k ∧ F₀ ≤ y.regs frontier ∧
    y.regs frontier + j * C ≤ F₅ ∧ Placed w f F₀ y ua (g * 2 ^ (k - j))

/-- One round of the third loop, run while `j > 0`, keeps its invariant with one doubling less,
within `bodyTime d` instructions. -/
theorem dblStep_step {w A B pA pB f F₀ d g k F₅ : ℕ} {m₀ : ℕ → ℕ} (hw : 2 ≤ w)
    (hfF₀ : f ≤ F₀) (hd : digitLen w A + digitLen w B ≤ d) (hgA : g * 2 ^ k ≤ A)
    (hfit : Fits w F₅) (j : ℕ) (y : Data 32)
    (hy : DblInv w pA pB f F₀ (cells d) g k F₅ m₀ j y) (hc : (Cond.lt zero kc).Holds y) :
    ∃ j' z, ExecWithin w dblStep y z (bodyTime d) ∧
      DblInv w pA pB f F₀ (cells d) g k F₅ m₀ j' z ∧ j' < j := by
  obtain ⟨hfix, hkc, hjk, hF₀, hbud, hH, hE, -⟩ := hy
  have hfix' := hfix
  obtain ⟨-, -, hbeta, -, -, hone, hzero, -⟩ := hfix'
  obtain ⟨C, hC⟩ : ∃ C, cells d = C := ⟨_, rfl⟩
  rw [hC] at hbud ⊢
  have hCd : C = d + 2 := by rw [← hC]; rfl
  have hj0 : 0 < j := by
    have h : y.regs zero < y.regs kc := hc
    omega
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF₀ hbud hE
  have hsplit : j * C = (j - 1) * C + C := by
    rw [show j * C = (j - 1 + 1) * C by rw [Nat.sub_add_cancel hj0], Nat.add_mul, Nat.one_mul]
  have hjC : j ≤ j * C := Nat.le_mul_of_pos_right _ (by omega)
  have hval : g * 2 ^ (k - j) ≤ A :=
    le_trans (Nat.mul_le_mul_left g (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k j))) hgA
  have hl : digitLen w (g * 2 ^ (k - j)) ≤ digitLen w A := digitLen_mono hval
  obtain ⟨y₁, r₁, h1p, h1H, h1lo, h1hi, h1m, h1j⟩ :=
    dbl_exec hw y (p := ua) (by decide) (by decide) hbeta hF hH hE
      (hfit.of_le (by unfold NatShl1.alloc; omega))
  unfold NatShl1.alloc at h1hi
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, y₁.regs frontier = F₁ := ⟨_, rfl⟩
  rw [hF₁] at h1lo h1hi
  have hFF₁ : F ≤ F₁ := le_trans (by unfold blockEnd; omega) h1lo
  have h1kc : y₁.regs kc = j := (h1j kc (by decide) (by decide) (by decide)).trans hkc
  have h1one : y₁.regs one = 1 := (h1j one (by decide) (by decide) (by decide)).trans hone
  have r₂ := exec_sub (w := w) y₁ kc kc one (by rw [h1kc, h1one]; exact hfit.of_le (by omega))
  have heq : 2 * (g * 2 ^ (k - j)) = g * 2 ^ (k - (j - 1)) := by
    rw [show k - (j - 1) = k - j + 1 by omega, pow_succ]; ring
  refine ⟨j - 1, y₁.set kc (y₁.regs kc - y₁.regs one), ?_, ?_, by omega⟩
  · unfold dblStep
    exact (r₁.seq r₂).mono (by unfold bodyTime NatShl1.time; omega)
  · refine ⟨Fixed.of_regs hfix (fun i hi => ?_) (fun c hc => ?_), ?_, by omega, ?_, ?_, ?_⟩
    · obtain ⟨h16, hif, hiua, -, hikc, -, -, -, -, -⟩ := hi.props
      rw [Data.set_regs_of_ne hikc, h1j i h16 hiua hif]
    · exact h1m c (by omega)
    · rw [Data.set_regs_self, h1kc, h1one]
    · rw [Data.set_regs_of_ne (by decide), hF₁]; omega
    · rw [Data.set_regs_of_ne (by decide), hF₁]; omega
    · refine Placed.fresh (F := F) ?_ ?_ ?_ (by omega)
      · rw [Data.set_regs_of_ne (by decide), h1p]
      · rw [← heq]; exact h1H
      · rw [Data.set_regs_of_ne (by decide), hF₁, ← heq]; exact h1lo

/-! ### The main computation -/

/-- Reserve the `ℓ_A + 1` cells at the frontier `f` for the result (`res ← f`, frontier
`f + ℓ_A + 1`), start from `a = A`, `b = B` and `k = 0`, and compute the parities. -/
def setup : Code .standard 32 := ram[
  res ← frontier; tmp ← *pa; tmp ← frontier + tmp; frontier ← tmp + one;
  ua ← pa; ub ← pb; kc ← #0; ⟪parity ua bA⟫; ⟪parity ub bB⟫; sb ← bA + bB ]

/-- **Setup.** The invariant of the first loop holds with `k = 0` and `F₀ = f + ℓ_A + 1`. -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 32) {A B pA pB f : ℕ} (C : ℕ)
    (hpa : x.regs pa = pA) (hpb : x.regs pb = pB) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hone : x.regs one = 1)
    (hzero : x.regs zero = 0) (hA : Holds w x.mem pA A) (hAf : blockEnd w pA A ≤ f)
    (hB : Holds w x.mem pB B) (hBf : blockEnd w pB B ≤ f)
    (hfit : Fits w (f + digitLen w A + 1)) :
    ∃ y, ExecWithin w setup x y 38 ∧
      TwoInv w A B pA pB f (f + digitLen w A + 1) C x.mem 0 y := by
  have hfit' : Fits w (f + digitLen w A) := hfit.of_le (by omega)
  have hA0 : x.mem pA = digitLen w A := hA.1
  unfold setup
  wram_exec [hf, hpa, hpb, hA0, hone]
  refine WP.name fun x₁ hx₁ => ?_
  have e_ua : x₁.regs ua = pA := by subst hx₁; wram_simp
  have e_ub : x₁.regs ub = pB := by subst hx₁; wram_simp
  have e_half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e_m : x₁.mem = x.mem := by subst hx₁; rfl
  have e_fr : x₁.regs frontier = f + digitLen w A + 1 := by subst hx₁; wram_simp
  have e_kc : x₁.regs kc = 0 := by subst hx₁; wram_simp
  have hfix₁ : Fixed w pA pB f x.mem x₁ := by
    subst hx₁
    exact ⟨by wram_simp [hpa], by wram_simp [hpb], by wram_simp [hbeta], by wram_simp [hhalf],
      by wram_simp, by wram_simp [hone], by wram_simp [hzero], fun c _ => rfl⟩
  obtain ⟨x₂, r₂, h2b, h2m, h2j⟩ := parity_exec hw x₁ (p := ua) (d := bA) (by decide) (N := A)
    e_half (by rw [e_ua, e_m]; exact hA) (by rw [e_ua]; exact hfit.of_le (by omega))
  obtain ⟨x₃, r₃, h3b, h3m, h3j⟩ := parity_exec hw x₂ (p := ub) (d := bB) (by decide) (N := B)
    ((h2j half (by decide) (by decide)).trans e_half)
    (by rw [h2j ub (by decide) (by decide), h2m, e_ub, e_m]; exact hB)
    (by rw [h2j ub (by decide) (by decide), e_ub]; exact hfit.of_le (by omega))
  have h3bA : x₃.regs bA = A % 2 := (h3j bA (by decide) (by decide)).trans h2b
  have h2w : Fits w 2 := (fits_self w).of_le hw
  have r₄ := exec_add (w := w) x₃ sb bA bB (by rw [h3bA, h3b]; exact h2w.of_le (by omega))
  have h3j' (j : Fin 32) (hj : 16 ≤ j.val) (hjA : j ≠ bA) (hjB : j ≠ bB) :
      x₃.regs j = x₁.regs j := (h3j j hj hjB).trans (h2j j hj hjA)
  have h3mem : x₃.mem = x.mem := by rw [h3m, h2m, e_m]
  have h3fr : x₃.regs frontier = f + digitLen w A + 1 :=
    (h3j' frontier (by decide) (by decide) (by decide)).trans e_fr
  refine WP.of_execWithin r₂ (WP.of_execWithin (r₃.seq r₄) ⟨by unfold NatTestBit.time; omega, ?_⟩)
  refine ⟨Fixed.of_regs hfix₁ (fun j hj => ?_) (fun c _ => ?_), ?_, by simp, by simp, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · obtain ⟨h16, -, -, -, -, hjbA, hjbB, hjsb, -, -⟩ := hj.props
    rw [Data.set_regs_of_ne hjsb, h3j' j h16 hjbA hjbB]
  · show x₃.mem c = x₁.mem c
    rw [h3mem, e_m]
  · rw [Data.set_regs_of_ne (by decide), h3j' kc (by decide) (by decide) (by decide), e_kc]
  · rw [Data.set_regs_of_ne (by decide), h3fr]
  · rw [Data.set_regs_of_ne (by decide), h3fr, Nat.sub_zero]
  · rw [pow_zero, Nat.div_one]
    refine ⟨?_, ?_, Or.inl ?_⟩
    · rw [Data.set_regs_of_ne (by decide), h3j' ua (by decide) (by decide) (by decide), e_ua]
      show Holds w x₃.mem pA A
      rw [h3mem]; exact hA
    · rw [Data.set_regs_of_ne (by decide), h3j' ua (by decide) (by decide) (by decide), e_ua,
        Data.set_regs_of_ne (by decide), h3fr]
      omega
    · rw [Data.set_regs_of_ne (by decide), h3j' ua (by decide) (by decide) (by decide), e_ua]
      exact hAf
  · rw [pow_zero, Nat.div_one]
    refine ⟨?_, ?_, Or.inl ?_⟩
    · rw [Data.set_regs_of_ne (by decide), h3j' ub (by decide) (by decide) (by decide), e_ub]
      show Holds w x₃.mem pB B
      rw [h3mem]; exact hB
    · rw [Data.set_regs_of_ne (by decide), h3j' ub (by decide) (by decide) (by decide), e_ub,
        Data.set_regs_of_ne (by decide), h3fr]
      omega
    · rw [Data.set_regs_of_ne (by decide), h3j' ub (by decide) (by decide) (by decide), e_ub]
      exact hBf
  · rw [pow_zero, Nat.div_one, Data.set_regs_of_ne (by decide), h3bA]
  · rw [pow_zero, Nat.div_one, Data.set_regs_of_ne (by decide), h3b]
  · rw [Data.set_regs_self, Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide)]

/-- **Making `a` odd.** After the first loop one of `a`, `b` is odd; exchanging the pointers when
`a` is even and loading the digit count of `b` gives the invariant of the second loop, with the
bound `F₄ = F₀ + C log₂ A + C (2 (log₂ A + log₂ B) + 1)` on the frontier. -/
theorem toOdd_exec {w A B pA pB f F₀ C k : ℕ} {m₀ : ℕ → ℕ} (hA0 : 0 < A) (y : Data 32)
    (hy : TwoInv w A B pA pB f F₀ C m₀ k y) (hc : ¬(Cond.lt sb one).Holds y) :
    ∃ a₀ b₀ z₁ z, ExecWithin w (.branch (.lt bA one) swap (ram[ tmp ← ua ])) y z₁ 4 ∧
      ExecWithin w (ram[ len ← *ub ] : Code .standard 32) z₁ z 1 ∧
      OddInv w A B pA pB f F₀ C k
        (F₀ + Nat.log 2 A * C + (2 * (Nat.log 2 A + Nat.log 2 B) + 1) * C) m₀ a₀ b₀ z ∧
      oddMeasure a₀ b₀ ≤ 2 * (Nat.log 2 A + Nat.log 2 B) + 1 ∧ k ≤ Nat.log 2 A := by
  obtain ⟨hfix, hkc, hdA, hdB, hF₀, hbud, hPa, hPb, hbA, hbB, hsb⟩ := hy
  have hone : y.regs one = 1 := hfix.2.2.2.2.2.1
  have hc' : 1 ≤ y.regs sb := by
    have h : ¬y.regs sb < y.regs one := hc
    omega
  obtain ⟨a, ha⟩ : ∃ a, A / 2 ^ k = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, B / 2 ^ k = b := ⟨_, rfl⟩
  rw [ha] at hPa hbA
  rw [hb] at hPb hbB
  have hAa : A = a * 2 ^ k := by rw [← ha]; exact (Nat.div_mul_cancel hdA).symm
  have hBb : B = b * 2 ^ k := by rw [← hb]; exact (Nat.div_mul_cancel hdB).symm
  have hg : Nat.gcd a b * 2 ^ k = Nat.gcd A B := by rw [hAa, hBb, Nat.gcd_mul_right]
  have hk : k ≤ Nat.log 2 A := Nat.le_log_of_pow_le (by norm_num) (Nat.le_of_dvd hA0 hdA)
  have haA : a ≤ A := by rw [← ha]; exact Nat.div_le_self _ _
  have hbB' : b ≤ B := by rw [← hb]; exact Nat.div_le_self _ _
  have hlog : Nat.log 2 a + Nat.log 2 b ≤ Nat.log 2 A + Nat.log 2 B :=
    Nat.add_le_add (Nat.log_mono_right haA) (Nat.log_mono_right hbB')
  obtain ⟨z₁, r₁, hpos, hneg, hm₁, hj₁⟩ := condSwap_exec (w := w) y bA one
  have hfr₁ : z₁.regs frontier = y.regs frontier := hj₁ frontier (by decide) (by decide) (by decide)
  have hfr₁' : y.regs frontier ≤ z₁.regs frontier := le_of_eq hfr₁.symm
  have hmm₁ : ∀ c < y.regs frontier, z₁.mem c = y.mem c := fun c _ => by rw [hm₁]
  obtain ⟨a₀, b₀, hQa, hQb, ha₀, hg₀, hl₀, haM, hbM⟩ : ∃ a₀ b₀,
      Placed w f F₀ z₁ ua a₀ ∧ Placed w f F₀ z₁ ub b₀ ∧ a₀ % 2 = 1 ∧
        Nat.gcd a₀ b₀ = Nat.gcd a b ∧ Nat.log 2 a₀ + Nat.log 2 b₀ = Nat.log 2 a + Nat.log 2 b ∧
        a₀ ≤ max A B ∧ b₀ ≤ max A B := by
    by_cases hae : a % 2 = 0
    · obtain ⟨hu, hv⟩ := hpos (by rw [hbA, hone]; omega)
      exact ⟨b, a, hPb.transfer hu hfr₁' hmm₁, hPa.transfer hv hfr₁' hmm₁, by omega,
        Nat.gcd_comm b a, by omega, le_max_of_le_right hbB', le_max_of_le_left haA⟩
    · obtain ⟨hu, hv⟩ := hneg (by rw [hbA, hone]; omega)
      exact ⟨a, b, hPa.transfer hu hfr₁' hmm₁, hPb.transfer hv hfr₁' hmm₁, by omega, rfl, rfl,
        le_max_of_le_left haA, le_max_of_le_right hbB'⟩
  have hμ₀ : oddMeasure a₀ b₀ ≤ 2 * (Nat.log 2 A + Nat.log 2 B) + 1 := by
    unfold oddMeasure
    have := Nat.mod_lt b₀ (show 0 < 2 by norm_num)
    omega
  have r₂ : ExecWithin w (ram[ len ← *ub ] : Code .standard 32) z₁
      (z₁.set len (z₁.mem (z₁.regs ub))) 1 := ExecWithin.load
  refine ⟨a₀, b₀, z₁, z₁.set len (z₁.mem (z₁.regs ub)), r₁, r₂, ?_, hμ₀, hk⟩
  have hlen_ne (j : Fin 32) (hj : j ≠ len) :
      (z₁.set len (z₁.mem (z₁.regs ub))).regs j = z₁.regs j := Data.set_regs_of_ne hj _
  refine ⟨Fixed.of_regs hfix (fun j hj => ?_) (fun c _ => ?_), ?_, ?_, ?_, ?_, ?_, ha₀, haM, hbM,
    by rw [hg₀]; exact hg, ?_⟩
  · obtain ⟨-, -, hjua, hjub, -, -, -, -, hjlen, hjtmp⟩ := hj.props
    rw [hlen_ne j hjlen, hj₁ j hjua hjub hjtmp]
  · show z₁.mem c = y.mem c
    rw [hm₁]
  · rw [hlen_ne kc (by decide), hj₁ kc (by decide) (by decide) (by decide), hkc]
  · rw [hlen_ne frontier (by decide), hfr₁]; exact hF₀
  · rw [hlen_ne frontier (by decide), hfr₁]
    have := Nat.mul_le_mul_right C hμ₀
    omega
  · exact hQa.transfer (hlen_ne ua (by decide)) (le_of_eq (hlen_ne frontier (by decide)).symm)
      (fun c _ => rfl)
  · exact hQb.transfer (hlen_ne ub (by decide)) (le_of_eq (hlen_ne frontier (by decide)).symm)
      (fun c _ => rfl)
  · rw [Data.set_regs_self]; exact hQb.1.1

/-- Binary gcd for `A > 0`: the setup, the three loops, and the move of the result to the
reserved cells at `f`. The program runs it for `A, B > 0`, but `B = 0` would do as well: the first
loop then halves `a` until it is odd, and the second loop does not run. -/
def main : Code .standard 32 := ram[
  ⟪setup⟫;
  while sb < one do [ ⟪twoStep⟫ ];
  if bA < one then [ ⟪swap⟫ ] else [ tmp ← ua ];
  len ← *ub;
  while zero < len do [ ⟪oddStep⟫ ];
  while zero < kc do [ ⟪dblStep⟫ ];
  ⟪moveDown⟫ ]

/-- **Binary gcd for `A > 0`.** For `A > 0` and any `B`, with blocks at `pA` and `pB` below the
frontier `f`, and `f + d + 1 + (4 log₂ A + 2 log₂ B + 1) (d + 2)` fitting a word for
`d = ℓ_A + ℓ_B`, `main` writes `gcd A B` at `f` and sets the frontier to the end of its block,
within `(4 log₂ A + 2 log₂ B + 1) (bodyTime d + 2) + 7 d + 64` instructions. The registers and
memory of `Fixed` are unchanged; in particular `res` holds `f`. -/
theorem main_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 32) {A B pA pB f d : ℕ} (hA0 : 0 < A)
    (hd : digitLen w A + digitLen w B = d)
    (hpa : x.regs pa = pA) (hpb : x.regs pb = pB)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hone : x.regs one = 1) (hzero : x.regs zero = 0)
    (hA : Holds w x.mem pA A) (hAf : blockEnd w pA A ≤ f)
    (hB : Holds w x.mem pB B) (hBf : blockEnd w pB B ≤ f)
    (hfit : Fits w (f + d + 1 + (4 * Nat.log 2 A + 2 * Nat.log 2 B + 1) * cells d)) :
    ∃ y, ExecWithin w main x y
        ((4 * Nat.log 2 A + 2 * Nat.log 2 B + 1) * (bodyTime d + 2) + 7 * d + 64) ∧
      Fixed w pA pB f x.mem y ∧ Holds w y.mem f (Nat.gcd A B) ∧
      y.regs frontier = blockEnd w f (Nat.gcd A B) := by
  have hla : digitLen w A ≤ d := by omega
  obtain ⟨F₀, hF₀⟩ : ∃ F₀, f + digitLen w A + 1 = F₀ := ⟨_, rfl⟩
  have hfF₀ : f ≤ F₀ := by omega
  have hsum : Nat.log 2 A * cells d + (2 * (Nat.log 2 A + Nat.log 2 B) + 1) * cells d +
      Nat.log 2 A * cells d = (4 * Nat.log 2 A + 2 * Nat.log 2 B + 1) * cells d := by ring
  have hfit₅ : Fits w (F₀ + Nat.log 2 A * cells d +
      (2 * (Nat.log 2 A + Nat.log 2 B) + 1) * cells d + Nat.log 2 A * cells d) :=
    hfit.of_le (by omega)
  have hfit₄ : Fits w (F₀ + Nat.log 2 A * cells d +
      (2 * (Nat.log 2 A + Nat.log 2 B) + 1) * cells d) := hfit₅.of_le (by omega)
  have hfit₂ : Fits w (F₀ + Nat.log 2 A * cells d) := hfit₄.of_le (by omega)
  -- setup
  obtain ⟨y₁, r₁, hI₁⟩ := setup_exec hw x (cells d) hpa hpb hbeta hhalf hf hone hzero hA hAf hB
    hBf (hF₀ ▸ hfit₂.of_le (by omega))
  rw [hF₀] at hI₁
  -- the first loop
  obtain ⟨k, y₂, r₂, hI₂, hc₂⟩ := loop_ghost (cond := .lt sb one) (body := twoStep)
    (TwoInv w A B pA pB f F₀ (cells d) x.mem) (fun k => Nat.log 2 A - k)
    (fun k y hy hc => twoStep_step hw hA0 hfF₀ hd.le hfit₂ k y hy hc) hI₁
  have r₂' : ExecWithin w (.loop (.lt sb one) twoStep) y₁ y₂
      ((Nat.log 2 A - 0) * (bodyTime d + 2) + 2) := r₂
  rw [Nat.sub_zero] at r₂'
  -- `a` odd
  obtain ⟨a₀, b₀, y₃, y₄, r₃, r₄, hI₄, hμ₀, hk⟩ := toOdd_exec hA0 y₂ hI₂ hc₂
  -- the second loop
  obtain ⟨⟨g, b'⟩, y₅, r₅, hI₅, hc₅⟩ := loop_ghost (cond := .lt zero len) (body := oddStep)
    (fun ab y => OddInv w A B pA pB f F₀ (cells d) k (F₀ + Nat.log 2 A * cells d +
      (2 * (Nat.log 2 A + Nat.log 2 B) + 1) * cells d) x.mem ab.1 ab.2 y)
    (fun ab => oddMeasure ab.1 ab.2)
    (fun ab y hy hc => by
      obtain ⟨a', b'', z, h1, h2, h3⟩ := oddStep_step hw hfF₀ hd.le hfit₄ ab.1 ab.2 y hy hc
      exact ⟨(a', b''), z, h1, h2, h3⟩) (s := (a₀, b₀)) hI₄
  have r₅' : ExecWithin w (.loop (.lt zero len) oddStep) y₄ y₅
      (oddMeasure a₀ b₀ * (bodyTime d + 2) + 2) := r₅
  have hI₅' : OddInv w A B pA pB f F₀ (cells d) k (F₀ + Nat.log 2 A * cells d +
      (2 * (Nat.log 2 A + Nat.log 2 B) + 1) * cells d) x.mem g b' y₅ := hI₅
  obtain ⟨hfix₅, hkc₅, hF₀₅, hbud₅, hPa₅, -, -, -, -, hgcd, hlen₅⟩ := hI₅'
  have hb' : b' = 0 := by
    have h : ¬y₅.regs zero < y₅.regs len := hc₅
    rw [hfix₅.2.2.2.2.2.2.1, hlen₅] at h
    rcases Nat.eq_zero_or_pos b' with h0 | h0
    · exact h0
    · exact absurd (digitLen_pos hw h0) h
  rw [hb', Nat.gcd_zero_right] at hgcd
  have hgA : g * 2 ^ k ≤ A := by rw [hgcd]; exact Nat.gcd_le_left B hA0
  -- the third loop
  have hI₅'' : DblInv w pA pB f F₀ (cells d) g k (F₀ + Nat.log 2 A * cells d +
      (2 * (Nat.log 2 A + Nat.log 2 B) + 1) * cells d + Nat.log 2 A * cells d) x.mem k y₅ := by
    refine ⟨hfix₅, hkc₅, le_rfl, hF₀₅, ?_, ?_⟩
    · have := Nat.mul_le_mul_right (cells d) hk
      omega
    · rw [Nat.sub_self, pow_zero, Nat.mul_one]; exact hPa₅
  obtain ⟨j, y₆, r₆, hI₆, hc₆⟩ := loop_ghost (cond := .lt zero kc) (body := dblStep)
    (DblInv w pA pB f F₀ (cells d) g k (F₀ + Nat.log 2 A * cells d +
      (2 * (Nat.log 2 A + Nat.log 2 B) + 1) * cells d + Nat.log 2 A * cells d) x.mem)
    (fun j => j) (fun j y hy hc => dblStep_step hw hfF₀ hd.le hgA hfit₅ j y hy hc) hI₅''
  have r₆' : ExecWithin w (.loop (.lt zero kc) dblStep) y₅ y₆ (k * (bodyTime d + 2) + 2) := r₆
  obtain ⟨hfix₆, hkc₆, -, hF₀₆, hbud₆, hP₆⟩ := hI₆
  have hj0 : j = 0 := by
    have h : ¬y₆.regs zero < y₆.regs kc := hc₆
    rw [hfix₆.2.2.2.2.2.2.1, hkc₆] at h
    omega
  subst hj0
  rw [Nat.sub_zero, hgcd] at hP₆
  obtain ⟨hH₆, hE₆, hD₆⟩ := hP₆
  -- move the result down
  have hlG : digitLen w (Nat.gcd A B) ≤ digitLen w A := digitLen_mono (Nat.gcd_le_left B hA0)
  obtain ⟨y₇, r₇, h7H, h7fr, h7m, h7j⟩ := moveDown_exec hw y₆ (G := Nat.gcd A B)
    (p := y₆.regs ua) (f := f) rfl hfix₆.2.2.2.2.1 hfix₆.2.2.2.2.2.1 hH₆
    (by
      rcases hD₆ with h | h
      · exact Or.inl h
      · exact Or.inr (by unfold blockEnd; omega))
    (hfit.of_le (by omega)) (hfit.of_le (by unfold blockEnd; omega))
  refine ⟨y₇, ?_, Fixed.of_regs hfix₆ (fun j hj => ?_) h7m, h7H, h7fr⟩
  · have hμX := Nat.mul_le_mul_right (bodyTime d + 2) hμ₀
    have hkX := Nat.mul_le_mul_right (bodyTime d + 2) hk
    have hX : Nat.log 2 A * (bodyTime d + 2) +
        (2 * (Nat.log 2 A + Nat.log 2 B) + 1) * (bodyTime d + 2) +
        Nat.log 2 A * (bodyTime d + 2) =
        (4 * Nat.log 2 A + 2 * Nat.log 2 B + 1) * (bodyTime d + 2) := by ring
    unfold main
    exact (r₁.seq (r₂'.seq (r₃.seq (r₄.seq (r₅'.seq (r₆'.seq r₇)))))).mono (by omega)
  · obtain ⟨h16, hjf, -, -, -, -, -, -, hjlen, -⟩ := hj.props
    exact h7j j h16 hjlen hjf

/-! ### The program -/

/-- The binary gcd: copy `B` if `A = 0`, copy `A` if `B = 0`, and run `main` otherwise. -/
def program : Code .standard 32 := ram[
  one ← #1; zero ← #0; len ← *pa;
  if zero < len then [
    len ← *pb;
    if zero < len then [ ⟪main⟫ ] else [ ⟪copyOut pa⟫ ] ] else [ ⟪copyOut pb⟫ ] ]

/-- The instruction bound, for `n = log₂ A + log₂ B + 2` and the digit count `d = ℓ_A + ℓ_B`. -/
def time (n d : ℕ) : ℕ := 4 * n * (56 * d + 82)

/-- The cells used at and above the frontier, for `n = log₂ A + log₂ B + 2` and the digit count
`d = ℓ_A + ℓ_B`: the `ℓ_A + 1` reserved cells, and at most `d + 2` cells in each of the at most
`4 n` rounds. -/
def alloc (n d : ℕ) : ℕ := 4 * n * (d + 2) + d + 1

/-- The bound of `main`, and the six instructions before it, are within `time`. -/
theorem main_time_le (LA LB d : ℕ) :
    (4 * LA + 2 * LB + 1) * (bodyTime d + 2) + 7 * d + 64 + 6 ≤ time (LA + LB + 2) d := by
  unfold time
  have h1 : bodyTime d + 2 = 56 * d + 82 := by unfold bodyTime; omega
  rw [h1]
  have h2 := Nat.mul_le_mul_right (56 * d + 82)
    (show 4 * LA + 2 * LB + 1 + 7 ≤ 4 * (LA + LB + 2) by omega)
  rw [Nat.add_mul] at h2
  omega

/-- The cells of `main` are within `alloc`. -/
theorem main_alloc_le (LA LB d : ℕ) :
    d + 1 + (4 * LA + 2 * LB + 1) * cells d ≤ alloc (LA + LB + 2) d := by
  unfold alloc cells
  have := Nat.mul_le_mul_right (d + 2) (show 4 * LA + 2 * LB + 1 ≤ 4 * (LA + LB + 2) by omega)
  omega

/-- **Greatest common divisor.** For `w ≥ 2`, the blocks of `A` at `pa` and `B` at `pb` ending at
or below the frontier `f`, the radix in `beta`, the half width `w / 2` in `half`, and the largest
address `f + alloc n d` fitting a word, where `n = log₂ A + log₂ B + 2` and `d = ℓ_A + ℓ_B` for the
digit counts `ℓ_A`, `ℓ_B`, the program writes `Nat.gcd A B` as a fresh canonical block at `f`,
leaves `f` in `res` and sets the frontier to the end of the block, within `time n d =
4 n (56 d + 82)` instructions. Memory below `f` and the registers `beta`, `half`, `pa` and `pb`
are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 32) {A B f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpa : Holds w x.mem (x.regs pa) A) (hpaf : blockEnd w (x.regs pa) A ≤ f)
    (hpb : Holds w x.mem (x.regs pb) B) (hpbf : blockEnd w (x.regs pb) B ≤ f)
    (hfit : Fits w (f + alloc (Nat.log 2 A + Nat.log 2 B + 2) (digitLen w A + digitLen w B))) :
    ∃ y, ExecWithin w program x y
        (time (Nat.log 2 A + Nat.log 2 B + 2) (digitLen w A + digitLen w B)) ∧
      y.regs res = f ∧ Holds w y.mem f (Nat.gcd A B) ∧
      blockEnd w f (Nat.gcd A B) ≤ y.regs frontier ∧
      y.regs frontier ≤
        f + alloc (Nat.log 2 A + Nat.log 2 B + 2) (digitLen w A + digitLen w B) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ v, x.regs pb = v := ⟨_, rfl⟩
  rw [hpA] at hpa hpaf ⊢
  rw [hpB] at hpb hpbf ⊢
  obtain ⟨d, hd⟩ : ∃ d, digitLen w A + digitLen w B = d := ⟨_, rfl⟩
  rw [hd] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hT : 8 * (56 * d + 82) ≤ time (Nat.log 2 A + Nat.log 2 B + 2) d := by
    unfold time
    exact Nat.mul_le_mul_right _ (by omega)
  have hAl : d + 1 ≤ alloc (Nat.log 2 A + Nat.log 2 B + 2) d := by unfold alloc; omega
  have hpa0 : x.mem pA = digitLen w A := hpa.1
  have hpb0 : x.mem pB = digitLen w B := hpb.1
  unfold program
  rcases Nat.eq_zero_or_pos A with hA0 | hA0
  · -- `A = 0`: the gcd is `B`
    subst hA0
    rw [Nat.gcd_zero_left]
    have hlA : digitLen w 0 = 0 := digitLen_zero w
    wram_exec [hpA, hpa0, hlA]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨y, r, hres, hH, hlo, hhi, hmem, hj⟩ :=
      copyOut_exec hw x₁ (p := pb) (N := B) (F := f)
        (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf])
        (by subst hx₁; wram_simp [hpB]; exact hpb) (by subst hx₁; wram_simp [hpB]; exact hpbf)
        (hfit.of_le (by unfold NatCopy.alloc; omega))
    unfold NatCopy.alloc at hhi
    refine WP.of_execWithin r ⟨by unfold NatCopy.time; omega, hres, hH, hlo, by omega,
      fun a ha => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmem a ha]; subst hx₁; rfl
    · rw [hj beta (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hbeta]
    · rw [hj half (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hhalf]
    · rw [hj pa (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hpA]
    · rw [hj pb (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hpB]
  · have hlA : 0 < digitLen w A := digitLen_pos hw hA0
    rcases Nat.eq_zero_or_pos B with hB0 | hB0
    · -- `B = 0`: the gcd is `A`
      subst hB0
      rw [Nat.gcd_zero_right]
      have hlB : digitLen w 0 = 0 := digitLen_zero w
      wram_exec [hpA, hpa0, hlA, hpB, hpb0, hlB]
      refine WP.name fun x₁ hx₁ => ?_
      obtain ⟨y, r, hres, hH, hlo, hhi, hmem, hj⟩ :=
        copyOut_exec hw x₁ (p := pa) (N := A) (F := f)
          (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hf])
          (by subst hx₁; wram_simp [hpA]; exact hpa) (by subst hx₁; wram_simp [hpA]; exact hpaf)
          (hfit.of_le (by unfold NatCopy.alloc; omega))
      unfold NatCopy.alloc at hhi
      refine WP.of_execWithin r ⟨by unfold NatCopy.time; omega, hres, hH, hlo, by omega,
        fun a ha => ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmem a ha]; subst hx₁; rfl
      · rw [hj beta (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hbeta]
      · rw [hj half (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hhalf]
      · rw [hj pa (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hpA]
      · rw [hj pb (by decide) (by decide) (by decide)]; subst hx₁; wram_simp [hpB]
    · -- `A, B > 0`: binary gcd
      have hlB : 0 < digitLen w B := digitLen_pos hw hB0
      wram_exec [hpA, hpa0, hlA, hpB, hpb0, hlB]
      refine WP.name fun x₁ hx₁ => ?_
      obtain ⟨y, r, hfix, hH, hfr⟩ := main_exec hw x₁ hA0 hd
        (by subst hx₁; wram_simp [hpA]) (by subst hx₁; wram_simp [hpB])
        (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hhalf])
        (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
        (by subst hx₁; exact hpa) hpaf (by subst hx₁; exact hpb) hpbf
        (hfit.of_le (by
          have := main_alloc_le (Nat.log 2 A) (Nat.log 2 B) d
          omega))
      obtain ⟨hypa, hypb, hybeta, hyhalf, hyres, -, -, hymem⟩ := hfix
      have hlG : digitLen w (Nat.gcd A B) ≤ digitLen w A := digitLen_mono (Nat.gcd_le_left B hA0)
      refine WP.of_execWithin r ⟨by
          have := main_time_le (Nat.log 2 A) (Nat.log 2 B) d
          omega, hyres, hH, le_of_eq hfr.symm, by rw [hfr]; unfold blockEnd; omega,
        fun a ha => ?_, hybeta, hyhalf, hypa, hypb⟩
      rw [hymem a ha]; subst hx₁; rfl

/-- **Greatest common divisor on renamed registers.** `NatGcd.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 32 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {A B f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpa : Holds w x.mem (x.regs (g pa)) A) (hpaf : blockEnd w (x.regs (g pa)) A ≤ f)
    (hpb : Holds w x.mem (x.regs (g pb)) B) (hpbf : blockEnd w (x.regs (g pb)) B ≤ f)
    (hfit : Fits w (f + alloc (Nat.log 2 A + Nat.log 2 B + 2) (digitLen w A + digitLen w B))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time (Nat.log 2 A + Nat.log 2 B + 2) (digitLen w A + digitLen w B)) ∧
      y.regs (g res) = f ∧ Holds w y.mem f (Nat.gcd A B) ∧
      blockEnd w f (Nat.gcd A B) ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤
        f + alloc (Nat.log 2 A + Nat.log 2 B + 2) (digitLen w A + digitLen w B) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ i, (∀ j, g j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, hy, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpa hpaf hpb hpbf hfit)
  exact ⟨y, hy, h1, h2, h3, h4, h5, h6, h7, h8, h9, hframe⟩

end NatGcd

end SingleExponentialLIP.WordRAM
