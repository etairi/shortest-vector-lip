import SingleExponentialLIP.WordRAM.Bignum.Basic

/-!
# Multi-word subtraction on the word RAM

Schoolbook subtraction `A - B` of multi-word natural numbers with `B ≤ A`, in the block
representation `SingleExponentialLIP.WordRAM.Holds` of `Bignum/Basic.lean`, and the trimming of
zero top digits that makes the result canonical. Both belong to the multi-word arithmetic with
which the algorithm is run on the word RAM, for its bit-cost bound (Theorem 1 of the paper, and
Theorem 3 of its Section 6). This file proves no statement of the paper itself.

## Algorithm

With `β = radix w`, `NatSub.program` reads `la = mem pa` and `lb = mem pb` and, for
`i = 0, …, la - 1`, computes `t = (a_i + β) - b_i - borrow` (with `b_i = 0` for `i ≥ lb`), writes
`t % β` at `f + 1 + i` and sets `borrow := 1 - t / β`. Since `b_i + borrow ≤ β ≤ a_i + β` and
`t < 2 β`, none of these truncated subtractions of the standard basis truncates. The program then
writes `la` into the length cell `f`, advances the frontier to `f + 1 + la`, and calls
`NatTrim.program`, which lowers the length cell while the top digit is zero.

Correctness rests on the borrow invariant `NatSub.sum_digitAt_add`,
`Σ_{i<j} d_i β^i + Σ_{i<j} b_i β^i = Σ_{i<j} a_i β^i + borrow_j β^j`. At `j = la` the written
digits represent a number below `β^la`, so `B ≤ A` forces the final borrow to be `0` and the
digits represent `A - B` (`NatSub.sum_digitAt_eq_sub`). Trimming removes trailing zeros of the
little-endian digit list, which keeps its value (`holds_of_trim`).

## Main definitions

* `NatTrim.program`, `NatTrim.time`: trimming, within `6 n + 9` instructions for `n` cells.
* `NatSub.program`, `NatSub.time`, `NatSub.alloc`: subtraction, within `22 (la + lb) + 22`
  instructions, advancing the frontier by at most `la + 1`.
* `NatSub.borrowAt`, `NatSub.digitAt`: the borrows and digits of the schoolbook subtraction.
* `digit`: the `i`-th digit of a number, `0` above the top digit.

## Main results

* `holds_of_trim`: a digit list with its trailing zeros cut off forms a canonical block.
* `NatTrim.exec`, `NatTrim.exec_rename`: the trimming routine.
* `NatSub.sum_digitAt_eq_sub`: the schoolbook subtraction computes `A - B`.
* `NatSub.exec`, `NatSub.exec_rename`: the subtraction routine.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Digit lists -/

/-- **Trimming a digit list.** Let the entries of `ds` be below the radix, those at indices
`≥ ℓ` be zero, and the entry at index `ℓ - 1` be nonzero when `ℓ > 0`. Then a block of length `ℓ`
holding the first `ℓ` entries of `ds` stores `Nat.ofDigits (radix w) ds`. -/
theorem holds_of_trim {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p ℓ : ℕ} (ds : List ℕ)
    (hlt : ∀ d ∈ ds, d < radix w) (hℓ : ℓ ≤ ds.length)
    (hzero : ∀ i, ℓ ≤ i → i < ds.length → ds.getD i 0 = 0)
    (htop : 0 < ℓ → ds.getD (ℓ - 1) 0 ≠ 0)
    (h0 : m p = ℓ) (h1 : ∀ i < ℓ, m (p + 1 + i) = ds.getD i 0) :
    Holds w m p (Nat.ofDigits (radix w) ds) := by
  have hdrop : ds.drop ℓ = List.replicate (ds.length - ℓ) 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun d hd => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hd
    have hk' : ℓ + k < ds.length := by simp at hk; omega
    rw [List.getElem_drop, ← List.getD_eq_getElem _ 0 hk']
    exact hzero _ (by omega) hk'
  have hval : Nat.ofDigits (radix w) (ds.take ℓ) = Nat.ofDigits (radix w) ds := by
    conv_rhs => rw [← List.take_append_drop ℓ ds, hdrop]
    rw [Nat.ofDigits_append_replicate_zero]
  have hlen : (ds.take ℓ).length = ℓ := by simp [hℓ]
  rw [← hval]
  refine Holds.of_digits hw (ds.take ℓ) (fun d hd => hlt d (List.mem_of_mem_take hd)) ?_ ?_ ?_
  · intro hne
    have hpos : 0 < ℓ := by
      rw [← hlen]
      exact List.length_pos_iff.2 hne
    rw [List.getLast_take, List.getElem?_eq_getElem (by omega), Option.getD_some,
      ← List.getD_eq_getElem _ 0]
    exact htop hpos
  · rw [h0, hlen]
  · intro i hi
    rw [hlen] at hi
    rw [h1 i hi, List.getD_eq_getElem _ 0 (by omega),
      List.getD_eq_getElem _ 0 (by rw [hlen]; omega), List.getElem_take]

/-- A list of `n` digits below the radix represents a number with at most `n` canonical digits;
so the block left by `NatTrim.exec` ends at most `ds.length + 1` cells after its address. -/
theorem digitLen_ofDigits_le {w : ℕ} (hw : 2 ≤ w) (ds : List ℕ) (hlt : ∀ d ∈ ds, d < radix w) :
    digitLen w (Nat.ofDigits (radix w) ds) ≤ ds.length := by
  rw [digitLen, digitsOf, Nat.digits_length_le_iff (one_lt_radix hw)]
  exact Nat.ofDigits_lt_base_pow_length (one_lt_radix hw) hlt

/-! ### Trimming zero top digits -/

namespace NatTrim

/-- The address of the block (preserved). -/
abbrev ptr : Fin 6 := 0
/-- The digit count, decreased while the top digit is zero, and written back at the end. -/
abbrev len : Fin 6 := 1
/-- Address scratch. -/
abbrev addr : Fin 6 := 2
/-- The top digit `mem (ptr + len)`, or `1` when `len = 0`. -/
abbrev top : Fin 6 := 3
/-- Constant zero. -/
abbrev zero : Fin 6 := 4
/-- Constant one. -/
abbrev one : Fin 6 := 5

/-- Read the top digit `mem (ptr + len)` into `top`, or `1` into `top` when `len = 0`. -/
def probe : Code .standard 6 :=
  ram[ if zero < len then [ addr ← ptr + len; top ← *addr ] else [ top ← one ] ]

/-- Drop one zero top digit and read the next one. -/
def body : Code .standard 6 := ram[ len ← len - one; ⟪probe⟫ ]

/-- Decrease the digit count of the block at `ptr` while its top digit is zero, and write it
back to `mem ptr`. -/
def program : Code .standard 6 := ram[
  zero ← #0; one ← #1; len ← *ptr; ⟪probe⟫; while top = zero do [ ⟪body⟫ ]; *ptr ← len ]

/-- The instruction bound for a block of `n` cells. -/
def time (n : ℕ) : ℕ := 6 * n + 9

private theorem probe_exec {w : ℕ} (y : Data 6) {p k : ℕ} {ds : List ℕ}
    (hp : y.regs ptr = p) (hz : y.regs zero = 0) (ho : y.regs one = 1) (hk : y.regs len = k)
    (hkn : k ≤ ds.length) (h1 : ∀ i < ds.length, y.mem (p + 1 + i) = ds.getD i 0)
    (hfit : Fits w (p + ds.length)) :
    ∃ z, ExecWithin w probe y z 3 ∧ z.regs ptr = p ∧ z.regs zero = 0 ∧ z.regs one = 1 ∧
      z.regs len = k ∧ z.mem = y.mem ∧
      z.regs top = if 0 < k then ds.getD (k - 1) 0 else 1 := by
  unfold probe
  wram_exec [hp, hz, ho, hk]
  · wram_simp [hp, hz, ho, hk, hc]
    rw [← h1 (k - 1) (by omega)]
    congr 1
    omega
  · wram_simp [hp, hz, ho, hk, hc]

/-- **Trimming.** Let the block at `p` have length cell `ds.length` and cells holding the entries
of `ds`, all below the radix, possibly with zero top entries. The program lowers the length cell
past the zero top entries, so that the block stores `Nat.ofDigits (radix w) ds`, within
`6 ds.length + 9` instructions; no other memory cell changes. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 6) {p : ℕ} (ds : List ℕ) (hp : x.regs ptr = p)
    (hlt : ∀ d ∈ ds, d < radix w) (h0 : x.mem p = ds.length)
    (h1 : ∀ i < ds.length, x.mem (p + 1 + i) = ds.getD i 0) (hfit : Fits w (p + ds.length)) :
    ∃ y, ExecWithin w program x y (time ds.length) ∧
      Holds w y.mem p (Nat.ofDigits (radix w) ds) ∧ (∀ a, a ≠ p → y.mem a = x.mem a) ∧
      y.regs ptr = p := by
  have h1w : Fits w 1 := fits_one (by omega)
  let I (y : Data 6) : Prop :=
    y.regs ptr = p ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧ y.mem = x.mem ∧
      y.regs len ≤ ds.length ∧ (∀ i, y.regs len ≤ i → i < ds.length → ds.getD i 0 = 0) ∧
      y.regs top = if 0 < y.regs len then ds.getD (y.regs len - 1) 0 else 1
  have hbody (y : Data 6) (hy : I y) (hc : (Cond.eq top zero).Holds y) :
      ∃ z, ExecWithin w body y z 4 ∧ I z ∧ z.regs len < y.regs len := by
    obtain ⟨hyp, hyz, hyo, hym, hyl, hysuf, hytop⟩ := hy
    obtain ⟨k, hk⟩ : ∃ k, y.regs len = k := ⟨_, rfl⟩
    rw [hk] at hyl hysuf hytop
    have htop0 : y.regs top = 0 := by rw [Cond.holds_eq, hyz] at hc; exact hc
    have hk0 : 0 < k := by
      by_contra hk0
      rw [ite_eq_right hk0] at hytop
      omega
    have hdk : ds.getD (k - 1) 0 = 0 := by rw [ite_eq_left hk0] at hytop; omega
    unfold body
    wram_exec [hk, hyo]
    refine WP.name fun y₁ hy₁ => ?_
    have hy₁m : y₁.mem = x.mem := by subst hy₁; wram_simp [hym]
    obtain ⟨z, hz, hzp, hzz, hzo, hzl, hzm, hzt⟩ := probe_exec y₁ (k := k - 1) (ds := ds)
      (by subst hy₁; wram_simp [hyp]) (by subst hy₁; wram_simp [hyz])
      (by subst hy₁; wram_simp [hyo]) (by subst hy₁; wram_simp [hk]) (by omega)
      (fun i hi => by rw [hy₁m]; exact h1 i hi) hfit
    refine WP.of_execWithin hz ⟨by omega, ⟨hzp, hzz, hzo, by rw [hzm, hy₁m], by omega,
      fun i hi hin => ?_, by rw [hzt, hzl]⟩, by omega⟩
    rcases Nat.lt_or_ge i k with hik | hik
    · rw [show i = k - 1 by omega]
      exact hdk
    · exact hysuf i hik hin
  unfold program time
  wram_exec [hp, h0]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨x₂, hrun₂, h2p, h2z, h2o, h2l, h2m, h2t⟩ := probe_exec x₁ (k := ds.length) (ds := ds)
    (by subst hx₁; wram_simp [hp]) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp [hp, h0]) le_rfl
    (fun i hi => by subst hx₁; wram_simp [h1 i hi]) hfit
  have hx₂m : x₂.mem = x.mem := by rw [h2m, hx₁]; wram_simp
  have hx₂ : I x₂ := ⟨h2p, h2z, h2o, hx₂m, by omega, fun i hi hin => by omega, by rw [h2t, h2l]⟩
  obtain ⟨y, hrun, ⟨hyp, hyz, -, hym, hyl, hysuf, hytop⟩, hyc⟩ :=
    ExecWithin.loop_invariant I (fun y => y.regs len) hbody hx₂
  refine WP.of_execWithin hrun₂ (WP.seq (WP.of_execWithin hrun ?_))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, y.regs len = ℓ := ⟨_, rfl⟩
  rw [hℓ] at hyl hysuf hytop
  have htopℓ : 0 < ℓ → ds.getD (ℓ - 1) 0 ≠ 0 := by
    intro hpos
    have hne : y.regs top ≠ 0 := fun h => hyc (by rw [Cond.holds_eq, h, hyz])
    rwa [hytop, ite_eq_left hpos] at hne
  wram_exec [hyp, hℓ]
  refine ⟨holds_of_trim hw ds hlt hyl hysuf htopℓ (Data.write_mem_self y p ℓ) (fun i hi => ?_),
    fun a ha => ?_, hyp⟩
  · rw [Data.write_mem, Function.update_of_ne (by omega), hym, h1 i (by omega)]
  · rw [Data.write_mem, Function.update_of_ne ha, hym]

/-- Run the trimming routine on any injectively chosen registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 6 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {p : ℕ} (ds : List ℕ) (hp : x.regs (g ptr) = p) (hlt : ∀ d ∈ ds, d < radix w)
    (h0 : x.mem p = ds.length) (h1 : ∀ i < ds.length, x.mem (p + 1 + i) = ds.getD i 0)
    (hfit : Fits w (p + ds.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time ds.length) ∧
      Holds w y.mem p (Nat.ofDigits (radix w) ds) ∧ (∀ a, a ≠ p → y.mem a = x.mem a) ∧
      y.regs (g ptr) = p ∧ ∀ k, (∀ j, g j ≠ k) → y.regs k = x.regs k := by
  obtain ⟨y, hy, ⟨hH, hm, hp'⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) ds hp hlt h0 h1 hfit)
  exact ⟨y, hy, hH, hm, hp', hframe⟩

end NatTrim

/-! ### Digit sums -/

/-- The `i`-th base-`radix w` digit of `N`, least significant first, and `0` above the top
digit. -/
def digit (w N i : ℕ) : ℕ := (digitsOf w N).getD i 0

/-- Every digit, including the zeros above the top digit, is below the radix. -/
theorem digit_lt_radix {w : ℕ} (hw : 2 ≤ w) (N i : ℕ) : digit w N i < radix w :=
  getD_digitsOf_lt_radix hw N i

/-- The value of the digit list `g 0, …, g (n - 1)`. -/
theorem ofDigits_map_range (b : ℕ) (g : ℕ → ℕ) (n : ℕ) :
    Nat.ofDigits b ((List.range n).map g) = ∑ i ∈ Finset.range n, g i * b ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Finset.sum_range_succ]
    simp only [List.length_map, List.length_range, List.map_cons, List.map_nil,
      Nat.ofDigits_singleton]
    ring

/-- Summing the entries of a list, padded with zeros, against powers of the base gives its
value. -/
theorem sum_getD_mul_pow (b : ℕ) (L : List ℕ) {n : ℕ} (hn : L.length ≤ n) :
    ∑ i ∈ Finset.range n, L.getD i 0 * b ^ i = Nat.ofDigits b L := by
  induction L generalizing n with
  | nil => simp
  | cons d L ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [Finset.sum_range_succ', Nat.ofDigits_cons, ← ih (n := n) (by simp at hn; omega),
      Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-! ### Subtraction -/

namespace NatSub

/-- The borrow into position `j` of the schoolbook subtraction of the digit sequence `b` from
`a` in base `β`: `0` at the bottom, then `1 - t / β` for `t = a j + β - b j - borrowAt β a b j`.
-/
def borrowAt (β : ℕ) (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 1 - (a j + β - b j - borrowAt β a b j) / β

/-- The digit at position `j` of the schoolbook subtraction of `b` from `a` in base `β`. -/
def digitAt (β : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ := (a j + β - b j - borrowAt β a b j) % β

/-- There is no borrow into the lowest position. -/
theorem borrowAt_zero (β : ℕ) (a b : ℕ → ℕ) : borrowAt β a b 0 = 0 := rfl

/-- The borrow out of position `j`. -/
theorem borrowAt_succ (β : ℕ) (a b : ℕ → ℕ) (j : ℕ) :
    borrowAt β a b (j + 1) = 1 - (a j + β - b j - borrowAt β a b j) / β := rfl

/-- A borrow is `0` or `1`. -/
theorem borrowAt_le_one (β : ℕ) (a b : ℕ → ℕ) (j : ℕ) : borrowAt β a b j ≤ 1 := by
  cases j with
  | zero => simp [borrowAt_zero]
  | succ j => exact Nat.sub_le 1 _

/-- **One column.** For digits `a, b < β` and an incoming borrow `c ≤ 1`, let
`t = a + β - b - c`. The output digit `t % β` and the outgoing borrow `1 - t / β` satisfy
`a + β · (1 - t / β) = t % β + b + c`. -/
theorem column {β a b c : ℕ} (ha : a < β) (hb : b < β) (hc : c ≤ 1) :
    a + β * (1 - (a + β - b - c) / β) = (a + β - b - c) % β + b + c := by
  have hβ : 0 < β := by omega
  have hdm := Nat.div_add_mod (a + β - b - c) β
  have hq : (a + β - b - c) / β < 2 := by
    rw [Nat.div_lt_iff_lt_mul hβ]
    omega
  obtain ⟨q, hq'⟩ : ∃ q, (a + β - b - c) / β = q := ⟨_, rfl⟩
  rw [hq'] at hdm hq ⊢
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · simp only [mul_zero, zero_add, Nat.sub_zero, mul_one] at hdm ⊢
    omega
  · simp only [mul_one, Nat.sub_self, mul_zero, add_zero] at hdm ⊢
    omega

/-- **The borrow invariant.** After `j` columns, the digits written plus the digits of `b` equal
the digits of `a` plus the borrow at position `j`:
`Σ_{i<j} digitAt i β^i + Σ_{i<j} b i β^i = Σ_{i<j} a i β^i + borrowAt j β^j`. -/
theorem sum_digitAt_add {β : ℕ} {a b : ℕ → ℕ} (ha : ∀ j, a j < β) (hb : ∀ j, b j < β)
    (j : ℕ) :
    ∑ i ∈ Finset.range j, digitAt β a b i * β ^ i + ∑ i ∈ Finset.range j, b i * β ^ i =
      ∑ i ∈ Finset.range j, a i * β ^ i + borrowAt β a b j * β ^ j := by
  induction j with
  | zero => simp [borrowAt_zero]
  | succ j ih =>
    have hcol := column (ha j) (hb j) (borrowAt_le_one β a b j)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, borrowAt_succ,
      digitAt, pow_succ]
    have key := congrArg (· * β ^ j) hcol
    nlinarith [ih, key]

/-- **The difference.** For `B ≤ A`, the schoolbook subtraction of the digits of `B` from those of
`A`, over the `digitLen w A` positions of `A`, ends without borrow and yields `A - B`. -/
theorem sum_digitAt_eq_sub {w : ℕ} (hw : 2 ≤ w) {A B : ℕ} (hBA : B ≤ A) :
    ∑ i ∈ Finset.range (digitLen w A),
      digitAt (radix w) (digit w A) (digit w B) i * radix w ^ i = A - B := by
  have hinv := sum_digitAt_add (digit_lt_radix hw A) (digit_lt_radix hw B) (digitLen w A)
  have hA : ∑ i ∈ Finset.range (digitLen w A), digit w A i * radix w ^ i = A :=
    (sum_getD_mul_pow _ (digitsOf w A) le_rfl).trans (ofDigits_digitsOf w A)
  have hB : ∑ i ∈ Finset.range (digitLen w A), digit w B i * radix w ^ i = B :=
    (sum_getD_mul_pow _ (digitsOf w B) (Nat.le_length_digits_le _ _ _ hBA)).trans
      (ofDigits_digitsOf w B)
  have hW : ∑ i ∈ Finset.range (digitLen w A),
      digitAt (radix w) (digit w A) (digit w B) i * radix w ^ i < radix w ^ digitLen w A := by
    rw [← ofDigits_map_range]
    have h := Nat.ofDigits_lt_base_pow_length (one_lt_radix hw)
      (l := (List.range (digitLen w A)).map (digitAt (radix w) (digit w A) (digit w B)))
      (fun d hd => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hd
        exact Nat.mod_lt _ (by have := one_lt_radix hw; omega))
    simpa using h
  rw [hA, hB] at hinv
  have hc := borrowAt_le_one (radix w) (digit w A) (digit w B) (digitLen w A)
  rcases (by omega : borrowAt (radix w) (digit w A) (digit w B) (digitLen w A) = 0 ∨
      borrowAt (radix w) (digit w A) (digit w B) (digitLen w A) = 1) with h | h
  · rw [h] at hinv
    omega
  · rw [h] at hinv
    omega

/-- The frontier, the first free address; advanced past the result block. -/
abbrev frontier : Fin 16 := 0
/-- The address of the result block. -/
abbrev res : Fin 16 := 1
/-- The address of the block of `A` (preserved). -/
abbrev pa : Fin 16 := 2
/-- The address of the block of `B` (preserved). -/
abbrev pb : Fin 16 := 3
/-- The radix `radix w` (preserved). -/
abbrev beta : Fin 16 := 4
/-- The digit count of `A`. -/
abbrev la : Fin 16 := 5
/-- The digit count of `B`. -/
abbrev lb : Fin 16 := 6
/-- The digit index. -/
abbrev idx : Fin 16 := 7
/-- Address scratch. -/
abbrev addr : Fin 16 := 8
/-- The column value `t = a + β - b - borrow`. -/
abbrev acc : Fin 16 := 9
/-- The digit of `B`, then the output digit, then `t / β`. -/
abbrev aux : Fin 16 := 10
/-- The borrow. -/
abbrev borrow : Fin 16 := 11
/-- Constant one. -/
abbrev one : Fin 16 := 12
/-- The address `pa + 1` of the digits of `A`. -/
abbrev qa : Fin 16 := 13
/-- The address `pb + 1` of the digits of `B`. -/
abbrev qb : Fin 16 := 14
/-- The address `f + 1` of the digits of the result. -/
abbrev qr : Fin 16 := 15

/-- One column: `t := (a_i + β) - b_i - borrow` (with `b_i = 0` above the top digit of `B`),
write `t % β` at `f + 1 + i`, and set `borrow := 1 - t / β`. -/
def body : Code .standard 16 := ram[
  addr ← qa + idx; acc ← *addr; acc ← acc + beta;
  if idx < lb then [ addr ← qb + idx; aux ← *addr ] else [ aux ← #0 ];
  acc ← acc - aux; acc ← acc - borrow; aux ← acc % beta; addr ← qr + idx; *addr ← aux;
  aux ← acc / beta; borrow ← one - aux; idx ← idx + one ]

/-- The invariant of the column loop after `j` columns: the registers keep their roles, `borrow`
holds `borrowAt j`, and the cells `f + 1, …, f + j` hold the first `j` digits of the difference,
all other cells being those of the initial memory `m`. -/
def Inv (w A B f pa₀ pb₀ : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 16) : Prop :=
  y.regs frontier = f ∧ y.regs res = f ∧ y.regs pa = pa₀ ∧ y.regs pb = pb₀ ∧
    y.regs beta = radix w ∧ y.regs la = digitLen w A ∧ y.regs lb = digitLen w B ∧
    y.regs one = 1 ∧ y.regs qa = pa₀ + 1 ∧ y.regs qb = pb₀ + 1 ∧ y.regs qr = f + 1 ∧
    y.regs borrow = borrowAt (radix w) (digit w A) (digit w B) j ∧
    ∀ a, y.mem a = if f + 1 ≤ a ∧ a < f + 1 + j then
      digitAt (radix w) (digit w A) (digit w B) (a - (f + 1)) else m a

/-- Writing the next digit extends the written region by one cell. -/
private theorem mem_step {m y : ℕ → ℕ} {f j d : ℕ} (D : ℕ → ℕ) (hd : d = D j)
    (hym : ∀ a, y a = if f + 1 ≤ a ∧ a < f + 1 + j then D (a - (f + 1)) else m a) (a : ℕ) :
    Function.update y (f + 1 + j) d a =
      if f + 1 ≤ a ∧ a < f + 1 + (j + 1) then D (a - (f + 1)) else m a := by
  rcases eq_or_ne a (f + 1 + j) with rfl | ha
  · rw [Function.update_self, hd, ite_eq_left (by omega)]
    congr 1
    omega
  · rw [Function.update_of_ne ha, hym]
    split_ifs <;> first | rfl | omega

/-- One iteration of the column loop preserves the invariant, within `14` instructions. -/
private theorem step {w : ℕ} (hw : 2 ≤ w) {A B f pa₀ pb₀ : ℕ} {m : ℕ → ℕ}
    (hpa : Holds w m pa₀ A) (hpaf : blockEnd w pa₀ A ≤ f)
    (hpb : Holds w m pb₀ B) (hpbf : blockEnd w pb₀ B ≤ f)
    (hfit : Fits w (f + (digitLen w A + 1))) (y : Data 16)
    (hy : Inv w A B f pa₀ pb₀ m (y.regs idx) y) (hj : y.regs idx < digitLen w A) :
    ∃ z, ExecWithin w body y z 14 ∧ Inv w A B f pa₀ pb₀ m (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨j, hyi⟩ : ∃ j, y.regs idx = j := ⟨_, rfl⟩
  rw [hyi] at hy hj ⊢
  obtain ⟨hyf, hyres, hypa, hypb, hybeta, hyla, hylb, hyone, hyqa, hyqb, hyqr, hyc, hym⟩ := hy
  unfold blockEnd at hpaf hpbf
  have h1w : Fits w 1 := fits_one (by omega)
  have hβ1 := one_lt_radix hw
  have hβsq := radix_sq_le w
  have hlow : ∀ a < f + 1, y.mem a = m a := fun a ha => by
    rw [hym]
    exact ite_eq_right (by omega)
  have haj : y.mem (pa₀ + 1 + j) = digit w A j := by
    rw [hlow _ (by omega)]
    exact hpa.2 j hj
  have hajβ := digit_lt_radix hw A j
  have hbjβ := digit_lt_radix hw B j
  have hc1 := borrowAt_le_one (radix w) (digit w A) (digit w B) j
  have hfa : Fits w (digit w A j + radix w) := by
    unfold Fits
    nlinarith
  unfold Inv body
  by_cases hjb : j < digitLen w B
  · have hbj : y.mem (pb₀ + 1 + j) = digit w B j := by
      rw [hlow _ (by omega)]
      exact hpb.2 j hjb
    have hf2 : Fits w ((digit w A j + radix w - digit w B j -
        borrowAt (radix w) (digit w A) (digit w B) j) % radix w) :=
      hfa.of_le ((Nat.mod_le _ _).trans (by omega))
    have hf3 : Fits w ((digit w A j + radix w - digit w B j -
        borrowAt (radix w) (digit w A) (digit w B) j) / radix w) :=
      hfa.of_le ((Nat.div_le_self _ _).trans (by omega))
    have hf4 : Fits w (1 - (digit w A j + radix w - digit w B j -
        borrowAt (radix w) (digit w A) (digit w B) j) / radix w) := h1w.of_le (Nat.sub_le 1 _)
    wram_exec [hyf, hyres, hypa, hypb, hybeta, hyla, hylb, hyone, hyqa, hyqb, hyqr, hyc, hyi,
      haj, hbj]
    wram_simp [hyf, hyres, hypa, hypb, hybeta, hyla, hylb, hyone, hyqa, hyqb, hyqr, hyc,
      Data.write_mem]
    exact ⟨(borrowAt_succ _ _ _ j).symm, mem_step _ rfl hym⟩
  · have hb0 : digit w B j = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hjb)
    have hf2 : Fits w ((digit w A j + radix w -
        borrowAt (radix w) (digit w A) (digit w B) j) % radix w) :=
      hfa.of_le ((Nat.mod_le _ _).trans (by omega))
    have hf3 : Fits w ((digit w A j + radix w -
        borrowAt (radix w) (digit w A) (digit w B) j) / radix w) :=
      hfa.of_le ((Nat.div_le_self _ _).trans (by omega))
    have hf4 : Fits w (1 - (digit w A j + radix w -
        borrowAt (radix w) (digit w A) (digit w B) j) / radix w) := h1w.of_le (Nat.sub_le 1 _)
    wram_exec [hyf, hyres, hypa, hypb, hybeta, hyla, hylb, hyone, hyqa, hyqb, hyqr, hyc, hyi,
      haj]
    wram_simp [hyf, hyres, hypa, hypb, hybeta, hyla, hylb, hyone, hyqa, hyqb, hyqr, hyc,
      Data.write_mem]
    exact ⟨by rw [borrowAt_succ, hb0, Nat.sub_zero],
      mem_step _ (by rw [digitAt, hb0, Nat.sub_zero]) hym⟩

/-- The instruction bound. The loop runs over the `la` digits of `A` only; the bound is stated in
`la + lb`, like the bounds of the other routines. -/
def time (la lb : ℕ) : ℕ := 22 * (la + lb) + 22

/-- The memory bound: the result block `[f, f + 1 + la)`. -/
def alloc (la _lb : ℕ) : ℕ := la + 1

/-- The registers of the trimming routine: `ptr ↦ res`, `len ↦ idx`, `addr ↦ addr`,
`top ↦ acc`, `zero ↦ aux`, `one ↦ one`. -/
def trimRegs : Fin 6 → Fin 16 := ![res, idx, addr, acc, aux, one]

/-- The registers of the trimming routine are distinct. -/
theorem trimRegs_injective : trimRegs.Injective := by decide

/-- Subtract `B` (block at `pb`) from `A ≥ B` (block at `pa`): write the `la` columns of the
schoolbook subtraction at `f + 1, …, f + la`, set the length cell `mem f := la` and the frontier
to `f + 1 + la`, and trim the zero top digits. -/
def program : Code .standard 16 := ram[
  one ← #1; la ← *pa; lb ← *pb; qa ← pa + one; qb ← pb + one; res ← frontier;
  qr ← frontier + one; borrow ← #0; idx ← #0;
  while idx < la do [ ⟪body⟫ ];
  *res ← la; frontier ← qr + la;
  ⟪NatTrim.program.rename trimRegs⟫ ]

/-- **Subtraction.** For `B ≤ A`, the program writes `A - B` as a canonical block at the
frontier `f`, within `22 (la + lb) + 22` instructions, where `la` and `lb` are the digit counts of
`A` and `B`. It leaves memory below `f` unchanged and advances the frontier past the result
block, to at most `f + la + 1`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 16) {A B f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : Holds w x.mem (x.regs pa) A) (hpaf : blockEnd w (x.regs pa) A ≤ f)
    (hpb : Holds w x.mem (x.regs pb) B) (hpbf : blockEnd w (x.regs pb) B ≤ f)
    (hBA : B ≤ A) (hfit : Fits w (f + alloc (digitLen w A) (digitLen w B))) :
    ∃ y, ExecWithin w program x y (time (digitLen w A) (digitLen w B)) ∧
      y.regs res = f ∧ Holds w y.mem f (A - B) ∧
      blockEnd w f (A - B) ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc (digitLen w A) (digitLen w B) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨pa₀, hpa₀⟩ : ∃ v, x.regs pa = v := ⟨_, rfl⟩
  obtain ⟨pb₀, hpb₀⟩ : ∃ v, x.regs pb = v := ⟨_, rfl⟩
  rw [hpa₀] at hpa hpaf ⊢
  rw [hpb₀] at hpb hpbf ⊢
  unfold alloc at hfit ⊢
  unfold time
  have hpaf' := hpaf
  have hpbf' := hpbf
  unfold blockEnd at hpaf' hpbf'
  have h1w : Fits w 1 := fits_one (by omega)
  have hnA : x.mem pa₀ = digitLen w A := hpa.1
  have hnB : x.mem pb₀ = digitLen w B := hpb.1
  unfold program
  wram_exec [hf, hbeta, hpa₀, hpb₀, hnA, hnB]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀I : Inv w A B f pa₀ pb₀ x.mem (x₀.regs idx) x₀ := by
    subst hx₀
    unfold Inv
    wram_simp [hf, hbeta, hpa₀, hpb₀, borrowAt_zero]
    exact fun a => (ite_eq_right (by omega)).symm
  obtain ⟨y, hrun, hyI, -⟩ := ExecWithin.loop_count (Inv w A B f pa₀ pb₀ x.mem)
    (fun y hy => hy.2.2.2.2.2.1) (step hw hpa hpaf hpb hpbf hfit) (by omega) hx₀I
  refine WP.of_execWithin hrun ?_
  obtain ⟨-, hyres, hypa, hypb, hybeta, hyla, -, -, -, -, hyqr, -, hym⟩ := hyI
  wram_exec [hyres, hyla, hyqr]
  refine WP.name fun y₁ hy₁ => ?_
  have hβ0 : 0 < radix w := by have := one_lt_radix hw; omega
  -- The digit list written by the loop, and its value.
  obtain ⟨ds, hds⟩ : ∃ ds : List ℕ,
      ds = (List.range (digitLen w A)).map (digitAt (radix w) (digit w A) (digit w B)) :=
    ⟨_, rfl⟩
  have hdslen : ds.length = digitLen w A := by rw [hds, List.length_map, List.length_range]
  have hdsval : Nat.ofDigits (radix w) ds = A - B := by
    rw [hds, ofDigits_map_range]
    exact sum_digitAt_eq_sub hw hBA
  have hlt : ∀ d ∈ ds, d < radix w := by
    rw [hds]
    intro d hd
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hd
    exact Nat.mod_lt _ hβ0
  -- The memory and registers before the trimming call.
  have hy₁0 : y₁.mem f = ds.length := by
    rw [hy₁, Data.set_mem, Data.write_mem_self, hdslen]
  have hy₁1 : ∀ k < ds.length, y₁.mem (f + 1 + k) = ds.getD k 0 := by
    intro k hk
    rw [hdslen] at hk
    rw [hy₁, Data.set_mem, Data.write_mem, Function.update_of_ne (by omega), hym,
      ite_eq_left (by omega), hds, List.getD_eq_getElem _ _ (by simpa using hk),
      List.getElem_map, List.getElem_range, Nat.add_sub_cancel_left]
  have hy₁low : ∀ a < f, y₁.mem a = x.mem a := by
    intro a ha
    rw [hy₁, Data.set_mem, Data.write_mem, Function.update_of_ne (by omega), hym,
      ite_eq_right (by omega)]
  have hptr : trimRegs NatTrim.ptr = res := rfl
  have hy₁res : y₁.regs (trimRegs NatTrim.ptr) = f := by
    rw [hptr, hy₁]
    wram_simp [hyres]
  have hy₁f : y₁.regs frontier = f + 1 + digitLen w A := by
    rw [hy₁]
    wram_simp
  have hy₁beta : y₁.regs beta = radix w := by
    rw [hy₁]
    wram_simp [hybeta]
  have hy₁pa : y₁.regs pa = pa₀ := by
    rw [hy₁]
    wram_simp [hypa]
  have hy₁pb : y₁.regs pb = pb₀ := by
    rw [hy₁]
    wram_simp [hypb]
  obtain ⟨y₂, hrun₂, hH, hmem, hres, hframe⟩ :=
    NatTrim.exec_rename trimRegs trimRegs_injective hw y₁ ds hy₁res hlt hy₁0 hy₁1
      (hfit.of_le (by omega))
  refine WP.of_execWithin hrun₂ ⟨?_, hres, hdsval ▸ hH, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
  · simp only [NatTrim.time, hdslen]
    omega
  · rw [hframe frontier (by decide), hy₁f]
    unfold blockEnd
    have := Nat.le_length_digits_le (radix w) (A - B) A (Nat.sub_le A B)
    unfold digitLen digitsOf
    omega
  · rw [hframe frontier (by decide), hy₁f]
    omega
  · rw [hmem a (by omega), hy₁low a ha]
  · rw [hframe beta (by decide), hy₁beta]
  · rw [hframe pa (by decide), hy₁pa]
  · rw [hframe pb (by decide), hy₁pb]

/-- Run the subtraction on any injectively chosen registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {A B f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : Holds w x.mem (x.regs (g pa)) A) (hpaf : blockEnd w (x.regs (g pa)) A ≤ f)
    (hpb : Holds w x.mem (x.regs (g pb)) B) (hpbf : blockEnd w (x.regs (g pb)) B ≤ f)
    (hBA : B ≤ A) (hfit : Fits w (f + alloc (digitLen w A) (digitLen w B))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (digitLen w A) (digitLen w B)) ∧
      y.regs (g res) = f ∧ Holds w y.mem f (A - B) ∧
      blockEnd w f (A - B) ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (digitLen w A) (digitLen w B) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ k, (∀ j, g j ≠ k) → y.regs k = x.regs k := by
  obtain ⟨y, hy, hpost, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hpaf hpb hpbf hBA hfit)
  exact ⟨y, hy, hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2.1,
    hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2, hframe⟩

end NatSub

end SingleExponentialLIP.WordRAM
