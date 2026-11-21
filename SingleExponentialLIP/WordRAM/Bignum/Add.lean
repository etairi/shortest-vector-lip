import SingleExponentialLIP.WordRAM.Bignum.Basic

/-!
# Multi-word addition on the word RAM

The routine `NatAdd.program` adds two numbers stored as blocks (`Holds`) and writes the sum as a
fresh block at the frontier, by the schoolbook method: with `β = radix w`, digit `k` of the sum is
`(cₖ + aₖ + bₖ) % β` and the carry into column `k + 1` is `(cₖ + aₖ + bₖ) / β`, where missing
digits count as `0`; a final carry `1` becomes the top digit. The paper (*Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*) states no lemma about addition
itself: this routine is infrastructure for a word-RAM implementation of its algorithm, whose
bit-operation bounds (for instance Lemma 1 and Theorem 1) count such arithmetic.

## Main definitions

* `NatAdd.sumCarry`, `NatAdd.sumDigit`: carries and digits of the schoolbook sum of two digit
  sequences.
* `NatAdd.program`: the routine, on `14` registers.
* `NatAdd.time`, `NatAdd.alloc`: its instruction bound `20 max(la, lb) + 20` and its allocation
  `max(la, lb) + 2`, in the digit counts `la`, `lb` of the operands.

## Main results

* `NatAdd.sum_sumDigit`: the carry invariant
  `∑_{k<n} dₖ βᵏ + cₙ βⁿ = ∑_{k<n} (aₖ + bₖ) βᵏ`.
* `NatAdd.holds_add`: memory holding the digits of the schoolbook sum stores `A + B`.
* `NatAdd.exec`: the routine writes `A + B` as a fresh block at the frontier, within
  `time la lb` instructions, without changing memory below the frontier.
* `NatAdd.exec_rename`: the same on injectively chosen registers.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace NatAdd

/-! ### Digit sums -/

/-- Digit `k` of the base-`radix w` expansion of `N`, and `0` past its end. -/
def digitAt (w N k : ℕ) : ℕ := (digitsOf w N).getD k 0

/-- Every digit, including the padding `0`, is below the radix. -/
theorem digitAt_lt {w : ℕ} (hw : 2 ≤ w) (N k : ℕ) : digitAt w N k < radix w :=
  getD_digitsOf_lt_radix hw N k

/-- Past the digit count, the digit is `0`. -/
theorem digitAt_of_le {w N k : ℕ} (h : digitLen w N ≤ k) : digitAt w N k = 0 :=
  List.getD_eq_default _ _ h

/-- The top digit of a positive number is nonzero. -/
theorem digitAt_pred_ne_zero {w N : ℕ} (h : 0 < digitLen w N) :
    digitAt w N (digitLen w N - 1) ≠ 0 := by
  have hN : N ≠ 0 := by
    rintro rfl
    simp at h
  have hl := Nat.getLast_digit_ne_zero (radix w) hN
  rw [List.getLast_eq_getElem] at hl
  rw [digitAt, List.getD_eq_getElem _ _ (by unfold digitLen at h ⊢; omega)]
  exact hl

/-- The carry into column `k` of the schoolbook sum of the digit sequences `a` and `b` in
base `β`. -/
def sumCarry (β : ℕ) (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (sumCarry β a b k + a k + b k) / β

/-- Digit `k` of the schoolbook sum of the digit sequences `a` and `b` in base `β`. -/
def sumDigit (β : ℕ) (a b : ℕ → ℕ) (k : ℕ) : ℕ := (sumCarry β a b k + a k + b k) % β

/-- There is no carry into the lowest column. -/
@[simp] theorem sumCarry_zero (β : ℕ) (a b : ℕ → ℕ) : sumCarry β a b 0 = 0 := rfl

/-- The carry into column `k + 1` is the quotient of the column sum of column `k`. -/
theorem sumCarry_succ (β : ℕ) (a b : ℕ → ℕ) (k : ℕ) :
    sumCarry β a b (k + 1) = (sumCarry β a b k + a k + b k) / β := rfl

/-- With digits below `β`, every carry is at most `1`. -/
theorem sumCarry_le_one {β : ℕ} {a b : ℕ → ℕ} (hβ : 0 < β) (ha : ∀ k, a k < β)
    (hb : ∀ k, b k < β) (k : ℕ) : sumCarry β a b k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sumCarry_succ]
    have hak := ha k
    have hbk := hb k
    have : (sumCarry β a b k + a k + b k) / β < 2 :=
      (Nat.div_lt_iff_lt_mul hβ).2 (by omega)
    omega

/-- **Carry invariant.** The first `n` digits of the schoolbook sum, together with the carry
into column `n`, represent the sum of the first `n` columns. -/
theorem sum_sumDigit (β : ℕ) (a b : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range n, sumDigit β a b k * β ^ k + sumCarry β a b n * β ^ n =
      ∑ k ∈ Finset.range n, (a k + b k) * β ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih, sumCarry_succ]
    have key := Nat.mod_add_div (sumCarry β a b n + a n + b n) β
    have e : sumDigit β a b n * β ^ n + (sumCarry β a b n + a n + b n) / β * β ^ (n + 1) =
        (sumCarry β a b n + a n + b n) * β ^ n := by
      rw [sumDigit, pow_succ]
      calc _ = ((sumCarry β a b n + a n + b n) % β +
            β * ((sumCarry β a b n + a n + b n) / β)) * β ^ n := by ring
        _ = _ := by rw [key]
    calc _ = ∑ k ∈ Finset.range n, sumDigit β a b k * β ^ k +
          (sumDigit β a b n * β ^ n + (sumCarry β a b n + a n + b n) / β * β ^ (n + 1)) := by
          ring
      _ = _ := by rw [e]; ring

/-- The number with digits `g 0, …, g (n - 1)`. -/
theorem ofDigits_map_range (β : ℕ) (g : ℕ → ℕ) (n : ℕ) :
    Nat.ofDigits β ((List.range n).map g) = ∑ k ∈ Finset.range n, g k * β ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Finset.sum_range_succ]
    simp only [List.length_map, List.length_range, List.map_cons, List.map_nil,
      Nat.ofDigits_singleton]
    ring

/-- A digit list, padded with zeros to any length `n` at least its own, as a sum. -/
theorem ofDigits_eq_sum_getD (β : ℕ) (l : List ℕ) {n : ℕ} (hn : l.length ≤ n) :
    Nat.ofDigits β l = ∑ k ∈ Finset.range n, l.getD k 0 * β ^ k := by
  induction l generalizing n with
  | nil => simp
  | cons d l ih =>
    rw [List.length_cons] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ', Nat.ofDigits_cons, ih (n := m) (by omega), Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The digits of `N`, padded with zeros, sum to `N`. -/
theorem sum_digitAt {w N n : ℕ} (hn : digitLen w N ≤ n) :
    ∑ k ∈ Finset.range n, digitAt w N k * radix w ^ k = N := by
  have h := ofDigits_eq_sum_getD (radix w) (digitsOf w N) hn
  rw [ofDigits_digitsOf] at h
  exact h.symm

/-- **The sum block.** If the cell at `p` holds `L + c`, where `L = max la lb` and `c` is the
carry out of the top column, and the following `L + c` cells hold the digits of the schoolbook
sum, then the block at `p` stores `A + B`. -/
theorem holds_add {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p A B L c : ℕ}
    (hL : max (digitLen w A) (digitLen w B) = L)
    (hc : sumCarry (radix w) (digitAt w A) (digitAt w B) L = c) (h0 : m p = L + c)
    (h1 : ∀ k < L + c, m (p + 1 + k) = sumDigit (radix w) (digitAt w A) (digitAt w B) k) :
    Holds w m p (A + B) := by
  have hβ : 1 < radix w := one_lt_radix hw
  have hc1 : c ≤ 1 := hc ▸ sumCarry_le_one (by omega) (digitAt_lt hw A) (digitAt_lt hw B) L
  have hLA : digitLen w A ≤ L := hL ▸ le_max_left _ _
  have hLB : digitLen w B ≤ L := hL ▸ le_max_right _ _
  have haL : digitAt w A L = 0 := digitAt_of_le hLA
  have hbL : digitAt w B L = 0 := digitAt_of_le hLB
  -- The carry out of the top digit of the sum is zero.
  have hcz : sumCarry (radix w) (digitAt w A) (digitAt w B) (L + c) = 0 := by
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · simpa using hc
    · rw [sumCarry_succ, hc, haL, hbL]
      exact Nat.div_eq_of_lt hβ
  have hval : Nat.ofDigits (radix w)
      ((List.range (L + c)).map (sumDigit (radix w) (digitAt w A) (digitAt w B))) = A + B := by
    rw [ofDigits_map_range]
    have h := sum_sumDigit (radix w) (digitAt w A) (digitAt w B) (L + c)
    rw [hcz, zero_mul, add_zero] at h
    rw [h]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [sum_digitAt (by omega), sum_digitAt (by omega)]
  have hH := Holds.of_digits (m := m) (p := p) hw
    ((List.range (L + c)).map (sumDigit (radix w) (digitAt w A) (digitAt w B)))
    (by
      intro d hd
      rw [List.mem_map] at hd
      obtain ⟨k, -, rfl⟩ := hd
      exact Nat.mod_lt _ (by omega))
    (by
      intro hne
      have hpos : 0 < L + c := by
        have := List.length_pos_of_ne_nil hne
        simpa using this
      rw [List.getLast_eq_getElem]
      simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · -- No final carry: the top column sum is below `β` and at least one top digit is nonzero.
        obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
        simp only [Nat.add_zero, Nat.add_sub_cancel]
        rw [sumCarry_succ] at hc
        have hS : sumCarry (radix w) (digitAt w A) (digitAt w B) L' + digitAt w A L' +
            digitAt w B L' < radix w := by
          rcases (Nat.div_eq_zero_iff).1 hc with h | h
          · omega
          · exact h
        rw [sumDigit, Nat.mod_eq_of_lt hS]
        rcases max_choice (digitLen w A) (digitLen w B) with h | h <;> rw [hL] at h
        · have := digitAt_pred_ne_zero (w := w) (N := A) (by omega)
          rw [← h, Nat.add_sub_cancel] at this
          omega
        · have := digitAt_pred_ne_zero (w := w) (N := B) (by omega)
          rw [← h, Nat.add_sub_cancel] at this
          omega
      · -- A final carry: the top digit is `1`.
        simp only [Nat.add_sub_cancel]
        rw [sumDigit, hc, haL, hbL]
        simp only [Nat.add_zero]
        rw [Nat.mod_eq_of_lt hβ]
        omega)
    (by rw [h0, List.length_map, List.length_range])
    (by
      intro k hk
      have hk' : k < L + c := by simpa using hk
      rw [h1 k hk', List.getD_eq_getElem _ _ hk]
      simp)
  rwa [hval] at hH

/-! ### The routine -/

/-- Pointer to the block of the first operand `A` (preserved). -/
abbrev pa : Fin 14 := 0
/-- Pointer to the block of the second operand `B` (preserved). -/
abbrev pb : Fin 14 := 1
/-- The radix `β = radix w` (preserved). -/
abbrev beta : Fin 14 := 2
/-- The frontier: the first free address. -/
abbrev frontier : Fin 14 := 3
/-- The result: the address of the new block. -/
abbrev res : Fin 14 := 4
/-- The digit count of `A`. -/
abbrev la : Fin 14 := 5
/-- The digit count of `B`. -/
abbrev lb : Fin 14 := 6
/-- `max la lb`, and at the end the digit count of the sum. -/
abbrev len : Fin 14 := 7
/-- The column index. -/
abbrev i : Fin 14 := 8
/-- The carry into the current column. -/
abbrev carry : Fin 14 := 9
/-- The column sum. -/
abbrev s : Fin 14 := 10
/-- Digit scratch. -/
abbrev t : Fin 14 := 11
/-- Address scratch. -/
abbrev addr : Fin 14 := 12
/-- Constant one. -/
abbrev one : Fin 14 := 13

/-- Add digit `i` of the block at `p`, whose digit count is in `l`, to the column sum `s`. Past
the end of the block the digit is `0` and no cell is read. -/
def addLimb (p l : Fin 14) : Code .standard 14 :=
  ram[ if i < l then [ addr ← p + i; addr ← addr + one; t ← *addr; s ← s + t ] else [ s ← s ] ]

/-- Load the digit counts, compute `len = max la lb` as `(la - lb) + lb`, and clear the carry and
the column index. The result pointer is the frontier. -/
def setup : Code .standard 14 := ram[
  one ← #1; res ← frontier; la ← *pa; lb ← *pb; t ← la - lb; len ← t + lb; carry ← #0; i ← #0 ]

/-- One column: `s = carry + aᵢ + bᵢ`, store `s % β` at `res + 1 + i`, carry `s / β`. -/
def body : Code .standard 14 := ram[
  s ← carry; ⟪addLimb pa la⟫; ⟪addLimb pb lb⟫; t ← s % beta; carry ← s / beta;
  addr ← res + i; addr ← addr + one; *addr ← t; i ← i + one ]

/-- Store a final carry `1` as the top digit, then the digit count, and advance the frontier past
the block. -/
def finish : Code .standard 14 := ram[
  if carry = one then [ addr ← res + len; addr ← addr + one; *addr ← carry; len ← len + one ]
    else [ len ← len ];
  *res ← len; frontier ← res + len; frontier ← frontier + one ]

/-- **Addition.** Write `A + B`, for the blocks of `A` at `pa` and of `B` at `pb`, as a fresh block
at the frontier, column by column. -/
def program : Code .standard 14 := .seq setup (.seq (.loop (.lt i len) body) finish)

/-- The instruction bound, in the digit counts of the operands. -/
def time (la lb : ℕ) : ℕ := 20 * max la lb + 20

/-- The cells allocated at the frontier, in the digit counts of the operands. -/
def alloc (la lb : ℕ) : ℕ := max la lb + 2

/-- Two digits, so a sum of two digits and a carry, fit a word: `2 β ≤ 2 ^ w`. -/
theorem two_mul_radix_le {w : ℕ} (hw : 2 ≤ w) : 2 * radix w ≤ 2 ^ w := by
  rw [radix, ← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `addLimb p l` adds to `s`, within `5` instructions, the digit `d` that is the cell at
`q + k + 1` when `k < n` and `0` otherwise, for `q`, `n` and `k` in `p`, `l` and `i`. Memory is
unchanged. -/
theorem addLimb_exec {w : ℕ} (p l : Fin 14) (y : Data 14) {q n k d : ℕ}
    (hp : y.regs p = q) (hl : y.regs l = n) (hi : y.regs i = k) (hone : y.regs one = 1)
    (hd : k < n → y.mem (q + k + 1) = d) (hd0 : n ≤ k → d = 0)
    (hfq : Fits w (q + n)) (hfs : Fits w (y.regs s + d)) :
    ∃ z, ExecWithin w (addLimb p l) y z 5 ∧ z.regs s = y.regs s + d ∧ z.mem = y.mem := by
  unfold addLimb
  wram_exec [hp, hl, hi, hone, hd]
  · wram_simp
  · wram_simp [hd0 (by omega)]

/-- `addLimb` writes only `addr`, `t` and `s`. -/
theorem addLimb_preserves (p l : Fin 14) {j : Fin 14} (h₁ : j ≠ addr) (h₂ : j ≠ t)
    (h₃ : j ≠ s) : (addLimb p l).Preserves j := by
  simp [addLimb, Code.Preserves, Op.dest, Op.bin, h₁.symm, h₂.symm, h₃.symm]

/-- The loop invariant after `j` columns, for `A` at `pA`, `B` at `pB`, the result at `f`, and
`L = max la lb`: the registers hold their roles, `carry` holds the carry into column `j`, the
first `j` digits of the sum are stored, and memory up to `f` is unchanged. -/
def Inv (w : ℕ) (x : Data 14) (A B f pA pB L j : ℕ) (y : Data 14) : Prop :=
  y.regs pa = pA ∧ y.regs pb = pB ∧ y.regs beta = radix w ∧ y.regs res = f ∧
    y.regs la = digitLen w A ∧ y.regs lb = digitLen w B ∧ y.regs len = L ∧ y.regs one = 1 ∧
    y.regs carry = sumCarry (radix w) (digitAt w A) (digitAt w B) j ∧
    (∀ k < j, y.mem (f + 1 + k) = sumDigit (radix w) (digitAt w A) (digitAt w B) k) ∧
    ∀ q ≤ f, y.mem q = x.mem q

/-- One column of the sum within `17` instructions. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data 14} {A B f pA pB L : ℕ}
    (hA : Holds w x.mem pA A) (hAf : pA + 1 + digitLen w A ≤ f)
    (hB : Holds w x.mem pB B) (hBf : pB + 1 + digitLen w B ≤ f) (hF : Fits w (f + L + 2))
    (y : Data 14) (hy : Inv w x A B f pA pB L (y.regs i) y) (hk : y.regs i < L) :
    ∃ z, ExecWithin w body y z 17 ∧ Inv w x A B f pA pB L (y.regs i + 1) z ∧
      z.regs i = y.regs i + 1 := by
  obtain ⟨hpa, hpb, hbeta, hres, hla, hlb, hlen, hone, hcarry, hdig, hlow⟩ := hy
  generalize hki : y.regs i = k at hcarry hdig hk ⊢
  obtain ⟨c, hc⟩ : ∃ c, sumCarry (radix w) (digitAt w A) (digitAt w B) k = c := ⟨_, rfl⟩
  rw [hc] at hcarry
  have hβ : 1 < radix w := one_lt_radix hw
  have hβfit : Fits w (radix w) := radix_fits hw
  have h2β : 2 * radix w ≤ 2 ^ w := two_mul_radix_le hw
  have hc1 : c ≤ 1 := hc ▸ sumCarry_le_one (by omega) (digitAt_lt hw A) (digitAt_lt hw B) k
  have haβ : digitAt w A k < radix w := digitAt_lt hw A k
  have hbβ : digitAt w B k < radix w := digitAt_lt hw B k
  -- The digits read lie in the operand blocks, below `f`.
  have hdA : k < digitLen w A → y.mem (pA + k + 1) = digitAt w A k := fun h => by
    rw [hlow _ (by omega), show pA + k + 1 = pA + 1 + k by omega]
    exact hA.2 k h
  have hdB : k < digitLen w B → y.mem (pB + k + 1) = digitAt w B k := fun h => by
    rw [hlow _ (by omega), show pB + k + 1 = pB + 1 + k by omega]
    exact hB.2 k h
  unfold body
  wram_exec [hcarry]
  obtain ⟨z₁, hz₁, hz₁s, hz₁m⟩ := addLimb_exec (w := w) pa la (y.set s c) (q := pA)
    (n := digitLen w A) (k := k) (d := digitAt w A k) (by wram_simp [hpa]) (by wram_simp [hla])
    (by wram_simp [hki]) (by wram_simp [hone]) (fun h => by wram_simp [hdA h]) digitAt_of_le
    (by fits) (by wram_simp; fits)
  have hfr₁ : ∀ j : Fin 14, j ≠ addr → j ≠ t → j ≠ s → z₁.regs j = y.regs j :=
    fun j h₁ h₂ h₃ => by rw [hz₁.regs_eq (addLimb_preserves pa la h₁ h₂ h₃)]; wram_simp
  have hs₁ : z₁.regs s = c + digitAt w A k := by rw [hz₁s]; wram_simp
  have hm₁ : z₁.mem = y.mem := by rw [hz₁m]; wram_simp
  refine WP.of_execWithin hz₁ (WP.seq ?_)
  obtain ⟨z₂, hz₂, hz₂s, hz₂m⟩ := addLimb_exec (w := w) pb lb z₁ (q := pB)
    (n := digitLen w B) (k := k) (d := digitAt w B k)
    (by rw [hfr₁ pb (by decide) (by decide) (by decide), hpb])
    (by rw [hfr₁ lb (by decide) (by decide) (by decide), hlb])
    (by rw [hfr₁ i (by decide) (by decide) (by decide), hki])
    (by rw [hfr₁ one (by decide) (by decide) (by decide), hone])
    (fun h => by rw [hm₁, hdB h]) digitAt_of_le (by fits) (by rw [hs₁]; fits)
  have hfr₂ : ∀ j : Fin 14, j ≠ addr → j ≠ t → j ≠ s → z₂.regs j = y.regs j :=
    fun j h₁ h₂ h₃ => by rw [hz₂.regs_eq (addLimb_preserves pb lb h₁ h₂ h₃), hfr₁ j h₁ h₂ h₃]
  have hs₂ : z₂.regs s = c + digitAt w A k + digitAt w B k := by rw [hz₂s, hs₁]
  have hm₂ : z₂.mem = y.mem := by rw [hz₂m, hm₁]
  refine WP.of_execWithin hz₂ ?_
  have hSfit : Fits w (c + digitAt w A k + digitAt w B k) := by fits
  have hmod : (c + digitAt w A k + digitAt w B k) % radix w ≤
      c + digitAt w A k + digitAt w B k := Nat.mod_le _ _
  have hdiv : (c + digitAt w A k + digitAt w B k) / radix w ≤
      c + digitAt w A k + digitAt w B k := Nat.div_le_self _ _
  wram_exec [hs₂, hfr₂, hbeta, hres, hki, hone]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · wram_simp [hfr₂, hpa]
  · wram_simp [hfr₂, hpb]
  · wram_simp [hfr₂, hbeta]
  · wram_simp [hfr₂, hres]
  · wram_simp [hfr₂, hla]
  · wram_simp [hfr₂, hlb]
  · wram_simp [hfr₂, hlen]
  · wram_simp [hfr₂, hone]
  · wram_simp
    rw [sumCarry_succ, hc]
  · intro k' hk'
    rcases (by omega : k' < k ∨ k' = k) with hk'' | rfl
    · wram_simp [hm₂, hdig k' hk'']
    · wram_simp [hm₂]
      rw [sumDigit, hc]
  · intro q hq
    wram_simp [hm₂, hlow q hq]
  · wram_simp

/-- **Addition.** For blocks of `A` at `pa` and `B` at `pb` below the frontier `f`, and the
radix in `beta`, the program writes `A + B` as a fresh block at `f`, which `res` points to,
advances the frontier past it, at most to `f + alloc la lb`, and leaves memory below `f`, the
radix and the operand pointers unchanged, within `time la lb` instructions, where `la` and `lb`
are the digit counts of `A` and `B`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 14) {A B f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : Holds w x.mem (x.regs pa) A) (hpaf : blockEnd w (x.regs pa) A ≤ f)
    (hpb : Holds w x.mem (x.regs pb) B) (hpbf : blockEnd w (x.regs pb) B ≤ f)
    (hfit : Fits w (f + alloc (digitLen w A) (digitLen w B))) :
    ∃ y, ExecWithin w program x y (time (digitLen w A) (digitLen w B)) ∧
      y.regs res = f ∧ Holds w y.mem f (A + B) ∧
      blockEnd w f (A + B) ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc (digitLen w A) (digitLen w B) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hpa hpaf ⊢
  rw [hpB] at hpb hpbf ⊢
  unfold blockEnd at hpaf hpbf
  obtain ⟨L, hL⟩ : ∃ L, max (digitLen w A) (digitLen w B) = L := ⟨_, rfl⟩
  have hLA : digitLen w A ≤ L := hL ▸ le_max_left _ _
  have hLB : digitLen w B ≤ L := hL ▸ le_max_right _ _
  have hLmax : digitLen w A - digitLen w B + digitLen w B = L := by
    rcases max_choice (digitLen w A) (digitLen w B) with h | h <;> rw [hL] at h <;> omega
  rw [alloc, hL] at hfit ⊢
  rw [time, hL]
  have hF : Fits w (f + L + 2) := by fits
  have hβ : 1 < radix w := one_lt_radix hw
  have hA0 : x.mem pA = digitLen w A := hpa.1
  have hB0 : x.mem pB = digitLen w B := hpb.1
  unfold program setup
  wram_exec [hf, hpA, hpB, hA0, hB0]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs i = 0 := by subst hx₀; wram_simp
  have hinv₀ : Inv w x A B f pA pB L (x₀.regs i) x₀ := by
    rw [hx₀i]
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hpA]
    · wram_simp [hpB]
    · wram_simp [hbeta]
    · wram_simp
    · wram_simp
    · wram_simp
    · wram_simp [hLmax]
    · wram_simp
    · wram_simp [sumCarry_zero]
    · intro k hk
      omega
    · intro q _
      wram_simp
  obtain ⟨y, hrun, hinv, -⟩ := ExecWithin.loop_count (index := i) (limit := len) (N := L)
    (T := 17) (Inv w x A B f pA pB L)
    (fun _ hy => by obtain ⟨-, -, -, -, -, -, h, -⟩ := hy; exact h)
    (body_step hw hpa hpaf hpb hpbf hF) (by omega) hinv₀
  refine WP.of_execWithin hrun ?_
  obtain ⟨hypa, hypb, hybeta, hyres, hyla, hylb, hylen, hyone, hycarry, hydig, hylow⟩ := hinv
  obtain ⟨c, hc⟩ : ∃ c, sumCarry (radix w) (digitAt w A) (digitAt w B) L = c := ⟨_, rfl⟩
  rw [hc] at hycarry
  have hc1 : c ≤ 1 := hc ▸ sumCarry_le_one (by omega) (digitAt_lt hw A) (digitAt_lt hw B) L
  unfold finish
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · -- No final carry: the sum has `L` digits.
    wram_exec [hycarry, hyone, hyres, hylen]
    have hH : Holds w (Function.update y.mem f L) f (A + B) :=
      holds_add hw hL hc (by simp) fun k hk => by
        rw [Function.update_of_ne (by omega)]
        exact hydig k (by omega)
    have hlen : digitLen w (A + B) = L := by
      have := hH.1
      rw [Function.update_self] at this
      omega
    refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · wram_simp [hyres]
    · wram_simp
      exact hH
    · wram_simp
      rw [blockEnd, hlen]
      omega
    · wram_simp
      omega
    · wram_simp [hylow a (by omega)]
    · wram_simp [hybeta]
    · wram_simp [hypa]
    · wram_simp [hypb]
  · -- A final carry: the sum has `L + 1` digits, the top one `1`.
    wram_exec [hycarry, hyone, hyres, hylen]
    have hH : Holds w (Function.update (Function.update y.mem (f + L + 1) 1) f (L + 1)) f
        (A + B) :=
      holds_add hw hL hc (by simp) fun k hk => by
        rw [Function.update_of_ne (by omega)]
        rcases (by omega : k < L ∨ k = L) with hk' | rfl
        · rw [Function.update_of_ne (by omega)]
          exact hydig k hk'
        · rw [show f + 1 + k = f + k + 1 by omega, Function.update_self, sumDigit, hc,
            digitAt_of_le hLA, digitAt_of_le hLB]
          simp only [Nat.add_zero]
          rw [Nat.mod_eq_of_lt hβ]
    have hlen : digitLen w (A + B) = L + 1 := by
      have := hH.1
      rw [Function.update_self] at this
      omega
    refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · wram_simp [hyres]
    · wram_simp
      exact hH
    · wram_simp
      rw [blockEnd, hlen]
      omega
    · wram_simp
      omega
    · wram_simp [hylow a (by omega)]
    · wram_simp [hybeta]
    · wram_simp [hypa]
    · wram_simp [hypb]

/-- **Addition on any registers.** `NatAdd.exec` for the program run on injectively chosen
registers `g` of a larger register file; the registers outside the bank are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 14 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {A B f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : Holds w x.mem (x.regs (g pa)) A) (hpaf : blockEnd w (x.regs (g pa)) A ≤ f)
    (hpb : Holds w x.mem (x.regs (g pb)) B) (hpbf : blockEnd w (x.regs (g pb)) B ≤ f)
    (hfit : Fits w (f + alloc (digitLen w A) (digitLen w B))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (digitLen w A) (digitLen w B)) ∧
      y.regs (g res) = f ∧ Holds w y.mem f (A + B) ∧
      blockEnd w f (A + B) ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (digitLen w A) (digitLen w B) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hpaf hpb hpbf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end NatAdd

end SingleExponentialLIP.WordRAM
