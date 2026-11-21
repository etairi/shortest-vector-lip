import SingleExponentialLIP.WordRAM.Bignum.Basic

/-!
# Comparing and copying multi-word natural numbers on the word RAM

Two routines on natural numbers stored as in `SingleExponentialLIP.WordRAM.Holds`: a block holding
the digit count followed by the base-`radix w` digits, least significant first, without leading
zeros.

* `NatCmp` compares `A` and `B` and leaves `0`, `1` or `2` in a register for `A < B`, `A = B` and
  `A > B`. The representation is canonical, so a number with fewer digits is smaller
  (`lt_of_digitLen_lt`). For equal digit counts the digits are compared from the most significant
  down, and the first difference decides (`lt_of_digitsOf_drop_eq`, from
  `ofDigits_lt_ofDigits_of_drop_eq`). The scan stops at the first difference: it records the answer
  and leaves the loop by clearing its index. Nothing is written to memory.
* `NatCopy` copies the block of `A` to a fresh block at the frontier, following the allocation
  discipline of `SingleExponentialLIP/WordRAM/Bignum/Basic.lean`: nothing below the frontier `f`
  changes, the copy starts at `f`, and the frontier advances to the end of the copy.

Both are basic operations of the multi-word arithmetic in which the algorithm of the paper
(Theorem 1, `2^{O(n)} poly(b)` bit operations) is to be run on the word RAM. Comparison is also the
primitive behind ordered dictionaries, such as the balanced search tree ordered by matrix entries in
the proof of Corollary 3. No numbered lemma of the paper corresponds to this file.

## Main definitions

* `SingleExponentialLIP.WordRAM.NatCmp.program`, `NatCmp.time`: the comparison, within
  `6 (ℓ_A + ℓ_B) + 11` instructions for digit counts `ℓ_A`, `ℓ_B`.
* `SingleExponentialLIP.WordRAM.NatCopy.program`, `NatCopy.time`, `NatCopy.alloc`: the copy,
  within `7 ℓ_A + 10` instructions, using the `ℓ_A + 1` cells of the new block.

## Main results

* `ofDigits_lt_ofDigits_of_drop_eq`: two digit lists that agree above position `k` compare as their
  digits at `k`.
* `lt_of_digitLen_lt`, `lt_of_digitsOf_drop_eq`: the same for numbers, and comparison by the digit
  count.
* `NatCmp.exec`, `NatCmp.exec_rename`: the comparison code, with memory and the input registers
  unchanged.
* `NatCopy.exec`, `NatCopy.exec_rename`: the copy at the frontier, with memory below the frontier
  unchanged.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Digits and order -/

/-- Dropping `n` elements leaves the element at `n` followed by the elements after it. -/
private theorem drop_eq_getD_cons {l : List ℕ} {n : ℕ} (hn : n < l.length) :
    l.drop n = l.getD n 0 :: l.drop (n + 1) := by
  rw [List.getD_eq_getElem _ _ hn]
  exact List.drop_eq_getElem_cons hn

/-- A digit list split at position `k`: the digits below `k`, the digit at `k`, and the digits
above `k`. -/
private theorem ofDigits_eq_take_add_drop (β : ℕ) {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    Nat.ofDigits β l =
      Nat.ofDigits β (l.take k) + β ^ k * (l.getD k 0 + β * Nat.ofDigits β (l.drop (k + 1))) := by
  conv_lhs => rw [← List.take_append_drop k l, drop_eq_getD_cons hk]
  rw [Nat.ofDigits_append, Nat.ofDigits_cons, List.length_take, min_eq_left hk.le]

/-- **The most significant difference decides.** Two digit lists in base `β > 1` that agree above
position `k` compare as their digits at `k`, provided the digits of the first list are below `β`.
The lists may have different lengths; they agree from position `k + 1` on. -/
theorem ofDigits_lt_ofDigits_of_drop_eq {β : ℕ} (hβ : 1 < β) {l l' : List ℕ}
    (hl : ∀ d ∈ l, d < β) {k : ℕ} (hk : k < l.length) (hk' : k < l'.length)
    (hdrop : l.drop (k + 1) = l'.drop (k + 1)) (hlt : l.getD k 0 < l'.getD k 0) :
    Nat.ofDigits β l < Nat.ofDigits β l' := by
  rw [ofDigits_eq_take_add_drop β hk, ofDigits_eq_take_add_drop β hk', hdrop]
  have hlow : Nat.ofDigits β (l.take k) < β ^ k := by
    have h := Nat.ofDigits_lt_base_pow_length (l := l.take k) hβ
      (fun d hd => hl d (List.mem_of_mem_take hd))
    rwa [List.length_take, min_eq_left hk.le] at h
  have hmul : β ^ k * (l.getD k 0 + 1) ≤ β ^ k * l'.getD k 0 := Nat.mul_le_mul_left _ hlt
  rw [Nat.mul_add_one] at hmul
  rw [Nat.mul_add, Nat.mul_add]
  generalize Nat.ofDigits β (l.take k) = L at hlow ⊢
  generalize Nat.ofDigits β (l'.take k) = L'
  generalize β ^ k * l.getD k 0 = a at hmul ⊢
  generalize β ^ k * l'.getD k 0 = b at hmul ⊢
  generalize β ^ k * (β * Nat.ofDigits β (List.drop (k + 1) l')) = c
  omega

/-- **Fewer digits, smaller number.** For `w ≥ 2`, a number with fewer base-`radix w` digits is
smaller. -/
theorem lt_of_digitLen_lt {w A B : ℕ} (hw : 2 ≤ w) (h : digitLen w A < digitLen w B) : A < B :=
  (Nat.lt_base_pow_length_digits (one_lt_radix hw)).trans_le
    ((Nat.lt_digits_length_iff (one_lt_radix hw) B).1 h)

/-- **Digit-wise comparison.** For `w ≥ 2`, if `A` and `B` have the same number of digits, their
digits agree above position `k`, and the digit of `A` at `k` is smaller, then `A < B`. -/
theorem lt_of_digitsOf_drop_eq {w A B k : ℕ} (hw : 2 ≤ w) (hlen : digitLen w A = digitLen w B)
    (hk : k < digitLen w A) (hdrop : (digitsOf w A).drop (k + 1) = (digitsOf w B).drop (k + 1))
    (hlt : (digitsOf w A).getD k 0 < (digitsOf w B).getD k 0) : A < B := by
  have h := ofDigits_lt_ofDigits_of_drop_eq (one_lt_radix hw)
    (fun d hd => lt_radix_of_mem_digitsOf hw hd) hk (show k < digitLen w B by omega) hdrop hlt
  rwa [ofDigits_digitsOf, ofDigits_digitsOf] at h

/-! ### Comparison -/

namespace NatCmp

/-- Address of the block of the first number `A` (preserved). -/
abbrev pa : Fin 12 := 0
/-- Address of the block of the second number `B` (preserved). -/
abbrev pb : Fin 12 := 1
/-- The radix (preserved; comparison does not use it). -/
abbrev beta : Fin 12 := 2
/-- The frontier (preserved; comparison allocates nothing). -/
abbrev frontier : Fin 12 := 3
/-- The answer: `0` if `A < B`, `1` if `A = B`, `2` if `A > B`. -/
abbrev ord : Fin 12 := 4
/-- The digit count of `A`, then the number of digits still to compare. -/
abbrev i : Fin 12 := 5
/-- The digit count of `B`. -/
abbrev nb : Fin 12 := 6
/-- Address scratch. -/
abbrev addr : Fin 12 := 7
/-- The current digit of `A`. -/
abbrev u : Fin 12 := 8
/-- The current digit of `B`. -/
abbrev v : Fin 12 := 9
/-- Constant one. -/
abbrev one : Fin 12 := 10
/-- Constant zero. -/
abbrev zero : Fin 12 := 11

/-- Compare the digits at index `i - 1`, stored at `pa + i` and `pb + i`: on a difference record
the answer and leave the loop by clearing `i`, otherwise move down one digit. -/
def body : Code .standard 12 := ram[
  addr ← pa + i; u ← *addr; addr ← pb + i; v ← *addr;
  if u < v then [ ord ← #0; i ← zero ] else [
    if v < u then [ ord ← #2; i ← zero ] else [ i ← i - one ] ] ]

/-- Scan the digits from the most significant down while they agree. -/
def loop : Code .standard 12 := .loop (.lt zero i) body

/-- Compare `A` and `B`: by digit count, and for equal counts digit by digit from the most
significant. -/
def program : Code .standard 12 := ram[
  one ← #1; i ← *pa; nb ← *pb;
  if i < nb then [ ord ← #0 ] else [
    if nb < i then [ ord ← #2 ] else [ ord ← #1; zero ← #0; ⟪loop⟫ ] ] ]

/-- The instruction bound of the comparison, for digit counts `la` and `lb`. -/
def time (la lb : ℕ) : ℕ := 6 * (la + lb) + 11

/-- The loop invariant: the registers the body reads, unchanged memory `m`, and either the digits
at the positions `≥ i` agree so far (`ord = 1`), or a difference was found, recorded, and `i`
cleared. -/
private def Inv (w A B pA pB : ℕ) (m : ℕ → ℕ) (y : Data 12) : Prop :=
  y.regs pa = pA ∧ y.regs pb = pB ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.mem = m ∧
    y.regs i ≤ digitLen w A ∧
    ((y.regs ord = 1 ∧ (digitsOf w A).drop (y.regs i) = (digitsOf w B).drop (y.regs i)) ∨
      (y.regs i = 0 ∧ y.regs ord = if A < B then 0 else if A = B then 1 else 2))

/-- One iteration of the scan keeps the invariant and decreases `i`. -/
private theorem body_step {w A B pA pB : ℕ} {m : ℕ → ℕ} (hw : 2 ≤ w)
    (hlen : digitLen w A = digitLen w B) (hpa : Holds w m pA A) (hpb : Holds w m pB B)
    (hfa : Fits w (blockEnd w pA A)) (hfb : Fits w (blockEnd w pB B))
    (y : Data 12) (hy : Inv w A B pA pB m y) (hc : (Cond.lt zero i).Holds y) :
    ∃ z, ExecWithin w body y z 9 ∧ Inv w A B pA pB m z ∧ z.regs i < y.regs i := by
  obtain ⟨hya, hyb, hyo, hyz, hym, hle, hcase⟩ := hy
  have hk : 0 < y.regs i := by simpa only [Cond.holds_lt, hyz] using hc
  obtain ⟨hord, hdrop⟩ : y.regs ord = 1 ∧
      (digitsOf w A).drop (y.regs i) = (digitsOf w B).drop (y.regs i) := by
    rcases hcase with h | ⟨h, -⟩
    · exact h
    · omega
  have hu : m (pA + y.regs i) = (digitsOf w A).getD (y.regs i - 1) 0 := by
    rw [← hpa.2 (y.regs i - 1) (by omega)]
    congr 1
    omega
  have hv : m (pB + y.regs i) = (digitsOf w B).getD (y.regs i - 1) 0 := by
    rw [← hpb.2 (y.regs i - 1) (by omega)]
    congr 1
    omega
  have hfa' : Fits w (pA + y.regs i) := hfa.of_le (by unfold blockEnd; omega)
  have hfb' : Fits w (pB + y.regs i) := hfb.of_le (by unfold blockEnd; omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hdrop' : (digitsOf w A).drop (y.regs i - 1 + 1) =
      (digitsOf w B).drop (y.regs i - 1 + 1) := by
    rwa [Nat.sub_add_cancel hk]
  have hlen' : y.regs i - 1 < digitLen w A := by omega
  unfold body
  wram_exec [hya, hyb, hyo, hyz, hym, hu, hv]
  · -- the digit of `A` is smaller: `A < B`
    have hAB : A < B := lt_of_digitsOf_drop_eq hw hlen hlen' hdrop' hc
    refine ⟨?_, by wram_simp; omega⟩
    simp only [Inv]
    wram_simp [hya, hyb, hyo, hyz, hym, hAB, Nat.zero_le, false_and, false_or]
  · -- the digit of `B` is smaller: `B < A`
    have hBA : B < A := lt_of_digitsOf_drop_eq hw hlen.symm (by omega) hdrop'.symm hc
    refine ⟨?_, by wram_simp; omega⟩
    simp only [Inv]
    wram_simp [hya, hyb, hyo, hyz, hym, not_lt.2 hBA.le, hBA.ne', Nat.zero_le, false_and,
      false_or]
  · -- equal digits: move down
    have hdrop'' : (digitsOf w A).drop (y.regs i - 1) = (digitsOf w B).drop (y.regs i - 1) := by
      rw [drop_eq_getD_cons (l := digitsOf w A) hlen',
        drop_eq_getD_cons (l := digitsOf w B) (show y.regs i - 1 < digitLen w B by omega), hdrop']
      congr 1
      omega
    have hle' : y.regs i - 1 ≤ digitLen w A := by omega
    refine ⟨?_, by wram_simp; omega⟩
    simp only [Inv]
    wram_simp [hya, hyb, hyo, hyz, hym, hord, hdrop'', hle', true_or]

/-- The scan ends with the comparison code in `ord`, within `11 ℓ + 2` instructions for `ℓ` digits,
without changing memory. -/
private theorem loop_exec {w A B pA pB : ℕ} {m : ℕ → ℕ} (hw : 2 ≤ w)
    (hlen : digitLen w A = digitLen w B) (hpa : Holds w m pA A) (hpb : Holds w m pB B)
    (hfa : Fits w (blockEnd w pA A)) (hfb : Fits w (blockEnd w pB B))
    (y : Data 12) (hy : Inv w A B pA pB m y) :
    ∃ z, ExecWithin w loop y z (11 * digitLen w A + 2) ∧
      z.regs ord = (if A < B then 0 else if A = B then 1 else 2) ∧ z.mem = m := by
  obtain ⟨z, hz, ⟨-, -, -, hzz, hzm, -, hcase⟩, hc⟩ := ExecWithin.loop_invariant
    (cond := .lt zero i) (body := body) (Inv w A B pA pB m) (fun y => y.regs i)
    (body_step hw hlen hpa hpb hfa hfb) hy
  have hi : z.regs i = 0 := by simp only [Cond.holds_lt, hzz] at hc; omega
  refine ⟨z, hz.mono ?_, ?_, hzm⟩
  · have := hy.2.2.2.2.2.1
    omega
  rcases hcase with ⟨hord, hdrop⟩ | ⟨-, hord⟩
  · rw [hi, List.drop_zero, List.drop_zero] at hdrop
    have hAB : A = B := by rw [← ofDigits_digitsOf w A, ← ofDigits_digitsOf w B, hdrop]
    subst hAB
    simp [hord]
  · exact hord

/-- **Comparison.** For `w ≥ 2`, with the blocks of `A` at `pa` and `B` at `pb` ending at
addresses that fit a word, the program leaves `0`, `1` or `2` in `ord` for `A < B`, `A = B` and
`A > B`, within `6 (ℓ_A + ℓ_B) + 11` instructions, without changing memory or the registers
`pa`, `pb`, `beta` and `frontier`. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 12) {A B : ℕ}
    (hpa : Holds w x.mem (x.regs pa) A) (hpb : Holds w x.mem (x.regs pb) B)
    (hfa : Fits w (blockEnd w (x.regs pa) A)) (hfb : Fits w (blockEnd w (x.regs pb) B)) :
    ∃ y, ExecWithin w program x y (time (digitLen w A) (digitLen w B)) ∧
      y.regs ord = (if A < B then 0 else if A = B then 1 else 2) ∧ y.mem = x.mem ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb ∧ y.regs beta = x.regs beta ∧
      y.regs frontier = x.regs frontier := by
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  unfold program time
  wram_exec [hpa.1, hpb.1]
  · -- fewer digits: `A < B`
    wram_simp [lt_of_digitLen_lt hw hc]
  · -- more digits: `B < A`
    have hBA := lt_of_digitLen_lt hw hc
    wram_simp [not_lt.2 hBA.le, hBA.ne']
  · -- as many digits: scan them
    have hlen : digitLen w A = digitLen w B := by omega
    have hdrop : (digitsOf w A).drop (digitLen w A) = (digitsOf w B).drop (digitLen w A) := by
      rw [List.drop_of_length_le (l := digitsOf w A) (i := digitLen w A) le_rfl,
        List.drop_of_length_le (l := digitsOf w B) (i := digitLen w A)
          (show digitLen w B ≤ digitLen w A by omega)]
    refine WP.name fun y hy => ?_
    have hInv : Inv w A B (x.regs pa) (x.regs pb) x.mem y := by
      subst hy
      simp only [Inv]
      wram_simp [hdrop, le_refl, true_or]
    obtain ⟨z, hz, hord, hzm⟩ := loop_exec hw hlen hpa hpb hfa hfb y hInv
    have hza : z.regs pa = y.regs pa := hz.regs_eq (by decide)
    have hzb : z.regs pb = y.regs pb := hz.regs_eq (by decide)
    have hzβ : z.regs beta = y.regs beta := hz.regs_eq (by decide)
    have hzf : z.regs frontier = y.regs frontier := hz.regs_eq (by decide)
    subst hy
    refine WP.of_execWithin hz ⟨by omega, hord, hzm, ?_, ?_, ?_, ?_⟩
    · rw [hza]; wram_simp
    · rw [hzb]; wram_simp
    · rw [hzβ]; wram_simp
    · rw [hzf]; wram_simp

/-- **Comparison on renamed registers.** `NatCmp.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 12 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {A B : ℕ} (hpa : Holds w x.mem (x.regs (g pa)) A) (hpb : Holds w x.mem (x.regs (g pb)) B)
    (hfa : Fits w (blockEnd w (x.regs (g pa)) A)) (hfb : Fits w (blockEnd w (x.regs (g pb)) B)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (digitLen w A) (digitLen w B)) ∧
      y.regs (g ord) = (if A < B then 0 else if A = B then 1 else 2) ∧ y.mem = x.mem ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      y.regs (g beta) = x.regs (g beta) ∧ y.regs (g frontier) = x.regs (g frontier) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨hord, hm, ha, hb, hβ, hf⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hpa hpb hfa hfb)
  exact ⟨y, hy, hord, hm, ha, hb, hβ, hf, hframe⟩

end NatCmp

/-! ### Copy -/

namespace NatCopy

/-- Address of the block of the number `A` to copy (preserved). -/
abbrev pa : Fin 11 := 0
/-- The radix (preserved; copying does not use it). -/
abbrev beta : Fin 11 := 1
/-- The frontier: the first free address, advanced to the end of the copy. -/
abbrev frontier : Fin 11 := 2
/-- The result: the address of the copy, the initial frontier. -/
abbrev res : Fin 11 := 3
/-- The digit count of `A`. -/
abbrev n : Fin 11 := 4
/-- Loop index: the number of digits copied. -/
abbrev i : Fin 11 := 5
/-- Address of the first digit of `A`. -/
abbrev src : Fin 11 := 6
/-- Address of the first digit of the copy. -/
abbrev dst : Fin 11 := 7
/-- Address scratch. -/
abbrev addr : Fin 11 := 8
/-- The digit being copied. -/
abbrev digit : Fin 11 := 9
/-- Constant one. -/
abbrev one : Fin 11 := 10

/-- Copy the digit at index `i`. -/
def body : Code .standard 11 := ram[
  addr ← src + i; digit ← *addr; addr ← dst + i; *addr ← digit; i ← i + one ]

/-- Copy the `n` digits. -/
def loop : Code .standard 11 := .loop (.lt i n) body

/-- Copy the block at `pa` to a fresh block at the frontier: write the digit count, copy the
digits, and advance the frontier past the copy. -/
def program : Code .standard 11 := ram[
  one ← #1; res ← frontier; n ← *pa; *res ← n; src ← pa + one; dst ← res + one; i ← #0;
  ⟪loop⟫; frontier ← dst + n ]

/-- The instruction bound of the copy, for the digit count `la`. -/
def time (la : ℕ) : ℕ := 7 * la + 10

/-- The cells the copy allocates at the frontier, for the digit count `la`. -/
def alloc (la : ℕ) : ℕ := la + 1

/-- The loop invariant after `j` digits: the registers the body reads, the first `j` digits copied
from `pA + 1` to `f + 1`, and every other cell as after writing the digit count `ℓ` at `f`. -/
private def Inv (pA f ℓ : ℕ) (m : ℕ → ℕ) (j : ℕ) (y : Data 11) : Prop :=
  y.regs src = pA + 1 ∧ y.regs dst = f + 1 ∧ y.regs n = ℓ ∧ y.regs one = 1 ∧
    (∀ k < j, y.mem (f + 1 + k) = m (pA + 1 + k)) ∧
    ∀ a, ¬(f + 1 ≤ a ∧ a < f + 1 + j) → y.mem a = Function.update m f ℓ a

/-- One iteration copies one more digit. The source block lies below the destination. -/
private theorem body_step {w pA f ℓ : ℕ} {m : ℕ → ℕ} (hsep : pA + 1 + ℓ ≤ f)
    (hfit : Fits w (f + (ℓ + 1))) (y : Data 11) (hy : Inv pA f ℓ m (y.regs i) y)
    (hlt : y.regs i < ℓ) :
    ∃ z, ExecWithin w body y z 5 ∧ Inv pA f ℓ m (y.regs i + 1) z ∧ z.regs i = y.regs i + 1 := by
  obtain ⟨hys, hyd, hyn, hyo, hcopied, hrest⟩ := hy
  have hread : y.mem (pA + 1 + y.regs i) = m (pA + 1 + y.regs i) := by
    rw [hrest _ (by omega), Function.update_of_ne (by omega)]
  have h1 : Fits w (pA + 1 + y.regs i) := hfit.of_le (by omega)
  have h2 : Fits w (f + 1 + y.regs i) := hfit.of_le (by omega)
  have h3 : Fits w (y.regs i + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun k => m (pA + 1 + k)) hcopied hrest rfl
  unfold body
  wram_exec [hys, hyd, hyo, hread]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  exact ⟨by wram_simp [hys], by wram_simp [hyd], by wram_simp [hyn], by wram_simp [hyo], hc', hr'⟩

/-- **Copy.** For `w ≥ 2`, with the block of `A` at `pa` ending at or below the frontier `f` and
`f + ℓ_A + 1` fitting a word, the program writes a copy of the block of `A` at `f`, leaves `f` in
`res`, and advances the frontier to the end of the copy, within `7 ℓ_A + 10` instructions. Memory
below `f` and the registers `beta` and `pa` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 11) {A f : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f)
    (hpa : Holds w x.mem (x.regs pa) A) (hpaf : blockEnd w (x.regs pa) A ≤ f)
    (hfit : Fits w (f + alloc (digitLen w A))) :
    ∃ y, ExecWithin w program x y (time (digitLen w A)) ∧
      y.regs res = f ∧ Holds w y.mem f A ∧
      blockEnd w f A ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (digitLen w A) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs pa = x.regs pa := by
  unfold alloc at hfit ⊢
  unfold blockEnd at hpaf ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have hfa1 : Fits w (x.regs pa + 1) := hfit.of_le (by omega)
  have hff1 : Fits w (f + 1) := hfit.of_le (by omega)
  unfold program time
  wram_exec [hf, hpa.1]
  refine WP.name fun y hy => ?_
  have hyi : y.regs i = 0 := by subst hy; wram_simp
  have hP : Inv (x.regs pa) f (digitLen w A) x.mem (y.regs i) y := by
    rw [hyi]
    subst hy
    unfold Inv
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun k hk => absurd hk (Nat.not_lt_zero k), fun a _ => rfl⟩
  obtain ⟨z, hz, ⟨-, hzd, hzn, -, hcopied, hrest⟩, -⟩ :=
    ExecWithin.loop_count (index := i) (limit := n) (body := body)
      (Inv (x.regs pa) f (digitLen w A) x.mem) (fun y hy => hy.2.2.1)
      (body_step hpaf hfit) (by omega) hP
  have hzr : z.regs res = y.regs res := hz.regs_eq (by decide)
  have hzb : z.regs beta = y.regs beta := hz.regs_eq (by decide)
  have hza : z.regs pa = y.regs pa := hz.regs_eq (by decide)
  have hHolds : Holds w z.mem f A := by
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hrest f (by omega), Function.update_self]
    · rw [hcopied k hk, hpa.2 k hk]
  rw [hyi] at hz
  subst hy
  refine WP.of_execWithin hz ?_
  wram_exec [hzd, hzn]
  refine ⟨by wram_simp [hzr], hHolds, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    by wram_simp [hzb, hbeta], by wram_simp [hza]⟩
  show z.mem a = x.mem a
  rw [hrest a (by omega), Function.update_of_ne (by omega)]

/-- **Copy on renamed registers.** `NatCopy.exec` for the program run on the registers chosen by an
injective `g`; the registers outside the image of `g` keep their contents. -/
theorem exec_rename {r w : ℕ} (g : Fin 11 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {A f : ℕ} (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f)
    (hpa : Holds w x.mem (x.regs (g pa)) A) (hpaf : blockEnd w (x.regs (g pa)) A ≤ f)
    (hfit : Fits w (f + alloc (digitLen w A))) :
    ∃ y, ExecWithin w (program.rename g) x y (time (digitLen w A)) ∧
      y.regs (g res) = f ∧ Holds w y.mem f A ∧
      blockEnd w f A ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc (digitLen w A) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g pa) = x.regs (g pa) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨hres, hH, hlo, hhi, hmem, hβ, ha⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hf hpa hpaf hfit)
  exact ⟨y, hy, hres, hH, hlo, hhi, hmem, hβ, ha, hframe⟩

end NatCopy

end SingleExponentialLIP.WordRAM
