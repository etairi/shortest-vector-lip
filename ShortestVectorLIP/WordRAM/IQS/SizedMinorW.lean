import ShortestVectorLIP.WordRAM.IQS.DeltaW
import ShortestVectorLIP.WordRAM.IQS.FormsFWin

/-!
# [IQS18] on the word RAM: a nonsingular minor of prescribed size

The window procedure of the constructive regularity lemma ([IQS18] Lemma 4.1, `iqsWindowLoop`) asks for a nonsingular
`s × s` minor of a matrix `M` of rank at least `s`: `iqsSizedMinor MaxMinorFinder.bareiss M s`. By the program form
`iqsSizedMinor_bareiss_eq` (`FormsFWin.lean`, PF11) it is read off two runs of the Bareiss finder: on `M`, and on the
submatrix `M'` of its first `s` pivot rows (`iqsTopRows`); the rows of the minor are `pivotRows[pivotRows'[t]]` and
its columns `pivotCols'[t]`. This module runs that on the word RAM: `SizedMinorW` (144 registers). It proves no
numbered lemma of the paper.

## The program

1. `FinderW` on `M` (bank `0, …, 119`): the state and the rank `r`.
2. If `r < s`: the record `none` (`OptIdxPairAt`).
3. Otherwise the table of `M'` (`FMatAt` over `Fin s × β`, by pointer copies of the rows `pivotRows[t]` of `M`),
   `FinderW` on `M'`, and, if its rank is `s`, the record `some (I, J)`: a fresh word array of the rows
   `pivotRows[pivotRows'[t]]` and the pivot-column array of the second state (a view); otherwise `none`.

## Costs

`time m n b = 2 FinderW.time m n b + 15 m n + 9 m + 80` and `alloc m n b = 2 FinderW.alloc m n b + m n + m + 5`,
for `m = card α`, `n = card β` and entries of height at most `2 ^ b` (the minor has `s ≤ r ≤ m` rows).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-- The entries of the submatrix of the first `s` pivot rows are entries of the table of `M`. -/
theorem iqsTopRows_entry {α β : Type} [FinEnum α] [FinEnum β] (M : Matrix α β ℚ) {s : ℕ}
    (h : s ≤ (MaxMinorFinder.bareissState M).pivotRows.length) (t : ℕ) (ht : t < s) (j : ℕ)
    (hj : j < FinEnum.card β) :
    M (iqsTopRows M h ⟨t, ht⟩) (FinEnum.equiv.symm ⟨j, hj⟩) =
      (MaxMinorFinder.bareissTable M).entry ((MaxMinorFinder.bareissState M).pivotRows[t]'(by omega)) j :=
  (MaxMinorFinder.bareissTable_entry M (bareiss_pivotRow_lt M (by omega)) hj).symm

namespace SizedMinorW

/-! ### Registers and program -/

/-- The matrix of `FinderW` (bank register `FinderW.pm`). -/
abbrev fPm : Fin 144 := 111
/-- The radix of `FinderW` (bank register `FinderW.beta`). -/
abbrev fBeta : Fin 144 := 112
/-- The half width of `FinderW` (bank register `FinderW.half`). -/
abbrev fHalf : Fin 144 := 113
/-- The frontier of `FinderW` (bank register `FinderW.frontier`). -/
abbrev fFrontier : Fin 144 := 114
/-- The final state of `FinderW` (bank register `FinderW.res`). -/
abbrev fRes : Fin 144 := 115
/-- The rank of `FinderW` (bank register `FinderW.rk`). -/
abbrev fRk : Fin 144 := 116
/-- Input: the address of the matrix `M` (`FMatAt`; preserved). -/
abbrev pm : Fin 144 := 120
/-- Input: the size `s` of the minor (preserved). -/
abbrev ps : Fin 144 := 121
/-- The radix (preserved). -/
abbrev beta : Fin 144 := 122
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 144 := 123
/-- The frontier. -/
abbrev frontier : Fin 144 := 124
/-- Output: the address of the record `iqsSizedMinor bareiss M s` (`OptIdxPairAt`). -/
abbrev res : Fin 144 := 125
/-- The final state of the finder on `M`. -/
abbrev st1 : Fin 144 := 126
/-- The rank of `M`. -/
abbrev r1 : Fin 144 := 127
/-- The address of the table of `M'`. -/
abbrev mt : Fin 144 := 128
/-- The final state of the finder on `M'`. -/
abbrev st2 : Fin 144 := 129
/-- The rank of `M'`. -/
abbrev r2 : Fin 144 := 130
/-- Constant one. -/
abbrev one : Fin 144 := 131
/-- Constant two. -/
abbrev two : Fin 144 := 132
/-- The number `n` of columns. -/
abbrev nc : Fin 144 := 133
/-- The address of the pivot rows of `M`. -/
abbrev prow : Fin 144 := 134
/-- The address `pm + 2` of the entry pointers of `M`. -/
abbrev src : Fin 144 := 135
/-- The number `s n` of entries of `M'`. -/
abbrev sn : Fin 144 := 136
/-- The address of a pointer array being written. -/
abbrev cell : Fin 144 := 137
/-- Address scratch. -/
abbrev addr : Fin 144 := 138
/-- Scratch. -/
abbrev tmp : Fin 144 := 139
/-- The address of the rows of the minor. -/
abbrev rows : Fin 144 := 140
/-- The address of the pivot rows of `M'`. -/
abbrev prow2 : Fin 144 := 141
/-- The index of a loop. -/
abbrev ix : Fin 144 := 142
/-- Scratch. -/
abbrev ra : Fin 144 := 143

/-- The finder on `M`. -/
def find1 : Code .standard 144 := ram[
  fPm ← pm; fBeta ← beta; fHalf ← half; fFrontier ← frontier;
  ⟪FinderW.program.rename (natBank (by norm_num))⟫;
  st1 ← fRes; r1 ← fRk; frontier ← fFrontier; one ← #1; two ← #2 ]

/-- The record `none`. -/
def noneRec : Code .standard 144 := ram[
  res ← frontier; tmp ← #0; *res ← tmp; tmp ← #3; frontier ← res + tmp ]

/-- Entry `e` of the table of `M'`: the pointer of entry `(pivotRows[e / n], e % n)` of `M`. -/
def copyBody : Code .standard 144 := ram[
  ra ← ix / nc; tmp ← ix % nc;
  addr ← prow + ra; ra ← *addr; ra ← ra * nc; ra ← ra + tmp; addr ← src + ra; ra ← *addr;
  addr ← cell + ix; *addr ← ra; ix ← ix + one ]

/-- The loop over the entries of `M'`. -/
def copyLoop : Code .standard 144 := .loop (.lt ix sn) copyBody

/-- The header of the table of `M'`. -/
def copyInit : Code .standard 144 := ram[
  addr ← pm + one; nc ← *addr; src ← pm + two; addr ← st1 + two; addr ← addr + one; prow ← *addr;
  mt ← frontier; *mt ← ps; addr ← mt + one; *addr ← nc; cell ← mt + two; sn ← ps * nc; frontier ← cell + sn;
  ix ← #0 ]

/-- The finder on `M'`. -/
def find2 : Code .standard 144 := ram[
  fPm ← mt; fBeta ← beta; fHalf ← half; fFrontier ← frontier;
  ⟪FinderW.program.rename (natBank (by norm_num))⟫;
  st2 ← fRes; r2 ← fRk; frontier ← fFrontier ]

/-- Row `t` of the minor: `pivotRows[pivotRows'[t]]`. -/
def rowsBody : Code .standard 144 := ram[
  addr ← prow2 + ix; ra ← *addr; addr ← prow + ra; ra ← *addr; addr ← rows + ix; *addr ← ra; ix ← ix + one ]

/-- The loop over the rows of the minor. -/
def rowsLoop : Code .standard 144 := .loop (.lt ix ps) rowsBody

/-- The rows of the minor at the frontier. -/
def rowsInit : Code .standard 144 := ram[
  rows ← frontier; frontier ← rows + ps; addr ← st2 + two; addr ← addr + one; prow2 ← *addr; ix ← #0 ]

/-- The record `some (I, J)`: the rows of the minor and the pivot columns of `M'`. -/
def someRec : Code .standard 144 := ram[
  res ← frontier; *res ← one; addr ← res + one; *addr ← rows;
  addr ← addr + one; tmp ← st2 + two; tmp ← tmp + two; tmp ← *tmp; *addr ← tmp;
  tmp ← #3; frontier ← res + tmp ]

/-- The second half, for `s ≤ r`. -/
def second : Code .standard 144 := ram[
  ⟪copyInit⟫; ⟪copyLoop⟫; ⟪find2⟫;
  if r2 = ps then [ ⟪rowsInit⟫; ⟪rowsLoop⟫; ⟪someRec⟫ ] else [ ⟪noneRec⟫ ] ]

/-- **A nonsingular minor of prescribed size** (`iqsSizedMinor MaxMinorFinder.bareiss M s`, PF11). -/
def program : Code .standard 144 := ram[
  ⟪find1⟫;
  if r1 < ps then [ ⟪noneRec⟫ ] else [ ⟪second⟫ ] ]

/-! ### Costs -/

/-- The instruction bound. -/
def time (m n b : ℕ) : ℕ := 2 * FinderW.time m n b + 15 * (m * n) + 9 * m + 80

/-- The cells allocated at the frontier. -/
def alloc (m n b : ℕ) : ℕ := 2 * FinderW.alloc m n b + m * n + m + 5

/-- `time` is monotone. -/
theorem time_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') : time m n b ≤ time m' n' b' := by
  unfold time
  have h₁ := FinderW.time_mono hm hn hb
  have h₂ : m * n ≤ m' * n' := Nat.mul_le_mul hm hn
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    alloc m n b ≤ alloc m' n' b' := by
  unfold alloc
  have h₁ := FinderW.alloc_mono hm hn hb
  have h₂ : m * n ≤ m' * n' := Nat.mul_le_mul hm hn
  omega

/-- **Closed form of `time`.** `SizedMinorW.time m n b ≤ 72200 (m + 1) (n + 1)⁶ (b + 1)²`. -/
theorem time_le (m n b : ℕ) : time m n b ≤ 72200 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := by
  unfold time
  have h₁ := FinderW.time_le m n b
  obtain ⟨X, hX⟩ : ∃ X, (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 = X := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hmn : m * n ≤ X := by
    rw [← hX]
    calc m * n ≤ (m + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := by
          rw [Nat.mul_assoc]
          refine Nat.mul_le_mul_left _ ?_
          calc n + 1 ≤ (n + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
            _ ≤ (n + 1) ^ 6 * (b + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hm : m ≤ X := by
    rw [← hX]
    calc m ≤ m + 1 := by omega
      _ ≤ (m + 1) * ((n + 1) ^ 6 * (b + 1) ^ 2) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := by ring
  have e : 36000 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 = 36000 * X := by rw [← hX]; ring
  have e' : 72200 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 = 72200 * X := by rw [← hX]; ring
  rw [e] at h₁
  rw [e']
  omega

/-- **Closed form of `alloc`.** `SizedMinorW.alloc m n b ≤ 2610 (m + 1) (n + 1)⁶ (b + 1)²`. -/
theorem alloc_le (m n b : ℕ) : alloc m n b ≤ 2610 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := by
  unfold alloc
  have h₁ := FinderW.alloc_le m n b
  obtain ⟨X, hX⟩ : ∃ X, (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 = X := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hmn : m * n + m ≤ X := by
    rw [← hX]
    calc m * n + m = m * (n + 1) := by ring
      _ ≤ (m + 1) * (n + 1) := Nat.mul_le_mul (by omega) le_rfl
      _ ≤ (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := by
          rw [Nat.mul_assoc]
          refine Nat.mul_le_mul_left _ ?_
          calc n + 1 ≤ (n + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
            _ ≤ (n + 1) ^ 6 * (b + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have e : 1300 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 = 1300 * X := by rw [← hX]; ring
  have e' : 2610 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 = 2610 * X := by rw [← hX]; ring
  rw [e] at h₁
  rw [e']
  omega

/-! ### The loops -/

/-- The registers written by `copyBody`. -/
def copyRegs : List (Fin 144) := [ra, tmp, addr, ix]

/-- The invariant of the loop over the entries of `M'` after `e` rounds: the cell `C + e'` holds the pointer of entry
`(rows[e' / n], e' % n)` of the table of `M` at `pM`, for the pivot rows at `P`. -/
def CopyInv (y₀ : Data 144) (C pM n P : ℕ) (e : ℕ) (y : Data 144) : Prop :=
  (∀ q : Fin 144, q ∉ copyRegs → y.regs q = y₀.regs q) ∧ (∀ a < C, y.mem a = y₀.mem a) ∧
    ∀ e' < e, y.mem (C + e') = y₀.mem (pM + 2 + (y₀.mem (P + e' / n) * n + e' % n))

/-- **One entry of `M'`.** -/
theorem copy_step {w : ℕ} (y₀ : Data 144) {C pM m n s P : ℕ} (hnc : y₀.regs nc = n) (hprow : y₀.regs prow = P)
    (hsrc : y₀.regs src = pM + 2) (hcell : y₀.regs cell = C) (hone : y₀.regs one = 1) (hP : P + s ≤ C)
    (hpM : pM + 2 + m * n ≤ C) (hrow : ∀ t < s, y₀.mem (P + t) < m) (hfit : Fits w (C + s * n)) (y : Data 144)
    (hy : CopyInv y₀ C pM n P (y.regs ix) y) (hlt : y.regs ix < s * n) :
    ∃ z, ExecWithin w copyBody y z 11 ∧ CopyInv y₀ C pM n P (y.regs ix + 1) z ∧ z.regs ix = y.regs ix + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ix = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hmem, hcells⟩ := hy
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at hlt; omega
    · exact h0
  have hdiv : e / n < s := (Nat.div_lt_iff_lt_mul hnpos).2 hlt
  have hmod : e % n < n := Nat.mod_lt e hnpos
  have r_nc : y.regs nc = n := by rw [hregs nc (by decide), hnc]
  have r_prow : y.regs prow = P := by rw [hregs prow (by decide), hprow]
  have r_src : y.regs src = pM + 2 := by rw [hregs src (by decide), hsrc]
  have r_cell : y.regs cell = C := by rw [hregs cell (by decide), hcell]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide), hone]
  obtain ⟨i, hi⟩ : ∃ i, y₀.mem (P + e / n) = i := ⟨_, rfl⟩
  have him : i < m := hi ▸ hrow _ hdiv
  have hidx : i * n + e % n < m * n := idx_lt him hmod
  have hrd₁ : y.mem (P + e / n) = i := by rw [hmem _ (by omega), hi]
  obtain ⟨v, hv⟩ : ∃ v, y₀.mem (pM + 2 + (i * n + e % n)) = v := ⟨_, rfl⟩
  have hrd₂ : y.mem (pM + 2 + (i * n + e % n)) = v := by rw [hmem _ (by omega), hv]
  have hdle : e / n ≤ e := Nat.div_le_self e n
  have hmle : e % n ≤ e := Nat.mod_le e n
  have hin : i * n ≤ m * n := Nat.mul_le_mul_right _ him.le
  have hf₁ : Fits w (e / n) := hfit.of_le (by omega)
  have hf₂ : Fits w (e % n) := hfit.of_le (by omega)
  have hf₃ : Fits w (P + e / n) := hfit.of_le (by omega)
  have hf₄ : Fits w (i * n) := hfit.of_le (by omega)
  have hf₅ : Fits w (i * n + e % n) := hfit.of_le (by omega)
  have hf₆ : Fits w (pM + 2 + (i * n + e % n)) := hfit.of_le (by omega)
  have hf₇ : Fits w (C + e) := hfit.of_le (by omega)
  have hf₈ : Fits w (e + 1) := hfit.of_le (by omega)
  have hregs' : ∀ q : Fin 144, q ∉ copyRegs → q ≠ ra ∧ q ≠ tmp ∧ q ≠ addr ∧ q ≠ ix := by
    intro q hq
    simp only [copyRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact hq
  unfold copyBody
  wram_exec [he, r_nc, r_prow, r_src, r_cell, r_one, hrd₁, hrd₂]
  refine ⟨⟨fun q hq => ?_, fun a ha => ?_, fun e' he' => ?_⟩, by wram_simp⟩
  · obtain ⟨n₁, n₂, n₃, n₄⟩ := hregs' q hq
    wram_simp
    exact hregs q hq
  · wram_simp
    exact hmem a ha
  · rcases Nat.lt_succ_iff_lt_or_eq.mp he' with he'' | rfl
    · wram_simp
      exact hcells e' he''
    · wram_simp
      rw [hi, hv]

/-- The registers written by `rowsBody`. -/
def rowsRegs : List (Fin 144) := [addr, ra, ix]

/-- The invariant of the loop over the rows of the minor after `t` rounds: the cell `R + t'` holds `P[P₂[t']]`. -/
def RowsInv (y₀ : Data 144) (R P P₂ : ℕ) (t : ℕ) (y : Data 144) : Prop :=
  (∀ q : Fin 144, q ∉ rowsRegs → y.regs q = y₀.regs q) ∧ (∀ a < R, y.mem a = y₀.mem a) ∧
    ∀ t' < t, y.mem (R + t') = y₀.mem (P + y₀.mem (P₂ + t'))

/-- **One row of the minor.** -/
theorem rows_step {w : ℕ} (y₀ : Data 144) {R P P₂ s : ℕ} (hprow2 : y₀.regs prow2 = P₂) (hprow : y₀.regs prow = P)
    (hrows : y₀.regs rows = R) (hone : y₀.regs one = 1) (hP₂ : P₂ + s ≤ R) (hP : ∀ t < s, P + y₀.mem (P₂ + t) < R)
    (hfit : Fits w (R + s)) (y : Data 144) (hy : RowsInv y₀ R P P₂ (y.regs ix) y) (hlt : y.regs ix < s) :
    ∃ z, ExecWithin w rowsBody y z 7 ∧ RowsInv y₀ R P P₂ (y.regs ix + 1) z ∧ z.regs ix = y.regs ix + 1 := by
  obtain ⟨t, ht⟩ : ∃ t, y.regs ix = t := ⟨_, rfl⟩
  rw [ht] at hy hlt ⊢
  obtain ⟨hregs, hmem, hcells⟩ := hy
  have r_p2 : y.regs prow2 = P₂ := by rw [hregs prow2 (by decide), hprow2]
  have r_p : y.regs prow = P := by rw [hregs prow (by decide), hprow]
  have r_r : y.regs rows = R := by rw [hregs rows (by decide), hrows]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide), hone]
  obtain ⟨a, ha⟩ : ∃ a, y₀.mem (P₂ + t) = a := ⟨_, rfl⟩
  have haR : P + a < R := ha ▸ hP t hlt
  have hrd₁ : y.mem (P₂ + t) = a := by rw [hmem _ (by omega), ha]
  obtain ⟨v, hv⟩ : ∃ v, y₀.mem (P + a) = v := ⟨_, rfl⟩
  have hrd₂ : y.mem (P + a) = v := by rw [hmem _ (by omega), hv]
  have hf₁ : Fits w (P₂ + t) := hfit.of_le (by omega)
  have hf₂ : Fits w (P + a) := hfit.of_le (by omega)
  have hf₃ : Fits w (R + t) := hfit.of_le (by omega)
  have hf₄ : Fits w (t + 1) := hfit.of_le (by omega)
  have hregs' : ∀ q : Fin 144, q ∉ rowsRegs → q ≠ addr ∧ q ≠ ra ∧ q ≠ ix := by
    intro q hq
    simp only [rowsRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact hq
  unfold rowsBody
  wram_exec [ht, r_p2, r_p, r_r, r_one, hrd₁, hrd₂]
  refine ⟨⟨fun q hq => ?_, fun b hb => ?_, fun t' ht' => ?_⟩, by wram_simp⟩
  · obtain ⟨n₁, n₂, n₃⟩ := hregs' q hq
    wram_simp
    exact hregs q hq
  · wram_simp
    exact hmem b hb
  · rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht'' | rfl
    · wram_simp
      exact hcells t' ht''
    · wram_simp
      rw [ha, hv]

/-- **The record `none`.** -/
theorem none_exec {w : ℕ} (x : Data 144) {F : ℕ} (hf : x.regs frontier = F) (hfit : Fits w (F + 3)) :
    ∃ y, ExecWithin w noneRec x y 5 ∧ y.regs res = F ∧ y.regs frontier = F + 3 ∧ y.mem F = 0 ∧
      (∀ a < F, y.mem a = x.mem a) ∧ ∀ q : Fin 144, q ≠ res → q ≠ tmp → q ≠ frontier → y.regs q = x.regs q := by
  have h3 : Fits w 3 := hfit.of_le (by omega)
  unfold noneRec
  wram_exec [hf]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, fun a ha => by wram_simp, fun q b₁ b₂ b₃ => by wram_simp⟩

/-! ### The second half -/

section Second

variable {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]

set_option maxHeartbeats 1000000 in
/-- **The second half**, for `s ≤ r`: the table of `M'`, the finder on `M'`, and the record. -/
private theorem second_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 144) {M : Matrix α β ℚ} {s b pM Q₁ F₁ : ℕ}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hfr : y.regs frontier = F₁)
    (hpm : y.regs pm = pM) (hps : y.regs ps = s) (hst1 : y.regs st1 = Q₁) (hone : y.regs one = 1)
    (htwo : y.regs two = 2) (hM : FMatAt w y.mem pM M F₁)
    (hst : BareissStateAt w y.mem Q₁ (MaxMinorFinder.bareissState M) F₁)
    (hsr : s ≤ (MaxMinorFinder.bareissState M).pivotRows.length) (hb : ∀ i j, RatHeightLE b (M i j))
    (hfit : Fits w (F₁ + FinderW.alloc (FinEnum.card α) (FinEnum.card β) b +
      FinEnum.card α * FinEnum.card β + FinEnum.card α + 5)) :
    ∃ z, ExecWithin w second y z (FinderW.time (FinEnum.card α) (FinEnum.card β) b +
        13 * (FinEnum.card α * FinEnum.card β) + 9 * FinEnum.card α + 45) ∧
      OptIdxPairAt z.mem (z.regs res) (iqsSizedMinor MaxMinorFinder.bareiss M s) (z.regs frontier) ∧
      F₁ ≤ z.regs res ∧ F₁ ≤ z.regs frontier ∧
      z.regs frontier ≤ F₁ + FinderW.alloc (FinEnum.card α) (FinEnum.card β) b +
        FinEnum.card α * FinEnum.card β + FinEnum.card α + 5 ∧
      (∀ a < F₁, z.mem a = y.mem a) ∧ z.regs beta = radix w ∧ z.regs half = w / 2 ∧ z.regs pm = pM ∧
      z.regs ps = s := by
  have hT : RatTableAt w y.mem pM (MaxMinorFinder.bareissTable M) F₁ := (FMatAt.iff_ratTableAt M).1 hM
  have hcn : y.mem (pM + 1) = FinEnum.card β := hT.2.2.2.1
  have hMsz : pM + 2 + FinEnum.card α * FinEnum.card β ≤ F₁ := hT.2.1
  have hS6 : Q₁ + 6 ≤ F₁ := hst.1
  have hrows := hst.2.2.2.2.2.1
  obtain ⟨P, hP⟩ : ∃ P, y.mem (Q₁ + 3) = P := ⟨_, rfl⟩
  rw [hP] at hrows
  have hPr : P + (MaxMinorFinder.bareissState M).pivotRows.length ≤ F₁ := hrows.1
  have hrm := bareiss_pivotRows_length_le_card_rows M
  have hsm : s ≤ FinEnum.card α := hsr.trans hrm
  have hsn : s * FinEnum.card β ≤ FinEnum.card α * FinEnum.card β := Nat.mul_le_mul_right _ hsm
  have hcs : FinEnum.card (Fin s) = s := finEnum_card_fin s
  have hFT : FinderW.time s (FinEnum.card β) b ≤ FinderW.time (FinEnum.card α) (FinEnum.card β) b :=
    FinderW.time_mono hsm le_rfl le_rfl
  have hFA : FinderW.alloc s (FinEnum.card β) b ≤ FinderW.alloc (FinEnum.card α) (FinEnum.card β) b :=
    FinderW.alloc_mono hsm le_rfl le_rfl
  have hf₁ : Fits w (pM + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (pM + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (Q₁ + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (Q₁ + 2 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (F₁ + 2) := hfit.of_le (by omega)
  have hf₇ : Fits w (s * FinEnum.card β) := hfit.of_le (by omega)
  have hf₈ : Fits w (F₁ + 2 + s * FinEnum.card β) := hfit.of_le (by omega)
  have hP3 : y.mem (Q₁ + 2 + 1) = P := by rw [show Q₁ + 2 + 1 = Q₁ + 3 by omega, hP]
  -- the table of `M'`
  unfold second copyInit find2 rowsInit someRec
  wram_exec [hpm, hps, hst1, hone, htwo, hcn, hP3, hfr]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs ix = 0 ∧ x₁.regs nc = FinEnum.card β ∧ x₁.regs prow = P ∧ x₁.regs src = pM + 2 ∧
      x₁.regs cell = F₁ + 2 ∧ x₁.regs one = 1 ∧ x₁.regs sn = s * FinEnum.card β ∧ x₁.regs mt = F₁ ∧
      x₁.regs frontier = F₁ + 2 + s * FinEnum.card β ∧ x₁.regs beta = radix w ∧ x₁.regs half = w / 2 ∧
      x₁.regs pm = pM ∧ x₁.regs ps = s ∧ x₁.regs two = 2 := by
    subst hx₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hpm, hps, hst1, hone, htwo, hcn, hP3, hfr, hbeta, hhalf]
  obtain ⟨e₁ix, e₁nc, e₁pr, e₁src, e₁cell, e₁one, e₁sn, e₁mt, e₁fr, e₁β, e₁h, e₁pm, e₁ps, e₁two⟩ := e₁
  have hm₁ : ∀ a < F₁, x₁.mem a = y.mem a := fun a ha => by subst hx₁; wram_simp
  have hm₁h : x₁.mem F₁ = s ∧ x₁.mem (F₁ + 1) = FinEnum.card β := by
    subst hx₁; constructor <;> wram_simp [hps, hcn, hfr, hpm, hone]
  have hrow₁ : ∀ t < s, x₁.mem (P + t) < FinEnum.card α := fun t ht => by
    rw [hm₁ _ (by omega), hrows.2 t (by omega), List.getD_eq_getElem]; exact bareiss_pivotRow_lt M (by omega)
  have hI₁ : CopyInv x₁ (F₁ + 2) pM (FinEnum.card β) P (x₁.regs ix) x₁ := by
    rw [e₁ix]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun e' he' => absurd he' (Nat.not_lt_zero _)⟩
  obtain ⟨y₁, hy₁, hI₁', -⟩ := ExecWithin.loop_count (index := ix) (limit := sn) (N := s * FinEnum.card β)
    (T := 11) (body := copyBody) (fun e y' => CopyInv x₁ (F₁ + 2) pM (FinEnum.card β) P e y')
    (fun y' hy' => (hy'.1 sn (by decide)).trans e₁sn)
    (fun y' hy' he => copy_step x₁ e₁nc e₁pr e₁src e₁cell e₁one (by omega) (by omega) hrow₁ hf₈ y' hy' he)
    (by rw [e₁ix]; omega) hI₁
  rw [e₁ix, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨hreg₁, hmem₁, hcell₁⟩ := hI₁'
  have g₁ : ∀ q : Fin 144, q ≠ ra → q ≠ tmp → q ≠ addr → q ≠ ix → y₁.regs q = x₁.regs q :=
    fun q b₁ b₂ b₃ b₄ => hreg₁ q (by
      simp only [copyRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨b₁, b₂, b₃, b₄⟩)
  -- the table of `M'` is valid
  have hM' : FMatAt w y₁.mem F₁ (M.submatrix (iqsTopRows M hsr) id) (F₁ + 2 + s * FinEnum.card β) := by
    refine ⟨by rw [hcs]; omega, by rw [hcs, hmem₁ _ (by omega), hm₁h.1],
      by rw [hmem₁ _ (by omega), hm₁h.2], fun t j => ?_⟩
    have ht : (t : ℕ) < s := lt_of_lt_of_eq t.isLt hcs
    have hj : (j : ℕ) < FinEnum.card β := j.isLt
    have hidx : (t : ℕ) * FinEnum.card β + j < s * FinEnum.card β := idx_lt ht hj
    have hpos : 0 < FinEnum.card β := by omega
    have hdiv : ((t : ℕ) * FinEnum.card β + j) / FinEnum.card β = t := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : ((t : ℕ) * FinEnum.card β + j) % FinEnum.card β = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have htr : (t : ℕ) < (MaxMinorFinder.bareissState M).pivotRows.length := by omega
    have hpi := bareiss_pivotRow_lt M htr
    have hidx' := idx_lt hpi hj
    have e₁' : x₁.mem (P + t) = (MaxMinorFinder.bareissState M).pivotRows[(t : ℕ)] := by
      rw [hm₁ _ (by omega), hrows.2 t htr, List.getD_eq_getElem _ _ htr]
    have hc := hcell₁ _ hidx
    rw [hdiv, hmod, e₁', hm₁ _ (by omega)] at hc
    change RatAt w y₁.mem (y₁.mem (F₁ + 2 + (t * FinEnum.card β + j)))
      (M (iqsTopRows M hsr (FinEnum.equiv.symm t)) (FinEnum.equiv.symm j)) _
    have hv : M (iqsTopRows M hsr (FinEnum.equiv.symm t)) (FinEnum.equiv.symm j) =
        (MaxMinorFinder.bareissTable M).entry ((MaxMinorFinder.bareissState M).pivotRows[(t : ℕ)]) j :=
      (congrArg (fun z : Fin s => M (iqsTopRows M hsr z) (FinEnum.equiv.symm j)) (finEnum_equiv_symm_fin t)).trans
        (iqsTopRows_entry M hsr t ht j hj)
    rw [hc, hv]
    have := hT.2.2.2.2 _ hpi _ hj
    exact (this.mono_mem fun a ha => by rw [hmem₁ a (by omega), hm₁ a ha]).mono (by omega)
  have hbM' : ∀ i j, RatHeightLE b ((M.submatrix (iqsTopRows M hsr) id) i j) := fun i j => hb _ _
  -- the finder on `M'`
  have k₁ : y₁.regs mt = F₁ ∧ y₁.regs frontier = F₁ + 2 + s * FinEnum.card β ∧ y₁.regs beta = radix w ∧
      y₁.regs half = w / 2 ∧ y₁.regs pm = pM ∧ y₁.regs ps = s ∧ y₁.regs one = 1 ∧ y₁.regs two = 2 ∧
      y₁.regs prow = P := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide) (by decide) (by decide) (by decide)]
    · exact e₁mt
    · exact e₁fr
    · exact e₁β
    · exact e₁h
    · exact e₁pm
    · exact e₁ps
    · exact e₁one
    · exact e₁two
    · exact e₁pr
  obtain ⟨k₁mt, k₁f, k₁β, k₁h, k₁m, k₁s, k₁o, k₁t, k₁p⟩ := k₁
  have hfitF : Fits w (F₁ + 2 + s * FinEnum.card β + FinderW.alloc (FinEnum.card (Fin s)) (FinEnum.card β) b) :=
    hfit.of_le (by rw [hcs]; omega)
  wram_exec [k₁mt, k₁f, k₁β, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (FinderW.exec hw (x₂.comap (natBank (k := 120) (n := 144) (by norm_num)))
    (M := M.submatrix (iqsTopRows M hsr) id) (b := b) (f := F₁ + 2 + s * FinEnum.card β)
    (by show x₂.regs fBeta = radix w; subst hx₂; wram_simp [k₁β])
    (by show x₂.regs fHalf = w / 2; subst hx₂; wram_simp [k₁h])
    (by show x₂.regs fFrontier = F₁ + 2 + s * FinEnum.card β; subst hx₂; wram_simp [k₁f])
    (by show FMatAt w x₂.mem (x₂.regs fPm) _ _; rw [em₂]; subst hx₂; wram_simp [k₁mt]; exact hM')
    hbM' hfitF)
    renamed (natBank_injective _) with y₂ ⟨⟨hst₂, hrk₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ q, y₂.regs fRes = q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs fFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R, y₂.regs fRk = R := ⟨_, rfl⟩
  have hst₂' : BareissStateAt w y₂.mem Q₂ (MaxMinorFinder.bareissState (M.submatrix (iqsTopRows M hsr) id)) F₂ := by
    rw [← hQ₂, ← hF₂]; exact hst₂
  have hrk₂' : R₂ = (MaxMinorFinder.bareissState (M.submatrix (iqsTopRows M hsr) id)).pivotRows.length := by
    rw [← hR₂]; exact hrk₂
  have hlo₂' : F₁ + 2 + s * FinEnum.card β ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + 2 + s * FinEnum.card β + FinderW.alloc s (FinEnum.card β) b := by
    have h := hhi₂; rw [hcs] at h; rw [← hF₂]; exact h
  have hm₂ : ∀ a < F₁ + 2 + s * FinEnum.card β, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 144, 120 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ (by omega))
  have k₂ : y₂.regs beta = radix w ∧ y₂.regs half = w / 2 ∧ y₂.regs pm = pM ∧ y₂.regs ps = s ∧ y₂.regs one = 1 ∧
      y₂.regs two = 2 ∧ y₂.regs prow = P := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)] <;> subst hx₂ <;>
      wram_simp [k₁β, k₁h, k₁m, k₁s, k₁o, k₁t, k₁p]
  obtain ⟨k₂β, k₂h, k₂m, k₂s, k₂o, k₂t, k₂p⟩ := k₂
  have hmem₂' : ∀ a < F₁, y₂.mem a = y.mem a := fun a ha => by
    rw [hm₂ a (by omega), hmem₁ a (by omega), hm₁ a ha]
  have hFT' : FinderW.time (FinEnum.card (Fin s)) (FinEnum.card β) b ≤
      FinderW.time (FinEnum.card α) (FinEnum.card β) b := by rw [hcs]; exact hFT
  -- the record
  by_cases h' : (MaxMinorFinder.bareissState (M.submatrix (iqsTopRows M hsr) id)).pivotRows.length = s
  · -- some: the rows of the minor
    have hrows₂ := hst₂'.2.2.2.2.2.1
    have hcols₂ := hst₂'.2.2.2.2.2.2.1
    have hS6₂ : Q₂ + 6 ≤ F₂ := hst₂'.1
    obtain ⟨P₂, hP₂⟩ : ∃ P, y₂.mem (Q₂ + 3) = P := ⟨_, rfl⟩
    obtain ⟨C₂, hC₂⟩ : ∃ C, y₂.mem (Q₂ + 4) = C := ⟨_, rfl⟩
    rw [hP₂] at hrows₂
    rw [hC₂] at hcols₂
    have hP₂r : P₂ + s ≤ F₂ := by have := hrows₂.1; rw [h'] at this; exact this
    have hP23 : y₂.mem (Q₂ + 2 + 1) = P₂ := by rw [show Q₂ + 2 + 1 = Q₂ + 3 by omega, hP₂]
    have hC24 : y₂.mem (Q₂ + 2 + 2) = C₂ := by rw [show Q₂ + 2 + 2 = Q₂ + 4 by omega, hC₂]
    have hrkv : R₂ = s := by rw [hrk₂', h']
    have hg₁ : Fits w (F₂ + s) := hfit.of_le (by omega)
    have hg₂ : Fits w (Q₂ + 2) := hfit.of_le (by omega)
    have hg₃ : Fits w (Q₂ + 2 + 1) := hfit.of_le (by omega)
    wram_exec [hQ₂, hF₂, hR₂, hrkv, k₂s, hP23]
    refine WP.name fun x₃ hx₃ => ?_
    have e₃ : x₃.regs ix = 0 ∧ x₃.regs rows = F₂ ∧ x₃.regs prow2 = P₂ ∧ x₃.regs prow = P ∧ x₃.regs one = 1 ∧
        x₃.regs ps = s ∧ x₃.regs frontier = F₂ + s ∧ x₃.regs st2 = Q₂ ∧ x₃.regs two = 2 ∧
        x₃.regs beta = radix w ∧ x₃.regs half = w / 2 ∧ x₃.regs pm = pM := by
      subst hx₃
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        wram_simp [hQ₂, hF₂, hR₂, hrkv, k₂s, hP23, k₂p, k₂o, k₂t, k₂β, k₂h, k₂m]
    obtain ⟨e₃ix, e₃rows, e₃p2, e₃p, e₃one, e₃ps, e₃fr, e₃st2, e₃two, e₃β, e₃h, e₃pm⟩ := e₃
    have hm₃ : ∀ a < F₂, x₃.mem a = y₂.mem a := fun a ha => by subst hx₃; wram_simp
    have hProw : ∀ t < s, P + x₃.mem (P₂ + t) < F₂ := fun t ht => by
      have ht' : t < (MaxMinorFinder.bareissState (M.submatrix (iqsTopRows M hsr) id)).pivotRows.length := by omega
      rw [hm₃ _ (by omega), hrows₂.2 t ht', List.getD_eq_getElem _ _ ht']
      have := bareiss_pivotRow_lt (M.submatrix (iqsTopRows M hsr) id) ht'
      rw [hcs] at this
      omega
    have hI₃ : RowsInv x₃ F₂ P P₂ (x₃.regs ix) x₃ := by
      rw [e₃ix]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun t' ht' => absurd ht' (Nat.not_lt_zero _)⟩
    obtain ⟨y₃, hy₃, hI₃', -⟩ := ExecWithin.loop_count (index := ix) (limit := ps) (N := s) (T := 7)
      (body := rowsBody) (fun t y' => RowsInv x₃ F₂ P P₂ t y')
      (fun y' hy' => (hy'.1 ps (by decide)).trans e₃ps)
      (fun y' hy' ht => rows_step x₃ e₃p2 e₃p e₃rows e₃one (by omega) hProw hg₁ y' hy' ht)
      (by rw [e₃ix]; omega) hI₃
    rw [e₃ix, Nat.sub_zero] at hy₃
    refine WP.of_execWithin hy₃ ?_
    obtain ⟨hreg₃, hmem₃, hcell₃⟩ := hI₃'
    have g₃ : ∀ q : Fin 144, q ≠ addr → q ≠ ra → q ≠ ix → y₃.regs q = x₃.regs q :=
      fun q b₁ b₂ b₃ => hreg₃ q (by
        simp only [rowsRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨b₁, b₂, b₃⟩)
    have k₃ : y₃.regs frontier = F₂ + s ∧ y₃.regs one = 1 ∧ y₃.regs rows = F₂ ∧ y₃.regs st2 = Q₂ ∧
        y₃.regs two = 2 ∧ y₃.regs beta = radix w ∧ y₃.regs half = w / 2 ∧ y₃.regs pm = pM ∧ y₃.regs ps = s := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₃ _ (by decide) (by decide) (by decide)]
      · exact e₃fr
      · exact e₃one
      · exact e₃rows
      · exact e₃st2
      · exact e₃two
      · exact e₃β
      · exact e₃h
      · exact e₃pm
      · exact e₃ps
    obtain ⟨k₃f, k₃o, k₃r, k₃s, k₃t, k₃β, k₃h, k₃m, k₃ps⟩ := k₃
    have hC24' : y₃.mem (Q₂ + 2 + 2) = C₂ := by rw [hmem₃ _ (by omega), hm₃ _ (by omega), hC24]
    have hh₁ : Fits w (F₂ + s + 1) := hfit.of_le (by omega)
    have hh₂ : Fits w (F₂ + s + 1 + 1) := hfit.of_le (by omega)
    have hh₃ : Fits w (Q₂ + 2 + 2) := hfit.of_le (by omega)
    have hh₄ : Fits w (F₂ + s + 3) := hfit.of_le (by omega)
    have h3 : Fits w 3 := hfit.of_le (by omega)
    obtain ⟨I, J, hIJ, hI, hJ⟩ := iqsSizedMinor_bareiss_of_eq M hsr h'
    wram_exec [k₃f, k₃o, k₃r, k₃s, k₃t, hC24']
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; rw [hmem₃ a (by omega), hm₃ a (by omega), hmem₂' a ha], by wram_simp [k₃β],
      by wram_simp [k₃h], by wram_simp [k₃m], by wram_simp [k₃ps]⟩
    rw [hIJ]
    show _ + 2 < _ ∧ _ = 1 ∧ FIdxAt _ _ I _ ∧ FIdxAt _ _ J _
    refine ⟨by wram_simp; omega, by wram_simp, ?_, ?_⟩
    · wram_simp
      unfold FIdxAt
      rw [hI]
      refine ⟨by simp only [List.length_map]; rw [h']; omega, fun t ht => ?_⟩
      simp only [List.length_map] at ht
      have hts : t < s := by rw [h'] at ht; exact ht
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact ht), List.getElem_map]
      have hc := hcell₃ t hts
      have hpt : (MaxMinorFinder.bareissState (M.submatrix (iqsTopRows M hsr) id)).pivotRows[t] < s :=
        lt_of_lt_of_eq (bareiss_pivotRow_lt (M.submatrix (iqsTopRows M hsr) id) ht) hcs
      have e₁ : x₃.mem (P₂ + t) = (MaxMinorFinder.bareissState (M.submatrix (iqsTopRows M hsr) id)).pivotRows[t] := by
        rw [hm₃ _ (by omega), hrows₂.2 t ht, List.getD_eq_getElem _ _ ht]
      rw [e₁, hm₃ _ (by omega)] at hc
      simp only [Function.update_apply]
      split_ifs <;> try omega
      rw [hc, hm₂ _ (by omega), hmem₁ _ (by omega), hm₁ _ (by omega)]
      exact hrows.2 _ (by omega)
    · wram_simp
      unfold FIdxAt
      rw [hJ]
      have hcl := hcols₂.1
      refine ⟨by omega, fun t ht => ?_⟩
      simp only [Function.update_apply]
      split_ifs <;> try omega
      rw [hmem₃ _ (by omega), hm₃ _ (by omega)]
      exact hcols₂.2 t ht
  · -- none
    have hrkv : R₂ ≠ s := by rw [hrk₂']; exact h'
    have hg₁ : Fits w (F₂ + 3) := hfit.of_le (by omega)
    wram_exec [hQ₂, hF₂, hR₂, k₂s, hrkv]
    wram_call (none_exec (w := w) _ (F := F₂) (by wram_simp [hF₂]) hg₁) with z ⟨hzres, hzfr, hz0, hzmem, hzregs⟩
    rw [iqsSizedMinor_bareiss_of_ne M hsr h']
    refine ⟨by omega, ⟨by rw [hzres, hzfr]; omega, by rw [hzres]; exact hz0⟩, by rw [hzres]; omega,
      by rw [hzfr]; omega, by rw [hzfr]; omega, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hzmem a (by omega)]; wram_simp; exact hmem₂' a ha
    · rw [hzregs beta (by decide) (by decide) (by decide)]; wram_simp [k₂β]
    · rw [hzregs half (by decide) (by decide) (by decide)]; wram_simp [k₂h]
    · rw [hzregs pm (by decide) (by decide) (by decide)]; wram_simp [k₂m]
    · rw [hzregs ps (by decide) (by decide) (by decide)]; wram_simp [k₂s]

end Second

/-! ### The program -/

set_option maxHeartbeats 1000000 in
/-- **A nonsingular minor of prescribed size on the word RAM** (`iqsSizedMinor MaxMinorFinder.bareiss M s`, PF11). For
`w ≥ 2`, a matrix `M : Matrix α β ℚ` at `pm` (`FMatAt`) below the frontier `f`, with entries of height at most `2 ^ b`,
the size `s` in `ps`, the radix in `beta` and `w / 2` in `half`, and the largest address `f + alloc m n b` fitting a word
(`m = card α`, `n = card β`), the program writes the record of `iqsSizedMinor MaxMinorFinder.bareiss M s`
(`OptIdxPairAt`: the flag, and the index arrays of the rows and columns of the minor) at the address in `res`, at or
above `f`, within `time m n b` instructions; all new cells lie in `[f, f + alloc m n b)`. Memory below `f`, the radix,
`half`, `pm` and `ps` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 144) {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]
    {M : Matrix α β ℚ} {s b f : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hps : x.regs ps = s) (hM : FMatAt w x.mem (x.regs pm) M f)
    (hb : ∀ i j, RatHeightLE b (M i j)) (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) b)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) b) ∧
      OptIdxPairAt y.mem (y.regs res) (iqsSizedMinor MaxMinorFinder.bareiss M s) (y.regs frontier) ∧
      f ≤ y.regs res ∧ f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (FinEnum.card α) (FinEnum.card β) b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pm = x.regs pm ∧
      y.regs ps = s := by
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  rw [hpM] at hM ⊢
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  unfold program find1
  wram_exec [hpM, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (FinderW.exec hw (x₁.comap (natBank (k := 120) (n := 144) (by norm_num))) (M := M) (b := b) (f := f)
    (by show x₁.regs fBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs fHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs fFrontier = f; subst hx₁; wram_simp [hf])
    (by show FMatAt w x₁.mem (x₁.regs fPm) M f; rw [em₁]; subst hx₁; wram_simp [hpM]; exact hM)
    hb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hst₁, hrk₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨Q₁, hQ₁⟩ : ∃ q, y₁.regs fRes = q := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs fFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R, y₁.regs fRk = R := ⟨_, rfl⟩
  have hst₁' : BareissStateAt w y₁.mem Q₁ (MaxMinorFinder.bareissState M) F₁ := by
    rw [← hQ₁, ← hF₁]; exact hst₁
  have hrk₁' : R₁ = (MaxMinorFinder.bareissState M).pivotRows.length := by rw [← hR₁]; exact hrk₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + FinderW.alloc (FinEnum.card α) (FinEnum.card β) b := by rw [← hF₁]; exact hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 144, 120 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
  have k₁ : y₁.regs pm = pM ∧ y₁.regs ps = s ∧ y₁.regs beta = radix w ∧ y₁.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;> wram_simp [hpM, hps, hbeta, hhalf]
  obtain ⟨k₁m, k₁s, k₁β, k₁h⟩ := k₁
  have hM₁ : FMatAt w y₁.mem pM M F₁ := (hM.mono_mem fun a ha => hm₁ a ha).mono hlo₁'
  by_cases hrs : R₁ < s
  · -- too few pivots: `none`
    have hg : Fits w (F₁ + 3) := hfit.of_le (by omega)
    wram_exec [hQ₁, hF₁, hR₁, k₁s, hrs]
    wram_call (none_exec (w := w) _ (F := F₁) (by wram_simp [hF₁]) hg) with z ⟨hzres, hzfr, hz0, hzmem, hzregs⟩
    rw [iqsSizedMinor_bareiss_of_not_le M (by omega)]
    refine ⟨by omega, ⟨by rw [hzres, hzfr]; omega, by rw [hzres]; exact hz0⟩, by rw [hzres]; omega,
      by rw [hzfr]; omega, by rw [hzfr]; omega, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hzmem a (by omega)]; wram_simp; exact hm₁ a ha
    · rw [hzregs beta (by decide) (by decide) (by decide)]; wram_simp [k₁β]
    · rw [hzregs half (by decide) (by decide) (by decide)]; wram_simp [k₁h]
    · rw [hzregs pm (by decide) (by decide) (by decide)]; wram_simp [k₁m]
    · rw [hzregs ps (by decide) (by decide) (by decide)]; wram_simp [k₁s]
  · -- the second half
    have hsr : s ≤ (MaxMinorFinder.bareissState M).pivotRows.length := by omega
    wram_exec [hQ₁, hF₁, hR₁, k₁s, hrs]
    wram_call (second_exec hw _ (M := M) (s := s) (b := b) (pM := pM) (Q₁ := Q₁) (F₁ := F₁)
      (by wram_simp [k₁β]) (by wram_simp [k₁h]) (by wram_simp [hF₁]) (by wram_simp [k₁m]) (by wram_simp [k₁s])
      (by wram_simp [hQ₁]) (by wram_simp) (by wram_simp)
      (by wram_simp; exact hM₁) (by wram_simp; exact hst₁') hsr hb (hfit.of_le (by omega)))
      with z ⟨hrec, hzres, hzlo, hzhi, hzmem, hzβ, hzh, hzm, hzs⟩
    refine ⟨by omega, hrec, by omega, by omega, by omega, fun a ha => ?_, hzβ, hzh, hzm, hzs⟩
    rw [hzmem a (by omega)]; wram_simp; exact hm₁ a ha

/-- **A minor of prescribed size on renamed registers.** `SizedMinorW.exec` for the program run on the registers chosen
by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 144 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] {M : Matrix α β ℚ} {s b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hps : x.regs (g ps) = s) (hM : FMatAt w x.mem (x.regs (g pm)) M f) (hb : ∀ i j, RatHeightLE b (M i j))
    (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (FinEnum.card α) (FinEnum.card β) b) ∧
      OptIdxPairAt y.mem (y.regs (g res)) (iqsSizedMinor MaxMinorFinder.bareiss M s) (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (FinEnum.card α) (FinEnum.card β) b ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pm) = x.regs (g pm) ∧ y.regs (g ps) = s ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hps hM hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end SizedMinorW

end ShortestVectorLIP.WordRAM.IqsW
