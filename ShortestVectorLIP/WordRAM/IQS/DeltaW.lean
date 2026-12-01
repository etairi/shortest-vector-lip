import ShortestVectorLIP.WordRAM.IQS.FinderW
import ShortestVectorLIP.WordRAM.IQS.CanonLinAlg

/-!
# [IQS18] on the word RAM: the determinant `δ` of the Bareiss minor

The derived operations of the Bareiss finder (`IQS/LinAlgF.lean`: `pre`, `inRange`, `kerList`) read the determinant
`δ = MaxMinorFinder.bareiss.delta M = det M[I, J]` of the nonsingular maximal minor, which Level F computes by the
Leibniz formula. By the canonical-value lemma CV2 (`bareiss_delta_eq`, `CanonLinAlg.lean`) it is the final pivot
determinant of the elimination divided by the product `bareissPivotDen M r` of the row multipliers of the `r` pivot
rows, where the multiplier of row `i` is the product `denProd (bareissTable M) i n` of its denominators. This module
computes `δ` that way on the word RAM, from the final state of `FinderW`. It proves no numbered lemma of the paper.

## The program (`DeltaW`, 77 registers)

The block `1` at the frontier; for every pivot row `a < r` (the row `i = pivotRows[a]` of the table of `M`, `FMatAt`)
and every column `j < n`, the product is multiplied by the denominator of the entry `(i, j)` (`NatMul` in the bank
`0, …, 24`), so that after the loops it is `bareissPivotDen M r` (`bareissPivotDen_succ`, `denProd_succ`); then
`RatMake` (bank `0, …, 56`) reduces `pivotDet / bareissPivotDen M r`, which is `δ` (`bareiss_delta_eq`).

## Costs

For `m = card α`, `n = card β` and entries of height at most `2 ^ b`, the partial products are at most
`2 ^ (n (n b))` (`bareissPivotDen_le`, `denProd_le`), so with `P = n (n b) + 1`:

* `stepTime n b = NatMul.time P (b + 1) + 11`, `rowTime n b = n (stepTime n b + 2) + 8`;
* `time m n b = n (rowTime n b + 2) + RatMake.time (makeBits m n b) (makeBits m n b) + 40` with
  `makeBits m n b = bareissBits m n b + P` (the pivot determinant has at most `bareissBits m n b` bits);
* `alloc m n b = 2 + n (n (P + b + 2)) + RatMake.alloc (makeBits m n b) (makeBits m n b)`.

Closed forms (independent of `m`, since only the `r ≤ n` pivot rows are read): `time m n b ≤ 82000 (n + 1)⁴ (b + 1)²`
and `alloc m n b ≤ 1700 (n + 1)⁴ (b + 1)²`.

## Main results

* `DeltaW.exec`, `DeltaW.exec_rename`: `δ = MaxMinorFinder.bareiss.delta M` at `res` (`RatAt`).
* `bareissPivotDen_le`, `ratBits_bareiss_delta_le`: sizes (`ratBits δ ≤ makeBits m n b`).
* `DeltaW.time_mono`, `DeltaW.alloc_mono`, `DeltaW.time_le`, `DeltaW.alloc_le`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### Sizes -/

/-- A natural number at most `2 ^ k` has at most `k + 1` digits. -/
theorem iqs_digitLen_le_of_le_two_pow {w N k : ℕ} (hw : 2 ≤ w) (h : N ≤ 2 ^ k) : digitLen w N ≤ k + 1 := by
  have h₁ := digitLen_le_log hw N
  have h₂ : Nat.log 2 N ≤ k := (Nat.log_mono_right h).trans (by rw [Nat.log_pow (by norm_num)])
  omega

/-- A natural number at most `2 ^ k` has bit length at most `k + 1`. -/
theorem iqs_log_add_one_le_of_le_two_pow {N k : ℕ} (h : N ≤ 2 ^ k) : Nat.log 2 N + 1 ≤ k + 1 := by
  have h₂ : Nat.log 2 N ≤ k := (Nat.log_mono_right h).trans (by rw [Nat.log_pow (by norm_num)])
  omega

section Sizes

variable {α β : Type} [FinEnum α] [FinEnum β]

/-- The number of pivots is at most `card β`. -/
theorem bareiss_pivotRows_length_le_card (M : Matrix α β ℚ) :
    (MaxMinorFinder.bareissState M).pivotRows.length ≤ FinEnum.card β :=
  (bareissInv_pivotRows_length_le (MaxMinorFinder.bareissState_inv M)).trans (min_le_right _ _)

/-- The number of pivots is at most `card α`. -/
theorem bareiss_pivotRows_length_le_card_rows (M : Matrix α β ℚ) :
    (MaxMinorFinder.bareissState M).pivotRows.length ≤ FinEnum.card α :=
  (bareissInv_pivotRows_length_le (MaxMinorFinder.bareissState_inv M)).trans (min_le_left _ _)

/-- A pivot row is a row of the table. -/
theorem bareiss_pivotRow_lt (M : Matrix α β ℚ) {a : ℕ} (ha : a < (MaxMinorFinder.bareissState M).pivotRows.length) :
    (MaxMinorFinder.bareissState M).pivotRows[a] < FinEnum.card α :=
  (MaxMinorFinder.bareissState_inv M).row_lt _ (List.getElem_mem _)

/-- The multiplier of a row of the table of `M` with entries of height at most `2 ^ b` is at most `2 ^ (j b)` after
`j ≤ n` entries. -/
theorem denProd_bareissTable_le (M : Matrix α β ℚ) {b : ℕ} (hb : ∀ i j, RatHeightLE b (M i j)) {i j : ℕ}
    (hi : i < FinEnum.card α) (hj : j ≤ FinEnum.card β) :
    denProd (MaxMinorFinder.bareissTable M) i j ≤ 2 ^ (j * b) :=
  denProd_le _ (fun j' hj' => by rw [MaxMinorFinder.bareissTable_entry M hi hj']; exact (hb _ _).2) hj

/-- **The product of the pivot multipliers**: `bareissPivotDen M a ≤ 2 ^ (a (n b))` for `a ≤ r`. -/
theorem bareissPivotDen_le (M : Matrix α β ℚ) {b : ℕ} (hb : ∀ i j, RatHeightLE b (M i j)) :
    ∀ a ≤ (MaxMinorFinder.bareissState M).pivotRows.length,
      bareissPivotDen M a ≤ 2 ^ (a * (FinEnum.card β * b))
  | 0, _ => by rw [bareissPivotDen_zero]; simp
  | a + 1, ha => by
    rw [bareissPivotDen_succ M (by omega), Nat.succ_mul, pow_add]
    exact Nat.mul_le_mul (bareissPivotDen_le M hb a (by omega))
      (denProd_bareissTable_le M hb (bareiss_pivotRow_lt M (by omega)) le_rfl)

/-- The partial products of the program: `bareissPivotDen M a · denProd T i j ≤ 2 ^ (n (n b))` for `a < r`,
`j ≤ n`. -/
theorem bareissPivotDen_mul_denProd_le (M : Matrix α β ℚ) {b : ℕ} (hb : ∀ i j, RatHeightLE b (M i j)) {a i j : ℕ}
    (ha : a < (MaxMinorFinder.bareissState M).pivotRows.length) (hi : i < FinEnum.card α)
    (hj : j ≤ FinEnum.card β) :
    bareissPivotDen M a * denProd (MaxMinorFinder.bareissTable M) i j ≤
      2 ^ (FinEnum.card β * (FinEnum.card β * b)) := by
  have h₁ := bareissPivotDen_le M hb a ha.le
  have h₂ := denProd_bareissTable_le M hb hi hj
  have hr := bareiss_pivotRows_length_le_card M
  calc bareissPivotDen M a * denProd (MaxMinorFinder.bareissTable M) i j
      ≤ 2 ^ (a * (FinEnum.card β * b)) * 2 ^ (j * b) := Nat.mul_le_mul h₁ h₂
    _ = 2 ^ (a * (FinEnum.card β * b) + j * b) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (FinEnum.card β * (FinEnum.card β * b)) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have e₁ : j * b ≤ FinEnum.card β * b := Nat.mul_le_mul_right _ hj
        have e₂ : (a + 1) * (FinEnum.card β * b) ≤ FinEnum.card β * (FinEnum.card β * b) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at e₂
        omega

/-- The pivot determinant of the Bareiss finder has at most `bareissBits m n b` bits. -/
theorem log_pivotDet_add_one_le (M : Matrix α β ℚ) {b : ℕ} (hb : ∀ i j, RatHeightLE b (M i j)) :
    Nat.log 2 (MaxMinorFinder.bareissState M).pivotDet.natAbs + 1 ≤
      bareissBits (FinEnum.card α) (FinEnum.card β) b := by
  have hB : ∀ i : Fin (clearDenoms (MaxMinorFinder.bareissTable M)).numRows,
      ∀ j : Fin (clearDenoms (MaxMinorFinder.bareissTable M)).numCols,
      |(clearDenoms (MaxMinorFinder.bareissTable M)).toMatrix i j| ≤
        ((2 ^ ((FinEnum.card β + 1) * b) : ℕ) : ℤ) :=
    clearDenoms_abs_le _ fun i j => by
      rw [RatTable.toMatrix_apply, MaxMinorFinder.bareissTable_entry M i.2 j.2]; exact hb _ _
  have h₁ := natAbs_pivotDet_le (MaxMinorFinder.bareissState_inv M) hB
  have h₂ : Nat.log 2 (MaxMinorFinder.bareissState M).pivotDet.natAbs ≤
      Nat.log 2 (bareissEntryBound (FinEnum.card α) (FinEnum.card β) b) := Nat.log_mono_right h₁
  have h₃ := log_bareissEntryBound_add_one_le (FinEnum.card α) (FinEnum.card β) b
  omega

/-- The bit length bound of the two inputs of `RatMake` in `DeltaW`. -/
def deltaMakeBits (m n b : ℕ) : ℕ := bareissBits m n b + (n * (n * b) + 1)

/-- **The size of `δ`**: `ratBits δ ≤ bareissBits m n b + n (n b) + 1`. -/
theorem ratBits_bareiss_delta_le [Fintype α] [Fintype β] (M : Matrix α β ℚ) {b : ℕ}
    (hb : ∀ i j, RatHeightLE b (M i j)) :
    ratBits (MaxMinorFinder.bareiss.delta M) ≤ deltaMakeBits (FinEnum.card α) (FinEnum.card β) b := by
  set z := (MaxMinorFinder.bareissState M).pivotDet
  set d := bareissPivotDen M (MaxMinorFinder.bareissState M).pivotRows.length
  have hd : 0 < d := bareissPivotDen_pos M _
  have hδ : MaxMinorFinder.bareiss.delta M = (z : ℚ) / d := bareiss_delta_eq M
  obtain ⟨hnum, hden⟩ := num_den_div_natCast z hd
  have h₁ : (MaxMinorFinder.bareiss.delta M).num.natAbs ≤ z.natAbs := by
    rw [hδ, hnum, Int.natAbs_ediv_of_dvd]
    · exact Nat.div_le_self _ _
    · exact Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
  have h₂ : (MaxMinorFinder.bareiss.delta M).den ≤ d := by rw [hδ, hden]; exact Nat.div_le_self _ _
  have hd' : d ≤ 2 ^ (FinEnum.card β * (FinEnum.card β * b)) := by
    have := bareissPivotDen_le M hb _ le_rfl
    refine this.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ ?_))
    exact bareiss_pivotRows_length_le_card M
  have e₁ : Nat.log 2 (MaxMinorFinder.bareiss.delta M).num.natAbs ≤ Nat.log 2 z.natAbs := Nat.log_mono_right h₁
  have e₂ : Nat.log 2 z.natAbs + 1 ≤ bareissBits (FinEnum.card α) (FinEnum.card β) b :=
    log_pivotDet_add_one_le M hb
  have e₃ : Nat.log 2 (MaxMinorFinder.bareiss.delta M).den + 1 ≤ FinEnum.card β * (FinEnum.card β * b) + 1 :=
    iqs_log_add_one_le_of_le_two_pow (h₂.trans hd')
  unfold ratBits deltaMakeBits
  omega

end Sizes

namespace DeltaW

/-! ### Registers and program -/

/-- The first factor of `NatMul` (bank register `NatMul.pa`). -/
abbrev mulPa : Fin 77 := 0
/-- The second factor of `NatMul` (bank register `NatMul.pb`). -/
abbrev mulPb : Fin 77 := 1
/-- The radix of `NatMul` (bank register `NatMul.beta`). -/
abbrev mulBeta : Fin 77 := 2
/-- The frontier of `NatMul` (bank register `NatMul.frontier`). -/
abbrev mulFrontier : Fin 77 := 3
/-- The product of `NatMul` (bank register `NatMul.res`). -/
abbrev mulRes : Fin 77 := 4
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
/-- Input: the address of the matrix `M` (`FMatAt`; preserved). -/
abbrev pm : Fin 77 := 57
/-- Input: the address of the final state `bareissState M` (`BareissStateAt`; preserved). -/
abbrev pst : Fin 77 := 58
/-- The radix (preserved). -/
abbrev beta : Fin 77 := 59
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 77 := 60
/-- The frontier. -/
abbrev frontier : Fin 77 := 61
/-- Output: the address of `δ` (`RatAt`). -/
abbrev res : Fin 77 := 62
/-- Constant one. -/
abbrev one : Fin 77 := 63
/-- The number `r` of pivots. -/
abbrev kk : Fin 77 := 64
/-- The address of the word array of the pivot rows. -/
abbrev prow : Fin 77 := 65
/-- The number `n` of columns. -/
abbrev nc : Fin 77 := 66
/-- The address `pm + 2` of the entry pointers of `M`. -/
abbrev src : Fin 77 := 67
/-- The pivot index `a`. -/
abbrev aa : Fin 77 := 68
/-- The column index `j`. -/
abbrev jj : Fin 77 := 69
/-- The address `src + i n` of the pointers of row `i = pivotRows[a]`. -/
abbrev rowS : Fin 77 := 70
/-- The address of the block of the product. -/
abbrev acc : Fin 77 := 71
/-- Address scratch. -/
abbrev addr : Fin 77 := 72
/-- Scratch. -/
abbrev tmp : Fin 77 := 73
/-- The address of the rational entry `(i, j)`. -/
abbrev qp : Fin 77 := 74
/-- The address of its denominator. -/
abbrev denp : Fin 77 := 75
/-- The address of the pivot determinant. -/
abbrev detp : Fin 77 := 76

/-- Read the number of pivots, the pivot rows, the number of columns, and write the block `1` at the frontier. -/
def init : Code .standard 77 := ram[
  one ← #1; addr ← #2; addr ← pst + addr; kk ← *addr;
  addr ← #3; addr ← pst + addr; prow ← *addr;
  addr ← pm + one; nc ← *addr; addr ← #2; src ← pm + addr;
  acc ← frontier; *acc ← one; addr ← acc + one; *addr ← one; frontier ← addr + one;
  aa ← #0 ]

/-- One step of the product: `acc ← acc · den (M i j)` (`NatMul`). -/
def prodBody : Code .standard 77 := ram[
  addr ← rowS + jj; qp ← *addr; addr ← qp + one; denp ← *addr;
  mulPa ← acc; mulPb ← denp; mulBeta ← beta; mulFrontier ← frontier;
  ⟪NatMul.program.rename (natBank (by norm_num))⟫;
  acc ← mulRes; frontier ← mulFrontier; jj ← jj + one ]

/-- The loop over the columns of a pivot row. -/
def prodLoop : Code .standard 77 := .loop (.lt jj nc) prodBody

/-- Pivot row `a`: the row `i = pivotRows[a]`, and the product over its columns. -/
def rowBody : Code .standard 77 := ram[
  addr ← prow + aa; tmp ← *addr; tmp ← tmp * nc; rowS ← src + tmp;
  jj ← #0; ⟪prodLoop⟫; aa ← aa + one ]

/-- The loop over the pivot rows. -/
def rowLoop : Code .standard 77 := .loop (.lt aa kk) rowBody

/-- `δ = pivotDet / ∏ multipliers` (`RatMake`). -/
def finish : Code .standard 77 := ram[
  addr ← pst + one; detp ← *addr;
  mkPa ← detp; mkPb ← acc; mkBeta ← beta; mkHalf ← half; mkFrontier ← frontier;
  ⟪RatMake.program.rename (natBank (by norm_num))⟫;
  res ← mkRes; frontier ← mkFrontier ]

/-- **The determinant of the Bareiss minor** (CV2): the product of the multipliers of the pivot rows, then
`pivotDet / product` in lowest terms. -/
def program : Code .standard 77 := ram[ ⟪init⟫; ⟪rowLoop⟫; ⟪finish⟫ ]

/-! ### Costs -/

/-- The bit length bound `n (n b) + 1` of the partial products. -/
def prodBits (n b : ℕ) : ℕ := n * (n * b) + 1

/-- The instruction bound of one step of the product. -/
def stepTime (n b : ℕ) : ℕ := NatMul.time (prodBits n b) (b + 1) + 11

/-- The cells allocated by one step of the product. -/
def stepAlloc (n b : ℕ) : ℕ := NatMul.alloc (prodBits n b) (b + 1)

/-- The instruction bound of one pivot row. -/
def rowTime (n b : ℕ) : ℕ := n * (stepTime n b + 2) + 8

/-- The instruction bound, for an `m × n` matrix with entries of height at most `2 ^ b`. -/
def time (m n b : ℕ) : ℕ :=
  n * (rowTime n b + 2) + RatMake.time (deltaMakeBits m n b) (deltaMakeBits m n b) + 40

/-- The cells allocated at the frontier. -/
def alloc (m n b : ℕ) : ℕ :=
  2 + n * (n * stepAlloc n b) + RatMake.alloc (deltaMakeBits m n b) (deltaMakeBits m n b)

private theorem natMulTime_mono {a a' c c' : ℕ} (ha : a ≤ a') (hc : c ≤ c') :
    NatMul.time a c ≤ NatMul.time a' c' := by
  unfold NatMul.time; gcongr

/-- `deltaMakeBits` is monotone. -/
theorem makeBits_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    deltaMakeBits m n b ≤ deltaMakeBits m' n' b' := by
  unfold deltaMakeBits
  have := FinderW.bits_mono hm hn hb
  have : n * (n * b) ≤ n' * (n' * b') := Nat.mul_le_mul hn (Nat.mul_le_mul hn hb)
  omega

/-- `time` is monotone. -/
theorem time_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    time m n b ≤ time m' n' b' := by
  unfold time rowTime stepTime prodBits
  have h₁ : NatMul.time (n * (n * b) + 1) (b + 1) ≤ NatMul.time (n' * (n' * b') + 1) (b' + 1) :=
    natMulTime_mono (by have := Nat.mul_le_mul hn (Nat.mul_le_mul hn hb); omega) (by omega)
  have h₂ := RatMake.time_mono (makeBits_mono hm hn hb) (makeBits_mono hm hn hb)
  have h₃ : n * (n * (NatMul.time (n * (n * b) + 1) (b + 1) + 11 + 2) + 8 + 2) ≤
      n' * (n' * (NatMul.time (n' * (n' * b') + 1) (b' + 1) + 11 + 2) + 8 + 2) := by gcongr
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    alloc m n b ≤ alloc m' n' b' := by
  unfold alloc stepAlloc prodBits NatMul.alloc
  have h₂ := RatMake.alloc_mono (makeBits_mono hm hn hb) (makeBits_mono hm hn hb)
  have h₃ : n * (n * (n * (n * b) + 1 + (b + 1) + 1)) ≤ n' * (n' * (n' * (n' * b') + 1 + (b' + 1) + 1)) := by
    gcongr
  omega

/-- `deltaMakeBits m n b + 1 ≤ 9 (n + 1)² (b + 1)` (the number of pivots is at most `n`). -/
theorem makeBits_succ_le (m n b : ℕ) : deltaMakeBits m n b + 1 ≤ 9 * (n + 1) ^ 2 * (b + 1) := by
  unfold deltaMakeBits
  have h₁ := FinderW.bits_succ_le m n b
  have h₂ : n * (n * b) + 1 ≤ (n + 1) ^ 2 * (b + 1) := by nlinarith
  nlinarith

/-- One step of the product: `stepTime n b + 2 ≤ 95 (n + 1)² (b + 1)²`. -/
theorem stepTime_le (n b : ℕ) : stepTime n b + 2 ≤ 95 * ((n + 1) ^ 2 * (b + 1) ^ 2) := by
  unfold stepTime prodBits NatMul.time
  obtain ⟨Y, hY⟩ : ∃ Y, (n + 1) ^ 2 * (b + 1) ^ 2 = Y := ⟨_, rfl⟩
  have hQ : n * (n * b) + 1 ≤ (n + 1) ^ 2 * (b + 1) := by nlinarith
  have hA : (n * (n * b) + 1) * (b + 1) ≤ Y := by
    rw [← hY]
    calc (n * (n * b) + 1) * (b + 1) ≤ (n + 1) ^ 2 * (b + 1) * (b + 1) := Nat.mul_le_mul_right _ hQ
      _ = (n + 1) ^ 2 * (b + 1) ^ 2 := by ring
  have hB : n * (n * b) + 1 ≤ Y := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hA
  have hC : b + 1 ≤ Y := by
    rw [← hY]
    calc b + 1 ≤ (b + 1) * ((n + 1) ^ 2 * (b + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = (n + 1) ^ 2 * (b + 1) ^ 2 := by ring
  have e : 13 * (n * (n * b) + 1) * (b + 1) = 13 * ((n * (n * b) + 1) * (b + 1)) := by ring
  rw [e]
  omega

/-- One pivot row: `rowTime n b + 2 ≤ 105 (n + 1)³ (b + 1)²`. -/
theorem rowTime_le (n b : ℕ) : rowTime n b + 2 ≤ 105 * ((n + 1) ^ 3 * (b + 1) ^ 2) := by
  unfold rowTime
  have h := stepTime_le n b
  obtain ⟨Y, hY⟩ : ∃ Y, (n + 1) ^ 2 * (b + 1) ^ 2 = Y := ⟨_, rfl⟩
  rw [hY] at h
  have hY1 : 1 ≤ Y := by rw [← hY]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : (n + 1) ^ 3 * (b + 1) ^ 2 = (n + 1) * Y := by rw [← hY]; ring
  rw [e]
  have h₁ : n * (stepTime n b + 2) ≤ n * (95 * Y) := Nat.mul_le_mul_left _ h
  have h₂ : n * (95 * Y) + 10 ≤ 105 * ((n + 1) * Y) := by nlinarith
  omega

/-- **Closed form of `time`.** `DeltaW.time m n b ≤ 82000 (n + 1)⁴ (b + 1)²` (independent of `m`: only the `r ≤ n`
pivot rows are read). -/
theorem time_le (m n b : ℕ) : time m n b ≤ 82000 * (n + 1) ^ 4 * (b + 1) ^ 2 := by
  unfold time
  have h₁ := rowTime_le n b
  have h₂ : n * (rowTime n b + 2) ≤ 105 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by
    calc n * (rowTime n b + 2) ≤ (n + 1) * (105 * ((n + 1) ^ 3 * (b + 1) ^ 2)) := Nat.mul_le_mul (by omega) h₁
      _ = 105 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by ring
  have hD := makeBits_succ_le m n b
  have h₃ : RatMake.time (deltaMakeBits m n b) (deltaMakeBits m n b) ≤ 81000 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by
    unfold RatMake.time
    obtain ⟨D, hDd⟩ : ∃ D, deltaMakeBits m n b = D := ⟨_, rfl⟩
    rw [hDd] at hD ⊢
    have e₁ : D * (400 * D + 500) + 100 * D + 300 ≤ 1000 * (D + 1) ^ 2 := by nlinarith
    have e₂ : (D + 1) ^ 2 ≤ 81 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by
      calc (D + 1) ^ 2 ≤ (9 * (n + 1) ^ 2 * (b + 1)) ^ 2 := Nat.pow_le_pow_left hD 2
        _ = 81 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by ring
    omega
  obtain ⟨X, hX⟩ : ∃ X, (n + 1) ^ 4 * (b + 1) ^ 2 = X := ⟨_, rfl⟩
  rw [hX] at h₂ h₃
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : 82000 * (n + 1) ^ 4 * (b + 1) ^ 2 = 82000 * X := by rw [← hX]; ring
  rw [e]
  omega

/-- **Closed form of `alloc`.** `DeltaW.alloc m n b ≤ 1700 (n + 1)⁴ (b + 1)²`. -/
theorem alloc_le (m n b : ℕ) : alloc m n b ≤ 1700 * (n + 1) ^ 4 * (b + 1) ^ 2 := by
  unfold alloc
  have hs : stepAlloc n b ≤ 3 * ((n + 1) ^ 2 * (b + 1)) := by
    unfold stepAlloc prodBits NatMul.alloc
    nlinarith
  have h₂ : n * (n * stepAlloc n b) ≤ 3 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by
    calc n * (n * stepAlloc n b) ≤ (n + 1) * ((n + 1) * (3 * ((n + 1) ^ 2 * (b + 1)))) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hs)
      _ = 3 * ((n + 1) ^ 4 * (b + 1)) := by ring
      _ ≤ 3 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by
          have : b + 1 ≤ (b + 1) ^ 2 := by nlinarith
          gcongr
  have hD := makeBits_succ_le m n b
  have h₃ : RatMake.alloc (deltaMakeBits m n b) (deltaMakeBits m n b) ≤ 1620 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by
    unfold RatMake.alloc
    obtain ⟨D, hDd⟩ : ∃ D, deltaMakeBits m n b = D := ⟨_, rfl⟩
    rw [hDd] at hD ⊢
    have e₁ : D * (8 * D + 16) + 4 * D + 20 ≤ 20 * (D + 1) ^ 2 := by nlinarith
    have e₂ : (D + 1) ^ 2 ≤ 81 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by
      calc (D + 1) ^ 2 ≤ (9 * (n + 1) ^ 2 * (b + 1)) ^ 2 := Nat.pow_le_pow_left hD 2
        _ = 81 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by ring
    omega
  obtain ⟨X, hX⟩ : ∃ X, (n + 1) ^ 4 * (b + 1) ^ 2 = X := ⟨_, rfl⟩
  rw [hX] at h₂ h₃
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : 1700 * (n + 1) ^ 4 * (b + 1) ^ 2 = 1700 * X := by rw [← hX]; ring
  rw [e]
  omega

/-! ### The loops -/

/-- The registers changed by the loops. -/
def loopRegs : List (Fin 77) := [aa, jj, rowS, acc, addr, tmp, qp, denp, frontier]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 77) : Prop :=
  ∀ q : Fin 77, 57 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 77} (hq : 57 ≤ q.val) :
    q ≠ mulPa ∧ q ≠ mulPb ∧ q ≠ mulBeta ∧ q ≠ mulFrontier ∧ q ≠ mkPa ∧ q ≠ mkPb ∧ q ≠ mkBeta ∧
      q ≠ mkHalf ∧ q ≠ mkFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

section Loops

variable {α β : Type} [FinEnum α] [FinEnum β]

/-- The invariant of the product loop of pivot row `a`, whose row in the table is `i`: `acc` holds
`bareissPivotDen M a · denProd T i j` after `j` columns. -/
def ProdInv (w : ℕ) (M : Matrix α β ℚ) (pM f a i Fa E : ℕ) (Mr : ℕ → ℕ) (x₀ : Data 77) (j : ℕ)
    (y : Data 77) : Prop :=
  Frozen x₀ y ∧ y.regs aa = a ∧ y.regs rowS = pM + 2 + i * FinEnum.card β ∧
    NatAt w y.mem (y.regs acc) (bareissPivotDen M a * denProd (MaxMinorFinder.bareissTable M) i j)
      (y.regs frontier) ∧
    Fa ≤ y.regs frontier ∧ y.regs frontier ≤ Fa + j * E ∧ (∀ c < f, y.mem c = Mr c)

/-- **One step of the product.** -/
private theorem prod_step {w : ℕ} (hw : 2 ≤ w) {M : Matrix α β ℚ} {pM f a i Fa b : ℕ} {Mr : ℕ → ℕ}
    {x₀ : Data 77} (hT : RatTableAt w Mr pM (MaxMinorFinder.bareissTable M) f) (hfFa : f ≤ Fa)
    (hb : ∀ i j, RatHeightLE b (M i j)) (ha : a < (MaxMinorFinder.bareissState M).pivotRows.length)
    (hi : i < FinEnum.card α) (hx₀beta : x₀.regs beta = radix w)
    (hx₀one : x₀.regs one = 1) (hfit : Fits w (Fa + FinEnum.card β * stepAlloc (FinEnum.card β) b))
    (y : Data 77)
    (hy : ProdInv w M pM f a i Fa (stepAlloc (FinEnum.card β) b) Mr x₀ (y.regs jj) y)
    (hj : y.regs jj < FinEnum.card β) :
    ∃ z, ExecWithin w prodBody y z (stepTime (FinEnum.card β) b) ∧
      ProdInv w M pM f a i Fa (stepAlloc (FinEnum.card β) b) Mr x₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hya, hyrowS, hyA, hyF₀, hyF, hyM⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjv] at hj hyA hyF ⊢
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨Ac, hAc⟩ : ∃ a, y.regs acc = a := ⟨_, rfl⟩
  rw [hFy] at hyA hyF hyF₀
  rw [hAc] at hyA
  obtain ⟨-, hMsz, -, -, hMent⟩ := hT
  have hMent' : ∀ i < FinEnum.card α, ∀ j < FinEnum.card β,
      RatAt w Mr (Mr (pM + 2 + (i * FinEnum.card β + j))) ((MaxMinorFinder.bareissTable M).entry i j) f :=
    hMent
  have hent := hMent' i hi jv hj
  obtain ⟨Q, hQ⟩ : ∃ Q, Mr (pM + 2 + (i * FinEnum.card β + jv)) = Q := ⟨_, rfl⟩
  rw [hQ] at hent
  obtain ⟨hQf, -, hden⟩ := hent
  obtain ⟨D, hD⟩ : ∃ v, Mr (Q + 1) = v := ⟨_, rfl⟩
  rw [hD] at hden
  have hidx := idx_lt hi hj
  have hMsz' : pM + 2 + FinEnum.card α * FinEnum.card β ≤ f := hMsz
  have hrd₁ : y.mem (pM + 2 + i * FinEnum.card β + jv) = Q := by
    rw [hyM _ (by omega), Nat.add_assoc, hQ]
  have hrd₂ : y.mem (Q + 1) = D := by rw [hyM _ (by omega), hD]
  have hdenY : NatAt w y.mem D ((MaxMinorFinder.bareissTable M).entry i jv).den f :=
    hden.mono_mem fun c hc => hyM c (by omega)
  have hdE := hdenY.2
  -- sizes
  have hlA : digitLen w (bareissPivotDen M a * denProd (MaxMinorFinder.bareissTable M) i jv) ≤
      prodBits (FinEnum.card β) b :=
    iqs_digitLen_le_of_le_two_pow hw (bareissPivotDen_mul_denProd_le M hb ha hi hj.le)
  have hlB : digitLen w ((MaxMinorFinder.bareissTable M).entry i jv).den ≤ b + 1 :=
    iqs_digitLen_le_of_le_two_pow hw (by rw [MaxMinorFinder.bareissTable_entry M hi hj]; exact (hb _ _).2)
  have hE : NatMul.alloc (digitLen w (bareissPivotDen M a * denProd (MaxMinorFinder.bareissTable M) i jv))
      (digitLen w ((MaxMinorFinder.bareissTable M).entry i jv).den) ≤ stepAlloc (FinEnum.card β) b := by
    unfold stepAlloc NatMul.alloc; omega
  have hTm : NatMul.time (digitLen w (bareissPivotDen M a * denProd (MaxMinorFinder.bareissTable M) i jv))
      (digitLen w ((MaxMinorFinder.bareissTable M).entry i jv).den) + 11 ≤ stepTime (FinEnum.card β) b := by
    unfold stepTime; have := natMulTime_mono hlA hlB; omega
  have hstep : (jv + 1) * stepAlloc (FinEnum.card β) b =
      jv * stepAlloc (FinEnum.card β) b + stepAlloc (FinEnum.card β) b := Nat.succ_mul _ _
  have hle : (jv + 1) * stepAlloc (FinEnum.card β) b ≤ FinEnum.card β * stepAlloc (FinEnum.card β) b :=
    Nat.mul_le_mul_right _ hj
  have hE1 : 1 ≤ stepAlloc (FinEnum.card β) b := by unfold stepAlloc NatMul.alloc; omega
  have hnE : FinEnum.card β ≤ FinEnum.card β * stepAlloc (FinEnum.card β) b := Nat.le_mul_of_pos_right _ hE1
  have hf₁ : Fits w (pM + 2 + i * FinEnum.card β + jv) := hfit.of_le (by omega)
  have hf₂ : Fits w (Q + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (jv + 1) := hfit.of_le (by omega)
  unfold prodBody
  wram_exec [hyrowS, hjv, hrd₁, hrd₂, hAc, hybeta, hFy, hyone]
  refine WP.name fun y₁ hy₁ => ?_
  have em : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (NatMul.exec hw (y₁.comap (natBank (k := 25) (n := 77) (by norm_num)))
    (A := bareissPivotDen M a * denProd (MaxMinorFinder.bareissTable M) i jv)
    (B := ((MaxMinorFinder.bareissTable M).entry i jv).den) (f := Fy)
    (by show y₁.regs mulBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs mulFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show Holds w y₁.mem (y₁.regs mulPa) _; rw [em]; subst hy₁; wram_simp [hAc]; exact hyA.1)
    (by show blockEnd w (y₁.regs mulPa) _ ≤ Fy; subst hy₁; wram_simp [hAc]; exact hyA.2)
    (by show Holds w y₁.mem (y₁.regs mulPb) _; rw [em]; subst hy₁; wram_simp; exact hdenY.1)
    (by show blockEnd w (y₁.regs mulPb) _ ≤ Fy; subst hy₁; wram_simp; omega)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hH₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs mulRes = Fy := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs mulFrontier = F := ⟨_, rfl⟩
  have hlo₂' : blockEnd w Fy (bareissPivotDen M a * denProd (MaxMinorFinder.bareissTable M) i jv *
      ((MaxMinorFinder.bareissTable M).entry i jv).den) ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ Fy + NatMul.alloc (digitLen w (bareissPivotDen M a *
      denProd (MaxMinorFinder.bareissTable M) i jv))
      (digitLen w ((MaxMinorFinder.bareissTable M).entry i jv).den) := hF₂ ▸ hhi₂
  have hFyF₂ : Fy ≤ F₂ := le_trans (by unfold blockEnd; omega) hlo₂'
  have g : ∀ q : Fin 77, 57 ≤ q.val → q ≠ addr → q ≠ qp → q ≠ denp → y₂.regs q = y.regs q := by
    intro q hq b₁ b₂ b₃
    obtain ⟨c₁, c₂, c₃, c₄, -⟩ := bank_ne hq
    rw [hout₂ q (natBank_ne _ (by omega))]; subst hy₁; wram_simp
  have k₁ : y₂.regs jj = jv := by rw [g jj (by decide) (by decide) (by decide) (by decide), hjv]
  have k₂ : y₂.regs one = 1 := by
    rw [g one (by decide) (by decide) (by decide) (by decide), hyone]
  wram_exec [hr₂, hF₂, k₁, k₂]
  refine ⟨⟨fun q hq hS => ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hS'
    wram_simp
    rw [g q hq b₅ b₇ b₈]
    exact hfz q hq hS
  · wram_simp
    rw [g aa (by decide) (by decide) (by decide) (by decide), hya]
  · wram_simp
    rw [g rowS (by decide) (by decide) (by decide) (by decide), hyrowS]
  · wram_simp
    rw [denProd_succ, ← Nat.mul_assoc]
    exact ⟨hH₂, hlo₂'⟩
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    rw [hmem₂ c (by omega), em, hyM c hc]

/-- The invariant of the loop over the pivot rows: `acc` holds `bareissPivotDen M a` after `a` pivot rows. -/
def RowInv (w : ℕ) (M : Matrix α β ℚ) (f E : ℕ) (Mr : ℕ → ℕ) (x₀ : Data 77) (a : ℕ) (y : Data 77) : Prop :=
  Frozen x₀ y ∧ NatAt w y.mem (y.regs acc) (bareissPivotDen M a) (y.regs frontier) ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + a * (FinEnum.card β * E) ∧ (∀ c < f, y.mem c = Mr c)

/-- **One pivot row.** -/
private theorem row_step {w : ℕ} (hw : 2 ≤ w) {M : Matrix α β ℚ} {pM pS f b : ℕ} {Mr : ℕ → ℕ}
    {x₀ : Data 77} (hT : RatTableAt w Mr pM (MaxMinorFinder.bareissTable M) f)
    (hst : BareissStateAt w Mr pS (MaxMinorFinder.bareissState M) f) (hb : ∀ i j, RatHeightLE b (M i j))
    (hx₀prow : x₀.regs prow = Mr (pS + 3)) (hx₀nc : x₀.regs nc = FinEnum.card β)
    (hx₀src : x₀.regs src = pM + 2) (hx₀beta : x₀.regs beta = radix w) (hx₀one : x₀.regs one = 1)
    (hfit : Fits w (f + 2 + FinEnum.card β * (FinEnum.card β * stepAlloc (FinEnum.card β) b)))
    (y : Data 77) (hy : RowInv w M f (stepAlloc (FinEnum.card β) b) Mr x₀ (y.regs aa) y)
    (ha : y.regs aa < (MaxMinorFinder.bareissState M).pivotRows.length) :
    ∃ z, ExecWithin w rowBody y z (rowTime (FinEnum.card β) b) ∧
      RowInv w M f (stepAlloc (FinEnum.card β) b) Mr x₀ (y.regs aa + 1) z ∧ z.regs aa = y.regs aa + 1 := by
  obtain ⟨hfz, hyA, hyF₀, hyF, hyM⟩ := hy
  obtain ⟨av, hav⟩ : ∃ v, y.regs aa = v := ⟨_, rfl⟩
  rw [hav] at ha hyA hyF ⊢
  have hync : y.regs nc = FinEnum.card β := (hfz nc (by decide) (by decide)).trans hx₀nc
  have hysrc : y.regs src = pM + 2 := (hfz src (by decide) (by decide)).trans hx₀src
  have hyprow : y.regs prow = Mr (pS + 3) := (hfz prow (by decide) (by decide)).trans hx₀prow
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨Ac, hAc⟩ : ∃ a, y.regs acc = a := ⟨_, rfl⟩
  rw [hFy] at hyA hyF hyF₀
  rw [hAc] at hyA
  -- the pivot row
  have hrows := hst.2.2.2.2.2.1
  have hrlen := hrows.1
  have hi : (MaxMinorFinder.bareissState M).pivotRows[av] < FinEnum.card α := bareiss_pivotRow_lt M ha
  have hrd : y.mem (Mr (pS + 3) + av) = (MaxMinorFinder.bareissState M).pivotRows[av] := by
    rw [hyM _ (by omega), hrows.2 av ha, List.getD_eq_getElem]
  have hMsz : pM + 2 + FinEnum.card α * FinEnum.card β ≤ f := hT.2.1
  have him : (MaxMinorFinder.bareissState M).pivotRows[av] * FinEnum.card β ≤
      FinEnum.card α * FinEnum.card β := Nat.mul_le_mul_right _ hi.le
  have hE1 : 1 ≤ stepAlloc (FinEnum.card β) b := by unfold stepAlloc NatMul.alloc; omega
  have hr := bareiss_pivotRows_length_le_card M
  have hrow : (av + 1) * (FinEnum.card β * stepAlloc (FinEnum.card β) b) ≤
      FinEnum.card β * (FinEnum.card β * stepAlloc (FinEnum.card β) b) := Nat.mul_le_mul_right _ (by omega)
  have hstep : (av + 1) * (FinEnum.card β * stepAlloc (FinEnum.card β) b) =
      av * (FinEnum.card β * stepAlloc (FinEnum.card β) b) + FinEnum.card β * stepAlloc (FinEnum.card β) b :=
    Nat.succ_mul _ _
  have hnE : FinEnum.card β ≤ FinEnum.card β * stepAlloc (FinEnum.card β) b := Nat.le_mul_of_pos_right _ hE1
  have hf₁ : Fits w (Mr (pS + 3) + av) := hfit.of_le (by omega)
  have hf₂ : Fits w ((MaxMinorFinder.bareissState M).pivotRows[av] * FinEnum.card β) := hfit.of_le (by omega)
  have hf₃ : Fits w (pM + 2 + (MaxMinorFinder.bareissState M).pivotRows[av] * FinEnum.card β) :=
    hfit.of_le (by omega)
  have hf₄ : Fits w (av + 1) := hfit.of_le (by omega)
  unfold rowBody
  wram_exec [hyprow, hav, hrd, hync, hysrc]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs jj = 0 := by subst hy₁; wram_simp
  have hI₁ : ProdInv w M pM f av (MaxMinorFinder.bareissState M).pivotRows[av] Fy
      (stepAlloc (FinEnum.card β) b) Mr x₀ (y₁.regs jj) y₁ := by
    rw [e₁]
    refine ⟨fun q hq hS => ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_⟩
    · have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hS'
      subst hy₁; wram_simp; exact hfz q hq hS
    · subst hy₁; wram_simp [hav]
    · subst hy₁; wram_simp
    · subst hy₁; wram_simp [hAc, hFy]; rw [denProd_zero, Nat.mul_one]; exact hyA
    · subst hy₁; wram_simp [hFy]; omega
    · subst hy₁; wram_simp [hFy]; omega
    · subst hy₁; wram_simp; exact hyM c hc
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := jj) (limit := nc) (N := FinEnum.card β)
    (T := stepTime (FinEnum.card β) b) (body := prodBody)
    (fun j y' => ProdInv w M pM f av (MaxMinorFinder.bareissState M).pivotRows[av] Fy
      (stepAlloc (FinEnum.card β) b) Mr x₀ j y')
    (fun y' hy' => (hy'.1 nc (by decide) (by decide)).trans hx₀nc)
    (fun y' hy' hj => prod_step hw hT hyF₀ hb ha hi hx₀beta hx₀one (hfit.of_le (by omega)) y' hy' hj)
    (by rw [e₁]; omega) hI₁
  rw [e₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hfz₂, ha₂, -, hA₂, hF₂lo, hF₂, hm₂⟩ := hI₂
  have hy₂one : y₂.regs one = 1 := (hfz₂ one (by decide) (by decide)).trans hx₀one
  wram_exec [ha₂, hy₂one]
  refine ⟨by unfold rowTime; omega, ⟨fun q hq hS => ?_, ?_, ?_, ?_, fun c hc => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, -⟩ := hS'
    wram_simp; exact hfz₂ q hq hS
  · wram_simp
    rw [bareissPivotDen_succ M ha]
    exact hA₂
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; exact hm₂ c hc

end Loops

/-! ### The program -/

/-- **The determinant of the Bareiss minor on the word RAM** (CV2). For `w ≥ 2`, a matrix `M : Matrix α β ℚ` at `pm`
(`FMatAt`) with entries of height at most `2 ^ b` and the final state `bareissState M` of the Bareiss finder at `pst`
(`BareissStateAt`, e.g. from `FinderW`), both below the frontier `f`, the radix in `beta` and `w / 2` in `half`, and
the largest address `f + alloc m n b` fitting a word (`m = card α`, `n = card β`), the program writes
`δ = MaxMinorFinder.bareiss.delta M` (`RatAt`) at the address in `res`, at or above `f`, within `time m n b`
instructions; all new cells lie in `[f, f + alloc m n b)`. Memory below `f`, the radix, `half`, `pm` and `pst` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 77) {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]
    {M : Matrix α β ℚ} {b f : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hM : FMatAt w x.mem (x.regs pm) M f)
    (hst : BareissStateAt w x.mem (x.regs pst) (MaxMinorFinder.bareissState M) f)
    (hb : ∀ i j, RatHeightLE b (M i j)) (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) b)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) b) ∧
      RatAt w y.mem (y.regs res) (MaxMinorFinder.bareiss.delta M) (y.regs frontier) ∧ f ≤ y.regs res ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (FinEnum.card α) (FinEnum.card β) b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pm = x.regs pm ∧ y.regs pst = x.regs pst := by
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  obtain ⟨pS, hpS⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  rw [hpM] at hM ⊢
  rw [hpS] at hst ⊢
  have hT : RatTableAt w x.mem pM (MaxMinorFinder.bareissTable M) f := (FMatAt.iff_ratTableAt M).1 hM
  have hcn : x.mem (pM + 1) = FinEnum.card β := hT.2.2.2.1
  have hpM1 : pM + 1 < f := hT.lt
  have hS6 : pS + 6 ≤ f := hst.1
  have hkk : x.mem (pS + 2) = (MaxMinorFinder.bareissState M).pivotRows.length := hst.2.2.2.1
  have hr := bareiss_pivotRows_length_le_card M
  have hE1 : 1 ≤ stepAlloc (FinEnum.card β) b := by unfold stepAlloc NatMul.alloc; omega
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have hf₁ : Fits w (pS + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (pS + 3) := hfit.of_le (by omega)
  have hf₃ : Fits w (pM + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (pM + 2) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  unfold program init
  wram_exec [hpS, hpM, hkk, hcn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have e : x₀.regs aa = 0 ∧ x₀.regs acc = f ∧ x₀.regs frontier = f + 1 + 1 ∧ x₀.regs one = 1 ∧
      x₀.regs kk = (MaxMinorFinder.bareissState M).pivotRows.length ∧ x₀.regs prow = x.mem (pS + 3) ∧
      x₀.regs nc = FinEnum.card β ∧ x₀.regs src = pM + 2 ∧ x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧
      x₀.regs pm = pM ∧ x₀.regs pst = pS := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hpS, hpM, hkk, hcn, hf, hbeta, hhalf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂⟩ := e
  have hm₀ : ∀ c < f, x₀.mem c = x.mem c := fun c hc => by subst hx₀; wram_simp
  have hA₀ : NatAt w x₀.mem f 1 (f + 1 + 1) := by
    refine ⟨⟨?_, fun k hk => ?_⟩, ?_⟩
    · subst hx₀; wram_simp; rw [ClearDenomsW.digitLen_one hw]
    · rw [ClearDenomsW.digitLen_one hw] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [digitsOf_one hw]
      subst hx₀; wram_simp; rfl
    · unfold blockEnd; rw [ClearDenomsW.digitLen_one hw]
  have hI₀ : RowInv w M f (stepAlloc (FinEnum.card β) b) x.mem x₀ (x₀.regs aa) x₀ := by
    rw [e₁]
    refine ⟨fun q _ _ => rfl, ?_, by rw [e₃]; omega, by rw [e₃]; omega, hm₀⟩
    rw [e₂, e₃, bareissPivotDen_zero]
    exact hA₀
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (index := aa) (limit := kk)
    (N := (MaxMinorFinder.bareissState M).pivotRows.length)
    (T := rowTime (FinEnum.card β) b) (body := rowBody)
    (fun a y' => RowInv w M f (stepAlloc (FinEnum.card β) b) x.mem x₀ a y')
    (fun y' hy' => (hy'.1 kk (by decide) (by decide)).trans e₅)
    (fun y' hy' ha => row_step hw hT hst hb e₆ e₇ e₈ e₉ e₄ (hfit.of_le (by omega)) y' hy' ha)
    (by rw [e₁]; omega) hI₀
  rw [e₁, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨hfz₁, hA₁, hF₁lo, hF₁, hm₁⟩ := hI₁
  obtain ⟨F₁, hF₁e⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨Ac, hAc⟩ : ∃ a, y₁.regs acc = a := ⟨_, rfl⟩
  rw [hF₁e] at hA₁ hF₁lo hF₁
  rw [hAc] at hA₁
  have k₁ : y₁.regs one = 1 ∧ y₁.regs pst = pS ∧ y₁.regs pm = pM ∧ y₁.regs beta = radix w ∧
      y₁.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hfz₁ _ (by decide) (by decide)]
    · exact e₄
    · exact e₁₂
    · exact e₁₁
    · exact e₉
    · exact e₁₀
  obtain ⟨k₁one, k₁st, k₁m, k₁β, k₁h⟩ := k₁
  have hrF : (MaxMinorFinder.bareissState M).pivotRows.length * (FinEnum.card β * stepAlloc (FinEnum.card β) b) ≤
      FinEnum.card β * (FinEnum.card β * stepAlloc (FinEnum.card β) b) := Nat.mul_le_mul_right _ hr
  have hrT : (MaxMinorFinder.bareissState M).pivotRows.length * (rowTime (FinEnum.card β) b + 2) ≤
      FinEnum.card β * (rowTime (FinEnum.card β) b + 2) := Nat.mul_le_mul_right _ hr
  -- the pivot determinant
  have hdet := hst.2.2.1
  obtain ⟨Z, hZ⟩ : ∃ z, x.mem (pS + 1) = z := ⟨_, rfl⟩
  rw [hZ] at hdet
  have hZy : y₁.mem (pS + 1) = Z := by rw [hm₁ _ (by omega), hZ]
  have hf₇ : Fits w (pS + 1) := hfit.of_le (by omega)
  -- sizes
  have hlz : Nat.log 2 (MaxMinorFinder.bareissState M).pivotDet.natAbs + 1 ≤
      bareissBits (FinEnum.card α) (FinEnum.card β) b := log_pivotDet_add_one_le M hb
  have hdle : bareissPivotDen M (MaxMinorFinder.bareissState M).pivotRows.length ≤
      2 ^ (FinEnum.card β * (FinEnum.card β * b)) :=
    (bareissPivotDen_le M hb _ le_rfl).trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hr))
  have hld : Nat.log 2 (bareissPivotDen M (MaxMinorFinder.bareissState M).pivotRows.length) + 1 ≤
      FinEnum.card β * (FinEnum.card β * b) + 1 := iqs_log_add_one_le_of_le_two_pow hdle
  have hdz := digitLen_le_log hw (MaxMinorFinder.bareissState M).pivotDet.natAbs
  have hdd := digitLen_le_log hw (bareissPivotDen M (MaxMinorFinder.bareissState M).pivotRows.length)
  have hn₁ : Nat.log 2 (MaxMinorFinder.bareissState M).pivotDet.natAbs + 1 +
      (Nat.log 2 (bareissPivotDen M (MaxMinorFinder.bareissState M).pivotRows.length) + 1) ≤
      deltaMakeBits (FinEnum.card α) (FinEnum.card β) b := by
    unfold deltaMakeBits; omega
  have hl₁ : digitLen w (MaxMinorFinder.bareissState M).pivotDet.natAbs +
      digitLen w (bareissPivotDen M (MaxMinorFinder.bareissState M).pivotRows.length) ≤
      deltaMakeBits (FinEnum.card α) (FinEnum.card β) b := by
    unfold deltaMakeBits; omega
  have hTmk := RatMake.time_mono hn₁ hl₁
  have hAmk := RatMake.alloc_mono hn₁ hl₁
  unfold finish
  wram_exec [k₁st, k₁one, hZy]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (RatMake.exec hw (x₂.comap (natBank (k := 57) (n := 77) (by norm_num)))
    (z := (MaxMinorFinder.bareissState M).pivotDet)
    (d := bareissPivotDen M (MaxMinorFinder.bareissState M).pivotRows.length) (f := F₁)
    (by show x₂.regs mkBeta = radix w; subst hx₂; wram_simp [k₁β])
    (by show x₂.regs mkHalf = w / 2; subst hx₂; wram_simp [k₁h])
    (by show x₂.regs mkFrontier = F₁; subst hx₂; wram_simp [hF₁e])
    (by show IntAt w x₂.mem (x₂.regs mkPa) _ F₁; rw [em₂]; subst hx₂; wram_simp
        exact (hdet.mono_mem fun c hc => hm₁ c hc).mono (by omega))
    (by show NatAt w x₂.mem (x₂.regs mkPb) _ F₁; rw [em₂]; subst hx₂; wram_simp [hAc]; exact hA₁)
    (bareissPivotDen_pos M _)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hR₂, -, -, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs mkRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs mkFrontier = F := ⟨_, rfl⟩
  have hR₂' : RatAt w y₂.mem F₁ ((MaxMinorFinder.bareissState M).pivotDet /
      (bareissPivotDen M (MaxMinorFinder.bareissState M).pivotRows.length : ℚ)) F₂ := hF₂ ▸ hR₂
  have hF₁F₂ : F₁ < F₂ := by have := hR₂'.1; omega
  have hhi₂' := hF₂ ▸ hhi₂
  have g : ∀ q : Fin 77, 57 ≤ q.val → q ≠ addr → q ≠ detp → y₂.regs q = y₁.regs q := by
    intro q hq b₁ b₂
    obtain ⟨-, -, -, -, c₁, c₂, c₃, c₄, c₅⟩ := bank_ne hq
    rw [hout₂ q (natBank_ne _ (by omega))]; subst hx₂; wram_simp
  have hmem : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hmem₂ a (by omega), em₂, hm₁ a ha]
  wram_exec [hr₂, hF₂]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmem a ha, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [bareiss_delta_eq M]
    exact hR₂'
  · wram_simp; rw [g beta (by decide) (by decide) (by decide), k₁β]
  · wram_simp; rw [g half (by decide) (by decide) (by decide), k₁h]
  · wram_simp; rw [g pm (by decide) (by decide) (by decide), k₁m]
  · wram_simp; rw [g pst (by decide) (by decide) (by decide), k₁st]

/-- **The determinant on renamed registers.** `DeltaW.exec` for the program run on the registers chosen by an
injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 77 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] {M : Matrix α β ℚ} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hM : FMatAt w x.mem (x.regs (g pm)) M f)
    (hst : BareissStateAt w x.mem (x.regs (g pst)) (MaxMinorFinder.bareissState M) f)
    (hb : ∀ i j, RatHeightLE b (M i j)) (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (FinEnum.card α) (FinEnum.card β) b) ∧
      RatAt w y.mem (y.regs (g res)) (MaxMinorFinder.bareiss.delta M) (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (FinEnum.card α) (FinEnum.card β) b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pm) = x.regs (g pm) ∧ y.regs (g pst) = x.regs (g pst) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hM hst hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end DeltaW

end ShortestVectorLIP.WordRAM.IqsW
