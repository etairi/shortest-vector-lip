import ShortestVectorLIP.WordRAM.IQS.Data
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsBase

/-!
# [IQS18] on the word RAM: the Bareiss maximal-minor finder

The algorithms of the shrunk-subspace oracle `Algorithm.iqsShrunkSubspaceOracle` (the construction of [IQS18]
Thm. 1.5, which replaces the cited result [FSG23] behind Lemma 7 of the paper) read ranks and nonsingular maximal minors
off one primitive, the Bareiss finder `MaxMinorFinder.bareiss` (`ShrunkSubspace/IQS/BareissFinder.lean`): the table of
a matrix `M : Matrix α β ℚ` through the enumerations of `α` and `β` (`bareissTable`), cslib-frontier's `clearDenoms`,
and fraction-free Bareiss–Jordan elimination over all `card β` columns (`bareissState M`). This module runs the finder
on the word RAM. It proves no numbered lemma of the paper.

## The program (`FinderW`, 120 registers)

The input matrix is stored as `FMatAt M`, which is the rational table `RatTableAt (bareissTable M)` (the same cells,
`FMatAt.iff_ratTableAt`). The program runs `ClearDenomsW` (`WordRAM/LinAlg/RatSolve.lean`) and then
`BareissElimColsW` (`WordRAM/LinAlg/Bareiss.lean`) with `colLimit = card β`, both in the bank `0, …, 110`; the final
state is `bareissState M` (`MaxMinorFinder.bareissState_eq`). It reads the number of pivots from the state, which is
the rank `MaxMinorFinder.bareiss.rk M` (`MaxMinorFinder.bareiss_rk`). The state also holds the minor of the finder:
its cells `2, 3, 4` represent `bareissMinor M` (`MinorAt.of_bareissStateAt`, without copying).

## Costs

For `m = card α`, `n = card β` and entries of height at most `2 ^ b` (`RatHeightLE b`), the bit length of every number
of the elimination is at most `bareissBits m n b` (`log_bareissEntryBound_add_one_le`), so the program runs within

* `time m n b = ClearDenomsW.time m n b + BareissElimColsW.time m n n (bareissBits m n b) + 20` instructions and
* `alloc m n b = ClearDenomsW.alloc m n b + BareissElimColsW.alloc m n n (bareissBits m n b)` cells,

both monotone (`time_mono`, `alloc_mono`), with the closed forms `time m n b ≤ 36000 (m + 1) (n + 1)⁶ (b + 1)²` and
`alloc m n b ≤ 1300 (m + 1) (n + 1)⁶ (b + 1)²` (`time_le`, `alloc_le`).

## Main results

* `FinderW.exec`, `FinderW.exec_rename`: the final state of the Bareiss finder and the rank.
* `FinderW.rk_eq`: the number of pivots is `MaxMinorFinder.bareiss.rk M`.
* `FinderW.time_mono`, `FinderW.alloc_mono`, `FinderW.time_le`, `FinderW.alloc_le`, `FinderW.bits_mono`,
  `FinderW.bits_succ_le`.
* Size conversions shared by the finder kernel: `iqs_ratDigits_le_ratBits`, `ratHeightLE_of_ratBits_le`,
  `ratBits_le_of_ratHeightLE`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### Sizes: bits, digits and heights -/

/-- **Digits from bits**: `ratDigits w q ≤ ratBits q`. -/
theorem iqs_ratDigits_le_ratBits {w : ℕ} (hw : 2 ≤ w) (q : ℚ) : ratDigits w q ≤ ratBits q := by
  unfold ratDigits ratBits
  have := digitLen_le_log hw q.num.natAbs
  have := digitLen_le_log hw q.den
  omega

/-- **Heights from bits**: a rational of at most `β` bits has height at most `2 ^ β` (`RatHeightLE`). -/
theorem ratHeightLE_of_ratBits_le {q : ℚ} {β : ℕ} (h : ratBits q ≤ β) : RatHeightLE β q := by
  unfold ratBits at h
  have h₁ := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) q.num.natAbs
  have h₂ := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) q.den
  exact ⟨h₁.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)),
    h₂.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

/-- **Bits from heights**: a rational of height at most `2 ^ b` has at most `2 b + 2` bits. -/
theorem ratBits_le_of_ratHeightLE {q : ℚ} {b : ℕ} (h : RatHeightLE b q) : ratBits q ≤ 2 * b + 2 := by
  unfold ratBits
  have h₁ : Nat.log 2 q.num.natAbs ≤ b :=
    (Nat.log_mono_right h.1).trans (by rw [Nat.log_pow (by norm_num)])
  have h₂ : Nat.log 2 q.den ≤ b := (Nat.log_mono_right h.2).trans (by rw [Nat.log_pow (by norm_num)])
  omega

namespace FinderW

/-! ### Registers and program -/

/-- The rational table of `ClearDenomsW` (bank register `ClearDenomsW.pm`). -/
abbrev cdPm : Fin 120 := 36
/-- The radix of `ClearDenomsW` (bank register `ClearDenomsW.beta`). -/
abbrev cdBeta : Fin 120 := 37
/-- The half width of `ClearDenomsW` (bank register `ClearDenomsW.half`). -/
abbrev cdHalf : Fin 120 := 38
/-- The frontier of `ClearDenomsW` (bank register `ClearDenomsW.frontier`). -/
abbrev cdFrontier : Fin 120 := 39
/-- The result of `ClearDenomsW` (bank register `ClearDenomsW.res`). -/
abbrev cdRes : Fin 120 := 40
/-- The integer table of `BareissElimColsW` (bank register `BareissElimColsW.ptab`). -/
abbrev bePtab : Fin 120 := 95
/-- The number of columns to eliminate (bank register `BareissElimColsW.lim`). -/
abbrev beLim : Fin 120 := 96
/-- The radix of `BareissElimColsW` (bank register `BareissElimColsW.beta`). -/
abbrev beBeta : Fin 120 := 97
/-- The half width of `BareissElimColsW` (bank register `BareissElimColsW.half`). -/
abbrev beHalf : Fin 120 := 98
/-- The frontier of `BareissElimColsW` (bank register `BareissElimColsW.frontier`). -/
abbrev beFrontier : Fin 120 := 99
/-- The final state of `BareissElimColsW` (bank register `BareissElimColsW.res`). -/
abbrev beRes : Fin 120 := 100
/-- Input: the address of the matrix `M` (`FMatAt`; preserved). -/
abbrev pm : Fin 120 := 111
/-- The radix (preserved). -/
abbrev beta : Fin 120 := 112
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 120 := 113
/-- The frontier. -/
abbrev frontier : Fin 120 := 114
/-- Output: the address of the final state `bareissState M` (`BareissStateAt`). -/
abbrev res : Fin 120 := 115
/-- Output: the number of pivots, the rank `MaxMinorFinder.bareiss.rk M`. -/
abbrev rk : Fin 120 := 116
/-- The address of the cleared integer table. -/
abbrev tint : Fin 120 := 117
/-- The number of columns `card β`. -/
abbrev ncols : Fin 120 := 118
/-- Address scratch. -/
abbrev addr : Fin 120 := 119

/-- **The Bareiss finder on the word RAM**: `ClearDenomsW` on the table of `M`, `BareissElimColsW` over its
`card β` columns, both in the bank `0, …, 110`, and the number of pivots read from the final state. -/
def program : Code .standard 120 := ram[
  cdPm ← pm; cdBeta ← beta; cdHalf ← half; cdFrontier ← frontier;
  ⟪ClearDenomsW.program.rename (natBank (by norm_num))⟫;
  tint ← cdRes; frontier ← cdFrontier;
  addr ← #1; addr ← pm + addr; ncols ← *addr;
  bePtab ← tint; beLim ← ncols; beBeta ← beta; beHalf ← half; beFrontier ← frontier;
  ⟪BareissElimColsW.program.rename (natBank (by norm_num))⟫;
  res ← beRes; frontier ← beFrontier;
  addr ← #2; addr ← res + addr; rk ← *addr ]

/-! ### Costs -/

/-- The instruction bound, for an `m × n` matrix with entries of height at most `2 ^ b`. -/
def time (m n b : ℕ) : ℕ :=
  ClearDenomsW.time m n b + BareissElimColsW.time m n n (bareissBits m n b) + 20

/-- The cells allocated at the frontier. -/
def alloc (m n b : ℕ) : ℕ :=
  ClearDenomsW.alloc m n b + BareissElimColsW.alloc m n n (bareissBits m n b)

/-- `bareissBits` is monotone in all three arguments. -/
theorem bits_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    bareissBits m n b ≤ bareissBits m' n' b' := by
  unfold bareissBits
  have h1 : min m n ≤ min m' n' := min_le_min hm hn
  gcongr

/-- `bareissBits m n b + 1 ≤ 7 (n + 1)² (b + 1)`. -/
theorem bits_succ_le (m n b : ℕ) : bareissBits m n b + 1 ≤ 7 * (n + 1) ^ 2 * (b + 1) := by
  unfold bareissBits
  have h1 : min m n ≤ n := min_le_right m n
  have h2 : (min m n + 1) * (min m n + (n + 1) * b + 3) ≤ (n + 1) * (n + (n + 1) * b + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

private theorem clearTime_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    ClearDenomsW.time m n b ≤ ClearDenomsW.time m' n' b' := by
  unfold ClearDenomsW.time ClearDenomsW.prodTime ClearDenomsW.entryTime ClearDenomsW.size
  gcongr

private theorem clearAlloc_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    ClearDenomsW.alloc m n b ≤ ClearDenomsW.alloc m' n' b' := by
  unfold ClearDenomsW.alloc ClearDenomsW.rowAlloc ClearDenomsW.prodAlloc ClearDenomsW.entryAlloc
    ClearDenomsW.size
  gcongr

private theorem elimTime_mono {m m' n n' c c' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hc : c ≤ c')
    (hK : K ≤ K') : BareissElimColsW.time m n c K ≤ BareissElimColsW.time m' n' c' K' := by
  unfold BareissElimColsW.time BareissStepW.time BareissEntry.time
  gcongr

private theorem elimAlloc_mono {m m' n n' c c' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hc : c ≤ c')
    (hK : K ≤ K') : BareissElimColsW.alloc m n c K ≤ BareissElimColsW.alloc m' n' c' K' := by
  unfold BareissElimColsW.alloc BareissStepW.alloc BareissEntry.alloc
  gcongr

/-- `time` is monotone. -/
theorem time_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    time m n b ≤ time m' n' b' := by
  unfold time
  have h1 := clearTime_mono hm hn hb
  have h2 := elimTime_mono hm hn hn (bits_mono hm hn hb)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    alloc m n b ≤ alloc m' n' b' := by
  unfold alloc
  have h1 := clearAlloc_mono hm hn hb
  have h2 := elimAlloc_mono hm hn hn (bits_mono hm hn hb)
  omega

/-- The cost of clearing the denominators: `ClearDenomsW.time m n b ≤ 837 (m + 1) (n + 1)³ (b + 1)²`. -/
theorem clearTime_le (m n b : ℕ) :
    ClearDenomsW.time m n b ≤ 837 * (m + 1) * (n + 1) ^ 3 * (b + 1) ^ 2 := by
  unfold ClearDenomsW.time ClearDenomsW.prodTime ClearDenomsW.entryTime ClearDenomsW.size
  set X := (n + 1) ^ 2 * (b + 1) ^ 2 with hX
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hL : ((n + 1) * b + 1 + 1) ^ 2 ≤ 4 * X := by
    have : (n + 1) * b + 1 + 1 ≤ 2 * ((n + 1) * (b + 1)) := by nlinarith
    calc ((n + 1) * b + 1 + 1) ^ 2 ≤ (2 * ((n + 1) * (b + 1))) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 4 * X := by rw [hX]; ring
  have h1 : 40 * ((n + 1) * b + 1 + 1) ^ 2 + 160 * ((n + 1) * b + 1 + 1) ^ 2 + 4 ≤ 804 * X := by omega
  have h2 : n * (40 * ((n + 1) * b + 1 + 1) ^ 2 + 160 * ((n + 1) * b + 1 + 1) ^ 2 + 4) + 17 ≤
      821 * ((n + 1) * X) := by nlinarith
  have h3 : m * (n * (40 * ((n + 1) * b + 1 + 1) ^ 2 + 160 * ((n + 1) * b + 1 + 1) ^ 2 + 4) + 17) + 16 ≤
      837 * ((m + 1) * ((n + 1) * X)) := by
    have h4 : 1 ≤ (n + 1) * X := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  calc _ ≤ 837 * ((m + 1) * ((n + 1) * X)) := h3
    _ = 837 * (m + 1) * (n + 1) ^ 3 * (b + 1) ^ 2 := by rw [hX]; ring

/-- The cost of the elimination: `BareissElimColsW.time m n n (bareissBits m n b) ≤
34600 (m + 1) (n + 1)⁶ (b + 1)²`. -/
theorem elimTime_le (m n b : ℕ) :
    BareissElimColsW.time m n n (bareissBits m n b) ≤ 34600 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := by
  unfold BareissElimColsW.time BareissStepW.time BareissEntry.time
  set K := bareissBits m n b
  set Y := (n + 1) ^ 4 * (b + 1) ^ 2 with hY
  have hY1 : 1 ≤ Y := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hK : (K + 1) ^ 2 ≤ 49 * Y := by
    calc (K + 1) ^ 2 ≤ (7 * (n + 1) ^ 2 * (b + 1)) ^ 2 := Nat.pow_le_pow_left (bits_succ_le m n b) 2
      _ = 49 * Y := by rw [hY]; ring
  have h1 : 700 * (K + 1) ^ 2 + 22 ≤ 34322 * Y := by omega
  have h2 : m * n * (700 * (K + 1) ^ 2 + 22) + 50 * m + 100 ≤ 34472 * ((m + 1) * ((n + 1) * Y)) := by
    have h3 : m * n * (700 * (K + 1) ^ 2 + 22) ≤ (m + 1) * (n + 1) * (34322 * Y) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h1
    have h4 : 1 ≤ (n + 1) * Y := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have h5 : n * (m * n * (700 * (K + 1) ^ 2 + 22) + 50 * m + 100 + 10) + 4 * m + 40 ≤
      34600 * ((m + 1) * ((n + 1) * ((n + 1) * Y))) := by
    have hZ : (m + 1) * ((n + 1) * ((n + 1) * Y)) = (n + 1) * ((m + 1) * ((n + 1) * Y)) := by ring
    rw [hZ]
    obtain ⟨Z, hZd⟩ : ∃ Z, (m + 1) * ((n + 1) * Y) = Z := ⟨_, rfl⟩
    rw [hZd] at h2 ⊢
    have hmZ : m + 1 ≤ Z := by
      rw [← hZd]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have h6 : n * (m * n * (700 * (K + 1) ^ 2 + 22) + 50 * m + 100 + 10) ≤
        (n + 1) * (34472 * Z + 10) := Nat.mul_le_mul (by omega) (by omega)
    have hA : n + 1 ≤ (n + 1) * Z := Nat.le_mul_of_pos_right _ (by omega)
    have hB : m + 1 ≤ (n + 1) * Z := le_trans hmZ (Nat.le_mul_of_pos_left _ (by omega))
    have e : (n + 1) * (34472 * Z + 10) = 34472 * ((n + 1) * Z) + 10 * (n + 1) := by ring
    omega
  calc _ ≤ 34600 * ((m + 1) * ((n + 1) * ((n + 1) * Y))) := h5
    _ = 34600 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := by rw [hY]; ring

/-- **Closed form of `time`.** `FinderW.time m n b ≤ 36000 (m + 1) (n + 1)⁶ (b + 1)²`. -/
theorem time_le (m n b : ℕ) : time m n b ≤ 36000 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := by
  unfold time
  have h1 := clearTime_le m n b
  have h2 := elimTime_le m n b
  have h3 : (m + 1) * (n + 1) ^ 3 * (b + 1) ^ 2 ≤ (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := by
    gcongr
    omega
  have h4 : 1 ≤ (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith

/-- The cells of clearing the denominators: `ClearDenomsW.alloc m n b ≤ 38 (m + 1) (n + 1)³ (b + 1)²`. -/
theorem clearAlloc_le (m n b : ℕ) :
    ClearDenomsW.alloc m n b ≤ 38 * (m + 1) * (n + 1) ^ 3 * (b + 1) ^ 2 := by
  unfold ClearDenomsW.alloc ClearDenomsW.rowAlloc ClearDenomsW.prodAlloc ClearDenomsW.entryAlloc
    ClearDenomsW.size
  set X := (n + 1) ^ 2 * (b + 1) ^ 2 with hX
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hnb : (n + 1) * b + 1 + 2 ≤ 3 * ((n + 1) * (b + 1)) := by nlinarith
  have hnbX : (n + 1) * (b + 1) ≤ X := by
    rw [hX]
    have : 1 ≤ (n + 1) * (b + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have hL : ((n + 1) * b + 1 + 2) ^ 2 ≤ 9 * X := by
    calc ((n + 1) * b + 1 + 2) ^ 2 ≤ (3 * ((n + 1) * (b + 1))) ^ 2 := Nat.pow_le_pow_left hnb 2
      _ = 9 * X := by rw [hX]; ring
  have h1 : 2 * ((n + 1) * b + 1) + 1 + 3 * ((n + 1) * b + 1 + 2) ^ 2 ≤ 33 * X := by omega
  have h2 : n * (2 * ((n + 1) * b + 1) + 1 + 3 * ((n + 1) * b + 1 + 2) ^ 2) + 2 ≤ 35 * ((n + 1) * X) := by
    nlinarith
  have h3 : m * n + 2 + m * (n * (2 * ((n + 1) * b + 1) + 1 + 3 * ((n + 1) * b + 1 + 2) ^ 2) + 2) ≤
      38 * ((m + 1) * ((n + 1) * X)) := by
    have h4 : 1 ≤ (n + 1) * X := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : n ≤ (n + 1) * X := by nlinarith
    nlinarith
  calc _ ≤ 38 * ((m + 1) * ((n + 1) * X)) := h3
    _ = 38 * (m + 1) * (n + 1) ^ 3 * (b + 1) ^ 2 := by rw [hX]; ring

/-- The cells of the elimination: `BareissElimColsW.alloc m n n (bareissBits m n b) ≤
1250 (m + 1) (n + 1)⁶ (b + 1)²`. -/
theorem elimAlloc_le (m n b : ℕ) :
    BareissElimColsW.alloc m n n (bareissBits m n b) ≤ 1250 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := by
  unfold BareissElimColsW.alloc BareissStepW.alloc BareissEntry.alloc
  set K := bareissBits m n b
  set Y := (n + 1) ^ 4 * (b + 1) ^ 2 with hY
  have hY1 : 1 ≤ Y := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hK : (K + 1) ^ 2 ≤ 49 * Y := by
    calc (K + 1) ^ 2 ≤ (7 * (n + 1) ^ 2 * (b + 1)) ^ 2 := Nat.pow_le_pow_left (bits_succ_le m n b) 2
      _ = 49 * Y := by rw [hY]; ring
  have h1 : 25 * (K + 1) ^ 2 + 1 ≤ 1226 * Y := by omega
  have h2 : m * n * (25 * (K + 1) ^ 2 + 1) + 3 * m + 10 ≤ 1239 * ((m + 1) * ((n + 1) * Y)) := by
    have h3 : m * n * (25 * (K + 1) ^ 2 + 1) ≤ (m + 1) * (n + 1) * (1226 * Y) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h1
    have h4 : 1 ≤ (n + 1) * Y := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have h5 : n * (m * n * (25 * (K + 1) ^ 2 + 1) + 3 * m + 10) + m + 9 ≤
      1250 * ((m + 1) * ((n + 1) * ((n + 1) * Y))) := by
    have hZ : (m + 1) * ((n + 1) * ((n + 1) * Y)) = (n + 1) * ((m + 1) * ((n + 1) * Y)) := by ring
    rw [hZ]
    obtain ⟨Z, hZd⟩ : ∃ Z, (m + 1) * ((n + 1) * Y) = Z := ⟨_, rfl⟩
    rw [hZd] at h2 ⊢
    have hmZ : m + 1 ≤ Z := by
      rw [← hZd]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have h6 : n * (m * n * (25 * (K + 1) ^ 2 + 1) + 3 * m + 10) ≤ (n + 1) * (1239 * Z) :=
      Nat.mul_le_mul (by omega) h2
    have hA : n + 1 ≤ (n + 1) * Z := Nat.le_mul_of_pos_right _ (by omega)
    have hB : m + 1 ≤ (n + 1) * Z := le_trans hmZ (Nat.le_mul_of_pos_left _ (by omega))
    have e : (n + 1) * (1239 * Z) = 1239 * ((n + 1) * Z) := by ring
    omega
  calc _ ≤ 1250 * ((m + 1) * ((n + 1) * ((n + 1) * Y))) := h5
    _ = 1250 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := by rw [hY]; ring

/-- **Closed form of `alloc`.** `FinderW.alloc m n b ≤ 1300 (m + 1) (n + 1)⁶ (b + 1)²`. -/
theorem alloc_le (m n b : ℕ) : alloc m n b ≤ 1300 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := by
  unfold alloc
  have h1 := clearAlloc_le m n b
  have h2 := elimAlloc_le m n b
  have h3 : (m + 1) * (n + 1) ^ 3 * (b + 1) ^ 2 ≤ (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := by
    gcongr
    omega
  nlinarith

/-! ### The program -/

/-- The number of pivots of the final state is the rank read off the Bareiss finder. -/
theorem rk_eq {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] (M : Matrix α β ℚ) :
    (MaxMinorFinder.bareissState M).pivotRows.length = MaxMinorFinder.bareiss.rk M :=
  (MaxMinorFinder.bareiss_rk M).symm

/-- **The Bareiss finder on the word RAM.** For `w ≥ 2`, a matrix `M : Matrix α β ℚ` over enumerated types at `pm`
(`FMatAt`) below the frontier `f`, with entries of height at most `2 ^ b` (`RatHeightLE b`), the radix in `beta` and
`w / 2` in `half`, and the largest address `f + alloc m n b` fitting a word (`m = card α`, `n = card β`), the program
leaves in `res` a pointer to the final state `bareissState M` of the Bareiss finder (`BareissStateAt`; its cells
`2, 3, 4` are the minor `bareissMinor M`, `MinorAt.of_bareissStateAt`) and in `rk` its number of pivots, the rank
`MaxMinorFinder.bareiss.rk M` (`rk_eq`), within `time m n b` instructions; all new cells lie in
`[f, f + alloc m n b)`. Memory below `f`, the radix, `half` and `pm` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 120) {α β : Type} [FinEnum α] [FinEnum β] {M : Matrix α β ℚ}
    {b f : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : FMatAt w x.mem (x.regs pm) M f) (hb : ∀ i j, RatHeightLE b (M i j))
    (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) b)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) b) ∧
      BareissStateAt w y.mem (y.regs res) (MaxMinorFinder.bareissState M) (y.regs frontier) ∧
      y.regs rk = (MaxMinorFinder.bareissState M).pivotRows.length ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (FinEnum.card α) (FinEnum.card β) b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pm = x.regs pm := by
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  rw [hpM] at hM ⊢
  have hTab : RatTableAt w x.mem pM (MaxMinorFinder.bareissTable M) f := (FMatAt.iff_ratTableAt M).1 hM
  have hcn : x.mem (pM + 1) = FinEnum.card β := hTab.2.2.2.1
  have hpM1 : pM + 1 < f := hTab.lt
  -- the mathematics: heights of the table, of the cleared table, and of the elimination
  have hbT : ∀ i < (MaxMinorFinder.bareissTable M).numRows, ∀ j < (MaxMinorFinder.bareissTable M).numCols,
      ((MaxMinorFinder.bareissTable M).entry i j).num.natAbs ≤ 2 ^ b ∧
        ((MaxMinorFinder.bareissTable M).entry i j).den ≤ 2 ^ b := by
    intro i hi j hj
    rw [MaxMinorFinder.bareissTable_entry M hi hj]
    exact hb _ _
  have hB : ∀ i : Fin (clearDenoms (MaxMinorFinder.bareissTable M)).numRows,
      ∀ j : Fin (clearDenoms (MaxMinorFinder.bareissTable M)).numCols,
      |(clearDenoms (MaxMinorFinder.bareissTable M)).toMatrix i j| ≤
        ((2 ^ ((FinEnum.card β + 1) * b) : ℕ) : ℤ) :=
    clearDenoms_abs_le _ fun i j => by rw [RatTable.toMatrix_apply]; exact hbT i i.2 j j.2
  obtain ⟨K₀, hK₀⟩ : ∃ K, Nat.log 2 (stageEntryBound (FinEnum.card α) (FinEnum.card β)
      (2 ^ ((FinEnum.card β + 1) * b))) + 1 = K := ⟨_, rfl⟩
  have hK₀le : K₀ ≤ bareissBits (FinEnum.card α) (FinEnum.card β) b := by
    rw [← hK₀]; exact log_bareissEntryBound_add_one_le _ _ _
  have eK : Nat.log 2 (stageEntryBound (clearDenoms (MaxMinorFinder.bareissTable M)).numRows
      (clearDenoms (MaxMinorFinder.bareissTable M)).numCols (2 ^ ((FinEnum.card β + 1) * b))) + 1 = K₀ := hK₀
  -- the costs, in the dimensions of the matrix
  have eT₁ : ClearDenomsW.time (MaxMinorFinder.bareissTable M).numRows (MaxMinorFinder.bareissTable M).numCols b =
      ClearDenomsW.time (FinEnum.card α) (FinEnum.card β) b := rfl
  have eA₁ : ClearDenomsW.alloc (MaxMinorFinder.bareissTable M).numRows (MaxMinorFinder.bareissTable M).numCols b =
      ClearDenomsW.alloc (FinEnum.card α) (FinEnum.card β) b := rfl
  have eT₂ : BareissElimColsW.time (clearDenoms (MaxMinorFinder.bareissTable M)).numRows
      (clearDenoms (MaxMinorFinder.bareissTable M)).numCols (FinEnum.card β) K₀ =
      BareissElimColsW.time (FinEnum.card α) (FinEnum.card β) (FinEnum.card β) K₀ := rfl
  have eA₂ : BareissElimColsW.alloc (clearDenoms (MaxMinorFinder.bareissTable M)).numRows
      (clearDenoms (MaxMinorFinder.bareissTable M)).numCols (FinEnum.card β) K₀ =
      BareissElimColsW.alloc (FinEnum.card α) (FinEnum.card β) (FinEnum.card β) K₀ := rfl
  have hT₂ : BareissElimColsW.time (FinEnum.card α) (FinEnum.card β) (FinEnum.card β) K₀ ≤
      BareissElimColsW.time (FinEnum.card α) (FinEnum.card β) (FinEnum.card β)
        (bareissBits (FinEnum.card α) (FinEnum.card β) b) := elimTime_mono le_rfl le_rfl le_rfl hK₀le
  have hA₂ : BareissElimColsW.alloc (FinEnum.card α) (FinEnum.card β) (FinEnum.card β) K₀ ≤
      BareissElimColsW.alloc (FinEnum.card α) (FinEnum.card β) (FinEnum.card β)
        (bareissBits (FinEnum.card α) (FinEnum.card β) b) := elimAlloc_mono le_rfl le_rfl le_rfl hK₀le
  unfold alloc at hfit ⊢
  unfold time
  unfold program
  -- clearing the denominators
  wram_exec [hpM, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (ClearDenomsW.exec hw (x₁.comap (natBank (k := 58) (n := 120) (by norm_num)))
    (M := MaxMinorFinder.bareissTable M) (b := b) (f := f)
    (by show x₁.regs cdBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs cdHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs cdFrontier = f; subst hx₁; wram_simp [hf])
    (by show RatTableAt w x₁.mem (x₁.regs cdPm) _ f; rw [em₁]; subst hx₁; wram_simp [hpM]
        exact hTab)
    hbT (hfit.of_le (by rw [eA₁]; omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hT₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs cdRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs cdFrontier = F := ⟨_, rfl⟩
  have hT₁' : IntTableAt w y₁.mem f (clearDenoms (MaxMinorFinder.bareissTable M)) F₁ := hF₁ ▸ hT₁
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + ClearDenomsW.alloc (FinEnum.card α) (FinEnum.card β) b := by
    have := hF₁ ▸ hhi₁; rw [eA₁] at this; exact this
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 120, 58 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁β : y₁.regs beta = radix w := by rw [g₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have k₁h : y₁.regs half = w / 2 := by rw [g₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have k₁m : y₁.regs pm = pM := by rw [g₁ pm (by decide)]; subst hx₁; wram_simp [hpM]
  have k₁c : y₁.mem (pM + 1) = FinEnum.card β := by rw [hm₁ _ hpM1, hcn]
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfA : Fits w (pM + 1) := hfit.of_le (by omega)
  -- the elimination
  wram_exec [hr₁, hF₁, k₁β, k₁h, k₁m, k₁c]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (BareissElimColsW.exec hw (x₂.comap (natBank (k := 111) (n := 120) (by norm_num)))
    (T := clearDenoms (MaxMinorFinder.bareissTable M)) (colLimit := FinEnum.card β)
    (B := 2 ^ ((FinEnum.card β + 1) * b)) (f := F₁) (le_refl _) hB
    (by show x₂.regs beBeta = radix w; subst hx₂; wram_simp [k₁β])
    (by show x₂.regs beHalf = w / 2; subst hx₂; wram_simp [k₁h])
    (by show x₂.regs beFrontier = F₁; subst hx₂; wram_simp [hF₁])
    (by show x₂.regs beLim = FinEnum.card β; subst hx₂; wram_simp [k₁m, k₁c])
    (by show IntTableAt w x₂.mem (x₂.regs bePtab) _ F₁; rw [em₂]; subst hx₂; wram_simp [hr₁]
        exact hT₁')
    (by rw [eK, eA₂]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hst₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ q, y₂.regs beRes = q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs beFrontier = F := ⟨_, rfl⟩
  have hst₂' : BareissStateAt w y₂.mem Q₂ (MaxMinorFinder.bareissState M) F₂ := by
    rw [MaxMinorFinder.bareissState_eq]; exact hQ₂ ▸ hF₂ ▸ hst₂
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + BareissElimColsW.alloc (FinEnum.card α) (FinEnum.card β) (FinEnum.card β) K₀ := by
    have := hF₂ ▸ hhi₂; rw [eK, eA₂] at this; exact this
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 120, 111 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂β : y₂.regs beta = radix w := by rw [g₂ beta (by decide)]; subst hx₂; wram_simp [k₁β]
  have k₂h : y₂.regs half = w / 2 := by rw [g₂ half (by decide)]; subst hx₂; wram_simp [k₁h]
  have k₂m : y₂.regs pm = pM := by rw [g₂ pm (by decide)]; subst hx₂; wram_simp [k₁m]
  have hQ6 : Q₂ + 6 ≤ F₂ := hst₂'.1
  have hk₂ : y₂.mem (Q₂ + 2) = (MaxMinorFinder.bareissState M).pivotRows.length := hst₂'.2.2.2.1
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfQ : Fits w (Q₂ + 2) := hfit.of_le (by omega)
  have hmem : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hm₂ a (by omega), hm₁ a ha]
  -- the rank
  wram_exec [hQ₂, hF₂, hk₂]
  refine ⟨by rw [eT₁, eK, eT₂] at *; omega, by wram_simp; exact hst₂', by wram_simp, by wram_simp; omega,
    by wram_simp; omega, fun a ha => by wram_simp; exact hmem a ha, by wram_simp [k₂β],
    by wram_simp [k₂h], by wram_simp [k₂m]⟩

/-- **The Bareiss finder on renamed registers.** `FinderW.exec` for the program run on the registers chosen by an
injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 120 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {α β : Type} [FinEnum α] [FinEnum β] {M : Matrix α β ℚ} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hM : FMatAt w x.mem (x.regs (g pm)) M f) (hb : ∀ i j, RatHeightLE b (M i j))
    (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (FinEnum.card α) (FinEnum.card β) b) ∧
      BareissStateAt w y.mem (y.regs (g res)) (MaxMinorFinder.bareissState M) (y.regs (g frontier)) ∧
      y.regs (g rk) = (MaxMinorFinder.bareissState M).pivotRows.length ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc (FinEnum.card α) (FinEnum.card β) b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pm) = x.regs (g pm) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hM hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end FinderW

end ShortestVectorLIP.WordRAM.IqsW
