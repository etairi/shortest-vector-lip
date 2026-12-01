import ShortestVectorLIP.WordRAM.IQS.CycZTab2

/-!
# The cyclotomic field `ℚ(ζ_d)` on the word RAM: `CycFieldW`

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. For `d > 0`, `CycFieldW.program` computes the data of
the field `ℚ(ζ_d)` used by the rank tests of [IQS17] Algorithm 1: `φ(d)` and the table of the powers of `ζ_d`
(`ZTabAt`). It runs `CycPolyW.program` (the coefficient list `cycListZ d` of `Φ_d`, bottom-up over the divisors of `d`,
`IQS/CycPoly.lean`) and then `ZTabW.program` (the rows `Z[s] = cycZetaPow d s`, `IQS/CycZTab.lean`,
`IQS/CycZTab2.lean`). It proves no numbered lemma of the paper.

## Costs

`time d` bounds both the instructions and the cells allocated (`exec`); it is monotone (`time_mono`) and polynomial,
`time d ≤ 2¹⁸ (d + 1)¹¹` (`time_le`). The components are evaluated at the uniform sizes of the bottom-up computation
(lists of length at most `1 + d²` with entries below `2 ^ (2 d + 1)`, `CycPolyW`) and of the table (rationals of at
most `d² + 2 d + 2` bits, `ZTabW`), so they depend on `d` only. The bounds of `MulZ` and `DivExactZW` at uniform
sizes are those of `FactorLLL82/CompBounds.lean`, proved here again (`mulZ_time_le`, …) to keep the import small.
-/

namespace ShortestVectorLIP.WordRAM.IqsW.CycFieldW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open CycPolyW (mulTime mulAlloc divTimeZ divAllocZ divTime divAlloc polyTime polyAlloc mulZ_time_mono
  mulZ_alloc_mono)
open ZTabW (zb coeffTime coeffAlloc shiftTime shiftAlloc rowTime rowAlloc ztabTime ztabAlloc ratMul_time_mono
  ratMul_alloc_mono ratSub_time_mono ratSub_alloc_mono)

/-! ### Registers -/

/-- Input: `d` (preserved). -/
abbrev dd : Fin 128 := 112
/-- The radix (preserved). -/
abbrev beta : Fin 128 := 113
/-- `w / 2` (preserved). -/
abbrev half : Fin 128 := 114
/-- The frontier. -/
abbrev frontier : Fin 128 := 115
/-- Output: the address of the table of the powers of `ζ_d`. -/
abbrev res : Fin 128 := 116
/-- Output: `φ(d)`. -/
abbrev phi : Fin 128 := 117

/-! ### The program -/

/-- **The cyclotomic field on the word RAM**: `Φ_d` (`CycPolyW`), then the table of the powers of `ζ_d` (`ZTabW`). -/
def program : Code .standard 128 := ram[ ⟪CycPolyW.program⟫; ⟪ZTabW.program⟫ ]

/-- The instruction and cell bound of `CycFieldW.program`. -/
def time (d : ℕ) : ℕ := polyTime d + ztabTime d + polyAlloc d + ztabAlloc d

/-! ### Monotonicity -/

/-- `mulTime` is monotone. -/
theorem mulTime_mono {d d' : ℕ} (h : d ≤ d') : mulTime d ≤ mulTime d' := by
  have hdd := Nat.mul_le_mul h h
  have := mulZ_time_mono (show 1 + d * d ≤ 1 + d' * d' by omega) (show d + 1 ≤ d' + 1 by omega)
    (show 2 * d + 1 ≤ 2 * d' + 1 by omega) (show d + 1 ≤ d' + 1 by omega)
  unfold mulTime
  omega

/-- `mulAlloc` is monotone. -/
theorem mulAlloc_mono {d d' : ℕ} (h : d ≤ d') : mulAlloc d ≤ mulAlloc d' := by
  have hdd := Nat.mul_le_mul h h
  exact mulZ_alloc_mono (show 1 + d * d ≤ 1 + d' * d' by omega) (show d + 1 ≤ d' + 1 by omega)
    (show 2 * d + 1 ≤ 2 * d' + 1 by omega) (show d + 1 ≤ d' + 1 by omega)

/-- `divTimeZ` is monotone. -/
theorem divTimeZ_mono {d d' : ℕ} (h : d ≤ d') : divTimeZ d ≤ divTimeZ d' := by
  have hdd := Nat.mul_le_mul h h
  have := DivExactZW.time_mono (show d + 1 ≤ d' + 1 by omega) (show 1 + d * d ≤ 1 + d' * d' by omega)
    (le_refl 1) (show 2 * d + 1 ≤ 2 * d' + 1 by omega)
  unfold divTimeZ
  omega

/-- `divAllocZ` is monotone. -/
theorem divAllocZ_mono {d d' : ℕ} (h : d ≤ d') : divAllocZ d ≤ divAllocZ d' :=
  DivExactZW.alloc_mono (show d + 1 ≤ d' + 1 by omega) (le_refl 1) (show 2 * d + 1 ≤ 2 * d' + 1 by omega)

/-- `divTime` is monotone. -/
theorem divTime_mono {d d' : ℕ} (h : d ≤ d') : divTime d ≤ divTime d' := by
  have h1 := mulTime_mono h
  have h2 := divTimeZ_mono h
  have h3 := Nat.mul_le_mul h (show mulTime d + 4 + 2 ≤ mulTime d' + 4 + 2 by omega)
  unfold divTime
  omega

/-- `divAlloc` is monotone. -/
theorem divAlloc_mono {d d' : ℕ} (h : d ≤ d') : divAlloc d ≤ divAlloc d' := by
  have h1 := Nat.mul_le_mul h (mulAlloc_mono h)
  have h2 := divAllocZ_mono h
  unfold divAlloc
  omega

/-- `polyTime` is monotone. -/
theorem polyTime_mono {d d' : ℕ} (h : d ≤ d') : polyTime d ≤ polyTime d' := by
  have h1 := Nat.mul_le_mul (show d + 1 ≤ d' + 1 by omega)
    (show divTime d + 6 + 2 ≤ divTime d' + 6 + 2 by have := divTime_mono h; omega)
  unfold polyTime
  omega

/-- `polyAlloc` is monotone. -/
theorem polyAlloc_mono {d d' : ℕ} (h : d ≤ d') : polyAlloc d ≤ polyAlloc d' := by
  have h1 := Nat.mul_le_mul (show d + 1 ≤ d' + 1 by omega) (divAlloc_mono h)
  unfold polyAlloc
  omega

/-- The sizes `2 zb d` of the rational arithmetic of `ZTabW` are monotone. -/
theorem zb_mono {d d' : ℕ} (h : d ≤ d') : 2 * zb d ≤ 2 * zb d' := by
  have hdd := Nat.mul_le_mul h h
  unfold zb
  omega

/-- `shiftTime` is monotone. -/
theorem shiftTime_mono {d d' : ℕ} (h : d ≤ d') : shiftTime d ≤ shiftTime d' := by
  have h1 := ratMul_time_mono (zb_mono h) (zb_mono h)
  have h2 := ratSub_time_mono (zb_mono h) (zb_mono h)
  unfold shiftTime
  omega

/-- `shiftAlloc` is monotone. -/
theorem shiftAlloc_mono {d d' : ℕ} (h : d ≤ d') : shiftAlloc d ≤ shiftAlloc d' := by
  have h1 := ratMul_alloc_mono (zb_mono h) (zb_mono h)
  have h2 := ratSub_alloc_mono (zb_mono h) (zb_mono h)
  unfold shiftAlloc
  omega

/-- `rowTime` is monotone. -/
theorem rowTime_mono {d d' : ℕ} (h : d ≤ d') : rowTime d ≤ rowTime d' := by
  have h1 := Nat.mul_le_mul h (show shiftTime d + 2 ≤ shiftTime d' + 2 by have := shiftTime_mono h; omega)
  unfold rowTime
  omega

/-- `rowAlloc` is monotone. -/
theorem rowAlloc_mono {d d' : ℕ} (h : d ≤ d') : rowAlloc d ≤ rowAlloc d' := by
  have h1 := Nat.mul_le_mul h (shiftAlloc_mono h)
  unfold rowAlloc
  omega

/-- `ztabTime` is monotone. -/
theorem ztabTime_mono {d d' : ℕ} (h : d ≤ d') : ztabTime d ≤ ztabTime d' := by
  have h1 := Nat.mul_le_mul h (show coeffTime d + 2 ≤ coeffTime d' + 2 by unfold coeffTime RatOfInt.time; omega)
  have h2 := Nat.mul_le_mul h (show rowTime d + 2 ≤ rowTime d' + 2 by have := rowTime_mono h; omega)
  unfold ztabTime
  omega

/-- `ztabAlloc` is monotone. -/
theorem ztabAlloc_mono {d d' : ℕ} (h : d ≤ d') : ztabAlloc d ≤ ztabAlloc d' := by
  have h1 := Nat.mul_le_mul h (show coeffAlloc d ≤ coeffAlloc d' by unfold coeffAlloc RatOfInt.alloc; omega)
  have h2 := Nat.mul_le_mul h (rowAlloc_mono h)
  unfold ztabAlloc
  omega

/-- **`time` is monotone.** -/
theorem time_mono {d d' : ℕ} (h : d ≤ d') : time d ≤ time d' := by
  have h1 := polyTime_mono h
  have h2 := ztabTime_mono h
  have h3 := polyAlloc_mono h
  have h4 := ztabAlloc_mono h
  unfold time
  omega

/-! ### The polynomial bound -/

/-- `MulZ` at uniform sizes (as `FacBounds.mul_time_le`). -/
theorem mulZ_time_le {La Lb Ka Kb S : ℕ} (ha : La ≤ S) (hb : Lb ≤ S) (hKa : Ka ≤ S) (hKb : Kb ≤ S) :
    MulZ.time La Lb Ka Kb ≤ 3194 * (S + 1) ^ 4 := by
  calc MulZ.time La Lb Ka Kb ≤ MulZ.time S S S S := mulZ_time_mono ha hb hKa hKb
    _ ≤ 3194 * (S + 1) ^ 4 := by
      simp only [MulZ.time, MulZ.stepTime, MulZ.bitBound, AxpyZ.time, AxpyZ.stepTime, IntMul.time, IntAdd.time]
      ring_nf
      omega

/-- `MulZ` allocation at uniform sizes (as `FacBounds.mul_alloc_le`). -/
theorem mulZ_alloc_le {La Lb Ka Kb S : ℕ} (ha : La ≤ S) (hb : Lb ≤ S) (hKa : Ka ≤ S) (hKb : Kb ≤ S) :
    MulZ.alloc La Lb Ka Kb ≤ 106 * (S + 1) ^ 3 := by
  calc MulZ.alloc La Lb Ka Kb ≤ MulZ.alloc S S S S := mulZ_alloc_mono ha hb hKa hKb
    _ ≤ 106 * (S + 1) ^ 3 := by
      simp only [MulZ.alloc, MulZ.stepAlloc, MulZ.bitBound, AxpyZ.alloc, AxpyZ.stepAlloc, IntMul.alloc,
        IntAdd.alloc, max_def]
      split_ifs <;> ring_nf <;> omega

/-- `DivExactZW` at uniform sizes (as `FacBounds.divExact_time_le`). -/
theorem divExact_time_le {Lf Lg Kf Kg S : ℕ} (h1 : Lf ≤ S) (h2 : Lg ≤ S) (h3 : Kf ≤ S) (h4 : Kg ≤ S) :
    DivExactZW.time Lf Lg Kf Kg ≤ 4279 * (S + 1) ^ 5 := by
  calc DivExactZW.time Lf Lg Kf Kg ≤ DivExactZW.time S S S S := DivExactZW.time_mono h1 h2 h3 h4
    _ ≤ 4279 * (S + 1) ^ 5 := by
      simp only [DivExactZW.time, DivExactZW.stepTime, DivExactZW.bitBound, DivExactZW.updTime, TrimZ.time,
        IntDiv.time, IntNeg.time, AxpyZ.time, AxpyZ.stepTime, IntMul.time, IntAdd.time]
      ring_nf
      omega

/-- `DivExactZW` allocation at uniform sizes (as `FacBounds.divExact_alloc_le`). -/
theorem divExact_alloc_le {Lf Kf Kg S : ℕ} (h1 : Lf ≤ S) (h3 : Kf ≤ S) (h4 : Kg ≤ S) :
    DivExactZW.alloc Lf Kf Kg ≤ 130 * (S + 1) ^ 5 := by
  calc DivExactZW.alloc Lf Kf Kg ≤ DivExactZW.alloc S S S := DivExactZW.alloc_mono h1 h3 h4
    _ ≤ 130 * (S + 1) ^ 5 := by
      simp only [DivExactZW.alloc, DivExactZW.stepAlloc, DivExactZW.bitBound, DivExactZW.updAlloc, IntDiv.alloc,
        IntNeg.alloc, AxpyZ.alloc, AxpyZ.stepAlloc, IntMul.alloc, IntAdd.alloc, max_def]
      split_ifs <;> ring_nf <;> omega

/-- Powers of `d + 1` are positive. -/
theorem one_le_succ_pow (d e : ℕ) : 1 ≤ (d + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos d)

/-- Powers of `d + 1` are monotone in the exponent. -/
theorem succ_pow_mono {d a b : ℕ} (h : a ≤ b) : (d + 1) ^ a ≤ (d + 1) ^ b :=
  Nat.pow_le_pow_right (Nat.succ_pos d) h

/-- `d + 1` is at most its positive powers. -/
theorem le_succ_pow {d e : ℕ} (he : 1 ≤ e) : d + 1 ≤ (d + 1) ^ e := by
  have := succ_pow_mono (d := d) he
  rwa [pow_one] at this

/-- The uniform size `(d + 1)²` of `CycPolyW`, plus one, is at most `2 (d + 1)²`. -/
theorem sq_succ_le (d : ℕ) : d * d + 2 * d + 1 + 1 ≤ 2 * (d + 1) ^ 2 := by
  ring_nf
  omega

/-- **Polynomial bound** for `mulTime`. -/
theorem mulTime_le (d : ℕ) : mulTime d ≤ 51116 * (d + 1) ^ 8 := by
  have h1 := mulZ_time_le (La := 1 + d * d) (Lb := d + 1) (Ka := 2 * d + 1) (Kb := d + 1)
    (S := d * d + 2 * d + 1) (by omega) (by omega) (by omega) (by omega)
  have h2 : (d * d + 2 * d + 1 + 1) ^ 4 ≤ (2 * (d + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left (sq_succ_le d) 4
  have h3 : (2 * (d + 1) ^ 2) ^ 4 = 16 * (d + 1) ^ 8 := by ring
  have h4 := one_le_succ_pow d 8
  unfold mulTime
  omega

/-- **Polynomial bound** for `divTimeZ`. -/
theorem divTimeZ_le (d : ℕ) : divTimeZ d ≤ 136937 * (d + 1) ^ 10 := by
  have h1 := divExact_time_le (Lf := d + 1) (Lg := 1 + d * d) (Kf := 1) (Kg := 2 * d + 1)
    (S := d * d + 2 * d + 1) (by omega) (by omega) (by omega) (by omega)
  have h2 : (d * d + 2 * d + 1 + 1) ^ 5 ≤ (2 * (d + 1) ^ 2) ^ 5 := Nat.pow_le_pow_left (sq_succ_le d) 5
  have h3 : (2 * (d + 1) ^ 2) ^ 5 = 32 * (d + 1) ^ 10 := by ring
  have h4 := one_le_succ_pow d 10
  unfold divTimeZ
  omega

/-- **Polynomial bound** for `divTime`. -/
theorem divTime_le (d : ℕ) : divTime d ≤ 188112 * (d + 1) ^ 10 := by
  have h1 := mulTime_le d
  have h2 := divTimeZ_le d
  have h3 : d * (mulTime d + 4 + 2) ≤ (d + 1) * (51116 * (d + 1) ^ 8 + 6) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : (d + 1) * (51116 * (d + 1) ^ 8 + 6) = 51116 * (d + 1) ^ 9 + 6 * (d + 1) := by ring
  have h5 := succ_pow_mono (d := d) (show 9 ≤ 10 by norm_num)
  have h6 := le_succ_pow (d := d) (show 1 ≤ 10 by norm_num)
  have h7 := one_le_succ_pow d 10
  unfold divTime
  omega

/-- **Polynomial bound** for `polyTime`. -/
theorem polyTime_le (d : ℕ) : polyTime d ≤ 188154 * (d + 1) ^ 11 := by
  have h1 := divTime_le d
  have h2 : (d + 1) * (divTime d + 6 + 2) ≤ (d + 1) * (188112 * (d + 1) ^ 10 + 8) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : (d + 1) * (188112 * (d + 1) ^ 10 + 8) = 188112 * (d + 1) ^ 11 + 8 * (d + 1) := by ring
  have h4 := le_succ_pow (d := d) (show 1 ≤ 11 by norm_num)
  have h5 := one_le_succ_pow d 11
  unfold polyTime
  omega

/-- **Polynomial bound** for `mulAlloc`. -/
theorem mulAlloc_le (d : ℕ) : mulAlloc d ≤ 848 * (d + 1) ^ 6 := by
  have h1 := mulZ_alloc_le (La := 1 + d * d) (Lb := d + 1) (Ka := 2 * d + 1) (Kb := d + 1)
    (S := d * d + 2 * d + 1) (by omega) (by omega) (by omega) (by omega)
  have h2 : (d * d + 2 * d + 1 + 1) ^ 3 ≤ (2 * (d + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left (sq_succ_le d) 3
  have h3 : (2 * (d + 1) ^ 2) ^ 3 = 8 * (d + 1) ^ 6 := by ring
  unfold mulAlloc
  omega

/-- **Polynomial bound** for `divAllocZ`. -/
theorem divAllocZ_le (d : ℕ) : divAllocZ d ≤ 4160 * (d + 1) ^ 10 := by
  have h1 := divExact_alloc_le (Lf := d + 1) (Kf := 1) (Kg := 2 * d + 1) (S := d * d + 2 * d + 1) (by omega)
    (by omega) (by omega)
  have h2 : (d * d + 2 * d + 1 + 1) ^ 5 ≤ (2 * (d + 1) ^ 2) ^ 5 := Nat.pow_le_pow_left (sq_succ_le d) 5
  have h3 : (2 * (d + 1) ^ 2) ^ 5 = 32 * (d + 1) ^ 10 := by ring
  unfold divAllocZ
  omega

/-- **Polynomial bound** for `divAlloc`. -/
theorem divAlloc_le (d : ℕ) : divAlloc d ≤ 5011 * (d + 1) ^ 10 := by
  have h1 := mulAlloc_le d
  have h2 := divAllocZ_le d
  have h3 : d * mulAlloc d ≤ (d + 1) * (848 * (d + 1) ^ 6) := Nat.mul_le_mul (by omega) h1
  have h4 : (d + 1) * (848 * (d + 1) ^ 6) = 848 * (d + 1) ^ 7 := by ring
  have h5 := succ_pow_mono (d := d) (show 7 ≤ 10 by norm_num)
  have h6 := le_succ_pow (d := d) (show 1 ≤ 10 by norm_num)
  have h7 := one_le_succ_pow d 10
  unfold divAlloc
  omega

/-- **Polynomial bound** for `polyAlloc`. -/
theorem polyAlloc_le (d : ℕ) : polyAlloc d ≤ 5024 * (d + 1) ^ 11 := by
  have h1 := divAlloc_le d
  have h2 : (d + 1) * divAlloc d ≤ (d + 1) * (5011 * (d + 1) ^ 10) := Nat.mul_le_mul_left _ h1
  have h3 : (d + 1) * (5011 * (d + 1) ^ 10) = 5011 * (d + 1) ^ 11 := by ring
  have h4 := le_succ_pow (d := d) (show 1 ≤ 11 by norm_num)
  have h5 := one_le_succ_pow d 11
  unfold polyAlloc
  omega

/-- The sizes `2 zb d` of the rational arithmetic of `ZTabW` are at most `4 (d + 1)²`. -/
theorem two_zb_le (d : ℕ) : 2 * zb d ≤ 4 * (d + 1) ^ 2 := by
  unfold zb
  ring_nf
  omega

/-- **Polynomial bound** for `shiftTime`. -/
theorem shiftTime_le (d : ℕ) : shiftTime d ≤ 45000 * (d + 1) ^ 4 := by
  have hN := two_zb_le d
  have h1 := ratMul_time_mono hN hN
  have h2 := ratSub_time_mono hN hN
  have h3 : RatMul.time (4 * (d + 1) ^ 2) (4 * (d + 1) ^ 2) + RatSub.time (4 * (d + 1) ^ 2) (4 * (d + 1) ^ 2) + 40 ≤
      45000 * (d + 1) ^ 4 := by
    unfold RatMul.time RatSub.time
    ring_nf
    omega
  unfold shiftTime
  omega

/-- **Polynomial bound** for `shiftAlloc`. -/
theorem shiftAlloc_le (d : ℕ) : shiftAlloc d ≤ 1100 * (d + 1) ^ 4 := by
  have hN := two_zb_le d
  have h1 := ratMul_alloc_mono hN hN
  have h2 := ratSub_alloc_mono hN hN
  have h3 : RatMul.alloc (4 * (d + 1) ^ 2) (4 * (d + 1) ^ 2) + RatSub.alloc (4 * (d + 1) ^ 2) (4 * (d + 1) ^ 2) ≤
      1100 * (d + 1) ^ 4 := by
    unfold RatMul.alloc RatSub.alloc
    ring_nf
    omega
  unfold shiftAlloc
  omega

/-- **Polynomial bound** for `rowTime`. -/
theorem rowTime_le (d : ℕ) : rowTime d ≤ 45100 * (d + 1) ^ 5 := by
  have h1 := shiftTime_le d
  have h2 : d * (shiftTime d + 2) ≤ (d + 1) * (45000 * (d + 1) ^ 4 + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (d + 1) * (45000 * (d + 1) ^ 4 + 2) = 45000 * (d + 1) ^ 5 + 2 * (d + 1) := by ring
  have h4 := le_succ_pow (d := d) (show 1 ≤ 5 by norm_num)
  have h5 := one_le_succ_pow d 5
  unfold rowTime
  omega

/-- **Polynomial bound** for `rowAlloc`. -/
theorem rowAlloc_le (d : ℕ) : rowAlloc d ≤ 1110 * (d + 1) ^ 5 := by
  have h1 := shiftAlloc_le d
  have h2 : d * shiftAlloc d ≤ (d + 1) * (1100 * (d + 1) ^ 4) := Nat.mul_le_mul (by omega) h1
  have h3 : (d + 1) * (1100 * (d + 1) ^ 4) = 1100 * (d + 1) ^ 5 := by ring
  have h4 := le_succ_pow (d := d) (show 1 ≤ 5 by norm_num)
  have h5 := one_le_succ_pow d 5
  unfold rowAlloc
  omega

/-- **Polynomial bound** for `ztabTime`. -/
theorem ztabTime_le (d : ℕ) : ztabTime d ≤ 45300 * (d + 1) ^ 6 := by
  have h1 := rowTime_le d
  have hc : coeffTime d + 2 ≤ 51 * (d + 1) := by unfold coeffTime RatOfInt.time; omega
  have h2 : d * (coeffTime d + 2) ≤ (d + 1) * (51 * (d + 1)) := Nat.mul_le_mul (by omega) hc
  have h3 : d * (rowTime d + 2) ≤ (d + 1) * (45100 * (d + 1) ^ 5 + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : (d + 1) * (51 * (d + 1)) = 51 * (d + 1) ^ 2 := by ring
  have h5 : (d + 1) * (45100 * (d + 1) ^ 5 + 2) = 45100 * (d + 1) ^ 6 + 2 * (d + 1) := by ring
  have h6 := succ_pow_mono (d := d) (show 2 ≤ 6 by norm_num)
  have h7 := le_succ_pow (d := d) (show 1 ≤ 6 by norm_num)
  have h8 := one_le_succ_pow d 6
  unfold ztabTime
  omega

/-- **Polynomial bound** for `ztabAlloc`. -/
theorem ztabAlloc_le (d : ℕ) : ztabAlloc d ≤ 1150 * (d + 1) ^ 6 := by
  have h1 := rowAlloc_le d
  have h2 : d * coeffAlloc d ≤ (d + 1) * (7 * (d + 1)) :=
    Nat.mul_le_mul (by omega) (by unfold coeffAlloc RatOfInt.alloc; omega)
  have h3 : d * rowAlloc d ≤ (d + 1) * (1110 * (d + 1) ^ 5) := Nat.mul_le_mul (by omega) h1
  have h4 : (d + 1) * (7 * (d + 1)) = 7 * (d + 1) ^ 2 := by ring
  have h5 : (d + 1) * (1110 * (d + 1) ^ 5) = 1110 * (d + 1) ^ 6 := by ring
  have h6 := succ_pow_mono (d := d) (show 2 ≤ 6 by norm_num)
  have h7 := le_succ_pow (d := d) (show 1 ≤ 6 by norm_num)
  have h8 := one_le_succ_pow d 6
  unfold ztabAlloc
  omega

/-- The constant of the polynomial bound. -/
def timeC : ℕ := 2 ^ 18

/-- The degree of the polynomial bound. -/
def timeE : ℕ := 11

/-- **The polynomial bound**: `time d ≤ 2¹⁸ (d + 1)¹¹`. -/
theorem time_le (d : ℕ) : time d ≤ timeC * (d + 1) ^ timeE := by
  have h1 := polyTime_le d
  have h2 := ztabTime_le d
  have h3 := polyAlloc_le d
  have h4 := ztabAlloc_le d
  have h5 := succ_pow_mono (d := d) (show 6 ≤ 11 by norm_num)
  unfold time timeC timeE
  rw [show (2 : ℕ) ^ 18 = 262144 by norm_num]
  omega

/-- `time d` is at least `d`. -/
theorem le_time (d : ℕ) : d ≤ time d := by
  unfold time polyAlloc
  omega

/-! ### The program on the word RAM -/

/-- **The cyclotomic field on the word RAM.** For `d > 0` in `dd`, the radix in `beta`, `w / 2` in `half` and the
largest address `f + time d` fitting a word, the program writes the table of the powers of `ζ_d` (`ZTabAt`) at or
above `f`, its address in `res`, and `φ(d)` in `phi`, within `time d` instructions, advancing the frontier from `f` to
at most `f + time d`. Memory below `f`, `beta`, `half` and `dd` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 128) {d f : ℕ} (hd : 0 < d)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hfit : Fits w (f + time d)) :
    ∃ y, ExecWithin w program x y (time d) ∧
      f ≤ y.regs res ∧ ZTabAt w y.mem (y.regs res) d (y.regs frontier) ∧ y.regs phi = d.totient ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + time d ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs dd = d := by
  have hT : time d = polyTime d + ztabTime d + polyAlloc d + ztabAlloc d := rfl
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (CycPolyW.exec hw x hd hbeta hhalf hf hdd (hfit.of_le (by omega)))
    with y₁ ⟨h₁Φ, h₁phi, h₁F0, h₁F1, h₁m, h₁r⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁] at h₁Φ h₁F0 h₁F1
  have hr₁ (q : Fin 128) (hq : 106 ≤ q.val := by decide) (b₁ : q ≠ frontier := by decide)
      (b₂ : q ≠ phi := by decide) (b₃ : q ≠ CycPolyW.pphi := by decide) : y₁.regs q = x.regs q :=
    h₁r q hq b₁ b₂ b₃
  wram_call (ZTabW.exec hw y₁ hd (by rw [hr₁ beta, hbeta]) (by rw [hr₁ half, hhalf]) hF₁ (by rw [hr₁ dd, hdd])
    h₁phi rfl h₁Φ (hfit.of_le (by omega)))
    with y ⟨h₂res, h₂Z, h₂F0, h₂F1, h₂m, h₂r⟩
  have hr₂ (q : Fin 128) (hq : 106 ≤ q.val := by decide) (b₁ : q ≠ frontier := by decide)
      (b₂ : q ≠ res := by decide) : y.regs q = y₁.regs q := h₂r q hq b₁ b₂
  have h₂res' : F₁ ≤ y.regs res := h₂res
  have h₂F0' : F₁ ≤ y.regs frontier := h₂F0
  have h₂F1' : y.regs frontier ≤ F₁ + ztabAlloc d := h₂F1
  refine ⟨by omega, by omega, h₂Z, by rw [hr₂ phi, h₁phi], by omega, by omega,
    fun a ha => by rw [h₂m a (by omega), h₁m a ha], by rw [hr₂ beta, hr₁ beta, hbeta],
    by rw [hr₂ half, hr₁ half, hhalf], by rw [hr₂ dd, hr₁ dd, hdd]⟩

/-- **The cyclotomic field on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 128 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {d f : ℕ}
    (hd : 0 < d) (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d) (hfit : Fits w (f + time d)) :
    ∃ y, ExecWithin w (program.rename g) x y (time d) ∧
      f ≤ y.regs (g res) ∧ ZTabAt w y.mem (y.regs (g res)) d (y.regs (g frontier)) ∧
      y.regs (g phi) = d.totient ∧ f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + time d ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g dd) = d ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hd hbeta hhalf hf hdd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end ShortestVectorLIP.WordRAM.IqsW.CycFieldW
