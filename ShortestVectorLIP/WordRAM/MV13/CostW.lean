import ShortestVectorLIP.WordRAM.MV13.TopW

/-!
# [MV13] on the word RAM, XVI: the closed form of the bounds

The instruction and cell bounds of the word-RAM implementation of `mv13Run` (`TopW.time`,
`TopW.alloc`) in closed form. With `X = 2^{k+6} (s + 1)²` (`k` rows, `s = intMatSize B`), every
argument of the cost functions is at most `X` (the bit bound `K = 16 (s + 1)²` included), every
cost function at arguments `X` is at most `C X^p` (polynomials in `X` with the closed forms of the
codes `S : CvppSpec`, `VS : VFilterSpec`), and the total is at most `2^{60} X^{11}`. It proves no
numbered lemma of the paper.

* the cells are at most the instructions, layer by layer (`*_alloc_le_time`);
* `X`-bounds of all layers (`*_le_X`);
* the global bound `2 Qbd k N < 2 ^ K` for `K = 16 (s + 1)²` (`two_Qbd_lt`).
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM ShortestVectorLIP.WordRAM

/-! ### Cells are at most instructions -/

/-- The cells of `LLLVec` are at most its instructions. -/
theorem lllVec_alloc_le_time' (N K : ℕ) : LLLVec.alloc N K ≤ LLLVec.time N K := by
  unfold LLLVec.alloc LLLVec.time LLLVec.cellAlloc LLLVec.cellTime
  have h : 5 * (K + 1) ≤ 150 * (K + 1) ^ 2 + 5 := by nlinarith
  have := Nat.mul_le_mul_left N h
  omega

/-- The cells of `IntAdd` are at most its instructions. -/
theorem intAdd_alloc_le_time (a b : ℕ) : IntAdd.alloc a b ≤ IntAdd.time a b := by
  unfold IntAdd.alloc IntAdd.time; omega

/-- The cells of `IntMul` are at most its instructions. -/
theorem intMul_alloc_le_time (a b : ℕ) : IntMul.alloc a b ≤ IntMul.time a b := by
  unfold IntMul.alloc IntMul.time; omega

/-- The cells of `IntNeg` are at most its instructions. -/
theorem intNeg_alloc_le_time (a : ℕ) : IntNeg.alloc a ≤ IntNeg.time a := by
  unfold IntNeg.alloc IntNeg.time; omega

/-- The cells of `AxpyW` are at most its instructions. -/
theorem axpy_alloc_le_time (m K : ℕ) : AxpyW.alloc m K ≤ AxpyW.time m K := by
  have := lllVec_alloc_le_time' m K
  unfold AxpyW.alloc AxpyW.time; omega

/-- The cells of `NormRecW` are at most its instructions. -/
theorem normRec_alloc_le_time (m K : ℕ) : NormRecW.alloc m K ≤ NormRecW.time m K := by
  have := lllVec_alloc_le_time' m K
  unfold NormRecW.alloc NormRecW.time; omega

/-- The cells of `MapAxpyW` are at most its instructions. -/
theorem mapAxpy_alloc_le_time (m N K K' : ℕ) :
    MapAxpyW.alloc m N K K' ≤ MapAxpyW.time m N K K' := by
  have h : MapAxpyW.bodyAlloc m N K K' ≤ MapAxpyW.bodyTime m N K K' + 2 := by
    have := axpy_alloc_le_time m K
    have := normRec_alloc_le_time m K'
    unfold MapAxpyW.bodyAlloc MapAxpyW.bodyTime AppendW.time; omega
  have := Nat.mul_le_mul_left N h
  unfold MapAxpyW.alloc MapAxpyW.time; omega

/-- The cells of `TargetW` are at most its instructions. -/
theorem target_alloc_le_time (n m K : ℕ) : TargetW.alloc n m K ≤ TargetW.time n m K := by
  have h : AxpyW.alloc m K ≤ TargetW.bodyTime m K + 2 := by
    have := axpy_alloc_le_time m K
    unfold TargetW.bodyTime; omega
  have := Nat.mul_le_mul_left n h
  unfold TargetW.alloc TargetW.time; omega

/-- The cells of one iteration of `RankReduceW` are at most its instructions. -/
theorem rr_bodyAlloc_le_time (S : CvppSpec) (m N P K : ℕ) :
    RankReduceW.bodyAlloc S m N P K ≤ RankReduceW.bodyTime S m N P K := by
  have h1 : RankReduceW.chooseAlloc K ≤ RankReduceW.chooseTime K := by
    have := intAdd_alloc_le_time (K + 2) (K + 2)
    have := intMul_alloc_le_time (K + 2) (K + 2)
    unfold RankReduceW.chooseAlloc RankReduceW.chooseTime; omega
  have h2 : RankReduceW.testAlloc K ≤ RankReduceW.testTime K := by
    have := intMul_alloc_le_time (K + 2) (K + 2)
    have := intMul_alloc_le_time (2 * K + 4) K
    have := intMul_alloc_le_time K K
    unfold RankReduceW.testAlloc RankReduceW.testTime; omega
  have h3 : RankReduceW.callAlloc S m N P K ≤ RankReduceW.callTime S m N P K := by
    have := intAdd_alloc_le_time K K
    have := intNeg_alloc_le_time (K + 1)
    have := axpy_alloc_le_time m (K + 1)
    have := lllVec_alloc_le_time' m (K + 2)
    unfold RankReduceW.callAlloc RankReduceW.callTime; omega
  have h4 : IntAdd.alloc K K ≤ RankReduceW.updateTime K := by
    have := intAdd_alloc_le_time K K
    unfold RankReduceW.updateTime; omega
  unfold RankReduceW.bodyAlloc RankReduceW.bodyTime; omega

/-- The cells of `RankReduceW` are at most its instructions. -/
theorem rr_alloc_le_time (S : CvppSpec) (m N P K L : ℕ) :
    RankReduceW.alloc S m N P K L ≤ RankReduceW.time S m N P K L := by
  have h1 := lllVec_alloc_le_time' m (K + 2)
  have h2 : RankReduceW.bodyAlloc S m N P K ≤ RankReduceW.bodyTime S m N P K + 2 := by
    have := rr_bodyAlloc_le_time S m N P K; omega
  have := Nat.mul_le_mul_left (L + 1) h2
  unfold RankReduceW.alloc RankReduceW.time; omega

/-- The cells of one target of `VRelevantW` are at most its instructions. -/
theorem vr_bodyAlloc_le_time (S : CvppSpec) (m j NV K : ℕ) :
    VRelevantW.bodyAlloc S m j NV K ≤ VRelevantW.bodyTime S m j NV K := by
  have := target_alloc_le_time (j + 2) m K
  have := rr_alloc_le_time S m NV (2 ^ (j + 1)) K (2 ^ (j + 2))
  have := normRec_alloc_le_time m K
  unfold VRelevantW.bodyAlloc VRelevantW.bodyTime AppendW.time; omega

/-- The cells of `VRelevantW` are at most its instructions. -/
theorem vr_alloc_le_time (S : CvppSpec) (m j NV K : ℕ) :
    VRelevantW.alloc S m j NV K ≤ VRelevantW.time S m j NV K := by
  have h1 : VRelevantW.preAlloc m NV K ≤ VRelevantW.preTime m NV K := by
    have := intAdd_alloc_le_time K K
    have := mapAxpy_alloc_le_time m NV K K
    unfold VRelevantW.preAlloc VRelevantW.preTime; omega
  have h2 : VRelevantW.postAlloc m (2 ^ (j + 2)) K ≤ VRelevantW.postTime m (2 ^ (j + 2)) K := by
    have := mapAxpy_alloc_le_time m (2 ^ (j + 2)) K K
    unfold VRelevantW.postAlloc VRelevantW.postTime ConcatW.time; omega
  have h3 := Nat.mul_le_mul_left (2 ^ (j + 2)) (vr_bodyAlloc_le_time S m j NV K)
  have h4 : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
  have h5 : 2 ^ (j + 2) * (VRelevantW.bodyTime S m j NV K + 2) =
      2 ^ (j + 2) * VRelevantW.bodyTime S m j NV K + 2 * 2 ^ (j + 2) := by ring
  unfold VRelevantW.alloc VRelevantW.time; omega

/-- The cells of `LevelsW` are at most its instructions. -/
theorem levels_alloc_le_time (S : CvppSpec) (VS : VFilterSpec) (m k K : ℕ) :
    LevelsW.alloc S VS m k K ≤ LevelsW.time S VS m k K := by
  have h : LevelsW.levelAlloc S VS m k K ≤ LevelsW.levelTime S VS m k K + 2 := by
    have := vr_alloc_le_time S m (k - 2) (2 ^ k) K
    unfold LevelsW.levelAlloc LevelsW.levelTime; omega
  have := Nat.mul_le_mul_left (k - 1) h
  unfold LevelsW.alloc LevelsW.time; omega

/-- The cells of `V1W` are at most its instructions. -/
theorem v1_alloc_le_time (m K : ℕ) : V1W.alloc m K ≤ V1W.time m K := by
  have := normRec_alloc_le_time m K
  have := axpy_alloc_le_time m K
  unfold V1W.alloc V1W.time AppendW.time; omega

/-! ### Bounds at `X` -/

section XBounds

variable {X : ℕ}

/-- `N (b + c) ≤ (C + c) X^{p+1}` for `N ≤ X`, `b ≤ C X^p`, `X ≥ 1`. -/
theorem mul_add_le_X (hX : 1 ≤ X) {N b C p q c : ℕ} (hq : p + 1 = q) (hN : N ≤ X)
    (hb : b ≤ C * X ^ p) : N * (b + c) ≤ (C + c) * X ^ q := by
  have h0 : 1 ≤ X ^ p := Nat.one_le_pow _ _ hX
  have h1 : b + c ≤ (C + c) * X ^ p := by
    have : c ≤ c * X ^ p := Nat.le_mul_of_pos_right _ h0
    rw [Nat.add_mul]; omega
  calc N * (b + c) ≤ X * ((C + c) * X ^ p) := Nat.mul_le_mul hN h1
    _ = (C + c) * X ^ q := by rw [← hq]; ring

/-- Powers of `X ≥ 1` are monotone in the exponent. -/
theorem pow_le_X (hX : 1 ≤ X) {a b : ℕ} (h : a ≤ b) : X ^ a ≤ X ^ b := Nat.pow_le_pow_right hX h

/-- `LLLVec` at `X`: at most `2^{12} X³`. -/
theorem lllVec_le_X (hX : 1 ≤ X) : LLLVec.time X (X + 2) ≤ 2 ^ 12 * X ^ 3 := by
  have e0 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX
  have e1 : X ^ 1 ≤ X ^ 3 := pow_le_X hX (by norm_num)
  have e2 : X ^ 2 ≤ X ^ 3 := pow_le_X hX (by norm_num)
  unfold LLLVec.time LLLVec.cellTime
  ring_nf
  ring_nf at e1
  omega

/-- `AxpyW` at `X`: at most `2^{13} X³`. -/
theorem axpy_le_X (hX : 1 ≤ X) : AxpyW.time X (X + 1) ≤ 2 ^ 13 * X ^ 3 := by
  have h := lllVec_le_X hX
  have h' : LLLVec.time X (X + 1) ≤ LLLVec.time X (X + 2) := mono_LLLVec_time le_rfl (by omega)
  have e1 : X ^ 1 ≤ X ^ 3 := pow_le_X hX (by norm_num)
  have e0 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX
  rw [pow_one] at e1
  unfold AxpyW.time; omega

/-- `NormRecW` at `X`: at most `2^{13} X³`. -/
theorem normRec_le_X (hX : 1 ≤ X) : NormRecW.time X (X + 1) ≤ 2 ^ 13 * X ^ 3 := by
  have h := lllVec_le_X hX
  have h' : LLLVec.time X (X + 1) ≤ LLLVec.time X (X + 2) := mono_LLLVec_time le_rfl (by omega)
  have e0 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX
  unfold NormRecW.time; omega

/-- `AppendW` at `X`: at most `22 X`. -/
theorem append_le_X (hX : 1 ≤ X) : AppendW.time X ≤ 22 * X := by
  unfold AppendW.time; omega

/-- `TargetW` at `X`: at most `2^{14} X⁴`. -/
theorem target_le_X (hX : 1 ≤ X) : TargetW.time X X X ≤ 2 ^ 14 * X ^ 4 := by
  have h1 := axpy_le_X hX
  have h2 : AxpyW.time X X ≤ AxpyW.time X (X + 1) := mono_AxpyW_time le_rfl (by omega)
  have h3 := mul_add_le_X hX (N := X) (c := 2) (q := 4) rfl le_rfl
    (show TargetW.bodyTime X X ≤ (2 ^ 13 + 20) * X ^ 3 by
      have e0 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX
      unfold TargetW.bodyTime; nlinarith)
  have e0 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX
  unfold TargetW.time; omega

/-- `MapAxpyW` at `X`: at most `2^{15} X⁴`. -/
theorem mapAxpy_le_X (hX : 1 ≤ X) : MapAxpyW.time X X X X ≤ 2 ^ 15 * X ^ 4 := by
  have h1 := axpy_le_X hX
  have h2 : AxpyW.time X X ≤ AxpyW.time X (X + 1) := mono_AxpyW_time le_rfl (by omega)
  have h3 := normRec_le_X hX
  have h4 : NormRecW.time X X ≤ NormRecW.time X (X + 1) := mono_NormRecW_time le_rfl (by omega)
  have h5 := append_le_X hX
  have e0 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX
  have e1 : X ^ 1 ≤ X ^ 3 := pow_le_X hX (by norm_num)
  rw [pow_one] at e1
  have h6 := mul_add_le_X hX (N := X) (c := 2) (q := 4) rfl le_rfl
    (show MapAxpyW.bodyTime X X X X ≤ (2 ^ 14 + 62) * X ^ 3 by
      unfold MapAxpyW.bodyTime; omega)
  have e4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX
  unfold MapAxpyW.time; omega

/-- `IntAdd` at `X`: at most `116 X`. -/
theorem intAdd_le_X (hX : 1 ≤ X) : IntAdd.time X X ≤ 116 * X := by
  unfold IntAdd.time; omega

/-- `pre` of `VRelevantW` at `X`: at most `2^{16} X⁴`. -/
theorem pre_le_X (hX : 1 ≤ X) : VRelevantW.preTime X X X ≤ 2 ^ 16 * X ^ 4 := by
  have h1 := intAdd_le_X hX
  have h2 := mapAxpy_le_X hX
  have e1 : X ^ 1 ≤ X ^ 4 := pow_le_X hX (by norm_num)
  have e0 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX
  rw [pow_one] at e1
  unfold VRelevantW.preTime; omega

/-- `post` of `VRelevantW` at `X`: at most `2^{16} X⁴`. -/
theorem post_le_X (hX : 1 ≤ X) : VRelevantW.postTime X X X ≤ 2 ^ 16 * X ^ 4 := by
  have h2 := mapAxpy_le_X hX
  have e1 : X ^ 1 ≤ X ^ 4 := pow_le_X hX (by norm_num)
  have e0 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX
  rw [pow_one] at e1
  unfold VRelevantW.postTime ConcatW.time; omega

/-- `choose` of `RankReduceW` at `X`: at most `2^{11} X²`. -/
theorem choose_le_X (hX : 1 ≤ X) : RankReduceW.chooseTime X ≤ 2 ^ 11 * X ^ 2 := by
  have e0 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have e1 : X ^ 1 ≤ X ^ 2 := pow_le_X hX (by norm_num)
  unfold RankReduceW.chooseTime IntAdd.time IntMul.time IntCmp.time
  ring_nf
  ring_nf at e1
  omega

/-- `test` of `RankReduceW` at `X`: at most `2^{11} X²`. -/
theorem test_le_X (hX : 1 ≤ X) : RankReduceW.testTime X ≤ 2 ^ 11 * X ^ 2 := by
  have e0 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have e1 : X ^ 1 ≤ X ^ 2 := pow_le_X hX (by norm_num)
  unfold RankReduceW.testTime IntMul.time IntCmp.time
  ring_nf
  ring_nf at e1
  omega

/-- `update` of `RankReduceW` at `X`: at most `2^8 X`. -/
theorem update_le_X (hX : 1 ≤ X) : RankReduceW.updateTime X ≤ 2 ^ 8 * X := by
  unfold RankReduceW.updateTime IntCmp.time IntAdd.time; omega

/-- The closed form of `CVPP` (`CvppW.time_le`) at `X`. -/
theorem cvpp_le_X (hX : 1 ≤ X) {S : CvppSpec}
    (hS : ∀ m N P b, S.time m N P b ≤ 2 ^ 40 * (P + 1) * (N + 1) * (m + 1) * (b + 1) ^ 5) :
    S.time X X X X ≤ 2 ^ 48 * X ^ 8 := by
  have h2 : X + 1 ≤ 2 * X := by omega
  calc S.time X X X X ≤ 2 ^ 40 * (X + 1) * (X + 1) * (X + 1) * (X + 1) ^ 5 := hS X X X X
    _ ≤ 2 ^ 40 * (2 * X) * (2 * X) * (2 * X) * (2 * X) ^ 5 := by gcongr
    _ = 2 ^ 48 * X ^ 8 := by ring

/-- The closed form of `VFilter` (`VFilterW.time_le`) at `X`. -/
theorem vfilter_le_X (hX : 1 ≤ X) {VS : VFilterSpec}
    (hVS : ∀ m N b, VS.time m N b ≤ 2 ^ 40 * (N + 1) ^ 2 * (m + 1) * (b + 1) ^ 4) :
    VS.time X X X ≤ 2 ^ 47 * X ^ 7 := by
  have h2 : X + 1 ≤ 2 * X := by omega
  calc VS.time X X X ≤ 2 ^ 40 * (X + 1) ^ 2 * (X + 1) * (X + 1) ^ 4 := hVS X X X
    _ ≤ 2 ^ 40 * (2 * X) ^ 2 * (2 * X) * (2 * X) ^ 4 := by gcongr
    _ = 2 ^ 47 * X ^ 7 := by ring

/-- `call` of `RankReduceW` at `X`: at most `2^{49} X⁸`. -/
theorem call_le_X (hX : 1 ≤ X) {S : CvppSpec}
    (hS : ∀ m N P b, S.time m N P b ≤ 2 ^ 40 * (P + 1) * (N + 1) * (m + 1) * (b + 1) ^ 5) :
    RankReduceW.callTime S X X X X ≤ 2 ^ 49 * X ^ 8 := by
  have h1 := intAdd_le_X hX
  have h2 : IntNeg.time (X + 1) ≤ 7 * X + 30 := by unfold IntNeg.time; omega
  have h3 := axpy_le_X hX
  have h4 := cvpp_le_X hX hS
  have h5 := lllVec_le_X hX
  have e1 : X ^ 1 ≤ X ^ 8 := pow_le_X hX (by norm_num)
  have e3 : X ^ 3 ≤ X ^ 8 := pow_le_X hX (by norm_num)
  have e0 : 1 ≤ X ^ 8 := Nat.one_le_pow _ _ hX
  rw [pow_one] at e1
  unfold RankReduceW.callTime; omega

/-- One iteration of `RankReduceW` at `X`: at most `2^{50} X⁸`. -/
theorem rrBody_le_X (hX : 1 ≤ X) {S : CvppSpec}
    (hS : ∀ m N P b, S.time m N P b ≤ 2 ^ 40 * (P + 1) * (N + 1) * (m + 1) * (b + 1) ^ 5) :
    RankReduceW.bodyTime S X X X X ≤ 2 ^ 50 * X ^ 8 := by
  have h1 := choose_le_X hX
  have h2 := test_le_X hX
  have h3 := call_le_X hX hS
  have h4 := update_le_X hX
  have e1 : X ^ 1 ≤ X ^ 8 := pow_le_X hX (by norm_num)
  have e2 : X ^ 2 ≤ X ^ 8 := pow_le_X hX (by norm_num)
  have e0 : 1 ≤ X ^ 8 := Nat.one_le_pow _ _ hX
  rw [pow_one] at e1
  unfold RankReduceW.bodyTime; omega

/-- `RankReduceW` at `X`: at most `2^{52} X⁹`. -/
theorem rr_le_X (hX : 1 ≤ X) {S : CvppSpec}
    (hS : ∀ m N P b, S.time m N P b ≤ 2 ^ 40 * (P + 1) * (N + 1) * (m + 1) * (b + 1) ^ 5) :
    RankReduceW.time S X X X X X ≤ 2 ^ 52 * X ^ 9 := by
  have hb := rrBody_le_X hX hS
  have h1 := mul_add_le_X hX (N := X) (c := 2) (q := 9) rfl le_rfl hb
  have h2 := lllVec_le_X hX
  have e : (X + 1) * (RankReduceW.bodyTime S X X X X + 2) =
      X * (RankReduceW.bodyTime S X X X X + 2) + (RankReduceW.bodyTime S X X X X + 2) := by ring
  have e3 : X ^ 3 ≤ X ^ 9 := pow_le_X hX (by norm_num)
  have e8 : X ^ 8 ≤ X ^ 9 := pow_le_X hX (by norm_num)
  have e0 : 1 ≤ X ^ 9 := Nat.one_le_pow _ _ hX
  unfold RankReduceW.time; omega

/-- One target of `VRelevantW` at `X`: at most `2^{53} X⁹`. -/
theorem vrBody_le_X (hX : 1 ≤ X) {S : CvppSpec}
    (hS : ∀ m N P b, S.time m N P b ≤ 2 ^ 40 * (P + 1) * (N + 1) * (m + 1) * (b + 1) ^ 5)
    {j : ℕ} (hj : j + 2 ≤ X) (hp : 2 ^ (j + 2) ≤ X) :
    VRelevantW.bodyTime S X j X X ≤ 2 ^ 53 * X ^ 9 := by
  have hp1 : 2 ^ (j + 1) ≤ X := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hp
  have h1 : TargetW.time (j + 2) X X ≤ TargetW.time X X X := mono_TargetW_time hj le_rfl le_rfl
  have h2 := target_le_X hX
  have h3 : RankReduceW.time S X X (2 ^ (j + 1)) X (2 ^ (j + 2)) ≤
      RankReduceW.time S X X X X X := mono_RR_time S le_rfl le_rfl hp1 le_rfl hp
  have h4 := rr_le_X hX hS
  have h5 : NormRecW.time X X ≤ NormRecW.time X (X + 1) := mono_NormRecW_time le_rfl (by omega)
  have h6 := normRec_le_X hX
  have h7 : AppendW.time (2 ^ (j + 2)) ≤ AppendW.time X := mono_AppendW_time hp
  have h8 := append_le_X hX
  have e1 : X ^ 1 ≤ X ^ 9 := pow_le_X hX (by norm_num)
  have e3 : X ^ 3 ≤ X ^ 9 := pow_le_X hX (by norm_num)
  have e4 : X ^ 4 ≤ X ^ 9 := pow_le_X hX (by norm_num)
  have e0 : 1 ≤ X ^ 9 := Nat.one_le_pow _ _ hX
  rw [pow_one] at e1
  unfold VRelevantW.bodyTime; omega

/-- `VRelevantW` at `X`: at most `2^{55} X^{10}`. -/
theorem vr_le_X (hX : 1 ≤ X) {S : CvppSpec}
    (hS : ∀ m N P b, S.time m N P b ≤ 2 ^ 40 * (P + 1) * (N + 1) * (m + 1) * (b + 1) ^ 5)
    {j : ℕ} (hj : j + 2 ≤ X) (hp : 2 ^ (j + 2) ≤ X) :
    VRelevantW.time S X j X X ≤ 2 ^ 55 * X ^ 10 := by
  have hb := vrBody_le_X hX hS hj hp
  have h1 := mul_add_le_X hX (N := 2 ^ (j + 2)) (c := 2) (q := 10) rfl hp hb
  have h2 := pre_le_X hX
  have h3 : VRelevantW.postTime X (2 ^ (j + 2)) X ≤ VRelevantW.postTime X X X :=
    mono_postTime le_rfl hp le_rfl
  have h4 := post_le_X hX
  have e4 : X ^ 4 ≤ X ^ 10 := pow_le_X hX (by norm_num)
  have e0 : 1 ≤ X ^ 10 := Nat.one_le_pow _ _ hX
  unfold VRelevantW.time; omega

/-- One level of `LevelsW`: at most `2^{56} X^{10}`. -/
theorem level_le_X (hX : 1 ≤ X) {S : CvppSpec} {VS : VFilterSpec}
    (hS : ∀ m N P b, S.time m N P b ≤ 2 ^ 40 * (P + 1) * (N + 1) * (m + 1) * (b + 1) ^ 5)
    (hVS : ∀ m N b, VS.time m N b ≤ 2 ^ 40 * (N + 1) ^ 2 * (m + 1) * (b + 1) ^ 4)
    {m k K : ℕ} (hm : m ≤ X) (hK : K ≤ X) (hk : k + 2 ≤ X) (hp : 2 ^ (k + 2) ≤ X) :
    LevelsW.levelTime S VS m k K ≤ 2 ^ 56 * X ^ 10 := by
  have hpk : 2 ^ k ≤ X := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hp
  have hpk2 : 2 ^ k + 2 ^ k ≤ X := by
    have : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
    rw [this]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hp
  have h1 : VRelevantW.time S m (k - 2) (2 ^ k) K ≤ VRelevantW.time S X k X X :=
    mono_VR_time S hm (by omega) hpk hK
  have h2 := vr_le_X hX hS hk hp
  have h3 : VS.time m (2 ^ k + 2 ^ k) K ≤ VS.time X X X := VS.time_mono hm hpk2 hK
  have h4 := vfilter_le_X hX hVS
  have e7 : X ^ 7 ≤ X ^ 10 := pow_le_X hX (by norm_num)
  have e0 : 1 ≤ X ^ 10 := Nat.one_le_pow _ _ hX
  unfold LevelsW.levelTime; omega

/-- `LevelsW`: at most `2^{57} X^{11}`. -/
theorem levels_le_X (hX : 1 ≤ X) {S : CvppSpec} {VS : VFilterSpec}
    (hS : ∀ m N P b, S.time m N P b ≤ 2 ^ 40 * (P + 1) * (N + 1) * (m + 1) * (b + 1) ^ 5)
    (hVS : ∀ m N b, VS.time m N b ≤ 2 ^ 40 * (N + 1) ^ 2 * (m + 1) * (b + 1) ^ 4)
    {m k K : ℕ} (hm : m ≤ X) (hK : K ≤ X) (hk : k + 2 ≤ X) (hp : 2 ^ (k + 2) ≤ X) :
    LevelsW.time S VS m k K ≤ 2 ^ 57 * X ^ 11 := by
  have hl := level_le_X hX hS hVS hm hK hk hp
  have h1 := mul_add_le_X hX (N := k - 1) (c := 2) (q := 11) rfl (by omega) hl
  have e0 : 1 ≤ X ^ 11 := Nat.one_le_pow _ _ hX
  unfold LevelsW.time; omega

/-- `LLLIntW.time` (closed form `LLLIntW.time_le`): at most `2^{47} X⁹`. -/
theorem lll_le_X {k m L : ℕ} (h : k + m + L + 1 ≤ 8 * X) :
    LLLIntW.time k m L ≤ 2 ^ 47 * X ^ 9 := by
  calc LLLIntW.time k m L ≤ 2 ^ 20 * (k + m + L + 1) ^ 9 := LLLIntW.time_le k m L
    _ ≤ 2 ^ 20 * (8 * X) ^ 9 := by gcongr
    _ = 2 ^ 47 * X ^ 9 := by ring

/-- `LLLIntW.alloc` (closed form `LLLIntW.alloc_le`): at most `2^{38} X⁸`. -/
theorem lllAlloc_le_X {k m L : ℕ} (h : k + m + L + 1 ≤ 8 * X) :
    LLLIntW.alloc k m L ≤ 2 ^ 38 * X ^ 8 := by
  calc LLLIntW.alloc k m L ≤ 2 ^ 14 * (k + m + L + 1) ^ 8 := LLLIntW.alloc_le k m L
    _ ≤ 2 ^ 14 * (8 * X) ^ 8 := by gcongr
    _ = 2 ^ 38 * X ^ 8 := by ring

/-- `V1W`: at most `2^{15} X³`. -/
theorem v1_le_X (hX : 1 ≤ X) {m K : ℕ} (hm : m ≤ X) (hK : K ≤ X) :
    V1W.time m K ≤ 2 ^ 15 * X ^ 3 := by
  have h1 : NormRecW.time m K ≤ NormRecW.time X (X + 1) := mono_NormRecW_time hm (by omega)
  have h2 := normRec_le_X hX
  have h3 : AxpyW.time m K ≤ AxpyW.time X (X + 1) := mono_AxpyW_time hm (by omega)
  have h4 := axpy_le_X hX
  have e0 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX
  unfold V1W.time AppendW.time; omega

/-- `OutW`: at most `2^6 X²`. -/
theorem out_le_X (hX : 1 ≤ X) {n m : ℕ} (hn : n ≤ X) (hm : m ≤ X) :
    OutW.time n m ≤ 2 ^ 6 * X ^ 2 := by
  have h1 : n * (7 * m + 16) ≤ X * (23 * X) := Nat.mul_le_mul hn (by omega)
  have e : X * (23 * X) = 23 * X ^ 2 := by ring
  have e0 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  unfold OutW.time; omega

/-- `IndepW`: at most `2^{14} X⁹`. -/
theorem indep_le_X {s : ℕ} (hs : s + 1 ≤ X) : IndepW.time s ≤ 2 ^ 14 * X ^ 9 := by
  unfold IndepW.time
  have := Nat.pow_le_pow_left hs 9
  omega

/-- **The instruction bound of `TopW` at `X`.** -/
theorem top_time_le_X (hX : 1 ≤ X) {S : CvppSpec} {VS : VFilterSpec}
    (hS : ∀ m N P b, S.time m N P b ≤ 2 ^ 40 * (P + 1) * (N + 1) * (m + 1) * (b + 1) ^ 5)
    (hVS : ∀ m N b, VS.time m N b ≤ 2 ^ 40 * (N + 1) ^ 2 * (m + 1) * (b + 1) ^ 4)
    {k m s L L'' K NV'' : ℕ} (hm : m ≤ X) (hK : K ≤ X) (hk : k + 2 ≤ X) (hp : 2 ^ (k + 2) ≤ X)
    (hs : s + 1 ≤ X) (hL : k + m + L + 1 ≤ 8 * X) (hL'' : k + m + L'' + 1 ≤ 8 * X)
    (hNV : NV'' ≤ X) :
    TopW.time S VS k m s L L'' K NV'' ≤ 2 ^ 58 * X ^ 11 := by
  have h1 := indep_le_X hs
  have h2 : OutW.time 0 m = 12 := by unfold OutW.time; ring
  have h3 := lll_le_X hL
  have h4 := lll_le_X hL''
  have h5 : ConstsW.time m ≤ 45 * X := by unfold ConstsW.time; omega
  have h6 := v1_le_X hX hm hK
  have h7 := levels_le_X hX hS hVS hm hK hk hp
  have h8 := out_le_X hX hNV hm
  have e1 : X ^ 1 ≤ X ^ 11 := pow_le_X hX (by norm_num)
  have e2 : X ^ 2 ≤ X ^ 11 := pow_le_X hX (by norm_num)
  have e3 : X ^ 3 ≤ X ^ 11 := pow_le_X hX (by norm_num)
  have e9 : X ^ 9 ≤ X ^ 11 := pow_le_X hX (by norm_num)
  have e0 : 1 ≤ X ^ 11 := Nat.one_le_pow _ _ hX
  rw [pow_one] at e1
  unfold TopW.time TopW.mainTime; omega

/-- **The cell bound of `TopW` at `X`.** -/
theorem top_alloc_le_X (hX : 1 ≤ X) {S : CvppSpec} {VS : VFilterSpec}
    (hS : ∀ m N P b, S.time m N P b ≤ 2 ^ 40 * (P + 1) * (N + 1) * (m + 1) * (b + 1) ^ 5)
    (hVS : ∀ m N b, VS.time m N b ≤ 2 ^ 40 * (N + 1) ^ 2 * (m + 1) * (b + 1) ^ 4)
    {k m s L L'' K NV'' : ℕ} (hm : m ≤ X) (hK : K ≤ X) (hk : k + 2 ≤ X) (hp : 2 ^ (k + 2) ≤ X)
    (hs : s + 1 ≤ X) (hL : k + m + L + 1 ≤ 8 * X) (hL'' : k + m + L'' + 1 ≤ 8 * X)
    (hNV : NV'' ≤ X) :
    TopW.alloc S VS k m s L L'' K NV'' ≤ 2 ^ 58 * X ^ 11 := by
  have h1 := indep_le_X hs
  have h2 : OutW.time 0 m = 12 := by unfold OutW.time; ring
  have h3 := lllAlloc_le_X hL
  have h4 := lllAlloc_le_X hL''
  have h5 := v1_alloc_le_time m K
  have h6 := v1_le_X hX hm hK
  have h7 := levels_alloc_le_time S VS m k K
  have h8 := levels_le_X hX hS hVS hm hK hk hp
  have h9 := out_le_X hX hNV hm
  have h10 : 3 * (k * (k - 1)) * L'' ≤ 3 * (X * X) * (8 * X) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))) (by omega)
  have e10 : 3 * (X * X) * (8 * X) = 24 * X ^ 3 := by ring
  have e1 : X ^ 1 ≤ X ^ 11 := pow_le_X hX (by norm_num)
  have e2 : X ^ 2 ≤ X ^ 11 := pow_le_X hX (by norm_num)
  have e3 : X ^ 3 ≤ X ^ 11 := pow_le_X hX (by norm_num)
  have e8 : X ^ 8 ≤ X ^ 11 := pow_le_X hX (by norm_num)
  have e9 : X ^ 9 ≤ X ^ 11 := pow_le_X hX (by norm_num)
  have e0 : 1 ≤ X ^ 11 := Nat.one_le_pow _ _ hX
  rw [pow_one] at e1
  unfold TopW.alloc TopW.mainAlloc; omega

end XBounds

/-! ### The closed form -/

/-- `2^{58} X^{11} ≤ 2^{32 k} (32 (s + 1))^{32}` for `X = 2^{k+6} (s + 1)²`. -/
theorem pow_X_le_cited (k s : ℕ) :
    2 ^ 58 * (2 ^ (k + 6) * (s + 1) ^ 2) ^ 11 ≤ citedExpPolyBound 32 k s := by
  unfold citedExpPolyBound
  calc 2 ^ 58 * (2 ^ (k + 6) * (s + 1) ^ 2) ^ 11 = 2 ^ (11 * k + 124) * (s + 1) ^ 22 := by ring
    _ ≤ 2 ^ (32 * k + 160) * (s + 1) ^ 32 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_le_pow_right (by omega) (by norm_num))
    _ = 2 ^ (32 * k) * (32 * (s + 1)) ^ 32 := by ring

/-- **The global bound** `2 Qbd k N < 2^{16 (s + 1)²}` for `k ≤ s` and `1 ≤ N ≤ 4^s`. -/
theorem two_Qbd_lt {k N s : ℕ} (hk : k ≤ s) (hNs : N ≤ 4 ^ s) :
    2 * Qbd k N < 2 ^ (16 * (s + 1) ^ 2) := by
  unfold Qbd Ebd
  have h1 : (k + 4) ^ 2 ≤ 2 ^ (2 * s + 8) := by
    have h : k + 4 < 2 ^ (k + 4) := Nat.lt_two_pow_self
    calc (k + 4) ^ 2 ≤ (2 ^ (k + 4)) ^ 2 := Nat.pow_le_pow_left h.le 2
      _ = 2 ^ (2 * k + 8) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (2 * s + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (k + 4) ≤ 2 ^ (s + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (k - 1) * N ≤ 2 ^ (3 * s) := by
    calc 2 ^ (k - 1) * N ≤ 2 ^ (k - 1) * 4 ^ s := Nat.mul_le_mul_left _ hNs
      _ = 2 ^ (k - 1 + 2 * s) := by
          rw [pow_add, pow_mul]; norm_num
      _ ≤ 2 ^ (3 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : (2 ^ (k - 1) * N) ^ (k + 1) ≤ 2 ^ (3 * s * (s + 1)) := by
    calc (2 ^ (k - 1) * N) ^ (k + 1) ≤ (2 ^ (3 * s)) ^ (k + 1) := Nat.pow_le_pow_left h3 _
      _ ≤ (2 ^ (3 * s)) ^ (s + 1) :=
          Nat.pow_le_pow_right (Nat.one_le_two_pow) (by omega)
      _ = 2 ^ (3 * s * (s + 1)) := by rw [← pow_mul]
  calc 2 * ((k + 4) ^ 2 * 2 ^ (k + 4) * (2 ^ (k - 1) * N) ^ (k + 1))
      ≤ 2 * (2 ^ (2 * s + 8) * 2 ^ (s + 4) * 2 ^ (3 * s * (s + 1))) := by gcongr
    _ = 2 ^ (3 * s * (s + 1) + 3 * s + 13) := by
        rw [← pow_add, ← pow_add, ← pow_succ']; congr 1; ring
    _ < 2 ^ (16 * (s + 1) ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

end ShortestVectorLIP.WordRAM.MV13W
