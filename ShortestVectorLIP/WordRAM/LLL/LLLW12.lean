import ShortestVectorLIP.WordRAM.LLL.LLLW11

/-!
# The integral reduction algorithm on the word RAM, XII: the bounds in closed form

The instruction and cell bounds of `LLLIntW.exec` are polynomial in `n + m + L`, for `n` rows,
`m` columns and `L = ⌊log₂ (maxNormSq z)⌋ + 1`:

* `LLLIntW.time_le`: `time n m L ≤ 2^20 (n + m + L + 1)^9`;
* `LLLIntW.alloc_le`: `alloc n m L ≤ 2^14 (n + m + L + 1)^8`.

Both bounds are monotone in `n`, `m`, `L` (`timeGen_mono`, `allocGen_mono`, with `n − 1` replaced
by a free parameter), and at `n = m = L = n − 1 = S` they are explicit polynomials in `S`
(`timeGen_self`, `allocGen_self`) whose coefficients sum to `1016935 ≤ 2^20` and
`14434 ≤ 2^14`. It proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM ShortestVectorLIP.LLL

namespace LLLIntW

/-- `time` with `n − 1` replaced by a free parameter `p`. -/
def timeGen (n m L p : ℕ) : ℕ :=
  tablesTime n m + boundTime n m L + LLLInitW.time n m L (4 * n * L) +
    (n + 3 * (n * p) * L) * (LLLStepW.time n m (4 * n * L) + 17) + 20

/-- `alloc` with `n − 1` replaced by a free parameter `p`. -/
def allocGen (n m L p : ℕ) : ℕ :=
  tablesAlloc n m + LLLMaxNormW.alloc n m L + LLLInitW.alloc n m L (4 * n * L) +
    (n + 3 * (n * p) * L) * LLLStepW.alloc n m (4 * n * L)

/-- The instruction bound is monotone. -/
theorem timeGen_mono {n m L p n' m' L' p' : ℕ} (hn : n ≤ n') (hm : m ≤ m') (hL : L ≤ L')
    (hp : p ≤ p') : timeGen n m L p ≤ timeGen n' m' L' p' := by
  simp only [timeGen, tablesTime, boundTime, LLLInitW.time, LLLInitW.colTime, LLLVec.time,
    LLLVec.cellTime, LLLRecW.time, BareissEntry.time, LLLStepW.time, LLLRedW.time,
    LLLRedW.headTime, LLLRedW.roundTime, LLLRedW.rowsTime, LLLLovaszW.time, LLLSwapStepW.time,
    LLLSwapStepW.prepTime, IntNeg.time, LLLTailW.time, LLLSwapW.time, LLLMaxNormW.time,
    IntCmp.time, NatBitLen.time]
  gcongr

/-- The cell bound is monotone. -/
theorem allocGen_mono {n m L p n' m' L' p' : ℕ} (hn : n ≤ n') (hm : m ≤ m') (hL : L ≤ L')
    (hp : p ≤ p') : allocGen n m L p ≤ allocGen n' m' L' p' := by
  simp only [allocGen, tablesAlloc, LLLMaxNormW.alloc, LLLVec.alloc, LLLVec.cellAlloc,
    LLLInitW.alloc, LLLInitW.colAlloc, LLLRecW.alloc, BareissEntry.alloc, LLLStepW.alloc,
    LLLRedW.alloc, LLLRedW.roundAlloc, LLLRedW.rowsAlloc, LLLLovaszW.alloc, LLLSwapStepW.alloc,
    LLLTailW.alloc]
  gcongr

/-- The instruction bound at `n = m = L = p = S`. -/
theorem timeGen_self (S : ℕ) : timeGen S S S S =
    14400 * S ^ 9 + 132000 * S ^ 8 + 215200 * S ^ 7 + 186000 * S ^ 6 + 241164 * S ^ 5 +
      90903 * S ^ 4 + 106090 * S ^ 3 + 14814 * S ^ 2 + 16212 * S + 152 := by
  simp only [timeGen, tablesTime, boundTime, LLLInitW.time, LLLInitW.colTime, LLLVec.time,
    LLLVec.cellTime, LLLRecW.time, BareissEntry.time, LLLStepW.time, LLLRedW.time,
    LLLRedW.headTime, LLLRedW.roundTime, LLLRedW.rowsTime, LLLLovaszW.time, LLLSwapStepW.time,
    LLLSwapStepW.prepTime, IntNeg.time, LLLTailW.time, LLLSwapW.time, LLLMaxNormW.time,
    IntCmp.time, NatBitLen.time]
  ring

/-- The cell bound at `n = m = L = p = S`. -/
theorem allocGen_self (S : ℕ) : allocGen S S S S =
    2880 * S ^ 8 + 2200 * S ^ 7 + 3472 * S ^ 6 + 2774 * S ^ 5 + 1473 * S ^ 4 + 1223 * S ^ 3 +
      225 * S ^ 2 + 176 * S + 11 := by
  simp only [allocGen, tablesAlloc, LLLMaxNormW.alloc, LLLVec.alloc, LLLVec.cellAlloc,
    LLLInitW.alloc, LLLInitW.colAlloc, LLLRecW.alloc, BareissEntry.alloc, LLLStepW.alloc,
    LLLRedW.alloc, LLLRedW.roundAlloc, LLLRedW.rowsAlloc, LLLLovaszW.alloc, LLLSwapStepW.alloc,
    LLLTailW.alloc]
  ring

/-- `S^k ≤ S^e` for `1 ≤ S` and `k ≤ e`. -/
private theorem pow_le_pow_of_one_le {S : ℕ} (hS : 1 ≤ S) {k e : ℕ} (hk : k ≤ e) :
    S ^ k ≤ S ^ e :=
  Nat.pow_le_pow_right hS hk

/-- **The instruction bound in closed form**: `time n m L ≤ 2^20 (n + m + L + 1)^9`. -/
theorem time_le (n m L : ℕ) : time n m L ≤ 2 ^ 20 * (n + m + L + 1) ^ 9 := by
  obtain ⟨S, hS⟩ : ∃ S, n + m + L + 1 = S := ⟨_, rfl⟩
  have h1 : 1 ≤ S := by omega
  have e0 : S ^ 0 ≤ S ^ 9 := pow_le_pow_of_one_le h1 (by norm_num)
  have e1 : S ^ 1 ≤ S ^ 9 := pow_le_pow_of_one_le h1 (by norm_num)
  have e2 : S ^ 2 ≤ S ^ 9 := pow_le_pow_of_one_le h1 (by norm_num)
  have e3 : S ^ 3 ≤ S ^ 9 := pow_le_pow_of_one_le h1 (by norm_num)
  have e4 : S ^ 4 ≤ S ^ 9 := pow_le_pow_of_one_le h1 (by norm_num)
  have e5 : S ^ 5 ≤ S ^ 9 := pow_le_pow_of_one_le h1 (by norm_num)
  have e6 : S ^ 6 ≤ S ^ 9 := pow_le_pow_of_one_le h1 (by norm_num)
  have e7 : S ^ 7 ≤ S ^ 9 := pow_le_pow_of_one_le h1 (by norm_num)
  have e8 : S ^ 8 ≤ S ^ 9 := pow_le_pow_of_one_le h1 (by norm_num)
  rw [pow_zero] at e0
  rw [pow_one] at e1
  rw [hS]
  calc time n m L = timeGen n m L (n - 1) := rfl
    _ ≤ timeGen S S S S := timeGen_mono (by omega) (by omega) (by omega) (by omega)
    _ = 14400 * S ^ 9 + 132000 * S ^ 8 + 215200 * S ^ 7 + 186000 * S ^ 6 + 241164 * S ^ 5 +
        90903 * S ^ 4 + 106090 * S ^ 3 + 14814 * S ^ 2 + 16212 * S + 152 := timeGen_self S
    _ ≤ 2 ^ 20 * S ^ 9 := by norm_num; omega

/-- **The cell bound in closed form**: `alloc n m L ≤ 2^14 (n + m + L + 1)^8`. -/
theorem alloc_le (n m L : ℕ) : alloc n m L ≤ 2 ^ 14 * (n + m + L + 1) ^ 8 := by
  obtain ⟨S, hS⟩ : ∃ S, n + m + L + 1 = S := ⟨_, rfl⟩
  have h1 : 1 ≤ S := by omega
  have e0 : S ^ 0 ≤ S ^ 8 := pow_le_pow_of_one_le h1 (by norm_num)
  have e1 : S ^ 1 ≤ S ^ 8 := pow_le_pow_of_one_le h1 (by norm_num)
  have e2 : S ^ 2 ≤ S ^ 8 := pow_le_pow_of_one_le h1 (by norm_num)
  have e3 : S ^ 3 ≤ S ^ 8 := pow_le_pow_of_one_le h1 (by norm_num)
  have e4 : S ^ 4 ≤ S ^ 8 := pow_le_pow_of_one_le h1 (by norm_num)
  have e5 : S ^ 5 ≤ S ^ 8 := pow_le_pow_of_one_le h1 (by norm_num)
  have e6 : S ^ 6 ≤ S ^ 8 := pow_le_pow_of_one_le h1 (by norm_num)
  have e7 : S ^ 7 ≤ S ^ 8 := pow_le_pow_of_one_le h1 (by norm_num)
  rw [pow_zero] at e0
  rw [pow_one] at e1
  rw [hS]
  calc alloc n m L = allocGen n m L (n - 1) := rfl
    _ ≤ allocGen S S S S := allocGen_mono (by omega) (by omega) (by omega) (by omega)
    _ = 2880 * S ^ 8 + 2200 * S ^ 7 + 3472 * S ^ 6 + 2774 * S ^ 5 + 1473 * S ^ 4 +
        1223 * S ^ 3 + 225 * S ^ 2 + 176 * S + 11 := allocGen_self S
    _ ≤ 2 ^ 14 * S ^ 8 := by norm_num; omega

end LLLIntW

end ShortestVectorLIP.WordRAM
