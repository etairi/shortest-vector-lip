import ShortestVectorLIP.WordRAM.Factoring.HenselW3

/-!
# The Hensel lift of [LLL82, (3.3)] on the word RAM, IV: monotonicity of the step costs

This file proves that the costs of the three parts of a Hensel step (`HenselEW`, `HenselABW`,
`HenselUpdW`) are monotone in the lengths of the lists involved, so that one bound at the maximal
lengths `2 N`, `N` (`henselStep_lengths`) covers every step of the lift (`HenselLiftW`,
`HenselW5.lean`).
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

namespace HenselW

/-- The cost of the product over `ℤ` is monotone in the lengths. -/
theorem mulZ_time_mono {La La' Lb Lb' Ka Kb : ℕ} (ha : La ≤ La') (hb : Lb ≤ Lb') :
    MulZ.time La Lb Ka Kb ≤ MulZ.time La' Lb' Ka Kb := by
  unfold MulZ.time MulZ.stepTime MulZ.bitBound
  have h1 := AxpyZ.time_mono (show La + Lb + 1 ≤ La' + Lb' + 1 by omega) (le_refl 0)
    (show Ka + Kb + La ≤ Ka + Kb + La' by omega) (le_refl 1)
  have h2 := AxpyZ.time_mono (show La + Lb + 1 ≤ La' + Lb' + 1 by omega)
    (show Ka + Kb + La ≤ Ka + Kb + La' by omega) (le_refl Kb) (le_refl Ka)
  have := Nat.mul_le_mul ha (show AxpyZ.time (La + Lb + 1) 0 (Ka + Kb + La) 1 +
      AxpyZ.time (La + Lb + 1) (Ka + Kb + La) Kb Ka + 28 + 2 ≤
    AxpyZ.time (La' + Lb' + 1) 0 (Ka + Kb + La') 1 +
      AxpyZ.time (La' + Lb' + 1) (Ka + Kb + La') Kb Ka + 28 + 2 by omega)
  omega

/-- The allocation of the product over `ℤ` is monotone in the lengths. -/
theorem mulZ_alloc_mono {La La' Lb Lb' Ka Kb : ℕ} (ha : La ≤ La') (hb : Lb ≤ Lb') :
    MulZ.alloc La Lb Ka Kb ≤ MulZ.alloc La' Lb' Ka Kb := by
  unfold MulZ.alloc MulZ.stepAlloc MulZ.bitBound
  have h1 := AxpyZ.alloc_mono (show La + Lb + 1 ≤ La' + Lb' + 1 by omega) (le_refl 0)
    (show Ka + Kb + La ≤ Ka + Kb + La' by omega) (le_refl 1)
  have h2 := AxpyZ.alloc_mono (show La + Lb + 1 ≤ La' + Lb' + 1 by omega)
    (show Ka + Kb + La ≤ Ka + Kb + La' by omega) (le_refl Kb) (le_refl Ka)
  have := Nat.mul_le_mul ha (show AxpyZ.alloc (La + Lb + 1) 0 (Ka + Kb + La) 1 +
      AxpyZ.alloc (La + Lb + 1) (Ka + Kb + La) Kb Ka ≤
    AxpyZ.alloc (La' + Lb' + 1) 0 (Ka + Kb + La') 1 +
      AxpyZ.alloc (La' + Lb' + 1) (Ka + Kb + La') Kb Ka by omega)
  omega

/-- The cost of the division map is monotone. -/
theorem divMapZ_time_mono' {L L' K K' Km : ℕ} (hL : L ≤ L') (hK : K ≤ K') :
    DivMapZ.time L K Km ≤ DivMapZ.time L' K' Km := by
  unfold DivMapZ.time DivMapZ.stepTime
  have h1 := intDiv_time_mono (show K + 1 ≤ K' + 1 by omega) (show K + 1 ≤ K' + 1 by omega)
    (le_refl (Km + 1))
  have := Nat.mul_le_mul hL (show IntDiv.time (K + 1) (K + 1) (Km + 1) + 19 + 2 ≤
    IntDiv.time (K' + 1) (K' + 1) (Km + 1) + 19 + 2 by omega)
  omega

/-- The allocation of the division map is monotone. -/
theorem divMapZ_alloc_mono' {L L' K K' Km : ℕ} (hL : L ≤ L') (hK : K ≤ K') :
    DivMapZ.alloc L K Km ≤ DivMapZ.alloc L' K' Km := by
  unfold DivMapZ.alloc DivMapZ.stepAlloc
  have h1 := intDiv_alloc_mono (show K + 1 ≤ K' + 1 by omega) (show K + 1 ≤ K' + 1 by omega)
    (le_refl (Km + 1))
  have := Nat.mul_le_mul hL h1
  omega

/-- The cost of the reduction modulo `p` is monotone. -/
theorem intToRes_time_mono' {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') :
    IntToRes.time L K ≤ IntToRes.time L' K' := by
  unfold IntToRes.time IntToRes.stepTime
  have h1 := intDiv_time_mono (show K + 1 ≤ K' + 1 by omega) (show K + 1 ≤ K' + 1 by omega)
    (le_refl 1)
  have := Nat.mul_le_mul hL (show IntDiv.time (K + 1) (K + 1) 1 + 18 + 2 ≤
    IntDiv.time (K' + 1) (K' + 1) 1 + 18 + 2 by omega)
  omega

/-- The allocation of the reduction modulo `p` is monotone. -/
theorem intToRes_alloc_mono' {L L' K K' : ℕ} (hL : L ≤ L') (hK : K ≤ K') :
    IntToRes.alloc L K ≤ IntToRes.alloc L' K' := by
  unfold IntToRes.alloc
  have h1 := intDiv_alloc_mono (show K + 1 ≤ K' + 1 by omega) (show K + 1 ≤ K' + 1 by omega)
    (le_refl 1)
  omega

end HenselW

/-- The cost of the error term is monotone in the lengths of `h_j` and `g_j`. -/
theorem HenselEW.time_mono {Lf Lh Lh' Lg Lg' Kf K : ℕ} (hh : Lh ≤ Lh') (hg : Lg ≤ Lg') :
    HenselEW.time Lf Lh Lg Kf K ≤ HenselEW.time Lf Lh' Lg' Kf K := by
  unfold HenselEW.time
  have hD : HenselEW.lenD Lf Lh Lg ≤ HenselEW.lenD Lf Lh' Lg' := by
    unfold HenselEW.lenD; omega
  have hM : HenselEW.bitsM Lh K ≤ HenselEW.bitsM Lh' K := by unfold HenselEW.bitsM; omega
  have hB : HenselEW.bitsD Kf Lh K ≤ HenselEW.bitsD Kf Lh' K := by
    unfold HenselEW.bitsD; omega
  have h1 := HenselW.mulZ_time_mono (Ka := K) (Kb := K) hh hg
  have h2 := AxpyZ.time_mono hD (le_refl Kf) hM (le_refl 1)
  have h3 := HenselW.divMapZ_time_mono' (Km := K) hD hB
  have h4 := HenselW.intToRes_time_mono' hD hB
  omega

/-- The allocation of the error term is monotone in the lengths of `h_j` and `g_j`. -/
theorem HenselEW.alloc_mono {Lf Lh Lh' Lg Lg' Kf K : ℕ} (hh : Lh ≤ Lh') (hg : Lg ≤ Lg') :
    HenselEW.alloc Lf Lh Lg Kf K ≤ HenselEW.alloc Lf Lh' Lg' Kf K := by
  unfold HenselEW.alloc
  have hD : HenselEW.lenD Lf Lh Lg ≤ HenselEW.lenD Lf Lh' Lg' := by
    unfold HenselEW.lenD; omega
  have hM : HenselEW.bitsM Lh K ≤ HenselEW.bitsM Lh' K := by unfold HenselEW.bitsM; omega
  have hB : HenselEW.bitsD Kf Lh K ≤ HenselEW.bitsD Kf Lh' K := by
    unfold HenselEW.bitsD; omega
  have h1 := HenselW.mulZ_alloc_mono (Ka := K) (Kb := K) hh hg
  have h2 := AxpyZ.alloc_mono hD (le_refl Kf) hM (le_refl 1)
  have h3 := HenselW.divMapZ_alloc_mono' (Km := K) hD hB
  have h4 := HenselW.intToRes_alloc_mono' hD hB
  omega

/-- The cost of the corrections is monotone in the lengths. -/
theorem HenselABW.time_mono {Le Le' Lt Lt' Lh Lh' Lg Lg' : ℕ} (he : Le ≤ Le') (ht : Lt ≤ Lt')
    (hh : Lh ≤ Lh') (hg : Lg ≤ Lg') :
    HenselABW.time Le Lt Lh Lg ≤ HenselABW.time Le' Lt' Lh' Lg' := by
  unfold HenselABW.time
  have hS : HenselABW.sLen Le Lt Lg ≤ HenselABW.sLen Le' Lt' Lg' := by
    unfold HenselABW.sLen; omega
  have h1 := MulRes.time_mono ht he
  have h2 := ModMonicRes.time_mono (show Lt + Le ≤ Lt' + Le' by omega) hh
  have h3 := MulRes.time_mono (show Lt + Le ≤ Lt' + Le' by omega) hg
  have h4 := DivModMonicRes.time_mono hS hh
  omega

/-- The allocation of the corrections is monotone in the lengths. -/
theorem HenselABW.alloc_mono {Le Le' Lt Lt' Lg Lg' : ℕ} (he : Le ≤ Le') (ht : Lt ≤ Lt')
    (hg : Lg ≤ Lg') : HenselABW.alloc Le Lt Lg ≤ HenselABW.alloc Le' Lt' Lg' := by
  unfold HenselABW.alloc
  have hS : HenselABW.sLen Le Lt Lg ≤ HenselABW.sLen Le' Lt' Lg' := by
    unfold HenselABW.sLen; omega
  have h1 := MulRes.alloc_mono ht he
  have h2 := ModMonicRes.alloc_mono (show Lt + Le ≤ Lt' + Le' by omega)
  have h3 := MulRes.alloc_mono (show Lt + Le ≤ Lt' + Le' by omega) hg
  have h4 := DivModMonicRes.alloc_mono hS
  omega

/-- The cost of the update is monotone in the lengths. -/
theorem HenselUpdW.time_mono {Lh Lh' Lg Lg' La La' Lb Lb' K Kp : ℕ} (hh : Lh ≤ Lh')
    (hg : Lg ≤ Lg') (ha : La ≤ La') (hb : Lb ≤ Lb') :
    HenselUpdW.time Lh Lg La Lb K Kp ≤ HenselUpdW.time Lh' Lg' La' Lb' K Kp := by
  unfold HenselUpdW.time
  have h1 := OfRes.time_mono ha
  have h2 := OfRes.time_mono hb
  have h3 := AxpyZ.time_mono (show max Lh La ≤ max Lh' La' by omega) (le_refl K) (le_refl Kp)
    (le_refl K)
  have h4 := AxpyZ.time_mono (show max Lg Lb ≤ max Lg' Lb' by omega) (le_refl K) (le_refl Kp)
    (le_refl K)
  omega

/-- The allocation of the update is monotone in the lengths. -/
theorem HenselUpdW.alloc_mono {Lh Lh' Lg Lg' La La' Lb Lb' K Kp : ℕ} (hh : Lh ≤ Lh')
    (hg : Lg ≤ Lg') (ha : La ≤ La') (hb : Lb ≤ Lb') :
    HenselUpdW.alloc Lh Lg La Lb K Kp ≤ HenselUpdW.alloc Lh' Lg' La' Lb' K Kp := by
  unfold HenselUpdW.alloc OfRes.alloc
  have h3 := AxpyZ.alloc_mono (show max Lh La ≤ max Lh' La' by omega) (le_refl K) (le_refl Kp)
    (le_refl K)
  have h4 := AxpyZ.alloc_mono (show max Lg Lb ≤ max Lg' Lb' by omega) (le_refl K) (le_refl Kp)
    (le_refl K)
  omega

end ShortestVectorLIP.WordRAM
