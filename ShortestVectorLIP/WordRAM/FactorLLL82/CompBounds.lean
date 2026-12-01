import ShortestVectorLIP.WordRAM.FactorLLL82.SqfDecomp
import ShortestVectorLIP.WordRAM.Factoring.HenselW7
import ShortestVectorLIP.WordRAM.Factoring.BerlekampW13
import ShortestVectorLIP.WordRAM.Factoring.FactorGlueW2
import ShortestVectorLIP.WordRAM.Factoring.SmallPrimeW
import ShortestVectorLIP.WordRAM.LLL.LLLW12

/-!
# Closed forms of the costs of the word-RAM tools of [LLL82]

The word-RAM implementation of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82]
(`WordRAM/FactorLLL82/`) calls tools whose instruction and cell bounds are explicit compositions
of the bounds of the multi-word arithmetic: integer lists (`TrimZ`, `AxpyZ`, `MulZ`, `DivExactZW`,
`PrimPartZW`, `DerivW`), the resultant (`DiscrResAbsW`), the gcd (`GcdRowW`, `GcdPrimW`), the
conversions to `𝔽ₚ` (`ToZModW`, `HenselCofactorW`, `DvdMonicTestW`) and the Hensel lift
(`HenselLiftW`). This file bounds each of them, when all its size parameters are at most `S`, by
a single monomial `A (S + 1)^d` with explicit numerals `A` and `d` (monotonicity, then the bound
at `S`, a polynomial with nonnegative coefficients whose sum is at most `A`). No numbered
statement of the paper is proved here.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open ShortestVectorLIP.Factoring

namespace FacBounds

/-! ### Integer lists -/

theorem trimZ_time_le {L S : ℕ} (hL : L ≤ S) : TrimZ.time L ≤ 34 * (S + 1) := by
  unfold TrimZ.time; omega

theorem trimList_time_le {L S : ℕ} (hL : L ≤ S) : TrimListW.time L ≤ 73 * (S + 1) := by
  simp only [TrimListW.time, TrimZ.time, TakeW.time]; omega

theorem deriv_time_le {L K S : ℕ} (hL : L ≤ S) (hK : K ≤ S) :
    DerivW.time L K ≤ 269 * (S + 1) ^ 2 := by
  calc DerivW.time L K ≤ DerivW.time S S := DerivW.time_mono hL hK
    _ ≤ 269 * (S + 1) ^ 2 := by
      simp only [DerivW.time, DerivW.stepTime, IntMul.time]; ring_nf; omega

theorem deriv_alloc_le {L K S : ℕ} (hL : L ≤ S) (hK : K ≤ S) :
    DerivW.alloc L K ≤ 14 * (S + 1) ^ 2 := by
  calc DerivW.alloc L K ≤ DerivW.alloc S S := DerivW.alloc_mono hL hK
    _ ≤ 14 * (S + 1) ^ 2 := by
      simp only [DerivW.alloc, DerivW.stepAlloc]; ring_nf; omega

theorem primPart_time_le {L K S : ℕ} (hL : L ≤ S) (hK : K ≤ S) :
    PrimPartZW.time L K ≤ 6484 * (S + 1) ^ 3 := by
  calc PrimPartZW.time L K ≤ PrimPartZW.time S S := GcdPrimW.primPart_time_mono hL hK
    _ ≤ 6484 * (S + 1) ^ 3 := by
      simp only [PrimPartZW.time, PrimPartZW.stepTime, NatGcd.time, TrimZ.time, IntOfNat.time,
        DivMapZ.time, DivMapZ.stepTime, IntDiv.time]
      ring_nf; omega

theorem primPart_alloc_le {L K S : ℕ} (hL : L ≤ S) (hK : K ≤ S) :
    PrimPartZW.alloc L K ≤ 156 * (S + 1) ^ 3 := by
  calc PrimPartZW.alloc L K ≤ PrimPartZW.alloc S S := GcdPrimW.primPart_alloc_mono hL hK
    _ ≤ 156 * (S + 1) ^ 3 := by
      simp only [PrimPartZW.alloc, PrimPartZW.stepAlloc, NatGcd.alloc, IntOfNat.alloc,
        DivMapZ.alloc, DivMapZ.stepAlloc, IntDiv.alloc]
      ring_nf; omega

theorem axpy_time_le {L a b c S : ℕ} (hL : L ≤ S) (ha : a ≤ S) (hb : b ≤ S) (hc : c ≤ S) :
    AxpyZ.time L a b c ≤ 451 * (S + 1) ^ 3 := by
  calc AxpyZ.time L a b c ≤ AxpyZ.time S S S S := AxpyZ.time_mono hL ha hb hc
    _ ≤ 451 * (S + 1) ^ 3 := by
      simp only [AxpyZ.time, AxpyZ.stepTime, IntMul.time, IntAdd.time]; ring_nf; omega

theorem axpy_alloc_le {L a b c S : ℕ} (hL : L ≤ S) (ha : a ≤ S) (hb : b ≤ S) (hc : c ≤ S) :
    AxpyZ.alloc L a b c ≤ 17 * (S + 1) ^ 2 := by
  calc AxpyZ.alloc L a b c ≤ AxpyZ.alloc S S S S := AxpyZ.alloc_mono hL ha hb hc
    _ ≤ 17 * (S + 1) ^ 2 := by
      simp only [AxpyZ.alloc, AxpyZ.stepAlloc, IntMul.alloc, IntAdd.alloc, max_def]
      split_ifs <;> ring_nf <;> omega

theorem mul_time_le {La Lb Ka Kb S : ℕ} (ha : La ≤ S) (hb : Lb ≤ S) (hKa : Ka ≤ S)
    (hKb : Kb ≤ S) : MulZ.time La Lb Ka Kb ≤ 3194 * (S + 1) ^ 4 := by
  calc MulZ.time La Lb Ka Kb ≤ MulZ.time S S S S := by
        simp only [MulZ.time, MulZ.stepTime, MulZ.bitBound, AxpyZ.time, AxpyZ.stepTime,
          IntMul.time, IntAdd.time]
        gcongr
    _ ≤ 3194 * (S + 1) ^ 4 := by
      simp only [MulZ.time, MulZ.stepTime, MulZ.bitBound, AxpyZ.time, AxpyZ.stepTime,
        IntMul.time, IntAdd.time]
      ring_nf; omega

theorem mul_alloc_le {La Lb Ka Kb S : ℕ} (ha : La ≤ S) (hb : Lb ≤ S) (hKa : Ka ≤ S)
    (hKb : Kb ≤ S) : MulZ.alloc La Lb Ka Kb ≤ 106 * (S + 1) ^ 3 := by
  calc MulZ.alloc La Lb Ka Kb ≤ MulZ.alloc S S S S := by
        simp only [MulZ.alloc, MulZ.stepAlloc, MulZ.bitBound, AxpyZ.alloc, AxpyZ.stepAlloc,
          IntMul.alloc, IntAdd.alloc]
        gcongr
    _ ≤ 106 * (S + 1) ^ 3 := by
      simp only [MulZ.alloc, MulZ.stepAlloc, MulZ.bitBound, AxpyZ.alloc, AxpyZ.stepAlloc,
        IntMul.alloc, IntAdd.alloc, max_def]
      split_ifs <;> ring_nf <;> omega

theorem divExact_time_le {Lf Lg Kf Kg S : ℕ} (h1 : Lf ≤ S) (h2 : Lg ≤ S) (h3 : Kf ≤ S)
    (h4 : Kg ≤ S) : DivExactZW.time Lf Lg Kf Kg ≤ 4279 * (S + 1) ^ 5 := by
  calc DivExactZW.time Lf Lg Kf Kg ≤ DivExactZW.time S S S S := DivExactZW.time_mono h1 h2 h3 h4
    _ ≤ 4279 * (S + 1) ^ 5 := by
      simp only [DivExactZW.time, DivExactZW.stepTime, DivExactZW.bitBound, DivExactZW.updTime,
        TrimZ.time, IntDiv.time, IntNeg.time, AxpyZ.time, AxpyZ.stepTime, IntMul.time,
        IntAdd.time]
      ring_nf; omega

theorem divExact_alloc_le {Lf Kf Kg S : ℕ} (h1 : Lf ≤ S) (h3 : Kf ≤ S) (h4 : Kg ≤ S) :
    DivExactZW.alloc Lf Kf Kg ≤ 130 * (S + 1) ^ 5 := by
  calc DivExactZW.alloc Lf Kf Kg ≤ DivExactZW.alloc S S S := DivExactZW.alloc_mono h1 h3 h4
    _ ≤ 130 * (S + 1) ^ 5 := by
      simp only [DivExactZW.alloc, DivExactZW.stepAlloc, DivExactZW.bitBound,
        DivExactZW.updAlloc, IntDiv.alloc, IntNeg.alloc, AxpyZ.alloc, AxpyZ.stepAlloc,
        IntMul.alloc, IntAdd.alloc, max_def]
      split_ifs <;> ring_nf <;> omega

/-! ### The gcd and the resultant -/

theorem gcdRow_time_le {t L K S : ℕ} (ht : t ≤ S) (hL : L ≤ S) (hK : K ≤ S) :
    GcdRowW.time t L K ≤ 91574 * (S + 1) ^ 6 := by
  calc GcdRowW.time t L K ≤ GcdRowW.time S S S := GcdRowW.time_mono ht hL hK
    _ ≤ 91574 * (S + 1) ^ 6 := by
      simp only [GcdRowW.time, GcdDegW.time, GcdDegW.stepTime, TrimZ.time, GcdTableW.time,
        BareissElimColsW.time, BareissStepW.time, BareissEntry.time, GcdRowW.extractTime]
      ring_nf; omega

theorem gcdRow_alloc_le {t L K S : ℕ} (ht : t ≤ S) (hL : L ≤ S) (hK : K ≤ S) :
    GcdRowW.alloc t L K ≤ 3324 * (S + 1) ^ 6 := by
  calc GcdRowW.alloc t L K ≤ GcdRowW.alloc S S S := GcdRowW.alloc_mono ht hL hK
    _ ≤ 3324 * (S + 1) ^ 6 := by
      simp only [GcdRowW.alloc, GcdTableW.alloc, BareissElimColsW.alloc, BareissStepW.alloc,
        BareissEntry.alloc]
      ring_nf; omega

/-- `GcdPrimW.time` is monotone. -/
theorem gcdPrim_time_mono {t t' L L' K K' : ℕ} (ht : t ≤ t') (hL : L ≤ L') (hK : K ≤ K') :
    GcdPrimW.time t L K ≤ GcdPrimW.time t' L' K' := by
  unfold GcdPrimW.time
  have h1 := GcdRowW.time_mono ht hL hK
  have h2 := GcdPrimW.primPart_time_mono (show 2 * (L + 1) ≤ 2 * (L' + 1) by omega) hK
  have h3 := GcdPrimW.trimList_time_mono (show 2 * (L + 1) ≤ 2 * (L' + 1) by omega)
  omega

/-- `GcdPrimW.alloc` is monotone. -/
theorem gcdPrim_alloc_mono {t t' L L' K K' : ℕ} (ht : t ≤ t') (hL : L ≤ L') (hK : K ≤ K') :
    GcdPrimW.alloc t L K ≤ GcdPrimW.alloc t' L' K' := by
  unfold GcdPrimW.alloc
  have h1 := GcdRowW.alloc_mono ht hL hK
  have h2 := GcdPrimW.primPart_alloc_mono (show 2 * (L + 1) ≤ 2 * (L' + 1) by omega) hK
  omega

theorem gcdPrim_time_le {t L K S : ℕ} (ht : t ≤ S) (hL : L ≤ S) (hK : K ≤ S) :
    GcdPrimW.time t L K ≤ 117367 * (S + 1) ^ 6 := by
  calc GcdPrimW.time t L K ≤ GcdPrimW.time S S S := gcdPrim_time_mono ht hL hK
    _ ≤ 117367 * (S + 1) ^ 6 := by
      simp only [GcdPrimW.time, GcdRowW.time, GcdDegW.time, GcdDegW.stepTime, TrimZ.time,
        GcdTableW.time, BareissElimColsW.time, BareissStepW.time, BareissEntry.time,
        GcdRowW.extractTime, PrimPartZW.time, PrimPartZW.stepTime, NatGcd.time, IntOfNat.time,
        DivMapZ.time, DivMapZ.stepTime, IntDiv.time, TrimListW.time, TakeW.time]
      ring_nf; omega

theorem gcdPrim_alloc_le {t L K S : ℕ} (ht : t ≤ S) (hL : L ≤ S) (hK : K ≤ S) :
    GcdPrimW.alloc t L K ≤ 3922 * (S + 1) ^ 6 := by
  calc GcdPrimW.alloc t L K ≤ GcdPrimW.alloc S S S := gcdPrim_alloc_mono ht hL hK
    _ ≤ 3922 * (S + 1) ^ 6 := by
      simp only [GcdPrimW.alloc, GcdRowW.alloc, GcdTableW.alloc, BareissElimColsW.alloc,
        BareissStepW.alloc, BareissEntry.alloc, PrimPartZW.alloc, PrimPartZW.stepAlloc,
        NatGcd.alloc, IntOfNat.alloc, DivMapZ.alloc, DivMapZ.stepAlloc, IntDiv.alloc]
      ring_nf; omega

/-- `DiscrResAbsW.time` is monotone. -/
theorem discr_time_mono {L L' K K' Kd Kd' : ℕ} (hL : L ≤ L') (hK : K ≤ K') (hKd : Kd ≤ Kd') :
    DiscrResAbsW.time L K Kd ≤ DiscrResAbsW.time L' K' Kd' := by
  unfold DiscrResAbsW.time
  have h1 : TrimZ.time L ≤ TrimZ.time L' := by unfold TrimZ.time; omega
  have h2 := DerivW.time_mono hL hK
  have h3 := ResAbsW.time_mono (show L + L ≤ L' + L' by omega) hKd
  omega

/-- `DiscrResAbsW.alloc` is monotone. -/
theorem discr_alloc_mono {L L' K K' Kd Kd' : ℕ} (hL : L ≤ L') (hK : K ≤ K') (hKd : Kd ≤ Kd') :
    DiscrResAbsW.alloc L K Kd ≤ DiscrResAbsW.alloc L' K' Kd' := by
  unfold DiscrResAbsW.alloc
  have h2 := DerivW.alloc_mono hL hK
  have h3 := ResAbsW.alloc_mono (show L + L ≤ L' + L' by omega) hKd
  omega

theorem discr_time_le {L K Kd S : ℕ} (hL : L ≤ S) (hK : K ≤ S) (hKd : Kd ≤ S) :
    DiscrResAbsW.time L K Kd ≤ 23541 * (S + 1) ^ 5 := by
  calc DiscrResAbsW.time L K Kd ≤ DiscrResAbsW.time S S S := discr_time_mono hL hK hKd
    _ ≤ 23541 * (S + 1) ^ 5 := by
      simp only [DiscrResAbsW.time, TrimZ.time, DerivW.time, DerivW.stepTime, IntMul.time,
        ResAbsW.time, SylTableW.time, BareissElimColsW.time, BareissStepW.time,
        BareissEntry.time]
      ring_nf; omega

theorem discr_alloc_le {L K Kd S : ℕ} (hL : L ≤ S) (hK : K ≤ S) (hKd : Kd ≤ S) :
    DiscrResAbsW.alloc L K Kd ≤ 876 * (S + 1) ^ 5 := by
  calc DiscrResAbsW.alloc L K Kd ≤ DiscrResAbsW.alloc S S S := discr_alloc_mono hL hK hKd
    _ ≤ 876 * (S + 1) ^ 5 := by
      simp only [DiscrResAbsW.alloc, DerivW.alloc, DerivW.stepAlloc, ResAbsW.alloc,
        SylTableW.alloc, BareissElimColsW.alloc, BareissStepW.alloc, BareissEntry.alloc]
      ring_nf; omega

/-! ### Conversions to `𝔽ₚ` -/

theorem toZMod_time_le {L K S : ℕ} (hL : L ≤ S) (hK : K ≤ S) :
    ToZModW.time L K ≤ 1130 * (S + 1) ^ 3 := by
  calc ToZModW.time L K ≤ ToZModW.time S S := ToZModW.time_mono hL hK
    _ ≤ 1130 * (S + 1) ^ 3 := by
      simp only [ToZModW.time, IntToRes.time, IntToRes.stepTime, IntDiv.time, OfRes.time]
      ring_nf; omega

theorem toZMod_alloc_le {L K S : ℕ} (hL : L ≤ S) (hK : K ≤ S) :
    ToZModW.alloc L K ≤ 43 * (S + 1) ^ 2 := by
  calc ToZModW.alloc L K ≤ ToZModW.alloc S S := ToZModW.alloc_mono hL hK
    _ ≤ 43 * (S + 1) ^ 2 := by
      simp only [ToZModW.alloc, IntToRes.alloc, IntDiv.alloc, OfRes.alloc]
      ring_nf; omega

theorem henselCof_time_le {La Lb Ka Kb S : ℕ} (ha : La ≤ S) (hb : Lb ≤ S) (hKa : Ka ≤ S)
    (hKb : Kb ≤ S) : HenselCofactorW.time La Lb Ka Kb ≤ 2518 * (S + 1) ^ 3 := by
  calc HenselCofactorW.time La Lb Ka Kb ≤ HenselCofactorW.time S S S S :=
        HenselCofactorW.time_mono ha hb hKa hKb
    _ ≤ 2518 * (S + 1) ^ 3 := by
      simp only [HenselCofactorW.time, IntToRes.time, IntToRes.stepTime, IntDiv.time,
        DivModMonicRes.time, DivModMonicRes.stepTime, TrimRes.time, OfRes.time]
      ring_nf; omega

theorem henselCof_alloc_le {La Lb Ka Kb S : ℕ} (ha : La ≤ S) (hb : Lb ≤ S) (hKa : Ka ≤ S)
    (hKb : Kb ≤ S) : HenselCofactorW.alloc La Lb Ka Kb ≤ 90 * (S + 1) ^ 2 := by
  calc HenselCofactorW.alloc La Lb Ka Kb ≤ HenselCofactorW.alloc S S S S :=
        HenselCofactorW.alloc_mono ha hb hKa hKb
    _ ≤ 90 * (S + 1) ^ 2 := by
      simp only [HenselCofactorW.alloc, IntToRes.alloc, IntDiv.alloc, DivModMonicRes.alloc,
        DivModMonicRes.stepAlloc, OfRes.alloc]
      ring_nf; omega

theorem dvdMonic_time_le {La Lq K S : ℕ} (ha : La ≤ S) (hq : Lq ≤ S) (hK : K ≤ S) :
    DvdMonicTestW.time La Lq K ≤ 1520 * (S + 1) ^ 3 := by
  calc DvdMonicTestW.time La Lq K ≤ DvdMonicTestW.time S S S :=
        DvdMonicTestW.time_mono ha hq hK
    _ ≤ 1520 * (S + 1) ^ 3 := by
      simp only [DvdMonicTestW.time, ZModToRes.time, IntToRes.time, IntToRes.stepTime,
        IntDiv.time, ModMonicRes.time, DivModMonicRes.time, DivModMonicRes.stepTime,
        TrimRes.time]
      ring_nf; omega

theorem dvdMonic_alloc_le {La Lq K S : ℕ} (ha : La ≤ S) (hq : Lq ≤ S) (hK : K ≤ S) :
    DvdMonicTestW.alloc La Lq K ≤ 51 * (S + 1) ^ 2 := by
  calc DvdMonicTestW.alloc La Lq K ≤ DvdMonicTestW.alloc S S S :=
        DvdMonicTestW.alloc_mono ha hq hK
    _ ≤ 51 * (S + 1) ^ 2 := by
      simp only [DvdMonicTestW.alloc, IntToRes.alloc, IntDiv.alloc, ModMonicRes.alloc,
        DivModMonicRes.alloc, DivModMonicRes.stepAlloc]
      ring_nf; omega

/-! ### The Hensel lift -/

theorem hensel_time_le {Lf Lh Lg k p Kf Kh Kp S : ℕ} (h1 : Lf ≤ S) (h2 : Lh ≤ S) (h3 : Lg ≤ S)
    (h4 : k ≤ S) (h5 : p ≤ S) (h6 : Kf ≤ S) (h7 : Kh ≤ S) (h8 : Kp ≤ S) :
    HenselLiftW.time Lf Lh Lg k p Kf Kh Kp ≤ 185070 * (S + 1) ^ 7 := by
  calc HenselLiftW.time Lf Lh Lg k p Kf Kh Kp ≤
        HenselLiftW.setupTime S S S S +
          S * (HenselLiftW.stepTime S (S + S + S) S (S * S) S + 2) + 100 := by
        simp only [HenselLiftW.time, HenselLiftW.setupTime, HenselLiftW.stepTime, TrimZ.time,
          IntToRes.time, IntToRes.stepTime, IntDiv.time, InvModFRes.time, InvModFRes.stepTime,
          DivModFRes.time, DivModMonicRes.time, DivModMonicRes.stepTime, TrimRes.time,
          MulRes.time, MulRes.stepTime, ModMonicRes.time, OfRes.time, HenselEW.time,
          HenselEW.lenD, HenselEW.bitsM, HenselEW.bitsD, MulZ.time, MulZ.stepTime,
          MulZ.bitBound, AxpyZ.time, AxpyZ.stepTime, IntMul.time, IntAdd.time, DivMapZ.time,
          DivMapZ.stepTime, HenselABW.time, HenselABW.sLen, HenselUpdW.time]
        gcongr
        omega
    _ ≤ 185070 * (S + 1) ^ 7 := by
      simp only [HenselLiftW.setupTime, HenselLiftW.stepTime, TrimZ.time, IntToRes.time,
        IntToRes.stepTime, IntDiv.time, InvModFRes.time, InvModFRes.stepTime, DivModFRes.time,
        DivModMonicRes.time, DivModMonicRes.stepTime, TrimRes.time, MulRes.time,
        MulRes.stepTime, ModMonicRes.time, OfRes.time, HenselEW.time, HenselEW.lenD,
        HenselEW.bitsM, HenselEW.bitsD, MulZ.time, MulZ.stepTime, MulZ.bitBound, AxpyZ.time,
        AxpyZ.stepTime, IntMul.time, IntAdd.time, DivMapZ.time, DivMapZ.stepTime,
        HenselABW.time, HenselABW.sLen, HenselUpdW.time, max_def]
      split_ifs <;> ring_nf <;> omega

theorem hensel_alloc_le {Lf Lh Lg k Kf Kh Kp S : ℕ} (h1 : Lf ≤ S) (h2 : Lh ≤ S) (h3 : Lg ≤ S)
    (h4 : k ≤ S) (h6 : Kf ≤ S) (h7 : Kh ≤ S) (h8 : Kp ≤ S) :
    HenselLiftW.alloc Lf Lh Lg k Kf Kh Kp ≤ 3860 * (S + 1) ^ 6 := by
  calc HenselLiftW.alloc Lf Lh Lg k Kf Kh Kp ≤
        HenselLiftW.setupAlloc S S S + S * HenselLiftW.stepAlloc S (S + S + S) S (S * S) S := by
        simp only [HenselLiftW.alloc, HenselLiftW.setupAlloc, HenselLiftW.stepAlloc,
          IntToRes.alloc, IntDiv.alloc, InvModFRes.alloc, InvModFRes.stepAlloc,
          DivModFRes.alloc, DivModMonicRes.alloc, DivModMonicRes.stepAlloc, MulRes.alloc,
          MulRes.stepAlloc, ModMonicRes.alloc, OfRes.alloc, HenselEW.alloc, HenselEW.lenD,
          HenselEW.bitsM, HenselEW.bitsD, MulZ.alloc, MulZ.stepAlloc, MulZ.bitBound,
          AxpyZ.alloc, AxpyZ.stepAlloc, IntMul.alloc, IntAdd.alloc, DivMapZ.alloc,
          DivMapZ.stepAlloc, HenselABW.alloc, HenselABW.sLen, HenselUpdW.alloc]
        gcongr
        omega
    _ ≤ 3860 * (S + 1) ^ 6 := by
      simp only [HenselLiftW.setupAlloc, HenselLiftW.stepAlloc, IntToRes.alloc, IntDiv.alloc,
        InvModFRes.alloc, InvModFRes.stepAlloc, DivModFRes.alloc, DivModMonicRes.alloc,
        DivModMonicRes.stepAlloc, MulRes.alloc, MulRes.stepAlloc, ModMonicRes.alloc,
        OfRes.alloc, HenselEW.alloc, HenselEW.lenD, HenselEW.bitsM, HenselEW.bitsD, MulZ.alloc,
        MulZ.stepAlloc, MulZ.bitBound, AxpyZ.alloc, AxpyZ.stepAlloc, IntMul.alloc, IntAdd.alloc,
        DivMapZ.alloc, DivMapZ.stepAlloc, HenselABW.alloc, HenselABW.sLen, HenselUpdW.alloc,
        max_def]
      split_ifs <;> ring_nf <;> omega

end FacBounds

end ShortestVectorLIP.WordRAM
