import ShortestVectorLIP.WordRAM.IQS.MainLoopW
import ShortestVectorLIP.WordRAM.IQS.CoeffsOfPre

/-!
# [IQS18] on the word RAM, XXIII: closed forms of the main loop's costs, I

The costs of the routines of the main loop of [IQS18] Thm. 1.5 (`MainLoopW.lean` and below) in closed form, at one
**scale** `U ≥ 1`: every dimension is below `U` (`p + 1 ≤ U`, …), the blow-up sizes are at most `U` or `U²`, and the bit
and height bounds are those of the main loop on `squarePad A` (`U = s + 1`, `s = intMatFamilySize A`):
`β + 1 ≤ 257 U¹³` (`β = iqsRoundBits s`), `b + 1 ≤ 5 U`, `K + 1 ≤ 10 U` and `h + 1 ≤ 17 U¹⁰`. Each bound is a monomial
`c · U^e` (or a sum of such monomials, one for the contract `IncRankSpec`/`RegularizeSpec` and one for the rest), so
that the exponent of a sum is the maximum of the exponents of its terms. A single base for all parameters would add up
their exponents (`β ≈ U¹³`), and a multi-parameter monomial would multiply the profiles of different terms. It proves
no numbered lemma of the paper.

* The contracts at the scale: `IncRankSpec.time_le_loop` (`IR.time … ≤ IR.loopK · U^IR.loopE`, with
  `IR.loopE = eP + eMN + eD + eDp + 3 eK + 13 eB`) and `RegularizeSpec.time_le_loop` (`RG.time … ≤ RG.loopK · U^RG.loopE`,
  `RG.loopE = eP + eMN + 2 eD + eR + 10 eH`).
* `CoeffTestW.time_le_pow`: `CoeffTestW.time p m n D β b ≤ 2720824462869 U⁴⁸` (and `alloc ≤ 239922475 U³⁵`) for
  `p, m, n < U` and `D ≤ U²`: the blow-up matrix dominates (`BlowupMatW.time_le`).
* `ReduceCoeffsW.time_le_pow`: `ReduceCoeffsW.time p m n D N β b ≤ 5441888848548 U⁵⁶` for moreover `N ≤ U³`
  (`p D² ≤ U⁵` coordinates, `N + 1` candidates, one test each).
* `CoeffsOfW.time_le_pow`: `CoeffsOfW.time PreImplW.spec p n d r b K ≤ 2500000000000000200 U⁶²` for `p, n, r < U`,
  `d ≤ U`: the preimage dominates (`PreImplW.time_le` with `m = (n D)² < U⁶`, `n = p D² < U⁵`).

The routines with the contracts (`ReduceBlowupW`, `RoundFinishW`, `MainRoundW`, `MainLoopW`) are in
`ClosedForms2.lean`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open SelMatW (famAlloc famTime)

/-! ### Arithmetic -/

/-- `a b + 1 ≤ c` from `(a + 1) b ≤ c` and `1 ≤ c`. -/
theorem cf_mul_add_one_le {a b c : ℕ} (h : (a + 1) * b ≤ c) (hc : 1 ≤ c) : a * b + 1 ≤ c := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · omega
  · have e := Nat.add_one_mul a b
    omega

/-- `U^a ≤ U^b` for `a ≤ b` and `1 ≤ U`. -/
theorem cf_pow_le {U a b : ℕ} (hU : 1 ≤ U) (h : a ≤ b) : U ^ a ≤ U ^ b := Nat.pow_le_pow_right hU h

/-! ### The contracts at the scale `U` -/

/-- The constant of the rank increment at the scale `U` of a round. -/
def IncRankSpec.loopK (IR : IncRankSpec) : ℕ := IR.C * 2 ^ IR.eMN * 2 ^ IR.eD * 2 ^ IR.eDp * 4 ^ IR.eK * 257 ^ IR.eB

/-- The exponent of the rank increment at the scale `U` of a round: `eP + eMN + eD + eDp + 3 eK + 13 eB`. -/
def IncRankSpec.loopE (IR : IncRankSpec) : ℕ := IR.eP + IR.eMN + IR.eD + IR.eDp + 3 * IR.eK + 13 * IR.eB

/-- **The rank increment at the scale `U`**: `p < U`, `m + n + 1 ≤ 2 U`, `d, d' < 2 U`, `k < 4 U³` and
`β < 257 U¹³` give `IR.time p m n d d' k β ≤ IR.loopK · U^IR.loopE`. -/
theorem IncRankSpec.time_le_loop (IR : IncRankSpec) {U p m n d d' k β : ℕ} (hp : p + 1 ≤ U)
    (hmn : m + n + 1 ≤ 2 * U) (hd : d + 1 ≤ 2 * U) (hd' : d' + 1 ≤ 2 * U) (hk : k + 1 ≤ 4 * U ^ 3)
    (hβ : β + 1 ≤ 257 * U ^ 13) : IR.time p m n d d' k β ≤ IR.loopK * U ^ IR.loopE := by
  calc _ ≤ _ := IR.time_le p m n d d' k β
    _ ≤ IR.C * U ^ IR.eP * (2 * U) ^ IR.eMN * (2 * U) ^ IR.eD * (2 * U) ^ IR.eDp * (4 * U ^ 3) ^ IR.eK *
        (257 * U ^ 13) ^ IR.eB := by gcongr
    _ = IR.loopK * U ^ IR.loopE := by
      unfold IncRankSpec.loopK IncRankSpec.loopE
      simp only [mul_pow, ← pow_mul, pow_add]
      ring

/-- The constant of the regularity lemma at the scale `U` of a round. -/
def RegularizeSpec.loopK (RG : RegularizeSpec) : ℕ := RG.C * 3 ^ RG.eMN * 2 ^ RG.eD * 2 ^ RG.eR * 17 ^ RG.eH

/-- The exponent of the regularity lemma at the scale `U` of a round: `eP + eMN + 2 eD + eR + 10 eH`. -/
def RegularizeSpec.loopE (RG : RegularizeSpec) : ℕ := RG.eP + RG.eMN + 2 * RG.eD + RG.eR + 10 * RG.eH

/-- **The regularity lemma at the scale `U`**: `p < U`, `m + n + 1 ≤ 3 U`, `d < 2 U²`, `r < 2 U` and `h < 17 U¹⁰` give
`RG.time p m n d r h ≤ RG.loopK · U^RG.loopE`. -/
theorem RegularizeSpec.time_le_loop (RG : RegularizeSpec) {U p m n d r h : ℕ} (hp : p + 1 ≤ U)
    (hmn : m + n + 1 ≤ 3 * U) (hd : d + 1 ≤ 2 * U ^ 2) (hr : r + 1 ≤ 2 * U) (hh : h + 1 ≤ 17 * U ^ 10) :
    RG.time p m n d r h ≤ RG.loopK * U ^ RG.loopE := by
  calc _ ≤ _ := RG.time_le p m n d r h
    _ ≤ RG.C * U ^ RG.eP * (3 * U) ^ RG.eMN * (2 * U ^ 2) ^ RG.eD * (2 * U) ^ RG.eR * (17 * U ^ 10) ^ RG.eH := by
        gcongr
    _ = RG.loopK * U ^ RG.loopE := by
      unfold RegularizeSpec.loopK RegularizeSpec.loopE
      simp only [mul_pow, ← pow_mul, pow_add]
      ring

/-! ### The small parts -/

/-- `p D² ≤ U⁵` for `p < U` and `D ≤ U²`. -/
theorem cf_mul_sq_le {U p D : ℕ} (hp : p + 1 ≤ U) (hD : D ≤ U ^ 2) : p * (D * D) ≤ U ^ 5 :=
  calc p * (D * D) ≤ U * (U ^ 2 * U ^ 2) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hD hD)
    _ = U ^ 5 := by ring

/-- `p D² + 1 ≤ U⁵` for `p < U`, `D ≤ U²` and `1 ≤ U`. -/
theorem cf_mul_sq_add_one_le {U p D : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U) (hD : D ≤ U ^ 2) : p * (D * D) + 1 ≤ U ^ 5 :=
  cf_mul_add_one_le (calc (p + 1) * (D * D) ≤ U * (U ^ 2 * U ^ 2) := Nat.mul_le_mul hp (Nat.mul_le_mul hD hD)
    _ = U ^ 5 := by ring) (Nat.one_le_pow _ _ hU)

/-- `m D + 1 ≤ U³` for `m < U`, `D ≤ U²` and `1 ≤ U`. -/
theorem cf_mul_add_one_le_cube {U m D : ℕ} (hU : 1 ≤ U) (hm : m + 1 ≤ U) (hD : D ≤ U ^ 2) : m * D + 1 ≤ U ^ 3 :=
  cf_mul_add_one_le (calc (m + 1) * D ≤ U * U ^ 2 := Nat.mul_le_mul hm hD
    _ = U ^ 3 := by ring) (Nat.one_le_pow _ _ hU)

/-- `PtrFamW.time p D ≤ 55 U⁵`. -/
theorem cf_ptrFam_le {U p D : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U) (hD : D ≤ U ^ 2) : PtrFamW.time p D ≤ 55 * U ^ 5 := by
  have hq := cf_mul_sq_le hp hD
  have h1 : U ≤ U ^ 5 := Nat.le_self_pow (by norm_num) U
  have h0 : 1 ≤ U ^ 5 := Nat.one_le_pow _ _ hU
  have e : PtrFamW.time p D = 13 * (p * (D * D)) + 19 * p + 23 := by
    unfold PtrFamW.time famTime SelMatW.coreTime
    ring
  omega

/-- `famAlloc p D D ≤ 7 U⁵`. -/
theorem cf_famAlloc_le {U p D : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U) (hD : D ≤ U ^ 2) : famAlloc p D D ≤ 7 * U ^ 5 := by
  have hq := cf_mul_sq_le hp hD
  have hDD : D * D ≤ U ^ 5 := by
    calc D * D ≤ U ^ 2 * U ^ 2 := Nat.mul_le_mul hD hD
      _ = U ^ 4 := by ring
      _ ≤ U ^ 5 := cf_pow_le hU (by norm_num)
  have h1 : U ≤ U ^ 5 := Nat.le_self_pow (by norm_num) U
  have h0 : 1 ≤ U ^ 5 := Nat.one_le_pow _ _ hU
  have e : famAlloc p D D = p * (D * D) + D * D + 3 * p + 5 := by
    unfold famAlloc
    ring
  omega

/-- `CornerW.time p D ≤ 62 U⁵`. -/
theorem cf_corner_le {U p D : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U) (hD : D ≤ U ^ 2) : CornerW.time p D ≤ 62 * U ^ 5 := by
  have hq := cf_mul_sq_le hp hD
  have h1 : U ≤ U ^ 5 := Nat.le_self_pow (by norm_num) U
  have h0 : 1 ≤ U ^ 5 := Nat.one_le_pow _ _ hU
  have e : CornerW.time p D = 16 * (p * (D * D)) + 19 * p + 27 := by
    unfold CornerW.time famTime SelMatW.coreTime
    ring
  omega

/-- `WindowW.time p k k ≤ 64 U³` for `p < U` and `k ≤ U`. -/
theorem cf_window_le {U p k : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U) (hk : k ≤ U) : WindowW.time p k k ≤ 64 * U ^ 3 := by
  have hq : p * (k * k) ≤ U ^ 3 := by
    calc p * (k * k) ≤ U * (U * U) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hk hk)
      _ = U ^ 3 := by ring
  have h1 : U ≤ U ^ 3 := Nat.le_self_pow (by norm_num) U
  have h0 : 1 ≤ U ^ 3 := Nat.one_le_pow _ _ hU
  have e : WindowW.time p k k = 20 * (p * (k * k)) + 19 * p + 25 := by
    unfold WindowW.time famTime SelMatW.coreTime
    ring
  omega

/-- `famAlloc p k k ≤ 7 U³` for `p < U` and `k ≤ U`. -/
theorem cf_famAlloc_le_cube {U p k : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U) (hk : k ≤ U) :
    famAlloc p k k ≤ 7 * U ^ 3 := by
  have hq : p * (k * k) ≤ U ^ 3 := by
    calc p * (k * k) ≤ U * (U * U) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hk hk)
      _ = U ^ 3 := by ring
  have hkk : k * k ≤ U ^ 3 := by
    calc k * k ≤ U * U := Nat.mul_le_mul hk hk
      _ = U ^ 2 := by ring
      _ ≤ U ^ 3 := cf_pow_le hU (by norm_num)
  have h1 : U ≤ U ^ 3 := Nat.le_self_pow (by norm_num) U
  have h0 : 1 ≤ U ^ 3 := Nat.one_le_pow _ _ hU
  have e : famAlloc p k k = p * (k * k) + k * k + 3 * p + 5 := by
    unfold famAlloc
    ring
  omega

/-! ### The blow-up matrix and the finder -/

/-- The blow-up matrix of a tested coefficient family: `BlowupMatW.time p m n D β β ≤ 2720823562784 U⁴⁸` for
`p, m, n < U`, `D ≤ U²` and `β < 257 U¹³`. -/
theorem cf_blowup_time_le_sq {U p m n D β : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U) (hm : m + 1 ≤ U) (hn : n + 1 ≤ U)
    (hD : D ≤ U ^ 2) (hβ : β + 1 ≤ 257 * U ^ 13) : BlowupMatW.time p m n D β β ≤ 2720823562784 * U ^ 48 := by
  have hD1 : D + 1 ≤ 2 * U ^ 2 := by have := Nat.one_le_pow 2 U hU; omega
  calc _ ≤ _ := BlowupMatW.time_le p m n D β β
    _ ≤ 40072 * (U ^ 3 * U * U * (2 * U ^ 2) ^ 2) * (257 * U ^ 13) * (257 * U ^ 13) ^ 2 := by gcongr
    _ = 2720823562784 * U ^ 48 := by ring

/-- The cells of the blow-up matrix of a tested coefficient family: `≤ 239889968 U³⁵`. -/
theorem cf_blowup_alloc_le_sq {U p m n D β : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U) (hm : m + 1 ≤ U) (hn : n + 1 ≤ U)
    (hD : D ≤ U ^ 2) (hβ : β + 1 ≤ 257 * U ^ 13) : BlowupMatW.alloc p m n D β β ≤ 239889968 * U ^ 35 := by
  have hD1 : D + 1 ≤ 2 * U ^ 2 := by have := Nat.one_le_pow 2 U hU; omega
  calc _ ≤ _ := BlowupMatW.alloc_le p m n D β β
    _ ≤ 908 * (U ^ 3 * U * U * (2 * U ^ 2) ^ 2) * (257 * U ^ 13) * (257 * U ^ 13) := by gcongr
    _ = 239889968 * U ^ 35 := by ring

/-- The blow-up matrix at the start of a round: `BlowupMatW.time p n n d β β ≤ 2720823562784 U⁴⁶` for `p, n < U`,
`d ≤ U` and `β < 257 U¹³`. -/
theorem cf_blowup_time_le_lin {U p n d β : ℕ} (hp : p + 1 ≤ U) (hn : n + 1 ≤ U) (hd : d ≤ U)
    (hβ : β + 1 ≤ 257 * U ^ 13) : BlowupMatW.time p n n d β β ≤ 2720823562784 * U ^ 46 := by
  have hd1 : d + 1 ≤ 2 * U := by omega
  calc _ ≤ _ := BlowupMatW.time_le p n n d β β
    _ ≤ 40072 * (U ^ 3 * U * U * (2 * U) ^ 2) * (257 * U ^ 13) * (257 * U ^ 13) ^ 2 := by gcongr
    _ = 2720823562784 * U ^ 46 := by ring

/-- The cells of the blow-up matrix at the start of a round: `≤ 239889968 U³³`. -/
theorem cf_blowup_alloc_le_lin {U p n d β : ℕ} (hp : p + 1 ≤ U) (hn : n + 1 ≤ U) (hd : d ≤ U)
    (hβ : β + 1 ≤ 257 * U ^ 13) : BlowupMatW.alloc p n n d β β ≤ 239889968 * U ^ 33 := by
  have hd1 : d + 1 ≤ 2 * U := by omega
  calc _ ≤ _ := BlowupMatW.alloc_le p n n d β β
    _ ≤ 908 * (U ^ 3 * U * U * (2 * U) ^ 2) * (257 * U ^ 13) * (257 * U ^ 13) := by gcongr
    _ = 239889968 * U ^ 33 := by ring

/-- The finder on a tested blow-up matrix: `FinderW.time (m D) (n D) b ≤ 900000 U²³` for `m, n < U`, `D ≤ U²`,
`b < 5 U`. -/
theorem cf_finder_time_le_sq {U m n D b : ℕ} (hU : 1 ≤ U) (hm : m + 1 ≤ U) (hn : n + 1 ≤ U) (hD : D ≤ U ^ 2)
    (hb : b + 1 ≤ 5 * U) : FinderW.time (m * D) (n * D) b ≤ 900000 * U ^ 23 := by
  have h1 := cf_mul_add_one_le_cube hU hm hD
  have h2 := cf_mul_add_one_le_cube hU hn hD
  calc _ ≤ _ := FinderW.time_le (m * D) (n * D) b
    _ ≤ 36000 * U ^ 3 * (U ^ 3) ^ 6 * (5 * U) ^ 2 := by gcongr
    _ = 900000 * U ^ 23 := by ring

/-- The cells of the finder on a tested blow-up matrix: `≤ 32500 U²³`. -/
theorem cf_finder_alloc_le_sq {U m n D b : ℕ} (hU : 1 ≤ U) (hm : m + 1 ≤ U) (hn : n + 1 ≤ U) (hD : D ≤ U ^ 2)
    (hb : b + 1 ≤ 5 * U) : FinderW.alloc (m * D) (n * D) b ≤ 32500 * U ^ 23 := by
  have h1 := cf_mul_add_one_le_cube hU hm hD
  have h2 := cf_mul_add_one_le_cube hU hn hD
  calc _ ≤ _ := FinderW.alloc_le (m * D) (n * D) b
    _ ≤ 1300 * U ^ 3 * (U ^ 3) ^ 6 * (5 * U) ^ 2 := by gcongr
    _ = 32500 * U ^ 23 := by ring

/-- `n d + 1 ≤ U²` for `n < U`, `d ≤ U` and `1 ≤ U`. -/
theorem cf_mul_add_one_le_sq {U n d : ℕ} (hU : 1 ≤ U) (hn : n + 1 ≤ U) (hd : d ≤ U) : n * d + 1 ≤ U ^ 2 :=
  cf_mul_add_one_le (calc (n + 1) * d ≤ U * U := Nat.mul_le_mul hn hd
    _ = U ^ 2 := by ring) (Nat.one_le_pow _ _ hU)

/-- The finder at the start of a round: `FinderW.time (n d) (n d) b ≤ 900000 U¹⁶` for `n < U`, `d ≤ U`, `b < 5 U`. -/
theorem cf_finder_time_le_lin {U n d b : ℕ} (hU : 1 ≤ U) (hn : n + 1 ≤ U) (hd : d ≤ U) (hb : b + 1 ≤ 5 * U) :
    FinderW.time (n * d) (n * d) b ≤ 900000 * U ^ 16 := by
  have h1 := cf_mul_add_one_le_sq hU hn hd
  calc _ ≤ _ := FinderW.time_le (n * d) (n * d) b
    _ ≤ 36000 * U ^ 2 * (U ^ 2) ^ 6 * (5 * U) ^ 2 := by gcongr
    _ = 900000 * U ^ 16 := by ring

/-- The cells of the finder at the start of a round: `≤ 32500 U¹⁶`. -/
theorem cf_finder_alloc_le_lin {U n d b : ℕ} (hU : 1 ≤ U) (hn : n + 1 ≤ U) (hd : d ≤ U) (hb : b + 1 ≤ 5 * U) :
    FinderW.alloc (n * d) (n * d) b ≤ 32500 * U ^ 16 := by
  have h1 := cf_mul_add_one_le_sq hU hn hd
  calc _ ≤ _ := FinderW.alloc_le (n * d) (n * d) b
    _ ≤ 1300 * U ^ 2 * (U ^ 2) ^ 6 * (5 * U) ^ 2 := by gcongr
    _ = 32500 * U ^ 16 := by ring

/-! ### The coefficient test and the coefficient reduction -/

/-- **Closed form of the coefficient test**: `CoeffTestW.time p m n D β b ≤ 2720824462869 U⁴⁸` for `p, m, n < U`,
`D ≤ U²`, `β < 257 U¹³` and `b < 5 U`. -/
theorem CoeffTestW.time_le_pow {U p m n D β b : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U) (hm : m + 1 ≤ U) (hn : n + 1 ≤ U)
    (hD : D ≤ U ^ 2) (hβ : β + 1 ≤ 257 * U ^ 13) (hb : b + 1 ≤ 5 * U) :
    CoeffTestW.time p m n D β b ≤ 2720824462869 * U ^ 48 := by
  have h1 := cf_ptrFam_le hU hp hD
  have h2 := cf_blowup_time_le_sq hU hp hm hn hD hβ
  have h3 := cf_finder_time_le_sq hU hm hn hD hb
  have e5 : U ^ 5 ≤ U ^ 48 := cf_pow_le hU (by norm_num)
  have e23 : U ^ 23 ≤ U ^ 48 := cf_pow_le hU (by norm_num)
  have e0 : 1 ≤ U ^ 48 := Nat.one_le_pow _ _ hU
  unfold CoeffTestW.time
  omega

/-- **Closed form of the cells of the coefficient test**: `CoeffTestW.alloc p m n D β b ≤ 239922475 U³⁵`. -/
theorem CoeffTestW.alloc_le_pow {U p m n D β b : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U) (hm : m + 1 ≤ U) (hn : n + 1 ≤ U)
    (hD : D ≤ U ^ 2) (hβ : β + 1 ≤ 257 * U ^ 13) (hb : b + 1 ≤ 5 * U) :
    CoeffTestW.alloc p m n D β b ≤ 239922475 * U ^ 35 := by
  have h1 := cf_famAlloc_le hU hp hD
  have h2 := cf_blowup_alloc_le_sq hU hp hm hn hD hβ
  have h3 := cf_finder_alloc_le_sq hU hm hn hD hb
  have e5 : U ^ 5 ≤ U ^ 35 := cf_pow_le hU (by norm_num)
  have e23 : U ^ 23 ≤ U ^ 35 := cf_pow_le hU (by norm_num)
  unfold CoeffTestW.alloc
  omega

/-- `DataReduceW.time` on `q ≤ U⁵` coordinates and `N + 1 ≤ 2 U³` candidates with tests of at most
`2720824462869 U⁴⁸` instructions: `≤ 5441648925782 U⁵⁶`. -/
theorem cf_dataReduce_le {U q N T : ℕ} (hU : 1 ≤ U) (hq : q ≤ U ^ 5) (hN : N ≤ 2 * U ^ 3)
    (hT : T ≤ 2720824462869 * U ^ 48) : DataReduceW.time q N T ≤ 5441648925782 * U ^ 56 := by
  have e0 : 1 ≤ U ^ 48 := Nat.one_le_pow _ _ hU
  have hT' : T + 12 ≤ 2720824462881 * U ^ 48 := by omega
  have h1 : N * (T + 12) ≤ 2 * U ^ 3 * (2720824462881 * U ^ 48) := Nat.mul_le_mul hN hT'
  have e1 : 2 * U ^ 3 * (2720824462881 * U ^ 48) = 5441648925762 * U ^ 51 := by ring
  have h2 : q * (N * (T + 12) + 14 + 2) ≤ U ^ 5 * (5441648925762 * U ^ 51 + 16) := Nat.mul_le_mul hq (by omega)
  have e2 : U ^ 5 * (5441648925762 * U ^ 51 + 16) = 5441648925762 * U ^ 56 + 16 * U ^ 5 := by ring
  have e5 : U ^ 5 ≤ U ^ 56 := cf_pow_le hU (by norm_num)
  have e00 : 1 ≤ U ^ 56 := Nat.one_le_pow _ _ hU
  unfold DataReduceW.time DataReduceW.outerTime
  omega

/-- **Closed form of the coefficient reduction**: `ReduceCoeffsW.time p m n D N β b ≤ 5441888848548 U⁵⁶` for
`p, m, n < U`, `D ≤ U²`, `N ≤ U³`, `β < 257 U¹³` and `b < 5 U`. -/
theorem ReduceCoeffsW.time_le_pow {U p m n D N β b : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U) (hm : m + 1 ≤ U)
    (hn : n + 1 ≤ U) (hD : D ≤ U ^ 2) (hN : N ≤ U ^ 3) (hβ : β + 1 ≤ 257 * U ^ 13) (hb : b + 1 ≤ 5 * U) :
    ReduceCoeffsW.time p m n D N β b ≤ 5441888848548 * U ^ 56 := by
  have hq := cf_mul_sq_le hp hD
  have e3 : 1 ≤ U ^ 3 := Nat.one_le_pow _ _ hU
  have hN1 : N + 1 ≤ 2 * U ^ 3 := by omega
  have h1 := cf_dataReduce_le hU hq hN1 (CoeffTestW.time_le_pow hU hp hm hn hD hβ hb)
  have h2 := cf_ptrFam_le hU hp hD
  have h3 := cf_famAlloc_le hU hp hD
  have h4 := CoeffTestW.alloc_le_pow hU hp hm hn hD hβ hb
  have p3 : U ^ 3 ≤ U ^ 56 := cf_pow_le hU (by norm_num)
  have p5 : U ^ 5 ≤ U ^ 56 := cf_pow_le hU (by norm_num)
  have p35 : U ^ 35 ≤ U ^ 56 := cf_pow_le hU (by norm_num)
  have p0 : 1 ≤ U ^ 56 := Nat.one_le_pow _ _ hU
  unfold ReduceCoeffsW.time ReduceCoeffsW.partsTime ReduceCoeffsW.cells RatSlotsW.time AffFillW.time FlatW.time
  omega

/-! ### The coefficients of the increment -/

/-- The preimage of the coefficients: `PreImplW.time L q b K ≤ 2500000000000000000 U⁶²` for `L < U⁶`, `q < U⁵`,
`b < 5 U` and `K < 10 U`. -/
theorem cf_pre_le {U L q b K : ℕ} (hL : L + 1 ≤ U ^ 6) (hq : q + 1 ≤ U ^ 5) (hb : b + 1 ≤ 5 * U)
    (hK : K + 1 ≤ 10 * U) : PreImplW.time L q b K ≤ 2500000000000000000 * U ^ 62 :=
  calc _ ≤ _ := PreImplW.time_le L q b K
    _ ≤ 20000000000000 * (U ^ 6) ^ 1 * (U ^ 5) ^ 10 * (5 * U) ^ 3 * (10 * U) ^ 3 := by gcongr
    _ = 2500000000000000000 * U ^ 62 := by ring

/-- The coefficient matrix: `CoeffMatW.time p n n D ≤ 66 U¹¹` for `p, n < U` and `D ≤ U²`. -/
theorem cf_coeffMat_time_le {U p n D : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U) (hn : n + 1 ≤ U) (hD : D ≤ U ^ 2) :
    CoeffMatW.time p n n D ≤ 66 * U ^ 11 := by
  have hnD : n * D ≤ U ^ 3 := by
    calc n * D ≤ U * U ^ 2 := Nat.mul_le_mul (by omega) hD
      _ = U ^ 3 := by ring
  have hrc : n * D * (n * D) * (p * (D * D)) ≤ U ^ 11 := by
    calc _ ≤ U ^ 3 * U ^ 3 * U ^ 5 := Nat.mul_le_mul (Nat.mul_le_mul hnD hnD) (cf_mul_sq_le hp hD)
      _ = U ^ 11 := by ring
  have h0 : 1 ≤ U ^ 11 := Nat.one_le_pow _ _ hU
  have e : CoeffMatW.time p n n D = 28 * (n * D * (n * D) * (p * (D * D))) + 38 := by
    unfold CoeffMatW.time CoeffMatW.rows CoeffMatW.cols SelMatW.coreTime
    ring
  omega

/-- The cells of the coefficient matrix: `CoeffMatW.alloc p n n D ≤ 14 U¹¹`. -/
theorem cf_coeffMat_alloc_le {U p n D : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U) (hn : n + 1 ≤ U) (hD : D ≤ U ^ 2) :
    CoeffMatW.alloc p n n D ≤ 14 * U ^ 11 := by
  have hnD : n * D ≤ U ^ 3 := by
    calc n * D ≤ U * U ^ 2 := Nat.mul_le_mul (by omega) hD
      _ = U ^ 3 := by ring
  have hq := cf_mul_sq_le hp hD
  have hrr : n * D * (n * D) ≤ U ^ 6 := by
    calc _ ≤ U ^ 3 * U ^ 3 := Nat.mul_le_mul hnD hnD
      _ = U ^ 6 := by ring
  have hrc : n * D * (n * D) * (p * (D * D)) ≤ U ^ 11 := by
    calc _ ≤ U ^ 6 * U ^ 5 := Nat.mul_le_mul hrr hq
      _ = U ^ 11 := by ring
  have hDD : D * D ≤ U ^ 4 := by
    calc D * D ≤ U ^ 2 * U ^ 2 := Nat.mul_le_mul hD hD
      _ = U ^ 4 := by ring
  have p3 : U ^ 3 ≤ U ^ 11 := cf_pow_le hU (by norm_num)
  have p4 : U ^ 4 ≤ U ^ 11 := cf_pow_le hU (by norm_num)
  have p5 : U ^ 5 ≤ U ^ 11 := cf_pow_le hU (by norm_num)
  have p6 : U ^ 6 ≤ U ^ 11 := cf_pow_le hU (by norm_num)
  have p0 : 1 ≤ U ^ 11 := Nat.one_le_pow _ _ hU
  unfold CoeffMatW.alloc CoeffMatW.rows CoeffMatW.cols
  omega

/-- **Closed form of the coefficients of the increment** with the preimage `PreImplW.spec`:
`CoeffsOfW.time PreImplW.spec p n d r b K ≤ 2500000000000000200 U⁶²` for `p, n, r < U`, `d ≤ U`, `b < 5 U` and
`K < 10 U`. -/
theorem CoeffsOfW.time_le_pow {U p n d r b K : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U) (hn : n + 1 ≤ U) (hd : d ≤ U)
    (hr : r + 1 ≤ U) (hb : b + 1 ≤ 5 * U) (hK : K + 1 ≤ 10 * U) :
    CoeffsOfW.time PreImplW.spec p n d r b K ≤ 2500000000000000200 * U ^ 62 := by
  have hD : d * (r + 1) ≤ U ^ 2 := by
    calc d * (r + 1) ≤ U * U := Nat.mul_le_mul hd hr
      _ = U ^ 2 := by ring
  have hnD := cf_mul_add_one_le_cube hU hn hD
  have hL : CoeffsOfW.lenInc n d r + 1 ≤ U ^ 6 := by
    show n * (d * (r + 1)) * (n * (d * (r + 1))) + 1 ≤ U ^ 6
    obtain ⟨x, hx⟩ : ∃ x, n * (d * (r + 1)) = x := ⟨_, rfl⟩
    rw [hx] at hnD ⊢
    calc x * x + 1 ≤ (x + 1) * (x + 1) := by nlinarith
      _ ≤ U ^ 3 * U ^ 3 := Nat.mul_le_mul hnD hnD
      _ = U ^ 6 := by ring
  have hq := cf_mul_sq_add_one_le hU hp hD
  have h1 := cf_coeffMat_time_le hU hp hn hD
  have h2 := cf_coeffMat_alloc_le hU hp hn hD
  have h3 : PreImplW.spec.time (CoeffsOfW.lenInc n d r) (p * (d * (r + 1) * (d * (r + 1)))) b K ≤
      2500000000000000000 * U ^ 62 := cf_pre_le hL hq hb hK
  have h4 := cf_ptrFam_le hU hp hD
  have h5 := cf_famAlloc_le hU hp hD
  have p5 : U ^ 5 ≤ U ^ 62 := cf_pow_le hU (by norm_num)
  have p6 : U ^ 6 ≤ U ^ 62 := cf_pow_le hU (by norm_num)
  have p11 : U ^ 11 ≤ U ^ 62 := cf_pow_le hU (by norm_num)
  have p1 : U ≤ U ^ 62 := Nat.le_self_pow (by norm_num) U
  have p0 : 1 ≤ U ^ 62 := Nat.one_le_pow _ _ hU
  unfold CoeffsOfW.time MatVecW.time
  omega

end ShortestVectorLIP.WordRAM.IqsW
