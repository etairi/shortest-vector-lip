import ShortestVectorLIP.WordRAM.IQS.ClosedForms

/-!
# [IQS18] on the word RAM, XXIV: closed forms of the main loop's costs, II

The costs of the routines of the main loop of [IQS18] Thm. 1.5 that call the contracts `RegularizeSpec` (the
regularity lemma, [IQS18] Lemma 4.1) and `IncRankSpec` (the rank increment, [IQS18] Thm. 5.1) in closed form at the
scale `U ≥ 1` of `ClosedForms.lean` (dimensions below `U`, `β < 257 U¹³`, `b < 5 U`, `K < 10 U`, `h < 17 U¹⁰`), for
any codes `IR`, `RG`. Each bound is a sum of a monomial for each contract, with the constant `IR.loopK`, `RG.loopK` and
the exponent `IR.loopE`, `RG.loopE` of `ClosedForms.lean` raised by the loops around the calls, and one monomial for
the rest. It proves no numbered lemma of the paper.

* `ReduceBlowupW.time_le_pow`: `ReduceBlowupW.time RG p k D fuel h ≤ 2 RG.loopK U^(RG.loopE + 2) + 122 U⁷` for `p < U`,
  `k ≤ U`, `D, fuel ≤ U²` (at most `U²` iterations, one call each).
* `RoundFinishW.time_le_pow`: `RoundFinishW.time RG p n D r h β b ≤ 3 RG.loopK U^(RG.loopE + 2) + 5441888848822 U⁵⁶`
  for `p, n, r < U`, `D ≤ U²` (the first call, the blow-up reduction and the coefficient reduction).
* `MainRoundW.time_le_pow`: `MainRoundW.time IR RG PreImplW.spec p n d β b K h ≤ IR.loopK U^IR.loopE +
  3 RG.loopK U^(RG.loopE + 2) + 2500008162953234397 U⁶²` for `p, n < U`, `d ≤ U` (the coefficients of the increment,
  `CoeffsOfW`, dominate the rest).
* `MainLoopW.time_le_pow`: `MainLoopW.time IR RG PreImplW.spec p n dB β b K h ≤ 2 IR.loopK U^(IR.loopE + 1) +
  6 RG.loopK U^(RG.loopE + 3) + 5000016325906468969 U⁶³` for `p, n < U`, `dB ≤ U` (at most `n + 1 ≤ U` rounds).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open SelMatW (famAlloc famTime)

/-- **Closed form of the blow-up reduction**: `ReduceBlowupW.time S p k D fuel h ≤ 2 S.loopK U^(S.loopE + 2) + 122 U⁷`
for `p < U`, `k ≤ U`, `D ≤ U²`, `fuel ≤ U²` and `h < 17 U¹⁰`. -/
theorem ReduceBlowupW.time_le_pow (S : RegularizeSpec) {U p k D fuel h : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U)
    (hk : k ≤ U) (hD : D ≤ U ^ 2) (hfu : fuel ≤ U ^ 2) (hh : h + 1 ≤ 17 * U ^ 10) :
    ReduceBlowupW.time S p k D fuel h ≤ 2 * (S.loopK * U ^ (S.loopE + 2)) + 122 * U ^ 7 := by
  have hD1 : D + 1 ≤ 2 * U ^ 2 := by have := Nat.one_le_pow 2 U hU; omega
  have hR : S.time p k k D k h ≤ S.loopK * U ^ S.loopE := S.time_le_loop hp (by omega) hD1 (by omega) hh
  have hC := cf_corner_le hU hp hD
  have hA := cf_famAlloc_le hU hp hD
  unfold ReduceBlowupW.time ReduceBlowupW.iterTime ReduceBlowupW.iterAlloc
  obtain ⟨R, hRdef⟩ : ∃ R, S.time p k k D k h = R := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, S.loopK * U ^ S.loopE = Q := ⟨_, rfl⟩
  rw [hRdef] at hR ⊢
  rw [hQ] at hR
  have h1 : fuel * (CornerW.time p D + R + 20 + 2) ≤ U ^ 2 * (62 * U ^ 5 + Q + 22) :=
    Nat.mul_le_mul hfu (by omega)
  have h2 : fuel * (famAlloc p D D + R) ≤ U ^ 2 * (7 * U ^ 5 + Q) := Nat.mul_le_mul hfu (by omega)
  have e1 : U ^ 2 * (62 * U ^ 5 + Q + 22) = 62 * U ^ 7 + U ^ 2 * Q + 22 * U ^ 2 := by ring
  have e2 : U ^ 2 * (7 * U ^ 5 + Q) = 7 * U ^ 7 + U ^ 2 * Q := by ring
  have e3 : U ^ 2 * Q = S.loopK * U ^ (S.loopE + 2) := by rw [← hQ]; ring
  have p2 : U ^ 2 ≤ U ^ 7 := cf_pow_le hU (by norm_num)
  have p1 : U ≤ U ^ 7 := Nat.le_self_pow (by norm_num) U
  have p0 : 1 ≤ U ^ 7 := Nat.one_le_pow _ _ hU
  omega

/-- **Closed form of steps 3–5 of a round**: `RoundFinishW.time RG p n D r h β b ≤ 3 RG.loopK U^(RG.loopE + 2) +
5441888848822 U⁵⁶` for `p, n, r < U`, `D ≤ U²`, `h < 17 U¹⁰`, `β < 257 U¹³` and `b < 5 U`. -/
theorem RoundFinishW.time_le_pow (RG : RegularizeSpec) {U p n D r h β b : ℕ} (hU : 1 ≤ U) (hp : p + 1 ≤ U)
    (hn : n + 1 ≤ U) (hD : D ≤ U ^ 2) (hr : r + 1 ≤ U) (hh : h + 1 ≤ 17 * U ^ 10) (hβ : β + 1 ≤ 257 * U ^ 13)
    (hb : b + 1 ≤ 5 * U) :
    RoundFinishW.time RG p n D r h β b ≤ 3 * (RG.loopK * U ^ (RG.loopE + 2)) + 5441888848822 * U ^ 56 := by
  have hD1 : D + 1 ≤ 2 * U ^ 2 := by have := Nat.one_le_pow 2 U hU; omega
  have h1 : RG.time p n n D (r + 1) h ≤ RG.loopK * U ^ RG.loopE :=
    RG.time_le_loop hp (by omega) hD1 (by omega) hh
  have h1' : RG.loopK * U ^ RG.loopE ≤ RG.loopK * U ^ (RG.loopE + 2) :=
    Nat.mul_le_mul_left _ (cf_pow_le hU (by omega))
  have h2 := cf_window_le hU hp hr
  have h3 := cf_famAlloc_le_cube hU hp hr
  have h4 := ReduceBlowupW.time_le_pow RG hU hp hr hD hD hh
  have hN : (r + 1) * D ≤ U ^ 3 := by
    calc (r + 1) * D ≤ U * U ^ 2 := Nat.mul_le_mul hr hD
      _ = U ^ 3 := by ring
  have h5 := ReduceCoeffsW.time_le_pow hU hp hn hn hD hN hβ hb
  have p3 : U ^ 3 ≤ U ^ 56 := cf_pow_le hU (by norm_num)
  have p7 : U ^ 7 ≤ U ^ 56 := cf_pow_le hU (by norm_num)
  have p1 : U ≤ U ^ 56 := Nat.le_self_pow (by norm_num) U
  have p0 : 1 ≤ U ^ 56 := Nat.one_le_pow _ _ hU
  unfold RoundFinishW.time RoundFinishW.someTime
  omega

/-- **Closed form of a round**: `MainRoundW.time IR RG PreImplW.spec p n d β b K h ≤ IR.loopK U^IR.loopE +
3 RG.loopK U^(RG.loopE + 2) + 2500008162953234397 U⁶²` for `p, n < U`, `d ≤ U`, `β < 257 U¹³`, `b < 5 U`, `K < 10 U`
and `h < 17 U¹⁰`. -/
theorem MainRoundW.time_le_pow (IR : IncRankSpec) (RG : RegularizeSpec) {U p n d β b K h : ℕ} (hU : 1 ≤ U)
    (hp : p + 1 ≤ U) (hn : n + 1 ≤ U) (hd : d ≤ U) (hβ : β + 1 ≤ 257 * U ^ 13) (hb : b + 1 ≤ 5 * U)
    (hK : K + 1 ≤ 10 * U) (hh : h + 1 ≤ 17 * U ^ 10) :
    MainRoundW.time IR RG PreImplW.spec p n d β b K h ≤
      IR.loopK * U ^ IR.loopE + 3 * (RG.loopK * U ^ (RG.loopE + 2)) + 2500008162953234397 * U ^ 62 := by
  have hnd : n * d ≤ U ^ 2 := by
    calc n * d ≤ U * U := Nat.mul_le_mul (by omega) hd
      _ = U ^ 2 := by ring
  have hk3 : (n + 1) * (n * d) ≤ U ^ 3 := by
    calc (n + 1) * (n * d) ≤ U * U ^ 2 := Nat.mul_le_mul hn hnd
      _ = U ^ 3 := by ring
  have e3 : 1 ≤ U ^ 3 := Nat.one_le_pow _ _ hU
  have hIR : IR.time p n n d (n + 1) ((n + 1) * (n * d) + 2) β ≤ IR.loopK * U ^ IR.loopE :=
    IR.time_le_loop hp (by omega) (by omega) (by omega) (by omega) hβ
  have h1 := cf_blowup_time_le_lin hp hn hd hβ
  have h2 := cf_blowup_alloc_le_lin hp hn hd hβ
  have h3 := cf_finder_time_le_lin hU hn hd hb
  have h4 := cf_finder_alloc_le_lin hU hn hd hb
  have h5 := CoeffsOfW.time_le_pow hU hp hn hd hn hb hK
  have hD : d * (n + 1) ≤ U ^ 2 := by
    calc d * (n + 1) ≤ U * U := Nat.mul_le_mul hd hn
      _ = U ^ 2 := by ring
  have h6 := RoundFinishW.time_le_pow RG hU hp hn hD hn hh hβ hb
  have p16 : U ^ 16 ≤ U ^ 62 := cf_pow_le hU (by norm_num)
  have p33 : U ^ 33 ≤ U ^ 62 := cf_pow_le hU (by norm_num)
  have p46 : U ^ 46 ≤ U ^ 62 := cf_pow_le hU (by norm_num)
  have p56 : U ^ 56 ≤ U ^ 62 := cf_pow_le hU (by norm_num)
  have p3 : U ^ 3 ≤ U ^ 62 := cf_pow_le hU (by norm_num)
  have p2 : U ^ 2 ≤ U ^ 62 := cf_pow_le hU (by norm_num)
  have p1 : U ≤ U ^ 62 := Nat.le_self_pow (by norm_num) U
  have p0 : 1 ≤ U ^ 62 := Nat.one_le_pow _ _ hU
  unfold MainRoundW.time MainRoundW.frontTime MainRoundW.incTime
  omega

/-- **Closed form of the main loop**: `MainLoopW.time IR RG PreImplW.spec p n dB β b K h ≤ 2 IR.loopK U^(IR.loopE + 1) +
6 RG.loopK U^(RG.loopE + 3) + 5000016325906468969 U⁶³` for `p, n < U`, `dB ≤ U`, `β < 257 U¹³`, `b < 5 U`, `K < 10 U`
and `h < 17 U¹⁰`. -/
theorem MainLoopW.time_le_pow (IR : IncRankSpec) (RG : RegularizeSpec) {U p n dB β b K h : ℕ} (hU : 1 ≤ U)
    (hp : p + 1 ≤ U) (hn : n + 1 ≤ U) (hd : dB ≤ U) (hβ : β + 1 ≤ 257 * U ^ 13) (hb : b + 1 ≤ 5 * U)
    (hK : K + 1 ≤ 10 * U) (hh : h + 1 ≤ 17 * U ^ 10) :
    MainLoopW.time IR RG PreImplW.spec p n dB β b K h ≤
      2 * (IR.loopK * U ^ (IR.loopE + 1)) + 6 * (RG.loopK * U ^ (RG.loopE + 3)) + 5000016325906468969 * U ^ 63 := by
  have hM := MainRoundW.time_le_pow IR RG hU hp hn hd hβ hb hK hh
  unfold MainLoopW.time MainLoopW.roundTime ConstMatW.famTime ConstMatW.famAlloc
  obtain ⟨M, hMdef⟩ : ∃ M, MainRoundW.time IR RG PreImplW.spec p n dB β b K h = M := ⟨_, rfl⟩
  rw [hMdef] at hM ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, IR.loopK * U ^ IR.loopE + 3 * (RG.loopK * U ^ (RG.loopE + 2)) +
      2500008162953234397 * U ^ 62 = Y := ⟨_, rfl⟩
  rw [hY] at hM
  have h1 : (n + 1) * (M + 20 + 2) ≤ U * (Y + 22) := Nat.mul_le_mul hn (by omega)
  have h2 : (n + 1) * M ≤ U * Y := Nat.mul_le_mul hn hM
  have e1 : U * (Y + 22) = U * Y + 22 * U := by ring
  have e2 : U * Y = IR.loopK * U ^ (IR.loopE + 1) + 3 * (RG.loopK * U ^ (RG.loopE + 3)) +
      2500008162953234397 * U ^ 63 := by
    rw [← hY]
    ring
  have p1 : U ≤ U ^ 63 := Nat.le_self_pow (by norm_num) U
  have p0 : 1 ≤ U ^ 63 := Nat.one_le_pow _ _ hU
  omega

end ShortestVectorLIP.WordRAM.IqsW
