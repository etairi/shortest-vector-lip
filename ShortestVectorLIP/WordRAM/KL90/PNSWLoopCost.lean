import ShortestVectorLIP.WordRAM.KL90.PNSWLoop
import ShortestVectorLIP.WordRAM.KL90.CostW

/-!
# [KL90] stage W4 on the word RAM: the running time of PNS

A bound on the instruction count `PnsW.pnsTime R C w T` of Luks's PNS on the word RAM
(`PNSWLoop.lean`) in the degree `m` and the number of generators `|T|` only, from the generic cost
bound of the driver (`GMachineDriver.time_init_nodes_le_of_exec`: at most `2 · nodes · (B + 34) + 10`
when every executed transition costs at most `B`) and the counting lemmas of Level F
(`Algorithm/KL90/PNS.lean`: at most `m + 2` executed rounds, `execNodes_pns_le`; every request
halves the degree and keeps the number of generators, `pnsCalls_spec`). No result of the paper is
proved here.

## Main results

* `pnsExecCall_spec`: every executed request `⟨k, U⟩` of PNS from `⟨m, T⟩` has `k ≤ m` and
  `|U| = |T|`;
* `PnsW.pnsTime_le`: `pnsTime R C w T ≤ pnsTimeB R C m |T|`, with
  `pnsTimeB R C m s = 2 (m + 2) (R.time m s + 74) + 10 + evalB C m s + m + 60`, monotone in `m`
  and `s` (`pnsTimeB_mono`);
* `PnsW.execB`: the contract of `PnsW.exec` with the closed bound `pnsTimeB R C m |T|`;
* `PnsW.pnsTimeB_polyB`, `PnsW.exists_pnsTimeB_le`: the closed bound is polynomial
  (`∃ c, pnsTimeB R C m s ≤ citedPolyBound c (m + s)`) when the round bound is.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm Algorithm.KL90

variable {O : MembershipOracle}

/-- **Executed requests** of PNS from `⟨m, T⟩`: the degree is at most `m` and the number of
generators is `|T|`. -/
theorem pnsExecCall_spec {m : ℕ} {T : List (Equiv.Perm (Fin m))} {k k' : ℕ} {r : PnsReq}
    (h : GMachine.ExecCall (pnsCo O) none (fun _ => 1) (pnsStep O) k ⟨m, T⟩ k' r) :
    r.1 ≤ m ∧ r.2.length = T.length := by
  induction h with
  | root => exact ⟨le_rfl, rfl⟩
  | child _ hr ih =>
    rw [GMachine.execCalls, callsOf_pnsCo] at hr
    obtain ⟨h1, h2⟩ := pnsCalls_spec hr
    exact ⟨by omega, h2.trans ih.2⟩

namespace PnsW

open PnsTransW

/-- The closed bound of PNS: `m + 2` rounds of the driver at the uniform transition bound
`R.time m s + 40`, the final evaluation and the setup. -/
def pnsTimeB (R : PnsRoundCode O) (C : MembershipCode O) (m s : ℕ) : ℕ :=
  2 * (m + 2) * (R.time m s + 40 + 34) + 10 + evalB C m s + m + 60

theorem evalB_mono (C : MembershipCode O) {m m' s s' : ℕ} (hm : m ≤ m') (hs : s ≤ s') :
    evalB C m s ≤ evalB C m' s' := by
  have hL : (m + m * m) * (m + m * m) ≤ (m' + m' * m') * (m' + m' * m') := by
    have : m + m * m ≤ m' + m' * m' := Nat.add_le_add hm (Nat.mul_le_mul hm hm)
    exact Nat.mul_le_mul this this
  have hc : citedPolyBound C.c (m + s) ≤ citedPolyBound C.c (m' + s') :=
    citedPolyBound_le_of_le _ (by omega)
  have hE : SLPEvalPerm.time m (citedPolyBound C.c (m + s)) ≤
      SLPEvalPerm.time m' (citedPolyBound C.c (m' + s')) := by
    unfold SLPEvalPerm.time SLPEvalPerm.bodyTime SLPEvalPerm.dispatchTime
    have := Nat.mul_le_mul hc (show 9 * m + 31 + 4 + 2 ≤ 9 * m' + 31 + 4 + 2 by omega)
    omega
  have hA : SLPEvalPerm.alloc m (citedPolyBound C.c (m + s)) ≤
      SLPEvalPerm.alloc m' (citedPolyBound C.c (m' + s')) := by
    unfold SLPEvalPerm.alloc
    have := Nat.mul_le_mul hc (show m + 1 ≤ m' + 1 by omega)
    omega
  have hT : SLPMapW.time C m m s ≤ SLPMapW.time C m' m' s' := by
    unfold SLPMapW.time BlockW.restrTime
    omega
  have hAl : SLPMapW.alloc C m m s ≤ SLPMapW.alloc C m' m' s' := by
    unfold SLPMapW.alloc
    omega
  unfold evalB SLPMapListW.time SLPMapListW.stepTime SLPMapListW.alloc
  have h1 := Nat.mul_le_mul hL (show SLPMapW.time C m m s + 15 + 6 ≤ SLPMapW.time C m' m' s' + 15 + 6
    by omega)
  have h2 := Nat.mul_le_mul hL hAl
  omega

/-- The closed bound is monotone. -/
theorem pnsTimeB_mono (R : PnsRoundCode O) (C : MembershipCode O) {m m' s s' : ℕ} (hm : m ≤ m')
    (hs : s ≤ s') : pnsTimeB R C m s ≤ pnsTimeB R C m' s' := by
  unfold pnsTimeB
  have h1 := R.time_mono hm hs
  have h2 := evalB_mono C hm hs
  have h3 : 2 * (m + 2) * (R.time m s + 40 + 34) ≤ 2 * (m' + 2) * (R.time m' s' + 40 + 34) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- **The running time of PNS** in the degree and the number of generators only. -/
theorem pnsTime_le (R : PnsRoundCode O) (C : MembershipCode O) (w : ℕ) {m : ℕ}
    (T : List (Equiv.Perm (Fin m))) : pnsTime R C w T ≤ pnsTimeB R C m T.length := by
  have hnodes := execNodes_pns_le (O := O) T
  have hdrv := GMachineDriver.time_init_nodes_le_of_exec (pnsTrans R m T.length) none
    (pnsCo_computes (O := O)) w (k := m + 1) (r := ⟨m, T⟩) (B := R.time m T.length + 40)
    (fun r' ⟨k', hr'⟩ => by
      obtain ⟨h1, h2⟩ := pnsExecCall_spec hr'
      show R.time r'.1 r'.2.length + 40 ≤ R.time m T.length + 40
      have := R.time_mono h1 (le_of_eq h2)
      omega)
    (fun _ _ _ _ => by show 7 ≤ R.time m T.length + 40; omega)
  have hmul : 2 * GMachine.execNodes (pnsCo O) none (fun _ => 1) (pnsStep O) (m + 1) ⟨m, T⟩ *
      (R.time m T.length + 40 + 34) ≤ 2 * (m + 2) * (R.time m T.length + 40 + 34) :=
    Nat.mul_le_mul (by omega) le_rfl
  have hdrv' : GMachineDriver.time (pnsTrans R m T.length) none w (pnsGas O T)
      (GMachine.Config.init (m + 1) ⟨m, T⟩) ≤
      2 * GMachine.execNodes (pnsCo O) none (fun _ => 1) (pnsStep O) (m + 1) ⟨m, T⟩ *
        (R.time m T.length + 40 + 34) + 10 := hdrv
  unfold pnsTime pnsTimeB
  omega

/-- Raising the instruction bound of a contract in the `CitedRun` shape. -/
theorem citedRun_mono {r w : ℕ} {code : Code .standard r} {x : Data r} {fr : Fin r}
    {keep : List (Fin r)} {f T T' : ℕ} {out : Data r → Prop}
    (h : CitedRun w code x fr keep f T out) (hT : T ≤ T') : CitedRun w code x fr keep f T' out := by
  obtain ⟨y, ⟨k, hk, he⟩, hout, h1, h2, h3, h4⟩ := h
  exact ⟨y, ⟨k, hk.trans hT, he⟩, hout, h1, by omega, h3, h4⟩

/-- **PNS on the word RAM with the closed bound** `pnsTimeB R C m |T|` (independent of the width
and monotone): the contract of `PnsW.exec` in the shape used by the callers. -/
theorem execB (R : PnsRoundCode O) (C : MembershipCode O) {w : ℕ}
    (x : Data (14 + (pnsCodeData R).r + 16 + eb C)) {m f : ℕ} {T : List (Equiv.Perm (Fin m))}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hnn : x.regs nn = m) (hT : PermListAt w x.mem (x.regs pT) T f)
    (hfit : Fits w (f + pnsTimeB R C m T.length)) :
    CitedRun w (program R C) x frontier [pT, nn, beta, half] f (pnsTimeB R C m T.length)
      fun y => OptListAt w y.mem (y.regs res) (pns O T) (y.regs frontier) :=
  citedRun_mono (exec R C x hw hbeta hhalf hf hnn hT
    (hfit.of_le (Nat.add_le_add_left (pnsTime_le R C w T) f))) (pnsTime_le R C w T)

/-! ### Polynomial bound -/

section Poly

variable {α : Type*} {sz : SizeFun α}

/-- `evalB` is polynomial (`PolyB`). -/
theorem evalB_polyB (C : MembershipCode O) {m s : α → ℕ} (hm : PolyB sz m) (hs : PolyB sz s) :
    PolyB sz (fun a => evalB C (m a) (s a)) := by
  unfold evalB; fun_prop

/-- **The closed bound of PNS is polynomial** for a round code with a polynomial bound. -/
theorem pnsTimeB_polyB (R : PnsRoundCode O) (C : MembershipCode O) {m s : α → ℕ}
    (hm : PolyB sz m) (hs : PolyB sz s) (hR : PolyB sz (fun a => R.time (m a) (s a))) :
    PolyB sz (fun a => pnsTimeB R C (m a) (s a)) := by
  have he := evalB_polyB C hm hs
  unfold pnsTimeB; fun_prop

end Poly

/-- A polynomial bound `A (x + 1)^e` is a bound `citedPolyBound c x` of the cited contracts. -/
theorem le_citedPolyBound_of_le {A e : ℕ} {x y : ℕ} (h : y ≤ A * (x + 1) ^ e) :
    y ≤ citedPolyBound (max 1 (max A e)) x := by
  unfold citedPolyBound
  set c := max 1 (max A e) with hc
  have h1 : 1 ≤ c := le_max_left _ _
  have hA : A ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have he : e ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  calc y ≤ A * (x + 1) ^ e := h
    _ ≤ c ^ c * (x + 1) ^ c := by
      gcongr
      · exact le_trans hA (by
          calc c = c ^ 1 := (pow_one c).symm
            _ ≤ c ^ c := Nat.pow_le_pow_right h1 h1)
    _ = (c * (x + 1)) ^ c := (mul_pow c (x + 1) c).symm

/-- **PNS within a cited polynomial bound** `citedPolyBound c (m + s)`, for a round code with a
polynomial bound in `m + s`. -/
theorem exists_pnsTimeB_le (R : PnsRoundCode O) (C : MembershipCode O)
    (hR : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => R.time p.1 p.2)) :
    ∃ c, ∀ m s, pnsTimeB R C m s ≤ citedPolyBound c (m + s) := by
  have hm : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => p.1) :=
    PolyB.of_le_size fun p => Nat.le_add_right _ _
  have hs : PolyB (fun p : ℕ × ℕ => p.1 + p.2) (fun p => p.2) :=
    PolyB.of_le_size fun p => Nat.le_add_left _ _
  obtain ⟨A, e, h⟩ := pnsTimeB_polyB R C hm hs hR
  exact ⟨max 1 (max A e), fun m s => le_citedPolyBound_of_le (h (m, s))⟩

end PnsW

end ShortestVectorLIP.WordRAM.KL90W
