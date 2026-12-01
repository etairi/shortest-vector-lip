import ShortestVectorLIP.WordRAM.IQS.ClosedForms2
import ShortestVectorLIP.WordRAM.IQS.MainLoopWSpec
import ShortestVectorLIP.WordRAM.IQS.IqsTopCode
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsLoopReach
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsGapFinal
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsGapRegularize

/-!
# [IQS18] on the word RAM, XXV: the size parameters of the main loop

The record `MainLoopBounds IR RG` (`MainLoopWSpec.lean`) for any codes `IR : IncRankSpec`, `RG : RegularizeSpec`:
**`mainLoopBounds IR RG`**, with the size parameters (`s = intMatFamilySize A`)

* `dB s = s + 1` (the blow-up sizes, `mainLoopInv_of_mainLoopState`, `pos_and_le_of_mainLoopInv`),
* `β s = iqsRoundBits s = 256 (s + 1)¹³` (the trace of the rank increment, `iqsRound_incRank_trace`; the entries,
  `iqsRound_entry_bits`; the coefficient reduction, `roundFinish_bounds`),
* `b s = 5 s + 4` (the heights of `Σᵢ Bᵢ ⊗ Xᵢ`, of the coefficient matrix and of the matrices tested by the coefficient
  reduction: integers of absolute value at most `2^(4 (s + 1))`, `2^s` and `p 2^s · 2 (s + 1)³ ≤ 2^(5 s + 4)`),
* `K s = 7 s + 9` (the bits of the increment: integers of absolute value at most `(N + 2) 2^(4 (s + 1)) ≤ 2^(7 (s + 1))`,
  `isIntLE_of_incrementRank_eq_increment`),
* `h s = 16 (s + 1)¹⁰` (the regularity lemma: `iqsFirstReg_fracBound` for the first call of a round, and
  `iqsNatReg_fracBound` with the rank invariant along the blow-up reduction, `ReduceBlowupReach.isNat_le`, for the
  others),

and the closed form `MainLoopW.time … ≤ mainLoopC IR RG · (s + 1)^(mainLoopE IR RG)` (`MainLoopW.time_le_pow`) with

* `mainLoopE IR RG = max (IR.loopE + 1) (max (RG.loopE + 3) 63)`, `IR.loopE = eP + eMN + eD + eDp + 3 eK + 13 eB`,
  `RG.loopE = eP + eMN + 2 eD + eR + 10 eH` (`ClosedForms.lean`);
* `mainLoopC IR RG = 2 IR.loopK + 6 RG.loopK + 5000016325906468969`.

**The constant of the oracle** (`mainLoopBounds_c`): the code `iqsShrunkSubspaceCodeOf (MainLoopW.spec IR RG
(mainLoopBounds IR RG)) IR` of `IqsTopCode.lean` has the constant
`c = max (max 68 (mainLoopE IR RG)) (⌊log₂ (mainLoopTopK IR RG)⌋ + 2)`, where
`mainLoopTopK IR RG = 3 · 10¹² + 2 mainLoopC IR RG + 2 incK IR + 2 · 600000100000 · 257³`; and
`c = max 68 (mainLoopE IR RG)` as soon as `6 IR.loopK + 12 RG.loopK ≤ 10²⁰` (`mainLoopBounds_c_eq`). It proves no
numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### Sizes of integers -/

/-- An integer of absolute value at most `2 ^ e` has height at most `2 ^ e`. -/
theorem mlb_ratHeightLE_of_isIntLE_pow {e : ℕ} {x : ℚ} (hx : IsIntLE (2 ^ e) x) : RatHeightLE e x := by
  obtain ⟨z, rfl, hz⟩ := hx
  refine ratHeightLE_intCast ?_
  have h1 : ((z.natAbs : ℕ) : ℤ) ≤ ((2 ^ e : ℕ) : ℤ) := by rw [Int.natCast_natAbs]; exact hz
  exact_mod_cast h1

/-- An integer of absolute value at most `γ` has at most `log₂ γ + 2` bits. -/
theorem mlb_ratBits_le_of_isIntLE {γ : ℕ} {x : ℚ} (hx : IsIntLE γ x) : ratBits x ≤ Nat.log 2 γ + 2 := by
  obtain ⟨z, rfl, hz⟩ := hx
  have h1 : ((z.natAbs : ℕ) : ℤ) ≤ (γ : ℤ) := by rw [Int.natCast_natAbs]; exact hz
  have h2 : z.natAbs ≤ γ := by exact_mod_cast h1
  have h3 := Nat.log_mono_right (b := 2) h2
  unfold ratBits
  rw [Rat.num_intCast, Rat.den_intCast, Nat.log_one_right]
  omega

/-- `(s + 1)³ + 2 ≤ 2^(3 (s + 1))`. -/
theorem mlb_cube_add_two_le (s : ℕ) : (s + 1) ^ 3 + 2 ≤ 2 ^ (3 * (s + 1)) := by
  have h1 : s + 1 + 1 ≤ 2 ^ (s + 1) := Nat.lt_two_pow_self
  have h2 : (s + 1) ^ 3 + 2 ≤ (s + 1 + 1) ^ 3 := by nlinarith
  calc (s + 1) ^ 3 + 2 ≤ (s + 1 + 1) ^ 3 := h2
    _ ≤ (2 ^ (s + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
    _ = 2 ^ (3 * (s + 1)) := by rw [← pow_mul, mul_comm]

/-! ### The states visited by the blow-up reduction -/

/-- **The visited states of `RBReach` are those of Level F**: `RBReach W fuel D X` (`ReduceBlowup.lean`) lists the
states of `ReduceBlowupReach (iqsRoundUpOpt MaxMinorFinder.bareiss) W fuel D X` (`BoundsLoopReach.lean`). -/
theorem rbReach_reduceBlowupReach {p k : ℕ} {W : Fin p → Matrix (Fin k) (Fin k) ℚ} {fuel D : ℕ}
    {X : Fin p → Matrix (Fin D) (Fin D) ℚ} {f D' : ℕ} {X' : Fin p → Matrix (Fin D') (Fin D') ℚ}
    (h : RBReach W fuel D X f D' X') :
    ReduceBlowupReach (iqsRoundUpOpt MaxMinorFinder.bareiss) W fuel D X f D' X' := by
  induction h with
  | refl => exact .refl
  | step _ hlt ih => exact .step ih hlt

/-! ### The size hypothesis of a round on `squarePad A` -/

section Hyp

variable {p m n : ℕ}

/-- **The coefficients of the increment** on `squarePad A`: for a state `(d, X)` with the round invariant, `r d ≤ rk A₀`,
`N ≤ (r + 1) rk A₀` and the increment `A''`, the hypothesis `CoeffsOfHyp` holds with `b = 5 s + 4` and `K = 7 s + 9`. -/
theorem mlb_coeffsOfHyp (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hI : MainLoopInv (squarePad A) d X) {r N : ℕ}
    (hr : r * d ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X))
    (hN : N ≤ (r + 1) * MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X))
    {A'' : Matrix ((Fin (m + n) × Fin d) × Fin (r + 1)) ((Fin (m + n) × Fin d) × Fin (r + 1)) ℚ}
    (hA : incrementRank MaxMinorFinder.bareiss (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) (r + 1)
      (natScalars N) = .increment A'') :
    CoeffsOfHyp (squarePad A) d r A'' (5 * intMatFamilySize A + 4) (7 * intMatFamilySize A + 9) := by
  obtain ⟨hd, -, hMs, hrk, -⟩ := round_params_le MaxMinorFinder.bareiss A hI
  obtain ⟨hBi, hA₀i, -⟩ := isIntLE_round A hI
  have hs := add_le_intMatFamilySize A
  have hr' : r ≤ m + n := Nat.le_of_mul_le_mul_right (hr.trans hrk) hd
  refine ⟨fun i j => ?_, fun ab => ?_⟩
  · exact (mlb_ratHeightLE_of_isIntLE_pow
      (isIntLE_blowupCoeffMatrix (isIntLE_squarePad_of_intMatFamilySize A) (d * (r + 1)) i j)).mono (by omega)
  · have hent : IsIntLE ((N + 2) * 2 ^ iqsEntryExp (intMatFamilySize A)) (incVec A'' ab) := by
      unfold incVec
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      exact isIntLE_of_incrementRank_eq_increment MaxMinorFinder.bareiss hA₀i (isIntLE_blowup hBi d) hA _ _
    refine (mlb_ratBits_le_of_isIntLE hent).trans ?_
    have hN3 : N ≤ (intMatFamilySize A + 1) ^ 3 := by
      calc N ≤ (r + 1) * MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X) := hN
        _ ≤ (intMatFamilySize A + 1) * (intMatFamilySize A + 1) ^ 2 := Nat.mul_le_mul (by omega) (hrk.trans hMs)
        _ = (intMatFamilySize A + 1) ^ 3 := by ring
    have hc := mlb_cube_add_two_le (intMatFamilySize A)
    have h1 : (N + 2) * 2 ^ iqsEntryExp (intMatFamilySize A) ≤ 2 ^ (7 * (intMatFamilySize A + 1)) := by
      calc (N + 2) * 2 ^ iqsEntryExp (intMatFamilySize A)
          ≤ 2 ^ (3 * (intMatFamilySize A + 1)) * 2 ^ (4 * (intMatFamilySize A + 1)) :=
            Nat.mul_le_mul (by omega) le_rfl
        _ = 2 ^ (7 * (intMatFamilySize A + 1)) := by rw [← pow_add]; ring_nf
    have h2 := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_pow (by norm_num)] at h2
    omega

/-- **Every state visited by the blow-up reduction of a round** on `squarePad A` has coefficients that are natural
numbers at most `(s + 1)³`: the rank invariant along the visited states (`ReduceBlowupReach.isNat_le`) for the concrete
regularity lemma (`roundUpSizeBound_iqsRoundUpOpt`, `g n d r = r d`), started from the window of the first regularity
call (`RoundUpOpt.rank_window`). -/
theorem mlb_rbReach_natBound (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hI : MainLoopInv (squarePad A) d X) {r N : ℕ}
    (hr : r * d ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X))
    {A'' : Matrix ((Fin (m + n) × Fin d) × Fin (r + 1)) ((Fin (m + n) × Fin d) × Fin (r + 1)) ℚ}
    (hA : incrementRank MaxMinorFinder.bareiss (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) (r + 1)
      (natScalars N) = .increment A'')
    {I J : Fin (r + 1) → Fin (m + n)}
    (hIJ : (iqsRegularize MaxMinorFinder.bareiss (squarePad A) (d * (r + 1)) (r + 1)
      (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'')).2 = some (I, J))
    {f D' : ℕ} {X' : Fin p → Matrix (Fin D') (Fin D') ℚ}
    (h : RBReach (fun i => (squarePad A i).submatrix I J) (d * (r + 1)) (d * (r + 1))
      (iqsRegularize MaxMinorFinder.bareiss (squarePad A) (d * (r + 1)) (r + 1)
        (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'')).1 f D' X') :
    ∀ i j l, ∃ t : ℕ, t ≤ (intMatFamilySize A + 1) ^ 3 ∧ X' i j l = t := by
  obtain ⟨hd, hdn, -, hrk, -⟩ := round_params_le MaxMinorFinder.bareiss A hI
  have hs := add_le_intMatFamilySize A
  have hr' : r ≤ m + n := Nat.le_of_mul_le_mul_right (hr.trans hrk) hd
  have hD0 : 0 < d * (r + 1) := Nat.mul_pos hd (Nat.succ_pos r)
  have hrank := rank_roundCoeffs_gt MaxMinorFinder.bareiss (squarePad A) hr hA
  have hpre : (r + 1 - 1) * (d * (r + 1)) <
      (blowupMatrix (squarePad A) (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'')).rank := by
    simpa using hrank
  obtain ⟨I', J', hIJ', hw⟩ :=
    (iqsRoundUpOpt MaxMinorFinder.bareiss).rank_window (squarePad A) (d * (r + 1)) (r + 1) _ hpre
  have hIJ2 : (I, J) = (I', J') := Option.some.inj (hIJ.symm.trans hIJ')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hIJ2
  have hG : (r + 1) * (d * (r + 1)) ≤ (intMatFamilySize A + 1) ^ 3 := by
    calc (r + 1) * (d * (r + 1)) ≤ (intMatFamilySize A + 1) * ((intMatFamilySize A + 1) * (intMatFamilySize A + 1)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = (intMatFamilySize A + 1) ^ 3 := by ring
  refine (ReduceBlowupReach.isNat_le (roundUpSizeBound_iqsRoundUpOpt MaxMinorFinder.bareiss) (Nat.succ_pos r) hD0
    hw (fun D₀ hD₀ => ?_) (fun i j l => ?_) (rbReach_reduceBlowupReach h)).2.2.2
  · show (r + 1) * D₀ ≤ _
    exact (Nat.mul_le_mul_left _ hD₀.le).trans hG
  · obtain ⟨t, ht, he⟩ := iqsRegularize_entry MaxMinorFinder.bareiss (squarePad A) (d * (r + 1)) (r + 1)
      (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'') i j l
    exact ⟨t, ht.trans hG, he⟩

/-- **The coefficient reduction of a round** on `squarePad A`: the hypothesis `ReduceCoeffsHyp` holds with
`β = iqsRoundBits s` and `b = 5 s + 4` (the reduced coefficients are natural numbers at most `(s + 1)³`,
`roundFinish_bounds`). -/
theorem mlb_reduceCoeffsHyp (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hI : MainLoopInv (squarePad A) d X) {r N : ℕ}
    (hr : r * d ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X))
    {A'' : Matrix ((Fin (m + n) × Fin d) × Fin (r + 1)) ((Fin (m + n) × Fin d) × Fin (r + 1)) ℚ}
    (hA : incrementRank MaxMinorFinder.bareiss (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) (r + 1)
      (natScalars N) = .increment A'')
    {I J : Fin (r + 1) → Fin (m + n)}
    (hIJ : (iqsRegularize MaxMinorFinder.bareiss (squarePad A) (d * (r + 1)) (r + 1)
      (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'')).2 = some (I, J)) :
    ReduceCoeffsHyp (squarePad A)
      ((r + 1) * (reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) (fun i => (squarePad A i).submatrix I J)
        (d * (r + 1)) (d * (r + 1)) (iqsRegularize MaxMinorFinder.bareiss (squarePad A) (d * (r + 1)) (r + 1)
          (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'')).1).1)
      (reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) (fun i => (squarePad A i).submatrix I J)
        (d * (r + 1)) (d * (r + 1)) (iqsRegularize MaxMinorFinder.bareiss (squarePad A) (d * (r + 1)) (r + 1)
          (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'')).1).2
      (iqsRoundBits (intMatFamilySize A)) (5 * intMatFamilySize A + 4) := by
  obtain ⟨hd, hdn, -, hrk, -⟩ := round_params_le MaxMinorFinder.bareiss A hI
  obtain ⟨hBb, -, -, -⟩ := iqsRound_entry_bits A hI
  have hs := add_le_intMatFamilySize A
  have hr' : r ≤ m + n := Nat.le_of_mul_le_mul_right (hr.trans hrk) hd
  have hD0 : 0 < d * (r + 1) := Nat.mul_pos hd (Nat.succ_pos r)
  have hrank := rank_roundCoeffs_gt MaxMinorFinder.bareiss (squarePad A) hr hA
  have hG : (r + 1) * (d * (r + 1)) ≤ (intMatFamilySize A + 1) ^ 3 := by
    calc (r + 1) * (d * (r + 1)) ≤ (intMatFamilySize A + 1) * ((intMatFamilySize A + 1) * (intMatFamilySize A + 1)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = (intMatFamilySize A + 1) ^ 3 := by ring
  obtain ⟨-, -, hX'', -, hD'', -⟩ := roundFinish_bounds MaxMinorFinder.bareiss
    (roundUpSizeBound_iqsRoundUpOpt MaxMinorFinder.bareiss) (squarePad A) (isIntLE_squarePad_of_intMatFamilySize A)
    hD0 r _ hrank hIJ (G := (intMatFamilySize A + 1) ^ 3) hG
    (fun D₀ hD₀ => (Nat.mul_le_mul_left _ hD₀.le).trans hG)
  have hX2 : ∀ i j l, ∃ t : ℕ, t ≤ (intMatFamilySize A + 1) ^ 3 ∧
      (reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) (fun i => (squarePad A i).submatrix I J)
        (d * (r + 1)) (d * (r + 1)) (iqsRegularize MaxMinorFinder.bareiss (squarePad A) (d * (r + 1)) (r + 1)
          (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'')).1).2 i j l = t := hX''
  have hD2 : (reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) (fun i => (squarePad A i).submatrix I J)
        (d * (r + 1)) (d * (r + 1)) (iqsRegularize MaxMinorFinder.bareiss (squarePad A) (d * (r + 1)) (r + 1)
          (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'')).1).1 ≤ r + 2 := hD''
  clear hX'' hD''
  generalize reduceBlowup (iqsRoundUpOpt MaxMinorFinder.bareiss) (fun i => (squarePad A i).submatrix I J)
    (d * (r + 1)) (d * (r + 1)) (iqsRegularize MaxMinorFinder.bareiss (squarePad A) (d * (r + 1)) (r + 1)
      (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'')).1 = st at hX2 hD2 ⊢
  obtain ⟨D'', X''⟩ := st
  dsimp only at hX2 hD2 ⊢
  have hS : 1 ≤ intMatFamilySize A + 1 := Nat.succ_pos _
  have hN2 : (r + 1) * D'' ≤ 2 * (intMatFamilySize A + 1) ^ 3 := by
    have h1 : (r + 1) * D'' ≤ (intMatFamilySize A + 1) * (2 * (intMatFamilySize A + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (intMatFamilySize A + 1) * (2 * (intMatFamilySize A + 1)) = 2 * (intMatFamilySize A + 1) ^ 2 := by ring
    have h3 : (intMatFamilySize A + 1) ^ 2 ≤ (intMatFamilySize A + 1) ^ 3 := Nat.pow_le_pow_right hS (by norm_num)
    omega
  have hc3 : (intMatFamilySize A + 1) ^ 3 ≤ 127 * (intMatFamilySize A + 1) ^ 13 := by
    have := Nat.pow_le_pow_right hS (show 3 ≤ 13 by norm_num)
    omega
  have h13 : 1 ≤ (intMatFamilySize A + 1) ^ 13 := Nat.one_le_pow _ _ hS
  refine ⟨hBb, fun i j k => ?_, ?_, fun c hc x y => ?_⟩
  · obtain ⟨t, ht, he⟩ := hX2 i j k
    rw [he]
    exact ratBits_le_iqsRoundBits_of_isIntLE (isIntLE_natCast ht) ((Nat.size_le_self _).trans hc3)
  · have h1 := Nat.log_le_self 2 ((r + 1) * D'')
    unfold iqsRoundBits
    omega
  · have hY : ∀ i j k, IsIntLE (2 * (intMatFamilySize A + 1) ^ 3) (unflatCoeffs c i j k) := by
      intro i j k
      have e : unflatCoeffs c i j k = c (blowupFlatIdx p D'' (i, j, k)) := rfl
      rw [e]
      rcases hc (blowupFlatIdx p D'' (i, j, k)) with e' | ⟨t, ht, e'⟩
      · rw [e']
        have e2 : flatCoeffs X'' (blowupFlatIdx p D'' (i, j, k)) = X'' i j k := by simp [flatCoeffs]
        rw [e2]
        obtain ⟨t, ht, he⟩ := hX2 i j k
        rw [he]
        exact isIntLE_natCast (by omega)
      · rw [e']
        exact isIntLE_natCast (by omega)
    have hent := isIntLE_blowupMatrix (squarePad A) (unflatCoeffs c) (isIntLE_squarePad_of_intMatFamilySize A) hY x y
    refine mlb_ratHeightLE_of_isIntLE_pow (hent.mono ?_)
    have hp2 : p ≤ 2 ^ intMatFamilySize A := (show p ≤ intMatFamilySize A by omega).trans Nat.lt_two_pow_self.le
    have hcube := mlb_cube_add_two_le (intMatFamilySize A)
    have hc2 : 2 * (intMatFamilySize A + 1) ^ 3 ≤ 2 ^ (3 * intMatFamilySize A + 4) := by
      have e : 3 * intMatFamilySize A + 4 = 3 * (intMatFamilySize A + 1) + 1 := by ring
      rw [e, pow_succ 2 (3 * (intMatFamilySize A + 1))]
      omega
    calc p * (2 ^ intMatFamilySize A * (2 * (intMatFamilySize A + 1) ^ 3))
        ≤ 2 ^ intMatFamilySize A * (2 ^ intMatFamilySize A * 2 ^ (3 * intMatFamilySize A + 4)) :=
          Nat.mul_le_mul hp2 (Nat.mul_le_mul_left _ hc2)
      _ = 2 ^ (5 * intMatFamilySize A + 4) := by
          rw [← pow_add, ← pow_add]
          ring_nf

/-- **Steps 3–5 of a round** on `squarePad A`: the hypothesis `RoundFinishHyp` holds with `h = 16 (s + 1)¹⁰`,
`β = iqsRoundBits s` and `b = 5 s + 4`. -/
theorem mlb_roundFinishHyp (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hI : MainLoopInv (squarePad A) d X) {r N : ℕ}
    (hr : r * d ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X))
    (hN : N ≤ (r + 1) * MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X))
    {A'' : Matrix ((Fin (m + n) × Fin d) × Fin (r + 1)) ((Fin (m + n) × Fin d) × Fin (r + 1)) ℚ}
    (hA : incrementRank MaxMinorFinder.bareiss (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) (r + 1)
      (natScalars N) = .increment A'') :
    RoundFinishHyp (squarePad A) r (roundCoeffs MaxMinorFinder.bareiss (squarePad A) d r A'')
      (16 * (intMatFamilySize A + 1) ^ 10) (iqsRoundBits (intMatFamilySize A)) (5 * intMatFamilySize A + 4) := by
  obtain ⟨hBf, hXf, hle⟩ := iqsFirstReg_fracBound MaxMinorFinder.bareiss A hI hr hN hA
  refine ⟨IqsFracBound.mono hBf hle, IqsFracBound.mono hXf hle,
    fun I J hIJ => ⟨fun f D' X' h => ?_, mlb_reduceCoeffsHyp A hI hr hA hIJ⟩⟩
  have hnat := mlb_rbReach_natBound A hI hr hA hIJ h
  have hW : ∀ i x y, IsIntLE (2 ^ intMatFamilySize A) ((fun i => (squarePad A i).submatrix I J) i x y) :=
    fun i x y => isIntLE_squarePad_of_intMatFamilySize A i (I x) (J y)
  refine IqsFracBound.mono (iqsNatReg_fracBound (fun i => (squarePad A i).submatrix I J) hW X' hnat).2 ?_
  have := Nat.le_self_pow (show 10 ≠ 0 by norm_num) (intMatFamilySize A + 1)
  unfold iqsEntryExp
  omega

/-- **The size hypothesis of a round** on `squarePad A` (`MainRoundHyp`) for every state `(d, X)` with the round
invariant, with `β = iqsRoundBits s`, `b = 5 s + 4`, `K = 7 s + 9` and `h = 16 (s + 1)¹⁰`. -/
theorem mainRoundHyp_squarePad (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) :
    MainRoundHyp (squarePad A) X (iqsRoundBits (intMatFamilySize A)) (5 * intMatFamilySize A + 4)
      (7 * intMatFamilySize A + 9) (16 * (intMatFamilySize A + 1) ^ 10) := by
  obtain ⟨hBb, hXb, -, -⟩ := iqsRound_entry_bits A hI
  obtain ⟨-, hA₀i, -⟩ := isIntLE_round A hI
  have hr : MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X) / d * d ≤
      MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X) := Nat.div_mul_le_self _ _
  refine ⟨hBb, hXb, fun x y => ?_, iqsRound_incRank_trace A hI hr le_rfl,
    fun A'' hA => ⟨mlb_coeffsOfHyp A hI hr le_rfl hA, mlb_roundFinishHyp A hI hr le_rfl hA⟩⟩
  refine (mlb_ratHeightLE_of_isIntLE_pow (hA₀i x y)).mono ?_
  unfold iqsEntryExp
  omega

/-- **The size hypothesis of the main loop** on `squarePad A` (`MainLoopHyp`), with `dB = s + 1`, `β = iqsRoundBits s`,
`b = 5 s + 4`, `K = 7 s + 9` and `h = 16 (s + 1)¹⁰`, `s = intMatFamilySize A`: every reached state satisfies the
round invariant (`mainLoopInv_of_mainLoopState`). -/
theorem mainLoopHyp_squarePad (A : Fin p → Matrix (Fin m) (Fin n) ℤ) :
    MainLoopHyp (squarePad A) (intMatFamilySize A + 1) (iqsRoundBits (intMatFamilySize A))
      (5 * intMatFamilySize A + 4) (7 * intMatFamilySize A + 9) (16 * (intMatFamilySize A + 1) ^ 10) := by
  intro k st _ h
  have hI := mainLoopInv_of_mainLoopState MaxMinorFinder.bareiss (iqsRoundUpOpt MaxMinorFinder.bareiss) (squarePad A)
    k 1 0 st (mainLoopInv_init _) h
  have hs := add_le_intMatFamilySize A
  have hdn := (pos_and_le_of_mainLoopInv hI).2
  exact ⟨by omega, mainRoundHyp_squarePad A hI⟩

end Hyp

/-! ### The record -/

/-- **The constant of the closed form of the main loop**: `2 IR.loopK + 6 RG.loopK + 5000016325906468969`. -/
def mainLoopC (IR : IncRankSpec) (RG : RegularizeSpec) : ℕ := 2 * IR.loopK + 6 * RG.loopK + 5000016325906468969

/-- **The exponent of the closed form of the main loop**: `max (IR.loopE + 1) (max (RG.loopE + 3) 63)`. -/
def mainLoopE (IR : IncRankSpec) (RG : RegularizeSpec) : ℕ := max (IR.loopE + 1) (max (RG.loopE + 3) 63)

/-- **The closed form of the main loop** at the size parameters of `mainLoopBounds`. -/
theorem mainLoop_time_le (IR : IncRankSpec) (RG : RegularizeSpec) (s : ℕ) :
    MainLoopW.time IR RG PreImplW.spec s s (s + 1) (iqsRoundBits s) (5 * s + 4) (7 * s + 9) (16 * (s + 1) ^ 10) ≤
      mainLoopC IR RG * (s + 1) ^ mainLoopE IR RG := by
  have hU : 1 ≤ s + 1 := Nat.succ_pos s
  have hh : 16 * (s + 1) ^ 10 + 1 ≤ 17 * (s + 1) ^ 10 := by have := Nat.one_le_pow 10 (s + 1) hU; omega
  have h := MainLoopW.time_le_pow IR RG (b := 5 * s + 4) (K := 7 * s + 9) hU le_rfl le_rfl le_rfl
    (IqsTopW.roundBits_succ_le s) (by omega) (by omega) hh
  have hE1 : IR.loopE + 1 ≤ mainLoopE IR RG := by unfold mainLoopE; omega
  have hE2 : RG.loopE + 3 ≤ mainLoopE IR RG := by unfold mainLoopE; omega
  have hE3 : 63 ≤ mainLoopE IR RG := by unfold mainLoopE; omega
  have q1 : IR.loopK * (s + 1) ^ (IR.loopE + 1) ≤ IR.loopK * (s + 1) ^ mainLoopE IR RG :=
    Nat.mul_le_mul_left _ (cf_pow_le hU hE1)
  have q2 : RG.loopK * (s + 1) ^ (RG.loopE + 3) ≤ RG.loopK * (s + 1) ^ mainLoopE IR RG :=
    Nat.mul_le_mul_left _ (cf_pow_le hU hE2)
  have q3 : (s + 1) ^ 63 ≤ (s + 1) ^ mainLoopE IR RG := cf_pow_le hU hE3
  have e : mainLoopC IR RG * (s + 1) ^ mainLoopE IR RG = 2 * (IR.loopK * (s + 1) ^ mainLoopE IR RG) +
      6 * (RG.loopK * (s + 1) ^ mainLoopE IR RG) + 5000016325906468969 * (s + 1) ^ mainLoopE IR RG := by
    unfold mainLoopC
    ring
  omega

/-- **The size parameters of the main loop** for codes `IR`, `RG` of the rank increment and the regularity lemma:
`dB s = s + 1`, `β s = iqsRoundBits s`, `b s = 5 s + 4`, `K s = 7 s + 9`, `h s = 16 (s + 1)¹⁰`, with the closed form
`mainLoopC IR RG · (s + 1)^(mainLoopE IR RG)`. -/
def mainLoopBounds (IR : IncRankSpec) (RG : RegularizeSpec) : MainLoopBounds IR RG where
  dB s := s + 1
  β s := iqsRoundBits s
  b s := 5 * s + 4
  K s := 7 * s + 9
  h s := 16 * (s + 1) ^ 10
  mono := by
    intro s s' hs
    refine ⟨by omega, ?_, by omega, by omega, ?_⟩
    · show iqsRoundBits s ≤ iqsRoundBits s'
      unfold iqsRoundBits
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    · show 16 * (s + 1) ^ 10 ≤ 16 * (s' + 1) ^ 10
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  hyp A := mainLoopHyp_squarePad A
  C := mainLoopC IR RG
  e := mainLoopE IR RG
  time_le := mainLoop_time_le IR RG

/-! ### The constant of the oracle -/

/-- The constant `incK` of the final rank increment is at most `IR.loopK`. -/
theorem IncRankSpec.incK_le_loopK (IR : IncRankSpec) : IqsTopW.incK IR ≤ IR.loopK := by
  unfold IqsTopW.incK IncRankSpec.loopK
  have h4 : 1 ≤ 4 ^ IR.eK := Nat.one_le_pow _ _ (by norm_num)
  calc IR.C * 2 ^ (IR.eMN + IR.eD + IR.eDp) * 257 ^ IR.eB =
        IR.C * 2 ^ IR.eMN * 2 ^ IR.eD * 2 ^ IR.eDp * 1 * 257 ^ IR.eB := by rw [pow_add, pow_add]; ring
    _ ≤ IR.C * 2 ^ IR.eMN * 2 ^ IR.eD * 2 ^ IR.eDp * 4 ^ IR.eK * 257 ^ IR.eB := by gcongr

/-- The exponent `incE` of the final rank increment is at most `IR.loopE`. -/
theorem IncRankSpec.incE_le_loopE (IR : IncRankSpec) : IqsTopW.incE IR ≤ IR.loopE := by
  unfold IqsTopW.incE IncRankSpec.loopE
  omega

/-- The constant `topK` of the oracle with the main loop `MainLoopW.spec IR RG (mainLoopBounds IR RG)` and the projector
`ProjOutW.spec`. -/
def mainLoopTopK (IR : IncRankSpec) (RG : RegularizeSpec) : ℕ :=
  3000000000000 + 2 * mainLoopC IR RG + 2 * IqsTopW.incK IR + 2 * (600000100000 * 257 ^ 3)

/-- **The constant of the shrunk-subspace oracle** with the main loop `MainLoopW.spec IR RG (mainLoopBounds IR RG)`:
`c = max (max 68 (mainLoopE IR RG)) (⌊log₂ (mainLoopTopK IR RG)⌋ + 2)`. -/
theorem mainLoopBounds_c (IR : IncRankSpec) (RG : RegularizeSpec) :
    (iqsShrunkSubspaceCodeOf (MainLoopW.spec IR RG (mainLoopBounds IR RG)) IR).c =
      max (max 68 (mainLoopE IR RG)) (Nat.log 2 (mainLoopTopK IR RG) + 2) := by
  rw [iqsShrunkSubspaceCodeOf_c]
  have hE : IqsTopW.topE (MainLoopW.spec IR RG (mainLoopBounds IR RG)) IR ProjOutW.spec = max 68 (mainLoopE IR RG) := by
    show max (max 46 (mainLoopE IR RG)) (max (IqsTopW.incE IR) (17 + 2 * 6 + 13 * 3)) = _
    have h1 := IR.incE_le_loopE
    have h2 : IR.loopE + 1 ≤ mainLoopE IR RG := by unfold mainLoopE; omega
    have h3 : 63 ≤ mainLoopE IR RG := by unfold mainLoopE; omega
    omega
  have hK : IqsTopW.topK (MainLoopW.spec IR RG (mainLoopBounds IR RG)) IR ProjOutW.spec = mainLoopTopK IR RG := rfl
  unfold IqsTopW.topC
  rw [hE, hK]

/-- **The constant of the shrunk-subspace oracle when the constants of the codes are moderate**: if
`6 IR.loopK + 12 RG.loopK ≤ 10²⁰`, then `c = max 68 (mainLoopE IR RG)`. -/
theorem mainLoopBounds_c_eq (IR : IncRankSpec) (RG : RegularizeSpec)
    (h : 6 * IR.loopK + 12 * RG.loopK ≤ 100000000000000000000) :
    (iqsShrunkSubspaceCodeOf (MainLoopW.spec IR RG (mainLoopBounds IR RG)) IR).c = max 68 (mainLoopE IR RG) := by
  rw [mainLoopBounds_c]
  have hi := IR.incK_le_loopK
  have hK : mainLoopTopK IR RG < 2 ^ 67 := by
    unfold mainLoopTopK mainLoopC
    norm_num
    omega
  have hK0 : mainLoopTopK IR RG ≠ 0 := by unfold mainLoopTopK; omega
  have hlog : Nat.log 2 (mainLoopTopK IR RG) < 67 := Nat.log_lt_of_lt_pow hK0 hK
  omega

end ShortestVectorLIP.WordRAM.IqsW
