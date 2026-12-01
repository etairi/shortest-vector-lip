import ShortestVectorLIP.WordRAM.IQS.EvDec2

/-!
# [IQS18] on the word RAM: what the decoders find

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. The decoders of lines 5 and 8 (`IQS/EvDec1.lean`,
`IQS/EvDec2.lean`) compute addresses in closed form. This module shows that, for the inputs stored as `RatFamAt`,
`CodeVecAt`, the vectors of the powers of `a` and of the values of the codes and the table of the powers of `ζ_d`, these
addresses hold the factors and rows of the terms of `IQS/EvTerms.lean`. It proves no numbered lemma of the paper.

* `decAddr`: the address bounds of the contracts `dec1_ok`, `dec2_ok`, from the stored inputs;
* `dec1_sem`, `dec2_sem`: the rows (`VecAt`) and the factors (`RatAt`) at the decoded addresses.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace RatVec

namespace EvDec

/-- The flat value of `iqsIdx⁻¹ (i, q₁, q₂)`. -/
theorem iqsIdx_symm_val {p d : ℕ} (i : Fin p) (q₁ q₂ : Fin d) :
    ((iqsIdx p d).symm (i, q₁, q₂) : ℕ) = i * (d * d) + q₁ * d + q₂ := by
  simp [iqsIdx, finProdFinEquiv]
  ring

/-- **The address bounds of the decoders**, from the stored inputs. -/
theorem decAddr {w f₀ p m n d PB PY PC PW K T : ℕ} {m₀ : ℕ → ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {Y : Fin p → Matrix (Fin d) (Fin d) ℚ} {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} {v : Fin d → ℚ}
    {kv : Fin (p * (d * d)) → ℚ}
    (hB : RatFamAt w m₀ PB B f₀) (hY : RatFamAt w m₀ PY Y f₀) (hC : CodeVecAt m₀ PC c f₀)
    (hBP : VecAt w m₀ (PW + d + 1) v f₀) (hK : VecAt w m₀ K kv f₀) (hT : ZTabAt w m₀ T d f₀) :
    (∀ i < p, PB + 3 + i < f₀ ∧ m₀ (PB + 3 + i) + 1 + m * n < f₀) ∧
      (∀ i < p, PY + 3 + i < f₀ ∧ m₀ (PY + 3 + i) + 1 + d * d < f₀) ∧
      PC + p * (d * d) ≤ f₀ ∧ PW + d + 1 + d < f₀ ∧ K + p * (d * d) < f₀ ∧ T + 1 + d < f₀ := by
  refine ⟨fun i hi => ⟨by have := hB.1; omega, (hB.2.2.2.2 ⟨i, hi⟩).1⟩,
    fun i hi => ⟨by have := hY.1; omega, (hY.2.2.2.2 ⟨i, hi⟩).1⟩, hC.1, hBP.1, hK.1, by have := hT.1; omega⟩

/-- The entries of a family at the decoded address. -/
theorem famEntry {w f₀ PB p m n : ℕ} {m₀ : ℕ → ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    (hB : RatFamAt w m₀ PB B f₀) (i : Fin p) (x : Fin m) (y : Fin n) :
    RatAt w m₀ (m₀ (m₀ (PB + 3 + i) + 2 + (x * n + y))) (B i x y) f₀ :=
  (hB.2.2.2.2 i).2.2.2 x y

/-- The code word of an input code is `0`, of a candidate `k + 1`. -/
theorem codeWord {PC f₀ q : ℕ} {m₀ : ℕ → ℕ} {c : Fin q → IqsCode q} (hC : CodeVecAt m₀ PC c f₀) (j : Fin q) :
    (m₀ (PC + j) = 0 ↔ (c j).isLeft) ∧ (¬ (c j).isLeft → ((m₀ (PC + j) - 1 : ℕ) : ℚ) = iqsCodeVal (c j)) := by
  rcases hC.2 j with ⟨hc, hw⟩ | ⟨k, hc, hw⟩
  · rw [hc, hw]; simp
  · rw [hc, hw]; simp [iqsCodeVal]

/-- A quotient equal to `1`. -/
theorem div_eq_one_of {a d : ℕ} (h1 : d ≤ a) (h2 : a < 2 * d) : a / d = 1 := by
  have hd : 0 < d := by omega
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)))
    ((Nat.le_div_iff_mul_le hd).mpr (by omega))

set_option maxHeartbeats 1000000 in
/-- **What the decoder of line 5 finds.** -/
theorem dec1_sem {w f₀ p m n d PB PY PC PW K DZ T : ℕ} {m₀ : ℕ → ℕ} [NeZero d]
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {Y : Fin p → Matrix (Fin d) (Fin d) ℚ}
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} {a b : ℚ}
    (hB : RatFamAt w m₀ PB B f₀) (hY : RatFamAt w m₀ PY Y f₀) (hC : CodeVecAt m₀ PC c f₀)
    (hPW : VecAt w m₀ PW (fun k : Fin d => a ^ (k : ℕ)) f₀)
    (hBP : VecAt w m₀ (PW + d + 1) (fun k : Fin d => a ^ (k : ℕ) * b) f₀)
    (hK : VecAt w m₀ K (fun j : Fin (p * (d * d)) => ((m₀ (PC + j) - 1 : ℕ) : ℚ)) f₀)
    (hDZ0 : RatAt w m₀ (m₀ DZ) ((d : ℚ) * (a ^ (d - 1) * b)) f₀) (hDZ1 : RatAt w m₀ (m₀ (DZ + 1)) 0 f₀)
    (hT : ZTabAt w m₀ T d f₀) (e : Fin (m * d * (n * d))) (t : Fin (p * d * d)) :
    VecAt w m₀ (dec1U m₀ n d PC T e t) (cycZetaPow d (ev1Row c e t)) f₀ ∧
      RatAt w m₀ (dec1P1 m₀ n d PB e t) (ev1F1 B e t) f₀ ∧
      RatAt w m₀ (dec1P2 m₀ n d PW e t) (ev1F2 a b e t) f₀ ∧
      RatAt w m₀ (dec1P3 m₀ n d PC PW K e t) (ev1F3 c a b e t) f₀ ∧
      RatAt w m₀ (dec1P4 m₀ n d PC PY DZ e t) (ev1F4 Y c a b e t) f₀ := by
  have hd : 0 < d := NeZero.pos d
  have ex1 : e / (n * d) / d = ((evX e).1 : ℕ) := by simp [evX, Fin.coe_divNat]
  have ex2 : e / (n * d) % d = ((evX e).2 : ℕ) := by simp [evX, Fin.coe_divNat, Fin.coe_modNat]
  have ey1 : e % (n * d) / d = ((evY e).1 : ℕ) := by simp [evY, Fin.coe_divNat, Fin.coe_modNat]
  have ey2 : e % (n * d) % d = ((evY e).2 : ℕ) := by simp [evY, Fin.coe_modNat]
  have eh : (d - ((evY e).2 : ℕ) + (evX e).2) % d = ((evH e : Fin d) : ℕ) := by rw [evH, Fin.val_sub]
  have ei : t / d / d = (t.divNat.divNat : ℕ) := by simp [Fin.coe_divNat]
  have eq₁ : t / d % d = (t.divNat.modNat : ℕ) := by simp [Fin.coe_divNat, Fin.coe_modNat]
  have ej : t % d = (t.modNat : ℕ) := by simp [Fin.coe_modNat]
  have ecode : code1 n d e t = (ev1Code e t : ℕ) := by
    rw [code1, ev1Code, iqsIdx_symm_val, ei, eq₁, ey2, ex2, eh]
  obtain ⟨hw₁, hw₂⟩ := codeWord hC (ev1Code e t)
  have hH := (evH e).2
  have hY2 := (evY e).2.2
  have hq₁ := (t.divNat.modNat).2
  have hj := (t.modNat).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the row
    unfold dec1U ev1Row
    rw [ecode, eq₁, ej, ex2]
    by_cases hc : (c (ev1Code e t)).isLeft
    · rw [ite_eq_left_iff.mpr fun h => absurd (hw₁.mpr hc) h, ite_eq_left_iff.mpr fun h => absurd hc h]
      have h := hT.row (s := ((d - 1) * ((t.divNat.modNat : ℕ) * t.modNat) % d +
        (t.divNat.modNat : ℕ) * (evX e).2 % d) % d) (Nat.mod_lt _ hd)
      rwa [Nat.add_comm T 2, Nat.add_comm (2 + T), ← Nat.add_assoc] at h
    · rw [ite_eq_right_iff.mpr fun h => absurd (hw₁.mp h) hc, ite_eq_right_iff.mpr fun h => absurd h hc]
      have h := hT.row (s := (t.divNat.modNat : ℕ) * (evX e).2 % d) (Nat.mod_lt _ hd)
      rwa [Nat.add_comm T 2, Nat.add_comm (2 + T), ← Nat.add_assoc] at h
  · unfold dec1P1 ev1F1
    rw [ei, ex1, ey1]
    exact famEntry hB _ _ _
  · unfold dec1P2 ev1F2
    rw [eq₁, ey2, ex2, eh]
    by_cases hs : ((evH e : Fin d) : ℕ) + (evY e).2 < d
    · rw [ite_eq_left_iff.mpr fun h => absurd hs h, Nat.div_eq_of_lt hs, Nat.zero_mul, Nat.add_zero]
      exact hPW.2.2 t.divNat.modNat
    · rw [ite_eq_right_iff.mpr fun h => absurd h hs,
        show (((evH e : Fin d) : ℕ) + (evY e).2) / d = 1 from by
          exact div_eq_one_of (by omega) (by omega)]
      have h := hBP.2.2 t.divNat.modNat
      rwa [show PW + d + 1 + 1 + ((t.divNat.modNat : Fin d) : ℕ) = PW + 1 + ↑(t.divNat.modNat) + 1 * (d + 1)
        by ring] at h
  · unfold dec1P3 ev1F3
    rw [ecode, eq₁, ej, ex2, ey2, eh]
    by_cases hc : (c (ev1Code e t)).isLeft
    · rw [ite_eq_left_iff.mpr fun h => absurd (hw₁.mpr hc) h, ite_eq_left_iff.mpr fun h => absurd hc h]
      have hk : d - 1 - (t.divNat.modNat : ℕ) < d := by omega
      by_cases hle : ((evH e : Fin d) : ℕ) ≤ t.modNat
      · rw [ite_eq_left_iff.mpr fun h => absurd hle h,
          show (d - 1 - (t.modNat : ℕ) + (evH e : Fin d)) / d = 0 from Nat.div_eq_of_lt (by omega)]
        have h := hBP.2.2 ⟨d - 1 - t.divNat.modNat, hk⟩
        rwa [show PW + d + 1 + 1 + (d - 1 - (t.divNat.modNat : ℕ)) =
          d - 1 - (t.divNat.modNat : ℕ) + 1 + PW + (1 - 0) * (d + 1) by omega] at h
      · rw [ite_eq_right_iff.mpr fun h => absurd h hle,
          show (d - 1 - (t.modNat : ℕ) + (evH e : Fin d)) / d = 1 from by
            exact div_eq_one_of (by omega) (by omega)]
        have h := hPW.2.2 ⟨d - 1 - t.divNat.modNat, hk⟩
        rwa [show PW + 1 + (d - 1 - (t.divNat.modNat : ℕ)) =
          d - 1 - (t.divNat.modNat : ℕ) + 1 + PW + (1 - 1) * (d + 1) by omega] at h
    · rw [ite_eq_right_iff.mpr fun h => absurd (hw₁.mp h) hc, ite_eq_right_iff.mpr fun h => absurd h hc,
        ← hw₂ hc]
      exact hK.2.2 (ev1Code e t)
  · unfold dec1P4 ev1F4
    rw [ecode, ei, ej, ex2, ey2, eh]
    by_cases hc : (c (ev1Code e t)).isLeft
    · rw [ite_eq_left_iff.mpr fun h => absurd (hw₁.mpr hc) h, ite_eq_left_iff.mpr fun h => absurd hc h]
      have h := famEntry hY t.divNat.divNat t.modNat (t.modNat - evH e)
      rwa [Fin.val_sub, ← Nat.add_assoc] at h
    · rw [ite_eq_right_iff.mpr fun h => absurd (hw₁.mp h) hc, ite_eq_right_iff.mpr fun h => absurd h hc]
      by_cases h0 : (t.modNat : ℕ) = 0
      · rw [ite_eq_left_iff.mpr fun h => absurd h0 h, h0,
          show (0 + (d - 1)) / d = 0 from Nat.div_eq_of_lt (by omega), Nat.add_zero]
        exact hDZ0
      · rw [ite_eq_right_iff.mpr fun h => absurd h h0,
          show ((t.modNat : ℕ) + (d - 1)) / d = 1 from by exact div_eq_one_of (by omega) (by omega)]
        exact hDZ1

set_option maxHeartbeats 1000000 in
/-- **What the decoder of line 8 finds.** -/
theorem dec2_sem {w f₀ p m n d PB PY PC PW K DZ ONE T : ℕ} {m₀ : ℕ → ℕ} [NeZero d]
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {Y : Fin p → Matrix (Fin d) (Fin d) ℚ}
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} {a b : ℚ}
    (hB : RatFamAt w m₀ PB B f₀) (hY : RatFamAt w m₀ PY Y f₀) (hC : CodeVecAt m₀ PC c f₀)
    (hPW : VecAt w m₀ PW (fun k : Fin d => a ^ (k : ℕ)) f₀)
    (hBP : VecAt w m₀ (PW + d + 1) (fun k : Fin d => a ^ (k : ℕ) * b) f₀)
    (hK : VecAt w m₀ K (fun j : Fin (p * (d * d)) => ((m₀ (PC + j) - 1 : ℕ) : ℚ)) f₀)
    (hDZ0 : RatAt w m₀ (m₀ DZ) 1 f₀) (hDZ1 : RatAt w m₀ (m₀ (DZ + 1)) 0 f₀) (hONE : RatAt w m₀ ONE 1 f₀)
    (hT : ZTabAt w m₀ T d f₀) (e : Fin (m * d * (n * d))) (t : Fin (p * d)) :
    VecAt w m₀ (dec2U m₀ n d PC T e t) (cycZetaPow d (ev2Row c e t)) f₀ ∧
      RatAt w m₀ (dec2P1 m₀ n d PB e t) (ev2F1 B e t) f₀ ∧
      RatAt w m₀ (dec2P2 m₀ n d PC PY K e t) (ev2F2 Y c e t) f₀ ∧
      RatAt w m₀ (dec2P3 m₀ n d PC PW DZ e t) (ev2F3 c a b e t) f₀ ∧
      RatAt w m₀ ONE 1 f₀ := by
  have hd : 0 < d := NeZero.pos d
  have ex1 : e / (n * d) / d = ((evX e).1 : ℕ) := by simp [evX, Fin.coe_divNat]
  have ex2 : e / (n * d) % d = ((evX e).2 : ℕ) := by simp [evX, Fin.coe_divNat, Fin.coe_modNat]
  have ey1 : e % (n * d) / d = ((evY e).1 : ℕ) := by simp [evY, Fin.coe_divNat, Fin.coe_modNat]
  have ey2 : e % (n * d) % d = ((evY e).2 : ℕ) := by simp [evY, Fin.coe_modNat]
  have eh : (d - ((evY e).2 : ℕ) + (evX e).2) % d = ((evH e : Fin d) : ℕ) := by rw [evH, Fin.val_sub]
  have ei : t / d = (t.divNat : ℕ) := by simp [Fin.coe_divNat]
  have ej : t % d = (t.modNat : ℕ) := by simp [Fin.coe_modNat]
  have ecode : code2 n d e t = (ev2Code e t : ℕ) := by
    rw [code2, ev2Code, iqsIdx_symm_val, ei, ex2, ey2]
  obtain ⟨hw₁, hw₂⟩ := codeWord hC (ev2Code e t)
  have hH := (evH e).2
  have hY2 := (evY e).2.2
  have hj := (t.modNat).2
  refine ⟨?_, ?_, ?_, ?_, hONE⟩
  · unfold dec2U ev2Row
    rw [ecode, ej, ex2]
    by_cases hc : (c (ev2Code e t)).isLeft
    · rw [ite_eq_left_iff.mpr fun h => absurd (hw₁.mpr hc) h, ite_eq_left_iff.mpr fun h => absurd hc h]
      have h := hT.row (s := (t.modNat : ℕ) * (evX e).2 % d) (Nat.mod_lt _ hd)
      rwa [Nat.add_comm T 2, Nat.add_comm (2 + T), ← Nat.add_assoc] at h
    · rw [ite_eq_right_iff.mpr fun h => absurd (hw₁.mp h) hc, ite_eq_right_iff.mpr fun h => absurd h hc]
      have h := hT.row (s := 0) hd
      rwa [Nat.add_zero] at h
  · unfold dec2P1 ev2F1
    rw [ei, ex1, ey1]
    exact famEntry hB _ _ _
  · unfold dec2P2 ev2F2
    rw [ecode, ei, ej, ex2, ey2, eh]
    by_cases hc : (c (ev2Code e t)).isLeft
    · rw [ite_eq_left_iff.mpr fun h => absurd (hw₁.mpr hc) h, ite_eq_left_iff.mpr fun h => absurd hc h]
      exact famEntry hY _ _ _
    · rw [ite_eq_right_iff.mpr fun h => absurd (hw₁.mp h) hc, ite_eq_right_iff.mpr fun h => absurd h hc,
        ← hw₂ hc]
      exact hK.2.2 (ev2Code e t)
  · unfold dec2P3 ev2F3
    rw [ecode, ej, ex2, ey2, eh]
    by_cases hc : (c (ev2Code e t)).isLeft
    · rw [ite_eq_left_iff.mpr fun h => absurd (hw₁.mpr hc) h, ite_eq_left_iff.mpr fun h => absurd hc h]
      by_cases hs : ((evH e : Fin d) : ℕ) + (evY e).2 < d
      · rw [ite_eq_left_iff.mpr fun h => absurd hs h, Nat.div_eq_of_lt hs, Nat.zero_mul, Nat.add_zero]
        exact hPW.2.2 t.modNat
      · rw [ite_eq_right_iff.mpr fun h => absurd h hs,
          show (((evH e : Fin d) : ℕ) + (evY e).2) / d = 1 from by
            exact div_eq_one_of (by omega) (by omega)]
        have h := hBP.2.2 t.modNat
        rwa [show PW + d + 1 + 1 + ((t.modNat : Fin d) : ℕ) = PW + 1 + ↑(t.modNat) + 1 * (d + 1) by ring] at h
    · rw [ite_eq_right_iff.mpr fun h => absurd (hw₁.mp h) hc, ite_eq_right_iff.mpr fun h => absurd h hc]
      by_cases h0 : (t.modNat : ℕ) = 0
      · rw [ite_eq_left_iff.mpr fun h => absurd h0 h, h0,
          show (0 + (d - 1)) / d = 0 from Nat.div_eq_of_lt (by omega), Nat.add_zero]
        exact hDZ0
      · rw [ite_eq_right_iff.mpr fun h => absurd h h0,
          show ((t.modNat : ℕ) + (d - 1)) / d = 1 from by exact div_eq_one_of (by omega) (by omega)]
        exact hDZ1

end EvDec

end ShortestVectorLIP.WordRAM.IqsW
