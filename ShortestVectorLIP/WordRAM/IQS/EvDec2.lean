import ShortestVectorLIP.WordRAM.IQS.EvDec1

/-!
# [IQS18] on the word RAM: the decoder of the terms of line 8

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. This module gives the decoder of line 8 (`iqsEv2`,
`IQS/EvTerms.lean`) for `TabW`: from the entry `e` and the term `t = i d + g` it finds the addresses of the factors
`F₁, …, F₄` and of the row of the table of the powers of `ζ_d`, with the context registers of `IQS/EvDec1.lean`. It
proves no numbered lemma of the paper.

* `EvDec.dec2`: the decoder, straight-line code with one conditional (input code or candidate);
* `EvDec.dec2_ok`: its contract, with the addresses in closed form (`dec2U`, `dec2P1`, …), within `60` instructions.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace RatVec

namespace EvDec

open SumProdW

/-- **The decoder of line 8.** -/
def dec2 : Code .standard 200 := ram[
  k1 ← #1; k2 ← #2; k3 ← #3; kz ← #0;
  rr ← ee / cND; ss ← ee % cND; x1 ← rr / cD; x2 ← rr % cD; y1 ← ss / cD; y2 ← ss % cD;
  ii ← tt / cD; jp ← tt % cD;
  hh ← cD - y2; hh ← hh + x2; hh ← hh % cD;
  jj ← ii * cDD; vv ← x2 * cD; jj ← jj + vv; jj ← jj + y2;
  vv ← cPB + k3; vv ← vv + ii; vv ← *vv; vv ← vv + k2; zz ← x1 * cN; zz ← zz + y1; vv ← vv + zz; o1 ← *vv;
  o4 ← cONE;
  ww ← cPC + jj; ww ← *ww;
  if ww = kz then [
    vv ← cPY + k3; vv ← vv + ii; vv ← *vv; vv ← vv + k2; zz ← jp * cD; zz ← zz + hh; vv ← vv + zz; o2 ← *vv;
    vv ← hh + y2; vv ← vv / cD; vv ← vv * cDp1; zz ← cPW + k1; zz ← zz + jp; zz ← zz + vv; o3 ← *zz;
    vv ← jp * x2; vv ← vv % cD; vv ← vv + k2; vv ← vv + cT; uu ← *vv ]
  else [
    vv ← cK + k1; vv ← vv + jj; o2 ← *vv;
    vv ← jp + cDm1; vv ← vv / cD; vv ← cDZ + vv; o3 ← *vv;
    vv ← cT + k2; uu ← *vv ] ]

/-! ### The closed forms -/

/-- The code `j = i d² + x₂ d + y₂` of the term `t` of the entry `e` (line 8). -/
def code2 (n d e t : ℕ) : ℕ := t / d * (d * d) + e / (n * d) % d * d + e % (n * d) % d

/-- The address of `Bᵢ[x₁, y₁]` (line 8). -/
def dec2P1 (m₀ : ℕ → ℕ) (n d PB e t : ℕ) : ℕ :=
  m₀ (m₀ (PB + 3 + t / d) + 2 + (e / (n * d) / d * n + e % (n * d) / d))

/-- The address of the second factor (line 8). -/
def dec2P2 (m₀ : ℕ → ℕ) (n d PC PY K e t : ℕ) : ℕ :=
  if m₀ (PC + code2 n d e t) = 0 then
    m₀ (m₀ (PY + 3 + t / d) + 2 + (t % d * d + (d - e % (n * d) % d + e / (n * d) % d) % d))
  else m₀ (K + 1 + code2 n d e t)

/-- The address of the third factor (line 8). -/
def dec2P3 (m₀ : ℕ → ℕ) (n d PC PW DZ e t : ℕ) : ℕ :=
  if m₀ (PC + code2 n d e t) = 0 then
    m₀ (PW + 1 + t % d + ((d - e % (n * d) % d + e / (n * d) % d) % d + e % (n * d) % d) / d * (d + 1))
  else m₀ (DZ + (t % d + (d - 1)) / d)

/-- The address of the row of the table (line 8). -/
def dec2U (m₀ : ℕ → ℕ) (n d PC T e t : ℕ) : ℕ :=
  if m₀ (PC + code2 n d e t) = 0 then m₀ (t % d * (e / (n * d) % d) % d + 2 + T) else m₀ (T + 2)

set_option maxHeartbeats 8000000 in
/-- **The contract of the decoder of line 8**, with the addresses in closed form. -/
theorem dec2_ok {w f₀ p m n d PB PY PC PW K DZ ONE T : ℕ} {m₀ : ℕ → ℕ} {r₀ : Fin 200 → ℕ} (hd : 0 < d)
    (h_cD : r₀ cD = d) (h_cN : r₀ cN = n) (h_cND : r₀ cND = n * d) (h_cDD : r₀ cDD = d * d)
    (h_cDm1 : r₀ cDm1 = d - 1) (h_cDp1 : r₀ cDp1 = d + 1) (h_cPB : r₀ cPB = PB) (h_cPY : r₀ cPY = PY)
    (h_cPC : r₀ cPC = PC) (h_cPW : r₀ cPW = PW) (h_cK : r₀ cK = K) (h_cDZ : r₀ cDZ = DZ) (h_cONE : r₀ cONE = ONE)
    (h_cT : r₀ cT = T)
    (hBm : ∀ i < p, PB + 3 + i < f₀ ∧ m₀ (PB + 3 + i) + 1 + m * n < f₀)
    (hYm : ∀ i < p, PY + 3 + i < f₀ ∧ m₀ (PY + 3 + i) + 1 + d * d < f₀)
    (hPC : PC + p * (d * d) ≤ f₀) (hPW : PW + d + 1 + d < f₀) (hK : K + p * (d * d) < f₀) (hDZ : DZ + 1 < f₀)
    (hT : T + 1 + d < f₀) (hV : Fits w (decBound f₀ p m n d)) :
    DecOK dec2 w f₀ 60 (m * d * (n * d)) (p * d) m₀ r₀ (dec2U m₀ n d PC T) (dec2P1 m₀ n d PB)
      (dec2P2 m₀ n d PC PY K) (dec2P3 m₀ n d PC PW DZ) (fun _ _ => ONE) := by
  intro y hm hctx he ht
  obtain ⟨e, hee⟩ : ∃ e, y.regs ee = e := ⟨_, rfl⟩
  obtain ⟨t, htt⟩ : ∃ t, y.regs tt = t := ⟨_, rfl⟩
  rw [hee] at he ⊢
  rw [htt] at ht ⊢
  have y_cD : y.regs cD = d := by rw [hctx cD (by decide) (by decide), h_cD]
  have y_cN : y.regs cN = n := by rw [hctx cN (by decide) (by decide), h_cN]
  have y_cND : y.regs cND = n * d := by rw [hctx cND (by decide) (by decide), h_cND]
  have y_cDD : y.regs cDD = d * d := by rw [hctx cDD (by decide) (by decide), h_cDD]
  have y_cDm1 : y.regs cDm1 = d - 1 := by rw [hctx cDm1 (by decide) (by decide), h_cDm1]
  have y_cDp1 : y.regs cDp1 = d + 1 := by rw [hctx cDp1 (by decide) (by decide), h_cDp1]
  have y_cPB : y.regs cPB = PB := by rw [hctx cPB (by decide) (by decide), h_cPB]
  have y_cPY : y.regs cPY = PY := by rw [hctx cPY (by decide) (by decide), h_cPY]
  have y_cPC : y.regs cPC = PC := by rw [hctx cPC (by decide) (by decide), h_cPC]
  have y_cPW : y.regs cPW = PW := by rw [hctx cPW (by decide) (by decide), h_cPW]
  have y_cK : y.regs cK = K := by rw [hctx cK (by decide) (by decide), h_cK]
  have y_cDZ : y.regs cDZ = DZ := by rw [hctx cDZ (by decide) (by decide), h_cDZ]
  have y_cONE : y.regs cONE = ONE := by rw [hctx cONE (by decide) (by decide), h_cONE]
  have y_cT : y.regs cT = T := by rw [hctx cT (by decide) (by decide), h_cT]
  have hnd : 0 < n * d := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at he; omega
  obtain ⟨r, hr⟩ : ∃ v, e / (n * d) = v := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ v, e % (n * d) = v := ⟨_, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ v, r / d = v := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ v, r % d = v := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ v, s / d = v := ⟨_, rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ v, s % d = v := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ v, t / d = v := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ v, t % d = v := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ v, (d - Y2 + X2) % d = v := ⟨_, rfl⟩
  have hr_lt : r < m * d := by
    rw [← hr]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (n * d)]; exact he)
  have hs_lt : s < n * d := by rw [← hs]; exact Nat.mod_lt _ hnd
  have hX1_lt : X1 < m := by rw [← hX1]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm d]; exact hr_lt)
  have hX2_lt : X2 < d := by rw [← hX2]; exact Nat.mod_lt _ hd
  have hY1_lt : Y1 < n := by rw [← hY1]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm d]; exact hs_lt)
  have hY2_lt : Y2 < d := by rw [← hY2]; exact Nat.mod_lt _ hd
  have hI_lt : I < p := by rw [← hI]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm d]; exact ht)
  have hG_lt : G < d := by rw [← hG]; exact Nat.mod_lt _ hd
  have hH_lt : H < d := by rw [← hH]; exact Nat.mod_lt _ hd
  have hr_le : r ≤ e := by rw [← hr]; exact Nat.div_le_self _ _
  have hs_le : s ≤ e := by rw [← hs]; exact Nat.mod_le _ _
  have hX1_le : X1 ≤ r := by rw [← hX1]; exact Nat.div_le_self _ _
  have hY1_le : Y1 ≤ s := by rw [← hY1]; exact Nat.div_le_self _ _
  have hI_le : I ≤ t := by rw [← hI]; exact Nat.div_le_self _ _
  have hN : p * d * d = p * (d * d) := by ring
  have hpd : p * d ≤ p * d * d := Nat.le_mul_of_pos_right _ hd
  have p1 : I * (d * d) + d * d ≤ p * (d * d) := by
    have := Nat.mul_le_mul_right (d * d) (Nat.succ_le_of_lt hI_lt); rw [Nat.succ_mul] at this; exact this
  have p2 : X2 * d + d ≤ d * d := by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hX2_lt); rw [Nat.succ_mul] at this; exact this
  have p3 : X1 * n + Y1 < m * n := flat_index_lt (⟨X1, hX1_lt⟩ : Fin m) (⟨Y1, hY1_lt⟩ : Fin n)
  have p4 : G * d + d ≤ d * d := by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hG_lt); rw [Nat.succ_mul] at this; exact this
  have p7 : G * X2 ≤ d * d := Nat.mul_le_mul hG_lt.le hX2_lt.le
  have p8 : d * d ≤ d * (d * d) := Nat.le_mul_of_pos_left _ hd
  have p9 : d ≤ d * d := Nat.le_mul_of_pos_left _ hd
  have p10 : X1 * n ≤ X1 * n + Y1 := Nat.le_add_right _ _
  obtain ⟨S, hS⟩ : ∃ v, (H + Y2) / d = v := ⟨_, rfl⟩
  have hS1 : S ≤ 1 := by rw [← hS]; exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have p11 : S * (d + 1) ≤ d + 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS1 with h | h <;> rw [h] <;> omega
  obtain ⟨Nz, hNz⟩ : ∃ v, (G + (d - 1)) / d = v := ⟨_, rfl⟩
  have hNz1 : Nz ≤ 1 := by rw [← hNz]; exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  obtain ⟨S1, hS1'⟩ : ∃ v, G * X2 % d = v := ⟨_, rfl⟩
  have hS1_lt : S1 < d := by rw [← hS1']; exact Nat.mod_lt _ hd
  have hj_lt : I * (d * d) + X2 * d + Y2 < p * (d * d) := by omega
  obtain ⟨hB₁, hB₂⟩ := hBm I hI_lt
  obtain ⟨hY₁, hY₂⟩ := hYm I hI_lt
  have c1 : y.mem (PB + 3 + I) = m₀ (PB + 3 + I) := hm _ hB₁
  have c2 : y.mem (m₀ (PB + 3 + I) + 2 + (X1 * n + Y1)) = m₀ (m₀ (PB + 3 + I) + 2 + (X1 * n + Y1)) :=
    hm _ (by omega)
  have c4 : y.mem (PC + (I * (d * d) + X2 * d + Y2)) = m₀ (PC + (I * (d * d) + X2 * d + Y2)) := hm _ (by omega)
  have c6 : y.mem (PY + 3 + I) = m₀ (PY + 3 + I) := hm _ hY₁
  have c7 : y.mem (m₀ (PY + 3 + I) + 2 + (G * d + H)) = m₀ (m₀ (PY + 3 + I) + 2 + (G * d + H)) :=
    hm _ (by omega)
  have c3 : y.mem (PW + 1 + G + S * (d + 1)) = m₀ (PW + 1 + G + S * (d + 1)) := hm _ (by omega)
  have c8 : y.mem (S1 + 2 + T) = m₀ (S1 + 2 + T) := hm _ (by omega)
  have c9 : y.mem (K + 1 + (I * (d * d) + X2 * d + Y2)) = m₀ (K + 1 + (I * (d * d) + X2 * d + Y2)) :=
    hm _ (by omega)
  have c10 : y.mem (DZ + Nz) = m₀ (DZ + Nz) := hm _ (by omega)
  have c11 : y.mem (T + 2) = m₀ (T + 2) := hm _ (by omega)
  have hfitV : ∀ v, v ≤ decBound f₀ p m n d → Fits w v := fun v hv => hV.of_le hv
  have hBd : decBound f₀ p m n d = f₀ + m * d * (n * d) + p * d * d + d * (d * d) + d + 4 := rfl
  unfold dec2
  wram_exec [hfitV, hee, htt, y_cD, y_cN, y_cND, y_cDD, y_cDm1, y_cDp1, y_cPB, y_cPY, y_cPC, y_cPW, y_cK, y_cDZ, y_cONE, y_cT, hr, hs, hX1, hX2, hY1, hY2, hI, hG, hH, hS, hNz, hS1', c1, c2, c3,
    c4, c6, c7, c8, c9, c10, c11]
  · refine ⟨rfl, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have n0 : q ≠ k1 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n1 : q ≠ k2 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n2 : q ≠ k3 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n3 : q ≠ kz := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n4 : q ≠ rr := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n5 : q ≠ ss := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n6 : q ≠ x1 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n7 : q ≠ x2 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n8 : q ≠ y1 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n9 : q ≠ y2 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n10 : q ≠ jp := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n11 : q ≠ ii := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n12 : q ≠ hh := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n13 : q ≠ jj := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n14 : q ≠ vv := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n15 : q ≠ zz := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n16 : q ≠ ww := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n17 : q ≠ o1 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n18 : q ≠ o2 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n19 : q ≠ o3 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n20 : q ≠ o4 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n21 : q ≠ uu := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      wram_simp
    all_goals wram_simp
    all_goals simp only [dec2U, dec2P1, dec2P2, dec2P3, code2, hr, hs, hX1, hX2, hY1, hY2, hI, hG, hH, hS, hNz,
      hS1', hc, ite_true]
  · refine ⟨rfl, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have n0 : q ≠ k1 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n1 : q ≠ k2 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n2 : q ≠ k3 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n3 : q ≠ kz := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n4 : q ≠ rr := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n5 : q ≠ ss := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n6 : q ≠ x1 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n7 : q ≠ x2 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n8 : q ≠ y1 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n9 : q ≠ y2 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n10 : q ≠ jp := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n11 : q ≠ ii := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n12 : q ≠ hh := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n13 : q ≠ jj := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n14 : q ≠ vv := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n15 : q ≠ zz := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n16 : q ≠ ww := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n17 : q ≠ o1 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n18 : q ≠ o2 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n19 : q ≠ o3 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n20 : q ≠ o4 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n21 : q ≠ uu := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      wram_simp
    all_goals wram_simp
    all_goals simp only [dec2U, dec2P1, dec2P2, dec2P3, code2, hr, hs, hX1, hX2, hY1, hY2, hI, hG, hH, hS, hNz,
      hS1', hc, ite_false]

end EvDec

end ShortestVectorLIP.WordRAM.IqsW
