import ShortestVectorLIP.WordRAM.IQS.EvTerms

/-!
# [IQS18] on the word RAM: the decoder of the terms of line 5

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. `TabW` computes the entries of the matrix of a code
vector at a grid point as sums of terms, generically in a decoder (`SumProdW.DecOK`). This module gives the decoder of
line 5 (`iqsEv1`, `IQS/EvTerms.lean`): from the entry `e` and the term `t = (i d + q₁) d + j'` it finds the addresses of
the factors `F₁, …, F₄` and of the row of the table of the powers of `ζ_d`. It proves no numbered lemma of the paper.

* `EvDec.dec1`: the decoder, straight-line code with one conditional (input code or candidate);
* `EvDec.dec1_ok`: its contract, with the addresses in closed form (`dec1U`, `dec1P1`, …, `dec1P4`), within `80`
  instructions.

## Context registers

`cD = d`, `cN = n`, `cND = n d`, `cDD = d²`, `cDm1 = d − 1`, `cDp1 = d + 1`, the addresses `cPB` (the family `B`),
`cPY` (the family `Y`), `cPC` (the code words), `cPW` (the vector `(a^k)_k`, followed by `(a^k b)_k` at `+ d + 1`),
`cK` (the values of the codes), `cDZ` (two cells: the addresses of `d a^{d−1} b` and of `0` for line 5, of `1` and `0`
for line 8), `cONE` (the address of `1`) and `cT` (the table of the powers of `ζ_d`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace RatVec

namespace EvDec

open SumProdW

/-- Context: `d`. -/
abbrev cD : Fin 200 := 130
/-- Context: `n`. -/
abbrev cN : Fin 200 := 131
/-- Context: `n d`. -/
abbrev cND : Fin 200 := 132
/-- Context: `d²`. -/
abbrev cDD : Fin 200 := 133
/-- Context: `d − 1`. -/
abbrev cDm1 : Fin 200 := 134
/-- Context: `d + 1`. -/
abbrev cDp1 : Fin 200 := 135
/-- Context: the address of the family `B`. -/
abbrev cPB : Fin 200 := 136
/-- Context: the address of the family `Y`. -/
abbrev cPY : Fin 200 := 137
/-- Context: the address of the code words. -/
abbrev cPC : Fin 200 := 138
/-- Context: the address of the vector of the powers of `a`. -/
abbrev cPW : Fin 200 := 139
/-- Context: the address of the vector of the values of the codes. -/
abbrev cK : Fin 200 := 140
/-- Context: the address of the two cells for the candidates. -/
abbrev cDZ : Fin 200 := 141
/-- Context: the address of the rational `1`. -/
abbrev cONE : Fin 200 := 142
/-- Context: the address of the table of the powers of `ζ_d`. -/
abbrev cT : Fin 200 := 143
/-- Scratch: constant one. -/
abbrev k1 : Fin 200 := 165
/-- Scratch: constant two. -/
abbrev k2 : Fin 200 := 166
/-- Scratch: constant three. -/
abbrev k3 : Fin 200 := 167
/-- Scratch: constant zero. -/
abbrev kz : Fin 200 := 168
/-- Scratch: `r = e / (n d)`. -/
abbrev rr : Fin 200 := 169
/-- Scratch: `s = e mod (n d)`. -/
abbrev ss : Fin 200 := 170
/-- Scratch: `x₁`. -/
abbrev x1 : Fin 200 := 171
/-- Scratch: `x₂`. -/
abbrev x2 : Fin 200 := 172
/-- Scratch: `y₁`. -/
abbrev y1 : Fin 200 := 173
/-- Scratch: `y₂`. -/
abbrev y2 : Fin 200 := 174
/-- Scratch: `t / d`. -/
abbrev uq : Fin 200 := 175
/-- Scratch: `j'` (line 5) or `g` (line 8). -/
abbrev jp : Fin 200 := 176
/-- Scratch: `i`. -/
abbrev ii : Fin 200 := 177
/-- Scratch: `q₁`. -/
abbrev q1 : Fin 200 := 178
/-- Scratch: `h`. -/
abbrev hh : Fin 200 := 179
/-- Scratch: the code `j`. -/
abbrev jj : Fin 200 := 180
/-- Scratch. -/
abbrev vv : Fin 200 := 181
/-- Scratch. -/
abbrev zz : Fin 200 := 182
/-- Scratch: the code word. -/
abbrev ww : Fin 200 := 183

/-- **The decoder of line 5.** -/
def dec1 : Code .standard 200 := ram[
  k1 ← #1; k2 ← #2; k3 ← #3; kz ← #0;
  rr ← ee / cND; ss ← ee % cND; x1 ← rr / cD; x2 ← rr % cD; y1 ← ss / cD; y2 ← ss % cD;
  uq ← tt / cD; jp ← tt % cD; ii ← uq / cD; q1 ← uq % cD;
  hh ← cD - y2; hh ← hh + x2; hh ← hh % cD;
  jj ← ii * cDD; vv ← q1 * cD; jj ← jj + vv; jj ← jj + hh;
  vv ← cPB + k3; vv ← vv + ii; vv ← *vv; vv ← vv + k2; zz ← x1 * cN; zz ← zz + y1; vv ← vv + zz; o1 ← *vv;
  vv ← hh + y2; vv ← vv / cD; vv ← vv * cDp1; zz ← cPW + k1; zz ← zz + q1; zz ← zz + vv; o2 ← *zz;
  ww ← cPC + jj; ww ← *ww;
  if ww = kz then [
    vv ← cDm1 - jp; vv ← vv + hh; vv ← vv / cD; vv ← k1 - vv; vv ← vv * cDp1;
    zz ← cDm1 - q1; zz ← zz + k1; zz ← zz + cPW; zz ← zz + vv; o3 ← *zz;
    vv ← cPY + k3; vv ← vv + ii; vv ← *vv; vv ← vv + k2; zz ← jp * cD; vv ← vv + zz;
    zz ← cD - hh; zz ← zz + jp; zz ← zz % cD; vv ← vv + zz; o4 ← *vv;
    vv ← q1 * jp; vv ← cDm1 * vv; vv ← vv % cD; zz ← q1 * x2; zz ← zz % cD; vv ← vv + zz; vv ← vv % cD;
    vv ← vv + k2; vv ← vv + cT; uu ← *vv ]
  else [
    vv ← cK + k1; vv ← vv + jj; o3 ← *vv;
    vv ← jp + cDm1; vv ← vv / cD; vv ← cDZ + vv; o4 ← *vv;
    vv ← q1 * x2; vv ← vv % cD; vv ← vv + k2; vv ← vv + cT; uu ← *vv ] ]

/-! ### The closed forms -/

/-- The code `j = i d² + q₁ d + h` of the term `t` of the entry `e` (line 5). -/
def code1 (n d e t : ℕ) : ℕ :=
  t / d / d * (d * d) + t / d % d * d + (d - e % (n * d) % d + e / (n * d) % d) % d

/-- The address of `Bᵢ[x₁, y₁]` (line 5). -/
def dec1P1 (m₀ : ℕ → ℕ) (n d PB e t : ℕ) : ℕ :=
  m₀ (m₀ (PB + 3 + t / d / d) + 2 + (e / (n * d) / d * n + e % (n * d) / d))

/-- The address of `a^{q₁}` or `a^{q₁} b` (line 5). -/
def dec1P2 (m₀ : ℕ → ℕ) (n d PW e t : ℕ) : ℕ :=
  m₀ (PW + 1 + t / d % d + ((d - e % (n * d) % d + e / (n * d) % d) % d + e % (n * d) % d) / d * (d + 1))

/-- The address of the third factor (line 5). -/
def dec1P3 (m₀ : ℕ → ℕ) (n d PC PW K e t : ℕ) : ℕ :=
  if m₀ (PC + code1 n d e t) = 0 then
    m₀ (d - 1 - t / d % d + 1 + PW + (1 - (d - 1 - t % d + (d - e % (n * d) % d + e / (n * d) % d) % d) / d) * (d + 1))
  else m₀ (K + 1 + code1 n d e t)

/-- The address of the fourth factor (line 5). -/
def dec1P4 (m₀ : ℕ → ℕ) (n d PC PY DZ e t : ℕ) : ℕ :=
  if m₀ (PC + code1 n d e t) = 0 then
    m₀ (m₀ (PY + 3 + t / d / d) + 2 + t % d * d + (d - (d - e % (n * d) % d + e / (n * d) % d) % d + t % d) % d)
  else m₀ (DZ + (t % d + (d - 1)) / d)

/-- The address of the row of the table (line 5). -/
def dec1U (m₀ : ℕ → ℕ) (n d PC T e t : ℕ) : ℕ :=
  if m₀ (PC + code1 n d e t) = 0 then
    m₀ (((d - 1) * (t / d % d * (t % d)) % d + t / d % d * (e / (n * d) % d) % d) % d + 2 + T)
  else m₀ (t / d % d * (e / (n * d) % d) % d + 2 + T)

/-- The bound on the values computed by the decoders. -/
def decBound (f₀ p m n d : ℕ) : ℕ := f₀ + m * d * (n * d) + p * d * d + d * (d * d) + d + 4

set_option maxHeartbeats 8000000 in
/-- **The contract of the decoder of line 5**, with the addresses in closed form. -/
theorem dec1_ok {w f₀ p m n d PB PY PC PW K DZ T : ℕ} {m₀ : ℕ → ℕ} {r₀ : Fin 200 → ℕ} (hd : 0 < d)
    (h_cD : r₀ cD = d) (h_cN : r₀ cN = n) (h_cND : r₀ cND = n * d) (h_cDD : r₀ cDD = d * d)
    (h_cDm1 : r₀ cDm1 = d - 1) (h_cDp1 : r₀ cDp1 = d + 1) (h_cPB : r₀ cPB = PB) (h_cPY : r₀ cPY = PY)
    (h_cPC : r₀ cPC = PC) (h_cPW : r₀ cPW = PW) (h_cK : r₀ cK = K) (h_cDZ : r₀ cDZ = DZ) (h_cT : r₀ cT = T)
    (hBm : ∀ i < p, PB + 3 + i < f₀ ∧ m₀ (PB + 3 + i) + 1 + m * n < f₀)
    (hYm : ∀ i < p, PY + 3 + i < f₀ ∧ m₀ (PY + 3 + i) + 1 + d * d < f₀)
    (hPC : PC + p * (d * d) ≤ f₀) (hPW : PW + d + 1 + d < f₀) (hK : K + p * (d * d) < f₀) (hDZ : DZ + 1 < f₀)
    (hT : T + 1 + d < f₀) (hV : Fits w (decBound f₀ p m n d)) :
    DecOK dec1 w f₀ 80 (m * d * (n * d)) (p * d * d) m₀ r₀ (dec1U m₀ n d PC T) (dec1P1 m₀ n d PB)
      (dec1P2 m₀ n d PW) (dec1P3 m₀ n d PC PW K) (dec1P4 m₀ n d PC PY DZ) := by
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
  have y_cT : y.regs cT = T := by rw [hctx cT (by decide) (by decide), h_cT]
  -- decoding
  have hnd : 0 < n * d := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at he; omega
  have hpd : 0 < p := Nat.pos_of_ne_zero fun h => by rw [h, Nat.zero_mul, Nat.zero_mul] at ht; omega
  obtain ⟨r, hr⟩ : ∃ v, e / (n * d) = v := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ v, e % (n * d) = v := ⟨_, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ v, r / d = v := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ v, r % d = v := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ v, s / d = v := ⟨_, rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ v, s % d = v := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ v, t / d = v := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ v, t % d = v := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ v, U / d = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, U % d = v := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ v, (d - Y2 + X2) % d = v := ⟨_, rfl⟩
  have hr_lt : r < m * d := by
    rw [← hr]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (n * d)]; exact he)
  have hs_lt : s < n * d := by rw [← hs]; exact Nat.mod_lt _ hnd
  have hX1_lt : X1 < m := by rw [← hX1]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm d]; exact hr_lt)
  have hX2_lt : X2 < d := by rw [← hX2]; exact Nat.mod_lt _ hd
  have hY1_lt : Y1 < n := by rw [← hY1]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm d]; exact hs_lt)
  have hY2_lt : Y2 < d := by rw [← hY2]; exact Nat.mod_lt _ hd
  have hU_lt : U < p * d := by rw [← hU]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm d]; exact ht)
  have hJ_lt : J < d := by rw [← hJ]; exact Nat.mod_lt _ hd
  have hI_lt : I < p := by rw [← hI]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm d]; exact hU_lt)
  have hQ_lt : Q < d := by rw [← hQ]; exact Nat.mod_lt _ hd
  have hH_lt : H < d := by rw [← hH]; exact Nat.mod_lt _ hd
  have hr_le : r ≤ e := by rw [← hr]; exact Nat.div_le_self _ _
  have hs_le : s ≤ e := by rw [← hs]; exact Nat.mod_le _ _
  have hU_le : U ≤ t := by rw [← hU]; exact Nat.div_le_self _ _
  have hX1_le : X1 ≤ r := by rw [← hX1]; exact Nat.div_le_self _ _
  have hY1_le : Y1 ≤ s := by rw [← hY1]; exact Nat.div_le_self _ _
  have hI_le : I ≤ U := by rw [← hI]; exact Nat.div_le_self _ _
  -- products
  have hN : p * d * d = p * (d * d) := by ring
  have p1 : I * (d * d) + d * d ≤ p * (d * d) := by
    have := Nat.mul_le_mul_right (d * d) (Nat.succ_le_of_lt hI_lt); rw [Nat.succ_mul] at this; exact this
  have p2 : Q * d + d ≤ d * d := by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hQ_lt); rw [Nat.succ_mul] at this; exact this
  have p3 : X1 * n + Y1 < m * n := flat_index_lt (⟨X1, hX1_lt⟩ : Fin m) (⟨Y1, hY1_lt⟩ : Fin n)
  have p4 : J * d + d ≤ d * d := by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hJ_lt); rw [Nat.succ_mul] at this; exact this
  have p5 : Q * J ≤ d * d := Nat.mul_le_mul hQ_lt.le hJ_lt.le
  have p6 : (d - 1) * (Q * J) ≤ d * (d * d) := Nat.mul_le_mul (Nat.sub_le d 1) p5
  have p7 : Q * X2 ≤ d * d := Nat.mul_le_mul hQ_lt.le hX2_lt.le
  have p8 : d * d ≤ d * (d * d) := Nat.le_mul_of_pos_left _ hd
  have p9 : d ≤ d * d := Nat.le_mul_of_pos_left _ hd
  have p10 : X1 * n ≤ X1 * n + Y1 := Nat.le_add_right _ _
  obtain ⟨S, hS⟩ : ∃ v, (H + Y2) / d = v := ⟨_, rfl⟩
  have hS1 : S ≤ 1 := by rw [← hS]; exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have p11 : S * (d + 1) ≤ d + 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS1 with h | h <;> rw [h] <;> omega
  obtain ⟨Z, hZ⟩ : ∃ v, (d - 1 - J + H) / d = v := ⟨_, rfl⟩
  have hZ1 : Z ≤ 1 := by rw [← hZ]; exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have p12 : (1 - Z) * (d + 1) ≤ d + 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hZ1 with h | h <;> rw [h] <;> omega
  obtain ⟨Nz, hNz⟩ : ∃ v, (J + (d - 1)) / d = v := ⟨_, rfl⟩
  have hNz1 : Nz ≤ 1 := by rw [← hNz]; exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  obtain ⟨Col, hCol⟩ : ∃ v, (d - H + J) % d = v := ⟨_, rfl⟩
  have hCol_lt : Col < d := by rw [← hCol]; exact Nat.mod_lt _ hd
  obtain ⟨S1, hS1'⟩ : ∃ v, Q * X2 % d = v := ⟨_, rfl⟩
  have hS1_lt : S1 < d := by rw [← hS1']; exact Nat.mod_lt _ hd
  obtain ⟨Rm, hRm⟩ : ∃ v, (d - 1) * (Q * J) % d = v := ⟨_, rfl⟩
  have hRm_lt : Rm < d := by rw [← hRm]; exact Nat.mod_lt _ hd
  obtain ⟨Row, hRow⟩ : ∃ v, (Rm + S1) % d = v := ⟨_, rfl⟩
  have hRow_lt : Row < d := by rw [← hRow]; exact Nat.mod_lt _ hd
  have hj_lt : I * (d * d) + Q * d + H < p * (d * d) := by omega
  -- memory reads
  obtain ⟨hB₁, hB₂⟩ := hBm I hI_lt
  obtain ⟨hY₁, hY₂⟩ := hYm I hI_lt
  have c1 : y.mem (PB + 3 + I) = m₀ (PB + 3 + I) := hm _ hB₁
  have c2 : y.mem (m₀ (PB + 3 + I) + 2 + (X1 * n + Y1)) = m₀ (m₀ (PB + 3 + I) + 2 + (X1 * n + Y1)) :=
    hm _ (by omega)
  have c3 : y.mem (PW + 1 + Q + S * (d + 1)) = m₀ (PW + 1 + Q + S * (d + 1)) := hm _ (by omega)
  have c4 : y.mem (PC + (I * (d * d) + Q * d + H)) = m₀ (PC + (I * (d * d) + Q * d + H)) := hm _ (by omega)
  have c5 : y.mem (d - 1 - Q + 1 + PW + (1 - Z) * (d + 1)) = m₀ (d - 1 - Q + 1 + PW + (1 - Z) * (d + 1)) :=
    hm _ (by omega)
  have c6 : y.mem (PY + 3 + I) = m₀ (PY + 3 + I) := hm _ hY₁
  have c7 : y.mem (m₀ (PY + 3 + I) + 2 + J * d + Col) = m₀ (m₀ (PY + 3 + I) + 2 + J * d + Col) :=
    hm _ (by omega)
  have c8 : y.mem (Row + 2 + T) = m₀ (Row + 2 + T) := hm _ (by omega)
  have c9 : y.mem (K + 1 + (I * (d * d) + Q * d + H)) = m₀ (K + 1 + (I * (d * d) + Q * d + H)) :=
    hm _ (by omega)
  have c10 : y.mem (DZ + Nz) = m₀ (DZ + Nz) := hm _ (by omega)
  have c11 : y.mem (S1 + 2 + T) = m₀ (S1 + 2 + T) := hm _ (by omega)
  have hfitV : ∀ v, v ≤ decBound f₀ p m n d → Fits w v := fun v hv => hV.of_le hv
  have hBd : decBound f₀ p m n d = f₀ + m * d * (n * d) + p * d * d + d * (d * d) + d + 4 := rfl
  unfold dec1
  wram_exec [hfitV, hee, htt, y_cD, y_cN, y_cND, y_cDD, y_cDm1, y_cDp1, y_cPB, y_cPY, y_cPC, y_cPW, y_cK, y_cDZ, y_cT, hr, hs, hX1, hX2, hY1, hY2, hU, hJ, hI, hQ, hH, hS, hZ, hNz, hCol,
    hS1', hRm, hRow, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  · -- an input code
    refine ⟨rfl, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      have n10 : q ≠ uq := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n11 : q ≠ jp := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n12 : q ≠ ii := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n13 : q ≠ q1 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n14 : q ≠ hh := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n15 : q ≠ jj := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n16 : q ≠ vv := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n17 : q ≠ zz := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n18 : q ≠ ww := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n19 : q ≠ o1 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n20 : q ≠ o2 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n21 : q ≠ o3 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n22 : q ≠ o4 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n23 : q ≠ uu := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      wram_simp
    all_goals wram_simp
    all_goals simp only [dec1U, dec1P1, dec1P2, dec1P3, dec1P4, code1, hr, hs, hX1, hX2, hY1, hY2, hU, hJ, hI, hQ,
      hH, hS, hZ, hNz, hCol, hS1', hRm, hRow, hc, ite_true]
  · -- a candidate
    refine ⟨rfl, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      have n10 : q ≠ uq := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n11 : q ≠ jp := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n12 : q ≠ ii := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n13 : q ≠ q1 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n14 : q ≠ hh := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n15 : q ≠ jj := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n16 : q ≠ vv := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n17 : q ≠ zz := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n18 : q ≠ ww := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n19 : q ≠ o1 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n20 : q ≠ o2 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n21 : q ≠ o3 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n22 : q ≠ o4 := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      have n23 : q ≠ uu := (fin_ne_of_lt (c := 160) (by decide) hq).symm
      wram_simp
    all_goals wram_simp
    all_goals simp only [dec1U, dec1P1, dec1P2, dec1P3, dec1P4, code1, hr, hs, hX1, hX2, hY1, hY2, hU, hJ, hI, hQ,
      hH, hS, hZ, hNz, hCol, hS1', hRm, hRow, hc, ite_false]

end EvDec

end ShortestVectorLIP.WordRAM.IqsW
