import ShortestVectorLIP.WordRAM.IQS.GridTest

/-!
# [IQS18] on the word RAM, IX: the rank tests as a code of `TestSpec`

The grid test (`GridTest.lean`) packaged as a code of the contract `TestSpec mode` (`Specs.lean`), for every code of
`EvSpec mode`: **`GridTestW.testSpec E : TestSpec mode`**, with the closed form of its cost (`GridTestW.time_le`). It
proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace GridTestW

/-- Monomials in six bases at least `1` are monotone in the exponents. -/
theorem mono6_le {P K D R H L a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ f₁ f₂ g₁ g₂ : ℕ} (hP : 1 ≤ P) (hK : 1 ≤ K) (hD : 1 ≤ D)
    (hR : 1 ≤ R) (hH : 1 ≤ H) (hL : 1 ≤ L) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) (he : e₁ ≤ e₂)
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    P ^ a₁ * K ^ b₁ * D ^ c₁ * R ^ e₁ * H ^ f₁ * L ^ g₁ ≤ P ^ a₂ * K ^ b₂ * D ^ c₂ * R ^ e₂ * H ^ f₂ * L ^ g₂ :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hP ha)
    (Nat.pow_le_pow_right hK hb)) (Nat.pow_le_pow_right hD hc)) (Nat.pow_le_pow_right hR he))
    (Nat.pow_le_pow_right hH hf)) (Nat.pow_le_pow_right hL hg)

/-- The constant of the closed form of the grid test. -/
def closedC {mode : Bool} (E : EvSpec mode) : ℕ := 4 * (E.C * 4 ^ E.eL + 2 ^ 17 * 11664 + 32) + 20

/-- The number of grid points: `(2 d r + 1)² ≤ 4 (r + 1)² (d + 1)²`. -/
theorem grid_sq_le (d r : ℕ) : (r * (2 * d) + 1) * (r * (2 * d) + 1) ≤ 4 * ((r + 1) ^ 2 * (d + 1) ^ 2) := by
  have h1 : r * (2 * d) + 1 ≤ 2 * ((r + 1) * (d + 1)) := by nlinarith
  calc (r * (2 * d) + 1) * (r * (2 * d) + 1) ≤ (2 * ((r + 1) * (d + 1))) * (2 * ((r + 1) * (d + 1))) :=
        Nat.mul_le_mul h1 h1
    _ = 4 * ((r + 1) ^ 2 * (d + 1) ^ 2) := by ring

/-- The bits of the grid coordinates: `gtBits d r l + 1 ≤ 4 (l + 1)(r + 1)(d + 1)`. -/
theorem gtBits_succ_le (d r l : ℕ) : gtBits d r l + 1 ≤ 4 * ((l + 1) * (r + 1) * (d + 1)) := by
  unfold gtBits
  have h1 : Nat.size (r * (2 * d) + 1 + r) ≤ r * (2 * d) + 1 + r := Nat.size_le_self _
  have h2 : r * (2 * d) + 1 + r ≤ 3 * ((r + 1) * (d + 1)) := by nlinarith
  have h3 : 1 ≤ (r + 1) * (d + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h4 : (l + 1) * 1 ≤ (l + 1) * ((r + 1) * (d + 1)) := Nat.mul_le_mul_left _ h3
  have h5 : 1 * ((r + 1) * (d + 1)) ≤ (l + 1) * ((r + 1) * (d + 1)) := Nat.mul_le_mul_right _ (by omega)
  have e : (l + 1) * (r + 1) * (d + 1) = (l + 1) * ((r + 1) * (d + 1)) := by ring
  rw [e]
  omega

/-- The height of the tested matrices: `gtExp p d h l + 1 ≤ 27 (d + 1)² (l + 1)(h + 1)(p + 1)`. -/
theorem gtExp_succ_le (p d h l : ℕ) : gtExp p d h l + 1 ≤ 27 * ((d + 1) ^ 2 * (l + 1) * (h + 1) * (p + 1)) := by
  obtain ⟨A, hA⟩ : ∃ A, A = (d + 1) ^ 2 * (l + 1) * (h + 1) * (p + 1) := ⟨_, rfl⟩
  rw [← hA]
  have hlhp : 1 ≤ (l + 1) * (h + 1) * (p + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hD2 : (d + 1) ^ 2 ≤ A := by
    calc (d + 1) ^ 2 = (d + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (d + 1) ^ 2 * ((l + 1) * (h + 1) * (p + 1)) := Nat.mul_le_mul_left _ hlhp
      _ = A := by rw [hA]; ring
  have hdsq : d ^ 2 ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hd : d ≤ (d + 1) ^ 2 := by nlinarith
  have hld : l * d ≤ (l + 1) * (d + 1) ^ 2 := Nat.mul_le_mul (by omega) hd
  have hdhp : 1 ≤ (d + 1) ^ 2 * (h + 1) * (p + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hA' : (l + 1) * (d + 1) ^ 2 ≤ A := by
    calc (l + 1) * (d + 1) ^ 2 = (l + 1) * (d + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (l + 1) * (d + 1) ^ 2 * ((h + 1) * (p + 1)) :=
          Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 (by positivity))
      _ = A := by rw [hA]; ring
  have hL : l + 1 ≤ A := by
    calc l + 1 = (l + 1) * 1 := (mul_one _).symm
      _ ≤ (l + 1) * ((d + 1) ^ 2 * (h + 1) * (p + 1)) := Nat.mul_le_mul_left _ hdhp
      _ = A := by rw [hA]; ring
  have hH : h + 1 ≤ A := by
    calc h + 1 = (h + 1) * 1 := (mul_one _).symm
      _ ≤ (h + 1) * ((d + 1) ^ 2 * (l + 1) * (p + 1)) :=
          Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 (by positivity))
      _ = A := by rw [hA]; ring
  have hP : p + 1 ≤ A := by
    calc p + 1 = (p + 1) * 1 := (mul_one _).symm
      _ ≤ (p + 1) * ((d + 1) ^ 2 * (l + 1) * (h + 1)) :=
          Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 (by positivity))
      _ = A := by rw [hA]; ring
  have hsp : Nat.size p ≤ p := Nat.size_le_self p
  unfold gtExp
  have e : 2 * l * d = 2 * (l * d) := by ring
  rw [e]
  omega

/-- The cost of the rank in the bases `K = m + n + 1`, `D = d + 1`. -/
theorem isoRankCost_le_KD (m n d b : ℕ) :
    isoRankCost (m * d * d) (n * d * d) b ≤ 2 ^ 17 * ((m + n + 1) ^ 7 * (d + 1) ^ 14) * (b + 1) ^ 2 := by
  have h1 : m * d * d + 1 ≤ (m + n + 1) * (d + 1) ^ 2 := by nlinarith
  have h2 : n * d * d + 1 ≤ (m + n + 1) * (d + 1) ^ 2 := by nlinarith
  have h3 := isoRankCost_le (m * d * d) (n * d * d) b
  generalize m * d * d + 1 = A at h1 h3
  generalize n * d * d + 1 = A' at h2 h3
  generalize isoRankCost (m * d * d) (n * d * d) b = I at h3 ⊢
  generalize m + n + 1 = K at h1 h2 ⊢
  generalize d + 1 = D at h1 h2 ⊢
  generalize b + 1 = B at h3 ⊢
  calc I ≤ 2 ^ 17 * A * A' ^ 6 * B ^ 2 := h3
    _ ≤ 2 ^ 17 * (K * D ^ 2) * (K * D ^ 2) ^ 6 * B ^ 2 := by gcongr
    _ = 2 ^ 17 * (K ^ 7 * D ^ 14) * B ^ 2 := by ring

/-- The closed form in opaque bases `P, K, D, R, H, L ≥ 1` (the arithmetic of `time_le`). -/
theorem time_le_aux {C eP eMN eD eH eL P K D R H L X T₁ T₂ l' E' : ℕ} (hP : 1 ≤ P) (hK : 1 ≤ K) (hD : 1 ≤ D)
    (hR : 1 ≤ R) (hH : 1 ≤ H) (hL : 1 ≤ L) (hX : X ≤ 4 * (R ^ 2 * D ^ 2)) (hl' : l' + 1 ≤ 4 * (L * R * D))
    (hE' : E' + 1 ≤ 27 * (D ^ 2 * (l' + 1) * H * P)) (hT₂ : T₂ ≤ 2 ^ 17 * (K ^ 7 * D ^ 14) * (E' + 1) ^ 2)
    (hT₁ : T₁ ≤ C * P ^ eP * K ^ eMN * D ^ eD * H ^ eH * (l' + 1) ^ eL) :
    X * (T₁ + T₂ + 30 + 2) + 20 ≤ (4 * (C * 4 ^ eL + 2 ^ 17 * 11664 + 32) + 20) * P ^ (eP + 2) *
      K ^ (eMN + 7) * D ^ (eD + eL + 22) * R ^ (eL + 4) * H ^ (eH + 2) * L ^ (eL + 2) := by
  -- the evaluation
  have hpow : (l' + 1) ^ eL ≤ 4 ^ eL * (L ^ eL * R ^ eL * D ^ eL) := by
    calc (l' + 1) ^ eL ≤ (4 * (L * R * D)) ^ eL := Nat.pow_le_pow_left hl' _
      _ = 4 ^ eL * (L ^ eL * R ^ eL * D ^ eL) := by rw [mul_pow, mul_pow, mul_pow]
  have hT₁' : T₁ ≤ C * 4 ^ eL * (P ^ eP * K ^ eMN * D ^ (eD + eL) * R ^ eL * H ^ eH * L ^ eL) := by
    calc T₁ ≤ C * P ^ eP * K ^ eMN * D ^ eD * H ^ eH * (l' + 1) ^ eL := hT₁
      _ ≤ C * P ^ eP * K ^ eMN * D ^ eD * H ^ eH * (4 ^ eL * (L ^ eL * R ^ eL * D ^ eL)) :=
          Nat.mul_le_mul_left _ hpow
      _ = C * 4 ^ eL * (P ^ eP * K ^ eMN * D ^ (eD + eL) * R ^ eL * H ^ eH * L ^ eL) := by ring
  -- the rank
  have hE'2 : (E' + 1) ^ 2 ≤ 11664 * (P ^ 2 * D ^ 6 * R ^ 2 * H ^ 2 * L ^ 2) := by
    calc (E' + 1) ^ 2 ≤ (27 * (D ^ 2 * (l' + 1) * H * P)) ^ 2 := Nat.pow_le_pow_left hE' 2
      _ ≤ (27 * (D ^ 2 * (4 * (L * R * D)) * H * P)) ^ 2 := by gcongr
      _ = 11664 * (P ^ 2 * D ^ 6 * R ^ 2 * H ^ 2 * L ^ 2) := by ring
  have hT₂' : T₂ ≤ 2 ^ 17 * 11664 * (P ^ 2 * K ^ 7 * D ^ 20 * R ^ 2 * H ^ 2 * L ^ 2) := by
    calc T₂ ≤ 2 ^ 17 * (K ^ 7 * D ^ 14) * (E' + 1) ^ 2 := hT₂
      _ ≤ 2 ^ 17 * (K ^ 7 * D ^ 14) * (11664 * (P ^ 2 * D ^ 6 * R ^ 2 * H ^ 2 * L ^ 2)) :=
          Nat.mul_le_mul_left _ hE'2
      _ = 2 ^ 17 * 11664 * (P ^ 2 * K ^ 7 * D ^ 20 * R ^ 2 * H ^ 2 * L ^ 2) := by ring
  -- one monomial for both
  obtain ⟨M, hM⟩ : ∃ M, M = P ^ (eP + 2) * K ^ (eMN + 7) * D ^ (eD + eL + 20) * R ^ (eL + 2) * H ^ (eH + 2) *
      L ^ (eL + 2) := ⟨_, rfl⟩
  have hM1 : P ^ eP * K ^ eMN * D ^ (eD + eL) * R ^ eL * H ^ eH * L ^ eL ≤ M := by
    rw [hM]; exact mono6_le hP hK hD hR hH hL (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hM2 : P ^ 2 * K ^ 7 * D ^ 20 * R ^ 2 * H ^ 2 * L ^ 2 ≤ M := by
    rw [hM]; exact mono6_le hP hK hD hR hH hL (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hM0 : 1 ≤ M := by rw [hM]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨C', hC'⟩ : ∃ C', C' = C * 4 ^ eL + 2 ^ 17 * 11664 + 32 := ⟨_, rfl⟩
  have hit : T₁ + T₂ + 30 + 2 ≤ C' * M := by
    have e1 := Nat.mul_le_mul_left (C * 4 ^ eL) hM1
    have e2 := Nat.mul_le_mul_left (2 ^ 17 * 11664) hM2
    have e3 : C' * M = C * 4 ^ eL * M + 2 ^ 17 * 11664 * M + 32 * M := by rw [hC']; ring
    omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = R ^ 2 * D ^ 2 * M := ⟨_, rfl⟩
  have hZ1 : 1 ≤ Z := by rw [hZ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hfin : X * (T₁ + T₂ + 30 + 2) + 20 ≤ (4 * C' + 20) * Z := by
    have e1 : X * (T₁ + T₂ + 30 + 2) ≤ 4 * (R ^ 2 * D ^ 2) * (C' * M) := Nat.mul_le_mul hX hit
    have e2 : 4 * (R ^ 2 * D ^ 2) * (C' * M) = 4 * C' * Z := by rw [hZ]; ring
    have e3 : (4 * C' + 20) * Z = 4 * C' * Z + 20 * Z := by ring
    omega
  calc X * (T₁ + T₂ + 30 + 2) + 20 ≤ (4 * C' + 20) * Z := hfin
    _ = (4 * (C * 4 ^ eL + 2 ^ 17 * 11664 + 32) + 20) * P ^ (eP + 2) * K ^ (eMN + 7) * D ^ (eD + eL + 22) *
        R ^ (eL + 4) * H ^ (eH + 2) * L ^ (eL + 2) := by
      rw [hZ, hM, hC']; ring

/-- **The closed form of the grid test**:
`time ≤ C (p + 1)^{eP + 2} (m + n + 1)^{eMN + 7} (d + 1)^{eD + eL + 22} (r + 1)^{eL + 4} (h + 1)^{eH + 2} (l + 1)^{eL + 2}`
for the exponents `eP, eMN, eD, eH, eL` of the evaluation. -/
theorem time_le {mode : Bool} (E : EvSpec mode) (p m n d r h l : ℕ) :
    time E p m n d r h l ≤ closedC E * (p + 1) ^ (E.eP + 2) * (m + n + 1) ^ (E.eMN + 7) *
      (d + 1) ^ (E.eD + E.eL + 22) * (r + 1) ^ (E.eL + 4) * (h + 1) ^ (E.eH + 2) * (l + 1) ^ (E.eL + 2) := by
  have hE' := gtExp_succ_le p d h (gtBits d r l)
  have hT₂ := isoRankCost_le_KD m n d (gtExp p d h (gtBits d r l))
  have hT₁ := E.time_le p m n d h (gtBits d r l)
  have hEq : time E p m n d r h l = (r * (2 * d) + 1) * (r * (2 * d) + 1) *
      (E.time p m n d h (gtBits d r l) + isoRankCost (m * d * d) (n * d * d) (gtExp p d h (gtBits d r l)) + 30 + 2) +
      20 := rfl
  rw [hEq]
  exact time_le_aux (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (grid_sq_le d r)
    (gtBits_succ_le d r l) hE' hT₂ hT₁

/-- **The grid test as a code of `TestSpec mode`**, for the code `E` of `EvSpec mode`. -/
def testSpec {mode : Bool} (E : EvSpec mode) : TestSpec mode where
  program := program mode E.program
  time := time E
  time_mono := time_mono E
  C := closedC E
  eP := E.eP + 2
  eMN := E.eMN + 7
  eD := E.eD + E.eL + 22
  eR := E.eL + 4
  eH := E.eH + 2
  eL := E.eL + 2
  time_le := time_le E
  exec := exec E

/-- The program of `testSpec E` is the grid test on the program of `E` (one fixed program per code of `EvSpec`). -/
theorem testSpec_program {mode : Bool} (E : EvSpec mode) : (testSpec E).program = program mode E.program := rfl

/-- The cost of `testSpec E`. -/
theorem testSpec_time {mode : Bool} (E : EvSpec mode) : (testSpec E).time = time E := rfl

end GridTestW

end ShortestVectorLIP.WordRAM.IqsW
