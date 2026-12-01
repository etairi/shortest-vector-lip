import ShortestVectorLIP.WordRAM.IQS.RoundUpRankW

/-!
# [IQS18] on the word RAM, XIII: `RoundUpRank` as a code of `RoundUpRankSpec`

The program of `RoundUpRankW.lean` packaged as a code of the contract `RoundUpRankSpec` (`Specs.lean`), for every
pair of codes of the two rank tests: **`RoundUpRankW.spec S₁ S₂ : RoundUpRankSpec`**, with the monotonicity and the
closed form of its cost. It proves no numbered lemma of the paper.

## The closed form

With `P = p + 1`, `K = m + n + 1`, `D = d + 1`, `R = r + 1`, `H = h + 1` and `Z = P D³ R` (the products `q K'` of
data reduction, `q = p d² ≤ P D²`, `K' ≤ 2 R D` candidates):
`time ≤ 3 Z T₁ + 3 Z T₂ + 538 Z + 16 D³ R²` (`time_le_Z`), where `T₁`, `T₂` are the costs of one test of line 5 and of
line 8 (`r₁ + 1 ≤ 2 R D`, `r d + 1 ≤ R D`, `size r₁ + 1 ≤ 2 R D`) and `16 D³ R²` bounds the word bound `fitW d r` of
the tests (`fitW_le`). With the closed forms of `S₁` and `S₂` this gives `time ≤ C P^{eP} K^{eMN} D^{eD} R^{eR} H^{eH}`
for
`eP = eP₁ + eP₂ + 2`, `eMN = eMN₁ + eMN₂`, `eD = eD₁ + eR₁ + eD₂ + eR₂ + eL₂ + 4`, `eR = eR₁ + eR₂ + eL₂ + 2`,
`eH = eH₁ + eH₂` and `C = 3 C₁ 2^{eR₁} + 3 C₂ 2^{eL₂} + 554` (`time_le`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace RoundUpRankW

open SelMatW (famAlloc famTime famAlloc_mono famTime_mono)

/-! ### Monotonicity -/

/-- The cost of the core of data reduction is monotone. -/
theorem drTime_mono {q q' N N' T T' : ℕ} (hq : q ≤ q') (hN : N ≤ N') (hT : T ≤ T') :
    DataReduceW.time q N T ≤ DataReduceW.time q' N' T' := by
  unfold DataReduceW.time DataReduceW.outerTime
  have h1 := Nat.mul_le_mul hN (Nat.add_le_add_right hT 12)
  have h2 := Nat.mul_le_mul hq (Nat.add_le_add_right (Nat.add_le_add_right h1 14) 2)
  omega

/-- **The cost of `RoundUpRankW` is monotone.** -/
theorem time_mono (S₁ : TestSpec false) (S₂ : TestSpec true) {p m n d r h p' m' n' d' r' h' : ℕ} (hp : p ≤ p')
    (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hr : r ≤ r') (hh : h ≤ h') :
    time S₁ S₂ p m n d r h ≤ time S₁ S₂ p' m' n' d' r' h' := by
  have hq : p * (d * d) ≤ p' * (d' * d') := Nat.mul_le_mul hp (Nat.mul_le_mul hd hd)
  have hns := nS_mono hd hr
  have hr1 := r1_mono hd hr
  have hrd : r * d ≤ r' * d' := Nat.mul_le_mul hr hd
  have hT1 : T1 S₁ p m n d r h ≤ T1 S₁ p' m' n' d' r' h' :=
    S₁.time_mono hp hm hn hd hr1 hh le_rfl
  have hT2 : T2 S₂ p m n d r h ≤ T2 S₂ p' m' n' d' r' h' :=
    S₂.time_mono hp hm hn hd hrd hh (l2_mono hd hr)
  have hfa := famAlloc_mono hp hd hd
  have hcf := CodeFamW.time_mono hp hd
  have hA : timeA p d r ≤ timeA p' d' r' := by
    unfold timeA
    have := AffFillW.time_mono hns
    have := RatSlotsW.time_mono hns
    have := AffFillW.time_mono hq
    omega
  have hB : timeB S₁ p m n d r h ≤ timeB S₁ p' m' n' d' r' h' := by
    unfold timeB
    have := drTime_mono hq (Nat.add_le_add_right hr1 1) hT1
    have := AffFillW.time_mono hq
    omega
  have hC : timeC S₂ p m n d r h ≤ timeC S₂ p' m' n' d' r' h' := by
    unfold timeC
    have := drTime_mono hq (Nat.add_le_add_right hrd 1) hT2
    omega
  have hM : memB p d r ≤ memB p' d' r' := by unfold memB; omega
  have hW := fitW_mono hd hr
  unfold time
  omega

/-! ### The closed form -/

/-- Monomials in five bases at least `1` are monotone in the exponents. -/
theorem mono5_le {P K D R H a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ f₁ f₂ : ℕ} (hP : 1 ≤ P) (hK : 1 ≤ K) (hD : 1 ≤ D)
    (hR : 1 ≤ R) (hH : 1 ≤ H) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) (he : e₁ ≤ e₂) (hf : f₁ ≤ f₂) :
    P ^ a₁ * K ^ b₁ * D ^ c₁ * R ^ e₁ * H ^ f₁ ≤ P ^ a₂ * K ^ b₂ * D ^ c₂ * R ^ e₂ * H ^ f₂ :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hP ha)
    (Nat.pow_le_pow_right hK hb)) (Nat.pow_le_pow_right hD hc)) (Nat.pow_le_pow_right hR he))
    (Nat.pow_le_pow_right hH hf)

/-- `q = p d² ≤ Z`. -/
theorem q_le_Z (p d r : ℕ) : p * (d * d) ≤ (p + 1) * (d + 1) ^ 3 * (r + 1) := by
  have h1 : d * d ≤ (d + 1) ^ 3 := by nlinarith
  calc p * (d * d) ≤ (p + 1) * (d + 1) ^ 3 := Nat.mul_le_mul (by omega) h1
    _ = (p + 1) * (d + 1) ^ 3 * 1 := (mul_one _).symm
    _ ≤ (p + 1) * (d + 1) ^ 3 * (r + 1) := Nat.mul_le_mul_left _ (by omega)

/-- `R D ≤ Z`. -/
theorem rd_le_Z (p d r : ℕ) : (r + 1) * (d + 1) ≤ (p + 1) * (d + 1) ^ 3 * (r + 1) := by
  have h1 : (d + 1) ≤ (d + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  calc (r + 1) * (d + 1) ≤ (r + 1) * (d + 1) ^ 3 := Nat.mul_le_mul_left _ h1
    _ = 1 * (d + 1) ^ 3 * (r + 1) := by ring
    _ ≤ (p + 1) * (d + 1) ^ 3 * (r + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

/-- `P D² ≤ Z`. -/
theorem pdd_le_Z (p d r : ℕ) : (p + 1) * (d + 1) ^ 2 ≤ (p + 1) * (d + 1) ^ 3 * (r + 1) := by
  have h1 : (d + 1) ^ 2 ≤ (d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  calc (p + 1) * (d + 1) ^ 2 ≤ (p + 1) * (d + 1) ^ 3 := Nat.mul_le_mul_left _ h1
    _ = (p + 1) * (d + 1) ^ 3 * 1 := (mul_one _).symm
    _ ≤ (p + 1) * (d + 1) ^ 3 * (r + 1) := Nat.mul_le_mul_left _ (by omega)

/-- `r₁ + 1 ≤ 2 R D`. -/
theorem r1_succ_le (d r : ℕ) : r1 d r + 1 ≤ 2 * ((r + 1) * (d + 1)) := by
  unfold r1
  have : (r - 1) * d ≤ r * d := Nat.mul_le_mul_right d (Nat.sub_le r 1)
  nlinarith

/-- `r d + 1 ≤ R D`. -/
theorem rd_succ_le (d r : ℕ) : r * d + 1 ≤ (r + 1) * (d + 1) := by nlinarith

/-- **The word bound of the tests**: `fitW d r ≤ 16 D³ R²`. -/
theorem fitW_le (d r : ℕ) : fitW d r ≤ 16 * ((d + 1) ^ 3 * (r + 1) ^ 2) := by
  have hA : r1 d r ≤ (r + 1) * (d + 1) := by
    unfold r1
    have h1 : (r - 1) * d ≤ r * d := Nat.mul_le_mul_right d (Nat.sub_le r 1)
    have h2 : (r + 1) * (d + 1) = r * d + r + d + 1 := by ring
    omega
  have hN2 : r * d * (2 * d) + 1 + r * d ≤ 2 * ((r + 1) * (d + 1) ^ 2) := by
    have e : 2 * ((r + 1) * (d + 1) ^ 2) =
        r * d * (2 * d) + 1 + r * d + (3 * (r * d) + 2 * r + 2 * (d * d) + 4 * d + 1) := by ring
    omega
  have hN1 : r1 d r * (2 * d) + 1 + r1 d r ≤ 2 * ((r + 1) * (d + 1) ^ 2) + 1 := by
    have h1 : r1 d r * (2 * d + 1) ≤ (r + 1) * (d + 1) * (2 * d + 2) := Nat.mul_le_mul hA (by omega)
    have e1 : r1 d r * (2 * d + 1) = r1 d r * (2 * d) + r1 d r := by ring
    have e2 : (r + 1) * (d + 1) * (2 * d + 2) = 2 * ((r + 1) * (d + 1) ^ 2) := by ring
    omega
  have h4 : 4 * r1 d r * (r * d * (2 * d) + 1 + r * d) ≤ 8 * ((d + 1) ^ 3 * (r + 1) ^ 2) := by
    calc 4 * r1 d r * (r * d * (2 * d) + 1 + r * d) ≤ 4 * ((r + 1) * (d + 1)) * (2 * ((r + 1) * (d + 1) ^ 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hA) hN2
      _ = 8 * ((d + 1) ^ 3 * (r + 1) ^ 2) := by
          generalize d + 1 = D
          generalize r + 1 = R
          ring
  have h5 : (r + 1) * (d + 1) ^ 2 ≤ (d + 1) ^ 3 * (r + 1) ^ 2 := by
    have a1 : (d + 1) ^ 2 ≤ (d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a2 : r + 1 ≤ (r + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
    calc (r + 1) * (d + 1) ^ 2 ≤ (r + 1) ^ 2 * (d + 1) ^ 3 := Nat.mul_le_mul a2 a1
      _ = (d + 1) ^ 3 * (r + 1) ^ 2 := Nat.mul_comm _ _
  have h6 : 1 ≤ (d + 1) ^ 3 * (r + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold fitW
  omega

/-- **The cost against `Z = P D³ R`**: `time ≤ 3 Z T₁ + 3 Z T₂ + 538 Z + 16 D³ R²`. -/
theorem time_le_Z (S₁ : TestSpec false) (S₂ : TestSpec true) (p m n d r h : ℕ) :
    time S₁ S₂ p m n d r h ≤ 3 * ((p + 1) * (d + 1) ^ 3 * (r + 1) * T1 S₁ p m n d r h) +
      3 * ((p + 1) * (d + 1) ^ 3 * (r + 1) * T2 S₂ p m n d r h) + 538 * ((p + 1) * (d + 1) ^ 3 * (r + 1)) +
      16 * ((d + 1) ^ 3 * (r + 1) ^ 2) := by
  have hW := fitW_le d r
  have hq := q_le_Z p d r
  have hrd := rd_le_Z p d r
  have hpdd := pdd_le_Z p d r
  have hp1 : p + 1 ≤ (p + 1) * (d + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hN1 := r1_succ_le d r
  have hN2 := rd_succ_le d r
  have hns : nS d r ≤ 3 * ((r + 1) * (d + 1)) := by unfold nS; omega
  have hpd : p * (d * d) ≤ (p + 1) * (d + 1) ^ 2 := by nlinarith
  have hdd : d * d ≤ (d + 1) ^ 2 := by nlinarith
  have hpd' : p * (d * d) * 16 ≤ 16 * ((p + 1) * (d + 1) ^ 2) := by omega
  -- the products of data reduction
  have hqN1 : p * (d * d) * (r1 d r + 1) ≤ 2 * ((p + 1) * (d + 1) ^ 3 * (r + 1)) := by
    calc p * (d * d) * (r1 d r + 1) ≤ ((p + 1) * (d + 1) ^ 2) * (2 * ((r + 1) * (d + 1))) := Nat.mul_le_mul hpd hN1
      _ = 2 * ((p + 1) * (d + 1) ^ 3 * (r + 1)) := by ring
  have hqN2 : p * (d * d) * (r * d + 1) ≤ 2 * ((p + 1) * (d + 1) ^ 3 * (r + 1)) := by
    calc p * (d * d) * (r * d + 1) ≤ ((p + 1) * (d + 1) ^ 2) * (2 * ((r + 1) * (d + 1))) :=
          Nat.mul_le_mul hpd (by omega)
      _ = 2 * ((p + 1) * (d + 1) ^ 3 * (r + 1)) := by ring
  have hpdfa : (p + 1) * (d * d + 2) ≤ 3 * ((p + 1) * (d + 1) ^ 2) := by
    have : d * d + 2 ≤ 3 * (d + 1) ^ 2 := by nlinarith
    calc (p + 1) * (d * d + 2) ≤ (p + 1) * (3 * (d + 1) ^ 2) := Nat.mul_le_mul_left _ this
      _ = 3 * ((p + 1) * (d + 1) ^ 2) := by ring
  have hpcf : p * (d * d * (9 + 7) + 10 + 9) ≤ 35 * ((p + 1) * (d + 1) ^ 2) := by
    have : d * d * (9 + 7) + 10 + 9 ≤ 35 * (d + 1) ^ 2 := by nlinarith
    calc p * (d * d * (9 + 7) + 10 + 9) ≤ (p + 1) * (35 * (d + 1) ^ 2) := Nat.mul_le_mul (by omega) this
      _ = 35 * ((p + 1) * (d + 1) ^ 2) := by ring
  -- generalize
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (p + 1) * (d + 1) ^ 3 * (r + 1) := ⟨_, rfl⟩
  rw [← hZ] at hq hrd hpdd hqN1 hqN2 ⊢
  have hZ1 : 1 ≤ Z := by rw [hZ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨t₁, ht₁⟩ : ∃ t, T1 S₁ p m n d r h = t := ⟨_, rfl⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t, T2 S₂ p m n d r h = t := ⟨_, rfl⟩
  have hd1 : DataReduceW.time (p * (d * d)) (r1 d r + 1) t₁ ≤ 2 * (Z * t₁) + 44 * Z := by
    unfold DataReduceW.time DataReduceW.outerTime
    have e : p * (d * d) * ((r1 d r + 1) * (t₁ + 12) + 14 + 2) =
        p * (d * d) * (r1 d r + 1) * t₁ + 12 * (p * (d * d) * (r1 d r + 1)) + 16 * (p * (d * d)) := by ring
    have f := Nat.mul_le_mul_right t₁ hqN1
    have e2 : 2 * Z * t₁ = 2 * (Z * t₁) := by ring
    omega
  have hd2 : DataReduceW.time (p * (d * d)) (r * d + 1) t₂ ≤ 2 * (Z * t₂) + 44 * Z := by
    unfold DataReduceW.time DataReduceW.outerTime
    have e : p * (d * d) * ((r * d + 1) * (t₂ + 12) + 14 + 2) =
        p * (d * d) * (r * d + 1) * t₂ + 12 * (p * (d * d) * (r * d + 1)) + 16 * (p * (d * d)) := by ring
    have f := Nat.mul_le_mul_right t₂ hqN2
    have e2 : 2 * Z * t₂ = 2 * (Z * t₂) := by ring
    omega
  have hZt₁ : t₁ ≤ Z * t₁ := Nat.le_mul_of_pos_left _ hZ1
  have hZt₂ : t₂ ≤ Z * t₂ := Nat.le_mul_of_pos_left _ hZ1
  unfold time timeA timeB timeC memB AffFillW.time RatSlotsW.time CodeFamW.time famTime SelMatW.coreTime famAlloc
  rw [ht₁, ht₂]
  omega

/-- The constant of the closed form. -/
def closedC (S₁ : TestSpec false) (S₂ : TestSpec true) : ℕ := 3 * (S₁.C * 2 ^ S₁.eR) + 3 * (S₂.C * 2 ^ S₂.eL) + 554

/-- **The closed form of `RoundUpRankW`**:
`time ≤ C (p + 1)^{eP} (m + n + 1)^{eMN} (d + 1)^{eD} (r + 1)^{eR} (h + 1)^{eH}` with the exponents of the module doc. -/
theorem time_le (S₁ : TestSpec false) (S₂ : TestSpec true) (p m n d r h : ℕ) :
    time S₁ S₂ p m n d r h ≤ closedC S₁ S₂ * (p + 1) ^ (S₁.eP + S₂.eP + 2) * (m + n + 1) ^ (S₁.eMN + S₂.eMN) *
      (d + 1) ^ (S₁.eD + S₁.eR + S₂.eD + S₂.eR + S₂.eL + 4) * (r + 1) ^ (S₁.eR + S₂.eR + S₂.eL + 2) *
      (h + 1) ^ (S₁.eH + S₂.eH) := by
  have hZ := time_le_Z S₁ S₂ p m n d r h
  have hT1 := S₁.time_le p m n d (r1 d r) h 0
  have hT2 := S₂.time_le p m n d (r * d) h (l2 d r)
  have hN1 := r1_succ_le d r
  have hN2 := rd_succ_le d r
  have hl2 : l2 d r + 1 ≤ 2 * ((r + 1) * (d + 1)) := by
    have := Nat.size_le_self (r1 d r)
    unfold l2
    omega
  have hT1' : T1 S₁ p m n d r h = S₁.time p m n d (r1 d r) h 0 := rfl
  have hT2' : T2 S₂ p m n d r h = S₂.time p m n d (r * d) h (l2 d r) := rfl
  rw [hT1', hT2'] at hZ
  generalize S₁.time p m n d (r1 d r) h 0 = t₁ at hZ hT1
  generalize S₂.time p m n d (r * d) h (l2 d r) = t₂ at hZ hT2
  rw [Nat.zero_add, one_pow, mul_one] at hT1
  generalize r1 d r + 1 = N₁ at hT1 hN1
  generalize l2 d r + 1 = L₂ at hT2 hl2
  generalize r * d + 1 = N₂ at hT2 hN2
  have hP : 1 ≤ p + 1 := by omega
  have hK : 1 ≤ m + n + 1 := by omega
  have hD : 1 ≤ d + 1 := by omega
  have hR : 1 ≤ r + 1 := by omega
  have hH : 1 ≤ h + 1 := by omega
  generalize p + 1 = P at *
  generalize m + n + 1 = K at *
  generalize d + 1 = D at *
  generalize r + 1 = R at *
  generalize h + 1 = H at *
  -- the tests against the monomial
  obtain ⟨M, hM⟩ : ∃ M, M = P ^ (S₁.eP + S₂.eP + 2) * K ^ (S₁.eMN + S₂.eMN) *
      D ^ (S₁.eD + S₁.eR + S₂.eD + S₂.eR + S₂.eL + 4) * R ^ (S₁.eR + S₂.eR + S₂.eL + 2) * H ^ (S₁.eH + S₂.eH) :=
    ⟨_, rfl⟩
  have hZM : P * D ^ 3 * R ≤ M := by
    rw [hM]
    calc P * D ^ 3 * R = P ^ 1 * K ^ 0 * D ^ 3 * R ^ 1 * H ^ 0 := by ring
      _ ≤ _ := mono5_le hP hK hD hR hH (by omega) (by omega) (by omega) (by omega) (by omega)
  have hDR : D ^ 3 * R ^ 2 ≤ M := by
    rw [hM]
    calc D ^ 3 * R ^ 2 = P ^ 0 * K ^ 0 * D ^ 3 * R ^ 2 * H ^ 0 := by ring
      _ ≤ _ := mono5_le hP hK hD hR hH (by omega) (by omega) (by omega) (by omega) (by omega)
  have h1M : P * D ^ 3 * R * t₁ ≤ S₁.C * 2 ^ S₁.eR * M := by
    have hN1' : N₁ ^ S₁.eR ≤ 2 ^ S₁.eR * (R ^ S₁.eR * D ^ S₁.eR) := by
      calc N₁ ^ S₁.eR ≤ (2 * (R * D)) ^ S₁.eR := Nat.pow_le_pow_left hN1 _
        _ = 2 ^ S₁.eR * (R ^ S₁.eR * D ^ S₁.eR) := by rw [mul_pow, mul_pow]
    calc P * D ^ 3 * R * t₁
        ≤ P * D ^ 3 * R * (S₁.C * P ^ S₁.eP * K ^ S₁.eMN * D ^ S₁.eD * N₁ ^ S₁.eR * H ^ S₁.eH) :=
          Nat.mul_le_mul_left _ hT1
      _ ≤ P * D ^ 3 * R * (S₁.C * P ^ S₁.eP * K ^ S₁.eMN * D ^ S₁.eD * (2 ^ S₁.eR * (R ^ S₁.eR * D ^ S₁.eR)) *
          H ^ S₁.eH) := by gcongr
      _ = S₁.C * 2 ^ S₁.eR * (P ^ (S₁.eP + 1) * K ^ S₁.eMN * D ^ (S₁.eD + S₁.eR + 3) * R ^ (S₁.eR + 1) *
          H ^ S₁.eH) := by ring
      _ ≤ S₁.C * 2 ^ S₁.eR * M := by
          rw [hM]
          exact Nat.mul_le_mul_left _ (mono5_le hP hK hD hR hH (by omega) (by omega) (by omega) (by omega)
            (by omega))
  have h2M : P * D ^ 3 * R * t₂ ≤ S₂.C * 2 ^ S₂.eL * M := by
    have hN2' : N₂ ^ S₂.eR ≤ R ^ S₂.eR * D ^ S₂.eR := by
      calc N₂ ^ S₂.eR ≤ (R * D) ^ S₂.eR := Nat.pow_le_pow_left hN2 _
        _ = R ^ S₂.eR * D ^ S₂.eR := by rw [mul_pow]
    have hL2' : L₂ ^ S₂.eL ≤ 2 ^ S₂.eL * (R ^ S₂.eL * D ^ S₂.eL) := by
      calc L₂ ^ S₂.eL ≤ (2 * (R * D)) ^ S₂.eL := Nat.pow_le_pow_left hl2 _
        _ = 2 ^ S₂.eL * (R ^ S₂.eL * D ^ S₂.eL) := by rw [mul_pow, mul_pow]
    calc P * D ^ 3 * R * t₂
        ≤ P * D ^ 3 * R * (S₂.C * P ^ S₂.eP * K ^ S₂.eMN * D ^ S₂.eD * N₂ ^ S₂.eR * H ^ S₂.eH * L₂ ^ S₂.eL) :=
          Nat.mul_le_mul_left _ hT2
      _ ≤ P * D ^ 3 * R * (S₂.C * P ^ S₂.eP * K ^ S₂.eMN * D ^ S₂.eD * (R ^ S₂.eR * D ^ S₂.eR) * H ^ S₂.eH *
          (2 ^ S₂.eL * (R ^ S₂.eL * D ^ S₂.eL))) := by gcongr
      _ = S₂.C * 2 ^ S₂.eL * (P ^ (S₂.eP + 1) * K ^ S₂.eMN * D ^ (S₂.eD + S₂.eR + S₂.eL + 3) *
          R ^ (S₂.eR + S₂.eL + 1) * H ^ S₂.eH) := by ring
      _ ≤ S₂.C * 2 ^ S₂.eL * M := by
          rw [hM]
          exact Nat.mul_le_mul_left _ (mono5_le hP hK hD hR hH (by omega) (by omega) (by omega) (by omega)
            (by omega))
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = S₁.C * 2 ^ S₁.eR := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = S₂.C * 2 ^ S₂.eL := ⟨_, rfl⟩
  rw [← hc₁] at h1M
  rw [← hc₂] at h2M
  have e : closedC S₁ S₂ * P ^ (S₁.eP + S₂.eP + 2) * K ^ (S₁.eMN + S₂.eMN) *
      D ^ (S₁.eD + S₁.eR + S₂.eD + S₂.eR + S₂.eL + 4) * R ^ (S₁.eR + S₂.eR + S₂.eL + 2) * H ^ (S₁.eH + S₂.eH) =
      3 * (c₁ * M) + 3 * (c₂ * M) + 554 * M := by
    rw [hM, closedC, ← hc₁, ← hc₂]; ring
  rw [e]
  have f : 538 * (P * D ^ 3 * R) ≤ 538 * M := Nat.mul_le_mul_left _ hZM
  have f' : 16 * (D ^ 3 * R ^ 2) ≤ 16 * M := Nat.mul_le_mul_left _ hDR
  omega

/-! ### The code of `RoundUpRankSpec` -/

/-- **`RoundUpRank` as a code of `RoundUpRankSpec`**, for the codes `S₁`, `S₂` of its two rank tests. -/
def spec (S₁ : TestSpec false) (S₂ : TestSpec true) : RoundUpRankSpec where
  program := program S₁ S₂
  time := time S₁ S₂
  time_mono := time_mono S₁ S₂
  C := closedC S₁ S₂
  eP := S₁.eP + S₂.eP + 2
  eMN := S₁.eMN + S₂.eMN
  eD := S₁.eD + S₁.eR + S₂.eD + S₂.eR + S₂.eL + 4
  eR := S₁.eR + S₂.eR + S₂.eL + 2
  eH := S₁.eH + S₂.eH
  time_le := time_le S₁ S₂
  exec := exec S₁ S₂

/-- The program of `spec S₁ S₂` (one fixed program per pair of codes of the tests). -/
theorem spec_program (S₁ : TestSpec false) (S₂ : TestSpec true) : (spec S₁ S₂).program = program S₁ S₂ := rfl

/-- The cost of `spec S₁ S₂`. -/
theorem spec_time (S₁ : TestSpec false) (S₂ : TestSpec true) : (spec S₁ S₂).time = time S₁ S₂ := rfl

end RoundUpRankW

end ShortestVectorLIP.WordRAM.IqsW
