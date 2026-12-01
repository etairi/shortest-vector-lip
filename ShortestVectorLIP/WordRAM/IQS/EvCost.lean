import ShortestVectorLIP.WordRAM.IQS.EvExec

/-!
# [IQS18] on the word RAM: the closed form of the cost of the evaluation

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. This module bounds the instruction and cell bound
`EvW.time mode p m n d h l` in the shape of `EvSpec.time_le`:

`EvW.time mode p m n d h l ≤ 2^42 (p + 1)^3 (m + n + 1)^2 (d + 1)^19 (h + 1)^3 (l + 1)^3` (`EvW.time_le`).

The exponents come from `LinComb` (cubic in the number of vectors and in the bits) inside the sums of terms (`p d²`
terms of `O(h + d l + d²)` bits for each of the `m n d²` entries) and inside the rotations of `RegRepW` (entries of
`O(p d⁴ (h + d l))` bits). It proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace RatVec

namespace EvW

/-! ### Polynomial bounds of the pieces -/

/-- `RatMul.time n n ≤ 1000 (n + 1)²`. -/
theorem ratMulTime_sq (n : ℕ) : RatMul.time n n ≤ 1000 * (n + 1) ^ 2 := by unfold RatMul.time; nlinarith

/-- `RatMul.alloc n n ≤ 50 (n + 1)²`. -/
theorem ratMulAlloc_sq (n : ℕ) : RatMul.alloc n n ≤ 50 * (n + 1) ^ 2 := by unfold RatMul.alloc; nlinarith

/-- The bits of the factors. -/
theorem facBits_le (d h l : ℕ) : 4 * facBits d h l + 1 ≤ 61 * ((h + 1) * (d + 1) * (l + 1)) := by
  unfold facBits powBits
  nlinarith [Nat.zero_le h, Nat.zero_le d, Nat.zero_le l, Nat.zero_le (h * d), Nat.zero_le (h * l),
    Nat.zero_le (d * l), Nat.zero_le (h * d * l)]

/-- The bits of the entries of `LinComb` in the sums. -/
theorem linBits_le (d h l : ℕ) : zetaBits d + 4 * facBits d h l + 1 ≤ 65 * ((h + 1) * (d + 1) ^ 2 * (l + 1)) := by
  have h₁ := facBits_le d h l
  have h₂ : (h + 1) * (d + 1) * (l + 1) ≤ (h + 1) * (d + 1) ^ 2 * (l + 1) := by
    have : d + 1 ≤ (d + 1) ^ 2 := by nlinarith
    gcongr
  have h₃ : zetaBits d ≤ 4 * ((h + 1) * (d + 1) ^ 2 * (l + 1)) := by
    unfold zetaBits
    have : (d + 1) ^ 2 ≤ (h + 1) * (d + 1) ^ 2 * (l + 1) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_right ((d + 1) ^ 2) (show 1 ≤ h + 1 by omega)) (show 1 ≤ l + 1 by omega)
      simpa using this
    nlinarith
  omega

/-- The number of terms. -/
theorem numTerms_succ_le (mode : Bool) (p d : ℕ) : numTerms mode p d + 1 ≤ 2 * ((p + 1) * (d + 1) ^ 2) := by
  cases mode
  · show p * d * d + 1 ≤ _; nlinarith
  · show p * d + 1 ≤ _
    have h₁ : p * d + 1 ≤ (p + 1) * (d + 1) := by nlinarith
    have h₂ : (p + 1) * (d + 1) ≤ (p + 1) * (d + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    omega

/-- The bits of the operands of `PowW` and of `d a^{d−1} b`. -/
theorem powOps_le (d l : ℕ) : PowW.opBits d l + 1 ≤ 7 * ((d + 1) * (l + 1)) ∧
    dbpBits d l + 1 ≤ 7 * ((d + 1) * (l + 1)) := by
  unfold PowW.opBits dbpBits powBits
  constructor <;> nlinarith

/-- **Monomial dominance** for bases at least `1`. -/
theorem monomial_le {P S D H L a a' b b' e e' g g' k k' : ℕ} (hP : 1 ≤ P) (hS : 1 ≤ S) (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hL : 1 ≤ L) (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') (hg : g ≤ g') (hk : k ≤ k') :
    P ^ a * S ^ b * D ^ e * H ^ g * L ^ k ≤ P ^ a' * S ^ b' * D ^ e' * H ^ g' * L ^ k' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hP ha)
    (Nat.pow_le_pow_right hS hb)) (Nat.pow_le_pow_right hD he)) (Nat.pow_le_pow_right hH hg))
    (Nat.pow_le_pow_right hL hk)

/-- A monomial is at least `1`. -/
theorem one_le_monomial (P S D H L a b e g k : ℕ) (hP : 1 ≤ P) (hS : 1 ≤ S) (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hL : 1 ≤ L) : 1 ≤ P ^ a * S ^ b * D ^ e * H ^ g * L ^ k := by
  have := monomial_le (a := 0) (b := 0) (e := 0) (g := 0) (k := 0) (a' := a) (b' := b) (e' := e) (g' := g)
    (k' := k) hP hS hD hH hL (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  simpa using this

set_option maxHeartbeats 1000000 in
/-- **The sum of one entry.** -/
theorem sumProd_le (mode : Bool) (p d h l : ℕ) :
    SumProdW.time (numTerms mode p d) d (facBits d h l) (zetaBits d) 80 ≤
      10 ^ 11 * ((p + 1) ^ 3 * 1 ^ 0 * (d + 1) ^ 13 * (h + 1) ^ 3 * (l + 1) ^ 3) := by
  have hN := numTerms_succ_le mode p d
  have hop : SumProdW.opBits (facBits d h l) + 1 ≤ 61 * ((h + 1) * (d + 1) * (l + 1)) := by
    have := facBits_le d h l; unfold SumProdW.opBits; omega
  have hlb : SumProdW.linBits (facBits d h l) (zetaBits d) + 1 ≤ 65 * ((h + 1) * (d + 1) ^ 2 * (l + 1)) := by
    have := linBits_le d h l; unfold SumProdW.linBits; omega
  have hRM := ratMulTime_sq (SumProdW.opBits (facBits d h l))
  have hLC := LinComb.time_le d (numTerms mode p d) (SumProdW.linBits (facBits d h l) (zetaBits d))
    (SumProdW.linBits (facBits d h l) (zetaBits d))
  have hX : 1 ≤ (h + 1) * (d + 1) * (l + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hRM' : RatMul.time (SumProdW.opBits (facBits d h l)) (SumProdW.opBits (facBits d h l)) ≤
      1000 * (61 * ((h + 1) * (d + 1) * (l + 1))) ^ 2 :=
    hRM.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hop 2))
  have t₁ : numTerms mode p d * (80 + 3 * RatMul.time (SumProdW.opBits (facBits d h l))
      (SumProdW.opBits (facBits d h l)) + 30) ≤
      2 * ((p + 1) * (d + 1) ^ 2) * (11163110 * ((h + 1) * (d + 1) * (l + 1)) ^ 2) := by
    have hX2 : 1 ≤ ((h + 1) * (d + 1) * (l + 1)) ^ 2 := Nat.one_le_pow _ _ hX
    have e : 1000 * (61 * ((h + 1) * (d + 1) * (l + 1))) ^ 2 = 3721000 * ((h + 1) * (d + 1) * (l + 1)) ^ 2 := by
      generalize (h + 1) * (d + 1) * (l + 1) = X; ring
    apply Nat.mul_le_mul (by omega)
    omega
  have t₂ : LinComb.time d (numTerms mode p d) (SumProdW.linBits (facBits d h l) (zetaBits d))
      (SumProdW.linBits (facBits d h l) (zetaBits d)) ≤
      41000 * (d + 1) * (2 * ((p + 1) * (d + 1) ^ 2)) ^ 3 * (65 * ((h + 1) * (d + 1) ^ 2 * (l + 1))) *
        (65 * ((h + 1) * (d + 1) ^ 2 * (l + 1))) ^ 2 := by
    refine hLC.trans ?_
    gcongr
  have e₁ : 2 * ((p + 1) * (d + 1) ^ 2) * (11163110 * ((h + 1) * (d + 1) * (l + 1)) ^ 2) =
      22326220 * ((p + 1) ^ 1 * 1 ^ 0 * (d + 1) ^ 4 * (h + 1) ^ 2 * (l + 1) ^ 2) := by
    generalize p + 1 = P; generalize d + 1 = D; generalize h + 1 = H; generalize l + 1 = L; ring
  have e₂ : 41000 * (d + 1) * (2 * ((p + 1) * (d + 1) ^ 2)) ^ 3 * (65 * ((h + 1) * (d + 1) ^ 2 * (l + 1))) *
      (65 * ((h + 1) * (d + 1) ^ 2 * (l + 1))) ^ 2 =
      90077000000 * ((p + 1) ^ 3 * 1 ^ 0 * (d + 1) ^ 13 * (h + 1) ^ 3 * (l + 1) ^ 3) := by
    generalize p + 1 = P; generalize d + 1 = D; generalize h + 1 = H; generalize l + 1 = L; ring
  have m₁ := monomial_le (P := p + 1) (S := 1) (D := d + 1) (H := h + 1) (L := l + 1) (a := 1) (a' := 3) (b := 0)
    (b' := 0) (e := 4) (e' := 13) (g := 2) (g' := 3) (k := 2) (k' := 3) (by omega) le_rfl (by omega) (by omega)
    (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
  have m₀ := one_le_monomial (p + 1) 1 (d + 1) (h + 1) (l + 1) 3 0 13 3 3 (by omega) le_rfl (by omega) (by omega)
    (by omega)
  unfold SumProdW.time
  omega

set_option maxHeartbeats 1000000 in
/-- **The cells of the sum of one entry.** -/
theorem sumProdAlloc_le (mode : Bool) (p d h l : ℕ) :
    SumProdW.alloc (numTerms mode p d) d (facBits d h l) (zetaBits d) ≤
      10 ^ 11 * ((p + 1) ^ 3 * 1 ^ 0 * (d + 1) ^ 13 * (h + 1) ^ 3 * (l + 1) ^ 3) := by
  have hN := numTerms_succ_le mode p d
  have hop : SumProdW.opBits (facBits d h l) + 1 ≤ 61 * ((h + 1) * (d + 1) * (l + 1)) := by
    have := facBits_le d h l; unfold SumProdW.opBits; omega
  have hlb : SumProdW.linBits (facBits d h l) (zetaBits d) + 1 ≤ 65 * ((h + 1) * (d + 1) ^ 2 * (l + 1)) := by
    have := linBits_le d h l; unfold SumProdW.linBits; omega
  have hRA := ratMulAlloc_sq (SumProdW.opBits (facBits d h l))
  have hLA := LinComb.alloc_le d (numTerms mode p d) (SumProdW.linBits (facBits d h l) (zetaBits d))
    (SumProdW.linBits (facBits d h l) (zetaBits d))
  have hRA' : SumProdW.roundAlloc (facBits d h l) ≤ 150 * (61 * ((h + 1) * (d + 1) * (l + 1))) ^ 2 := by
    unfold SumProdW.roundAlloc
    have := Nat.mul_le_mul_left 50 (Nat.pow_le_pow_left hop 2)
    omega
  have t₁ : numTerms mode p d * SumProdW.roundAlloc (facBits d h l) ≤
      2 * ((p + 1) * (d + 1) ^ 2) * (150 * (61 * ((h + 1) * (d + 1) * (l + 1))) ^ 2) :=
    Nat.mul_le_mul (by omega) hRA'
  have t₂ : LinComb.alloc d (numTerms mode p d) (SumProdW.linBits (facBits d h l) (zetaBits d))
      (SumProdW.linBits (facBits d h l) (zetaBits d)) ≤
      1000 * (d + 1) * (2 * ((p + 1) * (d + 1) ^ 2)) ^ 3 * (65 * ((h + 1) * (d + 1) ^ 2 * (l + 1))) *
        (65 * ((h + 1) * (d + 1) ^ 2 * (l + 1))) := by
    refine hLA.trans ?_
    gcongr
  have e₁ : 2 * ((p + 1) * (d + 1) ^ 2) * (150 * (61 * ((h + 1) * (d + 1) * (l + 1))) ^ 2) =
      1116300 * ((p + 1) ^ 1 * 1 ^ 0 * (d + 1) ^ 4 * (h + 1) ^ 2 * (l + 1) ^ 2) := by
    generalize p + 1 = P; generalize d + 1 = D; generalize h + 1 = H; generalize l + 1 = L; ring
  have e₂ : 1000 * (d + 1) * (2 * ((p + 1) * (d + 1) ^ 2)) ^ 3 * (65 * ((h + 1) * (d + 1) ^ 2 * (l + 1))) *
      (65 * ((h + 1) * (d + 1) ^ 2 * (l + 1))) =
      33800000 * ((p + 1) ^ 3 * 1 ^ 0 * (d + 1) ^ 11 * (h + 1) ^ 2 * (l + 1) ^ 2) := by
    generalize p + 1 = P; generalize d + 1 = D; generalize h + 1 = H; generalize l + 1 = L; ring
  have e₃ : (p + 1) * (d + 1) ^ 2 = (p + 1) ^ 1 * 1 ^ 0 * (d + 1) ^ 2 * (h + 1) ^ 0 * (l + 1) ^ 0 := by
    generalize p + 1 = P; generalize d + 1 = D; generalize h + 1 = H; generalize l + 1 = L; ring
  have m₁ := monomial_le (P := p + 1) (S := 1) (D := d + 1) (H := h + 1) (L := l + 1) (a := 1) (a' := 3) (b := 0)
    (b' := 0) (e := 4) (e' := 13) (g := 2) (g' := 3) (k := 2) (k' := 3) (by omega) le_rfl (by omega) (by omega)
    (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
  have m₂ := monomial_le (P := p + 1) (S := 1) (D := d + 1) (H := h + 1) (L := l + 1) (a := 3) (a' := 3) (b := 0)
    (b' := 0) (e := 11) (e' := 13) (g := 2) (g' := 3) (k := 2) (k' := 3) (by omega) le_rfl (by omega) (by omega)
    (by omega) le_rfl le_rfl (by omega) (by omega) (by omega)
  have m₃ := monomial_le (P := p + 1) (S := 1) (D := d + 1) (H := h + 1) (L := l + 1) (a := 1) (a' := 3) (b := 0)
    (b' := 0) (e := 2) (e' := 13) (g := 0) (g' := 3) (k := 0) (k' := 3) (by omega) le_rfl (by omega) (by omega)
    (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
  have m₀ := one_le_monomial (p + 1) 1 (d + 1) (h + 1) (l + 1) 3 0 13 3 3 (by omega) le_rfl (by omega) (by omega)
    (by omega)
  unfold SumProdW.alloc
  omega

set_option maxHeartbeats 1000000 in
/-- **The flat matrix of the sums.** -/
theorem tab_le (mode : Bool) (p m n d h l : ℕ) :
    tabTimeD (m * d) (n * d) (numTerms mode p d) d (facBits d h l) (zetaBits d) 80 +
      tabAllocD (m * d) (n * d) (numTerms mode p d) d (facBits d h l) (zetaBits d) ≤
      3 * 10 ^ 11 * ((p + 1) ^ 3 * (m + n + 1) ^ 2 * (d + 1) ^ 15 * (h + 1) ^ 3 * (l + 1) ^ 3) := by
  have h₁ := sumProd_le mode p d h l
  have h₂ := sumProdAlloc_le mode p d h l
  obtain ⟨Q, hQ⟩ : ∃ Q, (p + 1) ^ 3 * 1 ^ 0 * (d + 1) ^ 13 * (h + 1) ^ 3 * (l + 1) ^ 3 = Q := ⟨_, rfl⟩
  rw [hQ] at h₁ h₂
  have hQ1 : 1 ≤ Q := by
    rw [← hQ]
    exact one_le_monomial _ _ _ _ _ _ _ _ _ _ (by omega) le_rfl (by omega) (by omega) (by omega)
  have hRC : m * d * (n * d) ≤ (m + n + 1) ^ 2 * (d + 1) ^ 2 := by
    have a₁ : m * d ≤ (m + n + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
    have a₂ : n * d ≤ (m + n + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
    calc m * d * (n * d) ≤ (m + n + 1) * (d + 1) * ((m + n + 1) * (d + 1)) := Nat.mul_le_mul a₁ a₂
      _ = (m + n + 1) ^ 2 * (d + 1) ^ 2 := by generalize m + n + 1 = S; generalize d + 1 = D; ring
  obtain ⟨Z, hZ⟩ : ∃ Z, (m + n + 1) ^ 2 * (d + 1) ^ 2 = Z := ⟨_, rfl⟩
  rw [hZ] at hRC
  have hZ1 : 1 ≤ Z := by rw [← hZ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : (p + 1) ^ 3 * (m + n + 1) ^ 2 * (d + 1) ^ 15 * (h + 1) ^ 3 * (l + 1) ^ 3 = Z * Q := by
    rw [← hZ, ← hQ]
    generalize p + 1 = P; generalize m + n + 1 = S; generalize d + 1 = D; generalize h + 1 = H
    generalize l + 1 = L; ring
  rw [e]
  unfold tabTimeD tabAllocD
  have k₁ : m * d * (n * d) * (SumProdW.time (numTerms mode p d) d (facBits d h l) (zetaBits d) 80 + 6) ≤
      Z * (10 ^ 11 * Q + 6) := Nat.mul_le_mul hRC (by omega)
  have k₂ : m * d * (n * d) * SumProdW.alloc (numTerms mode p d) d (facBits d h l) (zetaBits d) ≤
      Z * (10 ^ 11 * Q) := Nat.mul_le_mul hRC h₂
  have k₃ : Z * (10 ^ 11 * Q + 6) = 10 ^ 11 * (Z * Q) + 6 * Z := by ring
  have k₄ : Z * (10 ^ 11 * Q) = 10 ^ 11 * (Z * Q) := by ring
  have k₅ : Z ≤ Z * Q := Nat.le_mul_of_pos_right _ hQ1
  have k₆ : 1 ≤ Z * Q := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

/-- The bits of the rotations of `RegRepW`. -/
theorem rotBits_bitsE_le (mode : Bool) (p d h l : ℕ) :
    rotBits d (bitsE (numTerms mode p d) d h l) + 1 ≤ 300 * ((p + 1) * (h + 1) * (d + 1) ^ 4 * (l + 1)) := by
  have hN := numTerms_succ_le mode p d
  have hB := linBits_le d h l
  obtain ⟨N, hNd⟩ : ∃ N, numTerms mode p d = N := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, 4 * facBits d h l + zetaBits d = B := ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z, zetaBits d = Z := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ X, (p + 1) * (d + 1) ^ 2 = X := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ X, (h + 1) * (d + 1) ^ 2 * (l + 1) = X := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ X, (p + 1) * (h + 1) * (d + 1) ^ 4 * (l + 1) = X := ⟨_, rfl⟩
  have eW : Pd * Y = W := by
    rw [← hPd, ← hY, ← hW]
    generalize p + 1 = P; generalize d + 1 = D; generalize h + 1 = H; generalize l + 1 = L; ring
  have hW1 : 1 ≤ W := by rw [← hW]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [hNd, hPd] at hN
  rw [hY] at hB
  have hB' : B + 1 ≤ 65 * Y := by rw [← hBd]; omega
  have k : (N + 1) * (B + 1) ≤ 2 * Pd * (65 * Y) := Nat.mul_le_mul hN hB'
  have e₁ : (N + 1) * (B + 1) = N * B + N + B + 1 := by ring
  have e₂ : 2 * Pd * (65 * Y) = 130 * (Pd * Y) := by ring
  have hZB : Z ≤ B := by rw [← hZd, ← hBd]; omega
  unfold rotBits bitsE
  rw [hNd, hBd, hZd, show 2 * N * B = 2 * (N * B) by ring, hW]
  omega

set_option maxHeartbeats 2000000 in
/-- **The block regular representation.** -/
theorem reg_le (mode : Bool) (p m n d h l : ℕ) :
    RegRepW.time (m * d) (n * d) d (bitsE (numTerms mode p d) d h l) +
      RegRepW.alloc (m * d) (n * d) d (bitsE (numTerms mode p d) d h l) ≤
      3 * 10 ^ 12 * ((p + 1) ^ 3 * (m + n + 1) ^ 2 * (d + 1) ^ 19 * (h + 1) ^ 3 * (l + 1) ^ 3) := by
  have hrb := rotBits_bitsE_le mode p d h l
  obtain ⟨W, hW⟩ : ∃ W, (p + 1) * (h + 1) * (d + 1) ^ 4 * (l + 1) = W := ⟨_, rfl⟩
  rw [hW] at hrb
  obtain ⟨Q, hQ⟩ : ∃ Q, (p + 1) ^ 3 * (d + 1) ^ 16 * (h + 1) ^ 3 * (l + 1) ^ 3 = Q := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [← hQ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hdQ : d + 1 ≤ Q := by
    rw [← hQ]
    have : (d + 1) ^ 1 ≤ (d + 1) ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁ : 1 ≤ (p + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h₂ : 1 ≤ (h + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h₃ : 1 ≤ (l + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc d + 1 = 1 * (d + 1) ^ 1 * 1 * 1 := by ring
      _ ≤ (p + 1) ^ 3 * (d + 1) ^ 16 * (h + 1) ^ 3 * (l + 1) ^ 3 := by gcongr
  have hT : RotW.time d (bitsE (numTerms mode p d) d h l) ≤ 11 * (d + 1) + 21 + 1107 * 10 ^ 9 * Q := by
    have k : 41000 * (d + 1) * (d + 1) ^ 3 * (rotBits d (bitsE (numTerms mode p d) d h l) + 1) *
        (rotBits d (bitsE (numTerms mode p d) d h l) + 1) ^ 2 ≤
        41000 * (d + 1) * (d + 1) ^ 3 * (300 * W) * (300 * W) ^ 2 := by gcongr
    have e : 41000 * (d + 1) * (d + 1) ^ 3 * (300 * W) * (300 * W) ^ 2 = 1107 * 10 ^ 9 * Q := by
      rw [← hW, ← hQ]
      generalize p + 1 = P; generalize d + 1 = D; generalize h + 1 = H; generalize l + 1 = L; ring
    unfold RotW.time
    omega
  have hA : RotW.alloc d (bitsE (numTerms mode p d) d h l) ≤ d + 2 + 9 * 10 ^ 7 * Q := by
    have k : 1000 * (d + 1) * (d + 1) ^ 3 * (rotBits d (bitsE (numTerms mode p d) d h l) + 1) *
        (rotBits d (bitsE (numTerms mode p d) d h l) + 1) ≤
        1000 * (d + 1) * (d + 1) ^ 3 * (300 * W) * (300 * W) := by gcongr
    have e : 1000 * (d + 1) * (d + 1) ^ 3 * (300 * W) * (300 * W) =
        9 * 10 ^ 7 * ((p + 1) ^ 2 * (d + 1) ^ 12 * (h + 1) ^ 2 * (l + 1) ^ 2) := by
      rw [← hW]
      generalize p + 1 = P; generalize d + 1 = D; generalize h + 1 = H; generalize l + 1 = L; ring
    have m : (p + 1) ^ 2 * (d + 1) ^ 12 * (h + 1) ^ 2 * (l + 1) ^ 2 ≤ Q := by
      rw [← hQ]
      gcongr <;> omega
    unfold RotW.alloc
    omega
  have hRC : m * d * (n * d) * d ≤ (m + n + 1) ^ 2 * (d + 1) ^ 2 * (d + 1) := by
    have a₁ : m * d ≤ (m + n + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
    have a₂ : n * d ≤ (m + n + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
    calc m * d * (n * d) * d ≤ (m + n + 1) * (d + 1) * ((m + n + 1) * (d + 1)) * (d + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul a₁ a₂) (by omega)
      _ = (m + n + 1) ^ 2 * (d + 1) ^ 2 * (d + 1) := by generalize m + n + 1 = S; generalize d + 1 = D; ring
  obtain ⟨Z, hZ⟩ : ∃ Z, (m + n + 1) ^ 2 * (d + 1) ^ 2 * (d + 1) = Z := ⟨_, rfl⟩
  rw [hZ] at hRC
  have hZ1 : 1 ≤ Z := by rw [← hZ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hmd : m * d * d ≤ Z := by
    rw [← hZ]
    calc m * d * d ≤ (m + n + 1) * (d + 1) * (d + 1) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
          (by omega)
      _ ≤ (m + n + 1) ^ 2 * (d + 1) ^ 2 * (d + 1) := by
          have : m + n + 1 ≤ (m + n + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
          have : d + 1 ≤ (d + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
          gcongr
  have hnd : n * d * d ≤ Z := by
    rw [← hZ]
    calc n * d * d ≤ (m + n + 1) * (d + 1) * (d + 1) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
          (by omega)
      _ ≤ (m + n + 1) ^ 2 * (d + 1) ^ 2 * (d + 1) := by
          have : m + n + 1 ≤ (m + n + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
          have : d + 1 ≤ (d + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
          gcongr
  have hdd : m * d * (n * d) * (d * d) ≤ Z * Q := by
    calc m * d * (n * d) * (d * d) = m * d * (n * d) * d * d := (Nat.mul_assoc _ d d).symm
      _ ≤ m * d * (n * d) * d * Q := Nat.mul_le_mul_left _ (by omega)
      _ ≤ Z * Q := Nat.mul_le_mul_right _ hRC
  have e : (p + 1) ^ 3 * (m + n + 1) ^ 2 * (d + 1) ^ 19 * (h + 1) ^ 3 * (l + 1) ^ 3 = Z * Q := by
    rw [← hZ, ← hQ]
    generalize p + 1 = P; generalize m + n + 1 = S; generalize d + 1 = D; generalize h + 1 = H
    generalize l + 1 = L; ring
  rw [e]
  unfold RegRepW.time RegRepW.alloc
  have k₁ : m * d * (n * d) * d * (RotW.time d (bitsE (numTerms mode p d) d h l) + 14 * d + 23) ≤
      Z * (11 * (d + 1) + 21 + 1107 * 10 ^ 9 * Q + 14 * d + 23) := Nat.mul_le_mul hRC (by omega)
  have k₂ : m * d * (n * d) * d * RotW.alloc d (bitsE (numTerms mode p d) d h l) ≤
      Z * (d + 2 + 9 * 10 ^ 7 * Q) := Nat.mul_le_mul hRC hA
  have k₃ : Z * (11 * (d + 1) + 21 + 1107 * 10 ^ 9 * Q + 14 * d + 23) =
      Z * (25 * (d + 1) + 30) + 1107 * 10 ^ 9 * (Z * Q) := by ring
  have k₄ : Z * (d + 2 + 9 * 10 ^ 7 * Q) = Z * (d + 2) + 9 * 10 ^ 7 * (Z * Q) := by ring
  have k₅ : Z * (25 * (d + 1) + 30) ≤ 55 * (Z * Q) := by
    calc Z * (25 * (d + 1) + 30) ≤ Z * (55 * Q) := Nat.mul_le_mul_left _ (by omega)
      _ = 55 * (Z * Q) := by ring
  have k₆ : Z * (d + 2) ≤ 3 * (Z * Q) := by
    calc Z * (d + 2) ≤ Z * (3 * Q) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * (Z * Q) := by ring
  have k₇ : Z ≤ Z * Q := Nat.le_mul_of_pos_right _ hQ1
  clear * - k₁ k₂ k₃ k₄ k₅ k₆ k₇ hmd hnd hdd hQ1 hZ1
  omega

/-- The rationals of the words. -/
theorem ratOfWord_le (d l : ℕ) : RatOfWordW.time (l + d) + RatOfWordW.alloc (l + d) ≤ 53 * ((d + 1) * (l + 1)) := by
  unfold RatOfWordW.time RatOfWordW.alloc; nlinarith

/-- The constant of the closed form. -/
def timeC : ℕ := 2 ^ 42

set_option maxHeartbeats 2000000 in
/-- **The closed form of the cost of the evaluation**, in the shape of `EvSpec.time_le`. -/
theorem time_le (mode : Bool) (p m n d h l : ℕ) :
    time mode p m n d h l ≤ timeC * (p + 1) ^ 3 * (m + n + 1) ^ 2 * (d + 1) ^ 19 * (h + 1) ^ 3 * (l + 1) ^ 3 := by
  obtain ⟨M, hM⟩ : ∃ M, (p + 1) ^ 3 * (m + n + 1) ^ 2 * (d + 1) ^ 19 * (h + 1) ^ 3 * (l + 1) ^ 3 = M := ⟨_, rfl⟩
  have hP : 1 ≤ p + 1 := by omega
  have hS : 1 ≤ m + n + 1 := by omega
  have hD : 1 ≤ d + 1 := by omega
  have hH : 1 ≤ h + 1 := by omega
  have hL : 1 ≤ l + 1 := by omega
  -- the monomials below `M`
  have dom : ∀ a b e g k, a ≤ 3 → b ≤ 2 → e ≤ 19 → g ≤ 3 → k ≤ 3 →
      (p + 1) ^ a * (m + n + 1) ^ b * (d + 1) ^ e * (h + 1) ^ g * (l + 1) ^ k ≤ M := fun a b e g k ha hb he hg hk => by
    rw [← hM]; exact monomial_le hP hS hD hH hL ha hb he hg hk
  have hM1 : 1 ≤ M := by rw [← hM]; exact one_le_monomial _ _ _ _ _ _ _ _ _ _ hP hS hD hH hL
  -- the field
  have c₁ : CycFieldW.time d ≤ 2 ^ 18 * M := by
    have h₁ := CycFieldW.time_le d
    have h₂ := dom 0 0 11 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [pow_zero, one_mul, mul_one] at h₂
    have e : CycFieldW.timeC = 2 ^ 18 := rfl
    have e' : CycFieldW.timeE = 11 := rfl
    rw [e, e'] at h₁
    calc CycFieldW.time d ≤ 2 ^ 18 * (d + 1) ^ 11 := h₁
      _ ≤ 2 ^ 18 * M := Nat.mul_le_mul_left _ h₂
  -- the rationals
  have c₂ : RatOfWordW.time (l + d) + RatOfWordW.alloc (l + d) ≤ 53 * M := by
    have h₂ := dom 0 0 1 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [pow_zero, pow_one, one_mul, mul_one] at h₂
    have := ratOfWord_le d l
    calc _ ≤ 53 * ((d + 1) * (l + 1)) := this
      _ ≤ 53 * M := by have : (d + 1) * (l + 1) ≤ M := by simpa [Nat.mul_comm] using h₂
                       exact Nat.mul_le_mul_left _ this
  -- the powers
  have c₃ : PowW.time d l + PowW.alloc d l ≤ 103000 * M := by
    obtain ⟨hop, -⟩ := powOps_le d l
    have hRM := (ratMulTime_sq (PowW.opBits d l)).trans
      (Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left hop 2))
    have hRA := (ratMulAlloc_sq (PowW.opBits d l)).trans
      (Nat.mul_le_mul_left 50 (Nat.pow_le_pow_left hop 2))
    have e₁ : 1000 * (7 * ((d + 1) * (l + 1))) ^ 2 = 49000 * ((d + 1) * (l + 1)) ^ 2 := by
      generalize (d + 1) * (l + 1) = X; ring
    have e₂ : 50 * (7 * ((d + 1) * (l + 1))) ^ 2 = 2450 * ((d + 1) * (l + 1)) ^ 2 := by
      generalize (d + 1) * (l + 1) = X; ring
    have k₁ : d * (2 * RatMul.time (PowW.opBits d l) (PowW.opBits d l) + 25) ≤
        (d + 1) * (98000 * ((d + 1) * (l + 1)) ^ 2 + 25) := Nat.mul_le_mul (by omega) (by omega)
    have k₂ : d * PowW.roundAlloc d l ≤ (d + 1) * (4900 * ((d + 1) * (l + 1)) ^ 2) :=
      Nat.mul_le_mul (by omega) (by unfold PowW.roundAlloc; omega)
    have e₃ : (d + 1) * (98000 * ((d + 1) * (l + 1)) ^ 2 + 25) =
        98000 * ((p + 1) ^ 0 * (m + n + 1) ^ 0 * (d + 1) ^ 3 * (h + 1) ^ 0 * (l + 1) ^ 2) + 25 * (d + 1) := by
      generalize p + 1 = P; generalize m + n + 1 = S; generalize d + 1 = D; generalize h + 1 = H
      generalize l + 1 = L; ring
    have e₄ : (d + 1) * (4900 * ((d + 1) * (l + 1)) ^ 2) =
        4900 * ((p + 1) ^ 0 * (m + n + 1) ^ 0 * (d + 1) ^ 3 * (h + 1) ^ 0 * (l + 1) ^ 2) := by
      generalize p + 1 = P; generalize m + n + 1 = S; generalize d + 1 = D; generalize h + 1 = H
      generalize l + 1 = L; ring
    have h₂ := dom 0 0 3 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h₃ := dom 0 0 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [pow_zero, pow_one, one_mul, mul_one] at h₃
    unfold PowW.time PowW.alloc
    omega
  -- `d a^{d−1} b`
  have c₄ : RatMul.time (dbpBits d l) (dbpBits d l) + RatMul.alloc (dbpBits d l) (dbpBits d l) ≤ 52000 * M := by
    obtain ⟨-, hdb⟩ := powOps_le d l
    have hRM := (ratMulTime_sq (dbpBits d l)).trans (Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left hdb 2))
    have hRA := (ratMulAlloc_sq (dbpBits d l)).trans (Nat.mul_le_mul_left 50 (Nat.pow_le_pow_left hdb 2))
    have e₁ : 1000 * (7 * ((d + 1) * (l + 1))) ^ 2 =
        49000 * ((p + 1) ^ 0 * (m + n + 1) ^ 0 * (d + 1) ^ 2 * (h + 1) ^ 0 * (l + 1) ^ 2) := by
      generalize p + 1 = P; generalize m + n + 1 = S; generalize d + 1 = D; generalize h + 1 = H
      generalize l + 1 = L; ring
    have e₂ : 50 * (7 * ((d + 1) * (l + 1))) ^ 2 =
        2450 * ((p + 1) ^ 0 * (m + n + 1) ^ 0 * (d + 1) ^ 2 * (h + 1) ^ 0 * (l + 1) ^ 2) := by
      generalize p + 1 = P; generalize m + n + 1 = S; generalize d + 1 = D; generalize h + 1 = H
      generalize l + 1 = L; ring
    have h₂ := dom 0 0 2 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  -- the values of the codes
  have c₅ : KTabW.time (p * (d * d)) l + KTabW.alloc (p * (d * d)) l ≤ 80 * M := by
    have hq : p * (d * d) ≤ (p + 1) * (d + 1) ^ 2 := by
      calc p * (d * d) ≤ (p + 1) * ((d + 1) * (d + 1)) := Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (by omega) (by omega))
        _ = (p + 1) * (d + 1) ^ 2 := by generalize p + 1 = P; generalize d + 1 = D; ring
    have k : p * (d * d) * (8 * l + 60) ≤ (p + 1) * (d + 1) ^ 2 * (60 * (l + 1)) := Nat.mul_le_mul hq (by omega)
    have e : (p + 1) * (d + 1) ^ 2 * (60 * (l + 1)) =
        60 * ((p + 1) ^ 1 * (m + n + 1) ^ 0 * (d + 1) ^ 2 * (h + 1) ^ 0 * (l + 1) ^ 1) := by
      generalize p + 1 = P; generalize m + n + 1 = S; generalize d + 1 = D; generalize h + 1 = H
      generalize l + 1 = L; ring
    have h₂ := dom 1 0 2 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have e₂ : KTabW.time (p * (d * d)) l + KTabW.alloc (p * (d * d)) l = p * (d * d) * (8 * l + 60) + 9 := by
      unfold KTabW.time KTabW.alloc RatOfWordW.time RatOfWordW.alloc; ring
    omega
  -- the flat matrix and the block regular representation
  have c₆ := tab_le mode p m n d h l
  have h₆ := dom 3 2 15 3 3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have c₇ := reg_le mode p m n d h l
  rw [hM] at c₇
  -- the remaining terms
  have p₁ : m * d * (n * d) ≤ M := by
    have h₁ : m * d * (n * d) ≤ (p + 1) ^ 0 * (m + n + 1) ^ 2 * (d + 1) ^ 2 * (h + 1) ^ 0 * (l + 1) ^ 0 := by
      calc m * d * (n * d) ≤ (m + n + 1) * (d + 1) * ((m + n + 1) * (d + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (by omega))
        _ = _ := by
          generalize p + 1 = P; generalize m + n + 1 = S; generalize d + 1 = D; generalize h + 1 = H
          generalize l + 1 = L; ring
    exact h₁.trans (dom 0 2 2 0 0 (by omega) (by omega) (by omega) (by omega) (by omega))
  have p₂ : p * d * d ≤ M := by
    have h₁ : p * d * d ≤ (p + 1) ^ 1 * (m + n + 1) ^ 0 * (d + 1) ^ 2 * (h + 1) ^ 0 * (l + 1) ^ 0 := by
      calc p * d * d ≤ (p + 1) * (d + 1) * (d + 1) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            (by omega)
        _ = _ := by
          generalize p + 1 = P; generalize m + n + 1 = S; generalize d + 1 = D; generalize h + 1 = H
          generalize l + 1 = L; ring
    exact h₁.trans (dom 1 0 2 0 0 (by omega) (by omega) (by omega) (by omega) (by omega))
  have p₃ : d * (d * d) ≤ M := by
    have h₁ : d * (d * d) ≤ (p + 1) ^ 0 * (m + n + 1) ^ 0 * (d + 1) ^ 3 * (h + 1) ^ 0 * (l + 1) ^ 0 := by
      calc d * (d * d) ≤ (d + 1) * ((d + 1) * (d + 1)) := Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (by omega) (by omega))
        _ = _ := by
          generalize p + 1 = P; generalize m + n + 1 = S; generalize d + 1 = D; generalize h + 1 = H
          generalize l + 1 = L; ring
    exact h₁.trans (dom 0 0 3 0 0 (by omega) (by omega) (by omega) (by omega) (by omega))
  have p₄ : m * d + n * d + d ≤ 3 * M := by
    have h₁ : m * d ≤ (p + 1) ^ 0 * (m + n + 1) ^ 1 * (d + 1) ^ 1 * (h + 1) ^ 0 * (l + 1) ^ 0 := by
      calc m * d ≤ (m + n + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by
          generalize p + 1 = P; generalize m + n + 1 = S; generalize d + 1 = D; generalize h + 1 = H
          generalize l + 1 = L; ring
    have h₂ : n * d ≤ (p + 1) ^ 0 * (m + n + 1) ^ 1 * (d + 1) ^ 1 * (h + 1) ^ 0 * (l + 1) ^ 0 := by
      calc n * d ≤ (m + n + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by
          generalize p + 1 = P; generalize m + n + 1 = S; generalize d + 1 = D; generalize h + 1 = H
          generalize l + 1 = L; ring
    have h₃ := dom 0 1 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h₄ := dom 0 0 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [pow_zero, pow_one, one_mul, mul_one] at h₄
    omega
  have e : timeC * (p + 1) ^ 3 * (m + n + 1) ^ 2 * (d + 1) ^ 19 * (h + 1) ^ 3 * (l + 1) ^ 3 = 2 ^ 42 * M := by
    rw [← hM, timeC]; simp only [Nat.mul_assoc]
  rw [e]
  unfold time
  clear * - c₁ c₂ c₃ c₄ c₅ c₆ h₆ c₇ p₁ p₂ p₃ p₄ hM1
  omega

end EvW

end ShortestVectorLIP.WordRAM.IqsW
