import ShortestVectorLIP.WordRAM.IQS.AdjW
import ShortestVectorLIP.WordRAM.LinAlg.Proj

/-!
# [IQS18] on the word RAM, XIII: closed forms of the projection

The output of the [IQS18]-based shrunk-subspace oracle (`Algorithm.iqsProjOfCert`) is the projector onto the span of a
basis list, which the word-RAM implementation computes column by column with `ProjW` (`WordRAM/LinAlg/Proj.lean`):
`n` projections `projF 1 V eⱼ` of the unit vectors, `V` a list of at most `n` vectors. `Proj.lean` states the costs
of `ProjW` as explicit compositions of the cost polynomials of its routines and proves no closed form. This module
proves closed forms for the calls of `ProjOutW`, with the identity as Gram matrix, digit bound `ℓ = β` and `k ≤ n`
vectors. It proves no numbered lemma of the paper.

## Sizes

* `formBits_succ_le`: the bit bound `formBits n β` of the normal equations is at most `20 (n + 1)² (β + 1) - 1`;
* `solBits_succ_le`: the bit length `solBits k b` of the elimination is at most `6 (k + 1)² (b + 1) - 1`;
* `coeffBits_add_succ_le`: the size `β + coeffBits n k β` of the linear combination is at most
  `241 (k + 1)² (n + 1)² (β + 1) - 1`.

## Closed forms

* `gramTime_le`, `rhsTime_le`, `ratSolveTime_le'`, `linCombTime_le` and the `alloc` versions: the routines of `ProjW`;
* `projTime_le`: `ProjW.time n k β β ≤ projT n β = 6 · 10¹¹ (n + 1)¹⁶ (β + 1)³` for `k ≤ n`;
* `projAlloc_le`: `ProjW.alloc n k β β ≤ projA n β = 61 · 10⁶ (n + 1)¹² (β + 1)²` for `k ≤ n`.

The linear combination dominates: its vectors and coefficients have `O(k² n² β)` bits, and it is linear in the bit
bound and quadratic in the digit bound, which gives the cube of `β`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM

namespace ProjOutW

/-! ### Sizes -/

/-- `formBits n β + 1 ≤ 20 (n + 1)² (β + 1)`. -/
theorem formBits_succ_le (n β : ℕ) : Proj.formBits n β + 1 ≤ 20 * (n + 1) ^ 2 * (β + 1) := by
  unfold Proj.formBits Form.bits
  nlinarith [Nat.zero_le (β * n * n), Nat.zero_le (β * n), Nat.zero_le (n * n), Nat.zero_le n, Nat.zero_le β]

/-- `solBits k b + 1 ≤ 6 (k + 1)² (b + 1)`. -/
theorem solBits_succ_le (k b : ℕ) : Proj.solBits k b + 1 ≤ 6 * (k + 1) ^ 2 * (b + 1) := by
  unfold Proj.solBits
  nlinarith [Nat.zero_le (k * k * b), Nat.zero_le (k * b), Nat.zero_le (k * k), Nat.zero_le k, Nat.zero_le b]

/-- `β + coeffBits n k β + 1 ≤ 241 (k + 1)² (n + 1)² (β + 1)`. -/
theorem coeffBits_add_succ_le (n k β : ℕ) :
    β + Proj.coeffBits n k β + 1 ≤ 241 * ((k + 1) ^ 2 * (n + 1) ^ 2 * (β + 1)) := by
  have h₁ := formBits_succ_le n β
  have h₂ := solBits_succ_le k (Proj.formBits n β)
  obtain ⟨b, hb⟩ : ∃ b, Proj.formBits n β = b := ⟨_, rfl⟩
  rw [hb] at h₁ h₂
  have h₃ : 6 * (k + 1) ^ 2 * (b + 1) ≤ 6 * (k + 1) ^ 2 * (20 * (n + 1) ^ 2 * (β + 1)) :=
    Nat.mul_le_mul_left _ h₁
  obtain ⟨W, hW⟩ : ∃ W, (k + 1) ^ 2 * (n + 1) ^ 2 * (β + 1) = W := ⟨_, rfl⟩
  have e : 6 * (k + 1) ^ 2 * (20 * (n + 1) ^ 2 * (β + 1)) = 120 * W := by rw [← hW]; ring
  have hβW : β + 1 ≤ W := hW ▸ Nat.le_mul_of_pos_left _ (by positivity)
  unfold Proj.coeffBits
  rw [hb]
  omega

/-- A monomial in `k + 1`, `n + 1`, `β + 1` with `k ≤ n` below `(n + 1) ^ 16 (β + 1) ^ 3`. -/
theorem monomial_le {k n β a b c : ℕ} (hk : k ≤ n) (hab : a + b ≤ 16) (hc : c ≤ 3) :
    (k + 1) ^ a * (n + 1) ^ b * (β + 1) ^ c ≤ (n + 1) ^ 16 * (β + 1) ^ 3 := by
  have h₁ : (k + 1) ^ a ≤ (n + 1) ^ a := Nat.pow_le_pow_left (by omega) a
  have h₂ : (β + 1) ^ c ≤ (β + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos β) hc
  have h₃ : (n + 1) ^ a * (n + 1) ^ b ≤ (n + 1) ^ 16 := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (Nat.succ_pos n) hab
  calc (k + 1) ^ a * (n + 1) ^ b * (β + 1) ^ c ≤ (n + 1) ^ a * (n + 1) ^ b * (β + 1) ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂
    _ ≤ (n + 1) ^ 16 * (β + 1) ^ 3 := Nat.mul_le_mul_right _ h₃

/-- A monomial in `k + 1`, `n + 1`, `β + 1` with `k ≤ n` below `(n + 1) ^ 12 (β + 1) ^ 2`. -/
theorem monomial_le' {k n β a b c : ℕ} (hk : k ≤ n) (hab : a + b ≤ 12) (hc : c ≤ 2) :
    (k + 1) ^ a * (n + 1) ^ b * (β + 1) ^ c ≤ (n + 1) ^ 12 * (β + 1) ^ 2 := by
  have h₁ : (k + 1) ^ a ≤ (n + 1) ^ a := Nat.pow_le_pow_left (by omega) a
  have h₂ : (β + 1) ^ c ≤ (β + 1) ^ 2 := Nat.pow_le_pow_right (Nat.succ_pos β) hc
  have h₃ : (n + 1) ^ a * (n + 1) ^ b ≤ (n + 1) ^ 12 := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (Nat.succ_pos n) hab
  calc (k + 1) ^ a * (n + 1) ^ b * (β + 1) ^ c ≤ (n + 1) ^ a * (n + 1) ^ b * (β + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂
    _ ≤ (n + 1) ^ 12 * (β + 1) ^ 2 := Nat.mul_le_mul_right _ h₃

/-! ### The routines of `ProjW` -/

/-- The Gram table: `GramTableW.time n k β β ≤ 3000033 (k + 1)² (n + 1)⁶ (β + 1)³`. -/
theorem gramTime_le (n k β : ℕ) :
    GramTableW.time n k β β ≤ 3000033 * ((k + 1) ^ 2 * (n + 1) ^ 6 * (β + 1) ^ 3) := by
  unfold GramTableW.time
  have h := Form.time_le n β β
  obtain ⟨F, hF⟩ : ∃ F, Form.time n β β = F := ⟨_, rfl⟩
  rw [hF] at h ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, (n + 1) ^ 6 * (β + 1) ^ 3 = Y := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := hY ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : 3000000 * (n + 1) ^ 6 * (β + 1) * (β + 1) ^ 2 = 3000000 * Y := by rw [← hY]; ring
  rw [e] at h
  have hk : k * k ≤ (k + 1) ^ 2 := by nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q, (k + 1) ^ 2 = Q := ⟨_, rfl⟩
  rw [hQ] at hk
  have hQ1 : 1 ≤ Q := hQ ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have e₂ : 3000033 * ((k + 1) ^ 2 * (n + 1) ^ 6 * (β + 1) ^ 3) = 3000033 * (Q * Y) := by
    rw [← hQ, ← hY]; ring
  rw [e₂]
  have h₁ : k * k * (F + 20) ≤ Q * (3000020 * Y) := Nat.mul_le_mul hk (by omega)
  have h₂ : 1 ≤ Q * Y := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have e₃ : Q * (3000020 * Y) = 3000020 * (Q * Y) := by ring
  omega

/-- The cells of the Gram table: `GramTableW.alloc n k β β ≤ 16003 (k + 1)² (n + 1)⁵ (β + 1)²`. -/
theorem gramAlloc_le (n k β : ℕ) :
    GramTableW.alloc n k β β ≤ 16003 * ((k + 1) ^ 2 * (n + 1) ^ 5 * (β + 1) ^ 2) := by
  unfold GramTableW.alloc
  have h := Form.alloc_le n β β
  obtain ⟨F, hF⟩ : ∃ F, Form.alloc n β β = F := ⟨_, rfl⟩
  rw [hF] at h ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, (n + 1) ^ 5 * (β + 1) ^ 2 = Y := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := hY ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : 16000 * (n + 1) ^ 5 * (β + 1) * (β + 1) = 16000 * Y := by rw [← hY]; ring
  rw [e] at h
  have hk : k * k ≤ (k + 1) ^ 2 := by nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q, (k + 1) ^ 2 = Q := ⟨_, rfl⟩
  rw [hQ] at hk
  have hQ1 : 1 ≤ Q := hQ ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have e₂ : 16003 * ((k + 1) ^ 2 * (n + 1) ^ 5 * (β + 1) ^ 2) = 16003 * (Q * Y) := by
    rw [← hQ, ← hY]; ring
  rw [e₂]
  have h₁ : k * k * F ≤ Q * (16000 * Y) := Nat.mul_le_mul hk h
  have h₂ : Q ≤ Q * Y := Nat.le_mul_of_pos_right _ (by omega)
  have e₃ : Q * (16000 * Y) = 16000 * (Q * Y) := by ring
  omega

/-- The right-hand side: `RhsW.time n k β β ≤ 3000027 (k + 1) (n + 1)⁶ (β + 1)³`. -/
theorem rhsTime_le (n k β : ℕ) :
    RhsW.time n k β β ≤ 3000027 * ((k + 1) ^ 1 * (n + 1) ^ 6 * (β + 1) ^ 3) := by
  unfold RhsW.time
  have h := Form.time_le n β β
  obtain ⟨F, hF⟩ : ∃ F, Form.time n β β = F := ⟨_, rfl⟩
  rw [hF] at h ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, (n + 1) ^ 6 * (β + 1) ^ 3 = Y := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := hY ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : 3000000 * (n + 1) ^ 6 * (β + 1) * (β + 1) ^ 2 = 3000000 * Y := by rw [← hY]; ring
  rw [e] at h
  have e₂ : 3000027 * ((k + 1) ^ 1 * (n + 1) ^ 6 * (β + 1) ^ 3) = 3000027 * ((k + 1) * Y) := by
    rw [← hY]; ring
  rw [e₂]
  have h₁ : k * (F + 16) ≤ (k + 1) * (3000016 * Y) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : 1 ≤ (k + 1) * Y := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have e₃ : (k + 1) * (3000016 * Y) = 3000016 * ((k + 1) * Y) := by ring
  omega

/-- The cells of the right-hand side: `RhsW.alloc n k β β ≤ 16002 (k + 1) (n + 1)⁵ (β + 1)²`. -/
theorem rhsAlloc_le (n k β : ℕ) :
    RhsW.alloc n k β β ≤ 16002 * ((k + 1) ^ 1 * (n + 1) ^ 5 * (β + 1) ^ 2) := by
  unfold RhsW.alloc
  have h := Form.alloc_le n β β
  obtain ⟨F, hF⟩ : ∃ F, Form.alloc n β β = F := ⟨_, rfl⟩
  rw [hF] at h ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, (n + 1) ^ 5 * (β + 1) ^ 2 = Y := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := hY ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : 16000 * (n + 1) ^ 5 * (β + 1) * (β + 1) = 16000 * Y := by rw [← hY]; ring
  rw [e] at h
  have e₂ : 16002 * ((k + 1) ^ 1 * (n + 1) ^ 5 * (β + 1) ^ 2) = 16002 * ((k + 1) * Y) := by
    rw [← hY]; ring
  rw [e₂]
  have h₁ : k * F ≤ (k + 1) * (16000 * Y) := Nat.mul_le_mul (by omega) h
  have h₂ : k + 1 ≤ (k + 1) * Y := Nat.le_mul_of_pos_right _ (by omega)
  have e₃ : (k + 1) * (16000 * Y) = 16000 * ((k + 1) * Y) := by ring
  omega

/-- One solve of the normal equations, for an entry bit length with `K + 1 ≤ 6 (k + 1)² (b + 1)`:
`RatSolveW.time k k b K ≤ 200000 (k + 1)⁷ (b + 1)²`. -/
theorem ratSolveTime_le' {k b K : ℕ} (hK : K + 1 ≤ 6 * (k + 1) ^ 2 * (b + 1)) :
    RatSolveW.time k k b K ≤ 200000 * ((k + 1) ^ 7 * (b + 1) ^ 2) := by
  unfold RatSolveW.time
  obtain ⟨Y, hY⟩ : ∃ Y, (k + 1) ^ 4 * (b + 1) ^ 2 = Y := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := hY ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have hK2 : (K + 1) ^ 2 ≤ 36 * Y := by
    rw [← hY]
    calc (K + 1) ^ 2 ≤ (6 * (k + 1) ^ 2 * (b + 1)) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 36 * ((k + 1) ^ 4 * (b + 1) ^ 2) := by ring
  have hK1 : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  obtain ⟨X, hX⟩ : ∃ X, (K + 1) ^ 2 = X := ⟨_, rfl⟩
  rw [hX] at hK2 hK1
  obtain ⟨Z, hZ⟩ : ∃ Z, (k + 1) ^ 3 * Y = Z := ⟨_, rfl⟩
  have hZY : Y ≤ Z := hZ ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have hkZ : (k + 1) * (k + 1) ≤ Z := by
    rw [← hZ, ← hY]
    calc (k + 1) * (k + 1) = (k + 1) ^ 2 * 1 * 1 := by ring
      _ ≤ (k + 1) ^ 3 * (k + 1) ^ 4 * (b + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.one_le_iff_ne_zero.2 (by positivity))) (Nat.one_le_iff_ne_zero.2 (by positivity))
      _ = (k + 1) ^ 3 * ((k + 1) ^ 4 * (b + 1) ^ 2) := by ring
  have hk1Z : k + 1 ≤ Z := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hkZ
  have hkYZ : (k + 1) * Y ≤ Z := by
    rw [← hZ]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
  -- the augmented table and clearing the denominators
  have hA : AugmentW.time k k ≤ 45 * Z := by
    unfold AugmentW.time
    have : k * (7 * k + 18) ≤ (k + 1) * (k + 1) * 25 := by nlinarith
    omega
  have hC : ClearDenomsW.time k (k + 1) b ≤ 6696 * Z := by
    have h := FinderW.clearTime_le k (k + 1) b
    have e : 6696 * Y = 837 * (k + 1) * (2 * (k + 1)) ^ 3 * (b + 1) ^ 2 := by rw [← hY]; ring
    have h' : ClearDenomsW.time k (k + 1) b ≤ 6696 * Y := by
      rw [e]
      calc _ ≤ 837 * (k + 1) * (k + 1 + 1) ^ 3 * (b + 1) ^ 2 := h
        _ ≤ 837 * (k + 1) * (2 * (k + 1)) ^ 3 * (b + 1) ^ 2 := by gcongr; omega
    omega
  -- the elimination
  have hE : BareissElimColsW.time k (k + 1) k K ≤ 25500 * Z := by
    unfold BareissElimColsW.time BareissStepW.time BareissEntry.time
    rw [hX]
    have h₁ : k * (k + 1) * (700 * X + 22) ≤ (k + 1) * (k + 1) * (25222 * Y) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) (by omega)
    have h₂ : (k + 1) * (k + 1) * (25222 * Y) = 25222 * ((k + 1) * (k + 1) * Y) := by ring
    obtain ⟨V, hV⟩ : ∃ V, (k + 1) * (k + 1) * Y = V := ⟨_, rfl⟩
    have hVZ : (k + 1) * V ≤ Z := by rw [← hV, ← hZ]; apply le_of_eq; ring
    have hV1 : k + 1 ≤ V := by
      rw [← hV]
      calc k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ (k + 1) * (k + 1) * Y := Nat.le_mul_of_pos_right _ (by omega)
    have h₃ : k * (k + 1) * (700 * X + 22) + 50 * k + 100 + 10 ≤ 25222 * V + 160 * V := by omega
    have h₄ : k * (k * (k + 1) * (700 * X + 22) + 50 * k + 100 + 10) ≤ (k + 1) * (25382 * V) :=
      Nat.mul_le_mul (by omega) (by omega)
    have e₄ : (k + 1) * (25382 * V) = 25382 * ((k + 1) * V) := by ring
    omega
  -- the consistency test and the solution
  have hT : RatSolveTail.time k k K ≤ 152000 * Z := by
    unfold RatSolveTail.time RatSolveTail.colTime RatSolveTail.pivotTime
    have h₁ := AdjW.ratMakeTime_sq_le (2 * K)
    have h₂ : (2 * K + 1) ^ 2 ≤ 4 * X := by rw [← hX]; nlinarith
    have h₃ : 7 * k + (RatMake.time (2 * K) (2 * K) + 7 * K + 42) + 10 + 2 ≤ 7 * (k + 1) + 144300 * Y := by
      omega
    have h₄ : k * (7 * k + (RatMake.time (2 * K) (2 * K) + 7 * K + 42) + 10 + 2) ≤
        (k + 1) * (7 * (k + 1) + 144300 * Y) := Nat.mul_le_mul (by omega) h₃
    have e₄ : (k + 1) * (7 * (k + 1) + 144300 * Y) = 7 * ((k + 1) * (k + 1)) + 144300 * ((k + 1) * Y) := by
      ring
    omega
  have e : 200000 * ((k + 1) ^ 7 * (b + 1) ^ 2) = 200000 * Z := by rw [← hZ, ← hY]; ring
  rw [e]
  omega

/-- The cells of one solve: `RatSolveW.alloc k k b K ≤ 5000 (k + 1)⁷ (b + 1)²` for
`K + 1 ≤ 6 (k + 1)² (b + 1)`. -/
theorem ratSolveAlloc_le' {k b K : ℕ} (hK : K + 1 ≤ 6 * (k + 1) ^ 2 * (b + 1)) :
    RatSolveW.alloc k k b K ≤ 5000 * ((k + 1) ^ 7 * (b + 1) ^ 2) := by
  unfold RatSolveW.alloc
  obtain ⟨Y, hY⟩ : ∃ Y, (k + 1) ^ 4 * (b + 1) ^ 2 = Y := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := hY ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have hK2 : (K + 1) ^ 2 ≤ 36 * Y := by
    rw [← hY]
    calc (K + 1) ^ 2 ≤ (6 * (k + 1) ^ 2 * (b + 1)) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 36 * ((k + 1) ^ 4 * (b + 1) ^ 2) := by ring
  have hK1 : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  obtain ⟨X, hX⟩ : ∃ X, (K + 1) ^ 2 = X := ⟨_, rfl⟩
  rw [hX] at hK2 hK1
  obtain ⟨Z, hZ⟩ : ∃ Z, (k + 1) ^ 3 * Y = Z := ⟨_, rfl⟩
  have hZY : Y ≤ Z := hZ ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have hkZ : (k + 1) * (k + 1) ≤ Z := by
    rw [← hZ, ← hY]
    calc (k + 1) * (k + 1) = (k + 1) ^ 2 * 1 * 1 := by ring
      _ ≤ (k + 1) ^ 3 * (k + 1) ^ 4 * (b + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.one_le_iff_ne_zero.2 (by positivity))) (Nat.one_le_iff_ne_zero.2 (by positivity))
      _ = (k + 1) ^ 3 * ((k + 1) ^ 4 * (b + 1) ^ 2) := by ring
  have hk1Z : k + 1 ≤ Z := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hkZ
  have hkYZ : (k + 1) * Y ≤ Z := by
    rw [← hZ]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
  have hA : AugmentW.alloc k k ≤ 3 * Z := by
    unfold AugmentW.alloc
    have : k * (k + 1) ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hC : ClearDenomsW.alloc k (k + 1) b ≤ 304 * Z := by
    have h := FinderW.clearAlloc_le k (k + 1) b
    have e : 304 * Y = 38 * (k + 1) * (2 * (k + 1)) ^ 3 * (b + 1) ^ 2 := by rw [← hY]; ring
    have h' : ClearDenomsW.alloc k (k + 1) b ≤ 304 * Y := by
      rw [e]
      calc _ ≤ 38 * (k + 1) * (k + 1 + 1) ^ 3 * (b + 1) ^ 2 := h
        _ ≤ 38 * (k + 1) * (2 * (k + 1)) ^ 3 * (b + 1) ^ 2 := by gcongr; omega
    omega
  have hE : BareissElimColsW.alloc k (k + 1) k K ≤ 930 * Z := by
    unfold BareissElimColsW.alloc BareissStepW.alloc BareissEntry.alloc
    rw [hX]
    have h₁ : k * (k + 1) * (25 * X + 1) ≤ (k + 1) * (k + 1) * (901 * Y) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) (by omega)
    obtain ⟨V, hV⟩ : ∃ V, (k + 1) * (k + 1) * Y = V := ⟨_, rfl⟩
    have h₂ : (k + 1) * (k + 1) * (901 * Y) = 901 * V := by rw [← hV]; ring
    have hVZ : (k + 1) * V ≤ Z := by rw [← hV, ← hZ]; apply le_of_eq; ring
    have hV1 : k + 1 ≤ V := by
      rw [← hV]
      calc k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ (k + 1) * (k + 1) * Y := Nat.le_mul_of_pos_right _ (by omega)
    have h₃ : k * (k + 1) * (25 * X + 1) + 3 * k + 10 ≤ 914 * V := by omega
    have h₄ : k * (k * (k + 1) * (25 * X + 1) + 3 * k + 10) ≤ (k + 1) * (914 * V) :=
      Nat.mul_le_mul (by omega) h₃
    have e₄ : (k + 1) * (914 * V) = 914 * ((k + 1) * V) := by ring
    omega
  have hT : RatSolveTail.alloc k K ≤ 3000 * Z := by
    unfold RatSolveTail.alloc RatSolveTail.colAlloc
    have h₁ := AdjW.ratMakeAlloc_sq_le (2 * K)
    have h₂ : (2 * K + 1) ^ 2 ≤ 4 * X := by rw [← hX]; nlinarith
    have h₃ : K + 2 + RatMake.alloc (2 * K) (2 * K) ≤ 2990 * Y := by omega
    have h₄ : k * (K + 2 + RatMake.alloc (2 * K) (2 * K)) ≤ (k + 1) * (2990 * Y) := Nat.mul_le_mul (by omega) h₃
    have e₄ : (k + 1) * (2990 * Y) = 2990 * ((k + 1) * Y) := by ring
    omega
  have e : 5000 * ((k + 1) ^ 7 * (b + 1) ^ 2) = 5000 * Z := by rw [← hZ, ← hY]; ring
  rw [e]
  omega

/-- The linear combination: `≤ 573898361000 (k + 1)⁹ (n + 1)⁷ (β + 1)³`. -/
theorem linCombTime_le (n k β : ℕ) :
    LinComb.time n k (β + Proj.coeffBits n k β) (β + Proj.coeffBits n k β) ≤
      573898361000 * ((k + 1) ^ 9 * (n + 1) ^ 7 * (β + 1) ^ 3) := by
  have h := LinComb.time_le n k (β + Proj.coeffBits n k β) (β + Proj.coeffBits n k β)
  have hc := coeffBits_add_succ_le n k β
  obtain ⟨c, hcd⟩ : ∃ c, β + Proj.coeffBits n k β = c := ⟨_, rfl⟩
  rw [hcd] at h hc ⊢
  obtain ⟨W, hW⟩ : ∃ W, (k + 1) ^ 2 * (n + 1) ^ 2 * (β + 1) = W := ⟨_, rfl⟩
  rw [hW] at hc
  have h₁ : (c + 1) * (c + 1) ^ 2 ≤ (241 * W) * (241 * W) ^ 2 :=
    Nat.mul_le_mul hc (Nat.pow_le_pow_left hc 2)
  have e₁ : 41000 * (n + 1) * (k + 1) ^ 3 * (c + 1) * (c + 1) ^ 2 =
      41000 * ((n + 1) * (k + 1) ^ 3) * ((c + 1) * (c + 1) ^ 2) := by ring
  have e₂ : 573898361000 * ((k + 1) ^ 9 * (n + 1) ^ 7 * (β + 1) ^ 3) =
      41000 * ((n + 1) * (k + 1) ^ 3) * ((241 * W) * (241 * W) ^ 2) := by rw [← hW]; ring
  rw [e₁] at h
  rw [e₂]
  exact h.trans (Nat.mul_le_mul_left _ h₁)

/-- The cells of the linear combination: `≤ 58081000 (k + 1)⁷ (n + 1)⁵ (β + 1)²`. -/
theorem linCombAlloc_le (n k β : ℕ) :
    LinComb.alloc n k (β + Proj.coeffBits n k β) (β + Proj.coeffBits n k β) ≤
      58081000 * ((k + 1) ^ 7 * (n + 1) ^ 5 * (β + 1) ^ 2) := by
  have h := LinComb.alloc_le n k (β + Proj.coeffBits n k β) (β + Proj.coeffBits n k β)
  have hc := coeffBits_add_succ_le n k β
  obtain ⟨c, hcd⟩ : ∃ c, β + Proj.coeffBits n k β = c := ⟨_, rfl⟩
  rw [hcd] at h hc ⊢
  obtain ⟨W, hW⟩ : ∃ W, (k + 1) ^ 2 * (n + 1) ^ 2 * (β + 1) = W := ⟨_, rfl⟩
  rw [hW] at hc
  have h₁ : (c + 1) * (c + 1) ≤ (241 * W) * (241 * W) := Nat.mul_le_mul hc hc
  have e₁ : 1000 * (n + 1) * (k + 1) ^ 3 * (c + 1) * (c + 1) =
      1000 * ((n + 1) * (k + 1) ^ 3) * ((c + 1) * (c + 1)) := by ring
  have e₂ : 58081000 * ((k + 1) ^ 7 * (n + 1) ^ 5 * (β + 1) ^ 2) =
      1000 * ((n + 1) * (k + 1) ^ 3) * ((241 * W) * (241 * W)) := by rw [← hW]; ring
  rw [e₁] at h
  rw [e₂]
  exact h.trans (Nat.mul_le_mul_left _ h₁)

/-! ### One projection -/

/-- The instruction bound of one projection in `ProjOutW`: `6 · 10¹¹ (n + 1)¹⁶ (β + 1)³`. -/
def projT (n β : ℕ) : ℕ := 600000000000 * ((n + 1) ^ 16 * (β + 1) ^ 3)

/-- The cells of one projection in `ProjOutW`: `61 · 10⁶ (n + 1)¹² (β + 1)²`. -/
def projA (n β : ℕ) : ℕ := 61000000 * ((n + 1) ^ 12 * (β + 1) ^ 2)

/-- `projT` is monotone. -/
theorem projT_mono {n n' β β' : ℕ} (hn : n ≤ n') (hβ : β ≤ β') : projT n β ≤ projT n' β' := by
  unfold projT; gcongr

/-- `projA` is monotone. -/
theorem projA_mono {n n' β β' : ℕ} (hn : n ≤ n') (hβ : β ≤ β') : projA n β ≤ projA n' β' := by
  unfold projA; gcongr

/-- **Closed form of one projection**: `ProjW.time n k β β ≤ projT n β` for `k ≤ n`. -/
theorem projTime_le {n k β : ℕ} (hk : k ≤ n) : ProjW.time n k β β ≤ projT n β := by
  unfold ProjW.time projT
  have h₁ := gramTime_le n k β
  have h₂ := rhsTime_le n k β
  have h₃ := ratSolveTime_le' (solBits_succ_le k (Proj.formBits n β))
  have h₄ := linCombTime_le n k β
  have hb := formBits_succ_le n β
  obtain ⟨b, hbd⟩ : ∃ b, Proj.formBits n β = b := ⟨_, rfl⟩
  rw [hbd] at h₃ hb ⊢
  have m₁ := monomial_le (β := β) hk (show 2 + 6 ≤ 16 by norm_num) (show 3 ≤ 3 by norm_num)
  have m₂ := monomial_le (β := β) hk (show 1 + 6 ≤ 16 by norm_num) (show 3 ≤ 3 by norm_num)
  have m₄ := monomial_le (β := β) hk (show 9 + 7 ≤ 16 by norm_num) (show 3 ≤ 3 by norm_num)
  have m₃ := monomial_le (β := β) hk (show 7 + 4 ≤ 16 by norm_num) (show 2 ≤ 3 by norm_num)
  have m₀ := monomial_le (β := β) hk (show 0 + 1 ≤ 16 by norm_num) (show 0 ≤ 3 by norm_num)
  -- the solver at `b ≤ 20 (n + 1)² (β + 1) - 1`
  have hb2 : (k + 1) ^ 7 * (b + 1) ^ 2 ≤ 400 * ((k + 1) ^ 7 * (n + 1) ^ 4 * (β + 1) ^ 2) := by
    calc (k + 1) ^ 7 * (b + 1) ^ 2 ≤ (k + 1) ^ 7 * (20 * (n + 1) ^ 2 * (β + 1)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
      _ = 400 * ((k + 1) ^ 7 * (n + 1) ^ 4 * (β + 1) ^ 2) := by ring
  obtain ⟨P, hP⟩ : ∃ P, (n + 1) ^ 16 * (β + 1) ^ 3 = P := ⟨_, rfl⟩
  rw [hP] at m₁ m₂ m₃ m₄ m₀
  simp only [pow_zero, pow_one, one_mul, mul_one] at m₀
  unfold ZeroVecW.time
  omega

/-- **Closed form of the cells of one projection**: `ProjW.alloc n k β β ≤ projA n β` for `k ≤ n`. -/
theorem projAlloc_le {n k β : ℕ} (hk : k ≤ n) : ProjW.alloc n k β β ≤ projA n β := by
  unfold ProjW.alloc projA
  have h₁ := gramAlloc_le n k β
  have h₂ := rhsAlloc_le n k β
  have h₃ := ratSolveAlloc_le' (solBits_succ_le k (Proj.formBits n β))
  have h₄ := linCombAlloc_le n k β
  have hb := formBits_succ_le n β
  obtain ⟨b, hbd⟩ : ∃ b, Proj.formBits n β = b := ⟨_, rfl⟩
  rw [hbd] at h₃ hb ⊢
  have m₁ := monomial_le' (β := β) hk (show 2 + 5 ≤ 12 by norm_num) (show 2 ≤ 2 by norm_num)
  have m₂ := monomial_le' (β := β) hk (show 1 + 5 ≤ 12 by norm_num) (show 2 ≤ 2 by norm_num)
  have m₄ := monomial_le' (β := β) hk (show 7 + 5 ≤ 12 by norm_num) (show 2 ≤ 2 by norm_num)
  have m₃ := monomial_le' (β := β) hk (show 7 + 4 ≤ 12 by norm_num) (show 2 ≤ 2 by norm_num)
  have m₀ := monomial_le' (β := β) hk (show 0 + 1 ≤ 12 by norm_num) (show 0 ≤ 2 by norm_num)
  have hb2 : (k + 1) ^ 7 * (b + 1) ^ 2 ≤ 400 * ((k + 1) ^ 7 * (n + 1) ^ 4 * (β + 1) ^ 2) := by
    calc (k + 1) ^ 7 * (b + 1) ^ 2 ≤ (k + 1) ^ 7 * (20 * (n + 1) ^ 2 * (β + 1)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
      _ = 400 * ((k + 1) ^ 7 * (n + 1) ^ 4 * (β + 1) ^ 2) := by ring
  obtain ⟨P, hP⟩ : ∃ P, (n + 1) ^ 12 * (β + 1) ^ 2 = P := ⟨_, rfl⟩
  rw [hP] at m₁ m₂ m₃ m₄ m₀
  simp only [pow_zero, pow_one, one_mul, mul_one] at m₀
  unfold ZeroVecW.alloc
  omega

end ProjOutW

end ShortestVectorLIP.WordRAM.IqsW
