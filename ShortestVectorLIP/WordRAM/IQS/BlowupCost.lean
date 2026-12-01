import ShortestVectorLIP.WordRAM.IQS.BlowupMat
import ShortestVectorLIP.WordRAM.CostMono

/-!
# [IQS18] on the word RAM, IX: costs of the blow-up matrix

Monotonicity and closed forms of the costs of `BlowupMatW` (`BlowupMat.lean`), from the monotonicity of the costs of
`RatDot` (`CostMono.lean`) and their closed forms (`RatDot.time_le`, `RatDot.alloc_le`). They are kept apart from
`BlowupMat.lean` because `CostMono.lean` has a large import closure. It proves no numbered lemma of the paper.

## Closed forms

With `Q = (p + 1)³ (m + 1) (n + 1) (D + 1)²`:

* `BlowupMatW.time p m n D β ℓ ≤ 40072 Q (β + 1) (ℓ + 1)²`;
* `BlowupMatW.alloc p m n D β ℓ ≤ 908 Q (β + 1) (ℓ + 1)`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

namespace BlowupMatW

/-- `ents` is monotone. -/
theorem ents_mono {m m' n n' D D' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hD : D ≤ D') : ents m n D ≤ ents m' n' D' := by
  unfold ents
  exact Nat.mul_le_mul (Nat.mul_le_mul hm hD) (Nat.mul_le_mul hn hD)

/-- `entryTime` is monotone. -/
theorem entryTime_mono {p p' β β' ℓ ℓ' : ℕ} (hp : p ≤ p') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    entryTime p β ℓ ≤ entryTime p' β' ℓ' := by
  unfold entryTime
  have := RatDot.time_mono hp hβ hℓ
  omega

/-- `entryAlloc` is monotone. -/
theorem entryAlloc_mono {p p' β β' ℓ ℓ' : ℕ} (hp : p ≤ p') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    entryAlloc p β ℓ ≤ entryAlloc p' β' ℓ' := by
  unfold entryAlloc
  have := RatDot.alloc_mono hp hβ hℓ
  omega

/-- **`time` is monotone** in all its arguments. -/
@[gcongr] theorem time_mono {p p' m m' n n' D D' β β' ℓ ℓ' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n')
    (hD : D ≤ D') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') : time p m n D β ℓ ≤ time p' m' n' D' β' ℓ' := by
  unfold time
  have := Nat.mul_le_mul (ents_mono hm hn hD) (Nat.add_le_add_right (entryTime_mono hp hβ hℓ) 2)
  omega

/-- **`alloc` is monotone** in all its arguments. -/
@[gcongr] theorem alloc_mono {p p' m m' n n' D D' β β' ℓ ℓ' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n')
    (hD : D ≤ D') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') : alloc p m n D β ℓ ≤ alloc p' m' n' D' β' ℓ' := by
  unfold alloc
  have h₁ := Nat.mul_le_mul (ents_mono hm hn hD) (Nat.add_le_add_right (entryAlloc_mono hp hβ hℓ) 1)
  have h₂ : m * D ≤ m' * D' := Nat.mul_le_mul hm hD
  have h₃ : n * D ≤ n' * D' := Nat.mul_le_mul hn hD
  omega

/-- `ents m n D ≤ (m + 1)(n + 1)(D + 1)²`. -/
theorem ents_le (m n D : ℕ) : ents m n D ≤ (m + 1) * (n + 1) * (D + 1) ^ 2 := by
  unfold ents
  have h : m * D * (n * D) = m * n * (D * D) := by ring
  rw [h]
  have h₁ : m * n ≤ (m + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : D * D ≤ (D + 1) ^ 2 := by nlinarith
  exact Nat.mul_le_mul h₁ h₂

/-- `p + 1 ≤ (p + 1)³ X` for `X ≥ 1`. -/
theorem succ_le_cube_mul (p X : ℕ) (hX : 1 ≤ X) : p + 1 ≤ (p + 1) ^ 3 * X := by
  have h1 : p + 1 ≤ (p + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  calc p + 1 ≤ (p + 1) ^ 3 := h1
    _ = (p + 1) ^ 3 * 1 := (mul_one _).symm
    _ ≤ (p + 1) ^ 3 * X := Nat.mul_le_mul_left _ hX

/-- **Closed form of `time`.** -/
theorem time_le (p m n D β ℓ : ℕ) :
    time p m n D β ℓ ≤ 40072 * ((p + 1) ^ 3 * (m + 1) * (n + 1) * (D + 1) ^ 2) * (β + 1) * (ℓ + 1) ^ 2 := by
  obtain ⟨R, hR⟩ : ∃ R, (p + 1) ^ 3 * ((β + 1) * (ℓ + 1) ^ 2) = R := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, (m + 1) * (n + 1) * (D + 1) ^ 2 = E := ⟨_, rfl⟩
  have hR1 : p + 1 ≤ R := hR ▸ succ_le_cube_mul p _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  have hE1 : 1 ≤ E := hE ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have hd : RatDot.time p β ℓ ≤ 40000 * R :=
    (RatDot.time_le p β ℓ).trans (le_of_eq (by rw [← hR]; ring))
  have he : ents m n D ≤ E := hE ▸ ents_le m n D
  have h₁ : ents m n D * (entryTime p β ℓ + 2) ≤ E * (40042 * R) :=
    Nat.mul_le_mul he (by unfold entryTime; omega)
  have hER : 1 ≤ E * R := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h₃ : 40072 * ((p + 1) ^ 3 * (m + 1) * (n + 1) * (D + 1) ^ 2) * (β + 1) * (ℓ + 1) ^ 2 =
      40072 * (E * R) := by rw [← hE, ← hR]; ring
  have h₄ : E * (40042 * R) = 40042 * (E * R) := by ring
  unfold time
  rw [h₃]
  omega

/-- **Closed form of `alloc`.** -/
theorem alloc_le (p m n D β ℓ : ℕ) :
    alloc p m n D β ℓ ≤ 908 * ((p + 1) ^ 3 * (m + 1) * (n + 1) * (D + 1) ^ 2) * (β + 1) * (ℓ + 1) := by
  obtain ⟨R, hR⟩ : ∃ R, (p + 1) ^ 3 * ((β + 1) * (ℓ + 1)) = R := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, (m + 1) * (n + 1) * (D + 1) ^ 2 = E := ⟨_, rfl⟩
  have hR1 : p + 1 ≤ R := hR ▸ succ_le_cube_mul p _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  have hE1 : 1 ≤ E := hE ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have hd : RatDot.alloc p β ℓ ≤ 900 * R :=
    (RatDot.alloc_le p β ℓ).trans (le_of_eq (by rw [← hR]; ring))
  have he : ents m n D ≤ E := hE ▸ ents_le m n D
  have h₁ : ents m n D * (entryAlloc p β ℓ + 1) ≤ E * (903 * R) :=
    Nat.mul_le_mul he (by unfold entryAlloc; omega)
  have hD2 : D ≤ (D + 1) ^ 2 := by nlinarith
  have hm1 : m ≤ (m + 1) * (n + 1) := by nlinarith
  have hmD : m * D ≤ E := hE ▸ Nat.mul_le_mul hm1 hD2
  have hnD : n * D ≤ E := by
    rw [← hE]
    have : n ≤ (m + 1) * (n + 1) := by nlinarith
    exact Nat.mul_le_mul this hD2
  have hER : E ≤ E * R := Nat.le_mul_of_pos_right E (by omega)
  have h₃ : 908 * ((p + 1) ^ 3 * (m + 1) * (n + 1) * (D + 1) ^ 2) * (β + 1) * (ℓ + 1) = 908 * (E * R) := by
    rw [← hE, ← hR]; ring
  have h₄ : E * (903 * R) = 903 * (E * R) := by ring
  unfold alloc
  rw [h₃]
  omega

end BlowupMatW

end ShortestVectorLIP.WordRAM.IqsW
