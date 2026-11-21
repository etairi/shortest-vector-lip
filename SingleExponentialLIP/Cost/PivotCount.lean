import SingleExponentialLIP.Shell.Quantile

/-!
# The number of greedy pivots (Eq. (34))

In Step 5 of `Shell_D` the greedy construction stops after `k` pivots. The proof of Lemma 19 uses
`k ≤ ⌈dm/R⌉` and `k log A = O(d)` (Eq. (34)). This module proves the explicit form
`k ⌊log₂ A⌋ ≤ 16 d` from the two facts that the greedy construction and Lemma 6 provide:

* `(k − 1) t < d`, where every eligible star has dimension at least `t` (from Lemma 7: each of
  the first `k − 1` increments is at least `R/(2m) ≥ t/2` while `dim T < d/2`);
* `2^{h/4} < 3^t` (Lemma 6: `B + 1 ≤ 3^{dim U_z}` with `B = 2^{h/4}`),

together with `A ≤ 3^d` and `h = window A ≥ 8`. The constant uses `3⁵ < 2⁸`.
-/

namespace SingleExponentialLIP

/-- **Eq. (34), explicit.** If the greedy construction stops after `k` pivots with
`(k − 1) t < d`, every eligible star having dimension at least `t` with `2^{h/4} < 3^t` for the
window `h = window A ≥ 8`, and `A ≤ 3^d`, then `k ⌊log₂ A⌋ ≤ 16 d`. -/
theorem mul_log_le_of_greedy {k d A t : ℕ} (hA : 2 ≤ A) (hA3 : A ≤ 3 ^ d) (h8 : 8 ≤ window A)
    (hB : 2 ^ (window A / 4) < 3 ^ t) (hk : (k - 1) * t < d) :
    k * Nat.log 2 A ≤ 16 * d := by
  obtain ⟨h1, h2, j₀, hj₀⟩ := window_spec hA
  set h := window A with hh
  set L := Nat.log 2 A with hL
  have hhL : h ≤ L := Nat.le_log_of_pow_le (by norm_num) h1
  have hLh : L < 2 * h := Nat.log_lt_of_lt_pow (by omega) h2
  -- `h = 2^{j₀}` with `j₀ ≥ 3`, so `h = 4q`
  have hj3 : 2 ≤ j₀ := by
    by_contra hcon
    have : 2 ^ j₀ ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨q, hq⟩ : ∃ q, h = 4 * q := ⟨2 ^ (j₀ - 2), by
    rw [hj₀, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega⟩
  have hqdiv : h / 4 = q := by omega
  rw [hqdiv] at hB
  -- `5q < 8t` from `2^q < 3^t` and `3⁵ < 2⁸`
  have h5q : 5 * q < 8 * t := by
    have hlt : (2 ^ q) ^ 5 < (3 ^ t) ^ 5 := Nat.pow_lt_pow_left hB (by norm_num)
    have : 2 ^ (q * 5) < 2 ^ (8 * t) := by
      calc 2 ^ (q * 5) = (2 ^ q) ^ 5 := by rw [pow_mul]
        _ < (3 ^ t) ^ 5 := hlt
        _ = (3 ^ 5) ^ t := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (2 ^ 8) ^ t := Nat.pow_le_pow_left (by norm_num) t
        _ = 2 ^ (8 * t) := by rw [← pow_mul]
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega
  -- `5L < 8d` from `2^L ≤ A ≤ 3^d`
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp at hA3
      omega
    · exact hd
  have h5L : 5 * L < 8 * d := by
    have hLA : 2 ^ L ≤ A := Nat.pow_log_le_self 2 (by omega)
    have : 2 ^ (L * 5) < 2 ^ (8 * d) := by
      calc 2 ^ (L * 5) = (2 ^ L) ^ 5 := by rw [pow_mul]
        _ ≤ A ^ 5 := Nat.pow_le_pow_left hLA 5
        _ ≤ (3 ^ d) ^ 5 := Nat.pow_le_pow_left hA3 5
        _ = (3 ^ 5) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 8) ^ d := Nat.pow_lt_pow_left (by norm_num) (by omega)
        _ = 2 ^ (8 * d) := by rw [← pow_mul]
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega
  -- the main estimate, with `k = j + 1`
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hk
  have e1 : j * L ≤ 8 * (j * q) := by
    have : L ≤ 8 * q := by omega
    calc j * L ≤ j * (8 * q) := Nat.mul_le_mul_left j this
      _ = 8 * (j * q) := by ring
  have e2 : 5 * (j * q) ≤ 8 * (j * t) := by
    calc 5 * (j * q) = j * (5 * q) := by ring
      _ ≤ j * (8 * t) := Nat.mul_le_mul_left j h5q.le
      _ = 8 * (j * t) := by ring
  nlinarith

end SingleExponentialLIP
