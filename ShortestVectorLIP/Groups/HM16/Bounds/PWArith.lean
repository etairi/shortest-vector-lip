import Mathlib

/-!
# [HM16] for solvable groups: arithmetic for Pálfy–Wolf (M5, workstream WS2)

The numerical inequalities behind the primitive case of Pálfy–Wolf (`Bounds/PalfyWolf.lean`),
in the parametrization of [Ser96, Lemma 2.2] (`|V| = x^e` with `x = p^a`,
`|G| ≤ a · |C/B| · e² · (x - 1)`). With `24⁴ |C/B|¹² ≤ e⁵⁴` (the bound on `C/B` from the
induction hypothesis), the claim `24⁴ |G|¹² ≤ |V|²⁷` reduces to

* `e = 1`: `24⁴ (a (x - 1))¹² ≤ x²⁷` (`pw_arith_e_one`);
* `e ≥ 2`: `a¹² e⁷⁸ (x - 1)¹² ≤ x^{27 e}` (`pw_arith_main`), where every prime divisor of `e`
  divides `x - 1` ([Ser96, Lemma 2.2(f)]) and `(x, e) ≠ (3, 2)`. The exception `(3, 2)`
  (`GL(2, 3)`, where Pálfy–Wolf is nearly sharp) is handled with the exact bound `|Sp(2, 2)| = 6`.

`a` enters only through `2a ≤ 2^a ≤ x`. The constants were checked by exhaustive search for
`x < 5000`, `e < 300` (Python, before formalization; the Lean proofs below cover all values).
-/

namespace ShortestVectorLIP.HM16

/-- `2a ≤ 2^a`. -/
theorem two_mul_le_two_pow_ws2 (a : ℕ) : 2 * a ≤ 2 ^ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · norm_num
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    rw [pow_succ]
    omega

/-- `e² < 3^e`. -/
theorem sq_lt_three_pow_ws2 (e : ℕ) : e ^ 2 < 3 ^ e := by
  rcases Nat.lt_or_ge e 2 with he | he
  · interval_cases e <;> norm_num
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    have h1 : (e + 1) ^ 2 ≤ 3 * e ^ 2 := by nlinarith
    calc (e + 1) ^ 2 ≤ 3 * e ^ 2 := h1
      _ < 3 * 3 ^ e := by omega
      _ = 3 ^ (e + 1) := by ring

/-- **The case `e = 1`** (`G ≤ ΓL(1, x)`): `24⁴ (a (x - 1))¹² ≤ x²⁷` when `2a ≤ x`. -/
theorem pw_arith_e_one {x a : ℕ} (hx : 2 ≤ x) (ha : 2 * a ≤ x) :
    24 ^ 4 * (a * (x - 1)) ^ 12 ≤ x ^ 27 := by
  have hid : 24 ^ 4 * (a * (x - 1)) ^ 12 = 81 * (2 * a * (x - 1)) ^ 12 := by ring
  rw [hid]
  rcases Nat.lt_or_ge x 5 with h5 | h5
  · have ha2 : a ≤ 2 := by omega
    interval_cases x <;> interval_cases a <;> omega
  · have h1 : (2 * a * (x - 1)) ^ 12 ≤ (x * x) ^ 12 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul ha (Nat.sub_le x 1)) 12
    have h2 : 81 ≤ x ^ 3 := by
      calc 81 ≤ 5 ^ 3 := by norm_num
        _ ≤ x ^ 3 := Nat.pow_le_pow_left h5 3
    calc 81 * (2 * a * (x - 1)) ^ 12 ≤ x ^ 3 * (x * x) ^ 12 := Nat.mul_le_mul h2 h1
      _ = x ^ 27 := by ring

/-- `e⁷⁸ ≤ 4096 · 3^{27e - 24}` for `e ≥ 5`. -/
theorem pow_seventyeight_le_ws2 {e : ℕ} (he : 5 ≤ e) : e ^ 78 ≤ 4096 * 3 ^ (27 * e - 24) := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    have h1 : 5 ^ 78 * (e + 1) ^ 78 ≤ 6 ^ 78 * e ^ 78 := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left (by omega) 78
    have h2 : 6 ^ 78 * e ^ 78 ≤ 5 ^ 78 * (3 ^ 27 * e ^ 78) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by norm_num)
    have h3 : (e + 1) ^ 78 ≤ 3 ^ 27 * e ^ 78 :=
      Nat.le_of_mul_le_mul_left (h1.trans h2) (by norm_num)
    have h4 : 27 * (e + 1) - 24 = 27 + (27 * e - 24) := by omega
    calc (e + 1) ^ 78 ≤ 3 ^ 27 * e ^ 78 := h3
      _ ≤ 3 ^ 27 * (4096 * 3 ^ (27 * e - 24)) := Nat.mul_le_mul_left _ ih
      _ = 4096 * 3 ^ (27 * (e + 1) - 24) := by rw [h4, pow_add]; ring

/-- **The case `e ≥ 2`**: `a¹² e⁷⁸ (x - 1)¹² ≤ x^{27 e}` when `2a ≤ x`, `x ≥ 3`, the primes `2`
and `3` divide `x - 1` when they divide `e`, and `(x, e) ≠ (3, 2)`. -/
theorem pw_arith_main {x a e : ℕ} (hx : 3 ≤ x) (ha : 2 * a ≤ x) (he : 2 ≤ e)
    (h32 : ¬ (x = 3 ∧ e = 2)) (h2 : 2 ∣ e → 2 ∣ x - 1) (h3 : 3 ∣ e → 3 ∣ x - 1) :
    a ^ 12 * e ^ 78 * (x - 1) ^ 12 ≤ x ^ (27 * e) := by
  -- the special case `(x, e) = (3, 4)`
  by_cases h34 : x = 3 ∧ e = 4
  · obtain ⟨rfl, rfl⟩ := h34
    have : a ≤ 1 := by omega
    interval_cases a <;> norm_num
  have hax : (2 * a * (x - 1)) ^ 12 ≤ x ^ 24 := by
    calc (2 * a * (x - 1)) ^ 12 ≤ (x * x) ^ 12 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul ha (Nat.sub_le x 1)) 12
      _ = x ^ 24 := by ring
  -- the key estimate `e⁷⁸ ≤ 4096 x^{27e - 24}`
  have hkey : e ^ 78 ≤ 4096 * x ^ (27 * e - 24) := by
    rcases Nat.lt_or_ge e 5 with he5 | he5
    · interval_cases e
      · -- `e = 2`: `x ≥ 5`
        have hx5 : 5 ≤ x := by
          have := h2 (by norm_num)
          omega
        calc 2 ^ 78 ≤ 4096 * 5 ^ (27 * 2 - 24) := by norm_num
          _ ≤ 4096 * x ^ (27 * 2 - 24) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx5 _)
      · -- `e = 3`: `x ≥ 4`
        have hx4 : 4 ≤ x := by
          have := h3 (by norm_num)
          omega
        calc 3 ^ 78 ≤ 4096 * 4 ^ (27 * 3 - 24) := by norm_num
          _ ≤ 4096 * x ^ (27 * 3 - 24) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx4 _)
      · -- `e = 4`, `x ≥ 4`
        have hx4 : 4 ≤ x := by omega
        calc 4 ^ 78 ≤ 4096 * 4 ^ (27 * 4 - 24) := by norm_num
          _ ≤ 4096 * x ^ (27 * 4 - 24) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx4 _)
    · calc e ^ 78 ≤ 4096 * 3 ^ (27 * e - 24) := pow_seventyeight_le_ws2 he5
        _ ≤ 4096 * x ^ (27 * e - 24) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
  have hsplit : x ^ (27 * e) = x ^ 24 * x ^ (27 * e - 24) := by
    rw [← pow_add]
    congr 1
    omega
  have hmul : 4096 * (a ^ 12 * e ^ 78 * (x - 1) ^ 12) ≤ 4096 * x ^ (27 * e) := by
    calc 4096 * (a ^ 12 * e ^ 78 * (x - 1) ^ 12) = (2 * a * (x - 1)) ^ 12 * e ^ 78 := by ring
      _ ≤ x ^ 24 * (4096 * x ^ (27 * e - 24)) := Nat.mul_le_mul hax hkey
      _ = 4096 * x ^ (27 * e) := by rw [hsplit]; ring
  exact Nat.le_of_mul_le_mul_left hmul (by norm_num)

end ShortestVectorLIP.HM16
