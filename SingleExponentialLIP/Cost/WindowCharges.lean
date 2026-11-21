import Mathlib

/-!
# Window charges between lattice calls (Lemma 19)

This module formalizes the summation at the end of the proof of Lemma 19 (*Cost between lattice
calls*) of §6. By (35), the level edges of a path whose parent lies in the large-shell window `h`
carry total logarithmic charge at most `(1 + M_h)(1 + 6h)`, where `M_h = c⁻¹ √(D log(2 + D/h)/h)`.
In this project `c = 1/64` and all logarithms are to base `2`, so
`M_h = 64 √(D log₂(2 + D/h)/h)`. The paper sums (35) over the windows of a path using
`h ≤ D log 3`, the estimate `log(2 + u) = O(√u)` for `u = D/h ≥ 1/log 3`, the bound
`O(D^{3/4} h^{1/4})` for both terms of (35), and the geometric series over the windows
`h₀ 2^{-j}` below the largest window `h₀`; the total is `O(D)`.

## Main results

* `SingleExponentialLIP.logb_two_add_le_two_mul_sqrt`: `log₂(2 + u) ≤ 2 √u` for `u ≥ 1/2`.
* `SingleExponentialLIP.window_charge_le`: the charge of one window `x ∈ [1, 2D]` is at most
  `7x + 448 √2 · D^{3/4} x^{1/4}`.
* `SingleExponentialLIP.sum_le_mul_of_pow_two`: the geometric series over a finite set of distinct
  powers of two.
* `SingleExponentialLIP.sum_window_charge_le_of_le_two_mul`: summed over any finite set of windows
  (powers of two `h` with `1 ≤ h ≤ 2D`, real `D ≥ 1`), the charges total at most `4900 D`.
* `SingleExponentialLIP.sum_window_charge_le`: **Lemma 19, window charges.** Summed over any finite
  set of windows (powers of two `h` with `1 ≤ h ≤ D log₂ 3`), the charges total at most `5000 D`.

## Implementation notes

The fourth roots `h^{1/4}` of the paper are written `√(√h)`. The windows are summed through
`sum_le_mul_of_pow_two`. If `φ ≥ 0` is monotone, `φ(x/2) ≤ ρ φ(x)` and `1 + ρK ≤ K`, then the
sum of `φ` over a finite set of powers of two, all at most `H`, is at most `K φ(H)`. It is used
with `φ = id`, `ρ = 1/2`, `K = 2` (so `∑ h ≤ 2H`, the paper's `h ≤ D log 3` together with the
geometric series), and with `φ = √∘√`, `ρ = 2^{-1/4}`, `K = 32/5 > 1/(1 − 2^{-1/4})`. Only
`h ≤ 2D` is used (from `log₂ 3 ≤ 2`). The argument gives the constant
`28 + (14336/5) · 2^{3/4} ≈ 4850`; it is rounded to `4900` in the real form and to the assigned
`5000` in `sum_window_charge_le`.
-/

namespace SingleExponentialLIP

/-! ### The estimate `log₂(2 + u) ≤ 2 √u` -/

/-- On `[1/2, 4]`, the tangent bound `log(1 + u/2) ≤ u/2` gives `log(2 + u) ≤ 2 log 2 · √u`. -/
theorem log_two_add_le_of_le_four {u : ℝ} (hu : 1 / 2 ≤ u) (hu4 : u ≤ 4) :
    Real.log (2 + u) ≤ 2 * Real.log 2 * Real.sqrt u := by
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hss : Real.sqrt u ^ 2 = u := Real.sq_sqrt (by linarith)
  have hs07 : 7 / 10 ≤ Real.sqrt u :=
    (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 10) (by linarith)).2 (by norm_num; linarith)
  have hs2 : Real.sqrt u ≤ 2 :=
    (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).2 (by norm_num; linarith)
  have hsplit : Real.log (2 + u) = Real.log 2 + Real.log (1 + u / 2) := by
    rw [← Real.log_mul two_ne_zero (by linarith : (0 : ℝ) < 1 + u / 2).ne']
    congr 1
    ring
  have htan := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u / 2)
  nlinarith [mul_nonneg (sub_nonneg.2 hlog2.le) (by linarith : (0 : ℝ) ≤ 2 * Real.sqrt u - 1),
    mul_nonneg (sub_nonneg.2 hs07) (sub_nonneg.2 hs2)]

/-- Self-similarity: the estimate `log(2 + u) ≤ 2 log 2 · √u` at `u ≥ 1` implies it at `4u`. -/
theorem log_two_add_four_mul_le {u : ℝ} (hu : 1 ≤ u)
    (h : Real.log (2 + u) ≤ 2 * Real.log 2 * Real.sqrt u) :
    Real.log (2 + 4 * u) ≤ 2 * Real.log 2 * Real.sqrt (4 * u) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq : Real.sqrt (4 * u) = 2 * Real.sqrt u := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) u,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hs1 : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 hu
  have hmul : Real.log (4 * (2 + u)) = 2 * Real.log 2 + Real.log (2 + u) := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by linarith : (0 : ℝ) < 2 + u).ne',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hle : Real.log (2 + 4 * u) ≤ Real.log (4 * (2 + u)) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [hsq]
  nlinarith [mul_nonneg hlog2.le (sub_nonneg.2 hs1)]

/-- The estimate `log(2 + u) ≤ 2 log 2 · √u` on `[1/2, 4^{n+1}]`, by induction on `n`. -/
theorem log_two_add_le_of_le_pow (n : ℕ) {u : ℝ} (hu : 1 / 2 ≤ u) (hun : u ≤ 4 ^ (n + 1)) :
    Real.log (2 + u) ≤ 2 * Real.log 2 * Real.sqrt u := by
  induction n generalizing u with
  | zero => exact log_two_add_le_of_le_four hu (by simpa using hun)
  | succ n ih =>
    rcases le_or_gt u 4 with h4 | h4
    · exact log_two_add_le_of_le_four hu h4
    · have h1 : 1 ≤ u / 4 := by linarith
      have h2 : u / 4 ≤ 4 ^ (n + 1) := by
        rw [pow_succ] at hun
        linarith
      have h := log_two_add_four_mul_le h1 (ih (by linarith) h2)
      rwa [show 4 * (u / 4) = u by ring] at h

/-- `log₂(2 + u) ≤ 2 √u` for `u ≥ 1/2` (used with `u = D/h ≥ 1/log₂ 3`). -/
theorem logb_two_add_le_two_mul_sqrt {u : ℝ} (hu : 1 / 2 ≤ u) :
    Real.logb 2 (2 + u) ≤ 2 * Real.sqrt u := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt u (by norm_num : (1 : ℝ) < 4)
  have hun : u ≤ 4 ^ (n + 1) := by
    rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]
  have h := log_two_add_le_of_le_pow n hu hun
  rw [← Real.log_div_log, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  linarith

/-- `log₂ 3 ≤ 2`. -/
theorem logb_two_three_le_two : Real.logb 2 3 ≤ 2 := by
  rw [← Real.log_div_log, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h34 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  linarith

/-! ### Geometric series over distinct powers of two -/

/-- If `a < b` are powers of two, then `a ≤ b / 2`. -/
theorem cast_le_div_two_of_lt {a b : ℕ} (ha : ∃ i, a = 2 ^ i) (hb : ∃ k, b = 2 ^ k)
    (hab : a < b) : (a : ℝ) ≤ b / 2 := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨k, rfl⟩ := hb
  have hik : i < k := by
    by_contra hki
    exact absurd hab (not_lt.2 (Nat.pow_le_pow_right two_pos (not_lt.1 hki)))
  have h : 2 ^ i * 2 ≤ 2 ^ k := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right two_pos hik
  have h' : ((2 ^ i * 2 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

/-- **Geometric series over distinct powers of two.** Let `φ` be monotone and nonnegative on
`[0, ∞)`, with `φ(x/2) ≤ ρ φ(x)` for `x ≥ 0`, and let `K ≥ 0` satisfy `1 + ρ K ≤ K`. If every
element of a finite set `S` of naturals is a power of two and at most `H ≥ 0`, then
`∑_{h ∈ S} φ(h) ≤ K φ(H)`. -/
theorem sum_le_mul_of_pow_two {φ : ℝ → ℝ} {ρ K : ℝ} (hK : 0 ≤ K) (hρK : 1 + ρ * K ≤ K)
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) (hφm : Monotone φ) (hφ2 : ∀ x, 0 ≤ x → φ (x / 2) ≤ ρ * φ x)
    (S : Finset ℕ) (hS : ∀ h ∈ S, ∃ j, h = 2 ^ j) (H : ℝ) (hH0 : 0 ≤ H)
    (hH : ∀ h ∈ S, (h : ℝ) ≤ H) :
    ∑ h ∈ S, φ h ≤ K * φ H := by
  induction S using Finset.induction_on_max generalizing H with
  | empty =>
    rw [Finset.sum_empty]
    exact mul_nonneg hK (hφ0 H hH0)
  | insert a s has ih =>
    have hamem : a ∈ insert a s := Finset.mem_insert_self a s
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    rw [Finset.sum_insert (fun h => lt_irrefl a (has a h))]
    have hs : ∑ h ∈ s, φ h ≤ K * φ (a / 2) :=
      ih (fun h hh => hS h (Finset.mem_insert_of_mem hh)) (a / 2) (by positivity)
        (fun h hh => cast_le_div_two_of_lt (hS h (Finset.mem_insert_of_mem hh)) (hS a hamem)
          (has h hh))
    have h1 : K * φ (a / 2) ≤ K * (ρ * φ a) := mul_le_mul_of_nonneg_left (hφ2 a ha0) hK
    have h2 : (1 + ρ * K) * φ a ≤ K * φ a := mul_le_mul_of_nonneg_right hρK (hφ0 a ha0)
    have h3 : K * φ a ≤ K * φ H := mul_le_mul_of_nonneg_left (hφm (hH a hamem)) hK
    linarith

/-- A finite set of powers of two, each at most `H ≥ 0`, sums to at most `2H`. -/
theorem sum_cast_le_two_mul_of_pow_two (S : Finset ℕ) (hS : ∀ h ∈ S, ∃ j, h = 2 ^ j) (H : ℝ)
    (hH0 : 0 ≤ H) (hH : ∀ h ∈ S, (h : ℝ) ≤ H) : ∑ h ∈ S, (h : ℝ) ≤ 2 * H :=
  sum_le_mul_of_pow_two (φ := fun x => x) (ρ := 1 / 2) (K := 2) (by norm_num) (by norm_num)
    (fun _ hx => hx) (fun _ _ hxy => hxy) (fun x _ => show x / 2 ≤ 1 / 2 * x by linarith)
    S hS H hH0 hH

/-- The fourth roots `√(√h)` of a finite set of powers of two, each at most `H ≥ 0`, sum to at
most `(32/5) √(√H)`: the ratio is `2^{-1/4}`, and `1/(1 − 2^{-1/4}) < 32/5`. -/
theorem sum_sqrt_sqrt_le_of_pow_two (S : Finset ℕ) (hS : ∀ h ∈ S, ∃ j, h = 2 ^ j) (H : ℝ)
    (hH0 : 0 ≤ H) (hH : ∀ h ∈ S, (h : ℝ) ≤ H) :
    ∑ h ∈ S, Real.sqrt (Real.sqrt h) ≤ 32 / 5 * Real.sqrt (Real.sqrt H) := by
  have hq : 32 / 27 ≤ Real.sqrt (Real.sqrt 2) := by
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 32 / 27) (Real.sqrt_nonneg 2),
      Real.le_sqrt (by norm_num : (0 : ℝ) ≤ (32 / 27) ^ 2) (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hq0 : 0 < Real.sqrt (Real.sqrt 2) := by linarith
  refine sum_le_mul_of_pow_two (φ := fun x => Real.sqrt (Real.sqrt x))
    (ρ := 1 / Real.sqrt (Real.sqrt 2)) (by norm_num) ?_ (fun _ _ => Real.sqrt_nonneg _)
    (fun _ _ hxy => Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hxy)) (fun x hx => ?_) S hS H hH0 hH
  · have hρ : 1 / Real.sqrt (Real.sqrt 2) ≤ 27 / 32 := by
      rw [div_le_iff₀ hq0]
      linarith
    linarith
  · show Real.sqrt (Real.sqrt (x / 2)) ≤ 1 / Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt x)
    rw [Real.sqrt_div hx, Real.sqrt_div (Real.sqrt_nonneg x)]
    exact le_of_eq (by ring)

/-! ### The charge of one window and the sum over windows -/

/-- **One window.** For `1 ≤ D` and `1 ≤ x ≤ 2D`, the charge bound `(1 + M)(1 + 6x)` of (35), with
`M = 64 √(D log₂(2 + D/x)/x)`, is at most `7x + 448 √2 · D^{3/4} x^{1/4}`. -/
theorem window_charge_le {D x : ℝ} (hD : 1 ≤ D) (hx : 1 ≤ x) (hxD : x ≤ 2 * D) :
    (1 + 64 * Real.sqrt (D * Real.logb 2 (2 + D / x) / x)) * (1 + 6 * x) ≤
      7 * x + 448 * Real.sqrt 2 * Real.sqrt (Real.sqrt D) ^ 3 * Real.sqrt (Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have hD0 : 0 < D := by linarith
  have hu : 1 / 2 ≤ D / x := by
    rw [le_div_iff₀ hx0]
    linarith
  have hL := logb_two_add_le_two_mul_sqrt hu
  set a := Real.sqrt (Real.sqrt x) with ha_def
  set b := Real.sqrt (Real.sqrt D) with hb_def
  have ha0 : 0 < a := Real.sqrt_pos.2 (Real.sqrt_pos.2 hx0)
  have hb0 : 0 < b := Real.sqrt_pos.2 (Real.sqrt_pos.2 hD0)
  have ha2 : a ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hb2 : b ^ 2 = Real.sqrt D := Real.sq_sqrt (Real.sqrt_nonneg D)
  have ha4 : a ^ 4 = x := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2, Real.sq_sqrt hx0.le]
  have hb4 : b ^ 4 = D := by
    rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hb2, Real.sq_sqrt hD0.le]
  have hsDx : Real.sqrt (D / x) = b ^ 2 / a ^ 2 := by
    rw [Real.sqrt_div hD0.le, ha2, hb2]
  set m := Real.sqrt 2 * b ^ 3 / a ^ 3 with hm_def
  have hm0 : 0 ≤ m := by positivity
  -- the square root in `M` is at most `m = √2 · D^{3/4} / x^{3/4}`
  have hM : Real.sqrt (D * Real.logb 2 (2 + D / x) / x) ≤ m := by
    refine (Real.sqrt_le_left hm0).2 ?_
    have h1 : D * Real.logb 2 (2 + D / x) / x ≤ D * (2 * Real.sqrt (D / x)) / x :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL hD0.le) hx0.le
    have h2 : D * (2 * Real.sqrt (D / x)) / x = m ^ 2 := by
      rw [hsDx, hm_def, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← ha4, ← hb4]
      ring
    linarith
  have hstep : (1 + 64 * Real.sqrt (D * Real.logb 2 (2 + D / x) / x)) * (1 + 6 * x) ≤
      (1 + 64 * m) * (7 * x) := by
    calc (1 + 64 * Real.sqrt (D * Real.logb 2 (2 + D / x) / x)) * (1 + 6 * x)
        ≤ (1 + 64 * m) * (1 + 6 * x) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (1 + 64 * m) * (7 * x) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hmx : m * x = Real.sqrt 2 * b ^ 3 * a := by
    rw [hm_def, ← ha4, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 3 ha0.ne')]
    ring
  calc (1 + 64 * Real.sqrt (D * Real.logb 2 (2 + D / x) / x)) * (1 + 6 * x)
      ≤ (1 + 64 * m) * (7 * x) := hstep
    _ = 7 * x + 448 * (m * x) := by ring
    _ = 7 * x + 448 * Real.sqrt 2 * b ^ 3 * a := by rw [hmx]; ring

/-- **Lemma 19, window charges (real form).** For real `D ≥ 1`, summed over any finite set of
windows `h` (powers of two with `1 ≤ h ≤ 2D`), the level-edge charges `(1 + M_h)(1 + 6h)` with
`M_h = 64 √(D log₂(2 + D/h)/h)` total at most `4900 D`. -/
theorem sum_window_charge_le_of_le_two_mul {D : ℝ} (hD : 1 ≤ D) (S : Finset ℕ)
    (hS : ∀ h ∈ S, (∃ j, h = 2 ^ j) ∧ 1 ≤ h ∧ (h : ℝ) ≤ 2 * D) :
    ∑ h ∈ S, (1 + 64 * Real.sqrt (D * Real.logb 2 (2 + D / h) / h)) * (1 + 6 * (h : ℝ)) ≤
      4900 * D := by
  have hD0 : 0 < D := by linarith
  have hpow : ∀ h ∈ S, ∃ j, h = 2 ^ j := fun h hh => (hS h hh).1
  have hle : ∀ h ∈ S, (h : ℝ) ≤ 2 * D := fun h hh => (hS h hh).2.2
  have hterm : ∀ h ∈ S,
      (1 + 64 * Real.sqrt (D * Real.logb 2 (2 + D / h) / h)) * (1 + 6 * (h : ℝ)) ≤
        7 * (h : ℝ) + 448 * Real.sqrt 2 * Real.sqrt (Real.sqrt D) ^ 3 *
          Real.sqrt (Real.sqrt h) := fun h hh =>
    window_charge_le hD (by exact_mod_cast (hS h hh).2.1) (hle h hh)
  have hsum1 := sum_cast_le_two_mul_of_pow_two S hpow (2 * D) (by linarith) hle
  have hsum2 := sum_sqrt_sqrt_le_of_pow_two S hpow (2 * D) (by linarith) hle
  have hsplit : Real.sqrt (Real.sqrt (2 * D)) =
      Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt D) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) D, Real.sqrt_mul (Real.sqrt_nonneg 2)]
  have hb4 : Real.sqrt (Real.sqrt D) ^ 4 = D := by
    rw [show Real.sqrt (Real.sqrt D) ^ 4 = (Real.sqrt (Real.sqrt D) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg D), Real.sq_sqrt hD0.le]
  -- `2^{3/4} = √2 · 2^{1/4} ≤ 1.69`
  have hsq2q : Real.sqrt 2 * Real.sqrt (Real.sqrt 2) ≤ 169 / 100 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 169 / 100)]
    have : Real.sqrt 2 ≤ 1415 / 1000 :=
      (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1415 / 1000)).2 (by norm_num)
    nlinarith
  have hc : 0 ≤ 448 * Real.sqrt 2 * Real.sqrt (Real.sqrt D) ^ 3 := by positivity
  calc ∑ h ∈ S, (1 + 64 * Real.sqrt (D * Real.logb 2 (2 + D / h) / h)) * (1 + 6 * (h : ℝ))
      ≤ ∑ h ∈ S, (7 * (h : ℝ) + 448 * Real.sqrt 2 * Real.sqrt (Real.sqrt D) ^ 3 *
          Real.sqrt (Real.sqrt h)) := Finset.sum_le_sum hterm
    _ = 7 * ∑ h ∈ S, (h : ℝ) + 448 * Real.sqrt 2 * Real.sqrt (Real.sqrt D) ^ 3 *
          ∑ h ∈ S, Real.sqrt (Real.sqrt h) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 7 * (2 * (2 * D)) + 448 * Real.sqrt 2 * Real.sqrt (Real.sqrt D) ^ 3 *
          (32 / 5 * (Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt D))) := by
        rw [← hsplit]
        have := mul_le_mul_of_nonneg_left hsum2 hc
        linarith
    _ = 28 * D + 14336 / 5 * (Real.sqrt 2 * Real.sqrt (Real.sqrt 2)) *
          Real.sqrt (Real.sqrt D) ^ 4 := by ring
    _ = 28 * D + 14336 / 5 * (Real.sqrt 2 * Real.sqrt (Real.sqrt 2)) * D := by rw [hb4]
    _ ≤ 4900 * D := by nlinarith [mul_le_mul_of_nonneg_right hsq2q hD0.le]

/-- **Lemma 19, window charges.** Summed over any finite set of windows `h` (powers of two with
`1 ≤ h ≤ D log₂ 3`), the level-edge charges `(1 + M_h)(1 + 6h)` with
`M_h = 64 √(D log₂(2 + D/h)/h)` total at most `5000 D`. -/
theorem sum_window_charge_le {D : ℕ} (hD : 1 ≤ D) (S : Finset ℕ)
    (hS : ∀ h ∈ S, (∃ j, h = 2 ^ j) ∧ 1 ≤ h ∧ (h : ℝ) ≤ D * Real.logb 2 3) :
    ∑ h ∈ S, (1 + 64 * Real.sqrt (D * Real.logb 2 (2 + D / h) / h)) * (1 + 6 * (h : ℝ)) ≤
      5000 * D := by
  have hd1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hd0 : (0 : ℝ) ≤ D := by linarith
  have h3 : (D : ℝ) * Real.logb 2 3 ≤ 2 * D := by
    have := mul_le_mul_of_nonneg_left logb_two_three_le_two hd0
    linarith
  have h := sum_window_charge_le_of_le_two_mul hd1 S
    (fun h hh => ⟨(hS h hh).1, (hS h hh).2.1, (hS h hh).2.2.trans h3⟩)
  linarith

end SingleExponentialLIP
