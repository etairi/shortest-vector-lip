import Mathlib

/-!
# Arithmetic for the degree bounds: generic lemmas (M10 data plan, work package D4)

Generic natural-number inequalities used to prove `|Aut X| ≤ 60 ^ (B - 1)` for the groups of Lie
type (`docs/notes/M10-data-plan.md`, §7 and work package D4 of §8; the per-family statements are
in `Arith/Classical.lean` and `Arith/Exceptional.lean`). Nothing here is about groups.

* `pow_le_sixty_pow_of_mul_le`: `q ^ a ≤ 60 ^ b` if `a * (q - 1) ≤ 5 * b` (from `q ≤ 2 ^ (q - 1)`
  and `2 ^ 5 ≤ 60`); `two_pow_le_sixty_pow`: `2 ^ a ≤ 60 ^ b` if `a ≤ 5 * b`.
* `pow_le_sixty_pow_pow_sub_one`, `pow_le_sixty_pow_pow_sub_one_of_three_le`: the same with
  `b = q ^ m - 1`, reduced through geometric sums to a condition on `2 ^ m` (resp. `3 ^ m`) only.
* `div_mul_mul_le`: `x / g * (g * y) ≤ x * y` (the gcd in the library's order formulas cancels
  against the same gcd in its `|Out|` bounds).
* Products of the shape occurring in the order formulas: `pow_tri_mul_prod_le`,
  `prod_Icc_one_pow_two_mul_sub_one_le`.
* Small exponential-versus-polynomial inequalities (`two_pow_ge_…`, `three_pow_ge_…`,
  `four_pow_ge_…`), each by induction, and the one-step growth lemma
  `succ_pow_le_sixty_mul_pow`.

## References

* `docs/notes/M10-data-plan.md`, §4 (the bounds `B`), §7 (arithmetic), §8 (work package D4).
-/

namespace ShortestVectorLIP.Degree

open Finset

/-! ### Comparison with powers of `60` -/

/-- `q ≤ 2 ^ (q - 1)` for every natural number `q`. -/
theorem le_two_pow_sub_one (q : ℕ) : q ≤ 2 ^ (q - 1) := by
  have := @Nat.lt_two_pow_self (q - 1)
  omega

/-- `2 ^ a ≤ 60 ^ b` as soon as `a ≤ 5 * b`. -/
theorem two_pow_le_sixty_pow {a b : ℕ} (h : a ≤ 5 * b) : 2 ^ a ≤ 60 ^ b :=
  calc 2 ^ a ≤ 2 ^ (5 * b) := Nat.pow_le_pow_right (by norm_num) h
    _ = 32 ^ b := by rw [pow_mul]; norm_num
    _ ≤ 60 ^ b := Nat.pow_le_pow_left (by norm_num) b

/-- **The basic comparison**: `q ^ a ≤ 60 ^ b` as soon as `a * (q - 1) ≤ 5 * b`. -/
theorem pow_le_sixty_pow_of_mul_le {q a b : ℕ} (h : a * (q - 1) ≤ 5 * b) : q ^ a ≤ 60 ^ b :=
  calc q ^ a ≤ (2 ^ (q - 1)) ^ a := Nat.pow_le_pow_left (le_two_pow_sub_one q) a
    _ = 2 ^ (a * (q - 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 60 ^ b := two_pow_le_sixty_pow h

/-- One step of an induction on `q`: if `c * (q + 1) ≤ d * q` and `d ^ a ≤ 60 * c ^ a`, then
`(q + 1) ^ a ≤ 60 * q ^ a`. -/
theorem succ_pow_le_sixty_mul_pow {q a c d : ℕ} (hc : 0 < c) (hcd : c * (q + 1) ≤ d * q)
    (hd : d ^ a ≤ 60 * c ^ a) : (q + 1) ^ a ≤ 60 * q ^ a := by
  have h2 : (c * (q + 1)) ^ a ≤ (d * q) ^ a := Nat.pow_le_pow_left hcd a
  rw [mul_pow, mul_pow] at h2
  have h3 : d ^ a * q ^ a ≤ c ^ a * (60 * q ^ a) :=
    calc d ^ a * q ^ a ≤ 60 * c ^ a * q ^ a := Nat.mul_le_mul_right _ hd
      _ = c ^ a * (60 * q ^ a) := by ring
  exact Nat.le_of_mul_le_mul_left (h2.trans h3) (Nat.pow_pos hc)

/-- Induction on `q` with the step `(q + 1) ^ a ≤ 60 * q ^ a`: a bound `q ^ a ≤ 60 ^ (q - k)` at
`q₀ ≥ k` propagates to every `q ≥ q₀`. -/
theorem pow_le_sixty_pow_sub_of_step {a q₀ k : ℕ} (hk : k ≤ q₀)
    (hstep : ∀ q, q₀ ≤ q → (q + 1) ^ a ≤ 60 * q ^ a) (hbase : q₀ ^ a ≤ 60 ^ (q₀ - k)) :
    ∀ q, q₀ ≤ q → q ^ a ≤ 60 ^ (q - k) := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => exact hbase
  | succ q hq ih =>
    calc (q + 1) ^ a ≤ 60 * q ^ a := hstep q hq
      _ ≤ 60 * 60 ^ (q - k) := Nat.mul_le_mul_left 60 ih
      _ = 60 ^ (q + 1 - k) := by rw [show q + 1 - k = (q - k) + 1 by omega, pow_succ, mul_comm]

/-! ### Prime powers and the gcd -/

/-- The exponent of a prime power is smaller than the prime power. -/
theorem lt_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : e < p ^ e := Nat.lt_pow_self hp.one_lt

/-- A prime power with a positive exponent is at least `2`. -/
theorem two_le_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) : 2 ≤ p ^ e :=
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he

/-- If a power `p ^ e` of a prime equals a prime `r`, then `p = r` and `e = 1`. -/
theorem eq_of_prime_pow_eq_prime {p e r : ℕ} (hr : r.Prime) (h : p ^ e = r) : p = r ∧ e = 1 :=
  hr.pow_eq_iff.1 h

/-- If a power `p ^ e` of a prime `p` equals `r ^ k` with `r` prime and `k > 0`, then `p = r` and
`e = k`. -/
theorem eq_of_prime_pow_eq_prime_pow {p e r k : ℕ} (hp : p.Prime) (hr : r.Prime) (hk : 0 < k)
    (h : p ^ e = r ^ k) : p = r ∧ e = k := by
  have hpr : p = r := by
    have hdvd : p ∣ r ^ k := by
      rw [← h]
      rcases Nat.eq_zero_or_pos e with he | he
      · subst he
        simp only [pow_zero] at h
        exact absurd h.symm (Nat.one_lt_pow (by omega) hr.one_lt).ne'
      · exact dvd_pow_self p he.ne'
    exact (Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow hdvd)
  subst hpr
  exact ⟨rfl, Nat.pow_right_injective hp.two_le h⟩

/-- **Cancelling the gcd**: `x / g * (g * y) ≤ x * y`. -/
theorem div_mul_mul_le (x g y : ℕ) : x / g * (g * y) ≤ x * y := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right y (Nat.div_mul_le_self x g)

/-- `q ^ k + 1 ≤ q ^ (k + 1)` for `q ≥ 2`. -/
theorem pow_add_one_le_pow_succ {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : q ^ k + 1 ≤ q ^ (k + 1) := by
  have h1 : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

/-! ### Geometric sums -/

/-- `(q - 1) * (2 ^ m - 1) ≤ q ^ m - 1` for `q ≥ 2`. -/
theorem mul_two_pow_sub_one_le {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (q - 1) * (2 ^ m - 1) ≤ q ^ m - 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  have h1 := geom_sum_mul_add s m
  have h2 := geom_sum_mul_add 1 m
  have h3 : ∑ i ∈ range m, (1 + 1) ^ i ≤ ∑ i ∈ range m, (s + 1) ^ i :=
    Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (by omega) i
  norm_num at h2 h3
  rw [Nat.add_sub_cancel, ← h1, Nat.add_sub_cancel, ← h2, Nat.add_sub_cancel, mul_comm]
  exact Nat.mul_le_mul_right s h3

/-- `(q - 1) * (3 ^ m - 1) ≤ 2 * (q ^ m - 1)` for `q ≥ 3`. -/
theorem mul_three_pow_sub_one_le {q : ℕ} (hq : 3 ≤ q) (m : ℕ) :
    (q - 1) * (3 ^ m - 1) ≤ 2 * (q ^ m - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  have h1 := geom_sum_mul_add s m
  have h2 := geom_sum_mul_add 2 m
  have h3 : ∑ i ∈ range m, (2 + 1) ^ i ≤ ∑ i ∈ range m, (s + 1) ^ i :=
    Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (by omega) i
  norm_num at h2 h3
  rw [Nat.add_sub_cancel, ← h1, Nat.add_sub_cancel, ← h2, Nat.add_sub_cancel]
  have h4 : 2 ≤ s := by omega
  calc s * ((∑ i ∈ range m, 3 ^ i) * 2)
      = 2 * ((∑ i ∈ range m, 3 ^ i) * s) := by ring
    _ ≤ 2 * ((∑ i ∈ range m, (s + 1) ^ i) * s) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s h3)

/-- `q ^ a ≤ 60 ^ (q ^ m - 1)` for `q ≥ 2` as soon as `a ≤ 5 * (2 ^ m - 1)`. -/
theorem pow_le_sixty_pow_pow_sub_one {q a m : ℕ} (hq : 2 ≤ q) (h : a ≤ 5 * (2 ^ m - 1)) :
    q ^ a ≤ 60 ^ (q ^ m - 1) := by
  apply pow_le_sixty_pow_of_mul_le
  calc a * (q - 1) ≤ 5 * (2 ^ m - 1) * (q - 1) := Nat.mul_le_mul_right _ h
    _ = 5 * ((q - 1) * (2 ^ m - 1)) := by ring
    _ ≤ 5 * (q ^ m - 1) := Nat.mul_le_mul_left 5 (mul_two_pow_sub_one_le hq m)

/-- `q ^ a ≤ 60 ^ (q ^ m - 1)` for `q ≥ 3` as soon as `2 * a ≤ 5 * (3 ^ m - 1)`. -/
theorem pow_le_sixty_pow_pow_sub_one_of_three_le {q a m : ℕ} (hq : 3 ≤ q)
    (h : 2 * a ≤ 5 * (3 ^ m - 1)) : q ^ a ≤ 60 ^ (q ^ m - 1) := by
  apply pow_le_sixty_pow_of_mul_le
  have h1 := mul_three_pow_sub_one_le hq m
  have h2 : 2 * (a * (q - 1)) ≤ 2 * (5 * (q ^ m - 1)) :=
    calc 2 * (a * (q - 1)) = (2 * a) * (q - 1) := by ring
      _ ≤ 5 * (3 ^ m - 1) * (q - 1) := Nat.mul_le_mul_right _ h
      _ = 5 * ((q - 1) * (3 ^ m - 1)) := by ring
      _ ≤ 5 * (2 * (q ^ m - 1)) := Nat.mul_le_mul_left 5 h1
      _ = 2 * (5 * (q ^ m - 1)) := by ring
  omega

/-! ### Products in the order formulas -/

/-- The numerators of `orderA`, `orderTwistedA`: if `f i ≤ q ^ (i + c)` for `i ≥ 2`, then
`q ^ (n (n + 1) / 2) * ∏_{i = 2}^{n + 1} f i ≤ q ^ (n (n + 2) + c n)`. -/
theorem pow_tri_mul_prod_le {q : ℕ} (c : ℕ) (f : ℕ → ℕ) (hf : ∀ i, 2 ≤ i → f i ≤ q ^ (i + c))
    (n : ℕ) : q ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 2 (n + 1), f i ≤ q ^ (n * (n + 2) + c * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ n + 1 + 1)]
    have e1 : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    rw [e1, pow_add]
    have hfn := hf (n + 1 + 1) (by omega)
    calc q ^ (n * (n + 1) / 2) * q ^ (n + 1) * ((∏ i ∈ Icc 2 (n + 1), f i) * f (n + 1 + 1))
        = (q ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 2 (n + 1), f i) * (q ^ (n + 1) * f (n + 1 + 1)) := by
          ring
      _ ≤ q ^ (n * (n + 2) + c * n) * (q ^ (n + 1) * q ^ (n + 1 + 1 + c)) := by gcongr
      _ = q ^ ((n + 1) * (n + 1 + 2) + c * (n + 1)) := by
          rw [← pow_add, ← pow_add]; congr 1; ring

/-- `∏_{i = 1}^{n} (q ^ (2 i) - 1) ≤ q ^ (n (n + 1))` (the products in `orderBC`, `orderD`,
`orderTwistedD`). -/
theorem prod_Icc_one_pow_two_mul_sub_one_le (q n : ℕ) :
    ∏ i ∈ Icc 1 n, (q ^ (2 * i) - 1) ≤ q ^ (n * (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    calc (∏ i ∈ Icc 1 n, (q ^ (2 * i) - 1)) * (q ^ (2 * (n + 1)) - 1)
        ≤ q ^ (n * (n + 1)) * q ^ (2 * (n + 1)) := by gcongr; exact Nat.sub_le _ _
      _ = q ^ ((n + 1) * (n + 1 + 1)) := by rw [← pow_add]; congr 1; ring

/-! ### Exponential versus polynomial -/

/-- `n (n + 3) + 7 ≤ 5 · 2 ^ (n - 1)` for `n ≥ 4`. -/
theorem two_pow_ge_of_four_le {n : ℕ} (hn : 4 ≤ n) : n * (n + 3) + 7 ≤ 5 * 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]
    nlinarith

/-- `n (n + 3) + 5 ≤ 5 · 3 ^ (n - 1)` for `n ≥ 2`. -/
theorem three_pow_ge_of_two_le {n : ℕ} (hn : 2 ≤ n) : n * (n + 3) + 5 ≤ 5 * 3 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]
    nlinarith

/-- `4 n ^ 2 + 2 n + 7 ≤ 5 · 3 ^ (n - 1)` for `n ≥ 4`. -/
theorem three_pow_ge_sq_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    4 * n ^ 2 + 2 * n + 7 ≤ 5 * 3 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ 3 (n - 1)]
    nlinarith

/-- `2 n ^ 2 + 3 n + 9 ≤ 5 · 4 ^ (n - 2)` for `n ≥ 4`. -/
theorem four_pow_ge_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    2 * n ^ 2 + 3 * n + 9 ≤ 5 * 4 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ 4 (n - 2)]
    nlinarith

/-- `c * e + d ≤ 5 · 2 ^ e` for all `e ≥ e₀`, from the case `e₀` when `c ≤ 5 * 2 ^ e₀`. -/
theorem two_pow_ge_linear {c d e₀ : ℕ} (hbase : c * e₀ + d ≤ 5 * 2 ^ e₀)
    (hc : c ≤ 5 * 2 ^ e₀) {e : ℕ} (he : e₀ ≤ e) : c * e + d ≤ 5 * 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => exact hbase
  | succ e he ih =>
    have h1 : 2 ^ e₀ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    rw [pow_succ]
    nlinarith

/-- `c * e + d ≤ 5 · 3 ^ e` for all `e ≥ e₀`, from the case `e₀` when `c ≤ 10 * 3 ^ e₀`. -/
theorem three_pow_ge_linear {c d e₀ : ℕ} (hbase : c * e₀ + d ≤ 5 * 3 ^ e₀)
    (hc : c ≤ 10 * 3 ^ e₀) {e : ℕ} (he : e₀ ≤ e) : c * e + d ≤ 5 * 3 ^ e := by
  induction e, he using Nat.le_induction with
  | base => exact hbase
  | succ e he ih =>
    have h1 : 3 ^ e₀ ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) he
    rw [pow_succ]
    nlinarith

end ShortestVectorLIP.Degree
