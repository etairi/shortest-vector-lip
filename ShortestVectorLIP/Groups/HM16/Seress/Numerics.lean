import ShortestVectorLIP.Groups.HM16.Bounds.PalfyWolf

/-!
# The numerical side conditions of [Ser96, §2] for `p ∈ {2, 3}`

For `P = p^a` with `p ∈ {2, 3}`, `e ≥ 3`, every prime divisor of `e` dividing `P - 1`
([Ser96, Lemma 2.2(f)]), and `(P, e)` not one of the computer cases `(4, 3)`, `(3, 4)`,
`(3, 8)`:

* `seressIneq3_all`: the condition of `SeressData.exists_regular_B` ([Ser96, Lemma 2.4],
  per-coset form): `e (e² - 1) (P^{⌊e/2⌋} - 1) < P^e - 1`;
* `seressIneq5_all`: if moreover `(P, e) ≠ (3, 16)`, inequality (5) of [Ser96, Lemma 2.5]
  (ceiling form, `docs/notes/M5-WS3-handoff.md`) with `|C/B| ≤ seressX e`.

`seressX e = ∏_{q ∣ e} seressF q (v_q(e))` is the bound on `|C/B|` from `CardCBound`, with
`seressF q 1 = |Sp(2, q)| = q³ - q`, `seressF 2 2 = 72` (solvable subgroups of `Sp(4, 2)`),
`seressF 3 2 = 2304` (`Sp(4, 3)`, weakened from [Ser96, Lemma 2.10]) and otherwise the
Pálfy–Wolf bound `pwBound q (2v)` (the largest `N` with `24⁴ N¹² ≤ q^{54 v}`)
(`solvableSpBound_seressF`).

Proof of (5) ([Ser96, Lemma 2.8, Corollary 2.6], reorganized):

* if `X ≤ P^{⌈e/4⌉}` then `⌈X / P^{⌈e/4⌉}⌉ ≤ 1` and (5) reads
  `P^{⌊3e/4⌋} + (a-1) p^{⌊ae/2⌋} + 4a < P^e`, true for `P ≥ 3`, `e ≥ 3`
  (`seressIneq5_of_le`); this covers `e ≤ 15` except finitely many `(p, a)`, checked
  numerically (the cases `(16, 3)`, `(9, 4)`, `(27, 4)`, `(8, 7)`, `(9, 8)`, `(27, 8)`, `(4, 9)`;
  all other small `(p, a)` are not admissible);
* for `e ≥ 16`: `24⁴ X¹² ≤ e⁵⁴` (`seressX_bound`), and `3⁸ e⁵⁴ ≤ P^{6e}` (for `P ≥ 8`,
  `e ≥ 16`; `P = 4`, `e ≥ 27`; `P = 3`, `e ≥ 32`, by induction on `e` with
  `17⁵⁴ ≤ 729 · 16⁵⁴`) give `6X ≤ P^{2⌈e/4⌉}`, and then (5) (`seressIneq5_of_large`).
  Admissibility forces `e = 3^k ≥ 27` for `P = 4` and `e = 2^k ≥ 32` for `P = 3` (`e ≠ 16`).
-/

namespace ShortestVectorLIP.HM16

/-! ## The bound on `|C/B|` -/

/-- The bound on a solvable completely reducible subgroup of `Sp(2v, q)` used for the prime
`q ∣ e` with `v = v_q(e)`. -/
noncomputable def seressF (q v : ℕ) : ℕ :=
  if v = 1 then q ^ 3 - q
  else if q = 2 ∧ v = 2 then 72
  else if q = 3 ∧ v = 2 then 2304
  else pwBound q (2 * v)

/-- The bound on `|C/B|`: `∏_{q ∣ e} seressF q (v_q(e))`. -/
noncomputable def seressX (e : ℕ) : ℕ := ∏ q ∈ e.primeFactors, seressF q (e.factorization q)

theorem solvableSpBound_seressF (hB : SmallSpBounds) (hPW : PalfyWolf) {q v : ℕ} (hv : 1 ≤ v) :
    SolvableSpBound q (2 * v) (seressF q v) := by
  unfold seressF
  split_ifs with h1 h2 h3
  · subst h1; exact hB.sp2 q
  · obtain ⟨rfl, rfl⟩ := h2; exact hB.sp42
  · obtain ⟨rfl, rfl⟩ := h3; exact hB.sp43
  · exact solvableSpBound_pwBound (hPW.pwBelow (q ^ (2 * v) + 1)) q (2 * v) (by omega)
      (Nat.lt_succ_self _)

theorem seressF_spec {q v : ℕ} (hq : q.Prime) :
    24 ^ 4 * seressF q v ^ 12 ≤ q ^ (54 * v) := by
  unfold seressF
  split_ifs with h1 h2 h3
  · subst h1
    rcases (show q = 2 ∨ 3 ≤ q by have := hq.two_le; omega) with rfl | hq3
    · norm_num
    · calc 24 ^ 4 * (q ^ 3 - q) ^ 12 ≤ q ^ 18 * (q ^ 3) ^ 12 := by
            refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
            calc 24 ^ 4 ≤ 3 ^ 18 := by norm_num
              _ ≤ q ^ 18 := Nat.pow_le_pow_left hq3 _
        _ = q ^ (54 * 1) := by ring
  · obtain ⟨rfl, rfl⟩ := h2; norm_num
  · obtain ⟨rfl, rfl⟩ := h3; norm_num
  · have := pwBound_spec q (2 * v)
    rwa [show 27 * (2 * v) = 54 * v by ring] at this

theorem seressF_le {q v n : ℕ} (hq : q.Prime) (h : q ^ (54 * v) < 24 ^ 4 * (n + 1) ^ 12) :
    seressF q v ≤ n := by
  by_contra hlt
  push Not at hlt
  have h1 := seressF_spec (v := v) hq
  have h2 : 24 ^ 4 * (n + 1) ^ 12 ≤ 24 ^ 4 * seressF q v ^ 12 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt _)
  omega

/-- `24⁴ (seressX e)¹² ≤ e⁵⁴` for `e ≥ 2`. -/
theorem seressX_bound {e : ℕ} (he : 2 ≤ e) : 24 ^ 4 * seressX e ^ 12 ≤ e ^ 54 := by
  have hne : e.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have h1 : ∏ q ∈ e.primeFactors, (24 ^ 4 * seressF q (e.factorization q) ^ 12) ≤
      ∏ q ∈ e.primeFactors, (q ^ e.factorization q) ^ 54 := by
    refine Finset.prod_le_prod fun q hq => ?_
    have := seressF_spec (v := e.factorization q) (Nat.prime_of_mem_primeFactors hq)
    rwa [← pow_mul, mul_comm (e.factorization q) 54]
  have h2 : ∏ q ∈ e.primeFactors, (q ^ e.factorization q) ^ 54 = e ^ 54 := by
    rw [Finset.prod_pow]
    congr 1
    have := Nat.prod_factorization_pow_eq_self (n := e) (by omega)
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this
  have h3 : 24 ^ 4 * seressX e ^ 12 ≤
      ∏ q ∈ e.primeFactors, (24 ^ 4 * seressF q (e.factorization q) ^ 12) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow]
    refine Nat.mul_le_mul_right _ ?_
    calc 24 ^ 4 = (24 ^ 4) ^ 1 := (pow_one _).symm
      _ ≤ (24 ^ 4) ^ e.primeFactors.card :=
        Nat.pow_le_pow_right (by norm_num) (Finset.card_pos.mpr hne)
  exact h3.trans (h1.trans h2.le)

theorem seressX_prime_pow {q v : ℕ} (hq : q.Prime) (hv : v ≠ 0) :
    seressX (q ^ v) = seressF q v := by
  unfold seressX
  rw [Nat.primeFactors_prime_pow hv hq, Finset.prod_singleton, hq.factorization_pow,
    Finsupp.single_eq_same]

theorem seressX_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    seressX (m * n) = seressX m * seressX n := by
  unfold seressX
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun q hq => ?_
    have hqn : q ∉ n.primeFactors := Finset.disjoint_left.mp h.disjoint_primeFactors hq
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hqn
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hqn, add_zero]
  · refine Finset.prod_congr rfl fun q hq => ?_
    have hqm : q ∉ m.primeFactors := Finset.disjoint_right.mp h.disjoint_primeFactors hq
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hqm
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hqm, zero_add]

theorem seressF_one (q : ℕ) : seressF q 1 = q ^ 3 - q := by simp [seressF]

theorem seressX_prime {q : ℕ} (hq : q.Prime) : seressX q = q ^ 3 - q := by
  have := seressX_prime_pow hq one_ne_zero
  rwa [pow_one, seressF_one] at this

theorem seressX_3 : seressX 3 = 24 := by rw [seressX_prime Nat.prime_three]; norm_num
theorem seressX_4 : seressX 4 = 72 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, seressX_prime_pow Nat.prime_two two_ne_zero]
  simp [seressF]
theorem seressX_5 : seressX 5 = 120 := by rw [seressX_prime (by norm_num)]; norm_num
theorem seressX_6 : seressX 6 = 144 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, seressX_mul (by norm_num) (by norm_num) (by norm_num),
    seressX_prime Nat.prime_two, seressX_prime Nat.prime_three]
  norm_num
theorem seressX_7 : seressX 7 = 336 := by rw [seressX_prime (by norm_num)]; norm_num
theorem seressX_8 : seressX 8 ≤ 4016 := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, seressX_prime_pow Nat.prime_two (by norm_num)]
  exact seressF_le Nat.prime_two (by norm_num)
theorem seressX_9 : seressX 9 = 2304 := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, seressX_prime_pow Nat.prime_three two_ne_zero]
  simp [seressF]
theorem seressX_10 : seressX 10 = 720 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num, seressX_mul (by norm_num) (by norm_num) (by norm_num),
    seressX_prime Nat.prime_two, seressX_prime (by norm_num)]
  norm_num
theorem seressX_11 : seressX 11 = 1320 := by rw [seressX_prime (by norm_num)]; norm_num
theorem seressX_12 : seressX 12 = 1728 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    seressX_mul (by norm_num) (by norm_num) (by norm_num), seressX_prime Nat.prime_three,
    seressX_prime_pow Nat.prime_two two_ne_zero]
  simp [seressF]
theorem seressX_13 : seressX 13 = 2184 := by rw [seressX_prime (by norm_num)]; norm_num
theorem seressX_14 : seressX 14 = 2016 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num, seressX_mul (by norm_num) (by norm_num) (by norm_num),
    seressX_prime Nat.prime_two, seressX_prime (by norm_num)]
  norm_num
theorem seressX_15 : seressX 15 = 2880 := by
  rw [show (15 : ℕ) = 3 * 5 by norm_num, seressX_mul (by norm_num) (by norm_num) (by norm_num),
    seressX_prime Nat.prime_three, seressX_prime (by norm_num)]
  norm_num
theorem seressX_16 : seressX 16 ≤ 90880 := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, seressX_prime_pow Nat.prime_two (by norm_num)]
  exact seressF_le Nat.prime_two (by norm_num)

/-! ## The inequalities -/

/-- The condition of `SeressData.exists_regular_B` ([Ser96, Lemma 2.4], per-coset form). -/
def SeressIneq3 (p a e : ℕ) : Prop :=
  e * (e ^ 2 - 1) * (p ^ (a * (e / 2)) - 1) < p ^ (a * e) - 1

/-- Inequality (5) of [Ser96, Lemma 2.5] (ceiling form) with `|C/B| ≤ X`:
`⌈X / P^{⌈e/4⌉}⌉ (P^{⌊3e/4⌋} + (a - 1) p^{⌊ae/2⌋} + 4a) < P^e`, `P = p^a`. -/
def SeressIneq5 (p a e X : ℕ) : Prop :=
  (X + p ^ (a * ((e + 3) / 4)) - 1) / p ^ (a * ((e + 3) / 4)) *
    (p ^ (a * (3 * e / 4)) + (a - 1) * p ^ (a * e / 2) + 4 * a) < p ^ (a * e)

theorem seressIneq5_mono {p a e X Y : ℕ} (hXY : X ≤ Y) (h : SeressIneq5 p a e Y) :
    SeressIneq5 p a e X :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))) h

theorem seressIneq3_of {p a e : ℕ} (hP : 2 ≤ p ^ a) (he : 1 ≤ e)
    (h : e * (e ^ 2 - 1) < (p ^ a) ^ ((e + 1) / 2)) : SeressIneq3 p a e := by
  unfold SeressIneq3
  have hu : p ^ (a * (e / 2)) = (p ^ a) ^ (e / 2) := pow_mul p a (e / 2)
  have hpe : p ^ (a * e) = (p ^ a) ^ (e / 2) * (p ^ a) ^ ((e + 1) / 2) := by
    rw [← pow_add, ← pow_mul]
    congr 2
    omega
  have hu1 : 1 ≤ (p ^ a) ^ (e / 2) := Nat.one_le_pow _ _ (by omega)
  have hw2 : 2 ≤ (p ^ a) ^ ((e + 1) / 2) :=
    calc 2 ≤ p ^ a := hP
      _ = (p ^ a) ^ 1 := (pow_one _).symm
      _ ≤ (p ^ a) ^ ((e + 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [hu, hpe]
  generalize (p ^ a) ^ (e / 2) = u at hu1 ⊢
  generalize (p ^ a) ^ ((e + 1) / 2) = w at hw2 h ⊢
  generalize e * (e ^ 2 - 1) = E at h ⊢
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : (u' + 1) * (E + 1) ≤ (u' + 1) * w := Nat.mul_le_mul_left _ h
  have h2 : 1 * w ≤ (u' + 1) * w := Nat.mul_le_mul_right _ (by omega)
  have h3 : (u' + 1) * (E + 1) = E * u' + u' + E + 1 := by ring
  rcases Nat.eq_zero_or_pos E with hE | hE
  · subst hE
    rw [zero_mul]
    omega
  · omega

theorem seress_T_lt {p a e : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) (he : 3 ≤ e) (hP : 3 ≤ p ^ a) :
    p ^ (a * (3 * e / 4)) + (a - 1) * p ^ (a * e / 2) + 4 * a < p ^ (a * e) := by
  have hPe : p ^ (a * e) = p ^ (a * (3 * e / 4)) * p ^ (a * ((e + 3) / 4)) := by
    rw [← pow_add, ← mul_add]
    congr 2
    omega
  have hQf : p ^ (a * e / 2) ≤ p ^ (a * (3 * e / 4)) := by
    refine Nat.pow_le_pow_right (by omega) (Nat.div_le_of_le_mul ?_)
    calc a * e ≤ a * (2 * (3 * e / 4)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (a * (3 * e / 4)) := by ring
  have hPa : a + 1 ≤ p ^ a := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp a)
  have hP2 : (p ^ a) ^ 2 ≤ p ^ (a * (3 * e / 4)) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
  have h4a : 4 * a < (p ^ a) ^ 2 := by
    rw [sq]
    rcases le_or_gt a 2 with ha2 | ha2
    · nlinarith
    · nlinarith
  have hPc : p ^ a ≤ p ^ (a * ((e + 3) / 4)) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have h1 : (a + 1) * p ^ (a * (3 * e / 4)) ≤
      p ^ (a * (3 * e / 4)) * p ^ (a * ((e + 3) / 4)) := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (hPa.trans hPc)
  have h2 : (a - 1) * p ^ (a * e / 2) ≤ (a - 1) * p ^ (a * (3 * e / 4)) :=
    Nat.mul_le_mul_left _ hQf
  have h3 : (a + 1) * p ^ (a * (3 * e / 4)) =
      p ^ (a * (3 * e / 4)) + (a - 1) * p ^ (a * (3 * e / 4)) + p ^ (a * (3 * e / 4)) := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  omega

/-- (5) when `X ≤ P^{⌈e/4⌉}`. -/
theorem seressIneq5_of_le {p a e X : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) (he : 3 ≤ e)
    (hP : 3 ≤ p ^ a) (hX : X ≤ p ^ (a * ((e + 3) / 4))) : SeressIneq5 p a e X := by
  unfold SeressIneq5
  have hc : 1 ≤ p ^ (a * ((e + 3) / 4)) := Nat.one_le_pow _ _ (by omega)
  have hM : (X + p ^ (a * ((e + 3) / 4)) - 1) / p ^ (a * ((e + 3) / 4)) ≤ 1 := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]
    omega
  calc _ ≤ 1 * (p ^ (a * (3 * e / 4)) + (a - 1) * p ^ (a * e / 2) + 4 * a) :=
        Nat.mul_le_mul_right _ hM
    _ < p ^ (a * e) := by rw [one_mul]; exact seress_T_lt hp ha he hP

/-- (5) for `a ≥ a₀ ≥ 2`, if `X ≤ p^{a₀ ⌈e/4⌉}`. -/
theorem seressIneq5_of_ge {p a e X a₀ : ℕ} (hp : 2 ≤ p) (he : 3 ≤ e) (ha₀ : 2 ≤ a₀)
    (hX : X ≤ p ^ (a₀ * ((e + 3) / 4))) (ha : a₀ ≤ a) : SeressIneq5 p a e X := by
  refine seressIneq5_of_le hp (by omega) he ?_ (hX.trans (Nat.pow_le_pow_right (by omega)
    (Nat.mul_le_mul_right _ ha)))
  calc 3 ≤ 2 ^ 2 := by norm_num
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
    _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) (by omega)

/-- (5) when `6 ≤ P^{⌈e/4⌉}` and `6 X ≤ P^{2⌈e/4⌉}`, for `e ≥ 6`. -/
theorem seressIneq5_of_large {p a e X : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) (he : 6 ≤ e)
    (hc : 6 ≤ p ^ (a * ((e + 3) / 4)))
    (hX : 6 * X ≤ p ^ (a * ((e + 3) / 4)) * p ^ (a * ((e + 3) / 4))) :
    SeressIneq5 p a e X := by
  unfold SeressIneq5
  have hPe : p ^ (a * e) = p ^ (a * (3 * e / 4)) * p ^ (a * ((e + 3) / 4)) := by
    rw [← pow_add, ← mul_add]
    congr 2
    omega
  have hT : p ^ (a * (3 * e / 4)) + (a - 1) * p ^ (a * e / 2) + 4 * a ≤
      3 * p ^ (a * (3 * e / 4)) := by
    have hPa : a + 1 ≤ p ^ a := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp a)
    have hexp : a * e / 2 + a ≤ a * (3 * e / 4) := by
      have h1 : a * (e + 2) ≤ a * (2 * (3 * e / 4)) := Nat.mul_le_mul_left _ (by omega)
      have h2 : a * (e + 2) = a * e + 2 * a := by ring
      have h3 : a * (2 * (3 * e / 4)) = 2 * (a * (3 * e / 4)) := by ring
      omega
    have h1 : (a - 1) * p ^ (a * e / 2) ≤ p ^ (a * (3 * e / 4)) :=
      calc (a - 1) * p ^ (a * e / 2) ≤ p ^ a * p ^ (a * e / 2) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = p ^ (a * e / 2 + a) := by rw [← pow_add, add_comm]
        _ ≤ p ^ (a * (3 * e / 4)) := Nat.pow_le_pow_right (by omega) hexp
    have h2 : 4 * a ≤ p ^ (a * (3 * e / 4)) :=
      calc 4 * a ≤ a * (3 * e / 4) := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 ^ (a * (3 * e / 4)) := Nat.lt_two_pow_self.le
        _ ≤ p ^ (a * (3 * e / 4)) := Nat.pow_le_pow_left hp _
    omega
  generalize hM : (X + p ^ (a * ((e + 3) / 4)) - 1) / p ^ (a * ((e + 3) / 4)) = M
  have hMc : M * p ^ (a * ((e + 3) / 4)) ≤ X + p ^ (a * ((e + 3) / 4)) - 1 := by
    rw [← hM]; exact Nat.div_mul_le_self _ _
  rw [hPe]
  generalize p ^ (a * ((e + 3) / 4)) = Pc at hc hX hMc ⊢
  have h3M : 3 * M < Pc := by
    by_contra h
    push Not at h
    have h1 : Pc * Pc ≤ 3 * M * Pc := Nat.mul_le_mul_right _ h
    have h2 : 3 * M * Pc = 3 * (M * Pc) := by ring
    have h3 : 6 * Pc ≤ Pc * Pc := Nat.mul_le_mul_right _ hc
    omega
  have hPf : 0 < p ^ (a * (3 * e / 4)) := Nat.pow_pos (by omega)
  calc M * (p ^ (a * (3 * e / 4)) + (a - 1) * p ^ (a * e / 2) + 4 * a)
      ≤ M * (3 * p ^ (a * (3 * e / 4))) := Nat.mul_le_mul_left _ hT
    _ = 3 * M * p ^ (a * (3 * e / 4)) := by ring
    _ < Pc * p ^ (a * (3 * e / 4)) := Nat.mul_lt_mul_of_pos_right h3M hPf
    _ = p ^ (a * (3 * e / 4)) * Pc := mul_comm _ _

/-- `6 X ≤ P^{2⌈e/4⌉}` from `24⁴ X¹² ≤ e⁵⁴` and `3⁸ e⁵⁴ ≤ P^{6e}`. -/
theorem seress_six_mul_le {p a e X : ℕ} (hp : 1 ≤ p) (hX : 24 ^ 4 * X ^ 12 ≤ e ^ 54)
    (hPe : 3 ^ 8 * e ^ 54 ≤ (p ^ a) ^ (6 * e)) :
    6 * X ≤ p ^ (a * ((e + 3) / 4)) * p ^ (a * ((e + 3) / 4)) := by
  have h2 : 24 ^ 4 * (6 * X) ^ 12 ≤ 24 ^ 4 * (p ^ a) ^ (6 * e) :=
    calc 24 ^ 4 * (6 * X) ^ 12 = 6 ^ 12 * (24 ^ 4 * X ^ 12) := by ring
      _ ≤ 6 ^ 12 * e ^ 54 := Nat.mul_le_mul_left _ hX
      _ = 24 ^ 4 * (3 ^ 8 * e ^ 54) := by ring
      _ ≤ 24 ^ 4 * (p ^ a) ^ (6 * e) := Nat.mul_le_mul_left _ hPe
  have h3 : (p ^ a) ^ (6 * e) ≤
      (p ^ (a * ((e + 3) / 4)) * p ^ (a * ((e + 3) / 4))) ^ 12 := by
    rw [← pow_mul, ← pow_add, ← pow_mul]
    refine Nat.pow_le_pow_right hp ?_
    calc a * (6 * e) ≤ a * (24 * ((e + 3) / 4)) := Nat.mul_le_mul_left _ (by omega)
      _ = (a * ((e + 3) / 4) + a * ((e + 3) / 4)) * 12 := by ring
  have h1 := (Nat.le_of_mul_le_mul_left h2 (by norm_num)).trans h3
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h1

theorem seress_exp_step {n : ℕ} (hn : 16 ≤ n) : (n + 1) ^ 54 ≤ 729 * n ^ 54 := by
  have h1 : (16 * (n + 1)) ^ 54 ≤ (17 * n) ^ 54 := Nat.pow_le_pow_left (by omega) _
  have h2 : (17 : ℕ) ^ 54 ≤ 729 * 16 ^ 54 := by norm_num
  have h3 : 16 ^ 54 * (n + 1) ^ 54 ≤ 16 ^ 54 * (729 * n ^ 54) :=
    calc 16 ^ 54 * (n + 1) ^ 54 = (16 * (n + 1)) ^ 54 := by rw [mul_pow]
      _ ≤ (17 * n) ^ 54 := h1
      _ = 17 ^ 54 * n ^ 54 := by rw [mul_pow]
      _ ≤ 729 * 16 ^ 54 * n ^ 54 := Nat.mul_le_mul_right _ h2
      _ = 16 ^ 54 * (729 * n ^ 54) := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- `3⁸ e⁵⁴ ≤ b^{6e}` for `e ≥ e₀ ≥ 16` from the case `e₀` (`b ≥ 3`). -/
theorem seress_exp_le {b e₀ e : ℕ} (hb : 3 ≤ b) (he₀ : 16 ≤ e₀)
    (hbase : 3 ^ 8 * e₀ ^ 54 ≤ b ^ (6 * e₀)) (he : e₀ ≤ e) : 3 ^ 8 * e ^ 54 ≤ b ^ (6 * e) := by
  induction e, he using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    have hb6 : 729 ≤ b ^ 6 :=
      calc 729 = 3 ^ 6 := by norm_num
        _ ≤ b ^ 6 := Nat.pow_le_pow_left hb 6
    calc 3 ^ 8 * (n + 1) ^ 54 ≤ 3 ^ 8 * (729 * n ^ 54) :=
          Nat.mul_le_mul_left _ (seress_exp_step (by omega))
      _ = 729 * (3 ^ 8 * n ^ 54) := by ring
      _ ≤ b ^ 6 * b ^ (6 * n) := Nat.mul_le_mul hb6 ih
      _ = b ^ (6 * (n + 1)) := by rw [← pow_add]; ring_nf

/-- `8 k³ ≤ b^k` for `k ≥ k₀`, by induction. -/
theorem seress_cube_le {b k₀ k : ℕ} (hbase : 8 * k₀ ^ 3 ≤ b ^ k₀)
    (hstep : ∀ n, k₀ ≤ n → (n + 1) ^ 3 ≤ b * n ^ 3) (hk : k₀ ≤ k) : 8 * k ^ 3 ≤ b ^ k := by
  induction k, hk using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    calc 8 * (n + 1) ^ 3 ≤ 8 * (b * n ^ 3) := Nat.mul_le_mul_left _ (hstep n hn)
      _ = b * (8 * n ^ 3) := by ring
      _ ≤ b * b ^ n := Nat.mul_le_mul_left _ ih
      _ = b ^ (n + 1) := by ring

theorem seress_cube_lt {e k : ℕ} (he : 1 ≤ e) (hk : e ≤ 2 * k) : e * (e ^ 2 - 1) < 8 * k ^ 3 := by
  have h1 : e * (e ^ 2 - 1) = e ^ 3 - e := by rw [Nat.mul_sub_one, ← pow_succ']
  have h2 : 1 ≤ e ^ 3 := Nat.one_le_pow _ _ he
  have h3 : e ^ 3 ≤ 8 * k ^ 3 :=
    calc e ^ 3 ≤ (2 * k) ^ 3 := Nat.pow_le_pow_left hk 3
      _ = 8 * k ^ 3 := by ring
  omega

/-! ## Admissible `(p^a, e)` -/

theorem seress_eq_pow_of_adm {e q : ℕ} (he : e ≠ 0) (hq : q.Prime)
    (h : ∀ r, r.Prime → r ∣ e → r ∣ q) : ∃ k, e = q ^ k :=
  ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd he fun hd hde =>
    (Nat.prime_dvd_prime_iff_eq hd hq).mp (h _ hd hde)⟩

theorem seress_pa_cases {p a : ℕ} (hp : p = 2 ∨ p = 3) (ha : 1 ≤ a) :
    (p = 2 ∧ a = 1) ∨ (p = 3 ∧ a = 1) ∨ (p = 2 ∧ a = 2) ∨ 8 ≤ p ^ a := by
  rcases hp with rfl | rfl
  · rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | ha3
    · left; exact ⟨rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl⟩
    · right; right; right
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha3
  · rcases (show a = 1 ∨ 2 ≤ a by omega) with rfl | ha2
    · right; left; exact ⟨rfl, rfl⟩
    · right; right; right
      calc 8 ≤ 3 ^ 2 := by norm_num
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha2

/-- For `P = 3`, the admissible `e ≥ 3` outside the computer cases are powers of `2`, at least
`16`. -/
theorem seress_adm_three {e : ℕ} (he : 3 ≤ e) (hadm : ∀ q, q.Prime → q ∣ e → q ∣ 3 ^ 1 - 1)
    (hgap : ¬ ((3 ^ 1 = 4 ∧ e = 3) ∨ (3 ^ 1 = 3 ∧ e = 4) ∨ (3 ^ 1 = 3 ∧ e = 8))) :
    ∃ j, 4 ≤ j ∧ e = 2 ^ j := by
  obtain ⟨j, rfl⟩ := seress_eq_pow_of_adm (e := e) (by omega) Nat.prime_two fun r hr hre => by
    simpa using hadm r hr hre
  refine ⟨j, ?_, rfl⟩
  by_contra hj
  push Not at hj
  interval_cases j
  · norm_num at he
  · norm_num at he
  · norm_num at hgap
  · norm_num at hgap

/-- For `P = 4`, the admissible `e ≥ 3` outside the computer cases are powers of `3`, at least
`9`. -/
theorem seress_adm_four {e : ℕ} (he : 3 ≤ e) (hadm : ∀ q, q.Prime → q ∣ e → q ∣ 2 ^ 2 - 1)
    (hgap : ¬ ((2 ^ 2 = 4 ∧ e = 3) ∨ (2 ^ 2 = 3 ∧ e = 4) ∨ (2 ^ 2 = 3 ∧ e = 8))) :
    ∃ j, 2 ≤ j ∧ e = 3 ^ j := by
  obtain ⟨j, rfl⟩ := seress_eq_pow_of_adm (e := e) (by omega) Nat.prime_three fun r hr hre => by
    simpa using hadm r hr hre
  refine ⟨j, ?_, rfl⟩
  by_contra hj
  push Not at hj
  interval_cases j
  · norm_num at he
  · norm_num at hgap

/-- For `P = 2` no `e ≥ 2` is admissible. -/
theorem seress_adm_two {e : ℕ} (he : 2 ≤ e) (hadm : ∀ q, q.Prime → q ∣ e → q ∣ 2 ^ 1 - 1) :
    False := by
  obtain ⟨q, hq, hqe⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  have h := hadm q hq hqe
  norm_num at h
  exact Nat.not_prime_one (h ▸ hq)

/-- **The condition of [Ser96, Lemma 2.4]** for all admissible `(p^a, e)`, `p ∈ {2, 3}`,
`e ≥ 3`, outside the computer cases. -/
theorem seressIneq3_all {p a e : ℕ} (hp : p = 2 ∨ p = 3) (ha : 1 ≤ a) (he : 3 ≤ e)
    (hadm : ∀ q, q.Prime → q ∣ e → q ∣ p ^ a - 1)
    (hgap : ¬ ((p ^ a = 4 ∧ e = 3) ∨ (p ^ a = 3 ∧ e = 4) ∨ (p ^ a = 3 ∧ e = 8))) :
    SeressIneq3 p a e := by
  have hP2 : 2 ≤ p ^ a :=
    calc 2 ≤ p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  refine seressIneq3_of hP2 (by omega) ?_
  have hek : e ≤ 2 * ((e + 1) / 2) := by omega
  rcases seress_pa_cases hp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h8
  · exact (seress_adm_two (by omega) hadm).elim
  · obtain ⟨j, hj, hej⟩ := seress_adm_three he hadm hgap
    have h16 : 16 ≤ e :=
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
        _ = e := hej.symm
    calc e * (e ^ 2 - 1) < 8 * ((e + 1) / 2) ^ 3 := seress_cube_lt (by omega) hek
      _ ≤ 3 ^ ((e + 1) / 2) := seress_cube_le (k₀ := 8) (by norm_num)
          (fun n hn => by
            nlinarith [Nat.mul_le_mul_right (n ^ 2) hn, Nat.mul_le_mul_right n hn]) (by omega)
      _ = (3 ^ 1) ^ ((e + 1) / 2) := by rw [pow_one]
  · obtain ⟨j, hj, hej⟩ := seress_adm_four he hadm hgap
    have h9 : 9 ≤ e :=
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
        _ = e := hej.symm
    calc e * (e ^ 2 - 1) < 8 * ((e + 1) / 2) ^ 3 := seress_cube_lt (by omega) hek
      _ ≤ 4 ^ ((e + 1) / 2) := seress_cube_le (k₀ := 5) (by norm_num)
          (fun n hn => by
            nlinarith [Nat.mul_le_mul_right (n ^ 2) hn, Nat.mul_le_mul_right n hn]) (by omega)
      _ = (2 ^ 2) ^ ((e + 1) / 2) := by norm_num
  · calc e * (e ^ 2 - 1) < 8 * ((e + 1) / 2) ^ 3 := seress_cube_lt (by omega) hek
      _ ≤ 8 ^ ((e + 1) / 2) := seress_cube_le (k₀ := 2) (by norm_num)
          (fun n hn => by
            nlinarith [Nat.mul_le_mul_right (n ^ 2) hn, Nat.mul_le_mul_right n hn]) (by omega)
      _ ≤ (p ^ a) ^ ((e + 1) / 2) := Nat.pow_le_pow_left h8 _

/-- (5) for `3 ≤ e ≤ 15` ([Ser96, Lemma 2.8]): `X ≤ P^{⌈e/4⌉}` except for finitely many
`(p, a)`, which are checked numerically (or are not admissible, or are computer cases). -/
theorem seressIneq5_small {p a e : ℕ} (hp : p = 2 ∨ p = 3) (ha : 1 ≤ a) (he : 3 ≤ e)
    (he15 : e ≤ 15) (hadm : ∀ q, q.Prime → q ∣ e → q ∣ p ^ a - 1)
    (hgap : ¬ ((p ^ a = 4 ∧ e = 3) ∨ (p ^ a = 3 ∧ e = 4) ∨ (p ^ a = 3 ∧ e = 8))) :
    SeressIneq5 p a e (seressX e) := by
  interval_cases e
  · -- e = 3
    have hq1 := hadm 3 (by norm_num) (by norm_num)
    rw [seressX_3]
    rcases hp with rfl | rfl
    · rcases Nat.lt_or_ge a 5 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 5) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
    · rcases Nat.lt_or_ge a 3 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 3) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
  · -- e = 4
    have hq1 := hadm 2 (by norm_num) (by norm_num)
    rw [seressX_4]
    rcases hp with rfl | rfl
    · rcases Nat.lt_or_ge a 7 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 7) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
    · rcases Nat.lt_or_ge a 4 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 4) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
  · -- e = 5
    have hq1 := hadm 5 (by norm_num) (by norm_num)
    rw [seressX_5]
    rcases hp with rfl | rfl
    · rcases Nat.lt_or_ge a 4 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 4) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
    · rcases Nat.lt_or_ge a 3 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 3) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
  · -- e = 6
    have hq1 := hadm 2 (by norm_num) (by norm_num)
    have hq2 := hadm 3 (by norm_num) (by norm_num)
    rw [seressX_6]
    rcases hp with rfl | rfl
    · rcases Nat.lt_or_ge a 4 with h | h
      · revert hq1 hq2 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 4) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
    · rcases Nat.lt_or_ge a 3 with h | h
      · revert hq1 hq2 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 3) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
  · -- e = 7
    have hq1 := hadm 7 (by norm_num) (by norm_num)
    rw [seressX_7]
    rcases hp with rfl | rfl
    · rcases Nat.lt_or_ge a 5 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 5) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
    · rcases Nat.lt_or_ge a 3 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 3) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
  · -- e = 8
    have hq1 := hadm 2 (by norm_num) (by norm_num)
    refine seressIneq5_mono seressX_8 ?_
    rcases hp with rfl | rfl
    · rcases Nat.lt_or_ge a 6 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 6) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
    · rcases Nat.lt_or_ge a 4 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 4) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
  · -- e = 9
    have hq1 := hadm 3 (by norm_num) (by norm_num)
    rw [seressX_9]
    rcases hp with rfl | rfl
    · rcases Nat.lt_or_ge a 4 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 4) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
    · rcases Nat.lt_or_ge a 3 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 3) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
  · -- e = 10
    have hq1 := hadm 2 (by norm_num) (by norm_num)
    have hq2 := hadm 5 (by norm_num) (by norm_num)
    rw [seressX_10]
    rcases hp with rfl | rfl
    · rcases Nat.lt_or_ge a 4 with h | h
      · revert hq1 hq2 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 4) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
    · rcases Nat.lt_or_ge a 2 with h | h
      · revert hq1 hq2 hgap
        interval_cases a
        norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 2) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
  · -- e = 11
    have hq1 := hadm 11 (by norm_num) (by norm_num)
    rw [seressX_11]
    rcases hp with rfl | rfl
    · rcases Nat.lt_or_ge a 4 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 4) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
    · rcases Nat.lt_or_ge a 3 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 3) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
  · -- e = 12
    have hq1 := hadm 2 (by norm_num) (by norm_num)
    have hq2 := hadm 3 (by norm_num) (by norm_num)
    rw [seressX_12]
    rcases hp with rfl | rfl
    · rcases Nat.lt_or_ge a 4 with h | h
      · revert hq1 hq2 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 4) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
    · rcases Nat.lt_or_ge a 3 with h | h
      · revert hq1 hq2 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 3) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
  · -- e = 13
    have hq1 := hadm 13 (by norm_num) (by norm_num)
    rw [seressX_13]
    rcases hp with rfl | rfl
    · rcases Nat.lt_or_ge a 3 with h | h
      · revert hq1 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 3) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
    · rcases Nat.lt_or_ge a 2 with h | h
      · revert hq1 hgap
        interval_cases a
        norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 2) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
  · -- e = 14
    have hq1 := hadm 2 (by norm_num) (by norm_num)
    have hq2 := hadm 7 (by norm_num) (by norm_num)
    rw [seressX_14]
    rcases hp with rfl | rfl
    · rcases Nat.lt_or_ge a 3 with h | h
      · revert hq1 hq2 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 3) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
    · rcases Nat.lt_or_ge a 2 with h | h
      · revert hq1 hq2 hgap
        interval_cases a
        norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 2) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
  · -- e = 15
    have hq1 := hadm 3 (by norm_num) (by norm_num)
    have hq2 := hadm 5 (by norm_num) (by norm_num)
    rw [seressX_15]
    rcases hp with rfl | rfl
    · rcases Nat.lt_or_ge a 3 with h | h
      · revert hq1 hq2 hgap
        interval_cases a <;> norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 3) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h
    · rcases Nat.lt_or_ge a 2 with h | h
      · revert hq1 hq2 hgap
        interval_cases a
        norm_num [SeressIneq5]
      · exact seressIneq5_of_ge (a₀ := 2) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) h

/-- **(5) for all admissible `(p^a, e)`**, `p ∈ {2, 3}`, `e ≥ 3`, outside the computer cases
and `(3, 16)`, with `|C/B| ≤ seressX e` ([Ser96, Lemma 2.8, Corollary 2.6]). -/
theorem seressIneq5_all {p a e : ℕ} (hp : p = 2 ∨ p = 3) (ha : 1 ≤ a) (he : 3 ≤ e)
    (hadm : ∀ q, q.Prime → q ∣ e → q ∣ p ^ a - 1)
    (hgap : ¬ ((p ^ a = 4 ∧ e = 3) ∨ (p ^ a = 3 ∧ e = 4) ∨ (p ^ a = 3 ∧ e = 8)))
    (h316 : ¬ (p ^ a = 3 ∧ e = 16)) : SeressIneq5 p a e (seressX e) := by
  rcases le_or_gt e 15 with he15 | he16
  · exact seressIneq5_small hp ha he he15 hadm hgap
  have hexp : 3 ^ 8 * e ^ 54 ≤ (p ^ a) ^ (6 * e) := by
    rcases seress_pa_cases hp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h8
    · exact (seress_adm_two (by omega) hadm).elim
    · obtain ⟨j, hj, hej⟩ := seress_adm_three he hadm hgap
      have hj5 : 5 ≤ j := by
        by_contra h
        have h4 : j = 4 := by omega
        subst h4
        exact h316 ⟨by norm_num, by rw [hej]; norm_num⟩
      have h32 : 32 ≤ e :=
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj5
          _ = e := hej.symm
      rw [pow_one]
      exact seress_exp_le (by norm_num) (by norm_num) (by norm_num) h32
    · obtain ⟨j, hj, hej⟩ := seress_adm_four he hadm hgap
      have hj3 : 3 ≤ j := by
        by_contra h
        have h2 : j = 2 := by omega
        subst h2
        omega
      have h27 : 27 ≤ e :=
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj3
          _ = e := hej.symm
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
      exact seress_exp_le (by norm_num) (by norm_num) (by norm_num) h27
    · exact (seress_exp_le (b := 8) (e₀ := 16) (by norm_num) le_rfl (by norm_num)
        (by omega)).trans (Nat.pow_le_pow_left h8 _)
  have hp2 : 2 ≤ p := by omega
  refine seressIneq5_of_large hp2 ha (by omega) ?_
    (seress_six_mul_le (by omega) (seressX_bound (by omega)) hexp)
  have hc : 4 ≤ a * ((e + 3) / 4) := by
    have := Nat.mul_le_mul ha (show 4 ≤ (e + 3) / 4 by omega)
    omega
  calc 6 ≤ 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (a * ((e + 3) / 4)) := Nat.pow_le_pow_right (by norm_num) hc
    _ ≤ p ^ (a * ((e + 3) / 4)) := Nat.pow_le_pow_left hp2 _

end ShortestVectorLIP.HM16
