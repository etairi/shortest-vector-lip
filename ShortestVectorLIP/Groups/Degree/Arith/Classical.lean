import ShortestVectorLIP.Groups.Degree.Arith.Formulas

/-!
# `|Aut X| ≤ 60 ^ (B - 1)` for the classical groups (M10 data plan, work package D4)

For the families `A`, `twistedA`, `B`, `C`, `D`, `twistedD` of TauCeti's Lie-type index, with the
library's order formula (`ordA`, … = `CFSG.Open.orderA`, …), the library's `|Out|` bound
(`outA`, … = the cases of `tmLieOut`) and the degree bound `B` of the data plan
(`degA`, …; `docs/notes/M10-data-plan.md`, §4), we prove

  `ordX n q * outX … ≤ 60 ^ (degX n q - 1)`

for every valid parameter (`q = p ^ e`, `p` prime, `e > 0`, and the conditions of TauCeti's
`LieTypeIndex.Valid`, written out), with exactly two exceptions:

* `B 3 2` (`Sp₆(2)`: `1451520 > 60 ^ 3`, bound `B = 4`, needed `5`);
* `twistedD 4 2` (`Ω⁻₈(2)`: `394813440 > 60 ^ 3`, bound `B = 4`, needed `6`).

The iff-forms `ordBC_mul_outB_le_iff`, `ordTwistedD_mul_outTwistedD_le_iff` show that these
exceptions are exact. The other families have no exception.

**Method.** The gcds cancel (`ordA_mul_outA_le_pow_mul`, …), the numerator is at most `q ^ dim`
(at most `q ^ (dim + n)` for `twistedA`, `q ^ (dim + 1)` for `twistedD`), and `e ≤ q`; this gives
`ordX * outX ≤ q ^ a`. Then `q ^ a ≤ 60 ^ b` by `a (q - 1) ≤ 5 b` (`pow_le_sixty_pow_of_mul_le`)
and its geometric-sum forms, which reduce to exponential-versus-quadratic inequalities in the
rank (`two_pow_ge_of_four_le`, …). Small cases are evaluated by `decide`: `U₄(2)`, `O₇(3)`,
`PSp₆(3)`, `PSp₄(5)`, `Ω⁻₈(3)`, `Ω⁻₈(4)`, `Ω⁻₈(5)`, `L₂(7)`, `L₂(8)`. `L₂(q)` and `PSp₄(q)`
(`q` odd) are handled by induction on `q`.

## References

* `docs/notes/M10-data-plan.md`, §4 (families, bounds and exceptions), §7, §8 (D4).
* `docs/notes/CF-arith-handoff.md` (correspondence with the library definitions).
-/

namespace ShortestVectorLIP.Degree

open Finset

/-! ### Helpers -/

/-- `q ^ a ≤ 60 ^ (q ^ 2 - 1)` as soon as `a ≤ 5 (q + 1)`. -/
theorem pow_le_sixty_pow_sq_sub_one {q a : ℕ} (h : a ≤ 5 * (q + 1)) :
    q ^ a ≤ 60 ^ (q ^ 2 - 1) := by
  apply pow_le_sixty_pow_of_mul_le
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simp
  have e1 : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring_nf; omega
  rw [e1, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

/-- A prime power is not `6`. -/
theorem prime_pow_ne_six {p e : ℕ} (hp : p.Prime) (he : 0 < e) : p ^ e ≠ 6 := by
  intro h
  have h6 : IsPrimePow 6 := h ▸ hp.isPrimePow.pow he.ne'
  exact absurd h6 (by decide)

/-- `(2 t + 2) ^ 4 ≤ 60 ^ (t - 1)` for `t ≥ 4`. -/
theorem two_mul_add_two_pow_four_le {t : ℕ} (ht : 4 ≤ t) : (2 * t + 2) ^ 4 ≤ 60 ^ (t - 1) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h1 : (2 * (t + 1) + 2) ^ 4 ≤ 16 * (2 * t + 2) ^ 4 :=
      calc (2 * (t + 1) + 2) ^ 4 ≤ (2 * (2 * t + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        _ = 16 * (2 * t + 2) ^ 4 := by ring
    calc (2 * (t + 1) + 2) ^ 4 ≤ 60 * (2 * t + 2) ^ 4 := by omega
      _ ≤ 60 * 60 ^ (t - 1) := Nat.mul_le_mul_left 60 ih
      _ = 60 ^ (t + 1 - 1) := by rw [show t + 1 - 1 = (t - 1) + 1 by omega, pow_succ, mul_comm]

/-- `q ^ 11 ≤ 60 ^ (q - 1)` for `q ≥ 6`. -/
theorem pow_eleven_le_sixty_pow {q : ℕ} (hq : 6 ≤ q) : q ^ 11 ≤ 60 ^ (q - 1) :=
  pow_le_sixty_pow_sub_of_step (by norm_num)
    (fun q hq => succ_pow_le_sixty_mul_pow (c := 6) (d := 7) (by norm_num) (by omega)
      (by norm_num)) (by norm_num) q hq

/-! ### Type `A` -/

/-- **`L₂(q) = A 1 q`**, `q ≥ 7`, `q ≠ 9`: `ordA 1 q * outA 1 q e ≤ 60 ^ (degA 1 q - 1)`, where
`degA 1 q = (q - 1) / gcd(2, q - 1)`. -/
theorem ordA_one_mul_outA_le {q p e : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e)
    (hq7 : 7 ≤ q) (hq9 : q ≠ 9) : ordA 1 q * outA 1 q e ≤ 60 ^ (degA 1 q - 1) := by
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  rcases (show q = 7 ∨ q = 8 ∨ 10 ≤ q by omega) with h | h | h
  · obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime (by norm_num) (hq.symm.trans h)
    subst h; decide
  · obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime_pow hp Nat.prime_two (by norm_num)
      (show p ^ e = 2 ^ 3 by rw [← hq, h]; norm_num)
    subst h; decide
  · have h1 : ordA 1 q * outA 1 q e ≤ q ^ 4 := by
      refine (ordA_mul_outA_le_pow_mul 1 q e).trans ?_
      calc q ^ (1 * (1 + 2)) * (e * (if 1 = 1 then 1 else 2)) = q ^ 3 * e := by simp
        _ ≤ q ^ 3 * q := Nat.mul_le_mul_left _ heq
        _ = q ^ 4 := by ring
    refine h1.trans ?_
    unfold degA
    rw [ite_eq_left rfl]
    have hg : Nat.gcd 2 (q - 1) ≤ 2 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 2 _)
    have hB : (q - 1) / 2 ≤ (q - 1) / Nat.gcd 2 (q - 1) :=
      Nat.div_le_div_left hg (Nat.gcd_pos_of_pos_left _ (by norm_num))
    calc q ^ 4 ≤ (2 * ((q - 1) / 2) + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ 60 ^ ((q - 1) / 2 - 1) := two_mul_add_two_pow_four_le (by omega)
      _ ≤ 60 ^ ((q - 1) / Nat.gcd 2 (q - 1) - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Type `A n q`, `n ≥ 2`** (`PSL_{n+1}(q)`), outside the duplicates `A 2 2`, `A 3 2`:
`ordA n q * outA n q e ≤ 60 ^ (q ^ (n - 1) (q - 1) - 1)`. -/
theorem ordA_mul_outA_le_of_two_le {n q p e : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e)
    (hn : 2 ≤ n) (h22 : ¬(n = 2 ∧ q = 2)) (h32 : ¬(n = 3 ∧ q = 2)) :
    ordA n q * outA n q e ≤ 60 ^ (degA n q - 1) := by
  have hq2 : 2 ≤ q := by rw [hq]; exact two_le_prime_pow hp he
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  have hn1 : n ≠ 1 := by omega
  unfold degA
  rw [ite_eq_right hn1]
  have h1 : ordA n q * outA n q e ≤ q ^ (n * (n + 2) + 2) := by
    refine (ordA_mul_outA_le_pow_mul n q e).trans ?_
    rw [ite_eq_right hn1]
    exact mul_le_pow_add le_rfl (by rw [sq]; exact Nat.mul_le_mul heq hq2)
  refine h1.trans (pow_le_sixty_pow_of_mul_le ?_)
  have hmono : n * (n + 2) ≤ n * (n + 3) := Nat.mul_le_mul_left n (by omega)
  rcases Nat.lt_or_ge q 3 with hq3 | hq3
  · obtain rfl : q = 2 := by omega
    have hX := two_pow_ge_of_four_le (show 4 ≤ n by omega)
    norm_num
    omega
  · have hX := three_pow_ge_of_two_le hn
    have hQ : 3 ^ (n - 1) ≤ q ^ (n - 1) := Nat.pow_le_pow_left hq3 _
    have hs : 2 ≤ q - 1 := by omega
    have key : (n * (n + 2) + 2) * (q - 1) + 5 ≤ 5 * (q ^ (n - 1) * (q - 1)) := by
      have h6 := Nat.mul_le_mul_right (q - 1) (show n * (n + 2) + 5 ≤ 5 * q ^ (n - 1) by omega)
      nlinarith
    have hpos : 1 ≤ q ^ (n - 1) * (q - 1) :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
    omega

/-- **Type `A n q`** for every valid index (the hypotheses are TauCeti's
`(LieTypeIndex.A n q).Valid`, written out with `q.card = q`): no exception. -/
theorem ordA_mul_outA_le {n q p e : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e)
    (hn : 1 ≤ n) (hn1 : n = 1 → 4 ≤ q)
    (hdup : ¬((n = 1 ∧ (q = 4 ∨ q = 5 ∨ q = 9)) ∨ (n = 2 ∧ q = 2) ∨ (n = 3 ∧ q = 2))) :
    ordA n q * outA n q e ≤ 60 ^ (degA n q - 1) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have h4 := hn1 rfl
    have h6 : q ≠ 6 := hq ▸ prime_pow_ne_six hp he
    exact ordA_one_mul_outA_le hp he hq (by omega) (by omega)
  · exact ordA_mul_outA_le_of_two_le hp he hq h (by tauto) (by tauto)

/-! ### Type `twistedA` -/

/-- **Type `twistedA n q`** (`PSU_{n+1}(q)`) for every valid index (`n ≥ 2`, `q ≥ 3` if
`n = 2`): `ordTwistedA n q * outTwistedA n q e ≤ 60 ^ (q ^ (n - 1) (q - 1) - 1)`. No exception;
`U₄(2)` is evaluated. -/
theorem ordTwistedA_mul_outTwistedA_le {n q p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hq : q = p ^ e) (hn : 2 ≤ n) (hn2 : n = 2 → 3 ≤ q) :
    ordTwistedA n q * outTwistedA n q e ≤ 60 ^ (degTwistedA n q - 1) := by
  have hq2 : 2 ≤ q := by rw [hq]; exact two_le_prime_pow hp he
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  by_cases hb : n = 3 ∧ q = 2
  · obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime Nat.prime_two hq.symm
    decide
  unfold degTwistedA
  have h1 : ordTwistedA n q * outTwistedA n q e ≤ q ^ (n * (n + 3) + 2) := by
    refine (ordTwistedA_mul_outTwistedA_le_pow_mul hq2 n e).trans ?_
    rw [show n * (n + 3) + 2 = (n * (n + 2) + n) + 2 by ring]
    exact mul_le_pow_add le_rfl (by rw [sq]; exact Nat.mul_le_mul hq2 heq)
  refine h1.trans (pow_le_sixty_pow_of_mul_le ?_)
  rcases Nat.lt_or_ge q 3 with hq3 | hq3
  · obtain rfl : q = 2 := by omega
    have hX := two_pow_ge_of_four_le (show 4 ≤ n by omega)
    norm_num
    omega
  · have hX := three_pow_ge_of_two_le hn
    have hQ : 3 ^ (n - 1) ≤ q ^ (n - 1) := Nat.pow_le_pow_left hq3 _
    have hs : 2 ≤ q - 1 := by omega
    have key : (n * (n + 3) + 2) * (q - 1) + 5 ≤ 5 * (q ^ (n - 1) * (q - 1)) := by
      have h6 := Nat.mul_le_mul_right (q - 1) (show n * (n + 3) + 5 ≤ 5 * q ^ (n - 1) by omega)
      nlinarith
    have hpos : 1 ≤ q ^ (n - 1) * (q - 1) :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
    omega

/-! ### Type `B` -/

/-- **`B 2 q = PSp₄(q)`**, `q ≥ 4`: `ordBC 2 q * outB 2 q p e ≤ 60 ^ (degB 2 q p e - 1)`, where
`degB 2 q p e` is `3 e + 1` for `p = 2` and `q` for odd `p`. -/
theorem ordBC_two_mul_outB_le {q p e : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e)
    (hq4 : 4 ≤ q) : ordBC 2 q * outB 2 q p e ≤ 60 ^ (degB 2 q p e - 1) := by
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  have h0 := ordBC_mul_outB_le_pow_mul 2 q p e
  unfold degB
  rw [ite_eq_left rfl]
  by_cases hp2 : p = 2
  · subst hp2
    rw [ite_eq_left rfl]
    rw [ite_eq_left ⟨rfl, rfl⟩] at h0
    have he2 : e * 2 ≤ 2 ^ (5 * e) :=
      calc e * 2 ≤ 2 ^ e * 2 := Nat.mul_le_mul_right 2 Nat.lt_two_pow_self.le
        _ = 2 ^ (e + 1) := by rw [pow_succ]
        _ ≤ 2 ^ (5 * e) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc ordBC 2 q * outB 2 q 2 e ≤ q ^ (2 * 2 + 2 * (2 + 1)) * (e * 2) := h0
      _ ≤ (2 ^ e) ^ 10 * 2 ^ (5 * e) := by rw [hq]; exact Nat.mul_le_mul le_rfl he2
      _ = 2 ^ (15 * e) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 60 ^ (3 * e + 1 - 1) := two_pow_le_sixty_pow (by omega)
  · rw [ite_eq_right hp2]
    rw [ite_eq_right (fun h => hp2 h.2)] at h0
    rcases (show q = 4 ∨ q = 5 ∨ 6 ≤ q by omega) with h | h | h
    · exact absurd (eq_of_prime_pow_eq_prime_pow hp Nat.prime_two (by norm_num)
        (show p ^ e = 2 ^ 2 by rw [← hq, h]; norm_num)).1 hp2
    · obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime (by norm_num) (hq.symm.trans h)
      subst h; decide
    · calc ordBC 2 q * outB 2 q p e ≤ q ^ (2 * 2 + 2 * (2 + 1)) * (e * 1) := h0
        _ ≤ q ^ 11 := by simpa using mul_le_pow_add (k := 1) (le_refl (q ^ 10)) (by simpa)
        _ ≤ 60 ^ (q - 1) := pow_eleven_le_sixty_pow h

/-- **Type `B n q`, `n ≥ 3`** (`Ω_{2n+1}(q)`, `PSp_{2n}(2^f)`), outside `Sp₆(2)`:
`ordBC n q * outB n q p e ≤ 60 ^ (q ^ (2n - 4) - 1)`. -/
theorem ordBC_mul_outB_le_of_three_le {n q p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hq : q = p ^ e) (hn : 3 ≤ n) (h32 : ¬(n = 3 ∧ q = 2)) :
    ordBC n q * outB n q p e ≤ 60 ^ (degB n q p e - 1) := by
  have hq2 : 2 ≤ q := by rw [hq]; exact two_le_prime_pow hp he
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  by_cases hb : n = 3 ∧ q = 3
  · obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime Nat.prime_three hq.symm
    decide
  unfold degB
  rw [ite_eq_right (by omega)]
  have h1 : ordBC n q * outB n q p e ≤ q ^ (n * n + n * (n + 1) + 1) := by
    refine (ordBC_mul_outB_le_pow_mul n q p e).trans ?_
    rw [ite_eq_right (fun h => by omega)]
    exact mul_le_pow_add le_rfl (by simpa using heq)
  refine h1.trans ?_
  rcases Nat.lt_or_ge n 4 with hn4 | hn4
  · obtain rfl : n = 3 := by omega
    exact pow_le_sixty_pow_sq_sub_one (by omega)
  · apply pow_le_sixty_pow_pow_sub_one hq2
    have hX := four_pow_ge_of_four_le hn4
    have e4 : 2 ^ (2 * n - 4) = 4 ^ (n - 2) := by
      rw [show 2 * n - 4 = 2 * (n - 2) by omega, pow_mul]; norm_num
    have e2 : n * n + n * (n + 1) = 2 * n ^ 2 + n := by ring
    omega

/-- **Type `B n q`** for every valid index (`n ≥ 2`, not `B 2 2`, not the duplicate `B 2 3`)
except `Sp₆(2) = B 3 2`. -/
theorem ordBC_mul_outB_le {n q p e : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e)
    (hn : 2 ≤ n) (h22 : ¬(n = 2 ∧ q = 2)) (h23 : ¬(n = 2 ∧ q = 3)) (h32 : ¬(n = 3 ∧ q = 2)) :
    ordBC n q * outB n q p e ≤ 60 ^ (degB n q p e - 1) := by
  have hq2 : 2 ≤ q := by rw [hq]; exact two_le_prime_pow hp he
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    exact ordBC_two_mul_outB_le hp he hq (by omega)
  · exact ordBC_mul_outB_le_of_three_le hp he hq h h32

/-- `Sp₆(2)` is the exception of type `B`: `1451520 > 60 ^ 3`. -/
theorem not_ordBC_three_two_mul_outB_le : ¬ ordBC 3 2 * outB 3 2 2 1 ≤ 60 ^ (degB 3 2 2 1 - 1) := by
  decide

/-- **Type `B`, exactly**: on the valid indices, the bound holds iff the group is not
`Sp₆(2) = B 3 2`. -/
theorem ordBC_mul_outB_le_iff {n q p e : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e)
    (hn : 2 ≤ n) (h22 : ¬(n = 2 ∧ q = 2)) (h23 : ¬(n = 2 ∧ q = 3)) :
    ordBC n q * outB n q p e ≤ 60 ^ (degB n q p e - 1) ↔ ¬(n = 3 ∧ q = 2) := by
  refine ⟨?_, ordBC_mul_outB_le hp he hq hn h22 h23⟩
  rintro h ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime Nat.prime_two hq.symm
  exact not_ordBC_three_two_mul_outB_le h

/-! ### Type `C` -/

/-- **Type `C n q`** (`PSp_{2n}(q)`, `q` odd) for every valid index (`n ≥ 3`, `p ≠ 2`):
`ordBC n q * outC q e ≤ 60 ^ (q ^ (n - 1) - 1)`. No exception; `PSp₆(3)` is evaluated. -/
theorem ordBC_mul_outC_le {n q p e : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e)
    (hn : 3 ≤ n) (hp2 : p ≠ 2) : ordBC n q * outC q e ≤ 60 ^ (degC n q - 1) := by
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by
    rw [hq]; exact hp3.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos he))
  by_cases hb : n = 3 ∧ q = 3
  · obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime Nat.prime_three hq.symm
    decide
  unfold degC
  have h1 : ordBC n q * outC q e ≤ q ^ (n * n + n * (n + 1) + 1) := by
    refine (ordBC_mul_outC_le_pow_mul n q e).trans ?_
    exact mul_le_pow_add le_rfl (by simpa using heq)
  refine h1.trans ?_
  rcases Nat.lt_or_ge n 4 with hn4 | hn4
  · obtain rfl : n = 3 := by omega
    exact pow_le_sixty_pow_sq_sub_one (by omega)
  · apply pow_le_sixty_pow_pow_sub_one_of_three_le hq3
    have hX := three_pow_ge_sq_of_four_le hn4
    have e2 : n * n + n * (n + 1) = 2 * n ^ 2 + n := by ring
    omega

/-! ### Type `D` -/

/-- **Type `D n q`** (`PΩ⁺_{2n}(q)`) for every valid index (`n ≥ 4`):
`ordD n q * outD n q e ≤ 60 ^ (q ^ (2n - 4) - 1)`. No exception. -/
theorem ordD_mul_outD_le {n q p e : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e)
    (hn : 4 ≤ n) : ordD n q * outD n q e ≤ 60 ^ (degD n q - 1) := by
  have hq2 : 2 ≤ q := by rw [hq]; exact two_le_prime_pow hp he
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  unfold degD
  have hc : e * (if n = 4 then 6 else 2) ≤ q ^ 4 := by
    have h6 : (if n = 4 then 6 else 2) ≤ q ^ 3 := by
      have : 8 ≤ q ^ 3 := (Nat.pow_le_pow_left hq2 3).trans' (by norm_num)
      split_ifs <;> omega
    calc e * (if n = 4 then 6 else 2) ≤ q * q ^ 3 := Nat.mul_le_mul heq h6
      _ = q ^ 4 := by ring
  have h1 := (ordD_mul_outD_le_pow_mul n q e).trans (mul_le_pow_add le_rfl hc)
  refine h1.trans (pow_le_sixty_pow_pow_sub_one hq2 ?_)
  have hX := four_pow_ge_of_four_le hn
  have e4 : 2 ^ (2 * n - 4) = 4 ^ (n - 2) := by
    rw [show 2 * n - 4 = 2 * (n - 2) by omega, pow_mul]; norm_num
  have e2 : n * (n - 1) + n + (n - 1) * (n - 1 + 1) + 4 + 5 ≤ 2 * n ^ 2 + 3 * n + 9 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  omega

/-! ### Type `twistedD` -/

/-- **Type `twistedD n q`** (`PΩ⁻_{2n}(q)`) for every valid index (`n ≥ 4`) except
`Ω⁻₈(2) = twistedD 4 2`: `ordTwistedD n q * outTwistedD n q e ≤ 60 ^ (q ^ (2n - 6) - 1)`. -/
theorem ordTwistedD_mul_outTwistedD_le {n q p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hq : q = p ^ e) (hn : 4 ≤ n) (h42 : ¬(n = 4 ∧ q = 2)) :
    ordTwistedD n q * outTwistedD n q e ≤ 60 ^ (degTwistedD n q - 1) := by
  have hq2 : 2 ≤ q := by rw [hq]; exact two_le_prime_pow hp he
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  by_cases hb : n = 4 ∧ q ≤ 5
  · obtain ⟨rfl, hq5⟩ := hb
    rcases (show q = 3 ∨ q = 4 ∨ q = 5 by omega) with h | h | h
    · obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime Nat.prime_three (hq.symm.trans h)
      subst h; decide
    · obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime_pow hp Nat.prime_two (by norm_num)
        (show p ^ e = 2 ^ 2 by rw [← hq, h]; norm_num)
      subst h; decide
    · obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime (by norm_num) (hq.symm.trans h)
      subst h; decide
  unfold degTwistedD
  have h1 := (ordTwistedD_mul_outTwistedD_le_pow_mul hq2 n e).trans
    (mul_le_pow_add (k := 2) le_rfl (by rw [sq]; exact Nat.mul_le_mul heq hq2))
  refine h1.trans ?_
  rcases Nat.lt_or_ge n 5 with hn5 | hn5
  · obtain rfl : n = 4 := by omega
    exact pow_le_sixty_pow_sq_sub_one (by omega)
  · apply pow_le_sixty_pow_pow_sub_one hq2
    have hX := four_pow_ge_of_four_le (show 4 ≤ n - 1 by omega)
    have e4 : 2 ^ (2 * n - 6) = 4 ^ (n - 1 - 2) := by
      rw [show 2 * n - 6 = 2 * (n - 1 - 2) by omega, pow_mul]; norm_num
    have e2 : n * (n - 1) + (n + 1) + (n - 1) * (n - 1 + 1) + 2 + 5 ≤
        2 * (n - 1) ^ 2 + 3 * (n - 1) + 9 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega
    omega

/-- `Ω⁻₈(2)` is the exception of type `twistedD`: `394813440 > 60 ^ 3`. -/
theorem not_ordTwistedD_four_two_mul_outTwistedD_le :
    ¬ ordTwistedD 4 2 * outTwistedD 4 2 1 ≤ 60 ^ (degTwistedD 4 2 - 1) := by
  decide

/-- **Type `twistedD`, exactly**: for `n ≥ 4` the bound holds iff the group is not
`Ω⁻₈(2) = twistedD 4 2`. -/
theorem ordTwistedD_mul_outTwistedD_le_iff {n q p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hq : q = p ^ e) (hn : 4 ≤ n) :
    ordTwistedD n q * outTwistedD n q e ≤ 60 ^ (degTwistedD n q - 1) ↔ ¬(n = 4 ∧ q = 2) := by
  refine ⟨?_, ordTwistedD_mul_outTwistedD_le hp he hq hn⟩
  rintro h ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime Nat.prime_two hq.symm
  exact not_ordTwistedD_four_two_mul_outTwistedD_le h

end ShortestVectorLIP.Degree
