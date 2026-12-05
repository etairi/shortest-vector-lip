import ShortestVectorLIP.Groups.Degree.Arith.Formulas

/-!
# `|Aut X| ≤ 60 ^ (B - 1)` for the exceptional groups (M10 data plan, work package D4)

For the families `E6`, `E7`, `E8`, `F4`, `G2`, `twistedE6`, `trialityD4`, `suzuki`, `reeG2`,
`reeF4` of TauCeti's Lie-type index, with the library's order formula (`ordE6`, … =
`CFSG.Open.orderE6`, …), its `|Out|` bound (`outE6`, …, and `2m + 1` for the Suzuki and Ree
groups: the cases of `tmLieOut`) and the degree bound `B` of the data plan (`degE6`, …;
`docs/notes/M10-data-plan.md`, §4), we prove `ordX q * outX … ≤ 60 ^ (degX q - 1)` for every
valid parameter, with exactly one exception:

* `reeF4 1` (`²F₄(8)`: `|²F₄(8)| · 3 ≈ 7.9 · 10²³ > 60 ^ 6`, bound `B = 7`, needed `15`).

`ordTwistedF4_mul_le_iff` shows that it is exact; the other families have no exception.

**Method** as in `Arith/Classical.lean`: `ordX * outX ≤ q ^ a` (`ordE6_le_pow`, …, `e ≤ q`), then
`pow_le_sixty_pow_pow_sub_one` (`B = q ^ m`), the quadratic and cubic cases `G₂`, `³D₄` directly,
and for the Suzuki and Ree groups `q = 2 ^ e` (resp. `3 ^ e ≤ 4 ^ e`) with a linear-versus-
exponential inequality in `e = 2m + 1`. Evaluated by `decide`: `G₂(3)`, `²E₆(2)`, `³D₄(2)`.

## References

* `docs/notes/M10-data-plan.md`, §4 (families, bounds and exceptions), §7, §8 (D4).
* `docs/notes/CF-arith-handoff.md` (correspondence with the library definitions).
-/

namespace ShortestVectorLIP.Degree

/-! ### `E₆`, `E₇`, `E₈`, `F₄` -/

/-- **`E₆(q)`** for every prime power `q`: `ordE6 q * outE6 q e ≤ 60 ^ (q ^ 10 - 1)`. -/
theorem ordE6_mul_outE6_le {q p e : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e) :
    ordE6 q * outE6 q e ≤ 60 ^ (degE6 q - 1) := by
  have hq2 : 2 ≤ q := by rw [hq]; exact two_le_prime_pow hp he
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  have h1 := (ordE6_mul_outE6_le_pow_mul q e).trans
    (mul_le_pow_add (k := 2) le_rfl (by rw [sq]; exact Nat.mul_le_mul hq2 heq))
  exact h1.trans (pow_le_sixty_pow_pow_sub_one hq2 (by norm_num))

/-- **`E₇(q)`** for every prime power `q`: `ordE7 q * outE7 q e ≤ 60 ^ (q ^ 16 - 1)`. -/
theorem ordE7_mul_outE7_le {q p e : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e) :
    ordE7 q * outE7 q e ≤ 60 ^ (degE7 q - 1) := by
  have hq2 : 2 ≤ q := by rw [hq]; exact two_le_prime_pow hp he
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  have h1 := (ordE7_mul_outE7_le_pow_mul q e).trans
    (mul_le_pow_add (k := 1) le_rfl (by simpa using heq))
  exact h1.trans (pow_le_sixty_pow_pow_sub_one hq2 (by norm_num))

/-- **`E₈(q)`** for every prime power `q`: `ordE8 q * outE8 e ≤ 60 ^ (q ^ 28 - 1)`. -/
theorem ordE8_mul_outE8_le {q p e : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e) :
    ordE8 q * outE8 e ≤ 60 ^ (degE8 q - 1) := by
  have hq2 : 2 ≤ q := by rw [hq]; exact two_le_prime_pow hp he
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  have h1 : ordE8 q * outE8 e ≤ q ^ (248 + 1) :=
    mul_le_pow_add (ordE8_le_pow q) (by simpa [outE8] using heq)
  exact h1.trans (pow_le_sixty_pow_pow_sub_one hq2 (by norm_num))

/-- **`F₄(q)`** for every prime power `q`: `ordF4 q * outF4 p e ≤ 60 ^ (q ^ 4 - 1)`. -/
theorem ordF4_mul_outF4_le {q p e : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e) :
    ordF4 q * outF4 p e ≤ 60 ^ (degF4 q - 1) := by
  have hq2 : 2 ≤ q := by rw [hq]; exact two_le_prime_pow hp he
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  have hc : outF4 p e ≤ q ^ 2 := by
    unfold outF4
    rw [sq]
    exact Nat.mul_le_mul heq (by split_ifs <;> omega)
  have h1 : ordF4 q * outF4 p e ≤ q ^ (52 + 2) := mul_le_pow_add (ordF4_le_pow q) hc
  exact h1.trans (pow_le_sixty_pow_pow_sub_one hq2 (by norm_num))

/-! ### `G₂`, `²E₆`, `³D₄` -/

/-- **`G₂(q)`**, `q ≥ 3`: `ordG2 q * outG2 p e ≤ 60 ^ (q (q - 1) - 1)`. No exception; `G₂(3)` is
evaluated. -/
theorem ordG2_mul_outG2_le {q p e : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e)
    (hq3 : 3 ≤ q) : ordG2 q * outG2 p e ≤ 60 ^ (degG2 q - 1) := by
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  rcases Nat.lt_or_ge q 4 with h | h
  · obtain rfl : q = 3 := by omega
    obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime Nat.prime_three hq.symm
    decide
  have hc : outG2 p e ≤ q ^ 2 := by
    unfold outG2
    rw [sq]
    exact Nat.mul_le_mul heq (by split_ifs <;> omega)
  have h1 : ordG2 q * outG2 p e ≤ q ^ (14 + 2) := mul_le_pow_add (ordG2_le_pow q) hc
  refine h1.trans (pow_le_sixty_pow_of_mul_le ?_)
  unfold degG2
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h2 : (14 + 2) * s + 5 ≤ 5 * ((s + 1) * s) := by nlinarith
  have h3 : 1 ≤ (s + 1) * s := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  omega

/-- **`²E₆(q)`** for every prime power `q`: `ordTwistedE6 q * outTwistedE6 q e ≤
60 ^ (q ^ 4 - 1)`. No exception; `²E₆(2)` is evaluated. -/
theorem ordTwistedE6_mul_outTwistedE6_le {q p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hq : q = p ^ e) : ordTwistedE6 q * outTwistedE6 q e ≤ 60 ^ (degTwistedE6 q - 1) := by
  have hq2 : 2 ≤ q := by rw [hq]; exact two_le_prime_pow hp he
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  rcases Nat.lt_or_ge q 3 with h | h
  · obtain rfl : q = 2 := by omega
    obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime Nat.prime_two hq.symm
    decide
  have h1 := (ordTwistedE6_mul_outTwistedE6_le_pow_mul hq2 e).trans
    (mul_le_pow_add (k := 2) le_rfl (by rw [sq]; exact Nat.mul_le_mul hq2 heq))
  exact h1.trans (pow_le_sixty_pow_pow_sub_one_of_three_le h (by norm_num))

/-- **`³D₄(q)`** for every prime power `q`: `ordTrialityD4 q * outTrialityD4 e ≤
60 ^ (q ^ 3 - 1 - 1)`. No exception; `³D₄(2)` is evaluated. -/
theorem ordTrialityD4_mul_outTrialityD4_le {q p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hq : q = p ^ e) : ordTrialityD4 q * outTrialityD4 e ≤ 60 ^ (degTrialityD4 q - 1) := by
  have hq2 : 2 ≤ q := by rw [hq]; exact two_le_prime_pow hp he
  have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
  rcases Nat.lt_or_ge q 3 with h | h
  · obtain rfl : q = 2 := by omega
    obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime Nat.prime_two hq.symm
    decide
  have hc : outTrialityD4 e ≤ q ^ 3 := by
    unfold outTrialityD4
    have h4 : 3 ≤ q ^ 2 := (Nat.pow_le_pow_left hq2 2).trans' (by norm_num)
    calc 3 * e ≤ q ^ 2 * q := Nat.mul_le_mul h4 heq
      _ = q ^ 3 := by ring
  have h1 : ordTrialityD4 q * outTrialityD4 e ≤ q ^ (29 + 3) :=
    mul_le_pow_add (ordTrialityD4_le_pow hq2) hc
  refine h1.trans (pow_le_sixty_pow_of_mul_le ?_)
  unfold degTrialityD4
  have h9 : 9 * q ≤ q ^ 3 :=
    calc 9 * q ≤ q * q * q := Nat.mul_le_mul_right q (Nat.mul_le_mul h h)
      _ = q ^ 3 := by ring
  omega

/-! ### Suzuki and Ree groups (`q = 2 ^ (2m+1)`, `3 ^ (2m+1)`; `|Out|` bound `2m + 1`) -/

/-- **`²B₂(q)`, `q = 2 ^ (2m+1)`, `m ≥ 1`**: `ordSuzuki q * (2m + 1) ≤ 60 ^ (q - 1 - 1)`. -/
theorem ordSuzuki_mul_le {m : ℕ} (hm : 1 ≤ m) :
    ordSuzuki (2 ^ (2 * m + 1)) * (2 * m + 1) ≤ 60 ^ (degSuzuki (2 ^ (2 * m + 1)) - 1) := by
  have he3 : 3 ≤ 2 * m + 1 := by omega
  have hq2 : 2 ≤ 2 ^ (2 * m + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ 2 * m + 1 by omega)).trans' (by norm_num)
  have h1 : ordSuzuki (2 ^ (2 * m + 1)) * (2 * m + 1) ≤ (2 ^ (2 * m + 1)) ^ (6 + 1) :=
    mul_le_pow_add (ordSuzuki_le_pow hq2) (by rw [pow_one]; exact Nat.lt_two_pow_self.le)
  refine h1.trans ?_
  rw [← pow_mul]
  unfold degSuzuki
  apply two_pow_le_sixty_pow
  have hX := two_pow_ge_linear (c := 7) (d := 10) (e₀ := 3) (by norm_num) (by norm_num) he3
  omega

/-- **`²G₂(q)`, `q = 3 ^ (2m+1)`, `m ≥ 1`**: `ordRee q * (2m + 1) ≤ 60 ^ ((q - 1) / 2 - 1)`. -/
theorem ordRee_mul_le {m : ℕ} (hm : 1 ≤ m) :
    ordRee (3 ^ (2 * m + 1)) * (2 * m + 1) ≤ 60 ^ (degRee (3 ^ (2 * m + 1)) - 1) := by
  have he3 : 3 ≤ 2 * m + 1 := by omega
  have hq2 : 2 ≤ 3 ^ (2 * m + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ 2 * m + 1 by omega)).trans' (by norm_num)
  have heq : 2 * m + 1 ≤ 3 ^ (2 * m + 1) := (Nat.lt_pow_self (by norm_num)).le
  have h1 : ordRee (3 ^ (2 * m + 1)) * (2 * m + 1) ≤ (3 ^ (2 * m + 1)) ^ (8 + 1) :=
    mul_le_pow_add (ordRee_le_pow hq2) (by simpa using heq)
  refine h1.trans ?_
  have h2 : (3 ^ (2 * m + 1)) ^ (8 + 1) ≤ 2 ^ (18 * (2 * m + 1)) :=
    calc (3 ^ (2 * m + 1)) ^ (8 + 1) = 3 ^ (9 * (2 * m + 1)) := by rw [← pow_mul]; ring_nf
      _ ≤ 4 ^ (9 * (2 * m + 1)) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (18 * (2 * m + 1)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
  refine h2.trans ?_
  unfold degRee
  apply two_pow_le_sixty_pow
  have hX := three_pow_ge_linear (c := 36) (d := 20) (e₀ := 3) (by norm_num) (by norm_num) he3
  omega

/-- **`²F₄(q)`, `q = 2 ^ (2m+1)`, `m ≥ 2`**: `ordTwistedF4 q * (2m + 1) ≤ 60 ^ (q - 1 - 1)`. -/
theorem ordTwistedF4_mul_le {m : ℕ} (hm : 2 ≤ m) :
    ordTwistedF4 (2 ^ (2 * m + 1)) * (2 * m + 1) ≤
      60 ^ (degTwistedF4 (2 ^ (2 * m + 1)) - 1) := by
  have he5 : 5 ≤ 2 * m + 1 := by omega
  have hq2 : 2 ≤ 2 ^ (2 * m + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ 2 * m + 1 by omega)).trans' (by norm_num)
  have h1 : ordTwistedF4 (2 ^ (2 * m + 1)) * (2 * m + 1) ≤ (2 ^ (2 * m + 1)) ^ (28 + 1) :=
    mul_le_pow_add (ordTwistedF4_le_pow hq2) (by rw [pow_one]; exact Nat.lt_two_pow_self.le)
  refine h1.trans ?_
  rw [← pow_mul]
  unfold degTwistedF4
  apply two_pow_le_sixty_pow
  have hX := two_pow_ge_linear (c := 29) (d := 10) (e₀ := 5) (by norm_num) (by norm_num) he5
  omega

/-- `²F₄(8)` is the exception: `|²F₄(8)| · 3 > 60 ^ 6`. -/
theorem not_ordTwistedF4_eight_mul_le :
    ¬ ordTwistedF4 (2 ^ (2 * 1 + 1)) * (2 * 1 + 1) ≤ 60 ^ (degTwistedF4 (2 ^ (2 * 1 + 1)) - 1) := by
  decide

/-- **`²F₄`, exactly**: for `m ≥ 1` the bound holds iff `m ≠ 1`, i.e. the group is not
`²F₄(8)`. -/
theorem ordTwistedF4_mul_le_iff {m : ℕ} (hm : 1 ≤ m) :
    ordTwistedF4 (2 ^ (2 * m + 1)) * (2 * m + 1) ≤ 60 ^ (degTwistedF4 (2 ^ (2 * m + 1)) - 1) ↔
      m ≠ 1 := by
  refine ⟨?_, fun h => ordTwistedF4_mul_le (by omega)⟩
  rintro h rfl
  exact not_ordTwistedF4_eight_mul_le h

end ShortestVectorLIP.Degree
