import ShortestVectorLIP.Groups.Degree.Arith.Classical
import ShortestVectorLIP.Groups.Degree.CFBound

/-!
# Assembly of (CF_{Q₆,60}): the classification-free part (M10 data plan §7, work package D7)

The assembly of `TheoremE.CFQ6` in the CFSG build (`ShortestVectorLIPWithCFSG/Degree/Assembly/`)
turns a degree bound `DegreeBound X R` for a simple group `X` of TauCeti's classification list
into `CFBound X` (`Groups/Degree/CFBound.lean`) through `cfBound_of_degreeBound`, which needs
`|Aut X| ≤ 60^(R−1)`. AxiomMath/CFSG gives `|Aut X|` in the form `|Aut X| ∣ |X| · t` (its `|Out|`
bound `t = tmLieOut`, resp. `2` for the sporadic groups) and `|X|` as a closed formula. This file
contains the classification-free steps:

* `natCard_mulAut_le_of_dvd`: from `|Aut X| ∣ |X| · t`, `t > 0`, to `|Aut X| ≤ |X| · t`;
* `cfBound_of_degreeBound_of_dvd`: `CFBound X` from `DegreeBound X R`, `|X| = n`,
  `|Aut X| ∣ |X| · t` and `n · t ≤ 60^(R−1)`;
* `ordA_mul_outA_le_typeA`: the arithmetic `|X| · tmLieOut ≤ 60^(R−1)` for the type-A bound that
  the CFSG-mode file `Degree/TypeA.lean` proves (`typeABound`: `(q − 1)/2` for `L₂(q)`,
  `(q − 1) q^(r−1)` for `L_{r+1}(q)`, `r ≥ 2`). For `r ≥ 2` and for odd `q` it agrees with
  `degA` of `Arith/Formulas.lean` and the inequality is `ordA_mul_outA_le`; for `L₂(q)` with `q`
  even it is smaller than `degA 1 q = q − 1`, and the argument of `ordA_one_mul_outA_le` gives it
  as well (`L₂(8)`: `504 · 3 = 1512 ≤ 60²`).

## References

* `docs/notes/M10-data-plan.md`, §7 (assembly), §8 (D7).
* `docs/notes/CF-arith-handoff.md` (the order and `|Out|` formulas), `docs/notes/CF-D1-handoff.md`
  (the type-A bound).
-/

namespace ShortestVectorLIP.Degree

/-- **`|Aut X| ≤ |X| · t` from `|Aut X| ∣ |X| · t`**, for a finite group `X` and `t > 0` (the
form of the library's `|Out|` bounds). -/
theorem natCard_mulAut_le_of_dvd {X : Type*} [Group X] [Finite X] {t : ℕ} (ht : 0 < t)
    (h : Nat.card (MulAut X) ∣ Nat.card X * t) : Nat.card (MulAut X) ≤ Nat.card X * t :=
  Nat.le_of_dvd (Nat.mul_pos Nat.card_pos ht) h

/-- **`CFBound` from a degree bound, the order and an `|Out|` bound**: if every faithful
irreducible complex representation of every perfect central extension of the finite group `X`
has degree at least `R`, `|X| = n`, `|Aut X|` divides `|X| · t` with `t > 0`, and
`n · t ≤ 60^(R−1)`, then `CFBound X`. -/
theorem cfBound_of_degreeBound_of_dvd {X : Type} [Group X] [Finite X] {R n t : ℕ}
    (hD : DegreeBound X R) (hn : Nat.card X = n) (ht : 0 < t)
    (hA : Nat.card (MulAut X) ∣ Nat.card X * t) (hB : n * t ≤ 60 ^ (R - 1)) : CFBound X := by
  refine cfBound_of_degreeBound hD ((natCard_mulAut_le_of_dvd ht hA).trans ?_)
  rw [hn]
  exact hB

/-- **The type-A arithmetic for the bound of `Degree/TypeA.lean`** (`typeABound n q`: `(q − 1)/2`
for `n = 1`, `(q − 1) q^(n−1)` for `n ≥ 2`): for every valid index `A n q` of TauCeti's list
(the hypotheses are `(LieTypeIndex.A n q).Valid`, written out with `q.card = q`),
`ordA n q * outA n q e ≤ 60 ^ (typeABound n q − 1)`. -/
theorem ordA_mul_outA_le_typeA {n q p e : ℕ} (hp : p.Prime) (he : 0 < e) (hq : q = p ^ e)
    (hn : 1 ≤ n) (hn1 : n = 1 → 4 ≤ q)
    (hdup : ¬((n = 1 ∧ (q = 4 ∨ q = 5 ∨ q = 9)) ∨ (n = 2 ∧ q = 2) ∨ (n = 3 ∧ q = 2))) :
    ordA n q * outA n q e ≤
      60 ^ ((if n = 1 then (q - 1) / 2 else (q - 1) * q ^ (n - 1)) - 1) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [ite_eq_left rfl]
    have h4 := hn1 rfl
    have h6 : q ≠ 6 := hq ▸ prime_pow_ne_six hp he
    have heq : e ≤ q := by rw [hq]; exact (lt_prime_pow hp e).le
    rcases (show q = 7 ∨ q = 8 ∨ 10 ≤ q by omega) with h7 | h8 | h10
    · obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime (by norm_num) (hq.symm.trans h7)
      subst h7
      decide
    · obtain ⟨rfl, rfl⟩ := eq_of_prime_pow_eq_prime_pow hp Nat.prime_two (by norm_num)
        (show p ^ e = 2 ^ 3 by rw [← hq, h8]; norm_num)
      subst h8
      decide
    · have h1 : ordA 1 q * outA 1 q e ≤ q ^ 4 := by
        refine (ordA_mul_outA_le_pow_mul 1 q e).trans ?_
        calc q ^ (1 * (1 + 2)) * (e * (if 1 = 1 then 1 else 2)) = q ^ 3 * e := by simp
          _ ≤ q ^ 3 * q := Nat.mul_le_mul_left _ heq
          _ = q ^ 4 := by ring
      calc ordA 1 q * outA 1 q e ≤ q ^ 4 := h1
        _ ≤ (2 * ((q - 1) / 2) + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        _ ≤ 60 ^ ((q - 1) / 2 - 1) := two_mul_add_two_pow_four_le (by omega)
  · have hn1' : n ≠ 1 := by omega
    rw [ite_eq_right hn1', mul_comm (q - 1)]
    have key := ordA_mul_outA_le_of_two_le hp he hq h (by tauto) (by tauto)
    unfold degA at key
    rwa [ite_eq_right hn1'] at key

end ShortestVectorLIP.Degree
