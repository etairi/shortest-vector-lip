import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.NonMonomial
import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Q5Cert
import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Assembly

/-!
# `MonoBaseTwoTwo`: the monomial model `monoN F 𝔽₂^k` has a base of size two (M5, WS5)

The input `MonoBaseTwoTwo` of `symplecticBaseTwo_of` (`Assembly.lean`): for every finite field
`F` of characteristic at least `5` and every `k ≥ 2`, the normalizer of `monoN F 𝔽₂^k` has a
base of size two ([HP16, Theorems 5.8, 5.9(3), 5.12]). Two cases:

* `|F| ≠ 5`: a generator `α` of `F^×` has `α⁴ ≠ 1` and `α⁸ ≠ 1` (otherwise `q - 1 ∣ 8`, so
  `q ∈ {2, 3, 5, 9}`), and `monoBaseTwo_two_of_pow` (`NonMonomialMono.lean`, fourth-power
  classes of `y` with `x = e₀`) applies;
* `|F| = 5`: `monoBaseTwo_q5` (`Q5Cert.lean`: the kernel certificate for `GL(4, 5)` and
  [HP16, Lemma 5.11, Theorem 5.12]).

With `symplecticBaseTwo_of_monoBaseTwoTwo` (`NonMonomial.lean`) this gives the symplectic case of
[HM16, §8], `symplecticBaseTwo_holds : SymplecticBaseTwo`.

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

/-- **`MonoBaseTwoTwo`** ([HP16, Theorems 5.8, 5.9(3), 5.12] for `q ≥ 5`). -/
theorem monoBaseTwoTwo_holds : MonoBaseTwoTwo := by
  intro F _ _ h5 k hk
  classical
  by_cases hq : Fintype.card F = 5
  · exact monoBaseTwo_q5 hq hk
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Nat.card Fˣ := orderOf_eq_card_of_forall_mem_zpowers hg
  have hcardU : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨n, hp, hqn⟩ := FiniteField.card F (ringChar F)
  have hpq : ringChar F ∣ Fintype.card F := by
    rw [hqn]
    exact dvd_pow_self _ n.ne_zero
  have hq5 : 5 ≤ Fintype.card F := le_trans h5 (Nat.le_of_dvd Fintype.card_pos hpq)
  -- `q - 1 ∤ 8`, as `q ≥ 5`, `q ≠ 5` and `q ≠ 9` (characteristic `≥ 5`)
  have hα8 : (g : F) ^ 8 ≠ 1 := by
    intro h
    have h8 : g ^ 8 = 1 := Units.ext (by simpa using h)
    have hdvd := orderOf_dvd_of_pow_eq_one h8
    rw [hord, hcardU] at hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hq10 : Fintype.card F ≤ 9 := by omega
    have hq9 : Fintype.card F = 9 := by
      interval_cases hc : Fintype.card F <;> first | rfl | exact absurd rfl hq | norm_num at hdvd
    rw [hq9, show (9 : ℕ) = 3 ^ 2 by norm_num] at hpq
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hpq)
    omega
  have hα4 : (g : F) ^ 4 ≠ 1 := fun h => hα8 (by rw [show 8 = 4 * 2 by rfl, pow_mul, h, one_pow])
  exact monoBaseTwo_two_of_pow (by omega) g.ne_zero hα4 hα8 k

/-- **[HM16, §8] for solvable groups, `q ≥ 5`**: the interface `SymplecticBaseTwo` holds. -/
theorem symplecticBaseTwo_holds : SymplecticBaseTwo :=
  symplecticBaseTwo_of_monoBaseTwoTwo monoBaseTwoTwo_holds

end ShortestVectorLIP.HM16
