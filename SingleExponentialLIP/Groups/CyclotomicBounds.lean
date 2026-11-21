import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Elementary cyclotomic bounds

This module proves the elementary number theory used in the paper *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, in the proofs of Lemma 10 (a
faithful permutation action of small degree) and Lemma 12 (indices controlled by the permutation
action).

* `k ≤ 2 φ(k)²` for every `k ≥ 1`. The paper writes `φ(k)² / k = ∏_{p^j ∥ k} p^{j-2} (p - 1)²` and
  notes that every factor is at least `1/2`, with the value `1/2` only for `p = 2, j = 1`. Here we
  split `k = 2^a m` with `m` odd. For an odd prime power, `p^j ≤ φ(p^j)² = p^{2j-2} (p-1)²` because
  `p ≤ (p - 1)²` for `p ≥ 3`; multiplicativity of `φ` (induction on coprime factorizations) gives
  `m ≤ φ(m)²` for every odd `m`. For the `2`-part, `2^a ≤ 2 φ(2^a)²` (it is `1 ≤ 2` for `a = 0`
  and `2^a ≤ 2^{2a-1}` for `a ≥ 1`), and the two bounds multiply since `φ(2^a m) = φ(2^a) φ(m)`.
* `k ≤ 4^{φ(k)}` for every `k ≥ 1` (Lemma 10), from the previous bound and `2 x² ≤ 4^x`.
* A finite subgroup `C` of the units of a field `F` of characteristic zero that is
  finite-dimensional over `ℚ` is cyclic of order `k = |C|`, and `φ(k) ≤ [F : ℚ]` (Lemma 12):
  a generator `ζ` is a primitive `k`-th root of unity, its minimal polynomial over `ℚ` is the
  cyclotomic polynomial `Φ_k` of degree `φ(k)`, and the degree of a minimal polynomial is at most
  `[F : ℚ]`.
* Consequently `|C| ≤ 2 [F : ℚ]²` (the first bound `|C| ≤ 2 w²` of Lemma 12, (22)).

## Main results

* `SingleExponentialLIP.le_totient_sq_of_odd`: `m ≤ φ(m)²` for odd `m`.
* `SingleExponentialLIP.le_two_mul_totient_sq`: `k ≤ 2 φ(k)²` for `k ≥ 1`.
* `SingleExponentialLIP.le_four_pow_totient`: `k ≤ 4 ^ φ(k)` for `k ≥ 1`.
* `SingleExponentialLIP.totient_card_le_finrank`: `φ(|C|) ≤ [F : ℚ]` for a finite subgroup
  `C ≤ Fˣ`.
* `SingleExponentialLIP.card_le_two_mul_finrank_sq`: `|C| ≤ 2 [F : ℚ]²` for a finite subgroup
  `C ≤ Fˣ`.
-/

namespace SingleExponentialLIP

/-- For an odd number `m`, `m ≤ φ(m)²`: in the product `φ(m)² / m = ∏_{p^j ∥ m} p^{j-2} (p - 1)²`
every factor is at least `1`, because `p ≤ (p - 1)²` for every prime `p ≥ 3`. -/
theorem le_totient_sq_of_odd {m : ℕ} (hm : Odd m) : m ≤ Nat.totient m ^ 2 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact Nat.zero_le _
  | one => simp
  | prime_pow p j hp hj =>
    -- `p` is an odd prime, so `p ≥ 3`; write `p = b + 3` and `j = i + 1`.
    have hpodd : Odd p := (Nat.odd_pow_iff hj.ne').mp hm
    have hp3 : 3 ≤ p := by
      have h2 := hp.two_le
      have h1 := Nat.odd_iff.mp hpodd
      omega
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp]
    obtain ⟨b, rfl⟩ : ∃ b, p = b + 3 := ⟨p - 3, by omega⟩
    rw [show b + 3 - 1 = b + 2 by omega]
    have hpos : 0 < (b + 3) ^ i := pow_pos (by omega) i
    calc (b + 3) ^ (i + 1) = (b + 3) ^ i * (b + 3) := pow_succ _ _
      _ ≤ ((b + 3) ^ i * (b + 3) ^ i) * (b + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hpos) (by nlinarith)
      _ = ((b + 3) ^ i * (b + 2)) ^ 2 := by ring
  | coprime a b _ _ hab iha ihb =>
    obtain ⟨ha, hb⟩ := Nat.odd_mul.mp hm
    rw [Nat.totient_mul hab, mul_pow]
    exact Nat.mul_le_mul (iha ha) (ihb hb)

/-- The `2`-part of the bound: `2^a ≤ 2 φ(2^a)²` for every `a`, i.e. the local factor
`2^{a-2}` of `φ(k)² / k` at `p = 2` is at least `1/2`. -/
theorem two_pow_le_two_mul_totient_sq (a : ℕ) : 2 ^ a ≤ 2 * Nat.totient (2 ^ a) ^ 2 := by
  rcases a with _ | a
  · norm_num
  · rw [Nat.totient_prime_pow_succ Nat.prime_two, show (2 : ℕ) - 1 = 1 from rfl, mul_one]
    have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
    calc 2 ^ (a + 1) = 2 * 2 ^ a := by ring
      _ ≤ 2 * (2 ^ a * 2 ^ a) := Nat.mul_le_mul (le_refl 2) (Nat.le_mul_of_pos_right _ hpos)
      _ = 2 * (2 ^ a) ^ 2 := by ring

/-- `φ(k)²/k ≥ 1/2`, i.e. `k ≤ 2 φ(k)²` for every `k ≥ 1` (proof of Lemma 10 and Lemma 12):
`φ(k)²/k = ∏_{p^j ∥ k} p^{j-2} (p-1)²`, and each factor is at least `1/2`, with equality only for
`p = 2, j = 1`, which occurs at most once. -/
theorem le_two_mul_totient_sq (k : ℕ) (hk : 1 ≤ k) : k ≤ 2 * Nat.totient k ^ 2 := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.one_le_iff_ne_zero.mp hk)
  have hcop : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hm)
  rw [Nat.totient_mul hcop]
  calc 2 ^ a * m ≤ (2 * Nat.totient (2 ^ a) ^ 2) * Nat.totient m ^ 2 :=
        Nat.mul_le_mul (two_pow_le_two_mul_totient_sq a) (le_totient_sq_of_odd hm)
    _ = 2 * (Nat.totient (2 ^ a) * Nat.totient m) ^ 2 := by ring

/-- `2 x² ≤ 4^x` for every natural number `x`. -/
theorem two_mul_sq_le_four_pow (x : ℕ) : 2 * x ^ 2 ≤ 4 ^ x := by
  induction x with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have hn1 : 1 ≤ n := hn
      rw [pow_succ 4 n]
      nlinarith

/-- `k ≤ 4^{φ(k)}` for every `k ≥ 1` (proof of Lemma 10). -/
theorem le_four_pow_totient (k : ℕ) (hk : 1 ≤ k) : k ≤ 4 ^ Nat.totient k :=
  (le_two_mul_totient_sq k hk).trans (two_mul_sq_le_four_pow _)

/-- A finite subgroup of the units of a field of characteristic zero that is finite-dimensional
over `ℚ` is cyclic of some order `k` with `φ(k) ≤ [F : ℚ]` (proof of Lemma 12). -/
theorem totient_card_le_finrank {F : Type*} [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (C : Subgroup Fˣ) [Finite C] : Nat.totient (Nat.card C) ≤ Module.finrank ℚ F := by
  -- `C` is cyclic (`isCyclic_subgroup_units`); a generator `g` has order `|C|`.
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  have hord : orderOf ((g : Fˣ) : F) = Nat.card C := by
    rw [orderOf_units, Subgroup.orderOf_coe, hg]
  -- So `ζ = g` is a primitive `|C|`-th root of unity in `F`, with minimal polynomial `Φ_{|C|}`.
  have hprim : IsPrimitiveRoot ((g : Fˣ) : F) (Nat.card C) := hord ▸ IsPrimitiveRoot.orderOf _
  rw [← Polynomial.natDegree_cyclotomic (Nat.card C) ℚ,
    Polynomial.cyclotomic_eq_minpoly_rat hprim Nat.card_pos]
  exact minpoly.natDegree_le _

/-- **Lemma 12, first bound.** A finite subgroup of the units of a number field of degree `n`
has order at most `2 n²` (here `n ≥ 1` automatically). -/
theorem card_le_two_mul_finrank_sq {F : Type*} [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (C : Subgroup Fˣ) [Finite C] : Nat.card C ≤ 2 * Module.finrank ℚ F ^ 2 :=
  (le_two_mul_totient_sq _ Nat.card_pos).trans
    (Nat.mul_le_mul (le_refl 2) (Nat.pow_le_pow_left (totient_card_le_finrank C) 2))

end SingleExponentialLIP
