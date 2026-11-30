import Mathlib

/-!
# The smallest prime not dividing an integer

The second step of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82, Sect. 3]
takes "the smallest prime number `p` not dividing `R(f, f′)`". The proof of [LLL82, (3.6)] bounds
it by (3.7) `∏_{q < p} q ≤ |R(f, f′)|` and the Chebyshev-type lower bound (3.8)
`∏_{q < p} q > e^{A p}`, citing Hardy–Wright [6, Sect. 22.2] and Rosser–Schoenfeld [12]. This
module gives a computable search with explicit fuel and proves an explicit form of these bounds
from Mathlib's `Nat.lcmUpto` estimates (`Chebyshev.two_pow_le_lcmUpto`, the elementary bound
`2^m ≤ lcm(1, …, m)` for `m ≥ 7`); the constant is weaker than Rosser–Schoenfeld's, which is
irrelevant for polynomial time.

## Main definitions and results

* `primeTest` (trial division; `primeTest_iff`), `primeSearchBound N = max 289 (2 ⌊log₂ N⌋ + 2)`,
  `smallPrime N` (the first prime in `2, …, primeSearchBound N + 1` not dividing `N`).
* `lcmUpto_le_primorial_mul_pow_sqrt`: `lcm(1, …, m) ≤ (∏_{q ≤ m} q) · m^{⌊√m⌋}` (prime powers
  above the first only occur for `q ≤ √m`).
* `two_pow_le_primorial_sq` (the form of [LLL82, (3.8)] proved here): `2^m ≤ (∏_{q ≤ m} q)²` for
  `m ≥ 289`, i.e. `∏_{q ≤ m} q ≥ e^{A m}` with `A = (log 2)/2`.
* `primorial_dvd_of_primes_dvd` ([LLL82, (3.7)]): if every prime `q ≤ m` divides `N`, then their
  product divides `N`.
* `smallPrime_spec`: for `N ≠ 0`, `p = smallPrime N` is prime, `p ∤ N`, every prime `q < p`
  divides `N`, and **`p ≤ max 289 (2 ⌊log₂ N⌋ + 2)`** ([LLL82, (3.9)] in the form
  `p ≤ (log |R|)/A + 2` with `A = (log 2)/2`, or `p ≤ 289`).
* `smallPrimeOps`: the number of operations of the search, `O((log N)²)` remainders.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534, Sect. 3.
-/

namespace ShortestVectorLIP.Factoring

/-! ### Trial division -/

/-- Primality by trial division: `2 ≤ q` and no `d ∈ [2, q)` divides `q`. -/
def primeTest (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range' 2 (q - 2)).all (fun d => q % d != 0)

theorem primeTest_iff (q : ℕ) : primeTest q = true ↔ q.Prime := by
  rw [Nat.prime_def_lt']
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm1 hm2 hdvd => ?_⟩
    exact h m ⟨hm1, by omega⟩ (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmod => ?_⟩
    exact h m hm.1 (by omega) (Nat.dvd_of_mod_eq_zero hmod)

/-! ### Chebyshev-type bounds -/

/-- The product of the primes up to `m` divides `N` if each of them does ([LLL82, (3.7)]). -/
theorem primorial_dvd_of_primes_dvd {N m : ℕ} (h : ∀ q, q.Prime → q ≤ m → q ∣ N) :
    primorial m ∣ N := by
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro a ha
    exact (Finset.mem_filter.1 ha).2.prime
  · intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    exact h a h2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 h1))

/-- `lcm(1, …, m) ≤ (∏_{q ≤ m} q) · m^{⌊√m⌋}`: in `lcm(1, …, m) = ∏_{q ≤ m} q^{⌊log_q m⌋}`, a
prime `q` with `q² > m` occurs to the first power, and each of the at most `⌊√m⌋` others
contributes at most `m`. -/
theorem lcmUpto_le_primorial_mul_pow_sqrt (m : ℕ) :
    Nat.lcmUpto m ≤ primorial m * m ^ Nat.sqrt m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.lcmUpto, primorial_zero]
  rw [Nat.lcmUpto_eq_prod_pow_log]
  have hfac : ∀ q ∈ Nat.primesLE m, q ^ Nat.log q m ≤ q * (if q * q ≤ m then m else 1) := by
    intro q hq
    have hq2 : 2 ≤ q := (Nat.prime_of_mem_primesLE hq).two_le
    split_ifs with hqq
    · exact (Nat.pow_log_le_self q hm.ne').trans (Nat.le_mul_of_pos_left m (by omega))
    · have hlog : Nat.log q m < 2 := Nat.log_lt_of_lt_pow hm.ne' (by rw [sq]; omega)
      rw [mul_one]
      calc q ^ Nat.log q m ≤ q ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
        _ = q := pow_one q
  calc ∏ q ∈ Nat.primesLE m, q ^ Nat.log q m
      ≤ ∏ q ∈ Nat.primesLE m, q * (if q * q ≤ m then m else 1) := Finset.prod_le_prod hfac
    _ = (∏ q ∈ Nat.primesLE m, q) * ∏ q ∈ Nat.primesLE m, (if q * q ≤ m then m else 1) :=
        Finset.prod_mul_distrib
    _ ≤ primorial m * m ^ Nat.sqrt m := by
        apply Nat.mul_le_mul
        · rfl
        · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          apply Nat.pow_le_pow_right hm
          calc ((Nat.primesLE m).filter (fun q => q * q ≤ m)).card
              ≤ (Finset.Icc 1 (Nat.sqrt m)).card := by
                apply Finset.card_le_card
                intro q hq
                obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
                have := (Nat.prime_of_mem_primesLE hq1).two_le
                exact Finset.mem_Icc.2 ⟨by omega, Nat.le_sqrt.2 hq2⟩
            _ = Nat.sqrt m := by simp

/-- `(s + 1)⁴ ≤ 2^s` for `s ≥ 17`. -/
theorem pow_four_le_two_pow (s : ℕ) (hs : 17 ≤ s) : (s + 1) ^ 4 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have h1 : (s + 1 + 1) ^ 4 ≤ 2 * (s + 1) ^ 4 := by
      have : (17 : ℕ) ≤ s := hs
      nlinarith [Nat.mul_le_mul this this, Nat.mul_le_mul (Nat.mul_le_mul this this) this]
    calc (s + 1 + 1) ^ 4 ≤ 2 * (s + 1) ^ 4 := h1
      _ ≤ 2 * 2 ^ s := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (s + 1) := by ring

/-- `m^{2⌊√m⌋} ≤ 2^m` for `m ≥ 289`: with `s = ⌊√m⌋ ≥ 17`, `m^{2s} < (s+1)^{4s} ≤ 2^{s²} ≤ 2^m`. -/
theorem pow_sqrt_sq_le_two_pow (m : ℕ) (hm : 289 ≤ m) : (m ^ Nat.sqrt m) ^ 2 ≤ 2 ^ m := by
  set s := Nat.sqrt m with hs
  have hs17 : 17 ≤ s := by
    rw [hs]
    exact Nat.le_sqrt.2 (by omega)
  have hlt : m < (s + 1) * (s + 1) := Nat.lt_succ_sqrt m
  have hle : s * s ≤ m := Nat.sqrt_le m
  calc (m ^ s) ^ 2 = m ^ (2 * s) := by ring
    _ ≤ ((s + 1) * (s + 1)) ^ (2 * s) := Nat.pow_le_pow_left hlt.le _
    _ = ((s + 1) ^ 4) ^ s := by rw [← sq, ← pow_mul, ← pow_mul]; ring_nf
    _ ≤ (2 ^ s) ^ s := Nat.pow_le_pow_left (pow_four_le_two_pow s hs17) s
    _ = 2 ^ (s * s) := by rw [← pow_mul]
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hle

/-- **A Chebyshev-type lower bound** (the form of [LLL82, (3.8)] proved here): for `m ≥ 289`,
`2^m ≤ (∏_{q ≤ m} q)²`, i.e. `∏_{q ≤ m} q ≥ e^{A m}` with `A = (log 2)/2`. -/
theorem two_pow_le_primorial_sq (m : ℕ) (hm : 289 ≤ m) : 2 ^ m ≤ primorial m ^ 2 := by
  have h1 : 2 ^ m ≤ primorial m * m ^ Nat.sqrt m :=
    (Chebyshev.two_pow_le_lcmUpto (by omega)).trans (lcmUpto_le_primorial_mul_pow_sqrt m)
  have h2 := pow_sqrt_sq_le_two_pow m hm
  have h3 : 2 ^ m * 2 ^ m ≤ primorial m ^ 2 * 2 ^ m := by
    calc 2 ^ m * 2 ^ m = (2 ^ m) ^ 2 := by ring
      _ ≤ (primorial m * m ^ Nat.sqrt m) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = primorial m ^ 2 * (m ^ Nat.sqrt m) ^ 2 := by ring
      _ ≤ primorial m ^ 2 * 2 ^ m := Nat.mul_le_mul_left _ h2
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

/-- If every prime `q ≤ m` divides `N ≠ 0` and `m ≥ 289`, then `2^m ≤ N²`. -/
theorem two_pow_le_sq_of_primes_dvd {N m : ℕ} (hN : N ≠ 0) (hm : 289 ≤ m)
    (h : ∀ q, q.Prime → q ≤ m → q ∣ N) : 2 ^ m ≤ N ^ 2 :=
  (two_pow_le_primorial_sq m hm).trans
    (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (primorial_dvd_of_primes_dvd h)) 2)

/-- If every prime `q ≤ m` divides `N ≠ 0`, then `m ≤ max 288 (2 ⌊log₂ N⌋ + 1)`. -/
theorem le_of_primes_dvd {N m : ℕ} (hN : N ≠ 0) (h : ∀ q, q.Prime → q ≤ m → q ∣ N) :
    m ≤ max 288 (2 * Nat.log 2 N + 1) := by
  by_contra hcon
  push Not at hcon
  have hm : 289 ≤ m := by omega
  have h1 := two_pow_le_sq_of_primes_dvd hN hm h
  have h2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h3 : N ^ 2 < 2 ^ (2 * Nat.log 2 N + 2) := by
    calc N ^ 2 < (2 ^ (Nat.log 2 N + 1)) ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
      _ = 2 ^ (2 * Nat.log 2 N + 2) := by ring
  have h4 : 2 ^ m < 2 ^ (2 * Nat.log 2 N + 2) := h1.trans_lt h3
  have h5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h4
  omega

/-! ### The search -/

/-- The search predicate: `q` is a prime not dividing `N`. -/
def primeSearchPred (N q : ℕ) : Bool := primeTest q && N % q != 0

/-- The fuel of the search: `max 289 (2 ⌊log₂ N⌋ + 2)`. -/
def primeSearchBound (N : ℕ) : ℕ := max 289 (2 * Nat.log 2 N + 2)

/-- **The smallest prime not dividing `N`** ([LLL82, (3.5), second step]): the first `q` among
`2, …, primeSearchBound N + 1` that is prime and does not divide `N` (`0` if there is none, which
happens only for `N = 0`). -/
def smallPrime (N : ℕ) : ℕ :=
  ((List.range' 2 (primeSearchBound N)).find? (primeSearchPred N)).getD 0

theorem primeSearchPred_iff (N q : ℕ) : primeSearchPred N q = true ↔ q.Prime ∧ ¬ q ∣ N := by
  simp only [primeSearchPred, Bool.and_eq_true, primeTest_iff, bne_iff_ne, ne_eq,
    Nat.dvd_iff_mod_eq_zero]

/-- There is a prime `q ≤ primeSearchBound N` not dividing `N ≠ 0`. -/
theorem exists_prime_not_dvd_le {N : ℕ} (hN : N ≠ 0) :
    ∃ q, q.Prime ∧ ¬ q ∣ N ∧ q ≤ primeSearchBound N := by
  by_contra hcon
  push Not at hcon
  have h : ∀ q, q.Prime → q ≤ primeSearchBound N → q ∣ N := by
    intro q hq hle
    by_contra hd
    exact absurd (hcon q hq hd) (not_lt.2 hle)
  have := le_of_primes_dvd hN h
  unfold primeSearchBound at this
  omega

/-- **Specification of `smallPrime`** ([LLL82, (3.5), (3.7)–(3.9)]): for `N ≠ 0`, `p = smallPrime N`
is prime, does not divide `N`, every smaller prime divides `N`, and
`p ≤ max 289 (2 ⌊log₂ N⌋ + 2)`. -/
theorem smallPrime_spec {N : ℕ} (hN : N ≠ 0) :
    (smallPrime N).Prime ∧ ¬ smallPrime N ∣ N ∧ (∀ q, q.Prime → q < smallPrime N → q ∣ N) ∧
      smallPrime N ≤ max 289 (2 * Nat.log 2 N + 2) := by
  obtain ⟨q, hq, hqN, hqle⟩ := exists_prime_not_dvd_le hN
  have hq2 := hq.two_le
  have hmem : q ∈ List.range' 2 (primeSearchBound N) := by
    rw [List.mem_range'_1]
    omega
  have hsome : ((List.range' 2 (primeSearchBound N)).find? (primeSearchPred N)).isSome := by
    rw [List.find?_isSome]
    exact ⟨q, hmem, (primeSearchPred_iff N q).2 ⟨hq, hqN⟩⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hsome
  have hsp : smallPrime N = p := by
    rw [smallPrime, hp, Option.getD_some]
  rw [List.find?_eq_some_iff_getElem] at hp
  obtain ⟨hpp, i, hi, hip, hmin⟩ := hp
  rw [List.getElem_range'] at hip
  obtain ⟨hpprime, hpN⟩ := (primeSearchPred_iff N p).1 hpp
  have hmin' : ∀ q, q.Prime → q < p → q ∣ N := by
    intro r hr hrp
    have hr2 := hr.two_le
    have hj : r - 2 < i := by omega
    have := hmin (r - 2) hj
    rw [List.getElem_range'] at this
    have hr' : 2 + 1 * (r - 2) = r := by omega
    rw [hr'] at this
    by_contra hrN
    have := (primeSearchPred_iff N r).2 ⟨hr, hrN⟩
    simp_all
  refine ⟨hsp ▸ hpprime, hsp ▸ hpN, hsp ▸ hmin', ?_⟩
  rw [hsp]
  have hle : ∀ q, q.Prime → q ≤ p - 1 → q ∣ N := fun r hr hrle =>
    hmin' r hr (by have := hpprime.two_le; omega)
  have := le_of_primes_dvd hN hle
  omega

/-- Operation count of `smallPrime N`: at most `B = primeSearchBound N` candidates `q ≤ B + 1`,
each a trial division (at most `q` remainders) and one remainder of `N`. -/
def smallPrimeOps (N : ℕ) : ℕ := primeSearchBound N * (primeSearchBound N + 3)

/-- The operation count is `O((log N)²)`: at most `(2 ⌊log₂ N⌋ + 292)²`. -/
theorem smallPrimeOps_le (N : ℕ) : smallPrimeOps N ≤ (2 * Nat.log 2 N + 292) ^ 2 := by
  unfold smallPrimeOps primeSearchBound
  have h : max 289 (2 * Nat.log 2 N + 2) ≤ 2 * Nat.log 2 N + 289 := by omega
  calc max 289 (2 * Nat.log 2 N + 2) * (max 289 (2 * Nat.log 2 N + 2) + 3)
      ≤ (2 * Nat.log 2 N + 289) * (2 * Nat.log 2 N + 289 + 3) := Nat.mul_le_mul h (by omega)
    _ ≤ (2 * Nat.log 2 N + 292) ^ 2 := by nlinarith

end ShortestVectorLIP.Factoring
