import ShortestVectorLIP.Factoring.Calls
import ShortestVectorLIP.Factoring.Correct
import ShortestVectorLIP.LLL.Bounds

/-!
# Sizes of the calls made by algorithm (3.5) of [LLL82]

A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
coefficients*, Math. Ann. 261 (1982) 515–534, §3.

For a primitive `f ∈ ℤ[X]` (the coefficient list `f`, of length `L`) of degree `n > 0`, with
`λ = ⌊log₂ ‖f‖₁⌋`, this file proves that every call recorded in `calls35 f`
(`ShortestVectorLIP.Factoring.Calls`) satisfies the explicit bounds `CallBound n λ L`, bounds the
number of calls of each kind, and shows that the bounds are polynomials of the shape of [LLL82].
All bounds of `Calls.lean` hold as stated; none of its constants had to be changed.

## Main results

* `calls35_bound`: `∀ c ∈ calls35 f, CallBound n λ L c`.
* The numbers of calls (kinds: the Boolean tests `LLLCall.isResultant`, …, `LLLCall.isDivExact`;
  all counts are collected in `sz_calls35_count`): `calls35_countP_resultant` (`≤ 2`),
  `calls35_countP_sqf`, `calls35_countP_prime`, `calls35_countP_berl` (`≤ 1` each),
  `calls35_countP_hensel` (`≤ n`), `calls35_countP_lll` (`≤ n (⌊log₂ n⌋ + 1)`),
  `calls35_countP_gcd` (`≤ n²`), `calls35_countP_divExact` (`≤ n + 2n²`), and in total
  `calls35_length_le`: `(calls35 f).length ≤ 5 (n + 1)²`.
* The shape, with `N = n + λ + 1`: `coeffBits_le_add` (`≤ N`), `primeArgBits_le_sq` (`≤ 5N²`),
  `pBound_le_sq` (`≤ 301N²`), `kBound_le_sq` (`≤ 8N²`), `pkBits_le_sq` (`≤ 18N²`),
  `rowBits_le_cube` (`≤ 19N³`), `gcdBits_le_cube` (`≤ 21N³`), `lllBits_le_cube` (`≤ 160N³`); and
  the finer forms `kBound_le_mul`, `pkBits_le_mul` (`≤ 17 (n + 1) N`), `rowBits_le_mul`,
  `gcdBits_le_mul` and `lllBits_le_mul` (`≤ 152 (n + 1)² N`). So the integers stored by the
  reduction algorithm have `O(n³ + n² log ‖f‖₁)` bits, the shape of [LLL82, (3.4), (3.6)] (stated
  there with the Euclidean length `|f|`; `|f| ≤ ‖f‖₁ ≤ √(n + 1) |f|`).

## How the bounds follow

* **Divisors of `f`** ([LLL82, proof of (3.6)]: "Since `f₂` divides `f`, Mignotte's theorem …
  implies that `log|f₂| = O(n + log|f|)`"): a divisor `g ∣ f` has coefficients at most
  `2^n ‖f‖₁ < 2^{n+λ+1}` (`natAbs_coeff_le_of_dvd`), so its entries have at most
  `coeffBits n λ = n + λ` bits (`sz_coeffBits`; the entries of a list are coefficients of the
  polynomial it represents, trailing zeros included), and `|g|² ≤ C(2n, n) |f|² ≤ 4^n ‖f‖₁²`
  (`polyNormSq_le_of_dvd`). The divisors occurring are `f₀` and `g` of the first step
  (`sqfDecomp_spec`), every `f₂` of the third step (`Inv35`), the outputs `±h₀` of (3.3)
  (`alg33_spec`), the factors found (`factorSqf_spec`) and the cofactors of the trial divisions.
* **Lengths**: `f₂` and the trial cofactors only shrink (`length_divExactZ_le`); `f₀` has
  `sqfDeg f + 1 ≤ n + 1` entries; the outputs of (3.1) are trimmed, hence not longer than `f₂`
  (`sz_alg33_length_le`); the modular factors have at most `n + 1` entries
  (`berlekamp_factor_length_le`, kept by the deletions). `SzInv` carries this along the third
  step.
* **The prime** ([LLL82, proof of (3.6), (3.7)–(3.9)]): `|R(f₀, f₀′)| ≤ n^n ‖f₀‖₁^{2n−1}`
  (`discrResAbs_le`) `≤ 2^{n²} (2^{2n+λ+1})^{2n} = 2^{primeArgBits n λ}`, as
  `‖f₀‖₁ ≤ (n + 1) 2^n ‖f‖₁`; then `p ≤ max 289 (2 ⌊log₂ |R(f₀, f₀′)|⌋ + 2) ≤ pBound n λ`
  (`smallPrime_spec`). Because of `n^n ≤ 2^{n²}`, `pBound` is `O(n² + nλ)`, coarser than the
  `O(n log n + nλ)` of (3.9); it enters the other bounds only through `⌊log₂ p⌋`.
* **`k` and `p^k`** ([LLL82, proof of (3.4)]): `B = bound33 n₂ |f₂|²`, the square of the
  right-hand side of the inequality of (3.3), is at most
  `2^{n²} · 4^{n²} · (2^{2n+2λ+2})^{2n} = 2^{7n² + 4nλ + 4n}`, so
  `k ≤ ⌊log₂ B⌋ + 1 ≤ kBound n λ` (`leastK_spec`); and by the minimality of `k`,
  `p^{k−1} ≤ (p^{k−1})^{2l} ≤ B` ("`p^{k−1} ≤ p^{(k−1)l} ≤ …`"), so `p^k ≤ p B` and
  `⌊log₂ p^k⌋ ≤ pkBits n λ`.
* **The reductions** ([LLL82, (3.2)]: "We apply (1.26) with `m + 1` in the role of `n`"): the
  entries of `latBasis` are `p^k`, `0` or entries of the Hensel lift in `[0, p^k)`
  (`henselLift_bounds`), so `B = maxNormSq ≤ (m + 1) p^{2k}`, and with `m + 1 ≤ n` (`mSeq_spec`)
  every integer stored at the start of every pass is below
  `2^{4(m+1)(⌊log₂ B⌋+1)} ≤ 2^{lllBits n λ}` (`LLL.iRun_storedBound`,
  `LLL.natAbs_lt_of_storedBound`).
* **The `gcdF` calls** (when (2.15) holds): by (2.16) (`prop_2_16`) the rows `b_1, …, b_t`
  satisfy (2.17); as `|f₂| ≥ 1` and `l ≤ n₂`, this gives `|b_j|² < p^{2k}`, so their entries are
  below `p^k` (`sz_rows`; better than the `p^{kl}` behind `rowBits`). The running gcd is the
  monic gcd over `ℚ` of a nonempty prefix, a monic divisor `D` of a nonzero row `b`;
  `D = P / lc(P)` for the primitive `P ∈ ℤ[X]` obtained by clearing denominators and removing
  the content, `P ∣ b` by Gauss's lemma, so the numerators and denominators of `D` are at most
  Mignotte's `2^m ‖b‖₁ ≤ 2^m (m + 1) p^k` (`sz_rat_coeff_le`).
* **The Hensel lifts**: the inputs are `f₂`, the lift `h` of a modular factor (entries in
  `[0, p)`, at most `n + 1` of them) and `henselCofactor` (entries in `[0, p)`, not longer than
  `f₂`).
* **The counts**: at most `deg f₀ ≤ n` passes of the third step; per pass one Hensel lift, one
  exact division, `|mSeq| = ⌊log₂ ⌊(n₂ − 1)/l⌋⌋ + 1 ≤ ⌊log₂ n⌋ + 1` reductions, and `gcdF` calls
  only for the first value of `m` that succeeds (the stopping rule of `calls31Seq`), at most
  `m + 1 ≤ n` of them; the trial divisions make at most `2 deg(cofactor) ≤ 2n` exact divisions
  per factor of `f₀`, of which there are at most `deg f₀ ≤ n`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.Factoring

open Polynomial

/-! ### Kinds of calls -/

namespace LLLCall

/-- The call is `discrResAbs`. -/
def isResultant : LLLCall → Bool
  | .resultant _ => true
  | _ => false

/-- The call is `sqfDecomp`. -/
def isSqf : LLLCall → Bool
  | .sqf _ => true
  | _ => false

/-- The call is `smallPrime`. -/
def isPrime : LLLCall → Bool
  | .prime _ => true
  | _ => false

/-- The call is Berlekamp's algorithm. -/
def isBerl : LLLCall → Bool
  | .berl _ _ => true
  | _ => false

/-- The call is a Hensel lift. -/
def isHensel : LLLCall → Bool
  | .hensel _ _ _ _ _ => true
  | _ => false

/-- The call is a basis reduction. -/
def isLll : LLLCall → Bool
  | .lll _ _ => true
  | _ => false

/-- The call is `gcdF`. -/
def isGcd : LLLCall → Bool
  | .gcd _ _ => true
  | _ => false

/-- The call is `divExactZ`. -/
def isDivExact : LLLCall → Bool
  | .divExact _ _ => true
  | _ => false

end LLLCall

/-- Every call has exactly one kind: the length of a list of calls is the sum of the counts. -/
theorem sz_length_eq_sum_countP (l : List LLLCall) :
    l.length = l.countP LLLCall.isResultant + l.countP LLLCall.isSqf + l.countP LLLCall.isPrime +
      l.countP LLLCall.isBerl + l.countP LLLCall.isHensel + l.countP LLLCall.isLll +
      l.countP LLLCall.isGcd + l.countP LLLCall.isDivExact := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.length_cons, List.countP_cons]
    cases c <;> simp [LLLCall.isResultant, LLLCall.isSqf, LLLCall.isPrime, LLLCall.isBerl,
      LLLCall.isHensel, LLLCall.isLll, LLLCall.isGcd, LLLCall.isDivExact] <;> omega

/-! ### Arithmetic of bit lengths -/

/-- `⌊log₂ y⌋ ≤ e` for `y < 2^{e+1}`. -/
theorem sz_log_le_of_lt {y e : ℕ} (h : y < 2 ^ (e + 1)) : Nat.log 2 y ≤ e := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow hy.ne' h)

/-- `⌊log₂ y⌋ ≤ e` for `y ≤ 2^e`. -/
theorem sz_log_le_of_le {y e : ℕ} (h : y ≤ 2 ^ e) : Nat.log 2 y ≤ e :=
  (Nat.log_mono_right h).trans (Nat.log_pow (by norm_num) e).le

/-- `y < 2^{⌊log₂ y⌋ + 1}`. -/
theorem sz_lt_pow_log (y : ℕ) : y < 2 ^ (Nat.log 2 y + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) y

/-- `⌊log₂ (ab)⌋ ≤ ⌊log₂ a⌋ + ⌊log₂ b⌋ + 1`. -/
theorem sz_log_mul_le (a b : ℕ) : Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  apply sz_log_le_of_lt
  calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
        mul_lt_mul'' (sz_lt_pow_log a) (sz_lt_pow_log b) (Nat.zero_le _) (Nat.zero_le _)
    _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 1 + 1) := by
        rw [← pow_add]
        congr 1
        omega

/-- `⌊log₂ a²⌋ ≤ 2 ⌊log₂ a⌋ + 1`. -/
theorem sz_log_sq_le (a : ℕ) : Nat.log 2 (a ^ 2) ≤ 2 * Nat.log 2 a + 1 := by
  apply sz_log_le_of_lt
  calc a ^ 2 < (2 ^ (Nat.log 2 a + 1)) ^ 2 := Nat.pow_lt_pow_left (sz_lt_pow_log a) (by norm_num)
    _ = 2 ^ (2 * Nat.log 2 a + 1 + 1) := by
        rw [← pow_mul]
        congr 1
        ring

/-! ### Divisors of `f` -/

/-- Sums of absolute values of coefficients of `toPoly f` are at most `‖f‖₁`. -/
theorem sz_sum_coeff_le_normOne (f : List ℤ) (N : ℕ) :
    ∑ i ∈ Finset.range N, ((toPoly f).coeff i).natAbs ≤ normOne f := by
  have h := sum_range_natAbs_getD_le_normOne f N
  simp only [coeff_toPoly]
  exact h

/-- Every entry of a list is a coefficient of the polynomial it represents. -/
theorem sz_exists_coeff_eq {R : Type*} [Semiring R] {l : List R} {a : R} (ha : a ∈ l) :
    ∃ i, (toPoly l).coeff i = a := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact ⟨i, by rw [coeff_toPoly, List.getD_eq_getElem _ _ hi]⟩

/-- **Mignotte's bound for the divisors of `f`** ([LLL82, proof of (3.6)]): the coefficients of
`g ∣ f` are at most `2^n ‖f‖₁`. -/
theorem sz_natAbs_coeff_le {f g : List ℤ} (hf0 : toPoly f ≠ 0) (hg : toPoly g ∣ toPoly f)
    (i : ℕ) : ((toPoly g).coeff i).natAbs ≤ 2 ^ deg f * normOne f := by
  refine (natAbs_coeff_le_of_dvd hf0 hg i).trans (Nat.mul_le_mul ?_ (sz_sum_coeff_le_normOne f _))
  exact Nat.pow_le_pow_right (by norm_num) (by rw [deg_eq]; exact natDegree_le_of_dvd hg hf0)

/-- The entries of a divisor `g ∣ f` are at most `2^n ‖f‖₁`. -/
theorem sz_natAbs_le {f g : List ℤ} (hf0 : toPoly f ≠ 0) (hg : toPoly g ∣ toPoly f) {a : ℤ}
    (ha : a ∈ g) : a.natAbs ≤ 2 ^ deg f * normOne f := by
  obtain ⟨i, rfl⟩ := sz_exists_coeff_eq ha
  exact sz_natAbs_coeff_le hf0 hg i

/-- **The entries of a divisor of `f` have at most `coeffBits n λ = n + λ` bits.** -/
theorem sz_coeffBits {f g : List ℤ} (hf0 : toPoly f ≠ 0) (hg : toPoly g ∣ toPoly f) :
    ∀ a ∈ g, Nat.log 2 a.natAbs ≤ coeffBits (deg f) (Nat.log 2 (normOne f)) := by
  intro a ha
  apply sz_log_le_of_lt
  calc a.natAbs ≤ 2 ^ deg f * normOne f := sz_natAbs_le hf0 hg ha
    _ < 2 ^ deg f * 2 ^ (Nat.log 2 (normOne f) + 1) :=
        (Nat.mul_lt_mul_left (by positivity)).2 (sz_lt_pow_log _)
    _ = 2 ^ (coeffBits (deg f) (Nat.log 2 (normOne f)) + 1) := by
        rw [← pow_add, coeffBits, Nat.add_assoc]

/-- `|l|² ≤ ‖l‖₁²`. -/
theorem sz_listNormSq_le_sq (l : List ℤ) : listNormSq l ≤ normOne l ^ 2 := by
  induction l with
  | nil => simp [listNormSq, normOne]
  | cons a l ih =>
    simp only [listNormSq, normOne, List.map_cons, List.sum_cons] at ih ⊢
    have e : (a.natAbs + (l.map Int.natAbs).sum) ^ 2 = a.natAbs ^ 2 +
        2 * a.natAbs * (l.map Int.natAbs).sum + (l.map Int.natAbs).sum ^ 2 := by ring
    rw [e]
    omega

/-- **`|g|² ≤ 4^n ‖f‖₁²` for `g ∣ f`** (Mignotte in LLL82's form, `polyNormSq_le_of_dvd`, and
`C(2n, n) ≤ 4^n`). -/
theorem sz_listNormSq_le {f g : List ℤ} (hf0 : toPoly f ≠ 0) (hg : toPoly g ∣ toPoly f) :
    listNormSq g ≤ 4 ^ deg f * normOne f ^ 2 := by
  rw [listNormSq_eq]
  have h1 := polyNormSq_le_of_dvd hf0 hg (m := deg f)
    (by rw [deg_eq]; exact natDegree_le_of_dvd hg hf0)
  have h2 : (2 * deg f).choose (deg f) ≤ 4 ^ deg f := by
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.centralBinom_le_four_pow _
  have h3 : polyNormSq (toPoly f) ≤ normOne f ^ 2 := by
    rw [← listNormSq_eq]
    exact sz_listNormSq_le_sq f
  exact h1.trans (Nat.mul_le_mul h2 h3)

/-- `‖l‖₁ ≤ (length of l) · B` when every entry is at most `B`. -/
theorem sz_normOne_le_length_mul (l : List ℤ) (B : ℕ) (h : ∀ a ∈ l, a.natAbs ≤ B) :
    normOne l ≤ l.length * B := by
  unfold normOne
  have := List.sum_le_length_nsmul (l.map Int.natAbs) B (fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha)
  simpa using this

/-- `‖g‖₁ ≤ 2^{2n + λ + 1}` for a divisor `g ∣ f` with at most `n + 1` entries. -/
theorem sz_normOne_le {f g : List ℤ} (hf0 : toPoly f ≠ 0) (hg : toPoly g ∣ toPoly f)
    (hglen : g.length ≤ deg f + 1) :
    normOne g ≤ 2 ^ (2 * deg f + Nat.log 2 (normOne f) + 1) := by
  calc normOne g ≤ g.length * (2 ^ deg f * normOne f) :=
        sz_normOne_le_length_mul g _ (fun a ha => sz_natAbs_le hf0 hg ha)
    _ ≤ 2 ^ deg f * (2 ^ deg f * 2 ^ (Nat.log 2 (normOne f) + 1)) :=
        Nat.mul_le_mul (hglen.trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))
          (Nat.mul_le_mul_left _ (sz_lt_pow_log _).le)
    _ = 2 ^ (2 * deg f + Nat.log 2 (normOne f) + 1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring

/-! ### The prime, `k` and `p^k` -/

/-- **The argument of `smallPrime`** ([LLL82, proof of (3.6)]):
`|R(g, g′)| ≤ n^n ‖g‖₁^{2n−1} ≤ 2^{primeArgBits n λ}` for `deg g ≤ n` and `‖g‖₁ ≤ 2^{2n+λ+1}`. -/
theorem sz_discr_le {g : List ℤ} {n lam : ℕ} (hn : 1 ≤ n) (hgn : deg g ≤ n)
    (hnorm : normOne g ≤ 2 ^ (2 * n + lam + 1)) :
    discrResAbs g ≤ 2 ^ primeArgBits n lam := by
  refine (discrResAbs_le g).trans ?_
  have e1 : deg g ^ deg g ≤ 2 ^ (n * n) := by
    calc deg g ^ deg g ≤ n ^ deg g := Nat.pow_le_pow_left hgn _
      _ ≤ n ^ n := Nat.pow_le_pow_right (by omega) hgn
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (n * n) := by rw [← pow_mul]
  have e2 : normOne g ^ (2 * deg g - 1) ≤ 2 ^ ((2 * n + lam + 1) * (2 * n)) := by
    calc normOne g ^ (2 * deg g - 1) ≤ (2 ^ (2 * n + lam + 1)) ^ (2 * deg g - 1) :=
          Nat.pow_le_pow_left hnorm _
      _ ≤ (2 ^ (2 * n + lam + 1)) ^ (2 * n) := Nat.pow_le_pow_right (by positivity) (by omega)
      _ = 2 ^ ((2 * n + lam + 1) * (2 * n)) := by rw [← pow_mul]
  calc deg g ^ deg g * normOne g ^ (2 * deg g - 1)
      ≤ 2 ^ (n * n) * 2 ^ ((2 * n + lam + 1) * (2 * n)) := Nat.mul_le_mul e1 e2
    _ = 2 ^ primeArgBits n lam := by
        rw [← pow_add, primeArgBits]
        congr 1
        ring

/-- **The prime** ([LLL82, (3.9)]): `p ≤ max 289 (2 ⌊log₂ N⌋ + 2) ≤ pBound n λ`. -/
theorem sz_smallPrime_le {N n lam : ℕ} (hN : N ≠ 0) (h : N ≤ 2 ^ primeArgBits n lam) :
    smallPrime N ≤ pBound n lam := by
  have h1 := (smallPrime_spec hN).2.2.2
  have h2 : Nat.log 2 N ≤ primeArgBits n lam := sz_log_le_of_le h
  unfold pBound
  unfold primeArgBits at h2
  have e : 4 * n * lam = 2 * (2 * n * lam) := by ring
  have h3 : max 289 (2 * Nat.log 2 N + 2) ≤ 291 + 10 * n ^ 2 + 4 * n * lam + 4 * n := by
    apply max_le <;> omega
  omega

/-- `1 ≤ bound33 n F` for `F ≥ 1`. -/
theorem sz_bound33_pos {n F : ℕ} (hF : 1 ≤ F) : 1 ≤ bound33 n F := by
  unfold bound33
  have h1 : 1 ≤ 2 ^ ((n - 1) * n) := Nat.one_le_two_pow
  have h2 : 1 ≤ (2 * (n - 1)).choose (n - 1) ^ n :=
    Nat.one_le_pow _ _ (Nat.choose_pos (by omega))
  have h3 : 1 ≤ F ^ (2 * n - 1) := Nat.one_le_pow _ _ hF
  calc 1 = 1 * 1 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

/-- **The right-hand side of (3.3)**: `bound33 n₂ F ≤ 2^{7n² + 4nλ + 4n}` for `n₂ ≤ n`,
`F ≤ 4^n S²` and `S < 2^{λ+1}`. -/
theorem sz_bound33_le {n₂ n F S lam : ℕ} (hn₂ : n₂ ≤ n) (hF : F ≤ 4 ^ n * S ^ 2)
    (hS : S < 2 ^ (lam + 1)) :
    bound33 n₂ F ≤ 2 ^ (7 * n ^ 2 + 4 * n * lam + 4 * n) := by
  unfold bound33
  have e1 : 2 ^ ((n₂ - 1) * n₂) ≤ 2 ^ (n * n) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) hn₂)
  have e2 : (2 * (n₂ - 1)).choose (n₂ - 1) ^ n₂ ≤ 2 ^ (2 * n * n) := by
    have c1 : (2 * (n₂ - 1)).choose (n₂ - 1) ≤ 2 ^ (2 * n) := by
      rw [← Nat.centralBinom_eq_two_mul_choose]
      calc (n₂ - 1).centralBinom ≤ 4 ^ (n₂ - 1) := Nat.centralBinom_le_four_pow _
        _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    calc (2 * (n₂ - 1)).choose (n₂ - 1) ^ n₂ ≤ (2 ^ (2 * n)) ^ n₂ := Nat.pow_le_pow_left c1 _
      _ ≤ (2 ^ (2 * n)) ^ n := Nat.pow_le_pow_right (by positivity) hn₂
      _ = 2 ^ (2 * n * n) := by rw [← pow_mul]
  have e3 : F ^ (2 * n₂ - 1) ≤ 2 ^ ((2 * n + 2 * lam + 2) * (2 * n)) := by
    have c1 : F ≤ 2 ^ (2 * n + 2 * lam + 2) := by
      calc F ≤ 4 ^ n * S ^ 2 := hF
        _ ≤ 2 ^ (2 * n) * (2 ^ (lam + 1)) ^ 2 :=
            Nat.mul_le_mul (le_of_eq (by rw [pow_mul]; norm_num)) (Nat.pow_le_pow_left hS.le 2)
        _ = 2 ^ (2 * n + 2 * lam + 2) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            ring
    calc F ^ (2 * n₂ - 1) ≤ (2 ^ (2 * n + 2 * lam + 2)) ^ (2 * n₂ - 1) :=
          Nat.pow_le_pow_left c1 _
      _ ≤ (2 ^ (2 * n + 2 * lam + 2)) ^ (2 * n) := Nat.pow_le_pow_right (by positivity) (by omega)
      _ = 2 ^ ((2 * n + 2 * lam + 2) * (2 * n)) := by rw [← pow_mul]
  calc 2 ^ ((n₂ - 1) * n₂) * (2 * (n₂ - 1)).choose (n₂ - 1) ^ n₂ * F ^ (2 * n₂ - 1)
      ≤ 2 ^ (n * n) * 2 ^ (2 * n * n) * 2 ^ ((2 * n + 2 * lam + 2) * (2 * n)) :=
        Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3
    _ = 2 ^ (7 * n ^ 2 + 4 * n * lam + 4 * n) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring

/-- **The exponent `k` of (3.3)**: `k ≤ ⌊log₂ B⌋ + 1 ≤ kBound n λ`. -/
theorem sz_leastK_le {p l B n lam : ℕ} (hp : 2 ≤ p) (hl : 1 ≤ l)
    (hB : B ≤ 2 ^ (7 * n ^ 2 + 4 * n * lam + 4 * n)) : leastK p l B ≤ kBound n lam := by
  have h1 := (leastK_spec hp hl B).2.2.2
  have h2 := sz_log_le_of_le hB
  unfold kBound
  omega

/-- **`p^k ≤ p B`** ([LLL82, proof of (3.4)]: `p^{k−1} ≤ p^{(k−1)l} ≤ B` by the minimality of
`k`). -/
theorem sz_pow_leastK_le {p l B : ℕ} (hp : 2 ≤ p) (hl : 1 ≤ l) (hB : 1 ≤ B) :
    p ^ leastK p l B ≤ p * B := by
  obtain ⟨hk1, -, hmin, -⟩ := leastK_spec hp hl B
  rcases Nat.lt_or_ge (leastK p l B) 2 with hk | hk
  · have e : leastK p l B = 1 := by omega
    rw [e, pow_one]
    exact Nat.le_mul_of_pos_right p hB
  · have h1 := not_lt.1 (hmin (leastK p l B - 1) (by omega) (by omega))
    have h2 : p ^ (leastK p l B - 1) ≤ (p ^ (leastK p l B - 1)) ^ (2 * l) :=
      Nat.le_self_pow (by omega) _
    calc p ^ leastK p l B = p * p ^ (leastK p l B - 1) := by
          rw [← pow_succ']
          congr 1
          omega
      _ ≤ p * B := Nat.mul_le_mul_left _ (h2.trans h1)

/-- **`⌊log₂ p^k⌋ ≤ pkBits n λ`**, from `p^k ≤ p B`. -/
theorem sz_pkBits {p l B n lam : ℕ} (hp : 2 ≤ p) (hl : 1 ≤ l) (hB1 : 1 ≤ B)
    (hpB : p ≤ pBound n lam) (hB : B ≤ 2 ^ (7 * n ^ 2 + 4 * n * lam + 4 * n)) :
    Nat.log 2 (p ^ leastK p l B) ≤ pkBits n lam := by
  have h1 := Nat.log_mono_right (b := 2) (sz_pow_leastK_le hp hl hB1)
  have h2 := sz_log_mul_le p B
  have h3 : Nat.log 2 p ≤ Nat.log 2 (pBound n lam) := Nat.log_mono_right hpB
  have h4 : Nat.log 2 B ≤ 7 * n ^ 2 + 4 * n * lam + 4 * n := sz_log_le_of_le hB
  unfold pkBits
  omega

/-- The exponent of (1.26) for a basis of dimension `m + 1 ≤ n` whose squared rows are at most
`(m + 1) Q²`, with `⌊log₂ Q⌋ ≤ pkBits n λ`: `4 (m + 1) (⌊log₂ B⌋ + 1) ≤ lllBits n λ`. -/
theorem sz_lllBits {m n lam B Q : ℕ} (hmn : m + 1 ≤ n) (hB : B ≤ (m + 1) * Q ^ 2)
    (hQ : Nat.log 2 Q ≤ pkBits n lam) :
    4 * (m + 1) * (Nat.log 2 B + 1) ≤ lllBits n lam := by
  have h1 : Nat.log 2 B ≤ Nat.log 2 n + 2 * pkBits n lam + 2 := by
    have a1 := Nat.log_mono_right (b := 2) hB
    have a2 := sz_log_mul_le (m + 1) (Q ^ 2)
    have a3 := sz_log_sq_le Q
    have a4 : Nat.log 2 (m + 1) ≤ Nat.log 2 n := Nat.log_mono_right hmn
    omega
  unfold lllBits
  exact Nat.mul_le_mul (by omega) (by omega)

/-- Numbers at most `2^m (m + 1) P`, with `m + 1 ≤ n` and `⌊log₂ P⌋ ≤ pkBits n λ`, have at most
`gcdBits n λ` bits. -/
theorem sz_gcdBits {m n lam P x : ℕ} (hmn : m + 1 ≤ n) (hP : Nat.log 2 P ≤ pkBits n lam)
    (hx : x ≤ 2 ^ m * ((m + 1) * P)) : Nat.log 2 x ≤ gcdBits n lam := by
  have h1 : x < 2 ^ (2 * m + Nat.log 2 P + 1) := by
    calc x ≤ 2 ^ m * ((m + 1) * P) := hx
      _ ≤ 2 ^ m * (2 ^ m * P) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self))
      _ < 2 ^ m * (2 ^ m * 2 ^ (Nat.log 2 P + 1)) :=
          (Nat.mul_lt_mul_left (by positivity)).2 ((Nat.mul_lt_mul_left (by positivity)).2
            (sz_lt_pow_log P))
      _ = 2 ^ (2 * m + Nat.log 2 P + 1) := by
          rw [← pow_add, ← pow_add]
          congr 1
          ring
  have h2 := sz_log_le_of_lt h1
  have h3 : pkBits n lam ≤ n * (pkBits n lam + 1) := by
    calc pkBits n lam ≤ 1 * (pkBits n lam + 1) := by omega
      _ ≤ n * (pkBits n lam + 1) := Nat.mul_le_mul_right _ (by omega)
  unfold gcdBits rowBits
  omega

/-- Numbers at most `P`, with `⌊log₂ P⌋ ≤ pkBits n λ`, have at most `rowBits n λ` bits. -/
theorem sz_rowBits {n lam P x : ℕ} (hn : 1 ≤ n) (hP : Nat.log 2 P ≤ pkBits n lam) (hx : x ≤ P) :
    Nat.log 2 x ≤ rowBits n lam := by
  have h1 := Nat.log_mono_right (b := 2) hx
  have h3 : pkBits n lam ≤ n * (pkBits n lam + 1) := by
    calc pkBits n lam ≤ 1 * (pkBits n lam + 1) := by omega
      _ ≤ n * (pkBits n lam + 1) := Nat.mul_le_mul_right _ hn
  unfold rowBits
  omega

/-! ### Structure of algorithms (3.1), (3.3) and of the third step -/

/-- Algorithm (3.1), unfolded. -/
theorem sz_alg31_eq (p k : ℕ) (f h : List ℤ) (m : ℕ) :
    alg31 p k f h m = if test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h))
        (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m)) 0 = true then
      some (gcdPrim (firstRows (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m))
        (lastIdx (test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h))
          (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m))) (m + 1))))
    else none := rfl

/-- Algorithm (3.1) succeeds iff the test (2.15) holds for `b_1`. -/
theorem sz_alg31_isSome (p k : ℕ) (f h : List ℤ) (m : ℕ) :
    (alg31 p k f h m).isSome = test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h))
      (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m)) 0 := by
  rw [sz_alg31_eq]
  cases test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h))
    (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m)) 0 <;> rfl

/-- The output of algorithm (3.1) is trimmed. -/
theorem sz_alg31_trim {p k : ℕ} {f h : List ℤ} {m : ℕ} {r : List ℤ}
    (hr : alg31 p k f h m = some r) : trim r = r := by
  rw [sz_alg31_eq] at hr
  by_cases hc : test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h))
      (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m)) 0 = true
  · rw [ite_eq_left hc, Option.some.injEq] at hr
    rw [← hr, gcdPrim, trim_trim]
  · rw [ite_eq_right hc] at hr
    exact absurd hr (Option.some_ne_none r).symm

/-- The output of algorithm (3.3) is `f` or a trimmed list (an output of (3.1)). -/
theorem sz_alg33_cases (p : ℕ) [Fact p.Prime] (f h : List ℤ) :
    alg33 p f h = f ∨ trim (alg33 p f h) = alg33 p f h := by
  by_cases hl : deg h = deg f
  · left
    rw [alg33, ite_eq_left hl]
  · rw [alg33, ite_eq_right hl]
    dsimp only
    generalize leastK p (deg h) (bound33 (deg f) (listNormSq f)) = k
    generalize (henselLift p f h (henselCofactor p f h) k).1 = Hl
    cases hfs : (mSeq (deg f) (deg h)).findSome? (fun m => alg31 p k f Hl m) with
    | none =>
      left
      rfl
    | some r =>
      right
      obtain ⟨m, -, hmr⟩ := List.exists_of_findSome?_eq_some hfs
      rw [Option.getD_some]
      exact sz_alg31_trim hmr

/-- An output of algorithm (3.3) that divides `f` is not longer than `f`. -/
theorem sz_alg33_length_le {p : ℕ} [Fact p.Prime] {f h : List ℤ} (hf0 : toPoly f ≠ 0)
    (hdvd : toPoly (alg33 p f h) ∣ toPoly f) : (alg33 p f h).length ≤ f.length := by
  rcases sz_alg33_cases p f h with h1 | h1
  · rw [h1]
  · have h2 := length_trim_le_deg_succ (alg33 p f h)
    rw [h1] at h2
    have h3 : deg (alg33 p f h) ≤ deg f := by
      rw [deg_eq, deg_eq]
      exact natDegree_le_of_dvd hdvd hf0
    have h4 := deg_lt_length (l := f) (fun h' => hf0 ((trim_eq_nil_iff f).1 h'))
    omega

/-- The output of algorithm (3.3) divides `f` (`alg33_spec`). -/
theorem sz_alg33_dvd {p : ℕ} [Fact p.Prime] {f h : List ℤ} {h₀ : ℤ[X]}
    (hf : (toPoly f).IsPrimitive) (H : LLLHyp p 1 (toPoly f) (toPoly h))
    (h0 : IsH0 p (toPoly f) (toPoly h) h₀) : toPoly (alg33 p f h) ∣ toPoly f := by
  rcases alg33_spec hf H h0 with h1 | h1 <;> rw [h1]
  · exact h0.2.1
  · exact neg_dvd.2 h0.2.1

/-- The hypotheses of algorithm (3.1) for the lift computed by algorithm (3.3), as in the proof of
`alg33_spec`. -/
theorem sz_alg33_setup {p : ℕ} [Fact p.Prime] {f h : List ℤ} {h₀ : ℤ[X]}
    (hf : (toPoly f).IsPrimitive) (H : LLLHyp p 1 (toPoly f) (toPoly h))
    (h0 : IsH0 p (toPoly f) (toPoly h) h₀) (hlneq : deg h ≠ deg f) {k : ℕ} (hk1 : 1 ≤ k)
    (hkB : bound33 (deg f) (listNormSq f) < (p ^ k) ^ (2 * deg h)) :
    LLLHyp p k (toPoly f) (toPoly (henselLift p f h (henselCofactor p f h) k).1) ∧
      IsH0 p (toPoly f) (toPoly (henselLift p f h (henselCofactor p f h) k).1) h₀ ∧
      (∀ m ∈ mSeq (deg f) (deg h), deg (henselLift p f h (henselCofactor p f h) k).1 ≤ m ∧
        m + 1 ≤ deg f ∧
        2 ^ (m * deg f) * (2 * m).choose m ^ deg f * listNormSq f ^ (m + deg f) <
          (p ^ k) ^ (2 * deg (henselLift p f h (henselCofactor p f h) k).1)) ∧
      (∀ i, 0 ≤ (henselLift p f h (henselCofactor p f h) k).1.getD i 0 ∧
        (henselLift p f h (henselCofactor p f h) k).1.getD i 0 < (p : ℤ) ^ k) := by
  have hl' : (toPoly h).natDegree = deg h := (deg_eq h).symm
  have hn' : (toPoly f).natDegree = deg f := (deg_eq f).symm
  have hl0 : 1 ≤ deg h := hl' ▸ H.natDegree_h_pos
  have hln : deg h ≤ deg f := hl' ▸ hn' ▸ H.natDegree_h_le
  have hh : (toPoly h).Monic := H.monic
  have hmodh : toPoly (toZMod p h) = polyMod p (toPoly h) := toPoly_toZMod p h
  have hmodf : toPoly (toZMod p f) = polyMod p (toPoly f) := toPoly_toZMod p f
  have hfac : C (p : ℤ) ∣ toPoly f - toPoly h * toPoly (henselCofactor p f h) :=
    henselCofactor_spec (by rw [hmodh]; exact hh.map _) (by rw [hmodh, hmodf]; exact H.dvd_mod_p)
  have hcop := hensel_isCoprime_of_irreducible hfac H.irreducible H.sq_not_dvd
  have hm1 := henselLift_monic hk1 hh hfac hcop
  have hm2 := henselLift_map_dvd hk1 hh hfac hcop
  have hm3 := henselLift_congr_fst hk1 hh hfac hcop
  have hm4 := henselLift_natDegree hk1 hh hfac hcop
  have hm5 := fun i => (henselLift_bounds hk1 hh hfac hcop i).1
  generalize (henselLift p f h (henselCofactor p f h) k).1 = Hl at hm1 hm2 hm3 hm4 hm5 ⊢
  have hcong : polyMod p (toPoly Hl) = polyMod p (toPoly h) :=
    (hensel_map_eq_map_iff p _ _).2 hm3
  have H' : LLLHyp p k (toPoly f) (toPoly Hl) :=
    ⟨hk1, H.natDegree_pos, hm1, hm2, hcong ▸ H.irreducible, hcong ▸ H.sq_not_dvd⟩
  have h0' : IsH0 p (toPoly f) (toPoly Hl) h₀ := ⟨h0.1, h0.2.1, hcong ▸ h0.2.2⟩
  have hdegH : deg Hl = deg h := by rw [deg_eq, deg_eq, hm4]
  have hF1 : 1 ≤ listNormSq f := by
    rw [listNormSq_eq]
    exact one_le_polyNormSq hf.ne_zero
  obtain ⟨hseq, -⟩ := mSeq_spec hl0 (by omega : deg h ≤ deg f - 1)
  refine ⟨H', h0', fun m hm => ⟨?_, ?_, ?_⟩, hm5⟩
  · rw [hdegH]
    exact (hseq m hm).1
  · have := (hseq m hm).2
    omega
  · rw [hdegH]
    exact (cond214_le_bound33 (hseq m hm).2 hF1).trans_lt hkB

/-- One pass of the third step either does nothing (and makes no call) or uses the first modular
factor. -/
theorem sz_step_cases (p : ℕ) [Fact p.Prime] (s : List (List ℤ) × List ℤ × List (List (ZMod p))) :
    (step35 p s = s ∧ calls35Step p s = []) ∨
      ∃ hb rest, s.2.2 = hb :: rest ∧ deg s.2.1 ≠ 0 ∧
        step35 p s = (alg33 p s.2.1 (ofZMod hb) :: s.1,
          divExactZ s.2.1 (alg33 p s.2.1 (ofZMod hb)),
          s.2.2.filter fun q => !dvdMonicTest q (toZMod p (alg33 p s.2.1 (ofZMod hb)))) ∧
        calls35Step p s = calls33 p s.2.1 (ofZMod hb) ++
          [LLLCall.divExact s.2.1 (alg33 p s.2.1 (ofZMod hb))] := by
  obtain ⟨F1, f₂, facs⟩ := s
  by_cases h0 : deg f₂ = 0
  · left
    exact ⟨by rw [step35, ite_eq_left h0], by rw [calls35Step, ite_eq_left h0]⟩
  · cases facs with
    | nil =>
      left
      exact ⟨by rw [step35, ite_eq_right h0], by rw [calls35Step, ite_eq_right h0]⟩
    | cons hb rest =>
      right
      exact ⟨hb, rest, rfl, h0, by rw [step35, ite_eq_right h0],
        by rw [calls35Step, ite_eq_right h0]⟩

/-- (2.1)–(2.4) for `f₂` and the lift of a modular factor, from the invariant (as in
`inv35_step`). -/
theorem sz_step_hyp {p : ℕ} [Fact p.Prime] {f : List ℤ} (hf : (toPoly f).IsPrimitive)
    (hsq : Squarefree (polyMod p (toPoly f)))
    {s : List (List ℤ) × List ℤ × List (List (ZMod p))} (hs : Inv35 p f s) (h0 : deg s.2.1 ≠ 0)
    {hb : List (ZMod p)} (hhb : hb ∈ s.2.2) :
    (toPoly s.2.1).IsPrimitive ∧ toPoly s.2.1 ∣ toPoly f ∧
      LLLHyp p 1 (toPoly s.2.1) (toPoly (ofZMod hb)) := by
  have hNZ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hf₂dvd : toPoly s.2.1 ∣ toPoly f := hs.dvd
  have hf₂prim : (toPoly s.2.1).IsPrimitive := isPrimitive_of_dvd hf hf₂dvd
  have hsq₂ : Squarefree (polyMod p (toPoly s.2.1)) :=
    hsq.squarefree_of_dvd (Polynomial.map_dvd _ hf₂dvd)
  have hn₂ : 0 < (toPoly s.2.1).natDegree := by
    rw [← deg_eq]
    omega
  obtain ⟨hbm, hbi, hbd⟩ := (hs.facs (toPoly hb)).1 (List.mem_map_of_mem hhb)
  have hmodh : polyMod p (toPoly (ofZMod hb)) = toPoly hb := map_toPoly_ofZMod hb
  refine ⟨hf₂prim, hf₂dvd, LLLHyp.of_mod_p hn₂ (monic_toPoly_ofZMod hbm)
    (by rw [hmodh]; exact hbd) (by rw [hmodh]; exact hbi) ?_⟩
  rw [hmodh, sq]
  intro hdd
  exact hbi.not_isUnit (hsq₂ _ hdd)

/-- **The invariant of the third step used for the sizes**: `Inv35`, and the lengths of `f₂`, of
the factors found, and of the modular factors. -/
structure SzInv (p : ℕ) (f : List ℤ) (s : List (List ℤ) × List ℤ × List (List (ZMod p))) :
    Prop where
  /-- The invariant of the third step (`Correct.lean`). -/
  inv : Inv35 p f s
  /-- `f₂` is not longer than `f`. -/
  len₂ : s.2.1.length ≤ f.length
  /-- The factors found are not longer than `f`. -/
  len₁ : ∀ x ∈ s.1, x.length ≤ f.length
  /-- The modular factors have at most `deg f + 1` entries. -/
  facs : ∀ hb ∈ s.2.2, hb.length ≤ deg f + 1

/-- The size invariant at the start of the third step. -/
theorem sz_inv_init {p : ℕ} [Fact p.Prime] {f : List ℤ} (hn : 0 < deg f)
    (hdegp : (polyMod p (toPoly f)).natDegree = deg f)
    (hsqp : Squarefree (polyMod p (toPoly f))) :
    SzInv p f ([], f, berlekamp p (toZMod p f)) := by
  have hmodf : toPoly (toZMod p f) = polyMod p (toPoly f) := toPoly_toZMod p f
  refine ⟨⟨by simp, by simp, fun q => ?_⟩, le_rfl, by simp, fun hb hhb => ?_⟩
  · simp only
    rw [mem_berlekamp_iff (by rw [hmodf, hdegp]; exact hn) (by rw [hmodf]; exact hsqp), hmodf]
  · have := berlekamp_factor_length_le (by rw [hmodf, hdegp]; exact hn) hb hhb
    rw [hmodf, hdegp] at this
    exact this

/-- One pass of the third step preserves the size invariant. -/
theorem sz_inv_step {p : ℕ} [Fact p.Prime] {f : List ℤ} (hf : (toPoly f).IsPrimitive)
    (hlc : (Int.castRingHom (ZMod p)) (toPoly f).leadingCoeff ≠ 0)
    (hsq : Squarefree (polyMod p (toPoly f)))
    {s : List (List ℤ) × List ℤ × List (List (ZMod p))} (hs : SzInv p f s) :
    SzInv p f (step35 p s) := by
  have hinv := (inv35_step hf hlc hsq hs.inv).1
  rcases sz_step_cases p s with ⟨h1, -⟩ | ⟨hb, rest, hrest, h0, h1, -⟩
  · rw [h1]
    exact hs
  · have hhb : hb ∈ s.2.2 := by
      rw [hrest]
      exact List.mem_cons_self
    obtain ⟨hprim, -, H1⟩ := sz_step_hyp hf hsq hs.inv h0 hhb
    obtain ⟨h₀, h0'⟩ := H1.exists_isH0
    have hd := sz_alg33_dvd hprim H1 h0'
    refine ⟨hinv, ?_, ?_, ?_⟩
    · rw [h1]
      exact (length_divExactZ_le _ _).trans (by have := hs.len₂; omega)
    · rw [h1]
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (sz_alg33_length_le hprim.ne_zero hd).trans hs.len₂
      · exact hs.len₁ x hx
    · rw [h1]
      intro q hq
      exact hs.facs q (List.mem_filter.1 hq).1

/-- The size invariant holds after any number of passes. -/
theorem sz_inv_iterate {p : ℕ} [Fact p.Prime] {f : List ℤ} (hf : (toPoly f).IsPrimitive)
    (hlc : (Int.castRingHom (ZMod p)) (toPoly f).leadingCoeff ≠ 0)
    (hsq : Squarefree (polyMod p (toPoly f)))
    {s : List (List ℤ) × List ℤ × List (List (ZMod p))} (hs : SzInv p f s) :
    ∀ i, SzInv p f ((step35 p)^[i] s) := by
  intro i
  induction i with
  | zero => exact hs
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact sz_inv_step hf hlc hsq ih

/-! ### The reduction of the basis of `L` -/

/-- The entries of the basis of `L` are `q`, `0` or entries of `h` in `[0, q)`. -/
theorem sz_latBasis_natAbs_le {q : ℤ} {H : List ℤ} (hH : ∀ i, 0 ≤ H.getD i 0 ∧ H.getD i 0 < q)
    (l m : ℕ) (i j : Fin (m + 1)) : (latBasis q H l m i j).natAbs ≤ q.natAbs := by
  unfold latBasis
  split_ifs
  · exact le_rfl
  · simp
  · exact (Int.natAbs_lt_natAbs_of_nonneg_of_lt (hH _).1 (hH _).2).le
  · simp

open Matrix in
/-- `maxNormSq z ≤ (m + 1) Q²` when all entries of `z` are at most `Q`. -/
theorem sz_maxNormSq_le {m : ℕ} (z : Fin (m + 1) → Fin (m + 1) → ℤ) (Q : ℕ) (hQ : 1 ≤ Q)
    (hz : ∀ i j, (z i j).natAbs ≤ Q) : LLL.maxNormSq z ≤ (m + 1) * Q ^ 2 := by
  unfold LLL.maxNormSq
  refine max_le (Nat.mul_pos (Nat.succ_pos m) (pow_pos (by omega) 2))
    (Finset.sup_le fun i _ => ?_)
  rw [Int.toNat_le]
  have h1 : ∀ j, z i j * z i j ≤ (Q : ℤ) ^ 2 := by
    intro j
    rw [← Int.natAbs_mul_self, sq]
    exact_mod_cast Nat.mul_le_mul (hz i j) (hz i j)
  calc z i ⬝ᵥ z i = ∑ j, z i j * z i j := rfl
    _ ≤ ∑ _j : Fin (m + 1), (Q : ℤ) ^ 2 := Finset.sum_le_sum fun j _ => h1 j
    _ = (((m + 1) * Q ^ 2 : ℕ) : ℤ) := by simp

/-- **The call of the reduction algorithm** on the basis of `L` ([LLL82, (1.26)]). -/
theorem sz_lll_bound {n lam L p k m : ℕ} [Fact p.Prime] {H : List ℤ}
    (hmono : (toPoly H).Monic) (hdeg : deg H ≤ m + 1) (hmn : m + 1 ≤ n)
    (hHb : ∀ i, 0 ≤ H.getD i 0 ∧ H.getD i 0 < (p : ℤ) ^ k)
    (hpk : Nat.log 2 (p ^ k) ≤ pkBits n lam) :
    CallBound n lam L (LLLCall.lll m (latBasis ((p : ℤ) ^ k) H (deg H) m)) := by
  have hz : ∀ i j, (latBasis ((p : ℤ) ^ k) H (deg H) m i j).natAbs ≤ p ^ k := by
    intro i j
    have := sz_latBasis_natAbs_le hHb (deg H) m i j
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  have hzli : LinearIndependent ℤ (latBasis ((p : ℤ) ^ k) H (deg H) m) :=
    linearIndependent_latBasis hmono (deg_eq H).symm hdeg
  have hP1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hbits := sz_lllBits hmn (sz_maxNormSq_le _ _ hP1 hz) hpk
  have hpow : 2 ^ (4 * (m + 1) *
      (Nat.log 2 (LLL.maxNormSq (latBasis ((p : ℤ) ^ k) H (deg H) m)) + 1)) ≤
      2 ^ lllBits n lam := Nat.pow_le_pow_right (by norm_num) hbits
  refine ⟨hmn, fun i j => (Nat.log_mono_right (hz i j)).trans hpk, fun F => ?_⟩
  obtain ⟨h1, h2, h3⟩ := LLL.natAbs_lt_of_storedBound (LLL.one_le_maxNormSq _) (by omega)
    (LLL.iRun_storedBound _ hzli F)
  exact ⟨fun l hl => (h1 l hl).trans_le hpow, fun i j hji => (h2 i j hji).trans_le hpow,
    fun i c => (h3 i c).trans_le hpow⟩

/-! ### The rows passed to `gcdF` -/

/-- **The rows `b_1, …, b_t` of (2.16)** are nonzero and satisfy (2.17) ([LLL82, (2.16)]), so their
entries are below `p^k`. -/
theorem sz_rows {p : ℕ} [Fact p.Prime] {k : ℕ} {f h : List ℤ} {m : ℕ} {h₀ : ℤ[X]}
    (H : LLLHyp p k (toPoly f) (toPoly h)) (h0 : IsH0 p (toPoly f) (toPoly h) h₀)
    (hm : deg h ≤ m)
    (h214 : 2 ^ (m * deg f) * (2 * m).choose m ^ deg f * listNormSq f ^ (m + deg f) <
      (p ^ k) ^ (2 * deg h))
    (hok : test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h))
      (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m)) 0 = true)
    (j : Fin (m + 1))
    (hj : (j : ℕ) < lastIdx (test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h))
      (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m))) (m + 1)) :
    vecPoly (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m) j) ≠ 0 ∧
      ∀ c, (LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m) j c).natAbs < p ^ k := by
  have hl' : (toPoly h).natDegree = deg h := (deg_eq h).symm
  have hn' : (toPoly f).natDegree = deg f := (deg_eq f).symm
  have hF : listNormSq f = polyNormSq (toPoly f) := listNormSq_eq f
  have hl0 : 0 < deg h := hl' ▸ H.natDegree_h_pos
  set z := latBasis ((p : ℤ) ^ k) h (deg h) m with hz
  have hzli : LinearIndependent ℤ z := linearIndependent_latBasis H.monic hl' (by omega)
  obtain ⟨hred, hspanb, hli⟩ := LLL.lllInt_spec_rat z hzli
  set b := LLL.lllInt z with hb
  have hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) =
      latL p k (toPoly h) m := by
    rw [hspanb, span_latBasis H.k_pos H.monic hl' hl0 hm]
  have h214' : 2 ^ (m * (toPoly f).natDegree) * (2 * m).choose m ^ (toPoly f).natDegree *
      polyNormSq (toPoly f) ^ (m + (toPoly f).natDegree) <
        (p ^ k) ^ (2 * (toPoly h).natDegree) := by
    rw [hn', hl', ← hF]
    exact h214
  have hm' : (toPoly h).natDegree ≤ m := hl' ▸ hm
  set ok := test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h)) b with hok'
  have hokj : ∀ j : Fin (m + 1), ok j = true ↔ polyNormSq (toPoly f) ^ m *
      vecNormSq (b j) ^ (toPoly f).natDegree < (p ^ k) ^ (2 * (toPoly h).natDegree) := by
    intro j
    rw [hok', test217_eq b j.isLt, decide_eq_true_iff, hn', hl', ← hF]
  set t := lastIdx ok (m + 1) with ht
  obtain ⟨ht1, ht2, ht3⟩ := lastIdx_spec ok (m + 1)
  have htpos : 0 < t := ht2 0 (Nat.succ_pos m) hok
  have htok : ok (t - 1) = true := ht3 htpos
  have hex : ∃ j : Fin (m + 1), (j : ℕ) + 1 = t ∧ polyNormSq (toPoly f) ^ m *
      vecNormSq (b j) ^ (toPoly f).natDegree < (p ^ k) ^ (2 * (toPoly h).natDegree) :=
    ⟨⟨t - 1, by omega⟩, by simp only; omega, (hokj ⟨t - 1, by omega⟩).1 htok⟩
  have hmax : ∀ j : Fin (m + 1), polyNormSq (toPoly f) ^ m *
      vecNormSq (b j) ^ (toPoly f).natDegree < (p ^ k) ^ (2 * (toPoly h).natDegree) →
        (j : ℕ) < t := fun j hj => ht2 j j.isLt ((hokj j).2 hj)
  obtain ⟨-, hall, -, -⟩ := prop_2_16 H h0 hm' hred hli hspan h214' hex hmax
  have htest := hall j hj
  refine ⟨?_, ?_⟩
  · intro h0'
    have hbj : b j = 0 := vecPoly_injective (by rw [h0']; simp [vecPoly])
    have hK := hli.ne_zero j
    apply hK
    funext c
    simp [LLL.toK, hbj]
  · have hN : 0 < (toPoly f).natDegree := H.natDegree_pos
    have hlN : (toPoly h).natDegree ≤ (toPoly f).natDegree := H.natDegree_h_le
    have hF1 : 1 ≤ polyNormSq (toPoly f) := one_le_polyNormSq H.f_ne_zero
    have hP1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hB : vecNormSq (b j) < (p ^ k) ^ 2 := by
      have e1 : vecNormSq (b j) ^ (toPoly f).natDegree ≤
          polyNormSq (toPoly f) ^ m * vecNormSq (b j) ^ (toPoly f).natDegree :=
        Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hF1)
      have e2 : (p ^ k) ^ (2 * (toPoly h).natDegree) ≤ ((p ^ k) ^ 2) ^ (toPoly f).natDegree := by
        rw [← pow_mul (p ^ k) 2 (toPoly f).natDegree]
        exact Nat.pow_le_pow_right hP1 (by omega)
      exact (Nat.pow_lt_pow_iff_left hN.ne').1 (lt_of_le_of_lt e1 (lt_of_lt_of_le htest e2))
    intro c
    have e3 : (b j c).natAbs ^ 2 ≤ vecNormSq (b j) := by
      unfold vecNormSq
      exact Finset.single_le_sum (f := fun c => (b j c).natAbs ^ 2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).1 (lt_of_le_of_lt e3 hB)

/-- The `gcdF` calls of the fold of `gcdFoldQ`, from a running gcd `G`. -/
private def gcdCallsFrom : List ℚ → List (List ℤ) → List LLLCall
  | _, [] => []
  | G, b :: bs => LLLCall.gcd G (ratList b) :: gcdCallsFrom (gcdF G (ratList b)) bs

private theorem gcdCalls_foldl (bs : List (List ℤ)) (G : List ℚ) (acc : List LLLCall) :
    (bs.foldl (fun acc b => (gcdF acc.1 (ratList b), acc.2 ++ [LLLCall.gcd acc.1 (ratList b)]))
      (G, acc)).2 = acc ++ gcdCallsFrom G bs := by
  induction bs generalizing G acc with
  | nil => simp [gcdCallsFrom]
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp [gcdCallsFrom]

private theorem gcdCalls_eq (bs : List (List ℤ)) : gcdCalls bs = gcdCallsFrom [] bs := by
  rw [gcdCalls, gcdCalls_foldl, List.nil_append]

private theorem mem_gcdCallsFrom {c : LLLCall} : ∀ (bs : List (List ℤ)) (G : List ℚ),
    c ∈ gcdCallsFrom G bs → ∃ pre b post, bs = pre ++ b :: post ∧
      c = LLLCall.gcd (pre.foldl (fun G b => gcdF G (ratList b)) G) (ratList b)
  | [], G, h => by simp [gcdCallsFrom] at h
  | b :: bs, G, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨[], b, bs, rfl, rfl⟩
    · obtain ⟨pre, b', post, h1, h2⟩ := mem_gcdCallsFrom bs (gcdF G (ratList b)) h
      exact ⟨b :: pre, b', post, by rw [h1]; rfl, by rw [h2]; rfl⟩

/-- The fold of `gcdF` returns a normalized (monic or zero) polynomial. -/
theorem sz_normalize_gcdFold : ∀ (pre : List (List ℤ)) (G : List ℚ),
    normalize (toPoly G) = toPoly G →
      normalize (toPoly (pre.foldl (fun G b => gcdF G (ratList b)) G)) =
        toPoly (pre.foldl (fun G b => gcdF G (ratList b)) G)
  | [], _, h => h
  | b :: pre, G, _ => sz_normalize_gcdFold pre _ (by rw [toPoly_gcdF, normalize_gcd])

/-- The fold of `gcdF` is not longer than its inputs. -/
theorem sz_length_gcdFold {r : ℕ} : ∀ (pre : List (List ℤ)) (G : List ℚ), G.length ≤ r →
    (∀ a ∈ pre, a.length ≤ r) → (pre.foldl (fun G b => gcdF G (ratList b)) G).length ≤ r
  | [], _, hG, _ => hG
  | b :: pre, G, hG, hpre => by
    refine sz_length_gcdFold pre _ ?_ (fun a ha => hpre a (List.mem_cons_of_mem _ ha))
    refine (length_gcdF_le _ _).trans (max_le hG ?_)
    rw [ratList, List.length_map]
    exact hpre b List.mem_cons_self

open Cslib.LinearAlgebra in
/-- **Numerators and denominators of a monic divisor over `ℚ`** of an integer polynomial `B`: it
is `P / lc(P)` for the primitive `P ∈ ℤ[X]` with the same roots (denominators cleared, content
removed), and `P ∣ B` by Gauss's lemma, so Mignotte's bound applies to `P`. -/
theorem sz_rat_coeff_le {B : ℤ[X]} (hB : B ≠ 0) {l : List ℚ} (hD : (toPoly l).Monic)
    (hDB : toPoly l ∣ B.map (Int.castRingHom ℚ)) (i : ℕ) :
    ((toPoly l).coeff i).num.natAbs ≤
        2 ^ B.natDegree * ∑ j ∈ Finset.range (B.natDegree + 1), (B.coeff j).natAbs ∧
      ((toPoly l).coeff i).den ≤
        2 ^ B.natDegree * ∑ j ∈ Finset.range (B.natDegree + 1), (B.coeff j).natAbs := by
  set φ := Int.castRingHom ℚ with hφ
  have hinj : Function.Injective φ := RingHom.injective_int φ
  have hD0 : toPoly l ≠ 0 := hD.ne_zero
  have hcq : (toPoly (clearRow l)).map φ = C (rowDenomProd l : ℚ) * toPoly l :=
    map_toPoly_clearRow l
  have hDen : (rowDenomProd l : ℚ) ≠ 0 := by exact_mod_cast (rowDenomProd_pos _).ne'
  have hc0 : toPoly (clearRow l) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hcq
    exact mul_ne_zero (C_ne_zero.2 hDen) hD0 hcq.symm
  obtain ⟨hpp1, hpp2, -⟩ := primPartZ_spec hc0
  set P := toPoly (primPartZ (clearRow l)) with hP
  have hs0 : (primSign (clearRow l) : ℚ) ≠ 0 := by exact_mod_cast primSign_ne_zero hc0
  set u : ℚ := (rowDenomProd l : ℚ) / primSign (clearRow l) with hu
  have hu0 : u ≠ 0 := div_ne_zero hDen hs0
  have hPq : P.map φ = C u * toPoly l := by
    have h1 : (toPoly (clearRow l)).map φ = C (primSign (clearRow l) : ℚ) * P.map φ := by
      rw [hpp1, Polynomial.map_mul, map_C, eq_intCast]
    rw [hcq] at h1
    have h2 : C ((primSign (clearRow l) : ℚ))⁻¹ * (C (rowDenomProd l : ℚ) * toPoly l) =
        P.map φ := by
      rw [h1, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs0, C_1, one_mul]
    rw [← h2, ← mul_assoc, ← C_mul, hu, div_eq_inv_mul]
  have hPB : P ∣ B := by
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hpp2, hPq,
      (isUnit_C.2 (Ne.isUnit hu0)).mul_left_dvd]
    exact hDB
  have hP0 : P ≠ 0 := hpp2.ne_zero
  have hlc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  have hlc : ((P.leadingCoeff : ℤ) : ℚ) = u := by
    have h1 := congrArg (fun q : ℚ[X] => q.leadingCoeff) hPq
    rw [leadingCoeff_map_of_injective hinj, leadingCoeff_mul, leadingCoeff_C, hD.leadingCoeff,
      mul_one] at h1
    exact h1
  have hci : ((P.coeff i : ℤ) : ℚ) = u * (toPoly l).coeff i := by
    have h1 := congrArg (fun q : ℚ[X] => q.coeff i) hPq
    simp only [coeff_map, coeff_C_mul] at h1
    exact h1
  have hDi : (toPoly l).coeff i = Rat.divInt (P.coeff i) P.leadingCoeff := by
    rw [← Rat.intCast_div_eq_divInt, hlc, hci, mul_div_cancel_left₀ _ hu0]
  have hMig : ∀ j, (P.coeff j).natAbs ≤
      2 ^ B.natDegree * ∑ j ∈ Finset.range (B.natDegree + 1), (B.coeff j).natAbs := fun j =>
    (natAbs_coeff_le_of_dvd hB hPB j).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (natDegree_le_of_dvd hPB hB)))
  rw [hDi]
  constructor
  · by_cases hz : P.coeff i = 0
    · rw [hz, Rat.zero_divInt]
      simp
    · exact (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd _ hlc0) hz).trans (hMig i)
  · have h1 : ((Rat.divInt (P.coeff i) P.leadingCoeff).den : ℤ) ∣ P.leadingCoeff :=
      Rat.den_dvd _ _
    have h2 : (Rat.divInt (P.coeff i) P.leadingCoeff).den ≤ P.leadingCoeff.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 hlc0) (Int.natCast_dvd.1 h1)
    exact h2.trans (hMig P.natDegree)

/-- Mignotte's quantity `2^{deg} Σ |coefficients|` for a list of `m + 1` entries at most `Q`. -/
theorem sz_mignotte_sum_le {a : List ℤ} {m Q : ℕ} (hlen : a.length = m + 1)
    (ha : ∀ x ∈ a, x.natAbs ≤ Q) :
    2 ^ (toPoly a).natDegree *
        ∑ j ∈ Finset.range ((toPoly a).natDegree + 1), ((toPoly a).coeff j).natAbs ≤
      2 ^ m * ((m + 1) * Q) := by
  have hdeg : (toPoly a).natDegree ≤ m := (natDegree_toPoly_le a).trans (by omega)
  have hc : ∀ j, ((toPoly a).coeff j).natAbs ≤ Q := by
    intro j
    rcases coeff_toPoly_mem_or_zero a j with h | h
    · exact ha _ h
    · rw [h]
      simp
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hdeg) ?_
  calc ∑ j ∈ Finset.range ((toPoly a).natDegree + 1), ((toPoly a).coeff j).natAbs
      ≤ ∑ _j ∈ Finset.range ((toPoly a).natDegree + 1), Q := Finset.sum_le_sum fun j _ => hc j
    _ = ((toPoly a).natDegree + 1) * Q := by simp
    _ ≤ (m + 1) * Q := Nat.mul_le_mul_right _ (by omega)

/-- **The running gcd** (a monic divisor over `ℚ` of a nonzero row): numerators and denominators
are bounded by Mignotte's bound for the rows. -/
theorem sz_gcdFold_entry_le {pre : List (List ℤ)} {M : ℕ}
    (hpre : ∀ a ∈ pre, toPoly a ≠ 0 ∧ 2 ^ (toPoly a).natDegree *
      ∑ j ∈ Finset.range ((toPoly a).natDegree + 1), ((toPoly a).coeff j).natAbs ≤ M) :
    ∀ x ∈ gcdFoldQ pre, x.num.natAbs ≤ M ∧ x.den ≤ M := by
  intro x hx
  rcases pre with _ | ⟨a, pre'⟩
  · simp [gcdFoldQ] at hx
  · obtain ⟨ha0, haM⟩ := hpre a List.mem_cons_self
    have hdvd : toPoly (gcdFoldQ (a :: pre')) ∣ (toPoly a).map (Int.castRingHom ℚ) :=
      (gcdFoldQ_dvd_iff _ (a :: pre')).1 dvd_rfl a List.mem_cons_self
    have hD0 : toPoly (gcdFoldQ (a :: pre')) ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff, Polynomial.map_eq_zero_iff (RingHom.injective_int _)] at hdvd
      exact ha0 hdvd
    have hnorm : normalize (toPoly (gcdFoldQ (a :: pre'))) = toPoly (gcdFoldQ (a :: pre')) :=
      sz_normalize_gcdFold (a :: pre') [] (by simp)
    have hmon : (toPoly (gcdFoldQ (a :: pre'))).Monic := by
      rw [← hnorm]
      exact monic_normalize hD0
    obtain ⟨i, rfl⟩ := sz_exists_coeff_eq hx
    obtain ⟨h1, h2⟩ := sz_rat_coeff_le ha0 hmon hdvd i
    exact ⟨h1.trans haM, h2.trans haM⟩

/-- **The calls of algorithm (3.1)** for the lift `H` of (3.3): the reduction, and the `gcdF`
calls on success. -/
theorem sz_calls31_bound {f f₂ H : List ℤ} {p k m : ℕ} [Fact p.Prime] {h₀ : ℤ[X]}
    (HH : LLLHyp p k (toPoly f₂) (toPoly H)) (h0 : IsH0 p (toPoly f₂) (toPoly H) h₀)
    (hm : deg H ≤ m) (hmn : m + 1 ≤ deg f)
    (h214 : 2 ^ (m * deg f₂) * (2 * m).choose m ^ deg f₂ * listNormSq f₂ ^ (m + deg f₂) <
      (p ^ k) ^ (2 * deg H))
    (hHb : ∀ i, 0 ≤ H.getD i 0 ∧ H.getD i 0 < (p : ℤ) ^ k)
    (hpk : Nat.log 2 (p ^ k) ≤ pkBits (deg f) (Nat.log 2 (normOne f))) :
    ∀ c ∈ calls31 p k f₂ H m, CallBound (deg f) (Nat.log 2 (normOne f)) f.length c := by
  intro c hc
  rw [calls31] at hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact sz_lll_bound HH.monic (by omega) hmn hHb hpk
  by_cases hok : test217 (listNormSq f₂) m (deg f₂) ((p ^ k) ^ (2 * deg H))
      (LLL.lllInt (latBasis ((p : ℤ) ^ k) H (deg H) m)) 0 = true
  swap
  · rw [ite_eq_right hok] at hc
    simp at hc
  rw [ite_eq_left hok, gcdCalls_eq] at hc
  have hrows := sz_rows HH h0 hm h214 hok
  set b := LLL.lllInt (latBasis ((p : ℤ) ^ k) H (deg H) m) with hb
  set t := lastIdx (test217 (listNormSq f₂) m (deg f₂) ((p ^ k) ^ (2 * deg H)) b) (m + 1)
    with ht
  have ht1 : t ≤ m + 1 := (lastIdx_spec _ _).1
  obtain ⟨pre, b', post, hsplit, rfl⟩ := mem_gcdCallsFrom _ _ hc
  have hmem : ∀ a, a ∈ pre ∨ a = b' → ∃ j : Fin (m + 1), (j : ℕ) < t ∧ a = List.ofFn (b j) := by
    intro a ha
    refine (mem_firstRows b ht1 a).1 ?_
    rw [hsplit]
    rcases ha with ha | rfl
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ List.mem_cons_self
  have hn1 : 1 ≤ deg f := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (sz_length_gcdFold pre [] (Nat.zero_le _) fun a ha => ?_).trans hmn
    obtain ⟨j, -, rfl⟩ := hmem a (Or.inl ha)
    simp
  · obtain ⟨j, -, rfl⟩ := hmem b' (Or.inr rfl)
    simp only [ratList, List.length_map, List.length_ofFn]
    exact hmn
  · intro x hx
    have hbound := sz_gcdFold_entry_le (M := 2 ^ m * ((m + 1) * p ^ k)) (pre := pre) ?_ x hx
    · exact ⟨sz_gcdBits hmn hpk hbound.1, sz_gcdBits hmn hpk hbound.2⟩
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := hmem a (Or.inl ha)
      obtain ⟨hne, hlt⟩ := hrows j hj
      refine ⟨by rw [toPoly_ofFn]; exact hne, sz_mignotte_sum_le (by simp) fun y hy => ?_⟩
      obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hy
      exact (hlt c').le
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := hmem b' (Or.inr rfl)
    obtain ⟨-, hlt⟩ := hrows j hj
    unfold ratList at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hy
    refine ⟨Rat.den_intCast _, ?_⟩
    rw [Rat.num_intCast]
    exact sz_rowBits hn1 hpk (hlt c').le

/-! ### Algorithm (3.3), the third step and the second step -/

/-- Every call of `calls31Seq` is a call of `calls31` for a value `m` of the sequence. -/
theorem sz_mem_calls31Seq {p k : ℕ} {f H : List ℤ} {c : LLLCall} :
    ∀ {ms : List ℕ}, c ∈ calls31Seq p k f H ms → ∃ m ∈ ms, c ∈ calls31 p k f H m
  | [], hc => by simp [calls31Seq] at hc
  | m :: ms, hc => by
    rw [calls31Seq] at hc
    rcases List.mem_append.1 hc with hc | hc
    · exact ⟨m, List.mem_cons_self, hc⟩
    · by_cases hs : (alg31 p k f H m).isSome = true
      · rw [ite_eq_left hs] at hc
        simp at hc
      · rw [ite_eq_right hs] at hc
        obtain ⟨m', hm', hc'⟩ := sz_mem_calls31Seq hc
        exact ⟨m', List.mem_cons_of_mem _ hm', hc'⟩

/-- **The calls of algorithm (3.3)** on `f₂ ∣ f` and the lift `h` of a modular factor: the Hensel
lift (`k` and `p^k` from the proof of [LLL82, (3.4)]) and the calls of (3.1). -/
theorem sz_calls33_bound {f f₂ h : List ℤ} {p : ℕ} [Fact p.Prime] {h₀ : ℤ[X]}
    (hf : (toPoly f).IsPrimitive)
    (hf₂ : (toPoly f₂).IsPrimitive) (hf₂f : toPoly f₂ ∣ toPoly f) (hlen : f₂.length ≤ f.length)
    (hp : p ≤ pBound (deg f) (Nat.log 2 (normOne f)))
    (H : LLLHyp p 1 (toPoly f₂) (toPoly h)) (h0 : IsH0 p (toPoly f₂) (toPoly h) h₀)
    (hhp : ∀ a ∈ h, 0 ≤ a ∧ a < (p : ℤ)) (hhlen : h.length ≤ deg f + 1) :
    ∀ c ∈ calls33 p f₂ h, CallBound (deg f) (Nat.log 2 (normOne f)) f.length c := by
  intro c hc
  by_cases hlneq : deg h = deg f₂
  · rw [calls33, ite_eq_left hlneq] at hc
    simp at hc
  rw [calls33, ite_eq_right hlneq] at hc
  have hNZ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hf0 : toPoly f ≠ 0 := hf.ne_zero
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hl0 : 1 ≤ deg h := (deg_eq h).symm ▸ H.natDegree_h_pos
  have hn₂f : deg f₂ ≤ deg f := by
    rw [deg_eq, deg_eq]
    exact natDegree_le_of_dvd hf₂f hf0
  have hF₂1 : 1 ≤ listNormSq f₂ := by
    rw [listNormSq_eq]
    exact one_le_polyNormSq hf₂.ne_zero
  have hB := sz_bound33_le hn₂f (sz_listNormSq_le hf0 hf₂f) (sz_lt_pow_log (normOne f))
  have hB1 : 1 ≤ bound33 (deg f₂) (listNormSq f₂) := sz_bound33_pos hF₂1
  obtain ⟨hk1, hkB, -, -⟩ := leastK_spec hp2 hl0 (bound33 (deg f₂) (listNormSq f₂))
  have hkb := sz_leastK_le hp2 hl0 hB
  have hpk := sz_pkBits hp2 hl0 hB1 hp hB
  obtain ⟨HH, h0', hm, hHb⟩ := sz_alg33_setup hf₂ H h0 hlneq hk1 hkB
  rcases List.mem_cons.1 hc with rfl | hc
  · refine ⟨hp, hkb, hpk, hlen, hhlen, ?_, sz_coeffBits hf0 hf₂f, hhp,
      fun a ha => mem_ofZMod_bounds ha⟩
    rw [henselCofactor, length_ofZMod]
    refine (length_divModMonic_fst_le _ _).trans ?_
    rw [length_toZMod]
    omega
  · obtain ⟨m, hmS, hc⟩ := sz_mem_calls31Seq hc
    obtain ⟨hmH, hmn, h214⟩ := hm m hmS
    exact sz_calls31_bound HH h0' hmH (by omega) h214 hHb hpk c hc

/-- **The calls of one pass of the third step of (3.5)**: algorithm (3.3) on `f₂` and the exact
division `f₂ / h₀`. -/
theorem sz_step_bound {f f' : List ℤ} {p : ℕ} [Fact p.Prime]
    (hf : (toPoly f).IsPrimitive)
    (hf' : (toPoly f').IsPrimitive) (hf'f : toPoly f' ∣ toPoly f) (hlen : f'.length ≤ f.length)
    (hn'f : deg f' ≤ deg f) (hsq : Squarefree (polyMod p (toPoly f')))
    (hp : p ≤ pBound (deg f) (Nat.log 2 (normOne f)))
    {s : List (List ℤ) × List ℤ × List (List (ZMod p))} (hs : SzInv p f' s) :
    ∀ c ∈ calls35Step p s, CallBound (deg f) (Nat.log 2 (normOne f)) f.length c := by
  have hNZ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rcases sz_step_cases p s with ⟨-, h2⟩ | ⟨hb, rest, hrest, h0, -, h2⟩
  · rw [h2]
    simp
  rw [h2]
  have hhb : hb ∈ s.2.2 := by
    rw [hrest]
    exact List.mem_cons_self
  obtain ⟨hprim, hdvd, H1⟩ := sz_step_hyp hf' hsq hs.inv h0 hhb
  obtain ⟨h₀, h0'⟩ := H1.exists_isH0
  have hf₂f : toPoly s.2.1 ∣ toPoly f := hdvd.trans hf'f
  have hlen₂ : s.2.1.length ≤ f.length := hs.len₂.trans hlen
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact sz_calls33_bound hf hprim hf₂f hlen₂ hp H1 h0' (fun a ha => mem_ofZMod_bounds ha)
      (by rw [length_ofZMod]; exact (hs.facs hb hhb).trans (by omega)) c hc
  · rw [List.mem_singleton] at hc
    subst hc
    have hd := sz_alg33_dvd hprim H1 h0'
    exact ⟨hlen₂, (sz_alg33_length_le hprim.ne_zero hd).trans hlen₂,
      sz_coeffBits hf.ne_zero hf₂f, sz_coeffBits hf.ne_zero (hd.trans hf₂f)⟩

/-- The calls of Berlekamp's algorithm and of the passes of the third step. -/
theorem sz_callsSqf_core {f f' : List ℤ} {p : ℕ} [Fact p.Prime]
    (hf : (toPoly f).IsPrimitive)
    (hf' : (toPoly f').IsPrimitive) (hn' : 0 < deg f') (hf'f : toPoly f' ∣ toPoly f)
    (hlen : f'.length ≤ f.length) (hn'f : deg f' ≤ deg f)
    (hdegp : (polyMod p (toPoly f')).natDegree = deg f')
    (hsqp : Squarefree (polyMod p (toPoly f')))
    (hp : p ≤ pBound (deg f) (Nat.log 2 (normOne f))) :
    ∀ c ∈ LLLCall.berl p f' :: (List.range (deg f')).flatMap (fun i => calls35Step p
      ((step35 p)^[i] ([], f', berlekamp p (toZMod p f')))),
      CallBound (deg f) (Nat.log 2 (normOne f)) f.length c := by
  have hlc : (Int.castRingHom (ZMod p)) (toPoly f').leadingCoeff ≠ 0 :=
    leadingCoeff_map_ne_zero_of_natDegree (by rw [← deg_eq]; exact hn') (by rw [hdegp, deg_eq])
  have hinit := sz_inv_init hn' hdegp hsqp
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨hp, hlen, sz_coeffBits hf.ne_zero hf'f⟩
  · obtain ⟨i, -, hc⟩ := List.mem_flatMap.1 hc
    exact sz_step_bound hf hf' hf'f hlen hn'f hsqp hp (sz_inv_iterate hf' hlc hsqp hinit i) c hc

/-- **The calls of steps 2–3 of (3.5)** on a squarefree `f' ∣ f`: the resultant, the prime
([LLL82, (3.9)]), Berlekamp's algorithm and the passes of the third step. -/
theorem sz_callsSqf_bound {f f' : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f)
    (hf' : (toPoly f').IsPrimitive) (hn' : 0 < deg f') (hR : discrResAbs f' ≠ 0)
    (hf'f : toPoly f' ∣ toPoly f) (hlen : f'.length ≤ f.length)
    (hnorm : normOne f' ≤ 2 ^ (2 * deg f + Nat.log 2 (normOne f) + 1)) :
    ∀ c ∈ callsSqf f', CallBound (deg f) (Nat.log 2 (normOne f)) f.length c := by
  have hf0 : toPoly f ≠ 0 := hf.ne_zero
  have hn'f : deg f' ≤ deg f := by
    rw [deg_eq, deg_eq]
    exact natDegree_le_of_dvd hf'f hf0
  have hN := sz_discr_le hn hn'f hnorm
  have hp := sz_smallPrime_le hR hN
  obtain ⟨hpp, hdegp, hsqp, -⟩ := smallPrime_discrResAbs_spec hn' hR
  have hpt : primeTest (smallPrime (discrResAbs f')) = true := (primeTest_iff _).2 hpp
  have : Fact (smallPrime (discrResAbs f')).Prime := ⟨hpp⟩
  rw [toPoly_toZMod] at hdegp hsqp
  intro c hc
  rw [callsSqf, dite_eq_left hpt] at hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨hlen, sz_coeffBits hf0 hf'f⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · exact sz_log_le_of_le hN
  exact sz_callsSqf_core hf hf' hn' hf'f hlen hn'f hdegp hsqp hp c hc

/-! ### The trial divisions -/

/-- The calls of `callsTrial`, as a recursion over the factors. -/
private def trialCalls : List (List ℤ) → List ℤ → List LLLCall
  | [], _ => []
  | q :: F, g => callsTrialOne q (deg g) g ++ trialCalls F (trialDivOne q (deg g) g).2

private theorem callsTrial_foldl (F A : List (List ℤ)) (g : List ℤ) (acc : List LLLCall) :
    (F.foldl (fun acc q =>
      ((acc.1.1 ++ (trialDivOne q (deg acc.1.2) acc.1.2).1,
          (trialDivOne q (deg acc.1.2) acc.1.2).2),
        acc.2 ++ callsTrialOne q (deg acc.1.2) acc.1.2)) ((A, g), acc)).2 =
      acc ++ trialCalls F g := by
  induction F generalizing A g acc with
  | nil => simp [trialCalls]
  | cons q F ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp [trialCalls]

private theorem callsTrial_eq (F : List (List ℤ)) (g : List ℤ) :
    callsTrial F g = trialCalls F g := by
  rw [callsTrial, callsTrial_foldl, List.nil_append]

/-- The cofactor of `trialDivOne` divides the input and is not longer. -/
theorem sz_trialDivOne_snd {q : List ℤ} (hq0 : toPoly q ≠ 0) : ∀ (fuel : ℕ) (g : List ℤ),
    toPoly (trialDivOne q fuel g).2 ∣ toPoly g ∧ (trialDivOne q fuel g).2.length ≤ g.length
  | 0, g => ⟨dvd_rfl, le_rfl⟩
  | fuel + 1, g => by
    by_cases hd : dvdZTest q g = true
    · have hge := divExactZ_spec hq0 ((dvdZTest_iff hq0 g).1 hd)
      obtain ⟨h1, h2⟩ := sz_trialDivOne_snd hq0 fuel (divExactZ g q)
      simp only [trialDivOne, hd, ↓reduceIte]
      exact ⟨h1.trans (Dvd.intro _ hge.symm),
        h2.trans ((length_divExactZ_le _ _).trans (by omega))⟩
    · have hd' : dvdZTest q g = false := by simpa using hd
      simp only [trialDivOne, hd', Bool.false_eq_true, ↓reduceIte]
      exact ⟨dvd_rfl, le_rfl⟩

/-- **The trial divisions by one factor** `q ∣ f`: exact divisions of divisors of `f`. -/
theorem sz_callsTrialOne_bound {f q : List ℤ} (hf0 : toPoly f ≠ 0) (hq : toPoly q ∣ toPoly f)
    (hqlen : q.length ≤ f.length) (hq0 : toPoly q ≠ 0) :
    ∀ (fuel : ℕ) (g : List ℤ), toPoly g ∣ toPoly f → g.length ≤ f.length →
      ∀ c ∈ callsTrialOne q fuel g, CallBound (deg f) (Nat.log 2 (normOne f)) f.length c
  | 0, g, _, _ => by simp [callsTrialOne]
  | fuel + 1, g, hg, hglen => by
    intro c hc
    have hcall : CallBound (deg f) (Nat.log 2 (normOne f)) f.length (LLLCall.divExact g q) :=
      ⟨hglen, hqlen, sz_coeffBits hf0 hg, sz_coeffBits hf0 hq⟩
    rw [callsTrialOne] at hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hcall
    by_cases hd : dvdZTest q g = true
    · rw [ite_eq_left hd] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hcall
      · have hge := divExactZ_spec hq0 ((dvdZTest_iff hq0 g).1 hd)
        exact sz_callsTrialOne_bound hf0 hq hqlen hq0 fuel (divExactZ g q)
          ((Dvd.intro _ hge.symm).trans hg) ((length_divExactZ_le _ _).trans (by omega)) c hc
    · rw [ite_eq_right hd] at hc
      simp at hc

private theorem trialCalls_bound {f : List ℤ} (hf0 : toPoly f ≠ 0) :
    ∀ (F : List (List ℤ)), (∀ q ∈ F, toPoly q ∣ toPoly f ∧ q.length ≤ f.length ∧ toPoly q ≠ 0) →
    ∀ g : List ℤ, toPoly g ∣ toPoly f → g.length ≤ f.length →
      ∀ c ∈ trialCalls F g, CallBound (deg f) (Nat.log 2 (normOne f)) f.length c
  | [], _, g, _, _ => by simp [trialCalls]
  | q :: F, hF, g, hg, hglen => by
    intro c hc
    rw [trialCalls] at hc
    obtain ⟨hq, hqlen, hq0⟩ := hF q List.mem_cons_self
    rcases List.mem_append.1 hc with hc | hc
    · exact sz_callsTrialOne_bound hf0 hq hqlen hq0 _ g hg hglen c hc
    · obtain ⟨h1, h2⟩ := sz_trialDivOne_snd hq0 (deg g) g
      exact trialCalls_bound hf0 F (fun q' hq' => hF q' (List.mem_cons_of_mem _ hq')) _
        (h1.trans hg) (h2.trans hglen) c hc

/-- The factors found by steps 2–3 divide `f'`, are nonzero, and are not longer than `f'`. -/
theorem sz_factorSqf_mem {f' : List ℤ} (hf' : (toPoly f').IsPrimitive) (hn' : 0 < deg f')
    (hR : discrResAbs f' ≠ 0) :
    ∀ q ∈ factorSqf f', toPoly q ∣ toPoly f' ∧ q.length ≤ f'.length ∧ toPoly q ≠ 0 := by
  obtain ⟨hirr, hprod⟩ := factorSqf_spec hf' hn' hR
  obtain ⟨hpp, hdegp, hsqp, -⟩ := smallPrime_discrResAbs_spec hn' hR
  have hpt : primeTest (smallPrime (discrResAbs f')) = true := (primeTest_iff _).2 hpp
  have : Fact (smallPrime (discrResAbs f')).Prime := ⟨hpp⟩
  rw [toPoly_toZMod] at hdegp hsqp
  have hlc : (Int.castRingHom (ZMod (smallPrime (discrResAbs f')))) (toPoly f').leadingCoeff ≠ 0 :=
    leadingCoeff_map_ne_zero_of_natDegree (by rw [← deg_eq]; exact hn') (by rw [hdegp, deg_eq])
  have hinv := sz_inv_iterate hf' hlc hsqp (sz_inv_init hn' hdegp hsqp) (deg f')
  intro q hq
  refine ⟨dvd_of_mem_prod_eq hprod hq, ?_, (hirr q hq).ne_zero⟩
  unfold factorSqf at hq
  rw [dite_eq_left hpt] at hq
  exact hinv.len₁ q hq

/-- `f₀ = sqfPart f` has `sqfDeg f + 1` entries. -/
theorem sz_length_sqfPart (f : List ℤ) : (sqfPart f).length = sqfDeg f + 1 := by
  simp [sqfPart, length_primPartZ, Cslib.LinearAlgebra.clearRow, sqfTList]

/-- `sqfDeg f ≤ deg f`. -/
theorem sz_sqfDeg_le (f : List ℤ) : sqfDeg f ≤ deg f := by
  unfold sqfDeg
  cases h : (List.range' 1 (deg f)).find? (fun k => !(sqfKer f k).isEmpty) with
  | none => simp
  | some k =>
    have hk := List.mem_of_find?_eq_some h
    rw [List.mem_range'_1] at hk
    rw [Option.getD_some]
    omega

/-! ### Every call is bounded -/

/-- **Every call made by algorithm (3.5) satisfies the bounds `CallBound`** ([LLL82, (3.4), (3.9),
proof of (3.6)]), for a primitive input `f` of positive degree, with `n = deg f`,
`λ = ⌊log₂ ‖f‖₁⌋` and `L` the length of the input list. -/
theorem calls35_bound {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) :
    ∀ c ∈ calls35 f, CallBound (deg f) (Nat.log 2 (normOne f)) f.length c := by
  have hf0 : toPoly f ≠ 0 := hf.ne_zero
  have hnL : deg f + 1 ≤ f.length := deg_lt_length (fun h' => hf0 ((trim_eq_nil_iff f).1 h'))
  intro c hc
  rw [calls35] at hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨le_rfl, sz_coeffBits hf0 dvd_rfl⟩
  by_cases hR : discrResAbs f = 0
  · rw [ite_eq_left hR] at hc
    obtain ⟨hdec, hf₀prim, hdeg₀, -, hR₀, hgf, -, -⟩ := sqfDecomp_spec hf hn
    have hf₀f : toPoly (sqfDecomp f).1 ∣ toPoly f := Dvd.intro _ hdec.symm
    have hsd : sqfDecomp f = (sqfPart f, divExactZ f (sqfPart f)) := by
      rw [sqfDecomp, ite_eq_left hR]
    have hlen₀ : (sqfDecomp f).1.length ≤ deg f + 1 := by
      rw [hsd, sz_length_sqfPart]
      have := sz_sqfDeg_le f
      omega
    have hglen : (sqfDecomp f).2.length ≤ f.length := by
      rw [hsd]
      exact (length_divExactZ_le _ _).trans (Nat.sub_le _ _)
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨le_rfl, sz_coeffBits hf0 dvd_rfl⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact sz_callsSqf_bound hf hn hf₀prim hdeg₀ hR₀ hf₀f (hlen₀.trans hnL)
        (sz_normOne_le hf0 hf₀f hlen₀) c hc
    · rw [callsTrial_eq] at hc
      refine trialCalls_bound hf0 _ (fun q hq => ?_) _ hgf hglen c hc
      obtain ⟨h1, h2, h3⟩ := sz_factorSqf_mem hf₀prim hdeg₀ hR₀ q hq
      exact ⟨h1.trans hf₀f, h2.trans (hlen₀.trans hnL), h3⟩
  · rw [ite_eq_right hR] at hc
    have hnorm : normOne f ≤ 2 ^ (2 * deg f + Nat.log 2 (normOne f) + 1) :=
      (sz_lt_pow_log _).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact sz_callsSqf_bound hf hn hf hn hR dvd_rfl le_rfl hnorm c hc

/-! ### The number of calls -/

/-- Upper bounds on the numbers of calls of each kind in a list of calls: resultants, `sqfDecomp`,
`smallPrime`, Berlekamp, Hensel lifts, reductions, `gcdF`, exact divisions. -/
structure SzCount (l : List LLLCall) (nr ns np nb nh nl ng nd : ℕ) : Prop where
  /-- Resultants. -/
  res : l.countP LLLCall.isResultant ≤ nr
  /-- Calls of `sqfDecomp`. -/
  sqf : l.countP LLLCall.isSqf ≤ ns
  /-- Calls of `smallPrime`. -/
  prime : l.countP LLLCall.isPrime ≤ np
  /-- Calls of Berlekamp's algorithm. -/
  berl : l.countP LLLCall.isBerl ≤ nb
  /-- Hensel lifts. -/
  hensel : l.countP LLLCall.isHensel ≤ nh
  /-- Reductions. -/
  lll : l.countP LLLCall.isLll ≤ nl
  /-- Calls of `gcdF`. -/
  gcd : l.countP LLLCall.isGcd ≤ ng
  /-- Exact divisions. -/
  div : l.countP LLLCall.isDivExact ≤ nd

namespace SzCount

variable {l l' : List LLLCall} {nr ns np nb nh nl ng nd nr' ns' np' nb' nh' nl' ng' nd' : ℕ}

/-- The empty list. -/
theorem nil : SzCount [] nr ns np nb nh nl ng nd :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- Weakening the bounds. -/
theorem mono (h : SzCount l nr ns np nb nh nl ng nd) (h1 : nr ≤ nr') (h2 : ns ≤ ns')
    (h3 : np ≤ np') (h4 : nb ≤ nb') (h5 : nh ≤ nh') (h6 : nl ≤ nl') (h7 : ng ≤ ng')
    (h8 : nd ≤ nd') : SzCount l nr' ns' np' nb' nh' nl' ng' nd' :=
  ⟨h.res.trans h1, h.sqf.trans h2, h.prime.trans h3, h.berl.trans h4, h.hensel.trans h5,
    h.lll.trans h6, h.gcd.trans h7, h.div.trans h8⟩

/-- The counts add up over `++`. -/
theorem append (h : SzCount l nr ns np nb nh nl ng nd)
    (h' : SzCount l' nr' ns' np' nb' nh' nl' ng' nd') :
    SzCount (l ++ l') (nr + nr') (ns + ns') (np + np') (nb + nb') (nh + nh') (nl + nl')
      (ng + ng') (nd + nd') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [List.countP_append]
  · exact Nat.add_le_add h.res h'.res
  · exact Nat.add_le_add h.sqf h'.sqf
  · exact Nat.add_le_add h.prime h'.prime
  · exact Nat.add_le_add h.berl h'.berl
  · exact Nat.add_le_add h.hensel h'.hensel
  · exact Nat.add_le_add h.lll h'.lll
  · exact Nat.add_le_add h.gcd h'.gcd
  · exact Nat.add_le_add h.div h'.div

/-- The counts of `c :: l`. -/
theorem cons (c : LLLCall) (h : SzCount l nr ns np nb nh nl ng nd) :
    SzCount (c :: l) (nr + if c.isResultant then 1 else 0) (ns + if c.isSqf then 1 else 0)
      (np + if c.isPrime then 1 else 0) (nb + if c.isBerl then 1 else 0)
      (nh + if c.isHensel then 1 else 0) (nl + if c.isLll then 1 else 0)
      (ng + if c.isGcd then 1 else 0) (nd + if c.isDivExact then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [List.countP_cons]
  · exact Nat.add_le_add_right h.res _
  · exact Nat.add_le_add_right h.sqf _
  · exact Nat.add_le_add_right h.prime _
  · exact Nat.add_le_add_right h.berl _
  · exact Nat.add_le_add_right h.hensel _
  · exact Nat.add_le_add_right h.lll _
  · exact Nat.add_le_add_right h.gcd _
  · exact Nat.add_le_add_right h.div _

/-- Prepending a resultant. -/
theorem cons_resultant (g : List ℤ) (h : SzCount l nr ns np nb nh nl ng nd) :
    SzCount (LLLCall.resultant g :: l) (nr + 1) ns np nb nh nl ng nd := by
  simpa [LLLCall.isResultant, LLLCall.isSqf, LLLCall.isPrime, LLLCall.isBerl, LLLCall.isHensel,
    LLLCall.isLll, LLLCall.isGcd, LLLCall.isDivExact] using h.cons (LLLCall.resultant g)

/-- Prepending a call of `sqfDecomp`. -/
theorem cons_sqf (g : List ℤ) (h : SzCount l nr ns np nb nh nl ng nd) :
    SzCount (LLLCall.sqf g :: l) nr (ns + 1) np nb nh nl ng nd := by
  simpa [LLLCall.isResultant, LLLCall.isSqf, LLLCall.isPrime, LLLCall.isBerl, LLLCall.isHensel,
    LLLCall.isLll, LLLCall.isGcd, LLLCall.isDivExact] using h.cons (LLLCall.sqf g)

/-- Prepending a call of `smallPrime`. -/
theorem cons_prime (N : ℕ) (h : SzCount l nr ns np nb nh nl ng nd) :
    SzCount (LLLCall.prime N :: l) nr ns (np + 1) nb nh nl ng nd := by
  simpa [LLLCall.isResultant, LLLCall.isSqf, LLLCall.isPrime, LLLCall.isBerl, LLLCall.isHensel,
    LLLCall.isLll, LLLCall.isGcd, LLLCall.isDivExact] using h.cons (LLLCall.prime N)

/-- Prepending a call of Berlekamp's algorithm. -/
theorem cons_berl (p : ℕ) (g : List ℤ) (h : SzCount l nr ns np nb nh nl ng nd) :
    SzCount (LLLCall.berl p g :: l) nr ns np (nb + 1) nh nl ng nd := by
  simpa [LLLCall.isResultant, LLLCall.isSqf, LLLCall.isPrime, LLLCall.isBerl, LLLCall.isHensel,
    LLLCall.isLll, LLLCall.isGcd, LLLCall.isDivExact] using h.cons (LLLCall.berl p g)

/-- Prepending a Hensel lift. -/
theorem cons_hensel (p : ℕ) (F H G : List ℤ) (k : ℕ) (h : SzCount l nr ns np nb nh nl ng nd) :
    SzCount (LLLCall.hensel p F H G k :: l) nr ns np nb (nh + 1) nl ng nd := by
  simpa [LLLCall.isResultant, LLLCall.isSqf, LLLCall.isPrime, LLLCall.isBerl, LLLCall.isHensel,
    LLLCall.isLll, LLLCall.isGcd, LLLCall.isDivExact] using h.cons (LLLCall.hensel p F H G k)

/-- Prepending a reduction. -/
theorem cons_lll (m : ℕ) (z : Fin (m + 1) → Fin (m + 1) → ℤ)
    (h : SzCount l nr ns np nb nh nl ng nd) :
    SzCount (LLLCall.lll m z :: l) nr ns np nb nh (nl + 1) ng nd := by
  simpa [LLLCall.isResultant, LLLCall.isSqf, LLLCall.isPrime, LLLCall.isBerl, LLLCall.isHensel,
    LLLCall.isLll, LLLCall.isGcd, LLLCall.isDivExact] using h.cons (LLLCall.lll m z)

/-- Prepending a call of `gcdF`. -/
theorem cons_gcd (a b : List ℚ) (h : SzCount l nr ns np nb nh nl ng nd) :
    SzCount (LLLCall.gcd a b :: l) nr ns np nb nh nl (ng + 1) nd := by
  simpa [LLLCall.isResultant, LLLCall.isSqf, LLLCall.isPrime, LLLCall.isBerl, LLLCall.isHensel,
    LLLCall.isLll, LLLCall.isGcd, LLLCall.isDivExact] using h.cons (LLLCall.gcd a b)

/-- Prepending an exact division. -/
theorem cons_divExact (F G : List ℤ) (h : SzCount l nr ns np nb nh nl ng nd) :
    SzCount (LLLCall.divExact F G :: l) nr ns np nb nh nl ng (nd + 1) := by
  simpa [LLLCall.isResultant, LLLCall.isSqf, LLLCall.isPrime, LLLCall.isBerl, LLLCall.isHensel,
    LLLCall.isLll, LLLCall.isGcd, LLLCall.isDivExact] using h.cons (LLLCall.divExact F G)

/-- The counts of a `flatMap` over `range d`. -/
theorem flatMap_range {g : ℕ → List LLLCall} (h : ∀ i, SzCount (g i) nr ns np nb nh nl ng nd) :
    ∀ d : ℕ, SzCount ((List.range d).flatMap g) (d * nr) (d * ns) (d * np) (d * nb) (d * nh)
      (d * nl) (d * ng) (d * nd)
  | 0 => nil
  | d + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ((flatMap_range h d).append (h d)).mono (le_of_eq (Nat.succ_mul _ _).symm)
      (le_of_eq (Nat.succ_mul _ _).symm) (le_of_eq (Nat.succ_mul _ _).symm)
      (le_of_eq (Nat.succ_mul _ _).symm) (le_of_eq (Nat.succ_mul _ _).symm)
      (le_of_eq (Nat.succ_mul _ _).symm) (le_of_eq (Nat.succ_mul _ _).symm)
      (le_of_eq (Nat.succ_mul _ _).symm)

end SzCount

private theorem gcdCallsFrom_count : ∀ (bs : List (List ℤ)) (G : List ℚ),
    SzCount (gcdCallsFrom G bs) 0 0 0 0 0 0 bs.length 0
  | [], _ => SzCount.nil
  | _ :: bs, _ => (gcdCallsFrom_count bs _).cons_gcd _ _

/-- The calls of algorithm (3.1): one reduction, and at most `m + 1` `gcdF` calls, only on
success. -/
theorem sz_calls31_count (p k : ℕ) (f H : List ℤ) (m : ℕ) :
    SzCount (calls31 p k f H m) 0 0 0 0 0 1 (if (alg31 p k f H m).isSome then m + 1 else 0) 0 := by
  rw [sz_alg31_isSome, calls31]
  refine SzCount.cons_lll _ _ ?_
  generalize LLL.lllInt (latBasis ((p : ℤ) ^ k) H (deg H) m) = b
  generalize test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg H)) b = ok
  cases hok : ok 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact SzCount.nil
  · simp only [↓reduceIte]
    rw [gcdCalls_eq]
    refine (gcdCallsFrom_count _ _).mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_ le_rfl
    simp only [firstRows, List.length_map, List.length_range]
    exact (lastIdx_spec ok (m + 1)).1

/-- The calls of (3.1) for a sequence of values of `m`, up to the first success: one reduction
per value, and the `gcdF` calls of the successful value only. -/
theorem sz_calls31Seq_count (p k : ℕ) (f H : List ℤ) {M : ℕ} :
    ∀ ms : List ℕ, (∀ m ∈ ms, m + 1 ≤ M) →
      SzCount (calls31Seq p k f H ms) 0 0 0 0 0 ms.length M 0
  | [], _ => SzCount.nil
  | m :: ms, hms => by
    have h1 := sz_calls31_count p k f H m
    have h2 := sz_calls31Seq_count p k f H ms
      (fun m' hm' => hms m' (List.mem_cons_of_mem _ hm'))
    have hmM := hms m List.mem_cons_self
    rw [calls31Seq, List.length_cons]
    by_cases hs : (alg31 p k f H m).isSome = true
    · rw [ite_eq_left hs] at h1 ⊢
      exact (h1.append (SzCount.nil : SzCount [] 0 0 0 0 0 0 0 0)).mono (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [ite_eq_right hs] at h1 ⊢
      exact (h1.append h2).mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)

/-- The calls of algorithm (3.3): at most one Hensel lift, `⌊log₂ n⌋ + 1` reductions and `n`
`gcdF` calls. -/
theorem sz_calls33_count {p : ℕ} [Fact p.Prime] (f₂ h : List ℤ) {n : ℕ} (hn : 1 ≤ n)
    (hdeg : deg f₂ ≤ n) : SzCount (calls33 p f₂ h) 0 0 0 0 1 (Nat.log 2 n + 1) n 0 := by
  by_cases hl : deg h = deg f₂
  · rw [calls33, ite_eq_left hl]
    exact SzCount.nil
  rw [calls33, ite_eq_right hl]
  have hms : ∀ m ∈ mSeq (deg f₂) (deg h), m + 1 ≤ n := by
    intro m hm
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
    have := Nat.div_le_self (deg f₂ - 1) (2 ^ i)
    omega
  have hlen : (mSeq (deg f₂) (deg h)).length ≤ Nat.log 2 n + 1 := by
    simp only [mSeq, List.length_map, List.length_reverse, List.length_range]
    have h1 : (deg f₂ - 1) / deg h ≤ n := (Nat.div_le_self _ _).trans (by omega)
    have h2 := Nat.log_mono_right (b := 2) h1
    omega
  refine SzCount.cons_hensel _ _ _ _ _ ?_
  exact (sz_calls31Seq_count p _ f₂ _ _ hms).mono le_rfl le_rfl le_rfl le_rfl le_rfl hlen le_rfl
    le_rfl

/-- The calls of one pass of the third step. -/
theorem sz_step_count {p : ℕ} [Fact p.Prime] (s : List (List ℤ) × List ℤ × List (List (ZMod p)))
    {n : ℕ} (hn : 1 ≤ n) (hdeg : deg s.2.1 ≤ n) :
    SzCount (calls35Step p s) 0 0 0 0 1 (Nat.log 2 n + 1) n 1 := by
  rcases sz_step_cases p s with ⟨-, h2⟩ | ⟨hb, rest, -, -, -, h2⟩
  · rw [h2]
    exact SzCount.nil
  · rw [h2]
    exact ((sz_calls33_count _ _ hn hdeg).append
      ((SzCount.nil : SzCount [] 0 0 0 0 0 0 0 0).cons_divExact _ _)).mono (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The counts of Berlekamp's algorithm and of the passes of the third step. -/
theorem sz_callsSqf_count_core {f' : List ℤ} {p : ℕ} [Fact p.Prime]
    (hf' : (toPoly f').IsPrimitive) (hn' : 0 < deg f')
    (hdegp : (polyMod p (toPoly f')).natDegree = deg f')
    (hsqp : Squarefree (polyMod p (toPoly f'))) {n : ℕ} (hn'n : deg f' ≤ n) :
    SzCount (LLLCall.berl p f' :: (List.range (deg f')).flatMap (fun i => calls35Step p
      ((step35 p)^[i] ([], f', berlekamp p (toZMod p f')))))
      0 0 0 1 (deg f') (deg f' * (Nat.log 2 n + 1)) (deg f' * n) (deg f') := by
  have hlc : (Int.castRingHom (ZMod p)) (toPoly f').leadingCoeff ≠ 0 :=
    leadingCoeff_map_ne_zero_of_natDegree (by rw [← deg_eq]; exact hn') (by rw [hdegp, deg_eq])
  have hinv := sz_inv_iterate hf' hlc hsqp (sz_inv_init hn' hdegp hsqp)
  have hdeg : ∀ i, deg ((step35 p)^[i] ([], f', berlekamp p (toZMod p f'))).2.1 ≤ n := by
    intro i
    have h1 := (hinv i).inv.dvd
    rw [deg_eq]
    exact (natDegree_le_of_dvd h1 hf'.ne_zero).trans (by rw [← deg_eq]; exact hn'n)
  refine SzCount.cons_berl _ _ ?_
  exact (SzCount.flatMap_range (fun i => sz_step_count _ (by omega) (hdeg i)) (deg f')).mono
    (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl le_rfl (by omega)

/-- The calls of steps 2–3 of (3.5) on `f'` of degree `≤ n`. -/
theorem sz_callsSqf_count {f' : List ℤ} (hf' : (toPoly f').IsPrimitive) (hn' : 0 < deg f')
    (hR : discrResAbs f' ≠ 0) {n : ℕ} (hn'n : deg f' ≤ n) :
    SzCount (callsSqf f') 1 0 1 1 (deg f') (deg f' * (Nat.log 2 n + 1)) (deg f' * n)
      (deg f') := by
  obtain ⟨hpp, hdegp, hsqp, -⟩ := smallPrime_discrResAbs_spec hn' hR
  have hpt : primeTest (smallPrime (discrResAbs f')) = true := (primeTest_iff _).2 hpp
  have : Fact (smallPrime (discrResAbs f')).Prime := ⟨hpp⟩
  rw [toPoly_toZMod] at hdegp hsqp
  rw [callsSqf, dite_eq_left hpt]
  exact SzCount.cons_resultant _ (SzCount.cons_prime _
    (sz_callsSqf_count_core hf' hn' hdegp hsqp hn'n))

/-- The trial divisions by one factor with fuel `F`: at most `2F` exact divisions. -/
theorem sz_callsTrialOne_count (q : List ℤ) : ∀ (fuel : ℕ) (g : List ℤ),
    SzCount (callsTrialOne q fuel g) 0 0 0 0 0 0 0 (2 * fuel)
  | 0, _ => SzCount.nil
  | fuel + 1, g => by
    rw [callsTrialOne]
    by_cases hd : dvdZTest q g = true
    · rw [ite_eq_left hd]
      exact (((sz_callsTrialOne_count q fuel _).cons_divExact _ _).cons_divExact _ _).mono
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [ite_eq_right hd]
      exact ((SzCount.nil : SzCount [] 0 0 0 0 0 0 0 0).cons_divExact _ _).mono
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem trialCalls_count {f : List ℤ} (hf0 : toPoly f ≠ 0) :
    ∀ (F : List (List ℤ)), (∀ q ∈ F, toPoly q ≠ 0) → ∀ g : List ℤ, toPoly g ∣ toPoly f →
      SzCount (trialCalls F g) 0 0 0 0 0 0 0 (2 * (deg f * F.length))
  | [], _, _, _ => SzCount.nil
  | q :: F, hF, g, hg => by
    rw [trialCalls]
    have hq0 := hF q List.mem_cons_self
    obtain ⟨h1, -⟩ := sz_trialDivOne_snd hq0 (deg g) g
    have hdg : deg g ≤ deg f := by
      rw [deg_eq, deg_eq]
      exact natDegree_le_of_dvd hg hf0
    have ih := trialCalls_count hf0 F (fun q' hq' => hF q' (List.mem_cons_of_mem _ hq')) _
      (h1.trans hg)
    refine ((sz_callsTrialOne_count q (deg g) g).append ih).mono (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ?_
    rw [List.length_cons, Nat.mul_succ]
    omega

/-- A pass of the third step finds at most one factor. -/
theorem sz_step35_length_fst {p : ℕ} [Fact p.Prime]
    (s : List (List ℤ) × List ℤ × List (List (ZMod p))) :
    (step35 p s).1.length ≤ s.1.length + 1 := by
  rcases sz_step_cases p s with ⟨h1, -⟩ | ⟨hb, rest, -, -, h1, -⟩
  · rw [h1]
    omega
  · rw [h1]
    simp

/-- `i` passes of the third step find at most `i` factors. -/
theorem sz_iterate_length_fst {p : ℕ} [Fact p.Prime]
    (s : List (List ℤ) × List ℤ × List (List (ZMod p))) :
    ∀ i, ((step35 p)^[i] s).1.length ≤ s.1.length + i
  | 0 => by simp
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    have h1 := sz_iterate_length_fst s i
    have h2 := sz_step35_length_fst ((step35 p)^[i] s)
    omega

/-- Steps 2–3 find at most `deg f` factors. -/
theorem sz_factorSqf_length (f : List ℤ) : (factorSqf f).length ≤ deg f := by
  unfold factorSqf
  split
  · rename_i hp
    have : Fact (smallPrime (discrResAbs f)).Prime := ⟨(primeTest_iff _).1 hp⟩
    exact (sz_iterate_length_fst _ (deg f)).trans (by simp)
  · simp

/-- **The numbers of calls of each kind made by algorithm (3.5)**, for a primitive `f` of degree
`n > 0`: `2` resultants, at most one `sqfDecomp`, one `smallPrime`, one Berlekamp, `n` Hensel lifts,
`n (⌊log₂ n⌋ + 1)` reductions, `n²` `gcdF` calls and `n + 2n²` exact divisions. -/
theorem sz_calls35_count {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) :
    SzCount (calls35 f) 2 1 1 1 (deg f) (deg f * (Nat.log 2 (deg f) + 1)) (deg f ^ 2)
      (deg f + 2 * deg f ^ 2) := by
  have hf0 : toPoly f ≠ 0 := hf.ne_zero
  rw [calls35]
  by_cases hR : discrResAbs f = 0
  · rw [ite_eq_left hR, callsTrial_eq]
    obtain ⟨hdec, hf₀prim, hdeg₀, -, hR₀, hgf, -, -⟩ := sqfDecomp_spec hf hn
    have hf₀f : toPoly (sqfDecomp f).1 ∣ toPoly f := Dvd.intro _ hdec.symm
    have hn₀ : deg (sqfDecomp f).1 ≤ deg f := by
      rw [deg_eq, deg_eq]
      exact natDegree_le_of_dvd hf₀f hf0
    have hS := sz_callsSqf_count hf₀prim hdeg₀ hR₀ hn₀
    have hT := trialCalls_count hf0 (factorSqf (sqfDecomp f).1)
      (fun q hq => (sz_factorSqf_mem hf₀prim hdeg₀ hR₀ q hq).2.2) _ hgf
    have hFl := (sz_factorSqf_length (sqfDecomp f).1).trans hn₀
    refine (((hS.append hT).cons_sqf _).cons_resultant _).mono (by omega) (by omega) (by omega)
      (by omega) (by omega) ?_ ?_ ?_
    · have := Nat.mul_le_mul_right (Nat.log 2 (deg f) + 1) hn₀
      omega
    · have := Nat.mul_le_mul_right (deg f) hn₀
      rw [sq]
      omega
    · have := Nat.mul_le_mul_left (deg f) hFl
      rw [sq]
      omega
  · rw [ite_eq_right hR]
    have hS := sz_callsSqf_count hf hn hR (le_refl (deg f))
    refine (hS.cons_resultant _).mono (by omega) (by omega) (by omega) (by omega) (by omega)
      le_rfl ?_ (by omega)
    rw [sq]

/-- **The number of reductions**: at most `n (⌊log₂ n⌋ + 1)`. -/
theorem calls35_countP_lll {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) :
    (calls35 f).countP LLLCall.isLll ≤ deg f * (Nat.log 2 (deg f) + 1) :=
  (sz_calls35_count hf hn).lll

/-- **The number of Hensel lifts**: at most `n`. -/
theorem calls35_countP_hensel {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) :
    (calls35 f).countP LLLCall.isHensel ≤ deg f :=
  (sz_calls35_count hf hn).hensel

/-- **The number of `gcdF` calls**: at most `n²`. -/
theorem calls35_countP_gcd {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) :
    (calls35 f).countP LLLCall.isGcd ≤ deg f ^ 2 :=
  (sz_calls35_count hf hn).gcd

/-- **The number of exact divisions**: at most `n + 2n²`. -/
theorem calls35_countP_divExact {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) :
    (calls35 f).countP LLLCall.isDivExact ≤ deg f + 2 * deg f ^ 2 :=
  (sz_calls35_count hf hn).div

/-- **The number of resultants**: at most `2`. -/
theorem calls35_countP_resultant {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) :
    (calls35 f).countP LLLCall.isResultant ≤ 2 :=
  (sz_calls35_count hf hn).res

/-- **`sqfDecomp` is called at most once.** -/
theorem calls35_countP_sqf {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) :
    (calls35 f).countP LLLCall.isSqf ≤ 1 :=
  (sz_calls35_count hf hn).sqf

/-- **`smallPrime` is called at most once.** -/
theorem calls35_countP_prime {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) :
    (calls35 f).countP LLLCall.isPrime ≤ 1 :=
  (sz_calls35_count hf hn).prime

/-- **Berlekamp's algorithm is called at most once.** -/
theorem calls35_countP_berl {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) :
    (calls35 f).countP LLLCall.isBerl ≤ 1 :=
  (sz_calls35_count hf hn).berl

/-- **The number of calls**: `(calls35 f).length ≤ 5 (n + 1)²`. -/
theorem calls35_length_le {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) :
    (calls35 f).length ≤ 5 * (deg f + 1) ^ 2 := by
  have h := sz_calls35_count hf hn
  have h1 := h.res
  have h2 := h.sqf
  have h3 := h.prime
  have h4 := h.berl
  have h5 := h.hensel
  have h6 := h.lll
  have h7 := h.gcd
  have h8 := h.div
  have hlog : Nat.log 2 (deg f) + 1 ≤ deg f := by
    have := Nat.log_lt_self 2 (show deg f ≠ 0 by omega)
    omega
  have hm : deg f * (Nat.log 2 (deg f) + 1) ≤ deg f * deg f := Nat.mul_le_mul_left _ hlog
  have e : (deg f + 1) ^ 2 = deg f * deg f + 2 * deg f + 1 := by ring
  rw [sz_length_eq_sum_countP, e]
  rw [sq] at h7 h8
  omega

/-! ### The shape of the bounds -/

/-- `coeffBits n λ ≤ n + λ + 1`. -/
theorem coeffBits_le_add (n lam : ℕ) : coeffBits n lam ≤ n + lam + 1 := by
  unfold coeffBits
  omega

/-- `primeArgBits n λ ≤ 5 (n + λ + 1)²`. -/
theorem primeArgBits_le_sq (n lam : ℕ) : primeArgBits n lam ≤ 5 * (n + lam + 1) ^ 2 := by
  unfold primeArgBits
  nlinarith [Nat.zero_le (n * lam), Nat.zero_le (lam ^ 2), Nat.zero_le n, Nat.zero_le lam]

/-- `pBound n λ ≤ 301 (n + λ + 1)²`. -/
theorem pBound_le_sq (n lam : ℕ) : pBound n lam ≤ 301 * (n + lam + 1) ^ 2 := by
  unfold pBound
  nlinarith [Nat.zero_le (n * lam), Nat.zero_le (lam ^ 2), Nat.zero_le n, Nat.zero_le lam]

/-- `⌊log₂ pBound⌋ ≤ 2(n + λ + 1) + 8`. -/
theorem sz_log_pBound_le (n lam : ℕ) : Nat.log 2 (pBound n lam) ≤ 2 * (n + lam + 1) + 8 := by
  have h1 := pBound_le_sq n lam
  have h2 : (n + lam + 1) ^ 2 < 2 ^ (2 * (n + lam + 1)) := by
    rw [pow_mul]
    norm_num
    exact LLL.sq_lt_four_pow _
  apply sz_log_le_of_lt
  calc pBound n lam ≤ 301 * (n + lam + 1) ^ 2 := h1
    _ < 2 ^ 9 * 2 ^ (2 * (n + lam + 1)) := by omega
    _ = 2 ^ (2 * (n + lam + 1) + 8 + 1) := by
        rw [← pow_add]
        congr 1
        omega

/-- `kBound n λ ≤ 8 (n + λ + 1)²`. -/
theorem kBound_le_sq (n lam : ℕ) : kBound n lam ≤ 8 * (n + lam + 1) ^ 2 := by
  unfold kBound
  nlinarith [Nat.zero_le (n * lam), Nat.zero_le (lam ^ 2), Nat.zero_le n, Nat.zero_le lam]

/-- `pkBits n λ ≤ 18 (n + λ + 1)²`. -/
theorem pkBits_le_sq (n lam : ℕ) : pkBits n lam ≤ 18 * (n + lam + 1) ^ 2 := by
  have h4 := sz_log_pBound_le n lam
  have h5 : n + lam + 1 ≤ (n + lam + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h6 := kBound_le_sq n lam
  unfold kBound at h6
  unfold pkBits
  omega

/-- `rowBits n λ ≤ 19 (n + λ + 1)³`. -/
theorem rowBits_le_cube (n lam : ℕ) : rowBits n lam ≤ 19 * (n + lam + 1) ^ 3 := by
  have h1 := pkBits_le_sq n lam
  have hN : 1 ≤ (n + lam + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  unfold rowBits
  calc n * (pkBits n lam + 1) ≤ (n + lam + 1) * (19 * (n + lam + 1) ^ 2) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = 19 * (n + lam + 1) ^ 3 := by ring

/-- `gcdBits n λ ≤ 21 (n + λ + 1)³`. -/
theorem gcdBits_le_cube (n lam : ℕ) : gcdBits n lam ≤ 21 * (n + lam + 1) ^ 3 := by
  have h1 := rowBits_le_cube n lam
  have h2 : n + lam + 1 ≤ (n + lam + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold gcdBits
  omega

/-- `lllBits n λ ≤ 160 (n + λ + 1)³`. -/
theorem lllBits_le_cube (n lam : ℕ) : lllBits n lam ≤ 160 * (n + lam + 1) ^ 3 := by
  have h1 := pkBits_le_sq n lam
  have h2 : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have h3 : n + lam + 1 ≤ (n + lam + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  unfold lllBits
  calc 4 * n * (Nat.log 2 n + 2 * pkBits n lam + 3)
      ≤ (4 * (n + lam + 1)) * (40 * (n + lam + 1) ^ 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = 160 * (n + lam + 1) ^ 3 := by ring

/-- `pkBits n λ = ⌊log₂ pBound n λ⌋ + kBound n λ`. -/
theorem sz_pkBits_eq (n lam : ℕ) : pkBits n lam = Nat.log 2 (pBound n lam) + kBound n lam := by
  unfold pkBits kBound
  omega

/-- `kBound n λ ≤ 7 (n + 1)(n + λ + 1)`: `O(n² + n log ‖f‖₁)`. -/
theorem kBound_le_mul (n lam : ℕ) : kBound n lam ≤ 7 * ((n + 1) * (n + lam + 1)) := by
  unfold kBound
  nlinarith [Nat.zero_le (n * lam), Nat.zero_le n, Nat.zero_le lam]

/-- `pkBits n λ ≤ 17 (n + 1)(n + λ + 1)`: `O(n² + n log ‖f‖₁)`, as in the proof of
[LLL82, (3.4)]. -/
theorem pkBits_le_mul (n lam : ℕ) : pkBits n lam ≤ 17 * ((n + 1) * (n + lam + 1)) := by
  have h1 := sz_log_pBound_le n lam
  have h2 := kBound_le_mul n lam
  have h3 : n + lam + 1 ≤ (n + 1) * (n + lam + 1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [sz_pkBits_eq]
  omega

/-- `rowBits n λ ≤ 18 (n + 1)² (n + λ + 1)`: `O(n³ + n² log ‖f‖₁)`. -/
theorem rowBits_le_mul (n lam : ℕ) : rowBits n lam ≤ 18 * ((n + 1) ^ 2 * (n + lam + 1)) := by
  have h1 := pkBits_le_mul n lam
  have h3 : n + lam + 1 ≤ (n + 1) * (n + lam + 1) := Nat.le_mul_of_pos_left _ (by omega)
  unfold rowBits
  calc n * (pkBits n lam + 1) ≤ (n + 1) * (18 * ((n + 1) * (n + lam + 1))) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = 18 * ((n + 1) ^ 2 * (n + lam + 1)) := by ring

/-- `gcdBits n λ ≤ 20 (n + 1)² (n + λ + 1)`: `O(n³ + n² log ‖f‖₁)`. -/
theorem gcdBits_le_mul (n lam : ℕ) : gcdBits n lam ≤ 20 * ((n + 1) ^ 2 * (n + lam + 1)) := by
  have h1 := rowBits_le_mul n lam
  have h2 : n + 1 ≤ (n + 1) ^ 2 * (n + lam + 1) := by
    calc n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      _ ≤ (n + 1) ^ 2 * (n + lam + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold gcdBits
  omega

/-- **The integers of the reduction algorithm**: `lllBits n λ ≤ 152 (n + 1)² (n + λ + 1)`, i.e.
`O(n³ + n² log ‖f‖₁)` bits, the shape of [LLL82, (3.4), (3.6)]. -/
theorem lllBits_le_mul (n lam : ℕ) : lllBits n lam ≤ 152 * ((n + 1) ^ 2 * (n + lam + 1)) := by
  have h1 := pkBits_le_mul n lam
  have h2 : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have h3 : n + lam + 1 ≤ (n + 1) * (n + lam + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h4 : n + 1 ≤ (n + 1) * (n + lam + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold lllBits
  calc 4 * n * (Nat.log 2 n + 2 * pkBits n lam + 3)
      ≤ (4 * (n + 1)) * (38 * ((n + 1) * (n + lam + 1))) := Nat.mul_le_mul (by omega) (by omega)
    _ = 152 * ((n + 1) ^ 2 * (n + lam + 1)) := by ring

end ShortestVectorLIP.Factoring
