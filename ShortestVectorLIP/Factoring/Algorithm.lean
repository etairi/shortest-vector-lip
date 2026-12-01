import ShortestVectorLIP.Factoring.Lattice
import ShortestVectorLIP.Factoring.Berlekamp
import ShortestVectorLIP.Factoring.Resultant
import ShortestVectorLIP.LLL.Integral

/-!
# The algorithms of [LLL82, §3]: (3.1), (3.3), (3.5)

A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
coefficients*, Math. Ann. 261 (1982) 515–534, §3 ("Description of the algorithm").

"Denote by `f` a primitive polynomial in `ℤ[X]` of degree `n`, with `n > 0`. In this section we
describe an algorithm that factors `f` into irreducible factors in `ℤ[X]`. We begin with two
auxiliary algorithms." This file defines the three algorithms as computable functions on
coefficient lists (lowest degree first, read by `toPoly`), with every loop driven by explicit
fuel, and proves the facts about them that do not need the propositions of §2. Their correctness
((3.6)) is in `ShortestVectorLIP.Factoring.Correct`.

## Algorithm (3.1) (`alg31 p k f h m`)

"Suppose that, in addition to `f` and `n`, a prime number `p`, a positive integer `k` and a
polynomial `h ∈ ℤ[X]` are given satisfying (2.1), (2.2), (2.3), and (2.4). Assume that the
coefficients of `h` are reduced modulo `p^k` … Let further an integer `m ≥ l` be given, and assume
that inequality (2.14) is satisfied … Let `L` be the lattice defined in (2.6), with basis
`{p^k X^i : 0 ≤ i < l} ∪ {h X^j : 0 ≤ j ≤ m − l}`. Applying algorithm (1.15) we find a reduced basis
`b_1, b_2, …, b_{m+1}` for `L`. If `|b_1| ≥ (p^{kl}/|f|^m)^{1/n}` then by (2.13) we have
`deg(h₀) > m`, and the algorithm stops. If `|b_1| < (p^{kl}/|f|^m)^{1/n}` then by (2.13) and (2.16)
we have `deg(h₀) ≤ m` and `h₀ = gcd(b_1, b_2, …, b_t)` with `t` as in (2.16)."

`alg31` builds `latBasis` (`Lattice.lean`), reduces it with the integral algorithm `LLL.lllInt` of
§1, tests (2.15) in the integer form `|f|^{2m} |b_1|^{2n} < (p^k)^{2l}` (`test217`, see
`cond_2_15_iff`), finds `t` as `1 +` the largest index satisfying (2.17) (`lastIdx`, one pass), and
returns `some (gcdPrim [b_1, …, b_t])`, or `none` when the test fails.

**Deviation (the gcd).** LLL82 compute `gcd(b_1, …, b_t)` "by repeated application of the
subresultant algorithm described in [7, Sect. 4.6.1]". `gcdPrim` instead computes the monic gcd
over `ℚ` by Euclid's algorithm (`gcdF`, folded over the list), clears denominators
(cslib-frontier's `clearRow`) and takes the primitive part with positive leading coefficient
(`primPartZ`), then removes trailing zeros (`trim`). By Gauss's lemma this is the gcd in `ℤ[X]`
up to sign whenever it is primitive (`gcdPrim_spec`). The sizes of the intermediate rationals of
Euclid's algorithm are not bounded here (only the inputs of each `gcdF` call are, in
`ShortestVectorLIP.Factoring.Sizes`).

## Algorithm (3.3) (`alg33 p f h`)

"Write `l = deg(h)`. If `l = n` then `h₀ = f`, and the algorithm stops. Let now `l < n`. We first
calculate the least positive integer `k` for which (2.14) holds with `m` replaced by `n − 1`:
`p^{kl} > 2^{(n−1)n/2} (2(n−1) choose n−1)^{n/2} |f|^{2n−1}`. Next we modify `h`, without changing
`(h mod p)`, in such a way that (2.2) holds for the value of `k` just calculated … This can be
accomplished by the use of Hensel's lemma … Let `u` be the greatest integer for which
`l ≤ (n − 1)/2^u`. We perform algorithm (3.1) for each of the values `m = [(n−1)/2^u],
[(n−1)/2^{u−1}], …, [(n−1)/2], n − 1` in succession, with `[x]` denoting the greatest integer
`≤ x`; but we stop as soon as for one of these values of `m` algorithm (3.1) succeeds in
determining `h₀`. If this does not occur for any `m` in the sequence then `deg(h₀) > n − 1`, so
`h₀ = f` and we stop."

* `bound33 n F = 2^{(n−1)n} C(2(n−1), n−1)^n F^{2n−1}` is the square of the right-hand side
  (`F = |f|²`); `leastK p l B` is the least `k ≥ 1` with `B < (p^k)^{2l}`, searched with fuel
  `⌊log₂ B⌋ + 1` (`leastK_spec`: the fuel suffices; the inequality is (3.3)'s by `cond_3_3_iff`).
* The lift is `henselLift` (`Hensel.lean`) with the cofactor `henselCofactor p f h`
  (`(f mod p) / (h mod p)` by exact division in `𝔽ₚ[X]`, lifted to `[0, p)`).
* `mSeq n l` is the sequence of `m`, with `u = ⌊log₂ ⌊(n − 1)/l⌋⌋` (`mSeq_u_spec`: the greatest
  `u` with `l · 2^u ≤ n − 1`, i.e. `l ≤ (n − 1)/2^u`); the loop is `List.findSome?`, which stops at
  the first success.

## Algorithm (3.5) (`factor35 f`)

"The first step is to calculate the resultant `R(f, f′)` … If `R(f, f′) = 0` then `f` and `f′`
have a greatest common divisor `g` in `ℤ[X]` of positive degree … Assume now that
`R(f, f′) ≠ 0`. In the second step we determine the smallest prime number `p` not dividing
`R(f, f′)`, and we decompose `(f mod p)` into irreducible factors in `𝔽ₚ[X]` by means of
Berlekamp's algorithm … In the third step we assume that we know a decomposition `f = f₁f₂` in
`ℤ[X]` such that the complete factorizations of `f₁` in `ℤ[X]` and `(f₂ mod p)` in `𝔽ₚ[X]` are
known. At the start we can take `f₁ = 1`, `f₂ = f`. In this situation we proceed as follows. If
`f₂ = ±1` then `f = ±f₁` is completely factored in `ℤ[X]`, and the algorithm stops. Suppose now
that `f₂` has positive degree, and choose an irreducible factor `(h mod p)` of `(f₂ mod p)` in
`𝔽ₚ[X]`. We may assume that the coefficients of `h` are reduced modulo `p` and that `h` has
leading coefficient `1`. Then we are in the situation described at the start of algorithm (3.3),
with `f₂` in the role of `f`, and we use that algorithm to find the irreducible factor `h₀` of `f₂`
in `ℤ[X]` for which `(h mod p)` divides `(h₀ mod p)`. We now replace `f₁` and `f₂` by `f₁h₀` and
`f₂/h₀`, respectively, and from the list of irreducible factors of `(f₂ mod p)` we delete those that
divide `(h₀ mod p)`. After this we return to the beginning of the third step. … Suppose now that
`R(f, f′) = 0`, let `g` be the gcd of `f` and `f′` in `ℤ[X]`, and put `f₀ = f/g`. Then `f₀` has no
multiple factors in `ℤ[X]`, so `R(f₀, f₀′) ≠ 0`, and we can factor `f₀` using the main part of the
algorithm. Since each irreducible factor of `g` in `ℤ[X]` divides `f₀` we can now complete the
factorization of `f = f₀g` by a few trial divisions."

* First step: `discrResAbs f` (`|R(f, f′)|`, `Resultant.lean`) and, if it vanishes,
  `sqfDecomp f = (f₀, g)`.
* Second and third steps (`factorSqf`): `p = smallPrime (discrResAbs f)`, `berlekamp p (f mod p)`,
  then the loop `step35` on the state `(factors of f₁, f₂, modular factors of f₂)` with fuel
  `deg f` (each pass that does not stop lowers `deg f₂`). The chosen `h` is the first remaining
  modular factor, lifted to `[0, p)` (`ofZMod`); the deletion test is `dvdMonicTest` (remainder
  zero); `f₂/h₀` is `divExactZ`.
* Trial divisions (`trialDiv`): `g` is divided by each factor of `f₀` as long as possible
  (`trialDivOne`, fuel `deg` of the current cofactor), with the test `dvdZTest` (exact division
  and multiplication back). `irreducible_dvd_of_dvd_derivative` is LLL82's "each irreducible
  factor of `g` in `ℤ[X]` divides `f₀`".

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.Factoring

open Polynomial Cslib.LinearAlgebra

/-! ### `t` of (2.16): the last index satisfying a test -/

/-- `1 +` the largest `j < r` with `P j`, or `0` if there is none: one pass over
`j = 0, 1, …, r − 1`. -/
def lastIdx (P : ℕ → Bool) (r : ℕ) : ℕ :=
  (List.range r).foldl (fun acc j => if P j then j + 1 else acc) 0

theorem lastIdx_succ (P : ℕ → Bool) (r : ℕ) :
    lastIdx P (r + 1) = if P r then r + 1 else lastIdx P r := by
  rw [lastIdx, lastIdx, List.range_succ, List.foldl_append]
  rfl

/-- **`lastIdx` is `1 +` the last index satisfying the test.** -/
theorem lastIdx_spec (P : ℕ → Bool) (r : ℕ) :
    lastIdx P r ≤ r ∧ (∀ j, j < r → P j = true → j < lastIdx P r) ∧
      (0 < lastIdx P r → P (lastIdx P r - 1) = true) := by
  induction r with
  | zero => simp [lastIdx]
  | succ r ih =>
    rw [lastIdx_succ]
    by_cases h : P r = true
    · rw [ite_eq_left h]
      exact ⟨le_rfl, fun j hj _ => hj, fun _ => by simpa using h⟩
    · rw [ite_eq_right h]
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨by omega, fun j hj hPj => ?_, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h2 j hj hPj
      · exact absurd hPj h

/-! ### The gcd of (3.1) -/

/-- An integer coefficient list read over `ℚ`. -/
def ratList (l : List ℤ) : List ℚ := l.map (Int.cast : ℤ → ℚ)

theorem toPoly_ratList (l : List ℤ) :
    toPoly (ratList l) = (toPoly l).map (Int.castRingHom ℚ) := by
  rw [← toPoly_map]
  rfl

/-- The monic gcd over `ℚ` of a list of integer polynomials (Euclid's algorithm `gcdF`, folded;
the empty list gives `0`). -/
def gcdFoldQ (bs : List (List ℤ)) : List ℚ := bs.foldl (fun G b => gcdF G (ratList b)) []

theorem gcdFoldQ_aux_dvd_iff (d : ℚ[X]) :
    ∀ (bs : List (List ℤ)) (G : List ℚ),
      d ∣ toPoly (bs.foldl (fun G b => gcdF G (ratList b)) G) ↔
        d ∣ toPoly G ∧ ∀ b ∈ bs, d ∣ (toPoly b).map (Int.castRingHom ℚ)
  | [], G => by simp
  | b :: bs, G => by
    rw [List.foldl_cons, gcdFoldQ_aux_dvd_iff d bs, toPoly_gcdF, dvd_gcd_iff, toPoly_ratList]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- **The common divisors of `gcdFoldQ bs`** are the common divisors of the list (over `ℚ`). -/
theorem gcdFoldQ_dvd_iff (d : ℚ[X]) (bs : List (List ℤ)) :
    d ∣ toPoly (gcdFoldQ bs) ↔ ∀ b ∈ bs, d ∣ (toPoly b).map (Int.castRingHom ℚ) := by
  rw [gcdFoldQ, gcdFoldQ_aux_dvd_iff]
  simp

/-- **The gcd of algorithm (3.1)**, `gcd(b_1, …, b_t)`: the monic gcd over `ℚ` (`gcdFoldQ`), with
denominators cleared and content removed (positive leading coefficient), trimmed. -/
def gcdPrim (bs : List (List ℤ)) : List ℤ := trim (primPartZ (clearRow (gcdFoldQ bs)))

/-- **Specification of `gcdPrim`**: if some entry is nonzero, `gcdPrim bs` is primitive with
positive leading coefficient, divides every entry in `ℤ[X]`, and is divisible by every primitive
common divisor (Gauss's lemma). -/
theorem gcdPrim_spec {bs : List (List ℤ)} (hbs : ∃ b ∈ bs, toPoly b ≠ 0) :
    (toPoly (gcdPrim bs)).IsPrimitive ∧ 0 < lead (gcdPrim bs) ∧
      (∀ b ∈ bs, toPoly (gcdPrim bs) ∣ toPoly b) ∧
      (∀ d : ℤ[X], d.IsPrimitive → (∀ b ∈ bs, d ∣ toPoly b) → d ∣ toPoly (gcdPrim bs)) := by
  set φ := Int.castRingHom ℚ with hφ
  have hinj : Function.Injective φ := RingHom.injective_int φ
  set G := toPoly (gcdFoldQ bs) with hG
  have hG0 : G ≠ 0 := by
    intro h0
    obtain ⟨b, hb, hb0⟩ := hbs
    have := (gcdFoldQ_dvd_iff 0 bs).1 (by rw [← hG, h0]) b hb
    rw [zero_dvd_iff, Polynomial.map_eq_zero_iff hinj] at this
    exact hb0 this
  set c := clearRow (gcdFoldQ bs) with hc
  have hcq : (toPoly c).map φ = C (rowDenomProd (gcdFoldQ bs) : ℚ) * G := map_toPoly_clearRow _
  have hD : (rowDenomProd (gcdFoldQ bs) : ℚ) ≠ 0 := by
    exact_mod_cast (rowDenomProd_pos _).ne'
  have hc0 : toPoly c ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hcq
    exact mul_ne_zero (C_ne_zero.2 hD) hG0 hcq.symm
  obtain ⟨hpp1, hpp2, hpp3⟩ := primPartZ_spec hc0
  have hP : toPoly (gcdPrim bs) = toPoly (primPartZ c) := by rw [gcdPrim, toPoly_trim]
  have hs0 : (primSign c : ℚ) ≠ 0 := by exact_mod_cast primSign_ne_zero hc0
  -- over `ℚ`, `P = (D / s) G`
  have hPq : (toPoly (gcdPrim bs)).map φ =
      C ((rowDenomProd (gcdFoldQ bs) : ℚ) / primSign c) * G := by
    have h1 : (toPoly c).map φ = C (primSign c : ℚ) * (toPoly (gcdPrim bs)).map φ := by
      rw [hP, hpp1, Polynomial.map_mul, map_C, eq_intCast]
    rw [hcq] at h1
    have h2 : C ((primSign c : ℚ))⁻¹ * (C (rowDenomProd (gcdFoldQ bs) : ℚ) * G) =
        (toPoly (gcdPrim bs)).map φ := by
      rw [h1, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs0, C_1, one_mul]
    rw [← h2, ← mul_assoc, ← C_mul, div_eq_inv_mul]
  have hprim : (toPoly (gcdPrim bs)).IsPrimitive := by rw [hP]; exact hpp2
  refine ⟨hprim, by rw [gcdPrim, lead_trim]; exact hpp3, ?_, ?_⟩
  · intro b hb
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim, hPq,
      (isUnit_C.2 (Ne.isUnit (div_ne_zero hD hs0))).mul_left_dvd]
    exact (gcdFoldQ_dvd_iff G bs).1 dvd_rfl b hb
  · intro d hd hdb
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hd, hPq]
    refine dvd_mul_of_dvd_right ((gcdFoldQ_dvd_iff _ bs).2 fun b hb => ?_) _
    exact Polynomial.map_dvd _ (hdb b hb)

/-! ### Algorithm (3.1) -/

/-- **The test (2.15)/(2.17)** in integer form for the `j`-th vector of a family:
`F^m |b_j|^{2n} < Q` with `F = |f|²`, `Q = (p^k)^{2l}` (`cond_2_15_iff`); `false` for `j ≥ r`. -/
def test217 (F m n Q : ℕ) {r : ℕ} (b : Fin r → Fin r → ℤ) (j : ℕ) : Bool :=
  if hj : j < r then decide (F ^ m * vecNormSq (b ⟨j, hj⟩) ^ n < Q) else false

/-- The first `t` vectors of a family, as coefficient lists. -/
def firstRows {r : ℕ} (b : Fin r → Fin r → ℤ) (t : ℕ) : List (List ℤ) :=
  (List.range t).map fun j => if hj : j < r then List.ofFn (b ⟨j, hj⟩) else []

/-- **Algorithm (3.1)** ([LLL82, (3.1)]): reduce the basis of `L` (`latBasis`, with `q = p^k`,
`l = deg h`) by the integral reduction algorithm `LLL.lllInt` (algorithm (1.15)); if `b_1` fails
(2.15), return `none` ("`deg(h₀) > m`"); otherwise return `gcd(b_1, …, b_t)` (`gcdPrim`) with `t`
`1 +` the largest index satisfying (2.17). -/
def alg31 (p k : ℕ) (f h : List ℤ) (m : ℕ) : Option (List ℤ) :=
  let b := LLL.lllInt (latBasis ((p : ℤ) ^ k) h (deg h) m)
  let ok := test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h)) b
  if ok 0 then some (gcdPrim (firstRows b (lastIdx ok (m + 1)))) else none

/-! ### The `k` of (3.3) -/

/-- The square of the right-hand side of (3.3)'s inequality for `F = |f|²`:
`2^{(n−1)n} C(2(n−1), n−1)^n F^{2n−1}` (`cond_3_3_iff`). -/
def bound33 (n F : ℕ) : ℕ := 2 ^ ((n - 1) * n) * (2 * (n - 1)).choose (n - 1) ^ n * F ^ (2 * n - 1)

/-- Search for the first `k ≥ k₀` with `B < (p^k)^{2l}`, with fuel. -/
def leastKAux (p l B : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if B < (p ^ k) ^ (2 * l) then k else leastKAux p l B fuel (k + 1)

/-- **The `k` of (3.3)**: "the least positive integer `k` for which (2.14) holds with `m`
replaced by `n − 1`", in the integer form `B < (p^k)^{2l}` with `B = bound33 n |f|²`: the search
`k = 1, 2, …` with fuel `⌊log₂ B⌋ + 1`, which suffices (`leastK_spec`). -/
def leastK (p l B : ℕ) : ℕ := leastKAux p l B (Nat.log 2 B + 1) 1

theorem leastKAux_spec (p l B : ℕ) :
    ∀ fuel k : ℕ, k ≤ leastKAux p l B fuel k ∧ leastKAux p l B fuel k ≤ k + fuel ∧
      (∀ k', k ≤ k' → k' < leastKAux p l B fuel k → ¬ B < (p ^ k') ^ (2 * l)) ∧
      (B < (p ^ leastKAux p l B fuel k) ^ (2 * l) ∨ leastKAux p l B fuel k = k + fuel)
  | 0, k => by
    refine ⟨by simp [leastKAux], by simp [leastKAux], fun k' h1 h2 => ?_,
      Or.inr (by simp [leastKAux])⟩
    simp only [leastKAux] at h2
    omega
  | fuel + 1, k => by
    rw [leastKAux]
    by_cases hB : B < (p ^ k) ^ (2 * l)
    · rw [ite_eq_left hB]
      exact ⟨le_rfl, by omega, fun k' h1 h2 => absurd h2 (not_lt.2 h1), Or.inl hB⟩
    · rw [ite_eq_right hB]
      obtain ⟨h1, h2, h3, h4⟩ := leastKAux_spec p l B fuel (k + 1)
      refine ⟨by omega, by omega, fun k' hk1 hk2 => ?_, by omega⟩
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hk1
      · exact hB
      · exact h3 k' hk1 hk2

/-- `2^k ≤ (p^k)^{2l}` for `p ≥ 2`, `l ≥ 1`. -/
theorem two_pow_le_pow_pow {p l : ℕ} (hp : 2 ≤ p) (hl : 1 ≤ l) (k : ℕ) :
    2 ^ k ≤ (p ^ k) ^ (2 * l) := by
  calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp k
    _ = (p ^ k) ^ 1 := (pow_one _).symm
    _ ≤ (p ^ k) ^ (2 * l) := Nat.pow_le_pow_right (pow_pos (by omega) k) (by omega)

/-- **The `k` of (3.3) is the least positive integer with `B < (p^k)^{2l}`**, and the fuel
`⌊log₂ B⌋ + 1` suffices: `k ≤ ⌊log₂ B⌋ + 1` (for `p ≥ 2`, `l ≥ 1`). -/
theorem leastK_spec {p l : ℕ} (hp : 2 ≤ p) (hl : 1 ≤ l) (B : ℕ) :
    1 ≤ leastK p l B ∧ B < (p ^ leastK p l B) ^ (2 * l) ∧
      (∀ k', 1 ≤ k' → k' < leastK p l B → ¬ B < (p ^ k') ^ (2 * l)) ∧
      leastK p l B ≤ Nat.log 2 B + 1 := by
  have hdef : leastK p l B = leastKAux p l B (Nat.log 2 B + 1) 1 := rfl
  rw [hdef]
  obtain ⟨h1, h2, h3, h4⟩ := leastKAux_spec p l B (Nat.log 2 B + 1) 1
  have hK : B < (p ^ (Nat.log 2 B + 1)) ^ (2 * l) :=
    (Nat.lt_pow_succ_log_self (by norm_num) B).trans_le (two_pow_le_pow_pow hp hl _)
  have hle : leastKAux p l B (Nat.log 2 B + 1) 1 ≤ Nat.log 2 B + 1 := by
    by_contra hlt
    exact h3 (Nat.log 2 B + 1) (by omega) (by omega) hK
  refine ⟨h1, ?_, h3, hle⟩
  rcases h4 with h4 | h4
  · exact h4
  · omega

/-- **(2.14) for every `m ≤ n − 1` from (3.3)'s inequality**: for `F ≥ 1` and `m ≤ n − 1`,
`2^{mn} C(2m, m)^n F^{m+n} ≤ bound33 n F`. -/
theorem cond214_le_bound33 {n m F : ℕ} (hm : m ≤ n - 1) (hF : 1 ≤ F) :
    2 ^ (m * n) * (2 * m).choose m ^ n * F ^ (m + n) ≤ bound33 n F := by
  unfold bound33
  have h1 : 2 ^ (m * n) ≤ 2 ^ ((n - 1) * n) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hm)
  have h2 : (2 * m).choose m ^ n ≤ (2 * (n - 1)).choose (n - 1) ^ n :=
    Nat.pow_le_pow_left (choose_two_mul_mono hm) n
  have h3 : F ^ (m + n) ≤ F ^ (2 * n - 1) := Nat.pow_le_pow_right hF (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

/-! ### The sequence of values of `m` in (3.3) -/

/-- **The values of `m` in (3.3)**: `[(n−1)/2^u], [(n−1)/2^{u−1}], …, [(n−1)/2], n − 1` with
`u = ⌊log₂ ⌊(n − 1)/l⌋⌋` (`mSeq_u_spec`). -/
def mSeq (n l : ℕ) : List ℕ :=
  (List.range (Nat.log 2 ((n - 1) / l) + 1)).reverse.map fun i => (n - 1) / 2 ^ i

/-- **`u` is the greatest integer with `l ≤ (n − 1)/2^u`** ([LLL82, (3.3)]): for `1 ≤ l ≤ n − 1`,
`u = ⌊log₂ ⌊(n − 1)/l⌋⌋` satisfies `l · 2^u ≤ n − 1 < l · 2^{u+1}`, and in real numbers
`l ≤ (n − 1)/2^{u'}` iff `u' ≤ u`. -/
theorem mSeq_u_spec {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n - 1) :
    l * 2 ^ (Nat.log 2 ((n - 1) / l)) ≤ n - 1 ∧ n - 1 < l * 2 ^ (Nat.log 2 ((n - 1) / l) + 1) ∧
      ∀ u' : ℕ, ((l : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / 2 ^ u' ↔ u' ≤ Nat.log 2 ((n - 1) / l)) := by
  set u := Nat.log 2 ((n - 1) / l) with hu
  have hq : (n - 1) / l ≠ 0 := by
    rw [Ne, Nat.div_eq_zero_iff]
    omega
  have h1 : 2 ^ u ≤ (n - 1) / l := Nat.pow_log_le_self 2 hq
  have h2 : (n - 1) / l < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h1' : l * 2 ^ u ≤ n - 1 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega)).1 h1
  have h2' : n - 1 < l * 2 ^ (u + 1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega)).1 h2
  refine ⟨h1', h2', fun u' => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  constructor
  · intro h
    by_contra hlt
    have h3 : l * 2 ^ (u + 1) ≤ l * 2 ^ u' :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4 : ((l * 2 ^ u' : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by push_cast; exact h
    have h5 : l * 2 ^ u' ≤ n - 1 := by exact_mod_cast h4
    omega
  · intro h
    have h3 : l * 2 ^ u' ≤ l * 2 ^ u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)
    have : ((l * 2 ^ u' : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h3.trans h1'
    push_cast at this
    exact this

/-- Every `m` in the sequence satisfies `l ≤ m ≤ n − 1`, and `n − 1` is in the sequence. -/
theorem mSeq_spec {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n - 1) :
    (∀ m ∈ mSeq n l, l ≤ m ∧ m ≤ n - 1) ∧ n - 1 ∈ mSeq n l := by
  obtain ⟨h1, -, -⟩ := mSeq_u_spec hl hln
  refine ⟨fun m hm => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_reverse, List.mem_range] at hi
    refine ⟨?_, Nat.div_le_self _ _⟩
    rw [Nat.le_div_iff_mul_le (by positivity)]
    calc l * 2 ^ i ≤ l * 2 ^ Nat.log 2 ((n - 1) / l) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ n - 1 := h1
  · exact List.mem_map.2 ⟨0, by simp, by simp⟩

/-! ### The Hensel cofactor -/

/-- The cofactor of `h` in `f` modulo `p`: `(f mod p) / (h mod p)` by long division in `𝔽ₚ[X]`,
lifted to `[0, p)`. -/
def henselCofactor (p : ℕ) (f h : List ℤ) : List ℤ :=
  ofZMod (divModMonic (toZMod p f) (toZMod p h)).1

/-- If `(h mod p)` is monic and divides `(f mod p)`, then `f ≡ h · henselCofactor p f h (mod p)`,
the hypothesis of `henselLift`. -/
theorem henselCofactor_spec {p : ℕ} [Fact p.Prime] {f h : List ℤ}
    (hm : (toPoly (toZMod p h)).Monic) (hd : toPoly (toZMod p h) ∣ toPoly (toZMod p f)) :
    C (p : ℤ) ∣ toPoly f - toPoly h * toPoly (henselCofactor p f h) := by
  rw [hensel_C_dvd_iff_map_eq_zero, Polynomial.map_sub, Polynomial.map_mul, henselCofactor,
    map_toPoly_ofZMod, toPoly_divModMonic_fst hm, ← toPoly_toZMod, ← toPoly_toZMod]
  rw [sub_eq_zero]
  have := modByMonic_add_div (toPoly (toZMod p f)) (toPoly (toZMod p h))
  rw [(modByMonic_eq_zero_iff_dvd hm).2 hd, zero_add] at this
  exact this.symm

/-- The lift to `[0, p)` of a monic polynomial over `ZMod p` is monic over `ℤ`. -/
theorem monic_toPoly_ofZMod {p : ℕ} [Fact p.Prime] {l : List (ZMod p)} (hm : (toPoly l).Monic) :
    (toPoly (ofZMod l)).Monic := by
  have hcoeff : ∀ i, (toPoly (ofZMod l)).coeff i = (((toPoly l).coeff i).val : ℤ) := by
    intro i
    rw [coeff_toPoly, coeff_toPoly, ofZMod,
      getD_map_of_eq (fun a : ZMod p => (a.val : ℤ)) (a := 0) (by simp)]
  have hle : (toPoly (ofZMod l)).natDegree ≤ (toPoly l).natDegree := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi)]
    simp
  have hlc : (toPoly (ofZMod l)).coeff (toPoly l).natDegree = 1 := by
    rw [hcoeff, ← leadingCoeff, hm.leadingCoeff]
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one]
    rfl
  have hdeg : (toPoly (ofZMod l)).natDegree = (toPoly l).natDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hlc]; exact one_ne_zero)
  rw [Monic, leadingCoeff, hdeg, hlc]

/-! ### Algorithm (3.3) -/

/-- **Algorithm (3.3)** ([LLL82, (3.3)]): the irreducible factor `h₀` of `f` with
`(h mod p) ∣ (h₀ mod p)`. If `l = n`, `h₀ = f`; otherwise `k = leastK` for (3.3)'s inequality,
Hensel lifting of `h` to precision `p^k`, and algorithm (3.1) for `m` in `mSeq n l` until the first
success, `f` if there is none. -/
def alg33 (p : ℕ) [Fact p.Prime] (f h : List ℤ) : List ℤ :=
  if deg h = deg f then f
  else
    let k := leastK p (deg h) (bound33 (deg f) (listNormSq f))
    let H := (henselLift p f h (henselCofactor p f h) k).1
    ((mSeq (deg f) (deg h)).findSome? fun m => alg31 p k f H m).getD f

/-! ### Algorithm (3.5) -/

/-- Divisibility by a monic polynomial: the remainder is zero. -/
def dvdMonicTest {R : Type*} [CommRing R] [DecidableEq R] (q a : List R) : Bool :=
  (modMonic a q).isEmpty

theorem dvdMonicTest_iff {R : Type*} [CommRing R] [DecidableEq R] [Nontrivial R] {q : List R}
    (hq : (toPoly q).Monic) (a : List R) : dvdMonicTest q a = true ↔ toPoly q ∣ toPoly a := by
  rw [dvdMonicTest, List.isEmpty_iff, modMonic, trim_eq_nil_iff, toPoly_divModMonic_snd hq,
    modByMonic_eq_zero_iff_dvd hq]

/-- **One pass of the third step of (3.5)** on the state `(factors of f₁, f₂, the irreducible
factors of (f₂ mod p))`: if `deg f₂ = 0` nothing changes; otherwise, with `(h mod p)` the first
modular factor and `h` its lift to `[0, p)`, `h₀ = alg33 p f₂ h` is added to the factors,
`f₂` becomes `f₂/h₀`, and the modular factors dividing `(h₀ mod p)` are deleted. -/
def step35 (p : ℕ) [Fact p.Prime] (s : List (List ℤ) × List ℤ × List (List (ZMod p))) :
    List (List ℤ) × List ℤ × List (List (ZMod p)) :=
  if deg s.2.1 = 0 then s
  else
    match s.2.2 with
    | [] => s
    | hb :: _ =>
      (alg33 p s.2.1 (ofZMod hb) :: s.1, divExactZ s.2.1 (alg33 p s.2.1 (ofZMod hb)),
        s.2.2.filter fun q => !dvdMonicTest q (toZMod p (alg33 p s.2.1 (ofZMod hb))))

/-- **Steps 2–3 of (3.5)** for `f` with `R(f, f′) ≠ 0`: `p` the smallest prime not dividing
`R(f, f′)`, Berlekamp's factorization of `(f mod p)`, and `deg f` passes of `step35` from
`([], f, berlekamp p (f mod p))`; returns the factors found. -/
def factorSqf (f : List ℤ) : List (List ℤ) :=
  if hp : primeTest (smallPrime (discrResAbs f)) = true then
    haveI : Fact (smallPrime (discrResAbs f)).Prime := ⟨(primeTest_iff _).1 hp⟩
    ((step35 (smallPrime (discrResAbs f)))^[deg f]
      ([], f, berlekamp (smallPrime (discrResAbs f)) (toZMod (smallPrime (discrResAbs f)) f))).1
  else []

/-- Divisibility test in `ℤ[X]`: exact division and multiplication back. -/
def dvdZTest (q g : List ℤ) : Bool := (trim (sub g (mul (divExactZ g q) q))).isEmpty

theorem dvdZTest_iff {q : List ℤ} (hq : toPoly q ≠ 0) (g : List ℤ) :
    dvdZTest q g = true ↔ toPoly q ∣ toPoly g := by
  rw [dvdZTest, List.isEmpty_iff, trim_eq_nil_iff, toPoly_sub, toPoly_mul, sub_eq_zero]
  constructor
  · intro h
    exact ⟨_, by rw [h, mul_comm]⟩
  · intro h
    exact divExactZ_spec hq h

/-- Divide `g` by `q` as long as possible (at most `fuel` times), collecting the copies of `q`. -/
def trialDivOne (q : List ℤ) : ℕ → List ℤ → List (List ℤ) × List ℤ
  | 0, g => ([], g)
  | fuel + 1, g =>
    if dvdZTest q g then
      let r := trialDivOne q fuel (divExactZ g q)
      (q :: r.1, r.2)
    else ([], g)

/-- **The trial divisions of (3.5)**: `g` is divided by each `q ∈ F` as long as possible (fuel:
the degree of the current cofactor). Returns the factors collected and the final cofactor. -/
def trialDiv (F : List (List ℤ)) (g : List ℤ) : List (List ℤ) × List ℤ :=
  F.foldl (fun acc q => let r := trialDivOne q (deg acc.2) acc.2; (acc.1 ++ r.1, r.2)) ([], g)

/-- **Algorithm (3.5)** ([LLL82, (3.5)]): if `R(f, f′) ≠ 0`, `factorSqf f`; otherwise factor
`f₀ = f / gcd(f, f′)` by `factorSqf` and complete the factorization of `f = f₀ g` by trial
divisions of `g`. -/
def factor35 (f : List ℤ) : List (List ℤ) :=
  if discrResAbs f = 0 then
    factorSqf (sqfDecomp f).1 ++ (trialDiv (factorSqf (sqfDecomp f).1) (sqfDecomp f).2).1
  else factorSqf f

/-! ### Trial divisions -/

/-- **`trialDivOne`**: `g = q^e · g′` exactly; the collected factors are copies of `q`; and if
`q` has positive degree, `g ≠ 0` and the fuel is at least `deg g`, then `q ∤ g′`. -/
theorem trialDivOne_spec {q : List ℤ} (hq : 0 < (toPoly q).natDegree) :
    ∀ (fuel : ℕ) (g : List ℤ),
      toPoly g = ((trialDivOne q fuel g).1.map toPoly).prod * toPoly (trialDivOne q fuel g).2 ∧
      (∀ x ∈ (trialDivOne q fuel g).1, x = q) ∧
      (toPoly g ≠ 0 → (toPoly g).natDegree ≤ fuel → ¬ toPoly q ∣ toPoly (trialDivOne q fuel g).2)
  | 0, g => by
    refine ⟨by simp [trialDivOne], by simp [trialDivOne], fun hg hdeg hdvd => ?_⟩
    simp only [trialDivOne] at hdvd
    have := natDegree_le_of_dvd hdvd hg
    omega
  | fuel + 1, g => by
    have hq0 : toPoly q ≠ 0 := ne_zero_of_natDegree_gt hq
    by_cases hd : dvdZTest q g = true
    · have hdiv := (dvdZTest_iff hq0 g).1 hd
      have hge := divExactZ_spec hq0 hdiv
      obtain ⟨h1, h2, h3⟩ := trialDivOne_spec hq fuel (divExactZ g q)
      simp only [trialDivOne, hd, ↓reduceIte, List.map_cons, List.prod_cons, List.mem_cons]
      refine ⟨by rw [mul_assoc, ← h1, hge, mul_comm], fun x hx => hx.elim id (h2 x), ?_⟩
      intro hg hdeg
      apply h3
      · intro h0
        rw [h0, zero_mul] at hge
        exact hg hge
      · have h4 : (toPoly g).natDegree =
            (toPoly (divExactZ g q)).natDegree + (toPoly q).natDegree := by
          rw [hge, natDegree_mul (fun h0 => hg (by rw [hge, h0, zero_mul])) hq0]
        omega
    · have hd' : dvdZTest q g = false := by simpa using hd
      simp only [trialDivOne, hd', Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp, by simp, fun _ _ hdvd => hd ((dvdZTest_iff hq0 g).2 hdvd)⟩

/-- **`trialDiv`**: `g = (∏ collected) · g′`, every collected factor belongs to `F`, and no
`q ∈ F` of positive degree divides the final cofactor `g′` (for `g ≠ 0`). -/
theorem trialDiv_spec {F : List (List ℤ)} (hF : ∀ q ∈ F, 0 < (toPoly q).natDegree) (g : List ℤ) :
    toPoly g = ((trialDiv F g).1.map toPoly).prod * toPoly (trialDiv F g).2 ∧
      (∀ x ∈ (trialDiv F g).1, x ∈ F) ∧
      (toPoly g ≠ 0 → ∀ q ∈ F, ¬ toPoly q ∣ toPoly (trialDiv F g).2) := by
  -- the invariant along the fold, over a suffix `G` of `F`
  have key : ∀ (G : List (List ℤ)), (∀ q ∈ G, q ∈ F) → ∀ acc : List (List ℤ) × List ℤ,
      toPoly g = (acc.1.map toPoly).prod * toPoly acc.2 → (∀ x ∈ acc.1, x ∈ F) →
      (toPoly g ≠ 0 → ∀ q ∈ F, q ∉ G → ¬ toPoly q ∣ toPoly acc.2) →
      let r := G.foldl (fun acc q => let r := trialDivOne q (deg acc.2) acc.2;
        (acc.1 ++ r.1, r.2)) acc
      toPoly g = (r.1.map toPoly).prod * toPoly r.2 ∧ (∀ x ∈ r.1, x ∈ F) ∧
        (toPoly g ≠ 0 → ∀ q ∈ F, ¬ toPoly q ∣ toPoly r.2) := by
    intro G
    induction G with
    | nil =>
      intro _ acc h1 h2 h3
      exact ⟨h1, h2, fun hg q hq => h3 hg q hq (List.not_mem_nil)⟩
    | cons q G ih =>
      intro hGF acc h1 h2 h3
      rw [List.foldl_cons]
      have hqF : q ∈ F := hGF q (List.mem_cons_self)
      obtain ⟨t1, t2, t3⟩ := trialDivOne_spec (hF q hqF) (deg acc.2) acc.2
      refine ih (fun x hx => hGF x (List.mem_cons_of_mem _ hx)) _ ?_ ?_ ?_
      · rw [List.map_append, List.prod_append, mul_assoc, ← t1]
        exact h1
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h2 x hx
        · rw [t2 x hx]
          exact hqF
      · intro hg q' hq' hq'G
        have hacc0 : toPoly acc.2 ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at h1
          exact hg h1
        by_cases hqq : q' = q
        · subst hqq
          exact t3 hacc0 (by rw [deg_eq])
        · have hnot : q' ∉ q :: G := by
            simp only [List.mem_cons, not_or]
            exact ⟨hqq, hq'G⟩
          intro hdvd
          apply h3 hg q' hq' hnot
          exact hdvd.trans ⟨_, by rw [t1, mul_comm]⟩
  have := key F (fun q hq => hq) ([], g) (by simp) (by simp)
    (fun _ q hq hnot => absurd hq hnot)
  exact this

/-! ### Irreducible factors of `gcd(f, f′)` divide `f / gcd(f, f′)` -/

/-- **[LLL82, (3.5)]: "each irreducible factor of `g` in `ℤ[X]` divides `f₀`"**, for `f = f₀ g`
with `g ∣ f′`, `f ≠ 0`. Over `ℚ`: if an irreducible `R` of positive degree divides `g` but not
`f₀`, let `R^e` be the exact power of `R` dividing `f = R^e U`; then `R^e ∣ g ∣ f′ =
e R^{e−1} R′ U + R^e U′`, so `R ∣ e R′ U`, hence `R ∣ R′`, impossible as `0 ≠ deg R′ < deg R`. -/
theorem irreducible_dvd_of_dvd_derivative {f f₀ g r : ℤ[X]} (hf : f ≠ 0) (hfg : f = f₀ * g)
    (hg' : g ∣ derivative f) (hr : Irreducible r) (hrdeg : 0 < r.natDegree) (hrg : r ∣ g) :
    r ∣ f₀ := by
  classical
  set φ := Int.castRingHom ℚ with hφ
  have hinj : Function.Injective φ := RingHom.injective_int φ
  have hrprim : r.IsPrimitive := hr.isPrimitive hrdeg.ne'
  rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hrprim]
  by_contra hnot
  set R := r.map φ with hR
  set F := f.map φ with hF
  have hRirr : Irreducible R := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hrprim).1 hr
  have hRprime : Prime R := hRirr.prime
  have hRdeg : 0 < R.natDegree := by rw [hR, natDegree_map_eq_of_injective hinj]; exact hrdeg
  have hF0 : F ≠ 0 := fun h0 => hf ((Polynomial.map_eq_zero_iff hinj).1 h0)
  -- the exact power of `R` in `F`
  have hex : ∃ e, ¬ R ^ (e + 1) ∣ F := by
    refine ⟨F.natDegree, fun hd => ?_⟩
    have := natDegree_le_of_dvd hd hF0
    rw [natDegree_pow] at this
    nlinarith
  set e := Nat.find hex with he
  have he1 : ¬ R ^ (e + 1) ∣ F := Nat.find_spec hex
  have hRg : R ∣ g.map φ := Polynomial.map_dvd φ hrg
  have hgF : g.map φ ∣ F := by rw [hF, hfg, Polynomial.map_mul]; exact dvd_mul_left _ _
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, zero_add, pow_one] at he1
    exact he1 (hRg.trans hgF)
  have heF : R ^ e ∣ F := by
    obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero he0
    have := Nat.find_min hex (show e' < e by omega)
    rw [he'] at *
    simpa using this
  -- `R^e ∣ g`, hence `R^e ∣ F′`
  have heg : R ^ e ∣ g.map φ := by
    have h1 : R ^ e ∣ f₀.map φ * g.map φ := by rw [← Polynomial.map_mul, ← hfg]; exact heF
    exact hRprime.pow_dvd_of_dvd_mul_left e hnot h1
  have heF' : R ^ e ∣ derivative F := by
    rw [hF, derivative_map]
    exact heg.trans (Polynomial.map_dvd φ hg')
  obtain ⟨U, hU⟩ := heF
  have hRU : ¬ R ∣ U := by
    rintro ⟨V, rfl⟩
    exact he1 ⟨V, by rw [hU, pow_succ, mul_assoc]⟩
  obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero he0
  -- differentiate `F = R^e U`
  have hder : derivative F = R ^ e' * (C (e : ℚ) * derivative R * U + R * derivative U) := by
    rw [hU, derivative_mul, derivative_pow, he', Nat.succ_sub_one, pow_succ]
    push_cast
    ring
  have h2 : R ^ e' * R ∣ R ^ e' * (C (e : ℚ) * derivative R * U) := by
    have h3 : R ^ e' * R ∣ R ^ e' * (C (e : ℚ) * derivative R * U + R * derivative U) := by
      rw [← hder, ← pow_succ, show e' + 1 = e by omega]
      exact heF'
    have h4 : R ^ e' * R ∣ R ^ e' * (R * derivative U) := ⟨derivative U, by ring⟩
    have := dvd_sub h3 h4
    rwa [mul_add, add_sub_cancel_right] at this
  have hRe' : R ^ e' ≠ 0 := pow_ne_zero _ hRprime.ne_zero
  have h5 : R ∣ C (e : ℚ) * derivative R * U := (mul_dvd_mul_iff_left hRe').1 h2
  rcases hRprime.dvd_or_dvd h5 with h6 | h6
  · rcases hRprime.dvd_or_dvd h6 with h7 | h7
    · have hu : IsUnit (C (e : ℚ)) := isUnit_C.2 (Ne.isUnit (by exact_mod_cast he0))
      exact hRprime.not_isUnit (isUnit_of_dvd_unit h7 hu)
    · have hd0 : derivative R ≠ 0 := by
        intro h0
        rw [derivative_eq_zero] at h0
        omega
      have := natDegree_le_of_dvd h7 hd0
      have := natDegree_derivative_lt (p := R) (by omega)
      omega
  · exact hRU h6

end ShortestVectorLIP.Factoring
