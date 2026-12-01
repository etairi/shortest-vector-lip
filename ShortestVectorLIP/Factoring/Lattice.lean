import ShortestVectorLIP.Factoring.Hensel

/-!
# Factors and lattices ([LLL82, §2, (2.1)–(2.6)])

A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
coefficients*, Math. Ann. 261 (1982) 515–534, §2 ("Factors and lattices").

## Setting

"In this section we denote by `p` a prime number and by `k` a positive integer. We write `ℤ/p^kℤ`
for the ring of integers modulo `p^k`, and `𝔽ₚ` for the field `ℤ/pℤ`. For `g = ∑ a_i X^i ∈ ℤ[X]`
we denote by `(g mod p^k)` the polynomial `∑ (a_i mod p^k) X^i ∈ (ℤ/p^kℤ)[X]`." This is
`polyMod (p ^ k) g`.

"We fix a polynomial `f ∈ ℤ[X]` of degree `n`, with `n > 0`, and a polynomial `h ∈ ℤ[X]` that has
the following properties:
* (2.1) `h` has leading coefficient `1`,
* (2.2) `(h mod p^k)` divides `(f mod p^k)` in `(ℤ/p^kℤ)[X]`,
* (2.3) `(h mod p)` is irreducible in `𝔽ₚ[X]`,
* (2.4) `(h mod p)²` does not divide `(f mod p)` in `𝔽ₚ[X]`.
We put `l = deg(h)`; so `0 < l ≤ n`." These hypotheses are the structure `LLLHyp p k f h`;
`LLLHyp.natDegree_h_pos` and `LLLHyp.natDegree_h_le` prove `0 < l ≤ n`.

## Proposition (2.5)

"The polynomial `f` has an irreducible factor `h₀` in `ℤ[X]` for which `(h mod p)` divides
`(h₀ mod p)`, and this factor is uniquely determined up to sign. Further, if `g` divides `f` in
`ℤ[X]`, then the following three assertions are equivalent: (i) `(h mod p)` divides `(g mod p)` in
`𝔽ₚ[X]`, (ii) `(h mod p^k)` divides `(g mod p^k)` in `(ℤ/p^kℤ)[X]`, (iii) `h₀` divides `g` in
`ℤ[X]`. In particular `(h mod p^k)` divides `(h₀ mod p^k)` in `(ℤ/p^kℤ)[X]`."

`IsH0 p f h h₀` says that `h₀` is such a factor. `LLLHyp.exists_isH0` (existence, from (2.2) and
(2.3)), `LLLHyp.isH0_unique` (uniqueness up to sign, from (2.4)), `LLLHyp.tfae` (the
equivalence of (i)–(iii), with LLL82's proof: for (i) ⇒ (ii), `(h mod p)` and `(f/g mod p)` are
coprime, and coprimality modulo `p` lifts to `p^k`, `isCoprime_polyMod_pow`, which is LLL82's
multiplication by `1 + pν₁ + … + p^{k−1}ν₁^{k−1}`), `LLLHyp.dvd_h0` (the last sentence). Also
`LLLHyp.natDegree_h0_pos` and `LLLHyp.isPrimitive_h0`: `h₀` has positive degree and is
primitive.

## (2.6): the lattice `L`

"In the remainder of this section we fix an integer `m` with `m ≥ l`, and we let `L` be the
collection of all polynomials in `ℤ[X]` of degree `≤ m` that, when taken modulo `p^k`, are
divisible by `(h mod p^k)` in `(ℤ/p^kℤ)[X]`. This is a subset of the `(m + 1)`-dimensional real
vector space `ℝ + ℝ·X + … + ℝ·X^m`. This vector space is identified with `ℝ^{m+1}` by identifying
`∑_{i=0}^m a_i X^i` with `(a_0, a_1, …, a_m)`. Notice that the length `|∑ a_i X^i|` of a polynomial
… is equal to the ordinary Euclidean length of `(a_0, a_1, …, a_m)`. It is easy to see that `L` is a
lattice in `ℝ^{m+1}` and, using (2.1), that a basis of `L` is given by
`{p^k X^i : 0 ≤ i < l} ∪ {h X^j : 0 ≤ j ≤ m − l}`. From (1.1) it follows that `d(L) = p^{kl}`."

* `latL p k h m`: `L` in coordinates (`vecPoly v` is `∑ a_i X^i` for `v = (a_0, …, a_m)`);
  `latLPoly`: `L` as a set of polynomials (`mem_latL_iff`).
* `latPoly q h l i` (`i`-th basis polynomial, `0`-indexed: `p^k X^i` for `i < l`, `h X^{i−l}` for
  `i ≥ l`) and `latBasis q h l m`, the same basis as an integer matrix computed from the
  coefficient list of `h` (`latBasis_eq`), which is the input of the reduction algorithm in
  algorithm (3.1).
* `span_latBasis`: the basis spans `L`; `linearIndependent_latBasis`; `det_latBasis`:
  `det = (p^k)^l`, i.e. `d(L) = p^{kl}` (the matrix is lower triangular with diagonal `p^k`
  (`l` times) and `1`).
* `polyNormSq P = |P|²`, `vecNormSq`, `listNormSq`: squared lengths as natural numbers;
  `polyNormSq_vecPoly` is the remark on lengths.

## Mignotte's bound in LLL82's form

[LLL82, proof of (2.13)]: "`|h₀| ≤ (2m choose m)^{1/2} |f|` by a result of Mignotte [10; cf. 7,
Exercise 4.6.2.20]", for a factor `h₀` of `f` of degree `≤ m`. `polyNormSq_le_of_dvd`:
`|g|² ≤ C(2m, m) |f|²` for `g ∣ f ≠ 0` with `deg g ≤ m`, proved from the Mahler-measure tools used
in `PolyList` (`norm_coeff_le_choose_mul_mahlerMeasure`: `|g_i| ≤ C(d, i) M(g)`; `M(g) ≤ M(f)`;
Landau's inequality `M(f) ≤ |f|`) and Vandermonde's `∑_i C(d, i)² = C(2d, d)`.

## The conditions of §2 and §3 in integer form

The real conditions are decided in exact integer arithmetic on squared lengths. With `F = |f|²`
and `B = |b|²`:
* (2.8) `p^{kl} > |f|^m |b|^n` ⟺ `F^m B^n < (p^k)^{2l}` (`cond_2_8_iff`);
* (2.14) `p^{kl} > 2^{mn/2} C(2m, m)^{n/2} |f|^{m+n}` ⟺ `2^{mn} C(2m, m)^n F^{m+n} < (p^k)^{2l}`
  (`cond_2_14_iff`);
* (2.15), (2.17) `|b_j| < (p^{kl}/|f|^m)^{1/n}` ⟺ `F^m B^n < (p^k)^{2l}` (`cond_2_15_iff`, for
  `n > 0` and `f ≠ 0`);
* (3.3) `p^{kl} > 2^{(n−1)n/2} C(2(n−1), n−1)^{n/2} |f|^{2n−1}` ⟺
  `2^{(n−1)n} C(2(n−1), n−1)^n F^{2n−1} < (p^k)^{2l}` (`cond_3_3_iff`, the case `m = n − 1` of
  (2.14), `n ≥ 1`).

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.Factoring

open Polynomial

/-! ### Reduction modulo `q` -/

/-- `(g mod q)` of [LLL82, §2]: the polynomial `∑ (a_i mod q) X^i ∈ (ℤ/qℤ)[X]` for
`g = ∑ a_i X^i ∈ ℤ[X]`. -/
noncomputable abbrev polyMod (q : ℕ) (g : ℤ[X]) : (ZMod q)[X] := g.map (Int.castRingHom (ZMod q))

theorem polyMod_mul (q : ℕ) (a b : ℤ[X]) : polyMod q (a * b) = polyMod q a * polyMod q b :=
  Polynomial.map_mul _

theorem polyMod_eq_zero_iff (q : ℕ) (g : ℤ[X]) : polyMod q g = 0 ↔ C (q : ℤ) ∣ g :=
  (hensel_C_dvd_iff_map_eq_zero q g).symm

/-- Reduction modulo `p` factors through reduction modulo `p^k` for `k ≥ 1`. -/
theorem polyMod_of_pow {p k : ℕ} (hk : 0 < k) (g : ℤ[X]) :
    polyMod p g = (polyMod (p ^ k) g).map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) := by
  rw [polyMod, polyMod, Polynomial.map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- Divisibility modulo `p^k` implies divisibility modulo `p` (`k ≥ 1`). -/
theorem polyMod_dvd_of_pow {p k : ℕ} (hk : 0 < k) {a b : ℤ[X]}
    (h : polyMod (p ^ k) a ∣ polyMod (p ^ k) b) : polyMod p a ∣ polyMod p b := by
  rw [polyMod_of_pow hk a, polyMod_of_pow hk b]
  exact Polynomial.map_dvd _ h

/-- `p^k` vanishes modulo `p^k`: the polynomial `p^k X^i` reduces to `0`. -/
theorem polyMod_C_pow_mul (p k : ℕ) (P : ℤ[X]) : polyMod (p ^ k) (C ((p : ℤ) ^ k) * P) = 0 := by
  rw [polyMod_eq_zero_iff]
  push_cast
  exact dvd_mul_right _ _

/-- **Coprimality lifts from `p` to `p^k`** ([LLL82, proof of (2.5)]: from
`λ₁ h + μ₁ f/g = 1 − p ν₁`, "multiplying this by `1 + p ν₁ + p² ν₁² + … + p^{k−1} ν₁^{k−1}`"):
if `(a mod p)` and `(b mod p)` are coprime in `𝔽ₚ[X]`, then `(a mod p^k)` and `(b mod p^k)` are
coprime in `(ℤ/p^kℤ)[X]` (here: `1 + p ν` is a unit modulo `p^k` since `p ν` is nilpotent). -/
theorem isCoprime_polyMod_pow {p : ℕ} (k : ℕ) {a b : ℤ[X]}
    (h : IsCoprime (polyMod p a) (polyMod p b)) :
    IsCoprime (polyMod (p ^ k) a) (polyMod (p ^ k) b) := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨U, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
    ZMod.intCast_surjective u
  obtain ⟨V, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
    ZMod.intCast_surjective v
  have h1 : C (p : ℤ) ∣ U * a + V * b - 1 := by
    rw [← polyMod_eq_zero_iff, polyMod, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one, sub_eq_zero]
    exact huv
  obtain ⟨W, hW⟩ := h1
  have hnil : IsNilpotent (polyMod (p ^ k) (C (p : ℤ) * W)) := by
    refine ⟨k, ?_⟩
    rw [← Polynomial.map_pow, mul_pow, ← C_pow]
    exact polyMod_C_pow_mul p k _
  obtain ⟨w, hw⟩ := hnil.isUnit_one_add
  have heq : polyMod (p ^ k) U * polyMod (p ^ k) a + polyMod (p ^ k) V * polyMod (p ^ k) b =
      1 + polyMod (p ^ k) (C (p : ℤ) * W) := by
    rw [← polyMod_mul, ← polyMod_mul, ← Polynomial.map_add, ← hW, polyMod, Polynomial.map_sub,
      Polynomial.map_one]
    ring
  refine ⟨↑w⁻¹ * polyMod (p ^ k) U, ↑w⁻¹ * polyMod (p ^ k) V, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, heq, ← hw, Units.inv_mul]

/-! ### The hypotheses (2.1)–(2.4) -/

/-- **[LLL82, (2.1)–(2.4)]**: `f` has degree `n > 0`, `k ≥ 1`, and `h` satisfies (2.1) `h` has
leading coefficient `1`, (2.2) `(h mod p^k)` divides `(f mod p^k)` in `(ℤ/p^kℤ)[X]`, (2.3)
`(h mod p)` is irreducible in `𝔽ₚ[X]`, (2.4) `(h mod p)²` does not divide `(f mod p)` in `𝔽ₚ[X]`.
(The prime `p` is an instance argument `Fact p.Prime` of the theorems.) -/
structure LLLHyp (p k : ℕ) (f h : ℤ[X]) : Prop where
  k_pos : 0 < k
  natDegree_pos : 0 < f.natDegree
  /-- (2.1) -/
  monic : h.Monic
  /-- (2.2) -/
  dvd : polyMod (p ^ k) h ∣ polyMod (p ^ k) f
  /-- (2.3) -/
  irreducible : Irreducible (polyMod p h)
  /-- (2.4) -/
  sq_not_dvd : ¬ polyMod p h ^ 2 ∣ polyMod p f

/-- **The factor `h₀` of (2.5)**: an irreducible factor of `f` in `ℤ[X]` such that `(h mod p)`
divides `(h₀ mod p)`. -/
def IsH0 (p : ℕ) (f h h₀ : ℤ[X]) : Prop :=
  Irreducible h₀ ∧ h₀ ∣ f ∧ polyMod p h ∣ polyMod p h₀

namespace LLLHyp

variable {p : ℕ} {k : ℕ} {f h : ℤ[X]}

/-- (2.2) with `k` replaced by `1`. -/
theorem dvd_mod_p (H : LLLHyp p k f h) : polyMod p h ∣ polyMod p f :=
  polyMod_dvd_of_pow H.k_pos H.dvd

theorem polyMod_f_ne_zero (H : LLLHyp p k f h) : polyMod p f ≠ 0 := fun h0 =>
  H.sq_not_dvd (h0 ▸ dvd_zero _)

theorem f_ne_zero (H : LLLHyp p k f h) : f ≠ 0 := fun h0 =>
  H.polyMod_f_ne_zero (by rw [h0, polyMod, Polynomial.map_zero])

theorem natDegree_polyMod_h [Fact p.Prime] (H : LLLHyp p k f h) :
    (polyMod p h).natDegree = h.natDegree :=
  H.monic.natDegree_map _

/-- `0 < l`. -/
theorem natDegree_h_pos [Fact p.Prime] (H : LLLHyp p k f h) : 0 < h.natDegree := by
  rw [← H.natDegree_polyMod_h]
  exact natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible H.irreducible)

/-- `l ≤ n`. -/
theorem natDegree_h_le [Fact p.Prime] (H : LLLHyp p k f h) : h.natDegree ≤ f.natDegree := by
  rw [← H.natDegree_polyMod_h]
  exact (natDegree_le_of_dvd H.dvd_mod_p H.polyMod_f_ne_zero).trans natDegree_map_le

/-- **(2.5), existence** ("The existence of `h₀` follows from (2.2) and (2.3)"): `(h mod p)` is
prime in `𝔽ₚ[X]` and divides `(f mod p)`, hence the reduction of one of the prime factors of `f` in
the unique factorization domain `ℤ[X]`. -/
theorem exists_isH0 [Fact p.Prime] (H : LLLHyp p k f h) : ∃ h₀, IsH0 p f h h₀ := by
  have key : ∀ a : ℤ[X], a ≠ 0 → polyMod p h ∣ polyMod p a →
      ∃ q, Irreducible q ∧ q ∣ a ∧ polyMod p h ∣ polyMod p q := by
    intro a
    refine UniqueFactorizationMonoid.induction_on_prime a ?_ ?_ ?_
    · intro h0
      exact absurd rfl h0
    · intro x hx _ hd
      have hu : IsUnit (polyMod p x) := hx.map (mapRingHom (Int.castRingHom (ZMod p)))
      exact absurd (isUnit_of_dvd_unit hd hu) H.irreducible.not_isUnit
    · intro a q ha hq ih _ hd
      rw [polyMod_mul] at hd
      rcases H.irreducible.prime.dvd_or_dvd hd with h1 | h1
      · exact ⟨q, hq.irreducible, dvd_mul_right _ _, h1⟩
      · obtain ⟨r, hr1, hr2, hr3⟩ := ih ha h1
        exact ⟨r, hr1, hr2.trans (dvd_mul_left _ _), hr3⟩
  exact key f H.f_ne_zero H.dvd_mod_p

/-- **(2.5), uniqueness up to sign** ("the uniqueness, up to `±1`, from (2.4)"): two such factors
that are not associated would give `(h mod p)² ∣ (f mod p)`. -/
theorem isH0_unique (H : LLLHyp p k f h) {a b : ℤ[X]} (ha : IsH0 p f h a) (hb : IsH0 p f h b) :
    a = b ∨ a = -b := by
  have hassoc : Associated a b := by
    by_contra hne
    obtain ⟨c, hc⟩ := ha.2.1
    have hbc : b ∣ a * c := hc ▸ hb.2.1
    rcases hb.1.prime.dvd_or_dvd hbc with h1 | h1
    · exact hne (hb.1.associated_of_dvd ha.1 h1).symm
    · obtain ⟨d, rfl⟩ := h1
      apply H.sq_not_dvd
      rw [hc, sq, show a * (b * d) = a * b * d by ring, polyMod_mul, polyMod_mul]
      exact dvd_mul_of_dvd_left (mul_dvd_mul ha.2.2 hb.2.2) _
  obtain ⟨u, hu⟩ := hassoc
  obtain ⟨r, hr, hrC⟩ := Polynomial.isUnit_iff.1 u.isUnit
  rcases Int.isUnit_iff.1 hr with rfl | rfl
  · left
    rw [← hu, ← hrC, C_1, mul_one]
  · right
    rw [← hu, ← hrC, C_neg, C_1, mul_neg_one, neg_neg]

/-- **(2.5), the equivalence of (i), (ii), (iii)** for a divisor `g` of `f` in `ℤ[X]`:
(i) `(h mod p) ∣ (g mod p)`, (ii) `(h mod p^k) ∣ (g mod p^k)`, (iii) `h₀ ∣ g`. LLL82's proof:
"(ii) ⇒ (i) and (iii) ⇒ (i) are obvious. Now assume (i) … From (i) and (2.4) it follows that
`(h mod p)` does not divide `(f/g mod p)` … Therefore `h₀` does not divide `f/g` in `ℤ[X]`, so it
must divide `g` … By (2.3) the polynomials `(h mod p)` and `(f/g mod p)` are relatively prime …
Since the left hand side [of `λ₂ h + μ₂ f ≡ g mod p^k`], when taken modulo `p^k`, is divisible by
`(h mod p^k)`, the same is true for the right hand side." -/
theorem tfae [Fact p.Prime] (H : LLLHyp p k f h) {h₀ : ℤ[X]} (h0 : IsH0 p f h h₀) {g : ℤ[X]}
    (hg : g ∣ f) :
    List.TFAE [polyMod p h ∣ polyMod p g, polyMod (p ^ k) h ∣ polyMod (p ^ k) g, h₀ ∣ g] := by
  obtain ⟨c, hc⟩ := hg
  have hnc : polyMod p h ∣ polyMod p g → ¬ polyMod p h ∣ polyMod p c := by
    intro h1 h2
    apply H.sq_not_dvd
    rw [hc, polyMod_mul, sq]
    exact mul_dvd_mul h1 h2
  tfae_have 2 → 1 := polyMod_dvd_of_pow H.k_pos
  tfae_have 3 → 1 := fun h3 => h0.2.2.trans (Polynomial.map_dvd _ h3)
  tfae_have 1 → 3 := by
    intro h1
    have hgc : h₀ ∣ g * c := hc ▸ h0.2.1
    rcases h0.1.prime.dvd_or_dvd hgc with h2 | h2
    · exact h2
    · exact absurd (h0.2.2.trans (Polynomial.map_dvd _ h2)) (hnc h1)
  tfae_have 1 → 2 := by
    intro h1
    have hcop : IsCoprime (polyMod p h) (polyMod p c) :=
      (H.irreducible.coprime_iff_not_dvd).2 (hnc h1)
    have hcop' := isCoprime_polyMod_pow k hcop
    have hd := H.dvd
    rw [hc, polyMod_mul] at hd
    exact hcop'.dvd_of_dvd_mul_right hd
  tfae_finish

/-- (i) ⇒ (ii) of (2.5). -/
theorem dvd_pow_of_dvd [Fact p.Prime] (H : LLLHyp p k f h) {h₀ : ℤ[X]} (h0 : IsH0 p f h h₀)
    {g : ℤ[X]}
    (hg : g ∣ f) (h1 : polyMod p h ∣ polyMod p g) : polyMod (p ^ k) h ∣ polyMod (p ^ k) g :=
  ((H.tfae h0 hg).out 1 2).1 h1

/-- (i) ⇒ (iii) of (2.5). -/
theorem h0_dvd_of_dvd [Fact p.Prime] (H : LLLHyp p k f h) {h₀ : ℤ[X]} (h0 : IsH0 p f h h₀)
    {g : ℤ[X]}
    (hg : g ∣ f) (h1 : polyMod p h ∣ polyMod p g) : h₀ ∣ g :=
  ((H.tfae h0 hg).out 1 3).1 h1

/-- (ii) ⇒ (iii) of (2.5). -/
theorem h0_dvd_of_dvd_pow [Fact p.Prime] (H : LLLHyp p k f h) {h₀ : ℤ[X]} (h0 : IsH0 p f h h₀)
    {g : ℤ[X]}
    (hg : g ∣ f) (h1 : polyMod (p ^ k) h ∣ polyMod (p ^ k) g) : h₀ ∣ g :=
  ((H.tfae h0 hg).out 2 3).1 h1

/-- **The last sentence of (2.5)**: `(h mod p^k)` divides `(h₀ mod p^k)` ("follows if we take
`g = h₀`"). -/
theorem dvd_h0 [Fact p.Prime] (H : LLLHyp p k f h) {h₀ : ℤ[X]} (h0 : IsH0 p f h h₀) :
    polyMod (p ^ k) h ∣ polyMod (p ^ k) h₀ :=
  H.dvd_pow_of_dvd h0 h0.2.1 h0.2.2

/-- `h₀` has positive degree: a constant `c` with `(h mod p) ∣ (c mod p)` is `0` modulo `p`
(otherwise `(c mod p)` is a unit), so `p ∣ c ∣ f` would contradict (2.4). -/
theorem natDegree_h0_pos [Fact p.Prime] (H : LLLHyp p k f h) {h₀ : ℤ[X]} (h0 : IsH0 p f h h₀) :
    0 < h₀.natDegree := by
  by_contra hd
  have hd0 : h₀.natDegree = 0 := by omega
  have hc := eq_C_of_natDegree_eq_zero hd0
  set c := h₀.coeff 0 with hcdef
  by_cases hcp : (Int.castRingHom (ZMod p)) c = 0
  · apply H.polyMod_f_ne_zero
    obtain ⟨d, hd⟩ := h0.2.1
    rw [hd, polyMod_mul, hc, polyMod, map_C, hcp, C_0, zero_mul]
  · have hu : IsUnit (polyMod p h₀) := by
      rw [hc, polyMod, map_C]
      exact isUnit_C.2 (Ne.isUnit hcp)
    exact H.irreducible.not_isUnit (isUnit_of_dvd_unit h0.2.2 hu)

/-- `h₀` is primitive (an irreducible polynomial of positive degree in `ℤ[X]`). -/
theorem isPrimitive_h0 [Fact p.Prime] (H : LLLHyp p k f h) {h₀ : ℤ[X]} (h0 : IsH0 p f h h₀) :
    h₀.IsPrimitive :=
  h0.1.isPrimitive (H.natDegree_h0_pos h0).ne'

end LLLHyp

/-! ### Coefficient vectors -/

/-- The coefficient vector `(a_0, …, a_m)` of a polynomial ([LLL82, (2.6)]: "This vector space is
identified with `ℝ^{m+1}` by identifying `∑_{i=0}^m a_i X^i` with `(a_0, a_1, …, a_m)`"). -/
def coeffVec (m : ℕ) (P : ℤ[X]) : Fin (m + 1) → ℤ := fun j => P.coeff j

/-- The polynomial `∑ a_i X^i` of a vector `(a_0, …, a_{r−1})`. -/
noncomputable def vecPoly {r : ℕ} (v : Fin r → ℤ) : ℤ[X] := ∑ j, C (v j) * X ^ (j : ℕ)

theorem coeff_vecPoly {r : ℕ} (v : Fin r → ℤ) (i : ℕ) :
    (vecPoly v).coeff i = if h : i < r then v ⟨i, h⟩ else 0 := by
  rw [vecPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb
      have : i ≠ (b : ℕ) := fun h' => hb (Fin.ext h'.symm)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    have : i ≠ (j : ℕ) := by omega
    simp [this]

theorem coeff_vecPoly_fin {r : ℕ} (v : Fin r → ℤ) (i : Fin r) : (vecPoly v).coeff i = v i := by
  rw [coeff_vecPoly, dite_eq_left i.isLt]

theorem natDegree_vecPoly_lt {r : ℕ} (v : Fin r → ℤ) (hr : 0 < r) : (vecPoly v).natDegree < r := by
  by_cases h0 : vecPoly v = 0
  · rw [h0, natDegree_zero]
    exact hr
  · by_contra hlt
    have := coeff_vecPoly v (vecPoly v).natDegree
    rw [dite_eq_right hlt] at this
    exact h0 (leadingCoeff_eq_zero.1 this)

theorem natDegree_vecPoly_le {m : ℕ} (v : Fin (m + 1) → ℤ) : (vecPoly v).natDegree ≤ m :=
  Nat.lt_succ_iff.1 (natDegree_vecPoly_lt v (Nat.succ_pos m))

theorem coeffVec_vecPoly {m : ℕ} (v : Fin (m + 1) → ℤ) : coeffVec m (vecPoly v) = v := by
  funext j
  exact coeff_vecPoly_fin v j

theorem vecPoly_coeffVec {m : ℕ} {P : ℤ[X]} (hP : P.natDegree ≤ m) :
    vecPoly (coeffVec m P) = P := by
  ext i
  rw [coeff_vecPoly]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem vecPoly_injective {r : ℕ} : Function.Injective (vecPoly : (Fin r → ℤ) → ℤ[X]) := by
  intro v w hvw
  funext j
  rw [← coeff_vecPoly_fin v j, ← coeff_vecPoly_fin w j, hvw]

/-- `vecPoly` as a `ℤ`-linear map. -/
noncomputable def vecPolyL (r : ℕ) : (Fin r → ℤ) →ₗ[ℤ] ℤ[X] where
  toFun := vecPoly
  map_add' v w := by
    simp only [vecPoly, Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [vecPoly, Pi.smul_apply, smul_eq_mul, C_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_C_mul, mul_assoc]

theorem vecPolyL_apply {r : ℕ} (v : Fin r → ℤ) : vecPolyL r v = vecPoly v := rfl

/-- `vecPoly` agrees with `toPoly` of the list of entries. -/
theorem toPoly_ofFn {r : ℕ} (v : Fin r → ℤ) : toPoly (List.ofFn v) = vecPoly v := by
  ext i
  rw [coeff_toPoly, coeff_vecPoly]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by simpa using not_lt.1 h)]

/-! ### Squared lengths -/

/-- `|P|²`, the square of the length `|P| = (∑ a_i²)^{1/2}` of [LLL82] (introduction), as a natural
number. -/
def polyNormSq (P : ℤ[X]) : ℕ := ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natAbs ^ 2

/-- `|v|²` for an integer vector. -/
def vecNormSq {r : ℕ} (v : Fin r → ℤ) : ℕ := ∑ j, (v j).natAbs ^ 2

/-- `|l|²` for a coefficient list. -/
def listNormSq (l : List ℤ) : ℕ := (l.map fun a => a.natAbs ^ 2).sum

theorem polyNormSq_eq_sum_range {P : ℤ[X]} {N : ℕ} (hN : P.natDegree < N) :
    polyNormSq P = ∑ i ∈ Finset.range N, (P.coeff i).natAbs ^ 2 := by
  unfold polyNormSq
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i hi hni => ?_
  have : P.natDegree < i := by
    rw [Finset.mem_range] at hni
    omega
  rw [coeff_eq_zero_of_natDegree_lt this]
  simp

theorem polyNormSq_eq_sum_support (P : ℤ[X]) :
    polyNormSq P = ∑ i ∈ P.support, (P.coeff i).natAbs ^ 2 := by
  unfold polyNormSq
  symm
  refine Finset.sum_subset supp_subset_range_natDegree_succ fun i _ hni => ?_
  rw [notMem_support_iff.1 hni]
  simp

theorem coeff_sq_le_polyNormSq (P : ℤ[X]) (i : ℕ) : (P.coeff i).natAbs ^ 2 ≤ polyNormSq P := by
  by_cases hi : i ≤ P.natDegree
  · exact Finset.single_le_sum (f := fun i => (P.coeff i).natAbs ^ 2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    simp

theorem one_le_polyNormSq {P : ℤ[X]} (hP : P ≠ 0) : 1 ≤ polyNormSq P := by
  have h1 : 1 ≤ (P.coeff P.natDegree).natAbs ^ 2 := by
    have : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hP
    have := Int.natAbs_pos.2 this
    nlinarith
  exact h1.trans (coeff_sq_le_polyNormSq P _)

theorem polyNormSq_vecPoly {r : ℕ} (v : Fin r → ℤ) : polyNormSq (vecPoly v) = vecNormSq v := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : vecPoly v = 0 := by simp [vecPoly]
    simp [this, polyNormSq, vecNormSq]
  rw [polyNormSq_eq_sum_range (natDegree_vecPoly_lt v hr), vecNormSq,
    ← Fin.sum_univ_eq_sum_range (fun i => ((vecPoly v).coeff i).natAbs ^ 2) r]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_vecPoly_fin]

theorem polyNormSq_toPoly (l : List ℤ) :
    polyNormSq (toPoly l) = ∑ i ∈ Finset.range l.length, (l.getD i 0).natAbs ^ 2 := by
  by_cases hl : l = []
  · subst hl
    simp [polyNormSq]
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hl
  rw [polyNormSq_eq_sum_range (N := l.length) ((natDegree_toPoly_le l).trans_lt (by omega))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_toPoly]

theorem sum_map_eq_sum_range_getD (g : ℤ → ℕ) :
    ∀ l : List ℤ, (l.map g).sum = ∑ i ∈ Finset.range l.length, g (l.getD i 0)
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_eq_sum_range_getD g l, List.length_cons,
      Finset.sum_range_succ', List.getD_cons_zero, add_comm]
    rfl

theorem listNormSq_eq (l : List ℤ) : listNormSq l = polyNormSq (toPoly l) := by
  rw [polyNormSq_toPoly, listNormSq, sum_map_eq_sum_range_getD]

theorem vecNormSq_eq_dot {r : ℕ} (v : Fin r → ℤ) : (vecNormSq v : ℤ) = v ⬝ᵥ v := by
  rw [vecNormSq, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq_abs, sq]

theorem polyNormSq_mul_X_pow (P : ℤ[X]) (i : ℕ) : polyNormSq (P * X ^ i) = polyNormSq P := by
  by_cases hP : P = 0
  · rw [hP, zero_mul]
  rw [polyNormSq_eq_sum_range (N := i + (P.natDegree + 1))
      (by rw [natDegree_mul_X_pow i hP]; omega), Finset.sum_range_add, polyNormSq]
  have h1 : ∑ j ∈ Finset.range i, ((P * X ^ i).coeff j).natAbs ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [coeff_mul_X_pow', ite_eq_right (by omega)]
    simp
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mul_X_pow', ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-! ### The lattice `L` of (2.6) and its basis -/

/-- **The lattice `L` of [LLL82, (2.6)]**, as a set of polynomials: those of degree `≤ m` that,
taken modulo `p^k`, are divisible by `(h mod p^k)`. -/
def latLPoly (p k : ℕ) (h : ℤ[X]) (m : ℕ) : Set ℤ[X] :=
  {P | P.natDegree ≤ m ∧ polyMod (p ^ k) h ∣ polyMod (p ^ k) P}

/-- **The lattice `L` of [LLL82, (2.6)] in `ℤ^{m+1}`**: the coefficient vectors
`(a_0, …, a_m)` of the polynomials of `latLPoly`. -/
def latL (p k : ℕ) (h : ℤ[X]) (m : ℕ) : Set (Fin (m + 1) → ℤ) :=
  {v | polyMod (p ^ k) h ∣ polyMod (p ^ k) (vecPoly v)}

theorem mem_latL_iff {p k : ℕ} {h : ℤ[X]} {m : ℕ} (v : Fin (m + 1) → ℤ) :
    v ∈ latL p k h m ↔ vecPoly v ∈ latLPoly p k h m :=
  ⟨fun hv => ⟨natDegree_vecPoly_le v, hv⟩, fun hv => hv.2⟩

theorem coeffVec_mem_latL_iff {p k : ℕ} {h : ℤ[X]} {m : ℕ} {P : ℤ[X]} (hP : P.natDegree ≤ m) :
    coeffVec m P ∈ latL p k h m ↔ P ∈ latLPoly p k h m := by
  rw [mem_latL_iff, vecPoly_coeffVec hP]

/-- The `i`-th basis polynomial of [LLL82, (2.6)], `0`-indexed: `q X^i` for `i < l` and
`h X^{i−l}` for `i ≥ l` (with `q = p^k`). -/
noncomputable def latPoly (q : ℤ) (h : ℤ[X]) (l i : ℕ) : ℤ[X] :=
  if i < l then C q * X ^ i else h * X ^ (i - l)

/-- **The basis of [LLL82, (2.6)] as an integer matrix**, computed from the coefficient list of
`h`: row `i` is the coefficient vector of `latPoly q (toPoly h) l i` (`latBasis_eq`), i.e. of
`p^k X^i` (`i < l`) and of `h X^{i−l}` (`l ≤ i ≤ m`). This is the input of the basis reduction
algorithm in algorithm (3.1). -/
def latBasis (q : ℤ) (h : List ℤ) (l m : ℕ) : Fin (m + 1) → Fin (m + 1) → ℤ := fun i j =>
  if (i : ℕ) < l then (if (j : ℕ) = i then q else 0)
  else if (i : ℕ) - l ≤ (j : ℕ) then h.getD ((j : ℕ) - ((i : ℕ) - l)) 0 else 0

theorem latBasis_eq (q : ℤ) (h : List ℤ) (l m : ℕ) (i j : Fin (m + 1)) :
    latBasis q h l m i j = (latPoly q (toPoly h) l i).coeff j := by
  unfold latBasis latPoly
  by_cases h1 : (i : ℕ) < l
  · rw [ite_eq_left h1, ite_eq_left h1, coeff_C_mul_X_pow]
  · rw [ite_eq_right h1, ite_eq_right h1, coeff_mul_X_pow', coeff_toPoly]

section Basis

variable {h : ℤ[X]} {l : ℕ}

theorem natDegree_latPoly_le (q : ℤ) (hh : h.Monic) (hl : h.natDegree = l) (i : ℕ) :
    (latPoly q h l i).natDegree ≤ i := by
  unfold latPoly
  split_ifs with hi
  · exact natDegree_C_mul_X_pow_le q i
  · rw [natDegree_mul_X_pow _ hh.ne_zero, hl]
    omega

theorem coeff_latPoly_self (q : ℤ) (hh : h.Monic) (hl : h.natDegree = l) (i : ℕ) :
    (latPoly q h l i).coeff i = if i < l then q else 1 := by
  unfold latPoly
  split_ifs with hi
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · rw [coeff_mul_X_pow', ite_eq_left (by omega), show i - (i - l) = l by omega, ← hl]
    exact hh.coeff_natDegree

/-- The basis polynomials lie in `L` ([LLL82, (2.6)]). -/
theorem latPoly_mem (p k : ℕ) (hh : h.Monic) (hl : h.natDegree = l) {m i : ℕ} (hi : i ≤ m) :
    latPoly ((p : ℤ) ^ k) h l i ∈ latLPoly p k h m := by
  refine ⟨(natDegree_latPoly_le _ hh hl i).trans hi, ?_⟩
  unfold latPoly
  split_ifs
  · rw [polyMod_C_pow_mul]
    exact dvd_zero _
  · rw [polyMod_mul]
    exact dvd_mul_right _ _

theorem vecPoly_latBasis (q : ℤ) {hl' : List ℤ} (hh : (toPoly hl').Monic)
    (hl : (toPoly hl').natDegree = l) {m : ℕ} (i : Fin (m + 1)) :
    vecPoly (latBasis q hl' l m i) = latPoly q (toPoly hl') l i := by
  have : latBasis q hl' l m i = coeffVec m (latPoly q (toPoly hl') l i) := by
    funext j
    rw [latBasis_eq]
    rfl
  rw [this, vecPoly_coeffVec ((natDegree_latPoly_le q hh hl i).trans (Nat.lt_succ_iff.1 i.isLt))]

/-- `latBasis` is lower triangular. -/
theorem latBasis_eq_zero_of_lt (q : ℤ) {hl' : List ℤ} (hh : (toPoly hl').Monic)
    (hl : (toPoly hl').natDegree = l) {m : ℕ} {i j : Fin (m + 1)} (hij : i < j) :
    latBasis q hl' l m i j = 0 := by
  rw [latBasis_eq]
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_latPoly_le q hh hl i).trans_lt hij)

/-- **`d(L) = p^{kl}`** ([LLL82, (2.6)], "From (1.1) it follows that `d(L) = p^{kl}`"): the basis
matrix is lower triangular with diagonal entries `q` (`l` times) and `1`, so its determinant is
`q^l`. -/
theorem det_latBasis (q : ℤ) {hl' : List ℤ} (hh : (toPoly hl').Monic)
    (hl : (toPoly hl').natDegree = l) {m : ℕ} (hlm : l ≤ m + 1) :
    (Matrix.of (latBasis q hl' l m)).det = q ^ l := by
  rw [Matrix.det_of_isLowerTriangular]
  · have hdiag : ∀ i : Fin (m + 1), Matrix.of (latBasis q hl' l m) i i =
        (fun t : ℕ => if t < l then q else 1) i := by
      intro i
      rw [Matrix.of_apply, latBasis_eq, coeff_latPoly_self q hh hl]
    rw [Finset.prod_congr rfl fun i _ => hdiag i,
      Fin.prod_univ_eq_prod_range (fun t : ℕ => if t < l then q else 1) (m + 1),
      show m + 1 = l + (m + 1 - l) by omega, Finset.prod_range_add]
    have h1 : ∏ x ∈ Finset.range l, (if x < l then q else 1) = q ^ l := by
      rw [Finset.prod_congr rfl fun x hx => ite_eq_left (Finset.mem_range.1 hx),
        Finset.prod_const, Finset.card_range]
    have h2 : ∏ x ∈ Finset.range (m + 1 - l), (if l + x < l then q else 1) = 1 :=
      Finset.prod_eq_one fun x _ => ite_eq_right (by omega)
    rw [h1, h2, mul_one]
  · intro i j hij
    exact latBasis_eq_zero_of_lt q hh hl hij

/-- Integer vectors forming a matrix of nonzero determinant are linearly independent. -/
theorem linearIndependent_of_det_ne_zero {r : ℕ} (b : Fin r → Fin r → ℤ)
    (hdet : (Matrix.of b).det ≠ 0) : LinearIndependent ℤ b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  apply hdet
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨g, ?_, ?_⟩
  · intro h0
    obtain ⟨i, hi⟩ := hne
    exact hi (by rw [h0]; rfl)
  · funext j
    have := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    exact this

/-- **The basis of (2.6) is linearly independent.** -/
theorem linearIndependent_latBasis {p k : ℕ} [Fact p.Prime] {hl' : List ℤ}
    (hh : (toPoly hl').Monic) (hl : (toPoly hl').natDegree = l) {m : ℕ} (hlm : l ≤ m + 1) :
    LinearIndependent ℤ (latBasis ((p : ℤ) ^ k) hl' l m) := by
  apply linearIndependent_of_det_ne_zero
  rw [det_latBasis _ hh hl hlm]
  exact pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

/-- **The basis of (2.6) spans `L`** ([LLL82, (2.6)]: "using (2.1), … a basis of `L` is given by
`{p^k X^i : 0 ≤ i < l} ∪ {h X^j : 0 ≤ j ≤ m − l}`"): a vector lies in the `ℤ`-span of
`latBasis` iff its polynomial is divisible by `(h mod p^k)` modulo `p^k`. For `⇐`, divide by the
monic `h`: `P = (P div h) h + (P mod h)`, and `(P mod h)` has degree `< l` and is divisible by the
monic `(h mod p^k)` of degree `l` modulo `p^k`, so it vanishes modulo `p^k`. -/
theorem span_latBasis {p k : ℕ} (hk : 0 < k) [Fact p.Prime] {hl' : List ℤ}
    (hh : (toPoly hl').Monic) (hl : (toPoly hl').natDegree = l) (hl0 : 0 < l) {m : ℕ}
    (hlm : l ≤ m) :
    (Submodule.span ℤ (Set.range (latBasis ((p : ℤ) ^ k) hl' l m)) : Set (Fin (m + 1) → ℤ)) =
      latL p k (toPoly hl') m := by
  set q : ℤ := (p : ℤ) ^ k with hq
  set h := toPoly hl' with hhdef
  ext v
  simp only [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    show polyMod (p ^ k) h ∣ polyMod (p ^ k) (vecPoly _)
    rw [← vecPolyL_apply, map_sum]
    simp only [map_smul, vecPolyL_apply]
    unfold polyMod
    rw [Polynomial.map_sum]
    refine Finset.dvd_sum fun i _ => ?_
    rw [vecPoly_latBasis q hh hl, zsmul_eq_mul, Polynomial.map_mul]
    exact dvd_mul_of_dvd_right (latPoly_mem p k hh hl (Nat.lt_succ_iff.1 i.isLt)).2 _
  · intro hv
    set P := vecPoly v with hP
    have hPm : P.natDegree ≤ m := natDegree_vecPoly_le v
    have hh1 : h ≠ 1 := by
      intro h1
      rw [h1, natDegree_one] at hl
      omega
    set Q := P /ₘ h with hQ
    set R := P %ₘ h with hR
    have hRdeg : R.natDegree < l := hl ▸ natDegree_modByMonic_lt P hh hh1
    have hQdeg : Q.natDegree ≤ m - l := by
      rw [hQ, natDegree_divByMonic P hh, hl]
      omega
    have hPRQ : R + h * Q = P := modByMonic_add_div P h
    -- `(R mod p^k)` vanishes
    have hRmod : polyMod (p ^ k) R = 0 := by
      have h1 : polyMod (p ^ k) h ∣ polyMod (p ^ k) R := by
        have h2 : R = P - h * Q := by rw [← hPRQ]; ring
        unfold polyMod
        rw [h2, Polynomial.map_sub, Polynomial.map_mul]
        exact dvd_sub hv (dvd_mul_right _ _)
      by_contra hne
      have hmon : (polyMod (p ^ k) h).Monic := hh.map _
      have hpk : Nontrivial (ZMod (p ^ k)) := by
        have : 1 < p ^ k := Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
        exact ZMod.nontrivial_iff.2 this.ne'
      have hdeg : (polyMod (p ^ k) R).natDegree < (polyMod (p ^ k) h).natDegree := by
        rw [hh.natDegree_map _, hl]
        exact natDegree_map_le.trans_lt hRdeg
      exact hmon.not_dvd_of_natDegree_lt hne hdeg h1
    obtain ⟨R', hR'⟩ := (polyMod_eq_zero_iff _ _).1 hRmod
    push_cast at hR'
    have hR'deg : R'.natDegree < l := by
      by_cases hR0 : R' = 0
      · rw [hR0, natDegree_zero]
        exact hl0
      · have : R.natDegree = R'.natDegree := by
          rw [hR', natDegree_C_mul (pow_ne_zero _ (by exact_mod_cast
            (Fact.out : p.Prime).ne_zero))]
        omega
    refine ⟨fun i => if (i : ℕ) < l then R'.coeff i else Q.coeff ((i : ℕ) - l), ?_⟩
    apply vecPoly_injective
    rw [← vecPolyL_apply, map_sum]
    simp only [map_smul, vecPolyL_apply, vecPoly_latBasis q hh hl, smul_eq_C_mul]
    rw [← hP, ← hPRQ, hR',
      Fin.sum_univ_eq_sum_range (fun t : ℕ => C (if t < l then R'.coeff t else Q.coeff (t - l)) *
        latPoly q h l t) (m + 1),
      show m + 1 = l + (m + 1 - l) by omega, Finset.sum_range_add]
    congr 1
    · conv_rhs => rw [as_sum_range' R' l hR'deg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t < l := Finset.mem_range.1 ht
      rw [ite_eq_left ht', latPoly, ite_eq_left ht', ← C_mul_X_pow_eq_monomial, hq]
      ring
    · conv_rhs => rw [as_sum_range' Q (m + 1 - l) (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [ite_eq_right (by omega), latPoly, ite_eq_right (by omega), ← C_mul_X_pow_eq_monomial,
        show l + t - l = t by omega]
      ring

end Basis

/-! ### Mignotte's bound in LLL82's form -/

/-- `C(2d, d)` is monotone in `d`. -/
theorem choose_two_mul_mono {d m : ℕ} (h : d ≤ m) : (2 * d).choose d ≤ (2 * m).choose m := by
  rw [← Nat.centralBinom_eq_two_mul_choose, ← Nat.centralBinom_eq_two_mul_choose]
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine ih.trans ?_
    have := Nat.succ_mul_centralBinom_succ m
    have h1 : (m + 1) * m.centralBinom ≤ 2 * (2 * m + 1) * m.centralBinom :=
      Nat.mul_le_mul_right _ (by omega)
    rw [← this] at h1
    exact le_of_mul_le_mul_left h1 (Nat.succ_pos m)

/-- **Mignotte's bound in the form of [LLL82, proof of (2.13)]**: if `g ∣ f ≠ 0` in `ℤ[X]` and
`deg g ≤ m`, then `|g|² ≤ C(2m, m) |f|²`, i.e. `|g| ≤ C(2m, m)^{1/2} |f|`. With `d = deg g` and the
Mahler measure `M`: `|g_i| ≤ C(d, i) M(g)` (`norm_coeff_le_choose_mul_mahlerMeasure`), so
`|g|² ≤ (∑_i C(d, i)²) M(g)² = C(2d, d) M(g)²`; `M(g) ≤ M(g) M(f/g) = M(f)` since the cofactor has
a nonzero integer leading coefficient; and `M(f) ≤ |f|` (Landau's inequality). -/
theorem polyNormSq_le_of_dvd {f g : ℤ[X]} (hf : f ≠ 0) (hg : g ∣ f) {m : ℕ}
    (hm : g.natDegree ≤ m) : polyNormSq g ≤ (2 * m).choose m * polyNormSq f := by
  obtain ⟨q, rfl⟩ := hg
  have hq : q ≠ 0 := by
    rintro rfl
    exact hf (mul_zero g)
  set φ : ℤ →+* ℂ := Int.castRingHom ℂ with hφdef
  have hφ : Function.Injective φ := φ.injective_int
  have hnorm : ∀ z : ℤ, ‖φ z‖ = |(z : ℝ)| := fun z => by
    simp [φ, Complex.norm_intCast]
  set d := g.natDegree with hd
  have hQ : 1 ≤ (q.map φ).mahlerMeasure := by
    apply one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    rw [leadingCoeff_map_of_injective hφ, hnorm]
    have h0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
    have : (1 : ℝ) ≤ |(q.leadingCoeff : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    exact this
  set M := ((g * q).map φ).mahlerMeasure with hM
  have hM0 : 0 ≤ M := mahlerMeasure_nonneg _
  -- coefficientwise Mignotte
  have hcoef : ∀ i, ((g.coeff i : ℤ) : ℝ) ^ 2 ≤ ((d.choose i : ℕ) : ℝ) ^ 2 * M ^ 2 := by
    intro i
    have h1 := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i (g.map φ)
      (q.map φ) hQ
    rw [← Polynomial.map_mul, natDegree_map_eq_of_injective hφ, coeff_map, hnorm] at h1
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs, mul_pow] at this
  -- Landau
  have hLandau : M ^ 2 ≤ (polyNormSq (g * q) : ℝ) := by
    have h2 := mahlerMeasure_le_sqrt_sum_sq_norm_coeff ((g * q).map φ)
    rw [support_map_of_injective _ hφ] at h2
    have h3 : ∑ i ∈ (g * q).support, ‖((g * q).map φ).coeff i‖ ^ 2 = (polyNormSq (g * q) : ℝ) := by
      rw [polyNormSq_eq_sum_support]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_map, hnorm, Nat.cast_natAbs, Int.cast_abs]
    rw [h3] at h2
    have := pow_le_pow_left₀ hM0 h2 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hsum : (polyNormSq g : ℝ) ≤ ((2 * d).choose d : ℝ) * M ^ 2 := by
    rw [polyNormSq]
    push_cast
    calc ∑ i ∈ Finset.range (d + 1), (((g.coeff i).natAbs : ℕ) : ℝ) ^ 2
        ≤ ∑ i ∈ Finset.range (d + 1), ((d.choose i : ℕ) : ℝ) ^ 2 * M ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
          exact hcoef i
      _ = ((2 * d).choose d : ℝ) * M ^ 2 := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose_sq d
  have hmono : ((2 * d).choose d : ℝ) ≤ ((2 * m).choose m : ℝ) := by
    exact_mod_cast choose_two_mul_mono hm
  have : (polyNormSq g : ℝ) ≤ ((2 * m).choose m : ℝ) * (polyNormSq (g * q) : ℝ) :=
    hsum.trans (mul_le_mul hmono hLandau (by positivity) (by positivity))
  exact_mod_cast this

/-! ### The conditions in integer form -/

/-- **(2.8) in integer form**: `p^{kl} > |f|^m |b|^n` iff `F^m B^n < (p^k)^{2l}` for `F = |f|²`,
`B = |b|²`. -/
theorem cond_2_8_iff (p k l m n F B : ℕ) :
    √(F : ℝ) ^ m * √(B : ℝ) ^ n < (p : ℝ) ^ (k * l) ↔ F ^ m * B ^ n < (p ^ k) ^ (2 * l) := by
  have hL : 0 ≤ √(F : ℝ) ^ m * √(B : ℝ) ^ n := by positivity
  rw [← pow_lt_pow_iff_left₀ hL (by positivity) (two_ne_zero), mul_pow, ← pow_mul, ← pow_mul,
    mul_comm m 2, mul_comm n 2, pow_mul, pow_mul, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (k * l) 2, ← mul_assoc, mul_comm 2 k,
    mul_assoc, pow_mul]
  exact_mod_cast Iff.rfl

/-- **(2.14) in integer form**: `p^{kl} > 2^{mn/2} C(2m, m)^{n/2} |f|^{m+n}` iff
`2^{mn} C(2m, m)^n F^{m+n} < (p^k)^{2l}`. -/
theorem cond_2_14_iff (p k l m n F : ℕ) :
    (2 : ℝ) ^ ((m * n : ℝ) / 2) * ((2 * m).choose m : ℝ) ^ ((n : ℝ) / 2) * √(F : ℝ) ^ (m + n) <
        (p : ℝ) ^ (k * l) ↔
      2 ^ (m * n) * (2 * m).choose m ^ n * F ^ (m + n) < (p ^ k) ^ (2 * l) := by
  have hL : 0 ≤ (2 : ℝ) ^ ((m * n : ℝ) / 2) * ((2 * m).choose m : ℝ) ^ ((n : ℝ) / 2) *
      √(F : ℝ) ^ (m + n) := by positivity
  rw [← pow_lt_pow_iff_left₀ hL (by positivity) (two_ne_zero), mul_pow, mul_pow]
  have h1 : ((2 : ℝ) ^ ((m * n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (m * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
    rw [← Real.rpow_natCast]
    push_cast
    ring_nf
  have h2 : (((2 * m).choose m : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = ((2 * m).choose m : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h3 : (√(F : ℝ) ^ (m + n)) ^ 2 = (F : ℝ) ^ (m + n) := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  have h4 : ((p : ℝ) ^ (k * l)) ^ 2 = (((p ^ k) ^ (2 * l) : ℕ) : ℝ) := by
    push_cast
    rw [← pow_mul, ← pow_mul]
    ring_nf
  rw [h1, h2, h3, h4]
  exact_mod_cast Iff.rfl

/-- **(2.15) and (2.17) in integer form**: for `n > 0` and `F ≥ 1`,
`|b| < (p^{kl}/|f|^m)^{1/n}` iff `F^m B^n < (p^k)^{2l}`. -/
theorem cond_2_15_iff {p k l m n F : ℕ} (hn : 0 < n) (hF : 1 ≤ F) (B : ℕ) :
    √(B : ℝ) < ((p : ℝ) ^ (k * l) / √(F : ℝ) ^ m) ^ (1 / (n : ℝ)) ↔
      F ^ m * B ^ n < (p ^ k) ^ (2 * l) := by
  have hF0 : 0 < √(F : ℝ) ^ m := by
    have : (0 : ℝ) < F := by exact_mod_cast hF
    positivity
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (Real.sqrt_nonneg _) (by positivity)
    (by exact_mod_cast hn), Real.rpow_natCast, lt_div_iff₀ hF0, mul_comm, cond_2_8_iff]

/-- **The inequality of (3.3) in integer form** (the case `m = n − 1` of (2.14), `n ≥ 1`):
`p^{kl} > 2^{(n−1)n/2} C(2(n−1), n−1)^{n/2} |f|^{2n−1}` iff
`2^{(n−1)n} C(2(n−1), n−1)^n F^{2n−1} < (p^k)^{2l}`. -/
theorem cond_3_3_iff {p k l n : ℕ} (hn : 1 ≤ n) (F : ℕ) :
    (2 : ℝ) ^ (((n - 1 : ℕ) * n : ℝ) / 2) * ((2 * (n - 1)).choose (n - 1) : ℝ) ^ ((n : ℝ) / 2) *
        √(F : ℝ) ^ (2 * n - 1) < (p : ℝ) ^ (k * l) ↔
      2 ^ ((n - 1) * n) * (2 * (n - 1)).choose (n - 1) ^ n * F ^ (2 * n - 1) <
        (p ^ k) ^ (2 * l) := by
  have e : 2 * n - 1 = (n - 1) + n := by omega
  rw [e]
  exact_mod_cast cond_2_14_iff p k l (n - 1) n F

end ShortestVectorLIP.Factoring
