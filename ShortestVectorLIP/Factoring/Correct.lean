import ShortestVectorLIP.Factoring.Prop27
import ShortestVectorLIP.Factoring.ShortVectors
import ShortestVectorLIP.Factoring.Algorithm

/-!
# Correctness of the algorithms of [LLL82, §3]; Propositions (2.13), (2.16) and Theorem (3.6)

A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
coefficients*, Math. Ann. 261 (1982) 515–534.

## Propositions (2.13) and (2.16)

`prop_2_13` and `prop_2_16` are LLL82's propositions, obtained from `prop_2_13_of` and
`prop_2_16_of` (`ShortVectors.lean`, which take the conclusion of (2.7) as a hypothesis) and
Proposition (2.7) (`prop_2_7`, `Prop27.lean`). `prop_2_16_gcd` is "`h₀ = gcd(b_1, …, b_t)`" with
Mathlib's gcd in `ℤ[X]` (up to sign); `prop_2_13_real` and `prop_2_16_real` use LLL82's real
conditions (2.14), (2.15), (2.17); `leastK_real_spec` is the `k` of (3.3) with LLL82's real
inequality.

## Algorithm (3.1)

`alg31_spec`: under (2.1)–(2.4), `m ≥ l` and (2.14) (integer form), "an algorithm that decides
whether `deg(h₀) ≤ m`, with `h₀` as in (2.5), and determines `h₀` if indeed `deg(h₀) ≤ m`":
`alg31` succeeds iff `deg h₀ ≤ m` ((2.13) for the reduced basis `LLL.lllInt` of `latBasis`), and
then returns `±h₀` with positive leading coefficient, trimmed ((2.16) and `gcdPrim_spec`: the
computed gcd and `h₀` divide each other).

## Algorithm (3.3)

`alg33_spec`: "an algorithm that determines `h₀`, the irreducible factor of `f` for which
`(h mod p)` divides `(h₀ mod p)`", for primitive `f` and `h` with (2.1)–(2.4) for `k = 1`:
`alg33 p f h = ±h₀`. The lift `H` satisfies (2.1)–(2.4) for the computed `k` with the same `h₀`
(Hensel: `henselLift_monic`, `henselLift_map_dvd`, `henselLift_congr_fst`); (2.14) holds for every
`m ≤ n − 1` (`cond214_le_bound33` and `leastK_spec`); "If this does not occur for any `m` in the
sequence then `deg(h₀) > n − 1`, so `h₀ = f`" (`eq_or_eq_neg_of_dvd_of_natDegree_le`, `f`
primitive).

## Algorithm (3.5) and Theorem (3.6)

* `Inv35`: the invariant of the third step ("a decomposition `f = f₁f₂` in `ℤ[X]` such that the
  complete factorizations of `f₁` in `ℤ[X]` and `(f₂ mod p)` in `𝔽ₚ[X]` are known");
  `inv35_step`: one pass preserves it and lowers `deg f₂` unless `deg f₂ = 0` — (2.1)–(2.4) hold
  for `f₂` and the lift of the first modular factor with `k = 1` ("Therefore (2.4) is valid for
  every irreducible factor `(h mod p)` of `(f mod p)`"), and the modular factors deleted are exactly
  those dividing `(h₀ mod p)`; `inv35_iterate`: the fuel `deg f` suffices.
* `factorSqf_spec`: for `R(f, f′) ≠ 0`, the output is a list of irreducible polynomials with
  product `±f` (at the end `f₂ = ±1`).
* **`factor35_spec` (Theorem (3.6), correctness)**: "The above algorithm factors any primitive
  polynomial `f ∈ ℤ[X]` of positive degree `n` into irreducible factors in `ℤ[X]`": every output
  polynomial is irreducible and their product is `±f`. For `R(f, f′) = 0`, the trial divisions end
  with the cofactor `±1` because "each irreducible factor of `g` in `ℤ[X]` divides `f₀`"
  (`irreducible_dvd_of_dvd_derivative`).
* `factor35_dvd`, `factor35_complete`: the factors divide `f`, and every irreducible factor of `f`
  is associated to one of them.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.Factoring

open Polynomial

/-! ### Propositions (2.13) and (2.16) -/

/-- **Proposition (2.13)** ([LLL82]): "Let `p, k, f, n, h, l` be as at the beginning of this
section, `h₀` as in (2.5), and `m, L` as in (2.6). Suppose that `b_1, b_2, …, b_{m+1}` is a reduced
basis for `L` (see (1.4) and (1.5)), and that (2.14) `p^{kl} > 2^{mn/2} (2m choose m)^{n/2}
|f|^{m+n}`. Then we have `deg(h₀) ≤ m` if and only if (2.15) `|b_1| < (p^{kl}/|f|^m)^{1/n}`."
Integer forms of (2.14) and (2.15) (`cond_2_14_iff`, `cond_2_15_iff`); the basis is `0`-indexed. -/
theorem prop_2_13 {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (hm : h.natDegree ≤ m) {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hred : LLL.IsLLLReduced (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hli : LinearIndependent ℚ (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    (h214 : 2 ^ (m * f.natDegree) * (2 * m).choose m ^ f.natDegree *
      polyNormSq f ^ (m + f.natDegree) < (p ^ k) ^ (2 * h.natDegree)) :
    h₀.natDegree ≤ m ↔
      polyNormSq f ^ m * vecNormSq (b 0) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree) :=
  prop_2_13_of H h0 hm (fun _ hb hc => (prop_2_7 H h0 hm hb hc).1) hred hli hspan h214

/-- **Proposition (2.16)** ([LLL82]): "Let the notation and the hypotheses be the same as in
(2.13), and assume in addition that there exists an index `j ∈ {1, 2, …, m + 1}` for which (2.17)
`|b_j| < (p^{kl}/|f|^m)^{1/n}`. Let `t` be the largest such `j`. Then we have
`deg(h₀) = m + 1 − t`, `h₀ = gcd(b_1, b_2, …, b_t)`, and (2.17) holds for all `j` with
`1 ≤ j ≤ t`." Here `t` is LLL82's (`1`-indexed) and the gcd statement is the universal property:
`h₀` divides `b_1, …, b_t`, and every common divisor of them divides `h₀`. -/
theorem prop_2_16 {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (hm : h.natDegree ≤ m) {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hred : LLL.IsLLLReduced (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hli : LinearIndependent ℚ (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    (h214 : 2 ^ (m * f.natDegree) * (2 * m).choose m ^ f.natDegree *
      polyNormSq f ^ (m + f.natDegree) < (p ^ k) ^ (2 * h.natDegree))
    {t : ℕ}
    (ht : ∃ j : Fin (m + 1), (j : ℕ) + 1 = t ∧
      polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree))
    (hmax : ∀ j : Fin (m + 1),
      polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree) →
        (j : ℕ) < t) :
    h₀.natDegree = m + 1 - t ∧
      (∀ j : Fin (m + 1), (j : ℕ) < t →
        polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree)) ∧
      (∀ j : Fin (m + 1), (j : ℕ) < t → h₀ ∣ vecPoly (b j)) ∧
      (∀ d : ℤ[X], (∀ j : Fin (m + 1), (j : ℕ) < t → d ∣ vecPoly (b j)) → d ∣ h₀) :=
  prop_2_16_of H h0 hm (fun _ hb hc => (prop_2_7 H h0 hm hb hc).1) hred hli hspan h214 ht hmax

/-! ### Auxiliary facts -/

/-- In `ℤ[X]`, associated polynomials agree up to sign. -/
theorem eq_or_eq_neg_of_associated {a b : ℤ[X]} (h : Associated a b) : b = a ∨ b = -a := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr, hrC⟩ := Polynomial.isUnit_iff.1 u.isUnit
  rcases Int.isUnit_iff.1 hr with rfl | rfl
  · left
    rw [← hu, ← hrC, C_1, mul_one]
  · right
    rw [← hu, ← hrC, C_neg, C_1, mul_neg_one]

/-- A divisor `h₀` of a primitive `f` with `deg f ≤ deg h₀` is `±f`. -/
theorem eq_or_eq_neg_of_dvd_of_natDegree_le {f h₀ : ℤ[X]} (hf : f.IsPrimitive) (hdvd : h₀ ∣ f)
    (hdeg : f.natDegree ≤ h₀.natDegree) : f = h₀ ∨ f = -h₀ := by
  obtain ⟨c, hc⟩ := hdvd
  have hf0 := hf.ne_zero
  have hh0 : h₀ ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hc
    exact hf0 hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact hf0 hc
  rw [hc, natDegree_mul hh0 hc0] at hdeg
  have hcd : c.natDegree = 0 := by omega
  have hcC := eq_C_of_natDegree_eq_zero hcd
  have hu : IsUnit (c.coeff 0) := by
    refine (isPrimitive_iff_isUnit_of_C_dvd.1 hf) (c.coeff 0) ?_
    rw [hc, ← hcC]
    exact dvd_mul_left _ _
  rcases Int.isUnit_iff.1 hu with h1 | h1
  · left
    rw [hc, hcC, h1, C_1, mul_one]
  · right
    rw [hc, hcC, h1, C_neg, C_1, mul_neg_one]

/-- An irreducible divisor of a primitive polynomial has positive degree. -/
theorem natDegree_pos_of_irreducible_dvd {f q : ℤ[X]} (hf : f.IsPrimitive) (hq : Irreducible q)
    (hqf : q ∣ f) : 0 < q.natDegree := by
  by_contra h0
  have hq0 : q.natDegree = 0 := by omega
  have hqC := eq_C_of_natDegree_eq_zero hq0
  have hu : IsUnit (q.coeff 0) := (isPrimitive_iff_isUnit_of_C_dvd.1 hf) _ (hqC ▸ hqf)
  exact hq.not_isUnit (hqC ▸ isUnit_C.2 hu)

/-- `LLLHyp` with `k = 1` from the hypotheses modulo `p`. -/
theorem LLLHyp.of_mod_p {p : ℕ} {f h : ℤ[X]} (hn : 0 < f.natDegree) (hh : h.Monic)
    (hd : polyMod p h ∣ polyMod p f) (hirr : Irreducible (polyMod p h))
    (hsq : ¬ polyMod p h ^ 2 ∣ polyMod p f) : LLLHyp p 1 f h :=
  ⟨Nat.one_pos, hn, hh, by rw [pow_one]; exact hd, hirr, hsq⟩

/-! ### Correctness of algorithm (3.1) -/

theorem test217_eq {F m n Q r : ℕ} (b : Fin r → Fin r → ℤ) {j : ℕ} (hj : j < r) :
    test217 F m n Q b j = decide (F ^ m * vecNormSq (b ⟨j, hj⟩) ^ n < Q) := by
  rw [test217, dite_eq_left hj]

theorem mem_firstRows {r : ℕ} (b : Fin r → Fin r → ℤ) {t : ℕ} (ht : t ≤ r) (x : List ℤ) :
    x ∈ firstRows b t ↔ ∃ j : Fin r, (j : ℕ) < t ∧ x = List.ofFn (b j) := by
  rw [firstRows, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    exact ⟨⟨j, by omega⟩, hj, by rw [dite_eq_left (show j < r by omega)]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.2 hj, by rw [dite_eq_left j.isLt]⟩

/-- **Correctness of algorithm (3.1)** ([LLL82, (3.1)], by (2.13) and (2.16)): under (2.1)–(2.4),
`m ≥ l` and (2.14) (integer form), `alg31` succeeds iff `deg(h₀) ≤ m`, and then returns `±h₀`,
with positive leading coefficient and no trailing zeros. -/
theorem alg31_spec {p : ℕ} [Fact p.Prime] {k : ℕ} {f h : List ℤ} {m : ℕ} {h₀ : ℤ[X]}
    (H : LLLHyp p k (toPoly f) (toPoly h)) (h0 : IsH0 p (toPoly f) (toPoly h) h₀)
    (hm : deg h ≤ m)
    (h214 : 2 ^ (m * deg f) * (2 * m).choose m ^ deg f * listNormSq f ^ (m + deg f) <
      (p ^ k) ^ (2 * deg h)) :
    ((alg31 p k f h m).isSome ↔ h₀.natDegree ≤ m) ∧
      ∀ r, alg31 p k f h m = some r → (toPoly r = h₀ ∨ toPoly r = -h₀) ∧ 0 < lead r ∧
        trim r = r := by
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
  set ok := test217 (listNormSq f) m (deg f) ((p ^ k) ^ (2 * deg h)) b with hok
  have hokj : ∀ j : Fin (m + 1), ok j = true ↔ polyNormSq (toPoly f) ^ m *
      vecNormSq (b j) ^ (toPoly f).natDegree < (p ^ k) ^ (2 * (toPoly h).natDegree) := by
    intro j
    rw [hok, test217_eq b j.isLt, decide_eq_true_iff, hn', hl', ← hF]
  have hdef : alg31 p k f h m = if ok 0 then some (gcdPrim (firstRows b (lastIdx ok (m + 1))))
      else none := rfl
  have H213 := prop_2_13 H h0 hm' hred hli hspan h214'
  refine ⟨?_, ?_⟩
  · rw [hdef, H213, ← hokj 0]
    by_cases h1 : ok 0 = true
    · rw [ite_eq_left h1]
      simp [h1]
    · rw [ite_eq_right h1]
      simp [h1]
  · intro r hr
    rw [hdef] at hr
    by_cases h1 : ok 0 = true
    · rw [ite_eq_left h1, Option.some.injEq] at hr
      subst hr
      set t := lastIdx ok (m + 1) with ht
      obtain ⟨ht1, ht2, ht3⟩ := lastIdx_spec ok (m + 1)
      have htpos : 0 < t := ht2 0 (Nat.succ_pos m) h1
      have htok : ok (t - 1) = true := ht3 htpos
      have hex : ∃ j : Fin (m + 1), (j : ℕ) + 1 = t ∧ polyNormSq (toPoly f) ^ m *
          vecNormSq (b j) ^ (toPoly f).natDegree < (p ^ k) ^ (2 * (toPoly h).natDegree) :=
        ⟨⟨t - 1, by omega⟩, by simp only; omega, (hokj ⟨t - 1, by omega⟩).1 htok⟩
      have hmax : ∀ j : Fin (m + 1), polyNormSq (toPoly f) ^ m *
          vecNormSq (b j) ^ (toPoly f).natDegree < (p ^ k) ^ (2 * (toPoly h).natDegree) →
            (j : ℕ) < t := fun j hj => ht2 j j.isLt ((hokj j).2 hj)
      obtain ⟨-, -, hdvd, huniv⟩ := prop_2_16 H h0 hm' hred hli hspan h214' hex hmax
      -- the rows are nonzero
      have hb0 : vecPoly (b 0) ≠ 0 := by
        intro h0'
        have : b 0 = 0 := vecPoly_injective (by rw [h0']; simp [vecPoly])
        have hK := hli.ne_zero (0 : Fin (m + 1))
        apply hK
        funext c
        simp [LLL.toK, this]
      have hbs : ∃ x ∈ firstRows b t, toPoly x ≠ 0 :=
        ⟨List.ofFn (b 0), (mem_firstRows b ht1 _).2 ⟨0, htpos, rfl⟩, by rwa [toPoly_ofFn]⟩
      obtain ⟨hP1, hP2, hP3, hP4⟩ := gcdPrim_spec hbs
      have hPh0 : toPoly (gcdPrim (firstRows b t)) ∣ h₀ := by
        refine huniv _ fun j hj => ?_
        rw [← toPoly_ofFn]
        exact hP3 _ ((mem_firstRows b ht1 _).2 ⟨j, hj, rfl⟩)
      have hh0P : h₀ ∣ toPoly (gcdPrim (firstRows b t)) := by
        refine hP4 h₀ (H.isPrimitive_h0 h0) fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := (mem_firstRows b ht1 _).1 hx
        rw [toPoly_ofFn]
        exact hdvd j hj
      have hassoc : Associated h₀ (toPoly (gcdPrim (firstRows b t))) :=
        associated_of_dvd_dvd hh0P hPh0
      refine ⟨eq_or_eq_neg_of_associated hassoc, hP2, trim_trim _⟩
    · rw [ite_eq_right h1] at hr
      exact absurd hr (Option.some_ne_none r).symm

/-! ### Correctness of algorithm (3.3) -/

/-- `deg h ≤ deg h₀`: `(h mod p)` divides `(h₀ mod p) ≠ 0`. -/
theorem LLLHyp.natDegree_h_le_h0 {p : ℕ} [Fact p.Prime] {k : ℕ} {f h h₀ : ℤ[X]}
    (H : LLLHyp p k f h) (h0 : IsH0 p f h h₀) : h.natDegree ≤ h₀.natDegree := by
  have h1 : polyMod p h₀ ≠ 0 := by
    intro h2
    obtain ⟨c, hc⟩ := h0.2.1
    apply H.polyMod_f_ne_zero
    rw [hc, polyMod_mul, h2, zero_mul]
  rw [← H.natDegree_polyMod_h]
  exact (natDegree_le_of_dvd h0.2.2 h1).trans natDegree_map_le

/-- **Correctness of algorithm (3.3)** ([LLL82, (3.3)]): for primitive `f` and `h` satisfying
(2.1)–(2.4) with `k = 1`, `alg33 p f h` is `±h₀`. If `l = n`, `h₀ = ±f` (degree). Otherwise `k` is
the least positive integer with (3.3)'s inequality, the lift `H` of `h` satisfies (2.1)–(2.4) for
`p^k` and has the same `h₀`, (2.14) holds for every `m` of the sequence (`cond214_le_bound33`), so
the first success of (3.1) returns `±h₀`; and if every `m` fails, in particular `m = n − 1`, then
`deg h₀ > n − 1`, so `h₀ = ±f`. -/
theorem alg33_spec {p : ℕ} [Fact p.Prime] {f h : List ℤ} {h₀ : ℤ[X]}
    (hf : (toPoly f).IsPrimitive) (H : LLLHyp p 1 (toPoly f) (toPoly h))
    (h0 : IsH0 p (toPoly f) (toPoly h) h₀) :
    toPoly (alg33 p f h) = h₀ ∨ toPoly (alg33 p f h) = -h₀ := by
  have hl' : (toPoly h).natDegree = deg h := (deg_eq h).symm
  have hn' : (toPoly f).natDegree = deg f := (deg_eq f).symm
  have hfin : (toPoly f).natDegree ≤ h₀.natDegree → toPoly f = h₀ ∨ toPoly f = -h₀ :=
    fun hd => eq_or_eq_neg_of_dvd_of_natDegree_le hf h0.2.1 hd
  have hlh0 := H.natDegree_h_le_h0 h0
  have hl0 : 1 ≤ deg h := hl' ▸ H.natDegree_h_pos
  have hln : deg h ≤ deg f := hl' ▸ hn' ▸ H.natDegree_h_le
  by_cases hlneq : deg h = deg f
  · rw [alg33, ite_eq_left hlneq]
    exact hfin (by omega)
  rw [alg33, ite_eq_right hlneq]
  dsimp only
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨hk1, hkB, -, -⟩ := leastK_spec hp2 hl0 (bound33 (deg f) (listNormSq f))
  generalize leastK p (deg h) (bound33 (deg f) (listNormSq f)) = k at hk1 hkB ⊢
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
  generalize (henselLift p f h (henselCofactor p f h) k).1 = Hl at hm1 hm2 hm3 hm4 ⊢
  have hcong : polyMod p (toPoly Hl) = polyMod p (toPoly h) := (hensel_map_eq_map_iff p _ _).2 hm3
  have H' : LLLHyp p k (toPoly f) (toPoly Hl) :=
    ⟨hk1, H.natDegree_pos, hm1, hm2, hcong ▸ H.irreducible, hcong ▸ H.sq_not_dvd⟩
  have h0' : IsH0 p (toPoly f) (toPoly Hl) h₀ := ⟨h0.1, h0.2.1, hcong ▸ h0.2.2⟩
  have hdegH : deg Hl = deg h := by
    rw [deg_eq, deg_eq, hm4]
  have hF1 : 1 ≤ listNormSq f := by
    rw [listNormSq_eq]
    exact one_le_polyNormSq hf.ne_zero
  obtain ⟨hseq, hlast⟩ := mSeq_spec hl0 (by omega : deg h ≤ deg f - 1)
  have h214 : ∀ m ∈ mSeq (deg f) (deg h), 2 ^ (m * deg f) * (2 * m).choose m ^ deg f *
      listNormSq f ^ (m + deg f) < (p ^ k) ^ (2 * deg Hl) := by
    intro m hm
    rw [hdegH]
    exact (cond214_le_bound33 (hseq m hm).2 hF1).trans_lt hkB
  cases hfs : (mSeq (deg f) (deg h)).findSome? (fun m => alg31 p k f Hl m) with
  | some r =>
    obtain ⟨m, hmS, hmr⟩ := List.exists_of_findSome?_eq_some hfs
    rw [Option.getD_some]
    exact ((alg31_spec H' h0' (by rw [hdegH]; exact (hseq m hmS).1) (h214 m hmS)).2 r hmr).1
  | none =>
    rw [Option.getD_none]
    have hnone := List.findSome?_eq_none_iff.1 hfs (deg f - 1) hlast
    have hiff := (alg31_spec H' h0' (by rw [hdegH]; exact (hseq _ hlast).1)
      (h214 _ hlast)).1
    rw [hnone] at hiff
    have : ¬ h₀.natDegree ≤ deg f - 1 := fun h' => by simpa using hiff.2 h'
    exact hfin (by omega)

/-! ### Correctness of algorithm (3.5): the third step -/

/-- **The invariant of the third step of (3.5)** for the input `f`, on the state
`s = (factors of f₁, f₂, modular factors)`: `f = f₁ f₂` (`f₁` the product of the factors found),
every factor found is irreducible, and the list holds exactly the monic irreducible factors of
`(f₂ mod p)` ("the complete factorizations of `f₁` in `ℤ[X]` and `(f₂ mod p)` in `𝔽ₚ[X]` are
known"). -/
structure Inv35 (p : ℕ) (f : List ℤ) (s : List (List ℤ) × List ℤ × List (List (ZMod p))) :
    Prop where
  prod : toPoly f = (s.1.map toPoly).prod * toPoly s.2.1
  irr : ∀ x ∈ s.1, Irreducible (toPoly x)
  facs : ∀ q : (ZMod p)[X], q ∈ s.2.2.map toPoly ↔
    q.Monic ∧ Irreducible q ∧ q ∣ polyMod p (toPoly s.2.1)

theorem Inv35.dvd {p : ℕ} {f : List ℤ} {s : List (List ℤ) × List ℤ × List (List (ZMod p))}
    (hs : Inv35 p f s) : toPoly s.2.1 ∣ toPoly f :=
  ⟨_, by rw [hs.prod, mul_comm]⟩

/-- If `p ∤ lc(f)`, then `p` does not divide the leading coefficient of any divisor of `f`. -/
theorem leadingCoeff_map_ne_zero_of_dvd {p : ℕ} {f g : ℤ[X]}
    (hlc : (Int.castRingHom (ZMod p)) f.leadingCoeff ≠ 0) (hg : g ∣ f) :
    (Int.castRingHom (ZMod p)) g.leadingCoeff ≠ 0 := by
  obtain ⟨c, rfl⟩ := hg
  intro h0
  apply hlc
  rw [leadingCoeff_mul, map_mul, h0, zero_mul]

/-- `p ∤ lc(f)` from `deg (f mod p) = deg f > 0`. -/
theorem leadingCoeff_map_ne_zero_of_natDegree {p : ℕ} {f : ℤ[X]} (hn : 0 < f.natDegree)
    (hdeg : (polyMod p f).natDegree = f.natDegree) :
    (Int.castRingHom (ZMod p)) f.leadingCoeff ≠ 0 := by
  intro h0
  have hne : polyMod p f ≠ 0 := by
    intro h1
    rw [h1, natDegree_zero] at hdeg
    omega
  have : (polyMod p f).coeff f.natDegree = 0 := by
    rw [polyMod, coeff_map]
    exact h0
  rw [← hdeg] at this
  exact hne (leadingCoeff_eq_zero.1 this)

section Step35

variable {p : ℕ} [Fact p.Prime]

/-- **One pass of the third step preserves the invariant**, leaves a state with `deg f₂ = 0`
unchanged, and otherwise lowers `deg f₂` (by `deg h₀ ≥ 1`). Uses: (2.1)–(2.4) hold for `f₂` and
the lift `h` of the first modular factor with `k = 1` (`(f₂ mod p)` divides the squarefree
`(f mod p)`); correctness of (3.3) (`alg33_spec`); and the deleted modular factors are exactly those
dividing `(h₀ mod p)`, since `(f₂ mod p) = (h₀ mod p)(f₂/h₀ mod p)` is squarefree. -/
theorem inv35_step {f : List ℤ} (hf : (toPoly f).IsPrimitive)
    (hlc : (Int.castRingHom (ZMod p)) (toPoly f).leadingCoeff ≠ 0)
    (hsq : Squarefree (polyMod p (toPoly f)))
    {s : List (List ℤ) × List ℤ × List (List (ZMod p))} (hs : Inv35 p f s) :
    Inv35 p f (step35 p s) ∧ (deg s.2.1 = 0 → step35 p s = s) ∧
      (0 < deg s.2.1 → deg (step35 p s).2.1 < deg s.2.1) := by
  have hNZ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨F1, f₂, facs⟩ := s
  by_cases h0 : deg f₂ = 0
  · have hst : step35 p (F1, f₂, facs) = (F1, f₂, facs) := by
      rw [step35, ite_eq_left h0]
    rw [hst]
    refine ⟨hs, fun _ => rfl, fun h => ?_⟩
    simp only at h
    omega
  suffices key : Inv35 p f (step35 p (F1, f₂, facs)) ∧
      deg (step35 p (F1, f₂, facs)).2.1 < deg f₂ from
    ⟨key.1, fun h => absurd h h0, fun _ => key.2⟩
  have hf0 := hf.ne_zero
  have hf₂dvd : toPoly f₂ ∣ toPoly f := hs.dvd
  have hf₂prim : (toPoly f₂).IsPrimitive := isPrimitive_of_dvd hf hf₂dvd
  have hlc₂ := leadingCoeff_map_ne_zero_of_dvd hlc hf₂dvd
  have hdeg₂ : (polyMod p (toPoly f₂)).natDegree = (toPoly f₂).natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ hlc₂
  have hsq₂ : Squarefree (polyMod p (toPoly f₂)) :=
    hsq.squarefree_of_dvd (Polynomial.map_dvd _ hf₂dvd)
  have hn₂ : 0 < (toPoly f₂).natDegree := by rw [← deg_eq]; omega
  cases facs with
  | nil =>
    exfalso
    obtain ⟨g, hg, hgd⟩ := exists_irreducible_of_natDegree_pos (f := polyMod p (toPoly f₂))
      (by rw [hdeg₂]; exact hn₂)
    have hg0 : g ≠ 0 := hg.ne_zero
    have hmem := (hs.facs (normalize g)).2 ⟨monic_normalize hg0,
      (associated_normalize g).irreducible hg, (normalize_associated g).dvd.trans hgd⟩
    simp at hmem
  | cons hb rest =>
    have hst : step35 p (F1, f₂, hb :: rest) =
        (alg33 p f₂ (ofZMod hb) :: F1, divExactZ f₂ (alg33 p f₂ (ofZMod hb)),
          (hb :: rest).filter fun q => !dvdMonicTest q (toZMod p (alg33 p f₂ (ofZMod hb)))) := by
      rw [step35, ite_eq_right h0]
    rw [hst]
    obtain ⟨hbm, hbi, hbd⟩ := (hs.facs (toPoly hb)).1 (List.mem_map_of_mem List.mem_cons_self)
    have hmodh : polyMod p (toPoly (ofZMod hb)) = toPoly hb := map_toPoly_ofZMod hb
    have H1 : LLLHyp p 1 (toPoly f₂) (toPoly (ofZMod hb)) := by
      refine LLLHyp.of_mod_p hn₂ (monic_toPoly_ofZMod hbm) (by rw [hmodh]; exact hbd)
        (by rw [hmodh]; exact hbi) ?_
      rw [hmodh, sq]
      intro hdd
      exact hbi.not_isUnit (hsq₂ _ hdd)
    obtain ⟨h₀, h0⟩ := H1.exists_isH0
    set r := alg33 p f₂ (ofZMod hb) with hr
    have hres := alg33_spec hf₂prim H1 h0
    rw [← hr] at hres
    have hassoc : Associated h₀ (toPoly r) := by
      rcases hres with h1 | h1
      · rw [h1]
      · rw [h1]
        exact ⟨-1, by simp⟩
    have hr_irr : Irreducible (toPoly r) := hassoc.irreducible h0.1
    have hr_dvd : toPoly r ∣ toPoly f₂ := hassoc.symm.dvd.trans h0.2.1
    have hr0 : toPoly r ≠ 0 := hr_irr.ne_zero
    have hrdeg : 0 < (toPoly r).natDegree := by
      rw [← natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc)]
      exact H1.natDegree_h0_pos h0
    set q := divExactZ f₂ r with hq
    have hqr : toPoly f₂ = toPoly q * toPoly r := divExactZ_spec hr0 hr_dvd
    have hq0 : toPoly q ≠ 0 := by
      intro h1
      rw [h1, zero_mul] at hqr
      exact hf₂prim.ne_zero hqr
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [List.map_cons, List.prod_cons]
      rw [hs.prod, hqr]
      ring
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hr_irr
      · exact hs.irr x hx
    · intro q'
      have hmodf₂ : polyMod p (toPoly f₂) = polyMod p (toPoly q) * polyMod p (toPoly r) := by
        rw [hqr, polyMod_mul]
      have htest : ∀ x ∈ hb :: rest, (!dvdMonicTest x (toZMod p r)) = true ↔
          ¬ toPoly x ∣ polyMod p (toPoly r) := by
        intro x hx
        have hxm := ((hs.facs (toPoly x)).1 (List.mem_map_of_mem hx)).1
        rw [Bool.not_eq_true', ← Bool.not_eq_true, dvdMonicTest_iff hxm, toPoly_toZMod]
      constructor
      · intro hq'
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq'
        obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
        obtain ⟨hxm, hxi, hxd⟩ := (hs.facs (toPoly x)).1 (List.mem_map_of_mem hx1)
        refine ⟨hxm, hxi, ?_⟩
        rw [hmodf₂] at hxd
        rcases hxi.prime.dvd_or_dvd hxd with h1 | h1
        · exact h1
        · exact absurd h1 ((htest x hx1).1 hx2)
      · rintro ⟨hm', hi', hd'⟩
        have hd₂ : q' ∣ polyMod p (toPoly f₂) := by
          rw [hmodf₂]
          exact dvd_mul_of_dvd_left hd' _
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hs.facs q').2 ⟨hm', hi', hd₂⟩)
        refine List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, (htest x hx).2 fun hxr => ?_⟩, rfl⟩
        apply hi'.not_isUnit
        apply hsq₂
        rw [hmodf₂]
        exact mul_dvd_mul hd' hxr
    · show deg q < deg f₂
      rw [deg_eq, deg_eq, hqr, natDegree_mul hq0 hr0]
      omega

/-- **Termination of the third step with fuel**: after `i` passes the invariant holds, and either
`deg f₂` has dropped by at least `i` or it is `0`. -/
theorem inv35_iterate {f : List ℤ} (hf : (toPoly f).IsPrimitive)
    (hlc : (Int.castRingHom (ZMod p)) (toPoly f).leadingCoeff ≠ 0)
    (hsq : Squarefree (polyMod p (toPoly f)))
    {s : List (List ℤ) × List ℤ × List (List (ZMod p))} (hs : Inv35 p f s) :
    ∀ i, Inv35 p f ((step35 p)^[i] s) ∧
      (deg ((step35 p)^[i] s).2.1 + i ≤ deg s.2.1 ∨ deg ((step35 p)^[i] s).2.1 = 0) := by
  intro i
  induction i with
  | zero => exact ⟨hs, Or.inl (by simp)⟩
  | succ i ih =>
    obtain ⟨hinv, hdeg⟩ := ih
    obtain ⟨h1, h2, h3⟩ := inv35_step hf hlc hsq hinv
    rw [Function.iterate_succ_apply']
    refine ⟨h1, ?_⟩
    by_cases hz : deg ((step35 p)^[i] s).2.1 = 0
    · right
      rw [h2 hz]
      exact hz
    · left
      have := h3 (by omega)
      omega

end Step35

/-- The second and third steps of (3.5) for a prime `p` with `deg (f mod p) = deg f` and
`(f mod p)` squarefree. -/
theorem factorSqf_core {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) (p : ℕ)
    [Fact p.Prime] (hdegp : (polyMod p (toPoly f)).natDegree = deg f)
    (hsqp : Squarefree (polyMod p (toPoly f))) :
    (∀ x ∈ ((step35 p)^[deg f] ([], f, berlekamp p (toZMod p f))).1, Irreducible (toPoly x)) ∧
      ((((step35 p)^[deg f] ([], f, berlekamp p (toZMod p f))).1.map toPoly).prod = toPoly f ∨
        (((step35 p)^[deg f] ([], f, berlekamp p (toZMod p f))).1.map toPoly).prod =
          -toPoly f) := by
  have hmodf : toPoly (toZMod p f) = polyMod p (toPoly f) := toPoly_toZMod p f
  have hn' : 0 < (toPoly f).natDegree := by rw [← deg_eq]; exact hn
  have hlc : (Int.castRingHom (ZMod p)) (toPoly f).leadingCoeff ≠ 0 :=
    leadingCoeff_map_ne_zero_of_natDegree hn' (by rw [hdegp, deg_eq])
  have hinit : Inv35 p f ([], f, berlekamp p (toZMod p f)) := by
    refine ⟨by simp, by simp, fun q => ?_⟩
    simp only
    rw [mem_berlekamp_iff (by rw [hmodf, hdegp]; exact hn) (by rw [hmodf]; exact hsqp), hmodf]
  obtain ⟨hinv, hdeg⟩ := inv35_iterate hf hlc hsqp hinit (deg f)
  generalize (step35 p)^[deg f] ([], f, berlekamp p (toZMod p f)) = S at hinv hdeg ⊢
  have hz : deg S.2.1 = 0 := by
    simp only at hdeg
    omega
  have hC : toPoly S.2.1 = C ((toPoly S.2.1).coeff 0) :=
    eq_C_of_natDegree_eq_zero (by rw [← deg_eq]; exact hz)
  have hu : IsUnit ((toPoly S.2.1).coeff 0) := by
    refine (isPrimitive_iff_isUnit_of_C_dvd.1 hf) _ ?_
    rw [← hC]
    exact hinv.dvd
  refine ⟨hinv.irr, ?_⟩
  have hprod := hinv.prod
  rw [hC] at hprod
  rcases Int.isUnit_iff.1 hu with h1 | h1
  · left
    rw [hprod, h1, C_1, mul_one]
  · right
    rw [hprod, h1, C_neg, C_1, mul_neg_one, neg_neg]

/-- **Steps 2–3 of (3.5) are correct** (for `R(f, f′) ≠ 0`): for primitive `f` of degree `n > 0`,
`factorSqf f` is a list of irreducible polynomials whose product is `±f`. The fuel `deg f` of the
third step suffices (`inv35_iterate`): at the end `deg f₂ = 0`, so `f₂ = ±1` as `f` is primitive. -/
theorem factorSqf_spec {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f)
    (hR : discrResAbs f ≠ 0) :
    (∀ x ∈ factorSqf f, Irreducible (toPoly x)) ∧
      (((factorSqf f).map toPoly).prod = toPoly f ∨
        ((factorSqf f).map toPoly).prod = -toPoly f) := by
  obtain ⟨hp, hdegp, hsqp, -⟩ := smallPrime_discrResAbs_spec hn hR
  have hpt : primeTest (smallPrime (discrResAbs f)) = true := (primeTest_iff _).2 hp
  have : Fact (smallPrime (discrResAbs f)).Prime := ⟨hp⟩
  unfold factorSqf
  rw [dite_eq_left hpt]
  rw [toPoly_toZMod] at hdegp hsqp
  exact factorSqf_core hf hn _ hdegp hsqp

/-! ### Theorem (3.6): correctness of algorithm (3.5) -/

/-- A factor in a list whose product is `±f` divides `f`. -/
theorem dvd_of_mem_prod_eq {F : List (List ℤ)} {f : ℤ[X]}
    (hprod : (F.map toPoly).prod = f ∨ (F.map toPoly).prod = -f) {x : List ℤ} (hx : x ∈ F) :
    toPoly x ∣ f := by
  have h1 : toPoly x ∣ (F.map toPoly).prod := List.dvd_prod (List.mem_map_of_mem hx)
  rcases hprod with h | h
  · rwa [h] at h1
  · rw [h] at h1
    exact (dvd_neg).1 h1

/-- An irreducible divisor of `±∏ F` (with `F` irreducible) is associated to a member of `F`. -/
theorem exists_associated_of_dvd_prod {F : List (List ℤ)} {f : ℤ[X]}
    (hirr : ∀ x ∈ F, Irreducible (toPoly x))
    (hprod : (F.map toPoly).prod = f ∨ (F.map toPoly).prod = -f) {r : ℤ[X]} (hr : Irreducible r)
    (hrf : r ∣ f) : ∃ x ∈ F, Associated r (toPoly x) := by
  have h1 : r ∣ (F.map toPoly).prod := by
    rcases hprod with h | h
    · rw [h]; exact hrf
    · rw [h]; exact (dvd_neg).2 hrf
  obtain ⟨y, hy, hry⟩ := (hr.prime.dvd_prod_iff).1 h1
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact ⟨x, hx, hr.associated_of_dvd (hirr x hx) hry⟩

/-- **Theorem (3.6), correctness** ([LLL82]): "The above algorithm factors any primitive polynomial
`f ∈ ℤ[X]` of positive degree `n` into irreducible factors in `ℤ[X]`": `factor35 f` is a list of
irreducible polynomials whose product is `±f`. For `R(f, f′) = 0`, `f₀` is factored by
`factorSqf`, and the trial divisions leave the cofactor `±1`, because each irreducible factor of
`g = gcd(f, f′)` divides `f₀` (`irreducible_dvd_of_dvd_derivative`), hence is associated to a
factor of `f₀` that no longer divides the final cofactor. -/
theorem factor35_spec {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) :
    (∀ g ∈ factor35 f, Irreducible (toPoly g)) ∧
      (((factor35 f).map toPoly).prod = toPoly f ∨
        ((factor35 f).map toPoly).prod = -toPoly f) := by
  by_cases hR : discrResAbs f = 0
  · rw [factor35, ite_eq_left hR]
    obtain ⟨hdec, hf₀prim, hdeg₀, -, hR₀, -, hgf', -⟩ := sqfDecomp_spec hf hn
    generalize (sqfDecomp f).1 = f₀ at hdec hf₀prim hdeg₀ hR₀ ⊢
    generalize (sqfDecomp f).2 = g at hdec hgf' ⊢
    obtain ⟨hirr, hprod⟩ := factorSqf_spec hf₀prim hdeg₀ hR₀
    generalize factorSqf f₀ = F at hirr hprod ⊢
    have hFdeg : ∀ q ∈ F, 0 < (toPoly q).natDegree := fun q hq =>
      natDegree_pos_of_irreducible_dvd hf₀prim (hirr q hq) (dvd_of_mem_prod_eq hprod hq)
    obtain ⟨t1, t2, t3⟩ := trialDiv_spec hFdeg g
    generalize (trialDiv F g).1 = L at t1 t2 ⊢
    generalize (trialDiv F g).2 = g' at t1 t3 ⊢
    have hf0 := hf.ne_zero
    have hg0 : toPoly g ≠ 0 := fun h0 => hf0 (by rw [hdec, h0, mul_zero])
    have hg'dvd : toPoly g' ∣ toPoly f := by
      rw [hdec, t1]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hg'0 : toPoly g' ≠ 0 := fun h0 => hf0 (by rw [hdec, t1, h0, mul_zero, mul_zero])
    have hg'unit : IsUnit (toPoly g') := by
      by_contra hnu
      obtain ⟨r, hr, hrg'⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg'0
      have hrdeg : 0 < r.natDegree := natDegree_pos_of_irreducible_dvd hf hr (hrg'.trans hg'dvd)
      have hrg : r ∣ toPoly g := hrg'.trans ⟨_, by rw [t1, mul_comm]⟩
      have hrf₀ : r ∣ toPoly f₀ := irreducible_dvd_of_dvd_derivative hf0 hdec hgf' hr hrdeg hrg
      obtain ⟨x, hx, hrx⟩ := exists_associated_of_dvd_prod hirr hprod hr hrf₀
      exact t3 hg0 x hx (hrx.symm.dvd.trans hrg')
    obtain ⟨c, hc, hcC⟩ := Polynomial.isUnit_iff.1 hg'unit
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact hirr x hx
      · exact hirr x (t2 x hx)
    · rw [List.map_append, List.prod_append, hdec, t1, ← hcC]
      rcases Int.isUnit_iff.1 hc with rfl | rfl <;> rcases hprod with h | h <;>
        simp only [h, C_1, C_neg, mul_one, mul_neg, neg_mul, neg_neg] <;> ring_nf <;> simp
  · rw [factor35, ite_eq_right hR]
    exact factorSqf_spec hf hn hR

/-- The factors of `factor35 f` divide `f`. -/
theorem factor35_dvd {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) {g : List ℤ}
    (hg : g ∈ factor35 f) : toPoly g ∣ toPoly f :=
  dvd_of_mem_prod_eq (factor35_spec hf hn).2 hg

/-- **Completeness**: every irreducible factor of `f` is associated to a factor in `factor35 f`. -/
theorem factor35_complete {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f)
    {r : ℤ[X]} (hr : Irreducible r) (hrf : r ∣ toPoly f) :
    ∃ g ∈ factor35 f, Associated r (toPoly g) :=
  exists_associated_of_dvd_prod (factor35_spec hf hn).1 (factor35_spec hf hn).2 hr hrf

/-! ### Real forms and LLL82's gcd statement -/

/-- **Proposition (2.16)**, "`h₀ = gcd(b_1, b_2, …, b_t)`": `h₀` is associated to Mathlib's gcd in
`ℤ[X]` of `b_1, …, b_t` (`0`-indexed `j < t`), i.e. they agree up to sign. -/
theorem prop_2_16_gcd {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (hm : h.natDegree ≤ m) {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hred : LLL.IsLLLReduced (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hli : LinearIndependent ℚ (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    (h214 : 2 ^ (m * f.natDegree) * (2 * m).choose m ^ f.natDegree *
      polyNormSq f ^ (m + f.natDegree) < (p ^ k) ^ (2 * h.natDegree))
    {t : ℕ}
    (ht : ∃ j : Fin (m + 1), (j : ℕ) + 1 = t ∧
      polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree))
    (hmax : ∀ j : Fin (m + 1),
      polyNormSq f ^ m * vecNormSq (b j) ^ f.natDegree < (p ^ k) ^ (2 * h.natDegree) →
        (j : ℕ) < t) :
    Associated h₀ ((Finset.univ.filter fun j : Fin (m + 1) => (j : ℕ) < t).gcd
      fun j => vecPoly (b j)) :=
  prop_2_16_gcd_of H h0 hm (fun _ hb hc => (prop_2_7 H h0 hm hb hc).1) hred hli hspan h214 ht hmax

/-- **Proposition (2.13)** with LLL82's real conditions (2.14) and (2.15). -/
theorem prop_2_13_real {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (hm : h.natDegree ≤ m) {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hred : LLL.IsLLLReduced (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hli : LinearIndependent ℚ (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    (h214 : (2 : ℝ) ^ ((m * f.natDegree : ℝ) / 2) *
      ((2 * m).choose m : ℝ) ^ ((f.natDegree : ℝ) / 2) *
      √(polyNormSq f : ℝ) ^ (m + f.natDegree) < (p : ℝ) ^ (k * h.natDegree)) :
    h₀.natDegree ≤ m ↔ √(vecNormSq (b 0) : ℝ) <
      ((p : ℝ) ^ (k * h.natDegree) / √(polyNormSq f : ℝ) ^ m) ^ (1 / (f.natDegree : ℝ)) :=
  prop_2_13_real_of H h0 hm (fun _ hb hc => (prop_2_7 H h0 hm hb hc).1) hred hli hspan h214

/-- **Proposition (2.16)** with LLL82's real conditions (2.14) and (2.17). -/
theorem prop_2_16_real {p : ℕ} [Fact p.Prime] {k m : ℕ} {f h h₀ : ℤ[X]} (H : LLLHyp p k f h)
    (h0 : IsH0 p f h h₀) (hm : h.natDegree ≤ m) {b : Fin (m + 1) → Fin (m + 1) → ℤ}
    (hred : LLL.IsLLLReduced (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hli : LinearIndependent ℚ (LLL.toK b : Fin (m + 1) → Fin (m + 1) → ℚ))
    (hspan : (Submodule.span ℤ (Set.range b) : Set (Fin (m + 1) → ℤ)) = latL p k h m)
    (h214 : (2 : ℝ) ^ ((m * f.natDegree : ℝ) / 2) *
      ((2 * m).choose m : ℝ) ^ ((f.natDegree : ℝ) / 2) *
      √(polyNormSq f : ℝ) ^ (m + f.natDegree) < (p : ℝ) ^ (k * h.natDegree))
    {t : ℕ}
    (ht : ∃ j : Fin (m + 1), (j : ℕ) + 1 = t ∧ √(vecNormSq (b j) : ℝ) <
      ((p : ℝ) ^ (k * h.natDegree) / √(polyNormSq f : ℝ) ^ m) ^ (1 / (f.natDegree : ℝ)))
    (hmax : ∀ j : Fin (m + 1), √(vecNormSq (b j) : ℝ) <
      ((p : ℝ) ^ (k * h.natDegree) / √(polyNormSq f : ℝ) ^ m) ^ (1 / (f.natDegree : ℝ)) →
        (j : ℕ) < t) :
    h₀.natDegree = m + 1 - t ∧
      Associated h₀ ((Finset.univ.filter fun j : Fin (m + 1) => (j : ℕ) < t).gcd
        fun j => vecPoly (b j)) ∧
      ∀ j : Fin (m + 1), (j : ℕ) < t → √(vecNormSq (b j) : ℝ) <
        ((p : ℝ) ^ (k * h.natDegree) / √(polyNormSq f : ℝ) ^ m) ^ (1 / (f.natDegree : ℝ)) :=
  prop_2_16_real_of H h0 hm (fun _ hb hc => (prop_2_7 H h0 hm hb hc).1) hred hli hspan h214 ht
    hmax

/-- **The `k` of (3.3) with LLL82's real inequality**: for `p ≥ 2`, `l ≥ 1`, `n ≥ 1`,
`k = leastK p l (bound33 n F)` is the least positive integer with
`p^{kl} > 2^{(n−1)n/2} C(2(n−1), n−1)^{n/2} |f|^{2n−1}` (`F = |f|²`). -/
theorem leastK_real_spec {p l n : ℕ} (hp : 2 ≤ p) (hl : 1 ≤ l) (hn : 1 ≤ n) (F : ℕ) :
    1 ≤ leastK p l (bound33 n F) ∧
      (2 : ℝ) ^ (((n - 1 : ℕ) * n : ℝ) / 2) * ((2 * (n - 1)).choose (n - 1) : ℝ) ^ ((n : ℝ) / 2) *
        √(F : ℝ) ^ (2 * n - 1) < (p : ℝ) ^ (leastK p l (bound33 n F) * l) ∧
      ∀ k', 1 ≤ k' → k' < leastK p l (bound33 n F) →
        ¬ (2 : ℝ) ^ (((n - 1 : ℕ) * n : ℝ) / 2) *
          ((2 * (n - 1)).choose (n - 1) : ℝ) ^ ((n : ℝ) / 2) * √(F : ℝ) ^ (2 * n - 1) <
            (p : ℝ) ^ (k' * l) := by
  obtain ⟨h1, h2, h3, -⟩ := leastK_spec hp hl (bound33 n F)
  refine ⟨h1, (cond_3_3_iff hn F).2 h2, fun k' hk1 hk2 hk => h3 k' hk1 hk2 ?_⟩
  exact (cond_3_3_iff hn F).1 hk

end ShortestVectorLIP.Factoring
