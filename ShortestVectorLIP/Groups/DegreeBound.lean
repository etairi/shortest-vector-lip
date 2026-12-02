import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.NoncommRing
import ShortestVectorLIP.Cited.Structural
import ShortestVectorLIP.Groups.AlternatingAut
import ShortestVectorLIP.Groups.CyclotomicBounds
import ShortestVectorLIP.Groups.IntegralGroups

/-!
# The degree bound of Lemma 10

This module proves the counting in the proof of Lemma 10 (*A faithful permutation action of small
degree*, §4) of the paper *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors*. The proof states (third to fifth paragraphs):

> To bound its degree, put `m = ⌊d/2⌋` and write `v₂` for the 2-adic valuation. The order formula
> for `GL_d(3)` gives `∑_{i∈I_A} v₂(t_i!/2) ≤ v₂(|GL_d(3)|) = d + 2m + v₂(m!) ≤ 5d/2`. Here
> `v₂(3^j − 1) = 1` for odd `j` and `2 + v₂(j)` for even `j`. Since `v₂(t!/2) ≥ ⌊t/2⌋ − 1`,
> `∑_{i∈I_A} t_i = O(d)`. Let `E` be the preimage of `S_B` in `G`. [...] Robinson's bound for the
> Fitting subgroup `F(E)`, the largest nilpotent normal subgroup of `E`, gives
> `[E : F(E)] ≤ 60^{d−1}` [Rob24, Thm. 1.2(i), the bound on `α`]. Since `F(E)` is solvable and
> normal in `E`, and `E/R ≃ S_B` has no nontrivial solvable normal subgroup, `F(E) ≤ R`. Hence
> `|S_B| = [E : R] ≤ 60^{d−1} ≤ 240^d`. [...] Finally `|I_B| ≤ log₂ |S_B|` and `|Ω| = O(d)`,
> `[G : J] ≤ 3^{3d} 2^{3d} |S_B|² = 2^{O(d)}`.

Here `v₂` is `multiplicity 2` (the current Mathlib API on `ℕ`); the main valuation statements also
have `padicValNat 2` forms. The explicit constants are:

* `2 ∑_{i∈I_A} (⌊t_i/2⌋ − 1) ≤ 5d`; hence `∑ t_i ≤ 5d + 3|I_A|` (so `≤ 5d + 4|I_A|`), and
  `4 ∑ t_i ≤ 35 d`, so `∑ t_i ≤ 9 d`, when every `t_i ≥ 7`;
* `|S_B| ≤ 60^{d−1} ≤ 240^d` (assuming `RobinsonBound`);
* `|I_B| ≤ log₂ |S_B| ≤ 8 d`, `|Ω| = ∑_{i∈I_A} t_i + |I_B| ≤ 17 d`, and
  `3^{3d} 2^{3d} |S_B|² ≤ 2^{24 d}` (as `3³ · 2³ · 240² = 12441600 ≤ 2^{24}`).

## Part 1: the alternating factors

* `multiplicity_two_three_pow_sub_one_of_odd`, `multiplicity_two_three_pow_sub_one_of_even`:
  `v₂(3^j − 1) = 1` for odd `j` (as `3^j ≡ 3 mod 4`) and `v₂(3^j − 1) = 2 + v₂(j)` for even
  `j ≠ 0` (lifting the exponent, Mathlib's `Nat.multiplicity_pow_two_sub_one`).
* `multiplicity_two_natCard_GL_zmod_three`: `v₂(|GL_d(𝔽₃)|) = d + 2m + v₂(m!)`, from
  `|GL_d(𝔽₃)| = ∏_{i<d} (3^d − 3^i)` (`Matrix.card_GL_field`);
  `two_mul_multiplicity_two_natCard_GL_zmod_three_le`: this is at most `5d/2`, since
  `v₂(m!) ≤ m` (Legendre, `Nat.Prime.sub_one_mul_multiplicity_factorial`) and `2m ≤ d`.
* `natCard_dvd_natCard_GL_zmod_three`: a finite `G ≤ GL_d(ℤ)` acts faithfully on `M/3M`
  (Lemma 8, `injective_map_zmod_three`), so `|G|` divides `|GL_d(𝔽₃)|`.
* `two_mul_sum_div_two_sub_one_le`: if `∏_{i∈I_A} t_i!/2` divides `|G|`, then
  `2 ∑_{i∈I_A} (⌊t_i/2⌋ − 1) ≤ 5d`, by `⌊t/2⌋ − 1 ≤ v₂(t!/2)`
  (`div_two_sub_one_le_multiplicity_factorial_div_two`); general form
  `two_mul_sum_div_two_sub_one_le_of_prod_dvd`. The same conclusion holds when
  `∏_{i∈I_A} Alt(t_i)` embeds into `G` (`two_mul_sum_div_two_sub_one_le_of_injective`) or into a
  section `X/N` of `G` (`two_mul_sum_div_two_sub_one_le_of_section`), with no condition on the
  `t_i`; in Lemma 10 the `S_i ≅ Alt(t_i)`, `i ∈ I_A`, are distinct simple direct factors of the
  socle of `G/R`, a section of `G`. Divisibility forms (for `t_i ≥ 2`):
  `prod_factorial_div_two_dvd_natCard_of_injective` and
  `prod_factorial_div_two_dvd_natCard_of_section`.
* Consequences: `sum_le_five_mul_add_three_mul_card`, `sum_le_five_mul_add_four_mul_card`,
  `four_mul_sum_le_thirty_five_mul`, `sum_le_nine_mul`.

## Part 2: Robinson's bound (hypothesis `RobinsonBound`) and `F(E) ≤ R`

* `le_ker_of_isNilpotent_of_noAbelianNormal`: if `f : E → S` is onto and every abelian normal
  subgroup of `S` is trivial, then every nilpotent normal subgroup of `E` lies in `ker f`. The
  image of such a subgroup is nilpotent and normal in `S`, and if it were nontrivial, its centre
  would be nontrivial (`Group.IsNilpotent.center_ne_bot`) and would give a nontrivial abelian
  normal subgroup of `S`. In Lemma 10, `f` is the quotient map `E → E/R ≅ S_B` and the nilpotent
  normal subgroup is `F(E)`, so this is the step `F(E) ≤ R`. The paper uses that `S_B` has no
  nontrivial solvable normal subgroup; for the nilpotent `F(E)` the abelian case suffices, and it
  is what `Algorithm/Lemma10F.lean` derives from the product structure of `S_B`
  (`Lemma10.eq_bot_of_normal_of_isSimpleProductMod`).
* `natCard_le_sixty_pow_of_surjective_of_robinsonBound`: for a finite `E ≤ GL_d(ℤ)` with no
  alternating composition factor of degree greater than six and such an `f : E → S_B`,
  `|S_B| ≤ [E : N] ≤ 60^{d−1}`, with `N` the nilpotent normal subgroup of `RobinsonBound.of_int`.
* `natCard_le_two_hundred_forty_pow_of_surjective_of_robinsonBound`,
  `natCard_quotient_le_two_hundred_forty_pow_of_robinsonBound`: `|S_B| ≤ 240^d`, the bound the
  paper states and the rest of the proof uses.

These statements include `d = 0` (then `GL_0(ℤ)` is trivial), although `RobinsonBound` is stated
for `n ≥ 1`.

## Part 3: the number of factors, `|Ω|` and the index

* `two_pow_card_le_natCard_pi`, `card_le_log_two_natCard_of_injective`: `|I_B| ≤ log₂ |S_B|`
  when a product of `|I_B|` nontrivial finite groups embeds into `S_B` (each factor has order at
  least `2`; the sharper fact that a nonabelian simple group has order at least `60` is not
  needed).
* `le_eight_mul_of_two_pow_le`, `log_two_le_eight_mul_of_le`, `card_le_eight_mul_of_robinsonBound`:
  `|I_B| ≤ 8 d`.
* `sum_add_le_seventeen_mul`: `|Ω| ≤ 17 d`; `three_pow_mul_two_pow_mul_sq_le`:
  `3^{3d} 2^{3d} |S_B|² ≤ 2^{24 d}`; both under `RobinsonBound`:
  `degree_le_and_index_le_of_robinsonBound`.

## Findings

No gap was found in this part of the paper's argument. The valuation formula
`v₂(|GL_d(𝔽₃)|) = d + 2m + v₂(m!)` and the bound `5d/2` hold exactly as stated. The inequality
`∑_{i∈I_A} v₂(t_i!/2) ≤ v₂(|GL_d(3)|)` uses that `∏_{i∈I_A} |S_i|` divides `|G|` (the `S_i` are
distinct direct factors of the socle of `G/R`); here that divisibility is a hypothesis, or follows
from an embedding of `∏ Alt(t_i)` into `G` or into a section of `G`.

An earlier version of Lemma 10 bounded `|S_B|` through an abelian normal subgroup `A ◁ E` of index
at most `60^{d−1}` ([Rob24, Cor. 1.7], whose proof in [Rob24] is incomplete; see `RobinsonBound`)
and the cyclotomic estimate `|A| ≤ 4^d`. With the Fitting subgroup the estimate on `A` is not
needed. The paper keeps the weaker bound `240^d`, so the constants downstream (`2^{24 d}`) are
unchanged.
-/

namespace ShortestVectorLIP

open scoped Nat

/-! ## Part 1: the 2-adic valuation of `|GL_d(𝔽₃)|` -/

section TwoAdic

/-- The 2-adic valuation of a product of nonzero natural numbers is the sum of the valuations. -/
private theorem degreeBound_multiplicity_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    multiplicity 2 (∏ i ∈ s, f i) = ∑ i ∈ s, multiplicity 2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Nat.multiplicity_mul (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs),
      ih hs]

/-- `v₂(3^j − 1) = 1` for odd `j`. -/
theorem multiplicity_two_three_pow_sub_one_of_odd {j : ℕ} (hj : Odd j) :
    multiplicity 2 (3 ^ j - 1) = 1 := by
  obtain ⟨i, rfl⟩ := hj
  have hmod : 3 ^ (2 * i + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hpos : 1 ≤ 3 ^ (2 * i + 1) := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ (2 * i + 1) = x at hmod hpos ⊢
  apply multiplicity_eq_of_dvd_of_not_dvd
  · rw [pow_one]
    omega
  · norm_num
    omega

/-- `v₂(3^j − 1) = 2 + v₂(j)` for even `j ≠ 0` (lifting the exponent,
`Nat.multiplicity_pow_two_sub_one`). -/
theorem multiplicity_two_three_pow_sub_one_of_even {j : ℕ} (hj : Even j) (hj0 : j ≠ 0) :
    multiplicity 2 (3 ^ j - 1) = 2 + multiplicity 2 j := by
  have h := Nat.multiplicity_pow_two_sub_one (x := 3) (by norm_num) (by norm_num) hj0 hj
  have h4 : multiplicity 2 (3 + 1) = 2 := by
    rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num, Nat.multiplicity_prime_pow]
  have h2 : multiplicity 2 (3 - 1) = 1 := by
    rw [show (3 - 1 : ℕ) = 2 ^ 1 by norm_num, Nat.multiplicity_prime_pow]
  omega

/-- `∑_{j=1}^{d} v₂(3^j − 1) = d + 2⌊d/2⌋ + v₂(⌊d/2⌋!)`. -/
theorem sum_multiplicity_two_three_pow_sub_one (d : ℕ) :
    ∑ j ∈ Finset.range d, multiplicity 2 (3 ^ (j + 1) - 1) =
      d + 2 * (d / 2) + multiplicity 2 (d / 2)! := by
  suffices H : ∀ m : ℕ,
      ∑ j ∈ Finset.range (2 * m), multiplicity 2 (3 ^ (j + 1) - 1) =
        4 * m + multiplicity 2 m ! ∧
      ∑ j ∈ Finset.range (2 * m + 1), multiplicity 2 (3 ^ (j + 1) - 1) =
        4 * m + 1 + multiplicity 2 m ! by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' d
    · rw [(H m).1, show 2 * m / 2 = m by omega]
      ring
    · rw [(H m).2, show (2 * m + 1) / 2 = m by omega]
      ring
  intro m
  induction m with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [Finset.sum_range_one, Nat.factorial_zero, multiplicity_one_right]
    exact multiplicity_two_three_pow_sub_one_of_odd (by decide)
  | succ m ih =>
    have hodd : ∀ n : ℕ, multiplicity 2 (3 ^ (2 * n + 1) - 1) = 1 := fun n =>
      multiplicity_two_three_pow_sub_one_of_odd ⟨n, rfl⟩
    have heven : multiplicity 2 (3 ^ (2 * m + 1 + 1) - 1) = 3 + multiplicity 2 (m + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
        multiplicity_two_three_pow_sub_one_of_even (even_two_mul _) (by omega),
        Nat.multiplicity_mul (by norm_num) (by omega),
        Nat.Prime.multiplicity_self]
      ring
    have hfac : multiplicity 2 (m + 1)! = multiplicity 2 (m + 1) + multiplicity 2 m ! := by
      rw [Nat.factorial_succ, Nat.multiplicity_mul (by omega) (Nat.factorial_ne_zero m)]
    have h1 : ∑ j ∈ Finset.range (2 * (m + 1)), multiplicity 2 (3 ^ (j + 1) - 1) =
        4 * (m + 1) + multiplicity 2 (m + 1)! := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, ih.2, heven, hfac]
      ring
    refine ⟨h1, ?_⟩
    rw [Finset.sum_range_succ, h1, hodd]
    ring

/-- The order formula `|GL_d(𝔽₃)| = ∏_{i<d} (3^d − 3^i)` (Mathlib's `Matrix.card_GL_field`). -/
theorem natCard_GL_zmod_three (d : ℕ) :
    Nat.card (GL (Fin d) (ZMod 3)) = ∏ i : Fin d, (3 ^ d - 3 ^ (i : ℕ)) := by
  rw [Matrix.card_GL_field, ZMod.card]

/-- **Lemma 10, the order formula.** With `m = ⌊d/2⌋`,
`v₂(|GL_d(𝔽₃)|) = d + 2m + v₂(m!)`. -/
theorem multiplicity_two_natCard_GL_zmod_three (d : ℕ) :
    multiplicity 2 (Nat.card (GL (Fin d) (ZMod 3))) =
      d + 2 * (d / 2) + multiplicity 2 (d / 2)! := by
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin d)), 3 ^ d - 3 ^ (i : ℕ) ≠ 0 := by
    intro i _
    have : 3 ^ (i : ℕ) < 3 ^ d := Nat.pow_lt_pow_right (by norm_num) i.2
    omega
  rw [natCard_GL_zmod_three, degreeBound_multiplicity_prod _ _ hne,
    ← sum_multiplicity_two_three_pow_sub_one d,
    Fin.sum_univ_eq_sum_range (fun i => multiplicity 2 (3 ^ d - 3 ^ i)) d,
    ← Finset.sum_range_reflect (fun j => multiplicity 2 (3 ^ (j + 1) - 1)) d]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [show d - 1 - i + 1 = d - i by omega]
  have hsplit : 3 ^ d - 3 ^ i = 3 ^ i * (3 ^ (d - i) - 1) := by
    rw [mul_tsub, mul_one, ← pow_add, Nat.add_sub_cancel' hi.le]
  have hpos : 3 ^ (d - i) - 1 ≠ 0 := by
    have : 1 < 3 ^ (d - i) := Nat.one_lt_pow (by omega) (by norm_num)
    omega
  rw [hsplit, Nat.multiplicity_mul (pow_ne_zero _ (by norm_num)) hpos,
    multiplicity_prime_prime_pow _ (by norm_num : (2 : ℕ) ≠ 3), zero_add]

/-- **Lemma 10.** `v₂(|GL_d(𝔽₃)|) ≤ 5d/2`, i.e. `2 v₂(|GL_d(𝔽₃)|) ≤ 5d`. -/
theorem two_mul_multiplicity_two_natCard_GL_zmod_three_le (d : ℕ) :
    2 * multiplicity 2 (Nat.card (GL (Fin d) (ZMod 3))) ≤ 5 * d := by
  rw [multiplicity_two_natCard_GL_zmod_three]
  have h := Nat.Prime.sub_one_mul_multiplicity_factorial (n := d / 2) Nat.prime_two
  have hle : multiplicity 2 (d / 2)! ≤ d / 2 := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, one_mul] at h
    rw [h]
    exact Nat.sub_le _ _
  omega

/-- `v₂(3^j − 1) = 1` for odd `j`, with `v₂ = padicValNat 2`. -/
theorem padicValNat_two_three_pow_sub_one_of_odd {j : ℕ} (hj : Odd j) :
    padicValNat 2 (3 ^ j - 1) = 1 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_two_three_pow_sub_one_of_odd hj

/-- `v₂(3^j − 1) = 2 + v₂(j)` for even `j ≠ 0`, with `v₂ = padicValNat 2`. -/
theorem padicValNat_two_three_pow_sub_one_of_even {j : ℕ} (hj : Even j) (hj0 : j ≠ 0) :
    padicValNat 2 (3 ^ j - 1) = 2 + padicValNat 2 j := by
  simp only [Nat.padicValNat_def]
  exact multiplicity_two_three_pow_sub_one_of_even hj hj0

/-- **Lemma 10, the order formula**, with `v₂ = padicValNat 2`:
`v₂(|GL_d(𝔽₃)|) = d + 2m + v₂(m!)` for `m = ⌊d/2⌋`. -/
theorem padicValNat_two_natCard_GL_zmod_three (d : ℕ) :
    padicValNat 2 (Nat.card (GL (Fin d) (ZMod 3))) =
      d + 2 * (d / 2) + padicValNat 2 (d / 2)! := by
  simp only [Nat.padicValNat_def]
  exact multiplicity_two_natCard_GL_zmod_three d

/-- **Lemma 10**, with `v₂ = padicValNat 2`: `2 v₂(|GL_d(𝔽₃)|) ≤ 5d`. -/
theorem two_mul_padicValNat_two_natCard_GL_zmod_three_le (d : ℕ) :
    2 * padicValNat 2 (Nat.card (GL (Fin d) (ZMod 3))) ≤ 5 * d := by
  rw [Nat.padicValNat_def]
  exact two_mul_multiplicity_two_natCard_GL_zmod_three_le d

end TwoAdic

/-! ## Part 1: alternating factors -/

section Alternating

/-- **Lemma 8 consequence.** Reduction modulo `3` embeds a finite subgroup of `GL_d(ℤ)` into
`GL_d(𝔽₃)` (`injective_map_zmod_three`), so `|G|` divides `|GL_d(𝔽₃)|`. -/
theorem natCard_dvd_natCard_GL_zmod_three {d : ℕ} (G : Subgroup (GL (Fin d) ℤ)) [Finite G] :
    Nat.card G ∣ Nat.card (GL (Fin d) (ZMod 3)) := by
  refine Subgroup.card_dvd_of_injective
    ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3))).comp G.subtype) ?_
  intro a b hab
  refine injective_map_zmod_three G ?_
  ext i j
  have := congrArg (fun g : GL (Fin d) (ZMod 3) => (g : Matrix (Fin d) (Fin d) (ZMod 3)) i j) hab
  simpa [Matrix.GeneralLinearGroup.map_apply] using this

/-- **Lemma 10, degree bound, general form.** Let `G ≤ GL_d(ℤ)` be finite and let `n_i`
(`i ∈ I_A`) be numbers whose product divides `|G|`, with `⌊t_i/2⌋ − 1 ≤ v₂(n_i)`. Then
`2 ∑_{i ∈ I_A} (⌊t_i/2⌋ − 1) ≤ 5d`:
`∑ (⌊t_i/2⌋ − 1) ≤ ∑ v₂(n_i) = v₂(∏ n_i) ≤ v₂(|GL_d(𝔽₃)|) ≤ 5d/2`. -/
theorem two_mul_sum_div_two_sub_one_le_of_prod_dvd {d : ℕ} (G : Subgroup (GL (Fin d) ℤ))
    [Finite G] {ι : Type*} (IA : Finset ι) (t n : ι → ℕ)
    (hn : ∀ i ∈ IA, t i / 2 - 1 ≤ multiplicity 2 (n i)) (hdvd : (∏ i ∈ IA, n i) ∣ Nat.card G) :
    2 * ∑ i ∈ IA, (t i / 2 - 1) ≤ 5 * d := by
  have hG : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hP : (∏ i ∈ IA, n i) ≠ 0 := by
    intro h
    rw [h] at hdvd
    exact hG (Nat.eq_zero_of_zero_dvd hdvd)
  have hfac : ∀ i ∈ IA, n i ≠ 0 := Finset.prod_ne_zero_iff.mp hP
  have hGL : (∏ i ∈ IA, n i) ∣ Nat.card (GL (Fin d) (ZMod 3)) :=
    hdvd.trans (natCard_dvd_natCard_GL_zmod_three G)
  have hGL0 : Nat.card (GL (Fin d) (ZMod 3)) ≠ 0 := Nat.card_pos.ne'
  have hv : multiplicity 2 (∏ i ∈ IA, n i) ≤ multiplicity 2 (Nat.card (GL (Fin d) (ZMod 3))) :=
    (multiplicity_dvd_iff_le hGL0).mp ((pow_multiplicity_dvd 2 _).trans hGL)
  rw [degreeBound_multiplicity_prod IA _ hfac] at hv
  have hsum : ∑ i ∈ IA, (t i / 2 - 1) ≤ ∑ i ∈ IA, multiplicity 2 (n i) := Finset.sum_le_sum hn
  have := two_mul_multiplicity_two_natCard_GL_zmod_three_le d
  omega

/-- **Lemma 10, degree bound for the alternating factors.** If the order of a finite subgroup
`G ≤ GL_d(ℤ)` is divisible by `∏_{i ∈ I_A} t_i!/2`, then `∑_{i ∈ I_A} (⌊t_i/2⌋ − 1) ≤ 5d/2`:
`∑ (⌊t_i/2⌋ − 1) ≤ ∑ v₂(t_i!/2) = v₂(∏ t_i!/2) ≤ v₂(|GL_d(𝔽₃)|) ≤ 5d/2`. -/
theorem two_mul_sum_div_two_sub_one_le {d : ℕ} (G : Subgroup (GL (Fin d) ℤ)) [Finite G]
    {ι : Type*} (IA : Finset ι) (t : ι → ℕ) (hdvd : (∏ i ∈ IA, (t i)! / 2) ∣ Nat.card G) :
    2 * ∑ i ∈ IA, (t i / 2 - 1) ≤ 5 * d :=
  two_mul_sum_div_two_sub_one_le_of_prod_dvd G IA t (fun i => (t i)! / 2)
    (fun i _ => div_two_sub_one_le_multiplicity_factorial_div_two (t i)) hdvd

/-- The floor form of `two_mul_sum_div_two_sub_one_le`: `∑_{i ∈ I_A} (⌊t_i/2⌋ − 1) ≤ ⌊5d/2⌋`. -/
theorem sum_div_two_sub_one_le {d : ℕ} (G : Subgroup (GL (Fin d) ℤ)) [Finite G]
    {ι : Type*} (IA : Finset ι) (t : ι → ℕ) (hdvd : (∏ i ∈ IA, (t i)! / 2) ∣ Nat.card G) :
    ∑ i ∈ IA, (t i / 2 - 1) ≤ 5 * d / 2 := by
  have := two_mul_sum_div_two_sub_one_le G IA t hdvd
  omega

/-- Arithmetic: `2 ∑ (⌊t_i/2⌋ − 1) ≤ 5d` implies `∑ t_i ≤ 5d + 3|I_A|`, since
`t ≤ 2(⌊t/2⌋ − 1) + 3` for every `t`. -/
theorem sum_le_five_mul_add_three_mul_card_of_two_mul_sum_le {d : ℕ} {ι : Type*}
    (IA : Finset ι) (t : ι → ℕ) (h : 2 * ∑ i ∈ IA, (t i / 2 - 1) ≤ 5 * d) :
    ∑ i ∈ IA, t i ≤ 5 * d + 3 * IA.card := by
  have hpt : ∑ i ∈ IA, t i ≤ ∑ i ∈ IA, (2 * (t i / 2 - 1) + 3) :=
    Finset.sum_le_sum fun i _ => by omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hpt
  omega

/-- Arithmetic: if every `t_i ≥ 7`, then `2t_i ≤ 7(⌊t_i/2⌋ − 1)`, so
`2 ∑ (⌊t_i/2⌋ − 1) ≤ 5d` implies `4 ∑ t_i ≤ 35 d`. -/
theorem four_mul_sum_le_of_two_mul_sum_le {d : ℕ} {ι : Type*} (IA : Finset ι) (t : ι → ℕ)
    (ht : ∀ i ∈ IA, 7 ≤ t i) (h : 2 * ∑ i ∈ IA, (t i / 2 - 1) ≤ 5 * d) :
    4 * ∑ i ∈ IA, t i ≤ 35 * d := by
  have hpt : ∑ i ∈ IA, 2 * t i ≤ ∑ i ∈ IA, 7 * (t i / 2 - 1) :=
    Finset.sum_le_sum fun i hi => by have := ht i hi; omega
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hpt
  omega

/-- **Lemma 10.** Under the hypothesis of `two_mul_sum_div_two_sub_one_le`,
`∑_{i ∈ I_A} t_i ≤ 5d + 3|I_A|`. -/
theorem sum_le_five_mul_add_three_mul_card {d : ℕ} (G : Subgroup (GL (Fin d) ℤ)) [Finite G]
    {ι : Type*} (IA : Finset ι) (t : ι → ℕ) (hdvd : (∏ i ∈ IA, (t i)! / 2) ∣ Nat.card G) :
    ∑ i ∈ IA, t i ≤ 5 * d + 3 * IA.card :=
  sum_le_five_mul_add_three_mul_card_of_two_mul_sum_le IA t
    (two_mul_sum_div_two_sub_one_le G IA t hdvd)

/-- **Lemma 10.** Under the hypothesis of `two_mul_sum_div_two_sub_one_le`,
`∑_{i ∈ I_A} t_i ≤ 5d + 4|I_A|`. -/
theorem sum_le_five_mul_add_four_mul_card {d : ℕ} (G : Subgroup (GL (Fin d) ℤ)) [Finite G]
    {ι : Type*} (IA : Finset ι) (t : ι → ℕ) (hdvd : (∏ i ∈ IA, (t i)! / 2) ∣ Nat.card G) :
    ∑ i ∈ IA, t i ≤ 5 * d + 4 * IA.card := by
  have := sum_le_five_mul_add_three_mul_card G IA t hdvd
  omega

/-- **Lemma 10.** If moreover every `t_i ≥ 7`, then `4 ∑_{i ∈ I_A} t_i ≤ 35 d`. -/
theorem four_mul_sum_le_thirty_five_mul {d : ℕ} (G : Subgroup (GL (Fin d) ℤ)) [Finite G]
    {ι : Type*} (IA : Finset ι) (t : ι → ℕ) (ht : ∀ i ∈ IA, 7 ≤ t i)
    (hdvd : (∏ i ∈ IA, (t i)! / 2) ∣ Nat.card G) :
    4 * ∑ i ∈ IA, t i ≤ 35 * d :=
  four_mul_sum_le_of_two_mul_sum_le IA t ht (two_mul_sum_div_two_sub_one_le G IA t hdvd)

/-- **Lemma 10.** If moreover every `t_i ≥ 7`, then `∑_{i ∈ I_A} t_i ≤ 9 d`. -/
theorem sum_le_nine_mul {d : ℕ} (G : Subgroup (GL (Fin d) ℤ)) [Finite G]
    {ι : Type*} (IA : Finset ι) (t : ι → ℕ) (ht : ∀ i ∈ IA, 7 ≤ t i)
    (hdvd : (∏ i ∈ IA, (t i)! / 2) ∣ Nat.card G) :
    ∑ i ∈ IA, t i ≤ 9 * d := by
  have := four_mul_sum_le_thirty_five_mul G IA t ht hdvd
  omega

/-- `|∏_{i ∈ I_A} Alt(t_i)| = ∏_{i ∈ I_A} t_i!/2` when every `t_i ≥ 2`. -/
theorem natCard_pi_alternatingGroup {ι : Type*} (IA : Finset ι) (t : ι → ℕ)
    (ht : ∀ i ∈ IA, 2 ≤ t i) :
    Nat.card ((i : IA) → alternatingGroup (Fin (t i))) = ∏ i ∈ IA, (t i)! / 2 := by
  rw [Nat.card_pi, ← Finset.prod_coe_sort IA (fun i => (t i)! / 2)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : Nontrivial (Fin (t i)) := Fin.nontrivial_iff_two_le.mpr (ht i i.2)
  rw [nat_card_alternatingGroup, Nat.card_fin]

/-- If `∏_{i ∈ I_A} Alt(t_i)` (all `t_i ≥ 2`) embeds into a finite group `H`, then
`∏ t_i!/2` divides `|H|`. -/
theorem prod_factorial_div_two_dvd_natCard_of_injective {H : Type*} [Group H] [Finite H]
    {ι : Type*} (IA : Finset ι) (t : ι → ℕ) (ht : ∀ i ∈ IA, 2 ≤ t i)
    (f : ((i : IA) → alternatingGroup (Fin (t i))) →* H) (hf : Function.Injective f) :
    (∏ i ∈ IA, (t i)! / 2) ∣ Nat.card H := by
  rw [← natCard_pi_alternatingGroup IA t ht]
  exact Subgroup.card_dvd_of_injective f hf

/-- If `∏_{i ∈ I_A} Alt(t_i)` (all `t_i ≥ 2`) embeds into a section `X/N` of a finite group `H`
(as the factors `S_i`, `i ∈ I_A`, of the socle of `G/R` in Lemma 10), then `∏ t_i!/2` divides
`|H|`. -/
theorem prod_factorial_div_two_dvd_natCard_of_section {H : Type*} [Group H] [Finite H]
    (X : Subgroup H) (N : Subgroup X) [N.Normal] {ι : Type*} (IA : Finset ι) (t : ι → ℕ)
    (ht : ∀ i ∈ IA, 2 ≤ t i) (f : ((i : IA) → alternatingGroup (Fin (t i))) →* X ⧸ N)
    (hf : Function.Injective f) : (∏ i ∈ IA, (t i)! / 2) ∣ Nat.card H :=
  (prod_factorial_div_two_dvd_natCard_of_injective IA t ht f hf).trans
    ((Subgroup.card_quotient_dvd_card N).trans (Subgroup.card_subgroup_dvd_card X))

/-- `⌊t/2⌋ − 1 ≤ v₂(|Alt(t)|)` for every `t` (for `t ≥ 2`, `|Alt(t)| = t!/2`; for `t < 2` the
left side is `0`). -/
theorem div_two_sub_one_le_multiplicity_natCard_alternatingGroup (t : ℕ) :
    t / 2 - 1 ≤ multiplicity 2 (Nat.card (alternatingGroup (Fin t))) := by
  rcases Nat.lt_or_ge t 2 with ht | ht
  · have : t / 2 = 0 := Nat.div_eq_of_lt ht
    omega
  · have : Nontrivial (Fin t) := Fin.nontrivial_iff_two_le.mpr ht
    rw [nat_card_alternatingGroup, Nat.card_fin]
    exact div_two_sub_one_le_multiplicity_factorial_div_two t

/-- **Lemma 10, degree bound, subgroup form.** If a finite subgroup `G ≤ GL_d(ℤ)` contains a
subgroup isomorphic to `∏_{i ∈ I_A} Alt(t_i)`, then `2 ∑_{i ∈ I_A} (⌊t_i/2⌋ − 1) ≤ 5d`. -/
theorem two_mul_sum_div_two_sub_one_le_of_injective {d : ℕ} (G : Subgroup (GL (Fin d) ℤ))
    [Finite G] {ι : Type*} (IA : Finset ι) (t : ι → ℕ)
    (f : ((i : IA) → alternatingGroup (Fin (t i))) →* G) (hf : Function.Injective f) :
    2 * ∑ i ∈ IA, (t i / 2 - 1) ≤ 5 * d := by
  refine two_mul_sum_div_two_sub_one_le_of_prod_dvd G IA t
    (fun i => Nat.card (alternatingGroup (Fin (t i))))
    (fun i _ => div_two_sub_one_le_multiplicity_natCard_alternatingGroup (t i)) ?_
  rw [← Finset.prod_coe_sort IA (fun i => Nat.card (alternatingGroup (Fin (t i)))), ← Nat.card_pi]
  exact Subgroup.card_dvd_of_injective f hf

/-- **Lemma 10, degree bound, section form.** If `∏_{i ∈ I_A} Alt(t_i)` embeds into a section
`X/N` of a finite subgroup `G ≤ GL_d(ℤ)` (in Lemma 10: the factors `S_i ≅ Alt(t_i)`, `i ∈ I_A`, of
the socle of `G/R`), then `2 ∑_{i ∈ I_A} (⌊t_i/2⌋ − 1) ≤ 5d`. -/
theorem two_mul_sum_div_two_sub_one_le_of_section {d : ℕ} (G : Subgroup (GL (Fin d) ℤ))
    [Finite G] (X : Subgroup G) (N : Subgroup X) [N.Normal] {ι : Type*} (IA : Finset ι)
    (t : ι → ℕ) (f : ((i : IA) → alternatingGroup (Fin (t i))) →* X ⧸ N)
    (hf : Function.Injective f) :
    2 * ∑ i ∈ IA, (t i / 2 - 1) ≤ 5 * d := by
  refine two_mul_sum_div_two_sub_one_le_of_prod_dvd G IA t
    (fun i => Nat.card (alternatingGroup (Fin (t i))))
    (fun i _ => div_two_sub_one_le_multiplicity_natCard_alternatingGroup (t i)) ?_
  rw [← Finset.prod_coe_sort IA (fun i => Nat.card (alternatingGroup (Fin (t i)))), ← Nat.card_pi]
  exact (Subgroup.card_dvd_of_injective f hf).trans
    ((Subgroup.card_quotient_dvd_card N).trans (Subgroup.card_subgroup_dvd_card X))

end Alternating

/-! ## Part 2: Robinson's bound, `F(E) ≤ R` and `|S_B| ≤ 60^{d−1} ≤ 240^d` -/

section Robinson

/-- `GL_0(ℤ)` is trivial. -/
private theorem degreeBound_subsingleton_GL_zero : Subsingleton (GL (Fin 0) ℤ) :=
  ⟨fun _ _ => Units.ext (Matrix.ext fun i _ => i.elim0)⟩

/-- **Lemma 10, `F(E) ≤ R`.** Let `f : E → S` be onto, where every abelian normal subgroup of `S` is
trivial (as for `S = S_B ≅ E/R`, a direct product of nonabelian simple groups). Then every
nilpotent normal subgroup `N` of `E` lies in `ker f`. The image `f(N)` is nilpotent and normal in
`S`; if it were nontrivial, its centre would be nontrivial (`Group.IsNilpotent.center_ne_bot`), and
`f(N) ⊓ C_S(f(N))` would be a nontrivial abelian normal subgroup of `S`. -/
theorem le_ker_of_isNilpotent_of_noAbelianNormal {E S : Type*} [Group E] [Group S] (f : E →* S)
    (hf : Function.Surjective f) (hS : ∀ A : Subgroup S, A.Normal → IsMulCommutative A → A = ⊥)
    (N : Subgroup E) (hN : N.Normal) (hNnil : Group.IsNilpotent N) : N ≤ f.ker := by
  rw [← Subgroup.map_eq_bot_iff]
  by_contra hne
  set M : Subgroup S := N.map f
  have hMn : M.Normal := hN.map f hf
  have : Group.IsNilpotent M :=
    Group.nilpotent_of_surjective (f.subgroupMap N) (f.subgroupMap_surjective N)
  have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).2 hne
  obtain ⟨z, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 (Group.IsNilpotent.center_ne_bot M)
  -- `A = M ⊓ C_S(M)` is an abelian normal subgroup of `S` containing the central `z ≠ 1` of `M`.
  let A : Subgroup S := M ⊓ Subgroup.centralizer (M : Set S)
  have hAn : A.Normal := by
    refine ⟨fun a ha s => Subgroup.mem_inf.2 ⟨hMn.conj_mem a (Subgroup.mem_inf.1 ha).1 s, ?_⟩⟩
    rw [Subgroup.mem_centralizer_iff]
    intro m hm
    have hm' : s⁻¹ * m * s ∈ M := by simpa using hMn.conj_mem m hm s⁻¹
    have key : s⁻¹ * m * s * a = a * (s⁻¹ * m * s) :=
      Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 ha).2 _ hm'
    calc m * (s * a * s⁻¹) = s * (s⁻¹ * m * s * a) * s⁻¹ := by group
      _ = s * (a * (s⁻¹ * m * s)) * s⁻¹ := by rw [key]
      _ = s * a * s⁻¹ * m := by group
  have hAc : IsMulCommutative A := by
    refine isMulCommutative_iff.2 fun x y => Subtype.ext ?_
    exact (Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 x.2).2 y
      (Subgroup.mem_inf.1 y.2).1).symm
  have hzA : ((z : M) : S) ∈ A := by
    refine Subgroup.mem_inf.2 ⟨(z : M).2, Subgroup.mem_centralizer_iff.2 fun m hm => ?_⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.1 z.2 ⟨m, hm⟩)
  have hz : ((z : M) : S) = 1 := by
    have := hS A hAn hAc ▸ hzA
    exact (Subgroup.mem_bot).1 this
  exact hz1 (Subtype.ext (Subtype.ext hz))

/-- **Lemma 10, `|S_B| ≤ 60^{d−1}`.** Assume `RobinsonBound` ([Rob24, Theorem 1.2(i)], the bound on
`α`). Let `E ≤ GL_d(ℤ)` be finite with no alternating composition factor of degree greater than
six, and let `f : E → S_B` be onto a group with no nontrivial abelian normal subgroup. Then
`|S_B| = [E : ker f] ≤ [E : N] ≤ 60^{d−1}`, where `N` is a nilpotent normal subgroup of index at
most `60^{d−1}` (`RobinsonBound.of_int`), which lies in `ker f`
(`le_ker_of_isNilpotent_of_noAbelianNormal`). (For `d = 0` the group is trivial.) -/
theorem natCard_le_sixty_pow_of_surjective_of_robinsonBound (hR : RobinsonBound) {d : ℕ}
    (E : Subgroup (GL (Fin d) ℤ)) [Finite E]
    (hE : CompositionFactorsSatisfy E (NotAlternatingAbove 6)) {S : Type*} [Group S]
    (f : E →* S) (hf : Function.Surjective f)
    (hS : ∀ A : Subgroup S, A.Normal → IsMulCommutative A → A = ⊥) :
    Nat.card S ≤ 60 ^ (d - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (GL (Fin 0) ℤ) := degreeBound_subsingleton_GL_zero
    have : Subsingleton E := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    calc Nat.card S ≤ Nat.card E := Nat.card_le_card_of_surjective f hf
      _ = 1 := Nat.card_of_subsingleton (1 : E)
      _ ≤ 60 ^ (0 - 1) := by norm_num
  · obtain ⟨N, hNn, hNnil, hNi⟩ := hR.of_int hd E hE
    have hNK := le_ker_of_isNilpotent_of_noAbelianNormal f hf hS N hNn hNnil
    calc Nat.card S = f.ker.index := by
          rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective f hf, Subgroup.card_top]
      _ ≤ N.index := Subgroup.index_antitone hNK
      _ ≤ 60 ^ (d - 1) := hNi

/-- **Lemma 10, `|S_B| ≤ 240^d`.** Under `RobinsonBound`, for a finite `E ≤ GL_d(ℤ)` with no
alternating composition factor of degree greater than six, every group `S_B` onto which `E` maps
and which has no nontrivial abelian normal subgroup has `|S_B| ≤ 60^{d−1} ≤ 240^d`. -/
theorem natCard_le_two_hundred_forty_pow_of_surjective_of_robinsonBound (hR : RobinsonBound)
    {d : ℕ} (E : Subgroup (GL (Fin d) ℤ)) [Finite E]
    (hE : CompositionFactorsSatisfy E (NotAlternatingAbove 6)) {S : Type*} [Group S]
    (f : E →* S) (hf : Function.Surjective f)
    (hS : ∀ A : Subgroup S, A.Normal → IsMulCommutative A → A = ⊥) : Nat.card S ≤ 240 ^ d := by
  refine (natCard_le_sixty_pow_of_surjective_of_robinsonBound hR E hE f hf hS).trans ?_
  calc 60 ^ (d - 1) ≤ 60 ^ d := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le d 1)
    _ ≤ 240 ^ d := Nat.pow_le_pow_left (by norm_num) d

/-- **Lemma 10, `|S_B| ≤ 240^d`, quotient form** (the paper's `|S_B| = [E : R] ≤ 60^{d−1} ≤ 240^d`).
Under `RobinsonBound`, for a finite `E ≤ GL_d(ℤ)` with no alternating composition factor of degree
greater than six and a normal `R ◁ E` such that `E/R` has no nontrivial abelian normal subgroup (in
Lemma 10, `E/R ≅ S_B` is a direct product of nonabelian simple groups), `|E/R| ≤ 240^d`. -/
theorem natCard_quotient_le_two_hundred_forty_pow_of_robinsonBound (hR : RobinsonBound) {d : ℕ}
    (E : Subgroup (GL (Fin d) ℤ)) [Finite E]
    (hE : CompositionFactorsSatisfy E (NotAlternatingAbove 6)) (R : Subgroup E) [R.Normal]
    (hER : ∀ A : Subgroup (E ⧸ R), A.Normal → IsMulCommutative A → A = ⊥) :
    Nat.card (E ⧸ R) ≤ 240 ^ d :=
  natCard_le_two_hundred_forty_pow_of_surjective_of_robinsonBound hR E hE (QuotientGroup.mk' R)
    (QuotientGroup.mk'_surjective R) hER

end Robinson

/-! ## Part 3: `|I_B| ≤ log₂ |S_B|`, `|Ω| ≤ 17 d` and the index bound -/

section Count

/-- A product of `|ι|` nontrivial finite types has at least `2^{|ι|}` elements. -/
theorem two_pow_card_le_natCard_pi {ι : Type*} [Fintype ι] (S : ι → Type*) [∀ i, Finite (S i)]
    [∀ i, Nontrivial (S i)] : 2 ^ Fintype.card ι ≤ Nat.card ((i : ι) → S i) := by
  rw [Nat.card_pi, ← Finset.card_univ]
  exact Finset.pow_card_le_prod _ _ _ fun i _ => Finite.one_lt_card

/-- **Lemma 10, `|I_B| ≤ log₂ |S_B|`.** If a product of `|ι|` nontrivial finite groups (types)
embeds into a finite `X`, then `|ι| ≤ log₂ |X|`. -/
theorem card_le_log_two_natCard_of_injective {ι : Type*} [Fintype ι] (S : ι → Type*)
    [∀ i, Finite (S i)] [∀ i, Nontrivial (S i)] {X : Type*} [Finite X]
    (e : ((i : ι) → S i) → X) (he : Function.Injective e) :
    Fintype.card ι ≤ Nat.log 2 (Nat.card X) :=
  Nat.le_log_of_pow_le one_lt_two
    ((two_pow_card_le_natCard_pi S).trans (Nat.card_le_card_of_injective e he))

/-- Arithmetic: `2^k ≤ s ≤ 240^d` implies `k ≤ 8d` (as `240 ≤ 2^8`). -/
theorem le_eight_mul_of_two_pow_le {k s d : ℕ} (hk : 2 ^ k ≤ s) (hs : s ≤ 240 ^ d) :
    k ≤ 8 * d := by
  have h : 2 ^ k ≤ 2 ^ (8 * d) := by
    refine hk.trans (hs.trans ?_)
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) d
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

/-- Arithmetic: `n ≤ 240^d` implies `log₂ n ≤ 8d`. Combined with
`IsSimpleProductMod.ncard_le_log_card` (the number of simple factors is at most `log₂` of the
order) this bounds the number of factors by `8d`. -/
theorem log_two_le_eight_mul_of_le {n d : ℕ} (hn : n ≤ 240 ^ d) : Nat.log 2 n ≤ 8 * d := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · exact le_eight_mul_of_two_pow_le (Nat.pow_log_le_self 2 hpos.ne') hn

/-- **Lemma 10, the index bound.** If `s ≤ 240^d`, then `3^{3d} 2^{3d} s² ≤ 2^{24 d}`
(`3³ · 2³ · 240² = 12441600 ≤ 2^24`). -/
theorem three_pow_mul_two_pow_mul_sq_le {s d : ℕ} (hs : s ≤ 240 ^ d) :
    3 ^ (3 * d) * 2 ^ (3 * d) * s ^ 2 ≤ 2 ^ (24 * d) := by
  have h3 : 3 ^ (3 * d) = 27 ^ d := by rw [pow_mul]; norm_num
  have h2 : 2 ^ (3 * d) = 8 ^ d := by rw [pow_mul]; norm_num
  have h240 : (240 ^ d) ^ 2 = 57600 ^ d := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc 3 ^ (3 * d) * 2 ^ (3 * d) * s ^ 2 ≤ 3 ^ (3 * d) * 2 ^ (3 * d) * (240 ^ d) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)
    _ = 12441600 ^ d := by rw [h3, h2, h240, ← mul_pow, ← mul_pow]; norm_num
    _ ≤ (2 ^ 24) ^ d := Nat.pow_le_pow_left (by norm_num) d
    _ = 2 ^ (24 * d) := (pow_mul 2 24 d).symm

/-- **Lemma 10, `|Ω| ≤ 17 d`.** If `2 ∑_{i ∈ I_A} (⌊t_i/2⌋ − 1) ≤ 5d` with every `t_i ≥ 7`, and
`2^{|I_B|} ≤ |S_B| ≤ 240^d`, then `|Ω| = ∑_{i ∈ I_A} t_i + |I_B| ≤ 17 d`. -/
theorem sum_add_le_seventeen_mul {d kB sB : ℕ} {ι : Type*} (IA : Finset ι) (t : ι → ℕ)
    (ht : ∀ i ∈ IA, 7 ≤ t i) (hA : 2 * ∑ i ∈ IA, (t i / 2 - 1) ≤ 5 * d)
    (hkB : 2 ^ kB ≤ sB) (hsB : sB ≤ 240 ^ d) : ∑ i ∈ IA, t i + kB ≤ 17 * d := by
  have h1 := four_mul_sum_le_of_two_mul_sum_le IA t ht hA
  have h2 := le_eight_mul_of_two_pow_le hkB hsB
  omega

/-- **Lemma 10, the number of non-alternating factors.** Under `RobinsonBound`, if a product of
`|ι|` nontrivial finite groups with no nontrivial abelian normal subgroup (in Lemma 10, the
nonabelian simple `S_i`, `i ∈ I_B`) is a quotient of a finite `E ≤ GL_d(ℤ)` with no alternating
composition factor of degree greater than six, then `|ι| ≤ 8 d`. -/
theorem card_le_eight_mul_of_robinsonBound (hR : RobinsonBound) {d : ℕ}
    (E : Subgroup (GL (Fin d) ℤ)) [Finite E]
    (hE : CompositionFactorsSatisfy E (NotAlternatingAbove 6)) {ι : Type*} [Fintype ι]
    (S : ι → Type*) [∀ i, Group (S i)] [∀ i, Finite (S i)] [∀ i, Nontrivial (S i)]
    (f : E →* ((i : ι) → S i)) (hf : Function.Surjective f)
    (hS : ∀ A : Subgroup ((i : ι) → S i), A.Normal → IsMulCommutative A → A = ⊥) :
    Fintype.card ι ≤ 8 * d :=
  le_eight_mul_of_two_pow_le (two_pow_card_le_natCard_pi S)
    (natCard_le_two_hundred_forty_pow_of_surjective_of_robinsonBound hR E hE f hf hS)

/-- **Lemma 10, final bounds.** Assume `RobinsonBound`. Let `G ≤ GL_d(ℤ)` be finite with
`∏_{i ∈ I_A} t_i!/2` dividing `|G|` and every `t_i ≥ 7`; let `E ≤ GL_d(ℤ)` be finite with no
alternating composition factor of degree greater than six, and `S_B` a quotient of `E` with no
nontrivial abelian normal subgroup and with `2^{k_B} ≤ |S_B|` (`k_B = |I_B|`). Then
`|Ω| = ∑_{i ∈ I_A} t_i + k_B ≤ 17 d` and `3^{3d} 2^{3d} |S_B|² ≤ 2^{24 d}`. -/
theorem degree_le_and_index_le_of_robinsonBound (hR : RobinsonBound) {d : ℕ}
    (G : Subgroup (GL (Fin d) ℤ)) [Finite G] {ι : Type*} (IA : Finset ι) (t : ι → ℕ)
    (ht : ∀ i ∈ IA, 7 ≤ t i) (hdvd : (∏ i ∈ IA, (t i)! / 2) ∣ Nat.card G)
    (E : Subgroup (GL (Fin d) ℤ)) [Finite E]
    (hE : CompositionFactorsSatisfy E (NotAlternatingAbove 6)) {SB : Type*} [Group SB]
    (π : E →* SB) (hπ : Function.Surjective π)
    (hab : ∀ A : Subgroup SB, A.Normal → IsMulCommutative A → A = ⊥) {kB : ℕ}
    (hkB : 2 ^ kB ≤ Nat.card SB) :
    ∑ i ∈ IA, t i + kB ≤ 17 * d ∧
      3 ^ (3 * d) * 2 ^ (3 * d) * Nat.card SB ^ 2 ≤ 2 ^ (24 * d) := by
  have hSB := natCard_le_two_hundred_forty_pow_of_surjective_of_robinsonBound hR E hE π hπ hab
  exact ⟨sum_add_le_seventeen_mul IA t ht (two_mul_sum_div_two_sub_one_le G IA t hdvd) hkB hSB,
    three_pow_mul_two_pow_mul_sq_le hSB⟩

end Count

end ShortestVectorLIP
