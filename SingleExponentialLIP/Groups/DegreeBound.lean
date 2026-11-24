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
import SingleExponentialLIP.Cited.Structural
import SingleExponentialLIP.Groups.AlternatingAut
import SingleExponentialLIP.Groups.CyclotomicBounds
import SingleExponentialLIP.Groups.IntegralGroups

/-!
# The degree bound of Lemma 10

This module proves the counting in the proof of Lemma 10 (*A faithful permutation action of small
degree*, §4) of the paper *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors*. The proof states (third and fourth paragraphs):

> To bound its degree, put `m = ⌊d/2⌋` and write `v₂` for the 2-adic valuation. The order formula
> for `GL_d(3)` gives `∑_{i∈I_A} v₂(t_i!/2) ≤ v₂(|GL_d(3)|) = d + 2m + v₂(m!) ≤ 5d/2`. Here
> `v₂(3^j − 1) = 1` for odd `j` and `2 + v₂(j)` for even `j`. Since `v₂(t!/2) ≥ ⌊t/2⌋ − 1`,
> `∑_{i∈I_A} t_i = O(d)`. Let `E` be the preimage of `S_B` in `G`. [...] Robinson's bound gives an
> abelian normal subgroup `A ◁ E` with `[E : A] ≤ 60^{d−1}` [Rob24, Thm. 1.2 and Cor. 1.7]. Each
> irreducible rational constituent of `A` has cyclic image of some order `k` and dimension `φ(k)`.
> As `φ(k)²/k = ∏_{p^j ∥ k} p^{j−2}(p − 1)² ≥ 1/2`, we have `k ≤ 4^{φ(k)}`. Faithfulness on `V`
> embeds `A` into the product of the constituent images, so `|A| ≤ 4^d` and `|S_B| ≤ 240^d`.
> [...] Finally `|I_B| ≤ log₂ |S_B|` and `|Ω| = O(d)`, `[G : J] ≤ 3^{3d} 2^{3d} |S_B|² = 2^{O(d)}`.

Here `v₂` is `multiplicity 2` (the current Mathlib API on `ℕ`); the main valuation statements also
have `padicValNat 2` forms. The explicit constants are:

* `2 ∑_{i∈I_A} (⌊t_i/2⌋ − 1) ≤ 5d`; hence `∑ t_i ≤ 5d + 3|I_A|` (so `≤ 5d + 4|I_A|`), and
  `4 ∑ t_i ≤ 35 d`, so `∑ t_i ≤ 9 d`, when every `t_i ≥ 7`;
* `|A| ≤ 4^d` for every finite abelian group of invertible rational `d × d` matrices;
* `|E| ≤ 60^{d−1} 4^d ≤ 240^d` and `|S_B| ≤ 240^d` (assuming `RobinsonBound`);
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

## Part 2: finite abelian groups of rational matrices

`natCard_le_four_pow_finrank`: a finite abelian group `A` with a faithful representation on a
finite-dimensional rational vector space `V` has `|A| ≤ 4^{dim V}`. Matrix forms:
`natCard_le_four_pow_of_GL_rat`, `natCard_le_four_pow_of_GL_int`,
`natCard_le_four_pow_of_subgroup_GL_int`, and `natCard_le_four_pow_of_injective_GL_rat`,
`natCard_le_four_pow_of_injective_GL_int` for faithful homomorphisms.

The proof is by induction on `dim V`; it does not decompose `V` into irreducible constituents
(no Maschke theorem):

* If some `A`-invariant subspace satisfies `0 < W < V`, then `A` embeds into the product of its
  images in `GL(W)` and `GL(V/W)`: an element acting trivially on `W` and on `V/W` is `1 + N` with
  `N² = 0`, and `(1 + N)^{|A|} = 1 + |A| N = 1` forces `N = 0` in characteristic zero. The
  induction hypothesis applies to both images, and `dim W + dim V/W = dim V`.
* Otherwise the commutative subalgebra `F = ℚ[ρ(A)] ⊆ End(V)` is a domain (the kernel of a nonzero
  `x ∈ F` is invariant, hence zero). So `A ↪ Fˣ` is cyclic of order `k = |A|`
  (`isCyclic_of_injective_ringHom`), a generator acts as a primitive `k`-th root of unity whose
  minimal polynomial over `ℚ` is the irreducible cyclotomic polynomial `Φ_k`, and Cayley–Hamilton
  gives `φ(k) = deg Φ_k ≤ dim V`. Hence `k ≤ 4^{φ(k)} ≤ 4^{dim V}` (`le_four_pow_totient`).

This is the paper's bound: the irreducible case is one constituent, with cyclic image of order
`k` and `φ(k) ≤ dim V`, and the induction replaces the decomposition into constituents.

## Part 3: Robinson's bound (hypothesis `RobinsonBound`)

* `exists_abelian_normal_index_le_natCard_le_of_robinsonBound`: a finite `E ≤ GL_d(ℤ)` with no
  alternating composition factor of degree greater than six has an abelian normal subgroup `A`
  with `[E : A] ≤ 60^{d−1}` (`RobinsonBound.of_int`) and `|A| ≤ 4^d` (Part 2).
* `natCard_le_sixty_pow_mul_four_pow_of_robinsonBound`,
  `natCard_le_two_hundred_forty_pow_of_robinsonBound`: `|E| ≤ 60^{d−1} 4^d ≤ 240^d`.
* `natCard_le_two_hundred_forty_pow_of_surjective_of_robinsonBound`,
  `natCard_quotient_le_two_hundred_forty_pow_of_robinsonBound`: every quotient `S_B` of such an
  `E` has `|S_B| ≤ 240^d`.

These statements include `d = 0` (then `GL_0(ℤ)` is trivial), although `RobinsonBound` is stated
for `n ≥ 1`.

## Part 4: the number of factors, `|Ω|` and the index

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
-/

namespace SingleExponentialLIP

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

/-! ## Part 2: finite abelian groups of rational matrices -/

section AbelianBound

universe u v

/-- `(1 + N)^n = 1 + n N` when `N² = 0`. -/
private theorem degreeBound_one_add_pow_of_mul_self_eq_zero {R : Type*} [Ring R] {N : R}
    (hN : N * N = 0) (n : ℕ) : (1 + N) ^ n = 1 + (n : R) * N := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    have h : (k : R) * N * N = 0 := by rw [mul_assoc, hN, mul_zero]
    calc (1 + (k : R) * N) * (1 + N) = 1 + N + (k : R) * N + (k : R) * N * N := by noncomm_ring
      _ = 1 + ((k : R) + 1) * N := by rw [h]; noncomm_ring

/-- An endomorphism `f` of a rational vector space with `(f − 1)² = 0` and `f^m = 1` for some
`m ≠ 0` is the identity: `f^m = 1 + m (f − 1)`. -/
private theorem degreeBound_eq_one_of_sub_one_mul_self {V : Type*} [AddCommGroup V] [Module ℚ V]
    {f : Module.End ℚ V} (hf : (f - 1) * (f - 1) = 0) {m : ℕ} (hm : m ≠ 0) (hfm : f ^ m = 1) :
    f = 1 := by
  have hpow := degreeBound_one_add_pow_of_mul_self_eq_zero hf m
  rw [add_sub_cancel, hfm] at hpow
  have h0 : (m : Module.End ℚ V) * (f - 1) = 0 := by
    have := congrArg (· - 1) hpow
    simpa using this.symm
  have h0' : (m : ℚ) • (f - 1) = 0 := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, h0]
  rcases smul_eq_zero.mp h0' with h | h
  · exact absurd h (Nat.cast_ne_zero.mpr hm)
  · exact sub_eq_zero.mp h

/-- The quotient of a group by the kernel of a homomorphism into a monoid embeds into the
monoid. -/
private theorem degreeBound_injective_lift_ker {G M : Type*} [Group G] [Monoid M] (f : G →* M) :
    Function.Injective (QuotientGroup.lift f.ker f le_rfl) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [QuotientGroup.lift_mk, QuotientGroup.lift_mk] at hxy
  rw [QuotientGroup.eq, MonoidHom.mem_ker, map_mul, ← hxy, ← map_mul, inv_mul_cancel, map_one]

/-- The induction behind `natCard_le_four_pow_finrank`, on the dimension. -/
private theorem degreeBound_natCard_le_aux : ∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V], Module.finrank ℚ V = n → ∀ (A : Type v) [CommGroup A] [Finite A]
    (ρ : Representation ℚ A V), Function.Injective ρ → Nat.card A ≤ 4 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn A _ _ ρ hρ
  by_cases hred : ∃ W : Submodule ℚ V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ (a : A), ∀ v ∈ W, ρ a v ∈ W
  · -- A proper nonzero invariant subspace `W`: the kernel of the action on `W × V/W` is trivial.
    obtain ⟨W, hbot, htop, hinv⟩ := hred
    let σ : Subrepresentation ρ := ⟨W, fun a v hv => hinv a v hv⟩
    let ρW : Representation ℚ A W := σ.toRepresentation
    let ρQ : Representation ℚ A (V ⧸ W) := σ.quotient
    have hsum := Submodule.finrank_quotient_add_finrank W
    have hWlt : Module.finrank ℚ W < n := hn ▸ Submodule.finrank_lt htop
    have hWpos : 1 ≤ Module.finrank ℚ W := Submodule.one_le_finrank_iff.mpr hbot
    have hQlt : Module.finrank ℚ (V ⧸ W) < n := by omega
    have hW := ih _ hWlt W rfl (A ⧸ ρW.ker) (QuotientGroup.lift ρW.ker ρW le_rfl)
      (degreeBound_injective_lift_ker ρW)
    have hQ := ih _ hQlt (V ⧸ W) rfl (A ⧸ ρQ.ker) (QuotientGroup.lift ρQ.ker ρQ le_rfl)
      (degreeBound_injective_lift_ker ρQ)
    -- an element acting trivially on `W` and on `V/W` is unipotent of finite order, hence `1`
    have hker : ∀ c : A, c ∈ ρW.ker → c ∈ ρQ.ker → c = 1 := by
      intro c hcW hcQ
      rw [MonoidHom.mem_ker] at hcW hcQ
      have hfixW : ∀ w ∈ W, ρ c w = w := by
        intro w hw
        have := LinearMap.congr_fun hcW ⟨w, hw⟩
        exact congrArg Subtype.val this
      have hfixQ : ∀ v : V, ρ c v - v ∈ W := by
        intro v
        have := LinearMap.congr_fun hcQ (Submodule.Quotient.mk v)
        exact (Submodule.Quotient.eq W).mp this
      have hsq : (ρ c - 1) * (ρ c - 1) = 0 := by
        ext v
        simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
          LinearMap.zero_apply]
        rw [hfixW _ (hfixQ v), sub_self]
      have hpow : ρ c ^ Nat.card A = 1 := by
        rw [← map_pow, pow_card_eq_one', map_one]
      have h1 := degreeBound_eq_one_of_sub_one_mul_self hsq Nat.card_pos.ne' hpow
      exact hρ (h1.trans (map_one ρ).symm)
    have hinj : Function.Injective
        (fun a : A => ((a : A ⧸ ρW.ker), (a : A ⧸ ρQ.ker))) := by
      intro a b hab
      simp only [Prod.mk.injEq, QuotientGroup.eq] at hab
      have := hker _ hab.1 hab.2
      rw [inv_mul_eq_one] at this
      exact this
    calc Nat.card A ≤ Nat.card ((A ⧸ ρW.ker) × (A ⧸ ρQ.ker)) :=
          Nat.card_le_card_of_injective _ hinj
      _ = Nat.card (A ⧸ ρW.ker) * Nat.card (A ⧸ ρQ.ker) := Nat.card_prod _ _
      _ ≤ 4 ^ Module.finrank ℚ W * 4 ^ Module.finrank ℚ (V ⧸ W) := Nat.mul_le_mul hW hQ
      _ = 4 ^ n := by rw [← pow_add]; congr 1; omega
  · -- Every invariant subspace is `⊥` or `⊤`.
    have hirr : ∀ W : Submodule ℚ V, (∀ (a : A), ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤ := by
      intro W hW
      by_contra h
      push Not at h
      exact hred ⟨W, h.1, h.2, hW⟩
    rcases subsingleton_or_nontrivial V with hV | hV
    · -- `V = 0`: `ρ` is injective into a trivial monoid.
      have : Subsingleton A := ⟨fun a b => hρ (Subsingleton.elim _ _)⟩
      calc Nat.card A = 1 := Nat.card_of_subsingleton (1 : A)
        _ ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    · -- `F = ℚ[ρ(A)]` is a commutative domain, so `A` is cyclic of some order `k`, a generator
      -- acts with minimal polynomial `Φ_k`, and `φ(k) ≤ dim V`.
      let F : Subalgebra ℚ (Module.End ℚ V) := Algebra.adjoin ℚ (Set.range ρ)
      have hcomm : (Set.range ρ).Pairwise Commute := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
        change ρ a * ρ b = ρ b * ρ a
        rw [← map_mul, ← map_mul, mul_comm]
      have : IsMulCommutative F := Algebra.isMulCommutative_adjoin ℚ hcomm
      let _ : CommRing F := IsMulCommutative.instCommRing
      have hmem : ∀ a, ρ a ∈ F := fun a => Algebra.subset_adjoin ⟨a, rfl⟩
      have : NoZeroDivisors F := by
        refine ⟨fun {x y} hxy => ?_⟩
        by_cases hx : x = 0
        · exact Or.inl hx
        right
        have hcx : ∀ a : A, (x : Module.End ℚ V) * ρ a = ρ a * x := fun a =>
          congrArg Subtype.val (mul_comm x ⟨ρ a, hmem a⟩)
        have hinvk : ∀ (a : A), ∀ v ∈ LinearMap.ker (x : Module.End ℚ V),
            ρ a v ∈ LinearMap.ker (x : Module.End ℚ V) := by
          intro a v hv
          rw [LinearMap.mem_ker] at hv ⊢
          have := LinearMap.congr_fun (hcx a) v
          simp only [mul_apply_eq_comp] at this
          rw [this, hv, map_zero]
        rcases hirr _ hinvk with hk | hk
        · have hinj := LinearMap.ker_eq_bot.mp hk
          apply Subtype.ext
          ext v
          have h0 := LinearMap.congr_fun (congrArg Subtype.val hxy) v
          simp only [Subalgebra.coe_mul, mul_apply_eq_comp, Subalgebra.coe_zero,
            LinearMap.zero_apply] at h0
          exact hinj (h0.trans (map_zero _).symm)
        · exact absurd (Subtype.ext (LinearMap.ker_eq_top.mp hk)) hx
      have : IsDomain F := NoZeroDivisors.to_isDomain F
      let ι : A →* F :=
        { toFun := fun a => ⟨ρ a, hmem a⟩
          map_one' := Subtype.ext (map_one ρ)
          map_mul' := fun a b => Subtype.ext (map_mul ρ a b) }
      have hι : Function.Injective ι := fun a b hab => hρ (congrArg Subtype.val hab)
      have : IsCyclic A := isCyclic_of_injective_ringHom ι hι
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
      have hk : 0 < Nat.card A := Nat.card_pos
      have hprim : IsPrimitiveRoot (ι g) (Nat.card A) := by
        rw [← hg, ← orderOf_injective ι hι g]
        exact IsPrimitiveRoot.orderOf _
      have hroot : Polynomial.aeval (ι g) (Polynomial.cyclotomic (Nat.card A) ℚ) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
        exact hprim.isRoot_cyclotomic hk
      have hroot' : Polynomial.aeval (ρ g) (Polynomial.cyclotomic (Nat.card A) ℚ) = 0 := by
        have := Polynomial.aeval_subalgebra_coe (Polynomial.cyclotomic (Nat.card A) ℚ) F (ι g)
        rw [hroot] at this
        exact this.symm
      have hmin := minpoly.eq_of_irreducible_of_monic
        (Polynomial.cyclotomic.irreducible_rat hk) hroot' (Polynomial.cyclotomic.monic _ ℚ)
      have hdeg : Nat.totient (Nat.card A) ≤ n := by
        rw [← Polynomial.natDegree_cyclotomic (Nat.card A) ℚ, hmin, ← hn,
          ← LinearMap.charpoly_natDegree (ρ g)]
        exact Polynomial.natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly _)
          (LinearMap.charpoly_monic _).ne_zero
      calc Nat.card A ≤ 4 ^ Nat.totient (Nat.card A) := le_four_pow_totient _ hk
        _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hdeg

/-- **Lemma 10, the abelian part.** A finite abelian group with a faithful representation on a
finite-dimensional rational vector space `V` has order at most `4^{dim V}`. -/
theorem natCard_le_four_pow_finrank {V : Type u} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] {A : Type v} [CommGroup A] [Finite A] (ρ : Representation ℚ A V)
    (hρ : Function.Injective ρ) : Nat.card A ≤ 4 ^ Module.finrank ℚ V :=
  degreeBound_natCard_le_aux _ V rfl A ρ hρ

/-- **Lemma 10, the abelian part, for rational matrices.** A finite abelian group with a faithful
homomorphism into `GL_d(ℚ)` has order at most `4^d`. -/
theorem natCard_le_four_pow_of_injective_GL_rat {d : ℕ} {A : Type*} [Group A]
    [IsMulCommutative A] [Finite A] (f : A →* GL (Fin d) ℚ) (hf : Function.Injective f) :
    Nat.card A ≤ 4 ^ d := by
  let _ : CommGroup A := IsMulCommutative.instCommGroup
  let e : Matrix (Fin d) (Fin d) ℚ ≃ₐ[ℚ] Module.End ℚ (Fin d → ℚ) := Matrix.toLinAlgEquiv'
  let ρ : Representation ℚ A (Fin d → ℚ) :=
    e.toRingEquiv.toMonoidHom.comp ((Units.coeHom _).comp f)
  have hρ : Function.Injective ρ := fun a b hab => hf (Units.ext (e.injective hab))
  have := natCard_le_four_pow_finrank ρ hρ
  rwa [Module.finrank_fin_fun] at this

/-- **Lemma 10, the abelian part, for integral matrices.** A finite abelian group with a faithful
homomorphism into `GL_d(ℤ)` has order at most `4^d`. -/
theorem natCard_le_four_pow_of_injective_GL_int {d : ℕ} {A : Type*} [Group A]
    [IsMulCommutative A] [Finite A] (f : A →* GL (Fin d) ℤ) (hf : Function.Injective f) :
    Nat.card A ≤ 4 ^ d := by
  refine natCard_le_four_pow_of_injective_GL_rat
    ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)).comp f) ?_
  intro a b hab
  apply hf
  ext i j
  have := congrArg (fun g : GL (Fin d) ℚ => (g : Matrix (Fin d) (Fin d) ℚ) i j) hab
  simpa [Matrix.GeneralLinearGroup.map_apply] using this

/-- **Lemma 10, the abelian part.** A finite abelian subgroup of `GL_d(ℚ)` has order at most
`4^d`. -/
theorem natCard_le_four_pow_of_GL_rat {d : ℕ} (A : Subgroup (GL (Fin d) ℚ)) [Finite A]
    [IsMulCommutative A] : Nat.card A ≤ 4 ^ d :=
  natCard_le_four_pow_of_injective_GL_rat A.subtype A.subtype_injective

/-- A finite abelian subgroup of `GL_d(ℤ)` has order at most `4^d`. -/
theorem natCard_le_four_pow_of_GL_int {d : ℕ} (A : Subgroup (GL (Fin d) ℤ)) [Finite A]
    [IsMulCommutative A] : Nat.card A ≤ 4 ^ d :=
  natCard_le_four_pow_of_injective_GL_int A.subtype A.subtype_injective

/-- An abelian subgroup `A` of a finite group `E ≤ GL_d(ℤ)` has order at most `4^d` (the form used
with Robinson's bound). -/
theorem natCard_le_four_pow_of_subgroup_GL_int {d : ℕ} {E : Subgroup (GL (Fin d) ℤ)}
    (A : Subgroup E) [Finite A] [IsMulCommutative A] : Nat.card A ≤ 4 ^ d :=
  natCard_le_four_pow_of_injective_GL_int (E.subtype.comp A.subtype)
    (E.subtype_injective.comp A.subtype_injective)

end AbelianBound

/-! ## Part 3: Robinson's bound and `|S_B| ≤ 240^d` -/

section Robinson

/-- `GL_0(ℤ)` is trivial. -/
private theorem degreeBound_subsingleton_GL_zero : Subsingleton (GL (Fin 0) ℤ) :=
  ⟨fun _ _ => Units.ext (Matrix.ext fun i _ => i.elim0)⟩

/-- **Lemma 10, Robinson's step with the abelian bound.** Assume `RobinsonBound` ([Rob24,
Theorem 1.2 and Corollary 1.7]). A finite group `E ≤ GL_d(ℤ)` none of whose composition factors
is alternating of degree greater than six has an abelian normal subgroup `A` with
`[E : A] ≤ 60^{d−1}` and `|A| ≤ 4^d`. (For `d = 0` the group is trivial.) -/
theorem exists_abelian_normal_index_le_natCard_le_of_robinsonBound (hR : RobinsonBound) {d : ℕ}
    (E : Subgroup (GL (Fin d) ℤ)) [Finite E]
    (hE : CompositionFactorsSatisfy E (NotAlternatingAbove 6)) :
    ∃ A : Subgroup E, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ 60 ^ (d - 1) ∧
      Nat.card A ≤ 4 ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (GL (Fin 0) ℤ) := degreeBound_subsingleton_GL_zero
    have : Subsingleton E := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    refine ⟨⊤, inferInstance, isMulCommutative_iff.mpr fun a b => Subsingleton.elim _ _, ?_, ?_⟩
    · rw [Subgroup.index_top]
      norm_num
    · rw [Nat.card_of_subsingleton (1 : (⊤ : Subgroup E))]
      norm_num
  · obtain ⟨A, hAn, hAc, hAi⟩ := hR.of_int hd E hE
    exact ⟨A, hAn, hAc, hAi, natCard_le_four_pow_of_subgroup_GL_int A⟩

/-- **Lemma 10.** Under `RobinsonBound`, a finite `E ≤ GL_d(ℤ)` with no alternating composition
factor of degree greater than six has `|E| ≤ 60^{d−1} · 4^d`. -/
theorem natCard_le_sixty_pow_mul_four_pow_of_robinsonBound (hR : RobinsonBound) {d : ℕ}
    (E : Subgroup (GL (Fin d) ℤ)) [Finite E]
    (hE : CompositionFactorsSatisfy E (NotAlternatingAbove 6)) :
    Nat.card E ≤ 60 ^ (d - 1) * 4 ^ d := by
  obtain ⟨A, -, -, hAi, hAc⟩ :=
    exists_abelian_normal_index_le_natCard_le_of_robinsonBound hR E hE
  rw [← A.index_mul_card]
  exact Nat.mul_le_mul hAi hAc

/-- **Lemma 10.** Under `RobinsonBound`, a finite `E ≤ GL_d(ℤ)` with no alternating composition
factor of degree greater than six has `|E| ≤ 240^d`. -/
theorem natCard_le_two_hundred_forty_pow_of_robinsonBound (hR : RobinsonBound) {d : ℕ}
    (E : Subgroup (GL (Fin d) ℤ)) [Finite E]
    (hE : CompositionFactorsSatisfy E (NotAlternatingAbove 6)) :
    Nat.card E ≤ 240 ^ d := by
  refine (natCard_le_sixty_pow_mul_four_pow_of_robinsonBound hR E hE).trans ?_
  calc 60 ^ (d - 1) * 4 ^ d ≤ 60 ^ d * 4 ^ d :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le d 1))
    _ = 240 ^ d := by rw [← mul_pow]; norm_num

/-- **Lemma 10, `|S_B| ≤ 240^d`.** Under `RobinsonBound`, every quotient `S_B` of a finite
`E ≤ GL_d(ℤ)` with no alternating composition factor of degree greater than six has
`|S_B| ≤ 240^d`. -/
theorem natCard_le_two_hundred_forty_pow_of_surjective_of_robinsonBound (hR : RobinsonBound)
    {d : ℕ} (E : Subgroup (GL (Fin d) ℤ)) [Finite E]
    (hE : CompositionFactorsSatisfy E (NotAlternatingAbove 6)) {S : Type*} [Group S]
    (f : E →* S) (hf : Function.Surjective f) : Nat.card S ≤ 240 ^ d :=
  (Nat.card_le_card_of_surjective f hf).trans
    (natCard_le_two_hundred_forty_pow_of_robinsonBound hR E hE)

/-- **Lemma 10, `|S_B| ≤ 240^d`, quotient form.** Under `RobinsonBound`, for a finite
`E ≤ GL_d(ℤ)` with no alternating composition factor of degree greater than six and any normal
`R ◁ E` (in Lemma 10, `S_B ≅ E/R`), `|E/R| ≤ 240^d`. -/
theorem natCard_quotient_le_two_hundred_forty_pow_of_robinsonBound (hR : RobinsonBound) {d : ℕ}
    (E : Subgroup (GL (Fin d) ℤ)) [Finite E]
    (hE : CompositionFactorsSatisfy E (NotAlternatingAbove 6)) (R : Subgroup E) [R.Normal] :
    Nat.card (E ⧸ R) ≤ 240 ^ d :=
  natCard_le_two_hundred_forty_pow_of_surjective_of_robinsonBound hR E hE (QuotientGroup.mk' R)
    (QuotientGroup.mk'_surjective R)

end Robinson

/-! ## Part 4: `|I_B| ≤ log₂ |S_B|`, `|Ω| ≤ 17 d` and the index bound -/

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
`|ι|` nontrivial finite groups is a quotient of a finite `E ≤ GL_d(ℤ)` with no alternating
composition factor of degree greater than six, then `|ι| ≤ 8 d`. -/
theorem card_le_eight_mul_of_robinsonBound (hR : RobinsonBound) {d : ℕ}
    (E : Subgroup (GL (Fin d) ℤ)) [Finite E]
    (hE : CompositionFactorsSatisfy E (NotAlternatingAbove 6)) {ι : Type*} [Fintype ι]
    (S : ι → Type*) [∀ i, Group (S i)] [∀ i, Finite (S i)] [∀ i, Nontrivial (S i)]
    (f : E →* ((i : ι) → S i)) (hf : Function.Surjective f) : Fintype.card ι ≤ 8 * d :=
  le_eight_mul_of_two_pow_le (two_pow_card_le_natCard_pi S)
    (natCard_le_two_hundred_forty_pow_of_surjective_of_robinsonBound hR E hE f hf)

/-- **Lemma 10, final bounds.** Assume `RobinsonBound`. Let `G ≤ GL_d(ℤ)` be finite with
`∏_{i ∈ I_A} t_i!/2` dividing `|G|` and every `t_i ≥ 7`; let `E ≤ GL_d(ℤ)` be finite with no
alternating composition factor of degree greater than six, and `S_B` a quotient of `E` with
`2^{k_B} ≤ |S_B|` (`k_B = |I_B|`). Then `|Ω| = ∑_{i ∈ I_A} t_i + k_B ≤ 17 d` and
`3^{3d} 2^{3d} |S_B|² ≤ 2^{24 d}`. -/
theorem degree_le_and_index_le_of_robinsonBound (hR : RobinsonBound) {d : ℕ}
    (G : Subgroup (GL (Fin d) ℤ)) [Finite G] {ι : Type*} (IA : Finset ι) (t : ι → ℕ)
    (ht : ∀ i ∈ IA, 7 ≤ t i) (hdvd : (∏ i ∈ IA, (t i)! / 2) ∣ Nat.card G)
    (E : Subgroup (GL (Fin d) ℤ)) [Finite E]
    (hE : CompositionFactorsSatisfy E (NotAlternatingAbove 6)) {SB : Type*} [Group SB]
    (π : E →* SB) (hπ : Function.Surjective π) {kB : ℕ} (hkB : 2 ^ kB ≤ Nat.card SB) :
    ∑ i ∈ IA, t i + kB ≤ 17 * d ∧
      3 ^ (3 * d) * 2 ^ (3 * d) * Nat.card SB ^ 2 ≤ 2 ^ (24 * d) := by
  have hSB := natCard_le_two_hundred_forty_pow_of_surjective_of_robinsonBound hR E hE π hπ
  exact ⟨sum_add_le_seventeen_mul IA t ht (two_mul_sum_div_two_sub_one_le G IA t hdvd) hkB hSB,
    three_pow_mul_two_pow_mul_sq_le hSB⟩

end Count

end SingleExponentialLIP
