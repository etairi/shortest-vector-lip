import SingleExponentialLIP.Algorithm.Lattices
import SingleExponentialLIP.Algorithm.Hermite
import SingleExponentialLIP.Algorithm.GramRealize
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Heights of rational numbers and the coordinate bounds of Lemma 1

The cost analysis of the paper (Theorem 3, through Lemmas 1 and 20) measures rationals by their
*height* (§2.1): for `z = p / q` in lowest terms with `q > 0`, `ht(z) = ⌈log₂ (2 + max {|p|, q})⌉`.
This module defines it, proves its arithmetic, and proves the height bounds of **Lemma 1**
(*Coordinate bounds*: "the output entries have height `m^{O(1)} (H + 1)`") with explicit constants
for the Level-F procedures computing the canonical lattice data of `docs/LEVELF_API.md`
(`Algorithm/Ambient.lean`, `Algorithm/Lattices.lean`, with the Hermite oracle `O.toHermiteOracle`
of `Algorithm/Hermite.lean`), and the heights of symmetric Gaussian elimination and of the Gram
realization in the proof of Theorem 2 (`Algorithm/GramRealize.lean`). Running times are not
treated here.

## Heights

* `ht z = Nat.clog 2 (max |p| q + 2)`, which is the paper's `⌈log₂ (2 + max {|p|, q})⌉`
  (`ht_eq_natCeil_logb`); `ht_le_iff : ht z ≤ h ↔ max |p| q + 2 ≤ 2 ^ h`. In particular
  `|p| ≤ 2 ^ ht z` and `q ≤ 2 ^ ht z` (`natAbs_num_le_two_pow_ht`, `den_le_two_pow_ht`), and
  `2 ≤ ht z` (`two_le_ht`, `ht_zero`).
* Arithmetic: `ht (-z) = ht z⁻¹ = ht z`; `ht (x y), ht (x / y) ≤ ht x + ht y`;
  `ht (x ± y) ≤ ht x + ht y + 1`; for `k ≥ 1` terms `ht (Σ xᵢ) ≤ Σ ht xᵢ + ⌈log₂ k⌉`
  (`ht_sum_le`), and `ht (Σ xᵢ) ≤ k (h + 1) + 2` when every term has height at most `h`
  (`ht_sum_le_of_le`).

## Lemma 1, with explicit constants

All input entries have height at most `H`. The ambient dimension is `n`, `G` is the ambient Gram
matrix, `B` is a list of `k` vectors and `V`, `W` lists of `r` vectors of `ℚⁿ`. Each bound is
proved in terms of the dimensions (middle column), then in the form `C · mᵉ · (H + 1)` (right
column) under the hypotheses that each input matrix has at most `m` entries (`n² ≤ m`, `k n ≤ m`,
`r n ≤ m`), which is weaker than the paper's "altogether at most `m` entries".

| output entry | in terms of the dimensions | Lemma 1 form |
|---|---|---|
| `commonDen B` | `≤ 2 ^ (k n H)`, `ht ≤ k n H + 2` | `2 m (H + 1)` (`m ≥ 1`) |
| `intRows B` | `ht ≤ (k n + 1) H + 2` | `2 m (H + 1)` |
| `form G x y` | `ht ≤ n² (3 H + 1) + 2` | `3 m (H + 1)` (`m ≥ 1`) |
| `spanBasis` | `ht ≤ k² + k (k n + 1) H + 2` | `3 m² (H + 1)` |
| `intKernel` (`k` rows) | `ht ≤ k² + k H + 2` | `3 m² (H + 1)` (`k ≤ m`) |
| `projCoeffs` | `ht ≤ (r + 1) (r + (r + 2) F + 3) + 3` | `29 m³ (H + 1)` (`r ≤ m`, `m ≥ 1`) |
| `projF` | `ht ≤ r ((r + 1) (r + (r + 2) F + 3) + H + 4) + 2` | `32 m⁴ (H + 1)` |
| `projAwayF` | `ht ≤ H + r ((r + 1) (r + (r + 2) F + 3) + H + 4) + 3` | `33 m⁴ (H + 1)` |
| `projBasis` | | `102 m⁶ (H + 1)` |
| `sectionBasis` | | `633 m¹⁰ (H + 1)` |

Here `F` bounds the heights of the Gram table and of the right-hand side of the normal equations
(`ht_form_le_poly` gives `F = 3 m (H + 1)`); the coefficients come from cslib-frontier's Bareiss
solver `ratSolve`, bounded through `ratSolve_entry_bounds` and `size_stageEntryBound_le`. The
integral bases, kernels and the entries of the bases of sections `ℤB ∩ ⟨W⟩` and projections
`π_{W⊥} ℤB` are bounded through `HNFOracle.abs_toHermiteOracle_le` (minors of `[A | I]`). The
`spanBasis` and `intKernel` bounds grow with the number `k` of generators, not only with the rank;
this is the dependence on the number `m` of input entries allowed by Lemma 1.

## Symmetric Gaussian elimination and the Gram realization

For positive definite `Q : Matrix (Fin r) (Fin r) ℚ` and `ldl Q = (U, D)`, restricting
`Q = Uᵀ D U` to the leading rows gives `det Q[0..t-1, g] = (Π_{l<t} D l) · det U[0..t-1, g]`, so
the entries are ratios of minors (`ldl_fst_eq_div`, `ldl_snd_eq_div`):
`U k j = det Q[0..k, (0..k-1, j)] / det Q[0..k, 0..k]` and
`D k = det Q[0..k, 0..k] / det Q[0..k-1, 0..k-1]`. If the entries of `Q` have height at most `H`:

* `ht (U i j)`, `ht (D i) ≤ h := r² + r (r² + 1) H + 2 ≤ 3 r³ (H + 1)` (`ht_ldl_fst_le`,
  `ht_ldl_snd_le` and their `_poly` forms);
* for `gramRealize Q = (N, s, M)`: `s ≤ 2 ^ ((r + r²) h)`, so `ht s ≤ (r + r²) h + 2 ≤
  8 r⁵ (H + 1)` for `r ≥ 1`; `N ≤ 3 r (h + 1) ≤ 12 r⁴ (H + 1)`;
  `|M i j| ≤ 2 ^ ((r + r²) h + H + 1)`, so `ht (M i j) ≤ (r + r²) h + H + 3 ≤ 9 r⁵ (H + 1)`.

## Implementation notes

Integer data are measured through their casts to `ℚ`. The `_poly` lemmas deduce `m ≥ 1` and the
positivity of the dimensions from the existence of the entry they bound, except for `commonDen`,
`form` and `projCoeffs`, whose outputs exist even without input entries.
-/

namespace SingleExponentialLIP

open Algorithm Matrix

/-! ### The height of a rational number -/

section Height

/-- **Height** (§2.1 of the paper): for `z = p / q` in lowest terms with `q > 0`,
`ht z = ⌈log₂ (2 + max {|p|, q})⌉`. It is computed as `Nat.clog 2 (max |p| q + 2)`, the least `h`
with `max |p| q + 2 ≤ 2 ^ h` (`ht_le_iff`); `ht_eq_natCeil_logb` is the paper's formula. -/
def ht (z : ℚ) : ℕ := Nat.clog 2 (max z.num.natAbs z.den + 2)

/-- `ht z ≤ h` exactly when `max |p| q + 2 ≤ 2 ^ h`. -/
theorem ht_le_iff {z : ℚ} {h : ℕ} : ht z ≤ h ↔ max z.num.natAbs z.den + 2 ≤ 2 ^ h :=
  Nat.clog_le_iff_le_pow (by norm_num)

/-- **The paper's formula**: `ht z = ⌈log₂ (2 + max {|p|, q})⌉` for `z = p / q` in lowest terms. -/
theorem ht_eq_natCeil_logb (z : ℚ) :
    ht z = ⌈Real.logb 2 (2 + max |(z.num : ℝ)| (z.den : ℝ))⌉₊ := by
  have h : (2 : ℝ) + max |(z.num : ℝ)| (z.den : ℝ) =
      ((max z.num.natAbs z.den + 2 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Nat.cast_ofNat, add_comm]
  rw [h, ht]
  simpa using (Real.natCeil_logb_natCast 2 (max z.num.natAbs z.den + 2)).symm

/-- `max |p| q + 2 ≤ 2 ^ ht z`. -/
theorem max_add_two_le_two_pow_ht (z : ℚ) : max z.num.natAbs z.den + 2 ≤ 2 ^ ht z :=
  ht_le_iff.1 le_rfl

/-- **Numerator bound**: `|p| ≤ 2 ^ ht z`. -/
theorem natAbs_num_le_two_pow_ht (z : ℚ) : z.num.natAbs ≤ 2 ^ ht z := by
  have := max_add_two_le_two_pow_ht z
  have := le_max_left z.num.natAbs z.den
  omega

/-- **Denominator bound**: `q ≤ 2 ^ ht z`. -/
theorem den_le_two_pow_ht (z : ℚ) : z.den ≤ 2 ^ ht z := by
  have := max_add_two_le_two_pow_ht z
  have := le_max_right z.num.natAbs z.den
  omega

/-- Every height is at least `2` (`ht 0 = ⌈log₂ 3⌉ = 2`). -/
theorem two_le_ht (z : ℚ) : 2 ≤ ht z := by
  rw [ht, Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by norm_num)]
  have := z.den_pos
  have := le_max_right z.num.natAbs z.den
  omega

/-- `ht 0 = 2`. -/
@[simp]
theorem ht_zero : ht 0 = 2 :=
  le_antisymm (ht_le_iff.2 (by simp)) (two_le_ht 0)

/-- Bounding the height from bounds on the numerator and the denominator. -/
theorem ht_le_of_le {z : ℚ} {N h : ℕ} (hnum : z.num.natAbs ≤ N) (hden : z.den ≤ N)
    (hN : N + 2 ≤ 2 ^ h) : ht z ≤ h :=
  ht_le_iff.2 (le_trans (by have := max_le hnum hden; omega) hN)

/-- If `|p| ≤ 2 ^ e` and `q ≤ 2 ^ e`, then `ht z ≤ e + 2`. -/
theorem ht_le_of_le_two_pow {z : ℚ} {e : ℕ} (hnum : z.num.natAbs ≤ 2 ^ e)
    (hden : z.den ≤ 2 ^ e) : ht z ≤ e + 2 :=
  ht_le_of_le hnum hden (by have := Nat.one_le_two_pow (n := e); rw [pow_add]; omega)

/-- If `|p| ≤ N` and `q ≤ N`, then `ht z ≤ size N + 1` (`size N` is the binary length of `N`). -/
theorem ht_le_size_add_one {z : ℚ} {N : ℕ} (hnum : z.num.natAbs ≤ N) (hden : z.den ≤ N) :
    ht z ≤ N.size + 1 :=
  ht_le_of_le hnum hden (by
    have := Nat.lt_size_self N
    have := Nat.one_le_two_pow (n := N.size)
    rw [pow_succ]
    omega)

/-- `ht (-z) = ht z`. -/
@[simp]
theorem ht_neg (z : ℚ) : ht (-z) = ht z := by
  rw [ht, ht, Rat.num_neg_eq_neg_num, Int.natAbs_neg, Rat.neg_den]

/-- `ht z⁻¹ ≤ ht z`. -/
theorem ht_inv_le (z : ℚ) : ht z⁻¹ ≤ ht z := by
  refine ht_le_of_le (N := max z.num.natAbs z.den) ?_ ?_ (max_add_two_le_two_pow_ht z)
  · exact (Rat.natAbs_num_inv_le z).trans (le_max_right _ _)
  · refine (Rat.den_inv_le z).trans (max_le (le_max_left _ _) ?_)
    exact z.den_pos.trans_le (le_max_right _ _)

/-- `ht z⁻¹ = ht z`. -/
@[simp]
theorem ht_inv (z : ℚ) : ht z⁻¹ = ht z :=
  le_antisymm (ht_inv_le z) (by simpa using ht_inv_le z⁻¹)

/-- `(a + 2) (b + 2) ≤ 2 ^ (h + h')` from `a + 2 ≤ 2 ^ h` and `b + 2 ≤ 2 ^ h'`. -/
private theorem add_two_mul_add_two_le {a b h h' : ℕ} (ha : a + 2 ≤ 2 ^ h) (hb : b + 2 ≤ 2 ^ h') :
    (a + 2) * (b + 2) ≤ 2 ^ (h + h') := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

/-- **Products**: `ht (x y) ≤ ht x + ht y`. -/
theorem ht_mul_le (x y : ℚ) : ht (x * y) ≤ ht x + ht y := by
  set a := max x.num.natAbs x.den
  set b := max y.num.natAbs y.den
  have ha : a + 2 ≤ 2 ^ ht x := max_add_two_le_two_pow_ht x
  have hb : b + 2 ≤ 2 ^ ht y := max_add_two_le_two_pow_ht y
  refine ht_le_of_le (N := a * b) ?_ ?_ ?_
  · exact (Rat.natAbs_num_mul_le x y).trans (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
  · exact (Rat.den_mul_le x y).trans (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))
  · refine le_trans ?_ (add_two_mul_add_two_le ha hb)
    nlinarith

/-- **Quotients**: `ht (x / y) ≤ ht x + ht y`. -/
theorem ht_div_le (x y : ℚ) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← ht_inv y]
  exact ht_mul_le x y⁻¹

/-- **Sums**: `ht (x + y) ≤ ht x + ht y + 1`. -/
theorem ht_add_le (x y : ℚ) : ht (x + y) ≤ ht x + ht y + 1 := by
  set a := max x.num.natAbs x.den
  set b := max y.num.natAbs y.den
  have ha : a + 2 ≤ 2 ^ ht x := max_add_two_le_two_pow_ht x
  have hb : b + 2 ≤ 2 ^ ht y := max_add_two_le_two_pow_ht y
  refine ht_le_of_le (N := 2 * (a * b)) ?_ ?_ ?_
  · refine (Rat.natAbs_num_add_le x y).trans ?_
    have h₁ : x.num.natAbs * y.den ≤ a * b :=
      Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    have h₂ : y.num.natAbs * x.den ≤ a * b := by
      rw [mul_comm a b]
      exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    omega
  · have h₁ : x.den * y.den ≤ a * b := Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _)
    have := Rat.den_add_le x y
    omega
  · have h := add_two_mul_add_two_le ha hb
    rw [pow_succ]
    nlinarith

/-- **Differences**: `ht (x - y) ≤ ht x + ht y + 1`. -/
theorem ht_sub_le (x y : ℚ) : ht (x - y) ≤ ht x + ht y + 1 := by
  rw [sub_eq_add_neg, ← ht_neg y]
  exact ht_add_le x (-y)

/-- `ht z` for an integer `z`. -/
theorem ht_intCast (z : ℤ) : ht (z : ℚ) = Nat.clog 2 (max z.natAbs 1 + 2) := by
  rw [ht, Rat.num_intCast, Rat.den_intCast]

/-- An integer of absolute value at most `2 ^ e` has height at most `e + 2`. -/
theorem ht_intCast_le_of_natAbs_le {z : ℤ} {e : ℕ} (hz : z.natAbs ≤ 2 ^ e) :
    ht (z : ℚ) ≤ e + 2 :=
  ht_le_of_le_two_pow (by rwa [Rat.num_intCast]) (by rw [Rat.den_intCast]; exact Nat.one_le_two_pow)

/-- An integer of height at most `h` has absolute value at most `2 ^ h`. -/
theorem natAbs_le_two_pow_of_ht_le {z : ℤ} {h : ℕ} (hz : ht (z : ℚ) ≤ h) : z.natAbs ≤ 2 ^ h := by
  have := natAbs_num_le_two_pow_ht (z : ℚ)
  rw [Rat.num_intCast] at this
  exact this.trans (Nat.pow_le_pow_right (by norm_num) hz)

/-- A natural number of height at most `h` is at most `2 ^ h`. -/
theorem le_two_pow_of_ht_natCast_le {d h : ℕ} (hd : ht (d : ℚ) ≤ h) : d ≤ 2 ^ h := by
  have := natAbs_le_two_pow_of_ht_le (z := (d : ℤ)) (by exact_mod_cast hd)
  simpa using this

/-- A natural number at most `2 ^ e` has height at most `e + 2`. -/
theorem ht_natCast_le_of_le {d e : ℕ} (hd : d ≤ 2 ^ e) : ht (d : ℚ) ≤ e + 2 := by
  have := ht_intCast_le_of_natAbs_le (z := (d : ℤ)) (e := e) (by simpa using hd)
  exact_mod_cast this

/-- A finite sum times the product of the denominators is an integer of absolute value at most
`#s · Π max(|pᵢ|, qᵢ)`. -/
private theorem exists_sum_mul_prod_den {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ) :
    ∃ N : ℤ, (∑ i ∈ s, f i) * ∏ i ∈ s, ((f i).den : ℚ) = N ∧
      N.natAbs ≤ s.card * ∏ i ∈ s, max (f i).num.natAbs (f i).den := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨N, hN, hNle⟩ := ih
    refine ⟨(f a).num * ∏ i ∈ s, ((f i).den : ℤ) + N * (f a).den, ?_, ?_⟩
    · rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hfa : f a * ((f a).den : ℚ) = (f a).num := Rat.mul_den_eq_num (f a)
      calc (f a + ∑ i ∈ s, f i) * (((f a).den : ℚ) * ∏ i ∈ s, ((f i).den : ℚ))
          = (f a * ((f a).den : ℚ)) * ∏ i ∈ s, ((f i).den : ℚ) +
              ((∑ i ∈ s, f i) * ∏ i ∈ s, ((f i).den : ℚ)) * (f a).den := by ring
        _ = _ := by rw [hfa, hN]; push_cast; ring
    · set P := ∏ i ∈ s, max (f i).num.natAbs (f i).den
      set M := max (f a).num.natAbs (f a).den
      have hprod : (∏ i ∈ s, ((f i).den : ℤ)).natAbs ≤ P := by
        rw [Int.natAbs_prod]
        exact Finset.prod_le_prod fun i _ => by simp
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
      calc ((f a).num * ∏ i ∈ s, ((f i).den : ℤ) + N * (f a).den).natAbs
          ≤ (f a).num.natAbs * (∏ i ∈ s, ((f i).den : ℤ)).natAbs + N.natAbs * (f a).den := by
            refine (Int.natAbs_add_le _ _).trans ?_
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
        _ ≤ M * P + (s.card * P) * M :=
            Nat.add_le_add (Nat.mul_le_mul (le_max_left _ _) hprod)
              (Nat.mul_le_mul hNle (le_max_right _ _))
        _ = (s.card + 1) * (M * P) := by ring

/-- `Π aᵢ + 2 ≤ Π (aᵢ + 2)` over a nonempty finite set. -/
private theorem prod_add_two_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (a : ι → ℕ) :
    ∏ i ∈ s, a i + 2 ≤ ∏ i ∈ s, (a i + 2) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    nlinarith [Nat.zero_le (a i), Nat.zero_le (∏ j ∈ s, a j)]

/-- **Sums of `k` terms**: over a nonempty finite set of `k` indices,
`ht (Σ xᵢ) ≤ Σ ht xᵢ + ⌈log₂ k⌉`. -/
theorem ht_sum_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℚ) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ht (f i) + Nat.clog 2 s.card := by
  classical
  obtain ⟨N, hN, hNle⟩ := exists_sum_mul_prod_den s f
  set P := ∏ i ∈ s, max (f i).num.natAbs (f i).den
  set D : ℤ := ∏ i ∈ s, ((f i).den : ℤ)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (f i).den_nz
  have hk : 1 ≤ s.card := Finset.card_pos.2 hs
  have heq : ∑ i ∈ s, f i = Rat.divInt N D := by
    rw [Rat.divInt_eq_div, ← hN]
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    have : (D : ℚ) = ∏ i ∈ s, ((f i).den : ℚ) := by simp [D]
    rw [← this, mul_div_cancel_right₀ _ hD']
  have hDle : D.natAbs ≤ P := by
    rw [Int.natAbs_prod]
    exact Finset.prod_le_prod fun i _ => by simp
  refine ht_le_of_le (N := s.card * P) ?_ ?_ ?_
  · rw [heq]
    exact (Rat.natAbs_num_divInt_le N D hD).trans hNle
  · rw [heq]
    exact (Rat.den_divInt_le N D hD).trans (hDle.trans (Nat.le_mul_of_pos_left _ hk))
  · have h₁ : P + 2 ≤ ∏ i ∈ s, (max (f i).num.natAbs (f i).den + 2) := prod_add_two_le hs _
    have h₂ : ∏ i ∈ s, (max (f i).num.natAbs (f i).den + 2) ≤ 2 ^ ∑ i ∈ s, ht (f i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun i _ => max_add_two_le_two_pow_ht (f i)
    have h₃ : s.card ≤ 2 ^ Nat.clog 2 s.card := Nat.le_pow_clog (by norm_num) _
    rw [pow_add, Nat.mul_comm (2 ^ ∑ i ∈ s, ht (f i))]
    calc s.card * P + 2 ≤ s.card * (P + 2) := by nlinarith
      _ ≤ 2 ^ Nat.clog 2 s.card * 2 ^ ∑ i ∈ s, ht (f i) :=
        Nat.mul_le_mul h₃ (h₁.trans h₂)

/-- `⌈log₂ k⌉ ≤ k`. -/
private theorem clog_two_le_self (k : ℕ) : Nat.clog 2 k ≤ k :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- **Sums of `k` terms, linear form**: if every term has height at most `h`, then
`ht (Σ xᵢ) ≤ k (h + 1) + 2` (the `+ 2` only matters for the empty sum, of height `2`). -/
theorem ht_sum_le_of_le {ι : Type*} {s : Finset ι} {f : ι → ℚ} {h : ℕ}
    (hf : ∀ i ∈ s, ht (f i) ≤ h) : ht (∑ i ∈ s, f i) ≤ s.card * (h + 1) + 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · refine (ht_sum_le hs f).trans ?_
    have h₁ : ∑ i ∈ s, ht (f i) ≤ s.card * h := by
      simpa using Finset.sum_le_sum hf
    have h₂ := clog_two_le_self s.card
    nlinarith

end Height

/-! ### Lemma 1: clearing denominators -/

section Denominators

variable {n k : ℕ}

/-- The least common multiple of the entry denominators is at most their product. -/
theorem famDen_le_prod_den (P : Fin k → Vec n) :
    famDen P ≤ ∏ p : Fin k × Fin n, (P p.1 p.2).den :=
  Nat.le_of_dvd (Finset.prod_pos fun p _ => (P p.1 p.2).den_pos)
    (Finset.lcm_dvd fun _ hp =>
      Finset.dvd_prod_of_mem (fun p : Fin k × Fin n => (P p.1 p.2).den) hp)

/-- **Common denominator** (Lemma 1: "a common denominator `q` satisfies `log₂ q ≤ m H`"): for a
family of `k` vectors of length `n` with entries of height at most `H`,
`famDen P ≤ 2 ^ (k n H)`. -/
theorem famDen_le_two_pow {P : Fin k → Vec n} {H : ℕ} (hP : ∀ i j, ht (P i j) ≤ H) :
    famDen P ≤ 2 ^ (k * n * H) := by
  refine (famDen_le_prod_den P).trans ?_
  calc ∏ p : Fin k × Fin n, (P p.1 p.2).den ≤ ∏ _p : Fin k × Fin n, 2 ^ H :=
        Finset.prod_le_prod fun _ _ =>
          (den_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) (hP _ _))
    _ = 2 ^ (k * n * H) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, ← pow_mul, Nat.mul_comm H]

/-- The height of the common denominator: `ht (famDen P) ≤ k n H + 2`. -/
theorem ht_famDen_le {P : Fin k → Vec n} {H : ℕ} (hP : ∀ i j, ht (P i j) ≤ H) :
    ht (famDen P : ℚ) ≤ k * n * H + 2 :=
  ht_natCast_le_of_le (famDen_le_two_pow hP)

/-- **Cleared entries**: `|famRows P i j| ≤ 2 ^ ((k n + 1) H)`. -/
theorem natAbs_famRows_le {P : Fin k → Vec n} {H : ℕ} (hP : ∀ i j, ht (P i j) ≤ H)
    (i : Fin k) (j : Fin n) : (famRows P i j).natAbs ≤ 2 ^ ((k * n + 1) * H) := by
  have h₁ : (famRows P i j).natAbs = (famDen P / (P i j).den) * (P i j).num.natAbs := by
    rw [famRows, Int.natAbs_mul, Int.natAbs_natCast]
  rw [h₁, add_mul, one_mul, pow_add]
  exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans (famDen_le_two_pow hP))
    ((natAbs_num_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) (hP i j)))

/-- **Cleared entries**: `ht (famRows P i j) ≤ (k n + 1) H + 2`. -/
theorem ht_famRows_le {P : Fin k → Vec n} {H : ℕ} (hP : ∀ i j, ht (P i j) ≤ H)
    (i : Fin k) (j : Fin n) : ht (famRows P i j : ℚ) ≤ (k * n + 1) * H + 2 :=
  ht_intCast_le_of_natAbs_le (natAbs_famRows_le hP i j)

/-- **Cleared entries, Lemma 1 form**: if the family has at most `m` entries (`k n ≤ m`), each of
height at most `H`, the cleared entries have height at most `2 m (H + 1)`. -/
theorem ht_famRows_le_poly {P : Fin k → Vec n} {m H : ℕ} (hm : k * n ≤ m)
    (hP : ∀ i j, ht (P i j) ≤ H) (i : Fin k) (j : Fin n) :
    ht (famRows P i j : ℚ) ≤ 2 * m * (H + 1) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Fin.pos j).ne'
  have hm₁ : 1 ≤ m := le_trans (Nat.mul_le_mul hk hn) hm
  refine (ht_famRows_le hP i j).trans ?_
  have : (k * n + 1) * H ≤ (m + 1) * H := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- A family given by the entries of a list satisfies the height hypothesis of its members. -/
private theorem ht_get_le_of_forall_mem {B : List (Vec n)} {H : ℕ} (hB : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (i : Fin B.length) (j : Fin n) : ht (B.get i j) ≤ H :=
  hB _ (List.get_mem B i) j

/-- **Common denominator of a list** (Lemma 1): `commonDen B ≤ 2 ^ (k n H)` for `k = B.length`
vectors with entries of height at most `H`. -/
theorem commonDen_le_two_pow {B : List (Vec n)} {H : ℕ} (hB : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) :
    commonDen B ≤ 2 ^ (B.length * n * H) :=
  famDen_le_two_pow (ht_get_le_of_forall_mem hB)

/-- **Common denominator of a list**: `ht (commonDen B) ≤ k n H + 2`. -/
theorem ht_commonDen_le {B : List (Vec n)} {H : ℕ} (hB : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) :
    ht (commonDen B : ℚ) ≤ B.length * n * H + 2 :=
  ht_famDen_le (ht_get_le_of_forall_mem hB)

/-- **Common denominator of a list, Lemma 1 form**: for at most `m ≥ 1` entries of height at most
`H`, `ht (commonDen B) ≤ 2 m (H + 1)`. -/
theorem ht_commonDen_le_poly {B : List (Vec n)} {m H : ℕ} (hm : B.length * n ≤ m) (hm₀ : 0 < m)
    (hB : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) : ht (commonDen B : ℚ) ≤ 2 * m * (H + 1) := by
  refine (ht_commonDen_le hB).trans ?_
  have : B.length * n * H ≤ m * H := Nat.mul_le_mul_right _ hm
  nlinarith

/-- **Cleared list entries** (Lemma 1): `|intRows B i j| ≤ 2 ^ ((k n + 1) H)`. -/
theorem natAbs_intRows_le {B : List (Vec n)} {H : ℕ} (hB : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (i : Fin B.length) (j : Fin n) : (intRows B i j).natAbs ≤ 2 ^ ((B.length * n + 1) * H) :=
  natAbs_famRows_le (ht_get_le_of_forall_mem hB) i j

/-- **Cleared list entries** (Lemma 1): `ht (intRows B i j) ≤ (k n + 1) H + 2`. -/
theorem ht_intRows_le {B : List (Vec n)} {H : ℕ} (hB : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (i : Fin B.length) (j : Fin n) : ht (intRows B i j : ℚ) ≤ (B.length * n + 1) * H + 2 :=
  ht_famRows_le (ht_get_le_of_forall_mem hB) i j

/-- **Cleared list entries, Lemma 1 form**: `ht (intRows B i j) ≤ 2 m (H + 1)`. -/
theorem ht_intRows_le_poly {B : List (Vec n)} {m H : ℕ} (hm : B.length * n ≤ m)
    (hB : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i : Fin B.length) (j : Fin n) :
    ht (intRows B i j : ℚ) ≤ 2 * m * (H + 1) :=
  ht_famRows_le_poly hm (ht_get_le_of_forall_mem hB) i j

end Denominators

/-! ### Lemma 1: Hermite normal forms, integral bases and integral kernels -/

section Hermite

variable (O : HNFOracle) {n : ℕ}

/-- `k · k! ≤ 2 ^ (k k)`. -/
private theorem mul_factorial_le_two_pow (k : ℕ) : k * k.factorial ≤ 2 ^ (k * k) :=
  (mul_factorial_le_pow k).trans (by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k)

/-- `k · k! · (2 ^ e) ^ k ≤ 2 ^ (k k + k e)`, in `ℤ`. -/
private theorem mul_factorial_mul_pow_le {k e : ℕ} :
    (k : ℤ) * (k.factorial : ℤ) * max ((2 : ℤ) ^ e) 1 ^ k ≤ ((2 ^ (k * k + k * e) : ℕ) : ℤ) := by
  rw [max_eq_left (one_le_pow₀ (by norm_num)), ← pow_mul, pow_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.mul_comm e k]
  push_cast
  gcongr
  exact_mod_cast mul_factorial_le_two_pow k

/-- **Hermite multiplier entries** (Lemma 1, through `abs_toHermiteOracle_le`): for an integer
`k × m'` matrix with entries at most `2 ^ e` in absolute value, the multiplier `U` of
`O.toHermiteOracle` has entries at most `2 ^ (k k + k e)`. -/
theorem natAbs_toHermiteOracle_fst_le {k m' : ℕ} (A : Matrix (Fin k) (Fin m') ℤ) {e : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ e) (i l : Fin k) :
    ((O.toHermiteOracle.run A).1 i l).natAbs ≤ 2 ^ (k * k + k * e) := by
  have hA' : ∀ i j, |A i j| ≤ (2 : ℤ) ^ e := fun i j => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hA i j
  have h := (O.abs_toHermiteOracle_le A hA').1 i l
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h.trans mul_factorial_mul_pow_le

/-- **Echelon entries** (Lemma 1): the echelon form `U A` of `O.toHermiteOracle` has entries at
most `2 ^ (k k + k e)` when those of `A` are at most `2 ^ e`. -/
theorem natAbs_toHermiteOracle_mul_le {k m' : ℕ} (A : Matrix (Fin k) (Fin m') ℤ) {e : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ e) (i : Fin k) (j : Fin m') :
    (((O.toHermiteOracle.run A).1 * A) i j).natAbs ≤ 2 ^ (k * k + k * e) := by
  have hA' : ∀ i j, |A i j| ≤ (2 : ℤ) ^ e := fun i j => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hA i j
  have h := (O.abs_toHermiteOracle_le A hA').2 i j
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h.trans mul_factorial_mul_pow_le

/-- The quotient of an integer of absolute value at most `2 ^ e` by a positive natural number at
most `2 ^ e` has height at most `e + 2`. -/
theorem ht_intCast_div_natCast_le {N : ℤ} {d e : ℕ} (hN : N.natAbs ≤ 2 ^ e) (hd₀ : 0 < d)
    (hd : d ≤ 2 ^ e) : ht ((N : ℚ) / (d : ℚ)) ≤ e + 2 := by
  refine ht_le_of_le_two_pow ?_ ?_
  · refine (Rat.natAbs_num_div_le _ _).trans ?_
    rw [Rat.num_intCast, Rat.den_natCast, mul_one]
    exact hN
  · refine (Rat.den_div_le _ _).trans ?_
    rw [Rat.den_intCast, Rat.num_natCast, Int.natAbs_natCast, one_mul, max_eq_left hd₀]
    exact hd

/-- The integral basis has at most as many vectors as the generating list. -/
theorem length_spanBasis_le (H : HermiteOracle) (B : List (Vec n)) :
    (spanBasis H B).length ≤ B.length := by
  rw [spanBasis, List.length_ofFn]
  exact H.rank_le _

/-- **Integral basis heights** (Lemma 1): for `k = B.length` vectors with entries of height at
most `H`, every entry of `spanBasis O.toHermiteOracle B` has height at most
`k k + k (k n + 1) H + 2`. -/
theorem ht_spanBasis_le {B : List (Vec n)} {H : ℕ} (hB : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    {x : Vec n} (hx : x ∈ spanBasis O.toHermiteOracle B) (j : Fin n) :
    ht (x j) ≤ B.length * B.length + B.length * ((B.length * n + 1) * H) + 2 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  refine ht_intCast_div_natCast_le ?_ (commonDen_pos B) ?_
  · exact natAbs_toHermiteOracle_mul_le O (intRows B) (natAbs_intRows_le hB) _ j
  · refine (commonDen_le_two_pow hB).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have : B.length * n * H ≤ B.length * ((B.length * n + 1) * H) := by
      rcases Nat.eq_zero_or_pos B.length with h₀ | h₀
      · rw [h₀]
        simp
      · calc B.length * n * H ≤ (B.length * n + 1) * H := Nat.mul_le_mul_right _ (Nat.le_succ _)
          _ ≤ B.length * ((B.length * n + 1) * H) := Nat.le_mul_of_pos_left _ h₀
    omega

/-- **Integral basis heights, Lemma 1 form**: if `B` has at most `m` entries (`k n ≤ m`), each of
height at most `H`, every entry of `spanBasis O.toHermiteOracle B` has height at most
`3 m² (H + 1)`. -/
theorem ht_spanBasis_le_poly {B : List (Vec n)} {m H : ℕ} (hm : B.length * n ≤ m)
    (hB : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) {x : Vec n} (hx : x ∈ spanBasis O.toHermiteOracle B)
    (j : Fin n) : ht (x j) ≤ 3 * m ^ 2 * (H + 1) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Fin.pos j).ne'
  have hk : 1 ≤ B.length :=
    (List.length_pos_of_mem hx).trans_le (length_spanBasis_le _ B)
  have hkm : B.length ≤ m := le_trans (Nat.le_mul_of_pos_right _ hn) hm
  have hm₁ : 1 ≤ m := hk.trans hkm
  refine (ht_spanBasis_le O hB hx j).trans ?_
  have h₁ : B.length * B.length ≤ m * m := Nat.mul_le_mul hkm hkm
  have h₂ : B.length * ((B.length * n + 1) * H) ≤ m * ((m + 1) * H) :=
    Nat.mul_le_mul hkm (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm))
  have h₃ : m * H ≤ m * m * H := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hm₁)
  have h₄ : 1 ≤ m * m := Nat.mul_le_mul hm₁ hm₁
  nlinarith

/-- **Integral kernel heights** (Lemma 1): for an integer `k × m'` matrix with entries of height at
most `H`, the kernel rows of `O.toHermiteOracle` (rows of its multiplier) have entries of height at
most `k k + k H + 2`. -/
theorem ht_intKernel_le {k m' : ℕ} (A : Matrix (Fin k) (Fin m') ℤ) {H : ℕ}
    (hA : ∀ i j, ht (A i j : ℚ) ≤ H) {u : Fin k → ℤ} (hu : u ∈ intKernel O.toHermiteOracle A)
    (l : Fin k) : ht (u l : ℚ) ≤ k * k + k * H + 2 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
  exact ht_intCast_le_of_natAbs_le
    (natAbs_toHermiteOracle_fst_le O A (fun i j => natAbs_le_two_pow_of_ht_le (hA i j)) _ l)

/-- **Integral kernel heights, Lemma 1 form**: for `k ≤ m` rows of entries of height at most `H`,
the kernel rows have entries of height at most `3 m² (H + 1)`. -/
theorem ht_intKernel_le_poly {k m' : ℕ} (A : Matrix (Fin k) (Fin m') ℤ) {m H : ℕ} (hk : k ≤ m)
    (hA : ∀ i j, ht (A i j : ℚ) ≤ H) {u : Fin k → ℤ} (hu : u ∈ intKernel O.toHermiteOracle A)
    (l : Fin k) : ht (u l : ℚ) ≤ 3 * m ^ 2 * (H + 1) := by
  have hk₁ : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Fin.pos l).ne'
  have hm₁ : 1 ≤ m := hk₁.trans hk
  refine (ht_intKernel_le O A hA hu l).trans ?_
  have h₁ : k * k ≤ m * m := Nat.mul_le_mul hk hk
  have h₂ : k * H ≤ m * H := Nat.mul_le_mul_right _ hk
  have h₃ : m * H ≤ m * m * H := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hm₁)
  have h₄ : 1 ≤ m * m := Nat.mul_le_mul hm₁ hm₁
  nlinarith

end Hermite

/-! ### Lemma 1: the Gram form and orthogonal projections -/

section Projections

variable {n : ℕ}

/-- The Gram form as a double sum. -/
theorem form_eq_sum (G : Matrix (Fin n) (Fin n) ℚ) (x y : Vec n) :
    form G x y = ∑ p : Fin n × Fin n, x p.1 * G p.1 p.2 * y p.2 := by
  rw [Fintype.sum_prod_type' (fun i j => x i * G i j * y j)]
  simp only [form, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- **Heights of the Gram form**: if the entries of `G`, `x`, `y` have height at most `H`, then
`ht (xᵀ G y) ≤ n² (3 H + 1) + 2`. -/
theorem ht_form_le {G : Matrix (Fin n) (Fin n) ℚ} {x y : Vec n} {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hx : ∀ i, ht (x i) ≤ H) (hy : ∀ i, ht (y i) ≤ H) :
    ht (form G x y) ≤ n * n * (3 * H + 1) + 2 := by
  rw [form_eq_sum]
  have h := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin n × Fin n)))
    (f := fun p : Fin n × Fin n => x p.1 * G p.1 p.2 * y p.2) (h := 3 * H) fun p _ => by
      have h₁ := ht_mul_le (x p.1 * G p.1 p.2) (y p.2)
      have h₂ := ht_mul_le (x p.1) (G p.1 p.2)
      have := hx p.1
      have := hG p.1 p.2
      have := hy p.2
      omega
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using h

/-- **Heights of the Gram form, Lemma 1 form**: if `G` has at most `m ≥ 1` entries (`n² ≤ m`) and
all entries of `G`, `x`, `y` have height at most `H`, then `ht (xᵀ G y) ≤ 3 m (H + 1)`. -/
theorem ht_form_le_poly {G : Matrix (Fin n) (Fin n) ℚ} {x y : Vec n} {m H : ℕ} (hm : n * n ≤ m)
    (hm₀ : 0 < m) (hG : ∀ i j, ht (G i j) ≤ H) (hx : ∀ i, ht (x i) ≤ H)
    (hy : ∀ i, ht (y i) ≤ H) : ht (form G x y) ≤ 3 * m * (H + 1) := by
  refine (ht_form_le hG hx hy).trans ?_
  have : n * n * (3 * H + 1) ≤ m * (3 * H + 1) := Nat.mul_le_mul_right _ hm
  nlinarith

/-- **Projection coefficients** (Lemma 1, through cslib-frontier's `ratSolve_entry_bounds` and
`size_stageEntryBound_le`): if the Gram table and the right-hand side of the normal equations
have entries of height at most `F`, every coefficient returned by the Bareiss solver has height at
most `(r + 1) (r + (r + 2) F + 3) + 3`, `r = V.length`. -/
theorem ht_projCoeffs_le {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Vec n)} {x : Vec n} {F : ℕ}
    (hVV : ∀ v ∈ V, ∀ u ∈ V, ht (form G v u) ≤ F) (hVx : ∀ v ∈ V, ht (form G v x) ≤ F)
    {q : ℚ} (hq : q ∈ projCoeffs G V x) :
    ht q ≤ (V.length + 1) * (V.length + (V.length + 2) * F + 3) + 3 := by
  have hb := Cslib.LinearAlgebra.ratSolve_entry_bounds ⟨gramTable G V, rhsList G V x⟩ (b := F)
    (fun i j => by
      have h := hVV _ (List.get_mem V i) _ (List.get_mem V j)
      change ((gramTable G V).toMatrix i j).num.natAbs ≤ 2 ^ F ∧
        ((gramTable G V).toMatrix i j).den ≤ 2 ^ F
      rw [gramTable_toMatrix_apply]
      exact ⟨(natAbs_num_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) h),
        (den_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) h)⟩)
    (fun i => by
      have h := hVx _ (List.get_mem V i)
      change ((rhsList G V x).getD i 0).num.natAbs ≤ 2 ^ F ∧ ((rhsList G V x).getD i 0).den ≤ 2 ^ F
      rw [rhsList_getD]
      exact ⟨(natAbs_num_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) h),
        (den_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) h)⟩)
  rw [projCoeffs] at hq
  rcases hsol : (Cslib.LinearAlgebra.ratSolve ⟨gramTable G V, rhsList G V x⟩).solution with
    _ | c
  · rw [hsol] at hq
    exact absurd hq List.not_mem_nil
  · rw [hsol] at hq
    obtain ⟨h₁, h₂⟩ := hb c hsol q hq
    have h₁' : q.num.natAbs ≤
        Cslib.LinearAlgebra.stageEntryBound V.length (V.length + 1) (2 ^ ((V.length + 2) * F)) :=
      h₁
    have h₂' : q.den ≤
        Cslib.LinearAlgebra.stageEntryBound V.length (V.length + 1) (2 ^ ((V.length + 2) * F)) :=
      h₂
    refine (ht_le_size_add_one h₁' h₂').trans ?_
    have hs := Cslib.LinearAlgebra.size_stageEntryBound_le V.length (V.length + 1)
      (2 ^ ((V.length + 2) * F))
    rw [Nat.min_eq_left (Nat.le_succ _)] at hs
    have hs₁ : (V.length + 1).size ≤ V.length + 1 := Nat.size_le_self _
    have hs₂ : (2 ^ ((V.length + 2) * F) + 1).size ≤ (V.length + 2) * F + 2 := by
      refine Nat.size_le.2 ?_
      have := Nat.one_le_two_pow (n := (V.length + 2) * F)
      rw [pow_add]
      omega
    have : (V.length + 1) * ((V.length + 1).size + (2 ^ ((V.length + 2) * F) + 1).size) ≤
        (V.length + 1) * (V.length + (V.length + 2) * F + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- The coefficients, read with default `0` as in `projF`. -/
theorem ht_getD_projCoeffs_le {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Vec n)} {x : Vec n}
    {F : ℕ} (hVV : ∀ v ∈ V, ∀ u ∈ V, ht (form G v u) ≤ F) (hVx : ∀ v ∈ V, ht (form G v x) ≤ F)
    (i : ℕ) : ht ((projCoeffs G V x).getD i 0) ≤
      (V.length + 1) * (V.length + (V.length + 2) * F + 3) + 3 := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : (projCoeffs G V x)[i]? with _ | q
  · rw [Option.getD_none, ht_zero]
    omega
  · exact ht_projCoeffs_le hVV hVx (List.mem_of_getElem? h)

/-- The entries of `projF`. -/
theorem projF_apply (G : Matrix (Fin n) (Fin n) ℚ) (V : List (Vec n)) (x : Vec n) (j : Fin n) :
    projF G V x j = ∑ i : Fin V.length, (projCoeffs G V x).getD i 0 * V.get i j := by
  rw [projF, Finset.sum_apply]
  rfl

/-- **Projection heights** (Lemma 1): with `F` bounding the heights of the Gram table and of the
right-hand side, and `H` those of the entries of `V`, every entry of `projF G V x` has height at
most `r ((r + 1) (r + (r + 2) F + 3) + H + 4) + 2`, `r = V.length`. -/
theorem ht_projF_le {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Vec n)} {x : Vec n} {H F : ℕ}
    (hV : ∀ v ∈ V, ∀ j, ht (v j) ≤ H) (hVV : ∀ v ∈ V, ∀ u ∈ V, ht (form G v u) ≤ F)
    (hVx : ∀ v ∈ V, ht (form G v x) ≤ F) (j : Fin n) :
    ht (projF G V x j) ≤
      V.length * ((V.length + 1) * (V.length + (V.length + 2) * F + 3) + H + 4) + 2 := by
  rw [projF_apply]
  have h := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin V.length)))
    (f := fun i : Fin V.length => (projCoeffs G V x).getD i 0 * V.get i j)
    (h := (V.length + 1) * (V.length + (V.length + 2) * F + 3) + 3 + H) fun i _ => by
      have h₁ := ht_mul_le ((projCoeffs G V x).getD i 0) (V.get i j)
      have h₂ := ht_getD_projCoeffs_le hVV hVx i
      have h₃ := hV _ (List.get_mem V i) j
      omega
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- **Projection heights** (Lemma 1): every entry of `projAwayF G V x = x - projF G V x` has height
at most `H + r ((r + 1) (r + (r + 2) F + 3) + H + 4) + 3`. -/
theorem ht_projAwayF_le {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Vec n)} {x : Vec n} {H F : ℕ}
    (hV : ∀ v ∈ V, ∀ j, ht (v j) ≤ H) (hx : ∀ j, ht (x j) ≤ H)
    (hVV : ∀ v ∈ V, ∀ u ∈ V, ht (form G v u) ≤ F) (hVx : ∀ v ∈ V, ht (form G v x) ≤ F)
    (j : Fin n) :
    ht (projAwayF G V x j) ≤
      H + V.length * ((V.length + 1) * (V.length + (V.length + 2) * F + 3) + H + 4) + 3 := by
  have h₁ := ht_sub_le (x j) (projF G V x j)
  have h₂ := ht_projF_le hV hVV hVx j
  have h₃ := hx j
  change ht (x j - projF G V x j) ≤ _
  omega

/-- The polynomial estimate behind `ht_getD_projCoeffs_le_poly`. -/
private theorem projCoeffs_poly_aux {m H : ℕ} (hm : 1 ≤ m) :
    (m + 1) * (m + (m + 2) * (3 * m * (H + 1)) + 3) + 3 ≤ 29 * m ^ 3 * (H + 1) := by
  have e₁ : m ≤ m ^ 2 := by nlinarith
  have e₂ : m ^ 2 ≤ m ^ 3 := by nlinarith
  have f₁ : m ^ 3 ≤ m ^ 3 * (H + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos H)
  have f₂ : m ^ 2 * (H + 1) ≤ m ^ 3 * (H + 1) := Nat.mul_le_mul_right _ e₂
  have f₃ : m * (H + 1) ≤ m ^ 3 * (H + 1) := Nat.mul_le_mul_right _ (e₁.trans e₂)
  have f₄ : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm
  have hL : (m + 1) * (m + (m + 2) * (3 * m * (H + 1)) + 3) + 3 =
      3 * (m ^ 3 * (H + 1)) + 9 * (m ^ 2 * (H + 1)) + 6 * (m * (H + 1)) + m ^ 2 + 4 * m + 6 := by
    ring
  rw [hL, show 29 * m ^ 3 * (H + 1) = 29 * (m ^ 3 * (H + 1)) by ring]
  omega

/-- **Projection coefficients, Lemma 1 form**: if `n² ≤ m`, `r ≤ m` for `r = V.length`, `m ≥ 1`,
and all entries of `G`, `V`, `x` have height at most `H`, every coefficient computed by `projCoeffs`
has height at most `29 m³ (H + 1)`. (The hypothesis `r ≤ m` follows from `r n ≤ m` when `n ≥ 1`;
for `n = 0` the coefficients exist although `V` has no entries.) -/
theorem ht_getD_projCoeffs_le_poly {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Vec n)} {x : Vec n}
    {m H : ℕ} (hn : n * n ≤ m) (hm₀ : 0 < m) (hr : V.length ≤ m) (hG : ∀ i j, ht (G i j) ≤ H)
    (hVH : ∀ v ∈ V, ∀ j, ht (v j) ≤ H) (hx : ∀ j, ht (x j) ≤ H) (i : ℕ) :
    ht ((projCoeffs G V x).getD i 0) ≤ 29 * m ^ 3 * (H + 1) := by
  have hF : ∀ v ∈ V, ∀ u ∈ V, ht (form G v u) ≤ 3 * m * (H + 1) := fun v hv u hu =>
    ht_form_le_poly hn hm₀ hG (hVH v hv) (hVH u hu)
  have hFx : ∀ v ∈ V, ht (form G v x) ≤ 3 * m * (H + 1) := fun v hv =>
    ht_form_le_poly hn hm₀ hG (hVH v hv) hx
  refine (ht_getD_projCoeffs_le hF hFx i).trans (le_trans ?_ (projCoeffs_poly_aux (H := H) hm₀))
  gcongr

/-- The polynomial estimate behind `ht_projF_le_poly`. -/
private theorem projF_poly_aux {m H : ℕ} (hm : 1 ≤ m) :
    m * ((m + 1) * (m + (m + 2) * (3 * m * (H + 1)) + 3) + H + 4) + 2 ≤
      32 * m ^ 4 * (H + 1) := by
  have e₁ : m ≤ m ^ 2 := by nlinarith
  have e₂ : m ^ 2 ≤ m ^ 3 := by nlinarith
  have e₃ : m ^ 3 ≤ m ^ 4 := by nlinarith
  have f₁ : m ^ 4 ≤ m ^ 4 * (H + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos H)
  have f₂ : m ^ 3 * (H + 1) ≤ m ^ 4 * (H + 1) := Nat.mul_le_mul_right _ e₃
  have f₃ : m ^ 2 * (H + 1) ≤ m ^ 4 * (H + 1) := Nat.mul_le_mul_right _ (e₂.trans e₃)
  have f₄ : m * (H + 1) ≤ m ^ 4 * (H + 1) := Nat.mul_le_mul_right _ (e₁.trans (e₂.trans e₃))
  have f₅ : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ hm
  have hL : m * ((m + 1) * (m + (m + 2) * (3 * m * (H + 1)) + 3) + H + 4) + 2 =
      3 * (m ^ 4 * (H + 1)) + 9 * (m ^ 3 * (H + 1)) + 6 * (m ^ 2 * (H + 1)) + m ^ 3 +
        4 * m ^ 2 + 6 * m + m * (H + 1) + 2 := by
    ring
  rw [hL, show 32 * m ^ 4 * (H + 1) = 32 * (m ^ 4 * (H + 1)) by ring]
  omega

/-- **Projection heights, Lemma 1 form**: if `G` has at most `m` entries (`n² ≤ m`), `V` has at
most `m` entries (`r n ≤ m`), and all entries of `G`, `V`, `x` have height at most `H`, every entry
of `projF G V x` has height at most `32 m⁴ (H + 1)`. -/
theorem ht_projF_le_poly {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Vec n)} {x : Vec n}
    {m H : ℕ} (hn : n * n ≤ m) (hV : V.length * n ≤ m) (hG : ∀ i j, ht (G i j) ≤ H)
    (hVH : ∀ v ∈ V, ∀ j, ht (v j) ≤ H) (hx : ∀ j, ht (x j) ≤ H) (j : Fin n) :
    ht (projF G V x j) ≤ 32 * m ^ 4 * (H + 1) := by
  have hn₁ : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Fin.pos j).ne'
  have hm₁ : 1 ≤ m := le_trans (Nat.mul_le_mul hn₁ hn₁) hn
  have hr : V.length ≤ m := le_trans (Nat.le_mul_of_pos_right _ hn₁) hV
  have hF : ∀ v ∈ V, ∀ u ∈ V, ht (form G v u) ≤ 3 * m * (H + 1) := fun v hv u hu =>
    ht_form_le_poly hn hm₁ hG (hVH v hv) (hVH u hu)
  have hFx : ∀ v ∈ V, ht (form G v x) ≤ 3 * m * (H + 1) := fun v hv =>
    ht_form_le_poly hn hm₁ hG (hVH v hv) hx
  refine (ht_projF_le hVH hF hFx j).trans (le_trans ?_ (projF_poly_aux (H := H) hm₁))
  gcongr

/-- **Projection heights, Lemma 1 form**: every entry of `projAwayF G V x` has height at most
`33 m⁴ (H + 1)` under the hypotheses of `ht_projF_le_poly`. -/
theorem ht_projAwayF_le_poly {G : Matrix (Fin n) (Fin n) ℚ} {V : List (Vec n)} {x : Vec n}
    {m H : ℕ} (hn : n * n ≤ m) (hV : V.length * n ≤ m) (hG : ∀ i j, ht (G i j) ≤ H)
    (hVH : ∀ v ∈ V, ∀ j, ht (v j) ≤ H) (hx : ∀ j, ht (x j) ≤ H) (j : Fin n) :
    ht (projAwayF G V x j) ≤ 33 * m ^ 4 * (H + 1) := by
  have hn₁ : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Fin.pos j).ne'
  have hm₁ : 1 ≤ m := le_trans (Nat.mul_le_mul hn₁ hn₁) hn
  have h₁ := ht_sub_le (x j) (projF G V x j)
  have h₂ := ht_projF_le_poly hn hV hG hVH hx j
  have h₃ := hx j
  have h₄ : H + 1 ≤ m ^ 4 * (H + 1) := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hm₁)
  change ht (x j - projF G V x j) ≤ _
  nlinarith

end Projections

/-! ### Lemma 1: projections and sections of lattices -/

section Lattices

variable (O : HNFOracle) {n : ℕ}

/-- **Projected lattice bases, Lemma 1 form**: if `G`, `B`, `W` have at most `m` entries each
(`n² ≤ m`, `k n ≤ m`, `r n ≤ m` for `k = B.length`, `r = W.length`), all of height at most `H`,
every entry of the basis `projBasis O.toHermiteOracle G B W` of `π_{W⊥} ℤB` has height at most
`102 m⁶ (H + 1)`. -/
theorem ht_projBasis_le_poly {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)} {m H : ℕ}
    (hn : n * n ≤ m) (hB : B.length * n ≤ m) (hW : W.length * n ≤ m)
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hWH : ∀ w ∈ W, ∀ j, ht (w j) ≤ H) {y : Vec n}
    (hy : y ∈ projBasis O.toHermiteOracle G B W) (j : Fin n) :
    ht (y j) ≤ 102 * m ^ 6 * (H + 1) := by
  have hn₁ : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Fin.pos j).ne'
  have hm₁ : 1 ≤ m := le_trans (Nat.mul_le_mul hn₁ hn₁) hn
  have h := ht_spanBasis_le_poly O (B := B.map (projAwayF G W)) (m := m)
    (H := 33 * m ^ 4 * (H + 1)) (by rw [List.length_map]; exact hB)
    (fun x hx j => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact ht_projAwayF_le_poly hn hW hG hWH (hBH b hb) j) hy j
  refine h.trans ?_
  have h₁ : m ^ 2 ≤ m ^ 6 * (H + 1) :=
    (Nat.pow_le_pow_right hm₁ (by norm_num)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos H))
  have h₂ : 3 * m ^ 2 * (33 * m ^ 4 * (H + 1) + 1) = 99 * (m ^ 6 * (H + 1)) + 3 * m ^ 2 := by
    ring
  rw [h₂]
  nlinarith

/-- The entries of an integer combination of a list. -/
theorem intCombo_apply (B : List (Vec n)) (u : Fin B.length → ℤ) (j : Fin n) :
    intCombo B u j = ∑ i, (u i : ℚ) * B.get i j := by
  rw [intCombo, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, zsmul_eq_mul]

/-- **Integer combinations**: if the entries of `B` have height at most `H` and the coefficients
height at most `U`, the entries of `Σᵢ uᵢ B[i]` have height at most `k (U + H + 1) + 2`. -/
theorem ht_intCombo_le {B : List (Vec n)} {H U : ℕ} (hB : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    {u : Fin B.length → ℤ} (hu : ∀ i, ht (u i : ℚ) ≤ U) (j : Fin n) :
    ht (intCombo B u j) ≤ B.length * (U + H + 1) + 2 := by
  rw [intCombo_apply]
  have h := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin B.length)))
    (f := fun i => (u i : ℚ) * B.get i j) (h := U + H) fun i _ => by
      have h₁ := ht_mul_le (u i : ℚ) (B.get i j)
      have h₂ := hu i
      have h₃ := ht_get_le_of_forall_mem hB i j
      omega
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- The integral kernel has at most as many vectors as rows. -/
theorem length_intKernel_le (H : HermiteOracle) {k m' : ℕ} (A : Matrix (Fin k) (Fin m') ℤ) :
    (intKernel H A).length ≤ k := by
  rw [intKernel, List.length_ofFn]
  exact Nat.sub_le _ _

/-- **Section bases, Lemma 1 form**: under the hypotheses of `ht_projBasis_le_poly`, every entry
of the basis `sectionBasis O.toHermiteOracle G B W` of `ℤB ∩ ⟨W⟩` has height at most
`633 m¹⁰ (H + 1)`. The estimate follows the computation: projections (`33 m⁴ (H + 1)`), cleared
projections (`68 m⁵ (H + 1)`), integral kernel (`207 m⁷ (H + 1)`), integer combinations
(`210 m⁸ (H + 1)`), integral basis (`633 m¹⁰ (H + 1)`). -/
theorem ht_sectionBasis_le_poly {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)} {m H : ℕ}
    (hn : n * n ≤ m) (hB : B.length * n ≤ m) (hW : W.length * n ≤ m)
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ b ∈ B, ∀ j, ht (b j) ≤ H)
    (hWH : ∀ w ∈ W, ∀ j, ht (w j) ≤ H) {y : Vec n}
    (hy : y ∈ sectionBasis O.toHermiteOracle G B W) (j : Fin n) :
    ht (y j) ≤ 633 * m ^ 10 * (H + 1) := by
  have hn₁ : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Fin.pos j).ne'
  have hm₁ : 1 ≤ m := le_trans (Nat.mul_le_mul hn₁ hn₁) hn
  have hk : B.length ≤ m := le_trans (Nat.le_mul_of_pos_right _ hn₁) hB
  set K := H + 1 with hK
  have hK₁ : 1 ≤ K := Nat.le_add_left 1 H
  have hpow : ∀ a b : ℕ, a ≤ b → m ^ a ≤ m ^ b * K := fun a b hab =>
    (Nat.pow_le_pow_right hm₁ hab).trans (Nat.le_mul_of_pos_right _ hK₁)
  -- the cleared projections
  have hS : ∀ i j, ht (sectionRows G B W i j : ℚ) ≤ 68 * m ^ 5 * K := by
    intro i j
    have h := ht_famRows_le_poly (P := fun i => projAwayF G W (B.get i)) hB
      (fun i j => ht_projAwayF_le_poly hn hW hG hWH (ht_get_le_of_forall_mem hBH i) j) i j
    refine h.trans ?_
    have h₁ := hpow 1 5 (by norm_num)
    have h₂ : 2 * m * (33 * m ^ 4 * K + 1) = 66 * (m ^ 5 * K) + 2 * m ^ 1 := by ring
    rw [h₂]
    nlinarith
  -- the integral kernel
  have hU : ∀ u ∈ intKernel O.toHermiteOracle (sectionRows G B W), ∀ l,
      ht (u l : ℚ) ≤ 207 * m ^ 7 * K := by
    intro u hu l
    refine (ht_intKernel_le_poly O _ hk hS hu l).trans ?_
    have h₁ := hpow 2 7 (by norm_num)
    have h₂ : 3 * m ^ 2 * (68 * m ^ 5 * K + 1) = 204 * (m ^ 7 * K) + 3 * m ^ 2 := by ring
    rw [h₂]
    nlinarith
  -- the integer combinations
  have hC : ∀ x ∈ (intKernel O.toHermiteOracle (sectionRows G B W)).map (intCombo B), ∀ j,
      ht (x j) ≤ 210 * m ^ 8 * K := by
    intro x hx j
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    refine (ht_intCombo_le hBH (hU u hu) j).trans ?_
    have h₁ : B.length * (207 * m ^ 7 * K + H + 1) ≤ m * (207 * m ^ 7 * K + K) :=
      Nat.mul_le_mul hk (by omega)
    have h₂ : m * (207 * m ^ 7 * K + K) = 207 * (m ^ 8 * K) + m * K := by ring
    have h₃ : m * K ≤ m ^ 8 * K := Nat.mul_le_mul_right _ ((Nat.pow_one m).symm.le.trans
      (Nat.pow_le_pow_right hm₁ (by norm_num)))
    have h₄ := hpow 0 8 (by norm_num)
    rw [pow_zero] at h₄
    nlinarith
  -- the integral basis
  have hL : ((intKernel O.toHermiteOracle (sectionRows G B W)).map (intCombo B)).length * n ≤ m :=
    le_trans (Nat.mul_le_mul_right _ (by rw [List.length_map]; exact length_intKernel_le _ _)) hB
  refine (ht_spanBasis_le_poly O hL hC hy j).trans ?_
  have h₁ := hpow 2 10 (by norm_num)
  have h₂ : 3 * m ^ 2 * (210 * m ^ 8 * K + 1) = 630 * (m ^ 10 * K) + 3 * m ^ 2 := by ring
  rw [h₂]
  nlinarith

end Lattices

/-! ### Symmetric Gaussian elimination: entries are ratios of minors -/

section LDL

variable {r : ℕ}

/-- The columns `0, …, k - 1, j` of the minor giving the entry `U k j` of an `LDLᵀ` factor. -/
def minorCols (k j : Fin r) : Fin (k + 1) → Fin r := fun c =>
  if h : (c : ℕ) < k then ⟨c, lt_trans h k.isLt⟩ else j

/-- The first `k` minor columns are `0, …, k - 1`. -/
theorem minorCols_castSucc (k j : Fin r) (c : Fin k) :
    minorCols k j c.castSucc = ⟨c, lt_trans c.isLt k.isLt⟩ := by
  simp [minorCols, c.isLt]

/-- The last minor column is `j`. -/
theorem minorCols_last (k j : Fin r) : minorCols k j (Fin.last k) = j := by
  simp [minorCols]

/-- Entries of `Aᵀ * diagonal d * B`. -/
private theorem transpose_mul_diagonal_mul_apply' {t : ℕ} (A B : Matrix (Fin t) (Fin t) ℚ)
    (d : Fin t → ℚ) (a b : Fin t) :
    (Aᵀ * diagonal d * B) a b = ∑ l, A l a * d l * B l b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply]

/-- **Minors of `Uᵀ D U` on leading rows**: for `U` upper triangular, the rows `0, …, t - 1` of
`Uᵀ D U` only involve the first `t` rows of `U`. -/
theorem submatrix_transpose_mul_diagonal_mul {U : Matrix (Fin r) (Fin r) ℚ}
    (hU : ∀ i j, j < i → U i j = 0) (D : Fin r → ℚ) {t : ℕ} (ht : t ≤ r) (g : Fin t → Fin r) :
    (Uᵀ * diagonal D * U).submatrix (Fin.castLE ht) g =
      (U.submatrix (Fin.castLE ht) (Fin.castLE ht))ᵀ *
        diagonal (fun l => D (Fin.castLE ht l)) * U.submatrix (Fin.castLE ht) g := by
  ext a b
  rw [submatrix_apply, transpose_mul_diagonal_mul_apply, transpose_mul_diagonal_mul_apply']
  symm
  refine Fintype.sum_of_injective (Fin.castLE ht) (Fin.castLE_injective ht) _ _ ?_ fun l => rfl
  intro l hl
  have hlt : Fin.castLE ht a < l := by
    rw [Fin.lt_def, Fin.val_castLE]
    by_contra hle
    exact hl ⟨⟨l, by omega⟩, Fin.ext rfl⟩
  rw [hU l (Fin.castLE ht a) hlt, zero_mul, zero_mul]

/-- The leading block of a unit upper triangular matrix has determinant `1`. -/
theorem det_submatrix_castLE_of_unitUpper {U : Matrix (Fin r) (Fin r) ℚ}
    (hU : ∀ i j, j < i → U i j = 0) (hU₁ : ∀ i, U i i = 1) {t : ℕ} (ht : t ≤ r) :
    (U.submatrix (Fin.castLE ht) (Fin.castLE ht)).det = 1 := by
  rw [det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun l _ => hU₁ _
  · intro a b hba
    exact hU _ _ hba

/-- **Leading minors of `Uᵀ D U`**: for `U` unit upper triangular,
`det (Uᵀ D U)[0..t-1, g] = (Π_{l < t} D l) · det U[0..t-1, g]`. -/
theorem det_submatrix_transpose_mul_diagonal_mul {U : Matrix (Fin r) (Fin r) ℚ}
    (hU : ∀ i j, j < i → U i j = 0) (hU₁ : ∀ i, U i i = 1) (D : Fin r → ℚ) {t : ℕ}
    (ht : t ≤ r) (g : Fin t → Fin r) :
    ((Uᵀ * diagonal D * U).submatrix (Fin.castLE ht) g).det =
      (∏ l : Fin t, D (Fin.castLE ht l)) * (U.submatrix (Fin.castLE ht) g).det := by
  rw [submatrix_transpose_mul_diagonal_mul hU D ht g, det_mul, det_mul, det_transpose,
    det_diagonal, det_submatrix_castLE_of_unitUpper hU hU₁ ht, one_mul]

/-- The leading block of a unit upper triangular matrix with the last column replaced by column
`j` has determinant `U k j`. -/
theorem det_submatrix_minorCols {U : Matrix (Fin r) (Fin r) ℚ} (hU : ∀ i j, j < i → U i j = 0)
    (hU₁ : ∀ i, U i i = 1) (k j : Fin r) :
    (U.submatrix (Fin.castLE k.isLt) (minorCols k j)).det = U k j := by
  rw [det_of_isUpperTriangular, Fin.prod_univ_castSucc]
  · have h₁ : ∀ c : Fin k,
        U.submatrix (Fin.castLE k.isLt) (minorCols k j) c.castSucc c.castSucc = 1 := fun c => by
      rw [submatrix_apply, minorCols_castSucc]
      exact hU₁ _
    rw [Finset.prod_eq_one fun c _ => h₁ c, one_mul, submatrix_apply, minorCols_last]
    rfl
  · intro a b hba
    have hb : (b : ℕ) < k := lt_of_lt_of_le hba (Nat.lt_succ_iff.1 a.isLt)
    have hcol : minorCols k j b = ⟨b, lt_trans hb k.isLt⟩ := by
      simp [minorCols, hb]
    rw [submatrix_apply, hcol]
    exact hU _ _ hba

/-- Minors of a rational matrix and of its cleared integer matrix `famRows Q`:
`(famDen Q) ^ t · det Q[f, g] = det (famRows Q)[f, g]`. -/
theorem famDen_pow_mul_det_submatrix (Q : Matrix (Fin r) (Fin r) ℚ) {t : ℕ}
    (f g : Fin t → Fin r) :
    (famDen Q : ℚ) ^ t * (Q.submatrix f g).det =
      ((((famRows Q).submatrix f g).det : ℤ) : ℚ) := by
  have h : ((famRows Q).submatrix f g).map (fun x => (x : ℚ)) =
      (famDen Q : ℚ) • Q.submatrix f g := by
    ext a b
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    exact famRows_cast Q (f a) (g b)
  rw [Int.cast_det, h, det_smul, Fintype.card_fin]

/-- `t! ≤ 2 ^ (t t)`. -/
private theorem factorial_le_two_pow (t : ℕ) : t.factorial ≤ 2 ^ (t * t) :=
  (Nat.factorial_le_pow t).trans (by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le t)

/-- **Integer minors**: a `t × t` minor of `famRows Q` has absolute value at most
`2 ^ (t t + t (r² + 1) H)` when the entries of `Q` have height at most `H`. -/
theorem natAbs_det_submatrix_famRows_le {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) {t : ℕ} (f g : Fin t → Fin r) :
    ((famRows Q).submatrix f g).det.natAbs ≤ 2 ^ (t * t + t * ((r * r + 1) * H)) := by
  have hb : ∀ a b, |((famRows Q).submatrix f g) a b| ≤ (2 : ℤ) ^ ((r * r + 1) * H) := by
    intro a b
    rw [submatrix_apply, Int.abs_eq_natAbs]
    exact_mod_cast natAbs_famRows_le (P := Q) hH (f a) (g b)
  have h := abs_det_le_of_abs_le hb
  rw [Int.abs_eq_natAbs] at h
  have h' : ((famRows Q).submatrix f g).det.natAbs ≤
      t.factorial * (2 ^ ((r * r + 1) * H)) ^ t := by exact_mod_cast h
  refine h'.trans ?_
  rw [pow_add, ← pow_mul, Nat.mul_comm ((r * r + 1) * H) t]
  exact Nat.mul_le_mul_right _ (factorial_le_two_pow t)

/-- The quotient of two integers of absolute value at most `2 ^ e` has height at most `e + 2`. -/
theorem ht_intCast_div_intCast_le {N₁ N₂ : ℤ} {e : ℕ} (h₀ : N₂ ≠ 0) (h₁ : N₁.natAbs ≤ 2 ^ e)
    (h₂ : N₂.natAbs ≤ 2 ^ e) : ht ((N₁ : ℚ) / (N₂ : ℚ)) ≤ e + 2 := by
  rw [← Rat.divInt_eq_div]
  exact ht_le_of_le_two_pow ((Rat.natAbs_num_divInt_le N₁ N₂ h₀).trans h₁)
    ((Rat.den_divInt_le N₁ N₂ h₀).trans h₂)

/-- **Leading principal minors** of a positive definite `Q`: the products of the pivots of
`ldl Q`, `det Q[0..t-1, 0..t-1] = Π_{l < t} D l`. -/
theorem det_submatrix_castLE_eq_prod {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {t : ℕ}
    (ht : t ≤ r) :
    (Q.submatrix (Fin.castLE ht) (Fin.castLE ht)).det =
      ∏ l : Fin t, (ldl Q).2 (Fin.castLE ht l) := by
  obtain ⟨hfac, hU₁, hU, -⟩ := ldl_spec hQ
  have h := det_submatrix_transpose_mul_diagonal_mul hU hU₁ (ldl Q).2 ht (Fin.castLE ht)
  rw [← hfac] at h
  rw [h, det_submatrix_castLE_of_unitUpper hU hU₁ ht, mul_one]

/-- The leading principal minors of a positive definite `Q` are nonzero, also after clearing
denominators. -/
theorem det_submatrix_famRows_castLE_ne_zero {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef)
    {t : ℕ} (ht : t ≤ r) :
    ((famRows Q).submatrix (Fin.castLE ht) (Fin.castLE ht)).det ≠ 0 := by
  intro h0
  have hpos := (ldl_spec hQ).2.2.2
  have h := famDen_pow_mul_det_submatrix Q (Fin.castLE ht) (Fin.castLE ht)
  rw [h0, Int.cast_zero, det_submatrix_castLE_eq_prod hQ ht] at h
  have hd : (famDen Q : ℚ) ^ t ≠ 0 := pow_ne_zero _ (by exact_mod_cast (famDen_pos Q).ne')
  exact mul_ne_zero hd (Finset.prod_ne_zero_iff.2 fun l _ => (hpos _).ne') h

/-- **The minor formula for `U`**: for positive definite `Q` and `ldl Q = (U, D)`,
`U k j = det Q[0..k, (0..k-1, j)] / det Q[0..k, 0..k]`, computed on the cleared integer matrix. -/
theorem ldl_fst_eq_div {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) (k j : Fin r) :
    (ldl Q).1 k j =
      ((((famRows Q).submatrix (Fin.castLE k.isLt) (minorCols k j)).det : ℤ) : ℚ) /
        ((((famRows Q).submatrix (Fin.castLE k.isLt) (Fin.castLE k.isLt)).det : ℤ) : ℚ) := by
  obtain ⟨hfac, hU₁, hU, -⟩ := ldl_spec hQ
  have h := det_submatrix_transpose_mul_diagonal_mul hU hU₁ (ldl Q).2 k.isLt (minorCols k j)
  rw [← hfac, det_submatrix_minorCols hU hU₁, ← det_submatrix_castLE_eq_prod hQ k.isLt] at h
  have hN : ((((famRows Q).submatrix (Fin.castLE k.isLt) (Fin.castLE k.isLt)).det : ℤ) : ℚ) ≠ 0 :=
    by exact_mod_cast det_submatrix_famRows_castLE_ne_zero hQ k.isLt
  rw [eq_div_iff hN, ← famDen_pow_mul_det_submatrix, ← famDen_pow_mul_det_submatrix, h]
  ring

/-- **The minor formula for `D`**: for positive definite `Q` and `ldl Q = (U, D)`,
`D k = det Q[0..k, 0..k] / det Q[0..k-1, 0..k-1]`, computed on the cleared integer matrix. -/
theorem ldl_snd_eq_div {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) (k : Fin r) :
    (ldl Q).2 k =
      ((((famRows Q).submatrix (Fin.castLE k.isLt) (Fin.castLE k.isLt)).det : ℤ) : ℚ) /
        (((famDen Q : ℤ) *
          ((famRows Q).submatrix (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le)).det : ℤ) : ℚ) := by
  have key : (Q.submatrix (Fin.castLE k.isLt) (Fin.castLE k.isLt)).det =
      (Q.submatrix (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le)).det * (ldl Q).2 k := by
    rw [det_submatrix_castLE_eq_prod hQ k.isLt, det_submatrix_castLE_eq_prod hQ k.isLt.le,
      Fin.prod_univ_castSucc]
    rfl
  have hd : (famDen Q : ℤ) ≠ 0 := by exact_mod_cast (famDen_pos Q).ne'
  have hden : (((famDen Q : ℤ) *
      ((famRows Q).submatrix (Fin.castLE k.isLt.le) (Fin.castLE k.isLt.le)).det : ℤ) : ℚ) ≠ 0 :=
    by exact_mod_cast mul_ne_zero hd (det_submatrix_famRows_castLE_ne_zero hQ k.isLt.le)
  rw [eq_div_iff hden, Int.cast_mul, Int.cast_natCast, ← famDen_pow_mul_det_submatrix,
    ← famDen_pow_mul_det_submatrix, key, pow_succ]
  ring

/-- **Heights of `U`** (`ldl Q = (U, D)`, ratios of minors): for positive definite `Q` with entries
of height at most `H`, `ht (U i j) ≤ r² + r (r² + 1) H + 2`. -/
theorem ht_ldl_fst_le {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (i j : Fin r) :
    ht ((ldl Q).1 i j) ≤ r * r + r * ((r * r + 1) * H) + 2 := by
  rw [ldl_fst_eq_div hQ i j]
  have hi := i.isLt
  have hle : ((i : ℕ) + 1) * ((i : ℕ) + 1) + ((i : ℕ) + 1) * ((r * r + 1) * H) ≤
      r * r + r * ((r * r + 1) * H) := by
    have h₁ : ((i : ℕ) + 1) * ((i : ℕ) + 1) ≤ r * r := Nat.mul_le_mul hi hi
    have h₂ : ((i : ℕ) + 1) * ((r * r + 1) * H) ≤ r * ((r * r + 1) * H) :=
      Nat.mul_le_mul_right _ hi
    omega
  refine (ht_intCast_div_intCast_le (det_submatrix_famRows_castLE_ne_zero hQ i.isLt) ?_ ?_).trans
    (Nat.add_le_add_right hle 2)
  · exact natAbs_det_submatrix_famRows_le hH _ _
  · exact natAbs_det_submatrix_famRows_le hH _ _

/-- **Heights of `D`** (`ldl Q = (U, D)`, ratios of minors): for positive definite `Q` with entries
of height at most `H`, `ht (D i) ≤ r² + r (r² + 1) H + 2`. -/
theorem ht_ldl_snd_le {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (i : Fin r) :
    ht ((ldl Q).2 i) ≤ r * r + r * ((r * r + 1) * H) + 2 := by
  rw [ldl_snd_eq_div hQ i]
  have hi := i.isLt
  have hle : ((i : ℕ) + 1) * ((i : ℕ) + 1) + ((i : ℕ) + 1) * ((r * r + 1) * H) ≤
      r * r + r * ((r * r + 1) * H) := by
    have h₁ : ((i : ℕ) + 1) * ((i : ℕ) + 1) ≤ r * r := Nat.mul_le_mul hi hi
    have h₂ : ((i : ℕ) + 1) * ((r * r + 1) * H) ≤ r * ((r * r + 1) * H) :=
      Nat.mul_le_mul_right _ hi
    omega
  have hd : (famDen Q : ℤ) ≠ 0 := by exact_mod_cast (famDen_pos Q).ne'
  refine (ht_intCast_div_intCast_le
    (mul_ne_zero hd (det_submatrix_famRows_castLE_ne_zero hQ i.isLt.le)) ?_ ?_).trans
    (Nat.add_le_add_right hle 2)
  · exact natAbs_det_submatrix_famRows_le hH _ _
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hD := famDen_le_two_pow (P := Q) hH
    have hM := natAbs_det_submatrix_famRows_le hH (Fin.castLE i.isLt.le) (Fin.castLE i.isLt.le)
    refine (Nat.mul_le_mul hD hM).trans ?_
    rw [← pow_add]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h₁ : r * r * H ≤ (r * r + 1) * H := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have h₂ : (i : ℕ) * (i : ℕ) ≤ ((i : ℕ) + 1) * ((i : ℕ) + 1) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    have h₃ : ((i : ℕ) + 1) * ((r * r + 1) * H) =
        (i : ℕ) * ((r * r + 1) * H) + (r * r + 1) * H := by ring
    omega

/-- **Heights of `U`, polynomial form**: `ht (U i j) ≤ 3 r³ (H + 1)`. -/
theorem ht_ldl_fst_le_poly {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (i j : Fin r) : ht ((ldl Q).1 i j) ≤ 3 * r ^ 3 * (H + 1) := by
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  refine (ht_ldl_fst_le hQ hH i j).trans ?_
  have h₁ : r * r ≤ r ^ 3 := by nlinarith
  have h₂ : r * H ≤ r ^ 3 * H := Nat.mul_le_mul_right _ (by nlinarith)
  have h₃ : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ hr
  have h₄ : r * ((r * r + 1) * H) = r ^ 3 * H + r * H := by ring
  nlinarith

/-- **Heights of `D`, polynomial form**: `ht (D i) ≤ 3 r³ (H + 1)`. -/
theorem ht_ldl_snd_le_poly {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (i : Fin r) : ht ((ldl Q).2 i) ≤ 3 * r ^ 3 * (H + 1) := by
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  refine (ht_ldl_snd_le hQ hH i).trans ?_
  have h₁ : r * r ≤ r ^ 3 := by nlinarith
  have h₂ : r * H ≤ r ^ 3 * H := Nat.mul_le_mul_right _ (by nlinarith)
  have h₃ : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ hr
  have h₄ : r * ((r * r + 1) * H) = r ^ 3 * H + r * H := by ring
  nlinarith

end LDL

/-! ### Heights of the Gram realization -/

section GramRealize

variable {r : ℕ}

/-- `|z| ≤ 2 ^ ht z`. -/
theorem abs_le_two_pow_ht (z : ℚ) : |z| ≤ 2 ^ ht z := by
  have h₁ : |z| ≤ |(z.num : ℚ)| := by
    conv_lhs => rw [← Rat.num_div_den z]
    rw [abs_div, Nat.abs_cast]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast z.den_pos)
  have h₂ : |(z.num : ℚ)| = (z.num.natAbs : ℚ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h₂] at h₁
  exact h₁.trans (by exact_mod_cast natAbs_num_le_two_pow_ht z)

/-- A product of naturals at most `2 ^ h` over `s` is at most `2 ^ (#s h)`. -/
private theorem prod_le_two_pow {ι : Type*} {s : Finset ι} {f : ι → ℕ} {h : ℕ}
    (hf : ∀ i ∈ s, f i ≤ 2 ^ h) : ∏ i ∈ s, f i ≤ 2 ^ (s.card * h) := by
  rw [Nat.mul_comm, pow_mul]
  exact Finset.prod_le_pow_card s f _ hf

/-- **The scale of the Gram realization**: for positive definite `Q` with entries of height at
most `H`, `s ≤ 2 ^ ((r + r²) h)` with `h = r² + r (r² + 1) H + 2` the height bound of `ldl Q`
(`s` is the product of the `r + r²` denominators of `U` and `D`). -/
theorem gramRealize_s_le_two_pow {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) :
    (gramRealize Q).s ≤ 2 ^ ((r + r * r) * (r * r + r * ((r * r + 1) * H) + 2)) := by
  rw [gramRealize_s_eq]
  have hD : ∏ i, ((ldl Q).2 i).den ≤ 2 ^ (r * (r * r + r * ((r * r + 1) * H) + 2)) := by
    have := prod_le_two_pow (s := Finset.univ) (f := fun i => ((ldl Q).2 i).den) fun i _ =>
      (den_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) (ht_ldl_snd_le hQ hH i))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hU : ∏ i, ∏ j, ((ldl Q).1 i j).den ≤
      2 ^ (r * (r * (r * r + r * ((r * r + 1) * H) + 2))) := by
    have := prod_le_two_pow (s := Finset.univ) (f := fun i => ∏ j, ((ldl Q).1 i j).den)
      (h := r * (r * r + r * ((r * r + 1) * H) + 2)) fun i _ => by
        have := prod_le_two_pow (s := Finset.univ) (f := fun j => ((ldl Q).1 i j).den) fun j _ =>
          (den_le_two_pow_ht _).trans (Nat.pow_le_pow_right (by norm_num) (ht_ldl_fst_le hQ hH i j))
        rwa [Finset.card_univ, Fintype.card_fin] at this
    rwa [Finset.card_univ, Fintype.card_fin] at this
  refine (Nat.mul_le_mul hD hU).trans (le_of_eq ?_)
  rw [← pow_add]
  ring_nf

/-- **The scale of the Gram realization**: `ht s ≤ (r + r²) h + 2`. -/
theorem ht_gramRealize_s_le {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) :
    ht ((gramRealize Q).s : ℚ) ≤ (r + r * r) * (r * r + r * ((r * r + 1) * H) + 2) + 2 :=
  ht_natCast_le_of_le (gramRealize_s_le_two_pow hQ hH)

/-- **The dimension of the Gram realization**: `N ≤ 3 r (h + 1)` with `h` the height bound of
`ldl Q` (each pivot `p / q` contributes at most `3 (log₄ (|p| q) + 1) ≤ 3 (h + 1)` coordinates). -/
theorem gramRealize_N_le_mul {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) :
    (gramRealize Q).N ≤ 3 * r * (r * r + r * ((r * r + 1) * H) + 2 + 1) := by
  refine (gramRealize_N_le Q).trans ?_
  have hterm : ∀ i : Fin r,
      3 * (Nat.log 4 (((ldl Q).2 i).num.natAbs * ((ldl Q).2 i).den) + 1) ≤
        3 * (r * r + r * ((r * r + 1) * H) + 2 + 1) := by
    intro i
    have hb := ht_ldl_snd_le hQ hH i
    have hle : ((ldl Q).2 i).num.natAbs * ((ldl Q).2 i).den ≤
        4 ^ (r * r + r * ((r * r + 1) * H) + 2) := by
      have h₁ := (natAbs_num_le_two_pow_ht ((ldl Q).2 i)).trans
        (Nat.pow_le_pow_right (by norm_num) hb)
      have h₂ := (den_le_two_pow_ht ((ldl Q).2 i)).trans (Nat.pow_le_pow_right (by norm_num) hb)
      calc _ ≤ 2 ^ (r * r + r * ((r * r + 1) * H) + 2) * 2 ^ (r * r + r * ((r * r + 1) * H) + 2) :=
            Nat.mul_le_mul h₁ h₂
        _ = 4 ^ (r * r + r * ((r * r + 1) * H) + 2) := by rw [← mul_pow]; norm_num
    have := (Nat.log_mono_right hle).trans (Nat.log_pow (by norm_num) _).le
    omega
  calc ∑ i, 3 * (Nat.log 4 (((ldl Q).2 i).num.natAbs * ((ldl Q).2 i).den) + 1)
      ≤ ∑ _i : Fin r, 3 * (r * r + r * ((r * r + 1) * H) + 2 + 1) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 3 * r * (r * r + r * ((r * r + 1) * H) + 2 + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

/-- **The entries of the Gram realization**: `|M i j| ≤ 2 ^ ((r + r²) h + H + 1)`, from
`|M i j| ≤ s (Q i i + 1)` (`gramRealize_abs_M_le`). -/
theorem natAbs_gramRealize_M_le {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (i : Fin r) (j : Fin (gramRealize Q).N) :
    ((gramRealize Q).M i j).natAbs ≤
      2 ^ ((r + r * r) * (r * r + r * ((r * r + 1) * H) + 2) + H + 1) := by
  set e := (r + r * r) * (r * r + r * ((r * r + 1) * H) + 2)
  have hM := gramRealize_abs_M_le hQ i j
  have hs : ((gramRealize Q).s : ℚ) ≤ 2 ^ e := by exact_mod_cast gramRealize_s_le_two_pow hQ hH
  have hQii : Q i i + 1 ≤ 2 ^ (H + 1) := by
    have h₁ := (le_abs_self (Q i i)).trans ((abs_le_two_pow_ht (Q i i)).trans
      (pow_le_pow_right₀ (by norm_num) (hH i i)))
    have h₂ : (1 : ℚ) ≤ 2 ^ H := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith
  have hpos : 0 ≤ Q i i + 1 := by linarith [hQ.diag_pos (i := i)]
  have h : (((gramRealize Q).M i j).natAbs : ℚ) ≤ 2 ^ (e + H + 1) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    calc |((gramRealize Q).M i j : ℚ)| ≤ (gramRealize Q).s * (Q i i + 1) := hM
      _ ≤ 2 ^ e * 2 ^ (H + 1) := mul_le_mul hs hQii hpos (by positivity)
      _ = 2 ^ (e + H + 1) := by rw [← pow_add, Nat.add_assoc]
  exact_mod_cast h

/-- **The entries of the Gram realization**: `ht (M i j) ≤ (r + r²) h + H + 3`. -/
theorem ht_gramRealize_M_le {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (i : Fin r) (j : Fin (gramRealize Q).N) :
    ht ((gramRealize Q).M i j : ℚ) ≤
      (r + r * r) * (r * r + r * ((r * r + 1) * H) + 2) + H + 3 :=
  ht_intCast_le_of_natAbs_le (natAbs_gramRealize_M_le hQ hH i j)

/-- The height bound of `ldl Q`, polynomial form: `h ≤ 3 r³ (H + 1)` for `r ≥ 1`. -/
private theorem ldl_bound_le_poly {r H : ℕ} (hr : 1 ≤ r) :
    r * r + r * ((r * r + 1) * H) + 2 ≤ 3 * r ^ 3 * (H + 1) := by
  have h₁ : r * r ≤ r ^ 3 := by nlinarith
  have h₂ : r * H ≤ r ^ 3 * H := Nat.mul_le_mul_right _ (by nlinarith)
  have h₃ : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ hr
  have h₄ : r * ((r * r + 1) * H) = r ^ 3 * H + r * H := by ring
  nlinarith

/-- **The scale of the Gram realization, polynomial form**: `ht s ≤ 8 r⁵ (H + 1)` for `r ≥ 1`. -/
theorem ht_gramRealize_s_le_poly {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) (hr : 0 < r)
    {H : ℕ} (hH : ∀ i j, ht (Q i j) ≤ H) : ht ((gramRealize Q).s : ℚ) ≤ 8 * r ^ 5 * (H + 1) := by
  refine (ht_gramRealize_s_le hQ hH).trans ?_
  have hb := ldl_bound_le_poly (H := H) hr
  have h₁ : (r + r * r) * (r * r + r * ((r * r + 1) * H) + 2) ≤
      (r + r * r) * (3 * r ^ 3 * (H + 1)) := Nat.mul_le_mul_left _ hb
  have h₂ : (r + r * r) * (3 * r ^ 3 * (H + 1)) =
      3 * (r ^ 4 * (H + 1)) + 3 * (r ^ 5 * (H + 1)) := by
    ring
  have h₃ : r ^ 4 * (H + 1) ≤ r ^ 5 * (H + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr (by norm_num))
  have h₄ : 1 ≤ r ^ 5 * (H + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [show 8 * r ^ 5 * (H + 1) = 8 * (r ^ 5 * (H + 1)) by ring]
  omega

/-- **The dimension of the Gram realization, polynomial form**: `N ≤ 12 r⁴ (H + 1)`. -/
theorem gramRealize_N_le_poly {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) : (gramRealize Q).N ≤ 12 * r ^ 4 * (H + 1) := by
  refine (gramRealize_N_le_mul hQ hH).trans ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hb := ldl_bound_le_poly (H := H) hr
  have h₁ : 3 * r * (r * r + r * ((r * r + 1) * H) + 2 + 1) ≤ 3 * r * (3 * r ^ 3 * (H + 1) + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h₂ : 3 * r * (3 * r ^ 3 * (H + 1) + 1) = 9 * (r ^ 4 * (H + 1)) + 3 * r := by ring
  have h₃ : r ≤ r ^ 4 * (H + 1) :=
    (Nat.pow_one r).symm.le.trans ((Nat.pow_le_pow_right hr (by norm_num)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos H)))
  rw [show 12 * r ^ 4 * (H + 1) = 12 * (r ^ 4 * (H + 1)) by ring]
  omega

/-- **The entries of the Gram realization, polynomial form**: `ht (M i j) ≤ 9 r⁵ (H + 1)`. -/
theorem ht_gramRealize_M_le_poly {Q : Matrix (Fin r) (Fin r) ℚ} (hQ : Q.PosDef) {H : ℕ}
    (hH : ∀ i j, ht (Q i j) ≤ H) (i : Fin r) (j : Fin (gramRealize Q).N) :
    ht ((gramRealize Q).M i j : ℚ) ≤ 9 * r ^ 5 * (H + 1) := by
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  refine (ht_gramRealize_M_le hQ hH i j).trans ?_
  have hb := ldl_bound_le_poly (H := H) hr
  have h₁ : (r + r * r) * (r * r + r * ((r * r + 1) * H) + 2) ≤
      (r + r * r) * (3 * r ^ 3 * (H + 1)) := Nat.mul_le_mul_left _ hb
  have h₂ : (r + r * r) * (3 * r ^ 3 * (H + 1)) =
      3 * (r ^ 4 * (H + 1)) + 3 * (r ^ 5 * (H + 1)) := by
    ring
  have h₃ : r ^ 4 * (H + 1) ≤ r ^ 5 * (H + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr (by norm_num))
  have h₄ : H + 1 ≤ r ^ 5 * (H + 1) := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hr)
  have h₅ : 1 ≤ r ^ 5 * (H + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [show 9 * r ^ 5 * (H + 1) = 9 * (r ^ 5 * (H + 1)) by ring]
  omega

end GramRealize

end SingleExponentialLIP
