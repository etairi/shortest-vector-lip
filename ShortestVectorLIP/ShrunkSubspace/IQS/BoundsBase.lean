import Mathlib
import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
import ShortestVectorLIP.ShrunkSubspace.IQS.BareissFinder

/-!
# Bit-length bounds for the linear algebra of the IQS algorithm (stage S3.9a, part 1)

The algorithm of [IQS18] Thm. 1.5 (`MainLoop`) does all its linear algebra through a `MaxMinorFinder`
(`LinAlgF`): ranks, preimages `pre M w = δ⁻¹ M♯ w`, kernel vectors (the columns of `δ 1 − M♯ M`) and bases, where
`M♯ = minorPinv M I J` is the pseudo-inverse of a nonsingular maximal minor `M[I, J]` and `δ = det M[I, J]`
([IKQS15] p. 9). This file bounds every number these operations produce, in bit lengths of the data.

**Heights.** A rational `q` has height at most `2 ^ h` (`RatHeightLE h q`) if its numerator and denominator are at most
`2 ^ h` in absolute value (the hypothesis form of cslib-frontier's `clearDenoms_abs_le`). A vector has an integer
numerator vector bounded by `N` over a common positive denominator at most `E` (`HasCommonDen v N E`); this is the
form that composes without blow-up along chains of preimages (part 2): `pre` multiplies the two bounds by factors
that do not depend on `w` (`MaxMinorFinder.hasCommonDen_pre`), so the bit lengths add up.

**Row clearing.** A rational matrix `M` is *row-scaled integral* with bounds `X, Dd` (`IsRowScaledInt M X Dd`) if
`diag(d) M` is an integer matrix `M'` with entries at most `X`, for positive integers `d i ≤ Dd`. Entries of height
`2 ^ b` give `X = 2 ^ ((|n| + 1) b)` and `Dd = 2 ^ (|n| b)` (`isRowScaledInt_of_ratHeightLE`, by the products of the
row denominators, as in cslib-frontier's `clearDenoms`); an integer matrix gives `Dd = 1` (`isRowScaledInt_of_int`).

**Scaling identities** (over any commutative ring). With `Δ = ∏ₐ d (I a)`:
* `det (diag(d) M)[I, J] = Δ det M[I, J]` (`det_diagonal_mul_submatrix`);
* `minorPinv (diag(d) M) I J · diag(d) = Δ minorPinv M I J` (`minorPinv_diagonal_mul_mul_diagonal`);
* `minorKernel (diag(d) M) I J = Δ minorKernel M I J` (`minorKernel_diagonal_mul`).

Hence, for every finder, `δ = δ' / Δ`, `M♯ⱼᵢ = M'♯ⱼᵢ dᵢ / Δ`, the kernel vectors are `Δ⁻¹` times the columns of the
integer kernel matrix of `M'`, and `pre M (u / e) = (M'♯ (d ⊙ u)) / (δ' e)`, where `δ'` and `M'♯` are the determinant
and the integer pseudo-inverse of the minor of `M'`, bounded by S2's `abs_minorPinv_apply_le`,
`abs_minorKernel_apply_le` and the Hadamard-type `abs_det_submatrix_le`.

## Main results

For every finder `F : MaxMinorFinder ℚ`, `M` row-scaled integral with bounds `X, Dd`, a minor of size `r ≤ |n|`, and a
vector `w` with common-denominator bounds `U, E`:

* `MaxMinorFinder.num_den_delta_le`: `δ` has numerator at most `minorDetBound r X = r! Xʳ` and denominator at most
  `Ddʳ`;
* `MaxMinorFinder.num_den_pinv_le`: the entries of `M♯` have numerators at most `minorPinvBound r X · Dd` (with
  `minorPinvBound r X = r² r! (X + 1)ʳ`) and denominators at most `Ddʳ`;
* `MaxMinorFinder.hasCommonDen_of_mem_kerList`: the kernel vectors have bounds `minorKerBound |m| r X, Ddʳ`;
* `MaxMinorFinder.hasCommonDen_pre`: `pre M w` has bounds `|m| · minorPinvBound r X · Dd · U` and
  `minorDetBound r X · E`;
* `MaxMinorFinder.hasCommonDen_pinv_mulVec`, `MaxMinorFinder.num_den_delta_smul_le`, `num_den_mulVec_le`: the vectors
  `M♯ w`, `δ w` and `M v` formed by the membership test `inRange`; `hasCommonDen_mulVec`: products with an integer
  matrix keep the common denominator;
* the `…_pow` forms (`MaxMinorFinder.hasCommonDen_pre_pow` etc.): the same for `X = 2 ^ c`, `Dd = 2 ^ c'`,
  `U = 2 ^ a`, `E = 2 ^ e`, with explicit polynomial exponents built from `minorExp R c = R (R + c + 3)`, `R = |n|`;
  for `pre` the exponents are `a + |m| + c' + minorExp |n| c` and `e + minorExp |n| c`, additive in those of `w`;
* `MaxMinorFinder.ratHeightLE_pre`: entrywise, for `M` and `w` with entries of heights `2 ^ b` and `2 ^ h`;
* `MaxMinorFinder.mem_of_mem_basisList`: basis selection creates no numbers.

For `MaxMinorFinder.bareiss` and `M` with entries of height at most `2 ^ b`: `rowMultiplier_bareissTable_le` (row
multipliers at most `2 ^ (|n| b)`), `abs_clearDenoms_bareissTable_le` (cleared integer table at most
`2 ^ ((|n| + 1) b)`), `bareissElimCols_bound` (the entries and the pivot determinant of every intermediate state at most
`bareissEntryBound |m| |n| b`), and `bareissElimCols_size_le`: **every number stored by the Bareiss finder** has bit
length at most `bareissBits |m| |n| b = (min |m| |n| + 1) (min |m| |n| + (|n| + 1) b + 3) + 2`
(`size_bareissEntryBound_le`, `log_bareissEntryBound_add_one_le`); the transient numerators of the exact divisions of
`bareissStep` have bit length at most `2 bareissBits |m| |n| b + 2` (`bareissElimCols_numerator_size_le`).
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Cslib.LinearAlgebra

/-! ### Heights of rationals and common denominators -/

section Heights

/-- `q` has height at most `2 ^ h`: its numerator and denominator are at most `2 ^ h` in absolute value (the hypothesis
form of cslib-frontier's `clearDenoms_abs_le`, `rationalElim_entry_bounds` and `ratSolve_entry_bounds`). -/
def RatHeightLE (h : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ 2 ^ h ∧ q.den ≤ 2 ^ h

/-- A height bound can be weakened. -/
theorem RatHeightLE.mono {h h' : ℕ} {q : ℚ} (hq : RatHeightLE h q) (hh : h ≤ h') : RatHeightLE h' q :=
  ⟨hq.1.trans (Nat.pow_le_pow_right (by norm_num) hh), hq.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩

/-- An integer of absolute value at most `2 ^ h` has height at most `2 ^ h`. -/
theorem ratHeightLE_intCast {h : ℕ} {z : ℤ} (hz : z.natAbs ≤ 2 ^ h) : RatHeightLE h z := by
  refine ⟨by rwa [Rat.num_intCast], ?_⟩
  rw [Rat.den_intCast]
  exact Nat.one_le_two_pow

/-- A natural number at most `2 ^ h` has height at most `2 ^ h`. -/
theorem ratHeightLE_natCast {h t : ℕ} (ht : t ≤ 2 ^ h) : RatHeightLE h t := by
  have := ratHeightLE_intCast (h := h) (z := (t : ℤ)) (by rwa [Int.natAbs_natCast])
  rwa [Int.cast_natCast] at this

/-- `x = a / e` with `e ≠ 0` has numerator at most `|a|` and denominator at most `|e|`. -/
theorem natAbs_num_le_and_den_le_of_eq_div {x : ℚ} {a e : ℤ} (he : e ≠ 0) (hx : x = a / e) :
    x.num.natAbs ≤ a.natAbs ∧ x.den ≤ e.natAbs := by
  rw [hx, ← Rat.divInt_eq_div]
  exact ⟨Rat.natAbs_num_divInt_le a e he, Rat.den_divInt_le a e he⟩

/-- `v` is an integer vector `u` with entries at most `N` in absolute value divided by a common positive integer
denominator `e ≤ E`. -/
def HasCommonDen {ι : Type*} (v : ι → ℚ) (N E : ℕ) : Prop :=
  ∃ (u : ι → ℤ) (e : ℕ), 0 < e ∧ e ≤ E ∧ (∀ i, |u i| ≤ N) ∧ ∀ i, v i = u i / e

/-- Common-denominator bounds can be weakened. -/
theorem HasCommonDen.mono {ι : Type*} {v : ι → ℚ} {N E N' E' : ℕ} (hv : HasCommonDen v N E) (hN : N ≤ N')
    (hE : E ≤ E') : HasCommonDen v N' E' := by
  obtain ⟨u, e, he, heE, hu, hvu⟩ := hv
  exact ⟨u, e, he, heE.trans hE, fun i => (hu i).trans (by exact_mod_cast hN), hvu⟩

/-- The entries of a vector with a common denominator have numerators at most `N` and denominators at most `E`. -/
theorem HasCommonDen.num_den_le {ι : Type*} {v : ι → ℚ} {N E : ℕ} (hv : HasCommonDen v N E) (i : ι) :
    (v i).num.natAbs ≤ N ∧ (v i).den ≤ E := by
  obtain ⟨u, e, he, heE, hu, hvu⟩ := hv
  have h1 := natAbs_num_le_and_den_le_of_eq_div (x := v i) (a := u i) (e := (e : ℤ)) (by exact_mod_cast he.ne')
    (by rw [hvu i, Int.cast_natCast])
  refine ⟨h1.1.trans ?_, h1.2.trans ?_⟩
  · have h2 : ((u i).natAbs : ℤ) ≤ N := by rw [Int.natCast_natAbs]; exact hu i
    exact_mod_cast h2
  · rw [Int.natAbs_natCast]
    exact heE

/-- An integer vector with entries at most `N` has common denominator `1`. -/
theorem hasCommonDen_intCast {ι : Type*} {u : ι → ℤ} {N : ℕ} (hu : ∀ i, |u i| ≤ N) :
    HasCommonDen (fun i => (u i : ℚ)) N 1 :=
  ⟨u, 1, one_pos, le_rfl, hu, fun i => by rw [Nat.cast_one, div_one]⟩

/-- **Clearing denominators of a vector** by the product of its denominators: a vector of rationals of height at most
`2 ^ h` has an integer numerator vector bounded by `2 ^ ((|ι| + 1) h)` over a common denominator at most
`2 ^ (|ι| h)`. -/
theorem hasCommonDen_of_ratHeightLE {ι : Type*} [Fintype ι] {v : ι → ℚ} {h : ℕ}
    (hv : ∀ i, RatHeightLE h (v i)) :
    HasCommonDen v (2 ^ ((Fintype.card ι + 1) * h)) (2 ^ (Fintype.card ι * h)) := by
  classical
  set e : ℕ := ∏ i, (v i).den with he_def
  have he0 : 0 < e := Finset.prod_pos fun i _ => (v i).den_pos
  have hdvd : ∀ i, (v i).den ∣ e := fun i => Finset.dvd_prod_of_mem (fun i => (v i).den) (Finset.mem_univ i)
  have heE : e ≤ 2 ^ (Fintype.card ι * h) := by
    calc e ≤ (2 ^ h) ^ (Finset.univ : Finset ι).card := Finset.prod_le_pow_card _ _ _ fun i _ => (hv i).2
      _ = 2 ^ (Fintype.card ι * h) := by rw [Finset.card_univ, ← pow_mul, mul_comm]
  refine ⟨fun i => (v i).num * ((e / (v i).den : ℕ) : ℤ), e, he0, heE, fun i => ?_, fun i => ?_⟩
  · have h1 : |(v i).num| ≤ 2 ^ h := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (hv i).1
    have h2 : ((e / (v i).den : ℕ) : ℤ) ≤ 2 ^ (Fintype.card ι * h) := by
      exact_mod_cast (Nat.div_le_self _ _).trans heE
    calc |(v i).num * ((e / (v i).den : ℕ) : ℤ)| = |(v i).num| * ((e / (v i).den : ℕ) : ℤ) := by
          rw [abs_mul, abs_of_nonneg (a := ((e / (v i).den : ℕ) : ℤ)) (by positivity)]
      _ ≤ 2 ^ h * 2 ^ (Fintype.card ι * h) := by gcongr
      _ = ((2 ^ ((Fintype.card ι + 1) * h) : ℕ) : ℤ) := by push_cast; ring
  · have hden : ((v i).den : ℚ) ≠ 0 := by positivity
    have hcast : ((e / (v i).den : ℕ) : ℚ) = (e : ℚ) / (v i).den := Nat.cast_div (hdvd i) hden
    have he' : (e : ℚ) ≠ 0 := by positivity
    rw [Int.cast_mul, Int.cast_natCast, hcast]
    conv_lhs => rw [← Rat.num_div_den (v i)]
    field_simp

end Heights

/-! ### Row-scaled integer matrices -/

section RowScaled

variable {m n : Type*}

/-- `M` is row-scaled integral with bounds `X, Dd`: multiplying row `i` by a positive integer `d i ≤ Dd` gives an
integer matrix `M'` with entries at most `X` in absolute value. -/
def IsRowScaledInt (M : Matrix m n ℚ) (X Dd : ℕ) : Prop :=
  ∃ (d : m → ℕ) (M' : Matrix m n ℤ), (∀ i, 0 < d i ∧ d i ≤ Dd) ∧ (∀ i j, |M' i j| ≤ X) ∧
    ∀ i j, (M' i j : ℚ) = d i * M i j

/-- Row-scaling bounds can be weakened. -/
theorem IsRowScaledInt.mono {M : Matrix m n ℚ} {X Dd X' Dd' : ℕ} (hM : IsRowScaledInt M X Dd) (hX : X ≤ X')
    (hD : Dd ≤ Dd') : IsRowScaledInt M X' Dd' := by
  obtain ⟨d, M', hd, hM', h⟩ := hM
  exact ⟨d, M', fun i => ⟨(hd i).1, (hd i).2.trans hD⟩, fun i j => (hM' i j).trans (by exact_mod_cast hX), h⟩

/-- **Row clearing**: a matrix with entries of height at most `2 ^ h` is row-scaled integral with bounds
`2 ^ ((|n| + 1) h)` and `2 ^ (|n| h)` (each row multiplied by the product of its denominators, as in cslib-frontier's
`clearDenoms`). -/
theorem isRowScaledInt_of_ratHeightLE [Fintype n] {M : Matrix m n ℚ} {h : ℕ} (hM : ∀ i j, RatHeightLE h (M i j)) :
    IsRowScaledInt M (2 ^ ((Fintype.card n + 1) * h)) (2 ^ (Fintype.card n * h)) := by
  have hrow := fun i => hasCommonDen_of_ratHeightLE (hM i)
  unfold HasCommonDen at hrow
  choose u e he heE hu hv using hrow
  refine ⟨e, Matrix.of u, fun i => ⟨he i, heE i⟩, fun i j => hu i j, fun i j => ?_⟩
  have he' : ((e i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (he i).ne'
  rw [hv i j, Matrix.of_apply]
  field_simp

/-- An integer matrix with entries at most `X` is row-scaled integral with bounds `X` and `1`. -/
theorem isRowScaledInt_of_int {M : Matrix m n ℚ} {X : ℕ} (hM : ∀ i j, ∃ z : ℤ, M i j = z ∧ |z| ≤ X) :
    IsRowScaledInt M X 1 := by
  choose z hz hzX using hM
  exact ⟨fun _ => 1, Matrix.of z, fun _ => ⟨one_pos, le_rfl⟩, hzX, fun i j => by simp [hz]⟩

/-- A vector with common-denominator bounds `2 ^ a, 2 ^ e` has entries of height at most `2 ^ max a e`. -/
theorem HasCommonDen.ratHeightLE {ι : Type*} {v : ι → ℚ} {a e : ℕ} (hv : HasCommonDen v (2 ^ a) (2 ^ e)) (i : ι) :
    RatHeightLE (max a e) (v i) := by
  obtain ⟨h1, h2⟩ := hv.num_den_le i
  exact ⟨h1.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)),
    h2.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))⟩

/-- **Products with a row-scaled integral matrix**: if `M` is row-scaled integral with bounds `X, Dd` and `v` has
bounds `U, E`, every entry of `M v` has numerator at most `|n| X U` and denominator at most `Dd E`
(`(M (u / e))ᵢ = (M' u)ᵢ / (dᵢ e)`). -/
theorem num_den_mulVec_le [Fintype n] {M : Matrix m n ℚ} {X Dd : ℕ} (hM : IsRowScaledInt M X Dd) {v : n → ℚ}
    {U E : ℕ} (hv : HasCommonDen v U E) (i : m) :
    ((M *ᵥ v) i).num.natAbs ≤ Fintype.card n * (X * U) ∧ ((M *ᵥ v) i).den ≤ Dd * E := by
  obtain ⟨d, M', hd, hM', h⟩ := hM
  obtain ⟨u, e, he, heE, hu, hvu⟩ := hv
  have hdi : ((d i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (hd i).1.ne'
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have heq : (M *ᵥ v) i = ((∑ j, M' i j * u j : ℤ) : ℚ) / (((d i * e : ℕ) : ℤ) : ℚ) := by
    rw [Matrix.mulVec, dotProduct]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hvu j, eq_div_iff (mul_ne_zero hdi he'), h i j]
    field_simp
  have h1 := natAbs_num_le_and_den_le_of_eq_div (by exact_mod_cast (Nat.mul_pos (hd i).1 he).ne') heq
  refine ⟨h1.1.trans ?_, h1.2.trans ?_⟩
  · have h2 : |∑ j, M' i j * u j| ≤ ((Fintype.card n * (X * U) : ℕ) : ℤ) := by
      calc |∑ j, M' i j * u j| ≤ ∑ j, |M' i j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : n, ((X : ℤ) * U) := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_mul (hM' i j) (hu j) (abs_nonneg _) (by positivity)
        _ = ((Fintype.card n * (X * U) : ℕ) : ℤ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            push_cast
            ring
    have h3 : (((∑ j, M' i j * u j).natAbs : ℕ) : ℤ) ≤ ((Fintype.card n * (X * U) : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact h2
    exact_mod_cast h3
  · rw [Int.natAbs_natCast]
    exact Nat.mul_le_mul (hd i).2 heE

/-- **Products with an integer matrix keep the common denominator**: if `M` is row-scaled integral with bounds `X, 1`
(an integer matrix) and `v` has bounds `U, E`, then `M v` has bounds `|n| X U, E`. -/
theorem hasCommonDen_mulVec [Fintype n] {M : Matrix m n ℚ} {X : ℕ} (hM : IsRowScaledInt M X 1) {v : n → ℚ}
    {U E : ℕ} (hv : HasCommonDen v U E) : HasCommonDen (M *ᵥ v) (Fintype.card n * (X * U)) E := by
  obtain ⟨d, M', hd, hM', h⟩ := hM
  obtain ⟨u, e, he, heE, hu, hvu⟩ := hv
  have hd1 : ∀ i, d i = 1 := fun i => le_antisymm (hd i).2 (hd i).1
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  refine ⟨fun i => ∑ j, M' i j * u j, e, he, heE, fun i => ?_, fun i => ?_⟩
  · calc |∑ j, M' i j * u j| ≤ ∑ j, |M' i j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : n, ((X : ℤ) * U) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hM' i j) (hu j) (abs_nonneg _) (by positivity)
      _ = ((Fintype.card n * (X * U) : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          push_cast
          ring
  · rw [Matrix.mulVec, dotProduct]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hvu j, show M i j = M' i j by rw [h i j, hd1 i, Nat.cast_one, one_mul]]
    field_simp

end RowScaled

/-! ### Bounds on minors (Hadamard type) and their bit lengths -/

section MinorBounds

/-- **Hadamard-type bound**: an `r × r` minor of an integer matrix with entries at most `x` in absolute value is at
most `r! xʳ` in absolute value. -/
theorem abs_det_submatrix_le {m n : Type*} (A : Matrix m n ℤ) {r : ℕ} (I : Fin r → m) (J : Fin r → n) {x : ℤ}
    (hA : ∀ i j, |A i j| ≤ x) : |(A.submatrix I J).det| ≤ r.factorial * x ^ r := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := A.submatrix I J) (x := x)
    (fun i j => by simpa using hA (I i) (J j))
  simpa [Fintype.card_fin, nsmul_eq_mul] using h

/-- The bound `r! Xʳ` on an `r × r` minor of an integer matrix with entries at most `X` (`abs_det_submatrix_le`). -/
def minorDetBound (r X : ℕ) : ℕ := r.factorial * X ^ r

/-- The bound `r² r! (X + 1)ʳ` on the entries of the integer pseudo-inverse of an `r × r` minor of an integer matrix
with entries at most `X` (S2's `abs_minorPinv_apply_le`). -/
def minorPinvBound (r X : ℕ) : ℕ := r ^ 2 * (r.factorial * (X + 1) ^ r)

/-- The bound `r! (X + 1)ʳ + k r² r! (X + 1)ʳ X` on the entries of the integer kernel matrix of an `r × r` minor of an
integer `k × l` matrix with entries at most `X` (S2's `abs_minorKernel_apply_le`). -/
def minorKerBound (k r X : ℕ) : ℕ := r.factorial * (X + 1) ^ r + k * (r ^ 2 * (r.factorial * (X + 1) ^ r) * X)

/-- The exponent `R (R + c + 3)`: for minors of size at most `R` of an integer matrix with entries at most `2 ^ c`,
`minorDetBound` and `minorPinvBound` are at most `2 ^ minorExp R c`. -/
def minorExp (R c : ℕ) : ℕ := R * (R + c + 3)

/-- `minorExp` is monotone in both arguments. -/
theorem minorExp_mono {R R' c c' : ℕ} (hR : R ≤ R') (hc : c ≤ c') : minorExp R c ≤ minorExp R' c' := by
  unfold minorExp
  gcongr

private theorem factorial_le_two_pow_mul_self (r : ℕ) : r.factorial ≤ 2 ^ (r * r) :=
  (Nat.factorial_le_pow r).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le r)

private theorem succ_pow_le_two_pow {X c : ℕ} (hX : X ≤ 2 ^ c) (r : ℕ) : (X + 1) ^ r ≤ 2 ^ ((c + 1) * r) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ r
  have : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  rw [pow_succ]
  omega

/-- For `r ≤ R` and `X ≤ 2 ^ c`: `r! Xʳ ≤ 2 ^ minorExp R c` (from `r! ≤ 2^{r²}`). -/
theorem minorDetBound_le_two_pow {r R X c : ℕ} (hr : r ≤ R) (hX : X ≤ 2 ^ c) :
    minorDetBound r X ≤ 2 ^ minorExp R c := by
  have h2 : X ^ r ≤ 2 ^ (c * r) := by rw [pow_mul]; exact Nat.pow_le_pow_left hX r
  calc minorDetBound r X ≤ 2 ^ (r * r) * 2 ^ (c * r) := Nat.mul_le_mul (factorial_le_two_pow_mul_self r) h2
    _ = 2 ^ (r * r + c * r) := (pow_add _ _ _).symm
    _ ≤ 2 ^ minorExp R c := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h1 := Nat.mul_le_mul hr hr
        have h3 := Nat.mul_le_mul_left c hr
        unfold minorExp
        nlinarith

/-- For `r ≤ R` and `X ≤ 2 ^ c`: `r² r! (X + 1)ʳ ≤ 2 ^ minorExp R c` (from `r² ≤ 2^{2r}`, `r! ≤ 2^{r²}` and
`X + 1 ≤ 2^{c+1}`). -/
theorem minorPinvBound_le_two_pow {r R X c : ℕ} (hr : r ≤ R) (hX : X ≤ 2 ^ c) :
    minorPinvBound r X ≤ 2 ^ minorExp R c := by
  have h1 : r ^ 2 ≤ 2 ^ (2 * r) := by
    calc r ^ 2 ≤ (2 ^ r) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 2 ^ (2 * r) := by rw [← pow_mul, mul_comm]
  calc minorPinvBound r X ≤ 2 ^ (2 * r) * (2 ^ (r * r) * 2 ^ ((c + 1) * r)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul (factorial_le_two_pow_mul_self r) (succ_pow_le_two_pow hX r))
    _ = 2 ^ (r * (r + c + 3)) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ minorExp R c := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        unfold minorExp
        gcongr

/-- For `r ≤ R` and `X ≤ 2 ^ c`: `minorKerBound k r X ≤ 2 ^ (k + c + minorExp R c)`. -/
theorem minorKerBound_le_two_pow {k r R X c : ℕ} (hr : r ≤ R) (hX : X ≤ 2 ^ c) :
    minorKerBound k r X ≤ 2 ^ (k + c + minorExp R c) := by
  have hA : r.factorial * (X + 1) ^ r ≤ 2 ^ minorExp R c := by
    calc r.factorial * (X + 1) ^ r ≤ 2 ^ (r * r) * 2 ^ ((c + 1) * r) :=
          Nat.mul_le_mul (factorial_le_two_pow_mul_self r) (succ_pow_le_two_pow hX r)
      _ = 2 ^ (r * r + (c + 1) * r) := (pow_add _ _ _).symm
      _ ≤ 2 ^ minorExp R c := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have h1 := Nat.mul_le_mul hr hr
          have h3 := Nat.mul_le_mul_left (c + 1) hr
          unfold minorExp
          nlinarith
  have hB := minorPinvBound_le_two_pow (R := R) (c := c) hr hX
  unfold minorPinvBound at hB
  have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have hc : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  set E := 2 ^ minorExp R c
  calc minorKerBound k r X ≤ E + k * (E * 2 ^ c) := by
        unfold minorKerBound
        gcongr
    _ = E * (1 + k * 2 ^ c) := by ring
    _ ≤ E * (2 ^ k * 2 ^ c) := by
        gcongr
        nlinarith
    _ = 2 ^ (k + c + minorExp R c) := by rw [← pow_add, ← pow_add]; ring_nf

/-- A product of `r` positive integers at most `Dd` is at most `Dd ^ r`. -/
theorem prod_le_pow_of_le {r : ℕ} {f : Fin r → ℕ} {Dd : ℕ} (hf : ∀ a, f a ≤ Dd) : ∏ a, f a ≤ Dd ^ r := by
  have h := Finset.prod_le_pow_card (Finset.univ : Finset (Fin r)) f Dd fun a _ => hf a
  rwa [Finset.card_univ, Fintype.card_fin] at h

end MinorBounds

/-! ### Scaling identities for minors, pseudo-inverses and kernel matrices -/

section Scaling

variable {m n : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R]

/-- `(diag(d) A)[I, J] = diag(d ∘ I) A[I, J]`. -/
theorem diagonal_mul_submatrix (d : m → R) (A : Matrix m n R) {r : ℕ} (I : Fin r → m) (J : Fin r → n) :
    (diagonal d * A).submatrix I J = diagonal (d ∘ I) * A.submatrix I J := by
  ext a b
  simp [Matrix.diagonal_mul]

/-- `det (diag(d) A)[I, J] = (∏ₐ d (I a)) det A[I, J]`. -/
theorem det_diagonal_mul_submatrix (d : m → R) (A : Matrix m n R) {r : ℕ} (I : Fin r → m) (J : Fin r → n) :
    ((diagonal d * A).submatrix I J).det = (∏ a, d (I a)) * (A.submatrix I J).det := by
  rw [diagonal_mul_submatrix, Matrix.det_mul, Matrix.det_diagonal]
  rfl

variable [DecidableEq n]

/-- **Row scaling and the pseudo-inverse**: `minorPinv (diag(d) A) I J · diag(d) = (∏ₐ d (I a)) minorPinv A I J`. -/
theorem minorPinv_diagonal_mul_mul_diagonal (d : m → R) (A : Matrix m n R) {r : ℕ} (I : Fin r → m)
    (J : Fin r → n) :
    minorPinv (diagonal d * A) I J * diagonal d = (∏ a, d (I a)) • minorPinv A I J := by
  have hπ : (diagonal (d ∘ I)).adjugate * ((1 : Matrix m m R).submatrix I id * diagonal d) =
      (∏ a, d (I a)) • (1 : Matrix m m R).submatrix I id := by
    rw [adjugate_diagonal]
    ext a i
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul, id_eq]
    by_cases h : I a = i
    · subst h
      rw [Matrix.one_apply_eq, mul_one, one_mul]
      exact Finset.prod_erase_mul Finset.univ (d ∘ I) (Finset.mem_univ a)
    · rw [Matrix.one_apply_ne h, zero_mul, mul_zero, mul_zero]
  rw [minorPinv, minorPinv, diagonal_mul_submatrix, adjugate_mul_distrib]
  simp only [Matrix.mul_assoc]
  rw [hπ, Matrix.mul_smul, Matrix.mul_smul]

/-- **Row scaling and the kernel matrix**: `minorKernel (diag(d) A) I J = (∏ₐ d (I a)) minorKernel A I J`. -/
theorem minorKernel_diagonal_mul (d : m → R) (A : Matrix m n R) {r : ℕ} (I : Fin r → m) (J : Fin r → n) :
    minorKernel (diagonal d * A) I J = (∏ a, d (I a)) • minorKernel A I J := by
  have h1 : minorPinv (diagonal d * A) I J * (diagonal d * A) = (∏ a, d (I a)) • (minorPinv A I J * A) := by
    rw [← Matrix.mul_assoc, minorPinv_diagonal_mul_mul_diagonal, Matrix.smul_mul]
  rw [minorKernel, minorKernel, h1, det_diagonal_mul_submatrix, smul_sub, smul_smul]

end Scaling

/-! ### The derived operations of a maximal-minor finder over `ℚ` -/

namespace MaxMinorFinder

section Derived

variable (F : MaxMinorFinder ℚ) {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n]

/-- The size of the minor found is the rank, at most the number of columns. -/
theorem size_find_le_card_width (M : Matrix m n ℚ) : (F.find M).size ≤ Fintype.card n := by
  rw [(F.spec M).2]
  exact Matrix.rank_le_card_width M

/-- The size of the minor found is the rank, at most the number of rows. -/
theorem size_find_le_card_height (M : Matrix m n ℚ) : (F.find M).size ≤ Fintype.card m := by
  rw [(F.spec M).2]
  exact Matrix.rank_le_card_height M

omit [Fintype n] [FinEnum m] [FinEnum n] in
private theorem rowScaled_map_eq [DecidableEq m] {M : Matrix m n ℚ} {d : m → ℕ} {M' : Matrix m n ℤ}
    (h : ∀ i j, (M' i j : ℚ) = d i * M i j) :
    M'.map (Int.cast : ℤ → ℚ) = diagonal (fun i => (d i : ℚ)) * M := by
  ext i j
  rw [Matrix.map_apply, h, Matrix.diagonal_mul]

/-- **The determinant of the minor under row scaling**: if `diag(d) M = M'`, then `δ = δ' / Δ`, where `δ'` is the
determinant of the minor of `M'` and `Δ = ∏ₐ d (I a)`. -/
theorem delta_eq_div_of_rowScaled (M : Matrix m n ℚ) {d : m → ℕ} {M' : Matrix m n ℤ} (hd : ∀ i, 0 < d i)
    (h : ∀ i j, (M' i j : ℚ) = d i * M i j) :
    F.delta M = (((M'.submatrix (F.find M).rows (F.find M).cols).det : ℤ) : ℚ) /
      ((∏ a, d ((F.find M).rows a) : ℕ) : ℚ) := by
  classical
  have hΔ : ((∏ a, d ((F.find M).rows a) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun a _ => hd ((F.find M).rows a)).ne'
  rw [eq_div_iff hΔ, Int.cast_det, ← Matrix.submatrix_map, rowScaled_map_eq h, det_diagonal_mul_submatrix, delta,
    Nat.cast_prod, mul_comm]

/-- **Bounds for the determinant `δ` of the minor**: for `M` row-scaled integral with bounds `X, Dd` and a minor of
size `r`, the numerator of `δ` is at most `r! Xʳ` and its denominator at most `Ddʳ`. -/
theorem num_den_delta_le (M : Matrix m n ℚ) {X Dd : ℕ} (hM : IsRowScaledInt M X Dd) :
    (F.delta M).num.natAbs ≤ minorDetBound (F.find M).size X ∧ (F.delta M).den ≤ Dd ^ (F.find M).size := by
  obtain ⟨d, M', hd, hM', h⟩ := hM
  have hΔpos : 0 < ∏ a, d ((F.find M).rows a) := Finset.prod_pos fun a _ => (hd _).1
  have h1 := natAbs_num_le_and_den_le_of_eq_div (x := F.delta M)
    (a := (M'.submatrix (F.find M).rows (F.find M).cols).det)
    (e := ((∏ a, d ((F.find M).rows a) : ℕ) : ℤ)) (by exact_mod_cast hΔpos.ne')
    (by rw [delta_eq_div_of_rowScaled F M (fun i => (hd i).1) h, Int.cast_natCast])
  refine ⟨h1.1.trans ?_, h1.2.trans ?_⟩
  · have h2 := abs_det_submatrix_le M' (F.find M).rows (F.find M).cols (x := X) hM'
    have h3 : (((M'.submatrix (F.find M).rows (F.find M).cols).det.natAbs : ℕ) : ℤ) ≤
        (minorDetBound (F.find M).size X : ℕ) := by
      rw [Int.natCast_natAbs]
      unfold minorDetBound
      push_cast
      exact h2
    exact_mod_cast h3
  · rw [Int.natAbs_natCast]
    exact prod_le_pow_of_le fun a => (hd _).2

/-- `num_den_delta_le` with bounds `2 ^ c` and `2 ^ c'`: the numerator of `δ` is at most `2 ^ minorExp |n| c` and its
denominator at most `2 ^ (|n| c')`. -/
theorem num_den_delta_le_pow (M : Matrix m n ℚ) {c c' : ℕ} (hM : IsRowScaledInt M (2 ^ c) (2 ^ c')) :
    (F.delta M).num.natAbs ≤ 2 ^ minorExp (Fintype.card n) c ∧
      (F.delta M).den ≤ 2 ^ (Fintype.card n * c') := by
  obtain ⟨h1, h2⟩ := F.num_den_delta_le M hM
  refine ⟨h1.trans (minorDetBound_le_two_pow (F.size_find_le_card_width M) le_rfl), h2.trans ?_⟩
  rw [← pow_mul, mul_comm c']
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (F.size_find_le_card_width M))

variable [DecidableEq m] [DecidableEq n]

/-- **The pseudo-inverse under row scaling**: if `diag(d) M = M'`, then `M♯ⱼᵢ = M'♯ⱼᵢ dᵢ / Δ`, where `M'♯` is the
integer pseudo-inverse of the same minor of `M'` and `Δ = ∏ₐ d (I a)`. -/
theorem pinv_apply_eq_of_rowScaled (M : Matrix m n ℚ) {d : m → ℕ} {M' : Matrix m n ℤ} (hd : ∀ i, 0 < d i)
    (h : ∀ i j, (M' i j : ℚ) = d i * M i j) (j : n) (i : m) :
    F.pinv M j i = ((minorPinv M' (F.find M).rows (F.find M).cols j i : ℤ) : ℚ) * d i /
      ((∏ a, d ((F.find M).rows a) : ℕ) : ℚ) := by
  have hΔ : ((∏ a, d ((F.find M).rows a) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun a _ => hd ((F.find M).rows a)).ne'
  have key := minorPinv_diagonal_mul_mul_diagonal (fun i => (d i : ℚ)) M (F.find M).rows (F.find M).cols
  rw [← rowScaled_map_eq h, ← minorPinv_map_intCast] at key
  have h1 := congrFun (congrFun key j) i
  rw [Matrix.mul_diagonal, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1
  rw [eq_div_iff hΔ, pinv, Nat.cast_prod, h1, mul_comm]

/-- **Bounds for the entries of the pseudo-inverse `M♯`**: for `M` row-scaled integral with bounds `X, Dd` and a minor
of size `r`, every entry of `M♯` has numerator at most `r² r! (X + 1)ʳ Dd` and denominator at most `Ddʳ`. -/
theorem num_den_pinv_le (M : Matrix m n ℚ) {X Dd : ℕ} (hM : IsRowScaledInt M X Dd) (j : n) (i : m) :
    (F.pinv M j i).num.natAbs ≤ minorPinvBound (F.find M).size X * Dd ∧
      (F.pinv M j i).den ≤ Dd ^ (F.find M).size := by
  obtain ⟨d, M', hd, hM', h⟩ := hM
  have hΔpos : 0 < ∏ a, d ((F.find M).rows a) := Finset.prod_pos fun a _ => (hd _).1
  have h1 := natAbs_num_le_and_den_le_of_eq_div (x := F.pinv M j i)
    (a := minorPinv M' (F.find M).rows (F.find M).cols j i * (d i : ℤ))
    (e := ((∏ a, d ((F.find M).rows a) : ℕ) : ℤ)) (by exact_mod_cast hΔpos.ne')
    (by rw [pinv_apply_eq_of_rowScaled F M (fun i => (hd i).1) h, Int.cast_natCast, Int.cast_mul, Int.cast_natCast])
  refine ⟨h1.1.trans ?_, h1.2.trans ?_⟩
  · have h2 := abs_minorPinv_apply_le M' (F.find M).rows (F.find M).cols hM' j i
    have h3 : ((minorPinv M' (F.find M).rows (F.find M).cols j i * (d i : ℤ)).natAbs : ℤ) ≤
        (minorPinvBound (F.find M).size X * Dd : ℕ) := by
      rw [Int.natCast_natAbs, abs_mul, Int.abs_natCast]
      unfold minorPinvBound
      push_cast
      exact mul_le_mul h2 (by exact_mod_cast (hd i).2) (by positivity) (by positivity)
    exact_mod_cast h3
  · rw [Int.natAbs_natCast]
    exact prod_le_pow_of_le fun a => (hd _).2

/-- `num_den_pinv_le` with bounds `2 ^ c` and `2 ^ c'`. -/
theorem num_den_pinv_le_pow (M : Matrix m n ℚ) {c c' : ℕ} (hM : IsRowScaledInt M (2 ^ c) (2 ^ c')) (j : n)
    (i : m) :
    (F.pinv M j i).num.natAbs ≤ 2 ^ (minorExp (Fintype.card n) c + c') ∧
      (F.pinv M j i).den ≤ 2 ^ (Fintype.card n * c') := by
  obtain ⟨h1, h2⟩ := F.num_den_pinv_le M hM j i
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul_right _ (minorPinvBound_le_two_pow (F.size_find_le_card_width M) le_rfl)
  · rw [← pow_mul, mul_comm c']
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (F.size_find_le_card_width M))

/-- **The kernel matrix under row scaling**: if `diag(d) M = M'`, then `(δ 1 − M♯ M)ᵢⱼ = κ'ᵢⱼ / Δ`, where `κ'` is the
integer kernel matrix of the same minor of `M'` and `Δ = ∏ₐ d (I a)`. -/
theorem minorKernel_apply_eq_of_rowScaled (M : Matrix m n ℚ) {d : m → ℕ} {M' : Matrix m n ℤ} (hd : ∀ i, 0 < d i)
    (h : ∀ i j, (M' i j : ℚ) = d i * M i j) (i j : n) :
    minorKernel M (F.find M).rows (F.find M).cols i j =
      ((minorKernel M' (F.find M).rows (F.find M).cols i j : ℤ) : ℚ) / ((∏ a, d ((F.find M).rows a) : ℕ) : ℚ) := by
  have hΔ : ((∏ a, d ((F.find M).rows a) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun a _ => hd ((F.find M).rows a)).ne'
  have key := minorKernel_diagonal_mul (fun i => (d i : ℚ)) M (F.find M).rows (F.find M).cols
  rw [← rowScaled_map_eq h, ← minorKernel_map_intCast] at key
  have h1 := congrFun (congrFun key i) j
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1
  rw [eq_div_iff hΔ, Nat.cast_prod, h1, mul_comm]

/-- **Bounds for the kernel vectors**: for `M` row-scaled integral with bounds `X, Dd` and a minor of size `r`, every
vector of `F.kerList M` has an integer numerator vector bounded by `minorKerBound |m| r X` over a common denominator at
most `Ddʳ`. -/
theorem hasCommonDen_of_mem_kerList (M : Matrix m n ℚ) {X Dd : ℕ} (hM : IsRowScaledInt M X Dd) {v : n → ℚ}
    (hv : v ∈ F.kerList M) :
    HasCommonDen v (minorKerBound (Fintype.card m) (F.find M).size X) (Dd ^ (F.find M).size) := by
  obtain ⟨d, M', hd, hM', h⟩ := hM
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hv
  refine ⟨fun i => minorKernel M' (F.find M).rows (F.find M).cols i j, ∏ a, d ((F.find M).rows a),
    Finset.prod_pos fun a _ => (hd _).1, prod_le_pow_of_le fun a => (hd _).2, fun i => ?_, fun i => ?_⟩
  · have h2 := abs_minorKernel_apply_le M' (F.find M).rows (F.find M).cols hM' i j
    unfold minorKerBound
    push_cast
    exact h2
  · exact F.minorKernel_apply_eq_of_rowScaled M (fun i => (hd i).1) h i j

/-- `hasCommonDen_of_mem_kerList` with bounds `2 ^ c` and `2 ^ c'`. -/
theorem hasCommonDen_of_mem_kerList_pow (M : Matrix m n ℚ) {c c' : ℕ} (hM : IsRowScaledInt M (2 ^ c) (2 ^ c'))
    {v : n → ℚ} (hv : v ∈ F.kerList M) :
    HasCommonDen v (2 ^ (Fintype.card m + c + minorExp (Fintype.card n) c)) (2 ^ (Fintype.card n * c')) := by
  refine (F.hasCommonDen_of_mem_kerList M hM hv).mono
    (minorKerBound_le_two_pow (F.size_find_le_card_width M) le_rfl) ?_
  rw [← pow_mul, mul_comm c']
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (F.size_find_le_card_width M))

/-- **Bounds for preimages** (the step of the Wong chains): for `M` row-scaled integral with bounds `X, Dd` and a minor
of size `r`, if `w` has an integer numerator vector bounded by `U` over a common denominator at most `E`, then
`F.pre M w = δ⁻¹ M♯ w` has an integer numerator vector bounded by `|m| · r² r! (X + 1)ʳ · Dd · U` over a common
denominator at most `r! Xʳ · E`. Explicitly `pre M (u / e) = M'♯ (d ⊙ u) / (δ' e)`. The factors do not depend on
`w`, so along a chain of preimages the bit lengths add up. -/
theorem hasCommonDen_pre (M : Matrix m n ℚ) {X Dd : ℕ} (hM : IsRowScaledInt M X Dd) {w : m → ℚ} {U E : ℕ}
    (hw : HasCommonDen w U E) :
    HasCommonDen (F.pre M w) (Fintype.card m * (minorPinvBound (F.find M).size X * Dd * U))
      (minorDetBound (F.find M).size X * E) := by
  obtain ⟨d, M', hd, hM', h⟩ := hM
  obtain ⟨u, e, he, heE, hu, hwu⟩ := hw
  set δ' : ℤ := (M'.submatrix (F.find M).rows (F.find M).cols).det with hδ'def
  set P := minorPinv M' (F.find M).rows (F.find M).cols with hPdef
  set Δ : ℕ := ∏ a, d ((F.find M).rows a) with hΔdef
  have hΔ : (Δ : ℚ) ≠ 0 := by exact_mod_cast (Finset.prod_pos fun a _ => (hd ((F.find M).rows a)).1).ne'
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hdelta := F.delta_eq_div_of_rowScaled M (fun i => (hd i).1) h
  have hδ'0 : δ' ≠ 0 := by
    intro h0
    apply F.delta_ne_zero M
    rw [hdelta, ← hδ'def, h0, Int.cast_zero, zero_div]
  have hδq : (δ' : ℚ) ≠ 0 := by exact_mod_cast hδ'0
  set N : n → ℤ := fun j => ∑ i, P j i * d i * u i with hNdef
  refine ⟨fun j => δ'.sign * N j, δ'.natAbs * e, Nat.mul_pos (Int.natAbs_pos.mpr hδ'0) he, ?_, fun j => ?_,
    fun j => ?_⟩
  · refine Nat.mul_le_mul ?_ heE
    have h2 := abs_det_submatrix_le M' (F.find M).rows (F.find M).cols (x := X) hM'
    have h3 : ((δ'.natAbs : ℕ) : ℤ) ≤ (minorDetBound (F.find M).size X : ℕ) := by
      rw [Int.natCast_natAbs]
      unfold minorDetBound
      push_cast
      exact h2
    exact_mod_cast h3
  · rw [abs_mul, Int.abs_sign_of_ne_zero hδ'0, one_mul]
    have hP := abs_minorPinv_apply_le M' (F.find M).rows (F.find M).cols hM'
    calc |N j| ≤ ∑ i, |P j i * d i * u i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : m, ((minorPinvBound (F.find M).size X : ℕ) : ℤ) * Dd * U := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul, Int.abs_natCast]
          have h4 : |P j i| ≤ ((minorPinvBound (F.find M).size X : ℕ) : ℤ) := by
            unfold minorPinvBound
            push_cast
            exact hP j i
          have h5 : ((d i : ℕ) : ℤ) ≤ Dd := by exact_mod_cast (hd i).2
          have h6 := hu i
          gcongr
      _ = ((Fintype.card m * (minorPinvBound (F.find M).size X * Dd * U) : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          push_cast
          ring
  · have hsum : ∑ i, F.pinv M j i * w i = ((N j : ℤ) : ℚ) / ((Δ : ℚ) * e) := by
      rw [hNdef]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [F.pinv_apply_eq_of_rowScaled M (fun i => (hd i).1) h, hwu i, ← hΔdef, ← hPdef]
      field_simp
    have hnat : ((δ'.natAbs : ℕ) : ℚ) = (δ'.sign : ℚ) * δ' := by
      rw [Nat.cast_natAbs, ← Int.sign_mul_self_eq_abs]
      push_cast
      rfl
    have hpre : F.pre M w j = ((N j : ℤ) : ℚ) / ((δ' : ℚ) * e) := by
      change (F.delta M)⁻¹ * ∑ i, F.pinv M j i * w i = _
      rw [hsum, hdelta, ← hδ'def, ← hΔdef]
      field_simp
    have hden : ((δ'.natAbs * e : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Int.natAbs_pos.mpr hδ'0) he).ne'
    rw [hpre, div_eq_div_iff (mul_ne_zero hδq he') hden, Nat.cast_mul, hnat, Int.cast_mul]
    ring

/-- **Preimages with power-of-two bounds**: for `M` row-scaled integral with bounds `2 ^ c` and `2 ^ c'`, if `w` has
bounds `2 ^ a` and `2 ^ e`, then `F.pre M w` has bounds `2 ^ (a + |m| + c' + minorExp |n| c)` and
`2 ^ (e + minorExp |n| c)`. The exponents grow additively, by amounts independent of `w`. -/
theorem hasCommonDen_pre_pow (M : Matrix m n ℚ) {c c' : ℕ} (hM : IsRowScaledInt M (2 ^ c) (2 ^ c')) {w : m → ℚ}
    {a e : ℕ} (hw : HasCommonDen w (2 ^ a) (2 ^ e)) :
    HasCommonDen (F.pre M w) (2 ^ (a + (Fintype.card m + c' + minorExp (Fintype.card n) c)))
      (2 ^ (e + minorExp (Fintype.card n) c)) := by
  refine (F.hasCommonDen_pre M hM hw).mono ?_ ?_
  · have h1 : Fintype.card m ≤ 2 ^ Fintype.card m := Nat.lt_two_pow_self.le
    have h2 := minorPinvBound_le_two_pow (R := Fintype.card n) (X := 2 ^ c) (c := c)
      (F.size_find_le_card_width M) le_rfl
    calc Fintype.card m * (minorPinvBound (F.find M).size (2 ^ c) * 2 ^ c' * 2 ^ a)
        ≤ 2 ^ Fintype.card m * (2 ^ minorExp (Fintype.card n) c * 2 ^ c' * 2 ^ a) := by gcongr
      _ = 2 ^ (a + (Fintype.card m + c' + minorExp (Fintype.card n) c)) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          ring_nf
  · rw [pow_add, mul_comm (2 ^ e)]
    exact Nat.mul_le_mul_right _ (minorDetBound_le_two_pow (F.size_find_le_card_width M) le_rfl)

/-- **The vector `M♯ w`** (computed by the membership test `inRange`): for `M` row-scaled integral with bounds `X, Dd`
and a minor of size `r`, if `w` has bounds `U, E`, then `M♯ w` has an integer numerator vector bounded by
`|m| · r² r! (X + 1)ʳ · Dd · U` over a common denominator at most `Ddʳ E`. -/
theorem hasCommonDen_pinv_mulVec (M : Matrix m n ℚ) {X Dd : ℕ} (hM : IsRowScaledInt M X Dd) {w : m → ℚ}
    {U E : ℕ} (hw : HasCommonDen w U E) :
    HasCommonDen (F.pinv M *ᵥ w) (Fintype.card m * (minorPinvBound (F.find M).size X * Dd * U))
      (Dd ^ (F.find M).size * E) := by
  obtain ⟨d, M', hd, hM', h⟩ := hM
  obtain ⟨u, e, he, heE, hu, hwu⟩ := hw
  have hΔpos : 0 < ∏ a, d ((F.find M).rows a) := Finset.prod_pos fun a _ => (hd _).1
  have hΔ : ((∏ a, d ((F.find M).rows a) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hΔpos.ne'
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hP := abs_minorPinv_apply_le M' (F.find M).rows (F.find M).cols hM'
  refine ⟨fun j => ∑ i, minorPinv M' (F.find M).rows (F.find M).cols j i * d i * u i,
    (∏ a, d ((F.find M).rows a)) * e, Nat.mul_pos hΔpos he,
    Nat.mul_le_mul (prod_le_pow_of_le fun a => (hd _).2) heE, fun j => ?_, fun j => ?_⟩
  · calc |∑ i, minorPinv M' (F.find M).rows (F.find M).cols j i * d i * u i|
        ≤ ∑ i, |minorPinv M' (F.find M).rows (F.find M).cols j i * d i * u i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : m, ((minorPinvBound (F.find M).size X : ℕ) : ℤ) * Dd * U := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul, Int.abs_natCast]
          have h4 : |minorPinv M' (F.find M).rows (F.find M).cols j i| ≤
              ((minorPinvBound (F.find M).size X : ℕ) : ℤ) := by
            unfold minorPinvBound
            push_cast
            exact hP j i
          have h5 : ((d i : ℕ) : ℤ) ≤ Dd := by exact_mod_cast (hd i).2
          have h6 := hu i
          gcongr
      _ = ((Fintype.card m * (minorPinvBound (F.find M).size X * Dd * U) : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          push_cast
          ring
  · change ∑ i, F.pinv M j i * w i = _
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [F.pinv_apply_eq_of_rowScaled M (fun i => (hd i).1) h, hwu i, Nat.cast_prod]
    rw [Nat.cast_prod] at hΔ
    field_simp

omit [DecidableEq m] [DecidableEq n] in
/-- **The vector `δ w`** (computed by the membership test `inRange`): for `M` row-scaled integral with bounds `X, Dd`
and a minor of size `r`, if `w` has bounds `U, E`, every entry of `δ w` has numerator at most `r! Xʳ U` and
denominator at most `Ddʳ E`. -/
theorem num_den_delta_smul_le (M : Matrix m n ℚ) {X Dd : ℕ} (hM : IsRowScaledInt M X Dd) {w : m → ℚ} {U E : ℕ}
    (hw : HasCommonDen w U E) (i : m) :
    ((F.delta M • w) i).num.natAbs ≤ minorDetBound (F.find M).size X * U ∧
      ((F.delta M • w) i).den ≤ Dd ^ (F.find M).size * E := by
  obtain ⟨hδn, hδd⟩ := F.num_den_delta_le M hM
  obtain ⟨hwn, hwd⟩ := hw.num_den_le i
  rw [Pi.smul_apply, smul_eq_mul]
  exact ⟨(Rat.natAbs_num_mul_le _ _).trans (Nat.mul_le_mul hδn hwn),
    (Rat.den_mul_le _ _).trans (Nat.mul_le_mul hδd hwd)⟩

/-- **Preimages in bits of the entries**: for `M` with entries of height at most `2 ^ b` and `w` with entries of height
at most `2 ^ h`, every entry of `F.pre M w` has height at most
`2 ^ ((|m| + 1) h + |m| + |n| b + minorExp |n| ((|n| + 1) b))` (clearing denominators of `M` by rows and of `w` by the
product of its denominators, then `hasCommonDen_pre_pow`). -/
theorem ratHeightLE_pre (M : Matrix m n ℚ) {b : ℕ} (hM : ∀ i j, RatHeightLE b (M i j)) {w : m → ℚ} {h : ℕ}
    (hw : ∀ i, RatHeightLE h (w i)) (j : n) :
    RatHeightLE ((Fintype.card m + 1) * h + Fintype.card m + Fintype.card n * b +
      minorExp (Fintype.card n) ((Fintype.card n + 1) * b)) (F.pre M w j) := by
  obtain ⟨hn, hd⟩ := (F.hasCommonDen_pre_pow M (isRowScaledInt_of_ratHeightLE hM)
    (hasCommonDen_of_ratHeightLE hw)).num_den_le j
  have hmh : Fintype.card m * h ≤ (Fintype.card m + 1) * h := Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨hn.trans (Nat.pow_le_pow_right (by norm_num) ?_), hd.trans (Nat.pow_le_pow_right (by norm_num) ?_)⟩
  · omega
  · omega

end Derived

/-- **Basis selection creates no numbers**: every vector of `F.basisList L` is a vector of `L`. -/
theorem mem_of_mem_basisList {K : Type} [Field K] (F : MaxMinorFinder K) {m : Type} [Fintype m] [FinEnum m]
    {L : List (m → K)} {v : m → K} (hv : v ∈ F.basisList L) : v ∈ L := by
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hv
  exact List.get_mem _ _

end MaxMinorFinder

/-! ### The numbers stored by the Bareiss finder -/

section BareissNumbers

/-- The magnitude bound for the numbers stored by the Bareiss finder on a `k × l` matrix with entries of height at most
`2 ^ b`: cslib-frontier's `stageEntryBound` for the cleared table, whose entries are at most `2 ^ ((l + 1) b)`. -/
def bareissEntryBound (k l b : ℕ) : ℕ := stageEntryBound k l (2 ^ ((l + 1) * b))

/-- The bit-length bound `(min k l + 1) (min k l + (l + 1) b + 3) + 2` for the numbers stored by the Bareiss finder on a
`k × l` matrix with entries of height at most `2 ^ b`; it is polynomial in `k`, `l` and `b`. -/
def bareissBits (k l b : ℕ) : ℕ := (min k l + 1) * (min k l + (l + 1) * b + 3) + 2

/-- `bareissEntryBound` is positive. -/
theorem one_le_bareissEntryBound (k l b : ℕ) : 1 ≤ bareissEntryBound k l b := one_le_stageEntryBound _ _ _

/-- The bit length of `bareissEntryBound k l b` is at most `bareissBits k l b` (cslib-frontier's
`size_stageEntryBound_le`). -/
theorem size_bareissEntryBound_le (k l b : ℕ) : (bareissEntryBound k l b).size ≤ bareissBits k l b := by
  have h1 := size_stageEntryBound_le k l (2 ^ ((l + 1) * b))
  have h2 : (min k l + 1).size ≤ min k l + 1 := Nat.size_le_self _
  have h3 : (2 ^ ((l + 1) * b) + 1).size ≤ (l + 1) * b + 2 := by
    rw [Nat.size_le, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    have : 1 ≤ 2 ^ ((l + 1) * b) := Nat.one_le_two_pow
    omega
  unfold bareissEntryBound bareissBits
  calc _ ≤ (min k l + 1) * ((min k l + 1).size + (2 ^ ((l + 1) * b) + 1).size) + 2 := h1
    _ ≤ (min k l + 1) * ((min k l + 1) + ((l + 1) * b + 2)) + 2 := by gcongr
    _ = (min k l + 1) * (min k l + (l + 1) * b + 3) + 2 := by ring

/-- The word-RAM bit-length parameter `⌊log₂ S⌋ + 1` of `S = bareissEntryBound k l b` (the `K` of
`WordRAM/LinAlg/Bareiss.lean`) is at most `bareissBits k l b`. -/
theorem log_bareissEntryBound_add_one_le (k l b : ℕ) :
    Nat.log 2 (bareissEntryBound k l b) + 1 ≤ bareissBits k l b := by
  have h := one_le_bareissEntryBound k l b
  rw [← Nat.size_eq_log_two_add_one (by omega)]
  exact size_bareissEntryBound_le k l b

/-- An integer at most `S` in absolute value has bit length at most that of `S`. -/
theorem size_natAbs_le_of_abs_le {z : ℤ} {S : ℕ} (h : |z| ≤ S) : z.natAbs.size ≤ S.size := by
  refine Nat.size_le_size ?_
  have h1 : (z.natAbs : ℤ) ≤ S := by rw [Int.natCast_natAbs]; exact h
  exact_mod_cast h1

open MaxMinorFinder

variable {m n : Type} [FinEnum m] [FinEnum n]

private theorem bareissTable_toMatrix_height (M : Matrix m n ℚ) {b : ℕ} (hM : ∀ i j, RatHeightLE b (M i j))
    (i : Fin (bareissTable M).numRows) (j : Fin (bareissTable M).numCols) :
    ((bareissTable M).toMatrix i j).num.natAbs ≤ 2 ^ b ∧ ((bareissTable M).toMatrix i j).den ≤ 2 ^ b := by
  rw [RatTable.toMatrix_apply, bareissTable_entry M i.isLt j.isLt]
  exact hM _ _

/-- **The row multipliers of `MaxMinorFinder.bareiss`**: for `M` with entries of height at most `2 ^ b`, every row of
its table is multiplied by at most `2 ^ (|n| b)` (cslib-frontier's `rowDenomProd_le_pow`). -/
theorem rowMultiplier_bareissTable_le (M : Matrix m n ℚ) {b : ℕ} (hM : ∀ i j, RatHeightLE b (M i j))
    (i : Fin (FinEnum.card m)) : rowMultiplier (bareissTable M) i ≤ 2 ^ (FinEnum.card n * b) := by
  have h := rowDenomProd_le_pow (r := normalizedRatRow (bareissTable M) i.val) (b := b) (fun q hq => by
    simp only [normalizedRatRow, List.mem_map, List.mem_range] at hq
    obtain ⟨c, hc, rfl⟩ := hq
    exact (bareissTable_toMatrix_height M hM i ⟨c, hc⟩).2)
  simp only [normalizedRatRow, List.length_map, List.length_range] at h
  exact h

/-- **The cleared integer table of `MaxMinorFinder.bareiss`**: for `M` with entries of height at most `2 ^ b`, the
entries of `clearDenoms (bareissTable M)` are at most `2 ^ ((|n| + 1) b)` in absolute value (cslib-frontier's
`clearDenoms_abs_le`). -/
theorem abs_clearDenoms_bareissTable_le (M : Matrix m n ℚ) {b : ℕ} (hM : ∀ i j, RatHeightLE b (M i j))
    (i : Fin (FinEnum.card m)) (j : Fin (FinEnum.card n)) :
    |(clearDenoms (bareissTable M)).toMatrix i j| ≤ 2 ^ ((FinEnum.card n + 1) * b) := by
  have h := clearDenoms_abs_le (bareissTable M) (b := b) (bareissTable_toMatrix_height M hM) i j
  exact_mod_cast h

/-- **Every intermediate state of `MaxMinorFinder.bareiss`**: for `M` with entries of height at most `2 ^ b`, after
`k ≤ |n|` columns of the elimination (`bareissElimCols`; the final state `bareissState M` is the case `k = |n|`,
`bareissState_eq`), every entry of the table and the pivot determinant are at most `bareissEntryBound |m| |n| b` in
absolute value (cslib-frontier's `bareissInv_entry_bound` for the invariant `bareissElimCols_inv`). -/
theorem bareissElimCols_bound (M : Matrix m n ℚ) {b : ℕ} (hM : ∀ i j, RatHeightLE b (M i j)) {k : ℕ}
    (hk : k ≤ FinEnum.card n) :
    (∀ (i : Fin (FinEnum.card m)) (j : Fin (FinEnum.card n)),
      |(bareissElimCols (clearDenoms (bareissTable M)) k).table.entry i j| ≤
        bareissEntryBound (FinEnum.card m) (FinEnum.card n) b) ∧
      |(bareissElimCols (clearDenoms (bareissTable M)) k).pivotDet| ≤
        bareissEntryBound (FinEnum.card m) (FinEnum.card n) b := by
  have hinv := bareissElimCols_inv (clearDenoms_wellFormed (bareissTable M)) (colLimit := k) hk
  exact bareissInv_entry_bound hinv fun i j => by exact_mod_cast abs_clearDenoms_bareissTable_le M hM i j

/-- **Bit lengths of every number stored by `MaxMinorFinder.bareiss`**: for `M` with entries of height at most `2 ^ b`,
the entries and pivot determinants of every intermediate state, the entries of the cleared table and the row
multipliers have bit length at most `bareissBits |m| |n| b`, a polynomial in `|m|`, `|n|` and `b`. -/
theorem bareissElimCols_size_le (M : Matrix m n ℚ) {b : ℕ} (hM : ∀ i j, RatHeightLE b (M i j)) {k : ℕ}
    (hk : k ≤ FinEnum.card n) :
    (∀ (i : Fin (FinEnum.card m)) (j : Fin (FinEnum.card n)),
      ((bareissElimCols (clearDenoms (bareissTable M)) k).table.entry i j).natAbs.size ≤
        bareissBits (FinEnum.card m) (FinEnum.card n) b) ∧
      (bareissElimCols (clearDenoms (bareissTable M)) k).pivotDet.natAbs.size ≤
        bareissBits (FinEnum.card m) (FinEnum.card n) b ∧
      (∀ (i : Fin (FinEnum.card m)) (j : Fin (FinEnum.card n)),
        ((clearDenoms (bareissTable M)).toMatrix i j).natAbs.size ≤
          bareissBits (FinEnum.card m) (FinEnum.card n) b) ∧
      ∀ i : Fin (FinEnum.card m), (rowMultiplier (bareissTable M) i).size ≤
        bareissBits (FinEnum.card m) (FinEnum.card n) b := by
  obtain ⟨h1, h2⟩ := bareissElimCols_bound M hM hk
  have hS := size_bareissEntryBound_le (FinEnum.card m) (FinEnum.card n) b
  have hpow : ∀ c, c ≤ (FinEnum.card n + 1) * b → (2 ^ c).size ≤ bareissBits (FinEnum.card m) (FinEnum.card n) b := by
    intro c hc
    rw [Nat.size_pow]
    have h3 : (FinEnum.card n + 1) * b + 3 ≤ (min (FinEnum.card m) (FinEnum.card n) + 1) *
        (min (FinEnum.card m) (FinEnum.card n) + (FinEnum.card n + 1) * b + 3) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    unfold bareissBits
    omega
  refine ⟨fun i j => (size_natAbs_le_of_abs_le (h1 i j)).trans hS, (size_natAbs_le_of_abs_le h2).trans hS,
    fun i j => ?_, fun i => ?_⟩
  · refine (size_natAbs_le_of_abs_le (S := 2 ^ ((FinEnum.card n + 1) * b)) ?_).trans (hpow _ le_rfl)
    exact_mod_cast abs_clearDenoms_bareissTable_le M hM i j
  · exact (Nat.size_le_size (rowMultiplier_bareissTable_le M hM i)).trans
      (hpow _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))

/-- **The numerators of the Bareiss updates**: in the step on a column `c` from the state after `k ≤ |n|` columns, the
numerators `e_pc e_ij − e_ic e_pj` of the exact divisions by the previous pivot determinant (transient values of
`bareissStep`) have bit length at most `2 bareissBits |m| |n| b + 2`. -/
theorem bareissElimCols_numerator_size_le (M : Matrix m n ℚ) {b : ℕ} (hM : ∀ i j, RatHeightLE b (M i j)) {k : ℕ}
    (hk : k ≤ FinEnum.card n) (p i : Fin (FinEnum.card m)) (c j : Fin (FinEnum.card n)) :
    ((bareissElimCols (clearDenoms (bareissTable M)) k).table.entry p c *
        (bareissElimCols (clearDenoms (bareissTable M)) k).table.entry i j -
      (bareissElimCols (clearDenoms (bareissTable M)) k).table.entry i c *
        (bareissElimCols (clearDenoms (bareissTable M)) k).table.entry p j).natAbs.size ≤
      2 * bareissBits (FinEnum.card m) (FinEnum.card n) b + 2 := by
  obtain ⟨h1, -⟩ := bareissElimCols_bound M hM hk
  set S := bareissEntryBound (FinEnum.card m) (FinEnum.card n) b with hSdef
  set e := (bareissElimCols (clearDenoms (bareissTable M)) k).table.entry with hedef
  have hab : |e p c * e i j - e i c * e p j| ≤ ((2 * (S * S) : ℕ) : ℤ) := by
    have hS0 : (0 : ℤ) ≤ S := Int.natCast_nonneg S
    calc |e p c * e i j - e i c * e p j| ≤ |e p c * e i j| + |e i c * e p j| := abs_sub _ _
      _ = |e p c| * |e i j| + |e i c| * |e p j| := by rw [abs_mul, abs_mul]
      _ ≤ S * S + S * S := by
          gcongr
          · exact h1 p c
          · exact h1 i j
          · exact h1 i c
          · exact h1 p j
      _ = ((2 * (S * S) : ℕ) : ℤ) := by push_cast; ring
  have h2 := size_natAbs_le_of_abs_le hab
  have h3 := Nat.size_mul_le 2 (S * S)
  have h4 := Nat.size_mul_le S S
  have h5 := size_bareissEntryBound_le (FinEnum.card m) (FinEnum.card n) b
  have h6 : Nat.size 2 ≤ 2 := Nat.size_le.2 (by norm_num)
  rw [← hSdef] at h5
  omega

end BareissNumbers

end ShortestVectorLIP.ShrunkSubspace
