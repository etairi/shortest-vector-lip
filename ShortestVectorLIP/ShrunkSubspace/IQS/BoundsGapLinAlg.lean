import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsChainLoop
import ShortestVectorLIP.WordRAM.LinAlg.RatSolve

/-!
# Bit-length bounds for the word-RAM-only linear algebra of the IQS oracle (stage S5.9a, part 1)

The word-RAM implementation of the [IQS18] shrunk-subspace oracle (stage S5 of milestone M8) refines the Level-F
values of the maximal-minor finder exactly, but computes the canonical ones by other algorithms (plan §5.2): the
determinant `δ = det M[I, J]` of the maximal minor from the Bareiss state, as the pivot determinant over the product of
the row multipliers of the pivot rows, and the adjugate `adj M[I, J]` as `δ · M[I, J]⁻¹`, the inverse column by column
with cslib-frontier's `ratSolve`; its matrix-vector products accumulate partial sums. The S3.9 bounds (`BoundsBase`,
`BoundsChain`, `BoundsChainLoop`) cover the Level-F values; this file bounds these word-RAM-only intermediate values
(plan §7.3, item 2), in bit lengths of the data, and polynomially in the input size `s = intMatFamilySize A` for the
matrices of the main loop.

## Main results

* **Partial sums** (`num_den_sum_mul_le_of_hasCommonDen`, `ratHeightLE_sum_mul_of_hasCommonDen`): a partial sum
  `Σ_{k ∈ t} f k g k` over any finite set `t` (so in any order of accumulation) of integers `f k` with `|f k| ≤ X` against
  a vector `g` with a common denominator `e ≤ E` and numerators at most `U` has numerator at most `|t| X U` and
  denominator at most `E`: no denominator blow-up, unlike the generic `RatVec.sizes_dotPrefix`.
* **Row multipliers** (`rowMultiplier_bareissTable_eq_one`, `prod_rowMultiplier_bareissTable_eq_one`,
  `prod_rowMultiplier_bareissTable_le`, `prod_rowMultiplier_bareissTable_le'`): for an integer matrix every row
  multiplier of `clearDenoms` is `1`, so every partial product of the row multipliers of pivot rows is `1`; for entries
  of height at most `2 ^ b`, a product of `k` row multipliers is at most `2 ^ (k |n| b)`. The same for the denominator
  products `WordRAM.denProd (bareissTable M) i |n|` over any list of `ℕ` row indices, the form in which the word-RAM
  determinant accumulates them (`denProd_bareissTable_le`, `prod_denProd_bareissTable_eq_one`,
  `prod_denProd_bareissTable_le`).
* **The adjugate and the inverse of the maximal minor** `S = M[I, J]`, `(I, J) = F.find M`:
  `injective_of_det_submatrix_ne_zero` (the rows and columns of a nonsingular minor are distinct),
  `minorPinv_apply_cols_rows` (`minorPinv M I J (J a) (I b) = adj(S) a b`), `MaxMinorFinder.adjugate_find_apply`,
  `MaxMinorFinder.inv_find_apply` (`S⁻¹ a b = M♯ (J a) (I b) / δ`), `MaxMinorFinder.sum_adjugate_find_mul_eq` (the
  partial sums of `adj(S) (w ∘ I)` are partial sums of `M♯ w`), and the bounds `MaxMinorFinder.num_den_adjugate_find_le`,
  `MaxMinorFinder.num_den_inv_find_le` (from Track A's `num_den_pinv_le`, `num_den_delta_le` and `num_den_div_le`).
* `MaxMinorFinder.minorData_bits_of_isIntLE`: for an integer matrix with entries at most `2 ^ c`, the row multipliers
  are `1`, the entries of `S` are integers at most `2 ^ c`, `δ` and the entries of `adj S` are integers at most `2 ^ μ`,
  and the entries of `S⁻¹` have height at most `2 ^ μ`, `μ = minorExp |n| c`.
* **The main loop** (`iqsRound_minorData_bits`): in every round of the main loop on `squarePad A`, for the two matrices
  on which the word-RAM code computes `δ` and the adjugate (`A₀ = Σᵢ (squarePad A)ᵢ ⊗ Xᵢ` and the coefficient matrix of
  `coeffsOf`), the row multipliers are `1`, the entries of the minor have height at most `2 ^ iqsEntryExp s` (the input
  of `RatSolveW`), and the entries of `adj S` and of `S⁻¹` have bit size at most `iqsRoundBits s = 256 (s + 1)¹³`.
  `iqsRound_coeffsOf_partial_bits`: every partial sum of the product `M♯ w` formed by `coeffsOf` (`M` the coefficient
  matrix, `w` the flattened increment) has bit size at most `iqsRoundBits s`.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Cslib.LinearAlgebra WordRAM
open scoped Kronecker

/-! ### Integers and partial sums -/

section PartialSums

/-- A rational with numerator at most `N` and denominator at most `1` is an integer of absolute value at most `N`. -/
theorem isIntLE_of_num_den_le_one {q : ℚ} {N : ℕ} (h : q.num.natAbs ≤ N ∧ q.den ≤ 1) : IsIntLE N q := by
  have hd : q.den = 1 := le_antisymm h.2 q.den_pos
  refine ⟨q.num, (Rat.intCast_num_of_den_eq_one hd).symm, ?_⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast h.1

/-- An integer of absolute value at most `2 ^ k` has height at most `2 ^ k`. -/
theorem IsIntLE.ratHeightLE_two_pow {x : ℚ} {k : ℕ} (hx : IsIntLE (2 ^ k) x) : RatHeightLE k x := by
  obtain ⟨z, rfl, hz⟩ := hx
  refine ratHeightLE_intCast ?_
  have h : ((z.natAbs : ℕ) : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    exact hz
  exact_mod_cast h

/-- **Partial sums against a vector with a common denominator**: if the `f k` are integers of absolute value at most
`X` and `g` has an integer numerator vector bounded by `U` over a common denominator at most `E`, then every partial
sum `Σ_{k ∈ t} f k g k` has numerator at most `|t| X U` and denominator at most `E`. -/
theorem num_den_sum_mul_le_of_hasCommonDen {κ : Type*} {f g : κ → ℚ} {X U E : ℕ} (hf : ∀ k, IsIntLE X (f k))
    (hg : HasCommonDen g U E) (t : Finset κ) :
    (∑ k ∈ t, f k * g k).num.natAbs ≤ t.card * (X * U) ∧ (∑ k ∈ t, f k * g k).den ≤ E := by
  obtain ⟨u, e, he, heE, hu, hgu⟩ := hg
  choose z hz hzX using hf
  have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hsum : ∑ k ∈ t, f k * g k = ((∑ k ∈ t, z k * u k : ℤ) : ℚ) / ((e : ℤ) : ℚ) := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hz k, hgu k, Int.cast_mul, Int.cast_natCast]
    field_simp
  obtain ⟨h1, h2⟩ := natAbs_num_le_and_den_le_of_eq_div (by exact_mod_cast he.ne') hsum
  refine ⟨h1.trans ?_, h2.trans (by rw [Int.natAbs_natCast]; exact heE)⟩
  have h3 : |∑ k ∈ t, z k * u k| ≤ ((t.card * (X * U) : ℕ) : ℤ) := by
    calc |∑ k ∈ t, z k * u k| ≤ ∑ k ∈ t, |z k * u k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ t, ((X : ℤ) * U) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_mul (hzX k) (hu k) (abs_nonneg _) (by positivity)
      _ = ((t.card * (X * U) : ℕ) : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          push_cast
          ring
  have h4 : ((∑ k ∈ t, z k * u k).natAbs : ℤ) ≤ ((t.card * (X * U) : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    exact h3
  exact_mod_cast h4

/-- **Partial sums, power-of-two bounds**: for integers `f k` at most `2 ^ c` and `g` with bounds `2 ^ a, 2 ^ e`, every
partial sum `Σ_{k ∈ t} f k g k` has height at most `2 ^ max (a + |κ| + c) e`. -/
theorem ratHeightLE_sum_mul_of_hasCommonDen {κ : Type*} [Fintype κ] {f g : κ → ℚ} {c a e : ℕ}
    (hf : ∀ k, IsIntLE (2 ^ c) (f k)) (hg : HasCommonDen g (2 ^ a) (2 ^ e)) (t : Finset κ) :
    RatHeightLE (max (a + Fintype.card κ + c) e) (∑ k ∈ t, f k * g k) := by
  obtain ⟨h1, h2⟩ := num_den_sum_mul_le_of_hasCommonDen hf hg t
  refine ⟨h1.trans ?_, h2.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))⟩
  calc t.card * (2 ^ c * 2 ^ a) ≤ 2 ^ Fintype.card κ * (2 ^ c * 2 ^ a) :=
        Nat.mul_le_mul_right _ ((Finset.card_le_univ t).trans Nat.lt_two_pow_self.le)
    _ = 2 ^ (a + Fintype.card κ + c) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ max (a + Fintype.card κ + c) e := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)

end PartialSums

/-! ### The row multipliers of `clearDenoms` -/

section RowMultipliers

variable {m n : Type} [FinEnum m] [FinEnum n]

/-- **The row multipliers of an integer matrix are `1`**: every denominator in its table is `1` (cslib-frontier's
`rowDenomProd_le_pow` with `b = 0`). -/
theorem rowMultiplier_bareissTable_eq_one (M : Matrix m n ℚ) {β : ℕ} (hM : ∀ i j, IsIntLE β (M i j))
    (i : Fin (FinEnum.card m)) : rowMultiplier (MaxMinorFinder.bareissTable M) i = 1 := by
  have h := rowDenomProd_le_pow (r := normalizedRatRow (MaxMinorFinder.bareissTable M) i.val) (b := 0)
    (fun q hq => by
      simp only [normalizedRatRow, List.mem_map, List.mem_range] at hq
      obtain ⟨c, hc, rfl⟩ := hq
      rw [MaxMinorFinder.bareissTable_entry M i.isLt hc]
      obtain ⟨z, hz, -⟩ := hM (FinEnum.equiv.symm i) (FinEnum.equiv.symm ⟨c, hc⟩)
      rw [hz, Rat.den_intCast, pow_zero])
  rw [mul_zero, pow_zero] at h
  exact le_antisymm h (rowMultiplier_pos _ _)

/-- **Every product of row multipliers of an integer matrix is `1`**, in particular every partial product of the row
multipliers of the pivot rows computed by the word-RAM determinant (plan CV2). -/
theorem prod_rowMultiplier_bareissTable_eq_one (M : Matrix m n ℚ) {β : ℕ} (hM : ∀ i j, IsIntLE β (M i j))
    (l : List (Fin (MaxMinorFinder.bareissTable M).numRows)) :
    (l.map (rowMultiplier (MaxMinorFinder.bareissTable M))).prod = 1 := by
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact rowMultiplier_bareissTable_eq_one M hM i

/-- **Products of row multipliers**: for `M` with entries of height at most `2 ^ b`, the product of the row multipliers
of a list of `k` rows is at most `2 ^ (k |n| b)` (Track A's `rowMultiplier_bareissTable_le`). -/
theorem prod_rowMultiplier_bareissTable_le (M : Matrix m n ℚ) {b : ℕ} (hM : ∀ i j, RatHeightLE b (M i j))
    (l : List (Fin (MaxMinorFinder.bareissTable M).numRows)) :
    (l.map (rowMultiplier (MaxMinorFinder.bareissTable M))).prod ≤ 2 ^ (l.length * (FinEnum.card n * b)) := by
  refine (List.prod_le_pow_length _ (2 ^ (FinEnum.card n * b)) fun x hx => ?_).trans_eq ?_
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact rowMultiplier_bareissTable_le M hM i
  · rw [List.length_map, ← pow_mul, mul_comm]

/-- **Partial products of row multipliers over a set of indices**: for `M` with entries of height at most `2 ^ b` and
any rows `f a` indexed by a finite set `t` (e.g. a prefix of the pivot rows), `∏_{a ∈ t} ρ(f a) ≤ 2 ^ (|t| |n| b)`. -/
theorem prod_rowMultiplier_bareissTable_le' (M : Matrix m n ℚ) {b : ℕ} (hM : ∀ i j, RatHeightLE b (M i j))
    {κ : Type*} (t : Finset κ) (f : κ → Fin (FinEnum.card m)) :
    ∏ a ∈ t, rowMultiplier (MaxMinorFinder.bareissTable M) (f a) ≤ 2 ^ (t.card * (FinEnum.card n * b)) := by
  refine (Finset.prod_le_pow_card t _ _ fun a _ => rowMultiplier_bareissTable_le M hM (f a)).trans_eq ?_
  rw [← pow_mul, mul_comm]

/-- The table of `M` has the entry `0` in the rows beyond its last (the default of `RatTable.entry`). -/
theorem bareissTable_entry_of_le (M : Matrix m n ℚ) {i : ℕ} (hi : FinEnum.card m ≤ i) (j : ℕ) :
    (MaxMinorFinder.bareissTable M).entry i j = 0 := by
  change ((List.ofFn fun i : Fin (FinEnum.card m) => List.ofFn fun j : Fin (FinEnum.card n) =>
    M (FinEnum.equiv.symm i) (FinEnum.equiv.symm j)).getD i []).getD j 0 = 0
  have h : (List.ofFn fun i : Fin (FinEnum.card m) => List.ofFn fun j : Fin (FinEnum.card n) =>
      M (FinEnum.equiv.symm i) (FinEnum.equiv.symm j)).getD i [] = [] :=
    List.getD_eq_default _ _ (by rw [List.length_ofFn]; exact hi)
  rw [h]
  rfl

/-- **The denominator products of the rows of the table** (`WordRAM.denProd`, the row multipliers of `clearDenoms` in
the form of the word-RAM code, `rowDenomProd_normalizedRatRow`): for `M` whose entries have denominators at most
`2 ^ b`, `denProd (bareissTable M) i |n| ≤ 2 ^ (|n| b)` for every row index `i` (rows beyond the last give `1`). -/
theorem denProd_bareissTable_le (M : Matrix m n ℚ) {b : ℕ} (hM : ∀ i j, (M i j).den ≤ 2 ^ b) (i : ℕ) :
    denProd (MaxMinorFinder.bareissTable M) i (FinEnum.card n) ≤ 2 ^ (FinEnum.card n * b) := by
  refine denProd_le _ (fun j hj => ?_) le_rfl
  by_cases hi : i < FinEnum.card m
  · rw [MaxMinorFinder.bareissTable_entry M hi hj]
    exact hM _ _
  · rw [bareissTable_entry_of_le M (not_lt.1 hi), Rat.den_zero]
    exact Nat.one_le_two_pow

/-- **The pivot multipliers of the word-RAM determinant, integer case** (plan CV2): for an integer matrix, every product
of the denominator products `denProd (bareissTable M) i |n|` over a list of row indices is `1`; in particular every
partial product over the first pivot rows (S5.0b's `bareissPivotDen M k`). -/
theorem prod_denProd_bareissTable_eq_one (M : Matrix m n ℚ) {β : ℕ} (hM : ∀ i j, IsIntLE β (M i j)) (l : List ℕ) :
    (l.map fun i => denProd (MaxMinorFinder.bareissTable M) i (FinEnum.card n)).prod = 1 := by
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  have h := denProd_bareissTable_le M (b := 0) (fun i j => by
    obtain ⟨z, hz, -⟩ := hM i j
    rw [hz, Rat.den_intCast, pow_zero]) i
  rw [mul_zero, pow_zero] at h
  exact le_antisymm h (denProd_pos _ _ _)

/-- **The pivot multipliers of the word-RAM determinant** (plan CV2): for `M` with entries of height at most `2 ^ b`,
the product of the denominator products `denProd (bareissTable M) i |n|` over a list of `k` row indices is at most
`2 ^ (k |n| b)`; in particular every partial product `bareissPivotDen M k` (`k ≤ min |m| |n|` pivot rows). -/
theorem prod_denProd_bareissTable_le (M : Matrix m n ℚ) {b : ℕ} (hM : ∀ i j, RatHeightLE b (M i j)) (l : List ℕ) :
    (l.map fun i => denProd (MaxMinorFinder.bareissTable M) i (FinEnum.card n)).prod ≤
      2 ^ (l.length * (FinEnum.card n * b)) := by
  refine (List.prod_le_pow_length _ (2 ^ (FinEnum.card n * b)) fun x hx => ?_).trans_eq ?_
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact denProd_bareissTable_le M (fun i j => (hM i j).2) i
  · rw [List.length_map, ← pow_mul, mul_comm]

end RowMultipliers

/-! ### The adjugate and the inverse of the maximal minor -/

section Adjugate

/-- **The rows and the columns of a nonsingular minor are distinct.** -/
theorem injective_of_det_submatrix_ne_zero {R : Type*} [CommRing R] {m n : Type*} {A : Matrix m n R} {r : ℕ}
    {I : Fin r → m} {J : Fin r → n} (h : (A.submatrix I J).det ≠ 0) :
    Function.Injective I ∧ Function.Injective J := by
  refine ⟨fun a a' haa => ?_, fun a a' haa => ?_⟩
  · by_contra hne
    exact h (Matrix.det_zero_of_row_eq hne (funext fun b => by simp only [Matrix.submatrix_apply, haa]))
  · by_contra hne
    exact h (Matrix.det_zero_of_column_eq hne fun b => by simp only [Matrix.submatrix_apply, haa])

/-- **The pseudo-inverse on the rows and columns of the minor is the adjugate**: for injective `I` and `J`,
`minorPinv A I J (J a) (I b) = adj(A[I, J]) a b` (`minorPinv A I J = E_J adj(A[I, J]) E_Iᵀ`). -/
theorem minorPinv_apply_cols_rows {R : Type*} [CommRing R] {m n : Type*} [DecidableEq m] [DecidableEq n]
    (A : Matrix m n R) {r : ℕ} {I : Fin r → m} {J : Fin r → n} (hI : Function.Injective I)
    (hJ : Function.Injective J) (a b : Fin r) :
    minorPinv A I J (J a) (I b) = (A.submatrix I J).adjugate a b := by
  simp only [minorPinv, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id, hI.eq_iff, hJ.eq_iff,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- For nonzero `y`, `x / y` has numerator at most `|num x| den y` and denominator at most `den x |num y|`. -/
theorem num_den_div_le {x y : ℚ} (hy : y ≠ 0) :
    (x / y).num.natAbs ≤ x.num.natAbs * y.den ∧ (x / y).den ≤ x.den * y.num.natAbs := by
  have hyn : y.num ≠ 0 := Rat.num_ne_zero.mpr hy
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have hyn' : (y.num : ℚ) ≠ 0 := by exact_mod_cast hyn
  have h := natAbs_num_le_and_den_le_of_eq_div (x := x / y) (a := x.num * y.den) (e := x.den * y.num)
    (mul_ne_zero (by exact_mod_cast x.den_nz) hyn) (by
      conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
      push_cast
      field_simp)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
  exact h

namespace MaxMinorFinder

variable (F : MaxMinorFinder ℚ) {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n]

/-- The rows and the columns of the maximal minor found by a finder are distinct. -/
theorem injective_find (M : Matrix m n ℚ) :
    Function.Injective (F.find M).rows ∧ Function.Injective (F.find M).cols :=
  injective_of_det_submatrix_ne_zero (F.spec M).1

variable [DecidableEq m] [DecidableEq n]

/-- **The adjugate of the maximal minor** `S = M[I, J]` is read off the pseudo-inverse:
`adj(S) a b = M♯ (J a) (I b)`. -/
theorem adjugate_find_apply (M : Matrix m n ℚ) (a b : Fin (F.find M).size) :
    (M.submatrix (F.find M).rows (F.find M).cols).adjugate a b =
      F.pinv M ((F.find M).cols a) ((F.find M).rows b) :=
  (minorPinv_apply_cols_rows M (F.injective_find M).1 (F.injective_find M).2 a b).symm

/-- **The inverse of the maximal minor**: `S⁻¹ a b = M♯ (J a) (I b) / δ` (`S⁻¹ = det(S)⁻¹ adj(S)`). -/
theorem inv_find_apply (M : Matrix m n ℚ) (a b : Fin (F.find M).size) :
    (M.submatrix (F.find M).rows (F.find M).cols)⁻¹ a b =
      F.pinv M ((F.find M).cols a) ((F.find M).rows b) / F.delta M := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_find_apply, div_eq_inv_mul]
  rfl

/-- **The partial sums of `adj(S) (w ∘ I)`** (the word-RAM form of `M♯ w`, plan CV4) are partial sums of `M♯ w`: for
`t ⊆ Fin r`, `Σ_{b ∈ t} adj(S) a b · w (I b) = Σ_{i ∈ I(t)} M♯ (J a) i · w i`. -/
theorem sum_adjugate_find_mul_eq (M : Matrix m n ℚ) (w : m → ℚ) (a : Fin (F.find M).size)
    (t : Finset (Fin (F.find M).size)) :
    ∑ b ∈ t, (M.submatrix (F.find M).rows (F.find M).cols).adjugate a b * w ((F.find M).rows b) =
      ∑ i ∈ t.map ⟨(F.find M).rows, (F.injective_find M).1⟩, F.pinv M ((F.find M).cols a) i * w i := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun b _ => by rw [adjugate_find_apply]; rfl

/-- **Bounds for the adjugate of the maximal minor**: for `M` row-scaled integral with bounds `X, Dd` and a minor of
size `r`, every entry of `adj(S)` has numerator at most `r² r! (X + 1)ʳ Dd` and denominator at most `Ddʳ`. -/
theorem num_den_adjugate_find_le (M : Matrix m n ℚ) {X Dd : ℕ} (hM : IsRowScaledInt M X Dd)
    (a b : Fin (F.find M).size) :
    ((M.submatrix (F.find M).rows (F.find M).cols).adjugate a b).num.natAbs ≤
        minorPinvBound (F.find M).size X * Dd ∧
      ((M.submatrix (F.find M).rows (F.find M).cols).adjugate a b).den ≤ Dd ^ (F.find M).size := by
  rw [adjugate_find_apply]
  exact F.num_den_pinv_le M hM _ _

/-- **Bounds for the inverse of the maximal minor**: for `M` row-scaled integral with bounds `X, Dd` and a minor of size
`r`, every entry of `S⁻¹` has numerator at most `r² r! (X + 1)ʳ Dd · Ddʳ` and denominator at most `Ddʳ r! Xʳ`. -/
theorem num_den_inv_find_le (M : Matrix m n ℚ) {X Dd : ℕ} (hM : IsRowScaledInt M X Dd) (a b : Fin (F.find M).size) :
    ((M.submatrix (F.find M).rows (F.find M).cols)⁻¹ a b).num.natAbs ≤
        minorPinvBound (F.find M).size X * Dd * Dd ^ (F.find M).size ∧
      ((M.submatrix (F.find M).rows (F.find M).cols)⁻¹ a b).den ≤
        Dd ^ (F.find M).size * minorDetBound (F.find M).size X := by
  rw [inv_find_apply]
  obtain ⟨h1, h2⟩ := num_den_div_le (x := F.pinv M ((F.find M).cols a) ((F.find M).rows b)) (F.delta_ne_zero M)
  obtain ⟨h3, h4⟩ := F.num_den_pinv_le M hM ((F.find M).cols a) ((F.find M).rows b)
  obtain ⟨h5, h6⟩ := F.num_den_delta_le M hM
  exact ⟨h1.trans (Nat.mul_le_mul h3 h6), h2.trans (Nat.mul_le_mul h4 h5)⟩

/-- **The minor data of an integer matrix** (the data the word-RAM code computes once per matrix, plan `A0DataW`): for
`M` integer with entries at most `2 ^ c` and `μ = minorExp |n| c`, every row multiplier of `clearDenoms` is `1`, the
entries of the minor `S = M[I, J]` are integers at most `2 ^ c`, `δ` and the entries of `adj(S)` are integers at most
`2 ^ μ`, and the entries of `S⁻¹` have height at most `2 ^ μ`. -/
theorem minorData_bits_of_isIntLE (M : Matrix m n ℚ) {c : ℕ} (hM : ∀ i j, IsIntLE (2 ^ c) (M i j)) :
    (∀ i : Fin (FinEnum.card m), rowMultiplier (bareissTable M) i = 1) ∧
    (∀ a b, IsIntLE (2 ^ c) (M.submatrix (F.find M).rows (F.find M).cols a b)) ∧
    IsIntLE (2 ^ minorExp (Fintype.card n) c) (F.delta M) ∧
    (∀ a b, IsIntLE (2 ^ minorExp (Fintype.card n) c)
      ((M.submatrix (F.find M).rows (F.find M).cols).adjugate a b)) ∧
    ∀ a b, RatHeightLE (minorExp (Fintype.card n) c) ((M.submatrix (F.find M).rows (F.find M).cols)⁻¹ a b) := by
  have hM' := isRowScaledInt_of_isIntLE hM
  have hδ := num_den_delta_le_int F M hM'
  refine ⟨rowMultiplier_bareissTable_eq_one M hM, fun a b => hM _ _, isIntLE_of_num_den_le_one hδ,
    fun a b => ?_, fun a b => ?_⟩
  · rw [adjugate_find_apply]
    exact isIntLE_of_num_den_le_one (num_den_pinv_le_int F M hM' _ _)
  · rw [inv_find_apply]
    obtain ⟨h1, h2⟩ := num_den_div_le (x := F.pinv M ((F.find M).cols a) ((F.find M).rows b)) (F.delta_ne_zero M)
    obtain ⟨h3, h4⟩ := num_den_pinv_le_int F M hM' ((F.find M).cols a) ((F.find M).rows b)
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · calc _ ≤ 2 ^ minorExp (Fintype.card n) c * 1 := Nat.mul_le_mul h3 hδ.2
        _ = _ := mul_one _
    · calc _ ≤ 1 * 2 ^ minorExp (Fintype.card n) c := Nat.mul_le_mul h4 hδ.1
        _ = _ := one_mul _

end MaxMinorFinder

end Adjugate

/-! ### The main loop -/

section MainLoop

variable {p m n : ℕ}

private theorem gapLA_bits_of_minorExp {R c s k : ℕ} (hk : 1 ≤ k) (hk6 : 2 * k ≤ 12) (hR : R ≤ (s + 1) ^ k)
    (hc : c ≤ 4 * (s + 1)) : 2 * minorExp R c + 2 ≤ iqsRoundBits s := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have h1 := minorExp_le_poly hS hk hR hc
  have h2 : (s + 1) ^ (2 * k) ≤ (s + 1) ^ 13 := Nat.pow_le_pow_right hS (by omega)
  have h3 : 1 ≤ (s + 1) ^ 13 := Nat.one_le_pow _ _ hS
  unfold iqsRoundBits
  linarith

/-- **The minor data of a round of the main loop** (plan §7.3, item 2): for a state `(d, X)` of the main loop on
`squarePad A` satisfying the round invariant, `A₀ = Σᵢ (squarePad A)ᵢ ⊗ Xᵢ`, any finder `F` and `r d ≤ rk A₀`, both
matrices on which the word-RAM code computes `δ` and the adjugate of the maximal minor `S = M[I, J]`, namely `A₀` and the
coefficient matrix `(Bᵢ ⊗ E_{jk})` of `coeffsOf` in `ℬ^{d(r+1)}`, satisfy: every row multiplier of `clearDenoms` is `1`
(so the word-RAM `δ` is the pivot determinant itself); the entries of `S` have height at most `2 ^ iqsEntryExp s` (the
input bound of `RatSolveW`); and the entries of `adj(S) = δ S⁻¹` and of `S⁻¹` have bit size at most `iqsRoundBits s`,
`s = intMatFamilySize A`. -/
theorem iqsRound_minorData_bits (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) {r : ℕ}
    (hr : r * d ≤ F.rk (blowupMatrix (squarePad A) X)) :
    (∀ i, rowMultiplier (MaxMinorFinder.bareissTable (blowupMatrix (squarePad A) X)) i = 1) ∧
    (∀ a b, RatHeightLE (iqsEntryExp (intMatFamilySize A))
      ((blowupMatrix (squarePad A) X).submatrix (F.find (blowupMatrix (squarePad A) X)).rows
        (F.find (blowupMatrix (squarePad A) X)).cols a b)) ∧
    (∀ a b, ratBits (((blowupMatrix (squarePad A) X).submatrix (F.find (blowupMatrix (squarePad A) X)).rows
      (F.find (blowupMatrix (squarePad A) X)).cols).adjugate a b) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ a b, ratBits (((blowupMatrix (squarePad A) X).submatrix (F.find (blowupMatrix (squarePad A) X)).rows
      (F.find (blowupMatrix (squarePad A) X)).cols)⁻¹ a b) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ i, rowMultiplier (MaxMinorFinder.bareissTable (blowupCoeffMatrix (squarePad A) (d * (r + 1)))) i = 1) ∧
    (∀ a b, RatHeightLE (iqsEntryExp (intMatFamilySize A))
      ((blowupCoeffMatrix (squarePad A) (d * (r + 1))).submatrix
        (F.find (blowupCoeffMatrix (squarePad A) (d * (r + 1)))).rows
        (F.find (blowupCoeffMatrix (squarePad A) (d * (r + 1)))).cols a b)) ∧
    (∀ a b, ratBits (((blowupCoeffMatrix (squarePad A) (d * (r + 1))).submatrix
      (F.find (blowupCoeffMatrix (squarePad A) (d * (r + 1)))).rows
      (F.find (blowupCoeffMatrix (squarePad A) (d * (r + 1)))).cols).adjugate a b) ≤
        iqsRoundBits (intMatFamilySize A)) ∧
    ∀ a b, ratBits (((blowupCoeffMatrix (squarePad A) (d * (r + 1))).submatrix
      (F.find (blowupCoeffMatrix (squarePad A) (d * (r + 1)))).rows
      (F.find (blowupCoeffMatrix (squarePad A) (d * (r + 1)))).cols)⁻¹ a b) ≤ iqsRoundBits (intMatFamilySize A) := by
  obtain ⟨hd, hdn, hMs, hrk, hpd⟩ := round_params_le F A hI
  obtain ⟨hB, hA₀, -⟩ := isIntLE_round A hI
  have hs := add_le_intMatFamilySize A
  set s := intMatFamilySize A with hsdef
  have hr' : r ≤ m + n := Nat.le_of_mul_le_mul_right (hr.trans hrk) hd
  have hc : iqsEntryExp s ≤ 4 * (s + 1) := le_rfl
  -- `A₀`
  obtain ⟨g1, g2, -, g4, g5⟩ := MaxMinorFinder.minorData_bits_of_isIntLE F _ hA₀
  have hcard0 : Fintype.card (Fin (m + n) × Fin d) ≤ (s + 1) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hMs
  have hb0 := gapLA_bits_of_minorExp (k := 2) (by norm_num) (by norm_num) hcard0 hc
  -- the coefficient matrix
  have hC : ∀ ab x, IsIntLE (2 ^ iqsEntryExp s) (blowupCoeffMatrix (squarePad A) (d * (r + 1)) ab x) :=
    isIntLE_blowupCoeffMatrix hB (d * (r + 1))
  obtain ⟨k1, k2, -, k4, k5⟩ := MaxMinorFinder.minorData_bits_of_isIntLE F _ hC
  have hcard1 : Fintype.card (Fin p × Fin (d * (r + 1)) × Fin (d * (r + 1))) ≤ (s + 1) ^ 5 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hD : d * (r + 1) ≤ (s + 1) ^ 2 := by
      calc d * (r + 1) ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (s + 1) ^ 2 := (pow_two _).symm
    calc p * (d * (r + 1) * (d * (r + 1))) ≤ (s + 1) * ((s + 1) ^ 2 * (s + 1) ^ 2) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hD hD)
      _ = (s + 1) ^ 5 := by ring
  have hb1 := gapLA_bits_of_minorExp (k := 5) (by norm_num) (by norm_num) hcard1 hc
  exact ⟨g1, fun a b => (g2 a b).ratHeightLE_two_pow,
    fun a b => (ratBits_le_of_ratHeightLE (g4 a b).ratHeightLE_two_pow).trans hb0,
    fun a b => (ratBits_le_of_ratHeightLE (g5 a b)).trans hb0, k1, fun a b => (k2 a b).ratHeightLE_two_pow,
    fun a b => (ratBits_le_of_ratHeightLE (k4 a b).ratHeightLE_two_pow).trans hb1,
    fun a b => (ratBits_le_of_ratHeightLE (k5 a b)).trans hb1⟩

/-- **The partial sums of `coeffsOf`** (plan §7.3, item 2): for a state `(d, X)` of the main loop on `squarePad A`
satisfying the round invariant, `A₀ = Σᵢ (squarePad A)ᵢ ⊗ Xᵢ`, any finder `F`, `r d ≤ rk A₀`, `N ≤ (r + 1) rk A₀` and the
increment `A''` returned by the rank increment, every partial sum `Σ_{i ∈ t} M♯ x i · w i` of the product `M♯ w` formed by
`coeffsOf` (`M` the coefficient matrix in `ℬ^{d(r+1)}`, `w` the flattened `A''`, over any set `t` of rows) has bit size
at most `iqsRoundBits s`, `s = intMatFamilySize A`. -/
theorem iqsRound_coeffsOf_partial_bits (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) {r N : ℕ}
    (hr : r * d ≤ F.rk (blowupMatrix (squarePad A) X)) (hN : N ≤ (r + 1) * F.rk (blowupMatrix (squarePad A) X))
    {A'' : Matrix ((Fin (m + n) × Fin d) × Fin (r + 1)) ((Fin (m + n) × Fin d) × Fin (r + 1)) ℚ}
    (hA : incrementRank F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) (r + 1) (natScalars N) =
      .increment A'')
    (t : Finset ((Fin (m + n) × Fin (d * (r + 1))) × (Fin (m + n) × Fin (d * (r + 1)))))
    (x : Fin p × Fin (d * (r + 1)) × Fin (d * (r + 1))) :
    ratBits (∑ i ∈ t, F.pinv (blowupCoeffMatrix (squarePad A) (d * (r + 1))) x i *
      Matrix.reindex (blowupAssoc (Fin (m + n)) d (r + 1)) (blowupAssoc (Fin (m + n)) d (r + 1)) A'' i.1 i.2) ≤
      iqsRoundBits (intMatFamilySize A) := by
  obtain ⟨hd, hdn, hMs, hrk, hpd⟩ := round_params_le F A hI
  obtain ⟨hB, hA₀, h𝒜⟩ := isIntLE_round A hI
  have hs := add_le_intMatFamilySize A
  set s := intMatFamilySize A with hsdef
  have hr' : r ≤ m + n := Nat.le_of_mul_le_mul_right (hr.trans hrk) hd
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  -- the entries of the flattened increment
  have hw : ∀ i : (Fin (m + n) × Fin (d * (r + 1))) × (Fin (m + n) × Fin (d * (r + 1))),
      IsIntLE ((N + 2) * 2 ^ iqsEntryExp s)
        (Matrix.reindex (blowupAssoc (Fin (m + n)) d (r + 1)) (blowupAssoc (Fin (m + n)) d (r + 1)) A'' i.1 i.2) :=
    fun i => by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      exact isIntLE_of_incrementRank_eq_increment F hA₀ h𝒜 hA _ _
  -- the pseudo-inverse of the coefficient matrix
  have hC := isRowScaledInt_of_isIntLE (isIntLE_blowupCoeffMatrix hB (d * (r + 1)))
  have hpinv : ∀ i, IsIntLE (2 ^ minorExp (Fintype.card (Fin p × Fin (d * (r + 1)) × Fin (d * (r + 1))))
      (iqsEntryExp s)) (F.pinv (blowupCoeffMatrix (squarePad A) (d * (r + 1))) x i) :=
    fun i => isIntLE_of_num_den_le_one (num_den_pinv_le_int F _ hC x i)
  obtain ⟨h1, h2⟩ := num_den_sum_mul_le_of_hasCommonDen hpinv (hasCommonDen_of_isIntLE hw) t
  -- the arithmetic
  have hcard1 : Fintype.card (Fin p × Fin (d * (r + 1)) × Fin (d * (r + 1))) ≤ (s + 1) ^ 5 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hD : d * (r + 1) ≤ (s + 1) ^ 2 := by
      calc d * (r + 1) ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (s + 1) ^ 2 := (pow_two _).symm
    calc p * (d * (r + 1) * (d * (r + 1))) ≤ (s + 1) * ((s + 1) ^ 2 * (s + 1) ^ 2) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hD hD)
      _ = (s + 1) ^ 5 := by ring
  have hμ := minorExp_le_poly hS (k := 5) (by norm_num) hcard1 (c := iqsEntryExp s) le_rfl
  have hrows : t.card ≤ (s + 1) ^ 6 := by
    refine (Finset.card_le_univ t).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hD : d * (r + 1) ≤ (s + 1) ^ 2 := by
      calc d * (r + 1) ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (s + 1) ^ 2 := (pow_two _).symm
    calc (m + n) * (d * (r + 1)) * ((m + n) * (d * (r + 1))) ≤ (s + 1) * (s + 1) ^ 2 * ((s + 1) * (s + 1) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hD) (Nat.mul_le_mul (by omega) hD)
      _ = (s + 1) ^ 6 := by ring
  have hN3 : Nat.size (N + 2) ≤ (s + 1) ^ 3 + 2 := by
    have e1 : N ≤ (s + 1) ^ 3 := by
      calc N ≤ (r + 1) * F.rk (blowupMatrix (squarePad A) X) := hN
        _ ≤ (s + 1) * (s + 1) ^ 2 := Nat.mul_le_mul (by omega) (hrk.trans hMs)
        _ = (s + 1) ^ 3 := by ring
    exact (Nat.size_le_self _).trans (by omega)
  -- numerator at most `2 ^ e` with `e ≤ 127 (s + 1)¹³`
  set μ := minorExp (Fintype.card (Fin p × Fin (d * (r + 1)) × Fin (d * (r + 1)))) (iqsEntryExp s) with hμdef
  have hnum : t.card * (2 ^ μ * ((N + 2) * 2 ^ iqsEntryExp s)) ≤
      2 ^ ((s + 1) ^ 6 + μ + Nat.size (N + 2) + iqsEntryExp s) := by
    have e1 : t.card ≤ 2 ^ (s + 1) ^ 6 := hrows.trans Nat.lt_two_pow_self.le
    have e2 : N + 2 ≤ 2 ^ Nat.size (N + 2) := (Nat.lt_size_self _).le
    calc t.card * (2 ^ μ * ((N + 2) * 2 ^ iqsEntryExp s))
        ≤ 2 ^ (s + 1) ^ 6 * (2 ^ μ * (2 ^ Nat.size (N + 2) * 2 ^ iqsEntryExp s)) := by gcongr
      _ = 2 ^ ((s + 1) ^ 6 + μ + Nat.size (N + 2) + iqsEntryExp s) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          ring_nf
  have hexp : (s + 1) ^ 6 + μ + Nat.size (N + 2) + iqsEntryExp s ≤ 127 * (s + 1) ^ 13 := by
    have e1 : (s + 1) ^ 6 ≤ (s + 1) ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
    have e2 : (s + 1) ^ 10 ≤ (s + 1) ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
    have e3 : (s + 1) ^ 3 ≤ (s + 1) ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
    have e4 : s + 1 ≤ (s + 1) ^ 13 := Nat.le_self_pow (by norm_num) _
    have e5 : μ ≤ 8 * (s + 1) ^ (2 * 5) := hμ
    norm_num at e5
    unfold iqsEntryExp
    omega
  exact ratBits_le_iqsRoundBits_of_ratHeightLE
    ⟨h1.trans hnum, h2.trans (Nat.one_le_two_pow)⟩ hexp

end MainLoop

end ShortestVectorLIP.ShrunkSubspace
