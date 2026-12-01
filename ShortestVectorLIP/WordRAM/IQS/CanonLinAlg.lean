import ShortestVectorLIP.ShrunkSubspace.IQS.BareissFinder
import ShortestVectorLIP.WordRAM.LinAlg.RatSolve

/-!
# Canonical values for the word-RAM shrunk-subspace oracle, I: linear algebra through a maximal minor

Stage S5.0b of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. The derived operations of `IQS/LinAlgF.lean` read the
determinant `δ = det S` of the maximal minor `S = M[I, J]` found by a `MaxMinorFinder`, and the pseudo-inverse
`M♯ = E_J adj(S) π_I`, from Mathlib's `Matrix.det` and `Matrix.adjugate` (the Leibniz formula, exponential time). Both
values are canonical, so a word-RAM program may compute them by other, polynomial-time algorithms. This file proves the
equations that justify these algorithms. It changes no Level-F definition and proves no numbered lemma of the paper.

## Main results

* **CV2** (`bareiss_delta_eq`): for the Bareiss finder, `δ` is the final pivot determinant of the elimination divided
  by the product of the multipliers of the pivot rows, where the multiplier of row `i` is
  `denProd (bareissTable M) i (card n)`, the product of the denominators of the row, by which `clearDenoms` scales it.
  The product, accumulated over the pivot rows, is `bareissPivotDen` (`bareissPivotDen_zero`, `bareissPivotDen_succ`,
  `bareissPivotDen_pos`). The same with cslib-frontier's `rowMultiplier`: `bareiss_delta_eq_div_prod_rowMultiplier`;
  multiplicatively: `bareiss_pivotDet_eq_mul_delta`.
* **CV3** (`ratSolve_solution_eq_of_det_ne_zero`, `adjugate_apply_eq_det_mul_ratSolve`): for a rational table of a
  nonsingular `r × r` matrix `S`, cslib-frontier's `ratSolve` returns `S⁻¹ b` (it succeeds,
  `ratSolve_isSome_of_det_ne_zero`; entries: `getD_ratSolve_solution_of_det_ne_zero`). Hence column `k` of
  `adj S = det S • S⁻¹` (`iqs_adjugate_eq_det_smul_inv`) is `det S` times the solution of `S x = e_k`; for the
  row-major table `iqsMinorTable S` and the list `iqsUnitList r k` of `e_k`:
  `adjugate_apply_eq_det_mul_ratSolve_minorTable`. In one solve: `adjugate_mulVec_eq_det_smul_ratSolve`.
* **CV4** (`minorPinv_mulVec_eq`, `minorKernel_col_eq`): `M♯ w = E_J (adj S (w ∘ I))`, and column `j` of the kernel
  matrix `δ 1 − M♯ M` is `δ eⱼ − E_J (adj S M[I, j])`. Here `E_J = iqsPlace J` places a vector indexed by `Fin r` on
  the columns `J`; the columns (and the rows) of a nonsingular minor are distinct (`find_cols_injective`,
  `find_rows_injective`), so `E_J u` has `u k` at `J k` (`iqsPlace_apply_of_injective`) and `0` elsewhere
  (`iqsPlace_apply_of_forall_ne`). For a finder `F`: `pinv_mulVec_eq`, `pre_eq`, `kerList_eq`, and
  `inRange_eq_decide` (`F.inRange M w = decide (M *ᵥ F.pre M w = w)`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Matrix Cslib.LinearAlgebra ShortestVectorLIP.ShrunkSubspace

/-! ### CV2: the determinant of the Bareiss minor -/

section Delta

variable {m n : Type} [FinEnum m] [FinEnum n]

/-- The product of the multipliers of the first `k` pivot rows of the Bareiss state of `M`. The multiplier
`denProd (bareissTable M) i (card n)` of row `i` is the product of the denominators of the row, by which
`clearDenoms` scales it. -/
def bareissPivotDen (M : Matrix m n ℚ) (k : ℕ) : ℕ :=
  (((MaxMinorFinder.bareissState M).pivotRows.take k).map fun i =>
    denProd (MaxMinorFinder.bareissTable M) i (FinEnum.card n)).prod

/-- The product over no pivot row is `1`. -/
theorem bareissPivotDen_zero (M : Matrix m n ℚ) : bareissPivotDen M 0 = 1 := by
  simp only [bareissPivotDen, List.take_zero, List.map_nil, List.prod_nil]

/-- One more pivot row: the product is multiplied by the multiplier of pivot row `k`. -/
theorem bareissPivotDen_succ (M : Matrix m n ℚ) {k : ℕ}
    (hk : k < (MaxMinorFinder.bareissState M).pivotRows.length) :
    bareissPivotDen M (k + 1) = bareissPivotDen M k *
      denProd (MaxMinorFinder.bareissTable M) (MaxMinorFinder.bareissState M).pivotRows[k] (FinEnum.card n) := by
  simp only [bareissPivotDen, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]

/-- The product of the multipliers is positive. -/
theorem bareissPivotDen_pos (M : Matrix m n ℚ) (k : ℕ) : 0 < bareissPivotDen M k := by
  unfold bareissPivotDen
  refine List.prod_pos fun a ha => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  exact denProd_pos _ _ _

/-- The product of all pivot multipliers is the product over the pivot rows of cslib-frontier's `rowMultiplier`. -/
theorem prod_rowMultiplier_eq_bareissPivotDen (M : Matrix m n ℚ) :
    (∏ a, (rowMultiplier (MaxMinorFinder.bareissTable M) (MaxMinorFinder.bareissPivotRows M a) : ℚ)) =
      (bareissPivotDen M (MaxMinorFinder.bareissState M).pivotRows.length : ℚ) := by
  have h : ∀ a, rowMultiplier (MaxMinorFinder.bareissTable M) (MaxMinorFinder.bareissPivotRows M a) =
      denProd (MaxMinorFinder.bareissTable M) (MaxMinorFinder.bareissState M).pivotRows[a.1] (FinEnum.card n) :=
    fun a => rowDenomProd_normalizedRatRow _ _
  simp only [h, bareissPivotDen, List.take_length, Nat.cast_list_prod, List.map_map]
  exact Fin.prod_univ_fun_getElem _ (fun i => (denProd (MaxMinorFinder.bareissTable M) i (FinEnum.card n) : ℚ))

/-- The final pivot determinant is the product of the pivot multipliers and of `δ`: clearing denominators multiplies
every row of the table by its multiplier (`clearDenoms_toMatrix_apply`), and the pivot determinant is the determinant
of the cleared table on the pivot rows and columns (`BareissInv.pivotDet_eq`). -/
theorem bareiss_pivotDet_eq_mul_delta [Fintype m] [Fintype n] (M : Matrix m n ℚ) :
    ((MaxMinorFinder.bareissState M).pivotDet : ℚ) =
      (bareissPivotDen M (MaxMinorFinder.bareissState M).pivotRows.length : ℚ) * MaxMinorFinder.bareiss.delta M := by
  have hinv := MaxMinorFinder.bareissState_inv M
  set S := MaxMinorFinder.bareissPivotRows M
  set C := MaxMinorFinder.bareissPivotCols M
  set T := MaxMinorFinder.bareissTable M
  have h1 : (MaxMinorFinder.bareissState M).pivotDet = ((clearDenoms T).toMatrix.submatrix S C).det :=
    hinv.pivotDet_eq
  have h2 : ((clearDenoms T).toMatrix.submatrix S C).map (fun x : ℤ => (x : ℚ)) =
      of fun a b => (rowMultiplier T (S a) : ℚ) * (T.toMatrix.submatrix S C) a b := by
    ext a b
    exact clearDenoms_toMatrix_apply T (S a) (C b)
  have h3 : ((((clearDenoms T).toMatrix.submatrix S C).det : ℤ) : ℚ) =
      (∏ a, (rowMultiplier T (S a) : ℚ)) * (T.toMatrix.submatrix S C).det := by
    rw [Int.cast_det, h2, det_mul_column]
  have h4 : T.toMatrix.submatrix S C =
      M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols := by
    ext a b
    exact MaxMinorFinder.bareissTable_entry M (S a).isLt (C b).isLt
  rw [h1, h3, h4, prod_rowMultiplier_eq_bareissPivotDen]
  rfl

/-- **CV2: the determinant of the Bareiss minor.** For the Bareiss finder, `δ = det M[I, J]` is the final pivot
determinant of the elimination divided by the product of the multipliers of the pivot rows. -/
theorem bareiss_delta_eq [Fintype m] [Fintype n] (M : Matrix m n ℚ) :
    MaxMinorFinder.bareiss.delta M = ((MaxMinorFinder.bareissState M).pivotDet : ℚ) /
      (bareissPivotDen M (MaxMinorFinder.bareissState M).pivotRows.length : ℚ) := by
  have hP : (bareissPivotDen M (MaxMinorFinder.bareissState M).pivotRows.length : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (bareissPivotDen_pos M _).ne'
  rw [bareiss_pivotDet_eq_mul_delta, mul_div_cancel_left₀ _ hP]

/-- **CV2 in the form of the plan**: `δ = pivotDet / ∏ₐ rowMultiplier (bareissTable M) (pivotRows[a])`. -/
theorem bareiss_delta_eq_div_prod_rowMultiplier [Fintype m] [Fintype n] (M : Matrix m n ℚ) :
    MaxMinorFinder.bareiss.delta M = ((MaxMinorFinder.bareissState M).pivotDet : ℚ) /
      ∏ a, (rowMultiplier (MaxMinorFinder.bareissTable M) (MaxMinorFinder.bareissPivotRows M a) : ℚ) := by
  rw [prod_rowMultiplier_eq_bareissPivotDen, bareiss_delta_eq]

end Delta

/-! ### CV3: inverses and adjugates by `ratSolve` -/

section Solve

/-- Over a field, `adj S = det S • S⁻¹` for a nonsingular matrix `S`. -/
theorem iqs_adjugate_eq_det_smul_inv {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι K} (hS : S.det ≠ 0) : S.adjugate = S.det • S⁻¹ := by
  rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hS, one_smul]

/-- The rational table of an `r × r` matrix, row by row (the layout in which a word-RAM program copies the pointers
of the entries of a minor). -/
def iqsMinorTable {r : ℕ} (S : Matrix (Fin r) (Fin r) ℚ) : RatTable :=
  ⟨r, r, List.ofFn fun a => List.ofFn fun b => S a b⟩

/-- The table of `S` has `r` rows. -/
theorem iqsMinorTable_numRows {r : ℕ} (S : Matrix (Fin r) (Fin r) ℚ) : (iqsMinorTable S).numRows = r :=
  rfl

/-- The table of `S` has `r` columns. -/
theorem iqsMinorTable_numCols {r : ℕ} (S : Matrix (Fin r) (Fin r) ℚ) : (iqsMinorTable S).numCols = r :=
  rfl

/-- The table of `S` is rectangular. -/
theorem iqsMinorTable_wellFormed {r : ℕ} (S : Matrix (Fin r) (Fin r) ℚ) : (iqsMinorTable S).WellFormed := by
  refine ⟨List.length_ofFn, fun row hrow => ?_⟩
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hrow
  exact List.length_ofFn

/-- The entries of the table of `S`. -/
theorem iqsMinorTable_entry {r : ℕ} (S : Matrix (Fin r) (Fin r) ℚ) (a b : Fin r) :
    (iqsMinorTable S).entry a b = S a b := by
  have h1 : (a : ℕ) < (List.ofFn fun a : Fin r => List.ofFn fun b : Fin r => S a b).length := by
    rw [List.length_ofFn]
    exact a.isLt
  have h2 : (b : ℕ) < (List.ofFn fun b : Fin r => S a b).length := by
    rw [List.length_ofFn]
    exact b.isLt
  change ((List.ofFn fun a : Fin r => List.ofFn fun b : Fin r => S a b).getD a []).getD b 0 = _
  rw [List.getD_eq_getElem _ _ h1, List.getElem_ofFn, List.getD_eq_getElem _ _ h2, List.getElem_ofFn]

/-- The list of the unit vector `e_k` of length `r`. -/
def iqsUnitList (r : ℕ) (k : Fin r) : List ℚ := List.ofFn fun i : Fin r => if i = k then 1 else 0

/-- The entries of `iqsUnitList r k` are those of `e_k`. -/
theorem getD_iqsUnitList {r : ℕ} (k i : Fin r) : (iqsUnitList r k).getD i 0 = if i = k then 1 else 0 := by
  rw [iqsUnitList, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]

/-- **CV3: solving with a nonsingular matrix.** If the rational table `T` has the entries of a nonsingular
`r × r` matrix `S`, then cslib-frontier's `ratSolve` returns the solution `S⁻¹ b` of `S x = b` (by its soundness and
completeness, `ratSolve_spec`, and the uniqueness of the solution). -/
theorem ratSolve_solution_eq_of_det_ne_zero {r : ℕ} {S : Matrix (Fin r) (Fin r) ℚ} (hS : S.det ≠ 0)
    {T : RatTable} (hrows : T.numRows = r) (hcols : T.numCols = r) (hent : ∀ a b : Fin r, T.entry a b = S a b)
    (b : List ℚ) :
    (ratSolve ⟨T, b⟩).solution = some (List.ofFn fun j => (S⁻¹ *ᵥ fun i => b.getD i 0) j) := by
  obtain ⟨nr, nc, rows⟩ := T
  dsimp only at hrows hcols hent
  subst hrows hcols
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  have hAS : (⟨nc, nc, rows⟩ : RatTable).toMatrix = S := by
    ext a b
    exact hent a b
  obtain ⟨h1, h2⟩ := ratSolve_spec ⟨⟨nc, nc, rows⟩, b⟩
  have hex : ∃ x : Fin nc → ℚ, (⟨nc, nc, rows⟩ : RatTable).toMatrix *ᵥ x = fun i : Fin nc => b.getD i.val 0 :=
    ⟨S⁻¹ *ᵥ fun i => b.getD i 0, by rw [hAS, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]⟩
  obtain ⟨x, hx⟩ : ∃ x, (ratSolve ⟨⟨nc, nc, rows⟩, b⟩).solution = some x := by
    rcases h : (ratSolve ⟨⟨nc, nc, rows⟩, b⟩).solution with _ | x
    · exact absurd hex (h2.1 h)
    · exact ⟨x, rfl⟩
  obtain ⟨hlen, hsol⟩ := h1 x hx
  have hsol' : S *ᵥ (fun j : Fin nc => x.getD j.val 0) = fun i : Fin nc => b.getD i.val 0 := by
    rw [← hAS]
    exact hsol
  have hx' : (fun j : Fin nc => x.getD j.val 0) = S⁻¹ *ᵥ fun i : Fin nc => b.getD i.val 0 := by
    rw [← hsol', mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  rw [hx, Option.some.injEq]
  have hlen' : x.length = nc := hlen
  refine List.ext_getElem (by rw [hlen', List.length_ofFn]) fun j hj₁ hj₂ => ?_
  rw [List.getElem_ofFn, ← congrFun hx' ⟨j, by omega⟩, List.getD_eq_getElem _ _ hj₁]

/-- `ratSolve` succeeds on a table of a nonsingular matrix. -/
theorem ratSolve_isSome_of_det_ne_zero {r : ℕ} {S : Matrix (Fin r) (Fin r) ℚ} (hS : S.det ≠ 0) {T : RatTable}
    (hrows : T.numRows = r) (hcols : T.numCols = r) (hent : ∀ a b : Fin r, T.entry a b = S a b) (b : List ℚ) :
    (ratSolve ⟨T, b⟩).solution.isSome = true := by
  rw [ratSolve_solution_eq_of_det_ne_zero hS hrows hcols hent b]
  rfl

/-- The entries of the solution returned by `ratSolve` on a table of a nonsingular matrix are those of `S⁻¹ b`. -/
theorem getD_ratSolve_solution_of_det_ne_zero {r : ℕ} {S : Matrix (Fin r) (Fin r) ℚ} (hS : S.det ≠ 0)
    {T : RatTable} (hrows : T.numRows = r) (hcols : T.numCols = r) (hent : ∀ a b : Fin r, T.entry a b = S a b)
    (b : List ℚ) (j : Fin r) :
    ((ratSolve ⟨T, b⟩).solution.getD []).getD j 0 = (S⁻¹ *ᵥ fun i => b.getD i 0) j := by
  rw [ratSolve_solution_eq_of_det_ne_zero hS hrows hcols hent b, Option.getD_some,
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn]

/-- **CV3: the adjugate by `r` solves.** For a table `T` of a nonsingular `r × r` matrix `S` and a list `e` whose
entries are those of the unit vector `e_k`, column `k` of `adj S = det S • S⁻¹` is `det S` times the solution of
`S x = e_k` returned by `ratSolve`. -/
theorem adjugate_apply_eq_det_mul_ratSolve {r : ℕ} {S : Matrix (Fin r) (Fin r) ℚ} (hS : S.det ≠ 0)
    {T : RatTable} (hrows : T.numRows = r) (hcols : T.numCols = r) (hent : ∀ a b : Fin r, T.entry a b = S a b)
    (k : Fin r) {e : List ℚ} (he : ∀ i : Fin r, e.getD i 0 = if i = k then 1 else 0) (j : Fin r) :
    S.adjugate j k = S.det * ((ratSolve ⟨T, e⟩).solution.getD []).getD j 0 := by
  have he' : (fun i : Fin r => e.getD i 0) = Pi.single k 1 := by
    funext i
    rw [he i, Pi.single_apply]
  rw [getD_ratSolve_solution_of_det_ne_zero hS hrows hcols hent e j, he', mulVec_single_one,
    iqs_adjugate_eq_det_smul_inv hS, Matrix.smul_apply, smul_eq_mul, col_apply]

/-- **CV3 for the table of the minor**: column `k` of `adj S` is `det S` times the solution of `S x = e_k` returned
by `ratSolve` on `iqsMinorTable S` and `iqsUnitList r k`. -/
theorem adjugate_apply_eq_det_mul_ratSolve_minorTable {r : ℕ} {S : Matrix (Fin r) (Fin r) ℚ} (hS : S.det ≠ 0)
    (k j : Fin r) :
    S.adjugate j k = S.det * ((ratSolve ⟨iqsMinorTable S, iqsUnitList r k⟩).solution.getD []).getD j 0 :=
  adjugate_apply_eq_det_mul_ratSolve hS (iqsMinorTable_numRows S) (iqsMinorTable_numCols S)
    (iqsMinorTable_entry S) k (getD_iqsUnitList k) j

/-- **CV3 in one solve.** For a table `T` of a nonsingular `r × r` matrix `S` and a list `b` with the entries of `u`,
`adj S u = det S • x` for the solution `x` of `S x = u` returned by `ratSolve`. -/
theorem adjugate_mulVec_eq_det_smul_ratSolve {r : ℕ} {S : Matrix (Fin r) (Fin r) ℚ} (hS : S.det ≠ 0)
    {T : RatTable} (hrows : T.numRows = r) (hcols : T.numCols = r) (hent : ∀ a b : Fin r, T.entry a b = S a b)
    (u : Fin r → ℚ) {b : List ℚ} (hb : ∀ i : Fin r, b.getD i 0 = u i) :
    S.adjugate *ᵥ u = S.det • fun j : Fin r => ((ratSolve ⟨T, b⟩).solution.getD []).getD j 0 := by
  have hb' : (fun i : Fin r => b.getD i 0) = u := funext hb
  have h : (fun j : Fin r => ((ratSolve ⟨T, b⟩).solution.getD []).getD j 0) = S⁻¹ *ᵥ u := by
    funext j
    rw [getD_ratSolve_solution_of_det_ne_zero hS hrows hcols hent b j, hb']
  rw [h, iqs_adjugate_eq_det_smul_inv hS, smul_mulVec]

end Solve

/-! ### CV4: the pseudo-inverse and the kernel matrix through `adj S` -/

section Place

variable {K : Type*} [Field K] {m n : Type*} {r : ℕ}

/-- `E_J u`: the vector indexed by `n` whose entry at `j` is the sum of the `u k` with `J k = j`. For injective `J`
it is `u k` at `J k` (`iqsPlace_apply_of_injective`) and `0` off the range of `J` (`iqsPlace_apply_of_forall_ne`). -/
def iqsPlace [DecidableEq n] (J : Fin r → n) (u : Fin r → K) : n → K := fun j => ∑ k, if j = J k then u k else 0

/-- For injective `J`, `E_J u` has `u k` at `J k`. -/
theorem iqsPlace_apply_of_injective [DecidableEq n] {J : Fin r → n} (hJ : Function.Injective J) (u : Fin r → K)
    (k : Fin r) : iqsPlace J u (J k) = u k := by
  unfold iqsPlace
  rw [Finset.sum_eq_single k (fun k' _ hk' => ite_eq_right fun h => hk' (hJ h).symm)
    (fun h => absurd (Finset.mem_univ k) h), ite_eq_left rfl]

/-- `E_J u` vanishes off the range of `J`. -/
theorem iqsPlace_apply_of_forall_ne [DecidableEq n] {J : Fin r → n} (u : Fin r → K) {j : n}
    (hj : ∀ k, J k ≠ j) : iqsPlace J u j = 0 :=
  Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hj k h.symm

/-- `E_J u = 1[:, J] u`. -/
theorem one_submatrix_mulVec_eq_iqsPlace [Fintype n] [DecidableEq n] (J : Fin r → n) (u : Fin r → K) :
    (1 : Matrix n n K).submatrix id J *ᵥ u = iqsPlace J u := by
  funext j
  simp only [mulVec, dotProduct, iqsPlace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [submatrix_apply, id_eq, Matrix.one_apply, ite_mul, one_mul, zero_mul]

/-- `π_I w = 1[I, :] w` is `w ∘ I`. -/
theorem one_submatrix_mulVec_rows [Fintype m] [DecidableEq m] (I : Fin r → m) (w : m → K) :
    (1 : Matrix m m K).submatrix I id *ᵥ w = fun k => w (I k) := by
  funext k
  simp only [mulVec, dotProduct]
  simp only [submatrix_apply, id_eq, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- **CV4: the pseudo-inverse.** For the minor `S = M[I, J]`, `M♯ w = E_J (adj S (w ∘ I))`. -/
theorem minorPinv_mulVec_eq [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (M : Matrix m n K)
    (I : Fin r → m) (J : Fin r → n) (w : m → K) :
    minorPinv M I J *ᵥ w = iqsPlace J ((M.submatrix I J).adjugate *ᵥ fun k => w (I k)) := by
  rw [minorPinv, ← mulVec_mulVec, ← mulVec_mulVec, one_submatrix_mulVec_rows, one_submatrix_mulVec_eq_iqsPlace]

/-- **CV4: the kernel matrix.** For the minor `S = M[I, J]`, column `j` of `κ = det S • 1 − M♯ M` is
`det S • eⱼ − E_J (adj S M[I, j])`. -/
theorem minorKernel_col_eq [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (M : Matrix m n K)
    (I : Fin r → m) (J : Fin r → n) (j : n) :
    (minorKernel M I J).col j = (M.submatrix I J).det • Pi.single j 1 -
      iqsPlace J ((M.submatrix I J).adjugate *ᵥ fun k => M (I k) j) := by
  have h : minorPinv M I J *ᵥ (fun l => M l j) =
      iqsPlace J ((M.submatrix I J).adjugate *ᵥ fun k => M (I k) j) := minorPinv_mulVec_eq M I J _
  rw [← h]
  funext i
  rw [col_apply, minorKernel, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.single_apply]
  rfl

end Place

/-! ### CV4 for a maximal-minor finder -/

section Finder

variable {K : Type} [Field K] (F : MaxMinorFinder K) {m n : Type} [Fintype m] [Fintype n] [FinEnum m]
  [FinEnum n]

/-- The rows of the minor found by a finder are distinct (its determinant `δ` is nonzero). -/
theorem find_rows_injective (M : Matrix m n K) : Function.Injective (F.find M).rows := by
  intro a b hab
  by_contra hne
  exact F.delta_ne_zero M (det_zero_of_row_eq hne (funext fun c => by simp only [submatrix_apply, hab]))

/-- The columns of the minor found by a finder are distinct (its determinant `δ` is nonzero). -/
theorem find_cols_injective (M : Matrix m n K) : Function.Injective (F.find M).cols := by
  intro a b hab
  by_contra hne
  exact F.delta_ne_zero M (det_zero_of_column_eq hne fun c => by simp only [submatrix_apply, hab])

variable [DecidableEq m] [DecidableEq n]

/-- **CV4 for a finder: the pseudo-inverse.** `M♯ w = E_J (adj S (w ∘ I))` for the minor `S = M[I, J]` found by
`F`. -/
theorem pinv_mulVec_eq (M : Matrix m n K) (w : m → K) :
    F.pinv M *ᵥ w = iqsPlace (F.find M).cols
      ((M.submatrix (F.find M).rows (F.find M).cols).adjugate *ᵥ fun k => w ((F.find M).rows k)) :=
  minorPinv_mulVec_eq M _ _ w

/-- **CV4 for a finder: preimages.** `pre M w = δ⁻¹ • E_J (adj S (w ∘ I))`. -/
theorem pre_eq (M : Matrix m n K) (w : m → K) :
    F.pre M w = (F.delta M)⁻¹ • iqsPlace (F.find M).cols
      ((M.submatrix (F.find M).rows (F.find M).cols).adjugate *ᵥ fun k => w ((F.find M).rows k)) := by
  rw [MaxMinorFinder.pre, pinv_mulVec_eq]

/-- **CV4 for a finder: the kernel list.** The `j`-th vector of `kerList M` (in the order of `FinEnum.toList n`) is
`δ eⱼ − E_J (adj S M[I, j])`. -/
theorem kerList_eq (M : Matrix m n K) :
    F.kerList M = (FinEnum.toList n).map fun j => F.delta M • Pi.single j 1 -
      iqsPlace (F.find M).cols
        ((M.submatrix (F.find M).rows (F.find M).cols).adjugate *ᵥ fun k => M ((F.find M).rows k) j) := by
  simp only [MaxMinorFinder.kerList, minorKernel_col_eq]
  rfl

/-- **The range test through the preimage**: `w ∈ im M` is tested by `M (pre M w) = w` (equivalent to the Level-F test
`M (M♯ w) = δ w` since `δ ≠ 0`). -/
theorem inRange_eq_decide [DecidableEq K] (M : Matrix m n K) (w : m → K) :
    F.inRange M w = decide (M *ᵥ F.pre M w = w) := by
  rw [MaxMinorFinder.inRange, decide_eq_decide, MaxMinorFinder.pre, mulVec_smul,
    inv_smul_eq_iff₀ (F.delta_ne_zero M)]

end Finder

end ShortestVectorLIP.WordRAM.IqsW
