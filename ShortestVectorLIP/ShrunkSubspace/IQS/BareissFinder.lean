import Mathlib
import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
import ShortestVectorLIP.ShrunkSubspace.IQS.LinAlgF

/-!
# A maximal-minor finder over `ℚ` by fraction-free Bareiss–Jordan elimination

The algorithms of `RankIncrement` ([IQS17], [IQS18]) are parametric in a `MaxMinorFinder`: a procedure that finds a
nonsingular minor of maximal size. `MaxMinorFinder.exhaustive` (in `LinAlgF`) searches all minors and takes
exponential time. This file gives a finder over `ℚ`, `MaxMinorFinder.bareiss`, that replaces the search by one run of
cslib-frontier's executable `clearDenoms` and `bareissElim` (called as they are, not reimplemented), so that the
word-RAM implementations of these two functions (`WordRAM/LinAlg/RatSolve.lean` and `WordRAM/LinAlg/Bareiss.lean`,
where their cost bounds are proved) refine it exactly. No cost bound is proved in this file. The finder has three
steps:

1. the rational table of `M : Matrix m n ℚ` through the enumerations `e` of `m` and `n` (`FinEnum.equiv`): entry
   `(i, j)` is `M (e⁻¹ i) (e⁻¹ j)` (`bareissTable`);
2. cslib-frontier's `clearDenoms` (every row multiplied by the product of its denominators) and `bareissElim`
   (`= bareissElimCols T T.numCols`, fraction-free Bareiss–Jordan elimination over `ℤ`) (`bareissState`);
3. the final pivot rows and pivot columns (`BareissState.pivotRows`, `BareissState.pivotCols`), mapped back to `m`
   and `n` by `e⁻¹` (`bareissMinor`).

**Correctness** (`isMaxMinor_bareissMinor`). By cslib-frontier's loop invariant (`bareissElim_inv`, field
`pivotDet_eq`) the final pivot determinant, which is nonzero, is the determinant of the cleared integer table on the
pivot rows and columns. Clearing denominators multiplies every row by an integer (`clearDenoms_toMatrix_apply`), so
this determinant is the product of these multipliers and of the determinant of `M` on the corresponding rows and
columns (`Matrix.det_mul_column`), which is therefore nonzero. The number of pivots is cslib-frontier's `ratRank` of the table (by definition of
`rationalElim`), which is the rank of the table (`ratRank_eq`), that is, the rank of `M`.

## Main definitions

* `MaxMinorFinder.bareissTable`, `MaxMinorFinder.bareissState`, `MaxMinorFinder.bareissMinor`: the three steps.
* `MaxMinorFinder.bareiss : MaxMinorFinder ℚ`: the finder.

## Main results

* `MaxMinorFinder.bareissMinor_det_ne_zero`, `MaxMinorFinder.bareissMinor_size_eq_rank`,
  `MaxMinorFinder.isMaxMinor_bareissMinor`: correctness.
* `MaxMinorFinder.bareissState_eq`, `MaxMinorFinder.val_equiv_bareissMinor_rows`,
  `MaxMinorFinder.val_equiv_bareissMinor_cols`, `MaxMinorFinder.bareissTable_entry`: the finder in terms of the cslib
  functions refined at the word-RAM level.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Cslib.LinearAlgebra

namespace MaxMinorFinder

section Bareiss

variable {m n : Type} [FinEnum m] [FinEnum n]

/-- The rational table of `M` through the enumerations `e` of `m` and `n` (`FinEnum.equiv`): `card m` rows and
`card n` columns, with entry `M (e⁻¹ i) (e⁻¹ j)` in row `i` and column `j`. -/
def bareissTable (M : Matrix m n ℚ) : RatTable :=
  ⟨FinEnum.card m, FinEnum.card n,
    List.ofFn fun i => List.ofFn fun j => M (FinEnum.equiv.symm i) (FinEnum.equiv.symm j)⟩

/-- The final state of cslib-frontier's fraction-free Bareiss–Jordan elimination (`bareissElim`) of the table of `M`
with cleared row denominators (`clearDenoms`). -/
def bareissState (M : Matrix m n ℚ) : BareissState := bareissElim (clearDenoms (bareissTable M))

/-- The loop invariant of the final state (cslib-frontier's `bareissElim_inv`). -/
theorem bareissState_inv (M : Matrix m n ℚ) :
    BareissInv (clearDenoms (bareissTable M)) (FinEnum.card n) (bareissState M) :=
  bareissElim_inv (clearDenoms_wellFormed _)

/-- The pivot rows of the final state, as row indices of the table (cslib-frontier's `finSel`). -/
def bareissPivotRows (M : Matrix m n ℚ) : Fin (bareissState M).pivotRows.length → Fin (FinEnum.card m) :=
  finSel (bareissState M).pivotRows rfl (bareissState_inv M).row_lt

/-- The pivot columns of the final state, as column indices of the table (cslib-frontier's `finSel`). -/
def bareissPivotCols (M : Matrix m n ℚ) : Fin (bareissState M).pivotRows.length → Fin (FinEnum.card n) :=
  finSel (bareissState M).pivotCols (bareissState_inv M).len_eq (bareissState_inv M).col_dim

/-- **The minor found by Bareiss–Jordan elimination**: the pivot rows and pivot columns of the final state, mapped
back to `m` and `n` through the enumerations. -/
def bareissMinor (M : Matrix m n ℚ) : MinorData m n where
  size := (bareissState M).pivotRows.length
  rows a := FinEnum.equiv.symm (bareissPivotRows M a)
  cols a := FinEnum.equiv.symm (bareissPivotCols M a)

/-! ### The table -/

/-- The entries of the table of `M`. -/
theorem bareissTable_entry (M : Matrix m n ℚ) {i j : ℕ} (hi : i < FinEnum.card m) (hj : j < FinEnum.card n) :
    (bareissTable M).entry i j = M (FinEnum.equiv.symm ⟨i, hi⟩) (FinEnum.equiv.symm ⟨j, hj⟩) := by
  have h1 : i < (List.ofFn fun i : Fin (FinEnum.card m) => List.ofFn fun j : Fin (FinEnum.card n) =>
      M (FinEnum.equiv.symm i) (FinEnum.equiv.symm j)).length := by
    rw [List.length_ofFn]
    exact hi
  have h2 : j < (List.ofFn fun j : Fin (FinEnum.card n) =>
      M (FinEnum.equiv.symm ⟨i, hi⟩) (FinEnum.equiv.symm j)).length := by
    rw [List.length_ofFn]
    exact hj
  change ((List.ofFn fun i : Fin (FinEnum.card m) => List.ofFn fun j : Fin (FinEnum.card n) =>
    M (FinEnum.equiv.symm i) (FinEnum.equiv.symm j)).getD i []).getD j 0 = _
  rw [List.getD_eq_getElem _ _ h1, List.getElem_ofFn, List.getD_eq_getElem _ _ h2, List.getElem_ofFn]

/-- The table of `M` is rectangular. -/
theorem bareissTable_wellFormed (M : Matrix m n ℚ) : (bareissTable M).WellFormed := by
  refine ⟨List.length_ofFn, fun r hr => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact List.length_ofFn

/-- The table of `M`, as a matrix, is `M` reindexed by the enumerations. -/
theorem bareissTable_toMatrix (M : Matrix m n ℚ) :
    (bareissTable M).toMatrix = M.submatrix FinEnum.equiv.symm FinEnum.equiv.symm := by
  ext i j
  exact bareissTable_entry M i.isLt j.isLt

/-! ### Correctness -/

/-- The final state is cslib-frontier's `bareissElimCols` of the cleared table over its `card n` columns (the form in
which the word-RAM level runs the elimination). -/
theorem bareissState_eq (M : Matrix m n ℚ) :
    bareissState M = bareissElimCols (clearDenoms (bareissTable M)) (FinEnum.card n) := rfl

/-- The size of the minor is the number of pivots, which is cslib-frontier's `ratRank` of the table. -/
theorem bareissMinor_size (M : Matrix m n ℚ) : (bareissMinor M).size = ratRank (bareissTable M) := rfl

/-- The rows of the minor, read through the enumeration of `m`, are the pivot rows of the final state. -/
theorem val_equiv_bareissMinor_rows (M : Matrix m n ℚ) (a : Fin (bareissMinor M).size) :
    (FinEnum.equiv ((bareissMinor M).rows a) : ℕ) = (bareissState M).pivotRows[a.val] := by
  change (FinEnum.equiv (FinEnum.equiv.symm (bareissPivotRows M a)) : ℕ) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The columns of the minor, read through the enumeration of `n`, are the pivot columns of the final state. -/
theorem val_equiv_bareissMinor_cols (M : Matrix m n ℚ) (a : Fin (bareissMinor M).size) :
    (FinEnum.equiv ((bareissMinor M).cols a) : ℕ) =
      (bareissState M).pivotCols[a.val]'((bareissState_inv M).len_eq ▸ a.isLt) := by
  change (FinEnum.equiv (FinEnum.equiv.symm (bareissPivotCols M a)) : ℕ) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- **The size of the minor is the rank**: the number of pivots is the rank of the table (cslib-frontier's
`ratRank_eq`), which is the rank of `M`. -/
theorem bareissMinor_size_eq_rank [Fintype n] (M : Matrix m n ℚ) : (bareissMinor M).size = M.rank := by
  rw [bareissMinor_size, ratRank_eq]
  exact (congrArg Matrix.rank (bareissTable_toMatrix M)).trans (rank_submatrix M _ _)

/-- **The minor is nonsingular.** The final pivot determinant is nonzero and is the determinant of the cleared table
on the pivot rows and columns (`BareissInv.pivotDet_eq`); clearing denominators multiplies every row by an integer
(`clearDenoms_toMatrix_apply`), so it is the product of these multipliers and of the determinant of `M` on the same
rows and columns, which is therefore nonzero. -/
theorem bareissMinor_det_ne_zero (M : Matrix m n ℚ) :
    (M.submatrix (bareissMinor M).rows (bareissMinor M).cols).det ≠ 0 := by
  have hinv := bareissState_inv M
  set S := bareissPivotRows M
  set C := bareissPivotCols M
  -- the integer pivot determinant
  have h1 : ((clearDenoms (bareissTable M)).toMatrix.submatrix S C).det ≠ 0 := by
    have h := hinv.pivotDet_ne_zero
    rw [hinv.pivotDet_eq] at h
    exact h
  -- clearing denominators scales the rows
  have h2 : ((clearDenoms (bareissTable M)).toMatrix.submatrix S C).map (fun x : ℤ => (x : ℚ)) =
      of fun a b => (rowMultiplier (bareissTable M) (S a) : ℚ) * ((bareissTable M).toMatrix.submatrix S C) a b := by
    ext a b
    exact clearDenoms_toMatrix_apply (bareissTable M) (S a) (C b)
  have h3 : ((((clearDenoms (bareissTable M)).toMatrix.submatrix S C).det : ℤ) : ℚ) =
      (∏ a, (rowMultiplier (bareissTable M) (S a) : ℚ)) * ((bareissTable M).toMatrix.submatrix S C).det := by
    rw [Int.cast_det, h2, det_mul_column]
  -- the table on the pivot rows and columns is the minor of `M`
  have h4 : (bareissTable M).toMatrix.submatrix S C = M.submatrix (bareissMinor M).rows (bareissMinor M).cols := by
    ext a b
    exact bareissTable_entry M (S a).isLt (C b).isLt
  have h5 : (((((clearDenoms (bareissTable M)).toMatrix.submatrix S C).det : ℤ) : ℚ)) ≠ 0 :=
    Int.cast_ne_zero.mpr h1
  rw [h3, h4] at h5
  exact right_ne_zero_of_mul h5

/-- **Correctness of the Bareiss finder**: its minor is a nonsingular minor of maximal size. -/
theorem isMaxMinor_bareissMinor [Fintype n] (M : Matrix m n ℚ) : IsMaxMinor M (bareissMinor M) :=
  ⟨bareissMinor_det_ne_zero M, bareissMinor_size_eq_rank M⟩

end Bareiss

/-- **The Bareiss maximal-minor finder over `ℚ`**: cslib-frontier's `clearDenoms` and `bareissElim` on the table of
the matrix through the enumerations, and the final pivot rows and columns (`bareissMinor`). -/
def bareiss : MaxMinorFinder ℚ where
  find M := bareissMinor M
  spec M := isMaxMinor_bareissMinor M

/-- The Bareiss finder returns `bareissMinor`. -/
theorem bareiss_find {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] (M : Matrix m n ℚ) :
    bareiss.find M = bareissMinor M := rfl

/-- The rank read off the Bareiss finder is the number of pivots of the final state. -/
theorem bareiss_rk {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] (M : Matrix m n ℚ) :
    bareiss.rk M = (bareissState M).pivotRows.length := rfl

end MaxMinorFinder

end ShortestVectorLIP.ShrunkSubspace
