import Mathlib
import ShortestVectorLIP.ShrunkSubspace.IQS.LinAlgF

/-!
# A maximal-minor finder from a rank function

The algorithms of `RankIncrement` ([IQS17], [IQS18]) are parametric in a `MaxMinorFinder`, a procedure that finds a
nonsingular minor of maximal size. This file builds such a minor from any correct computable rank function, by
greedy selection.

The rank function may work on **codes** (`RankOracleOn α interp`): `α` is a computable type of codes for the elements
of a field `K`, read through a map `interp : α → K` that need not be computable, and the rank function computes the
rank over `K` of the interpreted matrix `M.map interp`. The greedy selection only forms submatrices of the code matrix
and calls the rank function, so it is computable whenever the rank function is, and its minor is a nonsingular
maximal minor of `M.map interp` (`RankOracleOn.isMaxMinor_minor`). This is the form needed for a field such as
`ℚ(ζ_d)`, whose elements are represented by computable codes over `ℚ`: there the rank function is to be obtained from
a rank function over `ℚ` through the regular representation (this instance is not stated here). For codes that are the
elements themselves (`RankOracle K`, `RankOracle.toOn`, with `interp = id`) the selection is a `MaxMinorFinder K`
(`MaxMinorFinder.ofRank`).

**The greedy selection.** For a code matrix `M : Matrix m n α`, with `N = M.map interp`:

1. scan the columns in the order of the enumeration of `n` (`FinEnum.toList`), and keep a column `j` iff the rank of
   the kept columns together with `j` exceeds the number `k` of kept columns (`RankOracleOn.keptColsAux`; one call
   `rk (M.submatrix id J')`, `J' : Fin (k + 1) → n`, per column). The kept columns of `N` stay linearly independent,
   so `k` is their rank, and every rejected column of `N` lies in their span. Hence the kept columns `J` give a basis
   of the column space of `N` and `|J| = rank N` (`RankOracleOn.length_keptCols`);
2. do the same with the rows of `M[:, J]` (the columns of its transpose; `RankOracleOn.keptRows`): this gives
   `rank N[:, J] = |J|` linearly independent rows `I` of `N[:, J]` (`RankOracleOn.length_keptRows`), so the square
   matrix `N[I, J]` has linearly independent rows and is invertible (`RankOracleOn.isMaxMinor_minor`).

The rank function is called once per column of `M` (first pass) and once per row of `M` (second pass, on `M[:, J]`).
The kept indices are accumulated most recent first, so they are listed in the reverse order of the scan.

## Main definitions

* `RankOracleOn α interp`: a computable rank function on code matrices; `RankOracle K`: on matrices over `K`.
* `RankOracleOn.keptCols`, `RankOracleOn.keptRows`, `RankOracleOn.minor`: the greedy selection.
* `MaxMinorFinder.ofRank`: the finder of a rank oracle over `K`; `RankOracle.ofFinder`: conversely, the rank function
  of a finder; `RankOracle.toOn`: a rank oracle over `K` as a rank oracle on codes with `interp = id`.

## Main results

* `RankOracleOn.linearIndependent_keptCols`, `RankOracleOn.length_keptCols`, `RankOracleOn.length_keptRows`.
* `RankOracleOn.isMaxMinor_minor`: correctness of the greedy selection.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module Submodule Set

/-- A computable rank function on matrices of codes: `α` is a type of codes for the elements of a field `K`, read
through `interp : α → K`, and the rank function computes the rank over `K` of the interpreted matrix. Index types are
enumerated (`FinEnum`). -/
structure RankOracleOn (α : Type) {K : Type} [Field K] (interp : α → K) where
  /-- The rank function. -/
  rk : {m n : Type} → [Fintype m] → [Fintype n] → [FinEnum m] → [FinEnum n] → Matrix m n α → ℕ
  /-- Its specification: it computes the rank of the interpreted matrix. -/
  spec : ∀ {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] (M : Matrix m n α),
    rk M = (M.map interp).rank

/-- A computable rank function on matrices over a field `K` whose index types are enumerated (`FinEnum`), with its
specification. It is the rank oracle on codes with `interp = id` (`RankOracle.toOn`). -/
structure RankOracle (K : Type) [Field K] where
  /-- The rank function. -/
  rk : {m n : Type} → [Fintype m] → [Fintype n] → [FinEnum m] → [FinEnum n] → Matrix m n K → ℕ
  /-- Its specification: it computes the rank. -/
  spec : ∀ {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] (M : Matrix m n K), rk M = M.rank

namespace RankOracleOn

/-! ### Columns of a list of column indices -/

section Cols

variable {K : Type} [Field K] {m n : Type}

/-- The columns of a list `L` of column indices have rank `|L|` iff they are linearly independent. -/
theorem rank_submatrix_get_eq_length_iff (N : Matrix m n K) (L : List n) :
    (N.submatrix id L.get).rank = L.length ↔ LinearIndependent K (fun t => N.col (L.get t)) := by
  rw [rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact eq_comm

omit [Field K] in
/-- The columns of `j :: L` are those of `L` with the column `j` in front. -/
private theorem col_get_cons (N : Matrix m n K) (j : n) (L : List n) :
    (fun t : Fin (j :: L).length => N.col ((j :: L).get t)) = Fin.cons (N.col j) (fun t => N.col (L.get t)) := by
  funext t
  refine Fin.cases ?_ (fun i => ?_) t <;> rfl

/-- A column of a list of columns lies in their span. -/
private theorem col_mem_span_of_mem (N : Matrix m n K) {L : List n} {j : n} (hj : j ∈ L) :
    N.col j ∈ span K (range fun t => N.col (L.get t)) := by
  obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hj
  exact subset_span ⟨t, rfl⟩

/-- The columns of the empty list are linearly independent. -/
private theorem linearIndependent_col_get_nil (N : Matrix m n K) :
    LinearIndependent K (fun t => N.col (([] : List n).get t)) := by
  have : IsEmpty (Fin ([] : List n).length) := Fin.isEmpty'
  exact linearIndependent_empty_type

end Cols

variable {α K : Type} [Field K] {interp : α → K} (R : RankOracleOn α interp) {m n : Type} [Fintype m] [FinEnum m]

/-! ### Greedy selection of columns -/

/-- One greedy pass over the columns `js`, starting from the kept columns `acc` (most recent first): a column `j` is
kept iff the rank of the kept columns together with `j` exceeds the number of kept columns. -/
def keptColsAux (M : Matrix m n α) : List n → List n → List n
  | acc, [] => acc
  | acc, j :: js =>
    if acc.length < R.rk (M.submatrix id (j :: acc).get) then keptColsAux M (j :: acc) js
    else keptColsAux M acc js

/-- The rank function on columns `J` of a code matrix is the rank of the columns `J` of the interpreted matrix. -/
theorem rk_submatrix (M : Matrix m n α) {k : ℕ} (J : Fin k → n) :
    R.rk (M.submatrix id J) = ((M.map interp).submatrix id J).rank := by
  rw [R.spec, Matrix.submatrix_map]

/-- **Kept step.** If the rank of the kept columns `acc` together with `j` exceeds `|acc|`, the interpreted columns of
`j :: acc` are linearly independent. -/
theorem linearIndependent_cons_of_lt (M : Matrix m n α) {acc : List n} {j : n}
    (h : acc.length < R.rk (M.submatrix id (j :: acc).get)) :
    LinearIndependent K (fun t => (M.map interp).col ((j :: acc).get t)) := by
  rw [R.rk_submatrix] at h
  apply (rank_submatrix_get_eq_length_iff (M.map interp) (j :: acc)).mp
  have hle := rank_le_card_width ((M.map interp).submatrix id (j :: acc).get)
  rw [Fintype.card_fin] at hle
  simp only [List.length_cons] at hle ⊢
  omega

/-- **Rejected step.** If the interpreted columns of `acc` are linearly independent and the rank of `acc` together with
`j` does not exceed `|acc|`, the interpreted column `j` lies in the span of the interpreted columns of `acc`. -/
theorem col_mem_span_of_not_lt (M : Matrix m n α) {acc : List n} {j : n}
    (hacc : LinearIndependent K (fun t => (M.map interp).col (acc.get t)))
    (h : ¬ acc.length < R.rk (M.submatrix id (j :: acc).get)) :
    (M.map interp).col j ∈ span K (range fun t => (M.map interp).col (acc.get t)) := by
  rw [R.rk_submatrix] at h
  by_contra hj
  have hli : LinearIndependent K (fun t => (M.map interp).col ((j :: acc).get t)) := by
    rw [col_get_cons]
    exact hacc.finCons hj
  have := (rank_submatrix_get_eq_length_iff (M.map interp) (j :: acc)).mpr hli
  simp only [List.length_cons] at this
  omega

/-- **Invariant of the greedy pass.** If the interpreted columns of `acc` are linearly independent, so are the
interpreted columns kept by the pass over `js`, and the interpreted columns of `acc` and of `js` all lie in their
span. -/
theorem keptColsAux_spec (M : Matrix m n α) : ∀ (js acc : List n),
    LinearIndependent K (fun t => (M.map interp).col (acc.get t)) →
      LinearIndependent K (fun t => (M.map interp).col ((R.keptColsAux M acc js).get t)) ∧
        ∀ j, j ∈ acc ∨ j ∈ js →
          (M.map interp).col j ∈ span K (range fun t => (M.map interp).col ((R.keptColsAux M acc js).get t))
  | [], acc, hacc => by
    refine ⟨hacc, fun j hj => ?_⟩
    rcases hj with hj | hj
    · exact col_mem_span_of_mem (M.map interp) hj
    · exact absurd hj List.not_mem_nil
  | j :: js, acc, hacc => by
    by_cases h : acc.length < R.rk (M.submatrix id (j :: acc).get)
    · have e : R.keptColsAux M acc (j :: js) = R.keptColsAux M (j :: acc) js := by
        rw [keptColsAux, ite_eq_left h]
      rw [e]
      obtain ⟨h1, h2⟩ := keptColsAux_spec M js (j :: acc) (R.linearIndependent_cons_of_lt M h)
      refine ⟨h1, fun j' hj' => h2 j' ?_⟩
      rcases hj' with hj' | hj'
      · exact Or.inl (List.mem_cons_of_mem _ hj')
      · rcases List.mem_cons.mp hj' with rfl | hj'
        · exact Or.inl List.mem_cons_self
        · exact Or.inr hj'
    · have e : R.keptColsAux M acc (j :: js) = R.keptColsAux M acc js := by
        rw [keptColsAux, ite_eq_right h]
      rw [e]
      obtain ⟨h1, h2⟩ := keptColsAux_spec M js acc hacc
      refine ⟨h1, fun j' hj' => ?_⟩
      rcases hj' with hj' | hj'
      · exact h2 j' (Or.inl hj')
      · rcases List.mem_cons.mp hj' with rfl | hj'
        · refine span_le.mpr ?_ (R.col_mem_span_of_not_lt M hacc h)
          rintro _ ⟨t, rfl⟩
          exact h2 _ (Or.inl (List.get_mem _ _))
        · exact h2 j' (Or.inr hj')

variable [FinEnum n]

/-- The columns kept by a greedy pass over all columns in the order of the enumeration of `n` (listed in reverse
order of the scan). -/
def keptCols (M : Matrix m n α) : List n := R.keptColsAux M [] (FinEnum.toList n)

/-- The interpreted kept columns are linearly independent. -/
theorem linearIndependent_keptCols (M : Matrix m n α) :
    LinearIndependent K (fun t => (M.map interp).col ((R.keptCols M).get t)) :=
  (R.keptColsAux_spec M (FinEnum.toList n) [] (linearIndependent_col_get_nil (M.map interp))).1

/-- **The number of kept columns is the rank** of the interpreted matrix: the interpreted kept columns are linearly
independent and span its column space. -/
theorem length_keptCols [Fintype n] (M : Matrix m n α) : (R.keptCols M).length = (M.map interp).rank := by
  have h2 := (R.keptColsAux_spec M (FinEnum.toList n) [] (linearIndependent_col_get_nil (M.map interp))).2
  have hspan : span K (range fun t => (M.map interp).col ((R.keptCols M).get t)) =
      span K (range (M.map interp).col) := by
    refine le_antisymm (span_mono ?_) (span_le.mpr ?_)
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨j, rfl⟩
      exact h2 j (Or.inr (FinEnum.mem_toList j))
  rw [rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card (R.linearIndependent_keptCols M),
    Fintype.card_fin]

/-- The interpreted kept columns form a submatrix of rank equal to their number. -/
theorem rank_submatrix_keptCols (M : Matrix m n α) :
    ((M.map interp).submatrix id (R.keptCols M).get).rank = (R.keptCols M).length :=
  (rank_submatrix_get_eq_length_iff (M.map interp) (R.keptCols M)).mpr (R.linearIndependent_keptCols M)

/-! ### Greedy selection of rows and the minor -/

/-- The rows kept by a greedy pass over the rows of `M[:, J]` (the columns of its transpose), for the kept columns
`J` of `M`. -/
def keptRows (M : Matrix m n α) : List m := R.keptCols (M.submatrix id (R.keptCols M).get)ᵀ

/-- There are as many kept rows as kept columns: both are the rank of the interpreted `M[:, J]`. -/
theorem length_keptRows (M : Matrix m n α) : (R.keptRows M).length = (R.keptCols M).length := by
  rw [keptRows, length_keptCols, Matrix.transpose_map, rank_transpose, ← Matrix.submatrix_map,
    rank_submatrix_keptCols]

/-- **The minor found by greedy selection**: the kept rows `I` of `M[:, J]` and the kept columns `J` of `M`. -/
def minor (M : Matrix m n α) : MinorData m n where
  size := (R.keptCols M).length
  rows t := (R.keptRows M).get (Fin.cast (R.length_keptRows M).symm t)
  cols := (R.keptCols M).get

/-- **Correctness of greedy selection**: `N[I, J]` is a nonsingular minor of maximal size of the interpreted matrix
`N = M.map interp`. Its size is the number of kept columns, which is the rank (`length_keptCols`), and its rows are
the interpreted kept rows of `M[:, J]`, which are linearly independent (`linearIndependent_keptCols` for the
transpose), so it is invertible. -/
theorem isMaxMinor_minor [Fintype n] (M : Matrix m n α) : IsMaxMinor (M.map interp) (R.minor M) := by
  refine ⟨?_, R.length_keptCols M⟩
  have hrow : LinearIndependent K ((M.map interp).submatrix (R.minor M).rows (R.minor M).cols).row :=
    (R.linearIndependent_keptCols (M.submatrix id (R.keptCols M).get)ᵀ).comp _
      (Fin.cast_injective (R.length_keptRows M).symm)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hrow)).ne_zero

end RankOracleOn

namespace RankOracle

variable {K : Type} [Field K]

/-- A rank oracle over `K` as a rank oracle on codes that are the elements themselves (`interp = id`). -/
def toOn (R : RankOracle K) : RankOracleOn K (id : K → K) where
  rk M := R.rk M
  spec M := by
    rw [Matrix.map_id]
    exact R.spec M

/-- The rank function read off a maximal-minor finder (`MaxMinorFinder.rk`). -/
def ofFinder (F : MaxMinorFinder K) : RankOracle K where
  rk M := F.rk M
  spec M := F.rk_eq M

end RankOracle

/-- **The maximal-minor finder of a rank oracle** over `K`, by greedy selection of columns and then of rows
(`RankOracleOn.minor` for `RankOracle.toOn`). -/
def MaxMinorFinder.ofRank {K : Type} [Field K] (R : RankOracle K) : MaxMinorFinder K where
  find M := R.toOn.minor M
  spec M := by simpa only [Matrix.map_id] using R.toOn.isMaxMinor_minor M

end ShortestVectorLIP.ShrunkSubspace
