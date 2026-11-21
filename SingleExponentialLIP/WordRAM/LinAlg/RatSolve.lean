import SingleExponentialLIP.WordRAM.LinAlg.Bareiss
import SingleExponentialLIP.WordRAM.Bignum.Rat

/-!
# Solving rational linear systems on the word RAM

cslib-frontier's executable and verified linear solver `Cslib.LinearAlgebra.ratSolve`
(`CslibFrontier/Algorithms/LinearAlgebra/BareissElimination.lean`, with its soundness and
completeness `ratSolve_spec` and its output bounds `ratSolve_entry_bounds`) is implemented here on
the word RAM. For a system `A x = b` with an `m × n` rational matrix `A`, `ratSolve` clears the row
denominators of the augmented table `[A | b]` (`clearDenoms (augmentRatTable A b)`), runs
fraction-free Bareiss–Jordan elimination over the `n` columns of `A` (`bareissElimCols`, realized by
`BareissElimColsW` of `LinAlg/Bareiss.lean`), tests consistency, and reads off a canonical solution.
The programs compute exactly these functions, so `ratSolve_spec` and `ratSolve_entry_bounds` carry
over. The algorithm of the paper solves such systems for the rational orthogonal projections of
Lemma 1 (coordinate bounds; `Algorithm/Ambient.lean`, `projF`); this file supplies their word-RAM
implementation with explicit instruction and memory bounds, and proves no numbered lemma of the
paper.

## Representation

* `RatTableAt w m p M f`: the numbers of rows and columns at `p` and `p + 1`, and at
  `p + 2 + (i * numCols + j)` a pointer to the rational `M.entry i j` (`RatAt`: numerator and
  denominator in lowest terms); the table is rectangular (`M.WellFormed`), and all cells lie below
  `f`. Frame lemmas `RatTableAt.mono_mem`, `RatTableAt.mono`, and `RatTableAt.unique`.
* Vectors are the `VecAt` of `WordRAM/Numbers.lean` (the length, then pointers to rationals), with
  `VecAt.mono`. The right-hand side is the vector of `b.getD i 0` for the rows `i` of `A`, and a
  solution `sol` is written as the vector of `sol.getD j 0` for the columns `j`.

## Programs

* `AugmentW` (24 registers; cslib-frontier's `ArrayCopy` in the bank `0, …, 6`): the table
  `augmentRatTable A b` at the frontier, row by row: a copy of the `n` pointers of the row of `A`
  and the pointer to `b i`. The rationals are shared with `A` and `b`.
* `ClearDenomsW` (58 registers; `NatMul`, `NatDivMod`, `IntOfNat`, `IntMul` in the bank
  `0, …, 35`): `clearDenoms M` for an `m × n` rational table `M`. For every row, the product `d` of
  its denominators by a loop of `NatMul` from the block `1` (`denProd`, the row multiplier
  `rowDenomProd` of `clearDenoms`), then every entry `num · (d / den)` with `NatDivMod` (an exact
  division), `IntOfNat` and `IntMul` (`clearDenoms_entry`).
* `RatSolveTail` (87 registers; `IntNeg` and `RatMake` in the bank `0, …, 56`): from a state of the
  elimination, the consistency test of `ratSolve` (`solConsistent`: every row is a pivot row, read
  from the pivot-row flags of the state, or has a zero in the last column, read from the digit
  count of its magnitude), and on success the solution vector `solVec`: for every column `c`, a
  search of the pivot columns for `c` (the `find?` of `ratSolve` on the zipped pivots,
  `find_zip_some`, `find_zip_none`), and for the pivot pair `(p, c)` the rational
  `Rat.divInt e_pn Δ`, made by `RatMake` from `± e_pn` and the block of `|Δ|` after moving the sign
  of `Δ` to the numerator (`IntNeg` if `Δ < 0`; `divInt_eq_signed`). Every non-pivot column points
  to one rational `0` written after the vector.
* `RatSolveW` (124 registers; the four routines in the bank `0, …, 110`): all of `ratSolve`. Its
  flag is `1` exactly when `(ratSolve sys).solution.isSome` (`ratSolve_isSome`), and then the
  vector at `res` holds the solution (`ratSolve_eq_some`).

## Costs

For an `m × n` system whose numerators and denominators have absolute value at most `2 ^ b` (the
hypotheses of `ratSolve_entry_bounds`), let
`K = log₂ (stageEntryBound m (n + 1) (2 ^ ((n + 2) b))) + 1`. By `clearDenoms_abs_le` the cleared
table has entries at most `2 ^ ((n + 2) b)`, so `K` is the bit-length parameter of
`BareissElimColsW`, and by `bareissInv_entry_bound` (`natAbs_entry_le`, `natAbs_pivotDet_le`) the
last column and the pivot determinant of the final state are bounded by
`stageEntryBound m (n + 1) (2 ^ ((n + 2) b))`. In clearing an `m × n'` table with
`L = (n' + 1) b + 1`, the products of denominators are at most `2 ^ (n' b)` (`denProd_le`), and all
digit counts and bit lengths are at most `L`.

* `AugmentW.time m n = m (7 n + 18) + 20`, `AugmentW.alloc m n = m (n + 1) + n + 2`.
* `ClearDenomsW.time m n' b = m (n' (prodTime L + entryTime L + 4) + 17) + 16` with
  `prodTime L = 40 (L + 1)²` and `entryTime L = 160 (L + 1)²`, and
  `ClearDenomsW.alloc m n' b = m n' + 2 + m (n' (prodAlloc L + entryAlloc L) + 2)` with
  `prodAlloc L = 2 L + 1` and `entryAlloc L = 3 (L + 2)²`.
* `RatSolveTail.time m n K = 15 m + n (colTime m K + 2) + 50` with
  `colTime m K = 7 m + pivotTime K + 10` and `pivotTime K = RatMake.time (2 K) (2 K) + 7 K + 42`,
  and `RatSolveTail.alloc n K = n colAlloc K + n + 7` with
  `colAlloc K = K + 2 + RatMake.alloc (2 K) (2 K)`.
* `RatSolveW.time m n b K = AugmentW.time m n + ClearDenomsW.time m (n + 1) b +
  BareissElimColsW.time m (n + 1) n K + RatSolveTail.time m n K + 40`, and
  `RatSolveW.alloc m n b K` is the sum of the four allocations.

The word size enters only through `2 ≤ w` and the single `Fits` hypothesis on the largest address.

## Main results

* `AugmentW.exec`, `ClearDenomsW.exec`, `RatSolveTail.exec`, `RatSolveW.exec`, and their
  `exec_rename` forms on injectively renamed registers.
* `clearDenoms_entry`, `rowDenomProd_normalizedRatRow`, `augmentRatTable_entry_lt`,
  `augmentRatTable_entry_last`: the entries of the tables.
* `ratSolve_solution`, `ratSolve_isSome`, `ratSolve_eq_some`: `ratSolve` in terms of the final state
  of the elimination.

## Implementation notes

All new data lie in `[f, frontier)` and nothing below `f` is written. The augmented table is written
at `f`, the integer table at the frontier after it, then the states of the elimination, and the
solution vector at the frontier after the last state, followed by the rational `0` and the
rationals of the pivot columns. Rationals that must survive the later pointer writes are tracked by
`RatAbove` (all their cells above a bound).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

/-! ### Representation -/

/-- A rational table at `p`: the cells `p` and `p + 1` hold the numbers of rows and columns, the
cell `p + 2 + (i * numCols + j)` holds a pointer to the rational `M.entry i j` (`RatAt`,
row-major), the table is rectangular, and all cells lie below `f`. -/
def RatTableAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (M : RatTable) (f : ℕ) : Prop :=
  M.WellFormed ∧ p + 2 + M.numRows * M.numCols ≤ f ∧ m p = M.numRows ∧ m (p + 1) = M.numCols ∧
    ∀ i < M.numRows, ∀ j < M.numCols, RatAt w m (m (p + 2 + (i * M.numCols + j))) (M.entry i j) f

section Frame

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

/-- The two header cells of a rational table lie below `f`. -/
theorem RatTableAt.lt {p : ℕ} {M : RatTable} (h : RatTableAt w m p M f) : p + 1 < f := by
  have := h.2.1
  omega

/-- **Frame.** A rational table below `f` stays valid when memory below `f` is unchanged. -/
theorem RatTableAt.mono_mem {p : ℕ} {M : RatTable} (h : RatTableAt w m p M f)
    (hm : ∀ a < f, m' a = m a) : RatTableAt w m' p M f := by
  obtain ⟨hM, hp, hr, hc, he⟩ := h
  refine ⟨hM, hp, by rw [hm p (by omega), hr], by rw [hm (p + 1) (by omega), hc],
    fun i hi j hj => ?_⟩
  have hidx := idx_lt hi hj
  rw [hm _ (by omega)]
  exact (he i hi j hj).mono_mem hm

/-- Raising the bound keeps a rational table valid. -/
theorem RatTableAt.mono {p : ℕ} {M : RatTable} {f' : ℕ} (h : RatTableAt w m p M f)
    (hf : f ≤ f') : RatTableAt w m p M f' :=
  ⟨h.1, h.2.1.trans hf, h.2.2.1, h.2.2.2.1, fun i hi j hj => (h.2.2.2.2 i hi j hj).mono hf⟩

/-- Raising the bound keeps a vector valid. -/
theorem VecAt.mono {p k : ℕ} {v : Fin k → ℚ} {f' : ℕ} (h : VecAt w m p v f) (hf : f ≤ f') :
    VecAt w m p v f' :=
  ⟨by have := h.1; omega, h.2.1, fun i => (h.2.2 i).mono hf⟩

end Frame

section Unique

variable {w : ℕ} {m : ℕ → ℕ}

/-- A rational cell stores at most one rational. -/
theorem RatAt.unique {p f f' : ℕ} {q q' : ℚ} (h : RatAt w m p q f) (h' : RatAt w m p q' f') :
    q = q' :=
  Rat.ext (h.2.1.unique h'.2.1) (h.2.2.1.unique h'.2.2.1)

/-- Two rectangular rational tables of the same dimensions with the same entries are equal. -/
theorem RatTable.eq_of_entry_eq {M M' : RatTable} (hM : M.WellFormed) (hM' : M'.WellFormed)
    (hr : M.numRows = M'.numRows) (hc : M.numCols = M'.numCols)
    (he : ∀ i < M.numRows, ∀ j < M.numCols, M.entry i j = M'.entry i j) : M = M' := by
  obtain ⟨r, c, rows⟩ := M
  obtain ⟨r', c', rows'⟩ := M'
  simp only at hr hc
  subst hr hc
  obtain ⟨hl, hrow⟩ := hM
  obtain ⟨hl', hrow'⟩ := hM'
  simp only at hl hrow hl' hrow' he
  congr 1
  apply List.ext_getElem (hl.trans hl'.symm)
  intro i hi hi'
  have hir : i < r := hl ▸ hi
  have hli : rows[i].length = c := hrow _ (List.getElem_mem hi)
  have hli' : rows'[i].length = c := hrow' _ (List.getElem_mem hi')
  apply List.ext_getElem (hli.trans hli'.symm)
  intro j hj hj'
  have hjc : j < c := hli ▸ hj
  have := he i hir j hjc
  simpa only [RatTable.entry, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi',
    List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] using this

/-- **The representation determines the table.** A rational table cell stores at most one
table. -/
theorem RatTableAt.unique {p f f' : ℕ} {M M' : RatTable} (h : RatTableAt w m p M f)
    (h' : RatTableAt w m p M' f') : M = M' := by
  obtain ⟨hM, -, hr, hc, he⟩ := h
  obtain ⟨hM', -, hr', hc', he'⟩ := h'
  have hrows : M.numRows = M'.numRows := hr.symm.trans hr'
  have hcols : M.numCols = M'.numCols := hc.symm.trans hc'
  refine RatTable.eq_of_entry_eq hM hM' hrows hcols fun i hi j hj => ?_
  have e := he i hi j hj
  have e' := he' i (hrows ▸ hi) j (hcols ▸ hj)
  rw [← hcols] at e'
  exact e.unique e'

end Unique

/-! ### Facts on the augmented table and on clearing denominators -/

section Facts

/-- The augmented table is rectangular. -/
theorem augmentRatTable_wellFormed (A : RatTable) (b : List ℚ) :
    (augmentRatTable A b).WellFormed := by
  refine ⟨by simp [augmentRatTable], fun r hr => ?_⟩
  simp only [augmentRatTable, List.mem_map, List.mem_range] at hr
  obtain ⟨i, _, rfl⟩ := hr
  simp [normalizedRatRow, augmentRatTable]

/-- The entries of the augmented table in the columns of `A`. -/
theorem augmentRatTable_entry_lt (A : RatTable) (b : List ℚ) {i j : ℕ} (hi : i < A.numRows)
    (hj : j < A.numCols) : (augmentRatTable A b).entry i j = A.entry i j := by
  have h := augmentRatTable_toMatrix_apply A b ⟨i, hi⟩ ⟨j, by show j < A.numCols + 1; omega⟩
  simp only [RatTable.toMatrix_apply, hj, ↓reduceDIte] at h
  exact h

/-- The entries of the augmented table in its last column. -/
theorem augmentRatTable_entry_last (A : RatTable) (b : List ℚ) {i : ℕ} (hi : i < A.numRows) :
    (augmentRatTable A b).entry i A.numCols = b.getD i 0 := by
  have h := augmentRatTable_toMatrix_apply A b ⟨i, hi⟩
    ⟨A.numCols, by show A.numCols < A.numCols + 1; omega⟩
  simp only [RatTable.toMatrix_apply, lt_self_iff_false, ↓reduceDIte] at h
  exact h

/-- The product of the denominators of the entries `0, …, j - 1` of row `i`, as a left fold. -/
def denProd (M : RatTable) (i j : ℕ) : ℕ :=
  (List.range j).foldl (fun acc c => acc * (M.entry i c).den) 1

/-- The empty product. -/
theorem denProd_zero (M : RatTable) (i : ℕ) : denProd M i 0 = 1 := rfl

/-- One more factor. -/
theorem denProd_succ (M : RatTable) (i j : ℕ) :
    denProd M i (j + 1) = denProd M i j * (M.entry i j).den := by
  simp only [denProd, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The row multiplier of `clearDenoms` is the product of all denominators of the row. -/
theorem rowDenomProd_normalizedRatRow (M : RatTable) (i : ℕ) :
    rowDenomProd (normalizedRatRow M i) = denProd M i M.numCols := by
  simp only [rowDenomProd, normalizedRatRow, List.foldl_map, denProd]

/-- **The entries of `clearDenoms`.** -/
theorem clearDenoms_entry (M : RatTable) {i j : ℕ} (hi : i < M.numRows) (hj : j < M.numCols) :
    (clearDenoms M).entry i j =
      (M.entry i j).num * ((denProd M i M.numCols / (M.entry i j).den : ℕ) : ℤ) := by
  rw [← rowDenomProd_normalizedRatRow]
  simp only [IntTable.entry, Cslib.rowEntry, clearDenoms]
  rw [List.getD_map_range _ [] hi]
  simp only [clearRow, normalizedRatRow, List.map_map, Function.comp_def]
  rw [List.getD_map_range _ 0 hj]
  rfl

/-- Every denominator of a row divides the row multiplier. -/
theorem den_dvd_denProd (M : RatTable) {i j : ℕ} (hj : j < M.numCols) :
    (M.entry i j).den ∣ denProd M i M.numCols := by
  rw [← rowDenomProd_normalizedRatRow]
  exact den_dvd_rowDenomProd (by
    simp only [normalizedRatRow, List.mem_map, List.mem_range]; exact ⟨j, hj, rfl⟩)

/-- The product of denominators is positive. -/
theorem denProd_pos (M : RatTable) (i j : ℕ) : 0 < denProd M i j := by
  induction j with
  | zero => exact Nat.one_pos
  | succ j ih => rw [denProd_succ]; exact Nat.mul_pos ih (M.entry i j).den_pos

/-- With denominators at most `2 ^ b`, the product of `j` of them is at most `2 ^ (j b)`. -/
theorem denProd_le (M : RatTable) {i b : ℕ} (hb : ∀ j < M.numCols, (M.entry i j).den ≤ 2 ^ b)
    {j : ℕ} (hj : j ≤ M.numCols) : denProd M i j ≤ 2 ^ (j * b) := by
  induction j with
  | zero => simp [denProd_zero]
  | succ j ih =>
    rw [denProd_succ, Nat.succ_mul, pow_add]
    exact Nat.mul_le_mul (ih (by omega)) (hb j (by omega))

end Facts


/-! ### The augmented table on the word RAM -/

namespace AugmentW

/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 24 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 24 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 24 := 2
/-- The address of the table `A` (preserved). -/
abbrev pa : Fin 24 := 7
/-- The address of the vector `b` (preserved). -/
abbrev pb : Fin 24 := 8
/-- The frontier. -/
abbrev frontier : Fin 24 := 9
/-- The result: the address of the augmented table, the initial frontier. -/
abbrev res : Fin 24 := 10
/-- Constant one. -/
abbrev one : Fin 24 := 11
/-- Constant two. -/
abbrev two : Fin 24 := 12
/-- The number of rows `m`. -/
abbrev nr : Fin 24 := 13
/-- The number of columns `n` of `A`. -/
abbrev nc : Fin 24 := 14
/-- The number of columns `n + 1` of the augmented table. -/
abbrev nc1 : Fin 24 := 15
/-- The address `pa + 2` of the entry pointers of `A`. -/
abbrev src : Fin 24 := 16
/-- The address `res + 2` of the entry pointers of the augmented table. -/
abbrev dst : Fin 24 := 17
/-- The address `pb + 1` of the entry pointers of `b`. -/
abbrev vb : Fin 24 := 18
/-- The row index `i`. -/
abbrev ii : Fin 24 := 19
/-- The address `src + i n` of the pointers of row `i` of `A`. -/
abbrev rowS : Fin 24 := 20
/-- The address `dst + i (n + 1)` of the pointers of row `i` of the augmented table. -/
abbrev rowD : Fin 24 := 21
/-- Address scratch. -/
abbrev addr : Fin 24 := 22
/-- Scratch. -/
abbrev tmp : Fin 24 := 23

/-- Row `i`: copy the `n` pointers of row `i` of `A` (`ArrayCopy`, in the bank `0, …, 6`), then the
pointer to `b i`. -/
def rowBody : Code .standard 24 := ram[
  tmp ← ii * nc; rowS ← src + tmp; tmp ← ii * nc1; rowD ← dst + tmp;
  cSrc ← rowS; cDst ← rowD; cLen ← nc;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  addr ← vb + ii; tmp ← *addr; addr ← rowD + nc; *addr ← tmp; ii ← ii + one ]

/-- The loop over the rows. -/
def rowsLoop : Code .standard 24 := .loop (.lt ii nr) rowBody

/-- **The augmented table** `[A | b]` (`augmentRatTable`): the header `m, n + 1` at the frontier,
then for every row the pointers of the row of `A` and the pointer to `b i`. The rationals are
shared with `A` and `b`. -/
def program : Code .standard 24 := ram[
  one ← #1; two ← #2; nr ← *pa; addr ← pa + one; nc ← *addr; nc1 ← nc + one;
  res ← frontier; *res ← nr; addr ← res + one; *addr ← nc1;
  src ← pa + two; dst ← res + two; vb ← pb + one; tmp ← nr * nc1; frontier ← dst + tmp;
  ii ← #0; ⟪rowsLoop⟫ ]

/-- The instruction bound, for an `m × n` table `A`. -/
def time (m n : ℕ) : ℕ := m * (7 * n + 18) + 20

/-- The cells allocated at the frontier: the header and the `m (n + 1)` pointers, and `n` more so
that `n + 1` fits a word. -/
def alloc (m n : ℕ) : ℕ := m * (n + 1) + n + 2

/-- `ArrayCopy` in the bank `0, …, 6`. -/
private theorem copy_exec {w : ℕ} (x : Data 24) {s d k : ℕ} (hs : x.regs cSrc = s)
    (hd : x.regs cDst = d) (hk : x.regs cLen = k) (h1 : Fits w 1) (hfs : Fits w (s + k))
    (hfd : Fits w (d + k)) (hdisj : s + k ≤ d) :
    ∃ y, ExecWithin w (ArrayCopy.program.rename (natBank (k := 7) (n := 24) (by norm_num))) x y
        (7 * k + 4) ∧
      y.mem = ArrayCopy.copyPrefix x.mem s d k ∧ ∀ q : Fin 24, 7 ≤ q.val → y.regs q = x.regs q := by
  have hs' : (x.comap (natBank (k := 7) (n := 24) (by norm_num))).regs ArrayCopy.src = s := hs
  have hd' : (x.comap (natBank (k := 7) (n := 24) (by norm_num))).regs ArrayCopy.dst = d := hd
  have hk' : (x.comap (natBank (k := 7) (n := 24) (by norm_num))).regs ArrayCopy.len = k := hk
  obtain ⟨y, hy, ⟨hm, -, -, -⟩, hout⟩ := ExecWithin.rename_post (natBank_injective _)
    (ArrayCopy.exec (x.comap (natBank (k := 7) (n := 24) (by norm_num))) h1
      (by rw [hs', hk']; exact hfs) (by rw [hd', hk']; exact hfd)
      (by rw [hs', hd', hk']; exact hdisj))
  refine ⟨y, by rw [hk'] at hy; exact hy, ?_, fun q hq => hout q (natBank_ne _ hq)⟩
  simp only [Data.comap_mem] at hm
  rw [hs', hd', hk'] at hm
  exact hm

/-- The registers written by the loop over the rows. -/
def loopRegs : List (Fin 24) := [ii, rowS, rowD, addr, tmp]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 24) : Prop :=
  ∀ q : Fin 24, 7 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- A register at or above the bank is none of the bank registers set by the loop. -/
theorem bank_ne {q : Fin 24} (hq : 7 ≤ q.val) : q ≠ cSrc ∧ q ≠ cDst ∧ q ≠ cLen := by
  refine ⟨?_, ?_, ?_⟩ <;> (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The invariant of the loop over the rows: the pointers of the rows before `i` are written. -/
def RowsInv (pA pB f m n : ℕ) (M : ℕ → ℕ) (x₀ : Data 24) (i : ℕ) (y : Data 24) : Prop :=
  Frozen x₀ y ∧ (∀ a < f, y.mem a = M a) ∧ y.mem f = m ∧ y.mem (f + 1) = n + 1 ∧
    ∀ i' < i, (∀ j' < n, y.mem (f + 2 + (i' * (n + 1) + j')) = M (pA + 2 + (i' * n + j'))) ∧
      y.mem (f + 2 + (i' * (n + 1) + n)) = M (pB + 1 + i')

/-- **One row of the augmented table.** -/
private theorem row_step {w : ℕ} {pA pB f m n : ℕ} {M : ℕ → ℕ} {x₀ : Data 24}
    (hx₀nc : x₀.regs nc = n) (hx₀nc1 : x₀.regs nc1 = n + 1) (hx₀src : x₀.regs src = pA + 2)
    (hx₀dst : x₀.regs dst = f + 2) (hx₀vb : x₀.regs vb = pB + 1) (hx₀one : x₀.regs one = 1)
    (hpA : pA + 2 + m * n ≤ f) (hpB : pB + m < f) (hfit : Fits w (f + 2 + m * (n + 1)))
    (y : Data 24) (hy : RowsInv pA pB f m n M x₀ (y.regs ii) y) (hi : y.regs ii < m) :
    ∃ z, ExecWithin w rowBody y z (7 * n + 16) ∧ RowsInv pA pB f m n M x₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hfz, hyM, hyf, hyf1, hdone⟩ := hy
  obtain ⟨iv, hiv⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hiv] at hi hdone ⊢
  have hync : y.regs nc = n := (hfz nc (by decide) (by decide)).trans hx₀nc
  have hync1 : y.regs nc1 = n + 1 := (hfz nc1 (by decide) (by decide)).trans hx₀nc1
  have hysrc : y.regs src = pA + 2 := (hfz src (by decide) (by decide)).trans hx₀src
  have hydst : y.regs dst = f + 2 := (hfz dst (by decide) (by decide)).trans hx₀dst
  have hyvb : y.regs vb = pB + 1 := (hfz vb (by decide) (by decide)).trans hx₀vb
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hrowA : iv * n + n ≤ m * n := by
    have := Nat.mul_le_mul_right n (show iv + 1 ≤ m by omega)
    rw [Nat.succ_mul] at this; exact this
  have hrowD : iv * (n + 1) + (n + 1) ≤ m * (n + 1) := by
    have := Nat.mul_le_mul_right (n + 1) (show iv + 1 ≤ m by omega)
    rw [Nat.succ_mul] at this; exact this
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf₁ : Fits w (iv * n) := hfit.of_le (by omega)
  have hf₂ : Fits w (pA + 2 + iv * n) := hfit.of_le (by omega)
  have hf₃ : Fits w (iv * (n + 1)) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 2 + iv * (n + 1)) := hfit.of_le (by omega)
  have hf₅ : Fits w (pB + 1 + iv) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 2 + iv * (n + 1) + n) := hfit.of_le (by omega)
  have hf₇ : Fits w (iv + 1) := hfit.of_le (by omega)
  unfold rowBody
  wram_exec [hiv, hync, hync1, hysrc, hydst]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (copy_exec (w := w) y₁ (s := pA + 2 + iv * n) (d := f + 2 + iv * (n + 1)) (k := n)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp [hync]) h1
    (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega)) with y₂ ⟨hm₂, hr₂⟩
  have g : ∀ q : Fin 24, 7 ≤ q.val → q ≠ tmp → q ≠ rowS → q ≠ rowD → y₂.regs q = y.regs q := by
    intro q hq b₁ b₂ b₃
    obtain ⟨c₁, c₂, c₃⟩ := bank_ne hq
    rw [hr₂ q hq]; subst hy₁; wram_simp
  have hy₂vb : y₂.regs vb = pB + 1 := by
    rw [g vb (by decide) (by decide) (by decide) (by decide)]; exact hyvb
  have hy₂ii : y₂.regs ii = iv := by
    rw [g ii (by decide) (by decide) (by decide) (by decide)]; exact hiv
  have hy₂nc : y₂.regs nc = n := by
    rw [g nc (by decide) (by decide) (by decide) (by decide)]; exact hync
  have hy₂one : y₂.regs one = 1 := by
    rw [g one (by decide) (by decide) (by decide) (by decide)]; exact hyone
  have hy₂rowD : y₂.regs rowD = f + 2 + iv * (n + 1) := by
    rw [hr₂ rowD (by decide)]; subst hy₁; wram_simp [hydst, hiv, hync1]
  have hrd : y₂.mem (pB + 1 + iv) = M (pB + 1 + iv) := by
    rw [hm₂, em₁, ArrayCopy.copyPrefix_outside (by omega), hyM _ (by omega)]
  wram_exec [hy₂vb, hy₂ii, hrd, hy₂rowD, hy₂nc, hy₂one]
  have hy₂mem : ∀ a, (a < f + 2 + iv * (n + 1) ∨ f + 2 + iv * (n + 1) + n ≤ a) →
      y₂.mem a = y.mem a := fun a ha => by
    rw [hm₂, em₁, ArrayCopy.copyPrefix_outside (by omega)]
  have hy₂get : ∀ j' < n, y₂.mem (f + 2 + iv * (n + 1) + j') = y.mem (pA + 2 + iv * n + j') :=
    fun j' hj' => by rw [hm₂, em₁, ArrayCopy.copyPrefix_read hj']
  refine ⟨⟨fun q hq hS => ?_, fun a ha => ?_, ?_, ?_, fun i' hi' => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hS'
    wram_simp
    rw [g q hq b₅ b₂ b₃]
    exact hfz q hq hS
  · wram_simp
    rw [hy₂mem a (by omega), hyM a ha]
  · wram_simp
    rw [hy₂mem f (by omega), hyf]
  · wram_simp
    rw [hy₂mem (f + 1) (by omega), hyf1]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | hlt
    · -- an earlier row: unchanged
      have hle : (i' + 1) * (n + 1) ≤ iv * (n + 1) := Nat.mul_le_mul_right _ hlt
      rw [Nat.succ_mul] at hle
      obtain ⟨d₁, d₂⟩ := hdone i' hlt
      refine ⟨fun j' hj' => ?_, ?_⟩
      · wram_simp
        rw [hy₂mem _ (by omega), d₁ j' hj']
      · wram_simp
        rw [hy₂mem _ (by omega), d₂]
    · -- row `i`
      subst hlt
      refine ⟨fun j' hj' => ?_, ?_⟩
      · wram_simp
        rw [show f + 2 + (i' * (n + 1) + j') = f + 2 + i' * (n + 1) + j' by omega,
          hy₂get j' hj', hyM _ (by omega), Nat.add_assoc]
      · wram_simp

/-- **The augmented table.** For a rational table `A` at `pa` and a vector holding `b i` for the
rows `i` of `A` at `pb`, below the frontier `f`, the program writes the rational table
`augmentRatTable A b` at `f`, sharing the rationals of `A` and `b`, leaves `f` in `res` and
advances the frontier to `f + 2 + m (n + 1) ≤ f + alloc m n`, within `time m n` instructions.
Memory below `f`, `pa` and `pb` are unchanged. -/
theorem exec {w : ℕ} (x : Data 24) {A : RatTable} {b : List ℚ} {f : ℕ}
    (hf : x.regs frontier = f) (hA : RatTableAt w x.mem (x.regs pa) A f)
    (hb : VecAt w x.mem (x.regs pb) (fun i : Fin A.numRows => b.getD i.val 0) f)
    (hfit : Fits w (f + alloc A.numRows A.numCols)) :
    ∃ y, ExecWithin w program x y (time A.numRows A.numCols) ∧
      y.regs res = f ∧ RatTableAt w y.mem f (augmentRatTable A b) (y.regs frontier) ∧
      y.regs frontier = f + 2 + A.numRows * (A.numCols + 1) ∧
      y.regs frontier ≤ f + alloc A.numRows A.numCols ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hA ⊢
  rw [hpB] at hb ⊢
  obtain ⟨m, hm⟩ : ∃ m, A.numRows = m := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, A.numCols = n := ⟨_, rfl⟩
  have hA' := hA
  obtain ⟨hWF, hsz, hrm, hcn, hent⟩ := hA'
  rw [hm, hn] at hsz
  rw [hm] at hrm
  rw [hn] at hcn
  have hbsz : pB + m < f := hm ▸ hb.1
  unfold alloc at hfit ⊢
  unfold time
  rw [hm, hn] at hfit ⊢
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hf₁ : Fits w (pA + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (n + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (pA + 2) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₆ : Fits w (pB + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (m * (n + 1)) := hfit.of_le (by omega)
  have hf₈ : Fits w (f + 2 + m * (n + 1)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpA, hpB, hf, hrm, hcn]
  refine WP.name fun x₀ hx₀ => ?_
  have e : x₀.regs nr = m ∧ x₀.regs nc = n ∧ x₀.regs nc1 = n + 1 ∧ x₀.regs src = pA + 2 ∧
      x₀.regs dst = f + 2 ∧ x₀.regs vb = pB + 1 ∧ x₀.regs one = 1 ∧ x₀.regs ii = 0 ∧
      x₀.regs res = f ∧ x₀.regs frontier = f + 2 + m * (n + 1) ∧ x₀.regs pa = pA ∧
      x₀.regs pb = pB := by
    subst hx₀; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hpA, hpB, hf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂⟩ := e
  have hI : RowsInv pA pB f m n x.mem x₀ (x₀.regs ii) x₀ := by
    rw [e₈]
    refine ⟨fun _ _ _ => rfl, fun a ha => ?_, ?_, ?_, fun i' hi' => absurd hi' (by omega)⟩
    · subst hx₀; wram_simp
    · subst hx₀; wram_simp
    · subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nr) (N := m)
    (T := 7 * n + 16) (body := rowBody) (fun i y => RowsInv pA pB f m n x.mem x₀ i y)
    (fun y hy => (hy.1 nr (by decide) (by decide)).trans e₁)
    (fun y hy hi => row_step e₂ e₃ e₄ e₅ e₆ e₇ hsz hbsz hf₈ y hy hi) (by rw [e₈]; omega) hI
  rw [e₈, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hfz, hyM, hyf, hyf1, hdone⟩ := hyI
  have k : y.regs res = f ∧ y.regs frontier = f + 2 + m * (n + 1) ∧ y.regs pa = pA ∧
      y.regs pb = pB := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hfz _ (by decide) (by decide)]
    · exact e₉
    · exact e₁₀
    · exact e₁₁
    · exact e₁₂
  obtain ⟨k₁, k₂, k₃, k₄⟩ := k
  have ht : m * (7 * n + 16 + 2) = m * (7 * n + 18) := rfl
  refine ⟨by omega, k₁, ?_, k₂, by omega, hyM, k₃, k₄⟩
  rw [k₂]
  have hmB : (augmentRatTable A b).numRows = m := hm
  have hnB : (augmentRatTable A b).numCols = n + 1 := by
    show A.numCols + 1 = n + 1; rw [hn]
  refine ⟨augmentRatTable_wellFormed A b, by rw [hmB, hnB], by rw [hmB]; exact hyf,
    by rw [hnB]; exact hyf1, fun i hi j hj => ?_⟩
  rw [hmB] at hi
  rw [hnB] at hj ⊢
  obtain ⟨d₁, d₂⟩ := hdone i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
  · rw [d₁ j hj', augmentRatTable_entry_lt A b (hm ▸ hi) (hn ▸ hj')]
    have h := hent i (hm ▸ hi) j (hn ▸ hj')
    rw [hn] at h
    exact (h.mono_mem hyM).mono (by omega)
  · rw [hj', d₂]
    have h := hb.2.2 ⟨i, hm ▸ hi⟩
    rw [← hn, augmentRatTable_entry_last A b (hm ▸ hi)]
    exact (h.mono_mem hyM).mono (by omega)

/-- **The augmented table on renamed registers.** `AugmentW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 24 → Fin r) (hg : g.Injective) (x : Data r)
    {A : RatTable} {b : List ℚ} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hA : RatTableAt w x.mem (x.regs (g pa)) A f)
    (hb : VecAt w x.mem (x.regs (g pb)) (fun i : Fin A.numRows => b.getD i.val 0) f)
    (hfit : Fits w (f + alloc A.numRows A.numCols)) :
    ∃ y, ExecWithin w (program.rename g) x y (time A.numRows A.numCols) ∧
      y.regs (g res) = f ∧ RatTableAt w y.mem f (augmentRatTable A b) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 2 + A.numRows * (A.numCols + 1) ∧
      y.regs (g frontier) ≤ f + alloc A.numRows A.numCols ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hA hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end AugmentW

/-! ### Clearing denominators on the word RAM -/

section Sizes

/-- A number at most `2 ^ k` has `log₂` at most `k`. -/
theorem log_le_of_le_two_pow {N k : ℕ} (h : N ≤ 2 ^ k) : Nat.log 2 N ≤ k :=
  (Nat.log_mono_right h).trans (Nat.log_pow (by norm_num) k).le

/-- A number at most `2 ^ k` has at most `k + 1` digits. -/
theorem digitLen_le_of_le_two_pow {w : ℕ} (hw : 2 ≤ w) {N k : ℕ} (h : N ≤ 2 ^ k) :
    digitLen w N ≤ k + 1 :=
  (digitLen_le_log hw N).trans (Nat.succ_le_succ (log_le_of_le_two_pow h))

end Sizes

namespace ClearDenomsW

/-- The first factor of `NatMul` (bank register `NatMul.pa`). -/
abbrev mulPa : Fin 58 := 0
/-- The second factor of `NatMul` (bank register `NatMul.pb`). -/
abbrev mulPb : Fin 58 := 1
/-- The radix of `NatMul` (bank register `NatMul.beta`). -/
abbrev mulBeta : Fin 58 := 2
/-- The frontier of `NatMul` (bank register `NatMul.frontier`). -/
abbrev mulFrontier : Fin 58 := 3
/-- The product of `NatMul` (bank register `NatMul.res`). -/
abbrev mulRes : Fin 58 := 4
/-- The operand of `IntOfNat` (bank register `IntOfNat.pa`). -/
abbrev ionPa : Fin 58 := 11
/-- The radix of `IntOfNat` (bank register `IntOfNat.beta`). -/
abbrev ionBeta : Fin 58 := 12
/-- The frontier of `IntOfNat` (bank register `IntOfNat.frontier`). -/
abbrev ionFrontier : Fin 58 := 13
/-- The result of `IntOfNat` (bank register `IntOfNat.res`). -/
abbrev ionRes : Fin 58 := 14
/-- The dividend of `NatDivMod` (bank register `NatDivMod.pa`). -/
abbrev dmPa : Fin 58 := 16
/-- The divisor of `NatDivMod` (bank register `NatDivMod.pb`). -/
abbrev dmPb : Fin 58 := 17
/-- The radix of `NatDivMod` (bank register `NatDivMod.beta`). -/
abbrev dmBeta : Fin 58 := 18
/-- The half width of `NatDivMod` (bank register `NatDivMod.half`). -/
abbrev dmHalf : Fin 58 := 19
/-- The frontier of `NatDivMod` (bank register `NatDivMod.frontier`). -/
abbrev dmFrontier : Fin 58 := 20
/-- The quotient of `NatDivMod` (bank register `NatDivMod.resq`). -/
abbrev dmResq : Fin 58 := 21
/-- The remainder of `NatDivMod` (bank register `NatDivMod.resr`). -/
abbrev dmResr : Fin 58 := 22
/-- The first factor of `IntMul` (bank register `IntMul.pa`). -/
abbrev imPa : Fin 58 := 25
/-- The second factor of `IntMul` (bank register `IntMul.pb`). -/
abbrev imPb : Fin 58 := 26
/-- The radix of `IntMul` (bank register `IntMul.beta`). -/
abbrev imBeta : Fin 58 := 27
/-- The frontier of `IntMul` (bank register `IntMul.frontier`). -/
abbrev imFrontier : Fin 58 := 28
/-- The product of `IntMul` (bank register `IntMul.res`). -/
abbrev imRes : Fin 58 := 29
/-- The address of the rational table `M` (preserved). -/
abbrev pm : Fin 58 := 36
/-- The radix (preserved). -/
abbrev beta : Fin 58 := 37
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 58 := 38
/-- The frontier. -/
abbrev frontier : Fin 58 := 39
/-- The result: the address of the integer table, the initial frontier. -/
abbrev res : Fin 58 := 40
/-- Constant one. -/
abbrev one : Fin 58 := 41
/-- Constant two. -/
abbrev two : Fin 58 := 42
/-- The number of rows `m`. -/
abbrev nr : Fin 58 := 43
/-- The number of columns `n`. -/
abbrev nc : Fin 58 := 44
/-- The address `pm + 2` of the entry pointers of `M`. -/
abbrev src : Fin 58 := 45
/-- The address `res + 2` of the entry pointers of the integer table. -/
abbrev dst : Fin 58 := 46
/-- The row index `i`. -/
abbrev ii : Fin 58 := 47
/-- The column index `j`. -/
abbrev jj : Fin 58 := 48
/-- The address `src + i n` of the pointers of row `i` of `M`. -/
abbrev rowS : Fin 58 := 49
/-- The address `dst + i n` of the pointers of row `i` of the integer table. -/
abbrev rowD : Fin 58 := 50
/-- The address of the block of the product of denominators. -/
abbrev acc : Fin 58 := 51
/-- Address scratch. -/
abbrev addr : Fin 58 := 52
/-- Scratch. -/
abbrev tmp : Fin 58 := 53
/-- The address of the rational `M.entry i j`. -/
abbrev qp : Fin 58 := 54
/-- The address of its numerator. -/
abbrev nump : Fin 58 := 55
/-- The address of its denominator. -/
abbrev denp : Fin 58 := 56
/-- The address of the integer `d / den`. -/
abbrev ip : Fin 58 := 57

/-- The header of the integer table at the frontier, and the frontier past its pointers. -/
def header : Code .standard 58 := ram[
  one ← #1; two ← #2; nr ← *pm; addr ← pm + one; nc ← *addr;
  res ← frontier; *res ← nr; addr ← res + one; *addr ← nc;
  src ← pm + two; dst ← res + two; tmp ← nr * nc; frontier ← dst + tmp ]

/-- One step of the product of the denominators of row `i`: `acc ← acc · den (M i j)`
(`NatMul`). -/
def prodBody : Code .standard 58 := ram[
  addr ← rowS + jj; qp ← *addr; addr ← qp + one; denp ← *addr;
  mulPa ← acc; mulPb ← denp; mulBeta ← beta; mulFrontier ← frontier;
  ⟪NatMul.program.rename (natBank (by norm_num))⟫;
  acc ← mulRes; frontier ← mulFrontier; jj ← jj + one ]

/-- The loop of the product. -/
def prodLoop : Code .standard 58 := .loop (.lt jj nc) prodBody

/-- Entry `(i, j)`: `num (M i j) · (d / den (M i j))` for the product `d` of the denominators of
row `i` (`NatDivMod`, exact; `IntOfNat`; `IntMul`), and its pointer. -/
def entryBody : Code .standard 58 := ram[
  addr ← rowS + jj; qp ← *addr; nump ← *qp; addr ← qp + one; denp ← *addr;
  dmPa ← acc; dmPb ← denp; dmBeta ← beta; dmHalf ← half; dmFrontier ← frontier;
  ⟪NatDivMod.program.rename (natBank (by norm_num))⟫;
  tmp ← dmResq; frontier ← dmFrontier;
  ionPa ← tmp; ionBeta ← beta; ionFrontier ← frontier;
  ⟪IntOfNat.program.rename (natBank (by norm_num))⟫;
  ip ← ionRes; frontier ← ionFrontier;
  imPa ← nump; imPb ← ip; imBeta ← beta; imFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  tmp ← imRes; frontier ← imFrontier;
  addr ← rowD + jj; *addr ← tmp; jj ← jj + one ]

/-- The loop over the entries of row `i`. -/
def entryLoop : Code .standard 58 := .loop (.lt jj nc) entryBody

/-- Row `i`: the block `1` at the frontier, the product of the denominators, and the entries. -/
def rowBody : Code .standard 58 := ram[
  tmp ← ii * nc; rowS ← src + tmp; rowD ← dst + tmp;
  acc ← frontier; *acc ← one; addr ← acc + one; *addr ← one; frontier ← addr + one;
  jj ← #0; ⟪prodLoop⟫;
  jj ← #0; ⟪entryLoop⟫;
  ii ← ii + one ]

/-- The loop over the rows. -/
def rowsLoop : Code .standard 58 := .loop (.lt ii nr) rowBody

/-- **Clearing the denominators** of a rational table (`clearDenoms`): the header and the pointer
array of the integer table at the frontier, then the rows. -/
def program : Code .standard 58 := ram[ ⟪header⟫; ii ← #0; ⟪rowsLoop⟫ ]

/-! #### Costs -/

/-- The size parameter `(n + 1) b + 1`, which bounds the bit lengths and the digit counts of all
numbers of the computation for an `m × n` table with numerators and denominators at most
`2 ^ b`. -/
def size (n b : ℕ) : ℕ := (n + 1) * b + 1

/-- The instruction bound of one step of the product. -/
def prodTime (L : ℕ) : ℕ := 40 * (L + 1) ^ 2

/-- The instruction bound of one entry. -/
def entryTime (L : ℕ) : ℕ := 160 * (L + 1) ^ 2

/-- The cells allocated by one step of the product. -/
def prodAlloc (L : ℕ) : ℕ := 2 * L + 1

/-- The cells allocated by one entry. -/
def entryAlloc (L : ℕ) : ℕ := 3 * (L + 2) ^ 2

/-- The cells allocated by one row of `n` entries. -/
def rowAlloc (n L : ℕ) : ℕ := n * (prodAlloc L + entryAlloc L) + 2

/-- The instruction bound, for an `m × n` table with numerators and denominators at most
`2 ^ b`. -/
def time (m n b : ℕ) : ℕ := m * (n * (prodTime (size n b) + entryTime (size n b) + 4) + 17) + 16

/-- The cells allocated at the frontier: the header, the pointers, and the rows. -/
def alloc (m n b : ℕ) : ℕ := m * n + 2 + m * rowAlloc n (size n b)

/-- One step of the product fits `prodTime`. -/
theorem prodTime_le {L la lb : ℕ} (ha : la ≤ L) (hb : lb ≤ L) :
    NatMul.time la lb + 11 ≤ prodTime L := by
  unfold NatMul.time prodTime
  have := Nat.mul_le_mul ha hb
  nlinarith

/-- One entry fits `entryTime`. -/
theorem entryTime_le {L nb la lb lq lq' ln : ℕ} (hnb : nb ≤ L) (ha : la ≤ L) (hb : lb ≤ L)
    (hq : lq ≤ L) (hq' : lq' ≤ L) (hn : ln ≤ L) :
    NatDivMod.time nb la lb + IntOfNat.time lq + IntMul.time ln lq' + 26 ≤ entryTime L := by
  unfold NatDivMod.time IntOfNat.time IntMul.time entryTime
  have h₁ := Nat.mul_le_mul hnb (show 70 * (la + lb) + 160 ≤ 70 * (L + L) + 160 by omega)
  have h₂ := Nat.mul_le_mul hn hq'
  nlinarith

/-- One step of the product fits `prodAlloc`. -/
theorem prodAlloc_le {L la lb : ℕ} (ha : la ≤ L) (hb : lb ≤ L) :
    NatMul.alloc la lb ≤ prodAlloc L := by
  unfold NatMul.alloc prodAlloc
  omega

/-- One entry fits `entryAlloc`. -/
theorem entryAlloc_le {L nb la lb lq lq' ln : ℕ} (hnb : nb ≤ L) (ha : la ≤ L) (hb : lb ≤ L)
    (hq : lq ≤ L) (hq' : lq' ≤ L) (hn : ln ≤ L) :
    NatDivMod.alloc nb la lb + IntOfNat.alloc lq + IntMul.alloc ln lq' ≤ entryAlloc L := by
  unfold NatDivMod.alloc IntOfNat.alloc IntMul.alloc entryAlloc
  have h₁ := Nat.mul_le_mul hnb (show la + 2 * lb + 6 ≤ L + 2 * L + 6 by omega)
  nlinarith

/-- The sizes of the numbers of row `i`. -/
theorem sizes {w : ℕ} (hw : 2 ≤ w) {M : RatTable} {i b : ℕ}
    (hb : ∀ j < M.numCols, (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b) :
    (∀ j ≤ M.numCols, digitLen w (denProd M i j) ≤ size M.numCols b ∧
      Nat.log 2 (denProd M i j) + 1 ≤ size M.numCols b) ∧
    (∀ j < M.numCols, digitLen w (M.entry i j).den ≤ size M.numCols b ∧
      digitLen w (M.entry i j).num.natAbs ≤ size M.numCols b) := by
  have hs : size M.numCols b = M.numCols * b + b + 1 := by unfold size; rw [Nat.succ_mul]
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have hd := denProd_le M (fun j hj => (hb j hj).2) hj
    have hjb : j * b ≤ M.numCols * b := Nat.mul_le_mul_right b hj
    have h₁ := digitLen_le_of_le_two_pow hw hd
    have h₂ := log_le_of_le_two_pow hd
    omega
  · have h₁ := digitLen_le_of_le_two_pow hw (hb j hj).2
    have h₂ := digitLen_le_of_le_two_pow hw (hb j hj).1
    omega

/-! #### Invariants -/

/-- The registers written by the loops. -/
def loopRegs : List (Fin 58) := [ii, jj, rowS, rowD, acc, addr, tmp, qp, nump, denp, ip, frontier]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 58) : Prop :=
  ∀ q : Fin 58, 36 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 58} (hq : 36 ≤ q.val) :
    q ≠ mulPa ∧ q ≠ mulPb ∧ q ≠ mulBeta ∧ q ≠ mulFrontier ∧ q ≠ ionPa ∧ q ≠ ionBeta ∧
      q ≠ ionFrontier ∧ q ≠ dmPa ∧ q ≠ dmPb ∧ q ≠ dmBeta ∧ q ≠ dmHalf ∧ q ≠ dmFrontier ∧
      q ≠ imPa ∧ q ≠ imPb ∧ q ≠ imBeta ∧ q ≠ imFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The invariant of the product loop of row `i`, from the data `x₀` at the start of the loop
over the rows: `acc` holds the product of the denominators of the first `j` entries of row `i`,
at or above `Fr`, and the frontier has advanced by at most `2 + j E` cells from `Fr`. -/
def ProdInv (w : ℕ) (M : RatTable) (pM f i Fr E : ℕ) (Mr : ℕ → ℕ) (x₀ : Data 58) (j : ℕ)
    (y : Data 58) : Prop :=
  Frozen x₀ y ∧ y.regs ii = i ∧ y.regs rowS = pM + 2 + i * M.numCols ∧
    y.regs rowD = f + 2 + i * M.numCols ∧ Fr ≤ y.regs acc ∧
    NatAt w y.mem (y.regs acc) (denProd M i j) (y.regs frontier) ∧
    y.regs frontier ≤ Fr + 2 + j * E ∧ (∀ a < Fr, y.mem a = Mr a)

/-- **One step of the product.** -/
private theorem prod_step {w : ℕ} (hw : 2 ≤ w) {M : RatTable} {pM f i Fr b : ℕ} {Mr : ℕ → ℕ}
    {x₀ : Data 58} (hM : RatTableAt w Mr pM M f) (hfFr : f ≤ Fr) (hi : i < M.numRows)
    (hb : ∀ j < M.numCols, (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b)
    (hx₀nc : x₀.regs nc = M.numCols) (hx₀beta : x₀.regs beta = radix w)
    (hx₀one : x₀.regs one = 1)
    (hfit : Fits w (Fr + 2 + M.numCols * prodAlloc (size M.numCols b)))
    (y : Data 58) (hy : ProdInv w M pM f i Fr (prodAlloc (size M.numCols b)) Mr x₀ (y.regs jj) y)
    (hj : y.regs jj < M.numCols) :
    ∃ z, ExecWithin w prodBody y z (prodTime (size M.numCols b)) ∧
      ProdInv w M pM f i Fr (prodAlloc (size M.numCols b)) Mr x₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hyi, hyrowS, hyrowD, hyacc, hyA, hyF, hyM⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjv] at hj hyA hyF ⊢
  obtain ⟨L, hL⟩ : ∃ L, size M.numCols b = L := ⟨_, rfl⟩
  rw [hL] at hfit hyF ⊢
  obtain ⟨hsz₁, hsz₂⟩ := sizes hw hb
  rw [hL] at hsz₁ hsz₂
  have hync : y.regs nc = M.numCols := (hfz nc (by decide) (by decide)).trans hx₀nc
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨Ac, hAc⟩ : ∃ a, y.regs acc = a := ⟨_, rfl⟩
  rw [hFy] at hyA hyF
  rw [hAc] at hyA hyacc
  have hAcF : Ac < Fy := hyA.lt
  obtain ⟨-, hMsz, -, -, hMent⟩ := hM
  have hent := hMent i hi jv hj
  obtain ⟨Q, hQ⟩ : ∃ Q, Mr (pM + 2 + (i * M.numCols + jv)) = Q := ⟨_, rfl⟩
  rw [hQ] at hent
  obtain ⟨hQf, -, hden⟩ := hent
  obtain ⟨D, hD⟩ : ∃ v, Mr (Q + 1) = v := ⟨_, rfl⟩
  rw [hD] at hden
  have hidx := idx_lt hi hj
  have hrd₁ : y.mem (pM + 2 + i * M.numCols + jv) = Q := by
    rw [hyM _ (by omega), Nat.add_assoc, hQ]
  have hrd₂ : y.mem (Q + 1) = D := by rw [hyM _ (by omega), hD]
  have hdenY : NatAt w y.mem D (M.entry i jv).den f :=
    hden.mono_mem fun a ha => hyM a (by omega)
  have hdE := hdenY.2
  have hlA := (hsz₁ jv hj.le).1
  have hlB := (hsz₂ jv hj).1
  have hE := prodAlloc_le (L := L) hlA hlB
  have hstep : (jv + 1) * prodAlloc L = jv * prodAlloc L + prodAlloc L := Nat.succ_mul _ _
  have hle : (jv + 1) * prodAlloc L ≤ M.numCols * prodAlloc L := Nat.mul_le_mul_right _ hj
  have hf₁ : Fits w (pM + 2 + i * M.numCols + jv) := hfit.of_le (by omega)
  have hf₂ : Fits w (Q + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (jv + 1) := hfit.of_le (by omega)
  unfold prodBody
  wram_exec [hyrowS, hjv, hrd₁, hrd₂, hAc, hybeta, hFy, hyone]
  refine WP.name fun y₁ hy₁ => ?_
  have em : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (NatMul.exec hw (y₁.comap (natBank (k := 25) (n := 58) (by norm_num)))
    (A := denProd M i jv) (B := (M.entry i jv).den) (f := Fy)
    (by show y₁.regs mulBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs mulFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show Holds w y₁.mem (y₁.regs mulPa) _; rw [em]; subst hy₁; wram_simp [hAc]; exact hyA.1)
    (by show blockEnd w (y₁.regs mulPa) _ ≤ Fy; subst hy₁; wram_simp [hAc]; exact hyA.2)
    (by show Holds w y₁.mem (y₁.regs mulPb) _; rw [em]; subst hy₁; wram_simp; exact hdenY.1)
    (by show blockEnd w (y₁.regs mulPb) _ ≤ Fy; subst hy₁; wram_simp; omega)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hH₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs mulRes = Fy := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs mulFrontier = F := ⟨_, rfl⟩
  have hlo₂' : blockEnd w Fy (denProd M i jv * (M.entry i jv).den) ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ Fy + NatMul.alloc (digitLen w (denProd M i jv))
      (digitLen w (M.entry i jv).den) := hF₂ ▸ hhi₂
  have g : ∀ q : Fin 58, 36 ≤ q.val → q ≠ addr → q ≠ qp → q ≠ denp → y₂.regs q = y.regs q := by
    intro q hq b₁ b₂ b₃
    obtain ⟨c₁, c₂, c₃, c₄, -⟩ := bank_ne hq
    rw [hout₂ q (natBank_ne _ (by omega))]; subst hy₁; wram_simp
  have k₁ : y₂.regs jj = jv := by rw [g jj (by decide) (by decide) (by decide) (by decide), hjv]
  have k₂ : y₂.regs one = 1 := by
    rw [g one (by decide) (by decide) (by decide) (by decide), hyone]
  wram_exec [hr₂, hF₂, k₁, k₂]
  refine ⟨?_, ⟨fun q hq hS => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩, by wram_simp⟩
  · have := prodTime_le (L := L) hlA hlB
    omega
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂⟩ := hS'
    wram_simp
    rw [g q hq b₆ b₈ b₁₀]
    exact hfz q hq hS
  · wram_simp
    rw [g ii (by decide) (by decide) (by decide) (by decide), hyi]
  · wram_simp
    rw [g rowS (by decide) (by decide) (by decide) (by decide), hyrowS]
  · wram_simp
    rw [g rowD (by decide) (by decide) (by decide) (by decide), hyrowD]
  · wram_simp
    omega
  · wram_simp
    rw [denProd_succ]
    exact ⟨hH₂, hlo₂'⟩
  · wram_simp
    omega
  · wram_simp
    rw [hmem₂ a (by omega), em, hyM a ha]

/-- Entry `(i', j')` of the integer table is done in the memory `mem` below `F`: its pointer cell
holds the address, at or above `F₀`, of the integer `(clearDenoms M).entry i' j'`. -/
def CellDone (w : ℕ) (M : RatTable) (f F₀ : ℕ) (mem : ℕ → ℕ) (F i' j' : ℕ) : Prop :=
  F₀ ≤ mem (f + 2 + (i' * M.numCols + j')) ∧
    IntAt w mem (mem (f + 2 + (i' * M.numCols + j'))) ((clearDenoms M).entry i' j') F

/-- A done entry stays done when memory below the bound is unchanged and the bound grows. -/
theorem CellDone.of_mem {w : ℕ} {M : RatTable} {f F₀ : ℕ} {mem mem' : ℕ → ℕ} {F F' i' j' : ℕ}
    (h : CellDone w M f F₀ mem F i' j') (hcell : f + 2 + (i' * M.numCols + j') < F₀)
    (hF : F ≤ F') (hm : ∀ a < F, mem' a = mem a) : CellDone w M f F₀ mem' F' i' j' := by
  obtain ⟨h₁, h₂⟩ := h
  have hlt := h₂.lt
  have hc : mem' (f + 2 + (i' * M.numCols + j')) = mem (f + 2 + (i' * M.numCols + j')) :=
    hm _ (by omega)
  refine ⟨hc ▸ h₁, ?_⟩
  rw [hc]
  exact (h₂.mono_mem hm).mono hF

/-- A done entry stays done after a write below `F₀` to another cell. -/
theorem CellDone.of_write {w : ℕ} {M : RatTable} {f F₀ : ℕ} {mem : ℕ → ℕ} {F i' j' a v : ℕ}
    (h : CellDone w M f F₀ mem F i' j') (ha : a ≠ f + 2 + (i' * M.numCols + j'))
    (haF : a < F₀) : CellDone w M f F₀ (Function.update mem a v) F i' j' := by
  have hc : Function.update mem a v (f + 2 + (i' * M.numCols + j')) =
      mem (f + 2 + (i' * M.numCols + j')) := Function.update_of_ne ha.symm _ _
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨hc ▸ h₁, ?_⟩
  rw [hc]
  exact h₂.update_of_lt (by omega)

/-- The invariant of the loop over the entries of row `i`, from the data `x₀` at the start of the
loop over the rows: the entries before `(i, j)` are done, `acc` holds the product `d` of the
denominators of row `i` at `A₀ ≥ F₀`, below `Fp`, and the frontier has advanced by at most `E`
cells per entry from `Fp`. -/
def EntryInv (w : ℕ) (M : RatTable) (pM f F₀ i A₀ Fp E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 58)
    (j : ℕ) (y : Data 58) : Prop :=
  Frozen x₀ y ∧ y.regs ii = i ∧ y.regs rowS = pM + 2 + i * M.numCols ∧
    y.regs rowD = f + 2 + i * M.numCols ∧ y.regs acc = A₀ ∧
    Fp ≤ y.regs frontier ∧ y.regs frontier ≤ Fp + j * E ∧
    NatAt w y.mem A₀ (denProd M i M.numCols) Fp ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = M.numRows ∧ y.mem (f + 1) = M.numCols ∧
    ∀ i' j', j' < M.numCols → (i' < i ∨ i' = i ∧ j' < j) →
      CellDone w M f F₀ y.mem (y.regs frontier) i' j'

/-- **One entry.** -/
private theorem entry_step {w : ℕ} (hw : 2 ≤ w) {M : RatTable} {pM f F₀ i A₀ Fp b : ℕ}
    {M₀ : ℕ → ℕ} {x₀ : Data 58} (hM : RatTableAt w M₀ pM M f)
    (hF₀ : F₀ = f + 2 + M.numRows * M.numCols) (hA₀ : F₀ ≤ A₀) (hi : i < M.numRows)
    (hb : ∀ j < M.numCols, (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b)
    (hx₀nc : x₀.regs nc = M.numCols) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2) (hx₀one : x₀.regs one = 1)
    (hfit : Fits w (Fp + M.numCols * entryAlloc (size M.numCols b)))
    (y : Data 58)
    (hy : EntryInv w M pM f F₀ i A₀ Fp (entryAlloc (size M.numCols b)) M₀ x₀ (y.regs jj) y)
    (hj : y.regs jj < M.numCols) :
    ∃ z, ExecWithin w entryBody y z (entryTime (size M.numCols b)) ∧
      EntryInv w M pM f F₀ i A₀ Fp (entryAlloc (size M.numCols b)) M₀ x₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hyi, hyrowS, hyrowD, hyacc, hFpy, hyF, hyA, hyM, hyf, hyf1, hdone⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjv] at hj hyF hdone ⊢
  obtain ⟨L, hL⟩ : ∃ L, size M.numCols b = L := ⟨_, rfl⟩
  rw [hL] at hfit hyF ⊢
  obtain ⟨hsz₁, hsz₂⟩ := sizes hw hb
  rw [hL] at hsz₁ hsz₂
  have hync : y.regs nc = M.numCols := (hfz nc (by decide) (by decide)).trans hx₀nc
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hFpy hyF hdone
  have hA₀Fp : A₀ < Fp := hyA.lt
  obtain ⟨-, hMsz, -, -, hMent⟩ := hM
  have hent := hMent i hi jv hj
  obtain ⟨Q, hQ⟩ : ∃ Q, M₀ (pM + 2 + (i * M.numCols + jv)) = Q := ⟨_, rfl⟩
  rw [hQ] at hent
  obtain ⟨hQf, hnum, hden⟩ := hent
  obtain ⟨Nm, hNm⟩ : ∃ v, M₀ Q = v := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ v, M₀ (Q + 1) = v := ⟨_, rfl⟩
  rw [hNm] at hnum
  rw [hD] at hden
  have hidx := idx_lt hi hj
  have hfF₀ : f + 2 + (i * M.numCols + jv) < F₀ := by omega
  have hrd₁ : y.mem (pM + 2 + i * M.numCols + jv) = Q := by
    rw [hyM _ (by omega), Nat.add_assoc, hQ]
  have hrd₂ : y.mem Q = Nm := by rw [hyM _ (by omega), hNm]
  have hrd₃ : y.mem (Q + 1) = D := by rw [hyM _ (by omega), hD]
  have hnumY : IntAt w y.mem Nm (M.entry i jv).num f := hnum.mono_mem fun a ha => hyM a ha
  have hdenY : NatAt w y.mem D (M.entry i jv).den f := hden.mono_mem fun a ha => hyM a ha
  have hdE := hdenY.2
  -- sizes
  have hlA := (hsz₁ M.numCols le_rfl).1
  have hnA := (hsz₁ M.numCols le_rfl).2
  have hlB := (hsz₂ jv hj).1
  have hlN := (hsz₂ jv hj).2
  have hlQ : digitLen w (denProd M i M.numCols / (M.entry i jv).den) ≤ L :=
    (digitLen_mono (Nat.div_le_self _ _)).trans hlA
  have hlQ' : digitLen w ((denProd M i M.numCols / (M.entry i jv).den : ℕ) : ℤ).natAbs ≤ L := by
    rw [Int.natAbs_natCast]; exact hlQ
  have hE := entryAlloc_le (L := L) hnA hlA hlB hlQ hlQ' hlN
  have htime := entryTime_le (L := L) hnA hlA hlB hlQ hlQ' hlN
  have hstep : (jv + 1) * entryAlloc L = jv * entryAlloc L + entryAlloc L := Nat.succ_mul _ _
  have hle : (jv + 1) * entryAlloc L ≤ M.numCols * entryAlloc L := Nat.mul_le_mul_right _ hj
  have hf₁ : Fits w (pM + 2 + i * M.numCols + jv) := hfit.of_le (by omega)
  have hf₂ : Fits w (Q + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 2 + i * M.numCols + jv) := hfit.of_le (by omega)
  have hf₄ : Fits w (jv + 1) := hfit.of_le (by omega)
  unfold entryBody
  wram_exec [hyrowS, hjv, hrd₁, hrd₂, hrd₃, hyone, hyacc, hybeta, hyhalf, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  -- `d / den` (`NatDivMod`)
  wram_call (NatDivMod.exec hw (y₁.comap (natBank (k := 27) (n := 58) (by norm_num)))
    (A := denProd M i M.numCols) (B := (M.entry i jv).den) (f := Fy)
    (by show y₁.regs dmBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs dmHalf = w / 2; subst hy₁; wram_simp [hyhalf])
    (by show y₁.regs dmFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show Holds w y₁.mem (y₁.regs dmPa) _; rw [em₁]; subst hy₁; wram_simp [hyacc]; exact hyA.1)
    (by show blockEnd w (y₁.regs dmPa) _ ≤ Fy; subst hy₁; wram_simp [hyacc]
        exact hyA.2.trans hFpy)
    (by show Holds w y₁.mem (y₁.regs dmPb) _; rw [em₁]; subst hy₁; wram_simp; exact hdenY.1)
    (by show blockEnd w (y₁.regs dmPb) _ ≤ Fy; subst hy₁; wram_simp; omega)
    (M.entry i jv).den_pos (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hr₂, -, hrq₂, hH₂, hqF₂, hhi₂, hmem₂, -, -, -, -⟩,
      hout₂⟩
  obtain ⟨R₂, hR₂⟩ : ∃ P, y₂.regs dmResr = P := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P, y₂.regs dmResq = P := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs dmFrontier = F := ⟨_, rfl⟩
  have hr₂' : Fy ≤ R₂ := hR₂ ▸ hr₂
  have hrq₂' : blockEnd w R₂ (denProd M i M.numCols % (M.entry i jv).den) ≤ P₂ :=
    hR₂ ▸ hP₂ ▸ hrq₂
  have hH₂' : Holds w y₂.mem P₂ (denProd M i M.numCols / (M.entry i jv).den) := hP₂ ▸ hH₂
  have hqF₂' : blockEnd w P₂ (denProd M i M.numCols / (M.entry i jv).den) ≤ F₂ :=
    hP₂ ▸ hF₂ ▸ hqF₂
  have hhi₂' : F₂ ≤ Fy + NatDivMod.alloc (Nat.log 2 (denProd M i M.numCols) + 1)
      (digitLen w (denProd M i M.numCols)) (digitLen w (M.entry i jv).den) := hF₂ ▸ hhi₂
  have hFyF₂ : Fy < F₂ := by unfold blockEnd at hrq₂' hqF₂'; omega
  have hm₂ : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have g₂ : ∀ q : Fin 58, 36 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂β : y₂.regs beta = radix w := by
    rw [g₂ beta (by decide)]; subst hy₁; wram_simp [hybeta]
  wram_exec [hP₂, hF₂, k₂β]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  -- the integer `d / den` (`IntOfNat`)
  wram_call (IntOfNat.exec hw (y₃.comap (natBank (k := 17) (n := 58) (by norm_num)))
    (A := denProd M i M.numCols / (M.entry i jv).den) (f := F₂)
    (by show y₃.regs ionBeta = radix w; subst hy₃; wram_simp [k₂β])
    (by show y₃.regs ionFrontier = F₂; subst hy₃; wram_simp [hF₂])
    (by show NatAt w y₃.mem (y₃.regs ionPa) _ F₂; rw [em₃]; subst hy₃; wram_simp [hP₂]
        exact ⟨hH₂', hqF₂'⟩)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hI₄, hhi₄, hmem₄, -, -⟩, hout₄⟩
  have hr₄ : y₄.regs ionRes = F₂ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs ionFrontier = F := ⟨_, rfl⟩
  have hI₄' : IntAt w y₄.mem F₂
      ((denProd M i M.numCols / (M.entry i jv).den : ℕ) : ℤ) F₄ := hF₄ ▸ hI₄
  have hhi₄' : F₄ ≤ F₂ + IntOfNat.alloc
      (digitLen w (denProd M i M.numCols / (M.entry i jv).den)) := hF₄ ▸ hhi₄
  have hF₂F₄ : F₂ < F₄ := hI₄'.lt
  have hm₄ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  have g₄ : ∀ q : Fin 58, 36 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (by omega))
  have k₄n : y₄.regs nump = Nm := by
    rw [g₄ nump (by decide)]; subst hy₃; wram_simp; rw [g₂ nump (by decide)]; subst hy₁
    wram_simp
  have k₄β : y₄.regs beta = radix w := by
    rw [g₄ beta (by decide)]; subst hy₃; wram_simp [k₂β]
  wram_exec [hr₄, hF₄, k₄n, k₄β]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  -- the entry `num · (d / den)` (`IntMul`)
  wram_call (IntMul.exec hw (y₅.comap (natBank (k := 36) (n := 58) (by norm_num)))
    (z₁ := (M.entry i jv).num)
    (z₂ := ((denProd M i M.numCols / (M.entry i jv).den : ℕ) : ℤ)) (f := F₄)
    (by show y₅.regs imBeta = radix w; subst hy₅; wram_simp [k₄β])
    (by show y₅.regs imFrontier = F₄; subst hy₅; wram_simp [hF₄])
    (by show IntAt w y₅.mem (y₅.regs imPa) _ F₄; rw [em₅]; subst hy₅; wram_simp [k₄n]
        exact (hnumY.mono_mem fun a ha => by rw [hm₄ a (by omega), hm₂ a (by omega)]).mono
          (by omega))
    (by show IntAt w y₅.mem (y₅.regs imPb) _ F₄; rw [em₅]; subst hy₅; wram_simp [hr₄]
        exact hI₄')
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hres₆, hI₆, hhi₆, hmem₆, -, -, -⟩, hout₆⟩
  have hr₆ : y₆.regs imRes = F₄ := hres₆
  obtain ⟨F₆, hF₆⟩ : ∃ F, y₆.regs imFrontier = F := ⟨_, rfl⟩
  have hI₆' : IntAt w y₆.mem F₄ ((M.entry i jv).num *
      ((denProd M i M.numCols / (M.entry i jv).den : ℕ) : ℤ)) F₆ := hF₆ ▸ hI₆
  have hhi₆' : F₆ ≤ F₄ + IntMul.alloc (digitLen w (M.entry i jv).num.natAbs)
      (digitLen w ((denProd M i M.numCols / (M.entry i jv).den : ℕ) : ℤ).natAbs) := hF₆ ▸ hhi₆
  have hF₄F₆ : F₄ < F₆ := hI₆'.lt
  have hm₆ : ∀ a < F₄, y₆.mem a = y₄.mem a := fun a ha => by rw [hmem₆ a ha, em₅]
  have g₆ : ∀ q : Fin 58, 36 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq =>
    hout₆ q (natBank_ne _ (by omega))
  -- the registers kept through the calls
  have hkeep : ∀ q : Fin 58, 36 ≤ q.val → q ≠ addr → q ≠ qp → q ≠ nump → q ≠ denp →
      q ≠ tmp → q ≠ frontier → q ≠ ip → y₆.regs q = y.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆⟩ := bank_ne hq
    rw [g₆ q hq]; subst hy₅; wram_simp; rw [g₄ q hq]; subst hy₃; wram_simp; rw [g₂ q hq]
    subst hy₁; wram_simp
  have k₆rowD : y₆.regs rowD = f + 2 + i * M.numCols := by
    rw [hkeep rowD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hyrowD]
  have k₆jj : y₆.regs jj = jv := by
    rw [hkeep jj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hjv]
  have k₆one : y₆.regs one = 1 := by
    rw [hkeep one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hyone]
  have hm₆y : ∀ a < Fy, y₆.mem a = y.mem a := fun a ha => by
    rw [hm₆ a (by omega), hm₄ a (by omega), hm₂ a ha]
  wram_exec [hr₆, hF₆, k₆rowD, k₆jj, k₆one]
  refine ⟨⟨fun q hq hS => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_,
    fun i' j' hj' hlex => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂⟩ := hS'
    wram_simp
    rw [hkeep q hq b₆ b₈ b₉ b₁₀ b₇ b₁₂ b₁₁]
    exact hfz q hq hS
  · wram_simp
    rw [hkeep ii (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hyi]
  · wram_simp
    rw [hkeep rowS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hyrowS]
  · wram_simp [k₆rowD]
  · wram_simp
    rw [hkeep acc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hyacc]
  · wram_simp
    omega
  · wram_simp
    omega
  · wram_simp
    exact (hyA.mono_mem fun a ha => hm₆y a (by omega)).update_of_lt (by omega)
  · wram_simp
    rw [hm₆y a (by omega), hyM a ha]
  · wram_simp
    rw [hm₆y f (by omega), hyf]
  · wram_simp
    rw [hm₆y (f + 1) (by omega), hyf1]
  · by_cases hcur : i' = i ∧ j' = jv
    · obtain ⟨rfl, rfl⟩ := hcur
      wram_simp
      have hc : f + 2 + (i' * M.numCols + j') = f + 2 + i' * M.numCols + j' := by omega
      unfold CellDone
      rw [hc, Function.update_self, clearDenoms_entry M hi hj]
      exact ⟨by omega, hI₆'.update_of_lt (by omega)⟩
    · have hlex' : i' < i ∨ i' = i ∧ j' < jv := by omega
      have hlt := idx_lt_idx hj' hlex'
      wram_simp
      exact ((hdone i' j' hj' hlex').of_mem (by omega) (by omega) hm₆y).of_write (by omega)
        (by omega)

/-- The invariant of the loop over the rows: the rows before `i` are done, and the frontier has
advanced by at most `R` cells per row from `F₀`. -/
def RowsInv (w : ℕ) (M : RatTable) (f F₀ R : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 58) (i : ℕ)
    (y : Data 58) : Prop :=
  Frozen x₀ y ∧ F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + i * R ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = M.numRows ∧ y.mem (f + 1) = M.numCols ∧
    ∀ i' < i, ∀ j' < M.numCols, CellDone w M f F₀ y.mem (y.regs frontier) i' j'

/-- The integer `1` has one digit. -/
theorem digitLen_one {w : ℕ} (hw : 2 ≤ w) : digitLen w 1 = 1 := by
  simp [digitLen, digitsOf_one hw]

/-- **One row of the integer table.** -/
private theorem row_step {w : ℕ} (hw : 2 ≤ w) {M : RatTable} {pM f F₀ b : ℕ} {M₀ : ℕ → ℕ}
    {x₀ : Data 58} (hM : RatTableAt w M₀ pM M f) (hF₀ : F₀ = f + 2 + M.numRows * M.numCols)
    (hb : ∀ i < M.numRows, ∀ j < M.numCols,
      (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b)
    (hx₀nc : x₀.regs nc = M.numCols) (hx₀src : x₀.regs src = pM + 2)
    (hx₀dst : x₀.regs dst = f + 2) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2) (hx₀one : x₀.regs one = 1)
    (hfit : Fits w (F₀ + M.numRows * rowAlloc M.numCols (size M.numCols b)))
    (y : Data 58)
    (hy : RowsInv w M f F₀ (rowAlloc M.numCols (size M.numCols b)) M₀ x₀ (y.regs ii) y)
    (hi : y.regs ii < M.numRows) :
    ∃ z, ExecWithin w rowBody y z
        (M.numCols * (prodTime (size M.numCols b) + entryTime (size M.numCols b) + 4) + 15) ∧
      RowsInv w M f F₀ (rowAlloc M.numCols (size M.numCols b)) M₀ x₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hfz, hF₀y, hyF, hyM, hyf, hyf1, hdone⟩ := hy
  obtain ⟨iv, hiv⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hiv] at hi hyF hdone ⊢
  have hync : y.regs nc = M.numCols := (hfz nc (by decide) (by decide)).trans hx₀nc
  have hysrc : y.regs src = pM + 2 := (hfz src (by decide) (by decide)).trans hx₀src
  have hydst : y.regs dst = f + 2 := (hfz dst (by decide) (by decide)).trans hx₀dst
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF hdone
  have hsz := hM.2.1
  have hR : rowAlloc M.numCols (size M.numCols b) = M.numCols * prodAlloc (size M.numCols b) +
      M.numCols * entryAlloc (size M.numCols b) + 2 := by
    unfold rowAlloc; rw [Nat.mul_add]
  have hrow : (iv + 1) * rowAlloc M.numCols (size M.numCols b) ≤
      M.numRows * rowAlloc M.numCols (size M.numCols b) := Nat.mul_le_mul_right _ hi
  have hstep : (iv + 1) * rowAlloc M.numCols (size M.numCols b) =
      iv * rowAlloc M.numCols (size M.numCols b) + rowAlloc M.numCols (size M.numCols b) :=
    Nat.succ_mul _ _
  have hmn : iv * M.numCols + M.numCols ≤ M.numRows * M.numCols := by
    have := Nat.mul_le_mul_right M.numCols hi
    rw [Nat.succ_mul] at this
    exact this
  have hmR : M.numRows ≤ M.numRows * rowAlloc M.numCols (size M.numCols b) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hf₁ : Fits w (iv * M.numCols) := hfit.of_le (by omega)
  have hf₂ : Fits w (pM + 2 + iv * M.numCols) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 2 + iv * M.numCols) := hfit.of_le (by omega)
  have hf₄ : Fits w (Fy + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (Fy + 1 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (iv + 1) := hfit.of_le (by omega)
  unfold rowBody
  wram_exec [hiv, hync, hysrc, hydst, hFy, hyone]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs jj = 0 := by subst hy₁; wram_simp
  have e₂ : y₁.regs acc = Fy := by subst hy₁; wram_simp
  have e₃ : y₁.regs frontier = Fy + 2 := by subst hy₁; wram_simp
  have e₄ : y₁.regs ii = iv := by subst hy₁; wram_simp [hiv]
  have e₅ : y₁.regs rowS = pM + 2 + iv * M.numCols := by subst hy₁; wram_simp
  have e₆ : y₁.regs rowD = f + 2 + iv * M.numCols := by subst hy₁; wram_simp
  have hfz₁ : Frozen x₀ y₁ := fun q hq hS => by
    have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂⟩ := hS'
    subst hy₁; wram_simp; exact hfz q hq hS
  have hm₁ : ∀ a < Fy, y₁.mem a = y.mem a := fun a ha => by subst hy₁; wram_simp
  have hA₁ : NatAt w y₁.mem Fy 1 (Fy + 2) := by
    refine ⟨⟨?_, fun k hk => ?_⟩, ?_⟩
    · subst hy₁; wram_simp; rw [digitLen_one hw]
    · rw [digitLen_one hw] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [digitsOf_one hw]
      subst hy₁; wram_simp; rfl
    · unfold blockEnd; rw [digitLen_one hw]
  have hfFy : f ≤ Fy := by omega
  have hMy : RatTableAt w y.mem pM M f := hM.mono_mem fun a ha => hyM a ha
  have hI₁ : ProdInv w M pM f iv Fy (prodAlloc (size M.numCols b)) y.mem x₀ (y₁.regs jj) y₁ := by
    rw [e₁]
    exact ⟨hfz₁, e₄, e₅, e₆, by rw [e₂], by rw [e₂, e₃, denProd_zero]; exact hA₁,
      by rw [e₃]; omega, hm₁⟩
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := jj) (limit := nc) (N := M.numCols)
    (T := prodTime (size M.numCols b)) (body := prodBody)
    (fun j y' => ProdInv w M pM f iv Fy (prodAlloc (size M.numCols b)) y.mem x₀ j y')
    (fun y' hy' => (hy'.1 nc (by decide) (by decide)).trans hx₀nc)
    (fun y' hy' hj => prod_step hw hMy hfFy hi (hb iv hi) hx₀nc hx₀beta hx₀one
      (hfit.of_le (by omega)) y' hy' hj)
    (by rw [e₁]; omega) hI₁
  rw [e₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hfz₂, hi₂, hrowS₂, hrowD₂, hacc₂, hA₂, hF₂, hm₂⟩ := hI₂
  obtain ⟨A₀, hA₀⟩ : ∃ a, y₂.regs acc = a := ⟨_, rfl⟩
  obtain ⟨Fp, hFp⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hA₀] at hacc₂ hA₂
  rw [hFp] at hA₂ hF₂
  have hA₀Fp : A₀ < Fp := hA₂.lt
  wram_exec
  refine WP.name fun y₃ hy₃ => ?_
  have hj₃ : y₃.regs jj = 0 := by subst hy₃; wram_simp
  have hFA₀ : F₀ ≤ A₀ := by omega
  have hI₃ : EntryInv w M pM f F₀ iv A₀ Fp (entryAlloc (size M.numCols b)) M₀ x₀
      (y₃.regs jj) y₃ := by
    rw [hj₃]
    refine ⟨fun q hq hS => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_,
      fun i' j' hj' hlex => ?_⟩
    · have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂⟩ := hS'
      subst hy₃; wram_simp; exact hfz₂ q hq hS
    · subst hy₃; wram_simp [hi₂]
    · subst hy₃; wram_simp [hrowS₂]
    · subst hy₃; wram_simp [hrowD₂]
    · subst hy₃; wram_simp [hA₀]
    · subst hy₃; wram_simp [hFp]; omega
    · subst hy₃; wram_simp [hFp]; omega
    · subst hy₃; wram_simp; exact hA₂
    · subst hy₃; wram_simp; rw [hm₂ a (by omega), hyM a ha]
    · subst hy₃; wram_simp; rw [hm₂ f (by omega), hyf]
    · subst hy₃; wram_simp; rw [hm₂ (f + 1) (by omega), hyf1]
    · have hi' : i' < iv := by omega
      have hidx := idx_lt (show i' < M.numRows by omega) hj'
      subst hy₃; wram_simp [hFp]
      exact (hdone i' hi' j' hj').of_mem (by omega) (by omega) hm₂
  obtain ⟨y₄, hy₄, hI₄, -⟩ := ExecWithin.loop_count (index := jj) (limit := nc) (N := M.numCols)
    (T := entryTime (size M.numCols b)) (body := entryBody)
    (fun j y' => EntryInv w M pM f F₀ iv A₀ Fp (entryAlloc (size M.numCols b)) M₀ x₀ j y')
    (fun y' hy' => (hy'.1 nc (by decide) (by decide)).trans hx₀nc)
    (fun y' hy' hj => entry_step hw hM hF₀ hFA₀ hi (hb iv hi) hx₀nc hx₀beta hx₀half hx₀one
      (hfit.of_le (by omega)) y' hy' hj)
    (by rw [hj₃]; omega) hI₃
  rw [hj₃, Nat.sub_zero] at hy₄
  refine WP.of_execWithin hy₄ ?_
  obtain ⟨hfz₄, hi₄, -, -, -, hFp₄, hF₄, -, hM₄, hf₄', hf1₄, hdone₄⟩ := hI₄
  have hy₄one : y₄.regs one = 1 := (hfz₄ one (by decide) (by decide)).trans hx₀one
  wram_exec [hi₄, hy₄one]
  have htime : M.numCols * (prodTime (size M.numCols b) + entryTime (size M.numCols b) + 4) =
      M.numCols * (prodTime (size M.numCols b) + 2) +
        M.numCols * (entryTime (size M.numCols b) + 2) := by ring
  refine ⟨by omega, ⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hM₄ a ha, by wram_simp; exact hf₄',
    by wram_simp; exact hf1₄, fun i' hi' j' hj' => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, -⟩ := hS'
    wram_simp; exact hfz₄ q hq hS
  · wram_simp
    exact hdone₄ i' j' hj' (by omega)

/-- **Clearing denominators.** For a rational table `M` at `pm` below the frontier `f`, with
numerators and denominators at most `2 ^ b` in absolute value, the radix in `beta` and `w / 2` in
`half`, the program writes the integer table `clearDenoms M` at `f` (`IntTableAt`), leaves `f` in
`res` and advances the frontier at most to `f + alloc m n b`, within `time m n b` instructions.
For every row it computes the product `d` of its denominators with `NatMul`, and every entry
`num · (d / den)` with `NatDivMod` (an exact division), `IntOfNat` and `IntMul`. Memory below `f`,
the radix, `half` and `pm` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 58) {M : RatTable} {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : RatTableAt w x.mem (x.regs pm) M f)
    (hb : ∀ i < M.numRows, ∀ j < M.numCols,
      (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc M.numRows M.numCols b)) :
    ∃ y, ExecWithin w program x y (time M.numRows M.numCols b) ∧
      y.regs res = f ∧ IntTableAt w y.mem f (clearDenoms M) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc M.numRows M.numCols b ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pm = x.regs pm := by
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  rw [hpM] at hM ⊢
  have hM' := hM
  obtain ⟨-, hsz, hrm, hcn, -⟩ := hM'
  unfold alloc at hfit ⊢
  unfold time
  have hR2 : 2 ≤ rowAlloc M.numCols (size M.numCols b) := by unfold rowAlloc; omega
  have hmR : M.numRows ≤ M.numRows * rowAlloc M.numCols (size M.numCols b) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hf₁ : Fits w (pM + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (pM + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₅ : Fits w (M.numRows * M.numCols) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 2 + M.numRows * M.numCols) := hfit.of_le (by omega)
  unfold program header
  wram_exec [hpM, hf, hrm, hcn]
  refine WP.name fun x₀ hx₀ => ?_
  have e : x₀.regs nc = M.numCols ∧ x₀.regs src = pM + 2 ∧ x₀.regs dst = f + 2 ∧
      x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧ x₀.regs one = 1 ∧ x₀.regs ii = 0 ∧
      x₀.regs frontier = f + 2 + M.numRows * M.numCols ∧ x₀.regs nr = M.numRows ∧
      x₀.regs res = f ∧ x₀.regs pm = pM := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hpM, hf, hbeta, hhalf]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁⟩ := e
  have hI : RowsInv w M f (f + 2 + M.numRows * M.numCols) (rowAlloc M.numCols (size M.numCols b))
      x.mem x₀ (x₀.regs ii) x₀ := by
    rw [e₇]
    refine ⟨fun _ _ _ => rfl, by rw [e₈], by rw [e₈]; omega, fun a ha => ?_, ?_, ?_,
      fun i' hi' => absurd hi' (by omega)⟩
    · subst hx₀; wram_simp
    · subst hx₀; wram_simp
    · subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nr) (N := M.numRows)
    (T := M.numCols * (prodTime (size M.numCols b) + entryTime (size M.numCols b) + 4) + 15)
    (body := rowBody)
    (fun i y => RowsInv w M f (f + 2 + M.numRows * M.numCols)
      (rowAlloc M.numCols (size M.numCols b)) x.mem x₀ i y)
    (fun y hy => (hy.1 nr (by decide) (by decide)).trans e₉)
    (fun y hy hi => row_step hw hM rfl hb e₁ e₂ e₃ e₄ e₅ e₆ (hfit.of_le (by omega)) y hy hi)
    (by rw [e₇]; omega) hI
  rw [e₇, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hfz, hF₀y, hyF, hyM, hyf, hyf1, hdone⟩ := hyI
  have k : y.regs res = f ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pm = pM := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hfz _ (by decide) (by decide)]
    · exact e₁₀
    · exact e₄
    · exact e₅
    · exact e₁₁
  obtain ⟨k₁, k₂, k₃, k₄⟩ := k
  have htime : M.numRows * (M.numCols * (prodTime (size M.numCols b) +
      entryTime (size M.numCols b) + 4) + 15 + 2) = M.numRows * (M.numCols *
      (prodTime (size M.numCols b) + entryTime (size M.numCols b) + 4) + 17) := rfl
  refine ⟨by omega, k₁, ⟨clearDenoms_wellFormed M, ?_, ?_, ?_, fun i hi j hj => ?_⟩, by omega,
    by omega, hyM, k₂, k₃, k₄⟩
  · show f + 2 + M.numRows * M.numCols ≤ _
    exact hF₀y
  · exact hyf
  · exact hyf1
  · exact (hdone i hi j hj).2

/-- **Clearing denominators on renamed registers.** `ClearDenomsW.exec` for the program run on
the registers chosen by an injective `g`; the registers outside the image of `g` are
unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 58 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {M : RatTable} {b f : ℕ} (hbeta : x.regs (g beta) = radix w)
    (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hM : RatTableAt w x.mem (x.regs (g pm)) M f)
    (hb : ∀ i < M.numRows, ∀ j < M.numCols,
      (M.entry i j).num.natAbs ≤ 2 ^ b ∧ (M.entry i j).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc M.numRows M.numCols b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time M.numRows M.numCols b) ∧
      y.regs (g res) = f ∧ IntTableAt w y.mem f (clearDenoms M) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc M.numRows M.numCols b ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pm) = x.regs (g pm) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hM hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end ClearDenomsW

/-! ### The solution of `ratSolve` -/

section Solution

/-- The test of `ratSolve` on row `r`: a pivot row, or a zero in the last column `n`. -/
def consPred (st : BareissState) (n r : ℕ) : Bool :=
  st.pivotRows.contains r || decide (st.table.entry r n = 0)

/-- The consistency test of `ratSolve` on the rows `0, …, m - 1`. -/
def solConsistent (st : BareissState) (m n : ℕ) : Bool := (List.range m).all (consPred st n)

/-- Entry `c` of the solution of `ratSolve`: `Δ⁻¹ e_pn` for the pivot pair `(p, c)`, and `0` for
a column without a pivot. -/
def solEntry (st : BareissState) (n c : ℕ) : ℚ :=
  match (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.2 == c) with
  | some (p, _) => Rat.divInt (st.table.entry p n) st.pivotDet
  | none => 0

/-- The solution vector of `ratSolve`. -/
def solVec (st : BareissState) (n : ℕ) : List ℚ := (List.range n).map (solEntry st n)

/-- **`ratSolve` in terms of the elimination state.** -/
theorem ratSolve_solution (sys : LinearSystemInput) :
    (ratSolve sys).solution =
      if solConsistent (bareissElimCols (clearDenoms (augmentRatTable sys.matrix sys.rhs))
          sys.matrix.numCols) sys.matrix.numRows sys.matrix.numCols then
        some (solVec (bareissElimCols (clearDenoms (augmentRatTable sys.matrix sys.rhs))
          sys.matrix.numCols) sys.matrix.numCols)
      else none := by
  unfold ratSolve solConsistent consPred solVec solEntry
  dsimp only
  split_ifs <;> rfl

/-- The first pair of `zip rs cs` with second component `c`, at the first index `a` with
`cs a = c`. -/
theorem find_zip_some {rs cs : List ℕ} (hlen : cs.length = rs.length) {c a : ℕ}
    (ha : a < cs.length) (hca : cs.getD a 0 = c) (hbefore : ∀ a' < a, cs.getD a' 0 ≠ c) :
    (rs.zip cs).find? (fun pc => pc.2 == c) = some (rs.getD a 0, c) := by
  have hz : a < (rs.zip cs).length := by simp [List.length_zip]; omega
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, a, hz, ?_, fun j hj => ?_⟩
  · rw [List.getElem_zip]
    rw [List.getD_eq_getElem _ _ ha] at hca
    rw [List.getD_eq_getElem _ _ (by omega), hca]
  · rw [List.getElem_zip]
    have := hbefore j hj
    rw [List.getD_eq_getElem _ _ (by omega)] at this
    simpa using this

/-- No pair of `zip rs cs` has second component `c` when no element of `cs` is `c`. -/
theorem find_zip_none {rs cs : List ℕ} (hlen : cs.length = rs.length) {c : ℕ}
    (h : ∀ a < cs.length, cs.getD a 0 ≠ c) : (rs.zip cs).find? (fun pc => pc.2 == c) = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_zip]
  have hi' : i < cs.length := by simp [List.length_zip] at hi; omega
  have := h i hi'
  rw [List.getD_eq_getElem _ _ hi'] at this
  simpa using this

/-- **Moving the sign of the denominator to the numerator.** -/
theorem divInt_eq_signed (z Δ : ℤ) :
    Rat.divInt z Δ = (((if Δ < 0 then -z else z : ℤ) : ℚ) / ((Δ.natAbs : ℕ) : ℚ)) := by
  rw [Rat.divInt_eq_div, Nat.cast_natAbs]
  by_cases h : Δ < 0
  · rw [ite_eq_left h, abs_of_neg h, Int.cast_neg, Int.cast_neg, neg_div_neg_eq]
  · rw [ite_eq_right h, abs_of_nonneg (by omega)]

/-- The test on `r + 1` rows. -/
theorem all_range_succ (p : ℕ → Bool) (r : ℕ) :
    (List.range (r + 1)).all p = ((List.range r).all p && p r) := by
  rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

/-- The entries of the solution vector. -/
theorem solVec_getD (st : BareissState) {n c : ℕ} (hc : c < n) :
    (solVec st n).getD c 0 = solEntry st n c :=
  List.getD_map_range _ _ hc

/-- The solution vector has `n` entries. -/
theorem solVec_length (st : BareissState) (n : ℕ) : (solVec st n).length = n := by
  simp [solVec]

end Solution

/-! ### Rationals above a bound -/

/-- A rational at `p` whose two pointer cells and whose numerator and denominator lie at or above
`L`: it survives writes below `L`. -/
def RatAbove (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (q : ℚ) (L f : ℕ) : Prop :=
  L ≤ p ∧ L ≤ m p ∧ L ≤ m (p + 1) ∧ RatAt w m p q f

section RatAbove

variable {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {q : ℚ} {L f : ℕ}

/-- A write below `L` keeps a rational above `L`. -/
theorem RatAbove.update_of_lt (h : RatAbove w m p q L f) {a v : ℕ} (ha : a < L) :
    RatAbove w (Function.update m a v) p q L f := by
  obtain ⟨h₁, h₂, h₃, hp, hnum, hden⟩ := h
  have e₁ : Function.update m a v p = m p := Function.update_of_ne (by omega) _ _
  have e₂ : Function.update m a v (p + 1) = m (p + 1) := Function.update_of_ne (by omega) _ _
  refine ⟨h₁, by rw [e₁]; exact h₂, by rw [e₂]; exact h₃, hp, ?_, ?_⟩
  · rw [e₁]; exact hnum.update_of_lt (by omega)
  · rw [e₂]; exact NatAt.update_of_lt hden (by omega)

/-- **Frame.** -/
theorem RatAbove.mono_mem (h : RatAbove w m p q L f) (hm : ∀ a < f, m' a = m a) :
    RatAbove w m' p q L f := by
  obtain ⟨h₁, h₂, h₃, hr⟩ := h
  have hp := hr.1
  refine ⟨h₁, by rw [hm p (by omega)]; exact h₂, by rw [hm (p + 1) hp]; exact h₃,
    hr.mono_mem hm⟩

/-- Raising the bound. -/
theorem RatAbove.mono (h : RatAbove w m p q L f) {f' : ℕ} (hf : f ≤ f') :
    RatAbove w m p q L f' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono hf⟩

/-- Lowering `L`. -/
theorem RatAbove.anti (h : RatAbove w m p q L f) {L' : ℕ} (hL : L' ≤ L) :
    RatAbove w m p q L' f :=
  ⟨h.1.trans' hL, h.2.1.trans' hL, h.2.2.1.trans' hL, h.2.2.2⟩

/-- The rational `0` in six cells at `Z`: pointers to the integer `0` (sign `0`, no digit) at
`Z + 2` and to the block of `1` at `Z + 4`. -/
theorem ratAbove_zero (hw : 2 ≤ w) {Z : ℕ} (h₀ : m Z = Z + 2) (h₁ : m (Z + 1) = Z + 4)
    (h₂ : m (Z + 2) = 0) (h₃ : m (Z + 3) = 0) (h₄ : m (Z + 4) = 1) (h₅ : m (Z + 5) = 1)
    (hF : Z + 6 ≤ f) : RatAbove w m Z 0 Z f := by
  have hd1 : digitLen w 1 = 1 := by simp [digitLen, digitsOf_one hw]
  refine ⟨le_rfl, by omega, by omega, by omega, ?_, ?_⟩
  · rw [h₀, Rat.num_zero]
    refine ⟨by rw [h₂]; rfl, ⟨?_, fun i hi => ?_⟩, ?_⟩
    · rw [Int.natAbs_zero, digitLen_zero, h₃]
    · rw [Int.natAbs_zero, digitLen_zero] at hi; omega
    · unfold blockEnd; rw [Int.natAbs_zero, digitLen_zero]; omega
  · rw [h₁, Rat.den_zero]
    refine ⟨⟨by rw [hd1, h₄], fun i hi => ?_⟩, ?_⟩
    · rw [hd1] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [digitsOf_one hw, h₅]; rfl
    · unfold blockEnd; rw [hd1]; omega

end RatAbove

/-! ### The consistency test and the solution vector on the word RAM -/

namespace RatSolveTail

/-- The integer of `IntNeg` (bank register `IntNeg.pa`). -/
abbrev negPa : Fin 87 := 11
/-- The radix of `IntNeg` (bank register `IntNeg.beta`). -/
abbrev negBeta : Fin 87 := 12
/-- The frontier of `IntNeg` (bank register `IntNeg.frontier`). -/
abbrev negFrontier : Fin 87 := 13
/-- The result of `IntNeg` (bank register `IntNeg.res`). -/
abbrev negRes : Fin 87 := 14
/-- The numerator of `RatMake` (bank register `RatMake.pa`). -/
abbrev mkPa : Fin 87 := 45
/-- The denominator of `RatMake` (bank register `RatMake.pb`). -/
abbrev mkPb : Fin 87 := 46
/-- The radix of `RatMake` (bank register `RatMake.beta`). -/
abbrev mkBeta : Fin 87 := 47
/-- The half width of `RatMake` (bank register `RatMake.half`). -/
abbrev mkHalf : Fin 87 := 48
/-- The frontier of `RatMake` (bank register `RatMake.frontier`). -/
abbrev mkFrontier : Fin 87 := 49
/-- The result of `RatMake` (bank register `RatMake.res`). -/
abbrev mkRes : Fin 87 := 50
/-- The address of the elimination state (preserved). -/
abbrev pst : Fin 87 := 57
/-- The radix (preserved). -/
abbrev beta : Fin 87 := 58
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 87 := 59
/-- The frontier. -/
abbrev frontier : Fin 87 := 60
/-- The result: the address of the solution vector. -/
abbrev res : Fin 87 := 61
/-- The flag: `1` if the system is consistent, `0` otherwise. -/
abbrev flag : Fin 87 := 62
/-- Constant one. -/
abbrev one : Fin 87 := 63
/-- Constant zero. -/
abbrev zero : Fin 87 := 64
/-- Constant two. -/
abbrev two : Fin 87 := 65
/-- The address of the table of the state. -/
abbrev tp : Fin 87 := 66
/-- The address of the pivot determinant. -/
abbrev pdet : Fin 87 := 67
/-- The number of pivots. -/
abbrev kk : Fin 87 := 68
/-- The address of the pivot rows. -/
abbrev prow : Fin 87 := 69
/-- The address of the pivot columns. -/
abbrev pcol : Fin 87 := 70
/-- The address of the pivot-row flags. -/
abbrev pflag : Fin 87 := 71
/-- The number of rows `m`. -/
abbrev nr : Fin 87 := 72
/-- The number of columns `n + 1` of the table. -/
abbrev nc1 : Fin 87 := 73
/-- The number of unknowns `n`. -/
abbrev nc : Fin 87 := 74
/-- The address `tp + 2` of the entry pointers of the table. -/
abbrev tbase : Fin 87 := 75
/-- The row index of the consistency test. -/
abbrev rr : Fin 87 := 76
/-- Address scratch. -/
abbrev addr : Fin 87 := 77
/-- Scratch. -/
abbrev tmp : Fin 87 := 78
/-- The address `res + 1` of the entry pointers of the solution vector. -/
abbrev vbase : Fin 87 := 79
/-- The address of the rational `0`. -/
abbrev zr : Fin 87 := 80
/-- The column index `c`. -/
abbrev cc : Fin 87 := 81
/-- The index of the pivot search. -/
abbrev aa : Fin 87 := 82
/-- The index of the pivot pair of column `c`, or `k`. -/
abbrev fnd : Fin 87 := 83
/-- The sign of the pivot determinant. -/
abbrev sgn : Fin 87 := 84
/-- The address of the block of `|Δ|`. -/
abbrev dpos : Fin 87 := 85
/-- The address of the numerator `± e_pn`. -/
abbrev zp : Fin 87 := 86

/-- Load the fields of the state at `pst`, and the dimensions of its table. -/
def loadState : Code .standard 87 := ram[
  one ← #1; zero ← #0; two ← #2;
  tp ← *pst; addr ← pst + one; pdet ← *addr;
  addr ← addr + one; kk ← *addr;
  addr ← addr + one; prow ← *addr;
  addr ← addr + one; pcol ← *addr;
  addr ← addr + one; pflag ← *addr;
  nr ← *tp; addr ← tp + one; nc1 ← *addr; nc ← nc1 - one; tbase ← tp + two ]

/-- Row `r` of the consistency test: a row with flag `0` whose entry in the last column has a
nonzero digit count clears `flag`. -/
def consBody : Code .standard 87 := ram[
  addr ← pflag + rr; tmp ← *addr;
  if tmp = zero then [
    addr ← rr * nc1; addr ← addr + nc; addr ← tbase + addr; tmp ← *addr;
    tmp ← tmp + one; tmp ← *tmp;
    if tmp = zero then [ rr ← rr + one ] else [ flag ← zero; rr ← rr + one ] ]
  else [ rr ← rr + one ] ]

/-- The loop of the consistency test. -/
def consLoop : Code .standard 87 := .loop (.lt rr nr) consBody

/-- One index of the pivot search of column `c`. -/
def searchBody : Code .standard 87 := ram[
  addr ← pcol + aa; tmp ← *addr;
  if tmp = cc then [ fnd ← aa; aa ← kk ] else [ aa ← aa + one ] ]

/-- The pivot search of column `c`: `fnd` is the first index `a` with `pivotCols a = c`, or
`k`. -/
def search : Code .standard 87 := ram[ aa ← #0; fnd ← kk; while aa < kk do [ ⟪searchBody⟫ ] ]

/-- The entry of a pivot column: the integer `e_pn` of the pivot row `p`, negated by `IntNeg` if
`Δ < 0`, divided by `|Δ|` in lowest terms by `RatMake`. -/
def pivotEntry : Code .standard 87 := ram[
  addr ← prow + fnd; tmp ← *addr;
  addr ← tmp * nc1; addr ← addr + nc; addr ← tbase + addr; zp ← *addr;
  if sgn = one then [
    negPa ← zp; negBeta ← beta; negFrontier ← frontier;
    ⟪IntNeg.program.rename (natBank (by norm_num))⟫;
    zp ← negRes; frontier ← negFrontier ] else [ zp ← zp ];
  mkPa ← zp; mkPb ← dpos; mkBeta ← beta; mkHalf ← half; mkFrontier ← frontier;
  ⟪RatMake.program.rename (natBank (by norm_num))⟫;
  tmp ← mkRes; frontier ← mkFrontier ]

/-- Store the pointer in `tmp` as entry `c` of the solution vector, and advance to the next
column. -/
def colStore : Code .standard 87 := ram[ addr ← vbase + cc; *addr ← tmp; cc ← cc + one ]

/-- Column `c` of the solution: the entry of its pivot pair, or the rational `0`. -/
def colBody : Code .standard 87 := ram[
  ⟪search⟫;
  if fnd < kk then [ ⟪pivotEntry⟫ ] else [ tmp ← zr ];
  ⟪colStore⟫ ]

/-- The loop over the columns. -/
def colLoop : Code .standard 87 := .loop (.lt cc nc) colBody

/-- The solution vector at the frontier: its length and its `n` pointers, the rational `0` in the
next six cells, and the columns. -/
def writeSol : Code .standard 87 := ram[
  res ← frontier; *res ← nc; vbase ← res + one; frontier ← vbase + nc;
  zr ← frontier; addr ← zr + two; *zr ← addr; tmp ← addr + two; addr ← zr + one; *addr ← tmp;
  addr ← zr + two; *addr ← zero; addr ← addr + one; *addr ← zero;
  addr ← addr + one; *addr ← one; addr ← addr + one; *addr ← one; frontier ← addr + one;
  sgn ← *pdet; dpos ← pdet + one;
  cc ← #0; ⟪colLoop⟫ ]

/-- **The end of `ratSolve`** on the state of the elimination at `pst`: the consistency test,
and on success the solution vector. -/
def program : Code .standard 87 := ram[
  ⟪loadState⟫; flag ← one; rr ← #0; ⟪consLoop⟫;
  if flag = zero then [ res ← frontier ] else [ ⟪writeSol⟫ ] ]

/-! #### Costs -/

/-- The instruction bound of a pivot column, for entries of bit length at most `K`. -/
def pivotTime (K : ℕ) : ℕ := RatMake.time (2 * K) (2 * K) + 7 * K + 42

/-- The instruction bound of a column, for `m` rows. -/
def colTime (m K : ℕ) : ℕ := 7 * m + pivotTime K + 10

/-- The cells allocated by a column. -/
def colAlloc (K : ℕ) : ℕ := K + 2 + RatMake.alloc (2 * K) (2 * K)

/-- The instruction bound, for `m` rows, `n` unknowns and entries of bit length at most `K`. -/
def time (m n K : ℕ) : ℕ := 15 * m + n * (colTime m K + 2) + 50

/-- The cells allocated at the frontier: the vector, the rational `0` and the columns. -/
def alloc (n K : ℕ) : ℕ := n * colAlloc K + n + 7

/-! #### The consistency test -/

/-- The invariant of the consistency test, from the data `x₀` at its start. -/
def ConsInv (st : BareissState) (n : ℕ) (x₀ : Data 87) (r : ℕ) (y : Data 87) : Prop :=
  y.mem = x₀.mem ∧
    (∀ q : Fin 87, q ≠ rr → q ≠ addr → q ≠ tmp → q ≠ flag → y.regs q = x₀.regs q) ∧
    y.regs flag = if (List.range r).all (consPred st n) then 1 else 0

/-- **One row of the consistency test.** -/
private theorem cons_step {w : ℕ} (hw : 2 ≤ w) {st : BareissState} {m n tA pF f : ℕ}
    {x₀ : Data 87} (hm : st.table.numRows = m) (hn : st.table.numCols = n + 1)
    (hT : IntTableAt w x₀.mem tA st.table f) (hfl : WordsAt x₀.mem pF (pivotFlags st) f)
    (hnc1 : x₀.regs nc1 = n + 1) (hnc : x₀.regs nc = n)
    (htbase : x₀.regs tbase = tA + 2) (hpflag : x₀.regs pflag = pF) (hone : x₀.regs one = 1)
    (hzero : x₀.regs zero = 0) (hfit : Fits w f)
    (y : Data 87) (hy : ConsInv st n x₀ (y.regs rr) y) (hr : y.regs rr < m) :
    ∃ z, ExecWithin w consBody y z 13 ∧ ConsInv st n x₀ (y.regs rr + 1) z ∧
      z.regs rr = y.regs rr + 1 := by
  obtain ⟨hym, hyr, hyflag⟩ := hy
  obtain ⟨rv, hrv⟩ : ∃ v, y.regs rr = v := ⟨_, rfl⟩
  rw [hrv] at hr hyflag ⊢
  have hync1 : y.regs nc1 = n + 1 :=
    (hyr nc1 (by decide) (by decide) (by decide) (by decide)).trans hnc1
  have hync : y.regs nc = n := (hyr nc (by decide) (by decide) (by decide) (by decide)).trans hnc
  have hytbase : y.regs tbase = tA + 2 :=
    (hyr tbase (by decide) (by decide) (by decide) (by decide)).trans htbase
  have hypflag : y.regs pflag = pF :=
    (hyr pflag (by decide) (by decide) (by decide) (by decide)).trans hpflag
  have hyone : y.regs one = 1 :=
    (hyr one (by decide) (by decide) (by decide) (by decide)).trans hone
  have hyzero : y.regs zero = 0 :=
    (hyr zero (by decide) (by decide) (by decide) (by decide)).trans hzero
  obtain ⟨-, hsz, -, -, hcell⟩ := hT
  rw [hm, hn] at hsz hcell
  obtain ⟨hflf, hflv⟩ := hfl
  rw [pivotFlags_length, hm] at hflf
  have hflag := hflv rv (by rw [pivotFlags_length, hm]; exact hr)
  rw [pivotFlags_getD (hm ▸ hr)] at hflag
  have hidx : rv * (n + 1) + n < m * (n + 1) := idx_lt hr (Nat.lt_succ_self n)
  have hf₁ : Fits w (pF + rv) := hfit.of_le (by omega)
  have hf₂ : Fits w (rv * (n + 1)) := hfit.of_le (by omega)
  have hf₃ : Fits w (rv * (n + 1) + n) := hfit.of_le (by omega)
  have hf₄ : Fits w (tA + 2 + (rv * (n + 1) + n)) := hfit.of_le (by omega)
  have hf₅ : Fits w (rv + 1) := hfit.of_le (by omega)
  have hall := all_range_succ (consPred st n) rv
  unfold consBody
  by_cases hmem : rv ∈ st.pivotRows
  · -- a pivot row
    rw [ite_eq_left hmem, ← hym] at hflag
    have hp : consPred st n rv = true := by simp [consPred, hmem]
    wram_exec [hypflag, hrv, hflag, hyzero, hyone]
    refine ⟨⟨by wram_simp [hym], fun q h₁ h₂ h₃ h₄ => by wram_simp; exact hyr q h₁ h₂ h₃ h₄,
      ?_⟩, by wram_simp⟩
    wram_simp
    rw [hall, hp, Bool.and_true]
    exact hyflag
  · rw [ite_eq_right hmem, ← hym] at hflag
    have hint := hcell rv hr n (Nat.lt_succ_self n)
    obtain ⟨P, hP⟩ : ∃ P, x₀.mem (tA + 2 + (rv * (n + 1) + n)) = P := ⟨_, rfl⟩
    rw [hP] at hint
    have hP' : y.mem (tA + 2 + (rv * (n + 1) + n)) = P := by rw [hym, hP]
    have hlen : y.mem (P + 1) = digitLen w (st.table.entry rv n).natAbs := by
      rw [hym]; exact hint.2.1.1
    have hf₆ : Fits w (P + 1) := hfit.of_le (by have := hint.2.2; unfold blockEnd at this; omega)
    by_cases hz : st.table.entry rv n = 0
    · have hlen0 : y.mem (P + 1) = 0 := by rw [hlen, hz, Int.natAbs_zero, digitLen_zero]
      have hp : consPred st n rv = true := by simp [consPred, hz]
      wram_exec [hypflag, hrv, hflag, hyzero, hyone, hync1, hync, hytbase, hP', hlen0]
      refine ⟨⟨by wram_simp [hym], fun q h₁ h₂ h₃ h₄ => by wram_simp; exact hyr q h₁ h₂ h₃ h₄,
        ?_⟩, by wram_simp⟩
      wram_simp
      rw [hall, hp, Bool.and_true]
      exact hyflag
    · have hpos : 0 < digitLen w (st.table.entry rv n).natAbs :=
        digitLen_pos hw (Int.natAbs_pos.mpr hz)
      obtain ⟨L, hL⟩ : ∃ L, digitLen w (st.table.entry rv n).natAbs = L := ⟨_, rfl⟩
      rw [hL] at hlen hpos
      have hp : consPred st n rv = false := by simp [consPred, hmem, hz]
      wram_exec [hypflag, hrv, hflag, hyzero, hyone, hync1, hync, hytbase, hP', hlen]
      refine ⟨⟨by wram_simp [hym], fun q h₁ h₂ h₃ h₄ => by wram_simp; exact hyr q h₁ h₂ h₃ h₄,
        ?_⟩, by wram_simp⟩
      wram_simp
      rw [hall, hp, Bool.and_false]
      rfl

/-! #### The pivot search -/

/-- The invariant of the pivot search of column `c`, from the data `x₀` at its start. -/
def SearchInv (cols : List ℕ) (c k : ℕ) (x₀ y : Data 87) : Prop :=
  y.mem = x₀.mem ∧
    (∀ q : Fin 87, q ≠ aa → q ≠ fnd → q ≠ addr → q ≠ tmp → y.regs q = x₀.regs q) ∧
    y.regs aa ≤ k ∧
    ((y.regs fnd = k ∧ ∀ a' < y.regs aa, cols.getD a' 0 ≠ c) ∨
      (y.regs fnd < k ∧ y.regs aa = k ∧ cols.getD (y.regs fnd) 0 = c ∧
        ∀ a' < y.regs fnd, cols.getD a' 0 ≠ c))

/-- One index of the pivot search. -/
private theorem search_step {w : ℕ} {cols : List ℕ} {c k pC f : ℕ} {x₀ : Data 87}
    (hk : x₀.regs kk = k) (hcc : x₀.regs cc = c) (hpcol : x₀.regs pcol = pC)
    (hone : x₀.regs one = 1) (hcols : WordsAt x₀.mem pC cols f) (hlen : cols.length = k)
    (hfit : Fits w f) (y : Data 87) (hy : SearchInv cols c k x₀ y)
    (hcond : (Cond.lt aa kk).Holds y) :
    ∃ z, ExecWithin w searchBody y z 5 ∧ SearchInv cols c k x₀ z ∧
      k - z.regs aa < k - y.regs aa := by
  obtain ⟨hym, hyr, hya, hcase⟩ := hy
  have hyk : y.regs kk = k := (hyr kk (by decide) (by decide) (by decide) (by decide)).trans hk
  have hycc : y.regs cc = c := (hyr cc (by decide) (by decide) (by decide) (by decide)).trans hcc
  have hypcol : y.regs pcol = pC :=
    (hyr pcol (by decide) (by decide) (by decide) (by decide)).trans hpcol
  have hyone : y.regs one = 1 :=
    (hyr one (by decide) (by decide) (by decide) (by decide)).trans hone
  obtain ⟨av, hav⟩ : ∃ v, y.regs aa = v := ⟨_, rfl⟩
  rw [Cond.holds_lt, hav, hyk] at hcond
  rw [hav] at hya hcase ⊢
  have hcase' : y.regs fnd = k ∧ ∀ a' < av, cols.getD a' 0 ≠ c := by
    rcases hcase with h | h
    · exact h
    · omega
  have hcl := hcols.1
  rw [hlen] at hcl
  have hrd : y.mem (pC + av) = cols.getD av 0 := by rw [hym]; exact hcols.2 av (by omega)
  have hf₁ : Fits w (pC + av) := hfit.of_le (by omega)
  have hf₂ : Fits w (av + 1) := hfit.of_le (by omega)
  unfold searchBody
  by_cases hm : cols.getD av 0 = c
  · wram_exec [hypcol, hav, hrd, hycc, hm, hyk]
    refine ⟨⟨by wram_simp [hym], fun q h₁ h₂ h₃ h₄ => by wram_simp; exact hyr q h₁ h₂ h₃ h₄,
      by wram_simp [hyk]; omega, Or.inr ⟨by wram_simp; omega, by wram_simp [hyk],
      by wram_simp; exact hm,
      by wram_simp; exact hcase'.2⟩⟩, by wram_simp [hyk]; omega⟩
  · wram_exec [hypcol, hav, hrd, hycc, hm, hyone]
    refine ⟨⟨by wram_simp [hym], fun q h₁ h₂ h₃ h₄ => by wram_simp; exact hyr q h₁ h₂ h₃ h₄,
      by wram_simp; omega, Or.inl ⟨by wram_simp; exact hcase'.1, fun a' ha' => ?_⟩⟩,
      by wram_simp; omega⟩
    rw [Data.set_regs, Function.update_self] at ha'
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha' with h | rfl
    · exact hcase'.2 a' h
    · exact hm

/-- **The pivot search.** For the `k` pivot columns `cols` at `pC`, the search leaves in `fnd`
the first index `a` with `cols a = c`, or `k` if there is none, within `7 k + 4` instructions,
without writing memory. -/
private theorem search_exec {w : ℕ} (x : Data 87) {cols : List ℕ} {c k pC f : ℕ}
    (hk : x.regs kk = k) (hcc : x.regs cc = c) (hpcol : x.regs pcol = pC)
    (hone : x.regs one = 1) (hcols : WordsAt x.mem pC cols f) (hlen : cols.length = k)
    (hfit : Fits w f) :
    ∃ y, ExecWithin w search x y (7 * k + 4) ∧ y.mem = x.mem ∧
      (∀ q : Fin 87, q ≠ aa → q ≠ fnd → q ≠ addr → q ≠ tmp → y.regs q = x.regs q) ∧
      ((y.regs fnd = k ∧ ∀ a' < k, cols.getD a' 0 ≠ c) ∨
        (y.regs fnd < k ∧ cols.getD (y.regs fnd) 0 = c ∧
          ∀ a' < y.regs fnd, cols.getD a' 0 ≠ c)) := by
  unfold search
  wram_exec [hk]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs kk = k := by subst hx₁; wram_simp [hk]
  have e₂ : x₁.regs cc = c := by subst hx₁; wram_simp [hcc]
  have e₃ : x₁.regs pcol = pC := by subst hx₁; wram_simp [hpcol]
  have e₄ : x₁.regs one = 1 := by subst hx₁; wram_simp [hone]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have e₅ : x₁.regs aa = 0 := by subst hx₁; wram_simp
  have e₆ : x₁.regs fnd = k := by subst hx₁; wram_simp [hk]
  have hI : SearchInv cols c k x₁ x₁ :=
    ⟨rfl, fun _ _ _ _ _ => rfl, by omega, Or.inl ⟨e₆, fun a' ha' => absurd ha' (by omega)⟩⟩
  obtain ⟨y, hy, hyI, hyc⟩ := ExecWithin.loop_invariant (cond := .lt aa kk)
    (body := ram[ ⟪searchBody⟫ ]) (SearchInv cols c k x₁) (fun y => k - y.regs aa)
    (fun y hy hcond => search_step e₁ e₂ e₃ e₄ (em ▸ hcols) hlen hfit y hy hcond) hI
  refine WP.of_execWithin hy ?_
  obtain ⟨hym, hyr, hya, hcase⟩ := hyI
  have hyk : y.regs kk = k := (hyr kk (by decide) (by decide) (by decide) (by decide)).trans e₁
  rw [Cond.holds_lt, hyk] at hyc
  refine ⟨by rw [e₅]; omega, by rw [hym, em], fun q h₁ h₂ h₃ h₄ => ?_, ?_⟩
  · rw [hyr q h₁ h₂ h₃ h₄]; subst hx₁; wram_simp
  · rcases hcase with ⟨h₁, h₂⟩ | ⟨h₁, -, h₂, h₃⟩
    · exact Or.inl ⟨h₁, fun a' ha' => h₂ a' (by omega)⟩
    · exact Or.inr ⟨h₁, h₂, h₃⟩

/-! #### A pivot column -/

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 87} (hq : 57 ≤ q.val) :
    q ≠ negPa ∧ q ≠ negBeta ∧ q ≠ negFrontier ∧ q ≠ mkPa ∧ q ≠ mkPb ∧ q ≠ mkBeta ∧
      q ≠ mkHalf ∧ q ≠ mkFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The sizes of an entry of absolute value at most `S`. -/
theorem sizes_le {w : ℕ} (hw : 2 ≤ w) {z : ℤ} {S : ℕ} (hz : z.natAbs ≤ S) :
    digitLen w z.natAbs ≤ Nat.log 2 S + 1 ∧ Nat.log 2 z.natAbs + 1 ≤ Nat.log 2 S + 1 :=
  ⟨digitLen_natAbs_le hw hz, Nat.succ_le_succ (Nat.log_mono_right hz)⟩

/-- **A pivot column.** For the pivot pair at index `a₀` of the pivot rows at `pR`, with pivot row
`p`, the integer `e_pn` of the table at `tA` and the pivot determinant `Δ ≠ 0` at `Pd`, below the
frontier `F`, the code writes the rational `Rat.divInt e_pn Δ` at the frontier (its address in
`tmp`), above `F`, within `pivotTime K` instructions and `colAlloc K` cells, for
`K = log₂ S + 1`. Memory below `F` and the registers at or above the bank other than `addr`,
`tmp`, `zp` and `frontier` are unchanged. -/
private theorem pivot_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 87) {st : BareissState}
    {n tA Pd pR a₀ p F S : ℕ}
    (hprow : y.regs prow = pR) (hfnd : y.regs fnd = a₀) (hrowp : y.mem (pR + a₀) = p)
    (hpm : p < st.table.numRows) (hn : st.table.numCols = n + 1)
    (htbase : y.regs tbase = tA + 2) (hnc1 : y.regs nc1 = n + 1) (hnc : y.regs nc = n)
    (htab : IntTableAt w y.mem tA st.table F)
    (hsgn : y.regs sgn = if st.pivotDet < 0 then 1 else 0) (hone : y.regs one = 1)
    (hdpos : y.regs dpos = Pd + 1) (hdet : IntAt w y.mem Pd st.pivotDet F)
    (hdet0 : st.pivotDet ≠ 0) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hF : y.regs frontier = F) (hpR : pR + a₀ < F)
    (hS : (st.table.entry p n).natAbs ≤ S) (hdetS : st.pivotDet.natAbs ≤ S)
    (hfit : Fits w (F + colAlloc (Nat.log 2 S + 1))) :
    ∃ z, ExecWithin w pivotEntry y z (pivotTime (Nat.log 2 S + 1)) ∧
      RatAbove w z.mem (z.regs tmp) (Rat.divInt (st.table.entry p n) st.pivotDet) F
        (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + colAlloc (Nat.log 2 S + 1) ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 87, 57 ≤ q.val → q ≠ addr → q ≠ tmp → q ≠ zp → q ≠ frontier →
        z.regs q = y.regs q := by
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 S + 1 = K := ⟨_, rfl⟩
  rw [hK] at hfit ⊢
  obtain ⟨-, hsz, -, -, hcell⟩ := htab
  rw [hn] at hsz hcell
  have hidx : p * (n + 1) + n < st.table.numRows * (n + 1) := idx_lt hpm (Nat.lt_succ_self n)
  have hint := hcell p hpm n (Nat.lt_succ_self n)
  obtain ⟨Pz, hPz⟩ : ∃ P, y.mem (tA + 2 + (p * (n + 1) + n)) = P := ⟨_, rfl⟩
  rw [hPz] at hint
  obtain ⟨hlz, hbz⟩ := sizes_le hw hS
  obtain ⟨hld, hbd⟩ := sizes_le hw hdetS
  rw [hK] at hlz hbz hld hbd
  have hd0 : 0 < st.pivotDet.natAbs := Int.natAbs_pos.mpr hdet0
  have hdN : NatAt w y.mem (Pd + 1) st.pivotDet.natAbs F := hdet.2
  have hPdF : Pd < F := hdet.lt
  have hmk := RatMake.alloc_mono (n := Nat.log 2 (st.table.entry p n).natAbs + 1 +
    (Nat.log 2 st.pivotDet.natAbs + 1)) (n' := 2 * K)
    (l := digitLen w (st.table.entry p n).natAbs + digitLen w st.pivotDet.natAbs) (l' := 2 * K)
    (by omega) (by omega)
  have hmt := RatMake.time_mono (n := Nat.log 2 (st.table.entry p n).natAbs + 1 +
    (Nat.log 2 st.pivotDet.natAbs + 1)) (n' := 2 * K)
    (l := digitLen w (st.table.entry p n).natAbs + digitLen w st.pivotDet.natAbs) (l' := 2 * K)
    (by omega) (by omega)
  have hcol : colAlloc K = K + 2 + RatMake.alloc (2 * K) (2 * K) := rfl
  have hpt : pivotTime K = RatMake.time (2 * K) (2 * K) + 7 * K + 42 := rfl
  have hf₁ : Fits w (pR + a₀) := hfit.of_le (by omega)
  have hf₂ : Fits w (p * (n + 1)) := hfit.of_le (by omega)
  have hf₃ : Fits w (p * (n + 1) + n) := hfit.of_le (by omega)
  have hf₄ : Fits w (tA + 2 + (p * (n + 1) + n)) := hfit.of_le (by omega)
  have hf₅ : Fits w (Pd + 1) := hfit.of_le (by omega)
  unfold pivotEntry
  by_cases hneg : st.pivotDet < 0
  · -- `Δ < 0`: negate `e_pn`
    rw [ite_eq_left hneg] at hsgn
    have hval : Rat.divInt (st.table.entry p n) st.pivotDet =
        ((-(st.table.entry p n) : ℤ) : ℚ) / ((st.pivotDet.natAbs : ℕ) : ℚ) := by
      rw [divInt_eq_signed, ite_eq_left hneg]
    wram_exec [hprow, hfnd, hrowp, hnc1, hnc, htbase, hPz, hsgn, hone, hbeta, hF]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    wram_call (IntNeg.exec hw (y₁.comap (natBank (k := 20) (n := 87) (by norm_num)))
      (z := st.table.entry p n) (f := F)
      (by show y₁.regs negBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs negFrontier = F; subst hy₁; wram_simp [hF])
      (by show IntAt w y₁.mem (y₁.regs negPa) _ F; rw [em₁]; subst hy₁; wram_simp; exact hint)
      (hfit.of_le (by unfold IntNeg.alloc; omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hI₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
    have hr₂ : y₂.regs negRes = F := hres₂
    obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs negFrontier = F' := ⟨_, rfl⟩
    have hI₂' : IntAt w y₂.mem F (-(st.table.entry p n)) F₂ := hF₂ ▸ hI₂
    have hhi₂' : F₂ ≤ F + IntNeg.alloc (digitLen w (st.table.entry p n).natAbs) := hF₂ ▸ hhi₂
    unfold IntNeg.alloc at hhi₂'
    have hFF₂ : F < F₂ := hI₂'.lt
    have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
    have g₂ : ∀ q : Fin 87, 57 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
      hout₂ q (natBank_ne _ (by omega))
    have k₂d : y₂.regs dpos = Pd + 1 := by rw [g₂ dpos (by decide)]; subst hy₁; wram_simp [hdpos]
    have k₂b : y₂.regs beta = radix w := by rw [g₂ beta (by decide)]; subst hy₁; wram_simp [hbeta]
    have k₂h : y₂.regs half = w / 2 := by rw [g₂ half (by decide)]; subst hy₁; wram_simp [hhalf]
    wram_exec [hr₂, hF₂, k₂d, k₂b, k₂h]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    rw [← Int.natAbs_neg (st.table.entry p n)] at hmk hmt
    wram_call (RatMake.exec hw (y₃.comap (natBank (k := 57) (n := 87) (by norm_num)))
      (z := -(st.table.entry p n)) (d := st.pivotDet.natAbs) (f := F₂)
      (by show y₃.regs mkBeta = radix w; subst hy₃; wram_simp [k₂b])
      (by show y₃.regs mkHalf = w / 2; subst hy₃; wram_simp [k₂h])
      (by show y₃.regs mkFrontier = F₂; subst hy₃; wram_simp [hF₂])
      (by show IntAt w y₃.mem (y₃.regs mkPa) _ F₂; rw [em₃]; subst hy₃; wram_simp [hr₂]
          exact hI₂')
      (by show NatAt w y₃.mem (y₃.regs mkPb) _ F₂; rw [em₃]; subst hy₃; wram_simp [k₂d]
          exact (hdN.mono_mem fun a ha => hm₂ a ha).mono hFF₂.le)
      hd0 (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hR₄, hlo₄, hlo₄', hhi₄, hmem₄, -, -, -, -⟩,
        hout₄⟩
    have hr₄ : y₄.regs mkRes = F₂ := hres₄
    obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs mkFrontier = F' := ⟨_, rfl⟩
    have hR₄' : RatAt w y₄.mem F₂ (((-(st.table.entry p n) : ℤ) : ℚ) /
        ((st.pivotDet.natAbs : ℕ) : ℚ)) F₄ := hF₄ ▸ hR₄
    have hhi₄' : F₄ ≤ F₂ + RatMake.alloc (Nat.log 2 (-(st.table.entry p n)).natAbs + 1 +
        (Nat.log 2 st.pivotDet.natAbs + 1))
        (digitLen w (-(st.table.entry p n)).natAbs + digitLen w st.pivotDet.natAbs) := hF₄ ▸ hhi₄
    have hm₄ : ∀ a < F₂, y₄.mem a = y₃.mem a := fun a ha => hmem₄ a ha
    have g₄ : ∀ q : Fin 87, 57 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
      hout₄ q (natBank_ne _ (by omega))
    have hneg_t : IntNeg.time (digitLen w (st.table.entry p n).natAbs) ≤ 7 * K + 23 := by
      unfold IntNeg.time; omega
    have hF₂F₄ : F₂ < F₄ := by have := hR₄'.1; omega
    wram_exec [hr₄, hF₄]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
      fun q hq b₁ b₂ b₃ b₄ => ?_⟩
    · wram_simp
      rw [hval]
      exact ⟨hFF₂.le, by omega, by omega, hR₄'⟩
    · wram_simp
      rw [hm₄ a (by omega), em₃, hm₂ a ha]
    · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := bank_ne hq
      wram_simp
      rw [g₄ q hq]; subst hy₃; wram_simp; rw [g₂ q hq]; subst hy₁; wram_simp
  · -- `Δ > 0`
    rw [ite_eq_right hneg] at hsgn
    have hval : Rat.divInt (st.table.entry p n) st.pivotDet =
        ((st.table.entry p n : ℤ) : ℚ) / ((st.pivotDet.natAbs : ℕ) : ℚ) := by
      rw [divInt_eq_signed, ite_eq_right hneg]
    wram_exec [hprow, hfnd, hrowp, hnc1, hnc, htbase, hPz, hsgn, hone, hbeta, hhalf, hF, hdpos]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y.mem := by subst hy₃; rfl
    wram_call (RatMake.exec hw (y₃.comap (natBank (k := 57) (n := 87) (by norm_num)))
      (z := st.table.entry p n) (d := st.pivotDet.natAbs) (f := F)
      (by show y₃.regs mkBeta = radix w; subst hy₃; wram_simp [hbeta])
      (by show y₃.regs mkHalf = w / 2; subst hy₃; wram_simp [hhalf])
      (by show y₃.regs mkFrontier = F; subst hy₃; wram_simp [hF])
      (by show IntAt w y₃.mem (y₃.regs mkPa) _ F; rw [em₃]; subst hy₃; wram_simp; exact hint)
      (by show NatAt w y₃.mem (y₃.regs mkPb) _ F; rw [em₃]; subst hy₃; wram_simp [hdpos]
          exact hdN)
      hd0 (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hR₄, hlo₄, hlo₄', hhi₄, hmem₄, -, -, -, -⟩,
        hout₄⟩
    have hr₄ : y₄.regs mkRes = F := hres₄
    obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs mkFrontier = F' := ⟨_, rfl⟩
    have hR₄' : RatAt w y₄.mem F (((st.table.entry p n : ℤ) : ℚ) /
        ((st.pivotDet.natAbs : ℕ) : ℚ)) F₄ := hF₄ ▸ hR₄
    have hhi₄' : F₄ ≤ F + RatMake.alloc (Nat.log 2 (st.table.entry p n).natAbs + 1 +
        (Nat.log 2 st.pivotDet.natAbs + 1))
        (digitLen w (st.table.entry p n).natAbs + digitLen w st.pivotDet.natAbs) := hF₄ ▸ hhi₄
    have hFF₄ : F < F₄ := by have := hR₄'.1; omega
    have hm₄ : ∀ a < F, y₄.mem a = y₃.mem a := fun a ha => hmem₄ a ha
    have g₄ : ∀ q : Fin 87, 57 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
      hout₄ q (natBank_ne _ (by omega))
    wram_exec [hr₄, hF₄]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
      fun q hq b₁ b₂ b₃ b₄ => ?_⟩
    · wram_simp
      rw [hval]
      exact ⟨le_rfl, by omega, by omega, hR₄'⟩
    · wram_simp
      rw [hm₄ a ha, em₃]
    · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := bank_ne hq
      wram_simp
      rw [g₄ q hq]; subst hy₃; wram_simp

/-! #### The columns -/

/-- The registers written by the loop over the columns. -/
def colRegs : List (Fin 87) := [aa, fnd, addr, tmp, zp, frontier, cc]

/-- The registers at or above the bank, other than those of `colRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 87) : Prop :=
  ∀ q : Fin 87, 57 ≤ q.val → q ∉ colRegs → y.regs q = x₀.regs q

/-- The invariant of the loop over the columns, for the solution vector at `f`: the pointers of
the columns before `c` are written, to rationals above `Z = f + 1 + n` holding the entries of the
solution; the rational `0` is at `Z`; and the frontier has advanced by at most `E` cells per
column from `Z + 6`. -/
def ColInv (w : ℕ) (st : BareissState) (n f E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 87) (c : ℕ)
    (y : Data 87) : Prop :=
  Frozen x₀ y ∧ f + 1 + n + 6 ≤ y.regs frontier ∧ y.regs frontier ≤ f + 1 + n + 6 + c * E ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = n ∧
    RatAbove w y.mem (f + 1 + n) 0 (f + 1 + n) (y.regs frontier) ∧
    ∀ c' < c, RatAbove w y.mem (y.mem (f + 1 + c')) (solEntry st n c') (f + 1 + n)
      (y.regs frontier)

/-- **Storing entry `c`.** The pointer `R` in `tmp`, to a rational above `Z = f + 1 + n` holding
entry `c` of the solution, becomes entry `c` of the vector. -/
private theorem store_exec {w : ℕ} {st : BareissState} {n f E cv R : ℕ} {M₀ : ℕ → ℕ}
    {x₀ : Data 87} (y : Data 87) (hfz : Frozen x₀ y) (hvbase : y.regs vbase = f + 1)
    (hcc : y.regs cc = cv) (hone : y.regs one = 1) (htmp : y.regs tmp = R) (hc : cv < n)
    (hF₁ : f + 1 + n + 6 ≤ y.regs frontier) (hF₂ : y.regs frontier ≤ f + 1 + n + 6 + (cv + 1) * E)
    (hM : ∀ a < f, y.mem a = M₀ a) (hf : y.mem f = n)
    (hzr : RatAbove w y.mem (f + 1 + n) 0 (f + 1 + n) (y.regs frontier))
    (hdone : ∀ c' < cv, RatAbove w y.mem (y.mem (f + 1 + c')) (solEntry st n c') (f + 1 + n)
      (y.regs frontier))
    (hnew : RatAbove w y.mem R (solEntry st n cv) (f + 1 + n) (y.regs frontier))
    (hfit : Fits w (f + 1 + n)) :
    ∃ z, ExecWithin w colStore y z 3 ∧ ColInv w st n f E M₀ x₀ (cv + 1) z ∧
      z.regs cc = cv + 1 := by
  have hZ : f + 1 + cv < f + 1 + n := by omega
  have hf₁ : Fits w (f + 1 + cv) := hfit.of_le (by omega)
  have hf₂ : Fits w (cv + 1) := hfit.of_le (by omega)
  unfold colStore
  wram_exec [hvbase, hcc, hone, htmp]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_,
    fun c' hc' => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hS'
    wram_simp
    exact hfz q hq hS
  · wram_simp
    exact hM a ha
  · wram_simp
    exact hf
  · wram_simp
    exact hzr.update_of_lt hZ
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
    · wram_simp
      exact (hdone c' hlt).update_of_lt hZ
    · wram_simp
      exact hnew.update_of_lt hZ

/-- **One column of the solution.** -/
private theorem col_step {w : ℕ} (hw : 2 ≤ w) {st : BareissState} {m n f S tA Pd pR pC k : ℕ}
    {M₀ : ℕ → ℕ} {x₀ : Data 87}
    (hT : IntTableAt w M₀ tA st.table f) (hdet : IntAt w M₀ Pd st.pivotDet f)
    (hR : WordsAt M₀ pR st.pivotRows f) (hC : WordsAt M₀ pC st.pivotCols f)
    (hk : st.pivotRows.length = k) (hlen : st.pivotCols.length = k) (hkm : k ≤ m)
    (hrow : ∀ p ∈ st.pivotRows, p < m) (hm : st.table.numRows = m)
    (hn : st.table.numCols = n + 1) (hdet0 : st.pivotDet ≠ 0)
    (hS : ∀ i < m, (st.table.entry i n).natAbs ≤ S) (hdetS : st.pivotDet.natAbs ≤ S)
    (hx₀kk : x₀.regs kk = k) (hx₀pcol : x₀.regs pcol = pC) (hx₀prow : x₀.regs prow = pR)
    (hx₀tbase : x₀.regs tbase = tA + 2) (hx₀nc1 : x₀.regs nc1 = n + 1)
    (hx₀nc : x₀.regs nc = n) (hx₀one : x₀.regs one = 1)
    (hx₀sgn : x₀.regs sgn = if st.pivotDet < 0 then 1 else 0)
    (hx₀dpos : x₀.regs dpos = Pd + 1) (hx₀vbase : x₀.regs vbase = f + 1)
    (hx₀zr : x₀.regs zr = f + 1 + n) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2)
    (hfit : Fits w (f + 1 + n + 6 + n * colAlloc (Nat.log 2 S + 1)))
    (y : Data 87) (hy : ColInv w st n f (colAlloc (Nat.log 2 S + 1)) M₀ x₀ (y.regs cc) y)
    (hc : y.regs cc < n) :
    ∃ z, ExecWithin w colBody y z (colTime m (Nat.log 2 S + 1)) ∧
      ColInv w st n f (colAlloc (Nat.log 2 S + 1)) M₀ x₀ (y.regs cc + 1) z ∧
      z.regs cc = y.regs cc + 1 := by
  obtain ⟨hfz, hF₀y, hyF, hyM, hyf, hzr, hdone⟩ := hy
  obtain ⟨cv, hcv⟩ : ∃ v, y.regs cc = v := ⟨_, rfl⟩
  rw [hcv] at hc hyF hdone ⊢
  have hykk : y.regs kk = k := (hfz kk (by decide) (by decide)).trans hx₀kk
  have hypcol : y.regs pcol = pC := (hfz pcol (by decide) (by decide)).trans hx₀pcol
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF hzr hdone
  have hCy : WordsAt y.mem pC st.pivotCols f := hC.mono_mem fun a ha => hyM a ha
  have hfF : Fits w f := hfit.of_le (by omega)
  have hstep : (cv + 1) * colAlloc (Nat.log 2 S + 1) =
      cv * colAlloc (Nat.log 2 S + 1) + colAlloc (Nat.log 2 S + 1) := Nat.succ_mul _ _
  have hle : (cv + 1) * colAlloc (Nat.log 2 S + 1) ≤ n * colAlloc (Nat.log 2 S + 1) :=
    Nat.mul_le_mul_right _ hc
  have hct : colTime m (Nat.log 2 S + 1) = 7 * m + pivotTime (Nat.log 2 S + 1) + 10 := rfl
  unfold colBody
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (search_exec y (cols := st.pivotCols) (c := cv) hykk hcv hypcol hyone hCy hlen hfF)
    with y₁ ⟨hm₁, hr₁, hcase⟩
  have hfz₁ : Frozen x₀ y₁ := fun q hq hS => by
    have hS' := hS
    simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hS'
    rw [hr₁ q b₁ b₂ b₃ b₄]
    exact hfz q hq hS
  have k₁kk : y₁.regs kk = k := (hfz₁ kk (by decide) (by decide)).trans hx₀kk
  have k₁F : y₁.regs frontier = Fy := by
    rw [hr₁ _ (by decide) (by decide) (by decide) (by decide)]; exact hFy
  rcases hcase with ⟨hf₁', hnone⟩ | ⟨hf₁', hcol, hbefore⟩
  · -- no pivot in column `c`: the rational `0`
    have hfind : (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.2 == cv) = none :=
      find_zip_none (hlen.trans hk.symm) (fun a ha => hnone a (by omega))
    have hsol : solEntry st n cv = 0 := by unfold solEntry; rw [hfind]
    have k₁zr : y₁.regs zr = f + 1 + n := (hfz₁ zr (by decide) (by decide)).trans hx₀zr
    wram_exec [hf₁', k₁kk, k₁zr]
    refine WP.name fun y₂ hy₂ => ?_
    have hm₂ : y₂.mem = y.mem := by subst hy₂; wram_simp [hm₁]
    have hF₂ : y₂.regs frontier = Fy := by subst hy₂; wram_simp [k₁F]
    have k₂cc : y₂.regs cc = cv := by
      subst hy₂; wram_simp; rw [hr₁ _ (by decide) (by decide) (by decide) (by decide)]; exact hcv
    have k₂tmp : y₂.regs tmp = f + 1 + n := by subst hy₂; wram_simp [k₁zr]
    have hfz₂ : Frozen x₀ y₂ := fun q hq hS => by
      have hS' := hS
      simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hS'
      subst hy₂; wram_simp; exact hfz₁ q hq hS
    wram_call (store_exec (st := st) (E := colAlloc (Nat.log 2 S + 1)) (M₀ := M₀)
      y₂ hfz₂ ((hfz₂ vbase (by decide) (by decide)).trans hx₀vbase) k₂cc
      ((hfz₂ one (by decide) (by decide)).trans hx₀one) k₂tmp hc (by rw [hF₂]; exact hF₀y)
      (by rw [hF₂]; omega) (fun a ha => by rw [hm₂, hyM a ha]) (by rw [hm₂, hyf])
      (by rw [hm₂, hF₂]; exact hzr) (fun c' hc' => by rw [hm₂, hF₂]; exact hdone c' hc')
      (by rw [hm₂, hF₂, hsol]; exact hzr) (hfit.of_le (by omega)))
      with z ⟨hz₁, hz₂⟩
    exact ⟨by omega, hz₁, hz₂⟩
  · -- the pivot pair at index `a₀`
    obtain ⟨a₀, ha₀⟩ : ∃ a, y₁.regs fnd = a := ⟨_, rfl⟩
    rw [ha₀] at hf₁' hcol hbefore
    have hfind := find_zip_some (rs := st.pivotRows) (hlen.trans hk.symm) (by omega) hcol hbefore
    have hsol : solEntry st n cv =
        Rat.divInt (st.table.entry (st.pivotRows.getD a₀ 0) n) st.pivotDet := by
      unfold solEntry; rw [hfind]
    have hpmem : st.pivotRows.getD a₀ 0 ∈ st.pivotRows := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hpm := hrow _ hpmem
    have hRl := hR.1
    rw [hk] at hRl
    have hrowp : y₁.mem (pR + a₀) = st.pivotRows.getD a₀ 0 := by
      rw [hm₁, hyM _ (by omega)]; exact hR.2 a₀ (by omega)
    have hy₁T : IntTableAt w y₁.mem tA st.table Fy :=
      ((hT.mono_mem fun a ha => by rw [hm₁, hyM a ha]).mono (by omega))
    have hy₁d : IntAt w y₁.mem Pd st.pivotDet Fy :=
      ((hdet.mono_mem fun a ha => by rw [hm₁, hyM a ha]).mono (by omega))
    wram_exec [ha₀, k₁kk]
    wram_call (pivot_exec hw y₁ (st := st) (n := n) (S := S)
      ((hfz₁ prow (by decide) (by decide)).trans hx₀prow)
      ha₀ hrowp (hm ▸ hpm) hn
      ((hfz₁ tbase (by decide) (by decide)).trans hx₀tbase)
      ((hfz₁ nc1 (by decide) (by decide)).trans hx₀nc1)
      ((hfz₁ nc (by decide) (by decide)).trans hx₀nc) hy₁T
      ((hfz₁ sgn (by decide) (by decide)).trans hx₀sgn)
      ((hfz₁ one (by decide) (by decide)).trans hx₀one)
      ((hfz₁ dpos (by decide) (by decide)).trans hx₀dpos)
      hy₁d hdet0
      ((hfz₁ beta (by decide) (by decide)).trans hx₀beta)
      ((hfz₁ half (by decide) (by decide)).trans hx₀half)
      k₁F (by omega) (hS _ hpm) hdetS (hfit.of_le (by omega)))
      with y₃ ⟨hRA, hF₃lo, hF₃hi, hm₃, hr₃⟩
    have hm₃y : ∀ a < Fy, y₃.mem a = y.mem a := fun a ha => by rw [hm₃ a ha, hm₁]
    have hfz₃ : Frozen x₀ y₃ := fun q hq hS => by
      have hS' := hS
      simp only [colRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hS'
      rw [hr₃ q hq b₃ b₄ b₅ b₆]
      exact hfz₁ q hq hS
    have k₃cc : y₃.regs cc = cv := by
      rw [hr₃ _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hr₁ _ (by decide) (by decide) (by decide) (by decide)]
      exact hcv
    wram_call (store_exec (st := st) (E := colAlloc (Nat.log 2 S + 1)) (M₀ := M₀)
      y₃ hfz₃ ((hfz₃ vbase (by decide) (by decide)).trans hx₀vbase) k₃cc
      ((hfz₃ one (by decide) (by decide)).trans hx₀one) rfl hc (by omega) (by omega)
      (fun a ha => by rw [hm₃y a (by omega), hyM a ha]) (by rw [hm₃y f (by omega), hyf])
      ((hzr.mono_mem fun a ha => hm₃y a ha).mono hF₃lo)
      (fun c' hc' => by
        rw [hm₃y (f + 1 + c') (by omega)]
        exact ((hdone c' hc').mono_mem fun a ha => hm₃y a ha).mono hF₃lo)
      (by rw [hsol]; exact hRA.anti (by omega)) (hfit.of_le (by omega)))
      with z ⟨hz₁, hz₂⟩
    exact ⟨by omega, hz₁, hz₂⟩

/-! #### The routine -/

/-- The registers written by `writeSol` besides those of the loop over the columns. -/
def solRegs : List (Fin 87) := [res, vbase, zr, sgn, dpos]

/-- **The solution vector.** From the data after the consistency test, `writeSol` writes the
vector `solVec st n` at the frontier `f`. -/
private theorem writeSol_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 87) {st : BareissState}
    {m n f S tA Pd pR pC : ℕ} {M₀ : ℕ → ℕ}
    (hT : IntTableAt w M₀ tA st.table f) (hdet : IntAt w M₀ Pd st.pivotDet f)
    (hR : WordsAt M₀ pR st.pivotRows f) (hC : WordsAt M₀ pC st.pivotCols f)
    (hlen : st.pivotCols.length = st.pivotRows.length) (hkm : st.pivotRows.length ≤ m)
    (hrow : ∀ p ∈ st.pivotRows, p < m) (hm : st.table.numRows = m)
    (hn : st.table.numCols = n + 1) (hdet0 : st.pivotDet ≠ 0)
    (hS : ∀ i < m, (st.table.entry i n).natAbs ≤ S) (hdetS : st.pivotDet.natAbs ≤ S)
    (hym : ∀ a < f, y.mem a = M₀ a)
    (hkk : y.regs kk = st.pivotRows.length) (hpcol : y.regs pcol = pC)
    (hprow : y.regs prow = pR) (htbase : y.regs tbase = tA + 2) (hnc1 : y.regs nc1 = n + 1)
    (hnc : y.regs nc = n) (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (htwo : y.regs two = 2) (hpdet : y.regs pdet = Pd) (hbeta : y.regs beta = radix w)
    (hhalf : y.regs half = w / 2) (hF : y.regs frontier = f)
    (hfit : Fits w (f + alloc n (Nat.log 2 S + 1))) :
    ∃ z, ExecWithin w writeSol y z (n * (colTime m (Nat.log 2 S + 1) + 2) + 24) ∧
      z.regs res = f ∧
      VecAt w z.mem f (fun c : Fin n => (solVec st n).getD c.val 0) (z.regs frontier) ∧
      f ≤ z.regs frontier ∧ z.regs frontier ≤ f + alloc n (Nat.log 2 S + 1) ∧
      (∀ a < f, z.mem a = y.mem a) ∧
      ∀ q : Fin 87, 57 ≤ q.val → q ∉ colRegs → q ∉ solRegs → z.regs q = y.regs q := by
  have hPdf : Pd < f := hdet.lt
  have hnE : n ≤ n * colAlloc (Nat.log 2 S + 1) :=
    Nat.le_mul_of_pos_right _ (by unfold colAlloc; omega)
  unfold alloc at hfit ⊢
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 1 + n) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 1 + n + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 1 + n + 2 + 2) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 1 + n + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 1 + n + 2 + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (f + 1 + n + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₈ : Fits w (f + 1 + n + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₉ : Fits w (f + 1 + n + 2 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₁₀ : Fits w (Pd + 1) := hfit.of_le (by omega)
  have hsgnv : y.mem Pd = if st.pivotDet < 0 then 1 else 0 := by
    rw [hym Pd hPdf]; exact hdet.1
  unfold writeSol
  wram_exec [hF, hnc, hone, htwo, hzero, hpdet, hsgnv]
  refine WP.name fun x₂ hx₂ => ?_
  have hZ₂ : x₂.mem (f + 1 + n) = f + 1 + n + 2 ∧ x₂.mem (f + 1 + n + 1) = f + 1 + n + 4 ∧
      x₂.mem (f + 1 + n + 2) = 0 ∧ x₂.mem (f + 1 + n + 3) = 0 ∧
      x₂.mem (f + 1 + n + 4) = 1 ∧ x₂.mem (f + 1 + n + 5) = 1 := by
    subst hx₂; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp
  obtain ⟨z₀, z₁, z₂, z₃, z₄, z₅⟩ := hZ₂
  have hm₂ : ∀ a < f, x₂.mem a = y.mem a := fun a ha => by subst hx₂; wram_simp
  have hx₂f : x₂.mem f = n := by subst hx₂; wram_simp
  have hx₂F : x₂.regs frontier = f + 1 + n + 6 := by subst hx₂; wram_simp
  have hx₂cc : x₂.regs cc = 0 := by subst hx₂; wram_simp
  have g : ∀ j : Fin 87, j ∉ colRegs → j ∉ solRegs → x₂.regs j = y.regs j := by
    intro j h₁ h₂
    simp only [colRegs, solRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h₁ h₂
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := h₁
    obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := h₂
    subst hx₂; wram_simp
  have e₁ : x₂.regs sgn = if st.pivotDet < 0 then 1 else 0 := by subst hx₂; wram_simp
  have e₂ : x₂.regs dpos = Pd + 1 := by subst hx₂; wram_simp
  have e₃ : x₂.regs vbase = f + 1 := by subst hx₂; wram_simp
  have e₄ : x₂.regs zr = f + 1 + n := by subst hx₂; wram_simp
  have e₅ : x₂.regs res = f := by subst hx₂; wram_simp
  have hI₂ : ColInv w st n f (colAlloc (Nat.log 2 S + 1)) M₀ x₂ (x₂.regs cc) x₂ := by
    rw [hx₂cc]
    refine ⟨fun _ _ _ => rfl, by omega, by omega, fun a ha => by rw [hm₂ a ha, hym a ha], hx₂f,
      ?_, fun c' hc' => absurd hc' (by omega)⟩
    rw [hx₂F]
    exact ratAbove_zero hw z₀ z₁ z₂ z₃ z₄ z₅ le_rfl
  obtain ⟨y₂, hy₂, hI₂', -⟩ := ExecWithin.loop_count (index := cc) (limit := nc) (N := n)
    (T := colTime m (Nat.log 2 S + 1)) (body := colBody)
    (fun c y => ColInv w st n f (colAlloc (Nat.log 2 S + 1)) M₀ x₂ c y)
    (fun y hy => (hy.1 nc (by decide) (by decide)).trans ((g nc (by decide) (by decide)).trans hnc))
    (fun y hy hc => col_step hw hT hdet hR hC rfl hlen hkm hrow hm hn hdet0 hS hdetS
      ((g kk (by decide) (by decide)).trans hkk) ((g pcol (by decide) (by decide)).trans hpcol)
      ((g prow (by decide) (by decide)).trans hprow)
      ((g tbase (by decide) (by decide)).trans htbase)
      ((g nc1 (by decide) (by decide)).trans hnc1) ((g nc (by decide) (by decide)).trans hnc)
      ((g one (by decide) (by decide)).trans hone) e₁ e₂ e₃ e₄
      ((g beta (by decide) (by decide)).trans hbeta) ((g half (by decide) (by decide)).trans hhalf)
      (hfit.of_le (by omega)) y hy hc)
    (by rw [hx₂cc]; omega) hI₂
  rw [hx₂cc, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hfz, hF₁, hF₂, hM₂, hf₂', -, hdone⟩ := hI₂'
  refine ⟨by omega, by rw [hfz res (by decide) (by decide)]; exact e₅,
    ⟨by omega, hf₂', fun c => ?_⟩, by omega, by omega, fun a ha => by rw [hM₂ a ha, hym a ha],
    fun q hq h₁ h₂ => ?_⟩
  · dsimp only
    rw [solVec_getD st c.2]
    exact (hdone c c.2).2.2.2
  · rw [hfz q hq h₁, g q h₁ h₂]

/-- **The end of `ratSolve` on the word RAM.** Let `st` be a state of the elimination at `pst`
below the frontier `f`, with an `m × (n + 1)` table, a nonzero pivot determinant, pivot rows
below `m`, at most `m` pivots, and the last column and the pivot determinant bounded by `S` in
absolute value. With the radix in `beta` and `w / 2` in `half`, the program leaves in `flag` the
value `1` if the test `solConsistent st m n` of `ratSolve` succeeds and `0` otherwise; on
success, it writes the solution vector `solVec st n` at `f` (`VecAt`, pointer in `res`), whose
entry `c` is `Rat.divInt e_pn Δ` for the pivot pair `(p, c)` and `0` for a non-pivot column. It
runs within `time m n K` instructions and `alloc n K` cells, for `K = log₂ S + 1`. Memory below
`f`, the radix, `half` and `pst` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 87) {st : BareissState} {m n S f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hst : BareissStateAt w x.mem (x.regs pst) st f)
    (hm : st.table.numRows = m) (hn : st.table.numCols = n + 1) (hdet0 : st.pivotDet ≠ 0)
    (hrow : ∀ p ∈ st.pivotRows, p < m) (hkm : st.pivotRows.length ≤ m)
    (hS : ∀ i < m, (st.table.entry i n).natAbs ≤ S) (hdetS : st.pivotDet.natAbs ≤ S)
    (hfit : Fits w (f + alloc n (Nat.log 2 S + 1))) :
    ∃ y, ExecWithin w program x y (time m n (Nat.log 2 S + 1)) ∧
      y.regs flag = (if solConsistent st m n then 1 else 0) ∧
      (solConsistent st m n = true → y.regs res = f ∧
        VecAt w y.mem f (fun c : Fin n => (solVec st n).getD c.val 0) (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n (Nat.log 2 S + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pst = x.regs pst := by
  obtain ⟨q, hq⟩ : ∃ q, x.regs pst = q := ⟨_, rfl⟩
  rw [hq] at hst ⊢
  obtain ⟨hq6, hT, hdet, hk, hlen, hR, hC, hFl⟩ := hst
  obtain ⟨tA, htA⟩ : ∃ a, x.mem q = a := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ a, x.mem (q + 1) = a := ⟨_, rfl⟩
  obtain ⟨pR, hpR⟩ : ∃ a, x.mem (q + 3) = a := ⟨_, rfl⟩
  obtain ⟨pC, hpC⟩ : ∃ a, x.mem (q + 4) = a := ⟨_, rfl⟩
  obtain ⟨pF, hpF⟩ : ∃ a, x.mem (q + 5) = a := ⟨_, rfl⟩
  rw [htA] at hT
  rw [hPd] at hdet
  rw [hpR] at hR
  rw [hpC] at hC
  rw [hpF] at hFl
  have hT' := hT
  obtain ⟨-, hsz, hTm, hTn, -⟩ := hT'
  rw [hm, hn] at hsz
  rw [hm] at hTm
  rw [hn] at hTn
  have hk' : x.mem (q + 1 + 1) = st.pivotRows.length := hk
  have r₃ : x.mem (q + 1 + 1 + 1) = pR := hpR
  have r₄ : x.mem (q + 1 + 1 + 1 + 1) = pC := hpC
  have r₅ : x.mem (q + 1 + 1 + 1 + 1 + 1) = pF := hpF
  have hnE : n ≤ n * colAlloc (Nat.log 2 S + 1) :=
    Nat.le_mul_of_pos_right _ (by unfold colAlloc; omega)
  have hal : alloc n (Nat.log 2 S + 1) = n * colAlloc (Nat.log 2 S + 1) + n + 7 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfq₁ : Fits w (q + 1) := hfit.of_le (by omega)
  have hfq₂ : Fits w (q + 1 + 1) := hfit.of_le (by omega)
  have hfq₃ : Fits w (q + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfq₄ : Fits w (q + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfq₅ : Fits w (q + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hft₁ : Fits w (tA + 1) := hfit.of_le (by omega)
  have hft₂ : Fits w (tA + 2) := hfit.of_le (by omega)
  have hfn : Fits w (n + 1 - 1) := hfit.of_le (by omega)
  unfold program loadState
  wram_exec [hq, htA, hPd, hk', r₃, r₄, r₅, hTm, hTn]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have e : x₀.regs nr = m ∧ x₀.regs nc1 = n + 1 ∧ x₀.regs nc = n ∧ x₀.regs tbase = tA + 2 ∧
      x₀.regs pflag = pF ∧ x₀.regs one = 1 ∧ x₀.regs zero = 0 ∧ x₀.regs rr = 0 ∧
      x₀.regs flag = 1 := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hTm, hTn]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉⟩ := e
  have hI : ConsInv st n x₀ (x₀.regs rr) x₀ := ⟨rfl, fun _ _ _ _ _ => rfl, by rw [e₈, e₉]; rfl⟩
  obtain ⟨y₁, hy₁, hI₁, -⟩ := ExecWithin.loop_count (index := rr) (limit := nr) (N := m) (T := 13)
    (body := consBody) (fun r y => ConsInv st n x₀ r y)
    (fun y hy => (hy.2.1 nr (by decide) (by decide) (by decide) (by decide)).trans e₁)
    (fun y hy hr => cons_step hw hm hn (em₀ ▸ hT) (em₀ ▸ hFl) e₂ e₃ e₄ e₅ e₆ e₇
      (hfit.of_le (by omega)) y hy hr)
    (by rw [e₈]; omega) hI
  rw [e₈, Nat.sub_zero] at hy₁
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨hm₁, hr₁, hflag₁⟩ := hI₁
  have hsc : (List.range m).all (consPred st n) = solConsistent st m n := rfl
  rw [hsc] at hflag₁
  -- the registers after the consistency test
  have hreg : ∀ j : Fin 87, j ≠ rr → j ≠ addr → j ≠ tmp → j ≠ flag → y₁.regs j = x₀.regs j :=
    hr₁
  have k : y₁.regs zero = 0 ∧ y₁.regs frontier = f ∧ y₁.regs beta = radix w ∧
      y₁.regs half = w / 2 ∧ y₁.regs pst = q ∧ y₁.regs kk = st.pivotRows.length ∧
      y₁.regs pcol = pC ∧ y₁.regs prow = pR ∧ y₁.regs tbase = tA + 2 ∧ y₁.regs nc1 = n + 1 ∧
      y₁.regs nc = n ∧ y₁.regs one = 1 ∧ y₁.regs two = 2 ∧ y₁.regs pdet = Pd := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hreg _ (by decide) (by decide) (by decide) (by decide)]; subst hx₀;
       wram_simp [hq, htA, hPd, hk', r₃, r₄, r₅, hTm, hTn, hf, hbeta, hhalf])
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, k₁₁, k₁₂, k₁₃, k₁₄⟩ := k
  have hal' : time m n (Nat.log 2 S + 1) =
      15 * m + n * (colTime m (Nat.log 2 S + 1) + 2) + 50 := rfl
  have h15 : m * (13 + 2) = 15 * m := by ring
  by_cases hcons : solConsistent st m n = true
  · -- consistent: the solution vector
    have hfl1 : y₁.regs flag = 1 := by rw [hflag₁, hcons]; rfl
    wram_exec [hfl1, k₁]
    wram_call (writeSol_exec hw y₁ (st := st) (m := m) (S := S) (M₀ := x.mem) hT hdet hR hC hlen
      hkm hrow hm hn hdet0 hS hdetS (fun a _ => by rw [hm₁, em₀]) k₆ k₇ k₈ k₉ k₁₀ k₁₁ k₁₂ k₁
      k₁₃ k₁₄ k₃ k₄ k₂ hfit)
      with z ⟨hz₁, hz₂, hz₃, hz₄, hz₅, hz₆⟩
    have hz₇ : ∀ j : Fin 87, j = flag ∨ j = beta ∨ j = half ∨ j = pst →
        z.regs j = y₁.regs j := by
      rintro j (rfl | rfl | rfl | rfl) <;> exact hz₆ _ (by decide) (by decide) (by decide)
    refine ⟨by omega, by rw [hz₇ flag (Or.inl rfl), hfl1, hcons]; rfl, fun _ => ⟨hz₁, hz₂⟩,
      hz₃, hz₄, fun a ha => by rw [hz₅ a ha, hm₁, em₀],
      by rw [hz₇ beta (Or.inr (Or.inl rfl)), k₃],
      by rw [hz₇ half (Or.inr (Or.inr (Or.inl rfl))), k₄],
      by rw [hz₇ pst (Or.inr (Or.inr (Or.inr rfl))), k₅]⟩
  · -- inconsistent: the flag `0`
    simp only [Bool.not_eq_true] at hcons
    have hfl0 : y₁.regs flag = 0 := by rw [hflag₁, hcons]; rfl
    wram_exec [hfl0, k₁, k₂]
    refine ⟨?_, fun h => absurd h (by rw [hcons]; decide), ?_, ?_, fun a ha => ?_, ?_, ?_, ?_⟩
    · wram_simp [hfl0]
      rw [hcons]
      rfl
    · wram_simp [k₂]
      exact le_rfl
    · wram_simp [k₂]
      omega
    · wram_simp [hm₁, em₀]
    · wram_simp [k₃]
    · wram_simp [k₄]
    · wram_simp [k₅]

/-- **The end of `ratSolve` on renamed registers.** `RatSolveTail.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 87 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {st : BareissState} {m n S f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hst : BareissStateAt w x.mem (x.regs (g pst)) st f)
    (hm : st.table.numRows = m) (hn : st.table.numCols = n + 1) (hdet0 : st.pivotDet ≠ 0)
    (hrow : ∀ p ∈ st.pivotRows, p < m) (hkm : st.pivotRows.length ≤ m)
    (hS : ∀ i < m, (st.table.entry i n).natAbs ≤ S) (hdetS : st.pivotDet.natAbs ≤ S)
    (hfit : Fits w (f + alloc n (Nat.log 2 S + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time m n (Nat.log 2 S + 1)) ∧
      y.regs (g flag) = (if solConsistent st m n then 1 else 0) ∧
      (solConsistent st m n = true → y.regs (g res) = f ∧
        VecAt w y.mem f (fun c : Fin n => (solVec st n).getD c.val 0) (y.regs (g frontier))) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc n (Nat.log 2 S + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pst) = x.regs (g pst) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hst hm hn hdet0 hrow hkm hS
      hdetS hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end RatSolveTail

/-! ### Solving a linear system on the word RAM -/

/-- `ratSolve` succeeds exactly when the consistency test does. -/
theorem ratSolve_isSome (sys : LinearSystemInput) :
    (ratSolve sys).solution.isSome =
      solConsistent (bareissElimCols (clearDenoms (augmentRatTable sys.matrix sys.rhs))
        sys.matrix.numCols) sys.matrix.numRows sys.matrix.numCols := by
  rw [ratSolve_solution]
  cases solConsistent (bareissElimCols (clearDenoms (augmentRatTable sys.matrix sys.rhs))
    sys.matrix.numCols) sys.matrix.numRows sys.matrix.numCols <;> rfl

/-- A solution of `ratSolve` is the solution vector of the elimination state. -/
theorem ratSolve_eq_some {sys : LinearSystemInput} {sol : List ℚ}
    (h : (ratSolve sys).solution = some sol) :
    solConsistent (bareissElimCols (clearDenoms (augmentRatTable sys.matrix sys.rhs))
        sys.matrix.numCols) sys.matrix.numRows sys.matrix.numCols = true ∧
      sol = solVec (bareissElimCols (clearDenoms (augmentRatTable sys.matrix sys.rhs))
        sys.matrix.numCols) sys.matrix.numCols := by
  rw [ratSolve_solution] at h
  split_ifs at h with hc
  · exact ⟨hc, (Option.some.inj h).symm⟩

namespace RatSolveW

/-- The table `A` of `AugmentW` (bank register `AugmentW.pa`). -/
abbrev augPa : Fin 124 := 7
/-- The vector `b` of `AugmentW` (bank register `AugmentW.pb`). -/
abbrev augPb : Fin 124 := 8
/-- The frontier of `AugmentW` (bank register `AugmentW.frontier`). -/
abbrev augFrontier : Fin 124 := 9
/-- The result of `AugmentW` (bank register `AugmentW.res`). -/
abbrev augRes : Fin 124 := 10
/-- The rational table of `ClearDenomsW` (bank register `ClearDenomsW.pm`). -/
abbrev cdPm : Fin 124 := 36
/-- The radix of `ClearDenomsW` (bank register `ClearDenomsW.beta`). -/
abbrev cdBeta : Fin 124 := 37
/-- The half width of `ClearDenomsW` (bank register `ClearDenomsW.half`). -/
abbrev cdHalf : Fin 124 := 38
/-- The frontier of `ClearDenomsW` (bank register `ClearDenomsW.frontier`). -/
abbrev cdFrontier : Fin 124 := 39
/-- The result of `ClearDenomsW` (bank register `ClearDenomsW.res`). -/
abbrev cdRes : Fin 124 := 40
/-- The state of `RatSolveTail` (bank register `RatSolveTail.pst`). -/
abbrev tlPst : Fin 124 := 57
/-- The radix of `RatSolveTail` (bank register `RatSolveTail.beta`). -/
abbrev tlBeta : Fin 124 := 58
/-- The half width of `RatSolveTail` (bank register `RatSolveTail.half`). -/
abbrev tlHalf : Fin 124 := 59
/-- The frontier of `RatSolveTail` (bank register `RatSolveTail.frontier`). -/
abbrev tlFrontier : Fin 124 := 60
/-- The solution vector of `RatSolveTail` (bank register `RatSolveTail.res`). -/
abbrev tlRes : Fin 124 := 61
/-- The flag of `RatSolveTail` (bank register `RatSolveTail.flag`). -/
abbrev tlFlag : Fin 124 := 62
/-- The integer table of `BareissElimColsW` (bank register `BareissElimColsW.ptab`). -/
abbrev bePtab : Fin 124 := 95
/-- The number of columns to eliminate (bank register `BareissElimColsW.lim`). -/
abbrev beLim : Fin 124 := 96
/-- The radix of `BareissElimColsW` (bank register `BareissElimColsW.beta`). -/
abbrev beBeta : Fin 124 := 97
/-- The half width of `BareissElimColsW` (bank register `BareissElimColsW.half`). -/
abbrev beHalf : Fin 124 := 98
/-- The frontier of `BareissElimColsW` (bank register `BareissElimColsW.frontier`). -/
abbrev beFrontier : Fin 124 := 99
/-- The final state of `BareissElimColsW` (bank register `BareissElimColsW.res`). -/
abbrev beRes : Fin 124 := 100
/-- The address of the rational table `A` (preserved). -/
abbrev pa : Fin 124 := 111
/-- The address of the vector `b` (preserved). -/
abbrev pb : Fin 124 := 112
/-- The radix (preserved). -/
abbrev beta : Fin 124 := 113
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 124 := 114
/-- The frontier. -/
abbrev frontier : Fin 124 := 115
/-- The result: the address of the solution vector, when there is one. -/
abbrev res : Fin 124 := 116
/-- The flag: `1` if the system has a solution, `0` otherwise. -/
abbrev flag : Fin 124 := 117
/-- The address of the augmented table. -/
abbrev taug : Fin 124 := 118
/-- The address of the integer table. -/
abbrev tint : Fin 124 := 119
/-- Constant one. -/
abbrev one : Fin 124 := 120
/-- Address scratch. -/
abbrev addr : Fin 124 := 121
/-- The number of columns `n` of `A`. -/
abbrev ncols : Fin 124 := 122
/-- The address of the final elimination state. -/
abbrev qst : Fin 124 := 123

/-- **Solving `A x = b` exactly** (`ratSolve`): the augmented table (`AugmentW`), its denominators
cleared (`ClearDenomsW`), Bareiss–Jordan elimination over the `n` columns of `A`
(`BareissElimColsW`), and the consistency test and the solution (`RatSolveTail`), each in the bank
`0, …, 110`. -/
def program : Code .standard 124 := ram[
  augPa ← pa; augPb ← pb; augFrontier ← frontier;
  ⟪AugmentW.program.rename (natBank (by norm_num))⟫;
  taug ← augRes; frontier ← augFrontier;
  cdPm ← taug; cdBeta ← beta; cdHalf ← half; cdFrontier ← frontier;
  ⟪ClearDenomsW.program.rename (natBank (by norm_num))⟫;
  tint ← cdRes; frontier ← cdFrontier;
  one ← #1; addr ← pa + one; ncols ← *addr;
  bePtab ← tint; beLim ← ncols; beBeta ← beta; beHalf ← half; beFrontier ← frontier;
  ⟪BareissElimColsW.program.rename (natBank (by norm_num))⟫;
  qst ← beRes; frontier ← beFrontier;
  tlPst ← qst; tlBeta ← beta; tlHalf ← half; tlFrontier ← frontier;
  ⟪RatSolveTail.program.rename (natBank (by norm_num))⟫;
  flag ← tlFlag; res ← tlRes; frontier ← tlFrontier ]

/-- The instruction bound, for an `m × n` system with numerators and denominators at most `2 ^ b`
and the bit length `K = log₂ (stageEntryBound m (n + 1) (2 ^ ((n + 2) b))) + 1` of the entries of
the elimination. -/
def time (m n b K : ℕ) : ℕ :=
  AugmentW.time m n + ClearDenomsW.time m (n + 1) b + BareissElimColsW.time m (n + 1) n K +
    RatSolveTail.time m n K + 40

/-- The cells allocated at the frontier. -/
def alloc (m n b K : ℕ) : ℕ :=
  AugmentW.alloc m n + ClearDenomsW.alloc m (n + 1) b + BareissElimColsW.alloc m (n + 1) n K +
    RatSolveTail.alloc n K

/-- **Solving a linear system on the word RAM.** For the rational table `A = sys.matrix` at `pa`
and a vector holding `b i = sys.rhs.getD i 0` for its `m` rows at `pb`, below the frontier `f`,
with numerators and denominators at most `2 ^ b` (the hypotheses of `ratSolve_entry_bounds`), the
radix in `beta` and `w / 2` in `half`, the program leaves in `flag` the value `1` if
`ratSolve sys` returns a solution and `0` otherwise (`flag_eq_one_iff`), and when there is a
solution `sol` it writes it as a vector at the address in `res`, at or above `f`. It runs within
`time m n b K` instructions and `alloc m n b K` cells, for
`K = log₂ (stageEntryBound m (n + 1) (2 ^ ((n + 2) b))) + 1`. Memory below `f`, the radix, `half`,
`pa` and `pb` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 124) {sys : LinearSystemInput} {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hA : RatTableAt w x.mem (x.regs pa) sys.matrix f)
    (hb : VecAt w x.mem (x.regs pb) (fun i : Fin sys.matrix.numRows => sys.rhs.getD i.val 0) f)
    (hbA : ∀ i : Fin sys.matrix.numRows, ∀ j : Fin sys.matrix.numCols,
      (sys.matrix.toMatrix i j).num.natAbs ≤ 2 ^ b ∧ (sys.matrix.toMatrix i j).den ≤ 2 ^ b)
    (hb_rhs : ∀ i : Fin sys.matrix.numRows,
      (sys.rhs.getD i.val 0).num.natAbs ≤ 2 ^ b ∧ (sys.rhs.getD i.val 0).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc sys.matrix.numRows sys.matrix.numCols b
      (Nat.log 2 (stageEntryBound sys.matrix.numRows (sys.matrix.numCols + 1)
        (2 ^ ((sys.matrix.numCols + 2) * b))) + 1))) :
    ∃ y, ExecWithin w program x y (time sys.matrix.numRows sys.matrix.numCols b
        (Nat.log 2 (stageEntryBound sys.matrix.numRows (sys.matrix.numCols + 1)
          (2 ^ ((sys.matrix.numCols + 2) * b))) + 1)) ∧
      y.regs flag = (if (ratSolve sys).solution.isSome then 1 else 0) ∧
      (∀ sol, (ratSolve sys).solution = some sol → sol.length = sys.matrix.numCols ∧
        f ≤ y.regs res ∧
        VecAt w y.mem (y.regs res) (fun j : Fin sys.matrix.numCols => sol.getD j.val 0)
          (y.regs frontier)) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc sys.matrix.numRows sys.matrix.numCols b
        (Nat.log 2 (stageEntryBound sys.matrix.numRows (sys.matrix.numCols + 1)
          (2 ^ ((sys.matrix.numCols + 2) * b))) + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pa = x.regs pa ∧
      y.regs pb = x.regs pb := by
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hpA] at hA ⊢
  rw [hpB] at hb ⊢
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 (stageEntryBound sys.matrix.numRows (sys.matrix.numCols + 1)
      (2 ^ ((sys.matrix.numCols + 2) * b))) + 1 = K := ⟨_, rfl⟩
  rw [hK] at hfit ⊢
  -- the mathematics of the elimination
  have hBaug : ∀ i < (augmentRatTable sys.matrix sys.rhs).numRows,
      ∀ j < (augmentRatTable sys.matrix sys.rhs).numCols,
      ((augmentRatTable sys.matrix sys.rhs).entry i j).num.natAbs ≤ 2 ^ b ∧
        ((augmentRatTable sys.matrix sys.rhs).entry i j).den ≤ 2 ^ b := by
    intro i hi j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · rw [augmentRatTable_entry_lt sys.matrix sys.rhs hi hj']; exact hbA ⟨i, hi⟩ ⟨j, hj'⟩
    · rw [hj', augmentRatTable_entry_last sys.matrix sys.rhs hi]; exact hb_rhs ⟨i, hi⟩
  have hB : ∀ i : Fin (clearDenoms (augmentRatTable sys.matrix sys.rhs)).numRows,
      ∀ j : Fin (clearDenoms (augmentRatTable sys.matrix sys.rhs)).numCols,
      |(clearDenoms (augmentRatTable sys.matrix sys.rhs)).toMatrix i j| ≤
        ((2 ^ ((sys.matrix.numCols + 2) * b) : ℕ) : ℤ) :=
    clearDenoms_abs_le _ fun i j => hBaug i i.2 j j.2
  have hinv := bareissElimCols_inv (clearDenoms_wellFormed (augmentRatTable sys.matrix sys.rhs))
    (colLimit := sys.matrix.numCols) (by show sys.matrix.numCols ≤ sys.matrix.numCols + 1; omega)
  have hSK : Nat.log 2 (stageEntryBound (clearDenoms (augmentRatTable sys.matrix sys.rhs)).numRows
      (clearDenoms (augmentRatTable sys.matrix sys.rhs)).numCols
      (2 ^ ((sys.matrix.numCols + 2) * b))) + 1 = K := hK
  -- the costs, in the dimensions of the system
  have eT₁ : BareissElimColsW.time (clearDenoms (augmentRatTable sys.matrix sys.rhs)).numRows
      (clearDenoms (augmentRatTable sys.matrix sys.rhs)).numCols sys.matrix.numCols K =
      BareissElimColsW.time sys.matrix.numRows (sys.matrix.numCols + 1) sys.matrix.numCols K :=
    rfl
  have eA₁ : BareissElimColsW.alloc (clearDenoms (augmentRatTable sys.matrix sys.rhs)).numRows
      (clearDenoms (augmentRatTable sys.matrix sys.rhs)).numCols sys.matrix.numCols K =
      BareissElimColsW.alloc sys.matrix.numRows (sys.matrix.numCols + 1) sys.matrix.numCols K :=
    rfl
  have eT₂ : ClearDenomsW.time (augmentRatTable sys.matrix sys.rhs).numRows
      (augmentRatTable sys.matrix sys.rhs).numCols b =
      ClearDenomsW.time sys.matrix.numRows (sys.matrix.numCols + 1) b := rfl
  have eA₂ : ClearDenomsW.alloc (augmentRatTable sys.matrix sys.rhs).numRows
      (augmentRatTable sys.matrix sys.rhs).numCols b =
      ClearDenomsW.alloc sys.matrix.numRows (sys.matrix.numCols + 1) b := rfl
  unfold alloc at hfit ⊢
  unfold time
  have hcn : x.mem (pA + 1) = sys.matrix.numCols := hA.2.2.2.1
  have hpA1 : pA + 1 < f := hA.lt
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfA : Fits w (pA + 1) := hfit.of_le (by omega)
  unfold program
  -- the augmented table
  wram_exec [hpA, hpB, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (AugmentW.exec (x₁.comap (natBank (k := 24) (n := 124) (by norm_num)))
    (A := sys.matrix) (b := sys.rhs) (f := f)
    (by show x₁.regs augFrontier = f; subst hx₁; wram_simp [hf])
    (by show RatTableAt w x₁.mem (x₁.regs augPa) _ f; rw [em₁]; subst hx₁; wram_simp [hpA]
        exact hA)
    (by show VecAt w x₁.mem (x₁.regs augPb) _ f; rw [em₁]; subst hx₁; wram_simp [hpB]
        exact hb)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hT₁, -, hhi₁, hmem₁, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs augRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs augFrontier = F := ⟨_, rfl⟩
  have hT₁' : RatTableAt w y₁.mem f (augmentRatTable sys.matrix sys.rhs) F₁ := hF₁ ▸ hT₁
  have hhi₁' : F₁ ≤ f + AugmentW.alloc sys.matrix.numRows sys.matrix.numCols := hF₁ ▸ hhi₁
  have hfF₁ : f < F₁ := by have := hT₁'.lt; omega
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 124, 111 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ (by omega))
  have k₁β : y₁.regs beta = radix w := by rw [g₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have k₁h : y₁.regs half = w / 2 := by rw [g₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  -- clearing the denominators
  wram_exec [hr₁, hF₁, k₁β, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (ClearDenomsW.exec hw (x₂.comap (natBank (k := 58) (n := 124) (by norm_num)))
    (M := augmentRatTable sys.matrix sys.rhs) (b := b) (f := F₁)
    (by show x₂.regs cdBeta = radix w; subst hx₂; wram_simp [k₁β])
    (by show x₂.regs cdHalf = w / 2; subst hx₂; wram_simp [k₁h])
    (by show x₂.regs cdFrontier = F₁; subst hx₂; wram_simp [hF₁])
    (by show RatTableAt w x₂.mem (x₂.regs cdPm) _ F₁; rw [em₂]; subst hx₂; wram_simp [hr₁]
        exact hT₁')
    hBaug (hfit.of_le (by rw [eA₂]; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hT₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs cdRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs cdFrontier = F := ⟨_, rfl⟩
  have hT₂' : IntTableAt w y₂.mem F₁ (clearDenoms (augmentRatTable sys.matrix sys.rhs)) F₂ :=
    hF₂ ▸ hT₂
  have hlo₂' : F₁ ≤ F₂ := hF₂ ▸ hlo₂
  have hhi₂' : F₂ ≤ F₁ + ClearDenomsW.alloc (augmentRatTable sys.matrix sys.rhs).numRows
      (augmentRatTable sys.matrix sys.rhs).numCols b := hF₂ ▸ hhi₂
  rw [eA₂] at hhi₂'
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 124, 111 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂β : y₂.regs beta = radix w := by rw [g₂ beta (by decide)]; subst hx₂; wram_simp [k₁β]
  have k₂h : y₂.regs half = w / 2 := by rw [g₂ half (by decide)]; subst hx₂; wram_simp [k₁h]
  have k₂a : y₂.regs pa = pA := by
    rw [g₂ pa (by decide)]; subst hx₂; wram_simp; rw [g₁ pa (by decide)]; subst hx₁
    wram_simp [hpA]
  have k₂one : y₂.mem (pA + 1) = sys.matrix.numCols := by
    rw [hm₂ _ (by omega), hm₁ _ (by omega), hcn]
  -- the elimination
  wram_exec [hr₂, hF₂, k₂β, k₂h, k₂a, k₂one]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (BareissElimColsW.exec hw (x₃.comap (natBank (k := 111) (n := 124) (by norm_num)))
    (T := clearDenoms (augmentRatTable sys.matrix sys.rhs)) (colLimit := sys.matrix.numCols)
    (B := 2 ^ ((sys.matrix.numCols + 2) * b)) (f := F₂)
    (by show sys.matrix.numCols ≤ sys.matrix.numCols + 1; omega) hB
    (by show x₃.regs beBeta = radix w; subst hx₃; wram_simp [k₂β])
    (by show x₃.regs beHalf = w / 2; subst hx₃; wram_simp [k₂h])
    (by show x₃.regs beFrontier = F₂; subst hx₃; wram_simp [hF₂])
    (by show x₃.regs beLim = sys.matrix.numCols; subst hx₃; wram_simp [k₂one])
    (by show IntTableAt w x₃.mem (x₃.regs bePtab) _ F₂; rw [em₃]; subst hx₃; wram_simp [hr₂]
        exact hT₂')
    (by rw [hSK, eA₁]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hst₃, hlo₃, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  obtain ⟨Q₃, hQ₃⟩ : ∃ q, y₃.regs beRes = q := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs beFrontier = F := ⟨_, rfl⟩
  have hst₃' : BareissStateAt w y₃.mem Q₃ (bareissElimCols
      (clearDenoms (augmentRatTable sys.matrix sys.rhs)) sys.matrix.numCols) F₃ :=
    hQ₃ ▸ hF₃ ▸ hst₃
  have hlo₃' : F₂ ≤ F₃ := hF₃ ▸ hlo₃
  have hhi₃' : F₃ ≤ F₂ + BareissElimColsW.alloc
      (clearDenoms (augmentRatTable sys.matrix sys.rhs)).numRows
      (clearDenoms (augmentRatTable sys.matrix sys.rhs)).numCols sys.matrix.numCols
      (Nat.log 2 (stageEntryBound (clearDenoms (augmentRatTable sys.matrix sys.rhs)).numRows
        (clearDenoms (augmentRatTable sys.matrix sys.rhs)).numCols
        (2 ^ ((sys.matrix.numCols + 2) * b))) + 1) := hF₃ ▸ hhi₃
  rw [hSK, eA₁] at hhi₃'
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 124, 111 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq =>
    hout₃ q (natBank_ne _ (by omega))
  have k₃β : y₃.regs beta = radix w := by rw [g₃ beta (by decide)]; subst hx₃; wram_simp [k₂β]
  have k₃h : y₃.regs half = w / 2 := by rw [g₃ half (by decide)]; subst hx₃; wram_simp [k₂h]
  -- the facts on the final state
  have hdm := hinv.dims
  have hS : ∀ i < sys.matrix.numRows,
      ((bareissElimCols (clearDenoms (augmentRatTable sys.matrix sys.rhs))
        sys.matrix.numCols).table.entry i sys.matrix.numCols).natAbs ≤
      stageEntryBound (clearDenoms (augmentRatTable sys.matrix sys.rhs)).numRows
        (clearDenoms (augmentRatTable sys.matrix sys.rhs)).numCols
        (2 ^ ((sys.matrix.numCols + 2) * b)) := fun i hi =>
    natAbs_entry_le hinv hB hi (by show sys.matrix.numCols < sys.matrix.numCols + 1; omega)
  have hdetS := natAbs_pivotDet_le hinv hB
  have hkm : (bareissElimCols (clearDenoms (augmentRatTable sys.matrix sys.rhs))
      sys.matrix.numCols).pivotRows.length ≤ sys.matrix.numRows :=
    (bareissInv_pivotRows_length_le hinv).trans (min_le_left _ _)
  -- the consistency test and the solution
  wram_exec [hQ₃, hF₃, k₃β, k₃h]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  wram_call (RatSolveTail.exec hw (x₄.comap (natBank (k := 87) (n := 124) (by norm_num)))
    (st := bareissElimCols (clearDenoms (augmentRatTable sys.matrix sys.rhs))
      sys.matrix.numCols) (m := sys.matrix.numRows) (n := sys.matrix.numCols)
    (f := F₃)
    (by show x₄.regs tlBeta = radix w; subst hx₄; wram_simp [k₃β])
    (by show x₄.regs tlHalf = w / 2; subst hx₄; wram_simp [k₃h])
    (by show x₄.regs tlFrontier = F₃; subst hx₄; wram_simp [hF₃])
    (by show BareissStateAt w x₄.mem (x₄.regs tlPst) _ F₃; rw [em₄]; subst hx₄; wram_simp [hQ₃]
        exact hst₃')
    hdm.1 hdm.2 hinv.pivotDet_ne_zero hinv.row_lt hkm hS hdetS
    (by rw [hSK]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hfl₄, hsol₄, hlo₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  rw [hSK] at hhi₄
  have hm₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  have g₄ : ∀ q : Fin 124, 111 ≤ q.val → y₄.regs q = x₄.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (by omega))
  have k₄ : y₄.regs beta = radix w ∧ y₄.regs half = w / 2 ∧ y₄.regs pa = pA ∧ y₄.regs pb = pB := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [g₄ _ (by decide)] <;> subst hx₄ <;> wram_simp
    · exact k₃β
    · exact k₃h
    · rw [g₃ pa (by decide)]; subst hx₃; wram_simp [k₂a]
    · rw [g₃ pb (by decide)]; subst hx₃; wram_simp; rw [g₂ pb (by decide)]; subst hx₂
      wram_simp; rw [g₁ pb (by decide)]; subst hx₁; wram_simp [hpB]
  obtain ⟨k₄β, k₄h, k₄a, k₄b⟩ := k₄
  have hmem : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by
    rw [hm₄ a (by omega), hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs tlFrontier = F := ⟨_, rfl⟩
  have hlo₄' : F₃ ≤ F₄ := hF₄ ▸ hlo₄
  have hhi₄' : F₄ ≤ F₃ + RatSolveTail.alloc sys.matrix.numCols K := hF₄ ▸ hhi₄
  have hfl₄' : y₄.regs tlFlag = if solConsistent (bareissElimCols
      (clearDenoms (augmentRatTable sys.matrix sys.rhs)) sys.matrix.numCols)
      sys.matrix.numRows sys.matrix.numCols then 1 else 0 := hfl₄
  have hsol₄' : solConsistent (bareissElimCols (clearDenoms (augmentRatTable sys.matrix sys.rhs))
      sys.matrix.numCols) sys.matrix.numRows sys.matrix.numCols = true →
      y₄.regs tlRes = F₃ ∧ VecAt w y₄.mem F₃ (fun c : Fin sys.matrix.numCols =>
        (solVec (bareissElimCols (clearDenoms (augmentRatTable sys.matrix sys.rhs))
          sys.matrix.numCols) sys.matrix.numCols).getD c.val 0) F₄ := by
    intro h; obtain ⟨h₁, h₂⟩ := hsol₄ h; exact ⟨h₁, hF₄ ▸ h₂⟩
  wram_exec [hF₄]
  refine ⟨by rw [eT₂, hSK, eT₁] at *; omega, ?_, fun sol hsol => ?_, by wram_simp; omega,
    by wram_simp; omega, fun a ha => by wram_simp; exact hmem a ha, by wram_simp [k₄β],
    by wram_simp [k₄h], by wram_simp [k₄a], by wram_simp [k₄b]⟩
  · wram_simp
    rw [hfl₄', ratSolve_isSome]
  · obtain ⟨hc, rfl⟩ := ratSolve_eq_some hsol
    obtain ⟨h₁, h₂⟩ := hsol₄' hc
    refine ⟨solVec_length _ _, ?_, ?_⟩
    · wram_simp
      rw [h₁]
      omega
    · wram_simp
      rw [h₁]
      exact h₂

/-- **The flag.** The flag of `RatSolveW.exec` is `1` exactly when `ratSolve` returns a
solution. -/
theorem flag_eq_one_iff {c : Bool} {v : ℕ} (h : v = if c then 1 else 0) : v = 1 ↔ c = true := by
  subst h
  cases c <;> simp

/-- **Solving a linear system on renamed registers.** `RatSolveW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 124 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {sys : LinearSystemInput} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hA : RatTableAt w x.mem (x.regs (g pa)) sys.matrix f)
    (hb : VecAt w x.mem (x.regs (g pb)) (fun i : Fin sys.matrix.numRows => sys.rhs.getD i.val 0) f)
    (hbA : ∀ i : Fin sys.matrix.numRows, ∀ j : Fin sys.matrix.numCols,
      (sys.matrix.toMatrix i j).num.natAbs ≤ 2 ^ b ∧ (sys.matrix.toMatrix i j).den ≤ 2 ^ b)
    (hb_rhs : ∀ i : Fin sys.matrix.numRows,
      (sys.rhs.getD i.val 0).num.natAbs ≤ 2 ^ b ∧ (sys.rhs.getD i.val 0).den ≤ 2 ^ b)
    (hfit : Fits w (f + alloc sys.matrix.numRows sys.matrix.numCols b
      (Nat.log 2 (stageEntryBound sys.matrix.numRows (sys.matrix.numCols + 1)
        (2 ^ ((sys.matrix.numCols + 2) * b))) + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time sys.matrix.numRows sys.matrix.numCols b
        (Nat.log 2 (stageEntryBound sys.matrix.numRows (sys.matrix.numCols + 1)
          (2 ^ ((sys.matrix.numCols + 2) * b))) + 1)) ∧
      y.regs (g flag) = (if (ratSolve sys).solution.isSome then 1 else 0) ∧
      (∀ sol, (ratSolve sys).solution = some sol → sol.length = sys.matrix.numCols ∧
        f ≤ y.regs (g res) ∧
        VecAt w y.mem (y.regs (g res)) (fun j : Fin sys.matrix.numCols => sol.getD j.val 0)
          (y.regs (g frontier))) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc sys.matrix.numRows sys.matrix.numCols b
        (Nat.log 2 (stageEntryBound sys.matrix.numRows (sys.matrix.numCols + 1)
          (2 ^ ((sys.matrix.numCols + 2) * b))) + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hA hb hbA hb_rhs hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end RatSolveW

end SingleExponentialLIP.WordRAM
