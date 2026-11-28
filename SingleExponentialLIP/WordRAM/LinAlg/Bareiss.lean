import SingleExponentialLIP.WordRAM.Bignum.IntDiv
import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
import CslibFrontier.Computability.WordRAM.Copy

/-!
# Bareiss–Jordan elimination on the word RAM

cslib-frontier's executable and verified Bareiss–Jordan elimination over `ℤ`
(`Cslib.LinearAlgebra.bareissStep` and `Cslib.LinearAlgebra.bareissElimCols` in
`CslibFrontier/Algorithms/LinearAlgebra/BareissElimination.lean`) is implemented here on the word
RAM, with the multi-word integer routines of `Bignum/Int.lean` and `Bignum/IntDiv.lean`. The
programs compute exactly these functions, so the correctness of the elimination
(`bareissElimCols_inv`: agreement with `Matrix.bareissMatrix`, exactness of every division,
echelon zeros, pivot determinants) and its Hadamard-type entry bounds (`bareissInv_entry_bound`,
`size_stageEntryBound_le`) carry over. Fraction-free elimination is the exact linear algebra
behind Lemma 1 of the paper (coordinate bounds: echelon, image and kernel bases in polynomial bit
time, with entry heights bounded through minors); this file realizes the elimination on the word
RAM with explicit instruction and memory bounds, and proves no numbered lemma of the paper.

## Representation

* `WordsAt m p l f`: the word array `l` at `p`.
* `IntTableAt w m p T f`: the numbers of rows and columns at `p` and `p + 1`, and at
  `p + 2 + (i * numCols + j)` a pointer to the integer `T.entry i j` (`IntAt`); the table is
  rectangular (`T.WellFormed`).
* `IntMatTableAt w m p M f`: an integer matrix `M` as an `IntTableAt` table with its dimensions
  and entries (the representation of integer matrices in `WordRAM/OracleContracts.lean` and
  `WordRAM/IO.lean`).
* `BareissStateAt w m q st f`: the cells `q, …, q + 5` hold pointers to the table and to the pivot
  determinant, the number `k` of pivots, and pointers to word arrays of the `k` pivot rows, of
  the `k` pivot columns, and of one flag per row (`pivotFlags`, `1` exactly on pivot rows), so that
  the test `st.pivotRows.contains r` of `findPivotRow` is a single load.

Each predicate keeps all its cells below `f`. The frame lemmas `*.mono_mem` and `*.mono` hold,
and the representation determines the mathematical state (`IntAt.unique`, `WordsAt.unique`,
`IntTableAt.unique`, `BareissStateAt.unique`).

## Programs

* `BareissEntry.program` (57 registers): `(a b - c d) / e` with `IntMul`, `IntMul`, `IntSub` and
  `IntDivExact` (the program `IntDiv.program`), run in the bank `0, …, 44`.
* `BareissStepW.program` (95 registers; `BareissEntry` in the bank `0, …, 56`, cslib-frontier's
  `ArrayCopy` in `0, …, 6`): `bareissStep st c`. It loads the state, and searches the first row `p`
  whose flag is `0` and whose entry in column `c` has a nonzero digit count (`search`). If there
  is none, the result is the input state. Otherwise it writes the header of the new table at the
  frontier `f`; for every entry `(i, j)` the new pointer: the old pointer of `e_pj` for `i = p`,
  and otherwise a fresh integer `(e_pc e_ij - e_ic e_pj) / Δ` (`BareissEntry`, exact by
  `pivotDet_dvd_numerator`); and finally the new state record (`record`): the pointer of `e_pc`
  as the new pivot determinant, and copies of the pivot arrays and of the flags, extended by `p`,
  by `c`, and by the flag of `p`.
* `BareissElimColsW.program` (111 registers; `BareissStepW` in the bank `0, …, 94`): the initial
  state `bareissInit T` at the frontier (the integer `1`, empty pivot arrays, and `m` zero flags
  written by `zeroFill`), then `BareissStepW` on the columns `0, …, colLimit - 1`.

## Costs

For an `m × n` table whose entries are bounded by `B`, put `S = stageEntryBound m n B` and
`K = log₂ S + 1`. Every entry and the pivot determinant of every intermediate state are bounded
by `S` (`bareissInv_entry_bound`), so in a step the products have at most `2 L` digits and the
numerators of the exact divisions at most `2 L + 1`, for the digit count `L ≤ K` of `S`
(`digitLen_numerator_le`). One entry costs at most `BareissEntry.time K = 700 (K + 1)²`
instructions and `BareissEntry.alloc K = 25 (K + 1)²` cells, a step at most
`BareissStepW.time m n K = m n (700 (K + 1)² + 22) + 50 m + 100` instructions and
`BareissStepW.alloc m n K = m n (25 (K + 1)² + 1) + 3 m + 10` cells, and the elimination of
`colLimit ≤ n` columns at most
`BareissElimColsW.time m n colLimit K = colLimit (BareissStepW.time m n K + 10) + 4 m + 40`
instructions and `BareissElimColsW.alloc m n colLimit K = colLimit BareissStepW.alloc m n K +
m + 9` cells. The word size enters only through `2 ≤ w` and the single `Fits` hypothesis on the
largest address.

## Main results

* `BareissEntry.exec`: one new entry.
* `BareissStepW.exec`, `BareissStepW.exec_rename`: one step, under `BareissInv T c st`.
* `BareissElimColsW.exec`, `BareissElimColsW.exec_rename`: elimination over `colLimit` columns.
* `pivotDet_dvd_numerator`, `natAbs_entry_le`, `natAbs_pivotDet_le`: exactness of the divisions
  and entry bounds, from `BareissInv`.
* `BareissStateAt.unique`, `BareissStateAt.mono_mem`, `IntTableAt.mono_mem`: the representation.

## Implementation notes

All new data lie in `[f, frontier)` and nothing below `f` is written. A step that finds a pivot
leaves in `res` the address of the new state record, which follows the new table and its entries
in `[f, frontier)`; a step that finds none leaves the input address in `res` and writes nothing.
The new table reuses the integers of the pivot row and the pivot of the old table, which lie
below `f` and are never modified.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

/-! ### Representation -/

/-- A word array at `p`: the cell `p + a` holds the `a`-th element of `l`, and all cells lie below
`f`. -/
def WordsAt (m : ℕ → ℕ) (p : ℕ) (l : List ℕ) (f : ℕ) : Prop :=
  p + l.length ≤ f ∧ ∀ a < l.length, m (p + a) = l.getD a 0

/-- An integer table at `p`: the cells `p` and `p + 1` hold the numbers of rows and columns, the
cell `p + 2 + (i * numCols + j)` holds a pointer to the integer `T.entry i j` (row-major), the
table is rectangular, and all cells lie below `f`. -/
def IntTableAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (T : IntTable) (f : ℕ) : Prop :=
  T.WellFormed ∧ p + 2 + T.numRows * T.numCols ≤ f ∧ m p = T.numRows ∧ m (p + 1) = T.numCols ∧
    ∀ i < T.numRows, ∀ j < T.numCols, IntAt w m (m (p + 2 + (i * T.numCols + j))) (T.entry i j) f

/-- An integer matrix `M` at `p`: an integer table (`IntTableAt`) with the dimensions and the
entries of `M`, all cells below `f`. It is the representation of integer matrices both in the
oracle contracts (`WordRAM/OracleContracts.lean`) and in the input and output conventions
(`WordRAM/IO.lean`). -/
def IntMatTableAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ)
    (f : ℕ) : Prop :=
  ∃ T : IntTable, IntTableAt w m p T f ∧ T.numRows = k ∧ T.numCols = l ∧
    ∀ (i : Fin k) (j : Fin l), T.entry i j = M i j

/-- The pivot-row flags of a state: one cell per row of its table, `1` for a pivot row and `0`
otherwise. -/
def pivotFlags (st : BareissState) : List ℕ :=
  (List.range st.table.numRows).map fun r => if r ∈ st.pivotRows then 1 else 0

/-- A state of Bareiss–Jordan elimination at `q`: the cells `q, …, q + 5` hold a pointer to the
table, a pointer to the pivot determinant, the number of pivots, and pointers to the word arrays
of the pivot rows, of the pivot columns and of the pivot-row flags (`pivotFlags`), all below
`f`. -/
def BareissStateAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) (st : BareissState) (f : ℕ) : Prop :=
  q + 6 ≤ f ∧ IntTableAt w m (m q) st.table f ∧ IntAt w m (m (q + 1)) st.pivotDet f ∧
    m (q + 2) = st.pivotRows.length ∧ st.pivotCols.length = st.pivotRows.length ∧
    WordsAt m (m (q + 3)) st.pivotRows f ∧ WordsAt m (m (q + 4)) st.pivotCols f ∧
    WordsAt m (m (q + 5)) (pivotFlags st) f

section Frame

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

/-- An integer at `p` depends only on the cells in `[p, f)`. -/
theorem IntAt.frame {p : ℕ} {z : ℤ} (h : IntAt w m p z f)
    (hm : ∀ a, p ≤ a → a < f → m' a = m a) : IntAt w m' p z f := by
  obtain ⟨hs, hH, hE⟩ := h
  have hE' := hE
  unfold blockEnd at hE'
  refine ⟨by rw [hm p le_rfl (by omega), hs], ?_, hE⟩
  exact hH.of_eqOn fun a ha hb => hm a (by omega) (lt_of_lt_of_le hb hE)

/-- **Frame.** A word array below `f` stays valid when memory below `f` is unchanged. -/
theorem WordsAt.mono_mem {p : ℕ} {l : List ℕ} (h : WordsAt m p l f)
    (hm : ∀ a < f, m' a = m a) : WordsAt m' p l f :=
  ⟨h.1, fun a ha => by rw [hm (p + a) (by have := h.1; omega), h.2 a ha]⟩

/-- Raising the bound keeps a word array valid. -/
theorem WordsAt.mono {p : ℕ} {l : List ℕ} {f' : ℕ} (h : WordsAt m p l f) (hf : f ≤ f') :
    WordsAt m p l f' :=
  ⟨h.1.trans hf, h.2⟩

/-- The two header cells of a table lie below `f`. -/
theorem IntTableAt.lt {p : ℕ} {T : IntTable} (h : IntTableAt w m p T f) : p + 1 < f := by
  have := h.2.1
  omega

/-- **Frame.** A table below `f` stays valid when memory below `f` is unchanged. -/
theorem IntTableAt.mono_mem {p : ℕ} {T : IntTable} (h : IntTableAt w m p T f)
    (hm : ∀ a < f, m' a = m a) : IntTableAt w m' p T f := by
  obtain ⟨hT, hp, hr, hc, he⟩ := h
  refine ⟨hT, hp, by rw [hm p (by omega), hr], by rw [hm (p + 1) (by omega), hc],
    fun i hi j hj => ?_⟩
  have hidx : i * T.numCols + j < T.numRows * T.numCols := by
    have : i * T.numCols + j < (i + 1) * T.numCols := by rw [Nat.succ_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hi)
  rw [hm _ (by omega)]
  exact (he i hi j hj).mono_mem hm

/-- Raising the bound keeps a table valid. -/
theorem IntTableAt.mono {p : ℕ} {T : IntTable} {f' : ℕ} (h : IntTableAt w m p T f)
    (hf : f ≤ f') : IntTableAt w m p T f' :=
  ⟨h.1, h.2.1.trans hf, h.2.2.1, h.2.2.2.1, fun i hi j hj => (h.2.2.2.2 i hi j hj).mono hf⟩

/-- **Frame.** An integer matrix below `f` stays valid when memory below `f` is unchanged. -/
theorem IntMatTableAt.mono_mem {p k l : ℕ} {M : Matrix (Fin k) (Fin l) ℤ}
    (h : IntMatTableAt w m p M f) (hm : ∀ a < f, m' a = m a) : IntMatTableAt w m' p M f := by
  obtain ⟨T, hT, hk, hl, hM⟩ := h
  exact ⟨T, hT.mono_mem hm, hk, hl, hM⟩

/-- Raising the bound keeps an integer matrix valid. -/
theorem IntMatTableAt.mono {p k l : ℕ} {M : Matrix (Fin k) (Fin l) ℤ} {f' : ℕ}
    (h : IntMatTableAt w m p M f) (hf : f ≤ f') : IntMatTableAt w m p M f' := by
  obtain ⟨T, hT, hk, hl, hM⟩ := h
  exact ⟨T, hT.mono hf, hk, hl, hM⟩

/-- **Frame.** A state below `f` stays valid when memory below `f` is unchanged. -/
theorem BareissStateAt.mono_mem {q : ℕ} {st : BareissState} (h : BareissStateAt w m q st f)
    (hm : ∀ a < f, m' a = m a) : BareissStateAt w m' q st f := by
  obtain ⟨hq, hT, hd, hk, hlen, hr, hc, hfl⟩ := h
  refine ⟨hq, ?_, ?_, by rw [hm (q + 2) (by omega), hk], hlen, ?_, ?_, ?_⟩
  · rw [hm q (by omega)]; exact hT.mono_mem hm
  · rw [hm (q + 1) (by omega)]; exact hd.mono_mem hm
  · rw [hm (q + 3) (by omega)]; exact hr.mono_mem hm
  · rw [hm (q + 4) (by omega)]; exact hc.mono_mem hm
  · rw [hm (q + 5) (by omega)]; exact hfl.mono_mem hm

/-- Raising the bound keeps a state valid. -/
theorem BareissStateAt.mono {q : ℕ} {st : BareissState} {f' : ℕ}
    (h : BareissStateAt w m q st f) (hf : f ≤ f') : BareissStateAt w m q st f' :=
  ⟨h.1.trans hf, h.2.1.mono hf, h.2.2.1.mono hf, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.mono hf,
    h.2.2.2.2.2.2.1.mono hf, h.2.2.2.2.2.2.2.mono hf⟩

end Frame

/-! ### The representation determines the mathematical state -/

section Unique

variable {w : ℕ} {m : ℕ → ℕ}

/-- An integer cell stores at most one integer. -/
theorem IntAt.unique {p f f' : ℕ} {z z' : ℤ} (h : IntAt w m p z f) (h' : IntAt w m p z' f') :
    z = z' := by
  have hN : z.natAbs = z'.natAbs := h.2.1.unique h'.2.1
  have hs : (if z < 0 then 1 else 0 : ℕ) = if z' < 0 then 1 else 0 := h.1.symm.trans h'.1
  rw [← signed_sign_natAbs z, ← signed_sign_natAbs z', hs, hN]

/-- A word array stores at most one list of a given length. -/
theorem WordsAt.unique {p f f' : ℕ} {l l' : List ℕ} (h : WordsAt m p l f) (h' : WordsAt m p l' f')
    (hlen : l.length = l'.length) : l = l' := by
  apply List.ext_getElem hlen
  intro a ha ha'
  have e := h.2 a ha
  have e' := h'.2 a ha'
  rw [List.getD_eq_getElem _ _ ha] at e
  rw [List.getD_eq_getElem _ _ ha'] at e'
  exact e.symm.trans e'

/-- A table cell stores at most one table. -/
theorem IntTableAt.unique {p f f' : ℕ} {T T' : IntTable} (h : IntTableAt w m p T f)
    (h' : IntTableAt w m p T' f') : T = T' := by
  obtain ⟨hT, -, hr, hc, he⟩ := h
  obtain ⟨hT', -, hr', hc', he'⟩ := h'
  have hrows : T.numRows = T'.numRows := hr.symm.trans hr'
  have hcols : T.numCols = T'.numCols := hc.symm.trans hc'
  obtain ⟨r, c, rows⟩ := T
  obtain ⟨r', c', rows'⟩ := T'
  simp only at hrows hcols
  subst hrows hcols
  have hent : ∀ i < r, ∀ j < c, Cslib.rowEntry rows i j = Cslib.rowEntry rows' i j :=
    fun i hi j hj => (he i hi j hj).unique (he' i hi j hj)
  have e : rows = rows' := Cslib.eq_of_isTableShape_of_rowEntry_eq hT hT' hent
  rw [e]

/-- **The representation determines the state.** A state cell stores at most one state of
Bareiss–Jordan elimination. -/
theorem BareissStateAt.unique {q f f' : ℕ} {st st' : BareissState} (h : BareissStateAt w m q st f)
    (h' : BareissStateAt w m q st' f') : st = st' := by
  obtain ⟨-, hT, hd, hk, hlen, hr, hc, -⟩ := h
  obtain ⟨-, hT', hd', hk', hlen', hr', hc', -⟩ := h'
  have hkk : st.pivotRows.length = st'.pivotRows.length := hk.symm.trans hk'
  have e₁ := hT.unique hT'
  have e₂ := hd.unique hd'
  have e₃ := hr.unique hr' hkk
  have e₄ := hc.unique hc' (by rw [hlen, hlen', hkk])
  obtain ⟨_, _, _, _⟩ := st
  obtain ⟨_, _, _, _⟩ := st'
  simp only at e₁ e₂ e₃ e₄
  rw [e₁, e₂, e₃, e₄]

end Unique

/-! ### Facts from the invariant of the elimination -/

section Facts

/-- `findPivotRow` returns an unpivoted row of the table with a nonzero entry in the column. -/
theorem findPivotRow_some_spec {st : BareissState} {c p : ℕ} (h : findPivotRow st c = some p) :
    p < st.table.numRows ∧ p ∉ st.pivotRows ∧ st.table.entry p c ≠ 0 := by
  have hmem := List.mem_range.mp (List.mem_of_find?_eq_some h)
  have hpred := List.find?_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    decide_eq_true_eq] at hpred
  exact ⟨hmem, hpred.1, hpred.2⟩

variable {T : IntTable} {c : ℕ} {st : BareissState}

/-- Under the invariant, every entry is bounded by `stageEntryBound`
(`bareissInv_entry_bound`). -/
theorem natAbs_entry_le (hinv : BareissInv T c st) {B : ℕ}
    (hB : ∀ i : Fin T.numRows, ∀ j : Fin T.numCols, |T.toMatrix i j| ≤ (B : ℤ)) {i j : ℕ}
    (hi : i < T.numRows) (hj : j < T.numCols) :
    (st.table.entry i j).natAbs ≤ stageEntryBound T.numRows T.numCols B := by
  have h := (bareissInv_entry_bound hinv hB).1 ⟨i, hi⟩ ⟨j, hj⟩
  have h' : ((st.table.entry i j).natAbs : ℤ) ≤ (stageEntryBound T.numRows T.numCols B : ℤ) := by
    rw [Int.natCast_natAbs]; exact h
  exact_mod_cast h'

/-- Under the invariant, the pivot determinant is bounded by `stageEntryBound`
(`bareissInv_entry_bound`). -/
theorem natAbs_pivotDet_le (hinv : BareissInv T c st) {B : ℕ}
    (hB : ∀ i : Fin T.numRows, ∀ j : Fin T.numCols, |T.toMatrix i j| ≤ (B : ℤ)) :
    st.pivotDet.natAbs ≤ stageEntryBound T.numRows T.numCols B := by
  have h := (bareissInv_entry_bound hinv hB).2
  have h' : (st.pivotDet.natAbs : ℤ) ≤ (stageEntryBound T.numRows T.numCols B : ℤ) := by
    rw [Int.natCast_natAbs]; exact h
  exact_mod_cast h'

/-- **Exactness of the divisions.** Under the invariant, the pivot determinant divides every
numerator `e_pc e_ij - e_ic e_pj` of a step that finds the pivot row `p`, for `i ≠ p`
(`Matrix.pivotDet_dvd_bareissStep_int`). -/
theorem pivotDet_dvd_numerator (hc : c < T.numCols) (hinv : BareissInv T c st) {p : ℕ}
    (hp : findPivotRow st c = some p) {i j : ℕ} (hi : i < T.numRows) (hj : j < T.numCols)
    (hip : i ≠ p) :
    st.pivotDet ∣ st.table.entry p c * st.table.entry i j -
      st.table.entry i c * st.table.entry p j := by
  obtain ⟨hp_lt, hp_notMem, hp_nz⟩ := findPivotRow_some_spec hp
  have hp_m : p < T.numRows := hinv.dims.1 ▸ hp_lt
  have hp_fin : ∀ a, finSel st.pivotRows rfl hinv.row_lt a ≠ ⟨p, hp_m⟩ := by
    intro a ha
    apply hp_notMem
    have hp_eq : st.pivotRows[a.val] = p := congrArg Fin.val ha
    rw [← hp_eq]
    exact List.getElem_mem _
  have hΔ : Matrix.pivotDet T.toMatrix (finSel st.pivotRows rfl hinv.row_lt)
      (finSel st.pivotCols hinv.len_eq hinv.col_dim) ≠ 0 := by
    rw [← hinv.pivotDet_eq]; exact hinv.pivotDet_ne_zero
  have hΔ' : Matrix.bareissMatrix T.toMatrix (finSel st.pivotRows rfl hinv.row_lt)
      (finSel st.pivotCols hinv.len_eq hinv.col_dim) ⟨p, hp_m⟩ ⟨c, hc⟩ ≠ 0 := by
    rw [← hinv.table_eq ⟨p, hp_m⟩ ⟨c, hc⟩]; exact hp_nz
  have hine : (⟨i, hi⟩ : Fin T.numRows) ≠ ⟨p, hp_m⟩ := fun h => hip (congrArg Fin.val h)
  have h := Matrix.pivotDet_dvd_bareissStep_int T.toMatrix hΔ hp_fin ⟨c, hc⟩ hΔ' hine ⟨j, hj⟩
  rw [← hinv.pivotDet_eq, ← hinv.table_eq ⟨p, hp_m⟩ ⟨c, hc⟩, ← hinv.table_eq ⟨i, hi⟩ ⟨j, hj⟩,
    ← hinv.table_eq ⟨i, hi⟩ ⟨c, hc⟩, ← hinv.table_eq ⟨p, hp_m⟩ ⟨j, hj⟩] at h
  exact h

/-- A number at most `2 S²` has `log₂` at most `2 (log₂ S + 1)`. -/
theorem log_le_of_le_two_mul_sq {S z : ℕ} (hz : z ≤ 2 * (S * S)) :
    Nat.log 2 z ≤ 2 * (Nat.log 2 S + 1) := by
  rcases Nat.eq_zero_or_pos z with rfl | hz0
  · simp
  · have hS : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by norm_num) S
    have hSS : S * S < 2 ^ (Nat.log 2 S + 1) * 2 ^ (Nat.log 2 S + 1) :=
      Nat.mul_self_lt_mul_self hS
    have h : z < 2 ^ (2 * (Nat.log 2 S + 1) + 1) := by
      rw [pow_succ, two_mul, pow_add]; omega
    have := Nat.log_lt_of_lt_pow hz0.ne' h
    omega

/-- **Digit counts in one entry of a step.** For `|a|, |b|, |c|, |d| ≤ S` and the digit count
`L` of `S`, the products `a b` and `c d` have at most `2 L` digits and the numerator `a b - c d`
of the exact division at most `2 L + 1`. -/
theorem digitLen_numerator_le {w : ℕ} (hw : 2 ≤ w) {a b c d : ℤ} {S : ℕ} (ha : a.natAbs ≤ S)
    (hb : b.natAbs ≤ S) (hc : c.natAbs ≤ S) (hd : d.natAbs ≤ S) :
    digitLen w (a * b).natAbs ≤ 2 * digitLen w S ∧ digitLen w (c * d).natAbs ≤ 2 * digitLen w S ∧
      digitLen w (a * b - c * d).natAbs ≤ 2 * digitLen w S + 1 := by
  have hab : digitLen w (a * b).natAbs ≤ 2 * digitLen w S := by
    rw [Int.natAbs_mul]
    have := NatMul.digitLen_mul_le hw a.natAbs b.natAbs
    have := digitLen_mono (w := w) ha
    have := digitLen_mono (w := w) hb
    omega
  have hcd : digitLen w (c * d).natAbs ≤ 2 * digitLen w S := by
    rw [Int.natAbs_mul]
    have := NatMul.digitLen_mul_le hw c.natAbs d.natAbs
    have := digitLen_mono (w := w) hc
    have := digitLen_mono (w := w) hd
    omega
  refine ⟨hab, hcd, ?_⟩
  have h₁ := digitLen_mono (w := w) (Int.natAbs_sub_le (a * b) (c * d))
  have h₂ := digitLen_add_le hw (a * b).natAbs (c * d).natAbs
  omega

/-- A number of absolute value at most `S` has at most `log₂ S + 1` digits. -/
theorem digitLen_natAbs_le {w : ℕ} (hw : 2 ≤ w) {z : ℤ} {S : ℕ} (hz : z.natAbs ≤ S) :
    digitLen w z.natAbs ≤ Nat.log 2 S + 1 :=
  (digitLen_le_log hw _).trans (Nat.succ_le_succ (Nat.log_mono_right hz))

end Facts

/-! ### One entry of a step -/

namespace BareissEntry

/-- The first factor of `IntMul` (bank register `IntMul.pa`). -/
abbrev mulPa : Fin 57 := 25
/-- The second factor of `IntMul` (bank register `IntMul.pb`). -/
abbrev mulPb : Fin 57 := 26
/-- The radix of `IntMul` (bank register `IntMul.beta`). -/
abbrev mulBeta : Fin 57 := 27
/-- The frontier of `IntMul` (bank register `IntMul.frontier`). -/
abbrev mulFrontier : Fin 57 := 28
/-- The product of `IntMul` (bank register `IntMul.res`). -/
abbrev mulRes : Fin 57 := 29
/-- The minuend of `IntSub` (bank register `IntSub.pa`). -/
abbrev subPa : Fin 57 := 16
/-- The subtrahend of `IntSub` (bank register `IntSub.pb`). -/
abbrev subPb : Fin 57 := 17
/-- The radix of `IntSub` (bank register `IntSub.beta`). -/
abbrev subBeta : Fin 57 := 18
/-- The frontier of `IntSub` (bank register `IntSub.frontier`). -/
abbrev subFrontier : Fin 57 := 19
/-- The difference of `IntSub` (bank register `IntSub.res`). -/
abbrev subRes : Fin 57 := 20
/-- The dividend of `IntDiv` (bank register `IntDiv.pa`). -/
abbrev divPa : Fin 57 := 27
/-- The divisor of `IntDiv` (bank register `IntDiv.pb`). -/
abbrev divPb : Fin 57 := 28
/-- The radix of `IntDiv` (bank register `IntDiv.beta`). -/
abbrev divBeta : Fin 57 := 29
/-- The half width of `IntDiv` (bank register `IntDiv.half`). -/
abbrev divHalf : Fin 57 := 30
/-- The frontier of `IntDiv` (bank register `IntDiv.frontier`). -/
abbrev divFrontier : Fin 57 := 31
/-- The quotient of `IntDiv` (bank register `IntDiv.resq`). -/
abbrev divResq : Fin 57 := 32
/-- The integer `a` (the pivot). -/
abbrev pa : Fin 57 := 45
/-- The integer `b` (the entry `e_ij`). -/
abbrev pb : Fin 57 := 46
/-- The integer `c` (the entry `e_ic`). -/
abbrev pc : Fin 57 := 47
/-- The integer `d` (the entry `e_pj`). -/
abbrev pd : Fin 57 := 48
/-- The integer `e` (the previous pivot determinant). -/
abbrev pe : Fin 57 := 49
/-- The radix. -/
abbrev beta : Fin 57 := 50
/-- The half width `w / 2`. -/
abbrev half : Fin 57 := 51
/-- The frontier. -/
abbrev frontier : Fin 57 := 52
/-- The result: the address of the new integer `(a b - c d) / e`. -/
abbrev res : Fin 57 := 53
/-- The address of `a b`. -/
abbrev t1 : Fin 57 := 54
/-- The address of `c d`. -/
abbrev t2 : Fin 57 := 55
/-- The address of `a b - c d`. -/
abbrev t3 : Fin 57 := 56

/-- Compute `(a b - c d) / e` with `IntMul`, `IntMul`, `IntSub` and `IntDiv`, each run in the
bank `0, …, 44` and allocating at the frontier. -/
def program : Code .standard 57 := ram[
  mulPa ← pa; mulPb ← pb; mulBeta ← beta; mulFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  t1 ← mulRes; frontier ← mulFrontier;
  mulPa ← pc; mulPb ← pd; mulBeta ← beta; mulFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  t2 ← mulRes; frontier ← mulFrontier;
  subPa ← t1; subPb ← t2; subBeta ← beta; subFrontier ← frontier;
  ⟪IntSub.program.rename (natBank (by norm_num))⟫;
  t3 ← subRes; frontier ← subFrontier;
  divPa ← t3; divPb ← pe; divBeta ← beta; divHalf ← half; divFrontier ← frontier;
  ⟪IntDiv.program.rename (natBank (by norm_num))⟫;
  res ← divResq; frontier ← divFrontier ]

/-- The instruction bound, for entries of bit length at most `K`. -/
def time (K : ℕ) : ℕ := 700 * (K + 1) ^ 2

/-- The cells allocated at the frontier, for entries of bit length at most `K`. -/
def alloc (K : ℕ) : ℕ := 25 * (K + 1) ^ 2

/-- The four calls fit the instruction bound. -/
theorem time_le {K l₁ l₂ l₃ l₄ l₅ l₆ nb l₇ l₈ : ℕ} (h₁ : l₁ ≤ K) (h₂ : l₂ ≤ K) (h₃ : l₃ ≤ K)
    (h₄ : l₄ ≤ K) (h₅ : l₅ ≤ 2 * K) (h₆ : l₆ ≤ 2 * K) (hnb : nb ≤ 2 * K + 1)
    (h₇ : l₇ ≤ 2 * K + 1) (h₈ : l₈ ≤ K) :
    IntMul.time l₁ l₂ + IntMul.time l₃ l₄ + IntSub.time l₅ l₆ + IntDiv.time nb l₇ l₈ + 25 ≤
      time K := by
  unfold IntMul.time IntSub.time IntDiv.time time
  have e₁ := Nat.mul_le_mul (Nat.mul_le_mul_left 13 h₁) h₂
  have e₂ := Nat.mul_le_mul (Nat.mul_le_mul_left 13 h₃) h₄
  have e₃ := Nat.mul_le_mul hnb (show 70 * (l₇ + l₈) + 160 ≤ 70 * (3 * K + 1) + 160 by omega)
  nlinarith

/-- The four calls fit the allocation bound. -/
theorem alloc_le {K nb l₇ l₈ : ℕ} (hnb : nb ≤ 2 * K + 1) (h₇ : l₇ ≤ 2 * K + 1) (h₈ : l₈ ≤ K) :
    6 * K + 7 + IntDiv.alloc nb l₇ l₈ ≤ alloc K := by
  unfold IntDiv.alloc alloc
  have e := Nat.mul_le_mul hnb (show l₇ + 2 * l₈ + 6 ≤ 4 * K + 7 by omega)
  nlinarith

/-- **One entry.** For integers `a, b, c, d, e` at `pa, …, pe` below the frontier `f`, of
absolute value at most `S`, with `e ≠ 0` and `e ∣ a b - c d`, the program writes
`(a b - c d) / e` as a fresh integer at an address `≥ f` in `res`, below the new frontier, within
`time (log₂ S + 1)` instructions and `alloc (log₂ S + 1)` cells. The products have at most
`2 (log₂ S + 1)` digits and their difference at most `2 (log₂ S + 1) + 1`. Memory below `f` is
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 57) {a b c d e : ℤ} {S f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (ha : IntAt w x.mem (x.regs pa) a f) (hb : IntAt w x.mem (x.regs pb) b f)
    (hc : IntAt w x.mem (x.regs pc) c f) (hd : IntAt w x.mem (x.regs pd) d f)
    (he : IntAt w x.mem (x.regs pe) e f) (he0 : e ≠ 0) (hdvd : e ∣ a * b - c * d)
    (haS : a.natAbs ≤ S) (hbS : b.natAbs ≤ S) (hcS : c.natAbs ≤ S) (hdS : d.natAbs ≤ S)
    (heS : e.natAbs ≤ S) (hfit : Fits w (f + alloc (Nat.log 2 S + 1))) :
    ∃ y, ExecWithin w program x y (time (Nat.log 2 S + 1)) ∧
      f ≤ y.regs res ∧ IntAt w y.mem (y.regs res) ((a * b - c * d) / e) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc (Nat.log 2 S + 1) ∧ (∀ a < f, y.mem a = x.mem a) := by
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 S + 1 = K := ⟨_, rfl⟩
  rw [hK] at hfit ⊢
  have hla : digitLen w a.natAbs ≤ K := hK ▸ digitLen_natAbs_le hw haS
  have hlb : digitLen w b.natAbs ≤ K := hK ▸ digitLen_natAbs_le hw hbS
  have hlc : digitLen w c.natAbs ≤ K := hK ▸ digitLen_natAbs_le hw hcS
  have hld : digitLen w d.natAbs ≤ K := hK ▸ digitLen_natAbs_le hw hdS
  have hle : digitLen w e.natAbs ≤ K := hK ▸ digitLen_natAbs_le hw heS
  have hab : digitLen w (a * b).natAbs ≤ 2 * K := by
    rw [Int.natAbs_mul]; have := NatMul.digitLen_mul_le hw a.natAbs b.natAbs; omega
  have hcd : digitLen w (c * d).natAbs ≤ 2 * K := by
    rw [Int.natAbs_mul]; have := NatMul.digitLen_mul_le hw c.natAbs d.natAbs; omega
  have hnum : (a * b - c * d).natAbs ≤ 2 * (S * S) := by
    have h1 : (a * b - c * d).natAbs ≤ (a * b).natAbs + (c * d).natAbs := Int.natAbs_sub_le _ _
    rw [Int.natAbs_mul, Int.natAbs_mul] at h1
    have := Nat.mul_le_mul haS hbS
    have := Nat.mul_le_mul hcS hdS
    omega
  have hlog : Nat.log 2 (a * b - c * d).natAbs ≤ 2 * K := by
    have := log_le_of_le_two_mul_sq hnum; omega
  have hdl : digitLen w (a * b - c * d).natAbs ≤ 2 * K + 1 :=
    (digitLen_le_log hw _).trans (by omega)
  have hallocK := alloc_le (K := K) (nb := Nat.log 2 (a * b - c * d).natAbs + 1)
    (by omega) hdl hle
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨pC, hpC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  obtain ⟨pD, hpD⟩ : ∃ p, x.regs pd = p := ⟨_, rfl⟩
  obtain ⟨pE, hpE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  rw [hpA] at ha
  rw [hpB] at hb
  rw [hpC] at hc
  rw [hpD] at hd
  rw [hpE] at he
  unfold program
  -- The first product `a b`.
  wram_exec [hpA, hpB, hbeta, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs mulPa = pA := by subst hx₁; wram_simp [hpA]
  have e₂ : x₁.regs mulPb = pB := by subst hx₁; wram_simp [hpB]
  have e₃ : x₁.regs mulBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₄ : x₁.regs mulFrontier = f := by subst hx₁; wram_simp [hf]
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (IntMul.exec hw (x₁.comap (natBank (k := 36) (n := 57) (by norm_num)))
    (z₁ := a) (z₂ := b) (f := f) e₃ e₄
    (by show IntAt w x₁.mem (x₁.regs mulPa) a f; rw [e₁, em₁]; exact ha)
    (by show IntAt w x₁.mem (x₁.regs mulPb) b f; rw [e₂, em₁]; exact hb)
    (by unfold IntMul.alloc; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hint₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs mulRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs mulFrontier = F := ⟨_, rfl⟩
  have hint₁' : IntAt w y₁.mem f (a * b) F₁ := hF₁ ▸ hint₁
  have hhi₁' : F₁ ≤ f + IntMul.alloc (digitLen w a.natAbs) (digitLen w b.natAbs) := hF₁ ▸ hhi₁
  unfold IntMul.alloc at hhi₁'
  have hlo₁ : f < F₁ := hint₁'.lt
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have k₁c : y₁.regs pc = pC := by
    rw [hout₁ pc (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpC]
  have k₁d : y₁.regs pd = pD := by
    rw [hout₁ pd (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpD]
  have k₁e : y₁.regs pe = pE := by
    rw [hout₁ pe (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hpE]
  have k₁β : y₁.regs beta = radix w := by
    rw [hout₁ beta (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hbeta]
  have k₁h : y₁.regs half = w / 2 := by
    rw [hout₁ half (natBank_ne _ (by decide))]; subst hx₁; wram_simp [hhalf]
  -- The second product `c d`.
  wram_exec [hr₁, hF₁, k₁c, k₁d, k₁β]
  refine WP.name fun x₂ hx₂ => ?_
  have f₁ : x₂.regs mulPa = pC := by subst hx₂; wram_simp [k₁c]
  have f₂ : x₂.regs mulPb = pD := by subst hx₂; wram_simp [k₁d]
  have f₃ : x₂.regs mulBeta = radix w := by subst hx₂; wram_simp [k₁β]
  have f₄ : x₂.regs mulFrontier = F₁ := by subst hx₂; wram_simp [hF₁]
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (IntMul.exec hw (x₂.comap (natBank (k := 36) (n := 57) (by norm_num)))
    (z₁ := c) (z₂ := d) (f := F₁) f₃ f₄
    (by show IntAt w x₂.mem (x₂.regs mulPa) c F₁; rw [f₁, em₂]
        exact (hc.mono_mem hm₁).mono hlo₁.le)
    (by show IntAt w x₂.mem (x₂.regs mulPb) d F₁; rw [f₂, em₂]
        exact (hd.mono_mem hm₁).mono hlo₁.le)
    (by unfold IntMul.alloc; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hint₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs mulRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs mulFrontier = F := ⟨_, rfl⟩
  have hint₂' : IntAt w y₂.mem F₁ (c * d) F₂ := hF₂ ▸ hint₂
  have hhi₂' : F₂ ≤ F₁ + IntMul.alloc (digitLen w c.natAbs) (digitLen w d.natAbs) := hF₂ ▸ hhi₂
  unfold IntMul.alloc at hhi₂'
  have hlo₂ : F₁ < F₂ := hint₂'.lt
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have k₂1 : y₂.regs t1 = f := by
    rw [hout₂ t1 (natBank_ne _ (by decide))]; subst hx₂; wram_simp [hr₁]
  have k₂e : y₂.regs pe = pE := by
    rw [hout₂ pe (natBank_ne _ (by decide))]; subst hx₂; wram_simp [k₁e]
  have k₂β : y₂.regs beta = radix w := by
    rw [hout₂ beta (natBank_ne _ (by decide))]; subst hx₂; wram_simp [k₁β]
  have k₂h : y₂.regs half = w / 2 := by
    rw [hout₂ half (natBank_ne _ (by decide))]; subst hx₂; wram_simp [k₁h]
  -- The difference `a b - c d`.
  wram_exec [hr₂, hF₂, k₂1, k₂β]
  refine WP.name fun x₃ hx₃ => ?_
  have g₁ : x₃.regs subPa = f := by subst hx₃; wram_simp [k₂1]
  have g₂ : x₃.regs subPb = F₁ := by subst hx₃; wram_simp [hr₂]
  have g₃ : x₃.regs subBeta = radix w := by subst hx₃; wram_simp [k₂β]
  have g₄ : x₃.regs subFrontier = F₂ := by subst hx₃; wram_simp [hF₂]
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (IntSub.exec hw (x₃.comap (natBank (k := 30) (n := 57) (by norm_num)))
    (z₁ := a * b) (z₂ := c * d) (f := F₂) g₃ g₄
    (by show IntAt w x₃.mem (x₃.regs subPa) (a * b) F₂; rw [g₁, em₃]
        exact (hint₁'.mono_mem fun a ha => hm₂ a ha).mono hlo₂.le)
    (by show IntAt w x₃.mem (x₃.regs subPb) (c * d) F₂; rw [g₂, em₃]; exact hint₂')
    (by unfold IntSub.alloc; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hint₃, hhi₃, hmem₃, -, -, -⟩, hout₃⟩
  have hr₃ : y₃.regs subRes = F₂ := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs subFrontier = F := ⟨_, rfl⟩
  have hint₃' : IntAt w y₃.mem F₂ (a * b - c * d) F₃ := hF₃ ▸ hint₃
  have hhi₃' : F₃ ≤ F₂ + IntSub.alloc (digitLen w (a * b).natAbs)
      (digitLen w (c * d).natAbs) := hF₃ ▸ hhi₃
  unfold IntSub.alloc at hhi₃'
  have hlo₃ : F₂ < F₃ := hint₃'.lt
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have k₃e : y₃.regs pe = pE := by
    rw [hout₃ pe (natBank_ne _ (by decide))]; subst hx₃; wram_simp [k₂e]
  have k₃β : y₃.regs beta = radix w := by
    rw [hout₃ beta (natBank_ne _ (by decide))]; subst hx₃; wram_simp [k₂β]
  have k₃h : y₃.regs half = w / 2 := by
    rw [hout₃ half (natBank_ne _ (by decide))]; subst hx₃; wram_simp [k₂h]
  -- The exact quotient by `e`.
  wram_exec [hr₃, hF₃, k₃e, k₃β, k₃h]
  refine WP.name fun x₄ hx₄ => ?_
  have h₁ : x₄.regs divPa = F₂ := by subst hx₄; wram_simp [hr₃]
  have h₂ : x₄.regs divPb = pE := by subst hx₄; wram_simp [k₃e]
  have h₃ : x₄.regs divBeta = radix w := by subst hx₄; wram_simp [k₃β]
  have h₄ : x₄.regs divHalf = w / 2 := by subst hx₄; wram_simp [k₃h]
  have h₅ : x₄.regs divFrontier = F₃ := by subst hx₄; wram_simp [hF₃]
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have heF₃ : IntAt w y₃.mem pE e F₃ := by
    have h1 : IntAt w y₁.mem pE e F₁ := (he.mono_mem hm₁).mono hlo₁.le
    have h2 : IntAt w y₂.mem pE e F₂ := (h1.mono_mem fun a ha => hm₂ a ha).mono hlo₂.le
    exact (h2.mono_mem fun a ha => hm₃ a ha).mono hlo₃.le
  wram_call (IntDivExact.exec hw (x₄.comap (natBank (k := 45) (n := 57) (by norm_num)))
    (z := a * b - c * d) (d := e) (f := F₃) h₃ h₄ h₅
    (by show IntAt w x₄.mem (x₄.regs divPa) (a * b - c * d) F₃; rw [h₁, em₄]; exact hint₃')
    (by show IntAt w x₄.mem (x₄.regs divPb) e F₃; rw [h₂, em₄]; exact heF₃) he0 hdvd
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hq₄, hint₄, -, -, -, hhi₄, hmem₄, -, -, -, -⟩, hout₄⟩
  have hq₄' : F₃ ≤ y₄.regs divResq := hq₄
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs divFrontier = F := ⟨_, rfl⟩
  have hint₄' : IntAt w y₄.mem (y₄.regs divResq) ((a * b - c * d) / e) F₄ := hF₄ ▸ hint₄
  have hhi₄' : F₄ ≤ F₃ + IntDiv.alloc (Nat.log 2 (a * b - c * d).natAbs + 1)
      (digitLen w (a * b - c * d).natAbs) (digitLen w e.natAbs) := hF₄ ▸ hhi₄
  have hm₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  wram_exec [hF₄]
  refine ⟨?_, by wram_simp; omega, by wram_simp [hF₄]; exact hint₄', by wram_simp; omega,
    fun a ha => ?_⟩
  · have := time_le hla hlb hlc hld hab hcd (show Nat.log 2 (a * b - c * d).natAbs + 1 ≤ 2 * K + 1
      by omega) hdl hle
    omega
  · simp only [Data.set_mem]
    rw [hm₄ a (by omega), hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]

end BareissEntry

/-! ### The step: mathematical helpers -/

section StepFacts

/-- The new entry `(i, j)` of the step on column `c` with pivot row `p`, as in `bareissStep`. -/
def stepEntry (st : BareissState) (c p i j : ℕ) : ℤ :=
  if i = p then st.table.entry p j
  else (st.table.entry p c * st.table.entry i j - st.table.entry i c * st.table.entry p j) /
    st.pivotDet

/-- The step when a pivot row is found. -/
theorem bareissStep_of_some {st : BareissState} {c p : ℕ} (h : findPivotRow st c = some p) :
    bareissStep st c =
      { table := ⟨st.table.numRows, st.table.numCols,
          Cslib.tabulateTable st.table.numRows st.table.numCols (stepEntry st c p)⟩
        pivotDet := st.table.entry p c
        pivotRows := st.pivotRows ++ [p]
        pivotCols := st.pivotCols ++ [c] } := by
  simp only [bareissStep, h]; rfl

/-- The step when no pivot row is found. -/
theorem bareissStep_of_none {st : BareissState} {c : ℕ} (h : findPivotRow st c = none) :
    bareissStep st c = st := by
  simp only [bareissStep, h]

/-- The predicate of `findPivotRow`: an unpivoted row with a nonzero entry in column `c`. -/
def pivotPred (st : BareissState) (c r : ℕ) : Bool :=
  !st.pivotRows.contains r && decide (st.table.entry r c ≠ 0)

/-- `findPivotRow` searches the rows with `pivotPred`. -/
theorem findPivotRow_eq (st : BareissState) (c : ℕ) :
    findPivotRow st c = (List.range st.table.numRows).find? (pivotPred st c) := rfl

/-- A pivot row is not searched. -/
theorem pivotPred_of_mem {st : BareissState} {c r : ℕ} (h : r ∈ st.pivotRows) :
    pivotPred st c r = false := by
  simp [pivotPred, h]

/-- A row with a zero entry in the column is not a pivot row. -/
theorem pivotPred_of_eq_zero {st : BareissState} {c r : ℕ} (h : st.table.entry r c = 0) :
    pivotPred st c r = false := by
  simp [pivotPred, h]

/-- An unpivoted row with a nonzero entry in the column is a candidate pivot row. -/
theorem pivotPred_of_ne_zero {st : BareissState} {c r : ℕ} (h₁ : r ∉ st.pivotRows)
    (h₂ : st.table.entry r c ≠ 0) : pivotPred st c r = true := by
  simp [pivotPred, h₁, h₂]

/-- There is one flag per row. -/
theorem pivotFlags_length (st : BareissState) : (pivotFlags st).length = st.table.numRows := by
  simp [pivotFlags]

/-- The flag of row `r` is `1` exactly for a pivot row. -/
theorem pivotFlags_getD {st : BareissState} {r : ℕ} (h : r < st.table.numRows) :
    (pivotFlags st).getD r 0 = if r ∈ st.pivotRows then 1 else 0 := by
  unfold pivotFlags
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]

/-- The row-major index of an entry lies below the number of entries. -/
theorem idx_lt {m n i j : ℕ} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  have : i * n + j < (i + 1) * n := by rw [Nat.succ_mul]; omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hi)

/-- Row-major indices increase lexicographically. -/
theorem idx_lt_idx {n i j i' j' : ℕ} (hj' : j' < n) (h : i' < i ∨ i' = i ∧ j' < j) :
    i' * n + j' < i * n + j := by
  rcases h with h | ⟨rfl, h⟩
  · have h1 : (i' + 1) * n ≤ i * n := Nat.mul_le_mul_right n h
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · omega

end StepFacts

/-! ### The step on the word RAM -/

namespace BareissStepW

/-- The first factor `a` of `BareissEntry` (bank register `BareissEntry.pa`). -/
abbrev ePa : Fin 95 := 45
/-- The entry `b` of `BareissEntry` (bank register `BareissEntry.pb`). -/
abbrev ePb : Fin 95 := 46
/-- The entry `c` of `BareissEntry` (bank register `BareissEntry.pc`). -/
abbrev ePc : Fin 95 := 47
/-- The entry `d` of `BareissEntry` (bank register `BareissEntry.pd`). -/
abbrev ePd : Fin 95 := 48
/-- The divisor `e` of `BareissEntry` (bank register `BareissEntry.pe`). -/
abbrev ePe : Fin 95 := 49
/-- The radix of `BareissEntry` (bank register `BareissEntry.beta`). -/
abbrev eBeta : Fin 95 := 50
/-- The half width of `BareissEntry` (bank register `BareissEntry.half`). -/
abbrev eHalf : Fin 95 := 51
/-- The frontier of `BareissEntry` (bank register `BareissEntry.frontier`). -/
abbrev eFrontier : Fin 95 := 52
/-- The result of `BareissEntry` (bank register `BareissEntry.res`). -/
abbrev eRes : Fin 95 := 53
/-- The source of `ArrayCopy` (bank register `ArrayCopy.src`). -/
abbrev cSrc : Fin 95 := 0
/-- The destination of `ArrayCopy` (bank register `ArrayCopy.dst`). -/
abbrev cDst : Fin 95 := 1
/-- The length of `ArrayCopy` (bank register `ArrayCopy.len`). -/
abbrev cLen : Fin 95 := 2
/-- The address of the state (preserved). -/
abbrev pst : Fin 95 := 57
/-- The column `c` of the step (preserved). -/
abbrev col : Fin 95 := 58
/-- The radix (preserved). -/
abbrev beta : Fin 95 := 59
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 95 := 60
/-- The frontier. -/
abbrev frontier : Fin 95 := 61
/-- The result: the address of the new state. -/
abbrev res : Fin 95 := 62
/-- Constant one. -/
abbrev one : Fin 95 := 63
/-- Constant two. -/
abbrev two : Fin 95 := 64
/-- Constant zero. -/
abbrev zero : Fin 95 := 65
/-- Constant six. -/
abbrev six : Fin 95 := 66
/-- Address scratch. -/
abbrev addr : Fin 95 := 67
/-- Scratch. -/
abbrev tmp : Fin 95 := 68
/-- The address of the table of the state. -/
abbrev tp : Fin 95 := 69
/-- The address of the pivot determinant of the state. -/
abbrev pdet : Fin 95 := 70
/-- The number of pivots of the state. -/
abbrev kk : Fin 95 := 71
/-- The address of the pivot rows of the state. -/
abbrev prow : Fin 95 := 72
/-- The address of the pivot columns of the state. -/
abbrev pcol : Fin 95 := 73
/-- The address of the pivot-row flags of the state. -/
abbrev pflag : Fin 95 := 74
/-- The number of rows `m`. -/
abbrev nr : Fin 95 := 75
/-- The number of columns `n`. -/
abbrev nc : Fin 95 := 76
/-- The address `tp + 2` of the entry pointers of the table. -/
abbrev base : Fin 95 := 77
/-- The index of the pivot search. -/
abbrev srow : Fin 95 := 78
/-- The pivot row, or `m` if there is none. -/
abbrev piv : Fin 95 := 79
/-- The address of the new table. -/
abbrev ntp : Fin 95 := 80
/-- The address `ntp + 2` of the entry pointers of the new table. -/
abbrev nbase : Fin 95 := 81
/-- The address `base + p n` of the pointers of the pivot row. -/
abbrev rowp : Fin 95 := 82
/-- The address of the pivot `e_pc`. -/
abbrev pv : Fin 95 := 83
/-- The row index `i`. -/
abbrev ii : Fin 95 := 84
/-- The column index `j`. -/
abbrev jj : Fin 95 := 85
/-- The address `base + i n` of the pointers of row `i`. -/
abbrev rowi : Fin 95 := 86
/-- The address `nbase + i n` of the new pointers of row `i`. -/
abbrev nrowi : Fin 95 := 87
/-- The address of the entry `e_ic`. -/
abbrev eic : Fin 95 := 88
/-- The address of the entry `e_pj`. -/
abbrev epj : Fin 95 := 89
/-- The address of the new entry `(i, j)`. -/
abbrev val : Fin 95 := 90
/-- The address of the new state. -/
abbrev nq : Fin 95 := 91
/-- The address of the new pivot rows. -/
abbrev nrow : Fin 95 := 92
/-- The address of the new pivot columns. -/
abbrev ncol : Fin 95 := 93
/-- The address of the new pivot-row flags. -/
abbrev nflag : Fin 95 := 94

/-- Load the fields of the state at `pst`, and the dimensions of its table. -/
def loadState : Code .standard 95 := ram[
  one ← #1; two ← #2; zero ← #0; six ← #6;
  tp ← *pst; addr ← pst + one; pdet ← *addr;
  addr ← addr + one; kk ← *addr;
  addr ← addr + one; prow ← *addr;
  addr ← addr + one; pcol ← *addr;
  addr ← addr + one; pflag ← *addr;
  nr ← *tp; addr ← tp + one; nc ← *addr; base ← tp + two ]

/-- One row of the pivot search: an unpivoted row (flag `0`) whose entry in column `c` has a
nonzero digit count is the pivot row, and ends the search. -/
def searchBody : Code .standard 95 := ram[
  addr ← pflag + srow; tmp ← *addr;
  if tmp = zero then [
    addr ← srow * nc; addr ← addr + col; addr ← base + addr; tmp ← *addr;
    tmp ← tmp + one; tmp ← *tmp;
    if tmp = zero then [ srow ← srow + one ] else [ piv ← srow; srow ← nr ] ]
  else [ srow ← srow + one ] ]

/-- The loop of the pivot search. -/
def searchLoop : Code .standard 95 := .loop (.lt srow nr) searchBody

/-- The pivot search: `piv` is the first unpivoted row with a nonzero entry in column `c`, or
`m`. -/
def search : Code .standard 95 := ram[ srow ← #0; piv ← nr; ⟪searchLoop⟫ ]

/-- The new entry `(i, j)`, for `i ≠ p`, with `BareissEntry`. -/
def cellCompute : Code .standard 95 := ram[
  addr ← rowi + jj; tmp ← *addr;
  ePa ← pv; ePb ← tmp; ePc ← eic; ePd ← epj; ePe ← pdet;
  eBeta ← beta; eHalf ← half; eFrontier ← frontier;
  ⟪BareissEntry.program.rename (natBank (by norm_num))⟫;
  val ← eRes; frontier ← eFrontier ]

/-- Store the new pointer of entry `(i, j)` and advance to the next column. -/
def cellStore : Code .standard 95 := ram[ addr ← nrowi + jj; *addr ← val; jj ← jj + one ]

/-- The new pointer of entry `(i, j)`: the old pointer of `e_pj` in the pivot row, and otherwise
the new integer of `cellCompute`. -/
def cellBody : Code .standard 95 := ram[
  addr ← rowp + jj; epj ← *addr;
  if ii = piv then [ val ← epj ] else [ ⟪cellCompute⟫ ];
  ⟪cellStore⟫ ]

/-- The loop over the columns of row `i`. -/
def rowLoop : Code .standard 95 := .loop (.lt jj nc) cellBody

/-- Row `i` of the new table. -/
def rowBody : Code .standard 95 := ram[
  tmp ← ii * nc; nrowi ← nbase + tmp; rowi ← base + tmp;
  addr ← rowi + col; eic ← *addr;
  jj ← #0; ⟪rowLoop⟫; ii ← ii + one ]

/-- The loop over the rows. -/
def rowsLoop : Code .standard 95 := .loop (.lt ii nr) rowBody

/-- Copy `len` words from the address in `src` to the address in `dst` with `ArrayCopy` (in the
bank `0, …, 6`), then write `v` at `dst + idx`. -/
def copyPut (src dst len idx v : Fin 95) : Code .standard 95 := ram[
  cSrc ← src; cDst ← dst; cLen ← len;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  addr ← dst + idx; *addr ← v ]

/-- The new state record at the frontier: the new table, the pivot `e_pc` as the new pivot
determinant, `k + 1` pivots, and copies of the pivot rows, the pivot columns and the flags,
extended by `p`, by `c` and by the flag of `p`. -/
def record : Code .standard 95 := ram[
  nq ← frontier; *nq ← ntp; addr ← nq + one; *addr ← pv;
  addr ← addr + one; tmp ← kk + one; *addr ← tmp;
  nrow ← nq + six; ncol ← nrow + tmp; nflag ← ncol + tmp;
  addr ← addr + one; *addr ← nrow; addr ← addr + one; *addr ← ncol;
  addr ← addr + one; *addr ← nflag; frontier ← nflag + nr;
  ⟪copyPut prow nrow kk kk piv⟫; ⟪copyPut pcol ncol kk kk col⟫;
  ⟪copyPut pflag nflag nr piv one⟫; res ← nq ]

/-- The new table header at the frontier, the rows, and the new state. -/
def build : Code .standard 95 := ram[
  ntp ← frontier; *ntp ← nr; addr ← ntp + one; *addr ← nc;
  nbase ← ntp + two; tmp ← nr * nc; frontier ← nbase + tmp;
  tmp ← piv * nc; rowp ← base + tmp; addr ← rowp + col; pv ← *addr;
  ii ← #0; ⟪rowsLoop⟫; ⟪record⟫ ]

/-- **One step of Bareiss–Jordan elimination** on column `c` (`bareissStep`): load the state,
search the pivot row, and if there is one, build the new state at the frontier; otherwise the
result is the state itself. -/
def program : Code .standard 95 := ram[
  ⟪loadState⟫; ⟪search⟫;
  if piv < nr then [ ⟪build⟫ ] else [ res ← pst ] ]

/-! #### The pivot search -/

/-- The invariant of the pivot search, from the data `x₀` at its start. -/
def SearchInv (st : BareissState) (c : ℕ) (x₀ y : Data 95) : Prop :=
  y.mem = x₀.mem ∧ y.regs nr = x₀.regs nr ∧ y.regs nc = x₀.regs nc ∧ y.regs col = x₀.regs col ∧
    y.regs base = x₀.regs base ∧ y.regs pflag = x₀.regs pflag ∧ y.regs one = x₀.regs one ∧
    y.regs zero = x₀.regs zero ∧ y.regs srow ≤ st.table.numRows ∧
    ((y.regs piv = st.table.numRows ∧ ∀ r' < y.regs srow, pivotPred st c r' = false) ∨
      (y.regs piv < st.table.numRows ∧ y.regs srow = st.table.numRows ∧
        pivotPred st c (y.regs piv) = true ∧ ∀ r' < y.regs piv, pivotPred st c r' = false))

/-- One row of the pivot search. -/
private theorem search_step {w : ℕ} (hw : 2 ≤ w) {st : BareissState} {c tA pF f : ℕ}
    {x₀ : Data 95} (hnr : x₀.regs nr = st.table.numRows) (hnc : x₀.regs nc = st.table.numCols)
    (hcol : x₀.regs col = c) (hc : c < st.table.numCols) (hbase : x₀.regs base = tA + 2)
    (hpflag : x₀.regs pflag = pF) (hone : x₀.regs one = 1) (hzero : x₀.regs zero = 0)
    (hT : IntTableAt w x₀.mem tA st.table f) (hfl : WordsAt x₀.mem pF (pivotFlags st) f)
    (hfit : Fits w f) (y : Data 95) (hy : SearchInv st c x₀ y)
    (hcond : (Cond.lt srow nr).Holds y) :
    ∃ z, ExecWithin w searchBody y z 14 ∧ SearchInv st c x₀ z ∧
      st.table.numRows - z.regs srow < st.table.numRows - y.regs srow := by
  obtain ⟨hym, hynr, hync, hycol, hybase, hypflag, hyone, hyzero, hyr, hcase⟩ := hy
  rw [hnr] at hynr
  rw [hnc] at hync
  rw [hcol] at hycol
  rw [hbase] at hybase
  rw [hpflag] at hypflag
  rw [hone] at hyone
  rw [hzero] at hyzero
  obtain ⟨ry, hry⟩ : ∃ v, y.regs srow = v := ⟨_, rfl⟩
  rw [Cond.holds_lt, hry, hynr] at hcond
  rw [hry] at hyr
  have hpm : y.regs piv = st.table.numRows ∧ ∀ r' < ry, pivotPred st c r' = false := by
    rcases hcase with h | h
    · exact hry ▸ h
    · omega
  obtain ⟨hWF, hsz, -, -, hcell⟩ := hT
  obtain ⟨hflf, hflv⟩ := hfl
  rw [pivotFlags_length] at hflf hflv
  have hidx : ry * st.table.numCols + c < st.table.numRows * st.table.numCols :=
    idx_lt hcond hc
  have hf₁ : Fits w (pF + ry) := hfit.of_le (by omega)
  have hf₂ : Fits w (ry * st.table.numCols + c) := hfit.of_le (by omega)
  have hf₃ : Fits w (tA + 2 + (ry * st.table.numCols + c)) := hfit.of_le (by omega)
  have hf₄ : Fits w (ry + 1) := hfit.of_le (by omega)
  have hflag := hflv ry hcond
  rw [pivotFlags_getD hcond] at hflag
  unfold searchBody
  by_cases hmem : ry ∈ st.pivotRows
  · -- A pivot row: skip it.
    rw [ite_eq_left hmem] at hflag
    rw [← hym] at hflag
    wram_exec [hypflag, hry, hflag, hyzero, hyone]
    refine ⟨⟨by wram_simp [hym], by wram_simp [hynr, hnr], by wram_simp [hync, hnc],
      by wram_simp [hycol, hcol], by wram_simp [hybase, hbase], by wram_simp [hypflag, hpflag],
      by wram_simp [hyone, hone], by wram_simp [hyzero, hzero], by wram_simp; omega,
      Or.inl ⟨by wram_simp [hpm.1], fun r' hr' => ?_⟩⟩, by wram_simp; omega⟩
    rw [Data.set_regs, Function.update_self] at hr'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with h | rfl
    · exact hpm.2 r' h
    · exact pivotPred_of_mem hmem
  · rw [ite_eq_right hmem] at hflag
    rw [← hym] at hflag
    have hint := hcell ry hcond c hc
    obtain ⟨P, hP⟩ : ∃ P, x₀.mem (tA + 2 + (ry * st.table.numCols + c)) = P := ⟨_, rfl⟩
    rw [hP] at hint
    have hP' : y.mem (tA + 2 + (ry * st.table.numCols + c)) = P := by rw [hym, hP]
    have hlen : y.mem (P + 1) = digitLen w (st.table.entry ry c).natAbs := by
      rw [hym]; exact hint.2.1.1
    have hf₅ : Fits w (P + 1) := hfit.of_le (by have := hint.2.2; unfold blockEnd at this; omega)
    by_cases hz : st.table.entry ry c = 0
    · -- A zero entry: skip the row.
      have hlen0 : y.mem (P + 1) = 0 := by rw [hlen, hz, Int.natAbs_zero, digitLen_zero]
      wram_exec [hypflag, hry, hflag, hyzero, hyone, hync, hycol, hybase, hP', hlen0]
      refine ⟨⟨by wram_simp [hym], by wram_simp [hynr, hnr], by wram_simp [hync, hnc],
        by wram_simp [hycol, hcol], by wram_simp [hybase, hbase], by wram_simp [hypflag, hpflag],
        by wram_simp [hyone, hone], by wram_simp [hyzero, hzero], by wram_simp; omega,
        Or.inl ⟨by wram_simp [hpm.1], fun r' hr' => ?_⟩⟩, by wram_simp; omega⟩
      rw [Data.set_regs, Function.update_self] at hr'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with h | rfl
      · exact hpm.2 r' h
      · exact pivotPred_of_eq_zero hz
    · -- The pivot row.
      have hpos : 0 < digitLen w (st.table.entry ry c).natAbs :=
        digitLen_pos hw (Int.natAbs_pos.mpr hz)
      obtain ⟨L, hL⟩ : ∃ L, digitLen w (st.table.entry ry c).natAbs = L := ⟨_, rfl⟩
      rw [hL] at hlen hpos
      wram_exec [hypflag, hry, hflag, hyzero, hyone, hync, hycol, hybase, hP', hlen, hynr]
      have hpred := pivotPred_of_ne_zero hmem hz
      refine ⟨⟨by wram_simp [hym], by wram_simp [hynr, hnr], by wram_simp [hync, hnc],
        by wram_simp [hycol, hcol], by wram_simp [hybase, hbase], by wram_simp [hypflag, hpflag],
        by wram_simp [hyone, hone], by wram_simp [hyzero, hzero], ?_, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩,
        ?_⟩
      · wram_simp [hynr]; exact le_rfl
      · wram_simp; omega
      · wram_simp [hynr]
      · wram_simp; exact hpred
      · wram_simp; exact hpm.2
      · wram_simp [hynr]; omega

/-- No candidate row: `findPivotRow` returns `none`. -/
theorem findPivotRow_eq_none_of {st : BareissState} {c : ℕ}
    (h : ∀ r < st.table.numRows, pivotPred st c r = false) : findPivotRow st c = none := by
  rw [findPivotRow_eq, List.find?_eq_none]
  intro r hr
  rw [h r (List.mem_range.mp hr)]
  exact Bool.false_ne_true

/-- The first candidate row is the result of `findPivotRow`. -/
theorem findPivotRow_eq_some_of {st : BareissState} {c p : ℕ} (hp : p < st.table.numRows)
    (h₁ : pivotPred st c p = true) (h₂ : ∀ r < p, pivotPred st c r = false) :
    findPivotRow st c = some p := by
  rw [findPivotRow_eq, List.find?_range_eq_some]
  exact ⟨h₁, List.mem_range.mpr hp, fun r hr => by rw [h₂ r hr]; rfl⟩

/-- **The pivot search.** For the table `T` at `tA` and the flags of the state at `pF`, below
`f`, the search leaves in `piv` the row found by `findPivotRow st c`, or `m` if there is none,
within `16 m + 4` instructions, without writing memory. -/
theorem search_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 95) {st : BareissState} {c tA pF f : ℕ}
    (hnr : x.regs nr = st.table.numRows) (hnc : x.regs nc = st.table.numCols)
    (hcol : x.regs col = c) (hc : c < st.table.numCols) (hbase : x.regs base = tA + 2)
    (hpflag : x.regs pflag = pF) (hone : x.regs one = 1) (hzero : x.regs zero = 0)
    (hT : IntTableAt w x.mem tA st.table f) (hfl : WordsAt x.mem pF (pivotFlags st) f)
    (hfit : Fits w f) :
    ∃ y, ExecWithin w search x y (16 * st.table.numRows + 4) ∧ y.mem = x.mem ∧
      y.regs piv = (findPivotRow st c).getD st.table.numRows := by
  unfold search
  wram_exec [hnr]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs nr = st.table.numRows := by subst hx₁; wram_simp [hnr]
  have e₂ : x₁.regs nc = st.table.numCols := by subst hx₁; wram_simp [hnc]
  have e₃ : x₁.regs col = c := by subst hx₁; wram_simp [hcol]
  have e₄ : x₁.regs base = tA + 2 := by subst hx₁; wram_simp [hbase]
  have e₅ : x₁.regs pflag = pF := by subst hx₁; wram_simp [hpflag]
  have e₆ : x₁.regs one = 1 := by subst hx₁; wram_simp [hone]
  have e₇ : x₁.regs zero = 0 := by subst hx₁; wram_simp [hzero]
  have em : x₁.mem = x.mem := by subst hx₁; rfl
  have e₈ : x₁.regs srow = 0 := by subst hx₁; wram_simp
  have e₉ : x₁.regs piv = st.table.numRows := by subst hx₁; wram_simp [hnr]
  have hI : SearchInv st c x₁ x₁ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega,
      Or.inl ⟨e₉, fun r' hr' => absurd hr' (by omega)⟩⟩
  obtain ⟨y, hy, hyI, hyc⟩ := ExecWithin.loop_invariant (cond := .lt srow nr)
    (body := searchBody) (SearchInv st c x₁) (fun y => st.table.numRows - y.regs srow)
    (fun y hy hcond => search_step hw e₁ e₂ e₃ hc e₄ e₅ e₆ e₇ (em ▸ hT) (em ▸ hfl) hfit y hy hcond)
    hI
  refine WP.of_execWithin hy ?_
  obtain ⟨hym, hynr, -, -, -, -, -, -, hyr, hcase⟩ := hyI
  rw [Cond.holds_lt, hynr, e₁] at hyc
  refine ⟨by rw [e₈]; omega, by rw [hym, em], ?_⟩
  rcases hcase with ⟨hp, hall⟩ | ⟨hp, -, h₁, h₂⟩
  · rw [findPivotRow_eq_none_of fun r hr => hall r (by omega), hp]; rfl
  · rw [findPivotRow_eq_some_of hp h₁ h₂]; rfl

/-! #### The new table -/

/-- A register at or above the bank is none of the bank registers set by the step. -/
theorem bank_ne {q : Fin 95} (hq : 57 ≤ q.val) :
    q ≠ ePa ∧ q ≠ ePb ∧ q ≠ ePc ∧ q ≠ ePd ∧ q ≠ ePe ∧ q ≠ eBeta ∧ q ≠ eHalf ∧ q ≠ eFrontier ∧
      q ≠ cSrc ∧ q ≠ cDst ∧ q ≠ cLen := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The registers at or above the bank, other than those in `S`, are those of `x₀`. -/
def Frozen (S : List (Fin 95)) (x₀ y : Data 95) : Prop :=
  ∀ q : Fin 95, 57 ≤ q.val → q ∉ S → y.regs q = x₀.regs q

/-- The registers written by the loops over the rows and columns. -/
def loopRegs : List (Fin 95) := [addr, tmp, epj, val, frontier, jj, ii, rowi, nrowi, eic]

/-- Frozen registers compose. -/
theorem Frozen.trans {S : List (Fin 95)} {x₀ y z : Data 95} (h₁ : Frozen S x₀ y)
    (h₂ : Frozen S y z) : Frozen S x₀ z :=
  fun q hq hS => (h₂ q hq hS).trans (h₁ q hq hS)

/-- Entry `(i', j')` of the new table is done: its pointer cell at `f + 2 + (i' n + j')` holds the
old pointer of `e_pj'` for the pivot row, and otherwise the address, at or above `F₀`, of the
new integer `stepEntry st c p₀ i' j'`, which lies below the frontier. -/
def CellDone (w : ℕ) (st : BareissState) (c p₀ tA n f F₀ : ℕ) (M : ℕ → ℕ) (y : Data 95)
    (i' j' : ℕ) : Prop :=
  (i' = p₀ ∧ y.mem (f + 2 + (i' * n + j')) = M (tA + 2 + (p₀ * n + j'))) ∨
    (i' ≠ p₀ ∧ F₀ ≤ y.mem (f + 2 + (i' * n + j')) ∧
      IntAt w y.mem (y.mem (f + 2 + (i' * n + j'))) (stepEntry st c p₀ i' j') (y.regs frontier))

/-- A done entry stays done when memory below the frontier is unchanged and the frontier
grows. -/
theorem CellDone.of_mem {w : ℕ} {st : BareissState} {c p₀ tA n f F₀ : ℕ} {M : ℕ → ℕ}
    {y z : Data 95} {i' j' : ℕ} (h : CellDone w st c p₀ tA n f F₀ M y i' j')
    (hcell : f + 2 + (i' * n + j') < F₀) (hF₀ : F₀ ≤ y.regs frontier)
    (hF : y.regs frontier ≤ z.regs frontier) (hm : ∀ a < y.regs frontier, z.mem a = y.mem a) :
    CellDone w st c p₀ tA n f F₀ M z i' j' := by
  have hc : z.mem (f + 2 + (i' * n + j')) = y.mem (f + 2 + (i' * n + j')) := hm _ (by omega)
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
  · exact Or.inl ⟨h₁, hc.trans h₂⟩
  · refine Or.inr ⟨h₁, hc ▸ h₂, ?_⟩
    rw [hc]
    exact (h₃.mono_mem hm).mono hF

/-- A done entry stays done after a write below `F₀` to another pointer cell. -/
theorem CellDone.of_write {w : ℕ} {st : BareissState} {c p₀ tA n f F₀ : ℕ} {M : ℕ → ℕ}
    {y z : Data 95} {i' j' a v : ℕ} (h : CellDone w st c p₀ tA n f F₀ M y i' j')
    (ha : a ≠ f + 2 + (i' * n + j')) (haF : a < F₀) (hm : z.mem = Function.update y.mem a v)
    (hF : z.regs frontier = y.regs frontier) : CellDone w st c p₀ tA n f F₀ M z i' j' := by
  have hc : z.mem (f + 2 + (i' * n + j')) = y.mem (f + 2 + (i' * n + j')) := by
    rw [hm, Function.update_of_ne ha.symm]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
  · exact Or.inl ⟨h₁, hc.trans h₂⟩
  · refine Or.inr ⟨h₁, hc ▸ h₂, ?_⟩
    rw [hc, hF]
    exact h₃.frame fun b hb _ => by rw [hm, Function.update_of_ne (by omega)]

/-- The invariant of the loop over the columns `j` of row `i`, from the data `x₀` at the start of
the loop over the rows: the entries before `(i, j)` are done, and the frontier has advanced by at
most `E` cells per entry. -/
def RowInv (w : ℕ) (st : BareissState) (c p₀ tA m n f F₀ E i : ℕ) (M : ℕ → ℕ) (x₀ : Data 95)
    (j : ℕ) (y : Data 95) : Prop :=
  Frozen loopRegs x₀ y ∧ y.regs ii = i ∧ y.regs rowi = tA + 2 + i * n ∧
    y.regs nrowi = f + 2 + i * n ∧ y.regs eic = M (tA + 2 + (i * n + c)) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + (i * n + j) * E ∧
    (∀ a < f, y.mem a = M a) ∧ y.mem f = m ∧ y.mem (f + 1) = n ∧
    ∀ i' j', j' < n → (i' < i ∨ i' = i ∧ j' < j) → CellDone w st c p₀ tA n f F₀ M y i' j'

/-- Storing the new pointer `V` of entry `(i, j)` completes it. -/
private theorem cellStore_exec {w : ℕ} {st : BareissState} {c p₀ tA m n f F₀ E i jv V : ℕ}
    {M : ℕ → ℕ} {x₀ y : Data 95} (hj : jv < n) (hi : i < m) (hF₀ : F₀ = f + 2 + m * n)
    (hfit : Fits w (F₀ + m * n * E)) (hfz : Frozen loopRegs x₀ y) (hyi : y.regs ii = i)
    (hyrowi : y.regs rowi = tA + 2 + i * n) (hynrowi : y.regs nrowi = f + 2 + i * n)
    (hyeic : y.regs eic = M (tA + 2 + (i * n + c))) (hyjj : y.regs jj = jv)
    (hyone : y.regs one = 1) (hyval : y.regs val = V) (hF₀y : F₀ ≤ y.regs frontier)
    (hyF : y.regs frontier ≤ F₀ + (i * n + (jv + 1)) * E) (hyM : ∀ a < f, y.mem a = M a)
    (hyf : y.mem f = m) (hyf1 : y.mem (f + 1) = n)
    (hold : ∀ i' j', j' < n → (i' < i ∨ i' = i ∧ j' < jv) →
      CellDone w st c p₀ tA n f F₀ M y i' j')
    (hnew : (i = p₀ ∧ V = M (tA + 2 + (p₀ * n + jv))) ∨
      (i ≠ p₀ ∧ F₀ ≤ V ∧ IntAt w y.mem V (stepEntry st c p₀ i jv) (y.regs frontier))) :
    ∃ z, ExecWithin w cellStore y z 3 ∧ RowInv w st c p₀ tA m n f F₀ E i M x₀ (jv + 1) z ∧
      z.regs jj = jv + 1 := by
  have hidx := idx_lt hi hj
  have hf₁ : Fits w (f + 2 + i * n + jv) := hfit.of_le (by omega)
  have hf₂ : Fits w (jv + 1) := hfit.of_le (by omega)
  unfold cellStore
  wram_exec [hynrowi, hyjj, hyval, hyone]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp [hyi], by wram_simp [hyrowi], by wram_simp [hynrowi],
    by wram_simp [hyeic], by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_,
    fun i' j' hj' hlex => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨h₁, -, -, -, -, h₆, -⟩ := hS'
    wram_simp
    exact hfz q hq hS
  · wram_simp; exact hyM a ha
  · wram_simp; exact hyf
  · wram_simp; exact hyf1
  · by_cases hcur : i' = i ∧ j' = jv
    · obtain ⟨rfl, rfl⟩ := hcur
      rcases hnew with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
      · left
        refine ⟨h₁, ?_⟩
        wram_simp
        exact h₂
      · right
        refine ⟨h₁, by wram_simp; exact h₂, ?_⟩
        wram_simp
        exact h₃.frame fun b hb _ => by rw [Function.update_of_ne (by omega)]
    · have hlex' : i' < i ∨ i' = i ∧ j' < jv := by omega
      have hlt := idx_lt_idx hj' hlex'
      refine (hold i' j' hj' hlex').of_write (a := f + 2 + i * n + jv) (v := V) (by omega)
        (by omega) ?_ ?_
      · wram_simp
      · wram_simp

/-- **One entry of the new table.** In the pivot row the old pointer of `e_pj` is kept; in
another row `BareissEntry` computes `(e_pc e_ij - e_ic e_pj) / Δ` at the frontier. -/
private theorem cell_step {w : ℕ} (hw : 2 ≤ w) {st : BareissState} {c p₀ tA Pdet m n f F₀ S i : ℕ}
    {M : ℕ → ℕ} {x₀ : Data 95} (hm : st.table.numRows = m) (hn : st.table.numCols = n)
    (hp₀ : p₀ < m) (hi : i < m) (hc : c < n)
    (hT : IntTableAt w M tA st.table f) (hdet : IntAt w M Pdet st.pivotDet f)
    (hdet0 : st.pivotDet ≠ 0) (hdetS : st.pivotDet.natAbs ≤ S)
    (hS : ∀ i < m, ∀ j < n, (st.table.entry i j).natAbs ≤ S)
    (hdvd : ∀ j < n, i ≠ p₀ → st.pivotDet ∣ st.table.entry p₀ c * st.table.entry i j -
      st.table.entry i c * st.table.entry p₀ j)
    (hF₀ : F₀ = f + 2 + m * n) (hx₀nc : x₀.regs nc = n)
    (hx₀rowp : x₀.regs rowp = tA + 2 + p₀ * n) (hx₀pv : x₀.regs pv = M (tA + 2 + (p₀ * n + c)))
    (hx₀pdet : x₀.regs pdet = Pdet) (hx₀piv : x₀.regs piv = p₀)
    (hx₀beta : x₀.regs beta = radix w) (hx₀half : x₀.regs half = w / 2)
    (hx₀one : x₀.regs one = 1) {E : ℕ} (hE : BareissEntry.alloc (Nat.log 2 S + 1) = E)
    (hfit : Fits w (F₀ + m * n * E)) (y : Data 95)
    (hy : RowInv w st c p₀ tA m n f F₀ E i M x₀ (y.regs jj) y) (hj : y.regs jj < n) :
    ∃ z, ExecWithin w cellBody y z (BareissEntry.time (Nat.log 2 S + 1) + 20) ∧
      RowInv w st c p₀ tA m n f F₀ E i M x₀ (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨hfz, hyi, hyrowi, hynrowi, hyeic, hF₀y, hyF, hyM, hyf, hyf1, hdone⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjv] at hj hyF hdone ⊢
  have hync : y.regs nc = n := (hfz nc (by decide) (by decide)).trans hx₀nc
  have hyrowp : y.regs rowp = tA + 2 + p₀ * n := (hfz rowp (by decide) (by decide)).trans hx₀rowp
  have hypv : y.regs pv = M (tA + 2 + (p₀ * n + c)) :=
    (hfz pv (by decide) (by decide)).trans hx₀pv
  have hypdet : y.regs pdet = Pdet := (hfz pdet (by decide) (by decide)).trans hx₀pdet
  have hypiv : y.regs piv = p₀ := (hfz piv (by decide) (by decide)).trans hx₀piv
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF
  obtain ⟨-, hsz, -, -, hcell⟩ := hT
  rw [hm, hn] at hsz hcell
  have hidx := idx_lt hi hj
  have hpidx := idx_lt hp₀ hj
  have hcidx := idx_lt hi hc
  have hpcidx := idx_lt hp₀ hc
  have hnext : (i * n + (jv + 1)) * E ≤ m * n * E := Nat.mul_le_mul_right E (by omega)
  have hstepE : (i * n + (jv + 1)) * E = (i * n + jv) * E + E := by ring
  have hf₁ : Fits w (tA + 2 + p₀ * n + jv) := hfit.of_le (by omega)
  have hf₂ : Fits w (tA + 2 + i * n + jv) := hfit.of_le (by omega)
  have hrd₁ : y.mem (tA + 2 + p₀ * n + jv) = M (tA + 2 + (p₀ * n + jv)) := by
    rw [hyM _ (by omega), Nat.add_assoc]
  unfold cellBody cellCompute
  by_cases hip : i = p₀
  · -- The pivot row: keep the old pointer of `e_pj`.
    subst hip
    wram_exec [hyrowp, hjv, hrd₁, hyi, hypiv]
    refine WP.name fun y₁ hy₁ => ?_
    wram_call (cellStore_exec (st := st) (c := c) (p₀ := i) (tA := tA) (E := E) (M := M) (x₀ := x₀)
      (V := M (tA + 2 + (i * n + jv))) hj hi hF₀ hfit
      (fun q hq hS => by
        have hS' := hS
        simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
        obtain ⟨h₁, -, h₃, h₄, -, -, -⟩ := hS'
        subst hy₁; wram_simp; exact hfz q hq hS)
      (by subst hy₁; wram_simp [hyi]) (by subst hy₁; wram_simp [hyrowi])
      (by subst hy₁; wram_simp [hynrowi]) (by subst hy₁; wram_simp [hyeic])
      (by subst hy₁; wram_simp [hjv]) (by subst hy₁; wram_simp [hyone])
      (by subst hy₁; wram_simp) (by subst hy₁; wram_simp [hFy]; omega)
      (by subst hy₁; wram_simp [hFy]; omega) (by subst hy₁; wram_simp; exact hyM)
      (by subst hy₁; wram_simp; exact hyf) (by subst hy₁; wram_simp; exact hyf1)
      (fun i' j' hj' hlex => by
        subst hy₁
        refine (hdone i' j' hj' hlex).of_mem (by have := idx_lt_idx hj' hlex; omega)
          (by rw [hFy]; exact hF₀y) (le_of_eq (by wram_simp)) (fun a _ => by wram_simp))
      (Or.inl ⟨rfl, rfl⟩)) with z ⟨hzI, hzj⟩
    exact ⟨by omega, hzI, hzj⟩
  · -- Another row: the new integer `(e_pc e_ij - e_ic e_pj) / Δ`.
    obtain ⟨Pij, hPij⟩ : ∃ P, M (tA + 2 + (i * n + jv)) = P := ⟨_, rfl⟩
    have hrd₂ : y.mem (tA + 2 + i * n + jv) = Pij := by
      rw [hyM _ (by omega), Nat.add_assoc, hPij]
    wram_exec [hyrowp, hjv, hrd₁, hyi, hypiv, hip, hyrowi, hrd₂, hypv, hyeic, hypdet, hybeta,
      hyhalf, hFy]
    refine WP.name fun y₁ hy₁ => ?_
    have e₁ : y₁.regs ePa = M (tA + 2 + (p₀ * n + c)) := by subst hy₁; wram_simp [hypv]
    have e₂ : y₁.regs ePb = Pij := by subst hy₁; wram_simp
    have e₃ : y₁.regs ePc = M (tA + 2 + (i * n + c)) := by subst hy₁; wram_simp [hyeic]
    have e₄ : y₁.regs ePd = M (tA + 2 + (p₀ * n + jv)) := by subst hy₁; wram_simp
    have e₅ : y₁.regs ePe = Pdet := by subst hy₁; wram_simp [hypdet]
    have e₆ : y₁.regs eBeta = radix w := by subst hy₁; wram_simp [hybeta]
    have e₇ : y₁.regs eHalf = w / 2 := by subst hy₁; wram_simp [hyhalf]
    have e₈ : y₁.regs eFrontier = Fy := by subst hy₁; wram_simp [hFy]
    have em : y₁.mem = y.mem := by subst hy₁; rfl
    have hmM : ∀ a < f, y₁.mem a = M a := fun a ha => by rw [em, hyM a ha]
    have hfF : f ≤ Fy := by omega
    have hint : ∀ {P : ℕ} {z : ℤ}, IntAt w M P z f → IntAt w y₁.mem P z Fy :=
      fun h => (h.mono_mem hmM).mono hfF
    wram_call (BareissEntry.exec hw (y₁.comap (natBank (k := 57) (n := 95) (by norm_num)))
      (a := st.table.entry p₀ c) (b := st.table.entry i jv) (c := st.table.entry i c)
      (d := st.table.entry p₀ jv) (e := st.pivotDet) (S := S) (f := Fy) e₆ e₇ e₈
      (by show IntAt w y₁.mem (y₁.regs ePa) _ Fy; rw [e₁]; exact hint (hcell p₀ hp₀ c hc))
      (by show IntAt w y₁.mem (y₁.regs ePb) _ Fy; rw [e₂, ← hPij]; exact hint (hcell i hi jv hj))
      (by show IntAt w y₁.mem (y₁.regs ePc) _ Fy; rw [e₃]; exact hint (hcell i hi c hc))
      (by show IntAt w y₁.mem (y₁.regs ePd) _ Fy; rw [e₄]; exact hint (hcell p₀ hp₀ jv hj))
      (by show IntAt w y₁.mem (y₁.regs ePe) _ Fy; rw [e₅]; exact hint hdet) hdet0
      (hdvd jv hj hip) (hS p₀ hp₀ c hc) (hS i hi jv hj) (hS i hi c hc) (hS p₀ hp₀ jv hj) hdetS
      (by rw [hE]; exact hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hint₂, hhi₂, hmem₂⟩, hout₂⟩
    obtain ⟨R, hR⟩ : ∃ R, y₂.regs eRes = R := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs eFrontier = F := ⟨_, rfl⟩
    have hres₂' : Fy ≤ R := hR ▸ hres₂
    have hint₂' : IntAt w y₂.mem R (stepEntry st c p₀ i jv) F₂ := by
      unfold stepEntry
      rw [ite_eq_right hip]
      exact hR ▸ hF₂ ▸ hint₂
    have hhi₂' : F₂ ≤ Fy + E := by rw [← hE]; exact hF₂ ▸ hhi₂
    have hm₂ : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em]
    have hfz₂ : Frozen loopRegs x₀ y₂ := fun q hq hS => by
      have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨h₁, h₂, h₃, -, -, -, -⟩ := hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, -, -, -⟩ := bank_ne hq
      rw [hout₂ q (natBank_ne _ hq)]
      subst hy₁; wram_simp; exact hfz q hq hS
    have g : ∀ q : Fin 95, 57 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
      hout₂ q (natBank_ne _ hq)
    wram_exec [hR, hF₂]
    refine WP.name fun y₃ hy₃ => ?_
    have hy₃F : y₃.regs frontier = F₂ := by subst hy₃; wram_simp
    have hy₃V : y₃.regs val = R := by subst hy₃; wram_simp
    have hy₃M : y₃.mem = y₂.mem := by subst hy₃; rfl
    have hy₃q : ∀ q : Fin 95, 57 ≤ q.val → q ≠ val → q ≠ frontier → y₃.regs q = y₁.regs q := by
      intro q hq h₁ h₂
      rw [← g q hq]
      subst hy₃; wram_simp
    have hfz₃ : Frozen loopRegs x₀ y₃ := fun q hq hS => by
      have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨-, -, -, h₄, h₅, -, -⟩ := hS'
      rw [hy₃q q hq h₄ h₅, ← g q hq]
      exact hfz₂ q hq hS
    have hy₁r : ∀ q : Fin 95, 57 ≤ q.val → q ≠ addr → q ≠ tmp → q ≠ epj →
        y₁.regs q = y.regs q := by
      intro q hq h₁ h₂ h₃
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, -, -, -⟩ := bank_ne hq
      subst hy₁; wram_simp
    have hy₃r : ∀ q : Fin 95, 57 ≤ q.val → q ≠ addr → q ≠ tmp → q ≠ epj → q ≠ val →
        q ≠ frontier → y₃.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
      rw [hy₃q q hq h₄ h₅, hy₁r q hq h₁ h₂ h₃]
    have hF₂lo : Fy ≤ F₂ := by have := hint₂'.lt; omega
    have hy₃mem : ∀ a < Fy, y₃.mem a = y.mem a := fun a ha => by rw [hy₃M, hm₂ a ha]
    wram_call (cellStore_exec (st := st) (c := c) (p₀ := p₀) (tA := tA) (E := E) (M := M)
      (x₀ := x₀) (V := R) hj hi hF₀ hfit hfz₃
      (by rw [hy₃r ii (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hyi])
      (by rw [hy₃r rowi (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hyrowi])
      (by rw [hy₃r nrowi (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hynrowi])
      (by rw [hy₃r eic (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hyeic])
      (by rw [hy₃r jj (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hjv])
      (by rw [hy₃r one (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hyone])
      hy₃V (by rw [hy₃F]; omega) (by rw [hy₃F]; omega)
      (fun a ha => by rw [hy₃mem a (by omega)]; exact hyM a ha)
      (by rw [hy₃mem f (by omega)]; exact hyf)
      (by rw [hy₃mem (f + 1) (by omega)]; exact hyf1)
      (fun i' j' hj' hlex => (hdone i' j' hj' hlex).of_mem
        (by have := idx_lt_idx hj' hlex; omega) (by rw [hFy]; exact hF₀y)
        (by rw [hFy, hy₃F]; exact hF₂lo) (fun a ha => by rw [hFy] at ha; exact hy₃mem a ha))
      (Or.inr ⟨hip, by omega, by rw [hy₃M, hy₃F]; exact hint₂'⟩))
      with z ⟨hzI, hzj⟩
    refine ⟨?_, hzI, hzj⟩
    unfold BareissEntry.time
    omega


/-- The invariant of the loop over the rows: the rows before `i` are done, and the frontier has
advanced by at most `E` cells per entry. -/
def RowsInv (w : ℕ) (st : BareissState) (c p₀ tA m n f F₀ E : ℕ) (M : ℕ → ℕ) (x₀ : Data 95)
    (i : ℕ) (y : Data 95) : Prop :=
  Frozen loopRegs x₀ y ∧ F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + i * n * E ∧
    (∀ a < f, y.mem a = M a) ∧ y.mem f = m ∧ y.mem (f + 1) = n ∧
    ∀ i' < i, ∀ j' < n, CellDone w st c p₀ tA n f F₀ M y i' j'

/-- **One row of the new table.** -/
private theorem row_step {w : ℕ} (hw : 2 ≤ w) {st : BareissState} {c p₀ tA Pdet m n f F₀ S : ℕ}
    {M : ℕ → ℕ} {x₀ : Data 95} (hm : st.table.numRows = m) (hn : st.table.numCols = n)
    (hp₀ : p₀ < m) (hc : c < n)
    (hT : IntTableAt w M tA st.table f) (hdet : IntAt w M Pdet st.pivotDet f)
    (hdet0 : st.pivotDet ≠ 0) (hdetS : st.pivotDet.natAbs ≤ S)
    (hS : ∀ i < m, ∀ j < n, (st.table.entry i j).natAbs ≤ S)
    (hdvd : ∀ i < m, ∀ j < n, i ≠ p₀ → st.pivotDet ∣ st.table.entry p₀ c * st.table.entry i j -
      st.table.entry i c * st.table.entry p₀ j)
    (hF₀ : F₀ = f + 2 + m * n) (hx₀nc : x₀.regs nc = n) (hx₀nbase : x₀.regs nbase = f + 2)
    (hx₀base : x₀.regs base = tA + 2) (hx₀col : x₀.regs col = c)
    (hx₀rowp : x₀.regs rowp = tA + 2 + p₀ * n) (hx₀pv : x₀.regs pv = M (tA + 2 + (p₀ * n + c)))
    (hx₀pdet : x₀.regs pdet = Pdet) (hx₀piv : x₀.regs piv = p₀)
    (hx₀beta : x₀.regs beta = radix w) (hx₀half : x₀.regs half = w / 2)
    (hx₀one : x₀.regs one = 1) {E : ℕ} (hE : BareissEntry.alloc (Nat.log 2 S + 1) = E)
    (hfit : Fits w (F₀ + m * n * E)) (y : Data 95)
    (hy : RowsInv w st c p₀ tA m n f F₀ E M x₀ (y.regs ii) y) (hi : y.regs ii < m) :
    ∃ z, ExecWithin w rowBody y z (n * (BareissEntry.time (Nat.log 2 S + 1) + 22) + 9) ∧
      RowsInv w st c p₀ tA m n f F₀ E M x₀ (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨hfz, hF₀y, hyF, hyM, hyf, hyf1, hdone⟩ := hy
  obtain ⟨iv, hiv⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hiv] at hi hyF hdone ⊢
  have hync : y.regs nc = n := (hfz nc (by decide) (by decide)).trans hx₀nc
  have hynbase : y.regs nbase = f + 2 := (hfz nbase (by decide) (by decide)).trans hx₀nbase
  have hybase : y.regs base = tA + 2 := (hfz base (by decide) (by decide)).trans hx₀base
  have hycol : y.regs col = c := (hfz col (by decide) (by decide)).trans hx₀col
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hsz : tA + 2 + m * n ≤ f := by have := hT.2.1; rw [hm, hn] at this; exact this
  have hcidx := idx_lt hi hc
  have hmn : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
  have hf₁ : Fits w (iv * n) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2 + iv * n) := hfit.of_le (by omega)
  have hf₃ : Fits w (tA + 2 + iv * n) := hfit.of_le (by omega)
  have hf₄ : Fits w (tA + 2 + iv * n + c) := hfit.of_le (by omega)
  have hf₅ : Fits w (iv + 1) := hfit.of_le (by omega)
  have hrd : y.mem (tA + 2 + iv * n + c) = M (tA + 2 + (iv * n + c)) := by
    rw [hyM _ (by omega), Nat.add_assoc]
  unfold rowBody
  wram_exec [hiv, hync, hynbase, hybase, hycol, hrd]
  refine WP.name fun y₁ hy₁ => ?_
  have hj₀ : y₁.regs jj = 0 := by subst hy₁; wram_simp
  have hI₁ : RowInv w st c p₀ tA m n f F₀ E iv M x₀ (y₁.regs jj) y₁ := by
    rw [hj₀]
    refine ⟨fun q hq hS => ?_, by subst hy₁; wram_simp [hiv], by subst hy₁; wram_simp,
      by subst hy₁; wram_simp, by subst hy₁; wram_simp, by subst hy₁; wram_simp; exact hF₀y,
      by subst hy₁; wram_simp; exact hyF,
      fun a ha => by subst hy₁; wram_simp; exact hyM a ha, by subst hy₁; wram_simp; exact hyf,
      by subst hy₁; wram_simp; exact hyf1, fun i' j' hj' hlex => ?_⟩
    · have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨h₁, h₂, -, -, -, h₆, -, h₈, h₉, h₁₀⟩ := hS'
      subst hy₁; wram_simp; exact hfz q hq hS
    · have hi' : i' < iv := by omega
      have := idx_lt hi' hj'
      have hlt : i' < m := by omega
      exact (hdone i' hi' j' hj').of_mem (by have := idx_lt hlt hj'; omega) hF₀y
        (le_of_eq (by subst hy₁; wram_simp)) (fun a _ => by subst hy₁; wram_simp)
  obtain ⟨y₂, hy₂, hI₂, hj₂⟩ := ExecWithin.loop_count (index := jj) (limit := nc) (N := n)
    (T := BareissEntry.time (Nat.log 2 S + 1) + 20) (body := cellBody)
    (fun j y => RowInv w st c p₀ tA m n f F₀ E iv M x₀ j y)
    (fun y hy => (hy.1 nc (by decide) (by decide)).trans hx₀nc)
    (fun y hy hj => cell_step hw hm hn hp₀ hi hc hT hdet hdet0 hdetS hS (hdvd iv hi) hF₀ hx₀nc
      hx₀rowp hx₀pv hx₀pdet hx₀piv hx₀beta hx₀half hx₀one hE hfit y hy hj)
    (by rw [hj₀]; omega) hI₁
  rw [hj₀] at hy₂
  obtain ⟨hfz₂, hy₂i, -, -, -, hF₀₂, hF₂, hM₂, hf₂', hf1₂, hdone₂⟩ := hI₂
  have hy₂one : y₂.regs one = 1 := (hfz₂ one (by decide) (by decide)).trans hx₀one
  refine WP.of_execWithin hy₂ ?_
  wram_exec [hy₂i, hy₂one]
  have hrow : (iv * n + n) * E = (iv + 1) * n * E := by ring
  have htime : (n - 0) * (BareissEntry.time (Nat.log 2 S + 1) + 20 + 2) =
      n * (BareissEntry.time (Nat.log 2 S + 1) + 22) := by rw [Nat.sub_zero]
  refine ⟨by omega, ⟨fun q hq hS => ?_, by wram_simp; exact hF₀₂,
    by wram_simp; rw [← hrow]; exact hF₂, fun a ha => by wram_simp; exact hM₂ a ha,
    by wram_simp; exact hf₂', by wram_simp; exact hf1₂, fun i' hi' j' hj' => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨-, -, -, -, -, -, h₇, -, -, -⟩ := hS'
    wram_simp; exact hfz₂ q hq hS
  · have hlt : i' < m := by omega
    exact (hdone₂ i' j' hj' (by omega)).of_mem (by have := idx_lt hlt hj'; omega) hF₀₂
      (le_of_eq (by wram_simp)) (fun a _ => by wram_simp)

/-- **The rows of the new table.** From the start of the loop over the rows, where `ii = 0`,
every entry of the new table is done. -/
private theorem rows_exec {w : ℕ} (hw : 2 ≤ w) {st : BareissState} {c p₀ tA Pdet m n f F₀ S : ℕ}
    {M : ℕ → ℕ} {x₀ : Data 95} (hm : st.table.numRows = m) (hn : st.table.numCols = n)
    (hp₀ : p₀ < m) (hc : c < n)
    (hT : IntTableAt w M tA st.table f) (hdet : IntAt w M Pdet st.pivotDet f)
    (hdet0 : st.pivotDet ≠ 0) (hdetS : st.pivotDet.natAbs ≤ S)
    (hS : ∀ i < m, ∀ j < n, (st.table.entry i j).natAbs ≤ S)
    (hdvd : ∀ i < m, ∀ j < n, i ≠ p₀ → st.pivotDet ∣ st.table.entry p₀ c * st.table.entry i j -
      st.table.entry i c * st.table.entry p₀ j)
    (hF₀ : F₀ = f + 2 + m * n) (hx₀nr : x₀.regs nr = m) (hx₀nc : x₀.regs nc = n)
    (hx₀nbase : x₀.regs nbase = f + 2) (hx₀base : x₀.regs base = tA + 2)
    (hx₀col : x₀.regs col = c) (hx₀rowp : x₀.regs rowp = tA + 2 + p₀ * n)
    (hx₀pv : x₀.regs pv = M (tA + 2 + (p₀ * n + c))) (hx₀pdet : x₀.regs pdet = Pdet)
    (hx₀piv : x₀.regs piv = p₀) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2) (hx₀one : x₀.regs one = 1) {E : ℕ}
    (hE : BareissEntry.alloc (Nat.log 2 S + 1) = E) (hfit : Fits w (F₀ + m * n * E))
    (hx₀i : x₀.regs ii = 0) (hx₀F : x₀.regs frontier = F₀) (hx₀M : ∀ a < f, x₀.mem a = M a)
    (hx₀f : x₀.mem f = m) (hx₀f1 : x₀.mem (f + 1) = n) :
    ∃ y, ExecWithin w rowsLoop x₀ y
        (m * (n * (BareissEntry.time (Nat.log 2 S + 1) + 22) + 11) + 2) ∧
      RowsInv w st c p₀ tA m n f F₀ E M x₀ m y := by
  have hI : RowsInv w st c p₀ tA m n f F₀ E M x₀ (x₀.regs ii) x₀ := by
    rw [hx₀i]
    exact ⟨fun _ _ _ => rfl, by rw [hx₀F], by rw [hx₀F]; omega, hx₀M, hx₀f, hx₀f1,
      fun i' hi' => absurd hi' (by omega)⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nr) (N := m)
    (T := n * (BareissEntry.time (Nat.log 2 S + 1) + 22) + 9) (body := rowBody)
    (fun i y => RowsInv w st c p₀ tA m n f F₀ E M x₀ i y)
    (fun y hy => (hy.1 nr (by decide) (by decide)).trans hx₀nr)
    (fun y hy hi => row_step hw hm hn hp₀ hc hT hdet hdet0 hdetS hS hdvd hF₀ hx₀nc hx₀nbase
      hx₀base hx₀col hx₀rowp hx₀pv hx₀pdet hx₀piv hx₀beta hx₀half hx₀one hE hfit y hy hi)
    (by rw [hx₀i]; omega) hI
  rw [hx₀i, Nat.sub_zero] at hy
  exact ⟨y, hy, hyI⟩


/-! #### The new state record -/

/-- `ArrayCopy` in the bank `0, …, 6`. -/
private theorem copy_exec {w : ℕ} (x : Data 95) {s d k : ℕ} (hs : x.regs cSrc = s)
    (hd : x.regs cDst = d) (hk : x.regs cLen = k) (h1 : Fits w 1) (hfs : Fits w (s + k))
    (hfd : Fits w (d + k)) (hdisj : s + k ≤ d) :
    ∃ y, ExecWithin w (ArrayCopy.program.rename (natBank (k := 7) (n := 95) (by norm_num))) x y
        (7 * k + 4) ∧
      y.mem = ArrayCopy.copyPrefix x.mem s d k ∧ ∀ q : Fin 95, 7 ≤ q.val → y.regs q = x.regs q := by
  have hs' : (x.comap (natBank (k := 7) (n := 95) (by norm_num))).regs ArrayCopy.src = s := hs
  have hd' : (x.comap (natBank (k := 7) (n := 95) (by norm_num))).regs ArrayCopy.dst = d := hd
  have hk' : (x.comap (natBank (k := 7) (n := 95) (by norm_num))).regs ArrayCopy.len = k := hk
  obtain ⟨y, hy, ⟨hm, -, -, -⟩, hout⟩ := ExecWithin.rename_post (natBank_injective _)
    (ArrayCopy.exec (x.comap (natBank (k := 7) (n := 95) (by norm_num))) h1
      (by rw [hs', hk']; exact hfs) (by rw [hd', hk']; exact hfd)
      (by rw [hs', hd', hk']; exact hdisj))
  refine ⟨y, by rw [hk'] at hy; exact hy, ?_, fun q hq => hout q (natBank_ne _ hq)⟩
  simp only [Data.comap_mem] at hm
  rw [hs', hd', hk'] at hm
  exact hm

/-- Reading a copied block. -/
theorem copyPrefix_get {mem : ℕ → ℕ} {s d k a : ℕ} (ha : a < k) :
    ArrayCopy.copyPrefix mem s d k (d + a) = mem (s + a) :=
  ArrayCopy.copyPrefix_read ha

/-- Reading outside a copied block. -/
theorem copyPrefix_out {mem : ℕ → ℕ} {s d k a : ℕ} (ha : a < d ∨ d + k ≤ a) :
    ArrayCopy.copyPrefix mem s d k a = mem a :=
  ArrayCopy.copyPrefix_outside (by omega)

/-- **Copy and put.** `copyPut` copies `L` words from `s` to `d ≥ s + L` and writes `V` at
`d + t`; it changes no register at or above the bank other than `addr`. -/
private theorem copyPut_exec {w : ℕ} (x : Data 95) {src dst len idx v : Fin 95}
    (h₁ : 57 ≤ src.val) (h₂ : 57 ≤ dst.val) (h₃ : 57 ≤ len.val) (h₄ : 57 ≤ idx.val)
    (h₅ : 57 ≤ v.val) (h₈ : v ≠ addr) {s d L t V : ℕ}
    (hs : x.regs src = s) (hd : x.regs dst = d) (hL : x.regs len = L) (ht : x.regs idx = t)
    (hV : x.regs v = V) (h1 : Fits w 1) (hfs : Fits w (s + L)) (hfd : Fits w (d + L))
    (hfdt : Fits w (d + t)) (hdisj : s + L ≤ d) :
    ∃ z, ExecWithin w (copyPut src dst len idx v) x z (7 * L + 9) ∧
      z.mem = Function.update (ArrayCopy.copyPrefix x.mem s d L) (d + t) V ∧
      ∀ q : Fin 95, 57 ≤ q.val → q ≠ addr → z.regs q = x.regs q := by
  obtain ⟨-, -, -, -, -, -, -, -, a₁, a₂, a₃⟩ := bank_ne h₁
  obtain ⟨-, -, -, -, -, -, -, -, b₁, b₂, b₃⟩ := bank_ne h₂
  obtain ⟨-, -, -, -, -, -, -, -, c₁, c₂, c₃⟩ := bank_ne h₃
  obtain ⟨-, -, -, -, -, -, -, -, d₁, d₂, d₃⟩ := bank_ne h₄
  obtain ⟨-, -, -, -, -, -, -, -, e₁, e₂, e₃⟩ := bank_ne h₅
  unfold copyPut
  wram_exec [hs, hd, hL]
  refine WP.name fun x₁ hx₁ => ?_
  wram_call (copy_exec (w := w) x₁ (s := s) (d := d) (k := L) (by subst hx₁; wram_simp)
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) h1 hfs hfd hdisj) with y ⟨hm, hr⟩
  have g : ∀ q : Fin 95, 57 ≤ q.val → y.regs q = x.regs q := by
    intro q hq
    obtain ⟨-, -, -, -, -, -, -, -, q₁, q₂, q₃⟩ := bank_ne hq
    rw [hr q (by omega)]; subst hx₁; wram_simp
  have hyd : y.regs dst = d := by rw [g dst h₂, hd]
  have hyt : y.regs idx = t := by rw [g idx h₄, ht]
  have hyV : y.regs v = V := by rw [g v h₅, hV]
  wram_exec [hyd, hyt, hyV]
  refine ⟨?_, fun q hq hqa => ?_⟩
  · simp only [Data.write_mem, Data.set_mem]
    rw [hm]
    subst hx₁; rfl
  · wram_simp
    exact g q hq

/-- The memory after the record, from the memories before and after its three copies. -/
private theorem record_mem {M₀ M₁ N₁ N₂ N₃ : ℕ → ℕ} {F₁ f Ppc k pR pC pF m p₀ c : ℕ}
    (hpR : pR + k ≤ F₁) (hpC : pC + k ≤ F₁) (hpF : pF + m ≤ F₁)
    (a₁ : ∀ a < F₁, M₁ a = M₀ a)
    (a₂ : M₁ F₁ = f ∧ M₁ (F₁ + 1) = Ppc ∧ M₁ (F₁ + 2) = k + 1 ∧ M₁ (F₁ + 3) = F₁ + 6 ∧
      M₁ (F₁ + 4) = F₁ + 6 + (k + 1) ∧ M₁ (F₁ + 5) = F₁ + 6 + (k + 1) + (k + 1))
    (hm₁ : N₁ = Function.update (ArrayCopy.copyPrefix M₁ pR (F₁ + 6) k) (F₁ + 6 + k) p₀)
    (hm₂ : N₂ = Function.update (ArrayCopy.copyPrefix N₁ pC (F₁ + 6 + (k + 1)) k)
      (F₁ + 6 + (k + 1) + k) c)
    (hm₃ : N₃ = Function.update (ArrayCopy.copyPrefix N₂ pF (F₁ + 6 + (k + 1) + (k + 1)) m)
      (F₁ + 6 + (k + 1) + (k + 1) + p₀) 1) :
    (∀ a < F₁, N₃ a = M₀ a) ∧
      N₃ F₁ = f ∧ N₃ (F₁ + 1) = Ppc ∧ N₃ (F₁ + 2) = k + 1 ∧ N₃ (F₁ + 3) = F₁ + 6 ∧
      N₃ (F₁ + 4) = F₁ + 6 + (k + 1) ∧ N₃ (F₁ + 5) = F₁ + 6 + (k + 1) + (k + 1) ∧
      (∀ a < k, N₃ (F₁ + 6 + a) = M₀ (pR + a)) ∧ N₃ (F₁ + 6 + k) = p₀ ∧
      (∀ a < k, N₃ (F₁ + 6 + (k + 1) + a) = M₀ (pC + a)) ∧ N₃ (F₁ + 6 + (k + 1) + k) = c ∧
      (∀ r < m, r ≠ p₀ → N₃ (F₁ + 6 + (k + 1) + (k + 1) + r) = M₀ (pF + r)) ∧
      N₃ (F₁ + 6 + (k + 1) + (k + 1) + p₀) = 1 := by
  have M₃ : ∀ a, (a < F₁ + 6 + (k + 1) + (k + 1) ∨ F₁ + 6 + (k + 1) + (k + 1) + m ≤ a) →
      a ≠ F₁ + 6 + (k + 1) + (k + 1) + p₀ → N₃ a = N₂ a := fun a ha hb => by
    rw [hm₃, Function.update_of_ne hb]; exact copyPrefix_out ha
  have M₂ : ∀ a, (a < F₁ + 6 + (k + 1) ∨ F₁ + 6 + (k + 1) + k ≤ a) →
      a ≠ F₁ + 6 + (k + 1) + k → N₂ a = N₁ a := fun a ha hb => by
    rw [hm₂, Function.update_of_ne hb]; exact copyPrefix_out ha
  have M₁' : ∀ a, (a < F₁ + 6 ∨ F₁ + 6 + k ≤ a) → a ≠ F₁ + 6 + k → N₁ a = M₁ a :=
    fun a ha hb => by rw [hm₁, Function.update_of_ne hb]; exact copyPrefix_out ha
  have low : ∀ a < F₁ + 6, N₃ a = M₁ a := fun a ha => by
    rw [M₃ a (by omega) (by omega), M₂ a (by omega) (by omega), M₁' a (by omega) (by omega)]
  refine ⟨fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_, fun a ha => ?_, ?_,
    fun r hr hrp => ?_, ?_⟩
  · rw [low a (by omega), a₁ a ha]
  · rw [low F₁ (by omega)]; exact a₂.1
  · rw [low (F₁ + 1) (by omega)]; exact a₂.2.1
  · rw [low (F₁ + 2) (by omega)]; exact a₂.2.2.1
  · rw [low (F₁ + 3) (by omega)]; exact a₂.2.2.2.1
  · rw [low (F₁ + 4) (by omega)]; exact a₂.2.2.2.2.1
  · rw [low (F₁ + 5) (by omega)]; exact a₂.2.2.2.2.2
  · rw [M₃ _ (by omega) (by omega), M₂ _ (by omega) (by omega), hm₁,
      Function.update_of_ne (by omega), copyPrefix_get ha, a₁ _ (by omega)]
  · rw [M₃ _ (by omega) (by omega), M₂ _ (by omega) (by omega), hm₁, Function.update_self]
  · rw [M₃ _ (by omega) (by omega), hm₂, Function.update_of_ne (by omega), copyPrefix_get ha,
      M₁' _ (by omega) (by omega), a₁ _ (by omega)]
  · rw [M₃ _ (by omega) (by omega), hm₂, Function.update_self]
  · rw [hm₃, Function.update_of_ne (by omega), copyPrefix_get hr, M₂ _ (by omega) (by omega),
      M₁' _ (by omega) (by omega), a₁ _ (by omega)]
  · rw [hm₃, Function.update_self]

/-- **The new state record.** At the frontier `F₁`, the record writes the six cells of the new
state, copies the `k` pivot rows from `pR` and the `k` pivot columns from `pC`, each followed by the
new pivot, and copies the `m` flags from `pF` with the flag of `p₀` set, all below the new
frontier `F₁ + 6 + 2 (k + 1) + m`. -/
private theorem record_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 95) {F₁ f Ppc k pR pC pF m p₀ c : ℕ}
    (hyF : y.regs frontier = F₁) (hyntp : y.regs ntp = f) (hypv : y.regs pv = Ppc)
    (hykk : y.regs kk = k) (hyprow : y.regs prow = pR) (hypcol : y.regs pcol = pC)
    (hypflag : y.regs pflag = pF) (hynr : y.regs nr = m) (hypiv : y.regs piv = p₀)
    (hycol : y.regs col = c) (hyone : y.regs one = 1) (hysix : y.regs six = 6)
    (hpR : pR + k ≤ F₁) (hpC : pC + k ≤ F₁) (hpF : pF + m ≤ F₁) (hp₀ : p₀ < m)
    (hfit : Fits w (F₁ + 6 + (k + 1) + (k + 1) + m)) :
    ∃ z, ExecWithin w record y z (14 * k + 7 * m + 45) ∧ z.regs res = F₁ ∧
      z.regs frontier = F₁ + 6 + (k + 1) + (k + 1) + m ∧ (∀ a < F₁, z.mem a = y.mem a) ∧
      z.mem F₁ = f ∧ z.mem (F₁ + 1) = Ppc ∧ z.mem (F₁ + 2) = k + 1 ∧ z.mem (F₁ + 3) = F₁ + 6 ∧
      z.mem (F₁ + 4) = F₁ + 6 + (k + 1) ∧ z.mem (F₁ + 5) = F₁ + 6 + (k + 1) + (k + 1) ∧
      (∀ a < k, z.mem (F₁ + 6 + a) = y.mem (pR + a)) ∧ z.mem (F₁ + 6 + k) = p₀ ∧
      (∀ a < k, z.mem (F₁ + 6 + (k + 1) + a) = y.mem (pC + a)) ∧
      z.mem (F₁ + 6 + (k + 1) + k) = c ∧
      (∀ r < m, r ≠ p₀ → z.mem (F₁ + 6 + (k + 1) + (k + 1) + r) = y.mem (pF + r)) ∧
      z.mem (F₁ + 6 + (k + 1) + (k + 1) + p₀) = 1 ∧
      ∀ q : Fin 95, 57 ≤ q.val → q ≠ addr → q ≠ tmp → q ≠ nq → q ≠ nrow → q ≠ ncol →
        q ≠ nflag → q ≠ frontier → q ≠ res → z.regs q = y.regs q := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (F₁ + 1 + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (F₁ + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (F₁ + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (F₁ + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (k + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (F₁ + 6) := hfit.of_le (by omega)
  have hf₈ : Fits w (F₁ + 6 + (k + 1)) := hfit.of_le (by omega)
  have hf₉ : Fits w (F₁ + 6 + (k + 1) + (k + 1)) := hfit.of_le (by omega)
  unfold record
  wram_exec [hyF, hyntp, hypv, hykk, hyone, hysix, hynr]
  refine WP.name fun x₁ hx₁ => ?_
  have a₁ : ∀ a < F₁, x₁.mem a = y.mem a := fun a ha => by subst hx₁; wram_simp
  have a₂ : x₁.mem F₁ = f ∧ x₁.mem (F₁ + 1) = Ppc ∧ x₁.mem (F₁ + 2) = k + 1 ∧
      x₁.mem (F₁ + 3) = F₁ + 6 ∧ x₁.mem (F₁ + 4) = F₁ + 6 + (k + 1) ∧
      x₁.mem (F₁ + 5) = F₁ + 6 + (k + 1) + (k + 1) := by
    subst hx₁; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp
  have g₁ : ∀ q : Fin 95, 57 ≤ q.val → q ≠ addr → q ≠ tmp → q ≠ nq → q ≠ nrow → q ≠ ncol →
      q ≠ nflag → q ≠ frontier → x₁.regs q = y.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇
    subst hx₁; wram_simp
  have k₁ : x₁.regs nrow = F₁ + 6 ∧ x₁.regs ncol = F₁ + 6 + (k + 1) ∧
      x₁.regs nflag = F₁ + 6 + (k + 1) + (k + 1) ∧ x₁.regs nq = F₁ := by
    subst hx₁; refine ⟨?_, ?_, ?_, ?_⟩ <;> wram_simp [hyF, hykk]
  have k₁F : x₁.regs frontier = F₁ + 6 + (k + 1) + (k + 1) + m := by
    subst hx₁; wram_simp [hyF, hykk, hynr]
  -- The pivot rows.
  wram_call (copyPut_exec (w := w) x₁ (s := pR) (d := F₁ + 6) (L := k) (t := k) (V := p₀)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [g₁ prow (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hyprow]) k₁.1
    (by rw [g₁ kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hykk])
    (by rw [g₁ kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hykk])
    (by rw [g₁ piv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hypiv]) h1 (hfit.of_le (by omega)) (hfit.of_le (by omega))
    (hfit.of_le (by omega)) (by omega)) with y₁ ⟨hm₁, hr₁⟩
  -- The pivot columns.
  refine WP.seq ?_
  wram_call (copyPut_exec (w := w) y₁ (s := pC) (d := F₁ + 6 + (k + 1)) (L := k) (t := k) (V := c)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [hr₁ pcol (by decide) (by decide), g₁ pcol (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hypcol])
    (by rw [hr₁ ncol (by decide) (by decide)]; exact k₁.2.1)
    (by rw [hr₁ kk (by decide) (by decide), g₁ kk (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hykk])
    (by rw [hr₁ kk (by decide) (by decide), g₁ kk (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hykk])
    (by rw [hr₁ col (by decide) (by decide), g₁ col (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), hycol]) h1
    (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega))
    with y₂ ⟨hm₂, hr₂⟩
  -- The flags.
  refine WP.seq ?_
  wram_call (copyPut_exec (w := w) y₂ (s := pF) (d := F₁ + 6 + (k + 1) + (k + 1)) (L := m)
    (t := p₀) (V := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [hr₂ pflag (by decide) (by decide), hr₁ pflag (by decide) (by decide),
      g₁ pflag (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hypflag])
    (by rw [hr₂ nflag (by decide) (by decide), hr₁ nflag (by decide) (by decide)]; exact k₁.2.2.1)
    (by rw [hr₂ nr (by decide) (by decide), hr₁ nr (by decide) (by decide),
      g₁ nr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hynr])
    (by rw [hr₂ piv (by decide) (by decide), hr₁ piv (by decide) (by decide),
      g₁ piv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hypiv])
    (by rw [hr₂ one (by decide) (by decide), hr₁ one (by decide) (by decide),
      g₁ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hyone]) h1
    (hfit.of_le (by omega)) hfit (hfit.of_le (by omega)) (by omega))
    with y₃ ⟨hm₃, hr₃⟩
  have k₃nq : y₃.regs nq = F₁ := by
    rw [hr₃ nq (by decide) (by decide), hr₂ nq (by decide) (by decide),
      hr₁ nq (by decide) (by decide)]; exact k₁.2.2.2
  wram_exec [k₃nq]
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀, m₁₁, m₁₂, m₁₃⟩ :=
    record_mem (M₀ := y.mem) hpR hpC hpF a₁ a₂ hm₁ hm₂ hm₃
  refine ⟨by wram_simp, ?_, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀, m₁₁, m₁₂, m₁₃, ?_⟩
  · wram_simp
    rw [hr₃ frontier (by decide) (by decide), hr₂ frontier (by decide) (by decide),
      hr₁ frontier (by decide) (by decide), k₁F]
  · intro q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈
    wram_simp
    rw [hr₃ q hq b₁, hr₂ q hq b₁, hr₁ q hq b₁, g₁ q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇]


/-! #### Assembling the new state -/

/-- The instruction bound of a step, for an `m × n` table whose entries have bit length at most
`K`. -/
def time (m n K : ℕ) : ℕ := m * n * (BareissEntry.time K + 22) + 50 * m + 100

/-- The cells a step allocates, for an `m × n` table whose entries have bit length at most
`K`. -/
def alloc (m n K : ℕ) : ℕ := m * n * (BareissEntry.alloc K + 1) + 3 * m + 10

/-- Appending keeps the earlier elements. -/
theorem getD_append_lt {l : List ℕ} {a : ℕ} (v : ℕ) (h : a < l.length) :
    (l ++ [v]).getD a 0 = l.getD a 0 :=
  List.getD_append _ _ _ _ h

/-- The appended element. -/
theorem getD_append_length (l : List ℕ) (v : ℕ) : (l ++ [v]).getD l.length 0 = v := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp

/-- Appending to a word array: the copy of the first `k` cells and the new last cell. -/
theorem wordsAt_append {mem : ℕ → ℕ} {d f k v : ℕ} {l : List ℕ} (hk : l.length = k)
    (hcopy : ∀ a < k, mem (d + a) = l.getD a 0) (hlast : mem (d + k) = v) (hf : d + (k + 1) ≤ f) :
    WordsAt mem d (l ++ [v]) f := by
  refine ⟨by simp [hk]; omega, fun a ha => ?_⟩
  simp only [List.length_append, List.length_singleton, hk] at ha
  rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | rfl
  · rw [getD_append_lt v (hk ▸ h), hcopy a h]
  · rw [hlast, ← hk, getD_append_length]

/-- **Building the new state.** When `findPivotRow st c = some p₀`, `build` writes the new table
(the pointers of the pivot row are kept, the other entries are computed by `BareissEntry`), and
the new state record, which represents `bareissStep st c`. -/
private theorem build_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 95) {st : BareissState}
    {c p₀ tA Pdet k pR pC pF f S : ℕ} {M : ℕ → ℕ} (hp : findPivotRow st c = some p₀)
    (hc : c < st.table.numCols) (hT : IntTableAt w M tA st.table f)
    (hdet : IntAt w M Pdet st.pivotDet f) (hk : st.pivotRows.length = k)
    (hlen : st.pivotCols.length = k) (hR : WordsAt M pR st.pivotRows f)
    (hC : WordsAt M pC st.pivotCols f) (hF : WordsAt M pF (pivotFlags st) f)
    (hkm : k ≤ st.table.numRows) (hdet0 : st.pivotDet ≠ 0) (hdetS : st.pivotDet.natAbs ≤ S)
    (hS : ∀ i < st.table.numRows, ∀ j < st.table.numCols, (st.table.entry i j).natAbs ≤ S)
    (hdvd : ∀ i < st.table.numRows, ∀ j < st.table.numCols, i ≠ p₀ →
      st.pivotDet ∣ st.table.entry p₀ c * st.table.entry i j -
        st.table.entry i c * st.table.entry p₀ j)
    (hxM : x.mem = M) (hxF : x.regs frontier = f) (hxnr : x.regs nr = st.table.numRows)
    (hxnc : x.regs nc = st.table.numCols) (hxpiv : x.regs piv = p₀)
    (hxbase : x.regs base = tA + 2) (hxcol : x.regs col = c) (hxone : x.regs one = 1)
    (hxtwo : x.regs two = 2) (hxsix : x.regs six = 6) (hxkk : x.regs kk = k)
    (hxprow : x.regs prow = pR) (hxpcol : x.regs pcol = pC) (hxpflag : x.regs pflag = pF)
    (hxpdet : x.regs pdet = Pdet) (hxbeta : x.regs beta = radix w)
    (hxhalf : x.regs half = w / 2)
    (hfit : Fits w (f + alloc st.table.numRows st.table.numCols (Nat.log 2 S + 1))) :
    ∃ y, ExecWithin w build x y
        (st.table.numRows * (st.table.numCols * (BareissEntry.time (Nat.log 2 S + 1) + 22) + 11) +
          14 * k + 7 * st.table.numRows + 59) ∧
      BareissStateAt w y.mem (y.regs res) (bareissStep st c) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc st.table.numRows st.table.numCols (Nat.log 2 S + 1) ∧
      (∀ a < f, y.mem a = M a) ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half ∧
      y.regs pst = x.regs pst ∧ y.regs col = x.regs col := by
  obtain ⟨m, hm⟩ : ∃ m, st.table.numRows = m := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, st.table.numCols = n := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, BareissEntry.alloc (Nat.log 2 S + 1) = E := ⟨_, rfl⟩
  obtain ⟨hp_lt, -, -⟩ := findPivotRow_some_spec hp
  unfold alloc at hfit ⊢
  rw [hm] at hp_lt hxnr hkm hS hdvd hfit ⊢
  rw [hn] at hc hxnc hS hdvd hfit ⊢
  rw [hE] at hfit ⊢
  have hT' := hT
  obtain ⟨hWF, hsz, -, -, hcell⟩ := hT'
  rw [hm, hn] at hsz hcell
  have hmn : m ≤ m * n := Nat.le_mul_of_pos_right m (by omega)
  have hmnE : m * n * (E + 1) = m * n * E + m * n := by ring
  have hpidx := idx_lt hp_lt hc
  have hRf := hR.1
  have hCf := hC.1
  have hFf := hF.1
  rw [hk] at hRf
  rw [hlen] at hCf
  rw [pivotFlags_length, hm] at hFf
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (m * n) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 2 + m * n) := hfit.of_le (by omega)
  have hf₅ : Fits w (p₀ * n) := hfit.of_le (by omega)
  have hf₆ : Fits w (tA + 2 + p₀ * n) := hfit.of_le (by omega)
  have hf₇ : Fits w (tA + 2 + p₀ * n + c) := hfit.of_le (by omega)
  have hrd : x.mem (tA + 2 + p₀ * n + c) = M (tA + 2 + (p₀ * n + c)) := by rw [hxM, Nat.add_assoc]
  unfold build
  wram_exec [hxF, hxnr, hxone, hxnc, hxtwo, hxpiv, hxbase, hxcol, hrd]
  refine WP.name fun x₀ hx₀ => ?_
  have hfitE : Fits w (f + 2 + m * n + m * n * E) := hfit.of_le (by omega)
  obtain ⟨y₁, hy₁, hI⟩ := rows_exec (st := st) (c := c) (p₀ := p₀) (tA := tA) (Pdet := Pdet)
    (m := m) (n := n) (f := f) (F₀ := f + 2 + m * n) (S := S) (M := M) (x₀ := x₀) hw hm hn hp_lt hc
    hT hdet hdet0 hdetS hS hdvd rfl
    (by subst hx₀; wram_simp [hxnr]) (by subst hx₀; wram_simp [hxnc])
    (by subst hx₀; wram_simp [hxF]) (by subst hx₀; wram_simp [hxbase])
    (by subst hx₀; wram_simp [hxcol]) (by subst hx₀; wram_simp [hxbase])
    (by subst hx₀; wram_simp) (by subst hx₀; wram_simp [hxpdet]) (by subst hx₀; wram_simp [hxpiv])
    (by subst hx₀; wram_simp [hxbeta]) (by subst hx₀; wram_simp [hxhalf])
    (by subst hx₀; wram_simp [hxone]) hE hfitE (by subst hx₀; wram_simp)
    (by subst hx₀; wram_simp [hxF]) (fun a ha => by subst hx₀; wram_simp; rw [hxM])
    (by subst hx₀; wram_simp) (by subst hx₀; wram_simp)
  refine WP.of_execWithin hy₁ ?_
  obtain ⟨hfz, hF₀₁, hF₁, hM₁, hf₁', hf1₁, hdone⟩ := hI
  obtain ⟨F₁, hF₁e⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁e] at hF₀₁ hF₁
  have k₁ : y₁.regs ntp = f ∧ y₁.regs pv = M (tA + 2 + (p₀ * n + c)) ∧ y₁.regs kk = k ∧
      y₁.regs prow = pR ∧ y₁.regs pcol = pC ∧ y₁.regs pflag = pF ∧ y₁.regs nr = m ∧
      y₁.regs piv = p₀ ∧ y₁.regs col = c ∧ y₁.regs one = 1 ∧ y₁.regs six = 6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hfz _ (by decide) (by decide)]; subst hx₀;
       wram_simp [hxF, hxkk, hxprow, hxpcol, hxpflag, hxnr, hxpiv, hxcol, hxone, hxsix])
  obtain ⟨k₁ntp, k₁pv, k₁kk, k₁prow, k₁pcol, k₁pflag, k₁nr, k₁piv, k₁col, k₁one, k₁six⟩ := k₁
  have hkm' : 2 * k ≤ 2 * m := by omega
  wram_call (record_exec hw y₁ (F₁ := F₁) hF₁e k₁ntp k₁pv k₁kk k₁prow k₁pcol k₁pflag k₁nr k₁piv
    k₁col k₁one k₁six (by omega) (by omega) (by omega) hp_lt (hfit.of_le (by omega)))
    with z ⟨hzres, hzF, hzlow, hz0, hz1, hz2, hz3, hz4, hz5, hzR, hzRk, hzC, hzCk, hzFl, hzFlp,
      hzregs⟩
  have hzM : ∀ a < f, z.mem a = M a := fun a ha => by rw [hzlow a (by omega), hM₁ a ha]
  have hregs : ∀ q : Fin 95, q = beta ∨ q = half ∨ q = pst ∨ q = col → z.regs q = x.regs q := by
    rintro q (rfl | rfl | rfl | rfl) <;>
      (rw [hzregs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hfz _ (by decide) (by decide)]; subst hx₀; wram_simp)
  refine ⟨by omega, ?_, by rw [hzF]; omega, by rw [hzF]; omega, hzM, hregs _ (Or.inl rfl),
    hregs _ (Or.inr (Or.inl rfl)), hregs _ (Or.inr (Or.inr (Or.inl rfl))),
    hregs _ (Or.inr (Or.inr (Or.inr rfl)))⟩
  -- The new state.
  rw [bareissStep_of_some hp, hzres, hzF]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- The new table.
    show IntTableAt w z.mem (z.mem F₁) ⟨st.table.numRows, st.table.numCols,
      Cslib.tabulateTable st.table.numRows st.table.numCols (stepEntry st c p₀)⟩ _
    rw [hz0]
    refine ⟨Cslib.isTableShape_tabulateTable _ _ _, ?_, ?_, ?_, fun i hi j hj => ?_⟩
    · show f + 2 + st.table.numRows * st.table.numCols ≤ _
      rw [hm, hn]; omega
    · show z.mem f = st.table.numRows
      rw [hzlow f (by omega), hf₁', hm]
    · show z.mem (f + 1) = st.table.numCols
      rw [hzlow (f + 1) (by omega), hf1₁, hn]
    · change i < st.table.numRows at hi
      change j < st.table.numCols at hj
      rw [hm] at hi
      rw [hn] at hj
      have hentry : IntTable.entry ⟨st.table.numRows, st.table.numCols,
          Cslib.tabulateTable st.table.numRows st.table.numCols (stepEntry st c p₀)⟩ i j =
          stepEntry st c p₀ i j :=
        Cslib.rowEntry_tabulateTable_of_lt _ (hm ▸ hi) (hn ▸ hj)
      show IntAt w z.mem (z.mem (f + 2 + (i * st.table.numCols + j))) (IntTable.entry
        ⟨st.table.numRows, st.table.numCols,
          Cslib.tabulateTable st.table.numRows st.table.numCols (stepEntry st c p₀)⟩ i j) _
      rw [hentry, hn]
      have hidx := idx_lt hi hj
      rw [hzlow _ (by omega)]
      rcases hdone i hi j hj with ⟨hip, hptr⟩ | ⟨hip, -, hint⟩
      · rw [hptr]
        subst hip
        have hst : stepEntry st c i i j = st.table.entry i j := by
          unfold stepEntry; rw [ite_eq_left rfl]
        rw [hst]
        exact ((hcell i hi j hj).mono_mem hzM).mono (by omega)
      · rw [hF₁e] at hint
        exact (hint.mono_mem fun a ha => hzlow a ha).mono (by omega)
  · -- The new pivot determinant: the pivot.
    show IntAt w z.mem (z.mem (F₁ + 1)) (st.table.entry p₀ c) _
    rw [hz1]
    exact ((hcell p₀ hp_lt c hc).mono_mem hzM).mono (by omega)
  · show z.mem (F₁ + 2) = (st.pivotRows ++ [p₀]).length
    rw [hz2, List.length_append, hk]; rfl
  · show (st.pivotCols ++ [c]).length = (st.pivotRows ++ [p₀]).length
    simp [hk, hlen]
  · show WordsAt z.mem (z.mem (F₁ + 3)) (st.pivotRows ++ [p₀]) _
    rw [hz3]
    exact wordsAt_append hk (fun a ha => by
      rw [hzR a ha, hM₁ _ (by omega), hR.2 a (hk ▸ ha)]) hzRk (by omega)
  · show WordsAt z.mem (z.mem (F₁ + 4)) (st.pivotCols ++ [c]) _
    rw [hz4]
    exact wordsAt_append hlen (fun a ha => by
      rw [hzC a ha, hM₁ _ (by omega), hC.2 a (hlen ▸ ha)]) hzCk (by omega)
  · rw [hz5]
    refine ⟨?_, fun r hr => ?_⟩
    · rw [pivotFlags_length]
      show F₁ + 6 + (k + 1) + (k + 1) + st.table.numRows ≤ _
      rw [hm]
    · rw [pivotFlags_length] at hr
      have hr' : r < st.table.numRows := hr
      rw [hm] at hr'
      rw [pivotFlags_getD hr]
      show z.mem (F₁ + 6 + (k + 1) + (k + 1) + r) = if r ∈ st.pivotRows ++ [p₀] then 1 else 0
      by_cases hrp : r = p₀
      · subst hrp
        rw [hzFlp, ite_eq_left (List.mem_append_right _ (List.mem_singleton_self _))]
      · rw [hzFl r hr' hrp, hM₁ _ (by omega), hF.2 r (by rw [pivotFlags_length, hm]; exact hr'),
          pivotFlags_getD (hm ▸ hr')]
        simp [List.mem_append, hrp]


/-! #### The step -/

/-- **One step of Bareiss–Jordan elimination on the word RAM.** Let `st` satisfy the invariant
`BareissInv T c st` of `bareissElimCols` before column `c < T.numCols`, where the entries of `T`
are bounded by `B`, and let `K = log₂ (stageEntryBound m n B) + 1` for the dimensions `m × n` of
`T`. For the state `st` at `pst` below the frontier `f`, the column `c` in `col`, the radix in
`beta` and `w / 2` in `half`, the program leaves in `res` a pointer to the state
`bareissStep st c`, within `time m n K` instructions and `alloc m n K` cells: when a pivot row is
found, the new state is built at the frontier, from `O(m n)` integer operations on entries of at
most `K` bits (`BareissEntry`), and otherwise `res` is `pst`. Memory below `f`, the radix, the
half width, `pst` and `col` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 95) {T : IntTable} {st : BareissState} {c B f : ℕ}
    (hc : c < T.numCols) (hinv : BareissInv T c st)
    (hB : ∀ i : Fin T.numRows, ∀ j : Fin T.numCols, |T.toMatrix i j| ≤ (B : ℤ))
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hcol : x.regs col = c) (hst : BareissStateAt w x.mem (x.regs pst) st f)
    (hfit : Fits w (f + alloc T.numRows T.numCols
      (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1))) :
    ∃ y, ExecWithin w program x y
        (time T.numRows T.numCols (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1)) ∧
      BareissStateAt w y.mem (y.regs res) (bareissStep st c) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc T.numRows T.numCols
        (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pst = x.regs pst ∧ y.regs col = c := by
  obtain ⟨hdm, hdn⟩ := hinv.dims
  obtain ⟨S, hSdef⟩ : ∃ S, stageEntryBound T.numRows T.numCols B = S := ⟨_, rfl⟩
  rw [hSdef] at hfit ⊢
  have hS : ∀ i < st.table.numRows, ∀ j < st.table.numCols, (st.table.entry i j).natAbs ≤ S :=
    fun i hi j hj => hSdef ▸ natAbs_entry_le hinv hB (hdm ▸ hi) (hdn ▸ hj)
  have hdetS : st.pivotDet.natAbs ≤ S := hSdef ▸ natAbs_pivotDet_le hinv hB
  have hdet0 := hinv.pivotDet_ne_zero
  have hkm : st.pivotRows.length ≤ st.table.numRows :=
    (bareissInv_pivotRows_length_le hinv).trans (by rw [hdm]; exact min_le_left _ _)
  rw [← hdm, ← hdn] at hfit ⊢
  have hc' : c < st.table.numCols := hdn ▸ hc
  obtain ⟨q, hq⟩ : ∃ q, x.regs pst = q := ⟨_, rfl⟩
  rw [hq] at hst
  obtain ⟨hq6, hT, hdet, hk, hlen, hR, hC, hFl⟩ := hst
  obtain ⟨m, hm⟩ : ∃ m, st.table.numRows = m := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, st.table.numCols = n := ⟨_, rfl⟩
  have hT' := hT
  obtain ⟨-, hsz, hTm, hTn, -⟩ := hT'
  rw [hm, hn] at hsz
  rw [hm] at hTm
  rw [hn] at hTn
  have hk' : x.mem (q + 1 + 1) = st.pivotRows.length := hk
  have hpR : x.mem (q + 1 + 1 + 1) = x.mem (q + 3) := rfl
  have hpC : x.mem (q + 1 + 1 + 1 + 1) = x.mem (q + 4) := rfl
  have hpF : x.mem (q + 1 + 1 + 1 + 1 + 1) = x.mem (q + 5) := rfl
  unfold alloc at hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have hfq₁ : Fits w (q + 1) := hfit.of_le (by omega)
  have hfq₂ : Fits w (q + 1 + 1) := hfit.of_le (by omega)
  have hfq₃ : Fits w (q + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfq₄ : Fits w (q + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hfq₅ : Fits w (q + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hft₁ : Fits w (x.mem q + 1) := hfit.of_le (by omega)
  have hft₂ : Fits w (x.mem q + 2) := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have h6 : Fits w 6 := hfit.of_le (by omega)
  unfold program loadState
  wram_exec [hq, hk', hpR, hpC, hpF, hTm, hTn]
  refine WP.name fun x₁ hx₁ => ?_
  have e : x₁.mem = x.mem ∧ x₁.regs nr = m ∧ x₁.regs nc = n ∧ x₁.regs col = c ∧
      x₁.regs base = x.mem q + 2 ∧ x₁.regs pflag = x.mem (q + 5) ∧ x₁.regs one = 1 ∧
      x₁.regs zero = 0 := by
    subst hx₁; refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hTm, hTn, hcol]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := e
  obtain ⟨x₂, hx₂, hm₂, hpiv⟩ := search_exec hw x₁ (st := st) (c := c) (tA := x.mem q)
    (pF := x.mem (q + 5)) (f := f) (hm ▸ e₂) (hn ▸ e₃) e₄ hc' e₅ e₆ e₇ e₈ (e₁ ▸ hT) (e₁ ▸ hFl)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hx₂ ?_
  have r : ∀ q' : Fin 95, Code.Preserves q' search → x₂.regs q' = x₁.regs q' :=
    fun q' h => hx₂.regs_eq h
  have v : x₂.regs nr = m ∧ x₂.regs nc = n ∧ x₂.regs col = c ∧ x₂.regs base = x.mem q + 2 ∧
      x₂.regs one = 1 ∧ x₂.regs two = 2 ∧ x₂.regs six = 6 ∧ x₂.regs kk = st.pivotRows.length ∧
      x₂.regs prow = x.mem (q + 3) ∧ x₂.regs pcol = x.mem (q + 4) ∧
      x₂.regs pflag = x.mem (q + 5) ∧ x₂.regs pdet = x.mem (q + 1) ∧
      x₂.regs beta = radix w ∧ x₂.regs half = w / 2 ∧ x₂.regs frontier = f ∧
      x₂.regs pst = q := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [r _ (by decide)]; subst hx₁; wram_simp [hTm, hTn, hcol, hk', hbeta, hhalf, hf, hq])
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉, v₁₀, v₁₁, v₁₂, v₁₃, v₁₄, v₁₅, v₁₆⟩ := v
  rcases hp : findPivotRow st c with _ | p₀
  · -- No pivot row: the state is unchanged.
    rw [hp, Option.getD_none, hm] at hpiv
    wram_exec [hpiv, v₁, v₁₆]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold time; omega
    · wram_simp [v₁₆, v₁₅]
      rw [bareissStep_of_none hp, hm₂, e₁]
      exact ⟨hq6, hT, hdet, hk, hlen, hR, hC, hFl⟩
    · wram_simp [v₁₅]; exact le_rfl
    · wram_simp [v₁₅]; omega
    · intro a _; wram_simp [hm₂, e₁]
    · wram_simp [v₁₃]
    · wram_simp [v₁₄]
    · wram_simp [v₁₆, hq]
    · wram_simp [v₃]
  · -- A pivot row: build the new state.
    rw [hp, Option.getD_some] at hpiv
    have hp₀ : p₀ < m := by have := (findPivotRow_some_spec hp).1; omega
    wram_exec [hpiv, v₁, hp₀]
    have hdvd : ∀ i < st.table.numRows, ∀ j < st.table.numCols, i ≠ p₀ →
        st.pivotDet ∣ st.table.entry p₀ c * st.table.entry i j -
          st.table.entry i c * st.table.entry p₀ j :=
      fun i hi j hj hip => pivotDet_dvd_numerator hc hinv hp (hdm ▸ hi) (hdn ▸ hj) hip
    wram_call (build_exec hw x₂ (st := st) (c := c) (p₀ := p₀) (tA := x.mem q)
      (Pdet := x.mem (q + 1)) (k := st.pivotRows.length) (pR := x.mem (q + 3))
      (pC := x.mem (q + 4)) (pF := x.mem (q + 5)) (f := f) (S := S) (M := x.mem) hp hc' hT hdet rfl
      hlen hR hC hFl hkm hdet0 hdetS hS hdvd (by rw [hm₂, e₁]) v₁₅ (hm ▸ v₁) (hn ▸ v₂) hpiv v₄ v₃
      v₅ v₆ v₇ v₈ v₉ v₁₀ v₁₁ v₁₂ v₁₃ v₁₄ (by unfold alloc; exact hfit))
      with y ⟨hyst, hyF₁, hyF₂, hyM, hyβ, hyh, hyp, hyc⟩
    refine ⟨?_, hyst, hyF₁, hyF₂,
      fun a ha => hyM a ha, by rw [hyβ, v₁₃], by rw [hyh, v₁₄], by rw [hyp, v₁₆, hq],
      by rw [hyc, v₃]⟩
    unfold time
    rw [hm, hn]
    have : m * (n * (BareissEntry.time (Nat.log 2 S + 1) + 22) + 11) =
        m * n * (BareissEntry.time (Nat.log 2 S + 1) + 22) + 11 * m := by ring
    rw [hm] at hkm
    omega

/-- **One step on renamed registers.** `BareissStepW.exec` for the program run on the registers
chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 95 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {T : IntTable} {st : BareissState} {c B f : ℕ} (hc : c < T.numCols) (hinv : BareissInv T c st)
    (hB : ∀ i : Fin T.numRows, ∀ j : Fin T.numCols, |T.toMatrix i j| ≤ (B : ℤ))
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hcol : x.regs (g col) = c)
    (hst : BareissStateAt w x.mem (x.regs (g pst)) st f)
    (hfit : Fits w (f + alloc T.numRows T.numCols
      (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y
        (time T.numRows T.numCols (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1)) ∧
      BareissStateAt w y.mem (y.regs (g res)) (bareissStep st c) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc T.numRows T.numCols
        (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pst) = x.regs (g pst) ∧
      y.regs (g col) = c ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hc hinv hB hbeta hhalf hf hcol hst hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end BareissStepW

/-! ### Elimination over the columns -/

/-- The integer `1` has the single digit `1`. -/
theorem digitsOf_one {w : ℕ} (hw : 2 ≤ w) : digitsOf w 1 = [1] :=
  Nat.digits_of_lt _ 1 one_ne_zero (one_lt_radix hw)

/-- `bareissElimCols` on `c + 1` columns is the step on column `c` after `c` columns. -/
theorem bareissElimCols_succ (T : IntTable) (c : ℕ) :
    bareissElimCols T (c + 1) = bareissStep (bareissElimCols T c) c := by
  unfold bareissElimCols
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

namespace BareissElimColsW

/-- The state of `BareissStepW` (bank register `BareissStepW.pst`). -/
abbrev sPst : Fin 111 := 57
/-- The column of `BareissStepW` (bank register `BareissStepW.col`). -/
abbrev sCol : Fin 111 := 58
/-- The radix of `BareissStepW` (bank register `BareissStepW.beta`). -/
abbrev sBeta : Fin 111 := 59
/-- The half width of `BareissStepW` (bank register `BareissStepW.half`). -/
abbrev sHalf : Fin 111 := 60
/-- The frontier of `BareissStepW` (bank register `BareissStepW.frontier`). -/
abbrev sFrontier : Fin 111 := 61
/-- The new state of `BareissStepW` (bank register `BareissStepW.res`). -/
abbrev sRes : Fin 111 := 62
/-- The address of the input table (preserved). -/
abbrev ptab : Fin 111 := 95
/-- The number `colLimit` of columns to eliminate (preserved). -/
abbrev lim : Fin 111 := 96
/-- The radix (preserved). -/
abbrev beta : Fin 111 := 97
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 111 := 98
/-- The frontier. -/
abbrev frontier : Fin 111 := 99
/-- The result: the address of the final state. -/
abbrev res : Fin 111 := 100
/-- The address of the current state. -/
abbrev st : Fin 111 := 101
/-- The column counter. -/
abbrev cc : Fin 111 := 102
/-- Constant one. -/
abbrev one : Fin 111 := 103
/-- Constant zero. -/
abbrev zero : Fin 111 := 104
/-- The number of rows `m`. -/
abbrev nr : Fin 111 := 105
/-- The address of the initial state. -/
abbrev q0 : Fin 111 := 106
/-- Address scratch. -/
abbrev addr : Fin 111 := 107
/-- Scratch. -/
abbrev tmp : Fin 111 := 108
/-- The cursor of `zeroFill`. -/
abbrev cur : Fin 111 := 109
/-- The end of the flags. -/
abbrev stop : Fin 111 := 110

/-- The initial state `bareissInit T` at the frontier `q₀`: the input table, a pointer to the
integer `1` at `q₀ + 6`, no pivots, empty pivot arrays at `q₀ + 9`, and `m` zero flags at
`q₀ + 9`. -/
def init : Code .standard 111 := ram[
  one ← #1; zero ← #0; nr ← *ptab; q0 ← frontier; *q0 ← ptab;
  addr ← q0 + one; tmp ← #6; tmp ← q0 + tmp; *addr ← tmp;
  addr ← addr + one; *addr ← zero;
  tmp ← #9; tmp ← q0 + tmp;
  addr ← addr + one; *addr ← tmp; addr ← addr + one; *addr ← tmp;
  addr ← addr + one; *addr ← tmp;
  addr ← addr + one; *addr ← zero; addr ← addr + one; *addr ← one;
  addr ← addr + one; *addr ← one;
  cur ← tmp; stop ← tmp + nr; ⟪zeroFill cur stop zero one⟫; frontier ← stop ]

/-- One column: run `BareissStepW` on the current state and the column `c`. -/
def body : Code .standard 111 := ram[
  sPst ← st; sCol ← cc; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪BareissStepW.program.rename (natBank (by norm_num))⟫;
  st ← sRes; frontier ← sFrontier; cc ← cc + one ]

/-- The loop over the columns `0, …, colLimit - 1`. -/
def loop : Code .standard 111 := .loop (.lt cc lim) body

/-- **Bareiss–Jordan elimination over the first `colLimit` columns** (`bareissElimCols`): build
the initial state at the frontier and run `BareissStepW` on each column. -/
def program : Code .standard 111 := ram[ ⟪init⟫; st ← q0; cc ← #0; ⟪loop⟫; res ← st ]

/-- The instruction bound, for an `m × n` table whose entries have bit length at most `K`
after every step, and `colLimit` columns. -/
def time (m n colLimit K : ℕ) : ℕ := colLimit * (BareissStepW.time m n K + 10) + 4 * m + 40

/-- The cells allocated at the frontier. -/
def alloc (m n colLimit K : ℕ) : ℕ := colLimit * BareissStepW.alloc m n K + m + 9

/-- **The initial state.** -/
private theorem init_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 111) {T : IntTable} {f : ℕ}
    (hf : x.regs frontier = f) (htab : IntTableAt w x.mem (x.regs ptab) T f)
    (hfit : Fits w (f + 9 + T.numRows)) :
    ∃ y, ExecWithin w init x y (4 * T.numRows + 30) ∧
      BareissStateAt w y.mem (y.regs q0) (bareissInit T) (y.regs frontier) ∧ y.regs q0 = f ∧
      y.regs frontier = f + 9 + T.numRows ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs one = 1 ∧ ∀ q : Fin 111, q.val < 103 → q ≠ frontier → y.regs q = x.regs q := by
  obtain ⟨pT, hpT⟩ : ∃ p, x.regs ptab = p := ⟨_, rfl⟩
  rw [hpT] at htab
  have hm : x.mem pT = T.numRows := htab.2.2.1
  have h1 : Fits w 1 := fits_one (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 1 + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₇ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₈ : Fits w (f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₉ : Fits w (f + 6) := hfit.of_le (by omega)
  have hf₁₀ : Fits w (f + 9) := hfit.of_le (by omega)
  have hf₁₁ : Fits w (f + 9 + T.numRows) := hfit
  have h6 : Fits w 6 := hfit.of_le (by omega)
  have h9 : Fits w 9 := hfit.of_le (by omega)
  unfold init
  wram_exec [hpT, hm, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs cur = f + 9 := by subst hx₁; wram_simp
  have e₂ : x₁.regs stop = f + 9 + T.numRows := by subst hx₁; wram_simp
  have e₃ : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have e₄ : x₁.regs one = 1 := by subst hx₁; wram_simp
  have hmem : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have hcells : x₁.mem f = pT ∧ x₁.mem (f + 1) = f + 6 ∧ x₁.mem (f + 2) = 0 ∧
      x₁.mem (f + 3) = f + 9 ∧ x₁.mem (f + 4) = f + 9 ∧ x₁.mem (f + 5) = f + 9 ∧
      x₁.mem (f + 6) = 0 ∧ x₁.mem (f + 7) = 1 ∧ x₁.mem (f + 8) = 1 := by
    subst hx₁; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp
  have hregs : ∀ q : Fin 111, q.val < 103 → x₁.regs q = x.regs q := by
    intro q hq
    have b₁ : q ≠ one := fun h => by subst h; exact absurd hq (by decide)
    have b₂ : q ≠ zero := fun h => by subst h; exact absurd hq (by decide)
    have b₃ : q ≠ nr := fun h => by subst h; exact absurd hq (by decide)
    have b₄ : q ≠ q0 := fun h => by subst h; exact absurd hq (by decide)
    have b₅ : q ≠ addr := fun h => by subst h; exact absurd hq (by decide)
    have b₆ : q ≠ tmp := fun h => by subst h; exact absurd hq (by decide)
    have b₇ : q ≠ cur := fun h => by subst h; exact absurd hq (by decide)
    have b₈ : q ≠ stop := fun h => by subst h; exact absurd hq (by decide)
    subst hx₁; wram_simp
  have hq0 : x₁.regs q0 = f := by subst hx₁; wram_simp [hf]
  refine WP.of_execWithin (zeroFill_exec (w := w) (x := x₁) (cur := cur) (stop := stop)
    (zero := zero) (one := one) (by decide) (by decide) (by decide) e₃ e₄ (by omega)
    (by rw [e₂]; exact hfit)).within ?_
  rw [e₁, e₂, show f + 9 + T.numRows - (f + 9) = T.numRows by omega]
  refine WP.name fun x₂ hx₂ => ?_
  have g₁ : x₂.regs stop = f + 9 + T.numRows := by
    subst hx₂; show Function.update x₁.regs cur (f + 9 + T.numRows) stop = _
    rw [Function.update_of_ne (by decide), e₂]
  have g₂ : ∀ q : Fin 111, q ≠ cur → x₂.regs q = x₁.regs q := fun q hq => by
    subst hx₂; show Function.update x₁.regs cur (f + 9 + T.numRows) q = _
    rw [Function.update_of_ne hq]
  have g₃ : x₂.mem = clear x₁.mem (f + 9) T.numRows := by subst hx₂; rfl
  have hclr : ∀ a, a < f + 9 → x₂.mem a = x₁.mem a := fun a ha => by
    rw [g₃]; exact clear_of_not_owns fun h => by simp only [Block.Owns] at h; omega
  have hq0' : x₂.regs q0 = f := by rw [g₂ q0 (by decide), hq0]
  have hone' : x₂.regs one = 1 := by rw [g₂ one (by decide), e₄]
  have hd1 : digitLen w (1 : ℤ).natAbs = 1 := by simp [digitLen, digitsOf_one hw]
  wram_exec [g₁]
  refine ⟨?_, by wram_simp [hq0'], by wram_simp, fun a ha => ?_, by wram_simp [hone'],
    fun q hq hqf => ?_⟩
  · -- The initial state.
    wram_simp [hq0']
    rw [show bareissInit T = (⟨T, 1, [], []⟩ : BareissState) from rfl]
    refine ⟨by omega, ?_, ?_, ?_, rfl,
      ⟨by rw [hclr (f + 3) (by omega), hcells.2.2.2.1]; simp only [List.length_nil]; omega,
        fun a ha => absurd ha (by simp)⟩,
      ⟨by rw [hclr (f + 4) (by omega), hcells.2.2.2.2.1]; simp only [List.length_nil]; omega,
        fun a ha => absurd ha (by simp)⟩, ⟨?_, fun r hr => ?_⟩⟩
    · rw [hclr f (by omega), hcells.1]
      exact (htab.mono_mem fun a ha => by rw [hclr a (by omega), hmem a ha]).mono (by omega)
    · rw [hclr (f + 1) (by omega), hcells.2.1]
      show IntAt w x₂.mem (f + 6) 1 _
      refine ⟨by rw [hclr (f + 6) (by omega), hcells.2.2.2.2.2.2.1]; simp, ⟨?_, fun i hi => ?_⟩, ?_⟩
      · rw [hd1, hclr (f + 6 + 1) (by omega)]; exact hcells.2.2.2.2.2.2.2.1
      · rw [hd1] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        rw [hclr (f + 6 + 1 + 1 + 0) (by omega), Int.natAbs_one, digitsOf_one hw]
        exact hcells.2.2.2.2.2.2.2.2
      · unfold blockEnd; rw [hd1]; omega
    · rw [hclr (f + 2) (by omega), hcells.2.2.1]; rfl
    · rw [hclr (f + 5) (by omega), hcells.2.2.2.2.2.1, pivotFlags_length]
    · rw [hclr (f + 5) (by omega), hcells.2.2.2.2.2.1]
      rw [pivotFlags_length] at hr
      have hr' : r < T.numRows := hr
      rw [pivotFlags_getD hr, g₃, clear_of_owns (by simp only [Block.Owns]; omega)]
      simp
  · wram_simp
    rw [hclr a (by omega), hmem a ha]
  · have b₇ : q ≠ cur := fun h => by subst h; exact absurd hq (by decide)
    wram_simp
    rw [g₂ q b₇, hregs q hq]

/-- The invariant of the loop over the columns: after `c` columns, `st` points to the state
`bareissElimCols T c`, and the frontier has advanced by at most `E` cells per column. -/
def ElimInv (w : ℕ) (T : IntTable) (colLimit E f pT : ℕ) (M : ℕ → ℕ) (c : ℕ) (y : Data 111) :
    Prop :=
  BareissStateAt w y.mem (y.regs st) (bareissElimCols T c) (y.regs frontier) ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + 9 + T.numRows + c * E ∧
    (∀ a < f, y.mem a = M a) ∧ y.regs lim = colLimit ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs one = 1 ∧ y.regs ptab = pT

/-- One column: `BareissStepW` on `bareissElimCols T c`, whose invariant is
`bareissElimCols_inv`. -/
private theorem body_step {w : ℕ} (hw : 2 ≤ w) {T : IntTable} {colLimit B f pT : ℕ}
    {M : ℕ → ℕ} (hT : T.WellFormed) (hlim : colLimit ≤ T.numCols)
    (hB : ∀ i : Fin T.numRows, ∀ j : Fin T.numCols, |T.toMatrix i j| ≤ (B : ℤ)) {E : ℕ}
    (hE : BareissStepW.alloc T.numRows T.numCols
      (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1) = E)
    (hfit : Fits w (f + 9 + T.numRows + colLimit * E)) (y : Data 111)
    (hy : ElimInv w T colLimit E f pT M (y.regs cc) y) (hc : y.regs cc < colLimit) :
    ∃ z, ExecWithin w body y z
        (BareissStepW.time T.numRows T.numCols
          (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1) + 8) ∧
      ElimInv w T colLimit E f pT M (y.regs cc + 1) z ∧ z.regs cc = y.regs cc + 1 := by
  obtain ⟨hst, hF₁, hF₂, hM, hlim', hβ, hh, hone, hpT⟩ := hy
  obtain ⟨cv, hcv⟩ : ∃ v, y.regs cc = v := ⟨_, rfl⟩
  rw [hcv] at hst hF₂ hc ⊢
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ q, y.regs st = q := ⟨_, rfl⟩
  rw [hFy, hQ] at hst
  rw [hFy] at hF₁ hF₂
  have hcn : cv < T.numCols := by omega
  have hinv := bareissElimCols_inv hT (colLimit := cv) (by omega)
  have hE10 : 10 ≤ E := by rw [← hE]; unfold BareissStepW.alloc; omega
  have hnext : (cv + 1) * E ≤ colLimit * E := Nat.mul_le_mul_right E hc
  have hstepE : (cv + 1) * E = cv * E + E := by ring
  have hlimE : colLimit ≤ colLimit * E := Nat.le_mul_of_pos_right _ (by omega)
  have hf₁ : Fits w (cv + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hQ, hcv, hβ, hh, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (BareissStepW.exec hw (y₁.comap (natBank (k := 95) (n := 111) (by norm_num)))
    (B := B) hcn hinv hB
    (by show y₁.regs sBeta = radix w; subst hy₁; wram_simp [hβ])
    (by show y₁.regs sHalf = w / 2; subst hy₁; wram_simp [hh])
    (by show y₁.regs sFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show y₁.regs sCol = cv; subst hy₁; wram_simp [hcv])
    (by show BareissStateAt w y₁.mem (y₁.regs sPst) _ Fy; rw [em]; subst hy₁; wram_simp [hQ]
        exact hst)
    (by rw [hE]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hst₂, hF₂₁, hF₂₂, hm₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨R, hR⟩ : ∃ R, y₂.regs sRes = R := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F, y₂.regs sFrontier = F := ⟨_, rfl⟩
  have hst₂' : BareissStateAt w y₂.mem R (bareissElimCols T (cv + 1)) F₂ := by
    rw [bareissElimCols_succ]; exact hR ▸ hF₂e ▸ hst₂
  have hF₂₁' : Fy ≤ F₂ := hF₂e ▸ hF₂₁
  have hF₂₂' : F₂ ≤ Fy + E := by rw [← hE]; exact hF₂e ▸ hF₂₂
  have g : ∀ q : Fin 111, 95 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₁ : y₂.regs cc = cv ∧ y₂.regs one = 1 ∧ y₂.regs lim = colLimit ∧
      y₂.regs beta = radix w ∧ y₂.regs half = w / 2 ∧ y₂.regs ptab = pT := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g _ (by decide)]; subst hy₁; wram_simp [hcv, hone, hlim', hβ, hh, hpT])
  obtain ⟨k₁cc, k₁one, k₁lim, k₁β, k₁h, k₁pT⟩ := k₁
  wram_exec [hR, hF₂e, k₁cc, k₁one]
  refine ⟨⟨by wram_simp; exact hst₂', by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hm₂ a (by omega), em, hM a ha], by wram_simp [k₁lim],
    by wram_simp [k₁β], by wram_simp [k₁h], by wram_simp [k₁one], by wram_simp [k₁pT]⟩,
    by wram_simp⟩

/-- **Bareiss–Jordan elimination over the first `colLimit ≤ n` columns on the word RAM.** For an
`m × n` integer table `T` at `ptab` below the frontier `f`, with entries bounded by `B`, and
`K = log₂ (stageEntryBound m n B) + 1`, the program builds the initial state `bareissInit T` at
the frontier and runs `BareissStepW` on the columns `0, …, colLimit - 1`. It leaves in `res` a
pointer to the state `bareissElimCols T colLimit`, within `time m n colLimit K` instructions and
`alloc m n colLimit K` cells. Memory below `f`, the radix, the half width, `ptab` and `lim` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 111) {T : IntTable} {colLimit B f : ℕ}
    (hlim : colLimit ≤ T.numCols)
    (hB : ∀ i : Fin T.numRows, ∀ j : Fin T.numCols, |T.toMatrix i j| ≤ (B : ℤ))
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hl : x.regs lim = colLimit) (htab : IntTableAt w x.mem (x.regs ptab) T f)
    (hfit : Fits w (f + alloc T.numRows T.numCols colLimit
      (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1))) :
    ∃ y, ExecWithin w program x y (time T.numRows T.numCols colLimit
        (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1)) ∧
      BareissStateAt w y.mem (y.regs res) (bareissElimCols T colLimit) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc T.numRows T.numCols colLimit
        (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs ptab = x.regs ptab ∧ y.regs lim = colLimit := by
  obtain ⟨E, hE⟩ : ∃ E, BareissStepW.alloc T.numRows T.numCols
      (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1) = E := ⟨_, rfl⟩
  unfold alloc at hfit ⊢
  unfold time
  rw [hE] at hfit ⊢
  have hT := htab.1
  have hfit' : Fits w (f + 9 + T.numRows + colLimit * E) := hfit.of_le (by omega)
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (init_exec hw x hf htab (hfit.of_le (by omega)))
    with x₁ ⟨hst₁, hq₁, hF₁, hM₁, hone₁, hr₁⟩
  wram_exec [hq₁]
  refine WP.name fun x₂ hx₂ => ?_
  have hI : ElimInv w T colLimit E f (x.regs ptab) x.mem (x₂.regs cc) x₂ := by
    have hcc : x₂.regs cc = 0 := by subst hx₂; wram_simp
    rw [hcc]
    refine ⟨?_, by subst hx₂; wram_simp [hF₁]; omega, by subst hx₂; wram_simp [hF₁]; omega,
      fun a ha => by subst hx₂; wram_simp; exact hM₁ a ha, ?_, ?_, ?_,
      by subst hx₂; wram_simp [hone₁], ?_⟩
    · subst hx₂; wram_simp [hq₁, hF₁]
      rw [← hF₁, ← hq₁]
      exact hst₁
    · subst hx₂; wram_simp; rw [hr₁ lim (by decide) (by decide), hl]
    · subst hx₂; wram_simp; rw [hr₁ beta (by decide) (by decide), hbeta]
    · subst hx₂; wram_simp; rw [hr₁ half (by decide) (by decide), hhalf]
    · subst hx₂; wram_simp; rw [hr₁ ptab (by decide) (by decide)]
  have hcc₀ : x₂.regs cc = 0 := by subst hx₂; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := cc) (limit := lim) (N := colLimit)
    (T := BareissStepW.time T.numRows T.numCols
      (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1) + 8) (body := body)
    (ElimInv w T colLimit E f (x.regs ptab) x.mem) (fun y hy => hy.2.2.2.2.1)
    (body_step hw hT hlim hB hE hfit') (by rw [hcc₀]; omega) hI
  rw [hcc₀, Nat.sub_zero] at hy
  have htime : colLimit * (BareissStepW.time T.numRows T.numCols
      (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1) + 8 + 2) =
      colLimit * (BareissStepW.time T.numRows T.numCols
      (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1) + 10) := by ring
  refine WP.of_execWithin hy ?_
  obtain ⟨hyst, hyF₁, hyF₂, hyM, hylim, hyβ, hyh, -, hypT⟩ := hyI
  wram_exec
  refine ⟨?_, by wram_simp; exact hyF₁, by wram_simp; omega,
    fun a ha => by wram_simp; exact hyM a ha, by wram_simp [hyβ], by wram_simp [hyh],
    by wram_simp [hypT], by wram_simp [hylim]⟩
  wram_simp
  exact hyst

/-- **Elimination on renamed registers.** `BareissElimColsW.exec` for the program run on the
registers chosen by an injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 111 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {T : IntTable} {colLimit B f : ℕ} (hlim : colLimit ≤ T.numCols)
    (hB : ∀ i : Fin T.numRows, ∀ j : Fin T.numCols, |T.toMatrix i j| ≤ (B : ℤ))
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hl : x.regs (g lim) = colLimit)
    (htab : IntTableAt w x.mem (x.regs (g ptab)) T f)
    (hfit : Fits w (f + alloc T.numRows T.numCols colLimit
      (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time T.numRows T.numCols colLimit
        (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1)) ∧
      BareissStateAt w y.mem (y.regs (g res)) (bareissElimCols T colLimit)
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc T.numRows T.numCols colLimit
        (Nat.log 2 (stageEntryBound T.numRows T.numCols B) + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g ptab) = x.regs (g ptab) ∧ y.regs (g lim) = colLimit ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hlim hB hbeta hhalf hf hl htab hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end BareissElimColsW


end SingleExponentialLIP.WordRAM
