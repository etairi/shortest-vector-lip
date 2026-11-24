import SingleExponentialLIP.WordRAM.OracleContracts
import SingleExponentialLIP.Algorithm.HNFFromSquare
import SingleExponentialLIP.WordRAM.LinAlg.RatSolve

/-!
# The row-style Hermite normal form on the word RAM (Lemma 1, [KB79])

Lemma 1 of the paper (*Coordinate bounds*) computes integral bases with "polynomial-time integer
normal forms [KB79]". At Level F, `SquareHNFOracle.toHNFOracle` (`Algorithm/HNFFromSquare.lean`)
derives the row-style Hermite normal form of an integer matrix `B : Matrix (Fin k) (Fin N) ℤ` from
the cited square normal form of [KB79] (`SquareHNFOracle`): the reduced row echelon form `R` of `B`
over `ℚ` (`hnfRref`, cslib-frontier's `rationalElim`), the pivot columns `P` read off `R`
(`hnfLead`), the cited normal form `L = O.run B_Pᵀ` of the pivot minor, the reduction
`H_P = hnfReduce id Lᵀ` above the pivots, and the lift `H = (H_P R).num`; the input itself if a row
of `R` vanishes. This file implements exactly that function on the word RAM, taking a word-RAM
program for [KB79] as a structure argument `C : SquareHNFCode O` (the hypothesis of
`WordRAM/OracleContracts.lean`) and calling it through `Code.rename`.

## Programs

* `HNFGather` (16 registers): the table of `(M.submatrix id P)ᵀ` for a word array of column
  indices `P`, sharing the integers of `M`. Used for `B_Pᵀ` and for `Lᵀ` (with `P = id`).
* `HNFFront` (136 registers; `BareissElimColsW` and `HNFGather` in the bank `0, …, 110`): the
  elimination of `B` (`bareissElimCols (hnfIntTable B) N = hnfState B`, the state behind
  `hnfRref B`), the scan of the rows of the echelon form for their leading entries
  (`hnfRref_apply`, `hnfLead_eq_some_of`, `hnfLead_eq_none_of`), a flag recording whether every row
  has one, and then the table of `B_Pᵀ`.
* `HNFRedStep` (70 registers; `IntDiv`, `IntMul`, `IntSub` in the bank `0, …, 44`): one step
  `hnfReduceStep id M j`, rows `i < j` losing `⌊M i j / M j j⌋` times row `j`, the other rows
  sharing the old integers.
* `HNFRedLoop` (79 registers; `HNFRedStep` in the bank `0, …, 69`): `hnfReduceUpTo id M n`.
* `HNFLift` (88 registers; `IntMul`, `IntAdd`, `IntNeg`, `RatMake` in the bank `0, …, 56`): the
  numerators of `(Σₜ H_P i t E (prs t) j) / Δ` (`liftEntry`) for a table `E` with pivot rows `prs`
  and pivot determinant `Δ`: integer dot products, the sign of `Δ` moved to the numerator, and
  `RatMake`.
* `HNFBack` (107 registers): the identity array, `Lᵀ` (`HNFGather`), `HNFRedLoop`, `HNFLift`.
* `HNFW` (`C.r + 150` registers; `C.code`, `HNFFront`, `HNFBack` in banks below `C.r + 136`):
  the front; if a row has no leading entry, the input pointer; otherwise `C.code` on `B_Pᵀ` and
  the back. `HNFW.exec`: the result is `(SquareHNFOracle.toHNFOracle O).run B`, exactly.

## Heights

* The elimination: `bareissInv_entry_bound` (`HNFW.elim_bounds`, `elimBound k N s =
  stageEntryBound k N 2^s` for entries of `B` at most `2^s`, `s = intMatSize B`).
* The normal form of [KB79]: lower triangular with positive diagonal and reduced entries, so
  `|L i j| ≤ L i i ≤ |det B_P| ≤ k! (2^s)^k` (`IsHermiteKB79.abs_le_of_abs_le`); the pivot minor is
  nonsingular when every row of `hnfRref B` has a leading entry (`det_hnfPiv_ne_zero`).
* The reduction stages: every entry of every stage `hnfReduceUpTo id T s` of an upper triangular
  `T` with positive diagonal and entries at most `b` is at most `hnfRedBound k b = k (k k! b^k) b`
  (`abs_hnfReduceUpTo_le`: the first `s` rows are `W T'` for the reduction of the first `s` rows
  `T'` of `T`, `hnfReduceUpTo_submatrix_castLE`, and `W` is bounded by Cramer's rule,
  `IsHermiteAt.abs_mult_le`; the other rows are unchanged, `hnfReduceUpTo_apply_of_le`).
  `HNFW.stage_bounds`, `HNFW.stageBound k s`.

## Costs

`HNFW.time C B = HNFW.callBound C B + HNFW.polyTime k N (intMatSize B)`: the contract's bound
`citedPolyBound C.c (intMatSize B_Pᵀ)` at the actual call argument (`0` without a call) plus
`polyTime k N s = HNFFront.time k N (elimBits k N s) + HNFBack.time k N (stageBound k s)
(elimBound k N s) + 50`, an explicit composition of the cost polynomials of the routines; likewise
`HNFW.alloc`. `HNFW.time_le`: at most `citedPolyBound C.c (intMatSize B) + polyTime k N s`
(`intMatSize_call_le`). The word size enters only through `2 ≤ w` and the single `Fits`
hypothesis.

## Main results

* `HNFW.exec`, `HNFW.exec_rename`: the Hermite normal form on the word RAM.
* `HNFFront.exec`, `HNFRedStep.exec`, `HNFRedLoop.exec`, `HNFLift.exec`, `HNFBack.exec`,
  `HNFGather.exec`, with their `exec_rename` forms.
* Level F: `hnfRref_apply`, `det_hnfPiv_ne_zero`, `abs_hnfReduceUpTo_le`,
  `IsHermiteKB79.abs_le_of_abs_le`, `HNFW.hnfOfPivots_eq` (the lift in exact arithmetic).
* Representation: `intMatTableAt_iff` (integer matrices in tables, cell by cell),
  `IntMatTableAt.hnfIntTable`, `IntAbove`.

## Implementation notes

All new data lie in `[f, frontier)` and nothing below `f` is written. The result may share data
below `f` (the input itself when a row of the echelon form vanishes, and the integers of `B` in
`B_Pᵀ`). The pivot determinant `Δ` of the elimination may be negative; its sign is moved to the
numerator (`divInt_eq_signed`) before `RatMake`.
-/

namespace SingleExponentialLIP.Algorithm

open Matrix Cslib.LinearAlgebra
open scoped Nat

variable {k N : ℕ}

/-! ### The elimination behind `hnfRref` -/

/-- The integer table that `rationalElim` eliminates for `hnfRref B`. -/
abbrev hnfIntTable (B : Matrix (Fin k) (Fin N) ℤ) : IntTable := clearDenoms (hnfRatTable B)

/-- The final state of the elimination behind `hnfRref B`. -/
abbrev hnfState (B : Matrix (Fin k) (Fin N) ℤ) : BareissState := bareissElim (hnfIntTable B)

/-- A product of denominators of integers is `1`. -/
theorem foldl_mul_den_eq_of_den_eq_one (r : List ℚ) (hr : ∀ q ∈ r, q.den = 1) (acc : ℕ) :
    r.foldl (fun acc q => acc * q.den) acc = acc := by
  induction r generalizing acc with
  | nil => rfl
  | cons q r ih =>
    rw [List.foldl_cons, hr q List.mem_cons_self, Nat.mul_one]
    exact ih (fun q' hq' => hr q' (List.mem_cons_of_mem _ hq')) acc

/-- The entries of `hnfRatTable B` in range. -/
theorem hnfRatTable_entry (B : Matrix (Fin k) (Fin N) ℤ) {i j : ℕ} (hi : i < k) (hj : j < N) :
    (hnfRatTable B).entry i j = (B ⟨i, hi⟩ ⟨j, hj⟩ : ℚ) := by
  have h := congrFun (congrFun (hnfRatTable_toMatrix B) ⟨i, hi⟩) ⟨j, hj⟩
  simpa [RatTable.toMatrix_apply] using h

/-- The table `hnfIntTable B` is `B`: its row multipliers are `1`. -/
theorem hnfIntTable_entry (B : Matrix (Fin k) (Fin N) ℤ) {i j : ℕ} (hi : i < k) (hj : j < N) :
    (hnfIntTable B).entry i j = B ⟨i, hi⟩ ⟨j, hj⟩ := by
  have h := clearDenoms_toMatrix_apply (hnfRatTable B) ⟨i, hi⟩ ⟨j, hj⟩
  have hmul : rowMultiplier (hnfRatTable B) ⟨i, hi⟩ = 1 := by
    unfold rowMultiplier rowDenomProd
    refine foldl_mul_den_eq_of_den_eq_one _ (fun q hq => ?_) 1
    simp only [normalizedRatRow, List.mem_map, List.mem_range] at hq
    obtain ⟨j', hj', rfl⟩ := hq
    have hj'' : j' < N := hj'
    rw [hnfRatTable_entry B hi hj'']
    exact Rat.den_intCast _
  rw [hmul, Nat.cast_one, one_mul, RatTable.toMatrix_apply, hnfRatTable_entry B hi hj] at h
  exact_mod_cast h

/-- The dimensions of `hnfIntTable B`. -/
theorem hnfIntTable_dims (B : Matrix (Fin k) (Fin N) ℤ) :
    (hnfIntTable B).numRows = k ∧ (hnfIntTable B).numCols = N := ⟨rfl, rfl⟩

/-- `hnfIntTable B` is rectangular. -/
theorem hnfIntTable_wellFormed (B : Matrix (Fin k) (Fin N) ℤ) : (hnfIntTable B).WellFormed :=
  clearDenoms_wellFormed _

/-- The invariant of the final state behind `hnfRref B`. -/
theorem hnfState_inv (B : Matrix (Fin k) (Fin N) ℤ) :
    BareissInv (hnfIntTable B) N (hnfState B) :=
  bareissElim_inv (hnfIntTable_wellFormed B)

/-- **The entries of `hnfRref B`**: the rows of pivot rows of the final state divided by the pivot
determinant, then zero rows. -/
theorem hnfRref_apply (B : Matrix (Fin k) (Fin N) ℤ) (i : Fin k) (j : Fin N) :
    hnfRref B i j =
      if h : (i : ℕ) < (hnfState B).pivotRows.length then
        Rat.divInt ((hnfState B).table.entry ((hnfState B).pivotRows[(i : ℕ)]) j)
          (hnfState B).pivotDet
      else 0 := by
  have hcols : (hnfState B).table.numCols = N := (hnfState_inv B).dims.2
  show (rationalElim (hnfRatTable B)).rref.entry i j = _
  simp only [rationalElim, RatTable.entry, hnfState, hnfIntTable] at hcols ⊢
  set st := bareissElim (clearDenoms (hnfRatTable B)) with hst
  have hlen : (bareissElim (clearDenoms (hnfRatTable B))).pivotRows.length =
      st.pivotRows.length := rfl
  split_ifs with h
  · have hl : (i : ℕ) < (st.pivotRows.map (scaledIntRow st.table st.pivotDet)).length := by
      rw [List.length_map]; exact h
    rw [List.getD_append _ _ _ _ hl, List.getD_eq_getElem (l := st.pivotRows.map _) _ hl,
      List.getElem_map]
    unfold scaledIntRow
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range, hcols]; exact j.2),
      List.getElem_map, List.getElem_range]
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map]
    have hl : (i : ℕ) - st.pivotRows.length <
        (List.replicate (k - st.pivotRows.length) (List.replicate N (0 : ℚ))).length := by
      rw [List.length_replicate]; omega
    rw [List.getD_eq_getElem _ _ hl, List.getElem_replicate]
    simp

/-- The pivot determinant of the final state is nonzero. -/
theorem hnfState_pivotDet_ne_zero (B : Matrix (Fin k) (Fin N) ℤ) : (hnfState B).pivotDet ≠ 0 :=
  (hnfState_inv B).pivotDet_ne_zero

/-! ### Leading entries -/

/-- The first nonzero entry, from its position. -/
theorem hnfLead_eq_some_of {v : Fin N → ℚ} {j₀ : Fin N} (h₀ : v j₀ ≠ 0)
    (hlt : ∀ j < j₀, v j = 0) : hnfLead v = some j₀ := by
  rw [hnfLead, Fin.find?_eq_some_iff]
  refine ⟨decide_eq_true h₀, fun j hj => decide_eq_false fun h => h (hlt j hj)⟩

/-- No nonzero entry. -/
theorem hnfLead_eq_none_of {v : Fin N → ℚ} (h : ∀ j, v j = 0) : hnfLead v = none := by
  rw [hnfLead, Fin.find?_eq_none_iff]
  exact fun j => decide_eq_false fun h' => h' (h j)

/-- The entries of row `i < rank` of `hnfRref B` vanish exactly with those of its pivot row. -/
theorem hnfRref_eq_zero_iff (B : Matrix (Fin k) (Fin N) ℤ) {i : Fin k}
    (hi : (i : ℕ) < (hnfState B).pivotRows.length) (j : Fin N) :
    hnfRref B i j = 0 ↔ (hnfState B).table.entry ((hnfState B).pivotRows[(i : ℕ)]) j = 0 := by
  rw [hnfRref_apply, dite_eq_left hi]
  exact Rat.divInt_eq_zero (hnfState_pivotDet_ne_zero B)

/-- The rows of `hnfRref B` from the rank on vanish. -/
theorem hnfRref_eq_zero_of_le (B : Matrix (Fin k) (Fin N) ℤ) {i : Fin k}
    (hi : (hnfState B).pivotRows.length ≤ i) (j : Fin N) : hnfRref B i j = 0 := by
  rw [hnfRref_apply, dite_eq_right (by omega)]

/-! ### The pivot minor is nonsingular -/

/-- The pivot columns read off `hnfRref B` when every row has a leading entry. -/
def hnfPiv (B : Matrix (Fin k) (Fin N) ℤ) (h : ∀ i, (hnfLead (hnfRref B i)).isSome) :
    Fin k → Fin N :=
  fun i => (hnfLead (hnfRref B i)).get (h i)

/-- **The pivot minor is nonsingular** when every row of `hnfRref B` has a leading entry: the
rows of `hnfRref B` are combinations of those of `B` and vice versa, and evaluating at the pivot
columns gives `D B_P = 1`. -/
theorem det_hnfPiv_ne_zero (B : Matrix (Fin k) (Fin N) ℤ)
    (h : ∀ i, (hnfLead (hnfRref B i)).isSome) :
    (B.submatrix id (hnfPiv B h)).det ≠ 0 := by
  have hRe := hnfRref_isReducedRowEchelon B
  have hspan := span_hnfRref B
  set R := hnfRref B with hRdef
  set P := hnfPiv B h with hPdef
  have hlead : ∀ i, R.IsLeadingEntry i (P i) := fun i =>
    ⟨fun j hj => hnfLead_get_minimal (h i) j hj, hnfLead_get_ne_zero (h i)⟩
  have hRP : ∀ t l, R t (P l) = if t = l then 1 else 0 := by
    intro t l
    split_ifs with htl
    · rw [htl]
      exact hRe.eq_one (hlead l)
    · exact hRe.eq_zero_of_ne_of_isLeadingEntry htl (hlead l)
  have hD : ∀ t, ∃ d : Fin k → ℚ, ∑ s, d s • (B.map (Int.castRingHom ℚ)) s = R t := by
    intro t
    have hmem : R t ∈ Submodule.span ℚ (Set.range (B.map (Int.castRingHom ℚ))) := by
      rw [← hspan]
      exact Submodule.subset_span ⟨t, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
  choose D hD using hD
  have hDB : Matrix.of D * (B.submatrix id P).map (Int.castRingHom ℚ) = 1 := by
    ext t l
    have h₁ := congrFun (hD t) (P l)
    rw [Finset.sum_apply] at h₁
    rw [Matrix.mul_apply, Matrix.one_apply, ← hRP t l, ← h₁]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    rfl
  intro h0
  have h₂ := congrArg Matrix.det hDB
  rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero, mul_zero,
    Matrix.det_one] at h₂
  exact zero_ne_one h₂

/-- The pivot columns strictly increase, so `k ≤ N`. -/
theorem hnfPiv_strictMono (B : Matrix (Fin k) (Fin N) ℤ)
    (h : ∀ i, (hnfLead (hnfRref B i)).isSome) : StrictMono (hnfPiv B h) := by
  have hRe := hnfRref_isReducedRowEchelon B
  have hlead : ∀ i, (hnfRref B).IsLeadingEntry i (hnfPiv B h i) := fun i =>
    ⟨fun j hj => hnfLead_get_minimal (h i) j hj, hnfLead_get_ne_zero (h i)⟩
  intro i₁ i₂ hlt
  by_contra hle
  rw [not_lt] at hle
  exact (hlead i₂).2 (hRe.isRowEchelon hlt fun j₁ hj₁ =>
    (hlead i₁).1 j₁ (lt_of_lt_of_le hj₁ hle))

/-- With leading entries in every row, `k ≤ N`. -/
theorem le_of_hnfLead (B : Matrix (Fin k) (Fin N) ℤ) (h : ∀ i, (hnfLead (hnfRref B i)).isSome) :
    k ≤ N := by
  simpa using Fintype.card_le_of_injective _ (hnfPiv_strictMono B h).injective

/-! ### The reduction above the pivots: frames and heights -/

/-- The rows from `s` on are unchanged by the first `s` reduction steps. -/
theorem hnfReduceUpTo_apply_of_le {n : ℕ} (piv : Fin k → Fin n) (M : Matrix (Fin k) (Fin n) ℤ)
    (s : ℕ) {i : Fin k} (hi : s ≤ i) : hnfReduceUpTo piv M s i = M i := by
  induction s with
  | zero => rw [hnfReduceUpTo_zero]
  | succ s ih =>
    funext c
    rw [hnfReduceUpTo_succ]
    split_ifs with hs
    · rw [hnfReduceStep_apply, ite_eq_right (by
        intro h
        have : (i : ℕ) < s := h
        omega)]
      exact congrFun (ih (by omega)) c
    · exact congrFun (ih (by omega)) c

/-- The reduction steps commute with taking the first `s` rows. -/
theorem hnfReduceUpTo_submatrix_castLE {n : ℕ} (piv : Fin k → Fin n)
    (M : Matrix (Fin k) (Fin n) ℤ) {s : ℕ} (hs : s ≤ k) (t : ℕ) (ht : t ≤ s) :
    hnfReduceUpTo (piv ∘ Fin.castLE hs) (M.submatrix (Fin.castLE hs) id) t =
      (hnfReduceUpTo piv M t).submatrix (Fin.castLE hs) id := by
  induction t with
  | zero => rw [hnfReduceUpTo_zero, hnfReduceUpTo_zero]
  | succ t ih =>
    have hts : t < s := by omega
    have htk : t < k := by omega
    rw [hnfReduceUpTo_succ, dite_eq_left hts, hnfReduceUpTo_succ, dite_eq_left htk, ih (by omega)]
    ext i c
    have hcast : Fin.castLE hs ⟨t, hts⟩ = ⟨t, htk⟩ := Fin.ext rfl
    simp only [hnfReduceStep_apply, Matrix.submatrix_apply, id, Function.comp_apply, hcast]
    have hiff : i < (⟨t, hts⟩ : Fin s) ↔ Fin.castLE hs i < (⟨t, htk⟩ : Fin k) := by
      rw [Fin.lt_def, Fin.lt_def]
      rfl
    by_cases h : i < (⟨t, hts⟩ : Fin s)
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h'))]

/-- The steps after the last row do nothing. -/
theorem hnfReduceUpTo_of_le {n : ℕ} (piv : Fin k → Fin n) (M : Matrix (Fin k) (Fin n) ℤ)
    {s : ℕ} (hs : k ≤ s) : hnfReduceUpTo piv M s = hnfReduceUpTo piv M k := by
  induction s with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le hs with h | h
    · subst h
      rfl
    · rw [hnfReduceUpTo_succ, dite_eq_right (by omega), ih (by omega)]

/-- The bound on the entries of every stage of the reduction of an upper triangular matrix with
positive diagonal and entries at most `b` (Cramer's rule on the leading block). -/
def hnfRedBound (k : ℕ) (b : ℤ) : ℤ := k * (k * k ! * b ^ k) * b

/-- **Heights of the reduction stages.** For an upper triangular `T` with positive diagonal and
entries at most `b` in absolute value, every entry of every stage `hnfReduceUpTo id T s` is at most
`k (k · k! · b^k) b` in absolute value: the first `s` rows are `W T'` for the first `s` rows `T'`
of `T` and the unimodular `W` of the reduction of `T'`, whose entries are bounded by Cramer's rule
(`IsHermiteAt.abs_mult_le`); the other rows are those of `T`. -/
theorem abs_hnfReduceUpTo_le {T : Matrix (Fin k) (Fin k) ℤ} (htri : ∀ i c, c < i → T i c = 0)
    (hpos : ∀ i, 0 < T i i) {b : ℤ} (hb : ∀ i c, |T i c| ≤ b) (s : ℕ) (i c : Fin k) :
    |hnfReduceUpTo id T s i c| ≤ hnfRedBound k b := by
  have hb1 : 1 ≤ b := le_trans (by have := hpos i; rw [abs_of_pos this]; omega) (hb i i)
  have hb0 : 0 ≤ b := by omega
  have hk : 1 ≤ k := by have := i.2; omega
  have hkb : b ≤ hnfRedBound k b := by
    unfold hnfRedBound
    have h1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have h2 : (1 : ℤ) ≤ (k ! : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
    have h3 : (1 : ℤ) ≤ b ^ k := one_le_pow₀ hb1
    have h4 : (1 : ℤ) ≤ k * k ! * b ^ k := by
      have := mul_le_mul h1 h2 zero_le_one (by omega)
      have := mul_le_mul this h3 zero_le_one (by positivity)
      simpa using this
    have h5 : (1 : ℤ) ≤ k * (k * k ! * b ^ k) := by
      have := mul_le_mul h1 h4 zero_le_one (by omega)
      simpa using this
    nlinarith
  -- reduce to `s ≤ k`
  wlog hsk : s ≤ k generalizing s
  · rw [hnfReduceUpTo_of_le id T (by omega)]
    exact this k le_rfl
  by_cases hi : s ≤ (i : ℕ)
  · rw [hnfReduceUpTo_apply_of_le id T s hi]
    exact (hb i c).trans hkb
  · rw [not_le] at hi
    set T' : Matrix (Fin s) (Fin k) ℤ := T.submatrix (Fin.castLE hsk) id with hT'
    have hz : ∀ i' c', c' < (id ∘ Fin.castLE hsk) i' → T' i' c' = 0 := fun i' c' hc' =>
      htri _ _ hc'
    have hp : ∀ i', 0 < T' i' ((id ∘ Fin.castLE hsk) i') := fun i' => hpos _
    have hmono : StrictMono (id ∘ Fin.castLE hsk) := fun a b hab => by
      show (a : ℕ) < (b : ℕ)
      exact hab
    obtain ⟨hH, W, hW, hHW⟩ := hnfReduce_spec hmono hz hp
    have hres : hnfReduce (id ∘ Fin.castLE hsk) T' =
        (hnfReduceUpTo id T s).submatrix (Fin.castLE hsk) id :=
      hnfReduceUpTo_submatrix_castLE id T hsk s le_rfl
    have hb' : ∀ i' c', |T' i' c'| ≤ b := fun i' c' => hb _ _
    have hWb : ∀ i' l, |W i' l| ≤ s * s ! * b ^ s := fun i' l => hH.abs_mult_le hW hHW hb' i' l
    have hentry : hnfReduceUpTo id T s i c = (W * T') ⟨i, hi⟩ c := by
      rw [← hHW, hres]
      rfl
    rw [hentry, Matrix.mul_apply]
    have hs1 : (s : ℤ) ≤ k := by exact_mod_cast hsk
    have hfac : (s ! : ℤ) ≤ k ! := by exact_mod_cast Nat.factorial_le hsk
    have hpow : b ^ s ≤ b ^ k := pow_le_pow_right₀ hb1 hsk
    calc |∑ l, W ⟨i, hi⟩ l * T' l c| ≤ ∑ l, |W ⟨i, hi⟩ l * T' l c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin s, (s * s ! * b ^ s) * b := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]
          exact mul_le_mul (hWb _ l) (hb' l c) (abs_nonneg _) (by positivity)
      _ = s * (s * s ! * b ^ s) * b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ hnfRedBound k b := by
          unfold hnfRedBound
          have e1 : (s : ℤ) * s ! * b ^ s ≤ k * k ! * b ^ k := by
            have := mul_le_mul hs1 hfac (by positivity) (by positivity)
            exact mul_le_mul this hpow (by positivity) (by positivity)
          have e2 : (s : ℤ) * (s * s ! * b ^ s) ≤ k * (k * k ! * b ^ k) :=
            mul_le_mul hs1 e1 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right e2 hb0

/-! ### The normal form of [KB79]: heights -/

/-- The entries of a normal form of [KB79] are at most the diagonal entry of their row. -/
theorem IsHermiteKB79.abs_le_diag {L : Matrix (Fin k) (Fin k) ℤ} (hL : IsHermiteKB79 L)
    (i j : Fin k) : |L i j| ≤ L i i := by
  obtain ⟨hup, hpos, hred⟩ := hL
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hup i j h, abs_zero]
    exact (hpos i).le
  · rw [abs_of_pos (hpos i)]
  · obtain ⟨h₁, h₂⟩ := hred i j h
    rw [abs_of_nonpos h₁]
    exact h₂.le

/-- The diagonal entries of a normal form `L = A K` of [KB79] (`K` unimodular) are at most
`|det A|`: they are positive and multiply to `|det L| = |det A|`. -/
theorem IsHermiteKB79.diag_le_abs_det {L A K : Matrix (Fin k) (Fin k) ℤ} (hL : IsHermiteKB79 L)
    (hK : IsUnit K) (hLK : L = A * K) (i : Fin k) : L i i ≤ |A.det| := by
  obtain ⟨hup, hpos, -⟩ := hL
  have hlow : L.IsLowerTriangular := fun a b hab => hup a b hab
  have hdet : L.det = ∏ t, L t t := Matrix.det_of_isLowerTriangular L hlow
  have hprod : 0 < ∏ t, L t t := Finset.prod_pos fun t _ => hpos t
  have hAK : |L.det| = |A.det| := by
    rw [hLK, Matrix.det_mul, abs_mul, abs_det_eq_one_of_isUnit hK, mul_one]
  rw [← hAK, hdet, abs_of_pos hprod]
  exact Int.le_of_dvd hprod (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

/-- The entries of a normal form `L = A K` of [KB79] are at most `|det A| ≤ k! a^k` for entries
of `A` at most `a`. -/
theorem IsHermiteKB79.abs_le_of_abs_le {L A K : Matrix (Fin k) (Fin k) ℤ} (hL : IsHermiteKB79 L)
    (hK : IsUnit K) (hLK : L = A * K) {a : ℤ} (ha : ∀ i j, |A i j| ≤ a) (i j : Fin k) :
    |L i j| ≤ k ! * a ^ k :=
  (hL.abs_le_diag i j).trans ((hL.diag_le_abs_det hK hLK i).trans (abs_det_le_of_abs_le ha))

end SingleExponentialLIP.Algorithm

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra
open scoped Matrix

/-! ### Integer matrices as tables -/

/-- The integer table of the rows of a matrix. -/
def matIntTable {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) : IntTable :=
  ⟨k, l, List.ofFn fun i => List.ofFn fun j => M i j⟩

/-- The table of a matrix is well formed. -/
theorem matIntTable_wellFormed {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) :
    (matIntTable M).WellFormed := by
  refine ⟨by simp [matIntTable], fun row hrow => ?_⟩
  simp only [matIntTable, List.mem_ofFn] at hrow
  obtain ⟨i, rfl⟩ := hrow
  simp [matIntTable]

/-- The entries of the table of a matrix. -/
theorem matIntTable_entry {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) (i : Fin k) (j : Fin l) :
    (matIntTable M).entry i j = M i j := by
  simp [matIntTable, IntTable.entry, Cslib.rowEntry, List.getD_eq_getElem?_getD]

/-- A row-major index is below the size of the table. -/
theorem rowMajor_lt {k l i j : ℕ} (hi : i < k) (hj : j < l) : i * l + j < k * l := by
  have := Nat.mul_le_mul_right l (show i + 1 ≤ k by omega)
  rw [Nat.succ_mul] at this
  omega

/-- Two row-major indices of different entries differ. -/
theorem rowMajor_ne {l i j i' j' : ℕ} (hj : j < l) (hj' : j' < l) (h : i ≠ i' ∨ j ≠ j') :
    i * l + j ≠ i' * l + j' := by
  intro heq
  have h1 : (i * l + j) / l = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have h2 : (i' * l + j') / l = i' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj', Nat.zero_add]
  have hii : i = i' := by rw [← h1, ← h2, heq]
  subst hii
  omega

/-- **Integer matrices in tables, cell by cell.** An integer matrix at `p` is the header `k, l` and
the `k l` pointers to integers, below `f`. -/
theorem intMatTableAt_iff {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {k l : ℕ} {M : Matrix (Fin k) (Fin l) ℤ}
    {f : ℕ} :
    IntMatTableAt w m p M f ↔ p + 2 + k * l ≤ f ∧ m p = k ∧ m (p + 1) = l ∧
      ∀ (i : Fin k) (j : Fin l), IntAt w m (m (p + 2 + (i * l + j))) (M i j) f := by
  constructor
  · rintro ⟨T, ⟨hWF, hsz, hr, hc, hent⟩, hk, hl, hM⟩
    subst hk hl
    refine ⟨hsz, hr, hc, fun i j => ?_⟩
    rw [← hM]
    exact hent i i.2 j j.2
  · rintro ⟨hsz, hr, hc, hent⟩
    refine ⟨matIntTable M, ⟨matIntTable_wellFormed M, hsz, hr, hc, fun i hi j hj => ?_⟩, rfl, rfl,
      matIntTable_entry M⟩
    have := hent ⟨i, hi⟩ ⟨j, hj⟩
    have he : (matIntTable M).entry i j = M ⟨i, hi⟩ ⟨j, hj⟩ := matIntTable_entry M ⟨i, hi⟩ ⟨j, hj⟩
    change IntAt w m (m (p + 2 + (i * l + j))) ((matIntTable M).entry i j) f
    rw [he]
    exact this

/-- The input table of `hnfRun`: an integer matrix in a table is the table `hnfIntTable B` that
`rationalElim` eliminates. -/
theorem IntMatTableAt.hnfIntTable {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {k N : ℕ}
    {B : Matrix (Fin k) (Fin N) ℤ} {f : ℕ} (h : IntMatTableAt w m p B f) :
    IntTableAt w m p (Algorithm.hnfIntTable B) f := by
  obtain ⟨hsz, hr, hc, hent⟩ := intMatTableAt_iff.1 h
  refine ⟨Algorithm.hnfIntTable_wellFormed B, hsz, hr, hc, fun i hi j hj => ?_⟩
  rw [Algorithm.hnfIntTable_entry B hi hj]
  exact hent ⟨i, hi⟩ ⟨j, hj⟩

/-! ### Gathering pointers into a new table -/

namespace HNFGather

/-- The base address of the source pointers (preserved). -/
abbrev sb : Fin 16 := 0
/-- The row length of the source table (preserved). -/
abbrev stride : Fin 16 := 1
/-- The address of the word array of column indices (preserved). -/
abbrev cols : Fin 16 := 2
/-- The dimension `n` (preserved). -/
abbrev nn : Fin 16 := 3
/-- The frontier. -/
abbrev frontier : Fin 16 := 4
/-- The result: the address of the new table. -/
abbrev res : Fin 16 := 5
/-- Constant one. -/
abbrev one : Fin 16 := 6
/-- Constant two. -/
abbrev two : Fin 16 := 7
/-- The row index `a`. -/
abbrev aa : Fin 16 := 8
/-- The column index `b`. -/
abbrev bb : Fin 16 := 9
/-- The source column `P a` of row `a`. -/
abbrev ci : Fin 16 := 10
/-- The address of the first pointer cell of the new table. -/
abbrev base : Fin 16 := 11
/-- Address scratch. -/
abbrev addr : Fin 16 := 12
/-- Scratch. -/
abbrev tmp : Fin 16 := 13
/-- The pointer moved. -/
abbrev v : Fin 16 := 14
/-- The address of the first pointer cell of row `a` of the new table. -/
abbrev rowd : Fin 16 := 15

/-- Entry `(a, b)` of the new table: the source pointer of entry `(b, P a)`. -/
def cellBody : Code .standard 16 := ram[
  tmp ← bb * stride; tmp ← tmp + ci; tmp ← sb + tmp; v ← *tmp;
  addr ← rowd + bb; *addr ← v; bb ← bb + one ]

/-- The loop over the columns `b`. -/
def rowLoop : Code .standard 16 := .loop (.lt bb nn) cellBody

/-- Row `a` of the new table. -/
def rowBody : Code .standard 16 := ram[
  addr ← cols + aa; ci ← *addr; tmp ← aa * nn; rowd ← base + tmp;
  bb ← #0; ⟪rowLoop⟫; aa ← aa + one ]

/-- The loop over the rows `a`. -/
def rowsLoop : Code .standard 16 := .loop (.lt aa nn) rowBody

/-- **Gathering a transposed column selection**: the `n × n` table whose entry `(a, b)` is the
source pointer of entry `(b, P a)`, for the column indices `P a` in a word array. -/
def program : Code .standard 16 := ram[
  one ← #1; two ← #2;
  res ← frontier; *res ← nn; addr ← res + one; *addr ← nn;
  base ← res + two; tmp ← nn * nn; frontier ← base + tmp;
  aa ← #0; ⟪rowsLoop⟫ ]

/-- The instruction bound for dimension `n`. -/
def time (n : ℕ) : ℕ := n * (n * 9 + 10) + 14

/-- The registers written by the loops. -/
def loopRegs : List (Fin 16) := [aa, bb, ci, addr, tmp, v, rowd]

/-- The registers other than those of `loopRegs` are those of `x₀`. -/
def Frozen (x₀ y : Data 16) : Prop := ∀ q : Fin 16, q ∉ loopRegs → y.regs q = x₀.regs q

/-- Entry `(a, b)` of the new table at `f` holds the source pointer of `(b, P a)`. -/
def Done (n l src f : ℕ) (P : Fin n → Fin l) (M₀ mem : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ ha : a < n, mem (f + 2 + (a * n + b)) = M₀ (src + 2 + (b * l + (P ⟨a, ha⟩ : ℕ)))

/-- The invariant of the loop over the columns `b` of row `a`. -/
def CellInv (n l src f a : ℕ) (P : Fin n → Fin l) (M₀ : ℕ → ℕ) (x₀ : Data 16) (b : ℕ)
    (y : Data 16) : Prop :=
  (∀ q : Fin 16, q ∉ loopRegs → y.regs q = x₀.regs q) ∧ y.regs aa = a ∧
    (∀ ha : a < n, y.regs ci = P ⟨a, ha⟩) ∧ y.regs rowd = f + 2 + a * n ∧
    (∀ c < f, y.mem c = M₀ c) ∧ y.mem f = n ∧ y.mem (f + 1) = n ∧
    (∀ a' < a, ∀ b' < n, Done n l src f P M₀ y.mem a' b') ∧
    ∀ b' < b, Done n l src f P M₀ y.mem a b'

/-- The invariant of the loop over the rows. -/
def RowsInv (n l src f : ℕ) (P : Fin n → Fin l) (M₀ : ℕ → ℕ) (x₀ : Data 16) (a : ℕ)
    (y : Data 16) : Prop :=
  Frozen x₀ y ∧ (∀ c < f, y.mem c = M₀ c) ∧ y.mem f = n ∧ y.mem (f + 1) = n ∧
    ∀ a' < a, ∀ b' < n, Done n l src f P M₀ y.mem a' b'

private theorem cell_step {w : ℕ} {n l src f a : ℕ} {P : Fin n → Fin l} {M₀ : ℕ → ℕ}
    {x₀ : Data 16} (ha : a < n) (hx₀sb : x₀.regs sb = src + 2) (hx₀st : x₀.regs stride = l)
    (hx₀one : x₀.regs one = 1) (hsrc : src + 2 + n * l ≤ f)
    (hfit : Fits w (f + 2 + n * n)) (y : Data 16) (hy : CellInv n l src f a P M₀ x₀ (y.regs bb) y)
    (hb : y.regs bb < n) :
    ∃ z, ExecWithin w cellBody y z 7 ∧ CellInv n l src f a P M₀ x₀ (y.regs bb + 1) z ∧
      z.regs bb = y.regs bb + 1 := by
  obtain ⟨hfz, hya, hyci, hyrow, hyM, hyf, hyf1, hdone, hcur⟩ := hy
  obtain ⟨bv, hbv⟩ : ∃ v, y.regs bb = v := ⟨_, rfl⟩
  rw [hbv] at hb hcur ⊢
  have hysb : y.regs sb = src + 2 := (hfz sb (by decide)).trans hx₀sb
  have hyst : y.regs stride = l := (hfz stride (by decide)).trans hx₀st
  have hyone : y.regs one = 1 := (hfz one (by decide)).trans hx₀one
  have hci := hyci ha
  have hPa := (P ⟨a, ha⟩).2
  have hidx : bv * l + (P ⟨a, ha⟩ : ℕ) < n * l := rowMajor_lt hb hPa
  have hidx' : a * n + bv < n * n := rowMajor_lt ha hb
  have h1 : Fits w (bv * l) := hfit.of_le (by nlinarith)
  have h2 : Fits w (bv * l + (P ⟨a, ha⟩ : ℕ)) := hfit.of_le (by omega)
  have h3 : Fits w (src + 2 + (bv * l + (P ⟨a, ha⟩ : ℕ))) := hfit.of_le (by omega)
  have h4 : Fits w (f + 2 + a * n + bv) := hfit.of_le (by omega)
  have h5 : Fits w (bv + 1) := hfit.of_le (by omega)
  have hrd : y.mem (src + 2 + (bv * l + (P ⟨a, ha⟩ : ℕ))) =
      M₀ (src + 2 + (bv * l + (P ⟨a, ha⟩ : ℕ))) := hyM _ (by omega)
  unfold cellBody
  wram_exec [hbv, hyst, hci, hysb, hrd, hyrow, hyone]
  refine ⟨⟨fun q hq => ?_, ?_, fun _ => ?_, ?_, fun c hc => ?_, ?_, ?_, fun a' ha' b' hb' => ?_,
    fun b' hb' => ?_⟩, by wram_simp⟩
  · have hq' := hq
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hq'
    wram_simp
    exact hfz q hq
  · wram_simp [hya]
  · wram_simp [hci]
  · wram_simp [hyrow]
  · wram_simp
    exact hyM c hc
  · wram_simp
    exact hyf
  · wram_simp
    exact hyf1
  · have hne : f + 2 + (a' * n + b') ≠ f + 2 + a * n + bv := by
      have := rowMajor_ne (l := n) hb' hb (Or.inl (show a' ≠ a by omega))
      omega
    wram_simp
    intro ha'n
    rw [Function.update_of_ne hne]
    exact hdone a' ha' b' hb' ha'n
  · wram_simp
    intro ha''
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hlt | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hcur b' hlt ha''
    · rw [show f + 2 + (a * n + b') = f + 2 + a * n + b' by omega, Function.update_self]

private theorem row_step {w : ℕ} {n l src f cP : ℕ} {P : Fin n → Fin l} {M₀ : ℕ → ℕ}
    {x₀ : Data 16} (hx₀sb : x₀.regs sb = src + 2) (hx₀st : x₀.regs stride = l)
    (hx₀nn : x₀.regs nn = n) (hx₀one : x₀.regs one = 1) (hx₀cols : x₀.regs cols = cP)
    (hx₀base : x₀.regs base = f + 2)
    (hcolsW : WordsAt M₀ cP (List.ofFn fun a => (P a : ℕ)) f)
    (hsrc : src + 2 + n * l ≤ f) (hfit : Fits w (f + 2 + n * n)) (y : Data 16)
    (hy : RowsInv n l src f P M₀ x₀ (y.regs aa) y) (ha : y.regs aa < n) :
    ∃ z, ExecWithin w rowBody y z (n * 9 + 8) ∧ RowsInv n l src f P M₀ x₀ (y.regs aa + 1) z ∧
      z.regs aa = y.regs aa + 1 := by
  obtain ⟨hfz, hyM, hyf, hyf1, hdone⟩ := hy
  obtain ⟨av, hav⟩ : ∃ v, y.regs aa = v := ⟨_, rfl⟩
  rw [hav] at ha hdone ⊢
  have hycols : y.regs cols = cP := (hfz cols (by decide)).trans hx₀cols
  have hynn : y.regs nn = n := (hfz nn (by decide)).trans hx₀nn
  have hybase : y.regs base = f + 2 := (hfz base (by decide)).trans hx₀base
  have hlen : (List.ofFn fun a => (P a : ℕ)).length = n := List.length_ofFn
  have hcP : cP + n ≤ f := by have := hcolsW.1; rw [hlen] at this; exact this
  have hrdc : y.mem (cP + av) = P ⟨av, ha⟩ := by
    rw [hyM _ (by omega), hcolsW.2 av (by rw [hlen]; exact ha)]
    simp [List.getD_eq_getElem?_getD, ha]
  have h1 : Fits w (cP + av) := hfit.of_le (by omega)
  have h2 : Fits w (av * n) := hfit.of_le (by nlinarith)
  have h3 : Fits w (f + 2 + av * n) := hfit.of_le (by nlinarith)
  have h4 : Fits w (av + 1) := hfit.of_le (by omega)
  unfold rowBody
  wram_exec [hycols, hav, hrdc, hynn, hybase]
  refine WP.name fun y₁ hy₁ => ?_
  have hI : CellInv n l src f av P M₀ x₀ (y₁.regs bb) y₁ := by
    have hbb : y₁.regs bb = 0 := by subst hy₁; wram_simp
    rw [hbb]
    refine ⟨fun q hq => ?_, by subst hy₁; wram_simp [hav], fun _ => by subst hy₁; wram_simp,
      by subst hy₁; wram_simp, fun c hc => by subst hy₁; wram_simp [hyM c hc],
      by subst hy₁; wram_simp [hyf], by subst hy₁; wram_simp [hyf1],
      fun a' ha' b' hb' => by subst hy₁; exact hdone a' ha' b' hb', fun b' hb' => absurd hb' (by omega)⟩
    have hq' := hq
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hq'
    subst hy₁; wram_simp
    exact hfz q hq
  have hbb₀ : y₁.regs bb = 0 := by subst hy₁; wram_simp
  obtain ⟨z, hz, hzI, -⟩ := ExecWithin.loop_count (index := bb) (limit := nn) (N := n) (T := 7)
    (body := cellBody) (fun b y => CellInv n l src f av P M₀ x₀ b y)
    (fun y hy => (hy.1 nn (by decide)).trans hx₀nn)
    (fun y hy hb => cell_step ha hx₀sb hx₀st hx₀one hsrc hfit y hy hb) (by omega) hI
  rw [hbb₀, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  obtain ⟨hzf, hza, -, -, hzM, hzf0, hzf1, hzd, hzc⟩ := hzI
  have hzone : z.regs one = 1 := (hzf one (by decide)).trans hx₀one
  wram_exec [hza, hzone]
  refine ⟨⟨fun q hq => ?_, fun c hc => by wram_simp [hzM c hc], by wram_simp [hzf0],
    by wram_simp [hzf1], fun a' ha' b' hb' => ?_⟩, by wram_simp⟩
  · have hq' := hq
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hq'
    wram_simp
    exact hzf q hq
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha' with hlt | rfl
    · exact hzd a' hlt b' hb'
    · exact hzc b' hb'

/-- **Gathering a transposed column selection.** For an integer matrix `M : Matrix (Fin n) (Fin l) ℤ`
at `src` (`IntMatTableAt`), with `src + 2` in `sb`, `l` in `stride`, `n` in `nn` and a word array of
column indices `P a` at the address in `cols`, all below the frontier `f`, the program writes the
table of `(M.submatrix id P)ᵀ` at `f` (entry `(a, b)` is the pointer of `M b (P a)`), leaves `f` in
`res` and advances the frontier to `f + 2 + n²`, within `time n` instructions. Memory below `f` and
the registers `sb`, `stride`, `cols`, `nn` are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {n l src f : ℕ} {M : Matrix (Fin n) (Fin l) ℤ}
    {P : Fin n → Fin l} (hsb : x.regs sb = src + 2) (hst : x.regs stride = l)
    (hnn : x.regs nn = n) (hf : x.regs frontier = f) (hM : IntMatTableAt w x.mem src M f)
    (hcols : WordsAt x.mem (x.regs cols) (List.ofFn fun a => (P a : ℕ)) f)
    (hfit : Fits w (f + 2 + n * n)) :
    ∃ y, ExecWithin w program x y (time n) ∧ y.regs res = f ∧
      IntMatTableAt w y.mem f (M.submatrix id P)ᵀ (y.regs frontier) ∧
      y.regs frontier = f + 2 + n * n ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs sb = x.regs sb ∧ y.regs stride = x.regs stride ∧ y.regs cols = x.regs cols ∧
      y.regs nn = x.regs nn := by
  obtain ⟨hsz, hr, hc, hent⟩ := intMatTableAt_iff.1 hM
  obtain ⟨cP, hcP⟩ : ∃ p, x.regs cols = p := ⟨_, rfl⟩
  rw [hcP] at hcols
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (n * n) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hnn]
  refine WP.name fun x₀ hx₀ => ?_
  have e : x₀.regs sb = src + 2 ∧ x₀.regs stride = l ∧ x₀.regs nn = n ∧ x₀.regs one = 1 ∧
      x₀.regs cols = cP ∧ x₀.regs base = f + 2 ∧ x₀.regs aa = 0 ∧ x₀.regs res = f ∧
      x₀.regs frontier = f + 2 + n * n := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hsb, hst, hnn, hcP]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉⟩ := e
  have hx₀M : ∀ c < f, x₀.mem c = x.mem c := fun c hc => by
    subst hx₀; wram_simp
  have hI : RowsInv n l src f P x.mem x₀ (x₀.regs aa) x₀ := by
    rw [e₇]
    refine ⟨fun _ _ => rfl, hx₀M, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      fun a' ha' => absurd ha' (by omega)⟩
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := aa) (limit := nn) (N := n)
    (T := n * 9 + 8) (body := rowBody) (fun a y => RowsInv n l src f P x.mem x₀ a y)
    (fun y hy => (hy.1 nn (by decide)).trans e₃)
    (fun y hy ha => row_step e₁ e₂ e₃ e₄ e₅ e₆ hcols hsz hfit y hy ha) (by omega) hI
  rw [e₇, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hfz, hyM, hyf, hyf1, hdone⟩ := hyI
  have k : y.regs res = f ∧ y.regs frontier = f + 2 + n * n ∧ y.regs sb = x.regs sb ∧
      y.regs stride = x.regs stride ∧ y.regs cols = x.regs cols ∧ y.regs nn = x.regs nn := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hfz _ (by decide)]
    · exact e₈
    · exact e₉
    · rw [e₁, hsb]
    · rw [e₂, hst]
    · rw [e₅, hcP]
    · rw [e₃, hnn]
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := k
  have ht : n * (n * 9 + 8 + 2) = n * (n * 9 + 10) := rfl
  refine ⟨by unfold time; omega, k₁, ?_, k₂, hyM, k₃, k₄, k₅, k₆⟩
  rw [k₂]
  refine intMatTableAt_iff.2 ⟨le_rfl, hyf, hyf1, fun a b => ?_⟩
  rw [hdone a a.2 b b.2 a.2]
  have h := hent b (P a)
  exact (h.mono_mem hyM).mono (by omega)

/-- `HNFGather.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r)
    {n l src f : ℕ} {M : Matrix (Fin n) (Fin l) ℤ} {P : Fin n → Fin l}
    (hsb : x.regs (g sb) = src + 2) (hst : x.regs (g stride) = l) (hnn : x.regs (g nn) = n)
    (hf : x.regs (g frontier) = f) (hM : IntMatTableAt w x.mem src M f)
    (hcols : WordsAt x.mem (x.regs (g cols)) (List.ofFn fun a => (P a : ℕ)) f)
    (hfit : Fits w (f + 2 + n * n)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n) ∧ y.regs (g res) = f ∧
      IntMatTableAt w y.mem f (M.submatrix id P)ᵀ (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + 2 + n * n ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g sb) = x.regs (g sb) ∧ y.regs (g stride) = x.regs (g stride) ∧
      y.regs (g cols) = x.regs (g cols) ∧ y.regs (g nn) = x.regs (g nn) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hsb hst hnn hf hM hcols hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end HNFGather

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix

namespace HNFFront

/-- The table of `BareissElimColsW` (bank register `BareissElimColsW.ptab`). -/
abbrev bPtab : Fin 136 := 95
/-- The column limit of `BareissElimColsW` (bank register `BareissElimColsW.lim`). -/
abbrev bLim : Fin 136 := 96
/-- The radix of `BareissElimColsW` (bank register `BareissElimColsW.beta`). -/
abbrev bBeta : Fin 136 := 97
/-- The half width of `BareissElimColsW` (bank register `BareissElimColsW.half`). -/
abbrev bHalf : Fin 136 := 98
/-- The frontier of `BareissElimColsW` (bank register `BareissElimColsW.frontier`). -/
abbrev bFrontier : Fin 136 := 99
/-- The result of `BareissElimColsW` (bank register `BareissElimColsW.res`). -/
abbrev bRes : Fin 136 := 100
/-- The source base of `HNFGather` (bank register `HNFGather.sb`). -/
abbrev gSb : Fin 136 := 0
/-- The stride of `HNFGather` (bank register `HNFGather.stride`). -/
abbrev gStride : Fin 136 := 1
/-- The column array of `HNFGather` (bank register `HNFGather.cols`). -/
abbrev gCols : Fin 136 := 2
/-- The dimension of `HNFGather` (bank register `HNFGather.nn`). -/
abbrev gNn : Fin 136 := 3
/-- The frontier of `HNFGather` (bank register `HNFGather.frontier`). -/
abbrev gFrontier : Fin 136 := 4
/-- The result of `HNFGather` (bank register `HNFGather.res`). -/
abbrev gRes : Fin 136 := 5
/-- Input: the address of the table of `B` (preserved). -/
abbrev pa : Fin 136 := 111
/-- The radix (preserved). -/
abbrev beta : Fin 136 := 112
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 136 := 113
/-- The frontier. -/
abbrev frontier : Fin 136 := 114
/-- Output: the address of the final state of the elimination. -/
abbrev sq : Fin 136 := 115
/-- Output: `1` if every row of the echelon form has a leading entry, else `0`. -/
abbrev flag : Fin 136 := 116
/-- Output: the address of the table of `B_Pᵀ` (if `flag = 1`). -/
abbrev pbt : Fin 136 := 117
/-- The address of the word array of pivot columns. -/
abbrev ppiv : Fin 136 := 118
/-- Constant one. -/
abbrev one : Fin 136 := 119
/-- Constant two. -/
abbrev two : Fin 136 := 120
/-- Constant zero. -/
abbrev zero : Fin 136 := 121
/-- The number of rows `k`. -/
abbrev kr : Fin 136 := 122
/-- The number of columns `N`. -/
abbrev nc : Fin 136 := 123
/-- The address of the table of the final state. -/
abbrev tab : Fin 136 := 124
/-- The number of pivots of the final state. -/
abbrev kk : Fin 136 := 125
/-- The address of the word array of pivot rows. -/
abbrev prow : Fin 136 := 126
/-- The address of the first pointer cell of the table of the final state. -/
abbrev tbase : Fin 136 := 127
/-- The row counter `i`. -/
abbrev ii : Fin 136 := 128
/-- The column counter `j` of the scan. -/
abbrev jj : Fin 136 := 129
/-- The column found by the scan, or `N`. -/
abbrev fnd : Fin 136 := 130
/-- The address of the first pointer cell of the scanned row. -/
abbrev rowb : Fin 136 := 131
/-- Address scratch. -/
abbrev addr : Fin 136 := 132
/-- Scratch. -/
abbrev tmp : Fin 136 := 133
/-- The pointer to an entry, then its digit count. -/
abbrev e : Fin 136 := 134
/-- The pivot row scanned. -/
abbrev r : Fin 136 := 135

/-- One column of the scan of a row: an entry with a nonzero digit count ends the scan. -/
def scanBody : Code .standard 136 := ram[
  addr ← rowb + jj; e ← *addr; e ← e + one; e ← *e;
  if e = zero then [ jj ← jj + one ] else [ fnd ← jj; jj ← nc ] ]

/-- The loop of the scan. -/
def scanLoop : Code .standard 136 := .loop (.lt jj nc) scanBody

/-- Row `i` of the echelon form: for `i < rank`, the first nonzero entry of the pivot row `i` of the
final state is the leading entry, stored in the pivot array; a zero row clears `flag`. -/
def scanRow : Code .standard 136 := ram[
  if ii < kk then [
    addr ← prow + ii; r ← *addr; tmp ← r * nc; rowb ← tbase + tmp;
    jj ← #0; fnd ← nc; ⟪scanLoop⟫;
    if fnd < nc then [ addr ← ppiv + ii; *addr ← fnd ] else [ flag ← zero ] ]
  else [ flag ← zero ];
  ii ← ii + one ]

/-- The loop over the rows. -/
def rowsLoop : Code .standard 136 := .loop (.lt ii kr) scanRow

/-- The elimination, the leading entries and the table of `B_Pᵀ`. -/
def program : Code .standard 136 := ram[
  one ← #1; two ← #2; zero ← #0;
  kr ← *pa; addr ← pa + one; nc ← *addr;
  bPtab ← pa; bLim ← nc; bBeta ← beta; bHalf ← half; bFrontier ← frontier;
  ⟪BareissElimColsW.program.rename (natBank (by norm_num))⟫;
  sq ← bRes; frontier ← bFrontier;
  tab ← *sq; addr ← sq + two; kk ← *addr; addr ← addr + one; prow ← *addr; tbase ← tab + two;
  ppiv ← frontier; frontier ← frontier + kr;
  flag ← one; ii ← #0; ⟪rowsLoop⟫;
  if flag = one then [
    gSb ← pa + two; gStride ← nc; gCols ← ppiv; gNn ← kr; gFrontier ← frontier;
    ⟪HNFGather.program.rename (natBank (by norm_num))⟫;
    pbt ← gRes; frontier ← gFrontier ] else [ pbt ← zero ] ]

/-- The instruction bound of the scan of a row with `N` columns. -/
def scanTime (N : ℕ) : ℕ := 12 * N + 20

/-- The instruction bound, for a `k × N` matrix and the bit-length parameter `K` of the
elimination. -/
def time (k N K : ℕ) : ℕ :=
  BareissElimColsW.time k N N K + k * (scanTime N + 2) + HNFGather.time k + 50

/-- The cells allocated at the frontier. -/
def alloc (k N K : ℕ) : ℕ := BareissElimColsW.alloc k N N K + k + 2 + k * k

/-! #### The scan of a row -/

/-- The registers written by the scan. -/
def scanRegs : List (Fin 136) := [jj, fnd, addr, e]

/-- The invariant of the scan of a row, for the entries `E` of the row, from the data `x₀` at the
start of the scan. -/
def ScanInv (E : ℕ → ℤ) (N : ℕ) (x₀ y : Data 136) : Prop :=
  y.mem = x₀.mem ∧ (∀ q ∉ scanRegs, y.regs q = x₀.regs q) ∧ y.regs jj ≤ N ∧
    ((y.regs fnd = N ∧ ∀ j' < y.regs jj, E j' = 0) ∨
      (y.regs fnd < N ∧ y.regs jj = N ∧ E (y.regs fnd) ≠ 0 ∧ ∀ j' < y.regs fnd, E j' = 0))

private theorem scan_step {w : ℕ} (hw : 2 ≤ w) {E : ℕ → ℤ} {N rb F : ℕ} {x₀ : Data 136}
    (hrb : x₀.regs rowb = rb) (hnc : x₀.regs nc = N) (hone : x₀.regs one = 1)
    (hzero : x₀.regs zero = 0)
    (hcells : ∀ j < N, IntAt w x₀.mem (x₀.mem (rb + j)) (E j) F) (hrbF : rb + N ≤ F)
    (hfit : Fits w F) (y : Data 136) (hy : ScanInv E N x₀ y) (hc : (Cond.lt jj nc).Holds y) :
    ∃ z, ExecWithin w scanBody y z 10 ∧ ScanInv E N x₀ z ∧ N - z.regs jj < N - y.regs jj := by
  obtain ⟨hym, hfz, hyj, hcase⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  have hync : y.regs nc = N := (hfz nc (by decide)).trans hnc
  have hyrb : y.regs rowb = rb := (hfz rowb (by decide)).trans hrb
  have hyone : y.regs one = 1 := (hfz one (by decide)).trans hone
  have hyzero : y.regs zero = 0 := (hfz zero (by decide)).trans hzero
  rw [Cond.holds_lt, hjv, hync] at hc
  rw [hjv] at hyj hcase
  have hpm : y.regs fnd = N ∧ ∀ j' < jv, E j' = 0 := by
    rcases hcase with h | h
    · exact h
    · omega
  have hint := hcells jv hc
  obtain ⟨P, hP⟩ : ∃ P, x₀.mem (rb + jv) = P := ⟨_, rfl⟩
  rw [hP] at hint
  have hP' : y.mem (rb + jv) = P := by rw [hym, hP]
  have hlen : y.mem (P + 1) = digitLen w (E jv).natAbs := by rw [hym]; exact hint.2.1.1
  have hPF : P + 1 < F := by have := hint.2.2; unfold blockEnd at this; omega
  have h₁ : Fits w (rb + jv) := hfit.of_le (by omega)
  have h₂ : Fits w (P + 1) := hfit.of_le (by omega)
  have h₃ : Fits w (jv + 1) := hfit.of_le (by omega)
  have hfz' : ∀ q, q ∉ scanRegs → ∀ z : Data 136, (∀ q', q' ∉ scanRegs → z.regs q' = y.regs q') →
      z.regs q = x₀.regs q := fun q hq z hz => (hz q hq).trans (hfz q hq)
  unfold scanBody
  by_cases hz : E jv = 0
  · have hlen0 : y.mem (P + 1) = 0 := by rw [hlen, hz, Int.natAbs_zero, digitLen_zero]
    wram_exec [hjv, hyrb, hP', hlen0, hyone, hyzero]
    refine ⟨⟨by wram_simp [hym], fun q hq => ?_, by wram_simp; omega, Or.inl ⟨?_, fun j' hj' => ?_⟩⟩,
      by wram_simp; omega⟩
    · have hq' := hq
      simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
      obtain ⟨b₁, b₂, b₃, b₄⟩ := hq'
      wram_simp
      exact hfz q hq
    · wram_simp [hpm.1]
    · rw [Data.set_regs, Function.update_self] at hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | rfl
      · exact hpm.2 j' h
      · exact hz
  · have hpos : 0 < digitLen w (E jv).natAbs := digitLen_pos hw (Int.natAbs_pos.mpr hz)
    obtain ⟨L, hL⟩ : ∃ L, digitLen w (E jv).natAbs = L := ⟨_, rfl⟩
    rw [hL] at hlen hpos
    wram_exec [hjv, hyrb, hP', hlen, hyone, hyzero, hync]
    refine ⟨⟨by wram_simp [hym], fun q hq => ?_, by wram_simp [hync]; omega, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩,
      by wram_simp [hync]; omega⟩
    · have hq' := hq
      simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
      obtain ⟨b₁, b₂, b₃, b₄⟩ := hq'
      wram_simp
      exact hfz q hq
    · wram_simp; omega
    · wram_simp [hync]
    · wram_simp; exact hz
    · wram_simp; exact hpm.2

/-- **The scan of a row.** For the entries `E j` (`j < N`) of a row whose pointers start at `rb`,
the loop leaves in `fnd` the first `j` with `E j ≠ 0`, or `N`, without writing memory. -/
theorem scan_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 136) {E : ℕ → ℤ} {N rb F : ℕ}
    (hrb : x.regs rowb = rb) (hnc : x.regs nc = N) (hone : x.regs one = 1)
    (hzero : x.regs zero = 0) (hjj : x.regs jj = 0) (hfnd : x.regs fnd = N)
    (hcells : ∀ j < N, IntAt w x.mem (x.mem (rb + j)) (E j) F) (hrbF : rb + N ≤ F)
    (hfit : Fits w F) :
    ∃ y, ExecWithin w scanLoop x y (N * 12 + 2) ∧ y.mem = x.mem ∧
      (∀ q ∉ scanRegs, y.regs q = x.regs q) ∧
      ((y.regs fnd = N ∧ ∀ j' < N, E j' = 0) ∨
        (y.regs fnd < N ∧ E (y.regs fnd) ≠ 0 ∧ ∀ j' < y.regs fnd, E j' = 0)) := by
  have hI : ScanInv E N x x :=
    ⟨rfl, fun _ _ => rfl, by omega, Or.inl ⟨hfnd, fun j' hj' => absurd hj' (by omega)⟩⟩
  obtain ⟨y, hy, hyI, hyc⟩ := ExecWithin.loop_invariant (cond := .lt jj nc) (body := scanBody)
    (ScanInv E N x) (fun y => N - y.regs jj)
    (fun y hy hcond => scan_step hw hrb hnc hone hzero hcells hrbF hfit y hy hcond) hI
  obtain ⟨hym, hfz, hyj, hcase⟩ := hyI
  have hync : y.regs nc = N := (hfz nc (by decide)).trans hnc
  rw [Cond.holds_lt, hync] at hyc
  refine ⟨y, hy.mono (by rw [hjj]; omega), hym, hfz, ?_⟩
  rcases hcase with ⟨h₁, h₂⟩ | ⟨h₁, -, h₃, h₄⟩
  · exact Or.inl ⟨h₁, fun j' hj' => h₂ j' (by omega)⟩
  · exact Or.inr ⟨h₁, h₃, h₄⟩

/-! #### The leading entries of all rows -/

/-- The final state of the elimination, as `BareissElimColsW` computes it. -/
theorem hnfState_eq {k N : ℕ} (B : Matrix (Fin k) (Fin N) ℤ) :
    hnfState B = bareissElimCols (hnfIntTable B) N := rfl

/-- The registers written by the loop over the rows. -/
def rowRegs : List (Fin 136) := [ii, jj, fnd, addr, e, r, tmp, rowb, flag]

/-- Every row before `i` has a leading entry. -/
def AllLead {k N : ℕ} (B : Matrix (Fin k) (Fin N) ℤ) (i : ℕ) : Prop :=
  ∀ i' : Fin k, (i' : ℕ) < i → (hnfLead (hnfRref B i')).isSome

/-- The invariant of the loop over the rows: below the pivot array at `pP` memory is that of the
start, `flag` records whether the rows before `i` have leading entries, and those are stored. -/
def RowsInv {k N : ℕ} (B : Matrix (Fin k) (Fin N) ℤ) (pP : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 136)
    (i : ℕ) (y : Data 136) : Prop :=
  (∀ q ∉ rowRegs, y.regs q = x₀.regs q) ∧ (∀ a < pP, y.mem a = M₀ a) ∧
    (∀ a, pP + k ≤ a → y.mem a = M₀ a) ∧
    ((y.regs flag = 1 ∧ AllLead B i) ∨ (y.regs flag = 0 ∧ ¬AllLead B i)) ∧
    ∀ i' : Fin k, (i' : ℕ) < i → ∀ h : (hnfLead (hnfRref B i')).isSome,
      y.mem (pP + i') = ((hnfLead (hnfRref B i')).get h : ℕ)

private theorem allLead_succ_of {k N : ℕ} {B : Matrix (Fin k) (Fin N) ℤ} {i : ℕ} (hi : i < k)
    (h : (hnfLead (hnfRref B ⟨i, hi⟩)).isSome) : AllLead B (i + 1) ↔ AllLead B i := by
  constructor
  · exact fun h' i' hi' => h' i' (by omega)
  · intro h' i' hi'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
    · exact h' i' hlt
    · have : i' = ⟨i, hi⟩ := Fin.ext heq
      rw [this]; exact h

private theorem not_allLead_succ_of {k N : ℕ} {B : Matrix (Fin k) (Fin N) ℤ} {i : ℕ} (hi : i < k)
    (h : hnfLead (hnfRref B ⟨i, hi⟩) = none) : ¬AllLead B (i + 1) := by
  intro h'
  have := h' ⟨i, hi⟩ (by simp)
  rw [h] at this
  exact Bool.false_ne_true this

private theorem row_step {w : ℕ} (hw : 2 ≤ w) {k N : ℕ} {B : Matrix (Fin k) (Fin N) ℤ}
    {st : BareissState} (hinv : BareissInv (hnfIntTable B) N st)
    (hz₁ : ∀ (i : Fin k) (hi : (i : ℕ) < st.pivotRows.length) (j : Fin N),
      hnfRref B i j = 0 ↔ st.table.entry (st.pivotRows[(i : ℕ)]) j = 0)
    (hz₂ : ∀ i : Fin k, st.pivotRows.length ≤ i → ∀ j, hnfRref B i j = 0)
    {pP tA pR : ℕ} {M₀ : ℕ → ℕ} {x₀ : Data 136}
    (hx₀kk : x₀.regs kk = st.pivotRows.length) (hx₀prow : x₀.regs prow = pR)
    (hx₀nc : x₀.regs nc = N) (hx₀tb : x₀.regs tbase = tA + 2) (hx₀pp : x₀.regs ppiv = pP)
    (hx₀one : x₀.regs one = 1) (hx₀zero : x₀.regs zero = 0)
    (hT : IntTableAt w M₀ tA st.table pP) (hR : WordsAt M₀ pR st.pivotRows pP)
    (hfit : Fits w (pP + k)) (y : Data 136) (hy : RowsInv B pP M₀ x₀ (y.regs ii) y)
    (hi : y.regs ii < k) :
    ∃ z, ExecWithin w scanRow y z (scanTime N) ∧ RowsInv B pP M₀ x₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨hfz, hyM, hyM', hyfl, hdone⟩ := hy
  obtain ⟨iv, hiv⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hiv] at hi hyfl hdone ⊢
  obtain ⟨hdr, hdc⟩ := hinv.dims
  have hykk : y.regs kk = st.pivotRows.length := (hfz kk (by decide)).trans hx₀kk
  have hyprow : y.regs prow = pR := (hfz prow (by decide)).trans hx₀prow
  have hync : y.regs nc = N := (hfz nc (by decide)).trans hx₀nc
  have hytb : y.regs tbase = tA + 2 := (hfz tbase (by decide)).trans hx₀tb
  have hypp : y.regs ppiv = pP := (hfz ppiv (by decide)).trans hx₀pp
  have hyone : y.regs one = 1 := (hfz one (by decide)).trans hx₀one
  have hyzero : y.regs zero = 0 := (hfz zero (by decide)).trans hx₀zero
  have hlenk : st.pivotRows.length ≤ k :=
    (bareissInv_pivotRows_length_le hinv).trans (Nat.min_le_left _ _)
  obtain ⟨hTWF, hTsz, -, -, hTcell⟩ := hT
  rw [hdr, hdc] at hTsz
  have hTsz' : tA + 2 + k * N ≤ pP := hTsz
  have hRsz : pR + st.pivotRows.length ≤ pP := hR.1
  have h₁ : Fits w (iv + 1) := hfit.of_le (by omega)
  unfold scanRow scanTime
  by_cases hik : iv < st.pivotRows.length
  · -- a pivot row: scan it
    obtain ⟨rv, hrvdef⟩ : ∃ v, st.pivotRows[iv] = v := ⟨_, rfl⟩
    have hrv : y.mem (pR + iv) = rv := by
      rw [hyM _ (by omega), hR.2 iv hik, List.getD_eq_getElem _ _ hik, hrvdef]
    have hrlt : rv < k := hrvdef ▸ hinv.row_lt _ (List.getElem_mem hik)
    have hrow : rv * N + N ≤ k * N := by
      have := Nat.mul_le_mul_right N (show rv + 1 ≤ k by omega)
      rw [Nat.succ_mul] at this; exact this
    have h₂ : Fits w (pR + iv) := hfit.of_le (by omega)
    have h₃ : Fits w (rv * N) := hfit.of_le (by omega)
    have h₄ : Fits w (tA + 2 + rv * N) := hfit.of_le (by omega)
    wram_exec [hiv, hykk, hyprow, hrv, hync, hytb]
    refine WP.name fun y₁ hy₁ => ?_
    have e₁ : y₁.regs rowb = tA + 2 + rv * N ∧ y₁.regs nc = N ∧ y₁.regs one = 1 ∧
        y₁.regs zero = 0 ∧ y₁.regs jj = 0 ∧ y₁.regs fnd = N ∧ y₁.mem = y.mem := by
      subst hy₁
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> wram_simp [hync, hyone, hyzero, hytb]
    obtain ⟨e₁₁, e₁₂, e₁₃, e₁₄, e₁₅, e₁₆, e₁₇⟩ := e₁
    have hcells : ∀ j < N, IntAt w y₁.mem (y₁.mem (tA + 2 + rv * N + j))
        (st.table.entry rv j) pP := by
      intro j hj
      rw [e₁₇, hyM _ (by omega), show tA + 2 + rv * N + j = tA + 2 + (rv * N + j) by omega]
      have := hTcell rv (by rw [hdr]; exact hrlt) j (by rw [hdc]; exact hj)
      rw [hdc] at this
      exact this.mono_mem hyM
    wram_call (scan_exec hw y₁ e₁₁ e₁₂ e₁₃ e₁₄ e₁₅ e₁₆ hcells (by omega)
      (hfit.of_le (by omega))) with y₂ ⟨hm₂, hr₂, hcase⟩
    have g : ∀ q ∉ scanRegs, y₂.regs q = y₁.regs q := hr₂
    have hy₂nc : y₂.regs nc = N := (g nc (by decide)).trans e₁₂
    have hy₂pp : y₂.regs ppiv = pP := by rw [g ppiv (by decide)]; subst hy₁; wram_simp [hypp]
    have hy₂ii : y₂.regs ii = iv := by rw [g ii (by decide)]; subst hy₁; wram_simp [hiv]
    have hy₂one : y₂.regs one = 1 := (g one (by decide)).trans e₁₃
    have hy₂zero : y₂.regs zero = 0 := (g zero (by decide)).trans e₁₄
    have hy₂fl : y₂.regs flag = y.regs flag := by rw [g flag (by decide)]; subst hy₁; wram_simp
    have hy₂m : y₂.mem = y.mem := hm₂.trans e₁₇
    have hfr : ∀ q ∉ rowRegs, y₂.regs q = y.regs q := by
      intro q hq
      have hq' := hq
      simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hq'
      have hqs : q ∉ scanRegs := by
        simp only [scanRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨b₂, b₃, b₄, b₅⟩
      rw [g q hqs]; subst hy₁; wram_simp
    have hrow' : ∀ j : Fin N, hnfRref B ⟨iv, hi⟩ j = 0 ↔ st.table.entry rv j = 0 := by
      intro j
      have := hz₁ ⟨iv, hi⟩ hik j
      simp only [hrvdef] at this
      exact this
    rcases hcase with ⟨hfN, hall⟩ | ⟨hflt, hne, hlt⟩
    · -- no leading entry
      have hnone : hnfLead (hnfRref B ⟨iv, hi⟩) = none :=
        hnfLead_eq_none_of fun j => (hrow' j).2 (hall j j.2)
      wram_exec [hfN, hy₂nc, hy₂zero, hy₂ii, hy₂one]
      refine ⟨⟨fun q hq => ?_, fun a ha => ?_, fun a ha => ?_, ?_, fun i' hi' h => ?_⟩, by wram_simp⟩
      · have hq' := hq
        simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
        obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hq'
        wram_simp
        rw [hfr q hq]; exact hfz q hq
      · wram_simp [hy₂m]; exact hyM a ha
      · wram_simp [hy₂m]; exact hyM' a ha
      · right
        exact ⟨by wram_simp [hy₂zero], not_allLead_succ_of hi hnone⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt' | heq
        · wram_simp [hy₂m]; exact hdone i' hlt' h
        · exfalso
          have : i' = ⟨iv, hi⟩ := Fin.ext heq
          subst this
          rw [hnone] at h
          exact Bool.false_ne_true h
    · -- the leading entry
      have hsome : hnfLead (hnfRref B ⟨iv, hi⟩) = some ⟨y₂.regs fnd, hflt⟩ :=
        hnfLead_eq_some_of (fun h0 => hne ((hrow' _).1 h0))
          fun j hj => (hrow' j).2 (hlt j (Fin.lt_def.1 hj))
      have hsome' : (hnfLead (hnfRref B ⟨iv, hi⟩)).isSome := by rw [hsome]; rfl
      obtain ⟨fv, hfv⟩ : ∃ v, y₂.regs fnd = v := ⟨_, rfl⟩
      have h₅ : Fits w (pP + iv) := hfit.of_le (by omega)
      wram_exec [hfv, hy₂nc, hy₂pp, hy₂ii, hy₂one]
      refine ⟨⟨fun q hq => ?_, fun a ha => ?_, fun a ha => ?_, ?_, fun i' hi' h => ?_⟩, by wram_simp⟩
      · have hq' := hq
        simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
        obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hq'
        wram_simp
        rw [hfr q hq]; exact hfz q hq
      · wram_simp [hy₂m]; exact hyM a ha
      · wram_simp [hy₂m]; exact hyM' a ha
      · wram_simp
        rw [hy₂fl]
        rcases hyfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, (allLead_succ_of hi hsome').2 h2⟩
        · exact Or.inr ⟨h1, fun h' => h2 ((allLead_succ_of hi hsome').1 h')⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt' | heq
        · wram_simp [hy₂m]
          exact hdone i' hlt' h
        · have : i' = ⟨iv, hi⟩ := Fin.ext heq
          subst this
          wram_simp
          have hget : (hnfLead (hnfRref B ⟨iv, hi⟩)).get h = ⟨fv, hfv ▸ hflt⟩ := by
            apply Option.some_injective
            rw [Option.some_get, hsome]
            exact congrArg some (Fin.ext hfv)
          rw [hget]
  · -- beyond the rank: a zero row
    have hnone : hnfLead (hnfRref B ⟨iv, hi⟩) = none :=
      hnfLead_eq_none_of fun j => hz₂ ⟨iv, hi⟩ (by show _ ≤ iv; omega) j
    wram_exec [hiv, hykk, hyzero, hyone]
    refine ⟨⟨fun q hq => ?_, fun a ha => ?_, fun a ha => ?_, ?_, fun i' hi' h => ?_⟩, by wram_simp⟩
    · have hq' := hq
      simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hq'
      wram_simp
      exact hfz q hq
    · wram_simp; exact hyM a ha
    · wram_simp; exact hyM' a ha
    · right
      exact ⟨by wram_simp [hyzero], not_allLead_succ_of hi hnone⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt' | heq
      · wram_simp; exact hdone i' hlt' h
      · exfalso
        have : i' = ⟨iv, hi⟩ := Fin.ext heq
        subst this
        rw [hnone] at h
        exact Bool.false_ne_true h

/-- `AllLead B k` is the condition of `hnfRunWith`. -/
theorem allLead_iff {k N : ℕ} (B : Matrix (Fin k) (Fin N) ℤ) :
    AllLead B k ↔ ∀ i, (hnfLead (hnfRref B i)).isSome :=
  ⟨fun h i => h i i.2, fun h i _ => h i⟩

/-- **The front of the Hermite normal form on the word RAM.** For an integer matrix
`B : Matrix (Fin k) (Fin N) ℤ` at `pa` below the frontier `f` (`IntMatTableAt`), with entries at
most `Bb` in absolute value, and `K = log₂ (stageEntryBound k N Bb) + 1`, the program runs
`BareissElimColsW` on `B` (the elimination behind `hnfRref B`, `hnfState B`), leaves the address of
the final state in `sq`, scans the rows of the echelon form for their leading entries, and sets
`flag` to `1` exactly when every row has one; then `pbt` holds the address of the table of
`(B.submatrix id (hnfPiv B h))ᵀ`, the transposed pivot minor. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 136) {k N Bb f : ℕ} {B : Matrix (Fin k) (Fin N) ℤ}
    (hBb : ∀ i j, |B i j| ≤ (Bb : ℤ)) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hB : IntMatTableAt w x.mem (x.regs pa) B f)
    (hfit : Fits w (f + alloc k N (Nat.log 2 (stageEntryBound k N Bb) + 1))) :
    ∃ y, ExecWithin w program x y (time k N (Nat.log 2 (stageEntryBound k N Bb) + 1)) ∧
      BareissStateAt w y.mem (y.regs sq) (hnfState B) (y.regs frontier) ∧
      ((y.regs flag = 1 ∧ ∃ h : ∀ i, (hnfLead (hnfRref B i)).isSome,
          IntMatTableAt w y.mem (y.regs pbt) (B.submatrix id (hnfPiv B h))ᵀ (y.regs frontier)) ∨
        (y.regs flag = 0 ∧ ¬∀ i, (hnfLead (hnfRref B i)).isSome)) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc k N (Nat.log 2 (stageEntryBound k N Bb) + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pa = x.regs pa := by
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 (stageEntryBound k N Bb) + 1 = K := ⟨_, rfl⟩
  rw [hK] at hfit ⊢
  obtain ⟨EB, hEB⟩ : ∃ E, BareissElimColsW.alloc k N N K = E := ⟨_, rfl⟩
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hpA] at hB ⊢
  obtain ⟨hBsz, hBr, hBc, -⟩ := intMatTableAt_iff.1 hB
  have hT := hB.hnfIntTable
  have hz₁ : ∀ (i : Fin k) (hi : (i : ℕ) < (hnfState B).pivotRows.length) (j : Fin N),
      hnfRref B i j = 0 ↔ (hnfState B).table.entry ((hnfState B).pivotRows[(i : ℕ)]) j = 0 :=
    fun i hi j => hnfRref_eq_zero_iff B hi j
  have hz₂ : ∀ i : Fin k, (hnfState B).pivotRows.length ≤ i → ∀ j, hnfRref B i j = 0 :=
    fun i hi j => hnfRref_eq_zero_of_le B hi j
  have hinv := hnfState_inv B
  obtain ⟨st, hst⟩ : ∃ st, hnfState B = st := ⟨_, rfl⟩
  have hst' : bareissElimCols (hnfIntTable B) N = st := (hnfState_eq B).symm.trans hst
  rw [hst] at hz₁ hz₂ hinv ⊢
  unfold alloc at hfit ⊢
  rw [hEB] at hfit ⊢
  unfold time
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfa : Fits w (pA + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpA, hBr, hBc, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (BareissElimColsW.exec hw (x₁.comap (natBank (k := 111) (n := 136) (by norm_num)))
    (T := hnfIntTable B) (colLimit := N) (B := Bb) le_rfl
    (fun i j => by
      rw [IntTable.toMatrix_apply, hnfIntTable_entry B i.2 j.2]
      exact hBb _ _)
    (by show x₁.regs bBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs bHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs bFrontier = f; subst hx₁; wram_simp [hf])
    (by show x₁.regs bLim = N; subst hx₁; wram_simp [hBc])
    (by show IntTableAt w x₁.mem (x₁.regs bPtab) _ f; rw [hm₁]; subst hx₁; wram_simp [hpA]
        exact hT)
    (by
      show Fits w (f + BareissElimColsW.alloc k N N (Nat.log 2 (stageEntryBound k N Bb) + 1))
      rw [hK, hEB]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with x₂ ⟨⟨hst₂, hF₂₁, hF₂₂, hm₂, -, -, -, -⟩, hout₂⟩
  rw [hst'] at hst₂
  replace hst₂ : BareissStateAt w x₂.mem (x₂.regs bRes) st (x₂.regs bFrontier) := hst₂
  replace hF₂₁ : f ≤ x₂.regs bFrontier := hF₂₁
  replace hF₂₂ : x₂.regs bFrontier ≤ f + BareissElimColsW.alloc (hnfIntTable B).numRows
      (hnfIntTable B).numCols N
      (Nat.log 2 (stageEntryBound (hnfIntTable B).numRows (hnfIntTable B).numCols Bb) + 1) := hF₂₂
  obtain ⟨Q, hQ⟩ : ∃ q, x₂.regs bRes = q := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, x₂.regs bFrontier = F := ⟨_, rfl⟩
  rw [hQ, hF₁] at hst₂
  rw [hF₁] at hF₂₁ hF₂₂
  have hF₂₂' : F₁ ≤ f + EB := by
    have := hF₂₂; rw [show BareissElimColsW.alloc (hnfIntTable B).numRows (hnfIntTable B).numCols N
      (Nat.log 2 (stageEntryBound (hnfIntTable B).numRows (hnfIntTable B).numCols Bb) + 1) = EB from
      by rw [← hEB, ← hK]; rfl] at this; exact this
  have g₂ : ∀ q : Fin 136, 111 ≤ q.val → x₂.regs q = x₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have hst₂c : BareissStateAt w x₂.mem Q st F₁ := hst₂
  obtain ⟨hQF, hstT, hstD, hstK, hstKC, hstR, hstC, hstF⟩ := hst₂
  obtain ⟨tA, htA⟩ : ∃ t, x₂.mem Q = t := ⟨_, rfl⟩
  obtain ⟨pR, hpR⟩ : ∃ p, x₂.mem (Q + 3) = p := ⟨_, rfl⟩
  rw [htA] at hstT
  rw [hpR] at hstR
  have hk₂ : x₂.mem (Q + 2) = st.pivotRows.length := hstK
  have hlenk : st.pivotRows.length ≤ k :=
    (bareissInv_pivotRows_length_le hinv).trans (Nat.min_le_left _ _)
  have k₂ : x₂.regs one = 1 ∧ x₂.regs two = 2 ∧ x₂.regs zero = 0 ∧ x₂.regs kr = k ∧
      x₂.regs nc = N ∧ x₂.regs pa = pA ∧ x₂.regs beta = radix w ∧ x₂.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g₂ _ (by decide)]; subst hx₁; wram_simp [hpA, hBr, hBc, hbeta, hhalf])
  obtain ⟨k₂one, k₂two, k₂zero, k₂kr, k₂nc, k₂pa, k₂beta, k₂half⟩ := k₂
  have hfQ : Fits w (Q + 2) := hfit.of_le (by omega)
  have hfQ3 : Fits w (Q + 2 + 1) := hfit.of_le (by omega)
  have hftA : Fits w (tA + 2) := hfit.of_le (by have := hstT.lt; omega)
  have hfF : Fits w (F₁ + k) := hfit.of_le (by omega)
  wram_exec [hQ, hF₁, htA, k₂two, k₂one, hk₂, hpR, k₂kr]
  refine WP.name fun x₃ hx₃ => ?_
  have e₃ : x₃.regs kk = st.pivotRows.length ∧ x₃.regs prow = pR ∧ x₃.regs nc = N ∧
      x₃.regs tbase = tA + 2 ∧ x₃.regs ppiv = F₁ ∧ x₃.regs one = 1 ∧ x₃.regs zero = 0 ∧
      x₃.regs kr = k ∧ x₃.regs ii = 0 ∧ x₃.regs flag = 1 ∧ x₃.regs frontier = F₁ + k ∧
      x₃.regs sq = Q ∧ x₃.regs pa = pA ∧ x₃.regs beta = radix w ∧ x₃.regs half = w / 2 ∧
      x₃.regs two = 2 ∧ x₃.mem = x₂.mem := by
    subst hx₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
      wram_simp [hQ, hF₁, htA, hk₂, hpR, k₂nc, k₂one, k₂zero, k₂kr, k₂pa, k₂beta, k₂half, k₂two]
  obtain ⟨e₃kk, e₃prow, e₃nc, e₃tb, e₃pp, e₃one, e₃zero, e₃kr, e₃ii, e₃fl, e₃fr, e₃sq, e₃pa,
    e₃beta, e₃half, e₃two, e₃m⟩ := e₃
  have hI : RowsInv B F₁ x₃.mem x₃ (x₃.regs ii) x₃ := by
    rw [e₃ii]
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, Or.inl ⟨e₃fl, fun i hi => ?_⟩,
      fun i hi => absurd hi (by omega)⟩
    exact absurd hi (by omega)
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := kr) (N := k)
    (T := scanTime N) (body := scanRow) (fun i y => RowsInv B F₁ x₃.mem x₃ i y)
    (fun y hy => (hy.1 kr (by decide)).trans e₃kr)
    (fun y hy hi => row_step hw hinv hz₁ hz₂ e₃kk e₃prow e₃nc e₃tb e₃pp e₃one e₃zero
      (by rw [e₃m]; exact hstT) (by rw [e₃m]; exact hstR) hfF y hy hi) (by omega) hI
  rw [e₃ii, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hyfz, hyM, hyM', hyfl, hydone⟩ := hyI
  have k₄ : y.regs sq = Q ∧ y.regs pa = pA ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs frontier = F₁ + k ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs nc = N ∧
      y.regs ppiv = F₁ ∧ y.regs kr = k ∧ y.regs zero = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hyfz _ (by decide)]
    exacts [e₃sq, e₃pa, e₃beta, e₃half, e₃fr, e₃one, e₃two, e₃nc, e₃pp, e₃kr, e₃zero]
  obtain ⟨k₄sq, k₄pa, k₄beta, k₄half, k₄fr, k₄one, k₄two, k₄nc, k₄pp, k₄kr, k₄zero⟩ := k₄
  have hyx : ∀ a < f, y.mem a = x.mem a := fun a ha => by
    rw [hyM a (by omega), e₃m, hm₂ a ha, hm₁]
  have hstate : ∀ F', F₁ ≤ F' → ∀ m' : ℕ → ℕ, (∀ a < F₁, m' a = y.mem a) →
      BareissStateAt w m' Q st F' := by
    intro F' hF' m' hm'
    have hmm : ∀ a < F₁, m' a = x₂.mem a := fun a ha => by rw [hm' a ha, hyM a ha, e₃m]
    exact (hst₂c.mono_mem hmm).mono hF'
  have htB : BareissElimColsW.time (hnfIntTable B).numRows (hnfIntTable B).numCols N
      (Nat.log 2 (stageEntryBound (hnfIntTable B).numRows (hnfIntTable B).numCols Bb) + 1) =
      BareissElimColsW.time k N N K := by rw [← hK]; rfl
  have hfG : Fits w (F₁ + k + 2 + k * k) := hfit.of_le (by omega)
  have hfG₁ : Fits w (pA + 2) := hfit.of_le (by omega)
  rcases hyfl with ⟨hfl1, hall⟩ | ⟨hfl0, hnall⟩
  · -- every row has a leading entry: the transposed pivot minor
    have h := (allLead_iff B).1 hall
    wram_exec [hfl1, k₄one, k₄pa, k₄two, k₄nc, k₄pp, k₄kr, k₄fr]
    refine WP.name fun y₁ hy₁ => ?_
    have hm₁' : y₁.mem = y.mem := by subst hy₁; rfl
    have hcols : WordsAt y₁.mem F₁ (List.ofFn fun a => (hnfPiv B h a : ℕ)) (F₁ + k) := by
      refine ⟨by rw [List.length_ofFn], fun a ha => ?_⟩
      rw [List.length_ofFn] at ha
      rw [hm₁', hydone ⟨a, ha⟩ ha (h _)]
      simp [List.getD_eq_getElem?_getD, ha, hnfPiv]
    have hMB : IntMatTableAt w y₁.mem pA B (F₁ + k) :=
      (hB.mono_mem fun a ha => by rw [hm₁', hyx a ha]).mono (by omega)
    wram_call (HNFGather.exec (y₁.comap (natBank (k := 16) (n := 136) (by norm_num)))
      (n := k) (l := N) (src := pA) (f := F₁ + k) (M := B) (P := hnfPiv B h)
      (by show y₁.regs gSb = pA + 2; subst hy₁; wram_simp [k₄pa, k₄two])
      (by show y₁.regs gStride = N; subst hy₁; wram_simp [k₄nc])
      (by show y₁.regs gNn = k; subst hy₁; wram_simp [k₄kr])
      (by show y₁.regs gFrontier = F₁ + k; subst hy₁; wram_simp [k₄fr])
      hMB
      (by show WordsAt y₁.mem (y₁.regs gCols) _ (F₁ + k); subst hy₁; wram_simp [k₄pp]
          exact hcols)
      hfG)
      renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hmat₂, hfr₂, hmem₂, -, -, -, -⟩, hout₂⟩
    replace hres₂ : y₂.regs gRes = F₁ + k := hres₂
    replace hfr₂ : y₂.regs gFrontier = F₁ + k + 2 + k * k := hfr₂
    replace hmat₂ : IntMatTableAt w y₂.mem (F₁ + k) (B.submatrix id (hnfPiv B h))ᵀ
        (y₂.regs gFrontier) := hmat₂
    have g₃ : ∀ q : Fin 136, 16 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
      hout₂ q (natBank_ne _ hq)
    have k₅ : y₂.regs sq = Q ∧ y₂.regs pa = pA ∧ y₂.regs beta = radix w ∧
        y₂.regs half = w / 2 ∧ y₂.regs flag = 1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [g₃ _ (by decide)]; subst hy₁; wram_simp [k₄sq, k₄pa, k₄beta, k₄half, hfl1])
    obtain ⟨k₅sq, k₅pa, k₅beta, k₅half, k₅fl⟩ := k₅
    rw [hfr₂] at hmat₂
    wram_exec [hres₂, hfr₂]
    refine ⟨?_, Or.inl ⟨by wram_simp [k₅fl], h, ?_⟩, by wram_simp; omega,
      by wram_simp; omega, fun a ha => ?_, by wram_simp [k₅beta], by wram_simp [k₅half],
      by wram_simp [k₅pa]⟩
    · wram_simp [k₅sq]
      exact hstate _ (by omega) _ fun a ha => by rw [hmem₂ a (by omega), hm₁']
    · wram_simp
      exact hmat₂
    · wram_simp
      rw [hmem₂ a (by omega), hm₁', hyx a ha]
  · -- some row has no leading entry
    have hnot : ¬∀ i, (hnfLead (hnfRref B i)).isSome := fun h' => hnall ((allLead_iff B).2 h')
    wram_exec [hfl0, k₄one, k₄zero]
    refine ⟨?_, Or.inr ⟨by wram_simp [hfl0], hnot⟩, by wram_simp [k₄fr]; omega,
      by wram_simp [k₄fr]; omega, fun a ha => ?_, by wram_simp [k₄beta], by wram_simp [k₄half],
      by wram_simp [k₄pa]⟩
    · wram_simp [k₄sq, k₄fr]
      exact hstate _ (by omega) _ fun a ha => rfl
    · wram_simp
      exact hyx a ha

end HNFFront

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix

/-! ### Integers above a bound -/

/-- An integer at `p ≥ L` below `f`: it survives writes below `L`. -/
def IntAbove (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (z : ℤ) (L f : ℕ) : Prop := L ≤ p ∧ IntAt w m p z f

/-- A write below `L` keeps an integer above `L`. -/
theorem IntAbove.update_of_lt {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {z : ℤ} {L f : ℕ}
    (h : IntAbove w m p z L f) {a v : ℕ} (ha : a < L) :
    IntAbove w (Function.update m a v) p z L f :=
  ⟨h.1, h.2.frame fun b hb _ => Function.update_of_ne (by have := h.1; omega) _ _⟩

/-- **Frame.** -/
theorem IntAbove.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {z : ℤ} {L f : ℕ}
    (h : IntAbove w m p z L f) (hm : ∀ a < f, m' a = m a) : IntAbove w m' p z L f :=
  ⟨h.1, h.2.mono_mem hm⟩

/-- Raising the bound. -/
theorem IntAbove.mono {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {z : ℤ} {L f f' : ℕ}
    (h : IntAbove w m p z L f) (hf : f ≤ f') : IntAbove w m p z L f' :=
  ⟨h.1, h.2.mono hf⟩

/-! ### One reduction step on the word RAM -/

namespace HNFRedStep

/-- The dividend of `IntDiv` (bank register `IntDiv.pa`). -/
abbrev dPa : Fin 70 := 27
/-- The divisor of `IntDiv` (bank register `IntDiv.pb`). -/
abbrev dPb : Fin 70 := 28
/-- The radix of `IntDiv` (bank register `IntDiv.beta`). -/
abbrev dBeta : Fin 70 := 29
/-- The half width of `IntDiv` (bank register `IntDiv.half`). -/
abbrev dHalf : Fin 70 := 30
/-- The frontier of `IntDiv` (bank register `IntDiv.frontier`). -/
abbrev dFrontier : Fin 70 := 31
/-- The quotient of `IntDiv` (bank register `IntDiv.resq`). -/
abbrev dResq : Fin 70 := 32
/-- The remainder of `IntDiv` (bank register `IntDiv.resr`). -/
abbrev dResr : Fin 70 := 33
/-- The first factor of `IntMul` (bank register `IntMul.pa`). -/
abbrev mPa : Fin 70 := 25
/-- The second factor of `IntMul` (bank register `IntMul.pb`). -/
abbrev mPb : Fin 70 := 26
/-- The radix of `IntMul` (bank register `IntMul.beta`). -/
abbrev mBeta : Fin 70 := 27
/-- The frontier of `IntMul` (bank register `IntMul.frontier`). -/
abbrev mFrontier : Fin 70 := 28
/-- The result of `IntMul` (bank register `IntMul.res`). -/
abbrev mRes : Fin 70 := 29
/-- The minuend of `IntSub` (bank register `IntSub.pa`). -/
abbrev sPa : Fin 70 := 16
/-- The subtrahend of `IntSub` (bank register `IntSub.pb`). -/
abbrev sPb : Fin 70 := 17
/-- The radix of `IntSub` (bank register `IntSub.beta`). -/
abbrev sBeta : Fin 70 := 18
/-- The frontier of `IntSub` (bank register `IntSub.frontier`). -/
abbrev sFrontier : Fin 70 := 19
/-- The result of `IntSub` (bank register `IntSub.res`). -/
abbrev sRes : Fin 70 := 20
/-- Input: the address of the table of `M` (preserved). -/
abbrev pm : Fin 70 := 45
/-- Input: the step `j` (preserved). -/
abbrev jj : Fin 70 := 46
/-- The radix (preserved). -/
abbrev beta : Fin 70 := 47
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 70 := 48
/-- The frontier. -/
abbrev frontier : Fin 70 := 49
/-- Output: the address of the new table. -/
abbrev res : Fin 70 := 50
/-- Constant one. -/
abbrev one : Fin 70 := 51
/-- Constant two. -/
abbrev two : Fin 70 := 52
/-- The dimension `n`. -/
abbrev nn : Fin 70 := 53
/-- The first pointer cell of the old table. -/
abbrev base : Fin 70 := 54
/-- The first pointer cell of the new table. -/
abbrev nbase : Fin 70 := 55
/-- The first pointer cell of row `j` of the old table. -/
abbrev rowj : Fin 70 := 56
/-- The pointer to `M j j`. -/
abbrev pjj : Fin 70 := 57
/-- The row counter `i`. -/
abbrev ii : Fin 70 := 58
/-- The column counter `c`. -/
abbrev cc : Fin 70 := 59
/-- The first pointer cell of row `i` of the old table. -/
abbrev rowi : Fin 70 := 60
/-- The first pointer cell of row `i` of the new table. -/
abbrev nrowi : Fin 70 := 61
/-- The pointer to `M i j`. -/
abbrev pij : Fin 70 := 62
/-- The pointer to the quotient `q = M i j / M j j`. -/
abbrev pq : Fin 70 := 63
/-- The pointer to `M j c`. -/
abbrev pjc : Fin 70 := 64
/-- The pointer to the product `q · M j c`. -/
abbrev pprod : Fin 70 := 65
/-- The pointer to `M i c`. -/
abbrev pic : Fin 70 := 66
/-- The new pointer of entry `(i, c)`. -/
abbrev v : Fin 70 := 67
/-- Address scratch. -/
abbrev addr : Fin 70 := 68
/-- Scratch. -/
abbrev tmp : Fin 70 := 69

/-- The new entry `(i, c)` for `i < j`: `M i c - q · M j c` with `IntMul` and `IntSub`. -/
def cellRed : Code .standard 70 := ram[
  addr ← rowj + cc; pjc ← *addr;
  mPa ← pq; mPb ← pjc; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  pprod ← mRes; frontier ← mFrontier;
  addr ← rowi + cc; pic ← *addr;
  sPa ← pic; sPb ← pprod; sBeta ← beta; sFrontier ← frontier;
  ⟪IntSub.program.rename (natBank (by norm_num))⟫;
  v ← sRes; frontier ← sFrontier ]

/-- Store the new pointer of entry `(i, c)` and advance to the next column. -/
def cellStore : Code .standard 70 := ram[ addr ← nrowi + cc; *addr ← v; cc ← cc + one ]

/-- Entry `(i, c)`: a new integer for `i < j`, the old pointer otherwise. -/
def cellBody : Code .standard 70 := ram[
  if ii < jj then [ ⟪cellRed⟫ ] else [ addr ← rowi + cc; v ← *addr ];
  ⟪cellStore⟫ ]

/-- The loop over the columns of row `i`. -/
def rowLoop : Code .standard 70 := .loop (.lt cc nn) cellBody

/-- The quotient `q = M i j / M j j` of row `i < j` (`IntDiv`). -/
def quot : Code .standard 70 := ram[
  addr ← rowi + jj; pij ← *addr;
  dPa ← pij; dPb ← pjj; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪IntDiv.program.rename (natBank (by norm_num))⟫;
  pq ← dResq; frontier ← dFrontier ]

/-- Row `i` of the new table. -/
def rowBody : Code .standard 70 := ram[
  tmp ← ii * nn; rowi ← base + tmp; nrowi ← nbase + tmp;
  if ii < jj then [ ⟪quot⟫ ] else [ pq ← pq ];
  cc ← #0; ⟪rowLoop⟫; ii ← ii + one ]

/-- The loop over the rows. -/
def rowsLoop : Code .standard 70 := .loop (.lt ii nn) rowBody

/-- **One reduction step** `hnfReduceStep id M j` on an `n × n` table: the header at the
frontier, then every row. -/
def program : Code .standard 70 := ram[
  one ← #1; two ← #2;
  nn ← *pm; base ← pm + two;
  res ← frontier; *res ← nn; addr ← res + one; *addr ← nn;
  nbase ← res + two; tmp ← nn * nn; frontier ← nbase + tmp;
  tmp ← jj * nn; rowj ← base + tmp; addr ← rowj + jj; pjj ← *addr;
  ii ← #0; ⟪rowsLoop⟫ ]

/-! #### Costs -/

/-- The instruction bound of an entry, for entries of bit length at most `K`. -/
def cellTime (K : ℕ) : ℕ := 13 * K * K + 118 * K + 140

/-- The cells allocated by an entry. -/
def cellAlloc (K : ℕ) : ℕ := 4 * K + 5

/-- The instruction bound of the quotient. -/
def quotTime (K : ℕ) : ℕ := K * (140 * K + 160) + 100 * K + 180

/-- The cells allocated by the quotient. -/
def quotAlloc (K : ℕ) : ℕ := K * (3 * K + 6) + 2 * K + 10

/-- The instruction bound of a row. -/
def rowTime (n K : ℕ) : ℕ := n * (cellTime K + 2) + quotTime K + 20

/-- The cells allocated by a row. -/
def rowAlloc (n K : ℕ) : ℕ := n * cellAlloc K + quotAlloc K

/-- The instruction bound, for an `n × n` table whose entries before and after the step have bit
length at most `K`. -/
def time (n K : ℕ) : ℕ := n * (rowTime n K + 2) + 30

/-- The cells allocated at the frontier. -/
def alloc (n K : ℕ) : ℕ := n * n + 2 + n * rowAlloc n K

/-! #### Invariants -/

/-- The registers written by the loops over the rows and columns. -/
def loopRegs : List (Fin 70) :=
  [ii, cc, rowi, nrowi, pij, pq, pjc, pprod, pic, v, addr, tmp, frontier]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 70) : Prop :=
  ∀ q : Fin 70, 45 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- Entry `(i', c')` of the new table at `f` is done: the old pointer for `i' ≥ j`, and otherwise a
new integer `M' i' c'` at or above `F₀`. -/
def CellDone (w n jv pM f F₀ : ℕ) (M' : Matrix (Fin n) (Fin n) ℤ) (M₀ mem : ℕ → ℕ) (F i' c' : ℕ) :
    Prop :=
  (jv ≤ i' ∧ mem (f + 2 + (i' * n + c')) = M₀ (pM + 2 + (i' * n + c'))) ∨
    (i' < jv ∧ ∀ (hi : i' < n) (hc : c' < n),
      IntAbove w mem (mem (f + 2 + (i' * n + c'))) (M' ⟨i', hi⟩ ⟨c', hc⟩) F₀ F)

/-- Finished cells survive when memory below the bound is unchanged. -/
theorem CellDone.of_mem {w n jv pM f F₀ : ℕ} {M' : Matrix (Fin n) (Fin n) ℤ} {M₀ mem mem' : ℕ → ℕ}
    {F F' i' c' : ℕ} (h : CellDone w n jv pM f F₀ M' M₀ mem F i' c')
    (hcell : f + 2 + (i' * n + c') < F) (hF : F ≤ F') (hm : ∀ a < F, mem' a = mem a) :
    CellDone w n jv pM f F₀ M' M₀ mem' F' i' c' := by
  have hc : mem' (f + 2 + (i' * n + c')) = mem (f + 2 + (i' * n + c')) := hm _ hcell
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁, hc.trans h₂⟩
  · refine Or.inr ⟨h₁, fun hi hc' => ?_⟩
    rw [hc]
    exact ((h₂ hi hc').mono_mem hm).mono hF

/-- Finished cells survive a write below the new table. -/
theorem CellDone.of_write {w n jv pM f F₀ : ℕ} {M' : Matrix (Fin n) (Fin n) ℤ} {M₀ mem : ℕ → ℕ}
    {F i' c' a u : ℕ} (h : CellDone w n jv pM f F₀ M' M₀ mem F i' c')
    (ha : a ≠ f + 2 + (i' * n + c')) (haF : a < F₀) :
    CellDone w n jv pM f F₀ M' M₀ (Function.update mem a u) F i' c' := by
  have hc : Function.update mem a u (f + 2 + (i' * n + c')) = mem (f + 2 + (i' * n + c')) :=
    Function.update_of_ne ha.symm _ _
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁, hc.trans h₂⟩
  · refine Or.inr ⟨h₁, fun hi hc' => ?_⟩
    rw [hc]
    exact (h₂ hi hc').update_of_lt haF

/-- The invariant of the loop over the columns `c` of row `i`. -/
def RowInv (w n jv pM f F₀ RA QA CA i : ℕ) (M' : Matrix (Fin n) (Fin n) ℤ) (qv : ℤ)
    (M₀ : ℕ → ℕ) (x₀ : Data 70) (c : ℕ) (y : Data 70) : Prop :=
  Frozen x₀ y ∧ y.regs ii = i ∧ y.regs rowi = pM + 2 + i * n ∧ y.regs nrowi = f + 2 + i * n ∧
    (i < jv → IntAbove w y.mem (y.regs pq) qv F₀ (y.regs frontier)) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + i * RA + QA + c * CA ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = n ∧ y.mem (f + 1) = n ∧
    ∀ i' c', c' < n → (i' < i ∨ i' = i ∧ c' < c) →
      CellDone w n jv pM f F₀ M' M₀ y.mem (y.regs frontier) i' c'

/-- The invariant of the loop over the rows. -/
def RowsInv (w n jv pM f F₀ RA : ℕ) (M' : Matrix (Fin n) (Fin n) ℤ) (M₀ : ℕ → ℕ) (x₀ : Data 70)
    (i : ℕ) (y : Data 70) : Prop :=
  Frozen x₀ y ∧ F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + i * RA ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.mem f = n ∧ y.mem (f + 1) = n ∧
    ∀ i' < i, ∀ c' < n, CellDone w n jv pM f F₀ M' M₀ y.mem (y.regs frontier) i' c'

/-- A register at or above the bank is none of the bank registers set by the step. -/
theorem bank_ne {q : Fin 70} (hq : 45 ≤ q.val) :
    q ≠ dPa ∧ q ≠ dPb ∧ q ≠ dBeta ∧ q ≠ dHalf ∧ q ≠ dFrontier ∧ q ≠ mPa ∧ q ≠ mPb ∧
      q ≠ mBeta ∧ q ≠ mFrontier ∧ q ≠ sPa ∧ q ≠ sPb ∧ q ≠ sBeta ∧ q ≠ sFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The quotient digit counts: `|M i j / M j j| ≤ |M i j|`. -/
theorem natAbs_ediv_le {a d : ℤ} : (a / d).natAbs ≤ a.natAbs := Int.natAbs_ediv_le_natAbs a d

/-- The step's new entries for `i < j`. -/
theorem hnfReduceStep_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) {jv : ℕ} (hj : jv < n)
    (i c : Fin n) (hi : (i : ℕ) < jv) :
    hnfReduceStep id M ⟨jv, hj⟩ i c = M i c - M i ⟨jv, hj⟩ / M ⟨jv, hj⟩ ⟨jv, hj⟩ * M ⟨jv, hj⟩ c := by
  rw [hnfReduceStep_apply, ite_eq_left (show i < ⟨jv, hj⟩ from hi)]
  rfl

/-- The step keeps the rows `i ≥ j`. -/
theorem hnfReduceStep_ge {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) {jv : ℕ} (hj : jv < n)
    (i c : Fin n) (hi : jv ≤ (i : ℕ)) : hnfReduceStep id M ⟨jv, hj⟩ i c = M i c := by
  rw [hnfReduceStep_apply, ite_eq_right (show ¬i < ⟨jv, hj⟩ from fun h => by
    have : (i : ℕ) < jv := h
    omega)]

/-! #### One entry -/

private theorem cellStore_exec {w n jv pM f F₀ RA QA CA i cv V : ℕ}
    {M' : Matrix (Fin n) (Fin n) ℤ} {qv : ℤ} {M₀ : ℕ → ℕ} {x₀ y : Data 70} (hc : cv < n)
    (hi : i < n) (hF₀ : F₀ = f + 2 + n * n) (hfit : Fits w F₀) (hfz : Frozen x₀ y)
    (hyi : y.regs ii = i) (hyrowi : y.regs rowi = pM + 2 + i * n)
    (hynrowi : y.regs nrowi = f + 2 + i * n) (hycc : y.regs cc = cv) (hyone : y.regs one = 1)
    (hyv : y.regs v = V)
    (hypq : i < jv → IntAbove w y.mem (y.regs pq) qv F₀ (y.regs frontier))
    (hF₀y : F₀ ≤ y.regs frontier) (hyF : y.regs frontier ≤ F₀ + i * RA + QA + (cv + 1) * CA)
    (hyM : ∀ a < f, y.mem a = M₀ a) (hyf : y.mem f = n) (hyf1 : y.mem (f + 1) = n)
    (hold : ∀ i' c', c' < n → (i' < i ∨ i' = i ∧ c' < cv) →
      CellDone w n jv pM f F₀ M' M₀ y.mem (y.regs frontier) i' c')
    (hnew : (jv ≤ i ∧ V = M₀ (pM + 2 + (i * n + cv))) ∨
      (i < jv ∧ ∀ (hi : i < n) (hc : cv < n),
        IntAbove w y.mem V (M' ⟨i, hi⟩ ⟨cv, hc⟩) F₀ (y.regs frontier))) :
    ∃ z, ExecWithin w cellStore y z 3 ∧
      RowInv w n jv pM f F₀ RA QA CA i M' qv M₀ x₀ (cv + 1) z ∧ z.regs cc = cv + 1 := by
  have hidx := rowMajor_lt hi hc
  have hf₁ : Fits w (f + 2 + i * n + cv) := hfit.of_le (by omega)
  have hf₂ : Fits w (cv + 1) := hfit.of_le (by omega)
  unfold cellStore
  wram_exec [hynrowi, hycc, hyv, hyone]
  refine ⟨⟨fun q hq hS => ?_, by wram_simp [hyi], by wram_simp [hyrowi], by wram_simp [hynrowi],
    fun hij => ?_, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_, ?_, ?_,
    fun i' c' hc' hlex => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨h₁, h₂, -, -, -, -, -, -, -, -, h₁₁, -, -⟩ := hS'
    wram_simp
    exact hfz q hq hS
  · wram_simp
    exact (hypq hij).update_of_lt (by omega)
  · wram_simp; exact hyM a ha
  · wram_simp; exact hyf
  · wram_simp; exact hyf1
  · by_cases hcur : i' = i ∧ c' = cv
    · obtain ⟨rfl, rfl⟩ := hcur
      rcases hnew with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · left
        refine ⟨h₁, ?_⟩
        wram_simp
        exact h₂
      · right
        refine ⟨h₁, fun hi' hc'' => ?_⟩
        wram_simp
        exact (h₂ hi' hc'').update_of_lt (by omega)
    · have hlex' : i' < i ∨ i' = i ∧ c' < cv := by omega
      have hne : f + 2 + i * n + cv ≠ f + 2 + (i' * n + c') := by
        have := rowMajor_ne (l := n) (i := i) (i' := i') hc hc' (by omega)
        omega
      have hlt : i' * n + c' < n * n := by
        rcases hlex' with h | ⟨rfl, h⟩
        · exact rowMajor_lt (by omega) hc'
        · exact rowMajor_lt hi (by omega)
      have hlt' : f + 2 + i * n + cv < F₀ := by omega
      wram_simp
      exact (hold i' c' hc' hlex').of_write hne hlt'

/-- Digit counts of entries bounded by `R`. -/
theorem digitLen_le_K {w : ℕ} (hw : 2 ≤ w) {z : ℤ} {R : ℕ} (hz : z.natAbs ≤ R) :
    digitLen w z.natAbs ≤ Nat.log 2 R + 1 := digitLen_natAbs_le hw hz

/-- **One entry of the new table.** -/
private theorem cell_step {w : ℕ} (hw : 2 ≤ w) {n jv pM f F₀ R i : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hj : jv < n) (hi : i < n) (hF₀ : F₀ = f + 2 + n * n)
    {M₀ : ℕ → ℕ} {x₀ : Data 70} (hM : IntMatTableAt w M₀ pM M f)
    (hR : ∀ a b, (M a b).natAbs ≤ R)
    (hx₀nn : x₀.regs nn = n) (hx₀jj : x₀.regs jj = jv) (hx₀rowj : x₀.regs rowj = pM + 2 + jv * n)
    (hx₀beta : x₀.regs beta = radix w) (hx₀one : x₀.regs one = 1) {RA QA : ℕ}
    (hfit : Fits w (F₀ + i * RA + QA + n * cellAlloc (Nat.log 2 R + 1))) (y : Data 70)
    (hy : RowInv w n jv pM f F₀ RA QA (cellAlloc (Nat.log 2 R + 1)) i (hnfReduceStep id M ⟨jv, hj⟩)
      (M ⟨i, hi⟩ ⟨jv, hj⟩ / M ⟨jv, hj⟩ ⟨jv, hj⟩) M₀ x₀ (y.regs cc) y) (hc : y.regs cc < n) :
    ∃ z, ExecWithin w cellBody y z (cellTime (Nat.log 2 R + 1)) ∧
      RowInv w n jv pM f F₀ RA QA (cellAlloc (Nat.log 2 R + 1)) i (hnfReduceStep id M ⟨jv, hj⟩)
        (M ⟨i, hi⟩ ⟨jv, hj⟩ / M ⟨jv, hj⟩ ⟨jv, hj⟩) M₀ x₀ (y.regs cc + 1) z ∧
      z.regs cc = y.regs cc + 1 := by
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 R + 1 = K := ⟨_, rfl⟩
  rw [hK] at hfit hy ⊢
  obtain ⟨hfz, hyi, hyrowi, hynrowi, hypq, hF₀y, hyF, hyM, hyf, hyf1, hdone⟩ := hy
  obtain ⟨cv, hcv⟩ : ∃ v, y.regs cc = v := ⟨_, rfl⟩
  rw [hcv] at hc hyF hdone ⊢
  have hynn : y.regs nn = n := (hfz nn (by decide) (by decide)).trans hx₀nn
  have hyjj : y.regs jj = jv := (hfz jj (by decide) (by decide)).trans hx₀jj
  have hyrowj : y.regs rowj = pM + 2 + jv * n := (hfz rowj (by decide) (by decide)).trans hx₀rowj
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF hdone hypq
  obtain ⟨hMsz, -, -, hMcell⟩ := intMatTableAt_iff.1 hM
  have hidx := rowMajor_lt hi hc
  have hjidx := rowMajor_lt hj hc
  have hCA : cellAlloc K ≤ n * cellAlloc K := Nat.le_mul_of_pos_left _ (by omega)
  have hnext : (cv + 1) * cellAlloc K ≤ n * cellAlloc K := Nat.mul_le_mul_right _ (by omega)
  have hstep : (cv + 1) * cellAlloc K = cv * cellAlloc K + cellAlloc K := by ring
  have hf₁ : Fits w (pM + 2 + jv * n + cv) := hfit.of_le (by omega)
  have hf₂ : Fits w (pM + 2 + i * n + cv) := hfit.of_le (by omega)
  have hsto : ∀ z : Data 70, Frozen x₀ z → z.regs ii = i → z.regs rowi = pM + 2 + i * n →
      z.regs nrowi = f + 2 + i * n → z.regs cc = cv → z.regs one = 1 → ∀ V,
      z.regs v = V → (i < jv → IntAbove w z.mem (z.regs pq) (M ⟨i, hi⟩ ⟨jv, hj⟩ /
        M ⟨jv, hj⟩ ⟨jv, hj⟩) F₀ (z.regs frontier)) →
      F₀ ≤ z.regs frontier → z.regs frontier ≤ F₀ + i * RA + QA + (cv + 1) * cellAlloc K →
      (∀ a < f, z.mem a = M₀ a) → z.mem f = n → z.mem (f + 1) = n →
      (∀ i' c', c' < n → (i' < i ∨ i' = i ∧ c' < cv) →
        CellDone w n jv pM f F₀ (hnfReduceStep id M ⟨jv, hj⟩) M₀ z.mem (z.regs frontier) i' c') →
      ((jv ≤ i ∧ V = M₀ (pM + 2 + (i * n + cv))) ∨
        (i < jv ∧ ∀ (hi : i < n) (hc : cv < n),
          IntAbove w z.mem V (hnfReduceStep id M ⟨jv, hj⟩ ⟨i, hi⟩ ⟨cv, hc⟩) F₀ (z.regs frontier))) →
      ∃ z', ExecWithin w cellStore z z' 3 ∧
        RowInv w n jv pM f F₀ RA QA (cellAlloc K) i (hnfReduceStep id M ⟨jv, hj⟩)
          (M ⟨i, hi⟩ ⟨jv, hj⟩ / M ⟨jv, hj⟩ ⟨jv, hj⟩) M₀ x₀ (cv + 1) z' ∧ z'.regs cc = cv + 1 :=
    fun z h₁ h₂ h₃ h₄ h₅ h₆ V h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ =>
      cellStore_exec hc hi hF₀ (hfit.of_le (by omega)) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
        h₁₄ h₁₅
  unfold cellBody cellRed
  by_cases hij : i < jv
  · -- a reduced row: `M i c - q M j c`
    obtain ⟨Pjc, hPjc⟩ : ∃ P, M₀ (pM + 2 + (jv * n + cv)) = P := ⟨_, rfl⟩
    obtain ⟨Pic, hPic⟩ : ∃ P, M₀ (pM + 2 + (i * n + cv)) = P := ⟨_, rfl⟩
    have hrd₁ : y.mem (pM + 2 + jv * n + cv) = Pjc := by
      rw [hyM _ (by omega), Nat.add_assoc, hPjc]
    have hrd₂ : y.mem (pM + 2 + i * n + cv) = Pic := by
      rw [hyM _ (by omega), Nat.add_assoc, hPic]
    obtain ⟨Pq, hPq⟩ : ∃ P, y.regs pq = P := ⟨_, rfl⟩
    have hq := hypq hij
    rw [hPq] at hq
    set qv := M ⟨i, hi⟩ ⟨jv, hj⟩ / M ⟨jv, hj⟩ ⟨jv, hj⟩ with hqv
    have hqR : qv.natAbs ≤ R := natAbs_ediv_le.trans (hR _ _)
    wram_exec [hyi, hyjj, hij, hyrowj, hcv, hrd₁, hPq, hybeta, hFy]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have hmM : ∀ a < f, y₁.mem a = M₀ a := fun a ha => by rw [em₁, hyM a ha]
    have hfF : f ≤ Fy := by omega
    have hint : ∀ {P : ℕ} {z : ℤ}, IntAt w M₀ P z f → IntAt w y₁.mem P z Fy :=
      fun h => (h.mono_mem hmM).mono hfF
    have hMjc := hMcell ⟨jv, hj⟩ ⟨cv, hc⟩
    have hMic := hMcell ⟨i, hi⟩ ⟨cv, hc⟩
    rw [hPjc] at hMjc
    rw [hPic] at hMic
    have hlq := digitLen_le_K hw hqR
    have hljc := digitLen_le_K hw (hR ⟨jv, hj⟩ ⟨cv, hc⟩)
    have hlic := digitLen_le_K hw (hR ⟨i, hi⟩ ⟨cv, hc⟩)
    rw [hK] at hlq hljc hlic
    have hlprod : digitLen w (qv * M ⟨jv, hj⟩ ⟨cv, hc⟩).natAbs ≤ 2 * K := by
      rw [Int.natAbs_mul]
      exact (NatMul.digitLen_mul_le hw _ _).trans (by omega)
    have hmulA : IntMul.alloc (digitLen w qv.natAbs) (digitLen w (M ⟨jv, hj⟩ ⟨cv, hc⟩).natAbs) ≤
        2 * K + 2 := by unfold IntMul.alloc; omega
    have hsubA : IntSub.alloc (digitLen w (M ⟨i, hi⟩ ⟨cv, hc⟩).natAbs)
        (digitLen w (qv * M ⟨jv, hj⟩ ⟨cv, hc⟩).natAbs) ≤ 2 * K + 3 := by
      unfold IntSub.alloc; exact Nat.add_le_add_right (max_le (by omega) hlprod) 3
    have hcellA : cellAlloc K = 4 * K + 5 := rfl
    wram_call (IntMul.exec hw (y₁.comap (natBank (k := 36) (n := 70) (by norm_num)))
      (z₁ := qv) (z₂ := M ⟨jv, hj⟩ ⟨cv, hc⟩) (f := Fy)
      (by show y₁.regs mBeta = radix w; subst hy₁; wram_simp [hybeta])
      (by show y₁.regs mFrontier = Fy; subst hy₁; wram_simp [hFy])
      (by show IntAt w y₁.mem (y₁.regs mPa) qv Fy; rw [em₁]; subst hy₁; wram_simp [hPq]
          exact hq.2)
      (by show IntAt w y₁.mem (y₁.regs mPb) _ Fy; subst hy₁; wram_simp
          exact hint hMjc)
      (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hint₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
    obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs mFrontier = F := ⟨_, rfl⟩
    replace hres₂ : y₂.regs mRes = Fy := hres₂
    replace hint₂ : IntAt w y₂.mem Fy (qv * M ⟨jv, hj⟩ ⟨cv, hc⟩) F₂ := hF₂ ▸ hint₂
    replace hhi₂ : F₂ ≤ Fy + IntMul.alloc (digitLen w qv.natAbs)
        (digitLen w (M ⟨jv, hj⟩ ⟨cv, hc⟩).natAbs) := hF₂ ▸ hhi₂
    have hm₂ : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
    have g₂ : ∀ q : Fin 70, 45 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
      hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
    have k₂ : y₂.regs rowi = pM + 2 + i * n ∧ y₂.regs cc = cv ∧ y₂.regs beta = radix w := by
      refine ⟨?_, ?_, ?_⟩ <;> (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hyrowi, hcv, hybeta])
    obtain ⟨k₂rowi, k₂cc, k₂beta⟩ := k₂
    have hrd₂' : y₂.mem (pM + 2 + i * n + cv) = Pic := by rw [hm₂ _ (by omega), hrd₂]
    have hFyF₂ : Fy ≤ F₂ := by have := hint₂.lt; omega
    have hfitS : Fits w (F₂ + IntSub.alloc (digitLen w (M ⟨i, hi⟩ ⟨cv, hc⟩).natAbs)
        (digitLen w (qv * M ⟨jv, hj⟩ ⟨cv, hc⟩).natAbs)) := hfit.of_le (by omega)
    have hMic₂ : IntAt w y₂.mem Pic (M ⟨i, hi⟩ ⟨cv, hc⟩) F₂ :=
      (hMic.mono_mem fun a ha => by rw [hm₂ a (by omega), hyM a ha]).mono (by omega)
    wram_exec [hres₂, hF₂, k₂rowi, k₂cc, hrd₂', k₂beta]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have a₁ : y₃.regs sBeta = radix w := by subst hy₃; wram_simp [k₂beta]
    have a₂ : y₃.regs sFrontier = F₂ := by subst hy₃; wram_simp
    have a₃ : IntAt w y₃.mem (y₃.regs sPa) (M ⟨i, hi⟩ ⟨cv, hc⟩) F₂ := by
      rw [em₃]; subst hy₃; wram_simp; exact hMic₂
    have a₄ : IntAt w y₃.mem (y₃.regs sPb) (qv * M ⟨jv, hj⟩ ⟨cv, hc⟩) F₂ := by
      rw [em₃]; subst hy₃; wram_simp; exact hint₂
    wram_call (IntSub.exec hw (y₃.comap (natBank (k := 30) (n := 70) (by norm_num)))
      (z₁ := M ⟨i, hi⟩ ⟨cv, hc⟩) (z₂ := qv * M ⟨jv, hj⟩ ⟨cv, hc⟩) (f := F₂) a₁ a₂ a₃ a₄ hfitS)
      renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hint₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
    obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs sFrontier = F := ⟨_, rfl⟩
    replace hres₄ : y₄.regs sRes = F₂ := hres₄
    replace hint₄ : IntAt w y₄.mem F₂ (M ⟨i, hi⟩ ⟨cv, hc⟩ - qv * M ⟨jv, hj⟩ ⟨cv, hc⟩) F₄ :=
      hF₄ ▸ hint₄
    replace hhi₄ : F₄ ≤ F₂ + IntSub.alloc (digitLen w (M ⟨i, hi⟩ ⟨cv, hc⟩).natAbs)
        (digitLen w (qv * M ⟨jv, hj⟩ ⟨cv, hc⟩).natAbs) := hF₄ ▸ hhi₄
    have hm₄ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
    have g₄ : ∀ q : Fin 70, 45 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
      hout₄ q (natBank_ne _ (le_trans (by norm_num) hq))
    have hF₂F₄ : F₂ ≤ F₄ := by have := hint₄.lt; omega
    have hFyF₂ : Fy ≤ F₂ := by have := hint₂.lt; omega
    have hallocs : F₄ ≤ Fy + cellAlloc K := by omega
    have hthru : ∀ q : Fin 70, 45 ≤ q.val → q ≠ addr → q ≠ pjc → q ≠ pprod → q ≠ pic →
        q ≠ frontier → y₄.regs q = y.regs q := by
      intro q hq b₁ b₂ b₃ b₄ b₅
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃⟩ := bank_ne hq
      rw [g₄ q hq]; subst hy₃; wram_simp
      rw [g₂ q hq]; subst hy₁; wram_simp
    wram_exec [hres₄, hF₄]
    refine WP.name fun y₅ hy₅ => ?_
    have hy₅fz : Frozen x₀ y₅ := by
      intro q hq hS
      have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃⟩ := hS'
      subst hy₅
      wram_simp
      rw [hthru q hq b₁₁ b₇ b₈ b₉ b₁₃]
      exact hfz q hq hS
    have k₅ : y₅.regs ii = i ∧ y₅.regs rowi = pM + 2 + i * n ∧ y₅.regs nrowi = f + 2 + i * n ∧
        y₅.regs cc = cv ∧ y₅.regs one = 1 ∧ y₅.regs v = F₂ ∧ y₅.regs pq = Pq ∧
        y₅.regs frontier = F₄ := by
      subst hy₅
      refine ⟨?_, ?_, ?_, ?_, ?_, by wram_simp, ?_, by wram_simp⟩ <;> wram_simp <;>
        rw [hthru _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exacts [hyi, hyrowi, hynrowi, hcv, hyone, hPq]
    obtain ⟨k₅ii, k₅rowi, k₅nrowi, k₅cc, k₅one, k₅v, k₅pq, k₅fr⟩ := k₅
    have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
    have hm₅ : ∀ a < Fy, y₅.mem a = y.mem a := fun a ha => by
      rw [em₅, hm₄ a (by omega), hm₂ a ha]
    have hval : hnfReduceStep id M ⟨jv, hj⟩ ⟨i, hi⟩ ⟨cv, hc⟩ =
        M ⟨i, hi⟩ ⟨cv, hc⟩ - qv * M ⟨jv, hj⟩ ⟨cv, hc⟩ := by
      rw [hnfReduceStep_lt M hj ⟨i, hi⟩ ⟨cv, hc⟩ hij]
    obtain ⟨z, hz, hzI, hzc⟩ := hsto y₅ hy₅fz k₅ii k₅rowi k₅nrowi k₅cc k₅one F₂ k₅v
      (fun _ => by
        rw [k₅pq, k₅fr]
        exact (hq.mono_mem fun a ha => hm₅ a ha).mono (by omega))
      (by rw [k₅fr]; omega) (by rw [k₅fr]; omega)
      (fun a ha => by rw [hm₅ a (by omega), hyM a ha])
      (by rw [hm₅ f (by omega), hyf]) (by rw [hm₅ (f + 1) (by omega), hyf1])
      (fun i' c' hc' hlex => by
        rw [k₅fr]
        refine (hdone i' c' hc' hlex).of_mem ?_ (by omega) hm₅
        rcases hlex with h | ⟨rfl, h⟩
        · have := rowMajor_lt (show i' < n by omega) hc'; omega
        · have := rowMajor_lt hi (show c' < n by omega); omega)
      (Or.inr ⟨hij, fun _ _ => by
        rw [k₅fr, hval, em₅]
        exact ⟨by omega, hint₄⟩⟩)
    refine WP.of_execWithin hz ⟨?_, hzI, hzc⟩
    unfold cellTime IntSub.time IntMul.time at *
    have e₁ := Nat.mul_le_mul hlq hljc
    have e₂ : 13 * digitLen w qv.natAbs * digitLen w (M ⟨jv, hj⟩ ⟨cv, hc⟩).natAbs ≤ 13 * K * K := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ e₁
    omega
  · -- a kept row: the old pointer
    obtain ⟨Pic, hPic⟩ : ∃ P, M₀ (pM + 2 + (i * n + cv)) = P := ⟨_, rfl⟩
    have hrd₂ : y.mem (pM + 2 + i * n + cv) = Pic := by
      rw [hyM _ (by omega), Nat.add_assoc, hPic]
    wram_exec [hyi, hyjj, hij, hyrowi, hcv, hrd₂]
    refine WP.name fun y₁ hy₁ => ?_
    obtain ⟨z, hz, hzI, hzc⟩ := hsto y₁
      (fun q hq hS => by
        have hS' := hS
        simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
        obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃⟩ := hS'
        subst hy₁; wram_simp; exact hfz q hq hS)
      (by subst hy₁; wram_simp [hyi]) (by subst hy₁; wram_simp [hyrowi])
      (by subst hy₁; wram_simp [hynrowi]) (by subst hy₁; wram_simp [hcv])
      (by subst hy₁; wram_simp [hyone]) Pic (by subst hy₁; wram_simp)
      (fun h => absurd h hij) (by subst hy₁; wram_simp [hFy]; omega)
      (by subst hy₁; wram_simp [hFy]; omega) (fun a ha => by subst hy₁; wram_simp; exact hyM a ha)
      (by subst hy₁; wram_simp; exact hyf) (by subst hy₁; wram_simp; exact hyf1)
      (fun i' c' hc' hlex => by subst hy₁; wram_simp [hFy]; exact hdone i' c' hc' hlex)
      (Or.inl ⟨by omega, hPic.symm⟩)
    refine WP.of_execWithin hz ⟨by unfold cellTime; omega, hzI, hzc⟩

/-! #### One row -/

private theorem row_step {w : ℕ} (hw : 2 ≤ w) {n jv pM f F₀ R : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hj : jv < n) (hF₀ : F₀ = f + 2 + n * n)
    (hdiag : M ⟨jv, hj⟩ ⟨jv, hj⟩ ≠ 0) {M₀ : ℕ → ℕ} {x₀ : Data 70}
    (hM : IntMatTableAt w M₀ pM M f) (hR : ∀ a b, (M a b).natAbs ≤ R)
    (hx₀nn : x₀.regs nn = n) (hx₀jj : x₀.regs jj = jv) (hx₀rowj : x₀.regs rowj = pM + 2 + jv * n)
    (hx₀pjj : x₀.regs pjj = M₀ (pM + 2 + (jv * n + jv)))
    (hx₀base : x₀.regs base = pM + 2) (hx₀nbase : x₀.regs nbase = f + 2)
    (hx₀beta : x₀.regs beta = radix w) (hx₀half : x₀.regs half = w / 2) (hx₀one : x₀.regs one = 1)
    (hfit : Fits w (F₀ + n * rowAlloc n (Nat.log 2 R + 1))) (y : Data 70)
    (hy : RowsInv w n jv pM f F₀ (rowAlloc n (Nat.log 2 R + 1)) (hnfReduceStep id M ⟨jv, hj⟩) M₀ x₀
      (y.regs ii) y) (hi : y.regs ii < n) :
    ∃ z, ExecWithin w rowBody y z (rowTime n (Nat.log 2 R + 1)) ∧
      RowsInv w n jv pM f F₀ (rowAlloc n (Nat.log 2 R + 1)) (hnfReduceStep id M ⟨jv, hj⟩) M₀ x₀
        (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 R + 1 = K := ⟨_, rfl⟩
  have hfit' := hfit
  rw [hK] at hfit hy ⊢
  obtain ⟨hfz, hF₀y, hyF, hyM, hyf, hyf1, hdone⟩ := hy
  obtain ⟨iv, hiv⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hiv] at hi hyF hdone ⊢
  have hynn : y.regs nn = n := (hfz nn (by decide) (by decide)).trans hx₀nn
  have hyjj : y.regs jj = jv := (hfz jj (by decide) (by decide)).trans hx₀jj
  have hyrowj : y.regs rowj = pM + 2 + jv * n := (hfz rowj (by decide) (by decide)).trans hx₀rowj
  have hypjj : y.regs pjj = M₀ (pM + 2 + (jv * n + jv)) :=
    (hfz pjj (by decide) (by decide)).trans hx₀pjj
  have hybase : y.regs base = pM + 2 := (hfz base (by decide) (by decide)).trans hx₀base
  have hynbase : y.regs nbase = f + 2 := (hfz nbase (by decide) (by decide)).trans hx₀nbase
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF hdone
  obtain ⟨hMsz, -, -, hMcell⟩ := intMatTableAt_iff.1 hM
  have hRA : rowAlloc n K = n * cellAlloc K + quotAlloc K := rfl
  have hnext : (iv + 1) * rowAlloc n K ≤ n * rowAlloc n K := Nat.mul_le_mul_right _ (by omega)
  have hstepA : (iv + 1) * rowAlloc n K = iv * rowAlloc n K + rowAlloc n K := by ring
  have hrowle : iv * n + n ≤ n * n := by
    have := Nat.mul_le_mul_right n (show iv + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this; exact this
  have hf₁ : Fits w (iv * n) := hfit.of_le (by omega)
  have hf₂ : Fits w (pM + 2 + iv * n) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 2 + iv * n) := hfit.of_le (by omega)
  have hf₄ : Fits w (iv + 1) := hfit.of_le (by omega)
  -- the inner loop, from a state with the row registers set and `pq` holding the quotient
  have hloop : ∀ y₁ : Data 70, Frozen x₀ y₁ → y₁.regs ii = iv →
      y₁.regs rowi = pM + 2 + iv * n → y₁.regs nrowi = f + 2 + iv * n → y₁.regs cc = 0 →
      (iv < jv → IntAbove w y₁.mem (y₁.regs pq)
        (M ⟨iv, hi⟩ ⟨jv, hj⟩ / M ⟨jv, hj⟩ ⟨jv, hj⟩) F₀ (y₁.regs frontier)) →
      F₀ ≤ y₁.regs frontier → y₁.regs frontier ≤ F₀ + iv * rowAlloc n K + quotAlloc K →
      (∀ a < f, y₁.mem a = M₀ a) → y₁.mem f = n → y₁.mem (f + 1) = n →
      (∀ i' < iv, ∀ c' < n, CellDone w n jv pM f F₀ (hnfReduceStep id M ⟨jv, hj⟩) M₀ y₁.mem
        (y₁.regs frontier) i' c') →
      ∃ z, ExecWithin w rowLoop y₁ z (n * (cellTime K + 2) + 2) ∧
        RowsInv w n jv pM f F₀ (rowAlloc n K) (hnfReduceStep id M ⟨jv, hj⟩) M₀ x₀ (iv + 1)
          (z.set ii (iv + 1)) ∧ z.regs ii = iv ∧ z.regs one = 1 := by
    intro y₁ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
    have hI : RowInv w n jv pM f F₀ (rowAlloc n K) (quotAlloc K) (cellAlloc K) iv
        (hnfReduceStep id M ⟨jv, hj⟩) (M ⟨iv, hi⟩ ⟨jv, hj⟩ / M ⟨jv, hj⟩ ⟨jv, hj⟩) M₀ x₀
        (y₁.regs cc) y₁ := by
      rw [h₅]
      refine ⟨h₁, h₂, h₃, h₄, h₆, h₇, by omega, h₉, h₁₀, h₁₁, fun i' c' hc' hlex => ?_⟩
      rcases hlex with h | ⟨-, h⟩
      · exact h₁₂ i' h c' hc'
      · omega
    obtain ⟨z, hz, hzI, -⟩ := ExecWithin.loop_count (index := cc) (limit := nn) (N := n)
      (T := cellTime K) (body := cellBody)
      (fun c y => RowInv w n jv pM f F₀ (rowAlloc n K) (quotAlloc K) (cellAlloc K) iv
        (hnfReduceStep id M ⟨jv, hj⟩) (M ⟨iv, hi⟩ ⟨jv, hj⟩ / M ⟨jv, hj⟩ ⟨jv, hj⟩) M₀ x₀ c y)
      (fun y hy => (hy.1 nn (by decide) (by decide)).trans hx₀nn)
      (fun y hy hc => by
        have := cell_step hw (R := R) hj hi hF₀ hM hR hx₀nn hx₀jj hx₀rowj hx₀beta hx₀one
          (RA := rowAlloc n K) (QA := quotAlloc K) (by rw [hK]; exact hfit.of_le (by omega)) y
          (by rw [hK]; exact hy) hc
        rw [hK] at this
        exact this) (by omega) hI
    rw [h₅, Nat.sub_zero] at hz
    obtain ⟨hzfz, hzi, -, -, -, hzF₀, hzF, hzM, hzf, hzf1, hzdone⟩ := hzI
    have hzone : z.regs one = 1 := (hzfz one (by decide) (by decide)).trans hx₀one
    refine ⟨z, hz, ⟨fun q hq hS => ?_, by wram_simp; exact hzF₀, by wram_simp; omega,
      fun a ha => by wram_simp; exact hzM a ha, by wram_simp; exact hzf, by wram_simp; exact hzf1,
      fun i' hi' c' hc' => ?_⟩, hzi, hzone⟩
    · have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hS'
      wram_simp
      exact hzfz q hq hS
    · wram_simp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | rfl
      · exact hzdone i' c' hc' (Or.inl h)
      · exact hzdone i' c' hc' (Or.inr ⟨rfl, hc'⟩)
  unfold rowBody quot rowTime
  have hfrz : ∀ y₁ : Data 70, (∀ q : Fin 70, 45 ≤ q.val → q ∉ loopRegs → y₁.regs q = y.regs q) →
      Frozen x₀ y₁ := fun y₁ h q hq hS => (h q hq hS).trans (hfz q hq hS)
  by_cases hij : iv < jv
  · obtain ⟨Pij, hPij⟩ : ∃ P, M₀ (pM + 2 + (iv * n + jv)) = P := ⟨_, rfl⟩
    have hrd : y.mem (pM + 2 + iv * n + jv) = Pij := by
      rw [hyM _ (by omega), Nat.add_assoc, hPij]
    have hf₅ : Fits w (pM + 2 + iv * n + jv) := hfit.of_le (by omega)
    wram_exec [hiv, hynn, hybase, hynbase, hyjj, hij, hrd, hypjj, hybeta, hyhalf, hFy]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    have hMij := hMcell ⟨iv, hi⟩ ⟨jv, hj⟩
    have hMjj := hMcell ⟨jv, hj⟩ ⟨jv, hj⟩
    rw [hPij] at hMij
    have hint : ∀ {P : ℕ} {z : ℤ}, IntAt w M₀ P z f → IntAt w y₁.mem P z Fy :=
      fun h => (h.mono_mem fun a ha => by rw [em₁, hyM a ha]).mono (by omega)
    have hnb : Nat.log 2 (M ⟨iv, hi⟩ ⟨jv, hj⟩).natAbs + 1 ≤ K := by
      rw [← hK]; exact Nat.succ_le_succ (Nat.log_mono_right (hR _ _))
    have hla := digitLen_le_K hw (hR ⟨iv, hi⟩ ⟨jv, hj⟩)
    have hlb := digitLen_le_K hw (hR ⟨jv, hj⟩ ⟨jv, hj⟩)
    rw [hK] at hla hlb
    have hdivA : IntDiv.alloc (Nat.log 2 (M ⟨iv, hi⟩ ⟨jv, hj⟩).natAbs + 1)
        (digitLen w (M ⟨iv, hi⟩ ⟨jv, hj⟩).natAbs) (digitLen w (M ⟨jv, hj⟩ ⟨jv, hj⟩).natAbs) ≤
        quotAlloc K := by
      unfold IntDiv.alloc quotAlloc
      have := Nat.mul_le_mul hnb (show digitLen w (M ⟨iv, hi⟩ ⟨jv, hj⟩).natAbs +
        2 * digitLen w (M ⟨jv, hj⟩ ⟨jv, hj⟩).natAbs + 6 ≤ 3 * K + 6 by omega)
      omega
    have hdivT : IntDiv.time (Nat.log 2 (M ⟨iv, hi⟩ ⟨jv, hj⟩).natAbs + 1)
        (digitLen w (M ⟨iv, hi⟩ ⟨jv, hj⟩).natAbs) (digitLen w (M ⟨jv, hj⟩ ⟨jv, hj⟩).natAbs) + 9 ≤
        quotTime K := by
      unfold IntDiv.time quotTime
      have := Nat.mul_le_mul hnb (show 70 * (digitLen w (M ⟨iv, hi⟩ ⟨jv, hj⟩).natAbs +
        digitLen w (M ⟨jv, hj⟩ ⟨jv, hj⟩).natAbs) + 160 ≤ 140 * K + 160 by omega)
      omega
    have hQA : quotAlloc K ≤ rowAlloc n K := by rw [hRA]; omega
    wram_call (IntDiv.exec hw (y₁.comap (natBank (k := 45) (n := 70) (by norm_num)))
      (z := M ⟨iv, hi⟩ ⟨jv, hj⟩) (d := M ⟨jv, hj⟩ ⟨jv, hj⟩) (f := Fy)
      (by show y₁.regs dBeta = radix w; subst hy₁; wram_simp [hybeta])
      (by show y₁.regs dHalf = w / 2; subst hy₁; wram_simp [hyhalf])
      (by show y₁.regs dFrontier = Fy; subst hy₁; wram_simp [hFy])
      (by show IntAt w y₁.mem (y₁.regs dPa) _ Fy; subst hy₁; wram_simp; exact hint hMij)
      (by show IntAt w y₁.mem (y₁.regs dPb) _ Fy; subst hy₁; wram_simp [hypjj]; exact hint hMjj)
      hdiag (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hr₂, hR₂, hQ₂, hF₂, hm₂, -, -, -, -⟩, hout₂⟩
    obtain ⟨Pq, hPq⟩ : ∃ P, y₂.regs dResq = P := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂e⟩ : ∃ F, y₂.regs dFrontier = F := ⟨_, rfl⟩
    replace hr₂ : Fy ≤ y₂.regs dResr := hr₂
    replace hR₂ : IntAt w y₂.mem (y₂.regs dResr) _ Pq := hPq ▸ hR₂
    replace hQ₂ : IntAt w y₂.mem Pq (M ⟨iv, hi⟩ ⟨jv, hj⟩ / M ⟨jv, hj⟩ ⟨jv, hj⟩) F₂ :=
      hPq ▸ hF₂e ▸ hQ₂
    replace hF₂ : F₂ ≤ Fy + IntDiv.alloc (Nat.log 2 (M ⟨iv, hi⟩ ⟨jv, hj⟩).natAbs + 1)
        (digitLen w (M ⟨iv, hi⟩ ⟨jv, hj⟩).natAbs) (digitLen w (M ⟨jv, hj⟩ ⟨jv, hj⟩).natAbs) :=
      hF₂e ▸ hF₂
    have hPqF : Fy < Pq := by have := hR₂.lt; omega
    have hFPq : Pq < F₂ := hQ₂.lt
    have g₂ : ∀ q : Fin 70, 45 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
      hout₂ q (natBank_ne _ hq)
    have hm₂' : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
    wram_exec [hPq, hF₂e]
    refine WP.name fun y₃ hy₃ => ?_
    have hy₃r : ∀ q : Fin 70, 45 ≤ q.val → q ∉ loopRegs → y₃.regs q = y.regs q := by
      intro q hq hS
      have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃⟩ := hS'
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃⟩ := bank_ne hq
      subst hy₃; wram_simp
      rw [g₂ q hq]; subst hy₁; wram_simp
    have k₃ : y₃.regs ii = iv ∧ y₃.regs rowi = pM + 2 + iv * n ∧ y₃.regs nrowi = f + 2 + iv * n ∧
        y₃.regs cc = 0 ∧ y₃.regs pq = Pq ∧ y₃.regs frontier = F₂ := by
      subst hy₃
      refine ⟨?_, ?_, ?_, by wram_simp, by wram_simp, by wram_simp⟩ <;> wram_simp <;>
        (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hiv, hybase, hynbase])
    obtain ⟨k₃ii, k₃rowi, k₃nrowi, k₃cc, k₃pq, k₃fr⟩ := k₃
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    have hm₃ : ∀ a < Fy, y₃.mem a = y.mem a := fun a ha => by rw [em₃, hm₂' a ha]
    wram_call (hloop y₃ (hfrz y₃ hy₃r) k₃ii k₃rowi k₃nrowi k₃cc
      (fun _ => by rw [k₃pq, k₃fr, em₃]; exact ⟨by omega, hQ₂⟩)
      (by rw [k₃fr]; omega) (by rw [k₃fr]; omega)
      (fun a ha => by rw [hm₃ a (by omega), hyM a ha])
      (by rw [hm₃ f (by omega), hyf]) (by rw [hm₃ (f + 1) (by omega), hyf1])
      (fun i' hi' c' hc' => by
        rw [k₃fr]
        refine (hdone i' hi' c' hc').of_mem ?_ (by omega) hm₃
        have := rowMajor_lt (show i' < n by omega) hc'
        omega)) with z ⟨hzI, hzi, hzone⟩
    wram_exec [hzi, hzone]
    refine ⟨hzI, by wram_simp⟩
  · wram_exec [hiv, hynn, hybase, hynbase, hyjj, hij]
    refine WP.name fun y₃ hy₃ => ?_
    have hy₃r : ∀ q : Fin 70, 45 ≤ q.val → q ∉ loopRegs → y₃.regs q = y.regs q := by
      intro q hq hS
      have hS' := hS
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
      obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃⟩ := hS'
      subst hy₃; wram_simp
    have k₃ : y₃.regs ii = iv ∧ y₃.regs rowi = pM + 2 + iv * n ∧ y₃.regs nrowi = f + 2 + iv * n ∧
        y₃.regs cc = 0 ∧ y₃.regs frontier = Fy := by
      subst hy₃
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hiv, hybase, hynbase, hFy]
    obtain ⟨k₃ii, k₃rowi, k₃nrowi, k₃cc, k₃fr⟩ := k₃
    have em₃ : y₃.mem = y.mem := by subst hy₃; rfl
    wram_call (hloop y₃ (hfrz y₃ hy₃r) k₃ii k₃rowi k₃nrowi k₃cc (fun h => absurd h hij)
      (by rw [k₃fr]; omega) (by rw [k₃fr]; omega)
      (fun a ha => by rw [em₃, hyM a ha]) (by rw [em₃, hyf]) (by rw [em₃, hyf1])
      (fun i' hi' c' hc' => by rw [k₃fr, em₃]; exact hdone i' hi' c' hc')) with z ⟨hzI, hzi, hzone⟩
    wram_exec [hzi, hzone]
    refine ⟨hzI, by wram_simp⟩

/-! #### The step -/

/-- **One reduction step on the word RAM.** For an `n × n` integer matrix `M` at `pm`
(`IntMatTableAt`) below the frontier `f`, a step `j < n` in `jj` with `M j j ≠ 0`, and entries of
`M` at most `R` in absolute value, the program writes the table of `hnfReduceStep id M j` at `f`
(rows `i < j` lose `⌊M i j / M j j⌋` times row `j`; the other rows share the old integers), leaves
`f` in `res`, within `time n K` instructions and `alloc n K` cells for `K = log₂ R + 1`. Memory
below `f` and the registers `beta`, `half`, `pm`, `jj` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 70) {n jv R f : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hj : jv < n) (hdiag : M ⟨jv, hj⟩ ⟨jv, hj⟩ ≠ 0) (hR : ∀ a b, (M a b).natAbs ≤ R)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hjj : x.regs jj = jv) (hM : IntMatTableAt w x.mem (x.regs pm) M f)
    (hfit : Fits w (f + alloc n (Nat.log 2 R + 1))) :
    ∃ y, ExecWithin w program x y (time n (Nat.log 2 R + 1)) ∧ y.regs res = f ∧
      IntMatTableAt w y.mem f (hnfReduceStep id M ⟨jv, hj⟩) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n (Nat.log 2 R + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pm = x.regs pm ∧ y.regs jj = jv := by
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  rw [hpM] at hM ⊢
  obtain ⟨hMsz, hMr, hMc, hMcell⟩ := intMatTableAt_iff.1 hM
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 R + 1 = K := ⟨_, rfl⟩
  have hfit' := hfit
  rw [hK] at hfit ⊢
  unfold alloc at hfit ⊢
  have hjidx := rowMajor_lt hj hj
  have hjrow : jv * n + n ≤ n * n := by
    have := Nat.mul_le_mul_right n (show jv + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this; exact this
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hf₁ : Fits w (pM + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (n * n) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 2 + n * n) := hfit.of_le (by omega)
  have hf₆ : Fits w (jv * n) := hfit.of_le (by omega)
  have hf₇ : Fits w (pM + 2 + jv * n) := hfit.of_le (by omega)
  have hf₈ : Fits w (pM + 2 + jv * n + jv) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpM, hMr, hf, hjj]
  refine WP.name fun x₀ hx₀ => ?_
  have hm₀ : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have e : x₀.regs nn = n ∧ x₀.regs jj = jv ∧ x₀.regs rowj = pM + 2 + jv * n ∧
      x₀.regs pjj = x.mem (pM + 2 + (jv * n + jv)) ∧ x₀.regs base = pM + 2 ∧
      x₀.regs nbase = f + 2 ∧ x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧
      x₀.regs one = 1 ∧ x₀.regs ii = 0 ∧ x₀.regs res = f ∧ x₀.regs frontier = f + 2 + n * n ∧
      x₀.regs pm = pM := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hpM, hMr, hf, hjj, hbeta, hhalf]
    rw [Nat.add_assoc]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃⟩ := e
  have hM₀ : IntMatTableAt w x₀.mem pM M f := hM.mono_mem hm₀
  have hI : RowsInv w n jv pM f (f + 2 + n * n) (rowAlloc n K) (hnfReduceStep id M ⟨jv, hj⟩)
      x₀.mem x₀ (x₀.regs ii) x₀ := by
    rw [e₁₀]
    refine ⟨fun _ _ _ => rfl, by rw [e₁₂], by rw [e₁₂]; omega, fun _ _ => rfl, ?_, ?_,
      fun i' hi' => absurd hi' (by omega)⟩
    · subst hx₀; wram_simp
    · subst hx₀; wram_simp
  have e₄' : x₀.regs pjj = x₀.mem (pM + 2 + (jv * n + jv)) := by rw [e₄, hm₀ _ (by omega)]
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := n)
    (T := rowTime n K) (body := rowBody)
    (fun i y => RowsInv w n jv pM f (f + 2 + n * n) (rowAlloc n K) (hnfReduceStep id M ⟨jv, hj⟩)
      x₀.mem x₀ i y)
    (fun y hy => (hy.1 nn (by decide) (by decide)).trans e₁)
    (fun y hy hi => by
      have := row_step hw (R := R) hj rfl hdiag hM₀ hR e₁ e₂ e₃ e₄' e₅ e₆ e₇ e₈ e₉
        (by rw [hK]; exact hfit.of_le (by omega)) y (by rw [hK]; exact hy) hi
      rw [hK] at this
      exact this) (by omega) hI
  rw [e₁₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hyfz, hyF₀, hyF, hyM, hyf, hyf1, hydone⟩ := hyI
  have k : y.regs res = f ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pm = pM ∧
      y.regs jj = jv := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hyfz _ (by decide) (by decide)]
    exacts [e₁₁, e₇, e₈, e₁₃, e₂]
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := k
  refine ⟨by unfold time; omega, k₁, ?_, by omega, by omega, fun a ha => by
    rw [hyM a ha, hm₀ a ha], k₂, k₃, k₄, k₅⟩
  refine intMatTableAt_iff.2 ⟨by omega, hyf, hyf1, fun i c => ?_⟩
  rcases hydone i i.2 c c.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hic := rowMajor_lt i.2 c.2
    rw [h₂, hnfReduceStep_ge M hj i c h₁, hm₀ _ (by omega)]
    exact (((hMcell i c).mono_mem hm₀).mono_mem hyM).mono (by omega)
  · exact (h₂ i.2 c.2).2

/-- `HNFRedStep.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 70 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n jv R f : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hj : jv < n)
    (hdiag : M ⟨jv, hj⟩ ⟨jv, hj⟩ ≠ 0) (hR : ∀ a b, (M a b).natAbs ≤ R)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hjj : x.regs (g jj) = jv)
    (hM : IntMatTableAt w x.mem (x.regs (g pm)) M f)
    (hfit : Fits w (f + alloc n (Nat.log 2 R + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time n (Nat.log 2 R + 1)) ∧ y.regs (g res) = f ∧
      IntMatTableAt w y.mem f (hnfReduceStep id M ⟨jv, hj⟩) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc n (Nat.log 2 R + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pm) = x.regs (g pm) ∧ y.regs (g jj) = jv ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hj hdiag hR hbeta hhalf hf hjj hM hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end HNFRedStep

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix

/-! ### The reduction above the pivots on the word RAM -/

namespace HNFRedLoop

/-- The table of `HNFRedStep` (bank register `HNFRedStep.pm`). -/
abbrev rPm : Fin 79 := 45
/-- The step of `HNFRedStep` (bank register `HNFRedStep.jj`). -/
abbrev rJj : Fin 79 := 46
/-- The radix of `HNFRedStep` (bank register `HNFRedStep.beta`). -/
abbrev rBeta : Fin 79 := 47
/-- The half width of `HNFRedStep` (bank register `HNFRedStep.half`). -/
abbrev rHalf : Fin 79 := 48
/-- The frontier of `HNFRedStep` (bank register `HNFRedStep.frontier`). -/
abbrev rFrontier : Fin 79 := 49
/-- The result of `HNFRedStep` (bank register `HNFRedStep.res`). -/
abbrev rRes : Fin 79 := 50
/-- Input: the address of the table of `M` (preserved). -/
abbrev pm : Fin 79 := 70
/-- The radix (preserved). -/
abbrev beta : Fin 79 := 71
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 79 := 72
/-- The frontier. -/
abbrev frontier : Fin 79 := 73
/-- Output: the address of the table of the reduced matrix. -/
abbrev res : Fin 79 := 74
/-- The dimension `n`. -/
abbrev nn : Fin 79 := 75
/-- The step counter `j`. -/
abbrev jj : Fin 79 := 76
/-- The address of the current table. -/
abbrev cur : Fin 79 := 77
/-- Constant one. -/
abbrev one : Fin 79 := 78

/-- One step: `HNFRedStep` on the current table and the step `j`. -/
def body : Code .standard 79 := ram[
  rPm ← cur; rJj ← jj; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪HNFRedStep.program.rename (natBank (by norm_num))⟫;
  cur ← rRes; frontier ← rFrontier; jj ← jj + one ]

/-- The loop over the steps. -/
def loop : Code .standard 79 := .loop (.lt jj nn) body

/-- **The reduction above the pivots** `hnfReduce id M` (`hnfReduceRows id M n`): the steps
`j = 0, …, n - 1`, each on the table of the previous one. -/
def program : Code .standard 79 := ram[ one ← #1; nn ← *pm; cur ← pm; jj ← #0; ⟪loop⟫; res ← cur ]

/-- The instruction bound, for an `n × n` matrix whose stages have entries of bit length at most
`K`. -/
def time (n K : ℕ) : ℕ := n * (HNFRedStep.time n K + 10) + 10

/-- The cells allocated at the frontier. -/
def alloc (n K : ℕ) : ℕ := n * HNFRedStep.alloc n K

/-- The invariant of the loop: after `s` steps, `cur` holds the table of `hnfReduceUpTo id M s`. -/
def LoopInv (w n R f pM : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (M₀ : ℕ → ℕ) (s : ℕ) (y : Data 79) :
    Prop :=
  IntMatTableAt w y.mem (y.regs cur) (hnfReduceUpTo id M s) (y.regs frontier) ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + s * HNFRedStep.alloc n (Nat.log 2 R + 1) ∧
    (∀ a < f, y.mem a = M₀ a) ∧ y.regs nn = n ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs one = 1 ∧ y.regs pm = pM

private theorem body_step {w : ℕ} (hw : 2 ≤ w) {n R f pM : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {M₀ : ℕ → ℕ} (hdiag : ∀ j, M j j ≠ 0)
    (hR : ∀ s ≤ n, ∀ a b, (hnfReduceUpTo id M s a b).natAbs ≤ R)
    (hfit : Fits w (f + n * HNFRedStep.alloc n (Nat.log 2 R + 1))) (y : Data 79)
    (hy : LoopInv w n R f pM M M₀ (y.regs jj) y) (hj : y.regs jj < n) :
    ∃ z, ExecWithin w body y z (HNFRedStep.time n (Nat.log 2 R + 1) + 8) ∧
      LoopInv w n R f pM M M₀ (y.regs jj + 1) z ∧ z.regs jj = y.regs jj + 1 := by
  obtain ⟨hcur, hF₁, hF₂, hM, hnn, hβ, hh, hone, hpm⟩ := hy
  obtain ⟨sv, hsv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hsv] at hcur hF₂ hj ⊢
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hcur hF₁ hF₂
  obtain ⟨Q, hQ⟩ : ∃ q, y.regs cur = q := ⟨_, rfl⟩
  rw [hQ] at hcur
  have hnext : (sv + 1) * HNFRedStep.alloc n (Nat.log 2 R + 1) ≤
      n * HNFRedStep.alloc n (Nat.log 2 R + 1) := Nat.mul_le_mul_right _ (by omega)
  have hstepE : (sv + 1) * HNFRedStep.alloc n (Nat.log 2 R + 1) =
      sv * HNFRedStep.alloc n (Nat.log 2 R + 1) + HNFRedStep.alloc n (Nat.log 2 R + 1) := by ring
  have hf₁ : Fits w (sv + 1) := hfit.of_le (by
    have : sv + 1 ≤ n := hj
    have : n ≤ n * HNFRedStep.alloc n (Nat.log 2 R + 1) :=
      Nat.le_mul_of_pos_right _ (by unfold HNFRedStep.alloc; omega)
    omega)
  have hdiag' : hnfReduceUpTo id M sv ⟨sv, hj⟩ ⟨sv, hj⟩ ≠ 0 := by
    rw [hnfReduceUpTo_apply_of_le id M sv (i := ⟨sv, hj⟩) le_rfl]
    exact hdiag _
  unfold body
  wram_exec [hQ, hsv, hβ, hh, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (HNFRedStep.exec hw (y₁.comap (natBank (k := 70) (n := 79) (by norm_num)))
    (n := n) (jv := sv) (R := R) (f := Fy) (M := hnfReduceUpTo id M sv) hj hdiag'
    (hR sv hj.le)
    (by show y₁.regs rBeta = radix w; subst hy₁; wram_simp [hβ])
    (by show y₁.regs rHalf = w / 2; subst hy₁; wram_simp [hh])
    (by show y₁.regs rFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show y₁.regs rJj = sv; subst hy₁; wram_simp [hsv])
    (by show IntMatTableAt w y₁.mem (y₁.regs rPm) _ Fy; rw [em]; subst hy₁; wram_simp [hQ]
        exact hcur)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hmat₂, hF₂₁, hF₂₂, hm₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F, y₂.regs rFrontier = F := ⟨_, rfl⟩
  replace hres₂ : y₂.regs rRes = Fy := hres₂
  replace hmat₂ : IntMatTableAt w y₂.mem Fy (hnfReduceUpTo id M (sv + 1)) F₂ := by
    rw [hnfReduceUpTo_succ, dite_eq_left hj]
    exact hF₂e ▸ hmat₂
  replace hF₂₁ : Fy ≤ F₂ := hF₂e ▸ hF₂₁
  replace hF₂₂ : F₂ ≤ Fy + HNFRedStep.alloc n (Nat.log 2 R + 1) := hF₂e ▸ hF₂₂
  have g : ∀ q : Fin 79, 70 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₁ : y₂.regs jj = sv ∧ y₂.regs one = 1 ∧ y₂.regs nn = n ∧ y₂.regs beta = radix w ∧
      y₂.regs half = w / 2 ∧ y₂.regs pm = pM := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g _ (by decide)]; subst hy₁; wram_simp [hsv, hone, hnn, hβ, hh, hpm])
  obtain ⟨k₁jj, k₁one, k₁nn, k₁β, k₁h, k₁pm⟩ := k₁
  wram_exec [hres₂, hF₂e, k₁jj, k₁one]
  refine ⟨⟨by wram_simp; exact hmat₂, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hm₂ a (by omega), em, hM a ha], by wram_simp [k₁nn],
    by wram_simp [k₁β], by wram_simp [k₁h], by wram_simp [k₁one], by wram_simp [k₁pm]⟩,
    by wram_simp⟩

/-- **The reduction above the pivots on the word RAM.** For an `n × n` integer matrix `M` at `pm`
below the frontier `f` with nonzero diagonal, whose stages `hnfReduceUpTo id M s` (`s ≤ n`) have
entries at most `R` in absolute value, the program leaves in `res` the address of the table of
`hnfReduceUpTo id M n = hnfReduce id M`, within `time n K` instructions and `alloc n K` cells for
`K = log₂ R + 1`. Memory below `f` and the registers `pm`, `beta`, `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 79) {n R f : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hdiag : ∀ j, M j j ≠ 0) (hR : ∀ s ≤ n, ∀ a b, (hnfReduceUpTo id M s a b).natAbs ≤ R)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : IntMatTableAt w x.mem (x.regs pm) M f)
    (hfit : Fits w (f + alloc n (Nat.log 2 R + 1))) :
    ∃ y, ExecWithin w program x y (time n (Nat.log 2 R + 1)) ∧
      IntMatTableAt w y.mem (y.regs res) (hnfReduceUpTo id M n) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n (Nat.log 2 R + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pm = x.regs pm := by
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  rw [hpM] at hM ⊢
  have hMr : x.mem pM = n := (intMatTableAt_iff.1 hM).2.1
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hpM, hMr]
  refine WP.name fun x₀ hx₀ => ?_
  have hI : LoopInv w n R f pM M x.mem (x₀.regs jj) x₀ := by
    have hjj : x₀.regs jj = 0 := by subst hx₀; wram_simp
    rw [hjj]
    refine ⟨?_, by subst hx₀; wram_simp [hf]; omega, by subst hx₀; wram_simp [hf]; omega,
      fun a ha => by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hbeta],
      by subst hx₀; wram_simp [hhalf], by subst hx₀; wram_simp, by subst hx₀; wram_simp [hpM]⟩
    rw [hnfReduceUpTo_zero]
    subst hx₀; wram_simp [hpM, hf]
    exact hM
  have hjj₀ : x₀.regs jj = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := jj) (limit := nn) (N := n)
    (T := HNFRedStep.time n (Nat.log 2 R + 1) + 8) (body := body)
    (fun s y => LoopInv w n R f pM M x.mem s y) (fun y hy => hy.2.2.2.2.1)
    (fun y hy hj => body_step hw hdiag hR hfit y hy hj) (by omega) hI
  rw [hjj₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hcur, hF₁, hF₂, hM', -, hβ, hh, -, hpm⟩ := hyI
  have ht : n * (HNFRedStep.time n (Nat.log 2 R + 1) + 8 + 2) =
      n * (HNFRedStep.time n (Nat.log 2 R + 1) + 10) := rfl
  wram_exec
  refine ⟨by unfold time; omega, by wram_simp; exact hcur, by wram_simp; exact hF₁,
    by wram_simp; unfold alloc; omega, fun a ha => by wram_simp; exact hM' a ha,
    by wram_simp [hβ], by wram_simp [hh], by wram_simp [hpm]⟩

/-- `HNFRedLoop.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 79 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n R f : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hdiag : ∀ j, M j j ≠ 0)
    (hR : ∀ s ≤ n, ∀ a b, (hnfReduceUpTo id M s a b).natAbs ≤ R)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hM : IntMatTableAt w x.mem (x.regs (g pm)) M f)
    (hfit : Fits w (f + alloc n (Nat.log 2 R + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time n (Nat.log 2 R + 1)) ∧
      IntMatTableAt w y.mem (y.regs (g res)) (hnfReduceUpTo id M n) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc n (Nat.log 2 R + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pm) = x.regs (g pm) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hdiag hR hbeta hhalf hf hM hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end HNFRedLoop

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix

/-! ### The lift `H_P R` on the word RAM -/

namespace HNFLift

/-- The first factor of `IntMul` (bank register `IntMul.pa`). -/
abbrev mPa : Fin 88 := 25
/-- The second factor of `IntMul` (bank register `IntMul.pb`). -/
abbrev mPb : Fin 88 := 26
/-- The radix of `IntMul` (bank register `IntMul.beta`). -/
abbrev mBeta : Fin 88 := 27
/-- The frontier of `IntMul` (bank register `IntMul.frontier`). -/
abbrev mFrontier : Fin 88 := 28
/-- The result of `IntMul` (bank register `IntMul.res`). -/
abbrev mRes : Fin 88 := 29
/-- The first summand of `IntAdd` (bank register `IntAdd.pa`). -/
abbrev aPa : Fin 88 := 16
/-- The second summand of `IntAdd` (bank register `IntAdd.pb`). -/
abbrev aPb : Fin 88 := 17
/-- The radix of `IntAdd` (bank register `IntAdd.beta`). -/
abbrev aBeta : Fin 88 := 18
/-- The frontier of `IntAdd` (bank register `IntAdd.frontier`). -/
abbrev aFrontier : Fin 88 := 19
/-- The result of `IntAdd` (bank register `IntAdd.res`). -/
abbrev aRes : Fin 88 := 20
/-- The operand of `IntNeg` (bank register `IntNeg.pa`). -/
abbrev nPa : Fin 88 := 11
/-- The radix of `IntNeg` (bank register `IntNeg.beta`). -/
abbrev nBeta : Fin 88 := 12
/-- The frontier of `IntNeg` (bank register `IntNeg.frontier`). -/
abbrev nFrontier : Fin 88 := 13
/-- The result of `IntNeg` (bank register `IntNeg.res`). -/
abbrev nRes : Fin 88 := 14
/-- The numerator of `RatMake` (bank register `RatMake.pa`). -/
abbrev kPa : Fin 88 := 45
/-- The denominator of `RatMake` (bank register `RatMake.pb`). -/
abbrev kPb : Fin 88 := 46
/-- The radix of `RatMake` (bank register `RatMake.beta`). -/
abbrev kBeta : Fin 88 := 47
/-- The half width of `RatMake` (bank register `RatMake.half`). -/
abbrev kHalf : Fin 88 := 48
/-- The frontier of `RatMake` (bank register `RatMake.frontier`). -/
abbrev kFrontier : Fin 88 := 49
/-- The result of `RatMake` (bank register `RatMake.res`). -/
abbrev kRes : Fin 88 := 50
/-- Input: the address of the `k × k` table of `H_P` (preserved). -/
abbrev ph : Fin 88 := 57
/-- Input: the first pointer cell of the table of the elimination (preserved). -/
abbrev tbase : Fin 88 := 58
/-- Input: the number `N` of columns (preserved). -/
abbrev ncol : Fin 88 := 59
/-- Input: the address of the word array of pivot rows (preserved). -/
abbrev prow : Fin 88 := 60
/-- Input: the address of the pivot determinant `Δ` (preserved). -/
abbrev pdet : Fin 88 := 61
/-- The radix (preserved). -/
abbrev beta : Fin 88 := 62
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 88 := 63
/-- The frontier. -/
abbrev frontier : Fin 88 := 64
/-- Output: the address of the table of `H`. -/
abbrev res : Fin 88 := 65
/-- Constant one. -/
abbrev one : Fin 88 := 66
/-- Constant two. -/
abbrev two : Fin 88 := 67
/-- Constant zero. -/
abbrev zero : Fin 88 := 68
/-- The number `k` of rows. -/
abbrev kr : Fin 88 := 69
/-- The first pointer cell of the table of `H_P`. -/
abbrev hbase : Fin 88 := 70
/-- The address of the integer `0`. -/
abbrev pz : Fin 88 := 71
/-- The first pointer cell of the output table. -/
abbrev obase : Fin 88 := 72
/-- The sign cell of `Δ`. -/
abbrev sgn : Fin 88 := 73
/-- The address of the block of `|Δ|`. -/
abbrev dpos : Fin 88 := 74
/-- The row counter `i`. -/
abbrev ii : Fin 88 := 75
/-- The column counter `j`. -/
abbrev jj : Fin 88 := 76
/-- The summation counter `t`. -/
abbrev tt : Fin 88 := 77
/-- The first pointer cell of row `i` of `H_P`. -/
abbrev hrow : Fin 88 := 78
/-- The pointer to the partial sum. -/
abbrev acc : Fin 88 := 79
/-- Address scratch. -/
abbrev addr : Fin 88 := 80
/-- Scratch. -/
abbrev tmp : Fin 88 := 81
/-- The pointer to `H_P i t`. -/
abbrev phit : Fin 88 := 82
/-- The pointer to `E t j`. -/
abbrev pe : Fin 88 := 83
/-- The pointer to the product. -/
abbrev pprod : Fin 88 := 84
/-- The pivot row `t`. -/
abbrev rr : Fin 88 := 85
/-- The address of the rational made by `RatMake`. -/
abbrev rp : Fin 88 := 86
/-- The pointer to the numerator. -/
abbrev v : Fin 88 := 87

/-- One term of the dot product: `acc + H_P i t · E t j` (`IntMul`, `IntAdd`). -/
def dotBody : Code .standard 88 := ram[
  addr ← hrow + tt; phit ← *addr;
  addr ← prow + tt; rr ← *addr; tmp ← rr * ncol; tmp ← tmp + jj; tmp ← tbase + tmp; pe ← *tmp;
  mPa ← phit; mPb ← pe; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  pprod ← mRes; frontier ← mFrontier;
  aPa ← acc; aPb ← pprod; aBeta ← beta; aFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
  acc ← aRes; frontier ← aFrontier;
  tt ← tt + one ]

/-- The loop of the dot product. -/
def dotLoop : Code .standard 88 := .loop (.lt tt kr) dotBody

/-- Move the sign of `Δ` to the dot product: `IntNeg` if `Δ < 0`. -/
def entrySign : Code .standard 88 := ram[
  if sgn = one then [
    nPa ← acc; nBeta ← beta; nFrontier ← frontier;
    ⟪IntNeg.program.rename (natBank (by norm_num))⟫;
    acc ← nRes; frontier ← nFrontier ] else [ acc ← acc ] ]

/-- Entry `(i, j)`: the dot product `a`, its sign moved by `IntNeg` if `Δ < 0` (`entrySign`), the
rational `a / Δ` in lowest terms (`RatMake`), and the pointer to its numerator in the output
table. -/
def entryBody : Code .standard 88 := ram[
  acc ← pz; tt ← #0; ⟪dotLoop⟫; ⟪entrySign⟫;
  kPa ← acc; kPb ← dpos; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪RatMake.program.rename (natBank (by norm_num))⟫;
  rp ← kRes; frontier ← kFrontier;
  v ← *rp;
  tmp ← ii * ncol; tmp ← tmp + jj; tmp ← obase + tmp; *tmp ← v;
  jj ← jj + one ]

/-- The loop over the columns. -/
def entryLoop : Code .standard 88 := .loop (.lt jj ncol) entryBody

/-- Row `i`. -/
def rowBody : Code .standard 88 := ram[
  tmp ← ii * kr; hrow ← hbase + tmp; jj ← #0; ⟪entryLoop⟫; ii ← ii + one ]

/-- The loop over the rows. -/
def rowsLoop : Code .standard 88 := .loop (.lt ii kr) rowBody

/-- **The lift** `H = H_P R` with numerators: the integer `0` and the header of the `k × N` output
table at the frontier, then every entry. -/
def program : Code .standard 88 := ram[
  one ← #1; two ← #2; zero ← #0;
  kr ← *ph; hbase ← ph + two;
  pz ← frontier; *pz ← zero; addr ← pz + one; *addr ← zero; frontier ← pz + two;
  res ← frontier; *res ← kr; addr ← res + one; *addr ← ncol; obase ← res + two;
  tmp ← kr * ncol; frontier ← obase + tmp;
  sgn ← *pdet; dpos ← pdet + one;
  ii ← #0; ⟪rowsLoop⟫ ]

/-! #### Costs -/

/-- The instruction bound of a term of the dot product, for bit lengths at most `L`. -/
def dotTime (L : ℕ) : ℕ := 13 * L * L + 90 * L + 130

/-- The cells allocated by a term. -/
def dotAlloc (L : ℕ) : ℕ := 3 * L + 5

/-- The instruction bound of an entry. -/
def entryTime (k L : ℕ) : ℕ := k * (dotTime L + 2) + 7 * L + RatMake.time (2 * L) (2 * L) + 60

/-- The cells allocated by an entry. -/
def entryAlloc (k L : ℕ) : ℕ := k * dotAlloc L + L + 2 + RatMake.alloc (2 * L) (2 * L)

/-- The instruction bound of a row. -/
def rowTime (k N L : ℕ) : ℕ := N * (entryTime k L + 2) + 10

/-- The instruction bound, for a `k × k` matrix `H_P`, `N` columns, and bit lengths at most `L`. -/
def time (k N L : ℕ) : ℕ := k * (rowTime k N L + 2) + 30

/-- The cells allocated at the frontier. -/
def alloc (k N L : ℕ) : ℕ := k * N + 4 + k * N * entryAlloc k L

/-- The size parameter: the bit length of `(k + 1)(H + 1)(S + 1)`, which bounds all values. -/
def sizeL (k H S : ℕ) : ℕ := Nat.log 2 ((k + 1) * (H + 1) * (S + 1)) + 1

/-- The term `t` of the dot product of row `i` of `H_P` and column `j` of `E`. -/
def term {k : ℕ} (HP : Matrix (Fin k) (Fin k) ℤ) (ET : IntTable) (prs : List ℕ) (i : Fin k)
    (j t : ℕ) : ℤ :=
  if h : t < k then HP i ⟨t, h⟩ * ET.entry (prs.getD t 0) j else 0

/-- The partial dot products. -/
def partialSum {k : ℕ} (HP : Matrix (Fin k) (Fin k) ℤ) (ET : IntTable) (prs : List ℕ) (i : Fin k)
    (j t : ℕ) : ℤ :=
  ∑ t' ∈ Finset.range t, term HP ET prs i j t'

/-- The full dot product. -/
theorem partial_k {k : ℕ} (HP : Matrix (Fin k) (Fin k) ℤ) (ET : IntTable) (prs : List ℕ)
    (hprs : prs.length = k) (i : Fin k) (j : ℕ) :
    partialSum HP ET prs i j k = ∑ t : Fin k, HP i t * ET.entry (prs[(t : ℕ)]'(hprs ▸ t.2)) j := by
  rw [partialSum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [term, dite_eq_left t.2, List.getD_eq_getElem _ _ (hprs ▸ t.2)]

/-- A term is at most `H S`. -/
theorem natAbs_term_le {k : ℕ} {HP : Matrix (Fin k) (Fin k) ℤ} {ET : IntTable} {prs : List ℕ}
    {H S : ℕ} (hH : ∀ a b, (HP a b).natAbs ≤ H) (hS : ∀ r c, (ET.entry r c).natAbs ≤ S)
    (i : Fin k) (j t : ℕ) : (term HP ET prs i j t).natAbs ≤ H * S := by
  unfold term
  split_ifs
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hH _ _) (hS _ _)
  · simp

/-- A partial sum of `t` terms is at most `t H S`. -/
theorem natAbs_partialSum_le {k : ℕ} {HP : Matrix (Fin k) (Fin k) ℤ} {ET : IntTable}
    {prs : List ℕ} {H S : ℕ} (hH : ∀ a b, (HP a b).natAbs ≤ H)
    (hS : ∀ r c, (ET.entry r c).natAbs ≤ S) (i : Fin k) (j t : ℕ) :
    (partialSum HP ET prs i j t).natAbs ≤ t * (H * S) := by
  induction t with
  | zero => simp [partialSum]
  | succ t ih =>
    rw [partialSum, Finset.sum_range_succ]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih (natAbs_term_le hH hS i j t)

/-- All values of the lift are below `(k + 1)(H + 1)(S + 1)`, whose bit length is `sizeL k H S`. -/
theorem le_bound_of_le {k H S z : ℕ} (hz : z ≤ k * (H * S) ∨ z ≤ H * S ∨ z ≤ H ∨ z ≤ S) :
    z ≤ (k + 1) * (H + 1) * (S + 1) := by
  have h₁ : H * S ≤ (H + 1) * (S + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : k * (H * S) ≤ (k + 1) * (H + 1) * (S + 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) h₁
  have h₃ : (H + 1) * (S + 1) ≤ (k + 1) * (H + 1) * (S + 1) := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h₄ : H + 1 ≤ (H + 1) * (S + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h₅ : S + 1 ≤ (H + 1) * (S + 1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Digit counts and bit lengths of values below `(k + 1)(H + 1)(S + 1)`. -/
theorem sizes_le_sizeL {w : ℕ} (hw : 2 ≤ w) {k H S : ℕ} {z : ℤ}
    (hz : z.natAbs ≤ (k + 1) * (H + 1) * (S + 1)) :
    digitLen w z.natAbs ≤ sizeL k H S ∧ Nat.log 2 z.natAbs + 1 ≤ sizeL k H S :=
  ⟨digitLen_natAbs_le hw hz, Nat.succ_le_succ (Nat.log_mono_right hz)⟩

/-- The registers written by the dot product. -/
def dotRegs : List (Fin 88) := [tt, addr, phit, rr, tmp, pe, pprod, acc, frontier]

/-- A register at or above the bank is none of the bank registers set by the lift. -/
theorem bank_ne {q : Fin 88} (hq : 57 ≤ q.val) :
    q ≠ mPa ∧ q ≠ mPb ∧ q ≠ mBeta ∧ q ≠ mFrontier ∧ q ≠ aPa ∧ q ≠ aPb ∧ q ≠ aBeta ∧
      q ≠ aFrontier ∧ q ≠ nPa ∧ q ≠ nBeta ∧ q ≠ nFrontier ∧ q ≠ kPa ∧ q ≠ kPb ∧ q ≠ kBeta ∧
      q ≠ kHalf ∧ q ≠ kFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-- The invariant of the dot product of row `i` and column `j`, from the data `x₀` at the start of
the entry, with frontier `Fe` and memory `Me` there. -/
def DotInv (w : ℕ) {k : ℕ} (HP : Matrix (Fin k) (Fin k) ℤ) (ET : IntTable) (prs : List ℕ)
    (i : Fin k) (j Fe DA : ℕ) (Me : ℕ → ℕ) (x₀ : Data 88) (t : ℕ) (y : Data 88) : Prop :=
  (∀ q : Fin 88, 57 ≤ q.val → q ∉ dotRegs → y.regs q = x₀.regs q) ∧
    IntAt w y.mem (y.regs acc) (partialSum HP ET prs i j t) (y.regs frontier) ∧
    Fe ≤ y.regs frontier ∧ y.regs frontier ≤ Fe + t * DA ∧ (∀ a < Fe, y.mem a = Me a)

private theorem dot_step {w : ℕ} (hw : 2 ≤ w) {k N H S pH pR tA Fe : ℕ}
    {HP : Matrix (Fin k) (Fin k) ℤ} {ET : IntTable} {prs : List ℕ} (i : Fin k) {j : ℕ}
    {Me : ℕ → ℕ} {x₀ : Data 88}
    (hH : ∀ a b, (HP a b).natAbs ≤ H) (hS : ∀ r c, (ET.entry r c).natAbs ≤ S)
    (hHP : IntMatTableAt w Me pH HP Fe) (hET : IntTableAt w Me tA ET Fe) (hETc : ET.numCols = N)
    (hprs : WordsAt Me pR prs Fe) (hprl : prs.length = k) (hprlt : ∀ r ∈ prs, r < ET.numRows)
    (hj : j < N)
    (hx₀hrow : x₀.regs hrow = pH + 2 + (i : ℕ) * k) (hx₀prow : x₀.regs prow = pR)
    (hx₀nc : x₀.regs ncol = N) (hx₀tb : x₀.regs tbase = tA + 2) (hx₀jj : x₀.regs jj = j)
    (hx₀beta : x₀.regs beta = radix w) (hx₀one : x₀.regs one = 1) (hx₀kr : x₀.regs kr = k)
    (hfit : Fits w (Fe + k * dotAlloc (sizeL k H S))) (y : Data 88)
    (hy : DotInv w HP ET prs i j Fe (dotAlloc (sizeL k H S)) Me x₀ (y.regs tt) y)
    (ht : y.regs tt < k) :
    ∃ z, ExecWithin w dotBody y z (dotTime (sizeL k H S)) ∧
      DotInv w HP ET prs i j Fe (dotAlloc (sizeL k H S)) Me x₀ (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨L, hL⟩ : ∃ L, sizeL k H S = L := ⟨_, rfl⟩
  rw [hL] at hfit hy ⊢
  obtain ⟨hfz, hacc, hF₀y, hyF, hyM⟩ := hy
  obtain ⟨tv, htv⟩ : ∃ v, y.regs tt = v := ⟨_, rfl⟩
  rw [htv] at ht hacc hyF ⊢
  have hyhrow : y.regs hrow = pH + 2 + (i : ℕ) * k := (hfz hrow (by decide) (by decide)).trans hx₀hrow
  have hyprow : y.regs prow = pR := (hfz prow (by decide) (by decide)).trans hx₀prow
  have hync : y.regs ncol = N := (hfz ncol (by decide) (by decide)).trans hx₀nc
  have hytb : y.regs tbase = tA + 2 := (hfz tbase (by decide) (by decide)).trans hx₀tb
  have hyjj : y.regs jj = j := (hfz jj (by decide) (by decide)).trans hx₀jj
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hacc hF₀y hyF
  obtain ⟨Pa, hPa⟩ : ∃ P, y.regs acc = P := ⟨_, rfl⟩
  rw [hPa] at hacc
  obtain ⟨hHsz, -, -, hHcell⟩ := intMatTableAt_iff.1 hHP
  obtain ⟨hETWF, hETsz, -, -, hETcell⟩ := hET
  have hprR : pR + prs.length ≤ Fe := hprs.1
  have htk : tv < prs.length := by omega
  obtain ⟨rv, hrv⟩ : ∃ r, prs.getD tv 0 = r := ⟨_, rfl⟩
  have hrvlt : rv < ET.numRows := by
    rw [← hrv, List.getD_eq_getElem _ _ htk]; exact hprlt _ (List.getElem_mem htk)
  have hidx := rowMajor_lt i.2 ht
  have hridx : rv * N + j < ET.numRows * N := rowMajor_lt hrvlt hj
  rw [hETc] at hETsz hETcell
  obtain ⟨Ph, hPh⟩ : ∃ P, Me (pH + 2 + ((i : ℕ) * k + tv)) = P := ⟨_, rfl⟩
  obtain ⟨Pe, hPe⟩ : ∃ P, Me (tA + 2 + (rv * N + j)) = P := ⟨_, rfl⟩
  have hrd₁ : y.mem (pH + 2 + (i : ℕ) * k + tv) = Ph := by rw [hyM _ (by omega), Nat.add_assoc, hPh]
  have hrd₂ : y.mem (pR + tv) = rv := by rw [hyM _ (by omega), hprs.2 tv htk, hrv]
  have hrd₃ : y.mem (tA + 2 + (rv * N + j)) = Pe := by rw [hyM _ (by omega), hPe]
  have hf₁ : Fits w (pH + 2 + (i : ℕ) * k + tv) := hfit.of_le (by omega)
  have hf₂ : Fits w (pR + tv) := hfit.of_le (by omega)
  have hf₃ : Fits w (rv * N) := hfit.of_le (by omega)
  have hf₄ : Fits w (rv * N + j) := hfit.of_le (by omega)
  have hf₅ : Fits w (tA + 2 + (rv * N + j)) := hfit.of_le (by omega)
  have hf₆ : Fits w (tv + 1) := hfit.of_le (by
    have : tv + 1 ≤ k := ht
    have : k ≤ k * dotAlloc L := Nat.le_mul_of_pos_right _ (by unfold dotAlloc; omega)
    omega)
  have hnext : (tv + 1) * dotAlloc L ≤ k * dotAlloc L := Nat.mul_le_mul_right _ (by omega)
  have hstepA : (tv + 1) * dotAlloc L = tv * dotAlloc L + dotAlloc L := by ring
  have hHit := hHcell i ⟨tv, ht⟩
  rw [hPh] at hHit
  have hEt := hETcell rv hrvlt j hj
  rw [hPe] at hEt
  -- sizes
  have hhb := hH i ⟨tv, ht⟩
  have hsb := hS rv j
  have hprodb : (HP i ⟨tv, ht⟩ * ET.entry rv j).natAbs ≤ H * S := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hhb hsb
  have hpartb := natAbs_partialSum_le (prs := prs) hH hS i j tv
  have hpartb' : (partialSum HP ET prs i j tv).natAbs ≤ k * (H * S) :=
    hpartb.trans (Nat.mul_le_mul_right _ ht.le)
  have zH := sizes_le_sizeL hw (le_bound_of_le (k := k) (S := S) (Or.inr (Or.inr (Or.inl hhb))))
  have zS := sizes_le_sizeL hw (le_bound_of_le (k := k) (H := H) (Or.inr (Or.inr (Or.inr hsb))))
  have zP := sizes_le_sizeL hw (le_bound_of_le (k := k) (Or.inr (Or.inl hprodb)))
  have zA := sizes_le_sizeL hw (le_bound_of_le (Or.inl hpartb'))
  rw [hL] at zH zS zP zA
  have hmulA : IntMul.alloc (digitLen w (HP i ⟨tv, ht⟩).natAbs) (digitLen w (ET.entry rv j).natAbs)
      ≤ 2 * L + 2 := by unfold IntMul.alloc; omega
  have haddA : IntAdd.alloc (digitLen w (partialSum HP ET prs i j tv).natAbs)
      (digitLen w (HP i ⟨tv, ht⟩ * ET.entry rv j).natAbs) ≤ L + 3 := by
    unfold IntAdd.alloc; exact Nat.add_le_add_right (max_le zA.1 zP.1) 3
  have hDA : dotAlloc L = 3 * L + 5 := rfl
  unfold dotBody
  wram_exec [hyhrow, htv, hrd₁, hyprow, hrd₂, hync, hyjj, hytb, hrd₃, hybeta, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hint : ∀ {P : ℕ} {z : ℤ}, IntAt w Me P z Fe → IntAt w y₁.mem P z Fy :=
    fun h => (h.mono_mem fun a ha => by rw [em₁, hyM a ha]).mono hF₀y
  wram_call (IntMul.exec hw (y₁.comap (natBank (k := 36) (n := 88) (by norm_num)))
    (z₁ := HP i ⟨tv, ht⟩) (z₂ := ET.entry rv j) (f := Fy)
    (by show y₁.regs mBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs mFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show IntAt w y₁.mem (y₁.regs mPa) _ Fy; subst hy₁; wram_simp; exact hint hHit)
    (by show IntAt w y₁.mem (y₁.regs mPb) _ Fy; subst hy₁; wram_simp; exact hint hEt)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hint₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs mFrontier = F := ⟨_, rfl⟩
  replace hres₂ : y₂.regs mRes = Fy := hres₂
  replace hint₂ : IntAt w y₂.mem Fy (HP i ⟨tv, ht⟩ * ET.entry rv j) F₂ := hF₂ ▸ hint₂
  replace hhi₂ : F₂ ≤ Fy + IntMul.alloc (digitLen w (HP i ⟨tv, ht⟩).natAbs)
      (digitLen w (ET.entry rv j).natAbs) := hF₂ ▸ hhi₂
  have hFyF₂ : Fy ≤ F₂ := by have := hint₂.lt; omega
  have hm₂ : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  have g₂ : ∀ q : Fin 88, 57 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have k₂ : y₂.regs acc = Pa ∧ y₂.regs beta = radix w := by
    refine ⟨?_, ?_⟩ <;> (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hPa, hybeta])
  obtain ⟨k₂acc, k₂beta⟩ := k₂
  have hacc₂ : IntAt w y₂.mem Pa (partialSum HP ET prs i j tv) F₂ :=
    (hacc.mono_mem hm₂).mono hFyF₂
  wram_exec [hres₂, hF₂, k₂acc, k₂beta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (IntAdd.exec hw (y₃.comap (natBank (k := 30) (n := 88) (by norm_num)))
    (z₁ := partialSum HP ET prs i j tv) (z₂ := HP i ⟨tv, ht⟩ * ET.entry rv j) (f := F₂)
    (by show y₃.regs aBeta = radix w; subst hy₃; wram_simp [k₂beta])
    (by show y₃.regs aFrontier = F₂; subst hy₃; wram_simp)
    (by show IntAt w y₃.mem (y₃.regs aPa) _ F₂; rw [em₃]; subst hy₃; wram_simp; exact hacc₂)
    (by show IntAt w y₃.mem (y₃.regs aPb) _ F₂; rw [em₃]; subst hy₃; wram_simp; exact hint₂)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hint₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs aFrontier = F := ⟨_, rfl⟩
  replace hres₄ : y₄.regs aRes = F₂ := hres₄
  replace hint₄ : IntAt w y₄.mem F₂
      (partialSum HP ET prs i j tv + HP i ⟨tv, ht⟩ * ET.entry rv j) F₄ := hF₄ ▸ hint₄
  replace hhi₄ : F₄ ≤ F₂ + IntAdd.alloc (digitLen w (partialSum HP ET prs i j tv).natAbs)
      (digitLen w (HP i ⟨tv, ht⟩ * ET.entry rv j).natAbs) := hF₄ ▸ hhi₄
  have hm₄ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [hmem₄ a ha, em₃]
  have hF₂F₄ : F₂ ≤ F₄ := by have := hint₄.lt; omega
  have g₄ : ∀ q : Fin 88, 57 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hthru : ∀ q : Fin 88, 57 ≤ q.val → q ≠ addr → q ≠ phit → q ≠ rr → q ≠ tmp → q ≠ pe →
      q ≠ pprod → q ≠ frontier → y₄.regs q = y.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆⟩ := bank_ne hq
    rw [g₄ q hq]; subst hy₃; wram_simp
    rw [g₂ q hq]; subst hy₁; wram_simp
  have k₄ : y₄.regs one = 1 ∧ y₄.regs tt = tv := by
    refine ⟨?_, ?_⟩ <;>
      rw [hthru _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
    exacts [hyone, htv]
  obtain ⟨k₄one, k₄tt⟩ := k₄
  have hval : partialSum HP ET prs i j (tv + 1) =
      partialSum HP ET prs i j tv + HP i ⟨tv, ht⟩ * ET.entry rv j := by
    rw [partialSum, Finset.sum_range_succ, ← partialSum, term, dite_eq_left ht, hrv]
  have hmulT : IntMul.time (digitLen w (HP i ⟨tv, ht⟩).natAbs) (digitLen w (ET.entry rv j).natAbs)
      ≤ 13 * L * L + 34 * L + 44 := by
    unfold IntMul.time
    have e₁ := Nat.mul_le_mul zH.1 zS.1
    have e₂ : 13 * digitLen w (HP i ⟨tv, ht⟩).natAbs * digitLen w (ET.entry rv j).natAbs ≤
        13 * L * L := by rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ e₁
    omega
  have haddT : IntAdd.time (digitLen w (partialSum HP ET prs i j tv).natAbs)
      (digitLen w (HP i ⟨tv, ht⟩ * ET.entry rv j).natAbs) ≤ 56 * L + 60 := by
    unfold IntAdd.time; omega
  wram_exec [hres₄, hF₄, k₄one, k₄tt]
  refine ⟨by unfold dotTime; omega, ⟨fun q hq hS => ?_, ?_, by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_⟩, by wram_simp⟩
  · have hS' := hS
    simp only [dotRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hS'
    wram_simp
    rw [hthru q hq b₂ b₃ b₄ b₅ b₆ b₇ b₉]
    exact hfz q hq hS
  · wram_simp
    rw [hval]
    exact hint₄
  · wram_simp
    rw [hm₄ a (by omega), hm₂ a (by omega), hyM a ha]

/-- The entry `(i, j)` of the lift: the numerator of `(Σₜ H_P i t E t j) / Δ`. -/
def liftEntry {k : ℕ} (HP : Matrix (Fin k) (Fin k) ℤ) (ET : IntTable) (prs : List ℕ) (Δ : ℤ)
    (i : Fin k) (j : ℕ) : ℤ :=
  (Rat.divInt (partialSum HP ET prs i j k) Δ).num

/-- The registers written by an entry. -/
def entryRegs : List (Fin 88) := [tt, addr, phit, rr, tmp, pe, pprod, acc, frontier, rp, v, jj]

/-- Entry `(i', j')` of the output table at `f + 2` is done: a pointer to the integer
`liftEntry … i' j'` at or above `F₀`. -/
def CellDone (w : ℕ) {k : ℕ} (HP : Matrix (Fin k) (Fin k) ℤ) (ET : IntTable) (prs : List ℕ)
    (Δ : ℤ) (N f F₀ : ℕ) (mem : ℕ → ℕ) (F i' j' : ℕ) : Prop :=
  ∀ hi : i' < k, IntAbove w mem (mem (f + 4 + (i' * N + j'))) (liftEntry HP ET prs Δ ⟨i', hi⟩ j')
    F₀ F

/-- The invariant of the loop over the columns `j` of row `i`. -/
def EntryInv (w : ℕ) {k : ℕ} (HP : Matrix (Fin k) (Fin k) ℤ) (ET : IntTable) (prs : List ℕ)
    (Δ : ℤ) (N f F₀ EA pH i : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 88) (j : ℕ) (y : Data 88) : Prop :=
  (∀ q : Fin 88, 57 ≤ q.val → q ∉ entryRegs → y.regs q = x₀.regs q) ∧
    y.regs jj = j ∧ y.regs hrow = pH + 2 + i * k ∧ F₀ ≤ y.regs frontier ∧
    y.regs frontier ≤ F₀ + (i * N + j) * EA ∧ (∀ a < f, y.mem a = M₀ a) ∧
    y.mem f = 0 ∧ y.mem (f + 1) = 0 ∧ y.mem (f + 2) = k ∧ y.mem (f + 3) = N ∧
    ∀ i' j', j' < N → (i' < i ∨ i' = i ∧ j' < j) →
      CellDone w HP ET prs Δ N f F₀ y.mem (y.regs frontier) i' j'

/-- **The sign of `Δ`.** For an integer `a` at `acc` below the frontier `F` and the sign cell of
`Δ` in `sgn`, `entrySign` leaves in `acc` the address of `a` or, if `Δ < 0`, of a new integer
`-a`, within `7 ℓ + 30` instructions and `ℓ + 2` cells for the digit count `ℓ` of `|a|`. -/
theorem sign_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 88) {a Δ : ℤ} {F : ℕ}
    (hacc : IntAt w y.mem (y.regs acc) a F) (hsgn : y.regs sgn = if Δ < 0 then 1 else 0)
    (hone : y.regs one = 1) (hbeta : y.regs beta = radix w) (hf : y.regs frontier = F)
    (hfit : Fits w (F + (digitLen w a.natAbs + 2))) :
    ∃ z, ExecWithin w entrySign y z (7 * digitLen w a.natAbs + 30) ∧
      IntAt w z.mem (z.regs acc) (if Δ < 0 then -a else a) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + (digitLen w a.natAbs + 2) ∧
      (∀ b < F, z.mem b = y.mem b) ∧
      ∀ q : Fin 88, 57 ≤ q.val → q ≠ acc → q ≠ frontier → z.regs q = y.regs q := by
  obtain ⟨Pa, hPa⟩ : ∃ P, y.regs acc = P := ⟨_, rfl⟩
  rw [hPa] at hacc
  unfold entrySign
  by_cases hneg : Δ < 0
  · rw [ite_eq_left hneg] at hsgn
    wram_exec [hsgn, hone, hPa, hbeta, hf]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
    wram_call (IntNeg.exec hw (y₁.comap (natBank (k := 20) (n := 88) (by norm_num)))
      (z := a) (f := F)
      (by show y₁.regs nBeta = radix w; subst hy₁; wram_simp [hbeta])
      (by show y₁.regs nFrontier = F; subst hy₁; wram_simp [hf])
      (by show IntAt w y₁.mem (y₁.regs nPa) a F; rw [em₁]; subst hy₁; wram_simp [hPa]; exact hacc)
      (by unfold IntNeg.alloc; exact hfit))
      renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hint₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
    obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs nFrontier = F' := ⟨_, rfl⟩
    replace hres₂ : y₂.regs nRes = F := hres₂
    replace hint₂ : IntAt w y₂.mem F (-a) F₂ := hF₂ ▸ hint₂
    replace hhi₂ : F₂ ≤ F + IntNeg.alloc (digitLen w a.natAbs) := hF₂ ▸ hhi₂
    have g₂ : ∀ q : Fin 88, 57 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
      hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
    have hFF₂ : F ≤ F₂ := by have := hint₂.lt; omega
    wram_exec [hres₂, hF₂]
    refine ⟨by unfold IntNeg.time; omega, ?_, by wram_simp; omega,
      by wram_simp; unfold IntNeg.alloc at hhi₂; omega,
      fun b hb => by wram_simp; rw [hmem₂ b hb, em₁], fun q hq b₁ b₂ => ?_⟩
    · wram_simp
      rw [ite_eq_left hneg]
      exact hint₂
    · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆⟩ := bank_ne hq
      wram_simp
      rw [g₂ q hq]; subst hy₁; wram_simp
  · rw [ite_eq_right hneg] at hsgn
    wram_exec [hsgn, hone, hPa]
    refine ⟨?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun b hb => by wram_simp,
      fun q hq b₁ b₂ => by wram_simp⟩
    wram_simp [hf]
    rw [ite_eq_right hneg]
    exact hacc

private theorem entry_step {w : ℕ} (hw : 2 ≤ w) {k N H S pH pR tA pD f F₀ i : ℕ}
    {HP : Matrix (Fin k) (Fin k) ℤ} {ET : IntTable} {prs : List ℕ} {Δ : ℤ} {M₀ : ℕ → ℕ}
    {x₀ : Data 88} (hi : i < k) (hF₀ : F₀ = f + 4 + k * N)
    (hH : ∀ a b, (HP a b).natAbs ≤ H) (hS : ∀ r c, (ET.entry r c).natAbs ≤ S)
    (hΔS : Δ.natAbs ≤ S) (hΔ0 : Δ ≠ 0)
    (hHP : IntMatTableAt w M₀ pH HP f) (hET : IntTableAt w M₀ tA ET f) (hETc : ET.numCols = N)
    (hprs : WordsAt M₀ pR prs f) (hprl : prs.length = k) (hprlt : ∀ r ∈ prs, r < ET.numRows)
    (hΔ : IntAt w M₀ pD Δ f)
    (hx₀prow : x₀.regs prow = pR) (hx₀nc : x₀.regs ncol = N) (hx₀tb : x₀.regs tbase = tA + 2)
    (hx₀beta : x₀.regs beta = radix w) (hx₀half : x₀.regs half = w / 2)
    (hx₀one : x₀.regs one = 1) (hx₀kr : x₀.regs kr = k) (hx₀pz : x₀.regs pz = f)
    (hx₀ob : x₀.regs obase = f + 4) (hx₀sgn : x₀.regs sgn = if Δ < 0 then 1 else 0)
    (hx₀dpos : x₀.regs dpos = pD + 1) (hx₀ii : x₀.regs ii = i)
    (hfit : Fits w (F₀ + k * N * entryAlloc k (sizeL k H S))) (y : Data 88)
    (hy : EntryInv w HP ET prs Δ N f F₀ (entryAlloc k (sizeL k H S)) pH i M₀ x₀ (y.regs jj) y)
    (hj : y.regs jj < N) :
    ∃ z, ExecWithin w entryBody y z (entryTime k (sizeL k H S)) ∧
      EntryInv w HP ET prs Δ N f F₀ (entryAlloc k (sizeL k H S)) pH i M₀ x₀ (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨L, hL⟩ : ∃ L, sizeL k H S = L := ⟨_, rfl⟩
  rw [hL] at hfit hy ⊢
  obtain ⟨hfz, hyjj, hyhrow, hF₀y, hyF, hyM, hyf0, hyf1, hyf2, hyf3, hdone⟩ := hy
  obtain ⟨jv, hjv⟩ : ∃ v, y.regs jj = v := ⟨_, rfl⟩
  rw [hjv] at hj hyF hdone ⊢
  have hfr : ∀ q : Fin 88, q ∉ entryRegs → 57 ≤ q.val → y.regs q = x₀.regs q :=
    fun q hq hq' => hfz q hq' hq
  have hyprow : y.regs prow = pR := hfr prow (by decide) (by decide) |>.trans hx₀prow
  have hync : y.regs ncol = N := hfr ncol (by decide) (by decide) |>.trans hx₀nc
  have hytb : y.regs tbase = tA + 2 := hfr tbase (by decide) (by decide) |>.trans hx₀tb
  have hybeta : y.regs beta = radix w := hfr beta (by decide) (by decide) |>.trans hx₀beta
  have hyhalf : y.regs half = w / 2 := hfr half (by decide) (by decide) |>.trans hx₀half
  have hyone : y.regs one = 1 := hfr one (by decide) (by decide) |>.trans hx₀one
  have hykr : y.regs kr = k := hfr kr (by decide) (by decide) |>.trans hx₀kr
  have hypz : y.regs pz = f := hfr pz (by decide) (by decide) |>.trans hx₀pz
  have hyob : y.regs obase = f + 4 := hfr obase (by decide) (by decide) |>.trans hx₀ob
  have hysgn : y.regs sgn = if Δ < 0 then 1 else 0 := hfr sgn (by decide) (by decide) |>.trans hx₀sgn
  have hydpos : y.regs dpos = pD + 1 := hfr dpos (by decide) (by decide) |>.trans hx₀dpos
  have hyii : y.regs ii = i := hfr ii (by decide) (by decide) |>.trans hx₀ii
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hF₀y hyF hdone
  have hidx := rowMajor_lt hi hj
  have hnext : (i * N + (jv + 1)) * entryAlloc k L ≤ k * N * entryAlloc k L :=
    Nat.mul_le_mul_right _ (by omega)
  have hstepE : (i * N + (jv + 1)) * entryAlloc k L =
      (i * N + jv) * entryAlloc k L + entryAlloc k L := by ring
  have hEA : entryAlloc k L = k * dotAlloc L + L + 2 + RatMake.alloc (2 * L) (2 * L) := rfl
  unfold entryBody
  wram_exec [hypz]
  refine WP.name fun y₁ hy₁ => ?_
  -- the dot product
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hfF : f + 2 ≤ Fy := by omega
  have hzero : IntAt w y₁.mem f (partialSum HP ET prs ⟨i, hi⟩ jv 0) Fy := by
    rw [em₁]
    refine ⟨by simp [partialSum, hyf0], ⟨?_, fun a ha => ?_⟩, ?_⟩
    · simp [partialSum, hyf1]
    · simp [partialSum] at ha
    · simp [partialSum, blockEnd]; omega
  have hHP₁ : IntMatTableAt w y₁.mem pH HP Fy :=
    (hHP.mono_mem fun a ha => by rw [em₁, hyM a ha]).mono (by omega)
  have hET₁ : IntTableAt w y₁.mem tA ET Fy :=
    (hET.mono_mem fun a ha => by rw [em₁, hyM a ha]).mono (by omega)
  have hprs₁ : WordsAt y₁.mem pR prs Fy :=
    (hprs.mono_mem fun a ha => by rw [em₁, hyM a ha]).mono (by omega)
  have hI : DotInv w HP ET prs ⟨i, hi⟩ jv Fy (dotAlloc L) y₁.mem y₁ (y₁.regs tt) y₁ := by
    have htt : y₁.regs tt = 0 := by subst hy₁; wram_simp
    rw [htt]
    refine ⟨fun _ _ _ => rfl, ?_, by subst hy₁; wram_simp [hFy]; omega,
      by subst hy₁; wram_simp [hFy]; omega, fun _ _ => rfl⟩
    have hacc : y₁.regs acc = f := by subst hy₁; wram_simp [hypz]
    have hfr₁ : y₁.regs frontier = Fy := by subst hy₁; wram_simp [hFy]
    rw [hacc, hfr₁]
    exact hzero
  have e₁ : y₁.regs hrow = pH + 2 + i * k ∧ y₁.regs prow = pR ∧ y₁.regs ncol = N ∧
      y₁.regs tbase = tA + 2 ∧ y₁.regs jj = jv ∧ y₁.regs beta = radix w ∧ y₁.regs one = 1 ∧
      y₁.regs kr = k ∧ y₁.regs tt = 0 := by
    subst hy₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hyhrow, hyprow, hync, hytb, hjv, hybeta, hyone, hykr]
  obtain ⟨e₁₁, e₁₂, e₁₃, e₁₄, e₁₅, e₁₆, e₁₇, e₁₈, e₁₉⟩ := e₁
  obtain ⟨y₂, hy₂, hy₂I, -⟩ := ExecWithin.loop_count (index := tt) (limit := kr) (N := k)
    (T := dotTime L) (body := dotBody)
    (fun t y => DotInv w HP ET prs ⟨i, hi⟩ jv Fy (dotAlloc L) y₁.mem y₁ t y)
    (fun y hy => (hy.1 kr (by decide) (by decide)).trans e₁₈)
    (fun y hy ht => by
      have := dot_step hw (H := H) (S := S) ⟨i, hi⟩ hH hS hHP₁ hET₁ hETc hprs₁ hprl hprlt hj
        e₁₁ e₁₂ e₁₃ e₁₄ e₁₅ e₁₆ e₁₇ e₁₈ (by rw [hL]; exact hfit.of_le (by
          have : k * dotAlloc L ≤ entryAlloc k L := by rw [hEA]; omega
          omega)) y (by rw [hL]; exact hy) ht
      rw [hL] at this
      exact this) (by omega) hI
  rw [e₁₉, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ?_
  obtain ⟨hfz₂, hacc₂, hF₂₁, hF₂₂, hm₂⟩ := hy₂I
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hacc₂ hF₂₁ hF₂₂
  set a := partialSum HP ET prs ⟨i, hi⟩ jv k with ha
  have hab : a.natAbs ≤ k * (H * S) := natAbs_partialSum_le hH hS _ _ _
  have zA := sizes_le_sizeL hw (le_bound_of_le (Or.inl hab))
  have zD := sizes_le_sizeL hw (le_bound_of_le (k := k) (H := H) (Or.inr (Or.inr (Or.inr hΔS))))
  rw [hL] at zA zD
  have hy₁r : ∀ q : Fin 88, 57 ≤ q.val → q ∉ dotRegs → y₂.regs q = y.regs q := by
    intro q hq hS'
    have hS'' := hS'
    simp only [dotRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS''
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hS''
    rw [hfz₂ q hq hS']; subst hy₁; wram_simp
  have k₂ : y₂.regs sgn = (if Δ < 0 then 1 else 0) ∧ y₂.regs one = 1 ∧
      y₂.regs beta = radix w := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hy₁r _ (by decide) (by decide)]
    exacts [hysgn, hyone, hybeta]
  obtain ⟨k₂sgn, k₂one, k₂beta⟩ := k₂
  have hdotA : k * dotAlloc L + L + 2 ≤ entryAlloc k L := by rw [hEA]; omega
  refine WP.seq ?_
  wram_call (sign_exec hw y₂ hacc₂ k₂sgn k₂one k₂beta hF₂ (hfit.of_le (by omega)))
    with y₃ ⟨hacc₃, hF₃₁, hF₃₂, hm₃, hr₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at hacc₃ hF₃₁ hF₃₂
  obtain ⟨Pa, hPa⟩ : ∃ P, y₃.regs acc = P := ⟨_, rfl⟩
  rw [hPa] at hacc₃
  set a' := (if Δ < 0 then -a else a) with ha'
  have ha'abs : a'.natAbs = a.natAbs := by rw [ha']; split_ifs <;> simp
  have hy₃r : ∀ q : Fin 88, 57 ≤ q.val → q ∉ dotRegs → q ≠ acc → q ≠ frontier →
      y₃.regs q = y.regs q := fun q hq hS' b₁ b₂ => (hr₃ q hq b₁ b₂).trans (hy₁r q hq hS')
  have k₃ : y₃.regs dpos = pD + 1 ∧ y₃.regs beta = radix w ∧ y₃.regs half = w / 2 ∧
      y₃.regs ii = i ∧ y₃.regs ncol = N ∧ y₃.regs obase = f + 4 ∧ y₃.regs one = 1 ∧
      y₃.regs jj = jv := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [hy₃r _ (by decide) (by decide) (by decide) (by decide)]
    exacts [hydpos, hybeta, hyhalf, hyii, hync, hyob, hyone, hjv]
  obtain ⟨k₃dpos, k₃beta, k₃half, k₃ii, k₃nc, k₃ob, k₃one, k₃jj⟩ := k₃
  have hmy₃ : ∀ b < Fy, y₃.mem b = y.mem b := fun b hb => by
    rw [hm₃ b (by omega), hm₂ b hb, em₁]
  have hΔ₃ : NatAt w y₃.mem (pD + 1) Δ.natAbs F₃ :=
    (hΔ.2.mono_mem fun b hb => by rw [hmy₃ b (by omega), hyM b hb]).mono (by omega)
  have hn : Nat.log 2 a'.natAbs + 1 + (Nat.log 2 Δ.natAbs + 1) ≤ 2 * L := by
    rw [ha'abs]; omega
  have hl : digitLen w a'.natAbs + digitLen w Δ.natAbs ≤ 2 * L := by rw [ha'abs]; omega
  have hmkA := RatMake.alloc_mono hn hl
  have hmkT := RatMake.time_mono hn hl
  wram_exec [hPa, k₃dpos, k₃beta, k₃half, hF₃]
  refine WP.name fun y₄ hy₄ => ?_
  have em₄ : y₄.mem = y₃.mem := by subst hy₄; rfl
  wram_call (RatMake.exec hw (y₄.comap (natBank (k := 57) (n := 88) (by norm_num)))
    (z := a') (d := Δ.natAbs) (f := F₃)
    (by show y₄.regs kBeta = radix w; subst hy₄; wram_simp [k₃beta])
    (by show y₄.regs kHalf = w / 2; subst hy₄; wram_simp [k₃half])
    (by show y₄.regs kFrontier = F₃; subst hy₄; wram_simp [hF₃])
    (by show IntAt w y₄.mem (y₄.regs kPa) a' F₃; rw [em₄]; subst hy₄; wram_simp [hPa]
        exact hacc₃)
    (by show NatAt w y₄.mem (y₄.regs kPb) _ F₃; rw [em₄]; subst hy₄; wram_simp [k₃dpos]
        exact hΔ₃)
    (Int.natAbs_pos.2 hΔ0) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₅ ⟨⟨hres₅, hrat₅, hp₀, -, hhi₅, hm₅, -, -, -, -⟩, hout₅⟩
  obtain ⟨F₅, hF₅⟩ : ∃ F, y₅.regs kFrontier = F := ⟨_, rfl⟩
  replace hres₅ : y₅.regs kRes = F₃ := hres₅
  replace hrat₅ : RatAt w y₅.mem F₃ ((a' : ℚ) / (Δ.natAbs : ℕ)) F₅ := hF₅ ▸ hrat₅
  replace hhi₅ : F₅ ≤ F₃ + RatMake.alloc (Nat.log 2 a'.natAbs + 1 + (Nat.log 2 Δ.natAbs + 1))
      (digitLen w a'.natAbs + digitLen w Δ.natAbs) := hF₅ ▸ hhi₅
  have g₅ : ∀ q : Fin 88, 57 ≤ q.val → y₅.regs q = y₄.regs q := fun q hq =>
    hout₅ q (natBank_ne _ hq)
  obtain ⟨P, hP⟩ : ∃ P, y₅.mem F₃ = P := ⟨_, rfl⟩
  rw [hP] at hp₀
  have hnum : IntAt w y₅.mem P (liftEntry HP ET prs Δ ⟨i, hi⟩ jv) F₅ := by
    have h := hrat₅.2.1
    rw [hP] at h
    unfold liftEntry
    rw [divInt_eq_signed]
    exact h
  have hF₃F₅ : F₃ + 2 ≤ F₅ := by have := hnum.lt; omega
  have k₅ : y₅.regs ii = i ∧ y₅.regs ncol = N ∧ y₅.regs obase = f + 4 ∧ y₅.regs one = 1 ∧
      y₅.regs jj = jv := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [g₅ _ (by decide)]; subst hy₄; wram_simp)
    exacts [k₃ii, k₃nc, k₃ob, k₃one, k₃jj]
  obtain ⟨k₅ii, k₅nc, k₅ob, k₅one, k₅jj⟩ := k₅
  have hf₁ : Fits w (i * N) := hfit.of_le (by omega)
  have hf₂ : Fits w (i * N + jv) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 4 + (i * N + jv)) := hfit.of_le (by omega)
  have hf₄ : Fits w (jv + 1) := hfit.of_le (by omega)
  wram_exec [hres₅, hF₅, hP, k₅ii, k₅nc, k₅jj, k₅ob, k₅one]
  have hmy₅ : ∀ b < Fy, y₅.mem b = y.mem b := fun b hb => by
    rw [hm₅ b (by omega), em₄, hm₃ b (by omega), hm₂ b hb, em₁]
  have hthru : ∀ q : Fin 88, 57 ≤ q.val → q ∉ entryRegs → y₅.regs q = y.regs q := by
    intro q hq hS'
    have hS'' := hS'
    simp only [entryRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS''
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂⟩ := hS''
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆⟩ := bank_ne hq
    rw [g₅ q hq]; subst hy₄; wram_simp
    have hnd : q ∉ dotRegs := by
      simp only [dotRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩
    exact hy₃r q hq hnd b₈ b₉
  have hRT : RatMake.time (Nat.log 2 a'.natAbs + 1 + (Nat.log 2 Δ.natAbs + 1))
      (digitLen w a'.natAbs + digitLen w Δ.natAbs) ≤ RatMake.time (2 * L) (2 * L) := hmkT
  have hET : entryTime k L = k * (dotTime L + 2) + 7 * L + RatMake.time (2 * L) (2 * L) + 60 := rfl
  have ht : k * (dotTime L + 2) = (k - 0) * (dotTime L + 2) := by rw [Nat.sub_zero]
  refine ⟨by omega, ⟨fun q hq hS' => ?_, by wram_simp, ?_, by wram_simp; omega, by wram_simp; omega,
    fun b hb => ?_, ?_, ?_, ?_, ?_, fun i' j' hj' hlex => ?_⟩, by wram_simp⟩
  · have hS'' := hS'
    simp only [entryRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS''
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂⟩ := hS''
    wram_simp
    rw [hthru q hq hS']
    exact hfz q hq hS'
  · have hq : 57 ≤ (hrow : Fin 88).val := by decide
    wram_simp
    rw [hthru hrow hq (by decide)]
    exact hyhrow
  · wram_simp
    rw [hmy₅ b (by omega), hyM b hb]
  · wram_simp; rw [hmy₅ f (by omega), hyf0]
  · wram_simp; rw [hmy₅ (f + 1) (by omega), hyf1]
  · wram_simp; rw [hmy₅ (f + 2) (by omega), hyf2]
  · wram_simp; rw [hmy₅ (f + 3) (by omega), hyf3]
  · intro hi'
    have hFyF₅ : Fy ≤ F₅ := by omega
    have hcellF₀ : f + 4 + (i * N + jv) < F₀ := by omega
    by_cases hcur : i' = i ∧ j' = jv
    · obtain ⟨rfl, rfl⟩ := hcur
      have hab : IntAbove w y₅.mem P (liftEntry HP ET prs Δ ⟨i', hi'⟩ j') F₀ F₅ :=
        ⟨by omega, hnum⟩
      wram_simp
      exact hab.update_of_lt hcellF₀
    · have hlex' : i' < i ∨ i' = i ∧ j' < jv := by omega
      have hne : f + 4 + (i * N + jv) ≠ f + 4 + (i' * N + j') := by
        have := rowMajor_ne (l := N) (i := i) (i' := i') hj hj' (by omega)
        omega
      have hlt : i' * N + j' < k * N := by
        rcases hlex' with h | ⟨rfl, h⟩
        · exact rowMajor_lt (by omega) hj'
        · exact rowMajor_lt hi (by omega)
      have hold := hdone i' j' hj' hlex' hi'
      have hold₅ : IntAbove w y₅.mem (y₅.mem (f + 4 + (i' * N + j')))
          (liftEntry HP ET prs Δ ⟨i', hi'⟩ j') F₀ F₅ := by
        rw [hmy₅ _ (by omega)]
        exact (hold.mono_mem fun b hb => hmy₅ b hb).mono hFyF₅
      wram_simp
      exact hold₅.update_of_lt hcellF₀

/-- The registers written by the loop over the rows. -/
def rowRegs : List (Fin 88) :=
  [tt, addr, phit, rr, tmp, pe, pprod, acc, frontier, rp, v, jj, hrow, ii]

/-- The invariant of the loop over the rows. -/
def RowsInv (w : ℕ) {k : ℕ} (HP : Matrix (Fin k) (Fin k) ℤ) (ET : IntTable) (prs : List ℕ)
    (Δ : ℤ) (N f F₀ EA : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 88) (i : ℕ) (y : Data 88) : Prop :=
  (∀ q : Fin 88, 57 ≤ q.val → q ∉ rowRegs → y.regs q = x₀.regs q) ∧ F₀ ≤ y.regs frontier ∧
    y.regs frontier ≤ F₀ + i * N * EA ∧ (∀ a < f, y.mem a = M₀ a) ∧
    y.mem f = 0 ∧ y.mem (f + 1) = 0 ∧ y.mem (f + 2) = k ∧ y.mem (f + 3) = N ∧
    ∀ i' < i, ∀ j' < N, CellDone w HP ET prs Δ N f F₀ y.mem (y.regs frontier) i' j'

private theorem row_step {w : ℕ} (hw : 2 ≤ w) {k N H S pH pR tA pD f F₀ : ℕ}
    {HP : Matrix (Fin k) (Fin k) ℤ} {ET : IntTable} {prs : List ℕ} {Δ : ℤ} {M₀ : ℕ → ℕ}
    {x₀ : Data 88} (hF₀ : F₀ = f + 4 + k * N)
    (hH : ∀ a b, (HP a b).natAbs ≤ H) (hS : ∀ r c, (ET.entry r c).natAbs ≤ S)
    (hΔS : Δ.natAbs ≤ S) (hΔ0 : Δ ≠ 0)
    (hHP : IntMatTableAt w M₀ pH HP f) (hET : IntTableAt w M₀ tA ET f) (hETc : ET.numCols = N)
    (hprs : WordsAt M₀ pR prs f) (hprl : prs.length = k) (hprlt : ∀ r ∈ prs, r < ET.numRows)
    (hΔ : IntAt w M₀ pD Δ f)
    (hx₀prow : x₀.regs prow = pR) (hx₀nc : x₀.regs ncol = N) (hx₀tb : x₀.regs tbase = tA + 2)
    (hx₀beta : x₀.regs beta = radix w) (hx₀half : x₀.regs half = w / 2)
    (hx₀one : x₀.regs one = 1) (hx₀kr : x₀.regs kr = k) (hx₀pz : x₀.regs pz = f)
    (hx₀ob : x₀.regs obase = f + 4) (hx₀sgn : x₀.regs sgn = if Δ < 0 then 1 else 0)
    (hx₀dpos : x₀.regs dpos = pD + 1) (hx₀hb : x₀.regs hbase = pH + 2)
    (hfit : Fits w (F₀ + k * N * entryAlloc k (sizeL k H S))) (y : Data 88)
    (hy : RowsInv w HP ET prs Δ N f F₀ (entryAlloc k (sizeL k H S)) M₀ x₀ (y.regs ii) y)
    (hi : y.regs ii < k) :
    ∃ z, ExecWithin w rowBody y z (rowTime k N (sizeL k H S)) ∧
      RowsInv w HP ET prs Δ N f F₀ (entryAlloc k (sizeL k H S)) M₀ x₀ (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨L, hL⟩ : ∃ L, sizeL k H S = L := ⟨_, rfl⟩
  rw [hL] at hfit hy ⊢
  obtain ⟨hfz, hF₀y, hyF, hyM, hyf0, hyf1, hyf2, hyf3, hdone⟩ := hy
  obtain ⟨iv, hiv⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
  rw [hiv] at hi hyF hdone ⊢
  have hfr : ∀ q : Fin 88, q ∉ rowRegs → 57 ≤ q.val → y.regs q = x₀.regs q :=
    fun q hq hq' => hfz q hq' hq
  have hykr : y.regs kr = k := hfr kr (by decide) (by decide) |>.trans hx₀kr
  have hyhb : y.regs hbase = pH + 2 := hfr hbase (by decide) (by decide) |>.trans hx₀hb
  have hyone : y.regs one = 1 := hfr one (by decide) (by decide) |>.trans hx₀one
  have hync : y.regs ncol = N := hfr ncol (by decide) (by decide) |>.trans hx₀nc
  have hHsz := (intMatTableAt_iff.1 hHP).1
  have hrowk : iv * k + k ≤ k * k := by
    have := Nat.mul_le_mul_right k (show iv + 1 ≤ k by omega)
    rw [Nat.succ_mul] at this; exact this
  have hf₁ : Fits w (iv * k) := hfit.of_le (by omega)
  have hf₂ : Fits w (pH + 2 + iv * k) := hfit.of_le (by omega)
  have hf₃ : Fits w (iv + 1) := hfit.of_le (by
    have : iv + 1 ≤ k := hi
    have : k ≤ k * k := Nat.le_mul_self k
    omega)
  unfold rowBody
  wram_exec [hiv, hykr, hyhb]
  refine WP.name fun y₁ hy₁ => ?_
  have hI : EntryInv w HP ET prs Δ N f F₀ (entryAlloc k L) pH iv M₀ y₁ (y₁.regs jj) y₁ := by
    have hjj : y₁.regs jj = 0 := by subst hy₁; wram_simp
    rw [hjj]
    refine ⟨fun _ _ _ => rfl, hjj, by subst hy₁; wram_simp, by subst hy₁; wram_simp; exact hF₀y,
      by subst hy₁; wram_simp; exact hyF,
      fun a ha => by subst hy₁; wram_simp; exact hyM a ha,
      by subst hy₁; wram_simp; exact hyf0, by subst hy₁; wram_simp; exact hyf1,
      by subst hy₁; wram_simp; exact hyf2, by subst hy₁; wram_simp; exact hyf3,
      fun i' j' hj' hlex => ?_⟩
    rcases hlex with h | ⟨-, h⟩
    · subst hy₁; wram_simp; exact hdone i' h j' hj'
    · omega
  have e₁ : y₁.regs ncol = N ∧ y₁.regs jj = 0 := by
    subst hy₁; refine ⟨?_, ?_⟩ <;> wram_simp [hync]
  obtain ⟨e₁₁, e₁₂⟩ := e₁
  have hy₁fz : ∀ q : Fin 88, 57 ≤ q.val → q ∉ entryRegs → y₁.regs q = x₀.regs q →
      True := fun _ _ _ _ => trivial
  obtain ⟨z, hz, hzI, -⟩ := ExecWithin.loop_count (index := jj) (limit := ncol) (N := N)
    (T := entryTime k L) (body := entryBody)
    (fun j y => EntryInv w HP ET prs Δ N f F₀ (entryAlloc k L) pH iv M₀ y₁ j y)
    (fun y hy => (hy.1 ncol (by decide) (by decide)).trans e₁₁)
    (fun y hy hj => by
      have e : ∀ q : Fin 88, q ∉ rowRegs → 57 ≤ q.val → y₁.regs q = x₀.regs q := by
        intro q hq hq'
        have hq'' := hq
        simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq''
        obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃, b₁₄⟩ := hq''
        subst hy₁; wram_simp; exact hfr q hq hq'
      have := entry_step hw (H := H) (S := S) (pH := pH) (i := iv) hi hF₀ hH hS hΔS hΔ0 hHP hET
        hETc hprs hprl hprlt hΔ
        ((e prow (by decide) (by decide)).trans hx₀prow) ((e ncol (by decide) (by decide)).trans hx₀nc)
        ((e tbase (by decide) (by decide)).trans hx₀tb)
        ((e beta (by decide) (by decide)).trans hx₀beta)
        ((e half (by decide) (by decide)).trans hx₀half)
        ((e one (by decide) (by decide)).trans hx₀one) ((e kr (by decide) (by decide)).trans hx₀kr)
        ((e pz (by decide) (by decide)).trans hx₀pz) ((e obase (by decide) (by decide)).trans hx₀ob)
        ((e sgn (by decide) (by decide)).trans hx₀sgn)
        ((e dpos (by decide) (by decide)).trans hx₀dpos)
        (by subst hy₁; wram_simp [hiv])
        (by rw [hL]; exact hfit) y (by rw [hL]; exact hy) hj
      rw [hL] at this
      exact this) (by omega) hI
  rw [e₁₂, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  obtain ⟨hzfz, hzjj, hzhrow, hzF₀, hzF, hzM, hzf0, hzf1, hzf2, hzf3, hzdone⟩ := hzI
  have hzii : z.regs ii = iv := by
    rw [hzfz ii (by decide) (by decide)]; subst hy₁; wram_simp [hiv]
  have hzone : z.regs one = 1 := by
    rw [hzfz one (by decide) (by decide)]; subst hy₁; wram_simp [hyone]
  wram_exec [hzii, hzone]
  refine ⟨by unfold rowTime; omega, ⟨fun q hq hS' => ?_, by wram_simp; exact hzF₀,
    by wram_simp; rw [Nat.succ_mul]; omega,
    fun a ha => by wram_simp; exact hzM a ha, by wram_simp; exact hzf0, by wram_simp; exact hzf1,
    by wram_simp; exact hzf2, by wram_simp; exact hzf3, fun i' hi' j' hj' => ?_⟩, by wram_simp⟩
  · have hS'' := hS'
    simp only [rowRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS''
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃, b₁₄⟩ := hS''
    have hnot : q ∉ entryRegs := by
      simp only [entryRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂⟩
    wram_simp
    rw [hzfz q hq hnot]; subst hy₁; wram_simp; exact hfz q hq hS'
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | rfl
    · exact hzdone i' j' hj' (Or.inl h)
    · exact hzdone i' j' hj' (Or.inr ⟨rfl, hj'⟩)

/-- **The lift on the word RAM.** For a `k × k` integer matrix `H_P` at `ph` (`IntMatTableAt`), an
integer table `E` at `tA` with `N` columns (first pointer cell in `tbase`), a word array `prs` of
`k` row indices of `E` at `prow`, and a nonzero integer `Δ` at `pdet`, all below the frontier `f`,
with `|H_P| ≤ H`, `|E|, |Δ| ≤ S`, the program writes at `f + 2` the `k × N` table of the numerators
of `(Σₜ H_P i t E (prs t) j) / Δ` (`liftEntry`), within `time k N L` instructions and
`alloc k N L` cells for `L = sizeL k H S`. Memory below `f` and the input registers are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 88) {k N H S pR tA pD f : ℕ}
    {HP : Matrix (Fin k) (Fin k) ℤ} {ET : IntTable} {prs : List ℕ} {Δ : ℤ}
    (hH : ∀ a b, (HP a b).natAbs ≤ H) (hS : ∀ r c, (ET.entry r c).natAbs ≤ S)
    (hΔS : Δ.natAbs ≤ S) (hΔ0 : Δ ≠ 0)
    (hHP : IntMatTableAt w x.mem (x.regs ph) HP f) (hET : IntTableAt w x.mem tA ET f)
    (hETc : ET.numCols = N) (hprs : WordsAt x.mem pR prs f) (hprl : prs.length = k)
    (hprlt : ∀ r ∈ prs, r < ET.numRows) (hΔ : IntAt w x.mem pD Δ f)
    (hprow : x.regs prow = pR) (hnc : x.regs ncol = N) (htb : x.regs tbase = tA + 2)
    (hpdet : x.regs pdet = pD) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hfit : Fits w (f + alloc k N (sizeL k H S))) :
    ∃ y, ExecWithin w program x y (time k N (sizeL k H S)) ∧ y.regs res = f + 2 ∧
      IntMatTableAt w y.mem (f + 2) (Matrix.of fun (i : Fin k) (j : Fin N) =>
        liftEntry HP ET prs Δ i j) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc k N (sizeL k H S) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs ph = x.regs ph ∧ y.regs prow = pR ∧ y.regs ncol = N ∧ y.regs tbase = tA + 2 ∧
      y.regs pdet = pD := by
  obtain ⟨L, hL⟩ : ∃ L, sizeL k H S = L := ⟨_, rfl⟩
  rw [hL] at hfit ⊢
  obtain ⟨pH, hpH⟩ : ∃ p, x.regs ph = p := ⟨_, rfl⟩
  rw [hpH] at hHP ⊢
  obtain ⟨hHsz, hHr, -, -⟩ := intMatTableAt_iff.1 hHP
  have hΔf : pD < f := hΔ.lt
  have hsgn : x.mem pD = if Δ < 0 then 1 else 0 := hΔ.1
  unfold alloc at hfit ⊢
  have hk : k ≤ k * k := Nat.le_mul_self k
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hf₁ : Fits w (pH + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 2 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 2 + 2) := hfit.of_le (by omega)
  have hf₆ : Fits w (k * N) := hfit.of_le (by omega)
  have hf₇ : Fits w (f + 2 + 2 + k * N) := hfit.of_le (by omega)
  have hf₈ : Fits w (pD + 1) := hfit.of_le (by omega)
  have hsgn' : x.mem pD = if Δ < 0 then 1 else 0 := hsgn
  unfold program
  wram_exec [hpH, hHr, hf, hnc, hpdet, hsgn']
  refine WP.name fun x₀ hx₀ => ?_
  have hm₀ : ∀ a < f, x₀.mem a = x.mem a := fun a ha => by subst hx₀; wram_simp
  have e : x₀.regs prow = pR ∧ x₀.regs ncol = N ∧ x₀.regs tbase = tA + 2 ∧
      x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧ x₀.regs one = 1 ∧ x₀.regs kr = k ∧
      x₀.regs pz = f ∧ x₀.regs obase = f + 4 ∧ x₀.regs sgn = (if Δ < 0 then 1 else 0) ∧
      x₀.regs dpos = pD + 1 ∧ x₀.regs hbase = pH + 2 ∧ x₀.regs ii = 0 ∧ x₀.regs res = f + 2 ∧
      x₀.regs frontier = f + 4 + k * N ∧ x₀.regs ph = pH ∧ x₀.regs pdet = pD := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hprow, hnc, htb, hbeta, hhalf, hpH, hf, hpdet]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅, e₁₆, e₁₇⟩ := e
  have hHP₀ : IntMatTableAt w x₀.mem pH HP f := hHP.mono_mem hm₀
  have hET₀ : IntTableAt w x₀.mem tA ET f := hET.mono_mem hm₀
  have hprs₀ : WordsAt x₀.mem pR prs f := hprs.mono_mem hm₀
  have hΔ₀ : IntAt w x₀.mem pD Δ f := hΔ.mono_mem hm₀
  have hI : RowsInv w HP ET prs Δ N f (f + 4 + k * N) (entryAlloc k L) x₀.mem x₀ (x₀.regs ii) x₀ := by
    rw [e₁₃]
    refine ⟨fun _ _ _ => rfl, by rw [e₁₅], by rw [e₁₅]; omega, fun _ _ => rfl, ?_, ?_, ?_, ?_,
      fun i' hi' => absurd hi' (by omega)⟩ <;> (subst hx₀; wram_simp [hHr, hnc])
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := kr) (N := k)
    (T := rowTime k N L) (body := rowBody)
    (fun i y => RowsInv w HP ET prs Δ N f (f + 4 + k * N) (entryAlloc k L) x₀.mem x₀ i y)
    (fun y hy => (hy.1 kr (by decide) (by decide)).trans e₇)
    (fun y hy hi => by
      have := row_step hw (H := H) (S := S) (pH := pH) rfl hH hS hΔS hΔ0 hHP₀ hET₀ hETc hprs₀ hprl
        hprlt hΔ₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂
        (by rw [hL]; exact hfit.of_le (by omega)) y (by rw [hL]; exact hy) hi
      rw [hL] at this
      exact this) (by omega) hI
  rw [e₁₃, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hyfz, hyF₀, hyF, hyM, hyf0, hyf1, hyf2, hyf3, hydone⟩ := hyI
  have k : y.regs res = f + 2 ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs ph = pH ∧
      y.regs prow = pR ∧ y.regs ncol = N ∧ y.regs tbase = tA + 2 ∧ y.regs pdet = pD := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hyfz _ (by decide) (by decide)]
    exacts [e₁₄, e₄, e₅, e₁₆, e₁, e₂, e₃, e₁₇]
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := k
  refine ⟨by unfold time; omega, k₁, ?_, by omega, by omega, fun a ha => by
    rw [hyM a ha, hm₀ a ha], k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩
  refine intMatTableAt_iff.2 ⟨by omega, hyf2, hyf3, fun i j => ?_⟩
  have := hydone i i.2 j j.2 i.2
  rw [show f + 2 + 2 + ((i : ℕ) * N + j) = f + 4 + ((i : ℕ) * N + j) by omega]
  exact this.2

/-- `HNFLift.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 88 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {k N H S pR tA pD f : ℕ} {HP : Matrix (Fin k) (Fin k) ℤ} {ET : IntTable} {prs : List ℕ}
    {Δ : ℤ} (hH : ∀ a b, (HP a b).natAbs ≤ H) (hS : ∀ r c, (ET.entry r c).natAbs ≤ S)
    (hΔS : Δ.natAbs ≤ S) (hΔ0 : Δ ≠ 0)
    (hHP : IntMatTableAt w x.mem (x.regs (g ph)) HP f) (hET : IntTableAt w x.mem tA ET f)
    (hETc : ET.numCols = N) (hprs : WordsAt x.mem pR prs f) (hprl : prs.length = k)
    (hprlt : ∀ r ∈ prs, r < ET.numRows) (hΔ : IntAt w x.mem pD Δ f)
    (hprow : x.regs (g prow) = pR) (hnc : x.regs (g ncol) = N)
    (htb : x.regs (g tbase) = tA + 2) (hpdet : x.regs (g pdet) = pD)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hfit : Fits w (f + alloc k N (sizeL k H S))) :
    ∃ y, ExecWithin w (program.rename g) x y (time k N (sizeL k H S)) ∧
      y.regs (g res) = f + 2 ∧
      IntMatTableAt w y.mem (f + 2) (Matrix.of fun (i : Fin k) (j : Fin N) =>
        liftEntry HP ET prs Δ i j) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc k N (sizeL k H S) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g ph) = x.regs (g ph) ∧ y.regs (g prow) = pR ∧ y.regs (g ncol) = N ∧
      y.regs (g tbase) = tA + 2 ∧ y.regs (g pdet) = pD ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hH hS hΔS hΔ0 hHP hET hETc hprs hprl hprlt hΔ
      hprow hnc htb hpdet hbeta hhalf hf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

end HNFLift

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix

/-! ### The back of the Hermite normal form -/

namespace HNFBack

/-- The source base of `HNFGather`. -/
abbrev gSb : Fin 107 := 0
/-- The stride of `HNFGather`. -/
abbrev gStride : Fin 107 := 1
/-- The column array of `HNFGather`. -/
abbrev gCols : Fin 107 := 2
/-- The dimension of `HNFGather`. -/
abbrev gNn : Fin 107 := 3
/-- The frontier of `HNFGather`. -/
abbrev gFrontier : Fin 107 := 4
/-- The result of `HNFGather`. -/
abbrev gRes : Fin 107 := 5
/-- The table of `HNFRedLoop`. -/
abbrev rlPm : Fin 107 := 70
/-- The radix of `HNFRedLoop`. -/
abbrev rlBeta : Fin 107 := 71
/-- The half width of `HNFRedLoop`. -/
abbrev rlHalf : Fin 107 := 72
/-- The frontier of `HNFRedLoop`. -/
abbrev rlFrontier : Fin 107 := 73
/-- The result of `HNFRedLoop`. -/
abbrev rlRes : Fin 107 := 74
/-- The table `H_P` of `HNFLift`. -/
abbrev lPh : Fin 107 := 57
/-- The table base of `HNFLift`. -/
abbrev lTbase : Fin 107 := 58
/-- The number of columns of `HNFLift`. -/
abbrev lNcol : Fin 107 := 59
/-- The pivot rows of `HNFLift`. -/
abbrev lProw : Fin 107 := 60
/-- The pivot determinant of `HNFLift`. -/
abbrev lPdet : Fin 107 := 61
/-- The radix of `HNFLift`. -/
abbrev lBeta : Fin 107 := 62
/-- The half width of `HNFLift`. -/
abbrev lHalf : Fin 107 := 63
/-- The frontier of `HNFLift`. -/
abbrev lFrontier : Fin 107 := 64
/-- The result of `HNFLift`. -/
abbrev lRes : Fin 107 := 65
/-- Input: the address of the table of `L` (preserved). -/
abbrev pl : Fin 107 := 88
/-- Input: the address of the state of the elimination (preserved). -/
abbrev sq : Fin 107 := 89
/-- The radix (preserved). -/
abbrev beta : Fin 107 := 90
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 107 := 91
/-- The frontier. -/
abbrev frontier : Fin 107 := 92
/-- Output: the address of the table of `H`. -/
abbrev res : Fin 107 := 93
/-- Constant one. -/
abbrev one : Fin 107 := 94
/-- Constant two. -/
abbrev two : Fin 107 := 95
/-- The dimension `k`. -/
abbrev kr : Fin 107 := 96
/-- The address of the identity word array. -/
abbrev pid : Fin 107 := 97
/-- The counter of the identity fill. -/
abbrev ii : Fin 107 := 98
/-- Address scratch. -/
abbrev addr : Fin 107 := 99
/-- The address of the table of `Lᵀ`. -/
abbrev pT : Fin 107 := 100
/-- The address of the table of `H_P`. -/
abbrev pH : Fin 107 := 101
/-- The address of the table of the state. -/
abbrev tab : Fin 107 := 102
/-- The address of the pivot determinant. -/
abbrev pdet : Fin 107 := 103
/-- The address of the word array of pivot rows. -/
abbrev prow : Fin 107 := 104
/-- The number of columns of the table of the state. -/
abbrev nc : Fin 107 := 105
/-- Scratch. -/
abbrev tmp : Fin 107 := 106

/-- One cell of the identity array. -/
def idBody : Code .standard 107 := ram[ addr ← pid + ii; *addr ← ii; ii ← ii + one ]

/-- The loop of the identity array. -/
def idLoop : Code .standard 107 := .loop (.lt ii kr) idBody

/-- **The back of the Hermite normal form**: from the normal form `L` of [KB79] and the final state
of the elimination, the identity array, the table of `Lᵀ` (`HNFGather`), its reduction above the
pivots `H_P` (`HNFRedLoop`), and the lift (`HNFLift`). -/
def program : Code .standard 107 := ram[
  one ← #1; two ← #2; kr ← *pl;
  pid ← frontier; ii ← #0; ⟪idLoop⟫; frontier ← pid + kr;
  gSb ← pl + two; gStride ← kr; gCols ← pid; gNn ← kr; gFrontier ← frontier;
  ⟪HNFGather.program.rename (natBank (by norm_num))⟫;
  pT ← gRes; frontier ← gFrontier;
  rlPm ← pT; rlBeta ← beta; rlHalf ← half; rlFrontier ← frontier;
  ⟪HNFRedLoop.program.rename (natBank (by norm_num))⟫;
  pH ← rlRes; frontier ← rlFrontier;
  tab ← *sq; addr ← sq + one; pdet ← *addr; addr ← addr + one; addr ← addr + one; prow ← *addr;
  addr ← tab + one; nc ← *addr; tmp ← tab + two;
  lPh ← pH; lTbase ← tmp; lNcol ← nc; lProw ← prow; lPdet ← pdet; lBeta ← beta; lHalf ← half;
  lFrontier ← frontier;
  ⟪HNFLift.program.rename (natBank (by norm_num))⟫;
  res ← lRes; frontier ← lFrontier ]

/-- The instruction bound. -/
def time (k N R S : ℕ) : ℕ :=
  5 * k + HNFGather.time k + HNFRedLoop.time k (Nat.log 2 R + 1) +
    HNFLift.time k N (HNFLift.sizeL k R S) + 60

/-- The cells allocated at the frontier. -/
def alloc (k N R S : ℕ) : ℕ :=
  k + 2 + k * k + HNFRedLoop.alloc k (Nat.log 2 R + 1) + HNFLift.alloc k N (HNFLift.sizeL k R S)

/-- The identity array. -/
private theorem id_exec {w : ℕ} (x : Data 107) {k F : ℕ} (hkr : x.regs kr = k)
    (hone : x.regs one = 1) (hpid : x.regs pid = F) (hii : x.regs ii = 0) (hfit : Fits w (F + k)) :
    ∃ y, ExecWithin w idLoop x y (k * 5 + 2) ∧ (∀ a, a < F → y.mem a = x.mem a) ∧
      WordsAt y.mem F (List.ofFn fun a : Fin k => (a : ℕ)) (F + k) ∧
      ∀ q : Fin 107, q ≠ ii → q ≠ addr → y.regs q = x.regs q := by
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := kr) (N := k) (T := 3)
    (body := idBody)
    (fun i y => (∀ a, a < F → y.mem a = x.mem a) ∧ (∀ a < i, y.mem (F + a) = a) ∧
      ∀ q : Fin 107, q ≠ ii → q ≠ addr → y.regs q = x.regs q)
    (fun y hy => (hy.2.2 kr (by decide) (by decide)).trans hkr)
    (fun y hy hi => by
      obtain ⟨hm, hd, hr⟩ := hy
      obtain ⟨iv, hiv⟩ : ∃ v, y.regs ii = v := ⟨_, rfl⟩
      rw [hiv] at hd hi ⊢
      have hyp : y.regs pid = F := (hr pid (by decide) (by decide)).trans hpid
      have hyo : y.regs one = 1 := (hr one (by decide) (by decide)).trans hone
      have h₁ : Fits w (F + iv) := hfit.of_le (by omega)
      have h₂ : Fits w (iv + 1) := hfit.of_le (by omega)
      unfold idBody
      wram_exec [hyp, hiv, hyo]
      refine ⟨⟨fun a ha => ?_, fun a ha => ?_, fun q b₁ b₂ => ?_⟩, by wram_simp⟩
      · wram_simp; exact hm a ha
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | rfl
        · wram_simp; exact hd a h
        · wram_simp
      · wram_simp; exact hr q b₁ b₂) (by omega)
    ⟨fun _ _ => rfl, fun a ha => absurd ha (by omega), fun _ _ _ => rfl⟩
  rw [hii, Nat.sub_zero] at hy
  obtain ⟨hm, hd, hr⟩ := hyI
  refine ⟨y, hy.mono (by omega), hm, ⟨by rw [List.length_ofFn], fun a ha => ?_⟩, hr⟩
  rw [List.length_ofFn] at ha
  rw [hd a ha]
  simp [List.getD_eq_getElem?_getD, ha]

/-- **The back of the Hermite normal form on the word RAM.** For a `k × k` integer matrix `L` at
`pl` with nonzero diagonal, whose transpose has reduction stages bounded by `R`, and a state `st` of
the elimination at `sq` (`BareissStateAt`) with `k` pivot rows, `N` columns, nonzero pivot
determinant and entries bounded by `S`, all below the frontier `f`, the program writes the table of
the numerators of `(Σₜ H_P i t E (prs t) j) / Δ` for `H_P = hnfReduceUpTo id Lᵀ k`, within
`time k N R S` instructions and `alloc k N R S` cells. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 107) {k N R S f : ℕ} {L : Matrix (Fin k) (Fin k) ℤ}
    {st : BareissState} (hdiag : ∀ j, L j j ≠ 0)
    (hR : ∀ s ≤ k, ∀ a b, (hnfReduceUpTo id Lᵀ s a b).natAbs ≤ R)
    (hlen : st.pivotRows.length = k) (hrows : ∀ r ∈ st.pivotRows, r < st.table.numRows)
    (hcols : st.table.numCols = N) (hΔ0 : st.pivotDet ≠ 0)
    (hS : ∀ r c, (st.table.entry r c).natAbs ≤ S) (hΔS : st.pivotDet.natAbs ≤ S)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hL : IntMatTableAt w x.mem (x.regs pl) L f) (hst : BareissStateAt w x.mem (x.regs sq) st f)
    (hfit : Fits w (f + alloc k N R S)) :
    ∃ y, ExecWithin w program x y (time k N R S) ∧
      IntMatTableAt w y.mem (y.regs res) (Matrix.of fun (i : Fin k) (j : Fin N) =>
        HNFLift.liftEntry (hnfReduceUpTo id Lᵀ k) st.table st.pivotRows st.pivotDet i j)
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc k N R S ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨pL, hpL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ q, x.regs sq = q := ⟨_, rfl⟩
  rw [hpL] at hL
  rw [hQ] at hst
  obtain ⟨hLsz, hLr, -, -⟩ := intMatTableAt_iff.1 hL
  obtain ⟨hQf, hstT, hstD, -, -, hstR, -, -⟩ := hst
  obtain ⟨tA, htA⟩ : ∃ t, x.mem Q = t := ⟨_, rfl⟩
  obtain ⟨pD, hpD⟩ : ∃ p, x.mem (Q + 1) = p := ⟨_, rfl⟩
  obtain ⟨pR, hpR⟩ : ∃ p, x.mem (Q + 3) = p := ⟨_, rfl⟩
  rw [htA] at hstT
  rw [hpD] at hstD
  rw [hpR] at hstR
  have hTc : x.mem (tA + 1) = N := hstT.2.2.2.1.trans hcols
  have htAf : tA + 1 < f := hstT.lt
  unfold alloc at hfit ⊢
  unfold time
  have hk : k ≤ k * k := Nat.le_mul_self k
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hfF : Fits w (f + k) := hfit.of_le (by omega)
  have hfpl : Fits w (pL + 2) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpL, hLr, hf]
  refine WP.name fun x₁ hx₁ => ?_
  wram_call (id_exec (w := w) x₁ (k := k) (F := f) (by subst hx₁; wram_simp [hLr])
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp) hfF)
    with x₂ ⟨hm₂, hid₂, hr₂⟩
  have k₂ : x₂.regs pid = f ∧ x₂.regs kr = k ∧ x₂.regs two = 2 ∧ x₂.regs pl = pL ∧
      x₂.regs beta = radix w ∧ x₂.regs half = w / 2 ∧ x₂.regs sq = Q ∧ x₂.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hr₂ _ (by decide) (by decide)]; subst hx₁; wram_simp [hf, hLr, hpL, hbeta, hhalf, hQ])
  obtain ⟨k₂pid, k₂kr, k₂two, k₂pl, k₂beta, k₂half, k₂sq, k₂one⟩ := k₂
  have hm₂' : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha]; subst hx₁; rfl
  wram_exec [k₂pid, k₂kr, k₂pl, k₂two]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = x₂.mem := by subst hx₃; rfl
  have hfG : Fits w (f + k + 2 + k * k) := hfit.of_le (by omega)
  have hL₃ : IntMatTableAt w x₃.mem pL L (f + k) :=
    (hL.mono_mem fun a ha => by rw [em₃, hm₂' a ha]).mono (by omega)
  wram_call (HNFGather.exec (x₃.comap (natBank (k := 16) (n := 107) (by norm_num)))
    (n := k) (l := k) (src := pL) (f := f + k) (M := L) (P := id)
    (by show x₃.regs gSb = pL + 2; subst hx₃; wram_simp [k₂pl, k₂two])
    (by show x₃.regs gStride = k; subst hx₃; wram_simp [k₂kr])
    (by show x₃.regs gNn = k; subst hx₃; wram_simp [k₂kr])
    (by show x₃.regs gFrontier = f + k; subst hx₃; wram_simp [k₂pid, k₂kr])
    hL₃
    (by show WordsAt x₃.mem (x₃.regs gCols) _ (f + k); rw [em₃]; subst hx₃; wram_simp [k₂pid]
        exact hid₂)
    hfG)
    renamed (natBank_injective _) with x₄ ⟨⟨hres₄, hmat₄, hfr₄, hm₄, -, -, -, -⟩, hout₄⟩
  replace hres₄ : x₄.regs gRes = f + k := hres₄
  replace hfr₄ : x₄.regs gFrontier = f + k + 2 + k * k := hfr₄
  replace hmat₄ : IntMatTableAt w x₄.mem (f + k) Lᵀ (f + k + 2 + k * k) := by
    have := hmat₄
    rw [Matrix.submatrix_id_id] at this
    exact hfr₄ ▸ this
  have g₄ : ∀ q : Fin 107, 16 ≤ q.val → x₄.regs q = x₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have k₄ : x₄.regs beta = radix w ∧ x₄.regs half = w / 2 ∧ x₄.regs sq = Q ∧
      x₄.regs one = 1 ∧ x₄.regs two = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g₄ _ (by decide)]; subst hx₃; wram_simp [k₂beta, k₂half, k₂sq, k₂one, k₂two])
  obtain ⟨k₄beta, k₄half, k₄sq, k₄one, k₄two⟩ := k₄
  have hm₄' : ∀ a < f, x₄.mem a = x.mem a := fun a ha => by
    rw [hm₄ a (by omega), em₃, hm₂' a ha]
  wram_exec [hres₄, hfr₄, k₄beta, k₄half]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = x₄.mem := by subst hx₅; rfl
  have hfR : Fits w (f + k + 2 + k * k + HNFRedLoop.alloc k (Nat.log 2 R + 1)) :=
    hfit.of_le (by omega)
  wram_call (HNFRedLoop.exec hw (x₅.comap (natBank (k := 79) (n := 107) (by norm_num)))
    (n := k) (R := R) (f := f + k + 2 + k * k) (M := Lᵀ)
    (fun j => by rw [Matrix.transpose_apply]; exact hdiag j) hR
    (by show x₅.regs rlBeta = radix w; subst hx₅; wram_simp [k₄beta])
    (by show x₅.regs rlHalf = w / 2; subst hx₅; wram_simp [k₄half])
    (by show x₅.regs rlFrontier = f + k + 2 + k * k; subst hx₅; wram_simp [hfr₄])
    (by show IntMatTableAt w x₅.mem (x₅.regs rlPm) _ _; rw [em₅]; subst hx₅; wram_simp [hres₄]
        exact hmat₄)
    hfR)
    renamed (natBank_injective _) with x₆ ⟨⟨hmat₆, hF₆₁, hF₆₂, hm₆, -, -, -⟩, hout₆⟩
  obtain ⟨PH, hPH⟩ : ∃ p, x₆.regs rlRes = p := ⟨_, rfl⟩
  obtain ⟨F₆, hF₆⟩ : ∃ F, x₆.regs rlFrontier = F := ⟨_, rfl⟩
  replace hmat₆ : IntMatTableAt w x₆.mem PH (hnfReduceUpTo id Lᵀ k) F₆ := hPH ▸ hF₆ ▸ hmat₆
  replace hF₆₁ : f + k + 2 + k * k ≤ F₆ := hF₆ ▸ hF₆₁
  replace hF₆₂ : F₆ ≤ f + k + 2 + k * k + HNFRedLoop.alloc k (Nat.log 2 R + 1) := hF₆ ▸ hF₆₂
  have g₆ : ∀ q : Fin 107, 79 ≤ q.val → x₆.regs q = x₅.regs q := fun q hq =>
    hout₆ q (natBank_ne _ hq)
  have k₆ : x₆.regs beta = radix w ∧ x₆.regs half = w / 2 ∧ x₆.regs sq = Q ∧
      x₆.regs one = 1 ∧ x₆.regs two = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g₆ _ (by decide)]; subst hx₅; wram_simp [k₄beta, k₄half, k₄sq, k₄one, k₄two])
  obtain ⟨k₆beta, k₆half, k₆sq, k₆one, k₆two⟩ := k₆
  have hm₆' : ∀ a < f, x₆.mem a = x.mem a := fun a ha => by
    rw [hm₆ a (by omega), em₅, hm₄' a ha]
  have hrd₁ : x₆.mem Q = tA := by rw [hm₆' Q (by omega), htA]
  have hrd₂ : x₆.mem (Q + 1) = pD := by rw [hm₆' _ (by omega), hpD]
  have hrd₃ : x₆.mem (Q + 1 + 1 + 1) = pR := by rw [hm₆' _ (by omega), hpR]
  have hrd₄ : x₆.mem (tA + 1) = N := by rw [hm₆' _ (by omega), hTc]
  have hfQ : Fits w (Q + 1 + 1 + 1) := hfit.of_le (by omega)
  have hftA : Fits w (tA + 2) := hfit.of_le (by omega)
  wram_exec [hPH, hF₆, k₆sq, k₆one, hrd₁, hrd₂, hrd₃, hrd₄, k₆two, k₆beta, k₆half]
  refine WP.name fun x₇ hx₇ => ?_
  have em₇ : x₇.mem = x₆.mem := by subst hx₇; rfl
  have hmx : ∀ a < f, x₇.mem a = x.mem a := fun a ha => by rw [em₇, hm₆' a ha]
  have hFf : f ≤ F₆ := by omega
  have hfL : Fits w (F₆ + HNFLift.alloc k N (HNFLift.sizeL k R S)) := hfit.of_le (by omega)
  wram_call (HNFLift.exec hw (x₇.comap (natBank (k := 88) (n := 107) (by norm_num)))
    (k := k) (N := N) (H := R) (S := S) (pR := pR) (tA := tA) (pD := pD) (f := F₆)
    (HP := hnfReduceUpTo id Lᵀ k) (ET := st.table) (prs := st.pivotRows) (Δ := st.pivotDet)
    (hR k le_rfl) hS hΔS hΔ0
    (by show IntMatTableAt w x₇.mem (x₇.regs lPh) _ F₆; rw [em₇]; subst hx₇; wram_simp [hPH]
        exact hmat₆)
    ((hstT.mono_mem hmx).mono hFf) hcols ((hstR.mono_mem hmx).mono hFf) hlen hrows
    ((hstD.mono_mem hmx).mono hFf)
    (by show x₇.regs lProw = pR; subst hx₇; wram_simp)
    (by show x₇.regs lNcol = N; subst hx₇; wram_simp)
    (by show x₇.regs lTbase = tA + 2; subst hx₇; wram_simp)
    (by show x₇.regs lPdet = pD; subst hx₇; wram_simp)
    (by show x₇.regs lBeta = radix w; subst hx₇; wram_simp [k₆beta])
    (by show x₇.regs lHalf = w / 2; subst hx₇; wram_simp [k₆half])
    (by show x₇.regs lFrontier = F₆; subst hx₇; wram_simp [hF₆])
    hfL)
    renamed (natBank_injective _) with x₈ ⟨⟨hres₈, hmat₈, hF₈₁, hF₈₂, hm₈, -, -, -, -, -, -, -⟩,
      hout₈⟩
  obtain ⟨F₈, hF₈⟩ : ∃ F, x₈.regs lFrontier = F := ⟨_, rfl⟩
  replace hres₈ : x₈.regs lRes = F₆ + 2 := hres₈
  replace hmat₈ := hF₈ ▸ hmat₈
  replace hF₈₁ : F₆ ≤ F₈ := hF₈ ▸ hF₈₁
  replace hF₈₂ : F₈ ≤ F₆ + HNFLift.alloc k N (HNFLift.sizeL k R S) := hF₈ ▸ hF₈₂
  have g₈ : ∀ q : Fin 107, 88 ≤ q.val → x₈.regs q = x₇.regs q := fun q hq =>
    hout₈ q (natBank_ne _ hq)
  have k₈ : x₈.regs beta = radix w ∧ x₈.regs half = w / 2 := by
    refine ⟨?_, ?_⟩ <;> (rw [g₈ _ (by decide)]; subst hx₇; wram_simp [k₆beta, k₆half])
  obtain ⟨k₈beta, k₈half⟩ := k₈
  wram_exec [hres₈, hF₈]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hm₈ a (by omega), hmx a ha], by wram_simp [k₈beta],
    by wram_simp [k₈half]⟩
  wram_simp
  exact hmat₈

/-- `HNFBack.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 107 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {k N R S f : ℕ} {L : Matrix (Fin k) (Fin k) ℤ} {st : BareissState} (hdiag : ∀ j, L j j ≠ 0)
    (hR : ∀ s ≤ k, ∀ a b, (hnfReduceUpTo id Lᵀ s a b).natAbs ≤ R)
    (hlen : st.pivotRows.length = k) (hrows : ∀ r ∈ st.pivotRows, r < st.table.numRows)
    (hcols : st.table.numCols = N) (hΔ0 : st.pivotDet ≠ 0)
    (hS : ∀ r c, (st.table.entry r c).natAbs ≤ S) (hΔS : st.pivotDet.natAbs ≤ S)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hL : IntMatTableAt w x.mem (x.regs (g pl)) L f)
    (hst : BareissStateAt w x.mem (x.regs (g sq)) st f) (hfit : Fits w (f + alloc k N R S)) :
    ∃ y, ExecWithin w (program.rename g) x y (time k N R S) ∧
      IntMatTableAt w y.mem (y.regs (g res)) (Matrix.of fun (i : Fin k) (j : Fin N) =>
        HNFLift.liftEntry (hnfReduceUpTo id Lᵀ k) st.table st.pivotRows st.pivotDet i j)
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc k N R S ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hdiag hR hlen hrows hcols hΔ0 hS hΔS hbeta hhalf
      hf hL hst hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end HNFBack

end SingleExponentialLIP.WordRAM

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra Algorithm
open scoped Matrix Nat

/-! ### The output of `hnfRun` in terms of the word-RAM data -/

namespace HNFW

variable {k N : ℕ}

/-- `hnfRun` without leading entries in every row returns its input. -/
theorem hnfRun_of_not (O : SquareHNFOracle) (B : Matrix (Fin k) (Fin N) ℤ)
    (h : ¬∀ i, (hnfLead (hnfRref B i)).isSome) : O.hnfRun B = B := by
  rw [SquareHNFOracle.hnfRun_eq, SquareHNFOracle.hnfRunWith, dite_eq_right h]

/-- `hnfRun` with leading entries in every row: `hnfOfPivots` at the pivots `hnfPiv`. -/
theorem hnfRun_of_lead (O : SquareHNFOracle) (B : Matrix (Fin k) (Fin N) ℤ)
    (h : ∀ i, (hnfLead (hnfRref B i)).isSome) :
    O.hnfRun B = O.hnfOfPivots B (hnfRref B) (hnfPiv B h) := by
  rw [SquareHNFOracle.hnfRun_eq, SquareHNFOracle.hnfRunWith, dite_eq_left h]
  have hp : (fun i => (Vector.ofFn fun i => (hnfLead (hnfRref B i)).get (h i))[i]) =
      hnfPiv B h := by
    funext i
    simp [hnfPiv]
  exact congrArg (O.hnfOfPivots B (hnfRref B)) hp

/-- With leading entries in every row, the final state has `k` pivot rows. -/
theorem length_pivotRows_of_lead (B : Matrix (Fin k) (Fin N) ℤ)
    (h : ∀ i, (hnfLead (hnfRref B i)).isSome) : (hnfState B).pivotRows.length = k := by
  have hle : (hnfState B).pivotRows.length ≤ k :=
    (bareissInv_pivotRows_length_le (hnfState_inv B)).trans (Nat.min_le_left _ _)
  by_contra hne
  have hlt : (hnfState B).pivotRows.length < k := by omega
  have hz : hnfLead (hnfRref B ⟨k - 1, by omega⟩) = none :=
    hnfLead_eq_none_of fun j => hnfRref_eq_zero_of_le B (by show _ ≤ k - 1; omega) j
  have := h ⟨k - 1, by omega⟩
  rw [hz] at this
  exact Bool.false_ne_true this

/-- **The lift in exact arithmetic**: for `k` pivot rows, the entries of `H_P · hnfRref B` are the
quotients `(Σₜ H_P i t E t j) / Δ` of the final state. -/
theorem mul_hnfRref_apply (B : Matrix (Fin k) (Fin N) ℤ)
    (hlen : (hnfState B).pivotRows.length = k) (HP : Matrix (Fin k) (Fin k) ℤ) (i : Fin k)
    (j : Fin N) :
    (HP.map (Int.castRingHom ℚ) * hnfRref B) i j =
      Rat.divInt (HNFLift.partialSum HP (hnfState B).table (hnfState B).pivotRows i j k)
        (hnfState B).pivotDet := by
  rw [HNFLift.partial_k HP _ _ hlen, Matrix.mul_apply, Rat.divInt_eq_div]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.map_apply, hnfRref_apply, dite_eq_left (by rw [hlen]; exact t.2),
    Rat.divInt_eq_div, eq_intCast]
  ring

/-- **The output of `hnfOfPivots`** is the numerator table `liftEntry` of the word-RAM lift, for
`H_P = hnfReduceUpTo id (O.run B_Pᵀ)ᵀ k`. -/
theorem hnfOfPivots_eq (O : SquareHNFOracle) (B : Matrix (Fin k) (Fin N) ℤ)
    (h : ∀ i, (hnfLead (hnfRref B i)).isSome) :
    O.hnfOfPivots B (hnfRref B) (hnfPiv B h) =
      Matrix.of fun (i : Fin k) (j : Fin N) =>
        HNFLift.liftEntry (hnfReduceUpTo id (O.run (B.submatrix id (hnfPiv B h))ᵀ)ᵀ k)
          (hnfState B).table (hnfState B).pivotRows (hnfState B).pivotDet i j := by
  ext i j
  rw [SquareHNFOracle.hnfOfPivots, Matrix.of_apply, Matrix.of_apply, HNFLift.liftEntry,
    ← mul_hnfRref_apply B (length_pivotRows_of_lead B h)]
  rfl

/-! #### Sizes -/

/-- An integer is at most `2` to its bit length. -/
theorem natAbs_le_two_pow_intBitSize (z : ℤ) : z.natAbs ≤ 2 ^ intBitSize z :=
  (Nat.lt_pow_succ_log_self (by norm_num) _).le

/-- An entry's bit length is at most the size of the matrix. -/
theorem intBitSize_le_intMatSize {l : ℕ} (B : Matrix (Fin k) (Fin l) ℤ) (i : Fin k) (j : Fin l) :
    intBitSize (B i j) ≤ intMatSize B := by
  unfold intMatSize
  have h1 : intBitSize (B i j) ≤ ∑ j', intBitSize (B i j') :=
    Finset.single_le_sum (f := fun j' => intBitSize (B i j')) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have h2 : ∑ j', intBitSize (B i j') ≤ ∑ i', ∑ j', intBitSize (B i' j') :=
    Finset.single_le_sum (f := fun i' => ∑ j', intBitSize (B i' j')) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

/-- The entries of a matrix are at most `2` to its size. -/
theorem natAbs_le_two_pow_intMatSize {l : ℕ} (B : Matrix (Fin k) (Fin l) ℤ) (i : Fin k)
    (j : Fin l) : (B i j).natAbs ≤ 2 ^ intMatSize B :=
  (natAbs_le_two_pow_intBitSize _).trans
    (Nat.pow_le_pow_right (by norm_num) (intBitSize_le_intMatSize B i j))

/-- The entries of a matrix are at most `2` to its size, as integers. -/
theorem abs_le_two_pow_intMatSize {l : ℕ} (B : Matrix (Fin k) (Fin l) ℤ) (i : Fin k)
    (j : Fin l) : |B i j| ≤ ((2 ^ intMatSize B : ℕ) : ℤ) := by
  rw [← Int.natCast_natAbs]; exact_mod_cast natAbs_le_two_pow_intMatSize B i j

/-- The bound on the reduction stages, for a `k × k` normal form of [KB79] of a matrix with
entries at most `2^s`. -/
def stageBound (k s : ℕ) : ℕ := (hnfRedBound k ((k ! : ℤ) * ((2 ^ s : ℕ) : ℤ) ^ k)).toNat

/-- The bound on the entries of the elimination. -/
def elimBound (k N s : ℕ) : ℕ := stageEntryBound k N (2 ^ s)

/-- The bit-length parameter of the elimination. -/
def elimBits (k N s : ℕ) : ℕ := Nat.log 2 (elimBound k N s) + 1

/-- **Heights of the reduction stages** of the normal form `L = O.run B_Pᵀ`: for `B` with entries at
most `2^s` and leading entries in every row of `hnfRref B`, every stage of the reduction of `Lᵀ`
is bounded by `stageBound k s`, and the diagonal of `L` is positive. -/
theorem stage_bounds (O : SquareHNFOracle) (B : Matrix (Fin k) (Fin N) ℤ) {s : ℕ}
    (hs : ∀ i j, |B i j| ≤ ((2 ^ s : ℕ) : ℤ)) (h : ∀ i, (hnfLead (hnfRref B i)).isSome) :
    (∀ j, 0 < O.run (B.submatrix id (hnfPiv B h))ᵀ j j) ∧
      ∀ t ≤ k, ∀ a b, (hnfReduceUpTo id (O.run (B.submatrix id (hnfPiv B h))ᵀ)ᵀ t a b).natAbs ≤
        stageBound k s := by
  set A := (B.submatrix id (hnfPiv B h))ᵀ with hA
  have hdet : A.det ≠ 0 := by rw [hA, Matrix.det_transpose]; exact det_hnfPiv_ne_zero B h
  obtain ⟨hL, K, hK, hLK⟩ := O.spec A hdet
  have hAb : ∀ i j, |A i j| ≤ ((2 ^ s : ℕ) : ℤ) := fun i j => hs _ _
  refine ⟨fun j => hL.2.1 j, fun t _ a b => ?_⟩
  have hb : ∀ i c, |(O.run A)ᵀ i c| ≤ (k ! : ℤ) * ((2 ^ s : ℕ) : ℤ) ^ k := fun i c =>
    hL.abs_le_of_abs_le hK hLK hAb c i
  have hst := abs_hnfReduceUpTo_le (T := (O.run A)ᵀ) (fun i c hci => hL.1 c i hci)
    (fun i => hL.2.1 i) hb t a b
  unfold stageBound
  have h0 : 0 ≤ hnfRedBound k ((k ! : ℤ) * ((2 ^ s : ℕ) : ℤ) ^ k) := (abs_nonneg _).trans hst
  rw [← Int.toNat_natCast (hnfReduceUpTo id (O.run A)ᵀ t a b).natAbs]
  exact Int.toNat_le_toNat (by rw [Int.natCast_natAbs]; exact hst)

/-- **Heights of the elimination**: every entry of the final state, in range or not, and its pivot
determinant are at most `elimBound k N s` when the entries of `B` are at most `2^s`. -/
theorem elim_bounds (B : Matrix (Fin k) (Fin N) ℤ) {s : ℕ}
    (hs : ∀ i j, |B i j| ≤ ((2 ^ s : ℕ) : ℤ)) :
    (∀ r c, ((hnfState B).table.entry r c).natAbs ≤ elimBound k N s) ∧
      (hnfState B).pivotDet.natAbs ≤ elimBound k N s := by
  have hinv := hnfState_inv B
  have hb := bareissInv_entry_bound hinv (B := 2 ^ s) (fun i j => by
    rw [IntTable.toMatrix_apply, hnfIntTable_entry B i.2 j.2]; exact hs _ _)
  obtain ⟨hdr, hdc⟩ := hinv.dims
  refine ⟨fun r c => ?_, ?_⟩
  · by_cases hrc : r < k ∧ c < N
    · have := hb.1 ⟨r, hrc.1⟩ ⟨c, hrc.2⟩
      rw [← Int.natCast_natAbs] at this
      exact_mod_cast this
    · have hz : (hnfState B).table.entry r c = 0 := by
        have hWF := hinv.wellFormed
        unfold IntTable.entry
        exact Cslib.rowEntry_eq_zero_of_isTableShape hWF (by rw [hdr, hdc]; exact hrc)
      rw [hz]; exact Nat.zero_le _
  · have := hb.2
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this

/-! #### The program -/

variable {O : SquareHNFOracle}

/-- The bank of the cited program `C.code` (registers `0, …, C.r - 1`). -/
def gC (C : SquareHNFCode O) : Fin C.r → Fin (C.r + 150) := Fin.castLE (by omega)
/-- The bank of `HNFFront` (registers `0, …, 135`). -/
def gF (C : SquareHNFCode O) : Fin 136 → Fin (C.r + 150) := Fin.castLE (by omega)
/-- The bank of `HNFBack` (registers `0, …, 106`). -/
def gB (C : SquareHNFCode O) : Fin 107 → Fin (C.r + 150) := Fin.castLE (by omega)
/-- Input: the address of the table of `B` (preserved). -/
def pa (C : SquareHNFCode O) : Fin (C.r + 150) := ⟨C.r + 136, by omega⟩
/-- The radix (preserved). -/
def beta (C : SquareHNFCode O) : Fin (C.r + 150) := ⟨C.r + 137, by omega⟩
/-- The half width `w / 2` (preserved). -/
def half (C : SquareHNFCode O) : Fin (C.r + 150) := ⟨C.r + 138, by omega⟩
/-- The frontier. -/
def frontier (C : SquareHNFCode O) : Fin (C.r + 150) := ⟨C.r + 139, by omega⟩
/-- Output: the address of the table of the Hermite normal form. -/
def res (C : SquareHNFCode O) : Fin (C.r + 150) := ⟨C.r + 140, by omega⟩
/-- The address of the state of the elimination. -/
def sq (C : SquareHNFCode O) : Fin (C.r + 150) := ⟨C.r + 141, by omega⟩
/-- The address of the table of `B_Pᵀ`. -/
def bt (C : SquareHNFCode O) : Fin (C.r + 150) := ⟨C.r + 142, by omega⟩
/-- The address of the table of `L = O.run B_Pᵀ`. -/
def lres (C : SquareHNFCode O) : Fin (C.r + 150) := ⟨C.r + 143, by omega⟩
/-- Constant zero. -/
def zero (C : SquareHNFCode O) : Fin (C.r + 150) := ⟨C.r + 144, by omega⟩

/-- The bank of the cited program is injective. -/
theorem gC_injective (C : SquareHNFCode O) : (gC C).Injective := Fin.castLE_injective _
/-- The bank of `HNFFront` is injective. -/
theorem gF_injective (C : SquareHNFCode O) : (gF C).Injective := Fin.castLE_injective _
/-- The bank of `HNFBack` is injective. -/
theorem gB_injective (C : SquareHNFCode O) : (gB C).Injective := Fin.castLE_injective _

/-- **The row-style Hermite normal form on the word RAM** (`SquareHNFOracle.toHNFOracle`): the
front (`HNFFront`: elimination, leading entries, `B_Pᵀ`); if a row of the echelon form has no
leading entry, the input itself; otherwise the cited program `C.code` on `B_Pᵀ` and the back
(`HNFBack`: `Lᵀ`, reduction, lift). -/
def program (C : SquareHNFCode O) : Code .standard (C.r + 150) :=
  .seq (.op (.const (zero C) 0)) <|
  .seq (.op (.copy (gF C HNFFront.pa) (pa C))) <|
  .seq (.op (.copy (gF C HNFFront.beta) (beta C))) <|
  .seq (.op (.copy (gF C HNFFront.half) (half C))) <|
  .seq (.op (.copy (gF C HNFFront.frontier) (frontier C))) <|
  .seq (HNFFront.program.rename (gF C)) <|
  .seq (.op (.copy (frontier C) (gF C HNFFront.frontier))) <|
  .seq (.op (.copy (sq C) (gF C HNFFront.sq))) <|
  .seq (.op (.copy (bt C) (gF C HNFFront.pbt))) <|
  .branch (.eq (gF C HNFFront.flag) (zero C))
    (.op (.copy (res C) (pa C)))
    (.seq (.op (.copy (gC C C.pa) (bt C))) <|
     .seq (.op (.copy (gC C C.beta) (beta C))) <|
     .seq (.op (.copy (gC C C.half) (half C))) <|
     .seq (.op (.copy (gC C C.frontier) (frontier C))) <|
     .seq (C.code.rename (gC C)) <|
     .seq (.op (.copy (lres C) (gC C C.res))) <|
     .seq (.op (.copy (frontier C) (gC C C.frontier))) <|
     .seq (.op (.copy (gB C HNFBack.pl) (lres C))) <|
     .seq (.op (.copy (gB C HNFBack.sq) (sq C))) <|
     .seq (.op (.copy (gB C HNFBack.beta) (beta C))) <|
     .seq (.op (.copy (gB C HNFBack.half) (half C))) <|
     .seq (.op (.copy (gB C HNFBack.frontier) (frontier C))) <|
     .seq (HNFBack.program.rename (gB C)) <|
     .seq (.op (.copy (res C) (gB C HNFBack.res))) <|
     .op (.copy (frontier C) (gB C HNFBack.frontier)))

/-- The polynomial part of the instruction bound, for a `k × N` matrix of size `s`. -/
def polyTime (k N s : ℕ) : ℕ :=
  HNFFront.time k N (elimBits k N s) + HNFBack.time k N (stageBound k s) (elimBound k N s) + 50

/-- The polynomial part of the allocation. -/
def polyAlloc (k N s : ℕ) : ℕ :=
  HNFFront.alloc k N (elimBits k N s) + HNFBack.alloc k N (stageBound k s) (elimBound k N s)

/-- The contract's bound at the actual call argument `B_Pᵀ` (`0` if there is no call). -/
def callBound (C : SquareHNFCode O) (B : Matrix (Fin k) (Fin N) ℤ) : ℕ :=
  if h : ∀ i, (hnfLead (hnfRref B i)).isSome then
    citedPolyBound C.c (intMatSize (B.submatrix id (hnfPiv B h))ᵀ)
  else 0

/-- The instruction bound: the contract's bound at the actual call argument plus a polynomial in
the dimensions and the size of the input. -/
def time (C : SquareHNFCode O) (B : Matrix (Fin k) (Fin N) ℤ) : ℕ :=
  callBound C B + polyTime k N (intMatSize B)

/-- The cells allocated at the frontier. -/
def alloc (C : SquareHNFCode O) (B : Matrix (Fin k) (Fin N) ℤ) : ℕ :=
  callBound C B + polyAlloc k N (intMatSize B)

/-- The bank registers lie below the glue registers. -/
theorem gF_val (C : SquareHNFCode O) (i : Fin 136) : (gF C i : ℕ) < 136 := i.2
/-- The bank of `HNFBack` lies below register `107`. -/
theorem gB_val (C : SquareHNFCode O) (i : Fin 107) : (gB C i : ℕ) < 107 := i.2
/-- The bank of the cited program lies below register `C.r`. -/
theorem gC_val (C : SquareHNFCode O) (i : Fin C.r) : (gC C i : ℕ) < C.r := i.2

/-- **The row-style Hermite normal form on the word RAM.** For the cited program `C` of [KB79]
(`SquareHNFCode O`), an integer matrix `B : Matrix (Fin k) (Fin N) ℤ` at `pa` below the frontier
`f` (`IntMatTableAt`), the radix in `beta`, `w / 2` in `half`, and the largest address
`f + alloc C B` fitting a word, the program leaves in `res` the address of the table of
`(SquareHNFOracle.toHNFOracle O).run B` (which may share data below `f`), within `time C B`
instructions: the contract's bound at the actual call argument `B_Pᵀ` plus `polyTime k N s`,
`s = intMatSize B`. Memory below `f` and the registers `beta`, `half`, `pa` are unchanged. -/
theorem exec (C : SquareHNFCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (C.r + 150)) {k N f : ℕ}
    {B : Matrix (Fin k) (Fin N) ℤ} (hbeta : x.regs (beta C) = radix w)
    (hhalf : x.regs (half C) = w / 2) (hf : x.regs (frontier C) = f)
    (hB : IntMatTableAt w x.mem (x.regs (pa C)) B f) (hfit : Fits w (f + alloc C B)) :
    ∃ y, ExecWithin w (program C) x y (time C B) ∧
      IntMatTableAt w y.mem (y.regs (res C)) ((SquareHNFOracle.toHNFOracle O).run B)
        (y.regs (frontier C)) ∧
      f ≤ y.regs (frontier C) ∧ y.regs (frontier C) ≤ f + alloc C B ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (beta C) = radix w ∧ y.regs (half C) = w / 2 ∧
      y.regs (pa C) = x.regs (pa C) := by
  obtain ⟨s, hs⟩ : ∃ s, intMatSize B = s := ⟨_, rfl⟩
  have hal : alloc C B = callBound C B + polyAlloc k N s := by rw [alloc, hs]
  have hti : time C B = callBound C B + polyTime k N s := by rw [time, hs]
  rw [hal] at hfit ⊢
  rw [hti]
  obtain ⟨pA, hpA⟩ : ∃ p, x.regs (pa C) = p := ⟨_, rfl⟩
  rw [hpA] at hB ⊢
  have hBs : ∀ i j, |B i j| ≤ ((2 ^ s : ℕ) : ℤ) := fun i j => hs ▸ abs_le_two_pow_intMatSize B i j
  have hinjF := gF_injective C
  have hinjB := gB_injective C
  have hinjC := gC_injective C
  have sF : ∀ (i : Fin 136) (q : Fin (C.r + 150)), C.r + 136 ≤ (q : ℕ) → gF C i ≠ q :=
    fun i q hq h => by have := gF_val C i; rw [h] at this; omega
  have sB : ∀ (i : Fin 107) (q : Fin (C.r + 150)), C.r + 136 ≤ (q : ℕ) → gB C i ≠ q :=
    fun i q hq h => by have := gB_val C i; rw [h] at this; omega
  have sC : ∀ (i : Fin C.r) (q : Fin (C.r + 150)), C.r + 136 ≤ (q : ℕ) → gC C i ≠ q :=
    fun i q hq h => by have := gC_val C i; rw [h] at this; omega
  have sFpa := fun i => sF i (pa C) (le_refl _)
  have sFbeta := fun i => sF i (beta C) (by simp [beta])
  have sFhalf := fun i => sF i (half C) (by simp [half])
  have sFfr := fun i => sF i (frontier C) (by simp [frontier])
  have sFres := fun i => sF i (res C) (by simp [res])
  have sFsq := fun i => sF i (sq C) (by simp [sq])
  have sFbt := fun i => sF i (bt C) (by simp [bt])
  have sFl := fun i => sF i (lres C) (by simp [lres])
  have sFz := fun i => sF i (zero C) (by simp [zero])
  have sBpa := fun i => sB i (pa C) (le_refl _)
  have sBbeta := fun i => sB i (beta C) (by simp [beta])
  have sBhalf := fun i => sB i (half C) (by simp [half])
  have sBfr := fun i => sB i (frontier C) (by simp [frontier])
  have sBres := fun i => sB i (res C) (by simp [res])
  have sBsq := fun i => sB i (sq C) (by simp [sq])
  have sBbt := fun i => sB i (bt C) (by simp [bt])
  have sBl := fun i => sB i (lres C) (by simp [lres])
  have sBz := fun i => sB i (zero C) (by simp [zero])
  have sCpa := fun i => sC i (pa C) (le_refl _)
  have sCbeta := fun i => sC i (beta C) (by simp [beta])
  have sChalf := fun i => sC i (half C) (by simp [half])
  have sCfr := fun i => sC i (frontier C) (by simp [frontier])
  have sCres := fun i => sC i (res C) (by simp [res])
  have sCsq := fun i => sC i (sq C) (by simp [sq])
  have sCbt := fun i => sC i (bt C) (by simp [bt])
  have sCl := fun i => sC i (lres C) (by simp [lres])
  have sCz := fun i => sC i (zero C) (by simp [zero])
  have hfits : ∀ v, v ≤ f + (callBound C B + polyAlloc k N s) → Fits w v :=
    fun v hv => hfit.of_le hv
  have h0 : Fits w 0 := hfits 0 (by omega)
  have hK : Nat.log 2 (stageEntryBound k N (2 ^ s)) + 1 = elimBits k N s := rfl
  have haF : HNFFront.alloc k N (Nat.log 2 (stageEntryBound k N (2 ^ s)) + 1) =
      HNFFront.alloc k N (elimBits k N s) := rfl
  have hfF : Fits w (f + HNFFront.alloc k N (Nat.log 2 (stageEntryBound k N (2 ^ s)) + 1)) :=
    hfits _ (by rw [hK]; unfold polyAlloc; omega)
  unfold program
  wram_exec [hpA, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (gF C HNFFront.beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have a₂ : x₁.regs (gF C HNFFront.half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have a₃ : x₁.regs (gF C HNFFront.frontier) = f := by subst hx₁; wram_simp [hf]
  have a₄ : IntMatTableAt w x₁.mem (x₁.regs (gF C HNFFront.pa)) B f := by
    have e : x₁.regs (gF C HNFFront.pa) = pA := by subst hx₁; wram_simp [hpA]
    rw [em₁, e]; exact hB
  wram_call (HNFFront.exec hw (x₁.comap (gF C)) (Bb := 2 ^ s) (B := B) hBs a₁ a₂ a₃ a₄ hfF)
    renamed hinjF with y₁ ⟨⟨hst₁, hcase₁, hF₁₁, hF₁₂, hm₁, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (gF C HNFFront.frontier) = F := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ q, y₁.regs (gF C HNFFront.sq) = q := ⟨_, rfl⟩
  rw [hF₁] at hst₁ hcase₁ hF₁₁ hF₁₂
  rw [hQ] at hst₁
  have hfr₁ : ∀ q : Fin (C.r + 150), C.r + 136 ≤ (q : ℕ) → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q fun j => sF j q hq
  have k₁pa : y₁.regs (pa C) = pA := by
    rw [hfr₁ _ (by simp [pa])]; subst hx₁; wram_simp [hpA]
  have k₁beta : y₁.regs (beta C) = radix w := by
    rw [hfr₁ _ (by simp [beta])]; subst hx₁; wram_simp [hbeta]
  have k₁half : y₁.regs (half C) = w / 2 := by
    rw [hfr₁ _ (by simp [half])]; subst hx₁; wram_simp [hhalf]
  have k₁zero : y₁.regs (zero C) = 0 := by
    rw [hfr₁ _ (by simp [zero])]; subst hx₁; wram_simp
  have hmx₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  rcases hcase₁ with ⟨hfl, h, hbt⟩ | ⟨hfl, hnot⟩
  · -- every row has a leading entry: the cited program and the back
    obtain ⟨PB, hPB⟩ : ∃ p, y₁.regs (gF C HNFFront.pbt) = p := ⟨_, rfl⟩
    rw [hPB] at hbt
    set A := (B.submatrix id (hnfPiv B h))ᵀ with hAdef
    have hcb : callBound C B = citedPolyBound C.c (intMatSize A) := by
      rw [callBound, dite_eq_left h]
    rw [hcb] at hfit hfits ⊢
    have hnd := C.roles_nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨n₁, n₂, n₃, n₄⟩, ⟨n₅, n₆, n₇⟩, ⟨n₈, n₉⟩, n₁₀, -⟩ := hnd
    have hfl' : y₁.regs (gF C HNFFront.flag) = 1 := hfl
    wram_exec [hF₁, hQ, hPB, hfl', k₁zero, k₁beta, k₁half]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have hfC : Fits w (F₁ + citedPolyBound C.c (intMatSize A)) := hfits _ (by
      unfold polyAlloc at *; omega)
    have b₁ : x₂.regs (gC C C.beta) = radix w := by subst hx₂; wram_simp [k₁beta]
    have b₂ : x₂.regs (gC C C.half) = w / 2 := by subst hx₂; wram_simp [k₁half]
    have b₃ : x₂.regs (gC C C.frontier) = F₁ := by subst hx₂; wram_simp [hF₁]
    have b₄ : IntMatTableAt w x₂.mem (x₂.regs (gC C C.pa)) A F₁ := by
      have e : x₂.regs (gC C C.pa) = PB := by subst hx₂; wram_simp [hPB]
      rw [em₂, e]; exact hbt
    have hspec := C.exec_rename hinjC x₂ hw b₁ b₂ b₃ b₄ hfC
    unfold CitedRunIn at hspec
    wram_call hspec with y₂ ⟨hout₂, hF₂₁, hF₂₂, hm₂, -, hfr₂⟩
    obtain ⟨PL, hPL⟩ : ∃ p, y₂.regs (gC C C.res) = p := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (gC C C.frontier) = F := ⟨_, rfl⟩
    rw [hPL, hF₂] at hout₂
    rw [hF₂] at hF₂₁ hF₂₂
    have hfr₂' : ∀ q : Fin (C.r + 150), C.r + 136 ≤ (q : ℕ) → y₂.regs q = x₂.regs q :=
      fun q hq => hfr₂ q fun j => sC j q hq
    have k₂sq : y₂.regs (sq C) = Q := by
      rw [hfr₂' _ (by simp [sq])]; subst hx₂; wram_simp [hQ]
    have k₂beta : y₂.regs (beta C) = radix w := by
      rw [hfr₂' _ (by simp [beta])]; subst hx₂; wram_simp [k₁beta]
    have k₂half : y₂.regs (half C) = w / 2 := by
      rw [hfr₂' _ (by simp [half])]; subst hx₂; wram_simp [k₁half]
    have k₂pa : y₂.regs (pa C) = pA := by
      rw [hfr₂' _ (by simp [pa])]; subst hx₂; wram_simp [k₁pa]
    wram_exec [hPL, hF₂, k₂sq, k₂beta, k₂half]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    -- the back
    obtain ⟨hdiag, hR⟩ := stage_bounds O B hBs h
    obtain ⟨hS, hΔS⟩ := elim_bounds B hBs
    have hinv := hnfState_inv B
    have hfB : Fits w (F₂ + HNFBack.alloc k N (stageBound k s) (elimBound k N s)) := hfits _ (by
      unfold polyAlloc at *; omega)
    have c₁ : x₃.regs (gB C HNFBack.beta) = radix w := by subst hx₃; wram_simp [k₂beta]
    have c₂ : x₃.regs (gB C HNFBack.half) = w / 2 := by subst hx₃; wram_simp [k₂half]
    have c₃ : x₃.regs (gB C HNFBack.frontier) = F₂ := by subst hx₃; wram_simp [hF₂]
    have c₄ : IntMatTableAt w x₃.mem (x₃.regs (gB C HNFBack.pl)) (O.run A) F₂ := by
      have e : x₃.regs (gB C HNFBack.pl) = PL := by subst hx₃; wram_simp [hPL]
      rw [em₃, e]; exact hout₂
    have c₅ : BareissStateAt w x₃.mem (x₃.regs (gB C HNFBack.sq)) (hnfState B) F₂ := by
      have e : x₃.regs (gB C HNFBack.sq) = Q := by subst hx₃; wram_simp [k₂sq]
      rw [em₃, e]
      exact (hst₁.mono_mem fun a ha => by rw [hm₂ a ha, em₂]).mono hF₂₁
    wram_call (HNFBack.exec hw (x₃.comap (gB C)) (N := N) (L := O.run A) (st := hnfState B)
      (fun j => (hdiag j).ne') hR (length_pivotRows_of_lead B h)
      (fun r hr => by rw [hinv.dims.1]; exact hinv.row_lt r hr) hinv.dims.2
      (hnfState_pivotDet_ne_zero B) hS hΔS c₁ c₂ c₃ c₄ c₅ hfB)
      renamed hinjB with y₃ ⟨⟨hmat₃, hF₃₁, hF₃₂, hm₃, -, -⟩, hout₃⟩
    obtain ⟨PH, hPH⟩ : ∃ p, y₃.regs (gB C HNFBack.res) = p := ⟨_, rfl⟩
    obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs (gB C HNFBack.frontier) = F := ⟨_, rfl⟩
    rw [hPH, hF₃] at hmat₃
    rw [hF₃] at hF₃₁ hF₃₂
    have hfr₃ : ∀ q : Fin (C.r + 150), C.r + 136 ≤ (q : ℕ) → y₃.regs q = x₃.regs q :=
      fun q hq => hout₃ q fun j => sB j q hq
    have k₃beta : y₃.regs (beta C) = radix w := by
      rw [hfr₃ _ (by simp [beta])]; subst hx₃; wram_simp [k₂beta]
    have k₃half : y₃.regs (half C) = w / 2 := by
      rw [hfr₃ _ (by simp [half])]; subst hx₃; wram_simp [k₂half]
    have k₃pa : y₃.regs (pa C) = pA := by
      rw [hfr₃ _ (by simp [pa])]; subst hx₃; wram_simp [k₂pa]
    have htF : HNFFront.time k N (Nat.log 2 (stageEntryBound k N (2 ^ s)) + 1) =
        HNFFront.time k N (elimBits k N s) := rfl
    wram_exec [hPH, hF₃]
    refine ⟨by unfold polyTime; omega, ?_, by wram_simp; omega, by wram_simp; unfold polyAlloc at *; omega,
      fun a ha => ?_, by wram_simp [k₃beta], by wram_simp [k₃half], by wram_simp [k₃pa]⟩
    · wram_simp
      rw [SquareHNFOracle.toHNFOracle_run, hnfRun_of_lead O B h, hnfOfPivots_eq O B h]
      exact hmat₃
    · wram_simp
      rw [hm₃ a (by omega), em₃, hm₂ a (by omega), em₂, hmx₁ a ha]
  · -- some row has no leading entry: the input itself
    have hfl' : y₁.regs (gF C HNFFront.flag) = 0 := hfl
    wram_exec [hF₁, hQ, hfl', k₁zero, k₁pa]
    have htF : HNFFront.time k N (Nat.log 2 (stageEntryBound k N (2 ^ s)) + 1) =
        HNFFront.time k N (elimBits k N s) := rfl
    refine ⟨by unfold polyTime; omega, ?_, by wram_simp; omega,
      by wram_simp; unfold polyAlloc at *; omega, fun a ha => by wram_simp; exact hmx₁ a ha,
      by wram_simp [k₁beta], by wram_simp [k₁half], by wram_simp [k₁pa]⟩
    wram_simp [k₁pa]
    rw [SquareHNFOracle.toHNFOracle_run, hnfRun_of_not O B hnot]
    exact (hB.mono_mem hmx₁).mono hF₁₁

/-- `HNFW.exec` on renamed registers. -/
theorem exec_rename (C : SquareHNFCode O) {r w : ℕ} (g : Fin (C.r + 150) → Fin r)
    (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {k N f : ℕ} {B : Matrix (Fin k) (Fin N) ℤ}
    (hbeta : x.regs (g (beta C)) = radix w) (hhalf : x.regs (g (half C)) = w / 2)
    (hf : x.regs (g (frontier C)) = f) (hB : IntMatTableAt w x.mem (x.regs (g (pa C))) B f)
    (hfit : Fits w (f + alloc C B)) :
    ∃ y, ExecWithin w ((program C).rename g) x y (time C B) ∧
      IntMatTableAt w y.mem (y.regs (g (res C))) ((SquareHNFOracle.toHNFOracle O).run B)
        (y.regs (g (frontier C))) ∧
      f ≤ y.regs (g (frontier C)) ∧ y.regs (g (frontier C)) ≤ f + alloc C B ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g (beta C)) = radix w ∧
      y.regs (g (half C)) = w / 2 ∧ y.regs (g (pa C)) = x.regs (g (pa C)) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec C hw (x.comap g) hbeta hhalf hf hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-! #### The bound at the input size -/

/-- The call argument `B_Pᵀ` is no larger than `B`: `k ≤ N` and its entries are entries of `B`. -/
theorem intMatSize_call_le (B : Matrix (Fin k) (Fin N) ℤ)
    (h : ∀ i, (hnfLead (hnfRref B i)).isSome) :
    intMatSize (B.submatrix id (hnfPiv B h))ᵀ ≤ intMatSize B := by
  have hkN := le_of_hnfLead B h
  have hinj := (hnfPiv_strictMono B h).injective
  unfold intMatSize
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id]
  rw [Finset.sum_comm]
  have hrow : ∀ b : Fin k, ∑ a, intBitSize (B b (hnfPiv B h a)) ≤ ∑ j, intBitSize (B b j) := by
    intro b
    rw [← Finset.sum_image (f := fun j => intBitSize (B b j)) (s := Finset.univ)
      (g := hnfPiv B h) (fun a _ a' _ hh => hinj hh)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.zero_le _)
  have := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hrow b
  omega

/-- `citedPolyBound` is monotone. -/
theorem citedPolyBound_mono (c : ℕ) {s s' : ℕ} (h : s ≤ s') :
    citedPolyBound c s ≤ citedPolyBound c s' :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) c

/-- The contract's bound at the call argument is at most its bound at the input size. -/
theorem callBound_le (C : SquareHNFCode O) (B : Matrix (Fin k) (Fin N) ℤ) :
    callBound C B ≤ citedPolyBound C.c (intMatSize B) := by
  unfold callBound
  split_ifs with h
  · exact citedPolyBound_mono _ (intMatSize_call_le B h)
  · exact Nat.zero_le _

/-- **The instruction bound at the input size**: the contract's bound at `intMatSize B` plus the
polynomial part. -/
theorem time_le (C : SquareHNFCode O) (B : Matrix (Fin k) (Fin N) ℤ) :
    time C B ≤ citedPolyBound C.c (intMatSize B) + polyTime k N (intMatSize B) := by
  unfold time; have := callBound_le C B; omega

/-- **The allocation at the input size**. -/
theorem alloc_le (C : SquareHNFCode O) (B : Matrix (Fin k) (Fin N) ℤ) :
    alloc C B ≤ citedPolyBound C.c (intMatSize B) + polyAlloc k N (intMatSize B) := by
  unfold alloc; have := callBound_le C B; omega

end HNFW

end SingleExponentialLIP.WordRAM
