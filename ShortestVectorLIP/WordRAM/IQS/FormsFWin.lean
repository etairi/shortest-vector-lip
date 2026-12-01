import ShortestVectorLIP.WordRAM.IQS.Layout
import ShortestVectorLIP.ShrunkSubspace.IQS.Regularity

/-!
# [IQS18] on the word RAM, V: the window procedure in the form of the programs

The word-RAM implementation of the shrunk-subspace oracle `Algorithm.iqsShrunkSubspaceOracle` computes the window
procedure of [IQS18] Lemma 4.1 (`iqsRegularize`, `iqsWindowLoop`) exactly. This module restates it in the form the
programs execute, and proves that the outputs coincide. No Level-F definition is changed. It proves no numbered lemma
of the paper.

* **A nonsingular minor of prescribed size with the Bareiss finder, at the level of indices**
  (`iqsSizedMinor_bareiss_of_not_le`, `iqsSizedMinor_bareiss_of_ne`, `iqsSizedMinor_bareiss_of_eq`): the finder on `M`,
  the submatrix of its first `s` pivot rows (`iqsTopRows`, whose rows have the enumeration indices
  `pivotRows[t]`, `equiv_iqsTopRows`), the finder on that submatrix, and the output index arrays read off the two final
  states: rows `pivotRows[pivotRows'[t]]`, columns `pivotCols'[t]`.
* **The window loop as a while loop** (`iqsWindowRound`, `iqsWindowLoop_succ`): one round either returns the result or
  the masks and coefficients of the next round; `iqsRegularize` runs at most `m + n + 1` rounds from the full masks
  (`iqsRegularize_eq`), and it is the regularity lemma of the main loop (`iqsRoundUpOpt_run`).
* **Blocks** (`iqsPartial_eq_seen`, `ofFn_get_cast_val`): a block is partial iff some but not all of its `d` positions
  are met (an array of seen positions decides it, without any injectivity), and a window is read off the lists of the
  blocks met.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open ShortestVectorLIP.ShrunkSubspace

/-! ### A minor of prescribed size -/

section SizedMinor

variable {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]

/-- The rows of the first `s` pivots of the Bareiss finder on `M` (`s ≤` the number of pivots). -/
def iqsTopRows (M : Matrix α β ℚ) {s : ℕ} (h : s ≤ (MaxMinorFinder.bareissState M).pivotRows.length) : Fin s → α :=
  fun t => (MaxMinorFinder.bareissMinor M).rows (Fin.castLE h t)

omit [Fintype α] [Fintype β] in
/-- **The enumeration index of the `t`-th of the first `s` pivot rows** is `pivotRows[t]`. -/
theorem equiv_iqsTopRows (M : Matrix α β ℚ) {s : ℕ} (h : s ≤ (MaxMinorFinder.bareissState M).pivotRows.length)
    (t : Fin s) : (FinEnum.equiv (iqsTopRows M h t) : ℕ) = (MaxMinorFinder.bareissState M).pivotRows.getD t 0 := by
  rw [iqsTopRows, MaxMinorFinder.val_equiv_bareissMinor_rows, List.getD_eq_getElem]
  rfl

/-- `iqsSizedMinor` with the Bareiss finder, through `iqsTopRows`. -/
theorem iqsSizedMinor_bareiss_eq (M : Matrix α β ℚ) (s : ℕ) :
    iqsSizedMinor MaxMinorFinder.bareiss M s =
      if h : s ≤ (MaxMinorFinder.bareissState M).pivotRows.length then
        if h' : (MaxMinorFinder.bareissState (M.submatrix (iqsTopRows M h) id)).pivotRows.length = s then
          some (iqsTopRows M h ∘ (MaxMinorFinder.bareissMinor (M.submatrix (iqsTopRows M h) id)).rows ∘
              Fin.cast h'.symm,
            (MaxMinorFinder.bareissMinor (M.submatrix (iqsTopRows M h) id)).cols ∘ Fin.cast h'.symm)
        else none
      else none := rfl

/-- **Too few pivots**: if `M` has fewer than `s` pivots, there is no minor of size `s`. -/
theorem iqsSizedMinor_bareiss_of_not_le (M : Matrix α β ℚ) {s : ℕ}
    (h : ¬ s ≤ (MaxMinorFinder.bareissState M).pivotRows.length) :
    iqsSizedMinor MaxMinorFinder.bareiss M s = none := by
  rw [iqsSizedMinor_bareiss_eq, dite_eq_right h]

/-- **The first `s` pivot rows have rank `≠ s`**: no minor of size `s` (not reached). -/
theorem iqsSizedMinor_bareiss_of_ne (M : Matrix α β ℚ) {s : ℕ}
    (h : s ≤ (MaxMinorFinder.bareissState M).pivotRows.length)
    (h' : (MaxMinorFinder.bareissState (M.submatrix (iqsTopRows M h) id)).pivotRows.length ≠ s) :
    iqsSizedMinor MaxMinorFinder.bareiss M s = none := by
  rw [iqsSizedMinor_bareiss_eq, dite_eq_left h, dite_eq_right h']

/-- **The minor of size `s` at the level of indices**: if `M` has at least `s` pivots and the submatrix `M'` of its first
`s` pivot rows has `s` pivots, the minor of size `s` has rows of enumeration indices `pivotRows[pivotRows'[t]]` and
columns of enumeration indices `pivotCols'[t]` (`pivotRows`, `pivotRows'` the pivot rows of the final states of the
Bareiss finder on `M` and `M'`, `pivotCols'` the pivot columns on `M'`). -/
theorem iqsSizedMinor_bareiss_of_eq (M : Matrix α β ℚ) {s : ℕ}
    (h : s ≤ (MaxMinorFinder.bareissState M).pivotRows.length)
    (h' : (MaxMinorFinder.bareissState (M.submatrix (iqsTopRows M h) id)).pivotRows.length = s) :
    ∃ I J, iqsSizedMinor MaxMinorFinder.bareiss M s = some (I, J) ∧
      (List.ofFn fun t => (FinEnum.equiv (I t) : ℕ)) =
        (MaxMinorFinder.bareissState (M.submatrix (iqsTopRows M h) id)).pivotRows.map
          (fun a => (MaxMinorFinder.bareissState M).pivotRows.getD a 0) ∧
      (List.ofFn fun t => (FinEnum.equiv (J t) : ℕ)) =
        (MaxMinorFinder.bareissState (M.submatrix (iqsTopRows M h) id)).pivotCols := by
  set M' := M.submatrix (iqsTopRows M h) id with hM'
  refine ⟨iqsTopRows M h ∘ (MaxMinorFinder.bareissMinor M').rows ∘ Fin.cast h'.symm,
    (MaxMinorFinder.bareissMinor M').cols ∘ Fin.cast h'.symm, ?_, ?_, ?_⟩
  · rw [iqsSizedMinor_bareiss_eq, dite_eq_left h, dite_eq_left h']
  · refine List.ext_getElem (by simp [h']) fun a h₁ h₂ => ?_
    rw [List.getElem_ofFn, List.getElem_map]
    simp only [Function.comp_apply]
    rw [equiv_iqsTopRows]
    congr 1
    have e := MaxMinorFinder.val_equiv_bareissMinor_rows M' (Fin.cast h'.symm ⟨a, by simpa using h₁⟩)
    rw [finEnum_equiv_fin_val] at e
    exact e
  · refine List.ext_getElem (by rw [List.length_ofFn, ← (MaxMinorFinder.bareissState_inv M').len_eq, h'])
      fun a h₁ h₂ => ?_
    rw [List.getElem_ofFn]
    simp only [Function.comp_apply]
    exact MaxMinorFinder.val_equiv_bareissMinor_cols M' (Fin.cast h'.symm ⟨a, by simpa using h₁⟩)

end SizedMinor

/-! ### The window loop -/

section Window

variable (F : MaxMinorFinder ℚ) {p m n : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (d r : ℕ)

/-- **One round of the window loop of [IQS18] Lemma 4.1**: round up the rank in the masked space, take a nonsingular
`rd × rd` minor, and either return the result (`inl`) or the masks and coefficients of the next round (`inr`), after
deleting the first partial block column, or else the first partial block row. -/
def iqsWindowRound (aR : Fin m → Bool) (aC : Fin n → Bool) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    ((Fin p → Matrix (Fin d) (Fin d) ℚ) × Option ((Fin r → Fin m) × (Fin r → Fin n))) ⊕
      ((Fin m → Bool) × (Fin n → Bool) × (Fin p → Matrix (Fin d) (Fin d) ℚ)) :=
  let X' := roundUpRank F (iqsMask aR aC B) d r X
  match iqsSizedMinor F (blowupMatrix (iqsMask aR aC B) X') (r * d) with
  | none => .inl (X', none)
  | some (I, J) =>
    match (List.finRange n).find? (iqsPartial J) with
    | some b => .inr (aR, Function.update aC b false, X')
    | none =>
      match (List.finRange m).find? (iqsPartial I) with
      | some a => .inr (Function.update aR a false, aC, X')
      | none => .inl (X', iqsWindowOf I J)

/-- **The window loop is a while loop over `iqsWindowRound`**: with fuel left, run one round; stop on a result,
continue on a state. -/
theorem iqsWindowLoop_succ (fuel : ℕ) (aR : Fin m → Bool) (aC : Fin n → Bool) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    iqsWindowLoop F B d r (fuel + 1) aR aC X =
      match iqsWindowRound F B d r aR aC X with
      | .inl res => res
      | .inr st => iqsWindowLoop F B d r fuel st.1 st.2.1 st.2.2 := by
  rw [iqsWindowLoop, iqsWindowRound]
  cases iqsSizedMinor F (blowupMatrix (iqsMask aR aC B) (roundUpRank F (iqsMask aR aC B) d r X)) (r * d) with
  | none => rfl
  | some IJ =>
    obtain ⟨I, J⟩ := IJ
    dsimp only
    cases (List.finRange n).find? (iqsPartial J) with
    | some b => rfl
    | none =>
      dsimp only
      cases (List.finRange m).find? (iqsPartial I) with
      | some a => rfl
      | none => rfl

/-- The window loop without fuel. -/
theorem iqsWindowLoop_zero (aR : Fin m → Bool) (aC : Fin n → Bool) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    iqsWindowLoop F B d r 0 aR aC X = (X, none) := rfl

/-- **`iqsRegularize` is the window loop with `m + n + 1` rounds from the full masks.** -/
theorem iqsRegularize_eq (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    iqsRegularize F B d r X = iqsWindowLoop F B d r (m + n + 1) (fun _ => true) (fun _ => true) X := rfl

/-- The regularity lemma of the main loop (`iqsRoundUpOpt F`) runs `iqsRegularize`. -/
theorem iqsRoundUpOpt_run {p n : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) ℚ) (d r : ℕ)
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) : (iqsRoundUpOpt F).run B d r X = iqsRegularize F B d r X := rfl

end Window

/-! ### Blocks -/

section Blocks

/-- **A block is partial iff some but not all of its positions are met**: block `b` of `J` is partial iff some
`(b, c)` is a value of `J` and some `(b, c)` is not (decided by an array of seen positions; no injectivity needed). -/
theorem iqsPartial_eq_seen {s k d : ℕ} (J : Fin s → Fin k × Fin d) (b : Fin k) :
    iqsPartial J b = (((List.finRange d).any fun c => decide (∃ t, J t = (b, c))) &&
      !((List.finRange d).all fun c => decide (∃ t, J t = (b, c)))) := by
  rw [Bool.eq_iff_iff, iqsPartial, decide_eq_true_iff, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    List.all_eq_false]
  simp only [List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t, ht⟩, hn⟩
    refine ⟨⟨(J t).2, t, by rw [← ht]⟩, ?_⟩
    simpa only [not_forall] using hn
  · rintro ⟨⟨c, t, ht⟩, hn⟩
    exact ⟨⟨t, by rw [ht]⟩, by simpa only [not_forall] using hn⟩

/-- A block list read as an index map: the values of `c ↦ l[c]` are the entries of `l`. -/
theorem ofFn_get_cast_val {k r : ℕ} (l : List (Fin k)) (h : l.length = r) :
    (List.ofFn fun c : Fin r => (l.get (Fin.cast h.symm c) : ℕ)) = l.map Fin.val := by
  refine List.ext_getElem (by simp [h]) fun a h₁ h₂ => ?_
  rw [List.getElem_ofFn, List.getElem_map]
  rfl

/-- **The window of `(I, J)` at the level of indices**: if both block lists have `r` entries, the window is `some` of
two index maps whose index arrays are the block lists. -/
theorem iqsWindowOf_eq_of_length {s m n d r : ℕ} (I : Fin s → Fin m × Fin d) (J : Fin s → Fin n × Fin d)
    (h : (iqsBlocks I).length = r ∧ (iqsBlocks J).length = r) :
    ∃ I' J', (iqsWindowOf I J : Option ((Fin r → Fin m) × (Fin r → Fin n))) = some (I', J') ∧
      (List.ofFn fun c => (I' c : ℕ)) = (iqsBlocks I).map Fin.val ∧
      (List.ofFn fun c => (J' c : ℕ)) = (iqsBlocks J).map Fin.val :=
  ⟨fun c => (iqsBlocks I).get (Fin.cast h.1.symm c), fun c => (iqsBlocks J).get (Fin.cast h.2.symm c),
    by rw [iqsWindowOf, dite_eq_left h], ofFn_get_cast_val _ h.1, ofFn_get_cast_val _ h.2⟩

/-- The window of `(I, J)` is `none` unless both block lists have `r` entries. -/
theorem iqsWindowOf_eq_none {s m n d r : ℕ} (I : Fin s → Fin m × Fin d) (J : Fin s → Fin n × Fin d)
    (h : ¬ ((iqsBlocks I).length = r ∧ (iqsBlocks J).length = r)) :
    (iqsWindowOf I J : Option ((Fin r → Fin m) × (Fin r → Fin n))) = none := by
  rw [iqsWindowOf, dite_eq_right h]

end Blocks

end ShortestVectorLIP.WordRAM.IqsW
