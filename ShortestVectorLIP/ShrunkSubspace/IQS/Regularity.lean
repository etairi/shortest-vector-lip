import ShortestVectorLIP.ShrunkSubspace.IQS.RoundUpRank
import ShortestVectorLIP.ShrunkSubspace.IQS.RegularitySpec

/-!
# The constructive regularity lemma with windows: [IQS18] Lemma 4.1, over `ℚ`

[IQS18] Lemma 4.1 (Regularity of blow-ups), p. 13:

> For `ℬ ≤ M(n, F)` and `𝒜 = ℬ^{d}`, assume that `|F| = (rd)^{Ω(1)}`. Given a matrix `A ∈ 𝒜` with
> `rk A > (r − 1)d`, there exists a deterministic algorithm that returns `Ã ∈ 𝒜` and an `r × r` window `W` in `Ã`
> such that `W` is nonsingular (of rank `rd`).

An `r × r` window of `A ∈ M(n, F) ⊗ M(d, F)` is indexed by `i = (i₁ < ⋯ < i_r)`, `j = (j₁ < ⋯ < j_r)` and consists of
the blocks `(i_k, j_ℓ)` (p. 12–13). The field-size hypothesis is void over `ℚ`. The proof (p. 13):

> [...] the lemma applies to d-blow-ups of rectangular matrices, by simple zero padding. Second, apply the lemma and
> find an `rd × rd` nonsingular sub-matrix of the given matrix `A`. If the column indices include some such that not
> all of its `d − 1` siblings are included, then (1) delete the corresponding column from the original matrix space;
> (2) let `A'` be the matrix obtained by deleting the corresponding `d` columns from `A`. Then
> `rk(A') > rk(A) − (d − 1)`. So we apply the regularity lemma in the rectangular space with `A'`, to round up the
> rank to `rk(A)` again. Do the same for row indices. Iterate until we obtain a full window.

The rank part is [IQS17] Lemma 5.7 (`roundUpRank_spec`, for rectangular spaces, so no padding is needed). Deleting
block rows and columns is done here by masking them (`iqsMask`: the deleted blocks of every `Bᵢ` are set to `0`), which
keeps the index types; a masked space is the original space with the deleted blocks padded by zeros, which has the same
blow-up ranks. The deleted block contained at most `d − 1` columns of the chosen nonsingular `rd × rd` sub-matrix, so
the rank stays `≥ rd − (d − 1) > (r − 1)d` (the paper's "`rk(A') > rk(A) − (d − 1)`" is only needed, and only true in
general, in this form). Every round deletes a block, so at most `m + n` rounds occur.

## Main definitions and results

* `iqsSizedMinor F M s`: a nonsingular `s × s` minor of `M` for `s ≤ rk M`, from the maximal-minor finder `F`
  (`iqsSizedMinor_spec`).
* `iqsRegularize F B d r X = (X̃, window)`: the algorithm (computable given `F`).
* **`iqs18_lemma_4_1`**: [IQS18] Lemma 4.1 over `ℚ`, for `ℬ ≤ M(n, ℚ)` spanned by `B`: if `rk (Σᵢ Bᵢ ⊗ Xᵢ) > (r − 1) d`
  then the window is `some (I, J)` with `I`, `J` strictly increasing and the window `(Σᵢ Bᵢ ⊗ X̃ᵢ)[I × [d], J × [d]]`
  nonsingular. `iqs18_lemma_4_1_rect` is the same for rectangular spaces (used in the proof).

The window is an `Option`: a function `Fin r → Fin n` does not exist when `n < r`, in which case the hypothesis
cannot hold; under the hypothesis the window is always found.

* `RoundUpOpt`, `iqsRoundUpOpt F`: the lemma packaged for the main loop of [IQS18] Thm. 1.5 (stage S3.8), as the
  interface `RoundUpOpt` of `RegularitySpec.lean` (the window is returned as an `Option`).
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module
open scoped Kronecker

/-! ### Masking block rows and columns -/

section Mask

variable {p m n d : ℕ}

/-- The family `B` with the blocks of the rows outside `aR` and of the columns outside `aC` replaced by `0`: the space
`ℬ` with these block rows and columns deleted (and padded by zeros). -/
def iqsMask (aR : Fin m → Bool) (aC : Fin n → Bool) (B : Fin p → Matrix (Fin m) (Fin n) ℚ) :
    Fin p → Matrix (Fin m) (Fin n) ℚ :=
  fun i => Matrix.of fun a b => if aR a = true ∧ aC b = true then B i a b else 0

/-- The blow-up matrix of a masked family is the masked blow-up matrix. -/
theorem blowupMatrix_iqsMask (aR : Fin m → Bool) (aC : Fin n → Bool) (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (x : Fin m × Fin d) (y : Fin n × Fin d) :
    blowupMatrix (iqsMask aR aC B) X x y = if aR x.1 = true ∧ aC y.1 = true then blowupMatrix B X x y else 0 := by
  simp only [blowupMatrix, Matrix.sum_apply, Matrix.kroneckerMap_apply, iqsMask, Matrix.of_apply]
  split_ifs <;> simp

/-- The number of active blocks. -/
def iqsCount {k : ℕ} (a : Fin k → Bool) : ℕ := (Finset.univ.filter fun b => a b = true).card

/-- Deleting an active block decreases the number of active blocks. -/
theorem iqsCount_update_lt {k : ℕ} (a : Fin k → Bool) {b : Fin k} (hb : a b = true) :
    iqsCount (Function.update a b false) < iqsCount a := by
  unfold iqsCount
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_cases hxb : x = b
    · subst hxb
      exact hb
    · rwa [Function.update_of_ne hxb] at hx
  · have := h (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩)
    simp at this

end Mask

/-! ### A nonsingular minor of a prescribed size -/

section SizedMinor

variable (F : MaxMinorFinder ℚ) {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]

/-- A nonsingular `s × s` minor of `M`: the first `s` rows of a maximal nonsingular minor are independent; a maximal
nonsingular minor of the matrix of these rows has size `s`. -/
def iqsSizedMinor (M : Matrix α β ℚ) (s : ℕ) : Option ((Fin s → α) × (Fin s → β)) :=
  if h : s ≤ (F.find M).size then
    if h' : (F.find (M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id)).size = s then
      some ((fun t : Fin s => (F.find M).rows (Fin.castLE h t)) ∘
          (F.find (M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id)).rows ∘ Fin.cast h'.symm,
        (F.find (M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id)).cols ∘ Fin.cast h'.symm)
    else none
  else none

/-- The rows of a nonsingular square matrix, restricted to an injective family, have full rank. -/
theorem rank_submatrix_rows_of_det_ne_zero {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {N : Matrix ι ι ℚ}
    (hN : N.det ≠ 0) (f : κ → ι) (hf : Function.Injective f) : (N.submatrix f id).rank = Fintype.card κ := by
  rw [Matrix.rank_eq_finrank_span_row]
  exact finrank_span_eq_card ((Matrix.linearIndependent_rows_of_det_ne_zero hN).comp f hf)

/-- **A minor of a prescribed size**: for `s ≤ rk M`, `iqsSizedMinor` returns a nonsingular `s × s` minor of `M`. -/
theorem iqsSizedMinor_spec (M : Matrix α β ℚ) {s : ℕ} (hs : s ≤ M.rank) :
    ∃ I J, iqsSizedMinor F M s = some (I, J) ∧ (M.submatrix I J).det ≠ 0 := by
  classical
  obtain ⟨hdet, hsize⟩ := F.spec M
  have h : s ≤ (F.find M).size := hsize ▸ hs
  obtain ⟨hdet', hsize'⟩ := F.spec (M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id)
  have hrank : (M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id).rank = s := by
    refine le_antisymm ((Matrix.rank_le_card_height _).trans (by simp)) ?_
    have h1 := rank_submatrix_rows_of_det_ne_zero hdet (Fin.castLE h) (Fin.castLE_injective h)
    rw [Fintype.card_fin] at h1
    calc s = ((M.submatrix (F.find M).rows (F.find M).cols).submatrix (Fin.castLE h) id).rank := h1.symm
      _ = ((M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id).submatrix id
            (F.find M).cols).rank := rfl
      _ ≤ (M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id).rank :=
        Matrix.rank_submatrix_le _ _ _
  have h' := hsize'.trans hrank
  refine ⟨(fun t : Fin s => (F.find M).rows (Fin.castLE h t)) ∘
      (F.find (M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id)).rows ∘ Fin.cast h'.symm,
    (F.find (M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id)).cols ∘ Fin.cast h'.symm, ?_, ?_⟩
  · unfold iqsSizedMinor
    rw [dite_eq_left h, dite_eq_left h']
  · have e : M.submatrix ((fun t : Fin s => (F.find M).rows (Fin.castLE h t)) ∘
          (F.find (M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id)).rows ∘ Fin.cast h'.symm)
        ((F.find (M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id)).cols ∘ Fin.cast h'.symm) =
        ((M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id).submatrix
          (F.find (M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id)).rows
          (F.find (M.submatrix (fun t : Fin s => (F.find M).rows (Fin.castLE h t)) id)).cols).submatrix
            (finCongr h'.symm) (finCongr h'.symm) := rfl
    rw [e, Matrix.det_submatrix_equiv_self]
    exact hdet'

end SizedMinor

/-! ### Partially covered blocks and the window -/

section Blocks

variable {s k d : ℕ}

/-- Block `b` is partially covered by the index family `J`: some, but not all, of `(b, 0), …, (b, d − 1)` occur. -/
def iqsPartial (J : Fin s → Fin k × Fin d) (b : Fin k) : Bool :=
  decide ((∃ t, (J t).1 = b) ∧ ¬ ∀ c : Fin d, ∃ t, J t = (b, c))

/-- The blocks met by `J`, in increasing order. -/
def iqsBlocks (J : Fin s → Fin k × Fin d) : List (Fin k) :=
  (List.finRange k).filter fun b => decide (∃ t, (J t).1 = b)

/-- The blocks met by `J`. -/
theorem mem_iqsBlocks {J : Fin s → Fin k × Fin d} {b : Fin k} : b ∈ iqsBlocks J ↔ ∃ t, (J t).1 = b := by
  simp [iqsBlocks, List.mem_filter, List.mem_finRange]

/-- `iqsBlocks` is strictly increasing. -/
theorem iqsBlocks_pairwise (J : Fin s → Fin k × Fin d) : (iqsBlocks J).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange k).sublist List.filter_sublist

/-- `iqsBlocks` has no repetitions. -/
theorem iqsBlocks_nodup (J : Fin s → Fin k × Fin d) : (iqsBlocks J).Nodup :=
  (iqsBlocks_pairwise J).imp ne_of_lt

/-- A block of `J` that is not partial is covered completely. -/
theorem forall_mem_of_not_partial {J : Fin s → Fin k × Fin d} {b : Fin k} (hb : iqsPartial J b = false)
    (h : ∃ t, (J t).1 = b) (c : Fin d) : ∃ t, J t = (b, c) := by
  simp only [iqsPartial, decide_eq_false_iff_not, not_and, not_not] at hb
  exact hb h c

/-- If no block of an injective `J` is partial, `J` covers `blocks × Fin d`, so `s = |blocks| d`. -/
theorem card_mul_of_not_partial {J : Fin s → Fin k × Fin d} (hJ : Function.Injective J)
    (hnp : ∀ b, iqsPartial J b = false) : (iqsBlocks J).length * d = s := by
  classical
  have himage : Finset.univ.image J = (iqsBlocks J).toFinset ×ˢ (Finset.univ : Finset (Fin d)) := by
    ext ⟨b, c⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product, List.mem_toFinset, mem_iqsBlocks,
      and_true]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, by rw [ht]⟩
    · intro h
      exact forall_mem_of_not_partial (hnp b) h c
  have h1 := congrArg Finset.card himage
  rw [Finset.card_image_of_injective _ hJ, Finset.card_product, List.toFinset_card_of_nodup (iqsBlocks_nodup J),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
  exact h1.symm

/-- The window of `(I, J)` when neither has partial blocks: the blocks met, in increasing order. -/
def iqsWindowOf {m n r : ℕ} (I : Fin s → Fin m × Fin d) (J : Fin s → Fin n × Fin d) :
    Option ((Fin r → Fin m) × (Fin r → Fin n)) :=
  if h : (iqsBlocks I).length = r ∧ (iqsBlocks J).length = r then
    some (fun c => (iqsBlocks I).get (Fin.cast h.1.symm c), fun c => (iqsBlocks J).get (Fin.cast h.2.symm c))
  else none

/-- Enumerating `iqsBlocks` is strictly monotone. -/
theorem strictMono_get_iqsBlocks {r : ℕ} (J : Fin s → Fin k × Fin d) (h : (iqsBlocks J).length = r) :
    StrictMono fun c : Fin r => (iqsBlocks J).get (Fin.cast h.symm c) := by
  intro a b hab
  exact List.pairwise_iff_get.1 (iqsBlocks_pairwise J) _ _ (by simpa using hab)

end Blocks

/-! ### Linear algebra for the window procedure -/

section WindowLinAlg

/-- Deleting rows: if every row index is in the range of `f` or of `f₂`, then `rk M ≤ rk M[f, :] + |α₂|`. -/
theorem iqs_rank_le_rank_submatrix_rows_add {α β α₁ α₂ : Type*} [Fintype α] [Fintype β] [Fintype α₁]
    [Fintype α₂] (M : Matrix α β ℚ) (f : α₁ → α) (f₂ : α₂ → α) (hcover : ∀ a, (∃ x, f x = a) ∨ ∃ y, f₂ y = a) :
    M.rank ≤ (M.submatrix f id).rank + Fintype.card α₂ := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  have h : Submodule.span ℚ (Set.range M.row) ≤ Submodule.span ℚ (Set.range (M.submatrix f id).row) ⊔
      Submodule.span ℚ (Set.range fun y => M.row (f₂ y)) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rcases hcover a with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨y, rfl⟩)
  calc finrank ℚ (Submodule.span ℚ (Set.range M.row))
      ≤ finrank ℚ ↥(Submodule.span ℚ (Set.range (M.submatrix f id).row) ⊔
          Submodule.span ℚ (Set.range fun y => M.row (f₂ y))) := Submodule.finrank_mono h
    _ ≤ finrank ℚ (Submodule.span ℚ (Set.range (M.submatrix f id).row)) +
          finrank ℚ (Submodule.span ℚ (Set.range fun y => M.row (f₂ y))) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ _ := Nat.add_le_add_left (finrank_range_le_card _) _

/-- Deleting columns: if every column index is in the range of `g` or of `g₂`, then `rk M ≤ rk M[:, g] + |β₂|`. -/
theorem iqs_rank_le_rank_submatrix_cols_add {α β β₁ β₂ : Type*} [Fintype α] [Fintype β] [Fintype β₁]
    [Fintype β₂] (M : Matrix α β ℚ) (g : β₁ → β) (g₂ : β₂ → β) (hcover : ∀ b, (∃ x, g x = b) ∨ ∃ y, g₂ y = b) :
    M.rank ≤ (M.submatrix id g).rank + Fintype.card β₂ := by
  have h := iqs_rank_le_rank_submatrix_rows_add Mᵀ g g₂ hcover
  rwa [Matrix.rank_transpose, show Mᵀ.submatrix g id = (M.submatrix id g)ᵀ from rfl, Matrix.rank_transpose] at h

/-- Reindexing a nonsingular matrix by two equivalences keeps it nonsingular. -/
theorem iqs_det_submatrix_equiv_ne_zero {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℚ} (hA : A.det ≠ 0) (e₁ e₂ : κ ≃ ι) : (A.submatrix e₁ e₂).det ≠ 0 := by
  have hmul : A.submatrix e₁ e₂ * A⁻¹.submatrix e₂ e₁ = 1 := by
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.submatrix_one_equiv]
  intro h0
  have h1 := congrArg Matrix.det hmul
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-- Two injective maps with the same range differ by an equivalence. -/
theorem iqs_exists_equiv_of_range_eq {α β γ : Type*} {f : α → γ} {g : β → γ} (hf : Function.Injective f)
    (hg : Function.Injective g) (h : Set.range f = Set.range g) : ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  refine ⟨(Equiv.ofInjective f hf).trans ((Equiv.subtypeEquivRight fun x => by rw [h]).trans
    (Equiv.ofInjective g hg).symm), fun a => ?_⟩
  simp only [Equiv.trans_apply, Equiv.apply_ofInjective_symm, Equiv.subtypeEquivRight_apply_coe,
    Equiv.ofInjective_apply]

end WindowLinAlg

/-! ### The window procedure -/

section Loop

variable (F : MaxMinorFinder ℚ) {p m n : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (d r : ℕ)

/-- **The window procedure of [IQS18] Lemma 4.1**: round up the rank in the current (masked) space, take a nonsingular
`rd × rd` minor; while it covers some block column, or else some block row, only partially, delete that block and
repeat; otherwise return the window of the blocks it covers. -/
def iqsWindowLoop : ℕ → (Fin m → Bool) → (Fin n → Bool) → (Fin p → Matrix (Fin d) (Fin d) ℚ) →
    (Fin p → Matrix (Fin d) (Fin d) ℚ) × Option ((Fin r → Fin m) × (Fin r → Fin n))
  | 0, _, _, X => (X, none)
  | fuel + 1, aR, aC, X =>
    let X' := roundUpRank F (iqsMask aR aC B) d r X
    match iqsSizedMinor F (blowupMatrix (iqsMask aR aC B) X') (r * d) with
    | none => (X', none)
    | some (I, J) =>
      match (List.finRange n).find? (iqsPartial J) with
      | some b => iqsWindowLoop fuel aR (Function.update aC b false) X'
      | none =>
        match (List.finRange m).find? (iqsPartial I) with
        | some a => iqsWindowLoop fuel (Function.update aR a false) aC X'
        | none => (X', iqsWindowOf I J)

/-- **[IQS18] Lemma 4.1, the algorithm**: `iqsRegularize F B d r X = (X̃, window)`. -/
def iqsRegularize (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    (Fin p → Matrix (Fin d) (Fin d) ℚ) × Option ((Fin r → Fin m) × (Fin r → Fin n)) :=
  iqsWindowLoop F B d r (m + n + 1) (fun _ => true) (fun _ => true) X

variable {F B d r}

/-- The blocks of a nonsingular minor of a masked blow-up matrix are active. -/
theorem iqs_active_of_det_ne_zero {aR : Fin m → Bool} {aC : Fin n → Bool} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    {s : ℕ} {I : Fin s → Fin m × Fin d} {J : Fin s → Fin n × Fin d}
    (hdet : ((blowupMatrix (iqsMask aR aC B) X).submatrix I J).det ≠ 0) (t : Fin s) :
    aR (I t).1 = true ∧ aC (J t).1 = true := by
  by_contra hnot
  rw [not_and_or] at hnot
  rcases hnot with h | h
  · refine hdet (Matrix.det_eq_zero_of_row_eq_zero t fun u => ?_)
    rw [Matrix.submatrix_apply, blowupMatrix_iqsMask, ite_eq_right (fun hc => h hc.1)]
  · refine hdet (Matrix.det_eq_zero_of_column_eq_zero t fun u => ?_)
    rw [Matrix.submatrix_apply, blowupMatrix_iqsMask, ite_eq_right (fun hc => h hc.2)]

/-- The columns of a nonsingular minor are distinct. -/
theorem iqs_injective_cols_of_det_ne_zero {α β : Type} [Fintype α] [DecidableEq α] {M : Matrix β α ℚ} {s : ℕ}
    {I : Fin s → β} {J : Fin s → α} (hdet : (M.submatrix I J).det ≠ 0) : Function.Injective J := by
  intro t₁ t₂ h
  by_contra hne
  exact hdet (Matrix.det_zero_of_column_eq hne fun k => by rw [Matrix.submatrix_apply, Matrix.submatrix_apply, h])

/-- The rows of a nonsingular minor are distinct. -/
theorem iqs_injective_rows_of_det_ne_zero {α β : Type} [Fintype α] {M : Matrix β α ℚ} {s : ℕ}
    {I : Fin s → β} {J : Fin s → α} (hdet : (M.submatrix I J).det ≠ 0) : Function.Injective I := by
  intro t₁ t₂ h
  by_contra hne
  exact hdet (Matrix.det_zero_of_row_eq hne (by funext k; rw [Matrix.submatrix_apply, Matrix.submatrix_apply, h]))

/-- A partial block meets at most `d − 1` indices of an injective family. -/
theorem iqs_card_partial_le {s k : ℕ} {J : Fin s → Fin k × Fin d} (hJ : Function.Injective J) {b : Fin k}
    (hb : iqsPartial J b = true) : Fintype.card {t // (J t).1 = b} + 1 ≤ d := by
  classical
  simp only [iqsPartial, decide_eq_true_eq, not_forall, not_exists] at hb
  obtain ⟨-, c, hc⟩ := hb
  rw [Fintype.card_subtype]
  have h1 : (Finset.univ.filter fun t => (J t).1 = b).card ≤ (Finset.univ.erase c).card := by
    refine Finset.card_le_card_of_injOn (fun t => (J t).2) (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ h => ?_)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht
      simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      intro h
      exact hc t (Prod.ext ht h)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht₁ ht₂
      exact hJ (Prod.ext (ht₁.trans ht₂.symm) h)
  rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin] at h1
  have hd : 0 < d := Fin.pos c
  omega

/-- **Deleting a partially covered block column keeps the rank `> (r − 1)d`** ([IQS18] p. 13). -/
theorem iqs_rank_delete_col {aR : Fin m → Bool} {aC : Fin n → Bool} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    {I : Fin (r * d) → Fin m × Fin d} {J : Fin (r * d) → Fin n × Fin d}
    (hdet : ((blowupMatrix (iqsMask aR aC B) X).submatrix I J).det ≠ 0) {b : Fin n} (hb : iqsPartial J b = true) :
    (r - 1) * d < (blowupMatrix (iqsMask aR (Function.update aC b false) B) X).rank := by
  classical
  have hJ := iqs_injective_cols_of_det_ne_zero hdet
  have hcard := iqs_card_partial_le hJ hb
  have hfull := Matrix.rank_of_det_ne_zero hdet
  rw [Fintype.card_fin] at hfull
  have hcover : ∀ t : Fin (r * d), (∃ x : {t // (J t).1 ≠ b}, x.1 = t) ∨ ∃ y : {t // (J t).1 = b}, y.1 = t := by
    intro t
    by_cases ht : (J t).1 = b
    · exact Or.inr ⟨⟨t, ht⟩, rfl⟩
    · exact Or.inl ⟨⟨t, ht⟩, rfl⟩
  have h1 := iqs_rank_le_rank_submatrix_cols_add ((blowupMatrix (iqsMask aR aC B) X).submatrix I J)
    (fun x : {t // (J t).1 ≠ b} => x.1) (fun y : {t // (J t).1 = b} => y.1) hcover
  have heq : ((blowupMatrix (iqsMask aR aC B) X).submatrix I J).submatrix id (fun x : {t // (J t).1 ≠ b} => x.1) =
      (blowupMatrix (iqsMask aR (Function.update aC b false) B) X).submatrix I
        (fun x : {t // (J t).1 ≠ b} => J x.1) := by
    ext u x
    simp only [Matrix.submatrix_apply, id, blowupMatrix_iqsMask, Function.update_of_ne x.2]
  have h2 : ((blowupMatrix (iqsMask aR (Function.update aC b false) B) X).submatrix I
      (fun x : {t // (J t).1 ≠ b} => J x.1)).rank ≤
      (blowupMatrix (iqsMask aR (Function.update aC b false) B) X).rank := Matrix.rank_submatrix_le _ _ _
  rw [heq] at h1
  have hd : 0 < d := by omega
  have hrd : 0 < r * d := by
    simp only [iqsPartial, decide_eq_true_eq] at hb
    obtain ⟨⟨t, -⟩, -⟩ := hb
    exact Fin.pos t
  have hr : 0 < r := Nat.pos_of_mul_pos_right hrd
  have hle : d ≤ r * d := Nat.le_mul_of_pos_left d hr
  rw [Nat.sub_one_mul]
  omega

/-- **Deleting a partially covered block row keeps the rank `> (r − 1)d`** ("Do the same for row indices"). -/
theorem iqs_rank_delete_row {aR : Fin m → Bool} {aC : Fin n → Bool} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    {I : Fin (r * d) → Fin m × Fin d} {J : Fin (r * d) → Fin n × Fin d}
    (hdet : ((blowupMatrix (iqsMask aR aC B) X).submatrix I J).det ≠ 0) {a : Fin m} (ha : iqsPartial I a = true) :
    (r - 1) * d < (blowupMatrix (iqsMask (Function.update aR a false) aC B) X).rank := by
  classical
  have hI := iqs_injective_rows_of_det_ne_zero hdet
  have hcard := iqs_card_partial_le hI ha
  have hfull := Matrix.rank_of_det_ne_zero hdet
  rw [Fintype.card_fin] at hfull
  have hcover : ∀ t : Fin (r * d), (∃ x : {t // (I t).1 ≠ a}, x.1 = t) ∨ ∃ y : {t // (I t).1 = a}, y.1 = t := by
    intro t
    by_cases ht : (I t).1 = a
    · exact Or.inr ⟨⟨t, ht⟩, rfl⟩
    · exact Or.inl ⟨⟨t, ht⟩, rfl⟩
  have h1 := iqs_rank_le_rank_submatrix_rows_add ((blowupMatrix (iqsMask aR aC B) X).submatrix I J)
    (fun x : {t // (I t).1 ≠ a} => x.1) (fun y : {t // (I t).1 = a} => y.1) hcover
  have heq : ((blowupMatrix (iqsMask aR aC B) X).submatrix I J).submatrix (fun x : {t // (I t).1 ≠ a} => x.1) id =
      (blowupMatrix (iqsMask (Function.update aR a false) aC B) X).submatrix
        (fun x : {t // (I t).1 ≠ a} => I x.1) J := by
    ext x u
    simp only [Matrix.submatrix_apply, id, blowupMatrix_iqsMask, Function.update_of_ne x.2]
  have h2 : ((blowupMatrix (iqsMask (Function.update aR a false) aC B) X).submatrix
      (fun x : {t // (I t).1 ≠ a} => I x.1) J).rank ≤
      (blowupMatrix (iqsMask (Function.update aR a false) aC B) X).rank := Matrix.rank_submatrix_le _ _ _
  rw [heq] at h1
  have hd : 0 < d := by omega
  have hrd : 0 < r * d := by
    simp only [iqsPartial, decide_eq_true_eq] at ha
    obtain ⟨⟨t, -⟩, -⟩ := ha
    exact Fin.pos t
  have hr : 0 < r := Nat.pos_of_mul_pos_right hrd
  have hle : d ≤ r * d := Nat.le_mul_of_pos_left d hr
  rw [Nat.sub_one_mul]
  omega

/-- **The full window** ("Iterate until we obtain a full window"): if no block of the nonsingular `rd × rd` minor
`(I, J)` of the masked blow-up matrix is partial, its `r` block rows and `r` block columns form a nonsingular window of
`Σᵢ Bᵢ ⊗ Xᵢ`. -/
theorem iqs_window_of_not_partial {aR : Fin m → Bool} {aC : Fin n → Bool} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    {I : Fin (r * d) → Fin m × Fin d} {J : Fin (r * d) → Fin n × Fin d}
    (hdet : ((blowupMatrix (iqsMask aR aC B) X).submatrix I J).det ≠ 0) (hd : 0 < d)
    (hnpI : ∀ a, iqsPartial I a = false) (hnpJ : ∀ b, iqsPartial J b = false) :
    ∃ Iw Jw, iqsWindowOf (r := r) I J = some (Iw, Jw) ∧ StrictMono Iw ∧ StrictMono Jw ∧
      ((blowupMatrix B X).submatrix (Prod.map Iw id) (Prod.map Jw id)).det ≠ 0 := by
  classical
  have hI := iqs_injective_rows_of_det_ne_zero hdet
  have hJ := iqs_injective_cols_of_det_ne_zero hdet
  have hlenI : (iqsBlocks I).length = r := Nat.eq_of_mul_eq_mul_right hd (card_mul_of_not_partial hI hnpI)
  have hlenJ : (iqsBlocks J).length = r := Nat.eq_of_mul_eq_mul_right hd (card_mul_of_not_partial hJ hnpJ)
  set Iw : Fin r → Fin m := fun c => (iqsBlocks I).get (Fin.cast hlenI.symm c) with hIw
  set Jw : Fin r → Fin n := fun c => (iqsBlocks J).get (Fin.cast hlenJ.symm c) with hJw
  have hmonoI : StrictMono Iw := strictMono_get_iqsBlocks I hlenI
  have hmonoJ : StrictMono Jw := strictMono_get_iqsBlocks J hlenJ
  -- every block of the window is met by the minor
  have hmemI : ∀ c, ∃ t, (I t).1 = Iw c := fun c => mem_iqsBlocks.1 (List.get_mem _ _)
  have hmemJ : ∀ c, ∃ t, (J t).1 = Jw c := fun c => mem_iqsBlocks.1 (List.get_mem _ _)
  -- the window index maps have the same ranges as the minor's
  have hrangeI : Set.range (Prod.map Iw (id : Fin d → Fin d)) = Set.range I := by
    ext ⟨a, c⟩
    constructor
    · rintro ⟨⟨k, c'⟩, hk⟩
      simp only [Prod.map, id, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      obtain ⟨t, ht⟩ := hmemI k
      exact forall_mem_of_not_partial (hnpI _) ⟨t, ht⟩ c'
    · rintro ⟨t, ht⟩
      obtain ⟨k', hk'⟩ := List.mem_iff_get.1 ((mem_iqsBlocks (J := I) (b := a)).2 ⟨t, by rw [ht]⟩)
      refine ⟨(Fin.cast hlenI k', c), ?_⟩
      simp only [Prod.map, id, hIw, Fin.cast_cast, Fin.cast_eq_self, hk']
  have hrangeJ : Set.range (Prod.map Jw (id : Fin d → Fin d)) = Set.range J := by
    ext ⟨b, c⟩
    constructor
    · rintro ⟨⟨k, c'⟩, hk⟩
      simp only [Prod.map, id, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      obtain ⟨t, ht⟩ := hmemJ k
      exact forall_mem_of_not_partial (hnpJ _) ⟨t, ht⟩ c'
    · rintro ⟨t, ht⟩
      obtain ⟨k', hk'⟩ := List.mem_iff_get.1 ((mem_iqsBlocks (J := J) (b := b)).2 ⟨t, by rw [ht]⟩)
      refine ⟨(Fin.cast hlenJ k', c), ?_⟩
      simp only [Prod.map, id, hJw, Fin.cast_cast, Fin.cast_eq_self, hk']
  obtain ⟨eI, heI⟩ := iqs_exists_equiv_of_range_eq (hmonoI.injective.prodMap Function.injective_id) hI hrangeI
  obtain ⟨eJ, heJ⟩ := iqs_exists_equiv_of_range_eq (hmonoJ.injective.prodMap Function.injective_id) hJ hrangeJ
  refine ⟨Iw, Jw, ?_, hmonoI, hmonoJ, ?_⟩
  · unfold iqsWindowOf
    rw [dite_eq_left ⟨hlenI, hlenJ⟩]
  · have hW : (blowupMatrix B X).submatrix (Prod.map Iw id) (Prod.map Jw id) =
        ((blowupMatrix (iqsMask aR aC B) X).submatrix I J).submatrix eI eJ := by
      ext x y
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, heI, heJ, blowupMatrix_iqsMask,
        ite_eq_left]
      obtain ⟨t, ht⟩ := hmemI x.1
      obtain ⟨u, hu⟩ := hmemJ y.1
      refine ⟨?_, ?_⟩
      · rw [Prod.map_fst, ← ht]
        exact (iqs_active_of_det_ne_zero hdet t).1
      · rw [Prod.map_fst, ← hu]
        exact (iqs_active_of_det_ne_zero hdet u).2
    rw [hW]
    exact iqs_det_submatrix_equiv_ne_zero hdet eI eJ

/-- The loop invariant: while fewer than `fuel` blocks are active and the masked matrix has rank `> (r − 1)d`, the
window procedure returns a nonsingular window. -/
theorem iqsWindowLoop_spec : ∀ (fuel : ℕ) (aR : Fin m → Bool) (aC : Fin n → Bool) (X : Fin p → Matrix (Fin d) (Fin d) ℚ),
    iqsCount aR + iqsCount aC < fuel → (r - 1) * d < (blowupMatrix (iqsMask aR aC B) X).rank →
    ∃ I J, (iqsWindowLoop F B d r fuel aR aC X).2 = some (I, J) ∧ StrictMono I ∧ StrictMono J ∧
      ((blowupMatrix B (iqsWindowLoop F B d r fuel aR aC X).1).submatrix (Prod.map I id) (Prod.map J id)).det ≠ 0
  | 0, _, _, _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | fuel + 1, aR, aC, X, hc, h => by
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0
        have h0 := Matrix.rank_le_card_width (blowupMatrix (iqsMask aR aC B) X)
        simp only [Fintype.card_prod, Fintype.card_fin, mul_zero] at h0
        omega
      · exact hd0
    have hX' := roundUpRank_spec F (iqsMask aR aC B) d r X h
    obtain ⟨I, J, hIJ, hdet⟩ := iqsSizedMinor_spec F _ hX'
    rw [iqsWindowLoop]
    simp only [hIJ]
    cases hb : (List.finRange n).find? (iqsPartial J) with
    | some b =>
      simp only
      have hbp : iqsPartial J b = true := List.find?_some hb
      have hbact : aC b = true := by
        have hb' := hbp
        simp only [iqsPartial, decide_eq_true_eq] at hb'
        obtain ⟨⟨t, ht⟩, -⟩ := hb'
        rw [← ht]
        exact (iqs_active_of_det_ne_zero hdet t).2
      have hlt := iqsCount_update_lt aC hbact
      exact iqsWindowLoop_spec fuel aR (Function.update aC b false) _ (by omega) (iqs_rank_delete_col hdet hbp)
    | none =>
      simp only
      cases ha : (List.finRange m).find? (iqsPartial I) with
      | some a =>
        simp only
        have hap : iqsPartial I a = true := List.find?_some ha
        have haact : aR a = true := by
          have ha' := hap
          simp only [iqsPartial, decide_eq_true_eq] at ha'
          obtain ⟨⟨t, ht⟩, -⟩ := ha'
          rw [← ht]
          exact (iqs_active_of_det_ne_zero hdet t).1
        have hlt := iqsCount_update_lt aR haact
        exact iqsWindowLoop_spec fuel (Function.update aR a false) aC _ (by omega) (iqs_rank_delete_row hdet hap)
      | none =>
        simp only
        have hnpJ : ∀ b, iqsPartial J b = false := fun b => by
          have := List.find?_eq_none.1 hb b (List.mem_finRange b)
          simpa using this
        have hnpI : ∀ a, iqsPartial I a = false := fun a => by
          have := List.find?_eq_none.1 ha a (List.mem_finRange a)
          simpa using this
        exact iqs_window_of_not_partial hdet hd hnpI hnpJ

/-- One round of the window procedure returns the rounded coefficients or recurses on them. -/
theorem iqsWindowLoop_succ_fst (fuel : ℕ) (aR : Fin m → Bool) (aC : Fin n → Bool)
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    (iqsWindowLoop F B d r (fuel + 1) aR aC X).1 = roundUpRank F (iqsMask aR aC B) d r X ∨
      ∃ aR' aC', (iqsWindowLoop F B d r (fuel + 1) aR aC X).1 =
        (iqsWindowLoop F B d r fuel aR' aC' (roundUpRank F (iqsMask aR aC B) d r X)).1 := by
  rw [iqsWindowLoop]
  cases hIJ : iqsSizedMinor F (blowupMatrix (iqsMask aR aC B) (roundUpRank F (iqsMask aR aC B) d r X)) (r * d) with
  | none =>
    simp only
    exact Or.inl trivial
  | some IJ =>
    obtain ⟨I, J⟩ := IJ
    simp only
    cases hb : (List.finRange n).find? (iqsPartial J) with
    | some b =>
      simp only
      exact Or.inr ⟨aR, Function.update aC b false, rfl⟩
    | none =>
      simp only
      cases ha : (List.finRange m).find? (iqsPartial I) with
      | some a =>
        simp only
        exact Or.inr ⟨Function.update aR a false, aC, rfl⟩
      | none =>
        simp only
        exact Or.inl trivial

/-- The coefficients returned by the window procedure are rounded coefficients: integers in `{0, …, r d}`. -/
theorem iqsWindowLoop_entry : ∀ (fuel : ℕ) (aR : Fin m → Bool) (aC : Fin n → Bool)
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ), (∀ i j k, ∃ t : ℕ, t ≤ r * d ∧ X i j k = t) →
    ∀ i j k, ∃ t : ℕ, t ≤ r * d ∧ (iqsWindowLoop F B d r fuel aR aC X).1 i j k = t
  | 0, _, _, _, hX => hX
  | fuel + 1, aR, aC, X, _ => by
    intro i j k
    rcases iqsWindowLoop_succ_fst fuel aR aC X with h | ⟨aR', aC', h⟩
    · rw [h]
      exact roundUpRank_entry F _ d r X i j k
    · rw [h]
      exact iqsWindowLoop_entry fuel aR' aC' _ (roundUpRank_entry F _ d r X) i j k

/-- Masking no block changes nothing. -/
theorem iqsMask_true (B : Fin p → Matrix (Fin m) (Fin n) ℚ) : iqsMask (fun _ => true) (fun _ => true) B = B := by
  funext i
  ext a b
  simp [iqsMask]

/-- Initially all blocks are active. -/
theorem iqsCount_true {k : ℕ} : iqsCount (fun _ : Fin k => true) = k := by
  simp [iqsCount]

variable (F B d r)

/-- **[IQS18] Lemma 4.1** (regularity of blow-ups, constructive, with windows) over `ℚ`, for rectangular spaces
`ℬ = ⟨B₁, …, B_p⟩ ≤ M(m × n, ℚ)`: if `A = Σᵢ Bᵢ ⊗ Xᵢ ∈ ℬ^{d}` has `rk A > (r − 1) d`, the algorithm returns
`Ã = Σᵢ Bᵢ ⊗ X̃ᵢ ∈ ℬ^{d}` and an `r × r` window `(I, J)`, `I`, `J` strictly increasing, whose blocks form a nonsingular
`rd × rd` matrix. -/
theorem iqs18_lemma_4_1_rect (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (h : (r - 1) * d < (blowupMatrix B X).rank) :
    ∃ I J, (iqsRegularize F B d r X).2 = some (I, J) ∧ StrictMono I ∧ StrictMono J ∧
      ((blowupMatrix B (iqsRegularize F B d r X).1).submatrix (Prod.map I id) (Prod.map J id)).det ≠ 0 :=
  iqsWindowLoop_spec (m + n + 1) (fun _ => true) (fun _ => true) X (by rw [iqsCount_true, iqsCount_true]; omega)
    (by rwa [iqsMask_true])

/-- **Size of the output** (for the bit bounds of stage S3.9): the coefficients of `Ã` are integers in
`{0, 1, …, r d}`. -/
theorem iqsRegularize_entry (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (i : Fin p) (j k : Fin d) :
    ∃ t : ℕ, t ≤ r * d ∧ (iqsRegularize F B d r X).1 i j k = t := by
  rcases iqsWindowLoop_succ_fst (F := F) (B := B) (d := d) (r := r) (m + n) (fun _ => true) (fun _ => true) X with
    h | ⟨aR', aC', h⟩
  · rw [iqsRegularize, h]
    exact roundUpRank_entry F _ d r X i j k
  · rw [iqsRegularize, h]
    exact iqsWindowLoop_entry (m + n) aR' aC' _ (roundUpRank_entry F _ d r X) i j k

end Loop

/-- **[IQS18] Lemma 4.1** (Regularity of blow-ups), over `F = ℚ` ([IQS18] p. 13: "For `ℬ ≤ M(n, F)` and
`𝒜 = ℬ^{d}` [...]. Given a matrix `A ∈ 𝒜` with `rk A > (r − 1)d`, there exists a deterministic algorithm that returns
`Ã ∈ 𝒜` and an `r × r` window `W` in `Ã` such that `W` is nonsingular (of rank `rd`)."). Here `ℬ` is spanned by
`B`, `A = Σᵢ Bᵢ ⊗ Xᵢ`, the algorithm is `iqsRegularize F` (computable, given a maximal-minor finder `F`), and its
output is `Ã = Σᵢ Bᵢ ⊗ X̃ᵢ` with the window `I = (i₁ < ⋯ < i_r)`, `J = (j₁ < ⋯ < j_r)`: the sub-matrix of the blocks
`(i_k, j_ℓ)` is nonsingular. The field-size hypothesis `|F| = (rd)^{Ω(1)}` is void over `ℚ`; the operation and bit
bounds are stage S3.9. -/
theorem iqs18_lemma_4_1 (F : MaxMinorFinder ℚ) {p n : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) ℚ) (d r : ℕ)
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (h : (r - 1) * d < (blowupMatrix B X).rank) :
    ∃ I J, (iqsRegularize F B d r X).2 = some (I, J) ∧ StrictMono I ∧ StrictMono J ∧
      ((blowupMatrix B (iqsRegularize F B d r X).1).submatrix (Prod.map I id) (Prod.map J id)).det ≠ 0 :=
  iqs18_lemma_4_1_rect F B d r X h

/-- For `r = 0` the procedure returns the empty window, whatever the input. -/
theorem iqsRegularize_zero (F : MaxMinorFinder ℚ) {p m n : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (d : ℕ)
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    ∃ I J, (iqsRegularize F B d 0 X).2 = some (I, J) ∧ StrictMono I ∧ StrictMono J ∧
      ((blowupMatrix B (iqsRegularize F B d 0 X).1).submatrix (Prod.map I id) (Prod.map J id)).det ≠ 0 := by
  classical
  suffices hs : ∃ I J, (iqsRegularize F B d 0 X).2 = some (I, J) by
    obtain ⟨I, J, h⟩ := hs
    refine ⟨I, J, h, fun a => a.elim0, fun a => a.elim0, ?_⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have hempty : ∀ t : Fin (0 * d), False := fun t => absurd t.isLt (by simp)
  unfold iqsRegularize
  rw [iqsWindowLoop]
  obtain ⟨I, J, hIJ, -⟩ := iqsSizedMinor_spec F (blowupMatrix (iqsMask (fun _ => true) (fun _ => true) B)
    (roundUpRank F (iqsMask (fun _ => true) (fun _ => true) B) d 0 X)) (s := 0 * d) (by rw [zero_mul]; omega)
  have hnpJ : (List.finRange n).find? (iqsPartial J) = none := by
    rw [List.find?_eq_none]
    intro b _
    simp only [iqsPartial, decide_eq_true_eq, not_and, not_forall, not_exists]
    rintro ⟨t, -⟩
    exact (hempty t).elim
  have hnpI : (List.finRange m).find? (iqsPartial I) = none := by
    rw [List.find?_eq_none]
    intro a _
    simp only [iqsPartial, decide_eq_true_eq, not_and, not_forall, not_exists]
    rintro ⟨t, -⟩
    exact (hempty t).elim
  have hlenI : (iqsBlocks I).length = 0 := by
    rw [List.length_eq_zero_iff, iqsBlocks, List.filter_eq_nil_iff]
    intro b _
    simp only [decide_eq_true_eq, not_exists]
    exact fun t => (hempty t).elim
  have hlenJ : (iqsBlocks J).length = 0 := by
    rw [List.length_eq_zero_iff, iqsBlocks, List.filter_eq_nil_iff]
    intro b _
    simp only [decide_eq_true_eq, not_exists]
    exact fun t => (hempty t).elim
  simp only [hIJ, hnpJ, hnpI]
  exact ⟨_, _, by unfold iqsWindowOf; rw [dite_eq_left ⟨hlenI, hlenJ⟩]⟩

/-- **[IQS18] Lemma 4.1** over `ℚ` with the hypothesis read over the integers, exactly as in the paper:
`rk A > (r − 1)d` in `ℤ` (for `r = 0` it is void, and the window is empty). For `r ≥ 1` this is `iqs18_lemma_4_1`. -/
theorem iqs18_lemma_4_1_int (F : MaxMinorFinder ℚ) {p n : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) ℚ) (d r : ℕ)
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (h : ((r : ℤ) - 1) * d < (blowupMatrix B X).rank) :
    ∃ I J, (iqsRegularize F B d r X).2 = some (I, J) ∧ StrictMono I ∧ StrictMono J ∧
      ((blowupMatrix B (iqsRegularize F B d r X).1).submatrix (Prod.map I id) (Prod.map J id)).det ≠ 0 := by
  rcases r with _ | r
  · exact iqsRegularize_zero F B d X
  · refine iqs18_lemma_4_1 F B d (r + 1) X ?_
    have h' : ((r : ℤ) * d) < (blowupMatrix B X).rank := by push_cast at h; linarith
    rw [Nat.add_sub_cancel]
    exact_mod_cast h'

/-! ### The interface for the main loop -/

/-- **The constructive regularity lemma over `ℚ`**, as a `RoundUpOpt` (for any maximal-minor finder `F`). -/
def iqsRoundUpOpt (F : MaxMinorFinder ℚ) : RoundUpOpt ℚ where
  run B d r X := iqsRegularize F B d r X
  window_det_ne_zero B d r X h := by
    obtain ⟨I, J, h1, -, -, h2⟩ := iqs18_lemma_4_1 F B d r X h
    exact ⟨I, J, h1, h2⟩

end ShortestVectorLIP.ShrunkSubspace
