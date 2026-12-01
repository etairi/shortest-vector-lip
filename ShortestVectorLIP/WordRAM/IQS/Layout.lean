import ShortestVectorLIP.Algorithm.ShrunkIQS
import ShortestVectorLIP.WordRAM.LinAlg.RatSolve

/-!
# [IQS18] on the word RAM, I: the memory layout of the index types

The word-RAM implementation of the shrunk-subspace oracle `Algorithm.iqsShrunkSubspaceOracle` (the construction of
[IQS18] Thm. 1.5 with the regularity lemma [IQS18] Lemma 4.1) stores every vector and matrix of the Level-F functions
row-major in memory. The Level-F functions index their vectors and matrices by products of `Fin` types, enumerated
through `FinEnum` (the order matters: the Bareiss finder reads a matrix through `FinEnum.equiv`, and `backwardSelect`
and `wongGens` follow `FinEnum.toList`). This module shows that every such enumeration is the lexicographic one, so
that all the index types on the path of the oracle are laid out row-major, which is also the Kronecker layout. It
proves no numbered lemma of the paper.

* Mathlib's `FinEnum.fin` enumerates `Fin k` in increasing order (`finEnum_equiv_fin_val`, `finEnum_toList_fin`), and
  `FinEnum.prod` enumerates `α × β` lexicographically (`finEnum_toList_prod`, `finEnum_card_prod`,
  `finEnum_equiv_prod_val`: `equiv (a, b) = equiv a · card β + equiv b`, and `finEnum_equiv_symm_prod_fst_val`,
  `finEnum_equiv_symm_prod_snd_val` for the inverse).
* For the index types of the oracle: `Fin n × Fin d` is `a d + j` (`finEnum_equiv_fin_prod_val`), and the
  coefficient indices `Fin p × Fin D × Fin D` are `i D² + j D + k` (`finEnum_equiv_fin_prod3_val`), which is also
  `blowupFlatIdx` (`blowupFlatIdx_val_eq_finEnum`) and the inverse of `iqsIdx` (`blowupFlatIdx_eq_iqsIdx_symm`,
  `iqsIdx_fst_val`, …): the address of `Xᵢ[j, k]` in a family of `D × D` matrices stored one after the other.
* `blowupAssoc` is the identity on flattened indices (`finEnum_equiv_blowupAssoc_val`): `((Fin n × Fin d) × Fin d')`
  and `Fin n × Fin (d d')` have the same layout.
* `squarePad A` puts `A` in the top left corner of a zero matrix (`squarePad_apply`).
* The table of the Bareiss finder is the row-major matrix (`matAt_submatrix_iff_ratTableAt`), and `Fin`-indexed
  matrices and vectors are their own flattenings (`matAt_submatrix_fin_iff`, `vecAt_comp_fin_iff`,
  `matAt_iff_ratTableAt_bareissTable`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open ShortestVectorLIP.ShrunkSubspace Cslib.LinearAlgebra

/-! ### Products of lists -/

/-- Entry `t` of the product list `l₁ ×ˢ l₂` is `(l₁[t / |l₂|], l₂[t % |l₂|])`. -/
theorem getElem_product_eq {α β : Type*} (l₁ : List α) (l₂ : List β) {t : ℕ} (ht : t < (l₁ ×ˢ l₂).length)
    (h₁ : t / l₂.length < l₁.length) (h₂ : t % l₂.length < l₂.length) :
    (l₁ ×ˢ l₂)[t] = (l₁[t / l₂.length], l₂[t % l₂.length]) := by
  induction l₁ generalizing t with
  | nil => simp at ht
  | cons a l₁ ih =>
    have hL : 0 < l₂.length := by
      rcases Nat.eq_zero_or_pos l₂.length with h | h
      · rw [h, Nat.mod_zero] at h₂
        exact absurd h₂ (Nat.not_lt_zero _)
      · exact h
    simp only [List.product_cons]
    rw [List.getElem_append]
    by_cases hlt : t < l₂.length
    · rw [dite_eq_left (by simpa using hlt)]
      have e1 : t / l₂.length = 0 := Nat.div_eq_of_lt hlt
      have e2 : t % l₂.length = t := Nat.mod_eq_of_lt hlt
      simp only [List.getElem_map, e1, e2, List.getElem_cons_zero]
    · rw [dite_eq_right (by simpa using hlt)]
      replace hlt := Nat.le_of_not_lt hlt
      have hq : t / l₂.length = (t - l₂.length) / l₂.length + 1 := Nat.div_eq_sub_div hL hlt
      have hr : t % l₂.length = (t - l₂.length) % l₂.length := Nat.mod_eq_sub_mod hlt
      have ht' : t - l₂.length < (l₁ ×ˢ l₂).length := by
        rw [List.length_product]
        rw [List.length_product, List.length_cons] at ht
        rw [Nat.add_mul, one_mul] at ht
        omega
      have h₁' : (t - l₂.length) / l₂.length < l₁.length := by
        rw [List.length_cons] at h₁
        omega
      have h₂' : (t - l₂.length) % l₂.length < l₂.length := Nat.mod_lt _ hL
      simp only [List.length_map]
      rw [ih ht' h₁' h₂']
      simp only [hq, hr, List.getElem_cons_succ]

/-! ### `FinEnum` enumerations -/

section FinEnumLayout

variable {α β : Type*} [FinEnum α] [FinEnum β]

/-- The enumeration list of `α` has `card α` entries. -/
theorem finEnum_length_toList : (FinEnum.toList α).length = FinEnum.card α := by
  simp [FinEnum.toList]

/-- An index of the enumeration list is below `card α`. -/
theorem finEnum_lt_card_of_lt_length {t : ℕ} (ht : t < (FinEnum.toList α).length) : t < FinEnum.card α := by
  rwa [finEnum_length_toList] at ht

/-- Entry `t` of the enumeration list is `equiv.symm t`. -/
theorem finEnum_getElem_toList {t : ℕ} (ht : t < (FinEnum.toList α).length) :
    (FinEnum.toList α)[t] = FinEnum.equiv.symm ⟨t, finEnum_lt_card_of_lt_length ht⟩ := by
  simp [FinEnum.toList]

/-- **`FinEnum.prod` is lexicographic**: the enumeration list of `α × β` is the product of the enumeration lists. -/
theorem finEnum_toList_prod : FinEnum.toList (α × β) = FinEnum.toList α ×ˢ FinEnum.toList β := by
  have hnd : (FinEnum.toList α ×ˢ FinEnum.toList β).Nodup :=
    FinEnum.nodup_toList.product FinEnum.nodup_toList
  change (List.finRange (FinEnum.toList α ×ˢ FinEnum.toList β).dedup.length).map
    (FinEnum.toList α ×ˢ FinEnum.toList β).dedup.get = _
  rw [List.map_get_finRange, hnd.dedup]

/-- `card (α × β) = card α · card β`. -/
theorem finEnum_card_prod : FinEnum.card (α × β) = FinEnum.card α * FinEnum.card β := by
  rw [← finEnum_length_toList, finEnum_toList_prod, List.length_product, finEnum_length_toList,
    finEnum_length_toList]

/-- An index below `card α · card β` has its quotient by `card β` below `card α`. -/
theorem finEnum_div_lt {t : ℕ} (ht : t < FinEnum.card α * FinEnum.card β) : t / FinEnum.card β < FinEnum.card α := by
  have hpos : 0 < FinEnum.card β := by
    rcases Nat.eq_zero_or_pos (FinEnum.card β) with h | h
    · rw [h, Nat.mul_zero] at ht
      exact absurd ht (Nat.not_lt_zero _)
    · exact h
  exact (Nat.div_lt_iff_lt_mul hpos).2 ht

/-- An index below `card α · card β` has its remainder by `card β` below `card β`. -/
theorem finEnum_mod_lt {t : ℕ} (ht : t < FinEnum.card α * FinEnum.card β) : t % FinEnum.card β < FinEnum.card β := by
  have hpos : 0 < FinEnum.card β := by
    rcases Nat.eq_zero_or_pos (FinEnum.card β) with h | h
    · rw [h, Nat.mul_zero] at ht
      exact absurd ht (Nat.not_lt_zero _)
    · exact h
  exact Nat.mod_lt _ hpos

/-- An index of `α × β` is below `card α · card β`. -/
theorem finEnum_lt_card_mul (t : Fin (FinEnum.card (α × β))) : (t : ℕ) < FinEnum.card α * FinEnum.card β :=
  lt_of_lt_of_eq t.isLt finEnum_card_prod

/-- **The inverse of the product enumeration**: index `t` of `α × β` is `(t / card β, t % card β)`. -/
theorem finEnum_equiv_symm_prod (t : Fin (FinEnum.card (α × β))) :
    (FinEnum.equiv.symm t : α × β) =
      (FinEnum.equiv.symm ⟨t / FinEnum.card β, finEnum_div_lt (finEnum_lt_card_mul t)⟩,
        FinEnum.equiv.symm ⟨t % FinEnum.card β, finEnum_mod_lt (finEnum_lt_card_mul t)⟩) := by
  have ht : (t : ℕ) < (FinEnum.toList (α × β)).length := by rw [finEnum_length_toList]; exact t.isLt
  have h1 := finEnum_getElem_toList ht
  have e : (⟨t, finEnum_lt_card_of_lt_length ht⟩ : Fin (FinEnum.card (α × β))) = t := rfl
  rw [e] at h1
  rw [← h1]
  have ht' : (t : ℕ) < (FinEnum.toList α ×ˢ FinEnum.toList β).length := by rwa [← finEnum_toList_prod]
  have hd : (t : ℕ) / (FinEnum.toList β).length < (FinEnum.toList α).length := by
    rw [finEnum_length_toList, finEnum_length_toList]
    exact finEnum_div_lt (finEnum_lt_card_mul t)
  have hm : (t : ℕ) % (FinEnum.toList β).length < (FinEnum.toList β).length := by
    rw [finEnum_length_toList]
    exact finEnum_mod_lt (finEnum_lt_card_mul t)
  simp only [finEnum_toList_prod]
  rw [getElem_product_eq _ _ ht' hd hm]
  simp only [finEnum_length_toList, finEnum_getElem_toList]

/-- The first component of index `t` of `α × β` has index `t / card β`. -/
theorem finEnum_equiv_symm_prod_fst_val (t : Fin (FinEnum.card (α × β))) :
    (FinEnum.equiv (FinEnum.equiv.symm t : α × β).1 : ℕ) = t / FinEnum.card β := by
  rw [finEnum_equiv_symm_prod, Equiv.apply_symm_apply]

/-- The second component of index `t` of `α × β` has index `t % card β`. -/
theorem finEnum_equiv_symm_prod_snd_val (t : Fin (FinEnum.card (α × β))) :
    (FinEnum.equiv (FinEnum.equiv.symm t : α × β).2 : ℕ) = t % FinEnum.card β := by
  rw [finEnum_equiv_symm_prod, Equiv.apply_symm_apply]

/-- **The product enumeration is lexicographic**: `equiv (a, b) = equiv a · card β + equiv b`. -/
theorem finEnum_equiv_prod_val (a : α) (b : β) :
    (FinEnum.equiv (a, b) : ℕ) = FinEnum.equiv a * FinEnum.card β + FinEnum.equiv b := by
  have h1 := finEnum_equiv_symm_prod_fst_val (α := α) (β := β) (FinEnum.equiv (a, b))
  have h2 := finEnum_equiv_symm_prod_snd_val (α := α) (β := β) (FinEnum.equiv (a, b))
  rw [Equiv.symm_apply_apply] at h1 h2
  rw [h1, h2]
  exact (Nat.div_add_mod' _ _).symm

end FinEnumLayout

section FinLayout

/-- **`FinEnum.fin` is the increasing order**: the enumeration list of `Fin k` is `List.finRange k`. -/
theorem finEnum_toList_fin (k : ℕ) : FinEnum.toList (Fin k) = List.finRange k := by
  change (List.finRange (List.finRange k).dedup.length).map (List.finRange k).dedup.get = _
  rw [List.map_get_finRange, (List.nodup_finRange k).dedup]

/-- `card (Fin k) = k`. -/
theorem finEnum_card_fin (k : ℕ) : FinEnum.card (Fin k) = k := FinEnum.card_fin

/-- Index `t` of `Fin k` is `t`. -/
theorem finEnum_equiv_symm_fin_val {k : ℕ} (t : Fin (FinEnum.card (Fin k))) :
    ((FinEnum.equiv.symm t : Fin k) : ℕ) = t := by
  have ht : (t : ℕ) < (FinEnum.toList (Fin k)).length := by rw [finEnum_length_toList]; exact t.isLt
  have h1 := finEnum_getElem_toList ht
  have e : (⟨t, finEnum_lt_card_of_lt_length ht⟩ : Fin (FinEnum.card (Fin k))) = t := rfl
  rw [e] at h1
  rw [← h1]
  have ht' : (t : ℕ) < (List.finRange k).length := by rwa [← finEnum_toList_fin]
  simp only [finEnum_toList_fin, List.getElem_finRange, Fin.val_cast]

/-- **The index of `i : Fin k` is `i`.** -/
theorem finEnum_equiv_fin_val {k : ℕ} (i : Fin k) : (FinEnum.equiv i : ℕ) = i := by
  have h := finEnum_equiv_symm_fin_val (FinEnum.equiv i)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- The inverse enumeration of `Fin k` is `Fin.cast`. -/
theorem finEnum_equiv_symm_fin {k : ℕ} (t : Fin (FinEnum.card (Fin k))) :
    (FinEnum.equiv.symm t : Fin k) = Fin.cast (finEnum_card_fin k) t :=
  Fin.ext (finEnum_equiv_symm_fin_val t)

/-- **`Fin n × Fin d` is laid out as `a d + j`** (the Kronecker layout). -/
theorem finEnum_equiv_fin_prod_val {n d : ℕ} (a : Fin n) (j : Fin d) :
    (FinEnum.equiv (a, j) : ℕ) = a * d + j := by
  rw [finEnum_equiv_prod_val, finEnum_equiv_fin_val, finEnum_equiv_fin_val, finEnum_card_fin]

/-- `card (Fin n × Fin d) = n d`. -/
theorem finEnum_card_fin_prod (n d : ℕ) : FinEnum.card (Fin n × Fin d) = n * d := by
  rw [finEnum_card_prod, finEnum_card_fin, finEnum_card_fin]

/-- Index `t` of `Fin n × Fin d` is `(t / d, t % d)`. -/
theorem finEnum_equiv_symm_fin_prod_val {n d : ℕ} (t : Fin (FinEnum.card (Fin n × Fin d))) :
    (((FinEnum.equiv.symm t : Fin n × Fin d).1 : ℕ) = t / d) ∧ (((FinEnum.equiv.symm t : Fin n × Fin d).2 : ℕ) = t % d) := by
  have h1 := finEnum_equiv_symm_prod_fst_val (α := Fin n) (β := Fin d) t
  have h2 := finEnum_equiv_symm_prod_snd_val (α := Fin n) (β := Fin d) t
  rw [finEnum_equiv_fin_val, finEnum_card_fin] at h1 h2
  exact ⟨h1, h2⟩

/-- The index `a d + j` of `Fin n × Fin d` is `(a, j)`. -/
theorem finEnum_equiv_symm_fin_prod {n d : ℕ} (a : Fin n) (j : Fin d)
    (h : a * d + j < FinEnum.card (Fin n × Fin d)) :
    (FinEnum.equiv.symm ⟨a * d + j, h⟩ : Fin n × Fin d) = (a, j) := by
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (finEnum_equiv_fin_prod_val a j).symm

/-- The enumeration list of `Fin n × Fin d` is `finRange n ×ˢ finRange d`. -/
theorem finEnum_toList_fin_prod (n d : ℕ) :
    FinEnum.toList (Fin n × Fin d) = List.finRange n ×ˢ List.finRange d := by
  rw [finEnum_toList_prod, finEnum_toList_fin, finEnum_toList_fin]

/-- **The coefficient indices `Fin p × Fin D × Fin D` are laid out as `i D² + j D + k`**: the address of `Xᵢ[j, k]`
in a family of `D × D` matrices stored one after the other, row-major. -/
theorem finEnum_equiv_fin_prod3_val {p D : ℕ} (i : Fin p) (j k : Fin D) :
    (FinEnum.equiv (i, j, k) : ℕ) = i * (D * D) + (j * D + k) := by
  rw [finEnum_equiv_prod_val, finEnum_equiv_fin_val, finEnum_equiv_fin_prod_val, finEnum_card_fin_prod]

/-- The enumeration list of the coefficient indices `Fin p × Fin D × Fin D` (the order of `backwardSelect` and of
`wongGens`): lexicographic. -/
theorem finEnum_toList_fin_prod3 (p D : ℕ) :
    FinEnum.toList (Fin p × Fin D × Fin D) = List.finRange p ×ˢ (List.finRange D ×ˢ List.finRange D) := by
  rw [finEnum_toList_prod, finEnum_toList_fin, finEnum_toList_fin_prod]

end FinLayout

/-! ### Blow-up indices -/

section BlowUp

/-- **`blowupAssoc` is the identity on flattened indices**: `(Fin n × Fin d) × Fin d'` and `Fin n × Fin (d d')` have
the same layout `(a d + j) d' + t`. -/
theorem finEnum_equiv_blowupAssoc_val {n d d' : ℕ} (x : (Fin n × Fin d) × Fin d') :
    (FinEnum.equiv (blowupAssoc (Fin n) d d' x) : ℕ) = FinEnum.equiv x := by
  obtain ⟨⟨a, j⟩, t⟩ := x
  rw [finEnum_equiv_prod_val (α := Fin n × Fin d), finEnum_equiv_fin_prod_val, finEnum_equiv_fin_val,
    finEnum_card_fin]
  simp only [blowupAssoc, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq]
  rw [finEnum_equiv_fin_prod_val, finProdFinEquiv_apply_val]
  ring

/-- `blowupFlatIdx (i, j, k) = i D² + j D + k`. -/
theorem blowupFlatIdx_val {p D : ℕ} (x : Fin p × Fin D × Fin D) :
    (blowupFlatIdx p D x : ℕ) = x.1 * (D * D) + (x.2.1 * D + x.2.2) := by
  obtain ⟨i, j, k⟩ := x
  simp only [blowupFlatIdx, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    finProdFinEquiv_apply_val]
  ring

/-- `blowupFlatIdx` is the `FinEnum` index of the coefficient indices. -/
theorem blowupFlatIdx_val_eq_finEnum {p D : ℕ} (x : Fin p × Fin D × Fin D) :
    (blowupFlatIdx p D x : ℕ) = FinEnum.equiv x := by
  obtain ⟨i, j, k⟩ := x
  rw [blowupFlatIdx_val, finEnum_equiv_fin_prod3_val]

/-- `iqsIdx t = (t / D², (t mod D²) / D, t mod D)`: first component. -/
theorem iqsIdx_fst_val {p D : ℕ} (t : Fin (p * (D * D))) : ((iqsIdx p D t).1 : ℕ) = t / (D * D) := by
  simp [iqsIdx, Fin.divNat]

/-- Second component of `iqsIdx t`. -/
theorem iqsIdx_snd_fst_val {p D : ℕ} (t : Fin (p * (D * D))) : ((iqsIdx p D t).2.1 : ℕ) = t % (D * D) / D := by
  simp [iqsIdx, Fin.divNat, Fin.modNat]

/-- Third component of `iqsIdx t`. -/
theorem iqsIdx_snd_snd_val {p D : ℕ} (t : Fin (p * (D * D))) : ((iqsIdx p D t).2.2 : ℕ) = t % D := by
  simp [iqsIdx, Fin.modNat]

/-- **`blowupFlatIdx` is the inverse of `iqsIdx`**: both flatten `(i, j, k)` to `i D² + j D + k`. -/
theorem blowupFlatIdx_eq_iqsIdx_symm (p D : ℕ) : blowupFlatIdx p D = (iqsIdx p D).symm := by
  ext x
  obtain ⟨i, j, k⟩ := x
  simp only [blowupFlatIdx, iqsIdx, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_symm]

/-- `(iqsIdx p D).symm (i, j, k) = i D² + j D + k`. -/
theorem iqsIdx_symm_val {p D : ℕ} (x : Fin p × Fin D × Fin D) :
    ((iqsIdx p D).symm x : ℕ) = x.1 * (D * D) + (x.2.1 * D + x.2.2) := by
  rw [← blowupFlatIdx_eq_iqsIdx_symm, blowupFlatIdx_val]

/-- The flattened coefficients: entry `t` of `flatCoeffs X` is `Xᵢ[j, k]` for `(i, j, k) = iqsIdx t`. -/
theorem flatCoeffs_apply {K : Type} {p D : ℕ} (X : Fin p → Matrix (Fin D) (Fin D) K) (t : Fin (p * (D * D))) :
    flatCoeffs X t = X (iqsIdx p D t).1 (iqsIdx p D t).2.1 (iqsIdx p D t).2.2 := by
  rw [flatCoeffs, blowupFlatIdx_eq_iqsIdx_symm, Equiv.symm_symm]

/-- The unflattened coefficients: `(unflatCoeffs c)ᵢ[j, k]` is entry `i D² + j D + k` of `c`. -/
theorem unflatCoeffs_apply_val {K : Type} {p D : ℕ} (c : Fin (p * (D * D)) → K) (i : Fin p) (j k : Fin D) :
    unflatCoeffs c i j k = c (blowupFlatIdx p D (i, j, k)) := rfl

end BlowUp

/-! ### Zero padding -/

section SquarePad

variable {p m n : ℕ}

/-- **`squarePad A`** has `A` in its top left corner (rows `< m`, columns `< n`) and zeros elsewhere. -/
theorem squarePad_apply (A : Fin p → Matrix (Fin m) (Fin n) ℤ) (g : Fin p) (i j : Fin (m + n)) :
    squarePad A g i j = if h : (i : ℕ) < m ∧ (j : ℕ) < n then (A g ⟨i, h.1⟩ ⟨j, h.2⟩ : ℚ) else 0 := by
  have hrow : ∀ i : Fin (m + n), finSumFinEquiv.symm i =
      if h : (i : ℕ) < m then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i - m, by omega⟩ := by
    intro i
    by_cases h : (i : ℕ) < m
    · rw [dite_eq_left h, Equiv.symm_apply_eq]
      exact Fin.ext rfl
    · rw [dite_eq_right h, Equiv.symm_apply_eq]
      exact Fin.ext (by simp; omega)
  have hcol : ∀ j : Fin (m + n), (finSumFinEquiv.trans (finCongr (Nat.add_comm n m))).symm j =
      if h : (j : ℕ) < n then Sum.inl ⟨j, h⟩ else Sum.inr ⟨j - n, by omega⟩ := by
    intro j
    by_cases h : (j : ℕ) < n
    · rw [dite_eq_left h, Equiv.symm_apply_eq]
      exact Fin.ext rfl
    · rw [dite_eq_right h, Equiv.symm_apply_eq]
      exact Fin.ext (by simp; omega)
  simp only [squarePad, Matrix.reindex_apply, Matrix.submatrix_apply, hrow, hcol, padMatrix]
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < n <;> simp [hi, hj, castQ]

end SquarePad

/-! ### The row-major table of a matrix -/

section Tables

variable {w : ℕ} {mem : ℕ → ℕ} {q f : ℕ}

/-- **The table of the Bareiss finder is the row-major matrix**: the matrix `M` read through the enumerations of its
index types is stored at `q` (`MatAt`) iff its table `bareissTable M` is (`RatTableAt`); the cells are the same. -/
theorem matAt_submatrix_iff_ratTableAt {α β : Type} [FinEnum α] [FinEnum β] (M : Matrix α β ℚ) :
    MatAt w mem q (M.submatrix FinEnum.equiv.symm FinEnum.equiv.symm) f ↔
      RatTableAt w mem q (MaxMinorFinder.bareissTable M) f := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨MaxMinorFinder.bareissTable_wellFormed M,
      (by show q + 2 + FinEnum.card α * FinEnum.card β ≤ f; omega), h2, h3, fun i hi j hj => ?_⟩
    rw [MaxMinorFinder.bareissTable_entry M hi hj]
    exact h4 ⟨i, hi⟩ ⟨j, hj⟩
  · rintro ⟨-, h2, h3, h4, h5⟩
    have h2' : q + 2 + FinEnum.card α * FinEnum.card β ≤ f := h2
    refine ⟨by omega, h3, h4, fun i j => ?_⟩
    have := h5 i i.isLt j j.isLt
    rw [MaxMinorFinder.bareissTable_entry M i.isLt j.isLt] at this
    exact this

/-- Two matrices with the same entries after a cast of the dimensions have the same representation. -/
theorem matAt_congr_dims {k l k' l' : ℕ} (hk : k' = k) (hl : l' = l) {M : Matrix (Fin k) (Fin l) ℚ}
    {N : Matrix (Fin k') (Fin l') ℚ} (h : ∀ i j, N i j = M (Fin.cast hk i) (Fin.cast hl j)) :
    MatAt w mem q N f ↔ MatAt w mem q M f := by
  subst hk hl
  have : N = M := by
    ext i j
    exact h i j
  rw [this]

/-- Two vectors with the same entries after a cast of the length have the same representation. -/
theorem vecAt_congr_dim {k k' : ℕ} (hk : k' = k) {v : Fin k → ℚ} {u : Fin k' → ℚ}
    (h : ∀ i, u i = v (Fin.cast hk i)) : VecAt w mem q u f ↔ VecAt w mem q v f := by
  subst hk
  have : u = v := funext h
  rw [this]

/-- **A `Fin`-indexed matrix is its own flattening.** -/
theorem matAt_submatrix_fin_iff {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℚ) :
    MatAt w mem q (M.submatrix FinEnum.equiv.symm FinEnum.equiv.symm) f ↔ MatAt w mem q M f :=
  matAt_congr_dims (finEnum_card_fin k) (finEnum_card_fin l) fun i j => by
    rw [Matrix.submatrix_apply, finEnum_equiv_symm_fin, finEnum_equiv_symm_fin]

/-- **A `Fin`-indexed vector is its own flattening.** -/
theorem vecAt_comp_fin_iff {k : ℕ} (v : Fin k → ℚ) :
    VecAt w mem q (v ∘ FinEnum.equiv.symm) f ↔ VecAt w mem q v f :=
  vecAt_congr_dim (finEnum_card_fin k) fun i => by
    rw [Function.comp_apply, finEnum_equiv_symm_fin]

/-- **The table of a `Fin`-indexed matrix**: `MatAt M ↔ RatTableAt (bareissTable M)`. -/
theorem matAt_iff_ratTableAt_bareissTable {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℚ) :
    MatAt w mem q M f ↔ RatTableAt w mem q (MaxMinorFinder.bareissTable M) f := by
  rw [← matAt_submatrix_fin_iff, matAt_submatrix_iff_ratTableAt]

end Tables

end ShortestVectorLIP.WordRAM.IqsW
