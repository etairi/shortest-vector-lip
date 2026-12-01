import ShortestVectorLIP.WordRAM.IQS.Layout
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsChainLoop

/-!
# [IQS18] on the word RAM, IV: the rank increment and the main loop in the form of the programs

The word-RAM implementation of the shrunk-subspace oracle `Algorithm.iqsShrunkSubspaceOracle` computes the Level-F
functions of `ShrunkSubspace/IQS/` exactly, but not literally. This module restates the rank increment ([IQS18]
Thm. 5.1; [IQS17] Algorithm 2, `incrementRank`), the rounds of the main loop ([IQS18] Thm. 1.5, `mainRound`,
`roundFinish`, `roundCoeffs`) and the final step of the oracle (`Algorithm.iqsCertGens`) in the form the programs
execute, and proves that the outputs coincide. No Level-F definition is changed. It proves no numbered lemma of the
paper.

* **Searches over enumerated types** (`finEnum_find?_toList`, `finEnum_flatMap_toList`): a search or a concatenation over
  `FinEnum.toList α` is one over the indices `0, …, card α − 1` through `equiv.symm` (lexicographic for the family
  indices `Fin p × Fin d × Fin d`, `Layout.lean`).
* **The exit search of the second Wong sequence with the current spanning list** (`wongExitLoop`,
  `searchNat_wongExitTest_eq_wongExitLoop`): the search of [IQS17] Algorithm 2, lines 1–6, keeps the basis `W_k` of the
  current member and computes the next one from it (`wongNextSpan`), instead of recomputing `wongGens k` from `0` in
  every test.
* **The backward selection reading a table** (`backSelT`, `backwardSelect_eq_backSelT`): line 9 reads `W_i` from any
  table that agrees with `wongGens` below `ℓ`.
* **The search for `λ` as a loop over `c < k`** (`findLambda_range_map`), for `S = {0, …, k − 1}` (`natScalars N` is
  `k = N + 2`, `natScalars_eq_range_map`).
* **Single-evaluation forms** (`incrementFromPath_eq_let`, `incrementRank_eq_let`, `mainRound_eq_let`,
  `roundFinish_eq_let`): every subterm that the Level-F definition repeats is bound once.
* **The final step** (`certGensOf`, `iqsCertGens_eq_certGensOf`): the certificate list of the rank increment does not
  depend on `d'` and `S`, so the oracle may run the rank increment with any `d'` and `S`.
* **Flattened coefficients** (`flatEntry`, `flatEntry_reindex_blowupAssoc`, `vec_equiv_symm`): the reindexing
  `(ℬ^{d})^{r+1} ≅ ℬ^{d(r+1)}` of `roundCoeffs` does not move any entry of the row-major flattening, and the vector of a
  matrix (the right-hand side of `coeffsOf`) is its row-major flattening.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open ShortestVectorLIP.ShrunkSubspace
open scoped Kronecker Matrix

/-! ### Searches over enumerated types -/

section Enum

variable {α β : Type*} [FinEnum α]

/-- **A search over an enumerated type** is a search over its indices `0, …, card α − 1`. -/
theorem finEnum_find?_toList (q : α → Bool) :
    (FinEnum.toList α).find? q = ((List.finRange (FinEnum.card α)).find? fun t => q (FinEnum.equiv.symm t)).map
      FinEnum.equiv.symm := by
  rw [FinEnum.toList, List.find?_map]
  rfl

/-- **A concatenation over an enumerated type** is one over its indices `0, …, card α − 1`. -/
theorem finEnum_flatMap_toList (f : α → List β) :
    (FinEnum.toList α).flatMap f = (List.finRange (FinEnum.card α)).flatMap fun t => f (FinEnum.equiv.symm t) := by
  rw [FinEnum.toList, List.flatMap_map]

end Enum

/-! ### The rank increment -/

section Increment

variable {K : Type} [Field K] [DecidableEq K] (F : MaxMinorFinder K) {ι m n : Type} [Fintype m] [Fintype n]
  [FinEnum m] [FinEnum n] [DecidableEq m] [DecidableEq n] [FinEnum ι] (A₀ : Matrix m n K) (A : ι → Matrix m n K)

/-- The next spanning list of the second Wong sequence ([IQS17] Algorithm 2, line 5) from a basis `L` of the current
member: `Aᵢ v` for `v` running over the preimages of `L` and the kernel vectors of `A₀`, `i` in the enumeration of `ι`. -/
def wongNextSpan (L : List (m → K)) : List (m → K) :=
  (FinEnum.toList ι).flatMap fun i => ((L.map (F.pre A₀) ++ F.kerList A₀).map fun v => A i *ᵥ v)

omit [DecidableEq K] in
/-- `wongGens (k + 1)` is the basis selected from the next spanning list of `wongGens k`. -/
theorem wongGens_succ_eq_wongNextSpan (k : ℕ) :
    wongGens F A₀ A (k + 1) = F.basisList (wongNextSpan F A₀ A (wongGens F A₀ A k)) := rfl

omit [DecidableEq K] in
/-- The spanning list `wongSpanList k` of Track A is the next spanning list of `wongGens k`. -/
theorem wongSpanList_eq_wongNextSpan {A₀ : Matrix m n ℚ} {A : ι → Matrix m n ℚ} (F : MaxMinorFinder ℚ) (k : ℕ) :
    wongSpanList F A₀ A k = wongNextSpan F A₀ A (wongGens F A₀ A k) := rfl

/-- **The exit search of [IQS17] Algorithm 2, lines 1–6, as a loop with the current basis `L` of `W_k`**: test
`span L ⊄ im A₀`; if it holds, the exit index is `k`; otherwise continue with the basis of the next spanning list. The
fuel `f` is the number of members left after `k`. -/
def wongExitLoop : ℕ → ℕ → List (m → K) → Option ℕ
  | 0, k, L => if !F.spanInRange A₀ L then some k else none
  | f + 1, k, L => if !F.spanInRange A₀ L then some k else wongExitLoop f (k + 1) (F.basisList (wongNextSpan F A₀ A L))

/-- **The exit search is the loop with the current basis**: `searchNat` of the exit test from `k` with fuel `f` is
`wongExitLoop f k` started at `wongGens k`. -/
theorem searchNat_wongExitTest_eq_wongExitLoop :
    ∀ f k : ℕ, searchNat (wongExitTest F A₀ A) k f = wongExitLoop F A₀ A f k (wongGens F A₀ A k)
  | 0, k => rfl
  | f + 1, k => by
    rw [searchNat, wongExitLoop, wongExitTest, searchNat_wongExitTest_eq_wongExitLoop f (k + 1),
      wongGens_succ_eq_wongNextSpan]

/-- **The backward selection of [IQS17] Algorithm 2, line 9, reading the members of the Wong sequence from a table**
`T` (in the program, the bases computed by the exit search). -/
def backSelT (T : ℕ → List (m → K)) : ℕ → List ι → Option (List ι)
  | 0, cs => some cs
  | i + 1, cs =>
    match (FinEnum.toList ι).find? (fun y => !F.spanInRange A₀ (pathMapGens F A₀ A (y :: cs) (T i))) with
    | some y => backSelT T i (y :: cs)
    | none => none

/-- **The backward selection reads the table**: if `T i = wongGens i` for `i < ℓ`, `backwardSelect ℓ` is `backSelT T ℓ`. -/
theorem backwardSelect_eq_backSelT (T : ℕ → List (m → K)) :
    ∀ (ℓ : ℕ) (cs : List ι), (∀ i < ℓ, T i = wongGens F A₀ A i) →
      backwardSelect F A₀ A ℓ cs = backSelT F A₀ A T ℓ cs
  | 0, cs, _ => rfl
  | ℓ + 1, cs, hT => by
    rw [backwardSelect, backSelT, hT ℓ (Nat.lt_succ_self ℓ)]
    cases (FinEnum.toList ι).find?
        (fun y => !F.spanInRange A₀ (pathMapGens F A₀ A (y :: cs) (wongGens F A₀ A ℓ))) with
    | none => rfl
    | some y => exact backwardSelect_eq_backSelT T ℓ (y :: cs) fun i hi => hT i (Nat.lt_succ_of_lt hi)

omit [DecidableEq K] in
/-- **The search for `λ` over `S = {0, …, k − 1}`** is a search over the natural numbers `c < k`. -/
theorem findLambda_range_map {m' n' : Type} [Fintype m'] [Fintype n'] (rkf : Matrix m' n' K → ℕ)
    (A C : Matrix m' n' K) (r k : ℕ) :
    findLambda rkf A C r ((List.range k).map (Nat.cast : ℕ → K)) =
      ((List.range k).find? fun c : ℕ => decide (r < rkf (A + (c : K) • C))).map (Nat.cast : ℕ → K) := by
  rw [findLambda, List.find?_map]
  rfl

omit [DecidableEq K] in
/-- The scalars `natScalars N = {0, …, N + 1}` are `S = {0, …, k − 1}` for `k = N + 2`. -/
theorem natScalars_eq_range_map (N : ℕ) : (natScalars N : List K) = (List.range (N + 2)).map (Nat.cast : ℕ → K) :=
  rfl

omit [DecidableEq K] [DecidableEq m] [DecidableEq n] [FinEnum ι] in
/-- **[IQS17] Algorithm 2, lines 19–25, with every subterm evaluated once**: the path pencil `C'` and the rank `R` of
`A₀`. -/
theorem incrementFromPath_eq_let (cs : List ι) (d' : ℕ) (S : List K) :
    incrementFromPath F A₀ A cs d' S =
      (let C' := pathPencil A cs d'
       let R := F.rk A₀
       if d' * R < F.rk C' then .increment C'
       else match findLambda F.rk (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') K)) C' (d' * R) S with
         | some c => .increment (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') K) + c • C')
         | none => .failure) := rfl

/-- **The rank increment with every subterm evaluated once**, the exit search as the loop with the current basis
(`wongGens 0 = []`). -/
theorem incrementRank_eq_let (d' : ℕ) (S : List K) :
    incrementRank F A₀ A d' S =
      (let R := F.rk A₀
       match wongExitLoop F A₀ A (R + 1) 0 [] with
       | none => .certificate ((wongGens F A₀ A (R + 1)).map (F.pre A₀) ++ F.kerList A₀)
       | some ℓ => incrementFromExit F A₀ A ℓ d' S) := by
  rw [incrementRank, searchNat_wongExitTest_eq_wongExitLoop]
  rfl

/-- The certificate list of a result of the rank increment (`[]` for an increment or a failure). -/
def certGensOf {d' : ℕ} : IncrementResult K m n d' → List (n → K)
  | .certificate gens => gens
  | _ => []

/-- **The certificate list of the rank increment does not depend on `d'` and `S`**: the certificate branch is taken iff
the exit search fails, whatever `d'` and `S` are, and has the same list. -/
theorem certGensOf_incrementRank (d₁ d₂ : ℕ) (S₁ S₂ : List K) :
    certGensOf (incrementRank F A₀ A d₁ S₁) = certGensOf (incrementRank F A₀ A d₂ S₂) := by
  unfold incrementRank
  cases h : searchNat (wongExitTest F A₀ A) 0 (F.rk A₀ + 1) with
  | none => rfl
  | some ℓ =>
    simp only
    have h₁ : certGensOf (incrementFromExit F A₀ A ℓ d₁ S₁) = [] := by
      cases e : incrementFromExit F A₀ A ℓ d₁ S₁ with
      | certificate gens => exact absurd e (incrementFromExit_ne_certificate F A₀ A ℓ d₁ S₁ gens)
      | increment B => rfl
      | failure => rfl
    have h₂ : certGensOf (incrementFromExit F A₀ A ℓ d₂ S₂) = [] := by
      cases e : incrementFromExit F A₀ A ℓ d₂ S₂ with
      | certificate gens => exact absurd e (incrementFromExit_ne_certificate F A₀ A ℓ d₂ S₂ gens)
      | increment B => rfl
      | failure => rfl
    rw [h₁, h₂]

end Increment

/-! ### The final step of the oracle -/

section Final

variable {p m n : ℕ}

/-- `iqsCertGens` is the certificate list of the rank increment with `d' = 1`, `S = []`. -/
theorem iqsCertGens_eq_certGensOf (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    Algorithm.iqsCertGens F A X =
      certGensOf (incrementRank F (blowupMatrix (castQ A) X) (blowup (castQ A) d) 1 []) := by
  unfold Algorithm.iqsCertGens
  cases incrementRank F (blowupMatrix (castQ A) X) (blowup (castQ A) d) 1 [] <;> rfl

/-- **The final step may run the rank increment with any `d'` and `S`**: `iqsCertGens` is the certificate list of
`incrementRank F A₀ (blowup (castQ A) d) d' S` for every `d'` and `S`. -/
theorem iqsCertGens_eq_certGensOf_any (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (d' : ℕ) (S : List ℚ) :
    Algorithm.iqsCertGens F A X =
      certGensOf (incrementRank F (blowupMatrix (castQ A) X) (blowup (castQ A) d) d' S) := by
  rw [iqsCertGens_eq_certGensOf]
  exact certGensOf_incrementRank F _ _ 1 d' [] S

end Final

/-! ### The rounds of the main loop -/

section Rounds

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (F : MaxMinorFinder K) (RU : RoundUpOpt K) {p n : ℕ}

omit [CharZero K] in
/-- **One round of the main loop with every subterm evaluated once**: `A₀ = Σᵢ Bᵢ ⊗ Xᵢ`, its rank `R`, and the result of
steps 3–5 (`roundFinish`). -/
theorem mainRound_eq_let (B : Fin p → Matrix (Fin n) (Fin n) K) (d : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) K) :
    mainRound F RU B d X =
      (let A₀ := blowupMatrix B X
       let R := F.rk A₀
       match incrementRank F A₀ (blowup B d) (R / d + 1) (natScalars ((R / d + 1) * R)) with
       | .certificate _ => .done
       | .failure => .fail
       | .increment A'' =>
         let st := roundFinish F RU B (R / d) (roundCoeffs F B d (R / d) A'')
         .next st.1 st.2) := by
  unfold mainRound
  dsimp only
  split <;> (rename_i h; rw [h])

omit [DecidableEq K] [CharZero K] in
/-- **Steps 3–5 of a round with every subterm evaluated once**: the output `RX` of the regularity lemma and the output
`st` of the blow-up reduction. -/
theorem roundFinish_eq_let (B : Fin p → Matrix (Fin n) (Fin n) K) {D : ℕ} (r : ℕ)
    (X₁ : Fin p → Matrix (Fin D) (Fin D) K) :
    roundFinish F RU B r X₁ =
      (let RX := RU.run B D (r + 1) X₁
       match RX.2 with
       | some IJ =>
         let st := reduceBlowup RU (fun i => (B i).submatrix IJ.1 IJ.2) D D RX.1
         ⟨st.1, reduceCoeffs F B ((r + 1) * st.1) st.2⟩
       | none => ⟨D, X₁⟩) := rfl

omit [CharZero K] in
/-- The coefficients of the increment are the preimage of the vector of the reindexed increment under the matrix of the
blow-up family (one call of `pre`). -/
theorem roundCoeffs_apply (B : Fin p → Matrix (Fin n) (Fin n) K) (d r : ℕ)
    (A'' : Matrix ((Fin n × Fin d) × Fin (r + 1)) ((Fin n × Fin d) × Fin (r + 1)) K) (i : Fin p)
    (j k : Fin (d * (r + 1))) :
    roundCoeffs F B d r A'' i j k =
      F.pre (blowupCoeffMatrix B (d * (r + 1)))
        (fun ab => Matrix.reindex (blowupAssoc (Fin n) d (r + 1)) (blowupAssoc (Fin n) d (r + 1)) A'' ab.1 ab.2)
        (i, j, k) := rfl

end Rounds

/-! ### Flattened matrices -/

section Flat

variable {K : Type*} [Zero K]

/-- The entry `(i, j)` of the row-major flattening of `M` through the enumerations (`0` outside the matrix). -/
def flatEntry {α β : Type*} [FinEnum α] [FinEnum β] (M : Matrix α β K) (i j : ℕ) : K :=
  if h : i < FinEnum.card α ∧ j < FinEnum.card β then M (FinEnum.equiv.symm ⟨i, h.1⟩) (FinEnum.equiv.symm ⟨j, h.2⟩)
  else 0

/-- The flattening at enumeration indices. -/
theorem flatEntry_equiv {α β : Type*} [FinEnum α] [FinEnum β] (M : Matrix α β K) (a : α) (b : β) :
    flatEntry M (FinEnum.equiv a) (FinEnum.equiv b) = M a b := by
  rw [flatEntry, dite_eq_left ⟨(FinEnum.equiv a).isLt, (FinEnum.equiv b).isLt⟩]
  simp only [Fin.eta, Equiv.symm_apply_apply]

/-- **The vector of a matrix is its row-major flattening**: entry `t` of `(a, b) ↦ M a b` is entry
`(t / card β, t mod card β)` of the flattening. -/
theorem vec_equiv_symm {α β : Type*} [FinEnum α] [FinEnum β] (M : Matrix α β K) (t : Fin (FinEnum.card (α × β))) :
    (fun ab : α × β => M ab.1 ab.2) (FinEnum.equiv.symm t) =
      flatEntry M (t / FinEnum.card β) (t % FinEnum.card β) := by
  have h1 := finEnum_equiv_symm_prod_fst_val (α := α) (β := β) t
  have h2 := finEnum_equiv_symm_prod_snd_val (α := α) (β := β) t
  rw [← h1, ← h2, flatEntry_equiv]

/-- **The reindexing `(ℬ^{d})^{d'} ≅ ℬ^{d d'}` does not move the entries of the flattening** (`blowupAssoc` is the
identity on flattened indices). -/
theorem flatEntry_reindex_blowupAssoc {n n' d d' : ℕ}
    (M : Matrix ((Fin n × Fin d) × Fin d') ((Fin n' × Fin d) × Fin d') K) (i j : ℕ) :
    flatEntry (Matrix.reindex (blowupAssoc (Fin n) d d') (blowupAssoc (Fin n') d d') M) i j = flatEntry M i j := by
  have hc1 : FinEnum.card (Fin n × Fin (d * d')) = FinEnum.card ((Fin n × Fin d) × Fin d') := by
    rw [finEnum_card_fin_prod, finEnum_card_prod, finEnum_card_fin_prod, finEnum_card_fin]
    ring
  have hc2 : FinEnum.card (Fin n' × Fin (d * d')) = FinEnum.card ((Fin n' × Fin d) × Fin d') := by
    rw [finEnum_card_fin_prod, finEnum_card_prod, finEnum_card_fin_prod, finEnum_card_fin]
    ring
  unfold flatEntry
  by_cases h : i < FinEnum.card ((Fin n × Fin d) × Fin d') ∧ j < FinEnum.card ((Fin n' × Fin d) × Fin d')
  · rw [dite_eq_left (by rw [hc1, hc2]; exact h), dite_eq_left h, Matrix.reindex_apply, Matrix.submatrix_apply]
    have e1 : (blowupAssoc (Fin n) d d').symm (FinEnum.equiv.symm ⟨i, by rw [hc1]; exact h.1⟩) =
        FinEnum.equiv.symm ⟨i, h.1⟩ := by
      rw [Equiv.symm_apply_eq]
      apply FinEnum.equiv.injective
      apply Fin.ext
      simp only [Equiv.apply_symm_apply, finEnum_equiv_blowupAssoc_val]
    have e2 : (blowupAssoc (Fin n') d d').symm (FinEnum.equiv.symm ⟨j, by rw [hc2]; exact h.2⟩) =
        FinEnum.equiv.symm ⟨j, h.2⟩ := by
      rw [Equiv.symm_apply_eq]
      apply FinEnum.equiv.injective
      apply Fin.ext
      simp only [Equiv.apply_symm_apply, finEnum_equiv_blowupAssoc_val]
    rw [e1, e2]
  · rw [dite_eq_right (by rw [hc1, hc2]; exact h), dite_eq_right h]

end Flat

end ShortestVectorLIP.WordRAM.IqsW
