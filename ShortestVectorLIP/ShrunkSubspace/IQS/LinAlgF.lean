import ShortestVectorLIP.ShrunkSubspace.WongBounds
import ShortestVectorLIP.ShrunkSubspace.IQS.Minors

/-!
# Computable linear algebra through a nonsingular maximal minor

The algorithms of [IQS17] and [IQS18] use "standard tasks in linear algebra" ([IQS17] p. 17): ranks, membership in an
image, preimages, kernels and bases of spans. At Level F all of these are derived here from one primitive, a
**nonsingular minor of maximal size** `M[I, J]` (`IsMaxMinor`), through the integer-style pseudo-inverse of
`WongBounds` ([IKQS15] p. 9): with `δ = det M[I, J]` and `M♯ = minorPinv M I J`,

* `rank M = |I|` (`MaxMinorFinder.rk_eq`);
* `w ∈ im M ↔ M (M♯ w) = δ w` (`MaxMinorFinder.inRange_iff`);
* `M (δ⁻¹ M♯ w) = w` for `w ∈ im M` (`MaxMinorFinder.mulVec_pre`);
* `ker M` is spanned by the columns of `δ 1 − M♯ M` (`MaxMinorFinder.span_kerList`);
* the columns `J` of a matrix whose columns are a list `L` form a basis of `span L` (`MaxMinorFinder.span_basisList`).

The primitive is abstract (`MaxMinorFinder`): the algorithms of `RankIncrement` are correct for every procedure that
finds a nonsingular maximal minor, so a Level-W implementation by Gaussian elimination can be substituted later.
`MaxMinorFinder.exhaustive` is a computable instance over any field with decidable equality, by exhaustive search of
minors of decreasing size (exponential time; it only shows that the specification is met by a computable function).
Index types carry a `FinEnum` instance (an explicit enumeration), which every computable choice of a minor needs.

`searchNat` is the bounded search for the first natural number satisfying a test, used for the Wong sequence.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module

/-- A square minor of a matrix: its size and its rows and columns. -/
structure MinorData (m n : Type*) where
  /-- The size of the minor. -/
  size : ℕ
  /-- The rows of the minor. -/
  rows : Fin size → m
  /-- The columns of the minor. -/
  cols : Fin size → n

/-- `D` is a nonsingular minor of maximal size of `M`: `det M[I, J] ≠ 0` and `|I| = rank M`. -/
def IsMaxMinor {K : Type*} [Field K] {m n : Type*} [Fintype n] (M : Matrix m n K) (D : MinorData m n) : Prop :=
  (M.submatrix D.rows D.cols).det ≠ 0 ∧ D.size = M.rank

/-- A procedure that finds a nonsingular minor of maximal size of every matrix over `K` whose index types are
enumerated (`FinEnum`). -/
structure MaxMinorFinder (K : Type) [Field K] where
  /-- The procedure. -/
  find : {m n : Type} → [Fintype m] → [Fintype n] → [FinEnum m] → [FinEnum n] → Matrix m n K → MinorData m n
  /-- Its specification. -/
  spec : ∀ {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] (M : Matrix m n K), IsMaxMinor M (find M)

/-! ### The exhaustive finder -/

section Exhaustive

/-- All functions `Fin r → α`, listed through the enumeration of `α`. -/
def allFuns (α : Type*) [FinEnum α] : (r : ℕ) → List (Fin r → α)
  | 0 => [Fin.elim0]
  | r + 1 => (FinEnum.toList α).flatMap fun a => (allFuns α r).map (Fin.cons a)

/-- Every function `Fin r → α` is listed by `allFuns`. -/
theorem mem_allFuns {α : Type*} [FinEnum α] : ∀ {r : ℕ} (f : Fin r → α), f ∈ allFuns α r
  | 0, f => List.mem_singleton.mpr (Subsingleton.elim _ _)
  | r + 1, f => by
    simp only [allFuns, List.mem_flatMap, List.mem_map]
    exact ⟨f 0, FinEnum.mem_toList _, Fin.tail f, mem_allFuns _, Fin.cons_self_tail f⟩

variable {K : Type} [Field K] [DecidableEq K] {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n]

/-- The first nonsingular `r × r` minor of `M` in the enumeration, if any. -/
def findMinorOfSize (M : Matrix m n K) (r : ℕ) : Option (MinorData m n) :=
  (((allFuns m r).flatMap fun f => (allFuns n r).map fun g => (f, g)).find?
    fun p => decide ((M.submatrix p.1 p.2).det ≠ 0)).map fun p => ⟨r, p.1, p.2⟩

/-- Search for a nonsingular minor, of size at most `s`, by decreasing size. -/
def maxMinorSearch (M : Matrix m n K) : ℕ → MinorData m n
  | 0 => ⟨0, Fin.elim0, Fin.elim0⟩
  | r + 1 => (findMinorOfSize M (r + 1)).getD (maxMinorSearch M r)

omit [Fintype m] [Fintype n] in
/-- A minor returned by `findMinorOfSize` is nonsingular and has the requested size. -/
theorem findMinorOfSize_eq_some {M : Matrix m n K} {r : ℕ} {D : MinorData m n} (h : findMinorOfSize M r = some D) :
    D.size = r ∧ (M.submatrix D.rows D.cols).det ≠ 0 := by
  simp only [findMinorOfSize, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have := List.find?_some hp
  simp only [decide_eq_true_eq] at this
  exact ⟨rfl, this⟩

omit [Fintype m] [Fintype n] in
/-- If `findMinorOfSize` fails, every `r × r` minor is singular. -/
theorem findMinorOfSize_eq_none {M : Matrix m n K} {r : ℕ} (h : findMinorOfSize M r = none) (f : Fin r → m)
    (g : Fin r → n) : (M.submatrix f g).det = 0 := by
  simp only [findMinorOfSize, Option.map_eq_none_iff, List.find?_eq_none] at h
  have := h (f, g) (List.mem_flatMap.mpr ⟨f, mem_allFuns f, List.mem_map.mpr ⟨g, mem_allFuns g, rfl⟩⟩)
  simpa using this

/-- Correctness of the search: for `rank M ≤ s`, `maxMinorSearch M s` is a nonsingular maximal minor. -/
theorem maxMinorSearch_spec (M : Matrix m n K) : ∀ s, M.rank ≤ s → IsMaxMinor M (maxMinorSearch M s)
  | 0, h => ⟨by simp [maxMinorSearch, Matrix.det_isEmpty], by simp [maxMinorSearch]; omega⟩
  | s + 1, h => by
    rw [maxMinorSearch]
    cases hf : findMinorOfSize M (s + 1) with
    | some D =>
      obtain ⟨hsize, hdet⟩ := findMinorOfSize_eq_some hf
      refine ⟨hdet, ?_⟩
      have h1 := card_le_rank_of_submatrix_det_ne_zero M D.rows D.cols hdet
      rw [Fintype.card_fin] at h1
      simp only [Option.getD_some]
      omega
    | none =>
      simp only [Option.getD_none]
      refine maxMinorSearch_spec M s ?_
      by_contra hlt
      obtain ⟨f, g, hfg⟩ := exists_submatrix_det_ne_zero_of_le_rank M (r := s + 1) (by omega)
      exact hfg (findMinorOfSize_eq_none hf f g)

variable (K) in
/-- **A computable maximal-minor finder** over any field with decidable equality: exhaustive search of minors of
decreasing size, starting from `min (card m) (card n)`. -/
def MaxMinorFinder.exhaustive : MaxMinorFinder K where
  find M := maxMinorSearch M (min (Fintype.card _) (Fintype.card _))
  spec M := maxMinorSearch_spec M _ (le_min (Matrix.rank_le_card_height M) (Matrix.rank_le_card_width M))

end Exhaustive

/-! ### Derived operations -/

namespace MaxMinorFinder

variable {K : Type} [Field K] (F : MaxMinorFinder K) {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n]

/-- The rank, read off a maximal minor. -/
def rk (M : Matrix m n K) : ℕ := (F.find M).size

theorem rk_eq (M : Matrix m n K) : F.rk M = M.rank := (F.spec M).2

/-- The determinant `δ` of the maximal minor. -/
def delta (M : Matrix m n K) : K := (M.submatrix (F.find M).rows (F.find M).cols).det

theorem delta_ne_zero (M : Matrix m n K) : F.delta M ≠ 0 := (F.spec M).1

variable [DecidableEq m] [DecidableEq n]

/-- The pseudo-inverse `M♯ = minorPinv M I J` of the maximal minor ([IKQS15] p. 9). -/
def pinv (M : Matrix m n K) : Matrix n m K := minorPinv M (F.find M).rows (F.find M).cols

/-- A preimage `δ⁻¹ M♯ w` of `w`; it is a preimage whenever `w ∈ im M` (`mulVec_pre`). -/
def pre (M : Matrix m n K) (w : m → K) : n → K := (F.delta M)⁻¹ • (F.pinv M *ᵥ w)

theorem mulVec_pinv_mulVec {M : Matrix m n K} {w : m → K} (hw : w ∈ LinearMap.range M.mulVecLin) :
    M *ᵥ (F.pinv M *ᵥ w) = F.delta M • w :=
  mulVec_minorPinv_mulVec_of_mem_range M _ _ (F.spec M).2.symm (F.spec M).1 hw

/-- `pre M w` is a preimage of every `w ∈ im M`. -/
theorem mulVec_pre {M : Matrix m n K} {w : m → K} (hw : w ∈ LinearMap.range M.mulVecLin) :
    M *ᵥ F.pre M w = w := by
  rw [pre, Matrix.mulVec_smul, F.mulVec_pinv_mulVec hw, smul_smul, inv_mul_cancel₀ (F.delta_ne_zero M), one_smul]

/-- The membership test `w ∈ im M`, as `M (M♯ w) = δ w`. -/
def inRange [DecidableEq K] (M : Matrix m n K) (w : m → K) : Bool :=
  decide (M *ᵥ (F.pinv M *ᵥ w) = F.delta M • w)

theorem inRange_iff [DecidableEq K] (M : Matrix m n K) (w : m → K) :
    F.inRange M w = true ↔ w ∈ LinearMap.range M.mulVecLin := by
  rw [inRange, decide_eq_true_iff]
  refine ⟨fun h => ⟨(F.delta M)⁻¹ • (F.pinv M *ᵥ w), ?_⟩, F.mulVec_pinv_mulVec⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, h, smul_smul, inv_mul_cancel₀ (F.delta_ne_zero M), one_smul]

/-- The test `span L ⊆ im M`. -/
def spanInRange [DecidableEq K] (M : Matrix m n K) (L : List (m → K)) : Bool := L.all (F.inRange M)

theorem spanInRange_iff [DecidableEq K] (M : Matrix m n K) (L : List (m → K)) :
    F.spanInRange M L = true ↔ Submodule.span K {v | v ∈ L} ≤ LinearMap.range M.mulVecLin := by
  rw [spanInRange, List.all_eq_true, Submodule.span_le]
  exact ⟨fun h v hv => (F.inRange_iff M v).1 (h v hv), fun h v hv => (F.inRange_iff M v).2 (h hv)⟩

/-- Spanning vectors of `ker M`: the columns of `δ 1 − M♯ M` ([IKQS15] p. 9; `minorKernel`). -/
def kerList (M : Matrix m n K) : List (n → K) :=
  (FinEnum.toList n).map fun j => (minorKernel M (F.find M).rows (F.find M).cols).col j

theorem span_kerList (M : Matrix m n K) :
    Submodule.span K {v | v ∈ F.kerList M} = LinearMap.ker M.mulVecLin := by
  rw [ker_mulVecLin_eq_span_minorKernel M _ _ (F.spec M).2.symm (F.spec M).1]
  congr 1
  ext v
  simp only [kerList, List.mem_map, Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, FinEnum.mem_toList j, h⟩⟩

omit [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] [DecidableEq m] [DecidableEq n] in
/-- The matrix whose columns are the vectors of a list. -/
def colMatrix (L : List (m → K)) : Matrix m (Fin L.length) K := Matrix.of fun i k => L.get k i

/-- A basis of `span L`: the columns `J` of a maximal minor of the matrix with columns `L`. -/
def basisList (L : List (m → K)) : List (m → K) :=
  List.ofFn fun t => L.get ((F.find (colMatrix L)).cols t)

omit [Fintype n] [FinEnum n] [DecidableEq m] [DecidableEq n] in
theorem span_basisList (L : List (m → K)) :
    Submodule.span K {v | v ∈ F.basisList L} = Submodule.span K {v | v ∈ L} := by
  have h1 : {v | v ∈ F.basisList L} = Set.range ((colMatrix L).submatrix id (F.find (colMatrix L)).cols).col := by
    ext v
    simp only [basisList, List.mem_ofFn, Set.mem_ofPred_eq, Set.mem_range]
    rfl
  have h2 : {v | v ∈ L} = Set.range (colMatrix L).col := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range, List.mem_iff_get]
    rfl
  rw [h1, h2, ← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin]
  exact range_submatrix_cols_eq _ _ _ (F.spec (colMatrix L)).1 (F.spec (colMatrix L)).2

omit [Fintype n] [FinEnum n] [DecidableEq m] [DecidableEq n] in
/-- A basis list has at most `card m` vectors. -/
theorem length_basisList_le (L : List (m → K)) : (F.basisList L).length ≤ Fintype.card m := by
  rw [basisList, List.length_ofFn, (F.spec (colMatrix L)).2]
  exact Matrix.rank_le_card_height _

end MaxMinorFinder

/-! ### Bounded search -/

/-- The first `j ∈ [k, k + f]` with `p j`, if any. -/
def searchNat (p : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | k, 0 => if p k then some k else none
  | k, f + 1 => if p k then some k else searchNat p (k + 1) f

/-- `searchNat` returns the first index in range satisfying the test. -/
theorem searchNat_eq_some {p : ℕ → Bool} : ∀ {k f j : ℕ}, searchNat p k f = some j →
    k ≤ j ∧ j ≤ k + f ∧ p j = true ∧ ∀ i, k ≤ i → i < j → p i = false
  | k, 0, j, h => by
    simp only [searchNat] at h
    split_ifs at h with hk
    cases h
    exact ⟨le_rfl, by omega, hk, fun i h1 h2 => by omega⟩
  | k, f + 1, j, h => by
    simp only [searchNat] at h
    split_ifs at h with hk
    · cases h
      exact ⟨le_rfl, by omega, hk, fun i h1 h2 => by omega⟩
    · obtain ⟨h1, h2, h3, h4⟩ := searchNat_eq_some h
      refine ⟨by omega, by omega, h3, fun i hi hij => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hi'
      · simpa using hk
      · exact h4 i hi' hij

/-- If `searchNat` fails, no index in range satisfies the test. -/
theorem searchNat_eq_none {p : ℕ → Bool} : ∀ {k f : ℕ}, searchNat p k f = none → ∀ i, k ≤ i → i ≤ k + f → p i = false
  | k, 0, h, i, h1, h2 => by
    simp only [searchNat] at h
    split_ifs at h with hk
    have : i = k := by omega
    subst this
    simpa using hk
  | k, f + 1, h, i, h1, h2 => by
    simp only [searchNat] at h
    split_ifs at h with hk
    rcases Nat.eq_or_lt_of_le h1 with rfl | hi'
    · simpa using hk
    · exact searchNat_eq_none h i hi' (by omega)

end ShortestVectorLIP.ShrunkSubspace
