import SingleExponentialLIP.Algorithm.Oracles
import Mathlib

/-!
# Level F: isotypic summands (Lemma 15)

Lemma 15 of the paper (*isotypic summands*): for a subgroup `U ≤ G` supplied by generators, the
rational isotypic summands of the `U`-module `E = ℚ^w`, and any prescribed sum of them, are
computed as kernels `ker fᵢ(z_u)`, where `z_u` generates the center of `A_U = ℚ[U]` and the `fᵢ`
are the irreducible factors over `ℚ` of its minimal polynomial ([LLL82], the oracle
`FactorOracle` of `Algorithm/Oracles.lean`). Every step is computable Level-F code over exact
rational linear algebra (cslib-frontier's verified `ratRank`, `ratKernelBasis`, `ratSolve`),
proved correct for every oracle meeting its specification. Matrices are
`Mat w = Matrix (Fin w) (Fin w) ℚ`, acting on `Vec w = Fin w → ℚ` by `mulVec`; everything is in
the namespace `SingleExponentialLIP.Algorithm.Isotypic`.

* **Algebra basis** (`algBasis`): word matrices, starting from `1` and appending the products
  `b * g` with generators that are independent of the list so far (exact rank test
  `notInSpanMat`), until stable, with fuel `w² + 1`. Its span is the generated algebra
  `genAlg gens = Algebra.adjoin ℚ {g | g ∈ gens}` (`span_algBasis`) and it is linearly independent
  (`linearIndependent_algBasis`). If the generators lie in a finite group of invertible matrices,
  `genAlg gens` is the image of the group algebra of the group they generate
  (`range_groupAlgRep`).
* **Center** (`centerBasis`): the solutions of the linear commutator equations `[x, g] = 0` for the
  generators `g`, inside the span of `algBasis` (kernel by `ratKernelBasis`). It is a basis of
  `centerSub gens`, the elements of `ℚ[gens]` commuting with all of it (`span_centerBasis`,
  `linearIndependent_centerBasis`, `mem_centerSub_iff`); `centerSub_eq_map_center` identifies it
  with Mathlib's `Subalgebra.center`.
* **Minimal polynomials** (`minpolyCoeffs`): from the first linear dependence among
  `1, z, z², …` (`ratSolve`); `toPolyQ_minpolyCoeffs`: they are the coefficients of `minpoly ℚ z`.
* **Generator of the center** (`centerGen`): the search over `u ≤ (e − 1)·C(e, 2)` (`sepBound`)
  for `z_u = Σⱼ uʲ bⱼ` with `deg minpoly(z_u) = e = dim Z`. If the center is reduced (for
  instance when `ℚ[gens]` is semisimple, by Maschke's theorem for a finite group), the search
  succeeds (`centerGenIdx_spec`) and `z_u` generates the center (`adjoin_centerGen`). The
  counting argument is `exists_sep_natDegree_eq`: a reduced finite-dimensional commutative
  `ℚ`-algebra of dimension `e` has `e` distinct `ℚ`-algebra maps to `ℂ`
  (`exists_injective_algHom_complex`, through the Artinian decomposition into fields), and each
  pair of them excludes at most `e − 1` values of `u`.
* **Summands** (`isotypicBases`, `isotypicSumBasis`): clear the denominators of the minimal
  polynomial (cslib-frontier's `clearRow`), factor it with the oracle, and compute the kernels
  `ker fᵢ(z_u)` (`ratKernelBasis`). The summands `isotypicSummand` are independent
  (`iSupIndep_isotypicSummand`), nonzero, invariant under `ℚ[gens]`
  (`mulVec_mem_isotypicSummand`), and the sum indexed by `I` is the kernel of `Π_{i∈I} fᵢ(z_u)`
  (`span_isotypicSumBasis`). If the center is reduced, they form a direct-sum decomposition of
  `ℚ^w` (`isInternal_isotypicSummand`; the squarefreeness step is
  `aeval_prod_factorQ_eq_zero`).
* **Intrinsic characterization.** If the center is reduced, the summands are exactly the images
  `e ℚ^w` of the primitive idempotents `e` of the center (`range_isotypicSummand`), so every
  invertible `g` with `g ℚ[gens] g⁻¹ = ℚ[gens]` permutes them (`image_map_isotypicSummand`,
  `exists_perm_isotypicSummand`). If `ℚ[gens]` is semisimple, its image in the endomorphisms of
  each summand is a simple ring (`isSimpleRing_isotypicSummand`).
* **Finite groups**: `isSemisimpleRing_genAlg` (Maschke), `isReduced_center_genAlg`, and the
  packaged statements `centerGen_spec_of_finite`, `isotypicSummand_spec_of_finite` and
  `isSimpleRing_isotypicSummand_of_finite`.

The height bounds of Lemma 15 (defining equations of height `w^{O(1)}(B* + 1)`) and its running
time are not treated in this module.
-/

namespace SingleExponentialLIP.Algorithm.Isotypic

open Polynomial Matrix Submodule Module Cslib.LinearAlgebra

/-! ### Tables, ranks and kernels -/

section Tables

/-- The rational table with entries `f i j`. -/
private abbrev tableOfFn (r c : ℕ) (f : Fin r → Fin c → ℚ) : RatTable :=
  ⟨r, c, List.ofFn fun i => List.ofFn (f i)⟩

private theorem tableOfFn_toMatrix (r c : ℕ) (f : Fin r → Fin c → ℚ) :
    (tableOfFn r c f).toMatrix = Matrix.of f := by
  ext i j
  simp only [RatTable.toMatrix_apply, RatTable.entry, Matrix.of_apply]
  rw [List.getD_ofFn _ i, List.getD_ofFn _ j]

/-- The vectors of the kernel basis computed by `ratKernelBasis`. -/
private def kernelVecs (M : RatTable) : List (Fin M.numCols → ℚ) :=
  (ratKernelBasis M).map fun l j => l.getD j.val 0

private theorem kernelVecs_get (M : RatTable) (i : Fin (kernelVecs M).length) :
    (kernelVecs M).get i = fun j : Fin M.numCols =>
      ((rationalElim M).kernelBasis[i.val]'(by simpa [kernelVecs, ratKernelBasis] using i.2)).getD
        j.val 0 := by
  rw [List.get_eq_getElem]
  simp only [kernelVecs, List.getElem_map]
  rfl

/-- The kernel vectors are linearly independent. -/
private theorem linearIndependent_kernelVecs (M : RatTable) :
    LinearIndependent ℚ (kernelVecs M).get := by
  have h := (rationalElim_spec M).2.2.2.2.2.2.2.2.2.2.2.1
  have hlen : (kernelVecs M).length = (rationalElim M).kernelBasis.length := by
    simp [kernelVecs, ratKernelBasis]
  have heq : (kernelVecs M).get = (fun idx : Fin (rationalElim M).kernelBasis.length =>
      fun j : Fin M.numCols => (rationalElim M).kernelBasis[idx.val].getD j.val 0) ∘
        Fin.cast hlen := by
    funext i
    rw [kernelVecs_get]
    rfl
  rw [heq]
  exact h.comp _ (Fin.cast_injective hlen)

/-- The kernel vectors span the kernel. -/
private theorem span_kernelVecs (M : RatTable) :
    span ℚ {x | x ∈ kernelVecs M} = LinearMap.ker M.toMatrix.mulVecLin := by
  have h := (rationalElim_spec M).2.2.2.2.2.2.2.2.2.2.2.2
  rw [← h, ← Set.range_list_get]
  congr 1
  ext v
  simp only [Set.mem_range]
  have hlen : (kernelVecs M).length = (rationalElim M).kernelBasis.length := by
    simp [kernelVecs, ratKernelBasis]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.cast hlen i, by rw [kernelVecs_get]; rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.cast hlen.symm i, by rw [kernelVecs_get]; rfl⟩

/-- The kernel of the matrix `of f`, from cslib-frontier's `ratKernelBasis`. -/
def kerOfFn (r c : ℕ) (f : Fin r → Fin c → ℚ) : List (Fin c → ℚ) :=
  kernelVecs (tableOfFn r c f)

/-- The computed kernel vectors span the kernel. -/
theorem span_kerOfFn (r c : ℕ) (f : Fin r → Fin c → ℚ) :
    span ℚ {x | x ∈ kerOfFn r c f} = LinearMap.ker (Matrix.of f).mulVecLin := by
  have h := span_kernelVecs (tableOfFn r c f)
  rw [tableOfFn_toMatrix] at h
  exact h

/-- The computed kernel vectors are linearly independent. -/
theorem linearIndependent_kerOfFn (r c : ℕ) (f : Fin r → Fin c → ℚ) :
    LinearIndependent ℚ (kerOfFn r c f).get :=
  linearIndependent_kernelVecs _

/-- A solution of `(of f) x = b` from cslib-frontier's `ratSolve`, if one exists. -/
def solveOfFn (r c : ℕ) (f : Fin r → Fin c → ℚ) (b : Fin r → ℚ) : Option (List ℚ) :=
  (ratSolve ⟨tableOfFn r c f, List.ofFn b⟩).solution

/-- A returned solution has the right length and solves the system. -/
theorem solveOfFn_some {r c : ℕ} {f : Fin r → Fin c → ℚ} {b : Fin r → ℚ} {x : List ℚ}
    (hx : solveOfFn r c f b = some x) :
    x.length = c ∧ Matrix.of f *ᵥ (fun j => x.getD j.val 0) = b := by
  obtain ⟨h1, -⟩ := ratSolve_spec ⟨tableOfFn r c f, List.ofFn b⟩
  obtain ⟨hlen, hsol⟩ := h1 x hx
  refine ⟨hlen, ?_⟩
  have hb : (fun i : Fin r => (List.ofFn b).getD i.val 0) = b :=
    funext fun i => List.getD_ofFn _ i 0
  rw [← hb, ← tableOfFn_toMatrix]
  exact hsol

/-- The solver fails exactly on inconsistent systems. -/
theorem solveOfFn_eq_none_iff {r c : ℕ} (f : Fin r → Fin c → ℚ) (b : Fin r → ℚ) :
    solveOfFn r c f b = none ↔ ¬ ∃ x, Matrix.of f *ᵥ x = b := by
  obtain ⟨-, h2⟩ := ratSolve_spec ⟨tableOfFn r c f, List.ofFn b⟩
  have hb : (fun i : Fin r => (List.ofFn b).getD i.val 0) = b :=
    funext fun i => List.getD_ofFn _ i 0
  rw [solveOfFn, h2]
  change (¬∃ x, (tableOfFn r c f).toMatrix *ᵥ x = fun i : Fin r => (List.ofFn b).getD i.val 0) ↔ _
  rw [hb, tableOfFn_toMatrix]

/-- The solver succeeds exactly on consistent systems. -/
theorem isSome_solveOfFn_iff {r c : ℕ} (f : Fin r → Fin c → ℚ) (b : Fin r → ℚ) :
    (solveOfFn r c f b).isSome ↔ ∃ x, Matrix.of f *ᵥ x = b := by
  rw [Option.isSome_iff_ne_none, Ne, solveOfFn_eq_none_iff, not_not]

/-- The table whose rows are the vectors of a list. -/
private abbrev rowTable {m : ℕ} (L : List (Fin m → ℚ)) : RatTable :=
  tableOfFn L.length m fun i => L.get i

/-- The rank of a list of vectors is the dimension of its span. -/
private theorem ratRank_rowTable {m : ℕ} (L : List (Fin m → ℚ)) :
    ratRank (rowTable L) = finrank ℚ (span ℚ {x | x ∈ L}) := by
  rw [ratRank_eq, Matrix.rank_eq_finrank_span_row, tableOfFn_toMatrix, ← Set.range_list_get]
  rfl

/-- Whether `c` lies outside the span of `B`, decided by an exact rank comparison. -/
def notInSpan {m : ℕ} (B : List (Fin m → ℚ)) (c : Fin m → ℚ) : Bool :=
  decide (ratRank (rowTable B) < ratRank (rowTable (B ++ [c])))

private theorem span_append_singleton {V : Type*} [AddCommGroup V] [Module ℚ V] (B : List V)
    (c : V) :
    span ℚ {x | x ∈ B ++ [c]} = span ℚ {x | x ∈ B} ⊔ span ℚ {c} := by
  rw [← span_union]
  congr 1
  ext x
  simp [or_comm]

/-- The rank test decides membership in the span. -/
theorem notInSpan_iff {m : ℕ} (B : List (Fin m → ℚ)) (c : Fin m → ℚ) :
    notInSpan B c = true ↔ c ∉ span ℚ {x | x ∈ B} := by
  rw [notInSpan, decide_eq_true_iff, ratRank_rowTable, ratRank_rowTable,
    span_append_singleton]
  constructor
  · intro h hc
    rw [sup_eq_left.2 ((span_singleton_le_iff_mem _ _).2 hc)] at h
    exact lt_irrefl _ h
  · intro hc
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne le_sup_left fun h => hc ?_
    rw [h]
    exact mem_sup_right (mem_span_singleton_self c)

end Tables

/-! ### Flattening matrices -/

section Flatten

variable {w : ℕ}

/-- Square rational matrices of size `w`. -/
abbrev Mat (w : ℕ) := Matrix (Fin w) (Fin w) ℚ

/-- Flattening a matrix to a vector of length `w * w`, as a linear equivalence. -/
def flatEquiv (w : ℕ) : Mat w ≃ₗ[ℚ] (Fin (w * w) → ℚ) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v i j := v (finProdFinEquiv (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by
    ext i j
    simp
  right_inv v := by
    funext k
    change v (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)) = v k
    rw [Prod.mk.eta, Equiv.apply_symm_apply]

/-- Whether a matrix lies outside the span of a list of matrices. -/
def notInSpanMat (B : List (Mat w)) (c : Mat w) : Bool :=
  notInSpan (B.map (flatEquiv w)) (flatEquiv w c)

private theorem span_map_flatEquiv (B : List (Mat w)) :
    span ℚ {x | x ∈ B.map (flatEquiv w)} = (span ℚ {x | x ∈ B}).map (flatEquiv w).toLinearMap := by
  rw [Submodule.map_span]
  congr 1
  ext x
  simp

/-- The rank test for matrices decides membership in the span. -/
theorem notInSpanMat_iff (B : List (Mat w)) (c : Mat w) :
    notInSpanMat B c = true ↔ c ∉ span ℚ {x | x ∈ B} := by
  rw [notInSpanMat, notInSpan_iff, span_map_flatEquiv]
  constructor
  · intro h hc
    exact h (Submodule.mem_map_of_mem hc)
  · intro h hc
    obtain ⟨y, hy, hyc⟩ := Submodule.mem_map.1 hc
    have : y = c := (flatEquiv w).injective hyc
    exact h (this ▸ hy)

private theorem finrank_span_le_mat (B : List (Mat w)) :
    finrank ℚ (span ℚ {x | x ∈ B}) ≤ w * w := by
  have := Submodule.finrank_le (span ℚ {x | x ∈ B})
  simpa [Module.finrank_matrix] using this

end Flatten

/-! ### A basis of the algebra generated by matrices -/

section AlgBasis

variable {w : ℕ}

/-- A list is *free* when its length is the dimension of its span (equivalently, its members
are linearly independent). -/
private def IsFreeList {V : Type*} [AddCommGroup V] [Module ℚ V] (B : List V) : Prop :=
  B.length = finrank ℚ (span ℚ {x | x ∈ B})

private theorem isFreeList_iff_linearIndependent {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B : List V) : IsFreeList B ↔ LinearIndependent ℚ B.get := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
    Set.range_list_get]
  rfl

/-- Append `c` to `B` when it lies outside the span of `B`. -/
def addIndep (B : List (Mat w)) (c : Mat w) : List (Mat w) :=
  if notInSpanMat B c then B ++ [c] else B

private theorem prefix_addIndep (B : List (Mat w)) (c : Mat w) : B <+: addIndep B c := by
  unfold addIndep
  split_ifs
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

private theorem span_mono_of_prefix {V : Type*} [AddCommGroup V] [Module ℚ V] {B B' : List V}
    (h : B <+: B') : span ℚ {x | x ∈ B} ≤ span ℚ {x | x ∈ B'} :=
  span_mono fun _ hx => h.subset hx

private theorem mem_span_addIndep (B : List (Mat w)) (c : Mat w) :
    c ∈ span ℚ {x | x ∈ addIndep B c} := by
  unfold addIndep
  split_ifs with h
  · exact subset_span (by simp)
  · simpa [notInSpanMat_iff] using h

private theorem isFreeList_addIndep {B : List (Mat w)} (hB : IsFreeList B) (c : Mat w) :
    IsFreeList (addIndep B c) := by
  unfold addIndep
  split_ifs with h
  · rw [notInSpanMat_iff] at h
    unfold IsFreeList at hB ⊢
    have hlt : finrank ℚ (span ℚ {x | x ∈ B}) < finrank ℚ (span ℚ {x | x ∈ B ++ [c]}) := by
      apply Submodule.finrank_lt_finrank_of_lt
      rw [span_append_singleton]
      refine lt_of_le_of_ne le_sup_left fun h' => h ?_
      rw [h']
      exact mem_sup_right (mem_span_singleton_self c)
    have hle : finrank ℚ (span ℚ {x | x ∈ B ++ [c]}) ≤ (B ++ [c]).length := by
      have := finrank_range_le_card (R := ℚ) (B ++ [c]).get
      rw [Fintype.card_fin, Set.finrank, Set.range_list_get] at this
      exact this
    rw [List.length_append, List.length_singleton] at hle ⊢
    omega
  · exact hB

private theorem mem_addIndep {B : List (Mat w)} {c x : Mat w} (hx : x ∈ addIndep B c) :
    x ∈ B ∨ x = c := by
  unfold addIndep at hx
  split_ifs at hx
  · simpa using hx
  · exact Or.inl hx

/-- Append, in order, each member of `cs` that lies outside the span of the list so far. -/
def addAllIndep (B : List (Mat w)) (cs : List (Mat w)) : List (Mat w) :=
  cs.foldl addIndep B

private theorem prefix_addAllIndep (B cs : List (Mat w)) : B <+: addAllIndep B cs := by
  induction cs generalizing B with
  | nil => exact List.prefix_refl _
  | cons c cs ih => exact (prefix_addIndep B c).trans (ih _)

private theorem mem_span_addAllIndep (B cs : List (Mat w)) :
    ∀ c ∈ cs, c ∈ span ℚ {x | x ∈ addAllIndep B cs} := by
  induction cs generalizing B with
  | nil => simp
  | cons c cs ih =>
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact span_mono_of_prefix (prefix_addAllIndep _ cs) (mem_span_addIndep B d)
    · exact ih _ d hd

private theorem isFreeList_addAllIndep {B : List (Mat w)} (hB : IsFreeList B) (cs : List (Mat w)) :
    IsFreeList (addAllIndep B cs) := by
  induction cs generalizing B with
  | nil => exact hB
  | cons c cs ih => exact ih (isFreeList_addIndep hB c)

private theorem mem_addAllIndep {B cs : List (Mat w)} {x : Mat w} (hx : x ∈ addAllIndep B cs) :
    x ∈ B ∨ x ∈ cs := by
  induction cs generalizing B with
  | nil => exact Or.inl hx
  | cons c cs ih =>
    rcases ih hx with h | h
    · rcases mem_addIndep h with h | rfl
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- One round: the products `b * g` of the current list with the generators, appended when
independent. -/
def basisRound (gens B : List (Mat w)) : List (Mat w) :=
  addAllIndep B (B.flatMap fun b => gens.map fun g => b * g)

private theorem prefix_basisRound (gens B : List (Mat w)) : B <+: basisRound gens B :=
  prefix_addAllIndep _ _

private theorem mul_mem_span_basisRound (gens B : List (Mat w)) {b g : Mat w} (hb : b ∈ B)
    (hg : g ∈ gens) : b * g ∈ span ℚ {x | x ∈ basisRound gens B} :=
  mem_span_addAllIndep _ _ _ (List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨g, hg, rfl⟩⟩)

/-- Iterate rounds until the list is stable, with fuel. -/
def algBasisAux (gens : List (Mat w)) : ℕ → List (Mat w) → List (Mat w)
  | 0, B => B
  | n + 1, B =>
    if (basisRound gens B).length = B.length then B else algBasisAux gens n (basisRound gens B)

/-- **Lemma 15, first step.** A basis of `ℚ[gens]` made of word matrices: start from the
identity and append products `b * g` with generators while they are independent, until stable
(fuel `w² + 1`). -/
def algBasis (gens : List (Mat w)) : List (Mat w) :=
  algBasisAux gens (w * w + 1) (addIndep [] 1)

/-- The generated subalgebra. -/
abbrev genAlg (gens : List (Mat w)) : Subalgebra ℚ (Mat w) :=
  Algebra.adjoin ℚ {g | g ∈ gens}

/-- Invariant of the basis construction. -/
private structure BasisInv (gens B : List (Mat w)) : Prop where
  free : IsFreeList B
  mem : ∀ x ∈ B, x ∈ genAlg gens
  one_mem : (1 : Mat w) ∈ span ℚ {x | x ∈ B}

private theorem basisInv_init (gens : List (Mat w)) : BasisInv gens (addIndep [] 1) where
  free := isFreeList_addIndep (by
    unfold IsFreeList
    have : {x : Mat w | x ∈ ([] : List (Mat w))} = ∅ := by ext; simp
    rw [this, span_empty, finrank_bot]
    rfl) 1
  mem x hx := by
    rcases mem_addIndep hx with h | rfl
    · simp at h
    · exact (genAlg gens).one_mem
  one_mem := mem_span_addIndep _ _

private theorem basisInv_round {gens B : List (Mat w)} (h : BasisInv gens B) :
    BasisInv gens (basisRound gens B) where
  free := isFreeList_addAllIndep h.free _
  mem x hx := by
    rcases mem_addAllIndep hx with hx | hx
    · exact h.mem x hx
    · obtain ⟨b, hb, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      exact (genAlg gens).mul_mem (h.mem b hb) (Algebra.subset_adjoin hg)
  one_mem := span_mono_of_prefix (prefix_basisRound gens B) h.one_mem

/-- A list is closed when right multiplication by the generators preserves its span. -/
private def IsClosedList (gens B : List (Mat w)) : Prop :=
  ∀ b ∈ B, ∀ g ∈ gens, b * g ∈ span ℚ {x | x ∈ B}

private theorem algBasisAux_spec (gens : List (Mat w)) (n : ℕ) {B : List (Mat w)}
    (h : BasisInv gens B) (hn : w * w < B.length + n) :
    BasisInv gens (algBasisAux gens n B) ∧ IsClosedList gens (algBasisAux gens n B) := by
  induction n generalizing B with
  | zero =>
    exfalso
    have := finrank_span_le_mat B
    have hB := h.free
    unfold IsFreeList at hB
    omega
  | succ n ih =>
    simp only [algBasisAux]
    split_ifs with hlen
    · refine ⟨h, fun b hb g hg => ?_⟩
      have hpre := prefix_basisRound gens B
      have heq : basisRound gens B = B := (hpre.eq_of_length hlen.symm).symm
      have := mul_mem_span_basisRound gens B hb hg
      rwa [heq] at this
    · apply ih (basisInv_round h)
      have := (prefix_basisRound gens B).length_le
      omega

private theorem algBasis_spec (gens : List (Mat w)) :
    BasisInv gens (algBasis gens) ∧ IsClosedList gens (algBasis gens) :=
  algBasisAux_spec gens _ (basisInv_init gens) (by omega)

/-- A span containing `1` and closed under right multiplication by the generators contains the
generated algebra. -/
theorem genAlg_le_of_closed {gens : List (Mat w)} {S : Submodule ℚ (Mat w)}
    (h1 : (1 : Mat w) ∈ S) (hS : ∀ s ∈ S, ∀ g ∈ gens, s * g ∈ S) :
    Subalgebra.toSubmodule (genAlg gens) ≤ S := by
  intro x hx
  have key : ∀ s ∈ S, s * x ∈ S := by
    induction hx using Algebra.adjoin_induction with
    | mem g hg => exact fun s hs => hS s hs g hg
    | algebraMap r =>
      intro s hs
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      exact S.smul_mem r hs
    | add x y _ _ hx hy =>
      intro s hs
      rw [mul_add]
      exact S.add_mem (hx s hs) (hy s hs)
    | mul x y _ _ hx hy =>
      intro s hs
      rw [← mul_assoc]
      exact hy _ (hx s hs)
  simpa using key 1 h1

/-- **Lemma 15 (algebra basis).** The span of `algBasis gens` is the algebra generated by the
generators. -/
theorem span_algBasis (gens : List (Mat w)) :
    span ℚ {x | x ∈ algBasis gens} = Subalgebra.toSubmodule (genAlg gens) := by
  obtain ⟨h, hc⟩ := algBasis_spec gens
  apply le_antisymm
  · rw [span_le]
    exact fun x hx => h.mem x hx
  · apply genAlg_le_of_closed h.one_mem
    intro s hs g hg
    induction hs using Submodule.span_induction with
    | mem x hx => exact hc x hx g hg
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact smul_mem _ r hx

/-- **Lemma 15 (algebra basis).** The members of `algBasis gens` are linearly independent. -/
theorem linearIndependent_algBasis (gens : List (Mat w)) :
    LinearIndependent ℚ (algBasis gens).get :=
  (isFreeList_iff_linearIndependent _).1 (algBasis_spec gens).1.free

end AlgBasis

/-! ### The center -/

section Center

variable {w : ℕ}

/-- The center of the algebra generated by `gens`, as a subalgebra of matrices: the elements of
`ℚ[gens]` commuting with all of it. -/
def centerSub (gens : List (Mat w)) : Subalgebra ℚ (Mat w) :=
  genAlg gens ⊓ Subalgebra.centralizer ℚ (genAlg gens : Set (Mat w))

/-- An element of `ℚ[gens]` is central as soon as it commutes with the generators. -/
theorem mem_centerSub_iff {gens : List (Mat w)} {x : Mat w} :
    x ∈ centerSub gens ↔ x ∈ genAlg gens ∧ ∀ g ∈ gens, x * g = g * x := by
  constructor
  · rintro ⟨hx, hc⟩
    exact ⟨hx, fun g hg => ((Subalgebra.mem_centralizer_iff ℚ).1 hc g
      (Algebra.subset_adjoin hg)).symm⟩
  · rintro ⟨hx, hc⟩
    have key : ∀ y ∈ genAlg gens, y * x = x * y := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem g hg => exact (hc g hg).symm
      | algebraMap r => exact Algebra.commutes r x
      | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
      | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    exact ⟨hx, (Subalgebra.mem_centralizer_iff ℚ).2 fun y hy => key y hy⟩

/-- The center lies in the generated algebra. -/
theorem centerSub_le (gens : List (Mat w)) : centerSub gens ≤ genAlg gens := inf_le_left

/-- `centerSub` is the image of Mathlib's center of the subalgebra `ℚ[gens]`. -/
theorem centerSub_eq_map_center (gens : List (Mat w)) :
    centerSub gens = (Subalgebra.center ℚ (genAlg gens)).map (genAlg gens).val := by
  ext x
  constructor
  · intro hx
    refine ⟨⟨x, hx.1⟩, Subalgebra.mem_center_iff.2 fun b => Subtype.ext ?_, rfl⟩
    exact (Subalgebra.mem_centralizer_iff ℚ).1 hx.2 b b.2
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, (Subalgebra.mem_centralizer_iff ℚ).2 fun g hg => ?_⟩
    exact congrArg Subtype.val (Subalgebra.mem_center_iff.1 hy ⟨g, hg⟩)

/-- A reduced center has no nonzero nilpotent matrices. -/
theorem eq_zero_of_isNilpotent_of_isReduced {gens : List (Mat w)}
    (hred : IsReduced (Subalgebra.center ℚ (genAlg gens))) {x : Mat w}
    (hx : x ∈ centerSub gens) (hn : IsNilpotent x) : x = 0 := by
  rw [centerSub_eq_map_center] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨n, hn⟩ := hn
  have : (⟨y, hy⟩ : Subalgebra.center ℚ (genAlg gens)) = 0 := by
    apply hred.eq_zero
    refine ⟨n, Subtype.ext (Subtype.ext ?_)⟩
    simpa using hn
  have h2 := congrArg Subtype.val (congrArg Subtype.val this)
  simpa using h2

/-- The coefficients of the linear commutator equations `[x, g] = 0` for `x = Σᵢ cᵢ B[i]`:
column `i` lists the entries of the commutators `B[i] g - g B[i]` for all generators `g`. -/
def commFn (gens B : List (Mat w)) : Fin (gens.length * (w * w)) → Fin B.length → ℚ :=
  fun r i => flatEquiv w (B.get i * gens.get (finProdFinEquiv.symm r).1 -
      gens.get (finProdFinEquiv.symm r).1 * B.get i) (finProdFinEquiv.symm r).2

/-- The combination `Σᵢ cᵢ B[i]`. -/
def comb (B : List (Mat w)) (c : Fin B.length → ℚ) : Mat w := ∑ i, c i • B.get i

private theorem comb_eq_linearCombination (B : List (Mat w)) (c : Fin B.length → ℚ) :
    comb B c = Fintype.linearCombination ℚ B.get c :=
  (Fintype.linearCombination_apply ℚ B.get c).symm

/-- The entries of a flattened matrix. -/
theorem flatEquiv_apply (A : Mat w) (k : Fin (w * w)) :
    flatEquiv w A k = A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

private theorem commFn_mulVec_apply (gens B : List (Mat w)) (c : Fin B.length → ℚ)
    (r : Fin (gens.length * (w * w))) :
    (Matrix.of (commFn gens B) *ᵥ c) r =
      flatEquiv w (comb B c * gens.get (finProdFinEquiv.symm r).1 -
        gens.get (finProdFinEquiv.symm r).1 * comb B c) (finProdFinEquiv.symm r).2 := by
  have hcomm : comb B c * gens.get (finProdFinEquiv.symm r).1 -
      gens.get (finProdFinEquiv.symm r).1 * comb B c =
      ∑ i, c i • (B.get i * gens.get (finProdFinEquiv.symm r).1 -
        gens.get (finProdFinEquiv.symm r).1 * B.get i) := by
    simp only [comb, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub,
      Finset.sum_sub_distrib]
  rw [hcomm, flatEquiv_apply]
  simp only [commFn, mulVec, dotProduct, Matrix.of_apply, flatEquiv_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The commutator equations hold exactly for the combinations commuting with the generators. -/
theorem commFn_mulVec_eq_zero_iff (gens B : List (Mat w)) (c : Fin B.length → ℚ) :
    Matrix.of (commFn gens B) *ᵥ c = 0 ↔ ∀ g ∈ gens, comb B c * g = g * comb B c := by
  constructor
  · intro h g hg
    obtain ⟨gi, rfl⟩ := List.mem_iff_get.1 hg
    have h0 : flatEquiv w (comb B c * gens.get gi - gens.get gi * comb B c) = 0 := by
      funext k
      have := congrFun h (finProdFinEquiv (gi, k))
      rw [commFn_mulVec_apply, Equiv.symm_apply_apply] at this
      exact this
    exact sub_eq_zero.1 ((flatEquiv w).map_eq_zero_iff.1 h0)
  · intro h
    funext r
    rw [commFn_mulVec_apply, sub_eq_zero.2 (h _ (List.get_mem _ _)), map_zero]
    rfl

/-- **Lemma 15 (center).** A basis of the center of `ℚ[gens]`: the solutions of the linear
commutator equations `[x, g] = 0` (generators `g`) within the span of `algBasis gens`, from
cslib-frontier's kernel basis. -/
def centerBasis (gens : List (Mat w)) : List (Mat w) :=
  (kerOfFn _ _ (commFn gens (algBasis gens))).map (comb (algBasis gens))

private theorem list_get_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).get = f ∘ l.get ∘ Fin.cast (List.length_map f) := by
  funext i
  simp [List.get_eq_getElem]

private theorem comb_mem_span (B : List (Mat w)) (c : Fin B.length → ℚ) :
    comb B c ∈ span ℚ {x | x ∈ B} := by
  rw [← Set.range_list_get]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)

private theorem exists_comb_of_mem_span {B : List (Mat w)} {x : Mat w}
    (hx : x ∈ span ℚ {x | x ∈ B}) : ∃ c, comb B c = x := by
  rw [← Set.range_list_get, ← Fintype.range_linearCombination] at hx
  obtain ⟨c, rfl⟩ := hx
  exact ⟨c, comb_eq_linearCombination B c⟩

/-- **Lemma 15 (center).** The span of `centerBasis gens` is the center of `ℚ[gens]`. -/
theorem span_centerBasis (gens : List (Mat w)) :
    span ℚ {x | x ∈ centerBasis gens} = Subalgebra.toSubmodule (centerSub gens) := by
  ext x
  rw [Subalgebra.mem_toSubmodule, mem_centerSub_iff]
  have hset : {x | x ∈ centerBasis gens} =
      (Fintype.linearCombination ℚ (algBasis gens).get) ''
        {c | c ∈ kerOfFn _ _ (commFn gens (algBasis gens))} := by
    ext y
    simp only [centerBasis, Set.mem_ofPred_eq, List.mem_map, Set.mem_image,
      comb_eq_linearCombination]
  rw [hset, ← Submodule.map_span, span_kerOfFn, Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    rw [← comb_eq_linearCombination]
    refine ⟨?_, (commFn_mulVec_eq_zero_iff gens _ c).1 hc⟩
    have := comb_mem_span (algBasis gens) c
    rwa [span_algBasis, Subalgebra.mem_toSubmodule] at this
  · rintro ⟨hx, hc⟩
    rw [← Subalgebra.mem_toSubmodule, ← span_algBasis] at hx
    obtain ⟨c, rfl⟩ := exists_comb_of_mem_span hx
    refine ⟨c, ?_, (comb_eq_linearCombination _ c).symm⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact (commFn_mulVec_eq_zero_iff gens _ c).2 hc

/-- Mapping a linearly independent list by an injective linear map. -/
private theorem linearIndependent_list_map {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] {L : List V} (hL : LinearIndependent ℚ L.get) (f : V →ₗ[ℚ] W)
    (hf : LinearMap.ker f = ⊥) : LinearIndependent ℚ (L.map f).get := by
  rw [list_get_map]
  exact (hL.map' f hf).comp _ (Fin.cast_injective _)

/-- **Lemma 15 (center).** The members of `centerBasis gens` are linearly independent. -/
theorem linearIndependent_centerBasis (gens : List (Mat w)) :
    LinearIndependent ℚ (centerBasis gens).get := by
  have hc : comb (algBasis gens) = ⇑(Fintype.linearCombination ℚ (algBasis gens).get) :=
    funext (comb_eq_linearCombination _)
  unfold centerBasis
  rw [hc]
  exact linearIndependent_list_map (linearIndependent_kerOfFn _ _ _) _
    (LinearMap.ker_eq_bot.2
      (linearIndependent_algBasis gens).fintypeLinearCombination_injective)

/-- The members of `centerBasis gens` are central. -/
theorem mem_centerSub_of_mem_centerBasis {gens : List (Mat w)} {x : Mat w}
    (hx : x ∈ centerBasis gens) : x ∈ centerSub gens := by
  rw [← Subalgebra.mem_toSubmodule, ← span_centerBasis]
  exact subset_span hx

/-- The dimension of the center is the length of `centerBasis`. -/
theorem finrank_centerSub (gens : List (Mat w)) :
    finrank ℚ (Subalgebra.toSubmodule (centerSub gens)) = (centerBasis gens).length := by
  have h := (isFreeList_iff_linearIndependent _).2 (linearIndependent_centerBasis gens)
  unfold IsFreeList at h
  rw [h, span_centerBasis]

end Center

/-! ### Minimal polynomials -/

section Minpoly

variable {w : ℕ}

/-- The rational polynomial with the given coefficients, lowest degree first. -/
noncomputable def toPolyQ (l : List ℚ) : ℚ[X] :=
  ∑ i : Fin l.length, C l[i] * X ^ (i : ℕ)

/-- `toPolyQ` as a sum over `Finset.range`. -/
theorem toPolyQ_eq_sum_range (l : List ℚ) :
    toPolyQ l = ∑ i ∈ Finset.range l.length, C (l.getD i 0) * X ^ i := by
  rw [toPolyQ, ← Fin.sum_univ_eq_sum_range (fun i => C (l.getD i 0) * X ^ i) l.length]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem _ _ i.2]
  rfl

private theorem toPolyQ_append_singleton (l : List ℚ) (a : ℚ) :
    toPolyQ (l ++ [a]) = toPolyQ l + C a * X ^ l.length := by
  rw [toPolyQ_eq_sum_range, toPolyQ_eq_sum_range, List.length_append, List.length_singleton,
    Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hi)]
  · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl

private theorem toPolyQ_map_neg (l : List ℚ) : toPolyQ (l.map fun q => -q) = -toPolyQ l := by
  rw [toPolyQ_eq_sum_range, toPolyQ_eq_sum_range, List.length_map, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < l.length := Finset.mem_range.1 hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getD_eq_getElem _ _ hi',
    List.getElem_map, C_neg, neg_mul]

private theorem degree_toPolyQ_lt (l : List ℚ) : (toPolyQ l).degree < l.length :=
  degree_sum_fin_lt _

/-- Evaluating `toPolyQ l` at an element of an algebra. -/
theorem aeval_toPolyQ {A : Type*} [Ring A] [Algebra ℚ A] (l : List ℚ) (z : A) :
    aeval z (toPolyQ l) = ∑ i : Fin l.length, l[i] • z ^ (i : ℕ) := by
  simp only [toPolyQ, map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

private theorem aeval_toPolyQ_range {A : Type*} [Ring A] [Algebra ℚ A] (l : List ℚ) (z : A) :
    aeval z (toPolyQ l) = ∑ i ∈ Finset.range l.length, l.getD i 0 • z ^ i := by
  simp only [toPolyQ_eq_sum_range, map_sum, map_mul, aeval_C, map_pow, aeval_X,
    Algebra.smul_def]

/-- The coefficients of the linear system `Σ_{i<k} xᵢ zⁱ = z^k`, in flattened coordinates. -/
def powFn (z : Mat w) (k : ℕ) : Fin (w * w) → Fin k → ℚ :=
  fun r i => flatEquiv w (z ^ (i : ℕ)) r

/-- Solve `Σ_{i<k} xᵢ zⁱ = z^k` with cslib-frontier's `ratSolve`. -/
def powSolve (z : Mat w) (k : ℕ) : Option (List ℚ) :=
  solveOfFn (w * w) k (powFn z k) (flatEquiv w (z ^ k))

private theorem powFn_mulVec (z : Mat w) (k : ℕ) (c : Fin k → ℚ) :
    Matrix.of (powFn z k) *ᵥ c = flatEquiv w (∑ i, c i • z ^ (i : ℕ)) := by
  funext r
  simp only [powFn, mulVec, dotProduct, Matrix.of_apply, flatEquiv_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The solver finds a solution exactly when `z^k` is a combination of lower powers. -/
theorem isSome_powSolve_iff (z : Mat w) (k : ℕ) :
    (powSolve z k).isSome ↔ ∃ c : Fin k → ℚ, ∑ i, c i • z ^ (i : ℕ) = z ^ k := by
  rw [powSolve, isSome_solveOfFn_iff]
  refine exists_congr fun c => ?_
  rw [powFn_mulVec]
  exact (flatEquiv w).injective.eq_iff

/-- The solution returned by the solver. -/
theorem sum_powSolve {z : Mat w} {k : ℕ} {x : List ℚ} (hx : powSolve z k = some x) :
    x.length = k ∧ ∑ i ∈ Finset.range k, x.getD i 0 • z ^ i = z ^ k := by
  obtain ⟨hlen, hsol⟩ := solveOfFn_some hx
  refine ⟨hlen, ?_⟩
  rw [powFn_mulVec] at hsol
  rw [← Fin.sum_univ_eq_sum_range (fun i => x.getD i 0 • z ^ i) k]
  exact (flatEquiv w).injective hsol

/-- Cayley–Hamilton: `z^w` is a combination of lower powers. -/
theorem exists_pow_dim_eq (z : Mat w) : ∃ c : Fin w → ℚ, ∑ i, c i • z ^ (i : ℕ) = z ^ w := by
  have hm := Matrix.charpoly_monic z
  have hdeg : z.charpoly.natDegree = w := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h := Matrix.aeval_self_charpoly z
  rw [aeval_eq_sum_range, hdeg, Finset.sum_range_succ] at h
  have hw : z.charpoly.coeff w = 1 := by
    have := hm.leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg] at this
  rw [hw, one_smul] at h
  refine ⟨fun i => -z.charpoly.coeff i, ?_⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i => z.charpoly.coeff i • z ^ i) w] at h
  simp only [neg_smul, Finset.sum_neg_distrib]
  calc -∑ i : Fin w, z.charpoly.coeff i • z ^ (i : ℕ)
      = -∑ i : Fin w, z.charpoly.coeff i • z ^ (i : ℕ) +
          (∑ i : Fin w, z.charpoly.coeff i • z ^ (i : ℕ) + z ^ w) := by rw [h, add_zero]
    _ = z ^ w := by abel

/-- The degree of the minimal polynomial: the first `k ≤ w` such that `z^k` is a combination
of lower powers. -/
def minpolyDeg (z : Mat w) : ℕ :=
  ((List.range (w + 1)).find? fun k => (powSolve z k).isSome).getD w

/-- `minpolyDeg z` is the first `k` such that `z^k` depends on the lower powers. -/
theorem minpolyDeg_spec (z : Mat w) :
    (powSolve z (minpolyDeg z)).isSome ∧ ∀ j < minpolyDeg z, ¬ (powSolve z j).isSome := by
  unfold minpolyDeg
  rcases h : (List.range (w + 1)).find? (fun k => (powSolve z k).isSome) with _ | k
  · exfalso
    rw [List.find?_eq_none] at h
    exact h w (List.mem_range.2 (Nat.lt_succ_self w))
      ((isSome_powSolve_iff z w).2 (exists_pow_dim_eq z))
  · rw [List.find?_range_eq_some] at h
    obtain ⟨h1, -, h3⟩ := h
    refine ⟨h1, fun j hj => ?_⟩
    simpa using h3 j hj

/-- No nonzero polynomial of degree below `minpolyDeg z` annihilates `z`. -/
theorem minpolyDeg_le_natDegree (z : Mat w) {q : ℚ[X]} (hq : q ≠ 0) (hz : aeval z q = 0) :
    minpolyDeg z ≤ q.natDegree := by
  by_contra hlt
  apply (minpolyDeg_spec z).2 _ (not_le.1 hlt)
  rw [isSome_powSolve_iff]
  set j := q.natDegree
  have hlc : q.coeff j ≠ 0 := leadingCoeff_ne_zero.2 hq
  rw [aeval_eq_sum_range, Finset.sum_range_succ,
    ← Fin.sum_univ_eq_sum_range (fun i => q.coeff i • z ^ i) j] at hz
  refine ⟨fun i => -(q.coeff j)⁻¹ * q.coeff i, ?_⟩
  have : z ^ j = -(q.coeff j)⁻¹ • ∑ i : Fin j, q.coeff i • z ^ (i : ℕ) := by
    rw [add_eq_zero_iff_neg_eq] at hz
    rw [neg_smul, ← smul_neg, hz, smul_smul, inv_mul_cancel₀ hlc, one_smul]
  rw [this, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]

/-- **Lemma 15 (minimal polynomials).** The coefficients of the minimal polynomial of `z`,
lowest degree first, from the first linear dependence among `1, z, z², …` (cslib-frontier's
`ratSolve`). -/
def minpolyCoeffs (z : Mat w) : List ℚ :=
  ((powSolve z (minpolyDeg z)).getD []).map (fun q => -q) ++ [1]

/-- **Lemma 15 (minimal polynomials).** `minpolyCoeffs z` are the coefficients of Mathlib's
`minpoly ℚ z`. -/
theorem toPolyQ_minpolyCoeffs (z : Mat w) : toPolyQ (minpolyCoeffs z) = minpoly ℚ z := by
  obtain ⟨hsome, -⟩ := minpolyDeg_spec z
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hlen, hsum⟩ := sum_powSolve hx
  set k := minpolyDeg z
  have hcoeffs : minpolyCoeffs z = x.map (fun q => -q) ++ [1] := by
    rw [minpolyCoeffs, hx]
    rfl
  have hp : toPolyQ (minpolyCoeffs z) = X ^ k - toPolyQ x := by
    rw [hcoeffs, toPolyQ_append_singleton, toPolyQ_map_neg, List.length_map, hlen, C_1, one_mul]
    ring
  have hdeg : (toPolyQ x).degree < k := hlen ▸ degree_toPolyQ_lt x
  have hmon : (X ^ k - toPolyQ x).Monic := monic_X_pow_sub hdeg
  rw [hp]
  apply minpoly.unique
  · exact hmon
  · rw [map_sub, aeval_toPolyQ_range, map_pow, aeval_X, hlen, hsum, sub_self]
  · intro q hq hqz
    have hle := minpolyDeg_le_natDegree z hq.ne_zero hqz
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow,
      degree_eq_natDegree hq.ne_zero]
    exact_mod_cast hle

/-- The length of `minpolyCoeffs z` is one more than the degree of the minimal polynomial. -/
theorem length_minpolyCoeffs (z : Mat w) :
    (minpolyCoeffs z).length = (minpoly ℚ z).natDegree + 1 := by
  rw [← toPolyQ_minpolyCoeffs]
  obtain ⟨hsome, -⟩ := minpolyDeg_spec z
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hlen, -⟩ := sum_powSolve hx
  have hcoeffs : minpolyCoeffs z = x.map (fun q => -q) ++ [1] := by
    rw [minpolyCoeffs, hx]
    rfl
  have hdeg : (toPolyQ x).degree < x.length := degree_toPolyQ_lt x
  rw [hcoeffs, toPolyQ_append_singleton, toPolyQ_map_neg, List.length_map, C_1, one_mul,
    List.length_append, List.length_map, List.length_singleton, neg_add_eq_sub,
    natDegree_eq_of_degree_eq_some (by rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]),
      degree_X_pow])]

end Minpoly

/-! ### Kernels of coprime polynomials -/

section Kernels

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- The kernel of a product of pairwise coprime polynomials in an endomorphism is the sum of
their kernels. -/
theorem ker_aeval_prod_eq_iSup (φ : Module.End ℚ M) {ι : Type*} [DecidableEq ι] (p : ι → ℚ[X])
    (s : Finset ι) (hp : (s : Set ι).Pairwise fun i j => IsCoprime (p i) (p j)) :
    LinearMap.ker (aeval φ (∏ i ∈ s, p i)) = ⨆ i ∈ s, LinearMap.ker (aeval φ (p i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, map_one, Finset.notMem_empty, iSup_false, iSup_bot]
    exact LinearMap.ker_id
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.iSup_insert,
      ← ih (hp.mono (by simp))]
    refine (sup_ker_aeval_eq_ker_aeval_mul_of_coprime φ
      (IsCoprime.prod_right fun i hi => hp (by simp) (by simp [hi]) ?_)).symm
    rintro rfl
    exact ha hi

/-- Kernels of pairwise coprime polynomials in an endomorphism are independent. -/
theorem iSupIndep_ker_aeval (φ : Module.End ℚ M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℚ[X]) (hp : Pairwise fun i j => IsCoprime (p i) (p j)) :
    iSupIndep fun i => LinearMap.ker (aeval φ (p i)) := by
  rw [iSupIndep_def]
  intro i
  have h : (⨆ (j) (_ : j ≠ i), LinearMap.ker (aeval φ (p j))) =
      ⨆ j ∈ Finset.univ.erase i, LinearMap.ker (aeval φ (p j)) :=
    iSup_congr fun j => iSup_congr_Prop (by simp) fun _ => rfl
  rw [h, ← ker_aeval_prod_eq_iSup φ p _ fun a _ b _ hab => hp hab]
  exact disjoint_ker_aeval_of_isCoprime φ
    (IsCoprime.prod_right fun j hj => hp (Finset.ne_of_mem_erase hj).symm)

variable {w : ℕ}

/-- Polynomials in a matrix act through `mulVecLin`. -/
theorem mulVecLin_aeval (z : Mat w) (p : ℚ[X]) : (aeval z p).mulVecLin = aeval z.mulVecLin p := by
  have e : ∀ A : Mat w, Matrix.toLinAlgEquiv' A = A.mulVecLin := fun A =>
    LinearMap.ext fun v => by rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply]
  have h := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin w)) z p
  rw [e, e] at h
  exact h.symm

/-- `ker_aeval_prod_eq_iSup` for matrices acting on `ℚ^w`. -/
theorem ker_mulVecLin_aeval_prod (z : Mat w) {ι : Type*} [DecidableEq ι] (p : ι → ℚ[X])
    (s : Finset ι) (hp : (s : Set ι).Pairwise fun i j => IsCoprime (p i) (p j)) :
    LinearMap.ker (aeval z (∏ i ∈ s, p i)).mulVecLin =
      ⨆ i ∈ s, LinearMap.ker (aeval z (p i)).mulVecLin := by
  simp only [mulVecLin_aeval]
  exact ker_aeval_prod_eq_iSup z.mulVecLin p s hp

/-- `iSupIndep_ker_aeval` for matrices acting on `ℚ^w`. -/
theorem iSupIndep_ker_mulVecLin_aeval (z : Mat w) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℚ[X]) (hp : Pairwise fun i j => IsCoprime (p i) (p j)) :
    iSupIndep fun i => LinearMap.ker (aeval z (p i)).mulVecLin := by
  simp only [mulVecLin_aeval]
  exact iSupIndep_ker_aeval z.mulVecLin p hp

/-- Polynomials in an element of a subalgebra stay in it. -/
theorem aeval_mem_of_mem {A : Type*} [Ring A] [Algebra ℚ A] {Z : Subalgebra ℚ A} {z : A}
    (hz : z ∈ Z) (p : ℚ[X]) : aeval z p ∈ Z := by
  rw [← aeval_subalgebra_coe p Z ⟨z, hz⟩]
  exact SetLike.coe_mem _

/-- Kernels of polynomials in `z` are invariant under every matrix commuting with `z`. -/
theorem mulVec_mem_ker_aeval {z a : Mat w} (hza : a * z = z * a) (p : ℚ[X]) {v : Vec w}
    (hv : v ∈ LinearMap.ker (aeval z p).mulVecLin) :
    a *ᵥ v ∈ LinearMap.ker (aeval z p).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have hz : z ∈ Subalgebra.centralizer ℚ ({a} : Set (Mat w)) :=
    (Subalgebra.mem_centralizer_iff ℚ).2 fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact hza
  have hc := (Subalgebra.mem_centralizer_iff ℚ).1 (aeval_mem_of_mem hz p) a rfl
  rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- The kernel of `p(z)` is nonzero when `p` is a factor of positive degree of the minimal
polynomial. -/
theorem ker_aeval_ne_bot {z : Mat w} {p : ℚ[X]} (hp : 0 < p.natDegree)
    (hdvd : p ∣ minpoly ℚ z) : LinearMap.ker (aeval z p).mulVecLin ≠ ⊥ := by
  intro h
  have hinj : Function.Injective (aeval z p).mulVec := by
    have := LinearMap.ker_eq_bot.1 h
    exact this
  have hu : IsUnit (aeval z p) := Matrix.mulVec_injective_iff_isUnit.1 hinj
  obtain ⟨q, hq⟩ := hdvd
  have hint : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have hq0 : aeval z q = 0 := by
    have h0 := minpoly.aeval ℚ z
    rw [hq, map_mul] at h0
    exact hu.mul_right_eq_zero.1 h0
  have hqne : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact minpoly.ne_zero hint hq
  have hle := natDegree_le_of_dvd (minpoly.dvd ℚ z hq0) hqne
  rw [hq, natDegree_mul (by rintro rfl; simp at hp) hqne] at hle
  omega

end Kernels

/-! ### Isotypic summands -/

section Summands

variable {w : ℕ}

/-- `toPolyZ` as a sum over `Finset.range`. -/
theorem toPolyZ_eq_sum_range (l : List ℤ) :
    toPolyZ l = ∑ i ∈ Finset.range l.length, C (l.getD i 0) * X ^ i := by
  rw [toPolyZ, ← Fin.sum_univ_eq_sum_range (fun i => C (l.getD i 0) * X ^ i) l.length]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem _ _ i.2]
  rfl

/-- The coefficients of `toPolyZ l` are the entries of `l`. -/
theorem coeff_toPolyZ (l : List ℤ) (n : ℕ) : (toPolyZ l).coeff n = l.getD n 0 := by
  rw [toPolyZ_eq_sum_range, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hn
  · rfl
  · rw [List.getD_eq_default _ _ (not_lt.1 hn)]

/-- The coefficients of `toPolyQ l` are the entries of `l`. -/
theorem coeff_toPolyQ (l : List ℚ) (n : ℕ) : (toPolyQ l).coeff n = l.getD n 0 := by
  rw [toPolyQ_eq_sum_range, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hn
  · rfl
  · rw [List.getD_eq_default _ _ (not_lt.1 hn)]

/-- Clearing denominators with cslib-frontier's `clearRow`: the integer polynomial is the
rational one times the product of the denominators. -/
theorem map_toPolyZ_clearRow (l : List ℚ) :
    (toPolyZ (clearRow l)).map (Int.castRingHom ℚ) = C (rowDenomProd l : ℚ) * toPolyQ l := by
  ext n
  rw [coeff_map, coeff_toPolyZ, coeff_C_mul, coeff_toPolyQ]
  by_cases hn : n < l.length
  · have hn' : n < (clearRow l).length := by simpa [clearRow] using hn
    rw [List.getD_eq_getElem _ _ hn', List.getD_eq_getElem _ _ hn]
    simp only [clearRow, List.getElem_map, eq_intCast]
    exact cast_clearRow_mem (List.getElem_mem hn)
  · have hn' : ¬ n < (clearRow l).length := by simpa [clearRow] using hn
    rw [List.getD_eq_default _ _ (not_lt.1 hn'), List.getD_eq_default _ _ (not_lt.1 hn)]
    simp

/-- The integer polynomial `D · minpoly(z)` with cleared denominators. -/
def minpolyZ (z : Mat w) : List ℤ := clearRow (minpolyCoeffs z)

/-- Over `ℚ`, `minpolyZ z` is a nonzero multiple of the minimal polynomial. -/
theorem map_toPolyZ_minpolyZ (z : Mat w) :
    (toPolyZ (minpolyZ z)).map (Int.castRingHom ℚ) =
      C (rowDenomProd (minpolyCoeffs z) : ℚ) * minpoly ℚ z := by
  rw [minpolyZ, map_toPolyZ_clearRow, toPolyQ_minpolyCoeffs]

private theorem isUnit_C_rowDenomProd (l : List ℚ) : IsUnit (C (rowDenomProd l : ℚ)) :=
  isUnit_C.2 (isUnit_iff_ne_zero.2 (by exact_mod_cast (rowDenomProd_pos l).ne'))

/-- The integer polynomial `minpolyZ z` is nonzero. -/
theorem toPolyZ_minpolyZ_ne_zero (z : Mat w) : toPolyZ (minpolyZ z) ≠ 0 := by
  intro h
  have := map_toPolyZ_minpolyZ z
  rw [h, Polynomial.map_zero, eq_comm, (isUnit_C_rowDenomProd _).mul_right_eq_zero] at this
  exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral z) this

variable (F : FactorOracle)

/-- **Lemma 15 ([LLL82]).** The distinct irreducible factors of the minimal polynomial of `z`,
as primitive integer polynomials, by the factoring oracle applied to `D · minpoly(z)`. -/
def minpolyFactors (z : Mat w) : List (List ℤ) := F.run (minpolyZ z)

/-- The `i`-th factor, over `ℚ`. -/
noncomputable def factorQ (z : Mat w) (i : Fin (minpolyFactors F z).length) : ℚ[X] :=
  (toPolyZ (minpolyFactors F z)[i]).map (Int.castRingHom ℚ)

/-- The specification of the factoring oracle, for the minimal polynomial of `z`. -/
theorem factor_spec (z : Mat w) (i : Fin (minpolyFactors F z).length) :
    (toPolyZ (minpolyFactors F z)[i]).IsPrimitive ∧ Irreducible (toPolyZ (minpolyFactors F z)[i]) ∧
      0 < (toPolyZ (minpolyFactors F z)[i]).natDegree ∧
        toPolyZ (minpolyFactors F z)[i] ∣ toPolyZ (minpolyZ z) :=
  F.factor _ (toPolyZ_minpolyZ_ne_zero z) _ (List.getElem_mem i.2)

/-- The factors are irreducible over `ℚ` (Gauss's lemma). -/
theorem irreducible_factorQ (z : Mat w) (i : Fin (minpolyFactors F z).length) :
    Irreducible (factorQ F z i) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (factor_spec F z i).1).1
    (factor_spec F z i).2.1

/-- The factors have positive degree. -/
theorem natDegree_factorQ (z : Mat w) (i : Fin (minpolyFactors F z).length) :
    0 < (factorQ F z i).natDegree := by
  rw [factorQ, natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))]
  exact (factor_spec F z i).2.2.1

/-- The factors divide the minimal polynomial. -/
theorem factorQ_dvd_minpoly (z : Mat w) (i : Fin (minpolyFactors F z).length) :
    factorQ F z i ∣ minpoly ℚ z := by
  have h := Polynomial.map_dvd (Int.castRingHom ℚ) (factor_spec F z i).2.2.2
  rw [map_toPolyZ_minpolyZ] at h
  exact (isUnit_C_rowDenomProd _).dvd_mul_left.1 h

/-- Distinct factors are coprime over `ℚ`: they are irreducible and not associated. -/
theorem pairwise_isCoprime_factorQ (z : Mat w) :
    Pairwise fun i j => IsCoprime (factorQ F z i) (factorQ F z j) := by
  intro i j hij
  obtain ⟨hprim_i, hirr_i, hdeg_i, hdvd_i⟩ := factor_spec F z i
  obtain ⟨-, hirr_j, -, -⟩ := factor_spec F z j
  rw [Irreducible.coprime_iff_not_dvd (irreducible_factorQ F z i)]
  intro hdvd
  rw [factorQ, factorQ, ← IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim_i] at hdvd
  have hassoc := hirr_i.associated_of_dvd hirr_j hdvd
  obtain ⟨k, -, huniq⟩ := F.complete _ (toPolyZ_minpolyZ_ne_zero z) _ hirr_i hdeg_i hdvd_i
  exact hij ((huniq i (Associated.refl _)).trans (huniq j hassoc).symm)

/-- Every integer divisor of a nonzero polynomial divides, over `ℚ`, a power of the product of
its distinct irreducible factors returned by the oracle. -/
theorem map_dvd_prod_pow {f : List ℤ} (hf : toPolyZ f ≠ 0) (g : ℤ[X]) (hg : g ∣ toPolyZ f) :
    ∃ N : ℕ, g.map (Int.castRingHom ℚ) ∣
      (∏ i : Fin (F.run f).length, (toPolyZ (F.run f)[i]).map (Int.castRingHom ℚ)) ^ N := by
  revert hg
  refine UniqueFactorizationMonoid.induction_on_prime g ?_ ?_ ?_
  · intro h0
    exact absurd (zero_dvd_iff.1 h0) hf
  · intro x hx _
    refine ⟨0, ?_⟩
    rw [pow_zero]
    exact (IsUnit.map (mapRingHom (Int.castRingHom ℚ)) hx).dvd
  · intro a p ha hp ih hpa
    obtain ⟨N, hN⟩ := ih (dvd_of_mul_left_dvd hpa)
    have hpf : p ∣ toPolyZ f := dvd_of_mul_right_dvd hpa
    have hp' : p.map (Int.castRingHom ℚ) ∣
        ∏ i : Fin (F.run f).length, (toPolyZ (F.run f)[i]).map (Int.castRingHom ℚ) := by
      by_cases hdeg : p.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero hdeg, Polynomial.map_C]
        have hc : p.coeff 0 ≠ 0 := by
          intro hc
          apply hp.ne_zero
          rw [eq_C_of_natDegree_eq_zero hdeg, hc, C_0]
        exact (isUnit_C.2 (isUnit_iff_ne_zero.2 (by simpa using hc))).dvd
      · obtain ⟨k, hk, -⟩ := F.complete f hf p hp.irreducible (Nat.pos_of_ne_zero hdeg) hpf
        exact (Polynomial.map_dvd _ hk.dvd).trans
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
    refine ⟨N + 1, ?_⟩
    rw [Polynomial.map_mul, pow_succ']
    exact mul_dvd_mul hp' hN

/-- **Lemma 15 (squarefreeness).** If `z` lies in a subalgebra without nonzero nilpotents (the
center of a semisimple algebra), the product of the distinct irreducible factors of its minimal
polynomial annihilates `z`. -/
theorem aeval_prod_factorQ_eq_zero {z : Mat w} {Z : Subalgebra ℚ (Mat w)} (hzZ : z ∈ Z)
    (hred : ∀ x ∈ Z, IsNilpotent x → x = 0) : aeval z (∏ i, factorQ F z i) = 0 := by
  obtain ⟨N, hN⟩ := map_dvd_prod_pow F (toPolyZ_minpolyZ_ne_zero z) _ (dvd_refl _)
  rw [map_toPolyZ_minpolyZ] at hN
  have hmin : minpoly ℚ z ∣ (∏ i, factorQ F z i) ^ N := (dvd_mul_left _ _).trans hN
  apply hred _ (aeval_mem_of_mem hzZ _)
  refine ⟨N, ?_⟩
  rw [← map_pow]
  obtain ⟨q, hq⟩ := hmin
  rw [hq, map_mul, minpoly.aeval, zero_mul]

/-- The matrix `f(z)` for an integer coefficient list `f`. -/
def evalZ (f : List ℤ) (z : Mat w) : Mat w := ∑ i : Fin f.length, (f[i] : ℚ) • z ^ (i : ℕ)

/-- `evalZ f z` evaluates the rational image of `toPolyZ f` at `z`. -/
theorem evalZ_eq_aeval (f : List ℤ) (z : Mat w) :
    evalZ f z = aeval z ((toPolyZ f).map (Int.castRingHom ℚ)) := by
  rw [evalZ, toPolyZ, Polynomial.map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, map_mul,
    map_pow, aeval_C, aeval_X, Algebra.smul_def, eq_intCast]

/-- A basis of the kernel of a square matrix. -/
def kerBasis (A : Mat w) : List (Vec w) := kerOfFn w w A

/-- The computed kernel basis spans the kernel. -/
theorem span_kerBasis (A : Mat w) : span ℚ {x | x ∈ kerBasis A} = LinearMap.ker A.mulVecLin :=
  span_kerOfFn w w A

/-- The computed kernel basis is linearly independent. -/
theorem linearIndependent_kerBasis (A : Mat w) : LinearIndependent ℚ (kerBasis A).get :=
  linearIndependent_kerOfFn w w A

/-- **Lemma 15 (summands).** Bases of the kernels `ker fᵢ(z)` of the irreducible factors `fᵢ`
of the minimal polynomial of `z`. -/
def summandBasesAt (z : Mat w) : List (List (Vec w)) :=
  (minpolyFactors F z).map fun f => kerBasis (evalZ f z)

/-- **Lemma 15 (sums of summands).** A basis of the sum of the summands indexed by `I`: the
kernel of `Π_{i∈I} fᵢ(z)`. -/
def summandSumBasisAt (z : Mat w) (I : Finset (Fin (minpolyFactors F z).length)) :
    List (Vec w) :=
  kerBasis ((((List.finRange (minpolyFactors F z).length).filter fun i => decide (i ∈ I)).map
    fun i => evalZ (minpolyFactors F z)[i] z).prod)

/-- The summand `ker fᵢ(z)`. -/
noncomputable def summandAt (z : Mat w) (i : Fin (minpolyFactors F z).length) :
    Submodule ℚ (Vec w) :=
  LinearMap.ker (aeval z (factorQ F z i)).mulVecLin

/-- The `i`-th computed basis is the kernel basis of `fᵢ(z)`. -/
theorem getElem_summandBasesAt (z : Mat w) (i : Fin (minpolyFactors F z).length)
    (h : i.val < (summandBasesAt F z).length) :
    (summandBasesAt F z)[i.val]'h = kerBasis (evalZ (minpolyFactors F z)[i] z) := by
  simp [summandBasesAt]

/-- There is one basis per factor. -/
theorem length_summandBasesAt (z : Mat w) :
    (summandBasesAt F z).length = (minpolyFactors F z).length := List.length_map _

/-- The computed bases span the summands. -/
theorem span_summandBasesAt (z : Mat w) (i : Fin (minpolyFactors F z).length) :
    span ℚ {x | x ∈ (summandBasesAt F z)[i.val]'(by rw [length_summandBasesAt]; exact i.2)} =
      summandAt F z i := by
  simp only [summandBasesAt, List.getElem_map]
  rw [span_kerBasis, evalZ_eq_aeval]
  rfl

/-- **Lemma 15.** The summands are independent. -/
theorem iSupIndep_summandAt (z : Mat w) : iSupIndep (summandAt F z) :=
  iSupIndep_ker_mulVecLin_aeval z _ (pairwise_isCoprime_factorQ F z)

/-- **Lemma 15.** The kernel of `Π_{i∈I} fᵢ(z)` is the sum of the summands indexed by `I`. -/
theorem ker_prod_eq_iSup_summandAt (z : Mat w) (I : Finset (Fin (minpolyFactors F z).length)) :
    LinearMap.ker (aeval z (∏ i ∈ I, factorQ F z i)).mulVecLin = ⨆ i ∈ I, summandAt F z i :=
  ker_mulVecLin_aeval_prod z _ I fun _ _ _ _ hij => pairwise_isCoprime_factorQ F z hij

/-- **Lemma 15 (sums of summands).** The computed basis spans the sum of the summands indexed by
`I`. -/
theorem span_summandSumBasisAt (z : Mat w) (I : Finset (Fin (minpolyFactors F z).length)) :
    span ℚ {x | x ∈ summandSumBasisAt F z I} = ⨆ i ∈ I, summandAt F z i := by
  rw [← ker_prod_eq_iSup_summandAt, summandSumBasisAt, span_kerBasis]
  congr 2
  set L := (List.finRange (minpolyFactors F z).length).filter fun i => decide (i ∈ I) with hL
  have hl : L.Nodup := (List.nodup_finRange _).filter _
  have hset : L.toFinset = I := by
    ext i
    simp [L]
  calc (L.map fun i => evalZ (minpolyFactors F z)[i] z).prod
      = (L.map fun i => aeval z (factorQ F z i)).prod := by
        congr 1
        exact List.map_congr_left fun i _ => by rw [evalZ_eq_aeval]; rfl
    _ = aeval z (L.map (factorQ F z)).prod := by rw [map_list_prod, List.map_map]; rfl
    _ = aeval z (∏ i ∈ L.toFinset, factorQ F z i) := by rw [List.prod_toFinset _ hl]
    _ = aeval z (∏ i ∈ I, factorQ F z i) := by rw [hset]

/-- **Lemma 15 (invariance).** The summands are invariant under every matrix commuting with
`z`, in particular under `ℚ[gens]` when `z` is central. -/
theorem mulVec_mem_summandAt {z a : Mat w} (hza : a * z = z * a)
    (i : Fin (minpolyFactors F z).length) {v : Vec w} (hv : v ∈ summandAt F z i) :
    a *ᵥ v ∈ summandAt F z i :=
  mulVec_mem_ker_aeval hza _ hv

/-- The summands are nonzero. -/
theorem summandAt_ne_bot (z : Mat w) (i : Fin (minpolyFactors F z).length) :
    summandAt F z i ≠ ⊥ :=
  ker_aeval_ne_bot (natDegree_factorQ F z i) (factorQ_dvd_minpoly F z i)

/-- **Lemma 15 (decomposition).** If `z` lies in a subalgebra without nonzero nilpotents, the
summands span `ℚ^w`. -/
theorem iSup_summandAt_eq_top {z : Mat w} {Z : Subalgebra ℚ (Mat w)} (hzZ : z ∈ Z)
    (hred : ∀ x ∈ Z, IsNilpotent x → x = 0) : ⨆ i, summandAt F z i = ⊤ := by
  have h := ker_prod_eq_iSup_summandAt F z Finset.univ
  rw [aeval_prod_factorQ_eq_zero F hzZ hred] at h
  simp only [Finset.mem_univ, iSup_pos] at h
  rw [← h]
  ext v
  simp

/-- **Lemma 15 (decomposition).** If `z` lies in a subalgebra without nonzero nilpotents, the
summands form a direct-sum decomposition of `ℚ^w`. -/
theorem isInternal_summandAt {z : Mat w} {Z : Subalgebra ℚ (Mat w)} (hzZ : z ∈ Z)
    (hred : ∀ x ∈ Z, IsNilpotent x → x = 0) : DirectSum.IsInternal (summandAt F z) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_summandAt F z, iSup_summandAt_eq_top F hzZ hred⟩

end Summands

/-! ### A generator of the center -/

section Embeddings


/-- A finite-dimensional reduced commutative `ℚ`-algebra of dimension `e` has (at least) `e`
distinct `ℚ`-algebra maps to `ℂ`: it is a finite product of number fields. -/
theorem exists_injective_algHom_complex (Z : Type*) [CommRing Z] [Algebra ℚ Z] [IsReduced Z]
    [FiniteDimensional ℚ Z] :
    ∃ σ : Fin (finrank ℚ Z) → (Z →ₐ[ℚ] ℂ), Function.Injective σ := by
  have : IsArtinianRing Z := IsArtinianRing.of_finite ℚ Z
  let : Fintype (MaximalSpectrum Z) := Fintype.ofFinite _
  let : ∀ I : MaximalSpectrum Z, Field (Z ⧸ I.asIdeal) := fun I =>
    Ideal.Quotient.field I.asIdeal
  have : ∀ I : MaximalSpectrum Z, FiniteDimensional ℚ (Z ⧸ I.asIdeal) := fun I =>
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℚ I.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  have : ∀ I : MaximalSpectrum Z, Algebra.IsSeparable ℚ (Z ⧸ I.asIdeal) := fun I =>
    Algebra.IsSeparable.of_integral ℚ _
  -- the embeddings of the factors
  let Φ : (Σ I : MaximalSpectrum Z, (Z ⧸ I.asIdeal) →ₐ[ℚ] ℂ) → (Z →ₐ[ℚ] ℂ) := fun p =>
    p.2.comp (Ideal.Quotient.mkₐ ℚ p.1.asIdeal)
  have hΦ : Function.Injective Φ := by
    rintro ⟨I, φ⟩ ⟨J, ψ⟩ h
    have hker : ∀ (K : MaximalSpectrum Z) (χ : (Z ⧸ K.asIdeal) →ₐ[ℚ] ℂ),
        RingHom.ker (χ.comp (Ideal.Quotient.mkₐ ℚ K.asIdeal)) = K.asIdeal := by
      intro K χ
      ext x
      simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply,
        Ideal.Quotient.mkₐ_eq_mk]
      rw [map_eq_zero_iff χ χ.toRingHom.injective, Ideal.Quotient.eq_zero_iff_mem]
    have hIJ : I = J := by
      apply MaximalSpectrum.ext
      rw [← hker I φ, ← hker J ψ]
      exact congrArg (fun f : Z →ₐ[ℚ] ℂ => RingHom.ker f) h
    subst hIJ
    have : φ = ψ := by
      ext x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact DFunLike.congr_fun h y
    rw [this]
  -- counting
  have hcard : Nat.card (Σ I : MaximalSpectrum Z, (Z ⧸ I.asIdeal) →ₐ[ℚ] ℂ) = finrank ℚ Z := by
    rw [Nat.card_sigma]
    have h1 : ∀ I : MaximalSpectrum Z, Nat.card ((Z ⧸ I.asIdeal) →ₐ[ℚ] ℂ) =
        finrank ℚ (Z ⧸ I.asIdeal) := fun I => by
      rw [Nat.card_eq_fintype_card]
      exact AlgHom.card ℚ (Z ⧸ I.asIdeal) ℂ
    simp_rw [h1]
    rw [((IsArtinianRing.equivPi Z).restrictScalars ℚ).toLinearEquiv.finrank_eq,
      Module.finrank_pi_fintype]
  have : Finite (Σ I : MaximalSpectrum Z, (Z ⧸ I.asIdeal) →ₐ[ℚ] ℂ) := inferInstance
  let e := (finCongr hcard.symm).trans
    (Finite.equivFin (Σ I : MaximalSpectrum Z, (Z ⧸ I.asIdeal) →ₐ[ℚ] ℂ)).symm
  exact ⟨Φ ∘ e, hΦ.comp e.injective⟩

private theorem coeff_sum_fin_C_mul_X_pow {R : Type*} [Semiring R] {n : ℕ} (c : Fin n → R)
    (k : Fin n) :
    (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).coeff k = c k := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    split_ifs with h
    · exact absurd (Fin.ext h.symm) hb
    · rfl
  · simp

/-- The bound `(e − 1) · C(e, 2)` of the search for a separating element (Lemma 15). -/
def sepBound (e : ℕ) : ℕ := (e - 1) * e.choose 2

/-- **Lemma 15 (separating element).** In a reduced commutative finite-dimensional `ℚ`-algebra
with basis `b₀, …, b_{e-1}`, some `z_u = Σⱼ uʲ bⱼ` with `u ≤ (e − 1)·C(e, 2)` has a minimal
polynomial of degree `e`: distinct embeddings into `ℂ` differ on some `bⱼ`, so each pair
excludes at most `e − 1` values of `u`. -/
theorem exists_sep_natDegree_eq {Z : Type*} [CommRing Z] [Algebra ℚ Z] [IsReduced Z]
    [FiniteDimensional ℚ Z] {e : ℕ} (b : Fin e → Z) (hb : LinearIndependent ℚ b)
    (hbs : Submodule.span ℚ (Set.range b) = ⊤) :
    ∃ u ≤ sepBound e, (minpoly ℚ (∑ j : Fin e, ((u : ℚ) ^ (j : ℕ)) • b j)).natDegree = e := by
  classical
  have hfr : finrank ℚ Z = e := by
    have := finrank_span_eq_card hb
    rw [hbs, finrank_top, Fintype.card_fin] at this
    exact this
  obtain ⟨σ, hσ⟩ := exists_injective_algHom_complex Z
  let τ : Fin e → (Z →ₐ[ℚ] ℂ) := σ ∘ Fin.cast hfr.symm
  have hτ : Function.Injective τ := hσ.comp (Fin.cast_injective _)
  let zu : ℕ → Z := fun u => ∑ j : Fin e, ((u : ℚ) ^ (j : ℕ)) • b j
  -- the difference polynomials
  let P : Fin e → Fin e → ℂ[X] := fun i j =>
    ∑ k : Fin e, C (τ i (b k) - τ j (b k)) * X ^ (k : ℕ)
  have hPeval : ∀ i j (u : ℕ), (P i j).eval (u : ℂ) = τ i (zu u) - τ j (zu u) := by
    intro i j u
    simp only [P, zu, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum, map_smul,
      ← Finset.sum_sub_distrib, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hPne : ∀ i j, i ≠ j → P i j ≠ 0 := by
    intro i j hij hP
    apply hij
    apply hτ
    apply AlgHom.toLinearMap_injective
    apply LinearMap.ext_on_range hbs
    intro k
    have := congrArg (fun p => p.coeff k) hP
    simp only [P, coeff_sum_fin_C_mul_X_pow, coeff_zero] at this
    exact sub_eq_zero.1 this
  have hPdeg : ∀ i j, i ≠ j → (P i j).natDegree ≤ e - 1 := by
    intro i j hij
    have h := degree_sum_fin_lt fun k : Fin e => τ i (b k) - τ j (b k)
    have := (natDegree_lt_iff_degree_lt (hPne i j hij)).2 h
    omega
  let N := sepBound e + 1
  have hroots : ∀ i j, i ≠ j →
      ((Finset.range N).filter fun u => τ i (zu u) = τ j (zu u)).card ≤ e - 1 := by
    intro i j hij
    have hsub : (((Finset.range N).filter fun u => τ i (zu u) = τ j (zu u)).image
        (Nat.cast : ℕ → ℂ)).val ⊆ (P i j).roots := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 ha)
      rw [mem_roots (hPne i j hij), IsRoot.def, hPeval, sub_eq_zero]
      exact (Finset.mem_filter.1 hu).2
    have := card_le_degree_of_subset_roots hsub
    rw [Finset.card_image_of_injective _ Nat.cast_injective] at this
    exact this.trans (hPdeg i j hij)
  -- the union bound over pairs
  let badS : Finset (Fin e) → Finset ℕ := fun S =>
    (Finset.range N).filter fun u => ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ τ i (zu u) = τ j (zu u)
  let bad := (Finset.range N).filter fun u => ∃ i j, i ≠ j ∧ τ i (zu u) = τ j (zu u)
  have hbad_sub : bad ⊆ (Finset.powersetCard 2 (Finset.univ : Finset (Fin e))).biUnion badS := by
    intro u hu
    obtain ⟨hur, i, j, hij, heq⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_biUnion.2 ⟨{i, j}, ?_, ?_⟩
    · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Finset.card_pair hij⟩
    · exact Finset.mem_filter.2 ⟨hur, i, Finset.mem_insert_self _ _, j,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hij, heq⟩
  have hS : ∀ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin e)), (badS S).card ≤ e - 1 := by
    intro S hS
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hS).2
    refine le_trans (Finset.card_le_card ?_) (hroots i j hij)
    intro u hu
    obtain ⟨hur, i', hi', j', hj', hij', heq⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_filter.2 ⟨hur, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact absurd rfl hij'
    · exact heq
    · exact heq.symm
    · exact absurd rfl hij'
  have hcard_bad : bad.card ≤ sepBound e := by
    refine (Finset.card_le_card hbad_sub).trans
      ((Finset.card_biUnion_le_card_mul _ _ _ hS).trans ?_)
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, sepBound, mul_comm]
  obtain ⟨u, hu, hubad⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := bad)
    (t := Finset.range N) (by rw [Finset.card_range]; omega)
  have hsep : ∀ i j, i ≠ j → τ i (zu u) ≠ τ j (zu u) := fun i j hij heq =>
    hubad (Finset.mem_filter.2 ⟨hu, i, j, hij, heq⟩)
  refine ⟨u, Nat.lt_succ_iff.1 (Finset.mem_range.1 hu), ?_⟩
  apply le_antisymm
  · exact (minpoly.natDegree_le _).trans hfr.le
  · have hint : IsIntegral ℚ (zu u) := Algebra.IsIntegral.isIntegral _
    have hp0 : (minpoly ℚ (zu u)).map (algebraMap ℚ ℂ) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero hint)
    have hR : (Finset.univ.image fun i => τ i (zu u)).card = e := by
      rw [Finset.card_image_of_injective _
        (fun i j h => by_contra fun hij => hsep i j hij h), Finset.card_univ, Fintype.card_fin]
    have hsub : (Finset.univ.image fun i => τ i (zu u)).val ⊆
        ((minpoly ℚ (zu u)).map (algebraMap ℚ ℂ)).roots := by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 ha)
      rw [mem_roots hp0, IsRoot.def, eval_map_algebraMap, Polynomial.aeval_algHom_apply,
        minpoly.aeval, map_zero]
    have := card_le_degree_of_subset_roots hsub
    rwa [hR, natDegree_map] at this


/-- `exists_sep_natDegree_eq`, transported along an injective algebra map. -/
theorem exists_sep_natDegree_eq_of_injective {Z B : Type*} [CommRing Z] [Algebra ℚ Z]
    [IsReduced Z] [FiniteDimensional ℚ Z] [Ring B] [Algebra ℚ B] (ι : Z →ₐ[ℚ] B)
    (hι : Function.Injective ι) {e : ℕ} (b : Fin e → Z) (hb : LinearIndependent ℚ b)
    (hbs : Submodule.span ℚ (Set.range b) = ⊤) :
    ∃ u ≤ sepBound e, (minpoly ℚ (∑ j : Fin e, ((u : ℚ) ^ (j : ℕ)) • ι (b j))).natDegree = e := by
  obtain ⟨u, hu, hdeg⟩ := exists_sep_natDegree_eq b hb hbs
  refine ⟨u, hu, ?_⟩
  have h : ∑ j : Fin e, ((u : ℚ) ^ (j : ℕ)) • ι (b j) =
      ι (∑ j : Fin e, ((u : ℚ) ^ (j : ℕ)) • b j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_smul ι _ _).symm
  rw [h, minpoly.algHom_eq ι hι, hdeg]

end Embeddings

section CenterGen

variable {w : ℕ}

/-- `z_u = Σⱼ uʲ bⱼ` for a list `b` of matrices. -/
def sepElem (bs : List (Mat w)) (u : ℕ) : Mat w :=
  ∑ j : Fin bs.length, ((u : ℚ) ^ (j : ℕ)) • bs.get j

/-- **Lemma 15 (generator search).** The least `u ≤ (e − 1)·C(e, 2)` such that `z_u` has a
minimal polynomial of degree `e = dim Z(ℚ[gens])` (`none` if there is none). -/
def centerGenIdx (gens : List (Mat w)) : Option ℕ :=
  (List.range (sepBound (centerBasis gens).length + 1)).find? fun u =>
    (minpolyCoeffs (sepElem (centerBasis gens) u)).length == (centerBasis gens).length + 1

/-- **Lemma 15.** The element `z_u` of the center found by the search (with `u = 0` if the
search fails, which it does not when the center is reduced). -/
def centerGen (gens : List (Mat w)) : Mat w :=
  sepElem (centerBasis gens) ((centerGenIdx gens).getD 0)

/-- The candidates `z_u` lie in the center. -/
theorem sepElem_mem_centerSub (gens : List (Mat w)) (u : ℕ) :
    sepElem (centerBasis gens) u ∈ centerSub gens :=
  Subalgebra.sum_mem _ fun _ _ =>
    Subalgebra.smul_mem _ (mem_centerSub_of_mem_centerBasis (List.get_mem _ _)) _

/-- The generator lies in the center. -/
theorem centerGen_mem_centerSub (gens : List (Mat w)) : centerGen gens ∈ centerSub gens :=
  sepElem_mem_centerSub _ _

/-- The inclusion of Mathlib's center of `ℚ[gens]` into the matrices. -/
def centerIncl (gens : List (Mat w)) : Subalgebra.center ℚ (genAlg gens) →ₐ[ℚ] Mat w :=
  (genAlg gens).val.comp (Subalgebra.center ℚ (genAlg gens)).val

/-- The inclusion of the center is injective. -/
theorem centerIncl_injective (gens : List (Mat w)) : Function.Injective (centerIncl gens) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

/-- The inclusion of the center lands in `centerSub gens`. -/
theorem centerIncl_mem (gens : List (Mat w)) (y : Subalgebra.center ℚ (genAlg gens)) :
    centerIncl gens y ∈ centerSub gens := by
  rw [centerSub_eq_map_center]
  exact ⟨y.1, y.2, rfl⟩

/-- Every element of `centerSub gens` comes from Mathlib's center. -/
theorem exists_centerIncl_eq {gens : List (Mat w)} {x : Mat w} (hx : x ∈ centerSub gens) :
    ∃ y, centerIncl gens y = x := by
  rw [centerSub_eq_map_center] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨⟨y, hy⟩, rfl⟩

/-- **Lemma 15 (separating element).** If the center of `ℚ[gens]` is reduced, some
`u ≤ (e − 1)·C(e, 2)` gives `deg minpoly(z_u) = e`. -/
theorem exists_sepElem_natDegree (gens : List (Mat w))
    (hred : IsReduced (Subalgebra.center ℚ (genAlg gens))) :
    ∃ u ≤ sepBound (centerBasis gens).length,
      (minpoly ℚ (sepElem (centerBasis gens) u)).natDegree = (centerBasis gens).length := by
  have hmem : ∀ j : Fin (centerBasis gens).length,
      ∃ y, centerIncl gens y = (centerBasis gens).get j := fun j =>
    exists_centerIncl_eq (mem_centerSub_of_mem_centerBasis (List.get_mem _ _))
  choose b hb using hmem
  have hli : LinearIndependent ℚ b := by
    apply LinearIndependent.of_comp (centerIncl gens).toLinearMap
    have : (centerIncl gens).toLinearMap ∘ b = (centerBasis gens).get := funext hb
    rw [this]
    exact linearIndependent_centerBasis gens
  have hspan : span ℚ (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy := centerIncl_mem gens y
    rw [← Subalgebra.mem_toSubmodule, ← span_centerBasis, ← Set.range_list_get] at hy
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℚ).1 hy
    have hyc : y = ∑ j, c j • b j := centerIncl_injective gens (by
      rw [map_sum, ← hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show centerIncl gens (c j • b j) = c j • centerIncl gens (b j) from
        (centerIncl gens).toLinearMap.map_smul _ _, hb])
    rw [hyc]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
  have hfd : FiniteDimensional ℚ (Subalgebra.center ℚ (genAlg gens)) := by
    infer_instance
  have h2 := @exists_sep_natDegree_eq_of_injective (Subalgebra.center ℚ (genAlg gens)) (Mat w)
    _ _ hred hfd _ _ (centerIncl gens) (centerIncl_injective gens) _ b hli hspan
  obtain ⟨u, hu, hdeg⟩ := h2
  refine ⟨u, hu, ?_⟩
  have hz : sepElem (centerBasis gens) u =
      ∑ j : Fin (centerBasis gens).length, ((u : ℚ) ^ (j : ℕ)) • centerIncl gens (b j) := by
    rw [sepElem]
    exact Finset.sum_congr rfl fun j _ => by rw [hb]
  rw [hz, hdeg]

/-- **Lemma 15 (generator search).** If the center is reduced, the search succeeds within
`u ≤ (e − 1)·C(e, 2)` and finds `z_u` with `deg minpoly(z_u) = e`. -/
theorem centerGenIdx_spec (gens : List (Mat w))
    (hred : IsReduced (Subalgebra.center ℚ (genAlg gens))) :
    ∃ u, centerGenIdx gens = some u ∧ u ≤ sepBound (centerBasis gens).length ∧
      (minpoly ℚ (sepElem (centerBasis gens) u)).natDegree = (centerBasis gens).length := by
  unfold centerGenIdx
  rcases h : (List.range (sepBound (centerBasis gens).length + 1)).find? (fun u =>
      (minpolyCoeffs (sepElem (centerBasis gens) u)).length == (centerBasis gens).length + 1)
    with _ | u
  · exfalso
    obtain ⟨u, hu, hdeg⟩ := exists_sepElem_natDegree gens hred
    rw [List.find?_eq_none] at h
    apply h u (List.mem_range.2 (Nat.lt_succ_of_le hu))
    rw [length_minpolyCoeffs, hdeg]
    simp
  · rw [List.find?_range_eq_some] at h
    obtain ⟨h1, h2, -⟩ := h
    refine ⟨u, rfl, Nat.lt_succ_iff.1 (List.mem_range.1 h2), ?_⟩
    rw [beq_iff_eq, length_minpolyCoeffs] at h1
    omega

/-- **Lemma 15.** If the center is reduced, `deg minpoly(centerGen gens) = dim Z(ℚ[gens])`. -/
theorem natDegree_minpoly_centerGen (gens : List (Mat w))
    (hred : IsReduced (Subalgebra.center ℚ (genAlg gens))) :
    (minpoly ℚ (centerGen gens)).natDegree = (centerBasis gens).length := by
  obtain ⟨u, hu, -, hdeg⟩ := centerGenIdx_spec gens hred
  rw [centerGen, hu, Option.getD_some]
  exact hdeg

/-- **Lemma 15.** If the center is reduced, `z_u` generates it: `ℚ[z_u] = Z(ℚ[gens])`. -/
theorem adjoin_centerGen (gens : List (Mat w))
    (hred : IsReduced (Subalgebra.center ℚ (genAlg gens))) :
    Algebra.adjoin ℚ {centerGen gens} = centerSub gens := by
  apply le_antisymm
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (centerGen_mem_centerSub gens))
  · have hdeg := natDegree_minpoly_centerGen gens hred
    have hli := linearIndependent_pow (K := ℚ) (centerGen gens)
    have hS : span ℚ (Set.range fun i : Fin (minpoly ℚ (centerGen gens)).natDegree =>
        centerGen gens ^ (i : ℕ)) ≤ Subalgebra.toSubmodule (centerSub gens) :=
      span_le.2 (by
        rintro _ ⟨i, rfl⟩
        exact Subalgebra.pow_mem _ (centerGen_mem_centerSub gens) _)
    have hfr : finrank ℚ (Subalgebra.toSubmodule (centerSub gens)) ≤
        finrank ℚ (span ℚ (Set.range fun i : Fin (minpoly ℚ (centerGen gens)).natDegree =>
          centerGen gens ^ (i : ℕ))) := by
      rw [finrank_centerSub, finrank_span_eq_card hli, Fintype.card_fin, hdeg]
    have heq := Submodule.eq_of_le_of_finrank_le hS hfr
    intro x hx
    have hx' : x ∈ span ℚ (Set.range fun i : Fin (minpoly ℚ (centerGen gens)).natDegree =>
        centerGen gens ^ (i : ℕ)) := by
      rw [heq]
      exact hx
    have hle : span ℚ (Set.range fun i : Fin (minpoly ℚ (centerGen gens)).natDegree =>
        centerGen gens ^ (i : ℕ)) ≤
          Subalgebra.toSubmodule (Algebra.adjoin ℚ {centerGen gens}) :=
      span_le.2 (by
        rintro _ ⟨i, rfl⟩
        exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _)
    exact hle hx'

end CenterGen

/-! ### Central idempotents -/

section Idempotents

variable {w : ℕ}

private theorem mat_eq_of_mulVec {A B : Mat w} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective
    (LinearMap.ext fun v => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

/-- A primitive idempotent of a subalgebra `Z` of matrices: a nonzero idempotent of `Z` above
no idempotent of `Z` other than `0` and itself. -/
def IsPrimitiveIdempotentIn (Z : Subalgebra ℚ (Mat w)) (e : Mat w) : Prop :=
  e ∈ Z ∧ IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ e' ∈ Z, IsIdempotentElem e' → e' * e = e' → e' = 0 ∨ e' = e

/-- The idempotents of a coprime factorization: `Eᵢ = (cᵢ qᵢ)(z)` with `qᵢ = Π_{j ≠ i} pⱼ` and
`aᵢ pᵢ + cᵢ qᵢ = 1` act as the identity on `ker pᵢ(z)`, vanish on the other kernels, and map
into `ker pᵢ(z)`. -/
theorem exists_idempotents {ι : Type*} [Fintype ι] [DecidableEq ι] (z : Mat w) (p : ι → ℚ[X])
    (hp : Pairwise fun i j => IsCoprime (p i) (p j)) (hprod : aeval z (∏ i, p i) = 0) :
    ∃ E : ι → Mat w, (∀ i, E i ∈ Algebra.adjoin ℚ {z}) ∧
      (∀ i, ∀ v ∈ LinearMap.ker (aeval z (p i)).mulVecLin, E i *ᵥ v = v) ∧
      (∀ i j, i ≠ j → ∀ v ∈ LinearMap.ker (aeval z (p j)).mulVecLin, E i *ᵥ v = 0) ∧
      (∀ i x, E i *ᵥ x ∈ LinearMap.ker (aeval z (p i)).mulVecLin) := by
  have hcop : ∀ i, IsCoprime (p i) (∏ j ∈ Finset.univ.erase i, p j) := fun i =>
    IsCoprime.prod_right fun j hj => hp (Finset.ne_of_mem_erase hj).symm
  choose a c hac using hcop
  refine ⟨fun i => aeval z (c i * ∏ j ∈ Finset.univ.erase i, p j),
    fun i => aeval_mem_of_mem (Algebra.self_mem_adjoin_singleton ℚ z) _, ?_, ?_, ?_⟩
  · intro i v hv
    dsimp only
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have h1 : c i * ∏ j ∈ Finset.univ.erase i, p j = 1 - a i * p i := by
      rw [← hac i]
      ring
    rw [h1, map_sub, map_one, map_mul, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, sub_zero]
  · intro i j hij v hv
    dsimp only
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    obtain ⟨r, hr⟩ : p j ∣ ∏ k ∈ Finset.univ.erase i, p k :=
      Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩)
    have h1 : c i * ∏ k ∈ Finset.univ.erase i, p k = (c i * r) * p j := by
      rw [hr]
      ring
    rw [h1, map_mul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  · intro i x
    dsimp only
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul]
    have h1 : p i * (c i * ∏ j ∈ Finset.univ.erase i, p j) = c i * ∏ j, p j := by
      rw [← Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i)]
      ring
    rw [h1, map_mul, hprod, mul_zero, Matrix.zero_mulVec]

/-- **Lemma 15 (central idempotent decomposition).** Let `z` generate a subalgebra `Z`, and let
`pᵢ` be pairwise coprime irreducible factors of the minimal polynomial of `z` whose product
annihilates `z`. Then the kernels `ker pᵢ(z)` are exactly the images `e ℚ^w` of the primitive
idempotents `e` of `Z`. -/
theorem range_ker_eq_primitive {ι : Type*} [Fintype ι] [DecidableEq ι] {z : Mat w}
    {Z : Subalgebra ℚ (Mat w)} (hZ : Algebra.adjoin ℚ {z} = Z) {p : ι → ℚ[X]}
    (hirr : ∀ i, Irreducible (p i)) (hp : Pairwise fun i j => IsCoprime (p i) (p j))
    (hprod : aeval z (∏ i, p i) = 0) (hdvd : ∀ i, p i ∣ minpoly ℚ z) :
    Set.range (fun i => LinearMap.ker (aeval z (p i)).mulVecLin) =
      {U | ∃ e, IsPrimitiveIdempotentIn Z e ∧ U = LinearMap.range e.mulVecLin} := by
  obtain ⟨E, hEmem, hEid, hEzero, hEmaps⟩ := exists_idempotents z p hp hprod
  have hEZ : ∀ i, E i ∈ Z := fun i => hZ ▸ hEmem i
  have hrange : ∀ i, LinearMap.range (E i).mulVecLin = LinearMap.ker (aeval z (p i)).mulVecLin := by
    intro i
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact hEmaps i x
    · intro hv
      exact ⟨v, hEid i v hv⟩
  have hidem : ∀ i, IsIdempotentElem (E i) := fun i =>
    mat_eq_of_mulVec fun v => by rw [← Matrix.mulVec_mulVec]; exact hEid i _ (hEmaps i v)
  have hne : ∀ i, E i ≠ 0 := by
    intro i h
    apply ker_aeval_ne_bot (hirr i).natDegree_pos (hdvd i)
    rw [← hrange i, h]
    ext v
    simp
  have hZcomm : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x := by
    rw [← hZ]
    intro x hx y hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx hy
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    rw [← map_mul, mul_comm, map_mul]
  have hact0 : ∀ i (s : ℚ[X]), p i ∣ s →
      ∀ v ∈ LinearMap.ker (aeval z (p i)).mulVecLin, aeval z s *ᵥ v = 0 := by
    intro i s hs v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    obtain ⟨t, rfl⟩ := hs
    rw [mul_comm, map_mul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hprim : ∀ i, IsPrimitiveIdempotentIn Z (E i) := by
    intro i
    refine ⟨hEZ i, hidem i, hne i, fun e' he' hidem' hle => ?_⟩
    rw [← hZ, Algebra.adjoin_singleton_eq_range_aeval] at he'
    obtain ⟨r, hr⟩ := he'
    have hr' : aeval z r = e' := hr
    subst hr'
    have hmin : minpoly ℚ z ∣ r * (r - 1) := minpoly.dvd ℚ z (by
      rw [map_mul, map_sub, map_one, mul_sub, mul_one, hidem'.eq, sub_self])
    rcases (hirr i).prime.dvd_or_dvd ((hdvd i).trans hmin) with h | h
    · left
      refine mat_eq_of_mulVec fun x => ?_
      rw [← hle, ← Matrix.mulVec_mulVec, hact0 i r h _ (hEmaps i x), Matrix.zero_mulVec]
    · right
      refine mat_eq_of_mulVec fun x => ?_
      have h1 : aeval z r = 1 + aeval z (r - 1) := by rw [map_sub, map_one]; abel
      rw [← hle, ← Matrix.mulVec_mulVec, h1, Matrix.add_mulVec, Matrix.one_mulVec,
        hact0 i (r - 1) h _ (hEmaps i x), add_zero]
  have hsum : ∑ i, E i = 1 := by
    refine mat_eq_of_mulVec fun v => ?_
    have htop : (⨆ i, LinearMap.ker (aeval z (p i)).mulVecLin) = ⊤ := by
      have h := ker_mulVecLin_aeval_prod z p Finset.univ fun i _ j _ hij => hp hij
      rw [hprod] at h
      simp only [Finset.mem_univ, iSup_pos] at h
      rw [← h]
      ext x
      simp
    have hv : v ∈ ⨆ i, LinearMap.ker (aeval z (p i)).mulVecLin := htop ▸ Submodule.mem_top
    rw [Matrix.one_mulVec]
    refine Submodule.iSup_induction (fun i => LinearMap.ker (aeval z (p i)).mulVecLin)
      (motive := fun v => (∑ i, E i) *ᵥ v = v) hv ?_ ?_ ?_
    · intro j x hx
      rw [Matrix.sum_mulVec, Finset.sum_eq_single j (fun i _ hij => hEzero i j hij x hx)
        (by simp), hEid j x hx]
    · rw [Matrix.mulVec_zero]
    · intro x y hx hy
      rw [Matrix.mulVec_add, hx, hy]
  have hall : ∀ e, IsPrimitiveIdempotentIn Z e → ∃ i, e = E i := by
    rintro e ⟨heZ, hidem_e, hne_e, hprim_e⟩
    by_contra hnone
    have hzero : ∀ i, e * E i = 0 := by
      intro i
      have hc := hZcomm e heZ (E i) (hEZ i)
      have hidem_ei : IsIdempotentElem (e * E i) := by
        unfold IsIdempotentElem
        calc e * E i * (e * E i) = e * (E i * e) * E i := by simp only [mul_assoc]
          _ = e * (e * E i) * E i := by rw [hc]
          _ = (e * e) * (E i * E i) := by simp only [mul_assoc]
          _ = e * E i := by rw [hidem_e.eq, (hidem i).eq]
      have hle1 : e * E i * e = e * E i := by
        rw [mul_assoc, ← hc, ← mul_assoc, hidem_e.eq]
      have hle2 : e * E i * E i = e * E i := by rw [mul_assoc, (hidem i).eq]
      rcases hprim_e (e * E i) (Z.mul_mem heZ (hEZ i)) hidem_ei hle1 with h | h
      · exact h
      · rcases (hprim i).2.2.2 (e * E i) (Z.mul_mem heZ (hEZ i)) hidem_ei hle2 with h' | h'
        · exact h'
        · exact absurd (h.symm.trans h') fun h'' => hnone ⟨i, h''⟩
    apply hne_e
    calc e = e * ∑ i, E i := by rw [hsum, mul_one]
      _ = ∑ i, e * E i := Finset.mul_sum _ _ _
      _ = 0 := Finset.sum_eq_zero fun i _ => hzero i
  ext U
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨E i, hprim i, (hrange i).symm⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨i, rfl⟩ := hall e he
    exact ⟨i, (hrange i).symm⟩

/-- Conjugation `x ↦ g x g⁻¹` by an invertible matrix. -/
def conjBy (g : (Mat w)ˣ) (x : Mat w) : Mat w := (g : Mat w) * x * ((g⁻¹ : (Mat w)ˣ) : Mat w)

/-- Conjugation is multiplicative. -/
theorem conjBy_mul (g : (Mat w)ˣ) (x y : Mat w) :
    conjBy g x * conjBy g y = conjBy g (x * y) := by
  simp only [conjBy, mul_assoc, Units.inv_mul_cancel_left]

/-- Conjugation by `g⁻¹` undoes conjugation by `g`. -/
theorem conjBy_inv_conjBy (g : (Mat w)ˣ) (x : Mat w) : conjBy g⁻¹ (conjBy g x) = x := by
  simp only [conjBy, inv_inv, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]

/-- Conjugation by `g` undoes conjugation by `g⁻¹`. -/
theorem conjBy_conjBy_inv (g : (Mat w)ˣ) (x : Mat w) : conjBy g (conjBy g⁻¹ x) = x := by
  simpa only [inv_inv] using conjBy_inv_conjBy g⁻¹ x

/-- Conjugation fixes `0`. -/
theorem conjBy_zero (g : (Mat w)ˣ) : conjBy g 0 = 0 := by
  simp only [conjBy, mul_zero, zero_mul]

/-- The action of a conjugate on vectors. -/
theorem conjBy_mulVec (g : (Mat w)ˣ) (x : Mat w) (v : Vec w) :
    conjBy g x *ᵥ v = (g : Mat w) *ᵥ (x *ᵥ (((g⁻¹ : (Mat w)ˣ) : Mat w) *ᵥ v)) := by
  simp only [conjBy, Matrix.mulVec_mulVec, mul_assoc]

/-- If `g` normalizes a set, so does `g⁻¹`. -/
theorem conjBy_inv_mem_iff {Z : Set (Mat w)} (g : (Mat w)ˣ)
    (hg : ∀ x, conjBy g x ∈ Z ↔ x ∈ Z) (x : Mat w) : conjBy g⁻¹ x ∈ Z ↔ x ∈ Z := by
  rw [← hg, conjBy_conjBy_inv]

/-- Conjugation by a unit normalizing `Z` preserves primitive idempotents of `Z`. -/
theorem isPrimitiveIdempotentIn_conjBy {Z : Subalgebra ℚ (Mat w)} (g : (Mat w)ˣ)
    (hg : ∀ x, conjBy g x ∈ Z ↔ x ∈ Z) {e : Mat w} (he : IsPrimitiveIdempotentIn Z e) :
    IsPrimitiveIdempotentIn Z (conjBy g e) := by
  obtain ⟨heZ, hidem, hne, hprim⟩ := he
  refine ⟨(hg e).2 heZ, ?_, ?_, ?_⟩
  · unfold IsIdempotentElem
    rw [conjBy_mul, hidem.eq]
  · intro h
    apply hne
    rw [← conjBy_inv_conjBy g e, h, conjBy_zero]
  · intro e' he' hidem' hle
    have hf : conjBy g⁻¹ e' ∈ Z := (conjBy_inv_mem_iff g hg e').2 he'
    have hidemf : IsIdempotentElem (conjBy g⁻¹ e') := by
      unfold IsIdempotentElem
      rw [conjBy_mul, hidem'.eq]
    have hlef : conjBy g⁻¹ e' * e = conjBy g⁻¹ e' := by
      rw [← conjBy_inv_conjBy g e, conjBy_mul, hle]
    rcases hprim _ hf hidemf hlef with h | h
    · left
      rw [← conjBy_conjBy_inv g e', h, conjBy_zero]
    · right
      rw [← conjBy_conjBy_inv g e', h]

/-- The image of a conjugate is the transported image. -/
theorem range_conjBy (g : (Mat w)ˣ) (e : Mat w) :
    LinearMap.range (conjBy g e).mulVecLin =
      (LinearMap.range e.mulVecLin).map (g : Mat w).mulVecLin := by
  ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_map]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e *ᵥ (((g⁻¹ : (Mat w)ˣ) : Mat w) *ᵥ x), ⟨_, rfl⟩, (conjBy_mulVec g e x).symm⟩
  · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
    refine ⟨(g : Mat w) *ᵥ x, ?_⟩
    rw [conjBy_mulVec, Matrix.mulVec_mulVec x (((g⁻¹ : (Mat w)ˣ) : Mat w)) (g : Mat w),
      Units.inv_mul, Matrix.one_mulVec]

/-- **Lemma 15 (invariance under the normalizer).** If an invertible `g` normalizes `Z`, then
`g` permutes the images of the primitive idempotents of `Z`. -/
theorem image_map_primitive {Z : Subalgebra ℚ (Mat w)} (g : (Mat w)ˣ)
    (hg : ∀ x, conjBy g x ∈ Z ↔ x ∈ Z) :
    (Submodule.map (g : Mat w).mulVecLin) ''
        {U | ∃ e, IsPrimitiveIdempotentIn Z e ∧ U = LinearMap.range e.mulVecLin} =
      {U | ∃ e, IsPrimitiveIdempotentIn Z e ∧ U = LinearMap.range e.mulVecLin} := by
  ext U
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨_, isPrimitiveIdempotentIn_conjBy g hg he, (range_conjBy g e).symm⟩
  · rintro ⟨e, he, rfl⟩
    have he' := isPrimitiveIdempotentIn_conjBy g⁻¹ (conjBy_inv_mem_iff g hg) he
    refine ⟨_, ⟨_, he', rfl⟩, ?_⟩
    rw [← range_conjBy, conjBy_conjBy_inv]

end Idempotents

/-! ### Semisimplicity -/

section Semisimple

/-- The center of a semisimple ring is reduced. -/
theorem isReduced_center_of_isSemisimpleRing (A : Type*) [Ring A] [Algebra ℚ A]
    [IsSemisimpleRing A] : IsReduced (Subalgebra.center ℚ A) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hx
  have hxn : (x : A) ^ n = 0 := by
    have := congrArg Subtype.val hn
    simpa using this
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {(x : A)})
  have he_mem : e ∈ Ideal.span {(x : A)} := by
    rw [hI]
    exact Ideal.subset_span rfl
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 he_mem
  have hcomm : Commute a (x : A) := Subalgebra.mem_center_iff.1 x.2 a
  have he0 : e = 0 := by
    rcases n with _ | m
    · rw [pow_zero] at hxn
      rw [← mul_one e, hxn, mul_zero]
    · rw [← he.pow_succ_eq m, ← ha, hcomm.mul_pow, hxn, mul_zero]
  have hx_mem : (x : A) ∈ Ideal.span {e} := hI ▸ Ideal.subset_span rfl
  rw [he0, Ideal.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at hx_mem
  exact Subtype.ext hx_mem

variable {w : ℕ}

/-- The group generated by the invertible matrices among the generators. -/
def unitClosure (gens : List (Mat w)) : Subgroup (Mat w)ˣ :=
  Subgroup.closure {h | (h : Mat w) ∈ gens}

/-- The representation `ℚ[U] → M_w(ℚ)` of the group algebra of `U = ⟨gens⟩`. -/
noncomputable def groupAlgRep (gens : List (Mat w)) :
    MonoidAlgebra ℚ (unitClosure gens) →ₐ[ℚ] Mat w :=
  MonoidAlgebra.lift ℚ (Mat w) _ ((Units.coeHom (Mat w)).comp (unitClosure gens).subtype)

/-- If the generators lie in a finite group `H` of invertible matrices, the group they generate
is finite. -/
theorem unitClosure_le {gens : List (Mat w)} (H : Subgroup (Mat w)ˣ)
    (hH : ∀ g ∈ gens, ∃ h ∈ H, (h : Mat w) = g) : unitClosure gens ≤ H := by
  refine (Subgroup.closure_le H).2 fun h hh => ?_
  obtain ⟨h', hh'H, hh'⟩ := hH _ hh
  rwa [Units.ext hh'] at hh'H

/-- **Lemma 15 (group algebra).** If the generators lie in a finite group of invertible
matrices, `ℚ[gens]` is the image of the group algebra `ℚ[U]` of the group `U` they generate. -/
theorem range_groupAlgRep {gens : List (Mat w)} (H : Subgroup (Mat w)ˣ) [Finite H]
    (hH : ∀ g ∈ gens, ∃ h ∈ H, (h : Mat w) = g) : (groupAlgRep gens).range = genAlg gens := by
  have hle := unitClosure_le H hH
  have : Finite (unitClosure gens) :=
    Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  have hmem : ∀ h ∈ unitClosure gens, (h : Mat w) ∈ genAlg gens := by
    intro h hh
    induction hh using Subgroup.closure_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | one => rw [Units.val_one]; exact (genAlg gens).one_mem
    | mul x y _ _ hx hy => rw [Units.val_mul]; exact (genAlg gens).mul_mem hx hy
    | inv x hxH hx =>
      have hfin : IsOfFinOrder (⟨x, hxH⟩ : unitClosure gens) := isOfFinOrder_of_finite _
      obtain ⟨n, hn, hxn⟩ := hfin.exists_pow_eq_one
      have hxn' : x ^ n = 1 := by
        have := congrArg Subtype.val hxn
        simpa using this
      have hinv : x⁻¹ = x ^ (n - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hn, hxn']
      rw [hinv, Units.val_pow_eq_pow_val]
      exact (genAlg gens).pow_mem hx _
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    change groupAlgRep gens f ∈ genAlg gens
    induction f using MonoidAlgebra.induction_on with
    | of h =>
      rw [groupAlgRep, MonoidAlgebra.lift_of]
      exact hmem h h.2
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | smul r f hf => rw [map_smul]; exact (genAlg gens).smul_mem hf r
  · refine Algebra.adjoin_le fun g hg => ?_
    obtain ⟨h, -, rfl⟩ := hH g hg
    refine (AlgHom.mem_range _).2
      ⟨MonoidAlgebra.of ℚ _ ⟨h, Subgroup.subset_closure (show (h : Mat w) ∈ gens from hg)⟩, ?_⟩
    rw [groupAlgRep, MonoidAlgebra.lift_of]
    rfl

/-- **Maschke.** If the generators lie in a finite group of invertible matrices, `ℚ[gens]` is a
quotient of the group algebra of the finite group they generate, hence semisimple. -/
theorem isSemisimpleRing_genAlg (gens : List (Mat w)) (H : Subgroup (Mat w)ˣ) [Finite H]
    (hH : ∀ g ∈ gens, ∃ h ∈ H, (h : Mat w) = g) : IsSemisimpleRing (genAlg gens) := by
  have hle := unitClosure_le H hH
  have : Finite (unitClosure gens) :=
    Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  have : NeZero (Nat.card (unitClosure gens) : ℚ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have hrange := range_groupAlgRep H hH
  let ψ : MonoidAlgebra ℚ (unitClosure gens) →ₐ[ℚ] genAlg gens :=
    (groupAlgRep gens).codRestrict (genAlg gens) fun f => hrange ▸ AlgHom.mem_range_self _ f
  have hψ : Function.Surjective ψ := by
    rintro ⟨x, hx⟩
    rw [← hrange] at hx
    obtain ⟨f, hf⟩ := hx
    exact ⟨f, Subtype.ext hf⟩
  exact RingHom.isSemisimpleRing_of_surjective ψ.toRingHom hψ

/-- **Maschke.** If the generators lie in a finite group of invertible matrices, the center of
`ℚ[gens]` is reduced. -/
theorem isReduced_center_genAlg (gens : List (Mat w)) (H : Subgroup (Mat w)ˣ) [Finite H]
    (hH : ∀ g ∈ gens, ∃ h ∈ H, (h : Mat w) = g) :
    IsReduced (Subalgebra.center ℚ (genAlg gens)) :=
  have := isSemisimpleRing_genAlg gens H hH
  isReduced_center_of_isSemisimpleRing _

end Semisimple

/-! ### The isotypic summands of `ℚ[gens]` -/

section Isotypic

variable {w : ℕ} (F : FactorOracle) (gens : List (Mat w))

/-- If `g` normalizes `ℚ[gens]`, it normalizes its center. -/
theorem conjBy_mem_centerSub {gens : List (Mat w)} (g : (Mat w)ˣ)
    (hg : ∀ a, conjBy g a ∈ genAlg gens ↔ a ∈ genAlg gens) {x : Mat w}
    (hx : x ∈ centerSub gens) : conjBy g x ∈ centerSub gens := by
  refine ⟨(hg x).2 hx.1, (Subalgebra.mem_centralizer_iff ℚ).2 fun a ha => ?_⟩
  have ha' : conjBy g⁻¹ a ∈ genAlg gens := (conjBy_inv_mem_iff g hg a).2 ha
  have hc := (Subalgebra.mem_centralizer_iff ℚ).1 hx.2 _ ha'
  rw [← conjBy_conjBy_inv g a, conjBy_mul, conjBy_mul, hc]

/-- If `g` normalizes `ℚ[gens]`, then `g` normalizes its center. -/
theorem conjBy_mem_centerSub_iff {gens : List (Mat w)} (g : (Mat w)ˣ)
    (hg : ∀ a, conjBy g a ∈ genAlg gens ↔ a ∈ genAlg gens) (x : Mat w) :
    conjBy g x ∈ centerSub gens ↔ x ∈ centerSub gens := by
  refine ⟨fun h => ?_, conjBy_mem_centerSub g hg⟩
  have := conjBy_mem_centerSub g⁻¹ (conjBy_inv_mem_iff g hg) h
  rwa [conjBy_inv_conjBy] at this

/-- **Lemma 15.** Bases of the rational isotypic summands of `ℚ^w` for `ℚ[gens]`: the kernels
`ker fᵢ(z_u)` of the irreducible factors `fᵢ` of the minimal polynomial of the generator `z_u`
of the center. -/
def isotypicBases : List (List (Vec w)) := summandBasesAt F (centerGen gens)

/-- The number of isotypic summands. -/
abbrev numSummands : ℕ := (minpolyFactors F (centerGen gens)).length

/-- The `i`-th isotypic summand `ker fᵢ(z_u)`. -/
noncomputable def isotypicSummand (i : Fin (numSummands F gens)) : Submodule ℚ (Vec w) :=
  summandAt F (centerGen gens) i

/-- **Lemma 15.** A basis of the sum of the isotypic summands indexed by `I`, computed as the
kernel of `Π_{i∈I} fᵢ(z_u)`. -/
def isotypicSumBasis (I : Finset (Fin (numSummands F gens))) : List (Vec w) :=
  summandSumBasisAt F (centerGen gens) I

/-- There is one basis per summand. -/
theorem length_isotypicBases : (isotypicBases F gens).length = numSummands F gens :=
  length_summandBasesAt F _

/-- **Lemma 15.** The computed bases span the isotypic summands. -/
theorem span_isotypicBases (i : Fin (numSummands F gens)) :
    span ℚ {x | x ∈ (isotypicBases F gens)[i.val]'(by rw [length_isotypicBases]; exact i.2)} =
      isotypicSummand F gens i :=
  span_summandBasesAt F _ i

/-- **Lemma 15.** The computed bases are linearly independent. -/
theorem linearIndependent_isotypicBases (i : Fin (numSummands F gens)) :
    LinearIndependent ℚ ((isotypicBases F gens)[i.val]'(by
      rw [length_isotypicBases]; exact i.2)).get := by
  have h : ∀ {l l' : List (Vec w)}, l = l' → LinearIndependent ℚ l'.get →
      LinearIndependent ℚ l.get := by
    rintro l l' rfl hl
    exact hl
  exact h (getElem_summandBasesAt F (centerGen gens) i _) (linearIndependent_kerBasis _)

/-- **Lemma 15.** The isotypic summands are independent. -/
theorem iSupIndep_isotypicSummand : iSupIndep (isotypicSummand F gens) :=
  iSupIndep_summandAt F _

/-- **Lemma 15.** The isotypic summands are nonzero. -/
theorem isotypicSummand_ne_bot (i : Fin (numSummands F gens)) : isotypicSummand F gens i ≠ ⊥ :=
  summandAt_ne_bot F _ i

/-- **Lemma 15.** The isotypic summands are invariant under `ℚ[gens]`. -/
theorem mulVec_mem_isotypicSummand {a : Mat w} (ha : a ∈ genAlg gens)
    (i : Fin (numSummands F gens)) {v : Vec w} (hv : v ∈ isotypicSummand F gens i) :
    a *ᵥ v ∈ isotypicSummand F gens i :=
  mulVec_mem_summandAt F
    ((Subalgebra.mem_centralizer_iff ℚ).1 (centerGen_mem_centerSub gens).2 a ha) i hv

/-- **Lemma 15.** The computed basis of the sum indexed by `I` spans `⨆_{i ∈ I} Vᵢ`. -/
theorem span_isotypicSumBasis (I : Finset (Fin (numSummands F gens))) :
    span ℚ {x | x ∈ isotypicSumBasis F gens I} = ⨆ i ∈ I, isotypicSummand F gens i :=
  span_summandSumBasisAt F _ I

variable {gens}

/-- Reducedness of Mathlib's center, at the level of matrices. -/
theorem forall_isNilpotent_of_isReduced
    (hred : IsReduced (Subalgebra.center ℚ (genAlg gens))) :
    ∀ x ∈ centerSub gens, IsNilpotent x → x = 0 := fun _ hx hn =>
  eq_zero_of_isNilpotent_of_isReduced hred hx hn

/-- **Lemma 15.** If the center of `ℚ[gens]` is reduced (e.g. `gens` lie in a finite group),
the isotypic summands span `ℚ^w`. -/
theorem iSup_isotypicSummand_eq_top (hred : IsReduced (Subalgebra.center ℚ (genAlg gens))) :
    ⨆ i, isotypicSummand F gens i = ⊤ :=
  iSup_summandAt_eq_top F (centerGen_mem_centerSub gens) (forall_isNilpotent_of_isReduced hred)

/-- **Lemma 15.** If the center of `ℚ[gens]` is reduced, the isotypic summands form a direct-sum
decomposition of `ℚ^w`. -/
theorem isInternal_isotypicSummand (hred : IsReduced (Subalgebra.center ℚ (genAlg gens))) :
    DirectSum.IsInternal (isotypicSummand F gens) :=
  isInternal_summandAt F (centerGen_mem_centerSub gens) (forall_isNilpotent_of_isReduced hred)

/-- **Lemma 15 (intrinsic characterization).** If the center of `ℚ[gens]` is reduced, the
isotypic summands are exactly the images `e ℚ^w` of the primitive idempotents `e` of the
center. -/
theorem range_isotypicSummand (hred : IsReduced (Subalgebra.center ℚ (genAlg gens))) :
    Set.range (isotypicSummand F gens) =
      {U | ∃ e, IsPrimitiveIdempotentIn (centerSub gens) e ∧ U = LinearMap.range e.mulVecLin} :=
  range_ker_eq_primitive (adjoin_centerGen gens hred) (irreducible_factorQ F _)
    (pairwise_isCoprime_factorQ F _)
    (aeval_prod_factorQ_eq_zero F (centerGen_mem_centerSub gens)
      (forall_isNilpotent_of_isReduced hred))
    (factorQ_dvd_minpoly F _)

/-- **Lemma 15 (normalizer).** If the center of `ℚ[gens]` is reduced, every invertible `g` with
`g ℚ[gens] g⁻¹ = ℚ[gens]` permutes the isotypic summands. -/
theorem image_map_isotypicSummand (hred : IsReduced (Subalgebra.center ℚ (genAlg gens)))
    (g : (Mat w)ˣ) (hg : ∀ a, conjBy g a ∈ genAlg gens ↔ a ∈ genAlg gens) :
    (Submodule.map (g : Mat w).mulVecLin) '' Set.range (isotypicSummand F gens) =
      Set.range (isotypicSummand F gens) := by
  rw [range_isotypicSummand F hred]
  exact image_map_primitive g (conjBy_mem_centerSub_iff g hg)

/-- **Lemma 15 (normalizer).** The permutation of the summands induced by `g`. -/
theorem exists_perm_isotypicSummand (hred : IsReduced (Subalgebra.center ℚ (genAlg gens)))
    (g : (Mat w)ˣ) (hg : ∀ a, conjBy g a ∈ genAlg gens ↔ a ∈ genAlg gens) :
    ∃ π : Equiv.Perm (Fin (numSummands F gens)),
      ∀ i, (isotypicSummand F gens i).map (g : Mat w).mulVecLin = isotypicSummand F gens (π i) := by
  have hV : Function.Injective (isotypicSummand F gens) := by
    intro i j hij
    by_contra hne
    have hd : Disjoint (isotypicSummand F gens i) (isotypicSummand F gens j) :=
      (iSupIndep_isotypicSummand F gens).pairwiseDisjoint hne
    rw [hij, disjoint_self] at hd
    exact isotypicSummand_ne_bot F gens j hd
  have hex : ∀ i, ∃ j, (isotypicSummand F gens i).map (g : Mat w).mulVecLin =
      isotypicSummand F gens j := by
    intro i
    have : (isotypicSummand F gens i).map (g : Mat w).mulVecLin ∈
        (Submodule.map (g : Mat w).mulVecLin) '' Set.range (isotypicSummand F gens) :=
      ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [image_map_isotypicSummand F hred g hg] at this
    obtain ⟨j, hj⟩ := this
    exact ⟨j, hj.symm⟩
  choose π hπ using hex
  have hginj : Function.Injective (g : Mat w).mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.2 g.isUnit
  have hinj : Function.Injective π := by
    intro i j hij
    apply hV
    apply Submodule.map_injective_of_injective hginj
    rw [hπ, hπ, hij]
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), hπ⟩

/-- **Lemma 15, generator of the center, for a finite group.** If the generators lie in a finite
group of invertible matrices, the search finds `u ≤ (e − 1)·C(e, 2)` and `z_u` generates the
center: `ℚ[z_u] = Z(ℚ[gens])`. -/
theorem centerGen_spec_of_finite (H : Subgroup (Mat w)ˣ) [Finite H]
    (hH : ∀ g ∈ gens, ∃ h ∈ H, (h : Mat w) = g) :
    (∃ u ≤ sepBound (centerBasis gens).length, centerGenIdx gens = some u) ∧
      (minpoly ℚ (centerGen gens)).natDegree = (centerBasis gens).length ∧
      Algebra.adjoin ℚ {centerGen gens} = centerSub gens := by
  have hred := isReduced_center_genAlg gens H hH
  obtain ⟨u, hu, hle, -⟩ := centerGenIdx_spec gens hred
  exact ⟨⟨u, hle, hu⟩, natDegree_minpoly_centerGen gens hred, adjoin_centerGen gens hred⟩

/-- **Lemma 15 for a finite group.** If the generators lie in a finite group of invertible
matrices, the isotypic summands form a direct-sum decomposition of `ℚ^w` into
`ℚ[gens]`-invariant subspaces; they are the images of the primitive idempotents of the center;
and every invertible matrix normalizing `ℚ[gens]` permutes them. -/
theorem isotypicSummand_spec_of_finite (H : Subgroup (Mat w)ˣ) [Finite H]
    (hH : ∀ g ∈ gens, ∃ h ∈ H, (h : Mat w) = g) :
    DirectSum.IsInternal (isotypicSummand F gens) ∧
      (∀ a ∈ genAlg gens, ∀ i, ∀ v ∈ isotypicSummand F gens i,
        a *ᵥ v ∈ isotypicSummand F gens i) ∧
      Set.range (isotypicSummand F gens) =
        {U | ∃ e, IsPrimitiveIdempotentIn (centerSub gens) e ∧
          U = LinearMap.range e.mulVecLin} ∧
      ∀ g : (Mat w)ˣ, (∀ a, conjBy g a ∈ genAlg gens ↔ a ∈ genAlg gens) →
        ∃ π : Equiv.Perm (Fin (numSummands F gens)),
          ∀ i, (isotypicSummand F gens i).map (g : Mat w).mulVecLin =
            isotypicSummand F gens (π i) := by
  have hred := isReduced_center_genAlg gens H hH
  exact ⟨isInternal_isotypicSummand F hred,
    fun a ha i v hv => mulVec_mem_isotypicSummand F gens ha i hv,
    range_isotypicSummand F hred, fun g hg => exists_perm_isotypicSummand F hred g hg⟩

end Isotypic

/-! ### The image algebra on a summand is simple -/

section Simple

/-- In a semisimple ring, an element `y` with `y r y = 0` for all `r` vanishes. -/
private theorem eq_zero_of_forall_mul_mul_eq_zero {R : Type*} [Ring R] [IsSemisimpleRing R]
    {y : R} (hy : ∀ r, y * r * y = 0) : y = 0 := by
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {y})
  have he_mem : e ∈ Ideal.span {y} := by
    rw [hI]
    exact Ideal.subset_span rfl
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 he_mem
  have he0 : e = 0 := by
    rw [← he.eq, ← ha, mul_assoc, ← mul_assoc y a y, hy a, mul_zero]
  have hy_mem : y ∈ Ideal.span {e} := hI ▸ Ideal.subset_span rfl
  rw [he0, Ideal.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at hy_mem
  exact hy_mem

/-- In a semisimple ring, every two-sided ideal is generated by a central idempotent, which acts
as the identity on it. -/
theorem exists_central_idempotent_of_isSemisimpleRing {R : Type*} [Ring R] [IsSemisimpleRing R]
    (I : TwoSidedIdeal R) : ∃ c ∈ I, (∀ r : R, c * r = r * c) ∧ ∀ x ∈ I, x * c = x := by
  obtain ⟨J, hJ⟩ := exists_isCompl (TwoSidedIdeal.asIdeal I)
  have h1 : (1 : R) ∈ TwoSidedIdeal.asIdeal I ⊔ J := by
    rw [hJ.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨f, hf, g, hg, hfg⟩ := Submodule.mem_sup.1 h1
  have hfI : f ∈ I := TwoSidedIdeal.mem_asIdeal.1 hf
  have hxg : ∀ x ∈ I, x * g = 0 := by
    intro x hx
    have h2 : x * g ∈ TwoSidedIdeal.asIdeal I :=
      TwoSidedIdeal.mem_asIdeal.2 (I.mul_mem_right x g hx)
    have h3 : x * g ∈ J := J.smul_mem x hg
    exact Submodule.disjoint_def.1 hJ.disjoint _ h2 h3
  have hxf : ∀ x ∈ I, x * f = x := by
    intro x hx
    have h4 := congrArg (x * ·) hfg
    simp only [mul_add, hxg x hx, add_zero, mul_one] at h4
    exact h4
  have hfr : ∀ r, f * r * f = f * r := fun r => hxf _ (I.mul_mem_right f r hfI)
  have hrf : ∀ r, (1 - f) * r * f = 0 := by
    intro r
    apply eq_zero_of_forall_mul_mul_eq_zero
    intro s
    have h5 : f * s * (1 - f) = 0 := by rw [mul_sub, mul_one, hfr s, sub_self]
    calc (1 - f) * r * f * s * ((1 - f) * r * f)
        = (1 - f) * r * (f * s * (1 - f)) * r * f := by simp only [mul_assoc]
      _ = 0 := by rw [h5, mul_zero, zero_mul, zero_mul]
  refine ⟨f, hfI, fun r => ?_, hxf⟩
  have h6 := hrf r
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h6
  rw [h6, hfr r]

variable {w : ℕ}

/-- The additive group structure of a subspace (a shortcut that type-class search does not find
reliably inside the endomorphism ring of the subspace). -/
local instance (priority := high) addCommGroupSubspace (V : Submodule ℚ (Vec w)) :
    AddCommGroup V :=
  Submodule.addCommGroup V

/-- The restriction of the matrices of `ℚ[gens]` to an invariant subspace `V`. -/
noncomputable def restrictAlg (gens : List (Mat w)) (V : Submodule ℚ (Vec w))
    (hV : ∀ a ∈ genAlg gens, ∀ v ∈ V, a *ᵥ v ∈ V) : genAlg gens →ₐ[ℚ] Module.End ℚ V where
  toFun a := a.1.mulVecLin.restrict fun v hv => hV a.1 a.2 v hv
  map_one' := by
    ext v
    simp
  map_mul' a b := LinearMap.ext fun v => Subtype.ext (by
    show ((a : Mat w) * (b : Mat w)) *ᵥ (v : Vec w) = (a : Mat w) *ᵥ ((b : Mat w) *ᵥ (v : Vec w))
    rw [Matrix.mulVec_mulVec])
  map_zero' := by
    ext v
    simp
  map_add' a b := LinearMap.ext fun v => Subtype.ext (by
    show ((a : Mat w) + (b : Mat w)) *ᵥ (v : Vec w) =
      (a : Mat w) *ᵥ (v : Vec w) + (b : Mat w) *ᵥ (v : Vec w)
    rw [Matrix.add_mulVec])
  commutes' r := by
    ext v
    simp [Algebra.algebraMap_eq_smul_one]

/-- The restricted matrices act as the matrices. -/
theorem restrictAlg_apply {gens : List (Mat w)} {V : Submodule ℚ (Vec w)}
    (hV : ∀ a ∈ genAlg gens, ∀ v ∈ V, a *ᵥ v ∈ V) (a : genAlg gens) (v : V) :
    ((restrictAlg gens V hV a v : V) : Vec w) = (a : Mat w) *ᵥ (v : Vec w) := rfl

/-- Two restrictions agree when the matrices agree on `V`. -/
theorem restrictAlg_eq_iff {gens : List (Mat w)} {V : Submodule ℚ (Vec w)}
    (hV : ∀ a ∈ genAlg gens, ∀ v ∈ V, a *ᵥ v ∈ V) (a b : genAlg gens) :
    restrictAlg gens V hV a = restrictAlg gens V hV b ↔
      ∀ v ∈ V, (a : Mat w) *ᵥ v = (b : Mat w) *ᵥ v := by
  constructor
  · intro h v hv
    have := congrArg (fun φ : Module.End ℚ V => ((φ ⟨v, hv⟩ : V) : Vec w)) h
    simpa only [restrictAlg_apply] using this
  · intro h
    ext v
    rw [restrictAlg_apply, restrictAlg_apply, h v v.2]

/-- **Lemma 15 (simple image algebras).** If `ℚ[gens]` is semisimple and `e` is a primitive
idempotent of its center, the image of `ℚ[gens]` in the endomorphisms of `V = e ℚ^w` is a simple
ring. -/
theorem isSimpleRing_range_restrictAlg {gens : List (Mat w)} [IsSemisimpleRing (genAlg gens)]
    {e : Mat w} (he : IsPrimitiveIdempotentIn (centerSub gens) e) (V : Submodule ℚ (Vec w))
    (hVe : V = LinearMap.range e.mulVecLin) (hV : ∀ a ∈ genAlg gens, ∀ v ∈ V, a *ᵥ v ∈ V) :
    IsSimpleRing (restrictAlg gens V hV).range := by
  obtain ⟨heZ, hidem, hne, hprim⟩ := he
  have heA : e ∈ genAlg gens := centerSub_le gens heZ
  have hecomm : ∀ x ∈ genAlg gens, x * e = e * x := fun x hx =>
    (Subalgebra.mem_centralizer_iff ℚ).1 heZ.2 x hx
  -- `e` acts as the identity on `V`, and matrices vanishing on `V` are killed by `e`
  have hev : ∀ v ∈ V, e *ᵥ v = v := by
    intro v hv
    rw [hVe] at hv
    obtain ⟨y, rfl⟩ := hv
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hidem.eq]
  have hzero : ∀ M : Mat w, (∀ v ∈ V, M *ᵥ v = 0) ↔ M * e = 0 := by
    intro M
    constructor
    · intro h
      refine mat_eq_of_mulVec fun y => ?_
      rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
      exact h _ (by rw [hVe]; exact ⟨y, rfl⟩)
    · intro h v hv
      rw [← hev v hv, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  set ρ := restrictAlg gens V hV with hρ
  let eA : genAlg gens := ⟨e, heA⟩
  have hρe : ρ eA = 1 := by
    rw [← map_one ρ, restrictAlg_eq_iff]
    intro v hv
    rw [Subalgebra.coe_one, Matrix.one_mulVec]
    exact hev v hv
  -- the image is semisimple and nontrivial
  have hss : IsSemisimpleRing ρ.range :=
    RingHom.isSemisimpleRing_of_surjective ρ.rangeRestrict.toRingHom ρ.rangeRestrict_surjective
  have hVne : ∃ v ∈ V, v ≠ 0 := by
    by_contra h
    apply hne
    refine mat_eq_of_mulVec fun y => ?_
    rw [Matrix.zero_mulVec]
    by_contra hy
    exact h ⟨_, (by rw [hVe]; exact ⟨y, rfl⟩), hy⟩
  have hnt : Nontrivial ρ.range := by
    refine nontrivial_of_ne 1 0 fun h => ?_
    obtain ⟨v, hv, hv0⟩ := hVne
    have h1 := congrArg (fun φ : ρ.range => (((φ : Module.End ℚ V) ⟨v, hv⟩ : V) : Vec w)) h
    simp only [OneMemClass.coe_one, ZeroMemClass.coe_zero, one_apply_eq_self,
      LinearMap.zero_apply] at h1
    exact hv0 h1
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J => ?_
  obtain ⟨c, hcJ, hcc, hxc⟩ := exists_central_idempotent_of_isSemisimpleRing J
  obtain ⟨a, ha⟩ := (AlgHom.mem_range ρ).1 c.2
  -- `m = a e` is a central idempotent below `e`
  let m : Mat w := (a : Mat w) * e
  have hmA : m ∈ genAlg gens := (genAlg gens).mul_mem a.2 heA
  have hρa_comm : ∀ b : genAlg gens, ((a : Mat w) * b - b * a) * e = 0 := by
    intro b
    rw [← hzero]
    have h1 : ρ (a * b) = ρ (b * a) := by
      rw [map_mul, map_mul, ha]
      exact congrArg Subtype.val (hcc ⟨ρ b, AlgHom.mem_range_self ρ b⟩)
    rw [restrictAlg_eq_iff] at h1
    intro v hv
    rw [Matrix.sub_mulVec, sub_eq_zero]
    exact h1 v hv
  have hmZ : m ∈ centerSub gens := by
    refine mem_centerSub_iff.2 ⟨hmA, fun g hg => ?_⟩
    have h1 := hρa_comm ⟨g, Algebra.subset_adjoin hg⟩
    rw [sub_mul, sub_eq_zero] at h1
    change (a : Mat w) * e * g = g * ((a : Mat w) * e)
    rw [mul_assoc, ← hecomm g (Algebra.subset_adjoin hg), ← mul_assoc, h1, mul_assoc]
  have hcidem : c * c = c := hxc c hcJ
  have hmidem : IsIdempotentElem m := by
    have h1 : ρ (a * a) = ρ a := by rw [map_mul, ha]; exact congrArg Subtype.val hcidem
    rw [restrictAlg_eq_iff] at h1
    have h2 : ((a : Mat w) * a - a) * e = 0 := by
      rw [← hzero]
      intro v hv
      rw [Matrix.sub_mulVec, sub_eq_zero]
      exact h1 v hv
    rw [sub_mul, sub_eq_zero] at h2
    unfold IsIdempotentElem
    change (a : Mat w) * e * ((a : Mat w) * e) = (a : Mat w) * e
    rw [mul_assoc, ← mul_assoc e, ← hecomm _ a.2, mul_assoc, hidem.eq, ← mul_assoc, h2]
  have hme : m * e = m := by
    change (a : Mat w) * e * e = (a : Mat w) * e
    rw [mul_assoc, hidem.eq]
  have hρm : ∀ v ∈ V, (a : Mat w) *ᵥ v = m *ᵥ v := by
    intro v hv
    change (a : Mat w) *ᵥ v = ((a : Mat w) * e) *ᵥ v
    rw [← Matrix.mulVec_mulVec, hev v hv]
  rcases hprim m hmZ hmidem hme with h | h
  · left
    have hc0 : c = 0 := by
      apply Subtype.ext
      rw [← ha, ZeroMemClass.coe_zero, ← map_zero ρ, restrictAlg_eq_iff]
      intro v hv
      rw [hρm v hv, ZeroMemClass.coe_zero, Matrix.zero_mulVec, h, Matrix.zero_mulVec]
    rw [eq_bot_iff]
    intro x hx
    rw [TwoSidedIdeal.mem_bot, ← hxc x hx, hc0, mul_zero]
  · right
    have hc1 : c = 1 := by
      apply Subtype.ext
      rw [← ha, OneMemClass.coe_one, ← hρe, restrictAlg_eq_iff]
      intro v hv
      rw [hρm v hv, h]
    rw [← TwoSidedIdeal.one_mem_iff, ← hc1]
    exact hcJ

/-- **Lemma 15 (simple image algebras).** If `ℚ[gens]` is semisimple, its image in the
endomorphisms of each isotypic summand is a simple ring. -/
theorem isSimpleRing_isotypicSummand (F : FactorOracle) {gens : List (Mat w)}
    [IsSemisimpleRing (genAlg gens)] (i : Fin (numSummands F gens)) :
    IsSimpleRing (restrictAlg gens (isotypicSummand F gens i)
      fun _ ha _ hv => mulVec_mem_isotypicSummand F gens ha i hv).range := by
  have hred := isReduced_center_of_isSemisimpleRing (genAlg gens)
  have hmem : isotypicSummand F gens i ∈ Set.range (isotypicSummand F gens) := ⟨i, rfl⟩
  rw [range_isotypicSummand F hred] at hmem
  obtain ⟨e, he, hVe⟩ := hmem
  exact isSimpleRing_range_restrictAlg he _ hVe _

/-- **Lemma 15 (simple image algebras), finite group.** If the generators lie in a finite group of
invertible matrices, the image of `ℚ[gens]` in the endomorphisms of each isotypic summand is a
simple ring. -/
theorem isSimpleRing_isotypicSummand_of_finite (F : FactorOracle) {gens : List (Mat w)}
    (H : Subgroup (Mat w)ˣ) [Finite H] (hH : ∀ g ∈ gens, ∃ h ∈ H, (h : Mat w) = g)
    (i : Fin (numSummands F gens)) :
    IsSimpleRing (restrictAlg gens (isotypicSummand F gens i)
      fun _ ha _ hv => mulVec_mem_isotypicSummand F gens ha i hv).range :=
  have := isSemisimpleRing_genAlg gens H hH
  isSimpleRing_isotypicSummand F i

end Simple

end SingleExponentialLIP.Algorithm.Isotypic
