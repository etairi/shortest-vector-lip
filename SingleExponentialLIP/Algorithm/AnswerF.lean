import SingleExponentialLIP.Statement
import SingleExponentialLIP.Algorithm.LatticeStepF

/-!
# Level F: the answer of Algorithm 1.1 in the input bases (line 20, Theorem 1)

Line 20 of Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors* returns "`T₀` in the given integral bases". The top-level lattice call runs on
`K = latticeOf b B₀` and `K' = latticeOf b' B₀'`, where `b = srcVec G n'` and `b' = tgtVec n G'`
realize the input Gram matrices (`Lattice/GramRealization.lean`) and `B₀`, `B₀'` are the standard
bases of `Vec n`, `Vec n'` (`inputBasisF`), so that `K = srcLattice G n'` and `K' = tgtLattice n G'`
(`latticeOf_inputBasisF`). By Proposition 1 it returns `T₀ : Option (CosetF n n')` realizing
`Iso(K, K') = latticeTransporter K K'` (`CosetF.OptRealizes`), over whatever basis of `K` the
recursion produced. This module converts `T₀` into the output format `Answer n n'` of Theorem 1
and proves the output specification `Answer.IsCompactIso G G'`: the answer is `none` exactly when
`Iso(G, G') = ∅`, and otherwise a pair `(U, S)` with `U ∈ Iso(G, G')`, `⟨S⟩ = Aut(G)` and
`Iso(G, G') = U Aut(G)`.

## Main definitions

* `unitVecF n i`, `inputBasisF n`: the standard basis of `Vec n` (the input basis in coordinates),
  as a family and as a list; `castBasisF h` indexes it by `Fin d` for `h : d = n`.
* `readAnswerF D`: for a coset `D` of rank `n` over the standard basis, the integer matrix `U`
  whose column `j` is `D.rep j` (read off with `intMat?`), and the matrices of the generators.
* `toAnswerF T₀` (line 20): `none ↦ none`; `some C ↦` rebase `C` onto the standard basis of `Vec n`
  (`CosetF.rebase`, so that the generators become matrices in the input basis), then `readAnswerF`.
  It is computable.

## Main results

* `CosetF.isSome_rebase_of_realizes_latticeTransporter`: a valid coset realizing `Iso(K, K')`
  can be rebased onto every `ℚ`-independent family whose realizations generate `K` (the realized
  group consists of automorphisms of `K`, so the conjugated generators are integral);
  `CosetF.realizes_of_rebase_eq_some`: a rebased coset realizes the same set;
  `CosetF.d_eq_finrank_of_realizes`: the rank of a realizing coset is the dimension of the domain.
* `isCompactIso_toAnswerF` (**Theorem 1, the output**): for positive definite `G`, `G'`, if `T₀`
  realizes `Iso(srcLattice G n', tgtLattice n G')`, then `(toAnswerF T₀).IsCompactIso G G'`;
  `isCompactIso_toAnswerF_of_inputBasisF`: the same for `latticeOf … (inputBasisF …)`, the lattices
  of the top-level call.
* The empty case: `optRealizes_eq_none_iff_latticeTransporter_eq_empty` (`T₀ = none` iff
  `Iso(K, K') = ∅`), `latticeTransporter_eq_empty_iff_isoMatrices_eq_empty` (iff `Iso(G, G') = ∅`),
  `optRealizes_eq_none_iff_isoMatrices_eq_empty`, `toAnswerF_eq_none_iff` and
  `toAnswerF_eq_none_iff_eq_none`.
* `isCompactIso_toAnswerF_latticeStepF`: composed with Proposition 1 (`optRealizes_latticeStepF`),
  the converted output of the top-level lattice call is correct whenever the finite solver is
  correct on the zipped shell chains.

## Notes

* The representative is read off through the bridge `isoEquiv` of `Lattice/GramRealization.lean`:
  the realized representative `u₀ ∈ Iso(K, K')` corresponds to `U = isoEquiv.symm u₀ ∈ Iso(G, G')`,
  whose column `j` holds the `b'`-coordinates of `u₀ (b j)`, that is, the entries of `rep j`
  (`isoEquiv_apply_srcVec`, `sum_isoEquiv_symm_apply`). This proves at once that `intMat?`
  succeeds and that `U ∈ Iso(G, G')`.
* `⟨S⟩ = Aut(G)`: every generator preserves the Gram matrix of the standard basis, which is `G`;
  conversely, for `g ∈ Aut(G)` the isometry of `U g` lies in `Iso(K, K')`, so it is realized by some
  `h` of the coset's group, and `U g = U h` forces `g = h`.
* `Iso(G, G') = U Aut(G)` is `isoMatrices_eq_image_aut` (`Foundations.lean`), from `U ∈ Iso(G, G')`.
* The fallback value `none` of `toAnswerF` for a rank other than `n`, a failed rebasing or a
  non-integral entry is never reached under the hypotheses of `isCompactIso_toAnswerF`.
-/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace Matrix
open Submodule

variable {n n' : ℕ}

/-! ### The standard basis of the input coordinates -/

section StandardBasis

/-- The `i`-th standard basis vector of `Vec n`: the coordinates of the `i`-th input basis
vector. -/
def unitVecF (n : ℕ) (i : Fin n) : Vec n := Pi.single i 1

/-- The input basis `B₀ = (e₀, …, e_{n-1})` of Algorithm 1.1 (the identity in coordinates), as a
list. -/
def inputBasisF (n : ℕ) : List (Vec n) := List.ofFn (unitVecF n)

/-- The standard basis of `Vec n`, indexed by `Fin d` for `d = n`. -/
def castBasisF {d : ℕ} (h : d = n) (i : Fin d) : Vec n := unitVecF n (Fin.cast h i)

/-- For `d = n` by `rfl`, `castBasisF` is the standard basis. -/
theorem castBasisF_rfl : castBasisF (rfl : n = n) = unitVecF n := by
  funext i
  simp [castBasisF]

/-- The input basis has `n` vectors. -/
theorem length_inputBasisF (n : ℕ) : (inputBasisF n).length = n :=
  List.length_ofFn

/-- The standard basis is linearly independent. -/
theorem linearIndependent_unitVecF (n : ℕ) : LinearIndependent ℚ (unitVecF n) := by
  have h : unitVecF n = Pi.basisFun ℚ (Fin n) := by
    funext i
    rw [Pi.basisFun_apply]
    rfl
  rw [h]
  exact (Pi.basisFun ℚ (Fin n)).linearIndependent

/-- The reindexed standard basis is linearly independent. -/
theorem linearIndependent_castBasisF {d : ℕ} (h : d = n) : LinearIndependent ℚ (castBasisF h) :=
  (linearIndependent_unitVecF n).comp _ (Fin.cast_injective h)

/-- The input basis is linearly independent. -/
theorem linearIndependent_inputBasisF (n : ℕ) : LinearIndependent ℚ (inputBasisF n).get := by
  have h : (inputBasisF n).get = unitVecF n ∘ Fin.cast (length_inputBasisF n) := by
    funext i
    exact List.get_ofFn (unitVecF n) i
  rw [h]
  exact (linearIndependent_unitVecF n).comp _ (Fin.cast_injective _)

/-- The form `G` on two standard basis vectors is the corresponding entry of `G`. -/
theorem form_unitVecF (G : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    form G (unitVecF n i) (unitVecF n j) = G i j := by
  simp [form, unitVecF]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The realization of the `i`-th standard basis vector is `b i`. -/
theorem realize_unitVecF (b : Fin n → E) (i : Fin n) : realize b (unitVecF n i) = b i := by
  rw [realize, Finset.sum_eq_single i]
  · simp [unitVecF]
  · intro j _ hj
    simp [unitVecF, hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The realizations of the reindexed standard basis are the vectors of `b`. -/
theorem range_realize_castBasisF (b : Fin n → E) {d : ℕ} (h : d = n) :
    (Set.range fun j => realize b (castBasisF h j)) = Set.range b := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast h j, (realize_unitVecF b _).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨Fin.cast h.symm i, ?_⟩
    simp only [castBasisF, Fin.cast_cast, Fin.cast_eq_self, realize_unitVecF]

/-- The lattice generated by the realized input basis is `ℤ b`. -/
theorem latticeOf_inputBasisF (b : Fin n → E) :
    latticeOf b (inputBasisF n) = AddSubgroup.closure (Set.range b) := by
  have h : realize b '' {x | x ∈ inputBasisF n} = Set.range b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ List.ofFn (unitVecF n) := hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx'
      exact ⟨i, (realize_unitVecF b i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨unitVecF n i, List.mem_ofFn.2 ⟨i, rfl⟩, realize_unitVecF b i⟩
  rw [latticeOf, h]

/-- The source lattice of the top-level call is `srcLattice G n'`. -/
theorem latticeOf_inputBasisF_srcVec (G : Matrix (Fin n) (Fin n) ℚ) :
    latticeOf (srcVec G n') (inputBasisF n) = srcLattice G n' :=
  latticeOf_inputBasisF _

/-- The target lattice of the top-level call is `tgtLattice n G'`. -/
theorem latticeOf_inputBasisF_tgtVec (G' : Matrix (Fin n') (Fin n') ℚ) :
    latticeOf (tgtVec n G') (inputBasisF n') = tgtLattice n G' :=
  latticeOf_inputBasisF _

end StandardBasis

/-! ### Rebasing a coset that realizes a lattice transporter -/

section Rebase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'}

omit [FiniteDimensional ℝ E] in
/-- Realized column combinations of `R` lie in the span of the realized `R`. -/
private theorem span_realize_colComb_le_answerF {m : ℕ} (c : Fin m → E) {d e : ℕ}
    (R : Fin d → Vec m) (M : Matrix (Fin d) (Fin e) ℚ) :
    span ℝ (Set.range fun i => realize c (colComb R M i)) ≤
      span ℝ (Set.range fun k => realize c (R k)) := by
  rw [span_le]
  rintro _ ⟨i, rfl⟩
  show realize c (colComb R M i) ∈ span ℝ (Set.range fun k => realize c (R k))
  rw [realize_colComb]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (subset_span ⟨k, rfl⟩)

omit [FiniteDimensional ℝ E] in
/-- The rank of a valid coset realizing a set of isometries of `V` is `dim V`. -/
theorem CosetF.d_eq_finrank_of_realizes (hbli : LinearIndependent ℝ b) (hC : C.Valid G G')
    {V V' : Submodule ℝ E} {T : Set (SubIso V V')} (hR : C.Realizes b b' V V' T) :
    C.d = Module.finrank ℝ V := by
  rw [hR.1, finrank_span_eq_card (CosetF.linearIndependent_realize_src hbli hC),
    Fintype.card_fin]

omit [FiniteDimensional ℝ E] in
/-- **Rebasing preserves realization**: if `C` realizes `T` on `V → V'`, so does every coset
returned by `C.rebase src'` (same spans, same realized set). -/
theorem CosetF.realizes_of_rebase_eq_some (hC : C.Valid G G') {V V' : Submodule ℝ E}
    {T : Set (SubIso V V')} (hR : C.Realizes b b' V V' T) {src' : Fin C.d → Vec n}
    {C' : CosetF n n'} (h : C.rebase src' = some C') : C'.Realizes b b' V V' T := by
  obtain ⟨hV, hV', hT⟩ := CosetF.realizes_iff.1 hR
  have hreal := CosetF.realizedIn_rebase (b := b) (b' := b') hC h V V'
  obtain ⟨P, P', hP, hP', -, rfl⟩ := CosetF.rebase_spec h
  have hPP : P * P' = 1 := CosetF.mul_eq_one_of_colComb hC hP hP'
  refine CosetF.realizes_iff.2 ⟨?_, ?_, ?_⟩
  · show V = span ℝ (Set.range fun i => realize b (src' i))
    rw [hV]
    apply le_antisymm
    · calc C.srcSpan b = span ℝ (Set.range fun i => realize b (colComb src' P' i)) := by
            rw [hP']
        _ ≤ _ := span_realize_colComb_le_answerF b src' P'
    · rw [← hP]
      exact span_realize_colComb_le_answerF b C.src P
  · show V' = span ℝ (Set.range fun i => realize b' (colComb C.rep P i))
    have hrep : colComb (colComb C.rep P) P' = C.rep := by
      rw [colComb_colComb, hPP, colComb_one]
    rw [hV']
    apply le_antisymm
    · calc C.repSpan b' =
          span ℝ (Set.range fun i => realize b' (colComb (colComb C.rep P) P' i)) := by
            rw [hrep]
        _ ≤ _ := span_realize_colComb_le_answerF b' _ P'
    · exact span_realize_colComb_le_answerF b' C.rep P
  · rw [hreal]
    exact hT

/-- If `C` realizes `Iso(K, K')`, the realization of each element of its group maps `K` into `K`:
it is `u₀⁻¹ ∘ u` for two elements `u₀`, `u` of `Iso(K, K')`. -/
private theorem srcIso_mem_of_realizes_answerF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hC : C.Valid G G') {K K' : AddSubgroup E}
    (hR : C.Realizes b b' (latticeSpan K) (latticeSpan K') (latticeTransporter K K'))
    {g : GL (Fin C.d) ℤ} (hg : g ∈ C.group) {x : E} (hx : x ∈ K) :
    CosetF.srcIso hb C g x ∈ K := by
  obtain ⟨hV, hV', hT⟩ := hR
  have hgQ := CosetF.isQIsometry_of_mem_group hC hg
  obtain ⟨a, ha⟩ := CosetF.exists_isoOf hb hb' hC
    (CosetF.isQIsometry_of_mem_group hC (one_mem C.group))
  obtain ⟨ag, hag⟩ := CosetF.exists_isoOf hb hb' hC hgQ
  have ha' : ∀ i, a (realize b (C.src i)) = realize b' (C.rep i) := fun i => by
    rw [ha, CosetF.image_one]
  have hcarry : ∀ u : SubIso (C.srcSpan b) (C.repSpan b'),
      (∃ h ∈ C.group, ∀ i, u (realize b (C.src i)) = realize b' (C.image h i)) →
        u '' (K : Set E) = K' := fun u hu => (hT (u.congr hV.symm hV'.symm)).2 hu
  have hKV : (K : Set E) ⊆ C.srcSpan b := by
    intro y hy
    have h1 : y ∈ latticeSpan K := subset_span hy
    rw [hV] at h1
    exact h1
  have hagw : ag = (CosetF.srcIso hb C g).trans a := CosetF.eq_srcIso_trans hb ha' hgQ hag
  have h1 : a (CosetF.srcIso hb C g x) ∈ (K' : Set E) := by
    rw [← hcarry ag ⟨g, hg, hag⟩, hagw]
    exact Set.mem_image_of_mem _ hx
  rw [← hcarry a ⟨1, one_mem _, ha⟩] at h1
  obtain ⟨z, hz, hza⟩ := h1
  have hzw : z = CosetF.srcIso hb C g x :=
    a.injOn (hKV hz) ((CosetF.srcIso hb C g).map_mem (hKV hx)) hza
  exact hzw ▸ hz

omit [FiniteDimensional ℝ E] in
/-- The conjugate `P' g P` of `g` (its matrix in the basis `src' = src P`) is integral when the
realization `w` of `g` maps the lattice generated by the realized `src'` into itself. -/
private theorem exists_ratMat_eq_conj_answerF (hbli : LinearIndependent ℝ b) {D : CosetF n n'}
    {src' : Fin D.d → Vec n} (hsrc' : LinearIndependent ℚ src')
    {P P' : Matrix (Fin D.d) (Fin D.d) ℚ} (hP : colComb D.src P = src')
    (hP' : colComb src' P' = D.src) {V : Submodule ℝ E} {w : SubIso V V} {g : GL (Fin D.d) ℤ}
    (hw : ∀ i, w (realize b (D.src i)) = realize b (D.srcImage g i))
    (hwJ : ∀ j, w (realize b (src' j)) ∈
      AddSubgroup.closure (Set.range fun i => realize b (src' i))) :
    ∃ A : Matrix (Fin D.d) (Fin D.d) ℤ, ratMat A = P' * ratMat g.1 * P := by
  choose c hc using fun j => mem_closure_range_iff_sum.1 (hwJ j)
  refine ⟨Matrix.of fun i j => c j i, ?_⟩
  apply colComb_injective hsrc'
  funext j
  apply realize_injective hbli
  rw [realize_colComb_ratMat]
  simp only [Matrix.of_apply]
  rw [hc j, Matrix.mul_assoc, ← colComb_colComb, hP', ← colComb_colComb,
    ← CosetF.srcImage_eq_colComb, realize_colComb, ← hP, apply_realize_colComb]
  simp only [hw]

/-- **Rebasing onto a basis of the source lattice succeeds.** Let `C` be a valid coset realizing
`Iso(K, K')` on `⟨K⟩ → ⟨K'⟩`, and let `src'` be a `ℚ`-independent family whose realizations
generate `K`. Then `C.rebase src'` succeeds: `src'` spans the rational span of `src`, and every
element of the group preserves `K`, so its matrix in the basis `src'` is integral. -/
theorem CosetF.isSome_rebase_of_realizes_latticeTransporter
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hC : C.Valid G G') {K K' : AddSubgroup E}
    (hR : C.Realizes b b' (latticeSpan K) (latticeSpan K') (latticeTransporter K K'))
    {src' : Fin C.d → Vec n} (hsrc' : LinearIndependent ℚ src')
    (hK : AddSubgroup.closure (Set.range fun j => realize b (src' j)) = K) :
    (C.rebase src').isSome := by
  have hspan' : span ℝ (Set.range fun j => realize b (src' j)) =
      span ℝ (Set.range fun i => realize b (C.src i)) := by
    rw [← latticeSpan_closure_range (fun j => realize b (src' j)), hK]
    exact hR.1
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin C.d) (Fin C.d) ℚ, colComb C.src P = src' := by
    have h : ∀ j, ∃ c : Fin C.d → ℚ, ∑ k, c k • C.src k = src' j := fun j =>
      (mem_span_range_iff_exists_fun ℚ).1 (mem_span_rat_of_realize_mem_span hbli
        hC.linearIndependent (by rw [← hspan']; exact subset_span ⟨j, rfl⟩))
    choose c hc using h
    exact ⟨Matrix.of fun k j => c j k, funext fun j => hc j⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Matrix (Fin C.d) (Fin C.d) ℚ, colComb src' P' = C.src := by
    have h : ∀ i, ∃ c : Fin C.d → ℚ, ∑ k, c k • src' k = C.src i := fun i =>
      (mem_span_range_iff_exists_fun ℚ).1 (mem_span_rat_of_realize_mem_span hbli hsrc'
        (by rw [hspan']; exact subset_span ⟨i, rfl⟩))
    choose c hc using h
    exact ⟨Matrix.of fun k i => c i k, funext fun i => hc i⟩
  have hconj : ∀ g ∈ C.group, ∃ A : Matrix (Fin C.d) (Fin C.d) ℤ,
      ratMat A = P' * ratMat g.1 * P := by
    intro g hg
    have hgQ := CosetF.isQIsometry_of_mem_group hC hg
    refine exists_ratMat_eq_conj_answerF hbli hsrc' hP hP' (w := CosetF.srcIso hb C g)
      (fun i => CosetF.srcIso_apply hb hgQ i) fun j => ?_
    rw [hK]
    refine srcIso_mem_of_realizes_answerF hb hb' hC hR hg ?_
    rw [← hK]
    exact AddSubgroup.subset_closure ⟨j, rfl⟩
  exact CosetF.isSome_rebase hC hP hP' fun g hg => by
    obtain ⟨A, hA⟩ := hconj g (Subgroup.subset_closure hg)
    obtain ⟨A', hA'⟩ := hconj g⁻¹ (inv_mem (Subgroup.subset_closure hg))
    exact ⟨A, A', hA, hA'⟩

end Rebase

/-! ### The conversion -/

section Conversion

/-- **The answer read off from a coset over the standard basis.** For a coset `D` of rank `n`:
the integer matrix `U` whose column `j` is `D.rep j` (`none` if an entry is not an integer), and
the matrices of the generators `D.gens`, reindexed by `Fin n`; `none` for another rank. -/
def readAnswerF (D : CosetF n n') : Answer n n' :=
  if h : D.d = n then
    (intMat? (Matrix.of fun (i : Fin n') (j : Fin n) => D.rep (Fin.cast h.symm j) i)).map
      fun U => (U, D.gens.map fun g =>
        Matrix.of fun i j => g.1 (Fin.cast h.symm i) (Fin.cast h.symm j))
  else none

/-- **The output of Algorithm 1.1 in the input bases** (line 20): `none` for the empty coset;
otherwise the coset is rebased onto the standard basis of `Vec n` (`CosetF.rebase`, so that its
generators become matrices in the input basis) and the answer is read off (`readAnswerF`). The
fallback `none` (rank other than `n`, failed rebasing) is never reached on a coset realizing
`Iso(K, K')` (`isCompactIso_toAnswerF`). -/
def toAnswerF : Option (CosetF n n') → Answer n n'
  | none => none
  | some C => if h : C.d = n then (C.rebase (castBasisF h)).bind readAnswerF else none

/-- The empty coset gives the empty answer. -/
@[simp]
theorem toAnswerF_none : toAnswerF (none : Option (CosetF n n')) = none :=
  rfl

/-- `readAnswerF` on a coset of rank `n`. -/
theorem readAnswerF_of_eq (D : CosetF n n') (h : D.d = n) :
    readAnswerF D =
      (intMat? (Matrix.of fun (i : Fin n') (j : Fin n) => D.rep (Fin.cast h.symm j) i)).map
        fun U => (U, D.gens.map fun g =>
          Matrix.of fun i j => g.1 (Fin.cast h.symm i) (Fin.cast h.symm j)) := by
  rw [readAnswerF, dite_eq_left h]

/-- `toAnswerF` on a coset of rank `n` whose rebasing onto the standard basis succeeds. -/
theorem toAnswerF_some_of_rebase_eq_some {C C' : CosetF n n'} (h : C.d = n)
    (hC' : C.rebase (castBasisF h) = some C') : toAnswerF (some C) = readAnswerF C' := by
  show (if h : C.d = n then (C.rebase (castBasisF h)).bind readAnswerF else none) = _
  rw [dite_eq_left h, hC']
  rfl

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The Gram matrix of the standard basis is `G`. -/
theorem CosetF.gram_unitVecF (G : Matrix (Fin n) (Fin n) ℚ) (r : Fin n → Vec n')
    (gs : List (GL (Fin n) ℤ)) : CosetF.gram G (⟨n, unitVecF n, r, gs⟩ : CosetF n n') = G := by
  ext i j
  exact form_unitVecF G i j

/-- **Reading off the answer, standard basis.** A valid coset over the standard basis of `Vec n`
realizing `Iso(srcLattice G n', tgtLattice n G')` gives a correct answer: the matrix `U` of its
representative lies in `Iso(G, G')`, its generators generate `Aut(G)`, and
`Iso(G, G') = U Aut(G)`. -/
theorem isCompactIso_readAnswerF_unitVecF (hG : G.PosDef) (hG' : G'.PosDef)
    {r : Fin n → Vec n'} {gs : List (GL (Fin n) ℤ)}
    (hC : CosetF.Valid G G' ⟨n, unitVecF n, r, gs⟩)
    (hR : CosetF.Realizes (srcVec G n') (tgtVec n G') ⟨n, unitVecF n, r, gs⟩
      (latticeSpan (srcLattice G n')) (latticeSpan (tgtLattice n G'))
      (latticeTransporter (srcLattice G n') (tgtLattice n G'))) :
    (readAnswerF (⟨n, unitVecF n, r, gs⟩ : CosetF n n')).IsCompactIso G G' := by
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hb'li := linearIndependent_tgtVec (n := n) hG'
  obtain ⟨hV, hV', hT⟩ := hR
  -- the realized representative `u₀ ∈ Iso(K, K')`
  obtain ⟨a, ha⟩ := CosetF.exists_isoOf hb hb' hC
    (CosetF.isQIsometry_of_mem_group hC (one_mem (CosetF.group ⟨n, unitVecF n, r, gs⟩)))
  have hu₀ : a.congr hV.symm hV'.symm ∈ latticeTransporter (srcLattice G n') (tgtLattice n G') :=
    (hT _).2 ⟨1, one_mem _, ha⟩
  have hu₀b : ∀ j, (a.congr hV.symm hV'.symm) (srcVec G n' j) = realize (tgtVec n G') (r j) := by
    intro j
    have h1 := ha j
    rw [CosetF.image_one] at h1
    rw [SubIso.congr_apply, ← realize_unitVecF (srcVec G n') j]
    exact h1
  -- its matrix `U ∈ Iso(G, G')`, with columns `r j`
  obtain ⟨U, hUmem, hUcol⟩ : ∃ U : Matrix (Fin n') (Fin n) ℤ, U ∈ isoMatrices G G' ∧
      ∀ j, matVec (tgtVec n G') U j = realize (tgtVec n G') (r j) :=
    ⟨_, ((isoEquiv hG hG').symm ⟨_, hu₀⟩).2, fun j =>
      (sum_isoEquiv_symm_apply hG hG' ⟨_, hu₀⟩ j).trans (hu₀b j)⟩
  have hUrat : ratMat U = Matrix.of fun i j => r j i := by
    ext i j
    have h1 : realize (tgtVec n G') (fun i => (U i j : ℚ)) = realize (tgtVec n G') (r j) := by
      rw [← hUcol j]
      simp only [realize, matVec, Rat.cast_intCast]
    exact congrFun (realize_injective hb'li h1) i
  have hread : readAnswerF (⟨n, unitVecF n, r, gs⟩ : CosetF n n') =
      some (U, gs.map fun g => g.1) := by
    rw [readAnswerF_of_eq _ rfl]
    change (intMat? (Matrix.of fun (i : Fin n') (j : Fin n) => r j i)).map
      (fun U => (U, gs.map fun g => g.1)) = _
    rw [intMat?_eq_some_iff.2 hUrat]
    rfl
  rw [hread]
  refine ⟨hUmem, ⟨gs, rfl, ?_⟩, isoMatrices_eq_image_aut hUmem⟩
  apply le_antisymm
  · -- the generators preserve the Gram matrix `G` of the standard basis
    rw [Subgroup.closure_le]
    intro g hg
    have h1 := hC.isQIsometry g hg
    rw [CosetF.gram_unitVecF] at h1
    exact h1
  · -- `g ∈ Aut(G)`: the isometry of `U g` is realized by some `h` of the group, and `g = h`
    intro g hg
    have hUg := mul_mem_isoMatrices hUmem hg
    obtain ⟨h, hh, hug⟩ := (hT (isoEquiv hG hG' ⟨U * g.1, hUg⟩).1).1
      (isoEquiv hG hG' ⟨U * g.1, hUg⟩).2
    have hmat : matVec (tgtVec n G') (U * g.1) = matVec (tgtVec n G') (U * h.1) := by
      funext j
      calc matVec (tgtVec n G') (U * g.1) j
          = (isoEquiv hG hG' ⟨U * g.1, hUg⟩).1 (srcVec G n' j) :=
            (isoEquiv_apply_srcVec hG hG' ⟨U * g.1, hUg⟩ j).symm
        _ = (isoEquiv hG hG' ⟨U * g.1, hUg⟩).1 (realize (srcVec G n') (unitVecF n j)) := by
            rw [realize_unitVecF]
        _ = realize (tgtVec n G') (CosetF.image ⟨n, unitVecF n, r, gs⟩ h j) := hug j
        _ = ∑ k, (h.1 k j : ℝ) • realize (tgtVec n G') (r k) := CosetF.realize_image _ _ h j
        _ = ∑ k, (h.1 k j : ℝ) • matVec (tgtVec n G') U k := by simp only [hUcol]
        _ = matVec (matVec (tgtVec n G') U) h.1 j := rfl
        _ = matVec (tgtVec n G') (U * h.1) j := by rw [matVec_matVec]
    have hUgh : U * g.1 = U * h.1 := matVec_injective hb'li hmat
    obtain ⟨⟨V₀, hVU, -⟩, -⟩ := hUmem
    have hgh : g.1 = h.1 := by
      calc g.1 = V₀ * U * g.1 := by rw [hVU, Matrix.one_mul]
        _ = V₀ * (U * g.1) := Matrix.mul_assoc _ _ _
        _ = V₀ * (U * h.1) := by rw [hUgh]
        _ = V₀ * U * h.1 := (Matrix.mul_assoc _ _ _).symm
        _ = h.1 := by rw [hVU, Matrix.one_mul]
    have hgh' : g = h := Units.ext hgh
    subst hgh'
    exact hh

/-- **Reading off the answer.** A valid coset of rank `d = n` over the standard basis (indexed by
`Fin d`) realizing `Iso(srcLattice G n', tgtLattice n G')` gives a correct answer. -/
theorem isCompactIso_readAnswerF_castBasisF (hG : G.PosDef) (hG' : G'.PosDef) {d : ℕ}
    (hd : d = n) {r : Fin d → Vec n'} {gs : List (GL (Fin d) ℤ)}
    (hC : CosetF.Valid G G' ⟨d, castBasisF hd, r, gs⟩)
    (hR : CosetF.Realizes (srcVec G n') (tgtVec n G') ⟨d, castBasisF hd, r, gs⟩
      (latticeSpan (srcLattice G n')) (latticeSpan (tgtLattice n G'))
      (latticeTransporter (srcLattice G n') (tgtLattice n G'))) :
    (readAnswerF (⟨d, castBasisF hd, r, gs⟩ : CosetF n n')).IsCompactIso G G' := by
  subst hd
  rw [castBasisF_rfl] at hC hR ⊢
  exact isCompactIso_readAnswerF_unitVecF hG hG' hC hR

/-- **Theorem 1, the output** (line 20 of Algorithm 1.1). For positive definite `G`, `G'`, if `T₀`
realizes `Iso(K, K')` for the input lattices `K = srcLattice G n'`, `K' = tgtLattice n G'` (in the
sense of `CosetF.OptRealizes`, for the realizations `srcVec G n'`, `tgtVec n G'`), then
`toAnswerF T₀` is a correct answer: `none` exactly when `Iso(G, G') = ∅`, and otherwise `(U, S)`
with `U ∈ Iso(G, G')`, `⟨S⟩ = Aut(G)` and `Iso(G, G') = U Aut(G)`. -/
theorem isCompactIso_toAnswerF (hG : G.PosDef) (hG' : G'.PosDef) {T₀ : Option (CosetF n n')}
    (hT : CosetF.OptRealizes G G' (srcVec G n') (tgtVec n G') T₀
      (latticeTransporter (srcLattice G n') (tgtLattice n G'))) :
    (toAnswerF T₀).IsCompactIso G G' := by
  rcases T₀ with _ | C
  · exact (isoMatrices_eq_empty_iff hG hG').2 hT
  obtain ⟨hC, hR⟩ := hT
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hd : C.d = n := by
    rw [CosetF.d_eq_finrank_of_realizes hbli hC hR, finrank_latticeSpan_srcLattice hG]
  have hK : AddSubgroup.closure (Set.range fun j => realize (srcVec G n') (castBasisF hd j)) =
      srcLattice G n' := by
    rw [range_realize_castBasisF]
    rfl
  obtain ⟨C', hC'⟩ := Option.isSome_iff_exists.1
    (CosetF.isSome_rebase_of_realizes_latticeTransporter (inner_srcVec hG) (inner_tgtVec hG')
      hbli hC hR (linearIndependent_castBasisF hd) hK)
  have hC'v := (CosetF.valid_rebase hC hC').1
  obtain ⟨r, gs, hC'eq⟩ := (CosetF.valid_rebase hC hC').2
  have hC'R := CosetF.realizes_of_rebase_eq_some hC hR hC'
  rw [toAnswerF_some_of_rebase_eq_some hd hC']
  subst hC'eq
  exact isCompactIso_readAnswerF_castBasisF hG hG' hd hC'v hC'R

/-- **Theorem 1, the output, for the top-level call**: the same as `isCompactIso_toAnswerF`, with
the input lattices given as `latticeOf` of the input bases `inputBasisF n`, `inputBasisF n'`. -/
theorem isCompactIso_toAnswerF_of_inputBasisF (hG : G.PosDef) (hG' : G'.PosDef)
    {T₀ : Option (CosetF n n')}
    (hT : CosetF.OptRealizes G G' (srcVec G n') (tgtVec n G') T₀
      (latticeTransporter (latticeOf (srcVec G n') (inputBasisF n))
        (latticeOf (tgtVec n G') (inputBasisF n')))) :
    (toAnswerF T₀).IsCompactIso G G' := by
  rw [latticeOf_inputBasisF_srcVec, latticeOf_inputBasisF_tgtVec] at hT
  exact isCompactIso_toAnswerF hG hG' hT

/-! ### The empty case -/

/-- **The empty case, lattices**: `T₀ = none` exactly when `Iso(K, K') = ∅`. -/
theorem optRealizes_eq_none_iff_latticeTransporter_eq_empty (hG : G.PosDef) (hG' : G'.PosDef)
    {T₀ : Option (CosetF n n')}
    (hT : CosetF.OptRealizes G G' (srcVec G n') (tgtVec n G') T₀
      (latticeTransporter (srcLattice G n') (tgtLattice n G'))) :
    T₀ = none ↔ latticeTransporter (srcLattice G n') (tgtLattice n G') = ∅ :=
  hT.eq_none_iff (inner_srcVec hG) (inner_tgtVec hG')

/-- **The empty case, the bridge**: `Iso(K, K') = ∅` exactly when `Iso(G, G') = ∅`. -/
theorem latticeTransporter_eq_empty_iff_isoMatrices_eq_empty (hG : G.PosDef) (hG' : G'.PosDef) :
    latticeTransporter (srcLattice G n') (tgtLattice n G') = ∅ ↔ isoMatrices G G' = ∅ :=
  (isoMatrices_eq_empty_iff hG hG').symm

/-- **The empty case**: `T₀ = none` iff `Iso(K, K') = ∅` iff `Iso(G, G') = ∅`; this is the
combined equivalence. -/
theorem optRealizes_eq_none_iff_isoMatrices_eq_empty (hG : G.PosDef) (hG' : G'.PosDef)
    {T₀ : Option (CosetF n n')}
    (hT : CosetF.OptRealizes G G' (srcVec G n') (tgtVec n G') T₀
      (latticeTransporter (srcLattice G n') (tgtLattice n G'))) :
    T₀ = none ↔ isoMatrices G G' = ∅ :=
  (optRealizes_eq_none_iff_latticeTransporter_eq_empty hG hG' hT).trans
    (latticeTransporter_eq_empty_iff_isoMatrices_eq_empty hG hG')

/-- **The empty case, the answer**: `toAnswerF T₀ = none` exactly when `Iso(G, G') = ∅`. -/
theorem toAnswerF_eq_none_iff (hG : G.PosDef) (hG' : G'.PosDef) {T₀ : Option (CosetF n n')}
    (hT : CosetF.OptRealizes G G' (srcVec G n') (tgtVec n G') T₀
      (latticeTransporter (srcLattice G n') (tgtLattice n G'))) :
    toAnswerF T₀ = none ↔ isoMatrices G G' = ∅ := by
  have h := isCompactIso_toAnswerF hG hG' hT
  constructor
  · intro h0
    rw [h0] at h
    exact h
  · intro h0
    rcases h1 : toAnswerF T₀ with _ | ⟨U, S⟩
    · rfl
    · rw [h1] at h
      have hU := h.1
      rw [h0] at hU
      exact absurd hU (Set.notMem_empty U)

/-- **The empty case, the answer and the coset**: `toAnswerF T₀ = none` exactly when `T₀ = none`. -/
theorem toAnswerF_eq_none_iff_eq_none (hG : G.PosDef) (hG' : G'.PosDef)
    {T₀ : Option (CosetF n n')}
    (hT : CosetF.OptRealizes G G' (srcVec G n') (tgtVec n G') T₀
      (latticeTransporter (srcLattice G n') (tgtLattice n G'))) :
    toAnswerF T₀ = none ↔ T₀ = none :=
  (toAnswerF_eq_none_iff hG hG' hT).trans
    (optRealizes_eq_none_iff_isoMatrices_eq_empty hG hG' hT).symm

/-! ### Composition with Proposition 1 -/

/-- **Theorem 1 at Level F, conditional on the finite solver.** If the finite solver `S` realizes
`Iso(Xr, X'r)` on every pair of shells of the two projection chains of the input lattices
(the hypothesis of Proposition 1, `optRealizes_latticeStepF`), then converting the output of the
top-level lattice call `latticeStepF F H O S G G' (inputBasisF n) (inputBasisF n')` gives a
correct answer. -/
theorem isCompactIso_toAnswerF_latticeStepF [DecidableEq (EuclideanSpace ℝ (Fin (n + n')))]
    (F : PointFilter) (H : HermiteOracle) (O : VoronoiOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (hG : G.PosDef) (hG' : G'.PosDef)
    (hS : ∀ p ∈ (shellChainF H O G n (inputBasisF n)).zip (shellChainF H O G' n (inputBasisF n')),
      CosetF.OptRealizes G G' (srcVec G n') (tgtVec n G') (S n p.1.1 p.1.2 p.2.1 p.2.2)
        (pointTransporter (p.1.1.map (realize (srcVec G n'))).toFinset
          (p.2.1.map (realize (tgtVec n G'))).toFinset)) :
    (toAnswerF (latticeStepF F H O S G G' (inputBasisF n) (inputBasisF n'))).IsCompactIso G G' :=
  isCompactIso_toAnswerF_of_inputBasisF hG hG'
    (optRealizes_latticeStepF F H O S (isRationalForm_pairForm hG hG')
      (isRationalForm_pairForm hG hG') (inner_srcVec hG) (inner_tgtVec hG')
      (fun i => srcVec_mem_pairForm i) (fun j => tgtVec_mem_pairForm j)
      (linearIndependent_srcVec hG) (linearIndependent_tgtVec hG')
      (linearIndependent_inputBasisF n) (linearIndependent_inputBasisF n')
      (by rw [length_inputBasisF]; exact hS))

end Conversion

end SingleExponentialLIP.Algorithm
