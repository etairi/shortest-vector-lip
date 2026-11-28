import SingleExponentialLIP.Algorithm.Interfaces
import SingleExponentialLIP.Algorithm.BaseCosets
import SingleExponentialLIP.Algorithm.ShortestShellF

/-!
# Gluing compact cosets at Level F (Lemma 5)

Lemma 5 of the paper (*Gluing specified pieces*): for finite point lists `Pᵢ`, `Pᵢ'` and compact
cosets `Cᵢ ⊆ Iso(Pᵢ, Pᵢ')` (or empty sets), with `Vᵢ = ⟨Pᵢ⟩` and `V = Σᵢ Vᵢ`, compute the compact
set `{f : V → V' isometric : f|Vᵢ ∈ Cᵢ for all i}`. This module implements the paper's proof as
computable Level-F functions and proves them correct for every point filter (`PointFilter`,
Corollary 1), membership oracle and Hermite oracle meeting their specifications.

## The algorithm

* **External sums.** Coordinates `Vec (n + n)` with the embeddings `extInl x = (x, 0)`,
  `extInr y = (0, y)`, the addition map `extAdd`, and the block-diagonal metric
  `extGram G = fromBlocks G 0 0 G`. The external product `extProd C₁ C₂` is `CosetF.prod` of the
  embedded cosets (reference lattice `ℤ src₁ ⊕ ℤ src₂`, block-diagonal generators); it is valid
  with no orthogonality hypothesis (`valid_extProd`) and has a positive definite Gram matrix
  (`posDef_gram_extProd`).
* **Records.** `pairRecords`: the ordered records `((x, 0), (0, y))` for `x ∈ P₁`, `y ∈ P₂`, colored
  by the index of `⟨x, y⟩` in the common value list `glueValues` of both sides, so that equal colors
  mean equal values.
* **Two pieces** (`glue2F`): filter `extProd C₁ C₂` by the records with the point filter, then
  descend the surviving coset `(f₁, f₂) H` through the addition map (`descendF`): the reference
  basis is the integral basis `spanBasis H (P₁ ++ P₂)` of `ℤ(P₁ ∪ P₂)` (Lemma 1), the
  representative images are `f (B j) = a' ((f₁ ⊕ f₂) z)` for any `z` with `a z = B j`
  (`glueApply`, exact solving in `src₁ ++ src₂`), and the generators are the matrices of the
  descended automorphisms `h̄` in that basis (`relGL`), pruned by strict enlargement (`matPrune`).
* **`k` pieces** (`glueF`): `k = 0` gives the zero map `zeroCosetF`; an empty constraint gives
  `none`; otherwise the first `k` pieces are glued, with the concatenation of their point lists as
  the point list of the first factor, and then glued with the last piece.

## Main results

* `recordsMatch_pairRecords_iff`: for pairs carrying the points onto the primed points, the record
  test is exactly the preservation of all cross products `⟨x, y⟩`.
* `exists_subIso_sup_of_cross`: the mathematical core (as `exists_glue` of `Geometry/Gluing.lean`,
  for two pieces): isometries of the pieces preserving the cross products glue to an isometry of
  `V₁ ⊔ V₂`; uniqueness by `SubIso.eqOn_sup`.
* `exists_gl_colComb_of_image_eq`: an isometry permuting a finite point set has an integral
  unimodular matrix in any basis of the integer span of the points.
* `glue2F_spec` (**Lemma 5 for two pieces**): `glue2F` returns `none` exactly when the glued set
  `glueSet T₁ T₂` is empty, and otherwise a valid compact coset realizing it, with at most
  `⌊log₂ 3^(d²)⌋` generators. `mem_glueSet_iff_restrict` writes the glued set with
  `SubIso.restrict` as in the paper. `glue2F_eq_some_iff` exposes the output's reference basis.
* The steps of its proof are public, under the hypotheses `GlueHyp` of Lemma 5 for two pieces:
  the record test (`GlueHyp.recordsMatch_iff`, `GlueHyp.filter_spec`), the glued representative
  (`GlueHyp.exists_rep`), and the descent (`GlueHyp.exists_descIso`, `GlueHyp.image_descIso`,
  `GlueHyp.span_basis`, `GlueHyp.basis_mem_span`, `descGen_isQIsometry`, `GlueHyp.descendF_spec`,
  `GlueHyp.glue2F_eq_some`), for reuse in the cost analysis (`Cost/Step5Heights.lean`).
* `glueF_spec` (**Lemma 5**): the same for `k` pieces and `gluedSet T`, on `⨆ i, W i`
  (`mem_gluedSet_iff_restrict`); `glueF_eq_none_of_eq_none`: an empty constraint gives `none`.
* Bounds: `extProd_d_le` (the external sum has rank at most `2n`), `length_pairRecords`
  (`|P₁| · |P₂|` records), and the generator bounds in the two specifications.

## Design notes

* The paper's hypothesis `Cᵢ ⊆ Iso(Pᵢ, Pᵢ')` is the hypothesis that every member of `Tᵢ` carries the
  realized `Pᵢ` onto the realized `Pᵢ'`. It is needed twice: a pair that preserves the cross
  products but moves a point of `Pᵢ` outside `Pᵢ'` fails the record test, and the descended
  automorphisms are integral on `ℤ(P₁ ∪ P₂)` because they permute `P₁ ∪ P₂`.
* The reference lattice of the output is `ℤ(P₁ ∪ P₂)`, with an integral basis from the Hermite
  oracle. A `ℚ`-basis selected among the points would not do: the descended group permutes the
  points, hence preserves `ℤ(P₁ ∪ P₂)`, but in general not the lattice of a selected sub-basis.
  For example, in `ℚ³` with the standard form, `P = [e₁, e₂, e₁ + e₂ + 2e₃, e₃, 2e₁ + e₂ + e₃]` is
  permuted by the swap `e₁ ↔ e₃`, while greedy selection gives `B = [e₁, e₂, e₁ + e₂ + 2e₃]` and
  `e₃ = (B₃ − B₁ − B₂)/2 ∉ ℤB`. The output basis depends only on the source points, so the outputs
  for different constraints on the same pieces share their reference basis.
-/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace Matrix
open Submodule

variable {n n' : ℕ}

/-! ### External orthogonal sums -/

section External

/-- The first block `x` of `(x, y) ∈ Vec (n + n)`. -/
def extFst : Vec (n + n) →ₗ[ℚ] Vec n where
  toFun z i := z (Fin.castAdd n i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The second block `y` of `(x, y) ∈ Vec (n + n)`. -/
def extSnd : Vec (n + n) →ₗ[ℚ] Vec n where
  toFun z i := z (Fin.natAdd n i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The embedding `x ↦ (x, 0)` of the first summand. -/
def extInl : Vec n →ₗ[ℚ] Vec (n + n) where
  toFun x := Fin.append x 0
  map_add' x y := by
    funext k
    induction k using Fin.addCases with
    | left i => simp only [Fin.append_left, Pi.add_apply]
    | right i => simp only [Fin.append_right, Pi.add_apply, Pi.zero_apply, add_zero]
  map_smul' c x := by
    funext k
    induction k using Fin.addCases with
    | left i => simp only [Fin.append_left, Pi.smul_apply, RingHom.id_apply]
    | right i => simp only [Fin.append_right, Pi.smul_apply, Pi.zero_apply, smul_zero,
        RingHom.id_apply]

/-- The embedding `y ↦ (0, y)` of the second summand. -/
def extInr : Vec n →ₗ[ℚ] Vec (n + n) where
  toFun y := Fin.append 0 y
  map_add' x y := by
    funext k
    induction k using Fin.addCases with
    | left i => simp only [Fin.append_left, Pi.add_apply, Pi.zero_apply, add_zero]
    | right i => simp only [Fin.append_right, Pi.add_apply]
  map_smul' c x := by
    funext k
    induction k using Fin.addCases with
    | left i => simp only [Fin.append_left, Pi.smul_apply, Pi.zero_apply, smul_zero,
        RingHom.id_apply]
    | right i => simp only [Fin.append_right, Pi.smul_apply, RingHom.id_apply]

/-- The addition map `a(x, y) = x + y` of the external sum. -/
def extAdd : Vec (n + n) →ₗ[ℚ] Vec n := extFst + extSnd

/-- The entries of the first block. -/
@[simp] theorem extFst_apply (z : Vec (n + n)) (i : Fin n) : extFst z i = z (Fin.castAdd n i) :=
  rfl

/-- The entries of the second block. -/
@[simp] theorem extSnd_apply (z : Vec (n + n)) (i : Fin n) : extSnd z i = z (Fin.natAdd n i) :=
  rfl

/-- `(x, 0)` as an appended vector. -/
theorem extInl_apply (x : Vec n) : extInl x = Fin.append x 0 :=
  rfl

/-- `(0, y)` as an appended vector. -/
theorem extInr_apply (y : Vec n) : extInr y = Fin.append 0 y :=
  rfl

/-- The first block of `(x, 0)` is `x`. -/
@[simp] theorem extFst_inl (x : Vec n) : extFst (extInl x) = x := by
  funext i
  rw [extFst_apply, extInl_apply, Fin.append_left]

/-- The second block of `(x, 0)` vanishes. -/
@[simp] theorem extSnd_inl (x : Vec n) : extSnd (extInl x) = 0 := by
  funext i
  rw [extSnd_apply, extInl_apply, Fin.append_right]

/-- The first block of `(0, y)` vanishes. -/
@[simp] theorem extFst_inr (y : Vec n) : extFst (extInr y) = 0 := by
  funext i
  rw [extFst_apply, extInr_apply, Fin.append_left]

/-- The second block of `(0, y)` is `y`. -/
@[simp] theorem extSnd_inr (y : Vec n) : extSnd (extInr y) = y := by
  funext i
  rw [extSnd_apply, extInr_apply, Fin.append_right]

/-- The addition map is the sum of the blocks. -/
@[simp] theorem extAdd_apply (z : Vec (n + n)) : extAdd z = extFst z + extSnd z :=
  rfl

/-- `a(x, 0) = x`. -/
@[simp] theorem extAdd_inl (x : Vec n) : extAdd (extInl x) = x := by
  rw [extAdd_apply, extFst_inl, extSnd_inl, add_zero]

/-- `a(0, y) = y`. -/
@[simp] theorem extAdd_inr (y : Vec n) : extAdd (extInr y) = y := by
  rw [extAdd_apply, extFst_inr, extSnd_inr, zero_add]

/-- The first embedding is injective. -/
theorem extInl_injective : Function.Injective (extInl (n := n)) := fun x y h => by
  rw [← extFst_inl x, h, extFst_inl]

/-- The second embedding is injective. -/
theorem extInr_injective : Function.Injective (extInr (n := n)) := fun x y h => by
  rw [← extSnd_inr x, h, extSnd_inr]

/-- The block-diagonal metric `diag(G, G)` of the external sum (`fromBlocks G 0 0 G`, indexed by
`Fin (n + n)`). -/
def extGram (G : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin (n + n)) (Fin (n + n)) ℚ :=
  (Matrix.fromBlocks G 0 0 G).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The external metric is the sum of the metrics of the two blocks. -/
theorem form_extGram (G : Matrix (Fin n) (Fin n) ℚ) (z w : Vec (n + n)) :
    form (extGram G) z w = form G (extFst z) (extFst w) + form G (extSnd z) (extSnd w) := by
  simp only [form, dotProduct, Matrix.mulVec, Fin.sum_univ_add, extGram, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, extFst_apply, extSnd_apply]

private theorem glue_form_zero_left (G : Matrix (Fin n) (Fin n) ℚ) (y : Vec n) :
    form G 0 y = 0 := by
  simp [form]

private theorem glue_form_zero_right (G : Matrix (Fin n) (Fin n) ℚ) (x : Vec n) :
    form G x 0 = 0 := by
  simp [form]

/-- The external metric on the first summand is `G`. -/
@[simp] theorem form_extGram_inl_inl (G : Matrix (Fin n) (Fin n) ℚ) (x y : Vec n) :
    form (extGram G) (extInl x) (extInl y) = form G x y := by
  rw [form_extGram, extFst_inl, extFst_inl, extSnd_inl, extSnd_inl, glue_form_zero_left,
    add_zero]

/-- The two summands of the external sum are orthogonal. -/
@[simp] theorem form_extGram_inl_inr (G : Matrix (Fin n) (Fin n) ℚ) (x y : Vec n) :
    form (extGram G) (extInl x) (extInr y) = 0 := by
  rw [form_extGram, extFst_inl, extFst_inr, extSnd_inl, extSnd_inr, glue_form_zero_left,
    glue_form_zero_right, add_zero]

/-- The two summands of the external sum are orthogonal. -/
@[simp] theorem form_extGram_inr_inl (G : Matrix (Fin n) (Fin n) ℚ) (x y : Vec n) :
    form (extGram G) (extInr x) (extInl y) = 0 := by
  rw [form_extGram, extFst_inr, extFst_inl, extSnd_inr, extSnd_inl, glue_form_zero_left,
    glue_form_zero_right, add_zero]

/-- The external metric on the second summand is `G`. -/
@[simp] theorem form_extGram_inr_inr (G : Matrix (Fin n) (Fin n) ℚ) (x y : Vec n) :
    form (extGram G) (extInr x) (extInr y) = form G x y := by
  rw [form_extGram, extFst_inr, extFst_inr, extSnd_inr, extSnd_inr, glue_form_zero_left,
    zero_add]

end External

/-- `z = (z₁, 0) + (0, z₂)`. -/
theorem extInl_add_extInr (z : Vec (n + n)) : extInl (extFst z) + extInr (extSnd z) = z := by
  funext k
  induction k using Fin.addCases with
  | left i =>
    rw [Pi.add_apply, extInl_apply, extInr_apply, Fin.append_left, Fin.append_left, Pi.zero_apply,
      add_zero, extFst_apply]
  | right i =>
    rw [Pi.add_apply, extInl_apply, extInr_apply, Fin.append_right, Fin.append_right,
      Pi.zero_apply, zero_add, extSnd_apply]

/-- Families `(v₁ i, 0)`, `(0, v₂ j)` built from independent families are independent. -/
theorem linearIndependent_extAppend {d₁ d₂ : ℕ} {v₁ : Fin d₁ → Vec n} {v₂ : Fin d₂ → Vec n}
    (h₁ : LinearIndependent ℚ v₁) (h₂ : LinearIndependent ℚ v₂) :
    LinearIndependent ℚ (Fin.append (fun i => extInl (v₁ i)) (fun i => extInr (v₂ i))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 := congrArg extFst hc
  have h2 := congrArg extSnd hc
  rw [map_sum, Fin.sum_univ_add, map_zero] at h1 h2
  simp only [map_smul, Fin.append_left, Fin.append_right, extFst_inl, extFst_inr, extSnd_inl,
    extSnd_inr, smul_zero, Finset.sum_const_zero, add_zero, zero_add] at h1 h2
  intro k
  induction k using Fin.addCases with
  | left i => exact Fintype.linearIndependent_iff.1 h₁ _ h1 i
  | right i => exact Fintype.linearIndependent_iff.1 h₂ _ h2 i

/-! ### Positivity of the metric -/

section Positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ}

private theorem glue_form_comm (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (x y : Vec n) :
    form G x y = form G y x := by
  have h : (form G x y : ℝ) = (form G y x : ℝ) := by
    rw [← inner_realize hb, ← inner_realize hb, real_inner_comm]
  exact_mod_cast h

private theorem glue_form_self_nonneg (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (x : Vec n) :
    0 ≤ form G x x := by
  have h : (0 : ℝ) ≤ (form G x x : ℝ) := by
    rw [← inner_realize hb]
    exact real_inner_self_nonneg
  exact_mod_cast h

private theorem glue_form_self_pos (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {x : Vec n} (hx : x ≠ 0) : 0 < form G x x := by
  have hne : realize b x ≠ 0 := fun h =>
    hx (realize_injective hbli (h.trans (realize_zero b).symm))
  have h : (0 : ℝ) < (form G x x : ℝ) := by
    rw [← inner_realize hb, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hne) 2
  exact_mod_cast h

end Positivity

/-! ### The external product coset -/

section ExtProd

/-- `C` with source and target embedded as first summands, `x ↦ (x, 0)`. -/
abbrev CosetF.extL (C : CosetF n n') : CosetF (n + n) (n' + n') :=
  ⟨C.d, fun i => extInl (C.src i), fun i => extInl (C.rep i), C.gens⟩

/-- `C` with source and target embedded as second summands, `y ↦ (0, y)`. -/
abbrev CosetF.extR (C : CosetF n n') : CosetF (n + n) (n' + n') :=
  ⟨C.d, fun i => extInr (C.src i), fun i => extInr (C.rep i), C.gens⟩

/-- **The external product** `C₁ ⊕ C₂` of Lemma 5's proof: the coset of the pairs `(f₁, f₂)` on
the external orthogonal sum `V₁ ⊕ V₂` (metric `extGram G`), with reference basis `(src₁ i, 0)`,
`(0, src₂ j)` of `ℤ src₁ ⊕ ℤ src₂`, images `(rep₁ i, 0)`, `(0, rep₂ j)`, and the block-diagonal
generators of `CosetF.prod`. -/
abbrev extProd (C₁ C₂ : CosetF n n') : CosetF (n + n) (n' + n') :=
  C₁.extL.prod C₂.extR

variable {C₁ C₂ : CosetF n n'}

/-- The first block of the external reference basis: `(src₁ i, 0)`. -/
theorem extProd_src_castAdd (i : Fin C₁.d) :
    (extProd C₁ C₂).src (Fin.castAdd C₂.d i) = extInl (C₁.src i) :=
  CosetF.prod_src_castAdd (C₁ := C₁.extL) (C₂ := C₂.extR) i

/-- The second block of the external reference basis: `(0, src₂ i)`. -/
theorem extProd_src_natAdd (i : Fin C₂.d) :
    (extProd C₁ C₂).src (Fin.natAdd C₁.d i) = extInr (C₂.src i) :=
  CosetF.prod_src_natAdd (C₁ := C₁.extL) (C₂ := C₂.extR) i

/-- The first block of the external representative images: `(rep₁ i, 0)`. -/
theorem extProd_rep_castAdd (i : Fin C₁.d) :
    (extProd C₁ C₂).rep (Fin.castAdd C₂.d i) = extInl (C₁.rep i) :=
  CosetF.prod_rep_castAdd (C₁ := C₁.extL) (C₂ := C₂.extR) i

/-- The second block of the external representative images: `(0, rep₂ i)`. -/
theorem extProd_rep_natAdd (i : Fin C₂.d) :
    (extProd C₁ C₂).rep (Fin.natAdd C₁.d i) = extInr (C₂.rep i) :=
  CosetF.prod_rep_natAdd (C₁ := C₁.extL) (C₂ := C₂.extR) i

/-- The images of `a ∘ g` for the embedded coset are the embedded images. -/
theorem CosetF.image_extL (C : CosetF n n') (g : GL (Fin C.d) ℤ) (i : Fin C.d) :
    C.extL.image g i = extInl (C.image g i) := by
  show ∑ k, (g.1 k i : ℚ) • extInl (C.rep k) = extInl (∑ k, (g.1 k i : ℚ) • C.rep k)
  rw [map_sum]
  simp only [map_smul]

/-- The images of `a ∘ g` for the embedded coset are the embedded images. -/
theorem CosetF.image_extR (C : CosetF n n') (g : GL (Fin C.d) ℤ) (i : Fin C.d) :
    C.extR.image g i = extInr (C.image g i) := by
  show ∑ k, (g.1 k i : ℚ) • extInr (C.rep k) = extInr (∑ k, (g.1 k i : ℚ) • C.rep k)
  rw [map_sum]
  simp only [map_smul]

/-- The source images of `g` for the embedded coset are the embedded images. -/
theorem CosetF.srcImage_extL (C : CosetF n n') (g : GL (Fin C.d) ℤ) (i : Fin C.d) :
    C.extL.srcImage g i = extInl (C.srcImage g i) := by
  show ∑ k, (g.1 k i : ℚ) • extInl (C.src k) = extInl (∑ k, (g.1 k i : ℚ) • C.src k)
  rw [map_sum]
  simp only [map_smul]

/-- The source images of `g` for the embedded coset are the embedded images. -/
theorem CosetF.srcImage_extR (C : CosetF n n') (g : GL (Fin C.d) ℤ) (i : Fin C.d) :
    C.extR.srcImage g i = extInr (C.srcImage g i) := by
  show ∑ k, (g.1 k i : ℚ) • extInr (C.src k) = extInr (∑ k, (g.1 k i : ℚ) • C.src k)
  rw [map_sum]
  simp only [map_smul]

/-- `(f₁ ⊕ f₂)(src₁ i, 0) = (f₁ src₁ i, 0)`. -/
theorem extProd_image_castAdd (g₁ : GL (Fin C₁.d) ℤ) (g₂ : GL (Fin C₂.d) ℤ) (i : Fin C₁.d) :
    (extProd C₁ C₂).image (blockGL g₁ g₂) (Fin.castAdd C₂.d i) = extInl (C₁.image g₁ i) := by
  rw [CosetF.image_prod_castAdd (C₁ := C₁.extL) (C₂ := C₂.extR)]
  exact C₁.image_extL g₁ i

/-- `(f₁ ⊕ f₂)(0, src₂ i) = (0, f₂ src₂ i)`. -/
theorem extProd_image_natAdd (g₁ : GL (Fin C₁.d) ℤ) (g₂ : GL (Fin C₂.d) ℤ) (i : Fin C₂.d) :
    (extProd C₁ C₂).image (blockGL g₁ g₂) (Fin.natAdd C₁.d i) = extInr (C₂.image g₂ i) := by
  rw [CosetF.image_prod_natAdd (C₁ := C₁.extL) (C₂ := C₂.extR)]
  exact C₂.image_extR g₂ i

/-- `(g₁ ⊕ g₂)(src₁ i, 0) = (g₁ src₁ i, 0)`. -/
theorem extProd_srcImage_castAdd (g₁ : GL (Fin C₁.d) ℤ) (g₂ : GL (Fin C₂.d) ℤ) (i : Fin C₁.d) :
    (extProd C₁ C₂).srcImage (blockGL g₁ g₂) (Fin.castAdd C₂.d i) =
      extInl (C₁.srcImage g₁ i) := by
  rw [CosetF.srcImage_prod_castAdd (C₁ := C₁.extL) (C₂ := C₂.extR)]
  exact C₁.srcImage_extL g₁ i

/-- `(g₁ ⊕ g₂)(0, src₂ i) = (0, g₂ src₂ i)`. -/
theorem extProd_srcImage_natAdd (g₁ : GL (Fin C₁.d) ℤ) (g₂ : GL (Fin C₂.d) ℤ) (i : Fin C₂.d) :
    (extProd C₁ C₂).srcImage (blockGL g₁ g₂) (Fin.natAdd C₁.d i) =
      extInr (C₂.srcImage g₂ i) := by
  rw [CosetF.srcImage_prod_natAdd (C₁ := C₁.extL) (C₂ := C₂.extR)]
  exact C₂.srcImage_extR g₂ i

/-- The group of the external product consists of the pairs `diag(g₁, g₂)`. -/
theorem mem_extProd_group {g : GL (Fin (C₁.d + C₂.d)) ℤ} :
    g ∈ (extProd C₁ C₂).group ↔ ∃ g₁ ∈ C₁.group, ∃ g₂ ∈ C₂.group, blockGL g₁ g₂ = g :=
  CosetF.mem_group_prod (C₁ := C₁.extL) (C₂ := C₂.extR)

/-- Block-diagonal elements of `GL` determine their blocks. -/
theorem blockGL_injective {a c : ℕ} {g₁ g₁' : GL (Fin a) ℤ} {g₂ g₂' : GL (Fin c) ℤ}
    (h : blockGL g₁ g₂ = blockGL g₁' g₂') : g₁ = g₁' ∧ g₂ = g₂' := by
  have h' : (blockGL g₁ g₂).1 = (blockGL g₁' g₂').1 := congrArg Units.val h
  rw [blockGL_val, blockGL_val] at h'
  refine ⟨Units.ext ?_, Units.ext ?_⟩
  · ext i j
    have := congrFun (congrFun h' (Fin.castAdd c i)) (Fin.castAdd c j)
    rwa [blockMat_castAdd_castAdd, blockMat_castAdd_castAdd] at this
  · ext i j
    have := congrFun (congrFun h' (Fin.natAdd a i)) (Fin.natAdd a j)
    rwa [blockMat_natAdd_natAdd, blockMat_natAdd_natAdd] at this

/-- Block-diagonal elements multiply blockwise. -/
theorem blockGL_mul {a c : ℕ} (g₁ h₁ : GL (Fin a) ℤ) (g₂ h₂ : GL (Fin c) ℤ) :
    blockGL g₁ g₂ * blockGL h₁ h₂ = blockGL (g₁ * h₁) (g₂ * h₂) :=
  (blockHom.map_mul (g₁, g₂) (h₁, h₂)).symm

/-- Block-diagonal elements invert blockwise. -/
theorem blockGL_inv {a c : ℕ} (g₁ : GL (Fin a) ℤ) (g₂ : GL (Fin c) ℤ) :
    (blockGL g₁ g₂)⁻¹ = blockGL g₁⁻¹ g₂⁻¹ :=
  (blockHom.map_inv (g₁, g₂)).symm

/-- `diag(1, 1) = 1`. -/
theorem blockGL_one {a c : ℕ} : blockGL (1 : GL (Fin a) ℤ) (1 : GL (Fin c) ℤ) = 1 :=
  blockHom.map_one

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- Block-diagonal pairs of isometries are isometries of the external product. -/
theorem isQIsometry_extProd {g₁ : GL (Fin C₁.d) ℤ} {g₂ : GL (Fin C₂.d) ℤ}
    (h₁ : IsQIsometry (C₁.gram G) g₁) (h₂ : IsQIsometry (C₂.gram G) g₂) :
    IsQIsometry ((extProd C₁ C₂).gram (extGram G)) (blockGL g₁ g₂) := by
  rw [CosetF.isQIsometry_iff_form_srcImage] at h₁ h₂ ⊢
  intro i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [extProd_srcImage_castAdd, extProd_srcImage_castAdd, extProd_src_castAdd,
        extProd_src_castAdd, form_extGram_inl_inl, form_extGram_inl_inl, h₁]
    | right j =>
      rw [extProd_srcImage_castAdd, extProd_srcImage_natAdd, extProd_src_castAdd,
        extProd_src_natAdd, form_extGram_inl_inr, form_extGram_inl_inr]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [extProd_srcImage_natAdd, extProd_srcImage_castAdd, extProd_src_natAdd,
        extProd_src_castAdd, form_extGram_inr_inl, form_extGram_inr_inl]
    | right j =>
      rw [extProd_srcImage_natAdd, extProd_srcImage_natAdd, extProd_src_natAdd,
        extProd_src_natAdd, form_extGram_inr_inr, form_extGram_inr_inr, h₂]

/-- **Validity of the external product** (no orthogonality hypothesis: the summands of the
external sum are orthogonal by construction). -/
theorem valid_extProd (hC₁ : C₁.Valid G G') (hC₂ : C₂.Valid G G') :
    (extProd C₁ C₂).Valid (extGram G) (extGram G') where
  linearIndependent := linearIndependent_extAppend hC₁.linearIndependent hC₂.linearIndependent
  form_rep i j := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [extProd_rep_castAdd, extProd_rep_castAdd, extProd_src_castAdd, extProd_src_castAdd,
          form_extGram_inl_inl, form_extGram_inl_inl, hC₁.form_rep]
      | right j =>
        rw [extProd_rep_castAdd, extProd_rep_natAdd, extProd_src_castAdd, extProd_src_natAdd,
          form_extGram_inl_inr, form_extGram_inl_inr]
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [extProd_rep_natAdd, extProd_rep_castAdd, extProd_src_natAdd, extProd_src_castAdd,
          form_extGram_inr_inl, form_extGram_inr_inl]
      | right j =>
        rw [extProd_rep_natAdd, extProd_rep_natAdd, extProd_src_natAdd, extProd_src_natAdd,
          form_extGram_inr_inr, form_extGram_inr_inr, hC₂.form_rep]
  isQIsometry g hg := by
    have h1 : ∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ), IsQIsometry Q 1 := fun Q =>
      isQIsometry_iff_mem_aut.2 (aut Q).one_mem
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨g₁, hg₁, rfl⟩ := List.mem_map.1 hg
      exact isQIsometry_extProd (hC₁.isQIsometry g₁ hg₁) (h1 _)
    · obtain ⟨g₂, hg₂, rfl⟩ := List.mem_map.1 hg
      exact isQIsometry_extProd (h1 _) (hC₂.isQIsometry g₂ hg₂)

/-- **Dimension bound** (Lemma 5): the external sum of two pieces of the `n`-dimensional source
space has rank at most `2n` (its coordinates are `Vec (n + n)`). -/
theorem extProd_d_le (h₁ : LinearIndependent ℚ C₁.src) (h₂ : LinearIndependent ℚ C₂.src) :
    (extProd C₁ C₂).d ≤ 2 * n := by
  have e₁ := h₁.fintype_card_le_finrank
  have e₂ := h₂.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at e₁ e₂
  show C₁.d + C₂.d ≤ 2 * n
  omega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : Fin n → E}

/-- The Gram matrix of the external reference basis is positive definite. -/
theorem posDef_gram_extProd (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (h₁ : LinearIndependent ℚ C₁.src)
    (h₂ : LinearIndependent ℚ C₂.src) : ((extProd C₁ C₂).gram (extGram G)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [star_trivial, CosetF.gram_apply, CosetF.gram_apply, form_extGram, form_extGram,
      glue_form_comm hb (extFst _), glue_form_comm hb (extSnd _)]
  · rw [star_trivial, CosetF.dotProduct_gram_mulVec, form_extGram]
    set z := ∑ k, x k • (extProd C₁ C₂).src k with hzdef
    have hz : z ≠ 0 := fun h0 => hx (funext fun k =>
      Fintype.linearIndependent_iff.1 (linearIndependent_extAppend h₁ h₂) x h0 k)
    by_cases hf : extFst z = 0
    · have hs : extSnd z ≠ 0 := fun hs => hz (by
        rw [← extInl_add_extInr z, hf, hs, map_zero, map_zero, add_zero])
      rw [hf, glue_form_zero_left, zero_add]
      exact glue_form_self_pos hb hbli hs
    · exact add_pos_of_pos_of_nonneg (glue_form_self_pos hb hbli hf)
        (glue_form_self_nonneg hb _)

end ExtProd


/-! ### Cross-product records -/

section Records

/-- The cross values `⟨x, y⟩` for `x ∈ P₁`, `y ∈ P₂`. -/
def crossValues (G : Matrix (Fin n) (Fin n) ℚ) (P₁ P₂ : List (Vec n)) : List ℚ :=
  P₁.flatMap fun x => P₂.map fun y => form G x y

/-- **The cross-product records** of Lemma 5: the ordered pairs `((x, 0), (0, y))` of the external
sum, for `x ∈ P₁`, `y ∈ P₂`, with color the index of `⟨x, y⟩` in the value list `vals`. -/
def pairRecords (G : Matrix (Fin n) (Fin n) ℚ) (vals : List ℚ) (P₁ P₂ : List (Vec n)) :
    List (Record (n + n)) :=
  P₁.flatMap fun x => P₂.map fun y => (vals.idxOf (form G x y), [extInl x, extInr y])

/-- **Record count**: `|P₁| · |P₂|` records. -/
theorem length_pairRecords (G : Matrix (Fin n) (Fin n) ℚ) (vals : List ℚ) (P₁ P₂ : List (Vec n)) :
    (pairRecords G vals P₁ P₂).length = P₁.length * P₂.length := by
  rw [pairRecords, List.length_flatMap]
  simp only [List.length_map]
  induction P₁ with
  | nil => simp
  | cons x P ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- The members of the record list. -/
theorem mem_pairRecords {G : Matrix (Fin n) (Fin n) ℚ} {vals : List ℚ} {P₁ P₂ : List (Vec n)}
    {r : Record (n + n)} :
    r ∈ pairRecords G vals P₁ P₂ ↔
      ∃ x ∈ P₁, ∃ y ∈ P₂, (vals.idxOf (form G x y), [extInl x, extInr y]) = r := by
  simp only [pairRecords, List.mem_flatMap, List.mem_map]

/-- Each cross value occurs in the value list. -/
theorem form_mem_crossValues {G : Matrix (Fin n) (Fin n) ℚ} {P₁ P₂ : List (Vec n)} {x y : Vec n}
    (hx : x ∈ P₁) (hy : y ∈ P₂) : form G x y ∈ crossValues G P₁ P₂ :=
  List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨y, hy, rfl⟩⟩

/-- The image of `x ∈ ⟨src⟩` under the element `a ∘ g` of a compact coset (`0` if `x` lies outside
the span). -/
def CosetF.applyF (C : CosetF n n') (g : GL (Fin C.d) ℤ) (x : Vec n) : Vec n' :=
  (linApplyF C.src (C.image g) x).getD 0

/-- For an independent family, `linApplyF` combines the images with the coordinates. -/
theorem linApplyF_eq_some {d : ℕ} {src : Fin d → Vec n} (hli : LinearIndependent ℚ src)
    (m : Fin d → Vec n') {x : Vec n} {c : Fin d → ℚ} (hc : ∑ i, c i • src i = x) :
    linApplyF src m x = some (∑ i, c i • m i) := by
  rw [linApplyF, (coordsIn_eq_some_iff hli).2 hc]
  rfl

/-- For an independent reference basis, `applyF` combines the images with the coordinates. -/
theorem CosetF.applyF_eq {C : CosetF n n'} (hli : LinearIndependent ℚ C.src)
    (g : GL (Fin C.d) ℤ) {x : Vec n} {c : Fin C.d → ℚ} (hc : ∑ i, c i • C.src i = x) :
    C.applyF g x = ∑ i, c i • C.image g i := by
  rw [CosetF.applyF, linApplyF_eq_some hli _ hc]
  rfl

private theorem glue_eq_some_getD {α : Type*} {x : Option α} (h : x.isSome) (d : α) :
    x = some (x.getD d) := by
  cases x with
  | none => cases h
  | some a => rfl

private theorem glue_mapM_eq_some {α β : Type*} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self,
      glue_mapM_eq_some f g l fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

/-- If every vector of every record lies in the span, `mapRecordsF` maps every record. -/
theorem mapRecordsF_eq_some {d : ℕ} (src : Fin d → Vec n) (m : Fin d → Vec n') :
    ∀ X : List (Record n), (∀ r ∈ X, ∀ v ∈ r.2, (linApplyF src m v).isSome) →
      mapRecordsF src m X =
        some (X.map fun r => (r.1, r.2.map fun v => (linApplyF src m v).getD 0))
  | [], _ => rfl
  | r :: rs, h => by
    have h1 : r.2.mapM (linApplyF src m) = some (r.2.map fun v => (linApplyF src m v).getD 0) :=
      glue_mapM_eq_some _ _ r.2 fun v hv => glue_eq_some_getD (h r List.mem_cons_self v hv) 0
    have h2 := mapRecordsF_eq_some src m rs fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    simp only [mapRecordsF, h1, h2, List.map_cons]
    rfl

variable {C₁ C₂ : CosetF n n'}

/-- The external map `(a₁ g₁) ⊕ (a₂ g₂)` on `(x, 0)`. -/
theorem linApplyF_extProd_inl (hC₁ : LinearIndependent ℚ C₁.src)
    (hC₂ : LinearIndependent ℚ C₂.src) {x : Vec n} (hx : x ∈ span ℚ (Set.range C₁.src))
    (g₁ : GL (Fin C₁.d) ℤ) (g₂ : GL (Fin C₂.d) ℤ) :
    linApplyF (extProd C₁ C₂).src ((extProd C₁ C₂).image (blockGL g₁ g₂)) (extInl x) =
      some (extInl (C₁.applyF g₁ x)) := by
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℚ).1 hx
  have hsum : ∑ k, Fin.append c 0 k • (extProd C₁ C₂).src k = extInl x := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, add_zero]
    rw [← hc, map_sum]
    simp only [map_smul]
  rw [linApplyF_eq_some (linearIndependent_extAppend hC₁ hC₂) _ hsum,
    C₁.applyF_eq hC₁ g₁ hc, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, extProd_image_castAdd, extProd_image_natAdd,
    Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, map_sum, map_smul]

/-- The external map `(a₁ g₁) ⊕ (a₂ g₂)` on `(0, y)`. -/
theorem linApplyF_extProd_inr (hC₁ : LinearIndependent ℚ C₁.src)
    (hC₂ : LinearIndependent ℚ C₂.src) {y : Vec n} (hy : y ∈ span ℚ (Set.range C₂.src))
    (g₁ : GL (Fin C₁.d) ℤ) (g₂ : GL (Fin C₂.d) ℤ) :
    linApplyF (extProd C₁ C₂).src ((extProd C₁ C₂).image (blockGL g₁ g₂)) (extInr y) =
      some (extInr (C₂.applyF g₂ y)) := by
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℚ).1 hy
  have hsum : ∑ k, Fin.append 0 c k • (extProd C₁ C₂).src k = extInr y := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, zero_add]
    rw [← hc, map_sum]
    simp only [map_smul]
  rw [linApplyF_eq_some (linearIndependent_extAppend hC₁ hC₂) _ hsum,
    C₂.applyF_eq hC₂ g₂ hc, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, extProd_image_castAdd, extProd_image_natAdd,
    Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, map_sum, map_smul]

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')}

/-- **Lemma 5, the record test.** For pairs `(a₁ g₁, a₂ g₂)` carrying the point lists onto the
primed ones, the external map carries the cross-product records onto the primed records exactly
when it preserves all cross products `⟨x, y⟩` (`x ∈ P₁`, `y ∈ P₂`). Colors are indices in the
common value list, so equal colors mean equal values. -/
theorem recordsMatch_pairRecords_iff (hC₁ : LinearIndependent ℚ C₁.src)
    (hC₂ : LinearIndependent ℚ C₂.src) (hP₁ : ∀ x ∈ P₁, x ∈ span ℚ (Set.range C₁.src))
    (hP₂ : ∀ y ∈ P₂, y ∈ span ℚ (Set.range C₂.src)) {g₁ : GL (Fin C₁.d) ℤ}
    {g₂ : GL (Fin C₂.d) ℤ} (hL₁ : C₁.applyF g₁ '' {x | x ∈ P₁} = {x | x ∈ P₁'})
    (hL₂ : C₂.applyF g₂ '' {y | y ∈ P₂} = {y | y ∈ P₂'}) :
    RecordsMatch (extProd C₁ C₂).src ((extProd C₁ C₂).image (blockGL g₁ g₂))
        (pairRecords G (crossValues G P₁ P₂ ++ crossValues G' P₁' P₂') P₁ P₂)
        (pairRecords G' (crossValues G P₁ P₂ ++ crossValues G' P₁' P₂') P₁' P₂') ↔
      ∀ x ∈ P₁, ∀ y ∈ P₂, form G' (C₁.applyF g₁ x) (C₂.applyF g₂ y) = form G x y := by
  set vals := crossValues G P₁ P₂ ++ crossValues G' P₁' P₂' with hvals
  set m := (extProd C₁ C₂).image (blockGL g₁ g₂) with hm
  -- the images of the records
  have hinl : ∀ x ∈ P₁, linApplyF (extProd C₁ C₂).src m (extInl x) =
      some (extInl (C₁.applyF g₁ x)) := fun x hx =>
    linApplyF_extProd_inl hC₁ hC₂ (hP₁ x hx) g₁ g₂
  have hinr : ∀ y ∈ P₂, linApplyF (extProd C₁ C₂).src m (extInr y) =
      some (extInr (C₂.applyF g₂ y)) := fun y hy =>
    linApplyF_extProd_inr hC₁ hC₂ (hP₂ y hy) g₁ g₂
  have hsome : ∀ r ∈ pairRecords G vals P₁ P₂, ∀ v ∈ r.2,
      (linApplyF (extProd C₁ C₂).src m v).isSome := by
    intro r hr v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_pairRecords.1 hr
    rcases List.mem_cons.1 hv with rfl | hv
    · rw [hinl x hx]
      rfl
    · rw [List.mem_singleton.1 hv, hinr y hy]
      rfl
  have himg : (pairRecords G vals P₁ P₂).map
      (fun r => (r.1, r.2.map fun v => (linApplyF (extProd C₁ C₂).src m v).getD 0)) =
      P₁.flatMap fun x => P₂.map fun y =>
        (vals.idxOf (form G x y), [extInl (C₁.applyF g₁ x), extInr (C₂.applyF g₂ y)]) := by
    rw [pairRecords, List.map_flatMap]
    refine List.flatMap_congr fun x hx => ?_
    rw [List.map_map]
    refine List.map_congr_left fun y hy => ?_
    simp only [Function.comp_apply, List.map_cons, List.map_nil, hinl x hx, hinr y hy,
      Option.getD_some]
  have hmatch : RecordsMatch (extProd C₁ C₂).src m (pairRecords G vals P₁ P₂)
        (pairRecords G' vals P₁' P₂') ↔
      ∀ r, (∃ x ∈ P₁, ∃ y ∈ P₂, (vals.idxOf (form G x y),
          [extInl (C₁.applyF g₁ x), extInr (C₂.applyF g₂ y)]) = r) ↔
        ∃ x' ∈ P₁', ∃ y' ∈ P₂', (vals.idxOf (form G' x' y'), [extInl x', extInr y']) = r := by
    rw [RecordsMatch, mapRecordsF_eq_some _ _ _ hsome, himg]
    simp only [Option.some.injEq, exists_eq_left', Finset.ext_iff, List.mem_toFinset]
    refine forall_congr' fun r => ?_
    rw [mem_pairRecords]
    simp only [List.mem_flatMap, List.mem_map]
  rw [hmatch]
  constructor
  · intro h x hx y hy
    obtain ⟨x', hx', y', hy', he⟩ := (h _).1 ⟨x, hx, y, hy, rfl⟩
    simp only [Prod.mk.injEq, List.cons.injEq, and_true] at he
    obtain ⟨hc, h1, h2⟩ := he
    rw [← extInl_injective h1, ← extInr_injective h2]
    have hv : form G x y ∈ vals := List.mem_append_left _ (form_mem_crossValues hx hy)
    exact ((List.idxOf_inj hv).1 hc.symm).symm
  · intro h r
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      have hx' : C₁.applyF g₁ x ∈ P₁' := by
        have : C₁.applyF g₁ x ∈ C₁.applyF g₁ '' {x | x ∈ P₁} := ⟨x, hx, rfl⟩
        rwa [hL₁] at this
      have hy' : C₂.applyF g₂ y ∈ P₂' := by
        have : C₂.applyF g₂ y ∈ C₂.applyF g₂ '' {y | y ∈ P₂} := ⟨y, hy, rfl⟩
        rwa [hL₂] at this
      exact ⟨_, hx', _, hy', by rw [h x hx y hy]⟩
    · rintro ⟨x', hx', y', hy', rfl⟩
      have hx'' : x' ∈ C₁.applyF g₁ '' {x | x ∈ P₁} := by rw [hL₁]; exact hx'
      have hy'' : y' ∈ C₂.applyF g₂ '' {y | y ∈ P₂} := by rw [hL₂]; exact hy'
      obtain ⟨x, hx, rfl⟩ := hx''
      obtain ⟨y, hy, rfl⟩ := hy''
      exact ⟨x, hx, y, hy, by rw [h x hx y hy]⟩

end Records

/-! ### Realized spans, maps and gluing -/

section RealizedBasics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Rational coordinates.** A rational vector whose realization lies in the real span of
realized rational vectors lies in their rational span: a `ℚ`-linear functional `ℝ → ℚ` fixing
`1` turns a real solution of the (rational) coordinate equations into a rational one. -/
theorem mem_span_rat_of_realize_mem {b : Fin n → E} (hbli : LinearIndependent ℝ b) {ι : Type*}
    [Fintype ι] {v : ι → Vec n} {x : Vec n}
    (hx : realize b x ∈ span ℝ (Set.range fun i => realize b (v i))) :
    x ∈ span ℚ (Set.range v) := by
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℝ).1 hx
  -- the coordinate equations
  have hcoord : ∀ j, ∑ i, c i * (v i j : ℝ) = (x j : ℝ) := by
    have h0 : ∑ j, ((x j : ℝ) - ∑ i, c i * (v i j : ℝ)) • b j = 0 := by
      have h1 : realize b x - ∑ i, c i • realize b (v i) = 0 := by rw [hc, sub_self]
      rw [← h1]
      simp only [realize, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul,
        Finset.sum_smul]
      congr 1
      exact Finset.sum_comm
    intro j
    exact (sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hbli _ h0 j)).symm
  -- a `ℚ`-linear functional with `φ 1 = 1`
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℝ, φ 1 = 1 := by
    have h1 : ¬ ∀ φ : Module.Dual ℚ ℝ, φ 1 = 0 := fun h =>
      one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℚ (1 : ℝ)).1 h)
    obtain ⟨φ, hφ⟩ := not_forall.1 h1
    exact ⟨(φ 1)⁻¹ • φ, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφ]⟩
  have hφq : ∀ (y : ℝ) (q : ℚ), φ (y * (q : ℝ)) = φ y * q := by
    intro y q
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hφc : ∀ q : ℚ, φ (q : ℝ) = q := fun q => by
    have h1 := hφq 1 q
    rwa [one_mul, hφ, one_mul] at h1
  refine (mem_span_range_iff_exists_fun ℚ).2 ⟨fun i => φ (c i), funext fun j => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := congrArg φ (hcoord j)
  rw [map_sum, hφc] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun i _ => (hφq (c i) (v i j)).symm

/-- Integer combinations of `S` realize into the real span of the realized `S`. -/
theorem realize_mem_span_of_mem_span_int (b : Fin n → E) {S : Set (Vec n)} {x : Vec n}
    (hx : x ∈ span ℤ S) : realize b x ∈ span ℝ (realize b '' S) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact subset_span ⟨y, hy, rfl⟩
  | zero =>
    rw [realize_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [realize_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    rw [← Int.cast_smul_eq_zsmul ℚ a y, realize_smul]
    exact smul_mem _ _ hy

/-- Equal integer spans have equal realized real spans. -/
theorem span_realize_eq_of_span_int_eq (b : Fin n → E) {S S' : Set (Vec n)}
    (h : span ℤ S = span ℤ S') : span ℝ (realize b '' S) = span ℝ (realize b '' S') := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact realize_mem_span_of_mem_span_int b (h ▸ subset_span hx)
  · rw [span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact realize_mem_span_of_mem_span_int b (h.symm ▸ subset_span hx)

private theorem glue_subIso_map_sum_smul {V V' : Submodule ℝ E} (u : SubIso V V') {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (x : ι → E) :
    u (∑ k ∈ s, c k • x k) = ∑ k ∈ s, c k • u (x k) := by
  rw [← SubIso.coe_toLinearMap, map_sum]
  simp only [map_smul]

/-- The map `a ∘ g` of a compact coset, realized: an isometry `t` realizing `a ∘ g` sends
`x ∈ ⟨src⟩` to `C.applyF g x`. -/
theorem realize_applyF {C : CosetF n n'} (hC : LinearIndependent ℚ C.src) {b : Fin n → E}
    {b' : Fin n' → E} {V V' : Submodule ℝ E} {t : SubIso V V'} {g : GL (Fin C.d) ℤ}
    (ht : ∀ i, t (realize b (C.src i)) = realize b' (C.image g i)) {x : Vec n}
    (hx : x ∈ span ℚ (Set.range C.src)) : t (realize b x) = realize b' (C.applyF g x) := by
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℚ).1 hx
  rw [C.applyF_eq hC g hc, ← hc, realize_sum_smul, realize_sum_smul, glue_subIso_map_sum_smul]
  simp only [ht]

/-- An isometry realizing `a ∘ g` and carrying the realized `P` onto the realized `P'` makes
`C.applyF g` carry `P` onto `P'`. -/
theorem image_applyF_eq_of_carries {C : CosetF n n'} (hC : LinearIndependent ℚ C.src)
    {b : Fin n → E} {b' : Fin n' → E} (hb'li : LinearIndependent ℝ b') {V V' : Submodule ℝ E}
    {t : SubIso V V'} {g : GL (Fin C.d) ℤ}
    (ht : ∀ i, t (realize b (C.src i)) = realize b' (C.image g i)) {P : List (Vec n)}
    {P' : List (Vec n')} (hP : ∀ x ∈ P, x ∈ span ℚ (Set.range C.src))
    (hcar : t.Carries (realize b '' {x | x ∈ P}) (realize b' '' {x | x ∈ P'})) :
    C.applyF g '' {x | x ∈ P} = {x | x ∈ P'} := by
  apply (realize_injective hb'li).image_injective
  have hcar' : ⇑t '' (realize b '' {x | x ∈ P}) = realize b' '' {x | x ∈ P'} := hcar
  rw [← hcar', Set.image_image, Set.image_image]
  exact Set.image_congr fun x hx => (realize_applyF hC ht (hP x hx)).symm

/-- An isometry maps its domain onto its target, as submodules. -/
theorem _root_.SingleExponentialLIP.SubIso.map_eq_target {V V' : Submodule ℝ E} (t : SubIso V V') :
    V.map t.toLinearMap = V' :=
  SetLike.coe_injective (by rw [Submodule.map_coe, SubIso.coe_toLinearMap, t.image_eq])

/-- An isometry maps the span of a family onto the span of the images. -/
theorem span_range_apply_eq {V V' : Submodule ℝ E} (t : SubIso V V') {ι : Type*} {x : ι → E}
    (hV : V = span ℝ (Set.range x)) : span ℝ (Set.range fun i => t (x i)) = V' := by
  rw [Set.range_comp' (⇑t) x, ← SubIso.coe_toLinearMap, ← Submodule.map_span, ← hV,
    SubIso.map_eq_target]

/-- Linear maps agreeing on `V₁` and on `V₂` agree on `V₁ ⊔ V₂`. -/
theorem _root_.SingleExponentialLIP.SubIso.eqOn_sup {V₁ V₂ W₁ W₁' W₂ W₂' : Submodule ℝ E} {u : SubIso W₁ W₁'}
    {u' : SubIso W₂ W₂'} (h₁ : ∀ x ∈ V₁, u x = u' x) (h₂ : ∀ x ∈ V₂, u x = u' x) :
    ∀ x ∈ V₁ ⊔ V₂, u x = u' x := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 hx
  rw [SubIso.map_add, SubIso.map_add, h₁ y hy, h₂ z hz]

variable [FiniteDimensional ℝ E]

/-- **Lemma 5, gluing two pieces.** Isometries `t₁ : V₁ → V₁'`, `t₂ : V₂ → V₂'` of spans of
finite families that preserve the cross inner products of the families are the restrictions of an
isometry `V₁ ⊔ V₂ → V₁' ⊔ V₂'` (`exists_subIso_of_inner_eq`, as in `exists_glue`). -/
theorem exists_subIso_sup_of_cross {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {x₁ : ι₁ → E}
    {x₂ : ι₂ → E} {V₁ V₂ V₁' V₂' : Submodule ℝ E} (hV₁ : V₁ = span ℝ (Set.range x₁))
    (hV₂ : V₂ = span ℝ (Set.range x₂)) (t₁ : SubIso V₁ V₁') (t₂ : SubIso V₂ V₂')
    (hcross : ∀ i j, ⟪t₁ (x₁ i), t₂ (x₂ j)⟫ = ⟪x₁ i, x₂ j⟫) :
    ∃ f : SubIso (V₁ ⊔ V₂) (V₁' ⊔ V₂'), (∀ x ∈ V₁, f x = t₁ x) ∧ ∀ x ∈ V₂, f x = t₂ x := by
  have hx₁ : ∀ i, x₁ i ∈ V₁ := fun i => hV₁ ▸ subset_span ⟨i, rfl⟩
  have hx₂ : ∀ i, x₂ i ∈ V₂ := fun i => hV₂ ▸ subset_span ⟨i, rfl⟩
  let v : ι₁ ⊕ ι₂ → E := Sum.elim x₁ x₂
  let w : ι₁ ⊕ ι₂ → E := Sum.elim (fun i => t₁ (x₁ i)) (fun j => t₂ (x₂ j))
  have hvw : ∀ p q, ⟪w p, w q⟫ = ⟪v p, v q⟫ := by
    rintro (i | i) (j | j)
    · exact t₁.inner_map (hx₁ i) (hx₁ j)
    · exact hcross i j
    · show ⟪t₂ (x₂ i), t₁ (x₁ j)⟫ = ⟪x₂ i, x₁ j⟫
      rw [real_inner_comm, hcross j i, real_inner_comm]
    · exact t₂.inner_map (hx₂ i) (hx₂ j)
  obtain ⟨u, hu⟩ := exists_subIso_of_inner_eq v w hvw
  have hv : span ℝ (Set.range v) = V₁ ⊔ V₂ := by
    rw [Set.Sum.elim_range, span_union, hV₁, hV₂]
  have hw : span ℝ (Set.range w) = V₁' ⊔ V₂' := by
    rw [Set.Sum.elim_range, span_union, span_range_apply_eq t₁ hV₁, span_range_apply_eq t₂ hV₂]
  refine ⟨u.congr hv hw, fun x hx => ?_, fun x hx => ?_⟩
  · rw [SubIso.congr_apply]
    rw [hV₁] at hx
    exact LinearMap.eqOn_span (s := Set.range x₁) (f := u.toLinearMap) (g := t₁.toLinearMap)
      (by rintro _ ⟨i, rfl⟩; exact hu (Sum.inl i)) hx
  · rw [SubIso.congr_apply]
    rw [hV₂] at hx
    exact LinearMap.eqOn_span (s := Set.range x₂) (f := u.toLinearMap) (g := t₂.toLinearMap)
      (by rintro _ ⟨i, rfl⟩; exact hu (Sum.inr i)) hx

/-- `f` agrees on `W` with a member of `T` exactly when its restriction to `W` lies in `T`. -/
theorem exists_agree_iff_restrict {V V' W W' : Submodule ℝ E} (f : SubIso V V') (hWV : W ≤ V)
    (T : Set (SubIso W W')) :
    (∃ t ∈ T, ∀ x ∈ W, f x = t x) ↔ ∃ h : W.map f.toLinearMap = W', f.restrict hWV h ∈ T := by
  constructor
  · rintro ⟨t, ht, hft⟩
    have h : W.map f.toLinearMap = W' := by
      rw [← t.map_eq_target]
      ext y
      simp only [Submodule.mem_map, SubIso.coe_toLinearMap]
      exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, (hft x hx).symm.trans hxy⟩,
        fun ⟨x, hx, hxy⟩ => ⟨x, hx, (hft x hx).trans hxy⟩⟩
    refine ⟨h, ?_⟩
    have he : f.restrict hWV h = t :=
      SubIso.ext fun x hx => (f.restrict_apply_of_mem hWV h hx).trans (hft x hx)
    rw [he]
    exact ht
  · rintro ⟨h, hT⟩
    exact ⟨_, hT, fun x hx => (f.restrict_apply_of_mem hWV h hx).symm⟩

end RealizedBasics

/-! ### The glued set -/

section GlueSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 5's output set** for two pieces: the isometries `f : V → V'` that agree on `V₁` with a
member of `T₁` and on `V₂` with a member of `T₂`, i.e. whose restrictions lie in `T₁` and `T₂`
(`mem_glueSet_iff_restrict`). -/
def glueSet {V V' V₁ V₁' V₂ V₂' : Submodule ℝ E} (T₁ : Set (SubIso V₁ V₁'))
    (T₂ : Set (SubIso V₂ V₂')) : Set (SubIso V V') :=
  {f | (∃ t ∈ T₁, ∀ x ∈ V₁, f x = t x) ∧ ∃ t ∈ T₂, ∀ x ∈ V₂, f x = t x}

/-- The glued set in the paper's form `{f : V → V' : f|V₁ ∈ T₁, f|V₂ ∈ T₂}` (`SubIso.restrict`). -/
theorem mem_glueSet_iff_restrict [FiniteDimensional ℝ E] {V₁ V₁' V₂ V₂' V' : Submodule ℝ E}
    {T₁ : Set (SubIso V₁ V₁')} {T₂ : Set (SubIso V₂ V₂')} (f : SubIso (V₁ ⊔ V₂) V') :
    f ∈ glueSet T₁ T₂ ↔
      (∃ h₁ : V₁.map f.toLinearMap = V₁', f.restrict le_sup_left h₁ ∈ T₁) ∧
        ∃ h₂ : V₂.map f.toLinearMap = V₂', f.restrict le_sup_right h₂ ∈ T₂ :=
  and_congr (exists_agree_iff_restrict f le_sup_left T₁)
    (exists_agree_iff_restrict f le_sup_right T₂)

end GlueSet

/-! ### Two-piece gluing at Level F -/

section Glue2

/-- The coordinates of `y` in the concatenated bases `C₁.src ++ C₂.src`, i.e. a preimage of `y`
under the addition map `a` in the external reference basis (`0` outside the span). -/
def glueCoords (C₁ C₂ : CosetF n n') (y : Vec n) : Fin (C₁.d + C₂.d) → ℚ :=
  (coordsIn (Fin.append C₁.src C₂.src) y).getD 0

/-- **Descent through the addition map.** For `y = a(z)`, `z = Σₖ cₖ (src₁ ++ src₂)ₖ`, the image
of `y` under the map induced by the images `w k` of the external basis vectors: `Σₖ cₖ • w k`. -/
def glueApply {m : ℕ} (C₁ C₂ : CosetF n n') (w : Fin (C₁.d + C₂.d) → Vec m) (y : Vec n) :
    Vec m :=
  ∑ k, glueCoords C₁ C₂ y k • w k

/-- The source images of a basis `B` under the descent `h̄` of an external group element `h`
(`h̄ (a z) = a (h z)`). -/
def descSrcF (C₁ C₂ : CosetF n n') (B : List (Vec n)) (h : GL (Fin (C₁.d + C₂.d)) ℤ)
    (j : Fin B.length) : Vec n :=
  glueApply C₁ C₂ (fun k => extAdd ((extProd C₁ C₂).srcImage h k)) (B.get j)

/-- **Descent of a filtered external coset** (Lemma 5): from the representative images `r` and the
generators `gs` of a coset `(f₁, f₂) H` of the external product, the coset `f H̄` on `V = V₁ + V₂`
over the reference basis `B`: the images `f (B j) = a' ((f₁ ⊕ f₂) z)` for `a z = B j`, and the
matrices in the basis `B` of the descended generators `h̄` (`relGL`), pruned by strict enlargement
(`matPrune`). Reducible, so that its rank unfolds to `B.length` when types are matched. -/
abbrev descendF (O : MembershipOracle) (C₁ C₂ : CosetF n n') (B : List (Vec n))
    (r : Fin (C₁.d + C₂.d) → Vec (n' + n')) (gs : List (GL (Fin (C₁.d + C₂.d)) ℤ)) :
    CosetF n n' where
  d := B.length
  src := B.get
  rep j := glueApply C₁ C₂ (fun k => extAdd (r k)) (B.get j)
  gens := matPrune O [] (gs.filterMap fun h => relGL B.get (descSrcF C₁ C₂ B h))

/-- The common list of cross values of both sides, whose indices are the record colors. -/
def glueValues (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (P₁ P₂ : List (Vec n)) (P₁' P₂' : List (Vec n')) : List ℚ :=
  crossValues G P₁ P₂ ++ crossValues G' P₁' P₂'

/-- **Lemma 5 for two pieces** (Level F). Filter the external product `C₁ ⊕ C₂` by the
cross-product records `((x, 0), (0, y))` (colors: indices of `⟨x, y⟩` in the common value list)
with the point filter `F` (Corollary 1), and descend the surviving coset through the addition map
to `V = V₁ + V₂`, over the integral basis `spanBasis H (P₁ ++ P₂)` of `ℤ(P₁ ∪ P₂)`. The empty
coset is `none`. -/
def glue2F (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (P₁ P₂ : List (Vec n))
    (P₁' P₂' : List (Vec n')) (C₁ C₂ : CosetF n n') : Option (CosetF n n') :=
  (F.run (extGram G) (extGram G') (extProd C₁ C₂)
      (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂')).map
    fun p => descendF O C₁ C₂ (spanBasis H (P₁ ++ P₂)) p.1 p.2

/-- The pair `(a₁ g₁, a₂ g₂)` preserves the cross products `⟨x, y⟩` of the point lists. -/
def GlueCross (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (C₁ C₂ : CosetF n n') (P₁ P₂ : List (Vec n)) (g₁ : GL (Fin C₁.d) ℤ)
    (g₂ : GL (Fin C₂.d) ℤ) : Prop :=
  ∀ x ∈ P₁, ∀ y ∈ P₂, form G' (C₁.applyF g₁ x) (C₂.applyF g₂ y) = form G x y

end Glue2

/-! ### Correctness of two-piece gluing -/

section Glue2Spec

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')}
  {C₁ C₂ : CosetF n n'}

/-- **The hypotheses of Lemma 5 for two pieces** (those of `glue2F_spec`), with the cosets
realizing their realized sets: independent realizations `b`, `b'` with Gram matrices `G`, `G'`,
valid cosets `C₁`, `C₂` whose reference bases span `⟨P₁⟩`, `⟨P₂⟩`, and whose realized maps carry
`Pᵢ` onto `Pᵢ'`. -/
structure GlueHyp (b : Fin n → E) (b' : Fin n' → E) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (P₁ P₂ : List (Vec n)) (P₁' P₂' : List (Vec n'))
    (C₁ C₂ : CosetF n n') : Prop where
  /-- `b` realizes `G`. -/
  hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)
  /-- `b'` realizes `G'`. -/
  hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)
  /-- `b` is independent. -/
  hbli : LinearIndependent ℝ b
  /-- `b'` is independent. -/
  hb'li : LinearIndependent ℝ b'
  /-- The first coset is valid. -/
  hC₁ : C₁.Valid G G'
  /-- The second coset is valid. -/
  hC₂ : C₂.Valid G G'
  /-- The reference basis of `C₁` spans `⟨P₁⟩`. -/
  hP₁ : C₁.srcSpan b = span ℝ (realize b '' {x | x ∈ P₁})
  /-- The reference basis of `C₂` spans `⟨P₂⟩`. -/
  hP₂ : C₂.srcSpan b = span ℝ (realize b '' {x | x ∈ P₂})
  /-- The realized maps of `C₁` carry `P₁` onto `P₁'`. -/
  car₁ : ∀ t ∈ C₁.realized b b', t.Carries (realize b '' {x | x ∈ P₁}) (realize b' '' {x | x ∈ P₁'})
  /-- The realized maps of `C₂` carry `P₂` onto `P₂'`. -/
  car₂ : ∀ t ∈ C₂.realized b b', t.Carries (realize b '' {x | x ∈ P₂}) (realize b' '' {x | x ∈ P₂'})

omit [FiniteDimensional ℝ E] in
/-- The points of `P₁` lie in the rational span of the reference basis of `C₁`. -/
theorem GlueHyp.memSpan₁ (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂) :
    ∀ x ∈ P₁, x ∈ span ℚ (Set.range C₁.src) := fun x hx =>
  mem_span_rat_of_realize_mem h.hbli (by
    rw [show span ℝ (Set.range fun i => realize b (C₁.src i)) = C₁.srcSpan b from rfl, h.hP₁]
    exact subset_span ⟨x, hx, rfl⟩)

omit [FiniteDimensional ℝ E] in
/-- The points of `P₂` lie in the rational span of the reference basis of `C₂`. -/
theorem GlueHyp.memSpan₂ (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂) :
    ∀ y ∈ P₂, y ∈ span ℚ (Set.range C₂.src) := fun y hy =>
  mem_span_rat_of_realize_mem h.hbli (by
    rw [show span ℝ (Set.range fun i => realize b (C₂.src i)) = C₂.srcSpan b from rfl, h.hP₂]
    exact subset_span ⟨y, hy, rfl⟩)

/-- An element of the group of `C₁` maps the points of `P₁` onto those of `P₁'`. -/
theorem GlueHyp.image_applyF₁ (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂)
    {g₁ : GL (Fin C₁.d) ℤ} (hg₁ : g₁ ∈ C₁.group) :
    C₁.applyF g₁ '' {x | x ∈ P₁} = {x | x ∈ P₁'} := by
  obtain ⟨t, ht⟩ := CosetF.exists_isoOf h.hb h.hb' h.hC₁
    (CosetF.isQIsometry_of_mem_group h.hC₁ hg₁)
  exact image_applyF_eq_of_carries h.hC₁.linearIndependent h.hb'li ht h.memSpan₁
    (h.car₁ t ⟨g₁, hg₁, ht⟩)

/-- An element of the group of `C₂` maps the points of `P₂` onto those of `P₂'`. -/
theorem GlueHyp.image_applyF₂ (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂)
    {g₂ : GL (Fin C₂.d) ℤ} (hg₂ : g₂ ∈ C₂.group) :
    C₂.applyF g₂ '' {y | y ∈ P₂} = {y | y ∈ P₂'} := by
  obtain ⟨t, ht⟩ := CosetF.exists_isoOf h.hb h.hb' h.hC₂
    (CosetF.isQIsometry_of_mem_group h.hC₂ hg₂)
  exact image_applyF_eq_of_carries h.hC₂.linearIndependent h.hb'li ht h.memSpan₂
    (h.car₂ t ⟨g₂, hg₂, ht⟩)

/-- The record test, for elements of the external product coset. -/
theorem GlueHyp.recordsMatch_iff (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂)
    {g₁ : GL (Fin C₁.d) ℤ} {g₂ : GL (Fin C₂.d) ℤ} (hg₁ : g₁ ∈ C₁.group) (hg₂ : g₂ ∈ C₂.group) :
    RecordsMatch (extProd C₁ C₂).src ((extProd C₁ C₂).image (blockGL g₁ g₂))
        (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
        (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') ↔
      GlueCross G G' C₁ C₂ P₁ P₂ g₁ g₂ :=
  recordsMatch_pairRecords_iff h.hC₁.linearIndependent h.hC₂.linearIndependent h.memSpan₁
    h.memSpan₂ (h.image_applyF₁ hg₁) (h.image_applyF₂ hg₂)

/-- The vectors `(x, 0)`, `x ∈ ⟨src₁⟩`, lie in the span of the external basis. -/
theorem extInl_mem_span_extProd {x : Vec n} (hx : x ∈ span ℚ (Set.range C₁.src)) :
    extInl x ∈ span ℚ (Set.range (extProd C₁ C₂).src) := by
  have hle : (span ℚ (Set.range C₁.src)).map extInl ≤ span ℚ (Set.range (extProd C₁ C₂).src) := by
    rw [map_span, span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact subset_span ⟨Fin.castAdd C₂.d i, extProd_src_castAdd i⟩
  exact hle (mem_map_of_mem hx)

/-- The vectors `(0, y)`, `y ∈ ⟨src₂⟩`, lie in the span of the external basis. -/
theorem extInr_mem_span_extProd {y : Vec n} (hy : y ∈ span ℚ (Set.range C₂.src)) :
    extInr y ∈ span ℚ (Set.range (extProd C₁ C₂).src) := by
  have hle : (span ℚ (Set.range C₂.src)).map extInr ≤ span ℚ (Set.range (extProd C₁ C₂).src) := by
    rw [map_span, span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact subset_span ⟨Fin.natAdd C₁.d i, extProd_src_natAdd i⟩
  exact hle (mem_map_of_mem hy)

omit [FiniteDimensional ℝ E] in
/-- The specification of the point filter on the external product and the cross-product
records. -/
theorem GlueHyp.filter_spec (F : PointFilter)
    (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂) :
    (F.run (extGram G) (extGram G') (extProd C₁ C₂)
        (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
        (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') = none ↔
      ∀ m ∈ (extProd C₁ C₂).maps, ¬ RecordsMatch (extProd C₁ C₂).src m
        (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
        (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂')) ∧
    ∀ r gs, F.run (extGram G) (extGram G') (extProd C₁ C₂)
        (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
        (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') = some (r, gs) →
      ((extProd C₁ C₂).withRep r gs).Valid (extGram G) (extGram G') ∧
        ∀ m, m ∈ ((extProd C₁ C₂).withRep r gs).maps ↔ m ∈ (extProd C₁ C₂).maps ∧
          RecordsMatch (extProd C₁ C₂).src m
            (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
            (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') := by
  refine F.spec _ _ _ _ _ (valid_extProd h.hC₁ h.hC₂)
    (posDef_gram_extProd h.hb h.hbli h.hC₁.linearIndependent h.hC₂.linearIndependent) ?_
  intro r hr v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_pairRecords.1 hr
  rcases List.mem_cons.1 hv with rfl | hv
  · exact extInl_mem_span_extProd (h.memSpan₁ x hx)
  · rw [List.mem_singleton.1 hv]
    exact extInr_mem_span_extProd (h.memSpan₂ y hy)

omit [FiniteDimensional ℝ E] in
/-- Cross products of realized maps, in rational coordinates. -/
theorem GlueHyp.cross_iff (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂)
    {W₁ W₁' W₂ W₂' : Submodule ℝ E} {t₁ : SubIso W₁ W₁'} {t₂ : SubIso W₂ W₂'}
    {g₁ : GL (Fin C₁.d) ℤ} {g₂ : GL (Fin C₂.d) ℤ}
    (ht₁ : ∀ i, t₁ (realize b (C₁.src i)) = realize b' (C₁.image g₁ i))
    (ht₂ : ∀ i, t₂ (realize b (C₂.src i)) = realize b' (C₂.image g₂ i)) :
    GlueCross G G' C₁ C₂ P₁ P₂ g₁ g₂ ↔
      ∀ x ∈ P₁, ∀ y ∈ P₂, ⟪t₁ (realize b x), t₂ (realize b y)⟫ = ⟪realize b x, realize b y⟫ := by
  refine forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
  rw [realize_applyF h.hC₁.linearIndependent ht₁ (h.memSpan₁ x hx),
    realize_applyF h.hC₂.linearIndependent ht₂ (h.memSpan₂ y hy), inner_realize h.hb',
    inner_realize h.hb]
  exact Rat.cast_inj.symm

/-- Gluing realized maps of the two pieces along the points. -/
theorem GlueHyp.exists_glue (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂)
    {V₁' V₂' : Submodule ℝ E} (t₁ : SubIso (C₁.srcSpan b) V₁') (t₂ : SubIso (C₂.srcSpan b) V₂')
    (hcross : ∀ x ∈ P₁, ∀ y ∈ P₂,
      ⟪t₁ (realize b x), t₂ (realize b y)⟫ = ⟪realize b x, realize b y⟫) :
    ∃ f : SubIso (C₁.srcSpan b ⊔ C₂.srcSpan b) (V₁' ⊔ V₂'),
      (∀ x ∈ C₁.srcSpan b, f x = t₁ x) ∧ ∀ x ∈ C₂.srcSpan b, f x = t₂ x :=
  exists_subIso_sup_of_cross (h.hP₁.trans (span_range_realize_get b P₁).symm)
    (h.hP₂.trans (span_range_realize_get b P₂).symm) t₁ t₂ fun i j =>
      hcross _ (List.get_mem P₁ i) _ (List.get_mem P₂ j)

/-- The glued set is nonempty exactly when some pair of the factor cosets preserves the cross
products. -/
theorem GlueHyp.glueSet_nonempty_iff (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂) :
    (glueSet (C₁.realized b b') (C₂.realized b b') :
        Set (SubIso (C₁.srcSpan b ⊔ C₂.srcSpan b) (C₁.repSpan b' ⊔ C₂.repSpan b'))).Nonempty ↔
      ∃ g₁ ∈ C₁.group, ∃ g₂ ∈ C₂.group, GlueCross G G' C₁ C₂ P₁ P₂ g₁ g₂ := by
  constructor
  · rintro ⟨f, ⟨t₁, ⟨g₁, hg₁, he₁⟩, hf₁⟩, ⟨t₂, ⟨g₂, hg₂, he₂⟩, hf₂⟩⟩
    refine ⟨g₁, hg₁, g₂, hg₂, (h.cross_iff he₁ he₂).2 fun x hx y hy => ?_⟩
    have hx' : realize b x ∈ C₁.srcSpan b := h.hP₁ ▸ subset_span ⟨x, hx, rfl⟩
    have hy' : realize b y ∈ C₂.srcSpan b := h.hP₂ ▸ subset_span ⟨y, hy, rfl⟩
    rw [← hf₁ _ hx', ← hf₂ _ hy']
    exact f.inner_map (mem_sup_left hx') (mem_sup_right hy')
  · rintro ⟨g₁, hg₁, g₂, hg₂, hc⟩
    obtain ⟨t₁, ht₁⟩ := CosetF.exists_isoOf h.hb h.hb' h.hC₁
      (CosetF.isQIsometry_of_mem_group h.hC₁ hg₁)
    obtain ⟨t₂, ht₂⟩ := CosetF.exists_isoOf h.hb h.hb' h.hC₂
      (CosetF.isQIsometry_of_mem_group h.hC₂ hg₂)
    obtain ⟨f, hf₁, hf₂⟩ := h.exists_glue t₁ t₂ ((h.cross_iff ht₁ ht₂).1 hc)
    exact ⟨f, ⟨t₁, ⟨g₁, hg₁, ht₁⟩, hf₁⟩, ⟨t₂, ⟨g₂, hg₂, ht₂⟩, hf₂⟩⟩

/-- **Lemma 5, the empty case**: the filter rejects the external product exactly when the glued
set is empty. -/
theorem GlueHyp.glue2F_eq_none_iff (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂) :
    glue2F F O H G G' P₁ P₂ P₁' P₂' C₁ C₂ = none ↔
      (glueSet (C₁.realized b b') (C₂.realized b b') :
        Set (SubIso (C₁.srcSpan b ⊔ C₂.srcSpan b) (C₁.repSpan b' ⊔ C₂.repSpan b'))) = ∅ := by
  rw [glue2F, Option.map_eq_none_iff, (h.filter_spec F).1, ← Set.not_nonempty_iff_eq_empty,
    h.glueSet_nonempty_iff]
  constructor
  · rintro hno ⟨g₁, hg₁, g₂, hg₂, hc⟩
    refine hno _ ⟨blockGL g₁ g₂, mem_extProd_group.2 ⟨g₁, hg₁, g₂, hg₂, rfl⟩, rfl⟩ ?_
    exact (h.recordsMatch_iff hg₁ hg₂).2 hc
  · rintro hno m ⟨k, hk, rfl⟩ hm
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := mem_extProd_group.1 hk
    exact hno ⟨g₁, hg₁, g₂, hg₂, (h.recordsMatch_iff hg₁ hg₂).1 hm⟩

end Glue2Spec

/-! ### Descent through the addition map -/

section Descent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {C₁ C₂ : CosetF n n'}

private theorem glue_range_append {α : Type*} {a c : ℕ} (f : Fin a → α) (g : Fin c → α) :
    Set.range (Fin.append f g) = Set.range f ∪ Set.range g := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Fin.addCases with
    | left i => exact Or.inl ⟨i, (Fin.append_left f g i).symm⟩
    | right i => exact Or.inr ⟨i, (Fin.append_right f g i).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd c i, Fin.append_left f g i⟩
    · exact ⟨Fin.natAdd a i, Fin.append_right f g i⟩

/-- The concatenated bases span `V₁ + V₂`. -/
theorem span_realize_append (b : Fin n → E) (C₁ C₂ : CosetF n n') :
    span ℝ (Set.range fun k => realize b (Fin.append C₁.src C₂.src k)) =
      C₁.srcSpan b ⊔ C₂.srcSpan b := by
  rw [Set.range_comp' (realize b) (Fin.append C₁.src C₂.src), glue_range_append, Set.image_union,
    span_union, ← Set.range_comp', ← Set.range_comp']

/-- **Descent, realized**: a linear isometry `Φ` sending each `src₁ i`, `src₂ j` to the realized
images `w k` sends every `y ∈ ⟨src₁⟩ + ⟨src₂⟩` to the realized `glueApply C₁ C₂ w y` (any
preimage of `y` under the addition map gives the same value). -/
theorem realize_glueApply {m : ℕ} {b'' : Fin m → E} {W W' : Submodule ℝ E} (Φ : SubIso W W')
    {w : Fin (C₁.d + C₂.d) → Vec m}
    (hΦ : ∀ k, Φ (realize b (Fin.append C₁.src C₂.src k)) = realize b'' (w k)) {y : Vec n}
    (hy : y ∈ span ℚ (Set.range (Fin.append C₁.src C₂.src))) :
    Φ (realize b y) = realize b'' (glueApply C₁ C₂ w y) := by
  obtain ⟨c, hc⟩ : ∃ c, coordsIn (Fin.append C₁.src C₂.src) y = some c := by
    rcases hco : coordsIn (Fin.append C₁.src C₂.src) y with _ | c
    · exact absurd ((mem_span_range_iff_exists_fun ℚ).1 hy) (coordsIn_eq_none_iff.1 hco)
    · exact ⟨c, rfl⟩
  have hsum := sum_smul_of_coordsIn_eq_some hc
  have hg : glueCoords C₁ C₂ y = c := by
    rw [glueCoords, hc]
    rfl
  rw [glueApply, hg, ← hsum, realize_sum_smul, realize_sum_smul, glue_subIso_map_sum_smul]
  simp only [hΦ]

/-- A map given on both bases, on the concatenated basis. -/
theorem apply_append_eq {W W' : Submodule ℝ E} (Φ : SubIso W W') {m : ℕ} {b'' : Fin m → E}
    {w₁ : Fin C₁.d → Vec m} {w₂ : Fin C₂.d → Vec m}
    (h₁ : ∀ i, Φ (realize b (C₁.src i)) = realize b'' (w₁ i))
    (h₂ : ∀ i, Φ (realize b (C₂.src i)) = realize b'' (w₂ i)) :
    ∀ k, Φ (realize b (Fin.append C₁.src C₂.src k)) = realize b'' (Fin.append w₁ w₂ k) := by
  intro k
  induction k using Fin.addCases with
  | left i => rw [Fin.append_left, Fin.append_left, h₁]
  | right i => rw [Fin.append_right, Fin.append_right, h₂]

/-- `a' ((a₁ g₁ ⊕ a₂ g₂) e_k) = (a₁ g₁ src₁ ++ a₂ g₂ src₂)_k`. -/
theorem extAdd_extProd_image (g₁ : GL (Fin C₁.d) ℤ) (g₂ : GL (Fin C₂.d) ℤ)
    (k : Fin (C₁.d + C₂.d)) :
    extAdd ((extProd C₁ C₂).image (blockGL g₁ g₂) k) = Fin.append (C₁.image g₁) (C₂.image g₂) k := by
  induction k using Fin.addCases with
  | left i => rw [extProd_image_castAdd, extAdd_inl, Fin.append_left]
  | right i => rw [extProd_image_natAdd, extAdd_inr, Fin.append_right]

/-- `a ((g₁ ⊕ g₂) e_k) = (g₁ src₁ ++ g₂ src₂)_k`. -/
theorem extAdd_extProd_srcImage (g₁ : GL (Fin C₁.d) ℤ) (g₂ : GL (Fin C₂.d) ℤ)
    (k : Fin (C₁.d + C₂.d)) :
    extAdd ((extProd C₁ C₂).srcImage (blockGL g₁ g₂) k) =
      Fin.append (C₁.srcImage g₁) (C₂.srcImage g₂) k := by
  induction k using Fin.addCases with
  | left i => rw [extProd_srcImage_castAdd, extAdd_inl, Fin.append_left]
  | right i => rw [extProd_srcImage_natAdd, extAdd_inr, Fin.append_right]

/-- **Integral matrices of lattice-preserving isometries.** Let `B` be linearly independent with
`ℤB = ℤS`, and let `w` be an isometry of a space `V` containing the realized `S` that permutes the
realized `S`. If `Y j` realizes `w (B j)`, then `Y = B g` for some `g ∈ GL_d(ℤ)`. -/
theorem exists_gl_colComb_of_image_eq [FiniteDimensional ℝ E] {d : ℕ}
    (hbli : LinearIndependent ℝ b) {B : Fin d → Vec n} (hB : LinearIndependent ℚ B)
    {S : Set (Vec n)} (hBS : span ℤ (Set.range B) = span ℤ S) {V : Submodule ℝ E}
    (hSV : ∀ x ∈ S, realize b x ∈ V) (w : SubIso V V) (hw : ⇑w '' (realize b '' S) = realize b '' S)
    {Y : Fin d → Vec n} (hY : ∀ j, realize b (Y j) = w (realize b (B j))) :
    ∃ g : GL (Fin d) ℤ, colComb B (ratMat g.1) = Y := by
  -- realized integer combinations lie in `V`
  have hmemV : ∀ y ∈ span ℤ S, realize b y ∈ V := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hSV x hx
    | zero =>
      rw [realize_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [realize_add]
      exact add_mem hx hy
    | smul a x _ hx =>
      rw [← Int.cast_smul_eq_zsmul ℚ a x, realize_smul]
      exact smul_mem _ _ hx
  -- an isometry sending realized points of `S` to realized points of `S` lifts to `ℤS`
  have hlift : ∀ u : SubIso V V, (∀ x ∈ S, ∃ x' ∈ S, realize b x' = u (realize b x)) →
      ∀ y ∈ span ℤ S, ∃ y' ∈ span ℤ S, realize b y' = u (realize b y) := by
    intro u hu y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x', hx', he⟩ := hu x hx
      exact ⟨x', subset_span hx', he⟩
    | zero => exact ⟨0, zero_mem _, by rw [realize_zero, SubIso.map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', ex⟩ := hx
      obtain ⟨y', hy', ey⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', by rw [realize_add, realize_add, SubIso.map_add, ex, ey]⟩
    | smul a x _ hx =>
      obtain ⟨x', hx', ex⟩ := hx
      refine ⟨a • x', smul_mem _ a hx', ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℚ a x', ← Int.cast_smul_eq_zsmul ℚ a x, realize_smul,
        realize_smul, SubIso.map_smul, ex]
  have hw₁ : ∀ x ∈ S, ∃ x' ∈ S, realize b x' = w (realize b x) := by
    intro x hx
    have hmem : w (realize b x) ∈ ⇑w '' (realize b '' S) := ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hw] at hmem
    obtain ⟨x', hx', he⟩ := hmem
    exact ⟨x', hx', he⟩
  have hw₂ : ∀ x ∈ S, ∃ x' ∈ S, realize b x' = w.symm (realize b x) := by
    intro x hx
    have hmem : realize b x ∈ ⇑w '' (realize b '' S) := by
      rw [hw]
      exact ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨x', hx', rfl⟩, he⟩ := hmem
    exact ⟨x', hx', by rw [← he, w.symm_apply_apply (hSV x' hx')]⟩
  -- integer coordinates of the images
  have hcoef : ∀ u : SubIso V V, (∀ x ∈ S, ∃ x' ∈ S, realize b x' = u (realize b x)) →
      ∀ j, ∃ c : Fin d → ℤ, realize b (∑ k, c k • B k) = u (realize b (B j)) := by
    intro u hu j
    have hBj : B j ∈ span ℤ S := hBS ▸ subset_span ⟨j, rfl⟩
    obtain ⟨y', hy', he⟩ := hlift u hu (B j) hBj
    rw [← hBS] at hy'
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 hy'
    exact ⟨c, by rw [hc, he]⟩
  choose A hA using hcoef w hw₁
  choose A' hA' using hcoef w.symm hw₂
  let M : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun k j => A j k
  let M' : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun k j => A' j k
  have hcol : ∀ (N : Matrix (Fin d) (Fin d) ℤ) j, colComb B (ratMat N) j = ∑ k, N k j • B k :=
    fun N j => Finset.sum_congr rfl fun k _ => Int.cast_smul_eq_zsmul ℚ _ _
  have hM : colComb B (ratMat M) = Y := by
    funext j
    apply realize_injective hbli
    rw [hcol, hY]
    exact hA j
  have hM' : ∀ j, realize b (colComb B (ratMat M') j) = w.symm (realize b (B j)) := fun j => by
    rw [hcol]
    exact hA' j
  have hMM : ratMat (M * M') = ratMat 1 := by
    apply colComb_injective hB
    rw [ratMat_mul, ← colComb_colComb, hM, ratMat_one, colComb_one]
    funext j
    apply realize_injective hbli
    rw [realize_colComb_ratMat]
    simp only [hY]
    rw [← glue_subIso_map_sum_smul, ← realize_colComb_ratMat, hM',
      w.apply_symm_apply (hmemV _ (hBS ▸ subset_span ⟨j, rfl⟩))]
  exact ⟨glOfInv M M' (Matrix.map_injective Int.cast_injective hMM), hM⟩

variable [FiniteDimensional ℝ E]

/-- `srcIso h` followed by a realization of `a ∘ g` realizes `a ∘ g h`. -/
theorem CosetF.srcIso_trans_apply_mul (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) {C : CosetF n n'}
    {V' : Submodule ℝ E} {t : SubIso (C.srcSpan b) V'} {g h : GL (Fin C.d) ℤ}
    (ht : ∀ i, t (realize b (C.src i)) = realize b' (C.image g i))
    (hh : IsQIsometry (C.gram G) h) (i : Fin C.d) :
    ((CosetF.srcIso hb C h).trans t) (realize b (C.src i)) = realize b' (C.image (g * h) i) := by
  rw [SubIso.trans_apply, CosetF.srcIso_apply hb hh, CosetF.srcImage_eq_colComb,
    apply_realize_colComb_ratMat]
  simp only [ht]
  rw [CosetF.image_mul, realize_colComb_ratMat]

end Descent

/-! ### Correctness of the descent -/

section DescentSpec

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')}
  {C₁ C₂ : CosetF n n'}

omit [FiniteDimensional ℝ E] in
/-- The realized points of `P₁` lie in the source span of `C₁`. -/
theorem GlueHyp.points_sub₁ (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂) :
    realize b '' {x | x ∈ P₁} ⊆ C₁.srcSpan b := by
  rw [h.hP₁]
  exact subset_span

omit [FiniteDimensional ℝ E] in
/-- The realized points of `P₂` lie in the source span of `C₂`. -/
theorem GlueHyp.points_sub₂ (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂) :
    realize b '' {x | x ∈ P₂} ⊆ C₂.srcSpan b := by
  rw [h.hP₂]
  exact subset_span

omit [FiniteDimensional ℝ E] in
/-- The realized output basis spans `V₁ + V₂`. -/
theorem GlueHyp.span_basis (H : HermiteOracle)
    (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂) :
    span ℝ (Set.range fun j => realize b ((spanBasis H (P₁ ++ P₂)).get j)) =
      C₁.srcSpan b ⊔ C₂.srcSpan b := by
  rw [span_range_realize_get, span_realize_eq_of_span_int_eq b (span_spanBasis H (P₁ ++ P₂)),
    h.hP₁, h.hP₂, ← span_union, ← Set.image_union]
  congr 2
  ext x
  exact List.mem_append

omit [FiniteDimensional ℝ E] in
/-- The integral basis `spanBasis H (P₁ ++ P₂)` lies in the rational span of the concatenated
reference bases of `C₁` and `C₂`. -/
theorem GlueHyp.basis_mem_span (H : HermiteOracle)
    (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂) (j : Fin (spanBasis H (P₁ ++ P₂)).length) :
    (spanBasis H (P₁ ++ P₂)).get j ∈ span ℚ (Set.range (Fin.append C₁.src C₂.src)) :=
  mem_span_rat_of_realize_mem h.hbli (by
    rw [span_realize_append, ← h.span_basis H]
    exact subset_span ⟨j, rfl⟩)

/-- The source group of `C₁` permutes the realized points of `P₁`. -/
theorem GlueHyp.image_srcIso₁ (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂)
    {h₁ : GL (Fin C₁.d) ℤ} (hh₁ : h₁ ∈ C₁.group) :
    ⇑(CosetF.srcIso h.hb C₁ h₁) '' (realize b '' {x | x ∈ P₁}) = realize b '' {x | x ∈ P₁} := by
  have hq := CosetF.isQIsometry_of_mem_group h.hC₁ hh₁
  obtain ⟨t₀, ht₀⟩ := CosetF.exists_isoOf h.hb h.hb' h.hC₁
    (CosetF.isQIsometry_of_mem_group h.hC₁ (one_mem C₁.group))
  have hc₀ : ⇑t₀ '' (realize b '' {x | x ∈ P₁}) = realize b' '' {x | x ∈ P₁'} :=
    h.car₁ t₀ ⟨1, one_mem _, ht₀⟩
  have hc : ⇑((CosetF.srcIso h.hb C₁ h₁).trans t₀) '' (realize b '' {x | x ∈ P₁}) =
      realize b' '' {x | x ∈ P₁'} :=
    h.car₁ _ ⟨1 * h₁, mul_mem (one_mem _) hh₁, CosetF.srcIso_trans_apply_mul h.hb ht₀ hq⟩
  have hsub := h.points_sub₁
  have hsub' : ⇑(CosetF.srcIso h.hb C₁ h₁) '' (realize b '' {x | x ∈ P₁}) ⊆
      (C₁.srcSpan b : Set E) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (CosetF.srcIso h.hb C₁ h₁).map_mem (hsub hy)
  refine (t₀.injOn.image_eq_image_iff hsub' hsub).1 ?_
  rw [Set.image_image, hc₀]
  exact hc

/-- The source group of `C₂` permutes the realized points of `P₂`. -/
theorem GlueHyp.image_srcIso₂ (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂)
    {h₂ : GL (Fin C₂.d) ℤ} (hh₂ : h₂ ∈ C₂.group) :
    ⇑(CosetF.srcIso h.hb C₂ h₂) '' (realize b '' {x | x ∈ P₂}) = realize b '' {x | x ∈ P₂} := by
  have hq := CosetF.isQIsometry_of_mem_group h.hC₂ hh₂
  obtain ⟨t₀, ht₀⟩ := CosetF.exists_isoOf h.hb h.hb' h.hC₂
    (CosetF.isQIsometry_of_mem_group h.hC₂ (one_mem C₂.group))
  have hc₀ : ⇑t₀ '' (realize b '' {x | x ∈ P₂}) = realize b' '' {x | x ∈ P₂'} :=
    h.car₂ t₀ ⟨1, one_mem _, ht₀⟩
  have hc : ⇑((CosetF.srcIso h.hb C₂ h₂).trans t₀) '' (realize b '' {x | x ∈ P₂}) =
      realize b' '' {x | x ∈ P₂'} :=
    h.car₂ _ ⟨1 * h₂, mul_mem (one_mem _) hh₂, CosetF.srcIso_trans_apply_mul h.hb ht₀ hq⟩
  have hsub := h.points_sub₂
  have hsub' : ⇑(CosetF.srcIso h.hb C₂ h₂) '' (realize b '' {x | x ∈ P₂}) ⊆
      (C₂.srcSpan b : Set E) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (CosetF.srcIso h.hb C₂ h₂).map_mem (hsub hy)
  refine (t₀.injOn.image_eq_image_iff hsub' hsub).1 ?_
  rw [Set.image_image, hc₀]
  exact hc

/-- The glued representative: realizations of `a₁`, `a₂` and their glue. -/
theorem GlueHyp.exists_rep (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂)
    {a₁ : GL (Fin C₁.d) ℤ} {a₂ : GL (Fin C₂.d) ℤ} (ha₁ : a₁ ∈ C₁.group) (ha₂ : a₂ ∈ C₂.group)
    (hc : GlueCross G G' C₁ C₂ P₁ P₂ a₁ a₂) :
    ∃ (t₁ : SubIso (C₁.srcSpan b) (C₁.repSpan b')) (t₂ : SubIso (C₂.srcSpan b) (C₂.repSpan b'))
      (f₀ : SubIso (C₁.srcSpan b ⊔ C₂.srcSpan b) (C₁.repSpan b' ⊔ C₂.repSpan b')),
      (∀ i, t₁ (realize b (C₁.src i)) = realize b' (C₁.image a₁ i)) ∧
      (∀ i, t₂ (realize b (C₂.src i)) = realize b' (C₂.image a₂ i)) ∧
      (∀ x ∈ C₁.srcSpan b, f₀ x = t₁ x) ∧ ∀ x ∈ C₂.srcSpan b, f₀ x = t₂ x := by
  obtain ⟨t₁, ht₁⟩ := CosetF.exists_isoOf h.hb h.hb' h.hC₁
    (CosetF.isQIsometry_of_mem_group h.hC₁ ha₁)
  obtain ⟨t₂, ht₂⟩ := CosetF.exists_isoOf h.hb h.hb' h.hC₂
    (CosetF.isQIsometry_of_mem_group h.hC₂ ha₂)
  obtain ⟨f₀, hf₁, hf₂⟩ := h.exists_glue t₁ t₂ ((h.cross_iff ht₁ ht₂).1 hc)
  exact ⟨t₁, t₂, f₀, ht₁, ht₂, hf₁, hf₂⟩

/-- **The descended source automorphisms** (Lemma 5): for `(h₁, h₂)` with `(a₁ h₁, a₂ h₂)`
preserving the cross products, the realizations of `h₁` and `h₂` glue to an isometry of `V`. -/
theorem GlueHyp.exists_descIso (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂)
    {V₁' V₂' : Submodule ℝ E} {t₁ : SubIso (C₁.srcSpan b) V₁'} {t₂ : SubIso (C₂.srcSpan b) V₂'}
    {a₁ : GL (Fin C₁.d) ℤ} {a₂ : GL (Fin C₂.d) ℤ}
    (ht₁ : ∀ i, t₁ (realize b (C₁.src i)) = realize b' (C₁.image a₁ i))
    (ht₂ : ∀ i, t₂ (realize b (C₂.src i)) = realize b' (C₂.image a₂ i))
    {f₀ : SubIso (C₁.srcSpan b ⊔ C₂.srcSpan b) (V₁' ⊔ V₂')}
    (hf₁ : ∀ x ∈ C₁.srcSpan b, f₀ x = t₁ x) (hf₂ : ∀ x ∈ C₂.srcSpan b, f₀ x = t₂ x)
    {h₁ : GL (Fin C₁.d) ℤ} {h₂ : GL (Fin C₂.d) ℤ} (hh₁ : h₁ ∈ C₁.group) (hh₂ : h₂ ∈ C₂.group)
    (hc : GlueCross G G' C₁ C₂ P₁ P₂ (a₁ * h₁) (a₂ * h₂)) :
    ∃ w : SubIso (C₁.srcSpan b ⊔ C₂.srcSpan b) (C₁.srcSpan b ⊔ C₂.srcSpan b),
      (∀ x ∈ C₁.srcSpan b, w x = CosetF.srcIso h.hb C₁ h₁ x) ∧
        ∀ x ∈ C₂.srcSpan b, w x = CosetF.srcIso h.hb C₂ h₂ x := by
  have q₁ := CosetF.isQIsometry_of_mem_group h.hC₁ hh₁
  have q₂ := CosetF.isQIsometry_of_mem_group h.hC₂ hh₂
  have hreal := (h.cross_iff (CosetF.srcIso_trans_apply_mul h.hb ht₁ q₁)
    (CosetF.srcIso_trans_apply_mul h.hb ht₂ q₂)).1 hc
  refine h.exists_glue (CosetF.srcIso h.hb C₁ h₁) (CosetF.srcIso h.hb C₂ h₂) fun x hx y hy => ?_
  have hx' : realize b x ∈ C₁.srcSpan b := h.points_sub₁ ⟨x, hx, rfl⟩
  have hy' : realize b y ∈ C₂.srcSpan b := h.points_sub₂ ⟨y, hy, rfl⟩
  have hu₁ := (CosetF.srcIso h.hb C₁ h₁).map_mem hx'
  have hu₂ := (CosetF.srcIso h.hb C₂ h₂).map_mem hy'
  have e := hreal x hx y hy
  rw [SubIso.trans_apply, SubIso.trans_apply, ← hf₁ _ hu₁, ← hf₂ _ hu₂,
    f₀.inner_map (mem_sup_left hu₁) (mem_sup_right hu₂)] at e
  exact e

/-- A descended automorphism permutes the realized points of `P₁ ++ P₂`. -/
theorem GlueHyp.image_descIso (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂)
    {h₁ : GL (Fin C₁.d) ℤ} {h₂ : GL (Fin C₂.d) ℤ} (hh₁ : h₁ ∈ C₁.group) (hh₂ : h₂ ∈ C₂.group)
    {w : SubIso (C₁.srcSpan b ⊔ C₂.srcSpan b) (C₁.srcSpan b ⊔ C₂.srcSpan b)}
    (hw₁ : ∀ x ∈ C₁.srcSpan b, w x = CosetF.srcIso h.hb C₁ h₁ x)
    (hw₂ : ∀ x ∈ C₂.srcSpan b, w x = CosetF.srcIso h.hb C₂ h₂ x) :
    ⇑w '' (realize b '' {x | x ∈ P₁ ++ P₂}) = realize b '' {x | x ∈ P₁ ++ P₂} := by
  have hsplit : realize b '' {x | x ∈ P₁ ++ P₂} =
      realize b '' {x | x ∈ P₁} ∪ realize b '' {x | x ∈ P₂} := by
    rw [← Set.image_union]
    congr 1
    ext x
    exact List.mem_append
  rw [hsplit, Set.image_union, Set.image_congr fun y hy => hw₁ y (h.points_sub₁ hy),
    Set.image_congr fun y hy => hw₂ y (h.points_sub₂ hy), h.image_srcIso₁ hh₁,
    h.image_srcIso₂ hh₂]

/-- `g` (a matrix in the output basis) descends from `(h₁, h₂)`: it is an isometry, and its
realization agrees with those of `h₁` on `V₁` and of `h₂` on `V₂`. -/
private def GlueDesc (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (C₁ C₂ D : CosetF n n')
    (g : GL (Fin D.d) ℤ) (h₁ : GL (Fin C₁.d) ℤ) (h₂ : GL (Fin C₂.d) ℤ) : Prop :=
  IsQIsometry (D.gram G) g ∧ h₁ ∈ C₁.group ∧ h₂ ∈ C₂.group ∧
    (∀ x ∈ C₁.srcSpan b, CosetF.srcIso hb D g x = CosetF.srcIso hb C₁ h₁ x) ∧
    ∀ x ∈ C₂.srcSpan b, CosetF.srcIso hb D g x = CosetF.srcIso hb C₂ h₂ x

private theorem glueDesc_one (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) {D : CosetF n n'}
    (hle : C₁.srcSpan b ⊔ C₂.srcSpan b ≤ D.srcSpan b) : GlueDesc hb C₁ C₂ D 1 1 1 := by
  refine ⟨isQIsometry_iff_mem_aut.2 (aut _).one_mem, one_mem _, one_mem _, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [CosetF.srcIso_one, CosetF.srcIso_one, SubIso.refl_apply_of_mem hx,
      SubIso.refl_apply_of_mem (hle (mem_sup_left hx))]
  · rw [CosetF.srcIso_one, CosetF.srcIso_one, SubIso.refl_apply_of_mem hx,
      SubIso.refl_apply_of_mem (hle (mem_sup_right hx))]

private theorem glueDesc_mul (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) {D : CosetF n n'}
    (hC₁ : C₁.Valid G G') (hC₂ : C₂.Valid G G') {g g' : GL (Fin D.d) ℤ}
    {h₁ h₁' : GL (Fin C₁.d) ℤ} {h₂ h₂' : GL (Fin C₂.d) ℤ} (hd : GlueDesc hb C₁ C₂ D g h₁ h₂)
    (hd' : GlueDesc hb C₁ C₂ D g' h₁' h₂') :
    GlueDesc hb C₁ C₂ D (g * g') (h₁ * h₁') (h₂ * h₂') := by
  obtain ⟨hg, hh₁, hh₂, e₁, e₂⟩ := hd
  obtain ⟨hg', hh₁', hh₂', e₁', e₂'⟩ := hd'
  have q₁ := CosetF.isQIsometry_of_mem_group hC₁ hh₁
  have q₁' := CosetF.isQIsometry_of_mem_group hC₁ hh₁'
  have q₂ := CosetF.isQIsometry_of_mem_group hC₂ hh₂
  have q₂' := CosetF.isQIsometry_of_mem_group hC₂ hh₂'
  refine ⟨isQIsometry_iff_mem_aut.2 ((aut _).mul_mem (isQIsometry_iff_mem_aut.1 hg)
    (isQIsometry_iff_mem_aut.1 hg')), mul_mem hh₁ hh₁', mul_mem hh₂ hh₂', fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [CosetF.srcIso_mul hb hg hg', CosetF.srcIso_mul hb q₁ q₁', SubIso.trans_apply,
      SubIso.trans_apply, e₁' x hx, e₁ _ ((CosetF.srcIso hb C₁ h₁').map_mem hx)]
  · rw [CosetF.srcIso_mul hb hg hg', CosetF.srcIso_mul hb q₂ q₂', SubIso.trans_apply,
      SubIso.trans_apply, e₂' x hx, e₂ _ ((CosetF.srcIso hb C₂ h₂').map_mem hx)]

private theorem glueDesc_inv (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) {D : CosetF n n'}
    (hC₁ : C₁.Valid G G') (hC₂ : C₂.Valid G G')
    (hle : C₁.srcSpan b ⊔ C₂.srcSpan b ≤ D.srcSpan b) {g : GL (Fin D.d) ℤ}
    {h₁ : GL (Fin C₁.d) ℤ} {h₂ : GL (Fin C₂.d) ℤ} (hd : GlueDesc hb C₁ C₂ D g h₁ h₂) :
    GlueDesc hb C₁ C₂ D g⁻¹ h₁⁻¹ h₂⁻¹ := by
  obtain ⟨hg, hh₁, hh₂, e₁, e₂⟩ := hd
  have q₁ := CosetF.isQIsometry_of_mem_group hC₁ hh₁
  have q₂ := CosetF.isQIsometry_of_mem_group hC₂ hh₂
  refine ⟨isQIsometry_iff_mem_aut.2 ((aut _).inv_mem (isQIsometry_iff_mem_aut.1 hg)),
    inv_mem hh₁, inv_mem hh₂, fun x hx => ?_, fun x hx => ?_⟩
  · rw [CosetF.srcIso_inv hb hg, CosetF.srcIso_inv hb q₁]
    have hy : (CosetF.srcIso hb C₁ h₁).symm x ∈ C₁.srcSpan b :=
      (CosetF.srcIso hb C₁ h₁).symm_map_mem hx
    have e : CosetF.srcIso hb D g ((CosetF.srcIso hb C₁ h₁).symm x) = x := by
      rw [e₁ _ hy, SubIso.apply_symm_apply _ hx]
    calc (CosetF.srcIso hb D g).symm x
        = (CosetF.srcIso hb D g).symm (CosetF.srcIso hb D g ((CosetF.srcIso hb C₁ h₁).symm x)) := by
          rw [e]
      _ = (CosetF.srcIso hb C₁ h₁).symm x :=
          SubIso.symm_apply_apply _ (hle (mem_sup_left hy))
  · rw [CosetF.srcIso_inv hb hg, CosetF.srcIso_inv hb q₂]
    have hy : (CosetF.srcIso hb C₂ h₂).symm x ∈ C₂.srcSpan b :=
      (CosetF.srcIso hb C₂ h₂).symm_map_mem hx
    have e : CosetF.srcIso hb D g ((CosetF.srcIso hb C₂ h₂).symm x) = x := by
      rw [e₂ _ hy, SubIso.apply_symm_apply _ hx]
    calc (CosetF.srcIso hb D g).symm x
        = (CosetF.srcIso hb D g).symm (CosetF.srcIso hb D g ((CosetF.srcIso hb C₂ h₂).symm x)) := by
          rw [e]
      _ = (CosetF.srcIso hb C₂ h₂).symm x :=
          SubIso.symm_apply_apply _ (hle (mem_sup_right hy))


omit [FiniteDimensional ℝ E] in
/-- **A matrix relating an integral basis to its images under an isometry is an isometry of the
Gram matrix**: if `B g = Y` and `Y j` realizes `w (B j)` for an isometry `w` of a space containing
the realized basis, then `g` is an integral isometry of `gramOf G B`. -/
theorem descGen_isQIsometry (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) {B : List (Vec n)}
    {Y : Fin B.length → Vec n} {g : GL (Fin B.length) ℤ} (hcol : colComb B.get (ratMat g.1) = Y)
    {V : Submodule ℝ E} (w : SubIso V V) (hBV : ∀ j, realize b (B.get j) ∈ V)
    (hwB : ∀ j, realize b (Y j) = w (realize b (B.get j))) : IsQIsometry (gramOf G B) g := by
  let D : CosetF n n := ⟨B.length, B.get, B.get, []⟩
  have hD : IsQIsometry (D.gram G) g := by
    rw [CosetF.isQIsometry_iff_form_srcImage]
    intro i j
    have hsi : D.srcImage g = Y := by
      rw [CosetF.srcImage_eq_colComb]
      exact hcol
    rw [hsi]
    have e : (form G (Y i) (Y j) : ℝ) = (form G (B.get i) (B.get j) : ℝ) := by
      rw [← inner_realize hb, ← inner_realize hb, hwB, hwB, w.inner_map (hBV i) (hBV j)]
    exact_mod_cast e
  exact hD

/-- **Lemma 5, descent.** Let `(a₁, a₂)` preserve the cross products, and let `gs` generate a
group of block-diagonal pairs `(h₁, h₂)` such that `(a₁ h₁, a₂ h₂)` preserves the cross products,
containing every such pair relative to `(a₁, a₂)`. Then the descended coset is valid and realizes
the glued set. -/
theorem GlueHyp.descendF_spec (O : MembershipOracle) (H : HermiteOracle)
    (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂) {a₁ : GL (Fin C₁.d) ℤ} {a₂ : GL (Fin C₂.d) ℤ}
    (ha₁ : a₁ ∈ C₁.group) (ha₂ : a₂ ∈ C₂.group) (hc : GlueCross G G' C₁ C₂ P₁ P₂ a₁ a₂)
    {gs : List (GL (Fin (C₁.d + C₂.d)) ℤ)}
    (hgs : ∀ k ∈ Subgroup.closure {x | x ∈ gs}, ∃ h₁ ∈ C₁.group, ∃ h₂ ∈ C₂.group,
      k = blockGL h₁ h₂ ∧ GlueCross G G' C₁ C₂ P₁ P₂ (a₁ * h₁) (a₂ * h₂))
    (hcomp : ∀ g₁ ∈ C₁.group, ∀ g₂ ∈ C₂.group, GlueCross G G' C₁ C₂ P₁ P₂ g₁ g₂ →
      ∃ k ∈ Subgroup.closure {x | x ∈ gs}, blockGL g₁ g₂ = blockGL a₁ a₂ * k) :
    (descendF O C₁ C₂ (spanBasis H (P₁ ++ P₂)) ((extProd C₁ C₂).image (blockGL a₁ a₂))
        gs).Valid G G' ∧
      (descendF O C₁ C₂ (spanBasis H (P₁ ++ P₂)) ((extProd C₁ C₂).image (blockGL a₁ a₂))
        gs).Realizes b b' (C₁.srcSpan b ⊔ C₂.srcSpan b) (C₁.repSpan b' ⊔ C₂.repSpan b')
        (glueSet (C₁.realized b b') (C₂.realized b b')) ∧
      (descendF O C₁ C₂ (spanBasis H (P₁ ++ P₂)) ((extProd C₁ C₂).image (blockGL a₁ a₂))
        gs).gens.length ≤ Nat.log 2 (3 ^ ((spanBasis H (P₁ ++ P₂)).length *
          (spanBasis H (P₁ ++ P₂)).length)) := by
  set B := spanBasis H (P₁ ++ P₂) with hBdef
  set D := descendF O C₁ C₂ B ((extProd C₁ C₂).image (blockGL a₁ a₂)) gs with hDdef
  have hB : LinearIndependent ℚ B.get := linearIndependent_spanBasis H _
  have hBspan : span ℤ (Set.range B.get) = span ℤ {x | x ∈ P₁ ++ P₂} := by
    rw [Set.range_list_get]
    exact span_spanBasis H _
  have hDspan : D.srcSpan b = C₁.srcSpan b ⊔ C₂.srcSpan b := h.span_basis H
  have hle : C₁.srcSpan b ⊔ C₂.srcSpan b ≤ D.srcSpan b := hDspan.ge
  have hBV : ∀ j, realize b (B.get j) ∈ C₁.srcSpan b ⊔ C₂.srcSpan b := fun j =>
    hDspan ▸ (subset_span ⟨j, rfl⟩ : realize b (D.src j) ∈ D.srcSpan b)
  have hPV : ∀ x ∈ {x | x ∈ P₁ ++ P₂}, realize b x ∈ C₁.srcSpan b ⊔ C₂.srcSpan b := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact mem_sup_left (h.points_sub₁ ⟨x, hx, rfl⟩)
    · exact mem_sup_right (h.points_sub₂ ⟨x, hx, rfl⟩)
  -- the glued representative `f₀` and its values on the output basis
  obtain ⟨t₁, t₂, f₀, ht₁, ht₂, hf₁, hf₂⟩ := h.exists_rep ha₁ ha₂ hc
  have hf₀s : ∀ k, f₀ (realize b (Fin.append C₁.src C₂.src k)) =
      realize b' (extAdd ((extProd C₁ C₂).image (blockGL a₁ a₂) k)) := by
    intro k
    rw [extAdd_extProd_image]
    exact apply_append_eq f₀ (fun i => by rw [hf₁ _ (subset_span ⟨i, rfl⟩), ht₁])
      (fun i => by rw [hf₂ _ (subset_span ⟨i, rfl⟩), ht₂]) k
  have hf₀B : ∀ j, f₀ (realize b (B.get j)) = realize b' (D.rep j) := fun j =>
    realize_glueApply f₀ hf₀s (h.basis_mem_span H j)
  -- descended generators
  have hdesc : ∀ k ∈ Subgroup.closure {x | x ∈ gs}, ∀ h₁ ∈ C₁.group, ∀ h₂ ∈ C₂.group,
      k = blockGL h₁ h₂ → GlueCross G G' C₁ C₂ P₁ P₂ (a₁ * h₁) (a₂ * h₂) →
      ∃ g : GL (Fin D.d) ℤ, relGL B.get (descSrcF C₁ C₂ B k) = some g ∧
        GlueDesc h.hb C₁ C₂ D g h₁ h₂ := by
    intro k _ h₁ hh₁ h₂ hh₂ hkb hck
    obtain ⟨w, hw₁, hw₂⟩ := h.exists_descIso ht₁ ht₂ hf₁ hf₂ hh₁ hh₂ hck
    have q₁ := CosetF.isQIsometry_of_mem_group h.hC₁ hh₁
    have q₂ := CosetF.isQIsometry_of_mem_group h.hC₂ hh₂
    have hws : ∀ m, w (realize b (Fin.append C₁.src C₂.src m)) =
        realize b (extAdd ((extProd C₁ C₂).srcImage k m)) := by
      intro m
      rw [hkb, extAdd_extProd_srcImage]
      exact apply_append_eq w
        (fun i => by rw [hw₁ _ (subset_span ⟨i, rfl⟩), CosetF.srcIso_apply h.hb q₁])
        (fun i => by rw [hw₂ _ (subset_span ⟨i, rfl⟩), CosetF.srcIso_apply h.hb q₂]) m
    have hwB : ∀ j, realize b (descSrcF C₁ C₂ B k j) = w (realize b (B.get j)) := fun j =>
      (realize_glueApply w hws (h.basis_mem_span H j)).symm
    obtain ⟨g, hg⟩ := exists_gl_colComb_of_image_eq h.hbli hB hBspan hPV w
      (h.image_descIso hh₁ hh₂ hw₁ hw₂) hwB
    have hsrc : D.srcImage g = descSrcF C₁ C₂ B k := hg
    have hgQ : IsQIsometry (D.gram G) g := descGen_isQIsometry h.hb hg w hBV hwB
    have hagree : ∀ y ∈ D.srcSpan b, CosetF.srcIso h.hb D g y = w y := fun y hy =>
      LinearMap.eqOn_span (s := Set.range fun j => realize b (D.src j))
        (f := (CosetF.srcIso h.hb D g).toLinearMap) (g := w.toLinearMap)
        (by
          rintro _ ⟨j, rfl⟩
          show CosetF.srcIso h.hb D g (realize b (D.src j)) = w (realize b (B.get j))
          rw [CosetF.srcIso_apply h.hb hgQ, hsrc, hwB]) hy
    refine ⟨g, relGL_eq_some hB hg, hgQ, hh₁, hh₂, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hagree x (hle (mem_sup_left hx)), hw₁ x hx]
    · rw [hagree x (hle (mem_sup_right hx)), hw₂ x hx]
  -- the pruned generators
  set L := gs.filterMap fun k => relGL B.get (descSrcF C₁ C₂ B k) with hL
  have hLdesc : ∀ g ∈ L, ∃ h₁ h₂, GlueDesc h.hb C₁ C₂ D g h₁ h₂ := by
    intro g hg
    obtain ⟨k, hk, hkg⟩ := List.mem_filterMap.1 hg
    obtain ⟨h₁, hh₁, h₂, hh₂, hkb, hck⟩ := hgs k (Subgroup.subset_closure hk)
    obtain ⟨g', hg', hd⟩ := hdesc k (Subgroup.subset_closure hk) h₁ hh₁ h₂ hh₂ hkb hck
    rw [hkg] at hg'
    cases hg'
    exact ⟨h₁, h₂, hd⟩
  have hLQ : ∀ g ∈ L, IsQIsometry (D.gram G) g := fun g hg => by
    obtain ⟨_, _, hd⟩ := hLdesc g hg
    exact hd.1
  have hDQ : (D.gram G).PosDef := CosetF.posDef_gram h.hb h.hbli hB
  obtain ⟨hcl, hmemL, hstrict⟩ := matPrune_spec O hDQ L [] (by simp) hLQ
  have hDgroup : D.group = Subgroup.closure {x | x ∈ L} := by
    rw [List.nil_append] at hcl
    exact hcl
  -- every element of the output group descends from a pair
  have hind₁ : ∀ g ∈ D.group, ∃ h₁ h₂, GlueDesc h.hb C₁ C₂ D g h₁ h₂ := by
    intro g hg
    rw [hDgroup] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hLdesc x hx
    | one => exact ⟨1, 1, glueDesc_one h.hb hle⟩
    | mul x y _ _ hx hy =>
      obtain ⟨h₁, h₂, hx⟩ := hx
      obtain ⟨h₁', h₂', hy⟩ := hy
      exact ⟨_, _, glueDesc_mul h.hb h.hC₁ h.hC₂ hx hy⟩
    | inv x _ hx =>
      obtain ⟨h₁, h₂, hx⟩ := hx
      exact ⟨_, _, glueDesc_inv h.hb h.hC₁ h.hC₂ hle hx⟩
  -- every pair of the filtered group descends to an element of the output group
  have hind₂ : ∀ k ∈ Subgroup.closure {x | x ∈ gs}, ∃ g ∈ D.group, ∃ h₁ h₂,
      k = blockGL h₁ h₂ ∧ GlueDesc h.hb C₁ C₂ D g h₁ h₂ := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨h₁, hh₁, h₂, hh₂, hkb, hck⟩ := hgs x (Subgroup.subset_closure hx)
      obtain ⟨g, hg, hd⟩ := hdesc x (Subgroup.subset_closure hx) h₁ hh₁ h₂ hh₂ hkb hck
      refine ⟨g, ?_, h₁, h₂, hkb, hd⟩
      rw [hDgroup]
      exact Subgroup.subset_closure (List.mem_filterMap.2 ⟨x, hx, hg⟩)
    | one => exact ⟨1, one_mem _, 1, 1, blockGL_one.symm, glueDesc_one h.hb hle⟩
    | mul x y _ _ hx hy =>
      obtain ⟨g, hg, h₁, h₂, rfl, hd⟩ := hx
      obtain ⟨g', hg', h₁', h₂', rfl, hd'⟩ := hy
      exact ⟨g * g', mul_mem hg hg', _, _, blockGL_mul _ _ _ _,
        glueDesc_mul h.hb h.hC₁ h.hC₂ hd hd'⟩
    | inv x _ hx =>
      obtain ⟨g, hg, h₁, h₂, rfl, hd⟩ := hx
      exact ⟨g⁻¹, inv_mem hg, _, _, blockGL_inv _ _, glueDesc_inv h.hb h.hC₁ h.hC₂ hle hd⟩
  -- validity
  have hvalid : D.Valid G G' := by
    refine ⟨hB, fun i j => ?_, fun g hg => ?_⟩
    · have e : (form G' (D.rep i) (D.rep j) : ℝ) = (form G (D.src i) (D.src j) : ℝ) := by
        rw [← inner_realize h.hb', ← inner_realize h.hb, ← hf₀B, ← hf₀B,
          f₀.inner_map (hBV i) (hBV j)]
      exact_mod_cast e
    · rcases hmemL g hg with h0 | h0
      · simp at h0
      · exact hLQ g h0
  -- the realized output maps
  let f₀' : SubIso (D.srcSpan b) (C₁.repSpan b' ⊔ C₂.repSpan b') := f₀.congr hDspan.symm rfl
  have himage : ∀ g, IsQIsometry (D.gram G) g → ∀ j,
      ((CosetF.srcIso h.hb D g).trans f₀') (realize b (D.src j)) = realize b' (D.image g j) := by
    intro g hg j
    have e := CosetF.srcIso_trans_apply_mul (b' := b') h.hb (t := f₀') (g := 1)
      (fun i => by rw [CosetF.image_one]; exact hf₀B i) hg j
    rwa [one_mul] at e
  have hbound : D.gens.length ≤ Nat.log 2 (3 ^ (B.length * B.length)) := by
    have hDgQ : ∀ x ∈ D.gens, IsQIsometry (D.gram G) x := hvalid.isQIsometry
    exact (length_le_log_card_closure hDQ hDgQ (hstrict IsStrictEnlargement.nil)).trans
      (Nat.log_mono_right (card_le_three_pow hDQ (closure_le_aut hDgQ)))
  refine ⟨hvalid, ⟨hDspan.symm, ?_, fun u => ⟨?_, ?_⟩⟩, hbound⟩
  · -- the target span
    show C₁.repSpan b' ⊔ C₂.repSpan b' = span ℝ (Set.range fun j => realize b' (D.rep j))
    rw [show (fun j => realize b' (D.rep j)) = fun j => f₀ (realize b (B.get j)) from
      funext fun j => (hf₀B j).symm]
    exact (span_range_apply_eq f₀ hDspan.symm).symm
  · -- glued maps are realized
    rintro ⟨⟨s₁, ⟨g₁, hg₁, hs₁⟩, hu₁⟩, ⟨s₂, ⟨g₂, hg₂, hs₂⟩, hu₂⟩⟩
    have hcr : GlueCross G G' C₁ C₂ P₁ P₂ g₁ g₂ := (h.cross_iff hs₁ hs₂).2 fun x hx y hy => by
      have hx' := h.points_sub₁ ⟨x, hx, rfl⟩
      have hy' := h.points_sub₂ ⟨y, hy, rfl⟩
      rw [← hu₁ _ hx', ← hu₂ _ hy']
      exact u.inner_map (mem_sup_left hx') (mem_sup_right hy')
    obtain ⟨k, hk, hke⟩ := hcomp g₁ hg₁ g₂ hg₂ hcr
    obtain ⟨g, hg, h₁, h₂, rfl, hd⟩ := hind₂ k hk
    rw [blockGL_mul] at hke
    obtain ⟨e₁, e₂⟩ := blockGL_injective hke
    have q₁ := CosetF.isQIsometry_of_mem_group h.hC₁ hd.2.1
    have q₂ := CosetF.isQIsometry_of_mem_group h.hC₂ hd.2.2.1
    have hs₁' : s₁ = (CosetF.srcIso h.hb C₁ h₁).trans t₁ := CosetF.eq_of_apply_src_eq fun i => by
      rw [hs₁ i, CosetF.srcIso_trans_apply_mul h.hb ht₁ q₁ i, e₁]
    have hs₂' : s₂ = (CosetF.srcIso h.hb C₂ h₂).trans t₂ := CosetF.eq_of_apply_src_eq fun i => by
      rw [hs₂ i, CosetF.srcIso_trans_apply_mul h.hb ht₂ q₂ i, e₂]
    have hV₁ : ∀ x ∈ C₁.srcSpan b, u x = ((CosetF.srcIso h.hb D g).trans f₀') x := by
      intro x hx
      rw [SubIso.trans_apply, SubIso.congr_apply, hd.2.2.2.1 x hx,
        hf₁ _ ((CosetF.srcIso h.hb C₁ h₁).map_mem hx), hu₁ x hx, hs₁', SubIso.trans_apply]
    have hV₂ : ∀ x ∈ C₂.srcSpan b, u x = ((CosetF.srcIso h.hb D g).trans f₀') x := by
      intro x hx
      rw [SubIso.trans_apply, SubIso.congr_apply, hd.2.2.2.2 x hx,
        hf₂ _ ((CosetF.srcIso h.hb C₂ h₂).map_mem hx), hu₂ x hx, hs₂', SubIso.trans_apply]
    refine ⟨g, hg, fun j => ?_⟩
    rw [← himage g hd.1 j]
    exact SubIso.eqOn_sup hV₁ hV₂ _ (hBV j)
  · -- realized maps are glued
    rintro ⟨g, hg, hu⟩
    obtain ⟨h₁, h₂, hd⟩ := hind₁ g hg
    have q₁ := CosetF.isQIsometry_of_mem_group h.hC₁ hd.2.1
    have q₂ := CosetF.isQIsometry_of_mem_group h.hC₂ hd.2.2.1
    have hu' : ∀ x ∈ C₁.srcSpan b ⊔ C₂.srcSpan b,
        u x = ((CosetF.srcIso h.hb D g).trans f₀') x := by
      intro x hx
      rw [← hDspan] at hx
      exact LinearMap.eqOn_span (s := Set.range fun j => realize b (D.src j))
        (f := u.toLinearMap) (g := ((CosetF.srcIso h.hb D g).trans f₀').toLinearMap)
        (by
          rintro _ ⟨j, rfl⟩
          exact (hu j).trans (himage g hd.1 j).symm) hx
    refine ⟨⟨(CosetF.srcIso h.hb C₁ h₁).trans t₁,
      ⟨a₁ * h₁, mul_mem ha₁ hd.2.1, CosetF.srcIso_trans_apply_mul h.hb ht₁ q₁⟩,
      fun x hx => ?_⟩, ⟨(CosetF.srcIso h.hb C₂ h₂).trans t₂,
      ⟨a₂ * h₂, mul_mem ha₂ hd.2.2.1, CosetF.srcIso_trans_apply_mul h.hb ht₂ q₂⟩,
      fun x hx => ?_⟩⟩
    · rw [hu' x (mem_sup_left hx), SubIso.trans_apply, SubIso.congr_apply, hd.2.2.2.1 x hx,
        hf₁ _ ((CosetF.srcIso h.hb C₁ h₁).map_mem hx), SubIso.trans_apply]
    · rw [hu' x (mem_sup_right hx), SubIso.trans_apply, SubIso.congr_apply, hd.2.2.2.2 x hx,
        hf₂ _ ((CosetF.srcIso h.hb C₂ h₂).map_mem hx), SubIso.trans_apply]

/-- **Lemma 5, the nonempty case**: the output is valid, realizes the glued set, and has at most
`⌊log₂ 3^(d²)⌋` generators. -/
theorem GlueHyp.glue2F_eq_some (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) (h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂) {C : CosetF n n'}
    (hC : glue2F F O H G G' P₁ P₂ P₁' P₂' C₁ C₂ = some C) :
    C.Valid G G' ∧
      C.Realizes b b' (C₁.srcSpan b ⊔ C₂.srcSpan b) (C₁.repSpan b' ⊔ C₂.repSpan b')
        (glueSet (C₁.realized b b') (C₂.realized b b')) ∧
      C.gens.length ≤ Nat.log 2 (3 ^ (C.d * C.d)) := by
  obtain ⟨⟨r, gs⟩, hF, rfl⟩ := Option.map_eq_some_iff.1 hC
  obtain ⟨-, hDmaps⟩ := (h.filter_spec F).2 r gs hF
  -- the external images are injective
  have hrepli : LinearIndependent ℚ (extProd C₁ C₂).rep :=
    linearIndependent_extAppend
      (CosetF.linearIndependent_rep h.hC₁ (CosetF.posDef_gram h.hb h.hbli h.hC₁.linearIndependent))
      (CosetF.linearIndependent_rep h.hC₂ (CosetF.posDef_gram h.hb h.hbli h.hC₂.linearIndependent))
  have himinj : ∀ k k' : GL (Fin (C₁.d + C₂.d)) ℤ,
      (extProd C₁ C₂).image k = (extProd C₁ C₂).image k' → k = k' := by
    intro k k' e
    rw [CosetF.image_eq_colComb, CosetF.image_eq_colComb] at e
    exact Units.ext (Matrix.map_injective Int.cast_injective (colComb_injective hrepli e))
  -- the representative of the filtered coset is a surviving pair `(a₁, a₂)`
  have hr : r ∈ ((extProd C₁ C₂).withRep r gs).maps :=
    ⟨1, one_mem _, (CosetF.image_one ((extProd C₁ C₂).withRep r gs)).symm⟩
  obtain ⟨⟨k₀, hk₀, hrk⟩, hrm⟩ := (hDmaps r).1 hr
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := mem_extProd_group.1 hk₀
  subst hrk
  have hc₀ := (h.recordsMatch_iff ha₁ ha₂).1 hrm
  have hwk : ∀ k, ((extProd C₁ C₂).withRep ((extProd C₁ C₂).image (blockGL a₁ a₂)) gs).image k =
      (extProd C₁ C₂).image (blockGL a₁ a₂ * k) := fun k =>
    (CosetF.image_mul (extProd C₁ C₂) (blockGL a₁ a₂) k).symm
  -- the filtered group consists of surviving relative pairs
  have hgs : ∀ k ∈ Subgroup.closure {x | x ∈ gs}, ∃ h₁ ∈ C₁.group, ∃ h₂ ∈ C₂.group,
      k = blockGL h₁ h₂ ∧ GlueCross G G' C₁ C₂ P₁ P₂ (a₁ * h₁) (a₂ * h₂) := by
    intro k hk
    have hm : ((extProd C₁ C₂).withRep ((extProd C₁ C₂).image (blockGL a₁ a₂)) gs).image k ∈
        ((extProd C₁ C₂).withRep ((extProd C₁ C₂).image (blockGL a₁ a₂)) gs).maps :=
      ⟨k, hk, rfl⟩
    obtain ⟨⟨k', hk', hke⟩, hkm⟩ := (hDmaps _).1 hm
    rw [hwk] at hke hkm
    have hkk : blockGL a₁ a₂ * k = k' := himinj _ _ hke
    have hkmem : k ∈ (extProd C₁ C₂).group := by
      have e : k = (blockGL a₁ a₂)⁻¹ * k' := by rw [← hkk, inv_mul_cancel_left]
      rw [e]
      exact mul_mem (inv_mem hk₀) hk'
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_extProd_group.1 hkmem
    refine ⟨h₁, hh₁, h₂, hh₂, rfl, ?_⟩
    rw [blockGL_mul] at hkm
    exact (h.recordsMatch_iff (mul_mem ha₁ hh₁) (mul_mem ha₂ hh₂)).1 hkm
  -- and contains every surviving pair, relative to `(a₁, a₂)`
  have hcomp : ∀ g₁ ∈ C₁.group, ∀ g₂ ∈ C₂.group, GlueCross G G' C₁ C₂ P₁ P₂ g₁ g₂ →
      ∃ k ∈ Subgroup.closure {x | x ∈ gs}, blockGL g₁ g₂ = blockGL a₁ a₂ * k := by
    intro g₁ hg₁ g₂ hg₂ hcr
    have hm := (hDmaps ((extProd C₁ C₂).image (blockGL g₁ g₂))).2
      ⟨⟨blockGL g₁ g₂, mem_extProd_group.2 ⟨g₁, hg₁, g₂, hg₂, rfl⟩, rfl⟩,
        (h.recordsMatch_iff hg₁ hg₂).2 hcr⟩
    obtain ⟨k, hk, hke⟩ := hm
    refine ⟨k, hk, himinj _ _ ?_⟩
    rw [hke, hwk]
  exact h.descendF_spec O H ha₁ ha₂ hc₀ hgs hcomp

end DescentSpec

/-! ### Lemma 5 for two pieces -/

section Glue2Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')}
  {C₁ C₂ : CosetF n n'}

/-- **Lemma 5 for two pieces** (correctness of `glue2F`). Let `b`, `b'` be linearly independent
real realizations of the two coordinate systems, with Gram matrices `G`, `G'`. Let `C₁`, `C₂` be
valid compact cosets realizing sets `T₁ ⊆ Iso(V₁, V₁')`, `T₂ ⊆ Iso(V₂, V₂')`, where
`Vᵢ = ⟨Pᵢ⟩`, and whose members carry the points `Pᵢ` onto `Pᵢ'` (`Cᵢ ⊆ Iso(Pᵢ, Pᵢ')`). Then
`glue2F` returns `none` exactly when no isometry `f : V₁ + V₂ → V₁' + V₂'` has restrictions in
`T₁` and `T₂`, and otherwise a valid compact coset realizing exactly the set of these isometries
(`glueSet T₁ T₂`, in the paper's form by `mem_glueSet_iff_restrict`), with at most
`⌊log₂ 3^(d²)⌋` generators. -/
theorem glue2F_spec (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hb'li : LinearIndependent ℝ b')
    (hC₁ : C₁.Valid G G') (hC₂ : C₂.Valid G G') {V₁ V₂ V₁' V₂' : Submodule ℝ E}
    (hV₁ : V₁ = span ℝ (realize b '' {x | x ∈ P₁}))
    (hV₂ : V₂ = span ℝ (realize b '' {x | x ∈ P₂})) {T₁ : Set (SubIso V₁ V₁')}
    {T₂ : Set (SubIso V₂ V₂')} (hT₁ : C₁.Realizes b b' V₁ V₁' T₁)
    (hT₂ : C₂.Realizes b b' V₂ V₂' T₂)
    (hcar₁ : ∀ t ∈ T₁, t.Carries (realize b '' {x | x ∈ P₁}) (realize b' '' {x | x ∈ P₁'}))
    (hcar₂ : ∀ t ∈ T₂, t.Carries (realize b '' {x | x ∈ P₂}) (realize b' '' {x | x ∈ P₂'})) :
    (glue2F F O H G G' P₁ P₂ P₁' P₂' C₁ C₂ = none ↔
        (glueSet T₁ T₂ : Set (SubIso (V₁ ⊔ V₂) (V₁' ⊔ V₂'))) = ∅) ∧
      ∀ C, glue2F F O H G G' P₁ P₂ P₁' P₂' C₁ C₂ = some C →
        C.Valid G G' ∧ C.Realizes b b' (V₁ ⊔ V₂) (V₁' ⊔ V₂') (glueSet T₁ T₂) ∧
          C.gens.length ≤ Nat.log 2 (3 ^ (C.d * C.d)) := by
  obtain ⟨rfl, rfl, hT₁⟩ := hT₁
  obtain ⟨rfl, rfl, hT₂⟩ := hT₂
  have e₁ : T₁ = C₁.realized b b' := Set.ext hT₁
  have e₂ : T₂ = C₂.realized b b' := Set.ext hT₂
  subst e₁ e₂
  have h : GlueHyp b b' G G' P₁ P₂ P₁' P₂' C₁ C₂ :=
    ⟨hb, hb', hbli, hb'li, hC₁, hC₂, hV₁, hV₂, hcar₁, hcar₂⟩
  exact ⟨h.glue2F_eq_none_iff F O H, fun C hC => h.glue2F_eq_some F O H hC⟩

/-- The output of `glue2F` is a descent over the integral basis `spanBasis H (P₁ ++ P₂)` of
`ℤ(P₁ ∪ P₂)`: its reference basis depends only on the source points. -/
theorem glue2F_eq_some_iff {F : PointFilter} {O : MembershipOracle} {H : HermiteOracle}
    {C : CosetF n n'} :
    glue2F F O H G G' P₁ P₂ P₁' P₂' C₁ C₂ = some C ↔
      ∃ r gs, F.run (extGram G) (extGram G') (extProd C₁ C₂)
          (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
          (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') = some (r, gs) ∧
        descendF O C₁ C₂ (spanBasis H (P₁ ++ P₂)) r gs = C := by
  rw [glue2F, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨r, gs⟩, h1, h2⟩
    exact ⟨r, gs, h1, h2⟩
  · rintro ⟨r, gs, h1, h2⟩
    exact ⟨(r, gs), h1, h2⟩

omit [FiniteDimensional ℝ E] in
/-- Members of the glued set carry `P₁ ∪ P₂` onto `P₁' ∪ P₂'` when the members of `T₁`, `T₂`
carry the pieces. -/
theorem carries_of_mem_glueSet {V V' V₁ V₁' V₂ V₂' : Submodule ℝ E} {T₁ : Set (SubIso V₁ V₁')}
    {T₂ : Set (SubIso V₂ V₂')} (hV₁ : realize b '' {x | x ∈ P₁} ⊆ V₁)
    (hV₂ : realize b '' {x | x ∈ P₂} ⊆ V₂)
    (hcar₁ : ∀ t ∈ T₁, t.Carries (realize b '' {x | x ∈ P₁}) (realize b' '' {x | x ∈ P₁'}))
    (hcar₂ : ∀ t ∈ T₂, t.Carries (realize b '' {x | x ∈ P₂}) (realize b' '' {x | x ∈ P₂'}))
    {f : SubIso V V'} (hf : f ∈ glueSet T₁ T₂) :
    f.Carries (realize b '' {x | x ∈ P₁ ++ P₂}) (realize b' '' {x | x ∈ P₁' ++ P₂'}) := by
  obtain ⟨⟨t₁, ht₁, hf₁⟩, ⟨t₂, ht₂, hf₂⟩⟩ := hf
  have hsplit : ∀ {m : ℕ} (c : Fin m → E) (Q₁ Q₂ : List (Vec m)),
      realize c '' {x | x ∈ Q₁ ++ Q₂} = realize c '' {x | x ∈ Q₁} ∪ realize c '' {x | x ∈ Q₂} := by
    intro m c Q₁ Q₂
    rw [← Set.image_union]
    congr 1
    ext x
    exact List.mem_append
  show ⇑f '' _ = _
  rw [hsplit, hsplit, Set.image_union, Set.image_congr fun y hy => hf₁ y (hV₁ hy),
    Set.image_congr fun y hy => hf₂ y (hV₂ hy)]
  exact congrArg₂ (· ∪ ·) (hcar₁ t₁ ht₁) (hcar₂ t₂ ht₂)

end Glue2Main

/-! ### Iterated gluing (Lemma 5 for `k` pieces) -/

section GlueIter

/-- The concatenated point lists of the pieces `0, …, k - 1`. -/
def piecePts {α : Type*} {k : ℕ} (P : Fin k → List α) : List α :=
  (List.ofFn P).flatten

/-- The members of the concatenated point lists. -/
theorem mem_piecePts {α : Type*} {k : ℕ} {P : Fin k → List α} {x : α} :
    x ∈ piecePts P ↔ ∃ i, x ∈ P i := by
  simp only [piecePts, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨l, ⟨i, rfl⟩, hx⟩
    exact ⟨i, hx⟩
  · rintro ⟨i, hx⟩
    exact ⟨P i, ⟨i, rfl⟩, hx⟩

/-- **Lemma 5** (Level F): iterated gluing of `k` pieces with point lists `P i`, `P' i` and
compact cosets `C i` (`none` for an empty constraint). For `k = 0` the result is the zero map; an
empty constraint gives `none`; otherwise the first `k` pieces are glued (with the concatenation of
their point lists as the point list of the first factor) and then glued with the last piece by
`glue2F`. -/
def glueF (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    ∀ k : ℕ, (Fin k → List (Vec n)) → (Fin k → List (Vec n')) → (Fin k → Option (CosetF n n')) →
      Option (CosetF n n')
  | 0, _, _, _ => some (zeroCosetF n n')
  | k + 1, P, P', C =>
    (glueF F O H G G' k (fun i => P i.castSucc) (fun i => P' i.castSucc)
        (fun i => C i.castSucc)).bind fun A =>
      (C (Fin.last k)).bind fun c =>
        glue2F F O H G G' (piecePts fun i : Fin k => P i.castSucc) (P (Fin.last k))
          (piecePts fun i : Fin k => P' i.castSucc) (P' (Fin.last k)) A c

/-- For `k = 0`, `glueF` returns the zero map. -/
theorem glueF_zero (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (P : Fin 0 → List (Vec n)) (P' : Fin 0 → List (Vec n')) (C : Fin 0 → Option (CosetF n n')) :
    glueF F O H G G' 0 P P' C = some (zeroCosetF n n') :=
  rfl

/-- The recursion step of `glueF`: glue the first `k` pieces, then the last one. -/
theorem glueF_succ (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (k : ℕ)
    (P : Fin (k + 1) → List (Vec n)) (P' : Fin (k + 1) → List (Vec n'))
    (C : Fin (k + 1) → Option (CosetF n n')) :
    glueF F O H G G' (k + 1) P P' C =
      (glueF F O H G G' k (fun i => P i.castSucc) (fun i => P' i.castSucc)
          (fun i => C i.castSucc)).bind fun A =>
        (C (Fin.last k)).bind fun c =>
          glue2F F O H G G' (piecePts fun i : Fin k => P i.castSucc) (P (Fin.last k))
            (piecePts fun i : Fin k => P' i.castSucc) (P' (Fin.last k)) A c :=
  rfl

/-- **An empty constraint gives the empty coset.** -/
theorem glueF_eq_none_of_eq_none (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    ∀ (k : ℕ) (P : Fin k → List (Vec n)) (P' : Fin k → List (Vec n'))
      (C : Fin k → Option (CosetF n n')), (∃ i, C i = none) → glueF F O H G G' k P P' C = none
  | 0, _, _, _, ⟨i, _⟩ => i.elim0
  | k + 1, P, P', C, ⟨i, hi⟩ => by
    rw [glueF_succ]
    induction i using Fin.lastCases with
    | last => rw [hi]; cases glueF F O H G G' k _ _ _ <;> rfl
    | cast j =>
      rw [glueF_eq_none_of_eq_none F O H G G' k _ _ _ ⟨j, hi⟩]
      rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 5's output set** for `k` pieces: the isometries `f : V → V'` that agree on each piece
`W i` with a member of `T i`, i.e. whose restrictions lie in the `T i`. -/
def gluedSet {k : ℕ} {W W' : Fin k → Submodule ℝ E} {V V' : Submodule ℝ E}
    (T : ∀ i, Set (SubIso (W i) (W' i))) : Set (SubIso V V') :=
  {f | ∀ i, ∃ t ∈ T i, ∀ x ∈ W i, f x = t x}

/-- `C` realizes `T`, the empty coset `none` realizing the empty set. -/
def OptRealizes (b : Fin n → E) (b' : Fin n' → E) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) :
    Option (CosetF n n') → (V V' : Submodule ℝ E) → Set (SubIso V V') → Prop
  | none, _, _, T => T = ∅
  | some c, V, V', T => c.Valid G G' ∧ c.Realizes b b' V V' T

/-- The realized span of the concatenated point lists is the sum of the pieces. -/
theorem span_piecePts (b : Fin n → E) {k : ℕ} (P : Fin k → List (Vec n)) :
    span ℝ (realize b '' {x | x ∈ piecePts P}) = ⨆ i, span ℝ (realize b '' {x | x ∈ P i}) := by
  have h : {x | x ∈ piecePts P} = ⋃ i, {x | x ∈ P i} := by
    ext x
    rw [Set.mem_ofPred_eq, mem_piecePts, Set.mem_iUnion]
    rfl
  rw [h, Set.image_iUnion, span_iUnion]

/-- A sum over `Fin (k + 1)` splits off its last term. -/
theorem iSup_fin_succ_eq {k : ℕ} (W : Fin (k + 1) → Submodule ℝ E) :
    (⨆ i, W i) = (⨆ i : Fin k, W i.castSucc) ⊔ W (Fin.last k) := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    induction i using Fin.lastCases with
    | last => exact le_sup_right
    | cast j => exact le_sup_of_le_left (le_iSup (fun j : Fin k => W j.castSucc) j)
  · exact sup_le (iSup_le fun j => le_iSup W j.castSucc) (le_iSup W (Fin.last k))

private theorem glue_points_iUnion {m : ℕ} (c : Fin m → E) {k : ℕ} (P : Fin k → List (Vec m)) :
    realize c '' {x | x ∈ piecePts P} = ⋃ i, realize c '' {x | x ∈ P i} := by
  rw [← Set.image_iUnion]
  congr 1
  ext x
  rw [Set.mem_ofPred_eq, mem_piecePts, Set.mem_iUnion]
  rfl

/-- Members of the glued set carry the concatenated points onto the concatenated primed points. -/
theorem carries_of_mem_gluedSet {b : Fin n → E} {b' : Fin n' → E} {k : ℕ}
    {P : Fin k → List (Vec n)} {P' : Fin k → List (Vec n')} {W W' : Fin k → Submodule ℝ E}
    {V V' : Submodule ℝ E} {T : ∀ i, Set (SubIso (W i) (W' i))}
    (hW : ∀ i, realize b '' {x | x ∈ P i} ⊆ W i)
    (hcar : ∀ i, ∀ t ∈ T i, t.Carries (realize b '' {x | x ∈ P i}) (realize b' '' {x | x ∈ P' i}))
    {f : SubIso V V'} (hf : f ∈ gluedSet T) :
    f.Carries (realize b '' {x | x ∈ piecePts P}) (realize b' '' {x | x ∈ piecePts P'}) := by
  show ⇑f '' _ = _
  rw [glue_points_iUnion, glue_points_iUnion, Set.image_iUnion]
  refine Set.iUnion_congr fun i => ?_
  obtain ⟨t, ht, hft⟩ := hf i
  rw [Set.image_congr fun y hy => hft y (hW i hy)]
  exact hcar i t ht

/-- A member of the glued set maps the sum of the pieces onto the sum of their targets. -/
theorem map_iSup_eq_of_mem_gluedSet {k : ℕ} {W W' : Fin k → Submodule ℝ E}
    {V V' : Submodule ℝ E} {T : ∀ i, Set (SubIso (W i) (W' i))} {f : SubIso V V'}
    (hf : f ∈ gluedSet T) : (⨆ i, W i).map f.toLinearMap = ⨆ i, W' i := by
  rw [Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  obtain ⟨t, -, hft⟩ := hf i
  rw [← t.map_eq_target]
  ext y
  simp only [Submodule.mem_map, SubIso.coe_toLinearMap]
  exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, (hft x hx).symm.trans hxy⟩,
    fun ⟨x, hx, hxy⟩ => ⟨x, hx, (hft x hx).trans hxy⟩⟩

variable [FiniteDimensional ℝ E]

/-- Gluing the first `k` pieces and then the last one gives the glued set of all `k + 1`
pieces. -/
theorem glueSet_gluedSet_eq {k : ℕ} {W W' : Fin (k + 1) → Submodule ℝ E}
    {T : ∀ i, Set (SubIso (W i) (W' i))} {X Y : Submodule ℝ E}
    (hX : (⨆ i : Fin k, W i.castSucc) ≤ X) :
    (glueSet (gluedSet (fun i : Fin k => T i.castSucc) :
        Set (SubIso (⨆ i : Fin k, W i.castSucc) (⨆ i : Fin k, W' i.castSucc)))
      (T (Fin.last k)) : Set (SubIso X Y)) = gluedSet T := by
  ext f
  constructor
  · rintro ⟨⟨s, hs, hfs⟩, ⟨t, ht, hft⟩⟩ i
    induction i using Fin.lastCases with
    | last => exact ⟨t, ht, hft⟩
    | cast j =>
      obtain ⟨t', ht', hst⟩ := hs j
      exact ⟨t', ht', fun x hx =>
        (hfs x (le_iSup (fun j : Fin k => W j.castSucc) j hx)).trans (hst x hx)⟩
  · intro hf
    have hf' : f ∈ (gluedSet (fun i : Fin k => T i.castSucc) : Set (SubIso X Y)) :=
      fun j => hf j.castSucc
    have hmap := map_iSup_eq_of_mem_gluedSet hf'
    refine ⟨⟨f.restrict hX hmap, fun j => ?_, fun x hx =>
      (f.restrict_apply_of_mem hX hmap hx).symm⟩, hf (Fin.last k)⟩
    obtain ⟨t, ht, hft⟩ := hf j.castSucc
    exact ⟨t, ht, fun x hx => (f.restrict_apply_of_mem hX hmap
      (le_iSup (fun j : Fin k => W j.castSucc) j hx)).trans (hft x hx)⟩

/-- The glued set of `k` pieces in the paper's form `{f : V → V' : f|W i ∈ T i for all i}`
(`SubIso.restrict`). -/
theorem mem_gluedSet_iff_restrict {k : ℕ} {W W' : Fin k → Submodule ℝ E} {V' : Submodule ℝ E}
    {T : ∀ i, Set (SubIso (W i) (W' i))} (f : SubIso (⨆ i, W i) V') :
    f ∈ gluedSet T ↔
      ∀ i, ∃ h : (W i).map f.toLinearMap = W' i, f.restrict (le_iSup W i) h ∈ T i :=
  forall_congr' fun i => exists_agree_iff_restrict f (le_iSup W i) (T i)

/-- **Lemma 5** (correctness of `glueF`). Let `b`, `b'` be linearly independent real realizations
with Gram matrices `G`, `G'`. For `k` pieces with point lists `P i`, `P' i`, spans
`W i = ⟨P i⟩`, and constraints `C i` realizing `T i ⊆ Iso(W i, W' i)` (`none` realizing `∅`)
whose members carry `P i` onto `P' i`, `glueF` returns `none` exactly when no isometry
`f : Σ W i → Σ W' i` has all its restrictions in the `T i`, and otherwise a valid compact coset
realizing exactly the set of these isometries (`gluedSet T`), with at most `⌊log₂ 3^(d²)⌋`
generators. For `k = 0` this is the zero map. -/
theorem glueF_spec (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ}
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hb'li : LinearIndependent ℝ b') :
    ∀ {k : ℕ} {P : Fin k → List (Vec n)} {P' : Fin k → List (Vec n')}
      {C : Fin k → Option (CosetF n n')} {W W' : Fin k → Submodule ℝ E}
      (_hW : ∀ i, W i = span ℝ (realize b '' {x | x ∈ P i}))
      {T : ∀ i, Set (SubIso (W i) (W' i))}
      (_hC : ∀ i, OptRealizes b b' G G' (C i) (W i) (W' i) (T i))
      (_hcar : ∀ i, ∀ t ∈ T i,
        t.Carries (realize b '' {x | x ∈ P i}) (realize b' '' {x | x ∈ P' i})),
      (glueF F O H G G' k P P' C = none ↔
          (gluedSet T : Set (SubIso (⨆ i, W i) (⨆ i, W' i))) = ∅) ∧
        ∀ D, glueF F O H G G' k P P' C = some D →
          D.Valid G G' ∧ D.Realizes b b' (⨆ i, W i) (⨆ i, W' i) (gluedSet T) ∧
            D.gens.length ≤ Nat.log 2 (3 ^ (D.d * D.d))
  | 0, P, P', C, W, W', hW, T, hC, hcar => by
    have hV : (⨆ i : Fin 0, W i) = ⊥ := iSup_of_empty _
    have hV' : (⨆ i : Fin 0, W' i) = ⊥ := iSup_of_empty _
    have hall : ∀ f : SubIso (⨆ i, W i) (⨆ i, W' i), f ∈ gluedSet T := fun f i => i.elim0
    refine ⟨?_, ?_⟩
    · rw [glueF_zero]
      refine iff_of_false (Option.some_ne_none _) fun hempty => ?_
      have hmem := hall ((SubIso.refl ⊥).congr hV.symm hV'.symm)
      rw [hempty] at hmem
      exact hmem
    · intro D hD
      rw [glueF_zero, Option.some.injEq] at hD
      subst hD
      refine ⟨⟨linearIndependent_empty_type, fun i => i.elim0, fun g hg => by cases hg⟩,
        ⟨?_, ?_, fun u => ⟨fun _ => ⟨1, one_mem _, fun i => i.elim0⟩, fun _ => hall u⟩⟩, ?_⟩
      · rw [hV, Set.range_eq_empty, span_empty]
      · rw [hV', Set.range_eq_empty, span_empty]
      · exact Nat.zero_le _
  | k + 1, P, P', C, W, W', hW, T, hC, hcar => by
    have ih := glueF_spec F O H hb hb' hbli hb'li (k := k) (P := fun i => P i.castSucc)
      (P' := fun i => P' i.castSucc) (C := fun i => C i.castSucc) (W := fun i => W i.castSucc)
      (W' := fun i => W' i.castSucc) (fun i => hW i.castSucc) (T := fun i => T i.castSucc)
      (fun i => hC i.castSucc) (fun i => hcar i.castSucc)
    have hdec := iSup_fin_succ_eq W
    have hdec' := iSup_fin_succ_eq W'
    have hset : (gluedSet T : Set (SubIso (⨆ i, W i) (⨆ i, W' i))) =
        glueSet (gluedSet (fun i : Fin k => T i.castSucc) :
          Set (SubIso (⨆ i : Fin k, W i.castSucc) (⨆ i : Fin k, W' i.castSucc)))
          (T (Fin.last k)) :=
      (glueSet_gluedSet_eq (hdec ▸ le_sup_left)).symm
    rw [glueF_succ]
    rcases hA : glueF F O H G G' k (fun i => P i.castSucc) (fun i => P' i.castSucc)
      (fun i => C i.castSucc) with _ | A
    · -- the first `k` pieces have no glued map
      have h0 := ih.1.1 hA
      refine ⟨iff_of_true rfl ?_, fun D hD => by cases hD⟩
      rw [hset]
      ext f
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨s, hs, -⟩, -⟩
      rw [h0] at hs
      exact hs
    · obtain ⟨hAv, hAr, -⟩ := ih.2 A hA
      have hClast := hC (Fin.last k)
      rcases hc : C (Fin.last k) with _ | c
      · -- an empty last constraint
        rw [hc] at hClast
        have h0 : T (Fin.last k) = ∅ := hClast
        refine ⟨iff_of_true rfl ?_, fun D hD => by cases hD⟩
        rw [hset]
        ext f
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, ⟨t, ht, -⟩⟩
        rw [h0] at ht
        exact ht
      · rw [hc] at hClast
        obtain ⟨hcv, hcr⟩ := hClast
        have hV₁ : (⨆ i : Fin k, W i.castSucc) =
            span ℝ (realize b '' {x | x ∈ piecePts fun i : Fin k => P i.castSucc}) := by
          rw [span_piecePts]
          exact iSup_congr fun i => hW i.castSucc
        have hcar₁ : ∀ s ∈ (gluedSet (fun i : Fin k => T i.castSucc) :
            Set (SubIso (⨆ i : Fin k, W i.castSucc) (⨆ i : Fin k, W' i.castSucc))),
            s.Carries (realize b '' {x | x ∈ piecePts fun i : Fin k => P i.castSucc})
              (realize b' '' {x | x ∈ piecePts fun i : Fin k => P' i.castSucc}) :=
          fun s hs => carries_of_mem_gluedSet (fun i => (hW i.castSucc).symm ▸ subset_span)
            (fun i => hcar i.castSucc) hs
        have h2 := glue2F_spec F O H hb hb' hbli hb'li hAv hcv hV₁ (hW (Fin.last k)) hAr hcr
          hcar₁ (hcar (Fin.last k))
        show (glue2F F O H G G' _ _ _ _ A c = none ↔ _) ∧
          ∀ D, glue2F F O H G G' _ _ _ _ A c = some D → _
        rw [hset]
        generalize (gluedSet (fun i : Fin k => T i.castSucc) :
          Set (SubIso (⨆ i : Fin k, W i.castSucc) (⨆ i : Fin k, W' i.castSucc))) = S at h2 ⊢
        rw [hdec, hdec']
        exact h2

end GlueIter

end SingleExponentialLIP.Algorithm
