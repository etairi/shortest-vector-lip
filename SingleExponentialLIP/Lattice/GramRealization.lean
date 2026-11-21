import SingleExponentialLIP.Foundations
import SingleExponentialLIP.Lattice.RationalForm
import SingleExponentialLIP.Lattice.Restriction
import SingleExponentialLIP.Geometry.Gluing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Realizing rational Gram matrices as lattices (Eq. (1) and §2)

The headline statement (`SingleExponentialLIP.CompactLatticeIsomorphismTheorem`) is about
positive definite rational Gram matrices `G ∈ ℚⁿˣⁿ`, `G' ∈ ℚ^{n'×n'}` and the matrix isometry set
`Iso(G, G') = {U ∈ GLₙ(ℤ) : Uᵀ G' U = G}` of the paper's Eq. (1)
(`SingleExponentialLIP.isoMatrices`). All of the paper's mathematics is formalized for lattices
in a real inner product space (`SingleExponentialLIP.LocallyFinite`), with the transporter
`Iso(K, K')` of §2 (`SingleExponentialLIP.latticeTransporter`). This module bridges the two.

Work in `E = ℝ^{n + n'}` (`EuclideanSpace ℝ (Fin (n + n'))`). A real factorization `G = Bᵀ B`
(`exists_mul_eq_map`) gives vectors `b i` (the columns of `B`, in the first `n` coordinates,
`srcVec`) with Gram matrix `G`; likewise `b' j` (in the last `n'` coordinates, `tgtVec`) with
Gram matrix `G'`, orthogonal to the `b i`. The source and target lattices are `K = ℤ b`
(`srcLattice`) and `K' = ℤ b'` (`tgtLattice`). They lie in the common rational form
`⟨b, b'⟩_ℚ` (`pairForm`, `isRationalForm_pairForm`), which is what the recursion of the paper
needs (§2: projections and cuts of `K` stay rational), they are lattices
(`locallyFinite_srcLattice`) of rank `n` (`finrank_latticeSpan_srcLattice`), and

`Iso(G, G') ≃ Iso(K, K')`, `U ↦ (b j ↦ Σ_i U i j • b' i)` (`isoEquiv`, `isoEquiv_apply_srcVec`).

The bijection is proved for any two linearly independent families with Gram matrices `G` and
`G'` in any finite-dimensional real inner product space (`isoEquivOfGram`); the specialization
`b' = b` gives `Aut(G) ≅ Aut(K)` as groups (`autMulEquiv`), where the isometries of a subspace
onto itself form a group under composition (`SubIso.instGroup`) and `Aut(K)` is the subgroup
`latticeAut K` carried by `latticeTransporter K K`.

## Main results

* `SingleExponentialLIP.exists_mul_eq_map`: a positive definite rational matrix is a real Gram
  matrix, `G = Bᵀ B`. Positive semidefiniteness transfers from `ℚ` to `ℝ` by density of `ℚⁿ`
  (`posSemidef_map_ratCast`); the factor comes from the continuous functional calculus.
* `SingleExponentialLIP.inner_srcVec`, `inner_tgtVec`, `inner_srcVec_tgtVec`: the realization.
* `SingleExponentialLIP.isRationalForm_pairForm`, `srcLattice_subset_pairForm`,
  `tgtLattice_subset_pairForm`: the common rational form.
* `SingleExponentialLIP.linearIndependent_srcVec`, `locallyFinite_srcLattice`,
  `finrank_latticeSpan_srcLattice` (and the target versions).
* `SingleExponentialLIP.isoEquiv`: **the bridge** `Iso(G, G') ≃ Iso(K, K')`, with
  `isoEquiv_apply_srcVec` and `sum_isoEquiv_symm_apply`; `isoMatrices_eq_empty_iff`.
* `SingleExponentialLIP.autMulEquiv`: `Aut(G) ≃* Aut(K)`.
-/

noncomputable section

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule Matrix

/-! ### Real factorization of a positive definite rational matrix -/

section Factorization

variable {n : ℕ}

/-- A rational positive semidefinite matrix is positive semidefinite over `ℝ`: the real quadratic
form is continuous and nonnegative on the dense set of rational vectors. -/
theorem posSemidef_map_ratCast {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosSemidef) :
    (G.map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (hG.isHermitian.map _ fun q => by simp only [star_trivial]) fun x => ?_
  have hcont : Continuous fun x : Fin n → ℝ => star x ⬝ᵥ (G.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by
    fun_prop
  have hdense : DenseRange (Pi.map fun (_ : Fin n) (q : ℚ) => (q : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hdense.induction_on (p := fun x => 0 ≤ star x ⬝ᵥ (G.map (Rat.cast : ℚ → ℝ) *ᵥ x)) x
    (isClosed_le continuous_const hcont) fun q => ?_
  have hq := hG.dotProduct_mulVec_nonneg q
  have hcast : star (Pi.map (fun (_ : Fin n) (q : ℚ) => (q : ℝ)) q) ⬝ᵥ
      (G.map (Rat.cast : ℚ → ℝ) *ᵥ Pi.map (fun (_ : Fin n) (q : ℚ) => (q : ℝ)) q) =
      ((star q ⬝ᵥ (G *ᵥ q) : ℚ) : ℝ) := by
    simp [dotProduct, mulVec, Rat.cast_sum, Rat.cast_mul]
  rw [hcast]
  exact_mod_cast hq

/-- A rational positive definite matrix is positive definite over `ℝ` (it is positive
semidefinite and invertible). -/
theorem posDef_map_ratCast {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) :
    (G.map (Rat.cast : ℚ → ℝ)).PosDef :=
  (posSemidef_map_ratCast hG.posSemidef).posDef_iff_isUnit.mpr
    (hG.isUnit.map (Rat.castHom ℝ).mapMatrix)

open scoped MatrixOrder in
/-- **Real factorization.** A positive definite rational matrix is a real Gram matrix:
`G = Bᵀ B` for a real matrix `B`. The factor comes from the continuous functional calculus
(`CStarAlgebra.nonneg_iff_eq_star_mul_self`), applied to `G` viewed as a real positive
semidefinite matrix. -/
theorem exists_mul_eq_map {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, Bᵀ * B = G.map (Rat.cast) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (posSemidef_map_ratCast hG.posSemidef).nonneg
  exact ⟨B, by rw [hB, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]⟩

/-- A chosen real factor `B` with `Bᵀ B = G` (arbitrary if `G` is not positive definite). -/
def gramFactor (G : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℝ :=
  Classical.epsilon fun B : Matrix (Fin n) (Fin n) ℝ => Bᵀ * B = G.map (Rat.cast : ℚ → ℝ)

/-- The chosen factor satisfies `Bᵀ B = G`. -/
theorem gramFactor_transpose_mul {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) :
    (gramFactor G)ᵀ * gramFactor G = G.map (Rat.cast : ℚ → ℝ) :=
  Classical.epsilon_spec (exists_mul_eq_map hG)

/-- The columns of the factor have Gram matrix `G`. -/
theorem sum_gramFactor_mul {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) (i j : Fin n) :
    ∑ k, gramFactor G k i * gramFactor G k j = (G i j : ℝ) := by
  have h := congrFun (congrFun (gramFactor_transpose_mul hG) i) j
  simpa [Matrix.mul_apply] using h

end Factorization

/-! ### Integer combinations of finite families -/

section Combinations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The images of the basis vectors under an integer matrix: `matVec b U j = Σ_i U i j • b i`
(column `j` of `U` holds the coordinates). -/
def matVec {m k : ℕ} (b : Fin m → E) (U : Matrix (Fin m) (Fin k) ℤ) (j : Fin k) : E :=
  ∑ i, (U i j : ℝ) • b i

/-- `matVec` turns matrix products into composition: `(b U) V = b (U V)`. -/
theorem matVec_matVec {m k l : ℕ} (b : Fin m → E) (U : Matrix (Fin m) (Fin k) ℤ)
    (V : Matrix (Fin k) (Fin l) ℤ) : matVec (matVec b U) V = matVec b (U * V) := by
  funext j
  simp only [matVec, Finset.smul_sum, smul_smul, Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

/-- The identity matrix fixes every family. -/
theorem matVec_one {m : ℕ} (b : Fin m → E) : matVec b (1 : Matrix (Fin m) (Fin m) ℤ) = b := by
  funext j
  simp [matVec, Matrix.one_apply]

/-- The vectors `Σ_i U i j • b i` lie in the real span of `b`. -/
theorem matVec_mem_span {m k : ℕ} (b : Fin m → E) (U : Matrix (Fin m) (Fin k) ℤ) (j : Fin k) :
    matVec b U j ∈ span ℝ (Set.range b) :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)

/-- Membership in the subgroup generated by a finite family: integer combinations. -/
theorem mem_closure_range_iff_sum {m : ℕ} {b : Fin m → E} {x : E} :
    x ∈ AddSubgroup.closure (Set.range b) ↔ ∃ c : Fin m → ℤ, ∑ i, (c i : ℝ) • b i = x := by
  rw [AddSubgroup.mem_closure_range_iff_of_fintype]
  simp only [Int.cast_smul_eq_zsmul]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

/-- The vectors `Σ_i U i j • b i` lie in the subgroup generated by `b`. -/
theorem matVec_mem_closure {m k : ℕ} (b : Fin m → E) (U : Matrix (Fin m) (Fin k) ℤ)
    (j : Fin k) : matVec b U j ∈ AddSubgroup.closure (Set.range b) :=
  mem_closure_range_iff_sum.2 ⟨fun i => U i j, rfl⟩

/-- Integer coefficients in a linearly independent family are unique. -/
theorem intCoeff_injective {m : ℕ} {b : Fin m → E} (hb : LinearIndependent ℝ b)
    {c d : Fin m → ℤ} (h : ∑ i, (c i : ℝ) • b i = ∑ i, (d i : ℝ) • b i) : c = d := by
  have h0 := Fintype.linearIndependent_iff.1 hb (fun i => (c i : ℝ) - d i)
    (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  funext i
  exact_mod_cast sub_eq_zero.1 (h0 i)

/-- For a linearly independent family, `U ↦ (Σ_i U i j • b i)_j` is injective. -/
theorem matVec_injective {m k : ℕ} {b : Fin m → E} (hb : LinearIndependent ℝ b)
    {U V : Matrix (Fin m) (Fin k) ℤ} (h : matVec b U = matVec b V) : U = V := by
  ext i j
  exact congrFun (intCoeff_injective hb (congrFun h j)) i

open Classical in
/-- The integer coordinates of a vector of the subgroup generated by `b` (zero outside it). -/
def intCoeff {m : ℕ} (b : Fin m → E) (x : E) : Fin m → ℤ :=
  if hx : x ∈ AddSubgroup.closure (Set.range b) then (mem_closure_range_iff_sum.1 hx).choose
  else 0

/-- The integer coordinates of `x ∈ ℤ b` recover `x`. -/
theorem sum_intCoeff {m : ℕ} {b : Fin m → E} {x : E}
    (hx : x ∈ AddSubgroup.closure (Set.range b)) : ∑ i, (intCoeff b x i : ℝ) • b i = x := by
  rw [intCoeff, dite_eq_left hx]
  exact (mem_closure_range_iff_sum.1 hx).choose_spec

/-- For a linearly independent family, the integer coordinates of `Σ_i c i • b i` are `c`. -/
theorem intCoeff_sum {m : ℕ} {b : Fin m → E} (hb : LinearIndependent ℝ b) (c : Fin m → ℤ) :
    intCoeff b (∑ i, (c i : ℝ) • b i) = c :=
  intCoeff_injective hb (sum_intCoeff (mem_closure_range_iff_sum.2 ⟨c, rfl⟩))

/-- The matrix of a map `f` in the families `b`, `b'`: column `j` holds the integer
`b'`-coordinates of `f (b j)`. -/
def matOf {m k : ℕ} (b : Fin k → E) (b' : Fin m → E) (f : E → E) : Matrix (Fin m) (Fin k) ℤ :=
  Matrix.of fun i j => intCoeff b' (f (b j)) i

/-- If `f` maps each `b j` into `ℤ b'`, then column `j` of `matOf b b' f` holds the coordinates
of `f (b j)`. -/
theorem matVec_matOf {m k : ℕ} {b : Fin k → E} {b' : Fin m → E} {f : E → E}
    (hf : ∀ j, f (b j) ∈ AddSubgroup.closure (Set.range b')) :
    matVec b' (matOf b b' f) = fun j => f (b j) := by
  funext j
  simp only [matVec, matOf, Matrix.of_apply]
  exact sum_intCoeff (hf j)

/-- `matOf b b' f` is the unique integer matrix `U` with `f (b j) = Σ_i U i j • b' i`. -/
theorem matOf_eq {m k : ℕ} {b : Fin k → E} {b' : Fin m → E} (hb' : LinearIndependent ℝ b')
    {f : E → E} {U : Matrix (Fin m) (Fin k) ℤ} (hf : ∀ j, f (b j) = matVec b' U j) :
    matOf b b' f = U := by
  apply matVec_injective hb'
  rw [matVec_matOf fun j => (hf j).symm ▸ matVec_mem_closure b' U j]
  exact funext hf

/-- The inner products of `matVec b U` in terms of those of `b`. -/
theorem inner_matVec {m k : ℕ} (b : Fin m → E) (U : Matrix (Fin m) (Fin k) ℤ) (j l : Fin k) :
    ⟪matVec b U j, matVec b U l⟫ = ∑ i, ∑ i', (U i j : ℝ) * (U i' l : ℝ) * ⟪b i, b i'⟫ := by
  simp only [matVec, sum_inner, real_inner_smul_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [real_inner_smul_right]
  ring

/-- The entries of `Uᵀ G' U`, cast to `ℝ`. -/
theorem ratCast_conj_apply {m k : ℕ} (U : Matrix (Fin m) (Fin k) ℤ)
    (G' : Matrix (Fin m) (Fin m) ℚ) (j l : Fin k) :
    ((((ratMat U)ᵀ * G' * ratMat U) j l : ℚ) : ℝ) =
      ∑ i, ∑ i', (U i j : ℝ) * (U i' l : ℝ) * (G' i i' : ℝ) := by
  simp only [ratMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

/-- An invertible integer matrix does not change the real span. -/
theorem span_range_matVec {m k : ℕ} {b : Fin m → E} {U : Matrix (Fin m) (Fin k) ℤ}
    {V : Matrix (Fin k) (Fin m) ℤ} (hUV : U * V = 1) :
    span ℝ (Set.range (matVec b U)) = span ℝ (Set.range b) := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨j, rfl⟩
    exact matVec_mem_span b U j
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    have h := matVec_mem_span (matVec b U) V i
    rwa [matVec_matVec, hUV, matVec_one] at h

/-- An invertible integer matrix does not change the generated subgroup. -/
theorem closure_range_matVec {m k : ℕ} {b : Fin m → E} {U : Matrix (Fin m) (Fin k) ℤ}
    {V : Matrix (Fin k) (Fin m) ℤ} (hUV : U * V = 1) :
    AddSubgroup.closure (Set.range (matVec b U)) = AddSubgroup.closure (Set.range b) := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact matVec_mem_closure b U j
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    have h := matVec_mem_closure (matVec b U) V i
    rwa [matVec_matVec, hUV, matVec_one] at h

/-- The real span of the subgroup generated by a set is the real span of the set. -/
theorem span_closure_eq_span (S : Set E) :
    span ℝ ((AddSubgroup.closure S : AddSubgroup E) : Set E) = span ℝ S := by
  apply le_antisymm
  · rw [span_le]
    exact (AddSubgroup.closure_le (span ℝ S).toAddSubgroup).2 subset_span
  · exact span_mono AddSubgroup.subset_closure

/-- Isometries of subspaces commute with integer combinations. -/
theorem SubIso.apply_matVec {V V' : Submodule ℝ E} (u : SubIso V V') {m k : ℕ} (b : Fin m → E)
    (U : Matrix (Fin m) (Fin k) ℤ) (j : Fin k) :
    u (matVec b U j) = matVec (fun i => u (b i)) U j := by
  have h := map_sum u.toLinearMap (fun i => (U i j : ℝ) • b i) Finset.univ
  simp only [SubIso.coe_toLinearMap, SubIso.map_smul] at h
  exact h

/-- An isometry of subspaces maps the subgroup generated by `S` onto the subgroup generated by
the image of `S`. -/
theorem SubIso.image_closure {V V' : Submodule ℝ E} (u : SubIso V V') (S : Set E) :
    u '' (AddSubgroup.closure S : Set E) = (AddSubgroup.closure (u '' S) : Set E) := by
  calc u '' (AddSubgroup.closure S : Set E)
      = u.toLinearMap.toAddMonoidHom '' (AddSubgroup.closure S : Set E) := rfl
    _ = ((AddSubgroup.closure S).map u.toLinearMap.toAddMonoidHom : Set E) :=
        (AddSubgroup.coe_map _ _).symm
    _ = (AddSubgroup.closure (u.toLinearMap.toAddMonoidHom '' S) : Set E) := by
        rw [AddMonoidHom.map_closure]
    _ = (AddSubgroup.closure (u '' S) : Set E) := rfl

end Combinations

/-! ### Transporters: identity, composition, inverse -/

section Transporter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The real span of `ℤ b` is the real span of `b`. -/
theorem latticeSpan_closure_range {ι : Type*} (b : ι → E) :
    latticeSpan (AddSubgroup.closure (Set.range b)) = span ℝ (Set.range b) :=
  span_closure_eq_span _

/-- An isometry of the span of a finitely generated subgroup is determined by its values on the
generators. -/
theorem SubIso.ext_of_closure_range {m : ℕ} {b : Fin m → E} {V' : Submodule ℝ E}
    {f g : SubIso (latticeSpan (AddSubgroup.closure (Set.range b))) V'}
    (h : ∀ j, f (b j) = g (b j)) : f = g := by
  refine SubIso.ext fun x hx => ?_
  rw [latticeSpan_closure_range] at hx
  exact LinearMap.eqOn_span (f := f.toLinearMap) (g := g.toLinearMap)
    (by rintro _ ⟨j, rfl⟩; exact h j) hx

/-- The identity of the span lies in `Iso(K, K)`. -/
theorem refl_mem_latticeTransporter (K : AddSubgroup E) :
    SubIso.refl (latticeSpan K) ∈ latticeTransporter K K := by
  change (SubIso.refl (latticeSpan K)) '' (K : Set E) = K
  calc (SubIso.refl (latticeSpan K)) '' (K : Set E) = id '' (K : Set E) :=
        Set.image_congr fun x hx => SubIso.refl_apply_of_mem (subset_span hx)
    _ = K := Set.image_id _

omit [FiniteDimensional ℝ E] in
/-- Transporters compose: `Iso(K', K'') ∘ Iso(K, K') ⊆ Iso(K, K'')`. -/
theorem trans_mem_latticeTransporter {K K' K'' : AddSubgroup E}
    {u : SubIso (latticeSpan K) (latticeSpan K')} {v : SubIso (latticeSpan K') (latticeSpan K'')}
    (hu : u ∈ latticeTransporter K K') (hv : v ∈ latticeTransporter K' K'') :
    u.trans v ∈ latticeTransporter K K'' := by
  have hu' : u '' (K : Set E) = K' := hu
  have hv' : v '' (K' : Set E) = K'' := hv
  change (u.trans v) '' (K : Set E) = K''
  calc (u.trans v) '' (K : Set E) = v '' (u '' (K : Set E)) := (Set.image_image v u _).symm
    _ = v '' (K' : Set E) := by rw [hu']
    _ = K'' := hv'

/-- The inverse of an element of `Iso(K, K')` lies in `Iso(K', K)`. -/
theorem symm_mem_latticeTransporter {K K' : AddSubgroup E}
    {u : SubIso (latticeSpan K) (latticeSpan K')} (hu : u ∈ latticeTransporter K K') :
    u.symm ∈ latticeTransporter K' K := by
  have h : u '' (K : Set E) = K' := hu
  change u.symm '' (K' : Set E) = K
  calc u.symm '' (K' : Set E) = u.symm '' (u '' (K : Set E)) := by rw [h]
    _ = (fun x => u.symm (u x)) '' (K : Set E) := Set.image_image _ _ _
    _ = id '' (K : Set E) := Set.image_congr fun x hx => u.symm_apply_apply (subset_span hx)
    _ = K := Set.image_id _

namespace SubIso

variable {V : Submodule ℝ E}

/-- The isometries of a subspace onto itself form a group under composition: `f * g = f ∘ g`,
with identity the orthogonal projection `SubIso.refl V` and inverse `SubIso.symm`. -/
instance instGroup : Group (SubIso V V) where
  mul f g := g.trans f
  mul_assoc _ _ _ := rfl
  one := refl V
  one_mul f := SubIso.ext fun _ hx => refl_apply_of_mem (f.map_mem hx)
  mul_one f := SubIso.ext fun _ hx => congrArg f (refl_apply_of_mem hx)
  inv f := f.symm
  inv_mul_cancel f := SubIso.ext fun _ hx =>
    (f.symm_apply_apply hx).trans (refl_apply_of_mem hx).symm

/-- Multiplication is composition. -/
theorem mul_apply (f g : SubIso V V) (x : E) : (f * g) x = f (g x) := rfl

/-- `f * g = g.trans f`. -/
theorem mul_def (f g : SubIso V V) : f * g = g.trans f := rfl

/-- The identity is the orthogonal projection onto `V`. -/
theorem one_def : (1 : SubIso V V) = refl V := rfl

/-- The inverse is `SubIso.symm`. -/
theorem inv_def (f : SubIso V V) : f⁻¹ = f.symm := rfl

end SubIso

/-- `Aut(K) = Iso(K, K)` (§2): the isometries of the span of `K` carrying `K` onto itself, as a
subgroup of the group of isometries of the span. -/
def latticeAut (K : AddSubgroup E) : Subgroup (SubIso (latticeSpan K) (latticeSpan K)) where
  carrier := latticeTransporter K K
  mul_mem' hu hv := trans_mem_latticeTransporter hv hu
  one_mem' := refl_mem_latticeTransporter K
  inv_mem' hu := symm_mem_latticeTransporter hu

/-- Membership in `Aut(K)` is membership in `Iso(K, K)`. -/
theorem mem_latticeAut {K : AddSubgroup E} {u : SubIso (latticeSpan K) (latticeSpan K)} :
    u ∈ latticeAut K ↔ u ∈ latticeTransporter K K := Iff.rfl

/-- The carrier of `Aut(K)` is `Iso(K, K)`. -/
theorem coe_latticeAut (K : AddSubgroup E) :
    (latticeAut K : Set (SubIso (latticeSpan K) (latticeSpan K))) = latticeTransporter K K :=
  rfl

end Transporter

/-! ### `Aut(G)` as the isometry set `Iso(G, G)` -/

section AutMatrices

variable {n : ℕ}

/-- `Aut(G) = Iso(G, G)` (Eq. (1)): an element of `GLₙ(ℤ)` and its underlying matrix. -/
def autEquivIsoMatrices (G : Matrix (Fin n) (Fin n) ℚ) : aut G ≃ isoMatrices G G where
  toFun g := ⟨g.1.1, ⟨(g.1⁻¹ : GL (Fin n) ℤ).1, g.1.inv_mul, g.1.mul_inv⟩, g.2⟩
  invFun U := ⟨⟨U.1, U.2.1.choose, U.2.1.choose_spec.2, U.2.1.choose_spec.1⟩, U.2.2⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- The matrix attached to `g ∈ Aut(G)` is `g` itself. -/
theorem coe_autEquivIsoMatrices_apply (G : Matrix (Fin n) (Fin n) ℚ) (g : aut G) :
    (autEquivIsoMatrices G g).1 = g.1.1 := rfl

end AutMatrices

/-! ### The bridge for families with given Gram matrices -/

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {b : Fin n → E} {b' : Fin n' → E}

omit [FiniteDimensional ℝ E] in
/-- For `U ∈ Iso(G, G')`, the vectors `Σ_i U i j • b' i` have the Gram matrix `G` of `b`. -/
theorem inner_matVec_eq (hG : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hG' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) {U : Matrix (Fin n') (Fin n) ℤ}
    (hU : U ∈ isoMatrices G G') (j l : Fin n) :
    ⟪matVec b' U j, matVec b' U l⟫ = ⟪b j, b l⟫ := by
  rw [inner_matVec, hG, ← hU.2, ratCast_conj_apply]
  simp only [hG']

/-- The isometry of the real spans induced by `U ∈ Iso(G, G')`: `b j ↦ Σ_i U i j • b' i`. -/
def subIsoOfMem (hG : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hG' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) {U : Matrix (Fin n') (Fin n) ℤ}
    (hU : U ∈ isoMatrices G G') :
    SubIso (latticeSpan (AddSubgroup.closure (Set.range b)))
      (latticeSpan (AddSubgroup.closure (Set.range b'))) :=
  (exists_subIso_of_inner_eq b (matVec b' U) (inner_matVec_eq hG hG' hU)).choose.congr
    (latticeSpan_closure_range _).symm
    (by
      obtain ⟨V, -, hUV⟩ := hU.1
      rw [latticeSpan_closure_range]
      exact span_range_matVec hUV)

/-- The isometry attached to `U` maps `b j` to `Σ_i U i j • b' i`. -/
theorem subIsoOfMem_apply (hG : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hG' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) {U : Matrix (Fin n') (Fin n) ℤ}
    (hU : U ∈ isoMatrices G G') (j : Fin n) :
    subIsoOfMem hG hG' hU (b j) = matVec b' U j :=
  (exists_subIso_of_inner_eq b (matVec b' U) (inner_matVec_eq hG hG' hU)).choose_spec j

/-- The isometry attached to `U ∈ Iso(G, G')` carries `ℤ b` onto `ℤ b'`, because `U` is
invertible over `ℤ`. -/
theorem subIsoOfMem_mem (hG : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hG' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) {U : Matrix (Fin n') (Fin n) ℤ}
    (hU : U ∈ isoMatrices G G') :
    subIsoOfMem hG hG' hU ∈
      latticeTransporter (AddSubgroup.closure (Set.range b))
        (AddSubgroup.closure (Set.range b')) := by
  obtain ⟨V, -, hUV⟩ := hU.1
  have hcomp : (subIsoOfMem hG hG' hU) ∘ b = matVec b' U := funext (subIsoOfMem_apply hG hG' hU)
  change (subIsoOfMem hG hG' hU) '' _ = _
  rw [SubIso.image_closure, ← Set.range_comp, hcomp, closure_range_matVec hUV]

/-- The matrix of an isometry carrying `ℤ b` onto `ℤ b'` lies in `Iso(G, G')`. -/
theorem matOf_mem_isoMatrices (hb : LinearIndependent ℝ b) (hb' : LinearIndependent ℝ b')
    (hG : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hG' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    {u : SubIso (latticeSpan (AddSubgroup.closure (Set.range b)))
      (latticeSpan (AddSubgroup.closure (Set.range b')))}
    (hu : u ∈ latticeTransporter (AddSubgroup.closure (Set.range b))
      (AddSubgroup.closure (Set.range b'))) :
    matOf b b' u ∈ isoMatrices G G' := by
  have hbK : ∀ j, b j ∈ AddSubgroup.closure (Set.range b) :=
    fun j => AddSubgroup.subset_closure ⟨j, rfl⟩
  have hb'K' : ∀ i, b' i ∈ AddSubgroup.closure (Set.range b') :=
    fun i => AddSubgroup.subset_closure ⟨i, rfl⟩
  have hu' := symm_mem_latticeTransporter hu
  have hUb : matVec b' (matOf b b' u) = fun j => u (b j) :=
    matVec_matOf fun j => hu.mem (hbK j)
  have hVb : matVec b (matOf b' b u.symm) = fun i => u.symm (b' i) :=
    matVec_matOf fun i => hu'.mem (hb'K' i)
  refine ⟨⟨matOf b' b u.symm, ?_, ?_⟩, ?_⟩
  · -- `V U = 1`: `u⁻¹ (u (b j)) = b j`
    apply matVec_injective hb
    rw [← matVec_matVec, hVb, matVec_one]
    funext j
    rw [← SubIso.apply_matVec u.symm b' (matOf b b' u) j, congrFun hUb j,
      u.symm_apply_apply (subset_span (hbK j))]
  · -- `U V = 1`: `u (u⁻¹ (b' i)) = b' i`
    apply matVec_injective hb'
    rw [← matVec_matVec, hUb, matVec_one]
    funext i
    rw [← SubIso.apply_matVec u b (matOf b' b u.symm) i, congrFun hVb i,
      u.apply_symm_apply (subset_span (hb'K' i))]
  · -- `Uᵀ G' U = G`: `u` preserves inner products
    ext j l
    apply Rat.cast_injective (α := ℝ)
    have h1 := inner_matVec b' (matOf b b' u) j l
    simp only [hG'] at h1
    rw [ratCast_conj_apply, ← h1, congrFun hUb j, congrFun hUb l,
      u.inner_map (subset_span (hbK j)) (subset_span (hbK l)), hG]

/-- **The bridge, for families.** Let `b`, `b'` be linearly independent families with Gram
matrices `G`, `G'`. Then the integral isometries `U ∈ Iso(G, G')` correspond bijectively to the
isometries of the real spans carrying `ℤ b` onto `ℤ b'`, by `b j ↦ Σ_i U i j • b' i`. -/
def isoEquivOfGram (hb : LinearIndependent ℝ b) (hb' : LinearIndependent ℝ b')
    (hG : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hG' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) :
    isoMatrices G G' ≃
      latticeTransporter (AddSubgroup.closure (Set.range b)) (AddSubgroup.closure (Set.range b'))
      where
  toFun U := ⟨subIsoOfMem hG hG' U.2, subIsoOfMem_mem hG hG' U.2⟩
  invFun u := ⟨matOf b b' u.1, matOf_mem_isoMatrices hb hb' hG hG' u.2⟩
  left_inv U := Subtype.ext (matOf_eq hb' (subIsoOfMem_apply hG hG' U.2))
  right_inv u := Subtype.ext (SubIso.ext_of_closure_range fun j => by
    rw [subIsoOfMem_apply]
    exact congrFun (matVec_matOf fun j => u.2.mem (AddSubgroup.subset_closure ⟨j, rfl⟩)) j)

/-- The isometry attached to `U` maps `b j` to `Σ_i U i j • b' i`. -/
theorem isoEquivOfGram_apply (hb : LinearIndependent ℝ b) (hb' : LinearIndependent ℝ b')
    (hG : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hG' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (U : isoMatrices G G') (j : Fin n) :
    (isoEquivOfGram hb hb' hG hG' U).1 (b j) = matVec b' U.1 j :=
  subIsoOfMem_apply hG hG' U.2 j

/-- The matrix attached to an isometry `u` holds the `b'`-coordinates of the `u (b j)`. -/
theorem matVec_isoEquivOfGram_symm_apply (hb : LinearIndependent ℝ b)
    (hb' : LinearIndependent ℝ b') (hG : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hG' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (u : latticeTransporter (AddSubgroup.closure (Set.range b))
      (AddSubgroup.closure (Set.range b'))) :
    matVec b' ((isoEquivOfGram hb hb' hG hG').symm u).1 = fun j => u.1 (b j) :=
  matVec_matOf fun j => u.2.mem (AddSubgroup.subset_closure ⟨j, rfl⟩)

end Bridge

/-! ### The realization in `ℝ^{n + n'}` -/

section Realization

variable {n n' : ℕ}

/-- The source vectors `b i`: the columns of the real factor of `G`, placed in the first `n`
coordinates of `ℝ^{n + n'}`. -/
def srcVec (G : Matrix (Fin n) (Fin n) ℚ) (n' : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin (n + n')) :=
  WithLp.toLp 2 (Fin.append (fun k => gramFactor G k i) 0)

/-- The target vectors `b' j`: the columns of the real factor of `G'`, placed in the last `n'`
coordinates of `ℝ^{n + n'}`. -/
def tgtVec (n : ℕ) (G' : Matrix (Fin n') (Fin n') ℚ) (j : Fin n') :
    EuclideanSpace ℝ (Fin (n + n')) :=
  WithLp.toLp 2 (Fin.append 0 (fun k => gramFactor G' k j))

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The source vectors have Gram matrix `G`. -/
theorem inner_srcVec (hG : G.PosDef) (i j : Fin n) :
    ⟪srcVec G n' i, srcVec G n' j⟫ = (G i j : ℝ) := by
  simp only [srcVec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Pi.star_apply, star_trivial, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [← sum_gramFactor_mul hG i j]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The target vectors have Gram matrix `G'`. -/
theorem inner_tgtVec (hG' : G'.PosDef) (i j : Fin n') :
    ⟪tgtVec n G' i, tgtVec n G' j⟫ = (G' i j : ℝ) := by
  simp only [tgtVec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Pi.star_apply, star_trivial, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add]
  rw [← sum_gramFactor_mul hG' i j]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The source and target vectors are orthogonal. -/
theorem inner_srcVec_tgtVec (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (i : Fin n) (j : Fin n') : ⟪srcVec G n' i, tgtVec n G' j⟫ = 0 := by
  simp only [srcVec, tgtVec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Pi.star_apply, star_trivial, Pi.zero_apply, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero]

/-- The Gram matrix of the source vectors is `G`. -/
theorem gram_srcVec (hG : G.PosDef) : gram ℝ (srcVec G n') = G.map (Rat.cast : ℚ → ℝ) := by
  ext i j
  rw [gram_apply, inner_srcVec hG, map_apply]

/-- The Gram matrix of the target vectors is `G'`. -/
theorem gram_tgtVec (hG' : G'.PosDef) : gram ℝ (tgtVec n G') = G'.map (Rat.cast : ℚ → ℝ) := by
  ext i j
  rw [gram_apply, inner_tgtVec hG', map_apply]

/-- The source vectors are linearly independent (their Gram matrix is positive definite). -/
theorem linearIndependent_srcVec (hG : G.PosDef) : LinearIndependent ℝ (srcVec G n') :=
  linearIndependent_of_posDef_gram (by rw [gram_srcVec hG]; exact posDef_map_ratCast hG)

/-- The target vectors are linearly independent. -/
theorem linearIndependent_tgtVec (hG' : G'.PosDef) : LinearIndependent ℝ (tgtVec n G') :=
  linearIndependent_of_posDef_gram (by rw [gram_tgtVec hG']; exact posDef_map_ratCast hG')

/-- The source lattice `K = ℤ b`. -/
def srcLattice (G : Matrix (Fin n) (Fin n) ℚ) (n' : ℕ) :
    AddSubgroup (EuclideanSpace ℝ (Fin (n + n'))) :=
  AddSubgroup.closure (Set.range (srcVec G n'))

/-- The target lattice `K' = ℤ b'`. -/
def tgtLattice (n : ℕ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    AddSubgroup (EuclideanSpace ℝ (Fin (n + n'))) :=
  AddSubgroup.closure (Set.range (tgtVec n G'))

/-- The common rational form `⟨b, b'⟩_ℚ`. -/
def pairForm (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    Submodule ℚ (EuclideanSpace ℝ (Fin (n + n'))) :=
  span ℚ (Set.range (srcVec G n') ∪ Set.range (tgtVec n G'))

/-- The source vectors lie in the source lattice. -/
theorem srcVec_mem_srcLattice (i : Fin n) : srcVec G n' i ∈ srcLattice G n' :=
  AddSubgroup.subset_closure ⟨i, rfl⟩

/-- The target vectors lie in the target lattice. -/
theorem tgtVec_mem_tgtLattice (j : Fin n') : tgtVec n G' j ∈ tgtLattice n G' :=
  AddSubgroup.subset_closure ⟨j, rfl⟩

/-- The source vectors lie in the common rational form. -/
theorem srcVec_mem_pairForm (i : Fin n) : srcVec G n' i ∈ pairForm G G' :=
  subset_span (Or.inl ⟨i, rfl⟩)

/-- The target vectors lie in the common rational form. -/
theorem tgtVec_mem_pairForm (j : Fin n') : tgtVec n G' j ∈ pairForm G G' :=
  subset_span (Or.inr ⟨j, rfl⟩)

/-- `⟨b, b'⟩_ℚ` is a rational form: all inner products of `b i`, `b' j` are rational. -/
theorem isRationalForm_pairForm (hG : G.PosDef) (hG' : G'.PosDef) :
    IsRationalForm (pairForm G G') := by
  rw [pairForm, isRationalForm_span_iff]
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
  · exact ⟨G i j, inner_srcVec hG i j⟩
  · exact ⟨0, by rw [inner_srcVec_tgtVec, Rat.cast_zero]⟩
  · exact ⟨0, by rw [real_inner_comm, inner_srcVec_tgtVec, Rat.cast_zero]⟩
  · exact ⟨G' i j, inner_tgtVec hG' i j⟩

/-- The rational span of the source vectors is a rational form. -/
theorem isRationalForm_span_srcVec (hG : G.PosDef) :
    IsRationalForm (span ℚ (Set.range (srcVec G n'))) := by
  rw [isRationalForm_span_iff]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact ⟨G i j, inner_srcVec hG i j⟩

/-- The rational span of the target vectors is a rational form. -/
theorem isRationalForm_span_tgtVec (hG' : G'.PosDef) :
    IsRationalForm (span ℚ (Set.range (tgtVec n G'))) := by
  rw [isRationalForm_span_iff]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact ⟨G' i j, inner_tgtVec hG' i j⟩

/-- The source lattice lies in the common rational form. -/
theorem srcLattice_subset_pairForm :
    (srcLattice G n' : Set (EuclideanSpace ℝ (Fin (n + n')))) ⊆ pairForm G G' :=
  (AddSubgroup.closure_le (pairForm G G').toAddSubgroup).2 fun _ hx => subset_span (Or.inl hx)

/-- The target lattice lies in the common rational form. -/
theorem tgtLattice_subset_pairForm :
    (tgtLattice n G' : Set (EuclideanSpace ℝ (Fin (n + n')))) ⊆ pairForm G G' :=
  (AddSubgroup.closure_le (pairForm G G').toAddSubgroup).2 fun _ hx => subset_span (Or.inr hx)

/-- The source lattice is a lattice (locally finite). -/
theorem locallyFinite_srcLattice (hG : G.PosDef) : LocallyFinite (srcLattice G n') :=
  (isRationalForm_span_srcVec hG).locallyFinite_closure (Set.finite_range _) subset_span

/-- The target lattice is a lattice (locally finite). -/
theorem locallyFinite_tgtLattice (hG' : G'.PosDef) : LocallyFinite (tgtLattice n G') :=
  (isRationalForm_span_tgtVec hG').locallyFinite_closure (Set.finite_range _) subset_span

/-- The real span of the source lattice is the span of the source vectors. -/
theorem latticeSpan_srcLattice :
    latticeSpan (srcLattice G n') = span ℝ (Set.range (srcVec G n')) :=
  latticeSpan_closure_range _

/-- The real span of the target lattice is the span of the target vectors. -/
theorem latticeSpan_tgtLattice :
    latticeSpan (tgtLattice n G') = span ℝ (Set.range (tgtVec n G')) :=
  latticeSpan_closure_range _

/-- The source lattice has rank `n`. -/
theorem finrank_latticeSpan_srcLattice (hG : G.PosDef) :
    Module.finrank ℝ (latticeSpan (srcLattice G n')) = n := by
  rw [latticeSpan_srcLattice, finrank_span_eq_card (linearIndependent_srcVec hG),
    Fintype.card_fin]

/-- The target lattice has rank `n'`. -/
theorem finrank_latticeSpan_tgtLattice (hG' : G'.PosDef) :
    Module.finrank ℝ (latticeSpan (tgtLattice n G')) = n' := by
  rw [latticeSpan_tgtLattice, finrank_span_eq_card (linearIndependent_tgtVec hG'),
    Fintype.card_fin]

/-- **The bridge.** Integral isometries of the Gram matrices correspond bijectively to
isometries of the real spans carrying `K = ℤ b` onto `K' = ℤ b'`: `U` maps
`b j ↦ Σ_i U i j • b' i`. -/
def isoEquiv (hG : G.PosDef) (hG' : G'.PosDef) :
    isoMatrices G G' ≃ latticeTransporter (srcLattice G n') (tgtLattice n G') :=
  isoEquivOfGram (linearIndependent_srcVec hG) (linearIndependent_tgtVec hG') (inner_srcVec hG)
    (inner_tgtVec hG')

/-- The isometry attached to `U` maps `b j` to `Σ_i U i j • b' i`. -/
theorem isoEquiv_apply_srcVec (hG : G.PosDef) (hG' : G'.PosDef) (U : isoMatrices G G')
    (j : Fin n) :
    (isoEquiv hG hG' U).1 (srcVec G n' j) = ∑ i, (U.1 i j : ℝ) • tgtVec n G' i :=
  isoEquivOfGram_apply _ _ _ _ U j

/-- The matrix attached to an isometry `u` holds the `b'`-coordinates of the `u (b j)`. -/
theorem sum_isoEquiv_symm_apply (hG : G.PosDef) (hG' : G'.PosDef)
    (u : latticeTransporter (srcLattice G n') (tgtLattice n G')) (j : Fin n) :
    ∑ i, (((isoEquiv hG hG').symm u).1 i j : ℝ) • tgtVec n G' i = u.1 (srcVec G n' j) :=
  congrFun (matVec_isoEquivOfGram_symm_apply (linearIndependent_srcVec hG)
    (linearIndependent_tgtVec hG') (inner_srcVec hG) (inner_tgtVec hG') u) j

/-- `Iso(G, G')` is empty exactly when `Iso(K, K')` is. -/
theorem isoMatrices_eq_empty_iff (hG : G.PosDef) (hG' : G'.PosDef) :
    isoMatrices G G' = ∅ ↔ latticeTransporter (srcLattice G n') (tgtLattice n G') = ∅ := by
  rw [← Set.isEmpty_coe_sort, ← Set.isEmpty_coe_sort]
  exact (isoEquiv hG hG').isEmpty_congr

/-- `Aut(G) ≃ Aut(K)` for the source lattice `K = ℤ b`: `g` maps `b j ↦ Σ_i g i j • b i`. -/
def autEquiv (hG : G.PosDef) : aut G ≃ latticeTransporter (srcLattice G n') (srcLattice G n') :=
  (autEquivIsoMatrices G).trans
    (isoEquivOfGram (linearIndependent_srcVec hG) (linearIndependent_srcVec hG) (inner_srcVec hG)
      (inner_srcVec hG))

/-- `autEquiv_apply_srcVec` in terms of `matVec`. -/
theorem autEquiv_apply_matVec (hG : G.PosDef) (g : aut G) (j : Fin n) :
    (autEquiv (n' := n') hG g).1 (srcVec G n' j) = matVec (srcVec G n') g.1.1 j :=
  isoEquivOfGram_apply (linearIndependent_srcVec hG) (linearIndependent_srcVec hG)
    (inner_srcVec hG) (inner_srcVec hG) (autEquivIsoMatrices G g) j

/-- The isometry attached to `g ∈ Aut(G)` maps `b j` to `Σ_i g i j • b i`. -/
theorem autEquiv_apply_srcVec (hG : G.PosDef) (g : aut G) (j : Fin n) :
    (autEquiv (n' := n') hG g).1 (srcVec G n' j) = ∑ i, (g.1.1 i j : ℝ) • srcVec G n' i :=
  autEquiv_apply_matVec hG g j

/-- **Automorphism groups.** `Aut(G) ≃* Aut(K)`: products of matrices correspond to compositions
of isometries. -/
def autMulEquiv (hG : G.PosDef) : aut G ≃* latticeAut (srcLattice G n') where
  toFun g := ⟨(autEquiv (n' := n') hG g).1, (autEquiv (n' := n') hG g).2⟩
  invFun u := (autEquiv hG).symm ⟨u.1, u.2⟩
  left_inv g := (autEquiv hG).symm_apply_apply g
  right_inv u := Subtype.ext (congrArg Subtype.val ((autEquiv hG).apply_symm_apply ⟨u.1, u.2⟩))
  map_mul' g h := by
    apply Subtype.ext
    apply SubIso.ext_of_closure_range
    intro j
    change (autEquiv (n' := n') hG (g * h)).1 (srcVec G n' j) =
      (autEquiv (n' := n') hG g).1 ((autEquiv (n' := n') hG h).1 (srcVec G n' j))
    have hg : (fun i => (autEquiv (n' := n') hG g).1 (srcVec G n' i)) =
        matVec (srcVec G n') g.1.1 := funext (autEquiv_apply_matVec hG g)
    rw [autEquiv_apply_matVec, autEquiv_apply_matVec, SubIso.apply_matVec, hg, matVec_matVec]
    rfl

/-- The isometry attached to `g ∈ Aut(G)` maps `b j` to `Σ_i g i j • b i`. -/
theorem autMulEquiv_apply_srcVec (hG : G.PosDef) (g : aut G) (j : Fin n) :
    (autMulEquiv (n' := n') hG g).1 (srcVec G n' j) = ∑ i, (g.1.1 i j : ℝ) • srcVec G n' i :=
  autEquiv_apply_srcVec hG g j

/-- **Compatibility with the coset action.** The isometry of `U g` is the isometry of `g`
followed by that of `U`: the bridge intertwines the right action of `Aut(G)` on `Iso(G, G')`
(`mul_mem_isoMatrices`) with precomposition by `Aut(K)`. -/
theorem isoEquiv_mul (hG : G.PosDef) (hG' : G'.PosDef) (U : isoMatrices G G') (g : aut G) :
    (isoEquiv hG hG' ⟨U.1 * g.1.1, mul_mem_isoMatrices U.2 g.2⟩).1 =
      (autEquiv hG g).1.trans (isoEquiv hG hG' U).1 := by
  apply SubIso.ext_of_closure_range
  intro j
  change (isoEquiv hG hG' ⟨U.1 * g.1.1, mul_mem_isoMatrices U.2 g.2⟩).1 (srcVec G n' j) =
    (isoEquiv hG hG' U).1 ((autEquiv (n' := n') hG g).1 (srcVec G n' j))
  have hU : (fun i => (isoEquiv hG hG' U).1 (srcVec G n' i)) = matVec (tgtVec n G') U.1 :=
    funext (isoEquivOfGram_apply _ _ _ _ U)
  rw [autEquiv_apply_matVec, SubIso.apply_matVec, hU, matVec_matVec]
  exact isoEquivOfGram_apply _ _ _ _ _ j

end Realization

end SingleExponentialLIP
