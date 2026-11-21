import SingleExponentialLIP.Lattice.GramRealization
import SingleExponentialLIP.Lattice.RationalForm
import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination

/-!
# Level F: rational coordinates, their realization, and orthogonal projections

The executable algorithm (Level F) works with rational coordinate vectors `x : Fin n → ℚ` and the
bilinear form `xᵀ G y` of a rational Gram matrix. The mathematics (Layers 1–2) works in a real
inner product space. This module connects them:

* `realize b x = Σᵢ xᵢ • bᵢ` for a real family `b` with Gram matrix `G` (for the input lattices,
  `srcVec`/`tgtVec` of `Lattice/GramRealization.lean`), with `⟪realize b x, realize b y⟫ = xᵀ G y`
  (`inner_realize`), linearity, injectivity, and integrality (`realize_mem_closure_iff`);
* the executable orthogonal projection `projF G V x` onto the span of a list `V` of coordinate
  vectors, computed from the normal equations with cslib-frontier's verified Bareiss solver
  `ratSolve`, and its correctness `realize_projF`: it realizes the real orthogonal projection
  onto `span ℝ (realize b '' V)`. A rational solution exists because the realized vectors lie in
  a rational form (`IsRationalForm.starProjection_mem`), so the solver never fails.
-/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace Matrix
open Submodule Cslib.LinearAlgebra

/-- Rational coordinate vectors. -/
abbrev Vec (n : ℕ) := Fin n → ℚ

/-- The bilinear form `xᵀ G y`. -/
def form {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (x y : Vec n) : ℚ := x ⬝ᵥ (G *ᵥ y)

section Realize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The realization `Σᵢ xᵢ • bᵢ` of the coordinates `x` in a real family `b`. -/
noncomputable def realize (b : Fin n → E) (x : Vec n) : E := ∑ i, (x i : ℝ) • b i

theorem realize_add (b : Fin n → E) (x y : Vec n) :
    realize b (x + y) = realize b x + realize b y := by
  simp only [realize, Pi.add_apply, Rat.cast_add, add_smul, Finset.sum_add_distrib]

theorem realize_sub (b : Fin n → E) (x y : Vec n) :
    realize b (x - y) = realize b x - realize b y := by
  simp only [realize, Pi.sub_apply, Rat.cast_sub, sub_smul, Finset.sum_sub_distrib]

theorem realize_smul (b : Fin n → E) (q : ℚ) (x : Vec n) :
    realize b (q • x) = (q : ℝ) • realize b x := by
  simp only [realize, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_smul, Finset.smul_sum]

theorem realize_zero (b : Fin n → E) : realize b 0 = 0 := by simp [realize]

theorem realize_sum (b : Fin n → E) {ι : Type*} (s : Finset ι) (f : ι → Vec n) :
    realize b (∑ i ∈ s, f i) = ∑ i ∈ s, realize b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realize_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, realize_add, ih]

/-- The realization turns the Gram form into the inner product. -/
theorem inner_realize {b : Fin n → E} {G : Matrix (Fin n) (Fin n) ℚ}
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (x y : Vec n) :
    ⟪realize b x, realize b y⟫ = (form G x y : ℝ) := by
  simp only [realize, form, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    hb, dotProduct, Matrix.mulVec, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The realization is injective on coordinates when `b` is linearly independent. -/
theorem realize_injective {b : Fin n → E} (hb : LinearIndependent ℝ b) :
    Function.Injective (realize b) := by
  intro x y hxy
  have h0 : ∑ i, ((x i : ℝ) - (y i : ℝ)) • b i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 hxy
  have := Fintype.linearIndependent_iff.1 hb _ h0
  funext i
  exact_mod_cast sub_eq_zero.1 (this i)

/-- Integer coordinates are exactly the lattice `ℤ b`. -/
theorem realize_mem_closure_iff {b : Fin n → E} (hb : LinearIndependent ℝ b) (x : Vec n) :
    realize b x ∈ AddSubgroup.closure (Set.range b) ↔ ∀ i, ∃ z : ℤ, x i = z := by
  rw [mem_closure_range_iff_sum]
  constructor
  · rintro ⟨c, hc⟩
    have h0 : ∑ i, (((c i : ℚ) : ℝ) - (x i : ℝ)) • b i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, Rat.cast_intCast]
      rw [hc]
      exact sub_eq_zero.2 rfl
    have := Fintype.linearIndependent_iff.1 hb _ h0
    intro i
    exact ⟨c i, by exact_mod_cast (sub_eq_zero.1 (this i)).symm⟩
  · intro h
    choose c hc using h
    refine ⟨c, ?_⟩
    simp only [realize, hc, Rat.cast_intCast]

end Realize

/-! ### Orthogonal projections onto rational spans -/

section Projection

variable {n : ℕ}

/-- The Gram table `(vⱼᵀ G vᵢ)ⱼᵢ` of a list of coordinate vectors (reducible, so that its
dimensions are seen to be `V.length` when matching). -/
abbrev gramTable (G : Matrix (Fin n) (Fin n) ℚ) (V : List (Vec n)) : RatTable :=
  ⟨V.length, V.length, V.map fun v => V.map fun u => form G v u⟩

/-- The right-hand side `(vⱼᵀ G x)ⱼ` of the normal equations. -/
def rhsList (G : Matrix (Fin n) (Fin n) ℚ) (V : List (Vec n)) (x : Vec n) : List ℚ :=
  V.map fun v => form G v x

/-- The coefficients of the projection of `x` onto the span of `V`: a solution of the normal
equations, found by cslib-frontier's Bareiss solver. -/
def projCoeffs (G : Matrix (Fin n) (Fin n) ℚ) (V : List (Vec n)) (x : Vec n) : List ℚ :=
  ((ratSolve ⟨gramTable G V, rhsList G V x⟩).solution).getD []

/-- The orthogonal projection of `x` onto the span of `V`, in coordinates. -/
def projF (G : Matrix (Fin n) (Fin n) ℚ) (V : List (Vec n)) (x : Vec n) : Vec n :=
  ∑ i : Fin V.length, (projCoeffs G V x).getD i 0 • V.get i

/-- The projection of `x` away from the span of `V`. -/
def projAwayF (G : Matrix (Fin n) (Fin n) ℚ) (V : List (Vec n)) (x : Vec n) : Vec n :=
  x - projF G V x

end Projection


section Correctness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Realized vectors lie in a rational form containing the family. -/
theorem realize_mem_rat {Q : Submodule ℚ E} {b : Fin n → E} (hbQ : ∀ i, b i ∈ Q) (x : Vec n) :
    realize b x ∈ Q := by
  unfold realize
  refine Q.sum_mem fun i _ => ?_
  rw [Rat.cast_smul_eq_qsmul ℝ]
  exact Q.smul_mem _ (hbQ i)

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
theorem gramTable_entry (G : Matrix (Fin n) (Fin n) ℚ) (V : List (Vec n)) {j i : ℕ}
    (hj : j < V.length) (hi : i < V.length) :
    (gramTable G V).entry j i = form G V[j] V[i] := by
  simp [RatTable.entry, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi]

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
theorem gramTable_toMatrix_apply (G : Matrix (Fin n) (Fin n) ℚ) (V : List (Vec n))
    (j i : Fin V.length) :
    (gramTable G V).toMatrix j i = form G (V.get j) (V.get i) :=
  gramTable_entry G V j.2 i.2

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
theorem rhsList_getD (G : Matrix (Fin n) (Fin n) ℚ) (V : List (Vec n)) (x : Vec n)
    (j : Fin V.length) : (rhsList G V x).getD j 0 = form G (V.get j) x := by
  simp only [rhsList]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  rfl

/-- **Projection correctness.** The executable projection realizes the real orthogonal
projection onto the span of the realized vectors. -/
theorem realize_projF {Q : Submodule ℚ E} (hQ : IsRationalForm Q) {b : Fin n → E}
    {G : Matrix (Fin n) (Fin n) ℚ} (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (V : List (Vec n)) (x : Vec n) :
    realize b (projF G V x) =
      (span ℝ (Set.range fun i : Fin V.length => realize b (V.get i))).starProjection
        (realize b x) := by
  set f : Fin V.length → E := fun i => realize b (V.get i) with hf
  set S := span ℝ (Set.range f) with hS
  have hfS : ∀ j, f j ∈ S := fun j => subset_span ⟨j, rfl⟩
  have hres : ∀ j, ⟪f j, realize b x - S.starProjection (realize b x)⟫ = 0 := fun j =>
    inner_right_of_mem_orthogonal (hfS j) (sub_starProjection_mem_orthogonal _)
  -- the normal equations, for any coefficients representing a vector `y` with the right
  -- inner products against the generators
  have hsys : ∀ c : Fin V.length → ℚ,
      (∀ j, ⟪f j, ∑ i, (c i : ℝ) • f i⟫ = ⟪f j, realize b x⟫) →
        (gramTable G V).toMatrix *ᵥ c = fun j => (rhsList G V x).getD j.val 0 := by
    intro c hc
    funext j
    have h := hc j
    simp only [inner_sum, real_inner_smul_right, hf, inner_realize hb] at h
    simp only [Matrix.mulVec, dotProduct, gramTable_toMatrix_apply]
    rw [rhsList_getD]
    have h' : ((∑ i, form G (V.get j) (V.get i) * c i : ℚ) : ℝ) = (form G (V.get j) x : ℝ) := by
      push_cast
      rw [← h]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact_mod_cast h'
  -- a rational representation of the real projection exists (rational form)
  set A : Submodule ℚ E := span ℚ (Set.range f) with hA
  have hAQ : A ≤ Q := span_le.2 (by rintro _ ⟨i, rfl⟩; exact realize_mem_rat hbQ _)
  have hSA : S = span ℝ (A : Set E) := (span_span_of_tower ℚ ℝ (Set.range f)).symm
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℚ).1
    (hQ.starProjection_mem_of_eq hAQ hSA (realize_mem_rat hbQ x))
  have hc' : ∑ i, (c i : ℝ) • f i = S.starProjection (realize b x) := by
    rw [← hc]
    exact Finset.sum_congr rfl fun i _ => Rat.cast_smul_eq_qsmul ℝ (c i) (f i)
  have hsol : ∃ y : Fin V.length → ℚ,
      (gramTable G V).toMatrix *ᵥ y = fun j => (rhsList G V x).getD j.val 0 := by
    refine ⟨c, hsys c fun j => ?_⟩
    rw [hc']
    have := hres j
    rw [inner_sub_right, sub_eq_zero] at this
    exact this.symm
  -- the solver returns a solution
  obtain ⟨hspec1, hspec2⟩ := ratSolve_spec ⟨gramTable G V, rhsList G V x⟩
  obtain ⟨c', hc'eq⟩ : ∃ c', (ratSolve ⟨gramTable G V, rhsList G V x⟩).solution = some c' := by
    rcases h : (ratSolve ⟨gramTable G V, rhsList G V x⟩).solution with _ | c'
    · exact absurd (hspec2.1 h) (not_not.2 hsol)
    · exact ⟨c', rfl⟩
  obtain ⟨-, hc'sol⟩ := hspec1 c' hc'eq
  have hcoef : projCoeffs G V x = c' := by rw [projCoeffs, hc'eq]; rfl
  -- the realized projection
  have hp : realize b (projF G V x) = ∑ i : Fin V.length, ((c'.getD i 0 : ℚ) : ℝ) • f i := by
    rw [projF, realize_sum, hcoef]
    exact Finset.sum_congr rfl fun i _ => realize_smul b _ _
  rw [hp]
  symm
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · exact S.sum_mem fun i _ => S.smul_mem _ (hfS i)
  · intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [real_inner_comm, inner_sub_right, sub_eq_zero]
      have hrow := congrFun hc'sol j
      simp only [Matrix.mulVec, dotProduct, gramTable_toMatrix_apply] at hrow
      rw [rhsList_getD] at hrow
      simp only [inner_sum, real_inner_smul_right, hf, inner_realize hb]
      have hrow' : ((∑ i, form G (V.get j) (V.get i) * c'.getD i 0 : ℚ) : ℝ) =
          (form G (V.get j) x : ℝ) := by exact_mod_cast hrow
      push_cast at hrow'
      rw [← hrow']
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    | zero => exact inner_zero_right _
    | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
    | smul a y _ hy => rw [real_inner_smul_right, hy, mul_zero]

end Correctness

end SingleExponentialLIP.Algorithm
