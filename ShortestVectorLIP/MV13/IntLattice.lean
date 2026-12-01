import ShortestVectorLIP.MV13.Basic
import ShortestVectorLIP.LLL.Integral

/-!
# MV13.IntLattice

Integer lattices inside `Euclidean m`. The computable algorithms of [MV13] in this folder work on
integer vectors `Fin m → ℤ` (and rational Gram–Schmidt data); their specifications are the
real-geometry statements of `MV13.Basic` and its successors, read through the embedding
`toE : (Fin m → ℤ) → Euclidean m`. This module provides that embedding and its basic facts (new;
not from the superlattice-svp formalization).

* `toE v`, `toEQ q`: an integer (rational) vector as a point of `Euclidean m`; `inner_toE`,
  `norm_sq_toE`: the inner product and the squared norm are the integer dot products.
* `rowsE B`: the rows of an integer matrix `B` as vectors of `Euclidean m`, and the lattice
  `latOf (rowsE B)` they span; `mem_latOf_rowsE_iff`: `toE v` lies in it iff `v` is an integer
  combination of the rows; `exists_eq_toE_of_mem_latOf`: every point of it is `toE` of an integer
  vector.
* `linearIndependent_rowsE_iff`: the rows are linearly independent over `ℝ` iff they are linearly
  independent over `ℤ` (through the Gram determinant of `ShortestVectorLIP.LLL`).
* `IsShortestIn L t u`: `u` is a shortest vector of the coset `t + L` (MV13's coset formulation of
  CVP, Observation 3.1).
* `prefixZ B j`: the first `j` rows `B_j` of `B` (zero rows beyond `B`).
-/

noncomputable section

open Set Submodule Matrix

namespace ShortestVectorLIP.MV13

open ShortestVectorLIP.LLL (toK vecK)

variable {m r : ℕ}

/-! ## The embedding -/

/-- An integer vector as a point of `Euclidean m`. -/
def toE (v : Fin m → ℤ) : Euclidean m := WithLp.toLp 2 (fun j => (v j : ℝ))

/-- A rational vector as a point of `Euclidean m`. -/
def toEQ (v : Fin m → ℚ) : Euclidean m := WithLp.toLp 2 (fun j => (v j : ℝ))

theorem inner_toE (u v : Fin m → ℤ) : inner ℝ (toE u) (toE v) = ((u ⬝ᵥ v : ℤ) : ℝ) := by
  rw [toE, toE, EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, mul_comm]

theorem norm_sq_toE (v : Fin m → ℤ) : ‖toE v‖ ^ 2 = ((v ⬝ᵥ v : ℤ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_toE]

theorem inner_toEQ (u v : Fin m → ℚ) : inner ℝ (toEQ u) (toEQ v) = ((u ⬝ᵥ v : ℚ) : ℝ) := by
  rw [toEQ, toEQ, EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, mul_comm]

theorem norm_sq_toEQ (v : Fin m → ℚ) : ‖toEQ v‖ ^ 2 = ((v ⬝ᵥ v : ℚ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_toEQ]

@[simp] theorem toE_zero : toE (0 : Fin m → ℤ) = 0 := by
  simp [toE]; rfl

@[simp] theorem toE_add (u v : Fin m → ℤ) : toE (u + v) = toE u + toE v := by
  rw [toE, toE, toE, ← WithLp.toLp_add]; congr 1; funext j; simp

@[simp] theorem toE_sub (u v : Fin m → ℤ) : toE (u - v) = toE u - toE v := by
  rw [toE, toE, toE, ← WithLp.toLp_sub]; congr 1; funext j; simp

@[simp] theorem toE_neg (v : Fin m → ℤ) : toE (-v) = -toE v := by
  rw [toE, toE, ← WithLp.toLp_neg]; congr 1

theorem toE_zsmul (a : ℤ) (v : Fin m → ℤ) : toE (a • v) = (a : ℝ) • toE v := by
  rw [toE, toE, ← WithLp.toLp_smul]; congr 1; funext j; simp

theorem toE_nsmul (a : ℕ) (v : Fin m → ℤ) : toE (a • v) = (a : ℝ) • toE v := by
  have : a • v = (a : ℤ) • v := by ext j; simp
  rw [this, toE_zsmul]; norm_cast

theorem toE_sum {ι : Type*} (s : Finset ι) (f : ι → Fin m → ℤ) :
    toE (∑ i ∈ s, f i) = ∑ i ∈ s, toE (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toE_add, ih]

theorem toE_injective : Function.Injective (toE : (Fin m → ℤ) → Euclidean m) := by
  intro u v h
  have h' := congrArg (WithLp.ofLp) h
  funext j
  have := congrFun h' j
  simp only [toE, WithLp.ofLp_toLp] at this
  exact_mod_cast this

theorem toE_eq_zero_iff {v : Fin m → ℤ} : toE v = 0 ↔ v = 0 :=
  ⟨fun h => toE_injective (h.trans toE_zero.symm), fun h => h ▸ toE_zero⟩

theorem toEQ_vecK (v : Fin m → ℤ) : toEQ (vecK v) = toE v := by
  simp [toEQ, toE, vecK]

theorem toEQ_add (u v : Fin m → ℚ) : toEQ (u + v) = toEQ u + toEQ v := by
  rw [toEQ, toEQ, toEQ, ← WithLp.toLp_add]; congr 1

theorem toEQ_sub (u v : Fin m → ℚ) : toEQ (u - v) = toEQ u - toEQ v := by
  rw [toEQ, toEQ, toEQ, ← WithLp.toLp_sub]; congr 1; funext j; simp

theorem toEQ_smul (a : ℚ) (v : Fin m → ℚ) : toEQ (a • v) = (a : ℝ) • toEQ v := by
  rw [toEQ, toEQ, ← WithLp.toLp_smul]; congr 1

theorem toEQ_zero : toEQ (0 : Fin m → ℚ) = 0 := by
  simp [toEQ]; rfl

theorem toEQ_sum {ι : Type*} (s : Finset ι) (f : ι → Fin m → ℚ) :
    toEQ (∑ i ∈ s, f i) = ∑ i ∈ s, toEQ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toEQ_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toEQ_add, ih]

/-- A nonzero integer vector has norm at least `1`. -/
theorem one_le_norm_toE {v : Fin m → ℤ} (hv : v ≠ 0) : 1 ≤ ‖toE v‖ := by
  have h1 : (1 : ℤ) ≤ v ⬝ᵥ v := by
    have hpos : 0 < v ⬝ᵥ v := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)) ?_
      intro h
      exact hv (dotProduct_self_eq_zero.1 h.symm)
    omega
  have h2 : (1 : ℝ) ≤ ‖toE v‖ ^ 2 := by rw [norm_sq_toE]; exact_mod_cast h1
  nlinarith [norm_nonneg (toE v)]

/-! ## The lattice of the rows of an integer matrix -/

/-- The rows of an integer matrix as vectors of `Euclidean m`. -/
def rowsE (B : Fin r → Fin m → ℤ) : Fin r → Euclidean m := fun i => toE (B i)

theorem toE_sum_smul (B : Fin r → Fin m → ℤ) (c : Fin r → ℤ) :
    toE (∑ i, c i • B i) = ∑ i, (c i : ℝ) • rowsE B i := by
  rw [toE_sum]
  exact Finset.sum_congr rfl fun i _ => toE_zsmul _ _

/-- `toE v` lies in the lattice of the rows iff `v` is an integer combination of the rows. -/
theorem mem_latOf_rowsE_iff (B : Fin r → Fin m → ℤ) (v : Fin m → ℤ) :
    toE v ∈ latOf (rowsE B) ↔ ∃ c : Fin r → ℤ, v = ∑ i, c i • B i := by
  rw [mem_latOf_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, toE_injective (by rw [hc, toE_sum_smul])⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, toE_sum_smul B c⟩

/-- Every point of the lattice of the rows is `toE` of an integer combination of the rows. -/
theorem exists_eq_toE_of_mem_latOf {B : Fin r → Fin m → ℤ} {x : Euclidean m}
    (hx : x ∈ latOf (rowsE B)) :
    ∃ v : Fin m → ℤ, x = toE v ∧ ∃ c : Fin r → ℤ, v = ∑ i, c i • B i := by
  obtain ⟨c, hc⟩ := (mem_latOf_iff _ x).mp hx
  exact ⟨∑ i, c i • B i, by rw [hc, toE_sum_smul], c, rfl⟩

theorem rowsE_mem_latOf (B : Fin r → Fin m → ℤ) (i : Fin r) : rowsE B i ∈ latOf (rowsE B) :=
  subset_span ⟨i, rfl⟩

/-! ## Linear independence -/

/-- The coordinatewise cast `ℤᵐ → ℝᵐ` followed by `toLp`, as an injective `ℤ`-linear map. -/
def toELin (m : ℕ) : (Fin m → ℤ) →ₗ[ℤ] Euclidean m where
  toFun := toE
  map_add' := toE_add
  map_smul' a v := by rw [toE_zsmul, RingHom.id_apply, Int.cast_smul_eq_zsmul]

/-- For integer rows, linear independence over `ℤ` gives it over `ℝ` (through the Gram determinant:
`d_r ≠ 0` is a statement about the integer Gram matrix). -/
theorem linearIndependent_rowsE {B : Fin r → Fin m → ℤ} (hB : LinearIndependent ℤ B) :
    LinearIndependent ℝ (rowsE B) := by
  have hQ := ShortestVectorLIP.LLL.linearIndependent_toK_rat hB
  have hdQ := ShortestVectorLIP.LLL.gsDet_pos hQ r
  rw [ShortestVectorLIP.LLL.gsDet_toK B le_rfl] at hdQ
  have hdZ : 0 < (ShortestVectorLIP.LLL.gramZ B r le_rfl).det := by exact_mod_cast hdQ
  have hdR : 0 < ShortestVectorLIP.LLL.gsDet (toK B : Fin r → Fin m → ℝ) r := by
    rw [ShortestVectorLIP.LLL.gsDet_toK B le_rfl]; exact_mod_cast hdZ
  -- every `B_i` is nonzero over `ℝ`
  have hR : LinearIndependent ℝ (toK B : Fin r → Fin m → ℝ) := by
    refine ShortestVectorLIP.LLL.linearIndependent_of_gso_ne_zero fun i h0 => ?_
    have hB0 : ShortestVectorLIP.LLL.gsNormSq (toK B : Fin r → Fin m → ℝ) i = 0 :=
      (ShortestVectorLIP.LLL.gso_eq_zero_iff _ i).1 h0
    have : ShortestVectorLIP.LLL.gsDet (toK B : Fin r → Fin m → ℝ) r = 0 := by
      unfold ShortestVectorLIP.LLL.gsDet
      refine Finset.prod_eq_zero (Finset.mem_range.2 i.2) ?_
      simp [ShortestVectorLIP.LLL.gsNormSqNat, i.2, hB0]
    exact absurd this hdR.ne'
  have h := hR.map' (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap
    (LinearEquiv.ker _)
  convert h using 1
  funext i
  rfl

/-- Linear independence over `ℝ` of the integer rows gives it over `ℤ`. -/
theorem linearIndependent_of_rowsE {B : Fin r → Fin m → ℤ}
    (hB : LinearIndependent ℝ (rowsE B)) : LinearIndependent ℤ B := by
  have h1 : LinearIndependent ℤ (rowsE B) := hB.restrict_scalars' ℤ
  have h2 : rowsE B = toELin m ∘ B := rfl
  rw [h2] at h1
  exact h1.of_comp

theorem linearIndependent_rowsE_iff (B : Fin r → Fin m → ℤ) :
    LinearIndependent ℝ (rowsE B) ↔ LinearIndependent ℤ B :=
  ⟨linearIndependent_of_rowsE, linearIndependent_rowsE⟩

/-! ## Shortest vectors of cosets -/

/-- `u` is a shortest vector of the coset `t + L` (MV13's coset formulation of CVP, Observation
3.1). -/
def IsShortestIn {n : ℕ} (L : Submodule ℤ (Euclidean n)) (t u : Euclidean n) : Prop :=
  u - t ∈ L ∧ ∀ w, w - t ∈ L → ‖u‖ ≤ ‖w‖

/-! ## Prefixes -/

/-- The first `j` rows `B_j = (b₀, …, b_{j-1})` of `B` (zero rows beyond `B`, a convention that
is never used: all statements assume `j ≤ r`). -/
def prefixZ (B : Fin r → Fin m → ℤ) (j : ℕ) : Fin j → Fin m → ℤ :=
  fun i => if h : (i : ℕ) < r then B ⟨i, h⟩ else 0

theorem prefixZ_apply (B : Fin r → Fin m → ℤ) {j : ℕ} (hj : j ≤ r) (i : Fin j) :
    prefixZ B j i = B (Fin.castLE hj i) := by
  simp [prefixZ, lt_of_lt_of_le i.2 hj, Fin.castLE]

end ShortestVectorLIP.MV13

end
