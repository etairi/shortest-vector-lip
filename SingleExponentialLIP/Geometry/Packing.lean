import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Packing bounds for separated points and for obtuse unit vectors

This module proves the two elementary counting bounds used in the paper *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*.

* The packing bound of §1.2, of the cardinality part of Lemma 2, and of the first lines of the
  proof of Lemma 6 (the star dimension bound): finitely many points of an `r`-dimensional
  subspace, of norm at most `ρ` and pairwise at distance at least `sep ≥ ρ`, number at most `3 ^ r`.
  The open balls of radius `sep / 2` about them are disjoint and lie in the ball of radius
  `3 sep / 2` about the origin, so comparing Haar volumes gives `m (sep / 2) ^ r ≤ (3 sep / 2) ^ r`.
* The positivity step in the proof of Lemma 6: at most `2 D` unit vectors of a `D`-dimensional
  real inner product space have pairwise nonpositive inner products. With `T = (⟪vᵢ, vⱼ⟫)` the Gram
  matrix, `‖T‖_F ^ 2 ≤ 2 m` because `tᵢⱼ ^ 2 ≤ -tᵢⱼ` off the diagonal and `∑ᵢⱼ tᵢⱼ ≥ 0`, while
  `m ^ 2 = (tr T) ^ 2 ≤ D ‖T‖_F ^ 2`. The last inequality is proved with the coordinate matrix `C`
  of the vectors in an orthonormal basis: `T = C Cᵀ`, the `D × D` matrix `S = Cᵀ C` has the same
  trace and Frobenius norm as `T`, and Cauchy–Schwarz on the diagonal of `S` gives the bound.

## Main results

* `SingleExponentialLIP.card_le_three_pow_finrank_of_normedSpace`: the packing bound in a
  finite-dimensional real normed space, for an indexed family of points.
* `SingleExponentialLIP.card_le_three_pow_finrank`: the packing bound for points of a
  finite-dimensional subspace of a real inner product space.
* `SingleExponentialLIP.card_le_three_pow_finrank_span`: points on a sphere of radius `ρ` with
  pairwise distances at least `ρ` number at most `3 ^ d`, `d` the dimension of their span.
* `SingleExponentialLIP.card_le_two_mul_finrank_of_inner_nonpos`: at most `2 D` unit vectors with
  pairwise nonpositive inner products.
-/

namespace SingleExponentialLIP

open MeasureTheory Metric Module
open scoped InnerProductSpace ENNReal Matrix

/-! ### The packing bound -/

/-- Volume form of the packing bound: for any additive Haar measure on a finite-dimensional real
normed space, points of norm at most `ρ` that are pairwise at distance at least `sep ≥ ρ` number
at most `3 ^ finrank`. -/
theorem card_le_three_pow_finrank_of_addHaar {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] {ι : Type*} (s : Finset ι) (f : ι → F)
    {ρ sep : ℝ} (hsep : 0 < sep) (hρ : ρ ≤ sep) (hnorm : ∀ i ∈ s, ‖f i‖ ≤ ρ)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → sep ≤ ‖f i - f j‖) :
    s.card ≤ 3 ^ finrank ℝ F := by
  have hr : 0 < sep / 2 := half_pos hsep
  have hR : 0 < 3 * (sep / 2) := by positivity
  -- The open balls of radius `sep / 2` about the points are pairwise disjoint.
  have hdisj : (s : Set ι).PairwiseDisjoint fun i => ball (f i) (sep / 2) := by
    intro i hi j hj hij
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    have := hdist i hi j hj hij
    linarith
  -- They all lie in the ball of radius `3 sep / 2` about the origin.
  have hsub : (⋃ i ∈ s, ball (f i) (sep / 2)) ⊆ ball (0 : F) (3 * (sep / 2)) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_zero_right]
    have := hnorm i hi
    linarith
  have hle : ∑ i ∈ s, μ (ball (f i) (sep / 2)) ≤ μ (ball (0 : F) (3 * (sep / 2))) := by
    rw [← measure_biUnion_finset hdisj fun i _ => measurableSet_ball]
    exact measure_mono hsub
  have hc0 : μ (ball (0 : F) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hctop : μ (ball (0 : F) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hball : ∀ i, μ (ball (f i) (sep / 2)) =
      ENNReal.ofReal ((sep / 2) ^ finrank ℝ F) * μ (ball 0 1) :=
    fun i => μ.addHaar_ball_of_pos (f i) hr
  rw [Finset.sum_congr rfl fun i _ => hball i, Finset.sum_const, nsmul_eq_mul,
    μ.addHaar_ball_of_pos 0 hR, ← mul_assoc, ENNReal.mul_le_mul_iff_left hc0 hctop,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity), mul_pow] at hle
  have hpos : 0 < (sep / 2) ^ finrank ℝ F := pow_pos hr _
  have hcard : (s.card : ℝ) ≤ 3 ^ finrank ℝ F := le_of_mul_le_mul_right hle hpos
  exact_mod_cast hcard

/-- The packing bound in a finite-dimensional real normed space: points of norm at most `ρ` that
are pairwise at distance at least `sep ≥ ρ` number at most `3 ^ finrank`. -/
theorem card_le_three_pow_finrank_of_normedSpace {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ι : Type*} (s : Finset ι) (f : ι → F)
    {ρ sep : ℝ} (hsep : 0 < sep) (hρ : ρ ≤ sep) (hnorm : ∀ i ∈ s, ‖f i‖ ≤ ρ)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → sep ≤ ‖f i - f j‖) :
    s.card ≤ 3 ^ finrank ℝ F := by
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  exact card_le_three_pow_finrank_of_addHaar Measure.addHaar s f hsep hρ hnorm hdist

/-- Packing bound used in §1.2 and in the proof of Lemma 6 of the paper: finitely many points of
a finite-dimensional subspace `U`, within distance `ρ` of the origin and pairwise at distance at
least `sep ≥ ρ`, number at most `3 ^ dim U`. -/
theorem card_le_three_pow_finrank {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (P : Finset E) (hPU : ∀ x ∈ P, x ∈ U)
    {ρ sep : ℝ} (hsep : 0 < sep) (hρ : ρ ≤ sep) (hnorm : ∀ x ∈ P, ‖x‖ ≤ ρ)
    (hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → sep ≤ ‖x - y‖) :
    P.card ≤ 3 ^ Module.finrank ℝ U := by
  have h := card_le_three_pow_finrank_of_normedSpace (F := U) P.attach
    (fun x => (⟨x.1, hPU x.1 x.2⟩ : U)) hsep hρ (fun x _ => hnorm x.1 x.2)
    (fun x _ y _ hxy => hdist x.1 x.2 y.1 y.2 fun h => hxy (Subtype.ext h))
  rwa [Finset.card_attach] at h

/-- Points on the sphere of radius `ρ` about the origin with pairwise distances at least `ρ`
number at most `3 ^ d`, where `d` is the dimension of their span. -/
theorem card_le_three_pow_finrank_span {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : Finset E) {ρ : ℝ} (hρ : 0 < ρ)
    (hnorm : ∀ x ∈ P, ‖x‖ = ρ) (hdist : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ ‖x - y‖) :
    P.card ≤ 3 ^ Module.finrank ℝ (Submodule.span ℝ (P : Set E)) :=
  card_le_three_pow_finrank (Submodule.span ℝ (P : Set E)) P
    (fun _ hx => Submodule.subset_span hx) hρ le_rfl (fun x hx => (hnorm x hx).le) hdist

/-! ### Unit vectors with pairwise nonpositive inner products -/

/-- The trace of `A Aᵀ` is the sum of the squares of the entries of `A`. -/
theorem trace_mul_transpose_self {n p : Type*} [Fintype n] [Fintype p] (A : Matrix n p ℝ) :
    (A * Aᵀ).trace = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- For a real `m × D` matrix `C` with Gram matrix `T = C Cᵀ`, `(tr T) ^ 2 ≤ D ‖T‖_F ^ 2`. -/
theorem trace_sq_le_card_mul_sum_sq {m D : ℕ} (C : Matrix (Fin m) (Fin D) ℝ) :
    (C * Cᵀ).trace ^ 2 ≤ D * ∑ i, ∑ j, (C * Cᵀ) i j ^ 2 := by
  set S := Cᵀ * C with hS
  have htr : (C * Cᵀ).trace = S.trace := Matrix.trace_mul_comm C Cᵀ
  -- `S` and `C Cᵀ` have the same Frobenius norm.
  have hfrob : ∑ k, ∑ l, S k l ^ 2 = ∑ i, ∑ j, (C * Cᵀ) i j ^ 2 := by
    have e1 := trace_mul_transpose_self S
    have e2 := trace_mul_transpose_self (C * Cᵀ)
    rw [hS, Matrix.transpose_mul, Matrix.transpose_transpose] at e1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at e2
    rw [hS, ← e1, ← e2]
    calc ((Cᵀ * C) * (Cᵀ * C)).trace = (Cᵀ * (C * Cᵀ * C)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((C * Cᵀ * C) * Cᵀ).trace := Matrix.trace_mul_comm _ _
      _ = ((C * Cᵀ) * (C * Cᵀ)).trace := by simp only [Matrix.mul_assoc]
  -- Cauchy–Schwarz on the diagonal of `S`.
  have hCS : S.trace ^ 2 ≤ D * ∑ k, S k k ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => S k k)
    simpa only [Matrix.trace, Matrix.diag_apply, Finset.card_univ, Fintype.card_fin] using this
  have hdiag : ∑ k, S k k ^ 2 ≤ ∑ k, ∑ l, S k l ^ 2 :=
    Finset.sum_le_sum fun k _ =>
      Finset.single_le_sum (f := fun l => S k l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ k)
  rw [htr, ← hfrob]
  calc S.trace ^ 2 ≤ D * ∑ k, S k k ^ 2 := hCS
    _ ≤ D * ∑ k, ∑ l, S k l ^ 2 := by gcongr

/-- At most `2 D` unit vectors in a `D`-dimensional real inner product space have pairwise
nonpositive inner products (proof of Lemma 6, positivity of the quantile). -/
theorem card_le_two_mul_finrank_of_inner_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (v : Fin m → E)
    (hv : ∀ i, ‖v i‖ = 1) (hneg : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ ≤ 0) :
    m ≤ 2 * Module.finrank ℝ E := by
  set D := finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  -- The coordinate matrix of the vectors in the orthonormal basis `b`.
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin m) (Fin D) ℝ, ∀ i k, C i k = ⟪v i, b k⟫_ℝ :=
    ⟨Matrix.of fun i k => ⟪v i, b k⟫_ℝ, fun _ _ => rfl⟩
  -- Its Gram matrix is the Gram matrix of the vectors (Parseval).
  have hT : ∀ i j, (C * Cᵀ) i j = ⟪v i, v j⟫_ℝ := by
    intro i j
    rw [Matrix.mul_apply, ← b.sum_inner_mul_inner (v i) (v j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply, hC, hC, real_inner_comm (b k) (v j)]
  -- `tr T = m`.
  have htrace : (C * Cᵀ).trace = m := by
    simp only [Matrix.trace, Matrix.diag_apply, hT, real_inner_self_eq_norm_sq, hv, one_pow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  -- `∑ᵢⱼ tᵢⱼ = ‖∑ᵢ vᵢ‖ ^ 2 ≥ 0`.
  have hsum : 0 ≤ ∑ i, ∑ j, ⟪v i, v j⟫_ℝ := by
    have : ∑ i, ∑ j, ⟪v i, v j⟫_ℝ = ⟪∑ i, v i, ∑ j, v j⟫_ℝ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ => (inner_sum _ _ _).symm
    rw [this]
    exact real_inner_self_nonneg
  -- Entrywise, `tᵢⱼ ^ 2 + tᵢⱼ ≤ 2 [i = j]`.
  have hentry : ∀ i j, ⟪v i, v j⟫_ℝ ^ 2 + ⟪v i, v j⟫_ℝ ≤ if i = j then 2 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      rw [real_inner_self_eq_norm_sq, hv]
      norm_num
    · have h1 := hneg i j hij
      have h2 := abs_real_inner_le_norm (v i) (v j)
      rw [hv, hv, one_mul] at h2
      have h3 : -1 ≤ ⟪v i, v j⟫_ℝ := (abs_le.mp h2).1
      nlinarith
  -- Hence `‖T‖_F ^ 2 ≤ 2 m`.
  have hfrob : ∑ i, ∑ j, ⟪v i, v j⟫_ℝ ^ 2 ≤ 2 * m := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hentry i j
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith
  have key := trace_sq_le_card_mul_sum_sq C
  simp only [htrace, hT] at key
  have hm : (m : ℝ) ^ 2 ≤ 2 * D * m := by
    calc (m : ℝ) ^ 2 ≤ D * ∑ i, ∑ j, ⟪v i, v j⟫_ℝ ^ 2 := key
      _ ≤ D * (2 * m) := by gcongr
      _ = 2 * D * m := by ring
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · omega
  · have hmpos : (0 : ℝ) < m := by exact_mod_cast h0
    have : (m : ℝ) ≤ 2 * D := by
      have : (m : ℝ) * m ≤ (2 * D) * m := by nlinarith
      exact le_of_mul_le_mul_right this hmpos
    exact_mod_cast this

end SingleExponentialLIP
