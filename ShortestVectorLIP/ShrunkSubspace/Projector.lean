import Mathlib

/-!
# The orthogonal projector onto a column space and its denominators ([FSG23] Theorem A.2)

[FSG23] Theorem A.2 (App. A.3, p. 58) computes the orthogonal projector onto a subspace `U` with a given basis by
Gram–Schmidt and bounds the bit size of the result. We replace Gram–Schmidt by the closed form: if the columns of
`B : Matrix n k ℚ` are linearly independent, the orthogonal projector onto their span is

  `projMatrix B = B (BᵀB)⁻¹ Bᵀ`.

* `projMatrix_transpose`, `projMatrix_mul_self`: it is symmetric and idempotent (both hold for every `B`, with
  Mathlib's convention `M⁻¹ = 0` for singular `M`).
* `span_cols_projMatrix`, `range_projMatrix`: for independent columns its column space is that of `B`.
* `eq_projMatrix_of_symm_idem`: it is the unique symmetric idempotent with that column space.
* `exists_den_projMatrix`: if `B` is an integer matrix with entries at most `H` in absolute value, every entry of
  `projMatrix B` has denominator dividing `D = |det(BᵀB)|`, and `0 < D ≤ k! (n H²)ᵏ` (`k` columns, `n` rows). This is
  the denominator bound of [FSG23] Theorem A.2, from `det(BᵀB) · projMatrix B = B adj(BᵀB) Bᵀ`.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- The orthogonal projector `B (BᵀB)⁻¹ Bᵀ` onto the column space of `B` ([FSG23] App. A.3, in closed form instead of
Gram–Schmidt). It is the orthogonal projector when the columns of `B` are linearly independent. -/
noncomputable def projMatrix (B : Matrix n k ℚ) : Matrix n n ℚ :=
  B * (Bᵀ * B)⁻¹ * Bᵀ

/-- The projector is symmetric. -/
theorem projMatrix_transpose (B : Matrix n k ℚ) : (projMatrix B)ᵀ = projMatrix B := by
  simp only [projMatrix, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    Matrix.mul_assoc]

/-- The projector is idempotent. -/
theorem projMatrix_mul_self (B : Matrix n k ℚ) : projMatrix B * projMatrix B = projMatrix B := by
  by_cases h : IsUnit (Bᵀ * B).det
  · calc projMatrix B * projMatrix B = B * ((Bᵀ * B)⁻¹ * (Bᵀ * B)) * (Bᵀ * B)⁻¹ * Bᵀ := by
          simp only [projMatrix, Matrix.mul_assoc]
      _ = projMatrix B := by rw [Matrix.nonsing_inv_mul _ h, Matrix.mul_one, projMatrix]
  · rw [projMatrix, Matrix.nonsing_inv_apply_not_isUnit _ h]
    simp

/-- Linearly independent columns give a nonsingular Gram matrix `BᵀB`. -/
theorem det_transpose_mul_self_ne_zero {B : Matrix n k ℚ} (hB : LinearIndependent ℚ B.col) :
    (Bᵀ * B).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hker : v ∈ LinearMap.ker (Bᵀ * B).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hv
  rw [Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hker
  exact hv0 (Matrix.mulVec_injective_iff.mpr hB (hker.trans (Matrix.mulVec_zero B).symm))

/-- For linearly independent columns, the projector fixes the columns of `B`. -/
theorem projMatrix_mul_eq_self {B : Matrix n k ℚ} (hB : LinearIndependent ℚ B.col) : projMatrix B * B = B := by
  rw [projMatrix, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_transpose_mul_self_ne_zero hB)), Matrix.mul_one]

/-- For linearly independent columns, the range of the projector is the column space of `B`. -/
theorem range_projMatrix {B : Matrix n k ℚ} (hB : LinearIndependent ℚ B.col) :
    LinearMap.range (projMatrix B).mulVecLin = LinearMap.range B.mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine ⟨((Bᵀ * B)⁻¹ * Bᵀ) *ᵥ v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, projMatrix, Matrix.mul_assoc]
  · rintro _ ⟨v, rfl⟩
    refine ⟨B *ᵥ v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, projMatrix_mul_eq_self hB]

/-- For linearly independent columns, the projector and `B` have the same column span. -/
theorem span_cols_projMatrix {B : Matrix n k ℚ} (hB : LinearIndependent ℚ B.col) :
    Submodule.span ℚ (Set.range (projMatrix B).col) = Submodule.span ℚ (Set.range B.col) := by
  rw [← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin, range_projMatrix hB]

omit [Fintype k] [DecidableEq k] in
/-- An idempotent fixes every matrix whose columns lie in its column span. -/
private theorem mul_eq_of_mul_self_of_col_mem' {l : Type*} {P : Matrix n n ℚ} {X : Matrix n l ℚ} (hP : P * P = P)
    (hX : ∀ j, X.col j ∈ Submodule.span ℚ (Set.range P.col)) : P * X = X := by
  ext i j
  obtain ⟨y, hy⟩ : X.col j ∈ LinearMap.range P.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact hX j
  rw [Matrix.mulVecLin_apply] at hy
  have h : P *ᵥ X.col j = X.col j := by rw [← hy, Matrix.mulVec_mulVec, hP]
  exact congrFun h i

/-- **Uniqueness of the orthogonal projector.** A symmetric idempotent with the same column span as `B` (independent
columns) is `projMatrix B`. -/
theorem eq_projMatrix_of_symm_idem {B : Matrix n k ℚ} (hB : LinearIndependent ℚ B.col) (P : Matrix n n ℚ)
    (hs : Pᵀ = P) (hi : P * P = P)
    (hspan : Submodule.span ℚ (Set.range P.col) = Submodule.span ℚ (Set.range B.col)) : P = projMatrix B := by
  have hQspan := span_cols_projMatrix hB
  have hPQ : P * projMatrix B = projMatrix B := mul_eq_of_mul_self_of_col_mem' hi fun j => by
    rw [hspan, ← hQspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hQP : projMatrix B * P = P := mul_eq_of_mul_self_of_col_mem' (projMatrix_mul_self B) fun j => by
    rw [hQspan, ← hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  calc P = Pᵀ := hs.symm
    _ = (projMatrix B * P)ᵀ := by rw [hQP]
    _ = Pᵀ * (projMatrix B)ᵀ := Matrix.transpose_mul _ _
    _ = P * projMatrix B := by rw [hs, projMatrix_transpose]
    _ = projMatrix B := hPQ

omit [Fintype n] [DecidableEq k] in
private theorem intCast_map_mul'' {p q o : Type*} [Fintype q] (L : Matrix p q ℤ) (M : Matrix q o ℤ) :
    (L * M).map (Int.cast : ℤ → ℚ) = L.map (Int.cast : ℤ → ℚ) * M.map (Int.cast : ℤ → ℚ) :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

/-- **[FSG23] Theorem A.2, denominator bound.** Let `B'` be an integer `n × k` matrix with entries at most `H` in
absolute value whose columns are linearly independent over `ℚ`. Then every entry of the orthogonal projector onto its
column space has denominator dividing `D = |det(B'ᵀB')|`, and `0 < D ≤ k! (n H²)ᵏ`. -/
theorem exists_den_projMatrix (B' : Matrix n k ℤ) (hB : LinearIndependent ℚ (B'.map (Int.cast : ℤ → ℚ)).col)
    {H : ℕ} (hH : ∀ i j, |B' i j| ≤ H) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (Fintype.card k).factorial * (Fintype.card n * H ^ 2) ^ Fintype.card k ∧
      ∀ i j, ((projMatrix (B'.map (Int.cast : ℤ → ℚ))) i j).den ∣ D := by
  have hG : (B'.map (Int.cast : ℤ → ℚ))ᵀ * B'.map (Int.cast : ℤ → ℚ) = (B'ᵀ * B').map (Int.cast : ℤ → ℚ) := by
    rw [intCast_map_mul'', Matrix.transpose_map]
  have hdetG : ((B'ᵀ * B').det : ℚ) = ((B'.map (Int.cast : ℤ → ℚ))ᵀ * B'.map (Int.cast : ℤ → ℚ)).det := by
    rw [hG]
    exact (Int.castRingHom ℚ).map_det _
  have hdet0 : (B'ᵀ * B').det ≠ 0 := by
    intro h
    apply det_transpose_mul_self_ne_zero hB
    rw [← hdetG, h, Int.cast_zero]
  refine ⟨(B'ᵀ * B').det.natAbs, Int.natAbs_pos.mpr hdet0, ?_, fun i j => ?_⟩
  · -- Hadamard-free bound `|det G| ≤ k! (n H²)ᵏ` for the Gram matrix
    have hGb : ∀ a b, |(B'ᵀ * B') a b| ≤ ((Fintype.card n * H ^ 2 : ℕ) : ℤ) := by
      intro a b
      calc |(B'ᵀ * B') a b| = |∑ i, B' i a * B' i b| := rfl
        _ ≤ ∑ i, |B' i a * B' i b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : n, (H : ℤ) * H := by
            gcongr with i
            rw [abs_mul]
            exact mul_le_mul (hH i a) (hH i b) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = ((Fintype.card n * H ^ 2 : ℕ) : ℤ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            push_cast
            ring
    have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := B'ᵀ * B')
      (x := ((Fintype.card n * H ^ 2 : ℕ) : ℤ)) (fun a b => by simpa using hGb a b)
    have h' : (((B'ᵀ * B').det.natAbs : ℕ) : ℤ) ≤
        (((Fintype.card k).factorial * (Fintype.card n * H ^ 2) ^ Fintype.card k : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      simpa [nsmul_eq_mul] using h
    exact_mod_cast h'
  · -- `det G · projMatrix B = B adj(G) Bᵀ` is integral
    have hadj : ((B'.map (Int.cast : ℤ → ℚ))ᵀ * B'.map (Int.cast : ℤ → ℚ)).adjugate =
        (B'ᵀ * B').adjugate.map (Int.cast : ℤ → ℚ) := by
      rw [hG]
      exact ((Int.castRingHom ℚ).map_adjugate _).symm
    have hmat : B'.map (Int.cast : ℤ → ℚ) * ((B'.map (Int.cast : ℤ → ℚ))ᵀ * B'.map (Int.cast : ℤ → ℚ)).adjugate *
        (B'.map (Int.cast : ℤ → ℚ))ᵀ = (B' * (B'ᵀ * B').adjugate * B'ᵀ).map (Int.cast : ℤ → ℚ) := by
      rw [hadj, intCast_map_mul'', intCast_map_mul'', Matrix.transpose_map]
    have hentry : projMatrix (B'.map (Int.cast : ℤ → ℚ)) i j =
        (((B' * (B'ᵀ * B').adjugate * B'ᵀ) i j : ℤ) : ℚ) / (((B'ᵀ * B').det : ℤ) : ℚ) := by
      rw [projMatrix, Matrix.inv_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, hmat, Matrix.map_apply,
        Ring.inverse_eq_inv', ← hdetG, smul_eq_mul, div_eq_inv_mul]
    rw [hentry, ← Rat.divInt_eq_div]
    exact Int.natCast_dvd.mp (Rat.den_dvd _ _)

/-- **[FSG23] Theorem A.2, denominator bound**, for `k` columns indexed by `Fin k`: `0 < D ≤ k! (n H²)ᵏ`. -/
theorem exists_den_projMatrix_fin {k : ℕ} (B' : Matrix n (Fin k) ℤ)
    (hB : LinearIndependent ℚ (B'.map (Int.cast : ℤ → ℚ)).col) {H : ℕ} (hH : ∀ i j, |B' i j| ≤ H) :
    ∃ D : ℕ, 0 < D ∧ D ≤ k.factorial * (Fintype.card n * H ^ 2) ^ k ∧
      ∀ i j, ((projMatrix (B'.map (Int.cast : ℤ → ℚ))) i j).den ∣ D := by
  simpa using exists_den_projMatrix B' hB hH

end ShortestVectorLIP.ShrunkSubspace
