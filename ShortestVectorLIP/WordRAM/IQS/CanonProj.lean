import ShortestVectorLIP.Algorithm.ShrunkIQS

/-!
# Canonical values for the word-RAM shrunk-subspace oracle, II: the output projector

Stage S5.0b of milestone M8 (the word-RAM implementation of `Algorithm.iqsShrunkSubspaceOracle`, which replaces the
cited result [FSG23] behind Lemma 7 of the paper), canonical value CV5. The output of the oracle is the orthogonal
projector `iqsProjMatrix B = det(BᵀB)⁻¹ · B adj(BᵀB) Bᵀ` onto the span of a basis list `V = F.basisList L`, the columns
of `B = iqsBasisMatrix F L` (`Algorithm/ShrunkIQS.lean`); its determinant and adjugate are computed by the Leibniz
formula. The projector is canonical (`iqsProjMatrix B = projMatrix B = B (BᵀB)⁻¹ Bᵀ`), so the word-RAM program may
compute it as `n` Level-F projections `projF 1 V eⱼ` (`Algorithm/Ambient.lean`, which the word-RAM routine `ProjW` of
`WordRAM/LinAlg/Proj.lean` refines exactly): the normal equations of `projF 1 V x` have the Gram matrix `BᵀB`, which is
nonsingular since the columns of `B` are independent, so cslib-frontier's `ratSolve` returns their unique solution
`(BᵀB)⁻¹ Bᵀ x`. No determinant is needed. This file changes no Level-F definition and proves no numbered lemma of the
paper.

## Main results

* `projF_one_eq_projMatrix_mulVec`: `projF 1 V x = projMatrix B x` for linearly independent vectors `V`, the columns
  of `B`.
* `projF_one_basisList`: `projF 1 (F.basisList L) x = iqsProjMatrix (iqsBasisMatrix F L) x`.
* **CV5** (`projF_one_basisList_single`, `projF_one_basisList_single_row`): column `j`, and row `j` (the projector is
  symmetric), of `iqsProjMatrix (iqsBasisMatrix F L)` is `projF 1 (F.basisList L) eⱼ`.
* `iqsProjOfCert_eq_of_projF`: the output on a certificate, row by row, as these projections.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Matrix Cslib.LinearAlgebra

/-- **The Level-F projection onto independent vectors.** If the vectors of `V` are the columns of `B` and are linearly
independent, then the projection `projF 1 V x` (normal equations solved by cslib-frontier's `ratSolve`) is
`projMatrix B x = B (BᵀB)⁻¹ Bᵀ x`. -/
theorem projF_one_eq_projMatrix_mulVec {n : ℕ} (V : List (Fin n → ℚ)) {k : ℕ} (B : Matrix (Fin n) (Fin k) ℚ)
    (hk : V.length = k) (hcol : ∀ t : Fin k, V.get (Fin.cast hk.symm t) = B.col t)
    (hB : LinearIndependent ℚ B.col) (x : Fin n → ℚ) :
    Algorithm.projF 1 V x = ShrunkSubspace.projMatrix B *ᵥ x := by
  subst hk
  have hcol' : ∀ t : Fin V.length, V.get t = B.col t := fun t => hcol t
  have hu : IsUnit (Bᵀ * B).det := isUnit_iff_ne_zero.mpr (ShrunkSubspace.det_transpose_mul_self_ne_zero hB)
  -- the normal equations: Gram matrix `BᵀB` and right-hand side `Bᵀ x`
  have hgram : (Algorithm.gramTable 1 V).toMatrix = Bᵀ * B := by
    ext j i
    rw [Algorithm.gramTable_toMatrix_apply, hcol', hcol', Algorithm.form, Matrix.one_mulVec, Matrix.mul_apply]
    simp only [dotProduct, col_apply, transpose_apply]
  have hrhs : (fun j : Fin V.length => (Algorithm.rhsList 1 V x).getD j.val 0) = Bᵀ *ᵥ x := by
    funext j
    rw [Algorithm.rhsList_getD, hcol', Algorithm.form, Matrix.one_mulVec]
    simp only [dotProduct, col_apply, mulVec, transpose_apply]
  obtain ⟨h1, h2⟩ := ratSolve_spec ⟨Algorithm.gramTable 1 V, Algorithm.rhsList 1 V x⟩
  have hex : ∃ c : Fin V.length → ℚ, (Algorithm.gramTable 1 V).toMatrix *ᵥ c =
      fun j : Fin V.length => (Algorithm.rhsList 1 V x).getD j.val 0 :=
    ⟨(Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ x), by rw [hgram, hrhs, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]⟩
  obtain ⟨c, hc⟩ : ∃ c, (ratSolve ⟨Algorithm.gramTable 1 V, Algorithm.rhsList 1 V x⟩).solution = some c := by
    rcases h : (ratSolve ⟨Algorithm.gramTable 1 V, Algorithm.rhsList 1 V x⟩).solution with _ | c
    · exact absurd hex (h2.1 h)
    · exact ⟨c, rfl⟩
  obtain ⟨-, hsol⟩ := h1 c hc
  have hsol' : (Bᵀ * B) *ᵥ (fun j : Fin V.length => c.getD j.val 0) = Bᵀ *ᵥ x := by
    rw [← hgram, ← hrhs]
    exact hsol
  have hcv : (fun j : Fin V.length => c.getD j.val 0) = (Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ x) := by
    rw [← hsol', mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have hcoef : Algorithm.projCoeffs 1 V x = c := by
    rw [Algorithm.projCoeffs, hc]
    rfl
  -- the projection is `B c`
  have hp : Algorithm.projF 1 V x = B *ᵥ fun j : Fin V.length => c.getD j.val 0 := by
    funext a
    rw [Algorithm.projF, hcoef, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hcol', col_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hp, hcv, mulVec_mulVec, mulVec_mulVec, ShrunkSubspace.projMatrix, Matrix.mul_assoc]

/-- The vectors of `F.basisList L` are the columns of `iqsBasisMatrix F L`. -/
theorem get_basisList (F : ShrunkSubspace.MaxMinorFinder ℚ) {n : ℕ} (L : List (Fin n → ℚ))
    (t : Fin (F.find (ShrunkSubspace.MaxMinorFinder.colMatrix L)).size) :
    (F.basisList L).get (Fin.cast List.length_ofFn.symm t) = (Algorithm.iqsBasisMatrix F L).col t := by
  funext a
  simp only [ShrunkSubspace.MaxMinorFinder.basisList, List.get_ofFn]
  rfl

/-- The Level-F projection onto the span of a basis list is multiplication by `iqsProjMatrix (iqsBasisMatrix F L)`. -/
theorem projF_one_basisList (F : ShrunkSubspace.MaxMinorFinder ℚ) {n : ℕ} (L : List (Fin n → ℚ)) (x : Fin n → ℚ) :
    Algorithm.projF 1 (F.basisList L) x = Algorithm.iqsProjMatrix (Algorithm.iqsBasisMatrix F L) *ᵥ x := by
  rw [Algorithm.iqsProjMatrix_eq_projMatrix]
  exact projF_one_eq_projMatrix_mulVec _ _ List.length_ofFn (get_basisList F L)
    (Algorithm.linearIndependent_iqsBasisMatrix F L) x

/-- **CV5: the output projector by `n` projections.** Column `j` of `iqsProjMatrix (iqsBasisMatrix F L)` is the
Level-F projection `projF 1 (F.basisList L) eⱼ` of the unit vector `eⱼ` onto the span of the basis list. -/
theorem projF_one_basisList_single (F : ShrunkSubspace.MaxMinorFinder ℚ) {n : ℕ} (L : List (Fin n → ℚ))
    (j : Fin n) :
    Algorithm.projF 1 (F.basisList L) (Pi.single j 1) =
      fun i => Algorithm.iqsProjMatrix (Algorithm.iqsBasisMatrix F L) i j := by
  rw [projF_one_basisList, mulVec_single_one]
  rfl

/-- `iqsProjMatrix B` is symmetric. -/
theorem iqsProjMatrix_apply_comm {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] (B : Matrix n k ℚ)
    (i j : n) : Algorithm.iqsProjMatrix B i j = Algorithm.iqsProjMatrix B j i := by
  have h := congrFun (congrFun (ShrunkSubspace.projMatrix_transpose B) j) i
  rw [transpose_apply] at h
  rw [Algorithm.iqsProjMatrix_eq_projMatrix, h]

/-- **CV5, row form.** Row `j` of `iqsProjMatrix (iqsBasisMatrix F L)` is `projF 1 (F.basisList L) eⱼ` (the projector
is symmetric). -/
theorem projF_one_basisList_single_row (F : ShrunkSubspace.MaxMinorFinder ℚ) {n : ℕ} (L : List (Fin n → ℚ))
    (j : Fin n) :
    Algorithm.projF 1 (F.basisList L) (Pi.single j 1) =
      fun i => Algorithm.iqsProjMatrix (Algorithm.iqsBasisMatrix F L) j i := by
  rw [projF_one_basisList_single]
  funext i
  exact iqsProjMatrix_apply_comm _ i j

/-- **The output on a certificate, row by row.** Row `i` of `iqsProjOfCert F A X` is the projection
`projF 1 (F.basisList L) eᵢ`, `L` the slices `w(·, 0)` of the certificate list. -/
theorem iqsProjOfCert_eq_of_projF (F : ShrunkSubspace.MaxMinorFinder ℚ) {p m n d : ℕ}
    (A : Fin p → Matrix (Fin m) (Fin n) ℤ) (X : Fin p → Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ) :
    Algorithm.iqsProjOfCert F A X = Matrix.of fun i j => Algorithm.projF 1
      (F.basisList ((Algorithm.iqsCertGens F A X).map
        (ShrunkSubspace.sliceMap (K := ℚ) (n := Fin n) (0 : Fin (d + 1))))) (Pi.single i 1) j := by
  ext i j
  rw [of_apply, projF_one_basisList_single_row]
  rfl

end ShortestVectorLIP.WordRAM.IqsW
