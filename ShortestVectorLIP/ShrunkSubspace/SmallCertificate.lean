import Mathlib
import ShortestVectorLIP.ShrunkSubspace.Defs

/-!
# A small maximum-rank point of the blow-up ([FSG23] Theorem 6.7)

The proof of [FSG23] Theorem 6.7 (p. 38) finds a matrix of maximal rank in the blow-up `𝒜^{d}` with small integer
blow-up coefficients by the Schwartz–Zippel lemma: a nonvanishing minor of size `rank (Σᵢ Aᵢ ⊗ Xᵢ)` of the generic
matrix `Σᵢ Aᵢ ⊗ Xᵢ`, whose blow-up coefficients are independent indeterminates, is a nonzero polynomial of total
degree at most its size, so it does not vanish identically on a large enough grid.

* `exists_submatrix_det_ne_zero`: a matrix of rank `r` has an `r × r` minor with nonzero determinant on injectively
  chosen rows and columns; conversely (`card_le_rank_of_submatrix_det_ne_zero`, `le_rank_of_submatrix_det_ne_zero`)
  a nonzero `r × r` minor forces rank at least `r`.
* `exists_small_blowupMatrix_rank`: for every `X`, some `X'` with natural entries at most `R = rank (Σᵢ Aᵢ ⊗ Xᵢ)`
  has `rank (Σᵢ Aᵢ ⊗ X'ᵢ) ≥ R`. Applied to an `X` of maximal rank, it gives a maximal-rank point with entries in
  `{0, …, R}`; [FSG23] draw the entries from `{0, …, 2dk − 1}` and argue with probability, here we only need
  existence and use the grid `{0, …, R}` of size `R + 1`.

Instead of the counting form of Schwartz–Zippel we use the combinatorial Nullstellensatz form
`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`: a polynomial whose degree in every variable is below `#S`
and that vanishes on `S^σ` is zero.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module
open scoped Kronecker

section Minors

variable {K : Type*} [Field K] {m n : Type*} [Fintype n]

/-- A matrix of rank `r` has `r` linearly independent columns. -/
theorem exists_linearIndependent_cols_of_rank_eq (B : Matrix m n K) {r : ℕ} (hr : B.rank = r) :
    ∃ g : Fin r → n, LinearIndependent K (fun k => B.col (g k)) := by
  subst hr
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K B.col
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = B.rank := by
    rw [rank_eq_finrank_span_cols, ← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  let e : κ ≃ Fin B.rank := Fintype.equivFinOfCardEq hcard
  exact ⟨a ∘ e.symm, hli.comp e.symm e.symm.injective⟩

/-- **Nonzero maximal minor.** A matrix of rank `r` has an `r × r` submatrix with nonzero determinant, on
injectively chosen rows and columns. -/
theorem exists_submatrix_det_ne_zero [Fintype m] (B : Matrix m n K) :
    ∃ (f : Fin B.rank ↪ m) (g : Fin B.rank ↪ n), (B.submatrix f g).det ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_linearIndependent_cols_of_rank_eq B rfl
  set C : Matrix m (Fin B.rank) K := B.submatrix id g with hC
  have hCcol : C.col = fun k => B.col (g k) := rfl
  have hCrank : Cᵀ.rank = B.rank := by
    rw [rank_transpose, rank_eq_finrank_span_cols, hCcol, finrank_span_eq_card hg, Fintype.card_fin]
  obtain ⟨f, hf⟩ := exists_linearIndependent_cols_of_rank_eq Cᵀ hCrank
  have hginj : Function.Injective g := fun k₁ k₂ h => hg.injective (congrArg B.col h)
  have hfinj : Function.Injective f := fun k₁ k₂ h => hf.injective (congrArg Cᵀ.col h)
  refine ⟨⟨f, hfinj⟩, ⟨g, hginj⟩, ?_⟩
  have hrow : LinearIndependent K (B.submatrix f g).row := hf
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hrow)).ne_zero

/-- **Converse.** A square submatrix with nonzero determinant, indexed by `κ`, forces rank at least `card κ`. The row
and column maps need not be injective. -/
theorem card_le_rank_of_submatrix_det_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Matrix m n K)
    (f : κ → m) (g : κ → n) (h : (B.submatrix f g).det ≠ 0) : Fintype.card κ ≤ B.rank := by
  rw [← rank_of_det_ne_zero h]
  exact rank_submatrix_le B f g

/-- A nonzero `r × r` minor forces rank at least `r`. -/
theorem le_rank_of_submatrix_det_ne_zero (B : Matrix m n K) {r : ℕ} (f : Fin r → m) (g : Fin r → n)
    (h : (B.submatrix f g).det ≠ 0) : r ≤ B.rank := by
  simpa using card_le_rank_of_submatrix_det_ne_zero B f g h

end Minors

section Generic

/-- The total degree of the determinant of a matrix of polynomials of total degree at most one is at most its size. -/
theorem totalDegree_det_le_card {κ σ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (M : Matrix κ κ (MvPolynomial σ R)) (h : ∀ i j, (M i j).totalDegree ≤ 1) :
    M.det.totalDegree ≤ Fintype.card κ := by
  rw [Matrix.det_apply']
  refine MvPolynomial.totalDegree_finsetSum_le fun τ _ => ?_
  calc ((((Equiv.Perm.sign τ : ℤˣ) : ℤ) : MvPolynomial σ R) * ∏ i, M (τ i) i).totalDegree
      ≤ ((((Equiv.Perm.sign τ : ℤˣ) : ℤ) : MvPolynomial σ R)).totalDegree +
          (∏ i, M (τ i) i).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i : κ, (M (τ i) i).totalDegree := by
        gcongr
        · rw [← map_intCast (MvPolynomial.C : R →+* MvPolynomial σ R), MvPolynomial.totalDegree_C]
        · exact MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ 0 + ∑ _i : κ, 1 := by gcongr with i; exact h _ _
    _ = Fintype.card κ := by simp

variable {K : Type*} [Field K] {ι m n : Type*} [Fintype ι]

/-- The generic blow-up matrix `Σᵢ Aᵢ ⊗ Xᵢ`, whose blow-up coefficients `Xᵢ(a, b)` are independent indeterminates
indexed by `(i, a, b)`. -/
noncomputable def genericBlowupMatrix (A : ι → Matrix m n K) (d : ℕ) :
    Matrix (m × Fin d) (n × Fin d) (MvPolynomial (ι × Fin d × Fin d) K) :=
  ∑ i, (A i).map MvPolynomial.C ⊗ₖ Matrix.of (fun a b => MvPolynomial.X (i, a, b))

/-- Entries of the generic blow-up matrix. -/
theorem genericBlowupMatrix_apply (A : ι → Matrix m n K) (d : ℕ) (p : m × Fin d) (q : n × Fin d) :
    genericBlowupMatrix A d p q = ∑ i, MvPolynomial.C (A i p.1 q.1) * MvPolynomial.X (i, p.2, q.2) := by
  simp [genericBlowupMatrix, Matrix.sum_apply]

/-- Entries of the blow-up matrix `Σᵢ Aᵢ ⊗ Xᵢ`. -/
private theorem blowupMatrix_apply' (A : ι → Matrix m n K) {d : ℕ} (X : ι → Matrix (Fin d) (Fin d) K) (p : m × Fin d)
    (q : n × Fin d) : blowupMatrix A X p q = ∑ i, A i p.1 q.1 * X i p.2 q.2 := by
  simp [blowupMatrix, Matrix.sum_apply]

/-- Evaluating the generic blow-up matrix at `x` gives the blow-up matrix with coefficients `Xᵢ(a, b) = x (i, a, b)`. -/
theorem map_eval_genericBlowupMatrix (A : ι → Matrix m n K) {d : ℕ} (x : ι × Fin d × Fin d → K) :
    (genericBlowupMatrix A d).map (MvPolynomial.eval x) =
      blowupMatrix A (fun i => Matrix.of fun a b => x (i, a, b)) := by
  ext p q
  simp [genericBlowupMatrix_apply, blowupMatrix_apply']

/-- Every entry of the generic blow-up matrix is a linear form. -/
theorem totalDegree_genericBlowupMatrix_le (A : ι → Matrix m n K) (d : ℕ) (p : m × Fin d) (q : n × Fin d) :
    (genericBlowupMatrix A d p q).totalDegree ≤ 1 := by
  rw [genericBlowupMatrix_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  calc (MvPolynomial.C (A i p.1 q.1) * MvPolynomial.X (i, p.2, q.2)).totalDegree
      ≤ (MvPolynomial.C (A i p.1 q.1) : MvPolynomial (ι × Fin d × Fin d) K).totalDegree +
          (MvPolynomial.X (i, p.2, q.2) : MvPolynomial (ι × Fin d × Fin d) K).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]

/-- **[FSG23] Theorem 6.7, Schwartz–Zippel step.** For every choice of blow-up coefficients `X`, there are natural
coefficients `X'`, all at most `R = rank (Σᵢ Aᵢ ⊗ Xᵢ)`, with `rank (Σᵢ Aᵢ ⊗ X'ᵢ) ≥ R`. Applied to an `X` of maximal
rank in the blow-up, it gives a maximal-rank point with entries in `{0, …, R}`. -/
theorem exists_small_blowupMatrix_rank [Fintype m] [Fintype n] [CharZero K] (A : ι → Matrix m n K) {d : ℕ}
    (X : ι → Matrix (Fin d) (Fin d) K) :
    ∃ X' : ι → Matrix (Fin d) (Fin d) ℕ, (∀ i a b, X' i a b ≤ (blowupMatrix A X).rank) ∧
      (blowupMatrix A X).rank ≤ (blowupMatrix A (fun i => (X' i).map (Nat.cast : ℕ → K))).rank := by
  classical
  set R := (blowupMatrix A X).rank with hR
  obtain ⟨f, g, hfg⟩ := exists_submatrix_det_ne_zero (blowupMatrix A X)
  set P : MvPolynomial (ι × Fin d × Fin d) K := ((genericBlowupMatrix A d).submatrix f g).det with hP
  have heval : ∀ x : ι × Fin d × Fin d → K, MvPolynomial.eval x P =
      ((blowupMatrix A (fun i => Matrix.of fun a b => x (i, a, b))).submatrix f g).det := by
    intro x
    rw [hP, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, map_eval_genericBlowupMatrix]
  have hP0 : P ≠ 0 := by
    intro h0
    apply hfg
    have h1 := heval (fun p => X p.1 p.2.1 p.2.2)
    rw [h0, map_zero] at h1
    exact h1.symm
  have hdeg : P.totalDegree ≤ R := by
    have h1 := totalDegree_det_le_card ((genericBlowupMatrix A d).submatrix f g)
      (fun i j => totalDegree_genericBlowupMatrix_le A d _ _)
    rwa [Fintype.card_fin] at h1
  set S : Finset K := (Finset.range (R + 1)).image (Nat.cast : ℕ → K) with hS
  have hScard : S.card = R + 1 := by
    rw [hS, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hx : ∃ x : ι × Fin d × Fin d → K, (∀ p, x p ∈ S) ∧ MvPolynomial.eval x P ≠ 0 := by
    by_contra hcon
    refine hP0 (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => S) (fun p => ?_)
      fun x hx => Classical.byContradiction fun hne => hcon ⟨x, hx, hne⟩)
    rw [hScard]
    exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree P p).trans hdeg)
  obtain ⟨x, hxS, hxP⟩ := hx
  have hk : ∀ p, ∃ k : ℕ, k ≤ R ∧ (k : K) = x p := by
    intro p
    obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp (hxS p)
    exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), hkx⟩
  choose k hkR hkx using hk
  refine ⟨fun i => Matrix.of fun a b => k (i, a, b), fun i a b => hkR _, ?_⟩
  have hX' : (fun i => (Matrix.of fun a b => k (i, a, b)).map (Nat.cast : ℕ → K)) =
      fun i => Matrix.of fun a b => x (i, a, b) := by
    funext i
    ext a b
    simp [hkx]
  rw [hX']
  exact le_rank_of_submatrix_det_ne_zero _ f g (by rw [← heval]; exact hxP)

end Generic

end ShortestVectorLIP.ShrunkSubspace
