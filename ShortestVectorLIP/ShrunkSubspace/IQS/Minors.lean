import Mathlib
import ShortestVectorLIP.ShrunkSubspace.SmallCertificate

/-!
# Minors and rank: helper facts for [IQS17]/[IQS18]

Facts about nonzero minors used by the rank-increment step ([IQS18] Thm. 5.1, [IQS17] Algorithm 2) and by data
reduction ([IQS18] Lemma 2.1 = [IQS17] Lemma 5.3, [IQS17] Prop. 4.8). Everything is over fields.

* `exists_submatrix_det_ne_zero_of_le_rank`, `le_rank_iff_exists_submatrix_det_ne_zero`: `r ≤ rank B` iff `B` has a
  nonzero `r × r` minor. ([FSG23]-style statement of the existence of a nonsingular maximal minor is
  `exists_submatrix_det_ne_zero` in `SmallCertificate`.)
* `range_submatrix_cols_le`, `range_submatrix_cols_eq`: the columns of a nonsingular maximal minor span the image.
* `rank_map_le_rank_map`: specializing a matrix over a commutative ring along a ring homomorphism into a field does
  not increase the rank beyond the rank over a field into which the ring embeds. This is the inequality
  `rk(B) ≤ rk(A)` behind [IQS17] Prop. 4.8 and the data-reduction argument of [IQS17] Lemma 5.3.
* `rank_map_eq_of_injective`: the rank does not change under an injective ring homomorphism of fields.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module

section Minors

variable {K : Type*} [Field K] {m n : Type*} [Fintype n]

/-- A matrix of rank at least `r` has a nonzero `r × r` minor. -/
theorem exists_submatrix_det_ne_zero_of_le_rank [Fintype m] (B : Matrix m n K) {r : ℕ} (hr : r ≤ B.rank) :
    ∃ (f : Fin r → m) (g : Fin r → n), (B.submatrix f g).det ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_linearIndependent_cols_of_rank_eq B rfl
  set g' : Fin r → n := g ∘ Fin.castLE hr with hg'def
  have hg' : LinearIndependent K (fun k => B.col (g' k)) := hg.comp _ (Fin.castLE_injective hr)
  set C : Matrix m (Fin r) K := B.submatrix id g' with hC
  have hCcol : C.col = fun k => B.col (g' k) := rfl
  have hCrank : Cᵀ.rank = r := by
    rw [rank_transpose, rank_eq_finrank_span_cols, hCcol, finrank_span_eq_card hg', Fintype.card_fin]
  obtain ⟨f, hf⟩ := exists_linearIndependent_cols_of_rank_eq Cᵀ hCrank
  refine ⟨f, g', ?_⟩
  have hrow : LinearIndependent K (B.submatrix f g').row := hf
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hrow)).ne_zero

/-- `r ≤ rank B` iff `B` has a nonzero `r × r` minor. -/
theorem le_rank_iff_exists_submatrix_det_ne_zero [Fintype m] (B : Matrix m n K) (r : ℕ) :
    r ≤ B.rank ↔ ∃ (f : Fin r → m) (g : Fin r → n), (B.submatrix f g).det ≠ 0 :=
  ⟨exists_submatrix_det_ne_zero_of_le_rank B, fun ⟨f, g, h⟩ => le_rank_of_submatrix_det_ne_zero B f g h⟩

/-- The columns `J` of `B` span a subspace of the image of `B`. -/
theorem range_submatrix_cols_le {r : ℕ} (B : Matrix m n K) (J : Fin r → n) :
    LinearMap.range (B.submatrix id J).mulVecLin ≤ LinearMap.range B.mulVecLin := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun k => ⟨J k, rfl⟩)

/-- **The columns of a nonsingular maximal minor span the image.** If `B[I, J]` is nonsingular and `|J| = rank B`,
then the columns `J` of `B` span the image of `B`. -/
theorem range_submatrix_cols_eq [Fintype m] {r : ℕ} (B : Matrix m n K) (I : Fin r → m) (J : Fin r → n)
    (hS : (B.submatrix I J).det ≠ 0) (hr : r = B.rank) :
    LinearMap.range (B.submatrix id J).mulVecLin = LinearMap.range B.mulVecLin := by
  have hinj : Function.Injective (B.submatrix id J).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    exact Matrix.eq_zero_of_mulVec_eq_zero hS (funext fun l => congrFun hc (I l))
  apply Submodule.eq_of_le_of_finrank_eq (range_submatrix_cols_le B J)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hr]
  rfl

end Minors

section Specialization

variable {R : Type*} [CommRing R] {L₁ L₂ : Type*} [Field L₁] [Field L₂] {m n : Type*} [Fintype m] [Fintype n]

/-- **Specialization does not increase the rank.** For ring homomorphisms `ψ : R → L₁` and `φ : R → L₂` into fields
with `φ` injective, `rank (P.map ψ) ≤ rank (P.map φ)`: a nonzero minor of `P.map ψ` is the image under `ψ` of a
nonzero minor of `P`, whose image under `φ` is nonzero. -/
theorem rank_map_le_rank_map (P : Matrix m n R) (ψ : R →+* L₁) {φ : R →+* L₂} (hφ : Function.Injective φ) :
    (P.map ψ).rank ≤ (P.map φ).rank := by
  obtain ⟨f, g, h⟩ := exists_submatrix_det_ne_zero (P.map ψ)
  have h1 : ψ (P.submatrix f g).det ≠ 0 := by
    rw [RingHom.map_det]
    exact h
  have h2 : (P.submatrix f g).det ≠ 0 := fun h0 => h1 (by rw [h0, map_zero])
  have h3 : ((P.map φ).submatrix f g).det ≠ 0 := by
    have e : φ (P.submatrix f g).det = ((P.map φ).submatrix f g).det := RingHom.map_det _ _
    rw [← e]
    exact fun h0 => h2 (hφ (h0.trans (map_zero φ).symm))
  simpa using le_rank_of_submatrix_det_ne_zero (P.map φ) f g h3

/-- The rank is invariant under a ring homomorphism of fields (which is injective). -/
theorem rank_map_eq_of_injective {K L : Type*} [Field K] [Field L] (P : Matrix m n K) (φ : K →+* L) :
    (P.map φ).rank = P.rank := by
  have h1 := rank_map_le_rank_map P φ (φ := RingHom.id K) Function.injective_id
  have h2 := rank_map_le_rank_map P (RingHom.id K) (φ := φ) φ.injective
  rw [show P.map (RingHom.id K) = P from Matrix.map_id' P] at h1 h2
  exact le_antisymm h1 h2

end Specialization

end ShortestVectorLIP.ShrunkSubspace
