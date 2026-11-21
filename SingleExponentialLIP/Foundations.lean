import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Foundations: lattice isometries in integral bases

This module fixes the objects of the paper's Eq. (1). A positive definite rational Gram matrix
`G ∈ ℚⁿˣⁿ` describes the lattice `L_G = (ℤⁿ, ⟨x, y⟩_G = xᵀ G y)`. In integral bases the lattice
isometries from `L_G` to `L_{G'}` are

`Iso(G, G') = {U ∈ GLₙ(ℤ) : Uᵀ G' U = G}`, and `Aut(G) = Iso(G, G)`.

The two matrices may have different sizes. An isometry is then a rectangular integer matrix with a
two-sided integral inverse; no such matrix exists between different sizes (`isoMatrices_eq_empty`),
which is the rank test in line 1 of the paper's Algorithm 1.1.

## Main definitions

* `SingleExponentialLIP.isoMatrices`: the isometry set `Iso(G, G')` of Eq. (1).
* `SingleExponentialLIP.aut`: the automorphism group `Aut(G) ≤ GLₙ(ℤ)`.

## Main results

* `SingleExponentialLIP.isoMatrices_eq_image_aut`: a nonempty isometry set is the coset
  `U Aut(G)` of any one of its elements, as stated after Eq. (1) of the paper.
* `SingleExponentialLIP.isoMatrices_eq_empty`: lattices of different ranks are not isometric.
-/

namespace SingleExponentialLIP

open Matrix

variable {n n' : ℕ}

/-- The rational image of an integer matrix. -/
abbrev ratMat {m k : ℕ} (U : Matrix (Fin m) (Fin k) ℤ) : Matrix (Fin m) (Fin k) ℚ :=
  U.map (Int.cast : ℤ → ℚ)

theorem ratMat_mul {m k l : ℕ} (U : Matrix (Fin m) (Fin k) ℤ) (V : Matrix (Fin k) (Fin l) ℤ) :
    ratMat (U * V) = ratMat U * ratMat V :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

theorem ratMat_one {m : ℕ} : ratMat (1 : Matrix (Fin m) (Fin m) ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem ratMat_transpose {m k : ℕ} (U : Matrix (Fin m) (Fin k) ℤ) :
    ratMat Uᵀ = (ratMat U)ᵀ :=
  Matrix.transpose_map

/-- `Iso(G, G')` of the paper's Eq. (1): integer matrices `U` with a two-sided integral inverse
and `Uᵀ G' U = G`. Column `j` of `U` holds the coordinates, in the basis of `L_{G'}`, of the
image of the `j`-th basis vector of `L_G`. -/
def isoMatrices (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    Set (Matrix (Fin n') (Fin n) ℤ) :=
  {U | (∃ V : Matrix (Fin n) (Fin n') ℤ, V * U = 1 ∧ U * V = 1) ∧
    (ratMat U)ᵀ * G' * ratMat U = G}

/-- `Aut(G) = Iso(G, G)` as a subgroup of `GLₙ(ℤ)`. -/
def aut (G : Matrix (Fin n) (Fin n) ℚ) : Subgroup (GL (Fin n) ℤ) where
  carrier := {g | (ratMat g.1)ᵀ * G * ratMat g.1 = G}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Units.val_mul, ratMat_mul, Matrix.transpose_mul] at ha hb ⊢
    calc (ratMat b.1)ᵀ * (ratMat a.1)ᵀ * G * (ratMat a.1 * ratMat b.1)
        = (ratMat b.1)ᵀ * ((ratMat a.1)ᵀ * G * ratMat a.1) * ratMat b.1 := by
          simp only [Matrix.mul_assoc]
      _ = G := by rw [ha, hb]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have hinv : ratMat a⁻¹.1 * ratMat a.1 = 1 := by
      rw [← ratMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, ratMat_one]
    have hinvT : (ratMat a.1)ᵀ * (ratMat a⁻¹.1)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
    calc (ratMat a⁻¹.1)ᵀ * G * ratMat a⁻¹.1
        = (ratMat a⁻¹.1)ᵀ * ((ratMat a.1)ᵀ * G * ratMat a.1) * ratMat a⁻¹.1 := by rw [ha]
      _ = ((ratMat a⁻¹.1)ᵀ * (ratMat a.1)ᵀ) * G * (ratMat a.1 * ratMat a⁻¹.1) := by
          simp only [Matrix.mul_assoc]
      _ = G := by
          have h1 : (ratMat a⁻¹.1)ᵀ * (ratMat a.1)ᵀ = 1 := by
            rw [← Matrix.transpose_mul, ← ratMat_mul, ← Units.val_mul, mul_inv_cancel,
              Units.val_one, ratMat_one, Matrix.transpose_one]
          have h2 : ratMat a.1 * ratMat a⁻¹.1 = 1 := by
            rw [← ratMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, ratMat_one]
          rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

theorem mem_aut_iff (G : Matrix (Fin n) (Fin n) ℚ) (g : GL (Fin n) ℤ) :
    g ∈ aut G ↔ (ratMat g.1)ᵀ * G * ratMat g.1 = G := Iff.rfl

/-- An element of `Iso(G, G')` followed by an automorphism of `G` is again in `Iso(G, G')`. -/
theorem mul_mem_isoMatrices {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {U : Matrix (Fin n') (Fin n) ℤ} (hU : U ∈ isoMatrices G G') {g : GL (Fin n) ℤ}
    (hg : g ∈ aut G) : U * g.1 ∈ isoMatrices G G' := by
  obtain ⟨⟨V, hVU, hUV⟩, hG⟩ := hU
  refine ⟨⟨g⁻¹.1 * V, ?_, ?_⟩, ?_⟩
  · calc g⁻¹.1 * V * (U * g.1) = g⁻¹.1 * (V * U) * g.1 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVU, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  · calc U * g.1 * (g⁻¹.1 * V) = U * (g.1 * g⁻¹.1) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one, hUV]
  · rw [mem_aut_iff] at hg
    rw [ratMat_mul, Matrix.transpose_mul]
    calc (ratMat g.1)ᵀ * (ratMat U)ᵀ * G' * (ratMat U * ratMat g.1)
        = (ratMat g.1)ᵀ * ((ratMat U)ᵀ * G' * ratMat U) * ratMat g.1 := by
          simp only [Matrix.mul_assoc]
      _ = G := by rw [hG, hg]

/-- **Isometry sets are cosets** (paper, after Eq. (1)). If `U ∈ Iso(G, G')` then
`Iso(G, G') = U Aut(G)`: the map `V ↦ U⁻¹ V` identifies the isometries with the source
automorphisms. -/
theorem isoMatrices_eq_image_aut {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {U : Matrix (Fin n') (Fin n) ℤ}
    (hU : U ∈ isoMatrices G G') :
    isoMatrices G G' = (fun g : GL (Fin n) ℤ => U * g.1) '' (aut G) := by
  ext W
  constructor
  · intro hW
    obtain ⟨⟨V, hVU, hUV⟩, hG⟩ := hU
    obtain ⟨⟨V', hV'W, hWV'⟩, hG'⟩ := hW
    -- `g = V W` is an automorphism of `G` with inverse `V' U`.
    let g : GL (Fin n) ℤ :=
      ⟨V * W, V' * U, by
        calc V * W * (V' * U) = V * (W * V') * U := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hWV', Matrix.mul_one, hVU],
       by
        calc V' * U * (V * W) = V' * (U * V) * W := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hUV, Matrix.mul_one, hV'W]⟩
    refine ⟨g, ?_, ?_⟩
    · -- `ratMat U * ratMat V = 1`, so `G' = (ratMat V)ᵀ G (ratMat V)`.
      have hUVq : ratMat U * ratMat V = 1 := by rw [← ratMat_mul, hUV, ratMat_one]
      have hG'' : G' = (ratMat V)ᵀ * G * ratMat V := by
        rw [← hG]
        calc G' = (ratMat U * ratMat V)ᵀ * G' * (ratMat U * ratMat V) := by
              rw [hUVq, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
          _ = (ratMat V)ᵀ * ((ratMat U)ᵀ * G' * ratMat U) * ratMat V := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      show (ratMat (V * W))ᵀ * G * ratMat (V * W) = G
      rw [ratMat_mul, Matrix.transpose_mul]
      calc (ratMat W)ᵀ * (ratMat V)ᵀ * G * (ratMat V * ratMat W)
          = (ratMat W)ᵀ * ((ratMat V)ᵀ * G * ratMat V) * ratMat W := by
            simp only [Matrix.mul_assoc]
        _ = G := by rw [← hG'', hG']
    · show U * (V * W) = W
      rw [← Matrix.mul_assoc, hUV, Matrix.one_mul]
  · rintro ⟨g, hg, rfl⟩
    exact mul_mem_isoMatrices hU hg

/-- Integer matrices with a two-sided inverse are square. -/
theorem eq_of_mul_eq_one {U : Matrix (Fin n') (Fin n) ℤ} {V : Matrix (Fin n) (Fin n') ℤ}
    (hVU : V * U = 1) (hUV : U * V = 1) : n = n' := by
  have h1 : (ratMat V * ratMat U).rank = n := by
    rw [← ratMat_mul, hVU, ratMat_one, Matrix.rank_one, Fintype.card_fin]
  have h2 : (ratMat U * ratMat V).rank = n' := by
    rw [← ratMat_mul, hUV, ratMat_one, Matrix.rank_one, Fintype.card_fin]
  have h3 := Matrix.rank_mul_le_right (ratMat V) (ratMat U)
  have h4 := Matrix.rank_mul_le_left (ratMat U) (ratMat V)
  have h5 : (ratMat U).rank ≤ n' := by simpa using Matrix.rank_le_card_height (ratMat U)
  have h6 : (ratMat U).rank ≤ n := by simpa using Matrix.rank_le_card_width (ratMat U)
  omega

/-- Lattices of different ranks are not isometric (line 1 of Algorithm 1.1). -/
theorem isoMatrices_eq_empty {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    (h : n ≠ n') : isoMatrices G G' = ∅ := by
  ext U
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨V, hVU, hUV⟩, -⟩
  exact h (eq_of_mul_eq_one hVU hUV)

end SingleExponentialLIP
