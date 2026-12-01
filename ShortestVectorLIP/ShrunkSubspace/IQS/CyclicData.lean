import ShortestVectorLIP.ShrunkSubspace.IQS.Cyclotomic
import ShortestVectorLIP.ShrunkSubspace.IQS.CyclicAlgebra

/-!
# Computable data of the cyclic division algebra over `ℚ(ζ_d)` ([IQS17] Lemma 4.5, Algorithm 1)

Over `F' = ℚ(ζ_d) = ℚ[x]/Φ_d` (`Cyclotomic.lean`), the algorithm of [IQS17] Lemma 5.4 (Algorithm 1, lines 3–8)
computes with the explicit basis `Γ` of `M(d, F'(X, Y))` (`CyclicAlgebra.lean`) and with the coordinates of the input
in this basis, but tests ranks over `F'(X, Y)` only after specializing `Y` and `X` at points of a grid
([IQS17] Prop. 4.8). This file provides the computable pieces, with elements of `ℚ(ζ_d)` represented by their
coordinate vectors `CycVec d` in the power basis:

* `cycPow`: powers in `ℚ(ζ_d)` (`toCyc_cycPow`).
* `iqsGammaAt y₀ x₀ p`: the matrix `Γ_{ℓ,k}` at `(Y, X) = (y₀, x₀)` (`iqsGammaAt_map`: it is the evaluation of
  `iqsGammaMv`, the polynomial form of `Γ` over `F'[Y, X]`).
* `iqsCoordNumAt M y₀ x₀ p`: the cleared coordinate `d X Y^{d−1} c_{ℓ,k}(M)` of a matrix `M` over `ℚ(ζ_d)` at
  `(y₀, x₀)` (`toCyc_iqsCoordNumAt`: it is the evaluation of `iqsCoordNumMv`), using `ζ^{−1} = ζ^{d−1}`.

All definitions here are computable; the reading map `toCyc : CycVec d → ℚ(ζ_d)` and everything over `F'(X, Y)` are
only used in the statements.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Polynomial Module Matrix

variable {d : ℕ}

/-- Powers in `ℚ(ζ_d)` on coordinate vectors. -/
def cycPow (v : CycVec d) : ℕ → CycVec d
  | 0 => cycOfRat 1
  | n + 1 => cycMul (cycPow v n) v

/-- `cycPow` computes powers in `ℚ(ζ_d)`. -/
theorem toCyc_cycPow [NeZero d] (v : CycVec d) (n : ℕ) : toCyc (cycPow v n) = toCyc v ^ n := by
  induction n with
  | zero => rw [cycPow, toCyc_cycOfRat, map_one, pow_zero]
  | succ n ih => rw [cycPow, toCyc_cycMul, ih, pow_succ]

/-- `toCyc` commutes with finite sums. -/
theorem toCyc_sum [NeZero d] {ι : Type*} (s : Finset ι) (f : ι → CycVec d) :
    toCyc (∑ i ∈ s, f i) = ∑ i ∈ s, toCyc (f i) := by
  simp only [toCyc_eq_equivFun_symm, map_sum]

/-- `ζ^{−1} = ζ^{d−1}`. -/
theorem cycZeta_inv (d : ℕ) [NeZero d] : (cycZeta d)⁻¹ = cycZeta d ^ (d - 1) := by
  have h : cycZeta d * cycZeta d ^ (d - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d)), (isPrimitiveRoot_cycZeta d).pow_eq_one]
  exact inv_eq_of_mul_eq_one_right h

/-- **`Γ_{ℓ,k}` at a point** `(Y, X) = (y₀, x₀)` of `ℚ(ζ_d)²`, computably: the entry `(j, i)` is
`ζ^{ℓ j} y₀^ℓ` or `ζ^{ℓ j} y₀^ℓ x₀` on the `k`-th cyclic diagonal, and `0` elsewhere. -/
def iqsGammaAt (y₀ x₀ : CycVec d) (p : Fin d × Fin d) : Matrix (Fin d) (Fin d) (CycVec d) :=
  Matrix.of fun j i =>
    if j = p.2 + i then
      cycMul (cycMul (cycZetaPow d ((p.1 : ℕ) * j)) (cycPow y₀ p.1))
        (if (p.2 : ℕ) + i < d then cycOfRat 1 else x₀)
    else 0

/-- `iqsGammaAt` is the specialization of the polynomial matrix `iqsGammaMv` at `(Y, X) = (y₀, x₀)`. -/
theorem iqsGammaAt_map [NeZero d] (y₀ x₀ : CycVec d) (p : Fin d × Fin d) :
    (iqsGammaAt y₀ x₀ p).map toCyc =
      (iqsGammaMv (cycZeta d) d p).map (MvPolynomial.eval ![toCyc y₀, toCyc x₀]) := by
  ext j i
  simp only [Matrix.map_apply, iqsGammaAt, iqsGammaMv, Matrix.of_apply]
  split_ifs with h1 h2
  · rw [toCyc_cycMul, toCyc_cycMul, toCyc_cycZetaPow, toCyc_cycPow, toCyc_cycOfRat, map_one]
    simp
  · rw [toCyc_cycMul, toCyc_cycMul, toCyc_cycZetaPow, toCyc_cycPow]
    simp
  · rw [toCyc_zero, map_zero]

/-- **The cleared coordinates at a point**, computably: `d X Y^{d−1} c_{ℓ,k}(M)` at `(Y, X) = (y₀, x₀)` for a matrix
`M` over `ℚ(ζ_d)`, namely `y₀^{d−1−ℓ} Σ_j ζ^{(d−1) ℓ j} M_{j, j−k} x₀^{[k ≤ j]}`. -/
def iqsCoordNumAt (M : Matrix (Fin d) (Fin d) (CycVec d)) (y₀ x₀ : CycVec d) (p : Fin d × Fin d) : CycVec d :=
  cycMul (cycPow y₀ (d - 1 - (p.1 : ℕ)))
    (∑ j : Fin d, cycMul (cycMul (cycZetaPow d ((d - 1) * ((p.1 : ℕ) * j))) (M j (j - p.2)))
      (if (p.2 : ℕ) ≤ j then x₀ else cycOfRat 1))

/-- `iqsCoordNumAt` is the specialization of `iqsCoordNumMv` at `(Y, X) = (y₀, x₀)`. -/
theorem toCyc_iqsCoordNumAt [NeZero d] (M : Matrix (Fin d) (Fin d) (CycVec d)) (y₀ x₀ : CycVec d)
    (p : Fin d × Fin d) :
    toCyc (iqsCoordNumAt M y₀ x₀ p) =
      MvPolynomial.eval ![toCyc y₀, toCyc x₀] (iqsCoordNumMv (cycZeta d) (M.map toCyc) p) := by
  rw [iqsCoordNumAt, iqsCoordNumMv, toCyc_cycMul, toCyc_cycPow, toCyc_sum, map_mul, map_pow, map_sum]
  simp only [MvPolynomial.eval_X, Matrix.cons_val_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toCyc_cycMul, toCyc_cycMul, toCyc_cycZetaPow, map_mul, MvPolynomial.eval_C, Matrix.map_apply, cycZeta_inv,
    ← pow_mul]
  split_ifs
  · simp
  · rw [toCyc_cycOfRat, map_one, map_one]

end ShortestVectorLIP.ShrunkSubspace
