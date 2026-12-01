import ShortestVectorLIP.WordRAM.IQS.CanonCyc
import ShortestVectorLIP.ShrunkSubspace.IQS.RoundUpBounds

/-!
# Canonical values for the word-RAM shrunk-subspace oracle, IV: the rank tests at grid points

Stage S5.0c of milestone M8 (the word-RAM implementation of `Algorithm.iqsShrunkSubspaceOracle`, which replaces the
cited result [FSG23] behind Lemma 7 of the paper): what the grid evaluations of the rank tests of [IQS17] Algorithm 1
need from the cyclotomic layer. The rank tests `iqsTest1`, `iqsTest2` (`IQS/RoundUpRank.lean`) evaluate the matrices
`iqsEv1 B d X c pt` and `iqsEv2 B d v c pt` over `ℚ(ζ_d)` at the grid points `pt = (a, b)`, `a, b` natural numbers
(`iqsGridPoint`), and compare `φ(d) s` with the rank over `ℚ` of their block regular representations. At a rational
point every product that these matrices form has a factor that is a rational multiple of a power of `ζ_d`
(`iqsGammaAt_cycOfRat`, `iqsCoordNumAt_cycOfRat`, Track B), so every entry is a rational combination of rows
`Z[s] = cycZetaPow d s`, `s < d`, of the table of the powers of `ζ_d` (`IQS/CanonCyc.lean`) and of their rotations
`cycRot`; no general product in `ℚ(ζ_d)` is needed. The closed forms below are equalities of Level-F values. This file
changes no Level-F definition and proves no numbered lemma of the paper.

## Main results

* `iqsGammaAt_cycOfRat_mod`: the entries of `Γ_q` at `(a, b)` are `0` or a rational multiple of `Z[(q₁ j) mod d]`.
* `iqsVal1_inl_cycOfRat`, `iqsVal1_inr_cycOfRat`, `iqsVal2_inl_cycOfRat`, `iqsVal2_inr`: the values of the codes.
* `iqsEv1_apply_cycOfRat`: an entry of the matrix of line 5 is a sum over the codes `j` of scaled rotations
  `(Bᵢ x₁ y₁ γ) • cycRot (iqsVal1 d X (c j) pt) ((q₁ x₂) mod d)`, for the codes with `x₂ = q₂ + y₂`.
* `iqsEv2_apply_eq`, `iqsFam2_apply`: an entry of the matrix of line 8 is a sum over the codes `j` of rational multiples
  `(Bᵢ ⊗ E_{jk})_{xy} • iqsVal2 d v (c j) pt` (at every point).

The rank test itself without the tabulation device `iqsTab` is `iqsRankTest_eq` of `IQS/FormsFReg.lean`; the block
regular representation of the evaluated matrix is given entry by entry by `blockRegRep_apply` (`IQS/CanonCyc.lean`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Matrix ShortestVectorLIP.ShrunkSubspace

section Plain

variable {d : ℕ}

/-- The entries of `A ⊗ G`. -/
theorem iqsKronAt_apply' {m n : Type} (A : Matrix m n ℚ) (G : Matrix (Fin d) (Fin d) (CycVec d))
    (x : m × Fin d) (y : n × Fin d) : iqsKronAt A G x y = A x.1 y.1 • G x.2 y.2 :=
  rfl

/-- The value of a candidate code of line 8 is the rational number itself. -/
theorem iqsVal2_inr {p : ℕ} (v : Fin p → Fin d × Fin d → ℚ) (s : ℚ) (pt : Fin 2 → CycVec d) :
    iqsVal2 d v (.inr s) pt = cycOfRat s :=
  rfl

/-- The entries of the family `Bᵢ ⊗ E_{jk}` of line 8: `Bᵢ[a₁, b₁]` where `(a₂, b₂) = (j, k)`, and `0` elsewhere. -/
theorem iqsFam2_apply {m n : Type} {p : ℕ} (B : Fin p → Matrix m n ℚ) (x : Fin (p * (d * d))) (a : m × Fin d)
    (b : n × Fin d) :
    iqsFam2 (d := d) B x a b =
      if (iqsIdx p d x).2.1 = a.2 ∧ (iqsIdx p d x).2.2 = b.2 then B (iqsIdx p d x).1 a.1 b.1 else 0 := by
  rw [iqsFam2, blowup, Matrix.kroneckerMap_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]

end Plain

section Eval

variable {d : ℕ} [NeZero d]

/-- **`Γ_q` at a rational point**, with the exponent of `ζ_d` reduced modulo `d`: the entry `(j, i)` is
`((b or 1) a^{q₁}) • Z[(q₁ j) mod d]` on the `q₂`-th cyclic diagonal `j = q₂ + i`, and `0` elsewhere. -/
theorem iqsGammaAt_cycOfRat_mod (a b : ℚ) (q : Fin d × Fin d) (j i : Fin d) :
    iqsGammaAt (cycOfRat a) (cycOfRat b) q j i = if j = q.2 + i then
      ((if (q.2 : ℕ) + i < d then 1 else b) * a ^ (q.1 : ℕ)) • cycZetaPow d (((q.1 : ℕ) * j) % d) else 0 := by
  rw [iqsGammaAt_cycOfRat, ← cycZetaPow_mod]

/-- **The value of a candidate code of line 5** at a rational point `(a, b)`: the rational number `d s a^{d−1} b`. -/
theorem iqsVal1_inr_cycOfRat {p : ℕ} (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (s : ℚ) {pt : Fin 2 → CycVec d}
    {a b : ℚ} (h0 : pt 0 = cycOfRat a) (h1 : pt 1 = cycOfRat b) :
    iqsVal1 d X (.inr s) pt = cycOfRat ((d : ℚ) * s * (a ^ (d - 1) * b)) := by
  simp only [iqsVal1, h0, h1, cycPow_cycOfRat, cycMul_cycOfRat_left, smul_cycOfRat]

/-- **The value of an input code of line 5** at a rational point `(a, b)`: for `(i, q) = iqsIdx j`, the cleared
coordinate `a^{d−1−q₁} Σ_{j'} ((b or 1) Xᵢ[j', j' − q₂]) • Z[((d − 1) q₁ j') mod d]`. -/
theorem iqsVal1_inl_cycOfRat {p : ℕ} (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (j : Fin (p * (d * d)))
    {pt : Fin 2 → CycVec d} {a b : ℚ} (h0 : pt 0 = cycOfRat a) (h1 : pt 1 = cycOfRat b) :
    iqsVal1 d X (.inl j) pt = a ^ (d - 1 - ((iqsIdx p d j).2.1 : ℕ)) • ∑ j' : Fin d,
      ((if ((iqsIdx p d j).2.2 : ℕ) ≤ j' then b else 1) * X (iqsIdx p d j).1 j' (j' - (iqsIdx p d j).2.2)) •
        cycZetaPow d (((d - 1) * (((iqsIdx p d j).2.1 : ℕ) * j')) % d) := by
  simp only [iqsVal1, h0, h1, iqsCoordNumAt_cycOfRat, ← cycZetaPow_mod]

/-- **An entry of the matrix of line 5 at a rational point** `(a, b)`: for the codes `j`, `(i, q) = iqsIdx j`, with
`x₂ = q₂ + y₂`, the rotation of the value `iqsVal1 d X (c j) pt` by `(q₁ x₂) mod d`, scaled by
`Bᵢ[x₁, y₁] (b or 1) a^{q₁}`. -/
theorem iqsEv1_apply_cycOfRat {m n : Type} {p : ℕ} (B : Fin p → Matrix m n ℚ)
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) {pt : Fin 2 → CycVec d}
    {a b : ℚ} (h0 : pt 0 = cycOfRat a) (h1 : pt 1 = cycOfRat b) (x : m × Fin d) (y : n × Fin d) :
    iqsEv1 B d X c pt x y = ∑ j, if x.2 = (iqsIdx p d j).2.2 + y.2 then
      (B (iqsIdx p d j).1 x.1 y.1 * ((if ((iqsIdx p d j).2.2 : ℕ) + y.2 < d then 1 else b) *
        a ^ ((iqsIdx p d j).2.1 : ℕ))) • cycRot (iqsVal1 d X (c j) pt) ((((iqsIdx p d j).2.1 : ℕ) * x.2) % d)
      else 0 := by
  rw [iqsEv1, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_apply, iqsKronAt_apply', h0, h1, iqsGammaAt_cycOfRat]
  by_cases hx : x.2 = (iqsIdx p d j).2.2 + y.2
  · rw [ite_eq_left hx, ite_eq_left hx, smul_smul, cycMul_smul_cycZetaPow]
  · rw [ite_eq_right hx, ite_eq_right hx, smul_zero, cycMul_zero_right]

/-- **The value of an input code of line 8** at a rational point `(a, b)`: for `(i, j, k) = iqsIdx x`, the sum over
`q` with `j = q₂ + k` of `(vᵢ q (b or 1) a^{q₁}) • Z[(q₁ j) mod d]`. -/
theorem iqsVal2_inl_cycOfRat {p : ℕ} (v : Fin p → Fin d × Fin d → ℚ) (x : Fin (p * (d * d)))
    {pt : Fin 2 → CycVec d} {a b : ℚ} (h0 : pt 0 = cycOfRat a) (h1 : pt 1 = cycOfRat b) :
    iqsVal2 d v (.inl x) pt = ∑ q : Fin d × Fin d, if (iqsIdx p d x).2.1 = q.2 + (iqsIdx p d x).2.2 then
      (v (iqsIdx p d x).1 q * ((if (q.2 : ℕ) + (iqsIdx p d x).2.2 < d then 1 else b) * a ^ (q.1 : ℕ))) •
        cycZetaPow d (((q.1 : ℕ) * (iqsIdx p d x).2.1) % d)
      else 0 := by
  simp only [iqsVal2]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [cycMul_cycOfRat_left, h0, h1, iqsGammaAt_cycOfRat_mod]
  by_cases hx : (iqsIdx p d x).2.1 = q.2 + (iqsIdx p d x).2.2
  · rw [ite_eq_left hx, ite_eq_left hx, smul_smul]
  · rw [ite_eq_right hx, ite_eq_right hx, smul_zero]

/-- **An entry of the matrix of line 8** (at any point): the sum over the codes `j` of the rational multiples
`(Bᵢ ⊗ E_{jk})[x, y] • iqsVal2 d v (c j) pt`. -/
theorem iqsEv2_apply_eq {m n : Type} {p : ℕ} (B : Fin p → Matrix m n ℚ) (v : Fin p → Fin d × Fin d → ℚ)
    (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) (pt : Fin 2 → CycVec d) (x : m × Fin d) (y : n × Fin d) :
    iqsEv2 B d v c pt x y = ∑ j, iqsFam2 (d := d) B j x y • iqsVal2 d v (c j) pt := by
  rw [iqsEv2, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_apply, Matrix.map_apply, cycMul_cycOfRat_right]

end Eval

end ShortestVectorLIP.WordRAM.IqsW
