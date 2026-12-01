import ShortestVectorLIP.WordRAM.FactorLLL82.Alg33
import ShortestVectorLIP.WordRAM.FactorLLL82.SqfPrep

/-!
# Closed forms of the costs of algorithms (3.1) and (3.3) of [LLL82] on the word RAM

The instruction and cell bounds of the word-RAM programs of algorithms (3.1) and (3.3)
(`Alg31W.time S`, `Alg33PrepW.time S`, `Alg33W.time S`, and the cells) and of the second step of
algorithm (3.5) (`SqfPrepW`) and its first step (`SqfDecompW`) are explicit compositions of the
bounds of their callees, evaluated at the uniform size bound `S` (`FacBound`). This file bounds
each of them by a single monomial `A (S + 1)^d` with explicit numerals: monotonicity of the powers
of `S + 1` and the closed forms of the callees (`*.time_le_poly`, `FacBounds.*`). No numbered
statement of the paper is proved here.

## Main results

* `alg31_time_le`: `Alg31W.time S ≤ 2^35 (S + 1)^9` (dominated by the reduction, `LLLIntW`);
* `alg33_time_le`: `Alg33W.time S ≤ 2^37 (S + 1)^10` (at most `S + 1` calls of (3.1));
* `sqfPrep_time_le`, `sqfDecomp_time_le`, and the cells.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open ShortestVectorLIP.Factoring

namespace FacClosed

/-- `(S + 1)^a ≤ (S + 1)^b` for `a ≤ b`. -/
theorem pow_le {S a b : ℕ} (h : a ≤ b) : (S + 1) ^ a ≤ (S + 1) ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- `(c S + 1)^d ≤ c^d (S + 1)^d` for `c ≥ 1`. -/
theorem mul_pow_le {S c d : ℕ} (hc : 1 ≤ c) : (c * S + 1) ^ d ≤ c ^ d * (S + 1) ^ d := by
  calc (c * S + 1) ^ d ≤ (c * (S + 1)) ^ d := Nat.pow_le_pow_left (by nlinarith) d
    _ = c ^ d * (S + 1) ^ d := mul_pow c (S + 1) d

/-- `1 ≤ (S + 1)^d`. -/
theorem one_le_pow' {S d : ℕ} : 1 ≤ (S + 1) ^ d := Nat.one_le_pow _ _ (by omega)

/-- `S + 1 = (S + 1)^1`. -/
theorem pow_one' (S : ℕ) : S + 1 = (S + 1) ^ 1 := (pow_one _).symm

/-- **The linear dependence of the tests on `KQ`**: `Test217W.time m n Kb KF KQ =
Test217W.time m n Kb KF 0 + 6 (m + 1) KQ`. -/
theorem test217_time_KQ (m n Kb KF KQ : ℕ) :
    Test217W.time m n Kb KF KQ = Test217W.time m n Kb KF 0 + 6 * (m + 1) * KQ := by
  simp only [Test217W.time, Test217W.stepTime, NatCmp.time]
  ring

/-- **The cost of algorithm (3.1)**: `Alg31W.time S ≤ 2^35 (S + 1)^9`. -/
theorem alg31_time_le (S : ℕ) : Alg31W.time S ≤ 2 ^ 35 * (S + 1) ^ 9 := by
  unfold Alg31W.time
  have h1 := LatBasisW.time_le_poly (le_refl S)
  have h2 : (3 * S + 1) ^ 9 ≤ 3 ^ 9 * (S + 1) ^ 9 := mul_pow_le (by norm_num)
  have h3 := test217_time_KQ S S S (2 * S) (2 * S * S + 1)
  have h4 := Test217W.time_le_poly (P := 2 * S) (show S ≤ 2 * S by omega)
    (show S ≤ 2 * S by omega) (show S ≤ 2 * S by omega) le_rfl (show 0 ≤ 2 * S by omega)
  have h5 : (2 * S + 1) ^ 5 ≤ 2 ^ 5 * (S + 1) ^ 5 := mul_pow_le (by norm_num)
  have h6 : 6 * (S + 1) * (2 * S * S + 1) ≤ 12 * (S + 1) ^ 3 := by
    have : 2 * S * S + 1 ≤ 2 * (S + 1) ^ 2 := by nlinarith
    calc 6 * (S + 1) * (2 * S * S + 1) ≤ 6 * (S + 1) * (2 * (S + 1) ^ 2) :=
          Nat.mul_le_mul_left _ this
      _ = 12 * (S + 1) ^ 3 := by ring
  have h7 := FirstRowsW.time_le_poly (le_refl S) (le_refl S)
  have h8 := FacBounds.gcdPrim_time_le (le_refl S) (le_refl S) (le_refl S)
  have p2 := pow_le (S := S) (show 2 ≤ 9 by norm_num)
  have p3 := pow_le (S := S) (show 3 ≤ 9 by norm_num)
  have p5 := pow_le (S := S) (show 5 ≤ 9 by norm_num)
  have p6 := pow_le (S := S) (show 6 ≤ 9 by norm_num)
  have p0 := one_le_pow' (S := S) (d := 9)
  omega

/-- **The cells of algorithm (3.1)**: `Alg31W.alloc S ≤ 2^27 (S + 1)^8`. -/
theorem alg31_alloc_le (S : ℕ) : Alg31W.alloc S ≤ 2 ^ 27 * (S + 1) ^ 8 := by
  unfold Alg31W.alloc
  have h1 := LatBasisW.alloc_le_poly (le_refl S)
  have h2 : (3 * S + 1) ^ 8 ≤ 3 ^ 8 * (S + 1) ^ 8 := mul_pow_le (by norm_num)
  have h4 := Test217W.alloc_le_poly (P := 2 * S) (show S ≤ 2 * S by omega)
    (show S ≤ 2 * S by omega) (show S ≤ 2 * S by omega) le_rfl
  have h5 : (2 * S + 1) ^ 4 ≤ 2 ^ 4 * (S + 1) ^ 4 := mul_pow_le (by norm_num)
  have h7 := FirstRowsW.alloc_le_poly (le_refl S) (le_refl S)
  have h8 := FacBounds.gcdPrim_alloc_le (le_refl S) (le_refl S) (le_refl S)
  have p2 := pow_le (S := S) (show 2 ≤ 8 by norm_num)
  have p4 := pow_le (S := S) (show 4 ≤ 8 by norm_num)
  have p6 := pow_le (S := S) (show 6 ≤ 8 by norm_num)
  have p0 := one_le_pow' (S := S) (d := 8)
  omega

/-- **The cost of the preparation of (3.3)**: `Alg33PrepW.time S ≤ 2^18 (S + 1)^7`. -/
theorem alg33prep_time_le (S : ℕ) : Alg33PrepW.time S ≤ 2 ^ 18 * (S + 1) ^ 7 := by
  unfold Alg33PrepW.time
  have h5 : (2 * S + 1) ^ 4 ≤ 2 ^ 4 * (S + 1) ^ 4 := mul_pow_le (by norm_num)
  have p3 := pow_le (S := S) (show 3 ≤ 7 by norm_num)
  have p4 := pow_le (S := S) (show 4 ≤ 7 by norm_num)
  have p1 := pow_le (S := S) (show 1 ≤ 7 by norm_num)
  have e1 := pow_one' S
  have p0 := one_le_pow' (S := S) (d := 7)
  omega

/-- **The cells of the preparation of (3.3)**: `Alg33PrepW.alloc S ≤ 2^13 (S + 1)^6`. -/
theorem alg33prep_alloc_le (S : ℕ) : Alg33PrepW.alloc S ≤ 2 ^ 13 * (S + 1) ^ 6 := by
  unfold Alg33PrepW.alloc
  have h5 : (2 * S + 1) ^ 4 ≤ 2 ^ 4 * (S + 1) ^ 4 := mul_pow_le (by norm_num)
  have h6 : (2 * S + 1) ^ 3 ≤ 2 ^ 3 * (S + 1) ^ 3 := mul_pow_le (by norm_num)
  have h7 : 4 * S * S ≤ 4 * (S + 1) ^ 2 := by nlinarith
  have p2 := pow_le (S := S) (show 2 ≤ 6 by norm_num)
  have p3 := pow_le (S := S) (show 3 ≤ 6 by norm_num)
  have p4 := pow_le (S := S) (show 4 ≤ 6 by norm_num)
  have p5 := pow_le (S := S) (show 5 ≤ 6 by norm_num)
  have p1 := pow_le (S := S) (show 1 ≤ 6 by norm_num)
  have e1 := pow_one' S
  have p0 := one_le_pow' (S := S) (d := 6)
  omega

/-- **The cost of algorithm (3.3)**: `Alg33W.time S ≤ 2^36 (S + 1)^10`. -/
theorem alg33_time_le (S : ℕ) : Alg33W.time S ≤ 2 ^ 36 * (S + 1) ^ 10 := by
  unfold Alg33W.time
  have h1 := alg33prep_time_le S
  have h2 := alg31_time_le S
  have h3 : (S + 1) * (Alg31W.time S + 30) ≤ (2 ^ 35 + 30) * (S + 1) ^ 10 := by
    have : Alg31W.time S + 30 ≤ (2 ^ 35 + 30) * (S + 1) ^ 9 := by
      have := one_le_pow' (S := S) (d := 9); nlinarith
    calc (S + 1) * (Alg31W.time S + 30) ≤ (S + 1) * ((2 ^ 35 + 30) * (S + 1) ^ 9) :=
          Nat.mul_le_mul_left _ this
      _ = (2 ^ 35 + 30) * (S + 1) ^ 10 := by ring
  have h4 := FacBounds.trimZ_time_le (le_refl S)
  have p7 := pow_le (S := S) (show 7 ≤ 10 by norm_num)
  have p1 := pow_le (S := S) (show 1 ≤ 10 by norm_num)
  have e1 := pow_one' S
  have p0 := one_le_pow' (S := S) (d := 10)
  omega

/-- **The cells of algorithm (3.3)**: `Alg33W.alloc S ≤ 2^28 (S + 1)^9`. -/
theorem alg33_alloc_le (S : ℕ) : Alg33W.alloc S ≤ 2 ^ 28 * (S + 1) ^ 9 := by
  unfold Alg33W.alloc
  have h1 := alg33prep_alloc_le S
  have h3 : (S + 1) * Alg31W.alloc S ≤ 2 ^ 27 * (S + 1) ^ 9 := by
    calc (S + 1) * Alg31W.alloc S ≤ (S + 1) * (2 ^ 27 * (S + 1) ^ 8) :=
          Nat.mul_le_mul_left _ (alg31_alloc_le S)
      _ = 2 ^ 27 * (S + 1) ^ 9 := by ring
  have p6 := pow_le (S := S) (show 6 ≤ 9 by norm_num)
  have p0 := one_le_pow' (S := S) (d := 9)
  omega

/-- `S + 300 ≤ 300 (S + 1)`. -/
theorem add_300_le (S : ℕ) : S + 300 ≤ 300 * (S + 1) := by omega

/-- `8 (S + 1)² + 1 ≤ 9 (S + 1)²`. -/
theorem kd_succ_le (S : ℕ) : 8 * (S + 1) ^ 2 + 1 ≤ 9 * (S + 1) ^ 2 := by
  have := one_le_pow' (S := S) (d := 2); omega

/-- **The cost of the second step of (3.5)**: `SqfPrepW.time S ≤ 2^33 (S + 1)^10`. -/
theorem sqfPrep_time_le (S : ℕ) : SqfPrepW.time S ≤ 2 ^ 33 * (S + 1) ^ 10 := by
  unfold SqfPrepW.time
  have hKd := kd_succ_le S
  have h1 := FacBounds.discr_time_le (S := 8 * (S + 1) ^ 2) (by nlinarith) (by nlinarith)
    le_rfl
  have h1' : (8 * (S + 1) ^ 2 + 1) ^ 5 ≤ (9 * (S + 1) ^ 2) ^ 5 := Nat.pow_le_pow_left hKd 5
  have h1'' : (9 * (S + 1) ^ 2) ^ 5 = 9 ^ 5 * (S + 1) ^ 10 := by ring
  have h2 : (S + 300) ^ 3 ≤ 300 ^ 3 * (S + 1) ^ 3 := by
    calc (S + 300) ^ 3 ≤ (300 * (S + 1)) ^ 3 := Nat.pow_le_pow_left (add_300_le S) 3
      _ = 300 ^ 3 * (S + 1) ^ 3 := mul_pow _ _ _
  have h3 := FacBounds.toZMod_time_le (le_refl S) (le_refl S)
  have h4 : 1100 * S ^ 2 * (S + 1) ^ 5 ≤ 1100 * (S + 1) ^ 7 := by
    have : S ^ 2 ≤ (S + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 1100 * S ^ 2 * (S + 1) ^ 5 ≤ 1100 * (S + 1) ^ 2 * (S + 1) ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
      _ = 1100 * (S + 1) ^ 7 := by ring
  have p3 := pow_le (S := S) (show 3 ≤ 10 by norm_num)
  have p7 := pow_le (S := S) (show 7 ≤ 10 by norm_num)
  have p0 := one_le_pow' (S := S) (d := 10)
  omega

/-- **The cells of the second step of (3.5)**: `SqfPrepW.alloc S ≤ 2^27 (S + 1)^10`. -/
theorem sqfPrep_alloc_le (S : ℕ) : SqfPrepW.alloc S ≤ 2 ^ 27 * (S + 1) ^ 10 := by
  unfold SqfPrepW.alloc
  have hKd := kd_succ_le S
  have h1 := FacBounds.discr_alloc_le (S := 8 * (S + 1) ^ 2) (by nlinarith) (by nlinarith)
    le_rfl
  have h1' : (8 * (S + 1) ^ 2 + 1) ^ 5 ≤ (9 * (S + 1) ^ 2) ^ 5 := Nat.pow_le_pow_left hKd 5
  have h1'' : (9 * (S + 1) ^ 2) ^ 5 = 9 ^ 5 * (S + 1) ^ 10 := by ring
  have h2 : (S + 300) ^ 2 ≤ 300 ^ 2 * (S + 1) ^ 2 := by
    calc (S + 300) ^ 2 ≤ (300 * (S + 1)) ^ 2 := Nat.pow_le_pow_left (add_300_le S) 2
      _ = 300 ^ 2 * (S + 1) ^ 2 := mul_pow _ _ _
  have h3 := FacBounds.toZMod_alloc_le (le_refl S) (le_refl S)
  have h4 : 200 * S * (S + 1) ^ 5 ≤ 200 * (S + 1) ^ 6 := by
    calc 200 * S * (S + 1) ^ 5 ≤ 200 * (S + 1) * (S + 1) ^ 5 :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 200 * (S + 1) ^ 6 := by ring
  have h5 : 4 * S * S ≤ 4 * (S + 1) ^ 2 := by nlinarith
  have p2 := pow_le (S := S) (show 2 ≤ 10 by norm_num)
  have p6 := pow_le (S := S) (show 6 ≤ 10 by norm_num)
  have p0 := one_le_pow' (S := S) (d := 10)
  omega

/-- **The cost of the first step of (3.5)**: `SqfDecompW.time n λ L ≤ 2^17 (S + 1)^6` under the
uniform size bound. -/
theorem sqfDecomp_time_le {n lam L S : ℕ} (hS : FacBound n lam L S) :
    SqfDecompW.time n lam L ≤ 2 ^ 17 * (S + 1) ^ 6 := by
  unfold SqfDecompW.time
  have hc := hS.c_le
  have hL := hS.L_le
  have hb := hS.bareiss_le
  have h1 := FacBounds.deriv_time_le (S := S) (show L ≤ S by omega)
    (show coeffBits n lam + 1 ≤ S by omega)
  have h2 := FacBounds.gcdPrim_time_le (S := S) (show 2 ≤ S by omega) (show L ≤ S by omega)
    (show bareissBits n lam ≤ S by omega)
  have h3 := FacBounds.divExact_time_le (S := S) (show L ≤ S by omega) (show L ≤ S by omega)
    (show coeffBits n lam + 1 ≤ S by omega) (show coeffBits n lam + 1 ≤ S by omega)
  have h4 := FacBounds.trimList_time_le (S := S) (show L ≤ S by omega)
  have p2 := pow_le (S := S) (show 2 ≤ 6 by norm_num)
  have p5 := pow_le (S := S) (show 5 ≤ 6 by norm_num)
  have p1 := pow_le (S := S) (show 1 ≤ 6 by norm_num)
  have e1 := pow_one' S
  have p0 := one_le_pow' (S := S) (d := 6)
  omega

/-- **The cells of the first step of (3.5)**: `SqfDecompW.alloc n λ L ≤ 2^13 (S + 1)^6`. -/
theorem sqfDecomp_alloc_le {n lam L S : ℕ} (hS : FacBound n lam L S) :
    SqfDecompW.alloc n lam L ≤ 2 ^ 13 * (S + 1) ^ 6 := by
  unfold SqfDecompW.alloc
  have hc := hS.c_le
  have hL := hS.L_le
  have hb := hS.bareiss_le
  have h1 := FacBounds.deriv_alloc_le (S := S) (show L ≤ S by omega)
    (show coeffBits n lam + 1 ≤ S by omega)
  have h2 := FacBounds.gcdPrim_alloc_le (S := S) (show 2 ≤ S by omega) (show L ≤ S by omega)
    (show bareissBits n lam ≤ S by omega)
  have h3 := FacBounds.divExact_alloc_le (S := S) (show L ≤ S by omega)
    (show coeffBits n lam + 1 ≤ S by omega) (show coeffBits n lam + 1 ≤ S by omega)
  have p2 := pow_le (S := S) (show 2 ≤ 6 by norm_num)
  have p5 := pow_le (S := S) (show 5 ≤ 6 by norm_num)
  have p1 := pow_le (S := S) (show 1 ≤ 6 by norm_num)
  have e1 := pow_one' S
  have p0 := one_le_pow' (S := S) (d := 6)
  omega

end FacClosed

end ShortestVectorLIP.WordRAM
