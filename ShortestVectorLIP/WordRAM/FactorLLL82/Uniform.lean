import ShortestVectorLIP.WordRAM.FactorLLL82.CompBounds
import ShortestVectorLIP.Algorithm.FactorLLL82

/-!
# A uniform size bound for the word-RAM factoring algorithm of [LLL82]

The word-RAM implementation of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82]
(`WordRAM/FactorLLL82/`) is costed through the explicit bounds of `Factoring/Calls.lean` and
`Factoring/Sizes.lean`: for the primitive input `f` with `n = deg f`, `λ = ⌊log₂ ‖f‖₁⌋` and
`L = |f|`, every recorded call satisfies `CallBound n λ L`, whose parameters are `coeffBits`,
`pBound`, `kBound`, `pkBits`, `bareissBits`, `lllBits`, `primeArgBits` of `n` and `λ`. This file
fixes one number `S` bounding all of them and `n`, `L` (`FacBound n λ L S`), in which the costs of
the programs are stated, and shows that `S = 1300 (s + 1)^3` works for an input list of size `s`
(`facBound_of_le`). No numbered statement of the paper is proved here.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open ShortestVectorLIP.Factoring Cslib.LinearAlgebra

/-- **The uniform size bound** of the word-RAM factoring algorithm for an input with `n = deg f`,
`λ = ⌊log₂ ‖f‖₁⌋` and `L = |f|`: `S` exceeds `n`, `L` and every size parameter of the bounds
`CallBound n λ L` of the recorded calls. -/
structure FacBound (n lam L S : ℕ) : Prop where
  /-- The degree. -/
  n_le : n + 2 ≤ S
  /-- The length of the input. -/
  L_le : L + 2 ≤ S
  /-- The bit length of the coefficients of divisors. -/
  c_le : coeffBits n lam + 2 ≤ S
  /-- The prime. -/
  p_le : pBound n lam + 1 ≤ S
  /-- The exponent of the Hensel lift. -/
  k_le : kBound n lam + 1 ≤ S
  /-- The bit length of `p^k`. -/
  pk_le : pkBits n lam + 2 ≤ S
  /-- The digit bound of the eliminations. -/
  bareiss_le : bareissBits n lam + 1 ≤ S
  /-- The bit length of the integers of the reductions. -/
  lll_le : lllBits n lam + 1 ≤ S
  /-- The bit length of the argument of `smallPrime`. -/
  prime_le : primeArgBits n lam + 2 ≤ S

namespace FacBound

variable {n lam L S : ℕ}

/-- `S ≥ 2`. -/
theorem two_le (h : FacBound n lam L S) : 2 ≤ S := by have := h.n_le; omega

/-- The bound is monotone in `S`. -/
theorem mono (h : FacBound n lam L S) {S' : ℕ} (hS : S ≤ S') : FacBound n lam L S' :=
  ⟨by have := h.n_le; omega, by have := h.L_le; omega, by have := h.c_le; omega,
    by have := h.p_le; omega, by have := h.k_le; omega, by have := h.pk_le; omega,
    by have := h.bareiss_le; omega, by have := h.lll_le; omega, by have := h.prime_le; omega⟩

end FacBound

/-! ### The digit bound of the resultant -/

/-- `⌊log₂ k!⌋ ≤ k²`. -/
theorem fac_log_factorial_le (k : ℕ) : Nat.log 2 k.factorial ≤ k * k := by
  have h1 : k.factorial ≤ 2 ^ (k * k) := by
    calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
      _ ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
      _ = 2 ^ (k * k) := by rw [← pow_mul]
  exact (Nat.log_mono_right h1).trans (le_of_eq (Nat.log_pow (by norm_num) _))

/-- **The digit bound of the elimination of the resultant**: for `n + 2 ≤ S`, `K ≤ S`, `L ≤ S`,
`⌊log₂ stageEntryBound (2n − 1) (2n − 1) (2^{K + ⌊log₂ L⌋ + 1})⌋ + 1 ≤ 8 (S + 1)²` (the hypothesis
`hKd` of `DiscrResAbsW.exec`). -/
theorem fac_discr_Kd_le {n K L S : ℕ} (hn : n + 2 ≤ S) (hK : K ≤ S) (hL : L ≤ S) :
    Nat.log 2 (stageEntryBound (n + (n - 1)) (n + (n - 1)) (2 ^ (K + (Nat.log 2 L + 1)))) + 1 ≤
      8 * (S + 1) ^ 2 := by
  unfold stageEntryBound
  set s := min (n + (n - 1)) (n + (n - 1)) + 1 with hs
  have hs2 : s ≤ 2 * S := by omega
  have hlogL : Nat.log 2 L ≤ S := (Nat.log_le_self 2 L).trans hL
  have hB : 2 ^ (K + (Nat.log 2 L + 1)) + 1 ≤ 2 ^ (2 * S + 2) := by
    have h1 : 2 ^ (K + (Nat.log 2 L + 1)) ≤ 2 ^ (2 * S + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (2 * S + 2) = 2 ^ (2 * S + 1) + 2 ^ (2 * S + 1) := by rw [pow_succ]; ring
    have h3 := Nat.one_le_two_pow (n := 2 * S + 1)
    omega
  have hprod : s.factorial * (2 ^ (K + (Nat.log 2 L + 1)) + 1) ^ s ≤
      2 ^ (s * s) * 2 ^ ((2 * S + 2) * s) := by
    refine Nat.mul_le_mul ?_ ?_
    · calc s.factorial ≤ s ^ s := Nat.factorial_le_pow s
        _ ≤ (2 ^ s) ^ s := Nat.pow_le_pow_left Nat.lt_two_pow_self.le s
        _ = 2 ^ (s * s) := by rw [← pow_mul]
    · calc (2 ^ (K + (Nat.log 2 L + 1)) + 1) ^ s ≤ (2 ^ (2 * S + 2)) ^ s :=
            Nat.pow_le_pow_left hB s
        _ = 2 ^ ((2 * S + 2) * s) := by rw [← pow_mul]
  rw [← pow_add] at hprod
  have hlog := (Nat.log_mono_right hprod).trans (le_of_eq (Nat.log_pow (by norm_num) _))
  have h4 : s * s + (2 * S + 2) * s ≤ 2 * S * (2 * S) + (2 * S + 2) * (2 * S) :=
    Nat.add_le_add (Nat.mul_le_mul hs2 hs2) (Nat.mul_le_mul_left _ hs2)
  have h5 : 2 * S * (2 * S) + (2 * S + 2) * (2 * S) + 1 ≤ 8 * (S + 1) ^ 2 := by ring_nf; omega
  omega

/-! ### The bound for an input of size `s` -/

/-- The uniform size bound for an input list of size `s`: `1300 (s + 1)^3`. -/
def facS (s : ℕ) : ℕ := 1300 * (s + 1) ^ 3

/-- **`facS s` is a uniform size bound** when `n`, `λ`, `L` are at most `s`. -/
theorem facBound_of_le {n lam L s : ℕ} (hn : n ≤ s) (hlam : lam ≤ s) (hL : L ≤ s) :
    FacBound n lam L (facS s) := by
  have hN : n + lam + 1 ≤ 2 * (s + 1) := by omega
  have hN2 : (n + lam + 1) ^ 2 ≤ 4 * (s + 1) ^ 2 := by
    calc (n + lam + 1) ^ 2 ≤ (2 * (s + 1)) ^ 2 := Nat.pow_le_pow_left hN 2
      _ = 4 * (s + 1) ^ 2 := by ring
  have hN3 : (n + lam + 1) ^ 3 ≤ 8 * (s + 1) ^ 3 := by
    calc (n + lam + 1) ^ 3 ≤ (2 * (s + 1)) ^ 3 := Nat.pow_le_pow_left hN 3
      _ = 8 * (s + 1) ^ 3 := by ring
  have h23 : (s + 1) ^ 2 ≤ (s + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h13 : s + 1 ≤ (s + 1) ^ 3 := by
    have := Nat.pow_le_pow_right (n := s + 1) (by omega) (show 1 ≤ 3 by norm_num)
    simpa using this
  have hc := coeffBits_le_add n lam
  have hp := pBound_le_sq n lam
  have hk := kBound_le_sq n lam
  have hpk := pkBits_le_sq n lam
  have hb := bareissBits_le_cube n lam
  have hl := lllBits_le_cube n lam
  have hpa := primeArgBits_le_sq n lam
  unfold facS
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

/-- Dividing every entry by `d` does not increase the `ℓ¹` norm. -/
theorem fac_normOne_map_div_le (d : ℤ) (l : List ℤ) :
    normOne (l.map (IntPolyW.divMapF 0 d)) ≤ normOne l := by
  unfold normOne
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ ih
    rw [IntPolyW.divMapF, ite_eq_right (by omega)]
    exact Int.natAbs_ediv_le_natAbs _ _

/-- The `ℓ¹` norm of the primitive part is at most that of the list. -/
theorem fac_normOne_primPartZ_le (l : List ℤ) : normOne (primPartZ l) ≤ normOne l := by
  rw [IntPolyW.primPartZ_eq_map]
  exact fac_normOne_map_div_le _ l

/-! ### From a bound in `S` to the cited bound -/

/-- `facS s + 1 ≤ 1301 (s + 1)^3`. -/
theorem facS_succ_le (s : ℕ) : facS s + 1 ≤ 1301 * (s + 1) ^ 3 := by
  unfold facS
  have := Nat.one_le_pow 3 (s + 1) (by omega)
  omega

/-- **A monomial bound in the uniform size bound gives the cited bound**: if `3 d ≤ c` and
`A · 1301^d ≤ c^c`, then `A (facS s + 1)^d ≤ (c (s + 1))^c`. -/
theorem fac_poly_le_cited {A d c s : ℕ} (hdc : 3 * d ≤ c) (hA : A * 1301 ^ d ≤ c ^ c) :
    A * (facS s + 1) ^ d ≤ citedPolyBound c s := by
  unfold citedPolyBound
  have h1 : (facS s + 1) ^ d ≤ 1301 ^ d * (s + 1) ^ (3 * d) := by
    calc (facS s + 1) ^ d ≤ (1301 * (s + 1) ^ 3) ^ d := Nat.pow_le_pow_left (facS_succ_le s) d
      _ = 1301 ^ d * (s + 1) ^ (3 * d) := by rw [mul_pow, ← pow_mul]
  have h2 : (s + 1) ^ (3 * d) ≤ (s + 1) ^ c := Nat.pow_le_pow_right (by omega) hdc
  calc A * (facS s + 1) ^ d ≤ A * (1301 ^ d * (s + 1) ^ (3 * d)) := Nat.mul_le_mul_left _ h1
    _ = A * 1301 ^ d * (s + 1) ^ (3 * d) := by ring
    _ ≤ c ^ c * (s + 1) ^ c := Nat.mul_le_mul hA h2
    _ = (c * (s + 1)) ^ c := by rw [mul_pow]

end ShortestVectorLIP.WordRAM
