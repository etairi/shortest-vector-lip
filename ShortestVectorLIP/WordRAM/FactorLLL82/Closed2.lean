import ShortestVectorLIP.WordRAM.FactorLLL82.Factor35

/-!
# Closed forms of the costs of algorithm (3.5) of [LLL82] on the word RAM

The instruction and cell bounds of the word-RAM programs of the third step of algorithm (3.5)
(one pass, `Step35W`), of steps 2–3 (`FactorSqfW`) and of the whole algorithm (`Factor35W`) are
explicit compositions of the bounds of their callees, evaluated at the uniform size bound `S`
(`FacBound`). As in `FactorLLL82/Closed.lean`, this file bounds each of them by a single monomial
`A (S + 1)^d` with explicit numerals, from the closed forms of the callees (`FacClosed.*`,
`FacBounds.*`, `*.time_le_poly`) and the monotonicity of the powers of `S + 1`. No numbered
statement of the paper is proved here.

## Main results

* `step35_time_le`: `Step35W.time S ≤ 2^37 (S + 1)^10` (dominated by algorithm (3.3));
* `step35_alloc_le`: `Step35W.alloc S ≤ 2^29 (S + 1)^9`;
* `factorSqf_time_le`: `FactorSqfW.time S ≤ 2^38 (S + 1)^11` (at most `S` passes);
* `factorSqf_alloc_le`: `FactorSqfW.alloc S ≤ 2^30 (S + 1)^10`;
* `factor35_time_le`: `Factor35W.time S ≤ 2^39 (S + 1)^11`;
* `factor35_alloc_le`: `Factor35W.alloc S ≤ 2^31 (S + 1)^10`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open ShortestVectorLIP.Factoring

namespace FacClosed2

/-- **The cost of the filter of a pass**: `FilterDvdW.time S S S S ≤ 1554 (S + 1)^4`. -/
theorem filterDvd_time_le (S : ℕ) : FilterDvdW.time S S S S ≤ 1554 * (S + 1) ^ 4 := by
  unfold FilterDvdW.time
  have hd := FacBounds.dvdMonic_time_le (le_refl S) (le_refl S) (le_refl S)
  have p3 := FacClosed.one_le_pow' (S := S) (d := 3)
  have hm : S * (DvdMonicTestW.time S S S + 22) ≤ (S + 1) * (1542 * (S + 1) ^ 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have he : (S + 1) * (1542 * (S + 1) ^ 3) = 1542 * (S + 1) ^ 4 := by ring
  have p4 := FacClosed.one_le_pow' (S := S) (d := 4)
  omega

/-- **The cost of a pass of the third step of (3.5)**: `Step35W.time S ≤ 2^37 (S + 1)^10`. -/
theorem step35_time_le (S : ℕ) : Step35W.time S ≤ 2 ^ 37 * (S + 1) ^ 10 := by
  unfold Step35W.time
  have h1 := FacBounds.trimZ_time_le (le_refl S)
  have h2 := FacClosed.alg33_time_le S
  have h3 := ConsW.time_le_poly (le_refl S)
  have h4 := FacBounds.divExact_time_le (le_refl S) (le_refl S) (le_refl S) (le_refl S)
  have h5 := filterDvd_time_le S
  have e1 := FacClosed.pow_one' S
  have p1 := FacClosed.pow_le (S := S) (show 1 ≤ 10 by norm_num)
  have p4 := FacClosed.pow_le (S := S) (show 4 ≤ 10 by norm_num)
  have p5 := FacClosed.pow_le (S := S) (show 5 ≤ 10 by norm_num)
  have p0 := FacClosed.one_le_pow' (S := S) (d := 10)
  omega

/-- **The cells of a pass of the third step of (3.5)**: `Step35W.alloc S ≤ 2^29 (S + 1)^9`. -/
theorem step35_alloc_le (S : ℕ) : Step35W.alloc S ≤ 2 ^ 29 * (S + 1) ^ 9 := by
  unfold Step35W.alloc FilterDvdW.alloc
  have h1 := FacClosed.alg33_alloc_le S
  have h2 := FacBounds.divExact_alloc_le (le_refl S) (le_refl S) (le_refl S)
  have h3 := FacBounds.dvdMonic_alloc_le (le_refl S) (le_refl S) (le_refl S)
  have e1 := FacClosed.pow_one' S
  have p1 := FacClosed.pow_le (S := S) (show 1 ≤ 9 by norm_num)
  have p2 := FacClosed.pow_le (S := S) (show 2 ≤ 9 by norm_num)
  have p5 := FacClosed.pow_le (S := S) (show 5 ≤ 9 by norm_num)
  have p0 := FacClosed.one_le_pow' (S := S) (d := 9)
  omega

/-- **The cost of steps 2–3 of (3.5)**: `FactorSqfW.time S ≤ 2^38 (S + 1)^11`. -/
theorem factorSqf_time_le (S : ℕ) : FactorSqfW.time S ≤ 2 ^ 38 * (S + 1) ^ 11 := by
  unfold FactorSqfW.time
  have h1 := FacClosed.sqfPrep_time_le S
  have h2 := FacBounds.trimZ_time_le (le_refl S)
  have h3 : S * (Step35W.time S + 4) ≤ (2 ^ 37 + 4) * (S + 1) ^ 11 := by
    have hs := step35_time_le S
    have p0 := FacClosed.one_le_pow' (S := S) (d := 10)
    calc S * (Step35W.time S + 4) ≤ (S + 1) * ((2 ^ 37 + 4) * (S + 1) ^ 10) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = (2 ^ 37 + 4) * (S + 1) ^ 11 := by ring
  have e1 := FacClosed.pow_one' S
  have p1 := FacClosed.pow_le (S := S) (show 1 ≤ 11 by norm_num)
  have p10 := FacClosed.pow_le (S := S) (show 10 ≤ 11 by norm_num)
  have p0 := FacClosed.one_le_pow' (S := S) (d := 11)
  omega

/-- **The cells of steps 2–3 of (3.5)**: `FactorSqfW.alloc S ≤ 2^30 (S + 1)^10`. -/
theorem factorSqf_alloc_le (S : ℕ) : FactorSqfW.alloc S ≤ 2 ^ 30 * (S + 1) ^ 10 := by
  unfold FactorSqfW.alloc
  have h1 := FacClosed.sqfPrep_alloc_le S
  have h2 : S * Step35W.alloc S ≤ 2 ^ 29 * (S + 1) ^ 10 := by
    calc S * Step35W.alloc S ≤ (S + 1) * (2 ^ 29 * (S + 1) ^ 9) :=
          Nat.mul_le_mul (by omega) (step35_alloc_le S)
      _ = 2 ^ 29 * (S + 1) ^ 10 := by ring
  have p0 := FacClosed.one_le_pow' (S := S) (d := 10)
  omega

/-- The digit bound `8 (S + 1)²` of the resultant in `Factor35W`: `S ≤ 8 (S + 1)²` and
`(8 (S + 1)² + 1)^5 ≤ 9^5 (S + 1)^10`. -/
theorem kd_facts (S : ℕ) :
    S ≤ 8 * (S + 1) ^ 2 ∧ (8 * (S + 1) ^ 2 + 1) ^ 5 ≤ 9 ^ 5 * (S + 1) ^ 10 := by
  refine ⟨by nlinarith, ?_⟩
  calc (8 * (S + 1) ^ 2 + 1) ^ 5 ≤ (9 * (S + 1) ^ 2) ^ 5 :=
        Nat.pow_le_pow_left (FacClosed.kd_succ_le S) 5
    _ = 9 ^ 5 * (S + 1) ^ 10 := by ring

/-- **The cost of algorithm (3.5)**: `Factor35W.time S ≤ 2^39 (S + 1)^11`. -/
theorem factor35_time_le (S : ℕ) : Factor35W.time S ≤ 2 ^ 39 * (S + 1) ^ 11 := by
  unfold Factor35W.time
  obtain ⟨hK, hK5⟩ := kd_facts S
  have h1 := FacBounds.discr_time_le (S := 8 * (S + 1) ^ 2) hK hK le_rfl
  have h1' : 23541 * (8 * (S + 1) ^ 2 + 1) ^ 5 ≤ 23541 * (9 ^ 5 * (S + 1) ^ 10) :=
    Nat.mul_le_mul_left _ hK5
  have h3 := factorSqf_time_le S
  have h4 := TrialDivW.time_le_poly (le_refl S) (le_refl S) (le_refl S)
  have h5 := AppendW.time_le_poly (le_refl S)
  have e1 := FacClosed.pow_one' S
  have p1 := FacClosed.pow_le (S := S) (show 1 ≤ 11 by norm_num)
  have p6 := FacClosed.pow_le (S := S) (show 6 ≤ 11 by norm_num)
  have p7 := FacClosed.pow_le (S := S) (show 7 ≤ 11 by norm_num)
  have p10 := FacClosed.pow_le (S := S) (show 10 ≤ 11 by norm_num)
  have p0 := FacClosed.one_le_pow' (S := S) (d := 11)
  omega

/-- **The cells of algorithm (3.5)**: `Factor35W.alloc S ≤ 2^31 (S + 1)^10`. -/
theorem factor35_alloc_le (S : ℕ) : Factor35W.alloc S ≤ 2 ^ 31 * (S + 1) ^ 10 := by
  unfold Factor35W.alloc
  obtain ⟨hK, hK5⟩ := kd_facts S
  have h1 := FacBounds.discr_alloc_le (S := 8 * (S + 1) ^ 2) hK hK le_rfl
  have h1' : 876 * (8 * (S + 1) ^ 2 + 1) ^ 5 ≤ 876 * (9 ^ 5 * (S + 1) ^ 10) :=
    Nat.mul_le_mul_left _ hK5
  have h3 := factorSqf_alloc_le S
  have h4 := TrialDivW.alloc_le_poly (le_refl S) (le_refl S) (le_refl S)
  have h5 := AppendW.alloc_le_poly (le_refl S)
  have e1 := FacClosed.pow_one' S
  have p1 := FacClosed.pow_le (S := S) (show 1 ≤ 10 by norm_num)
  have p6 := FacClosed.pow_le (S := S) (show 6 ≤ 10 by norm_num)
  have p7 := FacClosed.pow_le (S := S) (show 7 ≤ 10 by norm_num)
  have p0 := FacClosed.one_le_pow' (S := S) (d := 10)
  omega

end FacClosed2

end ShortestVectorLIP.WordRAM
