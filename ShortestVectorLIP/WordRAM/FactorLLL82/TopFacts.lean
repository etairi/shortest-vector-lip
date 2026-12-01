import ShortestVectorLIP.WordRAM.FactorLLL82.Uniform

/-!
# Level-F facts for the word-RAM [LLL82] oracle

The word-RAM program of the [LLL82] factoring oracle (`Algorithm.lll82Run`) tests `deg l = 0`,
takes the primitive part `f = primPartZ l`, runs algorithm (3.5) on `f` and normalizes and
deduplicates the factors. This file collects the facts about the sizes that its cost uses: for an
input list `l` of size `s = intListSize l` with `deg l ≠ 0`, the parameters `n = deg f`,
`λ = ⌊log₂ ‖f‖₁⌋`, `L = |f|` are at most `s`, so `facS s` is a uniform size bound
(`FacBound`); the entries of `l` are below `2^s`; the factors of `f` found by algorithm (3.5) are
at most `deg f` divisors of `f`; and `citedPolyBound` is monotone in the constant. No numbered
statement of the paper is proved here.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open ShortestVectorLIP.Factoring Polynomial

namespace FacTop

/-- **`citedPolyBound` is monotone in the constant.** -/
theorem citedPolyBound_le_of_le {c c' : ℕ} (h : c ≤ c') (s : ℕ) :
    citedPolyBound c s ≤ citedPolyBound c' s := by
  unfold citedPolyBound
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [pow_zero]
    rcases Nat.eq_zero_or_pos c' with rfl | hc'
    · simp
    · exact Nat.one_le_pow _ _ (Nat.mul_pos hc' (by omega))
  · calc (c * (s + 1)) ^ c ≤ (c' * (s + 1)) ^ c :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) c
      _ ≤ (c' * (s + 1)) ^ c' :=
          Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) h

/-- **The output size of the oracle** within `citedPolyBound c` for every `c ≥ 3`. -/
theorem run_size_le {c : ℕ} (hc : 3 ≤ c) (l : List ℤ) :
    intListListSize (Algorithm.lll82FactorOracle.run l) ≤ citedPolyBound c (intListSize l) :=
  (Algorithm.lll82FactorOracle_run_size l).trans (citedPolyBound_le_of_le hc _)

/-- The entries of `l` are below `2^s`, `s = intListSize l`. -/
theorem intListBound_size (l : List ℤ) : IntListBound l (intListSize l) := by
  intro a ha
  have h1 : a.natAbs < 2 ^ intBitSize a := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) a.natAbs
    unfold intBitSize
    omega
  have h2 : intBitSize a ≤ intListSize l := by
    unfold intListSize
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := intBitSize) ha)
    omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)

/-- `‖l‖₁ < 2^s`, `s = intListSize l`. -/
theorem normOne_lt (l : List ℤ) : normOne l < 2 ^ intListSize l := by
  have h1 := Algorithm.normOne_add_one_le_two_pow l
  have h2 : 2 ^ (l.map intBitSize).sum ≤ 2 ^ intListSize l :=
    Nat.pow_le_pow_right (by norm_num) (by unfold intListSize; omega)
  omega

/-- **The parameters of the primitive part are at most `s`**: for `deg l ≠ 0` and
`f = primPartZ l`, `deg f ≤ s`, `⌊log₂ ‖f‖₁⌋ ≤ s` and `|f| ≤ s`, `s = intListSize l`. -/
theorem params_le {l : List ℤ} :
    deg (primPartZ l) ≤ intListSize l ∧ Nat.log 2 (normOne (primPartZ l)) ≤ intListSize l ∧
      (primPartZ l).length ≤ intListSize l := by
  have hlen : (primPartZ l).length = l.length := length_primPartZ l
  have hls : l.length ≤ intListSize l := by unfold intListSize; omega
  refine ⟨?_, ?_, by omega⟩
  · have h1 := length_trim_le (primPartZ l)
    unfold deg
    omega
  · have h1 := fac_normOne_primPartZ_le l
    have h2 := normOne_lt l
    have h3 : normOne (primPartZ l) < 2 ^ intListSize l := lt_of_le_of_lt h1 h2
    rcases Nat.eq_zero_or_pos (normOne (primPartZ l)) with h0 | h0
    · rw [h0, Nat.log_zero_right]; omega
    · exact (Nat.log_lt_of_lt_pow h0.ne' h3).le

/-- **`facS s` is a uniform size bound for algorithm (3.5) on `primPartZ l`.** -/
theorem facBound_top (l : List ℤ) :
    FacBound (deg (primPartZ l)) (Nat.log 2 (normOne (primPartZ l))) (primPartZ l).length
      (facS (intListSize l)) := by
  obtain ⟨h1, h2, h3⟩ := params_le (l := l)
  exact facBound_of_le h1 h2 h3

/-- **The factors found by algorithm (3.5)** on a primitive `f` of positive degree: at most
`deg f` of them, each a divisor of `f` with at most `|f|` entries of at most `coeffBits` bits. -/
theorem factor35_sizes {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) :
    (factor35 f).length ≤ deg f ∧
      ∀ x ∈ factor35 f, toPoly x ∣ toPoly f ∧ x.length ≤ f.length ∧
        ∀ a ∈ x, Nat.log 2 a.natAbs ≤ coeffBits (deg f) (Nat.log 2 (normOne f)) := by
  have hf0 : toPoly f ≠ 0 := hf.ne_zero
  have hfs := factor35_spec hf hn
  refine ⟨?_, fun x hx => ?_⟩
  · have h := Algorithm.length_le_natDegree_of_prod hf0 hfs.2 fun x hx =>
      natDegree_pos_of_irreducible_dvd hf (hfs.1 x hx) (factor35_dvd hf hn hx)
    rw [deg_eq]
    exact h
  · have hxd := factor35_dvd hf hn hx
    refine ⟨hxd, ?_, sz_coeffBits hf0 hxd⟩
    have hnL : deg f + 1 ≤ f.length := deg_lt_length (fun h' => hf0 ((trim_eq_nil_iff f).1 h'))
    rw [factor35] at hx
    by_cases hR : discrResAbs f = 0
    · rw [ite_eq_left hR] at hx
      obtain ⟨hdec, hf₀prim, hdeg₀, -, hR₀, -, -, -⟩ := sqfDecomp_spec hf hn
      have hf₀f : toPoly (sqfDecomp f).1 ∣ toPoly f := Dvd.intro _ hdec.symm
      have hsd₁ : (sqfDecomp f).1 = trim (divExactZ f (gcdPrim [f, derivL f])) := by
        rw [sqfDecomp, ite_eq_left hR]
      have hlen₀ : (sqfDecomp f).1.length ≤ deg f + 1 := by
        rw [hsd₁]
        refine sz_length_trim_le hf0 ?_
        rw [← toPoly_trim, ← hsd₁]
        exact hf₀f
      have hmem : x ∈ factorSqf (sqfDecomp f).1 := by
        rcases List.mem_append.1 hx with hx | hx
        · exact hx
        · have hF : ∀ q ∈ factorSqf (sqfDecomp f).1, 0 < (toPoly q).natDegree := fun q hq =>
            natDegree_pos_of_irreducible_dvd hf₀prim ((factorSqf_spec hf₀prim hdeg₀ hR₀).1 q hq)
              (sz_factorSqf_mem hf₀prim hdeg₀ hR₀ q hq).1
          exact (trialDiv_spec hF _).2.1 x hx
      have := (sz_factorSqf_mem hf₀prim hdeg₀ hR₀ x hmem).2.1
      omega
    · rw [ite_eq_right hR] at hx
      exact (sz_factorSqf_mem hf hn hR x hx).2.1

end FacTop

end ShortestVectorLIP.WordRAM
