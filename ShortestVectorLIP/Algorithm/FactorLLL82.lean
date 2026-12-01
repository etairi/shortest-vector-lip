import ShortestVectorLIP.Factoring.Correct
import ShortestVectorLIP.Algorithm.Oracles
import ShortestVectorLIP.WordRAM.OracleContracts

/-!
# The [LLL82] factoring oracle

The cited factoring algorithm [LLL82] enters the formalization as the oracle structure
`Algorithm.FactorOracle` (`Algorithm/Oracles.lean`): for a nonzero integer polynomial `f`
(coefficient list, lowest degree first), its distinct irreducible factors of positive degree, as
primitive integer polynomials, one from each class of associates. This module implements it with
the algorithm (3.5) of Lenstra–Lenstra–Lovász (`ShortestVectorLIP.Factoring`), whose correctness
is Theorem (3.6) (`Factoring.factor35_spec`).

## The function

`lll82Run l`: if `deg l = 0` (a constant, possibly zero) the list is empty. Otherwise the primitive
part `primPartZ l` is factored by algorithm (3.5) (`Factoring.factor35`), every factor is
normalized to positive leading coefficient without trailing zeros (`lll82Normalize`), and
duplicates are removed (`List.dedup`). Associated irreducible factors normalize to the same list
(`lll82Normalize_eq_of_associated`), so the list has exactly one entry per class of associates.

## Main results

* `toPolyZ_eq_toPoly`: `Algorithm.toPolyZ` and `Factoring.toPoly` agree by `rfl`.
* `lll82FactorOracle : FactorOracle`: the fields `factor` (each entry is primitive, irreducible,
  of positive degree and divides `f`) and `complete` (every irreducible factor of positive degree
  is associated to exactly one entry, `∃!`).
* `lll82Run_size`: the output-size bound required by the word-RAM contract
  `WordRAM.FactorCode.run_size`:
  `intListListSize (lll82Run l) ≤ citedPolyBound 3 (intListSize l)`. With `s = intListSize l`:
  there are at most `deg l ≤ s` factors, each with at most `deg l + 1 ≤ s` coefficients
  of absolute value at most `2^{deg l} ‖l‖₁` (Mignotte, `Factoring.natAbs_coeff_le_of_dvd`), and
  `‖l‖₁ < 2^s`; so each factor has size at most `s (2s + 1) + s`, and the total is at most
  `2s³ + 2s² + s ≤ (3(s + 1))³`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.Algorithm

open Polynomial

/-- `Algorithm.toPolyZ` is `Factoring.toPoly` on `List ℤ`, by definition. -/
theorem toPolyZ_eq_toPoly (l : List ℤ) : toPolyZ l = Factoring.toPoly l := rfl

/-! ### Normalized factors -/

/-- A factor normalized to positive leading coefficient and without trailing zeros. -/
def lll82Normalize (g : List ℤ) : List ℤ :=
  Factoring.trim (if Factoring.lead g < 0 then Factoring.neg g else g)

theorem toPoly_lll82Normalize (g : List ℤ) :
    Factoring.toPoly (lll82Normalize g) =
      if Factoring.lead g < 0 then -Factoring.toPoly g else Factoring.toPoly g := by
  rw [lll82Normalize, Factoring.toPoly_trim]
  split_ifs
  · exact Factoring.toPoly_neg g
  · rfl

/-- A normalized factor is associated to the factor. -/
theorem associated_lll82Normalize (g : List ℤ) :
    Associated (Factoring.toPoly g) (Factoring.toPoly (lll82Normalize g)) := by
  rw [toPoly_lll82Normalize]
  split_ifs
  · exact ⟨-1, by simp⟩
  · exact Associated.refl _

/-- The normalized factor of a nonzero polynomial has positive leading coefficient. -/
theorem leadingCoeff_lll82Normalize_pos {g : List ℤ} (hg : Factoring.toPoly g ≠ 0) :
    0 < (Factoring.toPoly (lll82Normalize g)).leadingCoeff := by
  have hl : Factoring.lead g = (Factoring.toPoly g).leadingCoeff := Factoring.lead_eq g
  have h0 : (Factoring.toPoly g).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg
  rw [toPoly_lll82Normalize]
  split_ifs with h
  · rw [leadingCoeff_neg]
    rw [hl] at h
    linarith
  · rw [hl] at h
    exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm h0)

/-- Lists without trailing zeros are determined by their polynomial: equal polynomials have equal
`trim`. -/
theorem trim_eq_of_toPoly_eq {a b : List ℤ} (h : Factoring.toPoly a = Factoring.toPoly b) :
    Factoring.trim a = Factoring.trim b := by
  have hlen : (Factoring.trim a).length = (Factoring.trim b).length := by
    rw [Factoring.length_trim, Factoring.length_trim, h]
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have e1 : (Factoring.trim a)[i] = (Factoring.toPoly a).coeff i := by
    rw [← Factoring.toPoly_trim a, Factoring.coeff_toPoly, List.getD_eq_getElem _ _ h1]
  have e2 : (Factoring.trim b)[i] = (Factoring.toPoly b).coeff i := by
    rw [← Factoring.toPoly_trim b, Factoring.coeff_toPoly, List.getD_eq_getElem _ _ h2]
  rw [e1, e2, h]

/-- **Associated nonzero polynomials have the same normalized list.** -/
theorem lll82Normalize_eq_of_associated {a b : List ℤ} (ha : Factoring.toPoly a ≠ 0)
    (hab : Associated (Factoring.toPoly a) (Factoring.toPoly b)) :
    lll82Normalize a = lll82Normalize b := by
  have hb : Factoring.toPoly b ≠ 0 := fun h0 => ha (by rw [← (hab.eq_zero_iff).2 h0])
  set A := Factoring.toPoly (lll82Normalize a) with hA
  set B := Factoring.toPoly (lll82Normalize b) with hB
  have hAB : Associated A B :=
    ((associated_lll82Normalize a).symm.trans hab).trans (associated_lll82Normalize b)
  have hpA := leadingCoeff_lll82Normalize_pos ha
  have hpB := leadingCoeff_lll82Normalize_pos hb
  have heq : B = A := by
    rcases Factoring.eq_or_eq_neg_of_associated hAB with h | h
    · exact h
    · exfalso
      rw [← hB, h, leadingCoeff_neg] at hpB
      linarith
  unfold lll82Normalize
  exact trim_eq_of_toPoly_eq (by
    rw [← Factoring.toPoly_trim, ← Factoring.toPoly_trim (if Factoring.lead b < 0 then _ else _)]
    exact heq.symm)

/-! ### The oracle -/

/-- **The function of the [LLL82] oracle**: `[]` for `deg l = 0`; otherwise the factors of the
primitive part by algorithm (3.5), normalized, without duplicates. -/
def lll82Run (l : List ℤ) : List (List ℤ) :=
  if Factoring.deg l = 0 then []
  else ((Factoring.factor35 (Factoring.primPartZ l)).map lll82Normalize).dedup

/-- For `deg l > 0`, the primitive part is primitive of the same degree, and divides `l`. -/
theorem primPartZ_facts {l : List ℤ} (hl : 0 < Factoring.deg l) :
    (Factoring.toPoly (Factoring.primPartZ l)).IsPrimitive ∧
      0 < Factoring.deg (Factoring.primPartZ l) ∧
      Factoring.toPoly (Factoring.primPartZ l) ∣ Factoring.toPoly l := by
  have hl0 : Factoring.toPoly l ≠ 0 := by
    intro h0
    rw [Factoring.deg_eq, h0, natDegree_zero] at hl
    exact lt_irrefl 0 hl
  obtain ⟨h1, h2, -⟩ := Factoring.primPartZ_spec hl0
  have hs : Factoring.primSign l ≠ 0 := Factoring.primSign_ne_zero hl0
  refine ⟨h2, ?_, ⟨C (Factoring.primSign l), by rw [h1, mul_comm]⟩⟩
  rw [Factoring.deg_eq] at hl ⊢
  rw [h1, natDegree_C_mul hs] at hl
  exact hl

theorem mem_lll82Run {l : List ℤ} (hl : 0 < Factoring.deg l) (g : List ℤ) :
    g ∈ lll82Run l ↔ ∃ x ∈ Factoring.factor35 (Factoring.primPartZ l), g = lll82Normalize x := by
  rw [lll82Run, ite_eq_right (by omega), List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- Each entry of `lll82Run l` is a normalized irreducible factor of `l` of positive degree. -/
theorem lll82Run_factor {l : List ℤ} {g : List ℤ} (hg : g ∈ lll82Run l) :
    0 < Factoring.deg l ∧ ∃ x ∈ Factoring.factor35 (Factoring.primPartZ l),
      g = lll82Normalize x ∧ Irreducible (Factoring.toPoly x) ∧
      Factoring.toPoly x ∣ Factoring.toPoly (Factoring.primPartZ l) := by
  have hl : 0 < Factoring.deg l := by
    by_contra h
    rw [lll82Run, ite_eq_left (by omega)] at hg
    exact List.not_mem_nil hg
  obtain ⟨hpp, hppdeg, -⟩ := primPartZ_facts hl
  obtain ⟨x, hx, rfl⟩ := (mem_lll82Run hl g).1 hg
  exact ⟨hl, x, hx, rfl, (Factoring.factor35_spec hpp hppdeg).1 x hx,
    Factoring.factor35_dvd hpp hppdeg hx⟩

/-- **The [LLL82] factoring oracle**, implemented by algorithm (3.5) of Lenstra–Lenstra–Lovász:
correctness is Theorem (3.6) (`Factoring.factor35_spec`). -/
def lll82FactorOracle : FactorOracle where
  run := lll82Run
  factor := by
    intro f _ g hg
    obtain ⟨hl, x, -, rfl, hxi, hxd⟩ := lll82Run_factor hg
    obtain ⟨hpp, -, hppd⟩ := primPartZ_facts hl
    rw [toPolyZ_eq_toPoly, toPolyZ_eq_toPoly]
    have hassoc := associated_lll82Normalize x
    have hirr : Irreducible (Factoring.toPoly (lll82Normalize x)) := hassoc.irreducible hxi
    have hdvd : Factoring.toPoly (lll82Normalize x) ∣ Factoring.toPoly f :=
      hassoc.symm.dvd.trans (hxd.trans hppd)
    have hdeg : 0 < (Factoring.toPoly (lll82Normalize x)).natDegree :=
      Factoring.natDegree_pos_of_irreducible_dvd hpp hirr (hassoc.symm.dvd.trans hxd)
    exact ⟨hirr.isPrimitive hdeg.ne', hirr, hdeg, hdvd⟩
  complete := by
    intro f hf h hirr hdeg hdvd
    rw [toPolyZ_eq_toPoly] at hf hdvd
    have hl : 0 < Factoring.deg f := by
      rw [Factoring.deg_eq]
      exact hdeg.trans_le (natDegree_le_of_dvd hdvd hf)
    obtain ⟨hpp, hppdeg, -⟩ := primPartZ_facts hl
    have hf0 : Factoring.toPoly f ≠ 0 := hf
    obtain ⟨-, -, -⟩ := Factoring.primPartZ_spec hf0
    -- `h` divides the primitive part
    have hhpp : h ∣ Factoring.toPoly (Factoring.primPartZ f) := by
      obtain ⟨h1, -, -⟩ := Factoring.primPartZ_spec hf0
      rw [h1] at hdvd
      rcases hirr.prime.dvd_or_dvd hdvd with h2 | h2
      · exfalso
        have hs : Factoring.primSign f ≠ 0 := Factoring.primSign_ne_zero hf0
        have := natDegree_le_of_dvd h2 (C_ne_zero.2 hs)
        rw [natDegree_C] at this
        omega
      · exact h2
    obtain ⟨x, hx, hhx⟩ := Factoring.factor35_complete hpp hppdeg hirr hhpp
    have hmem : lll82Normalize x ∈ lll82Run f := (mem_lll82Run hl _).2 ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 hmem
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · show Associated h (toPolyZ (lll82Run f)[i])
      rw [toPolyZ_eq_toPoly, hix]
      exact hhx.trans (associated_lll82Normalize x)
    · rintro ⟨j, hj⟩ hj'
      change Associated h (toPolyZ (lll82Run f)[j]) at hj'
      rw [toPolyZ_eq_toPoly] at hj'
      obtain ⟨-, y, -, hyj, hyi, -⟩ := lll82Run_factor (List.getElem_mem hj)
      -- `(lll82Run f)[j]` and `(lll82Run f)[i]` are normalizations of associated polynomials
      have hxy : Associated (Factoring.toPoly x) (Factoring.toPoly y) :=
        (hhx.symm.trans hj').trans (by rw [hyj]; exact (associated_lll82Normalize y).symm)
      have hx0 : Factoring.toPoly x ≠ 0 := by
        intro h0
        rw [h0] at hhx
        exact hirr.ne_zero (hhx.eq_zero_iff.2 rfl)
      have heq : (lll82Run f)[j] = (lll82Run f)[i] := by
        rw [hyj, hix, lll82Normalize_eq_of_associated hx0 hxy]
      have hnd : (lll82Run f).Nodup := by
        rw [lll82Run, ite_eq_right (by omega)]
        exact List.nodup_dedup _
      exact Fin.ext ((hnd.getElem_inj_iff).1 heq)

/-! ### The size of the output -/

/-- `‖l‖₁ + 1 ≤ 2^{Σ bit lengths}`. -/
theorem normOne_add_one_le_two_pow (l : List ℤ) :
    Factoring.normOne l + 1 ≤ 2 ^ (l.map WordRAM.intBitSize).sum := by
  induction l with
  | nil => simp [Factoring.normOne]
  | cons a l ih =>
    have ha : a.natAbs + 1 ≤ 2 ^ WordRAM.intBitSize a := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) a.natAbs
      unfold WordRAM.intBitSize
      omega
    have e : Factoring.normOne (a :: l) = a.natAbs + Factoring.normOne l := by
      simp [Factoring.normOne]
    rw [e, List.map_cons, List.sum_cons, pow_add]
    have h1 := Nat.mul_le_mul ha ih
    have h2 : a.natAbs + Factoring.normOne l + 1 ≤
        (a.natAbs + 1) * (Factoring.normOne l + 1) := by
      have h3 : (a.natAbs + 1) * (Factoring.normOne l + 1) =
          a.natAbs * Factoring.normOne l + (a.natAbs + Factoring.normOne l + 1) := by ring
      rw [h3]
      exact Nat.le_add_left _ _
    exact h2.trans h1

/-- The number of factors in a factorization `∏ F = ±f` into polynomials of positive degree is at
most `deg f`. -/
theorem length_le_natDegree_of_prod {F : List (List ℤ)} {f : ℤ[X]} (hf : f ≠ 0)
    (hprod : (F.map Factoring.toPoly).prod = f ∨ (F.map Factoring.toPoly).prod = -f)
    (hdeg : ∀ x ∈ F, 0 < (Factoring.toPoly x).natDegree) : F.length ≤ f.natDegree := by
  have key : ∀ G : List (List ℤ), (∀ x ∈ G, 0 < (Factoring.toPoly x).natDegree) →
      (G.map Factoring.toPoly).prod ≠ 0 →
      G.length ≤ ((G.map Factoring.toPoly).prod).natDegree := by
    intro G
    induction G with
    | nil => simp
    | cons x G ih =>
      intro hG hne
      simp only [List.map_cons, List.prod_cons] at hne ⊢
      have hx0 : Factoring.toPoly x ≠ 0 := left_ne_zero_of_mul hne
      have hG0 : (G.map Factoring.toPoly).prod ≠ 0 := right_ne_zero_of_mul hne
      rw [natDegree_mul hx0 hG0, List.length_cons]
      have h1 := hG x List.mem_cons_self
      have h2 := ih (fun y hy => hG y (List.mem_cons_of_mem _ hy)) hG0
      omega
  have hne : (F.map Factoring.toPoly).prod ≠ 0 := by
    rcases hprod with h | h <;> rw [h]
    · exact hf
    · exact neg_ne_zero.2 hf
  have := key F hdeg hne
  rcases hprod with h | h <;> rw [h] at this
  · exact this
  · rwa [natDegree_neg] at this

/-- **The output size of the [LLL82] oracle** (`WordRAM.FactorCode.run_size`):
`intListListSize (lll82Run l) ≤ citedPolyBound 3 (intListSize l)`. -/
theorem lll82Run_size (l : List ℤ) :
    WordRAM.intListListSize (lll82Run l) ≤ WordRAM.citedPolyBound 3 (WordRAM.intListSize l) := by
  set s := WordRAM.intListSize l with hs
  by_cases hl : Factoring.deg l = 0
  · rw [lll82Run, ite_eq_left hl]
    simp [WordRAM.intListListSize]
  have hl' : 0 < Factoring.deg l := by omega
  obtain ⟨hpp, hppdeg, hppd⟩ := primPartZ_facts hl'
  have hl0 : Factoring.toPoly l ≠ 0 := by
    intro h0
    rw [Factoring.deg_eq, h0, natDegree_zero] at hl'
    exact lt_irrefl 0 hl'
  set n := (Factoring.toPoly l).natDegree with hn
  have hnlen : n + 1 ≤ l.length := by
    have := Factoring.natDegree_toPoly_le l
    have hlen : 0 < l.length := by
      rcases l with _ | ⟨a, l⟩
      · simp at hl0
      · simp
    omega
  have hls : l.length ≤ s := by rw [hs, WordRAM.intListSize]; omega
  set S := Factoring.normOne l with hS
  have hSs : S + 1 ≤ 2 ^ s := by
    have := normOne_add_one_le_two_pow l
    have h2 : 2 ^ (l.map WordRAM.intBitSize).sum ≤ 2 ^ s :=
      Nat.pow_le_pow_right (by norm_num) (by rw [hs, WordRAM.intListSize]; omega)
    omega
  -- every coefficient of every output factor is at most `2^n S`
  have hcoeff : ∀ g ∈ lll82Run l, ∀ i, ((Factoring.toPoly g).coeff i).natAbs ≤ 2 ^ n * S := by
    intro g hg i
    obtain ⟨-, x, -, rfl, -, hxd⟩ := lll82Run_factor hg
    have hgd : Factoring.toPoly (lll82Normalize x) ∣ Factoring.toPoly l :=
      (associated_lll82Normalize x).symm.dvd.trans (hxd.trans hppd)
    refine (Factoring.natAbs_coeff_le_of_dvd hl0 hgd i).trans (Nat.mul_le_mul ?_ ?_)
    · exact Nat.pow_le_pow_right (by norm_num) (natDegree_le_of_dvd hgd hl0)
    · have := Factoring.sum_range_natAbs_getD_le_normOne l (n + 1)
      simpa [Factoring.coeff_toPoly] using this
  -- bit lengths of the coefficients
  have hbits : ∀ g ∈ lll82Run l, ∀ a ∈ g, WordRAM.intBitSize a ≤ 2 * s + 1 := by
    intro g hg a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    have h1 : (g[i]).natAbs ≤ 2 ^ n * S := by
      have := hcoeff g hg i
      rwa [Factoring.coeff_toPoly, List.getD_eq_getElem _ _ hi] at this
    have h2 : 2 ^ n * S < 2 ^ (2 * s) := by
      have h3 : 2 ^ n ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2 ^ n * S < 2 ^ n * 2 ^ s := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul_right _ h3
        _ = 2 ^ (2 * s) := by rw [← pow_add]; ring_nf
    unfold WordRAM.intBitSize
    by_cases h0 : (g[i]).natAbs = 0
    · rw [h0, Nat.log_zero_right]
      omega
    · have := Nat.log_lt_of_lt_pow h0 (h1.trans_lt h2)
      omega
  -- lengths of the factors
  have hlen : ∀ g ∈ lll82Run l, g.length ≤ s := by
    intro g hg
    obtain ⟨-, x, -, rfl, -, hxd⟩ := lll82Run_factor hg
    have hgd : Factoring.toPoly (lll82Normalize x) ∣ Factoring.toPoly l :=
      (associated_lll82Normalize x).symm.dvd.trans (hxd.trans hppd)
    have h1 := natDegree_le_of_dvd hgd hl0
    have h2 : (lll82Normalize x).length ≤ (Factoring.toPoly (lll82Normalize x)).natDegree + 1 := by
      have := Factoring.length_trim_le_deg_succ
        (if Factoring.lead x < 0 then Factoring.neg x else x)
      rw [Factoring.deg_eq, ← Factoring.toPoly_trim] at this
      exact this
    omega
  -- the number of factors
  have hnum : (lll82Run l).length ≤ s := by
    have h1 : (lll82Run l).length ≤ (Factoring.factor35 (Factoring.primPartZ l)).length := by
      rw [lll82Run, ite_eq_right hl]
      exact (List.dedup_sublist _).length_le.trans (by rw [List.length_map])
    have hfs := Factoring.factor35_spec hpp hppdeg
    have h2 := length_le_natDegree_of_prod hpp.ne_zero hfs.2 fun x hx =>
      Factoring.natDegree_pos_of_irreducible_dvd hpp (hfs.1 x hx)
        (Factoring.factor35_dvd hpp hppdeg hx)
    have h3 : (Factoring.toPoly (Factoring.primPartZ l)).natDegree ≤ n :=
      natDegree_le_of_dvd hppd hl0
    omega
  -- the size of each factor
  have hsize : ∀ g ∈ lll82Run l, WordRAM.intListSize g ≤ s * (2 * s + 2) := by
    intro g hg
    rw [WordRAM.intListSize]
    have h1 : (g.map WordRAM.intBitSize).sum ≤ g.length * (2 * s + 1) := by
      have := List.sum_le_length_nsmul (g.map WordRAM.intBitSize) (2 * s + 1) (by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
        exact hbits g hg a ha)
      rwa [List.length_map, smul_eq_mul] at this
    have h2 := hlen g hg
    have h3 : g.length * (2 * s + 1) ≤ s * (2 * s + 1) := Nat.mul_le_mul_right _ h2
    nlinarith
  rw [WordRAM.intListListSize, WordRAM.citedPolyBound]
  have h1 : ((lll82Run l).map WordRAM.intListSize).sum ≤
      (lll82Run l).length * (s * (2 * s + 2)) := by
    have := List.sum_le_length_nsmul ((lll82Run l).map WordRAM.intListSize) (s * (2 * s + 2)) (by
      intro b hb
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
      exact hsize g hg)
    rwa [List.length_map, smul_eq_mul] at this
  have h2 : (lll82Run l).length * (s * (2 * s + 2)) ≤ s * (s * (2 * s + 2)) :=
    Nat.mul_le_mul_right _ hnum
  have h3 : s + s * (s * (2 * s + 2)) ≤ (3 * (s + 1)) ^ 3 := by
    nlinarith [Nat.zero_le s, Nat.zero_le (s * s), Nat.zero_le (s * s * s)]
  have h4 := add_le_add hnum (h1.trans h2)
  exact h4.trans h3

/-- `lll82Run_size` for the oracle's `run`, in the form of `WordRAM.FactorCode.run_size` with
`c = 3`. -/
theorem lll82FactorOracle_run_size (l : List ℤ) :
    WordRAM.intListListSize (lll82FactorOracle.run l) ≤
      WordRAM.citedPolyBound 3 (WordRAM.intListSize l) :=
  lll82Run_size l

end ShortestVectorLIP.Algorithm
