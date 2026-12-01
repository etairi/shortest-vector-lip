import ShortestVectorLIP.WordRAM.IQS.CycRepr
import ShortestVectorLIP.WordRAM.Factoring.IntPolyW5

/-!
# The cyclotomic polynomials on the word RAM, I: the bottom-up computation in the form of the program

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. The cyclotomic layer computes `Φ_e` for the divisors `e`
of `d` bottom-up, over `ℤ`, as `cycListZ e` (`IQS/CanonCyc.lean`): the exact quotient of `x^e − 1` by the product of
the `Φ_{e'}` over the proper divisors `e'` of `e`. This module states that computation in the form of the program and
bounds the lengths and the entries of all the lists it forms, which are the arguments of the costs of `MulZ` and
`DivExactZW`. It proves no numbered lemma of the paper.

* `cycPolyFold e k`: the product, as a left fold from `[1]` (`cycProdZ`), of the `Φ_{e'}` over the divisors `e' < k`
  of `e`; one step of the loop over `e'` multiplies by `Φ_{e'}` when `e % e' = 0` (`cycPolyFold_succ`), and
  `cycListZ e = divExactZ (cycXPowSubOneZ e) (cycPolyFold e e)` for `e ≠ 0` (`cycListZ_eq_fold`).
* Sizes: `|cycPolyFold e k| ≤ 1 + k e` (`length_cycPolyFold_le`); entries of `Φ_e` below `2 ^ (e + 1)`
  (`intListBound_cycListZ`, from `abs_coeff_cyclotomic_le`), of the partial products below `2 ^ (2 e + 1)`
  (`intListBound_cycPolyFold`: they divide `x^e − 1`, `toPoly_cycPolyFold_dvd`, so Mignotte's bound
  `Factoring.natAbs_coeff_le_of_dvd` applies), of `x^e − 1` below `2` (`intListBound_cycXPowSubOneZ`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Polynomial ShortestVectorLIP.ShrunkSubspace

/-- **The partial products of the bottom-up step**: the product (a left fold from `[1]`, as `cycProdZ`) of the `Φ_{e'}`
over the divisors `e' < k` of `e`. -/
def cycPolyFold (e k : ℕ) : List ℤ := (((List.range k).filter (· ∣ e)).map cycListZ).foldl Factoring.mul [1]

/-- The empty product. -/
theorem cycPolyFold_zero (e : ℕ) : cycPolyFold e 0 = [1] := rfl

/-- **One step of the loop over `e'`**: multiply by `Φ_{e'}` when `e' ∣ e`. -/
theorem cycPolyFold_succ (e k : ℕ) :
    cycPolyFold e (k + 1) = if k ∣ e then Factoring.mul (cycPolyFold e k) (cycListZ k) else cycPolyFold e k := by
  unfold cycPolyFold
  rw [List.range_succ, List.filter_append]
  by_cases h : k ∣ e
  · rw [ite_eq_left h, List.filter_singleton, decide_eq_true h, Bool.cond_true, List.map_append, List.foldl_append]
    rfl
  · rw [ite_eq_right h, List.filter_singleton, decide_eq_false h, Bool.cond_false, List.append_nil]

/-- **The bottom-up step in the form of the program**: `Φ_e` is the exact quotient of `x^e − 1` by the product of the
`Φ_{e'}` over the divisors `e' < e` of `e`. -/
theorem cycListZ_eq_fold {e : ℕ} (he : e ≠ 0) :
    cycListZ e = Factoring.divExactZ (cycXPowSubOneZ e) (cycPolyFold e e) :=
  cycListZ_eq he

/-- The partial product as a product of polynomials. -/
theorem toPoly_cycPolyFold (e k : ℕ) :
    Factoring.toPoly (cycPolyFold e k) = (((List.range k).filter (· ∣ e)).map fun e' => cyclotomic e' ℤ).prod := by
  rw [cycPolyFold, toPoly_foldl_mul, Factoring.toPoly_singleton, C_1, one_mul, List.map_map]
  congr 1
  exact List.map_congr_left fun e' _ => toPoly_cycListZ e'

/-- **The partial products divide `x^e − 1`.** -/
theorem toPoly_cycPolyFold_dvd {e k : ℕ} (hk : k ≤ e + 1) :
    Factoring.toPoly (cycPolyFold e k) ∣ X ^ e - 1 := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [pow_zero, sub_self]
    exact dvd_zero _
  rw [toPoly_cycPolyFold]
  have hsub : (((List.range k).filter (· ∣ e)).map fun e' => cyclotomic e' ℤ).Sublist
      (((List.range (e + 1)).filter (· ∣ e)).map fun e' => cyclotomic e' ℤ) :=
    ((List.range_sublist.2 hk).filter _).map _
  refine (hsub.prod_dvd_prod).trans (dvd_of_eq ?_)
  rw [← prod_cyclotomic_eq_X_pow_sub_one he ℤ, ← List.prod_toFinset _ (List.nodup_range.filter _)]
  congr 1
  ext e'
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.mem_divisors]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨h, he.ne'⟩
  · rintro ⟨h, -⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd he h), h⟩

/-- The entries of a list are its coefficients. -/
theorem natAbs_mem_le_of_coeff {l : List ℤ} {B : ℕ} (h : ∀ i, ((Factoring.toPoly l).coeff i).natAbs ≤ B) {x : ℤ}
    (hx : x ∈ l) : x.natAbs ≤ B := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i
  rwa [Factoring.coeff_toPoly, List.getD_eq_getElem _ _ hi] at this

/-- **The entries of `Φ_e`** are below `2 ^ (e + 1)` (`|coeff| ≤ 2 ^ φ(e)`). -/
theorem intListBound_cycListZ (e : ℕ) : IntListBound (cycListZ e) (e + 1) := by
  intro x hx
  have hb : ∀ i, ((Factoring.toPoly (cycListZ e)).coeff i).natAbs ≤ 2 ^ e := by
    intro i
    rw [toPoly_cycListZ]
    have h1 := abs_coeff_cyclotomic_le e i
    have h2 : (2 : ℤ) ^ e.totient ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (Nat.totient_le e)
    have h3 : (((cyclotomic e ℤ).coeff i).natAbs : ℤ) ≤ ((2 ^ e : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      push_cast
      exact h1.trans h2
    exact_mod_cast h3
  have := natAbs_mem_le_of_coeff hb hx
  calc x.natAbs ≤ 2 ^ e := this
    _ < 2 ^ (e + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **The entries of `x^e − 1`** are `−1`, `0` and `1`. -/
theorem intListBound_cycXPowSubOneZ (e : ℕ) : IntListBound (cycXPowSubOneZ e) 1 := by
  refine IntListBound.of_getD fun i _ => ?_
  rw [getD_cycXPowSubOneZ]
  split_ifs <;> simp

/-- The coefficients of `x^e − 1` are at most `1` in absolute value, for `e ≠ 0`. -/
theorem natAbs_coeff_X_pow_sub_one_le {e : ℕ} (he : e ≠ 0) (i : ℕ) :
    ((X ^ e - 1 : ℤ[X]).coeff i).natAbs ≤ 1 := by
  rw [coeff_sub, coeff_X_pow, coeff_one]
  split_ifs with h1 h2 <;> simp_all

/-- **The entries of the partial products** are below `2 ^ (2 e + 1)`: they divide `x^e − 1` (Mignotte's bound,
`|coeff| ≤ 2^e (e + 1)`). -/
theorem intListBound_cycPolyFold {e k : ℕ} (he : 0 < e) (hk : k ≤ e + 1) :
    IntListBound (cycPolyFold e k) (2 * e + 1) := by
  intro x hx
  have hf0 : (X ^ e - 1 : ℤ[X]) ≠ 0 := X_pow_sub_C_ne_zero he 1
  have hdvd := toPoly_cycPolyFold_dvd (e := e) hk
  have hdeg : (Factoring.toPoly (cycPolyFold e k)).natDegree ≤ e := by
    have := Polynomial.natDegree_le_of_dvd hdvd hf0
    rwa [← C_1, natDegree_X_pow_sub_C] at this
  have hfdeg : (X ^ e - 1 : ℤ[X]).natDegree = e := by rw [← C_1, natDegree_X_pow_sub_C]
  have hsum : ∑ i ∈ Finset.range ((X ^ e - 1 : ℤ[X]).natDegree + 1), ((X ^ e - 1 : ℤ[X]).coeff i).natAbs ≤
      e + 1 := by
    rw [hfdeg]
    calc ∑ i ∈ Finset.range (e + 1), ((X ^ e - 1 : ℤ[X]).coeff i).natAbs
        ≤ ∑ _i ∈ Finset.range (e + 1), 1 := Finset.sum_le_sum fun i _ => natAbs_coeff_X_pow_sub_one_le he.ne' i
      _ = e + 1 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hb : ∀ i, ((Factoring.toPoly (cycPolyFold e k)).coeff i).natAbs ≤ 2 ^ e * (e + 1) := by
    intro i
    refine (Factoring.natAbs_coeff_le_of_dvd hf0 hdvd i).trans ?_
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hdeg) hsum
  have h1 := natAbs_mem_le_of_coeff hb hx
  have h2 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
  calc x.natAbs ≤ 2 ^ e * (e + 1) := h1
    _ ≤ 2 ^ e * 2 ^ e := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (2 * e) := by rw [← pow_add, two_mul]
    _ < 2 ^ (2 * e + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **The lengths of the partial products**: `|cycPolyFold e k| ≤ 1 + k e` for `k ≤ e` (each factor `Φ_{e'}`,
`e' < e`, has `φ(e') + 1 ≤ e` entries). -/
theorem length_cycPolyFold_le {e : ℕ} : ∀ {k : ℕ}, k ≤ e → (cycPolyFold e k).length ≤ 1 + k * e
  | 0, _ => by rw [cycPolyFold_zero]; simp
  | k + 1, hk => by
    have ih := length_cycPolyFold_le (e := e) (k := k) (by omega)
    rw [cycPolyFold_succ]
    split_ifs
    · have h1 := Factoring.length_mul_le (cycPolyFold e k) (cycListZ k)
      have h2 : (cycListZ k).length ≤ e := by
        rw [length_cycListZ]
        have := Nat.totient_le k
        omega
      rw [Nat.succ_mul]
      omega
    · rw [Nat.succ_mul]
      omega

/-- The list `[1]` is an integer list with entries below `2`. -/
theorem intListBound_one_list : IntListBound [(1 : ℤ)] 1 := by
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  norm_num

end ShortestVectorLIP.WordRAM.IqsW
