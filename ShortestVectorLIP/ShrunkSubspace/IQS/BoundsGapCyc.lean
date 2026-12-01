import ShortestVectorLIP.ShrunkSubspace.IQS.RoundUpBounds
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsChainInc
import ShortestVectorLIP.WordRAM.Factoring.IntPolyW5

/-!
# Bit-length bounds for the word-RAM cyclotomic layer of the IQS oracle (stage S5.9a, part 4)

The word-RAM implementation of the regularity lemma (plan §3.6) does not compute in `ℚ(ζ_d)` the way Level F does
(`CycBounds` bounds Level F's `cycList`, `cycMul` and `cycReduce`). It computes (plan CV6):

* `Φ_e` for the divisors `e ∣ d` bottom-up as integer lists, `Φ_e = divExactZ (x^e − 1) (∏_{e' ∣ e, e' < e} Φ_{e'})`, the
  product by repeated `MulZ` and the quotient by `DivExactZW`;
* the table `Z[s] = cycZetaPow d s` of the powers of `ζ` by the recurrence `Z[s + 1]_i = Z[s]_{i−1} − Z[s]_{φ−1} c_i`,
  `c_i` the coefficients of `Φ_d`;
* the products with powers of `ζ` as rotations `cycMul v ζ^u = Σᵢ vᵢ Z[i + u]` (`RotW`; the block regular
  representation of the rank tests consists of such rotations), and the evaluation matrices of the rank tests as sums
  over the codes.

This file bounds the numbers these computations form that Level F does not (plan §7.3, item 2).

## Main results

* `abs_coeff_prod_cyclotomic_le`: the coefficients of `∏_{x ∈ S} Φ_x` are at most `2 ^ (Σ_{x ∈ S} φ(x))` in absolute value
  (all roots lie on the unit circle; this generalizes Track B's `abs_coeff_cyclotomic_le`); for `S` a set of divisors of
  `e`, at most `2 ^ e` (`abs_coeff_prod_cyclotomic_le_of_subset`, from `Σ_{x ∣ e} φ(x) = e`). So the partial products
  of the word-RAM computation of `Φ_e` do not grow with the depth of the divisor lattice.
* `intListBound_of_toPoly_eq_cyclotomic`, `intListBound_of_toPoly_eq_prod_cyclotomic`,
  `intListBound_of_toPoly_eq_X_pow_sub_one`: these bounds for the integer lists representing the polynomials
  (`IntListBound`, the size measure of `MulZ` and `DivExactZW`), and `cyc_divExact_iter_bound`: every intermediate
  quotient and remainder of `divExactZ (x^e − 1) g` after `t` steps has entries below `2 ^ (1 + t (e + 2))`
  (`IntPolyW.divExact_iter_bound`).
* `isIntLE_cycZetaStep`: the products `Z[s]_j c_k` and the differences of the ζ-table recurrence.
* `isFracLE_rotPartial`, `card_mul_le_cycMulFactor`: every partial sum `Σ_{i ∈ t} vᵢ Z[f i]_j` of a rotation has
  numerator at most `|t| N cycZetaBound d ≤ cycMulFactor d · N cycZetaBound d`, the bound of Track B's
  `isFracLE_cycRegRep`.
* `ratHeightLE_rotPartial_iqsEv1`, `ratHeightLE_rotPartial_iqsEv2`: the partial rotation sums forming the block regular
  representations of the rank tests of lines 5 and 8 of `roundUpRank` have height at most
  `2 ^ roundUpExp p d r a_B c_B a_X c_X`, the bound of Track B's `ratHeightLE_of_mem_roundUpRankCalls`;
  `isFracLE_iqsEv1_partial`, `isFracLE_iqsEv2_partial`, `isFracLE_iqsCoordNumAt_partial`, `isFracLE_iqsVal2_partial`:
  the partial sums over the codes, over the diagonals of the coordinate numerators and over the codes of line 8 have
  the bounds of the full sums.
* `exists_isFracLE_of_mem_iqsWindowStates`: the coefficients of every round of `iqsRegularize` are fractions whose
  `roundUpExp` is at most `iqsRegularizeExp`, so every bound above holds in every round with exponent
  `iqsRegularizeExp` (in the main loop: `BoundsGapRegularize`'s `iqsFirstRegExp`, `iqsNatRegExp`).
* `cycBits_le`: for `e ≤ (s + 1)²` and `t ≤ e + 1`, `1 + t (e + 2) ≤ 7 (s + 1)⁴`; with `cycZetaBound_le`,
  `cycMulFactor_le`, all numbers of the cyclotomic layer have bit length polynomial in `s` for `d ≤ (s + 1)²`.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Polynomial

/-! ### Products of cyclotomic polynomials -/

section CycProd

/-- **The coefficients of a product of cyclotomic polynomials**: `|coeff_k (∏_{x ∈ S} Φ_x)| ≤ 2 ^ (Σ_{x ∈ S} φ(x))`. Over
`ℂ` the product is `∏ (X − μ)` over the multiset of the primitive `x`-th roots of unity, `x ∈ S`, which have modulus
`1`, so its coefficients are elementary symmetric functions of `Σ φ(x)` numbers of modulus `1`. -/
theorem abs_coeff_prod_cyclotomic_le (S : Finset ℕ) (k : ℕ) :
    |(∏ x ∈ S, cyclotomic x ℤ).coeff k| ≤ 2 ^ (∑ x ∈ S, x.totient) := by
  set R : Multiset ℂ := S.val.bind fun x => (primitiveRoots x ℂ).val with hR
  have hnorm : ∀ μ ∈ R, ‖μ‖ = 1 := by
    intro μ hμ
    obtain ⟨x, -, hμx⟩ := Multiset.mem_bind.1 hμ
    have hμx' : μ ∈ primitiveRoots x ℂ := hμx
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp at hμx'
    · exact ((mem_primitiveRoots hx).1 hμx').norm'_eq_one hx.ne'
  have hcard : R.card = ∑ x ∈ S, x.totient := by
    rw [hR, Multiset.card_bind, Finset.sum_eq_multiset_sum]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    rw [Function.comp_apply, Finset.card_val]
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · exact (Complex.isPrimitiveRoot_exp x hx.ne').card_primitiveRoots
  have hprod : ∏ x ∈ S, cyclotomic x ℂ = (R.map fun μ => X - C μ).prod := by
    rw [hR, Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp x hx.ne'),
        Finset.prod_eq_multiset_prod]
  have hmap : (∏ x ∈ S, cyclotomic x ℤ).map (Int.castRingHom ℂ) = ∏ x ∈ S, cyclotomic x ℂ := by
    rw [Polynomial.map_prod]
    exact Finset.prod_congr rfl fun x _ => map_cyclotomic_int x ℂ
  have hc : (((∏ x ∈ S, cyclotomic x ℤ).coeff k : ℤ) : ℂ) = (R.map fun μ => X - C μ).prod.coeff k := by
    rw [← hprod, ← hmap, coeff_map, eq_intCast]
  have key : ‖(R.map fun μ => X - C μ).prod.coeff k‖ ≤ 2 ^ (∑ x ∈ S, x.totient) := by
    by_cases hk : k ≤ R.card
    · rw [Multiset.prod_X_sub_C_coeff R hk, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine (norm_esymm_le_choose R hnorm _).trans ?_
      rw [← hcard]
      exact_mod_cast Nat.choose_le_two_pow _ _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega), norm_zero]
      positivity
  rw [← hc, Complex.norm_intCast] at key
  exact_mod_cast key

/-- `Σ_{x ∈ S} φ(x) ≤ e` for a set `S` of divisors of `e` (`Σ_{x ∣ e} φ(x) = e`). -/
theorem sum_totient_le_of_subset_divisors {S : Finset ℕ} {e : ℕ} (hS : S ⊆ e.divisors) : ∑ x ∈ S, x.totient ≤ e :=
  (Finset.sum_le_sum_of_subset hS).trans (Nat.sum_totient e).le

/-- **Partial products of the cyclotomic polynomials of divisors**: for a set `S` of divisors of `e` (e.g. any partial
product of `∏_{x ∣ e, x < e} Φ_x`), the coefficients of `∏_{x ∈ S} Φ_x` are at most `2 ^ e` in absolute value. -/
theorem abs_coeff_prod_cyclotomic_le_of_subset {S : Finset ℕ} {e : ℕ} (hS : S ⊆ e.divisors) (k : ℕ) :
    |(∏ x ∈ S, cyclotomic x ℤ).coeff k| ≤ 2 ^ e := by
  have h1 := abs_coeff_prod_cyclotomic_le S k
  have h2 : 2 ^ (∑ x ∈ S, x.totient) ≤ 2 ^ e :=
    Nat.pow_le_pow_right (by norm_num) (sum_totient_le_of_subset_divisors hS)
  exact h1.trans (by exact_mod_cast h2)

end CycProd

/-! ### Integer coefficient lists and exact division -/

section CycLists

/-- **The entries of a coefficient list are coefficients**: if the coefficients of `toPoly l` are at most `2 ^ K` in
absolute value, then the entries of `l` are below `2 ^ (K + 1)` (`IntListBound`). -/
theorem intListBound_of_abs_coeff_le {l : List ℤ} {K : ℕ} (h : ∀ k, |(Factoring.toPoly l).coeff k| ≤ 2 ^ K) :
    WordRAM.IntListBound l (K + 1) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have h1 := h i
  rw [Factoring.coeff_toPoly, List.getD_eq_getElem _ _ hi] at h1
  have h2 : ((l[i].natAbs : ℕ) : ℤ) ≤ ((2 ^ K : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    exact_mod_cast h1
  have h3 : l[i].natAbs ≤ 2 ^ K := by exact_mod_cast h2
  exact h3.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))

/-- A coefficient list of `Φ_e` (any `l` with `toPoly l = Φ_e`, e.g. the output of the word-RAM `CycPolyW`, plan CV6a)
has entries below `2 ^ (φ(e) + 1)`. -/
theorem intListBound_of_toPoly_eq_cyclotomic {l : List ℤ} {e : ℕ} (h : Factoring.toPoly l = cyclotomic e ℤ) :
    WordRAM.IntListBound l (e.totient + 1) :=
  intListBound_of_abs_coeff_le fun k => by rw [h]; exact abs_coeff_cyclotomic_le e k

/-- A coefficient list of a product of cyclotomic polynomials `Φ_x`, `x` in a set of divisors of `e` (every partial
product of the word-RAM computation of `Φ_e`), has entries below `2 ^ (e + 1)`. -/
theorem intListBound_of_toPoly_eq_prod_cyclotomic {l : List ℤ} {S : Finset ℕ} {e : ℕ} (hS : S ⊆ e.divisors)
    (h : Factoring.toPoly l = ∏ x ∈ S, cyclotomic x ℤ) : WordRAM.IntListBound l (e + 1) :=
  intListBound_of_abs_coeff_le fun k => by rw [h]; exact abs_coeff_prod_cyclotomic_le_of_subset hS k

/-- A coefficient list of `X ^ e − 1` has entries below `2`. -/
theorem intListBound_of_toPoly_eq_X_pow_sub_one {l : List ℤ} {e : ℕ} (h : Factoring.toPoly l = X ^ e - 1) :
    WordRAM.IntListBound l 1 :=
  intListBound_of_abs_coeff_le (K := 0) fun k => by
    rw [h, coeff_sub, coeff_X_pow, coeff_one]
    split_ifs <;> simp

/-- **The exact division of the word-RAM computation of `Φ_e`**: for coefficient lists `f` of `X ^ e − 1` and `g` of a
product of cyclotomic polynomials `Φ_x`, `x` in a set of divisors of `e`, the quotient and the remainder after `t` steps
of `divExactZ f g` (`|f|` steps in all) have entries below `2 ^ (1 + t (e + 2))` (`IntPolyW.divExact_iter_bound`). -/
theorem cyc_divExact_iter_bound {f g : List ℤ} {S : Finset ℕ} {e : ℕ} (hf : Factoring.toPoly f = X ^ e - 1)
    (hS : S ⊆ e.divisors) (hg : Factoring.toPoly g = ∏ x ∈ S, cyclotomic x ℤ) (t : ℕ) :
    WordRAM.IntListBound ((Factoring.divExactStep (Factoring.trim g))^[t] ([], f)).1 (1 + t * (e + 2)) ∧
      WordRAM.IntListBound ((Factoring.divExactStep (Factoring.trim g))^[t] ([], f)).2 (1 + t * (e + 2)) :=
  WordRAM.IntPolyW.divExact_iter_bound (intListBound_of_toPoly_eq_X_pow_sub_one hf)
    (intListBound_of_toPoly_eq_prod_cyclotomic hS hg) t

/-- **The bit lengths of the cyclotomic layer in the input size**: for `e ≤ (s + 1)²` and `t ≤ e + 1`,
`1 + t (e + 2) ≤ 7 (s + 1)⁴` (the exponent of `cyc_divExact_iter_bound`), and `e + 1 ≤ 2 (s + 1)²`. -/
theorem cycBits_le {e t s : ℕ} (he : e ≤ (s + 1) ^ 2) (ht : t ≤ e + 1) :
    1 + t * (e + 2) ≤ 7 * (s + 1) ^ 4 ∧ e + 1 ≤ 2 * (s + 1) ^ 2 := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have h2 : 1 ≤ (s + 1) ^ 2 := Nat.one_le_pow _ _ hS
  have h4 : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  have h1 : t * (e + 2) ≤ (2 * (s + 1) ^ 2) * (3 * (s + 1) ^ 2) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨?_, by omega⟩
  calc 1 + t * (e + 2) ≤ 1 + 6 * ((s + 1) ^ 2 * (s + 1) ^ 2) := by nlinarith
    _ ≤ 7 * (s + 1) ^ 4 := by rw [h4]; nlinarith

end CycLists

/-! ### The ζ-table and rotations -/

section ZetaTable

variable {d : ℕ} [NeZero d]

/-- The difference of two integers is an integer bounded by the sum of their bounds. -/
theorem IsIntLE.sub {β γ : ℕ} {x y : ℚ} (hx : IsIntLE β x) (hy : IsIntLE γ y) : IsIntLE (β + γ) (x - y) := by
  obtain ⟨z, rfl, hz⟩ := hx
  obtain ⟨w, rfl, hw⟩ := hy
  refine ⟨z - w, by push_cast; ring, ?_⟩
  calc |z - w| ≤ |z| + |w| := abs_sub _ _
    _ ≤ β + γ := add_le_add hz hw
    _ = ((β + γ : ℕ) : ℤ) := by push_cast; ring

/-- **The steps of the ζ-table** (plan CV6b): the word-RAM table `Z[s] = cycZetaPow d s` is computed by
`Z[s + 1]_i = Z[s]_{i−1} − Z[s]_{φ−1} c_i`, `c_i` the coefficients of `Φ_d`. The products `Z[s]_j c_k` are integers at most
`cycZetaBound d · 2^φ(d)`, and the differences `Z[s]_{i'} − Z[s]_j c_k` integers at most `cycZetaBound d (2^φ(d) + 1)`. -/
theorem isIntLE_cycZetaStep (s : ℕ) (i' j : Fin d.totient) (k : ℕ) :
    IsIntLE (cycZetaBound d * 2 ^ d.totient) (cycZetaPow d s j * ((cyclotomic d ℤ).coeff k : ℚ)) ∧
    IsIntLE (cycZetaBound d * (2 ^ d.totient + 1))
      (cycZetaPow d s i' - cycZetaPow d s j * ((cyclotomic d ℤ).coeff k : ℚ)) := by
  have hc : IsIntLE (2 ^ d.totient) ((cyclotomic d ℤ).coeff k : ℚ) :=
    ⟨_, rfl, by exact_mod_cast abs_coeff_cyclotomic_le d k⟩
  have h1 := (isIntLE_cycZetaPow d s j).mul hc
  refine ⟨h1, ((isIntLE_cycZetaPow d s i').sub h1).mono (le_of_eq (by ring))⟩

/-- **The partial sums of a rotation** (the word-RAM `RotW`, plan CV6c: `cycMul v ζ^u = Σᵢ vᵢ Z[(i + u) mod d]`, S5.0c's
`cycRot`; any exponents `f i`): for `v` whose coordinates are fractions over `e` with numerators at most `N`, every
partial sum `Σ_{i ∈ t} vᵢ Z[f i]_j` is a fraction over `e` with numerator at most `|t| · N cycZetaBound d`. -/
theorem isFracLE_rotPartial {v : CycVec d} {e N : ℕ} (hv : ∀ i, IsFracLE e N (v i)) (t : Finset (Fin d.totient))
    (f : Fin d.totient → ℕ) (j : Fin d.totient) :
    IsFracLE e (t.card * (N * cycZetaBound d)) (∑ i ∈ t, v i * cycZetaPow d (f i) j) :=
  IsFracLE.sum_const t fun i _ => (hv i).mul_int (isIntLE_cycZetaPow d (f i) j)

omit [NeZero d] in
/-- A partial rotation bound is at most Track B's bound for the regular representation: `|t| X ≤ cycMulFactor d · X`. -/
theorem card_mul_le_cycMulFactor (t : Finset (Fin d.totient)) (X : ℕ) : t.card * X ≤ cycMulFactor d * X := by
  refine Nat.mul_le_mul_right _ ((Finset.card_le_univ t).trans ?_)
  rw [Fintype.card_fin, cycMulFactor]
  exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)

end ZetaTable

/-! ### The partial sums of the rank tests of `roundUpRank` -/

section RankTests

variable {d : ℕ} [NeZero d]

/-- **The partial sums of the coordinate numerators** at a grid point `(a, b)`, `a, b ≤ g`, `1 ≤ g`: every partial sum
over a set `t` of diagonals of the sum in `iqsCoordNumAt_cycOfRat` (before the final scaling by `a ^ (d − 1 − q₁)`) is a
fraction over `e_X` with numerator at most `d g N_X cycZetaBound d`. -/
theorem isFracLE_iqsCoordNumAt_partial {M : Matrix (Fin d) (Fin d) ℚ} {eX NX : ℕ}
    (hM : ∀ j k, IsFracLE eX NX (M j k)) {b g : ℕ} (hb : b ≤ g) (hg : 1 ≤ g) (q : Fin d × Fin d)
    (t : Finset (Fin d)) (i : Fin d.totient) :
    IsFracLE eX (d * (g * NX * cycZetaBound d))
      (∑ j ∈ t, ((((if (q.2 : ℕ) ≤ j then (b : ℚ) else 1) * M j (j - q.2)) •
        cycZetaPow d ((d - 1) * ((q.1 : ℕ) * j))) i)) := by
  have hterm : ∀ j ∈ t, IsFracLE eX (g * NX * cycZetaBound d)
      ((((if (q.2 : ℕ) ≤ j then (b : ℚ) else 1) * M j (j - q.2)) • cycZetaPow d ((d - 1) * ((q.1 : ℕ) * j))) i) := by
    intro j _
    rw [Pi.smul_apply, smul_eq_mul]
    have hc : IsFracLE 1 g (if (q.2 : ℕ) ≤ j then (b : ℚ) else 1) := by
      split_ifs
      · exact isFracLE_natCast hb
      · exact isFracLE_one.mono hg
    have h := (hc.mul (hM j (j - q.2))).mul_int (isIntLE_cycZetaPow d ((d - 1) * ((q.1 : ℕ) * j)) i)
    rwa [one_mul] at h
  refine (IsFracLE.sum_const t hterm).mono (Nat.mul_le_mul_right _ ?_)
  exact (Finset.card_le_univ t).trans (le_of_eq (Fintype.card_fin d))

/-- **The partial sums of the values of the codes of line 8** at a grid point `pt` with natural coordinates at most
`g ≥ 1`, for coefficients `v` that are natural numbers at most `s₁`: every partial sum over a set `t` of indices of the
sum defining `iqsVal2` on an input code is an integer at most `d² s₁ g^d cycZetaBound d`. -/
theorem isFracLE_iqsVal2_partial {p : ℕ} (v : Fin p → Fin d × Fin d → ℚ) {s₁ g : ℕ}
    (hv : ∀ i q, ∃ t : ℕ, t ≤ s₁ ∧ v i q = t) (hg : 1 ≤ g) {pt : Fin 2 → CycVec d}
    (hpt : ∀ i, ∃ k : ℕ, k ≤ g ∧ pt i = cycOfRat (k : ℚ)) (x : Fin (p * (d * d))) (t : Finset (Fin d × Fin d))
    (i : Fin d.totient) :
    IsFracLE 1 (d * d * (s₁ * (g ^ d * cycZetaBound d)))
      (∑ p' ∈ t, cycMul (cycOfRat (v (iqsIdx p d x).1 p'))
        (iqsGammaAt (pt 0) (pt 1) p' (iqsIdx p d x).2.1 (iqsIdx p d x).2.2) i) := by
  obtain ⟨a, ha, ha'⟩ := hpt 0
  obtain ⟨b, hb, hb'⟩ := hpt 1
  have hterm : ∀ p' ∈ t, IsFracLE 1 (s₁ * (g ^ d * cycZetaBound d))
      (cycMul (cycOfRat (v (iqsIdx p d x).1 p'))
        (iqsGammaAt (pt 0) (pt 1) p' (iqsIdx p d x).2.1 (iqsIdx p d x).2.2) i) := by
    intro p' _
    obtain ⟨tv, htv, hv'⟩ := hv (iqsIdx p d x).1 p'
    rw [cycMul_cycOfRat_left, Pi.smul_apply, smul_eq_mul, hv', ha', hb']
    have h := (isFracLE_natCast htv).mul (isFracLE_iqsGammaAt ha hb hg p' (iqsIdx p d x).2.1 (iqsIdx p d x).2.2 i)
    rwa [one_mul] at h
  refine (IsFracLE.sum_const t hterm).mono (Nat.mul_le_mul_right _ ?_)
  refine (Finset.card_le_univ t).trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fin]

variable {m n : Type} {p : ℕ} (B : Fin p → Matrix m n ℚ)

/-- **The partial sums of the matrices of line 5** over the codes: every partial sum over a set `t` of codes of the sum
defining `iqsEv1 B d X c pt` is a fraction over `e_X e_B` with numerator at most `iqsEv1Bound p d g e_X N_X s₁ N_B`,
the bound of Track B's `isFracLE_iqsEv1`. -/
theorem isFracLE_iqsEv1_partial (X : Fin p → Matrix (Fin d) (Fin d) ℚ) {eB NB eX NX s₁ g : ℕ}
    (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hX : ∀ i j k, IsFracLE eX NX (X i j k)) (hg : 1 ≤ g)
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} (hc : ∀ j s, c j = .inr s → ∃ t : ℕ, t ≤ s₁ ∧ s = t)
    {pt : Fin 2 → CycVec d} (hpt : ∀ i, ∃ k : ℕ, k ≤ g ∧ pt i = cycOfRat (k : ℚ)) (t : Finset (Fin (p * (d * d))))
    (x : m × Fin d) (y : n × Fin d) (i : Fin d.totient) :
    IsFracLE (eX * eB) (iqsEv1Bound p d g eX NX s₁ NB)
      (∑ j ∈ t, ((iqsKronAt (B (iqsIdx p d j).1) (iqsGammaAt (pt 0) (pt 1) (iqsIdx p d j).2)).map
        (cycMul (iqsVal1 d X (c j) pt))) x y i) := by
  obtain ⟨a, ha, ha'⟩ := hpt 0
  obtain ⟨b, hb, hb'⟩ := hpt 1
  have hterm : ∀ j ∈ t, IsFracLE (eX * eB)
      (cycMulFactor d * (iqsVal1Bound d g eX NX s₁ * (NB * (g ^ d * cycZetaBound d))))
      (((iqsKronAt (B (iqsIdx p d j).1) (iqsGammaAt (pt 0) (pt 1) (iqsIdx p d j).2)).map
        (cycMul (iqsVal1 d X (c j) pt))) x y i) := by
    intro j _
    rw [Matrix.map_apply, iqsKronAt, Matrix.of_apply]
    have hw : ∀ i', IsFracLE (eB * 1) (NB * (g ^ d * cycZetaBound d))
        ((B (iqsIdx p d j).1 x.1 y.1 • iqsGammaAt (pt 0) (pt 1) (iqsIdx p d j).2 x.2 y.2) i') := by
      intro i'
      rw [Pi.smul_apply, smul_eq_mul, ha', hb']
      exact (hB _ _ _).mul (isFracLE_iqsGammaAt ha hb hg _ _ _ i')
    have h := isFracLE_cycMul (fun i' => isFracLE_iqsVal1 X hX hg (hc j) hpt i') hw i
    rwa [mul_one] at h
  refine (IsFracLE.sum_const t hterm).mono ?_
  unfold iqsEv1Bound
  refine Nat.mul_le_mul_right _ ((Finset.card_le_univ t).trans (le_of_eq ?_))
  rw [Fintype.card_fin]

/-- **The partial sums of the matrices of line 8** over the codes: every partial sum over a set `t` of codes of the sum
defining `iqsEv2 B d v c pt` is a fraction over `e_B` with numerator at most `iqsEv2Bound p d g s₁ s₂ N_B`, the bound of
Track B's `isFracLE_iqsEv2`. -/
theorem isFracLE_iqsEv2_partial (v : Fin p → Fin d × Fin d → ℚ) {eB NB s₁ s₂ g : ℕ}
    (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hv : ∀ i q, ∃ t : ℕ, t ≤ s₁ ∧ v i q = t) (hg : 1 ≤ g)
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} (hc : ∀ j s, c j = .inr s → ∃ t : ℕ, t ≤ s₂ ∧ s = t)
    {pt : Fin 2 → CycVec d} (hpt : ∀ i, ∃ k : ℕ, k ≤ g ∧ pt i = cycOfRat (k : ℚ)) (t : Finset (Fin (p * (d * d))))
    (x : m × Fin d) (y : n × Fin d) (i : Fin d.totient) :
    IsFracLE eB (iqsEv2Bound p d g s₁ s₂ NB)
      (∑ j ∈ t, (((iqsFam2 (d := d) B j).map cycOfRat).map (cycMul (iqsVal2 d v (c j) pt))) x y i) := by
  have hterm : ∀ j ∈ t, IsFracLE eB (NB * (d * d * (s₁ * (g ^ d * cycZetaBound d)) + s₂))
      ((((iqsFam2 (d := d) B j).map cycOfRat).map (cycMul (iqsVal2 d v (c j) pt))) x y i) := by
    intro j _
    rw [Matrix.map_apply, Matrix.map_apply, cycMul_cycOfRat_right, Pi.smul_apply, smul_eq_mul]
    have h := (isFracLE_iqsFam2 hB j x y).mul (isFracLE_iqsVal2 v hv hg (hc j) hpt i)
    rwa [mul_one] at h
  refine (IsFracLE.sum_const t hterm).mono ?_
  unfold iqsEv2Bound
  refine Nat.mul_le_mul_right _ ((Finset.card_le_univ t).trans (le_of_eq ?_))
  rw [Fintype.card_fin]

variable (F : MaxMinorFinder ℚ) [Fintype m] [Fintype n] [FinEnum m] [FinEnum n]

/-- **The partial rotation sums of the rank tests of line 5**: for the matrix `M = iqsEv1 B d X c pt` of a code vector
`c` of the data-reduction trace of line 5 at a point `pt` of its grid (the matrices of `iqsCalls1`, `r₁ = (r − 1) d + 1`),
every partial sum `Σ_{i ∈ t} M x y i · Z[f i]_j` of the rotations forming its block regular representation (`f i = i + u`
or `(i + u) mod d`) has height
at most `2 ^ roundUpExp p d r a_B c_B a_X c_X`, for `B` and `X` fractions over `0 < e_B ≤ 2 ^ c_B`, `0 < e_X ≤ 2 ^ c_X`
with numerators at most `2 ^ a_B`, `2 ^ a_X`. -/
theorem ratHeightLE_rotPartial_iqsEv1 {r : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ} {eB NB eX NX aB cB aX cX : ℕ}
    (heB : 0 < eB) (heX : 0 < eX) (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hX : ∀ i j k, IsFracLE eX NX (X i j k))
    (hNB : NB ≤ 2 ^ aB) (heB' : eB ≤ 2 ^ cB) (hNX : NX ≤ 2 ^ aX) (heX' : eX ≤ 2 ^ cX)
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))}
    (hc : c ∈ dataReduceTrace (iqsTest1 F B d ((r - 1) * d + 1) X) (iqsRatCodes (p * (d * d)) ((r - 1) * d + 1 + 1))
      Sum.inl)
    {pt : Fin 2 → CycVec d} (hpt : pt ∈ gridPoints (iqsGrid d (((r - 1) * d + 1) * (2 * d) + 1)) 2)
    (x : m × Fin d) (y : n × Fin d) (t : Finset (Fin d.totient)) (f : Fin d.totient → ℕ) (j : Fin d.totient) :
    RatHeightLE (roundUpExp p d r aB cB aX cX) (∑ i ∈ t, iqsEv1 B d X c pt x y i * cycZetaPow d (f i) j) := by
  have hentry := fun i => isFracLE_iqsEv1 B X hB hX (by omega) (fun j s hs => iqsTrace_inr hc j s hs)
    (iqsGridPoint hpt) x y i
  have hrot := (isFracLE_rotPartial hentry t f j).mono (card_mul_le_cycMulFactor t _)
  refine hrot.ratHeightLE (Nat.mul_pos heX heB) (iqsNum1_le cB hNB hNX heX') ?_
  calc eX * eB ≤ 2 ^ cX * 2 ^ cB := Nat.mul_le_mul heX' heB'
    _ = 2 ^ (cX + cB) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by unfold roundUpExp; omega)

/-- **The partial rotation sums of the rank tests of line 8**: for the matrix `M = iqsEv2 B d v c pt` of a code vector
`c` of the data-reduction trace of line 8 at a point `pt` of its grid, with `v = iqsCoeffs1 F B d r₁ X` the coefficients
returned by line 5 (the matrices of `iqsCalls2`), every partial sum `Σ_{i ∈ t} M x y i · Z[f i]_j` has height at most
`2 ^ roundUpExp p d r a_B c_B a_X c_X`. -/
theorem ratHeightLE_rotPartial_iqsEv2 {r : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ} {eB NB aB cB : ℕ} (aX cX : ℕ)
    (heB : 0 < eB) (hB : ∀ i x y, IsFracLE eB NB (B i x y)) (hNB : NB ≤ 2 ^ aB) (heB' : eB ≤ 2 ^ cB)
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))}
    (hc : c ∈ dataReduceTrace (iqsTest2 F B d (r * d) (iqsCoeffs1 F B d ((r - 1) * d + 1) X))
      (iqsRatCodes (p * (d * d)) (r * d + 1)) Sum.inl)
    {pt : Fin 2 → CycVec d} (hpt : pt ∈ gridPoints (iqsGrid d (r * d * d + 1)) 2)
    (x : m × Fin d) (y : n × Fin d) (t : Finset (Fin d.totient)) (f : Fin d.totient → ℕ) (j : Fin d.totient) :
    RatHeightLE (roundUpExp p d r aB cB aX cX)
      (∑ i ∈ t, iqsEv2 B d (iqsCoeffs1 F B d ((r - 1) * d + 1) X) c pt x y i * cycZetaPow d (f i) j) := by
  have hentry := fun i => isFracLE_iqsEv2 B _ hB (iqsCoeffs1_nat F B d ((r - 1) * d + 1) X) (by omega)
    (fun j s hs => iqsTrace_inr hc j s hs) (iqsGridPoint hpt) x y i
  have hrot := (isFracLE_rotPartial hentry t f j).mono (card_mul_le_cycMulFactor t _)
  refine hrot.ratHeightLE heB (iqsNum2_le cB aX cX NeZero.one_le hNB) ?_
  exact heB'.trans (Nat.pow_le_pow_right (by norm_num) (by unfold roundUpExp; omega))

end RankTests

/-! ### The rounds of `iqsRegularize` -/

section WindowRounds

/-- **The coefficients of the rounds of `iqsRegularize` in Track B's form**: for coefficients `X` that are fractions over
`0 < e_X ≤ 2 ^ c_X` with numerators at most `2 ^ a_X`, the coefficients of every round of `iqsRegularize F B d r X` are
fractions over some `0 < e ≤ 2 ^ c'` with numerators at most `2 ^ a'` such that
`roundUpExp p d r a_B c_B a' c' ≤ iqsRegularizeExp p d r a_B c_B a_X c_X`. So every bound of the rank tests of
`roundUpRank` (Track B's `ratHeightLE_of_mem_roundUpRankCalls`, and `ratHeightLE_rotPartial_iqsEv1`,
`ratHeightLE_rotPartial_iqsEv2` above) holds in every round with the exponent `iqsRegularizeExp`. -/
theorem exists_isFracLE_of_mem_iqsWindowStates (F : MaxMinorFinder ℚ) {p m n : ℕ}
    (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (d r : ℕ) {X : Fin p → Matrix (Fin d) (Fin d) ℚ} {eX aB cB aX cX : ℕ}
    (heX : 0 < eX) (hX : ∀ i j k, IsFracLE eX (2 ^ aX) (X i j k)) (heX' : eX ≤ 2 ^ cX)
    {st : (Fin m → Bool) × (Fin n → Bool) × (Fin p → Matrix (Fin d) (Fin d) ℚ)}
    (hst : st ∈ iqsWindowStates F B d r (m + n + 1) (fun _ => true) (fun _ => true) X) :
    ∃ e a' c', 0 < e ∧ e ≤ 2 ^ c' ∧ (∀ i j k, IsFracLE e (2 ^ a') (st.2.2 i j k)) ∧
      roundUpExp p d r aB cB a' c' ≤ iqsRegularizeExp p d r aB cB aX cX := by
  rcases iqsWindowStates_coeffs F B d r _ _ _ X st hst with h | h
  · refine ⟨eX, aX, cX, heX, heX', fun i j k => by rw [h]; exact hX i j k,
      roundUpExp_mono (Nat.le_add_right _ _) le_rfl⟩
  · refine ⟨1, Nat.size ((r + 1) * (d + 1)), 0, Nat.one_pos, by norm_num, fun i j k => ?_,
      roundUpExp_mono (Nat.le_add_left _ _) (Nat.zero_le _)⟩
    obtain ⟨t, ht, he⟩ := h i j k
    rw [he]
    exact isFracLE_natCast (ht.trans (roundUp_params_le d r).2.1)

end WindowRounds

end ShortestVectorLIP.ShrunkSubspace
