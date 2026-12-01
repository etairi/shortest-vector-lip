import ShortestVectorLIP.Factoring.Gcd
import ShortestVectorLIP.Factoring.SmallPrime
import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination

/-!
# The resultant `R(f, f′)`, the prime `p`, and the squarefree part

The first two steps of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82, Sect. 3]:
compute the resultant `R(f, f′)` of a primitive `f ∈ ℤ[X]` of degree `n > 0` and its derivative;
if it is `0`, compute `g = gcd(f, f′)` in `ℤ[X]` and `f₀ = f/g`; otherwise take the smallest prime
`p ∤ R(f, f′)`, for which `f mod p` has degree `n` and is squarefree in `𝔽ₚ[X]`.

## Method

LLL82 use the subresultant algorithm [Knuth, Sect. 4.6.1]. We compute the same values by linear
algebra, with cslib-frontier's fraction-free Bareiss elimination
(`Cslib.LinearAlgebra.bareissElim`), whose intermediate entries are bounded by the
Hadamard/factorial bound `stageEntryBound`:

* **The resultant** ([vzGG, Sect. 6.3]): `R(f, g)` is the determinant of Mathlib's Sylvester matrix
  `Polynomial.sylvester f g m n` (Mathlib's `Polynomial.resultant`). `resAbs f g m n` runs Bareiss
  elimination on that matrix (`sylTable`) and returns `|det|` (`resAbs_eq`). The algorithm (3.5)
  only needs `|R(f, f′)|` (the test `R = 0` and the primes dividing `R`), so the sign is not
  computed. `discrResAbs f` is `|R(f, f′)|` with the formal degrees `n` and `n − 1` of [LLL82],
  and equals `|lc(f) · disc(f)|` (`discrResAbs_eq_discr`, from Mathlib's `resultant_deriv`).
* **The gcd and the squarefree part**: `g = gcd(f, f′)` is computed by fraction-free elimination,
  as the gcd of algorithm (3.1) (`gcdPrim [f, f′]`, `Gcd.lean`: Bareiss elimination of the integer
  matrix with rows `X^i f` and `X^i f′`, the row of the last pivot, its primitive part), instead of
  the subresultant algorithm, and `f₀ = f / g` by exact division (`divExactZ`), trimmed
  (`sqfDecomp`). Over `ℚ`, `g` is associated to `gcd(f, f′)` (`gcdRow_spec`), so `f₀` is
  associated to `f / gcd(f, f′)`, which is squarefree (`squarefree_div_gcd_derivative`).

## Main results

* `resAbs_eq`, `discrResAbs_eq`, `discrResAbs_eq_discr`: correctness of the Bareiss resultant;
  `resAbs_entry_bound`: entry bounds for every Bareiss state; `resAbsOps`, `bareissOps`.
* `abs_det_le_prod_sum_abs` (the determinant is at most the product of the column sums),
  `natAbs_resultant_deriv_le`, `discrResAbs_le`: `|R(f, f′)| ≤ n^n ‖f‖₁^{2n−1}`. LLL82 use
  Hadamard's inequality and the Euclidean norm `|f|`; we use column sums, so `‖f‖₁ = Σ |f_i|`
  (at most `√(n+1) |f|`) replaces `|f|`.
* `resultant_deriv_ne_zero_iff`, `discrResAbs_ne_zero_iff`: `R(f, f′) ≠ 0` iff `f` is squarefree
  in `ℚ[X]`.
* `natDegree_map_and_squarefree_of_not_dvd` (the remark in [LLL82, (3.5)]): if `p ∤ R(f, f′)`,
  then `f mod p` has degree `n` and is squarefree in `𝔽ₚ[X]`.
* `smallPrime_discrResAbs_spec`, `smallPrime_discrResAbs_le` and `smallPrime_discrResAbs_le_real`
  ([LLL82, (3.9)]): the smallest prime `p ∤ R(f, f′)` satisfies
  `p ≤ max 289 (2 ⌊log₂ (n^n ‖f‖₁^{2n−1})⌋ + 2)`, i.e.
  `p ≤ max 289 ((n log n + (2n − 1) log ‖f‖₁)/A + 2)` with `A = (log 2)/2`.
* `squarefree_div_gcd_derivative`: `F / gcd(F, F′)` is squarefree over any field.
* `sqfDecomp_spec` (the first step of (3.5)): for primitive `f` of degree `n > 0`,
  `sqfDecomp f = (f₀, g)` with `f = f₀ g`, `f₀` primitive of positive degree and squarefree over
  `ℚ` (so `R(f₀, f₀′) ≠ 0`), and `g` a gcd of `f` and `f′` in `ℤ[X]`; `sqfDecomp_coeff_le`
  (Mignotte): the coefficients of `f₀` and `g` are at most `2^n ‖f‖₁`;
  `two_le_deg_of_discrResAbs_eq_zero`, `deg_sqfDecomp_fst_lt`: if `R(f, f′) = 0`, then `n ≥ 2` and
  `deg f₀ < n`.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
* [vzGG] J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., 2013, Chapter 6.
-/

namespace ShortestVectorLIP.Factoring

open Polynomial Cslib.LinearAlgebra
open scoped Matrix

/-! ### Absolute determinants by Bareiss elimination -/

/-- `|det|` of a `k × k` integer table by cslib-frontier's Bareiss elimination: `|pivotDet|` if
all `k` columns are pivots, `0` otherwise. -/
def bareissDetAbs (T : IntTable) (k : ℕ) : ℕ :=
  if (bareissElim T).pivotRows.length = k then (bareissElim T).pivotDet.natAbs else 0

/-- A nonzero minor on `k` rows and `k` columns of a `k × k` matrix is `± det`. -/
theorem bareiss_natAbs_pivotDet {k k' : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (S C : Fin k' → Fin k)
    (hk : k' = k) (hne : Matrix.pivotDet M S C ≠ 0) :
    (Matrix.pivotDet M S C).natAbs = M.det.natAbs := by
  subst hk
  obtain ⟨hS, hC⟩ := Matrix.injective_of_pivotDet_ne_zero hne
  have bS : Function.Bijective S := (Fintype.bijective_iff_injective_and_card S).mpr ⟨hS, rfl⟩
  have bC : Function.Bijective C := (Fintype.bijective_iff_injective_and_card C).mpr ⟨hC, rfl⟩
  have hsub : M.submatrix S C =
      (M.submatrix ((Equiv.ofBijective C bC).symm.trans (Equiv.ofBijective S bS)) id).submatrix
        (Equiv.ofBijective C bC) (Equiv.ofBijective C bC) := by
    ext a b
    simp
  rw [Matrix.pivotDet, hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute, Int.natAbs_mul]
  simp

/-- If fewer than `k` pivots are found and the other rows vanish, the determinant is `0`. -/
theorem bareiss_det_eq_zero_of_terminal {k k' : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (S C : Fin k' → Fin k) (hne : Matrix.pivotDet M S C ≠ 0)
    (hterm : ∀ i, (∀ a, S a ≠ i) → ∀ j, Matrix.bareissMatrix M S C i j = 0) (hk : k' ≠ k) :
    M.det = 0 := by
  have hne' : Matrix.pivotDet (M.map (Int.castRingHom ℚ)) S C ≠ 0 := by
    rw [← Matrix.map_pivotDet]
    exact (map_ne_zero_iff _ (RingHom.injective_int _)).mpr hne
  have hterm' : ∀ i, (∀ a, S a ≠ i) → ∀ j,
      Matrix.bareissMatrix (M.map (Int.castRingHom ℚ)) S C i j = 0 := by
    intro i hi j
    rw [← Matrix.map_bareissMatrix, Matrix.map_apply, hterm i hi j, map_zero]
  have hrank := Matrix.rank_eq_of_bareiss_terminal hne' hterm'
  by_contra hdet
  have hu : IsUnit (M.map (Int.castRingHom ℚ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hc : (M.map (Int.castRingHom ℚ)).det = (M.det : ℚ) := by
      rw [Int.cast_det]
      rfl
    rw [hc]
    exact_mod_cast hdet
  have hr := Matrix.rank_of_isUnit _ hu
  rw [hrank, Fintype.card_fin] at hr
  exact hk hr

/-- **The absolute determinant by Bareiss elimination**: for any well-formed `k × k` table `T`
with the entries of `A`, `bareissDetAbs T k = |det A|`. -/
theorem bareissDetAbs_eq {k : ℕ} {A : Matrix (Fin k) (Fin k) ℤ} {T : IntTable} (hT : T.WellFormed)
    (hr : T.numRows = k) (hc : T.numCols = k) (he : ∀ i j : Fin k, T.entry i j = A i j) :
    bareissDetAbs T k = A.det.natAbs := by
  obtain ⟨nr, nc, rows⟩ := T
  simp only at hr hc
  subst nr nc
  have hA : IntTable.toMatrix ⟨k, k, rows⟩ = A := by
    ext i j
    exact he i j
  have inv := bareissElim_inv hT
  have hne := inv.pivotDet_ne_zero
  rw [inv.pivotDet_eq] at hne
  unfold bareissDetAbs
  by_cases hk : (bareissElim ⟨k, k, rows⟩).pivotRows.length = k
  · rw [ite_eq_left hk, inv.pivotDet_eq, bareiss_natAbs_pivotDet _ _ _ hk hne, hA]
  · rw [ite_eq_right hk, ← hA,
      bareiss_det_eq_zero_of_terminal _ _ _ hne (fun i hi j => inv.term_cols i hi j j.isLt) hk]
    rfl

/-! ### The Sylvester matrix of coefficient lists -/

/-- Entry `(i, j)` of Mathlib's Sylvester matrix `sylvester f g m n`: the first `m` columns are
shifted copies of `g`, the last `n` columns shifted copies of `f`. -/
def sylEntry (f g : List ℤ) (m n i j : ℕ) : ℤ :=
  if j < m then (if j ≤ i ∧ i ≤ j + n then g.getD (i - j) 0 else 0)
  else (if j - m ≤ i ∧ i ≤ j - m + m then f.getD (i - (j - m)) 0 else 0)

/-- The Sylvester matrix of `f` and `g` with formal degrees `m` and `n`, as a table. -/
def sylTable (f g : List ℤ) (m n : ℕ) : IntTable :=
  ⟨m + n, m + n, Cslib.tabulateTable (m + n) (m + n) (sylEntry f g m n)⟩

theorem sylTable_wellFormed (f g : List ℤ) (m n : ℕ) : (sylTable f g m n).WellFormed :=
  Cslib.isTableShape_tabulateTable _ _ _

theorem sylTable_entry (f g : List ℤ) (m n : ℕ) (i j : Fin (m + n)) :
    (sylTable f g m n).entry i j = sylvester (toPoly f) (toPoly g) m n i j := by
  simp only [IntTable.entry, sylTable]
  rw [Cslib.rowEntry_tabulateTable_of_lt _ i.isLt j.isLt]
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc, sylEntry,
      Fin.val_castAdd, coeff_toPoly, ite_eq_left j₁.isLt]
  | right j₁ =>
    have h1 : ¬ (m + (j₁ : ℕ) < m) := by omega
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc, sylEntry,
      coeff_toPoly, Fin.val_natAdd, Nat.add_sub_cancel_left, h1, ↓reduceIte]

/-- `|R(f, g)|` with formal degrees `m`, `n`, by Bareiss elimination of the Sylvester matrix. -/
def resAbs (f g : List ℤ) (m n : ℕ) : ℕ := bareissDetAbs (sylTable f g m n) (m + n)

/-- **Correctness of `resAbs`**: it is the absolute value of Mathlib's `resultant`. -/
theorem resAbs_eq (f g : List ℤ) (m n : ℕ) :
    resAbs f g m n = ((toPoly f).resultant (toPoly g) m n).natAbs :=
  bareissDetAbs_eq (sylTable_wellFormed f g m n) rfl rfl (sylTable_entry f g m n)

/-- `|R(f, f′)|` with the formal degrees `n = deg f` and `n − 1` of [LLL82, (3.5)]. -/
def discrResAbs (f : List ℤ) : ℕ := resAbs f (derivL f) (deg f) (deg f - 1)

theorem discrResAbs_eq (f : List ℤ) :
    discrResAbs f = ((toPoly f).resultant (derivative (toPoly f)) (toPoly f).natDegree
      ((toPoly f).natDegree - 1)).natAbs := by
  rw [discrResAbs, resAbs_eq, toPoly_derivL, deg_eq]

/-- `R(f, f′)` is, up to sign, the leading coefficient times the discriminant ([LLL82, (3.5)];
Mathlib's `resultant_deriv`). -/
theorem discrResAbs_eq_discr {f : List ℤ} (hf : 0 < (toPoly f).degree) :
    discrResAbs f = ((toPoly f).leadingCoeff * (toPoly f).discr).natAbs := by
  rw [discrResAbs_eq, resultant_deriv hf, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_mul]

/-- Operation count of Bareiss elimination on an `r × c` table (cslib-frontier's `bareissElim`):
per column, a pivot search over `r` rows and the update of the `r c` entries, each two products, a
difference and an exact division. -/
def bareissOps (r c : ℕ) : ℕ := c * (r + 4 * r * c)

/-- Operation count of `resAbs` with formal degrees `m`, `n`: Bareiss on the `(m + n)`-square
Sylvester table. -/
def resAbsOps (m n : ℕ) : ℕ := bareissOps (m + n) (m + n) + 1

/-- **Entry bound for the resultant computation**: every entry of every intermediate Bareiss
state, and the pivot determinant, is at most `stageEntryBound (m+n) (m+n) B` for entries of `f`
and `g` at most `B` in absolute value (cslib-frontier's `bareissInv_entry_bound`). -/
theorem resAbs_entry_bound {f g : List ℤ} {m n B : ℕ} (hf : ∀ a ∈ f, |a| ≤ B)
    (hg : ∀ a ∈ g, |a| ≤ B) {c : ℕ} {st : BareissState}
    (hinv : BareissInv (sylTable f g m n) c st) :
    (∀ i j : Fin (m + n), |st.table.entry i j| ≤ (stageEntryBound (m + n) (m + n) B : ℤ)) ∧
      |st.pivotDet| ≤ (stageEntryBound (m + n) (m + n) B : ℤ) := by
  have hB : ∀ (i : Fin (sylTable f g m n).numRows) (j : Fin (sylTable f g m n).numCols),
      |(sylTable f g m n).toMatrix i j| ≤ B := by
    intro i j
    rw [IntTable.toMatrix_apply]
    simp only [IntTable.entry, sylTable]
    rw [Cslib.rowEntry_tabulateTable_of_lt (r := m + n) (c := m + n) _ i.isLt j.isLt]
    have hgD : ∀ (l : List ℤ) (k : ℕ), (∀ a ∈ l, |a| ≤ B) → |l.getD k 0| ≤ B := by
      intro l k hl
      by_cases hk : k < l.length
      · rw [List.getD_eq_getElem _ _ hk]
        exact hl _ (List.getElem_mem hk)
      · rw [List.getD_eq_default _ _ (not_lt.1 hk), abs_zero]
        exact Int.natCast_nonneg B
    unfold sylEntry
    split_ifs
    · exact hgD g _ hg
    · rw [abs_zero]; exact Int.natCast_nonneg B
    · exact hgD f _ hf
    · rw [abs_zero]; exact Int.natCast_nonneg B
  exact bareissInv_entry_bound hinv hB

/-! ### Size of the resultant -/

/-- **The determinant is at most the product of the column sums**:
`|det A| ≤ ∏_j Σ_i |A i j|` (each term of the Leibniz expansion is a term of the expanded
product). -/
theorem abs_det_le_prod_sum_abs {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) :
    |A.det| ≤ ∏ j, ∑ i, |A i j| := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ i, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin k), ∏ i, |A (σ i) i| := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hs : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
        rw [Units.smul_def, smul_eq_mul, abs_mul, hs, one_mul, Finset.abs_prod]
    _ ≤ ∑ φ : Fin k → Fin k, ∏ i, |A (φ i) i| := by
        have e : ∑ σ : Equiv.Perm (Fin k), ∏ i, |A (σ i) i| =
            ∑ φ ∈ Finset.univ.map ⟨fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k),
              DFunLike.coe_injective⟩, ∏ i, |A (φ i) i| := by
          rw [Finset.sum_map]
          rfl
        rw [e]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun φ _ _ => Finset.prod_nonneg fun i _ => abs_nonneg _)
    _ = ∏ j, ∑ i, |A i j| := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- A shifted coefficient column sums to at most the sum of the coefficients. -/
theorem sum_abs_shift_le (c : ℕ → ℤ) (N j n : ℕ) :
    ∑ i : Fin N, |if j ≤ (i : ℕ) ∧ (i : ℕ) ≤ j + n then c (i - j) else 0| ≤
      ∑ t ∈ Finset.range (n + 1), |c t| := by
  rw [Fin.sum_univ_eq_sum_range (fun i => |if j ≤ i ∧ i ≤ j + n then c (i - j) else 0|) N]
  have h1 : ∑ i ∈ Finset.range N, |if j ≤ i ∧ i ≤ j + n then c (i - j) else 0| =
      ∑ i ∈ (Finset.range N).filter (fun i => j ≤ i ∧ i ≤ j + n), |c (i - j)| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [h1]
  have h2 : ∑ i ∈ (Finset.range N).filter (fun i => j ≤ i ∧ i ≤ j + n), |c (i - j)| =
      ∑ t ∈ ((Finset.range N).filter (fun i => j ≤ i ∧ i ≤ j + n)).image (fun i => i - j),
        |c t| := by
    rw [Finset.sum_image]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    simp only at hab
    omega
  rw [h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro t ht
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at ht ⊢
  omega

/-- **Column-sum bound for the resultant**: `|R(f, g)| ≤ (Σ_{t ≤ n} |g_t|)^m (Σ_{t ≤ m} |f_t|)^n`
for the Sylvester matrix `sylvester f g m n`. -/
theorem abs_resultant_le (f g : ℤ[X]) (m n : ℕ) :
    |f.resultant g m n| ≤
      (∑ t ∈ Finset.range (n + 1), |g.coeff t|) ^ m * (∑ t ∈ Finset.range (m + 1), |f.coeff t|) ^ n := by
  refine (abs_det_le_prod_sum_abs _).trans ?_
  rw [Fin.prod_univ_add]
  apply mul_le_mul
  · calc ∏ a : Fin m, ∑ i, |sylvester f g m n i (Fin.castAdd n a)|
        ≤ ∏ _a : Fin m, ∑ t ∈ Finset.range (n + 1), |g.coeff t| := by
          apply Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          intro a _
          have := sum_abs_shift_le g.coeff (m + n) a n
          simpa [sylvester, Set.mem_Icc] using this
      _ = (∑ t ∈ Finset.range (n + 1), |g.coeff t|) ^ m := by simp
  · calc ∏ a : Fin n, ∑ i, |sylvester f g m n i (Fin.natAdd m a)|
        ≤ ∏ _a : Fin n, ∑ t ∈ Finset.range (m + 1), |f.coeff t| := by
          apply Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          intro a _
          have := sum_abs_shift_le f.coeff (m + n) a m
          simpa [sylvester, Set.mem_Icc, add_comm] using this
      _ = (∑ t ∈ Finset.range (m + 1), |f.coeff t|) ^ n := by simp
  · exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) _

/-- The coefficient sum of the derivative: `Σ_{t < n} |f′_t| ≤ n Σ_{t ≤ n} |f_t|` for
`n = deg f`. -/
theorem sum_abs_coeff_derivative_le (f : ℤ[X]) :
    ∑ t ∈ Finset.range f.natDegree, |(derivative f).coeff t| ≤
      f.natDegree * ∑ t ∈ Finset.range (f.natDegree + 1), |f.coeff t| := by
  calc ∑ t ∈ Finset.range f.natDegree, |(derivative f).coeff t|
      ≤ ∑ t ∈ Finset.range f.natDegree, (f.natDegree : ℤ) * |f.coeff (t + 1)| := by
        apply Finset.sum_le_sum
        intro t ht
        rw [coeff_derivative, abs_mul, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have : t + 1 ≤ f.natDegree := Finset.mem_range.1 ht
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this
    _ = (f.natDegree : ℤ) * ∑ t ∈ Finset.range f.natDegree, |f.coeff (t + 1)| := by
        rw [Finset.mul_sum]
    _ ≤ (f.natDegree : ℤ) * ∑ t ∈ Finset.range (f.natDegree + 1), |f.coeff t| := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Finset.sum_range_succ']
        exact le_add_of_nonneg_right (abs_nonneg _)

/-- **Size of `R(f, f′)`** ([LLL82, proof of (3.6)], with column sums in place of Hadamard's
inequality): `|R(f, f′)| ≤ n^n S^{2n−1}` with `n = deg f` and `S = Σ |f_i|`. -/
theorem natAbs_resultant_deriv_le (f : ℤ[X]) :
    (f.resultant (derivative f) f.natDegree (f.natDegree - 1)).natAbs ≤
      f.natDegree ^ f.natDegree *
        (∑ t ∈ Finset.range (f.natDegree + 1), (f.coeff t).natAbs) ^ (2 * f.natDegree - 1) := by
  set n := f.natDegree with hn
  set S : ℤ := ∑ t ∈ Finset.range (n + 1), |f.coeff t| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 := abs_resultant_le f (derivative f) n (n - 1)
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · -- `n = 0`: the matrix is empty
    have : f.resultant (derivative f) n (n - 1) = 1 := by
      rw [h0]
      simp [resultant]
    rw [this, h0]
    simp
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub] at h1
  have h2 := sum_abs_coeff_derivative_le f
  rw [← hn] at h2
  have h3 : |f.resultant (derivative f) n (n - 1)| ≤ ((n : ℤ) * S) ^ n * S ^ (n - 1) := by
    refine h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ h2 n) (pow_nonneg hS0 _))
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h4 : ((n : ℤ) * S) ^ n * S ^ (n - 1) = (n : ℤ) ^ n * S ^ (2 * n - 1) := by
    rw [mul_pow, mul_assoc, ← pow_add]
    congr 2
    omega
  rw [h4] at h3
  have hgoal : ((f.resultant (derivative f) n (n - 1)).natAbs : ℤ) ≤
      ((n ^ n * (∑ t ∈ Finset.range (n + 1), (f.coeff t).natAbs) ^ (2 * n - 1) : ℕ) : ℤ) := by
    push_cast
    exact h3
  exact_mod_cast hgoal

/-- The 1-norm of a coefficient list. -/
def normOne (l : List ℤ) : ℕ := (l.map Int.natAbs).sum

/-- A sum of absolute values of padded list entries over any range is at most `normOne`. -/
theorem sum_range_natAbs_getD_le_normOne :
    ∀ (l : List ℤ) (K : ℕ), ∑ i ∈ Finset.range K, (l.getD i 0).natAbs ≤ normOne l
  | [], K => by simp [normOne]
  | a :: f, 0 => by simp [normOne]
  | a :: f, K + 1 => by
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, normOne, List.map_cons, List.sum_cons]
    have := sum_range_natAbs_getD_le_normOne f K
    unfold normOne at this
    omega

/-- **Size of `R(f, f′)` for lists**: `|R(f, f′)| ≤ n^n ‖f‖₁^{2n−1}`. -/
theorem discrResAbs_le (f : List ℤ) :
    discrResAbs f ≤ deg f ^ deg f * normOne f ^ (2 * deg f - 1) := by
  rw [discrResAbs_eq, deg_eq]
  refine (natAbs_resultant_deriv_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  have := sum_range_natAbs_getD_le_normOne f ((toPoly f).natDegree + 1)
  simpa [coeff_toPoly] using this

/-! ### `R(f, f′) = 0` and squarefreeness -/

/-- In characteristic zero the derivative of a polynomial of degree `n ≥ 1` has degree `n − 1`. -/
theorem natDegree_derivative_eq_of_charZero {K : Type*} [Field K] [CharZero K] {F : K[X]}
    (hn : 0 < F.natDegree) : (derivative F).natDegree = F.natDegree - 1 := by
  apply le_antisymm (natDegree_derivative_le F)
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative, Nat.sub_add_cancel hn]
  have h1 : F.coeff F.natDegree ≠ 0 := by
    rw [← leadingCoeff]
    exact leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hn)
  have h2 : ((F.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  exact mul_ne_zero h1 h2

/-- **`R(f, f′) ≠ 0` iff `f` is squarefree over `ℚ`** ([LLL82, (3.5)]; Mathlib's
`resultant_eq_zero_iff` and `separable_iff_squarefree`). -/
theorem resultant_deriv_ne_zero_iff {F : ℤ[X]} (hn : 0 < F.natDegree) :
    F.resultant (derivative F) F.natDegree (F.natDegree - 1) ≠ 0 ↔
      Squarefree (F.map (Int.castRingHom ℚ)) := by
  set φ := Int.castRingHom ℚ with hφ
  have hinj : Function.Injective φ := RingHom.injective_int φ
  have hFq : (F.map φ).natDegree = F.natDegree := natDegree_map_eq_of_injective hinj F
  have hFq0 : F.map φ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hFq
    omega
  have hd : (derivative (F.map φ)).natDegree = F.natDegree - 1 := by
    rw [natDegree_derivative_eq_of_charZero (by rw [hFq]; exact hn), hFq]
  have e : (F.map φ).resultant (derivative (F.map φ)) =
      φ (F.resultant (derivative F) F.natDegree (F.natDegree - 1)) := by
    rw [← resultant_map_map, ← derivative_map]
    show (F.map φ).resultant (derivative (F.map φ)) (F.map φ).natDegree
      (derivative (F.map φ)).natDegree = _
    rw [hFq, hd]
  rw [← PerfectField.separable_iff_squarefree, separable_def, ← (map_ne_zero_iff φ hinj), ← e,
    Ne, resultant_eq_zero_iff]
  constructor
  · intro h
    by_contra hc
    exact h ⟨Or.inl hFq0, hc⟩
  · rintro h ⟨-, hc⟩
    exact hc h

/-- **The remark of [LLL82, (3.5)]**: if the prime `p` does not divide `R(f, f′)`, then
`f mod p` still has degree `n` and is squarefree in `𝔽ₚ[X]`. -/
theorem natDegree_map_and_squarefree_of_not_dvd {F : ℤ[X]} {p : ℕ} [Fact p.Prime]
    (hn : 0 < F.natDegree)
    (hp : ¬ (p : ℤ) ∣ F.resultant (derivative F) F.natDegree (F.natDegree - 1)) :
    (F.map (Int.castRingHom (ZMod p))).natDegree = F.natDegree ∧
      Squarefree (F.map (Int.castRingHom (ZMod p))) := by
  set φ := Int.castRingHom (ZMod p) with hφ
  set Fp := F.map φ with hFp
  have hR : Fp.resultant (derivative Fp) F.natDegree (F.natDegree - 1) ≠ 0 := by
    rw [hFp, derivative_map, resultant_map_map]
    intro h
    exact hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h)
  have hlc : φ F.leadingCoeff ≠ 0 := by
    intro hlc0
    apply hR
    have hdeg : Fp.natDegree < F.natDegree := by
      refine lt_of_le_of_ne (natDegree_map_le) (fun h => ?_)
      have h1 : Fp.leadingCoeff = 0 := by
        rw [leadingCoeff, h, hFp, coeff_map]
        exact hlc0
      rw [leadingCoeff_eq_zero] at h1
      rw [h1, natDegree_zero] at h
      omega
    rcases Nat.lt_or_ge 1 F.natDegree with h2 | h1
    · exact resultant_eq_zero_of_lt_lt Fp (derivative Fp) F.natDegree (F.natDegree - 1) hdeg
        ((natDegree_derivative_le Fp).trans_lt (by omega))
    · have h0 : Fp.natDegree = 0 := by omega
      rw [derivative_of_natDegree_zero h0, resultant_zero_right]
      have : F.natDegree = 1 := by omega
      rw [this]
      simp
  have hdeg : Fp.natDegree = F.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hlc
  refine ⟨hdeg, ?_⟩
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant Fp (derivative Fp)
    (m := F.natDegree) (n := F.natDegree - 1) hdeg.le
    ((natDegree_derivative_le Fp).trans (by rw [hdeg])) (Or.inl hn.ne')
  set r := Fp.resultant (derivative Fp) F.natDegree (F.natDegree - 1)
  have hcop : IsCoprime Fp (derivative Fp) := by
    refine ⟨C r⁻¹ * a, C r⁻¹ * b, ?_⟩
    calc C r⁻¹ * a * Fp + C r⁻¹ * b * derivative Fp = C r⁻¹ * (Fp * a + derivative Fp * b) := by
          ring
      _ = 1 := by rw [hab, ← C_mul, inv_mul_cancel₀ hR, C_1]
  exact ((separable_def Fp).2 hcop).squarefree

/-! ### The prime `p` -/

/-- **The prime of [LLL82, (3.5)] and its bound (3.9)**: if `R(f, f′) ≠ 0`, the smallest prime `p`
not dividing it satisfies `p ≤ max 289 (2 ⌊log₂ (n^n ‖f‖₁^{2n−1})⌋ + 2)`. -/
theorem smallPrime_discrResAbs_le {f : List ℤ} (hR : discrResAbs f ≠ 0) :
    smallPrime (discrResAbs f) ≤
      max 289 (2 * Nat.log 2 (deg f ^ deg f * normOne f ^ (2 * deg f - 1)) + 2) := by
  have h := (smallPrime_spec hR).2.2.2
  have h2 := Nat.log_mono_right (b := 2) (discrResAbs_le f)
  omega

/-- **(3.9) with real logarithms**: `p ≤ max 289 ((n log n + (2n − 1) log ‖f‖₁)/A + 2)` with
`A = (log 2)/2` (LLL82: `p < (n log n + (2n − 1) log |f|)/A` or `p = 2`, with Rosser–Schoenfeld's
`A`). -/
theorem smallPrime_discrResAbs_le_real {f : List ℤ} (hR : discrResAbs f ≠ 0) :
    (smallPrime (discrResAbs f) : ℝ) ≤
      max 289 (((deg f : ℝ) * Real.log (deg f) +
        ((2 * deg f - 1 : ℕ) : ℝ) * Real.log (normOne f)) / (Real.log 2 / 2) + 2) := by
  set N := discrResAbs f
  set M := deg f ^ deg f * normOne f ^ (2 * deg f - 1) with hM
  have hNM : N ≤ M := discrResAbs_le f
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hR
  have hM0 : M ≠ 0 := by omega
  have hp := (smallPrime_spec hR).2.2.2
  have hlog : (Nat.log 2 N : ℝ) ≤ Real.log M / Real.log 2 := by
    calc (Nat.log 2 N : ℝ) ≤ Real.logb 2 N := Real.natLog_le_logb N 2
      _ = Real.log N / Real.log 2 := rfl
      _ ≤ Real.log M / Real.log 2 := by
          apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
          exact Real.log_le_log (by linarith) (by exact_mod_cast hNM)
  have hlogM : Real.log M = (deg f : ℝ) * Real.log (deg f) +
      ((2 * deg f - 1 : ℕ) : ℝ) * Real.log (normOne f) := by
    have h1 : (deg f : ℝ) ^ deg f ≠ 0 := by
      have : deg f ^ deg f ≠ 0 := fun h => hM0 (by rw [hM, h, zero_mul])
      exact_mod_cast this
    have h2 : (normOne f : ℝ) ^ (2 * deg f - 1) ≠ 0 := by
      have : normOne f ^ (2 * deg f - 1) ≠ 0 := fun h => hM0 (by rw [hM, h, mul_zero])
      exact_mod_cast this
    rw [hM]
    push_cast
    rw [Real.log_mul h1 h2, Real.log_pow, Real.log_pow]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : (smallPrime N : ℝ) ≤ max 289 (2 * (Nat.log 2 N : ℝ) + 2) := by
    exact_mod_cast hp
  refine key.trans (max_le_max le_rfl ?_)
  rw [← hlogM]
  have : 2 * (Real.log M / Real.log 2) = Real.log M / (Real.log 2 / 2) := by
    field_simp
  linarith

/-! ### The squarefree part `f / gcd(f, f′)` -/

/-- **`F / gcd(F, F′)` is squarefree**, over any field: if `q² ∣ F / G` with `G = gcd(F, F′)`,
then `q^a ∣ F` gives `q^{a−1} ∣ F′`, hence `q^{a−1} ∣ G` and `q^{a+1} ∣ G · F/G = F`; so every
power of `q` divides `F ≠ 0`, which is absurd. -/
theorem squarefree_div_gcd_derivative {K : Type*} [Field K] [DecidableEq K] {F : K[X]} (hF : F ≠ 0) :
    Squarefree (F / gcd F (derivative F)) := by
  set G := gcd F (derivative F) with hG
  have hG0 : G ≠ 0 := fun h => hF ((gcd_eq_zero_iff _ _).1 h).1
  have hGF : G ∣ F := gcd_dvd_left _ _
  have hFG : G * (F / G) = F := EuclideanDomain.mul_div_cancel' hG0 hGF
  have hF0 : F / G ≠ 0 := by
    intro h
    rw [h, mul_zero] at hFG
    exact hF hFG.symm
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hF0]
  intro q hq hqq
  have hqF : q * q ∣ F := hqq.trans (Dvd.intro_left G hFG)
  have hall : ∀ a, q ^ a ∣ F := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simpa using (dvd_mul_right q q).trans hqF
      · obtain ⟨u, hu⟩ := ih
        have hder : q ^ (a - 1) ∣ derivative F := by
          rw [hu, derivative_mul, derivative_pow]
          apply dvd_add
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
          · exact dvd_mul_of_dvd_left (pow_dvd_pow q (Nat.sub_le a 1)) _
        have hdG : q ^ (a - 1) ∣ G :=
          dvd_gcd ((pow_dvd_pow q (Nat.sub_le a 1)).trans ⟨u, hu⟩) hder
        have h1 := mul_dvd_mul hdG hqq
        rw [hFG] at h1
        have e : q ^ (a - 1) * (q * q) = q ^ (a + 1) := by
          rw [← sq, ← pow_add]
          congr 1
          omega
        rwa [e] at h1
  have hdeg := natDegree_le_of_dvd (hall (F.natDegree + 1)) hF
  rw [natDegree_pow] at hdeg
  have hq1 : 0 < q.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hq)
  nlinarith

/-- The rational polynomial of an integer list. -/
noncomputable abbrev toPolyQ (f : List ℤ) : ℚ[X] := (toPoly f).map (Int.castRingHom ℚ)

theorem discrResAbs_ne_zero_iff {l : List ℤ} (hn : 0 < deg l) :
    discrResAbs l ≠ 0 ↔ Squarefree (toPolyQ l) := by
  rw [discrResAbs_eq, Ne, Int.natAbs_eq_zero, ← Ne, resultant_deriv_ne_zero_iff (by rwa [← deg_eq])]

/-- **If `R(f, f′) = 0`, then `deg f ≥ 2`**: a polynomial of degree `1` is irreducible, hence
squarefree, over `ℚ`. -/
theorem two_le_deg_of_discrResAbs_eq_zero {f : List ℤ} (hn : 0 < deg f) (hR : discrResAbs f = 0) :
    2 ≤ deg f := by
  by_contra h
  have h1 : (toPoly f).natDegree = 1 := by rw [← deg_eq]; omega
  have hd : (toPolyQ f).degree = 1 := by
    rw [toPolyQ, degree_map_eq_of_injective (RingHom.injective_int _),
      degree_eq_natDegree (ne_zero_of_natDegree_gt (n := 0) (by omega)), h1, Nat.cast_one]
  exact (discrResAbs_ne_zero_iff hn).2 (irreducible_of_degree_eq_one hd).squarefree hR

/-- **The first step of (3.5)**: `(f₀, g)`; `(f, [1])` if `R(f, f′) ≠ 0`, and otherwise the gcd
`g = gcdPrim [f, f′]` of `f` and `f′` (by fraction-free elimination, `Gcd.lean`) and
`f₀ = f / g` (exact division, trimmed). -/
def sqfDecomp (f : List ℤ) : List ℤ × List ℤ :=
  if discrResAbs f = 0 then (trim (divExactZ f (gcdPrim [f, derivL f])), gcdPrim [f, derivL f])
  else (f, [1])

/-- **Specification of the first step of (3.5)** ([LLL82, (3.5)]): for a primitive `f` of degree
`n > 0`, `sqfDecomp f = (f₀, g)` satisfies `f = f₀ g` in `ℤ[X]`; `f₀` is primitive, of positive
degree and squarefree over `ℚ`, so that `R(f₀, f₀′) ≠ 0`; and `g` is a gcd of `f` and `f′` in
`ℤ[X]` (a common divisor that every common divisor divides). -/
theorem sqfDecomp_spec {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) :
    toPoly f = toPoly (sqfDecomp f).1 * toPoly (sqfDecomp f).2 ∧
      (toPoly (sqfDecomp f).1).IsPrimitive ∧ 0 < deg (sqfDecomp f).1 ∧
      Squarefree (toPolyQ (sqfDecomp f).1) ∧ discrResAbs (sqfDecomp f).1 ≠ 0 ∧
      toPoly (sqfDecomp f).2 ∣ toPoly f ∧ toPoly (sqfDecomp f).2 ∣ derivative (toPoly f) ∧
      ∀ d : ℤ[X], d ∣ toPoly f → d ∣ derivative (toPoly f) → d ∣ toPoly (sqfDecomp f).2 := by
  set φ := Int.castRingHom ℚ with hφ
  have hinj : Function.Injective φ := RingHom.injective_int φ
  have hFq : toPolyQ f = (toPoly f).map φ := rfl
  have hFq' : derivative (toPolyQ f) = (derivative (toPoly f)).map φ := by
    rw [hFq, derivative_map]
  have hf0 : toPoly f ≠ 0 := hf.ne_zero
  unfold sqfDecomp
  split_ifs with hR
  · -- `R(f, f′) = 0`: the gcd `g` by fraction-free elimination, and `f₀ = f / g`
    set bs : List (List ℤ) := [f, derivL f] with hbs
    have hmem : ∀ b ∈ bs, b = f ∨ b = derivL f := by
      intro b hb
      simpa [hbs] using hb
    have hex : ∃ b ∈ bs, toPoly b ≠ 0 := ⟨f, by simp [hbs], hf0⟩
    obtain ⟨hgprim, -, hgdvd, hguniv⟩ := gcdPrim_spec hex
    set g := gcdPrim bs with hg
    have hgf : toPoly g ∣ toPoly f := hgdvd f (by simp [hbs])
    have hgf' : toPoly g ∣ derivative (toPoly f) := by
      rw [← toPoly_derivL]
      exact hgdvd _ (by simp [hbs])
    have hg0 : toPoly g ≠ 0 := hgprim.ne_zero
    have hdecomp : toPoly f = toPoly (trim (divExactZ f g)) * toPoly g := by
      rw [toPoly_trim]
      exact divExactZ_spec hg0 hgf
    set f₀ := trim (divExactZ f g) with hf₀
    have hf₀prim : (toPoly f₀).IsPrimitive := isPrimitive_of_dvd hf (Dvd.intro _ hdecomp.symm)
    -- over `ℚ`, `g` is associated to `G = gcd(F, F′)`
    set F := toPolyQ f with hF
    have hnF : 0 < F.natDegree := by
      rw [hF, toPolyQ, natDegree_map_eq_of_injective hinj, ← deg_eq]
      exact hn
    have hF0 : F ≠ 0 := ne_zero_of_natDegree_gt hnF
    set G := gcd F (derivative F) with hG
    have hG0 : G ≠ 0 := fun h => hF0 ((gcd_eq_zero_iff _ _).1 h).1
    have hgG : (toPoly g).map φ ∣ G := dvd_gcd (by rw [hFq]; exact Polynomial.map_dvd φ hgf)
      (by rw [hFq']; exact Polynomial.map_dvd φ hgf')
    have hGg : G ∣ (toPoly g).map φ := by
      obtain ⟨hr0, hriff⟩ := gcdRow_spec hex
      have h1 : G ∣ (toPoly (gcdRow bs)).map φ := by
        refine (hriff G).2 fun b hb => ?_
        rcases hmem b hb with rfl | rfl
        · exact gcd_dvd_left _ _
        · rw [toPoly_derivL, ← derivative_map]
          exact gcd_dvd_right _ _
      obtain ⟨heq, -, -⟩ := primPartZ_spec hr0
      have h2 : (toPoly (gcdRow bs)).map φ =
          C ((primSign (gcdRow bs) : ℤ) : ℚ) * (toPoly g).map φ := by
        rw [hg, gcdPrim, toPoly_trim, heq, Polynomial.map_mul, map_C, eq_intCast]
      rw [h2] at h1
      have hs0 : ((primSign (gcdRow bs) : ℤ) : ℚ) ≠ 0 := by
        exact_mod_cast primSign_ne_zero hr0
      exact (isUnit_C.2 (Ne.isUnit hs0)).dvd_mul_left.1 h1
    obtain ⟨u, hu⟩ := associated_of_dvd_dvd hGg hgG
    have hF₀ : F = G * ((toPoly f₀).map φ * ↑u) := by
      rw [hFq, hdecomp, Polynomial.map_mul, ← hu]
      ring
    have hdiv : F / G = (toPoly f₀).map φ * ↑u :=
      (EuclideanDomain.eq_div_of_mul_eq_right hG0 hF₀.symm).symm
    have hsq : Squarefree (toPolyQ f₀) := by
      have h1 := squarefree_div_gcd_derivative hF0
      rw [← hG, hdiv] at h1
      exact (associated_mul_unit_left ((toPoly f₀).map φ) (↑u) u.isUnit).squarefree_iff.1 h1
    have hdeg : 0 < deg f₀ := by
      -- `deg g < deg f`, as `g ∣ f′` and `f′ ≠ 0` has degree `n - 1`
      have hF'0 : derivative (toPoly f) ≠ 0 := by
        intro h0
        have : (toPoly f).natDegree = 0 := Polynomial.derivative_eq_zero.1 h0
        rw [← deg_eq] at this
        omega
      have h1 := natDegree_le_of_dvd hgf' hF'0
      have h2 := natDegree_derivative_lt (p := toPoly f) (by rw [← deg_eq]; omega)
      have h3 := congrArg natDegree hdecomp
      rw [natDegree_mul hf₀prim.ne_zero hg0] at h3
      rw [deg_eq]
      omega
    refine ⟨hdecomp, hf₀prim, hdeg, hsq, (discrResAbs_ne_zero_iff hdeg).2 hsq, hgf, hgf',
      fun d hd1 hd2 => ?_⟩
    have hdprim : d.IsPrimitive := isPrimitive_of_dvd hf hd1
    refine hguniv d hdprim fun b hb => ?_
    rcases hmem b hb with rfl | rfl
    · exact hd1
    · rw [toPoly_derivL]
      exact hd2
  · -- `R(f, f′) ≠ 0`
    have hsq : Squarefree (toPolyQ f) := (discrResAbs_ne_zero_iff hn).1 hR
    have hone : toPoly [(1 : ℤ)] = 1 := by rw [toPoly_singleton, C_1]
    refine ⟨by rw [hone, mul_one], hf, hn, hsq, hR, by rw [hone]; exact one_dvd _,
      by rw [hone]; exact one_dvd _, ?_⟩
    intro d hd1 hd2
    rw [hone]
    have hdprim : d.IsPrimitive := isPrimitive_of_dvd hf hd1
    have hcop : IsCoprime (toPolyQ f) (derivative (toPolyQ f)) :=
      (separable_def _).1 ((PerfectField.separable_iff_squarefree).2 hsq)
    have h1 : d.map φ ∣ toPolyQ f := by rw [hFq]; exact Polynomial.map_dvd φ hd1
    have h2 : d.map φ ∣ derivative (toPolyQ f) := by rw [hFq']; exact Polynomial.map_dvd φ hd2
    have hu : IsUnit (d.map φ) := hcop.isUnit_of_dvd' h1 h2
    exact ((hdprim.isUnit_iff_isUnit_map_of_injective hinj).2 hu).dvd

/-- **The squarefree part is a proper factor when `R(f, f′) = 0`**: then `g` has positive degree,
so `deg f₀ < deg f`. -/
theorem deg_sqfDecomp_fst_lt {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f)
    (hR : discrResAbs f = 0) : deg (sqfDecomp f).1 < deg f := by
  obtain ⟨hdec, hf₀prim, -, hsq, -, -, -, -⟩ := sqfDecomp_spec hf hn
  have hg0 : toPoly (sqfDecomp f).2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdec
    exact hf.ne_zero hdec
  have h1 := congrArg natDegree hdec
  rw [natDegree_mul hf₀prim.ne_zero hg0] at h1
  rw [deg_eq, deg_eq]
  by_contra hle
  have hg : (toPoly (sqfDecomp f).2).natDegree = 0 := by omega
  -- `g` is a nonzero constant, so `f` is associated to `f₀` over `ℚ`, hence squarefree
  obtain ⟨c, hc⟩ : ∃ c, toPoly (sqfDecomp f).2 = C c := ⟨_, eq_C_of_natDegree_eq_zero hg⟩
  have hc0 : (c : ℚ) ≠ 0 := by
    intro h
    apply hg0
    rw [hc, show c = 0 by exact_mod_cast h, C_0]
  have hFq : toPolyQ f = toPolyQ (sqfDecomp f).1 * C (c : ℚ) := by
    rw [toPolyQ, hdec, hc, Polynomial.map_mul, map_C, eq_intCast]
  have hsqf : Squarefree (toPolyQ f) := by
    rw [hFq]
    exact (associated_mul_unit_left (toPolyQ (sqfDecomp f).1) (C (c : ℚ))
      (isUnit_C.2 (Ne.isUnit hc0))).squarefree_iff.2 hsq
  exact (discrResAbs_ne_zero_iff hn).2 hsqf hR


/-- **Mignotte bound for the factors of the first step**: every coefficient of `f₀` and of `g`
is at most `2^n ‖f‖₁` in absolute value ([LLL82, proof of (3.6)]: "`log|f₀| = O(n + log|f|)`"). -/
theorem sqfDecomp_coeff_le {f : List ℤ} (hf : (toPoly f).IsPrimitive) (hn : 0 < deg f) (i : ℕ) :
    ((toPoly (sqfDecomp f).1).coeff i).natAbs ≤ 2 ^ deg f * normOne f ∧
      ((toPoly (sqfDecomp f).2).coeff i).natAbs ≤ 2 ^ deg f * normOne f := by
  obtain ⟨hdec, -⟩ := sqfDecomp_spec hf hn
  have hF0 : toPoly f ≠ 0 := hf.ne_zero
  have hsum : ∑ t ∈ Finset.range ((toPoly f).natDegree + 1), ((toPoly f).coeff t).natAbs ≤
      normOne f := by
    have := sum_range_natAbs_getD_le_normOne f ((toPoly f).natDegree + 1)
    simpa [coeff_toPoly] using this
  have hb : ∀ q : ℤ[X], q ∣ toPoly f → (q.coeff i).natAbs ≤ 2 ^ deg f * normOne f := by
    intro q hq
    refine (natAbs_coeff_le_of_dvd hF0 hq i).trans (Nat.mul_le_mul ?_ hsum)
    exact Nat.pow_le_pow_right (by norm_num) (by rw [deg_eq]; exact natDegree_le_of_dvd hq hF0)
  exact ⟨hb _ (Dvd.intro _ hdec.symm), hb _ (Dvd.intro_left _ hdec.symm)⟩

/-- **Steps 1–2 of (3.5) for squarefree `f`** ([LLL82, (3.5), (3.9)]): if `R(f, f′) ≠ 0`, the
smallest prime `p ∤ R(f, f′)` is prime, `f mod p` keeps the degree `n` and is squarefree in
`𝔽ₚ[X]`, and `p ≤ max 289 (2 ⌊log₂ (n^n ‖f‖₁^{2n−1})⌋ + 2)`. -/
theorem smallPrime_discrResAbs_spec {f : List ℤ} (hn : 0 < deg f) (hR : discrResAbs f ≠ 0) :
    (smallPrime (discrResAbs f)).Prime ∧
      (toPoly (toZMod (smallPrime (discrResAbs f)) f)).natDegree = deg f ∧
      Squarefree (toPoly (toZMod (smallPrime (discrResAbs f)) f)) ∧
      smallPrime (discrResAbs f) ≤
        max 289 (2 * Nat.log 2 (deg f ^ deg f * normOne f ^ (2 * deg f - 1)) + 2) := by
  obtain ⟨hp, hpN, -, -⟩ := smallPrime_spec hR
  have : Fact (smallPrime (discrResAbs f)).Prime := ⟨hp⟩
  have hnot : ¬ ((smallPrime (discrResAbs f) : ℕ) : ℤ) ∣ (toPoly f).resultant
      (derivative (toPoly f)) (toPoly f).natDegree ((toPoly f).natDegree - 1) := by
    rw [Int.natCast_dvd, ← discrResAbs_eq]
    exact hpN
  obtain ⟨h1, h2⟩ := natDegree_map_and_squarefree_of_not_dvd (by rwa [← deg_eq]) hnot
  refine ⟨hp, ?_, ?_, smallPrime_discrResAbs_le hR⟩
  · rw [toPoly_toZMod, h1, deg_eq]
  · rw [toPoly_toZMod]
    exact h2

end ShortestVectorLIP.Factoring
