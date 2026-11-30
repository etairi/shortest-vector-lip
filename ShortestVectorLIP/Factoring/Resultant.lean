import ShortestVectorLIP.Factoring.PolyList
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
(`Cslib.LinearAlgebra.bareissElim`, `rationalElim`), whose intermediate entries are bounded by the
Hadamard/factorial bound `stageEntryBound`:

* **The resultant** ([vzGG, Sect. 6.3]): `R(f, g)` is the determinant of Mathlib's Sylvester matrix
  `Polynomial.sylvester f g m n` (Mathlib's `Polynomial.resultant`). `resAbs f g m n` runs Bareiss
  elimination on that matrix (`sylTable`) and returns `|det|` (`resAbs_eq`). The algorithm (3.5)
  only needs `|R(f, f′)|` (the test `R = 0` and the primes dividing `R`), so the sign is not
  computed. `discrResAbs f` is `|R(f, f′)|` with the formal degrees `n` and `n − 1` of [LLL82],
  and equals `|lc(f) · disc(f)|` (`discrResAbs_eq_discr`, from Mathlib's `resultant_deriv`).
* **The squarefree part and the gcd** (the linear combination map `(s, t) ↦ s f + t f′` of
  [vzGG, Lemma 6.13, Thm. 6.14], with the degree bounds of the subresultant matrices of
  [vzGG, Sect. 6.10, Cor. 6.49]): for `k = 1, 2, …` the kernel of the map on `deg s < k`,
  `deg t ≤ k` (`sqfMatrix f k`, computed by `rationalElim`) is nonzero for the first time at
  `k = deg(f / gcd(f, f′))`, and then every kernel vector has `t = c · f/gcd(f, f′)` with
  `c ∈ ℚˣ` (`sqfDeg_spec`). Clearing denominators and taking the primitive part gives `f₀`
  (`sqfPart`), and `g = f / f₀` by exact division (`sqfDecomp`).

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
  (Mignotte): the coefficients of `f₀` and `g` are at most `2^n ‖f‖₁`; `sqfKer_entry_bound`: the
  entries of the kernel vectors; `sqfDecompOps_le`: `O((n + |f|)⁴)` operations.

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

/-- Solutions of `s F + t F′ = 0` (`F ≠ 0`, `(s, t) ≠ 0`): `t ≠ 0` and `F / gcd(F, F′)` divides
`t`. -/
theorem sqf_t_ne_zero_and_dvd {K : Type*} [Field K] [DecidableEq K] [CharZero K] {F : K[X]}
    (hn : 0 < F.natDegree) {s t : K[X]} (h : s * F + t * derivative F = 0) (hst : s ≠ 0 ∨ t ≠ 0) :
    t ≠ 0 ∧ F / gcd F (derivative F) ∣ t := by
  have hF : F ≠ 0 := ne_zero_of_natDegree_gt hn
  have hF' : derivative F ≠ 0 := by
    intro h0
    have := natDegree_derivative_eq_of_charZero hn
    rw [h0, natDegree_zero] at this
    have h1 : (derivative F).coeff (F.natDegree - 1) ≠ 0 := by
      rw [coeff_derivative, Nat.sub_add_cancel hn]
      exact mul_ne_zero (by rw [← leadingCoeff]; exact leadingCoeff_ne_zero.2 hF)
        (Nat.cast_add_one_ne_zero _)
    rw [h0, coeff_zero] at h1
    exact h1 rfl
  have ht : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_mul, add_zero] at h
    rcases mul_eq_zero.1 h with hs | hs
    · rcases hst with hst | hst
      · exact hst hs
      · exact hst ht0
    · exact hF hs
  refine ⟨ht, ?_⟩
  set G := gcd F (derivative F)
  have hG0 : G ≠ 0 := fun h => hF ((gcd_eq_zero_iff _ _).1 h).1
  have h1 : G * (F / G) = F := EuclideanDomain.mul_div_cancel' hG0 (gcd_dvd_left _ _)
  have h2 : G * (derivative F / G) = derivative F :=
    EuclideanDomain.mul_div_cancel' hG0 (gcd_dvd_right _ _)
  have hcop : IsCoprime (F / G) (derivative F / G) := isCoprime_div_gcd_div_gcd hF'
  have h3 : G * (s * (F / G) + t * (derivative F / G)) = 0 := by
    rw [← h] at *
    calc G * (s * (F / G) + t * (derivative F / G)) = s * (G * (F / G)) + t * (G * (derivative F / G)) := by
          ring
      _ = s * F + t * derivative F := by rw [h1, h2]
  have h4 : s * (F / G) + t * (derivative F / G) = 0 := (mul_eq_zero.1 h3).resolve_left hG0
  have h5 : F / G ∣ t * (derivative F / G) :=
    ⟨-s, by linear_combination h4⟩
  exact hcop.dvd_of_dvd_mul_right h5

/-- The pair `(F′/G, −F/G)` solves `s F + t F′ = 0`, with `deg(F′/G) + 1 = deg(F/G)`. -/
theorem sqf_solution {K : Type*} [Field K] [DecidableEq K] [CharZero K] {F : K[X]} (hn : 0 < F.natDegree) :
    derivative F / gcd F (derivative F) * F + -(F / gcd F (derivative F)) * derivative F = 0 ∧
      (derivative F / gcd F (derivative F)).natDegree + 1 =
        (F / gcd F (derivative F)).natDegree := by
  have hF : F ≠ 0 := ne_zero_of_natDegree_gt hn
  set G := gcd F (derivative F)
  have hG0 : G ≠ 0 := fun h => hF ((gcd_eq_zero_iff _ _).1 h).1
  have h1 : G * (F / G) = F := EuclideanDomain.mul_div_cancel' hG0 (gcd_dvd_left _ _)
  have h2 : G * (derivative F / G) = derivative F :=
    EuclideanDomain.mul_div_cancel' hG0 (gcd_dvd_right _ _)
  refine ⟨?_, ?_⟩
  · calc derivative F / G * F + -(F / G) * derivative F
        = derivative F / G * (G * (F / G)) - F / G * (G * (derivative F / G)) := by
          rw [h1, h2]; ring
      _ = 0 := by ring
  · have hd := natDegree_derivative_eq_of_charZero hn
    have hF0 : F / G ≠ 0 := fun h => hF (by rw [← h1, h, mul_zero])
    have hF'0 : derivative F / G ≠ 0 := by
      intro h
      have : derivative F = 0 := by rw [← h2, h, mul_zero]
      rw [this, natDegree_zero] at hd
      have h1' : (derivative F).coeff (F.natDegree - 1) ≠ 0 := by
        rw [coeff_derivative, Nat.sub_add_cancel hn]
        exact mul_ne_zero (by rw [← leadingCoeff]; exact leadingCoeff_ne_zero.2 hF)
          (Nat.cast_add_one_ne_zero _)
      rw [this, coeff_zero] at h1'
      exact h1' rfl
    have e1 := congrArg natDegree h1
    have e2 := congrArg natDegree h2
    rw [natDegree_mul hG0 hF0] at e1
    rw [natDegree_mul hG0 hF'0, hd] at e2
    omega

/-- Entry `(i, j)` of the matrix of the map `(s, t) ↦ s f + t f′` on `deg s < k`, `deg t ≤ k`:
column `j < k` holds the coefficients of `X^j f`, column `k + j` those of `X^j f′`. -/
def sqfEntry (f : List ℤ) (k i j : ℕ) : ℚ :=
  if j < k then (if j ≤ i then ((f.getD (i - j) 0 : ℤ) : ℚ) else 0)
  else (if j - k ≤ i then (((derivL f).getD (i - (j - k)) 0 : ℤ) : ℚ) else 0)

/-- The `(deg f + k) × (k + (k + 1))` matrix of `(s, t) ↦ s f + t f′`, as a rational table. -/
def sqfMatrix (f : List ℤ) (k : ℕ) : RatTable :=
  ⟨deg f + k, k + (k + 1), (List.range (deg f + k)).map fun i =>
    (List.range (k + (k + 1))).map fun j => sqfEntry f k i j⟩

theorem sqfMatrix_apply (f : List ℤ) (k : ℕ) (i : Fin (deg f + k)) (j : Fin (k + (k + 1))) :
    (sqfMatrix f k).toMatrix i j = sqfEntry f k i j := by
  simp [RatTable.toMatrix_apply, RatTable.entry, sqfMatrix, List.getD_eq_getElem?_getD]

/-- The polynomial `s` of a vector `x`: its first `k` entries. -/
noncomputable def sqfS (k : ℕ) (x : Fin (k + (k + 1)) → ℚ) : ℚ[X] :=
  ∑ j : Fin k, C (x (Fin.castAdd (k + 1) j)) * X ^ (j : ℕ)

/-- The polynomial `t` of a vector `x`: its last `k + 1` entries. -/
noncomputable def sqfT (k : ℕ) (x : Fin (k + (k + 1)) → ℚ) : ℚ[X] :=
  ∑ j : Fin (k + 1), C (x (Fin.natAdd k j)) * X ^ (j : ℕ)

/-- The rational polynomial of an integer list. -/
noncomputable abbrev toPolyQ (f : List ℤ) : ℚ[X] := (toPoly f).map (Int.castRingHom ℚ)

theorem coeff_sqfS_mul_add (k : ℕ) (x : Fin (k + (k + 1)) → ℚ) (P Q : ℚ[X]) (i : ℕ) :
    (sqfS k x * P + sqfT k x * Q).coeff i =
      ∑ j : Fin k, x (Fin.castAdd (k + 1) j) * (if (j : ℕ) ≤ i then P.coeff (i - j) else 0) +
        ∑ j : Fin (k + 1), x (Fin.natAdd k j) * (if (j : ℕ) ≤ i then Q.coeff (i - j) else 0) := by
  rw [coeff_add, sqfS, sqfT, Finset.sum_mul, Finset.sum_mul, finsetSum_coeff, finsetSum_coeff]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']

/-- The matrix of `sqfMatrix f k` computes the coefficients of `s f + t f′`. -/
theorem sqfMatrix_mulVec (f : List ℤ) (k : ℕ) (x : Fin (k + (k + 1)) → ℚ) (i : Fin (deg f + k)) :
    ((sqfMatrix f k).toMatrix *ᵥ x) i =
      (sqfS k x * toPolyQ f + sqfT k x * derivative (toPolyQ f)).coeff i := by
  rw [coeff_sqfS_mul_add]
  simp only [Matrix.mulVec, dotProduct]
  show ∑ j : Fin (k + (k + 1)), (sqfMatrix f k).toMatrix i j * x j = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [sqfMatrix_apply, mul_comm, sqfEntry, Fin.val_castAdd, ite_eq_left j.isLt]
    congr 1
    split_ifs
    · rw [toPolyQ, coeff_map, coeff_toPoly, eq_intCast]
    · rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ¬ (k + (j : ℕ) < k) := by omega
    rw [sqfMatrix_apply, mul_comm, sqfEntry, Fin.val_natAdd, ite_eq_right h1,
      Nat.add_sub_cancel_left]
    congr 1
    split_ifs
    · rw [toPolyQ, derivative_map, coeff_map, ← toPoly_derivL, coeff_toPoly, eq_intCast]
    · rfl

theorem natDegree_toPolyQ (f : List ℤ) : (toPolyQ f).natDegree = deg f := by
  rw [toPolyQ, natDegree_map_eq_of_injective (RingHom.injective_int _), deg_eq]

/-- **The kernel of `sqfMatrix f k`** is the set of `(s, t)` with `s f + t f′ = 0`. -/
theorem sqfMatrix_mulVec_eq_zero_iff {f : List ℤ} (hn : 0 < deg f) (k : ℕ)
    (x : Fin (k + (k + 1)) → ℚ) :
    (sqfMatrix f k).toMatrix *ᵥ x = 0 ↔
      sqfS k x * toPolyQ f + sqfT k x * derivative (toPolyQ f) = 0 := by
  constructor
  · intro h
    ext i
    rw [coeff_zero]
    by_cases hi : i < deg f + k
    · rw [← sqfMatrix_mulVec f k x ⟨i, hi⟩, h]
      rfl
    · rw [coeff_sqfS_mul_add]
      have hdeg := natDegree_toPolyQ f
      have hdeg' := natDegree_derivative_le (toPolyQ f)
      rw [hdeg] at hdeg'
      have e1 : ∑ j : Fin k, x (Fin.castAdd (k + 1) j) *
          (if (j : ℕ) ≤ i then (toPolyQ f).coeff (i - j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have : (j : ℕ) < k := j.isLt
        rw [ite_eq_left (by omega), coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega), mul_zero]
      have e2 : ∑ j : Fin (k + 1), x (Fin.natAdd k j) *
          (if (j : ℕ) ≤ i then (derivative (toPolyQ f)).coeff (i - j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
        rw [ite_eq_left (by omega), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      rw [e1, e2, add_zero]
  · intro h
    funext i
    have := sqfMatrix_mulVec f k x i
    rw [h, coeff_zero] at this
    exact this

/-- A polynomial of degree below `k` is the sum of its first `k` monomials. -/
theorem sum_fin_C_coeff_mul_X_pow {K : Type*} [Semiring K] {P : K[X]} {k : ℕ}
    (hP : P.natDegree < k) : ∑ j : Fin k, C (P.coeff j) * X ^ (j : ℕ) = P := by
  ext i
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Fin.sum_univ_eq_sum_range (fun j => if i = j then P.coeff j else 0) k, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]

theorem coeff_sqfS (k : ℕ) (x : Fin (k + (k + 1)) → ℚ) (j : Fin k) :
    (sqfS k x).coeff j = x (Fin.castAdd (k + 1) j) := by
  rw [sqfS, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j (fun b _ hb => ite_eq_right (fun h => hb (Fin.ext h.symm)))
    (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl]

theorem coeff_sqfT (k : ℕ) (x : Fin (k + (k + 1)) → ℚ) (j : Fin (k + 1)) :
    (sqfT k x).coeff j = x (Fin.natAdd k j) := by
  rw [sqfT, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j (fun b _ hb => ite_eq_right (fun h => hb (Fin.ext h.symm)))
    (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl]

/-- A vector with `s = 0` and `t = 0` is zero. -/
theorem sqf_eq_zero_of {k : ℕ} {x : Fin (k + (k + 1)) → ℚ} (hs : sqfS k x = 0) (ht : sqfT k x = 0) :
    x = 0 := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    have := coeff_sqfS k x j
    rw [hs, coeff_zero] at this
    exact this.symm
  | right j =>
    have := coeff_sqfT k x j
    rw [ht, coeff_zero] at this
    exact this.symm

theorem natDegree_sqfT_le (k : ℕ) (x : Fin (k + (k + 1)) → ℚ) : (sqfT k x).natDegree ≤ k := by
  have := degree_sum_fin_lt (fun j : Fin (k + 1) => x (Fin.natAdd k j))
  rw [← sqfT] at this
  exact natDegree_le_of_degree_le (Order.le_of_lt_succ (by exact_mod_cast this))

/-- The kernel basis of `sqfMatrix f k` (cslib-frontier's `ratKernelBasis`, by Bareiss
elimination over `ℚ`). -/
def sqfKer (f : List ℤ) (k : ℕ) : List (List ℚ) := ratKernelBasis (sqfMatrix f k)

/-- The vectors of `sqfKer f k` are nonzero kernel vectors, and if there are none the kernel is
zero (cslib-frontier's `rationalElim_spec`). -/
theorem sqfKer_spec (f : List ℤ) (k : ℕ) :
    (∀ v ∈ sqfKer f k, (sqfMatrix f k).toMatrix *ᵥ (fun j => v.getD j 0) = 0 ∧
      (fun j : Fin (k + (k + 1)) => v.getD j 0) ≠ 0) ∧
    (sqfKer f k = [] → ∀ x, (sqfMatrix f k).toMatrix *ᵥ x = 0 → x = 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hli, hspan⟩ := rationalElim_spec (sqfMatrix f k)
  have hK : sqfKer f k = (rationalElim (sqfMatrix f k)).kernelBasis := rfl
  rw [hK]
  refine ⟨fun v hv => ?_, fun h x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hmem : (fun j : Fin (sqfMatrix f k).numCols =>
        ((rationalElim (sqfMatrix f k)).kernelBasis[i]'hi).getD j 0) ∈
        LinearMap.ker (sqfMatrix f k).toMatrix.mulVecLin := by
      rw [← hspan]
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have hne := hli.ne_zero (⟨i, hi⟩ : Fin (rationalElim (sqfMatrix f k)).kernelBasis.length)
    exact ⟨LinearMap.mem_ker.1 hmem, hne⟩
  · have hmem : x ∈ LinearMap.ker (sqfMatrix f k).toMatrix.mulVecLin := LinearMap.mem_ker.2 hx
    rw [← hspan] at hmem
    have : Set.range (fun idx : Fin (rationalElim (sqfMatrix f k)).kernelBasis.length =>
        fun j : Fin (sqfMatrix f k).numCols =>
          ((rationalElim (sqfMatrix f k)).kernelBasis[idx.val]).getD j.val 0) = ∅ := by
      rw [Set.range_eq_empty_iff]
      rw [h]
      exact Fin.isEmpty'
    rw [this, Submodule.span_empty, Submodule.mem_bot] at hmem
    exact hmem

/-- The degree of the squarefree part: the first `k ∈ [1, deg f]` with a nonzero kernel. -/
def sqfDeg (f : List ℤ) : ℕ :=
  ((List.range' 1 (deg f)).find? (fun k => !(sqfKer f k).isEmpty)).getD (deg f)

/-- The `t`-part (entries `k, …, 2k`) of a kernel vector at `k`. -/
def sqfTList (v : List ℚ) (k : ℕ) : List ℚ := (List.range (k + 1)).map fun j => v.getD (k + j) 0

theorem toPoly_sqfTList (v : List ℚ) (k : ℕ) :
    toPoly (sqfTList v k) = sqfT k (fun j => v.getD j 0) := by
  ext i
  rw [coeff_toPoly]
  by_cases hi : i < k + 1
  · rw [show i = ((⟨i, hi⟩ : Fin (k + 1)) : ℕ) from rfl, coeff_sqfT]
    simp [sqfTList, List.getD_eq_getElem?_getD, hi]
  · rw [List.getD_eq_default _ _ (by simp [sqfTList]; omega),
      coeff_eq_zero_of_natDegree_lt ((natDegree_sqfT_le k _).trans_lt (by omega))]

/-- **The squarefree part** `f₀ = f / gcd(f, f′)` of [LLL82, (3.5)], primitive with positive
leading coefficient: the `t`-part of the first kernel vector at `k = sqfDeg f`, with denominators
cleared (cslib-frontier's `clearRow`) and content removed. -/
def sqfPart (f : List ℤ) : List ℤ :=
  primPartZ (clearRow (sqfTList ((sqfKer f (sqfDeg f)).headD []) (sqfDeg f)))

/-- **The first step of (3.5)**: `(f₀, g)`; `(f, [1])` if `R(f, f′) ≠ 0`, and otherwise
`f₀ = sqfPart f` and `g = f / f₀` (exact division). -/
def sqfDecomp (f : List ℤ) : List ℤ × List ℤ :=
  if discrResAbs f = 0 then (sqfPart f, divExactZ f (sqfPart f)) else (f, [1])

theorem map_toPoly_clearRow (l : List ℚ) :
    (toPoly (clearRow l)).map (Int.castRingHom ℚ) = C (rowDenomProd l : ℚ) * toPoly l := by
  ext n
  rw [coeff_map, coeff_toPoly, coeff_C_mul, coeff_toPoly]
  by_cases hn : n < l.length
  · have hn' : n < (clearRow l).length := by simpa [clearRow] using hn
    rw [List.getD_eq_getElem _ _ hn', List.getD_eq_getElem _ _ hn]
    simp only [clearRow, List.getElem_map, eq_intCast]
    exact cast_clearRow_mem (List.getElem_mem hn)
  · have hn' : ¬ n < (clearRow l).length := by simpa [clearRow] using hn
    rw [List.getD_eq_default _ _ (not_lt.1 hn'), List.getD_eq_default _ _ (not_lt.1 hn)]
    simp

/-- **`sqfDeg f` is the degree of `f / gcd(f, f′)`**, and the first kernel vector there has
`t = c · f / gcd(f, f′)` with `c ≠ 0`. -/
theorem sqfDeg_spec {f : List ℤ} (hn : 0 < deg f) :
    sqfDeg f = (toPolyQ f / gcd (toPolyQ f) (derivative (toPolyQ f))).natDegree ∧
      ∃ c : ℚ, c ≠ 0 ∧ toPoly (sqfTList ((sqfKer f (sqfDeg f)).headD []) (sqfDeg f)) =
        C c * (toPolyQ f / gcd (toPolyQ f) (derivative (toPolyQ f))) := by
  set F := toPolyQ f with hF
  have hnF : 0 < F.natDegree := by rw [natDegree_toPolyQ]; exact hn
  set G := gcd F (derivative F) with hG
  set d := (F / G).natDegree with hd
  obtain ⟨hsol, hdeg⟩ := sqf_solution hnF
  rw [← hG] at hsol hdeg
  have hF0 : F ≠ 0 := ne_zero_of_natDegree_gt hnF
  have hd1 : 1 ≤ d := by omega
  have hdn : d ≤ deg f := by
    rw [← natDegree_toPolyQ, ← hF]
    have hG0 : G ≠ 0 := fun h => hF0 ((gcd_eq_zero_iff _ _).1 h).1
    exact natDegree_le_of_dvd (Dvd.intro_left G (EuclideanDomain.mul_div_cancel' hG0
      (gcd_dvd_left _ _))) hF0
  -- no kernel below `d`
  have hlow : ∀ k, k < d → sqfKer f k = [] := by
    intro k hk
    by_contra hne
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨h1, h2⟩ := (sqfKer_spec f k).1 v hv
    replace h1 := (sqfMatrix_mulVec_eq_zero_iff hn k (fun j => v.getD j 0)).1 h1
    have hst : sqfS k (fun j => v.getD j 0) ≠ 0 ∨ sqfT k (fun j => v.getD j 0) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h2 (sqf_eq_zero_of hc.1 hc.2)
    obtain ⟨ht, hdvd⟩ := sqf_t_ne_zero_and_dvd hnF h1 hst
    rw [← hG] at hdvd
    have := natDegree_le_of_dvd hdvd ht
    have := natDegree_sqfT_le k (fun j => v.getD j 0)
    omega
  -- a kernel vector at `d`
  set x₀ : Fin (d + (d + 1)) → ℚ :=
    Fin.append (fun j : Fin d => (derivative F / G).coeff j) (fun j : Fin (d + 1) => (-(F / G)).coeff j)
    with hx₀
  have hs₀ : sqfS d x₀ = derivative F / G := by
    rw [sqfS]
    simp only [hx₀, Fin.append_left]
    exact sum_fin_C_coeff_mul_X_pow (by omega)
  have ht₀ : sqfT d x₀ = -(F / G) := by
    rw [sqfT]
    simp only [hx₀, Fin.append_right]
    exact sum_fin_C_coeff_mul_X_pow (by rw [natDegree_neg]; omega)
  have hFG0 : F / G ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    omega
  have hker₀ : (sqfMatrix f d).toMatrix *ᵥ x₀ = 0 := by
    rw [sqfMatrix_mulVec_eq_zero_iff hn, hs₀, ht₀, ← hF]
    exact hsol
  have hx₀0 : x₀ ≠ 0 := by
    intro h
    rw [h] at ht₀
    have : sqfT d 0 = 0 := by simp [sqfT]
    rw [this] at ht₀
    exact hFG0 (neg_eq_zero.1 ht₀.symm)
  have hne : sqfKer f d ≠ [] := fun h => hx₀0 ((sqfKer_spec f d).2 h x₀ hker₀)
  -- the search returns `d`
  have hfind : sqfDeg f = d := by
    have : (List.range' 1 (deg f)).find? (fun k => !(sqfKer f k).isEmpty) = some d := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simpa using hne, d - 1, by simp; omega, by simp; omega, fun j hj => ?_⟩
      simp only [List.getElem_range', Bool.not_not]
      rw [hlow (1 + 1 * j) (by omega)]
      rfl
    rw [sqfDeg, this, Option.getD_some]
  refine ⟨hfind, ?_⟩
  rw [hfind]
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  have hhead : (sqfKer f d).headD [] ∈ sqfKer f d := by
    cases hl : sqfKer f d with
    | nil => exact absurd hl hne
    | cons a l => simp
  obtain ⟨h1, h2⟩ := (sqfKer_spec f d).1 _ hhead
  replace h1 := (sqfMatrix_mulVec_eq_zero_iff hn d
    (fun j => ((sqfKer f d).headD []).getD j 0)).1 h1
  have hst : sqfS d (fun j => ((sqfKer f d).headD []).getD j 0) ≠ 0 ∨
      sqfT d (fun j => ((sqfKer f d).headD []).getD j 0) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h2 (sqf_eq_zero_of hc.1 hc.2)
  obtain ⟨ht, hdvd⟩ := sqf_t_ne_zero_and_dvd hnF h1 hst
  rw [toPoly_sqfTList]
  set t := sqfT d (fun j => ((sqfKer f d).headD []).getD j 0)
  obtain ⟨w, hw⟩ := hdvd
  rw [← hG] at hw
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, mul_zero] at hw
    exact ht hw
  have hdw := congrArg natDegree hw
  rw [natDegree_mul hFG0 hw0] at hdw
  have hwle : w.natDegree = 0 := by
    have htle : t.natDegree ≤ d := natDegree_sqfT_le d _
    omega
  refine ⟨w.coeff 0, ?_, ?_⟩
  · intro h0
    apply hw0
    rw [eq_C_of_natDegree_eq_zero hwle, h0, C_0]
  · have hwC : w = C (w.coeff 0) := eq_C_of_natDegree_eq_zero hwle
    rw [hw]
    conv_lhs => rw [hwC]
    rw [mul_comm]

/-- **Specification of `sqfPart`**: `f₀ = sqfPart f` is primitive with positive leading
coefficient, of positive degree, and `f₀ = c · f / gcd(f, f′)` over `ℚ` with `c ≠ 0`. -/
theorem sqfPart_spec {f : List ℤ} (hn : 0 < deg f) :
    (toPoly (sqfPart f)).IsPrimitive ∧ 0 < lead (sqfPart f) ∧
      ∃ c : ℚ, c ≠ 0 ∧ toPolyQ (sqfPart f) =
        C c * (toPolyQ f / gcd (toPolyQ f) (derivative (toPolyQ f))) := by
  obtain ⟨-, c, hc, hct⟩ := sqfDeg_spec hn
  set L := sqfTList ((sqfKer f (sqfDeg f)).headD []) (sqfDeg f) with hL
  set F := toPolyQ f
  set F₀ := F / gcd F (derivative F)
  have hnF : 0 < F.natDegree := by rw [natDegree_toPolyQ]; exact hn
  have hF₀ : F₀ ≠ 0 := by
    intro h
    have := (sqf_solution hnF).2
    rw [show F / gcd F (derivative F) = F₀ from rfl, h, natDegree_zero] at this
    omega
  have hD : (rowDenomProd L : ℚ) ≠ 0 := by exact_mod_cast (rowDenomProd_pos L).ne'
  have hclear : (toPoly (clearRow L)).map (Int.castRingHom ℚ) = C ((rowDenomProd L : ℚ) * c) * F₀ := by
    rw [map_toPoly_clearRow, hct, C_mul, mul_assoc]
  have hcl0 : toPoly (clearRow L) ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hclear
    exact (mul_ne_zero (C_ne_zero.2 (mul_ne_zero hD hc)) hF₀) hclear.symm
  obtain ⟨heq, hprim, hpos⟩ := primPartZ_spec hcl0
  refine ⟨hprim, hpos, ((primSign (clearRow L) : ℚ))⁻¹ * ((rowDenomProd L : ℚ) * c), ?_, ?_⟩
  · have := primSign_ne_zero hcl0
    exact mul_ne_zero (inv_ne_zero (by exact_mod_cast this)) (mul_ne_zero hD hc)
  · have hσ : ((primSign (clearRow L) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast primSign_ne_zero hcl0
    have h2 := congrArg (Polynomial.map (Int.castRingHom ℚ)) heq
    rw [hclear, Polynomial.map_mul, map_C, eq_intCast] at h2
    rw [sqfPart, ← hL, toPolyQ, C_mul, mul_assoc, h2, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hσ, C_1,
      one_mul]

theorem discrResAbs_ne_zero_iff {l : List ℤ} (hn : 0 < deg l) :
    discrResAbs l ≠ 0 ↔ Squarefree (toPolyQ l) := by
  rw [discrResAbs_eq, Ne, Int.natAbs_eq_zero, ← Ne, resultant_deriv_ne_zero_iff (by rwa [← deg_eq])]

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
  unfold sqfDecomp
  split_ifs with hR
  · -- `R(f, f′) = 0`
    obtain ⟨hP, -, c, hc, hPq⟩ := sqfPart_spec hn
    set P := toPoly (sqfPart f)
    set F := toPolyQ f
    have hnF : 0 < F.natDegree := by rw [natDegree_toPolyQ]; exact hn
    have hF0 : F ≠ 0 := ne_zero_of_natDegree_gt hnF
    set G := gcd F (derivative F) with hG
    have hG0 : G ≠ 0 := fun h => hF0 ((gcd_eq_zero_iff _ _).1 h).1
    have hFG : G * (F / G) = F := EuclideanDomain.mul_div_cancel' hG0 (gcd_dvd_left _ _)
    have hF₀0 : F / G ≠ 0 := fun h => hF0 (by rw [← hFG, h, mul_zero])
    have hdF₀ := (sqf_solution hnF).2
    rw [← hG] at hdF₀
    have hcu : IsUnit (C c) := isUnit_C.2 (Ne.isUnit hc)
    have hPF : P ∣ toPoly f := by
      rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hP]
      show toPolyQ (sqfPart f) ∣ F
      rw [hPq]
      exact hcu.mul_left_dvd.2 (Dvd.intro_left G hFG)
    have hP0 : P ≠ 0 := hP.ne_zero
    have hdecomp : toPoly f = P * toPoly (divExactZ f (sqfPart f)) := by
      rw [divExactZ_spec hP0 hPF, mul_comm]
    set g := toPoly (divExactZ f (sqfPart f))
    have hdeg : 0 < deg (sqfPart f) := by
      rw [← natDegree_toPolyQ, hPq, natDegree_C_mul hc]
      omega
    have hsq : Squarefree (toPolyQ (sqfPart f)) := by
      rw [hPq, (associated_unit_mul_left (F / G) (C c) hcu).squarefree_iff]
      exact squarefree_div_gcd_derivative hF0
    have hgprim : g.IsPrimitive := isPrimitive_of_dvd hf (Dvd.intro_left P hdecomp.symm)
    -- `g = c⁻¹ G` over `ℚ`
    have hgq : G = C c * g.map φ := by
      have h1 : F = toPolyQ (sqfPart f) * g.map φ := by
        rw [hFq, hdecomp, Polynomial.map_mul]
      rw [hPq] at h1
      have h2 : (F / G) * G = (F / G) * (C c * g.map φ) := by
        rw [mul_comm, hFG]
        nth_rw 1 [h1]
        ring
      exact mul_left_cancel₀ hF₀0 h2
    have hGg : G ∣ g.map φ := ⟨C c⁻¹, by
      rw [hgq, mul_comm (C c), mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, mul_one]⟩
    refine ⟨hdecomp, hP, hdeg, hsq, (discrResAbs_ne_zero_iff hdeg).2 hsq,
      Dvd.intro_left P hdecomp.symm, ?_, ?_⟩
    · rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hgprim, ← hFq']
      exact (Dvd.intro_left _ hgq.symm).trans (gcd_dvd_right _ _)
    · intro d hd1 hd2
      have hdprim : d.IsPrimitive := isPrimitive_of_dvd hf hd1
      rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hdprim]
      have h1 : d.map φ ∣ F := by rw [hFq]; exact Polynomial.map_dvd φ hd1
      have h2 : d.map φ ∣ derivative F := by rw [hFq']; exact Polynomial.map_dvd φ hd2
      exact (dvd_gcd h1 h2).trans hGg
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

/-! ### Sizes and operation counts of the first step -/

/-- Entries of the kernel vectors: by cslib-frontier's `rationalElim_entry_bounds`, numerators and
denominators are at most `stageEntryBound (deg f + k) (2k + 1) (2^{(2k+2) b})` when
`|f| · |a| ≤ 2^b` for every entry `a` of `f` (which bounds the entries of `f′` as well). -/
theorem sqfKer_entry_bound (f : List ℤ) (k b : ℕ)
    (hb : ∀ a ∈ f, (f.length : ℤ) * |a| ≤ 2 ^ b) :
    ∀ v ∈ sqfKer f k, ∀ q ∈ v,
      q.num.natAbs ≤ stageEntryBound (deg f + k) (k + (k + 1)) (2 ^ ((k + (k + 1) + 1) * b)) ∧
      q.den ≤ stageEntryBound (deg f + k) (k + (k + 1)) (2 ^ ((k + (k + 1) + 1) * b)) := by
  have hfb : ∀ m, |f.getD m 0| ≤ 2 ^ b := by
    intro m
    by_cases hm : m < f.length
    · rw [List.getD_eq_getElem _ _ hm]
      have h1 := hb _ (List.getElem_mem hm)
      have h2 : (1 : ℤ) ≤ f.length := by exact_mod_cast (show 1 ≤ f.length by omega)
      nlinarith [abs_nonneg f[m]]
    · rw [List.getD_eq_default _ _ (not_lt.1 hm), abs_zero]
      positivity
  have hdb : ∀ m, |(derivL f).getD m 0| ≤ 2 ^ b := by
    intro m
    rw [derivL, getD_derivLAux]
    by_cases hm : m < f.tail.length
    · rw [List.getD_eq_getElem _ _ hm, abs_mul]
      have hmem : f.tail[m] ∈ f := List.mem_of_mem_tail (List.getElem_mem hm)
      have h1 := hb _ hmem
      have h2 : |(((1 + m : ℕ) : ℤ))| ≤ f.length := by
        rw [abs_of_nonneg (by positivity)]
        have : m + 1 < f.length := by rw [List.length_tail] at hm; omega
        exact_mod_cast (show 1 + m ≤ f.length by omega)
      calc |f.tail[m]| * |(((1 + m : ℕ) : ℤ))| ≤ |f.tail[m]| * f.length :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = (f.length : ℤ) * |f.tail[m]| := mul_comm _ _
        _ ≤ 2 ^ b := h1
    · rw [List.getD_eq_default _ _ (not_lt.1 hm), zero_mul, abs_zero]
      positivity
  have hent : ∀ i : Fin (sqfMatrix f k).numRows, ∀ j : Fin (sqfMatrix f k).numCols,
      ((sqfMatrix f k).toMatrix i j).num.natAbs ≤ 2 ^ b ∧
        ((sqfMatrix f k).toMatrix i j).den ≤ 2 ^ b := by
    intro i j
    rw [sqfMatrix_apply f k i j]
    have hz : ∀ z : ℤ, |z| ≤ 2 ^ b → ((z : ℚ).num.natAbs ≤ 2 ^ b ∧ (z : ℚ).den ≤ 2 ^ b) := by
      intro z hz
      rw [Rat.num_intCast, Rat.den_intCast]
      refine ⟨?_, Nat.one_le_two_pow⟩
      have : (z.natAbs : ℤ) ≤ 2 ^ b := by rw [Int.natCast_natAbs]; exact hz
      exact_mod_cast this
    have h0 : ((0 : ℚ).num.natAbs ≤ 2 ^ b ∧ (0 : ℚ).den ≤ 2 ^ b) := by
      simp [Nat.one_le_two_pow]
    unfold sqfEntry
    split_ifs
    · exact hz _ (hfb _)
    · exact h0
    · exact hz _ (hdb _)
    · exact h0
  have := (rationalElim_entry_bounds (sqfMatrix f k) hent).2
  intro v hv q hq
  exact this v hv q hq

/-- Operation count of cslib-frontier's `rationalElim` on an `r × c` rational table: clearing the
row denominators (`3 r c`), Bareiss elimination, and the kernel vectors (`c (c + r)`). -/
def ratElimOps (r c : ℕ) : ℕ := 3 * r * c + bareissOps r c + c * (c + r)

/-- Operation count of the squarefree part for `deg f ≤ n`: at most `n` kernel computations on
tables of at most `2n` rows and `2n + 1` columns, the extraction and clearing of the `t`-part
(`(n + 1)(n + 3)`), and the primitive part. -/
def sqfPartOps (n : ℕ) : ℕ :=
  n * ratElimOps (2 * n) (2 * n + 1) + (n + 1) * (n + 3) + primPartZOps (n + 1)

/-- Operation count of `sqfDecomp f` for `deg f ≤ n` and `f.length ≤ L`: the derivative and the
degree (`3 L`), `|R(f, f′)|` by Bareiss elimination, then the squarefree part and the exact
division `f / f₀`. -/
def sqfDecompOps (n L : ℕ) : ℕ :=
  3 * L + resAbsOps n n + sqfPartOps n + divExactZOps L (n + 1)

/-- **The first step costs `O((n + L)⁴)` operations**. -/
theorem sqfDecompOps_le (n L : ℕ) : sqfDecompOps n L ≤ 300 * (n + L + 1) ^ 4 := by
  unfold sqfDecompOps resAbsOps sqfPartOps ratElimOps bareissOps primPartZOps divExactZOps
    divStepOps
  have hn : n ≤ n + L + 1 := by omega
  have hL : L ≤ n + L + 1 := by omega
  set N := n + L + 1 with hN
  have h1 : 1 ≤ N := by omega
  have e1 : (n + n) * (n + n + 4 * (n + n) * (n + n)) + 1 ≤ 2 * N * (2 * N + 16 * N * N) + 1 := by
    have := Nat.mul_le_mul (Nat.add_le_add hn hn)
      (Nat.add_le_add (Nat.add_le_add hn hn) (Nat.mul_le_mul (Nat.mul_le_mul_left 4
        (Nat.add_le_add hn hn)) (Nat.add_le_add hn hn)))
    nlinarith
  have e2 : n * (3 * (2 * n) * (2 * n + 1) + (2 * n + 1) * (2 * n + 4 * (2 * n) * (2 * n + 1)) +
      (2 * n + 1) * (2 * n + 1 + 2 * n)) ≤
      N * (3 * (2 * N) * (2 * N + 1) + (2 * N + 1) * (2 * N + 4 * (2 * N) * (2 * N + 1)) +
      (2 * N + 1) * (2 * N + 1 + 2 * N)) := by
    apply Nat.mul_le_mul hn
    gcongr
  have e3 : (n + 1) * (n + 3) + (3 * (n + 1) + 2) ≤ (N + 1) * (N + 3) + (3 * (N + 1) + 2) := by
    gcongr
  have e4 : n + 1 + L * (5 * L + 2 * (n + 1) + 1 + 2) ≤ N + 1 + N * (5 * N + 2 * (N + 1) + 1 + 2) := by
    gcongr
  have e5 : 3 * L ≤ 3 * N := by omega
  have hN4 : N ≤ N ^ 4 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
  have hN2 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
  have hN3 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
  nlinarith [e1, e2, e3, e4, e5, hN4, hN2, hN3]

end ShortestVectorLIP.Factoring
