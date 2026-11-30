import Mathlib

/-!
# Gram–Schmidt orthogonalization ([LLL82, §1, (1.2)–(1.3) and (1.24)–(1.29)])

A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
coefficients*, Math. Ann. 261 (1982) 515–534, §1 ("Reduced bases for lattices").

This file is the first part of a self-contained library for §1 of [LLL82]; it imports only Mathlib.

## Setting and indexing

Vectors are functions `Fin m → K` over a linearly ordered field `K` (`ℚ` and `ℝ` are the intended
instances), with the ordinary inner product `v ⬝ᵥ w` (Mathlib's `dotProduct`). A family of `n`
vectors is a function `b : Fin n → Fin m → K`. [LLL82] number vectors from `1`; here they are
numbered from `0`: **LLL82's `b_i` is `b (i - 1)`**, its `b_i*` is `gso b (i - 1)` and its `μ_ij` is
`mu b (i - 1) (j - 1)`. The determinants `d_i` are indexed by a *count* (the number of leading vectors
involved), which agrees with [LLL82]: **LLL82's `d_i` is `gsDet b i`**.

## Statements of [LLL82]

* **(1.2)–(1.3).** "The vectors `b_i*` (`1 ≤ i ≤ n`) and the real numbers `μ_ij` (`1 ≤ j < i ≤ n`) are
  inductively defined by `b_i* = b_i − ∑_{j=1}^{i−1} μ_ij b_j*`, `μ_ij = (b_i, b_j*)/(b_j*, b_j*)`."
  These are `gso` and `mu` (`gso_eq`, and `mu` is (1.3) by definition). The definitions are total:
  if some `b_j* = 0` then `μ_ij = 0` (division by zero), and all identities below still hold.
* "`b_i*` is the projection of `b_i` on the orthogonal complement of `∑_{j<i} ℝ b_j`, and
  `∑_{j<i} ℝ b_j = ∑_{j<i} ℝ b_j*`. It follows that `b_1*, …, b_n*` is an orthogonal basis of `ℝⁿ`":
  `gso_orthogonal`, `b_dot_gso_of_lt`, `gso_mem_span`, `b_mem_span_gso`, `gso_eq_of` (the
  projection characterization), and `linearIndependent_iff_gso_ne_zero`.
* **(1.24)–(1.25).** "`d_i = det((b_j, b_l))_{1≤j,l≤i}` … It is easily checked that
  `d_i = ∏_{j=1}^{i} |b_j*|²`." Here `d_i` is *defined* by the product (1.25), `gsDet`, and (1.24) is
  the theorem `gsDet_eq_det_gram`.
* **(1.27)–(1.29)** (for integral vectors, `b_i ∈ ℤᵐ`): "`|b_i*|² = d_i/d_{i−1}`,
  `d_{i−1} b_i* ∈ L ⊂ ℤⁿ`, `d_j μ_ij ∈ ℤ`", and the remark after (1.29) that
  `d_{i−1}(b_k − ∑_{j<i} μ_kj b_j*) ∈ ℤⁿ` for `i ≤ k`. These are `gsDet_succ` (1.27),
  `gsDet_smul_gso_int` (1.28), `gsDet_mul_mu_int` (1.29) and the general
  `gsDet_smul_proj_int` for the projection `proj b l v = v − ∑_{j<l} ((v, b_j*)/B_j) b_j*` of an
  arbitrary integral vector `v`. The proof is LLL82's: Cramer's rule for the system
  `(b_i, b_l) = ∑_j λ_ij (b_j, b_l)` with matrix the Gram matrix of determinant `d_{i−1}`
  (here through the adjugate, so no invertibility is needed).

## Main definitions

* `gso b i` (`b_i*`), `mu b i j` (`μ_ij`), `gsNormSq b i` (`B_i = |b_i*|²`), `gsDet b l` (`d_l`),
  `gram b` (the Gram matrix), `proj b l v`, and `toK z` (an integral family viewed over `K`).
-/

namespace ShortestVectorLIP.LLL

open Matrix Finset

section Basic

variable {K : Type*} [Field K] {n m : ℕ}

/-- **[LLL82, (1.2)–(1.3)]** The Gram–Schmidt vectors `b_i*`, defined inductively by
`b_i* = b_i − ∑_{j<i} μ_ij b_j*` with `μ_ij = (b_i, b_j*)/(b_j*, b_j*)` (0-indexed: LLL82's `b_i*` is
`gso b (i - 1)`). -/
def gso (b : Fin n → Fin m → K) (i : Fin n) : Fin m → K :=
  b i - ∑ j : Finset.Iio i, ((b i ⬝ᵥ gso b j) / (gso b j ⬝ᵥ gso b j)) • gso b j
termination_by i.val
decreasing_by have h := Finset.mem_Iio.1 j.2; exact h

/-- **[LLL82, (1.3)]** The Gram–Schmidt coefficient `μ_ij = (b_i, b_j*)/(b_j*, b_j*)` (defined for all
`i, j`; [LLL82] use it for `j < i`). -/
def mu (b : Fin n → Fin m → K) (i j : Fin n) : K :=
  (b i ⬝ᵥ gso b j) / (gso b j ⬝ᵥ gso b j)

/-- `B_i = |b_i*|²`, the squared length of the `i`-th Gram–Schmidt vector (the `B_i` of Fig. 1 of
[LLL82]). -/
def gsNormSq (b : Fin n → Fin m → K) (i : Fin n) : K :=
  gso b i ⬝ᵥ gso b i

/-- **[LLL82, (1.2)]** `b_i* = b_i − ∑_{j<i} μ_ij b_j*`. -/
theorem gso_eq (b : Fin n → Fin m → K) (i : Fin n) :
    gso b i = b i - ∑ j ∈ Finset.Iio i, mu b i j • gso b j := by
  rw [gso]
  congr 1
  exact Finset.sum_coe_sort (Finset.Iio i) (fun j => mu b i j • gso b j)

/-- (1.2) rearranged: `b_i = b_i* + ∑_{j<i} μ_ij b_j*`. -/
theorem b_eq_gso_add (b : Fin n → Fin m → K) (i : Fin n) :
    b i = gso b i + ∑ j ∈ Finset.Iio i, mu b i j • gso b j := by
  rw [gso_eq b i, sub_add_cancel]

/-- For a pairwise orthogonal family `g`, `(∑ c_i g_i, ∑ c'_i g_i) = ∑ c_i c'_i (g_i, g_i)`. -/
theorem sum_smul_dot_sum_smul_of_orthogonal {ι : Type*} [Fintype ι] (g : ι → Fin m → K)
    (hg : ∀ i j, i ≠ j → g i ⬝ᵥ g j = 0) (c c' : ι → K) :
    (∑ i, c i • g i) ⬝ᵥ (∑ j, c' j • g j) = ∑ i, c i * c' i * (g i ⬝ᵥ g i) := by
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  · intro j _ hji
    rw [smul_dotProduct, dotProduct_smul, hg i j (Ne.symm hji), smul_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- A vector orthogonal to a set is orthogonal to its span. -/
theorem dot_eq_zero_of_mem_span {S : Set (Fin m → K)} {v w : Fin m → K}
    (hv : v ∈ Submodule.span K S) (hw : ∀ u ∈ S, u ⬝ᵥ w = 0) : v ⬝ᵥ w = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hw x hx
  | zero => exact zero_dotProduct w
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The inner product `(v, v)` is nonnegative. -/
theorem dot_self_nonneg (v : Fin m → K) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- `(v, v) = 0` only for `v = 0`. -/
theorem dot_self_eq_zero {v : Fin m → K} : v ⬝ᵥ v = 0 ↔ v = 0 := dotProduct_self_eq_zero

theorem gsNormSq_nonneg (b : Fin n → Fin m → K) (i : Fin n) : 0 ≤ gsNormSq b i :=
  dot_self_nonneg _

theorem gso_eq_zero_iff (b : Fin n → Fin m → K) (i : Fin n) :
    gso b i = 0 ↔ gsNormSq b i = 0 :=
  dot_self_eq_zero.symm

/-- `μ_ij B_j = (b_i, b_j*)` (also when `B_j = 0`). -/
theorem mu_mul_gsNormSq (b : Fin n → Fin m → K) (i j : Fin n) :
    mu b i j * gsNormSq b j = b i ⬝ᵥ gso b j := by
  by_cases h : gsNormSq b j = 0
  · have h0 : gso b j = 0 := dot_self_eq_zero.1 h
    simp [mu, h0]
  · unfold mu
    exact div_mul_cancel₀ _ h

/-- The Gram–Schmidt vectors are pairwise orthogonal ([LLL82, §1]). -/
theorem gso_dot_gso_of_lt (b : Fin n → Fin m → K) (i : Fin n) :
    ∀ j < i, gso b i ⬝ᵥ gso b j = 0 := by
  induction i using WellFoundedLT.induction
  next i ih =>
    intro j hji
    rw [gso_eq b i, sub_dotProduct, sum_dotProduct]
    have hs : ∑ t ∈ Finset.Iio i, (mu b i t • gso b t) ⬝ᵥ gso b j = mu b i j * gsNormSq b j := by
      rw [Finset.sum_eq_single j]
      · rw [smul_dotProduct, smul_eq_mul]
        rfl
      · intro t ht htj
        rw [smul_dotProduct]
        rcases lt_or_gt_of_ne htj with h | h
        · rw [dotProduct_comm, ih j hji t h, smul_zero]
        · rw [ih t (Finset.mem_Iio.1 ht) j h, smul_zero]
      · intro h
        exact absurd (Finset.mem_Iio.2 hji) h
    rw [hs, mu_mul_gsNormSq, sub_self]

/-- **Orthogonality.** `(b_i*, b_j*) = 0` for `i ≠ j`. -/
theorem gso_orthogonal (b : Fin n → Fin m → K) {i j : Fin n} (h : i ≠ j) :
    gso b i ⬝ᵥ gso b j = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [dotProduct_comm]
    exact gso_dot_gso_of_lt b j i h
  · exact gso_dot_gso_of_lt b i j h

/-- `(b_j, b_i*) = 0` for `j < i`: `b_i*` is orthogonal to the earlier basis vectors. -/
theorem b_dot_gso_of_lt (b : Fin n → Fin m → K) {i j : Fin n} (h : j < i) :
    b j ⬝ᵥ gso b i = 0 := by
  rw [b_eq_gso_add b j, add_dotProduct, sum_dotProduct, gso_orthogonal b (ne_of_lt h),
    Finset.sum_eq_zero, add_zero]
  intro t ht
  rw [smul_dotProduct, gso_orthogonal b (ne_of_lt (lt_trans (Finset.mem_Iio.1 ht) h)), smul_zero]

/-- `(b_i, b_i*) = B_i`. -/
theorem b_dot_gso_self (b : Fin n → Fin m → K) (i : Fin n) :
    b i ⬝ᵥ gso b i = gsNormSq b i := by
  rw [b_eq_gso_add b i, add_dotProduct, sum_dotProduct, Finset.sum_eq_zero, add_zero]
  · rfl
  · intro t ht
    rw [smul_dotProduct, gso_orthogonal b (ne_of_lt (Finset.mem_Iio.1 ht)), smul_zero]

/-- `μ_ij = 0` for `i < j`. -/
theorem mu_eq_zero_of_lt (b : Fin n → Fin m → K) {i j : Fin n} (h : i < j) : mu b i j = 0 := by
  simp [mu, b_dot_gso_of_lt b h]

/-- `μ_ii = 1` when `b_i* ≠ 0`. -/
theorem mu_self (b : Fin n → Fin m → K) {i : Fin n} (h : gsNormSq b i ≠ 0) : mu b i i = 1 := by
  unfold mu
  rw [b_dot_gso_self]
  exact div_self h

theorem mu_self_smul_gso (b : Fin n → Fin m → K) (i : Fin n) : mu b i i • gso b i = gso b i := by
  by_cases h : gsNormSq b i = 0
  · rw [dot_self_eq_zero.1 h, smul_zero]
  · rw [mu_self b h, one_smul]

theorem mu_self_sq_mul (b : Fin n → Fin m → K) (i : Fin n) :
    mu b i i ^ 2 * gsNormSq b i = gsNormSq b i := by
  by_cases h : gsNormSq b i = 0
  · rw [h, mul_zero]
  · rw [mu_self b h, one_pow, one_mul]

/-- `b_i = ∑_j μ_ij b_j*` (sum over all `j`; `μ_ii b_i* = b_i*` and `μ_ij = 0` for `j > i`). -/
theorem b_eq_sum_mu (b : Fin n → Fin m → K) (i : Fin n) : b i = ∑ j, mu b i j • gso b j := by
  have h1 : ∑ j ∈ Finset.Iic i, mu b i j • gso b j = ∑ j, mu b i j • gso b j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    rw [Finset.mem_Iic, not_le] at hj
    rw [mu_eq_zero_of_lt b hj, zero_smul]
  rw [← h1, ← Finset.insert_Iio, Finset.sum_insert Finset.notMem_Iio_self, mu_self_smul_gso]
  exact b_eq_gso_add b i

/-- `|b_i|² = ∑_j μ_ij² B_j`. -/
theorem dot_b_self (b : Fin n → Fin m → K) (i : Fin n) :
    b i ⬝ᵥ b i = ∑ j, mu b i j ^ 2 * gsNormSq b j := by
  conv_lhs => rw [b_eq_sum_mu b i]
  rw [sum_smul_dot_sum_smul_of_orthogonal _ (fun _ _ h => gso_orthogonal b h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq]
  rfl

/-- `|b_i|² = B_i + ∑_{j<i} μ_ij² B_j` (used in the proof of (1.6) in [LLL82]). -/
theorem dot_b_self_eq (b : Fin n → Fin m → K) (i : Fin n) :
    b i ⬝ᵥ b i = gsNormSq b i + ∑ j ∈ Finset.Iio i, mu b i j ^ 2 * gsNormSq b j := by
  rw [dot_b_self]
  have h1 : ∑ j ∈ Finset.Iic i, mu b i j ^ 2 * gsNormSq b j = ∑ j, mu b i j ^ 2 * gsNormSq b j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    rw [Finset.mem_Iic, not_le] at hj
    rw [mu_eq_zero_of_lt b hj]
    ring
  rw [← h1, ← Finset.insert_Iio, Finset.sum_insert Finset.notMem_Iio_self, mu_self_sq_mul]

/-- `B_i ≤ |b_i|²`: the Gram–Schmidt vector is a projection of `b_i`. -/
theorem gsNormSq_le_dot_self (b : Fin n → Fin m → K) (i : Fin n) : gsNormSq b i ≤ b i ⬝ᵥ b i := by
  rw [dot_b_self_eq]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg (sq_nonneg _) (gsNormSq_nonneg b j)

end Basic

section Span

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n m : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `b_i* ∈ ∑_{j ≤ i} K b_j`. -/
theorem gso_mem_span (b : Fin n → Fin m → K) (i : Fin n) :
    gso b i ∈ Submodule.span K (b '' Set.Iic i) := by
  induction i using WellFoundedLT.induction
  next i ih =>
    rw [gso_eq b i]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨i, le_refl i, rfl⟩)
      (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_)
    have hj' := Finset.mem_Iio.1 hj
    exact Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 hj'.le)) (ih j hj')

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `b_i ∈ ∑_{j ≤ i} K b_j*`. -/
theorem b_mem_span_gso (b : Fin n → Fin m → K) (i : Fin n) :
    b i ∈ Submodule.span K (gso b '' Set.Iic i) := by
  rw [b_eq_gso_add b i]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨i, le_refl i, rfl⟩)
    (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  exact ⟨j, (Finset.mem_Iio.1 hj).le, rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `b_i − b_i* ∈ ∑_{j<i} K b_j`. -/
theorem b_sub_gso_mem_span (b : Fin n → Fin m → K) (i : Fin n) :
    b i - gso b i ∈ Submodule.span K (b '' Set.Iio i) := by
  rw [gso_eq b i, sub_sub_cancel]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  exact Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iio.2 (Finset.mem_Iio.1 hj)))
    (gso_mem_span b j)

/-- **The projection characterization of `b_i*`** ([LLL82, §1]: "`b_i*` is the projection of `b_i`
on the orthogonal complement of `∑_{j<i} ℝ b_j`"): if `b_i − v ∈ ∑_{j<i} K b_j` and `v ⊥ b_j` for all
`j < i`, then `v = b_i*`. -/
theorem gso_eq_of (b : Fin n → Fin m → K) (i : Fin n) (v : Fin m → K)
    (h1 : b i - v ∈ Submodule.span K (b '' Set.Iio i)) (h2 : ∀ j < i, b j ⬝ᵥ v = 0) :
    gso b i = v := by
  have hw : gso b i - v ∈ Submodule.span K (b '' Set.Iio i) := by
    have : gso b i - v = (b i - v) - (b i - gso b i) := by abel
    rw [this]
    exact Submodule.sub_mem _ h1 (b_sub_gso_mem_span b i)
  have horth : ∀ u ∈ b '' Set.Iio i, u ⬝ᵥ (gso b i - v) = 0 := by
    rintro u ⟨j, hj, rfl⟩
    rw [dotProduct_sub, b_dot_gso_of_lt b hj, h2 j hj, sub_self]
  exact sub_eq_zero.1 (dot_self_eq_zero.1 (dot_eq_zero_of_mem_span hw horth))

/-- `b_i*` depends only on `b_0, …, b_i`. -/
theorem gso_congr {b b' : Fin n → Fin m → K} {i : Fin n} (h : ∀ j ≤ i, b' j = b j) :
    gso b' i = gso b i := by
  apply gso_eq_of
  · have himg : b' '' Set.Iio i = b '' Set.Iio i :=
      Set.image_congr fun j hj => h j (le_of_lt hj)
    rw [himg, h i le_rfl]
    exact b_sub_gso_mem_span b i
  · intro j hj
    rw [h j hj.le]
    exact b_dot_gso_of_lt b hj

theorem gsNormSq_congr {b b' : Fin n → Fin m → K} {i : Fin n} (h : ∀ j ≤ i, b' j = b j) :
    gsNormSq b' i = gsNormSq b i := by
  unfold gsNormSq
  rw [gso_congr h]

/-- `μ_ij` depends only on `b_i` and `b_0, …, b_j`. -/
theorem mu_congr {b b' : Fin n → Fin m → K} {i j : Fin n} (hi : b' i = b i)
    (h : ∀ t ≤ j, b' t = b t) : mu b' i j = mu b i j := by
  unfold mu
  rw [gso_congr h, hi]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If `b_i* = 0` then `b_i` depends linearly on the earlier vectors. Hence the Gram–Schmidt vectors of a
linearly independent family are nonzero. -/
theorem gso_ne_zero_of_linearIndependent {b : Fin n → Fin m → K} (hb : LinearIndependent K b)
    (i : Fin n) : gso b i ≠ 0 := by
  intro h0
  have hmem : b i ∈ Submodule.span K (b '' Set.Iio i) := by
    have := b_sub_gso_mem_span b i
    rwa [h0, sub_zero] at this
  exact hb.notMem_span_image (s := Set.Iio i) (lt_irrefl i) hmem

/-- A family whose Gram–Schmidt vectors are all nonzero is linearly independent. -/
theorem linearIndependent_of_gso_ne_zero {b : Fin n → Fin m → K} (h : ∀ i, gso b i ≠ 0) :
    LinearIndependent K b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  obtain ⟨i0, hi0⟩ := not_forall.1 hne
  set S := Finset.univ.filter (fun i => g i ≠ 0) with hSdef
  have hS : S.Nonempty := ⟨i0, by simp [S, hi0]⟩
  set t := S.max' hS with htdef
  have ht : g t ≠ 0 := (Finset.mem_filter.1 (S.max'_mem hS)).2
  have hbig : ∀ i, t < i → g i = 0 := fun i hi => by
    by_contra hgi
    exact absurd (S.le_max' i (by simp [S, hgi])) (not_le.2 hi)
  have hdot : (∑ i, g i • b i) ⬝ᵥ gso b t = g t * gsNormSq b t := by
    rw [sum_dotProduct, Finset.sum_eq_single t]
    · rw [smul_dotProduct, b_dot_gso_self, smul_eq_mul]
    · intro i _ hit
      rcases lt_or_gt_of_ne hit with h' | h'
      · rw [smul_dotProduct, b_dot_gso_of_lt b h', smul_zero]
      · rw [hbig i h', zero_smul, zero_dotProduct]
    · intro h'
      exact absurd (Finset.mem_univ t) h'
  rw [hg, zero_dotProduct] at hdot
  have hB : gsNormSq b t ≠ 0 := fun h' => h t (dot_self_eq_zero.1 h')
  rcases mul_eq_zero.1 hdot.symm with h' | h'
  · exact ht h'
  · exact hB h'

/-- A family is linearly independent iff all its Gram–Schmidt vectors are nonzero ([LLL82, §1]:
"`b_1*, …, b_n*` is an orthogonal basis"). -/
theorem linearIndependent_iff_gso_ne_zero {b : Fin n → Fin m → K} :
    LinearIndependent K b ↔ ∀ i, gso b i ≠ 0 :=
  ⟨gso_ne_zero_of_linearIndependent, linearIndependent_of_gso_ne_zero⟩

/-- For a linearly independent family, every `B_i = |b_i*|²` is positive. -/
theorem gsNormSq_pos {b : Fin n → Fin m → K} (hb : LinearIndependent K b) (i : Fin n) :
    0 < gsNormSq b i := by
  refine lt_of_le_of_ne (gsNormSq_nonneg b i) (Ne.symm ?_)
  intro h
  exact gso_ne_zero_of_linearIndependent hb i ((gso_eq_zero_iff b i).2 h)

end Span

section Determinant

variable {K : Type*} [Field K] {n m : ℕ}

/-- The Gram matrix `((b_i, b_j))_{i,j}`. -/
def gram (b : Fin n → Fin m → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => b i ⬝ᵥ b j

/-- `B_i` extended by `1` beyond the family (an `ℕ`-indexed helper for products). -/
def gsNormSqNat (b : Fin n → Fin m → K) (i : ℕ) : K :=
  if h : i < n then gsNormSq b ⟨i, h⟩ else 1

/-- **[LLL82, (1.25)]** `d_l = ∏_{j=1}^{l} |b_j*|²` (0-indexed: the product of `B_j` over
`j < l`). [LLL82] define `d_l` by (1.24); here (1.25) is the definition and (1.24) is
`gsDet_eq_det_gram`. For `l ≥ n` this is `d_n`. -/
def gsDet (b : Fin n → Fin m → K) (l : ℕ) : K :=
  ∏ i ∈ Finset.range l, gsNormSqNat b i

theorem gsDet_zero (b : Fin n → Fin m → K) : gsDet b 0 = 1 := by
  simp [gsDet]

/-- **[LLL82, (1.27)]** `d_{l+1} = d_l B_l`, i.e. `|b_l*|² = d_{l+1}/d_l` (0-indexed). -/
theorem gsDet_succ (b : Fin n → Fin m → K) {l : ℕ} (h : l < n) :
    gsDet b (l + 1) = gsDet b l * gsNormSq b ⟨l, h⟩ := by
  rw [gsDet, Finset.prod_range_succ]
  simp [gsNormSqNat, h, gsDet]

/-- `d_l` only involves `B_j` for `j < l`. -/
theorem gsDet_congr {b b' : Fin n → Fin m → K} {l : ℕ}
    (h : ∀ j : Fin n, j.val < l → gsNormSq b' j = gsNormSq b j) : gsDet b' l = gsDet b l := by
  refine Finset.prod_congr rfl fun i hi => ?_
  unfold gsNormSqNat
  split_ifs with h'
  · exact h ⟨i, h'⟩ (Finset.mem_range.1 hi)
  · rfl

/-- The first `l` vectors of the family. -/
def prefixFam (b : Fin n → Fin m → K) (l : ℕ) (hl : l ≤ n) : Fin l → Fin m → K :=
  fun s => b (Fin.castLE hl s)

omit [Field K] in
theorem prefixFam_image_Iio (b : Fin n → Fin m → K) {l : ℕ} (hl : l ≤ n) (s : Fin l) :
    prefixFam b l hl '' Set.Iio s = b '' Set.Iio (Fin.castLE hl s) := by
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Fin.castLE hl t, ht, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    have hj' : j.val < s.val := hj
    exact ⟨⟨j.val, lt_trans hj' s.2⟩, hj', rfl⟩

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- `det((b_i, b_j)) = ∏ B_i` for the whole family ((1.24)–(1.25) with `i = n`). -/
theorem det_gram_eq_prod (b : Fin n → Fin m → K) : (gram b).det = ∏ i, gsNormSq b i := by
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => if j = i then 1 else mu b i j with hM
  set Q : Matrix (Fin n) (Fin m) K := Matrix.of fun i => gso b i with hQ
  set P : Matrix (Fin n) (Fin m) K := Matrix.of fun i => b i with hPdef
  have hP : P = M * Q := by
    ext i c
    rw [Matrix.mul_apply]
    have hsum : ∑ j, M i j • gso b j = b i := by
      rw [b_eq_sum_mu b i]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji
        simp only [hM, Matrix.of_apply, ite_true]
        rw [one_smul, mu_self_smul_gso]
      · simp only [hM, Matrix.of_apply, hji, ite_false]
    have := congrFun hsum c
    rw [Finset.sum_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [hPdef, hQ, Matrix.of_apply]
    exact this.symm
  have hG : gram b = P * Pᵀ := by
    ext i j
    simp [gram, P, Matrix.mul_apply, dotProduct]
  have hD : Q * Qᵀ = Matrix.diagonal (gsNormSq b) := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal, gsNormSq, dotProduct, Q]
    · rw [Matrix.diagonal_apply_ne _ hij]
      have := gso_orthogonal b hij
      simpa [dotProduct, Q] using this
  have hMdet : M.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M ?_]
    · simp [M]
    · intro i j hij
      have hij' : i < j := hij
      simp only [hM, Matrix.of_apply, (ne_of_lt hij').symm, ite_false]
      exact mu_eq_zero_of_lt b hij'
  rw [hG, hP, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hD, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, hMdet, Matrix.det_diagonal, one_mul, mul_one]

theorem gsDet_nonneg (b : Fin n → Fin m → K) (l : ℕ) : 0 ≤ gsDet b l := by
  refine Finset.prod_nonneg fun i _ => ?_
  unfold gsNormSqNat
  split_ifs
  · exact gsNormSq_nonneg _ _
  · exact zero_le_one

/-- For a linearly independent family all `d_l` are positive. -/
theorem gsDet_pos {b : Fin n → Fin m → K} (hb : LinearIndependent K b) (l : ℕ) : 0 < gsDet b l := by
  refine Finset.prod_pos fun i _ => ?_
  unfold gsNormSqNat
  split_ifs
  · exact gsNormSq_pos hb _
  · exact zero_lt_one

/-- The Gram–Schmidt vectors of a prefix are the prefix of the Gram–Schmidt vectors. -/
theorem gso_prefixFam (b : Fin n → Fin m → K) {l : ℕ} (hl : l ≤ n) (s : Fin l) :
    gso (prefixFam b l hl) s = gso b (Fin.castLE hl s) := by
  apply gso_eq_of
  · rw [prefixFam_image_Iio]
    exact b_sub_gso_mem_span b _
  · intro t ht
    exact b_dot_gso_of_lt b (show Fin.castLE hl t < Fin.castLE hl s from ht)

/-- **[LLL82, (1.24)]** `d_l = det((b_j, b_t))_{1 ≤ j, t ≤ l}`, the Gram determinant of
`b_1, …, b_l` ("It is easily checked that `d_i = ∏_{j=1}^{i} |b_j*|²`", (1.25)). -/
theorem gsDet_eq_det_gram (b : Fin n → Fin m → K) {l : ℕ} (hl : l ≤ n) :
    gsDet b l = (gram (prefixFam b l hl)).det := by
  rw [det_gram_eq_prod, gsDet, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun s _ => ?_
  have hs : (s : ℕ) < n := lt_of_lt_of_le s.2 hl
  simp only [gsNormSqNat, hs, ↓reduceDIte]
  unfold gsNormSq
  rw [gso_prefixFam]
  rfl

/-- `d_n` is the Gram determinant of the whole family. -/
theorem gsDet_eq_det_gram_self (b : Fin n → Fin m → K) : gsDet b n = (gram b).det := by
  rw [det_gram_eq_prod, gsDet, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp [gsNormSqNat]

/-- For `n = m` (a lattice of full rank, as in [LLL82]), `d_n = det(b_1, …, b_n)² = d(L)²` ((1.1)
and (1.24)). -/
theorem gsDet_eq_det_sq (b : Fin n → Fin n → K) : gsDet b n = (Matrix.of b).det ^ 2 := by
  rw [gsDet_eq_det_gram_self]
  have : gram b = Matrix.of b * (Matrix.of b)ᵀ := by
    ext i j
    simp [gram, Matrix.mul_apply, dotProduct]
  rw [this, Matrix.det_mul, Matrix.det_transpose, sq]

end Determinant

section Integrality

variable {K : Type*} [Field K] {n m : ℕ}

/-- An integral family `z : Fin n → ℤᵐ` viewed as a family of vectors over `K`. -/
def toK (z : Fin n → Fin m → ℤ) : Fin n → Fin m → K :=
  fun i c => (z i c : K)

/-- An integral vector viewed over `K`. -/
def vecK (w : Fin m → ℤ) : Fin m → K :=
  fun c => (w c : K)

theorem toK_apply (z : Fin n → Fin m → ℤ) (i : Fin n) : (toK z i : Fin m → K) = vecK (z i) := rfl

theorem vecK_dot (v w : Fin m → ℤ) : (vecK v ⬝ᵥ vecK w : K) = ((v ⬝ᵥ w : ℤ) : K) := by
  simp [vecK, dotProduct]

theorem vecK_sub (v w : Fin m → ℤ) : (vecK (v - w) : Fin m → K) = vecK v - vecK w := by
  ext c
  simp [vecK]

theorem vecK_smul (a : ℤ) (v : Fin m → ℤ) : (vecK (a • v) : Fin m → K) = (a : K) • vecK v := by
  ext c
  simp [vecK]

theorem vecK_sum {ι : Type*} (s : Finset ι) (v : ι → Fin m → ℤ) :
    (vecK (∑ i ∈ s, v i) : Fin m → K) = ∑ i ∈ s, vecK (v i) := by
  ext c
  simp [vecK]

/-- The orthogonal projection of `v` on the orthogonal complement of `∑_{j<l} K b_j`:
`proj b l v = v − ∑_{j<l} ((v, b_j*)/B_j) b_j*` (0-indexed; for `v = b_k` this is the vector
`b_k − ∑_{j<l} μ_kj b_j*` of the remark after (1.29) in [LLL82]). -/
def proj (b : Fin n → Fin m → K) (l : ℕ) (v : Fin m → K) : Fin m → K :=
  v - ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < l),
    ((v ⬝ᵥ gso b j) / gsNormSq b j) • gso b j

theorem filter_lt_eq_Iio (i : Fin n) :
    Finset.univ.filter (fun j : Fin n => j.val < i.val) = Finset.Iio i := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  exact Iff.rfl

/-- The integer Gram matrix of the first `l` vectors of an integral family. -/
def gramZ (z : Fin n → Fin m → ℤ) (l : ℕ) (hl : l ≤ n) : Matrix (Fin l) (Fin l) ℤ :=
  Matrix.of fun s t => z (Fin.castLE hl s) ⬝ᵥ z (Fin.castLE hl t)

theorem gram_prefix_toK (z : Fin n → Fin m → ℤ) {l : ℕ} (hl : l ≤ n) :
    gram (prefixFam (toK z : Fin n → Fin m → K) l hl) = (gramZ z l hl).map (Int.cast : ℤ → K) := by
  ext s t
  simp [gram, gramZ, prefixFam, toK, dotProduct]

variable [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `b_i* = proj b i b_i`. -/
theorem gso_eq_proj (b : Fin n → Fin m → K) (i : Fin n) : gso b i = proj b i.val (b i) := by
  rw [gso_eq, proj, filter_lt_eq_Iio]
  rfl

/-- `proj b l v ⊥ b_j*` for `j < l`. -/
theorem proj_dot_gso (b : Fin n → Fin m → K) (l : ℕ) (v : Fin m → K) {j : Fin n}
    (hj : j.val < l) : proj b l v ⬝ᵥ gso b j = 0 := by
  rw [proj, sub_dotProduct, sum_dotProduct, Finset.sum_eq_single j]
  · rw [smul_dotProduct, smul_eq_mul]
    by_cases h : gsNormSq b j = 0
    · have h0 : gso b j = 0 := dot_self_eq_zero.1 h
      simp [h0]
    · unfold gsNormSq at h ⊢
      rw [div_mul_cancel₀ _ h, sub_self]
  · intro t _ htj
    rw [smul_dotProduct, gso_orthogonal b htj, smul_zero]
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) h

/-- `proj b l v ⊥ b_t` for `t < l`. -/
theorem proj_dot_b (b : Fin n → Fin m → K) (l : ℕ) (v : Fin m → K) {t : Fin n}
    (ht : t.val < l) : proj b l v ⬝ᵥ b t = 0 := by
  rw [dotProduct_comm]
  refine dot_eq_zero_of_mem_span (b_mem_span_gso b t) ?_
  rintro u ⟨j, hj, rfl⟩
  rw [dotProduct_comm]
  exact proj_dot_gso b l v (lt_of_le_of_lt (Fin.le_def.1 hj) ht)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `v − proj b l v ∈ ∑_{j<l} K b_j`. -/
theorem sub_proj_mem_span (b : Fin n → Fin m → K) {l : ℕ} (hl : l ≤ n) (v : Fin m → K) :
    v - proj b l v ∈ Submodule.span K (Set.range (prefixFam b l hl)) := by
  rw [proj, sub_sub_cancel]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  have hj' : j.val < l := (Finset.mem_filter.1 hj).2
  refine Submodule.span_mono ?_ (gso_mem_span b j)
  rintro u ⟨t, ht, rfl⟩
  have ht' : t.val < l := lt_of_le_of_lt (Fin.le_def.1 ht) hj'
  exact ⟨⟨t.val, ht'⟩, by simp [prefixFam]⟩

/-- **[LLL82, (1.24)] for integral vectors**: `d_l` is the integer `det` of the integer Gram matrix. -/
theorem gsDet_toK (z : Fin n → Fin m → ℤ) {l : ℕ} (hl : l ≤ n) :
    gsDet (toK z : Fin n → Fin m → K) l = ((gramZ z l hl).det : K) := by
  rw [gsDet_eq_det_gram _ hl, gram_prefix_toK]
  exact (RingHom.map_det (Int.castRingHom K) (gramZ z l hl)).symm

/-- **[LLL82, remark after (1.29)]** For an integral family `b` and an integral vector `v`,
`d_l · proj b l v ∈ ℤᵐ` (the integer vector is explicit: `d_l v − ∑_s (adj(G) c)_s b_s` with `G` the
integer Gram matrix of `b_1, …, b_l` and `c_s = (v, b_s)`; Cramer's rule). -/
theorem gsDet_smul_proj_int (z : Fin n → Fin m → ℤ) {l : ℕ} (hl : l ≤ n) (w : Fin m → ℤ) :
    ∃ y : Fin m → ℤ, gsDet (toK z : Fin n → Fin m → K) l • proj (toK z : Fin n → Fin m → K) l (vecK w) = vecK y := by
  set b : Fin n → Fin m → K := toK z with hb
  set bl := prefixFam b l hl with hbl
  set G := gramZ z l hl with hG
  set cZ : Fin l → ℤ := fun t => w ⬝ᵥ z (Fin.castLE hl t) with hcZ
  set yZ : Fin l → ℤ := G.adjugate *ᵥ cZ with hyZ
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (sub_proj_mem_span b hl (vecK w))
  -- `proj = v − ∑ x_s b_s`
  have hproj : proj b l (vecK w) = vecK w - ∑ s, x s • bl s := by
    rw [hx, sub_sub_cancel]
  -- the normal equations `G x = c`
  have hnormal : (G.map (Int.cast : ℤ → K)) *ᵥ x = fun t => ((cZ t : ℤ) : K) := by
    ext t
    have h0 : proj b l (vecK w) ⬝ᵥ b (Fin.castLE hl t) = 0 :=
      proj_dot_b b l (vecK w) (show (Fin.castLE hl t).val < l from t.2)
    rw [hproj, sub_dotProduct, sum_dotProduct] at h0
    have h1 : vecK w ⬝ᵥ b (Fin.castLE hl t) = ((cZ t : ℤ) : K) := by
      rw [hb, toK_apply, vecK_dot]
    rw [h1, sub_eq_zero] at h0
    rw [h0, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_dotProduct, smul_eq_mul, Matrix.map_apply, hG, gramZ, Matrix.of_apply, mul_comm]
    congr 1
    rw [hbl, prefixFam, hb, toK_apply, toK_apply, vecK_dot, dotProduct_comm]
  -- `det G · x = adj G · c`
  have hcramer : ((G.det : ℤ) : K) • x = fun s => ((yZ s : ℤ) : K) := by
    have h1 : (G.map (Int.cast : ℤ → K)).adjugate *ᵥ ((G.map (Int.cast : ℤ → K)) *ᵥ x) =
        ((G.det : ℤ) : K) • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      congr 1
      exact (RingHom.map_det (Int.castRingHom K) G).symm
    rw [← h1, hnormal]
    ext s
    have h3 : (G.map (Int.cast : ℤ → K)).adjugate = G.adjugate.map (Int.cast : ℤ → K) := by
      have := RingHom.map_adjugate (Int.castRingHom K) G
      simpa using this.symm
    rw [h3, hyZ]
    have h2 := RingHom.map_mulVec (Int.castRingHom K) G.adjugate cZ s
    exact h2.symm
  refine ⟨G.det • w - ∑ s, yZ s • z (Fin.castLE hl s), ?_⟩
  rw [gsDet_toK z hl, hproj, smul_sub, Finset.smul_sum, vecK_sub, vecK_smul, vecK_sum, ← hG]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul, vecK_smul]
  have := congrFun hcramer s
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [this, hbl, prefixFam, hb, toK_apply]

/-- **[LLL82, (1.28)]** For an integral family, `d_{i−1} b_i* ∈ ℤᵐ` (0-indexed: `d_i • b_i*`). -/
theorem gsDet_smul_gso_int (z : Fin n → Fin m → ℤ) (i : Fin n) :
    ∃ y : Fin m → ℤ, gsDet (toK z : Fin n → Fin m → K) i.val • gso (toK z : Fin n → Fin m → K) i = vecK y := by
  rw [gso_eq_proj, toK_apply]
  exact gsDet_smul_proj_int z (le_of_lt i.2) (z i)

/-- `d_l ∈ ℤ` for an integral family. -/
theorem gsDet_exists_int (z : Fin n → Fin m → ℤ) {l : ℕ} (hl : l ≤ n) :
    ∃ N : ℤ, gsDet (toK z : Fin n → Fin m → K) l = N :=
  ⟨_, gsDet_toK z hl⟩

/-- **[LLL82, (1.29)]** For an integral family, `d_j μ_ij ∈ ℤ` (0-indexed: `d_{j+1} μ_ij`):
`d_j μ_ij = d_{j−1} (b_i, b_j*) = (b_i, d_{j−1} b_j*)`. -/
theorem gsDet_mul_mu_int (z : Fin n → Fin m → ℤ) (i j : Fin n) :
    ∃ N : ℤ, gsDet (toK z : Fin n → Fin m → K) (j.val + 1) * mu (toK z : Fin n → Fin m → K) i j = N := by
  obtain ⟨y, hy⟩ := gsDet_smul_gso_int (K := K) z j
  refine ⟨z i ⬝ᵥ y, ?_⟩
  rw [gsDet_succ _ j.2, mul_assoc]
  have hj : (⟨j.val, j.2⟩ : Fin n) = j := rfl
  rw [hj, mul_comm (gsNormSq _ j), mu_mul_gsNormSq, ← smul_eq_mul, ← dotProduct_smul, hy,
    toK_apply, vecK_dot]

/-- The general integrality used by the integral initialization: for an integral family and integral
`v, w`, `d_l (proj b l v, w) ∈ ℤ`. -/
theorem gsDet_mul_proj_dot_int (z : Fin n → Fin m → ℤ) {l : ℕ} (hl : l ≤ n) (v w : Fin m → ℤ) :
    ∃ N : ℤ, gsDet (toK z : Fin n → Fin m → K) l * (proj (toK z : Fin n → Fin m → K) l (vecK v) ⬝ᵥ (vecK w : Fin m → K)) = N := by
  obtain ⟨y, hy⟩ := gsDet_smul_proj_int (K := K) z hl v
  refine ⟨y ⬝ᵥ w, ?_⟩
  rw [← smul_eq_mul, ← smul_dotProduct, hy, vecK_dot]

end Integrality

end ShortestVectorLIP.LLL
