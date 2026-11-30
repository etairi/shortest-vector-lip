import ShortestVectorLIP.LLL.Reduced

/-!
# The two elementary steps of the reduction algorithm ([LLL82, §1, (1.15)–(1.22)])

A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
coefficients*, Math. Ann. 261 (1982) 515–534, §1.

The basis reduction algorithm of [LLL82] changes the basis only by two kinds of steps. This file
describes how the Gram–Schmidt data `b_i*`, `μ_ij`, `B_i = |b_i*|²` and `d_i` change under each of
them; the algorithm itself is in `ShortestVectorLIP.LLL.Algorithm`. Indexing is from `0`.

## Size reduction (the step `(*)` of Fig. 1 and (1.18), (1.21))

"`b_k` is replaced by `b_k − r b_l`. The numbers `μ_kj` with `j < l` are then replaced by
`μ_kj − r μ_lj`, and `μ_kl` by `μ_kl − r`; the other `μ_ij` and all `b_i*` are unchanged."
Here `sizeRed b k l r` replaces `b_k` by `b_k − r b_l` for `l < k`:
* `gso_sizeRed`: all `b_i*` are unchanged (hence all `B_i` and `d_i`);
* `mu_sizeRed_self`: `μ_kj` becomes `μ_kj − r μ_lj` for every `j` (this is `μ_kj − r μ_lj` for `j < l`,
  `μ_kl − r` for `j = l` since `μ_ll = 1`, and `μ_kj` for `j > l` since `μ_lj = 0`);
* `mu_sizeRed_of_ne`: the other rows of `μ` are unchanged;
* `span_sizeRed`: for integer `r`, the lattice `∑ ℤ b_i` is unchanged.

## The exchange (case 1, (1.19), and the formulas (1.22))

"Let `b_1, …, b_n` be the current basis … The new basis `c_1, …, c_n` is given by `c_{k−1} = b_k`,
`c_k = b_{k−1}`, `c_i = b_i` for `i ≠ k − 1, k`." Here `exch b p k` with `p + 1 = k` (0-indexed, so
LLL82's `k − 1` is `p`). With `μ = μ_{k,k−1}` and `B = B_k + μ² B_{k−1}`, [LLL82] state:
* "`c*_{k−1} = b_k* + μ_{k,k−1} b*_{k−1}`" — `gso_exch_left`, and `|c*_{k−1}|² = B` —
  `gsNormSq_exch_left`;
* "`ν_{k,k−1} = μ_{k,k−1} |b*_{k−1}|²/|c*_{k−1}|²`, `c_k* = b*_{k−1} − ν_{k,k−1} c*_{k−1}`" —
  `mu_exch_right_left`, `gso_exch_right`; and `|c_k*|² = B_{k−1} B_k / B` (Fig. 1:
  `B_k := B_{k−1} B_k / B`) — `gsNormSq_exch_right`;
* "For `i ≠ k − 1, k` we have `c_i* = b_i*`" — `gso_exch_of_lt`, `gso_exch_of_gt`;
* "`ν_{i,k−1} = μ_{i,k−1} ν_{k,k−1} + μ_ik |b_k*|²/|c*_{k−1}|²`, `ν_ik = μ_{i,k−1} − μ_ik μ_{k,k−1}`"
  for `i > k` — `mu_exch_of_gt_left`, `mu_exch_of_gt_right`;
* "`ν_{k−1,j} = μ_kj`, `ν_kj = μ_{k−1,j}` for `1 ≤ j < k − 1`" — `mu_exch_left_of_lt`,
  `mu_exch_right_of_lt`; "and `ν_ij = μ_ij` if `1 ≤ j < i ≤ n`, `{i, j} ∩ {k − 1, k} = ∅`" —
  `mu_exch_of_lt_row`, `mu_exch_of_gt_other`;
* (proof of (1.26)) "`d_{k−1}` is replaced by `d_{k−1}·|c*_{k−1}|²/|b*_{k−1}|² = d_{k−2}·|c*_{k−1}|²`
  whereas the other `d_i` are unchanged" — `gsDet_exch_mid`, `gsDet_exch_of_le`, `gsDet_exch_of_gt`;
* the lattice is unchanged — `span_exch`.
-/

namespace ShortestVectorLIP.LLL

open Matrix Finset

section SizeRed

variable {K : Type*} [Field K] {n m : ℕ}

/-- **Size reduction** ([LLL82, (*) of Fig. 1]): `b_k := b_k − r b_l`. -/
def sizeRed (b : Fin n → Fin m → K) (k l : Fin n) (r : K) : Fin n → Fin m → K :=
  Function.update b k (b k - r • b l)

theorem sizeRed_apply_self (b : Fin n → Fin m → K) (k l : Fin n) (r : K) :
    sizeRed b k l r k = b k - r • b l :=
  Function.update_self _ _ _

theorem sizeRed_apply_of_ne (b : Fin n → Fin m → K) {k l i : Fin n} (r : K) (h : i ≠ k) :
    sizeRed b k l r i = b i :=
  Function.update_of_ne h _ _

/-- Size reduction with an integer `r` keeps the lattice `∑ ℤ b_i`. -/
theorem span_sizeRed (b : Fin n → Fin m → K) {k l : Fin n} (hlk : l ≠ k) (r : ℤ) :
    Submodule.span ℤ (Set.range (sizeRed b k l (r : K))) = Submodule.span ℤ (Set.range b) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨i, rfl⟩
    by_cases hi : i = k
    · subst hi
      rw [sizeRed_apply_self, Int.cast_smul_eq_zsmul]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    · rw [sizeRed_apply_of_ne b _ hi]
      exact Submodule.subset_span ⟨i, rfl⟩
  · rw [Submodule.span_le]
    rintro v ⟨i, rfl⟩
    by_cases hi : i = k
    · subst hi
      have : b i = sizeRed b i l (r : K) i + r • sizeRed b i l (r : K) l := by
        rw [sizeRed_apply_self, sizeRed_apply_of_ne b _ hlk, Int.cast_smul_eq_zsmul]
        abel
      rw [this]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    · have : b i = sizeRed b k l (r : K) i := (sizeRed_apply_of_ne b _ hi).symm
      rw [this]
      exact Submodule.subset_span ⟨i, rfl⟩

/-- Size reduction of an integral family is integral. -/
theorem sizeRed_toK (z : Fin n → Fin m → ℤ) (k l : Fin n) (r : ℤ) :
    sizeRed (toK z : Fin n → Fin m → K) k l (r : K) = toK (Function.update z k (z k - r • z l)) := by
  ext i c
  by_cases hi : i = k
  · subst hi
    simp [sizeRed, toK]
  · simp [sizeRed, toK, hi]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Size reduction does not change the Gram–Schmidt vectors ([LLL82]: "all `b_i*` are unchanged"). -/
theorem gso_sizeRed (b : Fin n → Fin m → K) {k l : Fin n} (r : K) (hlk : l < k) (i : Fin n) :
    gso (sizeRed b k l r) i = gso b i := by
  rcases lt_trichotomy i k with h | h | h
  · exact gso_congr fun j hj => sizeRed_apply_of_ne b r (ne_of_lt (lt_of_le_of_lt hj h))
  · subst h
    apply gso_eq_of
    · have himg : sizeRed b i l r '' Set.Iio i = b '' Set.Iio i :=
        Set.image_congr fun j hj => sizeRed_apply_of_ne b r (ne_of_lt hj)
      rw [himg, sizeRed_apply_self]
      have : b i - r • b l - gso b i = (b i - gso b i) - r • b l := by abel
      rw [this]
      exact Submodule.sub_mem _ (b_sub_gso_mem_span b i)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hlk, rfl⟩))
    · intro j hj
      rw [sizeRed_apply_of_ne b r (ne_of_lt hj)]
      exact b_dot_gso_of_lt b hj
  · apply gso_eq_of
    · rw [sizeRed_apply_of_ne b r (ne_of_gt h)]
      refine (Submodule.span_le.2 ?_) (b_sub_gso_mem_span b i)
      rintro v ⟨j, hj, rfl⟩
      by_cases hjk : j = k
      · subst hjk
        have : b j = sizeRed b j l r j + r • sizeRed b j l r l := by
          rw [sizeRed_apply_self, sizeRed_apply_of_ne b r (ne_of_lt hlk)]
          abel
        rw [this]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, lt_trans hlk hj, rfl⟩))
      · rw [← sizeRed_apply_of_ne b r hjk]
        exact Submodule.subset_span ⟨j, hj, rfl⟩
    · intro j hj
      by_cases hjk : j = k
      · subst hjk
        rw [sizeRed_apply_self, sub_dotProduct, smul_dotProduct, b_dot_gso_of_lt b hj,
          b_dot_gso_of_lt b (lt_trans hlk hj), smul_zero, sub_zero]
      · rw [sizeRed_apply_of_ne b r hjk]
        exact b_dot_gso_of_lt b hj

theorem gsNormSq_sizeRed (b : Fin n → Fin m → K) {k l : Fin n} (r : K) (hlk : l < k) (i : Fin n) :
    gsNormSq (sizeRed b k l r) i = gsNormSq b i := by
  unfold gsNormSq
  rw [gso_sizeRed b r hlk]

theorem gsDet_sizeRed (b : Fin n → Fin m → K) {k l : Fin n} (r : K) (hlk : l < k) (t : ℕ) :
    gsDet (sizeRed b k l r) t = gsDet b t :=
  gsDet_congr fun j _ => gsNormSq_sizeRed b r hlk j

/-- Size reduction leaves the rows `i ≠ k` of `μ` unchanged. -/
theorem mu_sizeRed_of_ne (b : Fin n → Fin m → K) {k l : Fin n} (r : K) (hlk : l < k) {i : Fin n}
    (hi : i ≠ k) (j : Fin n) : mu (sizeRed b k l r) i j = mu b i j := by
  unfold mu
  rw [gso_sizeRed b r hlk, sizeRed_apply_of_ne b r hi]

/-- Size reduction replaces `μ_kj` by `μ_kj − r μ_lj` (for every `j`). -/
theorem mu_sizeRed_self (b : Fin n → Fin m → K) {k l : Fin n} (r : K) (hlk : l < k) (j : Fin n) :
    mu (sizeRed b k l r) k j = mu b k j - r * mu b l j := by
  unfold mu
  rw [gso_sizeRed b r hlk, sizeRed_apply_self, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_div,
    mul_div_assoc]

end SizeRed

section Exchange

variable {K : Type*} [Field K] {n m : ℕ}

/-- **The exchange** ([LLL82, case 1]): `c_{k−1} = b_k`, `c_k = b_{k−1}`, `c_i = b_i` otherwise
(0-indexed with `p = k − 1`). -/
def exch (b : Fin n → Fin m → K) (p k : Fin n) : Fin n → Fin m → K :=
  b ∘ Equiv.swap p k

omit [Field K] in
theorem exch_apply_left (b : Fin n → Fin m → K) (p k : Fin n) : exch b p k p = b k := by
  simp [exch]

omit [Field K] in
theorem exch_apply_right (b : Fin n → Fin m → K) (p k : Fin n) : exch b p k k = b p := by
  simp [exch]

omit [Field K] in
theorem exch_apply_of_ne (b : Fin n → Fin m → K) {p k i : Fin n} (hp : i ≠ p) (hk : i ≠ k) :
    exch b p k i = b i := by
  simp [exch, Equiv.swap_apply_of_ne_of_ne hp hk]

/-- The exchange keeps the lattice `∑ ℤ b_i` (it permutes the basis). -/
theorem span_exch (b : Fin n → Fin m → K) (p k : Fin n) :
    Submodule.span ℤ (Set.range (exch b p k)) = Submodule.span ℤ (Set.range b) := by
  rw [exch, EquivLike.range_comp]

theorem exch_toK (z : Fin n → Fin m → ℤ) (p k : Fin n) :
    exch (toK z : Fin n → Fin m → K) p k = toK (z ∘ Equiv.swap p k) := rfl

/-- `d_{l+1} = d_l · B_l` in the `ℕ`-indexed form (valid for all `l`). -/
theorem gsDet_succ' [LinearOrder K] [IsStrictOrderedRing K] (b : Fin n → Fin m → K) (l : ℕ) :
    gsDet b (l + 1) = gsDet b l * gsNormSqNat b l := by
  rw [gsDet, Finset.prod_range_succ]
  rfl

variable [LinearOrder K] [IsStrictOrderedRing K]

section
variable (b : Fin n → Fin m → K) {p k : Fin n}

theorem lt_of_succ_eq (hpk : p.val + 1 = k.val) : p < k := by
  rw [Fin.lt_def]
  omega

theorem Iio_eq_insert_of_succ_eq (hpk : p.val + 1 = k.val) :
    Finset.Iio k = insert p (Finset.Iio p) := by
  rw [Finset.insert_Iio]
  ext j
  simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]
  omega

/-- The rows before the exchanged pair keep their Gram–Schmidt vectors. -/
theorem gso_exch_of_lt (hpk : p.val + 1 = k.val) {i : Fin n} (hi : i < p) :
    gso (exch b p k) i = gso b i :=
  gso_congr fun _ hj => exch_apply_of_ne b (ne_of_lt (lt_of_le_of_lt hj hi))
    (ne_of_lt (lt_trans (lt_of_le_of_lt hj hi) (lt_of_succ_eq hpk)))

/-- The rows after the exchanged pair keep their Gram–Schmidt vectors. -/
theorem gso_exch_of_gt (hpk : p.val + 1 = k.val) {i : Fin n} (hi : k < i) :
    gso (exch b p k) i = gso b i := by
  have hpi : p < i := lt_trans (lt_of_succ_eq hpk) hi
  have himg : exch b p k '' Set.Iio i = b '' Set.Iio i := by
    ext v
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨Equiv.swap p k j, ?_, rfl⟩
      rcases eq_or_ne j p with h | h
      · rw [h, Equiv.swap_apply_left]
        exact hi
      · rcases eq_or_ne j k with h' | h'
        · rw [h', Equiv.swap_apply_right]
          exact hpi
        · rw [Equiv.swap_apply_of_ne_of_ne h h']
          exact hj
    · rintro ⟨j, hj, rfl⟩
      refine ⟨Equiv.swap p k j, ?_, ?_⟩
      · rcases eq_or_ne j p with h | h
        · rw [h, Equiv.swap_apply_left]
          exact hi
        · rcases eq_or_ne j k with h' | h'
          · rw [h', Equiv.swap_apply_right]
            exact hpi
          · rw [Equiv.swap_apply_of_ne_of_ne h h']
            exact hj
      · simp [exch]
  apply gso_eq_of
  · rw [himg, exch_apply_of_ne b (ne_of_gt hpi) (ne_of_gt hi)]
    exact b_sub_gso_mem_span b i
  · intro j hj
    have : exch b p k j ∈ b '' Set.Iio i := by rw [← himg]; exact ⟨j, hj, rfl⟩
    obtain ⟨j', hj', hj'eq⟩ := this
    rw [← hj'eq]
    exact b_dot_gso_of_lt b hj'

theorem gsNormSq_exch_of_ne (hpk : p.val + 1 = k.val) {i : Fin n} (hp : i ≠ p) (hk : i ≠ k) :
    gsNormSq (exch b p k) i = gsNormSq b i := by
  unfold gsNormSq
  rcases lt_or_gt_of_ne hp with h | h
  · rw [gso_exch_of_lt b hpk h]
  · have : k < i := by
      rcases lt_or_gt_of_ne hk with h' | h'
      · rw [Fin.lt_def] at h h'
        omega
      · exact h'
    rw [gso_exch_of_gt b hpk this]

/-- **[LLL82, (1.22)]** `c*_{k−1} = b_k* + μ_{k,k−1} b*_{k−1}`. -/
theorem gso_exch_left (hpk : p.val + 1 = k.val) :
    gso (exch b p k) p = gso b k + mu b k p • gso b p := by
  have hlt := lt_of_succ_eq hpk
  apply gso_eq_of
  · have himg : exch b p k '' Set.Iio p = b '' Set.Iio p :=
      Set.image_congr fun j hj => exch_apply_of_ne b (ne_of_lt hj) (ne_of_lt (lt_trans hj hlt))
    rw [himg, exch_apply_left]
    have hsum : b k - (gso b k + mu b k p • gso b p) = ∑ j ∈ Finset.Iio p, mu b k j • gso b j := by
      have h := b_eq_gso_add b k
      rw [Iio_eq_insert_of_succ_eq hpk, Finset.sum_insert Finset.notMem_Iio_self] at h
      rw [h]
      abel
    rw [hsum]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    exact Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iio.2 (Finset.mem_Iio.1 hj)))
      (gso_mem_span b j)
  · intro j hj
    rw [exch_apply_of_ne b (ne_of_lt hj) (ne_of_lt (lt_trans hj hlt)), dotProduct_add,
      dotProduct_smul, b_dot_gso_of_lt b (lt_trans hj hlt), b_dot_gso_of_lt b hj, smul_zero,
      add_zero]

/-- **[LLL82, (1.22)]** `|c*_{k−1}|² = B_k + μ_{k,k−1}² B_{k−1}` (the `B` of Fig. 1). -/
theorem gsNormSq_exch_left (hpk : p.val + 1 = k.val) :
    gsNormSq (exch b p k) p = gsNormSq b k + mu b k p ^ 2 * gsNormSq b p := by
  unfold gsNormSq
  rw [gso_exch_left b hpk]
  exact lovasz_expr b (ne_of_gt (lt_of_succ_eq hpk)) _

/-- The new value `ν_{k,k−1} = μ_{k,k−1} B_{k−1}/B` of [LLL82, (1.22)]. -/
def exchNu (b : Fin n → Fin m → K) (p k : Fin n) : K :=
  mu b k p * gsNormSq b p / (gsNormSq b k + mu b k p ^ 2 * gsNormSq b p)

/-- **[LLL82, (1.22)]** `c_k* = b*_{k−1} − ν_{k,k−1} c*_{k−1}`. -/
theorem gso_exch_right (hpk : p.val + 1 = k.val)
    (hC : gsNormSq b k + mu b k p ^ 2 * gsNormSq b p ≠ 0) :
    gso (exch b p k) k = gso b p - exchNu b p k • gso (exch b p k) p := by
  have hlt := lt_of_succ_eq hpk
  apply gso_eq_of
  · rw [exch_apply_right]
    have : b p - (gso b p - exchNu b p k • gso (exch b p k) p) =
        (b p - gso b p) + exchNu b p k • gso (exch b p k) p := by abel
    rw [this]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · refine Submodule.span_mono ?_ (b_sub_gso_mem_span b p)
      rintro v ⟨j, hj, rfl⟩
      exact ⟨j, lt_trans hj hlt, exch_apply_of_ne b (ne_of_lt hj) (ne_of_lt (lt_trans hj hlt))⟩
    · refine Submodule.span_mono ?_ (gso_mem_span (exch b p k) p)
      rintro v ⟨j, hj, rfl⟩
      exact ⟨j, lt_of_le_of_lt hj hlt, rfl⟩
  · intro j hj
    have hjp : j ≤ p := by
      rw [Fin.le_def]
      rw [Fin.lt_def] at hj
      omega
    rcases lt_or_eq_of_le hjp with hj' | rfl
    · rw [exch_apply_of_ne b (ne_of_lt hj') (ne_of_lt hj), dotProduct_sub, dotProduct_smul,
        b_dot_gso_of_lt b hj', gso_exch_left b hpk, dotProduct_add, dotProduct_smul,
        b_dot_gso_of_lt b hj, b_dot_gso_of_lt b hj']
      simp
    · rw [exch_apply_left, dotProduct_sub, dotProduct_smul, gso_exch_left b hpk, dotProduct_add,
        dotProduct_smul, b_dot_gso_self, ← mu_mul_gsNormSq, smul_eq_mul, smul_eq_mul, exchNu]
      field_simp
      ring

/-- **[LLL82, (1.22) and Fig. 1]** `|c_k*|² = B_{k−1} B_k / B`. -/
theorem gsNormSq_exch_right (hpk : p.val + 1 = k.val)
    (hC : gsNormSq b k + mu b k p ^ 2 * gsNormSq b p ≠ 0) :
    gsNormSq (exch b p k) k =
      gsNormSq b p * gsNormSq b k / (gsNormSq b k + mu b k p ^ 2 * gsNormSq b p) := by
  have hlt := lt_of_succ_eq hpk
  have hv : gso (exch b p k) p ⬝ᵥ gso (exch b p k) p = gsNormSq b k + mu b k p ^ 2 * gsNormSq b p :=
    gsNormSq_exch_left b hpk
  have hpp : gso b p ⬝ᵥ gso b p = gsNormSq b p := rfl
  have hpv : gso b p ⬝ᵥ gso (exch b p k) p = mu b k p * gsNormSq b p := by
    rw [gso_exch_left b hpk, dotProduct_add, dotProduct_smul, gso_orthogonal b (ne_of_lt hlt),
      smul_eq_mul, hpp, zero_add]
  have hvp : gso (exch b p k) p ⬝ᵥ gso b p = mu b k p * gsNormSq b p := by
    rw [dotProduct_comm, hpv]
  have h1 : gsNormSq (exch b p k) k = gsNormSq b p - 2 * exchNu b p k * (mu b k p * gsNormSq b p) +
      exchNu b p k ^ 2 * (gsNormSq b k + mu b k p ^ 2 * gsNormSq b p) := by
    rw [gsNormSq, gso_exch_right b hpk hC]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv, hpv,
      hvp, hpp]
    ring
  rw [h1, exchNu]
  set C := gsNormSq b k + mu b k p ^ 2 * gsNormSq b p with hCdef
  field_simp
  rw [hCdef]
  ring

/-- **[LLL82, (1.22)]** `ν_{k,k−1} = μ_{k,k−1} B_{k−1}/B`. -/
theorem mu_exch_right_left (hpk : p.val + 1 = k.val) :
    mu (exch b p k) k p = exchNu b p k := by
  have hlt := lt_of_succ_eq hpk
  unfold mu
  rw [exch_apply_right]
  have hv : gso (exch b p k) p ⬝ᵥ gso (exch b p k) p = gsNormSq b k + mu b k p ^ 2 * gsNormSq b p :=
    gsNormSq_exch_left b hpk
  rw [hv, gso_exch_left b hpk, dotProduct_add, dotProduct_smul, b_dot_gso_of_lt b hlt,
    b_dot_gso_self, smul_eq_mul, zero_add, exchNu]

/-- **[LLL82, (1.22)]** `ν_{k−1,j} = μ_kj` for `j < k − 1`. -/
theorem mu_exch_left_of_lt (hpk : p.val + 1 = k.val) {j : Fin n} (hj : j < p) :
    mu (exch b p k) p j = mu b k j := by
  unfold mu
  rw [gso_exch_of_lt b hpk hj, exch_apply_left]

/-- **[LLL82, (1.22)]** `ν_kj = μ_{k−1,j}` for `j < k − 1`. -/
theorem mu_exch_right_of_lt (hpk : p.val + 1 = k.val) {j : Fin n} (hj : j < p) :
    mu (exch b p k) k j = mu b p j := by
  unfold mu
  rw [gso_exch_of_lt b hpk hj, exch_apply_right]

/-- **[LLL82, (1.22)]** `ν_ij = μ_ij` for `j ≤ i < k − 1`. -/
theorem mu_exch_of_lt_row (hpk : p.val + 1 = k.val) {i j : Fin n} (hi : i < p) (hji : j ≤ i) :
    mu (exch b p k) i j = mu b i j := by
  have hlt := lt_of_succ_eq hpk
  unfold mu
  rw [gso_exch_of_lt b hpk (lt_of_le_of_lt hji hi),
    exch_apply_of_ne b (ne_of_lt hi) (ne_of_lt (lt_trans hi hlt))]

/-- **[LLL82, (1.22)]** `ν_ij = μ_ij` for `i > k` and `j ≠ k − 1, k`. -/
theorem mu_exch_of_gt_other (hpk : p.val + 1 = k.val) {i j : Fin n} (hi : k < i) (hjp : j ≠ p)
    (hjk : j ≠ k) : mu (exch b p k) i j = mu b i j := by
  have hlt := lt_of_succ_eq hpk
  unfold mu
  have hg : gso (exch b p k) j = gso b j := by
    rcases lt_or_gt_of_ne hjp with h | h
    · exact gso_exch_of_lt b hpk h
    · have : k < j := by
        rcases lt_or_gt_of_ne hjk with h' | h'
        · rw [Fin.lt_def] at h h'
          omega
        · exact h'
      exact gso_exch_of_gt b hpk this
  rw [hg, exch_apply_of_ne b (ne_of_gt (lt_trans hlt hi)) (ne_of_gt hi)]

/-- **[LLL82, (1.22)]** `ν_{i,k−1} = μ_{i,k−1} ν_{k,k−1} + μ_ik B_k/B` for `i > k`. -/
theorem mu_exch_of_gt_left (hpk : p.val + 1 = k.val) {i : Fin n} (hi : k < i) :
    mu (exch b p k) i p =
      mu b i p * exchNu b p k +
        mu b i k * gsNormSq b k / (gsNormSq b k + mu b k p ^ 2 * gsNormSq b p) := by
  have hlt := lt_of_succ_eq hpk
  have hdef : mu (exch b p k) i p =
      (exch b p k i ⬝ᵥ gso (exch b p k) p) / gsNormSq (exch b p k) p := rfl
  rw [hdef, gsNormSq_exch_left b hpk, exch_apply_of_ne b (ne_of_gt (lt_trans hlt hi)) (ne_of_gt hi),
    gso_exch_left b hpk, dotProduct_add, dotProduct_smul, ← mu_mul_gsNormSq b i k,
    ← mu_mul_gsNormSq b i p, smul_eq_mul, exchNu]
  ring

/-- **[LLL82, (1.22)]** `ν_ik = μ_{i,k−1} − μ_ik μ_{k,k−1}` for `i > k` (when `B_{k−1}, B_k ≠ 0`). -/
theorem mu_exch_of_gt_right (hpk : p.val + 1 = k.val) {i : Fin n} (hi : k < i)
    (hBp : gsNormSq b p ≠ 0) (hBk : gsNormSq b k ≠ 0)
    (hC : gsNormSq b k + mu b k p ^ 2 * gsNormSq b p ≠ 0) :
    mu (exch b p k) i k = mu b i p - mu b i k * mu b k p := by
  have hlt := lt_of_succ_eq hpk
  have hdef : mu (exch b p k) i k =
      (exch b p k i ⬝ᵥ gso (exch b p k) k) / gsNormSq (exch b p k) k := rfl
  rw [hdef, gsNormSq_exch_right b hpk hC, exch_apply_of_ne b (ne_of_gt (lt_trans hlt hi)) (ne_of_gt hi),
    gso_exch_right b hpk hC, dotProduct_sub, dotProduct_smul, gso_exch_left b hpk, dotProduct_add,
    dotProduct_smul, ← mu_mul_gsNormSq b i k, ← mu_mul_gsNormSq b i p, smul_eq_mul, smul_eq_mul, exchNu]
  set C := gsNormSq b k + mu b k p ^ 2 * gsNormSq b p with hCdef
  field_simp
  rw [hCdef]
  ring

/-- **[LLL82, proof of (1.26)]** `d_l` is unchanged for `l ≤ k − 2` (0-indexed `l ≤ p`). -/
theorem gsDet_exch_of_le (hpk : p.val + 1 = k.val) {l : ℕ} (hl : l ≤ p.val) :
    gsDet (exch b p k) l = gsDet b l :=
  gsDet_congr fun j hj => gsNormSq_exch_of_ne b hpk (fun h => by rw [h] at hj; omega)
    (fun h => by rw [h] at hj; omega)

/-- **[LLL82, proof of (1.26)]** `d_{k−1}` is replaced by `d_{k−2}·|c*_{k−1}|²`. -/
theorem gsDet_exch_mid (hpk : p.val + 1 = k.val) :
    gsDet (exch b p k) (p.val + 1) =
      gsDet b p.val * (gsNormSq b k + mu b k p ^ 2 * gsNormSq b p) := by
  rw [gsDet_succ _ p.2, gsDet_exch_of_le b hpk le_rfl, ← gsNormSq_exch_left b hpk]

/-- **[LLL82, proof of (1.26)]** `d_l` is unchanged for `l ≥ k` (0-indexed `l ≥ k + 1`). -/
theorem gsDet_exch_of_gt (hpk : p.val + 1 = k.val)
    (hC : gsNormSq b k + mu b k p ^ 2 * gsNormSq b p ≠ 0) {l : ℕ} (hl : k.val + 1 ≤ l) :
    gsDet (exch b p k) l = gsDet b l := by
  induction l, hl using Nat.le_induction with
  | base =>
    have h1 : gsDet (exch b p k) (k.val + 1) =
        gsDet (exch b p k) (p.val + 1) * gsNormSq (exch b p k) k := by
      rw [gsDet_succ _ k.2]
      congr 1
      rw [← hpk]
    have h2 : gsDet b (k.val + 1) = gsDet b (p.val + 1) * gsNormSq b k := by
      rw [gsDet_succ _ k.2]
      congr 1
      rw [← hpk]
    rw [h1, h2, gsDet_exch_mid b hpk, gsNormSq_exch_right b hpk hC, gsDet_succ _ p.2]
    field_simp
  | succ l hl ih =>
    rw [gsDet_succ', gsDet_succ', ih]
    congr 1
    unfold gsNormSqNat
    split_ifs with h
    · exact gsNormSq_exch_of_ne b hpk (fun e => by
        have := congrArg Fin.val e
        simp at this
        omega) (fun e => by
        have := congrArg Fin.val e
        simp at this
        omega)
    · rfl

end

end Exchange

end ShortestVectorLIP.LLL
