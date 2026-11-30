import ShortestVectorLIP.LLL.GramSchmidt

/-!
# Reduced bases and their properties ([LLL82, §1, (1.4)–(1.13)])

A. K. Lenstra, H. W. Lenstra, Jr. and L. Lovász, *Factoring polynomials with rational
coefficients*, Math. Ann. 261 (1982) 515–534, §1.

Indexing is from `0` (see `ShortestVectorLIP.LLL.GramSchmidt`): LLL82's `b_i` is `b (i - 1)`. The
lattice spanned by a family `b` is `Submodule.span ℤ (Set.range b)`.

## Statements of [LLL82]

* **Definition (1.4)–(1.5).** "We call a basis `b_1, …, b_n` for a lattice `L` *reduced* if
  `|μ_ij| ≤ 1/2` for `1 ≤ j < i ≤ n` (1.4) and `|b_i* + μ_{i,i−1} b_{i−1}*|² ≥ (3/4)|b_{i−1}*|²` for
  `1 < i ≤ n` (1.5)." This is `IsLLLReduced`. By orthogonality the left side of (1.5) is
  `B_i + μ_{i,i−1}² B_{i−1}` (`lovasz_expr`), the form used in Fig. 1 (`IsLLLReduced.lovasz`).
* **Proposition (1.6).** "Let `b_1, …, b_n` be a reduced basis for a lattice `L` in `ℝⁿ` … Then
  `|b_j|² ≤ 2^{i−1}|b_i*|²` for `1 ≤ j ≤ i ≤ n` (1.7),
  `d(L) ≤ ∏_{i=1}^{n} |b_i| ≤ 2^{n(n−1)/4} d(L)` (1.8), `|b_1| ≤ 2^{(n−1)/4} d(L)^{1/n}` (1.9)."
  * (1.7) is `IsLLLReduced.dot_le_pow_mul_gsNormSq` (0-indexed: `|b_j|² ≤ 2^i B_i` for `j ≤ i`).
  * (1.8) and (1.9) are stated over any ordered field with squares, `d(L)² = d_n` (`gsDet b n`; for
    `n = m` this is `det(b)²`, `gsDet_eq_det_sq`): `IsLLLReduced.prod_dot_le` and
    `IsLLLReduced.dot_first_pow_le`. The literal real statements, with square roots and real powers, are
    `IsLLLReduced.prop_1_8_real` and `IsLLLReduced.prop_1_9_real` (for a full-rank basis, `n = m`, with
    `d(L) = |det(b_1, …, b_n)|` as in (1.1)).
* **(1.10)** "`d(L) ≤ ∏ |b_i|` … This is *Hadamard's inequality*" (it does not need reducedness):
  `gsDet_le_prod_dot` (any family) and `abs_det_le_prod_sqrt` (real, square).
* **Proposition (1.11).** "Let `L ⊂ ℝⁿ` be a lattice with reduced basis `b_1, …, b_n`. Then
  `|b_1|² ≤ 2^{n−1}|x|²` for every `x ∈ L`, `x ≠ 0`": `IsLLLReduced.dot_first_le`.
* **Proposition (1.12).** "Let `x_1, …, x_t ∈ L` be linearly independent. Then
  `|b_j|² ≤ 2^{n−1} max{|x_1|², …, |x_t|²}` for `j = 1, …, t`": `IsLLLReduced.dot_le_sup`, from the
  stronger `IsLLLReduced.exists_dot_le`. The proof avoids LLL82's renumbering of the `x_j`: if `j < t`
  then some `x_l` lies outside `∑_{i<j} ℝ b_i` (a space of dimension `≤ j < t`), so its expansion in
  the basis has a nonzero coefficient at an index `i(l) ≥ j`, and (1.13) and (1.7) apply.
* **(1.13)** "`|x_j|² ≥ |b*_{i(j)}|²`" (`i(j)` the largest index with nonzero coefficient):
  `gsNormSq_le_dot_of_top`.

The statements (1.7), (1.11), (1.12) hold for every family satisfying (1.4)–(1.5), without assuming
linear independence (a dependent family satisfying (1.5) has `b_1 = 0`).
-/

namespace ShortestVectorLIP.LLL

open Matrix Finset

section Reduced

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n m : ℕ}

/-- **[LLL82, (1.4)–(1.5)]** A family `b_1, …, b_n` is *reduced* (in later literature: *LLL-reduced*;
the name avoids Mathlib's unrelated `IsReduced`) if `|μ_ij| ≤ 1/2` for
`1 ≤ j < i ≤ n` (1.4) and `|b_i* + μ_{i,i−1} b_{i−1}*|² ≥ (3/4)|b_{i−1}*|²` for `1 < i ≤ n` (1.5)
(0-indexed; in (1.5) `j = i − 1`). -/
def IsLLLReduced (b : Fin n → Fin m → K) : Prop :=
  (∀ i j : Fin n, j < i → |mu b i j| ≤ 1 / 2) ∧
    ∀ i j : Fin n, j.val + 1 = i.val →
      3 / 4 * gsNormSq b j ≤ (gso b i + mu b i j • gso b j) ⬝ᵥ (gso b i + mu b i j • gso b j)

/-- `|b_i* + μ b_j*|² = B_i + μ² B_j` for `i ≠ j` (orthogonality). -/
theorem lovasz_expr (b : Fin n → Fin m → K) {i j : Fin n} (h : i ≠ j) (μ : K) :
    (gso b i + μ • gso b j) ⬝ᵥ (gso b i + μ • gso b j) = gsNormSq b i + μ ^ 2 * gsNormSq b j := by
  have h1 : gso b i ⬝ᵥ gso b j = 0 := gso_orthogonal b h
  have h2 : gso b j ⬝ᵥ gso b i = 0 := gso_orthogonal b (Ne.symm h)
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h1, h2]
  unfold gsNormSq
  ring

/-- (1.5) in the form of Fig. 1 of [LLL82]: `B_i ≥ (3/4 − μ_{i,i−1}²) B_{i−1}`. -/
theorem IsLLLReduced.lovasz {b : Fin n → Fin m → K} (hb : IsLLLReduced b) {i j : Fin n}
    (hij : j.val + 1 = i.val) : (3 / 4 - mu b i j ^ 2) * gsNormSq b j ≤ gsNormSq b i := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have := hb.2 i j hij
  rw [lovasz_expr b hne] at this
  linarith

/-- `B_{i−1} ≤ 2 B_i` for a reduced family ([LLL82, proof of (1.6)]:
`|b_i*|² ≥ (3/4 − μ_{i,i−1}²)|b*_{i−1}|² ≥ (1/2)|b*_{i−1}|²`). -/
theorem IsLLLReduced.gsNormSq_le_two_mul {b : Fin n → Fin m → K} (hb : IsLLLReduced b) {i j : Fin n}
    (hij : j.val + 1 = i.val) : gsNormSq b j ≤ 2 * gsNormSq b i := by
  have h1 := hb.lovasz hij
  have hlt : j < i := by rw [Fin.lt_def]; omega
  have hmu := hb.1 i j hlt
  have hsq : mu b i j ^ 2 ≤ 1 / 4 := by
    have h0 : 0 ≤ |mu b i j| := abs_nonneg _
    have : |mu b i j| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ h0 hmu 2
    rw [sq_abs] at this
    linarith
  have hB := gsNormSq_nonneg b j
  nlinarith

/-- `B_j ≤ 2^d B_{j+d}` for a reduced family ([LLL82, proof of (1.6)], "by induction"). -/
theorem IsLLLReduced.gsNormSq_le_pow_mul {b : Fin n → Fin m → K} (hb : IsLLLReduced b) :
    ∀ (d : ℕ) (j : Fin n) (h : j.val + d < n), gsNormSq b j ≤ 2 ^ d * gsNormSq b ⟨j.val + d, h⟩ := by
  intro d
  induction d with
  | zero =>
    intro j h
    simp
  | succ d ih =>
    intro j h
    have h1 := ih j (by omega)
    have h2 := hb.gsNormSq_le_two_mul (i := ⟨j.val + (d + 1), h⟩) (j := ⟨j.val + d, by omega⟩)
      (by simp; omega)
    calc gsNormSq b j ≤ 2 ^ d * gsNormSq b ⟨j.val + d, by omega⟩ := h1
      _ ≤ 2 ^ d * (2 * gsNormSq b ⟨j.val + (d + 1), h⟩) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) _)
      _ = 2 ^ (d + 1) * gsNormSq b ⟨j.val + (d + 1), h⟩ := by ring

/-- `B_j ≤ 2^{i−j} B_i` for `j ≤ i`. -/
theorem IsLLLReduced.gsNormSq_le_pow_mul' {b : Fin n → Fin m → K} (hb : IsLLLReduced b) {i j : Fin n}
    (hji : j ≤ i) : gsNormSq b j ≤ 2 ^ (i.val - j.val) * gsNormSq b i := by
  have hji' : j.val ≤ i.val := hji
  have := hb.gsNormSq_le_pow_mul (i.val - j.val) j (by omega)
  have he : (⟨j.val + (i.val - j.val), by omega⟩ : Fin n) = i := by ext; simp; omega
  rwa [he] at this

/-- A sum over `Finset.Iio i` in `Fin n` as a sum over `range i`. -/
theorem sum_Iio_eq_sum_range {M : Type*} [AddCommMonoid M] (i : Fin n) (f : ℕ → M) :
    ∑ j ∈ Finset.Iio i, f j.val = ∑ t ∈ Finset.range i.val, f t := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.sum_map]
  rfl

/-- `∑_{j<i} B_j ≤ (2^{i+1} − 2) B_i` for a reduced family (ℕ-indexed helper). -/
theorem IsLLLReduced.sum_gsNormSqNat_le {b : Fin n → Fin m → K} (hb : IsLLLReduced b) :
    ∀ (i : ℕ) (h : i < n), ∑ t ∈ Finset.range i, gsNormSqNat b t ≤
      (2 ^ (i + 1) - 2) * gsNormSq b ⟨i, h⟩ := by
  intro i
  induction i with
  | zero => intro h; simp
  | succ i ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := hb.gsNormSq_le_two_mul (i := ⟨i + 1, h⟩) (j := ⟨i, by omega⟩) rfl
    rw [Finset.sum_range_succ]
    have hi : gsNormSqNat b i = gsNormSq b ⟨i, by omega⟩ := by simp [gsNormSqNat, show i < n by omega]
    rw [hi]
    have hp : (1 : K) ≤ 2 ^ (i + 1) := one_le_pow₀ (by norm_num)
    have hB := gsNormSq_nonneg b ⟨i, by omega⟩
    calc ∑ t ∈ Finset.range i, gsNormSqNat b t + gsNormSq b ⟨i, by omega⟩
        ≤ (2 ^ (i + 1) - 2) * gsNormSq b ⟨i, by omega⟩ + gsNormSq b ⟨i, by omega⟩ := by linarith
      _ = (2 ^ (i + 1) - 1) * gsNormSq b ⟨i, by omega⟩ := by ring
      _ ≤ (2 ^ (i + 1) - 1) * (2 * gsNormSq b ⟨i + 1, h⟩) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (2 ^ (i + 1 + 1) - 2) * gsNormSq b ⟨i + 1, h⟩ := by ring

/-- `|b_i|² ≤ 2^i B_i` for a reduced family (0-indexed; [LLL82, proof of (1.6)]:
`|b_i|² ≤ (1 + (1/4)(2^i − 2))|b_i*|² ≤ 2^{i−1}|b_i*|²` 1-indexed). -/
theorem IsLLLReduced.dot_self_le {b : Fin n → Fin m → K} (hb : IsLLLReduced b) (i : Fin n) :
    b i ⬝ᵥ b i ≤ 2 ^ i.val * gsNormSq b i := by
  rw [dot_b_self_eq]
  have hsum : ∑ j ∈ Finset.Iio i, mu b i j ^ 2 * gsNormSq b j ≤
      1 / 4 * ∑ j ∈ Finset.Iio i, gsNormSq b j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hmu := hb.1 i j (Finset.mem_Iio.1 hj)
    have hsq : mu b i j ^ 2 ≤ 1 / 4 := by
      have : |mu b i j| ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmu 2
      rw [sq_abs] at this
      linarith
    exact mul_le_mul_of_nonneg_right hsq (gsNormSq_nonneg b j)
  have hrange : ∑ j ∈ Finset.Iio i, gsNormSq b j = ∑ t ∈ Finset.range i.val, gsNormSqNat b t := by
    rw [← sum_Iio_eq_sum_range i (gsNormSqNat b)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [gsNormSqNat]
  have h2 := hb.sum_gsNormSqNat_le i.val i.2
  rw [hrange] at hsum
  have hB := gsNormSq_nonneg b i
  have hp : (1 : K) ≤ 2 ^ i.val := one_le_pow₀ (by norm_num)
  have he : (⟨i.val, i.2⟩ : Fin n) = i := rfl
  rw [he] at h2
  have hpow : (2 : K) ^ (i.val + 1) = 2 * 2 ^ i.val := by ring
  rw [hpow] at h2
  nlinarith

/-- **[LLL82, (1.7)]** For a reduced family, `|b_j|² ≤ 2^{i−1}|b_i*|²` for `1 ≤ j ≤ i ≤ n`
(0-indexed: `|b_j|² ≤ 2^i B_i` for `j ≤ i`). -/
theorem IsLLLReduced.dot_le_pow_mul_gsNormSq {b : Fin n → Fin m → K} (hb : IsLLLReduced b) {i j : Fin n}
    (hji : j ≤ i) : b j ⬝ᵥ b j ≤ 2 ^ i.val * gsNormSq b i := by
  have h1 := hb.dot_self_le j
  have h2 := hb.gsNormSq_le_pow_mul' hji
  have hji' : j.val ≤ i.val := hji
  calc b j ⬝ᵥ b j ≤ 2 ^ j.val * gsNormSq b j := h1
    _ ≤ 2 ^ j.val * (2 ^ (i.val - j.val) * gsNormSq b i) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) _)
    _ = 2 ^ i.val * gsNormSq b i := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hji']

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `d_n = ∏_i B_i`. -/
theorem gsDet_self_eq_prod (b : Fin n → Fin m → K) : gsDet b n = ∏ i, gsNormSq b i := by
  rw [gsDet, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [gsNormSqNat]

/-- **[LLL82, (1.10)] Hadamard's inequality** (for any family; squared): `d(L)² ≤ ∏ |b_i|²`, i.e.
`d_n ≤ ∏_i |b_i|²`. -/
theorem gsDet_le_prod_dot (b : Fin n → Fin m → K) : gsDet b n ≤ ∏ i, b i ⬝ᵥ b i := by
  rw [gsDet_self_eq_prod]
  exact Finset.prod_le_prod₀ (fun i _ => gsNormSq_nonneg b i) fun i _ => gsNormSq_le_dot_self b i

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem prod_two_pow_val : ∏ i : Fin n, (2 : K) ^ i.val = 2 ^ (n * (n - 1) / 2) := by
  rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id]

/-- **[LLL82, (1.8)]** For a reduced family, `d(L) ≤ ∏ |b_i| ≤ 2^{n(n−1)/4} d(L)`, in squared form:
`d_n ≤ ∏_i |b_i|² ≤ 2^{n(n−1)/2} d_n`. -/
theorem IsLLLReduced.prod_dot_le {b : Fin n → Fin m → K} (hb : IsLLLReduced b) :
    gsDet b n ≤ ∏ i, b i ⬝ᵥ b i ∧ ∏ i, b i ⬝ᵥ b i ≤ 2 ^ (n * (n - 1) / 2) * gsDet b n := by
  refine ⟨gsDet_le_prod_dot b, ?_⟩
  rw [gsDet_self_eq_prod, ← prod_two_pow_val, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => dot_self_nonneg (b i)) fun i _ => hb.dot_self_le i

/-- **[LLL82, (1.9)]** For a reduced family of `n ≥ 1` vectors, `|b_1| ≤ 2^{(n−1)/4} d(L)^{1/n}`, in
the form `(|b_1|²)^n ≤ 2^{n(n−1)/2} d_n`. -/
theorem IsLLLReduced.dot_first_pow_le {b : Fin n → Fin m → K} (hb : IsLLLReduced b) (h0 : 0 < n) :
    (b ⟨0, h0⟩ ⬝ᵥ b ⟨0, h0⟩) ^ n ≤ 2 ^ (n * (n - 1) / 2) * gsDet b n := by
  rw [gsDet_self_eq_prod, ← prod_two_pow_val, ← Finset.prod_mul_distrib]
  have hc : (b ⟨0, h0⟩ ⬝ᵥ b ⟨0, h0⟩) ^ n = ∏ _i : Fin n, b ⟨0, h0⟩ ⬝ᵥ b ⟨0, h0⟩ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hc]
  exact Finset.prod_le_prod₀ (fun i _ => dot_self_nonneg _) fun i _ =>
    hb.dot_le_pow_mul_gsNormSq (show (⟨0, h0⟩ : Fin n) ≤ i from Nat.zero_le _)

/-- **[LLL82, (1.13)]** If `x = ∑ r_i b_i` with `r_i = 0` for `i > i₀` and `r_{i₀}² ≥ 1` (e.g. a
nonzero integer), then `|x|² ≥ |b*_{i₀}|²`: in the basis `b_i*` the coefficient of `b*_{i₀}` is
`r_{i₀}` ("If `i` is the largest index with `r_i ≠ 0` then `r_i' = r_i`, so
`|x|² ≥ r_i'²·|b_i*|² ≥ |b_i*|²`", proof of (1.11)). Holds for any family. -/
theorem gsNormSq_le_dot_of_top (b : Fin n → Fin m → K) (r : Fin n → K) (i0 : Fin n)
    (hr : ∀ i, i0 < i → r i = 0) (h1 : 1 ≤ r i0 ^ 2) :
    gsNormSq b i0 ≤ (∑ i, r i • b i) ⬝ᵥ (∑ i, r i • b i) := by
  set c : Fin n → K := fun t => ∑ i, r i * mu b i t with hc
  have hx : ∑ i, r i • b i = ∑ t, c t • gso b t := by
    calc ∑ i, r i • b i = ∑ i, ∑ t, (r i * mu b i t) • gso b t := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [b_eq_sum_mu b i, Finset.smul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [smul_smul]
      _ = ∑ t, ∑ i, (r i * mu b i t) • gso b t := Finset.sum_comm
      _ = ∑ t, c t • gso b t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hc, Finset.sum_smul]
  rw [hx, sum_smul_dot_sum_smul_of_orthogonal _ (fun _ _ h => gso_orthogonal b h)]
  have hci0 : c i0 = r i0 * mu b i0 i0 := by
    rw [hc]
    refine Finset.sum_eq_single i0 (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ i0) h)
    rcases lt_or_gt_of_ne hi with h | h
    · rw [mu_eq_zero_of_lt b h, mul_zero]
    · rw [hr i h, zero_mul]
  have hterm : gsNormSq b i0 ≤ c i0 * c i0 * (gso b i0 ⬝ᵥ gso b i0) := by
    have : c i0 * c i0 * (gso b i0 ⬝ᵥ gso b i0) = r i0 ^ 2 * (mu b i0 i0 ^ 2 * gsNormSq b i0) := by
      rw [hci0]
      unfold gsNormSq
      ring
    rw [this, mu_self_sq_mul]
    have hB := gsNormSq_nonneg b i0
    nlinarith
  refine le_trans hterm (Finset.single_le_sum (f := fun t => c t * c t * (gso b t ⬝ᵥ gso b t))
    (fun t _ => ?_) (Finset.mem_univ i0))
  exact mul_nonneg (mul_self_nonneg _) (dot_self_nonneg _)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A lattice vector `x ∈ ∑ ℤ b_i` with integer coefficients, as a `K`-combination. -/
theorem exists_int_coeffs {b : Fin n → Fin m → K} {x : Fin m → K}
    (hx : x ∈ Submodule.span ℤ (Set.range b)) : ∃ c : Fin n → ℤ, x = ∑ i, (c i : K) • b i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  refine ⟨c, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Int.cast_smul_eq_zsmul K (c i) (b i)).symm

/-- If `x = ∑ c_i b_i ≠ 0` with integer `c`, then for the largest index `i₀` with `c_{i₀} ≠ 0`,
`|x|² ≥ B_{i₀}`; the index is returned with its defining properties. -/
theorem exists_top_index {b : Fin n → Fin m → K} (c : Fin n → ℤ)
    (hx : ∑ i, (c i : K) • b i ≠ 0) :
    ∃ i0 : Fin n, c i0 ≠ 0 ∧ (∀ i, i0 < i → c i = 0) ∧
      gsNormSq b i0 ≤ (∑ i, (c i : K) • b i) ⬝ᵥ (∑ i, (c i : K) • b i) := by
  set S := Finset.univ.filter (fun i => c i ≠ 0) with hS
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx
    refine Finset.sum_eq_zero fun i _ => ?_
    have : c i = 0 := by
      by_contra hci
      have : i ∈ S := by simp [S, hci]
      rw [h] at this
      exact absurd this (Finset.notMem_empty i)
    rw [this, Int.cast_zero, zero_smul]
  set i0 := S.max' hne with hi0
  have hc0 : c i0 ≠ 0 := (Finset.mem_filter.1 (S.max'_mem hne)).2
  have htop : ∀ i, i0 < i → c i = 0 := fun i hi => by
    by_contra hci
    exact absurd (S.le_max' i (by simp [S, hci])) (not_le.2 hi)
  refine ⟨i0, hc0, htop, gsNormSq_le_dot_of_top b (fun i => (c i : K)) i0
    (fun i hi => by simp [htop i hi]) ?_⟩
  have : (1 : ℤ) ≤ c i0 ^ 2 := by
    have := Int.one_le_abs hc0
    nlinarith [abs_nonneg (c i0), sq_abs (c i0)]
  exact_mod_cast this

/-- **[LLL82, Proposition (1.11)]** "Let `L ⊂ ℝⁿ` be a lattice with reduced basis `b_1, …, b_n`.
Then `|b_1|² ≤ 2^{n−1}·|x|²` for every `x ∈ L`, `x ≠ 0`." -/
theorem IsLLLReduced.dot_first_le {b : Fin n → Fin m → K} (hb : IsLLLReduced b) (h0 : 0 < n)
    {x : Fin m → K} (hx : x ∈ Submodule.span ℤ (Set.range b)) (hx0 : x ≠ 0) :
    b ⟨0, h0⟩ ⬝ᵥ b ⟨0, h0⟩ ≤ 2 ^ (n - 1) * (x ⬝ᵥ x) := by
  obtain ⟨c, rfl⟩ := exists_int_coeffs hx
  obtain ⟨i0, -, -, hle⟩ := exists_top_index c hx0
  have h1 := hb.dot_le_pow_mul_gsNormSq (show (⟨0, h0⟩ : Fin n) ≤ i0 from Nat.zero_le _)
  have hpow : (2 : K) ^ i0.val ≤ 2 ^ (n - 1) :=
    pow_le_pow_right₀ (by norm_num) (by have := i0.2; omega)
  have hB := gsNormSq_nonneg b i0
  calc b ⟨0, h0⟩ ⬝ᵥ b ⟨0, h0⟩ ≤ 2 ^ i0.val * gsNormSq b i0 := h1
    _ ≤ 2 ^ (n - 1) * gsNormSq b i0 := mul_le_mul_of_nonneg_right hpow hB
    _ ≤ 2 ^ (n - 1) * _ := mul_le_mul_of_nonneg_left hle (pow_nonneg (by norm_num) _)

omit [IsStrictOrderedRing K] in
/-- If `t` vectors are linearly independent over `K`, they do not all lie in the span of `j < t`
vectors `b_0, …, b_{j−1}`. -/
theorem exists_not_mem_span_Iio {t : ℕ} {x : Fin t → Fin m → K} (hli : LinearIndependent K x)
    (b : Fin n → Fin m → K) (j : Fin n) (hj : j.val < t) :
    ∃ l, x l ∉ Submodule.span K (b '' Set.Iio j) := by
  by_contra h
  push Not at h
  set s : Finset (Fin m → K) := (Finset.Iio j).image b with hs
  have hspan : Submodule.span K (Set.range x) ≤ Submodule.span K (s : Set (Fin m → K)) := by
    rw [Submodule.span_le]
    rintro v ⟨l, rfl⟩
    have := h l
    rw [hs, Finset.coe_image, Finset.coe_Iio]
    exact this
  have := FiniteDimensional.span_finset K s
  have h1 := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, Fintype.card_fin] at h1
  have h2 : Set.finrank K (s : Set (Fin m → K)) ≤ s.card := finrank_span_finset_le_card s
  have h3 : s.card ≤ j.val := by
    rw [hs]
    exact le_trans Finset.card_image_le (by rw [Fin.card_Iio])
  unfold Set.finrank at h2
  omega

/-- **[LLL82, Proposition (1.12)], strong form.** For a reduced family `b` and linearly independent
`x_1, …, x_t ∈ L`, for every `j ≤ t` (0-indexed `j < t`) there is an `l` with
`|b_j|² ≤ 2^{n−1}|x_l|²`. -/
theorem IsLLLReduced.exists_dot_le {b : Fin n → Fin m → K} (hb : IsLLLReduced b) {t : ℕ}
    (x : Fin t → Fin m → K) (hx : ∀ l, x l ∈ Submodule.span ℤ (Set.range b))
    (hli : LinearIndependent K x) (j : Fin n) (hj : j.val < t) :
    ∃ l, b j ⬝ᵥ b j ≤ 2 ^ (n - 1) * (x l ⬝ᵥ x l) := by
  obtain ⟨l, hl⟩ := exists_not_mem_span_Iio hli b j hj
  refine ⟨l, ?_⟩
  obtain ⟨c, hc⟩ := exists_int_coeffs (hx l)
  have hx0 : ∑ i, (c i : K) • b i ≠ 0 := by
    rw [← hc]
    intro h0
    rw [h0] at hl
    exact hl (Submodule.zero_mem _)
  obtain ⟨i0, hc0, htop, hle⟩ := exists_top_index c hx0
  -- the top index is at least `j`
  have hji : j ≤ i0 := by
    by_contra hlt
    rw [not_le] at hlt
    apply hl
    rw [hc]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i < j
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have : c i = 0 := htop i (lt_of_lt_of_le hlt (not_lt.1 hi))
      rw [this, Int.cast_zero, zero_smul]
      exact Submodule.zero_mem _
  have h1 := hb.dot_le_pow_mul_gsNormSq hji
  have hpow : (2 : K) ^ i0.val ≤ 2 ^ (n - 1) :=
    pow_le_pow_right₀ (by norm_num) (by have := i0.2; omega)
  have hB := gsNormSq_nonneg b i0
  rw [← hc] at hle
  calc b j ⬝ᵥ b j ≤ 2 ^ i0.val * gsNormSq b i0 := h1
    _ ≤ 2 ^ (n - 1) * gsNormSq b i0 := mul_le_mul_of_nonneg_right hpow hB
    _ ≤ 2 ^ (n - 1) * (x l ⬝ᵥ x l) := mul_le_mul_of_nonneg_left hle (pow_nonneg (by norm_num) _)

/-- **[LLL82, Proposition (1.12)]** "Let `L ⊂ ℝⁿ` be a lattice with reduced basis `b_1, …, b_n`. Let
`x_1, …, x_t ∈ L` be linearly independent. Then `|b_j|² ≤ 2^{n−1}·max{|x_1|², …, |x_t|²}` for
`j = 1, …, t`." -/
theorem IsLLLReduced.dot_le_sup {b : Fin n → Fin m → K} (hb : IsLLLReduced b) {t : ℕ}
    (x : Fin t → Fin m → K) (hx : ∀ l, x l ∈ Submodule.span ℤ (Set.range b))
    (hli : LinearIndependent K x) (j : Fin n) (hj : j.val < t) :
    b j ⬝ᵥ b j ≤ 2 ^ (n - 1) *
      (Finset.univ : Finset (Fin t)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun l => x l ⬝ᵥ x l) := by
  obtain ⟨l, hl⟩ := hb.exists_dot_le x hx hli j hj
  exact le_trans hl (mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun l => x l ⬝ᵥ x l) (Finset.mem_univ l)) (pow_nonneg (by norm_num) _))

end Reduced

section Real

variable {n : ℕ}

/-- `√((v, v))`, the Euclidean length `|v|` of [LLL82]. -/
theorem sqrt_dot_self_nonneg (v : Fin n → ℝ) : 0 ≤ Real.sqrt (v ⬝ᵥ v) := Real.sqrt_nonneg _

/-- **[LLL82, (1.10)] Hadamard's inequality**: `d(L) = |det(b_1, …, b_n)| ≤ ∏ |b_i|` (real, full
rank `n = m`; reducedness is not needed). -/
theorem abs_det_le_prod_sqrt (b : Fin n → Fin n → ℝ) :
    |(Matrix.of b).det| ≤ ∏ i, Real.sqrt (b i ⬝ᵥ b i) := by
  have h := gsDet_le_prod_dot b
  rw [gsDet_eq_det_sq] at h
  have hprod : (∏ i, Real.sqrt (b i ⬝ᵥ b i)) ^ 2 = ∏ i, b i ⬝ᵥ b i := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (dot_self_nonneg (b i))
  rw [← hprod, ← sq_abs] at h
  exact (sq_le_sq₀ (abs_nonneg _) (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)).1 h

theorem two_rpow_sq (n : ℕ) :
    ((2 : ℝ) ^ ((n * (n - 1) : ℕ) / 4 : ℝ)) ^ 2 = 2 ^ (n * (n - 1) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
  congr 1
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
  rw [hk, show k + k = 2 * k by ring, Nat.mul_div_cancel_left k (by norm_num)]
  push_cast
  ring

/-- **[LLL82, (1.8)]** (literal form) For a reduced basis `b_1, …, b_n` of a full-rank lattice
`L ⊂ ℝⁿ`, `d(L) ≤ ∏_{i=1}^{n} |b_i| ≤ 2^{n(n−1)/4} d(L)` with `d(L) = |det(b_1, …, b_n)|` (1.1). -/
theorem IsLLLReduced.prop_1_8_real {b : Fin n → Fin n → ℝ} (hb : IsLLLReduced b) :
    |(Matrix.of b).det| ≤ ∏ i, Real.sqrt (b i ⬝ᵥ b i) ∧
      ∏ i, Real.sqrt (b i ⬝ᵥ b i) ≤ (2 : ℝ) ^ ((n * (n - 1) : ℕ) / 4 : ℝ) * |(Matrix.of b).det| := by
  refine ⟨abs_det_le_prod_sqrt b, ?_⟩
  have h := hb.prod_dot_le.2
  rw [gsDet_eq_det_sq] at h
  have hprod : (∏ i, Real.sqrt (b i ⬝ᵥ b i)) ^ 2 = ∏ i, b i ⬝ᵥ b i := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (dot_self_nonneg (b i))
  have hrhs : ((2 : ℝ) ^ ((n * (n - 1) : ℕ) / 4 : ℝ) * |(Matrix.of b).det|) ^ 2 =
      2 ^ (n * (n - 1) / 2) * (Matrix.of b).det ^ 2 := by
    rw [mul_pow, two_rpow_sq, sq_abs]
  rw [← hprod, ← hrhs] at h
  exact (sq_le_sq₀ (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (abs_nonneg _))).1 h

/-- **[LLL82, (1.9)]** (literal form) For a reduced basis `b_1, …, b_n` (`n ≥ 1`) of a full-rank lattice
`L ⊂ ℝⁿ`, `|b_1| ≤ 2^{(n−1)/4} d(L)^{1/n}` with `d(L) = |det(b_1, …, b_n)|`. -/
theorem IsLLLReduced.prop_1_9_real {b : Fin n → Fin n → ℝ} (hb : IsLLLReduced b) (h0 : 0 < n) :
    Real.sqrt (b ⟨0, h0⟩ ⬝ᵥ b ⟨0, h0⟩) ≤
      (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 4) * |(Matrix.of b).det| ^ ((1 : ℝ) / n) := by
  have h := hb.dot_first_pow_le h0
  rw [gsDet_eq_det_sq] at h
  set a := Real.sqrt (b ⟨0, h0⟩ ⬝ᵥ b ⟨0, h0⟩) with ha
  set D := |(Matrix.of b).det| with hD
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := abs_nonneg _
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.1 h0)
  -- `a^(2n) ≤ 2^{n(n−1)/2} D²`
  have h1 : (a ^ 2) ^ n ≤ 2 ^ (n * (n - 1) / 2) * D ^ 2 := by
    rw [ha, Real.sq_sqrt (dot_self_nonneg _), hD, sq_abs]
    exact h
  set r := (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 4) * D ^ ((1 : ℝ) / n) with hr
  have hr0 : 0 ≤ r := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hD0 _)
  -- `r^(2n) = 2^{n(n−1)/2} D²`
  have hr2n : (r ^ 2) ^ n = 2 ^ (n * (n - 1) / 2) * D ^ 2 := by
    rw [hr, mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (D ^ ((1 : ℝ) / n)) 2,
      ← Real.rpow_mul hD0, ← Real.rpow_natCast ((2 : ℝ) ^ _) n, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (D ^ _) n, ← Real.rpow_mul hD0]
    have e1 : ((n - 1 : ℕ) : ℝ) / 4 * ((2 : ℕ) : ℝ) * (n : ℝ) = ((n * (n - 1) / 2 : ℕ) : ℝ) := by
      obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
      rw [hk, show k + k = 2 * k by ring, Nat.mul_div_cancel_left k (by norm_num)]
      have : ((n * (n - 1) : ℕ) : ℝ) = 2 * k := by exact_mod_cast hk.trans (by ring)
      push_cast at this ⊢
      linarith
    have e2 : (1 : ℝ) / n * ((2 : ℕ) : ℝ) * (n : ℝ) = ((2 : ℕ) : ℝ) := by
      field_simp
    rw [e1, e2, Real.rpow_natCast, Real.rpow_natCast]
  rw [← hr2n, ← pow_mul, ← pow_mul] at h1
  exact (pow_le_pow_iff_left₀ ha0 hr0 (by positivity)).1 h1

end Real

end ShortestVectorLIP.LLL
