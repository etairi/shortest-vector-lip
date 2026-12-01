import ShortestVectorLIP.MV13.Covering
import ShortestVectorLIP.MV13.IntLattice
import ShortestVectorLIP.LLL.Reduced

/-!
# MV13.GSBridge

The bridge between the two Gram–Schmidt orthogonalizations used for [MV13] (D. Micciancio,
P. Voulgaris, *A deterministic single exponential time algorithm for most lattice problems based on
Voronoi cell computations*, SIAM J. Comput. 42(3) (2013) 1364–1391) in this folder (new; not from
the superlattice-svp formalization).

The computable algorithms work on an integer basis `B : Fin r → Fin m → ℤ` and its rational
Gram–Schmidt data from our LLL library `ShortestVectorLIP.LLL` (`gso`, `mu`, `gsNormSq`, `proj` of
`toK B : Fin r → Fin m → ℚ`, with the dot product `⬝ᵥ`), while the geometric statements ported from
the superlattice-svp formalization (`MV13.Covering`) use Mathlib's `gramSchmidt ℝ` of the rows
`rowsE B` in `Euclidean m`. This module identifies the two, so that the rational quantities computed
by the algorithms can be fed to the real-geometry lemmas.

* `rowsE_eq_toEQ_toK`; `gramSchmidt_rowsE`: `gramSchmidt ℝ (rowsE B) i = toEQ (gso (toK B) i)` (no
  independence needed); `norm_sq_gramSchmidt_rowsE`: `‖b*ᵢ‖² = gsNormSq (toK B) i`.
* `gsc_rowsE`, `perp_rowsE`, `norm_sq_perp_rowsE`: the Gram–Schmidt coordinates `gsc` and the
  orthogonal component `π⊥_B(t)` (`perp`) of an integer target are the rational ones
  (`(t, b*ᵢ)/B_i` and `proj (toK B) r t`).
* `coveringRadius_sq_le_rowsE`: `4 μ(L(B))² ≤ Σᵢ B_i` (nearest-plane rounding, MV13 §2 and the
  proof of Lemma 4.6).
* Scaling (for the basis `2B`): `gso_smul_family`, `gsNormSq_smul_family`, `mu_smul_family` (over
  any field), `IsLLLReduced.smul_family`, `toK_two_smul`. Like everything here,
  `IsLLLReduced.smul_family` lives in `ShortestVectorLIP.MV13`, so it is applied as
  `IsLLLReduced.smul_family hb hc`, not by dot notation on `hb : LLL.IsLLLReduced b`.
* Prefixes `B_j`: `toK_prefixZ`, `isLLLReduced_prefixFam`, `isLLLReduced_prefixZ`,
  `gsNormSq_prefixZ`.
* `sum_gsNormSq_le_of_isLLLReduced`: `Σᵢ B_i ≤ (2^{r+1} − 1) B_r` for an LLL-reduced family of
  `r + 1` vectors (the bound used by `RankReduce`).
* `lemma_4_6_isLLLReduced`: [MV13, Lemma 4.6] for our LLL-reduced integer bases. MV13 §2: "The LLL
  basis reduction algorithm [LLL82], on input a lattice basis, outputs a basis for the same lattice
  such that `‖b*_{i+1}‖² ≥ ‖b*_i‖²/2` for all `i`"; for `IsLLLReduced` this is
  `IsLLLReduced.gsNormSq_le_two_mul`, transported to `gramSchmidt ℝ` by `norm_sq_gramSchmidt_rowsE`.
-/

noncomputable section

open Set Submodule InnerProductSpace
open ShortestVectorLIP.LLL

namespace ShortestVectorLIP.MV13

variable {m r : ℕ}

/-! ## Gram–Schmidt vectors of integer rows -/

/-- The `i`-th row of `B` is `toEQ` of the `i`-th rational row. -/
theorem rowsE_eq_toEQ_toK (B : Fin r → Fin m → ℤ) (i : Fin r) :
    rowsE B i = toEQ ((toK B : Fin r → Fin m → ℚ) i) :=
  (toEQ_vecK (B i)).symm

/-- **Mathlib's Gram–Schmidt vectors of the rows of an integer matrix are the rational ones of our
LLL library**: `gramSchmidt ℝ (rowsE B) i = toEQ (gso (toK B) i)`. No independence is needed. -/
theorem gramSchmidt_rowsE (B : Fin r → Fin m → ℤ) (i : Fin r) :
    gramSchmidt ℝ (rowsE B) i = toEQ (gso (toK B : Fin r → Fin m → ℚ) i) := by
  induction i using WellFoundedLT.induction
  next i ih =>
    refine gramSchmidt_eq_of ?_ fun j hj => ?_
    · have h : rowsE B i - toEQ (gso (toK B : Fin r → Fin m → ℚ) i) =
          ∑ j ∈ Finset.Iio i, ((mu (toK B : Fin r → Fin m → ℚ) i j : ℚ) : ℝ) •
            gramSchmidt ℝ (rowsE B) j := by
        rw [rowsE_eq_toEQ_toK, ← toEQ_sub, gso_eq _ i, sub_sub_cancel, toEQ_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [toEQ_smul, ih j (Finset.mem_Iio.mp hj)]
      rw [h, ← span_gramSchmidt_Iio ℝ (rowsE B) i]
      exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
        (subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
    · rw [rowsE_eq_toEQ_toK, inner_toEQ, b_dot_gso_of_lt _ hj, Rat.cast_zero]

/-- `‖b*ᵢ‖² = B_i = gsNormSq (toK B) i` for the rows of an integer matrix. -/
theorem norm_sq_gramSchmidt_rowsE (B : Fin r → Fin m → ℤ) (i : Fin r) :
    ‖gramSchmidt ℝ (rowsE B) i‖ ^ 2 = ((gsNormSq (toK B : Fin r → Fin m → ℚ) i : ℚ) : ℝ) := by
  rw [gramSchmidt_rowsE, norm_sq_toEQ]
  rfl

/-- The Gram–Schmidt coordinate of an integer target: `gsc (rowsE B) i t = (t, b*ᵢ)/B_i`. -/
theorem gsc_rowsE (B : Fin r → Fin m → ℤ) (i : Fin r) (t : Fin m → ℤ) :
    gsc (rowsE B) i (toE t) = (((vecK t ⬝ᵥ gso (toK B : Fin r → Fin m → ℚ) i) /
      gsNormSq (toK B : Fin r → Fin m → ℚ) i : ℚ) : ℝ) := by
  rw [gsc, norm_sq_gramSchmidt_rowsE, gramSchmidt_rowsE, ← toEQ_vecK, inner_toEQ, Rat.cast_div]

/-- The component of an integer target orthogonal to the span of the rows is the rational
projection: `π⊥_B(t) = proj (toK B) r t`. -/
theorem perp_rowsE (B : Fin r → Fin m → ℤ) (t : Fin m → ℤ) :
    perp (rowsE B) (toE t) = toEQ (proj (toK B : Fin r → Fin m → ℚ) r (vecK t)) := by
  have hf : Finset.univ.filter (fun j : Fin r => j.val < r) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => j.2
  rw [perp, proj, hf, toEQ_sub, toEQ_vecK, toEQ_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toEQ_smul, gsc_rowsE, gramSchmidt_rowsE]

/-- `‖π⊥_B(t)‖² = (proj (toK B) r t, proj (toK B) r t)`. -/
theorem norm_sq_perp_rowsE (B : Fin r → Fin m → ℤ) (t : Fin m → ℤ) :
    ‖perp (rowsE B) (toE t)‖ ^ 2 = (((proj (toK B : Fin r → Fin m → ℚ) r (vecK t)) ⬝ᵥ
      (proj (toK B : Fin r → Fin m → ℚ) r (vecK t)) : ℚ) : ℝ) := by
  rw [perp_rowsE, norm_sq_toEQ]

/-- **The covering radius of an integer lattice** (nearest-plane rounding, MV13 §2 and the proof of
Lemma 4.6): `4 μ(L(B))² ≤ Σᵢ B_i`. -/
theorem coveringRadius_sq_le_rowsE {B : Fin r → Fin m → ℤ} (hB : LinearIndependent ℤ B) :
    4 * coveringRadius (rowsE B) ^ 2 ≤
      ((∑ i, gsNormSq (toK B : Fin r → Fin m → ℚ) i : ℚ) : ℝ) := by
  have h := coveringRadius_sq_le (linearIndependent_rowsE hB)
  have hs : ∑ i, ‖gramSchmidt ℝ (rowsE B) i‖ ^ 2 =
      ((∑ i, gsNormSq (toK B : Fin r → Fin m → ℚ) i : ℚ) : ℝ) := by
    rw [Rat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => norm_sq_gramSchmidt_rowsE B i
  rw [hs] at h
  linarith

/-! ## Scaling -/

section Scaling

variable {K : Type*} [Field K]

/-- **Scaling the family scales the Gram–Schmidt vectors**: `(c b)*ᵢ = c b*ᵢ` (`c ≠ 0`). -/
theorem gso_smul_family (c : K) (hc : c ≠ 0) (b : Fin r → Fin m → K) (i : Fin r) :
    gso (fun j => c • b j) i = c • gso b i := by
  induction i using WellFoundedLT.induction
  next i ih =>
    have hmu : ∀ j ∈ Finset.Iio i, mu (fun j => c • b j) i j = mu b i j := by
      intro j hj
      simp only [mu, ih j (Finset.mem_Iio.mp hj), smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc]
    rw [gso_eq (fun j => c • b j) i, gso_eq b i, smul_sub, Finset.smul_sum]
    refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j hj => ?_)
    rw [hmu j hj, ih j (Finset.mem_Iio.mp hj), smul_comm]

/-- `B_i(c b) = c² B_i(b)` (`c ≠ 0`). -/
theorem gsNormSq_smul_family (c : K) (hc : c ≠ 0) (b : Fin r → Fin m → K) (i : Fin r) :
    gsNormSq (fun j => c • b j) i = c ^ 2 * gsNormSq b i := by
  simp only [gsNormSq, gso_smul_family c hc b i, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- `μᵢⱼ(c b) = μᵢⱼ(b)` (`c ≠ 0`). -/
theorem mu_smul_family (c : K) (hc : c ≠ 0) (b : Fin r → Fin m → K) (i j : Fin r) :
    mu (fun j => c • b j) i j = mu b i j := by
  simp only [mu, gso_smul_family c hc b j, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **A nonzero multiple of an LLL-reduced family is LLL-reduced** (both conditions (1.4) and
(1.5) of [LLL82] are invariant under scaling). -/
theorem IsLLLReduced.smul_family {b : Fin r → Fin m → K} (hb : IsLLLReduced b) {c : K}
    (hc : c ≠ 0) :
    IsLLLReduced (fun j => c • b j) := by
  refine ⟨fun i j hji => ?_, fun i j hij => ?_⟩
  · rw [mu_smul_family c hc b i j]
    exact hb.1 i j hji
  · have hv : gso (fun j => c • b j) i + mu (fun j => c • b j) i j • gso (fun j => c • b j) j =
        c • (gso b i + mu b i j • gso b j) := by
      rw [mu_smul_family c hc b i j, gso_smul_family c hc b i, gso_smul_family c hc b j,
        smul_add, smul_comm c (mu b i j) (gso b j)]
    rw [hv, gsNormSq_smul_family c hc b j, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    have h := hb.2 i j hij
    calc 3 / 4 * (c ^ 2 * gsNormSq b j) = c ^ 2 * (3 / 4 * gsNormSq b j) := by ring
      _ ≤ c ^ 2 * ((gso b i + mu b i j • gso b j) ⬝ᵥ (gso b i + mu b i j • gso b j)) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg c)
      _ = c * (c * ((gso b i + mu b i j • gso b j) ⬝ᵥ (gso b i + mu b i j • gso b j))) := by
          ring

end Scaling

/-- The rational family of `2B` is `2` times the rational family of `B`. -/
theorem toK_two_smul (B : Fin r → Fin m → ℤ) :
    (toK (fun i => (2 : ℤ) • B i) : Fin r → Fin m → ℚ) = fun i => (2 : ℚ) • toK B i := by
  funext i c
  simp [toK]

/-! ## Prefixes -/

/-- The rational family of the prefix `B_j` is the prefix of the rational family of `B`. -/
theorem toK_prefixZ {K : Type*} [Field K] (B : Fin r → Fin m → ℤ) {j : ℕ} (hj : j ≤ r) :
    (toK (prefixZ B j) : Fin j → Fin m → K) = prefixFam (toK B : Fin r → Fin m → K) j hj := by
  funext s
  rw [toK_apply, prefixZ_apply B hj s]
  rfl

/-- A prefix of an LLL-reduced family is LLL-reduced. -/
theorem isLLLReduced_prefixFam {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {b : Fin r → Fin m → K} (hb : IsLLLReduced b) {j : ℕ} (hj : j ≤ r) :
    IsLLLReduced (prefixFam b j hj) := by
  have hmu : ∀ s t : Fin j,
      mu (prefixFam b j hj) s t = mu b (Fin.castLE hj s) (Fin.castLE hj t) := by
    intro s t
    unfold mu
    rw [gso_prefixFam]
    rfl
  have hB : ∀ s : Fin j, gsNormSq (prefixFam b j hj) s = gsNormSq b (Fin.castLE hj s) := by
    intro s
    unfold gsNormSq
    rw [gso_prefixFam]
  refine ⟨fun s t hts => ?_, fun s t hts => ?_⟩
  · rw [hmu]
    exact hb.1 _ _ (show Fin.castLE hj t < Fin.castLE hj s from hts)
  · rw [hmu, hB, gso_prefixFam, gso_prefixFam]
    exact hb.2 _ _ hts

/-- **The prefix `B_j` of an LLL-reduced integer basis is LLL-reduced.** -/
theorem isLLLReduced_prefixZ {B : Fin r → Fin m → ℤ}
    (hB : IsLLLReduced (toK B : Fin r → Fin m → ℚ)) {j : ℕ} (hj : j ≤ r) :
    IsLLLReduced (toK (prefixZ B j) : Fin j → Fin m → ℚ) := by
  rw [toK_prefixZ B hj]
  exact isLLLReduced_prefixFam hB hj

/-- The Gram–Schmidt norms of the prefix `B_j` are those of `B`. -/
theorem gsNormSq_prefixZ {B : Fin r → Fin m → ℤ} {j : ℕ} (hj : j ≤ r) (i : Fin j) :
    gsNormSq (toK (prefixZ B j) : Fin j → Fin m → ℚ) i =
      gsNormSq (toK B : Fin r → Fin m → ℚ) (Fin.castLE hj i) := by
  rw [toK_prefixZ B hj]
  unfold gsNormSq
  rw [gso_prefixFam]

/-! ## Bounds for LLL-reduced bases -/

/-- **The fuel bound of `RankReduce`**: for an LLL-reduced family of `r + 1` vectors,
`Σᵢ B_i ≤ (2^{r+1} − 1) B_r` ([LLL82, proof of (1.6)]: `B_i ≤ 2^{r−i} B_r`). -/
theorem sum_gsNormSq_le_of_isLLLReduced {b : Fin (r + 1) → Fin m → ℚ} (hb : IsLLLReduced b) :
    ∑ i, gsNormSq b i ≤ (2 ^ (r + 1) - 1) * gsNormSq b (Fin.last r) := by
  have h := hb.sum_gsNormSqNat_le r (Nat.lt_succ_self r)
  have hsum : ∑ i, gsNormSq b i =
      ∑ t ∈ Finset.range r, gsNormSqNat b t + gsNormSq b (Fin.last r) := by
    rw [Fin.sum_univ_castSucc, ← Fin.sum_univ_eq_sum_range (gsNormSqNat b) r]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [gsNormSqNat, show (i : ℕ) < r + 1 by omega, ↓reduceDIte]
    rfl
  have he : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := rfl
  rw [he] at h
  rw [hsum]
  linarith

/-- **[MV13, Lemma 4.6] for our LLL-reduced integer bases**: `μ(Λ_k)/‖b*_k‖ < 2^{(k−2)/2}` for
every `1 ≤ k ≤ r` in MV13's 1-based indexing, which is `k + 1` here: `Λ_{k+1} = L(b₀, …, b_k)` is
`latOf (pref (rowsE B) _)` and `b*_{k+1}` is `gramSchmidt ℝ (rowsE B) k`. MV13 only use that an
LLL-reduced basis has `‖b*_{i+1}‖² ≥ ‖b*_i‖²/2` (§2), which is
`IsLLLReduced.gsNormSq_le_two_mul`. -/
theorem lemma_4_6_isLLLReduced {B : Fin r → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    (hred : IsLLLReduced (toK B : Fin r → Fin m → ℚ)) (k : Fin r) :
    coveringRadius (pref (rowsE B) (show (k : ℕ) + 1 ≤ r by omega)) /
        ‖gramSchmidt ℝ (rowsE B) k‖ <
      (2 : ℝ) ^ ((((k : ℕ) + 1 : ℕ) - 2 : ℝ) / 2) := by
  refine lemma_4_6 (linearIndependent_rowsE hB) (fun p q hpq => ?_) k
  rw [norm_sq_gramSchmidt_rowsE, norm_sq_gramSchmidt_rowsE]
  exact_mod_cast hred.gsNormSq_le_two_mul hpq

end ShortestVectorLIP.MV13

end
