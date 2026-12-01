import ShortestVectorLIP.MV13.Basic

/-!
# MV13.Covering

[MV13, §2 and §4.2] (D. Micciancio, P. Voulgaris, *A deterministic single exponential time algorithm
for most lattice problems based on Voronoi cell computations*, SIAM J. Comput. 42(3) (2013)
1364–1391): the covering radius `μ(Λ) = sup_{t ∈ span(Λ)} dist(t, Λ)` of a lattice `Λ = L(B)` of
rank `r` in `Euclidean n`, the Gram–Schmidt coordinates used by `RankReduce`, [MV13, Lemma 4.6], and
the geometric facts of the proof of [MV13, Lemma 4.7].

This module is adapted from the superlattice-svp formalization (`ExactCVP/Covering.lean`, without
its `lemma_4_6_lll`, which used that repository's LLL, and the geometric lemmas of
`ExactCVP/RankReduce.lean`). The proofs are theirs; the only changes are that their
`LatticeReduction.gramSchmidt_castLE` and `LatticeReduction.discreteTopology_span_int` are replaced
by the copies in `MV13.Basic`, and docstrings were added to the lemmas that had none.

* `gsc b i y = ⟨y, b*ᵢ⟩/‖b*ᵢ‖²`, `perp b y = y − Σᵢ gsc b i y · b*ᵢ` (the component of `y`
  orthogonal to `span(B)`, MV13's `π⊥_B(y)`), and `norm_sq_eq_gsc`:
  `‖y‖² = Σᵢ gsc b i y² ‖b*ᵢ‖² + ‖perp b y‖²`.
* `exists_near` (nearest-plane rounding, MV13 §2 and the proof of Lemma 4.6: "the set
  `{Σ xᵢ b*ᵢ : −½ ≤ xᵢ < ½}` is a fundamental region of `Λ_k` and is contained in a ball of radius
  `ρ_k = ½ √(Σ ‖b*ᵢ‖²)`"): every `x ∈ span(B)` has a lattice point `v` with
  `‖x − v‖² ≤ ¼ Σ ‖b*ᵢ‖²`.
* `coveringRadius b`, `infDist_le_coveringRadius`, `coveringRadius_sq_le` (`μ² ≤ ¼ Σ ‖b*ᵢ‖²`).
* `norm_sq_le_coveringRadius`: a shortest vector `u` of `t + Λ` has `‖u‖² ≤ μ(Λ)² + ‖π⊥(t)‖²`
  (MV13, proof of Lemma 4.7).
* `pref b hk`, the prefix `B_k`; `lemma_4_6_sq`, `lemma_4_6`: [MV13, Lemma 4.6] for bases with
  `‖b*ᵢ‖² ≤ 2‖b*ᵢ₊₁‖²` (MV13's LLL property).
* Layers (MV13, proof of Lemma 4.7): `latOf_le_span`, `latOf_castSucc_le`, `exists_layer`
  (`L(B_n) = L(B_{n−1}) + ℤ bₙ`), `gsc_last_of_mem`, `layer_norm_sq_ge` (every point of the layer
  `(t + i bₙ) + L(B_{n−1})` has squared norm at least `(i + α)²‖b*ₙ‖² + ‖π⊥(t)‖²`), and
  `exists_shortest` (every coset of a lattice has a shortest vector).
-/

noncomputable section

open Set Submodule Finset InnerProductSpace

namespace ShortestVectorLIP.MV13

variable {n r : ℕ}

/-! ## Gram–Schmidt coordinates -/

/-- The Gram–Schmidt coordinate `⟨y, b*ᵢ⟩/‖b*ᵢ‖²`. -/
def gsc (b : Fin r → Euclidean n) (i : Fin r) (y : Euclidean n) : ℝ :=
  inner ℝ y (gramSchmidt ℝ b i) / ‖gramSchmidt ℝ b i‖ ^ 2

/-- `gsc b i` is additive. -/
theorem gsc_add (b : Fin r → Euclidean n) (i : Fin r) (y y' : Euclidean n) :
    gsc b i (y + y') = gsc b i y + gsc b i y' := by
  simp only [gsc, inner_add_left, add_div]

/-- `gsc b i` commutes with subtraction. -/
theorem gsc_sub (b : Fin r → Euclidean n) (i : Fin r) (y y' : Euclidean n) :
    gsc b i (y - y') = gsc b i y - gsc b i y' := by
  simp only [gsc, inner_sub_left, sub_div]

/-- `gsc b i` is homogeneous. -/
theorem gsc_smul (b : Fin r → Euclidean n) (i : Fin r) (c : ℝ) (y : Euclidean n) :
    gsc b i (c • y) = c * gsc b i y := by
  simp only [gsc, real_inner_smul_left, mul_div_assoc]

/-- `gsc b i (k • y) = k · gsc b i y` for `k ∈ ℤ`. -/
theorem gsc_zsmul (b : Fin r → Euclidean n) (i : Fin r) (k : ℤ) (y : Euclidean n) :
    gsc b i (k • y) = k * gsc b i y := by
  rw [← Int.cast_smul_eq_zsmul ℝ, gsc_smul]

/-- The Gram–Schmidt vectors of a linearly independent family are nonzero. -/
theorem gs_ne_zero {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) (i : Fin r) :
    gramSchmidt ℝ b i ≠ 0 :=
  gramSchmidt_ne_zero i hb

/-- `‖b*ᵢ‖² > 0` for a linearly independent family. -/
theorem gs_normSq_pos {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) (i : Fin r) :
    0 < ‖gramSchmidt ℝ b i‖ ^ 2 := by
  have := norm_pos_iff.mpr (gs_ne_zero hb i); positivity

/-- `⟨bᵢ, b*ᵢ⟩ = ‖b*ᵢ‖²`. -/
theorem inner_self_gs (b : Fin r → Euclidean n) (i : Fin r) :
    inner ℝ (b i) (gramSchmidt ℝ b i) = ‖gramSchmidt ℝ b i‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ b i]
  rw [inner_add_left, sum_inner, real_inner_self_eq_norm_sq]
  rw [Finset.sum_eq_zero fun j hj => ?_, add_zero]
  rw [real_inner_smul_left, gramSchmidt_orthogonal ℝ b (ne_of_lt (Finset.mem_Iio.mp hj)),
    mul_zero]

/-- `gsc b i bᵢ = 1`. -/
theorem gsc_self {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) (i : Fin r) :
    gsc b i (b i) = 1 := by
  rw [gsc, inner_self_gs, div_self (gs_normSq_pos hb i).ne']

/-- `gsc b i bⱼ = 0` for `j < i`. -/
theorem gsc_of_lt (b : Fin r → Euclidean n) {i j : Fin r} (h : j < i) : gsc b i (b j) = 0 := by
  rw [gsc, real_inner_comm, gramSchmidt_inv_triangular ℝ b h, zero_div]

/-- `gsc b i b*ⱼ = δᵢⱼ`. -/
theorem gsc_gs {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) (i j : Fin r) :
    gsc b i (gramSchmidt ℝ b j) = if j = i then 1 else 0 := by
  split_ifs with h
  · subst h; rw [gsc, real_inner_self_eq_norm_sq, div_self (gs_normSq_pos hb j).ne']
  · rw [gsc, gramSchmidt_orthogonal ℝ b h, zero_div]

/-- A vector of `span(B)` is `Σᵢ gsc b i y · b*ᵢ`. -/
theorem eq_sum_gsc {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) {y : Euclidean n}
    (hy : y ∈ span ℝ (range b)) : y = ∑ i, gsc b i y • gramSchmidt ℝ b i := by
  rw [← span_gramSchmidt ℝ b, mem_span_range_iff_exists_fun] at hy
  obtain ⟨c, rfl⟩ := hy
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [gsc, sum_inner, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mul_div_assoc,
      div_self (gs_normSq_pos hb i).ne', mul_one]
  · intro j _ hji
    rw [real_inner_smul_left, gramSchmidt_orthogonal ℝ b hji, mul_zero]
  · simp

/-- `‖Σᵢ cᵢ b*ᵢ‖² = Σᵢ cᵢ² ‖b*ᵢ‖²`. -/
theorem norm_sq_sum_gs (b : Fin r → Euclidean n) (c : Fin r → ℝ) :
    ‖∑ i, c i • gramSchmidt ℝ b i‖ ^ 2 = ∑ i, c i ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, gramSchmidt_orthogonal ℝ b (Ne.symm hji)]
    ring
  · simp

/-- **The component orthogonal to `span(B)`**: `π⊥_B(y) = y − Σᵢ gsc b i y · b*ᵢ`. -/
def perp (b : Fin r → Euclidean n) (y : Euclidean n) : Euclidean n :=
  y - ∑ i, gsc b i y • gramSchmidt ℝ b i

/-- `Σᵢ gsc b i y · b*ᵢ ∈ span(B)`. -/
theorem sum_gsc_mem_span (b : Fin r → Euclidean n) (y : Euclidean n) :
    ∑ i, gsc b i y • gramSchmidt ℝ b i ∈ span ℝ (range b) := by
  rw [← span_gramSchmidt ℝ b]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)

/-- `π⊥(y) ⊥ b*ᵢ`. -/
theorem inner_perp_gs {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) (y : Euclidean n)
    (i : Fin r) : inner ℝ (perp b y) (gramSchmidt ℝ b i) = 0 := by
  rw [perp, inner_sub_left, sum_inner, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, gsc, div_mul_cancel₀ _
      (gs_normSq_pos hb i).ne', sub_self]
  · intro j _ hji
    rw [real_inner_smul_left, gramSchmidt_orthogonal ℝ b hji, mul_zero]
  · simp

/-- `π⊥(y) ⊥ span(B)`. -/
theorem inner_perp_of_mem {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b)
    (y : Euclidean n) {s : Euclidean n} (hs : s ∈ span ℝ (range b)) :
    inner ℝ (perp b y) s = 0 := by
  rw [eq_sum_gsc hb hs, inner_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right, inner_perp_gs hb, mul_zero]

/-- The Gram–Schmidt coordinates of `π⊥(y)` vanish. -/
theorem gsc_perp {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) (y : Euclidean n)
    (i : Fin r) : gsc b i (perp b y) = 0 := by
  rw [gsc, inner_perp_gs hb, zero_div]

/-- `π⊥(y − s) = π⊥(y)` for `s ∈ span(B)`. -/
theorem perp_sub_of_mem {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) (y : Euclidean n)
    {s : Euclidean n} (hs : s ∈ span ℝ (range b)) : perp b (y - s) = perp b y := by
  have h := eq_sum_gsc hb hs
  unfold perp
  simp_rw [gsc_sub, sub_smul, Finset.sum_sub_distrib, ← h]
  abel

/-- **The orthogonal decomposition** `‖y‖² = Σᵢ gsc b i y² ‖b*ᵢ‖² + ‖π⊥(y)‖²`. -/
theorem norm_sq_eq_gsc {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) (y : Euclidean n) :
    ‖y‖ ^ 2 = ∑ i, gsc b i y ^ 2 * ‖gramSchmidt ℝ b i‖ ^ 2 + ‖perp b y‖ ^ 2 := by
  have hy : y = ∑ i, gsc b i y • gramSchmidt ℝ b i + perp b y := by rw [perp]; abel
  have horth : inner ℝ (∑ i, gsc b i y • gramSchmidt ℝ b i) (perp b y) = 0 := by
    rw [real_inner_comm]; exact inner_perp_of_mem hb y (sum_gsc_mem_span b y)
  conv_lhs => rw [hy]
  rw [norm_add_sq_real, horth, norm_sq_sum_gs]
  ring

/-! ## Nearest-plane rounding -/

/-- Nearest-plane rounding [Bab86] fixes the Gram–Schmidt coordinates from the last one down. -/
theorem exists_babai_partial {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b)
    (x : Euclidean n) (m : ℕ) (hm : m ≤ r) :
    ∃ g ∈ latOf b, ∀ i : Fin r, r - m ≤ (i : ℕ) →
      -(1 / 2 : ℝ) ≤ gsc b i (g + x) ∧ gsc b i (g + x) < 1 / 2 := by
  induction m with
  | zero => exact ⟨0, Submodule.zero_mem _, fun i hi => absurd hi (by omega)⟩
  | succ m ih =>
    obtain ⟨g, hg, hgood⟩ := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i : Fin r, (i : ℕ) = r - m - 1 := ⟨⟨r - m - 1, by omega⟩, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊gsc b i (g + x) + 1 / 2⌋ := ⟨_, rfl⟩
    refine ⟨g - k • b i, Submodule.sub_mem _ hg (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)), fun i' hi' => ?_⟩
    have hsplit : g - k • b i + x = (g + x) - k • b i := by abel
    rw [hsplit, gsc_sub, gsc_zsmul]
    by_cases hii : (i' : ℕ) = r - m - 1
    · have : i' = i := Fin.ext (hii.trans hi.symm)
      rw [this, gsc_self hb, mul_one]
      have h1 := Int.floor_le (gsc b i (g + x) + 1 / 2)
      have h2 := Int.lt_floor_add_one (gsc b i (g + x) + 1 / 2)
      rw [← hk] at h1 h2
      constructor <;> linarith
    · have hlt : i < i' := by rw [Fin.lt_def]; omega
      rw [gsc_of_lt b hlt, mul_zero, sub_zero]
      exact hgood i' (by omega)

/-- **The nearest-plane bound** (MV13, proof of Lemma 4.6): every `x ∈ span(B)` lies within
`ρ = ½ √(Σ ‖b*ᵢ‖²)` of the lattice. -/
theorem exists_near {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) {x : Euclidean n}
    (hx : x ∈ span ℝ (range b)) :
    ∃ v ∈ latOf b, ‖x - v‖ ^ 2 ≤ (1 / 4) * ∑ i, ‖gramSchmidt ℝ b i‖ ^ 2 := by
  obtain ⟨g, hg, hgood⟩ := exists_babai_partial hb x r le_rfl
  refine ⟨-g, (latOf b).neg_mem hg, ?_⟩
  have hgx : g + x ∈ span ℝ (range b) := by
    refine Submodule.add_mem _ ?_ hx
    have : latOf b ≤ (span ℝ (range b)).restrictScalars ℤ := by
      rw [Submodule.span_le]; exact fun _ h => subset_span h
    exact this hg
  rw [sub_neg_eq_add, add_comm, eq_sum_gsc hb hgx, norm_sq_sum_gs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hgood i (by omega)
  have : gsc b i (g + x) ^ 2 ≤ 1 / 4 := by nlinarith [h.1, h.2]
  nlinarith [sq_nonneg ‖gramSchmidt ℝ b i‖]

/-! ## The covering radius -/

/-- **The covering radius** `μ(L(B)) = sup_{t ∈ span(B)} dist(t, L(B))` (MV13 §2). -/
def coveringRadius (b : Fin r → Euclidean n) : ℝ :=
  sSup ((fun t => Metric.infDist t (latOf b : Set (Euclidean n))) ''
    (span ℝ (range b) : Set (Euclidean n)))

/-- `dist(t, L(B)) ≤ ½ √(Σ ‖b*ᵢ‖²)` for `t ∈ span(B)`. -/
theorem infDist_le_sqrt {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) {t : Euclidean n}
    (ht : t ∈ span ℝ (range b)) :
    Metric.infDist t (latOf b : Set (Euclidean n)) ≤
      Real.sqrt ((1 / 4) * ∑ i, ‖gramSchmidt ℝ b i‖ ^ 2) := by
  obtain ⟨v, hv, hle⟩ := exists_near hb ht
  calc Metric.infDist t (latOf b : Set (Euclidean n)) ≤ dist t v :=
        Metric.infDist_le_dist_of_mem hv
    _ = ‖t - v‖ := dist_eq_norm t v
    _ ≤ _ := Real.le_sqrt_of_sq_le hle

/-- The distances `dist(t, L(B))`, `t ∈ span(B)`, are bounded above. -/
theorem bddAbove_infDist {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) :
    BddAbove ((fun t => Metric.infDist t (latOf b : Set (Euclidean n))) ''
      (span ℝ (range b) : Set (Euclidean n))) :=
  ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact infDist_le_sqrt hb ht⟩

/-- `dist(t, L(B)) ≤ μ(L(B))` for `t ∈ span(B)`. -/
theorem infDist_le_coveringRadius {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b)
    {t : Euclidean n} (ht : t ∈ span ℝ (range b)) :
    Metric.infDist t (latOf b : Set (Euclidean n)) ≤ coveringRadius b :=
  le_csSup (bddAbove_infDist hb) ⟨t, ht, rfl⟩

/-- `μ(L(B)) ≥ 0`. -/
theorem coveringRadius_nonneg {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) :
    0 ≤ coveringRadius b :=
  le_trans Metric.infDist_nonneg (infDist_le_coveringRadius hb (Submodule.zero_mem _))

/-- `μ(L(B)) ≤ ½ √(Σ ‖b*ᵢ‖²)` (MV13, proof of Lemma 4.6). -/
theorem coveringRadius_le {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) :
    coveringRadius b ≤ Real.sqrt ((1 / 4) * ∑ i, ‖gramSchmidt ℝ b i‖ ^ 2) :=
  csSup_le ⟨_, 0, Submodule.zero_mem _, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact infDist_le_sqrt hb ht)

/-- `μ(L(B))² ≤ ¼ Σ ‖b*ᵢ‖²` (MV13, proof of Lemma 4.6). -/
theorem coveringRadius_sq_le {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) :
    coveringRadius b ^ 2 ≤ (1 / 4) * ∑ i, ‖gramSchmidt ℝ b i‖ ^ 2 := by
  have h := coveringRadius_le hb
  have h0 := coveringRadius_nonneg hb
  calc coveringRadius b ^ 2 ≤ Real.sqrt ((1 / 4) * ∑ i, ‖gramSchmidt ℝ b i‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = _ := Real.sq_sqrt (by positivity)

/-- **The distance to the lattice** (MV13, proof of Lemma 4.7): a shortest vector `u` of the coset
`t + Λ` satisfies `‖u‖² ≤ μ(Λ)² + ‖π⊥(t)‖²`. -/
theorem norm_sq_le_coveringRadius {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b)
    {t u : Euclidean n} (hmin : ∀ w, w - t ∈ latOf b → ‖u‖ ≤ ‖w‖) :
    ‖u‖ ^ 2 ≤ coveringRadius b ^ 2 + ‖perp b t‖ ^ 2 := by
  have hlat : latOf b ≤ (span ℝ (range b)).restrictScalars ℤ := by
    rw [Submodule.span_le]; exact fun _ h => subset_span h
  -- `q = t − π⊥(t) ∈ span(B)`, and `‖t − v‖² = ‖q − v‖² + ‖π⊥(t)‖²`
  have hq : t - perp b t ∈ span ℝ (range b) := by
    rw [perp, sub_sub_cancel]; exact sum_gsc_mem_span b t
  have hdec : ∀ v ∈ latOf b, ‖t - v‖ ^ 2 = ‖(t - perp b t) - v‖ ^ 2 + ‖perp b t‖ ^ 2 := by
    intro v hv
    have hs : (t - perp b t) - v ∈ span ℝ (range b) := Submodule.sub_mem _ hq (hlat hv)
    have h : t - v = ((t - perp b t) - v) + perp b t := by abel
    have h0 : inner ℝ ((t - perp b t) - v) (perp b t) = 0 := by
      rw [real_inner_comm]; exact inner_perp_of_mem hb t hs
    rw [h, norm_add_sq_real, h0]
    ring
  by_contra hlt
  push Not at hlt
  have hμ := infDist_le_coveringRadius hb hq
  have hμ0 := coveringRadius_nonneg hb
  have hpos : 0 < ‖u‖ ^ 2 - ‖perp b t‖ ^ 2 := by nlinarith
  have hlt' : Metric.infDist (t - perp b t) (latOf b : Set (Euclidean n)) <
      Real.sqrt (‖u‖ ^ 2 - ‖perp b t‖ ^ 2) := by
    refine lt_of_le_of_lt hμ ?_
    rw [Real.lt_sqrt hμ0]; linarith
  obtain ⟨v, hv, hdist⟩ := (Metric.infDist_lt_iff ⟨0, (latOf b).zero_mem⟩).mp hlt'
  rw [dist_eq_norm, Real.lt_sqrt (norm_nonneg _)] at hdist
  have h1 := hdec v hv
  have h2 := hmin (t - v) (by rw [sub_sub_cancel_left]; exact (latOf b).neg_mem hv)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  linarith

/-! ## Lemma 4.6 -/

/-- The prefix `B_k = (b₀, …, b_{k-1})` of `B`. -/
def pref (b : Fin r → Euclidean n) {k : ℕ} (hk : k ≤ r) : Fin k → Euclidean n :=
  b ∘ Fin.castLE hk

/-- A prefix of a linearly independent family is linearly independent. -/
theorem pref_linearIndependent {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) {k : ℕ}
    (hk : k ≤ r) : LinearIndependent ℝ (pref b hk) :=
  hb.comp _ (Fin.castLE_injective hk)

/-- From `‖b*ₚ‖² ≤ 2‖b*ₚ₊₁‖²`: `‖b*ᵢ‖² ≤ 2^{k−i} ‖b*ₖ‖²` (MV13, proof of Lemma 4.6). -/
theorem gs_sq_le_pow {b : Fin r → Euclidean n}
    (hlll : ∀ p k : Fin r, (p : ℕ) + 1 = k →
      ‖gramSchmidt ℝ b p‖ ^ 2 ≤ 2 * ‖gramSchmidt ℝ b k‖ ^ 2) :
    ∀ (d : ℕ) (i k : Fin r), (i : ℕ) + d = k →
      ‖gramSchmidt ℝ b i‖ ^ 2 ≤ 2 ^ d * ‖gramSchmidt ℝ b k‖ ^ 2 := by
  intro d
  induction d with
  | zero =>
    intro i k h
    have : i = k := Fin.ext (by omega)
    rw [this, pow_zero, one_mul]
  | succ d ih =>
    intro i k h
    have hi1 : (i : ℕ) + 1 < r := by omega
    have h1 := hlll i ⟨i + 1, hi1⟩ rfl
    have h2 := ih ⟨i + 1, hi1⟩ k (by simp; omega)
    calc ‖gramSchmidt ℝ b i‖ ^ 2 ≤ 2 * ‖gramSchmidt ℝ b ⟨i + 1, hi1⟩‖ ^ 2 := h1
      _ ≤ 2 * (2 ^ d * ‖gramSchmidt ℝ b k‖ ^ 2) := by linarith
      _ = 2 ^ (d + 1) * ‖gramSchmidt ℝ b k‖ ^ 2 := by ring

/-- The geometric sum `Σ_{i ≤ k} 2^{k−i} = 2^{k+1} − 1`. -/
theorem sum_pow_two_sub (k : ℕ) : ∑ i : Fin (k + 1), (2 : ℝ) ^ (k - (i : ℕ)) = 2 ^ (k + 1) - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ (k - i)) (k + 1)]
  have h : ∀ i ∈ Finset.range (k + 1), (2 : ℝ) ^ (k - i) = (fun j => (2 : ℝ) ^ j) (k + 1 - 1 - i) :=
    fun i _ => by simp
  rw [Finset.sum_congr rfl h, Finset.sum_range_reflect (fun i => (2 : ℝ) ^ i) (k + 1)]
  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num

/-- **[MV13, Lemma 4.6]**, squared: if `‖b*ₚ‖² ≤ 2‖b*ₚ₊₁‖²` for all `p` (the LLL property MV13
uses), then for the prefix `Λ_k = L(b₀, …, b_{k-1})`, `1 ≤ k ≤ r`,
`4 μ(Λ_k)² ≤ (2ᵏ − 1) ‖b*_{k-1}‖² < 2ᵏ ‖b*_{k-1}‖²`. MV13's proof. -/
theorem lemma_4_6_sq {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b)
    (hlll : ∀ p k : Fin r, (p : ℕ) + 1 = k →
      ‖gramSchmidt ℝ b p‖ ^ 2 ≤ 2 * ‖gramSchmidt ℝ b k‖ ^ 2)
    (k : Fin r) :
    4 * coveringRadius (pref b (show (k : ℕ) + 1 ≤ r by omega)) ^ 2 <
      2 ^ ((k : ℕ) + 1) * ‖gramSchmidt ℝ b k‖ ^ 2 := by
  have hk : (k : ℕ) + 1 ≤ r := by omega
  have h1 := coveringRadius_sq_le (pref_linearIndependent hb hk)
  have hterm : ∀ i : Fin ((k : ℕ) + 1), ‖gramSchmidt ℝ (pref b hk) i‖ ^ 2 ≤
      2 ^ ((k : ℕ) - (i : ℕ)) * ‖gramSchmidt ℝ b k‖ ^ 2 := by
    intro i
    rw [pref, gramSchmidt_castLE hk b i]
    exact gs_sq_le_pow hlll _ _ _ (by simp; omega)
  have h2 : ∑ i, ‖gramSchmidt ℝ (pref b hk) i‖ ^ 2 ≤
      (2 ^ ((k : ℕ) + 1) - 1) * ‖gramSchmidt ℝ b k‖ ^ 2 := by
    calc ∑ i, ‖gramSchmidt ℝ (pref b hk) i‖ ^ 2
        ≤ ∑ i : Fin ((k : ℕ) + 1), 2 ^ ((k : ℕ) - (i : ℕ)) * ‖gramSchmidt ℝ b k‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (2 ^ ((k : ℕ) + 1) - 1) * ‖gramSchmidt ℝ b k‖ ^ 2 := by
          rw [← Finset.sum_mul, sum_pow_two_sub]
  have h3 := gs_normSq_pos hb k
  nlinarith

/-- **[MV13, Lemma 4.6]**: for a basis with `‖b*ₚ‖² ≤ 2‖b*ₚ₊₁‖²` (in particular an LLL-reduced
basis), `μ(Λ_k)/‖b*_k‖ < 2^{(k−2)/2}` for every `k ≤ r` (MV13's 1-based `k`; here `b*_k` is
`gramSchmidt ℝ b ⟨k − 1, _⟩`). -/
theorem lemma_4_6 {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b)
    (hlll : ∀ p k : Fin r, (p : ℕ) + 1 = k →
      ‖gramSchmidt ℝ b p‖ ^ 2 ≤ 2 * ‖gramSchmidt ℝ b k‖ ^ 2)
    (k : Fin r) :
    coveringRadius (pref b (show (k : ℕ) + 1 ≤ r by omega)) / ‖gramSchmidt ℝ b k‖ <
      (2 : ℝ) ^ ((((k : ℕ) + 1 : ℕ) - 2 : ℝ) / 2) := by
  have hk : (k : ℕ) + 1 ≤ r := by omega
  have h := lemma_4_6_sq hb hlll k
  have hg := norm_pos_iff.mpr (gs_ne_zero hb k)
  have hμ := coveringRadius_nonneg (pref_linearIndependent hb hk)
  -- `(2^{(k+1−2)/2})² = 2^{k+1}/4`
  have hpow : ((2 : ℝ) ^ ((((k : ℕ) + 1 : ℕ) - 2 : ℝ) / 2)) ^ 2 = 2 ^ ((k : ℕ) + 1) / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show ((((k : ℕ) + 1 : ℕ) - 2 : ℝ) / 2 * ((2 : ℕ) : ℝ)) = (((k : ℕ) + 1 : ℕ) : ℝ) - 2 by
      push_cast; ring]
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast]
    norm_num
  have hpos : 0 < (2 : ℝ) ^ ((((k : ℕ) + 1 : ℕ) - 2 : ℝ) / 2) := by positivity
  rw [div_lt_iff₀ hg]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, hpow]
  nlinarith

/-! ## Layers (MV13, proof of Lemma 4.7) -/

/-- `L(B) ⊆ span_ℝ(B)`. -/
theorem latOf_le_span (b : Fin r → Euclidean n) :
    latOf b ≤ (span ℝ (range b)).restrictScalars ℤ := by
  rw [Submodule.span_le]; exact fun _ h => subset_span h

/-- `L(B_{n−1}) ⊆ L(B_n)`. -/
theorem latOf_castSucc_le (b : Fin (r + 1) → Euclidean n) :
    latOf (b ∘ Fin.castSucc) ≤ latOf b :=
  Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Fin.castSucc i, rfl⟩)

/-- `L(B_n) = L(B_{n−1}) + ℤ bₙ`: every `w ∈ L(B_n)` lies in a layer `i bₙ + L(B_{n−1})`. -/
theorem exists_layer (b : Fin (r + 1) → Euclidean n) {w : Euclidean n} (hw : w ∈ latOf b) :
    ∃ i : ℤ, w - (i : ℝ) • b (Fin.last r) ∈ latOf (b ∘ Fin.castSucc) := by
  obtain ⟨c, rfl⟩ := (mem_latOf_iff b w).mp hw
  refine ⟨c (Fin.last r), ?_⟩
  rw [Fin.sum_univ_castSucc, add_sub_cancel_right]
  exact sum_mem_latOf (b ∘ Fin.castSucc) (c ∘ Fin.castSucc)

/-- The last Gram–Schmidt coordinate vanishes on `L(B_{n−1})`. -/
theorem gsc_last_of_mem {b : Fin (r + 1) → Euclidean n} {v : Euclidean n}
    (hv : v ∈ latOf (b ∘ Fin.castSucc)) : gsc b (Fin.last r) v = 0 := by
  obtain ⟨c, rfl⟩ := (mem_latOf_iff _ v).mp hv
  rw [gsc, sum_inner]
  refine (div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun j _ => ?_)))
  rw [real_inner_smul_left, Function.comp_apply, real_inner_comm,
    gramSchmidt_inv_triangular ℝ b (Fin.castSucc_lt_last j), mul_zero]

/-- **The layer bound** (MV13, proof of Lemma 4.7): every point of the layer
`(t + i bₙ) + L(B_{n−1})` has squared norm at least `ℓᵢ² = (i + α)²‖b*ₙ‖² + τ²`. -/
theorem layer_norm_sq_ge {b : Fin (r + 1) → Euclidean n} (hb : LinearIndependent ℝ b)
    {t p : Euclidean n} {i : ℤ}
    (hp : p - (t + (i : ℝ) • b (Fin.last r)) ∈ latOf (b ∘ Fin.castSucc)) :
    ((i : ℝ) + gsc b (Fin.last r) t) ^ 2 * ‖gramSchmidt ℝ b (Fin.last r)‖ ^ 2 +
      ‖perp b t‖ ^ 2 ≤ ‖p‖ ^ 2 := by
  have hc : gsc b (Fin.last r) p = (i : ℝ) + gsc b (Fin.last r) t := by
    have e : p = (p - (t + (i : ℝ) • b (Fin.last r))) + t + (i : ℝ) • b (Fin.last r) := by abel
    rw [e, gsc_add, gsc_add, gsc_last_of_mem hp, gsc_smul, gsc_self hb]; ring
  have hperp : perp b p = perp b t := by
    have hs : p - t ∈ span ℝ (range b) := by
      have e : p - t = (p - (t + (i : ℝ) • b (Fin.last r))) + (i : ℝ) • b (Fin.last r) := by
        abel
      rw [e]
      refine Submodule.add_mem _ (latOf_le_span b (latOf_castSucc_le b hp)) ?_
      exact Submodule.smul_mem _ _ (subset_span ⟨_, rfl⟩)
    have := perp_sub_of_mem hb p hs
    rw [sub_sub_cancel] at this
    exact this.symm
  rw [norm_sq_eq_gsc hb p, hperp, ← hc]
  have := Finset.single_le_sum (f := fun j => gsc b j p ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ (Fin.last r))
  linarith

/-- A shortest vector exists in every coset of a lattice. -/
theorem exists_shortest {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) (t : Euclidean n) :
    ∃ u, u - t ∈ latOf b ∧ ∀ w, w - t ∈ latOf b → ‖u‖ ≤ ‖w‖ := by
  have : DiscreteTopology (latOf b) := discreteTopology_span_int hb
  have hfin : {v | v ∈ latOf b ∧ ‖t - v‖ ≤ ‖t‖}.Finite :=
    (finite_ball (latOf b) (2 * ‖t‖)).subset fun v hv => ⟨hv.1, by
      have h1 := norm_sub_norm_le v t
      have h2 : ‖v - t‖ ≤ ‖t‖ := by rw [norm_sub_rev]; exact hv.2
      linarith⟩
  obtain ⟨v, hv, hmin⟩ := hfin.toFinset.exists_min_image (fun v => ‖t - v‖)
    ⟨0, hfin.mem_toFinset.mpr ⟨(latOf b).zero_mem, by simp⟩⟩
  have hv' := hfin.mem_toFinset.mp hv
  refine ⟨t - v, by rw [sub_sub_cancel_left]; exact (latOf b).neg_mem hv'.1, fun w hw => ?_⟩
  have hw' : t - w ∈ latOf b := by
    have := (latOf b).neg_mem hw; rwa [neg_sub] at this
  by_cases hle : ‖w‖ ≤ ‖t‖
  · have hmem : t - w ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hw', by rwa [sub_sub_cancel]⟩
    have := hmin (t - w) hmem
    simp only [sub_sub_cancel] at this
    exact this
  · push Not at hle
    linarith [hv'.2]

end ShortestVectorLIP.MV13

end
