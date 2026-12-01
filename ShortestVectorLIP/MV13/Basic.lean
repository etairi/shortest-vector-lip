import Mathlib

/-!
# MV13.Basic

Basic objects of [MV13] (D. Micciancio, P. Voulgaris, *A deterministic single exponential time
algorithm for most lattice problems based on Voronoi cell computations*, SIAM J. Comput. 42(3)
(2013) 1364–1391; full version ECCC TR10-014 rev. 1), §2–§3, for a lattice `L` of any rank inside
`Euclidean n = EuclideanSpace ℝ (Fin n)`.

This module is adapted from the superlattice-svp formalization (`ExactCVP/Basic.lean`, with the
Gram–Schmidt facts it uses from `LatticeReduction/GramSchmidt.lean`), with small API updates for
our Mathlib. The proofs are theirs.

* `cellS c L = {x : ∀ v ∈ L, ‖x‖ ≤ ‖x - c v‖}`: the closed Voronoi cell `V̄(cΛ) = c V̄(Λ)` of the
  scaled lattice; `cell L = V̄(Λ)` (§3). `openCell L = V(Λ)`, the open cell.
* `mem_cellS_iff`: `x ∈ V̄(cΛ) ↔ ∀ v ∈ Λ, 2⟨x, v⟩ ≤ c ‖v‖²` for `c > 0`; `convex_cellS`.
* `finite_ball`, `norm_induction`: a discrete lattice has finitely many points in every ball, so
  induction on the norm of lattice vectors is well founded.
* `latOf b`, `mem_latOf_iff`, `coeff`, `coeff_spec`: the lattice `L(B)` of a linearly independent
  family `b₀, …, b_{r-1}` (MV13 §2) and the integer coordinates of its points.
* `cls b k x`: the coordinates mod `k`, i.e. the coset of `x` modulo `kL(B)`; `cls_eq_iff`: two
  lattice points have the same class iff their difference lies in `kL(B)`. There are `kʳ` classes.
* Gram–Schmidt (Mathlib's `gramSchmidt`): `gramSchmidt_eq_of` (the projection characterization),
  `gramSchmidt_castLE` (prefixes), `exists_gs_norm_le` and `discreteTopology_span_int` (the integer
  span of a linearly independent family is discrete).

The vectors of a lattice of rank `r < n` and targets outside its span are allowed throughout (MV13,
Remark 4.5, and the sublattices `L(B_k)` of §4.3).
-/

noncomputable section

open Set Submodule InnerProductSpace

namespace ShortestVectorLIP.MV13

/-- The Euclidean space `ℝⁿ`. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-! ## Norms and inner products -/

/-- `‖x‖ ≤ ‖x - v‖ ↔ 2⟨x, v⟩ ≤ ‖v‖²`. -/
theorem norm_le_norm_sub_iff (x v : Euclidean n) :
    ‖x‖ ≤ ‖x - v‖ ↔ 2 * inner ℝ x v ≤ ‖v‖ ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

/-- `‖x‖ < ‖x - v‖ ↔ 2⟨x, v⟩ < ‖v‖²`. -/
theorem norm_lt_norm_sub_iff (x v : Euclidean n) :
    ‖x‖ < ‖x - v‖ ↔ 2 * inner ℝ x v < ‖v‖ ^ 2 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

/-- `‖x‖ = ‖x - v‖ ↔ 2⟨x, v⟩ = ‖v‖²`. -/
theorem norm_eq_norm_sub_iff (x v : Euclidean n) :
    ‖x‖ = ‖x - v‖ ↔ 2 * inner ℝ x v = ‖v‖ ^ 2 := by
  constructor
  · intro h
    have h2 : ‖x - v‖ ^ 2 = ‖x‖ ^ 2 := by rw [h]
    rw [norm_sub_sq_real] at h2
    linarith
  · intro h
    have h2 : ‖x - v‖ ^ 2 = ‖x‖ ^ 2 := by rw [norm_sub_sq_real]; linarith
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2).symm

/-- The parallelogram law in the form `‖y‖² + ‖w - y‖² = (‖w‖² + ‖w - 2y‖²)/2`. -/
theorem norm_sq_add_norm_sub_sq (w y : Euclidean n) :
    ‖y‖ ^ 2 + ‖w - y‖ ^ 2 = (‖w‖ ^ 2 + ‖w - (2 : ℝ) • y‖ ^ 2) / 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, inner_smul_right, mul_pow,
    Real.norm_two]
  ring

/-! ## Voronoi cells -/

/-- **The closed Voronoi cell of the scaled lattice** `V̄(cΛ) = c V̄(Λ)` (MV13 §3:
`V̄(Λ) = {x : ∀ v ∈ Λ. ‖x‖ ≤ ‖x − v‖}`, applied to `cΛ`). -/
def cellS (c : ℝ) (L : Submodule ℤ (Euclidean n)) : Set (Euclidean n) :=
  {x | ∀ v ∈ L, ‖x‖ ≤ ‖x - c • v‖}

/-- **The closed Voronoi cell** `V̄(Λ)` (MV13 §3). -/
def cell (L : Submodule ℤ (Euclidean n)) : Set (Euclidean n) := {x | ∀ v ∈ L, ‖x‖ ≤ ‖x - v‖}

/-- **The open Voronoi cell** `V(Λ) = {x : ∀ v ∈ Λ \ {0}. ‖x‖ < ‖x − v‖}` (MV13 §3). -/
def openCell (L : Submodule ℤ (Euclidean n)) : Set (Euclidean n) :=
  {x | ∀ v ∈ L, v ≠ 0 → ‖x‖ < ‖x - v‖}

theorem cellS_one (L : Submodule ℤ (Euclidean n)) : cellS 1 L = cell L := by
  ext x; simp [cellS, cell]

theorem mem_cell_iff (L : Submodule ℤ (Euclidean n)) (x : Euclidean n) :
    x ∈ cell L ↔ ∀ v ∈ L, 2 * inner ℝ x v ≤ ‖v‖ ^ 2 :=
  forall₂_congr fun v _ => norm_le_norm_sub_iff x v

/-- `x ∈ V̄(cΛ) ↔ ∀ v ∈ Λ, 2⟨x, v⟩ ≤ c ‖v‖²` (`c > 0`). -/
theorem mem_cellS_iff (L : Submodule ℤ (Euclidean n)) {c : ℝ} (hc : 0 < c) (x : Euclidean n) :
    x ∈ cellS c L ↔ ∀ v ∈ L, 2 * inner ℝ x v ≤ c * ‖v‖ ^ 2 := by
  refine forall₂_congr fun v _ => ?_
  rw [norm_le_norm_sub_iff, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- `x ∈ V̄(cΛ) ↔ c⁻¹ x ∈ V̄(Λ)` (`c > 0`): `V̄(cΛ) = c V̄(Λ)`. -/
theorem mem_cellS_iff_inv_smul (L : Submodule ℤ (Euclidean n)) {c : ℝ} (hc : 0 < c)
    (x : Euclidean n) : x ∈ cellS c L ↔ c⁻¹ • x ∈ cell L := by
  rw [mem_cellS_iff L hc, mem_cell_iff]
  refine forall₂_congr fun v _ => ?_
  rw [inner_smul_left]
  simp only [RCLike.conj_to_real]
  constructor
  · intro h
    have : 2 * (c⁻¹ * inner ℝ x v) = c⁻¹ * (2 * inner ℝ x v) := by ring
    rw [this]
    calc c⁻¹ * (2 * inner ℝ x v) ≤ c⁻¹ * (c * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)
      _ = ‖v‖ ^ 2 := by field_simp
  · intro h
    have h' : c * (2 * (c⁻¹ * inner ℝ x v)) ≤ c * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left h hc.le
    have : c * (2 * (c⁻¹ * inner ℝ x v)) = 2 * inner ℝ x v := by field_simp
    linarith

theorem convex_cellS (L : Submodule ℤ (Euclidean n)) {c : ℝ} (hc : 0 < c) :
    Convex ℝ (cellS c L) := by
  intro x hx y hy a b ha hb hab
  rw [mem_cellS_iff L hc] at hx hy ⊢
  intro v hv
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have h1 := mul_le_mul_of_nonneg_left (hx v hv) ha
  have h2 := mul_le_mul_of_nonneg_left (hy v hv) hb
  have h3 : (a + b) * (c * ‖v‖ ^ 2) = c * ‖v‖ ^ 2 := by rw [hab, one_mul]
  linarith

theorem zero_mem_cellS (L : Submodule ℤ (Euclidean n)) (c : ℝ) : (0 : Euclidean n) ∈ cellS c L :=
  fun v _ => by simp

/-! ## Discreteness -/

/-- A discrete lattice has finitely many points in every closed ball. -/
theorem finite_ball (L : Submodule ℤ (Euclidean n)) [DiscreteTopology L] (R : ℝ) :
    {v | v ∈ L ∧ ‖v‖ ≤ R}.Finite := by
  have hfin : (Metric.closedBall (0 : Euclidean n) R ∩ (L : Set (Euclidean n))).Finite := by
    change (Metric.closedBall (0 : Euclidean n) R ∩ L.toAddSubgroup).Finite
    have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  refine hfin.subset fun v (hv : v ∈ {v | v ∈ L ∧ ‖v‖ ≤ R}) => ⟨by simpa using hv.2, hv.1⟩

/-- The number of lattice points strictly shorter than `x`. -/
def below (L : Submodule ℤ (Euclidean n)) (x : Euclidean n) : ℕ :=
  {v | v ∈ L ∧ ‖v‖ < ‖x‖}.ncard

theorem below_lt (L : Submodule ℤ (Euclidean n)) [DiscreteTopology L] {x y : Euclidean n}
    (hy : y ∈ L) (hyx : ‖y‖ < ‖x‖) : below L y < below L x := by
  unfold below
  apply Set.ncard_lt_ncard _ ((finite_ball L ‖x‖).subset
    fun v (hv : v ∈ {v | v ∈ L ∧ ‖v‖ < ‖x‖}) => ⟨hv.1, hv.2.le⟩)
  refine ⟨fun v hv => ⟨hv.1, hv.2.trans hyx⟩, fun h => ?_⟩
  have := (h ⟨hy, hyx⟩).2
  exact lt_irrefl _ this

/-- **Induction on the norm** of the vectors of a discrete lattice. -/
theorem norm_induction (L : Submodule ℤ (Euclidean n)) [DiscreteTopology L]
    {P : Euclidean n → Prop} (h : ∀ x ∈ L, (∀ y ∈ L, ‖y‖ < ‖x‖ → P y) → P x) :
    ∀ x ∈ L, P x := by
  intro x hx
  induction hm : below L x using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    refine h x hx fun y hy hyx => ih (below L y) ?_ y hy rfl
    rw [← hm]; exact below_lt L hy hyx

/-! ## Gram–Schmidt (Mathlib's `gramSchmidt`) -/

section GramSchmidt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- Gram–Schmidt in real form: `bₐ = b*ₐ + ∑_{l < a} (⟨b*ₗ, bₐ⟩ / ‖b*ₗ‖²) b*ₗ`. -/
theorem gs_def_real (v : Fin m → E) (a : Fin m) :
    v a = gramSchmidt ℝ v a + ∑ l ∈ Finset.Iio a,
      (inner ℝ (gramSchmidt ℝ v l) (v a) / ‖gramSchmidt ℝ v l‖ ^ 2) • gramSchmidt ℝ v l := by
  have h := gramSchmidt_def'' ℝ v a
  simpa only [RCLike.ofReal_real_eq_id, id] using h

/-- `bᵢ ⊥ b*ⱼ` for `i < j`. -/
theorem inner_gs_of_lt (v : Fin m → E) {i j : Fin m} (h : i < j) :
    inner ℝ (v i) (gramSchmidt ℝ v j) = 0 := by
  rw [real_inner_comm]; exact gramSchmidt_inv_triangular ℝ v h

/-- `⟨bₐ, b*ₐ⟩ = ‖b*ₐ‖²`. -/
theorem inner_gs_self (v : Fin m → E) (a : Fin m) :
    inner ℝ (v a) (gramSchmidt ℝ v a) = ‖gramSchmidt ℝ v a‖ ^ 2 := by
  conv_lhs => rw [gs_def_real v a]
  rw [inner_add_left, sum_inner, real_inner_self_eq_norm_sq]
  have : ∑ l ∈ Finset.Iio a, inner ℝ ((inner ℝ (gramSchmidt ℝ v l) (v a) /
      ‖gramSchmidt ℝ v l‖ ^ 2) • gramSchmidt ℝ v l) (gramSchmidt ℝ v a) = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [real_inner_smul_left, gramSchmidt_orthogonal ℝ v (Finset.mem_Iio.mp hl).ne, mul_zero]
  rw [this, add_zero]

/-- `bₐ - b*ₐ` lies in `span(b₀, …, bₐ₋₁)`. -/
theorem sub_gs_mem_span (v : Fin m → E) (a : Fin m) :
    v a - gramSchmidt ℝ v a ∈ span ℝ (v '' Set.Iio a) := by
  rw [← span_gramSchmidt_Iio ℝ v a]
  have h : v a - gramSchmidt ℝ v a = ∑ l ∈ Finset.Iio a,
      (inner ℝ (gramSchmidt ℝ v l) (v a) / ‖gramSchmidt ℝ v l‖ ^ 2) • gramSchmidt ℝ v l := by
    rw [sub_eq_iff_eq_add']; exact gs_def_real v a
  rw [h]
  refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (subset_span ?_)
  exact ⟨l, Finset.mem_Iio.mp hl, rfl⟩

/-- A vector orthogonal to every element of `S` is orthogonal to `span S`. -/
theorem inner_eq_zero_of_mem_span {S : Set E} {y z : E} (hS : ∀ s ∈ S, inner ℝ s y = 0)
    (hz : z ∈ span ℝ S) : inner ℝ z y = 0 := by
  induction hz using Submodule.span_induction with
  | mem s hs => exact hS s hs
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]

/-- **Characterization of `b*ₐ`.** If `bₐ - x ∈ span(b₀, …, bₐ₋₁)` and `x ⊥ b₀, …, bₐ₋₁`, then
`x = b*ₐ`. -/
theorem gramSchmidt_eq_of {v : Fin m → E} {a : Fin m} {x : E}
    (h1 : v a - x ∈ span ℝ (v '' Set.Iio a)) (h2 : ∀ i < a, inner ℝ (v i) x = 0) :
    gramSchmidt ℝ v a = x := by
  set y := gramSchmidt ℝ v a - x with hy
  have hmem : y ∈ span ℝ (v '' Set.Iio a) := by
    have : y = (v a - x) - (v a - gramSchmidt ℝ v a) := by rw [hy]; abel
    rw [this]
    exact Submodule.sub_mem _ h1 (sub_gs_mem_span v a)
  have horth : ∀ s ∈ v '' Set.Iio a, inner ℝ s y = 0 := by
    rintro _ ⟨i, hi, rfl⟩
    rw [hy, inner_sub_right, inner_gs_of_lt v hi, h2 i hi, sub_zero]
  have h0 : inner ℝ y y = 0 := inner_eq_zero_of_mem_span horth hmem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- The Gram–Schmidt vectors of a prefix are those of the family. -/
theorem gramSchmidt_castLE {i : ℕ} (h : i ≤ m) (v : Fin m → E) (j : Fin i) :
    gramSchmidt ℝ (v ∘ Fin.castLE h) j = gramSchmidt ℝ v (Fin.castLE h j) := by
  refine gramSchmidt_eq_of ?_ fun l hl => ?_
  · refine span_mono ?_ (sub_gs_mem_span v (Fin.castLE h j))
    rintro _ ⟨l, hl, rfl⟩
    have hl' : (l : ℕ) < j := hl
    refine ⟨⟨l, by omega⟩, show ((⟨l, by omega⟩ : Fin i) : ℕ) < j from hl', ?_⟩
    simp only [Function.comp_apply]
    congr 1
  · exact inner_gs_of_lt v (show (Fin.castLE h l : ℕ) < Fin.castLE h j from hl)

/-- **The Gram–Schmidt lower bound.** A nonzero integer combination `x` of `b₀, …, b_{m-1}`
whose last nonzero coefficient has index `J` satisfies `‖b*_J‖ ≤ ‖x‖`. -/
theorem exists_gs_norm_le {v : Fin m → E} {x : E} (hx : x ∈ span ℤ (Set.range v))
    (hx0 : x ≠ 0) : ∃ J, ‖gramSchmidt ℝ v J‖ ≤ ‖x‖ ∧ x ∈ span ℝ (v '' Set.Iic J) := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  have hcR : x = ∑ i, (c i : ℝ) • v i := by
    rw [← hc]; exact Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℝ (c i) (v i)).symm
  set S := Finset.univ.filter fun i => c i ≠ 0
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply hx0
    rw [hcR]
    exact Finset.sum_eq_zero fun i _ => by rw [not_not.mp (h (Finset.mem_univ i)), Int.cast_zero,
      zero_smul]
  set J := S.max' hS
  have hJ : c J ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hzero : ∀ i, J < i → c i = 0 := by
    intro i hJi
    by_contra hne
    exact absurd (S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) (not_le.mpr hJi)
  have hsumJ : x = ∑ i ∈ Finset.Iic J, (c i : ℝ) • v i := by
    rw [hcR]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    rw [Finset.mem_Iic, not_le] at hi
    rw [hzero i hi, Int.cast_zero, zero_smul]
  refine ⟨J, ?_, ?_⟩
  · set G := gramSchmidt ℝ v J
    have hinner : inner ℝ x G = (c J : ℝ) * ‖G‖ ^ 2 := by
      rw [hsumJ, sum_inner, ← Finset.insert_Iio, Finset.sum_insert Finset.notMem_Iio_self,
        real_inner_smul_left, inner_gs_self]
      have : ∑ i ∈ Finset.Iio J, inner ℝ ((c i : ℝ) • v i) G = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [real_inner_smul_left, inner_gs_of_lt v (Finset.mem_Iio.mp hi), mul_zero]
      rw [this, add_zero]
    have hk1 : (1 : ℝ) ≤ |(c J : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hJ
    have hcs := abs_real_inner_le_norm x G
    rw [hinner, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg G) 2)] at hcs
    rcases (norm_nonneg G).eq_or_lt with h0 | hpos
    · rw [← h0]; exact norm_nonneg x
    · have : ‖G‖ * ‖G‖ ≤ ‖x‖ * ‖G‖ := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  · rw [hsumJ]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (subset_span ⟨i, Finset.mem_Iic.mp hi, rfl⟩)

/-- Some positive number bounds every `‖b*ⱼ‖` of a linearly independent family from below. -/
theorem exists_pos_le_norm_gs {v : Fin m → E} (hv : LinearIndependent ℝ v) :
    ∃ r > 0, ∀ j, r ≤ ‖gramSchmidt ℝ v j‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, one_pos, fun j => j.elim0⟩
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j => ‖gramSchmidt ℝ v j‖
    exact ⟨_, norm_pos_iff.mpr (gramSchmidt_ne_zero j₀ hv), hj₀⟩

/-- The integer span of a linearly independent family is discrete. -/
theorem discreteTopology_span_int {v : Fin m → E} (hv : LinearIndependent ℝ v) :
    DiscreteTopology (span ℤ (Set.range v)) := by
  obtain ⟨r, hr0, hr⟩ := exists_pos_le_norm_gs hv
  refine DiscreteTopology.of_forall_le_norm hr0 fun x hx0 => ?_
  have hx0' : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
  obtain ⟨J, hJ, -⟩ := exists_gs_norm_le x.2 hx0'
  exact (hr J).trans hJ

end GramSchmidt

/-! ## The lattice of a basis -/

variable {r : ℕ}

/-- The lattice `L(B) = {Σ xᵢ bᵢ : xᵢ ∈ ℤ}` of a family `b₀, …, b_{r-1}` (MV13 §2). -/
abbrev latOf (b : Fin r → Euclidean n) : Submodule ℤ (Euclidean n) := span ℤ (range b)

theorem mem_latOf_iff (b : Fin r → Euclidean n) (x : Euclidean n) :
    x ∈ latOf b ↔ ∃ c : Fin r → ℤ, x = ∑ i, (c i : ℝ) • b i := by
  rw [mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← hc]; simp [Int.cast_smul_eq_zsmul]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc]; simp [Int.cast_smul_eq_zsmul]⟩

theorem sum_mem_latOf (b : Fin r → Euclidean n) (c : Fin r → ℤ) :
    ∑ i, (c i : ℝ) • b i ∈ latOf b := (mem_latOf_iff b _).mpr ⟨c, rfl⟩

instance (b : Fin r → Euclidean n) [Fact (LinearIndependent ℝ b)] : DiscreteTopology (latOf b) :=
  discreteTopology_span_int (Fact.out)

/-- Integer coordinates are unique for a linearly independent family. -/
theorem coords_unique {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) {c d : Fin r → ℤ}
    (h : ∑ i, (c i : ℝ) • b i = ∑ i, (d i : ℝ) • b i) : c = d := by
  have h0 : ∑ i, ((c i : ℝ) - d i) • b i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  funext i
  have := Fintype.linearIndependent_iff.mp hb (fun i => (c i : ℝ) - d i) h0 i
  exact_mod_cast sub_eq_zero.mp this

open Classical in
/-- The integer coordinates of `x ∈ L(B)` (`0` outside `L(B)`). -/
def coeff (b : Fin r → Euclidean n) (x : Euclidean n) : Fin r → ℤ :=
  if h : x ∈ latOf b then Classical.choose ((mem_latOf_iff b x).mp h) else 0

theorem coeff_spec (b : Fin r → Euclidean n) {x : Euclidean n} (hx : x ∈ latOf b) :
    x = ∑ i, (coeff b x i : ℝ) • b i := by
  simp only [coeff, hx, ↓reduceDIte]
  exact Classical.choose_spec ((mem_latOf_iff b x).mp hx)

theorem coeff_eq {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) {x : Euclidean n}
    {c : Fin r → ℤ} (h : x = ∑ i, (c i : ℝ) • b i) : coeff b x = c :=
  coords_unique hb ((coeff_spec b ((mem_latOf_iff b x).mpr ⟨c, h⟩)).symm.trans h)

/-- The class of `x ∈ L(B)` modulo `kL(B)`: its coordinates mod `k`. -/
def cls (b : Fin r → Euclidean n) (k : ℕ) (x : Euclidean n) : Fin r → ZMod k :=
  fun i => (coeff b x i : ZMod k)

/-- **Cosets of `kL(B)`**: two points of `L(B)` have the same class iff their difference lies in
`kL(B)`. -/
theorem cls_eq_iff {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) (k : ℕ)
    {x y : Euclidean n} (hx : x ∈ latOf b) (hy : y ∈ latOf b) :
    cls b k x = cls b k y ↔ ∃ w ∈ latOf b, x - y = (k : ℝ) • w := by
  constructor
  · intro h
    have hd : ∀ i, (k : ℤ) ∣ coeff b x i - coeff b y i := fun i => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr (congrFun h i)
    choose d hd using hd
    refine ⟨∑ i, (d i : ℝ) • b i, sum_mem_latOf b d, ?_⟩
    conv_lhs => rw [coeff_spec b hx, coeff_spec b hy]
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, smul_smul]
    congr 1
    have := congrArg (fun z : ℤ => (z : ℝ)) (hd i)
    push_cast at this
    linarith
  · rintro ⟨w, hw, hxy⟩
    have hxe : x = ∑ i, ((coeff b y i + k * coeff b w i : ℤ) : ℝ) • b i := by
      rw [show x = y + (k : ℝ) • w by rw [← hxy]; abel]
      conv_lhs => rw [coeff_spec b hy, coeff_spec b hw]
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← add_smul]
      push_cast; ring_nf
    have := coeff_eq hb hxe
    funext i
    simp only [cls, this]
    push_cast
    simp

theorem card_cls (r k : ℕ) [NeZero k] : Fintype.card (Fin r → ZMod k) = k ^ r := by
  simp [ZMod.card]

end ShortestVectorLIP.MV13

end
