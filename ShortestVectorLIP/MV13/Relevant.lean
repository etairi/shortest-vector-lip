import ShortestVectorLIP.MV13.Basic

/-!
# MV13.Relevant

Voronoi-relevant vectors of [MV13] (D. Micciancio, P. Voulgaris, *A deterministic single exponential
time algorithm for most lattice problems based on Voronoi cell computations*, SIAM J. Comput. 42(3)
(2013) 1364–1391), §1 and §3: Observation 3.1 and Theorem 3.2, for a lattice `L` of any rank inside
`Euclidean n`.

This module is adapted from the superlattice-svp formalization (`ExactCVP/Relevant.lean`); the
proofs are theirs unless marked as new.

**Design change.** superlattice-svp defines the relevant vectors by Conway–Sloane's facet criterion
([CS98, Ch. 2, §1.2]: the hyperplane `H°_v = {x : ‖x‖ = ‖x − v‖}` contains a face of `V̄(Λ)` of
positive `(n − 1)`-dimensional Hausdorff measure), and proves Voronoi's characterization from it
(their `theorem_3_2`, through faces and Hausdorff measures). We do not port that. Here the relevant
vectors are *defined* by Voronoi's criterion: `OnlyShortestPair L v` (`±v` are the only shortest
vectors of the coset `2Λ + v`; their definition, verbatim) and
`relevantSet L = {v | OnlyShortestPair L v}`. Every theorem of theirs stated with
`IsRelevant`/`relevantSet` is restated with this `relevantSet`; where their proof obtained
`OnlyShortestPair` from their `theorem_3_2`, we use the hypothesis directly, and instance arguments
`[DiscreteTopology L]` that were only needed for that step are dropped. MV13 itself (§3) defines the
relevant vectors as "the minimal set of lattice vectors `V` such that `V = ⋂_{v∈V} H_v`" (`V` the
open cell); our `theorem_3_2` is MV13's Theorem 3.2 in these terms: the minimal set exists and its
elements are exactly the `v` with `OnlyShortestPair L v`.

* `OnlyShortestPair`, `relevantSet`; `OnlyShortestPair.inner_lt` (`⟨v, w⟩ < ‖w‖²` for
  `w ∈ Λ \ {0, v}`) and `OnlyShortestPair.le` (`v` is shortest in `v + 2Λ`).
* `exists_split_of_not_relevant`, `cell_iff_relevant`, `openCell_iff_relevant`:
  `V̄(Λ) = ⋂_{v ∈ V(Λ)} H̄_v` and `V(Λ) = ⋂_{v ∈ V(Λ)} H_v` (strong induction on the norm).
* `relevantSet_subset`: every `V' ⊆ Λ` with `V(Λ) = ⋂_{v ∈ V'} H_v` contains `relevantSet L`.
* `IsDefiningSet L V'` (`V' ⊆ Λ` and `V(Λ) = ⋂_{v ∈ V'} H_v`), `relevantSet_isDefiningSet`, and
  `theorem_3_2`: **[MV13, Theorem 3.2]** (Voronoi; [CS98, Ch. 21, Thm. 10]) in MV13's terms: `v`
  lies in every defining set iff `±v` are the only shortest vectors of `2Λ + v`.
  `minimal_isDefiningSet_iff`: the minimal defining set (MV13's `V(Λ)`) exists, is unique, and is
  `relevantSet L`.
* `observation_3_1`: **[MV13, Observation 3.1]**.
* `OnlyShortestPair.cls_eq`, `OnlyShortestPair.cls_ne_zero`, `ncard_relevantSet_le`: `V(Λ)` is
  finite with `|V(Λ)| ≤ 2(2ʳ − 1)` for a lattice of rank `r` (MV13 §1: the Voronoi cell has "at most
  `2(2ⁿ − 1)` facets").
* New (not in superlattice-svp): `relevantSet_rank_one` (`V(ℤb₀) = {b₀, −b₀}`; MV13, Algorithm 3
  and the proof of Theorem 4.10: "Computing `V₁ = V(L(B₁)) = {b₁, −b₁}` is straightforward"), with
  `mem_latOf_fin_one_iff` and `onlyShortestPair_rank_one_iff`; `mem_latOf_smul_iff` and
  `mem_relevantSet_smul_iff` (`L(cB) = cL(B)` and `V(cΛ) = cV(Λ)`, used for `2Λ`); and
  `OnlyShortestPair.half_mem_cell` (`v/2 ∈ V̄(Λ)` for a relevant `v`).

[CS98]: J. H. Conway, N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer
1998 (Ch. 21, Theorem 10, p. 477; MV13 cites it without a theorem number).
-/

noncomputable section

open Set Submodule

namespace ShortestVectorLIP.MV13

variable {n : ℕ}

/-! ## Relevant vectors -/

/-- `±v` are the only shortest vectors of the coset `v + 2Λ` (written `v - 2w`, `w ∈ Λ`): every
`v - 2w` of norm at most `‖v‖` is `v` (`w = 0`) or `-v` (`w = v`). This is Voronoi's criterion
([MV13, Theorem 3.2]); here it defines the relevant vectors. -/
def OnlyShortestPair (L : Submodule ℤ (Euclidean n)) (v : Euclidean n) : Prop :=
  v ∈ L ∧ v ≠ 0 ∧ ∀ w ∈ L, ‖v - (2 : ℝ) • w‖ ≤ ‖v‖ → w = 0 ∨ w = v

/-- The set `V(Λ)` of (Voronoi-)relevant vectors, defined by Voronoi's criterion
`OnlyShortestPair`. By `theorem_3_2` it is MV13's `V(Λ)`: the minimal set of lattice vectors `V`
with `V(Λ) = ⋂_{v∈V} H_v`. -/
def relevantSet (L : Submodule ℤ (Euclidean n)) : Set (Euclidean n) := {v | OnlyShortestPair L v}

/-- A relevant vector is shorter than every other vector of its coset modulo `2Λ`
(`2⟨v, w⟩ < 2‖w‖²` for `w ∈ Λ \ {0, v}`), the form used below. -/
theorem OnlyShortestPair.inner_lt (L : Submodule ℤ (Euclidean n)) {v : Euclidean n}
    (hv : OnlyShortestPair L v) {w : Euclidean n} (hw : w ∈ L) (hw0 : w ≠ 0) (hwv : w ≠ v) :
    inner ℝ v w < ‖w‖ ^ 2 := by
  obtain ⟨-, -, honly⟩ := hv
  by_contra! h
  have : ‖v - (2 : ℝ) • w‖ ≤ ‖v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul,
      inner_smul_right, mul_pow, Real.norm_two]
    nlinarith
  rcases honly w hw this with h' | h'
  · exact hw0 h'
  · exact hwv h'

/-- Under `OnlyShortestPair`, `v` is a shortest vector of its coset modulo `2Λ`. -/
theorem OnlyShortestPair.le {L : Submodule ℤ (Euclidean n)} {v : Euclidean n}
    (h : OnlyShortestPair L v) {u : Euclidean n} (hu : u ∈ L) : ‖v‖ ≤ ‖v - (2 : ℝ) • u‖ := by
  by_contra! hlt
  rcases h.2.2 u hu hlt.le with h1 | h1
  · rw [h1, smul_zero, sub_zero] at hlt; exact lt_irrefl _ hlt
  · rw [h1, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt

/-! ## The relevant vectors define the cell -/

/-- A nonrelevant `w ∈ Λ \ {0}` splits as `y + (w - y)` with both parts nonzero, shorter than `w`,
and `‖y‖² + ‖w - y‖² ≤ ‖w‖²`. -/
theorem exists_split_of_not_relevant (L : Submodule ℤ (Euclidean n)) {w : Euclidean n}
    (hw : w ∈ L) (hw0 : w ≠ 0) (hnr : ¬ OnlyShortestPair L w) :
    ∃ y ∈ L, ‖y‖ < ‖w‖ ∧ ‖w - y‖ < ‖w‖ ∧ ‖y‖ ^ 2 + ‖w - y‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  simp only [OnlyShortestPair, not_and, not_forall] at hnr
  obtain ⟨y, hy, hle, hne⟩ := hnr hw hw0
  push Not at hne
  obtain ⟨hy0, hyw⟩ := hne
  have hpar := norm_sq_add_norm_sub_sq w y
  have hle2 : ‖w - (2 : ℝ) • y‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsum : ‖y‖ ^ 2 + ‖w - y‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith
  have hy0' : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hwy0 : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyw))
  refine ⟨y, hy, ?_, ?_, hsum⟩
  · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]; nlinarith
  · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]; nlinarith

/-- **`V̄(Λ) = ⋂_{v ∈ V(Λ)} H̄_v`** (asserted by CS98 and presupposed by MV13; proved in
superlattice-svp by strong induction on the norm). -/
theorem cell_iff_relevant (L : Submodule ℤ (Euclidean n)) [DiscreteTopology L] (x : Euclidean n) :
    x ∈ cell L ↔ ∀ v ∈ relevantSet L, ‖x‖ ≤ ‖x - v‖ := by
  refine ⟨fun hx v hv => hx v hv.1, fun h => ?_⟩
  refine norm_induction L fun w hw ih => ?_
  by_cases hw0 : w = 0
  · simp [hw0]
  by_cases hr : OnlyShortestPair L w
  · exact h w hr
  obtain ⟨y, hy, hyw, hwy, hsum⟩ := exists_split_of_not_relevant L hw hw0 hr
  have h1 := (norm_le_norm_sub_iff x y).mp (ih y hy hyw)
  have h2 := (norm_le_norm_sub_iff x (w - y)).mp (ih (w - y) (L.sub_mem hw hy) hwy)
  rw [norm_le_norm_sub_iff]
  rw [inner_sub_right] at h2
  linarith

/-- **`V(Λ) = ⋂_{v ∈ V(Λ)} H_v`** (superlattice-svp's proof). -/
theorem openCell_iff_relevant (L : Submodule ℤ (Euclidean n)) [DiscreteTopology L]
    (x : Euclidean n) : x ∈ openCell L ↔ ∀ v ∈ relevantSet L, ‖x‖ < ‖x - v‖ := by
  refine ⟨fun hx v hv => hx v hv.1 hv.2.1, fun h => ?_⟩
  have key : ∀ w ∈ L, w ≠ 0 → ‖x‖ < ‖x - w‖ := by
    refine norm_induction L fun w hw ih hw0 => ?_
    by_cases hr : OnlyShortestPair L w
    · exact h w hr
    obtain ⟨y, hy, hyw, hwy, hsum⟩ := exists_split_of_not_relevant L hw hw0 hr
    have hy0 : y ≠ 0 := by
      rintro rfl; simp at hwy
    have hwy0 : w - y ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hsum
      have : ‖y‖ = ‖w‖ := by
        have := sub_eq_zero.mp h0; rw [this]
      exact absurd this (ne_of_lt hyw)
    have h1 := (norm_lt_norm_sub_iff x y).mp (ih y hy hyw hy0)
    have h2 := (norm_lt_norm_sub_iff x (w - y)).mp (ih (w - y) (L.sub_mem hw hy) hwy hwy0)
    rw [norm_lt_norm_sub_iff]
    rw [inner_sub_right] at h2
    linarith
  exact key

/-- **MV13's definition of `V(Λ)` is well posed**: every `V' ⊆ Λ` with `V(Λ) = ⋂_{v ∈ V'} H_v`
contains all relevant vectors; by `openCell_iff_relevant` the relevant vectors form such a set, so
they are the minimal one. superlattice-svp's proof: for a relevant `v ∉ V'` and a small `ε > 0`, the
point `(1/2 + ε) v` lies in every `H_w`, `w ∈ V'`, but not in `H_v`. -/
theorem relevantSet_subset (L : Submodule ℤ (Euclidean n)) [DiscreteTopology L]
    (V' : Set (Euclidean n)) (hV' : V' ⊆ L)
    (h : ∀ x, x ∈ openCell L ↔ ∀ v ∈ V', ‖x‖ < ‖x - v‖) : relevantSet L ⊆ V' := by
  intro v hv
  by_contra hvV
  have hvL := hv.1
  have hv0 := hv.2.1
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  -- `x = (1/2 + ε) v` lies in every `H_w` with `w ≠ 0, v`, but not in `H_v`
  set F : Set (Euclidean n) := {w | w ∈ L ∧ ‖w‖ ≤ 2 * ‖v‖ ∧ w ≠ 0 ∧ w ≠ v ∧ 0 < inner ℝ v w}
  have hFfin : F.Finite := (finite_ball L (2 * ‖v‖)).subset fun w hw => ⟨hw.1, hw.2.1⟩
  obtain ⟨δ, hδ, hδF⟩ : ∃ δ > 0, ∀ w ∈ F, δ ≤ ‖w‖ ^ 2 - inner ℝ v w := by
    rcases hFfin.toFinset.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun w hw => ?_⟩
      have : w ∈ hFfin.toFinset := hFfin.mem_toFinset.mpr hw
      simp [he] at this
    · obtain ⟨w₀, hw₀, hmin⟩ :=
        hFfin.toFinset.exists_min_image (fun w => ‖w‖ ^ 2 - inner ℝ v w) hne
      have hw₀' := hFfin.mem_toFinset.mp hw₀
      refine ⟨‖w₀‖ ^ 2 - inner ℝ v w₀,
        by linarith [hv.inner_lt L hw₀'.1 hw₀'.2.2.1 hw₀'.2.2.2.1], fun w hw => ?_⟩
      exact hmin w (hFfin.mem_toFinset.mpr hw)
  set ε : ℝ := min (1 / 4) (δ / (8 * ‖v‖ ^ 2)) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε2 : ε * (8 * ‖v‖ ^ 2) ≤ δ := by
    have := min_le_right (1 / 4 : ℝ) (δ / (8 * ‖v‖ ^ 2))
    rw [← hε] at this
    calc ε * (8 * ‖v‖ ^ 2) ≤ δ / (8 * ‖v‖ ^ 2) * (8 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = δ := by field_simp
  have hxV' : ∀ w ∈ V', ‖(1 / 2 + ε) • v‖ < ‖(1 / 2 + ε) • v - w‖ := by
    intro w hw
    have hwL := hV' hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      have := (h 0).mp (fun u _ hu0 => by simpa using norm_pos_iff.mpr hu0) 0 hw
      simp at this
    have hwv : w ≠ v := fun h' => hvV (h' ▸ hw)
    rw [norm_lt_norm_sub_iff, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have hlt := hv.inner_lt L hwL hw0 hwv
    by_cases hvw : inner ℝ v w ≤ 0
    · nlinarith [norm_pos_iff.mpr hw0]
    push Not at hvw
    have hcs : inner ℝ v w ≤ ‖v‖ * ‖w‖ := real_inner_le_norm v w
    by_cases hwb : ‖w‖ ≤ 2 * ‖v‖
    · have h1 := hδF w ⟨hwL, hwb, hw0, hwv, hvw⟩
      have h2 : inner ℝ v w ≤ 2 * ‖v‖ ^ 2 := by nlinarith [norm_nonneg w]
      nlinarith
    · push Not at hwb
      nlinarith [norm_nonneg w]
  have hx := ((h _).mpr hxV') v hvL hv0
  rw [norm_lt_norm_sub_iff, inner_smul_left] at hx
  simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hx
  nlinarith

/-! ## MV13's definition and Theorem 3.2 -/

/-- **Defining sets** (our name for the sets in MV13's definition of `V(Λ)`, §3): a set `V'` of
lattice vectors with `V(Λ) = ⋂_{v ∈ V'} H_v`, where `V(Λ)` is the open Voronoi cell and
`H_v = {x : ‖x‖ < ‖x − v‖}`. MV13 calls the minimal such set the set of (Voronoi) relevant vectors.
-/
def IsDefiningSet (L : Submodule ℤ (Euclidean n)) (V' : Set (Euclidean n)) : Prop :=
  V' ⊆ L ∧ ∀ x, x ∈ openCell L ↔ ∀ v ∈ V', ‖x‖ < ‖x - v‖

/-- The relevant vectors form a defining set (`openCell_iff_relevant`). -/
theorem relevantSet_isDefiningSet (L : Submodule ℤ (Euclidean n)) [DiscreteTopology L] :
    IsDefiningSet L (relevantSet L) :=
  ⟨fun _ hv => hv.1, openCell_iff_relevant L⟩

/-- **[MV13, Theorem 3.2]** (Voronoi; [CS98, Ch. 21, Thm. 10]), in MV13's own terms: a lattice
vector `v` is relevant iff `±v` are the only two shortest vectors of the coset `2Λ + v`.

MV13 (§3) defines the relevant vectors `V(Λ)` as the minimal set of lattice vectors `V` with
`V(Λ) = ⋂_{v∈V} H_v`, i.e. the minimal defining set (`IsDefiningSet`). This minimal set exists: the
set `relevantSet L` of the `v` with `OnlyShortestPair L v` is defining (`relevantSet_isDefiningSet`)
and is contained in every defining set (`relevantSet_subset`), so it is the least defining set, the
intersection of all of them. Hence `v` belongs to MV13's `V(Λ)` (lies in every defining set) iff
`±v` are the only shortest vectors of `2Λ + v` (`OnlyShortestPair L v`). -/
theorem theorem_3_2 (L : Submodule ℤ (Euclidean n)) [DiscreteTopology L] (v : Euclidean n) :
    (∀ V', IsDefiningSet L V' → v ∈ V') ↔ OnlyShortestPair L v :=
  ⟨fun h => h _ (relevantSet_isDefiningSet L),
    fun hv _ hV' => relevantSet_subset L _ hV'.1 hV'.2 hv⟩

/-- **MV13's `V(Λ)` is well defined** (§3: "the minimal set of lattice vectors `V` such that
`V = ⋂_{v∈V} H_v`"): a set of vectors is a minimal defining set (Mathlib's `Minimal`: a defining set
with no smaller defining subset) iff it is `relevantSet L`. So the minimal defining set exists, is
unique, and is the set of `v` with `OnlyShortestPair L v`. -/
theorem minimal_isDefiningSet_iff (L : Submodule ℤ (Euclidean n)) [DiscreteTopology L]
    (V' : Set (Euclidean n)) : Minimal (IsDefiningSet L) V' ↔ V' = relevantSet L := by
  constructor
  · rintro ⟨hV', hmin⟩
    have hsub : relevantSet L ⊆ V' := relevantSet_subset L V' hV'.1 hV'.2
    exact (hmin (relevantSet_isDefiningSet L) hsub).antisymm hsub
  · rintro rfl
    exact ⟨relevantSet_isDefiningSet L, fun V'' hV'' _ => relevantSet_subset L V'' hV''.1 hV''.2⟩

/-! ## Observation 3.1 -/

/-- **[MV13, Observation 3.1]** For a lattice `Λ` and vectors `t, t'` the following are equivalent:
(1) `t'` is a shortest vector in the coset `Λ + t`; (2) `t' ∈ (Λ + t) ∩ V̄`; (3) `v = t − t' ∈ Λ`
is a lattice vector closest to `t`. -/
theorem observation_3_1 (L : Submodule ℤ (Euclidean n)) (t t' : Euclidean n) :
    ((t' - t ∈ L ∧ ∀ u, u - t ∈ L → ‖t'‖ ≤ ‖u‖) ↔ (t' - t ∈ L ∧ t' ∈ cell L)) ∧
    ((t' - t ∈ L ∧ t' ∈ cell L) ↔ (t - t' ∈ L ∧ ∀ w ∈ L, ‖t - (t - t')‖ ≤ ‖t - w‖)) := by
  constructor
  · -- 1 → 2: `t' - w ∈ Λ + t`; 2 → 1: `u = t' - (t' - u)`
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun w hw => h2 _ ?_⟩
      have : t' - w - t = (t' - t) - w := by abel
      rw [this]; exact L.sub_mem h1 hw
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun u hu => ?_⟩
      have hw : t' - u ∈ L := by
        have : t' - u = (t' - t) - (u - t) := by abel
        rw [this]; exact L.sub_mem h1 hu
      have := h2 _ hw
      rwa [sub_sub_cancel] at this
  · constructor
    · rintro ⟨h1, h2⟩
      have h1' : t - t' ∈ L := by
        have := L.neg_mem h1; rwa [neg_sub] at this
      refine ⟨h1', fun w hw => ?_⟩
      rw [sub_sub_cancel]
      have hw' : t' - (t - w) ∈ L := by
        have : t' - (t - w) = (t' - t) + w := by abel
        rw [this]; exact L.add_mem h1 hw
      have := h2 _ hw'
      rwa [sub_sub_cancel] at this
    · rintro ⟨h1, h2⟩
      rw [sub_sub_cancel] at h2
      have h1' : t' - t ∈ L := by
        have := L.neg_mem h1; rwa [neg_sub] at this
      refine ⟨h1', fun w hw => ?_⟩
      have := h2 (t - t' + w) (L.add_mem h1 hw)
      have e : t - (t - t' + w) = t' - w := by abel
      rwa [e] at this

/-! ## The number of relevant vectors -/

variable {r : ℕ}

/-- Two relevant vectors of `L(B)` with the same class modulo `2L(B)` are equal up to sign. -/
theorem OnlyShortestPair.cls_eq {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b)
    {v v' : Euclidean n} (hs : OnlyShortestPair (latOf b) v) (hs' : OnlyShortestPair (latOf b) v')
    (h : cls b 2 v = cls b 2 v') : v' = v ∨ v' = -v := by
  obtain ⟨w, hw, hvw⟩ := (cls_eq_iff hb 2 hs.1 hs'.1).mp h
  have hv'e : v' = v - (2 : ℝ) • w := by
    have e : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [e] at hvw; rw [← hvw]; abel
  have hle : ‖v - (2 : ℝ) • w‖ ≤ ‖v‖ := by
    have := hs'.le ((latOf b).neg_mem hw)
    have e2 : v' - (2 : ℝ) • (-w) = v := by rw [hv'e, smul_neg, sub_neg_eq_add, sub_add_cancel]
    rw [e2, hv'e] at this
    exact this
  rcases hs.2.2 w hw hle with h1 | h1
  · left; rw [hv'e, h1, smul_zero, sub_zero]
  · right; rw [hv'e, h1, two_smul]; abel

/-- A relevant vector of `L(B)` is not in `2L(B)`: its class modulo `2L(B)` is nonzero. -/
theorem OnlyShortestPair.cls_ne_zero {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b)
    {v : Euclidean n} (hs : OnlyShortestPair (latOf b) v) : cls b 2 v ≠ 0 := by
  intro h
  have h0 : cls b 2 v = cls b 2 0 := by
    rw [h]; funext i
    have : coeff b 0 = 0 := coeff_eq hb (by simp)
    simp [cls, this]
  obtain ⟨w, hw, hvw⟩ := (cls_eq_iff hb 2 hs.1 (latOf b).zero_mem).mp h0
  obtain ⟨-, hv0, honly⟩ := hs
  have hvw' : v = (2 : ℝ) • w := by
    have : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [this, sub_zero] at hvw; exact hvw
  rcases honly w hw (by rw [hvw', sub_self, norm_zero]; exact norm_nonneg _) with h1 | h1
  · exact hv0 (by rw [hvw', h1, smul_zero])
  · rw [h1] at hvw'
    have : v = 0 := by
      have e : v - (2 : ℝ) • v = -v := by rw [two_smul]; abel
      have := congrArg (fun z => v - z) hvw'
      simp only [sub_self, e] at this
      exact neg_eq_zero.mp this.symm
    exact hv0 this

/-- **`|V(Λ)| ≤ 2(2ʳ − 1)`** for a lattice of rank `r` (superlattice-svp's proof; MV13 §1: the
Voronoi cell has "at most `2(2ⁿ − 1)` facets", used in Lemma 4.1): each nonzero class modulo `2Λ`
contains at most the pair `±v` of relevant vectors. -/
theorem ncard_relevantSet_le {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) :
    (relevantSet (latOf b)).Finite ∧ (relevantSet (latOf b)).ncard ≤ 2 * (2 ^ r - 1) := by
  classical
  -- a representative relevant vector of each class (if any)
  let ρ : (Fin r → ZMod 2) → Euclidean n := fun c =>
    if h : ∃ v ∈ relevantSet (latOf b), cls b 2 v = c then Classical.choose h else 0
  have hρ : ∀ v ∈ relevantSet (latOf b), ρ (cls b 2 v) = v ∨ ρ (cls b 2 v) = -v := by
    intro v hv
    have h : ∃ u ∈ relevantSet (latOf b), cls b 2 u = cls b 2 v := ⟨v, hv, rfl⟩
    have hs := Classical.choose_spec h
    simp only [ρ, h, ↓reduceDIte]
    exact OnlyShortestPair.cls_eq hb hv hs.1 hs.2.symm
  let f : Euclidean n → (Fin r → ZMod 2) × Bool := fun v => (cls b 2 v, decide (ρ (cls b 2 v) = v))
  let T : Set ((Fin r → ZMod 2) × Bool) := {p | p.1 ≠ 0}
  have hinj : InjOn f (relevantSet (latOf b)) := by
    intro v hv v' hv' hf
    simp only [f, Prod.mk.injEq] at hf
    obtain ⟨hc, hd⟩ := hf
    have e1 := hρ v hv
    have e2 := hρ v' hv'
    rw [← hc] at e2 hd
    rw [decide_eq_decide] at hd
    by_cases hp : ρ (cls b 2 v) = v
    · exact hp.symm.trans (hd.mp hp)
    · have h1 : ρ (cls b 2 v) = -v := e1.resolve_left hp
      have h2 : ρ (cls b 2 v) = -v' := e2.resolve_left (fun h => hp (hd.mpr h))
      exact neg_inj.mp (h1.symm.trans h2)
  have hmaps : MapsTo f (relevantSet (latOf b)) T := fun v hv => hv.cls_ne_zero hb
  have hT : T.Finite := Set.toFinite T
  have hfin : (relevantSet (latOf b)).Finite := Set.Finite.of_finite_image
    (hT.subset (by rintro _ ⟨v, hv, rfl⟩; exact hmaps hv)) hinj
  refine ⟨hfin, (Set.ncard_le_ncard_of_injOn f hmaps hinj hT).trans ?_⟩
  -- `|T| = 2 (2ʳ - 1)`
  have : T = ({c : Fin r → ZMod 2 | c ≠ 0} ×ˢ Set.univ) := by
    ext p; simp [T]
  rw [this, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hc : ({c : Fin r → ZMod 2 | c ≠ 0}).ncard = 2 ^ r - 1 := by
    rw [show {c : Fin r → ZMod 2 | c ≠ 0} = (({0} : Set (Fin r → ZMod 2))ᶜ) by ext; simp,
      Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
      card_cls r 2]
  rw [hc, mul_comm]

/-! ## Rank one, scaling, and the midpoint (new) -/

/-- The points of the lattice `ℤb₀` of a single vector are the integer multiples of `b₀`. -/
theorem mem_latOf_fin_one_iff {b : Fin 1 → Euclidean n} {x : Euclidean n} :
    x ∈ latOf b ↔ ∃ c : ℤ, x = (c : ℝ) • b 0 := by
  rw [mem_latOf_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c 0, by rw [hc, Fin.sum_univ_one]⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun _ => c, by rw [hc, Fin.sum_univ_one]⟩

/-- In the lattice `ℤb₀` (`b₀ ≠ 0`), `cb₀` is relevant iff `c = ±1`: `‖cb₀ − 2db₀‖ ≤ ‖cb₀‖` iff
`|c − 2d| ≤ |c|`, which for `c = ±1` forces `d ∈ {0, c}`, while for `|c| ≥ 2` it holds for
`d = sign c ∉ {0, c}`. -/
theorem onlyShortestPair_rank_one_iff {b : Fin 1 → Euclidean n} (hb : b 0 ≠ 0) (c : ℤ) :
    OnlyShortestPair (latOf b) ((c : ℝ) • b 0) ↔ c = 1 ∨ c = -1 := by
  have hpos : 0 < ‖b 0‖ := norm_pos_iff.mpr hb
  -- `‖cb₀ − 2db₀‖ ≤ ‖cb₀‖ ↔ |c − 2d| ≤ |c|`
  have key : ∀ d : ℤ, ‖(c : ℝ) • b 0 - (2 : ℝ) • ((d : ℝ) • b 0)‖ ≤ ‖(c : ℝ) • b 0‖ ↔
      |c - 2 * d| ≤ |c| := by
    intro d
    rw [smul_smul, ← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_le_mul_iff_left₀ hpos]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  have hsmul : ∀ d e : ℤ, (d : ℝ) • b 0 = (e : ℝ) • b 0 → d = e := fun d e h => by
    exact_mod_cast smul_left_injective ℝ hb h
  constructor
  · rintro ⟨-, hv0, honly⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at hv0
    by_contra hc
    push Not at hc
    obtain ⟨hc1, hc2⟩ := hc
    -- `d = sign c`: `‖cb₀ − 2db₀‖ ≤ ‖cb₀‖` with `db₀ ∉ {0, cb₀}`
    obtain ⟨d, hd0, hdc, hd⟩ : ∃ d : ℤ, d ≠ 0 ∧ d ≠ c ∧ |c - 2 * d| ≤ |c| := by
      rcases lt_or_gt_of_ne hc0 with hneg | hpos'
      · refine ⟨-1, by norm_num, fun h => hc2 h.symm, ?_⟩
        rw [abs_of_nonpos (by omega), abs_of_neg hneg]; omega
      · refine ⟨1, one_ne_zero, fun h => hc1 h.symm, ?_⟩
        rw [abs_of_nonneg (by omega), abs_of_pos hpos']; omega
    rcases honly _ (mem_latOf_fin_one_iff.mpr ⟨d, rfl⟩) ((key d).mpr hd) with h | h
    · exact hd0 (hsmul d 0 (by rw [h, Int.cast_zero, zero_smul]))
    · exact hdc (hsmul d c h)
  · intro hc
    refine ⟨mem_latOf_fin_one_iff.mpr ⟨c, rfl⟩, ?_, fun w hw hle => ?_⟩
    · rcases hc with rfl | rfl <;> simp [hb]
    · obtain ⟨d, rfl⟩ := mem_latOf_fin_one_iff.mp hw
      have hd := abs_le.mp ((key d).mp hle)
      have hd' : d = 0 ∨ d = c := by
        rcases hc with rfl | rfl
        · rw [abs_one] at hd; omega
        · rw [show |(-1 : ℤ)| = 1 by norm_num] at hd; omega
      rcases hd' with rfl | rfl
      · left; simp
      · right; rfl

/-- **The relevant vectors of a rank-one lattice**: `V(ℤb₀) = {b₀, −b₀}` for `b₀ ≠ 0` (MV13,
Algorithm 3: `V₁ = {b₁, −b₁}`). -/
theorem relevantSet_rank_one {b : Fin 1 → Euclidean n} (hb : b 0 ≠ 0) :
    relevantSet (latOf b) = {b 0, -b 0} := by
  ext v
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hv
    obtain ⟨c, rfl⟩ := mem_latOf_fin_one_iff.mp hv.1
    rcases (onlyShortestPair_rank_one_iff hb c).mp hv with rfl | rfl
    · left; simp
    · right; simp
  · rintro (rfl | rfl)
    · have h := (onlyShortestPair_rank_one_iff hb 1).mpr (Or.inl rfl)
      rw [Int.cast_one, one_smul] at h
      exact h
    · have h := (onlyShortestPair_rank_one_iff hb (-1)).mpr (Or.inr rfl)
      rw [Int.cast_neg, Int.cast_one, neg_one_smul] at h
      exact h

/-- **`L(cB) = cL(B)`**: the lattice of the scaled family `cb₀, …, cb_{r-1}`. -/
theorem mem_latOf_smul_iff {c : ℝ} {b : Fin r → Euclidean n} {x : Euclidean n} :
    x ∈ latOf (fun i => c • b i) ↔ ∃ y ∈ latOf b, x = c • y := by
  constructor
  · intro hx
    obtain ⟨d, hd⟩ := (mem_latOf_iff _ x).mp hx
    refine ⟨∑ i, (d i : ℝ) • b i, sum_mem_latOf b d, ?_⟩
    rw [hd, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨d, rfl⟩ := (mem_latOf_iff b y).mp hy
    rw [Finset.smul_sum]
    exact (mem_latOf_iff _ _).mpr ⟨d, Finset.sum_congr rfl fun i _ => smul_comm _ _ _⟩

/-- **`V(cΛ) = cV(Λ)`** for `c ≠ 0`: the relevant vectors of `L(cB)` are the `cv`, `v` relevant in
`L(B)` (used for the lattice `2Λ`, whose relevant vectors are `2V(Λ)`). -/
theorem mem_relevantSet_smul_iff {c : ℝ} (hc : c ≠ 0) {b : Fin r → Euclidean n}
    {x : Euclidean n} :
    x ∈ relevantSet (latOf (fun i => c • b i)) ↔ ∃ v ∈ relevantSet (latOf b), x = c • v := by
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have key : ∀ v w : Euclidean n,
      ‖c • v - (2 : ℝ) • (c • w)‖ ≤ ‖c • v‖ ↔ ‖v - (2 : ℝ) • w‖ ≤ ‖v‖ := by
    intro v w
    rw [smul_comm (2 : ℝ) c w, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs,
      mul_le_mul_iff_right₀ hcpos]
  constructor
  · rintro ⟨hx, hx0, honly⟩
    obtain ⟨v, hv, rfl⟩ := mem_latOf_smul_iff.mp hx
    refine ⟨v, ⟨hv, fun h => hx0 (by rw [h, smul_zero]), fun w hw hle => ?_⟩, rfl⟩
    rcases honly (c • w) (mem_latOf_smul_iff.mpr ⟨w, hw, rfl⟩) ((key v w).mpr hle) with h | h
    · exact Or.inl ((smul_eq_zero.mp h).resolve_left hc)
    · exact Or.inr (smul_right_injective _ hc h)
  · rintro ⟨v, ⟨hv, hv0, honly⟩, rfl⟩
    refine ⟨mem_latOf_smul_iff.mpr ⟨v, hv, rfl⟩, smul_ne_zero hc hv0, fun w' hw' hle => ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_latOf_smul_iff.mp hw'
    rcases honly w hw ((key v w).mp hle) with h | h
    · exact Or.inl (by rw [h, smul_zero])
    · exact Or.inr (by rw [h])

/-- The midpoint `v/2` of a relevant vector lies in the closed Voronoi cell:
`‖v/2 − w‖ = ‖v − 2w‖/2 ≥ ‖v‖/2` (`OnlyShortestPair.le`). -/
theorem OnlyShortestPair.half_mem_cell {L : Submodule ℤ (Euclidean n)} {v : Euclidean n}
    (h : OnlyShortestPair L v) : (1 / 2 : ℝ) • v ∈ cell L := by
  intro w hw
  have e : (1 / 2 : ℝ) • v - w = (1 / 2 : ℝ) • (v - (2 : ℝ) • w) := by
    rw [smul_sub, smul_smul]; norm_num
  rw [e, norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (h.le hw) (norm_nonneg _)

end ShortestVectorLIP.MV13

end
