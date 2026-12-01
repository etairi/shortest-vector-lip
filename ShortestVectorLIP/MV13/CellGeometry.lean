import ShortestVectorLIP.MV13.Relevant

/-!
# MV13.CellGeometry

[MV13] (D. Micciancio, P. Voulgaris, SIAM J. Comput. 42(3) (2013) 1364–1391), §3: Lemmas 3.4–3.7,
the geometric and combinatorial properties of the Voronoi cell used by the algorithms. Each lemma is
stated for the scaled cell `V̄(cΛ) = c V̄(Λ)` (`cellS c L`), the form in which MV13 applies it (to
`Λ`, `αΛ` and `kΛ`); `c = 1` is the printed statement.

This module is adapted from the superlattice-svp formalization (`ExactCVP/CellGeometry.lean`, and
the scaled-cell lemmas of `ExactCVP/CVPP.lean`); the proofs are theirs. The relevant vectors are
those of `MV13.Relevant`: `relevantSet L`, defined by Voronoi's criterion (`OnlyShortestPair`).

* `lemma_3_4`: `t ∈ V̄` on the hyperplane `H°_v` (`v ∈ Λ`) implies `t − v ∈ V̄`.
* `lemma_3_5`: `x, y, z, u ∈ V̄`, `z` in the open segment `(x, y)`, `z − u ∈ Λ` imply
  `u + y − z ∈ V̄`.
* `mem_cellS_iff_relevant`: `V̄(αΛ) = ⋂_{u ∈ V(Λ)} H̄_{αu}` (`α > 0`).
* `lemma_3_6`: for `t ∉ V̄(Λ)` and a relevant `v` maximizing `α = 2⟨t, v⟩/‖v‖²`,
  `‖t − v‖ < ‖t‖` and `t − v ∈ αV̄(Λ)`.
* `lemma_3_7`: the points of a coset `t + Λ` in `kV̄(Λ)` lie on at most `kʳ` spheres
  (`Λ = L(B)` of rank `r`; MV13 writes `kⁿ` for rank `n`).
* Scaled cells: `mem_cellS_mul_iff` (`x ∈ V̄(kcΛ) ↔ c⁻¹x ∈ V̄(kΛ)`), `cellS_mono`
  (`V̄(αΛ) ⊆ V̄(βΛ)` for `0 < α ≤ β`), and `lemma_3_7_scaled` (Lemma 3.7 for the lattice `cΛ`).
-/

noncomputable section

open Set Submodule

namespace ShortestVectorLIP.MV13

variable {n : ℕ}

/-- **[MV13, Lemma 3.4]** (for `cΛ`): if `t ∈ V̄(cΛ)` lies on the hyperplane
`H°_{cv} = {t : ‖t‖ = ‖t − cv‖}` of `cv ∈ cΛ`, then `t − cv ∈ V̄(cΛ)`. MV13's proof
(Observation 3.1: `t` and `t − cv` are shortest vectors of the same coset of equal norm), written
out. -/
theorem lemma_3_4 (L : Submodule ℤ (Euclidean n)) {c : ℝ} {t v : Euclidean n}
    (ht : t ∈ cellS c L) (hv : v ∈ L) (heq : ‖t‖ = ‖t - c • v‖) : t - c • v ∈ cellS c L := by
  intro w hw
  rw [← heq]
  have := ht (v + w) (L.add_mem hv hw)
  rwa [smul_add, ← sub_sub] at this

/-- **[MV13, Lemma 3.5]** (for `cΛ`): `x, y, z, u ∈ V̄(cΛ)`, `z = δx + (1 − δ)y` with `0 < δ < 1`,
and `z − u ∈ cΛ` imply `u + y − z ∈ V̄(cΛ)`. MV13's proof. -/
theorem lemma_3_5 (L : Submodule ℤ (Euclidean n)) {c : ℝ}
    {x y z u : Euclidean n} (hx : x ∈ cellS c L) (hy : y ∈ cellS c L) (hz : z ∈ cellS c L)
    (hu : u ∈ cellS c L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hzxy : z = δ • x + (1 - δ) • y)
    {v' : Euclidean n} (hv' : v' ∈ L) (hzu : z - u = c • v') : u + y - z ∈ cellS c L := by
  -- `v = z − u = c v'`; `‖z‖ ≤ ‖z − v‖` (as `z ∈ V̄ ⊂ H̄_v`) and `‖z − v‖ ≤ ‖z‖` (as `u ∈ H̄_{−v}`)
  have h1 : ‖z‖ ≤ ‖z - c • v'‖ := hz v' hv'
  have h2 : ‖z - c • v'‖ ≤ ‖z‖ := by
    have := hu (-v') (L.neg_mem hv')
    have hu' : u = z - c • v' := by rw [← hzu]; abel
    rw [hu', smul_neg, sub_neg_eq_add, sub_add_cancel] at this
    exact this
  have hzeq : ‖z‖ = ‖z - c • v'‖ := le_antisymm h1 h2
  -- `y` lies on `H°_v`: otherwise `z` would lie in the open half-space
  have hyeq : ‖y‖ = ‖y - c • v'‖ := by
    by_contra hne
    have hylt : ‖y‖ < ‖y - c • v'‖ := lt_of_le_of_ne (hy v' hv') hne
    have hxle := (norm_le_norm_sub_iff x (c • v')).mp (hx v' hv')
    rw [norm_lt_norm_sub_iff] at hylt
    rw [norm_eq_norm_sub_iff, hzxy, inner_add_left, inner_smul_left, inner_smul_left] at hzeq
    simp only [RCLike.conj_to_real] at hzeq
    nlinarith
  -- Lemma 3.4: `y − v = u + y − z ∈ V̄`
  have := lemma_3_4 L hy hv' hyeq
  have e : y - c • v' = u + y - z := by rw [← hzu]; abel
  rwa [e] at this

/-- `x ∈ αV̄(Λ) ↔ 2⟨x, u⟩ ≤ α‖u‖²` for every relevant `u` (`α > 0`):
`V̄(αΛ) = ⋂_{u ∈ V(Λ)} H̄_{αu}`, as used in the proof of Lemma 3.6. -/
theorem mem_cellS_iff_relevant (L : Submodule ℤ (Euclidean n)) [DiscreteTopology L] {α : ℝ}
    (hα : 0 < α) (x : Euclidean n) :
    x ∈ cellS α L ↔ ∀ u ∈ relevantSet L, 2 * inner ℝ x u ≤ α * ‖u‖ ^ 2 := by
  rw [mem_cellS_iff_inv_smul L hα, cell_iff_relevant]
  refine forall₂_congr fun u _ => ?_
  rw [norm_le_norm_sub_iff, inner_smul_left]
  simp only [RCLike.conj_to_real]
  constructor
  · intro h
    have h' := mul_le_mul_of_nonneg_left h hα.le
    have e : α * (2 * (α⁻¹ * inner ℝ x u)) = 2 * inner ℝ x u := by field_simp
    linarith
  · intro h
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hα.le)
    have e : α⁻¹ * (α * ‖u‖ ^ 2) = ‖u‖ ^ 2 := by field_simp
    nlinarith

/-- **[MV13, Lemma 3.6]** For all `t ∉ V̄(Λ)`, if `v ∈ V(Λ)` is a relevant vector that maximizes
`α = 2⟨t, v⟩/‖v‖²`, then `‖t − v‖ < ‖t‖` and `t − v ∈ αV̄(Λ)`. MV13's proof. -/
theorem lemma_3_6 (L : Submodule ℤ (Euclidean n)) [DiscreteTopology L] {t v : Euclidean n}
    (ht : t ∉ cell L) (hv : v ∈ relevantSet L)
    (hmax : ∀ u ∈ relevantSet L, 2 * inner ℝ t u / ‖u‖ ^ 2 ≤ 2 * inner ℝ t v / ‖v‖ ^ 2) :
    ‖t - v‖ < ‖t‖ ∧ t - v ∈ cellS (2 * inner ℝ t v / ‖v‖ ^ 2) L := by
  have hv0 : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.mpr hv.2.1; positivity
  set α := 2 * inner ℝ t v / ‖v‖ ^ 2 with hαdef
  have hαv : 2 * inner ℝ t v = α * ‖v‖ ^ 2 := by rw [hαdef, div_mul_cancel₀ _ hv0.ne']
  -- `α > 1`, since `t ∉ V̄`
  have hα1 : 1 < α := by
    rw [cell_iff_relevant] at ht
    push Not at ht
    obtain ⟨u, hu, hlt'⟩ := ht
    have hlt : ¬ (2 * inner ℝ t u ≤ ‖u‖ ^ 2) := by
      rw [← norm_le_norm_sub_iff]; exact not_le.mpr hlt'
    push Not at hlt
    have hu0 : 0 < ‖u‖ ^ 2 := by have := norm_pos_iff.mpr hu.2.1; positivity
    have := hmax u hu
    have h2 : 1 < 2 * inner ℝ t u / ‖u‖ ^ 2 := by rw [lt_div_iff₀ hu0]; linarith
    linarith
  have hα0 : 0 < α := by linarith
  -- `t ∈ V̄(αΛ)`
  have htα : t ∈ cellS α L := by
    rw [mem_cellS_iff_relevant L hα0]
    intro u hu
    have hu0 : 0 < ‖u‖ ^ 2 := by have := norm_pos_iff.mpr hu.2.1; positivity
    have := hmax u hu
    rw [div_le_iff₀ hu0] at this
    exact this
  -- `t` lies on the hyperplane `H°_{αv}`
  have heq : ‖t‖ = ‖t - α • v‖ := by
    rw [norm_eq_norm_sub_iff, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [show 2 * (α * inner ℝ t v) = α * (2 * inner ℝ t v) by ring, hαv]
    ring
  have h34 := lemma_3_4 L htα hv.1 heq
  -- convexity: `t − v = (1 − 1/α) t + (1/α)(t − αv)`
  have hconv : t - v = (1 - α⁻¹) • t + α⁻¹ • (t - α • v) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hα0.ne', one_smul, sub_smul, one_smul]
    abel
  refine ⟨?_, ?_⟩
  · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
    nlinarith
  · rw [hconv]
    have hinv : 0 < α⁻¹ := inv_pos.mpr hα0
    have hinv1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα1
    exact convex_cellS L hα0 htα h34 (by linarith) hinv.le (by ring)

variable {r : ℕ}

/-- **[MV13, Lemma 3.7]** For a lattice `Λ = L(B)` of rank `r`, a vector `t`, an integer `k ≥ 1` and
`U ⊆ (t + Λ) ∩ kV̄(Λ)`, the set `{‖u‖ : u ∈ U}` is finite with at most `kʳ` elements. MV13's proof:
`t + Λ` splits into `kʳ` cosets of `kΛ`, and the points of `kV̄(Λ) = V̄(kΛ)` in one coset have the
same norm (Observation 3.1 for `kΛ`). -/
theorem lemma_3_7 {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) (t : Euclidean n)
    {k : ℕ} (hk : 1 ≤ k) (U : Set (Euclidean n))
    (hU : ∀ u ∈ U, u - t ∈ latOf b ∧ u ∈ cellS k (latOf b)) :
    (norm '' U).Finite ∧ (norm '' U).ncard ≤ k ^ r := by
  have : NeZero k := ⟨by omega⟩
  classical
  -- equal classes modulo `kΛ` give equal norms
  have hsame : ∀ u ∈ U, ∀ u' ∈ U, cls b k (u - t) = cls b k (u' - t) → ‖u‖ = ‖u'‖ := by
    intro u hu u' hu' hc
    obtain ⟨w, hw, hdiff⟩ := (cls_eq_iff hb k (hU u hu).1 (hU u' hu').1).mp hc
    have hd : u - u' = (k : ℝ) • w := by rw [← hdiff]; abel
    apply le_antisymm
    · have := (hU u hu).2 w hw
      rwa [show u - (k : ℝ) • w = u' by rw [← hd]; abel] at this
    · have := (hU u' hu').2 (-w) ((latOf b).neg_mem hw)
      rwa [smul_neg, sub_neg_eq_add, show u' + (k : ℝ) • w = u by rw [← hd]; abel] at this
  let F : ℝ → (Fin r → ZMod k) := fun a =>
    if h : ∃ u ∈ U, ‖u‖ = a then cls b k (Classical.choose h - t) else 0
  have hF : ∀ a ∈ norm '' U, ∃ u ∈ U, ‖u‖ = a ∧ F a = cls b k (u - t) := by
    rintro a ⟨u₀, hu₀, rfl⟩
    have h : ∃ u ∈ U, ‖u‖ = ‖u₀‖ := ⟨u₀, hu₀, rfl⟩
    exact ⟨_, (Classical.choose_spec h).1, (Classical.choose_spec h).2,
      by simp only [F, h, ↓reduceDIte]⟩
  have hinj : InjOn F (norm '' U) := by
    intro a ha a' ha' hFa
    obtain ⟨u, hu, rfl, hFu⟩ := hF a ha
    obtain ⟨u', hu', rfl, hFu'⟩ := hF a' ha'
    exact hsame u hu u' hu' (hFu.symm.trans (hFa.trans hFu'))
  have hmaps : MapsTo F (norm '' U) (Set.univ : Set (Fin r → ZMod k)) := fun _ _ => trivial
  refine ⟨Set.Finite.of_finite_image ((Set.toFinite _).subset (subset_univ _)) hinj, ?_⟩
  calc (norm '' U).ncard ≤ (Set.univ : Set (Fin r → ZMod k)).ncard :=
        Set.ncard_le_ncard_of_injOn F hmaps hinj (Set.toFinite _)
    _ = k ^ r := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_cls]

/-! ## Scaled cells -/

/-- `x ∈ V̄(kcΛ) ↔ c⁻¹x ∈ V̄(kΛ)` (`k, c > 0`): `V̄(kcΛ) = c V̄(kΛ)`. -/
theorem mem_cellS_mul_iff (L : Submodule ℤ (Euclidean n)) {k c : ℝ} (hk : 0 < k) (hc : 0 < c)
    (x : Euclidean n) : x ∈ cellS (k * c) L ↔ c⁻¹ • x ∈ cellS k L := by
  rw [mem_cellS_iff_inv_smul L (mul_pos hk hc), mem_cellS_iff_inv_smul L hk, smul_smul,
    mul_inv_rev, mul_comm c⁻¹ k⁻¹]

/-- `V̄(αΛ) ⊆ V̄(βΛ)` for `0 < α ≤ β`. -/
theorem cellS_mono (L : Submodule ℤ (Euclidean n)) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    cellS α L ⊆ cellS β L := by
  intro x hx
  rw [mem_cellS_iff L hα] at hx
  rw [mem_cellS_iff L (hα.trans_le hαβ)]
  intro v hv
  have := hx v hv
  nlinarith [sq_nonneg ‖v‖]

/-- **[MV13, Lemma 3.7] for `cΛ`**: the points of a coset `t + cΛ` in `kV̄(cΛ) = V̄(kcΛ)` lie on at
most `kʳ` spheres (Lemma 3.7 applied to the lattice `cΛ`, via `x ↦ c⁻¹x`). -/
theorem lemma_3_7_scaled {b : Fin r → Euclidean n} (hb : LinearIndependent ℝ b) (t : Euclidean n)
    {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) (U : Set (Euclidean n))
    (hU : ∀ u ∈ U, (∃ w ∈ latOf b, u - t = c • w) ∧ u ∈ cellS (k * c) (latOf b)) :
    (norm '' U).Finite ∧ (norm '' U).ncard ≤ k ^ r := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := lemma_3_7 hb (c⁻¹ • t) hk ((c⁻¹ • ·) '' U) (by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨⟨w, hw, hwe⟩, hcell⟩ := hU u hu
    refine ⟨?_, (mem_cellS_mul_iff _ hk0 hc u).mp hcell⟩
    rw [← smul_sub, hwe, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact hw)
  have himg : norm '' ((c⁻¹ • ·) '' U) = (c⁻¹ * ·) '' (norm '' U) := by
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun u _ => ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc]
  rw [himg] at h
  have hinj : Function.Injective (c⁻¹ * · : ℝ → ℝ) :=
    fun a a' h => mul_left_cancel₀ (inv_ne_zero hc.ne') h
  refine ⟨(Set.finite_image_iff hinj.injOn).mp h.1, ?_⟩
  rw [← Set.ncard_image_of_injective _ hinj]
  exact h.2

end ShortestVectorLIP.MV13

end
