import SingleExponentialLIP.Shell.Cut
import SingleExponentialLIP.Shell.Threshold

/-!
# Spanning stars (Step 5 of `Shell_D`, Eqs. (16), (17), (19))

In Step 5 of `Shell_D` the algorithm marks distinct eligible pivots `z = (z₁, …, z_k)`, with
stars `{zᵢ} ∪ N_{zᵢ}` spanning `U = Σ U_{zᵢ}`, and for every tuple `w` of target pivots computes

`C_w = Φ(G_w ⊕ L_w; X, X'; z, w)`,  `L_w = L(π_{U⊥} J, π_{U'⊥} J')`, (17)

where `G_w` consists of the isometries `U → U'` whose restriction to each star is in
`M_{i,wᵢ} = {u : U_{zᵢ} → U'_{wᵢ} : u zᵢ = wᵢ, u N_{zᵢ} = N'_{wᵢ}}` (16). Proposition 2 asserts

`C_w = {u ∈ Iso(X, X') : u zᵢ = wᵢ for 1 ≤ i ≤ k}`. (19)

This module proves (19) (`mem_pointTransporter_and_pivots_iff`), after the invariance facts it
needs: isometries of configurations preserve the radius, the correlations, the threshold
(`threshold_eq_of_mem_pointTransporter`), the neighbor sets and the eligible pivots. It also
proves the level decomposition used to compute `M_{i,z'}`: an isometry fixing the pivot
correspondence carries `N_z` onto `N'_{z'}` exactly when it carries every exact level onto the
corresponding level (`carries_neighbors_iff_levels`).

## Main definitions

* `SingleExponentialLIP.star`, `SingleExponentialLIP.starSpan`: `{z} ∪ N_z` and the span `U` of
  the stars of a tuple of pivots.
-/

noncomputable section

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-! ### Relabeling the quantile along an injective map -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem neighborCount_image {β : Type*} [DecidableEq β] {f : E → β} {X : Finset E}
    (hf : Set.InjOn f X) (c : β → β → ℝ) {z : E} (hz : z ∈ X) (a : ℝ) :
    neighborCount (X.image f) c (f z) a = neighborCount X (fun x y => c (f x) (f y)) z a := by
  unfold neighborCount
  have hset : ((X.image f).erase (f z)).filter (fun y => a ≤ c (f z) y) =
      ((X.erase z).filter fun x => a ≤ c (f z) (f x)).image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨⟨hyz, x, hx, rfl⟩, ha⟩
      exact ⟨x, ⟨⟨fun h => hyz (h ▸ rfl), hx⟩, ha⟩, rfl⟩
    · rintro ⟨x, ⟨⟨hxz, hx⟩, ha⟩, rfl⟩
      exact ⟨⟨fun h => hxz (hf hx hz h), x, hx, rfl⟩, ha⟩
  rw [hset, Finset.card_image_of_injOn]
  exact hf.mono fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hx)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The quantile of Eq. (6) is invariant under relabeling along a map injective on the set. -/
theorem quantile_image {β : Type*} [DecidableEq β] {f : E → β} {X : Finset E}
    (hf : Set.InjOn f X) (c : β → β → ℝ) (B : ℕ) :
    quantile (X.image f) c B = quantile X (fun x y => c (f x) (f y)) B := by
  unfold quantile
  congr 1
  ext a
  constructor
  · rintro ⟨z', hz', x', hx', rfl, hB⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    obtain ⟨hx'z, hx'X⟩ := Finset.mem_erase.1 hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'X
    refine ⟨z, hz, x, Finset.mem_erase.2 ⟨fun h => hx'z (h ▸ rfl), hx⟩, rfl, ?_⟩
    rwa [← neighborCount_image hf c hz]
  · rintro ⟨z, hz, x, hx, rfl, hB⟩
    obtain ⟨hxz, hxX⟩ := Finset.mem_erase.1 hx
    refine ⟨f z, Finset.mem_image_of_mem f hz, f x,
      Finset.mem_erase.2 ⟨fun h => hxz (hf hxX hz h), Finset.mem_image_of_mem f hxX⟩, rfl, ?_⟩
    rwa [neighborCount_image hf c hz]

/-! ### Invariance under isometries of configurations -/

variable {X X' : Finset E} {u : SubIso (span ℝ (X : Set E)) (span ℝ (X' : Set E))}

omit [FiniteDimensional ℝ E] [DecidableEq E] in
theorem mem_of_mem_pointTransporter (hu : u ∈ pointTransporter X X') {x : E} (hx : x ∈ X) :
    u x ∈ X' :=
  SubIso.Carries.mem hu (Finset.mem_coe.2 hx)

omit [FiniteDimensional ℝ E] [DecidableEq E] in
theorem inner_map_of_mem_pointTransporter {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    ⟪u x, u y⟫ = ⟪x, y⟫ :=
  u.inner_map (subset_span hx) (subset_span hy)

omit [FiniteDimensional ℝ E] [DecidableEq E] in
theorem corr_map {ρ : ℝ} {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    corr ρ (u x) (u y) = corr ρ x y := by
  simp only [corr, inner_map_of_mem_pointTransporter hx hy]

omit [FiniteDimensional ℝ E] [DecidableEq E] in
theorem injOn_of_pointTransporter : Set.InjOn u (X : Set E) :=
  u.injOn.mono fun _ hx => subset_span hx

omit [FiniteDimensional ℝ E] in
theorem image_eq_of_mem_pointTransporter (hu : u ∈ pointTransporter X X') : X.image u = X' := by
  apply Finset.coe_injective
  rw [Finset.coe_image]
  exact hu

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- An isometry of configurations preserves the metric conditions (5) with the same radius. -/
theorem IsShellConfig.of_mem_pointTransporter {ρ : ℝ} (h : IsShellConfig X ρ)
    (hu : u ∈ pointTransporter X X') : IsShellConfig X' ρ := by
  have himg : ∀ y ∈ X', ∃ x ∈ X, u x = y := by
    intro y hy
    have : y ∈ u '' (X : Set E) := by
      have hc : u '' (X : Set E) = X' := hu
      rw [hc]; exact hy
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨x, hx, rfl⟩
  refine ⟨h.radius_pos, fun y hy => ?_, fun y hy y' hy' hyy' => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := himg y hy
    rw [u.norm_map (subset_span hx), h.norm_eq x hx]
  · obtain ⟨x, hx, rfl⟩ := himg y hy
    obtain ⟨x', hx', rfl⟩ := himg y' hy'
    have hxx' : x ≠ x' := fun h' => hyy' (h' ▸ rfl)
    rw [← u.map_sub, u.norm_map (Submodule.sub_mem _ (subset_span hx) (subset_span hx'))]
    exact h.dist_ge x hx x' hx' hxx'

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The quantile only depends on the correlations of pairs of points of the set. -/
theorem quantile_congr {X : Finset E} {c c' : E → E → ℝ} (h : ∀ x ∈ X, ∀ y ∈ X, c x y = c' x y)
    (B : ℕ) : quantile X c B = quantile X c' B := by
  have hcount : ∀ z ∈ X, ∀ a, neighborCount X c z a = neighborCount X c' z a := by
    intro z hz a
    unfold neighborCount
    congr 1
    apply Finset.filter_congr
    intro x hx
    rw [h z hz x (Finset.mem_of_mem_erase hx)]
  unfold quantile
  congr 1
  ext a
  constructor
  · rintro ⟨z, hz, x, hx, rfl, hB⟩
    exact ⟨z, hz, x, hx, h z hz x (Finset.mem_of_mem_erase hx), (hcount z hz _) ▸ hB⟩
  · rintro ⟨z, hz, x, hx, rfl, hB⟩
    exact ⟨z, hz, x, hx, (h z hz x (Finset.mem_of_mem_erase hx)).symm,
      (hcount z hz _).symm ▸ hB⟩

omit [FiniteDimensional ℝ E] in
/-- Isometries of configurations preserve the threshold `s_h` of Eq. (6). -/
theorem threshold_eq_of_mem_pointTransporter {ρ : ℝ} (hu : u ∈ pointTransporter X X') :
    threshold X' ρ = threshold X ρ := by
  have hcard : X'.card = X.card := by
    rw [← image_eq_of_mem_pointTransporter hu, Finset.card_image_of_injOn injOn_of_pointTransporter]
  unfold threshold shellQuota
  rw [hcard, ← image_eq_of_mem_pointTransporter hu, quantile_image injOn_of_pointTransporter]
  exact quantile_congr (fun x hx y hy => corr_map hx hy) _

omit [FiniteDimensional ℝ E] [DecidableEq E] in
theorem exists_preimage_of_mem_pointTransporter (hu : u ∈ pointTransporter X X') {y : E}
    (hy : y ∈ X') : ∃ x ∈ X, u x = y := by
  have : y ∈ u '' (X : Set E) := by
    have hc : u '' (X : Set E) = X' := hu
    rw [hc]
    exact hy
  obtain ⟨x, hx, rfl⟩ := this
  exact ⟨x, hx, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Isometries carry neighbor sets `N_z` onto `N'_{u z}`. -/
theorem image_neighbors (hu : u ∈ pointTransporter X X') (ρ s : ℝ) {z : E} (hz : z ∈ X) :
    (neighbors X ρ s z).image u = neighbors X' ρ s (u z) := by
  ext y
  simp only [neighbors, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨⟨hxz, hx⟩, hs⟩, rfl⟩
    refine ⟨⟨fun h => hxz (injOn_of_pointTransporter hx hz h),
      mem_of_mem_pointTransporter hu hx⟩, ?_⟩
    rwa [corr_map hz hx]
  · rintro ⟨⟨hyz, hy⟩, hs⟩
    obtain ⟨x, hx, rfl⟩ := exists_preimage_of_mem_pointTransporter hu hy
    exact ⟨x, ⟨⟨fun h => hyz (h ▸ rfl), hx⟩, by rwa [corr_map hz hx] at hs⟩, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem neighborCount_map (hu : u ∈ pointTransporter X X') (ρ s : ℝ) {z : E} (hz : z ∈ X) :
    neighborCount X' (corr ρ) (u z) s = neighborCount X (corr ρ) z s := by
  rw [← card_neighbors, ← card_neighbors, ← image_neighbors hu ρ s hz,
    Finset.card_image_of_injOn]
  exact injOn_of_pointTransporter.mono fun x hx =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hx)

/-- The star `{z} ∪ N_z` of a pivot `z` at the threshold. -/
def star (X : Finset E) (ρ : ℝ) (z : E) : Finset E :=
  insert z (neighbors X ρ (threshold X ρ) z)

omit [FiniteDimensional ℝ E] in
theorem star_subset {X : Finset E} {ρ : ℝ} {z : E} (hz : z ∈ X) : star X ρ z ⊆ X := by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact hz
  · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hx)

omit [FiniteDimensional ℝ E] in
/-- Isometries carry the star of `z` onto the star of `u z`. -/
theorem image_star (hu : u ∈ pointTransporter X X') (ρ : ℝ) {z : E} (hz : z ∈ X) :
    (star X ρ z).image u = star X' ρ (u z) := by
  rw [star, star, Finset.image_insert, image_neighbors hu ρ _ hz,
    threshold_eq_of_mem_pointTransporter hu]

/-- `U = Σᵢ U_{zᵢ}`: the span of the stars of a tuple of pivots. -/
def starSpan {k : ℕ} (X : Finset E) (ρ : ℝ) (z : Fin k → E) : Submodule ℝ E :=
  span ℝ (⋃ i, (star X ρ (z i) : Set E))

omit [FiniteDimensional ℝ E] in
theorem starSpan_le {k : ℕ} {X : Finset E} {ρ : ℝ} {z : Fin k → E} (hz : ∀ i, z i ∈ X) :
    starSpan X ρ z ≤ span ℝ (X : Set E) :=
  span_mono (Set.iUnion_subset fun i => Finset.coe_subset.2 (star_subset (hz i)))

omit [FiniteDimensional ℝ E] in
/-- An isometry sending the pivots `zᵢ` to `wᵢ` maps `U` onto `U'`. -/
theorem map_starSpan {k : ℕ} (hu : u ∈ pointTransporter X X') (ρ : ℝ) {z w : Fin k → E}
    (hz : ∀ i, z i ∈ X) (hw : ∀ i, u (z i) = w i) :
    (starSpan X ρ z).map u.toLinearMap = starSpan X' ρ w := by
  rw [starSpan, starSpan, Submodule.map_span]
  congr 1
  rw [Set.image_iUnion]
  congr 1
  funext i
  rw [← hw i, ← image_star hu ρ (hz i), Finset.coe_image]
  rfl

/-- **Proposition 2, Eq. (19)** (Step 5 of `Shell_D`). For pivots `zᵢ ∈ X` and targets `wᵢ`, an
isometry `u : V → V'` lies in `Iso(X, X')` and sends every `zᵢ` to `wᵢ` exactly when it is the
orthogonal sum of an element of `G_w` (isometries `U → U'` sending `zᵢ ↦ wᵢ` and `N_{zᵢ}` onto
`N'_{wᵢ}`, Eq. (16)) and an element of `L_w = Iso(π_{U⊥} J, π_{U'⊥} J')`, carries `X` onto
`X'`, and sends every `zᵢ` to `wᵢ` (Eq. (17)). -/
theorem mem_pointTransporter_and_pivots_iff {k : ℕ} (ρ : ℝ) {z w : Fin k → E}
    (hz : ∀ i, z i ∈ X) :
    (u ∈ pointTransporter X X' ∧ ∀ i, u (z i) = w i) ↔
      ((∃ f : SubIso (starSpan X ρ z) (starSpan X' ρ w),
          (∀ i, f (z i) = w i ∧ f.Carries (neighbors X ρ (threshold X ρ) (z i) : Set E)
            (neighbors X' ρ (threshold X' ρ) (w i) : Set E)) ∧
          ∃ g ∈ latticeTransporter (projAway (starSpan X ρ z) (AddSubgroup.closure (X : Set E)))
            (projAway (starSpan X' ρ w) (AddSubgroup.closure (X' : Set E))),
            ∀ x, u x = f x + g x) ∧ u.Carries X X' ∧ ∀ i, u (z i) = w i) := by
  constructor
  · rintro ⟨hu, hw⟩
    refine ⟨?_, hu, hw⟩
    have hUV := starSpan_le (ρ := ρ) hz
    have hmap := map_starSpan hu ρ hz hw
    obtain ⟨g, hg, hug⟩ := exists_projAway_transporter_of_map hUV hu hmap
    refine ⟨u.restrict hUV hmap, fun i => ⟨?_, ?_⟩, g, hg, hug⟩
    · have hzU : z i ∈ starSpan X ρ z :=
        subset_span (Set.mem_iUnion.2 ⟨i, Finset.mem_coe.2 (Finset.mem_insert_self _ _)⟩)
      rw [u.restrict_apply_of_mem hUV hmap hzU, hw i]
    · change (u.restrict hUV hmap) '' _ = _
      have hsub : ∀ x ∈ (neighbors X ρ (threshold X ρ) (z i) : Set E), x ∈ starSpan X ρ z :=
        fun x hx => subset_span (Set.mem_iUnion.2 ⟨i, Finset.mem_coe.2
          (Finset.mem_insert_of_mem (Finset.mem_coe.1 hx))⟩)
      rw [Set.image_congr fun x hx => u.restrict_apply_of_mem hUV hmap (hsub x hx),
        ← Finset.coe_image, image_neighbors hu ρ _ (hz i), hw i,
        threshold_eq_of_mem_pointTransporter hu]
  · rintro ⟨-, hu, hw⟩
    exact ⟨hu, hw⟩

omit [FiniteDimensional ℝ E] in
/-- Isometries of configurations carry eligible pivots to eligible pivots. -/
theorem eligible_map (hu : u ∈ pointTransporter X X') (ρ : ℝ) {z : E} (hz : z ∈ X) :
    shellQuota X' ≤ neighborCount X' (corr ρ) (u z) (threshold X' ρ) ↔
      shellQuota X ≤ neighborCount X (corr ρ) z (threshold X ρ) := by
  have hcard : X'.card = X.card := by
    rw [← image_eq_of_mem_pointTransporter hu, Finset.card_image_of_injOn injOn_of_pointTransporter]
  rw [threshold_eq_of_mem_pointTransporter hu, neighborCount_map hu ρ _ hz]
  unfold shellQuota
  rw [hcard]

omit [FiniteDimensional ℝ E] in
/-- **Levels (Step 5).** An isometry of stars preserving inner products with the pivots (as one
sending `z` to `z'` does) carries `N_z` onto `N'_{z'}` exactly when it carries every exact level
`{x ≠ z : t(z, x) = a}` with `a ≥ s` onto the corresponding level of `z'`. This is why
`M_{i,z'}` is assembled from the level comparisons `R_D(F_{zᵢ,a}, F'_{z',a})`. -/
theorem carries_neighbors_iff_levels {X X' : Finset E} {ρ s : ℝ} {z z' : E}
    {m : SubIso (span ℝ (star X ρ z : Set E)) (span ℝ (star X' ρ z' : Set E))}
    (hss : threshold X ρ = s) (hm : ∀ x ∈ star X ρ z, ⟪m x, z'⟫ = ⟪x, z⟫) :
    m.Carries (neighbors X ρ s z : Set E) (neighbors X' ρ s z' : Set E) ↔
      ∀ a, s ≤ a → m.Carries (level X ρ a z : Set E) (level X' ρ a z' : Set E) := by
  have hstarN : ∀ x ∈ neighbors X ρ s z, x ∈ star X ρ z := fun x hx => by
    rw [star, hss]; exact Finset.mem_insert_of_mem hx
  have hcorr : ∀ x ∈ neighbors X ρ s z, corr ρ z' (m x) = corr ρ z x := fun x hx => by
    simp only [corr]
    rw [real_inner_comm, hm x (hstarN x hx), real_inner_comm]
  have hlevel : ∀ a, s ≤ a → level X ρ a z ⊆ neighbors X ρ s z := fun a ha x hx => by
    simp only [level, neighbors, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2 ▸ ha⟩
  have hlevel' : ∀ a, s ≤ a → level X' ρ a z' ⊆ neighbors X' ρ s z' := fun a ha x hx => by
    simp only [level, neighbors, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2 ▸ ha⟩
  have hmemN : ∀ {x}, x ∈ neighbors X ρ s z ↔ x ∈ X.erase z ∧ s ≤ corr ρ z x :=
    fun {_} => Finset.mem_filter
  have hmemN' : ∀ {x}, x ∈ neighbors X' ρ s z' ↔ x ∈ X'.erase z' ∧ s ≤ corr ρ z' x :=
    fun {_} => Finset.mem_filter
  have hmemL : ∀ {a x}, x ∈ level X ρ a z ↔ x ∈ X.erase z ∧ corr ρ z x = a :=
    fun {_ _} => Finset.mem_filter
  have hmemL' : ∀ {a x}, x ∈ level X' ρ a z' ↔ x ∈ X'.erase z' ∧ corr ρ z' x = a :=
    fun {_ _} => Finset.mem_filter
  constructor
  · intro hN a ha
    ext y
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxN := hlevel a ha hx
      have hyN : m x ∈ neighbors X' ρ s z' := hN.mem (Finset.mem_coe.2 hxN)
      exact hmemL'.2 ⟨(hmemN'.1 hyN).1, by rw [hcorr x hxN, (hmemL.1 hx).2]⟩
    · intro hy
      have hyN := hlevel' a ha hy
      have : y ∈ m '' (neighbors X ρ s z : Set E) := by
        have hc : m '' (neighbors X ρ s z : Set E) = (neighbors X' ρ s z' : Set E) := hN
        rw [hc]; exact hyN
      obtain ⟨x, hx, rfl⟩ := this
      have hx' : x ∈ neighbors X ρ s z := Finset.mem_coe.1 hx
      refine ⟨x, hmemL.2 ⟨(hmemN.1 hx').1, ?_⟩, rfl⟩
      rw [← hcorr x hx', (hmemL'.1 hy).2]
  · intro hL
    ext y
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxa : x ∈ level X ρ (corr ρ z x) z := hmemL.2 ⟨(hmemN.1 hx).1, rfl⟩
      have hsx : s ≤ corr ρ z x := (hmemN.1 hx).2
      exact hlevel' _ hsx ((hL _ hsx).mem (Finset.mem_coe.2 hxa))
    · intro hy
      have hya : y ∈ level X' ρ (corr ρ z' y) z' := hmemL'.2 ⟨(hmemN'.1 hy).1, rfl⟩
      have hsy : s ≤ corr ρ z' y := (hmemN'.1 hy).2
      have : y ∈ m '' (level X ρ (corr ρ z' y) z : Set E) := by
        have hc := hL _ hsy
        unfold SubIso.Carries at hc
        rw [hc]; exact hya
      obtain ⟨x, hx, rfl⟩ := this
      exact ⟨x, hlevel _ hsy (Finset.mem_coe.1 hx), rfl⟩

end SingleExponentialLIP
