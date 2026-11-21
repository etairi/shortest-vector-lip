import SingleExponentialLIP.Shell.Stars

/-!
# Projection fibers at a small-side cut (Step 4 of `Shell_D`, Corollary 2)

In Step 4 of `Shell_D` the algorithm takes the small summand `C` of an intrinsic cut, the labels
`Y = π_C X`, and the projection fibers `F_y = X ∩ (y + C⊥) = {x ∈ X : π_C x = y}`. Corollary 2
rests on the following facts, proved here for every isometry `u ∈ Iso(X, X')` with `u C = C'`:

* `π_{C'} ∘ u = (u|_C) ∘ π_C` on `⟨X⟩` (`apply_starProjection_of_map`);
* the induced label map `u|_C` lies in the label transporter `Iso(Y, Y')`
  (`restrict_mem_pointTransporter_labels`), where `⟨Y⟩ = C` (`span_labels`);
* `u` carries every fiber `F_y` onto `F'_{u y}` (`carries_fiber`).

Hence, with full fiber transporters, the label map of `u` is a witness for all pieces at once:
`Iso(X, X') ⊆ A(I)` in the notation of Lemma 18; and if the label transporter is empty, so is
`Iso(X, X')` (`pointTransporter_eq_empty_of_labels`).

## Main definitions

* `SingleExponentialLIP.labels`: `Y = π_C X`.
* `SingleExponentialLIP.fiber`: `F_y = {x ∈ X : π_C x = y}`.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- The labels `Y = π_C X`. -/
noncomputable def labels (C : Submodule ℝ E) (X : Finset E) : Finset E :=
  X.image C.starProjection

/-- The projection fiber `F_y = {x ∈ X : π_C x = y}`. -/
noncomputable def fiber (C : Submodule ℝ E) (X : Finset E) (y : E) : Finset E :=
  X.filter fun x => C.starProjection x = y

theorem fiber_subset (C : Submodule ℝ E) (X : Finset E) (y : E) : fiber C X y ⊆ X :=
  Finset.filter_subset _ _

/-- The fibers over distinct labels are disjoint, and their union is `X`. -/
theorem mem_fiber_iff {C : Submodule ℝ E} {X : Finset E} {y x : E} :
    x ∈ fiber C X y ↔ x ∈ X ∧ C.starProjection x = y :=
  Finset.mem_filter

/-- For `C ≤ ⟨X⟩`, the labels span `C`. -/
theorem span_labels {C : Submodule ℝ E} {X : Finset E} (hC : C ≤ span ℝ (X : Set E)) :
    span ℝ (labels C X : Set E) = C := by
  rw [labels, Finset.coe_image]
  change span ℝ ((C.starProjection : E →ₗ[ℝ] E) '' (X : Set E)) = C
  rw [Submodule.span_image]
  apply le_antisymm
  · rintro _ ⟨x, -, rfl⟩
    exact starProjection_apply_mem C x
  · intro y hy
    refine ⟨y, hC hy, ?_⟩
    exact starProjection_eq_self_iff.2 hy

omit [DecidableEq E] in
/-- An isometry mapping `C ≤ V` onto `C'` intertwines the projections:
`u (π_C x) = π_{C'} (u x)` for `x ∈ V`. -/
theorem SubIso.apply_starProjection_of_map {V V' C C' : Submodule ℝ E} (u : SubIso V V')
    (hCV : C ≤ V) (hmap : C.map u.toLinearMap = C') {x : E} (hx : x ∈ V) :
    u (C.starProjection x) = C'.starProjection (u x) := by
  have h1 := u.apply_starProjection_orthogonal_of_map hCV hmap hx
  have h2 : C.starProjection x = x - Cᗮ.starProjection x := by
    rw [starProjection_orthogonal_val]; abel
  have h3 : C'.starProjection (u x) = u x - C'ᗮ.starProjection (u x) := by
    rw [starProjection_orthogonal_val]; abel
  rw [h2, u.map_sub, h1, h3]

variable {X X' : Finset E} {u : SubIso (span ℝ (X : Set E)) (span ℝ (X' : Set E))}

/-- **Corollary 2, label map.** An isometry of `X` mapping the intrinsic summand `C` onto `C'`
restricts to an element of the label transporter `Iso(π_C X, π_{C'} X')`. -/
theorem restrict_mem_pointTransporter_labels {C C' : Submodule ℝ E}
    (hCV : C ≤ span ℝ (X : Set E)) (hC'V : C' ≤ span ℝ (X' : Set E))
    (hu : u ∈ pointTransporter X X') (hmap : C.map u.toLinearMap = C') :
    (u.restrict hCV hmap).congr (span_labels hCV).symm (span_labels hC'V).symm ∈
      pointTransporter (labels C X) (labels C' X') := by
  change _ '' _ = _
  ext y
  constructor
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rw [SubIso.congr_apply, u.restrict_apply_of_mem hCV hmap (starProjection_apply_mem C x),
      u.apply_starProjection_of_map hCV hmap (subset_span hx)]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (mem_of_mem_pointTransporter hu hx))
  · intro hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    obtain ⟨x, hx, rfl⟩ := exists_preimage_of_mem_pointTransporter hu hx'
    refine ⟨C.starProjection x, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx), ?_⟩
    rw [SubIso.congr_apply, u.restrict_apply_of_mem hCV hmap (starProjection_apply_mem C x),
      u.apply_starProjection_of_map hCV hmap (subset_span hx)]

/-- **Corollary 2, fibers.** An isometry of `X` mapping the intrinsic summand `C` onto `C'`
carries the fiber over each label `y` onto the fiber over `u y`. -/
theorem carries_fiber {C C' : Submodule ℝ E} (hCV : C ≤ span ℝ (X : Set E))
    (hu : u ∈ pointTransporter X X') (hmap : C.map u.toLinearMap = C') (y : E)
    (hy : y ∈ C) :
    u.Carries (fiber C X y : Set E) (fiber C' X' (u y) : Set E) := by
  ext z
  simp only [Set.mem_image, Finset.mem_coe, mem_fiber_iff]
  constructor
  · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
    refine ⟨SubIso.Carries.mem hu (Finset.mem_coe.2 hx), ?_⟩
    rw [u.apply_starProjection_of_map hCV hmap (subset_span hx)]
  · rintro ⟨hz, hzy⟩
    have : z ∈ u '' (X : Set E) := by
      have hc : u '' (X : Set E) = X' := hu
      rw [hc]; exact hz
    obtain ⟨x, hx, rfl⟩ := this
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rw [← u.apply_starProjection_of_map hCV hmap (subset_span hx)] at hzy
    exact u.injOn (hCV (starProjection_apply_mem C x)) (hCV hy) hzy

/-- **Corollary 2, empty label transporter.** If every isometry of `X` maps `C` onto `C'` and the
label transporter `Iso(π_C X, π_{C'} X')` is empty, then `Iso(X, X')` is empty. -/
theorem pointTransporter_eq_empty_of_labels {C C' : Submodule ℝ E}
    (hCV : C ≤ span ℝ (X : Set E)) (hC'V : C' ≤ span ℝ (X' : Set E))
    (hint : ∀ u ∈ pointTransporter X X', C.map u.toLinearMap = C')
    (hY : pointTransporter (labels C X) (labels C' X') = ∅) :
    pointTransporter X X' = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hu
  have := restrict_mem_pointTransporter_labels hCV hC'V hu (hint u hu)
  rw [hY] at this
  exact this

end SingleExponentialLIP
