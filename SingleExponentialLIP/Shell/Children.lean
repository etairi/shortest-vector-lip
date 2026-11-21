import SingleExponentialLIP.Shell.Fibers

/-!
# Dimensions of the finite children (Proposition 2, Lemma 19)

The finite children of `Shell_D` are centered subsets `F − o_F`: projection fibers
`F_y = X ∩ (y + E⊥)` in Step 4 and exact levels `{x ∈ X \ {z} : t(z, x) = a}` in Step 5. The
termination order of Proposition 2 and the invariants of Lemma 19 use that their centered
dimensions are strictly smaller than `d = dim ⟨X⟩`: "Finite children arise from sets in `y + E⊥`
or in the proper hyperplane `{x : ⟨zᵢ, x⟩ = aρ²}`. Their centered dimensions are strictly
smaller."

* `span_centered_le_direction`: `⟨F − o_F⟩ ≤ D_F`, since `x − o_F = π_{D_F} x`;
* `finrank_span_centered_add_le`: if the differences of `F ⊆ X` are orthogonal to `C ≤ ⟨X⟩`, then
  `dim ⟨F − o_F⟩ + dim C ≤ dim ⟨X⟩`;
* `finrank_span_centered_fiber_add_le`, `finrank_span_centered_fiber_lt`: fibers, with
  `dim ⟨F_y − o⟩ ≤ d − dim E`;
* `finrank_span_centered_level_lt`: levels, with `dim ≤ d − 1`.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The centered set spans a subspace of the direction: `x − o_F = π_{D_F} x` for `x ∈ F`. -/
theorem span_centered_le_direction (F : Finset E) :
    span ℝ (centered F : Set E) ≤ direction F := by
  rw [span_le]
  intro y hy
  have hx := mem_centered_iff.1 (Finset.mem_coe.1 hy)
  have h := center_eq_of_mem hx
  set p := (direction F).starProjection (y + center F) with hp
  have h3 : y + center F = center F + p := sub_eq_iff_eq_add.1 h.symm
  have hy' : p = y := by
    have h4 : center F + y = center F + p := by rw [add_comm (center F) y]; exact h3
    exact (add_left_cancel h4).symm
  rw [SetLike.mem_coe, ← hy', hp]
  exact starProjection_apply_mem _ _

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The direction of a subset of `X` lies in `⟨X⟩`. -/
theorem direction_le_span {F X : Finset E} (hFX : F ⊆ X) :
    direction F ≤ span ℝ (X : Set E) := by
  rw [direction, vectorSpan_def, span_le]
  rintro _ ⟨x, hx, x', hx', rfl⟩
  simp only [vsub_eq_sub, SetLike.mem_coe]
  exact sub_mem (subset_span (Finset.mem_coe.2 (hFX (Finset.mem_coe.1 hx))))
    (subset_span (Finset.mem_coe.2 (hFX (Finset.mem_coe.1 hx'))))

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- If the differences of `F ⊆ X` are orthogonal to `C ≤ ⟨X⟩`, the centered set `F − o_F` spans at
most `dim ⟨X⟩ − dim C` dimensions. -/
theorem finrank_span_centered_add_le {F X : Finset E} (hFX : F ⊆ X) {C : Submodule ℝ E}
    (hC : C ≤ span ℝ (X : Set E)) (hdir : direction F ≤ Cᗮ) :
    Module.finrank ℝ (span ℝ (centered F : Set E)) + Module.finrank ℝ C ≤
      Module.finrank ℝ (span ℝ (X : Set E)) := by
  have h1 : span ℝ (centered F : Set E) ≤ Cᗮ ⊓ span ℝ (X : Set E) :=
    le_inf ((span_centered_le_direction F).trans hdir)
      ((span_centered_le_direction F).trans (direction_le_span hFX))
  have h2 := Submodule.finrank_add_inf_finrank_orthogonal hC
  have h3 := Submodule.finrank_mono h1
  omega

/-- Two points of a fiber differ by a vector of `C⊥`. -/
theorem direction_fiber_le (C : Submodule ℝ E) (X : Finset E) (y : E) :
    direction (fiber C X y) ≤ Cᗮ := by
  rw [direction, vectorSpan_def, span_le]
  rintro _ ⟨x, hx, x', hx', rfl⟩
  have h1 := (mem_fiber_iff.1 (Finset.mem_coe.1 hx)).2
  have h2 := (mem_fiber_iff.1 (Finset.mem_coe.1 hx')).2
  simp only [vsub_eq_sub, SetLike.mem_coe]
  rw [← starProjection_apply_eq_zero_iff C, map_sub, h1, h2, sub_self]

/-- **Fibers (Step 4).** A centered fiber over `C ≤ ⟨X⟩` spans at most `dim ⟨X⟩ − dim C`
dimensions. -/
theorem finrank_span_centered_fiber_add_le {C : Submodule ℝ E} {X : Finset E}
    (hC : C ≤ span ℝ (X : Set E)) (y : E) :
    Module.finrank ℝ (span ℝ (centered (fiber C X y) : Set E)) + Module.finrank ℝ C ≤
      Module.finrank ℝ (span ℝ (X : Set E)) :=
  finrank_span_centered_add_le (fiber_subset C X y) hC (direction_fiber_le C X y)

/-- **Fibers (Step 4).** For a nonzero `C ≤ ⟨X⟩`, centered fibers have smaller dimension. -/
theorem finrank_span_centered_fiber_lt {C : Submodule ℝ E} {X : Finset E}
    (hC : C ≤ span ℝ (X : Set E)) (hC0 : C ≠ ⊥) (y : E) :
    Module.finrank ℝ (span ℝ (centered (fiber C X y) : Set E)) <
      Module.finrank ℝ (span ℝ (X : Set E)) := by
  have h := finrank_span_centered_fiber_add_le hC y
  have hpos : 0 < Module.finrank ℝ C := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    exact hC0
  omega

omit [FiniteDimensional ℝ E] in
/-- Two points of an exact level of `z` differ by a vector orthogonal to `z`. -/
theorem direction_level_le (X : Finset E) {ρ : ℝ} (hρ : ρ ≠ 0) (a : ℝ) (z : E) :
    direction (level X ρ a z) ≤ (ℝ ∙ z)ᗮ := by
  rw [direction, vectorSpan_def, span_le]
  rintro _ ⟨x, hx, x', hx', rfl⟩
  have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx')).2
  simp only [vsub_eq_sub, SetLike.mem_coe]
  rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_right, sub_eq_zero]
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  have h3 : corr ρ z x = corr ρ z x' := h1.trans h2.symm
  unfold corr at h3
  exact (div_left_inj₀ hρ2).1 h3

omit [FiniteDimensional ℝ E] in
/-- **Levels (Step 5).** A centered exact level of a pivot `z ∈ X` has smaller dimension. -/
theorem finrank_span_centered_level_lt {X : Finset E} {ρ : ℝ} (h : IsShellConfig X ρ)
    {z : E} (hz : z ∈ X) (a : ℝ) :
    Module.finrank ℝ (span ℝ (centered (level X ρ a z) : Set E)) <
      Module.finrank ℝ (span ℝ (X : Set E)) := by
  have hz0 : z ≠ 0 := by
    intro h0
    have := h.norm_eq z hz
    rw [h0, norm_zero] at this
    exact h.radius_pos.ne this
  have hC : (ℝ ∙ z) ≤ span ℝ (X : Set E) :=
    (span_singleton_le_iff_mem _ _).2 (subset_span (Finset.mem_coe.2 hz))
  have hle := finrank_span_centered_add_le (level_subset X ρ a z) hC
    (direction_level_le X h.radius_pos.ne' a z)
  rw [finrank_span_singleton hz0] at hle
  omega

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Centering does not change the number of points. -/
theorem card_centered (F : Finset E) : (centered F).card = F.card :=
  Finset.card_map _

end SingleExponentialLIP
