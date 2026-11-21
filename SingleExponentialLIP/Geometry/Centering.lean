import SingleExponentialLIP.Geometry.PointIso

/-!
# Centering a finite set (Lemma 4)

For a nonempty finite set `P`, the paper sets `D_P = ⟨x − x₀ : x ∈ P⟩` (for any `x₀ ∈ P`) and
`o_P = (I − π_{D_P}) x₀`. Then `o_P` is the unique point of `aff P ∩ D_P^⊥`, and `⟨P − o_P⟩ = D_P`.
This module formalizes these facts (`SingleExponentialLIP.center`) and Lemma 4 (Centering a
spherical subset) in the combinatorial form of the transporter (`SingleExponentialLIP.GramIso`):

* the transporter is empty if the center norms differ (`norm_center_eq_of_gramIso`);
* for equal center norms, `x − o_P ↦ σ x − o_{P'}` is a bijection between the Gram-preserving
  bijections of the original sets and those of the centered sets (`centeredMap_mem_gramIso_iff`,
  `exists_centeredMap_eq`).

Together with `SingleExponentialLIP.GramIso.exists_extension` this gives the bijection of
transporters stated in Lemma 4.

The proof that center norms agree avoids isometries of subspaces: `o_P` is the point of
`aff P` of least norm (`norm_center_le_of_mem_affineSpan`), it is an affine combination of the
points of `P`, and the norm of a linear combination of points depends only on their Gram matrix
(`norm_sum_smul_eq_of_inner_eq`).

## Main definitions

* `SingleExponentialLIP.direction`: `D_F`, the vector span of `F`.
* `SingleExponentialLIP.center`: `o_F`, the point of `aff F` nearest the origin.
* `SingleExponentialLIP.centered`: the translate `F − o_F`.
* `SingleExponentialLIP.centeredMap`: the induced map `F − o_F ≃ F' − o_{F'}` of a bijection.

## Main results

* `SingleExponentialLIP.center_eq_of_mem`: `o_F = x − π_{D_F} x` for every `x ∈ F`.
* `SingleExponentialLIP.eq_center_of_mem`: `o_F` is the unique point of `aff F ∩ D_F^⊥`.
* `SingleExponentialLIP.inner_sub_center_sub_center`: `⟨x − o, y − o⟩ = ⟨x, y⟩ − ‖o‖²`.
* `SingleExponentialLIP.norm_center_eq_of_gramIso`, `centeredMap_mem_gramIso_iff`: Lemma 4.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

instance finiteDimensional_vectorSpan_finset (F : Finset E) :
    FiniteDimensional ℝ (vectorSpan ℝ (F : Set E)) :=
  finiteDimensional_vectorSpan_of_finite ℝ F.finite_toSet

/-- `D_F`: the span of the differences of the points of `F`. -/
abbrev direction (F : Finset E) : Submodule ℝ E := vectorSpan ℝ (F : Set E)

/-- `o_F`: the point of the affine span of `F` nearest the origin, `x₀ − π_{D_F} x₀` for a point
`x₀ ∈ F`. The empty set has center `0` by convention. -/
noncomputable def center (F : Finset E) : E :=
  if h : F.Nonempty then (h.choose : E) - (direction F).starProjection h.choose else 0

theorem center_empty : center (∅ : Finset E) = 0 := by
  simp [center]

/-- The center does not depend on the chosen base point. -/
theorem center_eq_of_mem {F : Finset E} {x : E} (hx : x ∈ F) :
    center F = x - (direction F).starProjection x := by
  have hne : F.Nonempty := ⟨x, hx⟩
  rw [center, dite_eq_left hne]
  set x₀ := hne.choose
  have hx₀ : x₀ ∈ F := hne.choose_spec
  have hdiff : x - x₀ ∈ direction F := by
    have := vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hx₀)
    rwa [vsub_eq_sub] at this
  have hproj : (direction F).starProjection (x - x₀) = x - x₀ :=
    starProjection_eq_self_iff.2 hdiff
  rw [map_sub] at hproj
  have : (direction F).starProjection x = x - x₀ + (direction F).starProjection x₀ := by
    rw [← hproj]; abel
  rw [this]
  abel

theorem center_mem_orthogonal (F : Finset E) : center F ∈ (direction F)ᗮ := by
  by_cases h : F.Nonempty
  · rw [center, dite_eq_left h]
    exact sub_starProjection_mem_orthogonal _
  · rw [center, dite_eq_right h]
    exact zero_mem _

theorem inner_center_eq_zero {F : Finset E} {v : E} (hv : v ∈ direction F) :
    ⟪v, center F⟫ = 0 :=
  (mem_orthogonal _ _).1 (center_mem_orthogonal F) v hv

theorem sub_center_mem_direction {F : Finset E} {x : E} (hx : x ∈ F) :
    x - center F ∈ direction F := by
  rw [center_eq_of_mem hx, sub_sub_cancel]
  exact starProjection_apply_mem _ x

theorem inner_center_of_mem {F : Finset E} {x : E} (hx : x ∈ F) :
    ⟪x, center F⟫ = ‖center F‖ ^ 2 := by
  have h1 := inner_center_eq_zero (sub_center_mem_direction hx)
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h1
  linarith

/-- Recentering changes inner products by the squared center norm:
`⟨x − o_F, y − o_F⟩ = ⟨x, y⟩ − ‖o_F‖²` for `x, y ∈ F`. -/
theorem inner_sub_center_sub_center {F : Finset E} {x y : E} (hx : x ∈ F) (hy : y ∈ F) :
    ⟪x - center F, y - center F⟫ = ⟪x, y⟫ - ‖center F‖ ^ 2 := by
  have h3 : ⟪center F, y⟫ = ‖center F‖ ^ 2 := by
    rw [real_inner_comm]; exact inner_center_of_mem hy
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_center_of_mem hx, h3,
    real_inner_self_eq_norm_sq]
  ring

theorem norm_sub_center_sq {F : Finset E} {x : E} (hx : x ∈ F) :
    ‖x - center F‖ ^ 2 = ‖x‖ ^ 2 - ‖center F‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_center_sub_center hx hx,
    real_inner_self_eq_norm_sq]

theorem center_mem_affineSpan {F : Finset E} (h : F.Nonempty) :
    center F ∈ affineSpan ℝ (F : Set E) := by
  obtain ⟨x, hx⟩ := h
  have hmem : x ∈ affineSpan ℝ (F : Set E) := subset_affineSpan ℝ _ (Finset.mem_coe.2 hx)
  have hdir : -(direction F).starProjection x ∈ (affineSpan ℝ (F : Set E)).direction := by
    rw [direction_affineSpan]
    exact neg_mem (starProjection_apply_mem _ x)
  have := AffineSubspace.vadd_mem_of_mem_direction hdir hmem
  rw [center_eq_of_mem hx]
  simpa [vadd_eq_add, sub_eq_neg_add] using this

theorem nonempty_of_mem_affineSpan {F : Finset E} {p : E}
    (hp : p ∈ affineSpan ℝ (F : Set E)) : F.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  rw [Finset.coe_empty, AffineSubspace.span_empty] at hp
  exact AffineSubspace.notMem_bot _ _ _ hp

/-- `o_F` is the unique point of `aff F` orthogonal to `D_F` (Lemma 4). -/
theorem eq_center_of_mem {F : Finset E} {p : E} (hp : p ∈ affineSpan ℝ (F : Set E))
    (hperp : p ∈ (direction F)ᗮ) : p = center F := by
  have hne := nonempty_of_mem_affineSpan hp
  have h1 : p - center F ∈ direction F := by
    have := AffineSubspace.vsub_mem_direction hp (center_mem_affineSpan hne)
    rwa [direction_affineSpan, vsub_eq_sub] at this
  have h2 : p - center F ∈ (direction F)ᗮ := sub_mem hperp (center_mem_orthogonal F)
  have h3 : p - center F ∈ direction F ⊓ (direction F)ᗮ := ⟨h1, h2⟩
  rw [inf_orthogonal_eq_bot, mem_bot] at h3
  exact sub_eq_zero.mp h3

/-- `o_F` has the least norm among the points of `aff F`. -/
theorem norm_center_le_of_mem_affineSpan {F : Finset E} {p : E}
    (hp : p ∈ affineSpan ℝ (F : Set E)) : ‖center F‖ ≤ ‖p‖ := by
  have hne := nonempty_of_mem_affineSpan hp
  have hd : p - center F ∈ direction F := by
    have := AffineSubspace.vsub_mem_direction hp (center_mem_affineSpan hne)
    rwa [direction_affineSpan, vsub_eq_sub] at this
  have horth : ⟪center F, p - center F⟫ = 0 := by
    rw [real_inner_comm]; exact inner_center_eq_zero hd
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (center F) (p - center F) horth
  rw [add_sub_cancel] at hpy
  nlinarith [norm_nonneg p, norm_nonneg (center F), sq_nonneg ‖p - center F‖]

/-- The center is an affine combination of the points. -/
theorem exists_weights_center {F : Finset E} (hne : F.Nonempty) :
    ∃ w : F → ℝ, ∑ x, w x = 1 ∧ center F = ∑ x, w x • (x : E) := by
  classical
  have hc := center_mem_affineSpan hne
  have hrange : (F : Set E) = Set.range (fun x : F => (x : E)) := by
    ext y
    simp
  rw [hrange, mem_affineSpan_iff_eq_affineCombination] at hc
  obtain ⟨s, w, hw, hcw⟩ := hc
  refine ⟨fun x => if x ∈ s then w x else 0, ?_, ?_⟩
  · rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hw
  · rw [hcw, Finset.affineCombination_eq_linear_combination _ _ _ hw]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The norm of a linear combination of points is determined by their Gram matrix. -/
theorem norm_sum_smul_eq_of_inner_eq {ι : Type*} (s : Finset ι) (v w : ι → E)
    (hvw : ∀ i j, ⟪w i, w j⟫ = ⟪v i, v j⟫) (c : ι → ℝ) :
    ‖∑ i ∈ s, c i • w i‖ = ‖∑ i ∈ s, c i • v i‖ := by
  have h : ⟪∑ i ∈ s, c i • w i, ∑ i ∈ s, c i • w i⟫ =
      ⟪∑ i ∈ s, c i • v i, ∑ i ∈ s, c i • v i⟫ := by
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hvw]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The inverse of a Gram-preserving bijection is Gram-preserving. -/
theorem GramIso.symm_mem {P P' : Finset E} {σ : P ≃ P'} (hσ : σ ∈ GramIso P P') :
    σ.symm ∈ GramIso P' P := by
  intro x y
  have := hσ (σ.symm x) (σ.symm y)
  simp only [Equiv.apply_symm_apply] at this
  exact this.symm

theorem norm_center_le_of_gramIso {P P' : Finset E} {σ : P ≃ P'} (hσ : σ ∈ GramIso P P')
    (hne : P.Nonempty) : ‖center P'‖ ≤ ‖center P‖ := by
  obtain ⟨w, hw1, hcw⟩ := exists_weights_center hne
  set q : E := ∑ x, w x • ((σ x : P') : E)
  have hrange : (P' : Set E) = Set.range (fun x : P => ((σ x : P') : E)) := by
    ext y
    simp only [Finset.mem_coe, Set.mem_range]
    constructor
    · intro hy
      exact ⟨σ.symm ⟨y, hy⟩, by simp⟩
    · rintro ⟨x, rfl⟩
      exact (σ x).2
  have hq : q ∈ affineSpan ℝ (P' : Set E) := by
    rw [hrange]
    have h := affineCombination_mem_affineSpan (s := Finset.univ) (w := w) hw1
      (fun x : P => ((σ x : P') : E))
    rwa [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at h
  calc ‖center P'‖ ≤ ‖q‖ := norm_center_le_of_mem_affineSpan hq
    _ = ‖∑ x, w x • (x : E)‖ := norm_sum_smul_eq_of_inner_eq _ _ _ (fun i j => hσ i j) w
    _ = ‖center P‖ := by rw [hcw]

/-- **Lemma 4, empty case.** A Gram-preserving bijection forces equal center norms; so the
transporter is empty when the center norms differ. -/
theorem norm_center_eq_of_gramIso {P P' : Finset E} {σ : P ≃ P'} (hσ : σ ∈ GramIso P P') :
    ‖center P‖ = ‖center P'‖ := by
  rcases P.eq_empty_or_nonempty with h | h
  · subst h
    have hP' : P' = ∅ := by
      rw [← Finset.card_eq_zero, ← Fintype.card_coe, ← Fintype.card_congr σ]
      simp
    rw [hP', center_empty]
  · have h' : P'.Nonempty := ⟨σ ⟨h.choose, h.choose_spec⟩, (σ _).2⟩
    exact le_antisymm (norm_center_le_of_gramIso (GramIso.symm_mem hσ) h')
      (norm_center_le_of_gramIso hσ h)

/-! ### The centered set -/

/-- The translate `F − o_F`. -/
noncomputable def centered (F : Finset E) : Finset E :=
  F.map (Equiv.subRight (center F)).toEmbedding

theorem mem_centered_iff {F : Finset E} {y : E} : y ∈ centered F ↔ y + center F ∈ F := by
  simp only [centered, Finset.mem_map_equiv, Equiv.subRight_symm_apply]

/-- The bijection `x ↦ x − o_F` from `F` onto `F − o_F`. -/
noncomputable def centerEquiv (F : Finset E) : F ≃ centered F where
  toFun x := ⟨x - center F, mem_centered_iff.2 (by simp)⟩
  invFun y := ⟨y + center F, mem_centered_iff.1 y.2⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp

@[simp] theorem coe_centerEquiv (F : Finset E) (x : F) :
    (centerEquiv F x : E) = x - center F := rfl

@[simp] theorem coe_centerEquiv_symm (F : Finset E) (y : centered F) :
    ((centerEquiv F).symm y : E) = y + center F := rfl

/-- The map `x − o_P ↦ σ x − o_{P'}` induced by a bijection `σ : P ≃ P'`. -/
noncomputable def centeredMap {P P' : Finset E} (σ : P ≃ P') : centered P ≃ centered P' :=
  (centerEquiv P).symm.trans (σ.trans (centerEquiv P'))

theorem coe_centeredMap {P P' : Finset E} (σ : P ≃ P') (y : centered P) :
    (centeredMap σ y : E) = σ ((centerEquiv P).symm y) - center P' := rfl

/-- **Lemma 4.** For equal center norms, `σ` preserves inner products exactly when the induced
map of the centered sets does. -/
theorem centeredMap_mem_gramIso_iff {P P' : Finset E} (hn : ‖center P‖ = ‖center P'‖)
    (σ : P ≃ P') : centeredMap σ ∈ GramIso (centered P) (centered P') ↔ σ ∈ GramIso P P' := by
  have key : ∀ x y : P, ⟪(centeredMap σ (centerEquiv P x) : E), centeredMap σ (centerEquiv P y)⟫ -
      ⟪(centerEquiv P x : E), centerEquiv P y⟫ = ⟪(σ x : E), σ y⟫ - ⟪(x : E), y⟫ := by
    intro x y
    simp only [coe_centeredMap, Equiv.symm_apply_apply, coe_centerEquiv]
    rw [inner_sub_center_sub_center (σ x).2 (σ y).2, inner_sub_center_sub_center x.2 y.2, hn]
    ring
  constructor
  · intro h x y
    have := key x y
    rw [h (centerEquiv P x) (centerEquiv P y), sub_self] at this
    linarith
  · intro h a b
    obtain ⟨x, rfl⟩ := (centerEquiv P).surjective a
    obtain ⟨y, rfl⟩ := (centerEquiv P).surjective b
    have := key x y
    rw [h x y, sub_self] at this
    linarith

/-- **Lemma 4, surjectivity.** Every bijection of the centered sets is induced by a bijection of
the original sets. -/
theorem exists_centeredMap_eq {P P' : Finset E} (τ : centered P ≃ centered P') :
    ∃ σ : P ≃ P', centeredMap σ = τ := by
  refine ⟨(centerEquiv P).trans (τ.trans (centerEquiv P').symm), ?_⟩
  ext y
  simp [centeredMap]

/-- Points of a spherical set have equal norm after centering:
`‖x − o_F‖² = ρ² − ‖o_F‖²`. -/
theorem norm_sq_of_mem_centered {F : Finset E} {ρ : ℝ} (hF : ∀ x ∈ F, ‖x‖ = ρ) {y : E}
    (hy : y ∈ centered F) : ‖y‖ ^ 2 = ρ ^ 2 - ‖center F‖ ^ 2 := by
  have hx := mem_centered_iff.1 hy
  have := norm_sub_center_sq hx
  rw [add_sub_cancel_right, hF _ hx] at this
  exact this

/-- Centering is a translation, so it preserves distances. -/
theorem centered_sub (F : Finset E) (y y' : E) :
    y - y' = (y + center F) - (y' + center F) := by
  abel

/-- The centered set has center `0`: the origin lies in its affine span. -/
theorem zero_mem_affineSpan_centered {F : Finset E} (hne : F.Nonempty) :
    (0 : E) ∈ affineSpan ℝ (centered F : Set E) := by
  obtain ⟨w, hw1, hcw⟩ := exists_weights_center hne
  have hrange : (centered F : Set E) =
      Set.range (fun x : F => ((centerEquiv F x : centered F) : E)) := by
    ext y
    simp only [Finset.mem_coe, Set.mem_range]
    constructor
    · intro hy
      exact ⟨(centerEquiv F).symm ⟨y, hy⟩, by simp⟩
    · rintro ⟨x, rfl⟩
      exact (centerEquiv F x).2
  rw [hrange]
  have h := affineCombination_mem_affineSpan (s := Finset.univ) (w := w) hw1
    (fun x : F => ((centerEquiv F x : centered F) : E))
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at h
  have hzero : ∑ x : F, w x • ((centerEquiv F x : centered F) : E) = 0 := by
    simp only [coe_centerEquiv, smul_sub]
    rw [Finset.sum_sub_distrib, ← hcw, ← Finset.sum_smul, hw1, one_smul, sub_self]
  rwa [hzero] at h

theorem center_centered {F : Finset E} (hne : F.Nonempty) : center (centered F) = 0 :=
  (eq_center_of_mem (zero_mem_affineSpan_centered hne) (zero_mem _)).symm

end SingleExponentialLIP
