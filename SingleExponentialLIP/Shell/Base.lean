import SingleExponentialLIP.Shell.Stars

/-!
# Base cases and rejections (Step 1 of `Shell_D`) and the centered recursion `R_D`

Step 1 of `Shell_D` rejects unequal cardinalities, dimensions, squared radii and thresholds, and
in small windows returns the *Gram-graph transporter*: the bijections of the points preserving
all inner products, each extended linearly. This module proves the corresponding facts for the
transporter `Iso(X, X') = pointTransporter X X'`:

* the transporter corresponds exactly to the Gram-preserving bijections
  (`pointTransporter_nonempty_iff_gramIso`, `exists_mem_pointTransporter_of_gramIso`);
* isometric configurations have equal cardinality and dimension
  (`card_eq_of_mem_pointTransporter`, `finrank_eq_of_mem_pointTransporter`);
* `R_D` (§3, before §3.1): for configurations on spheres about the origin, the transporter is
  empty if the center norms differ, and otherwise its nonemptiness is that of the transporter of
  the centered sets (`norm_center_eq_of_mem_pointTransporter`,
  `pointTransporter_nonempty_iff_centered`). Lemma 4 gives the bijection of transporters.
-/

noncomputable section

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

variable {X X' : Finset E}

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The bijection of points induced by an element of the transporter. -/
theorem exists_gramIso_of_mem_pointTransporter
    {u : SubIso (span ℝ (X : Set E)) (span ℝ (X' : Set E))} (hu : u ∈ pointTransporter X X') :
    ∃ σ ∈ GramIso X X', ∀ x : X, (σ x : E) = u x := by
  let f : X → X' := fun x => ⟨u x, mem_of_mem_pointTransporter hu x.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (injOn_of_pointTransporter x.2 y.2 (congrArg Subtype.val hxy))
    · intro y
      obtain ⟨x, hx, hxy⟩ := exists_preimage_of_mem_pointTransporter hu y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  refine ⟨Equiv.ofBijective f hf, fun x y => ?_, fun x => rfl⟩
  exact inner_map_of_mem_pointTransporter x.2 y.2

omit [DecidableEq E] in
/-- A Gram-preserving bijection of the points is induced by an element of the transporter: the
Gram-graph transporter of Step 1 computes `Iso(X, X')`. -/
theorem exists_mem_pointTransporter_of_gramIso {σ : X ≃ X'} (hσ : σ ∈ GramIso X X') :
    ∃ u ∈ pointTransporter X X', ∀ x : X, u x = σ x := by
  obtain ⟨e, he⟩ := GramIso.exists_extension hσ
  refine ⟨SubIso.ofLinearIsometryEquiv e, ?_, fun x => ?_⟩
  · change _ '' _ = _
    ext y
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [SubIso.ofLinearIsometryEquiv_apply_of_mem e (subset_span hx)]
      have := he ⟨x, hx⟩
      simp only [toSpan] at this
      rw [this]
      exact (σ ⟨x, hx⟩).2
    · intro hy
      obtain ⟨x, hxy⟩ := σ.surjective ⟨y, hy⟩
      refine ⟨x, x.2, ?_⟩
      rw [SubIso.ofLinearIsometryEquiv_apply_of_mem e (subset_span x.2)]
      have := he x
      simp only [toSpan] at this
      rw [this, hxy]
  · rw [SubIso.ofLinearIsometryEquiv_apply_of_mem e (subset_span x.2)]
    exact he x

omit [DecidableEq E] in
theorem pointTransporter_nonempty_iff_gramIso :
    (pointTransporter X X').Nonempty ↔ (GramIso X X').Nonempty := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨σ, hσ, -⟩ := exists_gramIso_of_mem_pointTransporter hu
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨u, hu, -⟩ := exists_mem_pointTransporter_of_gramIso hσ
    exact ⟨u, hu⟩

omit [FiniteDimensional ℝ E] in
/-- Step 1: isometric configurations have the same cardinality. -/
theorem card_eq_of_mem_pointTransporter
    {u : SubIso (span ℝ (X : Set E)) (span ℝ (X' : Set E))} (hu : u ∈ pointTransporter X X') :
    X'.card = X.card := by
  rw [← image_eq_of_mem_pointTransporter hu, Finset.card_image_of_injOn injOn_of_pointTransporter]

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Step 1: isometric configurations span spaces of the same dimension. -/
theorem finrank_eq_of_mem_pointTransporter
    (u : SubIso (span ℝ (X : Set E)) (span ℝ (X' : Set E))) :
    Module.finrank ℝ (span ℝ (X' : Set E)) = Module.finrank ℝ (span ℝ (X : Set E)) :=
  u.toLinearEquiv.finrank_eq.symm

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- `R_D`: isometric configurations have centers of equal norm (Lemma 4). -/
theorem norm_center_eq_of_mem_pointTransporter
    {u : SubIso (span ℝ (X : Set E)) (span ℝ (X' : Set E))} (hu : u ∈ pointTransporter X X') :
    ‖center X‖ = ‖center X'‖ := by
  obtain ⟨σ, hσ, -⟩ := exists_gramIso_of_mem_pointTransporter hu
  exact norm_center_eq_of_gramIso hσ

omit [DecidableEq E] in
/-- `R_D` (Lemma 4): for equal center norms, `X` and `X'` are isometric exactly when the centered
sets `X − o_X` and `X' − o_{X'}` are. -/
theorem pointTransporter_nonempty_iff_centered (hn : ‖center X‖ = ‖center X'‖) :
    (pointTransporter X X').Nonempty ↔
      (pointTransporter (centered X) (centered X')).Nonempty := by
  rw [pointTransporter_nonempty_iff_gramIso, pointTransporter_nonempty_iff_gramIso]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨centeredMap σ, (centeredMap_mem_gramIso_iff hn σ).2 hσ⟩
  · rintro ⟨τ, hτ⟩
    obtain ⟨σ, rfl⟩ := exists_centeredMap_eq τ
    exact ⟨σ, (centeredMap_mem_gramIso_iff hn σ).1 hτ⟩

end SingleExponentialLIP
