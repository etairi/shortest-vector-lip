import Mathlib

/-!
# Isometries of finite point sets

For finite sets `P, P'` of a real inner product space, the paper's transporter (§2)

`Iso(P, P') = {u : V_P → V_{P'} isometric : u P = P'}`

consists of the linear isometries between the spans that carry `P` onto `P'`
(`SingleExponentialLIP.pointIso`). The paper works with rational spans; a rational isometry of
spans extends uniquely to the real spans and conversely restricts, since each is determined by
the images of the spanning points, so the real formulation describes the same transporter.

Such an isometry is determined by the bijection it induces on the points, and that bijection
preserves all inner products. Conversely every inner-product-preserving bijection extends to an
isometry of the spans (`SingleExponentialLIP.GramIso.exists_extension`). This is the step
"a color-preserving bijection `b : X → X'` extends uniquely by `Σ c_x x ↦ Σ c_x b(x)`" in Step 1
of `Shell_D` (§3.3): equality of the two Gram matrices gives equality of squared norms for every
coefficient vector.

## Main definitions

* `SingleExponentialLIP.GramIso`: inner-product-preserving bijections `P ≃ P'`.
* `SingleExponentialLIP.pointIso`: the transporter `Iso(P, P')` of linear isometries of spans.

## Main results

* `SingleExponentialLIP.GramIso.exists_extension`: a Gram-preserving bijection extends to a
  linear isometry of the spans.
* `SingleExponentialLIP.ext_of_eqOn`: a linear map on the span of `P` is determined by its
  values on `P`.
* `SingleExponentialLIP.pointIso_nonempty_iff`: the transporter is nonempty exactly when some
  Gram-preserving bijection exists.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product-preserving bijections between finite sets: the combinatorial form of the
transporter. -/
def GramIso (P P' : Finset E) : Set (P ≃ P') :=
  {σ | ∀ x y : P, ⟪(σ x : E), (σ y : E)⟫ = ⟪(x : E), (y : E)⟫}

/-- The transporter `Iso(P, P')` of §2: linear isometries between the real spans of `P` and
`P'` that carry `P` onto `P'`. -/
def pointIso (P P' : Finset E) :
    Set (span ℝ (P : Set E) ≃ₗᵢ[ℝ] span ℝ (P' : Set E)) :=
  {u | ∀ (x : E) (hx : x ∈ span ℝ (P : Set E)), x ∈ P ↔ (u ⟨x, hx⟩ : E) ∈ P'}

/-- A point of `P` as an element of the span of `P`. -/
def toSpan (P : Finset E) (x : P) : span ℝ (P : Set E) :=
  ⟨x, subset_span x.2⟩

@[simp] theorem coe_toSpan (P : Finset E) (x : P) : (toSpan P x : E) = x := rfl

/-- The points of `P` span the span of `P`, viewed as a space of its own. -/
theorem span_range_toSpan (P : Finset E) :
    span ℝ (Set.range (toSpan P)) = ⊤ := by
  have h : Set.range (toSpan P) = ((↑) : span ℝ (P : Set E) → E) ⁻¹' (P : Set E) := by
    ext ⟨x, hx⟩
    simp only [Set.mem_range, Set.mem_preimage, Finset.mem_coe]
    constructor
    · rintro ⟨y, hy⟩
      have : (y : E) = x := congrArg Subtype.val hy
      exact this ▸ y.2
    · intro hxP
      exact ⟨⟨x, hxP⟩, rfl⟩
  rw [h]
  exact span_span_coe_preimage

/-- A linear map on the span of `P` is determined by its values on the points of `P`. -/
theorem ext_of_eqOn {M : Type*} [AddCommGroup M] [Module ℝ M] (P : Finset E)
    {f g : span ℝ (P : Set E) →ₗ[ℝ] M} (h : ∀ x : P, f (toSpan P x) = g (toSpan P x)) :
    f = g := by
  apply LinearMap.ext_on_range (span_range_toSpan P)
  exact h

/-- Inner products of finite linear combinations of points are determined by the Gram matrix. -/
private theorem inner_linearCombination {ι : Type*} [Fintype ι] (v w : ι → E)
    (hvw : ∀ i j, ⟪w i, w j⟫ = ⟪v i, v j⟫) (c d : ι → ℝ) :
    ⟪Fintype.linearCombination ℝ w c, Fintype.linearCombination ℝ w d⟫ =
      ⟪Fintype.linearCombination ℝ v c, Fintype.linearCombination ℝ v d⟫ := by
  simp only [Fintype.linearCombination_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, hvw]

/-- **Extension of a Gram-preserving bijection** (§3.3, Step 1). An inner-product-preserving
bijection `σ : P ≃ P'` extends to a linear isometry of the spans sending each point `x` to
`σ x`. -/
theorem GramIso.exists_extension {P P' : Finset E} {σ : P ≃ P'} (hσ : σ ∈ GramIso P P') :
    ∃ u : span ℝ (P : Set E) ≃ₗᵢ[ℝ] span ℝ (P' : Set E),
      ∀ x : P, (u (toSpan P x) : E) = σ x := by
  classical
  let v : P → E := fun x => (x : E)
  let v' : P → E := fun x => (σ x : E)
  let L := Fintype.linearCombination ℝ v
  let L' := Fintype.linearCombination ℝ v'
  have hinner : ∀ c d, ⟪L' c, L' d⟫ = ⟪L c, L d⟫ :=
    inner_linearCombination v v' (fun i j => hσ i j)
  have hrange : Set.range v = (P : Set E) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, v]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hrange' : Set.range v' = (P' : Set E) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, v']
    refine ⟨fun ⟨y, hy⟩ => hy ▸ (σ y).2, fun hx => ⟨σ.symm ⟨x, hx⟩, by simp⟩⟩
  have hmem : ∀ c, L c ∈ span ℝ (P : Set E) := fun c => by
    rw [← hrange, ← Fintype.range_linearCombination]
    exact LinearMap.mem_range_self L c
  have hmem' : ∀ c, L' c ∈ span ℝ (P' : Set E) := fun c => by
    rw [← hrange', ← Fintype.range_linearCombination]
    exact LinearMap.mem_range_self L' c
  let L₀ : (P → ℝ) →ₗ[ℝ] span ℝ (P : Set E) := L.codRestrict _ hmem
  let L₀' : (P → ℝ) →ₗ[ℝ] span ℝ (P' : Set E) := L'.codRestrict _ hmem'
  have hsurj : Function.Surjective L₀ := by
    rintro ⟨y, hy⟩
    rw [← hrange, ← Fintype.range_linearCombination] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨c, rfl⟩
  have hsurj' : Function.Surjective L₀' := by
    rintro ⟨y, hy⟩
    rw [← hrange', ← Fintype.range_linearCombination] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨c, rfl⟩
  have hker : LinearMap.ker L₀ ≤ LinearMap.ker L₀' := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have h0 : L c = 0 := congrArg Subtype.val hc
    have h1 : ⟪L' c, L' c⟫ = 0 := by rw [hinner, h0, inner_zero_left]
    exact Subtype.ext (inner_self_eq_zero.mp h1)
  let f : span ℝ (P : Set E) →ₗ[ℝ] span ℝ (P' : Set E) :=
    ((LinearMap.ker L₀).liftQ L₀' hker).comp
      (L₀.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hf : ∀ c, f (L₀ c) = L₀' c := by
    intro c
    have : (L₀.quotKerEquivOfSurjective hsurj).symm (L₀ c) =
        Submodule.Quotient.mk (p := LinearMap.ker L₀) c := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, this, Submodule.liftQ_apply]
  have hfinner : ∀ y z, ⟪f y, f z⟫ = ⟪y, z⟫ := by
    intro y z
    obtain ⟨c, rfl⟩ := hsurj y
    obtain ⟨d, rfl⟩ := hsurj z
    rw [hf, hf, Submodule.coe_inner, Submodule.coe_inner]
    exact hinner c d
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 : ⟪y, y⟫ = 0 := by rw [← hfinner, hy, inner_zero_left]
    exact inner_self_eq_zero.mp h1
  have hsurjf : Function.Surjective f := by
    intro y'
    obtain ⟨c, rfl⟩ := hsurj' y'
    exact ⟨L₀ c, hf c⟩
  let e : span ℝ (P : Set E) ≃ₗ[ℝ] span ℝ (P' : Set E) :=
    LinearEquiv.ofBijective f ⟨hinj, hsurjf⟩
  refine ⟨e.isometryOfInner hfinner, fun x => ?_⟩
  have hx : toSpan P x = L₀ (Pi.single x 1) := by
    apply Subtype.ext
    simp only [toSpan, L₀, LinearMap.codRestrict_apply, L, Fintype.linearCombination_apply_single,
      one_smul, v]
  have hx' : ((L₀' (Pi.single x 1)) : E) = σ x := by
    simp only [L₀', LinearMap.codRestrict_apply, L', Fintype.linearCombination_apply_single,
      one_smul, v']
  change ((f (toSpan P x)) : E) = σ x
  rw [hx, hf, hx']

/-- The extension of a Gram-preserving bijection lies in the transporter. -/
theorem GramIso.extension_mem_pointIso {P P' : Finset E} {σ : P ≃ P'}
    {u : span ℝ (P : Set E) ≃ₗᵢ[ℝ] span ℝ (P' : Set E)}
    (hu : ∀ x : P, (u (toSpan P x) : E) = σ x) : u ∈ pointIso P P' := by
  intro x hx
  constructor
  · intro hxP
    have := hu ⟨x, hxP⟩
    simp only [toSpan] at this
    rw [this]
    exact (σ ⟨x, hxP⟩).2
  · intro hux
    obtain ⟨y, hy⟩ := σ.surjective ⟨_, hux⟩
    have h1 : (u (toSpan P y) : E) = u ⟨x, hx⟩ := by rw [hu y, hy]
    have h2 : toSpan P y = ⟨x, hx⟩ := u.injective (Subtype.ext h1)
    have h3 : (y : E) = x := congrArg Subtype.val h2
    exact h3 ▸ y.2

/-- An element of the transporter maps points of `P` to points of `P'`. -/
theorem pointIso.apply_mem {P P' : Finset E} {u : span ℝ (P : Set E) ≃ₗᵢ[ℝ] span ℝ (P' : Set E)}
    (hu : u ∈ pointIso P P') (x : P) : (u (toSpan P x) : E) ∈ P' :=
  (hu x (subset_span x.2)).1 x.2

/-- The bijection of points induced by an element of the transporter. -/
noncomputable def pointIso.toEquiv {P P' : Finset E}
    {u : span ℝ (P : Set E) ≃ₗᵢ[ℝ] span ℝ (P' : Set E)} (hu : u ∈ pointIso P P') : P ≃ P' where
  toFun x := ⟨u (toSpan P x), pointIso.apply_mem hu x⟩
  invFun y := by
    refine ⟨u.symm (toSpan P' y), ?_⟩
    exact (hu _ (u.symm (toSpan P' y)).2).2 (by simp [toSpan])
  left_inv x := by
    apply Subtype.ext
    simp [toSpan]
  right_inv y := by
    apply Subtype.ext
    simp [toSpan]

@[simp] theorem pointIso.toEquiv_apply {P P' : Finset E}
    {u : span ℝ (P : Set E) ≃ₗᵢ[ℝ] span ℝ (P' : Set E)} (hu : u ∈ pointIso P P') (x : P) :
    (pointIso.toEquiv hu x : E) = u (toSpan P x) := rfl

/-- The bijection induced by an element of the transporter preserves inner products. -/
theorem pointIso.toEquiv_mem_gramIso {P P' : Finset E}
    {u : span ℝ (P : Set E) ≃ₗᵢ[ℝ] span ℝ (P' : Set E)} (hu : u ∈ pointIso P P') :
    pointIso.toEquiv hu ∈ GramIso P P' := by
  intro x y
  simp only [pointIso.toEquiv_apply]
  rw [← Submodule.coe_inner, LinearIsometryEquiv.inner_map_map, Submodule.coe_inner]
  rfl

/-- The transporter is nonempty exactly when a Gram-preserving bijection exists. -/
theorem pointIso_nonempty_iff (P P' : Finset E) :
    (pointIso P P').Nonempty ↔ (GramIso P P').Nonempty := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨pointIso.toEquiv hu, pointIso.toEquiv_mem_gramIso hu⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨u, hu⟩ := GramIso.exists_extension hσ
    exact ⟨u, GramIso.extension_mem_pointIso hu⟩

/-- Two elements of the transporter inducing the same bijection of points are equal. -/
theorem pointIso.ext_of_toEquiv {P P' : Finset E}
    {u u' : span ℝ (P : Set E) ≃ₗᵢ[ℝ] span ℝ (P' : Set E)} (hu : u ∈ pointIso P P')
    (hu' : u' ∈ pointIso P P') (h : pointIso.toEquiv hu = pointIso.toEquiv hu') : u = u' := by
  have hlin : u.toLinearEquiv.toLinearMap = u'.toLinearEquiv.toLinearMap := by
    apply ext_of_eqOn P
    intro x
    have := congrArg (fun σ : P ≃ P' => ((σ x : P') : E)) h
    simp only [pointIso.toEquiv_apply] at this
    exact Subtype.ext this
  apply LinearIsometryEquiv.ext
  intro y
  exact LinearMap.congr_fun hlin y

end SingleExponentialLIP
