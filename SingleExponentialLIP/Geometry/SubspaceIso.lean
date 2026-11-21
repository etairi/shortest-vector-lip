import Mathlib

/-!
# Isometries between subspaces

The paper's transporters (§2) consist of isometries between the spans of finite sets or
lattices, combined by restriction, composition and orthogonal sums (`C ⊕ T` in Lemma 3 and in
Eqs. (13), (17)). To keep these operations free of dependent types, an isometry of a subspace `V`
onto a subspace `V'` of a finite-dimensional real inner product space `E` is represented by the
linear map of `E` that agrees with it on `V` and vanishes on `Vᗮ` (a partial isometry with
initial space `V` and final space `V'`): `SingleExponentialLIP.SubIso V V'`. It is determined by
its values on `V` (`SubIso.ext`), and it corresponds exactly to a linear isometry equivalence
`V ≃ₗᵢ[ℝ] V'` (`SubIso.toLinearIsometryEquiv`, `SubIso.ofLinearIsometryEquiv`).

## Main definitions

* `SingleExponentialLIP.SubIso`: isometries between subspaces.
* `SubIso.refl`, `SubIso.trans`, `SubIso.symm`: identity, composition and inverse.
* `SubIso.restrict`: restriction to a subspace `W ≤ V`, onto a given image `W'`.
* `SubIso.orthSum`: orthogonal sum of isometries of orthogonal subspaces.
* `SubIso.congr`: transport along equalities of subspaces.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An isometry of the subspace `V` onto the subspace `V'`, represented by the linear map of the
whole space that agrees with it on `V` and vanishes on `Vᗮ`. -/
structure SubIso (V V' : Submodule ℝ E) where
  /-- The underlying linear map of the ambient space. -/
  toLinearMap : E →ₗ[ℝ] E
  map_mem' : ∀ x ∈ V, toLinearMap x ∈ V'
  inner_map' : ∀ x ∈ V, ∀ y ∈ V, ⟪toLinearMap x, toLinearMap y⟫ = ⟪x, y⟫
  surj' : ∀ y ∈ V', ∃ x ∈ V, toLinearMap x = y
  vanish' : ∀ x ∈ Vᗮ, toLinearMap x = 0

namespace SubIso

variable {V V' V'' W W' : Submodule ℝ E}

instance : FunLike (SubIso V V') E E where
  coe f := f.toLinearMap
  coe_injective f g h := by
    have hfg : f.toLinearMap = g.toLinearMap := LinearMap.coe_injective h
    cases f
    cases g
    congr

@[simp] theorem coe_toLinearMap (f : SubIso V V') : ⇑f.toLinearMap = f := rfl

theorem map_mem (f : SubIso V V') {x : E} (hx : x ∈ V) : f x ∈ V' := f.map_mem' x hx

theorem inner_map (f : SubIso V V') {x y : E} (hx : x ∈ V) (hy : y ∈ V) :
    ⟪f x, f y⟫ = ⟪x, y⟫ := f.inner_map' x hx y hy

theorem norm_map (f : SubIso V V') {x : E} (hx : x ∈ V) : ‖f x‖ = ‖x‖ := by
  have h := f.inner_map hx hx
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem surj (f : SubIso V V') {y : E} (hy : y ∈ V') : ∃ x ∈ V, f x = y := f.surj' y hy

theorem vanish (f : SubIso V V') {x : E} (hx : x ∈ Vᗮ) : f x = 0 := f.vanish' x hx

@[simp] theorem map_add (f : SubIso V V') (x y : E) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y

@[simp] theorem map_sub (f : SubIso V V') (x y : E) : f (x - y) = f x - f y :=
  f.toLinearMap.map_sub x y

@[simp] theorem map_smul (f : SubIso V V') (c : ℝ) (x : E) : f (c • x) = c • f x :=
  f.toLinearMap.map_smul c x

@[simp] theorem map_zero (f : SubIso V V') : f 0 = 0 := f.toLinearMap.map_zero

@[simp] theorem map_neg (f : SubIso V V') (x : E) : f (-x) = -f x := f.toLinearMap.map_neg x

variable [FiniteDimensional ℝ E]

/-- The value at `x` only depends on the orthogonal projection of `x` onto `V`. -/
theorem apply_starProjection (f : SubIso V V') (x : E) : f (V.starProjection x) = f x := by
  have h : x - V.starProjection x ∈ Vᗮ := sub_starProjection_mem_orthogonal x
  have := f.vanish h
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

omit [FiniteDimensional ℝ E] in
theorem injOn (f : SubIso V V') : Set.InjOn f V := by
  intro x hx y hy hxy
  have h : ‖f (x - y)‖ = ‖x - y‖ := f.norm_map (V.sub_mem hx hy)
  rw [map_sub, hxy, sub_self, norm_zero] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 h.symm)

/-- An isometry of subspaces is determined by its values on its domain. -/
theorem ext {f g : SubIso V V'} (h : ∀ x ∈ V, f x = g x) : f = g := by
  apply DFunLike.coe_injective
  funext x
  rw [← f.apply_starProjection, ← g.apply_starProjection]
  exact h _ (starProjection_apply_mem V x)

omit [FiniteDimensional ℝ E] in
/-- The image of the domain is the target. -/
theorem image_eq (f : SubIso V V') : f '' V = V' := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact f.map_mem hx
  · intro hy
    obtain ⟨x, hx, rfl⟩ := f.surj hy
    exact ⟨x, hx, rfl⟩

/-! ### Identity, composition and inverse -/

/-- The identity of `V`: the orthogonal projection onto `V`. -/
noncomputable def refl (V : Submodule ℝ E) : SubIso V V where
  toLinearMap := (V.starProjection : E →L[ℝ] E)
  map_mem' x _ := starProjection_apply_mem V x
  inner_map' x hx y hy := by
    simp only [ContinuousLinearMap.coe_coe, starProjection_eq_self_iff.2 hx,
      starProjection_eq_self_iff.2 hy]
  surj' y hy := ⟨y, hy, starProjection_eq_self_iff.2 hy⟩
  vanish' x hx := (starProjection_apply_eq_zero_iff V).2 hx

theorem refl_apply_of_mem {x : E} (hx : x ∈ V) : refl V x = x :=
  starProjection_eq_self_iff.2 hx

/-- Composition of isometries of subspaces. -/
def trans (f : SubIso V V') (g : SubIso V' V'') : SubIso V V'' where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  map_mem' x hx := g.map_mem (f.map_mem hx)
  inner_map' x hx y hy := by
    simp only [LinearMap.coe_comp, Function.comp_apply, coe_toLinearMap]
    rw [g.inner_map (f.map_mem hx) (f.map_mem hy), f.inner_map hx hy]
  surj' z hz := by
    obtain ⟨y, hy, rfl⟩ := g.surj hz
    obtain ⟨x, hx, rfl⟩ := f.surj hy
    exact ⟨x, hx, rfl⟩
  vanish' x hx := by
    simp only [LinearMap.coe_comp, Function.comp_apply, coe_toLinearMap, f.vanish hx, map_zero]

omit [FiniteDimensional ℝ E] in
@[simp] theorem trans_apply (f : SubIso V V') (g : SubIso V' V'') (x : E) :
    f.trans g x = g (f x) := rfl

/-- The restriction of `f` as a linear map of subtypes `V → V'`. -/
def restrictLinear (f : SubIso V V') : V →ₗ[ℝ] V' :=
  f.toLinearMap.restrict fun _ hx => f.map_mem hx

omit [FiniteDimensional ℝ E] in
theorem restrictLinear_bijective (f : SubIso V V') : Function.Bijective f.restrictLinear := by
  constructor
  · intro x y hxy
    exact Subtype.ext (f.injOn x.2 y.2 (congrArg Subtype.val hxy))
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := f.surj hy
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The linear equivalence of subtypes `V ≃ V'` induced by `f`. -/
noncomputable def toLinearEquiv (f : SubIso V V') : V ≃ₗ[ℝ] V' :=
  LinearEquiv.ofBijective _ f.restrictLinear_bijective

omit [FiniteDimensional ℝ E] in
@[simp] theorem coe_toLinearEquiv_apply (f : SubIso V V') (x : V) :
    (f.toLinearEquiv x : E) = f x := rfl

/-- The linear isometry equivalence of subtypes `V ≃ₗᵢ V'` induced by `f`. -/
noncomputable def toLinearIsometryEquiv (f : SubIso V V') : V ≃ₗᵢ[ℝ] V' :=
  f.toLinearEquiv.isometryOfInner fun x y => by
    rw [Submodule.coe_inner, Submodule.coe_inner]
    exact f.inner_map x.2 y.2

omit [FiniteDimensional ℝ E] in
@[simp] theorem coe_toLinearIsometryEquiv_apply (f : SubIso V V') (x : V) :
    (f.toLinearIsometryEquiv x : E) = f x := rfl

/-- The isometry of subspaces given by a linear isometry equivalence of subtypes. -/
noncomputable def ofLinearIsometryEquiv (e : V ≃ₗᵢ[ℝ] V') : SubIso V V' where
  toLinearMap := V'.subtype ∘ₗ e.toLinearEquiv.toLinearMap ∘ₗ
    (V.orthogonalProjectionOnto : E →L[ℝ] V).toLinearMap
  map_mem' x _ := by simp
  inner_map' x hx y hy := by
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    rw [← Submodule.coe_inner, LinearIsometryEquiv.inner_map_map, Submodule.coe_inner,
      orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩,
      orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy⟩]
  surj' y hy := by
    refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).2, ?_⟩
    simp
  vanish' x hx := by
    simp [orthogonalProjectionOnto_eq_zero_iff.2 hx]

@[simp] theorem ofLinearIsometryEquiv_apply_of_mem (e : V ≃ₗᵢ[ℝ] V') {x : E} (hx : x ∈ V) :
    ofLinearIsometryEquiv e x = e ⟨x, hx⟩ := by
  change (e (V.orthogonalProjectionOnto x) : E) = e ⟨x, hx⟩
  rw [orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩]

/-- The inverse of an isometry of subspaces. -/
noncomputable def symm (f : SubIso V V') : SubIso V' V :=
  ofLinearIsometryEquiv f.toLinearIsometryEquiv.symm

theorem symm_apply_apply (f : SubIso V V') {x : E} (hx : x ∈ V) : f.symm (f x) = x := by
  rw [symm, ofLinearIsometryEquiv_apply_of_mem _ (f.map_mem hx)]
  have : (⟨f x, f.map_mem hx⟩ : V') = f.toLinearIsometryEquiv ⟨x, hx⟩ := rfl
  rw [this, LinearIsometryEquiv.symm_apply_apply]

theorem apply_symm_apply (f : SubIso V V') {y : E} (hy : y ∈ V') : f (f.symm y) = y := by
  rw [symm, ofLinearIsometryEquiv_apply_of_mem _ hy]
  rw [← coe_toLinearIsometryEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

theorem symm_map_mem (f : SubIso V V') {y : E} (hy : y ∈ V') : f.symm y ∈ V :=
  f.symm.map_mem hy

/-! ### Restriction, transport and orthogonal sums -/

/-- The restriction of `f` to a subspace `W ≤ V`, onto its image `W'`. -/
noncomputable def restrict (f : SubIso V V') {W W' : Submodule ℝ E} (hW : W ≤ V)
    (hW' : W.map f.toLinearMap = W') : SubIso W W' where
  toLinearMap := f.toLinearMap ∘ₗ (W.starProjection : E →L[ℝ] E)
  map_mem' x hx := by
    rw [← hW']
    simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      starProjection_eq_self_iff.2 hx]
    exact Submodule.mem_map_of_mem hx
  inner_map' x hx y hy := by
    simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      starProjection_eq_self_iff.2 hx, starProjection_eq_self_iff.2 hy, coe_toLinearMap]
    exact f.inner_map (hW hx) (hW hy)
  surj' y hy := by
    rw [← hW'] at hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    refine ⟨x, hx, ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      starProjection_eq_self_iff.2 hx]
  vanish' x hx := by
    simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      (starProjection_apply_eq_zero_iff W).2 hx, LinearMap.map_zero]

theorem restrict_apply_of_mem (f : SubIso V V') {W W' : Submodule ℝ E} (hW : W ≤ V)
    (hW' : W.map f.toLinearMap = W') {x : E} (hx : x ∈ W) : f.restrict hW hW' x = f x := by
  change f (W.starProjection x) = f x
  rw [starProjection_eq_self_iff.2 hx]

/-- Transport of an isometry along equalities of its domain and target. -/
def congr (f : SubIso V V') (hW : V = W) (hW' : V' = W') : SubIso W W' where
  toLinearMap := f.toLinearMap
  map_mem' x hx := hW' ▸ f.map_mem (hW ▸ hx)
  inner_map' x hx y hy := f.inner_map (hW ▸ hx) (hW ▸ hy)
  surj' y hy := by
    obtain ⟨x, hx, h⟩ := f.surj (hW' ▸ hy)
    exact ⟨x, hW ▸ hx, h⟩
  vanish' x hx := f.vanish (hW ▸ hx)

omit [FiniteDimensional ℝ E] in
@[simp] theorem congr_apply (f : SubIso V V') (hW : V = W) (hW' : V' = W') (x : E) :
    f.congr hW hW' x = f x := rfl

/-- The orthogonal sum of isometries of orthogonal subspaces: the sum of the two linear maps. -/
def orthSum (f : SubIso V V') (g : SubIso W W') (hVW : V ⟂ W) (hVW' : V' ⟂ W') :
    SubIso (V ⊔ W) (V' ⊔ W') where
  toLinearMap := f.toLinearMap + g.toLinearMap
  map_mem' x hx := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    simp only [LinearMap.add_apply, coe_toLinearMap, map_add]
    rw [f.vanish (hVW.symm hb), g.vanish (hVW ha)]
    simpa using Submodule.add_mem_sup (f.map_mem ha) (g.map_mem hb)
  inner_map' x hx y hy := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
    simp only [LinearMap.add_apply, coe_toLinearMap, map_add]
    rw [f.vanish (hVW.symm hb), g.vanish (hVW ha), f.vanish (hVW.symm hd), g.vanish (hVW hc)]
    simp only [add_zero, zero_add]
    have h1 : ⟪f a, g d⟫ = 0 := hVW'.inner_eq (f.map_mem ha) (g.map_mem hd)
    have h2 : ⟪g b, f c⟫ = 0 := hVW'.symm.inner_eq (g.map_mem hb) (f.map_mem hc)
    have h3 : ⟪a, d⟫ = 0 := hVW.inner_eq ha hd
    have h4 : ⟪b, c⟫ = 0 := hVW.symm.inner_eq hb hc
    simp only [inner_add_left, inner_add_right]
    rw [f.inner_map ha hc, g.inner_map hb hd, h1, h2, h3, h4]
  surj' y hy := by
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨a, ha, rfl⟩ := f.surj ha'
    obtain ⟨b, hb, rfl⟩ := g.surj hb'
    refine ⟨a + b, Submodule.add_mem_sup ha hb, ?_⟩
    simp only [LinearMap.add_apply, coe_toLinearMap, map_add]
    rw [f.vanish (hVW.symm hb), g.vanish (hVW ha)]
    simp
  vanish' x hx := by
    rw [← Submodule.inf_orthogonal] at hx
    simp only [LinearMap.add_apply, coe_toLinearMap, f.vanish hx.1, g.vanish hx.2, add_zero]

omit [FiniteDimensional ℝ E] in
@[simp] theorem orthSum_apply (f : SubIso V V') (g : SubIso W W') (hVW : V ⟂ W)
    (hVW' : V' ⟂ W') (x : E) : f.orthSum g hVW hVW' x = f x + g x := rfl

/-! ### Carrying sets -/

/-- `f` carries the set `S` onto `S'`. -/
def Carries (f : SubIso V V') (S S' : Set E) : Prop := f '' S = S'

omit [FiniteDimensional ℝ E] in
theorem Carries.mem {f : SubIso V V'} {S S' : Set E} (h : f.Carries S S') {x : E} (hx : x ∈ S) :
    f x ∈ S' :=
  h ▸ Set.mem_image_of_mem f hx

/-! ### Splitting an isometry along an invariant subspace -/

omit [FiniteDimensional ℝ E] in
/-- If `u` maps `W ≤ V` onto `W'`, it maps `W⊥ ∩ V` onto `W'⊥ ∩ V'`. -/
theorem map_inf_orthogonal (f : SubIso V V') {W W' : Submodule ℝ E} (hWV : W ≤ V)
    (hmap : W.map f.toLinearMap = W') : (Wᗮ ⊓ V).map f.toLinearMap = W'ᗮ ⊓ V' := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_inf, coe_toLinearMap]
  constructor
  · rintro ⟨x, ⟨hxW, hxV⟩, rfl⟩
    refine ⟨?_, f.map_mem hxV⟩
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [← hmap] at hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hw
    rw [coe_toLinearMap, f.inner_map (hWV hv) hxV]
    exact (Submodule.mem_orthogonal _ _).1 hxW v hv
  · rintro ⟨hyW, hyV⟩
    obtain ⟨x, hxV, rfl⟩ := f.surj hyV
    refine ⟨x, ⟨?_, hxV⟩, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hfv : f v ∈ W' := by
      rw [← hmap]
      exact Submodule.mem_map_of_mem hv
    rw [← f.inner_map (hWV hv) hxV]
    exact (Submodule.mem_orthogonal _ _).1 hyW _ hfv

/-- For `W ≤ V`, the projections onto `W` and onto `W⊥ ∩ V` add up to the projection onto `V`. -/
theorem starProjection_add_starProjection_inf (V W : Submodule ℝ E) (hWV : W ≤ V) (x : E) :
    W.starProjection x + (Wᗮ ⊓ V).starProjection x = V.starProjection x := by
  symm
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · exact V.add_mem (hWV (starProjection_apply_mem W x))
      (inf_le_right (a := Wᗮ) (starProjection_apply_mem (Wᗮ ⊓ V) x))
  · intro v hv
    -- decompose `v = π_W v + (v - π_W v)` with the second part in `W⊥ ∩ V`
    have hv1 : W.starProjection v ∈ W := starProjection_apply_mem W v
    have hv2 : v - W.starProjection v ∈ Wᗮ ⊓ V :=
      ⟨sub_starProjection_mem_orthogonal v, V.sub_mem hv (hWV hv1)⟩
    have hsplit : v = W.starProjection v + (v - W.starProjection v) := by abel
    have hA : ⟪x - (W.starProjection x + (Wᗮ ⊓ V).starProjection x), W.starProjection v⟫ = 0 := by
      have e : x - (W.starProjection x + (Wᗮ ⊓ V).starProjection x) =
          (x - W.starProjection x) - (Wᗮ ⊓ V).starProjection x := by abel
      rw [e, inner_sub_left, starProjection_inner_eq_zero x _ hv1,
        (Submodule.mem_orthogonal' _ _).1 (inf_le_left (b := V)
          (starProjection_apply_mem (Wᗮ ⊓ V) x)) _ hv1, sub_zero]
    have hB : ⟪x - (W.starProjection x + (Wᗮ ⊓ V).starProjection x),
        v - W.starProjection v⟫ = 0 := by
      have e : x - (W.starProjection x + (Wᗮ ⊓ V).starProjection x) =
          (x - (Wᗮ ⊓ V).starProjection x) - W.starProjection x := by abel
      rw [e, inner_sub_left, starProjection_inner_eq_zero x _ hv2]
      have : ⟪W.starProjection x, v - W.starProjection v⟫ = 0 :=
        (Submodule.mem_orthogonal _ _).1 hv2.1 _ (starProjection_apply_mem W x)
      rw [this, sub_zero]
    rw [hsplit, inner_add_right, hA, hB, add_zero]

/-- **Splitting.** If `u : V → V'` maps `W ≤ V` onto `W'`, then `u` is the sum of its
restrictions to `W` and to `W⊥ ∩ V`. -/
theorem apply_eq_restrict_add_restrict (f : SubIso V V') {W W' : Submodule ℝ E} (hWV : W ≤ V)
    (hmap : W.map f.toLinearMap = W') (x : E) :
    f x = f.restrict hWV hmap x +
      f.restrict (W := Wᗮ ⊓ V) inf_le_right (f.map_inf_orthogonal hWV hmap) x := by
  change f x = f (W.starProjection x) + f ((Wᗮ ⊓ V).starProjection x)
  rw [← map_add, starProjection_add_starProjection_inf V W hWV, f.apply_starProjection]

omit [FiniteDimensional ℝ E] in
/-- If `u : V → V'` maps `W ≤ V` onto `W'`, it commutes with the projections away from `W`:
`u (π_{W⊥} x) = π_{W'⊥} (u x)` for `x ∈ V`. -/
theorem apply_starProjection_orthogonal_of_map (f : SubIso V V') {W W' : Submodule ℝ E}
    [W.HasOrthogonalProjection] [W'.HasOrthogonalProjection] (hWV : W ≤ V)
    (hmap : W.map f.toLinearMap = W') {x : E} (hx : x ∈ V) :
    f (Wᗮ.starProjection x) = W'ᗮ.starProjection (f x) := by
  set a := W.starProjection x
  have ha : a ∈ W := starProjection_apply_mem W x
  have hb : Wᗮ.starProjection x = x - a := starProjection_orthogonal_val x
  have hbV : x - a ∈ V := V.sub_mem hx (hWV ha)
  have hua : f a ∈ W' := by
    rw [← hmap]
    exact Submodule.mem_map_of_mem ha
  have hub : f (x - a) ∈ W'ᗮ := by
    have hmem : x - a ∈ Wᗮ ⊓ V := ⟨by rw [← hb]; exact starProjection_apply_mem _ x, hbV⟩
    have := Submodule.mem_map_of_mem (f := f.toLinearMap) hmem
    rw [f.map_inf_orthogonal hWV hmap] at this
    exact this.1
  have hux : f x = f a + f (x - a) := by rw [← map_add, add_sub_cancel]
  rw [hb, hux, _root_.map_add, starProjection_orthogonal_apply_eq_zero hua,
    starProjection_eq_self_iff.2 hub, zero_add]

end SubIso

end SingleExponentialLIP
