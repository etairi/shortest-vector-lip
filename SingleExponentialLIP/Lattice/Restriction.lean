import SingleExponentialLIP.Geometry.SubspaceIso
import SingleExponentialLIP.Lattice.ShortestShell

/-!
# Lifting through a shortest span (Lemma 3)

For lattices `K, K'` the paper writes `X = X(K)`, `V = V(K) = ⟨X⟩`, `J = π_{V⊥} K` (and primes on
the target side), and proves (Lemma 3, Eq. (4))

`Iso(K, K') = Filter(Iso(X, X') ⊕ Iso(J, J'); K, K')`.

This module formalizes the transporters with `SingleExponentialLIP.SubIso`:

* `latticeTransporter K K'`: isometries of the real spans carrying `K` onto `K'`;
* `pointTransporter P P'`: isometries of the real spans carrying the finite set `P` onto `P'`;

and proves the decomposition. Every element `u` of `Iso(K, K')` carries `X` onto `X'`
(shortest vectors to shortest vectors), commutes with the projections, carries `J` onto `J'`, and
is the orthogonal sum of its restrictions to `V` and to the span of `J`
(`mem_latticeTransporter_iff`). Conversely, an orthogonal sum of elements of the two factor
transporters is an isometry of the spans, and it lies in `Iso(K, K')` exactly when it carries `K`
onto `K'`, which is the filter.

The spans satisfy `⟨K⟩ = V ⊕ ⟨J⟩` orthogonally (`sup_span_projAway`), so
`rank J = rank K − dim V`, the rank identity of Proposition 1.

## Main definitions

* `SingleExponentialLIP.latticeTransporter`, `SingleExponentialLIP.pointTransporter`.
* `SingleExponentialLIP.projAway`: `π_{V⊥} K`.

## Main results

* `SingleExponentialLIP.minNorm_eq_of_mem_latticeTransporter`, `carries_shortestShell`:
  isometries preserve `λ₁` and carry shortest shells onto shortest shells.
* `SingleExponentialLIP.apply_starProjection_orthogonal`: `u ∘ π_{V⊥} = π_{V'⊥} ∘ u` on `⟨K⟩`.
* `SingleExponentialLIP.mem_latticeTransporter_iff`: **Lemma 3**.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The real span of an additive subgroup. -/
abbrev latticeSpan (K : AddSubgroup E) : Submodule ℝ E := span ℝ (K : Set E)

/-- `Iso(K, K')` (§2): isometries of the real spans carrying `K` onto `K'`. -/
def latticeTransporter (K K' : AddSubgroup E) : Set (SubIso (latticeSpan K) (latticeSpan K')) :=
  {u | u.Carries K K'}

/-- `Iso(P, P')` (§2): isometries of the real spans carrying the finite set `P` onto `P'`. -/
def pointTransporter (P P' : Finset E) :
    Set (SubIso (span ℝ (P : Set E)) (span ℝ (P' : Set E))) :=
  {u | u.Carries P P'}

/-- `π_{V⊥} K`: the projection of `K` onto the orthogonal complement of `V`. -/
noncomputable def projAway (V : Submodule ℝ E) (K : AddSubgroup E) : AddSubgroup E :=
  K.map (Vᗮ.starProjection : E →L[ℝ] E).toLinearMap.toAddMonoidHom

theorem mem_projAway {V : Submodule ℝ E} {K : AddSubgroup E} {y : E} :
    y ∈ projAway V K ↔ ∃ x ∈ K, Vᗮ.starProjection x = y := by
  simp [projAway]

/-- The span of `π_{V⊥} K` is `π_{V⊥} ⟨K⟩`. -/
theorem latticeSpan_projAway (V : Submodule ℝ E) (K : AddSubgroup E) :
    latticeSpan (projAway V K) =
      (latticeSpan K).map (Vᗮ.starProjection : E →L[ℝ] E).toLinearMap := by
  rw [latticeSpan, latticeSpan, Submodule.map_span]
  congr 1

/-- For `V ≤ ⟨K⟩`, the span of `π_{V⊥} K` is `V⊥ ∩ ⟨K⟩`. -/
theorem latticeSpan_projAway_eq {V : Submodule ℝ E} {K : AddSubgroup E}
    (hV : V ≤ latticeSpan K) : latticeSpan (projAway V K) = Vᗮ ⊓ latticeSpan K := by
  rw [latticeSpan_projAway]
  ext y
  simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe, Submodule.mem_inf]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨starProjection_apply_mem _ x, ?_⟩
    rw [starProjection_orthogonal_val]
    exact Submodule.sub_mem _ hx (hV (starProjection_apply_mem V x))
  · rintro ⟨hyV, hyK⟩
    exact ⟨y, hyK, starProjection_eq_self_iff.2 hyV⟩

theorem isOrtho_latticeSpan_projAway {V : Submodule ℝ E} {K : AddSubgroup E}
    (hV : V ≤ latticeSpan K) : V ⟂ latticeSpan (projAway V K) := by
  rw [latticeSpan_projAway_eq hV]
  exact (Submodule.isOrtho_orthogonal_right V).mono_right inf_le_left

/-- `⟨K⟩ = V ⊕ ⟨π_{V⊥} K⟩` for `V ≤ ⟨K⟩`. -/
theorem sup_span_projAway {V : Submodule ℝ E} {K : AddSubgroup E}
    (hV : V ≤ latticeSpan K) : V ⊔ latticeSpan (projAway V K) = latticeSpan K := by
  rw [latticeSpan_projAway_eq hV]
  apply le_antisymm
  · exact sup_le hV inf_le_right
  · intro x hx
    have h1 : V.starProjection x ∈ V := starProjection_apply_mem V x
    have h2 : x - V.starProjection x ∈ Vᗮ ⊓ latticeSpan K :=
      ⟨sub_starProjection_mem_orthogonal x, Submodule.sub_mem _ hx (hV h1)⟩
    have := Submodule.add_mem_sup h1 h2
    rwa [add_sub_cancel] at this

/-- **Proposition 1, rank identity.** `rk(π_{V⊥} K) = rk K − dim V` for `V ≤ ⟨K⟩`. -/
theorem finrank_latticeSpan_projAway {V : Submodule ℝ E} {K : AddSubgroup E}
    (hV : V ≤ latticeSpan K) :
    Module.finrank ℝ (latticeSpan (projAway V K)) + Module.finrank ℝ V =
      Module.finrank ℝ (latticeSpan K) := by
  have hdisj : V ⊓ latticeSpan (projAway V K) = ⊥ :=
    (isOrtho_latticeSpan_projAway hV).disjoint.eq_bot
  have := Submodule.finrank_sup_add_finrank_inf_eq V (latticeSpan (projAway V K))
  rw [sup_span_projAway hV, hdisj, finrank_bot] at this
  omega

/-! ### Isometries preserve shortest shells -/

omit [FiniteDimensional ℝ E] in
/-- An isometry of the spans carrying `K` onto `K'` is a norm-preserving bijection `K → K'`. -/
theorem norm_mem_of_mem_latticeTransporter {K K' : AddSubgroup E}
    {u : SubIso (latticeSpan K) (latticeSpan K')} (hu : u ∈ latticeTransporter K K') {x : E}
    (hx : x ∈ K) : u x ∈ K' ∧ ‖u x‖ = ‖x‖ :=
  ⟨hu.mem hx, u.norm_map (subset_span hx)⟩

omit [FiniteDimensional ℝ E] in
theorem exists_preimage_of_mem_latticeTransporter {K K' : AddSubgroup E}
    {u : SubIso (latticeSpan K) (latticeSpan K')} (hu : u ∈ latticeTransporter K K') {y : E}
    (hy : y ∈ K') : ∃ x ∈ K, u x = y := by
  have : y ∈ u '' (K : Set E) := by
    have h : u.Carries K K' := hu
    rw [SubIso.Carries] at h
    rw [h]
    exact hy
  obtain ⟨x, hx, rfl⟩ := this
  exact ⟨x, hx, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Isometries of lattices preserve `λ₁`. -/
theorem minNorm_eq_of_mem_latticeTransporter {K K' : AddSubgroup E}
    {u : SubIso (latticeSpan K) (latticeSpan K')} (hu : u ∈ latticeTransporter K K') :
    minNorm K = minNorm K' := by
  unfold minNorm
  congr 1
  ext r
  constructor
  · rintro ⟨v, hvK, hv0, rfl⟩
    refine ⟨u v, hu.mem hvK, fun h0 => hv0 ?_, u.norm_map (subset_span hvK)⟩
    exact u.injOn (subset_span hvK) (zero_mem (latticeSpan K)) (by rw [h0, u.map_zero])
  · rintro ⟨v', hv'K, hv'0, rfl⟩
    obtain ⟨v, hvK, rfl⟩ := exists_preimage_of_mem_latticeTransporter hu hv'K
    exact ⟨v, hvK, fun h => hv'0 (by rw [h, u.map_zero]), (u.norm_map (subset_span hvK)).symm⟩

omit [FiniteDimensional ℝ E] in
/-- Isometries of lattices carry shortest shells onto shortest shells. -/
theorem carries_shortestShell {K K' : AddSubgroup E} (hK : LocallyFinite K)
    (hK' : LocallyFinite K') {u : SubIso (latticeSpan K) (latticeSpan K')}
    (hu : u ∈ latticeTransporter K K') :
    u.Carries (shortestShell K hK : Set E) (shortestShell K' hK' : Set E) := by
  have hmin := minNorm_eq_of_mem_latticeTransporter hu
  ext y
  simp only [Set.mem_image, Finset.mem_coe, mem_shortestShell]
  constructor
  · rintro ⟨x, ⟨hxK, hx0, hxn⟩, rfl⟩
    refine ⟨hu.mem hxK, fun h0 => hx0 ?_, ?_⟩
    · exact u.injOn (subset_span hxK) (zero_mem (latticeSpan K)) (by rw [h0, u.map_zero])
    · rw [u.norm_map (subset_span hxK), hxn, hmin]
  · rintro ⟨hyK, hy0, hyn⟩
    obtain ⟨x, hxK, rfl⟩ := exists_preimage_of_mem_latticeTransporter hu hyK
    refine ⟨x, ⟨hxK, fun h => hy0 (by rw [h, u.map_zero]), ?_⟩, rfl⟩
    rw [← u.norm_map (subset_span hxK), hyn, hmin]

/-- `V(K) = ⟨X(K)⟩`, the span of the shortest shell. -/
noncomputable abbrev shellSpan (K : AddSubgroup E) (hK : LocallyFinite K) : Submodule ℝ E :=
  span ℝ (shortestShell K hK : Set E)

omit [FiniteDimensional ℝ E] in
theorem shellSpan_le (K : AddSubgroup E) (hK : LocallyFinite K) :
    shellSpan K hK ≤ latticeSpan K :=
  span_mono fun _ hx => (mem_shortestShell.1 (Finset.mem_coe.1 hx)).1

omit [FiniteDimensional ℝ E] in
/-- The image of a span under a linear map carrying the spanning set onto another set. -/
theorem map_span_eq_of_carries {V V' : Submodule ℝ E} (u : SubIso V V') {S S' : Set E}
    (h : u.Carries S S') : (span ℝ S).map u.toLinearMap = span ℝ S' := by
  rw [Submodule.map_span]
  exact congrArg _ h

omit [FiniteDimensional ℝ E] in
theorem map_shellSpan {K K' : AddSubgroup E} (hK : LocallyFinite K) (hK' : LocallyFinite K')
    {u : SubIso (latticeSpan K) (latticeSpan K')} (hu : u ∈ latticeTransporter K K') :
    (shellSpan K hK).map u.toLinearMap = shellSpan K' hK' :=
  map_span_eq_of_carries u (carries_shortestShell hK hK' hu)

omit [FiniteDimensional ℝ E] in
/-- Isometries of lattices commute with the projections away from the shell spans:
`u (π_{V⊥} x) = π_{V'⊥} (u x)` for `x ∈ ⟨K⟩`. -/
theorem apply_starProjection_orthogonal {K K' : AddSubgroup E} (hK : LocallyFinite K)
    (hK' : LocallyFinite K') {u : SubIso (latticeSpan K) (latticeSpan K')}
    (hu : u ∈ latticeTransporter K K') {x : E} (hx : x ∈ latticeSpan K) :
    u ((shellSpan K hK)ᗮ.starProjection x) = (shellSpan K' hK')ᗮ.starProjection (u x) := by
  set V := shellSpan K hK
  set V' := shellSpan K' hK'
  have hVK : V ≤ latticeSpan K := shellSpan_le K hK
  have hmap : V.map u.toLinearMap = V' := map_shellSpan hK hK' hu
  set a := V.starProjection x
  have ha : a ∈ V := starProjection_apply_mem V x
  have hb : Vᗮ.starProjection x = x - a := starProjection_orthogonal_val x
  have hbK : x - a ∈ latticeSpan K := Submodule.sub_mem _ hx (hVK ha)
  have hua : u a ∈ V' := by
    rw [← hmap]
    exact Submodule.mem_map_of_mem ha
  have hub : u (x - a) ∈ V'ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [← hmap] at hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hw
    rw [SubIso.coe_toLinearMap, u.inner_map (hVK hv) hbK]
    exact (Submodule.mem_orthogonal _ _).1 (sub_starProjection_mem_orthogonal x) v hv
  have hux : u x = u a + u (x - a) := by rw [← u.map_add, add_sub_cancel]
  rw [hb, hux, map_add, starProjection_orthogonal_apply_eq_zero hua,
    starProjection_eq_self_iff.2 hub, zero_add]

/-- `J = π_{V⊥} K` with `V = V(K)`. -/
noncomputable abbrev shellQuotient (K : AddSubgroup E) (hK : LocallyFinite K) : AddSubgroup E :=
  projAway (shellSpan K hK) K

/-- Isometries of lattices carry `J` onto `J'`. -/
theorem carries_shellQuotient {K K' : AddSubgroup E} (hK : LocallyFinite K)
    (hK' : LocallyFinite K') {u : SubIso (latticeSpan K) (latticeSpan K')}
    (hu : u ∈ latticeTransporter K K') :
    u.Carries (shellQuotient K hK : Set E) (shellQuotient K' hK' : Set E) := by
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, shellQuotient, mem_projAway]
  constructor
  · rintro ⟨_, ⟨x, hxK, rfl⟩, rfl⟩
    exact ⟨u x, hu.mem hxK, (apply_starProjection_orthogonal hK hK' hu (subset_span hxK)).symm⟩
  · rintro ⟨x', hx'K, rfl⟩
    obtain ⟨x, hxK, rfl⟩ := exists_preimage_of_mem_latticeTransporter hu hx'K
    exact ⟨_, ⟨x, hxK, rfl⟩, apply_starProjection_orthogonal hK hK' hu (subset_span hxK)⟩

theorem latticeSpan_shellQuotient_le (K : AddSubgroup E) (hK : LocallyFinite K) :
    latticeSpan (shellQuotient K hK) ≤ latticeSpan K := by
  rw [latticeSpan_projAway_eq (shellSpan_le K hK)]
  exact inf_le_right

/-- **Lemma 3** (Lifting through a shortest span), Eq. (4):
`Iso(K, K') = Filter(Iso(X, X') ⊕ Iso(J, J'); K, K')`. An isometry of the spans lies in
`Iso(K, K')` exactly when it is the orthogonal sum of an element of `Iso(X, X')` on `V` and an
element of `Iso(J, J')` on `⟨J⟩`, and carries `K` onto `K'`. -/
theorem mem_latticeTransporter_iff {K K' : AddSubgroup E} (hK : LocallyFinite K)
    (hK' : LocallyFinite K') (u : SubIso (latticeSpan K) (latticeSpan K')) :
    u ∈ latticeTransporter K K' ↔
      (∃ f ∈ pointTransporter (shortestShell K hK) (shortestShell K' hK'),
        ∃ g ∈ latticeTransporter (shellQuotient K hK) (shellQuotient K' hK'),
          ∀ x, u x = f x + g x) ∧ u.Carries K K' := by
  constructor
  · intro hu
    refine ⟨?_, hu⟩
    have hVK := shellSpan_le K hK
    have hJK := latticeSpan_shellQuotient_le K hK
    have hmapV := map_shellSpan hK hK' hu
    have hmapJ : (latticeSpan (shellQuotient K hK)).map u.toLinearMap =
        latticeSpan (shellQuotient K' hK') :=
      map_span_eq_of_carries u (carries_shellQuotient hK hK' hu)
    let f := u.restrict hVK hmapV
    let g := u.restrict hJK hmapJ
    refine ⟨f, ?_, g, ?_, fun x => ?_⟩
    · -- `f` agrees with `u` on `V ⊇ X`
      have hc := carries_shortestShell hK hK' hu
      change f '' _ = _
      rw [← hc]
      apply Set.image_congr
      intro y hy
      exact u.restrict_apply_of_mem hVK hmapV (subset_span hy)
    · have hc := carries_shellQuotient hK hK' hu
      change g '' _ = _
      rw [← hc]
      apply Set.image_congr
      intro y hy
      exact u.restrict_apply_of_mem hJK hmapJ (subset_span hy)
    · -- `f x + g x = u (π_V x) + u (π_{⟨J⟩} x) = u (π_{⟨K⟩} x) = u x`
      set V := shellSpan K hK
      set J := latticeSpan (shellQuotient K hK)
      change u x = u (V.starProjection x) + u (J.starProjection x)
      rw [← u.map_add]
      have hsum : V.starProjection x + J.starProjection x =
          (latticeSpan K).starProjection x := by
        symm
        apply eq_starProjection_of_mem_of_inner_eq_zero
        · rw [← sup_span_projAway hVK]
          exact Submodule.add_mem_sup (starProjection_apply_mem V x)
            (starProjection_apply_mem J x)
        · intro w hw
          rw [← sup_span_projAway hVK] at hw
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
          have hort := isOrtho_latticeSpan_projAway hVK
          have h1 : ⟪x - V.starProjection x, a⟫ = 0 := starProjection_inner_eq_zero x a ha
          have h2 : ⟪x - J.starProjection x, b⟫ = 0 := starProjection_inner_eq_zero x b hb
          have h3 : ⟪J.starProjection x, a⟫ = 0 :=
            hort.symm.inner_eq (starProjection_apply_mem J x) ha
          have h4 : ⟪V.starProjection x, b⟫ = 0 := hort.inner_eq (starProjection_apply_mem V x) hb
          have e1 : x - (V.starProjection x + J.starProjection x) =
              (x - V.starProjection x) - J.starProjection x := by abel
          have e2 : x - (V.starProjection x + J.starProjection x) =
              (x - J.starProjection x) - V.starProjection x := by abel
          have ha' : ⟪x - (V.starProjection x + J.starProjection x), a⟫ = 0 := by
            rw [e1, inner_sub_left, h1, h3, sub_zero]
          have hb' : ⟪x - (V.starProjection x + J.starProjection x), b⟫ = 0 := by
            rw [e2, inner_sub_left, h2, h4, sub_zero]
          rw [inner_add_right, ha', hb', add_zero]
      rw [hsum, u.apply_starProjection]
  · rintro ⟨-, hu⟩
    exact hu

end SingleExponentialLIP
