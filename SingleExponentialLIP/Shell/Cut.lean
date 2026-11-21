import SingleExponentialLIP.Lattice.Projection

/-!
# Two lattice calls at an intrinsic cut (Step 3 of `Shell_D`, Eq. (13))

Let `X ⊂ E` be a finite configuration with span `V`, put `J = ℤX`, and let `W ≤ V` be a subspace
carried to its counterpart `W' ≤ V'` by every element of `Iso(X, X')` (an intrinsic cut, as
returned by Lemma 7). Step 3 of `Shell_D` sets `K₁ = J ∩ W` and `K₂ = π_{W⊥} J` and returns

`Φ(L(K₁, K₁') ⊕ L(K₂, K₂'); X, X')`. (13)

This module proves that this is exactly `Iso(X, X')` (`mem_pointTransporter_iff_cut`), the
Step 3 case of Proposition 2, under the hypothesis that `W` is spanned by vectors of `J` (as
the rational cut of Lemma 7 is). It also shows that `K₁` and `K₂` are lattices with spans `W` and
`W⊥ ∩ V`, so the two recursive calls are lattice calls of ranks `dim W` and `d − dim W`.

## Main results

* `SingleExponentialLIP.carries_closure`: an element of `Iso(X, X')` carries `ℤX` onto `ℤX'`.
* `SingleExponentialLIP.mem_pointTransporter_iff_cut`: Eq. (13).
* `SingleExponentialLIP.locallyFinite_cutLattices`: `K₁` and `K₂` are lattices.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The real span of `ℤX` is the span of `X`. -/
theorem latticeSpan_closure (X : Set E) : latticeSpan (AddSubgroup.closure X) = span ℝ X := by
  apply le_antisymm
  · apply span_le.2
    intro x hx
    refine AddSubgroup.closure_induction (fun y hy => subset_span hy) (zero_mem _)
      (fun _ _ _ _ ha hb => add_mem ha hb) (fun _ _ ha => neg_mem ha) hx
  · exact span_mono AddSubgroup.subset_closure

omit [FiniteDimensional ℝ E] in
/-- An isometry carrying `X` onto `X'` carries `ℤX` onto `ℤX'`. -/
theorem carries_closure {V V' : Submodule ℝ E} (u : SubIso V V') {X X' : Set E}
    (h : u.Carries X X') :
    u.Carries (AddSubgroup.closure X : Set E) (AddSubgroup.closure X' : Set E) := by
  have := AddMonoidHom.map_closure u.toLinearMap.toAddMonoidHom X
  unfold SubIso.Carries at h ⊢
  have h' : (u.toLinearMap.toAddMonoidHom : E → E) '' X = X' := h
  rw [h'] at this
  rw [← this]
  rfl

omit [FiniteDimensional ℝ E] in
/-- An isometry injective on `V` maps intersections of subsets of `V` to intersections. -/
theorem SubIso.image_inter {V V' : Submodule ℝ E} (u : SubIso V V') {S T : Set E}
    (hS : S ⊆ V) (hT : T ⊆ V) : u '' (S ∩ T) = u '' S ∩ u '' T :=
  (u.injOn.mono (Set.union_subset hS hT)).image_inter Set.subset_union_left
    Set.subset_union_right

/-- The lattice `K₁ = J ∩ W`. -/
def cutLattice (J : AddSubgroup E) (W : Submodule ℝ E) : AddSubgroup E :=
  J ⊓ W.toAddSubgroup

omit [FiniteDimensional ℝ E] in
/-- If `W` is spanned by vectors of `J`, then `J ∩ W` spans `W`. -/
theorem latticeSpan_cutLattice {J : AddSubgroup E} {W : Submodule ℝ E} {T : Set E}
    (hTJ : T ⊆ J) (hW : W = span ℝ T) : latticeSpan (cutLattice J W) = W := by
  apply le_antisymm
  · exact span_le.2 fun x hx => hx.2
  · rw [hW]
    exact span_mono fun x hx => ⟨hTJ hx, hW ▸ subset_span hx⟩

/-- **Splitting off an invariant subspace.** If `u ∈ Iso(X, X')` maps `W ≤ V = ⟨X⟩` onto `W'`, then
its restriction to `W⊥ ∩ V` is an element of `Iso(π_{W⊥} ℤX, π_{W'⊥} ℤX')`, and `u` is the sum of
its restrictions to `W` and to `W⊥ ∩ V`. -/
theorem exists_projAway_transporter_of_map {X X' : Finset E} {W W' : Submodule ℝ E}
    (hWV : W ≤ span ℝ (X : Set E))
    {u : SubIso (span ℝ (X : Set E)) (span ℝ (X' : Set E))} (hu : u ∈ pointTransporter X X')
    (hmap : W.map u.toLinearMap = W') :
    ∃ g ∈ latticeTransporter (projAway W (AddSubgroup.closure (X : Set E)))
        (projAway W' (AddSubgroup.closure (X' : Set E))),
      ∀ x, u x = u.restrict hWV hmap x + g x := by
  set J := AddSubgroup.closure (X : Set E)
  set J' := AddSubgroup.closure (X' : Set E)
  have hW'V : W' ≤ span ℝ (X' : Set E) := by
    rw [← hmap]
    rintro _ ⟨x, hx, rfl⟩
    exact u.map_mem (hWV hx)
  have hJ : u.Carries (J : Set E) (J' : Set E) := carries_closure u hu
  have hJV : (J : Set E) ⊆ span ℝ (X : Set E) := by
    rw [← latticeSpan_closure]
    exact subset_span
  have hJspan : latticeSpan J = span ℝ (X : Set E) := latticeSpan_closure _
  have hJspan' : latticeSpan J' = span ℝ (X' : Set E) := latticeSpan_closure _
  have hspan2 : latticeSpan (projAway W J) = Wᗮ ⊓ span ℝ (X : Set E) := by
    rw [latticeSpan_projAway_eq (hJspan ▸ hWV), hJspan]
  have hspan2' : latticeSpan (projAway W' J') = W'ᗮ ⊓ span ℝ (X' : Set E) := by
    rw [latticeSpan_projAway_eq (hJspan' ▸ hW'V), hJspan']
  let g₀ := u.restrict (W := Wᗮ ⊓ span ℝ (X : Set E)) inf_le_right
    (u.map_inf_orthogonal hWV hmap)
  let g := g₀.congr hspan2.symm hspan2'.symm
  refine ⟨g, ?_, fun x => u.apply_eq_restrict_add_restrict hWV hmap x⟩
  change g '' _ = _
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, mem_projAway]
  constructor
  · rintro ⟨_, ⟨x, hxJ, rfl⟩, rfl⟩
    have hxV := hJV hxJ
    refine ⟨u x, hJ.mem hxJ, ?_⟩
    have hmem : Wᗮ.starProjection x ∈ Wᗮ ⊓ span ℝ (X : Set E) := by
      rw [← hspan2, latticeSpan_projAway]
      exact Submodule.mem_map_of_mem (subset_span hxJ)
    change _ = u.restrict (W := Wᗮ ⊓ span ℝ (X : Set E)) inf_le_right
      (u.map_inf_orthogonal hWV hmap) (Wᗮ.starProjection x)
    rw [u.restrict_apply_of_mem _ _ hmem, u.apply_starProjection_orthogonal_of_map hWV hmap hxV]
  · rintro ⟨x', hx'J, rfl⟩
    have hpre : x' ∈ u '' (J : Set E) := by rw [hJ]; exact hx'J
    obtain ⟨x, hxJ, rfl⟩ := hpre
    have hxV := hJV hxJ
    refine ⟨Wᗮ.starProjection x, ⟨x, hxJ, rfl⟩, ?_⟩
    have hmem : Wᗮ.starProjection x ∈ Wᗮ ⊓ span ℝ (X : Set E) := by
      rw [← hspan2, latticeSpan_projAway]
      exact Submodule.mem_map_of_mem (subset_span hxJ)
    change u.restrict (W := Wᗮ ⊓ span ℝ (X : Set E)) inf_le_right
      (u.map_inf_orthogonal hWV hmap) (Wᗮ.starProjection x) = _
    rw [u.restrict_apply_of_mem _ _ hmem, u.apply_starProjection_orthogonal_of_map hWV hmap hxV]

/-- **Step 3 of `Shell_D`, Eq. (13).** Let `W ≤ V = ⟨X⟩` and `W' ≤ V' = ⟨X'⟩` be spanned by
vectors of `J = ℤX`, `J' = ℤX'`, and suppose every element of `Iso(X, X')` maps `W` onto `W'`.
Then an isometry `u : V → V'` lies in `Iso(X, X')` exactly when it is the orthogonal sum of
elements of `Iso(J ∩ W, J' ∩ W')` and `Iso(π_{W⊥} J, π_{W'⊥} J')` and carries `X` onto `X'`. -/
theorem mem_pointTransporter_iff_cut {X X' : Finset E} {W W' : Submodule ℝ E} {T T' : Set E}
    (hTJ : T ⊆ AddSubgroup.closure (X : Set E)) (hW : W = span ℝ T)
    (hTJ' : T' ⊆ AddSubgroup.closure (X' : Set E)) (hW' : W' = span ℝ T')
    (hWV : W ≤ span ℝ (X : Set E))
    (hint : ∀ u ∈ pointTransporter X X', W.map u.toLinearMap = W')
    (u : SubIso (span ℝ (X : Set E)) (span ℝ (X' : Set E))) :
    u ∈ pointTransporter X X' ↔
      (∃ f ∈ latticeTransporter (cutLattice (AddSubgroup.closure (X : Set E)) W)
            (cutLattice (AddSubgroup.closure (X' : Set E)) W'),
          ∃ g ∈ latticeTransporter (projAway W (AddSubgroup.closure (X : Set E)))
            (projAway W' (AddSubgroup.closure (X' : Set E))),
            ∀ x, u x = f x + g x) ∧ u.Carries X X' := by
  constructor
  · intro hu
    refine ⟨?_, hu⟩
    set J := AddSubgroup.closure (X : Set E)
    set J' := AddSubgroup.closure (X' : Set E)
    have hmap := hint u hu
    have hJ : u.Carries (J : Set E) (J' : Set E) := carries_closure u hu
    have hJV : (J : Set E) ⊆ span ℝ (X : Set E) := by
      rw [← latticeSpan_closure]
      exact subset_span
    have hspan1 := latticeSpan_cutLattice hTJ hW
    have hspan1' := latticeSpan_cutLattice hTJ' hW'
    obtain ⟨g, hg, hug⟩ := exists_projAway_transporter_of_map hWV hu hmap
    let f := (u.restrict hWV hmap).congr hspan1.symm hspan1'.symm
    refine ⟨f, ?_, g, hg, hug⟩
    -- `f` carries `J ∩ W` onto `J' ∩ W'`
    change f '' _ = _
    have himage : u '' ((J : Set E) ∩ W) = (J' : Set E) ∩ W' := by
      rw [u.image_inter hJV hWV, hJ]
      congr 1
      rw [← hmap]
      rfl
    calc f '' ((J : Set E) ∩ W) = u '' ((J : Set E) ∩ W) := by
          apply Set.image_congr
          intro y hy
          exact u.restrict_apply_of_mem hWV hmap hy.2
      _ = _ := himage
  · rintro ⟨-, hu⟩
    exact hu

/-- The lattices of Step 3 are lattices: for a configuration `X` inside a lattice `K` and a cut
`W` spanned by finitely many vectors of `ℤX`, both `J ∩ W` and `π_{W⊥} J` are locally finite. -/
theorem locallyFinite_cutLattices {K : AddSubgroup E} (hK : LocallyFinite K) {X : Finset E}
    (hXK : ∀ x ∈ X, x ∈ K) {T : Finset E} (hTJ : ∀ t ∈ T, t ∈ AddSubgroup.closure (X : Set E)) :
    LocallyFinite (cutLattice (AddSubgroup.closure (X : Set E)) (span ℝ (T : Set E))) ∧
      LocallyFinite (projAway (span ℝ (T : Set E)) (AddSubgroup.closure (X : Set E))) := by
  have hJK : AddSubgroup.closure (X : Set E) ≤ K := (AddSubgroup.closure_le K).2 hXK
  have hJ : LocallyFinite (AddSubgroup.closure (X : Set E)) := hK.mono hJK
  exact ⟨hJ.mono inf_le_left, locallyFinite_projAway hJ T hTJ⟩

end SingleExponentialLIP
