import SingleExponentialLIP.Shell.Stars
import SingleExponentialLIP.Shell.SubspaceDichotomy
import SingleExponentialLIP.Lattice.RationalStructure

/-!
# Branch selection (Step 2 of `Shell_D`): Lemma 7 over `ℚ` on the stars

In a large window, Step 2 of `Shell_D` applies Lemma 7 to the family of star spans
`U_z = ⟨{z} ∪ N_z⟩`, indexed by the eligible pivots `z ∈ Z`, inside `V = ⟨X⟩`. The paper works
over `ℚ`; in this formalization the configuration lives in a real inner product space, so Lemma 7
(`SingleExponentialLIP/Shell/SubspaceDichotomy.lean`, over any field) is applied to the rational
spans `⟨·⟩_ℚ`, and the returned rational cut `W*` gives the real cut `W = ⟨W*⟩_ℝ`.

* `map_realCut`: every `u ∈ Iso(X, X')` carries the cut of `X` onto the cut of `X'`, so the cut is
  intrinsic, as Steps 3 and 4 require;
* `dichotomyMax_eq_of_mem_pointTransporter`, `finrank_ratCut_eq_of_mem_pointTransporter`:
  isometric configurations select the same alternative and the same cut rank (the rejections of
  Step 2);
* `finrank_realCut`, `finrank_ratStar`, `finrank_span_real_eq`: when `J = ℤX` is a lattice, the
  rational dimensions used by Lemma 7 are the real dimensions used by the branch rule and by the
  cost analysis;
* `realCut_pos_lt`: in the first alternative `0 < dim W < d`.

## Main definitions

* `SingleExponentialLIP.eligible`: the eligible pivots `Z`.
* `SingleExponentialLIP.ratStar`, `SingleExponentialLIP.ratCut`, `SingleExponentialLIP.realCut`:
  the rational stars, the least maximizer `W*` and the real cut `W`.
* `SingleExponentialLIP.ratEquiv`, `SingleExponentialLIP.pivotEquiv`: the isomorphism of indexed
  families induced by an isometry of the configurations.
-/

noncomputable section

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- The eligible pivots `Z = {z ∈ X : |N_z| ≥ B}` (§3.1). -/
def eligible (X : Finset E) (ρ : ℝ) : Finset E :=
  X.filter fun z => shellQuota X ≤ neighborCount X (corr ρ) z (threshold X ρ)

omit [FiniteDimensional ℝ E] in
theorem eligible_subset (X : Finset E) (ρ : ℝ) : eligible X ρ ⊆ X := Finset.filter_subset _ _

variable {X X' : Finset E} {u : SubIso (span ℝ (X : Set E)) (span ℝ (X' : Set E))}

omit [FiniteDimensional ℝ E] in
/-- Isometries of configurations carry the eligible pivots onto the eligible pivots. -/
theorem image_eligible (hu : u ∈ pointTransporter X X') (ρ : ℝ) :
    (eligible X ρ).image u = eligible X' ρ := by
  ext z'
  simp only [eligible, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, hzq⟩, rfl⟩
    exact ⟨mem_of_mem_pointTransporter hu hz, (eligible_map hu ρ hz).2 hzq⟩
  · rintro ⟨hz', hq⟩
    obtain ⟨z, hz, rfl⟩ := exists_preimage_of_mem_pointTransporter hu hz'
    exact ⟨z, ⟨hz, (eligible_map hu ρ hz).1 hq⟩, rfl⟩

/-- The bijection of eligible pivots induced by an isometry of the configurations. -/
def pivotEquiv (hu : u ∈ pointTransporter X X') (ρ : ℝ) : eligible X ρ ≃ eligible X' ρ :=
  Equiv.ofBijective
    (fun z => ⟨u z, by rw [← image_eligible hu ρ]; exact Finset.mem_image_of_mem _ z.2⟩)
    ⟨fun z w h => Subtype.ext (injOn_of_pointTransporter (eligible_subset X ρ z.2)
        (eligible_subset X ρ w.2) (congrArg Subtype.val h)),
      fun z' => by
        have : (z' : E) ∈ (eligible X ρ).image u := by rw [image_eligible hu ρ]; exact z'.2
        obtain ⟨z, hz, hzz'⟩ := Finset.mem_image.1 this
        exact ⟨⟨z, hz⟩, Subtype.ext hzz'⟩⟩

omit [FiniteDimensional ℝ E] in
@[simp] theorem pivotEquiv_apply (hu : u ∈ pointTransporter X X') (ρ : ℝ) (z : eligible X ρ) :
    (pivotEquiv hu ρ z : E) = u z := rfl

section Rational

variable [Module ℚ E] [IsScalarTower ℚ ℝ E]

omit [FiniteDimensional ℝ E] [DecidableEq E] in
theorem span_rat_subset_span_real (S : Set E) : (span ℚ S : Set E) ⊆ span ℝ S :=
  span_le_restrictScalars ℚ ℝ S

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- An isometry maps rational spans to rational spans. -/
theorem map_span_rat {V V' : Submodule ℝ E} (f : SubIso V V') (S : Set E) :
    (span ℚ S).map (f.toLinearMap.restrictScalars ℚ) = span ℚ (f '' S) := by
  rw [Submodule.map_span]
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] [IsScalarTower ℚ ℝ E] in
/-- Transport of a subspace through the subtypes of two rational subspaces. -/
theorem map_comap_subtype_eq {A B W : Submodule ℚ E} (e : A ≃ₗ[ℚ] B) (f : E →ₗ[ℚ] E)
    (he : ∀ x : A, (e x : E) = f x) (hW : W ≤ A) :
    (W.comap A.subtype).map (e : A →ₗ[ℚ] B) = (W.map f).comap B.subtype := by
  ext b
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, (he a).symm⟩
  · rintro ⟨w, hw, hwb⟩
    refine ⟨⟨w, hW hw⟩, hw, Subtype.ext ?_⟩
    rw [he]
    exact hwb

/-- The `ℚ`-linear isomorphism `⟨X⟩_ℚ ≃ ⟨X'⟩_ℚ` induced by an isometry of the configurations. -/
def ratEquiv (hu : u ∈ pointTransporter X X') :
    span ℚ (X : Set E) ≃ₗ[ℚ] span ℚ (X' : Set E) :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (span ℚ (X' : Set E))
      ((u.toLinearMap.restrictScalars ℚ).domRestrict (span ℚ (X : Set E)))
      (fun v => by
        have : u (v : E) ∈ (span ℚ (X : Set E)).map (u.toLinearMap.restrictScalars ℚ) :=
          Submodule.mem_map_of_mem v.2
        rwa [map_span_rat, show u '' (X : Set E) = X' from hu] at this))
    ⟨fun v w h => Subtype.ext (u.injOn (span_rat_subset_span_real _ v.2)
        (span_rat_subset_span_real _ w.2) (congrArg Subtype.val h)),
      fun w => by
        have : (w : E) ∈ (span ℚ (X : Set E)).map (u.toLinearMap.restrictScalars ℚ) := by
          rw [map_span_rat, show u '' (X : Set E) = X' from hu]
          exact w.2
        obtain ⟨v, hv, hvw⟩ := Submodule.mem_map.1 this
        exact ⟨⟨v, hv⟩, Subtype.ext hvw⟩⟩

omit [FiniteDimensional ℝ E] [DecidableEq E] in
@[simp] theorem ratEquiv_apply (hu : u ∈ pointTransporter X X') (v : span ℚ (X : Set E)) :
    (ratEquiv hu v : E) = u v := rfl

/-- The rational star spans `U_z = ⟨{z} ∪ N_z⟩_ℚ` as subspaces of `⟨X⟩_ℚ`, indexed by the eligible
pivots. -/
def ratStar (X : Finset E) (ρ : ℝ) (z : eligible X ρ) : Submodule ℚ (span ℚ (X : Set E)) :=
  (span ℚ (star X ρ z : Set E)).comap (span ℚ (X : Set E)).subtype

/-- The rational cut: the least maximizer `W*` of Lemma 7 for the rational stars. -/
def ratCut (X : Finset E) (ρ : ℝ) : Submodule ℚ (span ℚ (X : Set E)) :=
  leastMaximizer (ratStar X ρ)

/-- The real cut `W = ⟨W*⟩_ℝ`. -/
def realCut (X : Finset E) (ρ : ℝ) : Submodule ℝ E :=
  span ℝ (((ratCut X ρ).map (span ℚ (X : Set E)).subtype : Submodule ℚ E) : Set E)

omit [FiniteDimensional ℝ E] in
/-- An isometry of the configurations is an isomorphism of the indexed families of rational
stars. -/
theorem map_ratStar (hu : u ∈ pointTransporter X X') (ρ : ℝ) (z : eligible X ρ) :
    (ratStar X ρ z).map (ratEquiv hu : span ℚ (X : Set E) →ₗ[ℚ] span ℚ (X' : Set E)) =
      ratStar X' ρ (pivotEquiv hu ρ z) := by
  unfold ratStar
  have hsub : span ℚ (star X ρ z : Set E) ≤ span ℚ (X : Set E) :=
    span_mono (Finset.coe_subset.2 (star_subset (eligible_subset X ρ z.2)))
  rw [map_comap_subtype_eq (ratEquiv hu) (u.toLinearMap.restrictScalars ℚ) (fun x => rfl) hsub,
    map_span_rat]
  have himg : u '' (star X ρ z : Set E) = star X' ρ (u z) := by
    rw [← Finset.coe_image, image_star hu ρ (eligible_subset X ρ z.2)]
  rw [himg]
  rfl

omit [FiniteDimensional ℝ E] in
/-- **Lemma 7 over `ℚ`, intrinsic cut.** Isometries carry the rational cut onto the rational
cut. -/
theorem map_ratCut (hu : u ∈ pointTransporter X X') (ρ : ℝ) :
    (ratCut X ρ).map (ratEquiv hu : span ℚ (X : Set E) →ₗ[ℚ] span ℚ (X' : Set E)) =
      ratCut X' ρ :=
  leastMaximizer_map _ _ (ratEquiv hu) (pivotEquiv hu ρ) (map_ratStar hu ρ)

omit [FiniteDimensional ℝ E] in
/-- Step 2: isometric configurations select the same alternative of Lemma 7. -/
theorem dichotomyMax_eq_of_mem_pointTransporter (hu : u ∈ pointTransporter X X') (ρ : ℝ) :
    dichotomyMax (ratStar X' ρ) = dichotomyMax (ratStar X ρ) :=
  dichotomyMax_eq_of_map_eq _ _ (ratEquiv hu) (pivotEquiv hu ρ) (map_ratStar hu ρ)

omit [FiniteDimensional ℝ E] in
/-- Step 2: isometric configurations have cuts of the same rank. -/
theorem finrank_ratCut_eq_of_mem_pointTransporter (hu : u ∈ pointTransporter X X') (ρ : ℝ) :
    Module.finrank ℚ (ratCut X' ρ) = Module.finrank ℚ (ratCut X ρ) := by
  rw [← map_ratCut hu ρ, LinearEquiv.finrank_map_eq]

omit [FiniteDimensional ℝ E] in
/-- **Step 2, intrinsic cut.** Every `u ∈ Iso(X, X')` carries the real cut of `X` onto that of
`X'`. -/
theorem map_realCut (hu : u ∈ pointTransporter X X') (ρ : ℝ) :
    (realCut X ρ).map u.toLinearMap = realCut X' ρ := by
  unfold realCut
  rw [Submodule.map_span, ← map_ratCut hu ρ, ← Submodule.map_comp]
  congr 1
  ext x
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, ⟨v, hv, rfl⟩, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem realCut_le_span (ρ : ℝ) : realCut X ρ ≤ span ℝ (X : Set E) := by
  rw [realCut, span_le]
  intro x hx
  exact span_le_restrictScalars ℚ ℝ _ (Submodule.map_subtype_le _ _ hx)

/-! ### Rational and real dimensions -/

omit [DecidableEq E] in
/-- When `J = ℤX` is a lattice, the real and rational dimensions of the spans of subsets of `X`
agree. -/
theorem finrank_span_real_eq (hJ : LocallyFinite (AddSubgroup.closure (X : Set E)))
    {S : Set E} (hS : S ⊆ X) :
    Module.finrank ℝ (span ℝ S) = Module.finrank ℚ (span ℚ S) := by
  have hA : span ℚ S ≤ span ℚ (AddSubgroup.closure (X : Set E) : Set E) :=
    span_mono (hS.trans AddSubgroup.subset_closure)
  rw [← hJ.finrank_span_real hA, span_span_of_tower]

/-- The rank of a rational star is the dimension of the real star span. -/
theorem finrank_ratStar (hJ : LocallyFinite (AddSubgroup.closure (X : Set E))) (ρ : ℝ)
    (z : eligible X ρ) :
    Module.finrank ℚ (ratStar X ρ z) = Module.finrank ℝ (span ℝ (star X ρ z : Set E)) := by
  have hS : (star X ρ z : Set E) ⊆ X :=
    Finset.coe_subset.2 (star_subset (eligible_subset X ρ z.2))
  rw [ratStar, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (span_mono hS)),
    finrank_span_real_eq hJ hS]

/-- The real cut has the rank of the rational cut. -/
theorem finrank_realCut (hJ : LocallyFinite (AddSubgroup.closure (X : Set E))) (ρ : ℝ) :
    Module.finrank ℝ (realCut X ρ) = Module.finrank ℚ (ratCut X ρ) := by
  have hA : (ratCut X ρ).map (span ℚ (X : Set E)).subtype ≤
      span ℚ (AddSubgroup.closure (X : Set E) : Set E) :=
    (Submodule.map_subtype_le _ _).trans (span_mono AddSubgroup.subset_closure)
  rw [realCut, hJ.finrank_span_real hA, Submodule.finrank_map_subtype_eq]

/-- **Lemma 7, first alternative (Step 2).** If the maximum `δ` is positive, the real cut is a
proper nonzero subspace: `0 < dim W < d`. -/
theorem realCut_pos_lt (hJ : LocallyFinite (AddSubgroup.closure (X : Set E))) (ρ : ℝ)
    (h : 0 < dichotomyMax (ratStar X ρ)) :
    0 < Module.finrank ℝ (realCut X ρ) ∧
      Module.finrank ℝ (realCut X ρ) < Module.finrank ℝ (span ℝ (X : Set E)) := by
  obtain ⟨hbot, htop⟩ := leastMaximizer_ne_bot_and_ne_top (ratStar X ρ) h
  rw [finrank_realCut hJ, finrank_span_real_eq hJ subset_rfl]
  exact ⟨Nat.pos_of_ne_zero fun h0 => hbot (Submodule.finrank_eq_zero.1 h0),
    Submodule.finrank_lt htop⟩

/-- `R = Σ_z dim U_z`, in real dimensions. -/
theorem totalRank_ratStar (hJ : LocallyFinite (AddSubgroup.closure (X : Set E))) (ρ : ℝ) :
    totalRank (ratStar X ρ) = ∑ z : eligible X ρ, Module.finrank ℝ (span ℝ (star X ρ z : Set E)) :=
  Finset.sum_congr rfl fun z _ => finrank_ratStar hJ ρ z

end Rational

end SingleExponentialLIP
