import SingleExponentialLIP.Geometry.SubspaceIso
import SingleExponentialLIP.Geometry.PointIso

/-!
# Gluing isometries of pieces (Lemma 5)

Lemma 5 of the paper (*Gluing specified pieces*) computes, for finite point sets `P_i, P'_i` and
sets `C_i` of isometries `⟨P_i⟩ → ⟨P'_i⟩`, the set of isometries `f : V → V'` of the sums
`V = Σ ⟨P_i⟩`, `V' = Σ ⟨P'_i⟩` with `f|V_i ∈ C_i` for all `i`. Its mathematical content, proved
here, is that a family `(f_i)` of isometries of the pieces is the family of restrictions of one
isometry `f : V → V'` exactly when the `f_i` preserve all cross inner products
`⟪f_i x, f_j y⟫ = ⟪x, y⟫` (`x ∈ P_i`, `y ∈ P_j`), and that `f` is then unique.

The paper's proof glues two pieces at a time through the external orthogonal sum `V_1 ⊕ V_2` and
the addition map `a(v, w) = v + w`, and iterates. Here all pieces are glued at once: the points of
all pieces form one finite family, their images under the `f_i` form a second family with the same
Gram matrix, and two finite families with equal Gram matrices are related by a unique isometry of
their spans (`exists_subIso_of_inner_eq`). The pieces are indexed by a finset `Y`; the sums of the
piece spans are the spans of the unions `Y.biUnion P` and `Y.biUnion P'`.

The algorithmic part of Lemma 5 (compact cosets, the comparison of cross-product records by
Corollary 1, and the `2^{O(d)} poly(N)` bound) is not treated in this module.

## Main results

* `SingleExponentialLIP.exists_subIso_of_inner_eq`: two finite families with equal Gram matrices
  are related by an isometry of their spans, unique by
  `SingleExponentialLIP.existsUnique_subIso_of_inner_eq`.
* `SingleExponentialLIP.SubIso.ext_of_eqOn_span`: isometries of a span agreeing on a spanning set
  are equal.
* `SingleExponentialLIP.exists_glue` (Lemma 5, gluing): isometries of the pieces preserving all
  cross inner products are the restrictions of one isometry of the sums.
* `SingleExponentialLIP.glue_unique` (Lemma 5, uniqueness): an isometry of the sum is determined
  by its restrictions to the pieces.
* `SingleExponentialLIP.inner_restrict_eq` (Lemma 5, necessity): the restrictions of an isometry
  of the sum preserve cross inner products. `SingleExponentialLIP.exists_glue_iff` combines the
  two directions.
* `SingleExponentialLIP.carries_biUnion_of_restrict`: if each piece isometry carries `P_i` onto
  `P'_i`, then the glued isometry carries the union onto the union.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Extension of Gram-preserving families -/

omit [FiniteDimensional ℝ E] in
/-- Linear combinations of two finite families with equal Gram matrices, taken with the same
coefficients, have equal inner products. -/
theorem inner_linearCombination_eq_of_inner_eq {ι : Type*} [Fintype ι] {v w : ι → E}
    (h : ∀ i j, ⟪w i, w j⟫ = ⟪v i, v j⟫) (c d : ι → ℝ) :
    ⟪Fintype.linearCombination ℝ w c, Fintype.linearCombination ℝ w d⟫ =
      ⟪Fintype.linearCombination ℝ v c, Fintype.linearCombination ℝ v d⟫ := by
  simp only [Fintype.linearCombination_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, h]

/-- **Extension of Gram-preserving families.** Two finite families with equal Gram matrices are
related by a unique isometry of their spans. -/
theorem exists_subIso_of_inner_eq {ι : Type*} [Fintype ι] (v w : ι → E)
    (h : ∀ i j, ⟪w i, w j⟫ = ⟪v i, v j⟫) :
    ∃ u : SubIso (span ℝ (Set.range v)) (span ℝ (Set.range w)), ∀ i, u (v i) = w i := by
  classical
  -- the coefficient maps `c ↦ Σ c i • v i` and `c ↦ Σ c i • w i`, onto the two spans
  let L := Fintype.linearCombination ℝ v
  let L' := Fintype.linearCombination ℝ w
  have hinner : ∀ c d, ⟪L' c, L' d⟫ = ⟪L c, L d⟫ := inner_linearCombination_eq_of_inner_eq h
  have hmem : ∀ c, L c ∈ span ℝ (Set.range v) := fun c => by
    rw [← Fintype.range_linearCombination]
    exact LinearMap.mem_range_self L c
  have hmem' : ∀ c, L' c ∈ span ℝ (Set.range w) := fun c => by
    rw [← Fintype.range_linearCombination]
    exact LinearMap.mem_range_self L' c
  let L₀ : (ι → ℝ) →ₗ[ℝ] span ℝ (Set.range v) := L.codRestrict _ hmem
  let L₀' : (ι → ℝ) →ₗ[ℝ] span ℝ (Set.range w) := L'.codRestrict _ hmem'
  have hsurj : Function.Surjective L₀ := by
    rintro ⟨y, hy⟩
    rw [← Fintype.range_linearCombination] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨c, rfl⟩
  have hsurj' : Function.Surjective L₀' := by
    rintro ⟨y, hy⟩
    rw [← Fintype.range_linearCombination] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨c, rfl⟩
  -- equal Gram matrices give equal kernels: `‖Σ c i • w i‖² = ‖Σ c i • v i‖²`
  have hker : LinearMap.ker L₀ ≤ LinearMap.ker L₀' := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have h0 : L c = 0 := congrArg Subtype.val hc
    have h1 : ⟪L' c, L' c⟫ = 0 := by rw [hinner, h0, inner_zero_left]
    exact Subtype.ext (inner_self_eq_zero.mp h1)
  -- the induced map of the spans, `Σ c i • v i ↦ Σ c i • w i`
  let g : span ℝ (Set.range v) →ₗ[ℝ] span ℝ (Set.range w) :=
    ((LinearMap.ker L₀).liftQ L₀' hker).comp
      (L₀.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hg : ∀ c, g (L₀ c) = L₀' c := by
    intro c
    have : (L₀.quotKerEquivOfSurjective hsurj).symm (L₀ c) =
        Submodule.Quotient.mk (p := LinearMap.ker L₀) c := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, this, Submodule.liftQ_apply]
  have hginner : ∀ y z, ⟪g y, g z⟫ = ⟪y, z⟫ := by
    intro y z
    obtain ⟨c, rfl⟩ := hsurj y
    obtain ⟨d, rfl⟩ := hsurj z
    rw [hg, hg, Submodule.coe_inner, Submodule.coe_inner]
    exact hinner c d
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 : ⟪y, y⟫ = 0 := by rw [← hginner, hy, inner_zero_left]
    exact inner_self_eq_zero.mp h1
  have hsurjg : Function.Surjective g := by
    intro y'
    obtain ⟨c, rfl⟩ := hsurj' y'
    exact ⟨L₀ c, hg c⟩
  let e : span ℝ (Set.range v) ≃ₗ[ℝ] span ℝ (Set.range w) :=
    LinearEquiv.ofBijective g ⟨hinj, hsurjg⟩
  refine ⟨SubIso.ofLinearIsometryEquiv (e.isometryOfInner hginner), fun i => ?_⟩
  have hvi : v i ∈ span ℝ (Set.range v) := subset_span (Set.mem_range_self i)
  rw [SubIso.ofLinearIsometryEquiv_apply_of_mem _ hvi]
  have hx : (⟨v i, hvi⟩ : span ℝ (Set.range v)) = L₀ (Pi.single i 1) := by
    apply Subtype.ext
    simp only [L₀, LinearMap.codRestrict_apply, L, Fintype.linearCombination_apply_single,
      one_smul]
  have hx' : ((L₀' (Pi.single i 1)) : E) = w i := by
    simp only [L₀', LinearMap.codRestrict_apply, L', Fintype.linearCombination_apply_single,
      one_smul]
  change ((g ⟨v i, hvi⟩) : E) = w i
  rw [hx, hg, hx']

/-- Isometries of a span agreeing on a spanning set are equal. -/
theorem SubIso.ext_of_eqOn_span {S : Set E} {V' : Submodule ℝ E}
    {u u' : SubIso (span ℝ S) V'} (h : ∀ x ∈ S, u x = u' x) : u = u' :=
  SubIso.ext fun _ hx => LinearMap.eqOn_span (f := u.toLinearMap) (g := u'.toLinearMap) h hx

/-- The isometry of `exists_subIso_of_inner_eq` is unique. -/
theorem existsUnique_subIso_of_inner_eq {ι : Type*} [Fintype ι] (v w : ι → E)
    (h : ∀ i j, ⟪w i, w j⟫ = ⟪v i, v j⟫) :
    ∃! u : SubIso (span ℝ (Set.range v)) (span ℝ (Set.range w)), ∀ i, u (v i) = w i := by
  obtain ⟨u, hu⟩ := exists_subIso_of_inner_eq v w h
  refine ⟨u, hu, fun u' hu' => SubIso.ext_of_eqOn_span ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [hu, hu']

/-! ### Gluing (Lemma 5) -/

variable [DecidableEq E]

/-- **Lemma 5, gluing.** Isometries of the piece spans preserving all cross inner products are
the restrictions of one isometry of the sums. -/
theorem exists_glue {κ : Type*} (Y : Finset κ) (P P' : κ → Finset E)
    (f : ∀ y, SubIso (span ℝ (P y : Set E)) (span ℝ (P' y : Set E)))
    (hf : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ x ∈ P y, ∀ x' ∈ P y', ⟪f y x, f y' x'⟫ = ⟪x, x'⟫) :
    ∃ u : SubIso (span ℝ (Y.biUnion P : Set E)) (span ℝ (Y.biUnion P' : Set E)),
      ∀ y ∈ Y, ∀ x ∈ span ℝ (P y : Set E), u x = f y x := by
  -- all points of all pieces, and their images under the piece isometries
  let v : (Σ y : Y, P y.1) → E := fun p => p.2.1
  let w : (Σ y : Y, P y.1) → E := fun p => f p.1.1 p.2.1
  obtain ⟨u, hu⟩ := exists_subIso_of_inner_eq v w
    (fun p q => hf _ p.1.2 _ q.1.2 _ p.2.2 _ q.2.2)
  have hv : span ℝ (Set.range v) = span ℝ (Y.biUnion P : Set E) := by
    congr 1
    ext x
    constructor
    · rintro ⟨⟨⟨y, hy⟩, ⟨x', hx'⟩⟩, rfl⟩
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨y, hy, hx'⟩)
    · intro hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
      exact ⟨⟨⟨y, hy⟩, ⟨x, hxy⟩⟩, rfl⟩
  have hw : span ℝ (Set.range w) = span ℝ (Y.biUnion P' : Set E) := by
    apply le_antisymm
    · -- each image point lies in the span of its target piece
      rw [span_le]
      rintro _ ⟨⟨⟨y, hy⟩, ⟨x, hx⟩⟩, rfl⟩
      have h1 : f y x ∈ span ℝ (P' y : Set E) := (f y).map_mem (subset_span hx)
      exact span_mono (fun z hz => Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨y, hy, hz⟩)) h1
    · -- each target point is the image of a point of the source piece span
      rw [span_le]
      intro x' hx'
      obtain ⟨y, hy, hx'y⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx')
      obtain ⟨x, hx, rfl⟩ := (f y).surj (subset_span hx'y)
      have hle : span ℝ (P y : Set E) ≤ (span ℝ (Set.range w)).comap (f y).toLinearMap := by
        rw [span_le]
        intro z hz
        rw [SetLike.mem_coe, mem_comap]
        exact subset_span ⟨⟨⟨y, hy⟩, ⟨z, hz⟩⟩, rfl⟩
      exact hle hx
  refine ⟨u.congr hv hw, fun y hy x hx => ?_⟩
  rw [SubIso.congr_apply]
  exact LinearMap.eqOn_span (f := u.toLinearMap) (g := (f y).toLinearMap)
    (fun z hz => hu ⟨⟨y, hy⟩, ⟨z, hz⟩⟩) hx

/-- **Lemma 5, uniqueness.** An isometry of the sum is determined by its restrictions. -/
theorem glue_unique {κ : Type*} (Y : Finset κ) (P : κ → Finset E) {V' : Submodule ℝ E}
    {u u' : SubIso (span ℝ (Y.biUnion P : Set E)) V'}
    (h : ∀ y ∈ Y, ∀ x ∈ P y, u x = u' x) : u = u' := by
  apply SubIso.ext_of_eqOn_span
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
  exact h y hy x hxy

omit [FiniteDimensional ℝ E] in
/-- **Lemma 5, necessity.** The restrictions of an isometry of the sum preserve cross inner
products. -/
theorem inner_restrict_eq {κ : Type*} (Y : Finset κ) (P P' : κ → Finset E)
    (u : SubIso (span ℝ (Y.biUnion P : Set E)) (span ℝ (Y.biUnion P' : Set E)))
    (f : ∀ y, SubIso (span ℝ (P y : Set E)) (span ℝ (P' y : Set E)))
    (hu : ∀ y ∈ Y, ∀ x ∈ span ℝ (P y : Set E), u x = f y x) :
    ∀ y ∈ Y, ∀ y' ∈ Y, ∀ x ∈ P y, ∀ x' ∈ P y', ⟪f y x, f y' x'⟫ = ⟪x, x'⟫ := by
  intro y hy y' hy' x hx x' hx'
  have hmem : ∀ {t : κ} {z : E}, t ∈ Y → z ∈ P t → z ∈ span ℝ (Y.biUnion P : Set E) :=
    fun ht hz => subset_span (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨_, ht, hz⟩))
  rw [← hu y hy x (subset_span hx), ← hu y' hy' x' (subset_span hx')]
  exact u.inner_map (hmem hy hx) (hmem hy' hx')

/-- **Lemma 5.** A family of isometries of the pieces is the family of restrictions of an isometry
of the sums exactly when it preserves all cross inner products. -/
theorem exists_glue_iff {κ : Type*} (Y : Finset κ) (P P' : κ → Finset E)
    (f : ∀ y, SubIso (span ℝ (P y : Set E)) (span ℝ (P' y : Set E))) :
    (∃ u : SubIso (span ℝ (Y.biUnion P : Set E)) (span ℝ (Y.biUnion P' : Set E)),
        ∀ y ∈ Y, ∀ x ∈ span ℝ (P y : Set E), u x = f y x) ↔
      ∀ y ∈ Y, ∀ y' ∈ Y, ∀ x ∈ P y, ∀ x' ∈ P y', ⟪f y x, f y' x'⟫ = ⟪x, x'⟫ :=
  ⟨fun ⟨u, hu⟩ => inner_restrict_eq Y P P' u f hu, exists_glue Y P P' f⟩

omit [FiniteDimensional ℝ E] in
/-- Restricting the glued isometry: if `u` agrees with `f y` on each piece span and each `f y`
carries `P y` onto `P' y`, then `u` carries the union onto the union. -/
theorem carries_biUnion_of_restrict {κ : Type*} (Y : Finset κ) (P P' : κ → Finset E)
    (u : SubIso (span ℝ (Y.biUnion P : Set E)) (span ℝ (Y.biUnion P' : Set E)))
    (f : ∀ y, SubIso (span ℝ (P y : Set E)) (span ℝ (P' y : Set E)))
    (hu : ∀ y ∈ Y, ∀ x ∈ span ℝ (P y : Set E), u x = f y x)
    (hf : ∀ y ∈ Y, (f y).Carries (P y : Set E) (P' y : Set E)) :
    u.Carries (Y.biUnion P : Set E) (Y.biUnion P' : Set E) := by
  unfold SubIso.Carries
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    rw [hu y hy x (subset_span hxy)]
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨y, hy, (hf y hy).mem hxy⟩)
  · intro hz
    obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hz)
    have hc : ⇑(f y) '' (P y : Set E) = (P' y : Set E) := hf y hy
    have hz' : z ∈ ⇑(f y) '' (P y : Set E) := by
      rw [hc]
      exact hzy
    obtain ⟨x, hx, rfl⟩ := hz'
    exact ⟨x, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨y, hy, hx⟩), hu y hy x (subset_span hx)⟩

end SingleExponentialLIP
