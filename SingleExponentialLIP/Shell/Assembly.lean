import SingleExponentialLIP.Shell.Fibers

/-!
# Assembly of indexed point sets (§5.2: Eq. (28), the invariant (30) of Lemma 18, Corollary 2)

Section 5.2 of the paper combines transporters of fibers. The data `I` consist of label sets
`Y, Z`, pieces `P_y, P'_z` whose unions are `X, X'`, and sets `C_{yz} ⊆ Iso(P_y, P'_z)` of
piece isometries. For a label map `g` with `gY = Z`, `A_g(I)` is the set of `u ∈ Iso(X, X')`
with `u|⟨P_y⟩ ∈ C_{y, g y}` for all `y`, and `A(I) = ⋃_{g ∈ G} A_g(I)` (Eq. (28)).

Lemma 18 computes a set `D(I)` with `A(I) ⊆ D(I) ⊆ Iso(X, X')` (Eq. (30)) by recursion along a
balanced split `E = E₁ ⊥ E₂` invariant under a subgroup `H ≤ G` with a left transversal `R`.
This module proves the induction step of that recursion for an arbitrary split
(`assembled_subset_of_split`): if the first calls (on `E₂`, at each pair of `E₁`-labels) and the
second calls (on `E₁`, with the first-call outputs as pair cosets) satisfy the left inclusion of
(30), so does the merge of the second-call outputs over `R`. The right inclusion of (30) is
immediate (`assembled_subset`, and the second calls have the same point sets `X, X'`).

Corollary 2 applies Lemma 18 to the projection fibers of an intrinsic subspace with the full
fiber transporters and the full label transporter. Then `Iso(X, X') ⊆ A(I)`
(`pointTransporter_subset_assembled_fiberInstance`), so (30) forces `D(I) = Iso(X, X')`
(`eq_pointTransporter_of_sandwich`).

Label maps are isometries `SubIso L L` of a fixed label space `L`; as in the paper, a coset `γG`
of label maps is handled by relabeling the target with `γ⁻¹` (`relabel`, `fiberInstance`).

## Main definitions

* `SingleExponentialLIP.RestrictsTo u C`: `u|_W ∈ C`.
* `SingleExponentialLIP.IndexedPoints`: the data `I`.
* `IndexedPoints.admissible`, `IndexedPoints.assembled`: `A_g(I)` and `A(I)`.
* `IndexedPoints.relabel`, `IndexedPoints.firstCall`, `IndexedPoints.secondCall`: the instances
  of the recursive calls of Lemma 18.
* `fiberInstance`: the instance of Corollary 2.
-/

noncomputable section

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- `u|_W ∈ C`: some element of `C` agrees with `u` on `W`. -/
def RestrictsTo {V V' W W' : Submodule ℝ E} (u : SubIso V V') (C : Set (SubIso W W')) : Prop :=
  ∃ c ∈ C, ∀ x ∈ W, u x = c x

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A map whose restriction lies in a set of point isometries carries the points. -/
theorem RestrictsTo.carries {V V' : Submodule ℝ E} {u : SubIso V V'} {P P' : Finset E}
    {C : Set (SubIso (span ℝ (P : Set E)) (span ℝ (P' : Set E)))}
    (hC : C ⊆ pointTransporter P P') (h : RestrictsTo u C) :
    u.Carries (P : Set E) (P' : Set E) := by
  obtain ⟨c, hc, huc⟩ := h
  have hcar : c '' (P : Set E) = P' := hC hc
  change u '' (P : Set E) = P'
  rw [← hcar]
  exact Set.image_congr fun x hx => huc x (subset_span hx)

/-! ### Orthogonal splittings of the label space -/

omit [DecidableEq E] in
/-- For an orthogonal pair `E₁ ⟂ E₂`, the two projections decompose every vector of
`E₁ ⊔ E₂`. -/
theorem starProjection_add_starProjection_of_mem {E₁ E₂ : Submodule ℝ E}
    (hE : E₁ ⟂ E₂) {y : E}
    (hy : y ∈ E₁ ⊔ E₂) : E₁.starProjection y + E₂.starProjection y = y := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  have hb' : b ∈ E₁ᗮ := Submodule.isOrtho_iff_le.1 hE.symm hb
  have ha' : a ∈ E₂ᗮ := Submodule.isOrtho_iff_le.1 hE ha
  rw [map_add, map_add, starProjection_eq_self_iff.2 ha, starProjection_eq_self_iff.2 hb,
    (starProjection_apply_eq_zero_iff E₁).2 hb', (starProjection_apply_eq_zero_iff E₂).2 ha',
    add_zero, zero_add]

omit [DecidableEq E] in
/-- A label map preserving both summands of an orthogonal split commutes with the projections
on `E₁ ⊔ E₂`. -/
theorem starProjection_apply_comm {L E₁ E₂ : Submodule ℝ E} (hE : E₁ ⟂ E₂) {h : SubIso L L}
    (h₁ : ∀ x ∈ E₁, h x ∈ E₁) (h₂ : ∀ x ∈ E₂, h x ∈ E₂) {y : E} (hy : y ∈ E₁ ⊔ E₂) :
    E₁.starProjection (h y) = h (E₁.starProjection y) ∧
      E₂.starProjection (h y) = h (E₂.starProjection y) := by
  have hdec := starProjection_add_starProjection_of_mem hE hy
  have hy₁ : h (E₁.starProjection y) ∈ E₁ := h₁ _ (starProjection_apply_mem E₁ y)
  have hy₂ : h (E₂.starProjection y) ∈ E₂ := h₂ _ (starProjection_apply_mem E₂ y)
  have hhy : h y = h (E₁.starProjection y) + h (E₂.starProjection y) := by
    conv_lhs => rw [← hdec]
    exact h.map_add _ _
  rw [hhy, map_add, map_add, starProjection_eq_self_iff.2 hy₁, starProjection_eq_self_iff.2 hy₂,
    (starProjection_apply_eq_zero_iff E₁).2 (Submodule.isOrtho_iff_le.1 hE.symm hy₂),
    (starProjection_apply_eq_zero_iff E₂).2 (Submodule.isOrtho_iff_le.1 hE hy₁), add_zero,
    zero_add]
  exact ⟨rfl, rfl⟩

/-- The first-call labels of Lemma 18: `Y_a = {c ∈ E₂ : a + c ∈ Y}`, computed as
`π₂ {y ∈ Y : π₁ y = a}`. -/
def sliceLabels (E₁ E₂ : Submodule ℝ E) (Y : Finset E) (a : E) : Finset E :=
  (Y.filter fun y => E₁.starProjection y = a).image E₂.starProjection

/-- The first-call points of Lemma 18: `X_a = ⨆_{c ∈ Y_a} P_{a + c}`. -/
def slicePoints (E₁ E₂ : Submodule ℝ E) (Y : Finset E) (P : E → Finset E) (a : E) :
    Finset E :=
  (sliceLabels E₁ E₂ Y a).biUnion fun c => P (a + c)

theorem slicePoints_eq {E₁ E₂ : Submodule ℝ E} (hE : E₁ ⟂ E₂) {Y : Finset E} (hY : ∀ y ∈ Y, y ∈ E₁ ⊔ E₂)
    (P : E → Finset E) (a : E) :
    slicePoints E₁ E₂ Y P a = (Y.filter fun y => E₁.starProjection y = a).biUnion P := by
  ext x
  simp only [slicePoints, sliceLabels, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨c, ⟨y, ⟨hy, hya⟩, rfl⟩, hx⟩
    refine ⟨y, ⟨hy, hya⟩, ?_⟩
    rwa [← hya, starProjection_add_starProjection_of_mem hE (hY y hy)] at hx
  · rintro ⟨y, ⟨hy, hya⟩, hx⟩
    refine ⟨E₂.starProjection y, ⟨y, ⟨hy, hya⟩, rfl⟩, ?_⟩
    rwa [← hya, starProjection_add_starProjection_of_mem hE (hY y hy)]

theorem biUnion_slicePoints {E₁ E₂ : Submodule ℝ E} (hE : E₁ ⟂ E₂) {Y : Finset E} (hY : ∀ y ∈ Y, y ∈ E₁ ⊔ E₂)
    (P : E → Finset E) :
    (Y.image E₁.starProjection).biUnion (slicePoints E₁ E₂ Y P) = Y.biUnion P := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, slicePoints_eq hE hY, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨y₀, hy₀, rfl⟩, y, ⟨hy, -⟩, hx⟩
    exact ⟨y, hy, hx⟩
  · rintro ⟨y, hy, hx⟩
    exact ⟨E₁.starProjection y, ⟨y, hy, rfl⟩, y, ⟨hy, rfl⟩, hx⟩

theorem slicePoints_subset {E₁ E₂ : Submodule ℝ E} (hE : E₁ ⟂ E₂) {Y : Finset E}
    (hY : ∀ y ∈ Y, y ∈ E₁ ⊔ E₂) (P : E → Finset E) (a : E) :
    slicePoints E₁ E₂ Y P a ⊆ Y.biUnion P := by
  rw [slicePoints_eq hE hY P a]
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.1 hx
  exact Finset.mem_biUnion.2 ⟨y, (Finset.mem_filter.1 hy).1, hxy⟩

/-- The induced map of a split-preserving label map on the first-call labels:
`h Y_a = Z_{h a}` when `h Y = Z`. -/
theorem image_sliceLabels {L E₁ E₂ : Submodule ℝ E} (hE : E₁ ⟂ E₂) (hE₁L : E₁ ≤ L)
    {h : SubIso L L} (h₁ : ∀ x ∈ E₁, h x ∈ E₁) (h₂ : ∀ x ∈ E₂, h x ∈ E₂) {Y Z : Finset E}
    (hY : ∀ y ∈ Y, y ∈ E₁ ⊔ E₂) (hYZ : Y.image h = Z) {a : E} (ha : a ∈ E₁) :
    (sliceLabels E₁ E₂ Y a).image h = sliceLabels E₁ E₂ Z (h a) := by
  ext c'
  simp only [sliceLabels, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨y, ⟨hy, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨hc₁, hc₂⟩ := starProjection_apply_comm hE h₁ h₂ (hY y hy)
    exact ⟨h y, ⟨hYZ ▸ Finset.mem_image_of_mem _ hy, hc₁⟩, hc₂⟩
  · rintro ⟨z, ⟨hz, hza⟩, rfl⟩
    rw [← hYZ] at hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hc₁, hc₂⟩ := starProjection_apply_comm hE h₁ h₂ (hY y hy)
    have hya : E₁.starProjection y = a := by
      rw [hc₁] at hza
      exact h.injOn (hE₁L (starProjection_apply_mem E₁ y)) (hE₁L ha) hza
    exact ⟨E₂.starProjection y, ⟨y, ⟨hy, hya⟩, rfl⟩, hc₂.symm⟩

/-- An isometry carrying each piece `P_y` onto `P'_{h y}` carries the first-call points
`X_a` onto `X'_{h a}`. -/
theorem carries_slicePoints {L E₁ E₂ : Submodule ℝ E} (hE : E₁ ⟂ E₂) (hE₁L : E₁ ≤ L)
    {h : SubIso L L} (h₁ : ∀ x ∈ E₁, h x ∈ E₁) (h₂ : ∀ x ∈ E₂, h x ∈ E₂) {Y Z : Finset E}
    (hY : ∀ y ∈ Y, y ∈ E₁ ⊔ E₂) (hZ : ∀ z ∈ Z, z ∈ E₁ ⊔ E₂) (hYZ : Y.image h = Z)
    {P P' : E → Finset E} {V V' : Submodule ℝ E} {u : SubIso V V'}
    (hu : ∀ y ∈ Y, u.Carries (P y : Set E) (P' (h y) : Set E)) {a : E} (ha : a ∈ E₁) :
    u.Carries (slicePoints E₁ E₂ Y P a : Set E) (slicePoints E₁ E₂ Z P' (h a) : Set E) := by
  change u '' _ = _
  ext x
  simp only [Set.mem_image, Finset.mem_coe, slicePoints_eq hE hY, slicePoints_eq hE hZ,
    Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨x₀, ⟨y, ⟨hy, hya⟩, hx₀⟩, rfl⟩
    obtain ⟨hc₁, -⟩ := starProjection_apply_comm hE h₁ h₂ (hY y hy)
    refine ⟨h y, ⟨hYZ ▸ Finset.mem_image_of_mem _ hy, by rw [hc₁, hya]⟩, ?_⟩
    exact (hu y hy).mem (Finset.mem_coe.2 hx₀)
  · rintro ⟨z, ⟨hz, hza⟩, hx⟩
    rw [← hYZ] at hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hc₁, -⟩ := starProjection_apply_comm hE h₁ h₂ (hY y hy)
    have hya : E₁.starProjection y = a := by
      rw [hc₁] at hza
      exact h.injOn (hE₁L (starProjection_apply_mem E₁ y)) (hE₁L ha) hza
    have : x ∈ u '' (P y : Set E) := by
      have hc : u '' (P y : Set E) = P' (h y) := hu y hy
      rw [hc]
      exact hx
    obtain ⟨x₀, hx₀, rfl⟩ := this
    exact ⟨x₀, ⟨y, ⟨hy, hya⟩, hx₀⟩, rfl⟩

/-! ### The data of §5.2 -/

/-- The data `I` of §5.2: labels `Y, Z`, pieces `P_y, P'_z` whose unions are `X, X'`, and sets
`C_{yz} ⊆ Iso(P_y, P'_z)` of piece isometries. -/
structure IndexedPoints (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] where
  /-- The source labels `Y`. -/
  Y : Finset E
  /-- The target labels `Z`. -/
  Z : Finset E
  /-- The source pieces `P_y`. -/
  P : E → Finset E
  /-- The target pieces `P'_z`. -/
  P' : E → Finset E
  /-- The source points `X`. -/
  X : Finset E
  /-- The target points `X'`. -/
  X' : Finset E
  hX : X = Y.biUnion P
  hX' : X' = Z.biUnion P'
  /-- The pair cosets `C_{yz}`. -/
  C : (y z : E) → Set (SubIso (span ℝ (P y : Set E)) (span ℝ (P' z : Set E)))
  hC : ∀ y z, C y z ⊆ pointTransporter (P y) (P' z)

namespace IndexedPoints

variable {L : Submodule ℝ E} (I : IndexedPoints E)

/-- `A_g(I)` (Eq. (28)): the `u ∈ Iso(X, X')` with `u|⟨P_y⟩ ∈ C_{y, g y}` for all `y ∈ Y`, if
`g Y = Z`, and `∅` otherwise. -/
def admissible (g : SubIso L L) : Set (SubIso (span ℝ (I.X : Set E)) (span ℝ (I.X' : Set E))) :=
  {u | u ∈ pointTransporter I.X I.X' ∧ I.Y.image g = I.Z ∧
    ∀ y ∈ I.Y, RestrictsTo u (I.C y (g y))}

/-- `A(I) = ⋃_{g ∈ G} A_g(I)` (Eq. (28)). -/
def assembled (G : Set (SubIso L L)) :
    Set (SubIso (span ℝ (I.X : Set E)) (span ℝ (I.X' : Set E))) :=
  ⋃ g ∈ G, I.admissible g

omit [FiniteDimensional ℝ E] in
theorem admissible_subset (g : SubIso L L) : I.admissible g ⊆ pointTransporter I.X I.X' :=
  fun _ hu => hu.1

omit [FiniteDimensional ℝ E] in
/-- The right inclusion of (30) for `A(I)` itself. -/
theorem assembled_subset (G : Set (SubIso L L)) :
    I.assembled G ⊆ pointTransporter I.X I.X' :=
  Set.iUnion₂_subset fun g _ => I.admissible_subset g

omit [FiniteDimensional ℝ E] in
theorem mem_assembled {G : Set (SubIso L L)}
    {u : SubIso (span ℝ (I.X : Set E)) (span ℝ (I.X' : Set E))} :
    u ∈ I.assembled G ↔ ∃ g ∈ G, u ∈ I.admissible g := by
  simp only [assembled, Set.mem_iUnion, exists_prop]

omit [FiniteDimensional ℝ E] in
theorem mem_X_iff {x : E} : x ∈ I.X ↔ ∃ y ∈ I.Y, x ∈ I.P y := by
  rw [I.hX, Finset.mem_biUnion]

omit [FiniteDimensional ℝ E] in
theorem mem_X'_iff {x : E} : x ∈ I.X' ↔ ∃ z ∈ I.Z, x ∈ I.P' z := by
  rw [I.hX', Finset.mem_biUnion]

omit [FiniteDimensional ℝ E] in
/-- **Gluing exactness.** If `g Y = Z`, the piece conditions alone force `u ∈ Iso(X, X')`: `A_g(I)`
is the set specified by gluing the `C_{y, g y}` (Lemma 5), as used in the base case `w ≤ 1` of
Lemma 18. -/
theorem mem_admissible_iff {g : SubIso L L} (hg : I.Y.image g = I.Z)
    {u : SubIso (span ℝ (I.X : Set E)) (span ℝ (I.X' : Set E))} :
    u ∈ I.admissible g ↔ ∀ y ∈ I.Y, RestrictsTo u (I.C y (g y)) := by
  refine ⟨fun h => h.2.2, fun h => ⟨?_, hg, h⟩⟩
  change u '' (I.X : Set E) = I.X'
  ext x
  constructor
  · rintro ⟨x₀, hx₀, rfl⟩
    obtain ⟨y, hy, hxy⟩ := I.mem_X_iff.1 (Finset.mem_coe.1 hx₀)
    have hmem : u x₀ ∈ (I.P' (g y) : Set E) :=
      ((h y hy).carries (I.hC _ _)).mem (Finset.mem_coe.2 hxy)
    have hz : g y ∈ I.Z := hg ▸ Finset.mem_image_of_mem g hy
    exact Finset.mem_coe.2 (I.mem_X'_iff.2 ⟨g y, hz, hmem⟩)
  · intro hx
    obtain ⟨z, hz, hxz⟩ := I.mem_X'_iff.1 (Finset.mem_coe.1 hx)
    rw [← hg] at hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    have hcar : u '' (I.P y : Set E) = I.P' (g y) := (h y hy).carries (I.hC _ _)
    have : x ∈ u '' (I.P y : Set E) := by rw [hcar]; exact hxz
    obtain ⟨x₀, hx₀, rfl⟩ := this
    refine ⟨x₀, ?_, rfl⟩
    exact Finset.mem_coe.2 (I.mem_X_iff.2 ⟨y, hy, hx₀⟩)

/-! ### Relabeling the target -/

/-- Composition with a label map, on label sets in `L`. -/
theorem image_trans_eq_iff {Y Z : Finset E} (hY : ∀ y ∈ Y, y ∈ L) (hZ : ∀ z ∈ Z, z ∈ L)
    (h t : SubIso L L) : Y.image (h.trans t) = Z ↔ Y.image h = Z.image t.symm := by
  constructor
  · intro e
    rw [← e, Finset.image_image]
    apply Finset.image_congr
    intro y hy
    simp only [Function.comp_apply, SubIso.trans_apply]
    exact (t.symm_apply_apply (h.map_mem (hY y (Finset.mem_coe.1 hy)))).symm
  · intro e
    have h1 : Y.image (h.trans t) = (Y.image h).image t := by
      rw [Finset.image_image]
      rfl
    rw [h1, e, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := Z)]
    apply Finset.image_congr
    intro z hz
    simp only [Function.comp_apply, id]
    exact t.apply_symm_apply (hZ z (Finset.mem_coe.1 hz))

/-- Relabeling the target by a label map `t` (§5.2, after Eq. (28)): `Z^t = t⁻¹ Z`,
`P'^t_z = P'_{t z}` and `C^t_{yz} = C_{y, t z}`. The point sets are unchanged. -/
def relabel (t : SubIso L L) (hZ : ∀ z ∈ I.Z, z ∈ L) : IndexedPoints E where
  Y := I.Y
  Z := I.Z.image t.symm
  P := I.P
  P' := fun z => I.P' (t z)
  X := I.X
  X' := I.X'
  hX := I.hX
  hX' := by
    rw [I.hX']
    ext x
    rw [Finset.mem_biUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨z, hz, hx⟩
      refine ⟨t.symm z, Finset.mem_image_of_mem _ hz, ?_⟩
      rwa [t.apply_symm_apply (hZ z hz)]
    · rintro ⟨w, hw, hx⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨z, hz, by rwa [t.apply_symm_apply (hZ z hz)] at hx⟩
  C := fun y z => I.C y (t z)
  hC := fun y z => I.hC y (t z)

/-- `A_{t h}(I) = A_h(I^t)`: the witness `g = t h` for `I` is the witness `h` for the relabeled
instance. -/
theorem admissible_trans (t : SubIso L L) (hY : ∀ y ∈ I.Y, y ∈ L) (hZ : ∀ z ∈ I.Z, z ∈ L)
    (h : SubIso L L) : I.admissible (h.trans t) = (I.relabel t hZ).admissible h := by
  ext u
  exact and_congr Iff.rfl (and_congr (image_trans_eq_iff hY hZ h t) Iff.rfl)

theorem mem_of_mem_relabel_Z {t : SubIso L L} {hZ : ∀ z ∈ I.Z, z ∈ L} {M : Submodule ℝ E}
    (h : ∀ z ∈ I.Z, t.symm z ∈ M) : ∀ z ∈ (I.relabel t hZ).Z, z ∈ M := by
  intro z hz
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hz
  exact h z₀ hz₀

/-! ### The recursive calls of Lemma 18 -/

/-- The first recursive call of Lemma 18 at the `E₁`-labels `(a, a')`: labels `Y_a, Z_{a'}` in
`E₂`, pieces `P_{a + c}, P'_{a' + c'}` and pair cosets `C_{a + c, a' + c'}`. -/
def firstCall (E₁ E₂ : Submodule ℝ E) (a a' : E) : IndexedPoints E where
  Y := sliceLabels E₁ E₂ I.Y a
  Z := sliceLabels E₁ E₂ I.Z a'
  P := fun c => I.P (a + c)
  P' := fun c' => I.P' (a' + c')
  X := slicePoints E₁ E₂ I.Y I.P a
  X' := slicePoints E₁ E₂ I.Z I.P' a'
  hX := rfl
  hX' := rfl
  C := fun c c' => I.C (a + c) (a' + c')
  hC := fun c c' => I.hC (a + c) (a' + c')

/-- The second recursive call of Lemma 18: labels `π₁ Y, π₁ Z` in `E₁`, pieces `X_a, X'_{a'}`,
and the first-call outputs `D_{a a'}` as pair cosets. -/
def secondCall (E₁ E₂ : Submodule ℝ E) (hE : E₁ ⟂ E₂) (hY : ∀ y ∈ I.Y, y ∈ E₁ ⊔ E₂)
    (hZ : ∀ z ∈ I.Z, z ∈ E₁ ⊔ E₂)
    (D : (a a' : E) → Set (SubIso (span ℝ (slicePoints E₁ E₂ I.Y I.P a : Set E))
      (span ℝ (slicePoints E₁ E₂ I.Z I.P' a' : Set E))))
    (hD : ∀ a a', D a a' ⊆
      pointTransporter (slicePoints E₁ E₂ I.Y I.P a) (slicePoints E₁ E₂ I.Z I.P' a')) :
    IndexedPoints E where
  Y := I.Y.image E₁.starProjection
  Z := I.Z.image E₁.starProjection
  P := slicePoints E₁ E₂ I.Y I.P
  P' := slicePoints E₁ E₂ I.Z I.P'
  X := I.X
  X' := I.X'
  hX := by rw [biUnion_slicePoints hE hY, I.hX]
  hX' := by rw [biUnion_slicePoints hE hZ, I.hX']
  C := D
  hC := hD

/-- **Lemma 18, induction step for one witness.** Let `h` preserve both summands of an
orthogonal split `E₁ ⟂ E₂` of the label space. If every first call satisfies the left
inclusion of (30) for the witness `h`, then every `u ∈ A_h(I)` lies in `A_h` of the second call
built from the first-call outputs. -/
theorem admissible_subset_secondCall (E₁ E₂ : Submodule ℝ E) (hE : E₁ ⟂ E₂)
    (hE₁L : E₁ ≤ L) (hY : ∀ y ∈ I.Y, y ∈ E₁ ⊔ E₂) (hZ : ∀ z ∈ I.Z, z ∈ E₁ ⊔ E₂)
    {h : SubIso L L} (h₁ : ∀ x ∈ E₁, h x ∈ E₁) (h₂ : ∀ x ∈ E₂, h x ∈ E₂)
    (D : (a a' : E) → Set (SubIso (span ℝ (slicePoints E₁ E₂ I.Y I.P a : Set E))
      (span ℝ (slicePoints E₁ E₂ I.Z I.P' a' : Set E))))
    (hD : ∀ a a', D a a' ⊆
      pointTransporter (slicePoints E₁ E₂ I.Y I.P a) (slicePoints E₁ E₂ I.Z I.P' a'))
    (hD₁ : ∀ a ∈ I.Y.image E₁.starProjection, ∀ a' ∈ I.Z.image E₁.starProjection,
      (I.firstCall E₁ E₂ a a').admissible h ⊆ D a a') :
    I.admissible h ⊆ (I.secondCall E₁ E₂ hE hY hZ D hD).admissible h := by
  rintro u ⟨huX, hYZ, hpieces⟩
  have hcar : ∀ y ∈ I.Y, u.Carries (I.P y : Set E) (I.P' (h y) : Set E) :=
    fun y hy => (hpieces y hy).carries (I.hC _ _)
  refine ⟨huX, ?_, ?_⟩
  · change (I.Y.image E₁.starProjection).image h = I.Z.image E₁.starProjection
    rw [← hYZ, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro y hy
    exact ((starProjection_apply_comm hE h₁ h₂ (hY y (Finset.mem_coe.1 hy))).1).symm
  · intro a ha
    change RestrictsTo u (D a (h a))
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 ha
    set a := E₁.starProjection y₀ with ha_def
    have haE : a ∈ E₁ := starProjection_apply_mem E₁ y₀
    -- the restriction of `u` to the span of `X_a`
    have hsub : span ℝ (slicePoints E₁ E₂ I.Y I.P a : Set E) ≤ span ℝ (I.X : Set E) := by
      apply span_mono
      rw [I.hX]
      exact Finset.coe_subset.2 (slicePoints_subset hE hY I.P a)
    have hcarX : u.Carries (slicePoints E₁ E₂ I.Y I.P a : Set E)
        (slicePoints E₁ E₂ I.Z I.P' (h a) : Set E) :=
      carries_slicePoints hE hE₁L h₁ h₂ hY hZ hYZ hcar haE
    have hmap : (span ℝ (slicePoints E₁ E₂ I.Y I.P a : Set E)).map u.toLinearMap =
        span ℝ (slicePoints E₁ E₂ I.Z I.P' (h a) : Set E) := by
      rw [Submodule.map_span]
      exact congrArg (span ℝ) hcarX
    set v := u.restrict hsub hmap with hv_def
    have hvu : ∀ x ∈ span ℝ (slicePoints E₁ E₂ I.Y I.P a : Set E), v x = u x :=
      fun x hx => u.restrict_apply_of_mem hsub hmap hx
    refine ⟨v, ?_, fun x hx => (hvu x hx).symm⟩
    apply hD₁ a ha
    · -- `h a ∈ π₁ Z`
      have hz : h y₀ ∈ I.Z := hYZ ▸ Finset.mem_image_of_mem _ hy₀
      refine Finset.mem_image.2 ⟨h y₀, hz, ?_⟩
      exact (starProjection_apply_comm hE h₁ h₂ (hY y₀ hy₀)).1
    · -- `v ∈ A_h` of the first call at `(a, h a)`
      refine ⟨?_, ?_, ?_⟩
      · exact (Set.image_congr fun x hx => hvu x (subset_span hx)).trans hcarX
      · exact image_sliceLabels hE hE₁L h₁ h₂ hY hYZ haE
      · intro c hc
        change RestrictsTo v (I.C (a + c) (h a + h c))
        obtain ⟨y, hyf, rfl⟩ := Finset.mem_image.1 hc
        obtain ⟨hy, hya⟩ := Finset.mem_filter.1 hyf
        have e1 : a + E₂.starProjection y = y := by
          rw [← hya]
          exact starProjection_add_starProjection_of_mem hE (hY y hy)
        have e2 : h a + h (E₂.starProjection y) = h y := by
          rw [← h.map_add, e1]
        rw [e1, e2]
        obtain ⟨c₀, hc₀, huc₀⟩ := hpieces y hy
        refine ⟨c₀, hc₀, fun x hx => ?_⟩
        have hxa : x ∈ span ℝ (slicePoints E₁ E₂ I.Y I.P a : Set E) := by
          apply span_mono _ hx
          intro x' hx'
          rw [Finset.mem_coe, slicePoints_eq hE hY]
          exact Finset.mem_biUnion.2 ⟨y, Finset.mem_filter.2 ⟨hy, hya⟩, hx'⟩
        rw [hvu x hxa]
        exact huc₀ x hx

/-- **Lemma 18, induction step.** Let `G ⊆ R H` (every `g ∈ G` is `t h` with `t ∈ R`, `h ∈ H`),
let `H` preserve both summands of an orthogonal split `E₁ ⊥ E₂` of the current label space, and
compute, for each `t ∈ R`, the first calls `D_t(a, a')` and the second call `D_t` on the
relabeled instance `I^t`. If all recursive calls satisfy the left inclusion of (30), then
`A(I) ⊆ ⋃_{t ∈ R} D_t`; any merge containing this union satisfies the left inclusion of (30)
for `I`. -/
theorem assembled_subset_of_split {G H R : Set (SubIso L L)}
    (hG : ∀ g ∈ G, ∃ t ∈ R, ∃ h ∈ H, g = h.trans t)
    (hYL : ∀ y ∈ I.Y, y ∈ L) (hZL : ∀ z ∈ I.Z, z ∈ L)
    (E₁ E₂ : Submodule ℝ E) (hE : E₁ ⟂ E₂) (hE₁L : E₁ ≤ L)
    (hY : ∀ y ∈ I.Y, y ∈ E₁ ⊔ E₂) (hZ : ∀ t ∈ R, ∀ z ∈ I.Z, t.symm z ∈ E₁ ⊔ E₂)
    (hH : ∀ h ∈ H, (∀ x ∈ E₁, h x ∈ E₁) ∧ (∀ x ∈ E₂, h x ∈ E₂))
    (D : (t : SubIso L L) → (a a' : E) →
      Set (SubIso (span ℝ (slicePoints E₁ E₂ I.Y I.P a : Set E))
        (span ℝ (slicePoints E₁ E₂ (I.relabel t hZL).Z (I.relabel t hZL).P' a' : Set E))))
    (hD : ∀ t a a', D t a a' ⊆ pointTransporter (slicePoints E₁ E₂ I.Y I.P a)
      (slicePoints E₁ E₂ (I.relabel t hZL).Z (I.relabel t hZL).P' a'))
    (hD₁ : ∀ t ∈ R, ∀ a ∈ I.Y.image E₁.starProjection,
      ∀ a' ∈ (I.relabel t hZL).Z.image E₁.starProjection,
        ((I.relabel t hZL).firstCall E₁ E₂ a a').assembled H ⊆ D t a a')
    (D₂ : SubIso L L → Set (SubIso (span ℝ (I.X : Set E)) (span ℝ (I.X' : Set E))))
    (hD₂ : ∀ t (ht : t ∈ R), ((I.relabel t hZL).secondCall E₁ E₂ hE hY
      (I.mem_of_mem_relabel_Z (hZ t ht)) (D t) (hD t)).assembled H ⊆ D₂ t) :
    I.assembled G ⊆ ⋃ t ∈ R, D₂ t := by
  intro u hu
  obtain ⟨g, hg, hug⟩ := I.mem_assembled.1 hu
  obtain ⟨t, ht, h, hh, rfl⟩ := hG g hg
  rw [I.admissible_trans t hYL hZL h] at hug
  refine Set.mem_iUnion₂.2 ⟨t, ht, hD₂ t ht ?_⟩
  refine Set.mem_iUnion₂.2 ⟨h, hh, ?_⟩
  refine (I.relabel t hZL).admissible_subset_secondCall E₁ E₂ hE hE₁L hY
    (I.mem_of_mem_relabel_Z (hZ t ht)) (hH h hh).1 (hH h hh).2 (D t) (hD t) ?_ hug
  intro a ha a' ha'
  exact (Set.subset_iUnion₂ (s := fun h _ => ((I.relabel t hZL).firstCall E₁ E₂ a a').admissible h)
    h hh).trans (hD₁ t ht a ha a' ha')

omit [FiniteDimensional ℝ E] in
/-- The sandwich: if `Iso(X, X') ⊆ A(I)`, every `D` satisfying (30) equals `Iso(X, X')`. -/
theorem eq_pointTransporter_of_sandwich {G : Set (SubIso L L)}
    {D : Set (SubIso (span ℝ (I.X : Set E)) (span ℝ (I.X' : Set E)))}
    (hAD : I.assembled G ⊆ D) (hD : D ⊆ pointTransporter I.X I.X')
    (hIso : pointTransporter I.X I.X' ⊆ I.assembled G) : D = pointTransporter I.X I.X' :=
  hD.antisymm (hIso.trans hAD)

end IndexedPoints

/-! ### Corollary 2 -/

theorem labels_subset (C : Submodule ℝ E) (X : Finset E) :
    ∀ y ∈ labels C X, y ∈ C := by
  intro y hy
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
  exact starProjection_apply_mem C x

/-- The instance of Corollary 2: labels `Y = π_C X`, target labels `γ⁻¹ Y'` relabeled by a label
isometry `γ : ⟨Y⟩ → ⟨Y'⟩`, the projection fibers as pieces, and the full fiber transporters as
pair cosets. -/
def fiberInstance (C C' : Submodule ℝ E) (X X' : Finset E)
    (γ : SubIso (span ℝ (labels C X : Set E)) (span ℝ (labels C' X' : Set E))) :
    IndexedPoints E where
  Y := labels C X
  Z := (labels C' X').image γ.symm
  P := fiber C X
  P' := fun z => fiber C' X' (γ z)
  X := X
  X' := X'
  hX := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · intro hx
      exact ⟨C.starProjection x, Finset.mem_image_of_mem _ hx, mem_fiber_iff.2 ⟨hx, rfl⟩⟩
    · rintro ⟨y, -, hx⟩
      exact fiber_subset C X y hx
  hX' := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · intro hx
      have hl : C'.starProjection x ∈ labels C' X' := Finset.mem_image_of_mem _ hx
      refine ⟨γ.symm (C'.starProjection x), Finset.mem_image_of_mem _ hl, ?_⟩
      rw [γ.apply_symm_apply (subset_span hl)]
      exact mem_fiber_iff.2 ⟨hx, rfl⟩
    · rintro ⟨z, -, hx⟩
      exact fiber_subset C' X' _ hx
  C := fun y z => pointTransporter (fiber C X y) (fiber C' X' (γ z))
  hC := fun _ _ => subset_rfl

/-- The label witnesses of Corollary 2: `γ⁻¹ Iso(Y, Y') = Aut(Y)`, as maps of `⟨Y⟩`. -/
def fiberWitnesses (C C' : Submodule ℝ E) (X X' : Finset E)
    (γ : SubIso (span ℝ (labels C X : Set E)) (span ℝ (labels C' X' : Set E))) :
    Set (SubIso (span ℝ (labels C X : Set E)) (span ℝ (labels C X : Set E))) :=
  {k | ∃ g ∈ pointTransporter (labels C X) (labels C' X'), k = g.trans γ.symm}

/-- **Corollary 2.** If every `u ∈ Iso(X, X')` maps `C ≤ ⟨X⟩` onto `C' ≤ ⟨X'⟩`, then with the full
fiber transporters and the full label transporter, `Iso(X, X') ⊆ A(I)`. Consequently every
`D(I)` satisfying (30) equals `Iso(X, X')` (`IndexedPoints.eq_pointTransporter_of_sandwich`). -/
theorem pointTransporter_subset_assembled_fiberInstance {C C' : Submodule ℝ E}
    {X X' : Finset E} (hCV : C ≤ span ℝ (X : Set E)) (hC'V : C' ≤ span ℝ (X' : Set E))
    (hint : ∀ u ∈ pointTransporter X X', C.map u.toLinearMap = C')
    (γ : SubIso (span ℝ (labels C X : Set E)) (span ℝ (labels C' X' : Set E))) :
    pointTransporter X X' ⊆
      (fiberInstance C C' X X' γ).assembled (fiberWitnesses C C' X X' γ) := by
  intro u hu
  have hmap := hint u hu
  have hg := restrict_mem_pointTransporter_labels hCV hC'V hu hmap
  set g := (u.restrict hCV hmap).congr (span_labels hCV).symm (span_labels hC'V).symm with hg_def
  have hgu : ∀ y ∈ C, g y = u y := fun y hy => by
    rw [hg_def, SubIso.congr_apply, u.restrict_apply_of_mem hCV hmap hy]
  refine Set.mem_iUnion₂.2 ⟨g.trans γ.symm, ⟨g, hg, rfl⟩, hu, ?_, ?_⟩
  · change (labels C X).image (g.trans γ.symm) = (labels C' X').image γ.symm
    have h1 : (labels C X).image (g.trans γ.symm) = ((labels C X).image g).image γ.symm := by
      rw [Finset.image_image]
      rfl
    exact h1.trans (congrArg (Finset.image γ.symm) (image_eq_of_mem_pointTransporter hg))
  · intro y hy
    change RestrictsTo u (pointTransporter (fiber C X y) (fiber C' X' (γ ((g.trans γ.symm) y))))
    have hyC : y ∈ C := labels_subset C X y hy
    have hgy : g y ∈ span ℝ (labels C' X' : Set E) := g.map_mem (subset_span hy)
    have e : γ ((g.trans γ.symm) y) = u y := by
      rw [SubIso.trans_apply, γ.apply_symm_apply hgy, hgu y hyC]
    rw [e]
    have hcar := carries_fiber hCV hu hmap y hyC
    have hsub : span ℝ (fiber C X y : Set E) ≤ span ℝ (X : Set E) :=
      span_mono (Finset.coe_subset.2 (fiber_subset C X y))
    have hmap' : (span ℝ (fiber C X y : Set E)).map u.toLinearMap =
        span ℝ (fiber C' X' (u y) : Set E) := by
      rw [Submodule.map_span]
      exact congrArg (span ℝ) hcar
    refine ⟨u.restrict hsub hmap', ?_, fun x hx => (u.restrict_apply_of_mem hsub hmap' hx).symm⟩
    exact (Set.image_congr fun x hx => u.restrict_apply_of_mem hsub hmap' (subset_span hx)).trans
      hcar

end SingleExponentialLIP
