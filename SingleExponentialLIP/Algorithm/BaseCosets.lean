import SingleExponentialLIP.Algorithm.Cosets
import SingleExponentialLIP.Algorithm.GramGraph
import SingleExponentialLIP.Algorithm.ShellData
import SingleExponentialLIP.Algorithm.Lattices

/-!
# Compact cosets of the base cases and of the centering `R_D` (Step 1 of `Shell_D`, Lemma 4)

The finite comparison `Shell_D(X, X')` of §3.3 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors* returns compact cosets `CosetF` over a basis of the lattice
`ℤX` spanned by the configuration. This module produces such cosets in the two places where they
are built from scratch, and proves them correct against the transporter `Iso(X, X')`
(`pointTransporter`) of the realized configurations.

## Step 1: from point bijections to a compact coset

`gramTransporter` (`Algorithm/GramGraph.lean`, [Bab16]) returns a Gram isomorphism
`σ : Fin A ≃ Fin A'` and generators `S` of the Gram automorphism group, as permutations of the
point indices. `pointCoset H X X' σ S` converts them into a compact coset over the basis
`s = spanBasis H X` of `ℤX` ([KB79], Lemma 1):

* every basis vector is written `sᵢ = Σⱼ cⱼ Xⱼ` with rational coefficients found by exact solving
  (`pointCoeffs`), and its image is `Σⱼ cⱼ X'_{σ j}` (`pointMap`);
* every permutation `π ∈ S` gives the matrix in the basis `s` of the induced map
  `sᵢ ↦ Σⱼ cⱼ X_{π j}`, an element of `GL_d(ℤ)` computed by `relGL` (both coordinate matrices are
  found by exact solving; the inverse is the matrix of the map induced by `π⁻¹`). It is integral
  because the induced map preserves `ℤX` (`exists_gl_eq_pointMap`).

The induced maps are well defined because Gram isomorphisms preserve all linear relations among
the points (`preservesRelations_of_form`: equality of the Gram matrices gives equality of the
squared norms of all combinations). `baseCaseF` is Step 1's base case: reject unequal cardinalities,
return the unique zero-space map (`zeroCosetF`) for `A ≤ 1` ("a centered singleton is `{0}`"), and
otherwise convert the output of `gramTransporter`.

## `R_D` (§3, Lemma 4)

`centerExtend C o o'` extends a compact coset `C` of the centered configurations, over a basis of
`ℤ(F − o_F)`, by `o_F ↦ o_{F'}` on the orthogonal center line: the basis gets `o_F` appended (when
`o_F ≠ 0`), the images get `o_{F'}`, and the generators are extended by the identity on the line
(the orthogonal product `C.prod (lineCosetF o o')`). `rD shell G G' F F'` returns `none` for
unequal sizes or unequal squared center norms, and otherwise extends the result of the comparison
`shell` of the centered configurations (`centerF`, `centeredF` of `Algorithm/ShellData.lean`).

## Main results

* `ComputesTransporter b b' G G' P P' r`: `r` is `none` exactly when `Iso(P, P') = ∅`, and a
  returned coset is valid and realizes `Iso(P, P')`.
* Lemma 4 for isometries of subspaces (`mem_pointTransporter_iff_centered`): `u ∈ Iso(P, P')`
  exactly when `u o_P = o_{P'}` and `u` agrees on `⟨P − o_P⟩` with an element of
  `Iso(P − o_P, P' − o_{P'})`; with `apply_center_of_mem_pointTransporter` (isometries of
  configurations send center to center) and `span_eq_span_centered_sup`
  (`⟨P⟩ = ⟨P − o_P⟩ + ⟨o_P⟩`).
* Step 1: `valid_pointCoset`, `realizes_pointCoset` (the output of `pointCoset` on the data of
  `gramTransporter` realizes `Iso(X, X')`), and `computesTransporter_baseCaseF`.
* `R_D`: `valid_centerExtend`, `realizes_centerExtend` (Lemma 4's bijection: from a coset realizing
  `Iso(F − o_F, F' − o_{F'})` to one realizing `Iso(F, F')`), the soundness of the rejections
  (`pointTransporter_eq_empty_of_length_ne`, `pointTransporter_eq_empty_of_form_centerF_ne`) and
  `computesTransporter_rD`.

## Implementation notes

* Realizations follow the Level-F conventions: real families `b`, `b'` with Gram matrices `G`, `G'`,
  linearly independent; the centering also needs rational forms containing them (for
  `realize_centerF`).
* The base case `A ≤ 1` returns the zero-space map, as in the paper; its correctness needs the
  configurations to be centered (`center X = 0`, which holds for all configurations of `Shell_D`
  by (5)). For `A ≥ 2` no such hypothesis is used.
* If `C` is over a basis of `ℤ(F − o_F)`, then `centerExtend C o_F o_{F'}` is over a basis of
  `ℤ(F − o_F) ⊕ ℤ o_F`, which contains `ℤF` and can be strictly larger (for `F = {e₁, e₂}`
  orthonormal it has index `2` over `ℤF`). To obtain a coset over a basis of `ℤF`, apply
  `CosetF.rebase`; that it succeeds (the generators act as automorphisms of `F`) is not proved
  here.
* Lemma 4 is used here without the sphere hypothesis: the bijection of transporters holds for all
  finite sets (`mem_pointTransporter_iff_centered`); equal center norms are only needed for the
  validity of the extended coset.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

/-! ### Lemma 4 for isometries of subspaces -/

section Centering

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The direction `D_F` of a finite set lies in its span. -/
private theorem direction_le_span (F : Finset E) : direction F ≤ span ℝ (F : Set E) := by
  rw [direction, vectorSpan_def, span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  show x - y ∈ span ℝ (F : Set E)
  exact sub_mem (subset_span hx) (subset_span hy)

/-- The center `o_F` lies in the span of `F`. -/
private theorem center_mem_span (F : Finset E) : center F ∈ span ℝ (F : Set E) := by
  rcases F.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, center_empty]
    exact zero_mem _
  · rw [center_eq_of_mem hx]
    exact sub_mem (subset_span hx) (direction_le_span F (starProjection_apply_mem _ x))

/-- The centered points lie in the span of `F`. -/
private theorem centered_subset_span (F : Finset E) : (centered F : Set E) ⊆ span ℝ (F : Set E) := by
  intro y hy
  have hyF := mem_centered_iff.1 (Finset.mem_coe.1 hy)
  have e : y = (y + center F) - center F := (add_sub_cancel_right y (center F)).symm
  rw [e]
  exact sub_mem (subset_span hyF) (center_mem_span F)

/-- `⟨F − o_F⟩ ≤ ⟨F⟩`. -/
private theorem span_centered_le_span (F : Finset E) :
    span ℝ (centered F : Set E) ≤ span ℝ (F : Set E) :=
  span_le.2 (centered_subset_span F)

/-- `⟨F − o_F⟩ ≤ D_F` (Lemma 4: in fact they are equal). -/
private theorem span_centered_le_direction (F : Finset E) :
    span ℝ (centered F : Set E) ≤ direction F := by
  rw [span_le]
  intro y hy
  have hyF := mem_centered_iff.1 (Finset.mem_coe.1 hy)
  have h := sub_center_mem_direction hyF
  rwa [add_sub_cancel_right] at h

/-- **`⟨F⟩ = ⟨F − o_F⟩ + ⟨o_F⟩`** (§3: `⟨F⟩ = T_F ⊕ ⟨o_F⟩`). -/
theorem span_eq_span_centered_sup (F : Finset E) :
    span ℝ (F : Set E) = span ℝ (centered F : Set E) ⊔ span ℝ {center F} := by
  apply le_antisymm
  · rw [span_le]
    intro x hx
    have h1 : x - center F ∈ span ℝ (centered F : Set E) :=
      subset_span (Finset.mem_coe.2 (mem_centered_iff.2
        (by rw [sub_add_cancel]; exact Finset.mem_coe.1 hx)))
    have h2 := add_mem_sup h1 (mem_span_singleton_self (center F))
    rwa [sub_add_cancel] at h2
  · exact sup_le (span_centered_le_span F)
      (span_le.2 (Set.singleton_subset_iff.2 (center_mem_span F)))

/-- The center of a singleton is its point. -/
private theorem center_singleton (x : E) : center ({x} : Finset E) = x := by
  rw [center_eq_of_mem (Finset.mem_singleton_self x)]
  have hbot : direction ({x} : Finset E) = ⊥ := by
    rw [direction, Finset.coe_singleton, vectorSpan_singleton]
  have hmem := le_of_eq hbot (starProjection_apply_mem (direction ({x} : Finset E)) x)
  rw [(Submodule.mem_bot ℝ).1 hmem, sub_zero]

/-- A set of at most one point with center `0` consists of `0` only. -/
private theorem eq_zero_of_mem_of_center_eq_zero {P : Finset E} (hP : P.card ≤ 1) (hc : center P = 0)
    {x : E} (hx : x ∈ P) : x = 0 := by
  have hPx : P = {x} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => Finset.card_le_one.1 hP y hy x hx⟩
  rw [← center_singleton x, ← hPx, hc]

/-- **Lemma 4: isometries of configurations send center to center.** An element of `Iso(P, P')`
sends `o_P` to `o_{P'}`: it maps the affine span onto the affine span and the direction onto the
direction, and `o_{P'}` is the unique point of `aff P' ∩ D_{P'}^⊥`. -/
theorem apply_center_of_mem_pointTransporter {P P' : Finset E}
    {u : SubIso (span ℝ (P : Set E)) (span ℝ (P' : Set E))} (hu : u ∈ pointTransporter P P') :
    u (center P) = center P' := by
  rcases P.eq_empty_or_nonempty with hP | hne
  · have hP' : P' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨x, hx, -⟩ := exists_preimage_of_mem_pointTransporter hu hy
      rw [hP] at hx
      exact Finset.notMem_empty x hx
    have hc : center P = 0 := by rw [hP, center_empty]
    have hc' : center P' = 0 := by rw [hP', center_empty]
    rw [hc, hc', SubIso.map_zero]
  · obtain ⟨w, hw1, hcw⟩ := exists_weights_center hne
    apply eq_center_of_mem
    · have hsum : u (center P) = ∑ x : P, w x • u (x : E) := by
        rw [hcw, ← SubIso.coe_toLinearMap, map_sum]
        simp only [map_smul]
      rw [hsum]
      have h := affineCombination_mem_affineSpan (s := Finset.univ) (w := w) hw1
        (fun x : P => u (x : E))
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at h
      refine affineSpan_mono ℝ ?_ h
      rintro _ ⟨x, rfl⟩
      exact Finset.mem_coe.2 (mem_of_mem_pointTransporter hu x.2)
    · rw [mem_orthogonal]
      intro v hv
      rw [direction, vectorSpan_def] at hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨x', hx', y', hy', rfl⟩ := hv
        obtain ⟨x, hx, rfl⟩ := exists_preimage_of_mem_pointTransporter hu (Finset.mem_coe.1 hx')
        obtain ⟨y, hy, rfl⟩ := exists_preimage_of_mem_pointTransporter hu (Finset.mem_coe.1 hy')
        show ⟪u x - u y, u (center P)⟫ = 0
        rw [← SubIso.map_sub,
          u.inner_map (sub_mem (subset_span hx) (subset_span hy)) (center_mem_span P)]
        have hd : x - y ∈ direction P := by
          have := vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy)
          rwa [vsub_eq_sub] at this
        exact inner_center_eq_zero hd
      | zero => exact inner_zero_left _
      | add a c _ _ ha hc => rw [inner_add_left, ha, hc, add_zero]
      | smul r a _ ha => rw [real_inner_smul_left, ha, mul_zero]

variable [FiniteDimensional ℝ E]

/-- **Lemma 4, the bijection of transporters, for isometries of subspaces.** An isometry `u` of
the spans lies in `Iso(P, P')` exactly when it sends `o_P` to `o_{P'}` and agrees on
`⟨P − o_P⟩` with an element of `Iso(P − o_P, P' − o_{P'})` (its restriction). No sphere or norm
hypothesis is needed. -/
theorem mem_pointTransporter_iff_centered {P P' : Finset E}
    (u : SubIso (span ℝ (P : Set E)) (span ℝ (P' : Set E))) :
    u ∈ pointTransporter P P' ↔ u (center P) = center P' ∧
      ∃ u₁ ∈ pointTransporter (centered P) (centered P'),
        ∀ y ∈ span ℝ (centered P : Set E), u y = u₁ y := by
  constructor
  · intro hu
    have hc := apply_center_of_mem_pointTransporter hu
    have himg : u '' (centered P : Set E) = (centered P' : Set E) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        have h1 := mem_of_mem_pointTransporter hu (mem_centered_iff.1 (Finset.mem_coe.1 hy))
        rw [SubIso.map_add, hc] at h1
        exact Finset.mem_coe.2 (mem_centered_iff.2 h1)
      · intro hz
        obtain ⟨x, hx, hxz⟩ := exists_preimage_of_mem_pointTransporter hu
          (mem_centered_iff.1 (Finset.mem_coe.1 hz))
        refine ⟨x - center P, Finset.mem_coe.2 (mem_centered_iff.2
          (by rw [sub_add_cancel]; exact hx)), ?_⟩
        rw [SubIso.map_sub, hxz, hc, add_sub_cancel_right]
    have hmap : (span ℝ (centered P : Set E)).map u.toLinearMap =
        span ℝ (centered P' : Set E) := by
      rw [Submodule.map_span, SubIso.coe_toLinearMap, himg]
    refine ⟨hc, u.restrict (span_centered_le_span P) hmap, ?_,
      fun y hy => (u.restrict_apply_of_mem _ _ hy).symm⟩
    show (u.restrict (span_centered_le_span P) hmap) '' (centered P : Set E) =
      (centered P' : Set E)
    exact (Set.image_congr fun y hy => u.restrict_apply_of_mem _ _ (subset_span hy)).trans himg
  · rintro ⟨hc, u₁, hu₁, hag⟩
    show u '' (P : Set E) = (P' : Set E)
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hy : x - center P ∈ centered P :=
        mem_centered_iff.2 (by rw [sub_add_cancel]; exact Finset.mem_coe.1 hx)
      have h1 := mem_of_mem_pointTransporter hu₁ hy
      rw [← hag _ (subset_span (Finset.mem_coe.2 hy)), SubIso.map_sub, hc] at h1
      have h2 := mem_centered_iff.1 h1
      rw [sub_add_cancel] at h2
      exact Finset.mem_coe.2 h2
    · intro hz
      have h1 : z - center P' ∈ centered P' :=
        mem_centered_iff.2 (by rw [sub_add_cancel]; exact Finset.mem_coe.1 hz)
      obtain ⟨y, hy, hyz⟩ := exists_preimage_of_mem_pointTransporter hu₁ h1
      refine ⟨y + center P, Finset.mem_coe.2 (mem_centered_iff.1 hy), ?_⟩
      rw [SubIso.map_add, hag _ (subset_span (Finset.mem_coe.2 hy)), hyz, hc, sub_add_cancel]

end Centering

namespace Algorithm

variable {n n' m : ℕ}

/-! ### Maps induced by maps of points -/

section PointMap

/-- The rational coordinates of `y` in the points of the list `X`, found by exact solving
(`coordsIn`); `0` if `y` is not in their span. -/
def pointCoeffs (X : List (Vec n)) (y : Vec n) : Fin X.length → ℚ :=
  (coordsIn X.get y).getD 0

/-- The image `Σⱼ cⱼ Y[τ j]` of `y = Σⱼ cⱼ X[j]` (coordinates `c = pointCoeffs X y`) under the map
induced by the map of points `X[j] ↦ Y[τ j]`. -/
def pointMap (X : List (Vec n)) (Y : List (Vec m)) (τ : Fin X.length → Fin Y.length)
    (y : Vec n) : Vec m :=
  ∑ j, pointCoeffs X y j • Y.get (τ j)

/-- The map of points `X[j] ↦ Y[τ j]` preserves the linear relations of the points, so that it
induces a linear map on their rational span. -/
def PreservesRelations (X : List (Vec n)) (Y : List (Vec m)) (τ : Fin X.length → Fin Y.length) :
    Prop :=
  ∀ δ : Fin X.length → ℚ, ∑ j, δ j • X.get j = 0 → ∑ j, δ j • Y.get (τ j) = 0

variable {X : List (Vec n)} {Y : List (Vec m)}

/-- For `y` in the rational span of the points, `pointCoeffs` gives coordinates of `y`. -/
theorem sum_pointCoeffs {y : Vec n} (hy : y ∈ span ℚ (Set.range X.get)) :
    ∑ j, pointCoeffs X y j • X.get j = y := by
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℚ).1 hy
  rcases h : coordsIn X.get y with _ | c'
  · exact absurd ⟨c, hc⟩ (coordsIn_eq_none_iff.1 h)
  · rw [pointCoeffs, h, Option.getD_some]
    exact sum_smul_of_coordsIn_eq_some h

/-- **The induced map is well defined**: for a map of points preserving relations, the image of
`y = Σⱼ cⱼ X[j]` is `Σⱼ cⱼ Y[τ j]` for every choice of coordinates `c`. -/
theorem pointMap_eq {τ : Fin X.length → Fin Y.length} (hτ : PreservesRelations X Y τ)
    {c : Fin X.length → ℚ} {y : Vec n} (hc : ∑ j, c j • X.get j = y) :
    pointMap X Y τ y = ∑ j, c j • Y.get (τ j) := by
  have hy : y ∈ span ℚ (Set.range X.get) := (mem_span_range_iff_exists_fun ℚ).2 ⟨c, hc⟩
  have h0 := hτ (fun j => pointCoeffs X y j - c j) (by
    simp only [sub_smul, Finset.sum_sub_distrib, sum_pointCoeffs hy, hc, sub_self])
  simp only [sub_smul, Finset.sum_sub_distrib] at h0
  exact sub_eq_zero.1 h0

/-- The induced map sends the points to their images. -/
theorem pointMap_get {τ : Fin X.length → Fin Y.length} (hτ : PreservesRelations X Y τ)
    (j : Fin X.length) : pointMap X Y τ (X.get j) = Y.get (τ j) := by
  rw [pointMap_eq hτ (c := Pi.single j 1) (by simp [Pi.single_apply])]
  simp [Pi.single_apply]

/-- The map induced by the identity is the identity on the rational span. -/
theorem pointMap_id {y : Vec n} (hy : y ∈ span ℚ (Set.range X.get)) : pointMap X X id y = y :=
  sum_pointCoeffs hy

/-- **The induced map is linear** on the rational span. -/
theorem pointMap_sum_smul {τ : Fin X.length → Fin Y.length} (hτ : PreservesRelations X Y τ)
    {ι : Type*} [Fintype ι] {v : ι → Vec n} (hv : ∀ k, v k ∈ span ℚ (Set.range X.get))
    (e : ι → ℚ) : pointMap X Y τ (∑ k, e k • v k) = ∑ k, e k • pointMap X Y τ (v k) := by
  rw [pointMap_eq hτ (c := fun j => ∑ k, e k * pointCoeffs X (v k) j)]
  · simp only [pointMap, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  · calc ∑ j, (∑ k, e k * pointCoeffs X (v k) j) • X.get j
        = ∑ k, e k • ∑ j, pointCoeffs X (v k) j • X.get j := by
          simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_comm
      _ = ∑ k, e k • v k := Finset.sum_congr rfl fun k _ => by rw [sum_pointCoeffs (hv k)]

/-- Linearity on column combinations. -/
theorem pointMap_colComb {τ : Fin X.length → Fin Y.length} (hτ : PreservesRelations X Y τ)
    {d e : ℕ} {s : Fin d → Vec n} (hs : ∀ k, s k ∈ span ℚ (Set.range X.get))
    (M : Matrix (Fin d) (Fin e) ℚ) (i : Fin e) :
    pointMap X Y τ (colComb s M i) = colComb (fun k => pointMap X Y τ (s k)) M i :=
  pointMap_sum_smul hτ hs _

/-- **Composition**: `X[j] ↦ Y[τ j] ↦ Z[ρ (τ j)]`, for a bijection `τ`. -/
theorem pointMap_pointMap {Z : List (Vec n')} (τ : Fin X.length ≃ Fin Y.length)
    {ρ : Fin Y.length → Fin Z.length} (hρ : PreservesRelations Y Z ρ) (y : Vec n) :
    pointMap Y Z ρ (pointMap X Y τ y) = pointMap X Z (fun j => ρ (τ j)) y := by
  have h1 : ∑ l, pointCoeffs X y (τ.symm l) • Y.get l = pointMap X Y τ y :=
    (Fintype.sum_equiv τ _ _ fun j => by simp only [Equiv.symm_apply_apply]).symm
  rw [pointMap_eq hρ h1]
  exact (Fintype.sum_equiv τ _ _ fun j => by simp only [Equiv.symm_apply_apply]).symm

/-- **Gram isomorphisms preserve relations**: if `τ` preserves the forms of the points, and the
target form is realized by a linearly independent family, then `τ` preserves relations (the
combination `Σⱼ δⱼ Y[τ j]` has the squared norm of `Σⱼ δⱼ X[j] = 0`). -/
theorem preservesRelations_of_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin m) (Fin m) ℚ} {b' : Fin m → E}
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hli' : LinearIndependent ℝ b')
    {τ : Fin X.length → Fin Y.length}
    (hτ : ∀ i j, form G' (Y.get (τ i)) (Y.get (τ j)) = form G (X.get i) (X.get j)) :
    PreservesRelations X Y τ := by
  intro δ hδ
  have h1 : form G' (∑ j, δ j • Y.get (τ j)) (∑ j, δ j • Y.get (τ j)) = 0 := by
    rw [form_sum_smul_sum_smul]
    simp only [hτ]
    rw [← form_sum_smul_sum_smul, hδ]
    simp [form]
  have h2 : realize b' (∑ j, δ j • Y.get (τ j)) = 0 := by
    have h3 : ‖realize b' (∑ j, δ j • Y.get (τ j))‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_realize hb', h1, Rat.cast_zero]
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)
  exact realize_injective hli' (h2.trans (realize_zero b').symm)

/-- Induced maps of form-preserving maps of points preserve the form. -/
theorem form_pointMap {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin m) (Fin m) ℚ}
    {τ : Fin X.length → Fin Y.length}
    (hτ : ∀ i j, form G' (Y.get (τ i)) (Y.get (τ j)) = form G (X.get i) (X.get j))
    {y z : Vec n} (hy : y ∈ span ℚ (Set.range X.get)) (hz : z ∈ span ℚ (Set.range X.get)) :
    form G' (pointMap X Y τ y) (pointMap X Y τ z) = form G y z := by
  unfold pointMap
  rw [form_sum_smul_sum_smul]
  simp only [hτ]
  rw [← form_sum_smul_sum_smul, sum_pointCoeffs hy, sum_pointCoeffs hz]

/-- Integer combinations of the points are mapped to integer combinations of the images. -/
theorem pointMap_mem_span_int {τ : Fin X.length → Fin Y.length} (hτ : PreservesRelations X Y τ)
    {y : Vec n} (hy : y ∈ span ℤ (Set.range X.get)) :
    pointMap X Y τ y ∈ span ℤ (Set.range Y.get) := by
  obtain ⟨z, hz⟩ := (mem_span_range_iff_exists_fun ℤ).1 hy
  rw [pointMap_eq hτ (c := fun j => (z j : ℚ)) (by
    rw [← hz]
    exact Finset.sum_congr rfl fun j _ => Int.cast_smul_eq_zsmul ℚ _ _)]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [Int.cast_smul_eq_zsmul ℚ]
  exact Submodule.smul_mem _ _ (subset_span ⟨τ j, rfl⟩)

end PointMap

/-! ### Integral matrices of induced maps -/

section PermMatrices

variable {X : List (Vec n)} {d : ℕ} {s : Fin d → Vec n}

/-- Integer spans are contained in rational spans. -/
private theorem mem_span_rat_of_mem_span_int {S : Set (Vec n)} {y : Vec n} (hy : y ∈ span ℤ S) :
    y ∈ span ℚ S :=
  Submodule.span_le_restrictScalars ℤ ℚ S hy

/-- A family in the integer span of `B` is `B A` for an integer matrix `A`. -/
private theorem exists_intMat_colComb {e : ℕ} {B : Fin d → Vec n} {Y : Fin e → Vec n}
    (hY : ∀ i, Y i ∈ span ℤ (Set.range B)) :
    ∃ A : Matrix (Fin d) (Fin e) ℤ, colComb B (ratMat A) = Y := by
  choose z hz using fun i => (mem_span_range_iff_exists_fun ℤ).1 (hY i)
  refine ⟨Matrix.of fun k i => z i k, funext fun i => ?_⟩
  rw [← hz i]
  simp only [colComb, Matrix.map_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => Int.cast_smul_eq_zsmul ℚ _ _

/-- The matrix in the basis `s` of the map induced by a permutation `π` of the points:
`g (s i) = Σₖ g k i • s k = Σⱼ cⱼ X[π j]` for `s i = Σⱼ cⱼ X[j]`. Both coordinate matrices are
found by exact solving (`relGL`). -/
def permGL (s : Fin d → Vec n) (X : List (Vec n)) (π : Equiv.Perm (Fin X.length)) :
    Option (GL (Fin d) ℤ) :=
  relGL s fun i => pointMap X X π (s i)

/-- **The induced map is integral.** If `s` is a basis of `ℤX` and `π` and `π⁻¹` preserve
relations, the map induced by `π` has an integral matrix in `s` with integral inverse (the matrix
of the map induced by `π⁻¹`). -/
theorem exists_gl_eq_pointMap (hli : LinearIndependent ℚ s)
    (hspan : span ℤ (Set.range s) = span ℤ (Set.range X.get)) {π : Equiv.Perm (Fin X.length)}
    (hπ : PreservesRelations X X π) (hπ' : PreservesRelations X X ⇑π⁻¹) :
    ∃ g : GL (Fin d) ℤ, colComb s (ratMat g.1) = fun i => pointMap X X π (s i) := by
  have hsX : ∀ i, s i ∈ span ℤ (Set.range X.get) := fun i => hspan ▸ subset_span ⟨i, rfl⟩
  have hsQ : ∀ i, s i ∈ span ℚ (Set.range X.get) := fun i => mem_span_rat_of_mem_span_int (hsX i)
  have hmem : ∀ ρ : Equiv.Perm (Fin X.length), PreservesRelations X X ρ →
      ∀ i, pointMap X X ρ (s i) ∈ span ℤ (Set.range s) :=
    fun ρ hρ i => hspan ▸ pointMap_mem_span_int hρ (hsX i)
  obtain ⟨A, hA⟩ := exists_intMat_colComb (hmem π hπ)
  obtain ⟨A', hA'⟩ := exists_intMat_colComb (hmem π⁻¹ hπ')
  have hAA : A * A' = 1 := by
    apply Matrix.map_injective (Int.cast_injective (α := ℚ))
    show ratMat (A * A') = ratMat 1
    apply colComb_injective hli
    rw [ratMat_mul, ← colComb_colComb, hA, ratMat_one, colComb_one]
    funext i
    have h1 : colComb s (ratMat A') i = pointMap X X ⇑π⁻¹ (s i) := congrFun hA' i
    rw [← pointMap_colComb hπ hsQ, h1, pointMap_pointMap (π⁻¹ : Equiv.Perm (Fin X.length)) hπ]
    have h2 : (fun j => π ((π⁻¹ : Equiv.Perm (Fin X.length)) j)) = id := by
      funext j
      simp [Equiv.Perm.coe_inv]
    rw [h2]
    exact pointMap_id (hsQ i)
  exact ⟨glOfInv A A' hAA, hA⟩

/-- **No generator is dropped**: for a basis `s` of `ℤX`, `permGL` succeeds on every permutation
that preserves relations together with its inverse (for instance every Gram automorphism of
points realized in a linearly independent family, `preservesRelations_of_form`). -/
theorem exists_permGL_eq_some (hli : LinearIndependent ℚ s)
    (hspan : span ℤ (Set.range s) = span ℤ (Set.range X.get)) {π : Equiv.Perm (Fin X.length)}
    (hπ : PreservesRelations X X π) (hπ' : PreservesRelations X X ⇑π⁻¹) :
    ∃ g, permGL s X π = some g ∧ colComb s (ratMat g.1) = fun i => pointMap X X π (s i) := by
  obtain ⟨g, hg⟩ := exists_gl_eq_pointMap hli hspan hπ hπ'
  exact ⟨g, relGL_eq_some hli hg, hg⟩

variable (hsQ : ∀ i, s i ∈ span ℚ (Set.range X.get))
include hsQ

/-- The identity is induced by the identity permutation. -/
theorem colComb_one_eq_pointMap :
    colComb s (ratMat (1 : GL (Fin d) ℤ).1) =
      fun i => pointMap X X ⇑(1 : Equiv.Perm (Fin X.length)) (s i) := by
  rw [Units.val_one, ratMat_one, colComb_one]
  funext i
  exact (pointMap_id (hsQ i)).symm

/-- Matrices of induced maps multiply as the permutations. -/
theorem colComb_mul_eq_pointMap {π₁ π₂ : Equiv.Perm (Fin X.length)}
    (h₁ : PreservesRelations X X π₁) {g₁ g₂ : GL (Fin d) ℤ}
    (e₁ : colComb s (ratMat g₁.1) = fun i => pointMap X X π₁ (s i))
    (e₂ : colComb s (ratMat g₂.1) = fun i => pointMap X X π₂ (s i)) :
    colComb s (ratMat (g₁ * g₂).1) = fun i => pointMap X X ⇑(π₁ * π₂) (s i) := by
  funext i
  rw [Units.val_mul, ratMat_mul, ← colComb_colComb, e₁, ← pointMap_colComb h₁ hsQ]
  have h2 : colComb s (ratMat g₂.1) i = pointMap X X π₂ (s i) := congrFun e₂ i
  rw [h2, pointMap_pointMap π₂ h₁]
  rfl

/-- Matrices of induced maps invert as the permutations. -/
theorem colComb_inv_eq_pointMap {π : Equiv.Perm (Fin X.length)} (h : PreservesRelations X X π)
    (hinv : PreservesRelations X X ⇑π⁻¹) {g : GL (Fin d) ℤ}
    (e : colComb s (ratMat g.1) = fun i => pointMap X X π (s i)) :
    colComb s (ratMat g⁻¹.1) = fun i => pointMap X X ⇑π⁻¹ (s i) := by
  funext i
  have h1 : pointMap X X π (colComb s (ratMat g⁻¹.1) i) = s i := by
    rw [pointMap_colComb h hsQ, ← e, colComb_colComb, ← ratMat_mul, Units.mul_inv, ratMat_one,
      colComb_one]
  have hmem : colComb s (ratMat g⁻¹.1) i ∈ span ℚ (Set.range X.get) :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hsQ k)
  have h2 : (fun j => (π⁻¹ : Equiv.Perm (Fin X.length)) (π j)) = id := by
    funext j
    simp [Equiv.Perm.coe_inv]
  calc colComb s (ratMat g⁻¹.1) i
      = pointMap X X (fun j => (π⁻¹ : Equiv.Perm (Fin X.length)) (π j))
          (colComb s (ratMat g⁻¹.1) i) := by rw [h2]; exact (pointMap_id hmem).symm
    _ = pointMap X X ⇑π⁻¹ (pointMap X X π (colComb s (ratMat g⁻¹.1) i)) :=
        (pointMap_pointMap π hinv _).symm
    _ = pointMap X X ⇑π⁻¹ (s i) := by rw [h1]

omit hsQ in
/-- **Every element of the generated permutation group has an integral matrix in the generated
matrix group** (closure induction). -/
theorem exists_mem_closure_permGL (hli : LinearIndependent ℚ s)
    (hspan : span ℤ (Set.range s) = span ℤ (Set.range X.get))
    {S : List (Equiv.Perm (Fin X.length))}
    (hS : ∀ π ∈ Subgroup.closure {x | x ∈ S}, PreservesRelations X X π)
    {π : Equiv.Perm (Fin X.length)} (hπ : π ∈ Subgroup.closure {x | x ∈ S}) :
    ∃ g ∈ Subgroup.closure {x | x ∈ S.filterMap (permGL s X)},
      colComb s (ratMat g.1) = fun i => pointMap X X π (s i) := by
  have hsQ : ∀ i, s i ∈ span ℚ (Set.range X.get) := fun i =>
    mem_span_rat_of_mem_span_int (hspan ▸ subset_span ⟨i, rfl⟩)
  induction hπ using Subgroup.closure_induction with
  | mem π hmem =>
    have hc : π ∈ Subgroup.closure {x | x ∈ S} := Subgroup.subset_closure hmem
    obtain ⟨g, hgs, hg⟩ := exists_permGL_eq_some hli hspan (hS π hc) (hS _ (inv_mem hc))
    exact ⟨g, Subgroup.subset_closure (List.mem_filterMap.2 ⟨π, hmem, hgs⟩), hg⟩
  | one => exact ⟨1, one_mem _, colComb_one_eq_pointMap hsQ⟩
  | mul π₁ π₂ h₁ _ ih₁ ih₂ =>
    obtain ⟨g₁, hg₁, e₁⟩ := ih₁
    obtain ⟨g₂, hg₂, e₂⟩ := ih₂
    exact ⟨g₁ * g₂, mul_mem hg₁ hg₂, colComb_mul_eq_pointMap hsQ (hS π₁ h₁) e₁ e₂⟩
  | inv π h ih =>
    obtain ⟨g, hg, e⟩ := ih
    exact ⟨g⁻¹, inv_mem hg, colComb_inv_eq_pointMap hsQ (hS π h) (hS _ (inv_mem h)) e⟩

/-- **Every element of the generated matrix group is induced by an element of the generated
permutation group** (closure induction). -/
theorem exists_mem_closure_of_mem_closure_permGL {S : List (Equiv.Perm (Fin X.length))}
    (hS : ∀ π ∈ Subgroup.closure {x | x ∈ S}, PreservesRelations X X π) {g : GL (Fin d) ℤ}
    (hg : g ∈ Subgroup.closure {x | x ∈ S.filterMap (permGL s X)}) :
    ∃ π ∈ Subgroup.closure {x | x ∈ S}, colComb s (ratMat g.1) = fun i => pointMap X X π (s i) := by
  induction hg using Subgroup.closure_induction with
  | mem g hmem =>
    obtain ⟨π, hπ, hπg⟩ := List.mem_filterMap.1 hmem
    exact ⟨π, Subgroup.subset_closure hπ, relGL_spec hπg⟩
  | one => exact ⟨1, one_mem _, colComb_one_eq_pointMap hsQ⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨π₁, h₁, e₁⟩ := ih₁
    obtain ⟨π₂, h₂, e₂⟩ := ih₂
    exact ⟨π₁ * π₂, mul_mem h₁ h₂, colComb_mul_eq_pointMap hsQ (hS π₁ h₁) e₁ e₂⟩
  | inv g _ ih =>
    obtain ⟨π, h, e⟩ := ih
    exact ⟨π⁻¹, inv_mem h, colComb_inv_eq_pointMap hsQ (hS π h) (hS _ (inv_mem h)) e⟩

end PermMatrices

/-! ### Step 1: the compact coset of a point bijection -/

section PointCoset

/-- **Step 1 of `Shell_D`: the compact coset of a point bijection** (§3.3). For a bijection
`σ : X → X'` of the points and permutations `gens` of `X`: the reference basis `s = spanBasis H X`
of `ℤX` ([KB79], Lemma 1), the images `Σⱼ cⱼ X'[σ j]` of `sᵢ = Σⱼ cⱼ X[j]`, and the matrices in
`s` of the maps induced by the permutations (`permGL`; a permutation whose induced map is not
integral would be dropped, which never happens for Gram automorphisms: `exists_permGL_eq_some`). -/
abbrev pointCoset (H : HermiteOracle) (X : List (Vec n)) (X' : List (Vec n'))
    (σ : Fin X.length ≃ Fin X'.length) (gens : List (Equiv.Perm (Fin X.length))) :
    CosetF n n' :=
  ⟨(spanBasis H X).length, (spanBasis H X).get,
    fun i => pointMap X X' σ ((spanBasis H X).get i), gens.filterMap (permGL (spanBasis H X).get X)⟩

variable (H : HermiteOracle) {X : List (Vec n)} {X' : List (Vec n')}

/-- The basis `spanBasis H X` and the points span the same integer lattice. -/
private theorem span_int_range_spanBasis :
    span ℤ (Set.range (spanBasis H X).get) = span ℤ (Set.range X.get) := by
  rw [Set.range_list_get, Set.range_list_get]
  exact span_spanBasis H X

/-- The basis vectors are rational combinations of the points. -/
private theorem spanBasis_get_mem_span_rat (i : Fin (spanBasis H X).length) :
    (spanBasis H X).get i ∈ span ℚ (Set.range X.get) :=
  mem_span_rat_of_mem_span_int ((span_int_range_spanBasis H) ▸ subset_span ⟨i, rfl⟩)

/-- The points are rational combinations of the basis vectors. -/
private theorem get_mem_span_rat_spanBasis (j : Fin X.length) :
    X.get j ∈ span ℚ (Set.range (spanBasis H X).get) :=
  mem_span_rat_of_mem_span_int ((span_int_range_spanBasis H).symm ▸ subset_span ⟨j, rfl⟩)

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {σ : Fin X.length ≃ Fin X'.length} {S : List (Equiv.Perm (Fin X.length))}

/-- The coset of a point bijection has at most as many generators as permutations are given. -/
theorem length_gens_pointCoset_le : (pointCoset H X X' σ S).gens.length ≤ S.length :=
  List.length_filterMap_le _ _

/-- **Validity of the coset of a point bijection**: if `σ` and the permutations preserve the forms
of the points, `pointCoset` is a valid compact coset. -/
theorem valid_pointCoset
    (hσ : ∀ i j, form G' (X'.get (σ i)) (X'.get (σ j)) = form G (X.get i) (X.get j))
    (hS : ∀ π ∈ S, ∀ i j, form G (X.get (π i)) (X.get (π j)) = form G (X.get i) (X.get j)) :
    (pointCoset H X X' σ S).Valid G G' where
  linearIndependent := linearIndependent_spanBasis H X
  form_rep i j := form_pointMap hσ (spanBasis_get_mem_span_rat H i)
    (spanBasis_get_mem_span_rat H j)
  isQIsometry g hg := by
    obtain ⟨π, hπ, hπg⟩ := List.mem_filterMap.1 hg
    rw [CosetF.isQIsometry_iff_form_srcImage]
    intro i j
    have e : ∀ k, (pointCoset H X X' σ S).srcImage g k = pointMap X X π ((spanBasis H X).get k) :=
      fun k => congrFun (relGL_spec hπg) k
    rw [e, e]
    exact form_pointMap (hS π hπ) (spanBasis_get_mem_span_rat H i)
      (spanBasis_get_mem_span_rat H j)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  {b : Fin n → E} {b' : Fin n' → E}

omit [DecidableEq E] in
/-- An isometry applied to a realized rational combination. -/
private theorem subIso_apply_realize_sum_smul {V V' : Submodule ℝ E} (u : SubIso V V') {ι : Type*}
    [Fintype ι] (q : ι → ℚ) (y : ι → Vec n) :
    u (realize b (∑ k, q k • y k)) = ∑ k, (q k : ℝ) • u (realize b (y k)) := by
  rw [realize_sum_smul, ← SubIso.coe_toLinearMap, map_sum]
  simp only [map_smul]

/-- The realized points of a list. -/
private theorem coe_toFinset_map_realize (b : Fin n → E) (X : List (Vec n)) :
    ((X.map (realize b)).toFinset : Set E) = realize b '' {x | x ∈ X} := by
  ext y
  simp only [List.coe_toFinset, List.mem_map, Set.mem_image, Set.mem_ofPred_eq]

/-- **Step 1, realized.** If `gramTransporter` returns `(σ, S)` for the Gram matrices of
duplicate-free point lists `X`, `X'` realized in linearly independent families `b`, `b'` with Gram
matrices `G`, `G'`, then `pointCoset H X X' σ S` realizes the transporter `Iso(X, X')` of the
realized configurations, on their spans. -/
theorem realizes_pointCoset (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hli : LinearIndependent ℝ b)
    (hli' : LinearIndependent ℝ b') (hX : X.Nodup) (hX' : X'.Nodup)
    {Γ : Fin X.length → Fin X.length → ℚ} {Γ' : Fin X'.length → Fin X'.length → ℚ}
    (hΓ : ∀ i j, Γ i j = form G X[i] X[j]) (hΓ' : ∀ i j, Γ' i j = form G' X'[i] X'[j])
    {O : GraphIsoOracle} (h : gramTransporter O Γ Γ' = some (σ, S)) :
    (pointCoset H X X' σ S).Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
      (span ℝ ((X'.map (realize b')).toFinset : Set E))
      (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) := by
  obtain ⟨hσ, hcl⟩ := gramTransporter_eq_some_spec h
  set s := (spanBasis H X).get with hs_def
  have hsQ : ∀ i, s i ∈ span ℚ (Set.range X.get) := spanBasis_get_mem_span_rat H
  have hXs : ∀ j, X.get j ∈ span ℚ (Set.range s) := get_mem_span_rat_spanBasis H
  -- the Gram facts on `get`
  have hσf : ∀ i j, form G' (X'.get (σ i)) (X'.get (σ j)) = form G (X.get i) (X.get j) := by
    intro i j
    have := hσ i j
    rw [hΓ', hΓ] at this
    exact this
  have hautf : ∀ π ∈ Subgroup.closure {x | x ∈ S}, ∀ i j,
      form G (X.get (π i)) (X.get (π j)) = form G (X.get i) (X.get j) := by
    intro π hπ i j
    rw [hcl] at hπ
    have := (mem_gramAut.1 hπ) i j
    rw [hΓ, hΓ] at this
    exact this
  have hPRσ : PreservesRelations X X' σ := preservesRelations_of_form hb' hli' hσf
  have hPR : ∀ π ∈ Subgroup.closure {x | x ∈ S}, PreservesRelations X X π :=
    fun π hπ => preservesRelations_of_form hb hli (hautf π hπ)
  have hPRσπ : ∀ π ∈ Subgroup.closure {x | x ∈ S}, PreservesRelations X X' (fun j => σ (π j)) :=
    fun π hπ => preservesRelations_of_form hb' hli' fun i j => by
      rw [hσf (π i) (π j), hautf π hπ i j]
  -- the images of `a ∘ g`
  have himg : ∀ {g : GL (Fin (spanBasis H X).length) ℤ} {π : Equiv.Perm (Fin X.length)},
      colComb s (ratMat g.1) = (fun i => pointMap X X π (s i)) → ∀ i,
        (pointCoset H X X' σ S).image g i = pointMap X X' (fun j => σ (π j)) (s i) := by
    intro g π e i
    show colComb (fun k => pointMap X X' σ (s k)) (ratMat g.1) i = _
    rw [← pointMap_colComb hPRσ hsQ]
    have e' : colComb s (ratMat g.1) i = pointMap X X π (s i) := congrFun e i
    rw [e', pointMap_pointMap π hPRσ]
  have hspan : span ℤ (Set.range s) = span ℤ (Set.range X.get) := span_int_range_spanBasis H
  refine ⟨?_, ?_, fun u => ?_⟩
  · -- the source span
    show span ℝ ((X.map (realize b)).toFinset : Set E) =
      span ℝ (Set.range fun i => realize b (s i))
    rw [coe_toFinset_map_realize, span_range_realize_get, ← latticeSpan_closure,
      ← latticeSpan_closure]
    show latticeSpan (latticeOf b X) = latticeSpan (latticeOf b (spanBasis H X))
    rw [latticeOf_spanBasis]
  · -- the target span
    show span ℝ ((X'.map (realize b')).toFinset : Set E) =
      span ℝ (Set.range fun i => realize b' (pointMap X X' σ (s i)))
    apply le_antisymm
    · rw [span_le]
      intro y hy
      rw [coe_toFinset_map_realize] at hy
      obtain ⟨x', hx', rfl⟩ := hy
      obtain ⟨l, rfl⟩ := List.mem_iff_get.1 hx'
      have e1 : X'.get l = pointMap X X' σ (X.get (σ.symm l)) := by
        rw [pointMap_get hPRσ, Equiv.apply_symm_apply]
      obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℚ).1 (hXs (σ.symm l))
      rw [e1, ← hc, pointMap_sum_smul hPRσ hsQ, realize_sum_smul]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (subset_span ⟨k, rfl⟩)
    · rw [span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe]
      simp only [pointMap, realize_sum_smul]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (subset_span ?_)
      rw [coe_toFinset_map_realize]
      exact ⟨_, List.get_mem _ _, rfl⟩
  · -- the transporter
    rw [mem_pointTransporter_iff_of_gramTransporter_eq_some hb hb' hli hli' hX hX' hΓ hΓ' h u]
    constructor
    · rintro ⟨π, hπ, hu⟩
      obtain ⟨g, hg, e⟩ := exists_mem_closure_permGL (linearIndependent_spanBasis H X) hspan
        hPR hπ
      refine ⟨g, hg, fun i => ?_⟩
      have hu' : ∀ j, u (realize b (X.get j)) = realize b' (X'.get (σ (π j))) := fun j => hu j
      show u (realize b (s i)) = realize b' ((pointCoset H X X' σ S).image g i)
      rw [himg e i]
      conv_lhs => rw [← sum_pointCoeffs (hsQ i)]
      rw [subIso_apply_realize_sum_smul, pointMap, realize_sum_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hu' j]
    · rintro ⟨g, hg, hu⟩
      obtain ⟨π, hπ, e⟩ := exists_mem_closure_of_mem_closure_permGL hsQ hPR hg
      refine ⟨π, hπ, fun j => ?_⟩
      show u (realize b (X.get j)) = realize b' (X'.get (σ (π j)))
      have hu' : ∀ k, u (realize b (s k)) = realize b' (pointMap X X' (fun j => σ (π j)) (s k)) :=
        fun k => (hu k).trans (by rw [himg e k])
      obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℚ).1 (hXs j)
      calc u (realize b (X.get j)) = u (realize b (∑ k, c k • s k)) := by rw [hc]
        _ = ∑ k, (c k : ℝ) • u (realize b (s k)) := subIso_apply_realize_sum_smul u c s
        _ = ∑ k, (c k : ℝ) • realize b' (pointMap X X' (fun j => σ (π j)) (s k)) :=
            Finset.sum_congr rfl fun k _ => by rw [hu' k]
        _ = realize b' (pointMap X X' (fun j => σ (π j)) (∑ k, c k • s k)) := by
            rw [pointMap_sum_smul (hPRσπ π hπ) hsQ, realize_sum_smul]
        _ = realize b' (X'.get (σ (π j))) := by rw [hc, pointMap_get (hPRσπ π hπ)]

/-- **Step 1, validity**, for the output of `gramTransporter` (hypotheses as in
`realizes_pointCoset`, without realizations). -/
theorem valid_pointCoset_of_gramTransporter_eq_some
    {Γ : Fin X.length → Fin X.length → ℚ} {Γ' : Fin X'.length → Fin X'.length → ℚ}
    (hΓ : ∀ i j, Γ i j = form G X[i] X[j]) (hΓ' : ∀ i j, Γ' i j = form G' X'[i] X'[j])
    {O : GraphIsoOracle} (h : gramTransporter O Γ Γ' = some (σ, S)) :
    (pointCoset H X X' σ S).Valid G G' := by
  obtain ⟨hσ, hcl⟩ := gramTransporter_eq_some_spec h
  refine valid_pointCoset H (fun i j => ?_) fun π hπ i j => ?_
  · have := hσ i j
    rw [hΓ', hΓ] at this
    exact this
  · have hπ' : π ∈ gramAut Γ := hcl ▸ Subgroup.subset_closure hπ
    have := (mem_gramAut.1 hπ') i j
    rw [hΓ, hΓ] at this
    exact this

end PointCoset

/-! ### Correct answers of finite comparisons -/

section Computes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `r` is a correct answer of the finite comparison of the configurations `P`, `P'`: `none`
exactly when the transporter `Iso(P, P')` is empty, and otherwise a valid compact coset realizing
it on the spans. -/
def ComputesTransporter (b : Fin n → E) (b' : Fin n' → E) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (P P' : Finset E) (r : Option (CosetF n n')) : Prop :=
  (r = none ↔ pointTransporter P P' = ∅) ∧
    ∀ C, r = some C → C.Valid G G' ∧
      C.Realizes b b' (span ℝ (P : Set E)) (span ℝ (P' : Set E)) (pointTransporter P P')

variable {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- A valid coset realizes a nonempty set. -/
theorem CosetF.Realizes.nonempty_of_valid [FiniteDimensional ℝ E]
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    {C : CosetF n n'} (hC : C.Valid G G') {V V' : Submodule ℝ E} {T : Set (SubIso V V')}
    (h : C.Realizes b b' V V' T) : T.Nonempty := by
  obtain ⟨hV, hV', hT⟩ := h
  obtain ⟨u, g, hg, hu⟩ := CosetF.realized_nonempty hb hC hb'
  exact ⟨u.congr hV.symm hV'.symm, (hT _).2 ⟨g, hg, fun i => hu i⟩⟩

/-- The empty answer is correct for an empty transporter. -/
theorem computesTransporter_none {P P' : Finset E} (h : pointTransporter P P' = ∅) :
    ComputesTransporter b b' G G' P P' none :=
  ⟨iff_of_true rfl h, fun C hC => absurd hC (Option.some_ne_none C).symm⟩

/-- A valid coset realizing the transporter is a correct answer. -/
theorem computesTransporter_some [FiniteDimensional ℝ E] (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) {P P' : Finset E} {C : CosetF n n'}
    (hC : C.Valid G G')
    (hR : C.Realizes b b' (span ℝ (P : Set E)) (span ℝ (P' : Set E)) (pointTransporter P P')) :
    ComputesTransporter b b' G G' P P' (some C) := by
  refine ⟨iff_of_false (Option.some_ne_none C) ?_, fun C' hC' => ?_⟩
  · exact Set.nonempty_iff_ne_empty.1 (hR.nonempty_of_valid hb hb' hC)
  · cases hC'
    exact ⟨hC, hR⟩

end Computes

/-! ### The base case of Step 1 -/

section BaseCase

/-- The Gram matrix `(form G X[i] X[j])ᵢⱼ` of a list of points. -/
def gramMatF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) :
    Fin X.length → Fin X.length → ℚ :=
  fun i j => form G X[i] X[j]

/-- The unique map of the zero space, as a compact coset of rank `0`. -/
abbrev zeroCosetF (n n' : ℕ) : CosetF n n' :=
  ⟨0, Fin.elim0, Fin.elim0, []⟩

/-- **The base cases of Step 1 of `Shell_D`** (§3.3): reject unequal cardinalities; for `A ≤ 1`
return the unique zero-space map; otherwise convert the Gram-graph transporter ([Bab16]) into a
compact coset over `spanBasis H X` (`pointCoset`), or return `none` if there is no Gram
isomorphism. -/
def baseCaseF (O : GraphIsoOracle) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n)) (X' : List (Vec n')) :
    Option (CosetF n n') :=
  if X.length ≠ X'.length then none
  else if X.length ≤ 1 then some (zeroCosetF n n')
  else (gramTransporter O (gramMatF G X) (gramMatF G' X')).map fun p => pointCoset H X X' p.1 p.2

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

section Unfold

variable {O : GraphIsoOracle} {H : HermiteOracle} {X : List (Vec n)} {X' : List (Vec n')}

/-- `baseCaseF` rejects unequal cardinalities. -/
theorem baseCaseF_eq_none_of_length_ne (h : X.length ≠ X'.length) :
    baseCaseF O H G G' X X' = none := by
  unfold baseCaseF
  rw [ite_eq_left h]

/-- `baseCaseF` returns the zero-space map for `|X| = |X'| ≤ 1`. -/
theorem baseCaseF_eq_zeroCosetF (h₁ : X.length = X'.length) (h₂ : X.length ≤ 1) :
    baseCaseF O H G G' X X' = some (zeroCosetF n n') := by
  unfold baseCaseF
  rw [ite_eq_right (not_not.2 h₁), ite_eq_left h₂]

/-- For `|X| = |X'| ≥ 2`, `baseCaseF` converts the Gram-graph transporter. -/
theorem baseCaseF_eq_map (h₁ : X.length = X'.length) (h₂ : ¬X.length ≤ 1) :
    baseCaseF O H G G' X X' =
      (gramTransporter O (gramMatF G X) (gramMatF G' X')).map fun p => pointCoset H X X' p.1 p.2 := by
  unfold baseCaseF
  rw [ite_eq_right (not_not.2 h₁), ite_eq_right h₂]

end Unfold

/-- The zero coset is valid. -/
theorem valid_zeroCosetF : (zeroCosetF n n').Valid G G' where
  linearIndependent := linearIndependent_empty_type
  form_rep i := i.elim0
  isQIsometry _ hg := absurd hg List.not_mem_nil

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  {b : Fin n → E} {b' : Fin n' → E}

omit [DecidableEq E] in
/-- **The zero-space map.** For configurations of equal size consisting of the origin only (a
centered singleton is `{0}`), the zero coset realizes the transporter. -/
theorem realizes_zeroCosetF {P P' : Finset E} (hP : ∀ x ∈ P, x = 0) (hP' : ∀ x ∈ P', x = 0)
    (hcard : P.card = P'.card) :
    (zeroCosetF n n').Realizes b b' (span ℝ (P : Set E)) (span ℝ (P' : Set E))
      (pointTransporter P P') := by
  have hempty : ∀ {k : ℕ} (f : Fin 0 → Vec k) (c : Fin k → E),
      span ℝ (Set.range fun i => realize c (f i)) = ⊥ := by
    intro k f c
    rw [Set.range_eq_empty, span_empty]
  refine ⟨?_, ?_, fun u => ?_⟩
  · rw [span_eq_bot.2 hP]
    exact (hempty _ _).symm
  · rw [span_eq_bot.2 hP']
    exact (hempty _ _).symm
  · refine iff_of_true ?_ ⟨1, one_mem _, fun i => i.elim0⟩
    have hsub : P ⊆ {0} := fun x hx => Finset.mem_singleton.2 (hP x hx)
    have hsub' : P' ⊆ {0} := fun x hx => Finset.mem_singleton.2 (hP' x hx)
    have hPP' : P = P' := by
      rcases Finset.subset_singleton_iff.1 hsub with h1 | h1 <;>
        rcases Finset.subset_singleton_iff.1 hsub' with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2, Finset.card_empty, Finset.card_singleton] at hcard
        exact absurd hcard zero_ne_one
      · rw [h1, h2, Finset.card_empty, Finset.card_singleton] at hcard
        exact absurd hcard one_ne_zero
      · rw [h1, h2]
    have hu : u '' (P : Set E) = (P : Set E) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx0 := hP x (Finset.mem_coe.1 hx)
        rw [hx0, SubIso.map_zero]
        exact hx0 ▸ hx
      · intro hz
        have hz0 := hP z (Finset.mem_coe.1 hz)
        refine ⟨z, hz, ?_⟩
        rw [hz0, SubIso.map_zero]
    show u '' (P : Set E) = (P' : Set E)
    exact hu.trans (by rw [hPP'])

/-- Configurations of different sizes are not isometric. -/
theorem pointTransporter_eq_empty_of_length_ne (hli : LinearIndependent ℝ b)
    (hli' : LinearIndependent ℝ b') {X : List (Vec n)} {X' : List (Vec n')} (hX : X.Nodup)
    (hX' : X'.Nodup) (h : X.length ≠ X'.length) :
    pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro u hu
  have := card_eq_of_mem_pointTransporter hu
  rw [card_toFinset_map hli hX, card_toFinset_map hli' hX'] at this
  exact h this.symm

/-- **Correctness of the base cases of Step 1.** For duplicate-free point lists realized in
linearly independent families with Gram matrices `G`, `G'`, `baseCaseF` computes the transporter
`Iso(X, X')`; the zero-space answer for `|X| ≤ 1` needs the configurations to be centered
(`center X = 0`, as for every configuration of `Shell_D`). -/
theorem computesTransporter_baseCaseF (O : GraphIsoOracle) (H : HermiteOracle)
    [FiniteDimensional ℝ E] (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hli : LinearIndependent ℝ b)
    (hli' : LinearIndependent ℝ b') {X : List (Vec n)} {X' : List (Vec n')} (hX : X.Nodup)
    (hX' : X'.Nodup)
    (hc : X.length ≤ 1 → center (X.map (realize b)).toFinset = 0 ∧
      center (X'.map (realize b')).toFinset = 0) :
    ComputesTransporter b b' G G' (X.map (realize b)).toFinset (X'.map (realize b')).toFinset
      (baseCaseF O H G G' X X') := by
  unfold baseCaseF
  by_cases hlen : X.length = X'.length
  · rw [ite_eq_right (not_not.2 hlen)]
    by_cases h1 : X.length ≤ 1
    · rw [ite_eq_left h1]
      obtain ⟨hc₁, hc₂⟩ := hc h1
      have hcard : (X.map (realize b)).toFinset.card = (X'.map (realize b')).toFinset.card := by
        rw [card_toFinset_map hli hX, card_toFinset_map hli' hX', hlen]
      have hle : (X.map (realize b)).toFinset.card ≤ 1 := by
        rw [card_toFinset_map hli hX]
        exact h1
      have hle' : (X'.map (realize b')).toFinset.card ≤ 1 := hcard ▸ hle
      exact computesTransporter_some hb hb' valid_zeroCosetF
        (realizes_zeroCosetF (fun x hx => eq_zero_of_mem_of_center_eq_zero hle hc₁ hx)
          (fun x hx => eq_zero_of_mem_of_center_eq_zero hle' hc₂ hx) hcard)
    · rw [ite_eq_right h1]
      rcases hg : gramTransporter O (gramMatF G X) (gramMatF G' X') with _ | ⟨σ, S⟩
      · exact computesTransporter_none
          ((gramTransporter_eq_none_iff_pointTransporter_eq_empty hb hb' hli hli' hX hX'
            (fun i j => rfl) (fun i j => rfl) O).1 hg)
      · exact computesTransporter_some hb hb'
          (valid_pointCoset_of_gramTransporter_eq_some H (fun i j => rfl) (fun i j => rfl) hg)
          (realizes_pointCoset H hb hb' hli hli' hX hX' (fun i j => rfl) (fun i j => rfl) hg)
  · rw [ite_eq_left hlen]
    exact computesTransporter_none (pointTransporter_eq_empty_of_length_ne hli hli' hX hX' hlen)

end BaseCase

/-! ### `R_D`: centering (Lemma 4) -/

section Centering

/-- The rank-one coset `o ↦ o'` of a center line (no generators). -/
abbrev lineCosetF (o : Vec n) (o' : Vec n') : CosetF n n' :=
  ⟨1, fun _ => o, fun _ => o', []⟩

/-- **The extension of `R_D`** (§3, Lemma 4): a coset `C` of the centered configurations is
extended by `o ↦ o'` on the orthogonal center line (the orthogonal product with `lineCosetF o o'`:
`o` is appended to the basis, `o'` to the images, and the generators act as the identity on the
line); for `o = 0` the coset is unchanged. -/
def centerExtend (C : CosetF n n') (o : Vec n) (o' : Vec n') : CosetF n n' :=
  if o = 0 then C else C.prod (lineCosetF o o')

/-- **`R_D(F, F')`** (§3): `none` for unequal sizes or unequal squared center norms; otherwise the
comparison `shell` of the centered configurations `F − o_F`, `F' − o_{F'}`, each resulting coset
extended by `o_F ↦ o_{F'}` (`centerExtend`). -/
def rD (shell : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (F : List (Vec n))
    (F' : List (Vec n')) : Option (CosetF n n') :=
  if F.length ≠ F'.length then none
  else if form G (centerF G F) (centerF G F) ≠ form G' (centerF G' F') (centerF G' F') then none
  else (shell (centeredF G F) (centeredF G' F')).map fun C =>
    centerExtend C (centerF G F) (centerF G' F')

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b : Fin n → E} {b' : Fin n' → E}

section Unfold

variable {shell : List (Vec n) → List (Vec n') → Option (CosetF n n')} {F : List (Vec n)}
  {F' : List (Vec n')}

/-- `R_D` rejects unequal sizes. -/
theorem rD_eq_none_of_length_ne (h : F.length ≠ F'.length) : rD shell G G' F F' = none := by
  unfold rD
  rw [ite_eq_left h]

/-- `R_D` rejects unequal squared center norms. -/
theorem rD_eq_none_of_form_ne
    (h : form G (centerF G F) (centerF G F) ≠ form G' (centerF G' F') (centerF G' F')) :
    rD shell G G' F F' = none := by
  unfold rD
  by_cases h₁ : F.length ≠ F'.length
  · rw [ite_eq_left h₁]
  · rw [ite_eq_right h₁, ite_eq_left h]

/-- When both tests pass, `R_D` extends the comparison of the centered configurations. -/
theorem rD_eq_map (h₁ : F.length = F'.length)
    (h₂ : form G (centerF G F) (centerF G F) = form G' (centerF G' F') (centerF G' F')) :
    rD shell G G' F F' = (shell (centeredF G F) (centeredF G' F')).map fun C =>
      centerExtend C (centerF G F) (centerF G' F') := by
  unfold rD
  rw [ite_eq_right (not_not.2 h₁), ite_eq_right (not_not.2 h₂)]

end Unfold

/-- The line coset of a nonzero vector with an image of the same squared norm is valid. -/
theorem valid_lineCosetF {o : Vec n} {o' : Vec n'} (ho : o ≠ 0)
    (hoo : form G' o' o' = form G o o) : (lineCosetF o o').Valid G G' where
  linearIndependent := linearIndependent_unique_iff.2 ho
  form_rep _ _ := hoo
  isQIsometry _ hg := absurd hg List.not_mem_nil

/-- **Validity of the extension**: for a valid coset `C`, a vector `o` orthogonal to its basis and
`o'` orthogonal to its images, with the same squared norm, the extension is valid. -/
theorem valid_centerExtend (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hli : LinearIndependent ℝ b)
    {C : CosetF n n'} (hC : C.Valid G G') {o : Vec n} {o' : Vec n'}
    (ho : ∀ i, form G (C.src i) o = 0) (ho' : ∀ i, form G' (C.rep i) o' = 0)
    (hoo : form G' o' o' = form G o o) : (centerExtend C o o').Valid G G' := by
  unfold centerExtend
  split_ifs with h0
  · exact hC
  · exact CosetF.Valid.prod hb hb' hli hC (valid_lineCosetF h0 hoo) (fun i _ => ho i)
      (fun i _ => ho' i)

variable [FiniteDimensional ℝ E]

/-- **`R_D` realized (Lemma 4's bijection of transporters).** If `C` realizes the transporter
`Iso(P − o_P, P' − o_{P'})` of the centered configurations, `o`, `o'` realize the centers, and the
center norms agree, then the extension realizes `Iso(P, P')` on the original spans. -/
theorem realizes_centerExtend {C : CosetF n n'} {P P' : Finset E} {o : Vec n} {o' : Vec n'}
    (ho : realize b o = center P) (ho' : realize b' o' = center P')
    (hn : ‖center P‖ = ‖center P'‖)
    (hR : C.Realizes b b' (span ℝ (centered P : Set E)) (span ℝ (centered P' : Set E))
      (pointTransporter (centered P) (centered P'))) :
    (centerExtend C o o').Realizes b b' (span ℝ (P : Set E)) (span ℝ (P' : Set E))
      (pointTransporter P P') := by
  obtain ⟨hV, hV', hT⟩ := hR
  -- Lemma 4, with the realization of the centered transporter
  have key : ∀ u : SubIso (span ℝ (P : Set E)) (span ℝ (P' : Set E)),
      u ∈ pointTransporter P P' ↔ u (center P) = center P' ∧
        ∃ g ∈ C.group, ∀ i, u (realize b (C.src i)) = realize b' (C.image g i) := by
    intro u
    rw [mem_pointTransporter_iff_centered]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨u₁, hu₁, hag⟩
      obtain ⟨g, hg, hu₁g⟩ := (hT u₁).1 hu₁
      refine ⟨g, hg, fun i => ?_⟩
      rw [hag _ (by rw [hV]; exact subset_span ⟨i, rfl⟩), hu₁g i]
    · rintro ⟨g, hg, hug⟩
      have hmap : (span ℝ (centered P : Set E)).map u.toLinearMap =
          span ℝ (centered P' : Set E) := by
        rw [hV, hV', Submodule.map_span, ← Set.range_comp]
        have e : (⇑u.toLinearMap ∘ fun i => realize b (C.src i)) =
            fun i => ∑ k, (g.1 k i : ℝ) • realize b' (C.rep k) := by
          funext i
          simp only [Function.comp_apply, SubIso.coe_toLinearMap]
          rw [hug i, CosetF.realize_image]
        rw [e, span_range_sum_gl]
      refine ⟨u.restrict (span_centered_le_span P) hmap, (hT _).2 ⟨g, hg, fun i => ?_⟩,
        fun y hy => (u.restrict_apply_of_mem _ _ hy).symm⟩
      rw [u.restrict_apply_of_mem _ _ (by rw [hV]; exact subset_span ⟨i, rfl⟩), hug i]
  unfold centerExtend
  split_ifs with h0
  · -- `o = 0`: both centers vanish
    subst h0
    have hc : center P = 0 := by rw [← ho, realize_zero]
    have hc' : center P' = 0 := by
      have h : ‖center P'‖ = 0 := by rw [← hn, hc, norm_zero]
      exact norm_eq_zero.1 h
    refine ⟨?_, ?_, fun u => ?_⟩
    · rw [span_eq_span_centered_sup P, hc, span_singleton_eq_bot.2 rfl, sup_bot_eq, hV]
    · rw [span_eq_span_centered_sup P', hc', span_singleton_eq_bot.2 rfl, sup_bot_eq, hV']
    · rw [key u, hc, hc', SubIso.map_zero]
      exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · -- `o ≠ 0`: the product with the center line
    have hline : (lineCosetF o o').group = ⊥ := by
      show Subgroup.closure {x | x ∈ ([] : List (GL (Fin 1) ℤ))} = ⊥
      rw [show {x | x ∈ ([] : List (GL (Fin 1) ℤ))} = ∅ from
        Set.eq_empty_of_forall_notMem fun x hx => List.not_mem_nil hx, Subgroup.closure_empty]
    refine ⟨?_, ?_, fun u => ?_⟩
    · show span ℝ (P : Set E) = CosetF.srcSpan b (C.prod (lineCosetF o o'))
      rw [CosetF.srcSpan_prod, span_eq_span_centered_sup P, hV]
      congr 1
      show span ℝ {center P} = span ℝ (Set.range fun _ : Fin 1 => realize b o)
      rw [Set.range_const, ho]
    · show span ℝ (P' : Set E) = CosetF.repSpan b' (C.prod (lineCosetF o o'))
      rw [CosetF.repSpan_prod, span_eq_span_centered_sup P', hV']
      congr 1
      show span ℝ {center P'} = span ℝ (Set.range fun _ : Fin 1 => realize b' o')
      rw [Set.range_const, ho']
    · rw [key u]
      constructor
      · rintro ⟨hc, g, hg, hug⟩
        refine ⟨blockGL g 1, CosetF.mem_group_prod.2 ⟨g, hg, 1, one_mem _, rfl⟩, fun k => ?_⟩
        induction k using Fin.addCases with
        | left i => rw [CosetF.prod_src_castAdd, CosetF.image_prod_castAdd, hug i]
        | right j =>
          rw [CosetF.prod_src_natAdd, CosetF.image_prod_natAdd, CosetF.image_one]
          show u (realize b o) = realize b' o'
          rw [ho, ho', hc]
      · rintro ⟨g, hg, hug⟩
        obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := CosetF.mem_group_prod.1 hg
        rw [hline] at hg₂
        obtain rfl := Subgroup.mem_bot.1 hg₂
        refine ⟨?_, g₁, hg₁, fun i => ?_⟩
        · have h := hug (Fin.natAdd C.d ⟨0, Nat.one_pos⟩)
          rw [CosetF.prod_src_natAdd, CosetF.image_prod_natAdd, CosetF.image_one] at h
          rw [← ho, ← ho']
          exact h
        · have h := hug (Fin.castAdd 1 i)
          rw [CosetF.prod_src_castAdd, CosetF.image_prod_castAdd] at h
          exact h

variable [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}

/-- **Soundness of the center test of `R_D`** (Lemma 4): configurations with different squared
center norms are not isometric. -/
theorem pointTransporter_eq_empty_of_form_centerF_ne (hQ : IsRationalForm Q)
    (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    {F : List (Vec n)} {F' : List (Vec n')}
    (h : form G (centerF G F) (centerF G F) ≠ form G' (centerF G' F') (centerF G' F')) :
    pointTransporter (F.map (realize b)).toFinset (F'.map (realize b')).toFinset = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro u hu
  have hn := norm_center_eq_of_mem_pointTransporter hu
  rw [← realize_centerF hQ hb hbQ, ← realize_centerF hQ' hb' hbQ'] at hn
  apply h
  have h2 : ‖realize b (centerF G F)‖ ^ 2 = ‖realize b' (centerF G' F')‖ ^ 2 := by rw [hn]
  rw [norm_sq_realize_eq_form hb, norm_sq_realize_eq_form hb'] at h2
  exact_mod_cast h2

/-- **Correctness of `R_D`** (§3, Lemma 4). For duplicate-free lists `F`, `F'` realized in linearly
independent families with Gram matrices `G`, `G'` in rational forms: if the comparison `shell` of
the centered configurations is correct whenever the tests pass, then `rD` computes `Iso(F, F')`.
-/
theorem computesTransporter_rD (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hli : LinearIndependent ℝ b)
    (hli' : LinearIndependent ℝ b') {F : List (Vec n)} {F' : List (Vec n')} (hF : F.Nodup)
    (hF' : F'.Nodup) {shell : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hshell : F.length = F'.length →
      form G (centerF G F) (centerF G F) = form G' (centerF G' F') (centerF G' F') →
      ComputesTransporter b b' G G' ((centeredF G F).map (realize b)).toFinset
        ((centeredF G' F').map (realize b')).toFinset (shell (centeredF G F) (centeredF G' F'))) :
    ComputesTransporter b b' G G' (F.map (realize b)).toFinset (F'.map (realize b')).toFinset
      (rD shell G G' F F') := by
  unfold rD
  by_cases hlen : F.length = F'.length
  · rw [ite_eq_right (not_not.2 hlen)]
    by_cases hform : form G (centerF G F) (centerF G F) = form G' (centerF G' F') (centerF G' F')
    · rw [ite_eq_right (not_not.2 hform)]
      have hS := hshell hlen hform
      rw [toFinset_map_centeredF hQ hb hbQ, toFinset_map_centeredF hQ' hb' hbQ'] at hS
      have ho := realize_centerF hQ hb hbQ F
      have ho' := realize_centerF hQ' hb' hbQ' F'
      have hn : ‖center (F.map (realize b)).toFinset‖ = ‖center (F'.map (realize b')).toFinset‖ := by
        have h2 : ‖realize b (centerF G F)‖ ^ 2 = ‖realize b' (centerF G' F')‖ ^ 2 := by
          rw [norm_sq_realize_eq_form hb, norm_sq_realize_eq_form hb', hform]
        rw [← ho, ← ho']
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
      rcases hsh : shell (centeredF G F) (centeredF G' F') with _ | C
      · rw [hsh] at hS
        apply computesTransporter_none
        have hc := hS.1.1 rfl
        rw [← Set.not_nonempty_iff_eq_empty] at hc ⊢
        rwa [pointTransporter_nonempty_iff_centered hn]
      · rw [hsh] at hS
        obtain ⟨hCv, hCr⟩ := hS.2 C rfl
        have horth : ∀ i, form G (C.src i) (centerF G F) = 0 := by
          intro i
          have hmem : realize b (C.src i) ∈ direction (F.map (realize b)).toFinset := by
            apply span_centered_le_direction
            rw [hCr.1]
            exact subset_span ⟨i, rfl⟩
          have h := inner_center_eq_zero hmem
          rw [← ho, inner_realize hb] at h
          exact_mod_cast h
        have horth' : ∀ i, form G' (C.rep i) (centerF G' F') = 0 := by
          intro i
          have hmem : realize b' (C.rep i) ∈ direction (F'.map (realize b')).toFinset := by
            apply span_centered_le_direction
            rw [hCr.2.1]
            exact subset_span ⟨i, rfl⟩
          have h := inner_center_eq_zero hmem
          rw [← ho', inner_realize hb'] at h
          exact_mod_cast h
        exact computesTransporter_some hb hb'
          (valid_centerExtend hb hb' hli hCv horth horth' hform.symm)
          (realizes_centerExtend ho ho' hn hCr)
    · rw [ite_eq_left hform]
      exact computesTransporter_none
        (pointTransporter_eq_empty_of_form_centerF_ne hQ hQ' hb hb' hbQ hbQ' hform)
  · rw [ite_eq_left hlen]
    exact computesTransporter_none (pointTransporter_eq_empty_of_length_ne hli hli' hF hF' hlen)

end Centering

end Algorithm

end SingleExponentialLIP
