import SingleExponentialLIP.Cost.PotentialTree

/-!
# Facts about the data of the potential call tree

Lemmas used to verify that the potential call tree (`SingleExponentialLIP/Cost/PotentialTree.lean`)
satisfies the invariants of `CallTree.Valid`:

* **rational closure**: under a rational form `Q` containing the input lattice, every lattice and
  configuration created by the recursion lies in `Q` (projections away from rational subspaces,
  labels on either side of the cut, centered subsets);
* **the projection chain**: its length is at most the rank, and its members are shortest shells of
  nonzero lattices in `Q` whose spans lie in the original span;
* **headers**: `A ≤ 3^d`, `0 < s` and `1/s ≤ M_h` at every large finite call;
* **ranks**: the ranks of the lattice children of Steps 3, 4 and 5 (Eq. (18)), and the small side
  of the cut.
-/

noncomputable section

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [Module ℚ E] [IsScalarTower ℚ ℝ E]

variable {Q : Submodule ℚ E}

/-! ### Rational closure -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] [IsScalarTower ℚ ℝ E] in
theorem closure_subset_rat {S : Set E} (hS : S ⊆ Q) : (AddSubgroup.closure S : Set E) ⊆ Q := by
  have : AddSubgroup.closure S ≤ Q.toAddSubgroup := (AddSubgroup.closure_le _).2 hS
  exact fun x hx => this hx

omit [DecidableEq E] in
/-- Projection away from the real span of a rational subspace preserves the rational form. -/
theorem projAway_subset_rat (hQ : IsRationalForm Q) {A : Submodule ℚ E} (hA : A ≤ Q)
    {K : AddSubgroup E} (hK : (K : Set E) ⊆ Q) :
    (projAway (span ℝ (A : Set E)) K : Set E) ⊆ Q := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_projAway.1 hy
  exact hQ.starProjection_orthogonal_mem hA (hK hx)

omit [DecidableEq E] in
/-- Projection away from the real span of a set in the rational form preserves the form. -/
theorem projAway_span_subset_rat (hQ : IsRationalForm Q) {S : Set E} (hS : S ⊆ Q)
    {K : AddSubgroup E} (hK : (K : Set E) ⊆ Q) : (projAway (span ℝ S) K : Set E) ⊆ Q := by
  have h := projAway_subset_rat hQ (A := span ℚ S) (span_le.2 hS) hK
  rwa [span_span_of_tower] at h

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- On `V ⊇ W`, the projection onto `W⊥ ∩ V` is the projection onto `W⊥`. -/
theorem starProjection_inf_orthogonal_eq {W V : Submodule ℝ E} (hWV : W ≤ V) {x : E}
    (hx : x ∈ V) : (Wᗮ ⊓ V).starProjection x = Wᗮ.starProjection x := by
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · refine ⟨starProjection_apply_mem _ _, ?_⟩
    rw [starProjection_orthogonal_val]
    exact sub_mem hx (hWV (starProjection_apply_mem W x))
  · intro w hw
    rw [starProjection_orthogonal_val, sub_sub_cancel]
    exact inner_right_of_mem_orthogonal (starProjection_apply_mem W x) hw.1

omit [FiniteDimensional ℝ E] [IsScalarTower ℚ ℝ E] in
theorem realCut_eq (X : Finset E) (ρ : ℝ) :
    realCut X ρ = span ℝ (((ratCut X ρ).map (span ℚ (X : Set E)).subtype : Submodule ℚ E) :
      Set E) := rfl

omit [FiniteDimensional ℝ E] [IsScalarTower ℚ ℝ E] in
theorem ratCut_map_le {X : Finset E} (hX : (X : Set E) ⊆ Q) (ρ : ℝ) :
    (ratCut X ρ).map (span ℚ (X : Set E)).subtype ≤ Q :=
  (Submodule.map_subtype_le _ _).trans (span_le.2 hX)

/-- The labels on either side of the cut lie in the rational form. -/
theorem labels_smallSide_subset_rat (hQ : IsRationalForm Q) {X : Finset E}
    (hX : (X : Set E) ⊆ Q) (ρ : ℝ) :
    (labels (smallSide (realCut X ρ) (span ℝ (X : Set E))) X : Set E) ⊆ Q := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  have hA := ratCut_map_le hX ρ
  have hxQ : x ∈ Q := hX (Finset.mem_coe.2 hx)
  unfold smallSide
  split_ifs
  · exact hA (hQ.starProjection_mem_of_eq hA (realCut_eq X ρ) hxQ)
  · rw [starProjection_inf_orthogonal_eq (realCut_le_span ρ) (subset_span hx)]
    exact hQ.starProjection_orthogonal_mem hA hxQ

omit [DecidableEq E] in
/-- Centered subsets of the rational form lie in the rational form. -/
theorem centered_subset_rat (hQ : IsRationalForm Q) {F : Finset E} (hF : (F : Set E) ⊆ Q) :
    (centered F : Set E) ⊆ Q := by
  intro y hy
  have hx := mem_centered_iff.1 (Finset.mem_coe.1 hy)
  have h1 : y + center F ∈ Q := hF (Finset.mem_coe.2 hx)
  have h2 := hQ.center_mem hF
  have : y = (y + center F) - center F := by abel
  rw [this]
  exact sub_mem h1 h2

/-! ### The projection chain -/

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
theorem length_shellChain_le (n : ℕ) (K : AddSubgroup E) : (shellChain n K).length ≤ n := by
  induction n generalizing K with
  | zero => simp [shellChain]
  | succ n ih =>
    rw [shellChain]
    split_ifs with h
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih _)
    · simp

omit [DecidableEq E] in
/-- The members of the projection chain are shortest shells of nonzero lattices in the rational
form whose spans lie in the original span. -/
theorem mem_shellChain (hQ : IsRationalForm Q) {n : ℕ} {K : AddSubgroup E}
    (hK : (K : Set E) ⊆ Q) {p : Finset E × ℝ} (hp : p ∈ shellChain n K) :
    ∃ (K₀ : AddSubgroup E) (h₀ : LocallyFinite K₀), (∃ v ∈ K₀, v ≠ 0) ∧ (K₀ : Set E) ⊆ Q ∧
      latticeSpan K₀ ≤ latticeSpan K ∧ p = (shortestShell K₀ h₀, minNorm K₀) := by
  induction n generalizing K with
  | zero => simp [shellChain] at hp
  | succ n ih =>
    rw [shellChain] at hp
    split_ifs at hp with h
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨K, h.1, h.2, hK, le_rfl, rfl⟩
      · have hS : (shortestShell K h.1 : Set E) ⊆ Q :=
          fun x hx => hK (mem_shortestShell.1 (Finset.mem_coe.1 hx)).1
        have hK' : (shellQuotient K h.1 : Set E) ⊆ Q := projAway_span_subset_rat hQ hS hK
        obtain ⟨K₀, h₀, hne, hK₀, hspan, rfl⟩ := ih hK' hp
        exact ⟨K₀, h₀, hne, hK₀, hspan.trans (latticeSpan_shellQuotient_le K h.1), rfl⟩
    · simp at hp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] [Module ℚ E]
  [IsScalarTower ℚ ℝ E] in
/-- A shortest shell is a configuration (5) with radius `λ₁`. -/
theorem isShellConfig_shortestShell {K : AddSubgroup E} (hK : LocallyFinite K)
    (hne : ∃ v ∈ K, v ≠ 0) : IsShellConfig (shortestShell K hK) (minNorm K) :=
  ⟨minNorm_pos hK hne, fun _ hx => (mem_shortestShell.1 hx).2.2,
    fun _ hx _ hy hxy => minNorm_le_norm_sub hx hy hxy⟩

/-! ### Good finite data and headers -/

/-- Good data for a finite call of block `D`: a configuration (when it has two points) in the
rational form spanning at most `D` dimensions. -/
structure GoodFinite (Q : Submodule ℚ E) (D : ℕ) (X : Finset E) (ρ : ℝ) : Prop where
  config : 2 ≤ X.card → IsShellConfig X ρ
  sub : (X : Set E) ⊆ Q
  dim_le : Module.finrank ℝ (span ℝ (X : Set E)) ≤ D

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The header invariants of a finite call: `A ≤ 3^d`; in a large window `0 < s` and, for
`D ≥ 2^192`, `1/s ≤ M_h` (Eq. (7)). -/
theorem header_valid {D : ℕ} {X : Finset E} {ρ : ℝ}
    (hconf : 2 ≤ X.card → IsShellConfig X ρ)
    (hdim : Module.finrank ℝ (span ℝ (X : Set E)) ≤ D) :
    X.card ≤ 3 ^ Module.finrank ℝ (span ℝ (X : Set E)) ∧
      (2 ≤ X.card → largeShellCutoff D ≤ window X.card →
        0 < threshold X ρ ∧
          (2 ^ 192 ≤ D → 1 / threshold X ρ ≤ levelBound D (window X.card))) := by
  refine ⟨?_, fun hX hD => ⟨threshold_pos (hconf hX) hX hdim hD, fun hD0 => ?_⟩⟩
  · rcases Nat.lt_or_ge X.card 2 with h | h
    · exact (show X.card ≤ 1 by omega).trans (Nat.one_le_pow _ _ (by norm_num))
    · have hc := hconf h
      exact card_le_three_pow_finrank_span X hc.radius_pos hc.norm_eq hc.dist_ge
  · have := inv_threshold_le (hconf hX) hX hdim hD hD0
    unfold levelBound
    exact this

/-! ### Ranks of the lattice children (Eq. (18)) -/

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- The span of `J ∩ W` lies in `W`. -/
theorem finrank_latticeSpan_cutLattice_le (J : AddSubgroup E) (W : Submodule ℝ E) :
    Module.finrank ℝ (latticeSpan (cutLattice J W)) ≤ Module.finrank ℝ W := by
  apply Submodule.finrank_mono
  rw [latticeSpan, span_le]
  exact fun x hx => hx.2

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- `rk(π_{W⊥} ℤX) = dim ⟨X⟩ − dim W` for `W ≤ ⟨X⟩` (Proposition 1). -/
theorem finrank_latticeSpan_projAway_closure {X : Set E} {W : Submodule ℝ E}
    (hW : W ≤ span ℝ X) :
    Module.finrank ℝ (latticeSpan (projAway W (AddSubgroup.closure X))) + Module.finrank ℝ W =
      Module.finrank ℝ (span ℝ X) := by
  have hW' : W ≤ latticeSpan (AddSubgroup.closure X) := by rwa [latticeSpan_closure]
  rw [finrank_latticeSpan_projAway hW', latticeSpan_closure]

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
/-- The small side has dimension `min(dim W, dim V − dim W)` and lies in `V`. -/
theorem finrank_smallSide {W V : Submodule ℝ E} (hWV : W ≤ V) :
    Module.finrank ℝ (smallSide W V) =
      min (Module.finrank ℝ W) (Module.finrank ℝ V - Module.finrank ℝ W) := by
  have h := Submodule.finrank_add_inf_finrank_orthogonal hWV
  by_cases hle : Module.finrank ℝ W ≤ Module.finrank ℝ V - Module.finrank ℝ W
  · rw [smallSide, ite_eq_left hle]
    exact (min_eq_left hle).symm
  · rw [smallSide, ite_eq_right hle, min_eq_right (by omega)]
    omega

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
theorem smallSide_le {W V : Submodule ℝ E} (hWV : W ≤ V) : smallSide W V ≤ V := by
  unfold smallSide
  split_ifs
  · exact hWV
  · exact inf_le_right

end SingleExponentialLIP
