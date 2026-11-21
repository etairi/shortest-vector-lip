import SingleExponentialLIP.Cost.PotentialTreeValid

/-!
# Linear fuel suffices for the potential call tree (Proposition 2, Theorem 3)

The potential call tree of Algorithm 1.1 (`SingleExponentialLIP/Cost/PotentialTree.lean`) is
defined with fuel. This module shows that a linear amount of fuel exhausts the recursion: for
lattices in a rational form, once the fuel is at least `fuelBound D = 6D + 2` at a lattice call of
rank `D`, or at least `finiteFuelBound D d = 5D + d + 1` at a finite call of block `D` and
dimension `d`, one more unit of fuel does not change the tree (`latticeTree_succ_eq`,
`finiteTree_succ_eq`). Hence the tree is independent of the fuel above the bound
(`latticeTree_eq_of_le`, `finiteTree_eq_of_le`). Informally, since every edge of the tree consumes
one unit of fuel, the potential tree of a rank-`n` lattice call has depth at most `6n + 2`, the
`O(n)` depth used in the proof of Theorem 3 (depth itself is not formalized here).

The proof is the termination argument of Proposition 2, made quantitative: the bounds decrease by
at least one along every edge.

* lattice → finite: the shells of the projection chain of a rank-`D` lattice span `d ≤ D`
  dimensions, and `finiteFuelBound D d + 1 ≤ fuelBound D`;
* finite → finite (fibers in Step 4, levels in Step 5): the centered dimension drops, `d' < d`
  (`SingleExponentialLIP/Shell/Children.lean`);
* finite → lattice (Steps 3, 4, 5): the child lattice has rank `r` with `3r ≤ 2d` and `1 ≤ d`
  (Eq. (18): `3r < 2d`, `3r ≤ d` and `2r ≤ d` respectively), and then
  `fuelBound r + 1 ≤ finiteFuelBound D d`.
-/

noncomputable section

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

/-! ### The fuel bounds -/

/-- Fuel sufficient for a lattice call of rank `D`: `6D + 2`. -/
def fuelBound (D : ℕ) : ℕ := 6 * D + 2

/-- Fuel sufficient for a finite call of block `D` whose configuration spans `d` dimensions:
`5D + d + 1`. -/
def finiteFuelBound (D d : ℕ) : ℕ := 5 * D + d + 1

/-- Lattice → finite: a shell spanning `d ≤ D` dimensions needs one unit of fuel less than its
lattice call. -/
theorem finiteFuelBound_add_one_le {D d : ℕ} (hd : d ≤ D) :
    finiteFuelBound D d + 1 ≤ fuelBound D := by
  unfold finiteFuelBound fuelBound
  omega

/-- Finite → finite: a child call of smaller dimension needs less fuel. -/
theorem finiteFuelBound_lt {D d d' : ℕ} (h : d' < d) :
    finiteFuelBound D d' < finiteFuelBound D d := by
  unfold finiteFuelBound
  omega

/-- Finite → lattice: a lattice child of rank `r` with `3r ≤ 2d` of a finite call of dimension
`1 ≤ d ≤ D` needs one unit of fuel less than the finite call. -/
theorem fuelBound_add_one_le {D d r : ℕ} (hd : d ≤ D) (hd1 : 1 ≤ d) (hr : 3 * r ≤ 2 * d) :
    fuelBound r + 1 ≤ finiteFuelBound D d := by
  unfold fuelBound finiteFuelBound
  omega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [Module ℚ E] [IsScalarTower ℚ ℝ E]

variable {Q : Submodule ℚ E}

/-! ### One step of the induction -/

/-- **A lattice call is stable** once its shells are stable one fuel level down. -/
theorem latticeTree_succ_succ_eq (hQ : IsRationalForm Q) {f : ℕ}
    (ihF : ∀ (D : ℕ) (X : Finset E) (ρ : ℝ) (X' : Finset E) (ρ' : ℝ), GoodFinite Q D X ρ →
      finiteFuelBound D (Module.finrank ℝ (span ℝ (X : Set E))) ≤ f →
      finiteTree (f + 1) D X ρ X' ρ' = finiteTree f D X ρ X' ρ')
    {K : AddSubgroup E} (hK : (K : Set E) ⊆ Q) (K' : AddSubgroup E)
    (hf : fuelBound (Module.finrank ℝ (latticeSpan K)) ≤ f + 1) :
    latticeTree (f + 1 + 1) K K' = latticeTree (f + 1) K K' := by
  conv_lhs => rw [latticeTree]
  conv_rhs => rw [latticeTree]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨⟨X, ρ⟩, ⟨X', ρ'⟩⟩ := p
  obtain ⟨hp1, -⟩ := List.of_mem_zip hp
  obtain ⟨K₀, h₀, hne, hK₀, hspan, he⟩ := mem_shellChain hQ hK hp1
  obtain ⟨hX, hρ⟩ := Prod.mk.inj he
  subst hX hρ
  have hd : Module.finrank ℝ (span ℝ ((shortestShell K₀ h₀ : Finset E) : Set E)) ≤
      Module.finrank ℝ (latticeSpan K) :=
    Submodule.finrank_mono ((shellSpan_le K₀ h₀).trans hspan)
  have hb : finiteFuelBound (Module.finrank ℝ (latticeSpan K))
      (Module.finrank ℝ (span ℝ ((shortestShell K₀ h₀ : Finset E) : Set E))) ≤ f := by
    have := finiteFuelBound_add_one_le hd
    omega
  exact ihF _ _ _ _ _ ⟨fun _ => isShellConfig_shortestShell h₀ hne,
    fun x hx => hK₀ ((mem_shortestShell (hK := h₀)).1 (Finset.mem_coe.1 hx)).1, hd⟩ hb

/-- **A finite call is stable** once its children are stable one fuel level down. -/
theorem finiteTree_succ_succ_eq (hQ : IsRationalForm Q) {f : ℕ}
    (ihL : ∀ K K' : AddSubgroup E, (K : Set E) ⊆ Q →
      fuelBound (Module.finrank ℝ (latticeSpan K)) ≤ f →
      latticeTree (f + 1) K K' = latticeTree f K K')
    (ihF : ∀ (D : ℕ) (X : Finset E) (ρ : ℝ) (X' : Finset E) (ρ' : ℝ), GoodFinite Q D X ρ →
      finiteFuelBound D (Module.finrank ℝ (span ℝ (X : Set E))) ≤ f →
      finiteTree (f + 1) D X ρ X' ρ' = finiteTree f D X ρ X' ρ')
    {D : ℕ} {X : Finset E} {ρ : ℝ} (hg : GoodFinite Q D X ρ) (X' : Finset E) (ρ' : ℝ)
    (hf : finiteFuelBound D (Module.finrank ℝ (span ℝ (X : Set E))) ≤ f + 1) :
    finiteTree (f + 1 + 1) D X ρ X' ρ' = finiteTree (f + 1) D X ρ X' ρ' := by
  -- a lattice child of rank `r` with `3r ≤ 2d` and `1 ≤ d` is stable
  have hlat : ∀ K₁ K₁' : AddSubgroup E, (K₁ : Set E) ⊆ Q →
      1 ≤ Module.finrank ℝ (span ℝ (X : Set E)) →
      3 * Module.finrank ℝ (latticeSpan K₁) ≤ 2 * Module.finrank ℝ (span ℝ (X : Set E)) →
      latticeTree (f + 1) K₁ K₁' = latticeTree f K₁ K₁' := fun K₁ K₁' hK₁ hd1 hr =>
    ihL K₁ K₁' hK₁ (by have := fuelBound_add_one_le hg.dim_le hd1 hr; omega)
  -- a finite child of smaller dimension is stable
  have hfin : ∀ (Y : Finset E) (σ : ℝ) (Y' : Finset E) (σ' : ℝ), GoodFinite Q D Y σ →
      Module.finrank ℝ (span ℝ (Y : Set E)) < Module.finrank ℝ (span ℝ (X : Set E)) →
      finiteTree (f + 1) D Y σ Y' σ' = finiteTree f D Y σ Y' σ' := fun Y σ Y' σ' hY hlt =>
    ihF D Y σ Y' σ' hY (by have := finiteFuelBound_lt (D := D) hlt; omega)
  conv_lhs => rw [finiteTree]
  conv_rhs => rw [finiteTree]
  split_ifs with hb hδ h3
  · -- base cases
    rfl
  all_goals
    have hX2 : 2 ≤ X.card := by omega
    have hwin : largeShellCutoff D ≤ window X.card := by omega
    have hconf := hg.config hX2
    have hJ : LocallyFinite (AddSubgroup.closure (X : Set E)) :=
      hQ.locallyFinite_closure X.finite_toSet hg.sub
    have hJQ : (AddSubgroup.closure (X : Set E) : Set E) ⊆ Q := closure_subset_rat hg.sub
    have hWV : realCut X ρ ≤ span ℝ (X : Set E) := realCut_le_span ρ
    have hdW : Module.finrank ℝ (realCut X ρ) ≤ Module.finrank ℝ (span ℝ (X : Set E)) :=
      Submodule.finrank_mono hWV
  · -- Step 3: two lattice calls of rank `< 2d/3`
    have h1 := finrank_latticeSpan_cutLattice_le (AddSubgroup.closure (X : Set E)) (realCut X ρ)
    have h2 := finrank_latticeSpan_projAway_closure hWV
    rw [hlat (cutLattice (AddSubgroup.closure (X : Set E)) (realCut X ρ))
        (cutLattice (AddSubgroup.closure (X' : Set E)) (realCut X' ρ')) (fun x hx => hJQ hx.1)
        (by omega) (by omega),
      hlat (projAway (realCut X ρ) (AddSubgroup.closure (X : Set E)))
        (projAway (realCut X' ρ') (AddSubgroup.closure (X' : Set E)))
        (projAway_subset_rat hQ (ratCut_map_le hg.sub ρ) hJQ) (by omega) (by omega)]
  · -- Step 4: the label lattice, of rank `≤ d/3`, and fibers of smaller dimension
    set C := smallSide (realCut X ρ) (span ℝ (X : Set E)) with hC
    have hCV : C ≤ span ℝ (X : Set E) := smallSide_le hWV
    have hdC := finrank_smallSide hWV
    rw [← hC] at hdC
    obtain ⟨hW0, hWd⟩ := realCut_pos_lt hJ ρ hδ
    have hC0 : C ≠ ⊥ := by
      intro h0
      rw [h0, finrank_bot] at hdC
      omega
    have hgood : ∀ y : E,
        GoodFinite Q D (centered (fiber C X y)) (centeredRadius (fiber C X y) ρ) :=
      fun y => ⟨fun h2 => hconf.centered (fiber_subset C X y) (by rwa [card_centered] at h2),
        centered_subset_rat hQ fun x hx => hg.sub (Finset.mem_coe.2
          (fiber_subset C X y (Finset.mem_coe.1 hx))),
        by have := finrank_span_centered_fiber_add_le hCV y; have := hg.dim_le; omega⟩
    have hF : ∀ (y : E) (Y' : Finset E) (σ' : ℝ),
        finiteTree (f + 1) D (centered (fiber C X y)) (centeredRadius (fiber C X y) ρ) Y' σ' =
          finiteTree f D (centered (fiber C X y)) (centeredRadius (fiber C X y) ρ) Y' σ' :=
      fun y Y' σ' => hfin _ _ _ _ (hgood y) (finrank_span_centered_fiber_lt hCV hC0 y)
    have hrank : Module.finrank ℝ (latticeSpan (AddSubgroup.closure (labels C X : Set E))) =
        Module.finrank ℝ C := by
      rw [latticeSpan_closure, span_labels hCV]
    have hL : ∀ K₁' : AddSubgroup E,
        latticeTree (f + 1) (AddSubgroup.closure (labels C X : Set E)) K₁' =
          latticeTree f (AddSubgroup.closure (labels C X : Set E)) K₁' :=
      fun K₁' => hlat _ K₁' (closure_subset_rat (labels_smallSide_subset_rat hQ hg.sub ρ))
        (by omega) (by omega)
    simp only [hF, hL]
  · -- Step 5: levels of smaller dimension and star lattices of rank `≤ d/2`
    have hδ0 : dichotomyMax (ratStar X ρ) = 0 :=
      le_antisymm (not_lt.1 hδ) (dichotomyMax_nonneg _)
    have hZ : (eligible X ρ).Nonempty := eligible_nonempty hX2 hwin
    have hne := hZ.coe_sort
    have z₁ : eligible X ρ := ⟨hZ.choose, hZ.choose_spec⟩
    have hk' : pivotCount X ρ = greedyStop (ratStar X ρ) := pivotCount_eq hZ
    have hdQ : Module.finrank ℝ (span ℝ (X : Set E)) = Module.finrank ℚ (span ℚ (X : Set E)) :=
      finrank_span_real_eq hJ subset_rfl
    have hstar_pos : ∀ z : eligible X ρ, 1 ≤ Module.finrank ℚ (ratStar X ρ z) := by
      intro z
      rw [finrank_ratStar hJ ρ z]
      have hz0 : (z : E) ≠ 0 := by
        intro h0
        have := hconf.norm_eq z (eligible_subset X ρ z.2)
        rw [h0, norm_zero] at this
        exact hconf.radius_pos.ne this
      have hzmem : (z : E) ∈ span ℝ (star X ρ z : Set E) :=
        subset_span (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
      have hne0 : span ℝ (star X ρ z : Set E) ≠ ⊥ := fun h => hz0 (by
        rw [h] at hzmem
        exact (Submodule.mem_bot ℝ).1 hzmem)
      exact Nat.one_le_iff_ne_zero.2 fun h0 => hne0 (Submodule.finrank_eq_zero.1 h0)
    have hR : 0 < totalRank (ratStar X ρ) := by
      unfold totalRank
      exact lt_of_lt_of_le (hstar_pos z₁)
        (Finset.single_le_sum (f := fun z => Module.finrank ℚ (ratStar X ρ z))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ z₁))
    have hd0 : 0 < Module.finrank ℚ (span ℚ (X : Set E)) :=
      lt_of_lt_of_le (hstar_pos z₁) (Submodule.finrank_le _)
    have hU : starSpan X ρ (fun i : Fin (pivotCount X ρ) => pivot X ρ i) ≤
        span ℝ (X : Set E) :=
      starSpan_le fun i => pivot_mem hZ i
    have hUQ : (⋃ i : Fin (pivotCount X ρ), (star X ρ (pivot X ρ i) : Set E)) ⊆ Q :=
      Set.iUnion_subset fun i x hx => hg.sub (Finset.mem_coe.2
        (star_subset (pivot_mem hZ i) (Finset.mem_coe.1 hx)))
    -- the star span has at least half the dimension (the greedy stopping rule)
    have hspec := greedyStop_spec (ratStar X ρ) hδ0 hR
    rw [← hk', finrank_greedySpan_eq hJ hZ (pivotCount X ρ), ← hdQ] at hspec
    have h2 := finrank_latticeSpan_projAway_closure hU
    have hF : ∀ (i : ℕ) (a : ℝ) (Y' : Finset E) (σ' : ℝ),
        finiteTree (f + 1) D (centered (level X ρ a (pivot X ρ i)))
          (centeredRadius (level X ρ a (pivot X ρ i)) ρ) Y' σ' =
        finiteTree f D (centered (level X ρ a (pivot X ρ i)))
          (centeredRadius (level X ρ a (pivot X ρ i)) ρ) Y' σ' := by
      intro i a Y' σ'
      have hz := pivot_mem hZ i
      exact hfin _ _ _ _
        ⟨fun h2 => hconf.centered (level_subset X ρ a _) (by rwa [card_centered] at h2),
          centered_subset_rat hQ fun x hx => hg.sub (Finset.mem_coe.2
            (level_subset X ρ a _ (Finset.mem_coe.1 hx))),
          (finrank_span_centered_level_lt hconf hz a).le.trans hg.dim_le⟩
        (finrank_span_centered_level_lt hconf hz a)
    have hL : ∀ K₁' : AddSubgroup E,
        latticeTree (f + 1)
          (projAway (starSpan X ρ fun i : Fin (pivotCount X ρ) => pivot X ρ i)
            (AddSubgroup.closure (X : Set E))) K₁' =
        latticeTree f
          (projAway (starSpan X ρ fun i : Fin (pivotCount X ρ) => pivot X ρ i)
            (AddSubgroup.closure (X : Set E))) K₁' :=
      fun K₁' => hlat _ K₁' (projAway_span_subset_rat hQ hUQ hJQ) (by omega) (by omega)
    simp only [hF, hL]

/-! ### Stabilization -/

/-- **Stabilization of the potential call tree**, for both kinds of calls at once: above the
linear bounds, one more unit of fuel does not change the tree. -/
theorem potentialTree_succ_eq (hQ : IsRationalForm Q) (f : ℕ) :
    (∀ K K' : AddSubgroup E, (K : Set E) ⊆ Q →
      fuelBound (Module.finrank ℝ (latticeSpan K)) ≤ f →
      latticeTree (f + 1) K K' = latticeTree f K K') ∧
    (∀ (D : ℕ) (X : Finset E) (ρ : ℝ) (X' : Finset E) (ρ' : ℝ), GoodFinite Q D X ρ →
      finiteFuelBound D (Module.finrank ℝ (span ℝ (X : Set E))) ≤ f →
      finiteTree (f + 1) D X ρ X' ρ' = finiteTree f D X ρ X' ρ') := by
  induction f with
  | zero =>
    refine ⟨fun K K' _ hf => ?_, fun D X ρ X' ρ' _ hf => ?_⟩
    · unfold fuelBound at hf
      omega
    · unfold finiteFuelBound at hf
      omega
  | succ f ih =>
    exact ⟨fun K K' hK hf => latticeTree_succ_succ_eq hQ ih.2 hK K' hf,
      fun D X ρ X' ρ' hg hf => finiteTree_succ_succ_eq hQ ih.1 ih.2 hg X' ρ' hf⟩

/-- **Linear fuel suffices for a lattice call.** For a lattice `K` of rank `D` in a rational form
and fuel `f ≥ 6D + 2`, one more unit of fuel does not change the potential call tree of
`L(K, K')`. -/
theorem latticeTree_succ_eq (hQ : IsRationalForm Q) {K : AddSubgroup E} (hK : (K : Set E) ⊆ Q)
    (K' : AddSubgroup E) {f : ℕ} (hf : fuelBound (Module.finrank ℝ (latticeSpan K)) ≤ f) :
    latticeTree (f + 1) K K' = latticeTree f K K' :=
  (potentialTree_succ_eq hQ f).1 K K' hK hf

/-- **Linear fuel suffices for a finite call.** For good data `X` of block `D` spanning `d`
dimensions and fuel `f ≥ 5D + d + 1`, one more unit of fuel does not change the potential call
tree of `Shell_D(X, X')`. -/
theorem finiteTree_succ_eq (hQ : IsRationalForm Q) {D : ℕ} {X : Finset E} {ρ : ℝ}
    (hg : GoodFinite Q D X ρ) (X' : Finset E) (ρ' : ℝ) {f : ℕ}
    (hf : finiteFuelBound D (Module.finrank ℝ (span ℝ (X : Set E))) ≤ f) :
    finiteTree (f + 1) D X ρ X' ρ' = finiteTree f D X ρ X' ρ' :=
  (potentialTree_succ_eq hQ f).2 D X ρ X' ρ' hg hf

/-- **The potential tree of a lattice call is independent of the fuel** above `6D + 2`, where
`D` is the rank of `K`. -/
theorem latticeTree_eq_of_le (hQ : IsRationalForm Q) {K : AddSubgroup E} (hK : (K : Set E) ⊆ Q)
    (K' : AddSubgroup E) {f g : ℕ} (hf : fuelBound (Module.finrank ℝ (latticeSpan K)) ≤ f)
    (hfg : f ≤ g) : latticeTree g K K' = latticeTree f K K' := by
  induction g, hfg using Nat.le_induction with
  | base => rfl
  | succ g hfg ih => rw [latticeTree_succ_eq hQ hK K' (hf.trans hfg), ih]

/-- **The potential tree of a finite call is independent of the fuel** above `5D + d + 1`. -/
theorem finiteTree_eq_of_le (hQ : IsRationalForm Q) {D : ℕ} {X : Finset E} {ρ : ℝ}
    (hg : GoodFinite Q D X ρ) (X' : Finset E) (ρ' : ℝ) {f g : ℕ}
    (hf : finiteFuelBound D (Module.finrank ℝ (span ℝ (X : Set E))) ≤ f) (hfg : f ≤ g) :
    finiteTree g D X ρ X' ρ' = finiteTree f D X ρ X' ρ' := by
  induction g, hfg using Nat.le_induction with
  | base => rfl
  | succ g hfg ih => rw [finiteTree_succ_eq hQ hg X' ρ' (hf.trans hfg), ih]

end SingleExponentialLIP
