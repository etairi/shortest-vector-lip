import SingleExponentialLIP.Cost.PotentialTreeFacts

/-!
# Validity of the potential call tree (Lemma 19, Theorem 3)

Every node of the potential call tree of Algorithm 1.1 satisfies the invariants of
`CallTree.Valid`, for lattices inside a rational form (`valid_potentialTree`). Consequently the
potential tree of a rank-`n` lattice pair has at most `2^{2^199 n}` nodes
(`nodes_latticeTree_le`), for every amount of fuel.

The invariants are verified step by step:

* **lattice calls**: at most `D` shells, each spanning at most `D` dimensions;
* **headers**: `A ≤ 3^d`, `0 < s`, `1/s ≤ M_h` (Lemma 6 and Eq. (7));
* **Step 3**: two lattice calls of rank at most `2d/3` (Eq. (18));
* **Step 4**: one label lattice of rank at most `d/3`; fibers of smaller centered dimension, at
  least one and at most `A` points, threshold at most `s` in the same window (Lemma 6), and squared
  sizes summing to at most `A²` (Eq. (31));
* **Step 5**: `1 ≤ k ≤ A` and `k log₂ A ≤ 16 d` (Eq. (34)); levels of smaller centered dimension
  whose reciprocal threshold grows by one in the same window (Eq. (9)), at most `kA²` of them; and
  at most `A^k` star lattices of rank at most `d/2`.
-/

noncomputable section

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [Module ℚ E] [IsScalarTower ℚ ℝ E]

variable {Q : Submodule ℚ E}

/-- Assembling the validity of a finite call. -/
theorem valid_finite_of {D d A : ℕ} {s : ℝ} {k : ℕ} {cs : List (EdgeKind × CallTree)}
    (hvalid : ∀ p ∈ cs, p.2.Valid) (hA : A ≤ 3 ^ d) (hd : d ≤ D)
    (hbase : A ≤ 1 ∨ window A < largeShellCutoff D → cs = [])
    (hlarge : 2 ≤ A → largeShellCutoff D ≤ window A →
      0 < s ∧ (2 ^ 192 ≤ D → 1 / s ≤ levelBound D (window A)) ∧
        (CallTree.CutStep d cs ∨ CallTree.FiberStep 1 D d A s cs ∨
          CallTree.StarStep D d A s k cs)) :
    (CallTree.finite D d A s k cs).Valid :=
  CallTree.ValidWith.finite hvalid hA hd hbase hlarge

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] in
theorem pointCount_finite (D d A : ℕ) (s : ℝ) (k : ℕ) (cs : List (EdgeKind × CallTree)) :
    (CallTree.finite D d A s k cs).pointCount = A := rfl

/-! ### Step 5: the greedy pivots -/

section Pivots

variable {X : Finset E} {ρ : ℝ}

omit [FiniteDimensional ℝ E] [IsScalarTower ℚ ℝ E] in
theorem pivotCount_eq (hZ : (eligible X ρ).Nonempty) :
    haveI := hZ.coe_sort
    pivotCount X ρ = greedyStop (ratStar X ρ) := by
  rw [pivotCount, dite_eq_left hZ]

omit [FiniteDimensional ℝ E] [IsScalarTower ℚ ℝ E] in
theorem pivot_eq (hZ : (eligible X ρ).Nonempty) (i : ℕ) :
    haveI := hZ.coe_sort
    pivot X ρ i = ((greedyIndex (ratStar X ρ) i : eligible X ρ) : E) := by
  rw [pivot, dite_eq_left hZ]

omit [FiniteDimensional ℝ E] [IsScalarTower ℚ ℝ E] in
theorem pivot_mem (hZ : (eligible X ρ).Nonempty) (i : ℕ) : pivot X ρ i ∈ X := by
  rw [pivot_eq hZ]
  exact eligible_subset X ρ (Subtype.prop _)

/-- The greedy span has the real dimension of the star span of the pivots. -/
theorem finrank_greedySpan_eq (hJ : LocallyFinite (AddSubgroup.closure (X : Set E)))
    (hZ : (eligible X ρ).Nonempty) (k : ℕ) :
    haveI := hZ.coe_sort
    Module.finrank ℚ (greedySpan (ratStar X ρ) k) =
      Module.finrank ℝ (starSpan X ρ fun i : Fin k => pivot X ρ i) := by
  have := hZ.coe_sort
  have hsub : (⋃ i : Fin k, (star X ρ (pivot X ρ i) : Set E)) ⊆ X :=
    Set.iUnion_subset fun i => Finset.coe_subset.2 (star_subset (pivot_mem hZ i))
  have hmap : (greedySpan (ratStar X ρ) k).map (span ℚ (X : Set E)).subtype =
      span ℚ (⋃ i : Fin k, (star X ρ (pivot X ρ i) : Set E)) := by
    rw [greedySpan_eq_iSup, Submodule.map_iSup, Submodule.span_iUnion]
    refine iSup_congr fun i => ?_
    rw [ratStar, Submodule.map_comap_subtype, pivot_eq hZ]
    exact inf_eq_right.2
      (span_mono (Finset.coe_subset.2 (star_subset (eligible_subset X ρ (Subtype.prop _)))))
  rw [← Submodule.finrank_map_subtype_eq, hmap, ← finrank_span_real_eq hJ hsub]
  rfl

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The eligible pivots are nonempty in a large window. -/
theorem eligible_nonempty {D : ℕ} (hX : 2 ≤ X.card) (hD : largeShellCutoff D ≤ window X.card) :
    (eligible X ρ).Nonempty := by
  obtain ⟨hB, hBX⟩ := shellQuota_bounds (X := X) hX hD
  obtain ⟨z, hz, -, -, -, hzq⟩ := quantile_spec (X := X) (c := corr ρ) (by omega) (by omega)
  exact ⟨z, Finset.mem_filter.2 ⟨hz, hzq⟩⟩

end Pivots

/-! ### The main induction -/

/-- **Validity of one finite call**, given validity one fuel level down. -/
theorem valid_finiteTree_succ (hQ : IsRationalForm Q) {n : ℕ}
    (ihL : ∀ K K' : AddSubgroup E, (K : Set E) ⊆ Q → (latticeTree n K K').Valid)
    (ihF : ∀ D X ρ X' ρ', GoodFinite Q D X ρ → (finiteTree n D X ρ X' ρ').Valid)
    {D : ℕ} {X : Finset E} {ρ : ℝ} {X' : Finset E} {ρ' : ℝ} (hg : GoodFinite Q D X ρ) :
    (finiteTree (n + 1) D X ρ X' ρ').Valid := by
  obtain ⟨hA3, hhead⟩ := header_valid hg.config hg.dim_le
  rw [finiteTree]
  split_ifs with hb hδ h3
  · -- base cases
    exact valid_finite_of (by simp) hA3 hg.dim_le (fun _ => rfl)
      fun hA hw => ⟨(hhead hA hw).1, (hhead hA hw).2, Or.inl ⟨by simp, by simp⟩⟩
  all_goals
    have hX2 : 2 ≤ X.card := by omega
    have hwin : largeShellCutoff D ≤ window X.card := by omega
    have hcard : X'.card = X.card := by omega
    have hconf := hg.config hX2
    have hJ : LocallyFinite (AddSubgroup.closure (X : Set E)) :=
      hQ.locallyFinite_closure X.finite_toSet hg.sub
    have hJQ : (AddSubgroup.closure (X : Set E) : Set E) ⊆ Q := closure_subset_rat hg.sub
    have hnb : ¬ (X.card ≤ 1 ∨ window X.card < largeShellCutoff D) := by omega
    have hWV : realCut X ρ ≤ span ℝ (X : Set E) := realCut_le_span ρ
    have hdW : Module.finrank ℝ (realCut X ρ) ≤ Module.finrank ℝ (span ℝ (X : Set E)) :=
      Submodule.finrank_mono hWV
  · -- Step 3: two lattice calls
    refine valid_finite_of ?_ hA3 hg.dim_le (fun h => absurd h hnb)
      fun hA hw => ⟨(hhead hA hw).1, (hhead hA hw).2, Or.inl ⟨by simp, ?_⟩⟩
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · exact ihL _ _ fun x hx => hJQ hx.1
      · exact ihL _ _ (projAway_subset_rat hQ (ratCut_map_le hg.sub ρ) hJQ)
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · obtain ⟨r, cs', he, hr⟩ := latticeTree_shape n
          (cutLattice (AddSubgroup.closure (X : Set E)) (realCut X ρ))
          (cutLattice (AddSubgroup.closure (X' : Set E)) (realCut X' ρ'))
        refine ⟨rfl, r, cs', he, ?_⟩
        have := finrank_latticeSpan_cutLattice_le (AddSubgroup.closure (X : Set E)) (realCut X ρ)
        omega
      · obtain ⟨r, cs', he, hr⟩ := latticeTree_shape n
          (projAway (realCut X ρ) (AddSubgroup.closure (X : Set E)))
          (projAway (realCut X' ρ') (AddSubgroup.closure (X' : Set E)))
        refine ⟨rfl, r, cs', he, ?_⟩
        have := finrank_latticeSpan_projAway_closure hWV
        omega
  · -- Step 4: the label lattice and the fibers
    set C := smallSide (realCut X ρ) (span ℝ (X : Set E)) with hC
    set C' := smallSide (realCut X' ρ') (span ℝ (X' : Set E)) with hC'
    have hCV : C ≤ span ℝ (X : Set E) := smallSide_le hWV
    have hdC := finrank_smallSide hWV
    rw [← hC] at hdC
    obtain ⟨hW0, hWd⟩ := realCut_pos_lt hJ ρ hδ
    have hC0 : C ≠ ⊥ := by
      intro h0
      rw [h0, finrank_bot] at hdC
      omega
    -- facts about a fiber child
    have hfib : ∀ q ∈ fiberPairs C X C' X',
        q.1 ∈ labels C X ∧ (fiber C X q.1).card = (fiber C' X' q.2).card := by
      intro q hq
      rw [fiberPairs, Finset.mem_toList, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨hq.1.1, hq.2⟩
    have hgood : ∀ y : E, GoodFinite Q D (centered (fiber C X y)) (centeredRadius (fiber C X y) ρ) :=
      fun y => ⟨fun h2 => hconf.centered (fiber_subset C X y) (by rwa [card_centered] at h2),
        centered_subset_rat hQ fun x hx => hg.sub (Finset.mem_coe.2
          (fiber_subset C X y (Finset.mem_coe.1 hx))),
        by have := finrank_span_centered_fiber_add_le hCV y; have := hg.dim_le; omega⟩
    refine valid_finite_of ?_ hA3 hg.dim_le (fun h => absurd h hnb)
      fun hA hw => ⟨(hhead hA hw).1, (hhead hA hw).2, Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩)⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ihL _ _ (closure_subset_rat (labels_smallSide_subset_rat hQ hg.sub ρ))
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
        exact ihF _ _ _ _ _ (hgood q.1)
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inl rfl
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
        exact Or.inr rfl
    · rw [List.filter_cons_of_pos (by simp)]
      have : ((fiberPairs C X C' X').map fun q => ((EdgeKind.fiber : EdgeKind), finiteTree n D
          (centered (fiber C X q.1)) (centeredRadius (fiber C X q.1) ρ)
          (centered (fiber C' X' q.2)) (centeredRadius (fiber C' X' q.2) ρ'))).filter
            (fun p => decide (p.1 = EdgeKind.labelLattice)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
        simp
      rw [this]
      simp
    · intro p hp hpk
      rcases List.mem_cons.1 hp with rfl | hp
      · obtain ⟨r, cs', he, hr⟩ := latticeTree_shape n
          (AddSubgroup.closure (labels C X : Set E)) (AddSubgroup.closure (labels C' X' : Set E))
        refine ⟨r, cs', he, ?_⟩
        rw [latticeSpan_closure, span_labels hCV, hdC] at hr
        omega
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
        simp at hpk
    · intro p hp hpk
      rcases List.mem_cons.1 hp with rfl | hp
      · simp at hpk
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        obtain ⟨hq1, -⟩ := hfib q hq
        obtain ⟨k', cs', he⟩ := finiteTree_shape n D (centered (fiber C X q.1))
          (centeredRadius (fiber C X q.1) ρ) (centered (fiber C' X' q.2))
          (centeredRadius (fiber C' X' q.2) ρ')
        refine ⟨_, _, _, k', cs', he, finrank_span_centered_fiber_lt hCV hC0 q.1, ?_, ?_, ?_⟩
        · rw [card_centered]
          obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hq1
          exact Finset.card_pos.2 ⟨x, mem_fiber_iff.2 ⟨hx, hxy⟩⟩
        · rw [card_centered]
          exact Finset.card_le_card (fiber_subset C X q.1)
        · intro hwq h2
          rw [card_centered] at hwq h2
          have hq' : shellQuota (centered (fiber C X q.1)) = shellQuota X := by
            unfold shellQuota
            rw [card_centered, hwq]
          rw [threshold, hq']
          exact quantile_centered_le hconf hX2 hwin (fiber_subset C X q.1) h2 hwq
    · -- the squared fiber sizes sum to at most `A²`
      rw [List.filter_cons_of_neg (by simp)]
      have hfilt : ((fiberPairs C X C' X').map fun q => ((EdgeKind.fiber : EdgeKind), finiteTree n D
          (centered (fiber C X q.1)) (centeredRadius (fiber C X q.1) ρ)
          (centered (fiber C' X' q.2)) (centeredRadius (fiber C' X' q.2) ρ'))).filter
            (fun p => decide (p.1 = EdgeKind.fiber)) =
          (fiberPairs C X C' X').map fun q => ((EdgeKind.fiber : EdgeKind), finiteTree n D
          (centered (fiber C X q.1)) (centeredRadius (fiber C X q.1) ρ)
          (centered (fiber C' X' q.2)) (centeredRadius (fiber C' X' q.2) ρ')) := by
        rw [List.filter_eq_self]
        intro p hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
        simp
      rw [hfilt, List.map_map]
      have hpc : ∀ q : E × E, (finiteTree n D (centered (fiber C X q.1))
          (centeredRadius (fiber C X q.1) ρ) (centered (fiber C' X' q.2))
          (centeredRadius (fiber C' X' q.2) ρ')).pointCount = (fiber C X q.1).card := by
        intro q
        obtain ⟨k', cs', he⟩ := finiteTree_shape n D (centered (fiber C X q.1))
          (centeredRadius (fiber C X q.1) ρ) (centered (fiber C' X' q.2))
          (centeredRadius (fiber C' X' q.2) ρ')
        rw [he, pointCount_finite, card_centered]
      have hsum : ((fiberPairs C X C' X').map
          ((fun p : EdgeKind × CallTree => p.2.pointCount ^ 2) ∘ fun q =>
            ((EdgeKind.fiber : EdgeKind), finiteTree n D
            (centered (fiber C X q.1)) (centeredRadius (fiber C X q.1) ρ)
            (centered (fiber C' X' q.2)) (centeredRadius (fiber C' X' q.2) ρ')))).sum =
          ∑ q ∈ (labels C X ×ˢ labels C' X').filter
            (fun p => (fiber C X p.1).card = (fiber C' X' p.2).card), (fiber C X q.1).card ^ 2 := by
        rw [fiberPairs, ← Finset.sum_map_toList]
        congr 1
        refine List.map_congr_left fun q _ => ?_
        simp only [Function.comp_apply]
        rw [hpc]
      rw [hsum]
      calc ∑ q ∈ (labels C X ×ˢ labels C' X').filter
            (fun p => (fiber C X p.1).card = (fiber C' X' p.2).card), (fiber C X q.1).card ^ 2
          ≤ (∑ y ∈ labels C X, (fiber C X y).card) * ∑ y' ∈ labels C' X', (fiber C' X' y').card :=
            sum_sq_of_eq_le _ _ (fun y => (fiber C X y).card) (fun y' => (fiber C' X' y').card)
        _ = X.card * X'.card := by
            rw [Finset.card_eq_sum_card_fiberwise (f := C.starProjection) (s := X)
                (t := labels C X) fun x hx => Finset.mem_image_of_mem _ hx,
              Finset.card_eq_sum_card_fiberwise (f := C'.starProjection) (s := X')
                (t := labels C' X') fun x hx => Finset.mem_image_of_mem _ hx]
            rfl
        _ = X.card ^ 2 := by rw [hcard, sq]
  · -- Step 5: spanning stars
    have hδ0 : dichotomyMax (ratStar X ρ) = 0 := le_antisymm (not_lt.1 hδ) (dichotomyMax_nonneg _)
    have hZ : (eligible X ρ).Nonempty := eligible_nonempty hX2 hwin
    have hne := hZ.coe_sort
    have z₁ : eligible X ρ := ⟨hZ.choose, hZ.choose_spec⟩
    set k := pivotCount X ρ with hk
    have hk' : k = greedyStop (ratStar X ρ) := pivotCount_eq hZ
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
    have hgoodL : ∀ (a : ℝ) (z : E), z ∈ X →
        GoodFinite Q D (centered (level X ρ a z)) (centeredRadius (level X ρ a z) ρ) :=
      fun a z hz => ⟨fun h2 => hconf.centered (level_subset X ρ a z) (by rwa [card_centered] at h2),
        centered_subset_rat hQ fun x hx => hg.sub (Finset.mem_coe.2
          (level_subset X ρ a z (Finset.mem_coe.1 hx))),
        (finrank_span_centered_level_lt hconf hz a).le.trans hg.dim_le⟩
    have hmemL : ∀ q ∈ levelTriples X ρ X' ρ', q.1 < k ∧ threshold X ρ ≤ q.2.2 := by
      intro q hq
      obtain ⟨i, hi, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨z', -, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      refine ⟨List.mem_range.1 hi, ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 ha)
      exact (Finset.mem_filter.1 hx).2
    have hU : starSpan X ρ (fun i : Fin k => pivot X ρ i) ≤ span ℝ (X : Set E) :=
      starSpan_le fun i => pivot_mem hZ i
    have hUQ : (⋃ i : Fin k, (star X ρ (pivot X ρ i) : Set E)) ⊆ Q :=
      Set.iUnion_subset fun i x hx => hg.sub (Finset.mem_coe.2
        (star_subset (pivot_mem hZ i) (Finset.mem_coe.1 hx)))
    refine valid_finite_of ?_ hA3 hg.dim_le (fun h => absurd h hnb)
      fun hA hw => ⟨(hhead hA hw).1, (hhead hA hw).2,
        Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)⟩
    · -- children are valid
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
        exact ihF _ _ _ _ _ (hgoodL _ _ (pivot_mem hZ q.1))
      · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hp
        exact ihL _ _ (projAway_span_subset_rat hQ hUQ hJQ)
    · -- `1 ≤ k`
      rw [hk']
      exact one_le_greedyStop _ hδ0 hR hd0
    · -- `k ≤ A`
      rw [hk']
      refine (greedyStop_le_card _ hδ0 hR).trans ?_
      rw [Fintype.card_coe]
      exact Finset.card_le_card (eligible_subset X ρ)
    · -- Eq. (34): `k log₂ A ≤ 16 d`
      obtain ⟨z₀, -, hz₀min⟩ := Finset.exists_min_image Finset.univ
        (fun z : eligible X ρ => Module.finrank ℚ (ratStar X ρ z)) Finset.univ_nonempty
      set t := Module.finrank ℚ (ratStar X ρ z₀) with ht
      have hRt : Fintype.card (eligible X ρ) * t ≤ totalRank (ratStar X ρ) := by
        unfold totalRank
        rw [← smul_eq_mul, ← Finset.card_univ]
        exact Finset.card_nsmul_le_sum _ _ _ fun z _ => hz₀min z (Finset.mem_univ z)
      have hlt := greedyStop_sub_one_mul_lt (ratStar X ρ) hδ0 hd0
      have hm : 0 < Fintype.card (eligible X ρ) := Fintype.card_pos
      have hkt : (k - 1) * t < Module.finrank ℝ (span ℝ (X : Set E)) := by
        rw [hk', hdQ]
        by_contra hcon
        push Not at hcon
        have h1 := Nat.mul_le_mul_right (Fintype.card (eligible X ρ)) hcon
        have h2 := Nat.mul_le_mul_left (greedyStop (ratStar X ρ) - 1) hRt
        nlinarith
      have hB : 2 ^ (window X.card / 4) < 3 ^ t := by
        have hz₀X : (z₀ : E) ∈ X := eligible_subset X ρ z₀.2
        have helig := (Finset.mem_filter.1 z₀.2).2
        have h := succ_neighborQuota_le_three_pow_finrank hconf hz₀X helig
        have ht' : Module.finrank ℝ (span ℝ ((insert (z₀ : E)
            (neighbors X ρ (threshold X ρ) z₀) : Finset E) : Set E)) = t := by
          rw [ht, finrank_ratStar hJ ρ z₀]
          rfl
        rw [ht'] at h
        unfold shellQuota neighborQuota at h
        omega
      exact mul_log_le_of_greedy hX2 hA3 ((eight_le_largeShellCutoff D).trans hwin) hB hkt
    · -- edge kinds
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
        exact Or.inl rfl
      · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hp
        exact Or.inr rfl
    · -- level children (Eq. (9))
      intro p hp hpk
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        obtain ⟨-, hsa⟩ := hmemL q hq
        have hzX := pivot_mem hZ q.1
        obtain ⟨k', cs', he⟩ := finiteTree_shape n D (centered (level X ρ q.2.2 (pivot X ρ q.1)))
          (centeredRadius (level X ρ q.2.2 (pivot X ρ q.1)) ρ)
          (centered (level X' ρ' q.2.2 q.2.1)) (centeredRadius (level X' ρ' q.2.2 q.2.1) ρ')
        refine ⟨_, _, _, k', cs', he, finrank_span_centered_level_lt hconf hzX q.2.2, ?_, ?_⟩
        · rw [card_centered]
          exact Finset.card_le_card (level_subset X ρ q.2.2 (pivot X ρ q.1))
        · intro hwq h2
          rw [card_centered] at hwq h2
          have hq' : shellQuota (centered (level X ρ q.2.2 (pivot X ρ q.1))) = shellQuota X := by
            unfold shellQuota
            rw [card_centered, hwq]
          have hchild := hgoodL q.2.2 _ hzX
          have hs' : threshold (centered (level X ρ q.2.2 (pivot X ρ q.1)))
              (centeredRadius (level X ρ q.2.2 (pivot X ρ q.1)) ρ) =
              quantile (centered (level X ρ q.2.2 (pivot X ρ q.1)))
                (corr (centeredRadius (level X ρ q.2.2 (pivot X ρ q.1)) ρ)) (shellQuota X) := by
            rw [threshold, hq']
          have hpos := threshold_pos (hchild.config (by rwa [card_centered]))
            (by rwa [card_centered]) hchild.dim_le (by rw [card_centered, hwq]; exact hwin)
          rw [hs'] at hpos ⊢
          have key := one_le_inv_quantile_centered_level_sub hconf hX2 hwin hzX hsa h2 hwq
            hg.dim_le hpos
          linarith
      · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hp
        simp at hpk
    · -- at most `k A²` level children
      rw [List.filter_append]
      have hstars : ((starTuples k X' ρ').map fun w => ((EdgeKind.starLattice : EdgeKind),
          latticeTree n (projAway (starSpan X ρ fun i : Fin k => pivot X ρ i)
            (AddSubgroup.closure (X : Set E)))
            (projAway (starSpan X' ρ' fun i => (w i : E)) (AddSubgroup.closure (X' : Set E))))).filter
            (fun p => decide (p.1 = EdgeKind.level)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hp
        simp
      rw [hstars, List.append_nil, List.filter_eq_self.2 (fun p hp => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
        simp), List.length_map]
      unfold levelTriples
      rw [List.length_flatMap]
      calc ((List.range k).map fun i => ((eligible X' ρ').toList.flatMap fun z' =>
            (levelValues X ρ (pivot X ρ i)).toList.map fun a => (i, z', a)).length).sum
          ≤ (List.range k).length • X.card ^ 2 := by
            rw [← List.length_map (f := fun i => ((eligible X' ρ').toList.flatMap fun z' =>
              (levelValues X ρ (pivot X ρ i)).toList.map fun a => (i, z', a)).length)]
            refine List.sum_le_length_nsmul _ _ fun x hx => ?_
            obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
            rw [List.length_flatMap]
            calc ((eligible X' ρ').toList.map fun z' =>
                  ((levelValues X ρ (pivot X ρ i)).toList.map fun a => (i, z', a)).length).sum
                ≤ (eligible X' ρ').toList.length • X.card := by
                  rw [← List.length_map (f := fun z' =>
                    ((levelValues X ρ (pivot X ρ i)).toList.map fun a => (i, z', a)).length)]
                  refine List.sum_le_length_nsmul _ _ fun y hy => ?_
                  obtain ⟨z', -, rfl⟩ := List.mem_map.1 hy
                  rw [List.length_map, Finset.length_toList, levelValues]
                  refine Finset.card_image_le.trans ?_
                  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
                    (Finset.card_erase_le)
              _ ≤ X.card • X.card := by
                  rw [Finset.length_toList]
                  refine Nat.mul_le_mul_right _ ?_
                  rw [← hcard]
                  exact Finset.card_le_card (eligible_subset X' ρ')
              _ = X.card ^ 2 := by rw [smul_eq_mul, sq]
        _ = k * X.card ^ 2 := by rw [List.length_range, smul_eq_mul]
    · -- at most `A^k` star lattices
      rw [List.filter_append]
      have hlev : ((levelTriples X ρ X' ρ').map fun q => ((EdgeKind.level : EdgeKind), finiteTree n D
            (centered (level X ρ q.2.2 (pivot X ρ q.1)))
            (centeredRadius (level X ρ q.2.2 (pivot X ρ q.1)) ρ)
            (centered (level X' ρ' q.2.2 q.2.1)) (centeredRadius (level X' ρ' q.2.2 q.2.1) ρ'))).filter
            (fun p => decide (p.1 = EdgeKind.starLattice)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
        simp
      rw [hlev, List.nil_append, List.filter_eq_self.2 (fun p hp => by
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hp
        simp), List.length_map, starTuples, Finset.length_toList, Finset.card_univ,
        Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
      refine (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _)
      rw [← hcard]
      exact Finset.card_le_card (eligible_subset X' ρ')
    · -- star lattices have rank at most `d/2` (Eq. (18))
      intro p hp hpk
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
        simp at hpk
      · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hp
        obtain ⟨r, cs', he, hr⟩ := latticeTree_shape n
          (projAway (starSpan X ρ fun i : Fin k => pivot X ρ i) (AddSubgroup.closure (X : Set E)))
          (projAway (starSpan X' ρ' fun i => (w i : E)) (AddSubgroup.closure (X' : Set E)))
        refine ⟨r, cs', he, ?_⟩
        have hspec := greedyStop_spec (ratStar X ρ) hδ0 hR
        rw [← hk', finrank_greedySpan_eq hJ hZ k, ← hdQ] at hspec
        have := finrank_latticeSpan_projAway_closure hU
        omega

/-- **Validity of the potential call tree.** For lattices in a rational form, every node of the
potential call tree satisfies the invariants of `CallTree.Valid`, for every amount of fuel. -/
theorem valid_potentialTree (hQ : IsRationalForm Q) (n : ℕ) :
    (∀ K K' : AddSubgroup E, (K : Set E) ⊆ Q → (latticeTree n K K').Valid) ∧
    (∀ D X ρ X' ρ', GoodFinite Q D X ρ → (finiteTree n D X ρ X' ρ').Valid) := by
  induction n with
  | zero =>
    refine ⟨fun K K' _ => ?_, fun D X ρ X' ρ' hg => ?_⟩
    · rw [latticeTree]
      exact CallTree.ValidWith.lattice (by simp) (by simp) (by simp)
    · obtain ⟨hA3, hhead⟩ := header_valid hg.config hg.dim_le
      rw [finiteTree]
      exact valid_finite_of (by simp) hA3 hg.dim_le (fun _ => rfl)
        fun hA hw => ⟨(hhead hA hw).1, (hhead hA hw).2, Or.inl ⟨by simp, by simp⟩⟩
  | succ n ih =>
    refine ⟨fun K K' hK => ?_, fun D X ρ X' ρ' hg => valid_finiteTree_succ hQ ih.1 ih.2 hg⟩
    rw [latticeTree]
    refine CallTree.ValidWith.lattice ?_ ?_ ?_
    · rw [List.length_map, List.length_zip]
      exact (min_le_left _ _).trans (length_shellChain_le _ _)
    · intro c hc
      obtain ⟨⟨⟨X, ρ⟩, ⟨X', ρ'⟩⟩, hp, rfl⟩ := List.mem_map.1 hc
      obtain ⟨hp1, -⟩ := List.of_mem_zip hp
      obtain ⟨K₀, h₀, -, -, hspan, he⟩ := mem_shellChain hQ hK hp1
      obtain ⟨k, cs, heq⟩ := finiteTree_shape n (Module.finrank ℝ (latticeSpan K)) X ρ X' ρ'
      refine ⟨_, _, _, k, cs, heq, ?_⟩
      rw [(Prod.mk.inj he).1]
      exact Submodule.finrank_mono ((shellSpan_le K₀ h₀).trans hspan)
    · intro c hc
      obtain ⟨⟨⟨X, ρ⟩, ⟨X', ρ'⟩⟩, hp, rfl⟩ := List.mem_map.1 hc
      obtain ⟨hp1, -⟩ := List.of_mem_zip hp
      obtain ⟨K₀, h₀, hne, hK₀, hspan, he⟩ := mem_shellChain hQ hK hp1
      obtain ⟨hX, hρ⟩ := Prod.mk.inj he
      subst hX
      subst hρ
      exact ih.2 _ _ _ _ _ ⟨fun _ => isShellConfig_shortestShell h₀ hne,
        fun x hx => hK₀ ((mem_shortestShell (hK := h₀)).1 (Finset.mem_coe.1 hx)).1,
        Submodule.finrank_mono ((shellSpan_le K₀ h₀).trans hspan)⟩

/-- **Theorem 3, counting for the algorithm.** For a lattice `K` of rank `n` in a rational form,
the potential call tree of `L(K, K')` has at most `2^{2^199 n}` nodes, for every amount of fuel
and every `K'`. -/
theorem nodes_latticeTree_le (hQ : IsRationalForm Q) (fuel : ℕ) {K : AddSubgroup E}
    (hK : (K : Set E) ⊆ Q) (K' : AddSubgroup E) :
    ((latticeTree fuel K K').nodes : ℝ) ≤ 2 ^ (2 ^ 199 * Module.finrank ℝ (latticeSpan K)) := by
  obtain ⟨r, cs, he, hr⟩ := latticeTree_shape fuel K K'
  have hv := (valid_potentialTree hQ fuel).1 K K' hK
  rw [he] at hv ⊢
  exact (CallTree.nodes_le hv).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hr))

end SingleExponentialLIP
