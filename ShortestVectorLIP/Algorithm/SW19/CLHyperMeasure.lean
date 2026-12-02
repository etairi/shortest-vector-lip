import ShortestVectorLIP.Algorithm.SW19.CLHyper

/-!
# [SW19, Lemma 12]: the potential of CL_Hyper (M9, F5)

The measure of the step specification `HyperStepSpec` for CL_Hyper (`Algorithm/SW19/CLHyper.lean`)
is the potential of plan D7, with the shifts of plan §6, E4:

`hyperMeasure N x D = 2^{6a} (|A| + 1) (|K| + 1)³`,

where `a = hyperMaxOrb D A` is the size of a largest orbit of `Δ` within the focus `A` ([SW19]'s
`|A*|`, p. 17: "`T := 2^{6|A*|}|A||K|³`"). It is isomorphism invariant on valid instances
(`hyperMeasure_inv`): relabeling maps orbits to orbits, and under Condition (A) related hypergraphs
have the same number of hyperedges (`length_hyperK_eq_of_isoBy`). The measure is not computable
(orbits are taken in the subgroup `Δ`); `hyperMeasure_le` bounds it by the computable
`2^{6|A|}(|A| + 1)(|K| + 1)³`.

## Main results

* `hyperOrbitIn`, `hyperMaxOrb`, with `hyperMaxOrb_le_card`, `hyperMaxOrb_mono_group`,
  `hyperMaxOrb_mono_set`, `hyperMaxOrb_eq_card` (a transitive group), `hyperMaxOrb_le_of_stabilizes`
  (a group stabilizing `Y` has its orbits inside or outside `Y`), `hyperMaxOrb_relabel`.
* `hyperMeasure`, `hyperMeasure_pos`, `hyperMeasure_le`, `hyperMeasure_le_ground`,
  `hyperMeasure_mono_group`, and the comparisons `hyperMeasure_lt_of_card_lt`,
  `hyperMeasure_lt_of_maxOrb_lt`.
* Relabeling instances: `isoBy_hyperEdge_iff`, `isoBy_hyperEmb_iff`, `isoBy_hyperPair_iff`;
  Condition (A) as `Nodup` (`hyperCondA_iff_nodup`, `hyperValid_iff`); counting distinct keys of
  corresponding lists (`CLHyper.dedup_length_eq_of_corr`), `length_hyperK_eq_of_isoBy`,
  `length_hyperBundles_eq`.
* `hyperMeasure_inv : MeasureInv hyperEmb hyperValid (hyperMeasure N)`.
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

/-! ### Orbits within the focus -/

section Orbits

variable {N : ℕ}

open Classical in
/-- The orbit of `a` under the group `G`, within `A`. -/
noncomputable def hyperOrbitIn (G : Subgroup (Perm (Fin N))) (A : Finset (Fin N)) (a : Fin N) :
    Finset (Fin N) :=
  A.filter fun v => ∃ σ ∈ G, σ a = v

theorem mem_hyperOrbitIn {G : Subgroup (Perm (Fin N))} {A : Finset (Fin N)} {a v : Fin N} :
    v ∈ hyperOrbitIn G A a ↔ v ∈ A ∧ ∃ σ ∈ G, σ a = v := by
  classical
  unfold hyperOrbitIn
  exact Finset.mem_filter

theorem hyperOrbitIn_subset {G : Subgroup (Perm (Fin N))} {A : Finset (Fin N)} {a : Fin N} :
    hyperOrbitIn G A a ⊆ A :=
  fun _ hv => (mem_hyperOrbitIn.1 hv).1

/-- The size of a largest orbit of `Δ` within `A` ([SW19]'s `|A*|`). -/
noncomputable def hyperMaxOrb (D : LCoset N) (A : Finset (Fin N)) : ℕ :=
  A.sup fun a => (hyperOrbitIn D.group A a).card

theorem hyperMaxOrb_le_card (D : LCoset N) (A : Finset (Fin N)) : hyperMaxOrb D A ≤ A.card :=
  Finset.sup_le fun _ _ => Finset.card_le_card hyperOrbitIn_subset

/-- A smaller group has smaller orbits. -/
theorem hyperMaxOrb_mono_group {D D' : LCoset N} (h : D'.group ≤ D.group) (A : Finset (Fin N)) :
    hyperMaxOrb D' A ≤ hyperMaxOrb D A := by
  refine Finset.sup_le fun a ha => le_trans (Finset.card_le_card fun v hv => ?_)
    (Finset.le_sup (f := fun a => (hyperOrbitIn D.group A a).card) ha)
  obtain ⟨hvA, σ, hσ, rfl⟩ := mem_hyperOrbitIn.1 hv
  exact mem_hyperOrbitIn.2 ⟨hvA, σ, h hσ, rfl⟩

/-- A smaller focus has smaller orbits within it. -/
theorem hyperMaxOrb_mono_set (D : LCoset N) {A' A : Finset (Fin N)} (h : A' ⊆ A) :
    hyperMaxOrb D A' ≤ hyperMaxOrb D A := by
  refine Finset.sup_le fun a ha => le_trans (Finset.card_le_card fun v hv => ?_)
    (Finset.le_sup (f := fun a => (hyperOrbitIn D.group A a).card) (h ha))
  obtain ⟨hvA, σ, hσ, rfl⟩ := mem_hyperOrbitIn.1 hv
  exact mem_hyperOrbitIn.2 ⟨h hvA, σ, hσ, rfl⟩

/-- For a group transitive on `A`, the largest orbit within `A` is `A`. -/
theorem hyperMaxOrb_eq_card {D : LCoset N} {A : Finset (Fin N)} {a : Fin N} (ha : a ∈ A)
    (htr : ∀ v ∈ A, ∃ σ ∈ D.group, σ a = v) : hyperMaxOrb D A = A.card := by
  refine le_antisymm (hyperMaxOrb_le_card D A) ?_
  have e : hyperOrbitIn D.group A a = A := by
    ext v
    rw [mem_hyperOrbitIn]
    exact ⟨fun h => h.1, fun hv => ⟨hv, htr v hv⟩⟩
  calc A.card = (hyperOrbitIn D.group A a).card := by rw [e]
    _ ≤ hyperMaxOrb D A := Finset.le_sup (f := fun a => (hyperOrbitIn D.group A a).card) ha

/-- If `Δ` stabilizes `Y`, every orbit lies inside or outside `Y`: the largest orbit within `A` has
at most `max |A ∩ Y| |A ∖ Y|` elements. -/
theorem hyperMaxOrb_le_of_stabilizes {D : LCoset N} {A Y : Finset (Fin N)}
    (hY : Stabilizes D.group Y) : hyperMaxOrb D A ≤ max (A ∩ Y).card (A \ Y).card := by
  refine Finset.sup_le fun a _ => ?_
  by_cases haY : a ∈ Y
  · refine le_max_of_le_left (Finset.card_le_card fun v hv => ?_)
    obtain ⟨hvA, σ, hσ, rfl⟩ := mem_hyperOrbitIn.1 hv
    exact Finset.mem_inter.2 ⟨hvA, hY σ hσ a haY⟩
  · refine le_max_of_le_right (Finset.card_le_card fun v hv => ?_)
    obtain ⟨hvA, σ, hσ, rfl⟩ := mem_hyperOrbitIn.1 hv
    refine Finset.mem_sdiff.2 ⟨hvA, fun h => haY ?_⟩
    have := hY σ⁻¹ (D.group.inv_mem hσ) _ h
    rwa [perm_inv_apply_apply] at this

/-- Relabeling maps orbits to orbits. -/
theorem hyperOrbitIn_relabel {D D' : LCoset N} {φ : Perm (Fin N)}
    (hD : HFObj.IsoBy φ D.obj D'.obj) (A : Finset (Fin N)) (a : Fin N) :
    hyperOrbitIn D'.group (A.map φ.toEmbedding) (φ a) =
      (hyperOrbitIn D.group A a).map φ.toEmbedding := by
  ext v
  rw [mem_hyperOrbitIn, mem_map_perm, mem_map_perm, mem_hyperOrbitIn]
  constructor
  · rintro ⟨hv, σ, hσ, rfl⟩
    refine ⟨hv, φ⁻¹ * σ * φ, (LCoset.mem_group_of_isoBy hD).1 hσ, ?_⟩
    simp only [Perm.mul_apply]
  · rintro ⟨hv, τ, hτ, hτa⟩
    refine ⟨hv, φ * τ * φ⁻¹, (LCoset.mem_group_of_isoBy hD).2 ?_, ?_⟩
    · have e : φ⁻¹ * (φ * τ * φ⁻¹) * φ = τ := by group
      rwa [e]
    · simp only [Perm.mul_apply, perm_inv_apply_apply, hτa, perm_apply_inv_apply]

/-- The largest orbit within the focus is isomorphism invariant. -/
theorem hyperMaxOrb_relabel {D D' : LCoset N} {φ : Perm (Fin N)}
    (hD : HFObj.IsoBy φ D.obj D'.obj) (A : Finset (Fin N)) :
    hyperMaxOrb D' (A.map φ.toEmbedding) = hyperMaxOrb D A := by
  rw [hyperMaxOrb, hyperMaxOrb, Finset.sup_map]
  congr 1
  funext a
  simp only [Function.comp_apply, Equiv.toEmbedding_apply]
  rw [hyperOrbitIn_relabel hD, Finset.card_map]

end Orbits

/-! ### The measure -/

section Measure

variable {N : ℕ}

/-- **The potential of CL_Hyper** (plan, D7, with the shifts of E4):
`2^{6a} (|A| + 1) (|K| + 1)³`, where `a` is the size of a largest orbit of `Δ` within the
focus `A`. -/
noncomputable def hyperMeasure (N : ℕ) (x : HyperInst N) (D : LCoset N) : ℕ :=
  2 ^ (6 * hyperMaxOrb D x.A) * (x.A.card + 1) * (x.K.length + 1) ^ 3

theorem hyperMeasure_pos (x : HyperInst N) (D : LCoset N) : 0 < hyperMeasure N x D := by
  unfold hyperMeasure
  positivity

/-- **A computable bound on the potential**:
`hyperMeasure N x D ≤ 2^{6|A|} (|A| + 1) (|K| + 1)³`. -/
theorem hyperMeasure_le (x : HyperInst N) (D : LCoset N) :
    hyperMeasure N x D ≤ 2 ^ (6 * x.A.card) * (x.A.card + 1) * (x.K.length + 1) ^ 3 := by
  unfold hyperMeasure
  have h := hyperMaxOrb_le_card D x.A
  gcongr

/-- **The potential in terms of the ground set**: `hyperMeasure N x D ≤ 2^{6N} (N + 1) (|K| + 1)³`. -/
theorem hyperMeasure_le_ground (x : HyperInst N) (D : LCoset N) :
    hyperMeasure N x D ≤ 2 ^ (6 * N) * (N + 1) * (x.K.length + 1) ^ 3 := by
  have hA : x.A.card ≤ N := by
    simpa using Finset.card_le_univ x.A
  refine (hyperMeasure_le x D).trans ?_
  gcongr

/-- The potential decreases when the allowed labelings shrink. -/
theorem hyperMeasure_mono_group (x : HyperInst N) {D D' : LCoset N} (h : D'.group ≤ D.group) :
    hyperMeasure N x D' ≤ hyperMeasure N x D := by
  unfold hyperMeasure
  have h' := hyperMaxOrb_mono_group h x.A
  gcongr

/-- The potential decreases strictly when the focus shrinks (and the largest orbit and the number of
hyperedges do not grow). -/
theorem hyperMeasure_lt_of_card_lt {x y : HyperInst N} {D D' : LCoset N}
    (ha : hyperMaxOrb D' y.A ≤ hyperMaxOrb D x.A) (hA : y.A.card < x.A.card)
    (hK : y.K.length ≤ x.K.length) : hyperMeasure N y D' < hyperMeasure N x D := by
  unfold hyperMeasure
  calc 2 ^ (6 * hyperMaxOrb D' y.A) * (y.A.card + 1) * (y.K.length + 1) ^ 3
      ≤ 2 ^ (6 * hyperMaxOrb D x.A) * (y.A.card + 1) * (x.K.length + 1) ^ 3 := by gcongr
    _ < 2 ^ (6 * hyperMaxOrb D x.A) * (x.A.card + 1) * (x.K.length + 1) ^ 3 := by gcongr

/-- The potential decreases strictly when the largest orbit shrinks (and the focus and the number of
hyperedges do not grow). -/
theorem hyperMeasure_lt_of_maxOrb_lt {x y : HyperInst N} {D D' : LCoset N}
    (ha : hyperMaxOrb D' y.A < hyperMaxOrb D x.A) (hA : y.A.card ≤ x.A.card)
    (hK : y.K.length ≤ x.K.length) : hyperMeasure N y D' < hyperMeasure N x D := by
  unfold hyperMeasure
  calc 2 ^ (6 * hyperMaxOrb D' y.A) * (y.A.card + 1) * (y.K.length + 1) ^ 3
      ≤ 2 ^ (6 * hyperMaxOrb D' y.A) * (x.A.card + 1) * (x.K.length + 1) ^ 3 := by gcongr
    _ < 2 ^ (6 * hyperMaxOrb D x.A) * (x.A.card + 1) * (x.K.length + 1) ^ 3 := by
        gcongr
        norm_num

end Measure

/-! ### Relabeling instances -/

section Relabel

variable {N : ℕ}

/-- Relabeling a hyperedge with its coset: `(Δᵢρᵢ, Sᵢ)^φ = (Δ'ρ', S')`. -/
theorem isoBy_hyperEdge_iff {φ : Perm (Fin N)} {p p' : LCoset N × Finset (Fin N)} :
    HFObj.IsoBy φ (hyperEdge p) (hyperEdge p') ↔
      HFObj.IsoBy φ p.1.obj p'.1.obj ∧ p.2.map φ.toEmbedding = p'.2 := by
  rw [hyperEdge, hyperEdge, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff, isoBy_vsetObj_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, isoBy_tuple_nil φ⟩⟩

/-- Relabeling the object `(K, A)`. -/
theorem isoBy_hyperEmb_iff {φ : Perm (Fin N)} {x y : HyperInst N} :
    HFObj.IsoBy φ (hyperEmb x) (hyperEmb y) ↔
      HFObj.IsoBy φ (.set (x.K.map hyperEdge)) (.set (y.K.map hyperEdge)) ∧
        x.A.map φ.toEmbedding = y.A := by
  rw [hyperEmb, hyperEmb, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff, isoBy_vsetObj_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, isoBy_tuple_nil φ⟩⟩

/-- Relabeling the pair `((K, A), Δρ)`: componentwise. -/
theorem isoBy_hyperPair_iff {φ : Perm (Fin N)} {x y : HyperInst N} {D D' : LCoset N} :
    HFObj.IsoBy φ (HFObj.pair (hyperEmb x) D.1 D.2) (HFObj.pair (hyperEmb y) D'.1 D'.2) ↔
      HFObj.IsoBy φ (.set (x.K.map hyperEdge)) (.set (y.K.map hyperEdge)) ∧
        x.A.map φ.toEmbedding = y.A ∧ HFObj.IsoBy φ D.obj D'.obj := by
  rw [isoBy_pair_iff, isoBy_hyperEmb_iff, and_assoc]

/-- Relabeling hypergraphs: every hyperedge of each has a corresponding hyperedge in the other. -/
theorem isoBy_hyperEdgeSet_iff {φ : Perm (Fin N)} {K K' : List (LCoset N × Finset (Fin N))} :
    HFObj.IsoBy φ (.set (K.map hyperEdge)) (.set (K'.map hyperEdge)) ↔
      (∀ p ∈ K, ∃ p' ∈ K', HFObj.IsoBy φ (hyperEdge p) (hyperEdge p')) ∧
        ∀ p' ∈ K', ∃ p ∈ K, HFObj.IsoBy φ (hyperEdge p) (hyperEdge p') :=
  isoBy_set_map_iff

/-- **Condition (A) as `Nodup`**: the sets `Sᵢ ∩ A` are pairwise distinct. -/
theorem hyperCondA_iff_nodup {K : List (LCoset N × Finset (Fin N))} {A : Finset (Fin N)} :
    (∀ i j : Fin K.length, i ≠ j → K[i].2 ∩ A ≠ K[j].2 ∩ A) ↔
      (K.map fun p => p.2 ∩ A).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  simp only [List.length_map, List.getElem_map]
  constructor
  · intro h i j hi hj hij
    exact h ⟨i, hi⟩ ⟨j, hj⟩ fun e => by
      rw [Fin.ext_iff] at e
      exact absurd e (Nat.ne_of_lt hij)
  · intro h i j hij
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact h i j i.2 j.2 hlt
    · exact (h j i j.2 i.2 hlt).symm

/-- Validity of CL_Hyper with Condition (A) as `Nodup`. -/
theorem hyperValid_iff {x : HyperInst N} {D : LCoset N} :
    hyperValid x D ↔ Stabilizes D.group x.A ∧ (x.K.map fun p => p.2 ∩ x.A).Nodup := by
  rw [hyperValid, hyperCondA_iff_nodup]

/-- The number of distinct keys of corresponding lists, when keys correspond injectively. -/
theorem CLHyper.dedup_length_eq_of_corr {α β γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    {l : List α} {l' : List β} {R : α → β → Prop} {k : α → γ} {k' : β → δ} {F : γ → δ}
    (hF : Function.Injective F) (h₁ : ∀ a ∈ l, ∃ b ∈ l', R a b)
    (h₂ : ∀ b ∈ l', ∃ a ∈ l, R a b) (hk : ∀ a ∈ l, ∀ b ∈ l', R a b → k' b = F (k a)) :
    (l'.map k').dedup.length = (l.map k).dedup.length := by
  have e : (l'.map k').toFinset = (l.map k).toFinset.image F := by
    ext d
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, hab⟩ := h₂ b hb
      exact ⟨k a, ⟨a, ha, rfl⟩, (hk a ha b hb hab).symm⟩
    · rintro ⟨c, ⟨a, ha, rfl⟩, rfl⟩
      obtain ⟨b, hb, hab⟩ := h₁ a ha
      exact ⟨b, hb, hk a ha b hb hab⟩
  rw [← List.card_toFinset, ← List.card_toFinset, e, Finset.card_image_of_injective _ hF]

/-- **Related valid hypergraphs have the same number of hyperedges** (Condition (A) on both sides
makes the correspondence of hyperedges a bijection). -/
theorem length_hyperK_eq_of_isoBy {φ : Perm (Fin N)} {x y : HyperInst N} {D D' : LCoset N}
    (hx : hyperValid x D) (hy : hyperValid y D')
    (h : HFObj.IsoBy φ (HFObj.pair (hyperEmb x) D.1 D.2) (HFObj.pair (hyperEmb y) D'.1 D'.2)) :
    x.K.length = y.K.length := by
  obtain ⟨hK, hA, -⟩ := isoBy_hyperPair_iff.1 h
  obtain ⟨h₁, h₂⟩ := isoBy_hyperEdgeSet_iff.1 hK
  have e := CLHyper.dedup_length_eq_of_corr (F := fun S : Finset (Fin N) => S.map φ.toEmbedding)
    (Finset.map_injective _) h₁ h₂ (k := fun p => p.2 ∩ x.A) (k' := fun p => p.2 ∩ y.A)
    fun p _ p' _ hpp' => by
      rw [← (isoBy_hyperEdge_iff.1 hpp').2, ← hA, Finset.map_inter]
  rw [List.dedup_eq_self.2 (hyperValid_iff.1 hx).2, List.dedup_eq_self.2 (hyperValid_iff.1 hy).2,
    List.length_map, List.length_map] at e
  exact e.symm

/-- Corresponding hypergraphs with corresponding parts `A₁`, `A₁'` have the same number of
bundles. -/
theorem length_hyperBundles_eq {φ : Perm (Fin N)} {K K' : List (LCoset N × Finset (Fin N))}
    {A₁ A₁' : Finset (Fin N)}
    (hK : HFObj.IsoBy φ (.set (K.map hyperEdge)) (.set (K'.map hyperEdge)))
    (hA₁ : A₁.map φ.toEmbedding = A₁') :
    (hyperBundles A₁ K).length = (hyperBundles A₁' K').length := by
  obtain ⟨h₁, h₂⟩ := isoBy_hyperEdgeSet_iff.1 hK
  rw [hyperBundles, hyperBundles, bundles, bundles, List.length_map, List.length_map]
  exact (CLHyper.dedup_length_eq_of_corr (F := fun S : Finset (Fin N) => S.map φ.toEmbedding)
    (Finset.map_injective _) h₁ h₂ (k := fun p => p.2 ∩ A₁) (k' := fun p => p.2 ∩ A₁')
    fun p _ p' _ hpp' => by
      rw [← (isoBy_hyperEdge_iff.1 hpp').2, ← hA₁, Finset.map_inter]).symm

/-- **The potential of CL_Hyper is isomorphism invariant** on valid instances. -/
theorem hyperMeasure_inv (N : ℕ) : MeasureInv hyperEmb hyperValid (hyperMeasure N) := by
  intro φ x y D D' hx hy h
  have hK := length_hyperK_eq_of_isoBy hx hy h
  obtain ⟨-, hA, hD⟩ := isoBy_hyperPair_iff.1 h
  unfold hyperMeasure
  rw [← hK, ← hA, hyperMaxOrb_relabel hD, Finset.card_map]

end Relabel

end ShortestVectorLIP.Algorithm.SW19
