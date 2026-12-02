import ShortestVectorLIP.Algorithm.SW19.Branch

/-!
# [SW19, Lemma 5]: CL_Match restricted to the diagonal matching (M9, F4)

The canonical labeling of matchings ([SW19], arXiv:1806.07466v2, Problem 4 and Lemma 5,
pp. 9–10), specialized to the only instances that CL_Int (Lemma 8) creates (plan §5 item 4): over
the doubled ground set `U = Fin (n + n)`, with `V = V₂` the first block and `Ṽ = V₁` the second
block, the matching is `diag(A) = {(ṽ_a, v_a) | a ∈ A}` for the focus `A ⊆ V` (`diagEmb`). The
recursion of Lemma 5 keeps this shape: the intransitive case passes to `Mᵢ = diag(Aᵢ)`, the
transitive case keeps `M` and `A`. The allowed labelings `Δρ` satisfy `Δ ≤ Stab(V₁, A)`
(`diagValid`).

## The algorithm (Lean conventions of `Algorithm/SW19/Basic.lean`)

`clDiag merge branches half minOrbit ser n pointF diagF A D` is one recursion level, a function of
CL_Point (`pointF`) and of CL_Diag itself on other requests (`diagF`), parametric in the toolkit
(stage F1) and the serialization (stage F2):

* `A = ∅` ("`|M| = 0`"): return `Δρ`;
* `|A| = 1`, `A = {a}`: return `CL_Point(ṽ_a, Δρ)` ("`M = {(v₁, v₂)}`: return `CL_Point(v₁, Δρ)`");
* `Δ` transitive on `A` (tested as `minOrbit D (liftV A) = liftV A`, with `liftV A ⊆ U` the focus
  inside the first block): split `Δρ` into the branches of the canonical half
  `A₁^Can = half D (liftV A)`, canonize each branch recursively (instance unchanged), keep the
  answers of minimal canonical form `(M, Δρ)^{ρᵢ}` and merge them;
* `Δ` intransitive on `A`: `A₁` the canonical orbit `minOrbit D (liftV A)` (`diagOrbit`),
  `A₂ = A ∖ A₁` (`diagRest`), `Λ₁ = CL_Diag(A₁, Δρ)`, return `CL_Diag(A₂, Λ₁)`.

## The measure (plan D7)

`diagMeasure n A D = 2^{6a} (|A| + 1)²` with `a = CLDiag.maxOrbitSize D (liftV A)` the size of the
largest `Δ`-orbit through the focus (computed with `PermGroup.orbitTransversal`). It is isomorphism
invariant (`measureInv_diagMeasure`) and every self-call is on a request of strictly smaller
measure, given correct answers (`diagCalls_valid_lt`). It pays for the calls:
`1 + Σ_{calls} μ ≤ μ` (`diagCalls_potential`), the recurrence of [SW19, p. 10] with `|A| + 1` in
place of `|A|` (plan §6, E4); by induction, the number of CL_Diag nodes below `(A, Δρ)` is at most
`μ(A, Δρ) ≤ 2^{6|A|} (|A| + 1)²`.

## Main results

* `diagStepSpec_clDiag`: **Lemma 5** (diagonal case), `DiagStepSpec (clDiag …) diagMeasure`, from
  `MergeSpec`, `BranchesSpec`, `HalfSpec`, `MinOrbitSpec` and `SerSpec` alone.
* The requests of a step (for stages F7, F8, W3): `diagCalls` (self-calls, in the order they are
  made; the second intransitive request depends on the first answer) and `diagPointCalls` (the call
  of CL_Point). `clDiag_congr`: the step reads its arguments only at these requests (the obligation
  `hguard` of `fuelRec_eq_of_fix`); `diagCalls_congr`: the list of requests is then unchanged.
* `diagCalls_valid_lt`, `diagCalls_valid_lt_of_isCL`: every self-call is valid and of strictly
  smaller measure, given correct answers on the smaller requests (`hreads` of `fuelRec_eq_of_fix`).
* Call counts: `length_diagCalls_le` (at most `2^{|A|}` self-calls), `length_diagPointCalls_le`
  (at most one call of CL_Point), `length_diagCalls_of_intransitive`,
  `length_diagCalls_of_transitive`, and `diagMeasure_le_of_valid` (`μ ≤ 2^{6|A|} (|A| + 1)²`).

## Notes on [SW19]

* The case `|A| = 1` returns `CL_Point(ṽ_a, Δρ)`; its automorphism group `Stab_Δ(ṽ_a)` equals
  `Aut(M) ∩ Δ` because `Δ` fixes `v_a` (validity), as [SW19] says.
* (CL2) of the intransitive case uses that `(M₁, M₂)` is a `Δ`-invariant ordered partition of `M`:
  for `σ ∈ Δ` (which stabilizes `A₁` and `A₂`), `σ ∈ Aut(M)` iff `σ ∈ Aut(M₁) ∩ Aut(M₂)`
  (`CLDiag.isoBy_diagEmb_self_iff_of_union`).
* The transitive case is the branch lemma of `Algorithm/SW19/Branch.lean` (`isCL_branch`). Its
  measure decrease: a branch `c` stabilizes the set `Y = c.1⁻¹(A₁^Can) ⊆ A` of size `⌊|A|/2⌋`, so
  its orbits in `A` have size at most `⌈|A|/2⌉ < |A|` (`CLDiag.maxOrbitSize_branch_le`).
* No gap beyond plan §6 was found.
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

namespace CLDiag

/-! ### Orbits within a focus -/

section Orbits

variable {N : ℕ}

/-- The orbit `b^Δ` of a vertex under the group `Δ` of a labeling coset, as a finite set (listed by
`PermGroup.orbitTransversal`). -/
def lcOrbit (D : LCoset N) (b : Fin N) : Finset (Fin N) :=
  ((PermGroup.orbitTransversal D.2 b).map Prod.fst).toFinset

/-- The orbit list of `b` lists exactly the orbit `b^Δ`. -/
theorem mem_lcOrbit {D : LCoset N} {b v : Fin N} : v ∈ lcOrbit D b ↔ ∃ σ ∈ D.group, σ b = v := by
  rw [lcOrbit, List.mem_toFinset, PermGroup.mem_orbitTransversal_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.1, g.2, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, hσ⟩, rfl⟩

/-- Orbits under a subgroup are smaller. -/
theorem lcOrbit_subset_of_le {D D' : LCoset N} (h : D'.group ≤ D.group) (b : Fin N) :
    lcOrbit D' b ⊆ lcOrbit D b := by
  intro v hv
  obtain ⟨σ, hσ, rfl⟩ := mem_lcOrbit.1 hv
  exact mem_lcOrbit.2 ⟨σ, h hσ, rfl⟩

/-- The orbit of a point of a stabilized set lies in the set. -/
theorem lcOrbit_subset_of_stabilizes {D : LCoset N} {Y : Finset (Fin N)}
    (h : Stabilizes D.group Y) {b : Fin N} (hb : b ∈ Y) : lcOrbit D b ⊆ Y := by
  intro v hv
  obtain ⟨σ, hσ, rfl⟩ := mem_lcOrbit.1 hv
  exact h σ hσ b hb

/-- Relabeling the allowed labelings by `φ` relabels the orbits. -/
theorem lcOrbit_isoBy {D D' : LCoset N} {φ : Perm (Fin N)} (h : HFObj.IsoBy φ D.obj D'.obj)
    (b : Fin N) : lcOrbit D' (φ b) = (lcOrbit D b).map φ.toEmbedding := by
  ext v
  rw [mem_map_perm, mem_lcOrbit, mem_lcOrbit]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨φ⁻¹ * σ * φ, (LCoset.mem_group_of_isoBy h).1 hσ, ?_⟩
    simp only [Perm.mul_apply]
  · rintro ⟨σ, hσ, e⟩
    refine ⟨φ * σ * φ⁻¹, (LCoset.mem_group_of_isoBy h).2 ?_, ?_⟩
    · have e' : φ⁻¹ * (φ * σ * φ⁻¹) * φ = σ := by group
      rwa [e']
    · simp only [Perm.mul_apply, perm_inv_apply_apply, e, perm_apply_inv_apply]

/-- The size of the largest orbit of `Δ` through the points of `B` ([SW19]'s `|A*|` for the
focus `B = A`, p. 10). -/
def maxOrbitSize (D : LCoset N) (B : Finset (Fin N)) : ℕ :=
  B.sup fun b => (lcOrbit D b).card

/-- The largest orbit under a subgroup is not larger. -/
theorem maxOrbitSize_le_of_le {D D' : LCoset N} (h : D'.group ≤ D.group) (B : Finset (Fin N)) :
    maxOrbitSize D' B ≤ maxOrbitSize D B :=
  Finset.sup_mono_fun fun b _ => Finset.card_le_card (lcOrbit_subset_of_le h b)

/-- The largest orbit through a subset is not larger. -/
theorem maxOrbitSize_mono (D : LCoset N) {B B' : Finset (Fin N)} (h : B' ⊆ B) :
    maxOrbitSize D B' ≤ maxOrbitSize D B :=
  Finset.sup_mono h

/-- The largest orbit is isomorphism invariant. -/
theorem maxOrbitSize_isoBy {D D' : LCoset N} {φ : Perm (Fin N)} (h : HFObj.IsoBy φ D.obj D'.obj)
    (B : Finset (Fin N)) : maxOrbitSize D' (B.map φ.toEmbedding) = maxOrbitSize D B := by
  rw [maxOrbitSize, maxOrbitSize, Finset.sup_map]
  congr 1
  funext b
  simp only [Function.comp_apply, Equiv.toEmbedding_apply, lcOrbit_isoBy h, Finset.card_map]

/-- A set contained in the orbit of one of its points has at most `maxOrbitSize` points. -/
theorem card_le_maxOrbitSize {D : LCoset N} {B : Finset (Fin N)} {b : Fin N} (hb : b ∈ B)
    (h : B ⊆ lcOrbit D b) : B.card ≤ maxOrbitSize D B :=
  (Finset.card_le_card h).trans (Finset.le_sup (f := fun b => (lcOrbit D b).card) hb)

/-- Orbits through a stabilized set lie in it. -/
theorem maxOrbitSize_le_card {D : LCoset N} {B : Finset (Fin N)} (h : Stabilizes D.group B) :
    maxOrbitSize D B ≤ B.card :=
  Finset.sup_le fun _ hb => Finset.card_le_card (lcOrbit_subset_of_stabilizes h hb)

/-- A group stabilizing `B` and `Y` stabilizes `B ∖ Y`. -/
theorem stabilizes_sdiff {G : Subgroup (Perm (Fin N))} {B Y : Finset (Fin N)}
    (hB : Stabilizes G B) (hY : Stabilizes G Y) : Stabilizes G (B \ Y) := by
  intro σ hσ b hb
  rw [Finset.mem_sdiff] at hb ⊢
  refine ⟨hB σ hσ b hb.1, fun h => hb.2 ?_⟩
  have := hY σ⁻¹ (G.inv_mem hσ) _ h
  rwa [perm_inv_apply_apply] at this

/-- A group stabilizing `B` and `Y` has its orbits through `B` within `Y` or within `B ∖ Y`. -/
theorem maxOrbitSize_le_of_stabilizes {D : LCoset N} {B Y : Finset (Fin N)}
    (hB : Stabilizes D.group B) (hY : Stabilizes D.group Y) :
    maxOrbitSize D B ≤ max Y.card (B \ Y).card := by
  refine Finset.sup_le fun b hb => ?_
  by_cases hbY : b ∈ Y
  · exact (Finset.card_le_card (lcOrbit_subset_of_stabilizes hY hbY)).trans (le_max_left _ _)
  · exact (Finset.card_le_card (lcOrbit_subset_of_stabilizes (stabilizes_sdiff hB hY)
      (Finset.mem_sdiff.2 ⟨hb, hbY⟩))).trans (le_max_right _ _)

end Orbits

/-! ### Glueing canonical labelings along an invariant case distinction -/

section Cases

variable {N : ℕ} {I : Type*} {emb : I → HFObj N} {Valid : I → LCoset N → Prop}
  {f : I → LCoset N → LCoset N}

/-- **Case distinctions**: if a case predicate `P` is isomorphism invariant on the domain, canonical
labelings on the two cases glue. -/
theorem isCL_cases (P : I → LCoset N → Prop)
    (hP : ∀ (φ : Perm (Fin N)) (x y : I) (D D' : LCoset N), Valid x D → Valid y D' →
      HFObj.IsoBy φ (HFObj.pair (emb x) D.1 D.2) (HFObj.pair (emb y) D'.1 D'.2) →
      (P x D ↔ P y D'))
    (h₁ : IsCL emb (fun x D => Valid x D ∧ P x D) f)
    (h₂ : IsCL emb (fun x D => Valid x D ∧ ¬P x D) f) : IsCL emb Valid f := by
  refine ⟨fun φ x y D D' hx hy hxy => ?_, fun x D hx => ?_⟩
  · by_cases hpx : P x D
    · exact h₁.iso_invariant φ x y D D' ⟨hx, hpx⟩ ⟨hy, (hP φ x y D D' hx hy hxy).1 hpx⟩ hxy
    · exact h₂.iso_invariant φ x y D D' ⟨hx, hpx⟩
        ⟨hy, fun hpy => hpx ((hP φ x y D D' hx hy hxy).2 hpy)⟩ hxy
  · by_cases hpx : P x D
    · exact h₁.aut_coset x D ⟨hx, hpx⟩
    · exact h₂.aut_coset x D ⟨hx, hpx⟩

end Cases

/-! ### The diagonal matching -/

section DiagEmb

variable {n : ℕ}

/-- The points of `A ⊆ V` inside `Fin (n + n)`. -/
theorem mem_liftV {A : Finset (Fin n)} {w : Fin (n + n)} :
    w ∈ liftV A ↔ ∃ a ∈ A, Fin.castAdd n a = w := by
  simp only [liftV, Finset.mem_map, Fin.castAddEmb_apply]

/-- `v_a ∈ A` (as a subset of `V`) iff `a ∈ A`. -/
theorem castAdd_mem_liftV {A : Finset (Fin n)} {a : Fin n} : Fin.castAdd n a ∈ liftV A ↔ a ∈ A := by
  rw [mem_liftV]
  constructor
  · rintro ⟨b, hb, e⟩
    rwa [← Fin.castAdd_inj.1 e]
  · exact fun h => ⟨a, h, rfl⟩

/-- Embedding the focus into `V` keeps its size. -/
theorem card_liftV (A : Finset (Fin n)) : (liftV A).card = A.card :=
  Finset.card_map _

/-- A nonempty focus embeds as a nonempty set. -/
theorem liftV_nonempty {A : Finset (Fin n)} (hA : A.Nonempty) : (liftV A).Nonempty :=
  hA.map

/-- Embedding the focus into `V` commutes with unions. -/
theorem liftV_union (A B : Finset (Fin n)) : liftV (A ∪ B) = liftV A ∪ liftV B :=
  Finset.map_union _ _

/-- Embedding the focus into `V` is monotone. -/
theorem liftV_subset_liftV {A B : Finset (Fin n)} (h : A ⊆ B) : liftV A ⊆ liftV B :=
  Finset.map_subset_map.2 h

/-- Relabeling a matched pair `(ṽ_a, v_a)`. -/
theorem isoBy_diagPair_iff {φ : Perm (Fin (n + n))} {a b : Fin n} :
    HFObj.IsoBy φ (diagPair n a) (diagPair n b) ↔
      φ (Fin.natAdd n a) = Fin.natAdd n b ∧ φ (Fin.castAdd n a) = Fin.castAdd n b := by
  rw [diagPair, diagPair, isoBy_tuple_cons_iff, isoBy_tuple_cons_iff,
    CanonTransporter.isoBy_vertex_iff, CanonTransporter.isoBy_vertex_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, isoBy_tuple_nil φ⟩⟩

/-- **Relabeling the diagonal matching**: `diag(A)^φ = diag(A')` iff `φ` carries `A` onto `A'`
(in `V`) and maps `ṽ_a` to `ṽ_{a'}` whenever it maps `v_a` to `v_{a'}`. -/
theorem isoBy_diagEmb_iff {A A' : Finset (Fin n)} {φ : Perm (Fin (n + n))} :
    HFObj.IsoBy φ (diagEmb A) (diagEmb A') ↔
      (liftV A).map φ.toEmbedding = liftV A' ∧
        ∀ a ∈ A, ∀ a' : Fin n, φ (Fin.castAdd n a) = Fin.castAdd n a' →
          φ (Fin.natAdd n a) = Fin.natAdd n a' := by
  rw [diagEmb, diagEmb, isoBy_set_map_iff]
  simp only [mem_vertexList, isoBy_diagPair_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, fun a ha a' e => ?_⟩
    · ext w
      rw [Finset.mem_map, mem_liftV]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨a, ha, rfl⟩ := mem_liftV.1 hx
        obtain ⟨b, hb, -, e⟩ := h₁ a ha
        exact ⟨b, hb, by rw [Equiv.toEmbedding_apply, e]⟩
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨a, ha, -, e⟩ := h₂ b hb
        exact ⟨Fin.castAdd n a, castAdd_mem_liftV.2 ha, by rw [Equiv.toEmbedding_apply, e]⟩
    · obtain ⟨b, -, hn, hc⟩ := h₁ a ha
      rw [e, Fin.castAdd_inj] at hc
      rwa [hc]
  · rintro ⟨hmap, hmatch⟩
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · have hmem : φ (Fin.castAdd n a) ∈ liftV A' := by
        rw [← hmap, mem_map_perm, perm_inv_apply_apply]
        exact castAdd_mem_liftV.2 ha
      obtain ⟨b, hb, e⟩ := mem_liftV.1 hmem
      exact ⟨b, hb, hmatch a ha b e.symm, e.symm⟩
    · have hmem : φ⁻¹ (Fin.castAdd n b) ∈ liftV A := by
        rw [← mem_map_perm, hmap]
        exact castAdd_mem_liftV.2 hb
      obtain ⟨a, ha, e⟩ := mem_liftV.1 hmem
      have e' : φ (Fin.castAdd n a) = Fin.castAdd n b := by
        rw [e, perm_apply_inv_apply]
      exact ⟨a, ha, hmatch a ha b e', e'⟩

/-- A relabeling of matchings carries the focus onto the focus. -/
theorem map_liftV_of_isoBy {A A' : Finset (Fin n)} {φ : Perm (Fin (n + n))}
    (h : HFObj.IsoBy φ (diagEmb A) (diagEmb A')) : (liftV A).map φ.toEmbedding = liftV A' :=
  (isoBy_diagEmb_iff.1 h).1

/-- Related matchings have foci of the same size. -/
theorem card_eq_of_isoBy {A A' : Finset (Fin n)} {φ : Perm (Fin (n + n))}
    (h : HFObj.IsoBy φ (diagEmb A) (diagEmb A')) : A.card = A'.card := by
  rw [← card_liftV A, ← card_liftV A', ← map_liftV_of_isoBy h, card_map_perm]

/-- Related matchings are both empty or both nonempty. -/
theorem nonempty_iff_of_isoBy {A A' : Finset (Fin n)} {φ : Perm (Fin (n + n))}
    (h : HFObj.IsoBy φ (diagEmb A) (diagEmb A')) : A.Nonempty ↔ A'.Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos, card_eq_of_isoBy h]

/-- **Sub-matchings**: a relabeling of matchings restricts to sub-matchings whose foci
correspond. -/
theorem isoBy_diagEmb_of_subset {A A' A₀ A₀' : Finset (Fin n)} {φ : Perm (Fin (n + n))}
    (h : HFObj.IsoBy φ (diagEmb A) (diagEmb A')) (hsub : A₀ ⊆ A)
    (hmap : (liftV A₀).map φ.toEmbedding = liftV A₀') :
    HFObj.IsoBy φ (diagEmb A₀) (diagEmb A₀') :=
  isoBy_diagEmb_iff.2 ⟨hmap, fun a ha => (isoBy_diagEmb_iff.1 h).2 a (hsub ha)⟩

/-- **Ordered partitions of the matching**: for `σ` stabilizing the two parts of `A = A₁ ∪ A₂`,
`σ ∈ Aut(diag(A))` iff `σ ∈ Aut(diag(A₁)) ∩ Aut(diag(A₂))`. -/
theorem isoBy_diagEmb_self_iff_of_union {A A₁ A₂ : Finset (Fin n)} (hA : A₁ ∪ A₂ = A)
    {σ : Perm (Fin (n + n))} (h₁ : (liftV A₁).map σ.toEmbedding = liftV A₁)
    (h₂ : (liftV A₂).map σ.toEmbedding = liftV A₂) :
    HFObj.IsoBy σ (diagEmb A) (diagEmb A) ↔
      HFObj.IsoBy σ (diagEmb A₁) (diagEmb A₁) ∧ HFObj.IsoBy σ (diagEmb A₂) (diagEmb A₂) := by
  subst hA
  constructor
  · intro h
    exact ⟨isoBy_diagEmb_of_subset h Finset.subset_union_left h₁,
      isoBy_diagEmb_of_subset h Finset.subset_union_right h₂⟩
  · rintro ⟨k₁, k₂⟩
    refine isoBy_diagEmb_iff.2 ⟨by rw [liftV_union, Finset.map_union, h₁, h₂], fun a ha => ?_⟩
    rcases Finset.mem_union.1 ha with ha | ha
    · exact (isoBy_diagEmb_iff.1 k₁).2 a ha
    · exact (isoBy_diagEmb_iff.1 k₂).2 a ha

/-- An allowed labeling of a valid instance with focus `{a}` fixes `v_a`. -/
theorem apply_castAdd_of_stabilizes {a : Fin n} {G : Subgroup (Perm (Fin (n + n)))}
    (h : Stabilizes G (liftV {a})) {σ : Perm (Fin (n + n))} (hσ : σ ∈ G) :
    σ (Fin.castAdd n a) = Fin.castAdd n a := by
  have hmem := h σ hσ _ (castAdd_mem_liftV.2 (Finset.mem_singleton_self a))
  obtain ⟨b, hb, e⟩ := mem_liftV.1 hmem
  rw [Finset.mem_singleton] at hb
  rw [← e, hb]

end DiagEmb

/-! ### Facts about the toolkit, from its specifications -/

section Toolkit

variable {N : ℕ} {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}

/-- From `MinOrbitSpec`: the canonical orbit lies in the set. -/
theorem minOrbit_subset_of_spec (hmin : MinOrbitSpec minOrbit) {D : LCoset N}
    {B : Finset (Fin N)} (hB : B.Nonempty) (hs : Stabilizes D.group B) : minOrbit D B ⊆ B := by
  obtain ⟨⟨a, ha, horb⟩, -⟩ := hmin N D B hB hs
  intro v hv
  obtain ⟨σ, hσ, rfl⟩ := (horb v).1 hv
  exact hs σ hσ a ha

/-- From `MinOrbitSpec`: the canonical orbit is stabilized by `Δ`. -/
theorem stabilizes_minOrbit_of_spec (hmin : MinOrbitSpec minOrbit) {D : LCoset N}
    {B : Finset (Fin N)} (hB : B.Nonempty) (hs : Stabilizes D.group B) :
    Stabilizes D.group (minOrbit D B) := by
  obtain ⟨⟨a, -, horb⟩, -⟩ := hmin N D B hB hs
  intro τ hτ v hv
  obtain ⟨σ, hσ, rfl⟩ := (horb v).1 hv
  exact (horb _).2 ⟨τ * σ, D.group.mul_mem hτ hσ, rfl⟩

/-- From `MinOrbitSpec`: the canonical orbit of a nonempty set is nonempty. -/
theorem minOrbit_nonempty_of_spec (hmin : MinOrbitSpec minOrbit) {D : LCoset N}
    {B : Finset (Fin N)} (hB : B.Nonempty) (hs : Stabilizes D.group B) :
    (minOrbit D B).Nonempty := by
  obtain ⟨⟨a, -, horb⟩, -⟩ := hmin N D B hB hs
  exact ⟨a, (horb a).2 ⟨1, D.group.one_mem, rfl⟩⟩

end Toolkit

end CLDiag

/-! ### The step function -/

section Step

variable (merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N)
  (branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N))
  (half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
  (minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N))
  (ser : ∀ {N : ℕ}, HFObj N → List ℕ)

/-- The canonical orbit `A₁` of the intransitive case of CL_Diag, as a subset of the focus:
the `a ∈ A` with `v_a ∈ minOrbit D (liftV A)`. -/
def diagOrbit {n : ℕ} (A : Finset (Fin n)) (D : LCoset (n + n)) : Finset (Fin n) :=
  A.filter fun a => Fin.castAdd n a ∈ minOrbit D (liftV A)

/-- The rest `A₂ = A ∖ A₁` of the intransitive case of CL_Diag. -/
def diagRest {n : ℕ} (A : Finset (Fin n)) (D : LCoset (n + n)) : Finset (Fin n) :=
  A.filter fun a => Fin.castAdd n a ∉ minOrbit D (liftV A)

/-- **CL_Match on the diagonal matching** ([SW19, Lemma 5], one recursion level): for the focus
`A ⊆ V` and allowed labelings `D = Δρ` of `Fin (n + n)`, with `pointF` = CL_Point and `diagF` =
CL_Diag on the requests made. -/
def clDiag (n : ℕ) (pointF : PointFn (n + n)) (diagF : DiagFn n) (A : Finset (Fin n))
    (D : LCoset (n + n)) : LCoset (n + n) :=
  if hA : A.Nonempty then
    if A.card = 1 then pointF (Fin.natAdd n (A.min' hA)) D
    else if minOrbit D (liftV A) = liftV A then
      merge (minSel (cform ser (HFObj.pair (diagEmb A) D.1 D.2))
        ((branches D (half D (liftV A))).map (diagF A)))
    else diagF (diagRest minOrbit A D) (diagF (diagOrbit minOrbit A D) D)
  else D

/-- **The self-calls of one step of CL_Diag** at `(A, D)`, in the order they are made, given the
answers `diagF`: none in the base cases, the branches `(A, c)` in the transitive case, and
`(A₁, D)`, `(A₂, CL_Diag(A₁, D))` in the intransitive case. -/
def diagCalls (n : ℕ) (diagF : DiagFn n) (A : Finset (Fin n)) (D : LCoset (n + n)) :
    List (Finset (Fin n) × LCoset (n + n)) :=
  if A.Nonempty then
    if A.card = 1 then []
    else if minOrbit D (liftV A) = liftV A then
      (branches D (half D (liftV A))).map fun c => (A, c)
    else [(diagOrbit minOrbit A D, D), (diagRest minOrbit A D, diagF (diagOrbit minOrbit A D) D)]
  else []

/-- **The calls of CL_Point** made by one step of CL_Diag at `(A, D)`: `(ṽ_a, D)` if `A = {a}`. -/
def diagPointCalls (n : ℕ) (A : Finset (Fin n)) (D : LCoset (n + n)) :
    List (Fin (n + n) × LCoset (n + n)) :=
  if hA : A.Nonempty then (if A.card = 1 then [(Fin.natAdd n (A.min' hA), D)] else []) else []

end Step

/-- **The measure of CL_Diag** (plan D7): `2^{6a} (|A| + 1)²`, with `a` the size of the largest
`Δ`-orbit through the focus. -/
def diagMeasure (n : ℕ) (A : Finset (Fin n)) (D : LCoset (n + n)) : ℕ :=
  2 ^ (6 * CLDiag.maxOrbitSize D (liftV A)) * (A.card + 1) ^ 2

/-! ### Unfolding the step -/

section Unfold

variable {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}
  {n : ℕ} {pointF : PointFn (n + n)} {diagF : DiagFn n}

/-- The step on `A = ∅` returns `Δρ`. -/
theorem clDiag_of_not_nonempty {A : Finset (Fin n)} (hA : ¬A.Nonempty) (D : LCoset (n + n)) :
    clDiag merge branches half minOrbit ser n pointF diagF A D = D := by
  rw [clDiag, dite_eq_right hA]

/-- The step on `A = {a}` calls CL_Point at `ṽ_a`. -/
theorem clDiag_of_card_eq_one {A : Finset (Fin n)} (hA : A.Nonempty) (h1 : A.card = 1)
    (D : LCoset (n + n)) :
    clDiag merge branches half minOrbit ser n pointF diagF A D =
      pointF (Fin.natAdd n (A.min' hA)) D := by
  rw [clDiag, dite_eq_left hA, ite_eq_left h1]

/-- The step in the transitive case merges the minimal answers on the branches. -/
theorem clDiag_of_transitive {A : Finset (Fin n)} (hA : A.Nonempty) (h1 : A.card ≠ 1)
    {D : LCoset (n + n)} (ht : minOrbit D (liftV A) = liftV A) :
    clDiag merge branches half minOrbit ser n pointF diagF A D =
      merge (minSel (cform ser (HFObj.pair (diagEmb A) D.1 D.2))
        ((branches D (half D (liftV A))).map (diagF A))) := by
  rw [clDiag, dite_eq_left hA, ite_eq_right h1, ite_eq_left ht]

/-- The step in the intransitive case makes two sequential calls. -/
theorem clDiag_of_intransitive {A : Finset (Fin n)} (hA : A.Nonempty) (h1 : A.card ≠ 1)
    {D : LCoset (n + n)} (ht : minOrbit D (liftV A) ≠ liftV A) :
    clDiag merge branches half minOrbit ser n pointF diagF A D =
      diagF (diagRest minOrbit A D) (diagF (diagOrbit minOrbit A D) D) := by
  rw [clDiag, dite_eq_left hA, ite_eq_right h1, ite_eq_right ht]

/-- No self-call on `A = ∅`. -/
theorem diagCalls_of_not_nonempty {A : Finset (Fin n)} (hA : ¬A.Nonempty) (D : LCoset (n + n)) :
    diagCalls branches half minOrbit n diagF A D = [] := by
  rw [diagCalls, ite_eq_right hA]

/-- No self-call on `|A| = 1`. -/
theorem diagCalls_of_card_eq_one {A : Finset (Fin n)} (hA : A.Nonempty) (h1 : A.card = 1)
    (D : LCoset (n + n)) : diagCalls branches half minOrbit n diagF A D = [] := by
  rw [diagCalls, ite_eq_left hA, ite_eq_left h1]

/-- The self-calls of the transitive case: one per branch. -/
theorem diagCalls_of_transitive {A : Finset (Fin n)} (hA : A.Nonempty) (h1 : A.card ≠ 1)
    {D : LCoset (n + n)} (ht : minOrbit D (liftV A) = liftV A) :
    diagCalls branches half minOrbit n diagF A D =
      (branches D (half D (liftV A))).map fun c => (A, c) := by
  rw [diagCalls, ite_eq_left hA, ite_eq_right h1, ite_eq_left ht]

/-- The self-calls of the intransitive case: `(A₁, Δρ)`, then `(A₂, Λ₁)`. -/
theorem diagCalls_of_intransitive {A : Finset (Fin n)} (hA : A.Nonempty) (h1 : A.card ≠ 1)
    {D : LCoset (n + n)} (ht : minOrbit D (liftV A) ≠ liftV A) :
    diagCalls branches half minOrbit n diagF A D =
      [(diagOrbit minOrbit A D, D), (diagRest minOrbit A D, diagF (diagOrbit minOrbit A D) D)] := by
  rw [diagCalls, ite_eq_left hA, ite_eq_right h1, ite_eq_right ht]

end Unfold

/-! ### The requests of a step -/

section Requests

variable {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}
  {n : ℕ}

/-- **CL_Diag reads its arguments only at its requests**: steps whose arguments agree on the calls
of CL_Point (`diagPointCalls`) and on the self-calls (`diagCalls`, computed with `diagF`) agree.
This is the obligation `hguard` of `fuelRec_eq_of_fix`. -/
theorem clDiag_congr {pointF pointF' : PointFn (n + n)} {diagF diagF' : DiagFn n}
    {A : Finset (Fin n)} {D : LCoset (n + n)}
    (hp : ∀ q ∈ diagPointCalls n A D, pointF q.1 q.2 = pointF' q.1 q.2)
    (hd : ∀ r ∈ diagCalls branches half minOrbit n diagF A D, diagF r.1 r.2 = diagF' r.1 r.2) :
    clDiag merge branches half minOrbit ser n pointF diagF A D =
      clDiag merge branches half minOrbit ser n pointF' diagF' A D := by
  by_cases hA : A.Nonempty
  · by_cases h1 : A.card = 1
    · rw [clDiag_of_card_eq_one hA h1, clDiag_of_card_eq_one hA h1]
      refine hp (Fin.natAdd n (A.min' hA), D) ?_
      rw [diagPointCalls, dite_eq_left hA, ite_eq_left h1]
      exact List.mem_singleton_self _
    · rw [diagCalls] at hd
      rw [ite_eq_left hA, ite_eq_right h1] at hd
      by_cases ht : minOrbit D (liftV A) = liftV A
      · rw [ite_eq_left ht] at hd
        rw [clDiag_of_transitive hA h1 ht, clDiag_of_transitive hA h1 ht,
          List.map_congr_left fun c hc => hd (A, c) (List.mem_map.2 ⟨c, hc, rfl⟩)]
      · rw [ite_eq_right ht] at hd
        have h₁ := hd (diagOrbit minOrbit A D, D) List.mem_cons_self
        have h₂ := hd (diagRest minOrbit A D, diagF (diagOrbit minOrbit A D) D)
          (List.mem_cons_of_mem _ List.mem_cons_self)
        dsimp only at h₁ h₂
        rw [clDiag_of_intransitive hA h1 ht, clDiag_of_intransitive hA h1 ht, ← h₁, h₂]
  · rw [clDiag_of_not_nonempty hA, clDiag_of_not_nonempty hA]

/-- The requests of a step are unchanged when the answers agree on them. -/
theorem diagCalls_congr {diagF diagF' : DiagFn n} {A : Finset (Fin n)} {D : LCoset (n + n)}
    (hd : ∀ r ∈ diagCalls branches half minOrbit n diagF A D, diagF r.1 r.2 = diagF' r.1 r.2) :
    diagCalls branches half minOrbit n diagF' A D =
      diagCalls branches half minOrbit n diagF A D := by
  by_cases hA : A.Nonempty
  · by_cases h1 : A.card = 1
    · rw [diagCalls_of_card_eq_one hA h1, diagCalls_of_card_eq_one hA h1]
    · by_cases ht : minOrbit D (liftV A) = liftV A
      · rw [diagCalls_of_transitive hA h1 ht, diagCalls_of_transitive hA h1 ht]
      · rw [diagCalls_of_intransitive hA h1 ht] at hd
        have h₁ := hd (diagOrbit minOrbit A D, D) List.mem_cons_self
        dsimp only at h₁
        rw [diagCalls_of_intransitive hA h1 ht, diagCalls_of_intransitive hA h1 ht, h₁]
  · rw [diagCalls_of_not_nonempty hA, diagCalls_of_not_nonempty hA]

/-- **At most one call of CL_Point** per step. -/
theorem length_diagPointCalls_le (A : Finset (Fin n)) (D : LCoset (n + n)) :
    (diagPointCalls n A D).length ≤ 1 := by
  unfold diagPointCalls
  split
  · split
    · exact le_rfl
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- The intransitive case makes exactly two self-calls. -/
theorem length_diagCalls_of_intransitive {diagF : DiagFn n} {A : Finset (Fin n)}
    (hA : A.Nonempty) (h1 : A.card ≠ 1) {D : LCoset (n + n)}
    (ht : minOrbit D (liftV A) ≠ liftV A) :
    (diagCalls branches half minOrbit n diagF A D).length = 2 := by
  rw [diagCalls_of_intransitive hA h1 ht]
  rfl

/-- The transitive case makes one self-call per branch. -/
theorem length_diagCalls_of_transitive {diagF : DiagFn n} {A : Finset (Fin n)}
    (hA : A.Nonempty) (h1 : A.card ≠ 1) {D : LCoset (n + n)}
    (ht : minOrbit D (liftV A) = liftV A) :
    (diagCalls branches half minOrbit n diagF A D).length =
      (branches D (half D (liftV A))).length := by
  rw [diagCalls_of_transitive hA h1 ht, List.length_map]

end Requests

/-! ### The intransitive case: the two parts -/

namespace CLDiag

section Parts

variable {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)} {n : ℕ}

/-- The first part `A₁` is the canonical orbit. -/
theorem liftV_diagOrbit (hmin : MinOrbitSpec minOrbit) {A : Finset (Fin n)} {D : LCoset (n + n)}
    (hv : diagValid A D) (hA : A.Nonempty) :
    liftV (diagOrbit minOrbit A D) = minOrbit D (liftV A) := by
  have hsub := minOrbit_subset_of_spec hmin (liftV_nonempty hA) hv.2
  ext w
  rw [mem_liftV, diagOrbit]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.1 ha).2
  · intro hw
    obtain ⟨a, ha, rfl⟩ := mem_liftV.1 (hsub hw)
    exact ⟨a, Finset.mem_filter.2 ⟨ha, hw⟩, rfl⟩

/-- The second part `A₂` is the rest of the focus. -/
theorem liftV_diagRest {A : Finset (Fin n)} {D : LCoset (n + n)} :
    liftV (diagRest minOrbit A D) = liftV A \ minOrbit D (liftV A) := by
  ext w
  rw [mem_liftV, Finset.mem_sdiff, mem_liftV, diagRest]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ha, hn⟩ := Finset.mem_filter.1 ha
    exact ⟨⟨a, ha, rfl⟩, hn⟩
  · rintro ⟨⟨a, ha, rfl⟩, hn⟩
    exact ⟨a, Finset.mem_filter.2 ⟨ha, hn⟩, rfl⟩

/-- The two parts cover the focus. -/
theorem diagOrbit_union_diagRest {A : Finset (Fin n)} {D : LCoset (n + n)} :
    diagOrbit minOrbit A D ∪ diagRest minOrbit A D = A :=
  Finset.filter_union_filter_not_eq _ _

/-- The measure decreases when the largest orbit does not grow and the focus shrinks. -/
theorem diagMeasure_lt_of_le_of_lt {A A' : Finset (Fin n)} {D D' : LCoset (n + n)}
    (ha : maxOrbitSize D' (liftV A') ≤ maxOrbitSize D (liftV A)) (hc : A'.card < A.card) :
    diagMeasure n A' D' < diagMeasure n A D := by
  unfold diagMeasure
  calc 2 ^ (6 * maxOrbitSize D' (liftV A')) * (A'.card + 1) ^ 2
      ≤ 2 ^ (6 * maxOrbitSize D (liftV A)) * (A'.card + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ < 2 ^ (6 * maxOrbitSize D (liftV A)) * (A.card + 1) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by norm_num))
          (Nat.two_pow_pos _)

/-- **The first intransitive call** `(A₁, Δρ)` is valid and of smaller measure. -/
theorem diagOrbit_valid_lt (hmin : MinOrbitSpec minOrbit) {A : Finset (Fin n)}
    {D : LCoset (n + n)} (hv : diagValid A D) (hA : A.Nonempty)
    (ht : minOrbit D (liftV A) ≠ liftV A) :
    diagValid (diagOrbit minOrbit A D) D ∧
      diagMeasure n (diagOrbit minOrbit A D) D < diagMeasure n A D := by
  have hsub := minOrbit_subset_of_spec hmin (liftV_nonempty hA) hv.2
  have hl := liftV_diagOrbit hmin hv hA
  refine ⟨⟨hv.1, hl ▸ stabilizes_minOrbit_of_spec hmin (liftV_nonempty hA) hv.2⟩,
    diagMeasure_lt_of_le_of_lt (by rw [hl]; exact maxOrbitSize_mono D hsub) ?_⟩
  rw [← card_liftV, ← card_liftV A, hl]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, ht⟩)

/-- **The second intransitive call** `(A₂, Λ₁)` is valid and of smaller measure whenever the group
of `Λ₁` lies in `Δ` (true for a correct answer `Λ₁ = CL_Diag(A₁, Δρ)`). -/
theorem diagRest_valid_lt (hmin : MinOrbitSpec minOrbit) {A : Finset (Fin n)}
    {D : LCoset (n + n)} (hv : diagValid A D) (hA : A.Nonempty) {Λ : LCoset (n + n)}
    (hΛ : Λ.group ≤ D.group) :
    diagValid (diagRest minOrbit A D) Λ ∧
      diagMeasure n (diagRest minOrbit A D) Λ < diagMeasure n A D := by
  have hsub := minOrbit_subset_of_spec hmin (liftV_nonempty hA) hv.2
  have hstab : Stabilizes D.group (liftV (diagRest minOrbit A D)) := by
    rw [liftV_diagRest]
    exact stabilizes_sdiff hv.2 (stabilizes_minOrbit_of_spec hmin (liftV_nonempty hA) hv.2)
  refine ⟨⟨hv.1.mono hΛ, hstab.mono hΛ⟩, diagMeasure_lt_of_le_of_lt ?_ ?_⟩
  · refine (maxOrbitSize_le_of_le hΛ _).trans (maxOrbitSize_mono D ?_)
    rw [liftV_diagRest]
    exact Finset.sdiff_subset
  · obtain ⟨w, hw⟩ := minOrbit_nonempty_of_spec hmin (liftV_nonempty hA) hv.2
    obtain ⟨a, ha, rfl⟩ := mem_liftV.1 (hsub hw)
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩)
    intro e
    have ha' : a ∈ diagRest minOrbit A D := by rw [e]; exact ha
    exact (Finset.mem_filter.1 ha').2 hw

/-- The two parts are stabilized by every allowed labeling. -/
theorem map_liftV_parts (hmin : MinOrbitSpec minOrbit) {A : Finset (Fin n)} {D : LCoset (n + n)}
    (hv : diagValid A D) (hA : A.Nonempty) {σ : Perm (Fin (n + n))} (hσ : σ ∈ D.group) :
    (liftV (diagOrbit minOrbit A D)).map σ.toEmbedding = liftV (diagOrbit minOrbit A D) ∧
      (liftV (diagRest minOrbit A D)).map σ.toEmbedding = liftV (diagRest minOrbit A D) := by
  have hst := stabilizes_minOrbit_of_spec hmin (liftV_nonempty hA) hv.2
  refine ⟨?_, ?_⟩
  · rw [liftV_diagOrbit hmin hv hA]
    exact hst.map_eq hσ
  · rw [liftV_diagRest]
    exact (stabilizes_sdiff hv.2 hst).map_eq hσ

/-- **(CL2) of the intransitive case**: if `Λ` is a canonical labeling of `(M₁, Δρ)` (its group is
`Aut(M₁) ∩ Δ`), then `Aut(M₂) ∩ Aut(M₁) ∩ Δ = Aut(M) ∩ Δ`. -/
theorem mem_aut_diagRest_iff (hmin : MinOrbitSpec minOrbit) {A : Finset (Fin n)}
    {D : LCoset (n + n)} (hv : diagValid A D) (hA : A.Nonempty) {Λ : LCoset (n + n)}
    (hΛ : Λ.group = HFObj.aut (HFObj.pair (diagEmb (diagOrbit minOrbit A D)) D.1 D.2))
    (σ : Perm (Fin (n + n))) :
    σ ∈ HFObj.aut (HFObj.pair (diagEmb (diagRest minOrbit A D)) Λ.1 Λ.2) ↔
      σ ∈ HFObj.aut (HFObj.pair (diagEmb A) D.1 D.2) := by
  rw [mem_aut_pair_iff, hΛ, mem_aut_pair_iff, mem_aut_pair_iff]
  constructor
  · rintro ⟨h₂, h₁, hσ⟩
    obtain ⟨e₁, e₂⟩ := map_liftV_parts hmin hv hA hσ
    exact ⟨(isoBy_diagEmb_self_iff_of_union diagOrbit_union_diagRest e₁ e₂).2 ⟨h₁, h₂⟩, hσ⟩
  · rintro ⟨h, hσ⟩
    obtain ⟨e₁, e₂⟩ := map_liftV_parts hmin hv hA hσ
    obtain ⟨h₁, h₂⟩ := (isoBy_diagEmb_self_iff_of_union diagOrbit_union_diagRest e₁ e₂).1 h
    exact ⟨h₂, h₁, hσ⟩

end Parts

/-! ### The transitive case: the measure of a branch -/

section Branches

variable {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)} {n : ℕ}

/-- In the transitive case the largest orbit through the focus is the focus. -/
theorem card_le_maxOrbitSize_of_transitive (hmin : MinOrbitSpec minOrbit) {A : Finset (Fin n)}
    {D : LCoset (n + n)} (hv : diagValid A D) (hA : A.Nonempty)
    (ht : minOrbit D (liftV A) = liftV A) : A.card ≤ maxOrbitSize D (liftV A) := by
  obtain ⟨⟨b, hb, horb⟩, -⟩ := hmin (n + n) D (liftV A) (liftV_nonempty hA) hv.2
  rw [← card_liftV]
  refine card_le_maxOrbitSize hb fun v hv' => ?_
  rw [← ht] at hv'
  exact mem_lcOrbit.2 ((horb v).1 hv')

/-- **The orbits of a branch are halved** ([SW19, p. 10]: `R(⌈|A|/2⌉, |A|)`): the group of a
branch `c` of the canonical half stabilizes `Y = c.1⁻¹(A₁^Can) ⊆ A` with `|Y| = ⌊|A|/2⌋`, so its
orbits through `A` have at most `|A| - ⌊|A|/2⌋` points. -/
theorem maxOrbitSize_branch_le (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    {A : Finset (Fin n)} {D : LCoset (n + n)} (hv : diagValid A D) {c : LCoset (n + n)}
    (hc : c ∈ branches D (half D (liftV A))) :
    maxOrbitSize c (liftV A) ≤ A.card - A.card / 2 := by
  obtain ⟨hBsub, hBcard, -⟩ := hhalf (n + n) D (liftV A) hv.2
  obtain ⟨hc₁, hcar⟩ := (hbr (n + n) D (half D (liftV A))).1 c hc
  have hcg : c.group ≤ D.group :=
    LCoset.group_le_of_carrier_subset (carrier_subset_of_mem_branches hbr hc)
  have hYstab : Stabilizes c.group ((half D (liftV A)).map c.1⁻¹.toEmbedding) := by
    rw [stabilizes_iff_map_eq]
    intro σ hσ
    have h₁ := ((hcar (c.1 * σ)).1 (LCoset.mul_mem_carrier (LCoset.rep_mem c) hσ)).2
    rw [mul_inv_rev, map_perm_mul] at h₁
    have h₂ := map_perm_inv_of_map_eq h₁
    rwa [inv_inv] at h₂
  have hYsub : (half D (liftV A)).map c.1⁻¹.toEmbedding ⊆ liftV A := by
    intro y hy
    rw [mem_map_perm, inv_inv] at hy
    have h₂ := hBsub hy
    rw [mem_map_perm] at h₂
    have hδ : D.1⁻¹ * c.1 ∈ D.group := hc₁
    have h₃ := hv.2 _ (D.group.inv_mem hδ) _ h₂
    rwa [mul_inv_rev, inv_inv, Perm.mul_apply, perm_apply_inv_apply, perm_inv_apply_apply] at h₃
  have hYcard : ((half D (liftV A)).map c.1⁻¹.toEmbedding).card = A.card / 2 := by
    rw [card_map_perm, hBcard, card_liftV]
  have hsd : (liftV A \ (half D (liftV A)).map c.1⁻¹.toEmbedding).card = A.card - A.card / 2 := by
    have := Finset.card_sdiff_add_card_eq_card hYsub
    rw [card_liftV, hYcard] at this
    omega
  have hle := maxOrbitSize_le_of_stabilizes (hv.2.mono hcg) hYstab
  rw [hYcard, hsd] at hle
  exact hle.trans (max_le (by omega) le_rfl)

/-- **The measure decreases along the branches** of the transitive case (`|A| ≥ 2`). -/
theorem diagMeasure_branch_lt (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (hmin : MinOrbitSpec minOrbit) {A : Finset (Fin n)} {D : LCoset (n + n)}
    (hv : diagValid A D) (hA : A.Nonempty) (h1 : A.card ≠ 1)
    (ht : minOrbit D (liftV A) = liftV A) {c : LCoset (n + n)}
    (hc : c ∈ branches D (half D (liftV A))) : diagMeasure n A c < diagMeasure n A D := by
  have h₁ := maxOrbitSize_branch_le hbr hhalf hv hc
  have h₂ := card_le_maxOrbitSize_of_transitive hmin hv hA ht
  have hk : 2 ≤ A.card := by
    have := hA.card_pos
    omega
  unfold diagMeasure
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by norm_num) (by omega))
    (by positivity)

/-- The branches are valid instances. -/
theorem diagValid_branch (hbr : BranchesSpec branches) {A : Finset (Fin n)} {D : LCoset (n + n)}
    (hv : diagValid A D) {B : Finset (Fin (n + n))} {c : LCoset (n + n)}
    (hc : c ∈ branches D B) : diagValid A c :=
  diagValid_of_le hv (LCoset.group_le_of_carrier_subset (carrier_subset_of_mem_branches hbr hc))

end Branches

end CLDiag

/-! ### Lemma 5 -/

section Correctness

variable {merge : ∀ {N : ℕ}, List (LCoset N) → LCoset N}
  {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {ser : ∀ {N : ℕ}, HFObj N → List ℕ}
  {n : ℕ} {pointF : PointFn (n + n)} {diagF : DiagFn n} {m : ℕ}

/-- The measure of CL_Diag is isomorphism invariant. -/
theorem measureInv_diagMeasure (n : ℕ) : MeasureInv diagEmb diagValid (diagMeasure n) := by
  intro φ A A' D D' _ _ h
  obtain ⟨hdiag, hD⟩ := isoBy_pair_iff.1 h
  rw [diagMeasure, diagMeasure, ← CLDiag.map_liftV_of_isoBy hdiag, CLDiag.maxOrbitSize_isoBy hD,
    CLDiag.card_eq_of_isoBy hdiag]

namespace CLDiag

/-- The case `A = ∅` ("`|M| = 0`"). -/
theorem isCL_empty :
    IsCL diagEmb (fun A D => (diagValid A D ∧ diagMeasure n A D ≤ m) ∧ ¬A.Nonempty)
      (clDiag merge branches half minOrbit ser n pointF diagF) :=
  (isCL_diag_empty.mono fun _ _ h => ⟨h.1.1, Finset.not_nonempty_iff_eq_empty.1 h.2⟩).congr
    fun _ D h => by rw [clDiag_of_not_nonempty h.2]

/-- The case `|A| = 1`: CL_Point at `ṽ_a`. -/
theorem isCL_single (hp : IsCL pointEmb pointValid pointF) :
    IsCL diagEmb
      (fun A D => ((diagValid A D ∧ diagMeasure n A D ≤ m) ∧ A.Nonempty) ∧ A.card = 1)
      (clDiag merge branches half minOrbit ser n pointF diagF) := by
  refine ⟨fun φ A A' D D' hx hy h ℓ => ?_, fun A D hx => ?_⟩
  · obtain ⟨⟨-, hA⟩, h1⟩ := hx
    obtain ⟨⟨-, hA'⟩, h1'⟩ := hy
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    obtain ⟨a', rfl⟩ := Finset.card_eq_one.1 h1'
    rw [clDiag_of_card_eq_one hA h1, clDiag_of_card_eq_one hA' h1', Finset.min'_singleton,
      Finset.min'_singleton]
    obtain ⟨hdiag, hD⟩ := isoBy_pair_iff.1 h
    obtain ⟨hmap, hmatch⟩ := isoBy_diagEmb_iff.1 hdiag
    have hca : φ (Fin.castAdd n a) = Fin.castAdd n a' := by
      have hmem : φ (Fin.castAdd n a) ∈ liftV {a'} := by
        rw [← hmap, mem_map_perm, perm_inv_apply_apply]
        exact castAdd_mem_liftV.2 (Finset.mem_singleton_self a)
      obtain ⟨b, hb, e⟩ := mem_liftV.1 hmem
      rw [Finset.mem_singleton] at hb
      rw [← e, hb]
    have hna := hmatch a (Finset.mem_singleton_self a) a' hca
    refine hp.iso_invariant φ _ _ D D' trivial trivial (isoBy_pair_iff.2 ⟨?_, hD⟩) ℓ
    rw [pointEmb, pointEmb, CanonTransporter.isoBy_vertex_iff]
    exact hna
  · obtain ⟨⟨⟨hv, -⟩, hA⟩, h1⟩ := hx
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    obtain ⟨π, hπ, hπ'⟩ := hp.aut_coset (Fin.natAdd n a) D trivial
    rw [clDiag_of_card_eq_one hA h1, Finset.min'_singleton]
    refine ⟨π, hπ, fun ℓ => ?_⟩
    rw [hπ' ℓ, mem_aut_pair_iff, mem_aut_pair_iff, pointEmb, CanonTransporter.isoBy_vertex_iff]
    refine ⟨fun ⟨h, hσ⟩ => ⟨?_, hσ⟩, fun ⟨h, hσ⟩ => ⟨?_, hσ⟩⟩
    · refine isoBy_diagEmb_iff.2 ⟨hv.2.map_eq hσ, fun b hb b' e => ?_⟩
      rw [Finset.mem_singleton] at hb
      subst hb
      rw [apply_castAdd_of_stabilizes hv.2 hσ, Fin.castAdd_inj] at e
      rw [← e]
      exact h
    · exact (isoBy_diagEmb_iff.1 h).2 a (Finset.mem_singleton_self a) a
        (apply_castAdd_of_stabilizes hv.2 hσ)

/-- The transitive case: the branch lemma. -/
theorem isCL_transitive (hmerge : MergeSpec merge) (hser : SerSpec ser)
    (hbr : BranchesSpec branches) (hhalf : HalfSpec half) (hmin : MinOrbitSpec minOrbit)
    (hg : IsCL diagEmb (fun A D => diagValid A D ∧ diagMeasure n A D < m) diagF) :
    IsCL diagEmb
      (fun A D => (((diagValid A D ∧ diagMeasure n A D ≤ m) ∧ A.Nonempty) ∧ ¬A.card = 1) ∧
        minOrbit D (liftV A) = liftV A)
      (clDiag merge branches half minOrbit ser n pointF diagF) := by
  have key := isCL_branch hmerge hser hbr hg
    (Dom := fun A D => (((diagValid A D ∧ diagMeasure n A D ≤ m) ∧ A.Nonempty) ∧ ¬A.card = 1) ∧
        minOrbit D (liftV A) = liftV A)
    (fun A D => half D (liftV A))
    (by
      rintro φ A A' D D' ⟨⟨⟨⟨hv, -⟩, -⟩, -⟩, -⟩ - h
      show half D' (liftV A') = half D (liftV A)
      obtain ⟨hdiag, hD⟩ := isoBy_pair_iff.1 h
      rw [← map_liftV_of_isoBy hdiag]
      exact (hhalf (n + n) D (liftV A) hv.2).2.2 φ D' hD)
    (by
      rintro A D ⟨⟨⟨⟨hv, hm⟩, hA⟩, h1⟩, ht⟩ c hc
      exact ⟨diagValid_branch hbr hv hc,
        (diagMeasure_branch_lt hbr hhalf hmin hv hA h1 ht hc).trans_le hm⟩)
  exact key.congr fun A D h => by rw [clDiag_of_transitive h.1.1.2 h.1.2 h.2]

/-- The intransitive case: two recursive calls along the ordered partition `(M₁, M₂)`. -/
theorem isCL_intransitive (hmin : MinOrbitSpec minOrbit)
    (hg : IsCL diagEmb (fun A D => diagValid A D ∧ diagMeasure n A D < m) diagF) :
    IsCL diagEmb
      (fun A D => (((diagValid A D ∧ diagMeasure n A D ≤ m) ∧ A.Nonempty) ∧ ¬A.card = 1) ∧
        ¬minOrbit D (liftV A) = liftV A)
      (clDiag merge branches half minOrbit ser n pointF diagF) := by
  refine ⟨fun φ A A' D D' hx hy h ℓ => ?_, fun A D hx => ?_⟩
  · obtain ⟨⟨⟨⟨hv, hm⟩, hA⟩, h1⟩, ht⟩ := hx
    obtain ⟨⟨⟨⟨hv', hm'⟩, hA'⟩, h1'⟩, ht'⟩ := hy
    obtain ⟨hdiag, hD⟩ := isoBy_pair_iff.1 h
    have hmapA := map_liftV_of_isoBy hdiag
    have hO : minOrbit D' (liftV A') = (minOrbit D (liftV A)).map φ.toEmbedding := by
      rw [← hmapA]
      exact (hmin (n + n) D (liftV A) (liftV_nonempty hA) hv.2).2 φ D' hD
    have hmap₁ : (liftV (diagOrbit minOrbit A D)).map φ.toEmbedding =
        liftV (diagOrbit minOrbit A' D') := by
      rw [liftV_diagOrbit hmin hv hA, liftV_diagOrbit hmin hv' hA', hO]
    have hmap₂ : (liftV (diagRest minOrbit A D)).map φ.toEmbedding =
        liftV (diagRest minOrbit A' D') := by
      rw [liftV_diagRest, liftV_diagRest, Finset.map_sdiff, hmapA, hO]
    obtain ⟨hv₁, hlt₁⟩ := diagOrbit_valid_lt hmin hv hA ht
    obtain ⟨hv₁', hlt₁'⟩ := diagOrbit_valid_lt hmin hv' hA' ht'
    have hc₁ : diagValid (diagOrbit minOrbit A D) D ∧
        diagMeasure n (diagOrbit minOrbit A D) D < m := ⟨hv₁, hlt₁.trans_le hm⟩
    have hc₁' : diagValid (diagOrbit minOrbit A' D') D' ∧
        diagMeasure n (diagOrbit minOrbit A' D') D' < m := ⟨hv₁', hlt₁'.trans_le hm'⟩
    have hΛ := hg.isoBy_coset_of_isoBy hc₁ hc₁'
      (isoBy_diagEmb_of_subset hdiag (Finset.filter_subset _ _) hmap₁) hD
    obtain ⟨hv₂, hlt₂⟩ := diagRest_valid_lt hmin hv hA (hg.group_le hc₁)
    obtain ⟨hv₂', hlt₂'⟩ := diagRest_valid_lt hmin hv' hA' (hg.group_le hc₁')
    rw [clDiag_of_intransitive hA h1 ht, clDiag_of_intransitive hA' h1' ht']
    exact hg.iso_invariant φ _ _ _ _ ⟨hv₂, hlt₂.trans_le hm⟩ ⟨hv₂', hlt₂'.trans_le hm'⟩
      (isoBy_pair_iff.2 ⟨isoBy_diagEmb_of_subset hdiag (Finset.filter_subset _ _) hmap₂, hΛ⟩) ℓ
  · obtain ⟨⟨⟨⟨hv, hm⟩, hA⟩, h1⟩, ht⟩ := hx
    obtain ⟨hv₁, hlt₁⟩ := diagOrbit_valid_lt hmin hv hA ht
    have hc₁ : diagValid (diagOrbit minOrbit A D) D ∧
        diagMeasure n (diagOrbit minOrbit A D) D < m := ⟨hv₁, hlt₁.trans_le hm⟩
    obtain ⟨hv₂, hlt₂⟩ := diagRest_valid_lt hmin hv hA (hg.group_le hc₁)
    obtain ⟨π, hπ, hπ'⟩ := hg.aut_coset _ _ ⟨hv₂, hlt₂.trans_le hm⟩
    rw [clDiag_of_intransitive hA h1 ht]
    refine ⟨π, hπ, fun ℓ => ?_⟩
    rw [hπ' ℓ]
    exact mem_aut_diagRest_iff hmin hv hA (hg.group_eq hc₁) _

end CLDiag

/-- **[SW19, Lemma 5]**, CL_Match restricted to the diagonal matching, one recursion level: from
CL_Point and a canonical labeling of the valid instances of measure `< m`, `clDiag` canonizes the
valid instances of measure `≤ m`; the measure `diagMeasure` is isomorphism invariant. Proved from
the specifications of the toolkit and of the serialization alone. -/
theorem diagStepSpec_clDiag (hmerge : MergeSpec merge) (hbr : BranchesSpec branches)
    (hhalf : HalfSpec half) (hmin : MinOrbitSpec minOrbit) (hser : SerSpec ser) :
    DiagStepSpec (clDiag merge branches half minOrbit ser) diagMeasure := by
  refine And.intro measureInv_diagMeasure fun n pointF diagF m hp hg => ?_
  refine CLDiag.isCL_cases (fun A _ => A.Nonempty)
    (fun φ A A' D D' _ _ h => CLDiag.nonempty_iff_of_isoBy (isoBy_pair_iff.1 h).1) ?_
    CLDiag.isCL_empty
  refine CLDiag.isCL_cases (fun A _ => A.card = 1)
    (fun φ A A' D D' _ _ h => by
      show A.card = 1 ↔ A'.card = 1
      rw [CLDiag.card_eq_of_isoBy (isoBy_pair_iff.1 h).1])
    (CLDiag.isCL_single hp) ?_
  refine CLDiag.isCL_cases (fun A D => minOrbit D (liftV A) = liftV A) ?_
    (CLDiag.isCL_transitive hmerge hser hbr hhalf hmin hg) (CLDiag.isCL_intransitive hmin hg)
  rintro φ A A' D D' ⟨⟨⟨hv, -⟩, hA⟩, -⟩ - h
  show minOrbit D (liftV A) = liftV A ↔ minOrbit D' (liftV A') = liftV A'
  obtain ⟨hdiag, hD⟩ := isoBy_pair_iff.1 h
  have hspec : minOrbit D' ((liftV A).map φ.toEmbedding) =
      (minOrbit D (liftV A)).map φ.toEmbedding :=
    (hmin (n + n) D (liftV A) (CLDiag.liftV_nonempty hA) hv.2).2 φ D' hD
  rw [← CLDiag.map_liftV_of_isoBy hdiag, hspec, Finset.map_inj]

end Correctness

/-! ### The self-calls: validity, measure and counts (for stages F7, F8) -/

section Calls

variable {branches : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}
  {half : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {minOrbit : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → Finset (Fin N)}
  {n : ℕ}

/-- **Every self-call of CL_Diag is a valid request of strictly smaller measure**, given answers
whose groups lie in the allowed groups on the valid requests of smaller measure (true for correct
answers, `IsCL.group_le`). This is the obligation `hreads` of `fuelRec_eq_of_fix` for the
self-calls; the calls of CL_Point (`diagPointCalls`) go to a lower procedure. -/
theorem diagCalls_valid_lt (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (hmin : MinOrbitSpec minOrbit) {diagF : DiagFn n} {A : Finset (Fin n)} {D : LCoset (n + n)}
    (hv : diagValid A D)
    (hans : ∀ A' D', diagValid A' D' → diagMeasure n A' D' < diagMeasure n A D →
      (diagF A' D').group ≤ D'.group) :
    ∀ r ∈ diagCalls branches half minOrbit n diagF A D,
      diagValid r.1 r.2 ∧ diagMeasure n r.1 r.2 < diagMeasure n A D := by
  intro r hr
  by_cases hA : A.Nonempty
  · by_cases h1 : A.card = 1
    · rw [diagCalls_of_card_eq_one hA h1] at hr
      exact absurd hr List.not_mem_nil
    · by_cases ht : minOrbit D (liftV A) = liftV A
      · rw [diagCalls_of_transitive hA h1 ht] at hr
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
        exact ⟨CLDiag.diagValid_branch hbr hv hc,
          CLDiag.diagMeasure_branch_lt hbr hhalf hmin hv hA h1 ht hc⟩
      · rw [diagCalls_of_intransitive hA h1 ht] at hr
        obtain ⟨hv₁, hlt₁⟩ := CLDiag.diagOrbit_valid_lt hmin hv hA ht
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨hv₁, hlt₁⟩
        · rw [List.mem_singleton] at hr
          subst hr
          exact CLDiag.diagRest_valid_lt hmin hv hA (hans _ _ hv₁ hlt₁)
  · rw [diagCalls_of_not_nonempty hA] at hr
    exact absurd hr List.not_mem_nil

/-- `diagCalls_valid_lt` for answers that are canonical labelings on the smaller requests. -/
theorem diagCalls_valid_lt_of_isCL (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (hmin : MinOrbitSpec minOrbit) {diagF : DiagFn n} {A : Finset (Fin n)} {D : LCoset (n + n)}
    (hv : diagValid A D)
    (hg : IsCL diagEmb (fun A' D' => diagValid A' D' ∧ diagMeasure n A' D' < diagMeasure n A D)
      diagF) :
    ∀ r ∈ diagCalls branches half minOrbit n diagF A D,
      diagValid r.1 r.2 ∧ diagMeasure n r.1 r.2 < diagMeasure n A D :=
  diagCalls_valid_lt hbr hhalf hmin hv fun _ _ hv' hlt => hg.group_le ⟨hv', hlt⟩

/-- **At most `2^{|A|}` self-calls** per step (`length_branches_le` in the transitive case, two in
the intransitive case, where `|A| ≥ 2`). -/
theorem length_diagCalls_le (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    {diagF : DiagFn n} {A : Finset (Fin n)} {D : LCoset (n + n)} (hv : diagValid A D) :
    (diagCalls branches half minOrbit n diagF A D).length ≤ 2 ^ A.card := by
  by_cases hA : A.Nonempty
  · by_cases h1 : A.card = 1
    · rw [diagCalls_of_card_eq_one hA h1]
      exact Nat.zero_le _
    · have hk : 2 ≤ A.card := by
        have := hA.card_pos
        omega
      by_cases ht : minOrbit D (liftV A) = liftV A
      · rw [length_diagCalls_of_transitive hA h1 ht, ← CLDiag.card_liftV A]
        exact length_branches_le hbr hv.2 (hhalf (n + n) D (liftV A) hv.2).1
      · rw [length_diagCalls_of_intransitive hA h1 ht]
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ A.card := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [diagCalls_of_not_nonempty hA]
    exact Nat.zero_le _

/-- The measure of a valid instance is at most `2^{6|A|} (|A| + 1)²` (the orbits through the
focus lie in the focus). -/
theorem diagMeasure_le_of_valid {A : Finset (Fin n)} {D : LCoset (n + n)} (hv : diagValid A D) :
    diagMeasure n A D ≤ 2 ^ (6 * A.card) * (A.card + 1) ^ 2 := by
  unfold diagMeasure
  have := CLDiag.maxOrbitSize_le_card hv.2
  rw [CLDiag.card_liftV] at this
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The measure is positive. -/
theorem one_le_diagMeasure (A : Finset (Fin n)) (D : LCoset (n + n)) : 1 ≤ diagMeasure n A D :=
  Nat.mul_le_mul Nat.one_le_two_pow (Nat.one_le_pow _ _ (Nat.succ_pos _))

/-- Arithmetic of the transitive case ([SW19, p. 10]: `1 + 2^{|A|} 2^{6⌈|A|/2⌉} |A|² ≤ 2^{6|A|}
|A|²`, with `|A| + 1` for `|A|`). -/
private theorem pot_transitive_arith {k a x b : ℕ} (hk : 2 ≤ k) (hx : x ≤ k - k / 2)
    (hb : b ≤ 2 ^ k) (ha : k ≤ a) :
    1 + b * (2 ^ (6 * x) * (k + 1) ^ 2) ≤ 2 ^ (6 * a) * (k + 1) ^ 2 := by
  have hX : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos k)
  have h1 : b * 2 ^ (6 * x) ≤ 2 ^ (6 * k - 1) :=
    calc b * 2 ^ (6 * x) ≤ 2 ^ k * 2 ^ (6 * x) := Nat.mul_le_mul_right _ hb
      _ = 2 ^ (k + 6 * x) := (pow_add 2 k (6 * x)).symm
      _ ≤ 2 ^ (6 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (6 * k) = 2 * 2 ^ (6 * k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : 2 ^ (6 * k) ≤ 2 ^ (6 * a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP1 : 1 ≤ 2 ^ (6 * k - 1) := Nat.one_le_two_pow
  generalize 2 ^ (6 * k - 1) = P at h1 h2 hP1
  generalize (k + 1) ^ 2 = X at hX ⊢
  generalize 2 ^ (6 * x) = Q at h1 ⊢
  have h4 : b * Q * X ≤ P * X := Nat.mul_le_mul_right _ h1
  have h5 : 1 ≤ P * X := Nat.mul_le_mul hP1 hX
  have h6 : 2 ^ (6 * k) * X ≤ 2 ^ (6 * a) * X := Nat.mul_le_mul_right _ h3
  rw [h2] at h6
  have e : b * (Q * X) = b * Q * X := (Nat.mul_assoc _ _ _).symm
  have e' : 2 * P * X = P * X + P * X := by rw [Nat.mul_assoc, Nat.two_mul]
  omega

/-- Arithmetic of the intransitive case ([SW19, p. 10]: `1 + |A₁|² + |A₂|² ≤ |A|²`, with `|Aᵢ| + 1`
for `|Aᵢ|`). -/
private theorem pot_intransitive_arith {P k₁ k₂ : ℕ} (hP : 1 ≤ P) (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) :
    1 + (P * (k₁ + 1) ^ 2 + P * (k₂ + 1) ^ 2) ≤ P * (k₁ + k₂ + 1) ^ 2 := by
  have e : P * (k₁ + k₂ + 1) ^ 2 + P =
      P * (k₁ + 1) ^ 2 + P * (k₂ + 1) ^ 2 + 2 * (P * (k₁ * k₂)) := by ring
  have hkk : 1 ≤ k₁ * k₂ := Nat.mul_le_mul h₁ h₂
  have hw : P ≤ P * (k₁ * k₂) := Nat.le_mul_of_pos_right P hkk
  omega

/-- **The measure pays for the self-calls** ([SW19, p. 10], with `|A| + 1`, plan §6, E4):
`1 + Σ_{(A', D') ∈ calls} μ(A', D') ≤ μ(A, D)`, given answers whose groups lie in the allowed
groups on the valid requests of smaller measure. By induction, the number of self-calls of CL_Diag
below a request `(A, D)` (the request included) is at most `μ(A, D)`. -/
theorem diagCalls_potential (hbr : BranchesSpec branches) (hhalf : HalfSpec half)
    (hmin : MinOrbitSpec minOrbit) {diagF : DiagFn n} {A : Finset (Fin n)} {D : LCoset (n + n)}
    (hv : diagValid A D)
    (hans : ∀ A' D', diagValid A' D' → diagMeasure n A' D' < diagMeasure n A D →
      (diagF A' D').group ≤ D'.group) :
    1 + ((diagCalls branches half minOrbit n diagF A D).map fun r => diagMeasure n r.1 r.2).sum ≤
      diagMeasure n A D := by
  by_cases hA : A.Nonempty
  · by_cases h1 : A.card = 1
    · rw [diagCalls_of_card_eq_one hA h1, List.map_nil, List.sum_nil, Nat.add_zero]
      exact one_le_diagMeasure A D
    · have hk : 2 ≤ A.card := by
        have := hA.card_pos
        omega
      by_cases ht : minOrbit D (liftV A) = liftV A
      · rw [diagCalls_of_transitive hA h1 ht, List.map_map]
        have hsum := List.sum_le_length_nsmul
          ((branches D (half D (liftV A))).map ((fun r => diagMeasure n r.1 r.2) ∘ fun c => (A, c)))
          (2 ^ (6 * (A.card - A.card / 2)) * (A.card + 1) ^ 2) (by
            intro y hy
            obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
            show diagMeasure n A c ≤ _
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
              (Nat.mul_le_mul_left 6 (CLDiag.maxOrbitSize_branch_le hbr hhalf hv hc))))
        rw [List.length_map, smul_eq_mul] at hsum
        have hlen : (branches D (half D (liftV A))).length ≤ 2 ^ A.card := by
          rw [← CLDiag.card_liftV A]
          exact length_branches_le hbr hv.2 (hhalf (n + n) D (liftV A) hv.2).1
        have hpot := pot_transitive_arith hk le_rfl hlen
          (CLDiag.card_le_maxOrbitSize_of_transitive hmin hv hA ht)
        have hμ : diagMeasure n A D =
            2 ^ (6 * CLDiag.maxOrbitSize D (liftV A)) * (A.card + 1) ^ 2 := rfl
        rw [hμ]
        omega
      · rw [diagCalls_of_intransitive hA h1 ht]
        obtain ⟨hv₁, hlt₁⟩ := CLDiag.diagOrbit_valid_lt hmin hv hA ht
        have hΛ := hans _ _ hv₁ hlt₁
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        -- the two parts
        have hsub := CLDiag.minOrbit_subset_of_spec hmin (CLDiag.liftV_nonempty hA) hv.2
        have hl₁ := CLDiag.liftV_diagOrbit hmin hv hA
        have ha₁ : CLDiag.maxOrbitSize D (liftV (diagOrbit minOrbit A D)) ≤
            CLDiag.maxOrbitSize D (liftV A) := by
          rw [hl₁]
          exact CLDiag.maxOrbitSize_mono D hsub
        have ha₂ : CLDiag.maxOrbitSize (diagF (diagOrbit minOrbit A D) D)
            (liftV (diagRest minOrbit A D)) ≤ CLDiag.maxOrbitSize D (liftV A) := by
          refine (CLDiag.maxOrbitSize_le_of_le hΛ _).trans (CLDiag.maxOrbitSize_mono D ?_)
          rw [CLDiag.liftV_diagRest]
          exact Finset.sdiff_subset
        have hcard : (diagOrbit minOrbit A D).card + (diagRest minOrbit A D).card = A.card :=
          Finset.card_filter_add_card_filter_not _
        have hc₁ : 1 ≤ (diagOrbit minOrbit A D).card := by
          obtain ⟨w, hw⟩ := CLDiag.minOrbit_nonempty_of_spec hmin (CLDiag.liftV_nonempty hA) hv.2
          rw [← hl₁] at hw
          rw [← CLDiag.card_liftV]
          exact Finset.card_pos.2 ⟨w, hw⟩
        have hlt : (diagOrbit minOrbit A D).card < A.card := by
          rw [← CLDiag.card_liftV, ← CLDiag.card_liftV A, hl₁]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, ht⟩)
        have hc₂ : 1 ≤ (diagRest minOrbit A D).card := by omega
        have hP : 1 ≤ 2 ^ (6 * CLDiag.maxOrbitSize D (liftV A)) := Nat.one_le_two_pow
        have hpot := pot_intransitive_arith hP hc₁ hc₂
        rw [hcard] at hpot
        have hm₁ : diagMeasure n (diagOrbit minOrbit A D) D ≤
            2 ^ (6 * CLDiag.maxOrbitSize D (liftV A)) * ((diagOrbit minOrbit A D).card + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hm₂ : diagMeasure n (diagRest minOrbit A D) (diagF (diagOrbit minOrbit A D) D) ≤
            2 ^ (6 * CLDiag.maxOrbitSize D (liftV A)) * ((diagRest minOrbit A D).card + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        unfold diagMeasure at hm₁ hm₂ ⊢
        omega
  · rw [diagCalls_of_not_nonempty hA, List.map_nil, List.sum_nil, Nat.add_zero]
    exact one_le_diagMeasure A D

end Calls

end ShortestVectorLIP.Algorithm.SW19
