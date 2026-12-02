import ShortestVectorLIP.Algorithm.CanonTransporter

/-!
# [SW19] canonical labelings: labeling cosets, instances and the canonical-labeling predicate

Milestone M9 removes the cited result [SW19, Thm. 17 of the full version] (arXiv:1806.07466v2;
`CanonLabelingOracle` in `Algorithm/CitedOracles.lean`) by implementing its algorithm. This file
fixes the objects of the recursion and the predicate `IsCL` that every procedure must satisfy. The
specifications of the individual procedures and of the toolkit are in `Algorithm/SW19/Spec.lean`.

## Conventions (as in `Algorithm/CitedOracles.lean`)

[SW19] composes from left to right, Mathlib from right to left (`(σ * τ) x = σ (τ x)`). Hence:

* the labeling coset `Δρ = {δρ | δ ∈ Δ}` with `Δ = ⟨S⟩` is `{ρ * δ | δ ∈ ⟨S⟩}`
  (`labelingCoset ρ S`); here it is `LCoset N := Perm (Fin N) × List (Perm (Fin N))`, a pair
  `(ρ, S)` with `LCoset.carrier (ρ, S) = labelingCoset ρ S` and `LCoset.group (ρ, S) = ⟨S⟩`;
* the image `(Δρ)^μ = μ⁻¹Δρ` is `{ℓ * μ⁻¹ | ℓ ∈ Δρ}` (`LCoset.relabel μ`,
  `LCoset.mem_carrier_relabel`);
* the canonical group `Δ^Can = (Δρ)^ρ` is `ρ ⟨S⟩ ρ⁻¹`, acting on labels; `A^Can = A^ρ = ρ(A)`;
* (CL1) `CL(X, Δρ) = φ CL(X^φ, φ⁻¹Δρ)` is `ℓ ∈ CL(X, Δρ) ↔ ℓ * φ⁻¹ ∈ CL(X^φ, (Δρ)^φ)`, and
  (CL2) `CL(X, Δρ) = Aut((X, Δρ)) π` is `ℓ ∈ CL(X, Δρ) ↔ π⁻¹ * ℓ ∈ Aut((X, Δρ))`, where
  `Aut((X, Δρ)) = Aut(X) ∩ Δ` is `HFObj.aut (HFObj.pair X ρ S)` (`mem_aut_pair_iff`).

## Instances of the procedures and their objects

Each procedure of [SW19] canonizes a pair `(x, Δρ)`: an instance `x` and the allowed labelings
`Δρ`, written `D : LCoset N` throughout. Each instance type embeds into `HFObj` (plan, D3), and
(CL1), (CL2) are stated through `HFObj.IsoBy` and `HFObj.aut` of `HFObj.pair (emb x) D.1 D.2`:

* CL_Point (Lemma 3): a vertex `v`, `pointEmb v = .vertex v`;
* CL_Match restricted to the diagonal (Lemma 5, plan §5 item 4): over the doubled ground set
  `U = Fin (n + n)`, with `V` the first block (`Fin.castAdd`, labels `0, …, n - 1`) and `Ṽ` the
  second block (`Fin.natAdd`, labels `n, …, 2n - 1`), as for `PermGroup.sumPerm`; the instance is the
  focus `A ⊆ V` and the matching is `diag(A) = {(ṽ_a, v_a) | a ∈ A}` (`diagEmb`), which determines
  `A`;
* CL_Int (Lemma 8): a labeling coset `Θτ`, `intEmb T = .coset T.1 T.2`;
* CL_Hyper (Lemma 12): `HyperInst`, the hypergraph `K = {(Δᵢρᵢ, Sᵢ)}` and the focus `A`;
  `hyperEmb x = (K, A)` with `K` a set of pairs `(coset, set of vertices)`;
* CL_Set (Lemma 15): `SetInst`, the set `L = {(Δᵢρᵢ, Θᵢτᵢ)}` and the parameters `A`, `C`;
  `setEmb x = (L, A, C)`;
* CL_Object (Theorem 17): an object `X`, `objEmb X = X`.

The recursion parameters (`A` for CL_Hyper, `A` and `C` for CL_Set) are part of the embedded
object: the algorithms are isomorphism invariant only when the parameters are carried along
(`(K, A, Δρ)^φ = (K^φ, A^φ, φ⁻¹Δρ)`), and with `Δ ≤ Stab(A)` (CL_Hyper) the automorphism group is
unchanged. For CL_Set this is plan §6, E6: CL_Set canonizes `(L, A, C, Δρ)`.

## Validity (the preconditions of [SW19])

* `diagValid A D`: `Δ ≤ Stab(V₁, A)` with `V₁ = Ṽ` (Lemma 5: "`M ⊆ V₁ × A` and
  `Δ ≤ Stab(V₁, A)`");
* `hyperValid x D`: `Δ ≤ Stab(A)` and Condition (A), `Sᵢ ∩ A ≠ Sⱼ ∩ A` for `i ≠ j` (Lemma 12;
  (A) implies that the `Sᵢ` are distinct, as Problem 11 requires);
* `setValid x D`: `Θᵢ ≤ Stab(A, C)`, Condition (C) `Θᵢτᵢ|_C = Θⱼτⱼ|_C` and Condition (AC)
  `Θᵢτᵢ|_{A∪C} ≠ Θⱼτⱼ|_{A∪C}` for `i ≠ j` (Lemma 15). Restrictions are compared as sets of
  restricted maps (`RestrEq`);
* the other validity predicates are `True`.

Lists encode sets (`HFObj.set`): order and repetitions are irrelevant to the object. Conditions
(A) and (AC) refer to list positions, so a valid instance has no repeated entries and
`x.K.length`, `x.L.length` are the sizes `|K|`, `|L|`.

## The predicate `IsCL`

`IsCL emb Valid f` says that `f` is a canonical labeling function for the objects
`HFObj.pair (emb x) D.1 D.2` with `Valid x D`: (CL1) and (CL2) in exactly the shape of the fields
`iso_invariant` and `aut_coset` of `CanonLabelingOracle` (`toOracle` turns a canonical labeling
of all objects into the oracle, field by field). (CL1) is required only between valid instances.

## Main results

* `LCoset`: `mem_carrier_iff_of_mem`, `group_le_of_carrier_subset`, `mem_carrier_relabel`,
  `isoBy_obj_iff`, `isoBy_obj_relabel`, `isoBy_obj_self_iff` (the automorphism group of a coset
  atom is its group);
* `isoBy_vsetObj_iff` (sets of vertices relabel by images), `mem_aut_pair_iff`, `isoBy_pair_iff`;
* `IsCL.mem_iff_of_mem` ((CL2) at every element of the output), `IsCL.group_eq` (the output
  group is the automorphism group), `IsCL.group_le`, `IsCL.mono`, `IsCL.congr`;
* `exists_isCL`: every embedding admits a canonical labeling function (the specification is
  satisfiable; the witness is not computable and has no running-time bound);
* `toOracle`: a canonical labeling of all objects is a `CanonLabelingOracle`.
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

/-! ### Labeling cosets -/

/-- A labeling coset `ρ⟨S⟩ = {ρ * δ | δ ∈ ⟨S⟩}` of the ground set `Fin N`, given by a
representative `ρ` and generators `S` ([SW19]'s `Δρ` with `Δ = ⟨S⟩`). -/
abbrev LCoset (N : ℕ) : Type := Perm (Fin N) × List (Perm (Fin N))

namespace LCoset

variable {N : ℕ}

/-- The set of labelings `ρ⟨S⟩` of the labeling coset `(ρ, S)`. -/
def carrier (C : LCoset N) : Set (Perm (Fin N)) := labelingCoset C.1 C.2

/-- The group `Δ = ⟨S⟩` of the labeling coset `(ρ, S)`, acting on the ground set. -/
def group (C : LCoset N) : Subgroup (Perm (Fin N)) := closureList C.2

/-- The labeling coset as an atom of a hereditarily finite object. -/
def obj (C : LCoset N) : HFObj N := .coset C.1 C.2

/-- The image `(Δρ)^μ = μ⁻¹Δρ = {ℓ * μ⁻¹ | ℓ ∈ Δρ}`, with representative `ρ * μ⁻¹` and
generators `μ * s * μ⁻¹`. -/
def relabel (μ : Perm (Fin N)) (C : LCoset N) : LCoset N :=
  (C.1 * μ⁻¹, C.2.map fun s => μ * s * μ⁻¹)

theorem mem_carrier {C : LCoset N} {ℓ : Perm (Fin N)} : ℓ ∈ C.carrier ↔ C.1⁻¹ * ℓ ∈ C.group :=
  Iff.rfl

/-- The representative lies in the coset. -/
theorem rep_mem (C : LCoset N) : C.1 ∈ C.carrier :=
  mem_labelingCoset_self _ _

theorem mul_mem_carrier {C : LCoset N} {ℓ σ : Perm (Fin N)} (hℓ : ℓ ∈ C.carrier)
    (hσ : σ ∈ C.group) : ℓ * σ ∈ C.carrier := by
  rw [mem_carrier, ← mul_assoc]
  exact C.group.mul_mem hℓ hσ

theorem inv_mul_mem_group {C : LCoset N} {ℓ ℓ' : Perm (Fin N)} (hℓ : ℓ ∈ C.carrier)
    (hℓ' : ℓ' ∈ C.carrier) : ℓ⁻¹ * ℓ' ∈ C.group := by
  have h := C.group.mul_mem (C.group.inv_mem hℓ) hℓ'
  rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h

/-- Membership relative to any element `π` of the coset: `Δρ = π Δ` (Lean form). -/
theorem mem_carrier_iff_of_mem {C : LCoset N} {π : Perm (Fin N)} (hπ : π ∈ C.carrier)
    {ℓ : Perm (Fin N)} : ℓ ∈ C.carrier ↔ π⁻¹ * ℓ ∈ C.group := by
  refine ⟨inv_mul_mem_group hπ, fun h => ?_⟩
  have := mul_mem_carrier hπ h
  rwa [mul_inv_cancel_left] at this

/-- A labeling coset contained in another has a smaller group. -/
theorem group_le_of_carrier_subset {C C' : LCoset N} (h : C.carrier ⊆ C'.carrier) :
    C.group ≤ C'.group := by
  intro σ hσ
  have h₁ : C.1 ∈ C'.carrier := h (rep_mem C)
  have h₂ : C.1 * σ ∈ C'.carrier := h (mul_mem_carrier (rep_mem C) hσ)
  have := inv_mul_mem_group h₁ h₂
  rwa [inv_mul_cancel_left] at this

/-- Labeling cosets with the same set of labelings have the same group. -/
theorem group_eq_of_carrier_eq {C C' : LCoset N} (h : C.carrier = C'.carrier) :
    C.group = C'.group :=
  le_antisymm (group_le_of_carrier_subset h.le) (group_le_of_carrier_subset h.ge)

/-- The labelings of `(Δρ)^μ`: `ℓ ∈ (Δρ)^μ ↔ ℓ * μ ∈ Δρ`. -/
theorem mem_carrier_relabel {C : LCoset N} {μ ℓ : Perm (Fin N)} :
    ℓ ∈ (C.relabel μ).carrier ↔ ℓ * μ ∈ C.carrier := by
  simp only [carrier, relabel, labelingCoset, Set.mem_ofPred_eq]
  rw [CanonTransporter.mem_closureList_conj_iff]
  have e : μ⁻¹ * ((C.1 * μ⁻¹)⁻¹ * ℓ) * μ = C.1⁻¹ * (ℓ * μ) := by group
  rw [e]

/-- The group of `(Δρ)^μ` is `μ Δ μ⁻¹`. -/
theorem mem_group_relabel {C : LCoset N} {μ σ : Perm (Fin N)} :
    σ ∈ (C.relabel μ).group ↔ μ⁻¹ * σ * μ ∈ C.group :=
  CanonTransporter.mem_closureList_conj_iff μ C.2 σ

/-- Relabeling coset atoms: `(Δρ)^φ = Δ'ρ'` iff `ℓ ∈ Δ'ρ' ↔ ℓ * φ ∈ Δρ`. -/
theorem isoBy_obj_iff {C C' : LCoset N} {φ : Perm (Fin N)} :
    HFObj.IsoBy φ C.obj C'.obj ↔ ∀ ℓ, ℓ ∈ C'.carrier ↔ ℓ * φ ∈ C.carrier :=
  CanonTransporter.isoBy_coset_iff

/-- `relabel μ` realizes the image `(Δρ)^μ`. -/
theorem isoBy_obj_relabel (C : LCoset N) (μ : Perm (Fin N)) :
    HFObj.IsoBy μ C.obj (C.relabel μ).obj :=
  isoBy_obj_iff.2 fun _ => mem_carrier_relabel

/-- The automorphism group of a coset atom is its group: `Aut(Δρ) = Δ`. -/
theorem isoBy_obj_self_iff {C : LCoset N} {σ : Perm (Fin N)} :
    HFObj.IsoBy σ C.obj C.obj ↔ σ ∈ C.group := by
  rw [isoBy_obj_iff]
  constructor
  · intro h
    have := (h C.1).1 (rep_mem C)
    rwa [mem_carrier, inv_mul_cancel_left] at this
  · intro hσ ℓ
    refine ⟨fun hℓ => mul_mem_carrier hℓ hσ, fun hℓ => ?_⟩
    have := mul_mem_carrier hℓ (C.group.inv_mem hσ)
    rwa [mul_inv_cancel_right] at this

/-- Two labeling cosets related by `φ` (`C' = C^φ` as sets) have conjugate groups. -/
theorem mem_group_of_isoBy {C C' : LCoset N} {φ : Perm (Fin N)}
    (h : HFObj.IsoBy φ C.obj C'.obj) {σ : Perm (Fin N)} :
    σ ∈ C'.group ↔ φ⁻¹ * σ * φ ∈ C.group := by
  rw [isoBy_obj_iff] at h
  have hC' : C'.1 * φ ∈ C.carrier := (h C'.1).1 (rep_mem C')
  constructor
  · intro hσ
    have h₁ : C'.1 * σ * φ ∈ C.carrier := (h _).1 (mul_mem_carrier (rep_mem C') hσ)
    have := inv_mul_mem_group hC' h₁
    have e : (C'.1 * φ)⁻¹ * (C'.1 * σ * φ) = φ⁻¹ * σ * φ := by group
    rwa [e] at this
  · intro hσ
    have h₁ : C'.1 * φ * (φ⁻¹ * σ * φ) ∈ C.carrier := mul_mem_carrier hC' hσ
    have e : C'.1 * φ * (φ⁻¹ * σ * φ) = C'.1 * σ * φ := by group
    rw [e] at h₁
    have h₂ : C'.1 * σ ∈ C'.carrier := (h _).2 h₁
    have := inv_mul_mem_group (rep_mem C') h₂
    rwa [inv_mul_cancel_left] at this

end LCoset

/-! ### Sets of vertices, stabilizers and restrictions -/

section Vertices

variable {N : ℕ}

/-- The vertices of `A` in increasing order. -/
def vertexList (A : Finset (Fin N)) : List (Fin N) :=
  (List.finRange N).filter fun v => decide (v ∈ A)

theorem mem_vertexList {A : Finset (Fin N)} {v : Fin N} : v ∈ vertexList A ↔ v ∈ A := by
  simp [vertexList]

/-- A set of vertices as an object: `{v | v ∈ A}`. -/
def vsetObj (A : Finset (Fin N)) : HFObj N :=
  .set ((vertexList A).map .vertex)

/-- Relabeling a set of vertices: `A^φ = A'` iff `φ(A) = A'`. -/
theorem isoBy_vsetObj_iff {A A' : Finset (Fin N)} {φ : Perm (Fin N)} :
    HFObj.IsoBy φ (vsetObj A) (vsetObj A') ↔ A.map φ.toEmbedding = A' := by
  rw [vsetObj, vsetObj, CanonTransporter.isoBy_set_iff]
  simp only [List.mem_map, mem_vertexList, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, exists_exists_and_eq_and, CanonTransporter.isoBy_vertex_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    ext w
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨w', hw', e⟩ := h₁ v hv
      rwa [e]
    · intro hw
      exact h₂ w hw
  · rintro rfl
    refine ⟨fun v hv => ⟨φ v, Finset.mem_map_of_mem _ hv, rfl⟩, fun w hw => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
    exact ⟨v, hv, rfl⟩

@[simp]
theorem perm_apply_inv_apply (σ : Perm (Fin N)) (x : Fin N) : σ (σ⁻¹ x) = x :=
  Equiv.apply_symm_apply σ x

@[simp]
theorem perm_inv_apply_apply (σ : Perm (Fin N)) (x : Fin N) : σ⁻¹ (σ x) = x :=
  Equiv.symm_apply_apply σ x

/-- Membership in the image `σ(Y)`. -/
theorem mem_map_perm {Y : Finset (Fin N)} {σ : Perm (Fin N)} {v : Fin N} :
    v ∈ Y.map σ.toEmbedding ↔ σ⁻¹ v ∈ Y := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [Equiv.toEmbedding_apply, perm_inv_apply_apply]
  · intro h
    exact ⟨σ⁻¹ v, h, perm_apply_inv_apply σ v⟩

/-- Images compose: `(σ τ)(Y) = σ(τ(Y))`. -/
theorem map_perm_mul (Y : Finset (Fin N)) (σ τ : Perm (Fin N)) :
    Y.map (σ * τ).toEmbedding = (Y.map τ.toEmbedding).map σ.toEmbedding := by
  ext v
  simp only [mem_map_perm, mul_inv_rev, Perm.mul_apply]

theorem map_perm_one (Y : Finset (Fin N)) : Y.map (1 : Perm (Fin N)).toEmbedding = Y := by
  ext v
  rw [mem_map_perm, inv_one, Perm.one_apply]

/-- A permutation fixing `Y` setwise has an inverse fixing `Y` setwise. -/
theorem map_perm_inv_of_map_eq {Y : Finset (Fin N)} {σ : Perm (Fin N)}
    (h : Y.map σ.toEmbedding = Y) : Y.map σ⁻¹.toEmbedding = Y := by
  conv_lhs => rw [← h]
  rw [← map_perm_mul, inv_mul_cancel, map_perm_one]

theorem card_map_perm (Y : Finset (Fin N)) (σ : Perm (Fin N)) :
    (Y.map σ.toEmbedding).card = Y.card :=
  Finset.card_map _

/-- `G ≤ Stab(B)`: every element of `G` maps `B` into itself (hence onto itself). -/
def Stabilizes (G : Subgroup (Perm (Fin N))) (B : Finset (Fin N)) : Prop :=
  ∀ σ ∈ G, ∀ b ∈ B, σ b ∈ B

/-- An element of a group stabilizing `B` maps `B` onto itself. -/
theorem Stabilizes.map_eq {G : Subgroup (Perm (Fin N))} {B : Finset (Fin N)}
    (h : Stabilizes G B) {σ : Perm (Fin N)} (hσ : σ ∈ G) : B.map σ.toEmbedding = B := by
  refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) (by rw [Finset.card_map])
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hw
  exact h σ hσ b hb

theorem Stabilizes.mono {G H : Subgroup (Perm (Fin N))} {B : Finset (Fin N)}
    (h : Stabilizes G B) (hle : H ≤ G) : Stabilizes H B :=
  fun σ hσ => h σ (hle hσ)

theorem stabilizes_iff_map_eq {G : Subgroup (Perm (Fin N))} {B : Finset (Fin N)} :
    Stabilizes G B ↔ ∀ σ ∈ G, B.map σ.toEmbedding = B := by
  refine ⟨fun h σ hσ => h.map_eq hσ, fun h σ hσ b hb => ?_⟩
  rw [← h σ hσ]
  exact Finset.mem_map_of_mem _ hb

/-- `C|_B = C'|_B`: the restrictions to `B` of the labelings of two cosets agree as sets of maps
`B → Fin N` ([SW19]'s `Θτ|_B = Θ'τ'|_B`). -/
def RestrEq (C C' : LCoset N) (B : Finset (Fin N)) : Prop :=
  (∀ ℓ ∈ C.carrier, ∃ ℓ' ∈ C'.carrier, ∀ b ∈ B, ℓ b = ℓ' b) ∧
    ∀ ℓ' ∈ C'.carrier, ∃ ℓ ∈ C.carrier, ∀ b ∈ B, ℓ b = ℓ' b

end Vertices

/-! ### Instances and their objects -/

/-- An instance of CL_Hyper (Lemma 12): the hypergraph `K = {(Δᵢρᵢ, Sᵢ)}` (a list, read as a set)
and the focus `A`. -/
structure HyperInst (N : ℕ) where
  /-- The pairs `(Δᵢρᵢ, Sᵢ)`. -/
  K : List (LCoset N × Finset (Fin N))
  /-- The focus `A`. -/
  A : Finset (Fin N)

/-- An instance of CL_Set (Lemma 15): `L = {(Δᵢρᵢ, Θᵢτᵢ)}` (a list, read as a set) and the
parameters `A` (the focus) and `C`. -/
structure SetInst (N : ℕ) where
  /-- The pairs `(Δᵢρᵢ, Θᵢτᵢ)`. -/
  L : List (LCoset N × LCoset N)
  /-- The focus `A`. -/
  A : Finset (Fin N)
  /-- The parameter `C`. -/
  C : Finset (Fin N)

section Embeddings

variable {N n : ℕ}

/-- CL_Point: the vertex `v`. -/
def pointEmb (v : Fin N) : HFObj N := .vertex v

/-- The matched pair `(ṽ_a, v_a)` of the diagonal matching over `Fin (n + n)`: `ṽ_a` in the second
block `Ṽ`, `v_a` in the first block `V`. -/
def diagPair (n : ℕ) (a : Fin n) : HFObj (n + n) :=
  .tuple [.vertex (Fin.natAdd n a), .vertex (Fin.castAdd n a)]

/-- CL_Match on the diagonal: the matching `diag(A) = {(ṽ_a, v_a) | a ∈ A}`. -/
def diagEmb (A : Finset (Fin n)) : HFObj (n + n) :=
  .set ((vertexList A).map (diagPair n))

/-- CL_Int: the labeling coset `Θτ`. -/
def intEmb (T : LCoset N) : HFObj N := T.obj

/-- A hyperedge with its coset: the pair `(Δᵢρᵢ, Sᵢ)`. -/
def hyperEdge (p : LCoset N × Finset (Fin N)) : HFObj N :=
  .tuple [p.1.obj, vsetObj p.2]

/-- CL_Hyper: the object `(K, A)`. -/
def hyperEmb (x : HyperInst N) : HFObj N :=
  .tuple [.set (x.K.map hyperEdge), vsetObj x.A]

/-- A pair of labeling cosets `(Δᵢρᵢ, Θᵢτᵢ)`. -/
def setPair (p : LCoset N × LCoset N) : HFObj N :=
  .tuple [p.1.obj, p.2.obj]

/-- CL_Set: the object `(L, A, C)`. -/
def setEmb (x : SetInst N) : HFObj N :=
  .tuple [.set (x.L.map setPair), vsetObj x.A, vsetObj x.C]

/-- CL_Object: the object itself. -/
def objEmb (X : HFObj N) : HFObj N := X

end Embeddings

section Validity

variable {N n : ℕ}

/-- The second block `Ṽ` of `Fin (n + n)`. -/
def tildeV (n : ℕ) : Finset (Fin (n + n)) := Finset.univ.map (Fin.natAddEmb n)

/-- A subset of the first block `V` of `Fin (n + n)`. -/
def liftV (A : Finset (Fin n)) : Finset (Fin (n + n)) := A.map (Fin.castAddEmb n)

/-- CL_Point has no precondition. -/
def pointValid (_ : Fin N) (_ : LCoset N) : Prop := True

/-- CL_Match on the diagonal: `Δ ≤ Stab(V₁, A)` with `V₁ = Ṽ` (Lemma 5). -/
def diagValid (A : Finset (Fin n)) (D : LCoset (n + n)) : Prop :=
  Stabilizes D.group (tildeV n) ∧ Stabilizes D.group (liftV A)

/-- CL_Int has no precondition. -/
def intValid (_ _ : LCoset N) : Prop := True

/-- CL_Hyper: `Δ ≤ Stab(A)` and Condition (A), `Sᵢ ∩ A ≠ Sⱼ ∩ A` for `i ≠ j` (Lemma 12). -/
def hyperValid (x : HyperInst N) (D : LCoset N) : Prop :=
  Stabilizes D.group x.A ∧ ∀ i j : Fin x.K.length, i ≠ j → x.K[i].2 ∩ x.A ≠ x.K[j].2 ∩ x.A

/-- CL_Set: `Θᵢ ≤ Stab(A, C)`, Condition (C) `Θᵢτᵢ|_C = Θⱼτⱼ|_C`, and Condition (AC)
`Θᵢτᵢ|_{A∪C} ≠ Θⱼτⱼ|_{A∪C}` for `i ≠ j` (Lemma 15). It does not involve the allowed labelings. -/
def setValid (x : SetInst N) (_ : LCoset N) : Prop :=
  (∀ p ∈ x.L, Stabilizes p.2.group x.A ∧ Stabilizes p.2.group x.C) ∧
    (∀ p ∈ x.L, ∀ q ∈ x.L, RestrEq p.2 q.2 x.C) ∧
    ∀ i j : Fin x.L.length, i ≠ j → ¬RestrEq x.L[i].2 x.L[j].2 (x.A ∪ x.C)

/-- CL_Object has no precondition. -/
def objValid (_ : HFObj N) (_ : LCoset N) : Prop := True

end Validity

/-! ### Pairs `(X, Δρ)` and their automorphisms -/

section Pairs

variable {N : ℕ}

/-- Relabeling a pair `(X, Δρ)`: componentwise. -/
theorem isoBy_pair_iff {φ : Perm (Fin N)} {X Y : HFObj N} {D D' : LCoset N} :
    HFObj.IsoBy φ (HFObj.pair X D.1 D.2) (HFObj.pair Y D'.1 D'.2) ↔
      HFObj.IsoBy φ X Y ∧ HFObj.IsoBy φ D.obj D'.obj := by
  rw [HFObj.pair, HFObj.pair, CanonTransporter.isoBy_tuple_iff, List.forall₂_cons,
    List.forall₂_cons]
  exact ⟨fun ⟨h₁, h₂, _⟩ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, h₂, List.Forall₂.nil⟩⟩

/-- `Aut((X, Δρ)) = Aut(X) ∩ Δ`. -/
theorem mem_aut_pair_iff {X : HFObj N} {D : LCoset N} {σ : Perm (Fin N)} :
    σ ∈ HFObj.aut (HFObj.pair X D.1 D.2) ↔ HFObj.IsoBy σ X X ∧ σ ∈ D.group := by
  rw [HFObj.mem_aut, isoBy_pair_iff, LCoset.isoBy_obj_self_iff]

theorem aut_pair_le_group (X : HFObj N) (D : LCoset N) :
    HFObj.aut (HFObj.pair X D.1 D.2) ≤ D.group :=
  fun _ hσ => (mem_aut_pair_iff.1 hσ).2

theorem aut_pair_le_aut (X : HFObj N) (D : LCoset N) :
    HFObj.aut (HFObj.pair X D.1 D.2) ≤ HFObj.aut X :=
  fun _ hσ => (mem_aut_pair_iff.1 hσ).1

end Pairs

/-! ### Canonical labeling functions -/

section IsCL

variable {N : ℕ}

/-- **Canonical labeling functions** ([SW19], Sec. 3) for the objects `(emb x, D)` with
`Valid x D`: (CL1) and (CL2) in exactly the shape of `CanonLabelingOracle`'s `iso_invariant` and
`aut_coset`, with `run X ρ S` replaced by `f x (ρ, S)`. (CL1) is required between valid instances
only. -/
structure IsCL {I : Type*} (emb : I → HFObj N) (Valid : I → LCoset N → Prop)
    (f : I → LCoset N → LCoset N) : Prop where
  /-- (CL1) Isomorphism invariance: if relabeling by `φ` carries `(emb x, D)` to `(emb y, D')`,
  then `f x D` is `f y D'` composed with `φ`. -/
  iso_invariant : ∀ (φ : Perm (Fin N)) (x y : I) (D D' : LCoset N), Valid x D → Valid y D' →
    HFObj.IsoBy φ (HFObj.pair (emb x) D.1 D.2) (HFObj.pair (emb y) D'.1 D'.2) →
    ∀ ℓ, ℓ ∈ (f x D).carrier ↔ ℓ * φ⁻¹ ∈ (f y D').carrier
  /-- (CL2) The output is `π · Aut((emb x, D))` for some `π` in it. -/
  aut_coset : ∀ (x : I) (D : LCoset N), Valid x D → ∃ π ∈ (f x D).carrier, ∀ ℓ,
    ℓ ∈ (f x D).carrier ↔ π⁻¹ * ℓ ∈ HFObj.aut (HFObj.pair (emb x) D.1 D.2)

namespace IsCL

variable {I : Type*} {emb : I → HFObj N} {Valid : I → LCoset N → Prop}
  {f : I → LCoset N → LCoset N}

/-- (CL2) holds at every element `π` of the output ("for some (and thus for all) `π ∈ Λ`"). -/
theorem mem_iff_of_mem (hf : IsCL emb Valid f) {x : I} {D : LCoset N} (hv : Valid x D)
    {π : Perm (Fin N)} (hπ : π ∈ (f x D).carrier) (ℓ : Perm (Fin N)) :
    ℓ ∈ (f x D).carrier ↔ π⁻¹ * ℓ ∈ HFObj.aut (HFObj.pair (emb x) D.1 D.2) := by
  obtain ⟨π₀, -, h⟩ := hf.aut_coset x D hv
  rw [h] at hπ ⊢
  set G := HFObj.aut (HFObj.pair (emb x) D.1 D.2)
  constructor
  · intro hl
    have := G.mul_mem (G.inv_mem hπ) hl
    rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
  · intro hl
    have := G.mul_mem hπ hl
    rwa [mul_assoc, mul_inv_cancel_left] at this

/-- Two labelings of the output differ by an automorphism of `(emb x, D)`. -/
theorem inv_mul_mem_aut (hf : IsCL emb Valid f) {x : I} {D : LCoset N} (hv : Valid x D)
    {ℓ ℓ' : Perm (Fin N)} (hℓ : ℓ ∈ (f x D).carrier) (hℓ' : ℓ' ∈ (f x D).carrier) :
    ℓ⁻¹ * ℓ' ∈ HFObj.aut (HFObj.pair (emb x) D.1 D.2) :=
  (hf.mem_iff_of_mem hv hℓ ℓ').1 hℓ'

/-- The group of the output is `Aut((emb x, D))`. -/
theorem group_eq (hf : IsCL emb Valid f) {x : I} {D : LCoset N} (hv : Valid x D) :
    (f x D).group = HFObj.aut (HFObj.pair (emb x) D.1 D.2) := by
  ext σ
  have h := hf.mem_iff_of_mem hv (LCoset.rep_mem (f x D)) ((f x D).1 * σ)
  rw [inv_mul_cancel_left] at h
  rw [← h]
  exact ⟨fun hσ => LCoset.mul_mem_carrier (LCoset.rep_mem _) hσ, fun hσ => by
    have := LCoset.inv_mul_mem_group (LCoset.rep_mem _) hσ
    rwa [inv_mul_cancel_left] at this⟩

/-- The group of the output is contained in the group of the allowed labelings. -/
theorem group_le (hf : IsCL emb Valid f) {x : I} {D : LCoset N} (hv : Valid x D) :
    (f x D).group ≤ D.group :=
  (hf.group_eq hv).le.trans (aut_pair_le_group _ _)

/-- A canonical labeling function on a domain is one on every smaller domain. -/
theorem mono (hf : IsCL emb Valid f) {Valid' : I → LCoset N → Prop}
    (h : ∀ x D, Valid' x D → Valid x D) : IsCL emb Valid' f :=
  ⟨fun φ x y D D' hx hy hxy => hf.iso_invariant φ x y D D' (h x D hx) (h y D' hy) hxy,
    fun x D hx => hf.aut_coset x D (h x D hx)⟩

/-- Only the output sets of labelings matter. -/
theorem congr (hf : IsCL emb Valid f) {g : I → LCoset N → LCoset N}
    (h : ∀ x D, Valid x D → (g x D).carrier = (f x D).carrier) : IsCL emb Valid g := by
  refine ⟨fun φ x y D D' hx hy hxy ℓ => ?_, fun x D hx => ?_⟩
  · rw [h x D hx, h y D' hy]
    exact hf.iso_invariant φ x y D D' hx hy hxy ℓ
  · rw [h x D hx]
    exact hf.aut_coset x D hx

end IsCL

/-- **The specification is satisfiable**: for every embedding there is a canonical labeling
function (relabeling each pair onto a chosen representative of its orbit under relabelings, as in
`CanonLabelingOracle.nonempty`; not computable, and without the running time of [SW19]). -/
theorem exists_isCL {I : Type*} (emb : I → HFObj N) (Valid : I → LCoset N → Prop) :
    ∃ f : I → LCoset N → LCoset N, IsCL emb Valid f := by
  classical
  have rep : ∀ (P : HFObj N),
      ∃ π, HFObj.IsoBy π P (Quotient.mk (HFObj.relabelSetoid N) P).out := by
    intro P
    obtain ⟨φ, h⟩ := Quotient.mk_out (s := HFObj.relabelSetoid N) P
    exact ⟨φ⁻¹, h.symm⟩
  have key : ∀ {P c : HFObj N} {π : Perm (Fin N)}, HFObj.IsoBy π P c →
      ∀ ℓ, π⁻¹ * ℓ ∈ HFObj.aut P ↔ HFObj.IsoBy ℓ P c := by
    intro P c π hπ ℓ
    refine ⟨fun h => ?_, fun h => h.trans hπ.symm⟩
    have h' := HFObj.IsoBy.trans h hπ
    rwa [mul_inv_cancel_left] at h'
  refine ⟨fun x D => (Classical.choose (rep (HFObj.pair (emb x) D.1 D.2)),
    (Finset.univ.filter (· ∈ HFObj.aut (HFObj.pair (emb x) D.1 D.2))).toList), ?_, ?_⟩
  · intro φ x y D D' _ _ h ℓ
    simp only [LCoset.carrier, labelingCoset, Set.mem_ofPred_eq, closureList_toList_filter_mem]
    rw [key (Classical.choose_spec (rep _)), key (Classical.choose_spec (rep _)),
      Quotient.sound (s := HFObj.relabelSetoid N) ⟨φ, h⟩]
    refine ⟨fun hl => h.symm.trans hl, fun hl => ?_⟩
    have hl' := h.trans hl
    rwa [inv_mul_cancel_right] at hl'
  · intro x D _
    refine ⟨_, LCoset.rep_mem _, fun ℓ => ?_⟩
    simp only [LCoset.carrier, labelingCoset, Set.mem_ofPred_eq, closureList_toList_filter_mem]

/-- **The oracle of [SW19]**: a canonical labeling of all objects, for every ground set, is a
`CanonLabelingOracle`; its fields are the two fields of `IsCL`. -/
def toOracle (f : ∀ {N : ℕ}, HFObj N → LCoset N → LCoset N)
    (hf : ∀ N : ℕ, IsCL (N := N) objEmb objValid f) : CanonLabelingOracle where
  run X ρ S := f X (ρ, S)
  iso_invariant φ X Y ρ ρ' S S' h :=
    (hf _).iso_invariant φ X Y (ρ, S) (ρ', S') trivial trivial h
  aut_coset X ρ S := (hf _).aut_coset X (ρ, S) trivial

/-- The oracle runs the given function. -/
theorem toOracle_run (f : ∀ {N : ℕ}, HFObj N → LCoset N → LCoset N)
    (hf : ∀ N : ℕ, IsCL (N := N) objEmb objValid f) {N : ℕ} (X : HFObj N) (ρ : Perm (Fin N))
    (S : List (Perm (Fin N))) : (toOracle f hf).run X ρ S = f X (ρ, S) :=
  rfl

end IsCL

end ShortestVectorLIP.Algorithm.SW19
