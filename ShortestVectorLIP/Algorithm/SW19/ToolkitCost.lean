import ShortestVectorLIP.Algorithm.SW19.Toolkit

/-!
# [SW19]: cost facts of the coset toolkit (M9, F1, for F8)

Bounds on the functions of `Algorithm/SW19/Toolkit.lean` that the cost analysis needs (plan §6,
E7 and E8; stage F8).

## Generator counts (plan §6, E7)

Every generator list of an output coset is pruned, so it has at most `log₂ |G| ≤ N²` entries
(`length_prune_le_mul`, from `PermGroup.length_prune_le` and `PermGroup.log_card_le`):
`length_merge_snd_le`, `length_branches_snd_le`, `length_liftLabel_snd_le`,
`length_liftRestr_snd_le`, and `length_double_snd_le` (`(N + N)²` on the doubled ground set). The
generators of a branch are the conjugates of one pruned list.

## The number of branches

For `Δ ≤ Stab(A)` and `B ⊆ ρ(A)` (in the transitive cases `B = half D A`), the representative `c.1`
of a branch pulls `B` back to a `|B|`-subset of `A`
(`branches_preimage_mem_powersetCard`), and distinct branches give distinct subsets
(`nodup_map_branches_preimage`). Hence `|branches D B| ≤ C(|A|, |B|) ≤ 2^{|A|}`
(`length_branches_le_choose`, `length_branches_le_two_pow`). These facts follow from
`BranchesSpec` alone (`map_inv_rep_mem_powersetCard`, `nodup_map_inv_rep`,
`length_le_choose_of_branchesSpec`).

## Sizes of the lists the loops range over

* `merge`: `PermGroup.prune` makes one oracle call per entry of `mergeGens l`, which has at most
  `Σ_{c ∈ l} (|c.2| + 1)` entries (`length_mergeGens_le`).
* `branches`: the breadth-first search on sets only appends (`PairStabilizer.actIter_eq_append`),
  so every intermediate list is a prefix of the orbit list; the orbit list has at most
  `C(N, |Y|) ≤ 2^N` entries in general (`length_subsetOrbit_le`, `length_subsetOrbit_le_two_pow`)
  and as many entries as there are branches (`length_branches`), hence at most `C(|A|, |B|)` in
  the transitive cases (`length_subsetOrbit_le_choose`). The Schreier generators, pruned with one
  oracle call each, number `|orbit| · |Δ-generators|` (`length_actSchreierOf_subsetAct`). The
  programs evaluated (the transversal programs of the orbit list, for the branch representatives
  and conjugations, and the Schreier generator programs) have at most `2 |orbit|` and
  `4 |orbit| + 4` instructions, by the bounds for `actOrbit` with an arbitrary action in
  `Cost/PointFilterClosedTailSizes.lean` (`WordRAM.PointFilterClosed.progLe_actOrbit`,
  `WordRAM.PointFilterClosed.length_actSchreierProg_le`), which are not re-proved here.
* `liftLabel`, `liftRestr`: the transposition lists have at most `N²` entries
  (`length_swapsBy_le`), so the lists pruned have at most `N²` and `|C.2| + N²` entries
  (`length_liftRestr_gens_le`).
* `double`: the list pruned has `|D.2| + |T.2|` entries (`length_doubleGens`).
* `restrEqTest`: `CanonTransporter.cosetEqTest` makes one oracle call for the representatives and
  one per generator of the two lifted restrictions, at most `1 + 2N²` calls
  (`length_liftRestr_snd_le`).
* `half`, `minOrbit`: the label scan `vertexList` has at most `N` entries
  (`length_vertexList_le`), and the orbit list of `PermGroup.orbitTransversal` at most `N`
  (`PermGroup.length_orbitTransversal_le`).
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

variable {N : ℕ}

/-! ### Generator counts -/

/-- A pruned list of permutations of `Fin N` has at most `N²` entries. -/
theorem length_prune_le_mul (O : MembershipOracle) (L : List (Perm (Fin N))) :
    (PermGroup.prune O L).length ≤ N * N :=
  (PermGroup.length_prune_le O L).trans (PermGroup.log_card_le _)

/-- The merged coset has at most `N²` generators. -/
theorem length_merge_snd_le (O : MembershipOracle) (l : List (LCoset N)) :
    (merge O l).2.length ≤ N * N := by
  cases l with
  | nil => simp [merge]
  | cons c rest => exact length_prune_le_mul O _

/-- Every branch has at most `N²` generators. -/
theorem length_branches_snd_le (O : MembershipOracle) (D : LCoset N) (B : Finset (Fin N))
    {c : LCoset N} (hc : c ∈ branches O D B) : c.2.length ≤ N * N := by
  simp only [branches] at hc
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hc
  rw [branchOf, List.length_map]
  exact length_prune_le_mul O _

/-- The lifted labeling coset has at most `N²` generators. -/
theorem length_liftLabel_snd_le (O : MembershipOracle) (S : Finset (Fin N)) :
    (liftLabel O S).2.length ≤ N * N :=
  length_prune_le_mul O _

/-- The lifted restriction has at most `N²` generators. -/
theorem length_liftRestr_snd_le (O : MembershipOracle) (C : LCoset N) (B : Finset (Fin N)) :
    (liftRestr O C B).2.length ≤ N * N :=
  length_prune_le_mul O _

/-- The doubled coset has at most `(N + N)²` generators. -/
theorem length_double_snd_le (O : MembershipOracle) (T D : LCoset N) :
    (double O T D).2.length ≤ (N + N) * (N + N) :=
  length_prune_le_mul O _

/-! ### The number of branches -/

section NumBranches

variable {br : ∀ {N : ℕ}, LCoset N → Finset (Fin N) → List (LCoset N)}

/-- For a branch function meeting `BranchesSpec`, `Δ ≤ Stab(A)` and `B ⊆ ρ(A)`: the
representative of a branch pulls `B` back to a `|B|`-subset of `A`. -/
theorem map_inv_rep_mem_powersetCard (hbr : BranchesSpec br) {D : LCoset N}
    {A B : Finset (Fin N)} (hA : Stabilizes D.group A) (hB : B ⊆ A.map D.1.toEmbedding)
    {c : LCoset N} (hc : c ∈ br D B) : B.map c.1⁻¹.toEmbedding ∈ A.powersetCard B.card := by
  have hcD : D.1⁻¹ * c.1 ∈ D.group := ((hbr N D B).1 c hc).1
  rw [Finset.mem_powersetCard, card_map_perm]
  refine ⟨fun v hv => ?_, rfl⟩
  rw [mem_map_perm, inv_inv] at hv
  have h1 := hB hv
  rw [mem_map_perm] at h1
  have := hA (D.1⁻¹ * c.1)⁻¹ (D.group.inv_mem hcD) _ h1
  simpa [Perm.mul_apply] using this

/-- For a branch function meeting `BranchesSpec`, distinct branches pull `B` back to distinct
sets. -/
theorem nodup_map_inv_rep (hbr : BranchesSpec br) (D : LCoset N) (B : Finset (Fin N)) :
    ((br D B).map fun c => B.map c.1⁻¹.toEmbedding).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (hbr N D B).2.2

/-- For a branch function meeting `BranchesSpec`, `Δ ≤ Stab(A)` and `B ⊆ ρ(A)`: there are at
most `C(|A|, |B|)` branches. -/
theorem length_le_choose_of_branchesSpec (hbr : BranchesSpec br) {D : LCoset N}
    {A B : Finset (Fin N)} (hA : Stabilizes D.group A) (hB : B ⊆ A.map D.1.toEmbedding) :
    (br D B).length ≤ A.card.choose B.card := by
  have hnd := nodup_map_inv_rep hbr D B
  calc (br D B).length = ((br D B).map fun c => B.map c.1⁻¹.toEmbedding).length :=
        (List.length_map _).symm
    _ = ((br D B).map fun c => B.map c.1⁻¹.toEmbedding).toFinset.card :=
        (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (A.powersetCard B.card).card := Finset.card_le_card fun Y hY => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hY)
        exact map_inv_rep_mem_powersetCard hbr hA hB hc
    _ = A.card.choose B.card := Finset.card_powersetCard _ _

end NumBranches

/-- **Distinct branches have distinct `|B|`-subsets** `c.1⁻¹(B)` of `A`, for `Δ ≤ Stab(A)` and
`B ⊆ ρ(A)`: membership. -/
theorem branches_preimage_mem_powersetCard (O : MembershipOracle) {D : LCoset N}
    {A B : Finset (Fin N)} (hA : Stabilizes D.group A) (hB : B ⊆ A.map D.1.toEmbedding)
    {c : LCoset N} (hc : c ∈ branches O D B) : B.map c.1⁻¹.toEmbedding ∈ A.powersetCard B.card :=
  map_inv_rep_mem_powersetCard (branchesSpec_branches O) hA hB hc

/-- **Distinct branches have distinct `|B|`-subsets** `c.1⁻¹(B)`: distinctness. -/
theorem nodup_map_branches_preimage (O : MembershipOracle) (D : LCoset N) (B : Finset (Fin N)) :
    ((branches O D B).map fun c => B.map c.1⁻¹.toEmbedding).Nodup :=
  nodup_map_inv_rep (branchesSpec_branches O) D B

/-- For `Δ ≤ Stab(A)` and `B ⊆ ρ(A)` there are at most `C(|A|, |B|)` branches. -/
theorem length_branches_le_choose (O : MembershipOracle) {D : LCoset N} {A B : Finset (Fin N)}
    (hA : Stabilizes D.group A) (hB : B ⊆ A.map D.1.toEmbedding) :
    (branches O D B).length ≤ A.card.choose B.card :=
  length_le_choose_of_branchesSpec (branchesSpec_branches O) hA hB

/-- For `Δ ≤ Stab(A)` and `B ⊆ ρ(A)` there are at most `2^{|A|}` branches. -/
theorem length_branches_le_two_pow (O : MembershipOracle) {D : LCoset N} {A B : Finset (Fin N)}
    (hA : Stabilizes D.group A) (hB : B ⊆ A.map D.1.toEmbedding) :
    (branches O D B).length ≤ 2 ^ A.card :=
  (length_branches_le_choose O hA hB).trans (Nat.choose_le_two_pow _ _)

/-! ### Sizes of the lists the loops range over -/

/-- The list pruned by `merge` has at most `Σ_{c ∈ l} (|c.2| + 1)` entries. -/
theorem length_mergeGens_le (l : List (LCoset N)) :
    (mergeGens l).length ≤ (l.map fun c => c.2.length + 1).sum := by
  cases l with
  | nil => simp [mergeGens]
  | cons c rest =>
    simp only [mergeGens, List.length_append, List.length_flatMap, List.length_singleton,
      List.map_cons, List.sum_cons]
    omega

/-- The orbit list of a set `Y` has at most `C(N, |Y|)` entries. -/
theorem length_subsetOrbit_le (S : List (Perm (Fin N))) (Y : Finset (Fin N)) :
    (subsetOrbit S Y).length ≤ N.choose Y.card := by
  have hnd : ((subsetOrbit S Y).map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact pairwise_subsetOrbit S Y
  calc (subsetOrbit S Y).length = ((subsetOrbit S Y).map Prod.fst).length :=
        (List.length_map _).symm
    _ = ((subsetOrbit S Y).map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ ((Finset.univ : Finset (Fin N)).powersetCard Y.card).card :=
        Finset.card_le_card fun Z hZ => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hZ)
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [← map_eval_subsetOrbit he, card_map_perm]
    _ = N.choose Y.card := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The orbit list of a set has at most `2^N` entries. -/
theorem length_subsetOrbit_le_two_pow (S : List (Perm (Fin N))) (Y : Finset (Fin N)) :
    (subsetOrbit S Y).length ≤ 2 ^ N :=
  (length_subsetOrbit_le S Y).trans (Nat.choose_le_two_pow _ _)

/-- The orbit list that `branches` maps over has one entry per branch. -/
theorem length_branches (O : MembershipOracle) (D : LCoset N) (B : Finset (Fin N)) :
    (branches O D B).length = (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding)).length :=
  List.length_map _

/-- In the transitive cases (`Δ ≤ Stab(A)`, `B ⊆ ρ(A)`) the orbit list of `ρ⁻¹(B)` has at most
`C(|A|, |B|)` entries. -/
theorem length_subsetOrbit_le_choose (O : MembershipOracle) {D : LCoset N}
    {A B : Finset (Fin N)} (hA : Stabilizes D.group A) (hB : B ⊆ A.map D.1.toEmbedding) :
    (subsetOrbit D.2 (B.map D.1⁻¹.toEmbedding)).length ≤ A.card.choose B.card := by
  rw [← length_branches O]
  exact length_branches_le_choose O hA hB

/-- The Schreier generators of the action on sets, for an orbit list `L`, number `|L| · |S|`. -/
theorem length_actSchreierOf_subsetAct (S : List (Perm (Fin N)))
    (L : List (Finset (Fin N) × SLP)) :
    (PairStabilizer.actSchreierOf subsetAct subsetEqB S L).length = L.length * S.length := by
  simp only [PairStabilizer.actSchreierOf, List.length_flatMap, List.length_map,
    List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]

/-- The list pruned by `liftRestr` has at most `|C.2| + N²` entries. -/
theorem length_liftRestr_gens_le (C : LCoset N) (B : Finset (Fin N)) :
    (C.2 ++ swapsBy (restrKey B)).length ≤ C.2.length + N * N := by
  rw [List.length_append]
  have := length_swapsBy_le (restrKey B)
  omega

/-- The list pruned by `double` has `|D.2| + |T.2|` entries. -/
theorem length_doubleGens (T D : LCoset N) :
    (doubleGens T D).length = D.2.length + T.2.length := by
  simp only [doubleGens, List.length_append, List.length_map]

/-- The label scan `vertexList` has at most `N` entries. -/
theorem length_vertexList_le (A : Finset (Fin N)) : (vertexList A).length ≤ N := by
  rw [length_vertexList]
  simpa using Finset.card_le_univ A

end ShortestVectorLIP.Algorithm.SW19
