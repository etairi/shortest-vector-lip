import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import ShortestVectorLIP.Groups.AltRecognition.Lemma61

/-!
# The `k`-set case of the alternating-group recognition

This module proves the completeness of the search used in the `k`-set case of the
alternating-group recognition, in the implementation of [LST26, Thm. 2.11] for alternating
quotients by W. M. Kantor, *Polynomial-time algorithms for finding elements of prime order and
Sylow subgroups*, J. Algorithms 6 (1985) 478–514 [Kan85b], §7.

## The search and why Kantor's Case 1 is replaced

In [Kan85b, §7, Case 1], `G ≅ A_m` acts on the `k`-sets of an `m`-set `Z`, `G_x` is the stabilizer
of a `k`-set `K` (`k < m/2`), and Kantor picks a `k`-set `K'` with `|K ∩ K'| = 1` and claims: "the
only proper subgroups of `G` properly containing `G_{{x,y}}` are the stabilizer of `K ∩ K'`, the
stabilizer of `K ∪ K'`, and the intersection of these groups" (`G_{{x,y}}` is the setwise
stabilizer of `{x, y}`, `y` the point with stabilizer `Stab(K')`). **This claim is false for
`k ≥ 2`**: writing `K = {p} ∪ A`, `K' = {p} ∪ B`, every element of `G_{{x,y}}` fixes or swaps `K`
and `K'`, so it stabilizes `K Δ K' = A ∪ B`; the stabilizer of `A ∪ B` contains elements moving
`p` (for `m - 2k + 2 ≥ 3`), so it is a fourth such subgroup (source error E4 of the plan,
`Scope-KL90-v2.md` §6). The conclusion Kantor draws from it survives,
but we use a different, Jordan-based argument, for the search of E. M. Luks, *Computing the
composition factors of a permutation group in polynomial time*, Combinatorica 7 (1987), §5,
Step 5: fix `x`, run over all `y, z, w ∈ X`, form `H = ⟨G_x ∩ G_y, G_z ∩ G_w⟩`, and test
`|G : H| = m`. Soundness of any found `H` is checked by the algorithm (`G` simple, so the action
on `G/H` is faithful of degree `m`); this file proves that some `y, z, w` succeed.

## Main results

* `pairStab K L`: `Stab(K) ∩ Stab(L) ∩ Alt(α)` (as a subgroup of `Sym(α)`).
* `exists_pairStab_sup_eq`: for a `k`-set `K` with `1 ≤ k`, `2k + 1 ≤ m`, `m ≥ 5`, and
  (`2k + 2 ≤ m` or `k ≥ 4`), there are `k`-sets `L, K', L'` and a point `i` with
  `⟨pairStab K L, pairStab K' L'⟩ = Stab(i) ∩ Alt(α)`.
* `exists_index_sup_inf_stabilizer_eq_card`: the transported statement: if `ψ : G ≅ Alt(α)` and
  `ψ(G_x) = Stab(K) ∩ Alt(α)`, there are `y, z, w ∈ X` with
  `|G : ⟨G_x ∩ G_y, G_z ∩ G_w⟩| = m`.
* `kantor_alt_kset_or_partition`: combined with Kantor's Lemma 6.1 (`kantor_lemma61_alt`): if
  `G ≅ A_m` acts primitively and faithfully on `X` with `|G| > 80 |X|³`, then either the search
  above succeeds, or `ψ(G_x)` is the stabilizer in `Alt(α)` of an equal partition.

## Proof of `exists_pairStab_sup_eq`

Pick `i ∈ K`, `j ∉ K`, and put `I = K ∖ {i}`, `L = I ∪ {j}`. Every element of `pairStab K L`
stabilizes `K ∖ L = {i}`, and `pairStab K L` contains every 3-cycle supported in one atom of the
pair `K, L` (`threeCycleClosed_pairStab`), e.g. in `R = (K ∪ {j})ᶜ` or in `I`.
* If `2k + 2 ≤ m`: let `T ⊆ R` with `|T| = k`, `j' ∈ T`, `K' = (T ∖ {j'}) ∪ {i}`, `L' = T`. Then
  `R ∪ R' = {i}ᶜ` for `R' = (T ∪ {i})ᶜ`, `R ∩ R' ≠ ∅` and `|R| = |R'| = m - k - 1 ≥ 3`.
* If `m = 2k + 1` and `k ≥ 4`: let `j' ∈ I`, `I' ⊆ R` with `|I'| = k - 1`, `K' = I' ∪ {i}`,
  `L' = I' ∪ {j'}`, `R' = (I' ∪ {i, j'})ᶜ`. Then `R ∪ R' ∪ I = {i}ᶜ`, `|R ∩ R'| = 1`,
  `|R| = |R'| = k`, and `I ∖ {j'} ⊆ R'`.
In both cases `ThreeCycleClosed.union` gives every 3-cycle fixing `i`, hence (with
`ThreeCycleClosed.mem_of_apply_eq`) all of `Stab(i) ∩ Alt(α)`.
-/

namespace ShortestVectorLIP

namespace AltRecognition

open Equiv Equiv.Perm MulAction

open scoped Pointwise

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Pair stabilizers -/

/-- `Stab(K) ∩ Stab(L) ∩ Alt(α)`, as a subgroup of `Sym(α)`. -/
def pairStab (K L : Set α) : Subgroup (Perm α) :=
  (stabilizer (Perm α) K ⊓ alternatingGroup α) ⊓ (stabilizer (Perm α) L ⊓ alternatingGroup α)

omit [Fintype α] [DecidableEq α] in
/-- A permutation fixing every point outside `T` maps `T` into itself. -/
theorem apply_mem_of_forall_notMem_apply_eq {c : Perm α} {T : Set α}
    (hfix : ∀ x, x ∉ T → c x = x) {y : α} (hy : y ∈ T) : c y ∈ T := by
  by_contra h
  have := c.injective (hfix _ h)
  rw [this] at h
  exact h hy

omit [Fintype α] [DecidableEq α] in
/-- A permutation supported in `T` stabilizes every set `K` with `T ⊆ K` or `T ⊆ Kᶜ`. -/
theorem mem_stabilizer_of_forall_notMem_apply_eq {c : Perm α} {T K : Set α}
    (hfix : ∀ x, x ∉ T → c x = x) (hTK : T ⊆ K ∨ T ⊆ Kᶜ) : c ∈ stabilizer (Perm α) K := by
  rw [mem_stabilizer_set]
  intro y
  rw [Perm.smul_def]
  by_cases hy : y ∈ T
  · have hcy := apply_mem_of_forall_notMem_apply_eq hfix hy
    rcases hTK with h | h
    · exact iff_of_true (h hcy) (h hy)
    · exact iff_of_false (h hcy) (h hy)
  · rw [hfix y hy]

/-- `pairStab K L` contains every 3-cycle supported in an atom of the pair `K, L`. -/
theorem threeCycleClosed_pairStab {K L T : Set α} (hK : T ⊆ K ∨ T ⊆ Kᶜ)
    (hL : T ⊆ L ∨ T ⊆ Lᶜ) : ThreeCycleClosed (pairStab K L) T := by
  intro c hc hfix
  have hA := hc.mem_alternatingGroup
  exact ⟨⟨mem_stabilizer_of_forall_notMem_apply_eq hfix hK, hA⟩,
    ⟨mem_stabilizer_of_forall_notMem_apply_eq hfix hL, hA⟩⟩

/-- If `K ∖ L = {i}`, every element of `pairStab K L` fixes `i`. -/
theorem pairStab_le_stabilizer {K L : Set α} {i : α} (h : K \ L = {i}) :
    pairStab K L ≤ stabilizer (Perm α) i ⊓ alternatingGroup α := by
  intro g hg
  obtain ⟨⟨hK, hA⟩, ⟨hL, -⟩⟩ := hg
  have hK' : g • K = K := hK
  have hL' : g • L = L := hL
  refine ⟨?_, hA⟩
  show g • i = i
  have : g • (K \ L) = K \ L := by rw [Set.smul_set_sdiff, hK', hL']
  rwa [h, Set.smul_set_singleton, Set.singleton_eq_singleton_iff] at this

/-- If `K ∖ L = K' ∖ L' = {i}` and `⟨pairStab K L, pairStab K' L'⟩` contains every 3-cycle fixing
`i`, then it is the stabilizer of `i` in `Alt(α)`. -/
theorem pairStab_sup_eq_of_threeCycleClosed {K L K' L' : Set α} {i : α} (h : K \ L = {i})
    (h' : K' \ L' = {i}) (hcl : ThreeCycleClosed (pairStab K L ⊔ pairStab K' L') {i}ᶜ) :
    pairStab K L ⊔ pairStab K' L' = stabilizer (Perm α) i ⊓ alternatingGroup α := by
  refine le_antisymm (sup_le (pairStab_le_stabilizer h) (pairStab_le_stabilizer h')) ?_
  intro g hg
  obtain ⟨hgi, hgA⟩ := hg
  have hgi' : g • i = i := hgi
  rw [Perm.smul_def] at hgi'
  exact hcl.mem_of_apply_eq hgA hgi'

/-! ### The two configurations -/

omit [DecidableEq α] in
/-- A finset with fewer than `|α|` elements misses a point. -/
theorem exists_notMem_of_card_lt (s : Finset α) (h : s.card < Fintype.card α) : ∃ y, y ∉ s := by
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := s) (t := Finset.univ)
    (by rwa [Finset.card_univ])
  exact ⟨y, hy⟩

omit [Fintype α] in
/-- The common data: `i ∈ K`, `j ∉ K`, `L = (K ∖ {i}) ∪ {j}`, with `K ∖ L = {i}`. -/
theorem coe_sdiff_insert_erase {K : Finset α} {i j : α} (hi : i ∈ K) (hj : j ∉ K) :
    (K : Set α) \ ((insert j (K.erase i) : Finset α) : Set α) = {i} := by
  ext y
  simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, Finset.mem_insert,
    Finset.mem_erase]
  constructor
  · rintro ⟨hyK, hyL⟩
    by_contra hyi
    exact hyL (Or.inr ⟨hyi, hyK⟩)
  · rintro rfl
    exact ⟨hi, fun h => h.elim (fun h => hj (h ▸ hi)) (fun h => h.1 rfl)⟩

/-- Configuration for `2k + 2 ≤ m`. -/
theorem exists_pairStab_sup_eq_of_two_mul_add_two_le (K : Finset α) (hk : 1 ≤ K.card)
    (hm : 2 * K.card + 2 ≤ Fintype.card α) (h5 : 5 ≤ Fintype.card α) :
    ∃ (L K' L' : Finset α) (i : α), L.card = K.card ∧ K'.card = K.card ∧ L'.card = K.card ∧
      pairStab (K : Set α) L ⊔ pairStab (K' : Set α) L' =
        stabilizer (Perm α) i ⊓ alternatingGroup α := by
  set k := K.card with hkdef
  clear_value k
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  obtain ⟨j, hj⟩ := exists_notMem_of_card_lt K (by omega)
  have hjK : (insert j K).card = k + 1 := by rw [Finset.card_insert_of_notMem hj, hkdef]
  have hRcard : (insert j K)ᶜ.card = Fintype.card α - (k + 1) := by
    rw [Finset.card_compl, hjK]
  obtain ⟨T, hTR, hTk⟩ := Finset.exists_subset_card_eq (s := (insert j K)ᶜ) (n := k)
    (by rw [hRcard]; omega)
  obtain ⟨j', hj'⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hTnot : ∀ y ∈ T, y ∉ insert j K := fun y hy => Finset.mem_compl.mp (hTR hy)
  have hiT : i ∉ T := fun h => hTnot i h (Finset.mem_insert_of_mem hi)
  set L := insert j (K.erase i) with hL
  set K' := insert i (T.erase j') with hK'
  have hLcard : L.card = k := by
    rw [hL, Finset.card_insert_of_notMem (fun h => hj (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hi]
    omega
  have hK'card : K'.card = k := by
    rw [hK', Finset.card_insert_of_notMem (fun h => hiT (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hj']
    omega
  refine ⟨L, K', T, i, hLcard, hK'card, hTk, ?_⟩
  have h1 : (K : Set α) \ L = {i} := coe_sdiff_insert_erase hi hj
  have h2 : (K' : Set α) \ T = {i} := by
    ext y
    simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, hK', Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨hy, hyT⟩
      exact hy.elim id fun h => absurd h.2 hyT
    · rintro rfl
      exact ⟨Or.inl rfl, hiT⟩
  apply pairStab_sup_eq_of_threeCycleClosed h1 h2
  -- the two big atoms
  set R₁ : Set α := (((insert j K)ᶜ : Finset α) : Set α) with hR₁
  set R₂ : Set α := (((insert i T)ᶜ : Finset α) : Set α) with hR₂
  have hc₁ : ThreeCycleClosed (pairStab (K : Set α) L) R₁ := by
    refine threeCycleClosed_pairStab (Or.inr fun y hy => ?_) (Or.inr fun y hy => ?_)
    · simp only [hR₁, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        not_or] at hy ⊢
      exact hy.2
    · simp only [hR₁, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        not_or, hL, Finset.mem_erase] at hy ⊢
      exact ⟨hy.1, fun h => hy.2 h.2⟩
  have hc₂ : ThreeCycleClosed (pairStab (K' : Set α) T) R₂ := by
    refine threeCycleClosed_pairStab (Or.inr fun y hy => ?_) (Or.inr fun y hy => ?_)
    · simp only [hR₂, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        not_or, hK', Finset.mem_erase] at hy ⊢
      exact ⟨hy.1, fun h => hy.2 h.2⟩
    · simp only [hR₂, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        not_or] at hy ⊢
      exact hy.2
  have hiTcard : (insert i T).card = k + 1 := by rw [Finset.card_insert_of_notMem hiT, hTk]
  have hR₁card : 3 ≤ R₁.ncard := by
    rw [hR₁, Set.ncard_coe_finset, hRcard]; omega
  have hR₂card : 3 ≤ R₂.ncard := by
    rw [hR₂, Set.ncard_coe_finset, Finset.card_compl, hiTcard]; omega
  have hR₁₂ : (R₁ ∩ R₂).Nonempty := by
    have hcard : (insert j K ∪ T).card < Fintype.card α := by
      have := Finset.card_union_le (insert j K) T
      omega
    obtain ⟨y, hy⟩ := exists_notMem_of_card_lt _ hcard
    have hy1 : y ∉ insert j K := fun h => hy (Finset.mem_union_left _ h)
    have hyT : y ∉ T := fun h => hy (Finset.mem_union_right _ h)
    refine ⟨y, ?_, ?_⟩
    · simp only [hR₁, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
      exact hy1
    · simp only [hR₂, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        not_or]
      exact ⟨fun h => hy1 (h ▸ Finset.mem_insert_of_mem hi), hyT⟩
  have hU : R₁ ∪ R₂ = {i}ᶜ := by
    ext y
    simp only [hR₁, hR₂, Finset.coe_compl, Set.mem_union, Set.mem_compl_iff, Finset.mem_coe,
      Set.mem_singleton_iff]
    constructor
    · rintro (h | h) rfl
      · exact h (Finset.mem_insert_of_mem hi)
      · exact h (Finset.mem_insert_self _ _)
    · intro hyi
      by_cases hy : y ∈ insert j K
      · right
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact hyi h
        · exact hTnot y h hy
      · exact Or.inl hy
  rw [← hU]
  exact (hc₁.mono le_sup_left).union (hc₂.mono le_sup_right) hR₁card hR₂card hR₁₂

/-- Configuration for `m = 2k + 1`, `k ≥ 4` (in fact for `2k + 1 ≤ m`, `k ≥ 4`). -/
theorem exists_pairStab_sup_eq_of_four_le (K : Finset α) (hk : 4 ≤ K.card)
    (hm : 2 * K.card + 1 ≤ Fintype.card α) :
    ∃ (L K' L' : Finset α) (i : α), L.card = K.card ∧ K'.card = K.card ∧ L'.card = K.card ∧
      pairStab (K : Set α) L ⊔ pairStab (K' : Set α) L' =
        stabilizer (Perm α) i ⊓ alternatingGroup α := by
  set k := K.card with hkdef
  clear_value k
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  obtain ⟨j, hj⟩ := exists_notMem_of_card_lt K (by omega)
  have hjK : (insert j K).card = k + 1 := by rw [Finset.card_insert_of_notMem hj, hkdef]
  have hRcard : (insert j K)ᶜ.card = Fintype.card α - (k + 1) := by
    rw [Finset.card_compl, hjK]
  have hIcard : (K.erase i).card = k - 1 := by rw [Finset.card_erase_of_mem hi, hkdef]
  obtain ⟨j', hj'⟩ := Finset.card_pos.mp (by omega : 0 < (K.erase i).card)
  have hj'i : j' ≠ i := Finset.ne_of_mem_erase hj'
  have hj'K : j' ∈ K := Finset.mem_of_mem_erase hj'
  obtain ⟨I', hI'R, hI'k⟩ := Finset.exists_subset_card_eq (s := (insert j K)ᶜ) (n := k - 1)
    (by rw [hRcard]; omega)
  have hI'not : ∀ y ∈ I', y ∉ insert j K := fun y hy => Finset.mem_compl.mp (hI'R hy)
  have hiI' : i ∉ I' := fun h => hI'not i h (Finset.mem_insert_of_mem hi)
  have hj'I' : j' ∉ I' := fun h => hI'not j' h (Finset.mem_insert_of_mem hj'K)
  set L := insert j (K.erase i) with hL
  set K' := insert i I' with hK'
  set L' := insert j' I' with hL'
  have hLcard : L.card = k := by
    rw [hL, Finset.card_insert_of_notMem (fun h => hj (Finset.mem_of_mem_erase h)), hIcard]
    omega
  have hK'card : K'.card = k := by
    rw [hK', Finset.card_insert_of_notMem hiI', hI'k]; omega
  have hL'card : L'.card = k := by
    rw [hL', Finset.card_insert_of_notMem hj'I', hI'k]; omega
  refine ⟨L, K', L', i, hLcard, hK'card, hL'card, ?_⟩
  have h1 : (K : Set α) \ L = {i} := coe_sdiff_insert_erase hi hj
  have h2 : (K' : Set α) \ L' = {i} := by
    ext y
    simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, hK', hL', Finset.mem_insert,
      not_or]
    constructor
    · rintro ⟨hy, -, hyI'⟩
      exact hy.elim id fun h => absurd h hyI'
    · rintro rfl
      exact ⟨Or.inl rfl, Ne.symm hj'i, hiI'⟩
  apply pairStab_sup_eq_of_threeCycleClosed h1 h2
  set R₁ : Set α := (((insert j K)ᶜ : Finset α) : Set α) with hR₁
  set R₂ : Set α := (((insert i L')ᶜ : Finset α) : Set α) with hR₂
  set I₁ : Set α := ((K.erase i : Finset α) : Set α) with hI₁
  have hc₁ : ThreeCycleClosed (pairStab (K : Set α) L) R₁ := by
    refine threeCycleClosed_pairStab (Or.inr fun y hy => ?_) (Or.inr fun y hy => ?_)
    · simp only [hR₁, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        not_or] at hy ⊢
      exact hy.2
    · simp only [hR₁, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        not_or, hL, Finset.mem_erase] at hy ⊢
      exact ⟨hy.1, fun h => hy.2 h.2⟩
  have hc₃ : ThreeCycleClosed (pairStab (K : Set α) L) I₁ := by
    refine threeCycleClosed_pairStab (Or.inl fun y hy => ?_) (Or.inl fun y hy => ?_)
    · exact Finset.mem_of_mem_erase hy
    · exact Finset.mem_insert_of_mem hy
  have hc₂ : ThreeCycleClosed (pairStab (K' : Set α) L') R₂ := by
    refine threeCycleClosed_pairStab (Or.inr fun y hy => ?_) (Or.inr fun y hy => ?_)
    · simp only [hR₂, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        not_or, hK', hL'] at hy ⊢
      exact ⟨hy.1, hy.2.2⟩
    · simp only [hR₂, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
        not_or] at hy ⊢
      exact hy.2
  have hiL' : i ∉ L' := by
    rw [hL', Finset.mem_insert, not_or]; exact ⟨Ne.symm hj'i, hiI'⟩
  have hiL'card : (insert i L').card = k + 1 := by rw [Finset.card_insert_of_notMem hiL', hL'card]
  have hR₁card : 3 ≤ R₁.ncard := by
    rw [hR₁, Set.ncard_coe_finset, hRcard]; omega
  have hR₂card : 3 ≤ R₂.ncard := by
    rw [hR₂, Set.ncard_coe_finset, Finset.card_compl, hiL'card]; omega
  have hI₁card : 3 ≤ I₁.ncard := by
    rw [hI₁, Set.ncard_coe_finset, hIcard]; omega
  have hR₁₂ : (R₁ ∩ R₂).Nonempty := by
    have hsub : insert j K ∪ insert i L' ⊆ insert j K ∪ I' := by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_insert, hL'] at hy ⊢
      rcases hy with h | h | h | h
      · exact Or.inl h
      · exact Or.inl (Or.inr (h ▸ hi))
      · exact Or.inl (Or.inr (h ▸ hj'K))
      · exact Or.inr h
    have hcard : (insert j K ∪ insert i L').card < Fintype.card α := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (insert j K) I'
      omega
    obtain ⟨y, hy⟩ := exists_notMem_of_card_lt _ hcard
    refine ⟨y, ?_, ?_⟩
    · simp only [hR₁, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
      exact fun h => hy (Finset.mem_union_left _ h)
    · simp only [hR₂, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
      exact fun h => hy (Finset.mem_union_right _ h)
  have hc₁₂ := (hc₁.mono le_sup_left).union (hc₂.mono le_sup_right) hR₁card hR₂card hR₁₂
  have hR₁₂card : 3 ≤ (R₁ ∪ R₂).ncard := hR₁card.trans (Set.ncard_le_ncard Set.subset_union_left)
  have hmeet : ((R₁ ∪ R₂) ∩ I₁).Nonempty := by
    obtain ⟨y, hy, hyj'⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < I₁.ncard) j'
    refine ⟨y, Or.inr ?_, hy⟩
    have hyK : y ∈ K := Finset.mem_of_mem_erase hy
    have hyi : y ≠ i := Finset.ne_of_mem_erase hy
    simp only [hR₂, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
      not_or, hL']
    exact ⟨hyi, hyj', fun h => hI'not y h (Finset.mem_insert_of_mem hyK)⟩
  have hU : R₁ ∪ R₂ ∪ I₁ = {i}ᶜ := by
    ext y
    simp only [hR₁, hR₂, hI₁, Finset.coe_compl, Set.mem_union, Set.mem_compl_iff,
      Finset.mem_coe, Set.mem_singleton_iff, Finset.mem_erase]
    constructor
    · rintro ((h | h) | h) rfl
      · exact h (Finset.mem_insert_of_mem hi)
      · exact h (Finset.mem_insert_self _ _)
      · exact h.1 rfl
    · intro hyi
      by_cases hyK : y ∈ K
      · exact Or.inr ⟨hyi, hyK⟩
      · by_cases hyj : y = j
        · left; right
          rw [Finset.mem_insert, hL', Finset.mem_insert, not_or, not_or]
          refine ⟨hyi, fun h => hyK (h ▸ hj'K), fun h => hI'not y h ?_⟩
          rw [hyj]; exact Finset.mem_insert_self _ _
        · left; left
          rw [Finset.mem_insert, not_or]
          exact ⟨hyj, hyK⟩
  rw [← hU]
  exact (hc₁₂.union (hc₃.mono le_sup_left) hR₁₂card hI₁card hmeet)

/-- **Two pair stabilizers generate a point stabilizer.** For a `k`-set `K` with `1 ≤ k`,
`2k + 1 ≤ m`, `m ≥ 5` and (`2k + 2 ≤ m` or `k ≥ 4`), there are `k`-sets `L, K', L'` and a point
`i` with `⟨Stab(K) ∩ Stab(L), Stab(K') ∩ Stab(L')⟩ ∩ Alt(α) = Stab(i) ∩ Alt(α)`. -/
theorem exists_pairStab_sup_eq (K : Finset α) (hk : 1 ≤ K.card)
    (hm : 2 * K.card + 1 ≤ Fintype.card α) (h5 : 5 ≤ Fintype.card α)
    (hC : 2 * K.card + 2 ≤ Fintype.card α ∨ 4 ≤ K.card) :
    ∃ (L K' L' : Finset α) (i : α), L.card = K.card ∧ K'.card = K.card ∧ L'.card = K.card ∧
      pairStab (K : Set α) L ⊔ pairStab (K' : Set α) L' =
        stabilizer (Perm α) i ⊓ alternatingGroup α := by
  rcases hC with hC | hC
  · exact exists_pairStab_sup_eq_of_two_mul_add_two_le K hk hC h5
  · exact exists_pairStab_sup_eq_of_four_le K hC hm

/-! ### Transport to an abstract group -/

/-- `Alt(α)` is transitive on the `k`-subsets of `α`, for `k + 2 ≤ |α|`. -/
theorem exists_mem_alternatingGroup_smul_eq (K L : Finset α) (h : K.card = L.card)
    (hL : L.card + 2 ≤ Fintype.card α) :
    ∃ σ ∈ alternatingGroup α, σ • (K : Set α) = L := by
  obtain ⟨σ, hσ⟩ := (Set.powersetCard.isPretransitive (α := α) (n := L.card)).exists_smul_eq
    ⟨K, Set.powersetCard.mem_iff.mpr h⟩ ⟨L, Set.powersetCard.mem_iff.mpr rfl⟩
  have hσK : σ • (K : Set α) = L := by
    have := congrArg Subtype.val hσ
    simp only [Set.powersetCard.coe_smul] at this
    rw [← Finset.coe_smul_finset, this]
  rcases Int.units_eq_one_or (sign σ) with hs | hs
  · exact ⟨σ, hs, hσK⟩
  · obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, a ∉ L ∧ b ∉ L ∧ a ≠ b := by
      have h2 : 1 < Lᶜ.card := by rw [Finset.card_compl]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
      exact ⟨a, b, Finset.mem_compl.mp ha, Finset.mem_compl.mp hb, hab⟩
    have hτ : swap a b ∈ stabilizer (Perm α) (L : Set α) := by
      refine mem_stabilizer_of_forall_notMem_apply_eq (T := {a, b}) (fun x hx => ?_)
        (Or.inr fun y hy => ?_)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
        exact swap_apply_of_ne_of_ne hx.1 hx.2
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact ha
        · exact hb
    refine ⟨swap a b * σ, ?_, ?_⟩
    · rw [mem_alternatingGroup, sign_mul, sign_swap hab, hs]
      rfl
    · rw [mul_smul, hσK]
      exact mem_stabilizer_iff.mp hτ

section Transport

variable {G X : Type*} [Group G] [MulAction G X]

/-- If `ψ(G_x) = Stab(K) ∩ Alt(α)`, then `ψ(G_{g x}) = Stab(ψ(g) K) ∩ Alt(α)`. -/
theorem map_stabilizer_smul_eq (ψ : G →* Perm α) (hrange : ψ.range = alternatingGroup α)
    {x : X} {K : Set α}
    (hx : (stabilizer G x).map ψ = stabilizer (Perm α) K ⊓ alternatingGroup α) (g : G) :
    (stabilizer G (g • x)).map ψ = stabilizer (Perm α) (ψ g • K) ⊓ alternatingGroup α := by
  have hσ : ψ g ∈ alternatingGroup α := hrange ▸ ⟨g, rfl⟩
  have hcomp : ψ.comp (MulAut.conj g).toMonoidHom = (MulAut.conj (ψ g)).toMonoidHom.comp ψ := by
    ext h
    simp [map_mul, map_inv]
  rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.map_map, hcomp, ← Subgroup.map_map, hx]
  ext τ
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, Subgroup.mem_inf, Subgroup.mem_inf,
    mem_stabilizer_iff, mem_stabilizer_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [mul_smul, mul_smul] at h1
      calc τ • ψ g • K = ψ g • ((ψ g)⁻¹ • τ • ψ g • K) := by rw [smul_inv_smul]
        _ = ψ g • K := by rw [h1]
    · have := (alternatingGroup α).mul_mem ((alternatingGroup α).mul_mem hσ h2)
        ((alternatingGroup α).inv_mem hσ)
      simpa [mul_assoc] using this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (alternatingGroup α).mul_mem ((alternatingGroup α).mul_mem
      ((alternatingGroup α).inv_mem hσ) h2) hσ⟩
    rw [mul_smul, mul_smul, h1, inv_smul_smul]

/-- If `ψ(H) = Stab(i) ∩ Alt(α)` for `ψ : G ≅ Alt(α)`, then `|G : H| = |α|`. -/
theorem index_eq_card_of_map_eq_stabilizer (ψ : G →* Perm α) (hψ : Function.Injective ψ)
    (hrange : ψ.range = alternatingGroup α) (H : Subgroup G) (i : α) (h3 : 3 ≤ Fintype.card α)
    (hmap : H.map ψ = stabilizer (Perm α) i ⊓ alternatingGroup α) :
    H.index = Fintype.card α := by
  have hGfin : Finite G := Finite.of_injective ψ hψ
  have hGcard : Nat.card G = Nat.card (alternatingGroup α) := by
    rw [← hrange]
    exact Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv
  -- `|Alt(α)| = m · |Stab(i) ∩ Alt(α)|`
  have hstab : (stabilizer (alternatingGroup α) i).map (alternatingGroup α).subtype =
      stabilizer (Perm α) i ⊓ alternatingGroup α := by
    ext τ
    simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_inf, mem_stabilizer_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨ha, a.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨τ, h2⟩, h1, rfl⟩
  have hAcard : Nat.card (alternatingGroup α) =
      Fintype.card α * Nat.card ↥(stabilizer (Perm α) i ⊓ alternatingGroup α) := by
    have : IsPretransitive (alternatingGroup α) α :=
      alternatingGroup.isPretransitive_of_three_le_card α (by rw [Nat.card_eq_fintype_card]; omega)
    have h1 := (stabilizer (alternatingGroup α) i).index_mul_card
    rw [index_stabilizer_of_transitive, Nat.card_eq_fintype_card] at h1
    rw [← hstab, Subgroup.card_map_of_injective (alternatingGroup α).subtype_injective, h1]
  have hHcard : Nat.card H = Nat.card ↥(stabilizer (Perm α) i ⊓ alternatingGroup α) := by
    rw [← hmap, Subgroup.card_map_of_injective hψ]
  have h1 := H.index_mul_card
  have hpos : 0 < Nat.card H := Nat.card_pos
  rw [hGcard, hAcard, ← hHcard] at h1
  exact Nat.eq_of_mul_eq_mul_right hpos h1

/-- **The `k`-set search succeeds.** Let `ψ : G →* Sym(α)` be injective with image `Alt(α)`, and
let `ψ(G_x) = Stab(K) ∩ Alt(α)` for a `k`-set `K` with `1 ≤ k`, `2k + 1 ≤ m`, `m ≥ 5` and
(`2k + 2 ≤ m` or `k ≥ 4`). Then there are `y, z, w ∈ X` with
`|G : ⟨G_x ∩ G_y, G_z ∩ G_w⟩| = m`. -/
theorem exists_index_sup_inf_stabilizer_eq_card (ψ : G →* Perm α) (hψ : Function.Injective ψ)
    (hrange : ψ.range = alternatingGroup α) (x : X) (K : Finset α) (hk : 1 ≤ K.card)
    (hm : 2 * K.card + 1 ≤ Fintype.card α) (h5 : 5 ≤ Fintype.card α)
    (hC : 2 * K.card + 2 ≤ Fintype.card α ∨ 4 ≤ K.card)
    (hx : (stabilizer G x).map ψ = stabilizer (Perm α) (K : Set α) ⊓ alternatingGroup α) :
    ∃ y z w : X, ((stabilizer G x ⊓ stabilizer G y) ⊔
      (stabilizer G z ⊓ stabilizer G w)).index = Fintype.card α := by
  obtain ⟨L, K', L', i, hL, hK', hL', heq⟩ := exists_pairStab_sup_eq K hk hm h5 hC
  obtain ⟨σ₁, hσ₁A, hσ₁⟩ := exists_mem_alternatingGroup_smul_eq K L hL.symm (by omega)
  obtain ⟨σ₂, hσ₂A, hσ₂⟩ := exists_mem_alternatingGroup_smul_eq K K' hK'.symm (by omega)
  obtain ⟨σ₃, hσ₃A, hσ₃⟩ := exists_mem_alternatingGroup_smul_eq K L' hL'.symm (by omega)
  rw [← hrange] at hσ₁A hσ₂A hσ₃A
  obtain ⟨g₁, hg₁⟩ := hσ₁A
  obtain ⟨g₂, hg₂⟩ := hσ₂A
  obtain ⟨g₃, hg₃⟩ := hσ₃A
  refine ⟨g₁ • x, g₂ • x, g₃ • x, ?_⟩
  set H := (stabilizer G x ⊓ stabilizer G (g₁ • x)) ⊔
    (stabilizer G (g₂ • x) ⊓ stabilizer G (g₃ • x)) with hH
  have hmap : H.map ψ = stabilizer (Perm α) i ⊓ alternatingGroup α := by
    rw [hH, Subgroup.map_sup, Subgroup.map_inf_eq _ _ _ hψ, Subgroup.map_inf_eq _ _ _ hψ,
      map_stabilizer_smul_eq ψ hrange hx, map_stabilizer_smul_eq ψ hrange hx,
      map_stabilizer_smul_eq ψ hrange hx, hg₁, hg₂, hg₃, hσ₁, hσ₂, hσ₃, hx]
    exact heq
  exact index_eq_card_of_map_eq_stabilizer ψ hψ hrange H i (by omega) hmap

/-- **Kantor's Lemma 6.1 with the `k`-set search.** Let `G` act primitively and faithfully on a
finite set `X`, let `ψ : G →* Sym(α)` be injective with image `Alt(α)`, and suppose
`|G| > 80 |X|³`. Then for every `x ∈ X`, either there are `y, z, w ∈ X` with
`|G : ⟨G_x ∩ G_y, G_z ∩ G_w⟩| = m` (the `k`-set case), or `ψ(G_x)` is the stabilizer in `Alt(α)` of
a partition of `α` into blocks of equal size `k`, `2 ≤ k < m` (the partition case). -/
theorem kantor_alt_kset_or_partition [Finite X] [IsPreprimitive G X] [FaithfulSMul G X]
    (ψ : G →* Perm α) (hψ : Function.Injective ψ) (hrange : ψ.range = alternatingGroup α)
    (hbig : 80 * Nat.card X ^ 3 < Nat.card G) (x : X) :
    (∃ y z w : X, ((stabilizer G x ⊓ stabilizer G y) ⊔
        (stabilizer G z ⊓ stabilizer G w)).index = Fintype.card α) ∨
      (∃ (P : Set (Set α)) (k : ℕ), IsEqPartition P k ∧
        (stabilizer G x).map ψ = stabilizer (Perm α) P ⊓ alternatingGroup α) := by
  obtain ⟨h7, hK | hP⟩ := kantor_lemma61_alt ψ hψ hrange hbig x
  · obtain ⟨K, hk, hkm, hx⟩ := hK
    left
    refine exists_index_sup_inf_stabilizer_eq_card ψ hψ hrange x K hk (by omega) (by omega) ?_ hx
    by_contra hC
    push Not at hC
    -- then `m = 7` and `k = 3`, and `|X| ≥ 7` contradicts `|G| > 80 |X|³`
    have hm7 : Fintype.card α = 7 := by omega
    have hGfin : Finite G := Finite.of_injective ψ hψ
    have hGcard : Nat.card G = 2520 := by
      have h1 : Nat.card G = Nat.card (alternatingGroup α) := by
        rw [← hrange]
        exact Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv
      have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      rw [h1, nat_card_alternatingGroup, Nat.card_eq_fintype_card, hm7]
      decide
    have hinj : Nat.card G ≤ Nat.card (Perm X) :=
      Nat.card_le_card_of_injective (MulAction.toPermHom G X) MulAction.toPerm_injective
    rw [Nat.card_perm] at hinj
    have hX7 : 7 ≤ Nat.card X := by
      by_contra hlt
      have : (Nat.card X).factorial ≤ (6 : ℕ).factorial := Nat.factorial_le (by omega)
      have h6 : (6 : ℕ).factorial = 720 := by decide
      omega
    have : 80 * 7 ^ 3 ≤ 80 * Nat.card X ^ 3 := Nat.mul_le_mul_left 80 (Nat.pow_le_pow_left hX7 3)
    omega
  · exact Or.inr hP

end Transport

end AltRecognition

end ShortestVectorLIP
