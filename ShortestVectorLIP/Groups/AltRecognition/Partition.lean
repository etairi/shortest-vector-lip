import ShortestVectorLIP.Groups.AltRecognition.KSet

/-!
# The partition case of the alternating-group recognition

This module proves the completeness of the search used in the partition case of the
alternating-group recognition, in the implementation of [LST26, Thm. 2.11] for alternating
quotients by W. M. Kantor, *Polynomial-time algorithms for finding elements of prime order and
Sylow subgroups*, J. Algorithms 6 (1985) 478–514 [Kan85b], §7.

## The search and why Kantor's Case 2 is replaced

In the partition case (conclusion (ii) of [Kan85b, Lemma 6.1], `kantor_lemma61_alt`), `G ≅ A_m`
and `G_x` is the stabilizer of a partition `P` of the `m`-set `α` into `l ≥ 2` blocks of size `k`.
Kantor's Case 2 (*Double-Pairing*, [Kan85b, pp. 494–495]) climbs a chain of overgroups
`G_{{x,y}} < H < H* < M = Stab(B₁ ∪ B₂)` and then applies Case 1 to the action on `G/M`; this needs
maximality statements for overgroups of Young-type subgroups, a separate construction for
`l = 4`, and (for `l = 2`, where Kantor's `H*` is the stabilizer of the trivial partition, i.e.
`G`) the fallback `H* = H` of *Pairing*. We use instead a search of the same kind as the `k`-set
search (`exists_index_sup_inf_stabilizer_eq_card`): fix `x`, run over all `y₁, …, y₅ ∈ X`, form
`H = (G_x ∩ G_{y₁} ∩ G_{y₂}) ⊔ (G_{y₃} ∩ G_{y₄} ∩ G_{y₅})` and test `|G : H| = m`. Soundness of a
found `H` is checked by the algorithm; this file proves that some `y₁, …, y₅` succeed whenever
`k ≥ 7`, for every `l ≥ 2` (no special cases `l = 2`, `l = 4`).

## Main results

* `triStab P i j j₂`: `Stab(P) ∩ Stab((i j)P) ∩ Stab((i j₂)P) ∩ Alt(α)`.
* `triStab_le`: for `k ≥ 3` and `j ≠ j₂` outside the block of `i`, `triStab P i j j₂` fixes `i`.
* `threeCycleClosed_triStab`: `triStab P i j j₂` contains every 3-cycle supported in a block of
  `P` and avoiding `i, j, j₂`.
* `exists_triStab_sup_eq`: for `k ≥ 7` there are `i, j, j₂, j', j₂'` and `σ` with
  `triStab P i j j₂ ⊔ triStab (σ P) i j' j₂' = Stab(i) ∩ Alt(α)`.
* `exists_index_triple_sup_eq_card_of_partition`: the transported statement: if `ψ : G ≅ Alt(α)`
  and `ψ(G_x) = Stab(P) ∩ Alt(α)` with `k ≥ 7`, there are `y₁, …, y₅ ∈ X` with
  `|G : (G_x ∩ G_{y₁} ∩ G_{y₂}) ⊔ (G_{y₃} ∩ G_{y₄} ∩ G_{y₅})| = m`.

## Proof of `exists_triStab_sup_eq`

*`triStab P i j j₂` fixes `i`.* For `g ∈ Stab(P) ∩ Stab((i j)P)` the cells `P(x) ∩ ((i j)P)(x)`
are permuted by `g`, and the cell of `x` is `{x}` exactly for `x ∈ {i, j}` (`k ≥ 3`). So
`g i ∈ {i, j}`, and likewise `g i ∈ {i, j₂}`; hence `g i = i`.

*Chaining.* Pick four points `j, j₂, j', j₂'` outside the block of `i`, a point `rep r` in each
block `B_r` (`r < l`) avoiding them and `i`, and let `σ` be the cycle
`rep 0 ↦ rep 1 ↦ ⋯ ↦ rep (l-1) ↦ rep 0`. Then `σ B_r ⊇ (B_r ∖ {rep r}) ∪ {rep (r+1)}`. The group
`H = triStab P i j j₂ ⊔ triStab (σ P) i j' j₂'` contains every 3-cycle supported in
`R_r = B_r ∖ {i, j, j₂}` or in `R'_r = σ B_r ∖ {i, j', j₂'}`; `R_r` meets `R'_r` and `R'_r` meets
`R_{r+1}` (in `rep (r+1)`), and these sets cover `α ∖ {i}`. With `ThreeCycleClosed.union` (through
`absorbSet`, the union of all 3-cycle closed sets of size `≥ 3` through a fixed point) `H`
contains every 3-cycle fixing `i`, so `H = Stab(i) ∩ Alt(α)`.
-/

namespace ShortestVectorLIP

namespace AltRecognition

open Equiv Equiv.Perm MulAction

open scoped Pointwise

/-! ### Equipartitions -/

namespace IsEqPartition

variable {α : Type*} [Fintype α] {P : Set (Set α)} {k : ℕ}

/-- Every point lies in a block. -/
theorem exists_mem (hP : IsEqPartition P k) (x : α) : ∃ b ∈ P, x ∈ b := by
  obtain ⟨b, ⟨hb, hx⟩, -⟩ := hP.1 x
  exact ⟨b, hb, hx⟩

/-- Two blocks with a common point are equal. -/
theorem eq_of_mem (hP : IsEqPartition P k) {b b' : Set α} (hb : b ∈ P) (hb' : b' ∈ P) {x : α}
    (hx : x ∈ b) (hx' : x ∈ b') : b = b' :=
  (hP.1 x).unique ⟨hb, hx⟩ ⟨hb', hx'⟩

/-- Every block has `k` points. -/
theorem ncard_eq (hP : IsEqPartition P k) {b : Set α} (hb : b ∈ P) : b.ncard = k :=
  hP.2.1 b hb

/-- The image of an equipartition under a permutation is an equipartition of the same shape. -/
theorem smul (hP : IsEqPartition P k) (σ : Perm α) : IsEqPartition (σ • P) k := by
  refine ⟨fun x => ?_, ?_, hP.2.2.1, hP.2.2.2⟩
  · obtain ⟨b, hb, hxb⟩ := hP.exists_mem (σ⁻¹ x)
    refine ⟨σ • b, ⟨Set.smul_mem_smul_set hb, ?_⟩, ?_⟩
    · rw [Set.mem_smul_set_iff_inv_smul_mem, Perm.smul_def]
      exact hxb
    · rintro b' ⟨hb', hxb'⟩
      obtain ⟨c, hc, rfl⟩ := Set.mem_smul_set.mp hb'
      rw [Set.mem_smul_set_iff_inv_smul_mem, Perm.smul_def] at hxb'
      rw [hP.eq_of_mem hc hb hxb' hxb]
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := Set.mem_smul_set.mp hb
    rw [Set.ncard_smul_set]
    exact hP.ncard_eq hc

/-- A permutation supported in a subset of a block stabilizes the partition. -/
theorem smul_eq_self_of_forall_notMem (hP : IsEqPartition P k) {b T : Set α} (hb : b ∈ P)
    (hT : T ⊆ b) {c : Perm α} (hfix : ∀ x, x ∉ T → c x = x) : c • P = P := by
  have hblk : ∀ B ∈ P, c • B = B := by
    intro B hB
    by_cases hBb : B = b
    · subst hBb
      exact mem_stabilizer_iff.mp (mem_stabilizer_of_forall_notMem_apply_eq hfix (Or.inl hT))
    · refine mem_stabilizer_iff.mp (mem_stabilizer_of_forall_notMem_apply_eq hfix (Or.inr ?_))
      intro y hy hyB
      exact hBb (hP.eq_of_mem hB hb hyB (hT hy))
  ext B
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨B', hB', rfl⟩
    rw [hblk B' hB']
    exact hB'
  · intro hB
    exact ⟨B, hB, hblk B hB⟩

variable [DecidableEq α]

/-- Some even permutation maps `P` to `τ P` (since `Stab(P)` contains a transposition). -/
theorem exists_mem_alternatingGroup_smul_eq (hP : IsEqPartition P k) (τ : Perm α) :
    ∃ σ ∈ alternatingGroup α, σ • P = τ • P := by
  rcases Int.units_eq_one_or (sign τ) with hs | hs
  · exact ⟨τ, hs, rfl⟩
  · have hne : Nonempty α := Fintype.card_pos_iff.mp (by have := hP.2.2.2; omega)
    obtain ⟨a⟩ := hne
    obtain ⟨b, hb, hab⟩ := hP.exists_mem a
    obtain ⟨a', ha'b, ha'a⟩ := Set.exists_ne_of_one_lt_ncard
      (by rw [hP.ncard_eq hb]; have := hP.2.2.1; omega) a
    have hsw : swap a a' • P = P := by
      refine hP.smul_eq_self_of_forall_notMem hb (T := {a, a'}) ?_ fun x hx => ?_
      · intro y hy
        rcases hy with rfl | hy
        · exact hab
        · rw [Set.mem_singleton_iff] at hy
          rw [hy]
          exact ha'b
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
        exact swap_apply_of_ne_of_ne hx.1 hx.2
    refine ⟨τ * swap a a', ?_, ?_⟩
    · rw [mem_alternatingGroup, sign_mul, sign_swap (Ne.symm ha'a), hs]
      rfl
    · rw [mul_smul, hsw]

end IsEqPartition

/-! ### Swapping two points of a partition -/

section Swap

variable {α : Type*} [Fintype α] [DecidableEq α] {P : Set (Set α)} {k : ℕ}

/-- The cell of `i` in the pair `P, (i j) P` is `{i}`, when `j` is outside the block of `i`. -/
theorem eq_of_mem_inter_swap (hP : IsEqPartition P k) {i j : α}
    (hij : ∀ b ∈ P, i ∈ b → j ∉ b) {b b' : Set α} (hb : b ∈ P) (hib : i ∈ b)
    (hb' : b' ∈ swap i j • P) (hib' : i ∈ b') {z : α} (hzb : z ∈ b) (hzb' : z ∈ b') : z = i := by
  obtain ⟨c, hc, rfl⟩ := Set.mem_smul_set.mp hb'
  rw [Set.mem_smul_set_iff_inv_smul_mem, swap_inv, Perm.smul_def, swap_apply_left] at hib'
  rw [Set.mem_smul_set_iff_inv_smul_mem, swap_inv, Perm.smul_def] at hzb'
  by_contra hzi
  by_cases hzj : z = j
  · subst hzj
    exact hij b hb hib hzb
  · rw [swap_apply_of_ne_of_ne hzi hzj] at hzb'
    have hcb : c = b := hP.eq_of_mem hc hb hzb' hzb
    subst hcb
    exact hij c hb hib hib'

/-- For `x ∉ {i, j}`, the cell of `x` in the pair `P, (i j) P` has a second point (`k ≥ 3`). -/
theorem exists_mem_inter_swap_ne (hP : IsEqPartition P k) (hk : 3 ≤ k) {i j : α}
    (hij : ∀ b ∈ P, i ∈ b → j ∉ b) {y : α} (hyi : y ≠ i) (hyj : y ≠ j) {b b' : Set α}
    (hb : b ∈ P) (hyb : y ∈ b) (hb' : b' ∈ swap i j • P) (hyb' : y ∈ b') :
    ∃ z ∈ b, z ∈ b' ∧ z ≠ y := by
  obtain ⟨c, hc, rfl⟩ := Set.mem_smul_set.mp hb'
  rw [Set.mem_smul_set_iff_inv_smul_mem, swap_inv, Perm.smul_def,
    swap_apply_of_ne_of_ne hyi hyj] at hyb'
  have hcb : c = b := hP.eq_of_mem hc hb hyb' hyb
  subst hcb
  have h3 : 3 ≤ c.ncard := by rw [hP.ncard_eq hc]; exact hk
  obtain ⟨d, hd, hdy, hdi, hdj⟩ : ∃ d ∈ c, d ≠ y ∧ d ≠ i ∧ d ≠ j := by
    by_cases hic : i ∈ c
    · obtain ⟨d, hd, hdy, hdi⟩ := exists_mem_ne_ne_of_three_le_ncard h3 y i
      exact ⟨d, hd, hdy, hdi, fun h => hij c hc hic (h ▸ hd)⟩
    · obtain ⟨d, hd, hdy, hdj⟩ := exists_mem_ne_ne_of_three_le_ncard h3 y j
      exact ⟨d, hd, hdy, fun h => hic (h ▸ hd), hdj⟩
  refine ⟨d, hd, ?_, hdy⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem, swap_inv, Perm.smul_def, swap_apply_of_ne_of_ne hdi hdj]
  exact hd

/-- An element of `Stab(P) ∩ Stab((i j) P)` maps `i` to `i` or to `j` (`k ≥ 3`, `j` outside the
block of `i`). -/
theorem apply_eq_or_of_mem_stabilizer (hP : IsEqPartition P k) (hk : 3 ≤ k) {i j : α}
    (hij : ∀ b ∈ P, i ∈ b → j ∉ b) {g : Perm α} (hg : g ∈ stabilizer (Perm α) P)
    (hg' : g ∈ stabilizer (Perm α) (swap i j • P)) : g i = i ∨ g i = j := by
  by_contra hne
  obtain ⟨hgi, hgj⟩ := not_or.mp hne
  obtain ⟨b, hb, hyb⟩ := hP.exists_mem (g i)
  obtain ⟨b', hb', hyb'⟩ := (hP.smul (swap i j)).exists_mem (g i)
  obtain ⟨z, hzb, hzb', hzy⟩ := exists_mem_inter_swap_ne hP hk hij hgi hgj hb hyb hb' hyb'
  have hgP : g⁻¹ • P = P := mem_stabilizer_iff.mp (inv_mem hg)
  have hgP' : g⁻¹ • (swap i j • P) = swap i j • P := mem_stabilizer_iff.mp (inv_mem hg')
  have h1 : g⁻¹ • b ∈ P := by
    have := Set.smul_mem_smul_set (a := g⁻¹) hb
    rwa [hgP] at this
  have h2 : g⁻¹ • b' ∈ swap i j • P := by
    have := Set.smul_mem_smul_set (a := g⁻¹) hb'
    rwa [hgP'] at this
  have hi1 : i ∈ g⁻¹ • b := by
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, Perm.smul_def]
    exact hyb
  have hi2 : i ∈ g⁻¹ • b' := by
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, Perm.smul_def]
    exact hyb'
  have hz := eq_of_mem_inter_swap hP hij h1 hi1 h2 hi2 (Set.smul_mem_smul_set hzb)
    (Set.smul_mem_smul_set hzb')
  apply hzy
  rw [← hz, Perm.smul_def]
  simp

end Swap

/-! ### Triple stabilizers -/

section TriStab

variable {α : Type*} [Fintype α] [DecidableEq α] {P : Set (Set α)} {k : ℕ}

/-- `Stab(P) ∩ Stab((i j) P) ∩ Stab((i j₂) P) ∩ Alt(α)`, as a subgroup of `Sym(α)`. -/
def triStab (P : Set (Set α)) (i j j₂ : α) : Subgroup (Perm α) :=
  stabilizer (Perm α) P ⊓ alternatingGroup α ⊓
    (stabilizer (Perm α) (swap i j • P) ⊓ alternatingGroup α) ⊓
    (stabilizer (Perm α) (swap i j₂ • P) ⊓ alternatingGroup α)

/-- **`triStab P i j j₂` fixes `i`** (`k ≥ 3`; `j ≠ j₂`, both outside the block of `i`). -/
theorem triStab_le (hP : IsEqPartition P k) (hk : 3 ≤ k) {i j j₂ : α}
    (hj : ∀ b ∈ P, i ∈ b → j ∉ b) (hj₂ : ∀ b ∈ P, i ∈ b → j₂ ∉ b) (hjj : j ≠ j₂) :
    triStab P i j j₂ ≤ stabilizer (Perm α) i ⊓ alternatingGroup α := by
  rintro g ⟨⟨⟨hgP, hgA⟩, ⟨hgQ, -⟩⟩, ⟨hgR, -⟩⟩
  refine ⟨?_, hgA⟩
  show g • i = i
  rw [Perm.smul_def]
  rcases apply_eq_or_of_mem_stabilizer hP hk hj hgP hgQ with h1 | h1
  · exact h1
  · rcases apply_eq_or_of_mem_stabilizer hP hk hj₂ hgP hgR with h2 | h2
    · exact h2
    · exact absurd (h1.symm.trans h2) hjj

/-- `triStab P i j j₂` contains every 3-cycle supported in a subset of a block avoiding
`i, j, j₂`. -/
theorem threeCycleClosed_triStab (hP : IsEqPartition P k) {i j j₂ : α} {b T : Set α}
    (hb : b ∈ P) (hT : T ⊆ b) (hi : i ∉ T) (hj : j ∉ T) (hj₂ : j₂ ∉ T) :
    ThreeCycleClosed (triStab P i j j₂) T := by
  intro c hc hfix
  have hA := hc.mem_alternatingGroup
  have hcP : c • P = P := hP.smul_eq_self_of_forall_notMem hb hT hfix
  have key : ∀ a, a ∉ T → c ∈ stabilizer (Perm α) (swap i a • P) := by
    intro a ha
    have hd : Commute c (swap i a) := Perm.Disjoint.commute fun x => by
      by_cases hx : x ∈ T
      · right
        exact swap_apply_of_ne_of_ne (fun h => hi (h ▸ hx)) (fun h => ha (h ▸ hx))
      · left
        exact hfix x hx
    rw [mem_stabilizer_iff, smul_smul, hd.eq, mul_smul, hcP]
  exact ⟨⟨⟨hcP, hA⟩, ⟨key j hj, hA⟩⟩, ⟨key j₂ hj₂, hA⟩⟩

end TriStab

/-! ### Absorbing 3-cycle closed sets -/

section Absorb

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The union of all 3-cycle closed sets (for `H`) with at least three points containing `p`. -/
def absorbSet (H : Subgroup (Perm α)) (p : α) : Set α :=
  {x | ∃ V : Set α, ThreeCycleClosed H V ∧ 3 ≤ V.ncard ∧ p ∈ V ∧ x ∈ V}

/-- A 3-cycle closed set with at least three points meeting `absorbSet H p` lies in it. -/
theorem subset_absorbSet {H : Subgroup (Perm α)} {p : α} {V : Set α}
    (hV : ThreeCycleClosed H V) (h3 : 3 ≤ V.ncard) (hmeet : (V ∩ absorbSet H p).Nonempty) :
    V ⊆ absorbSet H p := by
  obtain ⟨q, hqV, U, hU, hU3, hpU, hqU⟩ := hmeet
  intro x hx
  exact ⟨V ∪ U, hV.union hU h3 hU3 ⟨q, hqV, hqU⟩,
    h3.trans (Set.ncard_le_ncard Set.subset_union_left), Or.inr hpU, Or.inl hx⟩

/-- `absorbSet H p` is 3-cycle closed. -/
theorem threeCycleClosed_absorbSet (H : Subgroup (Perm α)) (p : α) :
    ThreeCycleClosed H (absorbSet H p) := by
  intro c hc hfix
  have hsupp : ∀ x ∈ c.support, x ∈ absorbSet H p := fun x hx => by
    by_contra h
    exact (Perm.mem_support.mp hx) (hfix x h)
  obtain ⟨a, b, d, -, -, -, hs⟩ := Finset.card_eq_three.mp hc.card_support
  obtain ⟨Va, hVa, hVa3, hpa, ha⟩ := hsupp a (by rw [hs]; simp)
  obtain ⟨Vb, hVb, hVb3, hpb, hb⟩ := hsupp b (by rw [hs]; simp)
  obtain ⟨Vd, hVd, hVd3, hpd, hd⟩ := hsupp d (by rw [hs]; simp)
  have hU := (hVa.union hVb hVa3 hVb3 ⟨p, hpa, hpb⟩).union hVd
    (hVa3.trans (Set.ncard_le_ncard Set.subset_union_left)) hVd3 ⟨p, Or.inl hpa, hpd⟩
  refine hU c hc fun x hx => ?_
  by_contra hcx
  have hxs : x ∈ c.support := Perm.mem_support.mpr hcx
  rw [hs] at hxs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxs
  rcases hxs with rfl | rfl | rfl
  · exact hx (Or.inl (Or.inl ha))
  · exact hx (Or.inl (Or.inr hb))
  · exact hx (Or.inr hd)

end Absorb

/-! ### The construction -/

section Construction

variable {α : Type*} [Fintype α] [DecidableEq α] {P : Set (Set α)} {k : ℕ}

omit [Fintype α] [DecidableEq α] in
theorem ncard_insert_le_of_le {a : α} {s : Set α} {n : ℕ} (h : s.ncard ≤ n) :
    (insert a s).ncard ≤ n + 1 :=
  (Set.ncard_insert_le a s).trans (by omega)

omit [DecidableEq α] in
/-- A block with more than `|s|` points has a point outside `s`. -/
theorem exists_mem_notMem_of_ncard_lt {b s : Set α} (h : s.ncard < b.ncard) : ∃ x ∈ b, x ∉ s := by
  obtain ⟨x, hx, hxs⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard h
  exact ⟨x, hx, hxs⟩

omit [DecidableEq α] in
/-- `|b ∖ {a, c, d}| ≥ |b| - 3`. -/
theorem le_ncard_sdiff_triple (b : Set α) (a c d : α) : b.ncard - 3 ≤ (b \ {a, c, d}).ncard := by
  have h3 : ({a, c, d} : Set α).ncard ≤ 3 :=
    ncard_insert_le_of_le (ncard_insert_le_of_le (Set.ncard_singleton d).le)
  have := Set.le_ncard_sdiff ({a, c, d} : Set α) b
  omega

/-- **Two triple stabilizers generate a point stabilizer.** If `P` is a partition of `α` into
blocks of size `k ≥ 7`, there are points `i, j, j₂, j', j₂'` and a permutation `σ` with
`⟨triStab P i j j₂, triStab (σ P) i j' j₂'⟩ = Stab(i) ∩ Alt(α)`. -/
theorem exists_triStab_sup_eq (hP : IsEqPartition P k) (hk : 7 ≤ k) :
    ∃ (i j j₂ j' j₂' : α) (σ : Perm α),
      triStab P i j j₂ ⊔ triStab (σ • P) i j' j₂' =
        stabilizer (Perm α) i ⊓ alternatingGroup α := by
  classical
  -- a point `i`, its block `b₀`, and a second block `b₁`
  have hkm := hP.2.2.2
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩ := hne
  obtain ⟨b₀, hb₀, hib₀⟩ := hP.exists_mem i
  obtain ⟨z, hz⟩ : ∃ z, z ∉ b₀ := by
    by_contra h
    have h' : b₀ = Set.univ := Set.eq_univ_of_forall fun y => by
      by_contra hy
      exact h ⟨y, hy⟩
    have h2 := hP.ncard_eq hb₀
    rw [h', Set.ncard_univ, Nat.card_eq_fintype_card] at h2
    omega
  obtain ⟨b₁, hb₁, hzb₁⟩ := hP.exists_mem z
  have hb₁k : b₁.ncard = k := hP.ncard_eq hb₁
  -- points of `b₁` lie outside the block of `i`
  have hout : ∀ y ∈ b₁, ∀ b ∈ P, i ∈ b → y ∉ b := by
    intro y hy b hb hib hyb
    have h0 : b = b₀ := hP.eq_of_mem hb hb₀ hib hib₀
    subst h0
    exact hz (hP.eq_of_mem hb₁ hb hy hyb ▸ hzb₁)
  -- four distinct points of `b₁`
  obtain ⟨j, hj, -⟩ := exists_mem_notMem_of_ncard_lt (b := b₁) (s := (∅ : Set α))
    (by rw [Set.ncard_empty]; omega)
  obtain ⟨j₂, hj₂, hj₂n⟩ := exists_mem_notMem_of_ncard_lt (b := b₁) (s := {j})
    (by rw [Set.ncard_singleton]; omega)
  obtain ⟨j', hj', hj'n⟩ := exists_mem_notMem_of_ncard_lt (b := b₁) (s := {j, j₂})
    (by have := ncard_insert_le_of_le (a := j) (Set.ncard_singleton j₂).le; omega)
  obtain ⟨j₂', hj₂', hj₂'n⟩ := exists_mem_notMem_of_ncard_lt (b := b₁) (s := {j, j₂, j'})
    (by
      have := ncard_insert_le_of_le (a := j)
        (ncard_insert_le_of_le (a := j₂) (Set.ncard_singleton j').le)
      omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hj₂n hj'n hj₂'n
  have hij : i ≠ j := fun h => hout j hj b₀ hb₀ hib₀ (h ▸ hib₀)
  have hij₂ : i ≠ j₂ := fun h => hout j₂ hj₂ b₀ hb₀ hib₀ (h ▸ hib₀)
  have hij' : i ≠ j' := fun h => hout j' hj' b₀ hb₀ hib₀ (h ▸ hib₀)
  have hij₂' : i ≠ j₂' := fun h => hout j₂' hj₂' b₀ hb₀ hib₀ (h ▸ hib₀)
  -- the special points
  set S : Set α := {i, j, j₂, j', j₂'} with hSdef
  have hS : S.ncard ≤ 5 := ncard_insert_le_of_le (ncard_insert_le_of_le (ncard_insert_le_of_le
    (ncard_insert_le_of_le (Set.ncard_singleton j₂').le)))
  -- an enumeration of the blocks
  set n := Nat.card ↥P with hn
  let e : Fin n ≃ ↥P := (Finite.equivFin ↥P).symm
  let B : Fin n → Set α := fun r => (e r : Set α)
  have hB : ∀ r, B r ∈ P := fun r => (e r).2
  have hBk : ∀ r, (B r).ncard = k := fun r => hP.ncard_eq (hB r)
  have hBsurj : ∀ b ∈ P, ∃ r, B r = b := fun b hb => ⟨e.symm ⟨b, hb⟩, by simp [B]⟩
  have hBinj : ∀ r s : Fin n, ∀ x, x ∈ B r → x ∈ B s → r = s := fun r s x hr hs =>
    e.injective (Subtype.ext (hP.eq_of_mem (hB r) (hB s) hr hs))
  have hn0 : 0 < n := by
    have : Nonempty ↥P := ⟨⟨b₀, hb₀⟩⟩
    exact Nat.card_pos
  -- representatives avoiding the special points, and the cycle `σ` through them
  have hrep : ∀ r, ∃ a ∈ B r, a ∉ S := fun r =>
    exists_mem_notMem_of_ncard_lt (by rw [hBk r]; omega)
  choose rep hrepB hrepS using hrep
  have hrepinj : Function.Injective rep := fun r s h =>
    hBinj r s (rep r) (hrepB r) (h ▸ hrepB s)
  have hL : (List.ofFn rep).Nodup := List.nodup_ofFn.mpr hrepinj
  set σ := (List.ofFn rep).formPerm with hσdef
  have hσrep : ∀ (r : ℕ) (h : r + 1 < n), σ (rep ⟨r, by omega⟩) = rep ⟨r + 1, h⟩ := by
    intro r h
    have := List.formPerm_apply_getElem (List.ofFn rep) hL r (by rw [List.length_ofFn]; omega)
    simp only [List.getElem_ofFn, List.length_ofFn, Nat.mod_eq_of_lt h] at this
    exact this
  have hσfix : ∀ x, (∀ r, rep r ≠ x) → σ x = x := fun x hx =>
    List.formPerm_apply_of_notMem (by rw [List.mem_ofFn]; rintro ⟨r, hr⟩; exact hx r hr)
  have hσS : ∀ x ∈ S, σ x = x := fun x hx => hσfix x fun r h => hrepS r (h ▸ hx)
  have hσB : ∀ r, ∀ x ∈ B r, x ≠ rep r → x ∈ σ • B r := by
    intro r x hx hxr
    have hσx : σ x = x := hσfix x fun s hs =>
      hxr (by rw [← hs, hBinj s r (rep s) (hrepB s) (hs ▸ hx)])
    have h := Set.smul_mem_smul_set (a := σ) hx
    rwa [Perm.smul_def, hσx] at h
  -- the two triple stabilizers fix `i`
  have hσP := hP.smul σ
  have hσinv : ∀ x ∈ S, σ⁻¹ x = x := fun x hx => Perm.inv_eq_iff_eq.mpr (hσS x hx).symm
  have hiS : i ∈ S := by simp [hSdef]
  have hout' : ∀ y ∈ b₁, y ∈ S → ∀ b ∈ σ • P, i ∈ b → y ∉ b := by
    intro y hy hyS b hb hib hyb
    obtain ⟨c, hc, rfl⟩ := Set.mem_smul_set.mp hb
    rw [Set.mem_smul_set_iff_inv_smul_mem, Perm.smul_def, hσinv i hiS] at hib
    rw [Set.mem_smul_set_iff_inv_smul_mem, Perm.smul_def, hσinv y hyS] at hyb
    exact hout y hy c hc hib hyb
  have hle₁ := triStab_le hP (by omega) (hout j hj) (hout j₂ hj₂) (Ne.symm hj₂n)
  have hle₂ := triStab_le hσP (by omega) (hout' j' hj' (by simp [hSdef]))
    (hout' j₂' hj₂' (by simp [hSdef])) (Ne.symm hj₂'n.2.2)
  set H := triStab P i j j₂ ⊔ triStab (σ • P) i j' j₂' with hH
  -- the 3-cycle closed sets `R r` and `R' r`
  let R : Fin n → Set α := fun r => B r \ {i, j, j₂}
  let R' : Fin n → Set α := fun r => σ • B r \ {i, j', j₂'}
  have hRc : ∀ r, ThreeCycleClosed H (R r) := fun r =>
    (threeCycleClosed_triStab hP (hB r) Set.sdiff_subset (by simp) (by simp)
      (by simp)).mono le_sup_left
  have hR'c : ∀ r, ThreeCycleClosed H (R' r) := fun r =>
    (threeCycleClosed_triStab hσP (Set.smul_mem_smul_set (hB r)) Set.sdiff_subset (by simp)
      (by simp) (by simp)).mono le_sup_right
  have hR3 : ∀ r, 3 ≤ (R r).ncard := fun r => by
    show 3 ≤ (B r \ {i, j, j₂}).ncard
    have := le_ncard_sdiff_triple (B r) i j j₂
    rw [hBk r] at this
    omega
  have hR'3 : ∀ r, 3 ≤ (R' r).ncard := fun r => by
    show 3 ≤ (σ • B r \ {i, j', j₂'}).ncard
    have := le_ncard_sdiff_triple (σ • B r) i j' j₂'
    rw [Set.ncard_smul_set, hBk r] at this
    omega
  -- the absorbing set through a point of `R 0`
  obtain ⟨p, hp⟩ : (R ⟨0, hn0⟩).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    have := hR3 ⟨0, hn0⟩
    omega)
  set W := absorbSet H p with hW
  have hstep : ∀ r, R r ⊆ W → R' r ⊆ W := by
    intro r hr
    obtain ⟨y, hyB, hyn⟩ := exists_mem_notMem_of_ncard_lt (b := B r) (s := insert (rep r) S)
      (by have := ncard_insert_le_of_le (a := rep r) hS; rw [hBk r]; omega)
    simp only [hSdef, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hyn
    refine subset_absorbSet (hR'c r) (hR'3 r) ⟨y, ⟨hσB r y hyB hyn.1, ?_⟩, hr ⟨hyB, ?_⟩⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hyn.2.1, hyn.2.2.2.2.1, hyn.2.2.2.2.2⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hyn.2.1, hyn.2.2.1, hyn.2.2.2.1⟩
  have hRall : ∀ (r : ℕ) (h : r < n), R ⟨r, h⟩ ⊆ W := by
    intro r
    induction r with
    | zero =>
      intro h x hx
      exact ⟨R ⟨0, h⟩, hRc _, hR3 _, hp, hx⟩
    | succ r ih =>
      intro h
      have h1 := hstep ⟨r, by omega⟩ (ih (by omega))
      have hrS := hrepS ⟨r + 1, h⟩
      simp only [hSdef, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hrS
      refine subset_absorbSet (hRc _) (hR3 _) ⟨rep ⟨r + 1, h⟩, ⟨hrepB _, ?_⟩, h1 ⟨?_, ?_⟩⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hrS.1, hrS.2.1, hrS.2.2.1⟩
      · rw [← hσrep r h]
        exact Set.smul_mem_smul_set (hrepB _)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hrS.1, hrS.2.2.2.1, hrS.2.2.2.2⟩
  have hRall' : ∀ r, R r ⊆ W := fun r => hRall r.1 r.2
  have hR'all : ∀ r, R' r ⊆ W := fun r => hstep r (hRall' r)
  -- the sets cover `α ∖ {i}`
  have hcover : ∀ x, x ≠ i → x ∈ W := by
    intro x hxi
    by_cases hxj : x = j ∨ x = j₂
    · obtain ⟨b, hb, hxb⟩ := hσP.exists_mem x
      obtain ⟨c, hc, rfl⟩ := Set.mem_smul_set.mp hb
      obtain ⟨r, rfl⟩ := hBsurj c hc
      refine hR'all r ⟨hxb, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      rcases hxj with rfl | rfl
      · exact ⟨hxi, Ne.symm hj'n.1, Ne.symm hj₂'n.1⟩
      · exact ⟨hxi, Ne.symm hj'n.2, Ne.symm hj₂'n.2.1⟩
    · obtain ⟨b, hb, hxb⟩ := hP.exists_mem x
      obtain ⟨r, rfl⟩ := hBsurj b hb
      refine hRall' r ⟨hxb, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hxi, (not_or.mp hxj).1, (not_or.mp hxj).2⟩
  have hclosed : ThreeCycleClosed H {i}ᶜ := fun c hc hfix =>
    threeCycleClosed_absorbSet H p c hc fun x hx =>
      hfix x fun hxi => hx (hcover x (Set.mem_compl_singleton_iff.mp hxi))
  refine ⟨i, j, j₂, j', j₂', σ, le_antisymm (sup_le hle₁ hle₂) ?_⟩
  intro g hg
  obtain ⟨hgi, hgA⟩ := hg
  have hgi' : g • i = i := hgi
  rw [Perm.smul_def] at hgi'
  exact hclosed.mem_of_apply_eq hgA hgi'

end Construction

/-! ### Transport to an abstract group -/

section Transport

variable {α : Type*} [Fintype α] [DecidableEq α] {G X : Type*} [Group G] [MulAction G X]

/-- If `ψ(G_x) = Stab(s) ∩ Alt(α)` (for any action of `Sym(α)`), then
`ψ(G_{g x}) = Stab(ψ(g) s) ∩ Alt(α)`. -/
theorem map_stabilizer_smul_eq_of_mulAction {β : Type*} [MulAction (Perm α) β]
    (ψ : G →* Perm α) (hrange : ψ.range = alternatingGroup α) {x : X} {s : β}
    (hx : (stabilizer G x).map ψ = stabilizer (Perm α) s ⊓ alternatingGroup α) (g : G) :
    (stabilizer G (g • x)).map ψ = stabilizer (Perm α) (ψ g • s) ⊓ alternatingGroup α := by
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
      calc τ • ψ g • s = ψ g • ((ψ g)⁻¹ • τ • ψ g • s) := by rw [smul_inv_smul]
        _ = ψ g • s := by rw [h1]
    · have := (alternatingGroup α).mul_mem ((alternatingGroup α).mul_mem hσ h2)
        ((alternatingGroup α).inv_mem hσ)
      simpa [mul_assoc] using this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (alternatingGroup α).mul_mem ((alternatingGroup α).mul_mem
      ((alternatingGroup α).inv_mem hσ) h2) hσ⟩
    rw [mul_smul, mul_smul, h1, inv_smul_smul]

/-- **The partition search succeeds.** Let `ψ : G →* Sym(α)` be injective with image `Alt(α)`,
and let `ψ(G_x) = Stab(P) ∩ Alt(α)` for a partition `P` of `α` into blocks of size `k ≥ 7`. Then
there are `y₁, …, y₅ ∈ X` with
`|G : (G_x ∩ G_{y₁} ∩ G_{y₂}) ⊔ (G_{y₃} ∩ G_{y₄} ∩ G_{y₅})| = m`. -/
theorem exists_index_triple_sup_eq_card_of_partition (ψ : G →* Perm α)
    (hψ : Function.Injective ψ) (hrange : ψ.range = alternatingGroup α) (x : X)
    {P : Set (Set α)} {k : ℕ} (hP : IsEqPartition P k) (hk : 7 ≤ k)
    (hx : (stabilizer G x).map ψ = stabilizer (Perm α) P ⊓ alternatingGroup α) :
    ∃ y₁ y₂ y₃ y₄ y₅ : X, ((stabilizer G x ⊓ stabilizer G y₁ ⊓ stabilizer G y₂) ⊔
      (stabilizer G y₃ ⊓ stabilizer G y₄ ⊓ stabilizer G y₅)).index = Fintype.card α := by
  obtain ⟨i, j, j₂, j', j₂', σ, heq⟩ := exists_triStab_sup_eq hP hk
  have hpt : ∀ τ : Perm α, ∃ g : G, ψ g • P = τ • P := fun τ => by
    obtain ⟨σ', hσ'A, hσ'⟩ := hP.exists_mem_alternatingGroup_smul_eq τ
    rw [← hrange] at hσ'A
    obtain ⟨g, hg⟩ := hσ'A
    exact ⟨g, by rw [hg, hσ']⟩
  obtain ⟨g₁, hg₁⟩ := hpt (swap i j)
  obtain ⟨g₂, hg₂⟩ := hpt (swap i j₂)
  obtain ⟨g₃, hg₃⟩ := hpt σ
  obtain ⟨g₄, hg₄⟩ := hpt (swap i j' * σ)
  obtain ⟨g₅, hg₅⟩ := hpt (swap i j₂' * σ)
  refine ⟨g₁ • x, g₂ • x, g₃ • x, g₄ • x, g₅ • x, ?_⟩
  set H := (stabilizer G x ⊓ stabilizer G (g₁ • x) ⊓ stabilizer G (g₂ • x)) ⊔
    (stabilizer G (g₃ • x) ⊓ stabilizer G (g₄ • x) ⊓ stabilizer G (g₅ • x)) with hH
  have hmap : H.map ψ = stabilizer (Perm α) i ⊓ alternatingGroup α := by
    rw [hH, Subgroup.map_sup, Subgroup.map_inf_eq _ _ _ hψ, Subgroup.map_inf_eq _ _ _ hψ,
      Subgroup.map_inf_eq _ _ _ hψ, Subgroup.map_inf_eq _ _ _ hψ,
      map_stabilizer_smul_eq_of_mulAction ψ hrange hx,
      map_stabilizer_smul_eq_of_mulAction ψ hrange hx,
      map_stabilizer_smul_eq_of_mulAction ψ hrange hx,
      map_stabilizer_smul_eq_of_mulAction ψ hrange hx,
      map_stabilizer_smul_eq_of_mulAction ψ hrange hx, hx, hg₁, hg₂, hg₃, hg₄, hg₅, mul_smul,
      mul_smul]
    exact heq
  exact index_eq_card_of_map_eq_stabilizer ψ hψ hrange H i (by have := hP.2.2.2; omega) hmap

end Transport

end AltRecognition

end ShortestVectorLIP
