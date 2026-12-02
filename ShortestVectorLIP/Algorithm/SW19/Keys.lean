import ShortestVectorLIP.Algorithm.SW19.Spec

/-!
# [SW19]: canonical keys of labeling cosets (M9, stage F2)

[SW19] orders labeling cosets and objects by an order `≺` ([GNSW18, Cor. 22]); its proofs use
only that `≺` is a linear order computable in polynomial time (plan §6, E9). Plan D4 replaces it by
Mathlib's lexicographic order on `List ℕ` applied to canonical keys. This file computes the key of
a labeling coset `ρ⟨S⟩` and proves `CosetKeySpec` for it: two keys are equal exactly when the sets
of labelings are equal. The serialization of objects is in `Algorithm/SW19/KeysSer.lean`.

## The key

`cosetKey O (ρ, S)` has two parts, both determined by the set `ρ⟨S⟩`:

* the **lexicographically least labeling** `lexmin O C` of `C = ρ⟨S⟩`, comparing the value lists
  `[ℓ 0, …, ℓ (N - 1)]`. It is found greedily along the base `0, …, N - 1`: for the pointwise
  stabilizers `G^{(i)}` of `0, …, i - 1` in `G = ⟨S⟩` (`levelGens`, from `PermGroup.pstabChain`),
  the current coset `π G^{(i)}` is replaced by `π t G^{(i+1)}`, where `t ∈ G^{(i)}` maps `i` to the
  point `y` of the `G^{(i)}`-orbit of `i` with the least label `π y` (`greedyStep`, from
  `PermGroup.orbitTransversal`). `isLexMin_lexmin` proves that the result is the least element;
  `permCode_lexmin_le` restates this with Mathlib's order on `List ℕ`.
* the **canonical strong generating set** `canonSGS O S`: for `i = 0, …, N - 1` and every point `y`
  of the `G^{(i)}`-orbit of `i`, in increasing order, the lexicographically least element
  `u_{i,y}` of `{δ ∈ G^{(i)} | δ i = y}` (`canonRep`, computed by the same greedy search from
  level `i + 1`). It depends only on `G` (`canonSGS_congr`) and generates it (`closure_canonSGS`):
  `{u_{i,y}}_y` is a transversal of `G^{(i+1)}` in `G^{(i)}` and `G^{(N)} = 1`.

The key is `permCode (lexmin O C) ++ |canonSGS| :: (codes of canonSGS)`, where
`permCode π = [π 0, …, π (N - 1)]`.

## Main results

In namespace `Keys` (the construction):

* `Keys.isLexMin_lexminFrom`: the greedy search from level `k` returns the least element of
  `π₀ G^{(k)}`; `Keys.IsLexMin.unique`;
* `Keys.isLexMin_lexmin`, `Keys.lexmin_mem`, `Keys.permCode_lexmin_le` (least in Mathlib's order
  on `List ℕ`), `Keys.lexmin_eq_of_carrier_eq`;
* `Keys.canonRep_spec`, `Keys.canonSGS_congr` (the canonical generating set depends only on
  `⟨S⟩`), `Keys.closure_canonSGS` (it generates `⟨S⟩`), `Keys.length_canonSGS_le` (at most `N²`
  elements), `Keys.length_levelGens_le` (at most `N²` generators per level).

In namespace `SW19` (the key):

* `cosetKey_eq_iff` and **`cosetKeySpec_cosetKey`**: `CosetKeySpec (cosetKey O)` for every
  membership oracle `O`; `cosetKey_oracle_indep` (the key does not depend on `O`);
* sizes: `length_cosetKey` (`N + 1 + N |canonSGS|`), `length_cosetKey_le` (at most `N³ + N + 1`
  entries, independently of the number of generators), `cosetKey_entry_le` (every entry is at
  most `N²`).

## Implementation notes

Everything is computable: the stabilizer chain and the orbits are those of `PermGroups.lean`
(`pstabChain`, `orbitTransversal`, `transElt`), whose word-RAM refinements exist (`PStabW`,
`OrbitTransversalW`). Every use of a level recomputes its chain through the first `j` points
(`Keys.levelGens`); a refinement may compute the levels `0, …, N` once. The oracle `O` is used
only inside `pstabChain` (pruning), and the key does not depend on it (`cosetKey_oracle_indep`).
Since the key is characterized by the set of labelings alone (`Keys.isLexMin_lexmin`,
`Keys.canonSGS_congr`), a refinement may compute it by any method that returns the least labeling
and the canonical generators.
-/

namespace ShortestVectorLIP.Algorithm.SW19

open Equiv

namespace Keys

variable {N : ℕ}

/-! ### Codes of labelings and the lexicographic order -/

/-- A labeling as the list of its values `[π 0, …, π (N - 1)]`. -/
def permCode (π : Perm (Fin N)) : List ℕ :=
  (List.finRange N).map fun i => (π i : ℕ)

/-- A code has `N` entries. -/
@[simp]
theorem length_permCode (π : Perm (Fin N)) : (permCode π).length = N := by
  simp [permCode]

/-- The entries of a code are the values of the labeling. -/
theorem getElem_permCode (π : Perm (Fin N)) {i : ℕ} (h : i < (permCode π).length) :
    (permCode π)[i] = (π ⟨i, by simpa using h⟩ : ℕ) := by
  simp [permCode]

/-- The code of a labeling determines it. -/
theorem permCode_injective : Function.Injective (permCode (N := N)) := fun _ _ h =>
  Equiv.ext fun i => Fin.ext (List.map_inj_left.1 h i (List.mem_finRange i))

/-- The entries of a code are labels, hence smaller than `N`. -/
theorem lt_of_mem_permCode {π : Perm (Fin N)} {a : ℕ} (h : a ∈ permCode π) : a < N := by
  simp only [permCode, List.mem_map] at h
  obtain ⟨i, -, rfl⟩ := h
  exact (π i).2

/-- `π` is lexicographically below `ℓ` at a position `k < i`: the two agree before `k`, and
`π k < ℓ k`. -/
def LexBelow (i : ℕ) (π ℓ : Perm (Fin N)) : Prop :=
  ∃ k : Fin N, (k : ℕ) < i ∧ (∀ m : Fin N, m < k → ℓ m = π m) ∧ π k < ℓ k

/-- The lexicographic comparison is asymmetric. -/
theorem LexBelow.not_lexBelow {i : ℕ} {π ℓ : Perm (Fin N)} (h : LexBelow i π ℓ) :
    ¬LexBelow i ℓ π := by
  rintro ⟨k', -, hk', hlt'⟩
  obtain ⟨k, -, hk, hlt⟩ := h
  rcases lt_trichotomy k k' with hkk | rfl | hkk
  · rw [hk' k hkk] at hlt
    exact lt_irrefl _ hlt
  · exact lt_asymm hlt hlt'
  · rw [hk k' hkk] at hlt'
    exact lt_irrefl _ hlt'

/-- `π` is the **lexicographically least** element of `X`: it lies in `X`, and every other element
of `X` is lexicographically above it (comparing the values at `0, 1, …, N - 1`). -/
def IsLexMin (X : Set (Perm (Fin N))) (π : Perm (Fin N)) : Prop :=
  π ∈ X ∧ ∀ ℓ ∈ X, ℓ = π ∨ LexBelow N π ℓ

/-- The lexicographically least element is unique. -/
theorem IsLexMin.unique {X : Set (Perm (Fin N))} {π π' : Perm (Fin N)} (h : IsLexMin X π)
    (h' : IsLexMin X π') : π = π' := by
  rcases h.2 π' h'.1 with e | hb
  · exact e.symm
  rcases h'.2 π h.1 with e | hb'
  · exact e
  exact absurd hb' hb.not_lexBelow

/-- Lexicographically below is below in Mathlib's order on the codes. -/
theorem permCode_lt_of_lexBelow {π ℓ : Perm (Fin N)} (h : LexBelow N π ℓ) :
    permCode π < permCode ℓ := by
  obtain ⟨k, -, hagree, hlt⟩ := h
  rw [List.lt_iff_exists]
  right
  refine ⟨k, by simp, by simp, fun j hj => ?_, ?_⟩
  · rw [getElem_permCode, getElem_permCode]
    have hjk : (⟨j, by simpa using hj.trans k.2⟩ : Fin N) < k := hj
    rw [hagree _ hjk]
  · rw [getElem_permCode, getElem_permCode]
    exact hlt

/-- **The least element is least in Mathlib's lexicographic order** on `List ℕ`. -/
theorem IsLexMin.permCode_le {X : Set (Perm (Fin N))} {π : Perm (Fin N)} (h : IsLexMin X π)
    {ℓ : Perm (Fin N)} (hℓ : ℓ ∈ X) : permCode π ≤ permCode ℓ := by
  rcases h.2 ℓ hℓ with rfl | hb
  · exact le_rfl
  · exact le_of_lt (permCode_lt_of_lexBelow hb)

/-! ### The stabilizer chain along the base `0, …, N - 1` -/

/-- The base points `0, …, j - 1` (all of `Fin N` when `j ≥ N`). -/
def basePts (N j : ℕ) : List (Fin N) := (List.finRange N).take j

/-- The base points before `j` are the points with labels below `j`. -/
theorem mem_basePts {j : ℕ} {k : Fin N} : k ∈ basePts N j ↔ (k : ℕ) < j := by
  rw [basePts, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨m, hm, rfl⟩
    simp only [List.getElem_finRange, Fin.val_cast]
    omega
  · intro hk
    exact ⟨k, by simp [hk, k.2], by simp⟩

/-- Generators of `G^{(j)}`, the pointwise stabilizer of `0, …, j - 1` in `G = ⟨S⟩`: the stabilizer
chain `PermGroup.pstabChain` through the first `j` base points. -/
def levelGens (O : MembershipOracle) (S : List (Perm (Fin N))) (j : ℕ) : List (Perm (Fin N)) :=
  (PermGroup.pstabChain O S (basePts N j)).perms

/-- **The levels of the chain**: `G^{(j)} = {g ∈ ⟨S⟩ | g k = k for k < j}`. -/
theorem mem_levelGens_iff (O : MembershipOracle) (S : List (Perm (Fin N))) (j : ℕ)
    (g : Perm (Fin N)) :
    g ∈ closureList (levelGens O S j) ↔ g ∈ closureList S ∧ ∀ k : Fin N, (k : ℕ) < j → g k = k := by
  have h := PermGroup.closure_foldl_pstabStep O (basePts N j) (PermGroup.pstabInit O S)
  rw [PermGroup.closure_pstabInit] at h
  change g ∈ Subgroup.closure {x | x ∈ (PermGroup.pstabChain O S (basePts N j)).perms} ↔ _
  rw [PermGroup.pstabChain, h, Subgroup.mem_inf, PermGroup.mem_iInf_stabilizer]
  simp only [mem_basePts]

/-- The levels of the chain depend only on the generated group. -/
theorem mem_levelGens_congr (O O' : MembershipOracle) {S S' : List (Perm (Fin N))}
    (hS : closureList S = closureList S') (j : ℕ) (g : Perm (Fin N)) :
    g ∈ closureList (levelGens O S j) ↔ g ∈ closureList (levelGens O' S' j) := by
  rw [mem_levelGens_iff, mem_levelGens_iff, hS]

/-- At most `N²` generators per level (the chain prunes them). -/
theorem length_levelGens_le (O : MembershipOracle) (S : List (Perm (Fin N))) (j : ℕ) :
    (levelGens O S j).length ≤ N * N := by
  have h := PermGroup.length_pstab_le O S (basePts N j)
  have hlen : (PermGroup.pstab O S (basePts N j)).length = (levelGens O S j).length := by
    simp only [PermGroup.pstab, levelGens, PermGroup.ChainState.perms, List.length_map]
  rw [hlen] at h
  exact h.trans (PermGroup.log_card_le _)

/-! ### The greedy search -/

/-- The entry of `b :: L` whose point has the least label under `π` (the earliest one among
equals). -/
def bestEntry (π : Perm (Fin N)) (b : Fin N × SLP) (L : List (Fin N × SLP)) : Fin N × SLP :=
  L.foldl (fun b x => if π x.1 < π b.1 then x else b) b

/-- Unfolding `bestEntry` on a nonempty list. -/
theorem bestEntry_cons (π : Perm (Fin N)) (b x : Fin N × SLP) (L : List (Fin N × SLP)) :
    bestEntry π b (x :: L) = bestEntry π (if π x.1 < π b.1 then x else b) L :=
  rfl

/-- The best entry is `b` or an entry of `L`. -/
theorem bestEntry_mem (π : Perm (Fin N)) (b : Fin N × SLP) (L : List (Fin N × SLP)) :
    bestEntry π b L = b ∨ bestEntry π b L ∈ L := by
  induction L generalizing b with
  | nil => exact Or.inl rfl
  | cons x L ih =>
    rw [bestEntry_cons]
    rcases ih (if π x.1 < π b.1 then x else b) with h | h
    · rw [h]
      split_ifs
      · exact Or.inr List.mem_cons_self
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem x h)

/-- The best entry has the least label among `b` and the entries of `L`. -/
theorem bestEntry_le (π : Perm (Fin N)) (b : Fin N × SLP) (L : List (Fin N × SLP)) :
    π (bestEntry π b L).1 ≤ π b.1 ∧ ∀ x ∈ L, π (bestEntry π b L).1 ≤ π x.1 := by
  induction L generalizing b with
  | nil => exact ⟨le_rfl, fun x hx => absurd hx List.not_mem_nil⟩
  | cons x L ih =>
    rw [bestEntry_cons]
    obtain ⟨h₁, h₂⟩ := ih (if π x.1 < π b.1 then x else b)
    have hb : π (if π x.1 < π b.1 then x else b).1 ≤ π b.1 := by
      split_ifs with h
      · exact h.le
      · exact le_rfl
    have hx : π (if π x.1 < π b.1 then x else b).1 ≤ π x.1 := by
      split_ifs with h
      · exact le_rfl
      · exact not_lt.1 h
    refine ⟨h₁.trans hb, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h₁.trans hx
    · exact h₂ y hy

/-- Orbit points: `y` is listed by `orbitTransversal gs i` iff some element of `⟨gs⟩` maps `i`
to `y`. -/
theorem mem_orbit_list_iff (gs : List (Perm (Fin N))) (i y : Fin N) :
    y ∈ (PermGroup.orbitTransversal gs i).map Prod.fst ↔ ∃ g ∈ closureList gs, g i = y := by
  rw [PermGroup.mem_orbitTransversal_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩

/-- One step of the greedy search at the base point `i`: multiply `π` by the transversal element
of `⟨gs⟩` whose orbit point `y` has the least label `π y`. -/
def greedyStep (gs : List (Perm (Fin N))) (i : Fin N) (π : Perm (Fin N)) : Perm (Fin N) :=
  π * SLP.eval gs (bestEntry π (i, []) (PermGroup.orbitTransversal gs i)).2

/-- **The greedy step** multiplies by an element `t ∈ ⟨gs⟩` such that `π (t i) ≤ π (h i)` for
every `h ∈ ⟨gs⟩`. -/
theorem greedyStep_spec (gs : List (Perm (Fin N))) (i : Fin N) (π : Perm (Fin N)) :
    ∃ t ∈ closureList gs, greedyStep gs i π = π * t ∧ ∀ h ∈ closureList gs, π (t i) ≤ π (h i) := by
  set L := PermGroup.orbitTransversal gs i with hL
  set e := bestEntry π (i, []) L with he
  have heL : e ∈ L := by
    rcases bestEntry_mem π (i, []) L with h | h
    · rw [he, h]
      obtain ⟨l, hl⟩ := PermGroup.orbitTransversal_eq_cons gs i
      rw [hL, hl]
      exact List.mem_cons_self
    · exact h
  have hte : SLP.eval gs e.2 i = e.1 := PermGroup.eval_orbitTransversal gs i e heL
  refine ⟨SLP.eval gs e.2, SLP.eval_mem_closure gs e.2, rfl, fun h hh => ?_⟩
  obtain ⟨x, hx, hxh⟩ := List.mem_map.1 ((mem_orbit_list_iff gs i (h i)).2 ⟨h, hh, rfl⟩)
  rw [hte, ← hxh]
  exact (bestEntry_le π (i, []) L).2 x hx

/-- The greedy search along the base points `is`, at each point `i` with the generators of
`G^{(i)}`. -/
def greedy (O : MembershipOracle) (S : List (Perm (Fin N))) (is : List (Fin N))
    (π : Perm (Fin N)) : Perm (Fin N) :=
  is.foldl (fun π (i : Fin N) => greedyStep (levelGens O S i) i π) π

/-- The greedy search from level `k`: along the base points `k, …, N - 1`. -/
def lexminFrom (O : MembershipOracle) (S : List (Perm (Fin N))) (k : ℕ) (π₀ : Perm (Fin N)) :
    Perm (Fin N) :=
  greedy O S ((List.finRange N).drop k) π₀

/-- The coset `π₀ G^{(k)}`. -/
def levelCoset (O : MembershipOracle) (S : List (Perm (Fin N))) (k : ℕ) (π₀ : Perm (Fin N)) :
    Set (Perm (Fin N)) :=
  {ℓ | π₀⁻¹ * ℓ ∈ closureList (levelGens O S k)}

/-- The invariant of the greedy search after the base points `0, …, i - 1`: `π ∈ X`, and every
element of `X` agrees with `π` on `0, …, i - 1` or is lexicographically above it there. -/
def GreedyInv (X : Set (Perm (Fin N))) (i : ℕ) (π : Perm (Fin N)) : Prop :=
  π ∈ X ∧ ∀ ℓ ∈ X, (∀ k : Fin N, (k : ℕ) < i → ℓ k = π k) ∨ LexBelow i π ℓ

/-- The invariant holds at the start of the search from level `k`: the elements of `π₀ G^{(k)}`
agree with `π₀` on `0, …, k - 1`. -/
theorem greedyInv_init (O : MembershipOracle) (S : List (Perm (Fin N))) (k : ℕ)
    (π₀ : Perm (Fin N)) : GreedyInv (levelCoset O S k π₀) k π₀ := by
  refine ⟨?_, fun ℓ hℓ => Or.inl fun k' hk' => ?_⟩
  · show π₀⁻¹ * π₀ ∈ closureList (levelGens O S k)
    rw [inv_mul_cancel]
    exact one_mem _
  · have h := ((mem_levelGens_iff O S k _).1 hℓ).2 k' hk'
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq] at h
    exact h

/-- One greedy step keeps the invariant: an element agreeing with `π` below `i` has its value at
`i` in the orbit image `π (G^{(i)} i)`, whose least label the step selects. -/
theorem greedyInv_step (O : MembershipOracle) (S : List (Perm (Fin N))) {k i : ℕ} (hki : k ≤ i)
    (hi : i < N) {π₀ π : Perm (Fin N)} (h : GreedyInv (levelCoset O S k π₀) i π) :
    GreedyInv (levelCoset O S k π₀) (i + 1) (greedyStep (levelGens O S i) ⟨i, hi⟩ π) := by
  obtain ⟨t, ht, hstep, hmin⟩ := greedyStep_spec (levelGens O S i) ⟨i, hi⟩ π
  rw [hstep]
  obtain ⟨htS, htfix⟩ := (mem_levelGens_iff O S i t).1 ht
  have hagree : ∀ k' : Fin N, (k' : ℕ) < i → (π * t) k' = π k' := fun k' hk' => by
    rw [Perm.mul_apply, htfix k' hk']
  have hπ := h.1
  obtain ⟨hπS, hπfix⟩ := (mem_levelGens_iff O S k _).1 hπ
  refine ⟨?_, fun ℓ hℓ => ?_⟩
  · show π₀⁻¹ * (π * t) ∈ closureList (levelGens O S k)
    rw [← mul_assoc]
    refine (mem_levelGens_iff O S k _).2 ⟨(closureList S).mul_mem hπS htS, fun k' hk' => ?_⟩
    rw [Perm.mul_apply, htfix k' (lt_of_lt_of_le hk' hki)]
    exact hπfix k' hk'
  rcases h.2 ℓ hℓ with hag | ⟨k', hk', hbelow, hlt⟩
  · -- `ℓ` agrees with `π` below `i`: compare at `i`
    obtain ⟨hℓS, -⟩ := (mem_levelGens_iff O S k _).1 hℓ
    have hδ : π⁻¹ * ℓ ∈ closureList (levelGens O S i) := by
      refine (mem_levelGens_iff O S i _).2 ⟨?_, fun k' hk' => ?_⟩
      · have := (closureList S).mul_mem ((closureList S).inv_mem hπS) hℓS
        rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
      · rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
        exact hag k' hk'
    have hle := hmin _ hδ
    rw [Perm.mul_apply, perm_apply_inv_apply] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · right
      refine ⟨⟨i, hi⟩, Nat.lt_succ_self i, fun m hm => ?_, by rwa [Perm.mul_apply]⟩
      rw [hag m hm, hagree m hm]
    · left
      intro k' hk'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | hk'
      · rw [hag k' hk', hagree k' hk']
      · have hk'' : k' = ⟨i, hi⟩ := Fin.ext hk'
        rw [hk'', Perm.mul_apply, heq]
  · right
    refine ⟨k', Nat.lt_succ_of_lt hk', fun m hm => ?_, ?_⟩
    · rw [hbelow m hm, hagree m (lt_trans hm hk')]
    · rwa [hagree k' hk']

/-- The greedy search keeps the invariant up to `N`. -/
theorem greedyInv_greedy (O : MembershipOracle) (S : List (Perm (Fin N))) {k : ℕ}
    {π₀ : Perm (Fin N)} : ∀ (n i : ℕ), i + n = N → k ≤ i → ∀ π,
      GreedyInv (levelCoset O S k π₀) i π →
        GreedyInv (levelCoset O S k π₀) N (greedy O S ((List.finRange N).drop i) π) := by
  intro n
  induction n with
  | zero =>
    intro i hi _ π h
    have hiN : i = N := by omega
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rw [hiN] at h
    exact h
  | succ n ih =>
    intro i hi hki π h
    have hiN : i < N := by omega
    rw [List.drop_eq_getElem_cons (by simpa using hiN)]
    simp only [List.getElem_finRange, Fin.cast_mk, greedy]
    exact ih (i + 1) (by omega) (by omega) _ (greedyInv_step O S hki hiN h)

/-- **The greedy search finds the least element** of `π₀ G^{(k)}`. -/
theorem isLexMin_lexminFrom (O : MembershipOracle) (S : List (Perm (Fin N))) {k : ℕ}
    (hk : k ≤ N) (π₀ : Perm (Fin N)) :
    IsLexMin (levelCoset O S k π₀) (lexminFrom O S k π₀) := by
  have h := greedyInv_greedy O S (N - k) k (by omega) le_rfl π₀ (greedyInv_init O S k π₀)
  refine ⟨h.1, fun ℓ hℓ => ?_⟩
  rcases h.2 ℓ hℓ with hag | hb
  · exact Or.inl (Equiv.ext fun k' => hag k' k'.2)
  · exact Or.inr hb

/-! ### The lexicographically least labeling of a coset -/

/-- **The lexicographically least labeling** of the labeling coset `C = ρ⟨S⟩`: the greedy search
along `0, …, N - 1` from `ρ`. -/
def lexmin (O : MembershipOracle) (C : LCoset N) : Perm (Fin N) :=
  lexminFrom O C.2 0 C.1

/-- The coset at level `0` is the labeling coset itself. -/
theorem levelCoset_zero (O : MembershipOracle) (C : LCoset N) :
    levelCoset O C.2 0 C.1 = C.carrier := by
  ext ℓ
  change C.1⁻¹ * ℓ ∈ closureList (levelGens O C.2 0) ↔ C.1⁻¹ * ℓ ∈ closureList C.2
  rw [mem_levelGens_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun k hk => absurd hk (Nat.not_lt_zero _)⟩⟩

/-- `lexmin O C` is the least element of `C`. -/
theorem isLexMin_lexmin (O : MembershipOracle) (C : LCoset N) :
    IsLexMin C.carrier (lexmin O C) := by
  rw [← levelCoset_zero O C]
  exact isLexMin_lexminFrom O C.2 (Nat.zero_le N) C.1

/-- The least labeling lies in the coset. -/
theorem lexmin_mem (O : MembershipOracle) (C : LCoset N) : lexmin O C ∈ C.carrier :=
  (isLexMin_lexmin O C).1

/-- **Minimality in Mathlib's order**: the code of `lexmin O C` is lexicographically at most the
code of every labeling of `C`. -/
theorem permCode_lexmin_le (O : MembershipOracle) (C : LCoset N) {ℓ : Perm (Fin N)}
    (hℓ : ℓ ∈ C.carrier) : permCode (lexmin O C) ≤ permCode ℓ :=
  (isLexMin_lexmin O C).permCode_le hℓ

/-- The least labeling depends only on the set of labelings (and not on the oracle). -/
theorem lexmin_eq_of_carrier_eq (O O' : MembershipOracle) {C C' : LCoset N}
    (h : C.carrier = C'.carrier) : lexmin O C = lexmin O' C' :=
  IsLexMin.unique (h ▸ isLexMin_lexmin O C) (isLexMin_lexmin O' C')

/-! ### The canonical strong generating set -/

/-- The orbit list of the base point `i` under `G^{(i)}`. -/
def levelOrbit (O : MembershipOracle) (S : List (Perm (Fin N))) (i : Fin N) :
    List (Fin N × SLP) :=
  PermGroup.orbitTransversal (levelGens O S i) i

/-- The orbit of `i` under `G^{(i)}`. -/
theorem mem_levelOrbit_iff (O : MembershipOracle) (S : List (Perm (Fin N))) (i y : Fin N) :
    y ∈ (levelOrbit O S i).map Prod.fst ↔
      ∃ g ∈ closureList S, (∀ k : Fin N, k < i → g k = k) ∧ g i = y := by
  rw [levelOrbit, mem_orbit_list_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨hgS, hgfix⟩ := (mem_levelGens_iff O S i g).1 hg
    exact ⟨g, hgS, fun k hk => hgfix k hk, rfl⟩
  · rintro ⟨g, hgS, hgfix, rfl⟩
    exact ⟨g, (mem_levelGens_iff O S i g).2 ⟨hgS, fun k hk => hgfix k hk⟩, rfl⟩

/-- The orbits of the chain depend only on the generated group. -/
theorem mem_levelOrbit_congr (O O' : MembershipOracle) {S S' : List (Perm (Fin N))}
    (hS : closureList S = closureList S') (i y : Fin N) :
    y ∈ (levelOrbit O S i).map Prod.fst ↔ y ∈ (levelOrbit O' S' i).map Prod.fst := by
  rw [mem_levelOrbit_iff, mem_levelOrbit_iff, hS]

/-- The transversal element of an orbit point `y` lies in `G^{(i)}` and maps `i` to `y`. -/
theorem transElt_levelOrbit (O : MembershipOracle) (S : List (Perm (Fin N))) {i y : Fin N}
    (hy : y ∈ (levelOrbit O S i).map Prod.fst) :
    PermGroup.transElt (levelGens O S i) (levelOrbit O S i) y ∈ closureList (levelGens O S i) ∧
      PermGroup.transElt (levelGens O S i) (levelOrbit O S i) y i = y := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  have hnd : ((levelOrbit O S i).map Prod.fst).Nodup :=
    PermGroup.nodup_orbitTransversal (levelGens O S i) i
  rw [PermGroup.transElt, PermGroup.transProg_of_mem hnd hx]
  exact ⟨SLP.eval_mem_closure _ _, PermGroup.eval_orbitTransversal _ _ x hx⟩

/-- `t G^{(i+1)} = {ℓ ∈ G^{(i)} | ℓ i = y}` for `t ∈ G^{(i)}` with `t i = y`. -/
theorem mem_levelCoset_succ_iff (O : MembershipOracle) (S : List (Perm (Fin N))) {i y : Fin N}
    {t : Perm (Fin N)} (ht : t ∈ closureList (levelGens O S i)) (hty : t i = y)
    (ℓ : Perm (Fin N)) :
    ℓ ∈ levelCoset O S (i + 1) t ↔
      ℓ ∈ closureList S ∧ (∀ k : Fin N, k < i → ℓ k = k) ∧ ℓ i = y := by
  obtain ⟨htS, htfix⟩ := (mem_levelGens_iff O S i t).1 ht
  change t⁻¹ * ℓ ∈ closureList (levelGens O S (i + 1)) ↔ _
  rw [mem_levelGens_iff]
  constructor
  · rintro ⟨hS, hfix⟩
    have hℓ : ℓ = t * (t⁻¹ * ℓ) := by rw [mul_inv_cancel_left]
    refine ⟨hℓ ▸ (closureList S).mul_mem htS hS, fun k hk => ?_, ?_⟩
    · rw [hℓ, Perm.mul_apply, hfix k (Nat.lt_succ_of_lt hk), htfix k hk]
    · rw [hℓ, Perm.mul_apply, hfix i (Nat.lt_succ_self _), hty]
  · rintro ⟨hS, hfix, hi⟩
    refine ⟨(closureList S).mul_mem ((closureList S).inv_mem htS) hS, fun k hk => ?_⟩
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · have hk' : k < i := hk
      rw [hfix k hk', htfix k hk]
    · have hk' : k = i := Fin.ext hk
      rw [hk', hi, hty]

/-- **The canonical transversal element** `u_{i,y}`: the lexicographically least element of
`G^{(i)}` mapping `i` to `y` (for `y` in the orbit of `i` under `G^{(i)}`), computed by the greedy
search from level `i + 1` on the coset of the transversal element. -/
def canonRep (O : MembershipOracle) (S : List (Perm (Fin N))) (i y : Fin N) : Perm (Fin N) :=
  lexminFrom O S (i + 1) (PermGroup.transElt (levelGens O S i) (levelOrbit O S i) y)

/-- `u_{i,y}` is the least element of `{ℓ ∈ G^{(i)} | ℓ i = y}`. -/
theorem isLexMin_canonRep (O : MembershipOracle) (S : List (Perm (Fin N))) {i y : Fin N}
    (hy : y ∈ (levelOrbit O S i).map Prod.fst) :
    IsLexMin {ℓ | ℓ ∈ closureList S ∧ (∀ k : Fin N, k < i → ℓ k = k) ∧ ℓ i = y}
      (canonRep O S i y) := by
  obtain ⟨ht, hty⟩ := transElt_levelOrbit O S hy
  have h := isLexMin_lexminFrom O S (k := i + 1) i.2
    (PermGroup.transElt (levelGens O S i) (levelOrbit O S i) y)
  have hset : levelCoset O S (i + 1)
      (PermGroup.transElt (levelGens O S i) (levelOrbit O S i) y) =
      {ℓ | ℓ ∈ closureList S ∧ (∀ k : Fin N, k < i → ℓ k = k) ∧ ℓ i = y} := by
    ext ℓ
    exact mem_levelCoset_succ_iff O S ht hty ℓ
  rw [hset] at h
  exact h

/-- `u_{i,y}` lies in `G^{(i)}` and maps `i` to `y`. -/
theorem canonRep_spec (O : MembershipOracle) (S : List (Perm (Fin N))) {i y : Fin N}
    (hy : y ∈ (levelOrbit O S i).map Prod.fst) :
    canonRep O S i y ∈ closureList S ∧ (∀ k : Fin N, k < i → canonRep O S i y k = k) ∧
      canonRep O S i y i = y :=
  (isLexMin_canonRep O S hy).1

/-- `u_{i,y}` depends only on the generated group (and not on the oracle). -/
theorem canonRep_congr (O O' : MembershipOracle) {S S' : List (Perm (Fin N))}
    (hS : closureList S = closureList S') {i y : Fin N}
    (hy : y ∈ (levelOrbit O S i).map Prod.fst) : canonRep O S i y = canonRep O' S' i y := by
  have h := isLexMin_canonRep O S hy
  have h' := isLexMin_canonRep O' S' ((mem_levelOrbit_congr O O' hS i y).1 hy)
  rw [← hS] at h'
  exact h.unique h'

/-- The canonical transversal at level `i`: `u_{i,y}` for the points `y` of the orbit of `i` under
`G^{(i)}`, in increasing order of `y`. -/
def sgsLevel (O : MembershipOracle) (S : List (Perm (Fin N))) (i : Fin N) :
    List (Perm (Fin N)) :=
  ((List.finRange N).filter fun y => decide (y ∈ (levelOrbit O S i).map Prod.fst)).map
    (canonRep O S i)

/-- **The canonical strong generating set** `{u_{i,y}}` of `⟨S⟩`, level by level. -/
def canonSGS (O : MembershipOracle) (S : List (Perm (Fin N))) : List (Perm (Fin N)) :=
  (List.finRange N).flatMap (sgsLevel O S)

/-- Membership in the canonical transversal at level `i`. -/
theorem mem_sgsLevel {O : MembershipOracle} {S : List (Perm (Fin N))} {i : Fin N}
    {u : Perm (Fin N)} :
    u ∈ sgsLevel O S i ↔ ∃ y ∈ (levelOrbit O S i).map Prod.fst, canonRep O S i y = u := by
  simp only [sgsLevel, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]

/-- The canonical transversal at each level depends only on the generated group. -/
theorem sgsLevel_congr (O O' : MembershipOracle) {S S' : List (Perm (Fin N))}
    (hS : closureList S = closureList S') (i : Fin N) : sgsLevel O S i = sgsLevel O' S' i := by
  unfold sgsLevel
  have hf : (List.finRange N).filter (fun y => decide (y ∈ (levelOrbit O S i).map Prod.fst)) =
      (List.finRange N).filter (fun y => decide (y ∈ (levelOrbit O' S' i).map Prod.fst)) :=
    List.filter_congr fun y _ => decide_eq_decide.2 (mem_levelOrbit_congr O O' hS i y)
  rw [← hf]
  refine List.map_congr_left fun y hy => ?_
  rw [List.mem_filter, decide_eq_true_iff] at hy
  exact canonRep_congr O O' hS hy.2

/-- **The canonical generating set depends only on the group** `⟨S⟩` (and not on the oracle). -/
theorem canonSGS_congr (O O' : MembershipOracle) {S S' : List (Perm (Fin N))}
    (hS : closureList S = closureList S') : canonSGS O S = canonSGS O' S' :=
  List.flatMap_congr fun i _ => sgsLevel_congr O O' hS i

/-- The canonical transversals from level `i` on. -/
def sgsFrom (O : MembershipOracle) (S : List (Perm (Fin N))) (i : ℕ) : List (Perm (Fin N)) :=
  ((List.finRange N).drop i).flatMap (sgsLevel O S)

/-- The subgroup generated by a concatenation. -/
theorem closureList_append (l l' : List (Perm (Fin N))) :
    closureList (l ++ l') = closureList l ⊔ closureList l' := by
  rw [closureList, closureList, closureList, ← Subgroup.closure_union]
  congr 1
  ext x
  simp

/-- The canonical transversals from level `i` on generate `G^{(i)}`. -/
theorem mem_closure_sgsFrom_iff (O : MembershipOracle) (S : List (Perm (Fin N))) :
    ∀ (n i : ℕ), i + n = N → ∀ g : Perm (Fin N),
      g ∈ closureList (sgsFrom O S i) ↔ g ∈ closureList S ∧ ∀ k : Fin N, (k : ℕ) < i → g k = k := by
  intro n
  induction n with
  | zero =>
    intro i hi g
    have hiN : i = N := by omega
    rw [hiN]
    have hnil : sgsFrom O S N = [] := by
      rw [sgsFrom, List.drop_eq_nil_of_le (by simp), List.flatMap_nil]
    rw [hnil]
    have hbot : closureList ([] : List (Perm (Fin N))) = ⊥ := by
      rw [closureList, ← Subgroup.closure_empty]
      congr 1
      ext x
      simp
    rw [hbot, Subgroup.mem_bot]
    constructor
    · rintro rfl
      exact ⟨one_mem _, fun k _ => rfl⟩
    · rintro ⟨-, hfix⟩
      exact Equiv.ext fun k => hfix k k.2
  | succ n ih =>
    intro i hi g
    have hiN : i < N := by omega
    have hsplit : sgsFrom O S i = sgsLevel O S ⟨i, hiN⟩ ++ sgsFrom O S (i + 1) := by
      rw [sgsFrom, List.drop_eq_getElem_cons (by simpa using hiN), List.flatMap_cons]
      simp only [List.getElem_finRange, Fin.cast_mk]
      rfl
    have ih' := ih (i + 1) (by omega)
    rw [hsplit, closureList_append]
    constructor
    · intro hg
      have hle : closureList (sgsLevel O S ⟨i, hiN⟩) ⊔ closureList (sgsFrom O S (i + 1)) ≤
          closureList (levelGens O S i) := by
        refine sup_le (PermGroup.closure_list_le fun u hu => ?_) fun u hu => ?_
        · obtain ⟨y, hy, rfl⟩ := mem_sgsLevel.1 hu
          obtain ⟨huS, hufix, -⟩ := canonRep_spec O S hy
          exact (mem_levelGens_iff O S i _).2 ⟨huS, fun k hk => hufix k hk⟩
        · obtain ⟨huS, hufix⟩ := (ih' u).1 hu
          exact (mem_levelGens_iff O S i _).2 ⟨huS, fun k hk => hufix k (Nat.lt_succ_of_lt hk)⟩
      exact (mem_levelGens_iff O S i g).1 (hle hg)
    · rintro ⟨hgS, hgfix⟩
      have hy : g ⟨i, hiN⟩ ∈ (levelOrbit O S ⟨i, hiN⟩).map Prod.fst :=
        (mem_levelOrbit_iff O S _ _).2 ⟨g, hgS, fun k hk => hgfix k hk, rfl⟩
      set u := canonRep O S ⟨i, hiN⟩ (g ⟨i, hiN⟩) with hu
      obtain ⟨huS, hufix, hui⟩ := canonRep_spec O S hy
      have hu_mem : u ∈ sgsLevel O S ⟨i, hiN⟩ := mem_sgsLevel.2 ⟨_, hy, rfl⟩
      have hrest : u⁻¹ * g ∈ closureList (sgsFrom O S (i + 1)) := by
        refine (ih' _).2 ⟨(closureList S).mul_mem ((closureList S).inv_mem huS) hgS,
          fun k hk => ?_⟩
        rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · have hk' : k < ⟨i, hiN⟩ := hk
          rw [hgfix k hk, hufix k hk']
        · have hk' : k = ⟨i, hiN⟩ := Fin.ext hk
          rw [hk', hui]
      have hg : g = u * (u⁻¹ * g) := by rw [mul_inv_cancel_left]
      rw [hg]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.subset_closure hu_mem))
        (Subgroup.mem_sup_right hrest)

/-- **The canonical strong generating set generates** `⟨S⟩`. -/
theorem closure_canonSGS (O : MembershipOracle) (S : List (Perm (Fin N))) :
    closureList (canonSGS O S) = closureList S := by
  ext g
  have h := mem_closure_sgsFrom_iff O S N 0 (Nat.zero_add N) g
  rw [sgsFrom, List.drop_zero] at h
  rw [canonSGS, h]
  exact ⟨fun h => h.1, fun h => ⟨h, fun k hk => absurd hk (Nat.not_lt_zero _)⟩⟩

/-- At most `N` canonical transversal elements per level. -/
theorem length_sgsLevel_le (O : MembershipOracle) (S : List (Perm (Fin N))) (i : Fin N) :
    (sgsLevel O S i).length ≤ N := by
  rw [sgsLevel, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_finRange])

/-- At most `N²` canonical generators. -/
theorem length_canonSGS_le (O : MembershipOracle) (S : List (Perm (Fin N))) :
    (canonSGS O S).length ≤ N * N := by
  rw [canonSGS, List.length_flatMap]
  have h := List.sum_le_length_nsmul ((List.finRange N).map fun i => (sgsLevel O S i).length) N
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact length_sgsLevel_le O S i)
  rwa [List.length_map, List.length_finRange, smul_eq_mul] at h

/-- A list of equally long blocks is determined by their concatenation and their number. -/
theorem flatten_inj_of_length_eq {α : Type*} {n : ℕ} :
    ∀ {l l' : List (List α)}, l.length = l'.length → (∀ x ∈ l, x.length = n) →
      (∀ x ∈ l', x.length = n) → l.flatten = l'.flatten → l = l'
  | [], [], _, _, _, _ => rfl
  | a :: l, b :: l', hlen, ha, hb, h => by
    rw [List.flatten_cons, List.flatten_cons] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [ha a List.mem_cons_self, hb b List.mem_cons_self])
    rw [h₁, flatten_inj_of_length_eq (by simpa using hlen)
      (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      h₂]

end Keys

/-! ### The key of a labeling coset -/

open Keys in
/-- **The canonical key of a labeling coset** `C = ρ⟨S⟩` (plan, D4): the code of its
lexicographically least labeling, then the number of canonical generators of `⟨S⟩` and their codes.
Keys are compared with Mathlib's lexicographic order on `List ℕ`. -/
def cosetKey (O : MembershipOracle) {N : ℕ} (C : LCoset N) : List ℕ :=
  permCode (lexmin O C) ++
    ((canonSGS O C.2).length :: ((canonSGS O C.2).map permCode).flatten)

section CosetKey

open Keys

variable {N : ℕ}

/-- **Keys are equal exactly for equal sets of labelings.** -/
theorem cosetKey_eq_iff (O : MembershipOracle) (C C' : LCoset N) :
    cosetKey O C = cosetKey O C' ↔ C.carrier = C'.carrier := by
  constructor
  · intro h
    rw [cosetKey, cosetKey] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [length_permCode, length_permCode])
    have hmin : lexmin O C = lexmin O C' := permCode_injective h₁
    rw [List.cons.injEq] at h₂
    have hgens : canonSGS O C.2 = canonSGS O C'.2 := by
      refine (List.map_injective_iff.2 permCode_injective)
        (flatten_inj_of_length_eq (n := N) ?_ ?_ ?_ h₂.2)
      · rw [List.length_map, List.length_map, h₂.1]
      · intro x hx
        obtain ⟨π, -, rfl⟩ := List.mem_map.1 hx
        exact length_permCode π
      · intro x hx
        obtain ⟨π, -, rfl⟩ := List.mem_map.1 hx
        exact length_permCode π
    have hgroup : C.group = C'.group := by
      change closureList C.2 = closureList C'.2
      rw [← closure_canonSGS O C.2, hgens, closure_canonSGS]
    ext ℓ
    rw [LCoset.mem_carrier_iff_of_mem (lexmin_mem O C),
      LCoset.mem_carrier_iff_of_mem (lexmin_mem O C'), hmin, hgroup]
  · intro h
    have hgroup : closureList C.2 = closureList C'.2 := LCoset.group_eq_of_carrier_eq h
    rw [cosetKey, cosetKey, lexmin_eq_of_carrier_eq O O h, canonSGS_congr O O hgroup]

/-- **`CosetKeySpec`** holds for the key computed with any membership oracle. -/
theorem cosetKeySpec_cosetKey (O : MembershipOracle) : CosetKeySpec (cosetKey O) :=
  fun _ C C' => cosetKey_eq_iff O C C'

/-- The key does not depend on the membership oracle. -/
theorem cosetKey_oracle_indep (O O' : MembershipOracle) (C : LCoset N) :
    cosetKey O C = cosetKey O' C := by
  rw [cosetKey, cosetKey, lexmin_eq_of_carrier_eq O O' rfl, canonSGS_congr O O' rfl]

/-- The length of a key: `N` values of the least labeling, the number of canonical generators,
and `N` values per canonical generator. -/
theorem length_cosetKey (O : MembershipOracle) (C : LCoset N) :
    (cosetKey O C).length = N + 1 + N * (canonSGS O C.2).length := by
  rw [cosetKey, List.length_append, length_permCode, List.length_cons, List.length_flatten,
    List.map_map]
  have h : ((canonSGS O C.2).map (List.length ∘ permCode)).sum =
      N * (canonSGS O C.2).length := by
    have hc : (List.length ∘ permCode : Perm (Fin N) → ℕ) = fun _ => N := by
      funext π
      exact length_permCode π
    rw [hc, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  rw [h]
  ring

/-- **Size of a key**: at most `N³ + N + 1` entries, whatever the number of generators. -/
theorem length_cosetKey_le (O : MembershipOracle) (C : LCoset N) :
    (cosetKey O C).length ≤ N * N * N + N + 1 := by
  rw [length_cosetKey]
  have h := Nat.mul_le_mul_left N (length_canonSGS_le O C.2)
  have e : N * (N * N) = N * N * N := by ring
  omega

/-- **Entries of a key** are at most `N²` (labels and the number of canonical generators). -/
theorem cosetKey_entry_le (O : MembershipOracle) (C : LCoset N) {a : ℕ}
    (ha : a ∈ cosetKey O C) : a ≤ N * N := by
  have hN : ∀ {b : ℕ}, b < N → b ≤ N * N := fun {b} hb => by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · omega
    · exact le_trans hb.le (Nat.le_mul_of_pos_left N hpos)
  rw [cosetKey, List.mem_append, List.mem_cons, List.mem_flatten] at ha
  rcases ha with ha | rfl | ⟨l, hl, ha⟩
  · exact hN (lt_of_mem_permCode ha)
  · exact length_canonSGS_le O C.2
  · obtain ⟨π, -, rfl⟩ := List.mem_map.1 hl
    exact hN (lt_of_mem_permCode ha)

end CosetKey

end ShortestVectorLIP.Algorithm.SW19
