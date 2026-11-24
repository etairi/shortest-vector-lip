import SingleExponentialLIP.Algorithm.SocleFactors
import SingleExponentialLIP.Algorithm.RadicalRemoval
import SingleExponentialLIP.Cited.Structural

/-!
# The pair stabilizer `J` (Lemma 10, last paragraph)

Lemma 10 of the paper (*A faithful permutation action of small degree*), last paragraph: "For each
`i ∈ I_B`, enumerate an ordered generating pair `pᵢ` of `Sᵢ` [GK00]. On assignments
`p = (pᵢ)_{i∈I_B}` let `H` act by `(hp)_{hi} = h pᵢ h⁻¹`, componentwise on each pair. Let
`J = H_p`. The orbit has size at most `∏_{i∈I_B} |Sᵢ|² = |S_B|²`, so its traversal gives `J` and a
transversal of `H/J`. Define `Ω = (⊔_{i∈I_A} Ωᵢ) ⊔ I_B` with `J` acting by the `β_{h,i}` and by
conjugation on factor indices. An element in the kernel centralizes each `Sᵢ` for `i ∈ I_A` by
faithfulness of `αᵢ`. For `i ∈ I_B` it fixes `i` and hence fixes its ordered generating pair. It
therefore centralizes `S`, and is the identity in `H`. [...] `[G : J] ≤ 3^{3d} 2^{3d} |S_B|²`
[...]. Multiply the two transversals to obtain one for `G/J`."

This file implements the `I_B` part at Level F (computable functions over `Equiv.Perm (Fin N)`,
subgroups of `G/R` represented by their preimages, `R = ⟨gR⟩`) and proves its specification. The
alternating part (`I_A`, the bijections `β_{h,i}`, the action on `Ω_A`) is
`Algorithm/AltFactors.lean`; here its conclusion enters the kernel theorem as a hypothesis. Cited
results are oracle arguments ([LST26] `SimpleQuotientRepOracle`, constructive membership
`MembershipOracle`) and a hypothesis ([GK00] `GuralnickKantor`).

## Conventions

* A factor `S̃ᵢ = ⟨gT, R⟩` is given by a generator list `gT`, and `I_B` by a list `IB` of such
  lists, assumed to be a sublist of a factor list `Ts` whose preimages form an
  `IsSimpleFactorList` of `Sg/R` (for instance the output of `socleFactorsF`, with `Sg` the socle
  preimage). With the index convention of `AltFactors` (`I ⊆ Fin Ts.length`), take
  `IB = I.map (Ts[·])` (`sublist_map_getElem`).
* An assignment is a list of pairs `(pᵢ)_{i∈I_B}` in the order of `IB`; `h` acts by
  `conjPairs h`, `(h p)ᵢ = h pᵢ h⁻¹`. Assignments are compared modulo `R` *as sets of pairs*
  (`PairSetEqv`: every pair of each is congruent modulo `R`, componentwise, to a pair of the
  other), decided by constructive membership in `R` (`pairSetEqvB`). This avoids computing the
  index map `i ↦ hi`; when `H` permutes the factors of `I_B`, the resulting stabilizer is exactly
  the paper's `H_p = {h | h pᵢ h⁻¹ ≡ p_{hi} for all i}` (`mem_pairStab_iff_forall_pairCongr`).

## Main definitions

* `actOrbit act r S x₀ fuel` and `actSchreier`: orbit traversal with transversal programs, and
  Schreier generators, for an abstract action `act` of a group on a type `X`, with points compared
  by a Boolean test `r` that decides an invariant equivalence relation (`ActSpec`).
* `eltProgs O imgs`: programs for all elements of `⟨imgs⟩` (stabilizer chain through all points,
  `RadicalRemoval.cosetProgs`); `pairProgs? O imgs`: the first pair of elements generating
  `⟨imgs⟩`, by an order test (`PermGroup.order`); `genPair O OL gR gT`: the lifted pair, i.e. the
  programs found over the [LST26] images of the generators `gT ++ gR`, evaluated on `gT ++ gR`.
* `assignment`, `assignOrbit`, `pairStabGens` (generators of `J`: Schreier generators pruned by
  `PermGroup.pruneBy`, with programs over `gH`), `pairStab = ⟨pairStabGens⟩`, `pairTransversal`
  (the transversal of `H/J`, with programs over `gH`), `prodTransversal`, and `transversalGJ` (the
  transversal of `G/J`).

## Main results

1. **Generating pairs** (`genPair_spec`, assuming [GK00]): if `S̃/R` is nonabelian simple, the
   search succeeds and `⟨ã, b̃, R⟩ = S̃`. Ingredients: `isSimpleGroup_range_of_isSimpleMod` and
   `not_forall_commute_range` (the [LST26] image is a nonabelian simple group),
   `closureList_eq_of_pairProgs?_eq_some` (soundness of the order test), `isSome_pairProgs?`
   (completeness), and `sup_eq_of_closure_pair_eq_range` (lifting the pair).
2. **`J = H_p` and the transversal of `H/J`**: `mem_pairStab_iff` (`J` is the stabilizer of the
   assignment, for `H` normalizing `R`), `mem_pairStab_iff_forall_pairCongr` (the paper's
   componentwise form), `pairTransversal_spec` (programs, `T ⊆ H`, covering, distinct cosets, no
   repetition), `eval_pairStabGens`, `length_pairStabGens_le` (at most `log₂ |J|` generators), and
   the orbit bound `length_pairTransversal_le`, `relIndex_pairStab_le_prod`:
   `[H : J] ≤ ∏_{i∈I_B} [S̃ᵢ : R]²`. Generic: `mem_closure_actSchreier_iff` (Schreier's lemma for
   abstract actions), `exists_mem_actOrbit_eq_mul`, `eq_of_mem_actOrbit`.
3. **Faithfulness**: `centralizesMod_of_pairCongr` (fixing a generating pair modulo `R`
   centralizes the factor modulo `R`), `centralizesMod_of_mem_pairStab` (an element of `J` fixing a
   factor of `I_B` centralizes it modulo `R`), and the kernel theorem `eq_one_of_mem_pairStab`: with
   the alternating part as a hypothesis, an element of `J` fixing every factor of `I_B` centralizes
   the socle modulo `R`, hence lies in `R` (`mem_of_centralizesMod_socleMod`), hence is `1`
   (`H ∩ R = 1`, Lemma 9). Generic: `eq_one_of_centralizesMod_factors`.
4. **The transversal of `G/J`**: `prodTransversal_spec`, `relIndex_le_length_mul_length`, and
   `transversalGJ_spec` (`[G : J] ≤ 3^{3d} 2^{3d} ∏_{i∈I_B} [S̃ᵢ : R]²` for Lemma 9's transversal).

The count behind the orbit bound (`PairData.length_le_prod`): a conjugate `h p` has exactly one
pair in each factor of `I_B` (`PairData.exists_mem_conjPairs_of_mem`, `PairData.eq_of_conj_mem`,
from the fact that a pair determines its factor, `PairData.eq_of_mem`), so `h p` modulo `R` is
determined by the classes of these pairs in `∏ᵢ (S̃ᵢ/R)²`.

## Notes

* The paper's argument has no gap. Three points are implicit in it and are made explicit here:
  how assignments are compared (as sets of pairs modulo `R`, equivalent to the componentwise
  comparison when `H` permutes the factors of `I_B`); that the orbit bound uses the invariance of
  `I_B` under conjugation by `H` (`hinv`; true because conjugation preserves the isomorphism type,
  see `AltFactors`); and that a generating pair of `S̃ᵢ` lies in no other factor
  (`PairData.eq_of_mem`, from minimality and distinctness).
* The definitions are computable; as for `PermGroup.order`, the axiom report for them also lists
  `Classical.choice`, inherited from the oracle structure types. The orbit traversal runs with fuel
  `N!` (`nat_card_perm_le_factorial`) and stops as soon as a round adds nothing.
-/

namespace SingleExponentialLIP.Algorithm.PairStabilizer

open Equiv

/-! ### Orbit traversal for an abstract action -/

section ActOrbit

variable {Γ X : Type*} [Group Γ]

/-- **Hypotheses on an abstract action.** `act` is an action of `Γ` on `X` (`mul`, `one`), the
Boolean test `r` decides the relation `rel` (`decide`), `rel` is an equivalence relation
(`equiv`), and the elements of the group generated by `S` respect it (`compat`). -/
structure ActSpec (act : Γ → X → X) (r : X → X → Bool) (rel : X → X → Prop) (S : List Γ) :
    Prop where
  /-- `act` is multiplicative. -/
  mul : ∀ g h x, act (g * h) x = act g (act h x)
  /-- `act 1` is the identity. -/
  one : ∀ x, act 1 x = x
  /-- `r` decides `rel`. -/
  decide : ∀ a b, r a b = true ↔ rel a b
  /-- `rel` is an equivalence relation. -/
  equiv : Equivalence rel
  /-- The group generated by `S` respects `rel`. -/
  compat : ∀ g ∈ closureList S, ∀ a b, rel a b → rel (act g a) (act g b)

/-- One search step: for the task `(e, i)`, the image `y` of the listed point `e.1` under the
generator with index `i` is appended, with the program `gen i · e.2`, unless a listed point is
`r`-equivalent to `y`. -/
def actStep (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (acc : List (X × SLP))
    (t : (X × SLP) × ℕ) : List (X × SLP) :=
  if acc.any (fun z => r (act (S.getD t.2 1) t.1.1) z.1) then acc
  else acc ++ [(act (S.getD t.2 1) t.1.1, SLP.mul (SLP.gen t.2) t.1.2)]

/-- The tasks of one round: every listed entry with every generator index. -/
def actTasks (S : List Γ) (L : List (X × SLP)) : List ((X × SLP) × ℕ) :=
  L.flatMap fun x => (List.range S.length).map fun i => (x, i)

/-- One round of the breadth-first search. -/
def actRound (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (L : List (X × SLP)) :
    List (X × SLP) :=
  (actTasks S L).foldl (actStep act r S) L

/-- Rounds of the search until a round finds nothing new, with fuel `n`. -/
def actIter (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) :
    ℕ → List (X × SLP) → List (X × SLP)
  | 0, L => L
  | n + 1, L =>
    if (actRound act r S L).length = L.length then L else actIter act r S n (actRound act r S L)

/-- **Orbit with transversal** for an abstract action, by breadth-first search with fuel: one
point of each `r`-class of the orbit of `x₀` under the group generated by `S`, each with a
program over `S` mapping `x₀` to it. -/
def actOrbit (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (x₀ : X) (fuel : ℕ) :
    List (X × SLP) :=
  actIter act r S fuel [(x₀, [])]

/-- The invariant of the search: pairwise inequivalent points, each the image of `x₀` under the
value of its program. -/
def ActInv (act : Γ → X → X) (rel : X → X → Prop) (S : List Γ) (x₀ : X) (L : List (X × SLP)) :
    Prop :=
  L.Pairwise (fun a b => ¬ rel a.1 b.1) ∧ ∀ e ∈ L, act (SLP.eval S e.2) x₀ = e.1

/-- The listed points are closed, up to `rel`, under the generators. -/
def ActClosed (act : Γ → X → X) (rel : X → X → Prop) (S : List Γ) (L : List (X × SLP)) : Prop :=
  ∀ e ∈ L, ∀ i < S.length, ∃ e' ∈ L, rel (act (S.getD i 1) e.1) e'.1

variable {act : Γ → X → X} {r : X → X → Bool} {rel : X → X → Prop} {S : List Γ}

/-- A member of a list is its entry with some index. -/
private theorem exists_getD_eq_of_mem {s : Γ} (hs : s ∈ S) : ∃ i < S.length, S.getD i 1 = s := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
  exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩

/-- An entry with an index in range is a member. -/
private theorem getD_mem_of_lt {i : ℕ} (hi : i < S.length) : S.getD i 1 ∈ S := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- In a finite group, membership in a generated subgroup is membership in the generated
submonoid. -/
private theorem mem_closureList_iff_mem_submonoid [Finite Γ] {g : Γ} :
    g ∈ closureList S ↔ g ∈ Submonoid.closure {x | x ∈ S} := by
  rw [closureList, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite]

omit [Group Γ] in
/-- The tasks of a round are the listed entries paired with the generator indices. -/
theorem mem_actTasks {L : List (X × SLP)} {t : (X × SLP) × ℕ} :
    t ∈ actTasks S L ↔ t.1 ∈ L ∧ t.2 < S.length := by
  simp only [actTasks, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, i, hi, rfl⟩
    exact ⟨hx, hi⟩
  · rintro ⟨h1, h2⟩
    exact ⟨t.1, h1, t.2, h2, rfl⟩

/-- A search step only appends. -/
theorem actStep_eq_append (act : Γ → X → X) (r : X → X → Bool) (S : List Γ)
    (acc : List (X × SLP)) (t : (X × SLP) × ℕ) : ∃ l, actStep act r S acc t = acc ++ l := by
  unfold actStep
  split_ifs
  · exact ⟨[], (List.append_nil _).symm⟩
  · exact ⟨_, rfl⟩

/-- A round only appends. -/
theorem actRound_eq_append (act : Γ → X → X) (r : X → X → Bool) (S : List Γ)
    (L : List (X × SLP)) : ∃ l, actRound act r S L = L ++ l :=
  PermGroup.foldl_eq_append _ (actStep_eq_append act r S) _ _

/-- The search only appends. -/
theorem actIter_eq_append (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (n : ℕ)
    (L : List (X × SLP)) : ∃ l, actIter act r S n L = L ++ l := by
  induction n generalizing L with
  | zero => exact ⟨[], by simp [actIter]⟩
  | succ n ih =>
    simp only [actIter]
    split_ifs
    · exact ⟨[], by simp⟩
    · obtain ⟨l₁, h₁⟩ := actRound_eq_append act r S L
      obtain ⟨l₂, h₂⟩ := ih (actRound act r S L)
      exact ⟨l₁ ++ l₂, by rw [h₂, h₁, List.append_assoc]⟩

/-- The orbit list starts with `(x₀, [])`. -/
theorem actOrbit_eq_cons (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (x₀ : X)
    (fuel : ℕ) : ∃ l, actOrbit act r S x₀ fuel = (x₀, []) :: l :=
  actIter_eq_append act r S fuel [(x₀, [])]

/-- A search step preserves the invariant, for a task whose entry satisfies it. -/
theorem actInv_actStep (h : ActSpec act r rel S) {x₀ : X} {acc : List (X × SLP)}
    {t : (X × SLP) × ℕ} (hacc : ActInv act rel S x₀ acc)
    (ht : act (SLP.eval S t.1.2) x₀ = t.1.1) : ActInv act rel S x₀ (actStep act r S acc t) := by
  unfold actStep
  split_ifs with hany
  · exact hacc
  · refine ⟨?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hacc.1, List.pairwise_singleton _ _, fun a ha b hb hrel => hany ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      rw [List.any_eq_true]
      exact ⟨a, ha, (h.decide _ _).2 (h.equiv.symm hrel)⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hacc.2 e he
      · rw [List.mem_singleton] at he
        subst he
        simp only [SLP.eval_mul, SLP.eval_gen, h.mul, ht]

/-- A round preserves the invariant. -/
theorem actInv_actRound (h : ActSpec act r rel S) {x₀ : X} {L : List (X × SLP)}
    (hL : ActInv act rel S x₀ L) : ActInv act rel S x₀ (actRound act r S L) :=
  PermGroup.foldl_induction _ _ _ _ hL fun _ _ ht hacc =>
    actInv_actStep h hacc (hL.2 _ (mem_actTasks.1 ht).1)

/-- A round that finds nothing new certifies that the list is closed under the generators. -/
theorem actClosed_of_actRound (h : ActSpec act r rel S) {L : List (X × SLP)}
    (hlen : (actRound act r S L).length = L.length) : ActClosed act rel S L := by
  intro e he i hi
  have := PermGroup.foldl_length_eq _ (actStep_eq_append act r S) _ _ hlen (e, i)
    (mem_actTasks.2 ⟨he, hi⟩)
  unfold actStep at this
  split_ifs at this with hany
  · obtain ⟨z, hz, hrz⟩ := List.any_eq_true.1 hany
    exact ⟨z, hz, (h.decide _ _).1 hrz⟩
  · exact absurd (congrArg List.length this) (by simp)

/-- The search preserves the invariant. -/
theorem actInv_actIter (h : ActSpec act r rel S) {x₀ : X} (n : ℕ) {L : List (X × SLP)}
    (hL : ActInv act rel S x₀ L) : ActInv act rel S x₀ (actIter act r S n L) := by
  induction n generalizing L with
  | zero => exact hL
  | succ n ih =>
    simp only [actIter]
    split_ifs
    · exact hL
    · exact ih (actInv_actRound h hL)

/-- Lists satisfying the invariant have pairwise distinct entries. -/
theorem ActInv.nodup (h : ActSpec act r rel S) {x₀ : X} {L : List (X × SLP)}
    (hL : ActInv act rel S x₀ L) : L.Nodup :=
  hL.1.imp fun {a b} (hab : ¬ rel a.1 b.1) (heq : a = b) => hab (by rw [heq]; exact h.equiv.refl _)

/-- In a list satisfying the invariant, entries with equivalent points are equal. -/
theorem ActInv.eq_of_rel (h : ActSpec act r rel S) {x₀ : X} {L : List (X × SLP)}
    (hL : ActInv act rel S x₀ L) {e e' : X × SLP} (he : e ∈ L) (he' : e' ∈ L)
    (hrel : rel e.1 e'.1) : e = e' := by
  have : Std.Symm (fun a b : X × SLP => ¬ rel a.1 b.1) :=
    ⟨fun _ _ hab hba => hab (h.equiv.symm hba)⟩
  by_contra hne
  exact hL.1.forall he he' hne hrel

/-- In a list satisfying the invariant, the program values are pairwise distinct. -/
theorem ActInv.nodup_map_eval (h : ActSpec act r rel S) {x₀ : X} {L : List (X × SLP)}
    (hL : ActInv act rel S x₀ L) : (L.map fun e => SLP.eval S e.2).Nodup := by
  refine List.Nodup.map_on (fun e he e' he' heq => hL.eq_of_rel h he he' ?_) (hL.nodup h)
  rw [← hL.2 e he, ← hL.2 e' he', heq]
  exact h.equiv.refl _

/-- Lists satisfying the invariant have at most `|Γ|` entries. -/
theorem ActInv.length_le [Finite Γ] (h : ActSpec act r rel S) {x₀ : X} {L : List (X × SLP)}
    (hL : ActInv act rel S x₀ L) : L.length ≤ Nat.card Γ := by
  have := Fintype.ofFinite Γ
  rw [Nat.card_eq_fintype_card]
  simpa using (hL.nodup_map_eval h).length_le_card

/-- With fuel `n > |Γ| - |L|` the search ends with a list closed under the generators. -/
theorem actClosed_actIter [Finite Γ] (h : ActSpec act r rel S) {x₀ : X} (n : ℕ)
    {L : List (X × SLP)} (hL : ActInv act rel S x₀ L) (hn : Nat.card Γ < L.length + n) :
    ActClosed act rel S (actIter act r S n L) := by
  induction n generalizing L with
  | zero =>
    exfalso
    have := hL.length_le h
    omega
  | succ n ih =>
    simp only [actIter]
    split_ifs with hlen
    · exact actClosed_of_actRound h hlen
    · apply ih (actInv_actRound h hL)
      obtain ⟨l, hl⟩ := actRound_eq_append act r S L
      rw [hl, List.length_append] at hlen ⊢
      have : l.length ≠ 0 := fun h0 => hlen (by omega)
      omega

/-- The orbit list satisfies the invariant. -/
theorem actInv_actOrbit (h : ActSpec act r rel S) (x₀ : X) (fuel : ℕ) :
    ActInv act rel S x₀ (actOrbit act r S x₀ fuel) :=
  actInv_actIter h fuel ⟨List.pairwise_singleton _ _, by simp [h.one]⟩

/-- With fuel at least `|Γ|`, the orbit list is closed under the generators. -/
theorem actClosed_actOrbit [Finite Γ] (h : ActSpec act r rel S) (x₀ : X) {fuel : ℕ}
    (hfuel : Nat.card Γ ≤ fuel) : ActClosed act rel S (actOrbit act r S x₀ fuel) :=
  actClosed_actIter (x₀ := x₀) h fuel ⟨List.pairwise_singleton _ _, by simp [h.one]⟩
    (by simp only [List.length_singleton]; omega)

/-- A list closed under the generators is closed under the generated group. -/
theorem ActClosed.exists_rel [Finite Γ] (h : ActSpec act r rel S) {L : List (X × SLP)}
    (hL : ActClosed act rel S L) {g : Γ} (hg : g ∈ closureList S) :
    ∀ e ∈ L, ∃ e' ∈ L, rel (act g e.1) e'.1 := by
  rw [mem_closureList_iff_mem_submonoid] at hg
  induction hg using Submonoid.closure_induction with
  | mem s hs =>
    intro e he
    obtain ⟨i, hi, rfl⟩ := exists_getD_eq_of_mem hs
    exact hL e he i hi
  | one =>
    intro e he
    exact ⟨e, he, by rw [h.one]; exact h.equiv.refl _⟩
  | mul a b ha _ iha ihb =>
    intro e he
    obtain ⟨e₁, he₁, h₁⟩ := ihb e he
    obtain ⟨e₂, he₂, h₂⟩ := iha e₁ he₁
    refine ⟨e₂, he₂, ?_⟩
    rw [h.mul]
    exact h.equiv.trans (h.compat a (mem_closureList_iff_mem_submonoid.2 ha) _ _ h₁) h₂

/-- **Orbits.** With fuel at least `|Γ|`, every point of the orbit of `x₀` is equivalent to a
listed point. -/
theorem exists_mem_actOrbit_rel [Finite Γ] (h : ActSpec act r rel S) (x₀ : X) {fuel : ℕ}
    (hfuel : Nat.card Γ ≤ fuel) {g : Γ} (hg : g ∈ closureList S) :
    ∃ e ∈ actOrbit act r S x₀ fuel, rel (act g x₀) e.1 := by
  obtain ⟨l, hl⟩ := actOrbit_eq_cons act r S x₀ fuel
  have := (actClosed_actOrbit h x₀ hfuel).exists_rel h hg (x₀, []) (by rw [hl]; simp)
  simpa using this

/-- `act t⁻¹` undoes `act t`. -/
theorem ActSpec.act_inv_act (h : ActSpec act r rel S) (t : Γ) (x : X) : act t⁻¹ (act t x) = x := by
  rw [← h.mul, inv_mul_cancel, h.one]

/-- `act t` undoes `act t⁻¹`. -/
theorem ActSpec.act_act_inv (h : ActSpec act r rel S) (t : Γ) (x : X) : act t (act t⁻¹ x) = x := by
  rw [← h.mul, mul_inv_cancel, h.one]

/-! #### Schreier generators -/

/-- The first listed entry whose point is `r`-equivalent to `y`. -/
def actFind (r : X → X → Bool) (L : List (X × SLP)) (y : X) : Option (X × SLP) :=
  L.find? fun z => r y z.1

/-- The program of the listed representative of `y` (the empty program if there is none). -/
def actRep (r : X → X → Bool) (L : List (X × SLP)) (y : X) : SLP :=
  ((actFind r L y).map Prod.snd).getD []

/-- The program of the Schreier generator `t_{[s e]}⁻¹ s t_e` for the listed entry `e` and the
generator `s` with index `i`, where `t_{[y]}` is the program of the representative of `y`. -/
def actSchreierProg (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (L : List (X × SLP))
    (e : X × SLP) (i : ℕ) : SLP :=
  SLP.mul (SLP.mul (SLP.inv (actRep r L (act (S.getD i 1) e.1))) (SLP.gen i)) e.2

/-- The Schreier generators for a list of entries, each with its program over `S`. -/
def actSchreierOf (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (L : List (X × SLP)) :
    List (Γ × SLP) :=
  L.flatMap fun e => (List.range S.length).map fun i =>
    (SLP.eval S (actSchreierProg act r S L e i), actSchreierProg act r S L e i)

/-- **Schreier generators** `t_{[s y]}⁻¹ s t_y` of the stabilizer of the class of `x₀`, for the
listed points `y` of the orbit and the generators `s`, each with its program over `S`. -/
def actSchreier (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (x₀ : X) (fuel : ℕ) :
    List (Γ × SLP) :=
  actSchreierOf act r S (actOrbit act r S x₀ fuel)

/-- Membership in the list of Schreier generators. -/
theorem mem_actSchreierOf {L : List (X × SLP)} {y : Γ × SLP} :
    y ∈ actSchreierOf act r S L ↔ ∃ e ∈ L, ∃ i < S.length,
      y = (SLP.eval S (actSchreierProg act r S L e i), actSchreierProg act r S L e i) := by
  simp only [actSchreierOf, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨e, he, i, hi, rfl⟩
    exact ⟨e, he, i, hi, rfl⟩
  · rintro ⟨e, he, i, hi, rfl⟩
    exact ⟨e, he, i, hi, rfl⟩

/-- The programs of the Schreier generators evaluate to them. -/
theorem eval_actSchreier (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (x₀ : X)
    (fuel : ℕ) : ∀ y ∈ actSchreier act r S x₀ fuel, SLP.eval S y.2 = y.1 := by
  intro y hy
  obtain ⟨e, -, i, -, rfl⟩ := mem_actSchreierOf.1 hy
  rfl

/-- `actFind` depends only on the class of the point. -/
theorem actFind_congr (h : ActSpec act r rel S) (L : List (X × SLP)) {y y' : X}
    (hyy : rel y y') : actFind r L y = actFind r L y' := by
  unfold actFind
  congr 1
  funext z
  apply Bool.eq_iff_iff.2
  rw [h.decide, h.decide]
  exact ⟨fun hz => h.equiv.trans (h.equiv.symm hyy) hz, fun hz => h.equiv.trans hyy hz⟩

/-- `actRep` depends only on the class of the point. -/
theorem actRep_congr (h : ActSpec act r rel S) (L : List (X × SLP)) {y y' : X}
    (hyy : rel y y') : actRep r L y = actRep r L y' := by
  unfold actRep
  rw [actFind_congr h L hyy]

/-- If some listed point is equivalent to `y`, `actFind` returns a listed entry equivalent to
`y`. -/
theorem actFind_spec (h : ActSpec act r rel S) {L : List (X × SLP)} {y : X}
    (hy : ∃ e ∈ L, rel y e.1) : ∃ z ∈ L, actFind r L y = some z ∧ rel y z.1 := by
  obtain ⟨e, he, hye⟩ := hy
  have hs : (actFind r L y).isSome := List.find?_isSome.2 ⟨e, he, (h.decide _ _).2 hye⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
  have hz' : L.find? (fun w => r y w.1) = some z := hz
  exact ⟨z, List.mem_of_find?_eq_some hz', hz,
    (h.decide _ _).1 (List.find?_some (p := fun w => r y w.1) (a := z) (l := L) hz')⟩

/-- In a list satisfying the invariant, the representative of a listed point is its entry. -/
theorem actRep_self (h : ActSpec act r rel S) {x₀ : X} {L : List (X × SLP)}
    (hL : ActInv act rel S x₀ L) {e : X × SLP} (he : e ∈ L) : actRep r L e.1 = e.2 := by
  obtain ⟨z, hz, hfz, hrel⟩ := actFind_spec h ⟨e, he, h.equiv.refl _⟩
  have hze : e = z := hL.eq_of_rel h he hz hrel
  unfold actRep
  rw [hfz, ← hze]
  rfl

/-- **Schreier's lemma** for an abstract action: with fuel at least `|Γ|`, the Schreier
generators generate the stabilizer `{g ∈ ⟨S⟩ | g x₀ ~ x₀}` of the class of `x₀`. -/
theorem mem_closure_actSchreier_iff [Finite Γ] (h : ActSpec act r rel S) (x₀ : X) {fuel : ℕ}
    (hfuel : Nat.card Γ ≤ fuel) (g : Γ) :
    g ∈ closureList ((actSchreier act r S x₀ fuel).map Prod.fst) ↔
      g ∈ closureList S ∧ rel (act g x₀) x₀ := by
  set L := actOrbit act r S x₀ fuel with hLdef
  have hinv : ActInv act rel S x₀ L := actInv_actOrbit h x₀ fuel
  have hcl : ActClosed act rel S L := actClosed_actOrbit h x₀ hfuel
  have hrep : ∀ y, (∃ e ∈ L, rel y e.1) → rel y (act (SLP.eval S (actRep r L y)) x₀) := by
    intro y hy
    obtain ⟨z, hz, hfz, hrel⟩ := actFind_spec h hy
    have hz2 : actRep r L y = z.2 := by
      unfold actRep
      rw [hfz]
      rfl
    rw [hz2, hinv.2 z hz]
    exact hrel
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨e, he, i, hi, rfl⟩ := mem_actSchreierOf.1 hy
      refine ⟨SLP.eval_mem_closure _ _, ?_⟩
      simp only [actSchreierProg, SLP.eval_mul, SLP.eval_inv, SLP.eval_gen]
      rw [h.mul, h.mul, hinv.2 e he]
      have h1 := hrep _ (hcl e he i hi)
      have h2 := h.compat _ (Subgroup.inv_mem _ (SLP.eval_mem_closure S
        (actRep r L (act (S.getD i 1) e.1)))) _ _ h1
      rwa [h.act_inv_act] at h2
    | one => exact ⟨Subgroup.one_mem _, by rw [h.one]; exact h.equiv.refl _⟩
    | mul a b _ _ iha ihb =>
      refine ⟨Subgroup.mul_mem _ iha.1 ihb.1, ?_⟩
      rw [h.mul]
      exact h.equiv.trans (h.compat a iha.1 _ _ ihb.2) iha.2
    | inv a _ iha =>
      refine ⟨Subgroup.inv_mem _ iha.1, ?_⟩
      have h1 := h.compat a⁻¹ (Subgroup.inv_mem _ iha.1) _ _ iha.2
      rw [h.act_inv_act] at h1
      exact h.equiv.symm h1
  · rintro ⟨hg, hgx⟩
    have key : ∀ g ∈ closureList S, ∀ e ∈ L,
        (SLP.eval S (actRep r L (act g e.1)))⁻¹ * g * SLP.eval S e.2 ∈
          closureList ((actSchreier act r S x₀ fuel).map Prod.fst) := by
      intro g hg
      rw [mem_closureList_iff_mem_submonoid] at hg
      induction hg using Submonoid.closure_induction with
      | mem s hs =>
        intro e he
        obtain ⟨i, hi, rfl⟩ := exists_getD_eq_of_mem hs
        apply Subgroup.subset_closure
        refine List.mem_map.2 ⟨_, mem_actSchreierOf.2 ⟨e, he, i, hi, rfl⟩, ?_⟩
        simp only [actSchreierProg, SLP.eval_mul, SLP.eval_inv, SLP.eval_gen]
        rfl
      | one =>
        intro e he
        rw [h.one, actRep_self h hinv he, mul_one, inv_mul_cancel]
        exact Subgroup.one_mem _
      | mul a b ha hb iha ihb =>
        intro e he
        have ha' := mem_closureList_iff_mem_submonoid.2 ha
        have hb' := mem_closureList_iff_mem_submonoid.2 hb
        obtain ⟨z, hz, hfz, hrel⟩ := actFind_spec h (hcl.exists_rel h hb' e he)
        have hzrep : actRep r L (act b e.1) = z.2 := by
          unfold actRep
          rw [hfz]
          rfl
        have h1 := ihb e he
        have h2 := iha z hz
        have hcongr : actRep r L (act a z.1) = actRep r L (act (a * b) e.1) := by
          apply actRep_congr h
          rw [h.mul]
          exact h.compat a ha' _ _ (h.equiv.symm hrel)
        rw [hcongr] at h2
        rw [hzrep] at h1
        have := Subgroup.mul_mem _ h2 h1
        convert this using 1
        group
    obtain ⟨l, hl⟩ := actOrbit_eq_cons act r S x₀ fuel
    have hhead : (x₀, ([] : SLP)) ∈ L := by
      rw [hLdef, hl]
      exact List.mem_cons_self
    have hk := key g hg _ hhead
    have hrep0 : actRep r L (act g x₀) = [] := by
      unfold actRep actFind
      rw [hLdef, hl, List.find?_cons_of_pos (p := fun z => r (act g x₀) z.1) (a := (x₀, []))
        ((h.decide _ _).2 hgx)]
      rfl
    rw [hrep0] at hk
    simpa using hk

/-- **Every element is a representative times a stabilizer element**: with fuel at least
`|Γ|`, every `g ∈ ⟨S⟩` is `t k` with `t` the value of a listed program and `k` in the
stabilizer of the class of `x₀`. -/
theorem exists_mem_actOrbit_eq_mul [Finite Γ] (h : ActSpec act r rel S) (x₀ : X) {fuel : ℕ}
    (hfuel : Nat.card Γ ≤ fuel) {g : Γ} (hg : g ∈ closureList S) :
    ∃ e ∈ actOrbit act r S x₀ fuel, ∃ k, (k ∈ closureList S ∧ rel (act k x₀) x₀) ∧
      g = SLP.eval S e.2 * k := by
  obtain ⟨e, he, hrel⟩ := exists_mem_actOrbit_rel h x₀ hfuel hg
  have ht := SLP.eval_mem_closure S e.2
  refine ⟨e, he, (SLP.eval S e.2)⁻¹ * g,
    ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ ht) hg, ?_⟩, by group⟩
  have h1 := h.compat _ (Subgroup.inv_mem _ ht) _ _ hrel
  rw [← (actInv_actOrbit h x₀ fuel).2 e he, h.act_inv_act] at h1
  rwa [h.mul]

/-- **The representatives lie in distinct classes**: if `t⁻¹ t'` stabilizes the class of `x₀`
for listed entries with values `t, t'`, the entries are equal. -/
theorem eq_of_mem_actOrbit (h : ActSpec act r rel S) (x₀ : X) (fuel : ℕ) {e e' : X × SLP}
    (he : e ∈ actOrbit act r S x₀ fuel) (he' : e' ∈ actOrbit act r S x₀ fuel)
    (hrel : rel (act ((SLP.eval S e.2)⁻¹ * SLP.eval S e'.2) x₀) x₀) : e = e' := by
  have hinv := actInv_actOrbit h x₀ fuel
  have h1 := h.compat _ (SLP.eval_mem_closure S e.2) _ _ hrel
  rw [h.mul, hinv.2 e' he', h.act_act_inv, hinv.2 e he] at h1
  exact (hinv.eq_of_rel h he' he h1).symm

end ActOrbit

/-! ### Homomorphisms on a generated subgroup -/

section Rep

variable {α P : Type*} [Group α] [Group P]

/-- The generators of `⟨gG⟩`, as elements of the subgroup `⟨gG⟩`. -/
def subGens (gG : List α) : List (closureList gG) :=
  gG.attach.map fun x => ⟨x.1, Subgroup.subset_closure x.2⟩

/-- The generators of `⟨gG⟩` as elements of `⟨gG⟩` map back to `gG`. -/
theorem map_subtype_subGens (gG : List α) :
    (subGens gG).map (closureList gG).subtype = gG := by
  rw [subGens, List.map_map]
  conv_rhs => rw [← List.attach_map_subtype_val gG]
  exact List.map_congr_left fun x _ => rfl

/-- Membership in `subGens`. -/
theorem mem_subGens {gG : List α} {y : closureList gG} : y ∈ subGens gG ↔ (y : α) ∈ gG := by
  simp only [subGens, List.mem_map, List.mem_attach, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2
  · intro hy
    exact ⟨⟨y.1, hy⟩, rfl⟩

/-- The generators generate `⟨gG⟩` as a group. -/
theorem closureList_subGens (gG : List α) : closureList (subGens gG) = ⊤ := by
  have hset : ({y | y ∈ subGens gG} : Set (closureList gG)) =
      Subtype.val ⁻¹' {x | x ∈ gG} := by
    ext y
    exact mem_subGens
  show Subgroup.closure {y | y ∈ subGens gG} = ⊤
  rw [hset]
  exact Subgroup.closure_closure_coe_preimage

/-- Programs over `subGens gG` evaluate to the programs over `gG`. -/
theorem coe_eval_subGens (gG : List α) (p : SLP) :
    (SLP.eval (subGens gG) p).val = SLP.eval gG p := by
  have h := SLP.eval_map (closureList gG).subtype (subGens gG) p
  rw [map_subtype_subGens] at h
  rw [h]
  rfl

/-- **Evaluating programs on the images of the generators** under a homomorphism on `⟨gG⟩`. -/
theorem eval_map_subGens {gG : List α} (φ : closureList gG →* P) (p : SLP) :
    SLP.eval ((subGens gG).map φ) p = φ ⟨SLP.eval gG p, SLP.eval_mem_closure gG p⟩ := by
  rw [SLP.eval_map]
  congr 1
  exact Subtype.ext (coe_eval_subGens gG p)

/-- The images of the generators generate the image of `⟨gG⟩`. -/
theorem range_eq_closureList_map_subGens {gG : List α} (φ : closureList gG →* P) :
    φ.range = closureList ((subGens gG).map φ) := by
  rw [MonoidHom.range_eq_map, ← closureList_subGens gG, MonoidHom.map_closure]
  congr 1
  ext z
  simp

/-- The images in the form returned by `SimpleQuotientRepOracle`. -/
theorem attach_map_eq_map_subGens (gG : List α) (φ : closureList gG →* P) :
    (gG.attach.map fun x => φ ⟨x.1, Subgroup.subset_closure x.2⟩) = (subGens gG).map φ := by
  simp only [subGens, List.map_map]
  rfl

/-- **Simple quotients have simple images**: if `φ : A →* P` has kernel `K` (in `A`) and `A/K` is
simple (`IsSimpleMod`), the image of `φ` is a simple group. -/
theorem isSimpleGroup_range_of_isSimpleMod {A K : Subgroup α} (φ : A →* P)
    (hker : φ.ker = K.subgroupOf A) (hs : IsSimpleMod K A) : IsSimpleGroup φ.range := by
  have hmemker : ∀ (a : α) (ha : a ∈ A), φ ⟨a, ha⟩ = 1 ↔ a ∈ K := by
    intro a ha
    rw [← MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf]
  have hrr : ∀ (a : α) (ha : a ∈ A), φ.rangeRestrict ⟨a, ha⟩ = 1 ↔ a ∈ K := by
    intro a ha
    rw [← hmemker a ha]
    constructor
    · intro h
      simpa using congrArg Subtype.val h
    · intro h
      exact Subtype.ext (by simpa using h)
  obtain ⟨a, ha, haK⟩ := IsConcreteLE.exists_of_lt hs.1
  have : Nontrivial φ.range :=
    ⟨⟨φ.rangeRestrict ⟨a, ha⟩, 1, fun h => haK ((hrr a ha).1 h)⟩⟩
  refine IsSimpleGroup.mk ?_
  intro Nn hNn
  set M : Subgroup α := (Nn.comap φ.rangeRestrict).map A.subtype with hMdef
  have hmemM : ∀ x, x ∈ M ↔ ∃ hx : x ∈ A, φ.rangeRestrict ⟨x, hx⟩ ∈ Nn := by
    intro x
    simp only [hMdef, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hxN⟩
      exact ⟨⟨x, hx⟩, hxN, rfl⟩
  have hKM : K ≤ M := fun k hk => (hmemM k).2 ⟨hs.1.le hk, by
    rw [(hrr k (hs.1.le hk)).2 hk]
    exact Nn.one_mem⟩
  have hMA : M ≤ A := fun x hx => ((hmemM x).1 hx).1
  have hMn : NormalIn M A := ⟨hMA, fun g hg x hx => by
    obtain ⟨hx', hxN⟩ := (hmemM x).1 hx
    refine (hmemM _).2 ⟨A.mul_mem (A.mul_mem hg hx') (A.inv_mem hg), ?_⟩
    have he : φ.rangeRestrict ⟨g * x * g⁻¹, A.mul_mem (A.mul_mem hg hx') (A.inv_mem hg)⟩ =
        φ.rangeRestrict ⟨g, hg⟩ * φ.rangeRestrict ⟨x, hx'⟩ * (φ.rangeRestrict ⟨g, hg⟩)⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul]
      rfl
    rw [he]
    exact hNn.conj_mem _ hxN _⟩
  by_cases hKlt : K < M
  · right
    have hMeq : M = A := by
      by_contra hne
      exact hs.2 M hMn hKlt (lt_of_le_of_ne hMA hne)
    rw [eq_top_iff]
    intro n _
    obtain ⟨⟨x, hx⟩, rfl⟩ := φ.rangeRestrict_surjective n
    obtain ⟨_, hxN⟩ := (hmemM x).1 (hMeq ▸ hx)
    exact hxN
  · left
    have hKM' : K = M := eq_of_le_of_not_lt hKM hKlt
    rw [eq_bot_iff]
    intro n hn
    obtain ⟨⟨x, hx⟩, rfl⟩ := φ.rangeRestrict_surjective n
    have hxM : x ∈ M := (hmemM x).2 ⟨hx, hn⟩
    rw [← hKM'] at hxM
    rw [Subgroup.mem_bot]
    exact (hrr x hx).2 hxM

/-- **Nonabelian quotients have nonabelian images.** -/
theorem not_forall_commute_range {A K : Subgroup α} (φ : A →* P)
    (hker : φ.ker = K.subgroupOf A) (hna : IsNonabelianMod K A) :
    ¬ ∀ a b : φ.range, a * b = b * a := by
  intro hc
  obtain ⟨a, ha, b, hb, hab⟩ := hna
  apply hab
  have hm : a * b * a⁻¹ * b⁻¹ ∈ A := A.mul_mem (A.mul_mem (A.mul_mem ha hb) (A.inv_mem ha))
    (A.inv_mem hb)
  have h1 := congrArg Subtype.val (hc (φ.rangeRestrict ⟨a, ha⟩) (φ.rangeRestrict ⟨b, hb⟩))
  simp only [Subgroup.coe_mul, MonoidHom.coe_rangeRestrict] at h1
  have h2 : φ ⟨a * b * a⁻¹ * b⁻¹, hm⟩ = 1 := by
    have he : (⟨a * b * a⁻¹ * b⁻¹, hm⟩ : A) = ⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹ := rfl
    rw [he, map_mul, map_mul, map_mul, map_inv, map_inv, h1]
    group
  rw [← MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf] at h2
  exact h2

/-- **Lifting a generating pair**: if `φ : A →* P` has kernel `K ≤ A` (in `A`) and the images of
`a, b ∈ A` generate the image of `φ`, then `a` and `b` generate `A` modulo `K`. -/
theorem sup_eq_of_closure_pair_eq_range {A K : Subgroup α} (hKA : K ≤ A) (φ : A →* P)
    (hker : φ.ker = K.subgroupOf A) {a b : α} (ha : a ∈ A) (hb : b ∈ A)
    (hab : Subgroup.closure {φ ⟨a, ha⟩, φ ⟨b, hb⟩} = φ.range) : closureList [a, b] ⊔ K = A := by
  have hpair : ({x | x ∈ [a, b]} : Set α) = {a, b} := by
    ext x
    simp
  apply le_antisymm
  · refine sup_le ?_ hKA
    show Subgroup.closure {x | x ∈ [a, b]} ≤ A
    rw [hpair, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ha
    · exact hb
  · intro z hz
    have hφz : φ ⟨z, hz⟩ ∈ φ.range := ⟨⟨z, hz⟩, rfl⟩
    have hcl : Subgroup.closure {φ ⟨a, ha⟩, φ ⟨b, hb⟩} =
        (Subgroup.closure {(⟨a, ha⟩ : A), ⟨b, hb⟩}).map φ := by
      rw [MonoidHom.map_closure, Set.image_pair]
    rw [← hab, hcl] at hφz
    obtain ⟨w, hw, hwz⟩ := Subgroup.mem_map.1 hφz
    have hker' : (w : α)⁻¹ * z ∈ K := by
      have hk : w⁻¹ * ⟨z, hz⟩ ∈ φ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hwz, inv_mul_cancel]
      rw [hker, Subgroup.mem_subgroupOf] at hk
      exact hk
    have hw' : (w : α) ∈ closureList [a, b] := by
      have hm := Subgroup.mem_map_of_mem A.subtype hw
      rw [MonoidHom.map_closure, Set.image_pair] at hm
      show (w : α) ∈ Subgroup.closure {x | x ∈ [a, b]}
      rw [hpair]
      exact hm
    have hz' : z = (w : α) * ((w : α)⁻¹ * z) := by group
    rw [hz']
    exact Subgroup.mul_mem_sup hw' hker'

end Rep

/-! ### Generating pairs of the simple factors -/

section GeneratingPairs

variable {N : ℕ}

/-- `⟨gT ++ gR⟩ = ⟨gT, R⟩`. -/
theorem closureList_append_eq_preimageClosure {α : Type*} [Group α] (S T : List α) :
    closureList (S ++ T) = preimageClosure S T := by
  rw [preimageClosure, closureList, closureList, closureList, ← Subgroup.closure_union]
  congr 1
  ext x
  simp

/-- **The elements of `⟨imgs⟩`**, as programs over `imgs`: the products of the successive orbit
transversals along the stabilizer chain through all points (`RadicalRemoval.cosetProgs`). -/
def eltProgs (O : MembershipOracle) {m : ℕ} (imgs : List (Perm (Fin m))) : List SLP :=
  RadicalRemoval.cosetProgs O imgs [] (List.finRange m)

/-- Every element of `⟨imgs⟩` is the value of a program of `eltProgs`. -/
theorem exists_mem_eltProgs (O : MembershipOracle) {m : ℕ} (imgs : List (Perm (Fin m)))
    {x : Perm (Fin m)} (hx : x ∈ closureList imgs) :
    ∃ P ∈ eltProgs O imgs, SLP.eval imgs P = x := by
  obtain ⟨t, ht, h, -, hfix, rfl⟩ := RadicalRemoval.exists_mem_cosetProgs O imgs id
    (fun _ _ _ _ => rfl) (List.finRange m) [] x hx (by simp)
  have h1 : h = 1 := Equiv.Perm.ext fun q => hfix q (by simp)
  rw [List.map_id] at ht
  exact ⟨t, ht, by rw [h1, mul_one]⟩

/-- **The generating-pair search**: the first pair of programs of `eltProgs` whose values
generate `⟨imgs⟩`, tested by comparing orders (`PermGroup.order`). -/
def pairProgs? (O : MembershipOracle) {m : ℕ} (imgs : List (Perm (Fin m))) :
    Option (SLP × SLP) :=
  let E := eltProgs O imgs
  (E.flatMap fun P => E.map fun Q => (P, Q)).find? fun PQ =>
    PermGroup.order O [SLP.eval imgs PQ.1, SLP.eval imgs PQ.2] == PermGroup.order O imgs

/-- `⟨x, y⟩` as a closure of a list. -/
private theorem closureList_pair {α : Type*} [Group α] (x y : α) :
    closureList [x, y] = Subgroup.closure {x, y} := by
  rw [closureList]
  congr 1
  ext z
  simp

/-- **Soundness of the order test**: a returned pair generates `⟨imgs⟩`. -/
theorem closureList_eq_of_pairProgs?_eq_some (O : MembershipOracle) {m : ℕ}
    {imgs : List (Perm (Fin m))} {P Q : SLP} (h : pairProgs? O imgs = some (P, Q)) :
    closureList [SLP.eval imgs P, SLP.eval imgs Q] = closureList imgs := by
  have htest := List.find?_some h
  simp only [beq_iff_eq, PermGroup.order_eq_card] at htest
  refine Subgroup.eq_of_le_of_card_ge ?_ htest.ge
  show Subgroup.closure _ ≤ _
  rw [Subgroup.closure_le]
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hz
  rcases hz with rfl | rfl <;> exact SLP.eval_mem_closure _ _

/-- **Completeness of the search**: if `⟨imgs⟩` has a generating pair, the search succeeds. -/
theorem isSome_pairProgs? (O : MembershipOracle) {m : ℕ} {imgs : List (Perm (Fin m))}
    {x y : Perm (Fin m)} (hx : x ∈ closureList imgs) (hy : y ∈ closureList imgs)
    (hxy : Subgroup.closure {x, y} = closureList imgs) : (pairProgs? O imgs).isSome := by
  obtain ⟨P, hP, rfl⟩ := exists_mem_eltProgs O imgs hx
  obtain ⟨Q, hQ, rfl⟩ := exists_mem_eltProgs O imgs hy
  refine List.find?_isSome.2 ⟨(P, Q), List.mem_flatMap.2 ⟨P, hP, List.mem_map.2 ⟨Q, hQ, rfl⟩⟩, ?_⟩
  simp only [beq_iff_eq, PermGroup.order_eq_card]
  show Nat.card (closureList [_, _]) = Nat.card (closureList imgs)
  rw [closureList_pair, hxy]

/-- **A generating pair of `Sᵢ = S̃ᵢ/R`, lifted to `S̃ᵢ = ⟨gT, R⟩`** (Lemma 10: "enumerate an
ordered generating pair `pᵢ` of `Sᵢ` [GK00]"): the [LST26] representation `φᵢ` of `⟨gT ++ gR⟩/R`
gives the images of the generators `gT ++ gR`; the first pair of elements of `φᵢ(S̃ᵢ)` generating
it is found by `pairProgs?` (programs over the images), and the same programs evaluated on
`gT ++ gR` give the lifted pair. If no pair is found the result is `(1, 1)`; under [GK00] a pair is
always found (`genPair_spec`). -/
def genPair (O : MembershipOracle) (OL : SimpleQuotientRepOracle) (gR gT : List (Perm (Fin N))) :
    Perm (Fin N) × Perm (Fin N) :=
  match pairProgs? O (OL.run (gT ++ gR) gR).2 with
  | some PQ => (SLP.eval (gT ++ gR) PQ.1, SLP.eval (gT ++ gR) PQ.2)
  | none => (1, 1)

/-- **Generating pairs** (Lemma 10, assuming [GK00]): for a factor `S̃ = ⟨gT, R⟩` with `R ⊴ S̃` and
`S̃/R` nonabelian simple, the search of `genPair` succeeds, both lifted elements lie in `S̃`, and
they generate `S̃` modulo `R`: `⟨ã, b̃, R⟩ = S̃`. -/
theorem genPair_spec (hGK : GuralnickKantor.{0}) (O : MembershipOracle)
    (OL : SimpleQuotientRepOracle) {gR gT : List (Perm (Fin N))}
    (hR : NormalIn (closureList gR) (preimageClosure gT gR))
    (hs : IsSimpleMod (closureList gR) (preimageClosure gT gR))
    (hna : IsNonabelianMod (closureList gR) (preimageClosure gT gR)) :
    (pairProgs? O (OL.run (gT ++ gR) gR).2).isSome ∧
      (genPair O OL gR gT).1 ∈ preimageClosure gT gR ∧
      (genPair O OL gR gT).2 ∈ preimageClosure gT gR ∧
      preimageClosure [(genPair O OL gR gT).1, (genPair O OL gR gT).2] gR =
        preimageClosure gT gR := by
  have hA := closureList_append_eq_preimageClosure gT gR
  rw [← hA] at hR hs hna ⊢
  obtain ⟨φ, hker, himgs⟩ := OL.rep (gT ++ gR) gR hR hs hna
  rw [attach_map_eq_map_subGens] at himgs
  have hrange := range_eq_closureList_map_subGens φ
  rw [← himgs] at hrange
  have hsimple : IsSimpleGroup (closureList (OL.run (gT ++ gR) gR).2) := by
    rw [← hrange]
    exact isSimpleGroup_range_of_isSimpleMod φ hker hs
  have hnc : ¬ ∀ a b : closureList (OL.run (gT ++ gR) gR).2, a * b = b * a := by
    rw [← hrange]
    exact not_forall_commute_range φ hker hna
  obtain ⟨x, hx, y, hy, hxy⟩ := hGK.exists_closure_pair_eq _ hsimple hnc
  have hsome := isSome_pairProgs? O hx hy hxy
  obtain ⟨⟨P, Q⟩, hPQ⟩ := Option.isSome_iff_exists.1 hsome
  have hgen := closureList_eq_of_pairProgs?_eq_some O hPQ
  have hval : genPair O OL gR gT = (SLP.eval (gT ++ gR) P, SLP.eval (gT ++ gR) Q) := by
    rw [genPair, hPQ]
  rw [hval]
  refine ⟨hsome, SLP.eval_mem_closure _ _, SLP.eval_mem_closure _ _, ?_⟩
  refine sup_eq_of_closure_pair_eq_range hR.1 φ hker (SLP.eval_mem_closure _ _)
    (SLP.eval_mem_closure _ _) ?_
  rw [← eval_map_subGens, ← eval_map_subGens, ← himgs, ← closureList_pair, hgen, hrange]

end GeneratingPairs

/-! ### The action on assignments -/

section Assignments

variable {α : Type*} [Group α]

/-- **Conjugation of an assignment**: `(h p)ᵢ = h pᵢ h⁻¹`, componentwise on each pair. -/
def conjPairs (g : α) (l : List (α × α)) : List (α × α) :=
  l.map fun q => (g * q.1 * g⁻¹, g * q.2 * g⁻¹)

/-- Two pairs are congruent modulo `K`, componentwise: `q.1 ≡ q'.1` and `q.2 ≡ q'.2`. -/
def PairCongr (K : Subgroup α) (q q' : α × α) : Prop :=
  q.1⁻¹ * q'.1 ∈ K ∧ q.2⁻¹ * q'.2 ∈ K

/-- Two lists of pairs are equal modulo `K` as sets: every pair of each list is congruent modulo
`K` to some pair of the other. -/
def PairSetEqv (K : Subgroup α) (l l' : List (α × α)) : Prop :=
  (∀ q ∈ l, ∃ q' ∈ l', PairCongr K q q') ∧ ∀ q' ∈ l', ∃ q ∈ l, PairCongr K q q'

/-- Membership in a conjugated assignment. -/
theorem mem_conjPairs {g : α} {l : List (α × α)} {q : α × α} :
    q ∈ conjPairs g l ↔ ∃ q₀ ∈ l, q = (g * q₀.1 * g⁻¹, g * q₀.2 * g⁻¹) := by
  simp only [conjPairs, List.mem_map]
  constructor
  · rintro ⟨q₀, hq₀, rfl⟩
    exact ⟨q₀, hq₀, rfl⟩
  · rintro ⟨q₀, hq₀, rfl⟩
    exact ⟨q₀, hq₀, rfl⟩

/-- Conjugation of assignments is an action. -/
theorem conjPairs_mul (g h : α) (l : List (α × α)) :
    conjPairs (g * h) l = conjPairs g (conjPairs h l) := by
  simp only [conjPairs, List.map_map]
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, Prod.mk.injEq]
  constructor <;> group

/-- Conjugation by `1` is the identity. -/
theorem conjPairs_one (l : List (α × α)) : conjPairs (1 : α) l = l := by
  simp [conjPairs]

/-- Congruence of pairs is reflexive. -/
theorem PairCongr.refl (K : Subgroup α) (q : α × α) : PairCongr K q q := by
  simp only [PairCongr, inv_mul_cancel]
  exact ⟨K.one_mem, K.one_mem⟩

/-- Congruence of pairs is symmetric. -/
theorem PairCongr.symm {K : Subgroup α} {q q' : α × α} (h : PairCongr K q q') :
    PairCongr K q' q := by
  refine ⟨?_, ?_⟩
  · convert K.inv_mem h.1 using 1
    group
  · convert K.inv_mem h.2 using 1
    group

/-- Congruence of pairs is transitive. -/
theorem PairCongr.trans {K : Subgroup α} {q q' q'' : α × α} (h : PairCongr K q q')
    (h' : PairCongr K q' q'') : PairCongr K q q'' := by
  refine ⟨?_, ?_⟩
  · convert K.mul_mem h.1 h'.1 using 1
    group
  · convert K.mul_mem h.2 h'.2 using 1
    group

/-- Conjugation by an element normalizing `K` preserves congruence. -/
theorem PairCongr.conj {G K : Subgroup α} (hK : Normalizes G K) {g : α} (hg : g ∈ G)
    {q q' : α × α} (h : PairCongr K q q') :
    PairCongr K (g * q.1 * g⁻¹, g * q.2 * g⁻¹) (g * q'.1 * g⁻¹, g * q'.2 * g⁻¹) := by
  refine ⟨?_, ?_⟩
  · convert hK g hg _ h.1 using 1
    group
  · convert hK g hg _ h.2 using 1
    group

/-- Equality modulo `K` as sets is an equivalence relation. -/
theorem pairSetEqv_equivalence (K : Subgroup α) : Equivalence (PairSetEqv K) where
  refl l := ⟨fun q hq => ⟨q, hq, PairCongr.refl K q⟩, fun q hq => ⟨q, hq, PairCongr.refl K q⟩⟩
  symm h := ⟨fun q hq => by
      obtain ⟨q', hq', hc⟩ := h.2 q hq
      exact ⟨q', hq', hc.symm⟩,
    fun q' hq' => by
      obtain ⟨q, hq, hc⟩ := h.1 q' hq'
      exact ⟨q, hq, hc.symm⟩⟩
  trans h h' := ⟨fun q hq => by
      obtain ⟨q', hq', hc⟩ := h.1 q hq
      obtain ⟨q'', hq'', hc'⟩ := h'.1 q' hq'
      exact ⟨q'', hq'', hc.trans hc'⟩,
    fun q'' hq'' => by
      obtain ⟨q', hq', hc'⟩ := h'.2 q'' hq''
      obtain ⟨q, hq, hc⟩ := h.2 q' hq'
      exact ⟨q, hq, hc.trans hc'⟩⟩

/-- Conjugation by an element normalizing `K` preserves equality modulo `K` as sets. -/
theorem PairSetEqv.conjPairs {G K : Subgroup α} (hK : Normalizes G K) {g : α} (hg : g ∈ G)
    {l l' : List (α × α)} (h : PairSetEqv K l l') :
    PairSetEqv K (conjPairs g l) (conjPairs g l') := by
  refine ⟨fun q hq => ?_, fun q' hq' => ?_⟩
  · obtain ⟨q₀, hq₀, rfl⟩ := mem_conjPairs.1 hq
    obtain ⟨q₁, hq₁, hc⟩ := h.1 q₀ hq₀
    exact ⟨_, mem_conjPairs.2 ⟨q₁, hq₁, rfl⟩, hc.conj hK hg⟩
  · obtain ⟨q₁, hq₁, rfl⟩ := mem_conjPairs.1 hq'
    obtain ⟨q₀, hq₀, hc⟩ := h.2 q₁ hq₁
    exact ⟨_, mem_conjPairs.2 ⟨q₀, hq₀, rfl⟩, hc.conj hK hg⟩

end Assignments

section PairStab

variable {N : ℕ}

/-- Congruence modulo `R = ⟨gR⟩` of two pairs, by constructive membership in `R`. -/
def pairCongrB (O : MembershipOracle) (gR : List (Perm (Fin N)))
    (q q' : Perm (Fin N) × Perm (Fin N)) : Bool :=
  (O.run gR (q.1⁻¹ * q'.1)).isSome && (O.run gR (q.2⁻¹ * q'.2)).isSome

/-- Equality modulo `R = ⟨gR⟩` of two lists of pairs as sets, by constructive membership. -/
def pairSetEqvB (O : MembershipOracle) (gR : List (Perm (Fin N)))
    (l l' : List (Perm (Fin N) × Perm (Fin N))) : Bool :=
  l.all (fun q => l'.any fun q' => pairCongrB O gR q q') &&
    l'.all fun q' => l.any fun q => pairCongrB O gR q q'

/-- A successful membership query is membership. -/
private theorem isSome_run_iff (O : MembershipOracle) (S : List (Perm (Fin N)))
    (g : Perm (Fin N)) : (O.run S g).isSome = true ↔ g ∈ closureList S := by
  rw [Option.isSome_iff_ne_none, ne_eq, O.run_eq_none, not_not]

/-- `pairCongrB` decides `PairCongr`. -/
theorem pairCongrB_eq_true_iff (O : MembershipOracle) (gR : List (Perm (Fin N)))
    (q q' : Perm (Fin N) × Perm (Fin N)) :
    pairCongrB O gR q q' = true ↔ PairCongr (closureList gR) q q' := by
  rw [pairCongrB, Bool.and_eq_true, isSome_run_iff, isSome_run_iff]
  rfl

/-- `pairSetEqvB` decides `PairSetEqv`. -/
theorem pairSetEqvB_eq_true_iff (O : MembershipOracle) (gR : List (Perm (Fin N)))
    (l l' : List (Perm (Fin N) × Perm (Fin N))) :
    pairSetEqvB O gR l l' = true ↔ PairSetEqv (closureList gR) l l' := by
  simp only [pairSetEqvB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    pairCongrB_eq_true_iff]
  rfl

/-- **The action on assignments satisfies the hypotheses of the orbit algorithm** when `H`
normalizes `R`. -/
theorem actSpec_conjPairs (O : MembershipOracle) {gR gH : List (Perm (Fin N))}
    (hHR : Normalizes (closureList gH) (closureList gR)) :
    ActSpec conjPairs (pairSetEqvB O gR) (PairSetEqv (closureList gR)) gH where
  mul := conjPairs_mul
  one := conjPairs_one
  decide := pairSetEqvB_eq_true_iff O gR
  equiv := pairSetEqv_equivalence _
  compat _ hg _ _ h := h.conjPairs hHR hg

/-- The fuel `N!` is at least the order of `Sym(N)`. -/
theorem nat_card_perm_le_factorial (N : ℕ) : Nat.card (Perm (Fin N)) ≤ N.factorial := by
  rw [Nat.card_perm, Nat.card_fin]

/-- **The assignment** `p = (pᵢ)_{i ∈ I_B}` of lifted generating pairs, one per factor
`S̃ᵢ = ⟨gT, R⟩` in the list `IB` (Lemma 10: "For each `i ∈ I_B`, enumerate an ordered generating
pair `pᵢ` of `Sᵢ` [GK00]. On assignments `p = (pᵢ)_{i∈I_B}` [...]"). -/
def assignment (O : MembershipOracle) (OL : SimpleQuotientRepOracle) (gR : List (Perm (Fin N)))
    (IB : List (List (Perm (Fin N)))) : List (Perm (Fin N) × Perm (Fin N)) :=
  IB.map (genPair O OL gR)

/-- **The orbit of the assignment** under `H = ⟨gH⟩` acting by conjugation, compared modulo `R` as
sets of pairs: one assignment per class, each with a program over `gH` (`actOrbit`, fuel `N!`). -/
def assignOrbit (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    (gR gH : List (Perm (Fin N))) (IB : List (List (Perm (Fin N)))) :
    List (List (Perm (Fin N) × Perm (Fin N)) × SLP) :=
  actOrbit conjPairs (pairSetEqvB O gR) gH (assignment O OL gR IB) N.factorial

/-- **Generators of `J = H_p`**, each with a program over `gH`: the Schreier generators of the
orbit of the assignment (`actSchreier`), pruned (`PermGroup.pruneBy`). -/
def pairStabGens (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    (gR gH : List (Perm (Fin N))) (IB : List (List (Perm (Fin N)))) :
    List (Perm (Fin N) × SLP) :=
  PermGroup.pruneBy O Prod.fst
    (actSchreier conjPairs (pairSetEqvB O gR) gH (assignment O OL gR IB) N.factorial)

/-- **The left transversal of `H/J`**: the values of the orbit programs, with the programs over
`gH`. -/
def pairTransversal (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    (gR gH : List (Perm (Fin N))) (IB : List (List (Perm (Fin N)))) :
    List (Perm (Fin N) × SLP) :=
  (assignOrbit O OL gR gH IB).map fun e => (SLP.eval gH e.2, e.2)

/-- `J = ⟨pairStabGens⟩`. -/
abbrev pairStab (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    (gR gH : List (Perm (Fin N))) (IB : List (List (Perm (Fin N)))) :
    Subgroup (Perm (Fin N)) :=
  closureList ((pairStabGens O OL gR gH IB).map Prod.fst)

/-- **`J = H_p`** (Lemma 10: "Let `J = H_p`"): if `H = ⟨gH⟩` normalizes `R = ⟨gR⟩`, the computed
generators generate the stabilizer in `H` of the assignment `p`, with assignments compared
modulo `R` as sets of pairs. (Under the standing hypotheses this is the paper's componentwise
stabilizer `{h | h pᵢ h⁻¹ ≡ p_{hi}}`, `mem_pairStab_iff_forall_pairCongr`.) -/
theorem mem_pairStab_iff (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    {gR gH : List (Perm (Fin N))} (IB : List (List (Perm (Fin N))))
    (hHR : Normalizes (closureList gH) (closureList gR)) (g : Perm (Fin N)) :
    g ∈ pairStab O OL gR gH IB ↔ g ∈ closureList gH ∧
      PairSetEqv (closureList gR) (conjPairs g (assignment O OL gR IB))
        (assignment O OL gR IB) := by
  have h : pairStab O OL gR gH IB = closureList ((actSchreier conjPairs (pairSetEqvB O gR) gH
      (assignment O OL gR IB) N.factorial).map Prod.fst) :=
    PermGroup.closure_pruneBy O Prod.fst
      (actSchreier conjPairs (pairSetEqvB O gR) gH (assignment O OL gR IB) N.factorial)
  rw [h]
  exact mem_closure_actSchreier_iff (actSpec_conjPairs O hHR) _ (nat_card_perm_le_factorial N) g

/-- `J ≤ H`. -/
theorem pairStab_le (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    {gR gH : List (Perm (Fin N))} (IB : List (List (Perm (Fin N))))
    (hHR : Normalizes (closureList gH) (closureList gR)) :
    pairStab O OL gR gH IB ≤ closureList gH :=
  fun g hg => ((mem_pairStab_iff O OL IB hHR g).1 hg).1

/-- The programs of the generators of `J` evaluate, over `gH`, to the generators. -/
theorem eval_pairStabGens (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    (gR gH : List (Perm (Fin N))) (IB : List (List (Perm (Fin N)))) :
    ∀ x ∈ pairStabGens O OL gR gH IB, SLP.eval gH x.2 = x.1 := fun x hx =>
  eval_actSchreier _ _ _ _ _ x ((PermGroup.sublist_pruneBy O Prod.fst _).subset hx)

/-- At most `log₂ |J|` generators are kept. -/
theorem length_pairStabGens_le (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    (gR gH : List (Perm (Fin N))) (IB : List (List (Perm (Fin N)))) :
    (pairStabGens O OL gR gH IB).length ≤ Nat.log 2 (Nat.card (pairStab O OL gR gH IB)) := by
  have h := PermGroup.closure_pruneBy O Prod.fst
    (actSchreier conjPairs (pairSetEqvB O gR) gH (assignment O OL gR IB) N.factorial)
  have hl := PermGroup.length_pruneBy_le O Prod.fst
    (actSchreier conjPairs (pairSetEqvB O gR) gH (assignment O OL gR IB) N.factorial)
  rw [← h] at hl
  exact hl

/-- **The transversal of `H/J`** (Lemma 10: "its traversal gives `J` and a transversal of
`H/J`"): if `H = ⟨gH⟩` normalizes `R`, the entries `(t, prog)` of `pairTransversal` satisfy
`eval gH prog = t`, lie in `H`, cover the left cosets of `J` in `H` (every `g ∈ H` is `t j` with
`j ∈ J`), lie in distinct cosets, and are pairwise distinct. -/
theorem pairTransversal_spec (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    {gR gH : List (Perm (Fin N))} (IB : List (List (Perm (Fin N))))
    (hHR : Normalizes (closureList gH) (closureList gR)) :
    (∀ t ∈ pairTransversal O OL gR gH IB, SLP.eval gH t.2 = t.1) ∧
      (∀ t ∈ pairTransversal O OL gR gH IB, t.1 ∈ closureList gH) ∧
      (∀ g ∈ closureList gH, ∃ t ∈ pairTransversal O OL gR gH IB,
        ∃ j ∈ pairStab O OL gR gH IB, g = t.1 * j) ∧
      (∀ t ∈ pairTransversal O OL gR gH IB, ∀ t' ∈ pairTransversal O OL gR gH IB,
        t.1⁻¹ * t'.1 ∈ pairStab O OL gR gH IB → t = t') ∧
      ((pairTransversal O OL gR gH IB).map Prod.fst).Nodup := by
  have hspec := actSpec_conjPairs O hHR
  have hmem := mem_pairStab_iff O OL IB hHR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ht
    rfl
  · intro t ht
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ht
    exact SLP.eval_mem_closure _ _
  · intro g hg
    obtain ⟨e, he, k, hk, rfl⟩ := exists_mem_actOrbit_eq_mul hspec (assignment O OL gR IB)
      (nat_card_perm_le_factorial N) hg
    exact ⟨_, List.mem_map_of_mem he, k, (hmem k).2 hk, rfl⟩
  · intro t ht t' ht' hJ
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 ht'
    rw [eq_of_mem_actOrbit hspec _ _ he he' ((hmem _).1 hJ).2]
  · rw [pairTransversal, List.map_map]
    exact (actInv_actOrbit hspec _ _).nodup_map_eval hspec

/-- `[H : J]` is at most the length of the transversal. -/
theorem relIndex_pairStab_le_length (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    {gR gH : List (Perm (Fin N))} (IB : List (List (Perm (Fin N))))
    (hHR : Normalizes (closureList gH) (closureList gR)) :
    (pairStab O OL gR gH IB).relIndex (closureList gH) ≤
      (pairTransversal O OL gR gH IB).length := by
  obtain ⟨-, hT, hcov, -, -⟩ := pairTransversal_spec O OL IB hHR
  have h := RadicalRemoval.relIndex_le_length ((pairTransversal O OL gR gH IB).map Prod.fst)
    (G := closureList gH) (H := pairStab O OL gR gH IB)
    (fun t ht => by
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
      exact hT t₀ ht₀)
    (fun g hg => by
      obtain ⟨t, ht, j, hj, rfl⟩ := hcov g hg
      exact ⟨t.1, List.mem_map_of_mem ht, j, hj, rfl⟩)
  rwa [List.length_map] at h

end PairStab

/-! ### Factors, pairs, and the kernel argument -/

section Structure

variable {α : Type*} [Group α] {ι : Type*}

/-- **Standing hypotheses on the factors `F i` (`i ∈ I_B`) and their pairs `pr i`**: each
`F i/K` is a minimal normal subgroup of `Sg/K` (a simple factor of the socle), the factors are
pairwise distinct, and each pair generates its factor modulo `K`. -/
structure PairData (K Sg : Subgroup α) (IB : List ι) (F : ι → Subgroup α) (pr : ι → α × α) :
    Prop where
  /-- Each `F i/K` is a minimal normal subgroup of `Sg/K`. -/
  minimal : ∀ i ∈ IB, IsMinimalNormalMod K Sg (F i)
  /-- The factors are pairwise distinct. -/
  nodup : (IB.map F).Nodup
  /-- Each pair generates its factor modulo `K`. -/
  generates : ∀ i ∈ IB, closureList [(pr i).1, (pr i).2] ⊔ K = F i

variable {K Sg : Subgroup α} {IB : List ι} {F : ι → Subgroup α} {pr : ι → α × α}

omit [Group α] in
private theorem mem_pair_iff {x a b : α} : x ∈ ({y | y ∈ [a, b]} : Set α) ↔ x = a ∨ x = b := by
  simp

/-- `K ≤ F i`. -/
theorem PairData.base_le (hd : PairData K Sg IB F pr) {i : ι} (hi : i ∈ IB) : K ≤ F i :=
  (hd.minimal i hi).1.le

/-- The first element of a pair lies in its factor. -/
theorem PairData.fst_mem (hd : PairData K Sg IB F pr) {i : ι} (hi : i ∈ IB) : (pr i).1 ∈ F i := by
  rw [← hd.generates i hi]
  exact (le_sup_left : closureList _ ≤ _) (Subgroup.subset_closure (by simp))

/-- The second element of a pair lies in its factor. -/
theorem PairData.snd_mem (hd : PairData K Sg IB F pr) {i : ι} (hi : i ∈ IB) : (pr i).2 ∈ F i := by
  rw [← hd.generates i hi]
  exact (le_sup_left : closureList _ ≤ _) (Subgroup.subset_closure (by simp))

/-- **A pair determines its factor**: if the pair of `i` lies in the factor `F j`, then `i = j`
(`F i ≤ F j` by generation, then equality by minimality, then distinctness). -/
theorem PairData.eq_of_mem (hd : PairData K Sg IB F pr) {i j : ι} (hi : i ∈ IB) (hj : j ∈ IB)
    (h1 : (pr i).1 ∈ F j) (h2 : (pr i).2 ∈ F j) : i = j := by
  have hle : F i ≤ F j := by
    rw [← hd.generates i hi]
    refine sup_le ?_ (hd.base_le hj)
    show Subgroup.closure {x | x ∈ [(pr i).1, (pr i).2]} ≤ F j
    rw [Subgroup.closure_le]
    intro x hx
    rcases mem_pair_iff.1 hx with rfl | rfl
    · exact h1
    · exact h2
  have heq : F i = F j := by
    by_contra hne
    exact (hd.minimal j hj).2.2 (F i) (hd.minimal i hi).2.1 (hd.minimal i hi).1
      (lt_of_le_of_ne hle hne)
  exact List.inj_on_of_nodup_map hd.nodup hi hj heq

/-- If `h` fixes the assignment modulo `K` (as sets of pairs) and conjugates the pair of `i`
into the factor `F j`, then `h pᵢ h⁻¹ ≡ p_j` modulo `K`. -/
theorem PairData.pairCongr_of_conj_mem (hd : PairData K Sg IB F pr) {h : α}
    (heqv : PairSetEqv K (conjPairs h (IB.map pr)) (IB.map pr)) {i j : ι} (hi : i ∈ IB)
    (hj : j ∈ IB) (h1 : h * (pr i).1 * h⁻¹ ∈ F j) (h2 : h * (pr i).2 * h⁻¹ ∈ F j) :
    PairCongr K (h * (pr i).1 * h⁻¹, h * (pr i).2 * h⁻¹) (pr j) := by
  obtain ⟨q', hq', hc⟩ := heqv.1 _ (mem_conjPairs.2 ⟨pr i, List.mem_map_of_mem hi, rfl⟩)
  obtain ⟨i'', hi'', rfl⟩ := List.mem_map.1 hq'
  have hm1 : (pr i'').1 ∈ F j := by
    have := (F j).mul_mem h1 (hd.base_le hj hc.1)
    rwa [mul_inv_cancel_left] at this
  have hm2 : (pr i'').2 ∈ F j := by
    have := (F j).mul_mem h2 (hd.base_le hj hc.2)
    rwa [mul_inv_cancel_left] at this
  rwa [← hd.eq_of_mem hi'' hj hm1 hm2]

/-- **The paper's componentwise form of `J = H_p`.** Suppose `H` permutes the factors
(`hinv`: for `h ∈ H` and `i ∈ I_B`, `h F i h⁻¹ = F i'` for some `i' ∈ I_B`). Then for `h ∈ H`, the
conjugated assignment equals the assignment modulo `K` as sets of pairs iff
`h pᵢ h⁻¹ ≡ p_{hi}` modulo `K` for every `i`, where `hi` is the index with `h F i h⁻¹ = F (hi)`
(Lemma 10: "`(hp)_{hi} = h pᵢ h⁻¹`"). -/
theorem PairData.pairSetEqv_conjPairs_iff (hd : PairData K Sg IB F pr) {H : Subgroup α}
    (hinv : ∀ h ∈ H, ∀ i ∈ IB, ∃ i' ∈ IB, ∀ x, h * x * h⁻¹ ∈ F i' ↔ x ∈ F i) {h : α}
    (hh : h ∈ H) :
    PairSetEqv K (conjPairs h (IB.map pr)) (IB.map pr) ↔
      ∀ i ∈ IB, ∀ i' ∈ IB, (∀ x, h * x * h⁻¹ ∈ F i' ↔ x ∈ F i) →
        PairCongr K (h * (pr i).1 * h⁻¹, h * (pr i).2 * h⁻¹) (pr i') := by
  constructor
  · intro heqv i hi i' hi' hconj
    exact hd.pairCongr_of_conj_mem heqv hi hi' ((hconj _).2 (hd.fst_mem hi))
      ((hconj _).2 (hd.snd_mem hi))
  · intro hall
    refine ⟨fun q hq => ?_, fun q' hq' => ?_⟩
    · obtain ⟨q₀, hq₀, rfl⟩ := mem_conjPairs.1 hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq₀
      obtain ⟨i', hi', hconj⟩ := hinv h hh i hi
      exact ⟨pr i', List.mem_map_of_mem hi', hall i hi i' hi' hconj⟩
    · obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hq'
      obtain ⟨i, hi, hconj⟩ := hinv h⁻¹ (H.inv_mem hh) i' hi'
      have hconj' : ∀ x, h * x * h⁻¹ ∈ F i' ↔ x ∈ F i := fun x => by
        rw [← hconj (h * x * h⁻¹)]
        simp only [inv_inv]
        group
      exact ⟨_, mem_conjPairs.2 ⟨pr i, List.mem_map_of_mem hi, rfl⟩, hall i hi i' hi' hconj'⟩

/-- The elements of `G` that `h` centralizes modulo `K` (for `G` normalizing `K`): a subgroup. -/
def centralizedMod (G K : Subgroup α) (hK : Normalizes G K) (h : α) : Subgroup α where
  carrier := {y | y ∈ G ∧ h⁻¹ * y * h * y⁻¹ ∈ K}
  mul_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨G.mul_mem hy hz, ?_⟩
    convert K.mul_mem hy' (hK y hy _ hz') using 1
    group
  one_mem' := ⟨G.one_mem, by simp [K.one_mem]⟩
  inv_mem' := by
    rintro y ⟨hy, hy'⟩
    refine ⟨G.inv_mem hy, ?_⟩
    convert hK y⁻¹ (G.inv_mem hy) _ (K.inv_mem hy') using 1
    group

/-- `CentralizesMod` as containment in `centralizedMod`. -/
theorem centralizesMod_iff_le_centralizedMod {G K B : Subgroup α} (hK : Normalizes G K) {h : α}
    (hB : B ≤ G) : CentralizesMod K h B ↔ B ≤ centralizedMod G K hK h :=
  ⟨fun hc _ hb => ⟨hB hb, hc _ hb⟩, fun hle _ hb => (hle hb).2⟩

/-- Every `h ∈ G` centralizes `K` modulo `K`. -/
theorem base_le_centralizedMod {G K : Subgroup α} (hK : Normalizes G K) (hKG : K ≤ G) {h : α}
    (hh : h ∈ G) : K ≤ centralizedMod G K hK h := fun k hk =>
  ⟨hKG hk, by
    convert K.mul_mem (hK h⁻¹ (G.inv_mem hh) k hk) (K.inv_mem hk) using 1
    group⟩

/-- **An element fixing a generating pair modulo `K` centralizes the generated subgroup modulo
`K`** (Lemma 10: "it [...] fixes its ordered generating pair. It therefore centralizes `S`"; the
form modulo `K` of `conj_eq_of_closure_pair_eq`). -/
theorem centralizesMod_of_pairCongr {G K : Subgroup α} (hK : Normalizes G K) (hKG : K ≤ G)
    {a b h : α} (ha : a ∈ G) (hb : b ∈ G) (hh : h ∈ G)
    (hc : PairCongr K (h * a * h⁻¹, h * b * h⁻¹) (a, b)) :
    CentralizesMod K h (closureList [a, b] ⊔ K) := by
  have key : ∀ x ∈ G, (h * x * h⁻¹)⁻¹ * x ∈ K → h⁻¹ * x * h * x⁻¹ ∈ K := by
    intro x hx hcx
    convert hK x hx _ (hK h⁻¹ (G.inv_mem hh) _ hcx) using 1
    group
  have hab : closureList [a, b] ≤ G := by
    show Subgroup.closure {x | x ∈ [a, b]} ≤ G
    rw [Subgroup.closure_le]
    intro x hx
    rcases mem_pair_iff.1 hx with rfl | rfl
    · exact ha
    · exact hb
  rw [centralizesMod_iff_le_centralizedMod hK (sup_le hab hKG)]
  refine sup_le ?_ (base_le_centralizedMod hK hKG hh)
  show Subgroup.closure {x | x ∈ [a, b]} ≤ _
  rw [Subgroup.closure_le]
  intro x hx
  rcases mem_pair_iff.1 hx with rfl | rfl
  · exact ⟨ha, key _ ha hc.1⟩
  · exact ⟨hb, key _ hb hc.2⟩

/-- **Faithfulness on `I_B`** (Lemma 10: "For `i ∈ I_B` it fixes `i` and hence fixes its ordered
generating pair"): an element `h ∈ G` that fixes the assignment modulo `K` (as sets of pairs)
and normalizes the factor `F i` centralizes `F i` modulo `K`. -/
theorem PairData.centralizesMod_of_pairSetEqv (hd : PairData K Sg IB F pr) {G : Subgroup α}
    (hK : Normalizes G K) (hKG : K ≤ G) (hFG : ∀ i ∈ IB, F i ≤ G) {h : α} (hh : h ∈ G)
    (heqv : PairSetEqv K (conjPairs h (IB.map pr)) (IB.map pr)) {i : ι} (hi : i ∈ IB)
    (hfix : ∀ x ∈ F i, h * x * h⁻¹ ∈ F i) : CentralizesMod K h (F i) := by
  have hc := hd.pairCongr_of_conj_mem heqv hi hi (hfix _ (hd.fst_mem hi)) (hfix _ (hd.snd_mem hi))
  have := centralizesMod_of_pairCongr hK hKG (hFG i hi (hd.fst_mem hi))
    (hFG i hi (hd.snd_mem hi)) hh hc
  rwa [hd.generates i hi] at this

/-- **The kernel is trivial** (Lemma 10: "It therefore centralizes `S`, and is the identity in
`H`"): if `G/K` has no nontrivial abelian normal subgroup, `Ts` lists the simple factors of the
socle, `H ≤ G` with `H ∩ K = 1` (Lemma 9), and `h ∈ H` centralizes every factor modulo `K`, then
`h = 1`. -/
theorem eq_one_of_centralizesMod_factors [Finite α] {G H : Subgroup α} (hKG : NormalIn K G)
    (hab : NoAbelianNormalMod K G) {Ts : List (Subgroup α)}
    (hTs : IsSimpleFactorList K (socleMod K G) Ts) (hHG : H ≤ G)
    (hHK : ∀ g ∈ H, g ∈ K → g = 1) {h : α} (hh : h ∈ H) (hc : ∀ T ∈ Ts, CentralizesMod K h T) :
    h = 1 := by
  have hSG := socleMod_le hKG
  have hTG : ∀ T ∈ Ts, T ≤ G := fun T hT => (hTs.normalIn T hT).1.trans hSG
  have hcS : CentralizesMod K h (socleMod K G) := by
    rw [centralizesMod_iff_le_centralizedMod hKG.2 hSG, ← hTs.sup_eq]
    exact sup_le (base_le_centralizedMod hKG.2 hKG.1 (hHG hh)) (sSup_le fun T hT =>
      (centralizesMod_iff_le_centralizedMod hKG.2 (hTG T hT)).1 (hc T hT))
  exact hHK h hh (mem_of_centralizesMod_socleMod hKG hab (hHG hh) hcS)

/-- If `H` permutes the factors, every pair of a conjugated assignment lies in some factor. -/
theorem PairData.exists_factor_of_mem_conjPairs (hd : PairData K Sg IB F pr) {H : Subgroup α}
    (hinv : ∀ h ∈ H, ∀ i ∈ IB, ∃ i' ∈ IB, ∀ x, h * x * h⁻¹ ∈ F i' ↔ x ∈ F i) {h : α}
    (hh : h ∈ H) {q : α × α} (hq : q ∈ conjPairs h (IB.map pr)) :
    ∃ i' ∈ IB, q.1 ∈ F i' ∧ q.2 ∈ F i' := by
  obtain ⟨q₀, hq₀, rfl⟩ := mem_conjPairs.1 hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq₀
  obtain ⟨i', hi', hconj⟩ := hinv h hh i hi
  exact ⟨i', hi', (hconj _).2 (hd.fst_mem hi), (hconj _).2 (hd.snd_mem hi)⟩

/-- If `H` permutes the factors, every factor contains a pair of each conjugated assignment. -/
theorem PairData.exists_mem_conjPairs_of_mem (hd : PairData K Sg IB F pr) {H : Subgroup α}
    (hinv : ∀ h ∈ H, ∀ i ∈ IB, ∃ i' ∈ IB, ∀ x, h * x * h⁻¹ ∈ F i' ↔ x ∈ F i) {h : α}
    (hh : h ∈ H) {i' : ι} (hi' : i' ∈ IB) :
    ∃ q ∈ conjPairs h (IB.map pr), q.1 ∈ F i' ∧ q.2 ∈ F i' := by
  obtain ⟨i, hi, hconj⟩ := hinv h⁻¹ (H.inv_mem hh) i' hi'
  have hfwd : ∀ x ∈ F i, h * x * h⁻¹ ∈ F i' := fun x hx => by
    rw [← hconj]
    have e : h⁻¹ * (h * x * h⁻¹) * h⁻¹⁻¹ = x := by group
    rwa [e]
  exact ⟨_, mem_conjPairs.2 ⟨pr i, List.mem_map_of_mem hi, rfl⟩, hfwd _ (hd.fst_mem hi),
    hfwd _ (hd.snd_mem hi)⟩

/-- If `H` permutes the factors, two pairs of a conjugated assignment in the same factor come
from the same index. -/
theorem PairData.eq_of_conj_mem (hd : PairData K Sg IB F pr) {H : Subgroup α}
    (hinv : ∀ h ∈ H, ∀ i ∈ IB, ∃ i' ∈ IB, ∀ x, h * x * h⁻¹ ∈ F i' ↔ x ∈ F i) {h : α}
    (hh : h ∈ H) {i i₀ i' : ι} (hi : i ∈ IB) (hi₀ : i₀ ∈ IB) (hi' : i' ∈ IB)
    (h1 : h * (pr i).1 * h⁻¹ ∈ F i') (h2 : h * (pr i).2 * h⁻¹ ∈ F i')
    (h1₀ : h * (pr i₀).1 * h⁻¹ ∈ F i') (h2₀ : h * (pr i₀).2 * h⁻¹ ∈ F i') : i = i₀ := by
  obtain ⟨i'', hi'', hconj⟩ := hinv h⁻¹ (H.inv_mem hh) i' hi'
  have hback : ∀ x, h * x * h⁻¹ ∈ F i' → x ∈ F i'' := fun x hx => by
    have hx' := (hconj _).2 hx
    have e : h⁻¹ * (h * x * h⁻¹) * h⁻¹⁻¹ = x := by group
    rwa [e] at hx'
  rw [hd.eq_of_mem hi hi'' (hback _ h1) (hback _ h2),
    hd.eq_of_mem hi₀ hi'' (hback _ h1₀) (hback _ h2₀)]

/-- **The orbit bound** (Lemma 10: "The orbit has size at most `∏_{i∈I_B} |Sᵢ|² = |S_B|²`"): if
`H` permutes the factors (`hinv`), a list of conjugates `h p` (`h ∈ H`) of the assignment that
are pairwise distinct modulo `K` as sets of pairs has at most `∏ᵢ [F i : K]²` entries. (A
conjugate `h p` has exactly one pair in each factor, `F (hi)`, and is determined modulo `K` by
the classes of these pairs in `∏ᵢ (F i/K)²`.) -/
theorem PairData.length_le_prod [Finite α] (hd : PairData K Sg IB F pr) {H : Subgroup α}
    (hinv : ∀ h ∈ H, ∀ i ∈ IB, ∃ i' ∈ IB, ∀ x, h * x * h⁻¹ ∈ F i' ↔ x ∈ F i)
    {L : List (List (α × α))} (hL : L.Pairwise fun l l' => ¬ PairSetEqv K l l')
    (hLH : ∀ l ∈ L, ∃ h ∈ H, l = conjPairs h (IB.map pr)) :
    L.length ≤ (IB.map fun i => (K.relIndex (F i)) ^ 2).prod := by
  classical
  let cls : (j : Fin IB.length) → α → ↥(F IB[j]) ⧸ K.subgroupOf (F IB[j]) := fun j x =>
    if hx : x ∈ F IB[j] then QuotientGroup.mk ⟨x, hx⟩ else QuotientGroup.mk 1
  have hcls : ∀ (j : Fin IB.length) (x y : α), x ∈ F IB[j] → y ∈ F IB[j] →
      cls j x = cls j y → x⁻¹ * y ∈ K := by
    intro j x y hx hy hxy
    simp only [cls, hx, hy, ↓reduceDIte] at hxy
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hxy
    simpa using hxy
  let P : Fin IB.length → α × α → Bool := fun j q => decide (q.1 ∈ F IB[j] ∧ q.2 ∈ F IB[j])
  let Ψ : List (α × α) → (j : Fin IB.length) →
      (↥(F IB[j]) ⧸ K.subgroupOf (F IB[j])) × (↥(F IB[j]) ⧸ K.subgroupOf (F IB[j])) :=
    fun l j => ((l.find? (P j)).map fun q => (cls j q.1, cls j q.2)).getD
      (QuotientGroup.mk 1, QuotientGroup.mk 1)
  have hΨ : ∀ l j q, l.find? (P j) = some q → Ψ l j = (cls j q.1, cls j q.2) := by
    intro l j q hq
    simp only [Ψ, hq, Option.map_some, Option.getD_some]
  have hfind : ∀ l ∈ L, ∀ j : Fin IB.length, ∃ q ∈ l, l.find? (P j) = some q ∧
      q.1 ∈ F IB[j] ∧ q.2 ∈ F IB[j] := by
    intro l hl j
    obtain ⟨h, hh, rfl⟩ := hLH l hl
    obtain ⟨q, hq, hq1, hq2⟩ := hd.exists_mem_conjPairs_of_mem hinv hh (List.getElem_mem j.2)
    have hs : ((conjPairs h (IB.map pr)).find? (P j)).isSome :=
      List.find?_isSome.2 ⟨q, hq, by simp [P, hq1, hq2]⟩
    obtain ⟨q₀, hq₀⟩ := Option.isSome_iff_exists.1 hs
    have hP := List.find?_some hq₀
    simp only [P, decide_eq_true_eq] at hP
    exact ⟨q₀, List.mem_of_find?_eq_some hq₀, hq₀, hP.1, hP.2⟩
  have huniq : ∀ l ∈ L, ∀ j : Fin IB.length, ∀ q ∈ l, q.1 ∈ F IB[j] → q.2 ∈ F IB[j] →
      l.find? (P j) = some q := by
    intro l hl j q hq hq1 hq2
    obtain ⟨q₀, hq₀, hf, hq₀1, hq₀2⟩ := hfind l hl j
    rw [hf]
    obtain ⟨h, hh, rfl⟩ := hLH l hl
    obtain ⟨a, ha, rfl⟩ := mem_conjPairs.1 hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨a₀, ha₀, rfl⟩ := mem_conjPairs.1 hq₀
    obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.1 ha₀
    rw [hd.eq_of_conj_mem hinv hh hi hi₀ (List.getElem_mem j.2) hq1 hq2 hq₀1 hq₀2]
  have hclaim : ∀ l ∈ L, ∀ l' ∈ L, Ψ l = Ψ l' → ∀ q ∈ l, ∃ q' ∈ l', PairCongr K q q' := by
    intro l hl l' hl' hΨeq q hq
    obtain ⟨h, hh, hlh⟩ := hLH l hl
    obtain ⟨i', hi', hq1, hq2⟩ := hd.exists_factor_of_mem_conjPairs hinv hh (hlh ▸ hq)
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hi'
    have h1 := hΨ l ⟨n, hn⟩ q (huniq l hl ⟨n, hn⟩ q hq hq1 hq2)
    obtain ⟨q', hq', hf', hq'1, hq'2⟩ := hfind l' hl' ⟨n, hn⟩
    have h2 := hΨ l' ⟨n, hn⟩ q' hf'
    have h3 := congrFun hΨeq ⟨n, hn⟩
    rw [h1, h2, Prod.mk.injEq] at h3
    exact ⟨q', hq', hcls _ _ _ hq1 hq'1 h3.1, hcls _ _ _ hq2 hq'2 h3.2⟩
  have hLnd : L.Nodup := hL.imp fun {a b} (hab : ¬ PairSetEqv K a b) (heq : a = b) => by
    subst heq
    exact hab ((pairSetEqv_equivalence K).refl a)
  have hinj : Function.Injective fun n : Fin L.length => Ψ L[n] := by
    intro n n' hnn
    have hnn' : Ψ L[n] = Ψ L[n'] := hnn
    have : Std.Symm (fun l l' : List (α × α) => ¬ PairSetEqv K l l') :=
      ⟨fun _ _ hab hba => hab ((pairSetEqv_equivalence K).symm hba)⟩
    have heqv : PairSetEqv K L[n] L[n'] := by
      refine ⟨hclaim _ (List.getElem_mem n.2) _ (List.getElem_mem n'.2) hnn', fun q' hq' => ?_⟩
      obtain ⟨q, hq, hc⟩ :=
        hclaim _ (List.getElem_mem n'.2) _ (List.getElem_mem n.2) hnn'.symm q' hq'
      exact ⟨q, hq, hc.symm⟩
    by_contra hne
    have hne' : L[n] ≠ L[n'] := fun h => hne (Fin.ext ((hLnd.getElem_inj_iff).1 h))
    exact hL.forall (List.getElem_mem n.2) (List.getElem_mem n'.2) hne' heqv
  have hcard := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin, Nat.card_pi] at hcard
  calc L.length ≤ _ := hcard
    _ = ∏ j : Fin IB.length, (K.relIndex (F IB[j])) ^ 2 := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Nat.card_prod, sq]
      rfl
    _ = (IB.map fun i => (K.relIndex (F i)) ^ 2).prod := by
      rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
      rfl

end Structure

/-! ### Products of transversals -/

section ProdTransversal

variable {Γ : Type*} [Group Γ]

/-- The products `t₁ t₂` for `t₁ ∈ T₁`, `t₂ ∈ T₂` (Lemma 10: "Multiply the two transversals to
obtain one for `G/J`"). -/
def prodTransversal (T₁ T₂ : List Γ) : List Γ :=
  T₁.flatMap fun t₁ => T₂.map fun t₂ => t₁ * t₂

/-- `|T₁ T₂| = |T₁| |T₂|`. -/
theorem length_prodTransversal (T₁ T₂ : List Γ) :
    (prodTransversal T₁ T₂).length = T₁.length * T₂.length :=
  RadicalRemoval.length_flatMap_const fun _ _ => List.length_map _

/-- **Products of left transversals**: if `T₁` is a left transversal of `H` in `G` and `T₂` one of
`J` in `H` (contained in the group, covering the left cosets, distinct cosets), then the products
`t₁ t₂` form a left transversal of `J` in `G`. -/
theorem prodTransversal_spec {G H J : Subgroup Γ} {T₁ T₂ : List Γ} (hJH : J ≤ H) (hHG : H ≤ G)
    (h₁ : ∀ t ∈ T₁, t ∈ G) (hcov₁ : ∀ g ∈ G, ∃ t ∈ T₁, ∃ h ∈ H, g = t * h)
    (hdist₁ : ∀ t ∈ T₁, ∀ t' ∈ T₁, t⁻¹ * t' ∈ H → t = t')
    (h₂ : ∀ t ∈ T₂, t ∈ H) (hcov₂ : ∀ h ∈ H, ∃ t ∈ T₂, ∃ j ∈ J, h = t * j)
    (hdist₂ : ∀ t ∈ T₂, ∀ t' ∈ T₂, t⁻¹ * t' ∈ J → t = t') :
    (∀ t ∈ prodTransversal T₁ T₂, t ∈ G) ∧
      (∀ g ∈ G, ∃ t ∈ prodTransversal T₁ T₂, ∃ j ∈ J, g = t * j) ∧
      (∀ t ∈ prodTransversal T₁ T₂, ∀ t' ∈ prodTransversal T₁ T₂, t⁻¹ * t' ∈ J → t = t') := by
  have hmem : ∀ {t : Γ}, t ∈ prodTransversal T₁ T₂ ↔ ∃ t₁ ∈ T₁, ∃ t₂ ∈ T₂, t = t₁ * t₂ := by
    intro t
    simp only [prodTransversal, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨t₁, ht₁, t₂, ht₂, rfl⟩
      exact ⟨t₁, ht₁, t₂, ht₂, rfl⟩
    · rintro ⟨t₁, ht₁, t₂, ht₂, rfl⟩
      exact ⟨t₁, ht₁, t₂, ht₂, rfl⟩
  refine ⟨fun t ht => ?_, fun g hg => ?_, fun t ht t' ht' hJ => ?_⟩
  · obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := hmem.1 ht
    exact G.mul_mem (h₁ t₁ ht₁) (hHG (h₂ t₂ ht₂))
  · obtain ⟨t₁, ht₁, h, hh, rfl⟩ := hcov₁ g hg
    obtain ⟨t₂, ht₂, j, hj, rfl⟩ := hcov₂ h hh
    exact ⟨t₁ * t₂, hmem.2 ⟨t₁, ht₁, t₂, ht₂, rfl⟩, j, hj, by group⟩
  · obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := hmem.1 ht
    obtain ⟨t₁', ht₁', t₂', ht₂', rfl⟩ := hmem.1 ht'
    have hH : t₁⁻¹ * t₁' ∈ H := by
      have := H.mul_mem (H.mul_mem (h₂ t₂ ht₂) (hJH hJ)) (H.inv_mem (h₂ t₂' ht₂'))
      convert this using 1
      group
    obtain rfl := hdist₁ t₁ ht₁ t₁' ht₁' hH
    have hJ' : t₂⁻¹ * t₂' ∈ J := by
      convert hJ using 1
      group
    rw [hdist₂ t₂ ht₂ t₂' ht₂' hJ']

/-- **The index of `J` in `G` is at most `|T₁| |T₂|`.** -/
theorem relIndex_le_length_mul_length {G H J : Subgroup Γ} {T₁ T₂ : List Γ} (hJH : J ≤ H)
    (hHG : H ≤ G) (h₁ : ∀ t ∈ T₁, t ∈ G) (hcov₁ : ∀ g ∈ G, ∃ t ∈ T₁, ∃ h ∈ H, g = t * h)
    (hdist₁ : ∀ t ∈ T₁, ∀ t' ∈ T₁, t⁻¹ * t' ∈ H → t = t')
    (h₂ : ∀ t ∈ T₂, t ∈ H) (hcov₂ : ∀ h ∈ H, ∃ t ∈ T₂, ∃ j ∈ J, h = t * j)
    (hdist₂ : ∀ t ∈ T₂, ∀ t' ∈ T₂, t⁻¹ * t' ∈ J → t = t') :
    J.relIndex G ≤ T₁.length * T₂.length := by
  obtain ⟨hT, hcov, -⟩ := prodTransversal_spec hJH hHG h₁ hcov₁ hdist₁ h₂ hcov₂ hdist₂
  rw [← length_prodTransversal]
  exact RadicalRemoval.relIndex_le_length _ hT hcov

end ProdTransversal

/-! ### Lemma 10, last paragraph -/

section Main

variable {N : ℕ}

/-- Conjugating a subgroup: `F' = h F h⁻¹` exactly when `h x h⁻¹ ∈ F' ↔ x ∈ F` for all `x`. -/
theorem eq_map_conj_iff {α : Type*} [Group α] {F F' : Subgroup α} {h : α} :
    F' = F.map (MulAut.conj h).toMonoidHom ↔ ∀ x, h * x * h⁻¹ ∈ F' ↔ x ∈ F := by
  constructor
  · rintro rfl x
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyx
      have hyx' : y = x := mul_left_cancel (mul_right_cancel hyx)
      rwa [← hyx']
    · intro hx
      exact ⟨x, hx, rfl⟩
  · intro hiff
    ext y
    rw [Subgroup.mem_map]
    constructor
    · intro hy
      refine ⟨h⁻¹ * y * h, (hiff _).1 (by convert hy using 1; group), ?_⟩
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · rintro ⟨x, hx, rfl⟩
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact (hiff x).2 hx

/-- **The factors of `I_B` and the computed pairs satisfy the standing hypotheses** (assuming
[GK00]): if the preimages of `Ts` list the simple factors of `Sg/R` (`IsSimpleFactorList`, e.g.
the output of `socleFactorsF`, `socleFactorsF_spec`) and `IB` is a sublist of `Ts`, then the
factors of `IB` are minimal normal and distinct, and each lifted pair `genPair` generates its
factor modulo `R`. -/
theorem pairData_genPair (hGK : GuralnickKantor.{0}) (O : MembershipOracle)
    (OL : SimpleQuotientRepOracle) {gR : List (Perm (Fin N))} {Sg : Subgroup (Perm (Fin N))}
    {Ts IB : List (List (Perm (Fin N)))}
    (hTs : IsSimpleFactorList (closureList gR) Sg (Ts.map fun gT => preimageClosure gT gR))
    (hIB : IB.Sublist Ts) :
    PairData (closureList gR) Sg IB (fun gT => preimageClosure gT gR) (genPair O OL gR) where
  minimal gT hgT := hTs.isMinimalNormalMod (List.mem_map_of_mem (hIB.subset hgT))
  nodup := hTs.nodup.sublist (hIB.map _)
  generates gT hgT := by
    have hT := List.mem_map_of_mem (f := fun gT => preimageClosure gT gR) (hIB.subset hgT)
    have hR : NormalIn (closureList gR) (preimageClosure gT gR) :=
      ⟨(hTs.isSimpleMod _ hT).1.le, fun a ha b hb =>
        hTs.base_normalIn.2 a ((hTs.normalIn _ hT).1 ha) b hb⟩
    exact (genPair_spec hGK O OL hR (hTs.isSimpleMod _ hT) (hTs.isNonabelianMod _ hT)).2.2.2

/-- **`J = H_p` in the paper's componentwise form** (Lemma 10: "On assignments `p = (pᵢ)_{i∈I_B}`
let `H` act by `(hp)_{hi} = h pᵢ h⁻¹`, componentwise on each pair. Let `J = H_p`"), assuming
[GK00]. Let the preimages of `Ts` list the simple factors of `Sg/R`, `IB` a sublist of `Ts`, `H`
normalize `R` and permute the factors of `IB` by conjugation (`hinv`). Then `g ∈ J` iff `g ∈ H` and
`g pᵢ g⁻¹ ≡ p_{gi}` modulo `R` (componentwise) for every factor `i` of `IB`, where `gi` is the
factor with `S̃_{gi} = g S̃ᵢ g⁻¹`. -/
theorem mem_pairStab_iff_forall_pairCongr (hGK : GuralnickKantor.{0}) (O : MembershipOracle)
    (OL : SimpleQuotientRepOracle) {gR gH : List (Perm (Fin N))} {Sg : Subgroup (Perm (Fin N))}
    {Ts IB : List (List (Perm (Fin N)))}
    (hTs : IsSimpleFactorList (closureList gR) Sg (Ts.map fun gT => preimageClosure gT gR))
    (hIB : IB.Sublist Ts) (hHR : Normalizes (closureList gH) (closureList gR))
    (hinv : ∀ h ∈ closureList gH, ∀ gT ∈ IB, ∃ gT' ∈ IB,
      preimageClosure gT' gR = (preimageClosure gT gR).map (MulAut.conj h).toMonoidHom)
    (g : Perm (Fin N)) :
    g ∈ pairStab O OL gR gH IB ↔ g ∈ closureList gH ∧ ∀ gT ∈ IB, ∀ gT' ∈ IB,
      preimageClosure gT' gR = (preimageClosure gT gR).map (MulAut.conj g).toMonoidHom →
        PairCongr (closureList gR)
          (g * (genPair O OL gR gT).1 * g⁻¹, g * (genPair O OL gR gT).2 * g⁻¹)
          (genPair O OL gR gT') := by
  have hd := pairData_genPair hGK O OL hTs hIB
  have hinv' : ∀ h ∈ closureList gH, ∀ gT ∈ IB, ∃ gT' ∈ IB,
      ∀ x, h * x * h⁻¹ ∈ preimageClosure gT' gR ↔ x ∈ preimageClosure gT gR := by
    intro h hh gT hgT
    obtain ⟨gT', hgT', heq⟩ := hinv h hh gT hgT
    exact ⟨gT', hgT', eq_map_conj_iff.1 heq⟩
  rw [mem_pairStab_iff O OL IB hHR]
  constructor
  · rintro ⟨hg, heqv⟩
    refine ⟨hg, fun gT hgT gT' hgT' heq => ?_⟩
    exact (hd.pairSetEqv_conjPairs_iff hinv' hg).1 heqv gT hgT gT' hgT' (eq_map_conj_iff.1 heq)
  · rintro ⟨hg, hall⟩
    refine ⟨hg, (hd.pairSetEqv_conjPairs_iff hinv' hg).2 fun gT hgT gT' hgT' hiff => ?_⟩
    exact hall gT hgT gT' hgT' (eq_map_conj_iff.2 hiff)

/-- **The orbit bound** (Lemma 10: "The orbit has size at most `∏_{i∈I_B} |Sᵢ|² = |S_B|²`, so its
traversal gives `J` and a transversal of `H/J`"), assuming [GK00]: under the hypotheses of
`mem_pairStab_iff_forall_pairCongr`, the transversal of `H/J` has at most
`∏_{i∈I_B} [S̃ᵢ : R]²` entries (`[S̃ᵢ : R] = |Sᵢ|`). -/
theorem length_pairTransversal_le (hGK : GuralnickKantor.{0}) (O : MembershipOracle)
    (OL : SimpleQuotientRepOracle) {gR gH : List (Perm (Fin N))} {Sg : Subgroup (Perm (Fin N))}
    {Ts IB : List (List (Perm (Fin N)))}
    (hTs : IsSimpleFactorList (closureList gR) Sg (Ts.map fun gT => preimageClosure gT gR))
    (hIB : IB.Sublist Ts) (hHR : Normalizes (closureList gH) (closureList gR))
    (hinv : ∀ h ∈ closureList gH, ∀ gT ∈ IB, ∃ gT' ∈ IB,
      preimageClosure gT' gR = (preimageClosure gT gR).map (MulAut.conj h).toMonoidHom) :
    (pairTransversal O OL gR gH IB).length ≤
      (IB.map fun gT => ((closureList gR).relIndex (preimageClosure gT gR)) ^ 2).prod := by
  have hd := pairData_genPair hGK O OL hTs hIB
  have hinv' : ∀ h ∈ closureList gH, ∀ gT ∈ IB, ∃ gT' ∈ IB,
      ∀ x, h * x * h⁻¹ ∈ preimageClosure gT' gR ↔ x ∈ preimageClosure gT gR := by
    intro h hh gT hgT
    obtain ⟨gT', hgT', heq⟩ := hinv h hh gT hgT
    exact ⟨gT', hgT', eq_map_conj_iff.1 heq⟩
  have hspec := actSpec_conjPairs O hHR
  have hinvL := actInv_actOrbit hspec (assignment O OL gR IB) N.factorial
  have h := hd.length_le_prod hinv' (L := (assignOrbit O OL gR gH IB).map Prod.fst)
    (List.pairwise_map.2 hinvL.1) (fun l hl => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
      exact ⟨SLP.eval gH e.2, SLP.eval_mem_closure _ _, (hinvL.2 e he).symm⟩)
  rwa [List.length_map, ← List.length_map (f := fun e => (SLP.eval gH e.2, e.2))] at h

/-- **`[H : J] ≤ ∏_{i∈I_B} |Sᵢ|²`**, assuming [GK00], under the hypotheses of
`length_pairTransversal_le`. -/
theorem relIndex_pairStab_le_prod (hGK : GuralnickKantor.{0}) (O : MembershipOracle)
    (OL : SimpleQuotientRepOracle) {gR gH : List (Perm (Fin N))} {Sg : Subgroup (Perm (Fin N))}
    {Ts IB : List (List (Perm (Fin N)))}
    (hTs : IsSimpleFactorList (closureList gR) Sg (Ts.map fun gT => preimageClosure gT gR))
    (hIB : IB.Sublist Ts) (hHR : Normalizes (closureList gH) (closureList gR))
    (hinv : ∀ h ∈ closureList gH, ∀ gT ∈ IB, ∃ gT' ∈ IB,
      preimageClosure gT' gR = (preimageClosure gT gR).map (MulAut.conj h).toMonoidHom) :
    (pairStab O OL gR gH IB).relIndex (closureList gH) ≤
      (IB.map fun gT => ((closureList gR).relIndex (preimageClosure gT gR)) ^ 2).prod :=
  (relIndex_pairStab_le_length O OL IB hHR).trans
    (length_pairTransversal_le hGK O OL hTs hIB hHR hinv)

/-- **Faithfulness on `I_B`** (Lemma 10: "For `i ∈ I_B` it fixes `i` and hence fixes its ordered
generating pair"), assuming [GK00]: let `R ⊴ G`, the preimages of `Ts` list the simple factors of
`Sg/R` with `Sg ≤ G`, `IB` a sublist of `Ts`, and `H ≤ G`. If `h ∈ J` fixes the factor `S̃ᵢ` of
`IB` (`h S̃ᵢ h⁻¹ = S̃ᵢ`), then `h` centralizes `S̃ᵢ` modulo `R`. -/
theorem centralizesMod_of_mem_pairStab (hGK : GuralnickKantor.{0}) (O : MembershipOracle)
    (OL : SimpleQuotientRepOracle) {gG gR gH : List (Perm (Fin N))}
    {Sg : Subgroup (Perm (Fin N))} {Ts IB : List (List (Perm (Fin N)))}
    (hR : NormalIn (closureList gR) (closureList gG)) (hSG : Sg ≤ closureList gG)
    (hTs : IsSimpleFactorList (closureList gR) Sg (Ts.map fun gT => preimageClosure gT gR))
    (hIB : IB.Sublist Ts) (hHG : closureList gH ≤ closureList gG) {h : Perm (Fin N)}
    (hJ : h ∈ pairStab O OL gR gH IB) {gT : List (Perm (Fin N))} (hgT : gT ∈ IB)
    (hfix : (preimageClosure gT gR).map (MulAut.conj h).toMonoidHom = preimageClosure gT gR) :
    CentralizesMod (closureList gR) h (preimageClosure gT gR) := by
  have hHR : Normalizes (closureList gH) (closureList gR) := fun a ha => hR.2 a (hHG ha)
  have hd := pairData_genPair hGK O OL hTs hIB
  obtain ⟨hh, heqv⟩ := (mem_pairStab_iff O OL IB hHR h).1 hJ
  have hiff := eq_map_conj_iff.1 hfix.symm
  exact hd.centralizesMod_of_pairSetEqv hR.2 hR.1
    (fun gT' hgT' => ((hd.minimal gT' hgT').2.1.1).trans hSG) (hHG hh) heqv hgT
    fun x hx => (hiff x).2 hx

/-- **The kernel of the action of `J` is trivial** (Lemma 10: "An element in the kernel
centralizes each `Sᵢ` for `i ∈ I_A` by faithfulness of `αᵢ`. For `i ∈ I_B` it fixes `i` and hence
fixes its ordered generating pair. It therefore centralizes `S`, and is the identity in `H`"),
assuming [GK00]. Let `R ⊴ G` with `G/R` without nontrivial abelian normal subgroups (e.g. `R` the
solvable radical, `NoAbelianNormalMod.of_isSolvableRadicalMod_bot`), the preimages of `Ts` the
simple factors of the socle of `G/R` (e.g. `socleFactorsF_spec`), every factor in `IA` or in `IB`,
`IB` a sublist of `Ts`, and `H ≤ G` with `H ∩ R = 1` (Lemma 9). If `h ∈ J` centralizes every
factor of `IA` modulo `R` (the alternating part, a hypothesis here) and fixes every factor of
`IB` under conjugation, then `h = 1`. -/
theorem eq_one_of_mem_pairStab (hGK : GuralnickKantor.{0}) (O : MembershipOracle)
    (OL : SimpleQuotientRepOracle) {gG gR gH : List (Perm (Fin N))}
    {Ts IA IB : List (List (Perm (Fin N)))}
    (hR : NormalIn (closureList gR) (closureList gG))
    (hab : NoAbelianNormalMod (closureList gR) (closureList gG))
    (hTs : IsSimpleFactorList (closureList gR) (socleMod (closureList gR) (closureList gG))
      (Ts.map fun gT => preimageClosure gT gR))
    (hcover : ∀ gT ∈ Ts, gT ∈ IA ∨ gT ∈ IB) (hIB : IB.Sublist Ts)
    (hHG : closureList gH ≤ closureList gG)
    (hHR : ∀ g ∈ closureList gH, g ∈ closureList gR → g = 1) {h : Perm (Fin N)}
    (hJ : h ∈ pairStab O OL gR gH IB)
    (hA : ∀ gT ∈ IA, CentralizesMod (closureList gR) h (preimageClosure gT gR))
    (hfix : ∀ gT ∈ IB,
      (preimageClosure gT gR).map (MulAut.conj h).toMonoidHom = preimageClosure gT gR) :
    h = 1 := by
  have hHR' : Normalizes (closureList gH) (closureList gR) := fun a ha => hR.2 a (hHG ha)
  refine eq_one_of_centralizesMod_factors hR hab hTs hHG hHR (pairStab_le O OL IB hHR' hJ)
    fun T hT => ?_
  obtain ⟨gT, hgT, rfl⟩ := List.mem_map.1 hT
  rcases hcover gT hgT with hA' | hB'
  · exact hA gT hA'
  · exact centralizesMod_of_mem_pairStab hGK O OL hR (socleMod_le hR) hTs hIB hHG hJ hB'
      (hfix gT hB')

/-- **The transversal of `G/J`** (Lemma 10: "Multiply the two transversals to obtain one for
`G/J`"): the products of a transversal `T₁` of `G/H` (Lemma 9) with the transversal of `H/J`. -/
def transversalGJ (O : MembershipOracle) (OL : SimpleQuotientRepOracle)
    (gR gH : List (Perm (Fin N))) (IB : List (List (Perm (Fin N))))
    (T₁ : List (Perm (Fin N))) : List (Perm (Fin N)) :=
  prodTransversal T₁ ((pairTransversal O OL gR gH IB).map Prod.fst)

/-- **The transversal of `G/J` and `[G : J] ≤ 3^{3d} 2^{3d} ∏_{i∈I_B} |Sᵢ|²`** (Lemma 10:
"`[G : J] ≤ 3^{3d} 2^{3d} |S_B|² = 2^{O(d)}`. Multiply the two transversals to obtain one for
`G/J`"), assuming [GK00]. Let `T₁` be a left transversal of `H` in `G` with at most
`3^{3d} 2^{3d}` elements (the output of Lemma 9, `RadicalRemoval.removeRadical_spec`), and the
hypotheses of `length_pairTransversal_le` hold, with `H ≤ G`. Then `transversalGJ` lies in `G`,
covers the left cosets of `J` in `G`, has its elements in distinct cosets, has at most
`3^{3d} 2^{3d} ∏ [S̃ᵢ : R]²` elements, and `[G : J]` obeys the same bound. -/
theorem transversalGJ_spec (hGK : GuralnickKantor.{0}) (O : MembershipOracle)
    (OL : SimpleQuotientRepOracle) {gG gR gH : List (Perm (Fin N))}
    {Sg : Subgroup (Perm (Fin N))} {Ts IB : List (List (Perm (Fin N)))} (d : ℕ)
    (hTs : IsSimpleFactorList (closureList gR) Sg (Ts.map fun gT => preimageClosure gT gR))
    (hIB : IB.Sublist Ts) (hHG : closureList gH ≤ closureList gG)
    (hHR : Normalizes (closureList gH) (closureList gR))
    (hinv : ∀ h ∈ closureList gH, ∀ gT ∈ IB, ∃ gT' ∈ IB,
      preimageClosure gT' gR = (preimageClosure gT gR).map (MulAut.conj h).toMonoidHom)
    {T₁ : List (Perm (Fin N))} (hT₁ : ∀ t ∈ T₁, t ∈ closureList gG)
    (hcov₁ : ∀ g ∈ closureList gG, ∃ t ∈ T₁, ∃ h ∈ closureList gH, g = t * h)
    (hdist₁ : ∀ t ∈ T₁, ∀ t' ∈ T₁, t⁻¹ * t' ∈ closureList gH → t = t')
    (hlen₁ : T₁.length ≤ 3 ^ (3 * d) * 2 ^ (3 * d)) :
    (∀ t ∈ transversalGJ O OL gR gH IB T₁, t ∈ closureList gG) ∧
      (∀ g ∈ closureList gG, ∃ t ∈ transversalGJ O OL gR gH IB T₁,
        ∃ j ∈ pairStab O OL gR gH IB, g = t * j) ∧
      (∀ t ∈ transversalGJ O OL gR gH IB T₁, ∀ t' ∈ transversalGJ O OL gR gH IB T₁,
        t⁻¹ * t' ∈ pairStab O OL gR gH IB → t = t') ∧
      (transversalGJ O OL gR gH IB T₁).length ≤ 3 ^ (3 * d) * 2 ^ (3 * d) *
        (IB.map fun gT => ((closureList gR).relIndex (preimageClosure gT gR)) ^ 2).prod ∧
      (pairStab O OL gR gH IB).relIndex (closureList gG) ≤ 3 ^ (3 * d) * 2 ^ (3 * d) *
        (IB.map fun gT => ((closureList gR).relIndex (preimageClosure gT gR)) ^ 2).prod := by
  obtain ⟨-, hT₂, hcov₂, hdist₂, -⟩ := pairTransversal_spec O OL IB hHR
  have h₂ : ∀ t ∈ (pairTransversal O OL gR gH IB).map Prod.fst, t ∈ closureList gH := by
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
    exact hT₂ t₀ ht₀
  have hcov₂' : ∀ h ∈ closureList gH, ∃ t ∈ (pairTransversal O OL gR gH IB).map Prod.fst,
      ∃ j ∈ pairStab O OL gR gH IB, h = t * j := by
    intro h hh
    obtain ⟨t, ht, j, hj, rfl⟩ := hcov₂ h hh
    exact ⟨t.1, List.mem_map_of_mem ht, j, hj, rfl⟩
  have hdist₂' : ∀ t ∈ (pairTransversal O OL gR gH IB).map Prod.fst,
      ∀ t' ∈ (pairTransversal O OL gR gH IB).map Prod.fst,
      t⁻¹ * t' ∈ pairStab O OL gR gH IB → t = t' := by
    intro t ht t' ht' hJ
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
    obtain ⟨t₀', ht₀', rfl⟩ := List.mem_map.1 ht'
    rw [hdist₂ t₀ ht₀ t₀' ht₀' hJ]
  have hJH := pairStab_le O OL IB hHR
  obtain ⟨hT, hcov, hdist⟩ :=
    prodTransversal_spec hJH hHG hT₁ hcov₁ hdist₁ h₂ hcov₂' hdist₂'
  have hlen : (transversalGJ O OL gR gH IB T₁).length ≤ 3 ^ (3 * d) * 2 ^ (3 * d) *
      (IB.map fun gT => ((closureList gR).relIndex (preimageClosure gT gR)) ^ 2).prod := by
    rw [transversalGJ, length_prodTransversal, List.length_map]
    exact Nat.mul_le_mul hlen₁ (length_pairTransversal_le hGK O OL hTs hIB hHR hinv)
  exact ⟨hT, hcov, hdist, hlen,
    (RadicalRemoval.relIndex_le_length _ hT hcov).trans hlen⟩

/-- A sublist of the indices gives a sublist of the factors: for the index convention of
`Algorithm/AltFactors.lean` (`I_B` a list of indices `i : Fin Ts.length`, e.g. a filter of
`List.finRange Ts.length`), `IB = I_B.map (Ts[·])` is a sublist of `Ts`. -/
theorem sublist_map_getElem {β : Type*} {Ts : List β} {I : List (Fin Ts.length)}
    (hI : I.Sublist (List.finRange Ts.length)) : (I.map fun i => Ts[i]).Sublist Ts := by
  have h := hI.map (fun i => Ts[i])
  have e : (List.finRange Ts.length).map (fun i => Ts[i]) = Ts := List.map_getElem_finRange Ts
  rwa [e] at h

end Main

end SingleExponentialLIP.Algorithm.PairStabilizer
