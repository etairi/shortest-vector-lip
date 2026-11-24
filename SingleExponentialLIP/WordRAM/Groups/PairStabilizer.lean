import SingleExponentialLIP.WordRAM.Groups.Order
import SingleExponentialLIP.Algorithm.PairStabilizer
import CslibFrontier.Computability.WordRAM.GhostLoop

/-!
# The pair stabilizer `J` of Lemma 10 on the word RAM: orbit search and transversal

Lemma 10 of the paper (last paragraph) computes `J = H_p`, the stabilizer of an assignment
`p = (pᵢ)_{i∈I_B}` of generating pairs under conjugation by `H`, and a transversal of `H/J`, by an
orbit traversal of the assignment ("The orbit has size at most `∏_{i∈I_B} |Sᵢ|² = |S_B|²`, so its
traversal gives `J` and a transversal of `H/J`"). The Level-F functions are in
`Algorithm/PairStabilizer.lean`: the generic orbit search `actOrbit` for an abstract action with a
decided equivalence (`ActSpec`), instantiated with `conjPairs` and `pairSetEqvB` in
`assignOrbit` and `pairTransversal`. This file is their word-RAM (Level W) counterpart; every
routine computes the Level-F value exactly (same lists, same order, same programs). It proves no
numbered lemma of the paper.

All programs follow the allocation discipline of `docs/BIGNUM_BRIEF.md`: nothing below the
initial frontier `f` is written, new data lie in `[f, frontier)`, and every cell read is written
first. The orbit search is *persistent*: it writes only fresh cells at the frontier (a new entry
gets a fresh copy of the array of records), so no cell is written after a call of an abstract code
that might share it (the hazard of `docs/BIGNUM_BRIEF.md` does not arise); the conjugation code
writes its reserved output cells only after its own calls of `PermMul`, whose outputs are fresh;
the comparison code uses only the flag of the membership code and restores the frontier.

## Abstract points, actions and tests

* `PtRep X`: memory representations `At w m p x f` of points `x : X N` (one per degree `N`) with
  the frame lemmas `mono_mem`, `mono`, and a size.
* `ActCode R act`: a program computing `act g p` (`g` a permutation, `PermAt`), within
  `time N (size p)` instructions, in the `CitedRun` shape of `WordRAM/OracleContracts.lean`; the
  action preserves the size.
* `EqvCode R RC rel`: a program computing the flag `(rel c a b).toNat` for a context `c` (e.g.
  generators of `R`), within `time N (size c) (size a + size b)` instructions, in the `CitedRun`
  shape.

## Level F

* `actRounds` (the list after `j` rounds), `ActProductive` (the rounds before `j` found new
  points), `actIter_eq_of_productive`, `actIter_eq_actRounds`, `length_actRounds_succ_le`; the fuel
  is never used up under `ActSpec` (`actProductive_lt`, `actProductive_lt_of_card`: at most
  `|Γ| - 1` productive rounds). The word-RAM search loops "until a round adds nothing" and so runs
  at most `ℓ` rounds for `ℓ` the length of the result, never `N!`.
* Inside a round: `actAfter`, `actAfterGen` and their prefix lemmas; `ActOK` (programs of entry
  `k` have at most `2k` instructions and references within their length, all points have the size
  of the start point), preserved by `actStep` (`ActOK.actStep`).
* `pairCongrB_comm`, `pairSetEqvB_eq_allAnyB`: `pairSetEqvB O gR l l'` is
  `allAnyB O gR l l' && allAnyB O gR l' l`.

## Programs

* `RecSnocW` (16 registers): a fresh copy of an array of `n` records (3 words each) with one
  record appended; `time n = 21 n + 20`, `alloc n = 3 n + 4`.
* `ActOrbitW` (`52 + max Ca.r Ce.r` registers: the low bank `0–19` for `SLPGenW`, `SLPMulW`,
  `PermMul`, `PermOne`, `RecSnocW`; own registers `pS 20, px0 21, pc 22, nn 23, beta 24, half 25,
  frontier 26, res 27, …`; the action code and the test code in the shared high bank `52, …`):
  `program` refines `actOrbit act (rel c) S x₀ fuel` (`exec`, `exec_rename`), the orbit list as
  an `ActListAt` (per entry: pointers to the point, its program over `S`, and its value); one task
  calls the action code once and the test code once per listed point, a new entry costs
  `newTime`. `transProgram` adds the conversion to the list of pairs `(eval S prog, prog)`
  (`toPairs`, `transExec`, `transExec_rename`). Bounds, for a result of `ℓ` entries: `taskTime`,
  `entryTime`, `roundTime`, `time = initTime N + ℓ (roundTime + 2) + 3` with
  `roundTime = ℓ (entryTime + 2) + 7`, `entryTime = |S| (taskTime + 2) + 13`,
  `taskTime = T_act + ℓ (T_eqv + 19) + newTime N (2ℓ) ℓ + 22`, and
  `alloc = N + 6 + ℓ (T_act + newAlloc N (2ℓ) ℓ) + T_eqv`: polynomial in `ℓ`, `|S|`, `N` and the
  contracts' bounds `T_act`, `T_eqv`; monotone in `ℓ` (`time_mono`, `transTime_mono`,
  `alloc_mono`, `transAlloc_mono`).
* `ConjPairsW` (28 registers; `conjPairsCode : ActCode pairRep conjPairs`): `conjPairs g l`
  (`g⁻¹` once by `PermInv`, then two products per permutation by `PermMul`);
  `time N s = s (4 (9N + 11) + 41) + 7N + 24` (it also bounds the cells).
* `PairSetEqvW` (`44 + C.r` registers, `C` a `MembershipCode`;
  `pairSetEqvCode C : EqvCode pairRep permListRep (pairSetEqvB O)`): two passes `allAny`, each a
  double loop of membership tests `q.1⁻¹ q'.1 ∈ R`, `q.2⁻¹ q'.2 ∈ R` (`congrHalf`), the scratch
  reused and the frontier restored; `time C N |gR| s = 2 (s (outerTime … s + 2) + 6) + 12` with
  `outerTime … n = n (2 congrTime + 25) + 8` and
  `congrTime = 7N + 10 + 9N + 11 + (C.c (N + |gR| + 1))^C.c + 16`.
* `PairTransversalW` (`52 + max 28 (44 + C.r)` registers): `exec` refines
  `pairTransversal O OL gR gH IB` from the assignment `assignment O OL gR IB` in memory, for `H`
  normalizing `R`; `time_le_orbitBound`: under the hypotheses of `length_pairTransversal_le`
  ([GK00]), the bounds hold at the orbit bound `∏_{i∈I_B} [S̃ᵢ : R]²` (no factor `N!`).

* Schreier generators (generic, same register file): `schPhase` refines
  `actSchreierOf act (rel c) S L` for a search list `L` in memory that is closed up to the
  relation (`schExec`): per entry and generator, the image (action code), the first related listed
  point (`findLoop`, test code; `actFind`), the program `mul (mul (inv t) (gen i)) prog`
  (`progSeq`: `SLPInvW`, `SLPGenW`, `SLPMulW`) and the value `t⁻¹ S[i] σ` (`permSeq`: `PermInv`,
  `PermMul`), written to an output array reserved before the calls (the image of the action code
  is used only before the record is written, so the hazard does not arise); bounds `schTaskTime`,
  `schTime`, `schAlloc`. `stabProgram` runs the orbit search, then the Schreier phase
  (`stabExec`, refining `actSchreier act (rel c) S x₀ fuel`), with the Level-F facts
  `actOK_actOrbit`, `ActOK.prog_le_length` (programs of the orbit list have fewer than `2ℓ`
  instructions) and `actOrbit_closed`.

## Main results

* `ActOrbitW.exec`, `ActOrbitW.transExec`, `ActOrbitW.schExec`, `ActOrbitW.stabExec` (generic),
  `ConjPairsW.exec`, `PairSetEqvW.exec`, `PairTransversalW.exec` (`pairTransversal`),
  `PairTransversalW.schreier_exec` (the Schreier generators of `J` before pruning:
  `actSchreier conjPairs (pairSetEqvB O gR) gH (assignment O OL gR IB) N!`),
  `PairTransversalW.time_le_orbitBound`.

## Not done here

The last step of `pairStabGens` (`pruneBy O Prod.fst` of the Schreier generators: `PermProgToListW`,
`PruneW` and a selection of the kept pairs by `pruneIdx`, `pruneBy_eq_map_pruneIdx`), and the
generating pairs `genPair` (`eltProgs`, the order test via `OrderW`, the [LST26] images,
`SLPEvalPerm`) with `assignment = IB.map genPair` are not yet refined on the word RAM.
-/

namespace SingleExponentialLIP.WordRAM.PairStabW

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Algorithm Algorithm.PairStabilizer

/-! ### Level F: the rounds of the search -/

section LevelF

variable {Γ X : Type*} [Group Γ] {act : Γ → X → X} {r : X → X → Bool} {S : List Γ}

/-- The search list after `j` rounds from `L₀`. -/
def actRounds (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (L₀ : List (X × SLP)) (j : ℕ) :
    List (X × SLP) :=
  (actRound act r S)^[j] L₀

/-- One more round. -/
theorem actRounds_succ (L₀ : List (X × SLP)) (j : ℕ) :
    actRounds act r S L₀ (j + 1) = actRound act r S (actRounds act r S L₀ j) :=
  Function.iterate_succ_apply' _ _ _

/-- Every round before the `j`-th found a new point. -/
def ActProductive (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (L₀ : List (X × SLP))
    (j : ℕ) : Prop :=
  ∀ k < j, (actRounds act r S L₀ (k + 1)).length ≠ (actRounds act r S L₀ k).length

/-- Productivity of fewer rounds. -/
theorem ActProductive.mono {L₀ : List (X × SLP)} {j j' : ℕ} (h : ActProductive act r S L₀ j)
    (hj : j' ≤ j) : ActProductive act r S L₀ j' := fun k hk => h k (by omega)

/-- Productivity of one more round. -/
theorem ActProductive.succ {L₀ : List (X × SLP)} {j : ℕ} (h : ActProductive act r S L₀ j)
    (hj : (actRounds act r S L₀ (j + 1)).length ≠ (actRounds act r S L₀ j).length) :
    ActProductive act r S L₀ (j + 1) := by
  intro k hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · exact h k hk
  · exact hj

/-- A round adds nothing iff it keeps the list. -/
theorem actRound_eq_self {L : List (X × SLP)} (h : (actRound act r S L).length = L.length) :
    actRound act r S L = L := by
  obtain ⟨l, hl⟩ := actRound_eq_append act r S L
  rw [hl, List.length_append] at h
  have hl0 : l = [] := List.length_eq_zero_iff.1 (by omega)
  rw [hl, hl0, List.append_nil]

/-- A round only lengthens the list. -/
theorem length_le_length_actRound (L : List (X × SLP)) :
    L.length ≤ (actRound act r S L).length := by
  obtain ⟨l, hl⟩ := actRound_eq_append act r S L
  rw [hl, List.length_append]
  omega

/-- After an unproductive round, the search returns the list, whatever the fuel. -/
theorem actIter_of_length_eq {L : List (X × SLP)} (h : (actRound act r S L).length = L.length)
    (n : ℕ) : actIter act r S n L = L := by
  cases n with
  | zero => rfl
  | succ n => simp [actIter, h]

/-- **Productive rounds consume fuel**: after `j ≤ fuel` productive rounds the search goes on
from the list after `j` rounds with the remaining fuel. -/
theorem actIter_eq_of_productive (L₀ : List (X × SLP)) :
    ∀ (j fuel : ℕ), ActProductive act r S L₀ j → j ≤ fuel →
      actIter act r S fuel L₀ = actIter act r S (fuel - j) (actRounds act r S L₀ j)
  | 0, _, _, _ => rfl
  | j + 1, fuel, h, hj => by
    rw [actIter_eq_of_productive L₀ j fuel (h.mono (by omega)) (by omega)]
    obtain ⟨n, hn⟩ : ∃ n, fuel - j = n + 1 := ⟨fuel - j - 1, by omega⟩
    rw [hn, show fuel - (j + 1) = n by omega]
    have hne := h j (by omega)
    rw [actRounds_succ] at hne ⊢
    simp [actIter, hne]

/-- The lists of the rounds are prefixes of each other. -/
theorem actRounds_isPrefix (L₀ : List (X × SLP)) {k j : ℕ} (h : k ≤ j) :
    actRounds act r S L₀ k <+: actRounds act r S L₀ j := by
  induction j with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact List.prefix_refl _
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · obtain ⟨l, hl⟩ := actRound_eq_append act r S (actRounds act r S L₀ j)
      exact (ih (by omega)).trans ⟨l, by rw [actRounds_succ, hl]⟩
    · exact List.prefix_refl _

/-- After `j` productive rounds the list has grown by at least `j`. -/
theorem length_actRounds_of_productive (L₀ : List (X × SLP)) :
    ∀ {j : ℕ}, ActProductive act r S L₀ j → L₀.length + j ≤ (actRounds act r S L₀ j).length
  | 0, _ => le_rfl
  | j + 1, h => by
    have ih := length_actRounds_of_productive L₀ (h.mono (Nat.le_succ j))
    have hne := h j (Nat.lt_succ_self j)
    have hle : (actRounds act r S L₀ j).length ≤ (actRounds act r S L₀ (j + 1)).length := by
      rw [actRounds_succ]
      exact length_le_length_actRound _
    omega

/-- **The result of the search**: if the rounds before the `j`-th were productive, the `j`-th is
not, and `j ≤ fuel`, the search returns the list after `j` rounds. -/
theorem actIter_eq_actRounds {L₀ : List (X × SLP)} {j fuel : ℕ}
    (hp : ActProductive act r S L₀ j) (hj : j ≤ fuel)
    (hstop : (actRounds act r S L₀ (j + 1)).length = (actRounds act r S L₀ j).length) :
    actIter act r S fuel L₀ = actRounds act r S L₀ j := by
  rw [actIter_eq_of_productive L₀ j fuel hp hj]
  rw [actRounds_succ] at hstop
  exact actIter_of_length_eq hstop _

/-- **The lists of the search are no longer than its result**, when the fuel is never used up
(`hfuel`). -/
theorem length_actRounds_succ_le {L₀ : List (X × SLP)} {fuel : ℕ}
    (hfuel : ∀ j, ActProductive act r S L₀ j → j < fuel) {j : ℕ}
    (hp : ActProductive act r S L₀ j) :
    (actRounds act r S L₀ (j + 1)).length ≤ (actIter act r S fuel L₀).length := by
  by_cases hne : (actRounds act r S L₀ (j + 1)).length = (actRounds act r S L₀ j).length
  · rw [hne, actIter_eq_actRounds hp (hfuel j hp).le hne]
  · have hp' := hp.succ hne
    rw [actIter_eq_of_productive L₀ (j + 1) fuel hp' (hfuel _ hp').le]
    obtain ⟨l, hl⟩ := actIter_eq_append act r S (fuel - (j + 1)) (actRounds act r S L₀ (j + 1))
    rw [hl, List.length_append]
    omega

/-- The invariant of the search holds after every round. -/
theorem actInv_actRounds {rel : X → X → Prop} (h : ActSpec act r rel S) {x₀ : X}
    {L₀ : List (X × SLP)} (hL₀ : ActInv act rel S x₀ L₀) :
    ∀ j, ActInv act rel S x₀ (actRounds act r S L₀ j)
  | 0 => hL₀
  | j + 1 => by
    rw [actRounds_succ]
    exact actInv_actRound h (actInv_actRounds h hL₀ j)

/-- **The fuel `|Γ|` is never used up** under the hypotheses of the orbit algorithm: at most
`|Γ| - 1` rounds are productive. -/
theorem actProductive_lt [Finite Γ] {rel : X → X → Prop} (h : ActSpec act r rel S) {x₀ : X}
    {L₀ : List (X × SLP)} (hL₀ : ActInv act rel S x₀ L₀) (hne : L₀ ≠ []) {fuel : ℕ}
    (hfuel : Nat.card Γ ≤ fuel) {j : ℕ} (hj : ActProductive act r S L₀ j) : j < fuel := by
  have h1 := (actInv_actRounds h hL₀ j).length_le h
  have h2 := length_actRounds_of_productive L₀ hj
  have h3 : 1 ≤ L₀.length := List.length_pos_iff.2 hne
  omega

/-- The start of the orbit search satisfies its invariant. -/
theorem actInv_start {rel : X → X → Prop} (h : ActSpec act r rel S) (x₀ : X) :
    ActInv act rel S x₀ [(x₀, [])] :=
  ⟨List.pairwise_singleton _ _, by simp [h.one]⟩

/-- **The fuel of `actOrbit` is never used up** when it is at least `|Γ|`. -/
theorem actProductive_lt_of_card [Finite Γ] {rel : X → X → Prop} (h : ActSpec act r rel S)
    (x₀ : X) {fuel : ℕ} (hfuel : Nat.card Γ ≤ fuel) :
    ∀ j, ActProductive act r S [(x₀, [])] j → j < fuel :=
  fun _ hj => actProductive_lt h (actInv_start h x₀) (List.cons_ne_nil _ _) hfuel hj

/-! #### Inside a round -/

/-- The search list after the tasks of the first `e` entries of the round list `L`. -/
def actAfter (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (L : List (X × SLP)) (e : ℕ) :
    List (X × SLP) :=
  (actTasks S (L.take e)).foldl (actStep act r S) L

/-- The search list after the tasks of the entry `x` with the first `i` generators, from `acc`. -/
def actAfterGen (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (acc : List (X × SLP))
    (x : X × SLP) (i : ℕ) : List (X × SLP) :=
  ((List.range i).map fun k => (x, k)).foldl (actStep act r S) acc

omit [Group Γ] in
/-- The tasks of one more entry. -/
theorem actTasks_take_succ (L : List (X × SLP)) {e : ℕ} (he : e < L.length) :
    actTasks S (L.take (e + 1)) =
      actTasks S (L.take e) ++ (List.range S.length).map fun i => (L[e], i) := by
  rw [List.take_succ_eq_append_getElem he, actTasks, List.flatMap_append, List.flatMap_singleton]
  rfl

/-- No generator yet. -/
theorem actAfterGen_zero (acc : List (X × SLP)) (x : X × SLP) :
    actAfterGen act r S acc x 0 = acc := rfl

/-- One more generator. -/
theorem actAfterGen_succ (acc : List (X × SLP)) (x : X × SLP) (i : ℕ) :
    actAfterGen act r S acc x (i + 1) = actStep act r S (actAfterGen act r S acc x i) (x, i) := by
  rw [actAfterGen, List.range_succ, List.map_append, List.foldl_append]
  rfl

/-- No entry yet. -/
theorem actAfter_zero (L : List (X × SLP)) : actAfter act r S L 0 = L := by
  simp [actAfter, actTasks]

/-- One more entry. -/
theorem actAfter_succ (L : List (X × SLP)) {e : ℕ} (he : e < L.length) :
    actAfter act r S L (e + 1) = actAfterGen act r S (actAfter act r S L e) L[e] S.length := by
  rw [actAfter, actTasks_take_succ L he, List.foldl_append]
  rfl

/-- All entries: the round. -/
theorem actAfter_length (L : List (X × SLP)) : actAfter act r S L L.length = actRound act r S L := by
  rw [actAfter, List.take_length]
  rfl

/-- A step only appends. -/
theorem actStep_isPrefix (acc : List (X × SLP)) (t : (X × SLP) × ℕ) :
    acc <+: actStep act r S acc t := by
  obtain ⟨l, hl⟩ := actStep_eq_append act r S acc t
  exact ⟨l, hl.symm⟩

/-- Prefixes along a chain of appends. -/
theorem isPrefix_of_succ {f : ℕ → List (X × SLP)} (hf : ∀ n, f n <+: f (n + 1)) {i j : ℕ}
    (h : i ≤ j) : f i <+: f j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact List.prefix_refl _
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact (ih (by omega)).trans (hf j)
    · exact List.prefix_refl _

/-- Generators of one entry only append. -/
theorem actAfterGen_isPrefix (acc : List (X × SLP)) (x : X × SLP) {i j : ℕ} (h : i ≤ j) :
    actAfterGen act r S acc x i <+: actAfterGen act r S acc x j :=
  isPrefix_of_succ (f := actAfterGen act r S acc x)
    (fun n => by rw [actAfterGen_succ]; exact actStep_isPrefix _ _) h

/-- Entries only append. -/
theorem actAfter_isPrefix (L : List (X × SLP)) {e e' : ℕ} (h : e ≤ e') :
    actAfter act r S L e <+: actAfter act r S L e' := by
  refine isPrefix_of_succ (f := actAfter act r S L) (fun n => ?_) h
  by_cases hn : n < L.length
  · rw [actAfter_succ L hn, ← actAfterGen_zero (act := act) (r := r) (S := S)
      (actAfter act r S L n) L[n]]
    exact actAfterGen_isPrefix _ _ (Nat.zero_le _)
  · rw [actAfter, actAfter, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- **Every intermediate list of a round is a prefix of its result.** -/
theorem actAfterGen_isPrefix_actRound (L : List (X × SLP)) {e i : ℕ} (he : e < L.length)
    (hi : i ≤ S.length) :
    actAfterGen act r S (actAfter act r S L e) L[e] i <+: actRound act r S L := by
  refine (actAfterGen_isPrefix _ _ hi).trans ?_
  rw [← actAfter_succ L he, ← actAfter_length]
  exact actAfter_isPrefix L (by omega)

/-- The round list is a prefix of every intermediate list. -/
theorem isPrefix_actAfterGen (L : List (X × SLP)) (e : ℕ) (x : X × SLP) (i : ℕ) :
    L <+: actAfterGen act r S (actAfter act r S L e) x i := by
  have h0 : L <+: actAfter act r S L e := by
    have := actAfter_isPrefix (act := act) (r := r) (S := S) L (Nat.zero_le e)
    rwa [actAfter_zero] at this
  refine h0.trans ?_
  rw [← actAfterGen_zero (act := act) (r := r) (S := S) (actAfter act r S L e) x]
  exact actAfterGen_isPrefix _ _ (Nat.zero_le _)

/-! #### Bookkeeping facts on the lists of the search -/

/-- **Bookkeeping facts on a search list**: the program of entry `k` has at most `2k`
instructions, all programs refer at most to their length (as `SLPMulW` needs), and all points
have the size `s₀` (for an action preserving a size `sz`). -/
structure ActOK (sz : X → ℕ) (s₀ : ℕ) (acc : List (X × SLP)) : Prop where
  /-- Program lengths. -/
  prog_le : ∀ k (hk : k < acc.length), acc[k].2.length ≤ 2 * k
  /-- References within the length. -/
  refs : ∀ e ∈ acc, SLPRefsLe e.2 e.2.length
  /-- Sizes. -/
  size : ∀ e ∈ acc, sz e.1 = s₀

/-- The start of the orbit search. -/
theorem actOK_start (sz : X → ℕ) (x₀ : X) : ActOK sz (sz x₀) [(x₀, [])] := by
  refine ⟨fun k hk => ?_, fun e he => ?_, fun e he => ?_⟩
  · simp only [List.length_singleton, Nat.lt_one_iff] at hk
    subst hk
    simp
  · rw [List.mem_singleton] at he
    subst he
    exact slpRefsLe_nil _
  · rw [List.mem_singleton] at he
    subst he
    rfl

/-- **A step keeps the bookkeeping facts**, for a task on an entry of the list. -/
theorem ActOK.actStep {sz : X → ℕ} {s₀ : ℕ} (hsz : ∀ g x, sz (act g x) = sz x)
    {acc : List (X × SLP)} (h : ActOK sz s₀ acc) {t : (X × SLP) × ℕ} {ei : ℕ}
    (hei : ei < acc.length) (ht : t.1 = acc[ei]) : ActOK sz s₀ (actStep act r S acc t) := by
  have hmem : t.1 ∈ acc := by rw [ht]; exact List.getElem_mem hei
  unfold Algorithm.PairStabilizer.actStep
  split_ifs
  · exact h
  · refine ⟨fun k hk => ?_, fun e he => ?_, fun e he => ?_⟩
    · rw [List.length_append, List.length_singleton] at hk
      by_cases hka : k < acc.length
      · rw [List.getElem_append_left hka]
        exact h.prog_le k hka
      · have hk' : k = acc.length := by omega
        subst hk'
        rw [List.getElem_concat_length rfl]
        simp only [SLP.length_mul, SLP.length_gen]
        have := h.prog_le ei hei
        rw [← ht] at this
        omega
    · rcases List.mem_append.1 he with he | he
      · exact h.refs e he
      · rw [List.mem_singleton] at he
        subst he
        exact slpRefsLe_mul ((slpRefsLe_gen _).mono (Nat.zero_le _)) (h.refs _ hmem)
    · rcases List.mem_append.1 he with he | he
      · exact h.size e he
      · rw [List.mem_singleton] at he
        subst he
        rw [hsz]
        exact h.size _ hmem

/-- **A round keeps the bookkeeping facts.** -/
theorem ActOK.actRound {sz : X → ℕ} {s₀ : ℕ} (hsz : ∀ g x, sz (act g x) = sz x)
    {L : List (X × SLP)} (h : ActOK sz s₀ L) : ActOK sz s₀ (actRound act r S L) := by
  have key := PermGroup.foldl_induction (Algorithm.PairStabilizer.actStep act r S)
    (fun acc => ActOK sz s₀ acc ∧ L <+: acc) (actTasks S L) L ⟨h, List.prefix_refl _⟩
    (fun acc t ht hacc => by
      obtain ⟨hok, hpre⟩ := hacc
      have ht' := (mem_actTasks.1 ht).1
      obtain ⟨e, he, hte⟩ := List.mem_iff_getElem.1 ht'
      have he' : e < acc.length := lt_of_lt_of_le he hpre.length_le
      refine ⟨hok.actStep hsz he' ?_, hpre.trans (actStep_isPrefix _ _)⟩
      rw [← hte, hpre.getElem he])
  exact key.1

/-- **The rounds keep the bookkeeping facts.** -/
theorem ActOK.actIter {sz : X → ℕ} {s₀ : ℕ} (hsz : ∀ g x, sz (act g x) = sz x) :
    ∀ (n : ℕ) {L : List (X × SLP)}, ActOK sz s₀ L → ActOK sz s₀ (actIter act r S n L)
  | 0, _, h => h
  | n + 1, L, h => by
    simp only [Algorithm.PairStabilizer.actIter]
    split_ifs
    · exact h
    · exact ActOK.actIter hsz n (h.actRound hsz)

/-- **The orbit list satisfies the bookkeeping facts.** -/
theorem actOK_actOrbit {sz : X → ℕ} (hsz : ∀ g x, sz (act g x) = sz x) (x₀ : X) (fuel : ℕ) :
    ActOK sz (sz x₀) (actOrbit act r S x₀ fuel) :=
  ActOK.actIter hsz fuel (actOK_start sz x₀)

/-- The programs of a list with the bookkeeping facts have fewer than `2 |L|` instructions. -/
theorem ActOK.prog_le_length {sz : X → ℕ} {s₀ : ℕ} {L : List (X × SLP)} (h : ActOK sz s₀ L) :
    ∀ q ∈ L, q.2.length ≤ 2 * L.length ∧ SLPRefsLe q.2 q.2.length := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hq
  exact ⟨(h.prog_le k hk).trans (by omega), h.refs _ (List.getElem_mem hk)⟩

/-- **Closedness of the orbit list** in the form used by the Schreier phase. -/
theorem actOrbit_closed [Finite Γ] {rel : X → X → Prop} (h : ActSpec act r rel S) (x₀ : X)
    {fuel : ℕ} (hfuel : Nat.card Γ ≤ fuel) :
    ∀ e ∈ actOrbit act r S x₀ fuel, ∀ (i : ℕ) (hi : i < S.length),
      ∃ e' ∈ actOrbit act r S x₀ fuel, r (act S[i] e.1) e'.1 = true := by
  intro e he i hi
  obtain ⟨e', he', hrel⟩ := actClosed_actOrbit h x₀ hfuel e he i hi
  rw [List.getD_eq_getElem _ _ hi] at hrel
  exact ⟨e', he', (h.decide _ _).2 hrel⟩

end LevelF

/-! ### Level F: Schreier generators, entry by entry -/

section SchreierF

variable {Γ X : Type*} [Group Γ] {act : Γ → X → X} {r : X → X → Bool} {S : List Γ}

/-- The Schreier generator of the entry `x` and the generator index `i`, with its program. -/
def schPair (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (L : List (X × SLP))
    (x : X × SLP) (i : ℕ) : Γ × SLP :=
  (SLP.eval S (actSchreierProg act r S L x i), actSchreierProg act r S L x i)

/-- The Schreier generators of the entries before `e`. -/
def schAfter (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (L : List (X × SLP)) (e : ℕ) :
    List (Γ × SLP) :=
  (L.take e).flatMap fun x => (List.range S.length).map (schPair act r S L x)

/-- One more entry. -/
theorem schAfter_succ (L : List (X × SLP)) {e : ℕ} (he : e < L.length) :
    schAfter act r S L (e + 1) =
      schAfter act r S L e ++ (List.range S.length).map (schPair act r S L L[e]) := by
  rw [schAfter, List.take_succ_eq_append_getElem he, List.flatMap_append, List.flatMap_singleton]
  rfl

/-- All entries: the Schreier generators. -/
theorem schAfter_length (L : List (X × SLP)) :
    schAfter act r S L L.length = actSchreierOf act r S L := by
  rw [schAfter, List.take_length]
  rfl

/-- The number of Schreier generators of the first `e` entries. -/
theorem length_schAfter (L : List (X × SLP)) {e : ℕ} (he : e ≤ L.length) :
    (schAfter act r S L e).length = e * S.length := by
  induction e with
  | zero => simp [schAfter]
  | succ e ih =>
    rw [schAfter_succ L (by omega), List.length_append, ih (by omega), List.length_map,
      List.length_range, Nat.succ_mul]

/-- The partial list of one entry: one more generator. -/
theorem map_range_succ_schPair (L : List (X × SLP)) (x : X × SLP) (i : ℕ) :
    (List.range (i + 1)).map (schPair act r S L x) =
      (List.range i).map (schPair act r S L x) ++ [schPair act r S L x i] := by
  rw [List.range_succ, List.map_append]
  rfl

/-- **The representative found by the search**: if the first listed point related to `y` has
index `k`, the representative's program is `L[k].2`. -/
theorem actRep_eq_of_find (L : List (X × SLP)) (y : X) {k : ℕ} (hk : k < L.length)
    (h : L.find? (fun z => r y z.1) = some L[k]) : actRep r L y = L[k].2 := by
  unfold actRep actFind
  rw [h]
  rfl

/-- **The value of a Schreier generator**: `t⁻¹ * S[i] * σ` for the representative's value `t`
and the entry's value `σ`. -/
theorem eval_actSchreierProg (L : List (X × SLP)) (x : X × SLP) (i : ℕ) :
    SLP.eval S (actSchreierProg act r S L x i) =
      (SLP.eval S (actRep r L (act (S.getD i 1) x.1)))⁻¹ * S.getD i 1 * SLP.eval S x.2 := by
  simp only [actSchreierProg, SLP.eval_mul, SLP.eval_inv, SLP.eval_gen]

/-- One more listed point in the first-match search. -/
theorem find?_take_succ (p : X × SLP → Bool) (L : List (X × SLP)) {k : ℕ} (hk : k < L.length) :
    (L.take (k + 1)).find? p = ((L.take k).find? p).or (if p L[k] then some L[k] else none) := by
  rw [List.take_succ_eq_append_getElem hk, List.find?_append, List.find?_singleton]

end SchreierF

/-! ### Abstract points, actions and equivalence tests -/

/-- **Points in memory**: for each degree `N`, a representation `At w m p x f` of the points
`x : X N` ("at width `w`, the memory `m` holds `x` at `p`, using cells below `f`"), with the two
frame lemmas of the allocation discipline, and a size used by the cost bounds. -/
structure PtRep (X : ℕ → Type) where
  /-- The representation. -/
  At : ∀ {N : ℕ}, ℕ → (ℕ → ℕ) → ℕ → X N → ℕ → Prop
  /-- **Frame.** The representation stays valid when memory below the bound is unchanged. -/
  mono_mem : ∀ {N w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {x : X N} {f : ℕ}, At w m p x f →
    (∀ a < f, m' a = m a) → At w m' p x f
  /-- Raising the bound keeps the representation valid. -/
  mono : ∀ {N w : ℕ} {m : ℕ → ℕ} {p : ℕ} {x : X N} {f f' : ℕ}, At w m p x f → f ≤ f' →
    At w m p x f'
  /-- The size of a point (for the cost bounds). -/
  size : ∀ {N : ℕ}, X N → ℕ

/-- **An action of permutations on points, on the word RAM**: a program computing `act g p` from
a permutation `g` (`PermAt` at `pg`) and a point `p` (at `px`, degree `N` in `nn`) within
`time N (size p)` instructions, in the `CitedRun` shape of `WordRAM/OracleContracts.lean`
(memory below the initial frontier `f` unchanged, final frontier in `[f, f + T]`, the input
registers preserved; the output may share cells below the final frontier). The action preserves
the size. -/
structure ActCode {X : ℕ → Type} (R : PtRep X)
    (act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the permutation (`PermAt`). -/
  pg : Fin r
  /-- Input: a pointer to the point. -/
  px : Fin r
  /-- Input: the degree `N`. -/
  nn : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the point `act g p`. -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pg, px, nn, beta, half, frontier, res].Nodup
  /-- The instruction bound, in the degree and the size of the point. -/
  time : ℕ → ℕ → ℕ
  /-- The action preserves the size. -/
  size_act : ∀ {N : ℕ} (g : Equiv.Perm (Fin N)) (p : X N), R.size (act g p) = R.size p
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {N f : ℕ} {g : Equiv.Perm (Fin N)} {p : X N}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs nn = N → x.regs frontier = f →
    PermAt w x.mem (x.regs pg) g f → R.At w x.mem (x.regs px) p f →
    Fits w (f + time N (R.size p)) →
    CitedRun w code x frontier [pg, px, nn, beta, half] f (time N (R.size p))
      fun y => R.At w y.mem (y.regs res) (act g p) (y.regs frontier)

/-- **A decided relation on points, on the word RAM**: a program computing the Boolean
`rel c a b` for a context `c` (at `pc`, e.g. generators of a subgroup) and points `a`, `b` (at
`pa`, `pb`), as a flag `0/1`, within `time N (size c) (size a + size b)` instructions, in the
`CitedRun` shape. -/
structure EqvCode {X : ℕ → Type} (R : PtRep X) {Cx : ℕ → Type} (RC : PtRep Cx)
    (rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the context. -/
  pc : Fin r
  /-- Input: a pointer to the first point. -/
  pa : Fin r
  /-- Input: a pointer to the second point. -/
  pb : Fin r
  /-- Input: the degree `N`. -/
  nn : Fin r
  /-- Holds `radix w`. -/
  beta : Fin r
  /-- Holds `w / 2`. -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: `1` if `rel c a b` and `0` otherwise. -/
  flag : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pc, pa, pb, nn, beta, half, frontier, flag].Nodup
  /-- The instruction bound, in the degree, the size of the context and the sizes of the
  points. -/
  time : ℕ → ℕ → ℕ → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {N f : ℕ} {c : Cx N} {a b : X N}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs nn = N → x.regs frontier = f →
    RC.At w x.mem (x.regs pc) c f → R.At w x.mem (x.regs pa) a f → R.At w x.mem (x.regs pb) b f →
    Fits w (f + time N (RC.size c) (R.size a + R.size b)) →
    CitedRun w code x frontier [pc, pa, pb, nn, beta, half] f
      (time N (RC.size c) (R.size a + R.size b)) fun y => y.regs flag = (rel c a b).toNat

/-! ### Search lists in memory -/

section ListRepr

variable {X : ℕ → Type} (R : PtRep X)

/-- **A search list** `L : List (X N × SLP)` at `q`: the cell `q` holds the length, and for each
entry `k` the cells `q + 1 + 3k`, `q + 2 + 3k`, `q + 3 + 3k` hold pointers to the point, to the
program (`SLPAt`) and to the value of the program over the generators `S` (`PermAt`), all below
`f`. -/
def ActListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ} (S : List (Equiv.Perm (Fin N)))
    (L : List (X N × SLP)) (f : ℕ) : Prop :=
  q + 1 + 3 * L.length ≤ f ∧ m q = L.length ∧
    ∀ k (hk : k < L.length), R.At w m (m (q + 1 + 3 * k)) L[k].1 f ∧
      SLPAt m (m (q + 2 + 3 * k)) L[k].2 f ∧
      PermAt w m (m (q + 3 + 3 * k)) (SLP.eval S L[k].2) f

variable {R}

/-- **Frame.** A search list below `f` stays valid when memory below `f` is unchanged. -/
theorem ActListAt.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {q N : ℕ} {S : List (Equiv.Perm (Fin N))}
    {L : List (X N × SLP)} {f : ℕ} (h : ActListAt R w m q S L f) (hm : ∀ a < f, m' a = m a) :
    ActListAt R w m' q S L f := by
  obtain ⟨hq, hlen, hL⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hL k hk
  refine ⟨?_, ?_, ?_⟩
  · rw [hm _ (by omega)]
    exact R.mono_mem h1 hm
  · rw [hm _ (by omega)]
    exact h2.mono_mem hm
  · rw [hm _ (by omega)]
    exact h3.mono_mem hm

/-- Raising the bound keeps a search list valid. -/
theorem ActListAt.mono {w : ℕ} {m : ℕ → ℕ} {q N : ℕ} {S : List (Equiv.Perm (Fin N))}
    {L : List (X N × SLP)} {f f' : ℕ} (h : ActListAt R w m q S L f) (hf : f ≤ f') :
    ActListAt R w m q S L f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => ⟨R.mono (h.2.2 k hk).1 hf, (h.2.2 k hk).2.1.mono hf,
    (h.2.2 k hk).2.2.mono hf⟩⟩

end ListRepr

/-! ### Copying a list of records and appending one -/

namespace RecSnocW

/-- Input: the address of the old array (`n`, then `3n` words; preserved). -/
abbrev pa : Fin 16 := 0
/-- Not used (preserved). -/
abbrev pb : Fin 16 := 1
/-- The frontier. -/
abbrev frontier : Fin 16 := 2
/-- Output: the address of the new array, the initial frontier. -/
abbrev res : Fin 16 := 3
/-- The number of records. -/
abbrev n : Fin 16 := 4
/-- The first word of the new record (preserved). -/
abbrev a1 : Fin 16 := 5
/-- The second word of the new record (preserved). -/
abbrev a2 : Fin 16 := 6
/-- The third word of the new record (preserved). -/
abbrev a3 : Fin 16 := 7
/-- Loop index. -/
abbrev kk : Fin 16 := 8
/-- Scratch. -/
abbrev t : Fin 16 := 9
/-- Scratch. -/
abbrev u : Fin 16 := 10
/-- Constant one. -/
abbrev one : Fin 16 := 11
/-- The address of the first copied word. -/
abbrev src : Fin 16 := 12
/-- The address of the first written word. -/
abbrev dst : Fin 16 := 13
/-- The number of words to copy. -/
abbrev cnt : Fin 16 := 14

/-- Copy one word. -/
def body : Code .standard 16 := ram[ t ← src + kk; t ← *t; u ← dst + kk; *u ← t; kk ← kk + one ]

/-- Copy the `3n` words. -/
def loop : Code .standard 16 := .loop (.lt kk cnt) body

/-- Write `n + 1` at the frontier, copy the `3n` words of the old records, and append the
record `a1, a2, a3`. -/
def program : Code .standard 16 := ram[
  one ← #1; res ← frontier; n ← *pa; t ← n + one; *res ← t; cnt ← n + n; cnt ← cnt + n;
  src ← pa + one; dst ← res + one; kk ← #0; ⟪loop⟫;
  u ← dst + cnt; *u ← a1; u ← u + one; *u ← a2; u ← u + one; *u ← a3; frontier ← u + one ]

/-- The instruction bound for `n` records. -/
def time (n : ℕ) : ℕ := 21 * n + 20

/-- The cells written for `n` old records. -/
def alloc (n : ℕ) : ℕ := 3 * n + 4

/-- **The copying loop.** -/
theorem loop_exec {w : ℕ} (y : Data 16) {s d c : ℕ} (hs : y.regs src = s) (hd : y.regs dst = d)
    (hc : y.regs cnt = c) (h1 : y.regs one = 1) (hk : y.regs kk = 0) (hsd : s + c ≤ d)
    (hfit : Fits w (d + c)) :
    ∃ z, ExecWithin w loop y z (7 * c + 2) ∧
      (∀ i < c, z.mem (d + i) = y.mem (s + i)) ∧
      (∀ a, (a < d ∨ d + c ≤ a) → z.mem a = y.mem a) ∧
      ∀ i, i ≠ t → i ≠ u → i ≠ kk → z.regs i = y.regs i := by
  have hbody : ∀ z : Data 16, ((∀ i < z.regs kk, z.mem (d + i) = y.mem (s + i)) ∧
      (∀ a, (a < d ∨ d + z.regs kk ≤ a) → z.mem a = y.mem a) ∧
      ∀ i, i ≠ t → i ≠ u → i ≠ kk → z.regs i = y.regs i) → z.regs kk < c →
      ∃ z', ExecWithin w body z z' 5 ∧
        ((∀ i < z.regs kk + 1, z'.mem (d + i) = y.mem (s + i)) ∧
          (∀ a, (a < d ∨ d + (z.regs kk + 1) ≤ a) → z'.mem a = y.mem a) ∧
          ∀ i, i ≠ t → i ≠ u → i ≠ kk → z'.regs i = y.regs i) ∧
        z'.regs kk = z.regs kk + 1 := by
    intro z hz hlt
    obtain ⟨hcp, hout, hregs⟩ := hz
    obtain ⟨j, hj⟩ : ∃ j, z.regs kk = j := ⟨_, rfl⟩
    rw [hj] at hcp hout hlt ⊢
    have zs : z.regs src = s := (hregs src (by decide) (by decide) (by decide)).trans hs
    have zd : z.regs dst = d := (hregs dst (by decide) (by decide) (by decide)).trans hd
    have z1 : z.regs one = 1 := (hregs one (by decide) (by decide) (by decide)).trans h1
    have zsj : z.mem (s + j) = y.mem (s + j) := hout _ (Or.inl (by omega))
    have f1 : Fits w (s + j) := hfit.of_le (by omega)
    have f2 : Fits w (d + j) := hfit.of_le (by omega)
    have f3 : Fits w (j + 1) := hfit.of_le (by omega)
    unfold body
    wram_exec [zs, hj, zsj, zd, z1]
    refine ⟨⟨fun i hi => ?_, fun a ha => ?_, fun i h₁ h₂ h₃ => ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · wram_simp
        exact hcp i hi
      · wram_simp
    · wram_simp
      exact hout a (by omega)
    · wram_simp
      exact hregs i h₁ h₂ h₃
  obtain ⟨z, hz, ⟨hcp, hout, hregs⟩, -⟩ := ExecWithin.loop_count (index := kk) (limit := cnt)
    (body := body) (N := c) (T := 5)
    (fun j z => (∀ i < j, z.mem (d + i) = y.mem (s + i)) ∧
      (∀ a, (a < d ∨ d + j ≤ a) → z.mem a = y.mem a) ∧
      ∀ i, i ≠ t → i ≠ u → i ≠ kk → z.regs i = y.regs i)
    (fun z hz => (hz.2.2 cnt (by decide) (by decide) (by decide)).trans hc) hbody
    (by rw [hk]; exact Nat.zero_le _)
    ⟨fun i hi => absurd hi (by rw [hk]; omega), fun a _ => rfl, fun i _ _ _ => rfl⟩
  rw [hk, Nat.sub_zero] at hz
  exact ⟨z, hz.mono (by omega), hcp, fun a ha => hout a ha, hregs⟩

/-- **Copy and append.** With an array of `n` records (`n` at `pa`, then `3n` words) below the
frontier `f` and `f + 3n + 4` fitting a word, the program writes at `f` the array of `n + 1`
records: the length `n + 1`, the `3n` old words and the words `a1, a2, a3`, within `21 n + 20`
instructions; the frontier ends at `f + 3n + 4`, and memory below `f` and the registers `pa`, `pb`
are unchanged. -/
theorem exec {w : ℕ} (x : Data 16) {f nl : ℕ} (hf : x.regs frontier = f)
    (hn : x.mem (x.regs pa) = nl) (hpa : x.regs pa + 1 + 3 * nl ≤ f)
    (hfit : Fits w (f + alloc nl)) :
    ∃ y, ExecWithin w program x y (time nl) ∧ y.regs res = f ∧
      y.regs frontier = f + alloc nl ∧ y.mem f = nl + 1 ∧
      (∀ i < 3 * nl, y.mem (f + 1 + i) = x.mem (x.regs pa + 1 + i)) ∧
      y.mem (f + 1 + 3 * nl) = x.regs a1 ∧ y.mem (f + 2 + 3 * nl) = x.regs a2 ∧
      y.mem (f + 3 + 3 * nl) = x.regs a3 ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  unfold alloc at hfit ⊢
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have fn1 : Fits w (nl + 1) := hfit.of_le (by omega)
  have fnn : Fits w (nl + nl) := hfit.of_le (by omega)
  have fnnn : Fits w (nl + nl + nl) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have fpa : Fits w (x.regs pa + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hn]
  refine WP.name fun y₁ hy₁ => ?_
  have hy₁m : ∀ a, a ≠ f → y₁.mem a = x.mem a := fun a ha => by subst hy₁; wram_simp
  have hy₁f : y₁.mem f = nl + 1 := by subst hy₁; wram_simp
  obtain ⟨z₁, hz₁, hcp₁, hout₁, hreg₁⟩ := loop_exec y₁ (s := x.regs pa + 1) (d := f + 1)
    (c := nl + nl + nl) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp [hf])
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by omega)
    (hfit.of_le (by omega))
  refine WP.of_execWithin hz₁ ?_
  have z₁dst : z₁.regs dst = f + 1 := by
    rw [hreg₁ dst (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hf]
  have z₁cnt : z₁.regs cnt = nl + nl + nl := by
    rw [hreg₁ cnt (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have z₁one : z₁.regs one = 1 := by
    rw [hreg₁ one (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have z₁res : z₁.regs res = f := by
    rw [hreg₁ res (by decide) (by decide) (by decide)]; subst hy₁; wram_simp [hf]
  have z₁pa : z₁.regs pa = x.regs pa := by
    rw [hreg₁ pa (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have z₁pb : z₁.regs pb = x.regs pb := by
    rw [hreg₁ pb (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have z₁a1 : z₁.regs a1 = x.regs a1 := by
    rw [hreg₁ a1 (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have z₁a2 : z₁.regs a2 = x.regs a2 := by
    rw [hreg₁ a2 (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have z₁a3 : z₁.regs a3 = x.regs a3 := by
    rw [hreg₁ a3 (by decide) (by decide) (by decide)]; subst hy₁; wram_simp
  have e3 : nl + nl + nl = 3 * nl := by omega
  have fA : Fits w (f + 1 + (nl + nl + nl)) := hfit.of_le (by omega)
  have fB : Fits w (f + 1 + (nl + nl + nl) + 1) := hfit.of_le (by omega)
  have fC : Fits w (f + 1 + (nl + nl + nl) + 1 + 1) := hfit.of_le (by omega)
  have fD : Fits w (f + 1 + (nl + nl + nl) + 1 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [z₁dst, z₁cnt, z₁one, z₁a1, z₁a2, z₁a3]
  refine ⟨by unfold time; omega, by wram_simp [z₁res], by wram_simp; omega, ?_, fun i hi => ?_,
    ?_, ?_, ?_, fun c hc => ?_, by wram_simp [z₁pa], by wram_simp [z₁pb]⟩
  · wram_simp
    rw [hout₁ f (Or.inl (by omega)), hy₁f]
  · wram_simp
    rw [hcp₁ i (by omega), hy₁m _ (by omega)]
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp
    rw [hout₁ c (Or.inl (by omega)), hy₁m c (by omega)]

/-- `RecSnocW.exec` for the program run on the registers chosen by an injective `g`; the
registers outside the image of `g` keep their contents. -/
theorem exec_rename {r' w : ℕ} (g : Fin 16 → Fin r') (hg : g.Injective) (x : Data r') {f nl : ℕ}
    (hf : x.regs (g frontier) = f) (hn : x.mem (x.regs (g pa)) = nl)
    (hpa : x.regs (g pa) + 1 + 3 * nl ≤ f) (hfit : Fits w (f + alloc nl)) :
    ∃ y, ExecWithin w (program.rename g) x y (time nl) ∧ y.regs (g res) = f ∧
      y.regs (g frontier) = f + alloc nl ∧ y.mem f = nl + 1 ∧
      (∀ i < 3 * nl, y.mem (f + 1 + i) = x.mem (x.regs (g pa) + 1 + i)) ∧
      y.mem (f + 1 + 3 * nl) = x.regs (g a1) ∧ y.mem (f + 2 + 3 * nl) = x.regs (g a2) ∧
      y.mem (f + 3 + 3 * nl) = x.regs (g a3) ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hn hpa hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end RecSnocW


/-! ### Running the abstract codes in a register bank -/

section CodeRename

variable {X : ℕ → Type} {R : PtRep X} {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N}
  {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}

/-- `ActCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem ActCode.exec_rename (Ca : ActCode R act) {r' : ℕ} {g : Fin Ca.r → Fin r'}
    (hg : g.Injective) {w : ℕ} (x : Data r') {N f : ℕ} {σ : Equiv.Perm (Fin N)} {p : X N}
    (hw : 2 ≤ w) (hbeta : x.regs (g Ca.beta) = radix w) (hhalf : x.regs (g Ca.half) = w / 2)
    (hn : x.regs (g Ca.nn) = N) (hf : x.regs (g Ca.frontier) = f)
    (hσ : PermAt w x.mem (x.regs (g Ca.pg)) σ f) (hp : R.At w x.mem (x.regs (g Ca.px)) p f)
    (hfit : Fits w (f + Ca.time N (R.size p))) :
    CitedRunIn g w Ca.code x Ca.frontier [Ca.pg, Ca.px, Ca.nn, Ca.beta, Ca.half] f
      (Ca.time N (R.size p)) fun y => R.At w y.mem (y.regs Ca.res) (act σ p) (y.regs Ca.frontier) :=
  (Ca.exec (x.comap g) hw hbeta hhalf hn hf hσ hp hfit).rename hg

/-- `EqvCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem EqvCode.exec_rename (Ce : EqvCode R RC rel) {r' : ℕ} {g : Fin Ce.r → Fin r'}
    (hg : g.Injective) {w : ℕ} (x : Data r') {N f : ℕ} {c : Cx N} {a b : X N}
    (hw : 2 ≤ w) (hbeta : x.regs (g Ce.beta) = radix w) (hhalf : x.regs (g Ce.half) = w / 2)
    (hn : x.regs (g Ce.nn) = N) (hf : x.regs (g Ce.frontier) = f)
    (hc : RC.At w x.mem (x.regs (g Ce.pc)) c f) (ha : R.At w x.mem (x.regs (g Ce.pa)) a f)
    (hb : R.At w x.mem (x.regs (g Ce.pb)) b f)
    (hfit : Fits w (f + Ce.time N (RC.size c) (R.size a + R.size b))) :
    CitedRunIn g w Ce.code x Ce.frontier [Ce.pc, Ce.pa, Ce.pb, Ce.nn, Ce.beta, Ce.half] f
      (Ce.time N (RC.size c) (R.size a + R.size b)) fun y => y.regs Ce.flag = (rel c a b).toNat :=
  (Ce.exec (x.comap g) hw hbeta hhalf hn hf hc ha hb hfit).rename hg

end CodeRename

/-! ### The orbit search -/

namespace ActOrbitW

variable {X : ℕ → Type} {R : PtRep X} {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N}
  {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}

/-- The size of the bank shared by the action code and the test code. -/
def bk (Ca : ActCode R act) (Ce : EqvCode R RC rel) : ℕ := max Ca.r Ce.r

/-- The low bank (`SLPGenW`, `SLPMulW`, `PermMul`, `PermOne`, `RecSnocW`): register `j` of the
routine is register `j`. -/
def lbank {M k : ℕ} (hk : k ≤ 20) (j : Fin k) : Fin (52 + M) := ⟨j.val, by have := j.2; omega⟩

/-- The high bank (the action code and the test code): register `j` is register `52 + j`. -/
def obank {M k : ℕ} (hk : k ≤ M) (j : Fin k) : Fin (52 + M) := ⟨52 + j.val, by have := j.2; omega⟩

/-- Bank register: first operand. -/
abbrev bPa {M : ℕ} : Fin (52 + M) := ⟨0, by omega⟩
/-- Bank register: second operand. -/
abbrev bPb {M : ℕ} : Fin (52 + M) := ⟨1, by omega⟩
/-- Bank register: frontier. -/
abbrev bFr {M : ℕ} : Fin (52 + M) := ⟨2, by omega⟩
/-- Bank register: result. -/
abbrev bRes {M : ℕ} : Fin (52 + M) := ⟨3, by omega⟩
/-- Bank register: generator index of `SLPGenW`, degree of `PermOne`. -/
abbrev bGi {M : ℕ} : Fin (52 + M) := ⟨4, by omega⟩
/-- Bank register: first word of `RecSnocW`. -/
abbrev bA1 {M : ℕ} : Fin (52 + M) := ⟨5, by omega⟩
/-- Bank register: second word of `RecSnocW`. -/
abbrev bA2 {M : ℕ} : Fin (52 + M) := ⟨6, by omega⟩
/-- Bank register: third word of `RecSnocW`. -/
abbrev bA3 {M : ℕ} : Fin (52 + M) := ⟨7, by omega⟩
/-- Input: the address of the generators `S` (`PermListAt`; preserved). -/
abbrev pS {M : ℕ} : Fin (52 + M) := ⟨20, by omega⟩
/-- Input: the address of the start point `x₀` (preserved). -/
abbrev px0 {M : ℕ} : Fin (52 + M) := ⟨21, by omega⟩
/-- Input: the address of the context of the test (preserved). -/
abbrev pc {M : ℕ} : Fin (52 + M) := ⟨22, by omega⟩
/-- Input: the degree `N` (preserved). -/
abbrev nn {M : ℕ} : Fin (52 + M) := ⟨23, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {M : ℕ} : Fin (52 + M) := ⟨24, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {M : ℕ} : Fin (52 + M) := ⟨25, by omega⟩
/-- The frontier. -/
abbrev frontier {M : ℕ} : Fin (52 + M) := ⟨26, by omega⟩
/-- Output: the address of the orbit list. -/
abbrev res {M : ℕ} : Fin (52 + M) := ⟨27, by omega⟩
/-- The number of generators. -/
abbrev ns {M : ℕ} : Fin (52 + M) := ⟨28, by omega⟩
/-- The address of the first generator pointer. -/
abbrev pS1 {M : ℕ} : Fin (52 + M) := ⟨29, by omega⟩
/-- The address of the current array of records. -/
abbrev arr {M : ℕ} : Fin (52 + M) := ⟨30, by omega⟩
/-- The number of entries found. -/
abbrev len {M : ℕ} : Fin (52 + M) := ⟨31, by omega⟩
/-- The number of entries at the start of the round. -/
abbrev start {M : ℕ} : Fin (52 + M) := ⟨32, by omega⟩
/-- The index of the current entry. -/
abbrev ei {M : ℕ} : Fin (52 + M) := ⟨33, by omega⟩
/-- The index of the current generator. -/
abbrev si {M : ℕ} : Fin (52 + M) := ⟨34, by omega⟩
/-- The index of the compared entry. -/
abbrev kk {M : ℕ} : Fin (52 + M) := ⟨35, by omega⟩
/-- `1` once a related entry is found. -/
abbrev found {M : ℕ} : Fin (52 + M) := ⟨36, by omega⟩
/-- `1` while the search goes on. -/
abbrev go {M : ℕ} : Fin (52 + M) := ⟨37, by omega⟩
/-- The address of the point of the current entry. -/
abbrev pt {M : ℕ} : Fin (52 + M) := ⟨38, by omega⟩
/-- The address of the program of the current entry. -/
abbrev pprog {M : ℕ} : Fin (52 + M) := ⟨39, by omega⟩
/-- The address of the permutation of the current entry. -/
abbrev pperm {M : ℕ} : Fin (52 + M) := ⟨40, by omega⟩
/-- The address of the current generator. -/
abbrev gp {M : ℕ} : Fin (52 + M) := ⟨41, by omega⟩
/-- The address of the image of the current point. -/
abbrev yv {M : ℕ} : Fin (52 + M) := ⟨42, by omega⟩
/-- The frontier before the current task. -/
abbrev saveF {M : ℕ} : Fin (52 + M) := ⟨43, by omega⟩
/-- The address of a new program. -/
abbrev u {M : ℕ} : Fin (52 + M) := ⟨44, by omega⟩
/-- The address of a new permutation. -/
abbrev v {M : ℕ} : Fin (52 + M) := ⟨45, by omega⟩
/-- Address scratch. -/
abbrev ad {M : ℕ} : Fin (52 + M) := ⟨46, by omega⟩
/-- Value scratch. -/
abbrev t {M : ℕ} : Fin (52 + M) := ⟨47, by omega⟩
/-- Constant zero. -/
abbrev zero {M : ℕ} : Fin (52 + M) := ⟨48, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (52 + M) := ⟨49, by omega⟩
/-- The output array of the Schreier generators. -/
abbrev out {M : ℕ} : Fin (52 + M) := ⟨50, by omega⟩
/-- The number of Schreier generators written. -/
abbrev cnt {M : ℕ} : Fin (52 + M) := ⟨51, by omega⟩

/-- The action code fits the high bank. -/
theorem leA (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Ca.r ≤ bk Ca Ce := le_max_left _ _

/-- The test code fits the high bank. -/
theorem leE (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Ce.r ≤ bk Ca Ce := le_max_right _ _

section Roles

variable {Ca : ActCode R act} {Ce : EqvCode R RC rel}

/-- Bank register `Ca.pg`. -/
abbrev aPg : Fin (52 + bk Ca Ce) := obank (leA Ca Ce) Ca.pg
/-- Bank register `Ca.px`. -/
abbrev aPx : Fin (52 + bk Ca Ce) := obank (leA Ca Ce) Ca.px
/-- Bank register `Ca.nn`. -/
abbrev aNn : Fin (52 + bk Ca Ce) := obank (leA Ca Ce) Ca.nn
/-- Bank register `Ca.beta`. -/
abbrev aBeta : Fin (52 + bk Ca Ce) := obank (leA Ca Ce) Ca.beta
/-- Bank register `Ca.half`. -/
abbrev aHalf : Fin (52 + bk Ca Ce) := obank (leA Ca Ce) Ca.half
/-- Bank register `Ca.frontier`. -/
abbrev aFr : Fin (52 + bk Ca Ce) := obank (leA Ca Ce) Ca.frontier
/-- Bank register `Ca.res`. -/
abbrev aRes : Fin (52 + bk Ca Ce) := obank (leA Ca Ce) Ca.res
/-- Bank register `Ce.pc`. -/
abbrev ePc : Fin (52 + bk Ca Ce) := obank (leE Ca Ce) Ce.pc
/-- Bank register `Ce.pa`. -/
abbrev ePa : Fin (52 + bk Ca Ce) := obank (leE Ca Ce) Ce.pa
/-- Bank register `Ce.pb`. -/
abbrev ePb : Fin (52 + bk Ca Ce) := obank (leE Ca Ce) Ce.pb
/-- Bank register `Ce.nn`. -/
abbrev eNn : Fin (52 + bk Ca Ce) := obank (leE Ca Ce) Ce.nn
/-- Bank register `Ce.beta`. -/
abbrev eBeta : Fin (52 + bk Ca Ce) := obank (leE Ca Ce) Ce.beta
/-- Bank register `Ce.half`. -/
abbrev eHalf : Fin (52 + bk Ca Ce) := obank (leE Ca Ce) Ce.half
/-- Bank register `Ce.frontier`. -/
abbrev eFr : Fin (52 + bk Ca Ce) := obank (leE Ca Ce) Ce.frontier
/-- Bank register `Ce.flag`. -/
abbrev eFlag : Fin (52 + bk Ca Ce) := obank (leE Ca Ce) Ce.flag

end Roles

/-- The action code in the high bank. -/
def actCode (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) :=
  Ca.code.rename (obank (leA Ca Ce))
/-- The test code in the high bank. -/
def eqvCode (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) :=
  Ce.code.rename (obank (leE Ca Ce))
/-- `SLPGenW` in the low bank. -/
def genCode {M : ℕ} : Code .standard (52 + M) := SLPGenW.program.rename (lbank le_rfl)
/-- `SLPMulW` in the low bank. -/
def mulCode {M : ℕ} : Code .standard (52 + M) := SLPMulW.program.rename (lbank le_rfl)
/-- `PermMul` in the low bank. -/
def pmulCode {M : ℕ} : Code .standard (52 + M) := PermMul.program.rename (lbank (by norm_num))
/-- `PermOne` in the low bank. -/
def poneCode {M : ℕ} : Code .standard (52 + M) := PermOne.program.rename (lbank (by norm_num))
/-- `RecSnocW` in the low bank. -/
def snocCode {M : ℕ} : Code .standard (52 + M) := RecSnocW.program.rename (lbank (by norm_num))

/-- The image of the current point under the generator `si` (the action code). -/
def actCall (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) := ram[
  gp ← pS1 + si; gp ← *gp; saveF ← frontier;
  aPg ← gp; aPx ← pt; aNn ← nn; aBeta ← beta; aHalf ← half; aFr ← frontier;
  ⟪actCode Ca Ce⟫; yv ← aRes; frontier ← aFr ]

/-- Compare the image with the point of the entry `kk` (the test code, with its scratch above the
frontier); `found` becomes `1` if they are related. -/
def scanBody (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) := ram[
  ad ← kk + kk; ad ← ad + kk; ad ← arr + ad; ad ← ad + one; ad ← *ad;
  ePc ← pc; ePa ← yv; ePb ← ad; eNn ← nn; eBeta ← beta; eHalf ← half; eFr ← frontier;
  ⟪eqvCode Ca Ce⟫; t ← eFlag;
  if t = zero then [ t ← t ] else [ found ← one ];
  kk ← kk + one ]

/-- Compare the image with all listed points. -/
def scanLoop (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) :=
  .loop (.lt kk len) (scanBody Ca Ce)

/-- A new point: its program `mul (gen si) prog` (`SLPGenW`, `SLPMulW`), its permutation
`S[si] * perm` (`PermMul`), and a fresh copy of the array with its record appended
(`RecSnocW`). -/
def newEntry {M : ℕ} : Code .standard (52 + M) := ram[
  bGi ← si; bFr ← frontier; ⟪genCode⟫; u ← bRes; frontier ← bFr;
  bPa ← u; bPb ← pprog; bFr ← frontier; ⟪mulCode⟫; u ← bRes; frontier ← bFr;
  bPa ← gp; bPb ← pperm; bFr ← frontier; ⟪pmulCode⟫; v ← bRes; frontier ← bFr;
  bPa ← arr; bA1 ← yv; bA2 ← u; bA3 ← v; bFr ← frontier; ⟪snocCode⟫; arr ← bRes;
  frontier ← bFr; len ← len + one ]

/-- One task (`actStep`): the image of the current point under the generator `si`, appended if
no listed point is related to it, and discarded (the frontier reset) otherwise. -/
def taskBody (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) := ram[
  ⟪actCall Ca Ce⟫; found ← zero; kk ← zero; ⟪scanLoop Ca Ce⟫;
  if found = zero then [ ⟪newEntry⟫ ] else [ frontier ← saveF ];
  si ← si + one ]

/-- All generators on the current entry. -/
def genLoop (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) :=
  .loop (.lt si ns) (taskBody Ca Ce)

/-- One entry: load its record and run its tasks. -/
def entryBody (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) := ram[
  ad ← ei + ei; ad ← ad + ei; ad ← arr + ad; ad ← ad + one; pt ← *ad; ad ← ad + one;
  pprog ← *ad; ad ← ad + one; pperm ← *ad; si ← zero; ⟪genLoop Ca Ce⟫; ei ← ei + one ]

/-- The entries of the round list. -/
def entryLoop (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) :=
  .loop (.lt ei start) (entryBody Ca Ce)

/-- One round (`actRound`); the search stops after a round that adds nothing. -/
def roundBody (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) := ram[
  start ← len; ei ← zero; ⟪entryLoop Ca Ce⟫;
  if len = start then [ go ← zero ] else [ go ← one ] ]

/-- The rounds. -/
def roundLoop (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) :=
  .loop (.eq go one) (roundBody Ca Ce)

/-- The first entry `(x₀, [])`: the identity (`PermOne`), the empty program, and the array of one
record. -/
def init {M : ℕ} : Code .standard (52 + M) := ram[
  zero ← #0; one ← #1; ns ← *pS; pS1 ← pS + one;
  bGi ← nn; bFr ← frontier; ⟪poneCode⟫; pperm ← bRes; frontier ← bFr;
  *frontier ← zero; pprog ← frontier; frontier ← frontier + one;
  arr ← frontier; *arr ← one; ad ← arr + one; *ad ← px0; ad ← ad + one; *ad ← pprog;
  ad ← ad + one; *ad ← pperm; frontier ← ad + one; len ← one; go ← one ]

/-- **The orbit search** (refines `actOrbit`): the first entry, then the rounds; the address of
the final array of records in `res`. -/
def program (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) := ram[
  ⟪init⟫; ⟪roundLoop Ca Ce⟫; res ← arr ]

/-! #### Registers -/

/-- The low bank misses the registers from `20` on. -/
theorem lbank_ne {M k : ℕ} (hk : k ≤ 20) (j : Fin k) (i : Fin (52 + M)) (hi : 20 ≤ i.val) :
    lbank hk j ≠ i := by
  intro e
  have h₁ := congrArg Fin.val e
  have h₂ := j.2
  simp only [lbank] at h₁
  omega

/-- The low bank is injective. -/
theorem lbank_injective {M k : ℕ} (hk : k ≤ 20) : (lbank (M := M) hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [lbank] at this
  exact Fin.ext this

/-- The high bank misses the registers below `52`. -/
theorem obank_ne {M k : ℕ} (hk : k ≤ M) (j : Fin k) (i : Fin (52 + M)) (hi : i.val < 52) :
    obank hk j ≠ i := by
  intro e
  have := congrArg Fin.val e
  simp only [obank] at this
  omega

/-- The high bank is injective. -/
theorem obank_injective {M k : ℕ} (hk : k ≤ M) : (obank hk).Injective := by
  intro a b e
  have := congrArg Fin.val e
  simp only [obank] at this
  exact Fin.ext (by omega)

/-- The roles of the action code are distinct registers. -/
theorem aroles (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    aPg (Ca := Ca) (Ce := Ce) ≠ aPx ∧ aPg (Ca := Ca) (Ce := Ce) ≠ aNn ∧
      aPg (Ca := Ca) (Ce := Ce) ≠ aBeta ∧ aPg (Ca := Ca) (Ce := Ce) ≠ aHalf ∧
      aPg (Ca := Ca) (Ce := Ce) ≠ aFr ∧ aPx (Ca := Ca) (Ce := Ce) ≠ aNn ∧
      aPx (Ca := Ca) (Ce := Ce) ≠ aBeta ∧ aPx (Ca := Ca) (Ce := Ce) ≠ aHalf ∧
      aPx (Ca := Ca) (Ce := Ce) ≠ aFr ∧ aNn (Ca := Ca) (Ce := Ce) ≠ aBeta ∧
      aNn (Ca := Ca) (Ce := Ce) ≠ aHalf ∧ aNn (Ca := Ca) (Ce := Ce) ≠ aFr ∧
      aBeta (Ca := Ca) (Ce := Ce) ≠ aHalf ∧ aBeta (Ca := Ca) (Ce := Ce) ≠ aFr ∧
      aHalf (Ca := Ca) (Ce := Ce) ≠ aFr := by
  have hnd := Ca.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16, -⟩, ⟨n23, n24, n25, n26, -⟩, ⟨n34, n35, n36, -⟩,
    ⟨n45, n46, -⟩, ⟨n56, -⟩, -⟩ := hnd
  have inj := obank_injective (M := bk Ca Ce) (leA Ca Ce)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n16, inj.ne n23, inj.ne n24,
    inj.ne n25, inj.ne n26, inj.ne n34, inj.ne n35, inj.ne n36, inj.ne n45, inj.ne n46,
    inj.ne n56⟩

/-- The roles of the test code are distinct registers. -/
theorem eroles (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    ePc (Ca := Ca) (Ce := Ce) ≠ ePa ∧ ePc (Ca := Ca) (Ce := Ce) ≠ ePb ∧
      ePc (Ca := Ca) (Ce := Ce) ≠ eNn ∧ ePc (Ca := Ca) (Ce := Ce) ≠ eBeta ∧
      ePc (Ca := Ca) (Ce := Ce) ≠ eHalf ∧ ePc (Ca := Ca) (Ce := Ce) ≠ eFr ∧
      ePa (Ca := Ca) (Ce := Ce) ≠ ePb ∧ ePa (Ca := Ca) (Ce := Ce) ≠ eNn ∧
      ePa (Ca := Ca) (Ce := Ce) ≠ eBeta ∧ ePa (Ca := Ca) (Ce := Ce) ≠ eHalf ∧
      ePa (Ca := Ca) (Ce := Ce) ≠ eFr ∧ ePb (Ca := Ca) (Ce := Ce) ≠ eNn ∧
      ePb (Ca := Ca) (Ce := Ce) ≠ eBeta ∧ ePb (Ca := Ca) (Ce := Ce) ≠ eHalf ∧
      ePb (Ca := Ca) (Ce := Ce) ≠ eFr ∧ eNn (Ca := Ca) (Ce := Ce) ≠ eBeta ∧
      eNn (Ca := Ca) (Ce := Ce) ≠ eHalf ∧ eNn (Ca := Ca) (Ce := Ce) ≠ eFr ∧
      eBeta (Ca := Ca) (Ce := Ce) ≠ eHalf ∧ eBeta (Ca := Ca) (Ce := Ce) ≠ eFr ∧
      eHalf (Ca := Ca) (Ce := Ce) ≠ eFr := by
  have hnd := Ce.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, n16, n17, -⟩, ⟨n23, n24, n25, n26, n27, -⟩,
    ⟨n34, n35, n36, n37, -⟩, ⟨n45, n46, n47, -⟩, ⟨n56, n57, -⟩, ⟨n67, -⟩, -⟩ := hnd
  have inj := obank_injective (M := bk Ca Ce) (leE Ca Ce)
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n16, inj.ne n17, inj.ne n23,
    inj.ne n24, inj.ne n25, inj.ne n26, inj.ne n27, inj.ne n34, inj.ne n35, inj.ne n36,
    inj.ne n37, inj.ne n45, inj.ne n46, inj.ne n47, inj.ne n56, inj.ne n57, inj.ne n67⟩

/-! #### Comparing with the listed points -/

/-- One more listed point. -/
theorem any_take_succ {N : ℕ} (p : X N × SLP → Bool) (acc : List (X N × SLP)) {k : ℕ}
    (hk : k < acc.length) : (acc.take (k + 1)).any p = ((acc.take k).any p || p acc[k]) := by
  rw [List.take_succ_eq_append_getElem hk, List.any_append]
  simp

/-- **The comparison loop.** With the image `a` at `yv` and the list `acc` at `arr` (both valid
below the frontier `F`, all points of `acc` of the size of `a`), `found = 0` and `kk = 0`, the loop
calls the test code on `a` and each listed point and sets `found` to `1` iff some listed point is
related to `a`, within `|acc| (T + 19) + 2` instructions for the test bound `T`. Memory below `F`
and the registers below `52` other than `ad`, `t`, `found`, `kk` are unchanged. -/
theorem scan_exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w) {N : ℕ}
    {c : Cx N} {S : List (Equiv.Perm (Fin N))} {acc : List (X N × SLP)} {a : X N}
    (y : Data (52 + bk Ca Ce)) {F : ℕ} (hF : y.regs frontier = F)
    (hpc : RC.At w y.mem (y.regs pc) c F) (hyv : R.At w y.mem (y.regs yv) a F)
    (hlist : ActListAt R w y.mem (y.regs arr) S acc F) (hlen : y.regs len = acc.length)
    (hnn : y.regs nn = N) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0) (hkk : y.regs kk = 0)
    (hfound : y.regs found = 0) (hsize : ∀ q ∈ acc, R.size q.1 = R.size a)
    (hfit : Fits w (F + Ce.time N (RC.size c) (R.size a + R.size a))) :
    ∃ z, ExecWithin w (scanLoop Ca Ce) y z
        (acc.length * (Ce.time N (RC.size c) (R.size a + R.size a) + 19) + 2) ∧
      z.regs found = (acc.any fun q => rel c a q.1).toNat ∧ (∀ b < F, z.mem b = y.mem b) ∧
      ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ ad → j ≠ t → j ≠ found → j ≠ kk →
        z.regs j = y.regs j := by
  set T := Ce.time N (RC.size c) (R.size a + R.size a) with hT
  have hq := hlist.1
  have hal := hlist.2.1
  have hfq : Fits w F := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21⟩ := eroles Ca Ce
  let P : ℕ → Data (52 + bk Ca Ce) → Prop := fun k z =>
    z.regs found = ((acc.take k).any fun q => rel c a q.1).toNat ∧ (∀ b < F, z.mem b = y.mem b) ∧
      ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ ad → j ≠ t → j ≠ found → j ≠ kk →
        z.regs j = y.regs j
  have hstep : ∀ z, P (z.regs kk) z → z.regs kk < acc.length →
      ∃ z', ExecWithin w (scanBody Ca Ce) z z' (T + 17) ∧ P (z.regs kk + 1) z' ∧
        z'.regs kk = z.regs kk + 1 := by
    intro z hz hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs kk = k := ⟨_, rfl⟩
    rw [hk] at hz hlt ⊢
    obtain ⟨hzf, hzm, hzr⟩ := hz
    have z_arr : z.regs arr = y.regs arr := hzr arr (by simp) (by simp) (by simp)
      (by simp) (by simp)
    have z_one : z.regs one = 1 := (hzr one (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hone
    have z_zero : z.regs zero = 0 := (hzr zero (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hzero
    have z_pc : z.regs pc = y.regs pc := hzr pc (by simp) (by simp) (by simp) (by simp)
      (by simp)
    have z_yv : z.regs yv = y.regs yv := hzr yv (by simp) (by simp) (by simp) (by simp)
      (by simp)
    have z_nn : z.regs nn = N := (hzr nn (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hnn
    have z_beta : z.regs beta = radix w := (hzr beta (by simp) (by simp) (by simp)
      (by simp) (by simp)).trans hbeta
    have z_half : z.regs half = w / 2 := (hzr half (by simp) (by simp) (by simp)
      (by simp) (by simp)).trans hhalf
    have z_fr : z.regs frontier = F := (hzr frontier (by simp) (by simp) (by simp)
      (by simp) (by simp)).trans hF
    have hcell : z.mem (y.regs arr + 1 + 3 * k) = y.mem (y.regs arr + 1 + 3 * k) :=
      hzm _ (by omega)
    have f1 : Fits w (k + k) := hfq.of_le (by omega)
    have f2 : Fits w (k + k + k) := hfq.of_le (by omega)
    have f3 : Fits w (y.regs arr + (k + k + k)) := hfq.of_le (by omega)
    have f4 : Fits w (y.regs arr + (k + k + k) + 1) := hfq.of_le (by omega)
    have f5 : Fits w (k + 1) := hfq.of_le (by omega)
    have e3 : y.regs arr + (k + k + k) + 1 = y.regs arr + 1 + 3 * k := by omega
    obtain ⟨hpa, -, -⟩ := hlist.2.2 k hlt
    unfold scanBody
    wram_exec [hk, z_arr, z_one, e3, hcell, z_pc, z_yv, z_nn, z_beta, z_half, z_fr]
    refine WP.name fun z₁ hz₁ => ?_
    have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
    have k₁ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ ad → z₁.regs j = z.regs j := by
      intro j hj h₁
      have n₁ := obank_ne (leE Ca Ce) Ce.pc j hj
      have n₂ := obank_ne (leE Ca Ce) Ce.pa j hj
      have n₃ := obank_ne (leE Ca Ce) Ce.pb j hj
      have n₄ := obank_ne (leE Ca Ce) Ce.nn j hj
      have n₅ := obank_ne (leE Ca Ce) Ce.beta j hj
      have n₆ := obank_ne (leE Ca Ce) Ce.half j hj
      have n₇ := obank_ne (leE Ca Ce) Ce.frontier j hj
      subst hz₁
      wram_simp
    have hzm' : ∀ b < F, z.mem b = y.mem b := hzm
    obtain ⟨z₂, hz₂, hout₂, -, -, hmem₂, -, hframe₂⟩ :=
      Ce.exec_rename (obank_injective (leE Ca Ce)) z₁ (f := F) (c := c) (a := a) (b := acc[k].1) hw
        (by subst hz₁; wram_simp [d16, d17, d18, d19, d20, d21])
        (by subst hz₁; wram_simp [d18, d20, d21])
        (by subst hz₁; wram_simp [d16, d17, d18, d19])
        (by subst hz₁; wram_simp)
        (by
          have e : z₁.regs ePc = y.regs pc := by
            subst hz₁; wram_simp [d1, d2, d3, d4, d5, d6]
          rw [e, em₁]
          exact RC.mono_mem hpc (fun b hb => hzm' b hb))
        (by
          have e : z₁.regs ePa = y.regs yv := by
            subst hz₁; wram_simp [d7, d8, d9, d10, d11]
          rw [e, em₁]
          exact R.mono_mem hyv (fun b hb => hzm' b hb))
        (by
          have e : z₁.regs ePb = y.mem (y.regs arr + 1 + 3 * k) := by
            subst hz₁; wram_simp [d12, d13, d14, d15]
          rw [e, em₁]
          exact R.mono_mem hpa (fun b hb => hzm' b hb))
        (by rw [hsize _ (List.getElem_mem hlt)]; exact hfit)
    refine WP.of_execWithin hz₂ ?_
    have k₂ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ ad → z₂.regs j = z.regs j :=
      fun j hj h₁ => (hframe₂ j fun i => obank_ne (leE Ca Ce) i j hj).trans (k₁ j hj h₁)
    have hfl : z₂.regs eFlag = (rel c a acc[k].1).toNat := hout₂
    have z₂_zero : z₂.regs zero = 0 := (k₂ zero (by simp) (by simp)).trans z_zero
    have z₂_one : z₂.regs one = 1 := (k₂ one (by simp) (by simp)).trans z_one
    have z₂_kk : z₂.regs kk = k := (k₂ kk (by simp) (by simp)).trans hk
    have z₂_found : z₂.regs found = ((acc.take k).any fun q => rel c a q.1).toNat :=
      (k₂ found (by simp) (by simp)).trans hzf
    have hm₂ : ∀ b < F, z₂.mem b = y.mem b := fun b hb => by
      rw [hmem₂ b hb, em₁, hzm b hb]
    have hany := any_take_succ (fun q => rel c a q.1) acc hlt
    have hTk : Ce.time N (RC.size c) (R.size a + R.size acc[k].1) = T := by
      rw [hsize _ (List.getElem_mem hlt)]
    cases hb : rel c a acc[k].1 with
    | false =>
      rw [hb] at hfl
      simp only [Bool.toNat_false] at hfl
      wram_exec [hfl, z₂_zero, z₂_one, z₂_kk]
      refine ⟨?_, by wram_simp⟩
      refine ⟨?_, fun b hb' => ?_, fun j hj h₁ h₂ h₃ h₄ => ?_⟩
      · wram_simp
        rw [z₂_found, hany, hb, Bool.or_false]
      · wram_simp
        exact hm₂ b hb'
      · wram_simp
        rw [k₂ j hj h₁, hzr j hj h₁ h₂ h₃ h₄]
    | true =>
      rw [hb] at hfl
      simp only [Bool.toNat_true] at hfl
      wram_exec [hfl, z₂_zero, z₂_one, z₂_kk]
      refine ⟨?_, by wram_simp⟩
      refine ⟨?_, fun b hb' => ?_, fun j hj h₁ h₂ h₃ h₄ => ?_⟩
      · wram_simp
        rw [hany, hb, Bool.or_true]
        rfl
      · wram_simp
        exact hm₂ b hb'
      · wram_simp
        rw [k₂ j hj h₁, hzr j hj h₁ h₂ h₃ h₄]
  obtain ⟨z, hz, ⟨hzf, hzm, hzr⟩, -⟩ := ExecWithin.loop_count (index := kk) (limit := len)
    (body := scanBody Ca Ce) (N := acc.length) (T := T + 17) P
    (fun z hz => (hz.2.2 len (by simp) (by simp) (by simp) (by simp) (by simp)).trans
      hlen) hstep (by rw [hkk]; exact Nat.zero_le _)
    ⟨by rw [hfound, hkk]; rfl, fun b _ => rfl, fun j _ _ _ _ _ => rfl⟩
  rw [hkk, Nat.sub_zero] at hz
  refine ⟨z, hz, ?_, hzm, hzr⟩
  rw [hzf, List.take_length]


/-! #### A new entry -/

/-- The instruction bound of `newEntry`, for a program of `lq` instructions and `n` records. -/
def newTime (N lq n : ℕ) : ℕ := SLPMulW.time 1 lq + PermMul.time N + RecSnocW.time n + 31

/-- The cells allocated by `newEntry`, for a program of `lq` instructions and `n` records. -/
def newAlloc (N lq n : ℕ) : ℕ :=
  SLPGenW.alloc + SLPMulW.alloc 1 lq + PermMul.alloc N + RecSnocW.alloc n

set_option maxHeartbeats 1000000 in
/-- **A new entry.** With the image `p'` at `yv`, the generator `S[i]` at `gp` (`i` in `si`), the
program and the permutation of the current entry `e` at `pprog`, `pperm`, and the list `acc` at
`arr` (all below the frontier `F`), `newEntry` writes the program `mul (gen i) e.2`, its value
`S[i] * eval S e.2`, and a fresh array of records for `acc ++ [(p', mul (gen i) e.2)]` above `F`,
within `newTime N |e.2| |acc|` instructions. Memory below `F` and the registers from `20` on
other than `u`, `v`, `arr`, `frontier`, `len` are unchanged. -/
theorem newEntry_exec {M w : ℕ} (y : Data (52 + M)) {N F i : ℕ} {S : List (Equiv.Perm (Fin N))}
    {acc : List (X N × SLP)} {e : X N × SLP} {p' : X N}
    (hF : y.regs frontier = F) (hsi : y.regs si = i) (hi : i < S.length)
    (hgp : PermAt w y.mem (y.regs gp) S[i] F)
    (hpprog : SLPAt y.mem (y.regs pprog) e.2 F) (hrefs : SLPRefsLe e.2 e.2.length)
    (hpperm : PermAt w y.mem (y.regs pperm) (SLP.eval S e.2) F)
    (hyv : R.At w y.mem (y.regs yv) p' F)
    (hlist : ActListAt R w y.mem (y.regs arr) S acc F) (hlen : y.regs len = acc.length)
    (hone : y.regs one = 1) (hfit : Fits w (F + newAlloc N e.2.length acc.length)) :
    ∃ z, ExecWithin w newEntry y z (newTime N e.2.length acc.length) ∧
      ActListAt R w z.mem (z.regs arr) S (acc ++ [(p', SLP.mul (SLP.gen i) e.2)])
        (z.regs frontier) ∧
      z.regs len = acc.length + 1 ∧ F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + newAlloc N e.2.length acc.length ∧ (∀ b < F, z.mem b = y.mem b) ∧
      ∀ j : Fin (52 + M), 20 ≤ j.val → j ≠ u → j ≠ v → j ≠ arr → j ≠ frontier → j ≠ len →
        z.regs j = y.regs j := by
  have hNA : newAlloc N e.2.length acc.length =
      3 + (3 * (1 + e.2.length) + 4) + (N + 1) + (3 * acc.length + 4) := rfl
  have hq := hlist.1
  have hal := hlist.2.1
  unfold newEntry
  wram_exec [hsi, hF]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs bFr = F := by subst hy₁; wram_simp
  have e₂ : y₁.regs bGi = i := by subst hy₁; wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (52 + M), 20 ≤ r.val → y₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ bGi := fun h => by subst h; simp at hr
    have n₂ : r ≠ bFr := fun h => by subst h; simp at hr
    subst hy₁
    wram_simp
  wram_call (SLPGenW.exec (y₁.comap (lbank (M := M) le_rfl)) (f := F) (i := i) e₁ e₂
      (hfit.of_le (by rw [hNA]; unfold SLPGenW.alloc; omega)))
    renamed (lbank_injective _) with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  have r₂ : y₂.regs bRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs bFr = F' := ⟨_, rfl⟩
  have hP₂' : SLPAt y₂.mem F (SLP.gen i) F₂ := by rw [← hF₂]; exact hP₂
  have hhi₂' : F₂ ≤ F + 3 := by rw [← hF₂]; exact hhi₂
  have hlo₂ : F + 3 ≤ F₂ := by have := hP₂'.2.1; simp [slpWords_gen] at this; omega
  have g₂ : ∀ r : Fin (52 + M), 20 ≤ r.val → y₂.regs r = y.regs r := fun r hr =>
    (hout₂ r (lbank_ne _ · r hr)).trans (g₁ r hr)
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have p₂ : y₂.regs pprog = y.regs pprog := g₂ pprog (by simp)
  wram_exec [r₂, hF₂, p₂]
  refine WP.name fun y₃ hy₃ => ?_
  have e₃ : y₃.regs bFr = F₂ := by subst hy₃; wram_simp
  have e₄ : y₃.regs bPa = F := by subst hy₃; wram_simp
  have e₅ : y₃.regs bPb = y.regs pprog := by subst hy₃; wram_simp
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ u → r ≠ frontier → y₃.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFr := fun h => by subst h; simp at hr
    rw [← g₂ r hr]
    subst hy₃
    wram_simp
  have hpp₃ : SLPAt y₃.mem (y₃.regs bPb) e.2 F₂ := by
    rw [e₅, em₃]
    exact (hpprog.frame fun c _ hc => m₂ c hc).mono (by omega)
  wram_call (SLPMulW.exec (y₃.comap (lbank (M := M) le_rfl)) (f := F₂)
      (p := SLP.gen i) (q := e.2) e₃
      (by rw [Data.comap_regs, Data.comap_mem]; exact e₄ ▸ em₃ ▸ hP₂')
      hpp₃ ((slpRefsLe_gen i).mono (Nat.zero_le _)) hrefs
      (hfit.of_le (by rw [hNA]; unfold SLPMulW.alloc; simp only [SLP.length_gen]; omega)))
    renamed (lbank_injective _) with y₄ ⟨⟨hres₄, hP₄, hhi₄, hmem₄, -, -⟩, hout₄⟩
  have r₄ : y₄.regs bRes = F₂ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs bFr = F' := ⟨_, rfl⟩
  have hP₄' : SLPAt y₄.mem F₂ (SLP.mul (SLP.gen i) e.2) F₄ := by rw [← hF₄]; exact hP₄
  have hhi₄' : F₄ ≤ F₂ + SLPMulW.alloc (SLP.gen i).length e.2.length := by
    rw [← hF₄]; exact hhi₄
  have hlo₄ : F₂ < F₄ := by have := hP₄'.2.1; omega
  have hhi₄'' : F₄ ≤ F₂ + (3 * (1 + e.2.length) + 4) := by
    have := hhi₄'
    unfold SLPMulW.alloc at this
    simpa only [SLP.length_gen] using this
  have g₄ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ u → r ≠ frontier → y₄.regs r = y.regs r :=
    fun r hr h₁ h₂ => (hout₄ r (lbank_ne _ · r hr)).trans (g₃ r hr h₁ h₂)
  have m₄ : ∀ c < F₂, y₄.mem c = y₂.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
  have p₄ : y₄.regs pperm = y.regs pperm := g₄ pperm (by simp) (by simp) (by simp)
  have q₄ : y₄.regs gp = y.regs gp := g₄ gp (by simp) (by simp) (by simp)
  wram_exec [r₄, hF₄, p₄, q₄]
  refine WP.name fun y₅ hy₅ => ?_
  have e₆ : y₅.regs bFr = F₄ := by subst hy₅; wram_simp
  have e₇ : y₅.regs bPa = y.regs gp := by subst hy₅; wram_simp
  have e₈ : y₅.regs bPb = y.regs pperm := by subst hy₅; wram_simp
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have g₅ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ u → r ≠ frontier → y₅.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFr := fun h => by subst h; simp at hr
    rw [← g₄ r hr h₁ h₂]
    subst hy₅
    wram_simp
  have u₅ : y₅.regs u = F₂ := by subst hy₅; wram_simp
  have m₅F : ∀ c < F, y₅.mem c = y.mem c := fun c hc => by
    rw [em₅, m₄ c (by omega), m₂ c hc]
  have hσ₅ : PermAt w y₅.mem (y₅.regs bPa) S[i] F₄ := by
    rw [e₇]
    exact (hgp.mono_mem m₅F).mono (by omega)
  have hτ₅ : PermAt w y₅.mem (y₅.regs bPb) (SLP.eval S e.2) F₄ := by
    rw [e₈]
    exact (hpperm.mono_mem m₅F).mono (by omega)
  wram_call (PermMul.exec (y₅.comap (lbank (M := M) (k := 12) (by norm_num))) (f := F₄)
      (σ := S[i]) (τ := SLP.eval S e.2) e₆ hσ₅ hτ₅
      (hfit.of_le (by rw [hNA]; unfold PermMul.alloc; omega)))
    renamed (lbank_injective _) with y₆ ⟨⟨hres₆, hP₆, hhi₆, hmem₆, -, -⟩, hout₆⟩
  have r₆ : y₆.regs bRes = F₄ := hres₆
  obtain ⟨F₆, hF₆⟩ : ∃ F', y₆.regs bFr = F' := ⟨_, rfl⟩
  have hP₆' : PermAt w y₆.mem F₄ (S[i] * SLP.eval S e.2) F₆ := by rw [← hF₆]; exact hP₆
  have hhi₆' : F₆ ≤ F₄ + PermMul.alloc N := by rw [← hF₆]; exact hhi₆
  have hlo₆ : F₄ < F₆ := by have := hP₆'.1; omega
  have g₆ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ u → r ≠ frontier → y₆.regs r = y.regs r :=
    fun r hr h₁ h₂ => (hout₆ r (lbank_ne _ · r hr)).trans (g₅ r hr h₁ h₂)
  have m₆ : ∀ c < F₄, y₆.mem c = y₄.mem c := fun c hc => by rw [hmem₆ c hc, em₅]
  have m₆F : ∀ c < F, y₆.mem c = y.mem c := fun c hc => by
    rw [m₆ c (by omega), m₄ c (by omega), m₂ c hc]
  have u₆ : y₆.regs u = F₂ := by
    rw [hout₆ u (lbank_ne _ · u (by simp)), u₅]
  have a₆ : y₆.regs arr = y.regs arr := g₆ arr (by simp) (by simp) (by simp)
  have yv₆ : y₆.regs yv = y.regs yv := g₆ yv (by simp) (by simp) (by simp)
  have l₆ : y₆.regs len = acc.length := (g₆ len (by simp) (by simp) (by simp)).trans hlen
  have o₆ : y₆.regs one = 1 := (g₆ one (by simp) (by simp) (by simp)).trans hone
  wram_exec [r₆, hF₆, a₆, yv₆, u₆]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  have e₉ : y₇.regs bFr = F₆ := by subst hy₇; wram_simp
  have e₁₀ : y₇.regs bPa = y.regs arr := by subst hy₇; wram_simp
  have e₁₁ : y₇.regs bA1 = y.regs yv := by subst hy₇; wram_simp
  have e₁₂ : y₇.regs bA2 = F₂ := by subst hy₇; wram_simp
  have e₁₃ : y₇.regs bA3 = F₄ := by subst hy₇; wram_simp
  have g₇ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ u → r ≠ v → r ≠ frontier →
      y₇.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bA1 := fun h => by subst h; simp at hr
    have n₃ : r ≠ bA2 := fun h => by subst h; simp at hr
    have n₄ : r ≠ bA3 := fun h => by subst h; simp at hr
    have n₅ : r ≠ bFr := fun h => by subst h; simp at hr
    rw [← g₆ r hr h₁ h₃]
    subst hy₇
    wram_simp
  have hcellA : y₇.mem (y.regs arr) = acc.length := by
    rw [em₇, m₆F _ (by omega), hal]
  wram_call (RecSnocW.exec (y₇.comap (lbank (M := M) (k := 16) (by norm_num))) (f := F₆)
      (nl := acc.length) e₉ (by show y₇.mem (y₇.regs bPa) = _; rw [e₁₀]; exact hcellA)
      (by show y₇.regs bPa + 1 + 3 * acc.length ≤ F₆; rw [e₁₀]; omega)
      (hfit.of_le (by rw [hNA]; unfold RecSnocW.alloc PermMul.alloc at *; omega)))
    renamed (lbank_injective _) with y₈ ⟨⟨hres₈, hfr₈, hlen₈, hcp₈, hc1, hc2, hc3, hmem₈, -, -⟩,
      hout₈⟩
  have r₈ : y₈.regs bRes = F₆ := hres₈
  have f₈ : y₈.regs bFr = F₆ + RecSnocW.alloc acc.length := hfr₈
  have hcp₈' : ∀ i' < 3 * acc.length, y₈.mem (F₆ + 1 + i') = y.mem (y.regs arr + 1 + i') := by
    intro i' hi'
    have h := hcp₈ i' hi'
    have e : y₇.regs (lbank (M := M) (k := 16) (by norm_num) RecSnocW.pa) = y.regs arr := e₁₀
    rw [e, em₇, m₆F _ (by omega)] at h
    exact h
  have hc1' : y₈.mem (F₆ + 1 + 3 * acc.length) = y.regs yv := hc1.trans e₁₁
  have hc2' : y₈.mem (F₆ + 2 + 3 * acc.length) = F₂ := hc2.trans e₁₂
  have hc3' : y₈.mem (F₆ + 3 + 3 * acc.length) = F₄ := hc3.trans e₁₃
  have g₈ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ u → r ≠ v → r ≠ frontier →
      y₈.regs r = y.regs r :=
    fun r hr h₁ h₂ h₃ => (hout₈ r (lbank_ne _ · r hr)).trans (g₇ r hr h₁ h₂ h₃)
  have l₈ : y₈.regs len = acc.length := (g₈ len (by simp) (by simp) (by simp) (by simp)).trans hlen
  have o₈ : y₈.regs one = 1 := (g₈ one (by simp) (by simp) (by simp) (by simp)).trans hone
  have m₈ : ∀ c < F₆, y₈.mem c = y₆.mem c := fun c hc => by rw [hmem₈ c hc, em₇]
  have hfl : Fits w (acc.length + 1) := hfit.of_le (by omega)
  have hmulP : SLP.eval S (SLP.mul (SLP.gen i) e.2) = S[i] * SLP.eval S e.2 := by
    rw [SLP.eval_mul, SLP.eval_gen, List.getD_eq_getElem _ _ hi]
  have hRA : RecSnocW.alloc acc.length = 3 * acc.length + 4 := rfl
  wram_exec [r₈, f₈, l₈, o₈]
  refine ⟨by unfold newTime SLPGenW.time; simp only [SLP.length_gen] at *; omega, ⟨?_, ?_, ?_⟩,
    by wram_simp, by wram_simp; omega, by wram_simp; rw [hNA]; unfold PermMul.alloc at *; omega,
    fun b hb => ?_, fun j hj h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · wram_simp
    rw [List.length_append, List.length_singleton, hRA]
    omega
  · wram_simp
    rw [List.length_append, List.length_singleton]
    exact hlen₈
  · intro k hk
    wram_simp
    rw [List.length_append, List.length_singleton] at hk
    by_cases hka : k < acc.length
    · rw [List.getElem_append_left hka]
      obtain ⟨h1, h2, h3⟩ := hlist.2.2 k hka
      have c1 : y₈.mem (F₆ + 1 + 3 * k) = y.mem (y.regs arr + 1 + 3 * k) :=
        hcp₈' (3 * k) (by omega)
      have c2 : y₈.mem (F₆ + 2 + 3 * k) = y.mem (y.regs arr + 2 + 3 * k) := by
        have h := hcp₈' (3 * k + 1) (by omega)
        rw [show F₆ + 1 + (3 * k + 1) = F₆ + 2 + 3 * k by omega,
          show y.regs arr + 1 + (3 * k + 1) = y.regs arr + 2 + 3 * k by omega] at h
        exact h
      have c3 : y₈.mem (F₆ + 3 + 3 * k) = y.mem (y.regs arr + 3 + 3 * k) := by
        have h := hcp₈' (3 * k + 2) (by omega)
        rw [show F₆ + 1 + (3 * k + 2) = F₆ + 3 + 3 * k by omega,
          show y.regs arr + 1 + (3 * k + 2) = y.regs arr + 3 + 3 * k by omega] at h
        exact h
      have m₈F : ∀ c < F, y₈.mem c = y.mem c := fun c hc => by
        rw [m₈ c (by omega), m₆F c hc]
      refine ⟨?_, ?_, ?_⟩
      · rw [c1]
        exact R.mono (R.mono_mem h1 m₈F) (by omega)
      · rw [c2]
        exact (h2.mono_mem m₈F).mono (by omega)
      · rw [c3]
        exact (h3.mono_mem m₈F).mono (by omega)
    · have hk' : k = acc.length := by omega
      subst hk'
      rw [List.getElem_concat_length rfl]
      have m₈F : ∀ c < F, y₈.mem c = y.mem c := fun c hc => by
        rw [m₈ c (by omega), m₆F c hc]
      refine ⟨?_, ?_, ?_⟩
      · rw [hc1']
        exact R.mono (R.mono_mem hyv m₈F) (by omega)
      · rw [hc2']
        exact (hP₄'.frame fun c hc₁ hc₂ => by rw [m₈ c (by omega), m₆ c hc₂]).mono (by omega)
      · rw [hc3', hmulP]
        have hP6 := hP₆'.1
        exact (hP₆'.frame fun c hc₁ hc₂ => m₈ c (by omega)).mono (by omega)
  · wram_simp
    rw [m₈ b (by omega), m₆F b hb]
  · wram_simp
    exact g₈ j hj h₁ h₂ h₄

/-! #### One task -/

/-- The instruction bound of one task, for results of at most `ℓ` entries, points of size `s`
and a context of size `cs`. -/
def taskTime (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s ℓ : ℕ) : ℕ :=
  Ca.time N s + (ℓ * (Ce.time N cs (s + s) + 19) + 2) + newTime N (2 * ℓ) ℓ + 20

/-- The cells kept per new entry: the point (within the bound of the action code) and the
cells of `newEntry`. -/
def entryAlloc (Ca : ActCode R act) (N s ℓ : ℕ) : ℕ := Ca.time N s + newAlloc N (2 * ℓ) ℓ

/-- The cells used above the initial frontier: the first entry (`N + 6`), at most `ℓ` entries,
and the scratch of one test. -/
def alloc (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s ℓ : ℕ) : ℕ :=
  N + 6 + ℓ * entryAlloc Ca N s ℓ + Ce.time N cs (s + s)

/-- `newTime` is monotone. -/
theorem newTime_mono {N lq lq' n n' : ℕ} (hq : lq ≤ lq') (hn : n ≤ n') :
    newTime N lq n ≤ newTime N lq' n' := by
  unfold newTime SLPMulW.time RecSnocW.time
  omega

/-- `newAlloc` is monotone. -/
theorem newAlloc_mono {N lq lq' n n' : ℕ} (hq : lq ≤ lq') (hn : n ≤ n') :
    newAlloc N lq n ≤ newAlloc N lq' n' := by
  unfold newAlloc SLPMulW.alloc RecSnocW.alloc
  omega

/-- **The state between two tasks**, for the input `x` (generators `S` at `pS`, the context at
`pc`, initial frontier `f`) and the list `acc` found so far: the preserved registers, memory below
`f`, and the array of records of `acc` at `arr` below the frontier. -/
structure Inv (Ca : ActCode R act) (Ce : EqvCode R RC rel) (w : ℕ) (x : Data (52 + bk Ca Ce))
    {N : ℕ} (S : List (Equiv.Perm (Fin N))) (f : ℕ) (acc : List (X N × SLP))
    (y : Data (52 + bk Ca Ce)) : Prop where
  r_pS : y.regs pS = x.regs pS
  r_px0 : y.regs px0 = x.regs px0
  r_pc : y.regs pc = x.regs pc
  r_nn : y.regs nn = N
  r_beta : y.regs beta = radix w
  r_half : y.regs half = w / 2
  r_ns : y.regs ns = S.length
  r_pS1 : y.regs pS1 = x.regs pS + 1
  r_len : y.regs len = acc.length
  r_zero : y.regs zero = 0
  r_one : y.regs one = 1
  mem : ∀ a < f, y.mem a = x.mem a
  fr : f ≤ y.regs frontier
  list : ActListAt R w y.mem (y.regs arr) S acc (y.regs frontier)

/-- **The invariant from preserved registers**: the registers of `Inv` other than `len` agree,
memory below `f` agrees, and the list is given. -/
theorem Inv.of_regs {Ca : ActCode R act} {Ce : EqvCode R RC rel} {w : ℕ}
    {x : Data (52 + bk Ca Ce)} {N : ℕ} {S : List (Equiv.Perm (Fin N))} {f : ℕ}
    {acc acc' : List (X N × SLP)} {y z : Data (52 + bk Ca Ce)} (hy : Inv Ca Ce w x S f acc y)
    (hr : ∀ j ∈ [pS, px0, pc, nn, beta, half, ns, pS1, zero, one], z.regs j = y.regs j)
    (hlen : z.regs len = acc'.length) (hm : ∀ a < f, z.mem a = y.mem a)
    (hfr : f ≤ z.regs frontier) (hl : ActListAt R w z.mem (z.regs arr) S acc' (z.regs frontier)) :
    Inv Ca Ce w x S f acc' z := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hr
  exact ⟨h1.trans hy.r_pS, h2.trans hy.r_px0, h3.trans hy.r_pc, h4.trans hy.r_nn,
    h5.trans hy.r_beta, h6.trans hy.r_half, h7.trans hy.r_ns, h8.trans hy.r_pS1, hlen,
    h9.trans hy.r_zero, h10.trans hy.r_one, fun a ha => (hm a ha).trans (hy.mem a ha), hfr, hl⟩

set_option maxHeartbeats 1000000 in
/-- **One task** (`actStep`). From the state between two tasks for `acc`, with the entry
`e = acc[ix]` loaded (`pt`, `pprog`, `pperm`), `i < |S|` in `si`, the result of the step no longer
than `ℓ`, and the frontier within its budget, the task computes `act S[i] e.1` (the action code),
compares it with the listed points (the test code), and appends it (with its program and
permutation) if no listed point is related to it, within `taskTime` instructions: the state for
`actStep act (rel c) S acc (e, i)`. Memory below the old frontier and the registers `start`, `ei`,
`pt`, `pprog`, `pperm`, `go` are unchanged. -/
theorem task_exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w)
    {x : Data (52 + bk Ca Ce)} {N f : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N} {s₀ ℓ : ℕ}
    (hS : PermListAt w x.mem (x.regs pS) S f) (hc : RC.At w x.mem (x.regs pc) c f)
    (hfit : Fits w (f + alloc Ca Ce N (RC.size c) s₀ ℓ))
    {acc : List (X N × SLP)} (y : Data (52 + bk Ca Ce)) (hy : Inv Ca Ce w x S f acc y)
    (hOK : ActOK R.size s₀ acc) {ix : ℕ} {e : X N × SLP} (hix : ix < acc.length)
    (he : acc[ix] = e) (hpt : R.At w y.mem (y.regs pt) e.1 (y.regs frontier))
    (hpprog : SLPAt y.mem (y.regs pprog) e.2 (y.regs frontier))
    (hpperm : PermAt w y.mem (y.regs pperm) (SLP.eval S e.2) (y.regs frontier))
    {i : ℕ} (hsi : y.regs si = i) (hi : i < S.length)
    (hlen' : (actStep act (rel c) S acc (e, i)).length ≤ ℓ)
    (hbud : y.regs frontier ≤ f + (N + 6) + (acc.length - 1) * entryAlloc Ca N s₀ ℓ) :
    ∃ z, ExecWithin w (taskBody Ca Ce) y z (taskTime Ca Ce N (RC.size c) s₀ ℓ) ∧
      Inv Ca Ce w x S f (actStep act (rel c) S acc (e, i)) z ∧ z.regs si = i + 1 ∧
      z.regs frontier ≤ f + (N + 6) +
        ((actStep act (rel c) S acc (e, i)).length - 1) * entryAlloc Ca N s₀ ℓ ∧
      y.regs frontier ≤ z.regs frontier ∧ (∀ b < y.regs frontier, z.mem b = y.mem b) ∧
      ∀ j ∈ [start, ei, pt, pprog, pperm, go], z.regs j = y.regs j := by
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hpt hpprog hpperm hbud ⊢
  have hlist := hy.list
  rw [hF] at hlist
  have hq := hlist.1
  have hfr := hy.fr
  rw [hF] at hfr
  have hlenacc : acc.length ≤ ℓ := by
    obtain ⟨l, hl⟩ := actStep_eq_append (act (N := N)) (rel c) S acc (e, i)
    rw [hl, List.length_append] at hlen'
    omega
  have he1 : R.size e.1 = s₀ := hOK.size e (by rw [← he]; exact List.getElem_mem hix)
  have he2 : e.2.length ≤ 2 * ℓ := by
    have := hOK.prog_le ix hix
    rw [he] at this
    omega
  have hrefs : SLPRefsLe e.2 e.2.length := hOK.refs e (by rw [← he]; exact List.getElem_mem hix)
  have hgetD : S.getD i 1 = S[i] := List.getD_eq_getElem _ _ hi
  set E := entryAlloc Ca N s₀ ℓ with hE
  set Ta := Ca.time N s₀ with hTa
  set Te := Ce.time N (RC.size c) (s₀ + s₀) with hTe
  have hAl : alloc Ca Ce N (RC.size c) s₀ ℓ = N + 6 + ℓ * E + Te := rfl
  have hEge : Ta ≤ E := Nat.le_add_right _ _
  have hlen1 : 1 ≤ acc.length := by omega
  have hKE : (acc.length - 1) * E + E ≤ ℓ * E := by
    have e1 : (acc.length - 1) * E + E = acc.length * E := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hlen1]
    rw [e1]
    exact Nat.mul_le_mul_right _ hlenacc
  have hFE : F + E + Te ≤ f + alloc Ca Ce N (RC.size c) s₀ ℓ := by rw [hAl]; omega
  have hfF : Fits w (F + E + Te) := hfit.of_le hFE
  -- the generator `S[i]`
  have hSf := hS.1
  have hσ : PermAt w y.mem (x.mem (x.regs pS + 1 + i)) S[i] F :=
    ((hS.2.2 i hi).mono_mem hy.mem).mono (by omega)
  have hym : y.mem (x.regs pS + 1 + i) = x.mem (x.regs pS + 1 + i) := hy.mem _ (by omega)
  have hfpi : Fits w (x.regs pS + 1 + i) := hfit.of_le (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := aroles Ca Ce
  unfold taskBody actCall
  wram_exec [hy.r_pS1, hsi, hym, hF, hy.r_nn, hy.r_beta, hy.r_half]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ gp → j ≠ saveF →
      y₁.regs j = y.regs j := by
    intro j hj h₁ h₂
    have n₁ := obank_ne (leA Ca Ce) Ca.pg j hj
    have n₂ := obank_ne (leA Ca Ce) Ca.px j hj
    have n₃ := obank_ne (leA Ca Ce) Ca.nn j hj
    have n₄ := obank_ne (leA Ca Ce) Ca.beta j hj
    have n₅ := obank_ne (leA Ca Ce) Ca.half j hj
    have n₆ := obank_ne (leA Ca Ce) Ca.frontier j hj
    subst hy₁
    wram_simp
  obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    Ca.exec_rename (obank_injective (leA Ca Ce)) y₁ (f := F) (σ := S[i]) (p := e.1) hw
      (by subst hy₁; wram_simp [a10, a13, a14, a4, a8, a12])
      (by subst hy₁; wram_simp [a15, a5, a9, a12, a14])
      (by subst hy₁; wram_simp [a3, a7, a11, a12])
      (by subst hy₁; wram_simp)
      (by
        have e₁ : y₁.regs aPg = x.mem (x.regs pS + 1 + i) := by
          subst hy₁; wram_simp [a1, a2, a3, a4, a5]
        rw [e₁, em₁]
        exact hσ)
      (by
        have e₁ : y₁.regs aPx = y.regs pt := by
          subst hy₁; wram_simp [a6, a7, a8, a9]
        rw [e₁, em₁]
        exact hpt)
      (by rw [he1]; exact hfF.of_le (by omega))
  rw [he1] at hhi₂
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ gp → j ≠ saveF →
      y₂.regs j = y.regs j :=
    fun j hj h₁ h₂ => (hframe₂ j fun k => obank_ne (leA Ca Ce) k j hj).trans (k₁ j hj h₁ h₂)
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₂.regs aFr = F' := ⟨_, rfl⟩
  have hp' : R.At w y₂.mem (y₂.regs aRes) (act S[i] e.1) F₁ := by rw [← hF₁]; exact hout₂
  have hlo₂' : F ≤ F₁ := by rw [← hF₁]; exact hlo₂
  have hhi₂' : F₁ ≤ F + Ta := by rw [← hF₁]; exact hhi₂
  have m₂ : ∀ b < F, y₂.mem b = y.mem b := fun b hb => by rw [hmem₂ b hb, em₁]
  have gp₂ : y₂.regs gp = x.mem (x.regs pS + 1 + i) := by
    rw [hframe₂ gp fun k => obank_ne (leA Ca Ce) k gp (by simp)]
    subst hy₁; wram_simp
  have sF₂ : y₂.regs saveF = F := by
    rw [hframe₂ saveF fun k => obank_ne (leA Ca Ce) k saveF (by simp)]
    subst hy₁; wram_simp
  have z₂zero : y₂.regs zero = 0 := (k₂ zero (by simp) (by simp) (by simp)).trans hy.r_zero
  wram_exec [hF₁, z₂zero]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have k₃ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ gp → j ≠ saveF → j ≠ yv →
      j ≠ frontier → j ≠ found → j ≠ kk → y₃.regs j = y.regs j := by
    intro j hj h₁ h₂ h₃ h₄ h₅ h₆
    rw [← k₂ j hj h₁ h₂]
    subst hy₃
    wram_simp
  have m₃ : ∀ b < F, y₃.mem b = y.mem b := fun b hb => by rw [em₃, m₂ b hb]
  have y₃F : y₃.regs frontier = F₁ := by subst hy₃; wram_simp
  have y₃yv : y₃.regs yv = y₂.regs aRes := by subst hy₃; wram_simp
  have y₃arr : y₃.regs arr = y.regs arr := k₃ arr (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)
  have hsizeacc : ∀ q ∈ acc, R.size q.1 = R.size (act S[i] e.1) := by
    intro q hq
    rw [Ca.size_act, he1]
    exact hOK.size q hq
  obtain ⟨z₄, hz₄, hfound₄, hmem₄, hreg₄⟩ := scan_exec Ca Ce hw (c := c) (S := S) (acc := acc)
    (a := act S[i] e.1) y₃ y₃F
    (by
      rw [k₃ pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hy.r_pc,
        em₃]
      exact RC.mono (RC.mono_mem hc fun b hb => by rw [m₂ b (by omega), hy.mem b hb])
        (by omega))
    (by rw [y₃yv, em₃]; exact hp')
    (by
      rw [y₃arr, em₃]
      exact (hlist.mono_mem m₂).mono hlo₂')
    (by rw [k₃ len (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)];
        exact hy.r_len)
    (by rw [k₃ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)];
        exact hy.r_nn)
    (by rw [k₃ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)];
        exact hy.r_beta)
    (by rw [k₃ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)];
        exact hy.r_half)
    (by rw [k₃ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)];
        exact hy.r_one)
    (by rw [k₃ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)];
        exact hy.r_zero)
    (by subst hy₃; wram_simp [z₂zero]) (by subst hy₃; wram_simp [z₂zero]) hsizeacc
    (by rw [Ca.size_act, he1]; exact hfF.of_le (by omega))
  rw [Ca.size_act, he1] at hz₄
  refine WP.of_execWithin hz₄ ?_
  have k₄ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ gp → j ≠ saveF → j ≠ yv →
      j ≠ frontier → j ≠ found → j ≠ kk → j ≠ ad → j ≠ t → z₄.regs j = y.regs j :=
    fun j hj h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => (hreg₄ j hj h₇ h₈ h₅ h₆).trans (k₃ j hj h₁ h₂ h₃ h₄ h₅ h₆)
  have m₄ : ∀ b < F₁, z₄.mem b = y₂.mem b := fun b hb => by rw [hmem₄ b hb, em₃]
  have z₄zero : z₄.regs zero = 0 := (k₄ zero (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)).trans hy.r_zero
  have z₄one : z₄.regs one = 1 := (k₄ one (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)).trans hy.r_one
  have z₄si : z₄.regs si = i := (k₄ si (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)).trans hsi
  have z₄sF : z₄.regs saveF = F := by
    rw [hreg₄ saveF (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₃; wram_simp [sF₂]
  have z₄F : z₄.regs frontier = F₁ := by
    rw [hreg₄ frontier (by simp) (by simp) (by simp) (by simp) (by simp), y₃F]
  have hfsi : Fits w (i + 1) := hfit.of_le (by omega)
  have hkeep : ∀ j ∈ [start, ei, pt, pprog, pperm, go], z₄.regs j = y.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact k₄ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)
  have hgen : ∀ j ∈ [pS, px0, pc, nn, beta, half, ns, pS1, zero, one], z₄.regs j = y.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact k₄ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp)
  have hTa1 : Ca.time N (R.size e.1) = Ta := by rw [he1]
  have hlenk : z₄.regs len = acc.length := (k₄ len (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)).trans hy.r_len
  have harr₄ : z₄.regs arr = y.regs arr := k₄ arr (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  have hm₄F : ∀ b < F, z₄.mem b = y.mem b := fun b hb => by rw [m₄ b (by omega), m₂ b hb]
  have hlist₄ : ActListAt R w z₄.mem (z₄.regs arr) S acc F₁ := by
    rw [harr₄]
    exact (hlist.mono_mem hm₄F).mono hlo₂'
  by_cases hany : (acc.any fun q => rel c (act S[i] e.1) q.1) = true
  · -- a related point is listed: the step keeps `acc`
    have hstep : actStep act (rel c) S acc (e, i) = acc := by
      unfold Algorithm.PairStabilizer.actStep
      simp only [hgetD]
      exact ite_eq_left hany
    rw [hany] at hfound₄
    simp only [Bool.toNat_true] at hfound₄
    rw [hstep]
    wram_exec [hfound₄, z₄zero, z₄sF, z₄si, z₄one]
    generalize hz₅ : (z₄.set frontier F).set si (i + 1) = z₅
    have k₅ : ∀ j : Fin (52 + bk Ca Ce), j ≠ frontier → j ≠ si → z₅.regs j = z₄.regs j := by
      intro j h₁ h₂
      rw [← hz₅]
      wram_simp
    have em₅ : z₅.mem = z₄.mem := by rw [← hz₅]; rfl
    have F₅ : z₅.regs frontier = F := by rw [← hz₅]; wram_simp
    have si₅ : z₅.regs si = i + 1 := by rw [← hz₅]; wram_simp
    refine ⟨?_, Inv.of_regs hy (fun j hj => ?_) ?_ (fun b hb => ?_) (by omega) ?_, si₅,
      by omega, by omega, fun b hb => ?_, fun j hj => ?_⟩
    · unfold taskTime
      have := newTime_mono (N := N) (Nat.zero_le (2 * ℓ)) (Nat.zero_le ℓ)
      have h3 := Nat.mul_le_mul_right (Ce.time N (RC.size c) (s₀ + s₀) + 19) hlenacc
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rw [k₅ j (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp) (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]
      exact hgen j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hj)
    · rw [k₅ len (by simp) (by simp)]
      exact hlenk
    · rw [em₅, hm₄F b (by omega)]
    · rw [F₅, k₅ arr (by simp) (by simp), em₅]
      rw [harr₄]
      exact hlist.mono_mem hm₄F
    · rw [em₅, hm₄F b hb]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rw [k₅ j (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]
      exact hkeep j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hj)
  · -- no related point: append
    have hany' : (acc.any fun q => rel c (act S[i] e.1) q.1) = false := by simpa using hany
    have hstep : actStep act (rel c) S acc (e, i) =
        acc ++ [(act S[i] e.1, SLP.mul (SLP.gen i) e.2)] := by
      unfold Algorithm.PairStabilizer.actStep
      simp only [hgetD]
      exact ite_eq_right (by rw [hany']; decide)
    rw [hany'] at hfound₄
    simp only [Bool.toNat_false] at hfound₄
    rw [hstep] at hlen' ⊢
    rw [List.length_append, List.length_singleton] at hlen'
    wram_exec [hfound₄, z₄zero]
    refine WP.name fun z₅ hz₅ => ?_
    subst z₅
    have hNA : newAlloc N e.2.length acc.length ≤ newAlloc N (2 * ℓ) ℓ :=
      newAlloc_mono he2 hlenacc
    have hNT : newTime N e.2.length acc.length ≤ newTime N (2 * ℓ) ℓ := newTime_mono he2 hlenacc
    have e1 : (acc.length - 1) * E + E = acc.length * E := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hlen1]
    have hEdef : E = Ta + newAlloc N (2 * ℓ) ℓ := rfl
    have hbud' : F₁ + newAlloc N e.2.length acc.length ≤ f + (N + 6) + acc.length * E := by
      omega
    have hKE' : acc.length * E ≤ (ℓ - 1) * E := Nat.mul_le_mul_right _ (by omega)
    have hlE : (ℓ - 1) * E ≤ ℓ * E := Nat.mul_le_mul_right _ (by omega)
    have gp₄ : z₄.regs gp = x.mem (x.regs pS + 1 + i) := by
      rw [hreg₄ gp (by simp) (by simp) (by simp) (by simp) (by simp)]
      subst hy₃; wram_simp [gp₂]
    have yv₄ : z₄.regs yv = y₂.regs aRes := by
      rw [hreg₄ yv (by simp) (by simp) (by simp) (by simp) (by simp), y₃yv]
    have pp₄ : z₄.regs pprog = y.regs pprog := k₄ pprog (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp)
    have pm₄ : z₄.regs pperm = y.regs pperm := k₄ pperm (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨z₆, hz₆, hlist₆, hlen₆, hlo₆, hhi₆, hmem₆, hreg₆⟩ :=
      newEntry_exec (R := R) z₄ (N := N) (F := F₁) (i := i) (S := S) (acc := acc) (e := e)
        (p' := act S[i] e.1) z₄F z₄si hi
        (by rw [gp₄]; exact (hσ.mono_mem hm₄F).mono hlo₂')
        (by rw [pp₄]; exact (hpprog.mono_mem hm₄F).mono hlo₂') hrefs
        (by rw [pm₄]; exact (hpperm.mono_mem hm₄F).mono hlo₂')
        (by rw [yv₄]; exact R.mono_mem hp' m₄) hlist₄ hlenk z₄one
        (hfit.of_le (by rw [hAl]; omega))
    refine WP.of_execWithin hz₆ ?_
    have si₆ : z₆.regs si = i := (hreg₆ si (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans z₄si
    have one₆ : z₆.regs one = 1 := (hreg₆ one (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans z₄one
    wram_exec [si₆, one₆]
    generalize hz₇ : z₆.set si (i + 1) = z₇
    have k₇ : ∀ j : Fin (52 + bk Ca Ce), j ≠ si → z₇.regs j = z₆.regs j := by
      intro j h₁
      rw [← hz₇]
      wram_simp
    have em₇ : z₇.mem = z₆.mem := by rw [← hz₇]; rfl
    have si₇ : z₇.regs si = i + 1 := by rw [← hz₇]; wram_simp
    have hm₇F : ∀ b < F, z₇.mem b = y.mem b := fun b hb => by
      rw [em₇, hmem₆ b (by omega), hm₄F b hb]
    refine ⟨?_, Inv.of_regs hy (fun j hj => ?_) ?_ (fun b hb => ?_) ?_ ?_, si₇,
      ?_, ?_, hm₇F, fun j hj => ?_⟩
    · unfold taskTime
      have h3 := Nat.mul_le_mul_right (Ce.time N (RC.size c) (s₀ + s₀) + 19) hlenacc
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      have hne : j ≠ si := by
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have h20 : 20 ≤ j.val := by
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [k₇ j hne, hreg₆ j h20 (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> simp) (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> simp) (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp) (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]
      exact hgen j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hj)
    · rw [k₇ len (by simp), hlen₆, List.length_append, List.length_singleton]
    · rw [hm₇F b (by omega)]
    · rw [k₇ frontier (by simp)]
      omega
    · rw [k₇ frontier (by simp), k₇ arr (by simp), em₇]
      exact hlist₆
    · rw [k₇ frontier (by simp), List.length_append, List.length_singleton, Nat.add_sub_cancel]
      omega
    · rw [k₇ frontier (by simp)]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      have hne : j ≠ si := by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [k₇ j hne, hreg₆ j (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]
      exact hkeep j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hj)

/-! #### One entry -/

/-- The instruction bound of one entry: its `|S|` tasks. -/
def entryTime (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns cs s ℓ : ℕ) : ℕ :=
  ns * (taskTime Ca Ce N cs s ℓ + 2) + 13

set_option maxHeartbeats 1000000 in
/-- **One entry.** From the state for `actAfter … L ix` (the round list `L`, `ix < |L|` in `ei`),
with the result of the round no longer than `ℓ` and the frontier within its budget, the entry
loads the record of `L[ix]` and runs its `|S|` tasks, within `entryTime` instructions: the state
for `actAfter … L (ix + 1)`, with `ei = ix + 1`. The registers `start`, `go` are unchanged. -/
theorem entry_exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w)
    {x : Data (52 + bk Ca Ce)} {N f : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N} {s₀ ℓ : ℕ}
    (hS : PermListAt w x.mem (x.regs pS) S f) (hc : RC.At w x.mem (x.regs pc) c f)
    (hfit : Fits w (f + alloc Ca Ce N (RC.size c) s₀ ℓ))
    {L : List (X N × SLP)} (hLℓ : (actRound act (rel c) S L).length ≤ ℓ) {ix : ℕ}
    (hix : ix < L.length) (y : Data (52 + bk Ca Ce))
    (hy : Inv Ca Ce w x S f (actAfter act (rel c) S L ix) y)
    (hOK : ActOK R.size s₀ (actAfter act (rel c) S L ix)) (hei : y.regs ei = ix)
    (hbud : y.regs frontier ≤ f + (N + 6) +
      ((actAfter act (rel c) S L ix).length - 1) * entryAlloc Ca N s₀ ℓ) :
    ∃ z, ExecWithin w (entryBody Ca Ce) y z (entryTime Ca Ce N S.length (RC.size c) s₀ ℓ) ∧
      Inv Ca Ce w x S f (actAfter act (rel c) S L (ix + 1)) z ∧
      ActOK R.size s₀ (actAfter act (rel c) S L (ix + 1)) ∧ z.regs ei = ix + 1 ∧
      z.regs frontier ≤ f + (N + 6) +
        ((actAfter act (rel c) S L (ix + 1)).length - 1) * entryAlloc Ca N s₀ ℓ ∧
      z.regs start = y.regs start ∧ z.regs go = y.regs go := by
  set acc₀ := actAfter act (rel c) S L ix with hacc₀
  have hpre0 : L <+: acc₀ := by
    have := actAfter_isPrefix (act := act (N := N)) (r := rel c) (S := S) L (Nat.zero_le ix)
    rwa [actAfter_zero] at this
  have hix₀ : ix < acc₀.length := lt_of_lt_of_le hix hpre0.length_le
  have hLe : acc₀[ix] = L[ix] := (hpre0.getElem hix).symm
  obtain ⟨F₀, hF₀⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  have hlist := hy.list
  rw [hF₀] at hlist
  have hq := hlist.1
  obtain ⟨hp1, hp2, hp3⟩ := hlist.2.2 ix hix₀
  rw [hLe] at hp1 hp2 hp3
  have hacc₀ℓ : acc₀.length ≤ ℓ := by
    have h1 := actAfter_isPrefix (act := act (N := N)) (r := rel c) (S := S) L hix.le
    rw [actAfter_length] at h1
    exact h1.length_le.trans hLℓ
  have hfq : Fits w F₀ := hfit.of_le (by
    have h2 := Nat.mul_le_mul_right (entryAlloc Ca N s₀ ℓ)
      (show acc₀.length - 1 ≤ ℓ by omega)
    unfold alloc
    rw [hF₀] at hbud
    omega)
  have hfF : Fits w (y.regs arr + 1 + 3 * acc₀.length) := hfq.of_le hq
  have f1 : Fits w (ix + ix) := hfF.of_le (by omega)
  have f2 : Fits w (ix + ix + ix) := hfF.of_le (by omega)
  have f3 : Fits w (y.regs arr + (ix + ix + ix)) := hfF.of_le (by omega)
  have f4 : Fits w (y.regs arr + (ix + ix + ix) + 1) := hfF.of_le (by omega)
  have f5 : Fits w (y.regs arr + (ix + ix + ix) + 1 + 1) := hfF.of_le (by omega)
  have f6 : Fits w (y.regs arr + (ix + ix + ix) + 1 + 1 + 1) := hfF.of_le (by omega)
  have hfix : Fits w (ix + 1) := hfF.of_le (by omega)
  have e1 : y.regs arr + (ix + ix + ix) + 1 = y.regs arr + 1 + 3 * ix := by omega
  have e2 : y.regs arr + 1 + 3 * ix + 1 = y.regs arr + 2 + 3 * ix := by omega
  have e3 : y.regs arr + 2 + 3 * ix + 1 = y.regs arr + 3 + 3 * ix := by omega
  have f7 : Fits w (y.regs arr + 1 + 3 * ix + 1) := hfF.of_le (by omega)
  have f8 : Fits w (y.regs arr + 2 + 3 * ix + 1) := hfF.of_le (by omega)
  unfold entryBody
  wram_exec [hei, hy.r_one, hy.r_zero, e1, e2, e3]
  refine WP.name fun y₀ hy₀ => ?_
  have em₀ : y₀.mem = y.mem := by subst hy₀; rfl
  have k₀ : ∀ j : Fin (52 + bk Ca Ce), j ≠ ad → j ≠ pt → j ≠ pprog → j ≠ pperm → j ≠ si →
      y₀.regs j = y.regs j := by
    intro j h₁ h₂ h₃ h₄ h₅
    subst hy₀
    wram_simp
  have hy₀F : y₀.regs frontier = F₀ := (k₀ frontier (by simp) (by simp) (by simp) (by simp)
    (by simp)).trans hF₀
  have hy₀' : Inv Ca Ce w x S f acc₀ y₀ :=
    Inv.of_regs hy (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact k₀ _ (by simp) (by simp) (by simp) (by simp) (by simp))
      (by rw [k₀ len (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hy.r_len)
      (fun a ha => by rw [em₀]) (by rw [hy₀F, ← hF₀]; exact hy.fr)
      (by rw [hy₀F, k₀ arr (by simp) (by simp) (by simp) (by simp) (by simp), em₀, ← hF₀];
          exact hy.list)
  have pt₀ : R.At w y₀.mem (y₀.regs pt) L[ix].1 F₀ := by
    have e : y₀.regs pt = y.mem (y.regs arr + 1 + 3 * ix) := by subst hy₀; wram_simp
    rw [e, em₀]; exact hp1
  have pp₀ : SLPAt y₀.mem (y₀.regs pprog) L[ix].2 F₀ := by
    have e : y₀.regs pprog = y.mem (y.regs arr + 2 + 3 * ix) := by subst hy₀; wram_simp
    rw [e, em₀]; exact hp2
  have pm₀ : PermAt w y₀.mem (y₀.regs pperm) (SLP.eval S L[ix].2) F₀ := by
    have e : y₀.regs pperm = y.mem (y.regs arr + 3 + 3 * ix) := by subst hy₀; wram_simp
    rw [e, em₀]; exact hp3
  have si₀ : y₀.regs si = 0 := by subst hy₀; wram_simp [hy.r_zero]
  -- the tasks of the entry
  let G : ℕ → Data (52 + bk Ca Ce) → Prop := fun i z =>
    Inv Ca Ce w x S f (actAfterGen act (rel c) S acc₀ L[ix] i) z ∧
      ActOK R.size s₀ (actAfterGen act (rel c) S acc₀ L[ix] i) ∧
      z.regs frontier ≤ f + (N + 6) +
        ((actAfterGen act (rel c) S acc₀ L[ix] i).length - 1) * entryAlloc Ca N s₀ ℓ ∧
      F₀ ≤ z.regs frontier ∧ (∀ b < F₀, z.mem b = y₀.mem b) ∧
      ∀ j ∈ [start, ei, pt, pprog, pperm, go], z.regs j = y₀.regs j
  have hG0 : G (y₀.regs si) y₀ := by
    rw [si₀]
    refine ⟨hy₀', hOK, by rw [hy₀F]; exact hF₀ ▸ hbud, by rw [hy₀F], fun b _ => rfl,
      fun j _ => rfl⟩
  have hbody : ∀ z, G (z.regs si) z → z.regs si < S.length →
      ∃ z', ExecWithin w (taskBody Ca Ce) z z' (taskTime Ca Ce N (RC.size c) s₀ ℓ) ∧
        G (z.regs si + 1) z' ∧ z'.regs si = z.regs si + 1 := by
    intro z hz hlt
    obtain ⟨i, hi⟩ : ∃ i, z.regs si = i := ⟨_, rfl⟩
    rw [hi] at hz hlt ⊢
    obtain ⟨hzI, hzOK, hzbud, hzF, hzm, hzk⟩ := hz
    have hpre : L <+: actAfterGen act (rel c) S acc₀ L[ix] i := isPrefix_actAfterGen L ix L[ix] i
    have hixa : ix < (actAfterGen act (rel c) S acc₀ L[ix] i).length :=
      lt_of_lt_of_le hix hpre.length_le
    have hea : (actAfterGen act (rel c) S acc₀ L[ix] i)[ix] = L[ix] :=
      (hpre.getElem hix).symm
    have hzreg : ∀ j ∈ [start, ei, pt, pprog, pperm, go], z.regs j = y₀.regs j := hzk
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hzreg
    obtain ⟨-, -, zpt, zpp, zpm, -⟩ := hzreg
    have hstepEq : actStep act (rel c) S (actAfterGen act (rel c) S acc₀ L[ix] i) (L[ix], i) =
        actAfterGen act (rel c) S acc₀ L[ix] (i + 1) := (actAfterGen_succ _ _ _).symm
    have hlen' : (actStep act (rel c) S (actAfterGen act (rel c) S acc₀ L[ix] i)
        (L[ix], i)).length ≤ ℓ := by
      rw [hstepEq]
      exact ((actAfterGen_isPrefix_actRound L hix (by omega)).length_le).trans hLℓ
    obtain ⟨z', hz', hI', hsi', hbud', hFz, hmz, hkz⟩ :=
      task_exec Ca Ce hw hS hc hfit z hzI hzOK hixa hea
        (by rw [zpt]; exact R.mono (R.mono_mem pt₀ hzm) hzF)
        (by rw [zpp]; exact (pp₀.mono_mem hzm).mono hzF)
        (by rw [zpm]; exact (pm₀.mono_mem hzm).mono hzF) hi hlt hlen' hzbud
    rw [hstepEq] at hI' hbud'
    refine ⟨z', hz', ⟨hI', ?_, hbud', hzF.trans hFz, fun b hb => by
      rw [hmz b (by omega), hzm b hb], fun j hj => by rw [hkz j hj, hzk j hj]⟩, hsi'⟩
    rw [← hstepEq]
    exact hzOK.actStep (fun g p => Ca.size_act g p) hixa hea.symm
  obtain ⟨z, hz, hGz, -⟩ := ExecWithin.loop_count (index := si) (limit := ns)
    (body := taskBody Ca Ce) (N := S.length) (T := taskTime Ca Ce N (RC.size c) s₀ ℓ) G
    (fun z hz => hz.1.r_ns) hbody (by rw [si₀]; exact Nat.zero_le _) hG0
  rw [si₀, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  have hfin : actAfterGen act (rel c) S acc₀ L[ix] S.length =
      actAfter act (rel c) S L (ix + 1) := (actAfter_succ L hix).symm
  obtain ⟨hzI, hzOK, hzbud, -, -, hzk⟩ := hGz
  rw [hfin] at hzI hzOK hzbud
  have hzreg : ∀ j ∈ [start, ei, pt, pprog, pperm, go], z.regs j = y₀.regs j := hzk
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hzreg
  obtain ⟨zst, zei, -, -, -, zgo⟩ := hzreg
  have zei' : z.regs ei = ix := by
    rw [zei, k₀ ei (by simp) (by simp) (by simp) (by simp) (by simp), hei]
  have zone : z.regs one = 1 := hzI.r_one
  wram_exec [zei', zone]
  generalize hz' : z.set ei (ix + 1) = z'
  have k' : ∀ j : Fin (52 + bk Ca Ce), j ≠ ei → z'.regs j = z.regs j := by
    intro j h₁
    rw [← hz']
    wram_simp
  have em' : z'.mem = z.mem := by rw [← hz']; rfl
  refine ⟨by unfold entryTime; omega, Inv.of_regs hzI (fun j hj => ?_)
    (by rw [k' len (by simp)]; exact hzI.r_len) (fun a ha => by rw [em'])
    (by rw [k' frontier (by simp)]; exact hzI.fr)
    (by rw [k' frontier (by simp), k' arr (by simp), em']; exact hzI.list), hzOK,
    by rw [← hz']; wram_simp, by rw [k' frontier (by simp)]; exact hzbud,
    by rw [k' start (by simp), zst, k₀ start (by simp) (by simp) (by simp) (by simp) (by simp)],
    by rw [k' go (by simp), zgo, k₀ go (by simp) (by simp) (by simp) (by simp) (by simp)]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact k' _ (by simp)


/-! #### One round -/

/-- The instruction bound of one round: at most `ℓ` entries. -/
def roundTime (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns cs s ℓ : ℕ) : ℕ :=
  ℓ * (entryTime Ca Ce N ns cs s ℓ + 2) + 7

set_option maxHeartbeats 1000000 in
/-- **One round** (`actRound`). From the state for the list `L`, with the result of the round no
longer than `ℓ` and the frontier within its budget, the round processes the entries of `L` within
`roundTime` instructions: the state for `actRound … L`, and `go = 0` iff the round added nothing. -/
theorem round_exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w)
    {x : Data (52 + bk Ca Ce)} {N f : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N} {s₀ ℓ : ℕ}
    (hS : PermListAt w x.mem (x.regs pS) S f) (hc : RC.At w x.mem (x.regs pc) c f)
    (hfit : Fits w (f + alloc Ca Ce N (RC.size c) s₀ ℓ))
    {L : List (X N × SLP)} (hLℓ : (actRound act (rel c) S L).length ≤ ℓ)
    (y : Data (52 + bk Ca Ce)) (hy : Inv Ca Ce w x S f L y) (hOK : ActOK R.size s₀ L)
    (hbud : y.regs frontier ≤ f + (N + 6) + (L.length - 1) * entryAlloc Ca N s₀ ℓ) :
    ∃ z, ExecWithin w (roundBody Ca Ce) y z (roundTime Ca Ce N S.length (RC.size c) s₀ ℓ) ∧
      Inv Ca Ce w x S f (actRound act (rel c) S L) z ∧
      ActOK R.size s₀ (actRound act (rel c) S L) ∧
      z.regs frontier ≤ f + (N + 6) +
        ((actRound act (rel c) S L).length - 1) * entryAlloc Ca N s₀ ℓ ∧
      z.regs go = if (actRound act (rel c) S L).length = L.length then 0 else 1 := by
  have hLlen : L.length ≤ ℓ := (length_le_length_actRound L).trans hLℓ
  unfold roundBody
  wram_exec [hy.r_len, hy.r_zero]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : ∀ j : Fin (52 + bk Ca Ce), j ≠ start → j ≠ ei → y₁.regs j = y.regs j := by
    intro j h₁ h₂
    subst hy₁
    wram_simp
  have st₁ : y₁.regs start = L.length := by subst hy₁; wram_simp [hy.r_len]
  have ei₁ : y₁.regs ei = 0 := by subst hy₁; wram_simp [hy.r_zero]
  have hy₁' : Inv Ca Ce w x S f (actAfter act (rel c) S L 0) y₁ := by
    rw [actAfter_zero]
    exact Inv.of_regs hy (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact k₁ _ (by simp) (by simp))
      (by rw [k₁ len (by simp) (by simp)]; exact hy.r_len) (fun a ha => by rw [em₁])
      (by rw [k₁ frontier (by simp) (by simp)]; exact hy.fr)
      (by rw [k₁ frontier (by simp) (by simp), k₁ arr (by simp) (by simp), em₁]; exact hy.list)
  let P : ℕ → Data (52 + bk Ca Ce) → Prop := fun ix z =>
    Inv Ca Ce w x S f (actAfter act (rel c) S L ix) z ∧
      ActOK R.size s₀ (actAfter act (rel c) S L ix) ∧
      z.regs frontier ≤ f + (N + 6) +
        ((actAfter act (rel c) S L ix).length - 1) * entryAlloc Ca N s₀ ℓ ∧
      z.regs start = L.length ∧ z.regs go = y.regs go
  have hP0 : P (y₁.regs ei) y₁ := by
    rw [ei₁]
    refine ⟨hy₁', by rw [actAfter_zero]; exact hOK, ?_, st₁, k₁ go (by simp) (by simp)⟩
    rw [actAfter_zero, k₁ frontier (by simp) (by simp)]
    exact hbud
  obtain ⟨z, hz, ⟨hzI, hzOK, hzbud, hzst, hzgo⟩, -⟩ := ExecWithin.loop_count (index := ei)
    (limit := start) (body := entryBody Ca Ce) (N := L.length)
    (T := entryTime Ca Ce N S.length (RC.size c) s₀ ℓ) P (fun z hz => hz.2.2.2.1)
    (fun z hz hlt => by
      obtain ⟨hzI, hzOK, hzbud, hzst, hzgo⟩ := hz
      obtain ⟨z', hz', hI', hOK', hei', hbud', hst', hgo'⟩ :=
        entry_exec Ca Ce hw hS hc hfit hLℓ hlt z hzI hzOK rfl hzbud
      exact ⟨z', hz', ⟨hI', hOK', hbud', hst'.trans hzst, hgo'.trans hzgo⟩, hei'⟩)
    (by rw [ei₁]; exact Nat.zero_le _) hP0
  rw [ei₁, Nat.sub_zero] at hz
  rw [actAfter_length] at hzI hzOK hzbud
  refine WP.of_execWithin hz ?_
  have hmulL := Nat.mul_le_mul_right (entryTime Ca Ce N S.length (RC.size c) s₀ ℓ + 2) hLlen
  have hzlen : z.regs len = (actRound act (rel c) S L).length := hzI.r_len
  have hzzero : z.regs zero = 0 := hzI.r_zero
  have hzone : z.regs one = 1 := hzI.r_one
  by_cases heq : (actRound act (rel c) S L).length = L.length
  · wram_exec [hzlen, hzst, heq, hzzero]
    generalize hz' : z.set go 0 = z'
    have k' : ∀ j : Fin (52 + bk Ca Ce), j ≠ go → z'.regs j = z.regs j := by
      intro j h₁; rw [← hz']; wram_simp
    have em' : z'.mem = z.mem := by rw [← hz']; rfl
    refine ⟨by unfold roundTime; omega,
      Inv.of_regs hzI (fun j hj => ?_) (by rw [k' len (by simp)]; exact hzlen)
        (fun a ha => by rw [em']) (by rw [k' frontier (by simp)]; exact hzI.fr)
        (by rw [k' frontier (by simp), k' arr (by simp), em']; exact hzI.list), hzOK,
      by rw [k' frontier (by simp)]; exact hzbud, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact k' _ (by simp)
    · rw [← hz', ite_eq_left heq]
      wram_simp
  · wram_exec [hzlen, hzst, hzone, heq]
    generalize hz' : z.set go 1 = z'
    have k' : ∀ j : Fin (52 + bk Ca Ce), j ≠ go → z'.regs j = z.regs j := by
      intro j h₁; rw [← hz']; wram_simp
    have em' : z'.mem = z.mem := by rw [← hz']; rfl
    refine ⟨by unfold roundTime; omega,
      Inv.of_regs hzI (fun j hj => ?_) (by rw [k' len (by simp)]; exact hzlen)
        (fun a ha => by rw [em']) (by rw [k' frontier (by simp)]; exact hzI.fr)
        (by rw [k' frontier (by simp), k' arr (by simp), em']; exact hzI.list), hzOK,
      by rw [k' frontier (by simp)]; exact hzbud, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact k' _ (by simp)
    · rw [← hz', ite_eq_right heq]
      wram_simp

/-! #### The start -/

/-- The instruction bound of the start. -/
def initTime (N : ℕ) : ℕ := PermOne.time N + 22

/-- **The start.** With the generators `S` at `pS` and the start point `x₀` at `px0` below the
frontier `f`, `init` writes the first entry `(x₀, [])` (the identity, the empty program, the array
of one record) within `PermOne.time N + 22` instructions; the frontier ends at `f + N + 6`, and
`go = 1`. -/
theorem init_exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ}
    (x : Data (52 + bk Ca Ce)) {N f : ℕ} {S : List (Equiv.Perm (Fin N))} {x₀ : X N}
    (hf : x.regs frontier = f) (hn : x.regs nn = N) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hx₀ : R.At w x.mem (x.regs px0) x₀ f) (hfit : Fits w (f + N + 6)) :
    ∃ y, ExecWithin w (init (M := bk Ca Ce)) x y (initTime N) ∧
      Inv Ca Ce w x S f [(x₀, [])] y ∧ y.regs frontier = f + N + 6 ∧ y.regs go = 1 := by
  have hSf := hS.1
  have hSlen := hS.2.1
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfpS : Fits w (x.regs pS + 1) := hfit.of_le (by omega)
  unfold init
  wram_exec [hn, hf, hSlen]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs bFr = f := by subst hx₁; wram_simp [hf]
  have e₂ : x₁.regs bGi = N := by subst hx₁; wram_simp [hn]
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ r : Fin (52 + bk Ca Ce), 20 ≤ r.val → r ≠ zero → r ≠ one → r ≠ ns → r ≠ pS1 →
      x₁.regs r = x.regs r := by
    intro r hr h₁ h₂ h₃ h₄
    have n₁ : r ≠ bGi := fun h => by subst h; simp at hr
    have n₂ : r ≠ bFr := fun h => by subst h; simp at hr
    subst hx₁
    wram_simp
  wram_call (PermOne.exec (x₁.comap (lbank (M := bk Ca Ce) (k := 12) (by norm_num))) (N := N)
      (f := f) e₁ e₂ (hfit.of_le (by unfold PermOne.alloc; omega)))
    renamed (lbank_injective _) with y₁ ⟨⟨hres₁, hP₁, hhi₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs bRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs bFr = F' := ⟨_, rfl⟩
  have hP₁' : PermAt w y₁.mem f (1 : Equiv.Perm (Fin N)) F₁ := by rw [← hF₁]; exact hP₁
  have hhi₁' : F₁ ≤ f + (N + 1) := by rw [← hF₁]; exact hhi₁
  have hF₁e : F₁ = f + N + 1 := by have := hP₁'.1; omega
  rw [hF₁e] at hF₁ hP₁'
  have k₁ : ∀ r : Fin (52 + bk Ca Ce), 20 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (lbank_ne _ · r hr)
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by simp)]; subst hx₁; wram_simp
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp)]; subst hx₁; wram_simp
  have y₁px0 : y₁.regs px0 = x.regs px0 := by
    rw [k₁ px0 (by simp), g₁ px0 (by simp) (by simp) (by simp) (by simp) (by simp)]
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have f2 : Fits w (f + N + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w (f + N + 1 + 1 + 1) := hfit.of_le (by omega)
  have f4 : Fits w (f + N + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f5 : Fits w (f + N + 1 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have x₁ns : x₁.regs ns = S.length := by subst hx₁; wram_simp
  have x₁pS1 : x₁.regs pS1 = x.regs pS + 1 := by subst hx₁; wram_simp
  have hk : ∀ r : Fin (52 + bk Ca Ce), 20 ≤ r.val → r ≠ zero → r ≠ one → r ≠ ns → r ≠ pS1 →
      y₁.regs r = x.regs r := fun r hr h₁ h₂ h₃ h₄ => (k₁ r hr).trans (g₁ r hr h₁ h₂ h₃ h₄)
  have hm₁' : ∀ a < f + N + 1, y₁.mem a = y₁.mem a := fun _ _ => rfl
  wram_exec [hres₁', hF₁, y₁zero, y₁one, y₁px0]
  refine ⟨by unfold initTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_,
    ?_, ⟨?_, ?_, fun k hk' => ?_⟩⟩, by wram_simp, by wram_simp⟩
  · wram_simp; exact hk pS (by simp) (by simp) (by simp) (by simp) (by simp)
  · wram_simp; exact y₁px0
  · wram_simp; exact hk pc (by simp) (by simp) (by simp) (by simp) (by simp)
  · wram_simp; rw [hk nn (by simp) (by simp) (by simp) (by simp) (by simp), hn]
  · wram_simp; rw [hk beta (by simp) (by simp) (by simp) (by simp) (by simp), hbeta]
  · wram_simp; rw [hk half (by simp) (by simp) (by simp) (by simp) (by simp), hhalf]
  · wram_simp; rw [k₁ ns (by simp), x₁ns]
  · wram_simp; rw [k₁ pS1 (by simp), x₁pS1]
  · wram_simp; rfl
  · wram_simp; exact y₁zero
  · wram_simp; exact y₁one
  · wram_simp; exact hm₁ a ha
  · wram_simp; omega
  · wram_simp; simp only [List.length_singleton]; omega
  · wram_simp; rfl
  · simp only [List.length_singleton, Nat.lt_one_iff] at hk'
    subst hk'
    simp only [List.getElem_singleton]
    refine ⟨?_, ⟨?_, ?_, fun c hc => ?_⟩, ?_⟩
    · wram_simp
      exact R.mono (R.mono_mem hx₀ fun a ha => by
        simp (disch := omega) only [Function.update_of_ne]; exact hm₁ a ha) (by omega)
    · wram_simp; rfl
    · wram_simp
      simp only [slpWords_nil, List.length_nil]
      omega
    · simp [slpWords_nil] at hc
    · wram_simp
      simp only [SLP.eval_nil]
      exact (hP₁'.frame fun c hc₁ hc₂ => by
        simp (disch := omega) only [Function.update_of_ne]).mono (by omega)


/-! #### The search -/

/-- The instruction bound of the search, for a result of `ℓ` entries, `ns` generators, points of
size `s` and a context of size `cs`. -/
def time (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns cs s ℓ : ℕ) : ℕ :=
  initTime N + (ℓ * (roundTime Ca Ce N ns cs s ℓ + 2) + 2) + 1

set_option maxHeartbeats 1000000 in
/-- **The orbit search on the word RAM** (refines `actOrbit`). With the word size `w ≥ 2`,
`radix w` in `beta`, `w / 2` in `half`, the generators `S` at `pS` (`PermListAt`), the start point
`x₀` at `px0` and the context `c` of the test at `pc` below the frontier `f`, `N` in `nn`, and
the fuel never used up (`hfuel`; it holds under the hypotheses of the orbit algorithm,
`actProductive_lt_of_card`), the program writes the orbit list `actOrbit act (rel c) S x₀ fuel`
(`ActListAt`: points, programs over `S`, and their values) at the address in `res`, within
`time … ℓ` instructions for `ℓ` the length of the orbit list, calling the action code once and the
test code at most `ℓ` times per task, and at most `ℓ² |S|` tasks per round, at most `ℓ` rounds.
The frontier ends in `[f, f + alloc … ℓ]`; memory below `f` and the input registers are
unchanged. -/
theorem exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (52 + bk Ca Ce)) {N f : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N} {x₀ : X N}
    {fuel : ℕ} (hf : x.regs frontier = f) (hn : x.regs nn = N) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hx₀ : R.At w x.mem (x.regs px0) x₀ f) (hc : RC.At w x.mem (x.regs pc) c f)
    (hfuel : ∀ j, ActProductive act (rel c) S [(x₀, [])] j → j < fuel)
    (hfit : Fits w (f + alloc Ca Ce N (RC.size c) (R.size x₀)
      (actOrbit act (rel c) S x₀ fuel).length)) :
    ∃ y, ExecWithin w (program Ca Ce) x y (time Ca Ce N S.length (RC.size c) (R.size x₀)
        (actOrbit act (rel c) S x₀ fuel).length) ∧
      ActListAt R w y.mem (y.regs res) S (actOrbit act (rel c) S x₀ fuel) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc Ca Ce N (RC.size c) (R.size x₀)
        (actOrbit act (rel c) S x₀ fuel).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs px0 = x.regs px0 ∧
      y.regs pc = x.regs pc ∧ y.regs nn = N ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  set ℓ := (actOrbit act (rel c) S x₀ fuel).length with hℓ
  have hℓI : (actIter act (rel c) S fuel [(x₀, [])]).length = ℓ := rfl
  set E := entryAlloc Ca N (R.size x₀) ℓ with hE
  have hℓ1 : 1 ≤ ℓ := by
    obtain ⟨l, hl⟩ := actOrbit_eq_cons (act (N := N)) (rel c) S x₀ fuel
    rw [hℓ, hl, List.length_cons]
    omega
  have hAl : alloc Ca Ce N (RC.size c) (R.size x₀) ℓ =
      N + 6 + ℓ * E + Ce.time N (RC.size c) (R.size x₀ + R.size x₀) := rfl
  have hfit0 : Fits w (f + N + 6) := hfit.of_le (by rw [hAl]; omega)
  obtain ⟨y₀, hy₀, hI₀, hF₀, hgo₀⟩ := init_exec Ca Ce x hf hn hbeta hhalf hS hx₀ hfit0
  let I : ℕ × Bool → Data (52 + bk Ca Ce) → Prop := fun s z =>
    Inv Ca Ce w x S f (actRounds act (rel c) S [(x₀, [])] s.1) z ∧
      ActOK R.size (R.size x₀) (actRounds act (rel c) S [(x₀, [])] s.1) ∧
      z.regs frontier ≤ f + (N + 6) +
        ((actRounds act (rel c) S [(x₀, [])] s.1).length - 1) * E ∧
      z.regs go = (if s.2 then 1 else 0) ∧
      (if s.2 then ActProductive act (rel c) S [(x₀, [])] s.1 else
        ∃ j', s.1 = j' + 1 ∧ ActProductive act (rel c) S [(x₀, [])] j' ∧
          (actRounds act (rel c) S [(x₀, [])] (j' + 1)).length =
            (actRounds act (rel c) S [(x₀, [])] j').length)
  let μ : ℕ × Bool → ℕ := fun s =>
    if s.2 then ℓ + 1 - (actRounds act (rel c) S [(x₀, [])] s.1).length else 0
  have hI0 : I (0, true) y₀ := by
    refine ⟨hI₀, actOK_start R.size x₀, ?_, by simp [hgo₀], fun k hk => absurd hk (by omega)⟩
    show y₀.regs frontier ≤ f + (N + 6) + ([(x₀, [])].length - 1) * E
    rw [hF₀]
    simp only [List.length_singleton, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    omega
  have hbody : ∀ s z, I s z → (Cond.eq go one).Holds z → ∃ s' z',
      ExecWithin w (roundBody Ca Ce) z z'
        (roundTime Ca Ce N S.length (RC.size c) (R.size x₀) ℓ) ∧ I s' z' ∧ μ s' < μ s := by
    rintro ⟨j, g⟩ z ⟨hzI, hzOK, hzbud, hzgo, hzp⟩ hcond
    rw [Cond.holds_eq, hzI.r_one] at hcond
    cases g with
    | false => simp at hzgo; omega
    | true =>
      simp only [ite_true] at hzgo hzp
      have hLℓ : (actRound act (rel c) S (actRounds act (rel c) S [(x₀, [])] j)).length ≤ ℓ := by
        rw [← actRounds_succ]
        exact length_actRounds_succ_le hfuel hzp
      have hLjℓ : (actRounds act (rel c) S [(x₀, [])] j).length ≤ ℓ :=
        (length_le_length_actRound _).trans hLℓ
      obtain ⟨z', hz', hI', hOK', hbud', hgo'⟩ :=
        round_exec Ca Ce hw hS hc (hfit.of_le le_rfl) hLℓ z hzI hzOK hzbud
      rw [← actRounds_succ] at hI' hOK' hbud' hgo'
      by_cases heq : (actRounds act (rel c) S [(x₀, [])] (j + 1)).length =
        (actRounds act (rel c) S [(x₀, [])] j).length
      · refine ⟨(j + 1, false), z', hz', ⟨hI', hOK', hbud', ?_, ⟨j, rfl, hzp, heq⟩⟩, ?_⟩
        · rw [hgo', ite_eq_left heq]
          rfl
        · show 0 < ℓ + 1 - (actRounds act (rel c) S [(x₀, [])] j).length
          omega
      · refine ⟨(j + 1, true), z', hz', ⟨hI', hOK', hbud', ?_, hzp.succ heq⟩, ?_⟩
        · rw [hgo', ite_eq_right heq]
          rfl
        · show ℓ + 1 - (actRounds act (rel c) S [(x₀, [])] (j + 1)).length <
            ℓ + 1 - (actRounds act (rel c) S [(x₀, [])] j).length
          have h1 := length_le_length_actRound (act := act (N := N)) (r := rel c) (S := S)
            (actRounds act (rel c) S [(x₀, [])] j)
          rw [← actRounds_succ] at h1 hLℓ
          omega
  obtain ⟨⟨j, g⟩, y₁, hy₁, ⟨hI₁, -, hbud₁, hgo₁, hp₁⟩, hstop⟩ :=
    ExecWithin.loop_invariant_state (T := roundTime Ca Ce N S.length (RC.size c) (R.size x₀) ℓ)
      I μ (cond := .eq go one) (body := roundBody Ca Ce) hbody hI0
  have hg : g = false := by
    cases g with
    | false => rfl
    | true =>
      exfalso
      apply hstop
      rw [Cond.holds_eq, hI₁.r_one]
      simpa using hgo₁
  subst hg
  simp only [Bool.false_eq_true, ite_false] at hp₁
  obtain ⟨j', rfl, hpj, heqj⟩ := hp₁
  have hres : actRounds act (rel c) S [(x₀, [])] (j' + 1) = actOrbit act (rel c) S x₀ fuel := by
    have h1 : actOrbit act (rel c) S x₀ fuel = actRounds act (rel c) S [(x₀, [])] j' :=
      actIter_eq_actRounds hpj (hfuel j' hpj).le heqj
    rw [h1, actRounds_succ]
    apply actRound_eq_self
    rw [← actRounds_succ]
    exact heqj
  rw [hres] at hI₁ hbud₁
  have hμ0 : μ (0, true) = ℓ := by
    show (if true = true then ℓ + 1 - (actRounds act (rel c) S [(x₀, [])] 0).length else 0) = ℓ
    simp [actRounds]
  rw [hμ0] at hy₁
  unfold program
  wram_exec
  refine WP.of_execWithin hy₀ ?_
  refine WP.seq (WP.of_execWithin (c := roundLoop Ca Ce) hy₁ ?_)
  have hKE : (ℓ - 1) * E ≤ ℓ * E := Nat.mul_le_mul_right _ (by omega)
  wram_exec
  rw [← hℓ] at hbud₁
  refine ⟨by unfold time; omega, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact hI₁.list
  · wram_simp
    exact hI₁.fr
  · wram_simp
    rw [hAl]
    omega
  · wram_simp
    exact hI₁.mem a ha
  · wram_simp
    exact hI₁.r_pS
  · wram_simp
    exact hI₁.r_px0
  · wram_simp
    exact hI₁.r_pc
  · wram_simp
    exact hI₁.r_nn
  · wram_simp
    exact hI₁.r_beta
  · wram_simp
    exact hI₁.r_half

/-- `ActOrbitW.exec` for the program run on the registers chosen by an injective `g`; the
registers outside the image of `g` keep their contents. -/
theorem exec_rename (Ca : ActCode R act) (Ce : EqvCode R RC rel) {r' w : ℕ}
    (g : Fin (52 + bk Ca Ce) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ}
    {S : List (Equiv.Perm (Fin N))} {c : Cx N} {x₀ : X N} {fuel : ℕ}
    (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hS : PermListAt w x.mem (x.regs (g pS)) S f) (hx₀ : R.At w x.mem (x.regs (g px0)) x₀ f)
    (hc : RC.At w x.mem (x.regs (g pc)) c f)
    (hfuel : ∀ j, ActProductive act (rel c) S [(x₀, [])] j → j < fuel)
    (hfit : Fits w (f + alloc Ca Ce N (RC.size c) (R.size x₀)
      (actOrbit act (rel c) S x₀ fuel).length)) :
    ∃ y, ExecWithin w ((program Ca Ce).rename g) x y (time Ca Ce N S.length (RC.size c)
        (R.size x₀) (actOrbit act (rel c) S x₀ fuel).length) ∧
      ActListAt R w y.mem (y.regs (g res)) S (actOrbit act (rel c) S x₀ fuel)
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc Ca Ce N (RC.size c) (R.size x₀)
        (actOrbit act (rel c) S x₀ fuel).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pS) = x.regs (g pS) ∧
      y.regs (g px0) = x.regs (g px0) ∧ y.regs (g pc) = x.regs (g pc) ∧ y.regs (g nn) = N ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec Ca Ce hw (x.comap g) hf hn hbeta hhalf hS hx₀ hc hfuel hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-! #### The transversal: `(eval S prog, prog)` for each entry -/

/-- One record: the pointers to the permutation and to the program of entry `kk`. -/
def convBody {M : ℕ} : Code .standard (52 + M) := ram[
  ad ← kk + kk; ad ← ad + kk; ad ← arr + ad; ad ← ad + one; ad ← ad + one; u ← *ad;
  ad ← ad + one; v ← *ad; t ← kk + kk; t ← res + t; t ← t + one; *t ← v; t ← t + one; *t ← u;
  kk ← kk + one ]

/-- All records. -/
def convLoop {M : ℕ} : Code .standard (52 + M) := .loop (.lt kk len) convBody

/-- The list of pairs `(eval S prog, prog)` of the entries of the array at `arr`
(`PermProgListAt` at the frontier, pointers shared). -/
def toPairs {M : ℕ} : Code .standard (52 + M) := ram[
  zero ← #0; one ← #1; arr ← res; res ← frontier; len ← *arr; *res ← len; kk ← zero;
  ⟪convLoop⟫; t ← len + len; ad ← res + one; frontier ← ad + t ]

/-- **The transversal search** (refines `(actOrbit …).map fun e => (eval S e.2, e.2)`): the
orbit search, then the conversion. -/
def transProgram (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) :=
  ram[ ⟪program Ca Ce⟫; ⟪toPairs⟫ ]

/-- The instruction bound of the conversion of `n` records. -/
def convTime (n : ℕ) : ℕ := n * 17 + 13

set_option maxHeartbeats 1000000 in
/-- **The conversion.** With a search list `L` at `res` below the frontier `F`, `toPairs` writes
`L.map fun e => (eval S e.2, e.2)` at `F` (`PermProgListAt`; pointers shared with the records),
within `17 |L| + 13` instructions; the frontier ends at `F + 1 + 2 |L|`; memory below `F` and the
registers from `20` on other than `res`, `arr`, `len`, `kk`, `ad`, `t`, `u`, `v`, `zero`, `one`,
`frontier` are unchanged. -/
theorem toPairs_exec {M w : ℕ} (y : Data (52 + M)) {N F : ℕ} {S : List (Equiv.Perm (Fin N))}
    {L : List (X N × SLP)} (hF : y.regs frontier = F)
    (hL : ActListAt R w y.mem (y.regs res) S L F) (hfit : Fits w (F + 1 + 2 * L.length)) :
    ∃ z, ExecWithin w toPairs y z (convTime L.length) ∧ z.regs res = F ∧
      PermProgListAt w z.mem F (L.map fun e => (SLP.eval S e.2, e.2)) (z.regs frontier) ∧
      z.regs frontier = F + 1 + 2 * L.length ∧ (∀ c < F, z.mem c = y.mem c) ∧
      ∀ j : Fin (52 + M), j ≠ res → j ≠ arr → j ≠ len → j ≠ kk → j ≠ ad → j ≠ t → j ≠ u →
        j ≠ v → j ≠ zero → j ≠ one → j ≠ frontier → z.regs j = y.regs j := by
  have hq := hL.1
  have hlen := hL.2.1
  have hfF : Fits w F := hfit.of_le (by omega)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  unfold toPairs
  wram_exec [hF, hlen]
  refine WP.name fun y₁ hy₁ => ?_
  have k₁ : ∀ j : Fin (52 + M), j ≠ res → j ≠ arr → j ≠ len → j ≠ kk → j ≠ zero → j ≠ one →
      y₁.regs j = y.regs j := by
    intro j h₁ h₂ h₃ h₄ h₅ h₆; subst hy₁; wram_simp
  have hone : y₁.regs one = 1 := by subst hy₁; wram_simp
  have harr : y₁.regs arr = y.regs res := by subst hy₁; wram_simp
  have hm₁ : ∀ c, c ≠ F → y₁.mem c = y.mem c := by intro c hc; subst hy₁; wram_simp
  have hF₁ : y₁.mem F = L.length := by subst hy₁; wram_simp
  let P : ℕ → Data (52 + M) → Prop := fun k z =>
    (∀ c, (c < F + 1 ∨ F + 1 + 2 * k ≤ c) → z.mem c = y₁.mem c) ∧
      (∀ i < k, z.mem (F + 1 + 2 * i) = y.mem (y.regs res + 3 + 3 * i) ∧
        z.mem (F + 2 + 2 * i) = y.mem (y.regs res + 2 + 3 * i)) ∧
      ∀ j : Fin (52 + M), j ≠ ad → j ≠ t → j ≠ u → j ≠ v → j ≠ kk → z.regs j = y₁.regs j
  have hbody : ∀ z, P (z.regs kk) z → z.regs kk < L.length →
      ∃ z', ExecWithin w convBody z z' 15 ∧ P (z.regs kk + 1) z' ∧
        z'.regs kk = z.regs kk + 1 := by
    intro z hz hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs kk = k := ⟨_, rfl⟩
    rw [hk] at hz hlt ⊢
    obtain ⟨hzm, hzc, hzr⟩ := hz
    have zarr : z.regs arr = y.regs res := by
      rw [hzr arr (by simp) (by simp) (by simp) (by simp) (by simp), harr]
    have zres : z.regs res = F := by
      rw [hzr res (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
    have zone : z.regs one = 1 := by
      rw [hzr one (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hone
    have c2 : z.mem (y.regs res + 2 + 3 * k) = y.mem (y.regs res + 2 + 3 * k) := by
      rw [hzm _ (Or.inl (by omega)), hm₁ _ (by omega)]
    have c3 : z.mem (y.regs res + 3 + 3 * k) = y.mem (y.regs res + 3 + 3 * k) := by
      rw [hzm _ (Or.inl (by omega)), hm₁ _ (by omega)]
    have f1 : Fits w (k + k + k) := hfF.of_le (by omega)
    have f2 : Fits w (y.regs res + (k + k + k) + 1 + 1) := hfF.of_le (by omega)
    have f3 : Fits w (y.regs res + 2 + 3 * k + 1) := hfF.of_le (by omega)
    have f4 : Fits w (F + (k + k) + 1 + 1) := hfit.of_le (by omega)
    have f5 : Fits w (k + 1) := hfF.of_le (by omega)
    have e1 : y.regs res + (k + k + k) + 1 + 1 = y.regs res + 2 + 3 * k := by omega
    have e2 : y.regs res + 2 + 3 * k + 1 = y.regs res + 3 + 3 * k := by omega
    have e3 : F + (k + k) + 1 = F + 1 + 2 * k := by omega
    have e4 : F + 1 + 2 * k + 1 = F + 2 + 2 * k := by omega
    unfold convBody
    wram_exec [hk, zarr, zone, zres, e1, e2, e3, e4, c2, c3]
    refine ⟨⟨fun c hc => ?_, fun i hi => ?_, fun j h₁ h₂ h₃ h₄ h₅ => ?_⟩, by wram_simp⟩
    · wram_simp
      exact hzm c (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · obtain ⟨h1, h2⟩ := hzc i hi
        exact ⟨by wram_simp; exact h1, by wram_simp; exact h2⟩
      · exact ⟨by wram_simp, by wram_simp⟩
    · wram_simp
      exact hzr j h₁ h₂ h₃ h₄ h₅
  have kk₁ : y₁.regs kk = 0 := by subst hy₁; wram_simp
  have hP0 : P (y₁.regs kk) y₁ := by
    rw [kk₁]
    exact ⟨fun c _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun j _ _ _ _ _ => rfl⟩
  obtain ⟨z, hz, ⟨hzm, hzc, hzr⟩, -⟩ := ExecWithin.loop_count (index := kk) (limit := len)
    (body := convBody) (N := L.length) (T := 15) P
    (fun z hz => by
      rw [hz.2.2 len (by simp) (by simp) (by simp) (by simp) (by simp)]
      subst hy₁; wram_simp [hlen])
    hbody (by rw [kk₁]; exact Nat.zero_le _) hP0
  rw [kk₁, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  have zlen : z.regs len = L.length := by
    rw [hzr len (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₁; wram_simp [hlen]
  have zres : z.regs res = F := by
    rw [hzr res (by simp) (by simp) (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
  have zone : z.regs one = 1 := by
    rw [hzr one (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hone
  have f6 : Fits w (L.length + L.length) := hfit.of_le (by omega)
  have f7 : Fits w (F + 1 + (L.length + L.length)) := hfit.of_le (by omega)
  wram_exec [zlen, zres, zone]
  refine ⟨by unfold convTime; omega, by wram_simp; exact zres, ⟨?_, ?_, fun k hk => ?_⟩,
    by wram_simp; omega, fun c hc => ?_, fun j h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => ?_⟩
  · wram_simp
    rw [List.length_map]
    omega
  · wram_simp
    rw [hzm F (Or.inl (by omega)), hF₁, List.length_map]
  · rw [List.length_map] at hk
    obtain ⟨h1, h2, h3⟩ := hL.2.2 k hk
    obtain ⟨c1, c2⟩ := hzc k hk
    have hmz : ∀ c < F, z.mem c = y.mem c := fun c hc => by
      rw [hzm c (Or.inl (by omega)), hm₁ c (by omega)]
    simp only [List.getElem_map]
    refine ⟨?_, ?_⟩
    · wram_simp
      rw [c1]
      exact (h3.mono_mem hmz).mono (by omega)
    · wram_simp
      rw [c2]
      exact (h2.mono_mem hmz).mono (by omega)
  · wram_simp
    rw [hzm c (Or.inl (by omega)), hm₁ c (by omega)]
  · wram_simp
    rw [hzr j h₅ h₆ h₇ h₈ h₄, k₁ j h₁ h₂ h₃ h₄ h₉ h₁₀]

/-- The instruction bound of the transversal search. -/
def transTime (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns cs s ℓ : ℕ) : ℕ :=
  time Ca Ce N ns cs s ℓ + convTime ℓ

/-- The cells used by the transversal search. -/
def transAlloc (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s ℓ : ℕ) : ℕ :=
  alloc Ca Ce N cs s ℓ + 1 + 2 * ℓ

/-- **The transversal search on the word RAM** (refines
`(actOrbit act (rel c) S x₀ fuel).map fun e => (eval S e.2, e.2)`). Under the hypotheses of
`exec`, the program writes the list of pairs `(eval S prog, prog)` of the orbit list
(`PermProgListAt`) at the address in `res`, within `transTime … ℓ` instructions for `ℓ` the length
of the orbit list; the frontier ends in `[f, f + transAlloc … ℓ]`; memory below `f` and the input
registers are unchanged. -/
theorem transExec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (52 + bk Ca Ce)) {N f : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N} {x₀ : X N}
    {fuel : ℕ} (hf : x.regs frontier = f) (hn : x.regs nn = N) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hx₀ : R.At w x.mem (x.regs px0) x₀ f) (hc : RC.At w x.mem (x.regs pc) c f)
    (hfuel : ∀ j, ActProductive act (rel c) S [(x₀, [])] j → j < fuel)
    (hfit : Fits w (f + transAlloc Ca Ce N (RC.size c) (R.size x₀)
      (actOrbit act (rel c) S x₀ fuel).length)) :
    ∃ y, ExecWithin w (transProgram Ca Ce) x y (transTime Ca Ce N S.length (RC.size c)
        (R.size x₀) (actOrbit act (rel c) S x₀ fuel).length) ∧
      PermProgListAt w y.mem (y.regs res)
        ((actOrbit act (rel c) S x₀ fuel).map fun e => (SLP.eval S e.2, e.2))
        (y.regs frontier) ∧
      f ≤ y.regs res ∧
      y.regs frontier ≤ f + transAlloc Ca Ce N (RC.size c) (R.size x₀)
        (actOrbit act (rel c) S x₀ fuel).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs px0 = x.regs px0 ∧
      y.regs pc = x.regs pc ∧ y.regs nn = N ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hTA : transAlloc Ca Ce N (RC.size c) (R.size x₀) (actOrbit act (rel c) S x₀ fuel).length =
      alloc Ca Ce N (RC.size c) (R.size x₀) (actOrbit act (rel c) S x₀ fuel).length + 1 +
        2 * (actOrbit act (rel c) S x₀ fuel).length := rfl
  have hTT : transTime Ca Ce N S.length (RC.size c) (R.size x₀)
      (actOrbit act (rel c) S x₀ fuel).length =
      time Ca Ce N S.length (RC.size c) (R.size x₀) (actOrbit act (rel c) S x₀ fuel).length +
        convTime (actOrbit act (rel c) S x₀ fuel).length := rfl
  obtain ⟨y₁, hy₁, hL₁, hlo₁, hhi₁, hm₁, hpS₁, hpx₁, hpc₁, hnn₁, hbeta₁, hhalf₁⟩ :=
    exec Ca Ce hw x hf hn hbeta hhalf hS hx₀ hc hfuel (hfit.of_le (by rw [hTA]; omega))
  obtain ⟨y₂, hy₂, hres₂, hP₂, hfr₂, hm₂, hk₂⟩ := toPairs_exec (R := R) y₁ (F := y₁.regs frontier)
    rfl hL₁ (hfit.of_le (by rw [hTA]; omega))
  refine ⟨y₂, (hy₁.seq hy₂).mono (by rw [hTT]), ?_, ?_, ?_, fun a ha => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hres₂]
    exact hP₂
  · rw [hres₂]
    exact hlo₁
  · rw [hfr₂, hTA]
    omega
  · rw [hm₂ a (by omega), hm₁ a ha]
  · rw [hk₂ pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]
    exact hpS₁
  · rw [hk₂ px0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]
    exact hpx₁
  · rw [hk₂ pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]
    exact hpc₁
  · rw [hk₂ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]
    exact hnn₁
  · rw [hk₂ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]
    exact hbeta₁
  · rw [hk₂ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]
    exact hhalf₁

/-- `ActOrbitW.transExec` for the program run on the registers chosen by an injective `g`. -/
theorem transExec_rename (Ca : ActCode R act) (Ce : EqvCode R RC rel) {r' w : ℕ}
    (g : Fin (52 + bk Ca Ce) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r') {N f : ℕ}
    {S : List (Equiv.Perm (Fin N))} {c : Cx N} {x₀ : X N} {fuel : ℕ}
    (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hS : PermListAt w x.mem (x.regs (g pS)) S f) (hx₀ : R.At w x.mem (x.regs (g px0)) x₀ f)
    (hc : RC.At w x.mem (x.regs (g pc)) c f)
    (hfuel : ∀ j, ActProductive act (rel c) S [(x₀, [])] j → j < fuel)
    (hfit : Fits w (f + transAlloc Ca Ce N (RC.size c) (R.size x₀)
      (actOrbit act (rel c) S x₀ fuel).length)) :
    ∃ y, ExecWithin w ((transProgram Ca Ce).rename g) x y (transTime Ca Ce N S.length
        (RC.size c) (R.size x₀) (actOrbit act (rel c) S x₀ fuel).length) ∧
      PermProgListAt w y.mem (y.regs (g res))
        ((actOrbit act (rel c) S x₀ fuel).map fun e => (SLP.eval S e.2, e.2))
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g res) ∧
      y.regs (g frontier) ≤ f + transAlloc Ca Ce N (RC.size c) (R.size x₀)
        (actOrbit act (rel c) S x₀ fuel).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pS) = x.regs (g pS) ∧
      y.regs (g px0) = x.regs (g px0) ∧ y.regs (g pc) = x.regs (g pc) ∧ y.regs (g nn) = N ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (transExec Ca Ce hw (x.comap g) hf hn hbeta hhalf hS hx₀ hc hfuel hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

/-! #### Monotonicity of the bounds in the length of the result -/

/-- `taskTime` is monotone in `ℓ`. -/
theorem taskTime_mono (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s : ℕ) {ℓ ℓ' : ℕ}
    (h : ℓ ≤ ℓ') : taskTime Ca Ce N cs s ℓ ≤ taskTime Ca Ce N cs s ℓ' := by
  unfold taskTime
  have h1 := Nat.mul_le_mul_right (Ce.time N cs (s + s) + 19) h
  have h2 := newTime_mono (N := N) (show 2 * ℓ ≤ 2 * ℓ' by omega) h
  omega

/-- `entryTime` is monotone in `ℓ`. -/
theorem entryTime_mono (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns cs s : ℕ) {ℓ ℓ' : ℕ}
    (h : ℓ ≤ ℓ') : entryTime Ca Ce N ns cs s ℓ ≤ entryTime Ca Ce N ns cs s ℓ' := by
  unfold entryTime
  have := Nat.mul_le_mul_left ns (Nat.add_le_add_right (taskTime_mono Ca Ce N cs s h) 2)
  omega

/-- `roundTime` is monotone in `ℓ`. -/
theorem roundTime_mono (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns cs s : ℕ) {ℓ ℓ' : ℕ}
    (h : ℓ ≤ ℓ') : roundTime Ca Ce N ns cs s ℓ ≤ roundTime Ca Ce N ns cs s ℓ' := by
  unfold roundTime
  have := Nat.mul_le_mul h (Nat.add_le_add_right (entryTime_mono Ca Ce N ns cs s h) 2)
  omega

/-- `time` is monotone in `ℓ`. -/
theorem time_mono (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns cs s : ℕ) {ℓ ℓ' : ℕ}
    (h : ℓ ≤ ℓ') : time Ca Ce N ns cs s ℓ ≤ time Ca Ce N ns cs s ℓ' := by
  unfold time
  have := Nat.mul_le_mul h (Nat.add_le_add_right (roundTime_mono Ca Ce N ns cs s h) 2)
  omega

/-- `transTime` is monotone in `ℓ`. -/
theorem transTime_mono (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns cs s : ℕ) {ℓ ℓ' : ℕ}
    (h : ℓ ≤ ℓ') : transTime Ca Ce N ns cs s ℓ ≤ transTime Ca Ce N ns cs s ℓ' := by
  unfold transTime convTime
  have := time_mono Ca Ce N ns cs s h
  omega

/-- `alloc` is monotone in `ℓ`. -/
theorem alloc_mono (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s : ℕ) {ℓ ℓ' : ℕ}
    (h : ℓ ≤ ℓ') : alloc Ca Ce N cs s ℓ ≤ alloc Ca Ce N cs s ℓ' := by
  unfold alloc entryAlloc
  have h2 := newAlloc_mono (N := N) (show 2 * ℓ ≤ 2 * ℓ' by omega) h
  have := Nat.mul_le_mul h (Nat.add_le_add_left h2 (Ca.time N s))
  omega

/-- `transAlloc` is monotone in `ℓ`. -/
theorem transAlloc_mono (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s : ℕ) {ℓ ℓ' : ℕ}
    (h : ℓ ≤ ℓ') : transAlloc Ca Ce N cs s ℓ ≤ transAlloc Ca Ce N cs s ℓ' := by
  unfold transAlloc
  have := alloc_mono Ca Ce N cs s h
  omega

/-! #### Schreier generators: the first related listed point -/

/-- Compare the image with the point of the entry `kk`; record `kk` in `found` at the first
related point (`found = len` means none yet). -/
def findBody (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) := ram[
  ad ← kk + kk; ad ← ad + kk; ad ← arr + ad; ad ← ad + one; ad ← *ad;
  ePc ← pc; ePa ← yv; ePb ← ad; eNn ← nn; eBeta ← beta; eHalf ← half; eFr ← frontier;
  ⟪eqvCode Ca Ce⟫; t ← eFlag;
  if t = zero then [ t ← t ] else [ if found = len then [ found ← kk ] else [ t ← t ] ];
  kk ← kk + one ]

/-- The first-match search over the listed points. -/
def findLoop (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) :=
  .loop (.lt kk len) (findBody Ca Ce)

set_option maxHeartbeats 1000000 in
/-- **The first-match search** (`actFind`). With the image `a` at `yv` and the list `acc` at
`arr` (all points of the size of `a`), `found = |acc|` and `kk = 0`, the loop leaves in `found` an
index `k ≤ |acc|` with `acc.find? (rel c a ·.1) = acc[k]?`, within `|acc| (T + 21) + 2`
instructions. Memory below the frontier `F` and the registers below `52` other than `ad`, `t`,
`found`, `kk` are unchanged. -/
theorem find_exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w) {N : ℕ}
    {c : Cx N} {S : List (Equiv.Perm (Fin N))} {acc : List (X N × SLP)} {a : X N}
    (y : Data (52 + bk Ca Ce)) {F : ℕ} (hF : y.regs frontier = F)
    (hpc : RC.At w y.mem (y.regs pc) c F) (hyv : R.At w y.mem (y.regs yv) a F)
    (hlist : ActListAt R w y.mem (y.regs arr) S acc F) (hlen : y.regs len = acc.length)
    (hnn : y.regs nn = N) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0) (hkk : y.regs kk = 0)
    (hfound : y.regs found = acc.length) (hsize : ∀ q ∈ acc, R.size q.1 = R.size a)
    (hfit : Fits w (F + Ce.time N (RC.size c) (R.size a + R.size a))) :
    ∃ z, ExecWithin w (findLoop Ca Ce) y z
        (acc.length * (Ce.time N (RC.size c) (R.size a + R.size a) + 21) + 2) ∧
      z.regs found ≤ acc.length ∧
      acc.find? (fun q => rel c a q.1) = acc[z.regs found]? ∧ (∀ b < F, z.mem b = y.mem b) ∧
      ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ ad → j ≠ t → j ≠ found → j ≠ kk →
        z.regs j = y.regs j := by
  set T := Ce.time N (RC.size c) (R.size a + R.size a) with hT
  have hq := hlist.1
  have hal := hlist.2.1
  have hfq : Fits w F := hfit.of_le (by omega)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21⟩ := eroles Ca Ce
  let P : ℕ → Data (52 + bk Ca Ce) → Prop := fun k z =>
    z.regs found ≤ acc.length ∧ (acc.take k).find? (fun q => rel c a q.1) = acc[z.regs found]? ∧
      (∀ b < F, z.mem b = y.mem b) ∧
      ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ ad → j ≠ t → j ≠ found → j ≠ kk →
        z.regs j = y.regs j
  have hstep : ∀ z, P (z.regs kk) z → z.regs kk < acc.length →
      ∃ z', ExecWithin w (findBody Ca Ce) z z' (T + 19) ∧ P (z.regs kk + 1) z' ∧
        z'.regs kk = z.regs kk + 1 := by
    intro z hz hlt
    obtain ⟨k, hk⟩ : ∃ k, z.regs kk = k := ⟨_, rfl⟩
    rw [hk] at hz hlt ⊢
    obtain ⟨hzle, hzf, hzm, hzr⟩ := hz
    have z_arr : z.regs arr = y.regs arr := hzr arr (by simp) (by simp) (by simp) (by simp)
      (by simp)
    have z_one : z.regs one = 1 := (hzr one (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hone
    have z_zero : z.regs zero = 0 := (hzr zero (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hzero
    have z_len : z.regs len = acc.length := (hzr len (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hlen
    have z_pc : z.regs pc = y.regs pc := hzr pc (by simp) (by simp) (by simp) (by simp) (by simp)
    have z_yv : z.regs yv = y.regs yv := hzr yv (by simp) (by simp) (by simp) (by simp) (by simp)
    have z_nn : z.regs nn = N := (hzr nn (by simp) (by simp) (by simp) (by simp)
      (by simp)).trans hnn
    have z_beta : z.regs beta = radix w := (hzr beta (by simp) (by simp) (by simp)
      (by simp) (by simp)).trans hbeta
    have z_half : z.regs half = w / 2 := (hzr half (by simp) (by simp) (by simp)
      (by simp) (by simp)).trans hhalf
    have z_fr : z.regs frontier = F := (hzr frontier (by simp) (by simp) (by simp)
      (by simp) (by simp)).trans hF
    have hcell : z.mem (y.regs arr + 1 + 3 * k) = y.mem (y.regs arr + 1 + 3 * k) :=
      hzm _ (by omega)
    have f1 : Fits w (k + k) := hfq.of_le (by omega)
    have f2 : Fits w (k + k + k) := hfq.of_le (by omega)
    have f3 : Fits w (y.regs arr + (k + k + k)) := hfq.of_le (by omega)
    have f4 : Fits w (y.regs arr + (k + k + k) + 1) := hfq.of_le (by omega)
    have f5 : Fits w (k + 1) := hfq.of_le (by omega)
    have e3 : y.regs arr + (k + k + k) + 1 = y.regs arr + 1 + 3 * k := by omega
    obtain ⟨hpa, -, -⟩ := hlist.2.2 k hlt
    unfold findBody
    wram_exec [hk, z_arr, z_one, e3, hcell, z_pc, z_yv, z_nn, z_beta, z_half, z_fr]
    refine WP.name fun z₁ hz₁ => ?_
    have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
    have k₁ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ ad → z₁.regs j = z.regs j := by
      intro j hj h₁
      have n₁ := obank_ne (leE Ca Ce) Ce.pc j hj
      have n₂ := obank_ne (leE Ca Ce) Ce.pa j hj
      have n₃ := obank_ne (leE Ca Ce) Ce.pb j hj
      have n₄ := obank_ne (leE Ca Ce) Ce.nn j hj
      have n₅ := obank_ne (leE Ca Ce) Ce.beta j hj
      have n₆ := obank_ne (leE Ca Ce) Ce.half j hj
      have n₇ := obank_ne (leE Ca Ce) Ce.frontier j hj
      subst hz₁
      wram_simp
    have hzm' : ∀ b < F, z.mem b = y.mem b := hzm
    obtain ⟨z₂, hz₂, hout₂, -, -, hmem₂, -, hframe₂⟩ :=
      Ce.exec_rename (obank_injective (leE Ca Ce)) z₁ (f := F) (c := c) (a := a) (b := acc[k].1)
        hw (by subst hz₁; wram_simp [d16, d17, d18, d19, d20, d21])
        (by subst hz₁; wram_simp [d18, d20, d21])
        (by subst hz₁; wram_simp [d16, d17, d18, d19])
        (by subst hz₁; wram_simp)
        (by
          have e : z₁.regs ePc = y.regs pc := by
            subst hz₁; wram_simp [d1, d2, d3, d4, d5, d6]
          rw [e, em₁]
          exact RC.mono_mem hpc (fun b hb => hzm' b hb))
        (by
          have e : z₁.regs ePa = y.regs yv := by
            subst hz₁; wram_simp [d7, d8, d9, d10, d11]
          rw [e, em₁]
          exact R.mono_mem hyv (fun b hb => hzm' b hb))
        (by
          have e : z₁.regs ePb = y.mem (y.regs arr + 1 + 3 * k) := by
            subst hz₁; wram_simp [d12, d13, d14, d15]
          rw [e, em₁]
          exact R.mono_mem hpa (fun b hb => hzm' b hb))
        (by rw [hsize _ (List.getElem_mem hlt)]; exact hfit)
    refine WP.of_execWithin hz₂ ?_
    have k₂ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ ad → z₂.regs j = z.regs j :=
      fun j hj h₁ => (hframe₂ j fun i => obank_ne (leE Ca Ce) i j hj).trans (k₁ j hj h₁)
    have hfl : z₂.regs eFlag = (rel c a acc[k].1).toNat := hout₂
    have z₂_zero : z₂.regs zero = 0 := (k₂ zero (by simp) (by simp)).trans z_zero
    have z₂_one : z₂.regs one = 1 := (k₂ one (by simp) (by simp)).trans z_one
    have z₂_kk : z₂.regs kk = k := (k₂ kk (by simp) (by simp)).trans hk
    have z₂_len : z₂.regs len = acc.length := (k₂ len (by simp) (by simp)).trans z_len
    have z₂_found : z₂.regs found = z.regs found := k₂ found (by simp) (by simp)
    have hm₂ : ∀ b < F, z₂.mem b = y.mem b := fun b hb => by
      rw [hmem₂ b hb, em₁, hzm b hb]
    have hTk : Ce.time N (RC.size c) (R.size a + R.size acc[k].1) = T := by
      rw [hsize _ (List.getElem_mem hlt)]
    have hfind := find?_take_succ (fun q => rel c a q.1) acc hlt
    cases hb : rel c a acc[k].1 with
    | false =>
      rw [hb] at hfl
      simp only [Bool.toNat_false] at hfl
      wram_exec [hfl, z₂_zero, z₂_kk, z₂_one]
      refine ⟨?_, by wram_simp⟩
      refine ⟨by wram_simp; rw [z₂_found]; exact hzle, ?_, fun b hb' => by
        wram_simp; exact hm₂ b hb', fun j hj h₁ h₂ h₃ h₄ => by
        wram_simp; rw [k₂ j hj h₁, hzr j hj h₁ h₂ h₃ h₄]⟩
      wram_simp
      rw [z₂_found, hfind, ← hzf]
      simp [hb]
    | true =>
      rw [hb] at hfl
      simp only [Bool.toNat_true] at hfl
      by_cases hnone : z.regs found = acc.length
      · have hn' : (acc.take k).find? (fun q => rel c a q.1) = none := by
          rw [hzf, hnone]
          exact List.getElem?_eq_none le_rfl
        have z₂f : z₂.regs found = acc.length := z₂_found.trans hnone
        wram_exec [hfl, z₂_zero, z₂_kk, z₂_len, z₂f, z₂_one]
        refine ⟨?_, by wram_simp⟩
        refine ⟨by wram_simp; omega, ?_, fun b hb' => by wram_simp; exact hm₂ b hb',
          fun j hj h₁ h₂ h₃ h₄ => by wram_simp; rw [k₂ j hj h₁, hzr j hj h₁ h₂ h₃ h₄]⟩
        wram_simp
        rw [hfind, hn', List.getElem?_eq_getElem hlt]
        simp [hb]
      · have hlt' : z.regs found < acc.length := by omega
        have hs : (acc.take k).find? (fun q => rel c a q.1) = some acc[z.regs found] := by
          rw [hzf, List.getElem?_eq_getElem hlt']
        have z₂f : z₂.regs found = z.regs found := z₂_found
        have hne : z₂.regs found ≠ acc.length := by omega
        wram_exec [hfl, z₂_zero, z₂_kk, z₂_len, hne, z₂_one]
        refine ⟨?_, by wram_simp⟩
        refine ⟨by wram_simp; omega, ?_, fun b hb' => by wram_simp; exact hm₂ b hb',
          fun j hj h₁ h₂ h₃ h₄ => by wram_simp; rw [k₂ j hj h₁, hzr j hj h₁ h₂ h₃ h₄]⟩
        wram_simp
        rw [hfind, hs, z₂f, List.getElem?_eq_getElem hlt']
        rfl
  obtain ⟨z, hz, ⟨hzle, hzf, hzm, hzr⟩, -⟩ := ExecWithin.loop_count (index := kk) (limit := len)
    (body := findBody Ca Ce) (N := acc.length) (T := T + 19) P
    (fun z hz => (hz.2.2.2 len (by simp) (by simp) (by simp) (by simp) (by simp)).trans hlen)
    hstep (by rw [hkk]; exact Nat.zero_le _)
    ⟨by rw [hfound], by rw [hkk, hfound, List.getElem?_eq_none le_rfl]; rfl, fun b _ => rfl,
      fun j _ _ _ _ _ => rfl⟩
  rw [hkk, Nat.sub_zero] at hz
  refine ⟨z, hz, hzle, ?_, hzm, hzr⟩
  rw [← hzf, List.take_length]

/-! #### Schreier generators: the program and the permutation -/

/-- `SLPInvW` in the low bank. -/
def invCode {M : ℕ} : Code .standard (52 + M) := SLPInvW.program.rename (lbank le_rfl)
/-- `PermInv` in the low bank. -/
def pinvCode {M : ℕ} : Code .standard (52 + M) := PermInv.program.rename (lbank (by norm_num))

/-- The program `mul (mul (inv tp) (gen si)) prog` of a Schreier generator, for `tp` at `u`. -/
def progSeq {M : ℕ} : Code .standard (52 + M) := ram[
  bPa ← u; bFr ← frontier; ⟪invCode⟫; u ← bRes; frontier ← bFr;
  bGi ← si; bFr ← frontier; ⟪genCode⟫; t ← bRes; frontier ← bFr;
  bPa ← u; bPb ← t; bFr ← frontier; ⟪mulCode⟫; u ← bRes; frontier ← bFr;
  bPa ← u; bPb ← pprog; bFr ← frontier; ⟪mulCode⟫; u ← bRes; frontier ← bFr ]

/-- The permutation `σ⁻¹ * g * τ` of a Schreier generator, for `σ` at `v`, `g` at `gp`, `τ` at
`pperm`. -/
def permSeq {M : ℕ} : Code .standard (52 + M) := ram[
  bPa ← v; bFr ← frontier; ⟪pinvCode⟫; v ← bRes; frontier ← bFr;
  bPa ← v; bPb ← gp; bFr ← frontier; ⟪pmulCode⟫; v ← bRes; frontier ← bFr;
  bPa ← v; bPb ← pperm; bFr ← frontier; ⟪pmulCode⟫; v ← bRes; frontier ← bFr ]

/-- The instruction bound of `progSeq`. -/
def progTime (lt le : ℕ) : ℕ :=
  SLPInvW.time lt + SLPGenW.time + SLPMulW.time (lt + 1) 1 + SLPMulW.time (lt + 3) le + 20

/-- The cells of `progSeq`. -/
def progAlloc (lt le : ℕ) : ℕ :=
  SLPInvW.alloc lt + SLPGenW.alloc + SLPMulW.alloc (lt + 1) 1 + SLPMulW.alloc (lt + 3) le

set_option maxHeartbeats 1000000 in
/-- **The program of a Schreier generator.** With `tp` at `u` and the program `e2` at `pprog`
below the frontier `F` (references within their lengths) and `i` in `si`, `progSeq` writes
`mul (mul (inv tp) (gen i)) e2` above `F` (its address in `u`), within `progTime` instructions;
memory below `F` and the registers from `20` on other than `u`, `t`, `frontier` are unchanged. -/
theorem progSeq_exec {M w : ℕ} (y : Data (52 + M)) {F i : ℕ} {tp e2 : SLP}
    (hF : y.regs frontier = F) (hsi : y.regs si = i) (hu : SLPAt y.mem (y.regs u) tp F)
    (hpp : SLPAt y.mem (y.regs pprog) e2 F) (htr : SLPRefsLe tp tp.length)
    (her : SLPRefsLe e2 e2.length) (hfit : Fits w (F + progAlloc tp.length e2.length)) :
    ∃ z, ExecWithin w progSeq y z (progTime tp.length e2.length) ∧
      SLPAt z.mem (z.regs u) (SLP.mul (SLP.mul (SLP.inv tp) (SLP.gen i)) e2) (z.regs frontier) ∧
      F ≤ z.regs u ∧ F ≤ z.regs frontier ∧ z.regs frontier ≤ F + progAlloc tp.length e2.length ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      ∀ j : Fin (52 + M), 20 ≤ j.val → j ≠ u → j ≠ t → j ≠ frontier → z.regs j = y.regs j := by
  have hPA : progAlloc tp.length e2.length = (3 * tp.length + 3) + 3 +
      (3 * (tp.length + 1 + 1) + 4) + (3 * (tp.length + 3 + e2.length) + 4) := rfl
  unfold progSeq
  wram_exec [hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (52 + M), 20 ≤ r.val → y₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bFr := fun h => by subst h; simp at hr
    subst hy₁; wram_simp
  wram_call (SLPInvW.exec (y₁.comap (lbank (M := M) le_rfl)) (f := F) (p := tp)
      (by show y₁.regs bFr = F; subst hy₁; wram_simp)
      (by show SLPAt y₁.mem (y₁.regs bPa) tp F; rw [em₁]; subst hy₁; wram_simp; exact hu) htr
      (hfit.of_le (by rw [hPA]; unfold SLPInvW.alloc; omega)))
    renamed (lbank_injective _) with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  have r₂ : y₂.regs bRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs bFr = F' := ⟨_, rfl⟩
  have hP₂' : SLPAt y₂.mem F (SLP.inv tp) F₂ := by rw [← hF₂]; exact hP₂
  have hhi₂' : F₂ ≤ F + SLPInvW.alloc tp.length := by rw [← hF₂]; exact hhi₂
  have hlo₂ : F < F₂ := by have := hP₂'.2.1; omega
  have g₂ : ∀ r : Fin (52 + M), 20 ≤ r.val → y₂.regs r = y.regs r := fun r hr =>
    (hout₂ r (lbank_ne _ · r hr)).trans (g₁ r hr)
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have si₂ : y₂.regs si = i := (g₂ si (by simp)).trans hsi
  have hIA' : SLPInvW.alloc tp.length = 3 * tp.length + 3 := rfl
  wram_exec [r₂, hF₂, si₂]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ u → r ≠ frontier → y₃.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bGi := fun h => by subst h; simp at hr
    have n₂ : r ≠ bFr := fun h => by subst h; simp at hr
    rw [← g₂ r hr]; subst hy₃; wram_simp
  wram_call (SLPGenW.exec (y₃.comap (lbank (M := M) le_rfl)) (f := F₂) (i := i)
      (by show y₃.regs bFr = F₂; subst hy₃; wram_simp)
      (by show y₃.regs bGi = i; subst hy₃; wram_simp)
      (hfit.of_le (by rw [hPA]; unfold SLPGenW.alloc; rw [hIA'] at hhi₂'; omega)))
    renamed (lbank_injective _) with y₄ ⟨⟨hres₄, hP₄, hhi₄, hmem₄, -, -, -⟩, hout₄⟩
  have r₄ : y₄.regs bRes = F₂ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs bFr = F' := ⟨_, rfl⟩
  have hP₄' : SLPAt y₄.mem F₂ (SLP.gen i) F₄ := by rw [← hF₄]; exact hP₄
  have hhi₄' : F₄ ≤ F₂ + 3 := by rw [← hF₄]; exact hhi₄
  have hlo₄ : F₂ + 3 ≤ F₄ := by have := hP₄'.2.1; simp [slpWords_gen] at this; omega
  have g₄ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ u → r ≠ frontier → y₄.regs r = y.regs r :=
    fun r hr h₁ h₂ => (hout₄ r (lbank_ne _ · r hr)).trans (g₃ r hr h₁ h₂)
  have m₄ : ∀ c < F₂, y₄.mem c = y₂.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
  have u₄ : y₄.regs u = F := by
    rw [hout₄ u (lbank_ne _ · u (by simp))]; subst hy₃; wram_simp
  wram_exec [r₄, hF₄, u₄]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have g₅ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ u → r ≠ t → r ≠ frontier →
      y₅.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFr := fun h => by subst h; simp at hr
    rw [← g₄ r hr h₁ h₃]; subst hy₅; wram_simp
  have hinvr : SLPRefsLe (SLP.inv tp) (SLP.inv tp).length := slpRefsLe_inv htr
  have hA1 : SLPMulW.alloc (SLP.inv tp).length (SLP.gen i).length =
      3 * (tp.length + 1 + 1) + 4 := by
    unfold SLPMulW.alloc; simp only [SLP.length_inv, SLP.length_gen]
  have hT1 : SLPMulW.time (SLP.inv tp).length (SLP.gen i).length =
      SLPMulW.time (tp.length + 1) 1 := by simp only [SLP.length_inv, SLP.length_gen]
  have hIA : SLPInvW.alloc tp.length = 3 * tp.length + 3 := rfl
  wram_call (SLPMulW.exec (y₅.comap (lbank (M := M) le_rfl)) (f := F₄) (p := SLP.inv tp)
      (q := SLP.gen i) (by show y₅.regs bFr = F₄; subst hy₅; wram_simp)
      (by show SLPAt y₅.mem (y₅.regs bPa) (SLP.inv tp) F₄; rw [em₅]; subst hy₅; wram_simp
          exact (hP₂'.frame fun c hc₁ hc₂ => m₄ c hc₂).mono (by omega))
      (by show SLPAt y₅.mem (y₅.regs bPb) (SLP.gen i) F₄; rw [em₅]; subst hy₅; wram_simp
          exact hP₄')
      hinvr ((slpRefsLe_gen i).mono (Nat.zero_le _))
      (hfit.of_le (by rw [hPA, hA1]; omega)))
    renamed (lbank_injective _) with y₆ ⟨⟨hres₆, hP₆, hhi₆, hmem₆, -, -⟩, hout₆⟩
  have r₆ : y₆.regs bRes = F₄ := hres₆
  obtain ⟨F₆, hF₆⟩ : ∃ F', y₆.regs bFr = F' := ⟨_, rfl⟩
  have hP₆' : SLPAt y₆.mem F₄ (SLP.mul (SLP.inv tp) (SLP.gen i)) F₆ := by rw [← hF₆]; exact hP₆
  have hhi₆' : F₆ ≤ F₄ + (3 * (tp.length + 1 + 1) + 4) := by
    have := hhi₆
    rw [hA1] at this
    rw [← hF₆]
    exact this
  have hlo₆ : F₄ < F₆ := by have := hP₆'.2.1; omega
  have g₆ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ u → r ≠ t → r ≠ frontier →
      y₆.regs r = y.regs r :=
    fun r hr h₁ h₂ h₃ => (hout₆ r (lbank_ne _ · r hr)).trans (g₅ r hr h₁ h₂ h₃)
  have m₆ : ∀ c < F₄, y₆.mem c = y₄.mem c := fun c hc => by rw [hmem₆ c hc, em₅]
  have pp₆ : y₆.regs pprog = y.regs pprog := g₆ pprog (by simp) (by simp) (by simp) (by simp)
  wram_exec [r₆, hF₆, pp₆]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  have g₇ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ u → r ≠ t → r ≠ frontier →
      y₇.regs r = y.regs r := by
    intro r hr h₁ h₂ h₃
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFr := fun h => by subst h; simp at hr
    rw [← g₆ r hr h₁ h₂ h₃]; subst hy₇; wram_simp
  have hm7F : ∀ c < F, y₇.mem c = y.mem c := fun c hc => by
    rw [em₇, m₆ c (by omega), m₄ c (by omega), m₂ c hc]
  have hmulr : SLPRefsLe (SLP.mul (SLP.inv tp) (SLP.gen i))
      (SLP.mul (SLP.inv tp) (SLP.gen i)).length :=
    slpRefsLe_mul hinvr ((slpRefsLe_gen i).mono (Nat.zero_le _))
  have hlen1 : (SLP.mul (SLP.inv tp) (SLP.gen i)).length = tp.length + 3 := by
    simp only [SLP.length_mul, SLP.length_inv, SLP.length_gen]
  wram_call (SLPMulW.exec (y₇.comap (lbank (M := M) le_rfl)) (f := F₆)
      (p := SLP.mul (SLP.inv tp) (SLP.gen i)) (q := e2)
      (by show y₇.regs bFr = F₆; subst hy₇; wram_simp)
      (by show SLPAt y₇.mem (y₇.regs bPa) (SLP.mul (SLP.inv tp) (SLP.gen i)) F₆; rw [em₇]
          subst hy₇; wram_simp; exact hP₆')
      (by show SLPAt y₇.mem (y₇.regs bPb) e2 F₆; rw [em₇]; subst hy₇; wram_simp
          exact (hpp.mono_mem fun c hc => by rw [m₆ c (by omega), m₄ c (by omega), m₂ c hc]).mono
            (by omega))
      hmulr her
      (hfit.of_le (by rw [hPA, hlen1]; unfold SLPMulW.alloc; omega)))
    renamed (lbank_injective _) with y₈ ⟨⟨hres₈, hP₈, hhi₈, hmem₈, -, -⟩, hout₈⟩
  have r₈ : y₈.regs bRes = F₆ := hres₈
  obtain ⟨F₈, hF₈⟩ : ∃ F', y₈.regs bFr = F' := ⟨_, rfl⟩
  have hP₈' : SLPAt y₈.mem F₆ (SLP.mul (SLP.mul (SLP.inv tp) (SLP.gen i)) e2) F₈ := by
    rw [← hF₈]; exact hP₈
  have hhi₈' : F₈ ≤ F₆ + (3 * (tp.length + 3 + e2.length) + 4) := by
    have := hhi₈
    rw [hlen1] at this
    rw [← hF₈]
    exact this
  have g₈ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ u → r ≠ t → r ≠ frontier →
      y₈.regs r = y.regs r :=
    fun r hr h₁ h₂ h₃ => (hout₈ r (lbank_ne _ · r hr)).trans (g₇ r hr h₁ h₂ h₃)
  have m₈ : ∀ c < F, y₈.mem c = y.mem c := fun c hc => by
    rw [hmem₈ c (by omega), hm7F c hc]
  have hfr8 : F₆ ≤ F₈ := by have := hP₈'.2.1; omega
  have hT2 : SLPMulW.time (SLP.mul (SLP.inv tp) (SLP.gen i)).length e2.length =
      SLPMulW.time (tp.length + 3) e2.length := by rw [hlen1]
  have hGT : SLPGenW.time = 9 := rfl
  wram_exec [r₈, hF₈]
  refine ⟨by unfold progTime; omega, by wram_simp; exact hP₈', by wram_simp; omega,
    by wram_simp; omega, by wram_simp; rw [hPA]; omega,
    fun c hc => by wram_simp; exact m₈ c hc,
    fun j hj h₁ h₂ h₃ => by wram_simp; exact g₈ j hj h₁ h₂ h₃⟩

/-- The instruction bound of `permSeq`. -/
def permTime (N : ℕ) : ℕ := PermInv.time N + 2 * PermMul.time N + 15

set_option maxHeartbeats 1000000 in
/-- **The permutation of a Schreier generator.** With `σ` at `v`, `g` at `gp`, `τ` at `pperm`
below the frontier `F`, `permSeq` writes `σ⁻¹ * g * τ` above `F` (its address in `v`), within
`permTime N` instructions; memory below `F` and the registers from `20` on other than `v`,
`frontier` are unchanged. -/
theorem permSeq_exec {M w : ℕ} (y : Data (52 + M)) {N F : ℕ} {σ g τ : Equiv.Perm (Fin N)}
    (hF : y.regs frontier = F) (hv : PermAt w y.mem (y.regs v) σ F)
    (hg : PermAt w y.mem (y.regs gp) g F) (hτ : PermAt w y.mem (y.regs pperm) τ F)
    (hfit : Fits w (F + 3 * (N + 1))) :
    ∃ z, ExecWithin w permSeq y z (permTime N) ∧
      PermAt w z.mem (z.regs v) (σ⁻¹ * g * τ) (z.regs frontier) ∧ F ≤ z.regs v ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + 3 * (N + 1) ∧ (∀ c < F, z.mem c = y.mem c) ∧
      ∀ j : Fin (52 + M), 20 ≤ j.val → j ≠ v → j ≠ frontier → z.regs j = y.regs j := by
  unfold permSeq
  wram_exec [hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have g₁ : ∀ r : Fin (52 + M), 20 ≤ r.val → y₁.regs r = y.regs r := by
    intro r hr
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bFr := fun h => by subst h; simp at hr
    subst hy₁; wram_simp
  wram_call (PermInv.exec (y₁.comap (lbank (M := M) (k := 12) (by norm_num))) (f := F) (σ := σ)
      (by show y₁.regs bFr = F; subst hy₁; wram_simp)
      (by show PermAt w y₁.mem (y₁.regs bPa) σ F; rw [em₁]; subst hy₁; wram_simp; exact hv)
      (hfit.of_le (by unfold PermInv.alloc; omega)))
    renamed (lbank_injective _) with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -⟩, hout₂⟩
  have r₂ : y₂.regs bRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs bFr = F' := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem F σ⁻¹ F₂ := by rw [← hF₂]; exact hP₂
  have hhi₂' : F₂ ≤ F + PermInv.alloc N := by rw [← hF₂]; exact hhi₂
  have hlo₂ : F + 1 + N ≤ F₂ := hP₂'.1
  have g₂ : ∀ r : Fin (52 + M), 20 ≤ r.val → y₂.regs r = y.regs r := fun r hr =>
    (hout₂ r (lbank_ne _ · r hr)).trans (g₁ r hr)
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have gp₂ : y₂.regs gp = y.regs gp := g₂ gp (by simp)
  wram_exec [r₂, hF₂, gp₂]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have g₃ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ v → r ≠ frontier → y₃.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFr := fun h => by subst h; simp at hr
    rw [← g₂ r hr]; subst hy₃; wram_simp
  wram_call (PermMul.exec (y₃.comap (lbank (M := M) (k := 12) (by norm_num))) (f := F₂)
      (σ := σ⁻¹) (τ := g) (by show y₃.regs bFr = F₂; subst hy₃; wram_simp)
      (by show PermAt w y₃.mem (y₃.regs bPa) σ⁻¹ F₂; rw [em₃]; subst hy₃; wram_simp; exact hP₂')
      (by show PermAt w y₃.mem (y₃.regs bPb) g F₂; rw [em₃]; subst hy₃; wram_simp
          exact (hg.mono_mem m₂).mono (by omega))
      (hfit.of_le (by unfold PermMul.alloc PermInv.alloc at *; omega)))
    renamed (lbank_injective _) with y₄ ⟨⟨hres₄, hP₄, hhi₄, hmem₄, -, -⟩, hout₄⟩
  have r₄ : y₄.regs bRes = F₂ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs bFr = F' := ⟨_, rfl⟩
  have hP₄' : PermAt w y₄.mem F₂ (σ⁻¹ * g) F₄ := by rw [← hF₄]; exact hP₄
  have hhi₄' : F₄ ≤ F₂ + PermMul.alloc N := by rw [← hF₄]; exact hhi₄
  have hlo₄ : F₂ + 1 + N ≤ F₄ := hP₄'.1
  have g₄ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ v → r ≠ frontier → y₄.regs r = y.regs r :=
    fun r hr h₁ h₂ => (hout₄ r (lbank_ne _ · r hr)).trans (g₃ r hr h₁ h₂)
  have m₄ : ∀ c < F₂, y₄.mem c = y₂.mem c := fun c hc => by rw [hmem₄ c hc, em₃]
  have pm₄ : y₄.regs pperm = y.regs pperm := g₄ pperm (by simp) (by simp) (by simp)
  wram_exec [r₄, hF₄, pm₄]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have g₅ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ v → r ≠ frontier → y₅.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFr := fun h => by subst h; simp at hr
    rw [← g₄ r hr h₁ h₂]; subst hy₅; wram_simp
  wram_call (PermMul.exec (y₅.comap (lbank (M := M) (k := 12) (by norm_num))) (f := F₄)
      (σ := σ⁻¹ * g) (τ := τ) (by show y₅.regs bFr = F₄; subst hy₅; wram_simp)
      (by show PermAt w y₅.mem (y₅.regs bPa) (σ⁻¹ * g) F₄; rw [em₅]; subst hy₅; wram_simp
          exact hP₄')
      (by show PermAt w y₅.mem (y₅.regs bPb) τ F₄; rw [em₅]; subst hy₅; wram_simp
          exact (hτ.mono_mem fun c hc => by rw [m₄ c (by omega), m₂ c hc]).mono (by omega))
      (hfit.of_le (by unfold PermMul.alloc PermInv.alloc at *; omega)))
    renamed (lbank_injective _) with y₆ ⟨⟨hres₆, hP₆, hhi₆, hmem₆, -, -⟩, hout₆⟩
  have r₆ : y₆.regs bRes = F₄ := hres₆
  obtain ⟨F₆, hF₆⟩ : ∃ F', y₆.regs bFr = F' := ⟨_, rfl⟩
  have hP₆' : PermAt w y₆.mem F₄ (σ⁻¹ * g * τ) F₆ := by rw [← hF₆]; exact hP₆
  have hhi₆' : F₆ ≤ F₄ + PermMul.alloc N := by rw [← hF₆]; exact hhi₆
  have hlo₆ : F₄ + 1 + N ≤ F₆ := hP₆'.1
  have g₆ : ∀ r : Fin (52 + M), 20 ≤ r.val → r ≠ v → r ≠ frontier → y₆.regs r = y.regs r :=
    fun r hr h₁ h₂ => (hout₆ r (lbank_ne _ · r hr)).trans (g₅ r hr h₁ h₂)
  have m₆ : ∀ c < F, y₆.mem c = y.mem c := fun c hc => by
    rw [hmem₆ c (by omega), em₅, m₄ c (by omega), m₂ c hc]
  wram_exec [r₆, hF₆]
  refine ⟨by unfold permTime; omega, by wram_simp; exact hP₆', by wram_simp; omega,
    by wram_simp; omega, by wram_simp; unfold PermMul.alloc PermInv.alloc at *; omega,
    fun c hc => by wram_simp; exact m₆ c hc, fun j hj h₁ h₂ => by wram_simp; exact g₆ j hj h₁ h₂⟩

/-! #### Schreier generators: one task -/

/-- One Schreier generator: the image of the current point under the generator `si` (the action
code), the first related listed point (the test code; scratch discarded), its program and
permutation, the generator's program and value, and its record in the output array. -/
def schTask (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) := ram[
  ⟪actCall Ca Ce⟫; found ← len; kk ← zero; ⟪findLoop Ca Ce⟫; frontier ← saveF;
  ad ← found + found; ad ← ad + found; ad ← arr + ad; ad ← ad + one; ad ← ad + one; u ← *ad;
  ad ← ad + one; v ← *ad; ⟪progSeq⟫; ⟪permSeq⟫;
  ad ← cnt + cnt; ad ← out + ad; ad ← ad + one; *ad ← v; ad ← ad + one; *ad ← u;
  cnt ← cnt + one; si ← si + one ]

/-- **The state between two Schreier tasks**: the preserved registers, memory below the output
cells unchanged since `y₀` (which holds the orbit list, the generators and the context), and the
pairs `outs` written in the output array at `Q` (`n` slots), with their blocks above the array. -/
structure SInv (Ca : ActCode R act) (Ce : EqvCode R RC rel) (w : ℕ) (x y₀ : Data (52 + bk Ca Ce))
    {N : ℕ} (S : List (Equiv.Perm (Fin N))) (A n Q : ℕ) (Lc : ℕ)
    (outs : List (Equiv.Perm (Fin N) × SLP)) (y : Data (52 + bk Ca Ce)) : Prop where
  r_pS : y.regs pS = x.regs pS
  r_pc : y.regs pc = x.regs pc
  r_nn : y.regs nn = N
  r_beta : y.regs beta = radix w
  r_half : y.regs half = w / 2
  r_ns : y.regs ns = S.length
  r_pS1 : y.regs pS1 = x.regs pS + 1
  r_arr : y.regs arr = A
  r_len : y.regs len = Lc
  r_out : y.regs out = Q
  r_cnt : y.regs cnt = outs.length
  r_zero : y.regs zero = 0
  r_one : y.regs one = 1
  mem : ∀ a < Q + 1, y.mem a = y₀.mem a
  pairs : PairsAt w y.mem (Q + 1) (Q + 1 + 2 * n) (y.regs frontier) outs
  fr : Q + 1 + 2 * n ≤ y.regs frontier

/-- The instruction bound of one Schreier task, for at most `ℓ` listed points, points of size
`s`, a context of size `cs`, and programs of at most `P` instructions. -/
def schTaskTime (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s ℓ P : ℕ) : ℕ :=
  Ca.time N s + (ℓ * (Ce.time N cs (s + s) + 21) + 2) + progTime P P + permTime N + 40

/-- The cells kept per Schreier generator. -/
def schEntryAlloc (N P : ℕ) : ℕ := progAlloc P P + 3 * (N + 1)

/-- `progTime` is monotone. -/
theorem progTime_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    progTime a b ≤ progTime a' b' := by
  unfold progTime SLPInvW.time SLPMulW.time
  omega

/-- `progAlloc` is monotone. -/
theorem progAlloc_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    progAlloc a b ≤ progAlloc a' b' := by
  unfold progAlloc SLPInvW.alloc SLPMulW.alloc
  omega

set_option maxHeartbeats 2000000 in
/-- **One Schreier task** (`schPair`). From the state for `outs` (the orbit list `L` at `A` in
`y₀`, all its programs of at most `P` instructions with references within their lengths, all its
points of size `s₀`), the entry `e = L[ix]` loaded, `i < |S|` in `si`, and a listed point related
to the image `act S[i] e.1` (`hcl`), the task writes the Schreier generator
`schPair act (rel c) S L e i` (its value and program) to the output array, within
`schTaskTime` instructions. -/
theorem schTask_exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w)
    {x y₀ : Data (52 + bk Ca Ce)} {N f : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N}
    {s₀ ℓ P A n Q : ℕ} {L : List (X N × SLP)} (_hfQ : f ≤ Q)
    (hS : PermListAt w y₀.mem (x.regs pS) S Q) (hc : RC.At w y₀.mem (x.regs pc) c Q)
    (hL : ActListAt R w y₀.mem A S L Q) (hLℓ : L.length ≤ ℓ)
    (hP : ∀ q ∈ L, q.2.length ≤ P ∧ SLPRefsLe q.2 q.2.length) (hsz : ∀ q ∈ L, R.size q.1 = s₀)
    {outs : List (Equiv.Perm (Fin N) × SLP)} (hout : outs.length < n)
    (y : Data (52 + bk Ca Ce)) (hy : SInv Ca Ce w x y₀ S A n Q L.length outs y)
    {ix : ℕ} (hix : ix < L.length) (hpt : y.regs pt = y₀.mem (A + 1 + 3 * ix))
    (hpp : y.regs pprog = y₀.mem (A + 2 + 3 * ix)) (hpm : y.regs pperm = y₀.mem (A + 3 + 3 * ix))
    {i : ℕ} (hsi : y.regs si = i) (hi : i < S.length)
    (hcl : ∃ e' ∈ L, rel c (act S[i] L[ix].1) e'.1 = true)
    (hbud : y.regs frontier ≤ Q + 1 + 2 * n + outs.length * schEntryAlloc N P)
    (hfit : Fits w (Q + 1 + 2 * n + n * schEntryAlloc N P + Ca.time N s₀ +
      Ce.time N (RC.size c) (s₀ + s₀))) :
    ∃ z, ExecWithin w (schTask Ca Ce) y z (schTaskTime Ca Ce N (RC.size c) s₀ ℓ P) ∧
      SInv Ca Ce w x y₀ S A n Q L.length (outs ++ [schPair act (rel c) S L L[ix] i]) z ∧
      z.regs si = i + 1 ∧
      z.regs frontier ≤ Q + 1 + 2 * n + (outs.length + 1) * schEntryAlloc N P ∧
      ∀ j ∈ [ei, pt, pprog, pperm], z.regs j = y.regs j := by
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  have hpairs := hy.pairs
  rw [hF] at hpairs hbud
  have hfr := hy.fr
  rw [hF] at hfr
  have hmy : ∀ a < Q, y.mem a = y₀.mem a := fun a ha => hy.mem a (by omega)
  have hSy : PermListAt w y.mem (x.regs pS) S F := (hS.mono_mem hmy).mono (by omega)
  have hcy : RC.At w y.mem (x.regs pc) c F := RC.mono (RC.mono_mem hc hmy) (by omega)
  have hLy : ActListAt R w y.mem A S L F := (hL.mono_mem hmy).mono (by omega)
  have hLq := hL.1
  obtain ⟨he1, he2, he3⟩ := hLy.2.2 ix hix
  have hq := hLy.1
  set E := schEntryAlloc N P with hE
  set Ta := Ca.time N s₀ with hTa
  set Te := Ce.time N (RC.size c) (s₀ + s₀) with hTe
  have hKE : outs.length * E + E ≤ n * E := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hout
  have hFfit : Fits w (F + E + Ta + Te) := hfit.of_le (by omega)
  have hsize1 : R.size L[ix].1 = s₀ := hsz _ (List.getElem_mem hix)
  have hgetD : S.getD i 1 = S[i] := List.getD_eq_getElem _ _ hi
  have hσ := hSy.2.2 i hi
  have hSf := hS.1
  have hfpi : Fits w (x.regs pS + 1 + i) := hfit.of_le (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := aroles Ca Ce
  unfold schTask actCall
  wram_exec [hy.r_pS1, hsi, hF, hy.r_nn, hy.r_beta, hy.r_half, hpt]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ gp → j ≠ saveF →
      y₁.regs j = y.regs j := by
    intro j hj h₁ h₂
    have n₁ := obank_ne (leA Ca Ce) Ca.pg j hj
    have n₂ := obank_ne (leA Ca Ce) Ca.px j hj
    have n₃ := obank_ne (leA Ca Ce) Ca.nn j hj
    have n₄ := obank_ne (leA Ca Ce) Ca.beta j hj
    have n₅ := obank_ne (leA Ca Ce) Ca.half j hj
    have n₆ := obank_ne (leA Ca Ce) Ca.frontier j hj
    subst hy₁
    wram_simp
  have hpt' : R.At w y.mem (y₀.mem (A + 1 + 3 * ix)) L[ix].1 F := by
    rw [← hmy _ (by omega)]; exact he1
  obtain ⟨y₂, hy₂, hout₂, hlo₂, hhi₂, hmem₂, -, hframe₂⟩ :=
    Ca.exec_rename (obank_injective (leA Ca Ce)) y₁ (f := F) (σ := S[i]) (p := L[ix].1) hw
      (by subst hy₁; wram_simp [a10, a13, a14, a4, a8, a12])
      (by subst hy₁; wram_simp [a15, a5, a9, a12, a14])
      (by subst hy₁; wram_simp [a3, a7, a11, a12])
      (by subst hy₁; wram_simp)
      (by
        have e₁ : y₁.regs aPg = y.mem (x.regs pS + 1 + i) := by
          subst hy₁; wram_simp [a1, a2, a3, a4, a5]
        rw [e₁, em₁]
        exact hσ)
      (by
        have e₁ : y₁.regs aPx = y₀.mem (A + 1 + 3 * ix) := by
          subst hy₁; wram_simp [a6, a7, a8, a9]
        rw [e₁, em₁]
        exact hpt')
      (by rw [hsize1]; exact hFfit.of_le (by omega))
  rw [hsize1] at hhi₂
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ gp → j ≠ saveF →
      y₂.regs j = y.regs j :=
    fun j hj h₁ h₂ => (hframe₂ j fun k => obank_ne (leA Ca Ce) k j hj).trans (k₁ j hj h₁ h₂)
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₂.regs aFr = F' := ⟨_, rfl⟩
  have hp' : R.At w y₂.mem (y₂.regs aRes) (act S[i] L[ix].1) F₁ := by rw [← hF₁]; exact hout₂
  have hlo₂' : F ≤ F₁ := by rw [← hF₁]; exact hlo₂
  have hhi₂' : F₁ ≤ F + Ta := by rw [← hF₁]; exact hhi₂
  have m₂ : ∀ b < F, y₂.mem b = y.mem b := fun b hb => by rw [hmem₂ b hb, em₁]
  have gp₂ : y₂.regs gp = y.mem (x.regs pS + 1 + i) := by
    rw [hframe₂ gp fun k => obank_ne (leA Ca Ce) k gp (by simp)]
    subst hy₁; wram_simp
  have sF₂ : y₂.regs saveF = F := by
    rw [hframe₂ saveF fun k => obank_ne (leA Ca Ce) k saveF (by simp)]
    subst hy₁; wram_simp
  have len₂ : y₂.regs len = L.length := (k₂ len (by simp) (by simp) (by simp)).trans hy.r_len
  have zero₂ : y₂.regs zero = 0 := (k₂ zero (by simp) (by simp) (by simp)).trans hy.r_zero
  wram_exec [hF₁, len₂, zero₂]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have k₃ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ gp → j ≠ saveF → j ≠ yv →
      j ≠ frontier → j ≠ found → j ≠ kk → y₃.regs j = y.regs j := by
    intro j hj h₁ h₂ h₃ h₄ h₅ h₆
    rw [← k₂ j hj h₁ h₂]
    subst hy₃
    wram_simp
  have y₃F : y₃.regs frontier = F₁ := by subst hy₃; wram_simp
  have y₃yv : y₃.regs yv = y₂.regs aRes := by subst hy₃; wram_simp
  have hsizeL : ∀ q ∈ L, R.size q.1 = R.size (act S[i] L[ix].1) := by
    intro q hq
    rw [Ca.size_act, hsize1]
    exact hsz q hq
  have hm₃y : ∀ b < F, y₃.mem b = y.mem b := fun b hb => by rw [em₃, m₂ b hb]
  obtain ⟨z₄, hz₄, hfle₄, hfind₄, hmem₄, hreg₄⟩ := find_exec Ca Ce hw (c := c) (S := S)
    (acc := L) (a := act S[i] L[ix].1) y₃ y₃F
    (by
      rw [k₃ pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hy.r_pc,
        em₃]
      exact RC.mono (RC.mono_mem hcy m₂) hlo₂')
    (by rw [y₃yv, em₃]; exact hp')
    (by
      rw [k₃ arr (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hy.r_arr,
        em₃]
      exact (hLy.mono_mem m₂).mono hlo₂')
    (by subst hy₃; wram_simp [len₂])
    (by rw [k₃ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)];
        exact hy.r_nn)
    (by rw [k₃ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)];
        exact hy.r_beta)
    (by rw [k₃ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)];
        exact hy.r_half)
    (by rw [k₃ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)];
        exact hy.r_one)
    (by rw [k₃ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)];
        exact hy.r_zero)
    (by subst hy₃; wram_simp [zero₂]) (by subst hy₃; wram_simp [len₂]) hsizeL
    (by rw [Ca.size_act, hsize1]; exact hFfit.of_le (by omega))
  rw [Ca.size_act, hsize1] at hz₄
  refine WP.of_execWithin hz₄ ?_
  -- the related point exists, so the search found it
  obtain ⟨k, hk⟩ : ∃ k, z₄.regs found = k := ⟨_, rfl⟩
  rw [hk] at hfle₄ hfind₄
  have hkL : k < L.length := by
    by_contra hge
    have hnone : L.find? (fun q => rel c (act S[i] L[ix].1) q.1) = none := by
      rw [hfind₄]; exact List.getElem?_eq_none (by omega)
    obtain ⟨e', he', hr'⟩ := hcl
    exact absurd (List.find?_eq_none.1 hnone e' he') (by simp [hr'])
  have hfindk : L.find? (fun q => rel c (act S[i] L[ix].1) q.1) = some L[k] := by
    rw [hfind₄, List.getElem?_eq_getElem hkL]
  have hrep : actRep (rel c) L (act (S.getD i 1) L[ix].1) = L[k].2 := by
    rw [hgetD]; exact actRep_eq_of_find L _ hkL hfindk
  have k₄ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ gp → j ≠ saveF → j ≠ yv →
      j ≠ frontier → j ≠ found → j ≠ kk → j ≠ ad → j ≠ t → z₄.regs j = y.regs j :=
    fun j hj h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => (hreg₄ j hj h₇ h₈ h₅ h₆).trans (k₃ j hj h₁ h₂ h₃ h₄ h₅ h₆)
  have hm₄y : ∀ b < F, z₄.mem b = y.mem b := fun b hb => by
    rw [hmem₄ b (by omega), hm₃y b hb]
  have sF₄ : z₄.regs saveF = F := by
    rw [hreg₄ saveF (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₃; wram_simp [sF₂]
  have arr₄ : z₄.regs arr = A := (k₄ arr (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)).trans hy.r_arr
  have one₄ : z₄.regs one = 1 := (k₄ one (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)).trans hy.r_one
  have c2 : z₄.mem (A + 2 + 3 * k) = y₀.mem (A + 2 + 3 * k) := by
    rw [hm₄y _ (by omega), hmy _ (by omega)]
  have c3 : z₄.mem (A + 3 + 3 * k) = y₀.mem (A + 3 + 3 * k) := by
    rw [hm₄y _ (by omega), hmy _ (by omega)]
  have hFF : Fits w F := hFfit.of_le (by omega)
  have f1 : Fits w (k + k + k) := hFF.of_le (by omega)
  have f2 : Fits w (A + (k + k + k) + 1 + 1) := hFF.of_le (by omega)
  have f3 : Fits w (A + 2 + 3 * k + 1) := hFF.of_le (by omega)
  have e1 : A + (k + k + k) + 1 + 1 = A + 2 + 3 * k := by omega
  have e2 : A + 2 + 3 * k + 1 = A + 3 + 3 * k := by omega
  wram_exec [hk, sF₄, arr₄, one₄, e1, e2, c2, c3]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = z₄.mem := by subst hy₅; rfl
  have k₅ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → j ≠ gp → j ≠ saveF → j ≠ yv →
      j ≠ frontier → j ≠ found → j ≠ kk → j ≠ ad → j ≠ t → j ≠ u → j ≠ v →
      y₅.regs j = y.regs j := by
    intro j hj h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    rw [← k₄ j hj h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈]
    subst hy₅; wram_simp
  have y₅F : y₅.regs frontier = F := by subst hy₅; wram_simp
  have y₅u : y₅.regs u = y₀.mem (A + 2 + 3 * k) := by subst hy₅; wram_simp
  have y₅v : y₅.regs v = y₀.mem (A + 3 + 3 * k) := by subst hy₅; wram_simp
  have hm₅y : ∀ b < F, y₅.mem b = y.mem b := fun b hb => by rw [em₅, hm₄y b hb]
  obtain ⟨hk1, hk2, hk3⟩ := hLy.2.2 k hkL
  have hkP := hP L[k] (List.getElem_mem hkL)
  have hixP := hP L[ix] (List.getElem_mem hix)
  have hPA : progAlloc L[k].2.length L[ix].2.length ≤ progAlloc P P :=
    progAlloc_mono hkP.1 hixP.1
  obtain ⟨y₆, hy₆, hP₆, hlo₆, hF₆lo, hF₆hi, hm₆, hk₆⟩ := progSeq_exec (w := w) y₅ (F := F) (i := i)
    (tp := L[k].2) (e2 := L[ix].2) y₅F
    (by rw [k₅ si (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp)]; exact hsi)
    (by rw [y₅u, ← hmy _ (by omega)]; exact (hk2.mono_mem hm₅y))
    (by rw [k₅ pprog (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp), hpp, ← hmy _ (by omega)]
        exact he2.mono_mem hm₅y)
    hkP.2 hixP.2 (hFfit.of_le (by unfold schEntryAlloc at hE; omega))
  refine WP.of_execWithin hy₆ ?_
  obtain ⟨F₆, hF₆e⟩ : ∃ F', y₆.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₆e] at hP₆ hF₆lo hF₆hi
  obtain ⟨U, hU⟩ : ∃ U, y₆.regs u = U := ⟨_, rfl⟩
  rw [hU] at hP₆ hlo₆
  have hm₆y : ∀ b < F, y₆.mem b = y.mem b := fun b hb => by rw [hm₆ b hb, hm₅y b hb]
  have k₆ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → 20 ≤ j.val → j ≠ gp → j ≠ saveF →
      j ≠ yv → j ≠ frontier → j ≠ found → j ≠ kk → j ≠ ad → j ≠ t → j ≠ u → j ≠ v →
      y₆.regs j = y.regs j :=
    fun j hj hj' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ =>
      (hk₆ j hj' h₉ h₈ h₄).trans (k₅ j hj h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀)
  have v₆ : y₆.regs v = y₀.mem (A + 3 + 3 * k) := by
    rw [hk₆ v (by simp) (by simp) (by simp) (by simp)]; exact y₅v
  have gp₄ : z₄.regs gp = y.mem (x.regs pS + 1 + i) := by
    rw [hreg₄ gp (by simp) (by simp) (by simp) (by simp) (by simp)]
    subst hy₃; wram_simp [gp₂]
  have gp₅ : y₅.regs gp = y.mem (x.regs pS + 1 + i) := by subst hy₅; wram_simp [gp₄]
  have gp₆ : y₆.regs gp = y.mem (x.regs pS + 1 + i) :=
    (hk₆ gp (by simp) (by simp) (by simp) (by simp)).trans gp₅
  have pm₆ : y₆.regs pperm = y₀.mem (A + 3 + 3 * ix) := by
    rw [hk₆ pperm (by simp) (by simp) (by simp) (by simp), k₅ pperm (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hpm
  obtain ⟨y₇, hy₇, hP₇, hlo₇, hF₇lo, hF₇hi, hm₇, hk₇⟩ := permSeq_exec (w := w) y₆ (N := N)
    (F := F₆) (σ := SLP.eval S L[k].2) (g := S[i]) (τ := SLP.eval S L[ix].2) hF₆e
    (by rw [v₆, ← hmy _ (by omega)]; exact (hk3.mono_mem hm₆y).mono (by omega))
    (by rw [gp₆]; exact (hσ.mono_mem hm₆y).mono (by omega))
    (by rw [pm₆, ← hmy _ (by omega)]; exact (he3.mono_mem hm₆y).mono (by omega))
    (hFfit.of_le (by unfold schEntryAlloc at hE; omega))
  wram_exec
  refine WP.of_execWithin hy₇ ?_
  obtain ⟨F₇, hF₇e⟩ : ∃ F', y₇.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₇e] at hP₇ hF₇lo hF₇hi
  obtain ⟨V, hV⟩ : ∃ V, y₇.regs v = V := ⟨_, rfl⟩
  rw [hV] at hP₇ hlo₇
  have k₇ : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → 20 ≤ j.val → j ≠ gp → j ≠ saveF →
      j ≠ yv → j ≠ frontier → j ≠ found → j ≠ kk → j ≠ ad → j ≠ t → j ≠ u → j ≠ v →
      y₇.regs j = y.regs j :=
    fun j hj hj' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ =>
      (hk₇ j hj' h₁₀ h₄).trans (k₆ j hj hj' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀)
  have u₇ : y₇.regs u = U := by rw [hk₇ u (by simp) (by simp) (by simp)]; exact hU
  have cnt₇ : y₇.regs cnt = outs.length := (k₇ cnt (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hy.r_cnt
  have out₇ : y₇.regs out = Q := (k₇ out (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hy.r_out
  have one₇ : y₇.regs one = 1 := (k₇ one (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hy.r_one
  have si₇ : y₇.regs si = i := (k₇ si (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hsi
  have hm₇y : ∀ b < F, y₇.mem b = y.mem b := fun b hb => by rw [hm₇ b (by omega), hm₆y b hb]
  have hFQ : Fits w (Q + 1 + 2 * n) := hfit.of_le (by omega)
  have f4 : Fits w (outs.length + outs.length) := hFQ.of_le (by omega)
  have f5 : Fits w (Q + (outs.length + outs.length) + 1) := hFQ.of_le (by omega)
  have f6 : Fits w (Q + 1 + 2 * outs.length + 1) := hFQ.of_le (by omega)
  have f7 : Fits w (outs.length + 1) := hFQ.of_le (by omega)
  have f8 : Fits w (i + 1) := hfit.of_le (by omega)
  have e3 : Q + (outs.length + outs.length) + 1 = Q + 1 + 2 * outs.length := by omega
  have e4 : Q + 1 + 2 * outs.length + 1 = Q + 2 + 2 * outs.length := by omega
  wram_exec [cnt₇, out₇, one₇, e3, e4, hV, u₇, si₇]
  generalize hz : ((((((((y₇.set ad (outs.length + outs.length)).set ad
    (Q + (outs.length + outs.length))).set ad (Q + 1 + 2 * outs.length)).write
    (Q + 1 + 2 * outs.length) V).set ad (Q + 2 + 2 * outs.length)).write
    (Q + 2 + 2 * outs.length) U).set cnt (outs.length + 1)).set si (i + 1)) = z
  have kz : ∀ j : Fin (52 + bk Ca Ce), j ≠ ad → j ≠ cnt → j ≠ si → z.regs j = y₇.regs j := by
    intro j h₁ h₂ h₃; rw [← hz]; wram_simp
  have hmz : ∀ c, c ≠ Q + 1 + 2 * outs.length → c ≠ Q + 2 + 2 * outs.length →
      z.mem c = y₇.mem c := by
    intro c h₁ h₂; rw [← hz]; wram_simp
  have hz1 : z.mem (Q + 1 + 2 * outs.length) = V := by rw [← hz]; wram_simp
  have hz2 : z.mem (Q + 2 + 2 * outs.length) = U := by rw [← hz]; wram_simp
  have zF : z.regs frontier = F₇ := by rw [kz frontier (by simp) (by simp) (by simp), hF₇e]
  have hmzy : ∀ b < F, b ≠ Q + 1 + 2 * outs.length → b ≠ Q + 2 + 2 * outs.length →
      z.mem b = y.mem b := fun b hb h₁ h₂ => by rw [hmz b h₁ h₂, hm₇y b hb]
  have hval : SLP.eval S (actSchreierProg act (rel c) S L L[ix] i) =
      (SLP.eval S L[k].2)⁻¹ * S[i] * SLP.eval S L[ix].2 := by
    rw [eval_actSchreierProg, hrep, hgetD]
  have hprog : actSchreierProg act (rel c) S L L[ix] i =
      SLP.mul (SLP.mul (SLP.inv L[k].2) (SLP.gen i)) L[ix].2 := by
    simp only [actSchreierProg, hrep]
  have hPT : progTime L[k].2.length L[ix].2.length ≤ progTime P P := progTime_mono hkP.1 hixP.1
  have hlE := Nat.mul_le_mul_right (Ce.time N (RC.size c) (s₀ + s₀) + 21) hLℓ
  have hTa1 : Ca.time N (R.size L[ix].1) = Ca.time N s₀ := by rw [hsize1]
  have hEd : E = progAlloc P P + 3 * (N + 1) := rfl
  have hsE : (outs.length + 1) * E = outs.length * E + E := Nat.succ_mul _ _
  have hregs : ∀ j : Fin (52 + bk Ca Ce), j.val < 52 → 20 ≤ j.val → j ≠ gp → j ≠ saveF →
      j ≠ yv → j ≠ frontier → j ≠ found → j ≠ kk → j ≠ ad → j ≠ t → j ≠ u → j ≠ v → j ≠ cnt →
      j ≠ si → z.regs j = y.regs j :=
    fun j hj hj' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => by
      rw [kz j h₇ h₁₁ h₁₂]; exact k₇ j hj hj' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  refine ⟨by unfold schTaskTime; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun a ha => ?_, ?_, ?_⟩, by rw [← hz]; wram_simp, ?_, fun j hj => ?_⟩
  all_goals try
    (rw [hregs _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
     first | exact hy.r_pS | exact hy.r_pc | exact hy.r_nn | exact hy.r_beta | exact hy.r_half
           | exact hy.r_ns | exact hy.r_pS1 | exact hy.r_arr | exact hy.r_len | exact hy.r_out
           | exact hy.r_zero | exact hy.r_one)
  · rw [← hz]; wram_simp; simp
  · rw [hmzy a (by omega) (by omega) (by omega)]
    exact hy.mem a ha
  · have e5 : Q + 1 + 2 * outs.length + 1 = Q + 2 + 2 * outs.length := by omega
    have hP6' := hP₆.2.1
    have hP7' := hP₇.1
    rw [zF]
    refine (hpairs.frame (by omega) (fun c hc₁ hc₂ => hmzy c (by omega) (by omega) (by omega))
      (fun c hc₁ hc₂ => hmzy c hc₂ (by omega) (by omega))).snoc ?_ ?_ ?_ ?_
    · rw [hz1]; omega
    · rw [hz1]
      show PermAt w z.mem V (SLP.eval S (actSchreierProg act (rel c) S L L[ix] i)) F₇
      rw [hval]
      exact hP₇.frame fun c hc₁ hc₂ => hmz c (by omega) (by omega)
    · rw [e5, hz2]; omega
    · rw [e5, hz2]
      show SLPAt z.mem U (actSchreierProg act (rel c) S L L[ix] i) F₇
      rw [hprog]
      exact (hP₆.frame fun c hc₁ hc₂ => by
        rw [hmz c (by omega) (by omega), hm₇ c (by omega)]).mono (by omega)
  · rw [zF]; omega
  · rw [zF]
    have := Nat.le_trans hF₇hi (Nat.add_le_add_right hF₆hi _)
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;>
      exact hregs _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-! #### Schreier generators: the loops -/

/-- All generators on the current entry. -/
def schGenLoop (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) :=
  .loop (.lt si ns) (schTask Ca Ce)

/-- One entry: load its record and run its Schreier tasks. -/
def schEntryBody (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    Code .standard (52 + bk Ca Ce) := ram[
  ad ← ei + ei; ad ← ad + ei; ad ← arr + ad; ad ← ad + one; pt ← *ad; ad ← ad + one;
  pprog ← *ad; ad ← ad + one; pperm ← *ad; si ← zero; ⟪schGenLoop Ca Ce⟫; ei ← ei + one ]

/-- All entries. -/
def schEntryLoop (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) :=
  .loop (.lt ei len) (schEntryBody Ca Ce)

/-- The output array (`|L| |S|` slots) at the frontier, for the list at `res`. -/
def schInit {M : ℕ} : Code .standard (52 + M) := ram[
  zero ← #0; one ← #1; arr ← res; len ← *arr; ns ← *pS; pS1 ← pS + one; t ← len * ns;
  out ← frontier; *out ← t; ad ← t + t; frontier ← out + one; frontier ← frontier + ad;
  cnt ← zero; ei ← zero ]

/-- **The Schreier phase** (refines `actSchreierOf`). -/
def schPhase (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) :=
  ram[ ⟪schInit⟫; ⟪schEntryLoop Ca Ce⟫ ]

/-- The instruction bound of one entry of the Schreier phase. -/
def schEntryTime (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns cs s ℓ P : ℕ) : ℕ :=
  ns * (schTaskTime Ca Ce N cs s ℓ P + 2) + 13

/-- The instruction bound of the Schreier phase, for `ℓ` listed points. -/
def schTime (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns cs s ℓ P : ℕ) : ℕ :=
  ℓ * (schEntryTime Ca Ce N ns cs s ℓ P + 2) + 16

/-- The cells used by the Schreier phase, for `n = ℓ |S|` generators. -/
def schAlloc (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s n P : ℕ) : ℕ :=
  1 + 2 * n + n * schEntryAlloc N P + Ca.time N s + Ce.time N cs (s + s)

set_option maxHeartbeats 2000000 in
/-- **The Schreier phase on the word RAM** (refines `actSchreierOf act (rel c) S L`). With a
search list `L` at `res` (`ActListAt`), the generators `S` at `pS` and the context `c` at `pc`
below the frontier `f`, all programs of `L` of at most `P` instructions with references within
their lengths, all points of size `s₀`, and every image `act S[i] e.1` of a listed point related to
a listed point (`hcl`; it holds for orbit lists by `actClosed_actOrbit`), the program writes the
Schreier generators `actSchreierOf act (rel c) S L` with their programs (`PermProgListAt`) at the
address in `out` (`= f`), within `schTime` instructions. -/
theorem schExec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (52 + bk Ca Ce)) {N f : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N}
    {L : List (X N × SLP)} {s₀ P : ℕ}
    (hf : x.regs frontier = f) (hn : x.regs nn = N) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hc : RC.At w x.mem (x.regs pc) c f) (hL : ActListAt R w x.mem (x.regs res) S L f)
    (hP : ∀ q ∈ L, q.2.length ≤ P ∧ SLPRefsLe q.2 q.2.length) (hsz : ∀ q ∈ L, R.size q.1 = s₀)
    (hcl : ∀ e ∈ L, ∀ (i : ℕ) (hi : i < S.length), ∃ e' ∈ L, rel c (act S[i] e.1) e'.1 = true)
    (hfit : Fits w (f + schAlloc Ca Ce N (RC.size c) s₀ (L.length * S.length) P)) :
    ∃ y, ExecWithin w (schPhase Ca Ce) x y
        (schTime Ca Ce N S.length (RC.size c) s₀ L.length P) ∧
      PermProgListAt w y.mem (y.regs out) (actSchreierOf act (rel c) S L) (y.regs frontier) ∧
      y.regs out = f ∧ y.regs frontier ≤ f + schAlloc Ca Ce N (RC.size c) s₀ (L.length * S.length) P ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs pc = x.regs pc ∧
      y.regs nn = N ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  set n := L.length * S.length with hn'
  have hq := hL.1
  have hlen := hL.2.1
  have hSf := hS.1
  have hSlen := hS.2.1
  have hAl : schAlloc Ca Ce N (RC.size c) s₀ n P =
      1 + 2 * n + n * schEntryAlloc N P + Ca.time N s₀ + Ce.time N (RC.size c) (s₀ + s₀) := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hfpS : Fits w (x.regs pS + 1) := hfit.of_le (by omega)
  have hfn : Fits w (L.length * S.length) := hfit.of_le (by rw [hAl]; omega)
  have hfnn : Fits w (L.length * S.length + L.length * S.length) := hfit.of_le (by rw [hAl]; omega)
  have hff : Fits w (f + 1) := hfit.of_le (by omega)
  have hff2 : Fits w (f + 1 + (L.length * S.length + L.length * S.length)) :=
    hfit.of_le (by rw [hAl]; omega)
  unfold schPhase schInit
  wram_exec [hf, hlen, hSlen]
  refine WP.name fun y₀ hy₀ => ?_
  have em₀ : ∀ c, c ≠ f → y₀.mem c = x.mem c := by intro c hc; subst hy₀; wram_simp
  have y₀f : y₀.mem f = n := by subst hy₀; wram_simp; exact hn'.symm
  have k₀ : ∀ j : Fin (52 + bk Ca Ce), j ≠ zero → j ≠ one → j ≠ arr → j ≠ len → j ≠ ns →
      j ≠ pS1 → j ≠ t → j ≠ out → j ≠ ad → j ≠ frontier → j ≠ cnt → j ≠ ei →
      y₀.regs j = x.regs j := by
    intro j h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂; subst hy₀; wram_simp
  have hm₀ : ∀ c < f, y₀.mem c = x.mem c := fun c hc => em₀ c (by omega)
  have hL₀ : ActListAt R w y₀.mem (x.regs res) S L f := hL.mono_mem hm₀
  have hS₀ : PermListAt w y₀.mem (x.regs pS) S f := hS.mono_mem hm₀
  have hc₀ : RC.At w y₀.mem (x.regs pc) c f := RC.mono_mem hc hm₀
  have hI₀ : SInv Ca Ce w x y₀ S (x.regs res) n f L.length [] y₀ :=
    { r_pS := k₀ pS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp)
      r_pc := k₀ pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp)
      r_nn := (k₀ nn (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp)).trans hn
      r_beta := (k₀ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp)).trans hbeta
      r_half := (k₀ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp)).trans hhalf
      r_ns := by subst hy₀; wram_simp
      r_pS1 := by subst hy₀; wram_simp
      r_arr := by subst hy₀; wram_simp
      r_len := by subst hy₀; wram_simp
      r_out := by subst hy₀; wram_simp
      r_cnt := by subst hy₀; wram_simp; rfl
      r_zero := by subst hy₀; wram_simp
      r_one := by subst hy₀; wram_simp
      mem := fun a _ => rfl
      pairs := fun k hk => absurd hk (Nat.not_lt_zero _)
      fr := by subst hy₀; wram_simp; omega }
  have ei₀ : y₀.regs ei = 0 := by subst hy₀; wram_simp
  have F₀e : y₀.regs frontier = f + 1 + 2 * n := by subst hy₀; wram_simp; omega
  have hLf : x.regs res + 1 + 3 * L.length ≤ f := hq
  let PE : ℕ → Data (52 + bk Ca Ce) → Prop := fun ix z =>
    SInv Ca Ce w x y₀ S (x.regs res) n f L.length (schAfter act (rel c) S L ix) z ∧
      z.regs frontier ≤ f + 1 + 2 * n + (schAfter act (rel c) S L ix).length * schEntryAlloc N P
  have hPE0 : PE (y₀.regs ei) y₀ := by
    rw [ei₀]
    refine ⟨by simpa [schAfter] using hI₀, ?_⟩
    rw [F₀e]; simp [schAfter]
  have hbodyE : ∀ z, PE (z.regs ei) z → z.regs ei < L.length →
      ∃ z', ExecWithin w (schEntryBody Ca Ce) z z'
          (schEntryTime Ca Ce N S.length (RC.size c) s₀ L.length P) ∧
        PE (z.regs ei + 1) z' ∧ z'.regs ei = z.regs ei + 1 := by
    intro z hz hlt
    obtain ⟨ix, hix⟩ : ∃ ix, z.regs ei = ix := ⟨_, rfl⟩
    rw [hix] at hz hlt ⊢
    obtain ⟨hzI, hzbud⟩ := hz
    have hlenA : (schAfter act (rel c) S L ix).length = ix * S.length :=
      length_schAfter L hlt.le
    have hzm : ∀ a < f, z.mem a = y₀.mem a := fun a ha => hzI.mem a (by omega)
    have c1 : z.mem (x.regs res + 1 + 3 * ix) = y₀.mem (x.regs res + 1 + 3 * ix) := hzm _ (by omega)
    have c2 : z.mem (x.regs res + 2 + 3 * ix) = y₀.mem (x.regs res + 2 + 3 * ix) := hzm _ (by omega)
    have c3 : z.mem (x.regs res + 3 + 3 * ix) = y₀.mem (x.regs res + 3 + 3 * ix) := hzm _ (by omega)
    have hfF : Fits w f := hfit.of_le (by omega)
    have f1 : Fits w (ix + ix + ix) := hfF.of_le (by omega)
    have f2 : Fits w (x.regs res + (ix + ix + ix) + 1) := hfF.of_le (by omega)
    have f3 : Fits w (x.regs res + 1 + 3 * ix + 1) := hfF.of_le (by omega)
    have f4 : Fits w (x.regs res + 2 + 3 * ix + 1) := hfF.of_le (by omega)
    have f5 : Fits w (ix + 1) := hfF.of_le (by omega)
    have e1 : x.regs res + (ix + ix + ix) + 1 = x.regs res + 1 + 3 * ix := by omega
    have e2 : x.regs res + 1 + 3 * ix + 1 = x.regs res + 2 + 3 * ix := by omega
    have e3 : x.regs res + 2 + 3 * ix + 1 = x.regs res + 3 + 3 * ix := by omega
    unfold schEntryBody
    wram_exec [hix, hzI.r_arr, hzI.r_one, hzI.r_zero, e1, e2, e3, c1, c2, c3]
    refine WP.name fun z₁ hz₁ => ?_
    have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
    have kz₁ : ∀ j : Fin (52 + bk Ca Ce), j ≠ ad → j ≠ pt → j ≠ pprog → j ≠ pperm → j ≠ si →
        z₁.regs j = z.regs j := by
      intro j h₁ h₂ h₃ h₄ h₅; subst hz₁; wram_simp
    have si₁ : z₁.regs si = 0 := by subst hz₁; wram_simp
    let PG : ℕ → Data (52 + bk Ca Ce) → Prop := fun i z' =>
      SInv Ca Ce w x y₀ S (x.regs res) n f L.length
        (schAfter act (rel c) S L ix ++ (List.range i).map (schPair act (rel c) S L L[ix])) z' ∧
        z'.regs frontier ≤ f + 1 + 2 * n +
          (schAfter act (rel c) S L ix ++ (List.range i).map (schPair act (rel c) S L L[ix])).length *
            schEntryAlloc N P ∧
        ∀ j ∈ [ei, pt, pprog, pperm], z'.regs j = z₁.regs j
    have hPG0 : PG (z₁.regs si) z₁ := by
      rw [si₁]
      refine ⟨?_, ?_, fun j _ => rfl⟩
      · simp only [List.range_zero, List.map_nil, List.append_nil]
        exact ⟨by rw [kz₁ pS (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzI.r_pS,
          by rw [kz₁ pc (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzI.r_pc,
          by rw [kz₁ nn (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzI.r_nn,
          by rw [kz₁ beta (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzI.r_beta,
          by rw [kz₁ half (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzI.r_half,
          by rw [kz₁ ns (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzI.r_ns,
          by rw [kz₁ pS1 (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzI.r_pS1,
          by rw [kz₁ arr (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzI.r_arr,
          by rw [kz₁ len (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzI.r_len,
          by rw [kz₁ out (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzI.r_out,
          by rw [kz₁ cnt (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzI.r_cnt,
          by rw [kz₁ zero (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzI.r_zero,
          by rw [kz₁ one (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzI.r_one,
          fun a ha => by rw [em₁]; exact hzI.mem a ha,
          by rw [kz₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp), em₁];
             exact hzI.pairs,
          by rw [kz₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hzI.fr⟩
      · simp only [List.range_zero, List.map_nil, List.append_nil]
        rw [kz₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact hzbud
    have pt₁ : z₁.regs pt = y₀.mem (x.regs res + 1 + 3 * ix) := by subst hz₁; wram_simp
    have pp₁ : z₁.regs pprog = y₀.mem (x.regs res + 2 + 3 * ix) := by subst hz₁; wram_simp
    have pm₁ : z₁.regs pperm = y₀.mem (x.regs res + 3 + 3 * ix) := by subst hz₁; wram_simp
    have hbodyG : ∀ z', PG (z'.regs si) z' → z'.regs si < S.length →
        ∃ z'', ExecWithin w (schTask Ca Ce) z' z'' (schTaskTime Ca Ce N (RC.size c) s₀ L.length P) ∧
          PG (z'.regs si + 1) z'' ∧ z''.regs si = z'.regs si + 1 := by
      intro z' hz' hlt'
      obtain ⟨i, hi⟩ : ∃ i, z'.regs si = i := ⟨_, rfl⟩
      rw [hi] at hz' hlt' ⊢
      obtain ⟨hI', hbud', hk'⟩ := hz'
      have hkk := hk'
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hkk
      obtain ⟨zei, zpt, zpp, zpm⟩ := hkk
      have hlenO : (schAfter act (rel c) S L ix ++
          (List.range i).map (schPair act (rel c) S L L[ix])).length = ix * S.length + i := by
        rw [List.length_append, hlenA, List.length_map, List.length_range]
      have hlt'' : ix * S.length + i < n := by
        have : (ix + 1) * S.length ≤ L.length * S.length := Nat.mul_le_mul_right _ hlt
        rw [Nat.succ_mul] at this
        omega
      obtain ⟨z'', hz'', hI'', hsi'', hbud'', hk''⟩ := schTask_exec Ca Ce hw (x := x) (y₀ := y₀)
        (f := f) (L := L) (ℓ := L.length) le_rfl (hS₀.mono le_rfl) (RC.mono hc₀ le_rfl)
        (hL₀.mono le_rfl) le_rfl hP hsz (by rw [hlenO]; exact hlt'') z' hI' hlt
        (by rw [zpt, pt₁]) (by rw [zpp, pp₁]) (by rw [zpm, pm₁]) hi hlt'
        (hcl _ (List.getElem_mem hlt) i hlt') (by rw [hlenO] at hbud' ⊢; exact hbud')
        (hfit.of_le (by rw [hAl]; omega))
      refine ⟨z'', hz'', ⟨?_, ?_, fun j hj => by rw [hk'' j hj, hk' j hj]⟩, hsi''⟩
      · rw [map_range_succ_schPair, ← List.append_assoc]
        exact hI''
      · rw [map_range_succ_schPair, ← List.append_assoc, List.length_append, List.length_singleton]
        exact hbud''
    obtain ⟨z₂, hz₂, ⟨hI₂, hbud₂, hk₂⟩, -⟩ := ExecWithin.loop_count (index := si) (limit := ns)
      (body := schTask Ca Ce) (N := S.length)
      (T := schTaskTime Ca Ce N (RC.size c) s₀ L.length P) PG (fun z' hz' => hz'.1.r_ns) hbodyG
      (by rw [si₁]; exact Nat.zero_le _) hPG0
    rw [si₁, Nat.sub_zero] at hz₂
    refine WP.of_execWithin hz₂ ?_
    rw [← schAfter_succ L hlt] at hI₂ hbud₂
    have zei₂ : z₂.regs ei = ix := by
      rw [hk₂ ei (by simp), kz₁ ei (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hix
    have zone₂ : z₂.regs one = 1 := hI₂.r_one
    wram_exec [zei₂, zone₂]
    generalize hz' : z₂.set ei (ix + 1) = z'
    have k' : ∀ j : Fin (52 + bk Ca Ce), j ≠ ei → z'.regs j = z₂.regs j := by
      intro j h₁; rw [← hz']; wram_simp
    have em' : z'.mem = z₂.mem := by rw [← hz']; rfl
    have hpairs' : PairsAt w z'.mem (f + 1) (f + 1 + 2 * n) (z'.regs frontier)
        (schAfter act (rel c) S L (ix + 1)) := by
      rw [k' frontier (by simp), em']; exact hI₂.pairs
    have hfr' : f + 1 + 2 * n ≤ z'.regs frontier := by rw [k' frontier (by simp)]; exact hI₂.fr
    have hbud' : z'.regs frontier ≤ f + 1 + 2 * n +
        (schAfter act (rel c) S L (ix + 1)).length * schEntryAlloc N P := by
      rw [k' frontier (by simp)]; exact hbud₂
    have hei' : z'.regs ei = ix + 1 := by rw [← hz']; wram_simp
    refine ⟨by unfold schEntryTime; omega, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun a ha => by rw [em']; exact hI₂.mem a ha, hpairs', hfr'⟩, hbud'⟩, hei'⟩
    · rw [k' pS (by simp)]; exact hI₂.r_pS
    · rw [k' pc (by simp)]; exact hI₂.r_pc
    · rw [k' nn (by simp)]; exact hI₂.r_nn
    · rw [k' beta (by simp)]; exact hI₂.r_beta
    · rw [k' half (by simp)]; exact hI₂.r_half
    · rw [k' ns (by simp)]; exact hI₂.r_ns
    · rw [k' pS1 (by simp)]; exact hI₂.r_pS1
    · rw [k' arr (by simp)]; exact hI₂.r_arr
    · rw [k' len (by simp)]; exact hI₂.r_len
    · rw [k' out (by simp)]; exact hI₂.r_out
    · rw [k' cnt (by simp)]; exact hI₂.r_cnt
    · rw [k' zero (by simp)]; exact hI₂.r_zero
    · rw [k' one (by simp)]; exact hI₂.r_one
  obtain ⟨z, hz, ⟨hI, hbud⟩, -⟩ := ExecWithin.loop_count (index := ei) (limit := len)
    (body := schEntryBody Ca Ce) (N := L.length)
    (T := schEntryTime Ca Ce N S.length (RC.size c) s₀ L.length P) PE
    (fun z hz => hz.1.r_len) hbodyE (by rw [ei₀]; exact Nat.zero_le _) hPE0
  rw [ei₀, Nat.sub_zero] at hz
  refine WP.of_execWithin hz ?_
  rw [schAfter_length] at hI hbud
  have hlenS : (actSchreierOf act (rel c) S L).length = n := by
    rw [← schAfter_length, length_schAfter L le_rfl]
  have hpairs := hI.pairs
  have hzm : ∀ a < f, z.mem a = x.mem a := fun a ha => by rw [hI.mem a (by omega), hm₀ a ha]
  refine ⟨by unfold schTime; omega, ⟨by rw [hI.r_out, hlenS]; exact hI.fr, by
      rw [hI.r_out, hI.mem f (by omega), y₀f, hlenS], fun k hk => ?_⟩, hI.r_out, ?_, hzm,
    hI.r_pS, hI.r_pc, hI.r_nn, hI.r_beta, hI.r_half⟩
  · obtain ⟨-, h2, -, h4⟩ := hpairs k hk
    rw [hI.r_out]
    refine ⟨h2, ?_⟩
    rw [show f + 2 + 2 * k = f + 1 + 2 * k + 1 by omega]
    exact h4
  · rw [hlenS] at hbud
    rw [hAl]
    omega

/-! #### The orbit and its Schreier generators -/

/-- **The orbit search followed by the Schreier phase** (refines `actSchreier`). -/
def stabProgram (Ca : ActCode R act) (Ce : EqvCode R RC rel) : Code .standard (52 + bk Ca Ce) :=
  ram[ ⟪program Ca Ce⟫; ⟪schPhase Ca Ce⟫ ]

/-- The instruction bound of `stabProgram`, for an orbit of `ℓ` points. -/
def stabTime (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns cs s ℓ : ℕ) : ℕ :=
  time Ca Ce N ns cs s ℓ + schTime Ca Ce N ns cs s ℓ (2 * ℓ)

/-- The cells used by `stabProgram`. -/
def stabAlloc (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns cs s ℓ : ℕ) : ℕ :=
  alloc Ca Ce N cs s ℓ + schAlloc Ca Ce N cs s (ℓ * ns) (2 * ℓ)

/-- **The Schreier generators of the orbit on the word RAM** (refines
`actSchreier act (rel c) S x₀ fuel`). Under the hypotheses of `exec` and the closedness of the
orbit list (`hcl`; `actOrbit_closed` under `ActSpec`), the program writes the Schreier generators
with their programs over `S` (`PermProgListAt`) at the address in `out`, within `stabTime … ℓ`
instructions for `ℓ` the length of the orbit list. -/
theorem stabExec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (52 + bk Ca Ce)) {N f : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N} {x₀ : X N}
    {fuel : ℕ} (hf : x.regs frontier = f) (hn : x.regs nn = N) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hS : PermListAt w x.mem (x.regs pS) S f)
    (hx₀ : R.At w x.mem (x.regs px0) x₀ f) (hc : RC.At w x.mem (x.regs pc) c f)
    (hfuel : ∀ j, ActProductive act (rel c) S [(x₀, [])] j → j < fuel)
    (hcl : ∀ e ∈ actOrbit act (rel c) S x₀ fuel, ∀ (i : ℕ) (hi : i < S.length),
      ∃ e' ∈ actOrbit act (rel c) S x₀ fuel, rel c (act S[i] e.1) e'.1 = true)
    (hfit : Fits w (f + stabAlloc Ca Ce N S.length (RC.size c) (R.size x₀)
      (actOrbit act (rel c) S x₀ fuel).length)) :
    ∃ y, ExecWithin w (stabProgram Ca Ce) x y (stabTime Ca Ce N S.length (RC.size c)
        (R.size x₀) (actOrbit act (rel c) S x₀ fuel).length) ∧
      PermProgListAt w y.mem (y.regs out) (actSchreier act (rel c) S x₀ fuel) (y.regs frontier) ∧
      f ≤ y.regs out ∧
      y.regs frontier ≤ f + stabAlloc Ca Ce N S.length (RC.size c) (R.size x₀)
        (actOrbit act (rel c) S x₀ fuel).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs pc = x.regs pc ∧
      y.regs nn = N ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hSA : stabAlloc Ca Ce N S.length (RC.size c) (R.size x₀)
      (actOrbit act (rel c) S x₀ fuel).length =
      alloc Ca Ce N (RC.size c) (R.size x₀) (actOrbit act (rel c) S x₀ fuel).length +
        schAlloc Ca Ce N (RC.size c) (R.size x₀)
          ((actOrbit act (rel c) S x₀ fuel).length * S.length)
          (2 * (actOrbit act (rel c) S x₀ fuel).length) := rfl
  have hST : stabTime Ca Ce N S.length (RC.size c) (R.size x₀)
      (actOrbit act (rel c) S x₀ fuel).length =
      time Ca Ce N S.length (RC.size c) (R.size x₀) (actOrbit act (rel c) S x₀ fuel).length +
        schTime Ca Ce N S.length (RC.size c) (R.size x₀) (actOrbit act (rel c) S x₀ fuel).length
          (2 * (actOrbit act (rel c) S x₀ fuel).length) := rfl
  obtain ⟨y₁, hy₁, hL₁, hlo₁, hhi₁, hm₁, hpS₁, hpx₁, hpc₁, hnn₁, hbeta₁, hhalf₁⟩ :=
    exec Ca Ce hw x hf hn hbeta hhalf hS hx₀ hc hfuel (hfit.of_le (by rw [hSA]; omega))
  have hok := actOK_actOrbit (act := act (N := N)) (r := rel c) (S := S) (sz := R.size)
    (fun g p => Ca.size_act g p) x₀ fuel
  obtain ⟨y₂, hy₂, hP₂, hout₂, hhi₂, hm₂, hpS₂, hpc₂, hnn₂, hbeta₂, hhalf₂⟩ :=
    schExec Ca Ce hw y₁ (f := y₁.regs frontier) (L := actOrbit act (rel c) S x₀ fuel)
      (s₀ := R.size x₀) (P := 2 * (actOrbit act (rel c) S x₀ fuel).length) rfl hnn₁ hbeta₁ hhalf₁
      (by rw [hpS₁]; exact (hS.mono_mem fun a ha => hm₁ a ha).mono hlo₁)
      (by rw [hpc₁]; exact RC.mono (RC.mono_mem hc fun a ha => hm₁ a ha) hlo₁) hL₁
      hok.prog_le_length hok.size hcl (hfit.of_le (by rw [hSA]; omega))
  refine ⟨y₂, (hy₁.seq hy₂).mono (by rw [hST]), hP₂, by omega, by rw [hSA]; omega,
    fun a ha => by rw [hm₂ a (by omega), hm₁ a ha], by rw [hpS₂, hpS₁], by rw [hpc₂, hpc₁],
    hnn₂, hbeta₂, hhalf₂⟩

end ActOrbitW


/-! ### Assignments: lists of pairs of permutations -/

section PairRepr

variable {w : ℕ} {m m' : ℕ → ℕ} {N : ℕ}

/-- **A list of pairs of permutations** (an assignment `(pᵢ)ᵢ`) at `q`: the cell `q` holds the
length, and the cells `q + 1 + 2k`, `q + 2 + 2k` pointers to the two permutations of pair `k`
(`PermAt`), all below `f`. -/
def PairListAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {N : ℕ}
    (l : List (Equiv.Perm (Fin N) × Equiv.Perm (Fin N))) (f : ℕ) : Prop :=
  q + 1 + 2 * l.length ≤ f ∧ m q = l.length ∧
    ∀ k (hk : k < l.length), PermAt w m (m (q + 1 + 2 * k)) l[k].1 f ∧
      PermAt w m (m (q + 2 + 2 * k)) l[k].2 f

/-- **Frame.** A list of pairs below `f` stays valid when memory below `f` is unchanged. -/
theorem PairListAt.mono_mem {q f : ℕ} {l : List (Equiv.Perm (Fin N) × Equiv.Perm (Fin N))}
    (h : PairListAt w m q l f) (hm : ∀ a < f, m' a = m a) : PairListAt w m' q l f := by
  obtain ⟨hq, hlen, hl⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm _ (by omega), hm (q + 2 + 2 * k) (by omega)]
  exact ⟨(hl k hk).1.mono_mem hm, (hl k hk).2.mono_mem hm⟩

/-- Raising the bound keeps a list of pairs valid. -/
theorem PairListAt.mono {q f f' : ℕ} {l : List (Equiv.Perm (Fin N) × Equiv.Perm (Fin N))}
    (h : PairListAt w m q l f) (hf : f ≤ f') : PairListAt w m q l f' :=
  ⟨h.1.trans hf, h.2.1, fun k hk => ⟨(h.2.2 k hk).1.mono hf, (h.2.2 k hk).2.mono hf⟩⟩

end PairRepr

/-- Points: assignments, as lists of pairs of permutations (`PairListAt`), of size their
length. -/
def pairRep : PtRep (fun N => List (Equiv.Perm (Fin N) × Equiv.Perm (Fin N))) where
  At w m p l f := PairListAt w m p l f
  mono_mem h hm := h.mono_mem hm
  mono h hf := h.mono hf
  size l := l.length

/-- Contexts: lists of permutations (`PermListAt`), of size their length. -/
def permListRep : PtRep (fun N => List (Equiv.Perm (Fin N))) where
  At w m p l f := PermListAt w m p l f
  mono_mem h hm := h.mono_mem hm
  mono h hf := h.mono hf
  size l := l.length

/-! ### The action on assignments: `conjPairs` -/

namespace ConjPairsW

/-- Input: the address of `g` (`PermAt`; preserved). -/
abbrev pg : Fin 28 := 0
/-- Input: the address of the assignment `l` (`PairListAt`; preserved). -/
abbrev px : Fin 28 := 1
/-- Input: the degree (not used; preserved). -/
abbrev nn : Fin 28 := 2
/-- Holds `radix w` (not used; preserved). -/
abbrev beta : Fin 28 := 3
/-- Holds `w / 2` (not used; preserved). -/
abbrev half : Fin 28 := 4
/-- The frontier. -/
abbrev frontier : Fin 28 := 5
/-- Output: the address of `conjPairs g l`. -/
abbrev res : Fin 28 := 6
/-- The address of `g⁻¹`. -/
abbrev ginv : Fin 28 := 7
/-- Loop index. -/
abbrev kk : Fin 28 := 8
/-- The length of `l`. -/
abbrev nl : Fin 28 := 9
/-- Address scratch. -/
abbrev ad : Fin 28 := 10
/-- Scratch. -/
abbrev t : Fin 28 := 11
/-- Constant one. -/
abbrev one : Fin 28 := 12
/-- The address of the permutation being conjugated. -/
abbrev a : Fin 28 := 13
/-- The address of the conjugate. -/
abbrev tmp : Fin 28 := 14
/-- Bank register: first operand of `PermMul`, `PermInv`. -/
abbrev bPa : Fin 28 := 16
/-- Bank register: second operand of `PermMul`. -/
abbrev bPb : Fin 28 := 17
/-- Bank register: frontier. -/
abbrev bFr : Fin 28 := 18
/-- Bank register: result. -/
abbrev bRes : Fin 28 := 19

/-- The bank of `PermMul` and `PermInv`: register `j` is register `16 + j`. -/
def cbank (j : Fin 12) : Fin 28 := ⟨16 + j.val, by have := j.2; omega⟩

/-- The bank is injective. -/
theorem cbank_injective : cbank.Injective := by
  intro i j h
  have := congrArg Fin.val h
  simp only [cbank] at this
  exact Fin.ext (by omega)

/-- The bank misses the registers below `16`. -/
theorem cbank_ne (j : Fin 12) (i : Fin 28) (hi : i.val < 16) : cbank j ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [cbank] at this
  omega

/-- `g * σ * g⁻¹` for `σ` at `a` (two products, `PermMul`); the result in `tmp`. -/
def conjSeq : Code .standard 28 := ram[
  bPa ← pg; bPb ← a; bFr ← frontier; ⟪PermMul.program.rename cbank⟫; tmp ← bRes;
  frontier ← bFr; bPa ← tmp; bPb ← ginv; bFr ← frontier; ⟪PermMul.program.rename cbank⟫;
  tmp ← bRes; frontier ← bFr ]

/-- One pair: the conjugates of its two permutations, written to the output array. -/
def body : Code .standard 28 := ram[
  ad ← kk + kk; ad ← px + ad; ad ← ad + one; a ← *ad; ⟪conjSeq⟫;
  ad ← kk + kk; ad ← res + ad; ad ← ad + one; *ad ← tmp;
  ad ← kk + kk; ad ← px + ad; ad ← ad + one; ad ← ad + one; a ← *ad; ⟪conjSeq⟫;
  ad ← kk + kk; ad ← res + ad; ad ← ad + one; ad ← ad + one; *ad ← tmp;
  kk ← kk + one ]

/-- All pairs. -/
def loop : Code .standard 28 := .loop (.lt kk nl) body

/-- `g⁻¹` (`PermInv`), the output array (length, then `2 |l|` pointers), and the pairs. -/
def program : Code .standard 28 := ram[
  one ← #1; nl ← *px; bPa ← pg; bFr ← frontier; ⟪PermInv.program.rename cbank⟫;
  ginv ← bRes; frontier ← bFr; res ← frontier; *res ← nl; t ← nl + nl; frontier ← res + one;
  frontier ← frontier + t; kk ← #0; ⟪loop⟫ ]

/-- The instruction bound for degree `N` and `s` pairs (it also bounds the cells written). -/
def time (N s : ℕ) : ℕ := s * (4 * PermMul.time N + 41) + PermInv.time N + 14

/-- **A conjugate.** With `g` at `pg`, `σ` at `a`, `g⁻¹` at `ginv` below the frontier `F`,
`conjSeq` writes `g * σ * g⁻¹` above `F` (its address in `tmp`), within `2 (9N + 11) + 10`
instructions; memory below `F` and the registers below `16` other than `tmp`, `frontier` are
unchanged. -/
theorem conjSeq_exec {w : ℕ} (y : Data 28) {N F : ℕ} {g σ : Equiv.Perm (Fin N)}
    (hF : y.regs frontier = F) (hg : PermAt w y.mem (y.regs pg) g F)
    (hσ : PermAt w y.mem (y.regs a) σ F) (hgi : PermAt w y.mem (y.regs ginv) g⁻¹ F)
    (hfit : Fits w (F + 2 * (N + 1))) :
    ∃ z, ExecWithin w conjSeq y z (2 * PermMul.time N + 10) ∧
      PermAt w z.mem (z.regs tmp) (g * σ * g⁻¹) (z.regs frontier) ∧ F ≤ z.regs tmp ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + 2 * (N + 1) ∧
      (∀ c < F, z.mem c = y.mem c) ∧
      ∀ j : Fin 28, j.val < 16 → j ≠ tmp → j ≠ frontier → z.regs j = y.regs j := by
  unfold conjSeq
  wram_exec [hF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : ∀ j : Fin 28, j.val < 16 → y₁.regs j = y.regs j := by
    intro j hj
    have n₁ : j ≠ bPa := fun h => by subst h; simp at hj
    have n₂ : j ≠ bPb := fun h => by subst h; simp at hj
    have n₃ : j ≠ bFr := fun h => by subst h; simp at hj
    subst hy₁
    wram_simp
  wram_call (PermMul.exec (y₁.comap cbank) (f := F) (σ := g) (τ := σ)
      (by show y₁.regs bFr = F; subst hy₁; wram_simp)
      (by show PermAt w y₁.mem (y₁.regs bPa) g F; rw [em₁]; subst hy₁; wram_simp; exact hg)
      (by show PermAt w y₁.mem (y₁.regs bPb) σ F; rw [em₁]; subst hy₁; wram_simp; exact hσ)
      (hfit.of_le (by unfold PermMul.alloc; omega)))
    renamed cbank_injective with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  have r₂ : y₂.regs bRes = F := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs bFr = F' := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem F (g * σ) F₂ := by rw [← hF₂]; exact hP₂
  have hhi₂' : F₂ ≤ F + PermMul.alloc N := by rw [← hF₂]; exact hhi₂
  have hlo₂ : F + 1 + N ≤ F₂ := hP₂'.1
  have k₂ : ∀ j : Fin 28, j.val < 16 → y₂.regs j = y.regs j := fun j hj =>
    (hout₂ j fun i => cbank_ne i j hj).trans (k₁ j hj)
  have m₂ : ∀ c < F, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have gi₂ : y₂.regs ginv = y.regs ginv := k₂ ginv (by decide)
  wram_exec [r₂, hF₂, gi₂]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have k₃ : ∀ j : Fin 28, j.val < 16 → j ≠ tmp → j ≠ frontier → y₃.regs j = y.regs j := by
    intro j hj h₁ h₂
    have n₁ : j ≠ bPa := fun h => by subst h; simp at hj
    have n₂ : j ≠ bPb := fun h => by subst h; simp at hj
    have n₃ : j ≠ bFr := fun h => by subst h; simp at hj
    rw [← k₂ j hj]
    subst hy₃
    wram_simp
  wram_call (PermMul.exec (y₃.comap cbank) (f := F₂) (σ := g * σ) (τ := g⁻¹)
      (by show y₃.regs bFr = F₂; subst hy₃; wram_simp)
      (by show PermAt w y₃.mem (y₃.regs bPa) (g * σ) F₂; rw [em₃]; subst hy₃; wram_simp
          exact hP₂')
      (by show PermAt w y₃.mem (y₃.regs bPb) g⁻¹ F₂; rw [em₃]; subst hy₃; wram_simp
          exact (hgi.mono_mem m₂).mono (by omega))
      (hfit.of_le (by unfold PermMul.alloc at *; omega)))
    renamed cbank_injective with y₄ ⟨⟨hres₄, hP₄, hhi₄, hmem₄, -, -⟩, hout₄⟩
  have r₄ : y₄.regs bRes = F₂ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs bFr = F' := ⟨_, rfl⟩
  have hP₄' : PermAt w y₄.mem F₂ (g * σ * g⁻¹) F₄ := by rw [← hF₄]; exact hP₄
  have hhi₄' : F₄ ≤ F₂ + PermMul.alloc N := by rw [← hF₄]; exact hhi₄
  have hlo₄ : F₂ + 1 + N ≤ F₄ := hP₄'.1
  have k₄ : ∀ j : Fin 28, j.val < 16 → j ≠ tmp → j ≠ frontier → y₄.regs j = y.regs j :=
    fun j hj h₁ h₂ => (hout₄ j fun i => cbank_ne i j hj).trans (k₃ j hj h₁ h₂)
  have m₄ : ∀ c < F, y₄.mem c = y.mem c := fun c hc => by
    rw [hmem₄ c (by omega), em₃, m₂ c hc]
  wram_exec [r₄, hF₄]
  refine ⟨by wram_simp; exact hP₄', by wram_simp; omega, by wram_simp; omega,
    by wram_simp; unfold PermMul.alloc at *; omega, fun c hc => by wram_simp; exact m₄ c hc,
    fun j hj h₁ h₂ => by wram_simp; exact k₄ j hj h₁ h₂⟩

/-- The conjugates of the first `k` pairs of `l`, written at `A + 1`, `A + 2`, … with their
blocks in `[lo, F)`. -/
def Cells (w : ℕ) (m : ℕ → ℕ) (A lo F : ℕ) {N : ℕ} (g : Equiv.Perm (Fin N))
    (l : List (Equiv.Perm (Fin N) × Equiv.Perm (Fin N))) (k : ℕ) : Prop :=
  ∀ j (_ : j < k) (hjl : j < l.length), lo ≤ m (A + 1 + 2 * j) ∧
    PermAt w m (m (A + 1 + 2 * j)) (g * l[j].1 * g⁻¹) F ∧ lo ≤ m (A + 2 + 2 * j) ∧
    PermAt w m (m (A + 2 + 2 * j)) (g * l[j].2 * g⁻¹) F

/-- **Frame for the written conjugates.** -/
theorem Cells.frame {w : ℕ} {m m' : ℕ → ℕ} {A lo F F' N : ℕ} {g : Equiv.Perm (Fin N)}
    {l : List (Equiv.Perm (Fin N) × Equiv.Perm (Fin N))} {k : ℕ} (h : Cells w m A lo F g l k)
    (hcells : ∀ c, A + 1 ≤ c → c < A + 1 + 2 * k → m' c = m c)
    (hdyn : ∀ c, lo ≤ c → c < F → m' c = m c) (hF : F ≤ F') : Cells w m' A lo F' g l k := by
  intro j hj hjl
  obtain ⟨h1, h2, h3, h4⟩ := h j hj hjl
  have e1 : m' (A + 1 + 2 * j) = m (A + 1 + 2 * j) := hcells _ (by omega) (by omega)
  have e2 : m' (A + 2 + 2 * j) = m (A + 2 + 2 * j) := hcells _ (by omega) (by omega)
  refine ⟨by rw [e1]; exact h1, ?_, by rw [e2]; exact h3, ?_⟩
  · rw [e1]
    exact (h2.frame fun c hc₁ hc₂ => hdyn c (by omega) (by have := h2.1; omega)).mono hF
  · rw [e2]
    exact (h4.frame fun c hc₁ hc₂ => hdyn c (by omega) (by have := h4.1; omega)).mono hF

/-- The instruction bound of one pair. -/
def bodyTime (N : ℕ) : ℕ := 4 * PermMul.time N + 39

set_option maxHeartbeats 1000000 in
/-- **One pair.** -/
theorem body_step {w : ℕ} {x : Data 28} {N f : ℕ} {g : Equiv.Perm (Fin N)}
    {l : List (Equiv.Perm (Fin N) × Equiv.Perm (Fin N))}
    (hl : PairListAt w x.mem (x.regs px) l f) {A Gi : ℕ} (hAf : f ≤ A)
    (hfit : Fits w (A + 1 + 2 * l.length + l.length * (4 * (N + 1))))
    (y : Data 28) {k : ℕ} (hk : y.regs kk = k) (hkl : k < l.length)
    (hpx : y.regs px = x.regs px) (hpg : PermAt w y.mem (y.regs pg) g f)
    (hgi : y.regs ginv = Gi) (hGi : PermAt w y.mem Gi g⁻¹ A) (hres : y.regs res = A)
    (hone : y.regs one = 1) (hmem : ∀ c < f, y.mem c = x.mem c)
    (hcells : Cells w y.mem A (A + 1 + 2 * l.length) (y.regs frontier) g l k)
    (hF₁ : A + 1 + 2 * l.length ≤ y.regs frontier)
    (hF₂ : y.regs frontier ≤ A + 1 + 2 * l.length + k * (4 * (N + 1))) :
    ∃ z, ExecWithin w body y z (bodyTime N) ∧ z.regs kk = k + 1 ∧
      Cells w z.mem A (A + 1 + 2 * l.length) (z.regs frontier) g l (k + 1) ∧
      A + 1 + 2 * l.length ≤ z.regs frontier ∧
      z.regs frontier ≤ A + 1 + 2 * l.length + (k + 1) * (4 * (N + 1)) ∧
      (∀ c < A + 1, z.mem c = y.mem c) ∧
      ∀ j : Fin 28, j.val < 16 → j ≠ ad → j ≠ a → j ≠ tmp → j ≠ frontier → j ≠ kk →
        z.regs j = y.regs j := by
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hcells hF₁ hF₂
  have hlq := hl.1
  obtain ⟨hq1, hq2⟩ := hl.2.2 k hkl
  have hK : k * (4 * (N + 1)) + 4 * (N + 1) ≤ l.length * (4 * (N + 1)) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hkl
  have hfF : Fits w (F + 4 * (N + 1)) := hfit.of_le (by omega)
  have hfA : Fits w (A + 1 + 2 * l.length) := hfit.of_le (by omega)
  have f1 : Fits w (k + k) := hfA.of_le (by omega)
  have f2 : Fits w (x.regs px + (k + k)) := hfA.of_le (by omega)
  have f3 : Fits w (x.regs px + (k + k) + 1) := hfA.of_le (by omega)
  have f4 : Fits w (x.regs px + 1 + 2 * k + 1) := hfA.of_le (by omega)
  have f5 : Fits w (A + (k + k)) := hfA.of_le (by omega)
  have f6 : Fits w (A + (k + k) + 1) := hfA.of_le (by omega)
  have f7 : Fits w (A + 1 + 2 * k + 1) := hfA.of_le (by omega)
  have f8 : Fits w (k + 1) := hfA.of_le (by omega)
  have e1 : x.regs px + (k + k) + 1 = x.regs px + 1 + 2 * k := by omega
  have e2 : x.regs px + 1 + 2 * k + 1 = x.regs px + 2 + 2 * k := by omega
  have e3 : A + (k + k) + 1 = A + 1 + 2 * k := by omega
  have e4 : A + 1 + 2 * k + 1 = A + 2 + 2 * k := by omega
  have hc1 : y.mem (x.regs px + 1 + 2 * k) = x.mem (x.regs px + 1 + 2 * k) := hmem _ (by omega)
  have hc2 : y.mem (x.regs px + 2 + 2 * k) = x.mem (x.regs px + 2 + 2 * k) := hmem _ (by omega)
  unfold body
  wram_exec [hk, hpx, hone, e1, hc1]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : ∀ j : Fin 28, j ≠ ad → j ≠ a → y₁.regs j = y.regs j := by
    intro j h₁ h₂; subst hy₁; wram_simp
  obtain ⟨z₁, hz₁, hP₁, hlo₁, hF₁', hhi₁, hm₁, hk₁⟩ := conjSeq_exec y₁ (F := F) (g := g)
    (σ := l[k].1) (by rw [k₁ frontier (by decide) (by decide), hF])
    (by rw [k₁ pg (by decide) (by decide), em₁]; exact hpg.mono (by omega))
    (by
      have e : y₁.regs a = x.mem (x.regs px + 1 + 2 * k) := by subst hy₁; wram_simp
      rw [e, em₁]
      exact (hq1.mono_mem hmem).mono (by omega))
    (by rw [k₁ ginv (by decide) (by decide), hgi, em₁]; exact hGi.mono (by omega))
    (hfF.of_le (by omega))
  refine WP.of_execWithin hz₁ ?_
  obtain ⟨F₁, hF₁e⟩ : ∃ F', z₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁e] at hP₁ hF₁' hhi₁
  obtain ⟨T₁, hT₁⟩ : ∃ T, z₁.regs tmp = T := ⟨_, rfl⟩
  rw [hT₁] at hP₁ hlo₁
  have k₁' : ∀ j : Fin 28, j.val < 16 → j ≠ ad → j ≠ a → j ≠ tmp → j ≠ frontier →
      z₁.regs j = y.regs j := fun j hj h₁ h₂ h₃ h₄ => (hk₁ j hj h₃ h₄).trans (k₁ j h₁ h₂)
  have z₁kk : z₁.regs kk = k := (k₁' kk (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans hk
  have z₁res : z₁.regs res = A := (k₁' res (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans hres
  have z₁px : z₁.regs px = x.regs px := (k₁' px (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans hpx
  have z₁one : z₁.regs one = 1 := (k₁' one (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans hone
  have z₁c2 : z₁.mem (x.regs px + 2 + 2 * k) = x.mem (x.regs px + 2 + 2 * k) := by
    rw [hm₁ _ (by omega), em₁, hc2]
  wram_exec [z₁kk, z₁res, z₁one, e3, hT₁, z₁px, e1, e2, z₁c2]
  refine WP.name fun y₂ hy₂ => ?_
  have k₂ : ∀ j : Fin 28, j ≠ ad → j ≠ a → y₂.regs j = z₁.regs j := by
    intro j h₁ h₂; subst hy₂; wram_simp
  have hm₂ : ∀ c, c ≠ A + 1 + 2 * k → y₂.mem c = z₁.mem c := by
    intro c hc; subst hy₂; wram_simp
  have hm₂k : y₂.mem (A + 1 + 2 * k) = T₁ := by subst hy₂; wram_simp
  have hP₁' : PermAt w y₂.mem T₁ (g * l[k].1 * g⁻¹) F₁ :=
    hP₁.frame fun c hc₁ hc₂ => hm₂ c (by omega)
  obtain ⟨z₂, hz₂, hP₂, hlo₂, hF₂', hhi₂, hm₂', hk₂⟩ := conjSeq_exec y₂ (F := F₁) (g := g)
    (σ := l[k].2) (by rw [k₂ frontier (by decide) (by decide), hF₁e])
    (by
      rw [k₂ pg (by decide) (by decide), k₁' pg (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      exact (hpg.mono_mem fun c hc => by rw [hm₂ c (by omega), hm₁ c (by omega), em₁]).mono
        (by omega))
    (by
      have e : y₂.regs a = x.mem (x.regs px + 2 + 2 * k) := by subst hy₂; wram_simp
      rw [e]
      exact (hq2.mono_mem fun c hc => by rw [hm₂ c (by omega), hm₁ c (by omega), em₁,
        hmem c hc]).mono (by omega))
    (by
      rw [k₂ ginv (by decide) (by decide), k₁' ginv (by decide) (by decide) (by decide)
        (by decide) (by decide), hgi]
      exact (hGi.mono_mem fun c hc => by rw [hm₂ c (by omega), hm₁ c (by omega), em₁]).mono
        (by omega))
    (hfF.of_le (by omega))
  refine WP.of_execWithin hz₂ ?_
  obtain ⟨F₂, hF₂e⟩ : ∃ F', z₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₂e] at hP₂ hF₂' hhi₂
  obtain ⟨T₂, hT₂⟩ : ∃ T, z₂.regs tmp = T := ⟨_, rfl⟩
  rw [hT₂] at hP₂ hlo₂
  have k₂' : ∀ j : Fin 28, j.val < 16 → j ≠ ad → j ≠ a → j ≠ tmp → j ≠ frontier →
      z₂.regs j = y.regs j := fun j hj h₁ h₂ h₃ h₄ =>
    (hk₂ j hj h₃ h₄).trans ((k₂ j h₁ h₂).trans (k₁' j hj h₁ h₂ h₃ h₄))
  have z₂kk : z₂.regs kk = k := (k₂' kk (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans hk
  have z₂res : z₂.regs res = A := (k₂' res (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans hres
  have z₂one : z₂.regs one = 1 := (k₂' one (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans hone
  wram_exec [z₂kk, z₂res, z₂one, e3, e4, hT₂]
  generalize hz : ((((((z₂.set ad (k + k)).set ad (A + (k + k))).set ad (A + 1 + 2 * k)).set ad
    (A + 2 + 2 * k)).write (A + 2 + 2 * k) T₂).set kk (k + 1)) = z
  have kz : ∀ j : Fin 28, j ≠ kk → j ≠ ad → z.regs j = z₂.regs j := by
    intro j h₁ h₂; rw [← hz]; wram_simp
  have hmz : ∀ c, c ≠ A + 2 + 2 * k → z.mem c = z₂.mem c := by
    intro c hc; rw [← hz]; wram_simp
  have hmzk : z.mem (A + 2 + 2 * k) = T₂ := by rw [← hz]; wram_simp
  have zF : z.regs frontier = F₂ := by rw [kz frontier (by decide) (by decide), hF₂e]
  have hsm : (k + 1) * (4 * (N + 1)) = k * (4 * (N + 1)) + 4 * (N + 1) := by ring
  -- memory: below `F` only the two new cells changed
  have hmzF : ∀ c < F, c ≠ A + 1 + 2 * k → c ≠ A + 2 + 2 * k → z.mem c = y.mem c := by
    intro c hc h₁ h₂
    rw [hmz c h₂, hm₂' c (by omega), hm₂ c h₁, hm₁ c hc, em₁]
  refine ⟨by unfold bodyTime; omega, by rw [← hz]; wram_simp,
    ?_, by rw [zF]; omega, by rw [zF]; omega, fun c hc => ?_,
    fun j hj h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · intro j hj hjl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨h1, h2, h3, h4⟩ := hcells j hj hjl
      have c1 : z.mem (A + 1 + 2 * j) = y.mem (A + 1 + 2 * j) := hmzF _ (by omega) (by omega)
        (by omega)
      have c2 : z.mem (A + 2 + 2 * j) = y.mem (A + 2 + 2 * j) := hmzF _ (by omega) (by omega)
        (by omega)
      refine ⟨by rw [c1]; exact h1, ?_, by rw [c2]; exact h3, ?_⟩
      · rw [c1, zF]
        exact (h2.frame fun c hc₁ hc₂ => hmzF c (by have := h2.1; omega) (by omega)
          (by omega)).mono (by omega)
      · rw [c2, zF]
        exact (h4.frame fun c hc₁ hc₂ => hmzF c (by have := h4.1; omega) (by omega)
          (by omega)).mono (by omega)
    · have c1 : z.mem (A + 1 + 2 * j) = T₁ := by
        rw [hmz _ (by omega), hm₂' _ (by omega), hm₂k]
      refine ⟨by rw [c1]; omega, ?_, by rw [hmzk]; omega, ?_⟩
      · rw [c1, zF]
        exact (hP₁'.frame fun c hc₁ hc₂ => by
          rw [hmz c (by have := hP₁'.1; omega), hm₂' c (by have := hP₁'.1; omega)]).mono
          (by omega)
      · rw [hmzk, zF]
        exact hP₂.frame fun c hc₁ hc₂ => hmz c (by omega)
  · rw [hmzF c (by omega) (by omega) (by omega)]
  · rw [kz j h₅ h₁]
    exact k₂' j hj h₁ h₂ h₃ h₄


set_option maxHeartbeats 1000000 in
/-- **The action on assignments** (refines `conjPairs`). With `g` at `pg` and an assignment `l` at
`px` (`PairListAt`) below the frontier `f`, the program writes `conjPairs g l` (fresh
permutations `g pᵢ g⁻¹`, `PermMul`, `PermInv`) at the address in `res`, within
`time N |l| = |l| (4 (9N + 11) + 41) + 7N + 24` instructions, in the `CitedRun` shape. -/
theorem exec {w : ℕ} (x : Data 28) {N f : ℕ} {g : Equiv.Perm (Fin N)}
    {l : List (Equiv.Perm (Fin N) × Equiv.Perm (Fin N))} (hf : x.regs frontier = f)
    (hg : PermAt w x.mem (x.regs pg) g f) (hl : PairListAt w x.mem (x.regs px) l f)
    (hfit : Fits w (f + time N l.length)) :
    CitedRun w program x frontier [pg, px, nn, beta, half] f (time N l.length)
      fun y => PairListAt w y.mem (y.regs res) (conjPairs g l) (y.regs frontier) := by
  have hT : time N l.length = l.length * (4 * (9 * N + 11) + 41) + (7 * N + 10) + 14 := rfl
  have hq := hl.1
  have hlen := hl.2.1
  have hbig : l.length * (4 * (N + 1) + 2) ≤ l.length * (4 * (9 * N + 11) + 41) :=
    Nat.mul_le_mul_left _ (by omega)
  have hbig2 : l.length * (4 * (N + 1) + 2) = l.length * (4 * (N + 1)) + 2 * l.length := by ring
  have hbt : bodyTime N + 2 = 4 * (9 * N + 11) + 41 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have fA : Fits w (f + N + 1 + 1 + 2 * l.length + l.length * (4 * (N + 1))) :=
    hfit.of_le (by omega)
  have fll : Fits w (l.length + l.length) := hfit.of_le (by omega)
  have ff : Fits w (f + N + 1 + 1) := hfit.of_le (by omega)
  have ff2 : Fits w (f + N + 1 + 1 + (l.length + l.length)) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hlen]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ j : Fin 28, j.val < 16 → j ≠ one → j ≠ nl → x₁.regs j = x.regs j := by
    intro j hj h₁ h₂
    have n₁ : j ≠ bPa := fun h => by subst h; simp at hj
    have n₂ : j ≠ bFr := fun h => by subst h; simp at hj
    subst hx₁
    wram_simp
  wram_call (PermInv.exec (x₁.comap cbank) (f := f) (σ := g)
      (by show x₁.regs bFr = f; subst hx₁; wram_simp [hf])
      (by show PermAt w x₁.mem (x₁.regs bPa) g f; rw [em₁]; subst hx₁; wram_simp; exact hg)
      (hfit.of_le (by unfold PermInv.alloc; omega)))
    renamed cbank_injective with y₁ ⟨⟨hres₁, hP₁, hhi₁, hmem₁, -⟩, hout₁⟩
  have r₁ : y₁.regs bRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs bFr = F' := ⟨_, rfl⟩
  have hP₁' : PermAt w y₁.mem f g⁻¹ F₁ := by rw [← hF₁]; exact hP₁
  have hhi₁' : F₁ ≤ f + PermInv.alloc N := by rw [← hF₁]; exact hhi₁
  have hF₁e : F₁ = f + N + 1 := by have := hP₁'.1; unfold PermInv.alloc at hhi₁'; omega
  rw [hF₁e] at hF₁ hP₁'
  have k₂ : ∀ j : Fin 28, j.val < 16 → j ≠ one → j ≠ nl → y₁.regs j = x.regs j :=
    fun j hj h₁ h₂ => (hout₁ j fun i => cbank_ne i j hj).trans (k₁ j hj h₁ h₂)
  have y₁one : y₁.regs one = 1 := by rw [hout₁ one fun i => cbank_ne i one (by decide)]
                                     subst hx₁; wram_simp
  have y₁nl : y₁.regs nl = l.length := by rw [hout₁ nl fun i => cbank_ne i nl (by decide)]
                                          subst hx₁; wram_simp [hlen]
  have hm₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  wram_exec [r₁, hF₁, y₁one, y₁nl]
  refine WP.name fun y₂ hy₂ => ?_
  set A := f + N + 1 with hA
  have em₂ : ∀ c, c ≠ A → y₂.mem c = y₁.mem c := by intro c hc; subst hy₂; wram_simp
  have y₂A : y₂.mem A = l.length := by subst hy₂; wram_simp
  have k₃ : ∀ j : Fin 28, j.val < 16 → j ≠ one → j ≠ nl → j ≠ ginv → j ≠ res → j ≠ t →
      j ≠ frontier → j ≠ kk → y₂.regs j = x.regs j := by
    intro j hj h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [← k₂ j hj h₁ h₂]
    subst hy₂
    wram_simp
  have y₂F : y₂.regs frontier = A + 1 + 2 * l.length := by subst hy₂; wram_simp; omega
  have y₂kk : y₂.regs kk = 0 := by subst hy₂; wram_simp
  have y₂res : y₂.regs res = A := by subst hy₂; wram_simp
  have y₂gi : y₂.regs ginv = f := by subst hy₂; wram_simp
  have y₂one : y₂.regs one = 1 := by subst hy₂; wram_simp [y₁one]
  have y₂nl : y₂.regs nl = l.length := by subst hy₂; wram_simp [y₁nl]
  have hm₂ : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by rw [em₂ c (by omega), hm₁ c hc]
  have hGi₂ : PermAt w y₂.mem f g⁻¹ A := hP₁'.frame fun c hc₁ hc₂ => em₂ c (by omega)
  let P : ℕ → Data 28 → Prop := fun k z =>
    z.regs px = x.regs px ∧ z.regs pg = x.regs pg ∧ z.regs ginv = f ∧ z.regs res = A ∧
      z.regs one = 1 ∧ z.regs nl = l.length ∧ (∀ c < A + 1, z.mem c = y₂.mem c) ∧
      Cells w z.mem A (A + 1 + 2 * l.length) (z.regs frontier) g l k ∧
      A + 1 + 2 * l.length ≤ z.regs frontier ∧
      z.regs frontier ≤ A + 1 + 2 * l.length + k * (4 * (N + 1)) ∧
      z.regs nn = x.regs nn ∧ z.regs beta = x.regs beta ∧ z.regs half = x.regs half
  have hP0 : P (y₂.regs kk) y₂ := by
    rw [y₂kk]
    refine ⟨k₃ px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), k₃ pg (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), y₂gi, y₂res, y₂one, y₂nl, fun c _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero _), by omega, by omega,
      k₃ nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide),
      k₃ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide),
      k₃ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)⟩
  obtain ⟨z, hz, ⟨zpx, zpg, zgi, zres, zone, znl, zmem, zcells, zF₁, zF₂, znn, zbeta, zhalf⟩,
      -⟩ := ExecWithin.loop_count (index := kk) (limit := nl) (body := body) (N := l.length)
    (T := bodyTime N) P (fun z hz => hz.2.2.2.2.2.1)
    (fun z hz hlt => by
      obtain ⟨zpx, zpg, zgi, zres, zone, znl, zmem, zcells, zF₁, zF₂, znn, zbeta, zhalf⟩ := hz
      have hzm : ∀ c < f, z.mem c = x.mem c := fun c hc => by rw [zmem c (by omega), hm₂ c hc]
      obtain ⟨z', hz', hkk', hcells', hF₁', hF₂', hmem', hreg'⟩ :=
        body_step (x := x) (g := g) hl (A := A) (Gi := f) (by omega) fA z rfl hlt zpx
          (by rw [zpg]; exact hg.mono_mem hzm) zgi
          (hGi₂.mono_mem fun c hc => zmem c (by omega)) zres zone hzm zcells zF₁ zF₂
      refine ⟨z', hz', ⟨?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, hcells', hF₁', hF₂', ?_, ?_, ?_⟩,
        hkk'⟩
      · rw [hreg' px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact zpx
      · rw [hreg' pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact zpg
      · rw [hreg' ginv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact zgi
      · rw [hreg' res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact zres
      · rw [hreg' one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact zone
      · rw [hreg' nl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact znl
      · rw [hmem' c hc, zmem c hc]
      · rw [hreg' nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact znn
      · rw [hreg' beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact zbeta
      · rw [hreg' half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact zhalf)
    (by rw [y₂kk]; exact Nat.zero_le _) hP0
  rw [y₂kk, Nat.sub_zero] at hz
  rw [hbt] at hz
  have hPI : PermInv.time N = 7 * N + 10 := rfl
  refine WP.of_execWithin hz ?_
  have hcl : (conjPairs g l).length = l.length := by simp [conjPairs]
  refine ⟨by omega, ⟨by rw [hcl]; omega, by rw [zres, zmem A (by omega), y₂A, hcl],
    fun k hk => ?_⟩, by omega, by omega, fun c hc => by rw [zmem c (by omega), hm₂ c hc], ?_⟩
  · rw [zres]
    have hk' : k < l.length := by simpa [conjPairs] using hk
    obtain ⟨-, h2, -, h4⟩ := zcells k hk' hk'
    simp only [conjPairs, List.getElem_map]
    exact ⟨h2, h4⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact zpg
    · exact zpx
    · exact znn
    · exact zbeta
    · exact zhalf

end ConjPairsW

/-- **The action of `H` on assignments** (`conjPairs`) as an `ActCode`. -/
def conjPairsCode : ActCode pairRep (fun g l => conjPairs g l) where
  r := 28
  code := ConjPairsW.program
  pg := ConjPairsW.pg
  px := ConjPairsW.px
  nn := ConjPairsW.nn
  beta := ConjPairsW.beta
  half := ConjPairsW.half
  frontier := ConjPairsW.frontier
  res := ConjPairsW.res
  roles_nodup := by decide
  time := ConjPairsW.time
  size_act g p := by simp [pairRep, conjPairs]
  exec {_} x {_ _ _ _} _ _ _ _ hf hg hp hfit := ConjPairsW.exec x hf hg hp hfit


/-! ### Comparing assignments modulo `R`: `pairSetEqvB` -/

section PairSetEqvF

variable {N : ℕ}

/-- One half of `pairSetEqvB`: every pair of `l` is congruent modulo `R` to some pair of `l'`. -/
def allAnyB (O : MembershipOracle) (gR : List (Equiv.Perm (Fin N)))
    (l l' : List (Equiv.Perm (Fin N) × Equiv.Perm (Fin N))) : Bool :=
  l.all fun q => l'.any fun q' => pairCongrB O gR q q'

/-- `pairCongrB` is symmetric (membership in `R` is closed under inverses). -/
theorem pairCongrB_comm (O : MembershipOracle) (gR : List (Equiv.Perm (Fin N)))
    (q q' : Equiv.Perm (Fin N) × Equiv.Perm (Fin N)) :
    pairCongrB O gR q q' = pairCongrB O gR q' q := by
  apply Bool.eq_iff_iff.2
  rw [pairCongrB_eq_true_iff, pairCongrB_eq_true_iff]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- **`pairSetEqvB` is the conjunction of the two halves** `allAnyB O gR l l'` and
`allAnyB O gR l' l` (by `pairCongrB_comm`). -/
theorem pairSetEqvB_eq_allAnyB (O : MembershipOracle) (gR : List (Equiv.Perm (Fin N)))
    (l l' : List (Equiv.Perm (Fin N) × Equiv.Perm (Fin N))) :
    pairSetEqvB O gR l l' = (allAnyB O gR l l' && allAnyB O gR l' l) := by
  unfold pairSetEqvB allAnyB
  congr 1
  refine congrArg _ (funext fun q' => congrArg _ (funext fun q => pairCongrB_comm O gR q q'))

/-- One more pair in an `any`. -/
theorem any_take_succ' {α : Type*} (p : α → Bool) (l : List α) {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).any p = ((l.take k).any p || p l[k]) := by
  rw [List.take_succ_eq_append_getElem hk, List.any_append]
  simp

/-- One more pair in an `all`. -/
theorem all_take_succ {α : Type*} (p : α → Bool) (l : List α) {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).all p = ((l.take k).all p && p l[k]) := by
  rw [List.take_succ_eq_append_getElem hk, List.all_append]
  simp

end PairSetEqvF

namespace PairSetEqvW

variable {O : MembershipOracle}

/-- Input: the address of the generators `gR` (`PermListAt`; preserved). -/
abbrev pc {M : ℕ} : Fin (44 + M) := ⟨0, by omega⟩
/-- Input: the address of the first assignment (preserved). -/
abbrev pa {M : ℕ} : Fin (44 + M) := ⟨1, by omega⟩
/-- Input: the address of the second assignment (preserved). -/
abbrev pb {M : ℕ} : Fin (44 + M) := ⟨2, by omega⟩
/-- Input: the degree (not used; preserved). -/
abbrev nn {M : ℕ} : Fin (44 + M) := ⟨3, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {M : ℕ} : Fin (44 + M) := ⟨4, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {M : ℕ} : Fin (44 + M) := ⟨5, by omega⟩
/-- The frontier (restored at the end). -/
abbrev frontier {M : ℕ} : Fin (44 + M) := ⟨6, by omega⟩
/-- Output: `1` iff `pairSetEqvB O gR l l'`. -/
abbrev flag {M : ℕ} : Fin (44 + M) := ⟨7, by omega⟩
/-- The outer list of the current pass. -/
abbrev pp {M : ℕ} : Fin (44 + M) := ⟨8, by omega⟩
/-- The inner list of the current pass. -/
abbrev qq {M : ℕ} : Fin (44 + M) := ⟨9, by omega⟩
/-- Outer index. -/
abbrev i {M : ℕ} : Fin (44 + M) := ⟨10, by omega⟩
/-- Inner index. -/
abbrev j {M : ℕ} : Fin (44 + M) := ⟨11, by omega⟩
/-- The length of the outer list. -/
abbrev na {M : ℕ} : Fin (44 + M) := ⟨12, by omega⟩
/-- The length of the inner list. -/
abbrev nb {M : ℕ} : Fin (44 + M) := ⟨13, by omega⟩
/-- `1` once the current outer pair has a congruent inner pair. -/
abbrev anyf {M : ℕ} : Fin (44 + M) := ⟨14, by omega⟩
/-- `1` while every outer pair so far has a congruent inner pair. -/
abbrev allf {M : ℕ} : Fin (44 + M) := ⟨15, by omega⟩
/-- Address scratch. -/
abbrev ad {M : ℕ} : Fin (44 + M) := ⟨16, by omega⟩
/-- Scratch: the flag of the last membership test. -/
abbrev t {M : ℕ} : Fin (44 + M) := ⟨17, by omega⟩
/-- Constant one. -/
abbrev one {M : ℕ} : Fin (44 + M) := ⟨18, by omega⟩
/-- Constant zero. -/
abbrev zero {M : ℕ} : Fin (44 + M) := ⟨19, by omega⟩
/-- The initial frontier (scratch is reused from there). -/
abbrev F0 {M : ℕ} : Fin (44 + M) := ⟨20, by omega⟩
/-- The address of a computed permutation. -/
abbrev tmp {M : ℕ} : Fin (44 + M) := ⟨21, by omega⟩
/-- The first permutation of the outer pair. -/
abbrev qa1 {M : ℕ} : Fin (44 + M) := ⟨22, by omega⟩
/-- The second permutation of the outer pair. -/
abbrev qa2 {M : ℕ} : Fin (44 + M) := ⟨23, by omega⟩
/-- The first permutation of the inner pair. -/
abbrev qb1 {M : ℕ} : Fin (44 + M) := ⟨24, by omega⟩
/-- The second permutation of the inner pair. -/
abbrev qb2 {M : ℕ} : Fin (44 + M) := ⟨25, by omega⟩
/-- The first argument of a test. -/
abbrev u {M : ℕ} : Fin (44 + M) := ⟨26, by omega⟩
/-- The second argument of a test. -/
abbrev v {M : ℕ} : Fin (44 + M) := ⟨27, by omega⟩
/-- The flag of the first test of a pair. -/
abbrev c1 {M : ℕ} : Fin (44 + M) := ⟨28, by omega⟩
/-- The result of the first pass. -/
abbrev f1 {M : ℕ} : Fin (44 + M) := ⟨29, by omega⟩

/-- The bank of `PermMul`, `PermInv`: register `k` is register `32 + k`. -/
def pbank {M : ℕ} (k : Fin 12) : Fin (44 + M) := ⟨32 + k.val, by have := k.2; omega⟩
/-- The bank of the membership code: register `k` is register `44 + k`. -/
def mbank (C : MembershipCode O) (k : Fin C.r) : Fin (44 + C.r) := ⟨44 + k.val, by
  have := k.2; omega⟩

/-- Bank register: first operand. -/
abbrev bPa {M : ℕ} : Fin (44 + M) := ⟨32, by omega⟩
/-- Bank register: second operand. -/
abbrev bPb {M : ℕ} : Fin (44 + M) := ⟨33, by omega⟩
/-- Bank register: frontier. -/
abbrev bFr {M : ℕ} : Fin (44 + M) := ⟨34, by omega⟩
/-- Bank register: result. -/
abbrev bRes {M : ℕ} : Fin (44 + M) := ⟨35, by omega⟩

section Roles
variable {C : MembershipCode O}
/-- Membership register `C.pS`. -/
abbrev mS : Fin (44 + C.r) := mbank C C.pS
/-- Membership register `C.pg`. -/
abbrev mG : Fin (44 + C.r) := mbank C C.pg
/-- Membership register `C.beta`. -/
abbrev mBeta : Fin (44 + C.r) := mbank C C.beta
/-- Membership register `C.half`. -/
abbrev mHalf : Fin (44 + C.r) := mbank C C.half
/-- Membership register `C.frontier`. -/
abbrev mFr : Fin (44 + C.r) := mbank C C.frontier
/-- Membership register `C.flag`. -/
abbrev mFlag : Fin (44 + C.r) := mbank C C.flag
end Roles

/-- The bank of the permutation routines is injective. -/
theorem pbank_injective {M : ℕ} : (pbank (M := M)).Injective := by
  intro a b h
  have := congrArg Fin.val h
  simp only [pbank] at this
  exact Fin.ext (by omega)

/-- The bank of the permutation routines misses the other registers. -/
theorem pbank_ne {M : ℕ} (k : Fin 12) (r : Fin (44 + M)) (hr : r.val < 32 ∨ 44 ≤ r.val) :
    pbank k ≠ r := by
  intro h
  have := congrArg Fin.val h
  have := k.2
  simp only [pbank] at *
  omega

/-- The bank of the membership code is injective. -/
theorem mbank_injective (C : MembershipCode O) : (mbank C).Injective := by
  intro a b h
  have := congrArg Fin.val h
  simp only [mbank] at this
  exact Fin.ext (by omega)

/-- The bank of the membership code misses the registers below `44`. -/
theorem mbank_ne (C : MembershipCode O) (k : Fin C.r) (r : Fin (44 + C.r)) (hr : r.val < 44) :
    mbank C k ≠ r := by
  intro h
  have := congrArg Fin.val h
  simp only [mbank] at this
  omega

/-- The input roles of the membership code are distinct registers. -/
theorem mroles (C : MembershipCode O) :
    mS (C := C) ≠ mG ∧ mS (C := C) ≠ mBeta ∧ mS (C := C) ≠ mHalf ∧ mS (C := C) ≠ mFr ∧
      mG (C := C) ≠ mBeta ∧ mG (C := C) ≠ mHalf ∧ mG (C := C) ≠ mFr ∧
      mBeta (C := C) ≠ mHalf ∧ mBeta (C := C) ≠ mFr ∧ mHalf (C := C) ≠ mFr := by
  have hnd := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n15, -, -⟩, ⟨n23, n24, n25, -, -⟩, ⟨n34, n35, -, -⟩, ⟨n45, -, -⟩, -,
    -⟩ := hnd
  have inj := mbank_injective C
  exact ⟨inj.ne n12, inj.ne n13, inj.ne n14, inj.ne n15, inj.ne n23, inj.ne n24, inj.ne n25,
    inj.ne n34, inj.ne n35, inj.ne n45⟩

/-- One membership test `u⁻¹ v ∈ R` (`PermInv`, `PermMul`, the membership code), with scratch
from `F0`; the flag in `t`. -/
def congrHalf (C : MembershipCode O) : Code .standard (44 + C.r) := ram[
  frontier ← F0;
  bPa ← u; bFr ← frontier; ⟪PermInv.program.rename pbank⟫; tmp ← bRes; frontier ← bFr;
  bPa ← tmp; bPb ← v; bFr ← frontier; ⟪PermMul.program.rename pbank⟫; tmp ← bRes;
  frontier ← bFr;
  mS ← pc; mG ← tmp; mBeta ← beta; mHalf ← half; mFr ← frontier;
  ⟪C.code.rename (mbank C)⟫; t ← mFlag ]

/-- The instruction bound of one membership test. -/
def congrTime (C : MembershipCode O) (N cs : ℕ) : ℕ :=
  PermInv.time N + PermMul.time N + citedPolyBound C.c (N + cs) + 16

set_option maxHeartbeats 1000000 in
/-- **One membership test.** With `σ` at `u`, `τ` at `v` and the generators `gR` at `pc`, all
below `F₀` (in `F0`), `congrHalf` sets `t` to `1` iff `σ⁻¹ * τ ∈ ⟨gR⟩` (the membership code),
within `congrTime` instructions; memory below `F₀` and the registers below `32` other than
`frontier`, `tmp`, `t` are unchanged. -/
theorem congrHalf_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (y : Data (44 + C.r))
    {N F₀ : ℕ} {gR : List (Equiv.Perm (Fin N))} {σ τ : Equiv.Perm (Fin N)}
    (hF0 : y.regs F0 = F₀) (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2)
    (hpc : PermListAt w y.mem (y.regs pc) gR F₀) (hu : PermAt w y.mem (y.regs u) σ F₀)
    (hv : PermAt w y.mem (y.regs v) τ F₀)
    (hfit : Fits w (F₀ + 2 * (N + 1) + citedPolyBound C.c (N + gR.length))) :
    ∃ z, ExecWithin w (congrHalf C) y z (congrTime C N gR.length) ∧
      z.regs t = (O.run gR (σ⁻¹ * τ)).isSome.toNat ∧ (∀ c < F₀, z.mem c = y.mem c) ∧
      ∀ r : Fin (44 + C.r), r.val < 32 → r ≠ frontier → r ≠ tmp → r ≠ t →
        z.regs r = y.regs r := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := mroles C
  unfold congrHalf
  wram_exec [hF0]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : ∀ r : Fin (44 + C.r), r.val < 32 → r ≠ frontier → y₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bFr := fun h => by subst h; simp at hr
    subst hy₁
    wram_simp
  wram_call (PermInv.exec (y₁.comap (pbank (M := C.r))) (f := F₀) (σ := σ)
      (by show y₁.regs bFr = F₀; subst hy₁; wram_simp)
      (by show PermAt w y₁.mem (y₁.regs bPa) σ F₀; rw [em₁]; subst hy₁; wram_simp; exact hu)
      (hfit.of_le (by unfold PermInv.alloc; omega)))
    renamed pbank_injective with y₂ ⟨⟨hres₂, hP₂, hhi₂, hmem₂, -⟩, hout₂⟩
  have r₂ : y₂.regs bRes = F₀ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs bFr = F' := ⟨_, rfl⟩
  have hP₂' : PermAt w y₂.mem F₀ σ⁻¹ F₂ := by rw [← hF₂]; exact hP₂
  have hhi₂' : F₂ ≤ F₀ + PermInv.alloc N := by rw [← hF₂]; exact hhi₂
  have hlo₂ : F₀ + 1 + N ≤ F₂ := hP₂'.1
  have k₂ : ∀ r : Fin (44 + C.r), r.val < 32 → r ≠ frontier → y₂.regs r = y.regs r :=
    fun r hr h₁ => (hout₂ r fun k => pbank_ne k r (Or.inl hr)).trans (k₁ r hr h₁)
  have m₂ : ∀ c < F₀, y₂.mem c = y.mem c := fun c hc => by rw [hmem₂ c hc, em₁]
  have v₂ : y₂.regs v = y.regs v := k₂ v (by simp) (by simp)
  wram_exec [r₂, hF₂, v₂]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have k₃ : ∀ r : Fin (44 + C.r), r.val < 32 → r ≠ frontier → r ≠ tmp →
      y₃.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ : r ≠ bPa := fun h => by subst h; simp at hr
    have n₂ : r ≠ bPb := fun h => by subst h; simp at hr
    have n₃ : r ≠ bFr := fun h => by subst h; simp at hr
    rw [← k₂ r hr h₁]
    subst hy₃
    wram_simp
  wram_call (PermMul.exec (y₃.comap (pbank (M := C.r))) (f := F₂) (σ := σ⁻¹) (τ := τ)
      (by show y₃.regs bFr = F₂; subst hy₃; wram_simp)
      (by show PermAt w y₃.mem (y₃.regs bPa) σ⁻¹ F₂; rw [em₃]; subst hy₃; wram_simp
          exact hP₂')
      (by show PermAt w y₃.mem (y₃.regs bPb) τ F₂; rw [em₃]; subst hy₃; wram_simp
          exact (hv.mono_mem m₂).mono (by omega))
      (hfit.of_le (by unfold PermMul.alloc PermInv.alloc at *; omega)))
    renamed pbank_injective with y₄ ⟨⟨hres₄, hP₄, hhi₄, hmem₄, -, -⟩, hout₄⟩
  have r₄ : y₄.regs bRes = F₂ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs bFr = F' := ⟨_, rfl⟩
  have hP₄' : PermAt w y₄.mem F₂ (σ⁻¹ * τ) F₄ := by rw [← hF₄]; exact hP₄
  have hhi₄' : F₄ ≤ F₂ + PermMul.alloc N := by rw [← hF₄]; exact hhi₄
  have hlo₄ : F₂ + 1 + N ≤ F₄ := hP₄'.1
  have k₄ : ∀ r : Fin (44 + C.r), r.val < 32 → r ≠ frontier → r ≠ tmp →
      y₄.regs r = y.regs r :=
    fun r hr h₁ h₂ => (hout₄ r fun k => pbank_ne k r (Or.inl hr)).trans (k₃ r hr h₁ h₂)
  have m₄ : ∀ c < F₀, y₄.mem c = y.mem c := fun c hc => by
    rw [hmem₄ c (by omega), em₃, m₂ c hc]
  have pc₄ : y₄.regs pc = y.regs pc := k₄ pc (by simp) (by simp) (by simp)
  have be₄ : y₄.regs beta = radix w := (k₄ beta (by simp) (by simp) (by simp)).trans hbeta
  have ha₄ : y₄.regs half = w / 2 := (k₄ half (by simp) (by simp) (by simp)).trans hhalf
  wram_exec [r₄, hF₄, pc₄, be₄, ha₄]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have k₅ : ∀ r : Fin (44 + C.r), r.val < 32 → r ≠ frontier → r ≠ tmp →
      y₅.regs r = y.regs r := by
    intro r hr h₁ h₂
    have n₁ := mbank_ne C C.pS r (by omega)
    have n₂ := mbank_ne C C.pg r (by omega)
    have n₃ := mbank_ne C C.beta r (by omega)
    have n₄ := mbank_ne C C.half r (by omega)
    have n₅ := mbank_ne C C.frontier r (by omega)
    rw [← k₄ r hr h₁ h₂]
    subst hy₅
    wram_simp
  have hcpb : citedPolyBound C.c (permListsSize [gR]) = citedPolyBound C.c (N + gR.length) := by
    rw [PruneW.permListsSize_singleton]
  obtain ⟨y₆, hy₆, hout₆, -, -, hmem₆, -, hframe₆⟩ :=
    C.exec_rename (mbank_injective C) y₅ (f := F₄) (S := gR) (σ := σ⁻¹ * τ) hw
      (by subst hy₅; wram_simp [d8, d9, d10])
      (by subst hy₅; wram_simp [d10])
      (by subst hy₅; wram_simp)
      (by
        have e : y₅.regs mS = y.regs pc := by subst hy₅; wram_simp [d1, d2, d3, d4]
        rw [e, em₅]
        exact (hpc.mono_mem m₄).mono (by omega))
      (by
        have e : y₅.regs mG = F₂ := by subst hy₅; wram_simp [d5, d6, d7]
        rw [e, em₅]
        exact hP₄')
      (by rw [hcpb]; exact hfit.of_le (by unfold PermMul.alloc PermInv.alloc at *; omega))
  refine WP.of_execWithin hy₆ ?_
  have hflag : y₆.regs mFlag = (O.run gR (σ⁻¹ * τ)).isSome.toNat := by
    have h := hout₆
    revert h
    cases O.run gR (σ⁻¹ * τ) with
    | none => intro h; exact h
    | some P => intro h; exact h.1
  have k₆ : ∀ r : Fin (44 + C.r), r.val < 32 → r ≠ frontier → r ≠ tmp →
      y₆.regs r = y.regs r :=
    fun r hr h₁ h₂ => (hframe₆ r fun k => mbank_ne C k r (by omega)).trans (k₅ r hr h₁ h₂)
  have m₆ : ∀ c < F₀, y₆.mem c = y.mem c := fun c hc => by
    rw [hmem₆ c (by omega), em₅, m₄ c hc]
  wram_exec [hflag]
  refine ⟨by unfold congrTime; rw [hcpb] at *; omega, by wram_simp, fun c hc => by
    wram_simp; exact m₆ c hc, fun r hr h₁ h₂ h₃ => by wram_simp; exact k₆ r hr h₁ h₂⟩

/-- One inner step: the congruence of the outer pair `i` and the inner pair `j` (two membership
tests); `anyf` becomes `1` if they are congruent. -/
def innerBody (C : MembershipCode O) : Code .standard (44 + C.r) := ram[
  ad ← i + i; ad ← pp + ad; ad ← ad + one; qa1 ← *ad; ad ← ad + one; qa2 ← *ad;
  ad ← j + j; ad ← qq + ad; ad ← ad + one; qb1 ← *ad; ad ← ad + one; qb2 ← *ad;
  u ← qa1; v ← qb1; ⟪congrHalf C⟫; c1 ← t;
  u ← qa2; v ← qb2; ⟪congrHalf C⟫;
  if c1 = zero then [ t ← t ] else [ if t = zero then [ t ← t ] else [ anyf ← one ] ];
  j ← j + one ]

/-- All inner pairs. -/
def innerLoop (C : MembershipCode O) : Code .standard (44 + C.r) := .loop (.lt j nb) (innerBody C)

/-- One outer pair: does some inner pair match it? -/
def outerBody (C : MembershipCode O) : Code .standard (44 + C.r) := ram[
  anyf ← zero; j ← zero; ⟪innerLoop C⟫;
  if anyf = zero then [ allf ← zero ] else [ t ← t ];
  i ← i + one ]

/-- All outer pairs. -/
def outerLoop (C : MembershipCode O) : Code .standard (44 + C.r) := .loop (.lt i na) (outerBody C)

/-- One pass: `allAnyB O gR (list at pp) (list at qq)` in `allf`. -/
def allAny (C : MembershipCode O) : Code .standard (44 + C.r) := ram[
  na ← *pp; nb ← *qq; allf ← one; i ← zero; ⟪outerLoop C⟫ ]

/-- **The test** (refines `pairSetEqvB`, through `pairSetEqvB_eq_allAnyB`): the two passes, the
conjunction, and the frontier restored. -/
def program (C : MembershipCode O) : Code .standard (44 + C.r) := ram[
  one ← #1; zero ← #0; F0 ← frontier; pp ← pa; qq ← pb; ⟪allAny C⟫; f1 ← allf;
  pp ← pb; qq ← pa; ⟪allAny C⟫;
  if f1 = zero then [ flag ← zero ] else [ flag ← allf ];
  frontier ← F0 ]

/-- The instruction bound of one inner step. -/
def innerTime (C : MembershipCode O) (N cs : ℕ) : ℕ := 2 * congrTime C N cs + 23

/-- The registers an inner step may change (below `32`). -/
def innerRegs {M : ℕ} : List (Fin (44 + M)) := [ad, qa1, qa2, qb1, qb2, u, v, t, tmp, c1, anyf, j,
  frontier]

set_option maxHeartbeats 2000000 in
/-- **One inner step.** -/
theorem innerBody_step (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (z : Data (44 + C.r))
    {N F₀ : ℕ} {gR : List (Equiv.Perm (Fin N))}
    {la lb : List (Equiv.Perm (Fin N) × Equiv.Perm (Fin N))} {a b : ℕ}
    (hF0 : z.regs F0 = F₀) (hbeta : z.regs beta = radix w) (hhalf : z.regs half = w / 2)
    (hone : z.regs one = 1) (hzero : z.regs zero = 0)
    (hpc : PermListAt w z.mem (z.regs pc) gR F₀) (hpp : PairListAt w z.mem (z.regs pp) la F₀)
    (hqq : PairListAt w z.mem (z.regs qq) lb F₀) (hi : z.regs i = a) (ha : a < la.length)
    (hj : z.regs j = b) (hb : b < lb.length)
    (hany : z.regs anyf = ((lb.take b).any fun q' => pairCongrB O gR la[a] q').toNat)
    (hfit : Fits w (F₀ + 2 * (N + 1) + citedPolyBound C.c (N + gR.length))) :
    ∃ z', ExecWithin w (innerBody C) z z' (innerTime C N gR.length) ∧
      z'.regs anyf = ((lb.take (b + 1)).any fun q' => pairCongrB O gR la[a] q').toNat ∧
      z'.regs j = b + 1 ∧ (∀ c < F₀, z'.mem c = z.mem c) ∧
      ∀ r : Fin (44 + C.r), r.val < 32 → r ∉ innerRegs → z'.regs r = z.regs r := by
  have hpq := hpp.1
  have hqq' := hqq.1
  obtain ⟨hA1, hA2⟩ := hpp.2.2 a ha
  obtain ⟨hB1, hB2⟩ := hqq.2.2 b hb
  have hfF : Fits w F₀ := hfit.of_le (by omega)
  have f1 : Fits w (a + a) := hfF.of_le (by omega)
  have f2 : Fits w (z.regs pp + (a + a)) := hfF.of_le (by omega)
  have f3 : Fits w (z.regs pp + (a + a) + 1) := hfF.of_le (by omega)
  have f4 : Fits w (z.regs pp + 1 + 2 * a + 1) := hfF.of_le (by omega)
  have f5 : Fits w (b + b) := hfF.of_le (by omega)
  have f6 : Fits w (z.regs qq + (b + b)) := hfF.of_le (by omega)
  have f7 : Fits w (z.regs qq + (b + b) + 1) := hfF.of_le (by omega)
  have f8 : Fits w (z.regs qq + 1 + 2 * b + 1) := hfF.of_le (by omega)
  have f9 : Fits w (b + 1) := hfF.of_le (by omega)
  have e1 : z.regs pp + (a + a) + 1 = z.regs pp + 1 + 2 * a := by omega
  have e2 : z.regs pp + 1 + 2 * a + 1 = z.regs pp + 2 + 2 * a := by omega
  have e3 : z.regs qq + (b + b) + 1 = z.regs qq + 1 + 2 * b := by omega
  have e4 : z.regs qq + 1 + 2 * b + 1 = z.regs qq + 2 + 2 * b := by omega
  unfold innerBody
  wram_exec [hi, hj, hone, e1, e2, e3, e4]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = z.mem := by subst hy₁; rfl
  have k₁ : ∀ r : Fin (44 + C.r), r ≠ ad → r ≠ qa1 → r ≠ qa2 → r ≠ qb1 → r ≠ qb2 → r ≠ u →
      r ≠ v → y₁.regs r = z.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅ h₆ h₇; subst hy₁; wram_simp
  obtain ⟨y₂, hy₂, ht₂, hm₂, hk₂⟩ := congrHalf_exec C hw y₁ (F₀ := F₀) (gR := gR)
    (σ := la[a].1) (τ := lb[b].1)
    (by rw [k₁ F0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hF0)
    (by rw [k₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact hbeta)
    (by rw [k₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact hhalf)
    (by rw [k₁ pc (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), em₁]
        exact hpc)
    (by
      have e : y₁.regs u = z.mem (z.regs pp + 1 + 2 * a) := by subst hy₁; wram_simp
      rw [e, em₁]; exact hA1)
    (by
      have e : y₁.regs v = z.mem (z.regs qq + 1 + 2 * b) := by subst hy₁; wram_simp
      rw [e, em₁]; exact hB1) hfit
  refine WP.of_execWithin hy₂ ?_
  have k₂ : ∀ r : Fin (44 + C.r), r.val < 32 → r ≠ ad → r ≠ qa1 → r ≠ qa2 → r ≠ qb1 →
      r ≠ qb2 → r ≠ u → r ≠ v → r ≠ frontier → r ≠ tmp → r ≠ t → y₂.regs r = z.regs r :=
    fun r hr h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ =>
      (hk₂ r hr h₈ h₉ h₁₀).trans (k₁ r h₁ h₂ h₃ h₄ h₅ h₆ h₇)
  have hm₂' : ∀ c < F₀, y₂.mem c = z.mem c := fun c hc => by rw [hm₂ c hc, em₁]
  have qa2₂ : y₂.regs qa2 = z.mem (z.regs pp + 2 + 2 * a) := by
    rw [hk₂ qa2 (by simp) (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
  have qb2₂ : y₂.regs qb2 = z.mem (z.regs qq + 2 + 2 * b) := by
    rw [hk₂ qb2 (by simp) (by simp) (by simp) (by simp)]; subst hy₁; wram_simp
  wram_exec [ht₂, qa2₂, qb2₂]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have k₃ : ∀ r : Fin (44 + C.r), r ≠ c1 → r ≠ u → r ≠ v → y₃.regs r = y₂.regs r := by
    intro r h₁ h₂ h₃; subst hy₃; wram_simp
  obtain ⟨y₄, hy₄, ht₄, hm₄, hk₄⟩ := congrHalf_exec C hw y₃ (F₀ := F₀) (gR := gR)
    (σ := la[a].2) (τ := lb[b].2)
    (by rw [k₃ F0 (by simp) (by simp) (by simp), k₂ F0 (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hF0)
    (by rw [k₃ beta (by simp) (by simp) (by simp), k₂ beta (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact hbeta)
    (by rw [k₃ half (by simp) (by simp) (by simp), k₂ half (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact hhalf)
    (by rw [k₃ pc (by simp) (by simp) (by simp), k₂ pc (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), em₃]
        exact hpc.mono_mem hm₂')
    (by
      have e : y₃.regs u = z.mem (z.regs pp + 2 + 2 * a) := by subst hy₃; wram_simp
      rw [e, em₃]; exact hA2.mono_mem hm₂')
    (by
      have e : y₃.regs v = z.mem (z.regs qq + 2 + 2 * b) := by subst hy₃; wram_simp
      rw [e, em₃]; exact hB2.mono_mem hm₂') hfit
  refine WP.of_execWithin hy₄ ?_
  have k₄ : ∀ r : Fin (44 + C.r), r.val < 32 → r ∉ innerRegs → r ≠ anyf → r ≠ j →
      y₄.regs r = z.regs r := by
    intro r hr hn h₁ h₂
    simp only [innerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -, -, n13⟩ := hn
    rw [hk₄ r hr n13 n9 n8, k₃ r n10 n6 n7]
    exact k₂ r hr n1 n2 n3 n4 n5 n6 n7 n13 n9 n8
  have c1₄ : y₄.regs c1 = (O.run gR (la[a].1⁻¹ * lb[b].1)).isSome.toNat := by
    rw [hk₄ c1 (by simp) (by simp) (by simp) (by simp)]; subst hy₃; wram_simp
  have zero₄ : y₄.regs zero = 0 := (k₄ zero (by simp) (by simp [innerRegs]) (by simp)
    (by simp)).trans hzero
  have one₄ : y₄.regs one = 1 := (k₄ one (by simp) (by simp [innerRegs]) (by simp)
    (by simp)).trans hone
  have j₄ : y₄.regs j = b := by
    rw [hk₄ j (by simp) (by simp) (by simp) (by simp), k₃ j (by simp) (by simp) (by simp),
      k₂ j (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp)]
    exact hj
  have any₄ : y₄.regs anyf = ((lb.take b).any fun q' => pairCongrB O gR la[a] q').toNat := by
    rw [hk₄ anyf (by simp) (by simp) (by simp) (by simp), k₃ anyf (by simp) (by simp) (by simp),
      k₂ anyf (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp)]
    exact hany
  have hm₄' : ∀ c < F₀, y₄.mem c = z.mem c := fun c hc => by rw [hm₄ c hc, em₃, hm₂' c hc]
  have hstep := any_take_succ' (fun q' => pairCongrB O gR la[a] q') lb hb
  have hpc' : pairCongrB O gR la[a] lb[b] =
      ((O.run gR (la[a].1⁻¹ * lb[b].1)).isSome && (O.run gR (la[a].2⁻¹ * lb[b].2)).isSome) := rfl
  cases h1 : (O.run gR (la[a].1⁻¹ * lb[b].1)).isSome with
  | false =>
    rw [h1] at c1₄
    simp only [Bool.toNat_false] at c1₄
    wram_exec [c1₄, zero₄, j₄, one₄]
    refine ⟨by unfold innerTime; omega, by wram_simp; rw [any₄, hstep, hpc', h1]; simp,
      by wram_simp, fun c hc => by wram_simp; exact hm₄' c hc, fun r hr hn => ?_⟩
    have hn' := hn
    simp only [innerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    wram_simp
    exact k₄ r hr hn hn'.2.2.2.2.2.2.2.2.2.2.1 hn'.2.2.2.2.2.2.2.2.2.2.2.1
  | true =>
    rw [h1] at c1₄
    simp only [Bool.toNat_true] at c1₄
    cases h2 : (O.run gR (la[a].2⁻¹ * lb[b].2)).isSome with
    | false =>
      rw [h2] at ht₄
      simp only [Bool.toNat_false] at ht₄
      wram_exec [c1₄, zero₄, j₄, one₄, ht₄]
      refine ⟨by unfold innerTime; omega, by wram_simp; rw [any₄, hstep, hpc', h1, h2]; simp,
        by wram_simp, fun c hc => by wram_simp; exact hm₄' c hc, fun r hr hn => ?_⟩
      have hn' := hn
      simp only [innerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      wram_simp
      exact k₄ r hr hn hn'.2.2.2.2.2.2.2.2.2.2.1 hn'.2.2.2.2.2.2.2.2.2.2.2.1
    | true =>
      rw [h2] at ht₄
      simp only [Bool.toNat_true] at ht₄
      wram_exec [c1₄, zero₄, j₄, one₄, ht₄]
      refine ⟨by unfold innerTime; omega, by wram_simp; rw [hstep, hpc', h1, h2]; simp,
        by wram_simp, fun c hc => by wram_simp; exact hm₄' c hc, fun r hr hn => ?_⟩
      have hn' := hn
      simp only [innerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      wram_simp
      exact k₄ r hr hn hn'.2.2.2.2.2.2.2.2.2.2.1 hn'.2.2.2.2.2.2.2.2.2.2.2.1

/-- The registers a pass may change (below `32`). -/
def outerRegs {M : ℕ} : List (Fin (44 + M)) := [ad, qa1, qa2, qb1, qb2, u, v, t, tmp, c1, anyf, j,
  frontier, allf, i, na, nb]

/-- The instruction bound of one outer step, for `nb` inner pairs. -/
def outerTime (C : MembershipCode O) (N cs nb : ℕ) : ℕ := nb * (innerTime C N cs + 2) + 8

set_option maxHeartbeats 2000000 in
/-- **One pass** (`allAnyB O gR la lb`): with `la` at `pp`, `lb` at `qq`, `gR` at `pc`, all below
`F₀` (in `F0`), the pass sets `allf` to `1` iff every pair of `la` is congruent modulo `⟨gR⟩` to
some pair of `lb`, within `|la| (outerTime …) + 6` instructions; memory below `F₀` and the
registers below `32` outside `outerRegs` are unchanged. -/
theorem allAny_exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (z : Data (44 + C.r))
    {N F₀ : ℕ} {gR : List (Equiv.Perm (Fin N))}
    {la lb : List (Equiv.Perm (Fin N) × Equiv.Perm (Fin N))}
    (hF0 : z.regs F0 = F₀) (hbeta : z.regs beta = radix w) (hhalf : z.regs half = w / 2)
    (hone : z.regs one = 1) (hzero : z.regs zero = 0)
    (hpc : PermListAt w z.mem (z.regs pc) gR F₀) (hpp : PairListAt w z.mem (z.regs pp) la F₀)
    (hqq : PairListAt w z.mem (z.regs qq) lb F₀)
    (hF₀fit : Fits w F₀) (hfit : 0 < la.length → 0 < lb.length →
      Fits w (F₀ + 2 * (N + 1) + citedPolyBound C.c (N + gR.length))) :
    ∃ z', ExecWithin w (allAny C) z z'
        (la.length * (outerTime C N gR.length lb.length + 2) + 6) ∧
      z'.regs allf = (allAnyB O gR la lb).toNat ∧ (∀ c < F₀, z'.mem c = z.mem c) ∧
      ∀ r : Fin (44 + C.r), r.val < 32 → r ∉ outerRegs → z'.regs r = z.regs r := by
  have hla := hpp.2.1
  have hlb := hqq.2.1
  unfold allAny
  wram_exec [hla, hlb, hone, hzero]
  refine WP.name fun z₁ hz₁ => ?_
  have em₁ : z₁.mem = z.mem := by subst hz₁; rfl
  have k₁ : ∀ r : Fin (44 + C.r), r ≠ na → r ≠ nb → r ≠ allf → r ≠ i →
      z₁.regs r = z.regs r := by
    intro r h₁ h₂ h₃ h₄; subst hz₁; wram_simp
  have i₁ : z₁.regs i = 0 := by subst hz₁; wram_simp
  -- the outer loop
  let P : ℕ → Data (44 + C.r) → Prop := fun a y =>
    y.regs allf = ((la.take a).all fun q => lb.any fun q' => pairCongrB O gR q q').toNat ∧
      (∀ c < F₀, y.mem c = z.mem c) ∧ y.regs na = la.length ∧ y.regs nb = lb.length ∧
      ∀ r : Fin (44 + C.r), r.val < 32 → r ∉ outerRegs → y.regs r = z.regs r
  have hP0 : P (z₁.regs i) z₁ := by
    rw [i₁]
    refine ⟨by subst hz₁; wram_simp; rfl, fun c _ => by rw [em₁],
      by subst hz₁; wram_simp, by subst hz₁; wram_simp, fun r hr hn => ?_⟩
    simp only [outerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    exact k₁ r hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hreg : ∀ (y : Data (44 + C.r)), (∀ r : Fin (44 + C.r), r.val < 32 → r ∉ outerRegs →
      y.regs r = z.regs r) → ∀ r ∈ [F0, beta, half, one, zero, pc, pp, qq], y.regs r = z.regs r := by
    intro y hy r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hy _ (by simp) (by simp [outerRegs])
  have hbody : ∀ y, P (y.regs i) y → y.regs i < la.length →
      ∃ y', ExecWithin w (outerBody C) y y' (outerTime C N gR.length lb.length) ∧
        P (y.regs i + 1) y' ∧ y'.regs i = y.regs i + 1 := by
    intro y hy hlt
    obtain ⟨a, ha⟩ : ∃ a, y.regs i = a := ⟨_, rfl⟩
    rw [ha] at hy hlt ⊢
    obtain ⟨hyall, hym, hyna, hynb, hyr⟩ := hy
    have hr := hreg y hyr
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
    obtain ⟨yF0, ybeta, yhalf, yone, yzero, ypc, ypp, yqq⟩ := hr
    have yzero' : y.regs zero = 0 := yzero.trans hzero
    have yone' : y.regs one = 1 := yone.trans hone
    unfold outerBody
    wram_exec [yzero']
    refine WP.name fun y₁ hy₁ => ?_
    have em₁' : y₁.mem = y.mem := by subst hy₁; rfl
    have ky₁ : ∀ r : Fin (44 + C.r), r ≠ anyf → r ≠ j → y₁.regs r = y.regs r := by
      intro r h₁ h₂; subst hy₁; wram_simp
    have j₁ : y₁.regs j = 0 := by subst hy₁; wram_simp
    let Q : ℕ → Data (44 + C.r) → Prop := fun b y' =>
      y'.regs anyf = ((lb.take b).any fun q' => pairCongrB O gR la[a] q').toNat ∧
        (∀ c < F₀, y'.mem c = y.mem c) ∧
        ∀ r : Fin (44 + C.r), r.val < 32 → r ∉ innerRegs → y'.regs r = y.regs r
    have hQ0 : Q (y₁.regs j) y₁ := by
      rw [j₁]
      refine ⟨by subst hy₁; wram_simp; rfl, fun c _ => by rw [em₁'], fun r hr hn => ?_⟩
      simp only [innerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      exact ky₁ r hn.2.2.2.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2.2.2.2.1
    have hinner : ∀ y', Q (y'.regs j) y' → y'.regs j < lb.length →
        ∃ y'', ExecWithin w (innerBody C) y' y'' (innerTime C N gR.length) ∧
          Q (y'.regs j + 1) y'' ∧ y''.regs j = y'.regs j + 1 := by
      intro y' hy' hlt'
      obtain ⟨hany', hm', hr'⟩ := hy'
      have kr : ∀ r ∈ [F0, beta, half, one, zero, pc, pp, qq, i],
          y'.regs r = y.regs r := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact hr' _ (by simp) (by simp [innerRegs])
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at kr
      obtain ⟨y'F0, y'beta, y'half, y'one, y'zero, y'pc, y'pp, y'qq, y'i⟩ := kr
      have hm'z : ∀ c < F₀, y'.mem c = z.mem c := fun c hc => by rw [hm' c hc, hym c hc]
      obtain ⟨y'', hy'', hany'', hj'', hm'', hr''⟩ := innerBody_step C hw y' (F₀ := F₀)
        (gR := gR) (la := la) (lb := lb) (a := a) (b := y'.regs j)
        (by rw [y'F0, yF0, hF0]) (by rw [y'beta, ybeta, hbeta]) (by rw [y'half, yhalf, hhalf])
        (by rw [y'one, yone, hone]) (by rw [y'zero, yzero, hzero])
        (by rw [y'pc, ypc]; exact hpc.mono_mem hm'z) (by rw [y'pp, ypp]; exact hpp.mono_mem hm'z)
        (by rw [y'qq, yqq]; exact hqq.mono_mem hm'z) (by rw [y'i, ha]) hlt rfl hlt' hany'
        (hfit (by omega) (by omega))
      exact ⟨y'', hy'', ⟨hany'', fun c hc => by rw [hm'' c hc, hm' c hc],
        fun r hr hn => by rw [hr'' r hr hn, hr' r hr hn]⟩, hj''⟩
    obtain ⟨y₂, hy₂, ⟨hany₂, hm₂, hr₂⟩, -⟩ := ExecWithin.loop_count (index := j) (limit := nb)
      (body := innerBody C) (N := lb.length) (T := innerTime C N gR.length) Q
      (fun y' hy' => (hy'.2.2 nb (by simp) (by simp [innerRegs])).trans hynb)
      hinner (by rw [j₁]; exact Nat.zero_le _) hQ0
    rw [j₁, Nat.sub_zero] at hy₂
    refine WP.of_execWithin hy₂ ?_
    rw [List.take_length] at hany₂
    have zero₂ : y₂.regs zero = 0 := (hr₂ zero (by simp) (by simp [innerRegs])).trans yzero'
    have one₂ : y₂.regs one = 1 := (hr₂ one (by simp) (by simp [innerRegs])).trans yone'
    have i₂ : y₂.regs i = a := (hr₂ i (by simp) (by simp [innerRegs])).trans ha
    have all₂ : y₂.regs allf = ((la.take a).all fun q => lb.any fun q' =>
        pairCongrB O gR q q').toNat := (hr₂ allf (by simp) (by simp [innerRegs])).trans hyall
    have hfa : Fits w (a + 1) := by
      have := hpp.1
      exact hF₀fit.of_le (by omega)
    have hstep := all_take_succ (fun q => lb.any fun q' => pairCongrB O gR q q') la hlt
    have hkeep : ∀ r : Fin (44 + C.r), r.val < 32 → r ∉ outerRegs → y₂.regs r = z.regs r := by
      intro r hr hn
      have hn' : r ∉ innerRegs := by
        intro hm
        apply hn
        simp only [innerRegs, List.mem_cons, List.not_mem_nil, or_false] at hm
        simp only [outerRegs, List.mem_cons, List.not_mem_nil, or_false]
        rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
      simp only [outerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      rw [hr₂ r hr hn']
      exact hyr r hr (by simp only [outerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]
                         exact hn)
    have na₂ : y₂.regs na = la.length := (hr₂ na (by simp) (by simp [innerRegs])).trans hyna
    have nb₂ : y₂.regs nb = lb.length := (hr₂ nb (by simp) (by simp [innerRegs])).trans hynb
    have hm₂z : ∀ c < F₀, y₂.mem c = z.mem c := fun c hc => by rw [hm₂ c hc, hym c hc]
    cases hb : lb.any (fun q' => pairCongrB O gR la[a] q') with
    | false =>
      rw [hb] at hany₂
      simp only [Bool.toNat_false] at hany₂
      wram_exec [hany₂, zero₂, one₂, i₂]
      refine ⟨by unfold outerTime; omega, ⟨by wram_simp; rw [hstep, hb]; simp, fun c hc => by
        wram_simp; exact hm₂z c hc, by wram_simp; exact na₂, by wram_simp; exact nb₂,
        fun r hr hn => ?_⟩, by wram_simp⟩
      have hn' := hn
      simp only [outerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      wram_simp
      exact hkeep r hr hn
    | true =>
      rw [hb] at hany₂
      simp only [Bool.toNat_true] at hany₂
      wram_exec [hany₂, zero₂, one₂, i₂]
      refine ⟨by unfold outerTime; omega, ⟨by wram_simp; rw [hstep, hb, all₂]; simp,
        fun c hc => by wram_simp; exact hm₂z c hc, by wram_simp; exact na₂,
        by wram_simp; exact nb₂, fun r hr hn => ?_⟩, by wram_simp⟩
      have hn' := hn
      simp only [outerRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      wram_simp
      exact hkeep r hr hn
  obtain ⟨z₂, hz₂, ⟨hall₂, hm₂, -, -, hr₂⟩, -⟩ := ExecWithin.loop_count (index := i)
    (limit := na) (body := outerBody C) (N := la.length) (T := outerTime C N gR.length lb.length) P
    (fun y hy => hy.2.2.1) hbody (by rw [i₁]; exact Nat.zero_le _) hP0
  rw [i₁, Nat.sub_zero] at hz₂
  refine WP.of_execWithin hz₂ ⟨by omega, ?_, hm₂, hr₂⟩
  rw [hall₂, List.take_length]
  rfl


/-- The instruction bound of the test, for a context of size `cs` and assignments of total size
`s` (it also bounds the scratch). -/
def time (C : MembershipCode O) (N cs s : ℕ) : ℕ :=
  2 * (s * (outerTime C N cs s + 2) + 6) + 12

/-- `outerTime` is monotone in the number of inner pairs. -/
theorem outerTime_mono (C : MembershipCode O) (N cs : ℕ) {n n' : ℕ} (h : n ≤ n') :
    outerTime C N cs n ≤ outerTime C N cs n' := by
  unfold outerTime
  have := Nat.mul_le_mul_right (innerTime C N cs + 2) h
  omega

set_option maxHeartbeats 2000000 in
/-- **The test** (refines `pairSetEqvB`). With the generators `gR` at `pc` and assignments `l`,
`l'` at `pa`, `pb` below the frontier `f`, the program sets `flag` to `1` iff
`pairSetEqvB O gR l l'`, calling the membership code `4 |l| |l'|` times, within
`time C N |gR| (|l| + |l'|)` instructions, in the `CitedRun` shape (the frontier is restored). -/
theorem exec (C : MembershipCode O) {w : ℕ} (hw : 2 ≤ w) (x : Data (44 + C.r)) {N f : ℕ}
    {gR : List (Equiv.Perm (Fin N))} {l l' : List (Equiv.Perm (Fin N) × Equiv.Perm (Fin N))}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpc : PermListAt w x.mem (x.regs pc) gR f) (hl : PairListAt w x.mem (x.regs pa) l f)
    (hl' : PairListAt w x.mem (x.regs pb) l' f)
    (hfit : Fits w (f + time C N gR.length (l.length + l'.length))) :
    CitedRun w (program C) x frontier [pc, pa, pb, nn, beta, half] f
      (time C N gR.length (l.length + l'.length))
      fun y => y.regs flag = (pairSetEqvB O gR l l').toNat := by
  set s := l.length + l'.length with hs
  have hfF : Fits w f := hfit.of_le (by omega)
  have h1 : Fits w 1 := by
    unfold Fits
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcT : ∀ {na nb : ℕ}, na ≤ s → nb ≤ s → 0 < na → 0 < nb →
      Fits w (f + 2 * (N + 1) + citedPolyBound C.c (N + gR.length)) := by
    intro na nb hna hnb hna0 hnb0
    refine hfit.of_le ?_
    have hs1 : 1 ≤ s := by omega
    have hA : outerTime C N gR.length s + 2 ≤ s * (outerTime C N gR.length s + 2) :=
      Nat.le_mul_of_pos_left _ hs1
    have hB : innerTime C N gR.length + 2 ≤ s * (innerTime C N gR.length + 2) :=
      Nat.le_mul_of_pos_left _ hs1
    have hX : 2 * (N + 1) + citedPolyBound C.c (N + gR.length) ≤ innerTime C N gR.length := by
      unfold innerTime congrTime PermInv.time PermMul.time; omega
    have hO : outerTime C N gR.length s = s * (innerTime C N gR.length + 2) + 8 := rfl
    unfold time
    omega
  unfold program
  wram_exec [hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ r : Fin (44 + C.r), r ≠ one → r ≠ zero → r ≠ F0 → r ≠ pp → r ≠ qq →
      x₁.regs r = x.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅; subst hx₁; wram_simp
  have x₁F0 : x₁.regs F0 = f := by subst hx₁; wram_simp [hf]
  have x₁beta : x₁.regs beta = radix w :=
    (k₁ beta (by simp) (by simp) (by simp) (by simp) (by simp)).trans hbeta
  have x₁half : x₁.regs half = w / 2 :=
    (k₁ half (by simp) (by simp) (by simp) (by simp) (by simp)).trans hhalf
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁pc : PermListAt w x₁.mem (x₁.regs pc) gR f := by
    rw [k₁ pc (by simp) (by simp) (by simp) (by simp) (by simp), em₁]; exact hpc
  have x₁pp : x₁.regs pp = x.regs pa := by subst hx₁; wram_simp
  have x₁qq : x₁.regs qq = x.regs pb := by subst hx₁; wram_simp
  obtain ⟨z₁, hz₁, hall₁, hm₁, hr₁⟩ := allAny_exec C hw x₁ (F₀ := f) (gR := gR) (la := l)
    (lb := l') x₁F0 x₁beta x₁half x₁one x₁zero x₁pc (by rw [x₁pp, em₁]; exact hl)
    (by rw [x₁qq, em₁]; exact hl')
    hfF (fun h₁ h₂ => hcT (na := l.length) (nb := l'.length) (by omega) (by omega) h₁ h₂)
  refine WP.of_execWithin hz₁ ?_
  have kr₁ : ∀ r ∈ [pc, pa, pb, nn, beta, half, one, zero, F0], z₁.regs r = x₁.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hr₁ _ (by simp) (by simp [outerRegs])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at kr₁
  obtain ⟨z₁pc, z₁pa, z₁pb, z₁nn, z₁beta, z₁half, z₁one, z₁zero, z₁F0⟩ := kr₁
  have z₁pa' : z₁.regs pa = x.regs pa := by
    rw [z₁pa, k₁ pa (by simp) (by simp) (by simp) (by simp) (by simp)]
  have z₁pb' : z₁.regs pb = x.regs pb := by
    rw [z₁pb, k₁ pb (by simp) (by simp) (by simp) (by simp) (by simp)]
  wram_exec [hall₁, z₁pa', z₁pb']
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = z₁.mem := by subst hx₂; rfl
  have k₂ : ∀ r : Fin (44 + C.r), r ≠ f1 → r ≠ pp → r ≠ qq → x₂.regs r = z₁.regs r := by
    intro r h₁ h₂ h₃; subst hx₂; wram_simp
  have hm₁' : ∀ c < f, z₁.mem c = x.mem c := fun c hc => by rw [hm₁ c hc, em₁]
  have x₂F0 : x₂.regs F0 = f := by rw [k₂ F0 (by simp) (by simp) (by simp), z₁F0, x₁F0]
  have x₂beta : x₂.regs beta = radix w := by
    rw [k₂ beta (by simp) (by simp) (by simp), z₁beta, x₁beta]
  have x₂half : x₂.regs half = w / 2 := by
    rw [k₂ half (by simp) (by simp) (by simp), z₁half, x₁half]
  have x₂one : x₂.regs one = 1 := by rw [k₂ one (by simp) (by simp) (by simp), z₁one, x₁one]
  have x₂zero : x₂.regs zero = 0 := by
    rw [k₂ zero (by simp) (by simp) (by simp), z₁zero, x₁zero]
  have x₂pc : PermListAt w x₂.mem (x₂.regs pc) gR f := by
    rw [k₂ pc (by simp) (by simp) (by simp), z₁pc, k₁ pc (by simp) (by simp) (by simp)
      (by simp) (by simp), em₂]
    exact hpc.mono_mem hm₁'
  have x₂pp : x₂.regs pp = x.regs pb := by subst hx₂; wram_simp
  have x₂qq : x₂.regs qq = x.regs pa := by subst hx₂; wram_simp
  obtain ⟨z₂, hz₂, hall₂, hm₂, hr₂⟩ := allAny_exec C hw x₂ (F₀ := f) (gR := gR) (la := l')
    (lb := l) x₂F0 x₂beta x₂half x₂one x₂zero x₂pc (by rw [x₂pp, em₂]; exact hl'.mono_mem hm₁')
    (by rw [x₂qq, em₂]; exact hl.mono_mem hm₁')
    hfF (fun h₁ h₂ => hcT (na := l'.length) (nb := l.length) (by omega) (by omega) h₁ h₂)
  refine WP.of_execWithin hz₂ ?_
  have kr₂ : ∀ r ∈ [pc, pa, pb, nn, beta, half, one, zero, F0, f1], z₂.regs r = x₂.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hr₂ _ (by simp) (by simp [outerRegs])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at kr₂
  obtain ⟨z₂pc, z₂pa, z₂pb, z₂nn, z₂beta, z₂half, z₂one, z₂zero, z₂F0, z₂f1⟩ := kr₂
  have z₂f1' : z₂.regs f1 = (allAnyB O gR l l').toNat := by
    rw [z₂f1]; subst hx₂; wram_simp [hall₁]
  have z₂zero' : z₂.regs zero = 0 := by rw [z₂zero, x₂zero]
  have z₂F0' : z₂.regs F0 = f := by rw [z₂F0, x₂F0]
  have hO1 := outerTime_mono C N gR.length (show l'.length ≤ s by omega)
  have hO2 := outerTime_mono C N gR.length (show l.length ≤ s by omega)
  have hT1 : l.length * (outerTime C N gR.length l'.length + 2) ≤
      s * (outerTime C N gR.length s + 2) := Nat.mul_le_mul (by omega) (by omega)
  have hT2 : l'.length * (outerTime C N gR.length l.length + 2) ≤
      s * (outerTime C N gR.length s + 2) := Nat.mul_le_mul (by omega) (by omega)
  have hmz : ∀ c < f, z₂.mem c = x.mem c := fun c hc => by rw [hm₂ c hc, em₂, hm₁' c hc]
  have hkeep : ∀ r ∈ [pc, pa, pb, nn, beta, half], z₂.regs r = x.regs r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [z₂pc, k₂ pc (by simp) (by simp) (by simp), z₁pc, k₁ pc (by simp) (by simp) (by simp)
        (by simp) (by simp)]
    · rw [z₂pa, k₂ pa (by simp) (by simp) (by simp), z₁pa, k₁ pa (by simp) (by simp) (by simp)
        (by simp) (by simp)]
    · rw [z₂pb, k₂ pb (by simp) (by simp) (by simp), z₁pb, k₁ pb (by simp) (by simp) (by simp)
        (by simp) (by simp)]
    · rw [z₂nn, k₂ nn (by simp) (by simp) (by simp), z₁nn, k₁ nn (by simp) (by simp) (by simp)
        (by simp) (by simp)]
    · rw [z₂beta, k₂ beta (by simp) (by simp) (by simp), z₁beta, k₁ beta (by simp) (by simp)
        (by simp) (by simp) (by simp)]
    · rw [z₂half, k₂ half (by simp) (by simp) (by simp), z₁half, k₁ half (by simp) (by simp)
        (by simp) (by simp) (by simp)]
  rw [pairSetEqvB_eq_allAnyB]
  cases hA : allAnyB O gR l l' with
  | false =>
    rw [hA] at z₂f1'
    simp only [Bool.toNat_false] at z₂f1'
    wram_exec [z₂f1', z₂zero', z₂F0']
    refine ⟨by unfold time; omega, by wram_simp; simp, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact hmz c hc, fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp <;>
          exact hkeep _ (by simp)⟩
  | true =>
    rw [hA] at z₂f1'
    simp only [Bool.toNat_true] at z₂f1'
    wram_exec [z₂f1', z₂zero', z₂F0', hall₂]
    refine ⟨by unfold time; omega, by wram_simp; simp, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact hmz c hc, fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp <;>
          exact hkeep _ (by simp)⟩

end PairSetEqvW


/-- **The comparison of assignments modulo `R = ⟨gR⟩` as sets of pairs** (`pairSetEqvB`) as an
`EqvCode`, for a constructive-membership code `C` ([KL90], `MembershipCode`). -/
def pairSetEqvCode {O : MembershipOracle} (C : MembershipCode O) :
    EqvCode pairRep permListRep (fun c l l' => pairSetEqvB O c l l') where
  r := 44 + C.r
  code := PairSetEqvW.program C
  pc := PairSetEqvW.pc
  pa := PairSetEqvW.pa
  pb := PairSetEqvW.pb
  nn := PairSetEqvW.nn
  beta := PairSetEqvW.beta
  half := PairSetEqvW.half
  frontier := PairSetEqvW.frontier
  flag := PairSetEqvW.flag
  roles_nodup := by simp [Fin.ext_iff]
  time := PairSetEqvW.time C
  exec {_} x {_ _ _ _ _} hw hbeta hhalf _ hf hc ha hb hfit :=
    PairSetEqvW.exec C hw x hbeta hhalf hf hc ha hb hfit

/-! ### `pairTransversal` on the word RAM -/

namespace PairTransversalW

variable {O : MembershipOracle}

/-- The size of the bank of the two codes of the instance. -/
abbrev bk (C : MembershipCode O) : ℕ := ActOrbitW.bk conjPairsCode (pairSetEqvCode C)

/-- **The transversal of `H/J`** (refines `pairTransversal`): the transversal search with the
conjugation action on assignments (`conjPairsCode`) and their comparison modulo `R`
(`pairSetEqvCode C`). -/
abbrev program (C : MembershipCode O) : Code .standard (52 + bk C) :=
  ActOrbitW.transProgram conjPairsCode (pairSetEqvCode C)

/-- The instruction bound, for degree `N`, `nh` generators of `H`, `nr` generators of `R`, `s`
pairs per assignment, and a transversal of `ℓ` elements. -/
abbrev time (C : MembershipCode O) (N nh nr s ℓ : ℕ) : ℕ :=
  ActOrbitW.transTime conjPairsCode (pairSetEqvCode C) N nh nr s ℓ

/-- The cells used. -/
abbrev alloc (C : MembershipCode O) (N nr s ℓ : ℕ) : ℕ :=
  ActOrbitW.transAlloc conjPairsCode (pairSetEqvCode C) N nr s ℓ

/-- The assignment has one pair per factor of `I_B`. -/
theorem length_assignment (O : MembershipOracle) (OL : SimpleQuotientRepOracle) {N : ℕ}
    (gR : List (Equiv.Perm (Fin N))) (IB : List (List (Equiv.Perm (Fin N)))) :
    (assignment O OL gR IB).length = IB.length := List.length_map _

/-- **`pairTransversal` on the word RAM.** With the word size `w ≥ 2`, `radix w` in `beta`,
`w / 2` in `half`, the generators `gH` of `H` at `pS`, the assignment `assignment O OL gR IB`
at `px0` (`PairListAt`) and the generators `gR` of `R` at `pc` below the frontier `f`, `N` in
`nn`, and `H` normalizing `R` (the hypothesis of `mem_pairStab_iff`, which makes the fuel `N!`
of the orbit search never used up), the program writes `pairTransversal O OL gR gH IB`
(`PermProgListAt`: the elements of the transversal of `H/J` with their programs over `gH`) at the
address in `res`, within `time C N |gH| |gR| |IB| ℓ` instructions for `ℓ` its length. -/
theorem exec (C : MembershipCode O) (OL : SimpleQuotientRepOracle) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (52 + bk C)) {N f : ℕ} {gR gH : List (Equiv.Perm (Fin N))}
    {IB : List (List (Equiv.Perm (Fin N)))}
    (hHR : Normalizes (closureList gH) (closureList gR))
    (hf : x.regs ActOrbitW.frontier = f) (hn : x.regs ActOrbitW.nn = N)
    (hbeta : x.regs ActOrbitW.beta = radix w) (hhalf : x.regs ActOrbitW.half = w / 2)
    (hS : PermListAt w x.mem (x.regs ActOrbitW.pS) gH f)
    (hx₀ : PairListAt w x.mem (x.regs ActOrbitW.px0) (assignment O OL gR IB) f)
    (hc : PermListAt w x.mem (x.regs ActOrbitW.pc) gR f)
    (hfit : Fits w (f + alloc C N gR.length IB.length (pairTransversal O OL gR gH IB).length)) :
    ∃ y, ExecWithin w (program C) x y
        (time C N gH.length gR.length IB.length (pairTransversal O OL gR gH IB).length) ∧
      PermProgListAt w y.mem (y.regs ActOrbitW.res) (pairTransversal O OL gR gH IB)
        (y.regs ActOrbitW.frontier) ∧
      f ≤ y.regs ActOrbitW.res ∧
      y.regs ActOrbitW.frontier ≤
        f + alloc C N gR.length IB.length (pairTransversal O OL gR gH IB).length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs ActOrbitW.pS = x.regs ActOrbitW.pS ∧
      y.regs ActOrbitW.px0 = x.regs ActOrbitW.px0 ∧ y.regs ActOrbitW.pc = x.regs ActOrbitW.pc ∧
      y.regs ActOrbitW.nn = N ∧ y.regs ActOrbitW.beta = radix w ∧
      y.regs ActOrbitW.half = w / 2 := by
  have hlen : (pairTransversal O OL gR gH IB).length =
      (actOrbit (fun g l => conjPairs g l) (fun l l' => pairSetEqvB O gR l l') gH
        (assignment O OL gR IB) N.factorial).length := by
    simp only [pairTransversal, assignOrbit, List.length_map]
  have hsz : pairRep.size (assignment O OL gR IB) = IB.length := length_assignment O OL gR IB
  have hcs : permListRep.size gR = gR.length := rfl
  have hfuel := actProductive_lt_of_card (actSpec_conjPairs O hHR) (assignment O OL gR IB)
    (nat_card_perm_le_factorial N)
  obtain ⟨y, hy, hP, hlo, hhi, hm, h1, h2, h3, h4, h5, h6⟩ :=
    ActOrbitW.transExec conjPairsCode (pairSetEqvCode C) hw x (c := gR)
      (x₀ := assignment O OL gR IB) (fuel := N.factorial) hf hn hbeta hhalf hS hx₀ hc hfuel
      (by rw [hsz, hcs, ← hlen]; exact hfit)
  rw [hsz, hcs, ← hlen] at hy hhi
  exact ⟨y, hy, hP, hlo, hhi, hm, h1, h2, h3, h4, h5, h6⟩

/-- **The transversal of `H/J` within the orbit bound of Lemma 10** (assuming [GK00], under the
hypotheses of `length_pairTransversal_le`): the instruction and cell bounds of `exec` hold at the
orbit bound `∏_{i∈I_B} [S̃ᵢ : R]²` (`= |S_B|²`) in place of the length of the transversal. -/
theorem time_le_orbitBound (hGK : GuralnickKantor.{0}) (C : MembershipCode O)
    (OL : SimpleQuotientRepOracle) {N : ℕ} {gR gH : List (Equiv.Perm (Fin N))}
    {Sg : Subgroup (Equiv.Perm (Fin N))} {Ts IB : List (List (Equiv.Perm (Fin N)))}
    (hTs : IsSimpleFactorList (closureList gR) Sg (Ts.map fun gT => preimageClosure gT gR))
    (hIB : IB.Sublist Ts) (hHR : Normalizes (closureList gH) (closureList gR))
    (hinv : ∀ h ∈ closureList gH, ∀ gT ∈ IB, ∃ gT' ∈ IB,
      preimageClosure gT' gR = (preimageClosure gT gR).map (MulAut.conj h).toMonoidHom) :
    time C N gH.length gR.length IB.length (pairTransversal O OL gR gH IB).length ≤
        time C N gH.length gR.length IB.length
          (IB.map fun gT => ((closureList gR).relIndex (preimageClosure gT gR)) ^ 2).prod ∧
      alloc C N gR.length IB.length (pairTransversal O OL gR gH IB).length ≤
        alloc C N gR.length IB.length
          (IB.map fun gT => ((closureList gR).relIndex (preimageClosure gT gR)) ^ 2).prod := by
  have h := length_pairTransversal_le hGK O OL hTs hIB hHR hinv
  exact ⟨ActOrbitW.transTime_mono _ _ _ _ _ _ h, ActOrbitW.transAlloc_mono _ _ _ _ _ h⟩

/-- **The Schreier generators of `J` on the word RAM** (refines
`actSchreier conjPairs (pairSetEqvB O gR) gH (assignment O OL gR IB) N!`, the list pruned by
`pairStabGens`). Under the hypotheses of `exec`, the program `ActOrbitW.stabProgram` writes the
Schreier generators of the orbit of the assignment, with their programs over `gH`
(`PermProgListAt`), at the address in `out`, within `stabTime … ℓ` instructions for `ℓ` the length
of the transversal. -/
theorem schreier_exec (C : MembershipCode O) (OL : SimpleQuotientRepOracle) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (52 + bk C)) {N f : ℕ} {gR gH : List (Equiv.Perm (Fin N))}
    {IB : List (List (Equiv.Perm (Fin N)))}
    (hHR : Normalizes (closureList gH) (closureList gR))
    (hf : x.regs ActOrbitW.frontier = f) (hn : x.regs ActOrbitW.nn = N)
    (hbeta : x.regs ActOrbitW.beta = radix w) (hhalf : x.regs ActOrbitW.half = w / 2)
    (hS : PermListAt w x.mem (x.regs ActOrbitW.pS) gH f)
    (hx₀ : PairListAt w x.mem (x.regs ActOrbitW.px0) (assignment O OL gR IB) f)
    (hc : PermListAt w x.mem (x.regs ActOrbitW.pc) gR f)
    (hfit : Fits w (f + ActOrbitW.stabAlloc conjPairsCode (pairSetEqvCode C) N gH.length
      gR.length IB.length (pairTransversal O OL gR gH IB).length)) :
    ∃ y, ExecWithin w (ActOrbitW.stabProgram conjPairsCode (pairSetEqvCode C)) x y
        (ActOrbitW.stabTime conjPairsCode (pairSetEqvCode C) N gH.length gR.length IB.length
          (pairTransversal O OL gR gH IB).length) ∧
      PermProgListAt w y.mem (y.regs ActOrbitW.out)
        (actSchreier conjPairs (pairSetEqvB O gR) gH (assignment O OL gR IB) N.factorial)
        (y.regs ActOrbitW.frontier) ∧
      f ≤ y.regs ActOrbitW.out ∧
      y.regs ActOrbitW.frontier ≤ f + ActOrbitW.stabAlloc conjPairsCode (pairSetEqvCode C) N
        gH.length gR.length IB.length (pairTransversal O OL gR gH IB).length ∧
      (∀ a < f, y.mem a = x.mem a) := by
  have hlen : (pairTransversal O OL gR gH IB).length =
      (actOrbit (fun g l => conjPairs g l) (fun l l' => pairSetEqvB O gR l l') gH
        (assignment O OL gR IB) N.factorial).length := by
    simp only [pairTransversal, assignOrbit, List.length_map]
  have hsz : pairRep.size (assignment O OL gR IB) = IB.length := length_assignment O OL gR IB
  have hcs : permListRep.size gR = gR.length := rfl
  have hspec := actSpec_conjPairs O hHR (gH := gH)
  have hfuel := actProductive_lt_of_card hspec (assignment O OL gR IB)
    (nat_card_perm_le_factorial N)
  have hcl := actOrbit_closed hspec (assignment O OL gR IB) (nat_card_perm_le_factorial N)
  obtain ⟨y, hy, hP, hlo, hhi, hm, -⟩ :=
    ActOrbitW.stabExec conjPairsCode (pairSetEqvCode C) hw x (c := gR)
      (x₀ := assignment O OL gR IB) (fuel := N.factorial) hf hn hbeta hhalf hS hx₀ hc hfuel hcl
      (by rw [hsz, hcs, ← hlen]; exact hfit)
  rw [hsz, hcs, ← hlen] at hy hhi
  exact ⟨y, hy, hP, hlo, hhi, hm⟩

end PairTransversalW
end SingleExponentialLIP.WordRAM.PairStabW
