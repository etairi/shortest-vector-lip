import ShortestVectorLIP.WordRAM.Groups.PairStabilizer
import ShortestVectorLIP.Algorithm.KL90.Action

/-!
# [KL90] toolkit on the word RAM (stage W1): orbit enumeration with fuel and a cap

Word-RAM (Level W) refinement of the generic orbit enumeration `actOrbit r S [x₀] fuel` of
`Algorithm/KL90/Action.lean` (Luk93, (3.1) and (3.4)) for a single start point. The search of
`WordRAM/Groups/PairStabilizer.lean` (`PairStabW.ActOrbitW`) computes the same breadth-first rounds,
tracking straight-line programs over `S` with their values; it runs "until a round adds nothing".
The Level-F enumeration of the toolkit stops after `fuel` rounds instead, and after `fuel` rounds
its list can be exponentially long (a coset enumeration of a subgroup of huge index, say), while
its callers use it only when it is short (a guard `length ≤ fuel`) or only through a prefix.
`ActOrbitFW` runs the rounds of `ActOrbitW` (its `init` and `roundBody`, renamed into a bank) under a
round counter and a **cap**: no round is started from a list longer than `cap`. It computes the
capped enumeration exactly on every input, at a cost polynomial in `cap`, `|S|`, `N` and the
contracts' bounds. No result of the paper is proved here.

## Level F

* `orbEntry S (x, p) = (x, eval S p)`; `map_actRound`, `map_actIter`, `actOrbit_eq_map`:
  `KL90.actOrbit r S [x₀] fuel = (PairStabilizer.actOrbit act r S x₀ fuel).map (orbEntry S)` for
  `act g x = g • x` (same rounds, same order, the transversal element is the value of the program);
  `orbitPts_eq_map`, `length_actOrbit_eq`.
* `orbitLoopCap`, **`actOrbitCap r S xs₀ fuel cap`** (toolkit level): `actOrbitCap_prefix` (a prefix
  of `KL90.actOrbit r S xs₀ fuel`), `actOrbitCap_eq_of_length_le` (at most `cap` entries: equal),
  `actOrbitCap_eq_of_le` (`KL90.actOrbit` has at most `cap` entries: equal),
  `length_actOrbitCap_le` (at most `max |xs₀| (cap (|S| + 1))` entries).
* `actIterCap` (search level, the function computed by the program), `UnderCap`,
  `actIterCap_of_productive`, `actIterCap_eq_of_fuel`, `actIterCap_eq_of_cap`,
  `actIterCap_eq_of_stop`, `length_actRounds_succ_le_cap`; the bridge `map_actIterCap`,
  **`actOrbitCap_eq_map`**: `actOrbitCap r S [x₀] fuel cap = (actIterCap act r S cap fuel [(x₀, [])]).map (orbEntry S)`,
  `length_actOrbitCap_eq`, `length_actIterCap_le` (`≤ max 1 (cap (|S| + 1))`).

## Programs

* `ActOrbitFW` (`52 + bk Ca Ce + 3` registers: the registers of `ActOrbitW` at their own indices,
  inputs `pS 20`, `px0 21`, `pc 22`, `nn 23`, `beta 24`, `half 25`, `frontier 26`, output `res 27`;
  then the fuel `fl = 52 + bk`, the round counter `kc = 52 + bk + 1` and the cap `cp = 52 + bk + 2`):
  `program` refines `actIterCap act (rel c) S cap fuel [(x₀, [])]` (`exec`, `exec_rename`), in the
  format `ActListAt` of `ActOrbitW` (per entry: pointers to the point, its program over `S`, and its
  value, the transversal element of `actOrbitCap`). **Costs in a bound `ℓ` on the length of the
  result** (a hypothesis; `ℓ = max 1 (cap (|S| + 1))` always works):
  `time … ℓ = initTime N + ℓ (roundTime … ℓ + 6 + 2) + 8` (`time_mono`) and the cells
  `ActOrbitW.alloc … ℓ`; never the fuel.
-/

namespace ShortestVectorLIP.WordRAM.KL90W

open Cslib.WordRAM Cslib.WordRAM.Multiword
open ShortestVectorLIP.WordRAM
open Algorithm PairStabW

/-! ### Level F: the search of `PairStabilizer` computes `KL90.actOrbit` -/

section BridgeF

variable {N : ℕ} {X : Type*} [MulAction (Equiv.Perm (Fin N)) X]

/-- An entry of the search of `Algorithm/PairStabilizer.lean` (a point and a program over `S`) as
an entry of `KL90.actOrbit` (a point and a transversal element). -/
def orbEntry (S : List (Equiv.Perm (Fin N))) (e : X × SLP) : X × Equiv.Perm (Fin N) :=
  (e.1, SLP.eval S e.2)

/-- The image of a task. -/
def taskImage (S : List (Equiv.Perm (Fin N))) (t : (X × SLP) × ℕ) : X × Equiv.Perm (Fin N) :=
  (S.getD t.2 1 • t.1.1, S.getD t.2 1 * SLP.eval S t.1.2)

variable (act : Equiv.Perm (Fin N) → X → X) (hact : ∀ g x, act g x = g • x)
  (r : X → X → Bool) (S : List (Equiv.Perm (Fin N)))

include hact in
/-- One step of the search is one `orbitAdd`. -/
theorem map_actStep (acc : List (X × SLP)) (t : (X × SLP) × ℕ) :
    (PairStabilizer.actStep act r S acc t).map (orbEntry S) =
      KL90.orbitAdd r (acc.map (orbEntry S)) (taskImage S t) := by
  unfold PairStabilizer.actStep KL90.orbitAdd
  rw [List.any_map]
  have e : (fun z : X × SLP => r (act (S.getD t.2 1) t.1.1) z.1) =
      ((fun e => r (taskImage S t).1 e.1) ∘ orbEntry S) := by
    funext z; simp [taskImage, orbEntry, hact]
  rw [e]
  split_ifs
  · rfl
  · rw [List.map_append, List.map_singleton]
    simp [orbEntry, taskImage, hact]

include hact in
/-- A fold of steps is a fold of `orbitAdd`. -/
theorem map_foldl_actStep (ts : List ((X × SLP) × ℕ)) (acc : List (X × SLP)) :
    (ts.foldl (PairStabilizer.actStep act r S) acc).map (orbEntry S) =
      (ts.map (taskImage S)).foldl (KL90.orbitAdd r) (acc.map (orbEntry S)) := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons, map_actStep act hact]

omit [MulAction (Equiv.Perm (Fin N)) X] in
/-- The generators read by index. -/
theorem map_getD_range (S : List (Equiv.Perm (Fin N))) :
    (List.range S.length).map (fun i => S.getD i 1) = S := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h₂]

/-- The images of the tasks of a round are the images of `orbitImages`. -/
theorem map_actTasks (L : List (X × SLP)) :
    (PairStabilizer.actTasks S L).map (taskImage S) = KL90.orbitImages S (L.map (orbEntry S)) := by
  unfold PairStabilizer.actTasks KL90.orbitImages
  rw [List.map_flatMap, List.flatMap_map]
  congr 1
  funext e
  rw [List.map_map]
  calc _ = ((List.range S.length).map (fun i => S.getD i 1)).map
        (fun s => (s • (orbEntry S e).1, s * (orbEntry S e).2)) := by rw [List.map_map]; rfl
    _ = _ := by rw [map_getD_range]

include hact in
/-- **One round of the search is one round of `KL90.actOrbit`.** -/
theorem map_actRound (L : List (X × SLP)) :
    (PairStabilizer.actRound act r S L).map (orbEntry S) =
      KL90.orbitRound r S (L.map (orbEntry S)) := by
  unfold PairStabilizer.actRound KL90.orbitRound
  rw [map_foldl_actStep act hact, map_actTasks]

include hact in
/-- **The rounds with fuel.** -/
theorem map_actIter : ∀ (k : ℕ) (L : List (X × SLP)),
    (PairStabilizer.actIter act r S k L).map (orbEntry S) =
      KL90.orbitLoop r S k (L.map (orbEntry S))
  | 0, _ => rfl
  | k + 1, L => by
    have hlen : (KL90.orbitRound r S (L.map (orbEntry S))).length = (L.map (orbEntry S)).length ↔
        (PairStabilizer.actRound act r S L).length = L.length := by
      rw [← map_actRound act hact, List.length_map, List.length_map]
    rw [PairStabilizer.actIter, KL90.orbitLoop]
    by_cases h : (PairStabilizer.actRound act r S L).length = L.length
    · rw [ite_eq_left h, ite_eq_left (hlen.2 h)]
    · rw [ite_eq_right h, ite_eq_right (mt hlen.1 h), map_actIter k, map_actRound act hact]

include hact in
/-- **The enumeration of the toolkit is the search of `PairStabilizer`**, entry by entry, with the
values of the programs as transversal elements. -/
theorem actOrbit_eq_map (x₀ : X) (fuel : ℕ) :
    KL90.actOrbit r S [x₀] fuel = (PairStabilizer.actOrbit act r S x₀ fuel).map (orbEntry S) := by
  rw [PairStabilizer.actOrbit, map_actIter act hact]
  rfl

include hact in
/-- The representatives of `KL90.actOrbit` are the points of the search. -/
theorem orbitPts_eq_map (x₀ : X) (fuel : ℕ) :
    KL90.orbitPts r S [x₀] fuel = (PairStabilizer.actOrbit act r S x₀ fuel).map Prod.fst := by
  rw [KL90.orbitPts, actOrbit_eq_map act hact, List.map_map]
  rfl

include hact in
/-- The two enumerations have the same length. -/
theorem length_actOrbit_eq (x₀ : X) (fuel : ℕ) :
    (KL90.actOrbit r S [x₀] fuel).length = (PairStabilizer.actOrbit act r S x₀ fuel).length := by
  rw [actOrbit_eq_map act hact, List.length_map]

end BridgeF

/-! ### Level F: the enumeration with a cap -/

section CapKL90

variable {n : ℕ} {X : Type*} [MulAction (Equiv.Perm (Fin n)) X] {r : X → X → Bool}
  {S : List (Equiv.Perm (Fin n))}

/-- **The rounds with fuel and a cap**: as `KL90.orbitLoop`, but no round is started from a list
longer than `cap`. -/
def orbitLoopCap (r : X → X → Bool) (S : List (Equiv.Perm (Fin n))) (cap : ℕ) :
    ℕ → List (X × Equiv.Perm (Fin n)) → List (X × Equiv.Perm (Fin n))
  | 0, L => L
  | k + 1, L =>
    if cap < L.length then L
    else if (KL90.orbitRound r S L).length = L.length then L
    else orbitLoopCap r S cap k (KL90.orbitRound r S L)

/-- **The capped orbit enumeration**: `KL90.actOrbit` with no round started from more than `cap`
entries. It is a prefix of `KL90.actOrbit` (`actOrbitCap_prefix`), equal to it when it has at
most `cap` entries (`actOrbitCap_eq_of_length_le`) or when `KL90.actOrbit` has
(`actOrbitCap_eq_of_le`), and always short (`length_actOrbitCap_le`). -/
def actOrbitCap (r : X → X → Bool) (S : List (Equiv.Perm (Fin n))) (xs₀ : List X)
    (fuel cap : ℕ) : List (X × Equiv.Perm (Fin n)) :=
  orbitLoopCap r S cap fuel ((xs₀.map fun x => (x, (1 : Equiv.Perm (Fin n)))).foldl (KL90.orbitAdd r) [])

omit [MulAction (Equiv.Perm (Fin n)) X] in
/-- Folding `orbitAdd` adds at most one entry per element. -/
theorem length_foldl_orbitAdd_le (ys acc : List (X × Equiv.Perm (Fin n))) :
    (ys.foldl (KL90.orbitAdd r) acc).length ≤ acc.length + ys.length := by
  induction ys generalizing acc with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    unfold KL90.orbitAdd
    split_ifs
    · simp
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- The images of a list under the generators. -/
theorem length_orbitImages (L : List (X × Equiv.Perm (Fin n))) :
    (KL90.orbitImages S L).length = L.length * S.length := by
  induction L with
  | nil => simp [KL90.orbitImages]
  | cons e L ih =>
    rw [KL90.orbitImages, List.flatMap_cons, List.length_append, List.length_map] at *
    rw [ih, List.length_cons]
    ring

/-- A round at most multiplies the length by `|S| + 1`. -/
theorem length_orbitRound_le (L : List (X × Equiv.Perm (Fin n))) :
    (KL90.orbitRound r S L).length ≤ L.length * (S.length + 1) := by
  refine (length_foldl_orbitAdd_le _ L).trans ?_
  rw [length_orbitImages]
  ring_nf
  omega

/-- A round appends. -/
theorem orbitRound_eq_append (L : List (X × Equiv.Perm (Fin n))) :
    ∃ l, KL90.orbitRound r S L = L ++ l :=
  let ⟨l, h, _⟩ := KL90.foldl_orbitAdd_eq (r := r) (KL90.orbitImages S L) L
  ⟨l, h⟩

/-- The rounds append. -/
theorem orbitLoop_eq_append : ∀ (k : ℕ) (L : List (X × Equiv.Perm (Fin n))),
    ∃ l, KL90.orbitLoop r S k L = L ++ l
  | 0, L => ⟨[], by simp [KL90.orbitLoop]⟩
  | k + 1, L => by
    rw [KL90.orbitLoop]
    split_ifs
    · exact ⟨[], by simp⟩
    · obtain ⟨l, hl⟩ := orbitRound_eq_append (r := r) (S := S) L
      obtain ⟨l', hl'⟩ := orbitLoop_eq_append k (KL90.orbitRound r S L)
      exact ⟨l ++ l', by rw [hl', hl, List.append_assoc]⟩

/-- **The capped rounds are a prefix of the rounds.** -/
theorem orbitLoopCap_prefix (cap : ℕ) : ∀ (k : ℕ) (L : List (X × Equiv.Perm (Fin n))),
    orbitLoopCap r S cap k L <+: KL90.orbitLoop r S k L
  | 0, _ => List.prefix_refl _
  | k + 1, L => by
    by_cases hc : cap < L.length
    · rw [orbitLoopCap, ite_eq_left hc]
      obtain ⟨l, hl⟩ := orbitLoop_eq_append (r := r) (S := S) (k + 1) L
      exact ⟨l, hl.symm⟩
    · rw [orbitLoopCap, ite_eq_right hc, KL90.orbitLoop]
      by_cases h : (KL90.orbitRound r S L).length = L.length
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
        exact orbitLoopCap_prefix cap k _

/-- **Short capped rounds are the rounds.** -/
theorem orbitLoopCap_eq_of_length_le (cap : ℕ) : ∀ (k : ℕ) (L : List (X × Equiv.Perm (Fin n))),
    (orbitLoopCap r S cap k L).length ≤ cap → orbitLoopCap r S cap k L = KL90.orbitLoop r S k L
  | 0, _, _ => rfl
  | k + 1, L, hle => by
    by_cases hc : cap < L.length
    · rw [orbitLoopCap, ite_eq_left hc] at hle
      omega
    · rw [orbitLoopCap, ite_eq_right hc] at hle ⊢
      rw [KL90.orbitLoop]
      by_cases h : (KL90.orbitRound r S L).length = L.length
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h] at hle ⊢
        rw [ite_eq_right h]
        exact orbitLoopCap_eq_of_length_le cap k _ hle

/-- **The capped rounds are short.** -/
theorem length_orbitLoopCap_le (cap : ℕ) : ∀ (k : ℕ) (L : List (X × Equiv.Perm (Fin n))),
    (orbitLoopCap r S cap k L).length ≤ max L.length (cap * (S.length + 1))
  | 0, _ => le_max_left _ _
  | k + 1, L => by
    rw [orbitLoopCap]
    split_ifs with hc h
    · exact le_max_left _ _
    · exact le_max_left _ _
    · refine (length_orbitLoopCap_le cap k _).trans (max_le ?_ (le_max_right _ _))
      refine (length_orbitRound_le L).trans ((Nat.mul_le_mul_right _ (by omega)).trans
        (le_max_right _ _))

/-- The capped enumeration is a prefix of `KL90.actOrbit`. -/
theorem actOrbitCap_prefix (r : X → X → Bool) (S : List (Equiv.Perm (Fin n))) (xs₀ : List X)
    (fuel cap : ℕ) : actOrbitCap r S xs₀ fuel cap <+: KL90.actOrbit r S xs₀ fuel :=
  orbitLoopCap_prefix cap fuel _

/-- **A capped enumeration of at most `cap` entries is `KL90.actOrbit`.** -/
theorem actOrbitCap_eq_of_length_le {xs₀ : List X} {fuel cap : ℕ}
    (h : (actOrbitCap r S xs₀ fuel cap).length ≤ cap) :
    actOrbitCap r S xs₀ fuel cap = KL90.actOrbit r S xs₀ fuel :=
  orbitLoopCap_eq_of_length_le cap fuel _ h

/-- **If `KL90.actOrbit` has at most `cap` entries, the capped enumeration is it.** -/
theorem actOrbitCap_eq_of_le {xs₀ : List X} {fuel cap : ℕ}
    (h : (KL90.actOrbit r S xs₀ fuel).length ≤ cap) :
    actOrbitCap r S xs₀ fuel cap = KL90.actOrbit r S xs₀ fuel :=
  actOrbitCap_eq_of_length_le ((actOrbitCap_prefix r S xs₀ fuel cap).length_le.trans h)

/-- **The capped enumeration is short**: at most `max |xs₀| (cap (|S| + 1))` entries. -/
theorem length_actOrbitCap_le (r : X → X → Bool) (S : List (Equiv.Perm (Fin n))) (xs₀ : List X)
    (fuel cap : ℕ) : (actOrbitCap r S xs₀ fuel cap).length ≤ max xs₀.length (cap * (S.length + 1)) := by
  refine (length_orbitLoopCap_le cap fuel _).trans (max_le ?_ (le_max_right _ _))
  refine (length_foldl_orbitAdd_le _ []).trans ?_
  simp

end CapKL90

section CapF

variable {Γ X : Type*} [Group Γ] {act : Γ → X → X} {r : X → X → Bool} {S : List Γ}

/-- **The rounds of the search with fuel and a cap** (no round is started from a list longer than
`cap`); the Level-F function computed by `ActOrbitFW`. -/
def actIterCap (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (cap : ℕ) :
    ℕ → List (X × SLP) → List (X × SLP)
  | 0, L => L
  | k + 1, L =>
    if cap < L.length then L
    else if (PairStabilizer.actRound act r S L).length = L.length then L
    else actIterCap act r S cap k (PairStabilizer.actRound act r S L)

/-- The capped rounds append. -/
theorem actIterCap_eq_append (cap : ℕ) : ∀ (k : ℕ) (L : List (X × SLP)),
    ∃ l, actIterCap act r S cap k L = L ++ l
  | 0, L => ⟨[], by simp [actIterCap]⟩
  | k + 1, L => by
    rw [actIterCap]
    split_ifs
    · exact ⟨[], by simp⟩
    · exact ⟨[], by simp⟩
    · obtain ⟨l, hl⟩ := PairStabilizer.actRound_eq_append act r S L
      obtain ⟨l', hl'⟩ := actIterCap_eq_append cap k (PairStabilizer.actRound act r S L)
      exact ⟨l ++ l', by rw [hl', hl, List.append_assoc]⟩

/-- The rounds before the `j`-th were started from lists of at most `cap` entries. -/
def UnderCap (act : Γ → X → X) (r : X → X → Bool) (S : List Γ) (L₀ : List (X × SLP))
    (cap j : ℕ) : Prop :=
  ∀ k < j, (actRounds act r S L₀ k).length ≤ cap

/-- After `j ≤ fuel` productive rounds below the cap, the capped search goes on from the list
after `j` rounds with the remaining fuel. -/
theorem actIterCap_of_productive (L₀ : List (X × SLP)) (cap : ℕ) :
    ∀ (j fuel : ℕ), ActProductive act r S L₀ j → UnderCap act r S L₀ cap j → j ≤ fuel →
      actIterCap act r S cap fuel L₀ = actIterCap act r S cap (fuel - j) (actRounds act r S L₀ j)
  | 0, _, _, _, _ => rfl
  | j + 1, fuel, hp, hc, hj => by
    rw [actIterCap_of_productive L₀ cap j fuel (hp.mono (by omega))
      (fun k hk => hc k (by omega)) (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, fuel - j = m + 1 := ⟨fuel - j - 1, by omega⟩
    have hne := hp j (by omega)
    have hcj := hc j (by omega)
    rw [actRounds_succ] at hne
    rw [hm, show fuel - (j + 1) = m by omega, actIterCap, actRounds_succ, ite_eq_right (by omega),
      ite_eq_right hne]

/-- All `fuel` rounds productive below the cap: the list after `fuel` rounds. -/
theorem actIterCap_eq_of_fuel {L₀ : List (X × SLP)} {cap fuel : ℕ}
    (hp : ActProductive act r S L₀ fuel) (hc : UnderCap act r S L₀ cap fuel) :
    actIterCap act r S cap fuel L₀ = actRounds act r S L₀ fuel := by
  rw [actIterCap_of_productive L₀ cap fuel fuel hp hc le_rfl, Nat.sub_self]
  rfl

/-- The cap is reached after `j < fuel` rounds: the list after `j` rounds. -/
theorem actIterCap_eq_of_cap {L₀ : List (X × SLP)} {cap fuel j : ℕ}
    (hp : ActProductive act r S L₀ j) (hc : UnderCap act r S L₀ cap j) (hj : j < fuel)
    (hcap : cap < (actRounds act r S L₀ j).length) :
    actIterCap act r S cap fuel L₀ = actRounds act r S L₀ j := by
  rw [actIterCap_of_productive L₀ cap j fuel hp hc hj.le]
  obtain ⟨m, hm⟩ : ∃ m, fuel - j = m + 1 := ⟨fuel - j - 1, by omega⟩
  rw [hm, actIterCap, ite_eq_left hcap]

/-- The round after `j < fuel` rounds adds nothing: the list after `j` rounds. -/
theorem actIterCap_eq_of_stop {L₀ : List (X × SLP)} {cap fuel j : ℕ}
    (hp : ActProductive act r S L₀ j) (hc : UnderCap act r S L₀ cap j) (hj : j < fuel)
    (hcap : (actRounds act r S L₀ j).length ≤ cap)
    (hstop : (actRounds act r S L₀ (j + 1)).length = (actRounds act r S L₀ j).length) :
    actIterCap act r S cap fuel L₀ = actRounds act r S L₀ j := by
  rw [actIterCap_of_productive L₀ cap j fuel hp hc hj.le]
  obtain ⟨m, hm⟩ : ∃ m, fuel - j = m + 1 := ⟨fuel - j - 1, by omega⟩
  rw [actRounds_succ] at hstop
  rw [hm, actIterCap, ite_eq_right (by omega), ite_eq_left hstop]

/-- The lists of the capped search are no longer than its result. -/
theorem length_actRounds_le_cap {L₀ : List (X × SLP)} {cap fuel j : ℕ}
    (hp : ActProductive act r S L₀ j) (hc : UnderCap act r S L₀ cap j) (hj : j ≤ fuel) :
    (actRounds act r S L₀ j).length ≤ (actIterCap act r S cap fuel L₀).length := by
  rw [actIterCap_of_productive L₀ cap j fuel hp hc hj]
  obtain ⟨l, hl⟩ := actIterCap_eq_append (act := act) (r := r) (S := S) cap (fuel - j)
    (actRounds act r S L₀ j)
  rw [hl, List.length_append]
  omega

/-- **A round run by the capped search is no longer than its result.** -/
theorem length_actRounds_succ_le_cap {L₀ : List (X × SLP)} {cap fuel j : ℕ}
    (hp : ActProductive act r S L₀ j) (hc : UnderCap act r S L₀ cap j) (hj : j < fuel)
    (hcap : (actRounds act r S L₀ j).length ≤ cap) :
    (actRounds act r S L₀ (j + 1)).length ≤ (actIterCap act r S cap fuel L₀).length := by
  rw [actIterCap_of_productive L₀ cap j fuel hp hc hj.le, actRounds_succ]
  obtain ⟨m, hm⟩ : ∃ m, fuel - j = m + 1 := ⟨fuel - j - 1, by omega⟩
  rw [hm, actIterCap, ite_eq_right (by omega)]
  by_cases h : (PairStabilizer.actRound act r S (actRounds act r S L₀ j)).length =
      (actRounds act r S L₀ j).length
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h]
    obtain ⟨l, hl⟩ := actIterCap_eq_append (act := act) (r := r) (S := S) cap m
      (PairStabilizer.actRound act r S (actRounds act r S L₀ j))
    rw [hl, List.length_append]
    omega

end CapF

section CapBridgeF

variable {N : ℕ} {X : Type*} [MulAction (Equiv.Perm (Fin N)) X]
  (act : Equiv.Perm (Fin N) → X → X) (hact : ∀ g x, act g x = g • x)
  (r : X → X → Bool) (S : List (Equiv.Perm (Fin N)))

include hact in
/-- The capped rounds of the search are the capped rounds of the toolkit. -/
theorem map_actIterCap (cap : ℕ) : ∀ (k : ℕ) (L : List (X × SLP)),
    (actIterCap act r S cap k L).map (orbEntry S) = orbitLoopCap r S cap k (L.map (orbEntry S))
  | 0, _ => rfl
  | k + 1, L => by
    have hlen : (KL90.orbitRound r S (L.map (orbEntry S))).length = L.length ↔
        (PairStabilizer.actRound act r S L).length = L.length := by
      rw [← map_actRound act hact, List.length_map]
    rw [actIterCap, orbitLoopCap, List.length_map]
    by_cases hc : cap < L.length
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      by_cases h : (PairStabilizer.actRound act r S L).length = L.length
      · rw [ite_eq_left h, ite_eq_left (hlen.2 h)]
      · rw [ite_eq_right h, ite_eq_right (mt hlen.1 h), map_actIterCap cap k,
          map_actRound act hact]

include hact in
/-- **The capped enumeration is the capped search of `ActOrbitFW`**, entry by entry. -/
theorem actOrbitCap_eq_map (x₀ : X) (fuel cap : ℕ) :
    actOrbitCap r S [x₀] fuel cap = (actIterCap act r S cap fuel [(x₀, [])]).map (orbEntry S) := by
  rw [map_actIterCap act hact]
  rfl

include hact in
/-- The two capped enumerations have the same length. -/
theorem length_actOrbitCap_eq (x₀ : X) (fuel cap : ℕ) :
    (actOrbitCap r S [x₀] fuel cap).length = (actIterCap act r S cap fuel [(x₀, [])]).length := by
  rw [actOrbitCap_eq_map act hact, List.length_map]

include hact in
/-- The capped search from one point has at most `max 1 (cap (|S| + 1))` entries. -/
theorem length_actIterCap_le (x₀ : X) (fuel cap : ℕ) :
    (actIterCap act r S cap fuel [(x₀, [])]).length ≤ max 1 (cap * (S.length + 1)) := by
  rw [← length_actOrbitCap_eq act hact]
  exact length_actOrbitCap_le r S [x₀] fuel cap

end CapBridgeF

/-! ### `ActOrbitFW`: the rounds of `ActOrbitW` under a round counter -/

namespace ActOrbitFW

variable {X : ℕ → Type} {R : PtRep X} {act : ∀ {N : ℕ}, Equiv.Perm (Fin N) → X N → X N}
  {Cx : ℕ → Type} {RC : PtRep Cx} {rel : ∀ {N : ℕ}, Cx N → X N → X N → Bool}

/-- The bank of `ActOrbitW`: register `j` is register `j`. -/
def nb {M : ℕ} : Fin (52 + M) → Fin (52 + M + 3) := natBank (by omega)

theorem nb_injective {M : ℕ} : (nb (M := M)).Injective := natBank_injective _

section Regs

variable {M : ℕ}

/-- Input: the generators (`PermListAt`; `ActOrbitW.pS`, preserved). -/
abbrev pS : Fin (52 + M + 3) := ⟨20, by omega⟩
/-- Input: the start point (`ActOrbitW.px0`, preserved). -/
abbrev px0 : Fin (52 + M + 3) := ⟨21, by omega⟩
/-- Input: the context of the test (`ActOrbitW.pc`, preserved). -/
abbrev pc : Fin (52 + M + 3) := ⟨22, by omega⟩
/-- Input: the degree `N` (`ActOrbitW.nn`, preserved). -/
abbrev nn : Fin (52 + M + 3) := ⟨23, by omega⟩
/-- Holds `radix w` (`ActOrbitW.beta`, preserved). -/
abbrev beta : Fin (52 + M + 3) := ⟨24, by omega⟩
/-- Holds `w / 2` (`ActOrbitW.half`, preserved). -/
abbrev half : Fin (52 + M + 3) := ⟨25, by omega⟩
/-- The frontier (`ActOrbitW.frontier`). -/
abbrev frontier : Fin (52 + M + 3) := ⟨26, by omega⟩
/-- Output: the orbit list (`ActListAt`; `ActOrbitW.res`). -/
abbrev res : Fin (52 + M + 3) := ⟨27, by omega⟩
/-- The array of records of the search (`ActOrbitW.arr`). -/
abbrev arr : Fin (52 + M + 3) := ⟨30, by omega⟩
/-- `1` after a productive round (`ActOrbitW.go`). -/
abbrev go : Fin (52 + M + 3) := ⟨37, by omega⟩
/-- Constant `0` (`ActOrbitW.zero`). -/
abbrev zero : Fin (52 + M + 3) := ⟨48, by omega⟩
/-- Constant `1` (`ActOrbitW.one`). -/
abbrev one : Fin (52 + M + 3) := ⟨49, by omega⟩
/-- Input: the fuel, the number of rounds (preserved). -/
abbrev fl : Fin (52 + M + 3) := ⟨52 + M, by omega⟩
/-- The round counter. -/
abbrev kc : Fin (52 + M + 3) := ⟨52 + M + 1, by omega⟩
/-- Input: the cap (preserved). -/
abbrev cp : Fin (52 + M + 3) := ⟨52 + M + 2, by omega⟩
/-- The length of the list (`ActOrbitW.len`). -/
abbrev len : Fin (52 + M + 3) := ⟨31, by omega⟩

end Regs

theorem nb_ne_fl {M : ℕ} (i : Fin (52 + M)) : nb i ≠ fl := by
  intro e; have h₁ := congrArg Fin.val e; have h₂ := i.2; simp [nb, natBank] at h₁; omega

theorem nb_ne_kc {M : ℕ} (i : Fin (52 + M)) : nb i ≠ kc := by
  intro e; have h₁ := congrArg Fin.val e; have h₂ := i.2; simp [nb, natBank] at h₁; omega

theorem nb_ne_cp {M : ℕ} (i : Fin (52 + M)) : nb i ≠ cp := by
  intro e; have h₁ := congrArg Fin.val e; have h₂ := i.2; simp [nb, natBank] at h₁; omega

/-- The registers read after a write of the counter differ from it. -/
theorem kroles {M : ℕ} : (go : Fin (52 + M + 3)) ≠ kc ∧ (zero : Fin (52 + M + 3)) ≠ kc ∧
    (one : Fin (52 + M + 3)) ≠ kc ∧ (fl : Fin (52 + M + 3)) ≠ kc ∧
    (arr : Fin (52 + M + 3)) ≠ kc ∧ (res : Fin (52 + M + 3)) ≠ kc ∧
    (frontier : Fin (52 + M + 3)) ≠ kc ∧ (fl : Fin (52 + M + 3)) ≠ res ∧
    (cp : Fin (52 + M + 3)) ≠ kc ∧ (cp : Fin (52 + M + 3)) ≠ res := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_,
    fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact absurd (congrArg Fin.val e) (by show (37 : ℕ) ≠ 52 + M + 1; omega)
  · exact absurd (congrArg Fin.val e) (by show (48 : ℕ) ≠ 52 + M + 1; omega)
  · exact absurd (congrArg Fin.val e) (by show (49 : ℕ) ≠ 52 + M + 1; omega)
  · exact absurd (congrArg Fin.val e) (by show 52 + M ≠ 52 + M + 1; omega)
  · exact absurd (congrArg Fin.val e) (by show (30 : ℕ) ≠ 52 + M + 1; omega)
  · exact absurd (congrArg Fin.val e) (by show (27 : ℕ) ≠ 52 + M + 1; omega)
  · exact absurd (congrArg Fin.val e) (by show (26 : ℕ) ≠ 52 + M + 1; omega)
  · exact absurd (congrArg Fin.val e) (by show 52 + M ≠ 27; omega)
  · exact absurd (congrArg Fin.val e) (by show 52 + M + 2 ≠ 52 + M + 1; omega)
  · exact absurd (congrArg Fin.val e) (by show 52 + M + 2 ≠ 27; omega)

/-- A state that agrees with `z` on the bank and in memory has the same bank view. -/
theorem comap_nb_eq {M : ℕ} {z z' : Data (52 + M + 3)} (hr : ∀ i, z'.regs (nb i) = z.regs (nb i))
    (hm : z'.mem = z.mem) : z'.comap nb = z.comap nb := by
  show (⟨z'.regs ∘ nb, z'.mem⟩ : Data (52 + M)) = ⟨z.regs ∘ nb, z.mem⟩
  rw [hm]
  congr 1
  funext i
  exact hr i

/-- Writing the counter leaves the bank view unchanged. -/
theorem comap_set_kc {M : ℕ} (z : Data (52 + M + 3)) (v : ℕ) : (z.set kc v).comap nb = z.comap nb :=
  comap_nb_eq (fun i => by simp [Data.set, Function.update_of_ne (nb_ne_kc i)]) rfl

/-- Stop if the list is longer than the cap; otherwise one round of `ActOrbitW`, then the counter
(past the fuel after a round that added nothing). -/
def roundStep (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    Code .standard (52 + ActOrbitW.bk Ca Ce + 3) := ram[
  if cp < len then [ kc ← fl ] else [
    ⟪(ActOrbitW.roundBody Ca Ce).rename nb⟫; kc ← kc + one;
    if go = zero then [ kc ← fl ] else [ kc ← kc ] ] ]

/-- The rounds, at most `fuel`, none from a list longer than the cap. -/
def roundLoop (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    Code .standard (52 + ActOrbitW.bk Ca Ce + 3) :=
  .loop (.lt kc fl) (roundStep Ca Ce)

/-- **The orbit enumeration with fuel and a cap** (refines `actIterCap`, hence `actOrbitCap`): the
first entry, then at most `fuel` rounds, none from more than `cap` entries; the address of the array
of records in `res`. -/
def program (Ca : ActCode R act) (Ce : EqvCode R RC rel) :
    Code .standard (52 + ActOrbitW.bk Ca Ce + 3) := ram[
  kc ← #0; ⟪(ActOrbitW.init (M := ActOrbitW.bk Ca Ce)).rename nb⟫; ⟪roundLoop Ca Ce⟫;
  res ← arr ]

/-- The instruction bound, for an orbit list of at most `ℓ` entries, `ns` generators, a context of
size `cs` and points of size `s`. -/
def time (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns cs s ℓ : ℕ) : ℕ :=
  ActOrbitW.initTime N + ℓ * (ActOrbitW.roundTime Ca Ce N ns cs s ℓ + 6 + 2) + 8

/-- The cells used: those of `ActOrbitW`. -/
abbrev alloc (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N cs s ℓ : ℕ) : ℕ :=
  ActOrbitW.alloc Ca Ce N cs s ℓ

set_option maxHeartbeats 4000000 in
/-- **The orbit enumeration with fuel and a cap on the word RAM.** With the word size `w ≥ 2`,
`radix w` in `beta`, `w / 2` in `half`, the generators `S` at `pS` (`PermListAt`), the start point
`x₀` at `px0` and the context `c` of the test at `pc` below the frontier `f`, `N` in `nn`, the fuel
in `fl`, the cap in `cp`, and `ℓ` a bound on the length of the result (always
`max 1 (cap (|S| + 1))` works, `length_actIterCap_le`), the program writes the list
`actIterCap act (rel c) S cap fuel [(x₀, [])]` (`ActListAt`; by `actOrbitCap_eq_map` it is
`actOrbitCap (rel c) S [x₀] fuel cap`, which is `KL90.actOrbit (rel c) S [x₀] fuel` when either has
at most `cap` entries) at the address in `res`, within `time … ℓ` instructions. The frontier ends
in `[f, f + alloc … ℓ]`; memory below `f` and the input registers are unchanged. -/
theorem exec (Ca : ActCode R act) (Ce : EqvCode R RC rel) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (52 + ActOrbitW.bk Ca Ce + 3)) {N f : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N}
    {x₀ : X N} {fuel cap ℓ : ℕ} (hf : x.regs frontier = f) (hn : x.regs nn = N)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfl : x.regs fl = fuel)
    (hcp : x.regs cp = cap)
    (hS : PermListAt w x.mem (x.regs pS) S f) (hx₀ : R.At w x.mem (x.regs px0) x₀ f)
    (hc : RC.At w x.mem (x.regs pc) c f)
    (hℓ : (actIterCap act (rel c) S cap fuel [(x₀, [])]).length ≤ ℓ)
    (hfit : Fits w (f + alloc Ca Ce N (RC.size c) (R.size x₀) ℓ)) :
    ∃ y, ExecWithin w (program Ca Ce) x y (time Ca Ce N S.length (RC.size c) (R.size x₀) ℓ) ∧
      ActListAt R w y.mem (y.regs res) S (actIterCap act (rel c) S cap fuel [(x₀, [])])
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc Ca Ce N (RC.size c) (R.size x₀) ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pS = x.regs pS ∧ y.regs px0 = x.regs px0 ∧
      y.regs pc = x.regs pc ∧ y.regs nn = N ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs fl = fuel ∧ y.regs cp = cap := by
  obtain ⟨kgo, kzero, kone, kfl, karr, kres, kfr, kflres, kcp, kcpres⟩ :=
    kroles (M := ActOrbitW.bk Ca Ce)
  set L₀ : List (X N × SLP) := [(x₀, [])] with hL₀
  set E := ActOrbitW.entryAlloc Ca N (R.size x₀) ℓ with hE
  set Res := actIterCap act (rel c) S cap fuel L₀ with hRes
  have hAl : alloc Ca Ce N (RC.size c) (R.size x₀) ℓ =
      N + 6 + ℓ * E + Ce.time N (RC.size c) (R.size x₀ + R.size x₀) := rfl
  have hfit0 : Fits w (f + N + 6) := hfit.of_le (by rw [hAl]; omega)
  have hE1 : 1 ≤ E := by
    rw [hE]; unfold ActOrbitW.entryAlloc ActOrbitW.newAlloc PermMul.alloc; omega
  have hℓE : ℓ ≤ ℓ * E := Nat.le_mul_of_pos_right ℓ hE1
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have hx₁k : x₁.regs kc = 0 := by subst hx₁; wram_simp
  have hx₁fl : x₁.regs fl = fuel := by subst hx₁; wram_simp [hfl]
  have hx₁cp : x₁.regs cp = cap := by subst hx₁; wram_simp [hcp]
  have hx₁nb : x₁.comap nb = x.comap nb :=
    comap_nb_eq (fun i => by subst hx₁; wram_simp [nb_ne_kc]) em₁
  set x' := x₁.comap (nb (M := ActOrbitW.bk Ca Ce)) with hx'
  have hS' : PermListAt w x'.mem (x'.regs ActOrbitW.pS) S f := by rw [hx₁nb]; exact hS
  have hc' : RC.At w x'.mem (x'.regs ActOrbitW.pc) c f := by rw [hx₁nb]; exact hc
  have hx₀' : R.At w x'.mem (x'.regs ActOrbitW.px0) x₀ f := by rw [hx₁nb]; exact hx₀
  wram_call (ActOrbitW.init_exec Ca Ce x' (N := N) (f := f) (S := S) (x₀ := x₀)
      (by rw [hx₁nb]; exact hf) (by rw [hx₁nb]; exact hn) (by rw [hx₁nb]; exact hbeta)
      (by rw [hx₁nb]; exact hhalf) hS' hx₀' hfit0)
    renamed nb_injective with y₀ ⟨⟨hI₀, hF₀, -⟩, hout₀⟩
  let I : ℕ × Bool → Data (52 + ActOrbitW.bk Ca Ce + 3) → Prop := fun s z =>
    ActOrbitW.Inv Ca Ce w x' S f (actRounds act (rel c) S L₀ s.1) (z.comap nb) ∧
      ActOK R.size (R.size x₀) (actRounds act (rel c) S L₀ s.1) ∧
      (z.comap nb).regs ActOrbitW.frontier ≤ f + (N + 6) +
        ((actRounds act (rel c) S L₀ s.1).length - 1) * E ∧
      z.regs fl = fuel ∧ z.regs cp = cap ∧
      (if s.2 then z.regs kc = s.1 ∧ s.1 ≤ fuel ∧ ActProductive act (rel c) S L₀ s.1 ∧
          UnderCap act (rel c) S L₀ cap s.1
       else z.regs kc = fuel ∧ actRounds act (rel c) S L₀ s.1 = Res)
  let μ : ℕ × Bool → ℕ := fun s =>
    if s.2 then ℓ + 1 - (actRounds act (rel c) S L₀ s.1).length else 0
  have hI0 : I (0, true) y₀ := by
    refine ⟨hI₀, actOK_start R.size x₀, ?_, ?_, ?_, ?_⟩
    · show y₀.regs (nb ActOrbitW.frontier) ≤ f + (N + 6) + ([(x₀, [])].length - 1) * E
      rw [hF₀]
      simp only [List.length_singleton, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      omega
    · rw [hout₀ fl (fun j => nb_ne_fl j), hx₁fl]
    · rw [hout₀ cp (fun j => nb_ne_cp j), hx₁cp]
    · refine ⟨by rw [hout₀ kc (fun j => nb_ne_kc j), hx₁k], Nat.zero_le _,
        fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  have hbody : ∀ s z, I s z → (Cond.lt kc fl).Holds z → ∃ s' z',
      ExecWithin w (roundStep Ca Ce) z z'
        (ActOrbitW.roundTime Ca Ce N S.length (RC.size c) (R.size x₀) ℓ + 6) ∧
      I s' z' ∧ μ s' < μ s := by
    rintro ⟨j, b⟩ z ⟨hzI, hzOK, hzbud, hzfl, hzcp, hzb⟩ hcond
    rw [Cond.holds_lt, hzfl] at hcond
    cases b with
    | false => simp only [Bool.false_eq_true, ite_false] at hzb; omega
    | true =>
      simp only [ite_true] at hzb
      obtain ⟨hzk, hjle, hzp, hzc⟩ := hzb
      have hj : j < fuel := by omega
      have hzlen : z.regs len = (actRounds act (rel c) S L₀ j).length := hzI.r_len
      have hLj : (actRounds act (rel c) S L₀ j).length ≤ ℓ :=
        (length_actRounds_le_cap hzp hzc hjle).trans hℓ
      have hpj := length_actRounds_of_productive L₀ hzp
      by_cases hcap : cap < (actRounds act (rel c) S L₀ j).length
      · refine ⟨(j, false), ?_⟩
        unfold roundStep
        wram_exec [hzcp, hzlen, hcap, hzfl]
        refine ⟨⟨?_, hzOK, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only [comap_set_kc]; exact hzI
        · simp only [comap_set_kc]; exact hzbud
        · wram_simp [hzfl]
        · wram_simp [hzcp]
        · exact ⟨by wram_simp [hzfl], (actIterCap_eq_of_cap hzp hzc hj hcap).symm⟩
        · show 0 < ℓ + 1 - (actRounds act (rel c) S L₀ j).length
          omega
      · have hcap' : (actRounds act (rel c) S L₀ j).length ≤ cap := by omega
        have hLℓ : (PairStabilizer.actRound act (rel c) S
            (actRounds act (rel c) S L₀ j)).length ≤ ℓ := by
          rw [← actRounds_succ]
          exact (length_actRounds_succ_le_cap hzp hzc hj hcap').trans hℓ
        obtain ⟨z₁, hz₁, ⟨hI₁, hOK₁, hbud₁, hgo₁⟩, hout₁⟩ :=
          ExecWithin.rename_post nb_injective
            (ActOrbitW.round_exec Ca Ce hw hS' hc' hfit hLℓ (z.comap nb) hzI hzOK hzbud)
        rw [← actRounds_succ] at hI₁ hOK₁ hbud₁ hgo₁
        have hz₁fl : z₁.regs fl = fuel := by rw [hout₁ fl (fun j => nb_ne_fl j), hzfl]
        have hz₁cp : z₁.regs cp = cap := by rw [hout₁ cp (fun j => nb_ne_cp j), hzcp]
        have hz₁k : z₁.regs kc = j := by rw [hout₁ kc (fun j => nb_ne_kc j), hzk]
        have hz₁one : z₁.regs one = 1 := hI₁.r_one
        have hz₁zero : z₁.regs zero = 0 := hI₁.r_zero
        have hgrow := length_le_length_actRound (act := act (N := N)) (r := rel c) (S := S)
          (actRounds act (rel c) S L₀ j)
        rw [← actRounds_succ] at hgrow hLℓ
        have hzc' : UnderCap act (rel c) S L₀ cap (j + 1) := fun k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
          · exact hzc k hk
          · exact hcap'
        by_cases heq : (actRounds act (rel c) S L₀ (j + 1)).length =
            (actRounds act (rel c) S L₀ j).length
        · have hz₁go : z₁.regs go = 0 := by
            have h := hgo₁; rw [ite_eq_left heq] at h; exact h
          refine ⟨(j + 1, false), ?_⟩
          unfold roundStep
          wram_exec [hzcp, hzlen, hcap]
          refine WP.of_execWithin hz₁ ?_
          wram_exec [hz₁k, hz₁one, hz₁go, hz₁zero, hz₁fl]
          refine ⟨⟨?_, hOK₁, ?_, ?_, ?_, ?_⟩, ?_⟩
          · simp only [comap_set_kc]; exact hI₁
          · simp only [comap_set_kc]; exact hbud₁
          · wram_simp [hz₁fl]
          · wram_simp [hz₁cp]
          · refine ⟨by wram_simp [hz₁fl], ?_⟩
            rw [hRes, actIterCap_eq_of_stop hzp hzc hj hcap' heq, actRounds_succ]
            exact actRound_eq_self (by rw [← actRounds_succ]; exact heq)
          · show 0 < ℓ + 1 - (actRounds act (rel c) S L₀ j).length
            omega
        · have hz₁go : z₁.regs go = 1 := by
            have h := hgo₁; rw [ite_eq_right heq] at h; exact h
          refine ⟨(j + 1, true), ?_⟩
          unfold roundStep
          wram_exec [hzcp, hzlen, hcap]
          refine WP.of_execWithin hz₁ ?_
          wram_exec [hz₁k, hz₁one, hz₁go, hz₁zero]
          refine ⟨⟨?_, hOK₁, ?_, ?_, ?_, ?_⟩, ?_⟩
          · simp only [comap_set_kc]; exact hI₁
          · simp only [comap_set_kc]; exact hbud₁
          · wram_simp [hz₁fl]
          · wram_simp [hz₁cp]
          · exact ⟨by wram_simp, by omega, hzp.succ heq, hzc'⟩
          · show ℓ + 1 - (actRounds act (rel c) S L₀ (j + 1)).length <
              ℓ + 1 - (actRounds act (rel c) S L₀ j).length
            omega
  obtain ⟨⟨j, b⟩, y₁, hy₁, ⟨hI₁, -, hbud₁, hfl₁, hcp₁, hb₁⟩, hstop⟩ :=
    ExecWithin.loop_invariant_state I μ hbody hI0
  have hres : actRounds act (rel c) S L₀ j = Res := by
    cases b with
    | false => simp only [Bool.false_eq_true, ite_false] at hb₁; exact hb₁.2
    | true =>
      simp only [ite_true] at hb₁
      obtain ⟨hk, hjle, hp, hcj⟩ := hb₁
      rw [Cond.holds_lt, hk, hfl₁] at hstop
      obtain rfl : j = fuel := by omega
      exact (actIterCap_eq_of_fuel hp hcj).symm
  rw [hres] at hI₁ hbud₁
  have hμ0 : μ (0, true) = ℓ := by
    show (if true = true then ℓ + 1 - (actRounds act (rel c) S L₀ 0).length else 0) = ℓ
    simp [actRounds, hL₀]
  rw [hμ0] at hy₁
  refine WP.seq (WP.of_execWithin (c := roundLoop Ca Ce) hy₁ ?_)
  have hKE : (Res.length - 1) * E ≤ ℓ * E := Nat.mul_le_mul_right _ (by omega)
  have hxr : ∀ i : Fin (52 + ActOrbitW.bk Ca Ce), x'.regs i = x.regs (nb i) := fun i => by
    rw [hx₁nb]; rfl
  wram_exec
  refine ⟨by unfold time; omega, ?_, ?_, ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact hI₁.list
  · wram_simp
    exact hI₁.fr
  · wram_simp
    have := hbud₁
    rw [hAl]
    show y₁.regs frontier ≤ _
    exact this.trans (by omega)
  · wram_simp
    rw [show y₁.mem a = x'.mem a from hI₁.mem a ha, hx₁nb]
    rfl
  · wram_simp
    exact hI₁.r_pS.trans (hxr _)
  · wram_simp
    exact hI₁.r_px0.trans (hxr _)
  · wram_simp
    exact hI₁.r_pc.trans (hxr _)
  · wram_simp
    exact hI₁.r_nn
  · wram_simp
    exact hI₁.r_beta
  · wram_simp
    exact hI₁.r_half
  · wram_simp [hfl₁]
  · wram_simp [hcp₁]

/-- `ActOrbitFW.exec` for the program run on the registers chosen by an injective `g`; the
registers outside the image of `g` keep their contents. -/
theorem exec_rename (Ca : ActCode R act) (Ce : EqvCode R RC rel) {r' w : ℕ}
    (g : Fin (52 + ActOrbitW.bk Ca Ce + 3) → Fin r') (hg : g.Injective) (hw : 2 ≤ w) (x : Data r')
    {N f : ℕ} {S : List (Equiv.Perm (Fin N))} {c : Cx N} {x₀ : X N} {fuel cap ℓ : ℕ}
    (hf : x.regs (g frontier) = f) (hn : x.regs (g nn) = N)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hfl : x.regs (g fl) = fuel) (hcp : x.regs (g cp) = cap)
    (hS : PermListAt w x.mem (x.regs (g pS)) S f)
    (hx₀ : R.At w x.mem (x.regs (g px0)) x₀ f) (hc : RC.At w x.mem (x.regs (g pc)) c f)
    (hℓ : (actIterCap act (rel c) S cap fuel [(x₀, [])]).length ≤ ℓ)
    (hfit : Fits w (f + alloc Ca Ce N (RC.size c) (R.size x₀) ℓ)) :
    ∃ y, ExecWithin w ((program Ca Ce).rename g) x y
        (time Ca Ce N S.length (RC.size c) (R.size x₀) ℓ) ∧
      ActListAt R w y.mem (y.regs (g res)) S (actIterCap act (rel c) S cap fuel [(x₀, [])])
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc Ca Ce N (RC.size c) (R.size x₀) ℓ ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g pS) = x.regs (g pS) ∧
      y.regs (g px0) = x.regs (g px0) ∧ y.regs (g pc) = x.regs (g pc) ∧ y.regs (g nn) = N ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g fl) = fuel ∧
      y.regs (g cp) = cap ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec Ca Ce hw (x.comap g) hf hn hbeta hhalf hfl hcp hS hx₀ hc hℓ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

/-- `time` is monotone in the length bound. -/
theorem time_mono (Ca : ActCode R act) (Ce : EqvCode R RC rel) (N ns cs s : ℕ) {ℓ ℓ' : ℕ}
    (h : ℓ ≤ ℓ') : time Ca Ce N ns cs s ℓ ≤ time Ca Ce N ns cs s ℓ' := by
  unfold time
  have := ActOrbitW.roundTime_mono Ca Ce N ns cs s h
  have := Nat.mul_le_mul h (Nat.add_le_add_right (Nat.add_le_add_right this 6) 2)
  omega

end ActOrbitFW

end ShortestVectorLIP.WordRAM.KL90W
