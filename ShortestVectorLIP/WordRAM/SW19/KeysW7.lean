import ShortestVectorLIP.WordRAM.SW19.KeysW6
import ShortestVectorLIP.WordRAM.Machine.GDriver

/-!
# [SW19] on the word RAM: the serialization as a coroutine (M9, W2, part 7)

The serialization `ser O : HFObj N → List ℕ` of stage F2 (`Algorithm/SW19/KeysSer.lean`) is a
structural recursion over the nested inductive `HFObj N`. The word RAM has no recursion, so it runs
on the generic explicit-stack machine of `Algorithm/GenCoroutine.lean` (and its word-RAM driver
`WordRAM/Machine/GDriver.lean`). This file presents one level of the serialization as a coroutine
and proves that the machine computes `ser O X`. It proves no numbered statement of [SW19] or of the
paper.

## The coroutine (`SerCo.co O N`)

* Requests are objects, answers are word lists, states are triples `(X, j, acc)`: the node, the
  index of the entry requested last, and the serializations of the entries before it.
* `start X`: a vertex or a coset (or an empty tuple or set) is done at once (`finish O X []`);
  otherwise the first entry is requested.
* `resume (X, j, acc) a`: the next entry is requested, or the node is finished from `acc ++ [a]`
  (`finishNode`: concatenation for a tuple, `Keys.sortDedup` then concatenation for a set).

## Main results

* `SerCo.computes`: the coroutine computes `SerCo.step O` (one level, `ser_eq_step`);
* `SerCo.fuelRec_eq_ser`: with fuel at least the depth, the recursion tied by fuel is `ser O`;
  `SerCo.gMachineRun_eq_ser`: the machine computes `ser O X`;
* `SerCo.execNodes_le`: the executed call tree has at most `Keys.objSize X` nodes;
* `SerCo.execCall_sub`, `SerCo.execResume_shape`: the executed calls are subobjects with enough
  fuel, and the executed resumptions are at states `(Y, j, (children Y).take j |>.map (ser O))`;
* `depth_le_of_hfObjAt`: the depth of an object stored below `f` is at most `f` (the addresses on
  a path of the tree are distinct, since the memory determines the object, `hfObjAt_unique`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open Algorithm Algorithm.SW19

namespace SerCo

variable (O : MembershipOracle) {N : ℕ}

/-! ### One level of the serialization -/

/-- The entries of a node (none for a vertex or a coset). -/
def children : HFObj N → List (HFObj N)
  | .vertex _ => []
  | .coset _ _ => []
  | .tuple l => l
  | .set l => l

/-- The serialization of a node from the serializations `acc` of its entries. -/
def finish : HFObj N → List (List ℕ) → List ℕ
  | .vertex v, _ => Keys.frame 0 [(v : ℕ)]
  | .coset ρ S, _ => Keys.frame 1 (cosetKey O (ρ, S))
  | .tuple _, acc => Keys.frame 2 acc.flatten
  | .set _, acc => Keys.frame 3 (Keys.sortDedup acc).flatten

/-- The end of a node after its entries (the empty list for a vertex or a coset, which never
suspend). -/
def finishNode : HFObj N → List (List ℕ) → List ℕ
  | .tuple _, acc => Keys.frame 2 acc.flatten
  | .set _, acc => Keys.frame 3 (Keys.sortDedup acc).flatten
  | _, _ => []

/-- **One level of the serialization**, with the entries answered by `f`. -/
def step (f : HFObj N → List ℕ) (X : HFObj N) : List ℕ :=
  finish O X ((children X).map f)

/-- **`ser` is a fixed point of `step`.** -/
theorem ser_eq_step (X : HFObj N) : ser O X = step O (ser O) X := by
  cases X with
  | vertex v => rw [ser_vertex]; rfl
  | coset ρ S => rw [ser_coset]; rfl
  | tuple l => rw [ser_tuple]; rfl
  | set l => rw [ser_set]; rfl

/-- On a node with entries, `finishNode` is `finish`. -/
theorem finishNode_eq {X : HFObj N} (h : 0 < (children X).length) (acc : List (List ℕ)) :
    finishNode X acc = finish O X acc := by
  cases X with
  | vertex v => simp [children] at h
  | coset ρ S => simp [children] at h
  | tuple l => rfl
  | set l => rfl

/-! ### The coroutine -/

/-- The suspended states: the node, the index of the entry requested last, and the
serializations of the entries before it. -/
abbrev St (N : ℕ) : Type := HFObj N × ℕ × List (List ℕ)

/-- The first transition: done at once without entries, otherwise request the first entry. -/
def start (X : HFObj N) : GYield (St N) (HFObj N) (List ℕ) :=
  if h : 0 < (children X).length then .call (children X)[0] (X, 0, [])
  else .done (finish O X [])

/-- Resume after the answer `a` for the entry `j`: request the next entry, or finish the node. -/
def resume (s : St N) (a : List ℕ) : GYield (St N) (HFObj N) (List ℕ) :=
  if h : s.2.1 + 1 < (children s.1).length then
    .call (children s.1)[s.2.1 + 1] (s.1, s.2.1 + 1, s.2.2 ++ [a])
  else .done (finishNode s.1 (s.2.2 ++ [a]))

/-- **The coroutine of the serialization.** -/
def co (N : ℕ) : GStepCo (HFObj N) (HFObj N) (List ℕ) :=
  ⟨St N, start O (N := N), resume (N := N)⟩

/-- The request bound: the number of entries. -/
def reqs (X : HFObj N) : ℕ := (children X).length

/-- Running from the request of the entry `j`, with the answers of the earlier entries. -/
theorem run_from (f : HFObj N → List ℕ) (X : HFObj N) :
    ∀ (m j : ℕ) (hj : j < (children X).length), j + m + 1 = (children X).length →
      GYield.run (resume (N := N)) f (m + 1)
          (.call (children X)[j] (X, j, ((children X).take j).map f)) =
        some (finish O X ((children X).map f)) := by
  intro m
  induction m with
  | zero =>
    intro j hj hm
    rw [GYield.run_succ_call, resume]
    simp only
    rw [dite_eq_right (by omega), GYield.run_done, finishNode_eq O (by omega)]
    have e : ((children X).take j).map f ++ [f (children X)[j]] =
        ((children X).take (j + 1)).map f := by
      rw [List.take_succ_eq_append_getElem hj, List.map_append]
      rfl
    rw [e, List.take_of_length_le (by omega)]
  | succ m ih =>
    intro j hj hm
    rw [GYield.run_succ_call, resume]
    simp only
    rw [dite_eq_left (by omega)]
    have e : ((children X).take j).map f ++ [f (children X)[j]] =
        ((children X).take (j + 1)).map f := by
      rw [List.take_succ_eq_append_getElem hj, List.map_append]
      rfl
    rw [e]
    exact ih (j + 1) (by omega) (by omega)

/-- **The coroutine computes one level of the serialization.** -/
theorem computes (N : ℕ) : (co O N).Computes (step O) (reqs (N := N)) := by
  intro f X
  show GYield.run (resume (N := N)) f (children X).length (start O X) = some (step O f X)
  unfold start step
  by_cases h : 0 < (children X).length
  · rw [dite_eq_left h]
    obtain ⟨m, hm⟩ : ∃ m, (children X).length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hm]
    have := run_from O f X m 0 h (by omega)
    simpa using this
  · rw [dite_eq_right h, GYield.run_done]
    have h0 : children X = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h0]
    rfl

/-- The requests issued from the entry `j` on are the remaining entries. -/
theorem calls_from (f : HFObj N → List ℕ) (X : HFObj N) :
    ∀ (m j : ℕ) (hj : j < (children X).length), j + m + 1 = (children X).length →
      GYield.calls (resume (N := N)) f (m + 1)
          (.call (children X)[j] (X, j, ((children X).take j).map f)) =
        (children X).drop j := by
  intro m
  induction m with
  | zero =>
    intro j hj hm
    rw [GYield.calls_succ_call, resume]
    simp only
    rw [dite_eq_right (by omega), GYield.calls_done, List.drop_eq_getElem_cons hj,
      List.drop_eq_nil_of_le (by omega)]
  | succ m ih =>
    intro j hj hm
    rw [GYield.calls_succ_call, resume]
    simp only
    rw [dite_eq_left (by omega)]
    have e : ((children X).take j).map f ++ [f (children X)[j]] =
        ((children X).take (j + 1)).map f := by
      rw [List.take_succ_eq_append_getElem hj, List.map_append]
      rfl
    rw [e, ih (j + 1) (by omega) (by omega), List.drop_eq_getElem_cons hj]

/-- **The requests of a node are its entries**, whatever the answers. -/
theorem callsOf_eq (N : ℕ) (f : HFObj N → List ℕ) (X : HFObj N) :
    (co O N).callsOf f reqs X = children X := by
  show GYield.calls (resume (N := N)) f (children X).length (start O X) = children X
  unfold start
  by_cases h : 0 < (children X).length
  · rw [dite_eq_left h]
    obtain ⟨m, hm⟩ : ∃ m, (children X).length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hm]
    have := calls_from f X m 0 h (by omega)
    simpa using this
  · rw [dite_eq_right h, GYield.calls_done]
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm

/-- The suspensions issued from the entry `j` on. -/
theorem suspensions_from (f : HFObj N → List ℕ) (X : HFObj N) :
    ∀ (m j : ℕ) (hj : j < (children X).length), j + m + 1 = (children X).length →
      ∀ p ∈ GYield.suspensions (resume (N := N)) f (m + 1)
          (.call (children X)[j] (X, j, ((children X).take j).map f)),
        ∃ k, ∃ hk : k < (children X).length,
          p = ((children X)[k], (X, k, ((children X).take k).map f)) := by
  intro m
  induction m with
  | zero =>
    intro j hj hm p hp
    rw [GYield.suspensions_succ_call, resume] at hp
    simp only at hp
    rw [dite_eq_right (by omega), GYield.suspensions_done] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨j, hj, rfl⟩
    · exact absurd hp List.not_mem_nil
  | succ m ih =>
    intro j hj hm p hp
    rw [GYield.suspensions_succ_call, resume] at hp
    simp only at hp
    rw [dite_eq_left (by omega)] at hp
    have e : ((children X).take j).map f ++ [f (children X)[j]] =
        ((children X).take (j + 1)).map f := by
      rw [List.take_succ_eq_append_getElem hj, List.map_append]
      rfl
    rw [e] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨j, hj, rfl⟩
    · exact ih (j + 1) (by omega) (by omega) p hp

/-- **The suspensions of a node**: at the entry `k`, the state `(X, k, answers before k)`. -/
theorem mem_suspensions (N : ℕ) (f : HFObj N → List ℕ) (X : HFObj N) (p : HFObj N × St N)
    (hp : p ∈ GYield.suspensions (resume (N := N)) f (reqs X) (start O X)) :
    ∃ k, ∃ hk : k < (children X).length,
      p = ((children X)[k], (X, k, ((children X).take k).map f)) := by
  unfold reqs start at hp
  by_cases h : 0 < (children X).length
  · rw [dite_eq_left h] at hp
    obtain ⟨m, hm⟩ : ∃ m, (children X).length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hm] at hp
    have := suspensions_from f X m 0 h (by omega) p
    simp only [List.take_zero, List.map_nil] at this
    exact this hp
  · rw [dite_eq_right h, GYield.suspensions_done] at hp
    exact absurd hp List.not_mem_nil

/-! ### Depth, fuel and the size of the executed call tree -/

mutual

/-- The depth of an object: `1` for a vertex or a coset, one more than its deepest entry for a
tuple or a set. -/
def depth : HFObj N → ℕ
  | .vertex _ => 1
  | .coset _ _ => 1
  | .tuple l => depthList l + 1
  | .set l => depthList l + 1

/-- The largest depth in a list of objects (mutual with `depth`). -/
def depthList : List (HFObj N) → ℕ
  | [] => 0
  | X :: l => max (depth X) (depthList l)

end

/-- Every object has depth at least `1`. -/
theorem one_le_depth (X : HFObj N) : 1 ≤ depth X := by
  cases X <;> simp [depth]

/-- The depth of an entry is at most the largest depth of the list. -/
theorem depth_le_depthList {l : List (HFObj N)} {Y : HFObj N} (h : Y ∈ l) :
    depth Y ≤ depthList l := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons X l ih =>
    rw [depthList]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- **An entry is less deep than its node.** -/
theorem depth_lt_of_mem_children {X Y : HFObj N} (h : Y ∈ children X) : depth Y < depth X := by
  cases X with
  | vertex v => exact absurd h List.not_mem_nil
  | coset ρ S => exact absurd h List.not_mem_nil
  | tuple l => have := depth_le_depthList (l := l) h; rw [depth]; omega
  | set l => have := depth_le_depthList (l := l) h; rw [depth]; omega

/-- An entry is no larger than its node. -/
theorem objSize_le_of_mem_children {X Y : HFObj N} (h : Y ∈ children X) :
    Keys.objSize Y ≤ Keys.objSize X := by
  cases X with
  | vertex v => exact absurd h List.not_mem_nil
  | coset ρ S => exact absurd h List.not_mem_nil
  | tuple l =>
    change Y ∈ l at h
    rw [Keys.objSize, Keys.objListSize_eq_sum]
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := Keys.objSize) h)
    omega
  | set l =>
    change Y ∈ l at h
    rw [Keys.objSize, Keys.objListSize_eq_sum]
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := Keys.objSize) h)
    omega

/-- **With fuel at least the depth, the recursion tied by fuel is the serialization.** -/
theorem fuelRec_eq_ser (X : HFObj N) :
    ∀ k, depth X ≤ k → GMachine.fuelRec ([] : List ℕ) (step O) k X = ser O X := by
  induction X using CanonTransporter.hfObj_induction with
  | vertex v =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [depth] at hk; omega⟩
    rw [GMachine.fuelRec_succ, ser_eq_step]
    rfl
  | coset ρ S =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [depth] at hk; omega⟩
    rw [GMachine.fuelRec_succ, ser_eq_step]
    rfl
  | tuple l ih =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [depth] at hk; omega⟩
    rw [GMachine.fuelRec_succ, ser_eq_step, step, step]
    congr 1
    refine List.map_congr_left fun x hx => ih x hx k' ?_
    have := depth_le_depthList (l := l) hx
    simp [depth] at hk
    omega
  | set l ih =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [depth] at hk; omega⟩
    rw [GMachine.fuelRec_succ, ser_eq_step, step, step]
    congr 1
    refine List.map_congr_left fun x hx => ih x hx k' ?_
    have := depth_le_depthList (l := l) hx
    simp [depth] at hk
    omega

/-- **The machine computes the serialization**, with `2 ·` (the number of executed calls) steps. -/
theorem gMachineRun_eq_ser (N : ℕ) (X : HFObj N) {k : ℕ} (hk : depth X ≤ k) :
    gMachineRun (co O N) [] (2 * GMachine.execNodes (co O N) [] reqs (step O) k X)
      (GMachine.Config.init k X) = some (ser O X) := by
  rw [GMachine.gMachineRun_eq_fuelRec_of_nodes [] (computes O N) k X le_rfl,
    fuelRec_eq_ser O X k hk]

/-- **The executed call tree has at most `Keys.objSize X` nodes**, whatever the fuel. -/
theorem execNodes_le (N : ℕ) (X : HFObj N) :
    ∀ k, GMachine.execNodes (co O N) [] reqs (step O) k X ≤ Keys.objSize X := by
  induction X using CanonTransporter.hfObj_induction with
  | vertex v =>
    intro k
    cases k with
    | zero => exact Keys.one_le_objSize _
    | succ k =>
      rw [GMachine.execNodes_succ, callsOf_eq]
      simp [children, Keys.objSize]
  | coset ρ S =>
    intro k
    cases k with
    | zero => exact Keys.one_le_objSize _
    | succ k =>
      rw [GMachine.execNodes_succ, callsOf_eq]
      simp [children, Keys.objSize]
  | tuple l ih =>
    intro k
    cases k with
    | zero => exact Keys.one_le_objSize _
    | succ k =>
      rw [GMachine.execNodes_succ, callsOf_eq, Keys.objSize, Keys.objListSize_eq_sum]
      have := List.sum_le_sum (l := l) (f := GMachine.execNodes (co O N) [] reqs (step O) k)
        (g := Keys.objSize) fun x hx => ih x hx k
      simp only [children]
      omega
  | set l ih =>
    intro k
    cases k with
    | zero => exact Keys.one_le_objSize _
    | succ k =>
      rw [GMachine.execNodes_succ, callsOf_eq, Keys.objSize, Keys.objListSize_eq_sum]
      have := List.sum_le_sum (l := l) (f := GMachine.execNodes (co O N) [] reqs (step O) k)
        (g := Keys.objSize) fun x hx => ih x hx k
      simp only [children]
      omega

/-- `Y` is a subobject of `X` (reflexive-transitive closure of the entries). -/
inductive Sub : HFObj N → HFObj N → Prop
  /-- An object is a subobject of itself. -/
  | refl (X : HFObj N) : Sub X X
  /-- An entry of a subobject is a subobject. -/
  | child {X Y Z : HFObj N} : Sub Z X → Y ∈ children Z → Sub Y X

/-- A subobject is no larger. -/
theorem Sub.objSize_le {X Y : HFObj N} (h : Sub Y X) : Keys.objSize Y ≤ Keys.objSize X := by
  induction h with
  | refl => exact le_rfl
  | child _ hY ih => exact (objSize_le_of_mem_children hY).trans ih

/-- **The executed calls are subobjects with enough fuel.** -/
theorem execCall_sub (N : ℕ) {X : HFObj N} {k : ℕ} (hk : depth X ≤ k) {k' : ℕ} {Y : HFObj N}
    (h : GMachine.ExecCall (co O N) [] reqs (step O) k X k' Y) : Sub Y X ∧ depth Y ≤ k' := by
  induction h with
  | root => exact ⟨Sub.refl X, hk⟩
  | child _ hr ih =>
    obtain ⟨hs, hd⟩ := ih
    rw [GMachine.execCalls, callsOf_eq] at hr
    exact ⟨Sub.child hs hr, by have := depth_lt_of_mem_children hr; omega⟩

/-- **The executed resumptions**: at a subobject `Y` of `X`, after the entry `j`, with the
serializations of the earlier entries; the answer is the serialization of the entry `j`. -/
theorem execResume_shape (N : ℕ) {X : HFObj N} {k : ℕ} (hk : depth X ≤ k) {r : HFObj N}
    {s : St N} {a : List ℕ} (h : GMachine.ExecResume (co O N) [] reqs (step O) k X r s a) :
    ∃ Y j, ∃ hj : j < (children Y).length, Sub Y X ∧
      s = (Y, j, ((children Y).take j).map (ser O)) ∧ a = ser O (children Y)[j] := by
  obtain ⟨k', Y, hc, hs, rfl⟩ := h
  obtain ⟨hsub, hd⟩ := execCall_sub O N hk hc
  obtain ⟨j, hj, hp⟩ := mem_suspensions O N _ Y (r, s) hs
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  have hfuel : ∀ x ∈ children Y, GMachine.fuelRec ([] : List ℕ) (step O) k' x = ser O x :=
    fun x hx => fuelRec_eq_ser O x k' (by have := depth_lt_of_mem_children hx; omega)
  refine ⟨Y, j, hj, hsub, ?_, hfuel _ (List.getElem_mem hj)⟩
  congr 2
  exact List.map_congr_left fun x hx => hfuel x (List.mem_of_mem_take hx)

/-- The executed start transitions are at subobjects. -/
theorem execStart_sub (N : ℕ) {X : HFObj N} {k : ℕ} (hk : depth X ≤ k) {r : HFObj N}
    (h : GMachine.ExecStart (co O N) [] reqs (step O) k X r) : Sub r X := by
  obtain ⟨k', hc⟩ := h
  exact (execCall_sub O N hk hc).1

end SerCo

/-! ### The depth of a stored object -/

section Depth

variable {w : ℕ} {m : ℕ → ℕ} {N : ℕ}

/-- **The memory determines the stored object.** -/
theorem hfObjAt_unique {p f f' : ℕ} {X Y : HFObj N} (h : HFObjAt w m p X f)
    (h' : HFObjAt w m p Y f') : X = Y := by
  induction h generalizing Y f' with
  | vertex v hp htag hv =>
    cases h' with
    | vertex v' _ _ hv' => rw [Fin.ext (hv.symm.trans hv')]
    | coset _ _ _ htag' _ _ => rw [htag] at htag'; exact absurd htag' (by decide)
    | tuple _ _ htag' _ _ => rw [htag] at htag'; exact absurd htag' (by decide)
    | set _ _ htag' _ _ => rw [htag] at htag'; exact absurd htag' (by decide)
  | coset ρ S hp htag hρ hS =>
    cases h' with
    | vertex _ _ htag' _ => rw [htag] at htag'; exact absurd htag' (by decide)
    | coset ρ' S' _ _ hρ' hS' => rw [hρ.unique hρ', hS.unique hS']
    | tuple _ _ htag' _ _ => rw [htag] at htag'; exact absurd htag' (by decide)
    | set _ _ htag' _ _ => rw [htag] at htag'; exact absurd htag' (by decide)
  | tuple l hp htag hlen _ ih =>
    cases h' with
    | vertex _ _ htag' _ => rw [htag] at htag'; exact absurd htag' (by decide)
    | coset _ _ _ htag' _ _ => rw [htag] at htag'; exact absurd htag' (by decide)
    | tuple l' _ _ hlen' hl' =>
      have hl : l.length = l'.length := by rw [← hlen, hlen']
      rw [List.ext_getElem hl fun i h₁ h₂ => ih i h₁ (hl' i h₂)]
    | set _ _ htag' _ _ => rw [htag] at htag'; exact absurd htag' (by decide)
  | set l hp htag hlen _ ih =>
    cases h' with
    | vertex _ _ htag' _ => rw [htag] at htag'; exact absurd htag' (by decide)
    | coset _ _ _ htag' _ _ => rw [htag] at htag'; exact absurd htag' (by decide)
    | tuple _ _ htag' _ _ => rw [htag] at htag'; exact absurd htag' (by decide)
    | set l' _ _ hlen' hl' =>
      have hl : l.length = l'.length := by rw [← hlen, hlen']
      rw [List.ext_getElem hl fun i h₁ h₂ => ih i h₁ (hl' i h₂)]

/-- A stored object lies at an address below `f`. -/
theorem hfObjAt_lt {p f : ℕ} {X : HFObj N} (h : HFObjAt w m p X f) : p < f := by
  cases h <;> omega

/-- Some entry of a list is at least as deep as a given depth below the largest depth. -/
theorem exists_mem_depth_ge {l : List (HFObj N)} {d : ℕ} (h : 1 ≤ d)
    (hd : d ≤ SerCo.depthList l) : ∃ Y ∈ l, d ≤ SerCo.depth Y := by
  induction l with
  | nil => simp [SerCo.depthList] at hd; omega
  | cons X l ih =>
    rw [SerCo.depthList] at hd
    by_cases hX : d ≤ SerCo.depth X
    · exact ⟨X, List.mem_cons_self, hX⟩
    · obtain ⟨Y, hY, hdY⟩ := ih (by omega)
      exact ⟨Y, List.mem_cons_of_mem X hY, hdY⟩

/-- Every depth up to the depth of a stored object is the depth of some stored subobject. -/
theorem exists_hfObjAt_depth {f : ℕ} : ∀ (X : HFObj N) (p : ℕ), HFObjAt w m p X f →
    ∀ d, 1 ≤ d → d ≤ SerCo.depth X → ∃ a, ∃ Y : HFObj N, HFObjAt w m a Y f ∧ SerCo.depth Y = d := by
  intro X
  induction X using CanonTransporter.hfObj_induction with
  | vertex v =>
    intro p h d h₁ h₂
    exact ⟨p, _, h, by simp [SerCo.depth] at h₂ ⊢; omega⟩
  | coset ρ S =>
    intro p h d h₁ h₂
    exact ⟨p, _, h, by simp [SerCo.depth] at h₂ ⊢; omega⟩
  | tuple l ih =>
    intro p h d h₁ h₂
    by_cases hd : d = SerCo.depth (.tuple l)
    · exact ⟨p, _, h, hd.symm⟩
    · have hlt : d ≤ SerCo.depthList l := by simp [SerCo.depth] at h₂ hd; omega
      obtain ⟨Y, hY, hdY⟩ := exists_mem_depth_ge h₁ hlt
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hY
      cases h with
      | tuple _ _ _ _ hl => exact ih l[i] hY _ (hl i hi) d h₁ hdY
  | set l ih =>
    intro p h d h₁ h₂
    by_cases hd : d = SerCo.depth (.set l)
    · exact ⟨p, _, h, hd.symm⟩
    · have hlt : d ≤ SerCo.depthList l := by simp [SerCo.depth] at h₂ hd; omega
      obtain ⟨Y, hY, hdY⟩ := exists_mem_depth_ge h₁ hlt
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hY
      cases h with
      | set _ _ _ _ hl => exact ih l[i] hY _ (hl i hi) d h₁ hdY

/-- **The depth of a stored object is at most the bound `f`**: the depths `1, …, depth X` are
realized at pairwise distinct addresses below `f` (the memory determines the object). -/
theorem depth_le_of_hfObjAt {p f : ℕ} {X : HFObj N} (h : HFObjAt w m p X f) :
    SerCo.depth X ≤ f := by
  have hex : ∀ d : Fin (SerCo.depth X), ∃ a, ∃ Y : HFObj N, HFObjAt w m a Y f ∧
      SerCo.depth Y = d + 1 :=
    fun d => exists_hfObjAt_depth X p h (d + 1) (by omega) (by omega)
  choose g Y hY hdY using hex
  have hinj : Function.Injective fun d => (⟨g d, hfObjAt_lt (hY d)⟩ : Fin f) := by
    intro d d' e
    simp only [Fin.mk.injEq] at e
    have hY' := hY d'
    rw [← e] at hY'
    have := hfObjAt_unique (hY d) hY'
    have e' := hdY d
    rw [this, hdY d'] at e'
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective _ hinj

end Depth

end ShortestVectorLIP.WordRAM.SW19W
