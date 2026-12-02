import ShortestVectorLIP.WordRAM.SW19.KeysW9
import ShortestVectorLIP.WordRAM.SW19.CoHyperObj

/-!
# [SW19] on the word RAM: the relabeling of stored objects as a coroutine (M9, W6)

The relabeling `relabelObj π : HFObj N → HFObj N` ([SW19]'s `X^π`, `Algorithm/CanonTransporter.lean`)
is a structural recursion over the nested inductive `HFObj N`. As the serialization
(`WordRAM/SW19/KeysW7.lean`), it runs on the generic explicit-stack machine of
`Algorithm/GenCoroutine.lean`. This file presents one level of the relabeling as a coroutine and
proves that the machine computes `relabelObj π X`. It proves no numbered statement of [SW19] or of
the paper.

## The coroutine (`RelabelCo.co π`)

* Requests and answers are objects; states are triples `(X, j, acc)`: the node, the index of the
  entry requested last, and the relabeled entries before it.
* `start X`: a vertex `v` gives `π v`, a coset `ρ⟨S⟩` gives `(ρ π⁻¹)⟨π S π⁻¹⟩` (the node of
  `hyperRelCoset π`), an empty tuple or set itself; otherwise the first entry is requested.
* `resume (X, j, acc) a`: the next entry is requested, or the node is finished from `acc ++ [a]`
  (a tuple or a set with these entries, in order).

## Main results

* `RelabelCo.computes`: the coroutine computes `RelabelCo.step π` (one level, `relabelObj_eq_step`);
* `RelabelCo.fuelRec_eq_relabelObj`: with fuel at least the depth, the recursion tied by fuel is
  `relabelObj π`; `RelabelCo.gMachineRun_eq_relabelObj`: the machine computes `relabelObj π X`;
* `RelabelCo.execNodes_le`: the executed call tree has at most `Keys.objSize X` nodes;
* `RelabelCo.execResume_shape`, `RelabelCo.execStart_sub`: the executed resumptions are at states
  `(Y, j, (children Y).take j |>.map (relabelObj π))` of subobjects `Y`, the executed starts at
  subobjects.
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open Algorithm Algorithm.SW19

namespace RelabelCo

variable {N : ℕ} (π : Equiv.Perm (Fin N))

/-! ### One level of the relabeling -/

/-- The relabeled node from the relabeled entries `acc`. -/
def finish : HFObj N → List (HFObj N) → HFObj N
  | .vertex v, _ => .vertex (π v)
  | .coset ρ S, _ => .coset (ρ * π⁻¹) (S.map fun s => π * s * π⁻¹)
  | .tuple _, acc => .tuple acc
  | .set _, acc => .set acc

/-- The end of a node after its entries (the empty tuple for a vertex or a coset, which never
suspend). -/
def finishNode : HFObj N → List (HFObj N) → HFObj N
  | .tuple _, acc => .tuple acc
  | .set _, acc => .set acc
  | _, _ => .tuple []

/-- **One level of the relabeling**, with the entries answered by `f`. -/
def step (f : HFObj N → HFObj N) (X : HFObj N) : HFObj N :=
  finish π X ((SerCo.children X).map f)

/-- **`relabelObj π` is a fixed point of `step π`.** -/
theorem relabelObj_eq_step (X : HFObj N) :
    CanonTransporter.relabelObj π X = step π (CanonTransporter.relabelObj π) X := by
  cases X with
  | vertex v => rw [CanonTransporter.relabelObj]; rfl
  | coset ρ S => rw [CanonTransporter.relabelObj]; rfl
  | tuple l => rw [CanonTransporter.relabelObj, CanonTransporter.relabelList_eq_map]; rfl
  | set l => rw [CanonTransporter.relabelObj, CanonTransporter.relabelList_eq_map]; rfl

/-- On a node with entries, `finishNode` is `finish`. -/
theorem finishNode_eq {X : HFObj N} (h : 0 < (SerCo.children X).length) (acc : List (HFObj N)) :
    finishNode X acc = finish π X acc := by
  cases X with
  | vertex v => simp [SerCo.children] at h
  | coset ρ S => simp [SerCo.children] at h
  | tuple l => rfl
  | set l => rfl

/-! ### The coroutine -/

/-- The suspended states: the node, the index of the entry requested last, and the relabeled
entries before it. -/
abbrev St (N : ℕ) : Type := HFObj N × ℕ × List (HFObj N)

/-- The first transition: done at once without entries, otherwise request the first entry. -/
def start (X : HFObj N) : GYield (St N) (HFObj N) (HFObj N) :=
  if h : 0 < (SerCo.children X).length then .call (SerCo.children X)[0] (X, 0, [])
  else .done (finish π X [])

/-- Resume after the answer `a` for the entry `j`: request the next entry, or finish the node. -/
def resume (s : St N) (a : HFObj N) : GYield (St N) (HFObj N) (HFObj N) :=
  if h : s.2.1 + 1 < (SerCo.children s.1).length then
    .call (SerCo.children s.1)[s.2.1 + 1] (s.1, s.2.1 + 1, s.2.2 ++ [a])
  else .done (finishNode s.1 (s.2.2 ++ [a]))

/-- **The coroutine of the relabeling.** -/
def co : GStepCo (HFObj N) (HFObj N) (HFObj N) :=
  ⟨St N, start π, resume (N := N)⟩

/-- The request bound: the number of entries. -/
def reqs (X : HFObj N) : ℕ := (SerCo.children X).length

/-- Running from the request of the entry `j`, with the answers of the earlier entries. -/
theorem run_from (f : HFObj N → HFObj N) (X : HFObj N) :
    ∀ (m j : ℕ) (hj : j < (SerCo.children X).length), j + m + 1 = (SerCo.children X).length →
      GYield.run (resume (N := N)) f (m + 1)
          (.call (SerCo.children X)[j] (X, j, ((SerCo.children X).take j).map f)) =
        some (finish π X ((SerCo.children X).map f)) := by
  intro m
  induction m with
  | zero =>
    intro j hj hm
    rw [GYield.run_succ_call, resume]
    simp only
    rw [dite_eq_right (by omega), GYield.run_done, finishNode_eq π (by omega)]
    have e : ((SerCo.children X).take j).map f ++ [f (SerCo.children X)[j]] =
        ((SerCo.children X).take (j + 1)).map f := by
      rw [List.take_succ_eq_append_getElem hj, List.map_append]
      rfl
    rw [e, List.take_of_length_le (by omega)]
  | succ m ih =>
    intro j hj hm
    rw [GYield.run_succ_call, resume]
    simp only
    rw [dite_eq_left (by omega)]
    have e : ((SerCo.children X).take j).map f ++ [f (SerCo.children X)[j]] =
        ((SerCo.children X).take (j + 1)).map f := by
      rw [List.take_succ_eq_append_getElem hj, List.map_append]
      rfl
    rw [e]
    exact ih (j + 1) (by omega) (by omega)

/-- **The coroutine computes one level of the relabeling.** -/
theorem computes : (co π).Computes (step π) (reqs (N := N)) := by
  intro f X
  show GYield.run (resume (N := N)) f (SerCo.children X).length (start π X) = some (step π f X)
  unfold start step
  by_cases h : 0 < (SerCo.children X).length
  · rw [dite_eq_left h]
    obtain ⟨m, hm⟩ : ∃ m, (SerCo.children X).length = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hm]
    have := run_from π f X m 0 h (by omega)
    simpa using this
  · rw [dite_eq_right h, GYield.run_done]
    have h0 : SerCo.children X = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h0]
    rfl

/-- The requests issued from the entry `j` on are the remaining entries. -/
theorem calls_from (f : HFObj N → HFObj N) (X : HFObj N) :
    ∀ (m j : ℕ) (hj : j < (SerCo.children X).length), j + m + 1 = (SerCo.children X).length →
      GYield.calls (resume (N := N)) f (m + 1)
          (.call (SerCo.children X)[j] (X, j, ((SerCo.children X).take j).map f)) =
        (SerCo.children X).drop j := by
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
    have e : ((SerCo.children X).take j).map f ++ [f (SerCo.children X)[j]] =
        ((SerCo.children X).take (j + 1)).map f := by
      rw [List.take_succ_eq_append_getElem hj, List.map_append]
      rfl
    rw [e, ih (j + 1) (by omega) (by omega), List.drop_eq_getElem_cons hj]

/-- **The requests of a node are its entries**, whatever the answers. -/
theorem callsOf_eq (f : HFObj N → HFObj N) (X : HFObj N) :
    (co π).callsOf f reqs X = SerCo.children X := by
  show GYield.calls (resume (N := N)) f (SerCo.children X).length (start π X) = SerCo.children X
  unfold start
  by_cases h : 0 < (SerCo.children X).length
  · rw [dite_eq_left h]
    obtain ⟨m, hm⟩ : ∃ m, (SerCo.children X).length = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hm]
    have := calls_from f X m 0 h (by omega)
    simpa using this
  · rw [dite_eq_right h, GYield.calls_done]
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm

/-- The suspensions issued from the entry `j` on. -/
theorem suspensions_from (f : HFObj N → HFObj N) (X : HFObj N) :
    ∀ (m j : ℕ) (hj : j < (SerCo.children X).length), j + m + 1 = (SerCo.children X).length →
      ∀ p ∈ GYield.suspensions (resume (N := N)) f (m + 1)
          (.call (SerCo.children X)[j] (X, j, ((SerCo.children X).take j).map f)),
        ∃ k, ∃ hk : k < (SerCo.children X).length,
          p = ((SerCo.children X)[k], (X, k, ((SerCo.children X).take k).map f)) := by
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
    have e : ((SerCo.children X).take j).map f ++ [f (SerCo.children X)[j]] =
        ((SerCo.children X).take (j + 1)).map f := by
      rw [List.take_succ_eq_append_getElem hj, List.map_append]
      rfl
    rw [e] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨j, hj, rfl⟩
    · exact ih (j + 1) (by omega) (by omega) p hp

/-- **The suspensions of a node**: at the entry `k`, the state `(X, k, answers before k)`. -/
theorem mem_suspensions (f : HFObj N → HFObj N) (X : HFObj N) (p : HFObj N × St N)
    (hp : p ∈ GYield.suspensions (resume (N := N)) f (reqs X) (start π X)) :
    ∃ k, ∃ hk : k < (SerCo.children X).length,
      p = ((SerCo.children X)[k], (X, k, ((SerCo.children X).take k).map f)) := by
  unfold reqs start at hp
  by_cases h : 0 < (SerCo.children X).length
  · rw [dite_eq_left h] at hp
    obtain ⟨m, hm⟩ : ∃ m, (SerCo.children X).length = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hm] at hp
    have := suspensions_from f X m 0 h (by omega) p
    simp only [List.take_zero, List.map_nil] at this
    exact this hp
  · rw [dite_eq_right h, GYield.suspensions_done] at hp
    exact absurd hp List.not_mem_nil

/-! ### Fuel and the size of the executed call tree -/

/-- The default answer of the machine: the empty tuple. -/
abbrev ans₀ : HFObj N := .tuple []

/-- **With fuel at least the depth, the recursion tied by fuel is the relabeling.** -/
theorem fuelRec_eq_relabelObj (X : HFObj N) :
    ∀ k, SerCo.depth X ≤ k →
      GMachine.fuelRec (ans₀ (N := N)) (step π) k X = CanonTransporter.relabelObj π X := by
  induction X using CanonTransporter.hfObj_induction with
  | vertex v =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [SerCo.depth] at hk; omega⟩
    rw [GMachine.fuelRec_succ, relabelObj_eq_step]
    rfl
  | coset ρ S =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [SerCo.depth] at hk; omega⟩
    rw [GMachine.fuelRec_succ, relabelObj_eq_step]
    rfl
  | tuple l ih =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [SerCo.depth] at hk; omega⟩
    rw [GMachine.fuelRec_succ, relabelObj_eq_step, step, step]
    congr 1
    refine List.map_congr_left fun x hx => ih x hx k' ?_
    have := SerCo.depth_le_depthList (l := l) hx
    simp [SerCo.depth] at hk
    omega
  | set l ih =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [SerCo.depth] at hk; omega⟩
    rw [GMachine.fuelRec_succ, relabelObj_eq_step, step, step]
    congr 1
    refine List.map_congr_left fun x hx => ih x hx k' ?_
    have := SerCo.depth_le_depthList (l := l) hx
    simp [SerCo.depth] at hk
    omega

/-- **The machine computes the relabeling**, with `2 ·` (the number of executed calls) steps. -/
theorem gMachineRun_eq_relabelObj (X : HFObj N) {k : ℕ} (hk : SerCo.depth X ≤ k) :
    gMachineRun (co π) ans₀ (2 * GMachine.execNodes (co π) ans₀ reqs (step π) k X)
      (GMachine.Config.init k X) = some (CanonTransporter.relabelObj π X) := by
  rw [GMachine.gMachineRun_eq_fuelRec_of_nodes ans₀ (computes π) k X le_rfl,
    fuelRec_eq_relabelObj π X k hk]

/-- **The executed call tree has at most `Keys.objSize X` nodes**, whatever the fuel. -/
theorem execNodes_le (X : HFObj N) :
    ∀ k, GMachine.execNodes (co π) ans₀ reqs (step π) k X ≤ Keys.objSize X := by
  induction X using CanonTransporter.hfObj_induction with
  | vertex v =>
    intro k
    cases k with
    | zero => exact Keys.one_le_objSize _
    | succ k =>
      rw [GMachine.execNodes_succ, callsOf_eq]
      simp [SerCo.children, Keys.objSize]
  | coset ρ S =>
    intro k
    cases k with
    | zero => exact Keys.one_le_objSize _
    | succ k =>
      rw [GMachine.execNodes_succ, callsOf_eq]
      simp [SerCo.children, Keys.objSize]
  | tuple l ih =>
    intro k
    cases k with
    | zero => exact Keys.one_le_objSize _
    | succ k =>
      rw [GMachine.execNodes_succ, callsOf_eq, Keys.objSize, Keys.objListSize_eq_sum]
      have := List.sum_le_sum (l := l) (f := GMachine.execNodes (co π) ans₀ reqs (step π) k)
        (g := Keys.objSize) fun x hx => ih x hx k
      simp only [SerCo.children]
      omega
  | set l ih =>
    intro k
    cases k with
    | zero => exact Keys.one_le_objSize _
    | succ k =>
      rw [GMachine.execNodes_succ, callsOf_eq, Keys.objSize, Keys.objListSize_eq_sum]
      have := List.sum_le_sum (l := l) (f := GMachine.execNodes (co π) ans₀ reqs (step π) k)
        (g := Keys.objSize) fun x hx => ih x hx k
      simp only [SerCo.children]
      omega

/-- **The executed calls are subobjects with enough fuel.** -/
theorem execCall_sub {X : HFObj N} {k : ℕ} (hk : SerCo.depth X ≤ k) {k' : ℕ} {Y : HFObj N}
    (h : GMachine.ExecCall (co π) ans₀ reqs (step π) k X k' Y) :
    SerCo.Sub Y X ∧ SerCo.depth Y ≤ k' := by
  induction h with
  | root => exact ⟨SerCo.Sub.refl X, hk⟩
  | child _ hr ih =>
    obtain ⟨hs, hd⟩ := ih
    rw [GMachine.execCalls, callsOf_eq] at hr
    exact ⟨SerCo.Sub.child hs hr, by have := SerCo.depth_lt_of_mem_children hr; omega⟩

/-- **The executed resumptions**: at a subobject `Y` of `X`, after the entry `j`, with the
relabeled earlier entries; the answer is the relabeled entry `j`. -/
theorem execResume_shape {X : HFObj N} {k : ℕ} (hk : SerCo.depth X ≤ k) {r : HFObj N}
    {s : St N} {a : HFObj N} (h : GMachine.ExecResume (co π) ans₀ reqs (step π) k X r s a) :
    ∃ Y j, ∃ hj : j < (SerCo.children Y).length, SerCo.Sub Y X ∧
      s = (Y, j, ((SerCo.children Y).take j).map (CanonTransporter.relabelObj π)) ∧
      a = CanonTransporter.relabelObj π (SerCo.children Y)[j] := by
  obtain ⟨k', Y, hc, hs, rfl⟩ := h
  obtain ⟨hsub, hd⟩ := execCall_sub π hk hc
  obtain ⟨j, hj, hp⟩ := mem_suspensions π _ Y (r, s) hs
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  have hfuel : ∀ x ∈ SerCo.children Y,
      GMachine.fuelRec (ans₀ (N := N)) (step π) k' x = CanonTransporter.relabelObj π x :=
    fun x hx => fuelRec_eq_relabelObj π x k'
      (by have := SerCo.depth_lt_of_mem_children hx; omega)
  refine ⟨Y, j, hj, hsub, ?_, hfuel _ (List.getElem_mem hj)⟩
  congr 2
  exact List.map_congr_left fun x hx => hfuel x (List.mem_of_mem_take hx)

/-- The executed start transitions are at subobjects. -/
theorem execStart_sub {X : HFObj N} {k : ℕ} (hk : SerCo.depth X ≤ k) {r : HFObj N}
    (h : GMachine.ExecStart (co π) ans₀ reqs (step π) k X r) : SerCo.Sub r X := by
  obtain ⟨k', hc⟩ := h
  exact (execCall_sub π hk hc).1

end RelabelCo

end ShortestVectorLIP.WordRAM.SW19W
