import SingleExponentialLIP.WordRAM.Machine.TopLevel
import SingleExponentialLIP.Cost.BlockHeights

/-!
# The running time of the stack driver as a sum over the executed calls (Theorem 3)

`WordRAM/Machine/Driver.lean` runs the explicit-stack machine of `Algorithm/Machine.lean` (the
recursion `latticeF`/`shellF` of Algorithm 1.1 and `Shell_D` of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, Proposition 2) on the word RAM within
`MachineDriver.time T w gas cfg = transitionTime T w gas cfg + 34 gas + 10` instructions. The
transition time `Σ_{i < gas} stepTime T w ((machineStep c)^[i] cfg)` adds the instruction bounds of
the transitions run along the machine run: `T.startTime w r` when the call of a request `r` is
started, `T.resumeTime w s a` when a frame suspended in the state `s` is resumed with the answer
`a`. This module decomposes the transition time along the executed call tree, as
`Machine.iterate_request` decomposes the run, and bounds it through a bound on each executed
transition. With the node bound `2^{2^199 n}` of `Cost/MachineGas.lean` (Lemma 19 and the counting
part of Theorem 3), the driver runs Algorithm 1.1 within `2 · 2^{2^199 n} (B + 34) + 10`
instructions when every executed transition costs at most `B`.

## Main definitions (Level F)

For a request coroutine `c` computing `step` with request bound `N` (`c.Computes step N`), and costs
`startTime : Req n n' → ℕ`, `resumeTime : c.σ → Ans n n' → ℕ` of the transitions (for a transition
code `T` at width `w`: `T.startTime w`, `T.resumeTime w`):

* `Yield.suspensions resume f fuel y`: the pairs `(r, s)` of a run (the coroutine issues `r` and is
  suspended in `s`), in order; their requests are `Yield.calls` (`Yield.map_fst_suspensions`).
* `Machine.stepCost`, `Machine.runCost c startTime resumeTime gas cfg`: the cost of one step and of
  the first `gas` steps of the machine; for `T` they are `MachineDriver.stepTime` and
  `MachineDriver.transitionTime` (`MachineDriver.stepTime_eq_stepCost`,
  `MachineDriver.transitionTime_eq_runCost`).
* `Machine.execSuspensions c N step k r`: the suspensions of the executed call of `r` with fuel
  `k + 1` (its requests answered at fuel `k`).
* **`Machine.callCost c N step startTime resumeTime k r`**, by recursion on the fuel as
  `Machine.execTransitions`: `0` at fuel `0`; at fuel `k + 1`, `startTime r` plus, for each
  suspension `(r', s)` of the call, the cost `callCost … k r'` of the child call and the resume cost
  `resumeTime s (fuelRec step k r')`.
* **`Machine.ExecCall c N step k r k' r'`**: the executed calls (fuel `k'`, request `r'`) in the
  call tree of `r` with fuel `k`: the root, and below an executed call with fuel `k' + 1` the calls
  of its requests with fuel `k'`. **`Machine.ExecStart … r'`**: the requests whose start transition
  is run (executed calls with positive fuel). **`Machine.ExecResume … r'' s a`**: the (request,
  state, answer) triples of the resume transitions: an executed call with fuel `k' + 1` issued
  `r''` in the state `s`, and is resumed in `s` with the answer `a = fuelRec step k' r''`.

## Main results

* **Per-call decomposition** (`Machine.runCost_request`,
  **`MachineDriver.transitionTime_request_eq_callCost`**): from the request `r` with fuel `k` above
  any stack, the transition time of the `execTransitions c N step k r` steps of the simulation is
  `callCost … k r`. From `Config.init k r`, the same holds for every larger gas, since the halted
  configuration costs nothing (`Machine.runCost_init_of_le`,
  `MachineDriver.transitionTime_init_eq_callCost`).
* **Uniform bound** (`Machine.callCost_le_of_execCall`, `Machine.callCost_le`): if every executed
  start and resume transition costs at most `B`, then `callCost ≤ execTransitions · B`; hence
  `MachineDriver.time T w gas (Config.init k r) ≤ gas (B + 34) + 10` for `gas ≥ 2 · execNodes`
  (`MachineDriver.time_init_le_of_exec`, `time_init_nodes_le_of_exec`; allocation
  `alloc_init_le_of_exec`).
* **The predicates are exactly the transitions of the run** (`Machine.execStart_iff_exists_iterate`,
  `Machine.exists_execResume_iff_exists_iterate`): `ExecStart … r'` holds iff the machine run from
  `Config.init k r` starts `r'` at some step `i < execTransitions c N step k r`, and some
  `ExecResume … r'' s a` holds iff it resumes a frame in the state `s` with the answer `a` at such a
  step (`ExecCall.exists_iterate`, `ExecStart.exists_iterate`, `ExecResume.exists_iterate` locate
  them; `iterate_init_execTransition` is the converse).
* **Algorithm 1.1** (`lipMachine`, root `(fuelBound n, L(B₀, B₀'))` with `B₀ = inputBasisF n`): the
  predicates `LipExecCall`, `LipExecStart`, `LipExecResume` of its executed recursion
  (`lipExecResume_iff`: the answers are those of `latticeF`/`shellF` one fuel level down;
  `lipExecStart_iff_exists_iterate`, `exists_lipExecResume_iff_exists_iterate`: exactly the
  transitions run by `lipMachine`);
  **`MachineDriver.time_lipMachine_le`** for every transition code of `lipMachine`, and
  **`TopLevelW.time_lipCode_le`** for `lipCode`: for positive definite `G`, `G'`, under the
  per-transition bound `B`, the driver at gas `2 · 2^{2^199 n}` runs within
  `2 · 2^{2^199 n} (B + 34) + 10` instructions (`alloc_lipMachine_le`, `TopLevelW.alloc_lipCode_le`
  for the cells).
* **Bridge to the heights of Lemma 20** (`Cost/BlockHeights.lean`): `ReachedReq … B₀ B₀' r` says
  that a lattice request is a reached lattice call (`ExecLattice`) and a shell request is a finite
  call (`BlockFinite`) of the block of a reached lattice call.
  **`ReachedReq.of_execCall_lipMachine`**: every executed call of `lipMachine` from a lattice root
  is reached; `ReachedReq.of_lipExecStart` and `lipExecResume_reached` (both requests of a resume
  triple are reached) for `lipF`.

## Notes

* The predicates are defined from the executed call tree with the actual answers `fuelRec step`,
  and they are exactly the transitions the machine runs (the `_iff_exists_iterate` theorems), not an
  over-approximation; `BlockFinite`, `BlockRestart` and `ExecLattice` quantify over the solvers, so
  they contain them (`ReachedReq.of_execCall_lipMachine`).
* The decomposition from a nonempty stack holds at exactly `execTransitions` steps; with more gas
  the machine continues with the frames below, so the larger-gas form is stated from
  `Config.init k r` (empty stack), where the halted configuration costs nothing.
* The per-transition bound `B` is a hypothesis: bounding `startTime` and `resumeTime` of `lipCode`
  on the executed transitions (through the heights of Lemma 20) is not done here.
* `Machine.suspensions_mapYield`, `Machine.suspensions_dispatchCo_lattice`, `_shell`,
  `execSuspensions_lipMachine_lattice`, `_shell` give the suspended states of the lattice and the
  shell coroutines inside `lipMachine` (`Sum.inl`, `Sum.inr`).
-/

namespace SingleExponentialLIP.Algorithm

variable {n n' : ℕ}

/-! ### The suspensions of a run -/

namespace Yield

variable {σ : Type}

/-- **The suspensions of a run**: the pairs `(r, s)` of the transitions `call r s` met while running
from `y` with the requests answered by `f` and at most `fuel` of them answered (the convention of
`run`), in order. The coroutine issues the request `r` and is suspended in the state `s` until the
answer `f r` arrives. -/
def suspensions (resume : σ → Ans n n' → Yield σ n n') (f : Req n n' → Ans n n') :
    ℕ → Yield σ n n' → List (Req n n' × σ)
  | _, .done _ => []
  | 0, .call _ _ => []
  | k + 1, .call r s => (r, s) :: suspensions resume f k (resume s (f r))

variable {resume : σ → Ans n n' → Yield σ n n'} {f : Req n n' → Ans n n'}

/-- A finished coroutine has no suspensions. -/
@[simp] theorem suspensions_done (k : ℕ) (a : Ans n n') :
    suspensions resume f k (.done a) = [] := by
  cases k <;> rfl

/-- With no fuel left, a request is not answered. -/
@[simp] theorem suspensions_zero_call (r : Req n n') (s : σ) :
    suspensions resume f 0 (.call r s) = [] := rfl

/-- One suspension, then the run from the resumed state. -/
@[simp] theorem suspensions_succ_call (k : ℕ) (r : Req n n') (s : σ) :
    suspensions resume f (k + 1) (.call r s) =
      (r, s) :: suspensions resume f k (resume s (f r)) := rfl

/-- **The requests of the suspensions are the requests issued** (`calls`). -/
theorem map_fst_suspensions (k : ℕ) (y : Yield σ n n') :
    (suspensions resume f k y).map Prod.fst = calls resume f k y := by
  induction k generalizing y with
  | zero => cases y <;> rfl
  | succ k ih =>
    cases y with
    | done a => rfl
    | call r s => rw [suspensions_succ_call, calls_succ_call, List.map_cons, ih]

end Yield

namespace Machine

/-! ### The cost of a run of the machine -/

section StepCost

variable {σ : Type}

/-- **The cost of one step of the machine** from `cfg`, for the costs `startTime` of the start
transitions and `resumeTime` of the resume transitions: `startTime r` for a request `r` with
positive fuel (its coroutine is started), `resumeTime s a` for an answer `a` returned to a frame in
the state `s` (which is resumed), and `0` otherwise (a request with fuel `0` is answered `none`; the
halted configuration stays put). For a transition code `T` at width `w` this is
`MachineDriver.stepTime T w` (`MachineDriver.stepTime_eq_stepCost`). -/
def stepCost (startTime : Req n n' → ℕ) (resumeTime : σ → Ans n n' → ℕ)
    (cfg : Config σ n n') : ℕ :=
  match cfg.event with
  | .request 0 _ => 0
  | .request (_ + 1) r => startTime r
  | .answer a =>
    match cfg.stack with
    | [] => 0
    | (_, s) :: _ => resumeTime s a

variable (startTime : Req n n' → ℕ) (resumeTime : σ → Ans n n' → ℕ)

/-- A request with fuel `0` runs no transition. -/
@[simp] theorem stepCost_request_zero (L : List (ℕ × σ)) (r : Req n n') :
    stepCost startTime resumeTime ⟨L, .request 0 r⟩ = 0 := rfl

/-- A request with positive fuel runs its start transition. -/
@[simp] theorem stepCost_request_succ (k : ℕ) (L : List (ℕ × σ)) (r : Req n n') :
    stepCost startTime resumeTime ⟨L, .request (k + 1) r⟩ = startTime r := rfl

/-- The halted configuration runs no transition. -/
@[simp] theorem stepCost_answer_nil (a : Ans n n') :
    stepCost startTime resumeTime (⟨[], .answer a⟩ : Config σ n n') = 0 := rfl

/-- An answer to a frame runs the resume transition of its state. -/
@[simp] theorem stepCost_answer_cons (k : ℕ) (s : σ) (L : List (ℕ × σ)) (a : Ans n n') :
    stepCost startTime resumeTime ⟨(k, s) :: L, .answer a⟩ = resumeTime s a := rfl

end StepCost

section RunCost

variable (c : StepCo (Req n n') n n') (startTime : Req n n' → ℕ)
  (resumeTime : c.σ → Ans n n' → ℕ)

/-- **The cost of a run**: the sum of the step costs of the first `gas` steps of the machine from
`cfg`. For a transition code `T` at width `w` this is `MachineDriver.transitionTime T w gas cfg`
(`MachineDriver.transitionTime_eq_runCost`). -/
def runCost (gas : ℕ) (cfg : Config c.σ n n') : ℕ :=
  ∑ i ∈ Finset.range gas, stepCost startTime resumeTime ((machineStep c)^[i] cfg)

/-- No step costs nothing. -/
@[simp] theorem runCost_zero (cfg : Config c.σ n n') :
    runCost c startTime resumeTime 0 cfg = 0 := by
  simp [runCost]

/-- One step costs its step cost. -/
theorem runCost_one (cfg : Config c.σ n n') :
    runCost c startTime resumeTime 1 cfg = stepCost startTime resumeTime cfg := by
  simp [runCost]

/-- **Runs compose**: the cost of `a + b` steps is the cost of the first `a` steps plus the cost
of `b` steps from the configuration reached. -/
theorem runCost_add (a b : ℕ) (cfg : Config c.σ n n') :
    runCost c startTime resumeTime (a + b) cfg =
      runCost c startTime resumeTime a cfg +
        runCost c startTime resumeTime b ((machineStep c)^[a] cfg) := by
  unfold runCost
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm a i, Function.iterate_add_apply]

/-- **The halted configuration costs nothing**, however many steps are made. -/
theorem runCost_halted (gas : ℕ) (a : Ans n n') :
    runCost c startTime resumeTime gas ⟨[], .answer a⟩ = 0 := by
  unfold runCost
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Function.iterate_fixed (f := machineStep c) (x := ⟨[], .answer a⟩) rfl i]
  rfl

end RunCost

/-! ### The cost of an executed call and the executed transitions -/

section Exec

variable (c : StepCo (Req n n') n n') (N : Req n n' → ℕ)
  (step : (Req n n' → Ans n n') → Req n n' → Ans n n')

/-- **The suspensions of an executed call**: the pairs `(r', s)` of the call of `r` with fuel
`k + 1`, its requests answered by the recursion at fuel `k`: it issues `r'` and is suspended in the
state `s` until the answer `fuelRec step k r'` arrives. Their requests are
`execCalls c N step k r` (`map_fst_execSuspensions`). -/
def execSuspensions (k : ℕ) (r : Req n n') : List (Req n n' × c.σ) :=
  Yield.suspensions c.resume (fuelRec step k) (N r) (c.start r)

/-- The requests of the suspensions of an executed call are its requests `execCalls`. -/
theorem map_fst_execSuspensions (k : ℕ) (r : Req n n') :
    (execSuspensions c N step k r).map Prod.fst = execCalls c N step k r :=
  Yield.map_fst_suspensions (N r) (c.start r)

/-- A request of an executed call is issued in some suspended state. -/
theorem mem_execCalls_iff (k : ℕ) (r r' : Req n n') :
    r' ∈ execCalls c N step k r ↔ ∃ s, (r', s) ∈ execSuspensions c N step k r := by
  rw [← map_fst_execSuspensions, List.mem_map]
  constructor
  · rintro ⟨⟨r'', s⟩, h, rfl⟩
    exact ⟨s, h⟩
  · rintro ⟨s, h⟩
    exact ⟨(r', s), h, rfl⟩

/-- The transition count of an executed call, over its suspensions: one transition to start it and,
for each suspension, the transitions of the child call plus one to resume. -/
theorem execTransitions_succ_eq (k : ℕ) (r : Req n n') :
    execTransitions c N step (k + 1) r =
      1 + ((execSuspensions c N step k r).map fun p => execTransitions c N step k p.1 + 1).sum := by
  rw [execTransitions, ← map_fst_execSuspensions, List.map_map]
  rfl

variable (startTime : Req n n' → ℕ) (resumeTime : c.σ → Ans n n' → ℕ)

/-- **The cost of an executed call** of the request `r` with fuel `k`, by recursion on the fuel as
`execTransitions`: `0` at fuel `0` (answered `none` without a transition); at fuel `k + 1`, the
start cost `startTime r` plus, for each suspension `(r', s)` of its run (the answers given by
`fuelRec step k`), the cost of the child call of `r'` with fuel `k` and the resume cost
`resumeTime s (fuelRec step k r')`. -/
def callCost : ℕ → Req n n' → ℕ
  | 0, _ => 0
  | k + 1, r => startTime r + ((execSuspensions c N step k r).map fun p =>
      callCost k p.1 + resumeTime p.2 (fuelRec step k p.1)).sum

/-- A call with fuel `0` costs nothing. -/
@[simp] theorem callCost_zero (r : Req n n') :
    callCost c N step startTime resumeTime 0 r = 0 := rfl

/-- One unfolding of the cost of an executed call. -/
theorem callCost_succ (k : ℕ) (r : Req n n') :
    callCost c N step startTime resumeTime (k + 1) r =
      startTime r + ((execSuspensions c N step k r).map fun p =>
        callCost c N step startTime resumeTime k p.1 +
          resumeTime p.2 (fuelRec step k p.1)).sum := by
  rw [callCost]

/-- **The executed calls** in the call tree of the request `r` with fuel `k`, as pairs (fuel `k'`,
request `r'`): the call itself, and below an executed call with fuel `k' + 1`, the calls of the
requests it issues (`execCalls`, answered at fuel `k'`), with fuel `k'`. These are the labels of the
nodes counted by `execNodes` (as a set: a call occurring at several nodes is one element). -/
inductive ExecCall (k : ℕ) (r : Req n n') : ℕ → Req n n' → Prop
  /-- The call itself. -/
  | root : ExecCall k r k r
  /-- A call of a request issued by an executed call with positive fuel. -/
  | child {k' : ℕ} {r' r'' : Req n n'} (h : ExecCall k r (k' + 1) r')
      (hr : r'' ∈ execCalls c N step k' r') : ExecCall k r k' r''

/-- **The executed start transitions** of the call of `r` with fuel `k`: the requests `r'` of the
executed calls with positive fuel, whose coroutine the machine starts (`c.start r'`). -/
def ExecStart (k : ℕ) (r r' : Req n n') : Prop :=
  ∃ k', ExecCall c N step k r (k' + 1) r'

/-- **The executed resume transitions** of the call of `r` with fuel `k`, as (request, state,
answer) triples `(r'', s, a)`: an executed call with fuel `k' + 1` issued the request `r''` and was
suspended in the state `s`; the machine resumes it (`c.resume s a`) with the answer
`a = fuelRec step k' r''` of the child call of `r''`. -/
def ExecResume (k : ℕ) (r r'' : Req n n') (s : c.σ) (a : Ans n n') : Prop :=
  ∃ k' r', ExecCall c N step k r (k' + 1) r' ∧ (r'', s) ∈ execSuspensions c N step k' r' ∧
    a = fuelRec step k' r''

variable {c N step}

/-- The fuel of an executed call is at most the fuel of the root. -/
theorem ExecCall.fuel_le {k k' : ℕ} {r r' : Req n n'} (h : ExecCall c N step k r k' r') :
    k' ≤ k := by
  induction h with
  | root => exact le_rfl
  | child _ _ ih => omega

/-- The request of a resume triple is an executed call, and the answer is its answer. -/
theorem ExecResume.execCall {k : ℕ} {r r'' : Req n n'} {s : c.σ} {a : Ans n n'}
    (h : ExecResume c N step k r r'' s a) :
    ∃ k', ExecCall c N step k r k' r'' ∧ a = fuelRec step k' r'' := by
  obtain ⟨k', r', hc, hs, rfl⟩ := h
  exact ⟨k', ExecCall.child hc ((mem_execCalls_iff c N step k' r' r'').2 ⟨s, hs⟩), rfl⟩

end Exec

/-! ### The per-call decomposition -/

section Simulation

variable {c : StepCo (Req n n') n n'} {N : Req n n' → ℕ}
  {step : (Req n n' → Ans n n') → Req n n' → Ans n n'}
  (startTime : Req n n' → ℕ) (resumeTime : c.σ → Ans n n' → ℕ)

/-- **Running the coroutine of a frame, with costs** (the cost form of `iterate_push`): if every
call with fuel `k` costs `callCost … k` over its `execTransitions` steps, and the coroutine resumed
with the answers of the recursion at fuel `k` finishes from `y`, then the steps from
`push (k + 1) st y` until the answer is returned cost, for each suspension `(r', s)`, the child
call of `r'` and the resume cost `resumeTime s (fuelRec step k r')`. -/
theorem runCost_push (k : ℕ)
    (ih : ∀ (r : Req n n') (st : List (ℕ × c.σ)),
      runCost c startTime resumeTime (execTransitions c N step k r) ⟨st, .request k r⟩ =
        callCost c N step startTime resumeTime k r)
    (hit : ∀ (r : Req n n') (st : List (ℕ × c.σ)),
      (machineStep c)^[execTransitions c N step k r] ⟨st, .request k r⟩ =
        ⟨st, .answer (fuelRec step k r)⟩)
    (st : List (ℕ × c.σ)) (m : ℕ) (y : Yield c.σ n n') (a : Ans n n')
    (h : Yield.run c.resume (fuelRec step k) m y = some a) :
    runCost c startTime resumeTime ((Yield.calls c.resume (fuelRec step k) m y).map
        fun r' => execTransitions c N step k r' + 1).sum (push (k + 1) st y) =
      ((Yield.suspensions c.resume (fuelRec step k) m y).map fun p =>
        callCost c N step startTime resumeTime k p.1 +
          resumeTime p.2 (fuelRec step k p.1)).sum := by
  induction m generalizing y with
  | zero =>
    cases y with
    | done a' => simp
    | call r s => simp at h
  | succ m ihm =>
    cases y with
    | done a' => simp
    | call r s =>
      rw [Yield.run_succ_call] at h
      have h1 := hit r ((k + 1, s) :: st)
      have h2 : (machineStep c)^[execTransitions c N step k r + 1]
          ⟨(k + 1, s) :: st, .request k r⟩ = push (k + 1) st (c.resume s (fuelRec step k r)) := by
        rw [Function.iterate_succ_apply', h1]
        rfl
      simp only [Yield.calls_succ_call, Yield.suspensions_succ_call, List.map_cons, List.sum_cons,
        push_call]
      rw [runCost_add, h2, runCost_add, h1, ih r, runCost_one, stepCost_answer_cons, ihm _ h]

/-- **The per-call decomposition of the cost** (the cost form of `iterate_request`): if `c`
computes `step` (with request bound `N`), then from the request `r` with fuel `k` above any stack
`st`, the `execTransitions c N step k r` steps of the simulation cost exactly
`callCost c N step startTime resumeTime k r`. -/
theorem runCost_request (hc : c.Computes step N) (k : ℕ) (r : Req n n')
    (st : List (ℕ × c.σ)) :
    runCost c startTime resumeTime (execTransitions c N step k r) ⟨st, .request k r⟩ =
      callCost c N step startTime resumeTime k r := by
  induction k generalizing r st with
  | zero =>
    rw [show execTransitions c N step 0 r = 1 from rfl, runCost_one]
    rfl
  | succ k ih =>
    have hpush := runCost_push startTime resumeTime k ih (fun r st => iterate_request hc k r st)
      st (N r) (c.start r) _ (hc (fuelRec step k) r)
    have e : execTransitions c N step (k + 1) r = 1 + ((Yield.calls c.resume (fuelRec step k) (N r)
        (c.start r)).map fun r' => execTransitions c N step k r' + 1).sum := rfl
    calc runCost c startTime resumeTime (execTransitions c N step (k + 1) r)
          ⟨st, .request (k + 1) r⟩
        = startTime r + runCost c startTime resumeTime ((Yield.calls c.resume (fuelRec step k)
            (N r) (c.start r)).map fun r' => execTransitions c N step k r' + 1).sum
            (push (k + 1) st (c.start r)) := by
          rw [e, runCost_add, runCost_one, Function.iterate_one]
          rfl
      _ = callCost c N step startTime resumeTime (k + 1) r := by
          rw [hpush, callCost_succ]
          rfl

/-- **The cost of the whole run from the initial configuration**: with any gas at least
`execTransitions c N step k r`, the run from `Config.init k r` costs `callCost … k r` (the halted
configuration costs nothing). -/
theorem runCost_init_of_le (hc : c.Computes step N) (k : ℕ) (r : Req n n') {gas : ℕ}
    (hgas : execTransitions c N step k r ≤ gas) :
    runCost c startTime resumeTime gas (Config.init k r) =
      callCost c N step startTime resumeTime k r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hgas
  rw [runCost_add]
  have h1 := runCost_request startTime resumeTime hc k r []
  have h2 := iterate_request hc k r []
  change runCost c startTime resumeTime (execTransitions c N step k r) ⟨[], .request k r⟩ +
    runCost c startTime resumeTime d
      ((machineStep c)^[execTransitions c N step k r] ⟨[], .request k r⟩) = _
  rw [h1, h2, runCost_halted, Nat.add_zero]

/-! ### The uniform bound -/

/-- **The uniform bound on the executed calls**: if every executed start transition (`ExecStart`)
and every executed resume transition (`ExecResume`) of the call of `r` with fuel `k` costs at most
`B`, then every executed call `(k', r')` costs at most `execTransitions c N step k' r' · B`. -/
theorem callCost_le_of_execCall {k : ℕ} {r : Req n n'} {B : ℕ}
    (hstart : ∀ r', ExecStart c N step k r r' → startTime r' ≤ B)
    (hresume : ∀ r'' s a, ExecResume c N step k r r'' s a → resumeTime s a ≤ B) :
    ∀ k' r', ExecCall c N step k r k' r' →
      callCost c N step startTime resumeTime k' r' ≤ execTransitions c N step k' r' * B := by
  intro k'
  induction k' with
  | zero => intro r' _; simp
  | succ k' ih =>
    intro r' hr'
    rw [callCost_succ, execTransitions_succ_eq]
    have h1 : startTime r' ≤ B := hstart r' ⟨k', hr'⟩
    have h2 : ((execSuspensions c N step k' r').map fun p =>
        callCost c N step startTime resumeTime k' p.1 + resumeTime p.2 (fuelRec step k' p.1)).sum ≤
        ((execSuspensions c N step k' r').map fun p =>
          (execTransitions c N step k' p.1 + 1) * B).sum := by
      apply List.sum_le_sum
      intro p hp
      have hc : ExecCall c N step k r k' p.1 :=
        ExecCall.child hr' ((mem_execCalls_iff c N step k' r' p.1).2 ⟨p.2, hp⟩)
      have e1 := ih p.1 hc
      have e2 := hresume p.1 p.2 (fuelRec step k' p.1) ⟨k', r', hr', hp, rfl⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [Nat.add_mul, Nat.one_mul, ← List.sum_map_mul_right]
    exact Nat.add_le_add h1 h2

/-- **The uniform bound**: if every executed start and resume transition of the call of `r` with
fuel `k` costs at most `B`, then `callCost c N step startTime resumeTime k r ≤
execTransitions c N step k r · B`. -/
theorem callCost_le {k : ℕ} {r : Req n n'} {B : ℕ}
    (hstart : ∀ r', ExecStart c N step k r r' → startTime r' ≤ B)
    (hresume : ∀ r'' s a, ExecResume c N step k r r'' s a → resumeTime s a ≤ B) :
    callCost c N step startTime resumeTime k r ≤ execTransitions c N step k r * B :=
  callCost_le_of_execCall startTime resumeTime hstart hresume k r .root

/-- **The cost of the run from the initial configuration**, bounded: with gas at least
`execTransitions c N step k r` and every executed transition costing at most `B`, the run from
`Config.init k r` costs at most `execTransitions c N step k r · B`. -/
theorem runCost_init_le (hc : c.Computes step N) {k : ℕ} {r : Req n n'} {gas B : ℕ}
    (hgas : execTransitions c N step k r ≤ gas)
    (hstart : ∀ r', ExecStart c N step k r r' → startTime r' ≤ B)
    (hresume : ∀ r'' s a, ExecResume c N step k r r'' s a → resumeTime s a ≤ B) :
    runCost c startTime resumeTime gas (Config.init k r) ≤ execTransitions c N step k r * B := by
  rw [runCost_init_of_le startTime resumeTime hc k r hgas]
  exact callCost_le startTime resumeTime hstart hresume

/-! ### The predicates are exactly the transitions of the run -/

/-- **Positions in the run of a frame**: each suspension `(r', s)` of the coroutine run from `y` is
reached from `push (k + 1) st y` after `j` steps, with the frame `(k + 1, s)` on top and the request
`r'` with fuel `k` to start, and its child call ends within the steps of the run. -/
theorem exists_iterate_push_suspension (k : ℕ)
    (hit : ∀ (r : Req n n') (st : List (ℕ × c.σ)),
      (machineStep c)^[execTransitions c N step k r] ⟨st, .request k r⟩ =
        ⟨st, .answer (fuelRec step k r)⟩)
    (st : List (ℕ × c.σ)) (m : ℕ) (y : Yield c.σ n n') :
    ∀ p ∈ Yield.suspensions c.resume (fuelRec step k) m y,
      ∃ j, j + execTransitions c N step k p.1 + 1 ≤
          ((Yield.calls c.resume (fuelRec step k) m y).map
            fun r' => execTransitions c N step k r' + 1).sum ∧
        (machineStep c)^[j] (push (k + 1) st y) = ⟨(k + 1, p.2) :: st, .request k p.1⟩ := by
  induction m generalizing y with
  | zero => cases y <;> simp
  | succ m ihm =>
    cases y with
    | done a => simp
    | call r s =>
      intro p hp
      rw [Yield.suspensions_succ_call, List.mem_cons] at hp
      rw [Yield.calls_succ_call, List.map_cons, List.sum_cons]
      rcases hp with rfl | hp
      · dsimp only
        exact ⟨0, by omega, by rw [push_call]; rfl⟩
      · obtain ⟨j, hj, hjit⟩ := ihm (c.resume s (fuelRec step k r)) p hp
        refine ⟨execTransitions c N step k r + 1 + j, by omega, ?_⟩
        have h2 : (machineStep c)^[execTransitions c N step k r + 1] (push (k + 1) st (.call r s)) =
            push (k + 1) st (c.resume s (fuelRec step k r)) := by
          rw [push_call, Function.iterate_succ_apply', hit r ((k + 1, s) :: st)]
          rfl
        rw [Nat.add_comm, Function.iterate_add_apply, h2, hjit]

/-- **Positions of the executed calls**: every executed call `(k', r')` of the call of `r` with
fuel `k` is started from the request `r'` with fuel `k'` at some step `i` of the simulation from
any stack, and its run ends within the run of the root. -/
theorem ExecCall.exists_iterate (hc : c.Computes step N) {k k' : ℕ} {r r' : Req n n'}
    (h : ExecCall c N step k r k' r') (st : List (ℕ × c.σ)) :
    ∃ i st', i + execTransitions c N step k' r' ≤ execTransitions c N step k r ∧
      (machineStep c)^[i] ⟨st, .request k r⟩ = ⟨st', .request k' r'⟩ := by
  induction h with
  | root => exact ⟨0, st, by omega, rfl⟩
  | @child k' r' r'' h hr ih =>
    obtain ⟨i, st', hi, hit⟩ := ih
    obtain ⟨s, hs⟩ := (mem_execCalls_iff c N step k' r' r'').1 hr
    obtain ⟨j, hj, hjit⟩ := exists_iterate_push_suspension k'
      (fun r st => iterate_request hc k' r st) st' (N r') (c.start r') (r'', s) hs
    dsimp only at hj hjit
    have e : execTransitions c N step (k' + 1) r' = 1 + ((Yield.calls c.resume (fuelRec step k')
        (N r') (c.start r')).map fun r' => execTransitions c N step k' r' + 1).sum := rfl
    refine ⟨i + 1 + j, (k' + 1, s) :: st', by omega, ?_⟩
    rw [show i + 1 + j = j + (1 + i) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, hit, Function.iterate_one]
    exact hjit

/-- **Every executed start transition is run**: the request `r'` of an `ExecStart` is started at
some step `i < execTransitions c N step k r` of the run from `Config.init k r`. -/
theorem ExecStart.exists_iterate (hc : c.Computes step N) {k : ℕ} {r r' : Req n n'}
    (h : ExecStart c N step k r r') :
    ∃ i < execTransitions c N step k r, ∃ st k',
      (machineStep c)^[i] (Config.init k r) = ⟨st, .request (k' + 1) r'⟩ := by
  obtain ⟨k', hk'⟩ := h
  obtain ⟨i, st', hi, hit⟩ := hk'.exists_iterate hc []
  have e : execTransitions c N step (k' + 1) r' = 1 + ((Yield.calls c.resume (fuelRec step k')
      (N r') (c.start r')).map fun r' => execTransitions c N step k' r' + 1).sum := rfl
  exact ⟨i, by omega, st', k', hit⟩

/-- **Every executed resume transition is run**: for a resume triple `(r'', s, a)`, the frame in the
state `s` is resumed with the answer `a` at some step `i < execTransitions c N step k r` of the run
from `Config.init k r`. -/
theorem ExecResume.exists_iterate (hc : c.Computes step N) {k : ℕ} {r r'' : Req n n'} {s : c.σ}
    {a : Ans n n'} (h : ExecResume c N step k r r'' s a) :
    ∃ i < execTransitions c N step k r, ∃ st k',
      (machineStep c)^[i] (Config.init k r) = ⟨(k' + 1, s) :: st, .answer a⟩ := by
  obtain ⟨k', r', hc', hs, rfl⟩ := h
  obtain ⟨i, st', hi, hit⟩ := hc'.exists_iterate hc []
  obtain ⟨j, hj, hjit⟩ := exists_iterate_push_suspension k'
    (fun r st => iterate_request hc k' r st) st' (N r') (c.start r') (r'', s) hs
  dsimp only at hj hjit
  have e : execTransitions c N step (k' + 1) r' = 1 + ((Yield.calls c.resume (fuelRec step k')
      (N r') (c.start r')).map fun r' => execTransitions c N step k' r' + 1).sum := rfl
  refine ⟨i + 1 + j + execTransitions c N step k' r'', by omega, st', k', ?_⟩
  rw [show i + 1 + j + execTransitions c N step k' r'' =
      execTransitions c N step k' r'' + (j + (1 + i)) by omega, Function.iterate_add_apply,
    Function.iterate_add_apply, Function.iterate_add_apply]
  change (machineStep c)^[execTransitions c N step k' r'']
    ((machineStep c)^[j] ((machineStep c)^[1] ((machineStep c)^[i] ⟨[], .request k r⟩))) = _
  rw [hit, Function.iterate_one]
  change (machineStep c)^[execTransitions c N step k' r'']
    ((machineStep c)^[j] (push (k' + 1) st' (c.start r'))) = _
  rw [hjit]
  exact iterate_request hc k' r'' ((k' + 1, s) :: st')

/-- **Every transition run is an executed transition**: within the first
`execTransitions c N step k r` steps from `Config.init k r`, a request with positive fuel that is
started is an `ExecStart` request, and a frame in the state `s` resumed with the answer `a` gives an
`ExecResume` triple. (Proof: with the costs `0` on the executed transitions and `1` elsewhere, the
run costs `0` by `callCost_le`.) -/
theorem iterate_init_execTransition (hc : c.Computes step N) {k : ℕ} {r : Req n n'} {i : ℕ}
    (hi : i < execTransitions c N step k r) :
    (∀ st k' r', (machineStep c)^[i] (Config.init k r) = ⟨st, .request (k' + 1) r'⟩ →
      ExecStart c N step k r r') ∧
    (∀ st k' s a, (machineStep c)^[i] (Config.init k r) = ⟨(k', s) :: st, .answer a⟩ →
      ∃ r'', ExecResume c N step k r r'' s a) := by
  classical
  let sT : Req n n' → ℕ := fun r' => if ExecStart c N step k r r' then 0 else 1
  let rT : c.σ → Ans n n' → ℕ := fun s a => if ∃ r'', ExecResume c N step k r r'' s a then 0 else 1
  have h0 : runCost c sT rT (execTransitions c N step k r) (Config.init k r) = 0 := by
    have hle := runCost_init_le sT rT hc (k := k) (r := r) (B := 0) le_rfl
      (fun r' h => by simp only [sT, ite_eq_left h, le_refl])
      (fun r'' s a h => by
        simp only [rT, ite_eq_left (⟨r'', h⟩ : ∃ r'', ExecResume c N step k r r'' s a), le_refl])
    omega
  have hstep : stepCost sT rT ((machineStep c)^[i] (Config.init k r)) = 0 :=
    (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_range.2 hi)
  refine ⟨fun st k' r' he => ?_, fun st k' s a he => ?_⟩
  · rw [he, stepCost_request_succ] at hstep
    by_contra hn
    simp only [sT, ite_eq_right hn, one_ne_zero] at hstep
  · rw [he, stepCost_answer_cons] at hstep
    by_contra hn
    simp only [rT, ite_eq_right hn, one_ne_zero] at hstep

/-- **The executed start transitions are exactly the starts of the run**: `ExecStart … r'` holds
iff the request `r'` is started (with positive fuel) at some step `i < execTransitions c N step k r`
of the run from `Config.init k r`. -/
theorem execStart_iff_exists_iterate (hc : c.Computes step N) {k : ℕ} {r r' : Req n n'} :
    ExecStart c N step k r r' ↔ ∃ i < execTransitions c N step k r, ∃ st k',
      (machineStep c)^[i] (Config.init k r) = ⟨st, .request (k' + 1) r'⟩ := by
  refine ⟨fun h => h.exists_iterate hc, ?_⟩
  rintro ⟨i, hi, st, k', he⟩
  exact (iterate_init_execTransition hc hi).1 st k' r' he

/-- **The executed resume transitions are exactly the resumes of the run**: some
`ExecResume … r'' s a` holds iff a frame in the state `s` is resumed with the answer `a` at some
step `i < execTransitions c N step k r` of the run from `Config.init k r`. -/
theorem exists_execResume_iff_exists_iterate (hc : c.Computes step N) {k : ℕ} {r : Req n n'}
    {s : c.σ} {a : Ans n n'} :
    (∃ r'', ExecResume c N step k r r'' s a) ↔ ∃ i < execTransitions c N step k r, ∃ st k',
      (machineStep c)^[i] (Config.init k r) = ⟨(k' + 1, s) :: st, .answer a⟩ := by
  refine ⟨fun ⟨_, h⟩ => h.exists_iterate hc, ?_⟩
  rintro ⟨i, hi, st, k', he⟩
  exact (iterate_init_execTransition hc hi).2 st (k' + 1) s a he

end Simulation

/-! ### Suspended states of embedded coroutines -/

section MapYield

variable {σ τ : Type}

/-- A coroutine whose resume function commutes with the relabelling `g` has the relabelled
suspensions. -/
theorem suspensions_mapYield {resume : σ → Ans n n' → Yield σ n n'}
    {resume' : τ → Ans n n' → Yield τ n n'} {g : σ → τ}
    (h : ∀ s a, resume' (g s) a = mapYield g (resume s a)) (f : Req n n' → Ans n n') (k : ℕ)
    (y : Yield σ n n') :
    Yield.suspensions resume' f k (mapYield g y) =
      (Yield.suspensions resume f k y).map (Prod.map id g) := by
  induction k generalizing y with
  | zero => cases y <;> rfl
  | succ k ih =>
    cases y with
    | done a => rfl
    | call r s =>
      rw [mapYield_call, Yield.suspensions_succ_call, Yield.suspensions_succ_call, h, ih,
        List.map_cons]
      rfl

variable (cl : StepCo (LatticeArgs n n') n n') (cs : StepCo (ShellArgs n n') n n')

/-- The suspensions of `dispatchCo cl cs` on a lattice request are those of `cl`, with the states
`Sum.inl s`. -/
theorem suspensions_dispatchCo_lattice (f : Req n n' → Ans n n') (NL : LatticeArgs n n' → ℕ)
    (NS : ShellArgs n n' → ℕ) (B : List (Vec n)) (B' : List (Vec n')) :
    Yield.suspensions (dispatchCo cl cs).resume f (dispatchBound NL NS (.lattice B B'))
        ((dispatchCo cl cs).start (.lattice B B')) =
      (Yield.suspensions cl.resume f (NL (B, B')) (cl.start (B, B'))).map (Prod.map id Sum.inl) :=
  suspensions_mapYield (resume := cl.resume) (resume' := dispatchResume cl cs) (g := Sum.inl)
    (fun _ _ => rfl) f _ _

/-- The suspensions of `dispatchCo cl cs` on a shell request are those of `cs`, with the states
`Sum.inr s`. -/
theorem suspensions_dispatchCo_shell (f : Req n n' → Ans n n') (NL : LatticeArgs n n' → ℕ)
    (NS : ShellArgs n n' → ℕ) (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ) :
    Yield.suspensions (dispatchCo cl cs).resume f (dispatchBound NL NS (.shell D X ρ X' ρ'))
        ((dispatchCo cl cs).start (.shell D X ρ X' ρ')) =
      (Yield.suspensions cs.resume f (NS (D, X, ρ, X', ρ')) (cs.start (D, X, ρ, X', ρ'))).map
        (Prod.map id Sum.inr) :=
  suspensions_mapYield (resume := cs.resume) (resume' := dispatchResume cl cs) (g := Sum.inr)
    (fun _ _ => rfl) f _ _

end MapYield

end Machine

/-! ### The executed recursion of Algorithm 1.1 -/

section LipExec

variable (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle) (HO : HermiteOracle)
  (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **The request bound of `lipMachine`**: that of `machineCo` with the request bounds
`step4CoFuel`, `step5CoFuel` of the Step 4 and Step 5 coroutines (as in `lipMachineNodes`). -/
abbrev lipMachineBound : Req n n' → ℕ :=
  machineBound HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G')

/-- **`lipMachine` computes one step of the recursion** (`machineSpec`) within `lipMachineBound`
requests. -/
theorem lipMachine_computes :
    (lipMachine PF BS MO HO VO GO SO G G').Computes (machineSpec PF BS MO HO VO GO SO G G')
      (lipMachineBound HO SO G G') :=
  machineCo_computes PF BS MO HO VO GO SO G G' (step4Co_computes BS PF MO HO G G')
    (step5Co_computes PF MO HO G G')

/-- `lipMachineNodes` is the node count `execNodes` of `lipMachine`. -/
theorem lipMachineNodes_eq_execNodes (fuel : ℕ) (r : Req n n') :
    lipMachineNodes PF BS MO HO VO GO SO G G' fuel r =
      Machine.execNodes (lipMachine PF BS MO HO VO GO SO G G') (lipMachineBound HO SO G G')
        (machineSpec PF BS MO HO VO GO SO G G') fuel r :=
  rfl

/-- **The executed calls of `lipF`**: the calls (fuel, request) executed by `lipMachine` from the
top-level lattice request on the input bases with fuel `fuelBound n`. -/
abbrev LipExecCall : ℕ → Req n n' → Prop :=
  Machine.ExecCall (lipMachine PF BS MO HO VO GO SO G G') (lipMachineBound HO SO G G')
    (machineSpec PF BS MO HO VO GO SO G G') (fuelBound n)
    (.lattice (inputBasisF n) (inputBasisF n'))

/-- **The executed start transitions of `lipF`**: the requests of the executed calls with positive
fuel, started by `lipMachine`. -/
abbrev LipExecStart : Req n n' → Prop :=
  Machine.ExecStart (lipMachine PF BS MO HO VO GO SO G G') (lipMachineBound HO SO G G')
    (machineSpec PF BS MO HO VO GO SO G G') (fuelBound n)
    (.lattice (inputBasisF n) (inputBasisF n'))

/-- **The executed resume transitions of `lipF`**, as (request, state, answer) triples
(`lipExecResume_iff`). -/
abbrev LipExecResume : Req n n' → (lipMachine PF BS MO HO VO GO SO G G').σ → Ans n n' → Prop :=
  Machine.ExecResume (lipMachine PF BS MO HO VO GO SO G G') (lipMachineBound HO SO G G')
    (machineSpec PF BS MO HO VO GO SO G G') (fuelBound n)
    (.lattice (inputBasisF n) (inputBasisF n'))

/-- **The resume triples of `lipF`**: `(r'', s, a)` is a resume triple exactly when an executed call
`r'` with fuel `k' + 1` issued `r''` in the state `s` (its run with the requests answered by
`latticeF … k'` and `shellF … k'`) and `a` is the answer of `latticeF … k'` or `shellF … k'` to
`r''`. -/
theorem lipExecResume_iff (r'' : Req n n') (s : (lipMachine PF BS MO HO VO GO SO G G').σ)
    (a : Ans n n') :
    LipExecResume PF BS MO HO VO GO SO G G' r'' s a ↔
      ∃ k' r', LipExecCall PF BS MO HO VO GO SO G G' (k' + 1) r' ∧
        (r'', s) ∈ Yield.suspensions (lipMachine PF BS MO HO VO GO SO G G').resume
          (Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k'))
          (lipMachineBound HO SO G G' r') ((lipMachine PF BS MO HO VO GO SO G G').start r') ∧
        a = Req.answer (latticeF PF BS MO HO VO GO SO G G' k')
          (shellF PF BS MO HO VO GO SO G G' k') r'' := by
  simp only [LipExecResume, Machine.ExecResume, Machine.execSuspensions, fuelRec_machineSpec]

/-- **The started requests of `lipF` are exactly those of the machine run**: `LipExecStart r'` holds
iff `lipMachine`, run from the top-level lattice request on the input bases with fuel `fuelBound n`,
starts the request `r'` (with positive fuel) at some step `i < execTransitions …` (after
`execTransitions …` steps the machine has halted, `Machine.iterate_init`). -/
theorem lipExecStart_iff_exists_iterate {r' : Req n n'} :
    LipExecStart PF BS MO HO VO GO SO G G' r' ↔
      ∃ i < Machine.execTransitions (lipMachine PF BS MO HO VO GO SO G G')
          (lipMachineBound HO SO G G') (machineSpec PF BS MO HO VO GO SO G G') (fuelBound n)
          (.lattice (inputBasisF n) (inputBasisF n')), ∃ st k',
        (machineStep (lipMachine PF BS MO HO VO GO SO G G'))^[i]
            (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n'))) =
          ⟨st, .request (k' + 1) r'⟩ :=
  Machine.execStart_iff_exists_iterate (lipMachine_computes PF BS MO HO VO GO SO G G')

/-- **The resumes of `lipF` are exactly those of the machine run**: some `LipExecResume r'' s a`
holds iff `lipMachine`, run from the top-level lattice request on the input bases with fuel
`fuelBound n`, resumes a frame in the state `s` with the answer `a` at some step
`i < execTransitions …` (after which the machine has halted, `Machine.iterate_init`). -/
theorem exists_lipExecResume_iff_exists_iterate {s : (lipMachine PF BS MO HO VO GO SO G G').σ}
    {a : Ans n n'} :
    (∃ r'', LipExecResume PF BS MO HO VO GO SO G G' r'' s a) ↔
      ∃ i < Machine.execTransitions (lipMachine PF BS MO HO VO GO SO G G')
          (lipMachineBound HO SO G G') (machineSpec PF BS MO HO VO GO SO G G') (fuelBound n)
          (.lattice (inputBasisF n) (inputBasisF n')), ∃ st k',
        (machineStep (lipMachine PF BS MO HO VO GO SO G G'))^[i]
            (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n'))) =
          ⟨(k' + 1, s) :: st, .answer a⟩ :=
  Machine.exists_execResume_iff_exists_iterate (lipMachine_computes PF BS MO HO VO GO SO G G')

/-- The suspensions of an executed lattice call of `lipMachine` are those of the lattice coroutine
`latticeCo` (states `Sum.inl s`), its requests answered by `latticeF … k`, `shellF … k`. -/
theorem execSuspensions_lipMachine_lattice (k : ℕ) (B : List (Vec n)) (B' : List (Vec n')) :
    Machine.execSuspensions (lipMachine PF BS MO HO VO GO SO G G') (lipMachineBound HO SO G G')
        (machineSpec PF BS MO HO VO GO SO G G') k (.lattice B B') =
      (Yield.suspensions (latticeCo PF HO VO G G').resume
          (Req.answer (latticeF PF BS MO HO VO GO SO G G' k) (shellF PF BS MO HO VO GO SO G G' k))
          B.length ((latticeCo PF HO VO G G').start (B, B'))).map (Prod.map id Sum.inl) := by
  rw [Machine.execSuspensions, fuelRec_machineSpec]
  exact Machine.suspensions_dispatchCo_lattice _ _ _ _ _ _ _

/-- The suspensions of an executed shell call of `lipMachine` are those of the shell coroutine
`shellCo` (states `Sum.inr s`), its requests answered by `latticeF … k`, `shellF … k`. -/
theorem execSuspensions_lipMachine_shell (k D : ℕ) (X : List (Vec n)) (ρ : ℚ)
    (X' : List (Vec n')) (ρ' : ℚ) :
    Machine.execSuspensions (lipMachine PF BS MO HO VO GO SO G G') (lipMachineBound HO SO G G')
        (machineSpec PF BS MO HO VO GO SO G G') k (.shell D X ρ X' ρ') =
      (Yield.suspensions
          (shellCo PF HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')).resume
          (Req.answer (latticeF PF BS MO HO VO GO SO G G' k) (shellF PF BS MO HO VO GO SO G G' k))
          (shellCoBound HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') (D, X, ρ, X', ρ'))
          ((shellCo PF HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')).start
            (D, X, ρ, X', ρ'))).map (Prod.map id Sum.inr) := by
  rw [Machine.execSuspensions, fuelRec_machineSpec]
  exact Machine.suspensions_dispatchCo_shell _ _ _ _ _ _ _ _ _ _

/-! ### The executed calls are reached in the sense of Lemma 20 -/

/-- **A request reached by the recursion from the root lattice call `L(ℤB₀, ℤB₀')`**, in the sense
of `Cost/BlockHeights.lean` (Lemma 20, Theorem 3): a lattice request `L(C, C')` is a reached lattice
call (`ExecLattice`, at some block depth `d`); a shell request `Shell_D(X, X')` is a finite call
(`BlockFinite`) of the block of a reached lattice call `L(B, B')`. -/
def ReachedReq (B₀ : List (Vec n)) (B₀' : List (Vec n')) : Req n n' → Prop
  | .lattice C C' => ∃ d, ExecLattice PF MO HO VO SO G G' B₀ B₀' d C C'
  | .shell D X ρ X' ρ' => ∃ d B B', ExecLattice PF MO HO VO SO G G' B₀ B₀' d B B' ∧
      BlockFinite PF HO VO SO G G' B B' D X ρ X' ρ'

/-- A reached lattice request is a reached lattice call. -/
theorem reachedReq_lattice (B₀ : List (Vec n)) (B₀' : List (Vec n')) (C : List (Vec n))
    (C' : List (Vec n')) :
    ReachedReq PF MO HO VO SO G G' B₀ B₀' (.lattice C C') ↔
      ∃ d, ExecLattice PF MO HO VO SO G G' B₀ B₀' d C C' :=
  Iff.rfl

/-- A reached shell request is a finite call of the block of a reached lattice call. -/
theorem reachedReq_shell (B₀ : List (Vec n)) (B₀' : List (Vec n')) (D : ℕ) (X : List (Vec n))
    (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ) :
    ReachedReq PF MO HO VO SO G G' B₀ B₀' (.shell D X ρ X' ρ') ↔
      ∃ d B B', ExecLattice PF MO HO VO SO G G' B₀ B₀' d B B' ∧
        BlockFinite PF HO VO SO G G' B B' D X ρ X' ρ' :=
  Iff.rfl

/-- **The executed calls of `lipMachine` are reached** (Lemma 20's classes): every call executed by
the machine from a root lattice request `L(B₀, B₀')` (any fuel) is a reached lattice call
(`ExecLattice`) or a finite call (`BlockFinite`) of the block of a reached lattice call. The
children of a lattice call are its chain shells (`BlockFinite.chain`); those of a shell call are, by
the branch of Steps 1–2, Step 3's section and projection lattices (`BlockRestart.cut3sec`,
`cut3proj`), Step 4's label lattice and fibers (`BlockRestart.cut4`, `BlockFinite.fiber`), and
Step 5's levels and star lattices (`BlockFinite.level`, `BlockRestart.star`). -/
theorem ReachedReq.of_execCall_lipMachine {k : ℕ} {B₀ : List (Vec n)} {B₀' : List (Vec n')}
    {k' : ℕ} {r' : Req n n'}
    (h : Machine.ExecCall (lipMachine PF BS MO HO VO GO SO G G') (lipMachineBound HO SO G G')
      (machineSpec PF BS MO HO VO GO SO G G') k (.lattice B₀ B₀') k' r') :
    ReachedReq PF MO HO VO SO G G' B₀ B₀' r' := by
  induction h with
  | root => exact ⟨0, ExecLattice.root⟩
  | @child k' r' r'' h hr ih =>
    have hr' : r'' ∈ (Machine.dispatchCo (latticeCo PF HO VO G G')
        (shellCo PF HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G'))).callsOf
        (Machine.fuelRec (machineSpec PF BS MO HO VO GO SO G G') k')
        (Machine.dispatchBound (fun a => a.1.length)
          (shellCoBound HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G'))) r' := hr
    cases r' with
    | lattice B B' =>
      obtain ⟨d, hd⟩ := ih
      rw [Machine.dispatchCo_callsOf_lattice, latticeCo_callsOf] at hr'
      obtain ⟨⟨⟨X, q⟩, ⟨X', q'⟩⟩, he, rfl⟩ := List.mem_map.1 hr'
      exact ⟨d, B, B', hd, BlockFinite.chain _ he⟩
    | shell D X ρ X' ρ' =>
      obtain ⟨d, B, B', hd, hb⟩ := ih
      rw [Machine.dispatchCo_callsOf_shell] at hr'
      cases hbr : branchF SO HO D G G' X X' ρ ρ' with
      | reject => simp [shellCo_callsOf, hbr] at hr'
      | trivial => simp [shellCo_callsOf, hbr] at hr'
      | gramGraph => simp [shellCo_callsOf, hbr] at hr'
      | cut3 W W' =>
        simp only [shellCo_callsOf, hbr] at hr'
        rw [step3Co_callsOf] at hr'
        rcases List.mem_cons.1 hr' with rfl | hr''
        · exact ⟨d + 1, ExecLattice.restart hd (BlockRestart.cut3sec hb hbr)⟩
        · split_ifs at hr'' with hsome
          · rw [List.mem_singleton] at hr''
            subst hr''
            exact ⟨d + 1, ExecLattice.restart hd (BlockRestart.cut3proj hb hbr)⟩
          · exact absurd hr'' List.not_mem_nil
      | cut4 W W' =>
        simp only [shellCo_callsOf, hbr] at hr'
        rw [step4Co_callsOf] at hr'
        rcases List.mem_append.1 hr' with hl | hf
        · rw [List.mem_singleton] at hl
          subst hl
          exact ⟨d + 1, ExecLattice.restart hd (BlockRestart.cut4 hb hbr)⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
          exact ⟨d, B, B', hd, BlockFinite.fiber _ hb hbr hp⟩
      | stars =>
        simp only [shellCo_callsOf, hbr] at hr'
        rw [step5Co_callsOf] at hr'
        rcases List.mem_append.1 hr' with hl | hs
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
          exact ⟨d, B, B', hd, BlockFinite.level hb hbr hq⟩
        · obtain ⟨ws, hws, rfl⟩ := List.mem_map.1 hs
          exact ⟨d + 1, ExecLattice.restart hd (BlockRestart.star _ hb hbr hws)⟩

/-- **The executed calls of `lipF` are reached** from the input bases (Lemma 20's classes). -/
theorem ReachedReq.of_lipExecCall {k' : ℕ} {r' : Req n n'}
    (h : LipExecCall PF BS MO HO VO GO SO G G' k' r') :
    ReachedReq PF MO HO VO SO G G' (inputBasisF n) (inputBasisF n') r' :=
  ReachedReq.of_execCall_lipMachine PF BS MO HO VO GO SO G G' h

/-- **The started requests of `lipF` are reached** from the input bases. -/
theorem ReachedReq.of_lipExecStart {r' : Req n n'}
    (h : LipExecStart PF BS MO HO VO GO SO G G' r') :
    ReachedReq PF MO HO VO SO G G' (inputBasisF n) (inputBasisF n') r' :=
  let ⟨_, hc⟩ := h
  ReachedReq.of_lipExecCall PF BS MO HO VO GO SO G G' hc

/-- **The resume triples of `lipF`, with the reached calls**: for a resume triple `(r'', s, a)`,
the call `r'` that issued `r''` (executed with fuel `k' + 1`) and the child call `r''` are both
reached from the input bases, `(r'', s)` is a suspension of `r'`, and `a` is the answer of
`latticeF … k'` or `shellF … k'` to `r''`. -/
theorem lipExecResume_reached {r'' : Req n n'} {s : (lipMachine PF BS MO HO VO GO SO G G').σ}
    {a : Ans n n'} (h : LipExecResume PF BS MO HO VO GO SO G G' r'' s a) :
    ∃ k' r', LipExecCall PF BS MO HO VO GO SO G G' (k' + 1) r' ∧
      ReachedReq PF MO HO VO SO G G' (inputBasisF n) (inputBasisF n') r' ∧
      ReachedReq PF MO HO VO SO G G' (inputBasisF n) (inputBasisF n') r'' ∧
      (r'', s) ∈ Machine.execSuspensions (lipMachine PF BS MO HO VO GO SO G G')
        (lipMachineBound HO SO G G') (machineSpec PF BS MO HO VO GO SO G G') k' r' ∧
      a = Req.answer (latticeF PF BS MO HO VO GO SO G G' k')
        (shellF PF BS MO HO VO GO SO G G' k') r'' := by
  obtain ⟨k', r', hc, hs, rfl⟩ := h
  have hchild : LipExecCall PF BS MO HO VO GO SO G G' k' r'' :=
    Machine.ExecCall.child hc ((Machine.mem_execCalls_iff _ _ _ k' r' r'').2 ⟨s, hs⟩)
  exact ⟨k', r', hc, ReachedReq.of_lipExecCall PF BS MO HO VO GO SO G G' hc,
    ReachedReq.of_lipExecCall PF BS MO HO VO GO SO G G' hchild, hs,
    by rw [fuelRec_machineSpec]⟩

end LipExec

end SingleExponentialLIP.Algorithm

/-! ### The running time of the word-RAM driver -/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace MachineDriver

open Algorithm

section Generic

variable {n n' : ℕ} {R : CoRep n n'} {c : StepCo (Req n n') n n'}

/-- The instruction bound `stepTime` of one step of the driver is the step cost for the bounds
`T.startTime w`, `T.resumeTime w` of the transition code. -/
theorem stepTime_eq_stepCost (T : TransitionCode R c) (w : ℕ) (cfg : Machine.Config c.σ n n') :
    stepTime T w cfg = Machine.stepCost (T.startTime w) (T.resumeTime w) cfg := by
  obtain ⟨L, ev⟩ := cfg
  cases ev with
  | request k r => cases k <;> rfl
  | answer a =>
    cases L with
    | nil => rfl
    | cons e L => rfl

/-- The transition time of the driver is the cost of the run for the bounds `T.startTime w`,
`T.resumeTime w`. -/
theorem transitionTime_eq_runCost (T : TransitionCode R c) (w gas : ℕ)
    (cfg : Machine.Config c.σ n n') :
    transitionTime T w gas cfg = Machine.runCost c (T.startTime w) (T.resumeTime w) gas cfg :=
  Finset.sum_congr rfl fun _ _ => stepTime_eq_stepCost T w _

variable {N : Req n n' → ℕ} {step : (Req n n' → Ans n n') → Req n n' → Ans n n'}

/-- **The per-call decomposition of the transition time**: if `c` computes `step` (request bound
`N`), then from the request `r` with fuel `k` above any stack `st`, the transition time of the
`execTransitions c N step k r` steps of the simulation (`Machine.iterate_request`) is the cost
`callCost … k r` of the executed call (its start, its resumes, and its child calls). -/
theorem transitionTime_request_eq_callCost (T : TransitionCode R c) (hc : c.Computes step N)
    (w k : ℕ) (r : Req n n') (st : List (ℕ × c.σ)) :
    transitionTime T w (Machine.execTransitions c N step k r) ⟨st, .request k r⟩ =
      Machine.callCost c N step (T.startTime w) (T.resumeTime w) k r := by
  rw [transitionTime_eq_runCost]
  exact Machine.runCost_request _ _ hc k r st

/-- **The transition time from the initial configuration**: with any gas at least
`execTransitions c N step k r`, the transition time of the run from `Config.init k r` is
`callCost … k r` (the halted configuration costs nothing). -/
theorem transitionTime_init_eq_callCost (T : TransitionCode R c) (hc : c.Computes step N)
    (w k : ℕ) (r : Req n n') {gas : ℕ} (hgas : Machine.execTransitions c N step k r ≤ gas) :
    transitionTime T w gas (Machine.Config.init k r) =
      Machine.callCost c N step (T.startTime w) (T.resumeTime w) k r := by
  rw [transitionTime_eq_runCost]
  exact Machine.runCost_init_of_le _ _ hc k r hgas

/-- **The transition time under a uniform bound on the executed transitions**: if every executed
start (`ExecStart`) and resume (`ExecResume`) transition of the call of `r` with fuel `k` costs at
most `B`, the transition time from `Config.init k r` with gas at least `execTransitions` is at most
`execTransitions c N step k r · B`. -/
theorem transitionTime_init_le_of_exec (T : TransitionCode R c) (hc : c.Computes step N) (w : ℕ)
    {k : ℕ} {r : Req n n'} {gas B : ℕ} (hgas : Machine.execTransitions c N step k r ≤ gas)
    (hstart : ∀ r', Machine.ExecStart c N step k r r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, Machine.ExecResume c N step k r r'' s a → T.resumeTime w s a ≤ B) :
    transitionTime T w gas (Machine.Config.init k r) ≤
      Machine.execTransitions c N step k r * B := by
  rw [transitionTime_init_eq_callCost T hc w k r hgas]
  exact Machine.callCost_le (T.startTime w) (T.resumeTime w) hstart hresume

/-- **The running time of the driver under a uniform bound on the executed transitions**: if every
executed start and resume transition of the call of `r` with fuel `k` costs at most `B`, then for
every gas at least `2 · execNodes` (`2 ·` the number of executed calls), the driver started on
`Config.init k r` runs within `gas (B + 34) + 10` instructions. -/
theorem time_init_le_of_exec (T : TransitionCode R c) (hc : c.Computes step N) (w : ℕ)
    {k : ℕ} {r : Req n n'} {gas B : ℕ} (hgas : 2 * Machine.execNodes c N step k r ≤ gas)
    (hstart : ∀ r', Machine.ExecStart c N step k r r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, Machine.ExecResume c N step k r r'' s a → T.resumeTime w s a ≤ B) :
    time T w gas (Machine.Config.init k r) ≤ gas * (B + 34) + 10 := by
  have he := Machine.execTransitions_add_one c N step k r
  have hE : Machine.execTransitions c N step k r ≤ gas := by omega
  have h1 := transitionTime_init_le_of_exec T hc w hE hstart hresume
  have h2 : Machine.execTransitions c N step k r * B ≤ gas * B := Nat.mul_le_mul_right B hE
  unfold time
  rw [Nat.mul_add]
  omega

/-- **The cells allocated by the driver under a uniform bound on the executed transitions**: at
most `gas (B + 3)` for every gas at least `2 · execNodes`. -/
theorem alloc_init_le_of_exec (T : TransitionCode R c) (hc : c.Computes step N) (w : ℕ)
    {k : ℕ} {r : Req n n'} {gas B : ℕ} (hgas : 2 * Machine.execNodes c N step k r ≤ gas)
    (hstart : ∀ r', Machine.ExecStart c N step k r r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, Machine.ExecResume c N step k r r'' s a → T.resumeTime w s a ≤ B) :
    alloc T w gas (Machine.Config.init k r) ≤ gas * (B + 3) := by
  have he := Machine.execTransitions_add_one c N step k r
  have hE : Machine.execTransitions c N step k r ≤ gas := by omega
  have h1 := transitionTime_init_le_of_exec T hc w hE hstart hresume
  have h2 : Machine.execTransitions c N step k r * B ≤ gas * B := Nat.mul_le_mul_right B hE
  unfold alloc
  rw [Nat.mul_add]
  omega

/-- **The running time of the driver at gas `2 · nodes`**: if every executed start and resume
transition of the call of `r` with fuel `k` costs at most `B`, the driver run with gas
`2 · execNodes c N step k r` from `Config.init k r` takes at most
`2 · execNodes c N step k r · (B + 34) + 10` instructions. -/
theorem time_init_nodes_le_of_exec (T : TransitionCode R c) (hc : c.Computes step N) (w : ℕ)
    {k : ℕ} {r : Req n n'} {B : ℕ}
    (hstart : ∀ r', Machine.ExecStart c N step k r r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, Machine.ExecResume c N step k r r'' s a → T.resumeTime w s a ≤ B) :
    time T w (2 * Machine.execNodes c N step k r) (Machine.Config.init k r) ≤
      2 * Machine.execNodes c N step k r * (B + 34) + 10 :=
  time_init_le_of_exec T hc w le_rfl hstart hresume

end Generic

section Lip

variable {n n' : ℕ} {R : CoRep n n'} {PF : PointFilter} {BS : BalancedSplit}
  {MO : MembershipOracle} {HO : HermiteOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle}
  {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The transition time of the driver on Algorithm 1.1, per call**: for positive definite `G`,
`G'` and every gas at least `2 · 2^{2^199 n}`, the transition time of a transition code of
`lipMachine` from the top-level lattice request on the input bases with fuel `fuelBound n` is the
cost `callCost` of that executed call. -/
theorem transitionTime_lipMachine_eq_callCost
    (T : TransitionCode R (lipMachine PF BS MO HO VO GO SO G G')) (hG : G.PosDef)
    (hG' : G'.PosDef) (w : ℕ) {gas : ℕ} (hgas : 2 * 2 ^ (2 ^ 199 * n) ≤ gas) :
    transitionTime T w gas
        (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n'))) =
      Machine.callCost (lipMachine PF BS MO HO VO GO SO G G') (lipMachineBound HO SO G G')
        (machineSpec PF BS MO HO VO GO SO G G') (T.startTime w) (T.resumeTime w) (fuelBound n)
        (.lattice (inputBasisF n) (inputBasisF n')) := by
  have he := Machine.execTransitions_add_one (lipMachine PF BS MO HO VO GO SO G G')
    (lipMachineBound HO SO G G') (machineSpec PF BS MO HO VO GO SO G G') (fuelBound n)
    (.lattice (inputBasisF n) (inputBasisF n'))
  have hn : 2 * Machine.execNodes (lipMachine PF BS MO HO VO GO SO G G')
      (lipMachineBound HO SO G G') (machineSpec PF BS MO HO VO GO SO G G') (fuelBound n)
      (.lattice (inputBasisF n) (inputBasisF n')) ≤ gas :=
    (Nat.mul_le_mul_left 2 (lipMachineNodes_lipF_le PF BS MO HO VO GO SO hG hG')).trans hgas
  exact transitionTime_init_eq_callCost T (lipMachine_computes PF BS MO HO VO GO SO G G') w _ _
    (by omega)

/-- **The running time of the driver on Algorithm 1.1** (Theorem 3, composition of the costs): for
positive definite `G`, `G'` and a transition code `T` of `lipMachine`, if every executed start
transition (`LipExecStart`) and every executed resume transition (`LipExecResume`) of the recursion
of `lipF` costs at most `B` instructions, then the driver run with gas `2 · 2^{2^199 n}` from the
top-level lattice request on the input bases with fuel `fuelBound n` takes at most
`2 · 2^{2^199 n} (B + 34) + 10` instructions. -/
theorem time_lipMachine_le (T : TransitionCode R (lipMachine PF BS MO HO VO GO SO G G'))
    (hG : G.PosDef) (hG' : G'.PosDef) (w : ℕ) {B : ℕ}
    (hstart : ∀ r', LipExecStart PF BS MO HO VO GO SO G G' r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, LipExecResume PF BS MO HO VO GO SO G G' r'' s a →
      T.resumeTime w s a ≤ B) :
    time T w (2 * 2 ^ (2 ^ 199 * n))
        (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n'))) ≤
      2 * 2 ^ (2 ^ 199 * n) * (B + 34) + 10 :=
  time_init_le_of_exec T (lipMachine_computes PF BS MO HO VO GO SO G G') w
    (Nat.mul_le_mul_left 2 (lipMachineNodes_lipF_le PF BS MO HO VO GO SO hG hG')) hstart hresume

/-- `time_lipMachine_le` for every gas at least `2 · 2^{2^199 n}`: the driver takes at most
`gas (B + 34) + 10` instructions. -/
theorem time_lipMachine_le_of_le (T : TransitionCode R (lipMachine PF BS MO HO VO GO SO G G'))
    (hG : G.PosDef) (hG' : G'.PosDef) (w : ℕ) {gas B : ℕ} (hgas : 2 * 2 ^ (2 ^ 199 * n) ≤ gas)
    (hstart : ∀ r', LipExecStart PF BS MO HO VO GO SO G G' r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, LipExecResume PF BS MO HO VO GO SO G G' r'' s a →
      T.resumeTime w s a ≤ B) :
    time T w gas
        (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n'))) ≤
      gas * (B + 34) + 10 :=
  time_init_le_of_exec T (lipMachine_computes PF BS MO HO VO GO SO G G') w
    ((Nat.mul_le_mul_left 2 (lipMachineNodes_lipF_le PF BS MO HO VO GO SO hG hG')).trans hgas)
    hstart hresume

/-- **The cells allocated by the driver on Algorithm 1.1**: under the hypotheses of
`time_lipMachine_le`, at most `2 · 2^{2^199 n} (B + 3)`. -/
theorem alloc_lipMachine_le (T : TransitionCode R (lipMachine PF BS MO HO VO GO SO G G'))
    (hG : G.PosDef) (hG' : G'.PosDef) (w : ℕ) {B : ℕ}
    (hstart : ∀ r', LipExecStart PF BS MO HO VO GO SO G G' r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, LipExecResume PF BS MO HO VO GO SO G G' r'' s a →
      T.resumeTime w s a ≤ B) :
    alloc T w (2 * 2 ^ (2 ^ 199 * n))
        (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n'))) ≤
      2 * 2 ^ (2 ^ 199 * n) * (B + 3) :=
  alloc_init_le_of_exec T (lipMachine_computes PF BS MO HO VO GO SO G G') w
    (Nat.mul_le_mul_left 2 (lipMachineNodes_lipF_le PF BS MO HO VO GO SO hG hG')) hstart hresume

end Lip

end MachineDriver

namespace TopLevelW

open Algorithm

variable {n n' : ℕ} {PF : PointFilter} {O : SquareHNFOracle} {VO : VoronoiOracle}
  {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The running time of the driver of `lipCode`** (Theorem 3, composition of the costs): for
positive definite `G`, `G'`, if every executed start and resume transition of the recursion of
`lipF` (with the Hermite oracle `LatticeCoW.hermiteOf O` of the codes) costs at most `B`
instructions in `lipCode … S`, the driver run with gas `2 · 2^{2^199 n}` from the top-level lattice
request on the input bases with fuel `fuelBound n` takes at most `2 · 2^{2^199 n} (B + 34) + 10`
instructions. -/
theorem time_lipCode_le (BS : BalancedSplit) (MO : MembershipOracle) (CV : VoronoiCode VO)
    (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO)
    (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hG : G.PosDef) (hG' : G'.PosDef) (w : ℕ) {B : ℕ}
    (hstart : ∀ r', LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r' →
      (lipCode BS MO CV CH CS CG P S).startTime w r' ≤ B)
    (hresume : ∀ r'' s a, LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r'' s a →
      (lipCode BS MO CV CH CS CG P S).resumeTime w s a ≤ B) :
    MachineDriver.time (lipCode BS MO CV CH CS CG P S) w (2 * 2 ^ (2 ^ 199 * n))
        (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n'))) ≤
      2 * 2 ^ (2 ^ 199 * n) * (B + 34) + 10 :=
  MachineDriver.time_lipMachine_le _ hG hG' w hstart hresume

/-- **The cells allocated by the driver of `lipCode`**: under the hypotheses of `time_lipCode_le`,
at most `2 · 2^{2^199 n} (B + 3)`. -/
theorem alloc_lipCode_le (BS : BalancedSplit) (MO : MembershipOracle) (CV : VoronoiCode VO)
    (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO)
    (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hG : G.PosDef) (hG' : G'.PosDef) (w : ℕ) {B : ℕ}
    (hstart : ∀ r', LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r' →
      (lipCode BS MO CV CH CS CG P S).startTime w r' ≤ B)
    (hresume : ∀ r'' s a, LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r'' s a →
      (lipCode BS MO CV CH CS CG P S).resumeTime w s a ≤ B) :
    MachineDriver.alloc (lipCode BS MO CV CH CS CG P S) w (2 * 2 ^ (2 ^ 199 * n))
        (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n'))) ≤
      2 * 2 ^ (2 ^ 199 * n) * (B + 3) :=
  MachineDriver.alloc_lipMachine_le _ hG hG' w hstart hresume

end TopLevelW

end SingleExponentialLIP.WordRAM
