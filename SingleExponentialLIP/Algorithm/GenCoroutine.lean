import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Function.Iterate

/-!
# Generic coroutines and a generic explicit-stack machine

The word RAM has no recursion, and the running-time bound (Theorem 3 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*) needs one fixed program for all
inputs, so every recursion of the algorithm runs on a machine with an explicit stack.
`Algorithm/Coroutine.lean` and `Algorithm/Machine.lean` do this for the recursion of Algorithm 1.1
and `Shell_D` (Proposition 2), whose requests and answers are the lattice and shell calls `Req n n'`
and the optional cosets `Ans n n'`. Other recursions, such as the assembly of indexed point sets
(Lemma 18, `assemblyTabF` of `Algorithm/AssemblyTab.lean`), make requests of other types. This
module restates the coroutines, the machine, the simulation theorem and the cost decomposition of
`Cost/DriverCost.lean` for arbitrary types `Q` of requests and `A` of answers, with the same
proofs. No result of the paper is proved here; the results are pure simulations.

## Main definitions

* `GYield σ Q A`: the outcome of one transition, `call r s` (issue `r : Q`, resume in `s : σ`) or
  `done a` (`a : A`); `GYield.run resume f fuel y`, `GYield.calls`, `GYield.suspensions` as for
  `Yield`.
* `GStepCo α Q A`: a step with arguments `α` as a coroutine (state type `σ`, `start`, `resume`);
  `GStepCo.Computes c step N`: for every answering function `f : Q → A`, the coroutine started on
  `a` returns `step f a` within `N a` requests; `GStepCo.callsOf`.
* The machine for a coroutine `c : GStepCo Q Q A` on requests and a *default answer* `a₀ : A`
  (the answer of a call with no fuel left, `none` for the optional cosets): configurations
  `GMachine.Config c.σ Q A` (a stack of frames `(fuel, state)` and an event `request k r` or
  `answer a`), one step `gMachineStep c a₀`, and the output after `gas` steps, `gMachineRun c a₀ gas
  cfg`.
* `GMachine.fuelRec a₀ step`: the recursion tied by fuel (`a₀` at fuel `0`, `step` applied to the
  recursion one level down); `GMachine.execNodes`, `GMachine.execTransitions`: the nodes of the
  executed call tree and the machine transitions.
* The cost of a run (`GMachine.stepCost`, `GMachine.runCost`), of an executed call
  (`GMachine.callCost`), and the executed calls and transitions (`GMachine.ExecCall`,
  `GMachine.ExecStart`, `GMachine.ExecResume`), as in `Cost/DriverCost.lean`.

## Main results

* **The simulation** (`GMachine.iterate_request`): if `c` computes `step` (`c.Computes step N`),
  then from the request `r` with fuel `k` above any stack, after exactly
  `execTransitions c a₀ N step k r` steps the machine returns `fuelRec a₀ step k r` to the same
  stack; `GMachine.execTransitions_add_one`: `execTransitions + 1 = 2 · execNodes`.
* **The machine computes the fuel recursion** (`GMachine.gMachineRun_eq_fuelRec_of_nodes`): from
  `Config.init k r`, gas at least `2 · execNodes c a₀ N step k r` gives the output
  `fuelRec a₀ step k r`, where `fuelRec a₀ step (k + 1) = step (fuelRec a₀ step k)`.
* **The call count** (`GMachine.execNodes_succ`): the children of an executed call are the requests
  of its coroutine answered one fuel level down.
* **The cost decomposition** (`GMachine.runCost_request`, `GMachine.runCost_init_of_le`): the cost
  of the run is `callCost`; **the uniform bound** (`GMachine.callCost_le`): with every executed
  start and resume transition costing at most `B`, `callCost ≤ execTransitions · B`; the predicates
  `ExecStart`, `ExecResume` are exactly the transitions of the run
  (`GMachine.execStart_iff_exists_iterate`, `GMachine.exists_execResume_iff_exists_iterate`).

## Notes

* States must be first-order data, so that a word-RAM program can store them
  (`WordRAM/Machine/GDriver.lean` is the generic word-RAM driver).
* The fuel convention is that of `Algorithm/Machine.lean`: a request with fuel `0` is answered
  `a₀` without starting its coroutine. A recursion `g` with `g 0 = step (fun _ => a₀)` (such as
  `assemblyTabF`) is `fuelRec a₀ step` shifted by one: `g k = fuelRec a₀ step (k + 1)`.
-/

namespace SingleExponentialLIP.Algorithm

/-! ### Coroutines -/

/-- The outcome of one transition of a coroutine with state type `σ`, requests of type `Q` and
answers of type `A`: issue the request `r` and resume in state `s`, or finish with the answer
`a`. -/
inductive GYield (σ Q A : Type) where
  /-- Issue the request `r`; resume in state `s` with its answer. -/
  | call (r : Q) (s : σ)
  /-- Finish with the answer `a`. -/
  | done (a : A)

namespace GYield

variable {σ Q A : Type}

/-- Run a coroutine, given by its resume function, from the outcome `y` of its last transition.
Requests are answered by `f`, and at most `fuel` of them are answered. The result is `none` if
the fuel runs out before the coroutine finishes. -/
def run (resume : σ → A → GYield σ Q A) (f : Q → A) : ℕ → GYield σ Q A → Option A
  | _, .done a => some a
  | 0, .call _ _ => none
  | k + 1, .call r s => run resume f k (resume s (f r))

/-- The requests issued while running, in order, with the same fuel convention as `run`. -/
def calls (resume : σ → A → GYield σ Q A) (f : Q → A) : ℕ → GYield σ Q A → List Q
  | _, .done _ => []
  | 0, .call _ _ => []
  | k + 1, .call r s => r :: calls resume f k (resume s (f r))

/-- **The suspensions of a run**: the pairs `(r, s)` of the transitions `call r s` met while running
from `y` with the requests answered by `f` (the fuel convention of `run`), in order. -/
def suspensions (resume : σ → A → GYield σ Q A) (f : Q → A) : ℕ → GYield σ Q A → List (Q × σ)
  | _, .done _ => []
  | 0, .call _ _ => []
  | k + 1, .call r s => (r, s) :: suspensions resume f k (resume s (f r))

variable {resume : σ → A → GYield σ Q A} {f : Q → A}

/-- A finished coroutine returns its answer. -/
@[simp] theorem run_done (k : ℕ) (a : A) : run resume f k (.done a) = some a := by
  cases k <;> rfl

/-- With no fuel left, a request is not answered. -/
@[simp] theorem run_zero_call (r : Q) (s : σ) : run resume f 0 (.call r s) = none := rfl

/-- One request answered, then the run from the resumed state. -/
@[simp] theorem run_succ_call (k : ℕ) (r : Q) (s : σ) :
    run resume f (k + 1) (.call r s) = run resume f k (resume s (f r)) := rfl

/-- A finished coroutine issues no request. -/
@[simp] theorem calls_done (k : ℕ) (a : A) : calls resume f k (.done a) = [] := by
  cases k <;> rfl

/-- With no fuel left, no request is recorded. -/
@[simp] theorem calls_zero_call (r : Q) (s : σ) : calls resume f 0 (.call r s) = [] := rfl

/-- One request, then the requests of the run from the resumed state. -/
@[simp] theorem calls_succ_call (k : ℕ) (r : Q) (s : σ) :
    calls resume f (k + 1) (.call r s) = r :: calls resume f k (resume s (f r)) := rfl

/-- A finished coroutine has no suspensions. -/
@[simp] theorem suspensions_done (k : ℕ) (a : A) : suspensions resume f k (.done a) = [] := by
  cases k <;> rfl

/-- With no fuel left, a request is not answered. -/
@[simp] theorem suspensions_zero_call (r : Q) (s : σ) :
    suspensions resume f 0 (.call r s) = [] := rfl

/-- One suspension, then the run from the resumed state. -/
@[simp] theorem suspensions_succ_call (k : ℕ) (r : Q) (s : σ) :
    suspensions resume f (k + 1) (.call r s) =
      (r, s) :: suspensions resume f k (resume s (f r)) := rfl

/-- More fuel does not change a finished run. -/
theorem run_mono {k : ℕ} {y : GYield σ Q A} {a : A} (h : run resume f k y = some a) (m : ℕ) :
    run resume f (k + m) y = some a := by
  induction k generalizing y with
  | zero =>
    cases y with
    | done a' => simpa using h
    | call r s => simp at h
  | succ k ih =>
    cases y with
    | done a' => simpa using h
    | call r s =>
      rw [show k + 1 + m = (k + m) + 1 by omega, run_succ_call]
      exact ih (by simpa using h)

/-- More fuel does not change a finished run (`≤` form). -/
theorem run_of_le {k k' : ℕ} {y : GYield σ Q A} {a : A} (h : run resume f k y = some a)
    (hk : k ≤ k') : run resume f k' y = some a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact run_mono h m

/-- More fuel does not change the requests of a finished run. -/
theorem calls_mono {k : ℕ} {y : GYield σ Q A} {a : A} (h : run resume f k y = some a) (m : ℕ) :
    calls resume f (k + m) y = calls resume f k y := by
  induction k generalizing y with
  | zero =>
    cases y with
    | done a' => simp
    | call r s => simp at h
  | succ k ih =>
    cases y with
    | done a' => simp
    | call r s =>
      rw [show k + 1 + m = (k + m) + 1 by omega, calls_succ_call, calls_succ_call]
      exact congrArg _ (ih (by simpa using h))

/-- A run issues at most as many requests as its fuel. -/
theorem length_calls_le (k : ℕ) (y : GYield σ Q A) : (calls resume f k y).length ≤ k := by
  induction k generalizing y with
  | zero => cases y <;> simp
  | succ k ih =>
    cases y with
    | done a => simp
    | call r s => simpa using ih _

/-- Two answering functions that agree on the requests actually issued give the same run. -/
theorem run_congr {g : Q → A} (k : ℕ) (y : GYield σ Q A)
    (hfg : ∀ r ∈ calls resume f k y, f r = g r) : run resume f k y = run resume g k y := by
  induction k generalizing y with
  | zero => cases y <;> rfl
  | succ k ih =>
    cases y with
    | done a => rfl
    | call r s =>
      have hr : f r = g r := hfg r (by simp)
      simp only [run_succ_call, hr]
      apply ih
      intro r' hr'
      apply hfg r'
      simp only [calls_succ_call, List.mem_cons]
      right
      simpa [hr] using hr'

/-- Two answering functions that agree on the requests actually issued give the same requests. -/
theorem calls_congr {g : Q → A} (k : ℕ) (y : GYield σ Q A)
    (hfg : ∀ r ∈ calls resume f k y, f r = g r) : calls resume f k y = calls resume g k y := by
  induction k generalizing y with
  | zero => cases y <;> rfl
  | succ k ih =>
    cases y with
    | done a => rfl
    | call r s =>
      have hr : f r = g r := hfg r (by simp)
      simp only [calls_succ_call, hr]
      congr 1
      apply ih
      intro r' hr'
      apply hfg r'
      simp only [calls_succ_call, List.mem_cons]
      right
      simpa [hr] using hr'

/-- **The requests of the suspensions are the requests issued** (`calls`). -/
theorem map_fst_suspensions (k : ℕ) (y : GYield σ Q A) :
    (suspensions resume f k y).map Prod.fst = calls resume f k y := by
  induction k generalizing y with
  | zero => cases y <;> rfl
  | succ k ih =>
    cases y with
    | done a => rfl
    | call r s => rw [suspensions_succ_call, calls_succ_call, List.map_cons, ih]

end GYield

/-- A step with arguments of type `α`, requests of type `Q` and answers of type `A`, presented as
a coroutine with a first-order state type `σ`. -/
structure GStepCo (α Q A : Type) where
  /-- The state type of the suspended coroutine. -/
  σ : Type
  /-- The first transition, on the arguments. -/
  start : α → GYield σ Q A
  /-- Resuming a suspended state with the answer to its last request. -/
  resume : σ → A → GYield σ Q A

namespace GStepCo

variable {α Q A : Type}

/-- The coroutine `c` computes the step `step` (a function of the request-answering function and
the arguments) with at most `N a` requests on the arguments `a`, whatever the answers are. -/
def Computes (c : GStepCo α Q A) (step : (Q → A) → α → A) (N : α → ℕ) : Prop :=
  ∀ (f : Q → A) (a : α), GYield.run c.resume f (N a) (c.start a) = some (step f a)

/-- The requests that `c` issues on the arguments `a` when requests are answered by `f`. -/
def callsOf (c : GStepCo α Q A) (f : Q → A) (N : α → ℕ) (a : α) : List Q :=
  GYield.calls c.resume f (N a) (c.start a)

/-- A larger request bound also works. -/
theorem computes_of_le {c : GStepCo α Q A} {step : (Q → A) → α → A} {N N' : α → ℕ}
    (h : c.Computes step N) (hN : ∀ a, N a ≤ N' a) : c.Computes step N' :=
  fun f a => GYield.run_of_le (h f a) (hN a)

/-- With a larger request bound, a coroutine issues the same requests (it has finished within the
smaller one). -/
theorem callsOf_of_le {c : GStepCo α Q A} {step : (Q → A) → α → A} {N N' : α → ℕ}
    (h : c.Computes step N) (hN : ∀ a, N a ≤ N' a) (f : Q → A) (a : α) :
    c.callsOf f N' a = c.callsOf f N a := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hN a)
  unfold callsOf
  rw [hm]
  exact GYield.calls_mono (h f a) m

end GStepCo

/-! ### The machine -/

namespace GMachine

/-- **The next event of the machine**: start the call of a request with a given fuel, or return
an answer to the frame on top of the stack. -/
inductive Event (Q A : Type) where
  /-- Start the call of the request `r` with fuel `fuel`. -/
  | request (fuel : ℕ) (r : Q)
  /-- Return the answer `a` to the frame on top of the stack (output it if the stack is empty). -/
  | answer (a : A)

/-- **A configuration of the machine**: the suspended frames `(fuel, state)`, the top first, and
the next event. All of it is first-order data when the states, requests and answers are. -/
structure Config (σ Q A : Type) where
  /-- The suspended frames `(fuel, state)`, the top first. -/
  stack : List (ℕ × σ)
  /-- The next event. -/
  event : Event Q A

variable {σ Q A : Type}

/-- The initial configuration: the request `r` with fuel `fuel`, and an empty stack. -/
def Config.init (fuel : ℕ) (r : Q) : Config σ Q A :=
  ⟨[], .request fuel r⟩

/-- The output of a configuration: the answer once the machine has halted (an answer to return
with an empty stack), `none` before. -/
def Config.output : Config σ Q A → Option A
  | ⟨[], .answer a⟩ => some a
  | _ => none

/-- After a transition `y` of a frame with fuel `k` above the stack `st`: on `call r s`, suspend
the frame as `(k, s)` and start `r` with fuel `k - 1`; on `done a`, return `a`. -/
def push (k : ℕ) (st : List (ℕ × σ)) : GYield σ Q A → Config σ Q A
  | .call r s => ⟨(k, s) :: st, .request (k - 1) r⟩
  | .done a => ⟨st, .answer a⟩

/-- A frame with fuel `k + 1` issuing a request is suspended, and the request gets fuel `k`. -/
@[simp]
theorem push_call (k : ℕ) (st : List (ℕ × σ)) (r : Q) (s : σ) :
    push (k + 1) st (.call r s : GYield σ Q A) = ⟨(k + 1, s) :: st, .request k r⟩ := by
  simp [push]

/-- A finishing frame returns its answer to the stack below it. -/
@[simp]
theorem push_done (k : ℕ) (st : List (ℕ × σ)) (a : A) :
    push k st (.done a : GYield σ Q A) = ⟨st, .answer a⟩ := rfl

/-- Iterating in two stages. -/
theorem iterate_add_eq {γ : Type*} {g : γ → γ} {x y z : γ} {a b : ℕ} (h₁ : g^[a] x = y)
    (h₂ : g^[b] y = z) : g^[a + b] x = z := by
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

end GMachine

/-- **One step of the machine** for the request coroutine `c` with default answer `a₀`:
* a request with fuel `0` is answered `a₀`;
* a request with fuel `k + 1` starts the coroutine; if it issues a request, its frame
  `(k + 1, state)` is pushed and the request is started with fuel `k`;
* an answer is returned to the frame on top of the stack, which is popped and resumed (and pushed
  back if it issues a further request);
* with an empty stack, an answer is the output, and the machine stays put. -/
def gMachineStep {Q A : Type} (c : GStepCo Q Q A) (a₀ : A) :
    GMachine.Config c.σ Q A → GMachine.Config c.σ Q A
  | ⟨st, .request 0 _⟩ => ⟨st, .answer a₀⟩
  | ⟨st, .request (k + 1) r⟩ => GMachine.push (k + 1) st (c.start r)
  | ⟨[], .answer a⟩ => ⟨[], .answer a⟩
  | ⟨(k, s) :: st, .answer a⟩ => GMachine.push k st (c.resume s a)

/-- **The machine run with `gas` steps** from the configuration `cfg`: its output then (`none` if
it has not halted). -/
def gMachineRun {Q A : Type} (c : GStepCo Q Q A) (a₀ : A) (gas : ℕ)
    (cfg : GMachine.Config c.σ Q A) : Option A :=
  ((gMachineStep c a₀)^[gas] cfg).output

namespace GMachine

/-! ### The simulation -/

section Simulation

variable {Q A : Type} (c : GStepCo Q Q A) (a₀ : A) (N : Q → ℕ) (step : (Q → A) → Q → A)

/-- **The recursion tied by fuel**: `a₀` at fuel `0`; at fuel `k + 1`, the step `step` with the
requests answered by the recursion at fuel `k`. -/
def fuelRec : ℕ → Q → A
  | 0, _ => a₀
  | k + 1, r => step (fuelRec k) r

/-- With no fuel, the recursion answers `a₀`. -/
@[simp]
theorem fuelRec_zero (r : Q) : fuelRec a₀ step 0 r = a₀ := rfl

/-- One unfolding of the recursion tied by fuel. -/
theorem fuelRec_succ (k : ℕ) (r : Q) : fuelRec a₀ step (k + 1) r = step (fuelRec a₀ step k) r :=
  rfl

/-- The requests issued by the executed call of `r` with fuel `k + 1` (answered at fuel `k`). -/
def execCalls (k : ℕ) (r : Q) : List Q :=
  c.callsOf (fuelRec a₀ step k) N r

/-- **The number of nodes of the executed call tree** of the request `r` with fuel `k`: one node
for the call, and the trees of its requests at fuel `k - 1` (a call with fuel `0` is a leaf). -/
def execNodes : ℕ → Q → ℕ
  | 0, _ => 1
  | k + 1, r => 1 + ((execCalls c a₀ N step k r).map (execNodes k)).sum

/-- **The number of machine transitions** for the request `r` with fuel `k`: one to start the
call, and for each request it issues, the transitions of that request plus one to resume. In
total, one per executed call plus one per request (`execTransitions_add_one`). -/
def execTransitions : ℕ → Q → ℕ
  | 0, _ => 1
  | k + 1, r => 1 + ((execCalls c a₀ N step k r).map fun r' => execTransitions k r' + 1).sum

/-- **The call count**: the node count unfolds to the call and the trees of its requests, answered
one fuel level down. -/
theorem execNodes_succ (k : ℕ) (r : Q) :
    execNodes c a₀ N step (k + 1) r =
      1 + ((c.callsOf (fuelRec a₀ step k) N r).map (execNodes c a₀ N step k)).sum := by
  rw [execNodes]
  rfl

/-- A call with fuel `0` is a leaf. -/
@[simp]
theorem execNodes_zero (r : Q) : execNodes c a₀ N step 0 r = 1 := rfl

/-- **Transitions and nodes**: the machine makes `2 · nodes − 1` transitions. -/
theorem execTransitions_add_one (k : ℕ) (r : Q) :
    execTransitions c a₀ N step k r + 1 = 2 * execNodes c a₀ N step k r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [execTransitions, execNodes, ih, List.sum_map_mul_left]
    omega

variable {c N step}

/-- **Running the coroutine of a frame** with fuel `k + 1`: if the coroutine, resumed with the
answers of the recursion at fuel `k`, finishes from `y` with the answer `a`, then the machine
goes from `push (k + 1) st y` to the answer `a` above `st`, in one transition per request plus
the transitions of the requests. -/
theorem iterate_push {a₀ : A} (k : ℕ)
    (ih : ∀ (r : Q) (st : List (ℕ × c.σ)),
      (gMachineStep c a₀)^[execTransitions c a₀ N step k r] ⟨st, .request k r⟩ =
        ⟨st, .answer (fuelRec a₀ step k r)⟩)
    (st : List (ℕ × c.σ)) (m : ℕ) (y : GYield c.σ Q A) (a : A)
    (h : GYield.run c.resume (fuelRec a₀ step k) m y = some a) :
    (gMachineStep c a₀)^[((GYield.calls c.resume (fuelRec a₀ step k) m y).map
        fun r' => execTransitions c a₀ N step k r' + 1).sum] (push (k + 1) st y) =
      ⟨st, .answer a⟩ := by
  induction m generalizing y with
  | zero =>
    cases y with
    | done a' =>
      rw [GYield.run_done] at h
      cases h
      rfl
    | call r s => simp at h
  | succ m ihm =>
    cases y with
    | done a' =>
      rw [GYield.run_done] at h
      cases h
      rfl
    | call r s =>
      rw [GYield.run_succ_call] at h
      rw [GYield.calls_succ_call, List.map_cons, List.sum_cons, push_call]
      exact iterate_add_eq (iterate_add_eq (ih r ((k + 1, s) :: st)) rfl) (ihm _ h)

/-- **The simulation**: if `c` computes `step` (with request bound `N`), then from the request `r`
with fuel `k` above any stack `st`, after exactly `execTransitions c a₀ N step k r` transitions
the machine returns the answer `fuelRec a₀ step k r` to the same stack. -/
theorem iterate_request (hc : c.Computes step N) (k : ℕ) (r : Q) (st : List (ℕ × c.σ)) :
    (gMachineStep c a₀)^[execTransitions c a₀ N step k r] ⟨st, .request k r⟩ =
      ⟨st, .answer (fuelRec a₀ step k r)⟩ := by
  induction k generalizing r st with
  | zero => rfl
  | succ k ih =>
    rw [execTransitions]
    exact iterate_add_eq rfl
      (iterate_push k ih st (N r) (c.start r) _ (hc (fuelRec a₀ step k) r))

/-- **The machine halts with the answer of the recursion**: from the initial configuration of the
request `r` with fuel `k`, every number of steps at least `execTransitions c a₀ N step k r` leads
to the halted configuration with the answer `fuelRec a₀ step k r`. -/
theorem iterate_init (hc : c.Computes step N) (k : ℕ) (r : Q) {gas : ℕ}
    (hgas : execTransitions c a₀ N step k r ≤ gas) :
    (gMachineStep c a₀)^[gas] (Config.init k r) = ⟨[], .answer (fuelRec a₀ step k r)⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hgas
  exact iterate_add_eq (iterate_request a₀ hc k r []) (Function.iterate_fixed rfl m)

/-- **The machine computes the recursion** (transition count form). -/
theorem gMachineRun_eq_fuelRec (hc : c.Computes step N) (k : ℕ) (r : Q) {gas : ℕ}
    (hgas : execTransitions c a₀ N step k r ≤ gas) :
    gMachineRun c a₀ gas (Config.init k r) = some (fuelRec a₀ step k r) := by
  rw [gMachineRun, iterate_init a₀ hc k r hgas]
  rfl

/-- **The machine computes the recursion** (node count form): `2 ·` (number of nodes of the
executed call tree) steps suffice. -/
theorem gMachineRun_eq_fuelRec_of_nodes (hc : c.Computes step N) (k : ℕ) (r : Q) {gas : ℕ}
    (hgas : 2 * execNodes c a₀ N step k r ≤ gas) :
    gMachineRun c a₀ gas (Config.init k r) = some (fuelRec a₀ step k r) :=
  gMachineRun_eq_fuelRec a₀ hc k r (by have := execTransitions_add_one c a₀ N step k r; omega)

end Simulation

/-! ### The cost of a run -/

section StepCost

variable {σ Q A : Type}

/-- **The cost of one step of the machine** from `cfg`, for the costs `startTime` of the start
transitions and `resumeTime` of the resume transitions: `startTime r` for a request `r` with
positive fuel (its coroutine is started), `resumeTime s a` for an answer `a` returned to a frame in
the state `s` (which is resumed), and `0` otherwise (a request with fuel `0` is answered at once;
the halted configuration stays put). -/
def stepCost (startTime : Q → ℕ) (resumeTime : σ → A → ℕ) (cfg : Config σ Q A) : ℕ :=
  match cfg.event with
  | .request 0 _ => 0
  | .request (_ + 1) r => startTime r
  | .answer a =>
    match cfg.stack with
    | [] => 0
    | (_, s) :: _ => resumeTime s a

variable (startTime : Q → ℕ) (resumeTime : σ → A → ℕ)

/-- A request with fuel `0` runs no transition. -/
@[simp] theorem stepCost_request_zero (L : List (ℕ × σ)) (r : Q) :
    stepCost startTime resumeTime ⟨L, .request 0 r⟩ = 0 := rfl

/-- A request with positive fuel runs its start transition. -/
@[simp] theorem stepCost_request_succ (k : ℕ) (L : List (ℕ × σ)) (r : Q) :
    stepCost startTime resumeTime ⟨L, .request (k + 1) r⟩ = startTime r := rfl

/-- The halted configuration runs no transition. -/
@[simp] theorem stepCost_answer_nil (a : A) :
    stepCost startTime resumeTime (⟨[], .answer a⟩ : Config σ Q A) = 0 := rfl

/-- An answer to a frame runs the resume transition of its state. -/
@[simp] theorem stepCost_answer_cons (k : ℕ) (s : σ) (L : List (ℕ × σ)) (a : A) :
    stepCost startTime resumeTime (⟨(k, s) :: L, .answer a⟩ : Config σ Q A) = resumeTime s a :=
  rfl

end StepCost

section RunCost

variable {Q A : Type} (c : GStepCo Q Q A) (a₀ : A) (startTime : Q → ℕ)
  (resumeTime : c.σ → A → ℕ)

/-- **The cost of a run**: the sum of the step costs of the first `gas` steps of the machine from
`cfg`. -/
def runCost (gas : ℕ) (cfg : Config c.σ Q A) : ℕ :=
  ∑ i ∈ Finset.range gas, stepCost startTime resumeTime ((gMachineStep c a₀)^[i] cfg)

/-- No step costs nothing. -/
@[simp] theorem runCost_zero (cfg : Config c.σ Q A) :
    runCost c a₀ startTime resumeTime 0 cfg = 0 := by
  simp [runCost]

/-- One step costs its step cost. -/
theorem runCost_one (cfg : Config c.σ Q A) :
    runCost c a₀ startTime resumeTime 1 cfg = stepCost startTime resumeTime cfg := by
  simp [runCost]

/-- **Runs compose**: the cost of `a + b` steps is the cost of the first `a` steps plus the cost
of `b` steps from the configuration reached. -/
theorem runCost_add (a b : ℕ) (cfg : Config c.σ Q A) :
    runCost c a₀ startTime resumeTime (a + b) cfg =
      runCost c a₀ startTime resumeTime a cfg +
        runCost c a₀ startTime resumeTime b ((gMachineStep c a₀)^[a] cfg) := by
  unfold runCost
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm a i, Function.iterate_add_apply]

/-- **The halted configuration costs nothing**, however many steps are made. -/
theorem runCost_halted (gas : ℕ) (a : A) :
    runCost c a₀ startTime resumeTime gas ⟨[], .answer a⟩ = 0 := by
  unfold runCost
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Function.iterate_fixed (f := gMachineStep c a₀) (x := ⟨[], .answer a⟩) rfl i]
  rfl

end RunCost

/-! ### The cost of an executed call and the executed transitions -/

section Exec

variable {Q A : Type} (c : GStepCo Q Q A) (a₀ : A) (N : Q → ℕ) (step : (Q → A) → Q → A)

/-- **The suspensions of an executed call**: the pairs `(r', s)` of the call of `r` with fuel
`k + 1`, its requests answered by the recursion at fuel `k`: it issues `r'` and is suspended in the
state `s` until the answer `fuelRec a₀ step k r'` arrives. -/
def execSuspensions (k : ℕ) (r : Q) : List (Q × c.σ) :=
  GYield.suspensions c.resume (fuelRec a₀ step k) (N r) (c.start r)

/-- The requests of the suspensions of an executed call are its requests `execCalls`. -/
theorem map_fst_execSuspensions (k : ℕ) (r : Q) :
    (execSuspensions c a₀ N step k r).map Prod.fst = execCalls c a₀ N step k r :=
  GYield.map_fst_suspensions (N r) (c.start r)

/-- A request of an executed call is issued in some suspended state. -/
theorem mem_execCalls_iff (k : ℕ) (r r' : Q) :
    r' ∈ execCalls c a₀ N step k r ↔ ∃ s, (r', s) ∈ execSuspensions c a₀ N step k r := by
  rw [← map_fst_execSuspensions, List.mem_map]
  constructor
  · rintro ⟨⟨r'', s⟩, h, rfl⟩
    exact ⟨s, h⟩
  · rintro ⟨s, h⟩
    exact ⟨(r', s), h, rfl⟩

/-- The transition count of an executed call, over its suspensions: one transition to start it and,
for each suspension, the transitions of the child call plus one to resume. -/
theorem execTransitions_succ_eq (k : ℕ) (r : Q) :
    execTransitions c a₀ N step (k + 1) r =
      1 + ((execSuspensions c a₀ N step k r).map fun p =>
        execTransitions c a₀ N step k p.1 + 1).sum := by
  rw [execTransitions, ← map_fst_execSuspensions, List.map_map]
  rfl

variable (startTime : Q → ℕ) (resumeTime : c.σ → A → ℕ)

/-- **The cost of an executed call** of the request `r` with fuel `k`, by recursion on the fuel as
`execTransitions`: `0` at fuel `0` (answered `a₀` without a transition); at fuel `k + 1`, the
start cost `startTime r` plus, for each suspension `(r', s)` of its run (the answers given by
`fuelRec a₀ step k`), the cost of the child call of `r'` with fuel `k` and the resume cost
`resumeTime s (fuelRec a₀ step k r')`. -/
def callCost : ℕ → Q → ℕ
  | 0, _ => 0
  | k + 1, r => startTime r + ((execSuspensions c a₀ N step k r).map fun p =>
      callCost k p.1 + resumeTime p.2 (fuelRec a₀ step k p.1)).sum

/-- A call with fuel `0` costs nothing. -/
@[simp] theorem callCost_zero (r : Q) :
    callCost c a₀ N step startTime resumeTime 0 r = 0 := rfl

/-- One unfolding of the cost of an executed call. -/
theorem callCost_succ (k : ℕ) (r : Q) :
    callCost c a₀ N step startTime resumeTime (k + 1) r =
      startTime r + ((execSuspensions c a₀ N step k r).map fun p =>
        callCost c a₀ N step startTime resumeTime k p.1 +
          resumeTime p.2 (fuelRec a₀ step k p.1)).sum := by
  rw [callCost]

/-- **The executed calls** in the call tree of the request `r` with fuel `k`, as pairs (fuel `k'`,
request `r'`): the call itself, and below an executed call with fuel `k' + 1`, the calls of the
requests it issues (`execCalls`, answered at fuel `k'`), with fuel `k'`. -/
inductive ExecCall (k : ℕ) (r : Q) : ℕ → Q → Prop
  /-- The call itself. -/
  | root : ExecCall k r k r
  /-- A call of a request issued by an executed call with positive fuel. -/
  | child {k' : ℕ} {r' r'' : Q} (h : ExecCall k r (k' + 1) r')
      (hr : r'' ∈ execCalls c a₀ N step k' r') : ExecCall k r k' r''

/-- **The executed start transitions** of the call of `r` with fuel `k`: the requests `r'` of the
executed calls with positive fuel, whose coroutine the machine starts (`c.start r'`). -/
def ExecStart (k : ℕ) (r r' : Q) : Prop :=
  ∃ k', ExecCall c a₀ N step k r (k' + 1) r'

/-- **The executed resume transitions** of the call of `r` with fuel `k`, as (request, state,
answer) triples `(r'', s, a)`: an executed call with fuel `k' + 1` issued the request `r''` and was
suspended in the state `s`; the machine resumes it (`c.resume s a`) with the answer
`a = fuelRec a₀ step k' r''` of the child call of `r''`. -/
def ExecResume (k : ℕ) (r r'' : Q) (s : c.σ) (a : A) : Prop :=
  ∃ k' r', ExecCall c a₀ N step k r (k' + 1) r' ∧ (r'', s) ∈ execSuspensions c a₀ N step k' r' ∧
    a = fuelRec a₀ step k' r''

variable {c a₀ N step}

/-- The fuel of an executed call is at most the fuel of the root. -/
theorem ExecCall.fuel_le {k k' : ℕ} {r r' : Q} (h : ExecCall c a₀ N step k r k' r') : k' ≤ k := by
  induction h with
  | root => exact le_rfl
  | child _ _ ih => omega

/-- The request of a resume triple is an executed call, and the answer is its answer. -/
theorem ExecResume.execCall {k : ℕ} {r r'' : Q} {s : c.σ} {a : A}
    (h : ExecResume c a₀ N step k r r'' s a) :
    ∃ k', ExecCall c a₀ N step k r k' r'' ∧ a = fuelRec a₀ step k' r'' := by
  obtain ⟨k', r', hc, hs, rfl⟩ := h
  exact ⟨k', ExecCall.child hc ((mem_execCalls_iff c a₀ N step k' r' r'').2 ⟨s, hs⟩), rfl⟩

end Exec

/-! ### The per-call decomposition of the cost -/

section CostSimulation

variable {Q A : Type} {c : GStepCo Q Q A} {N : Q → ℕ} {step : (Q → A) → Q → A}
  (startTime : Q → ℕ) (resumeTime : c.σ → A → ℕ)

/-- **Running the coroutine of a frame, with costs** (the cost form of `iterate_push`): if every
call with fuel `k` costs `callCost … k` over its `execTransitions` steps, and the coroutine resumed
with the answers of the recursion at fuel `k` finishes from `y`, then the steps from
`push (k + 1) st y` until the answer is returned cost, for each suspension `(r', s)`, the child
call of `r'` and the resume cost `resumeTime s (fuelRec a₀ step k r')`. -/
theorem runCost_push {a₀ : A} (k : ℕ)
    (ih : ∀ (r : Q) (st : List (ℕ × c.σ)),
      runCost c a₀ startTime resumeTime (execTransitions c a₀ N step k r) ⟨st, .request k r⟩ =
        callCost c a₀ N step startTime resumeTime k r)
    (hit : ∀ (r : Q) (st : List (ℕ × c.σ)),
      (gMachineStep c a₀)^[execTransitions c a₀ N step k r] ⟨st, .request k r⟩ =
        ⟨st, .answer (fuelRec a₀ step k r)⟩)
    (st : List (ℕ × c.σ)) (m : ℕ) (y : GYield c.σ Q A) (a : A)
    (h : GYield.run c.resume (fuelRec a₀ step k) m y = some a) :
    runCost c a₀ startTime resumeTime ((GYield.calls c.resume (fuelRec a₀ step k) m y).map
        fun r' => execTransitions c a₀ N step k r' + 1).sum (push (k + 1) st y) =
      ((GYield.suspensions c.resume (fuelRec a₀ step k) m y).map fun p =>
        callCost c a₀ N step startTime resumeTime k p.1 +
          resumeTime p.2 (fuelRec a₀ step k p.1)).sum := by
  induction m generalizing y with
  | zero =>
    cases y with
    | done a' => simp
    | call r s => simp at h
  | succ m ihm =>
    cases y with
    | done a' => simp
    | call r s =>
      rw [GYield.run_succ_call] at h
      have h1 := hit r ((k + 1, s) :: st)
      have h2 : (gMachineStep c a₀)^[execTransitions c a₀ N step k r + 1]
          ⟨(k + 1, s) :: st, .request k r⟩ =
            push (k + 1) st (c.resume s (fuelRec a₀ step k r)) := by
        rw [Function.iterate_succ_apply', h1]
        rfl
      simp only [GYield.calls_succ_call, GYield.suspensions_succ_call, List.map_cons,
        List.sum_cons, push_call]
      rw [runCost_add, h2, runCost_add, h1, ih r, runCost_one, stepCost_answer_cons, ihm _ h]

/-- **The per-call decomposition of the cost** (the cost form of `iterate_request`): if `c`
computes `step` (with request bound `N`), then from the request `r` with fuel `k` above any stack
`st`, the `execTransitions c a₀ N step k r` steps of the simulation cost exactly
`callCost c a₀ N step startTime resumeTime k r`. -/
theorem runCost_request (a₀ : A) (hc : c.Computes step N) (k : ℕ) (r : Q)
    (st : List (ℕ × c.σ)) :
    runCost c a₀ startTime resumeTime (execTransitions c a₀ N step k r) ⟨st, .request k r⟩ =
      callCost c a₀ N step startTime resumeTime k r := by
  induction k generalizing r st with
  | zero =>
    rw [show execTransitions c a₀ N step 0 r = 1 from rfl, runCost_one]
    rfl
  | succ k ih =>
    have hpush := runCost_push startTime resumeTime k ih
      (fun r st => iterate_request a₀ hc k r st) st (N r) (c.start r) _ (hc (fuelRec a₀ step k) r)
    have e : execTransitions c a₀ N step (k + 1) r = 1 + ((GYield.calls c.resume
        (fuelRec a₀ step k) (N r) (c.start r)).map fun r' =>
          execTransitions c a₀ N step k r' + 1).sum := rfl
    calc runCost c a₀ startTime resumeTime (execTransitions c a₀ N step (k + 1) r)
          ⟨st, .request (k + 1) r⟩
        = startTime r + runCost c a₀ startTime resumeTime ((GYield.calls c.resume
            (fuelRec a₀ step k) (N r) (c.start r)).map fun r' =>
              execTransitions c a₀ N step k r' + 1).sum
            (push (k + 1) st (c.start r)) := by
          rw [e, runCost_add, runCost_one, Function.iterate_one]
          rfl
      _ = callCost c a₀ N step startTime resumeTime (k + 1) r := by
          rw [hpush, callCost_succ]
          rfl

/-- **The cost of the whole run from the initial configuration**: with any gas at least
`execTransitions c a₀ N step k r`, the run from `Config.init k r` costs `callCost … k r` (the
halted configuration costs nothing). -/
theorem runCost_init_of_le (a₀ : A) (hc : c.Computes step N) (k : ℕ) (r : Q) {gas : ℕ}
    (hgas : execTransitions c a₀ N step k r ≤ gas) :
    runCost c a₀ startTime resumeTime gas (Config.init k r) =
      callCost c a₀ N step startTime resumeTime k r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hgas
  rw [runCost_add]
  have h1 := runCost_request startTime resumeTime a₀ hc k r []
  have h2 := iterate_request a₀ hc k r []
  change runCost c a₀ startTime resumeTime (execTransitions c a₀ N step k r)
      ⟨[], .request k r⟩ + runCost c a₀ startTime resumeTime d
        ((gMachineStep c a₀)^[execTransitions c a₀ N step k r] ⟨[], .request k r⟩) = _
  rw [h1, h2, runCost_halted, Nat.add_zero]

/-! ### The uniform bound -/

/-- **The uniform bound on the executed calls**: if every executed start transition (`ExecStart`)
and every executed resume transition (`ExecResume`) of the call of `r` with fuel `k` costs at most
`B`, then every executed call `(k', r')` costs at most `execTransitions c a₀ N step k' r' · B`. -/
theorem callCost_le_of_execCall {a₀ : A} {k : ℕ} {r : Q} {B : ℕ}
    (hstart : ∀ r', ExecStart c a₀ N step k r r' → startTime r' ≤ B)
    (hresume : ∀ r'' s a, ExecResume c a₀ N step k r r'' s a → resumeTime s a ≤ B) :
    ∀ k' r', ExecCall c a₀ N step k r k' r' →
      callCost c a₀ N step startTime resumeTime k' r' ≤ execTransitions c a₀ N step k' r' * B := by
  intro k'
  induction k' with
  | zero => intro r' _; simp
  | succ k' ih =>
    intro r' hr'
    rw [callCost_succ, execTransitions_succ_eq]
    have h1 : startTime r' ≤ B := hstart r' ⟨k', hr'⟩
    have h2 : ((execSuspensions c a₀ N step k' r').map fun p =>
        callCost c a₀ N step startTime resumeTime k' p.1 +
          resumeTime p.2 (fuelRec a₀ step k' p.1)).sum ≤
        ((execSuspensions c a₀ N step k' r').map fun p =>
          (execTransitions c a₀ N step k' p.1 + 1) * B).sum := by
      apply List.sum_le_sum
      intro p hp
      have hc : ExecCall c a₀ N step k r k' p.1 :=
        ExecCall.child hr' ((mem_execCalls_iff c a₀ N step k' r' p.1).2 ⟨p.2, hp⟩)
      have e1 := ih p.1 hc
      have e2 := hresume p.1 p.2 (fuelRec a₀ step k' p.1) ⟨k', r', hr', hp, rfl⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [Nat.add_mul, Nat.one_mul, ← List.sum_map_mul_right]
    exact Nat.add_le_add h1 h2

/-- **The uniform bound**: if every executed start and resume transition of the call of `r` with
fuel `k` costs at most `B`, then `callCost c a₀ N step startTime resumeTime k r ≤
execTransitions c a₀ N step k r · B`. -/
theorem callCost_le {a₀ : A} {k : ℕ} {r : Q} {B : ℕ}
    (hstart : ∀ r', ExecStart c a₀ N step k r r' → startTime r' ≤ B)
    (hresume : ∀ r'' s a, ExecResume c a₀ N step k r r'' s a → resumeTime s a ≤ B) :
    callCost c a₀ N step startTime resumeTime k r ≤ execTransitions c a₀ N step k r * B :=
  callCost_le_of_execCall startTime resumeTime hstart hresume k r .root

/-- **The cost of the run from the initial configuration**, bounded: with gas at least
`execTransitions c a₀ N step k r` and every executed transition costing at most `B`, the run from
`Config.init k r` costs at most `execTransitions c a₀ N step k r · B`. -/
theorem runCost_init_le (a₀ : A) (hc : c.Computes step N) {k : ℕ} {r : Q} {gas B : ℕ}
    (hgas : execTransitions c a₀ N step k r ≤ gas)
    (hstart : ∀ r', ExecStart c a₀ N step k r r' → startTime r' ≤ B)
    (hresume : ∀ r'' s a, ExecResume c a₀ N step k r r'' s a → resumeTime s a ≤ B) :
    runCost c a₀ startTime resumeTime gas (Config.init k r) ≤
      execTransitions c a₀ N step k r * B := by
  rw [runCost_init_of_le startTime resumeTime a₀ hc k r hgas]
  exact callCost_le startTime resumeTime hstart hresume

/-! ### The predicates are exactly the transitions of the run -/

/-- **Positions in the run of a frame**: each suspension `(r', s)` of the coroutine run from `y` is
reached from `push (k + 1) st y` after `j` steps, with the frame `(k + 1, s)` on top and the request
`r'` with fuel `k` to start, and its child call ends within the steps of the run. -/
theorem exists_iterate_push_suspension {a₀ : A} (k : ℕ)
    (hit : ∀ (r : Q) (st : List (ℕ × c.σ)),
      (gMachineStep c a₀)^[execTransitions c a₀ N step k r] ⟨st, .request k r⟩ =
        ⟨st, .answer (fuelRec a₀ step k r)⟩)
    (st : List (ℕ × c.σ)) (m : ℕ) (y : GYield c.σ Q A) :
    ∀ p ∈ GYield.suspensions c.resume (fuelRec a₀ step k) m y,
      ∃ j, j + execTransitions c a₀ N step k p.1 + 1 ≤
          ((GYield.calls c.resume (fuelRec a₀ step k) m y).map
            fun r' => execTransitions c a₀ N step k r' + 1).sum ∧
        (gMachineStep c a₀)^[j] (push (k + 1) st y) = ⟨(k + 1, p.2) :: st, .request k p.1⟩ := by
  induction m generalizing y with
  | zero => cases y <;> simp
  | succ m ihm =>
    cases y with
    | done a => simp
    | call r s =>
      intro p hp
      rw [GYield.suspensions_succ_call, List.mem_cons] at hp
      rw [GYield.calls_succ_call, List.map_cons, List.sum_cons]
      rcases hp with rfl | hp
      · dsimp only
        exact ⟨0, by omega, by rw [push_call]; rfl⟩
      · obtain ⟨j, hj, hjit⟩ := ihm (c.resume s (fuelRec a₀ step k r)) p hp
        refine ⟨execTransitions c a₀ N step k r + 1 + j, by omega, ?_⟩
        have h2 : (gMachineStep c a₀)^[execTransitions c a₀ N step k r + 1]
            (push (k + 1) st (.call r s)) = push (k + 1) st (c.resume s (fuelRec a₀ step k r)) := by
          rw [push_call, Function.iterate_succ_apply', hit r ((k + 1, s) :: st)]
          rfl
        rw [Nat.add_comm, Function.iterate_add_apply, h2, hjit]

/-- **Positions of the executed calls**: every executed call `(k', r')` of the call of `r` with
fuel `k` is started from the request `r'` with fuel `k'` at some step `i` of the simulation from
any stack, and its run ends within the run of the root. -/
theorem ExecCall.exists_iterate {a₀ : A} (hc : c.Computes step N) {k k' : ℕ} {r r' : Q}
    (h : ExecCall c a₀ N step k r k' r') (st : List (ℕ × c.σ)) :
    ∃ i st', i + execTransitions c a₀ N step k' r' ≤ execTransitions c a₀ N step k r ∧
      (gMachineStep c a₀)^[i] ⟨st, .request k r⟩ = ⟨st', .request k' r'⟩ := by
  induction h with
  | root => exact ⟨0, st, by omega, rfl⟩
  | @child k' r' r'' h hr ih =>
    obtain ⟨i, st', hi, hit⟩ := ih
    obtain ⟨s, hs⟩ := (mem_execCalls_iff c a₀ N step k' r' r'').1 hr
    obtain ⟨j, hj, hjit⟩ := exists_iterate_push_suspension k'
      (fun r st => iterate_request a₀ hc k' r st) st' (N r') (c.start r') (r'', s) hs
    dsimp only at hj hjit
    have e : execTransitions c a₀ N step (k' + 1) r' = 1 + ((GYield.calls c.resume
        (fuelRec a₀ step k') (N r') (c.start r')).map fun r' =>
          execTransitions c a₀ N step k' r' + 1).sum := rfl
    refine ⟨i + 1 + j, (k' + 1, s) :: st', by omega, ?_⟩
    rw [show i + 1 + j = j + (1 + i) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, hit, Function.iterate_one]
    exact hjit

/-- **Every executed start transition is run**: the request `r'` of an `ExecStart` is started at
some step `i < execTransitions c a₀ N step k r` of the run from `Config.init k r`. -/
theorem ExecStart.exists_iterate {a₀ : A} (hc : c.Computes step N) {k : ℕ} {r r' : Q}
    (h : ExecStart c a₀ N step k r r') :
    ∃ i < execTransitions c a₀ N step k r, ∃ st k',
      (gMachineStep c a₀)^[i] (Config.init k r) = ⟨st, .request (k' + 1) r'⟩ := by
  obtain ⟨k', hk'⟩ := h
  obtain ⟨i, st', hi, hit⟩ := hk'.exists_iterate hc []
  have e : execTransitions c a₀ N step (k' + 1) r' = 1 + ((GYield.calls c.resume
      (fuelRec a₀ step k') (N r') (c.start r')).map fun r' =>
        execTransitions c a₀ N step k' r' + 1).sum := rfl
  exact ⟨i, by omega, st', k', hit⟩

/-- **Every executed resume transition is run**: for a resume triple `(r'', s, a)`, the frame in the
state `s` is resumed with the answer `a` at some step `i < execTransitions c a₀ N step k r` of the
run from `Config.init k r`. -/
theorem ExecResume.exists_iterate {a₀ : A} (hc : c.Computes step N) {k : ℕ} {r r'' : Q}
    {s : c.σ} {a : A} (h : ExecResume c a₀ N step k r r'' s a) :
    ∃ i < execTransitions c a₀ N step k r, ∃ st k',
      (gMachineStep c a₀)^[i] (Config.init k r) = ⟨(k' + 1, s) :: st, .answer a⟩ := by
  obtain ⟨k', r', hc', hs, rfl⟩ := h
  obtain ⟨i, st', hi, hit⟩ := hc'.exists_iterate hc []
  obtain ⟨j, hj, hjit⟩ := exists_iterate_push_suspension k'
    (fun r st => iterate_request a₀ hc k' r st) st' (N r') (c.start r') (r'', s) hs
  dsimp only at hj hjit
  have e : execTransitions c a₀ N step (k' + 1) r' = 1 + ((GYield.calls c.resume
      (fuelRec a₀ step k') (N r') (c.start r')).map fun r' =>
        execTransitions c a₀ N step k' r' + 1).sum := rfl
  refine ⟨i + 1 + j + execTransitions c a₀ N step k' r'', by omega, st', k', ?_⟩
  rw [show i + 1 + j + execTransitions c a₀ N step k' r'' =
      execTransitions c a₀ N step k' r'' + (j + (1 + i)) by omega, Function.iterate_add_apply,
    Function.iterate_add_apply, Function.iterate_add_apply]
  change (gMachineStep c a₀)^[execTransitions c a₀ N step k' r'']
    ((gMachineStep c a₀)^[j] ((gMachineStep c a₀)^[1]
      ((gMachineStep c a₀)^[i] ⟨[], .request k r⟩))) = _
  rw [hit, Function.iterate_one]
  change (gMachineStep c a₀)^[execTransitions c a₀ N step k' r'']
    ((gMachineStep c a₀)^[j] (push (k' + 1) st' (c.start r'))) = _
  rw [hjit]
  exact iterate_request a₀ hc k' r'' ((k' + 1, s) :: st')

/-- **Every transition run is an executed transition**: within the first
`execTransitions c a₀ N step k r` steps from `Config.init k r`, a request with positive fuel that
is started is an `ExecStart` request, and a frame in the state `s` resumed with the answer `a` gives
an `ExecResume` triple. (Proof: with the costs `0` on the executed transitions and `1` elsewhere,
the run costs `0` by `callCost_le`.) -/
theorem iterate_init_execTransition {a₀ : A} (hc : c.Computes step N) {k : ℕ} {r : Q} {i : ℕ}
    (hi : i < execTransitions c a₀ N step k r) :
    (∀ st k' r', (gMachineStep c a₀)^[i] (Config.init k r) = ⟨st, .request (k' + 1) r'⟩ →
      ExecStart c a₀ N step k r r') ∧
    (∀ st k' s a, (gMachineStep c a₀)^[i] (Config.init k r) = ⟨(k', s) :: st, .answer a⟩ →
      ∃ r'', ExecResume c a₀ N step k r r'' s a) := by
  classical
  let sT : Q → ℕ := fun r' => if ExecStart c a₀ N step k r r' then 0 else 1
  let rT : c.σ → A → ℕ := fun s a => if ∃ r'', ExecResume c a₀ N step k r r'' s a then 0 else 1
  have h0 : runCost c a₀ sT rT (execTransitions c a₀ N step k r) (Config.init k r) = 0 := by
    have hle := runCost_init_le sT rT a₀ hc (k := k) (r := r) (B := 0) le_rfl
      (fun r' h => by simp only [sT, ite_eq_left h, le_refl])
      (fun r'' s a h => by
        simp only [rT, ite_eq_left (⟨r'', h⟩ : ∃ r'', ExecResume c a₀ N step k r r'' s a),
          le_refl])
    omega
  have hstep : stepCost sT rT ((gMachineStep c a₀)^[i] (Config.init k r)) = 0 :=
    (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_range.2 hi)
  refine ⟨fun st k' r' he => ?_, fun st k' s a he => ?_⟩
  · rw [he, stepCost_request_succ] at hstep
    by_contra hn
    simp only [sT, ite_eq_right hn, one_ne_zero] at hstep
  · rw [he, stepCost_answer_cons] at hstep
    by_contra hn
    simp only [rT, ite_eq_right hn, one_ne_zero] at hstep

/-- **The executed start transitions are exactly the starts of the run**: `ExecStart … r'` holds
iff the request `r'` is started (with positive fuel) at some step
`i < execTransitions c a₀ N step k r` of the run from `Config.init k r`. -/
theorem execStart_iff_exists_iterate {a₀ : A} (hc : c.Computes step N) {k : ℕ} {r r' : Q} :
    ExecStart c a₀ N step k r r' ↔ ∃ i < execTransitions c a₀ N step k r, ∃ st k',
      (gMachineStep c a₀)^[i] (Config.init k r) = ⟨st, .request (k' + 1) r'⟩ := by
  refine ⟨fun h => h.exists_iterate hc, ?_⟩
  rintro ⟨i, hi, st, k', he⟩
  exact (iterate_init_execTransition hc hi).1 st k' r' he

/-- **The executed resume transitions are exactly the resumes of the run**: some
`ExecResume … r'' s a` holds iff a frame in the state `s` is resumed with the answer `a` at some
step `i < execTransitions c a₀ N step k r` of the run from `Config.init k r`. -/
theorem exists_execResume_iff_exists_iterate {a₀ : A} (hc : c.Computes step N) {k : ℕ} {r : Q}
    {s : c.σ} {a : A} :
    (∃ r'', ExecResume c a₀ N step k r r'' s a) ↔ ∃ i < execTransitions c a₀ N step k r, ∃ st k',
      (gMachineStep c a₀)^[i] (Config.init k r) = ⟨(k' + 1, s) :: st, .answer a⟩ := by
  refine ⟨fun ⟨_, h⟩ => h.exists_iterate hc, ?_⟩
  rintro ⟨i, hi, st, k', he⟩
  exact (iterate_init_execTransition hc hi).2 st (k' + 1) s a he

end CostSimulation

end GMachine

end SingleExponentialLIP.Algorithm
