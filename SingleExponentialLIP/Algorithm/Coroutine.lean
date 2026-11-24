import SingleExponentialLIP.Algorithm.Cosets

/-!
# Recursive calls as first-order coroutines

The word RAM has no recursion, so one fixed program must run the recursion of Algorithm 1.1 and
`Shell_D` with an explicit stack. To prepare for this, each step is presented as a *coroutine*
with a first-order state. Started on its arguments, it either finishes with an answer or issues
one recursive call (a *request*) together with the state in which to resume. Resumed with the
answer to that request, it does the same again. A driver holding a stack of suspended states then
runs the whole recursion, and the word-RAM program implements the driver and the transitions.

States must be first-order data: numbers, vectors, lists, matrices, cosets, products and sums,
with no functions other than finite vectors `Fin n → ℚ`. That way the word-RAM program can store
them in memory.

## Main definitions

* `Req n n'`: a recursive call, to a lattice pair or to a finite (shell) pair.
* `Ans n n'`: its answer, an optional compact coset.
* `Req.answer L S`: answering requests with given lattice and finite solvers.
* `Yield σ n n'`: the outcome of one transition, either `call r s` (issue `r`, resume in `s`) or
  `done a`.
* `Yield.run resume f fuel y`: the final answer, obtained by answering at most `fuel` requests
  with `f`. It is `none` if the fuel runs out.
* `Yield.calls resume f fuel y`: the requests issued, in order.
* `StepCo α n n'`: a step with arguments of type `α` as a coroutine. `StepCo.Computes c step N`
  means that for every way `f` of answering requests, the coroutine started on `a` returns
  `step f a` within `N a` requests.
-/

namespace SingleExponentialLIP.Algorithm

variable {n n' : ℕ}

/-- A recursive call of Algorithm 1.1 and `Shell_D`: a lattice call `L(B, B')` on two bases, or
a finite call `Shell_D(X, X')` with the block rank `D` and the squared radii of both shells. -/
inductive Req (n n' : ℕ) where
  /-- The lattice call on the bases `B`, `B'`. -/
  | lattice (B : List (Vec n)) (B' : List (Vec n'))
  /-- The finite call with block rank `D` on the shells `X`, `X'` of squared radii `ρ`, `ρ'`. -/
  | shell (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ)

/-- The answer to a request: a compact coset, or `none` for the empty transporter. -/
abbrev Ans (n n' : ℕ) := Option (CosetF n n')

/-- Answering requests with a lattice solver `L` and a finite solver `S`. -/
def Req.answer (L : List (Vec n) → List (Vec n') → Ans n n')
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Ans n n') : Req n n' → Ans n n'
  | .lattice B B' => L B B'
  | .shell D X ρ X' ρ' => S D X ρ X' ρ'

@[simp] theorem Req.answer_lattice (L : List (Vec n) → List (Vec n') → Ans n n')
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Ans n n') (B : List (Vec n))
    (B' : List (Vec n')) : Req.answer L S (.lattice B B') = L B B' := rfl

@[simp] theorem Req.answer_shell (L : List (Vec n) → List (Vec n') → Ans n n')
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Ans n n') (D : ℕ) (X : List (Vec n))
    (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ) :
    Req.answer L S (.shell D X ρ X' ρ') = S D X ρ X' ρ' := rfl

/-- The lattice solver induced by a request-answering function. -/
def latticeOfAnswer (f : Req n n' → Ans n n') : List (Vec n) → List (Vec n') → Ans n n' :=
  fun B B' => f (.lattice B B')

/-- The finite solver induced by a request-answering function. -/
def shellOfAnswer (f : Req n n' → Ans n n') :
    ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Ans n n' :=
  fun D X ρ X' ρ' => f (.shell D X ρ X' ρ')

theorem answer_latticeOfAnswer_shellOfAnswer (f : Req n n' → Ans n n') :
    Req.answer (latticeOfAnswer f) (shellOfAnswer f) = f := by
  funext r; cases r <;> rfl

/-- The outcome of one transition of a coroutine with state type `σ`: issue the request `r` and
resume in state `s`, or finish with the answer `a`. -/
inductive Yield (σ : Type) (n n' : ℕ) where
  /-- Issue the request `r`; resume in state `s` with its answer. -/
  | call (r : Req n n') (s : σ)
  /-- Finish with the answer `a`. -/
  | done (a : Ans n n')

namespace Yield

variable {σ : Type}

/-- Run a coroutine, given by its resume function, from the outcome `y` of its last transition.
Requests are answered by `f`, and at most `fuel` of them are answered. The result is `none` if
the fuel runs out before the coroutine finishes. -/
def run (resume : σ → Ans n n' → Yield σ n n') (f : Req n n' → Ans n n') :
    ℕ → Yield σ n n' → Option (Ans n n')
  | _, .done a => some a
  | 0, .call _ _ => none
  | k + 1, .call r s => run resume f k (resume s (f r))

/-- The requests issued while running, in order, with the same fuel convention as `run`. -/
def calls (resume : σ → Ans n n' → Yield σ n n') (f : Req n n' → Ans n n') :
    ℕ → Yield σ n n' → List (Req n n')
  | _, .done _ => []
  | 0, .call _ _ => []
  | k + 1, .call r s => r :: calls resume f k (resume s (f r))

variable {resume : σ → Ans n n' → Yield σ n n'} {f : Req n n' → Ans n n'}

@[simp] theorem run_done (k : ℕ) (a : Ans n n') : run resume f k (.done a) = some a := by
  cases k <;> rfl

@[simp] theorem run_zero_call (r : Req n n') (s : σ) : run resume f 0 (.call r s) = none := rfl

@[simp] theorem run_succ_call (k : ℕ) (r : Req n n') (s : σ) :
    run resume f (k + 1) (.call r s) = run resume f k (resume s (f r)) := rfl

@[simp] theorem calls_done (k : ℕ) (a : Ans n n') : calls resume f k (.done a) = [] := by
  cases k <;> rfl

@[simp] theorem calls_succ_call (k : ℕ) (r : Req n n') (s : σ) :
    calls resume f (k + 1) (.call r s) = r :: calls resume f k (resume s (f r)) := rfl

/-- More fuel does not change a finished run. -/
theorem run_mono {k : ℕ} {y : Yield σ n n'} {a : Ans n n'} (h : run resume f k y = some a)
    (m : ℕ) : run resume f (k + m) y = some a := by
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
theorem run_of_le {k k' : ℕ} {y : Yield σ n n'} {a : Ans n n'} (h : run resume f k y = some a)
    (hk : k ≤ k') : run resume f k' y = some a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact run_mono h m

/-- More fuel does not change the requests of a finished run. -/
theorem calls_mono {k : ℕ} {y : Yield σ n n'} {a : Ans n n'} (h : run resume f k y = some a)
    (m : ℕ) : calls resume f (k + m) y = calls resume f k y := by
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

/-- A finished run issues at most as many requests as its fuel. -/
theorem length_calls_le (k : ℕ) (y : Yield σ n n') : (calls resume f k y).length ≤ k := by
  induction k generalizing y with
  | zero => cases y <;> simp [calls]
  | succ k ih =>
    cases y with
    | done a => simp
    | call r s => simpa using ih _

/-- Two answering functions that agree on the requests actually issued give the same run. -/
theorem run_congr {g : Req n n' → Ans n n'} (k : ℕ) (y : Yield σ n n')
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
theorem calls_congr {g : Req n n' → Ans n n'} (k : ℕ) (y : Yield σ n n')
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

end Yield

/-- A step with arguments of type `α`, presented as a coroutine with a first-order state type
`σ`. -/
structure StepCo (α : Type) (n n' : ℕ) where
  /-- The state type of the suspended coroutine. -/
  σ : Type
  /-- The first transition, on the arguments. -/
  start : α → Yield σ n n'
  /-- Resuming a suspended state with the answer to its last request. -/
  resume : σ → Ans n n' → Yield σ n n'

namespace StepCo

variable {α : Type}

/-- The coroutine `c` computes the step `step` (a function of the request-answering function and
the arguments) with at most `N a` requests on the arguments `a`, whatever the answers are. -/
def Computes (c : StepCo α n n') (step : (Req n n' → Ans n n') → α → Ans n n') (N : α → ℕ) :
    Prop :=
  ∀ (f : Req n n' → Ans n n') (a : α), Yield.run c.resume f (N a) (c.start a) = some (step f a)

/-- The requests that `c` issues on the arguments `a` when requests are answered by `f`. -/
def callsOf (c : StepCo α n n') (f : Req n n' → Ans n n') (N : α → ℕ) (a : α) :
    List (Req n n') :=
  Yield.calls c.resume f (N a) (c.start a)

end StepCo

end SingleExponentialLIP.Algorithm
