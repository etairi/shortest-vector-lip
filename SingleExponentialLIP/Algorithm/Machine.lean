import SingleExponentialLIP.Algorithm.RecursionF
import SingleExponentialLIP.Algorithm.Coroutine

/-!
# The recursion of Algorithm 1.1 and `Shell_D` on a machine with an explicit stack

The word RAM has no recursion, and the running-time theorem (Theorem 3 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*) needs one fixed program for all
input sizes. This module therefore runs the mutual recursion `latticeF`/`shellF` of
`Algorithm/RecursionF.lean` (Algorithm 1.1 and `Shell_D`, Proposition 2) on a machine whose
configurations are first-order data: a stack of suspended frames and the next event. Every step
of the recursion becomes a coroutine in the sense of `Algorithm/Coroutine.lean`, with a
first-order state (numbers, coordinate vectors, lists, cosets, products and sums).

## Main definitions

* `latticeCo PF HO VO G G'`: the lattice step `latticeStepF` (Algorithm 1.1) as a coroutine. Its
  state `LatticeCoState` holds the block `D = |B|`, the chain fuel, the current bases `Kᵢ,₀`,
  `Kᵢ,₁` and the finished levels `(Cⱼ, Kⱼ,₀, Kⱼ,₁)`. At each level it runs the signature test
  (line 7) and issues one shell request `Shell_D(Xᵢ,₀, Xᵢ,₁)` (line 9); at the end of the chain it
  runs the backward `liftF` combinations (lines 15–19) over the collected levels.
* `step3Co PF HO G G'`: Step 3 of `Shell_D` (Eq. (13)) as a coroutine: two lattice requests, then
  the point filter and the rebasing (state `Step3CoState`).
* `shellCo PF HO GO SO G G' c4 c5`: one step `shellStepF` of `Shell_D`: `branchF` (Steps 1–2), then
  the base case (an immediate answer), `step3Co`, or the coroutines `c4`, `c5` of Steps 4 and 5,
  which are parameters. Its state type is the sum `Step3CoState n n' ⊕ c4.σ ⊕ c5.σ`.
* `Machine.dispatchCo cl cs`: one coroutine for all requests (lattice requests to `cl`, shell
  requests to `cs`, state type `cl.σ ⊕ cs.σ`); `machineCo` is the instance for `latticeCo` and
  `shellCo`.
* The driver, for any coroutine `c` on requests: configurations `Machine.Config c.σ n n'` (a stack
  of frames `(fuel, state)`, the top first, and an event `Machine.Event`: a request to start with a
  given fuel, or an answer to return), one step `machineStep c`, and `machineRun c gas cfg`, the
  output after `gas` steps. A request with fuel `0` is answered `none`, as `latticeF 0` and
  `shellF 0` are. A request with fuel `k + 1` starts its coroutine; when a frame with fuel `k`
  issues a request, it is suspended on the stack and the request is started with fuel `k - 1`;
  when a coroutine finishes, its frame is gone and the answer is returned to the frame below
  (which is resumed), or output if the stack is empty.
* `Machine.fuelRec step`: the recursion tied by fuel (`none` at fuel `0`, `step` applied to the
  recursion one level down). `Machine.execNodes` and `Machine.execTransitions` count the nodes of
  the executed call tree and the machine transitions (one per executed call plus one per
  request it issues).

## Main results

* `latticeCo_computes`: `latticeCo` computes `latticeStepF` with at most `|B|` requests;
  `latticeCo_callsOf`: its requests are the executed finite calls `latticeStepCallsF`, as shell
  requests with block `|B|`, in order.
* `step3Co_computes`, `step3Co_callsOf`: two requests at most; the second one only if the first
  answer is nonempty.
* `shellCo_computes`: given `Computes` hypotheses for `c4` and `c5` against `step4F` and `step5F`
  exactly as `shellStepF` calls them (`Machine.step4Spec`, `Machine.step5Spec`), `shellCo` computes
  `shellStepF`. `shellCo_callsOf` lists its requests by branch.
* `Machine.iterate_request` (the simulation, for any coroutine computing `step`): from a request
  `r` with fuel `k` on top of any stack, after exactly `execTransitions k r` steps the machine
  returns the answer `fuelRec step k r` to the same stack. `execTransitions k r + 1 = 2 ·
  execNodes k r` (`Machine.execTransitions_add_one`).
* **The machine computes the recursion** (`machineRun_latticeF`, `machineRun_shellF`): for every
  fuel and all inputs, with at least `2 ·` (number of nodes of the executed call tree) steps of
  gas, the machine started on a lattice (shell) request returns `latticeF … fuel B B'`
  (`shellF … fuel D X ρ X' ρ'`). No hypothesis on the inputs is needed: the machine simulates the
  recursive definition. The only hypotheses are the `Computes` facts for the coroutines of
  Steps 4 and 5. `iterate_machineStep_latticeF`, `iterate_machineStep_shellF` give the final
  configuration with the exact count `machineTransitions`. `machineRun_lipF`: started on the input
  bases with fuel `fuelBound n`, the machine outputs `lipF` (after `toAnswerF`).
* Node counts of the executed call tree: `machineNodes_succ_lattice` (the children of a lattice
  call are its executed finite calls `latticeStepCallsF`), `machineNodes_succ_shell`, and by
  branch `machineNodes_succ_shell_of_leaf` (rejections and base cases are leaves),
  `machineNodes_succ_shell_of_cut3` (the lattice call on the sections, then the one on the
  projections if the first answer is nonempty), `machineNodes_succ_shell_of_cut4`,
  `machineNodes_succ_shell_of_stars` (the requests of `c4`, `c5`).

## Notes

* The arguments of the Step 4 and Step 5 coroutines are the tuples `Machine.Step4Args` =
  `(D, X, X', W, W')` and `Machine.Step5Args` = `(D, X, X', ρ, ρ')`. A coroutine with another
  argument tuple is adapted with `Machine.comapCo` (`Machine.computes_comapCo`).
* Each step of the machine either starts a call (a request event) or returns an answer to a
  suspended frame; so the number of steps is the number of executed calls plus the number of
  requests, which is `2 · nodes − 1`.
* Costs of the individual transitions (the word-RAM cost of each coroutine step) are not treated
  here.
-/

namespace SingleExponentialLIP.Algorithm

variable {n n' : ℕ}

/-! ### Generic helpers -/

namespace Machine

section Helpers

variable {σ τ α β : Type}

/-- Relabel the suspended state of a transition by `g` (used to embed the states of a coroutine
into a sum of state types). -/
def mapYield (g : σ → τ) : Yield σ n n' → Yield τ n n'
  | .call r s => .call r (g s)
  | .done a => .done a

/-- Relabelling a request transition relabels its state. -/
@[simp]
theorem mapYield_call (g : σ → τ) (r : Req n n') (s : σ) :
    mapYield g (.call r s : Yield σ n n') = .call r (g s) := rfl

/-- Relabelling leaves a finished transition unchanged. -/
@[simp]
theorem mapYield_done (g : σ → τ) (a : Ans n n') :
    mapYield g (.done a : Yield σ n n') = .done a := rfl

/-- A coroutine whose resume function commutes with the relabelling `g` runs the same. -/
theorem run_mapYield {resume : σ → Ans n n' → Yield σ n n'}
    {resume' : τ → Ans n n' → Yield τ n n'} {g : σ → τ}
    (h : ∀ s a, resume' (g s) a = mapYield g (resume s a)) (f : Req n n' → Ans n n') (k : ℕ)
    (y : Yield σ n n') :
    Yield.run resume' f k (mapYield g y) = Yield.run resume f k y := by
  induction k generalizing y with
  | zero => cases y <;> rfl
  | succ k ih =>
    cases y with
    | done a => rfl
    | call r s =>
      rw [mapYield_call, Yield.run_succ_call, Yield.run_succ_call, h]
      exact ih _

/-- A coroutine whose resume function commutes with the relabelling `g` issues the same
requests. -/
theorem calls_mapYield {resume : σ → Ans n n' → Yield σ n n'}
    {resume' : τ → Ans n n' → Yield τ n n'} {g : σ → τ}
    (h : ∀ s a, resume' (g s) a = mapYield g (resume s a)) (f : Req n n' → Ans n n') (k : ℕ)
    (y : Yield σ n n') :
    Yield.calls resume' f k (mapYield g y) = Yield.calls resume f k y := by
  induction k generalizing y with
  | zero => cases y <;> rfl
  | succ k ih =>
    cases y with
    | done a => rfl
    | call r s =>
      rw [mapYield_call, Yield.calls_succ_call, Yield.calls_succ_call, h]
      exact congrArg _ (ih _)

/-- A larger request bound also works. -/
theorem computes_of_le {c : StepCo α n n'} {step : (Req n n' → Ans n n') → α → Ans n n'}
    {N N' : α → ℕ} (h : c.Computes step N) (hN : ∀ a, N a ≤ N' a) : c.Computes step N' :=
  fun f a => Yield.run_of_le (h f a) (hN a)

/-- With a larger request bound, a coroutine issues the same requests (it has finished within
the smaller one). -/
theorem callsOf_of_le {c : StepCo α n n'} {step : (Req n n' → Ans n n') → α → Ans n n'}
    {N N' : α → ℕ} (h : c.Computes step N) (hN : ∀ a, N a ≤ N' a) (f : Req n n' → Ans n n')
    (a : α) : c.callsOf f N' a = c.callsOf f N a := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hN a)
  unfold StepCo.callsOf
  rw [hm]
  exact Yield.calls_mono (h f a) m

/-- Precomposing the arguments of a coroutine with `g` (to adapt argument tuples). -/
def comapCo (c : StepCo α n n') (g : β → α) : StepCo β n n' where
  σ := c.σ
  start b := c.start (g b)
  resume := c.resume

/-- A coroutine with precomposed arguments computes the precomposed step. -/
theorem computes_comapCo {c : StepCo α n n'} {step : (Req n n' → Ans n n') → α → Ans n n'}
    {N : α → ℕ} (h : c.Computes step N) (g : β → α) :
    (comapCo c g).Computes (fun f b => step f (g b)) (fun b => N (g b)) :=
  fun f b => h f (g b)

/-- A coroutine with precomposed arguments issues the same requests. -/
theorem callsOf_comapCo (c : StepCo α n n') (g : β → α) (f : Req n n' → Ans n n') (N : α → ℕ)
    (b : β) : (comapCo c g).callsOf f (fun b => N (g b)) b = c.callsOf f N (g b) :=
  rfl

/-- Iterating in two stages. -/
theorem iterate_add_eq {γ : Type*} {f : γ → γ} {x y z : γ} {a b : ℕ} (h₁ : f^[a] x = y)
    (h₂ : f^[b] y = z) : f^[a + b] x = z := by
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

end Helpers

/-! ### Argument tuples -/

/-- The arguments `(B, B')` of a lattice request. -/
abbrev LatticeArgs (n n' : ℕ) : Type := List (Vec n) × List (Vec n')

/-- The arguments `(D, X, ρ, X', ρ')` of a shell request. -/
abbrev ShellArgs (n n' : ℕ) : Type := ℕ × List (Vec n) × ℚ × List (Vec n') × ℚ

/-- The arguments `(X, X', W, W')` of Step 3. -/
abbrev Step3Args (n n' : ℕ) : Type := List (Vec n) × List (Vec n') × List (Vec n) × List (Vec n')

/-- The arguments `(D, X, X', W, W')` of Step 4 (block, configurations, cut bases). -/
abbrev Step4Args (n n' : ℕ) : Type :=
  ℕ × List (Vec n) × List (Vec n') × List (Vec n) × List (Vec n')

/-- The arguments `(D, X, X', ρ, ρ')` of Step 5 (block, configurations, squared radii). -/
abbrev Step5Args (n n' : ℕ) : Type := ℕ × List (Vec n) × List (Vec n') × ℚ × ℚ

/-- **Step 4 as `shellStepF` runs it**, as a function of the request answers `f`: `step4F` with
the finite solver `centeredSolverF (shellOfAnswer f) G G' D` and the lattice solver
`latticeOfAnswer f`, on the arguments `(D, X, X', W, W')`. -/
abbrev step4Spec (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (f : Req n n' → Ans n n') (a : Step4Args n n') : Ans n n' :=
  step4F BS PF MO HO (centeredSolverF (shellOfAnswer f) G G' a.1) (latticeOfAnswer f) G G' a.2.1
    a.2.2.1 a.2.2.2.1 a.2.2.2.2

/-- **Step 5 as `shellStepF` runs it**, as a function of the request answers `f`: `step5F` with
the finite solver `centeredSolverF (shellOfAnswer f) G G' D` and the lattice solver
`latticeOfAnswer f`, on the arguments `(D, X, X', ρ, ρ')`. -/
abbrev step5Spec (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (f : Req n n' → Ans n n')
    (a : Step5Args n n') : Ans n n' :=
  step5F PF MO HO (centeredSolverF (shellOfAnswer f) G G' a.1) (latticeOfAnswer f) G G' a.2.1
    a.2.2.1 a.2.2.2.1 a.2.2.2.2

end Machine

/-! ### The lattice step as a coroutine -/

/-- **A suspended lattice step** (Algorithm 1.1): the chain waits for the answer `Cᵢ` to its
shell request at level `i`. -/
structure LatticeCoState (n n' : ℕ) where
  /-- The rank `D = |B|` of the lattice call (the block of its shell requests). -/
  D : ℕ
  /-- The chain fuel left after level `i`. -/
  fuel : ℕ
  /-- The basis of `Kᵢ,₀`. -/
  B : List (Vec n)
  /-- The basis of `Kᵢ,₁`. -/
  B' : List (Vec n')
  /-- The finished levels `(Cⱼ, Kⱼ,₀, Kⱼ,₁)`, `j < i`, the last one first. -/
  acc : List (CosetF n n' × List (Vec n) × List (Vec n'))

section LatticeCo

variable (PF : PointFilter) (HO : HermiteOracle) (VO : VoronoiOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **The backward pass** (Algorithm 1.1, lines 15–19): lift the answer `r` of the deeper levels
through the finished levels `acc` (the last one first) with `liftF`. -/
def latticeCoUnwind (acc : List (CosetF n n' × List (Vec n) × List (Vec n')))
    (r : Option (CosetF n n')) : Option (CosetF n n') :=
  acc.foldl (fun r e => liftF PF VO G G' (some e.1) r e.2.1 e.2.2) r

/-- **The forward pass from one level** (Algorithm 1.1, lines 4–14), with chain fuel `k`, bases
`B`, `B'` and finished levels `acc`: at the end of the chain (no fuel, or both bases empty) run
the backward pass from `T_t = {id₀}`; reject when exactly one basis is empty or the signatures
differ; otherwise issue the shell request `Shell_D(X, X')` on the shells with their squared
minima and suspend. -/
def latticeCoAdvance (D : ℕ) (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) :
    ℕ → List (Vec n) → List (Vec n') → Yield (LatticeCoState n n') n n'
  | 0, _, _ => .done (latticeCoUnwind PF VO G G' acc (some (zeroRankCosetF n n')))
  | _ + 1, [], [] => .done (latticeCoUnwind PF VO G G' acc (some (zeroRankCosetF n n')))
  | _ + 1, [], _ :: _ => .done none
  | _ + 1, _ :: _, [] => .done none
  | k + 1, x :: xs, y :: ys =>
    if sigF HO VO G (x :: xs) = sigF HO VO G' (y :: ys) then
      .call (.shell D (shellOf VO G (x :: xs)) (sqMinF VO G (x :: xs)) (shellOf VO G' (y :: ys))
        (sqMinF VO G' (y :: ys))) ⟨D, k, x :: xs, y :: ys, acc⟩
    else .done none

/-- **Resuming a suspended lattice step** with the answer to its shell request: reject on `none`
(line 11); otherwise record the level and continue with the projected bases (line 13). -/
def latticeCoResume (s : LatticeCoState n n') : Ans n n' → Yield (LatticeCoState n n') n n'
  | none => .done none
  | some C => latticeCoAdvance PF HO VO G G' s.D ((C, s.B, s.B') :: s.acc) s.fuel
      (quotientF HO VO G s.B) (quotientF HO VO G' s.B')

/-- **Starting a lattice step** on `(B, B')`: the rank test (line 1), then the forward pass with
block and chain fuel `|B|`. -/
def latticeCoStart (B : List (Vec n)) (B' : List (Vec n')) : Yield (LatticeCoState n n') n n' :=
  if B.length = B'.length then latticeCoAdvance PF HO VO G G' B.length [] B.length B B'
  else .done none

/-- **The lattice step `latticeStepF` (Algorithm 1.1) as a coroutine**, with first-order state
`LatticeCoState`. -/
def latticeCo : StepCo (Machine.LatticeArgs n n') n n' where
  σ := LatticeCoState n n'
  start a := latticeCoStart PF HO VO G G' a.1 a.2
  resume := latticeCoResume PF HO VO G G'

/-- The shell request of a lattice call of rank `D`, from an entry `((X, q), (X', q'))` of
`latticeStepCallsF`. -/
def latticeShellReq (D : ℕ) (e : (List (Vec n) × ℚ) × (List (Vec n') × ℚ)) : Req n n' :=
  .shell D e.1.1 e.1.2 e.2.1 e.2.2

/-- The backward pass over no level. -/
@[simp]
theorem latticeCoUnwind_nil (r : Option (CosetF n n')) : latticeCoUnwind PF VO G G' [] r = r :=
  rfl

/-- The backward pass, one level. -/
theorem latticeCoUnwind_cons (e : CosetF n n' × List (Vec n) × List (Vec n'))
    (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) (r : Option (CosetF n n')) :
    latticeCoUnwind PF VO G G' (e :: acc) r =
      latticeCoUnwind PF VO G G' acc (liftF PF VO G G' (some e.1) r e.2.1 e.2.2) :=
  rfl

/-- A rejection propagates through the backward pass. -/
@[simp]
theorem latticeCoUnwind_none (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) :
    latticeCoUnwind PF VO G G' acc none = none := by
  induction acc with
  | nil => rfl
  | cons e acc ih => rw [latticeCoUnwind_cons, liftF_none_right, ih]

/-- At a level with two nonempty bases and equal signatures, the forward pass issues the shell
request on the two shells and their squared minima (Algorithm 1.1, line 9). -/
theorem latticeCoAdvance_succ_of_sigF_eq (D k : ℕ)
    (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) (x : Vec n) (xs : List (Vec n))
    (y : Vec n') (ys : List (Vec n')) (hsig : sigF HO VO G (x :: xs) = sigF HO VO G' (y :: ys)) :
    latticeCoAdvance PF HO VO G G' D acc (k + 1) (x :: xs) (y :: ys) =
      .call (.shell D (shellOf VO G (x :: xs)) (sqMinF VO G (x :: xs)) (shellOf VO G' (y :: ys))
        (sqMinF VO G' (y :: ys))) ⟨D, k, x :: xs, y :: ys, acc⟩ := by
  simp only [latticeCoAdvance, ite_eq_left hsig]

/-- At a level with unequal signatures, the forward pass rejects (Algorithm 1.1, line 8). -/
theorem latticeCoAdvance_succ_of_sigF_ne (D k : ℕ)
    (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) (x : Vec n) (xs : List (Vec n))
    (y : Vec n') (ys : List (Vec n')) (hsig : ¬sigF HO VO G (x :: xs) = sigF HO VO G' (y :: ys)) :
    latticeCoAdvance PF HO VO G G' D acc (k + 1) (x :: xs) (y :: ys) = .done none := by
  simp only [latticeCoAdvance, ite_eq_right hsig]

/-- **The forward pass computes the chain**: run from a level with chain fuel `k`, the coroutine
returns the backward pass over the finished levels applied to `latticeChainF` at that level,
within `k` requests. -/
theorem run_latticeCoAdvance (f : Req n n' → Ans n n') (D k : ℕ)
    (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) (B : List (Vec n))
    (B' : List (Vec n')) :
    Yield.run (latticeCoResume PF HO VO G G') f k (latticeCoAdvance PF HO VO G G' D acc k B B') =
      some (latticeCoUnwind PF VO G G' acc
        (latticeChainF PF HO VO (shellOfAnswer f) G G' D k B B')) := by
  induction k generalizing acc B B' with
  | zero => rfl
  | succ k ih =>
    rcases B with _ | ⟨x, xs⟩ <;> rcases B' with _ | ⟨y, ys⟩
    · rfl
    · exact congrArg some (latticeCoUnwind_none PF VO G G' acc).symm
    · exact congrArg some (latticeCoUnwind_none PF VO G G' acc).symm
    · by_cases hsig : sigF HO VO G (x :: xs) = sigF HO VO G' (y :: ys)
      · have hC : latticeChainF PF HO VO (shellOfAnswer f) G G' D (k + 1) (x :: xs) (y :: ys) =
            (f (.shell D (shellOf VO G (x :: xs)) (sqMinF VO G (x :: xs))
              (shellOf VO G' (y :: ys)) (sqMinF VO G' (y :: ys)))).bind fun C =>
                liftF PF VO G G' (some C)
                  (latticeChainF PF HO VO (shellOfAnswer f) G G' D k (quotientF HO VO G (x :: xs))
                    (quotientF HO VO G' (y :: ys))) (x :: xs) (y :: ys) := by
          rw [latticeChainF, ite_eq_left hsig]
          rfl
        rw [latticeCoAdvance_succ_of_sigF_eq PF HO VO G G' D k acc x xs y ys hsig, hC,
          Yield.run_succ_call]
        cases f (.shell D (shellOf VO G (x :: xs)) (sqMinF VO G (x :: xs))
            (shellOf VO G' (y :: ys)) (sqMinF VO G' (y :: ys))) with
        | none =>
          refine (Yield.run_done k none).trans ?_
          exact congrArg some (latticeCoUnwind_none PF VO G G' acc).symm
        | some C =>
          exact ih ((C, x :: xs, y :: ys) :: acc) (quotientF HO VO G (x :: xs))
            (quotientF HO VO G' (y :: ys))
      · have hC : latticeChainF PF HO VO (shellOfAnswer f) G G' D (k + 1) (x :: xs) (y :: ys) =
            none := by
          rw [latticeChainF, ite_eq_right hsig]
        rw [latticeCoAdvance_succ_of_sigF_ne PF HO VO G G' D k acc x xs y ys hsig, hC,
          Yield.run_done, latticeCoUnwind_none]

/-- **The requests of the forward pass** are the finite calls `latticeChainCallsF` of the chain, as
shell requests with block `D`, in order. -/
theorem calls_latticeCoAdvance (f : Req n n' → Ans n n') (D k : ℕ)
    (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) (B : List (Vec n))
    (B' : List (Vec n')) :
    Yield.calls (latticeCoResume PF HO VO G G') f k (latticeCoAdvance PF HO VO G G' D acc k B B') =
      (latticeChainCallsF HO VO (shellOfAnswer f) G G' D k B B').map (latticeShellReq D) := by
  induction k generalizing acc B B' with
  | zero => rfl
  | succ k ih =>
    rcases B with _ | ⟨x, xs⟩ <;> rcases B' with _ | ⟨y, ys⟩
    · rfl
    · rfl
    · rfl
    · by_cases hsig : sigF HO VO G (x :: xs) = sigF HO VO G' (y :: ys)
      · have hC : latticeChainCallsF HO VO (shellOfAnswer f) G G' D (k + 1) (x :: xs) (y :: ys) =
            ((shellOf VO G (x :: xs), sqMinF VO G (x :: xs)),
                (shellOf VO G' (y :: ys), sqMinF VO G' (y :: ys))) ::
              if (f (.shell D (shellOf VO G (x :: xs)) (sqMinF VO G (x :: xs))
                  (shellOf VO G' (y :: ys)) (sqMinF VO G' (y :: ys)))).isSome then
                latticeChainCallsF HO VO (shellOfAnswer f) G G' D k (quotientF HO VO G (x :: xs))
                  (quotientF HO VO G' (y :: ys))
              else [] := by
          rw [latticeChainCallsF, ite_eq_left hsig]
          rfl
        rw [latticeCoAdvance_succ_of_sigF_eq PF HO VO G G' D k acc x xs y ys hsig, hC,
          Yield.calls_succ_call, List.map_cons]
        refine congrArg (List.cons _) ?_
        cases f (.shell D (shellOf VO G (x :: xs)) (sqMinF VO G (x :: xs))
            (shellOf VO G' (y :: ys)) (sqMinF VO G' (y :: ys))) with
        | none => exact Yield.calls_done k none
        | some C =>
          exact ih ((C, x :: xs, y :: ys) :: acc) (quotientF HO VO G (x :: xs))
            (quotientF HO VO G' (y :: ys))
      · have hC : latticeChainCallsF HO VO (shellOfAnswer f) G G' D (k + 1) (x :: xs) (y :: ys) =
            [] := by
          rw [latticeChainCallsF, ite_eq_right hsig]
        rw [latticeCoAdvance_succ_of_sigF_ne PF HO VO G G' D k acc x xs y ys hsig, hC,
          Yield.calls_done, List.map_nil]

/-- **The lattice coroutine computes the lattice step**: for every way `f` of answering requests,
`latticeCo` started on `(B, B')` returns `latticeStepF PF HO VO (shellOfAnswer f) G G' B B'`
within `|B|` requests. -/
theorem latticeCo_computes :
    (latticeCo PF HO VO G G').Computes
      (fun f a => latticeStepF PF HO VO (shellOfAnswer f) G G' a.1 a.2) (fun a => a.1.length) := by
  rintro f ⟨B, B'⟩
  show Yield.run (latticeCoResume PF HO VO G G') f B.length (latticeCoStart PF HO VO G G' B B') =
    some (latticeStepF PF HO VO (shellOfAnswer f) G G' B B')
  by_cases h : B.length = B'.length
  · rw [latticeCoStart, ite_eq_left h, latticeStepF, ite_eq_left h, run_latticeCoAdvance,
      latticeCoUnwind_nil]
  · rw [latticeCoStart, ite_eq_right h, latticeStepF, ite_eq_right h, Yield.run_done]

/-- **The requests of the lattice coroutine** are the executed finite calls `latticeStepCallsF`,
as shell requests with block `|B|`, in order. -/
theorem latticeCo_callsOf (f : Req n n' → Ans n n') (B : List (Vec n)) (B' : List (Vec n')) :
    (latticeCo PF HO VO G G').callsOf f (fun a => a.1.length) (B, B') =
      (latticeStepCallsF HO VO (shellOfAnswer f) G G' B B').map (latticeShellReq B.length) := by
  show Yield.calls (latticeCoResume PF HO VO G G') f B.length (latticeCoStart PF HO VO G G' B B') =
    _
  by_cases h : B.length = B'.length
  · rw [latticeCoStart, ite_eq_left h, latticeStepCallsF, ite_eq_left h, calls_latticeCoAdvance]
  · rw [latticeCoStart, ite_eq_right h, latticeStepCallsF, ite_eq_right h, Yield.calls_done,
      List.map_nil]

end LatticeCo

/-! ### Step 3 as a coroutine -/

/-- **A suspended Step 3** (Eq. (13)): waiting for the first lattice call `L(K₁, K₁')` (with the
configurations `X`, `X'` and the cut bases `W`, `W'`), or for the second one `L(K₂, K₂')` (with
the first answer `C₁`). -/
inductive Step3CoState (n n' : ℕ) where
  /-- Waiting for `L(K₁, K₁')`. -/
  | first (X : List (Vec n)) (X' : List (Vec n')) (W : List (Vec n)) (W' : List (Vec n'))
  /-- Waiting for `L(K₂, K₂')`, after `L(K₁, K₁') = C₁`. -/
  | second (C₁ : CosetF n n') (X : List (Vec n)) (X' : List (Vec n'))

section Step3Co

variable (PF : PointFilter) (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
  (G' : Matrix (Fin n') (Fin n') ℚ)

/-- The end of Step 3 after both lattice calls succeeded: the point filter on the orthogonal
product with the singleton records of `X`, `X'`, then rebasing to `spanBasis HO X`. -/
def step3CoFinish (C₁ C₂ : CosetF n n') (X : List (Vec n)) (X' : List (Vec n')) :
    Option (CosetF n n') :=
  (PF.run G G' (C₁.prod C₂) (X.map fun x => (0, [x])) (X'.map fun x => (0, [x]))).bind
    fun p => ((C₁.prod C₂).withRep p.1 p.2).rebaseList (spanBasis HO X)

/-- Starting Step 3: request the lattice call on the sections `K₁ = ℤX ∩ ⟨W⟩`, `K₁'`. -/
def step3CoStart (X : List (Vec n)) (X' : List (Vec n')) (W : List (Vec n)) (W' : List (Vec n')) :
    Yield (Step3CoState n n') n n' :=
  .call (.lattice (sectionBasis HO G (spanBasis HO X) W) (sectionBasis HO G' (spanBasis HO X') W'))
    (.first X X' W W')

/-- Resuming Step 3: after a nonempty first answer, request the lattice call on the projections
`K₂ = π_{⟨W⟩⊥} ℤX`, `K₂'`; after a nonempty second answer, finish; any `none` gives `none`. -/
def step3CoResume : Step3CoState n n' → Ans n n' → Yield (Step3CoState n n') n n'
  | .first _ _ _ _, none => .done none
  | .first X X' W W', some C₁ =>
    .call (.lattice (projBasis HO G (spanBasis HO X) W) (projBasis HO G' (spanBasis HO X') W'))
      (.second C₁ X X')
  | .second _ _ _, none => .done none
  | .second C₁ X X', some C₂ => .done (step3CoFinish PF HO G G' C₁ C₂ X X')

/-- **Step 3 (`step3F`) as a coroutine**, on the arguments `(X, X', W, W')`, with first-order
state `Step3CoState`. -/
def step3Co : StepCo (Machine.Step3Args n n') n n' where
  σ := Step3CoState n n'
  start a := step3CoStart HO G G' a.1 a.2.1 a.2.2.1 a.2.2.2
  resume := step3CoResume PF HO G G'

/-- **The Step 3 coroutine computes Step 3**: for every way `f` of answering requests, it returns
`step3F PF HO (latticeOfAnswer f) G G' X X' W W'` within two requests. -/
theorem step3Co_computes :
    (step3Co PF HO G G').Computes
      (fun f a => step3F PF HO (latticeOfAnswer f) G G' a.1 a.2.1 a.2.2.1 a.2.2.2)
      (fun _ => 2) := by
  rintro f ⟨X, X', W, W'⟩
  show Yield.run (step3CoResume PF HO G G') f 2 (step3CoStart HO G G' X X' W W') =
    some (step3F PF HO (latticeOfAnswer f) G G' X X' W W')
  rw [step3CoStart, Yield.run_succ_call, step3F]
  simp only [latticeOfAnswer]
  cases f (.lattice (sectionBasis HO G (spanBasis HO X) W)
      (sectionBasis HO G' (spanBasis HO X') W')) with
  | none => rfl
  | some C₁ =>
    show Yield.run (step3CoResume PF HO G G') f 1
        (.call (.lattice (projBasis HO G (spanBasis HO X) W) (projBasis HO G' (spanBasis HO X') W'))
          (.second C₁ X X')) = _
    rw [Yield.run_succ_call]
    cases f (.lattice (projBasis HO G (spanBasis HO X) W)
        (projBasis HO G' (spanBasis HO X') W')) with
    | none => rfl
    | some C₂ => rfl

/-- **The requests of Step 3**: the lattice call on the sections, then, if its answer is
nonempty, the lattice call on the projections. -/
theorem step3Co_callsOf (f : Req n n' → Ans n n') (X : List (Vec n)) (X' : List (Vec n'))
    (W : List (Vec n)) (W' : List (Vec n')) :
    (step3Co PF HO G G').callsOf f (fun _ => 2) (X, X', W, W') =
      .lattice (sectionBasis HO G (spanBasis HO X) W) (sectionBasis HO G' (spanBasis HO X') W') ::
        if (f (.lattice (sectionBasis HO G (spanBasis HO X) W)
            (sectionBasis HO G' (spanBasis HO X') W'))).isSome then
          [.lattice (projBasis HO G (spanBasis HO X) W) (projBasis HO G' (spanBasis HO X') W')]
        else [] := by
  show Yield.calls (step3CoResume PF HO G G') f 2 (step3CoStart HO G G' X X' W W') = _
  rw [step3CoStart, Yield.calls_succ_call]
  refine congrArg (List.cons _) ?_
  cases f (.lattice (sectionBasis HO G (spanBasis HO X) W)
      (sectionBasis HO G' (spanBasis HO X') W')) with
  | none => rfl
  | some C₁ =>
    show Yield.calls (step3CoResume PF HO G G') f 1
        (.call (.lattice (projBasis HO G (spanBasis HO X) W) (projBasis HO G' (spanBasis HO X') W'))
          (.second C₁ X X')) = _
    rw [Yield.calls_succ_call]
    cases f (.lattice (projBasis HO G (spanBasis HO X) W)
        (projBasis HO G' (spanBasis HO X') W')) <;> rfl

end Step3Co

/-! ### One step of `Shell_D` as a coroutine -/

section ShellCo

variable (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle) (HO : HermiteOracle)
  (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle) (G : Matrix (Fin n) (Fin n) ℚ)
  (G' : Matrix (Fin n') (Fin n') ℚ) (c4 : StepCo (Machine.Step4Args n n') n n')
  (c5 : StepCo (Machine.Step5Args n n') n n')

/-- **Starting one step of `Shell_D(X, X')`**: Steps 1–2 (`branchF`), then an immediate answer
(rejection or base case of Step 1), or the start of Step 3, Step 4 (`c4`) or Step 5 (`c5`). -/
def shellCoStart (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ) :
    Yield (Step3CoState n n' ⊕ c4.σ ⊕ c5.σ) n n' :=
  match branchF SO HO D G G' X X' ρ ρ' with
  | .reject => .done none
  | .trivial => .done (baseCaseF GO HO G G' X X')
  | .gramGraph => .done (baseCaseF GO HO G G' X X')
  | .cut3 W W' => Machine.mapYield Sum.inl (step3CoStart HO G G' X X' W W')
  | .cut4 W W' => Machine.mapYield (fun s => Sum.inr (Sum.inl s)) (c4.start (D, X, X', W, W'))
  | .stars => Machine.mapYield (fun s => Sum.inr (Sum.inr s)) (c5.start (D, X, X', ρ, ρ'))

/-- Resuming one step of `Shell_D`: resume the suspended Step 3, 4 or 5. -/
def shellCoResume : Step3CoState n n' ⊕ c4.σ ⊕ c5.σ → Ans n n' →
    Yield (Step3CoState n n' ⊕ c4.σ ⊕ c5.σ) n n'
  | .inl s, a => Machine.mapYield Sum.inl (step3CoResume PF HO G G' s a)
  | .inr (.inl s), a => Machine.mapYield (fun s => Sum.inr (Sum.inl s)) (c4.resume s a)
  | .inr (.inr s), a => Machine.mapYield (fun s => Sum.inr (Sum.inr s)) (c5.resume s a)

/-- **One step `shellStepF` of `Shell_D` as a coroutine**, on the arguments `(D, X, ρ, X', ρ')`
of a shell request, with the coroutines `c4`, `c5` of Steps 4 and 5 as parameters and state type
`Step3CoState n n' ⊕ c4.σ ⊕ c5.σ`. -/
def shellCo : StepCo (Machine.ShellArgs n n') n n' where
  σ := Step3CoState n n' ⊕ c4.σ ⊕ c5.σ
  start a := shellCoStart HO GO SO G G' c4 c5 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
  resume := shellCoResume PF HO G G' c4 c5

/-- The request bound of one step of `Shell_D`, by branch: `0` for an immediate answer, `2` for
Step 3, `N4` and `N5` for Steps 4 and 5. -/
def shellCoBoundAt (N4 : Machine.Step4Args n n' → ℕ) (N5 : Machine.Step5Args n n' → ℕ) (D : ℕ)
    (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ) : ℕ :=
  match branchF SO HO D G G' X X' ρ ρ' with
  | .reject => 0
  | .trivial => 0
  | .gramGraph => 0
  | .cut3 _ _ => 2
  | .cut4 W W' => N4 (D, X, X', W, W')
  | .stars => N5 (D, X, X', ρ, ρ')

/-- The request bound of one step of `Shell_D` on the arguments `(D, X, ρ, X', ρ')`. -/
def shellCoBound (N4 : Machine.Step4Args n n' → ℕ) (N5 : Machine.Step5Args n n' → ℕ)
    (a : Machine.ShellArgs n n') : ℕ :=
  shellCoBoundAt HO SO G G' N4 N5 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

/-- Running the embedded Step 3. -/
theorem shellCo_run_inl (f : Req n n' → Ans n n') (k : ℕ) (y : Yield (Step3CoState n n') n n') :
    Yield.run (shellCoResume PF HO G G' c4 c5) f k (Machine.mapYield Sum.inl y) =
      Yield.run (step3CoResume PF HO G G') f k y :=
  Machine.run_mapYield (resume := step3CoResume PF HO G G')
    (resume' := shellCoResume PF HO G G' c4 c5) (g := Sum.inl) (fun _ _ => rfl) f k y

/-- Running the embedded Step 4. -/
theorem shellCo_run_inr_inl (f : Req n n' → Ans n n') (k : ℕ) (y : Yield c4.σ n n') :
    Yield.run (shellCoResume PF HO G G' c4 c5) f k
        (Machine.mapYield (fun s => Sum.inr (Sum.inl s)) y) = Yield.run c4.resume f k y :=
  Machine.run_mapYield (resume := c4.resume) (resume' := shellCoResume PF HO G G' c4 c5)
    (g := fun s => Sum.inr (Sum.inl s)) (fun _ _ => rfl) f k y

/-- Running the embedded Step 5. -/
theorem shellCo_run_inr_inr (f : Req n n' → Ans n n') (k : ℕ) (y : Yield c5.σ n n') :
    Yield.run (shellCoResume PF HO G G' c4 c5) f k
        (Machine.mapYield (fun s => Sum.inr (Sum.inr s)) y) = Yield.run c5.resume f k y :=
  Machine.run_mapYield (resume := c5.resume) (resume' := shellCoResume PF HO G G' c4 c5)
    (g := fun s => Sum.inr (Sum.inr s)) (fun _ _ => rfl) f k y

/-- The requests of the embedded Step 3. -/
theorem shellCo_calls_inl (f : Req n n' → Ans n n') (k : ℕ) (y : Yield (Step3CoState n n') n n') :
    Yield.calls (shellCoResume PF HO G G' c4 c5) f k (Machine.mapYield Sum.inl y) =
      Yield.calls (step3CoResume PF HO G G') f k y :=
  Machine.calls_mapYield (resume := step3CoResume PF HO G G')
    (resume' := shellCoResume PF HO G G' c4 c5) (g := Sum.inl) (fun _ _ => rfl) f k y

/-- The requests of the embedded Step 4. -/
theorem shellCo_calls_inr_inl (f : Req n n' → Ans n n') (k : ℕ) (y : Yield c4.σ n n') :
    Yield.calls (shellCoResume PF HO G G' c4 c5) f k
        (Machine.mapYield (fun s => Sum.inr (Sum.inl s)) y) = Yield.calls c4.resume f k y :=
  Machine.calls_mapYield (resume := c4.resume) (resume' := shellCoResume PF HO G G' c4 c5)
    (g := fun s => Sum.inr (Sum.inl s)) (fun _ _ => rfl) f k y

/-- The requests of the embedded Step 5. -/
theorem shellCo_calls_inr_inr (f : Req n n' → Ans n n') (k : ℕ) (y : Yield c5.σ n n') :
    Yield.calls (shellCoResume PF HO G G' c4 c5) f k
        (Machine.mapYield (fun s => Sum.inr (Sum.inr s)) y) = Yield.calls c5.resume f k y :=
  Machine.calls_mapYield (resume := c5.resume) (resume' := shellCoResume PF HO G G' c4 c5)
    (g := fun s => Sum.inr (Sum.inr s)) (fun _ _ => rfl) f k y

variable {c4 c5}

/-- **The shell coroutine computes one step of `Shell_D`**: if `c4` and `c5` compute Steps 4 and
5 exactly as `shellStepF` calls them (with `N4`, `N5` requests), then for every way `f` of
answering requests, `shellCo` started on `(D, X, ρ, X', ρ')` returns
`shellStepF SO PF BS MO HO GO (shellOfAnswer f) (latticeOfAnswer f) G G' D X ρ X' ρ'` within
`shellCoBound … N4 N5` requests. -/
theorem shellCo_computes {N4 : Machine.Step4Args n n' → ℕ} {N5 : Machine.Step5Args n n' → ℕ}
    (h4 : c4.Computes (Machine.step4Spec PF BS MO HO G G') N4)
    (h5 : c5.Computes (Machine.step5Spec PF MO HO G G') N5) :
    (shellCo PF HO GO SO G G' c4 c5).Computes
      (fun f a => shellStepF SO PF BS MO HO GO (shellOfAnswer f) (latticeOfAnswer f) G G' a.1
        a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
      (shellCoBound HO SO G G' N4 N5) := by
  rintro f ⟨D, X, ρ, X', ρ'⟩
  show Yield.run (shellCoResume PF HO G G' c4 c5) f (shellCoBoundAt HO SO G G' N4 N5 D X ρ X' ρ')
      (shellCoStart HO GO SO G G' c4 c5 D X ρ X' ρ') =
    some (shellStepF SO PF BS MO HO GO (shellOfAnswer f) (latticeOfAnswer f) G G' D X ρ X' ρ')
  rw [shellCoBoundAt, shellCoStart, shellStepF]
  cases branchF SO HO D G G' X X' ρ ρ' with
  | reject => exact Yield.run_done _ _
  | trivial => exact Yield.run_done _ _
  | gramGraph => exact Yield.run_done _ _
  | cut3 W W' =>
    exact (shellCo_run_inl PF HO G G' c4 c5 f 2 _).trans
      (step3Co_computes PF HO G G' f (X, X', W, W'))
  | cut4 W W' =>
    exact (shellCo_run_inr_inl PF HO G G' c4 c5 f _ _).trans (h4 f (D, X, X', W, W'))
  | stars =>
    exact (shellCo_run_inr_inr PF HO G G' c4 c5 f _ _).trans (h5 f (D, X, X', ρ, ρ'))

/-- **The requests of one step of `Shell_D`**, by branch: none for a rejection or a base case,
those of Step 3, Step 4 (`c4`) or Step 5 (`c5`) otherwise. -/
theorem shellCo_callsOf (f : Req n n' → Ans n n') (N4 : Machine.Step4Args n n' → ℕ)
    (N5 : Machine.Step5Args n n' → ℕ) (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n'))
    (ρ' : ℚ) :
    (shellCo PF HO GO SO G G' c4 c5).callsOf f (shellCoBound HO SO G G' N4 N5) (D, X, ρ, X', ρ') =
      match branchF SO HO D G G' X X' ρ ρ' with
      | .reject => []
      | .trivial => []
      | .gramGraph => []
      | .cut3 W W' => (step3Co PF HO G G').callsOf f (fun _ => 2) (X, X', W, W')
      | .cut4 W W' => c4.callsOf f N4 (D, X, X', W, W')
      | .stars => c5.callsOf f N5 (D, X, X', ρ, ρ') := by
  show Yield.calls (shellCoResume PF HO G G' c4 c5) f (shellCoBoundAt HO SO G G' N4 N5 D X ρ X' ρ')
      (shellCoStart HO GO SO G G' c4 c5 D X ρ X' ρ') = _
  rw [shellCoBoundAt, shellCoStart]
  cases branchF SO HO D G G' X X' ρ ρ' with
  | reject => exact Yield.calls_done _ _
  | trivial => exact Yield.calls_done _ _
  | gramGraph => exact Yield.calls_done _ _
  | cut3 W W' => exact shellCo_calls_inl PF HO G G' c4 c5 f 2 _
  | cut4 W W' => exact shellCo_calls_inr_inl PF HO G G' c4 c5 f _ _
  | stars => exact shellCo_calls_inr_inr PF HO G G' c4 c5 f _ _

end ShellCo

/-! ### One coroutine for all requests -/

namespace Machine

section Dispatch

variable (cl : StepCo (LatticeArgs n n') n n') (cs : StepCo (ShellArgs n n') n n')

/-- Starting a request: the lattice coroutine on a lattice request, the shell coroutine on a shell
request. -/
def dispatchStart : Req n n' → Yield (cl.σ ⊕ cs.σ) n n'
  | .lattice B B' => mapYield Sum.inl (cl.start (B, B'))
  | .shell D X ρ X' ρ' => mapYield Sum.inr (cs.start (D, X, ρ, X', ρ'))

/-- Resuming a suspended lattice or shell coroutine. -/
def dispatchResume : cl.σ ⊕ cs.σ → Ans n n' → Yield (cl.σ ⊕ cs.σ) n n'
  | .inl s, a => mapYield Sum.inl (cl.resume s a)
  | .inr s, a => mapYield Sum.inr (cs.resume s a)

/-- **The coroutine of a request**: `cl` on lattice requests, `cs` on shell requests, with state
type `cl.σ ⊕ cs.σ`. -/
def dispatchCo : StepCo (Req n n') n n' where
  σ := cl.σ ⊕ cs.σ
  start := dispatchStart cl cs
  resume := dispatchResume cl cs

/-- The request bound of `dispatchCo`. -/
def dispatchBound (NL : LatticeArgs n n' → ℕ) (NS : ShellArgs n n' → ℕ) : Req n n' → ℕ
  | .lattice B B' => NL (B, B')
  | .shell D X ρ X' ρ' => NS (D, X, ρ, X', ρ')

/-- The step computed by `dispatchCo`. -/
def dispatchStep (stepL : (Req n n' → Ans n n') → LatticeArgs n n' → Ans n n')
    (stepS : (Req n n' → Ans n n') → ShellArgs n n' → Ans n n') (f : Req n n' → Ans n n') :
    Req n n' → Ans n n'
  | .lattice B B' => stepL f (B, B')
  | .shell D X ρ X' ρ' => stepS f (D, X, ρ, X', ρ')

variable {cl cs}

/-- **The request coroutine computes the dispatched step.** -/
theorem dispatchCo_computes {stepL : (Req n n' → Ans n n') → LatticeArgs n n' → Ans n n'}
    {stepS : (Req n n' → Ans n n') → ShellArgs n n' → Ans n n'} {NL : LatticeArgs n n' → ℕ}
    {NS : ShellArgs n n' → ℕ} (hl : cl.Computes stepL NL) (hs : cs.Computes stepS NS) :
    (dispatchCo cl cs).Computes (dispatchStep stepL stepS) (dispatchBound NL NS) := by
  intro f r
  cases r with
  | lattice B B' =>
    exact (run_mapYield (resume := cl.resume) (resume' := dispatchResume cl cs) (g := Sum.inl)
      (fun _ _ => rfl) f _ _).trans (hl f (B, B'))
  | shell D X ρ X' ρ' =>
    exact (run_mapYield (resume := cs.resume) (resume' := dispatchResume cl cs) (g := Sum.inr)
      (fun _ _ => rfl) f _ _).trans (hs f (D, X, ρ, X', ρ'))

/-- The requests of a lattice request are those of `cl`. -/
theorem dispatchCo_callsOf_lattice (f : Req n n' → Ans n n') (NL : LatticeArgs n n' → ℕ)
    (NS : ShellArgs n n' → ℕ) (B : List (Vec n)) (B' : List (Vec n')) :
    (dispatchCo cl cs).callsOf f (dispatchBound NL NS) (.lattice B B') =
      cl.callsOf f NL (B, B') :=
  calls_mapYield (resume := cl.resume) (resume' := dispatchResume cl cs) (g := Sum.inl)
    (fun _ _ => rfl) f _ _

/-- The requests of a shell request are those of `cs`. -/
theorem dispatchCo_callsOf_shell (f : Req n n' → Ans n n') (NL : LatticeArgs n n' → ℕ)
    (NS : ShellArgs n n' → ℕ) (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n'))
    (ρ' : ℚ) :
    (dispatchCo cl cs).callsOf f (dispatchBound NL NS) (.shell D X ρ X' ρ') =
      cs.callsOf f NS (D, X, ρ, X', ρ') :=
  calls_mapYield (resume := cs.resume) (resume' := dispatchResume cl cs) (g := Sum.inr)
    (fun _ _ => rfl) f _ _

end Dispatch

/-! ### The machine -/

/-- **The next event of the machine**: start the call of a request with a given fuel, or return
an answer to the frame on top of the stack. -/
inductive Event (n n' : ℕ) where
  /-- Start the call of the request `r` with fuel `fuel`. -/
  | request (fuel : ℕ) (r : Req n n')
  /-- Return the answer `a` to the frame on top of the stack (output it if the stack is empty). -/
  | answer (a : Ans n n')

/-- **A configuration of the machine**: the suspended frames `(fuel, state)`, the top first, and
the next event. All of it is first-order data when the states are. -/
structure Config (σ : Type) (n n' : ℕ) where
  /-- The suspended frames `(fuel, state)`, the top first. -/
  stack : List (ℕ × σ)
  /-- The next event. -/
  event : Event n n'

variable {σ : Type}

/-- The initial configuration: the request `r` with fuel `fuel`, and an empty stack. -/
def Config.init (fuel : ℕ) (r : Req n n') : Config σ n n' :=
  ⟨[], .request fuel r⟩

/-- The output of a configuration: the answer once the machine has halted (an answer to return
with an empty stack), `none` before. -/
def Config.output : Config σ n n' → Option (Ans n n')
  | ⟨[], .answer a⟩ => some a
  | _ => none

/-- After a transition `y` of a frame with fuel `k` above the stack `st`: on `call r s`, suspend
the frame as `(k, s)` and start `r` with fuel `k - 1`; on `done a`, return `a`. -/
def push (k : ℕ) (st : List (ℕ × σ)) : Yield σ n n' → Config σ n n'
  | .call r s => ⟨(k, s) :: st, .request (k - 1) r⟩
  | .done a => ⟨st, .answer a⟩

/-- A frame with fuel `k + 1` issuing a request is suspended, and the request gets fuel `k`. -/
@[simp]
theorem push_call (k : ℕ) (st : List (ℕ × σ)) (r : Req n n') (s : σ) :
    push (k + 1) st (.call r s) = ⟨(k + 1, s) :: st, .request k r⟩ := by
  simp [push]

/-- A finishing frame returns its answer to the stack below it. -/
@[simp]
theorem push_done (k : ℕ) (st : List (ℕ × σ)) (a : Ans n n') :
    push k st (.done a : Yield σ n n') = ⟨st, .answer a⟩ := rfl

end Machine

/-- **One step of the machine** for the request coroutine `c`:
* a request with fuel `0` is answered `none` (as `latticeF 0` and `shellF 0`);
* a request with fuel `k + 1` starts the coroutine; if it issues a request, its frame
  `(k + 1, state)` is pushed and the request is started with fuel `k`;
* an answer is returned to the frame on top of the stack, which is popped and resumed (and pushed
  back if it issues a further request);
* with an empty stack, an answer is the output, and the machine stays put. -/
def machineStep (c : StepCo (Req n n') n n') : Machine.Config c.σ n n' → Machine.Config c.σ n n'
  | ⟨st, .request 0 _⟩ => ⟨st, .answer none⟩
  | ⟨st, .request (k + 1) r⟩ => Machine.push (k + 1) st (c.start r)
  | ⟨[], .answer a⟩ => ⟨[], .answer a⟩
  | ⟨(k, s) :: st, .answer a⟩ => Machine.push k st (c.resume s a)

/-- **The machine run with `gas` steps** from the configuration `cfg`: its output then (`none` if
it has not halted). -/
def machineRun (c : StepCo (Req n n') n n') (gas : ℕ) (cfg : Machine.Config c.σ n n') :
    Option (Ans n n') :=
  ((machineStep c)^[gas] cfg).output

namespace Machine

/-! ### The simulation -/

section Simulation

variable (c : StepCo (Req n n') n n') (N : Req n n' → ℕ)
  (step : (Req n n' → Ans n n') → Req n n' → Ans n n')

/-- **The recursion tied by fuel**: `none` at fuel `0`; at fuel `k + 1`, the step `step` with the
requests answered by the recursion at fuel `k`. -/
def fuelRec : ℕ → Req n n' → Ans n n'
  | 0, _ => none
  | k + 1, r => step (fuelRec k) r

/-- With no fuel, the recursion answers `none`. -/
@[simp]
theorem fuelRec_zero (r : Req n n') : fuelRec step 0 r = none := rfl

/-- One unfolding of the recursion tied by fuel. -/
theorem fuelRec_succ (k : ℕ) (r : Req n n') : fuelRec step (k + 1) r = step (fuelRec step k) r :=
  rfl

/-- The requests issued by the executed call of `r` with fuel `k + 1` (answered at fuel `k`). -/
def execCalls (k : ℕ) (r : Req n n') : List (Req n n') :=
  c.callsOf (fuelRec step k) N r

/-- **The number of nodes of the executed call tree** of the request `r` with fuel `k`: one node
for the call, and the trees of its requests at fuel `k - 1` (a call with fuel `0` is a leaf). -/
def execNodes : ℕ → Req n n' → ℕ
  | 0, _ => 1
  | k + 1, r => 1 + ((execCalls c N step k r).map (execNodes k)).sum

/-- **The number of machine transitions** for the request `r` with fuel `k`: one to start the
call, and for each request it issues, the transitions of that request plus one to resume. In
total, one per executed call plus one per request (`execTransitions_add_one`). -/
def execTransitions : ℕ → Req n n' → ℕ
  | 0, _ => 1
  | k + 1, r => 1 + ((execCalls c N step k r).map fun r' => execTransitions k r' + 1).sum

/-- One unfolding of the node count: the call and the trees of its requests. -/
theorem execNodes_succ (k : ℕ) (r : Req n n') :
    execNodes c N step (k + 1) r =
      1 + ((c.callsOf (fuelRec step k) N r).map (execNodes c N step k)).sum := by
  rw [execNodes]
  rfl

/-- **Transitions and nodes**: the machine makes `2 · nodes − 1` transitions. -/
theorem execTransitions_add_one (k : ℕ) (r : Req n n') :
    execTransitions c N step k r + 1 = 2 * execNodes c N step k r := by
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
theorem iterate_push (k : ℕ)
    (ih : ∀ (r : Req n n') (st : List (ℕ × c.σ)),
      (machineStep c)^[execTransitions c N step k r] ⟨st, .request k r⟩ =
        ⟨st, .answer (fuelRec step k r)⟩)
    (st : List (ℕ × c.σ)) (m : ℕ) (y : Yield c.σ n n') (a : Ans n n')
    (h : Yield.run c.resume (fuelRec step k) m y = some a) :
    (machineStep c)^[((Yield.calls c.resume (fuelRec step k) m y).map
        fun r' => execTransitions c N step k r' + 1).sum] (push (k + 1) st y) =
      ⟨st, .answer a⟩ := by
  induction m generalizing y with
  | zero =>
    cases y with
    | done a' =>
      rw [Yield.run_done] at h
      cases h
      rfl
    | call r s => simp at h
  | succ m ihm =>
    cases y with
    | done a' =>
      rw [Yield.run_done] at h
      cases h
      rfl
    | call r s =>
      rw [Yield.run_succ_call] at h
      rw [Yield.calls_succ_call, List.map_cons, List.sum_cons, push_call]
      exact iterate_add_eq (iterate_add_eq (ih r ((k + 1, s) :: st)) rfl) (ihm _ h)

/-- **The simulation**: if `c` computes `step` (with request bound `N`), then from the request `r`
with fuel `k` above any stack `st`, after exactly `execTransitions c N step k r` transitions the
machine returns the answer `fuelRec step k r` to the same stack. -/
theorem iterate_request (hc : c.Computes step N) (k : ℕ) (r : Req n n')
    (st : List (ℕ × c.σ)) :
    (machineStep c)^[execTransitions c N step k r] ⟨st, .request k r⟩ =
      ⟨st, .answer (fuelRec step k r)⟩ := by
  induction k generalizing r st with
  | zero => rfl
  | succ k ih =>
    rw [execTransitions]
    exact iterate_add_eq rfl (iterate_push k ih st (N r) (c.start r) _ (hc (fuelRec step k) r))

/-- **The machine halts with the answer of the recursion**: from the initial configuration of the
request `r` with fuel `k`, every number of steps at least `execTransitions c N step k r` leads
to the halted configuration with the answer `fuelRec step k r`. -/
theorem iterate_init (hc : c.Computes step N) (k : ℕ) (r : Req n n') {gas : ℕ}
    (hgas : execTransitions c N step k r ≤ gas) :
    (machineStep c)^[gas] (Config.init k r) = ⟨[], .answer (fuelRec step k r)⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hgas
  exact iterate_add_eq (iterate_request hc k r []) (Function.iterate_fixed rfl m)

/-- **The machine computes the recursion** (transition count form). -/
theorem machineRun_eq_fuelRec (hc : c.Computes step N) (k : ℕ) (r : Req n n') {gas : ℕ}
    (hgas : execTransitions c N step k r ≤ gas) :
    machineRun c gas (Config.init k r) = some (fuelRec step k r) := by
  rw [machineRun, iterate_init hc k r hgas]
  rfl

/-- **The machine computes the recursion** (node count form): `2 ·` (number of nodes of the
executed call tree) steps suffice. -/
theorem machineRun_eq_fuelRec_of_nodes (hc : c.Computes step N) (k : ℕ) (r : Req n n')
    {gas : ℕ} (hgas : 2 * execNodes c N step k r ≤ gas) :
    machineRun c gas (Config.init k r) = some (fuelRec step k r) :=
  machineRun_eq_fuelRec hc k r (by have := execTransitions_add_one c N step k r; omega)

end Simulation

end Machine

/-! ### The machine for Algorithm 1.1 and `Shell_D` -/

section Instance

variable (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle) (HO : HermiteOracle)
  (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
  (c4 : StepCo (Machine.Step4Args n n') n n') (c5 : StepCo (Machine.Step5Args n n') n n')
  (N4 : Machine.Step4Args n n' → ℕ) (N5 : Machine.Step5Args n n' → ℕ)

/-- **The coroutine of the recursion**: `latticeCo` on lattice requests and `shellCo` on shell
requests; its state type is `LatticeCoState n n' ⊕ (Step3CoState n n' ⊕ c4.σ ⊕ c5.σ)`. -/
def machineCo : StepCo (Req n n') n n' :=
  Machine.dispatchCo (latticeCo PF HO VO G G') (shellCo PF HO GO SO G G' c4 c5)

/-- The request bound of `machineCo`: `|B|` for a lattice request, `shellCoBound` for a shell
request. -/
def machineBound : Req n n' → ℕ :=
  Machine.dispatchBound (fun a => a.1.length) (shellCoBound HO SO G G' N4 N5)

/-- **One step of the recursion** as a function of the request answers `f`: `latticeStepF` on a
lattice request and `shellStepF` on a shell request, with the requests answered by `f`. -/
def machineSpec : (Req n n' → Ans n n') → Req n n' → Ans n n' :=
  Machine.dispatchStep (fun f a => latticeStepF PF HO VO (shellOfAnswer f) G G' a.1 a.2)
    (fun f a => shellStepF SO PF BS MO HO GO (shellOfAnswer f) (latticeOfAnswer f) G G' a.1 a.2.1
      a.2.2.1 a.2.2.2.1 a.2.2.2.2)

/-- **The fuel recursion of `machineSpec` is `latticeF`/`shellF`**: at every fuel `k`, answering
requests by the recursion tied by fuel is answering them with `latticeF … k` and `shellF … k`. -/
theorem fuelRec_machineSpec (k : ℕ) :
    Machine.fuelRec (machineSpec PF BS MO HO VO GO SO G G') k =
      Req.answer (latticeF PF BS MO HO VO GO SO G G' k) (shellF PF BS MO HO VO GO SO G G' k) := by
  induction k with
  | zero => funext r; cases r <;> rfl
  | succ k ih =>
    funext r
    rw [Machine.fuelRec_succ, ih]
    cases r <;> rfl

/-- **The number of nodes of the executed call tree** of the request `r` with fuel `fuel`, for the
recursion of `latticeF`/`shellF` (calls with fuel `0` are leaves). -/
def machineNodes (fuel : ℕ) (r : Req n n') : ℕ :=
  Machine.execNodes (machineCo PF HO VO GO SO G G' c4 c5) (machineBound HO SO G G' N4 N5)
    (machineSpec PF BS MO HO VO GO SO G G') fuel r

/-- **The number of machine transitions** for the request `r` with fuel `fuel`: one per executed
call plus one per request issued. -/
def machineTransitions (fuel : ℕ) (r : Req n n') : ℕ :=
  Machine.execTransitions (machineCo PF HO VO GO SO G G' c4 c5) (machineBound HO SO G G' N4 N5)
    (machineSpec PF BS MO HO VO GO SO G G') fuel r

/-- The machine makes `2 · nodes − 1` transitions. -/
theorem machineTransitions_add_one (fuel : ℕ) (r : Req n n') :
    machineTransitions PF BS MO HO VO GO SO G G' c4 c5 N4 N5 fuel r + 1 =
      2 * machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 fuel r :=
  Machine.execTransitions_add_one _ _ _ fuel r

/-- A call with fuel `0` is a leaf. -/
@[simp]
theorem machineNodes_zero (r : Req n n') :
    machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 0 r = 1 :=
  rfl

/-- **The children of a lattice call** with fuel `k + 1` are its executed finite calls
`latticeStepCallsF` (with the finite solver `shellF … k`), as shell requests with block `|B|`. -/
theorem machineNodes_succ_lattice (k : ℕ) (B : List (Vec n)) (B' : List (Vec n')) :
    machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 (k + 1) (.lattice B B') =
      1 + ((latticeStepCallsF HO VO (shellF PF BS MO HO VO GO SO G G' k) G G' B B').map
        fun e => machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 k
          (latticeShellReq B.length e)).sum := by
  rw [machineNodes, Machine.execNodes_succ, fuelRec_machineSpec, machineCo, machineBound,
    Machine.dispatchCo_callsOf_lattice, latticeCo_callsOf, List.map_map]
  rfl

/-- **The children of a shell call** with fuel `k + 1` are the requests of `shellCo` answered at
fuel `k` (by branch: `shellCo_callsOf`). -/
theorem machineNodes_succ_shell (k D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n'))
    (ρ' : ℚ) :
    machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 (k + 1) (.shell D X ρ X' ρ') =
      1 + (((shellCo PF HO GO SO G G' c4 c5).callsOf
          (Req.answer (latticeF PF BS MO HO VO GO SO G G' k) (shellF PF BS MO HO VO GO SO G G' k))
          (shellCoBound HO SO G G' N4 N5) (D, X, ρ, X', ρ')).map
        (machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 k)).sum := by
  rw [machineNodes, Machine.execNodes_succ, fuelRec_machineSpec, machineCo, machineBound,
    Machine.dispatchCo_callsOf_shell]
  rfl

/-- A shell call with fuel `k + 1` that rejects (Steps 1–2) or ends in a base case of Step 1 is a
leaf of the executed call tree. -/
theorem machineNodes_succ_shell_of_leaf (k D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n'))
    (ρ' : ℚ)
    (h : branchF SO HO D G G' X X' ρ ρ' = .reject ∨ branchF SO HO D G G' X X' ρ ρ' = .trivial ∨
      branchF SO HO D G G' X X' ρ ρ' = .gramGraph) :
    machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 (k + 1) (.shell D X ρ X' ρ') = 1 := by
  rcases h with h | h | h <;> simp only [machineNodes_succ_shell, shellCo_callsOf, h, List.map_nil,
    List.sum_nil, Nat.add_zero]

/-- **The children of a Step 3 call** with fuel `k + 1`: the lattice call on the sections
`K₁ = ℤX ∩ ⟨W⟩`, `K₁'` and, if `latticeF … k` answers it with a nonempty coset, the lattice call
on the projections `K₂ = π_{⟨W⟩⊥} ℤX`, `K₂'`. -/
theorem machineNodes_succ_shell_of_cut3 (k D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n'))
    (ρ' : ℚ) {W : List (Vec n)} {W' : List (Vec n')}
    (h : branchF SO HO D G G' X X' ρ ρ' = .cut3 W W') :
    machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 (k + 1) (.shell D X ρ X' ρ') =
      1 + machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 k
          (.lattice (sectionBasis HO G (spanBasis HO X) W)
            (sectionBasis HO G' (spanBasis HO X') W')) +
        if (latticeF PF BS MO HO VO GO SO G G' k (sectionBasis HO G (spanBasis HO X) W)
            (sectionBasis HO G' (spanBasis HO X') W')).isSome then
          machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 k
            (.lattice (projBasis HO G (spanBasis HO X) W) (projBasis HO G' (spanBasis HO X') W'))
        else 0 := by
  rw [machineNodes_succ_shell, shellCo_callsOf, h]
  show 1 + (List.map _ ((step3Co PF HO G G').callsOf _ (fun _ => 2) (X, X', W, W'))).sum = _
  rw [step3Co_callsOf, Req.answer_lattice, List.map_cons, List.sum_cons]
  split_ifs <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega

/-- **The children of a Step 4 call** with fuel `k + 1` are the requests of `c4` answered at fuel
`k`. -/
theorem machineNodes_succ_shell_of_cut4 (k D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n'))
    (ρ' : ℚ) {W : List (Vec n)} {W' : List (Vec n')}
    (h : branchF SO HO D G G' X X' ρ ρ' = .cut4 W W') :
    machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 (k + 1) (.shell D X ρ X' ρ') =
      1 + ((c4.callsOf
          (Req.answer (latticeF PF BS MO HO VO GO SO G G' k) (shellF PF BS MO HO VO GO SO G G' k))
          N4 (D, X, X', W, W')).map
        (machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 k)).sum := by
  simp only [machineNodes_succ_shell, shellCo_callsOf, h]

/-- **The children of a Step 5 call** with fuel `k + 1` are the requests of `c5` answered at fuel
`k`. -/
theorem machineNodes_succ_shell_of_stars (k D : ℕ) (X : List (Vec n)) (ρ : ℚ)
    (X' : List (Vec n')) (ρ' : ℚ) (h : branchF SO HO D G G' X X' ρ ρ' = .stars) :
    machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 (k + 1) (.shell D X ρ X' ρ') =
      1 + ((c5.callsOf
          (Req.answer (latticeF PF BS MO HO VO GO SO G G' k) (shellF PF BS MO HO VO GO SO G G' k))
          N5 (D, X, X', ρ, ρ')).map
        (machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 k)).sum := by
  simp only [machineNodes_succ_shell, shellCo_callsOf, h]

variable {c4 c5 N4 N5}

/-- **The request coroutine computes one step of the recursion**, given the `Computes` facts for
the Step 4 and Step 5 coroutines. -/
theorem machineCo_computes (h4 : c4.Computes (Machine.step4Spec PF BS MO HO G G') N4)
    (h5 : c5.Computes (Machine.step5Spec PF MO HO G G') N5) :
    (machineCo PF HO VO GO SO G G' c4 c5).Computes (machineSpec PF BS MO HO VO GO SO G G')
      (machineBound HO SO G G' N4 N5) :=
  Machine.dispatchCo_computes (latticeCo_computes PF HO VO G G')
    (shellCo_computes PF BS MO HO GO SO G G' h4 h5)

/-- **The machine simulates the lattice call** (exact count): from the lattice request `(B, B')`
with fuel `fuel`, after at least `machineTransitions` steps the machine has halted with the answer
`latticeF … fuel B B'`. -/
theorem iterate_machineStep_latticeF (h4 : c4.Computes (Machine.step4Spec PF BS MO HO G G') N4)
    (h5 : c5.Computes (Machine.step5Spec PF MO HO G G') N5) (fuel : ℕ) (B : List (Vec n))
    (B' : List (Vec n')) {gas : ℕ}
    (hgas : machineTransitions PF BS MO HO VO GO SO G G' c4 c5 N4 N5 fuel (.lattice B B') ≤ gas) :
    (machineStep (machineCo PF HO VO GO SO G G' c4 c5))^[gas]
        (Machine.Config.init fuel (.lattice B B')) =
      ⟨[], .answer (latticeF PF BS MO HO VO GO SO G G' fuel B B')⟩ := by
  have h := Machine.iterate_init (machineCo_computes PF BS MO HO VO GO SO G G' h4 h5) fuel
    (.lattice B B') hgas
  rw [fuelRec_machineSpec] at h
  exact h

/-- **The machine simulates the finite call** (exact count): from the shell request
`(D, X, ρ, X', ρ')` with fuel `fuel`, after at least `machineTransitions` steps the machine has
halted with the answer `shellF … fuel D X ρ X' ρ'`. -/
theorem iterate_machineStep_shellF (h4 : c4.Computes (Machine.step4Spec PF BS MO HO G G') N4)
    (h5 : c5.Computes (Machine.step5Spec PF MO HO G G') N5) (fuel D : ℕ) (X : List (Vec n))
    (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ) {gas : ℕ}
    (hgas : machineTransitions PF BS MO HO VO GO SO G G' c4 c5 N4 N5 fuel
      (.shell D X ρ X' ρ') ≤ gas) :
    (machineStep (machineCo PF HO VO GO SO G G' c4 c5))^[gas]
        (Machine.Config.init fuel (.shell D X ρ X' ρ')) =
      ⟨[], .answer (shellF PF BS MO HO VO GO SO G G' fuel D X ρ X' ρ')⟩ := by
  have h := Machine.iterate_init (machineCo_computes PF BS MO HO VO GO SO G G' h4 h5) fuel
    (.shell D X ρ X' ρ') hgas
  rw [fuelRec_machineSpec] at h
  exact h

/-- **The machine computes the lattice call `latticeF`.** For every fuel and all inputs (no
hypothesis on `B`, `B'`), given that the coroutines `c4`, `c5` compute Steps 4 and 5 as
`shellStepF` calls them: running the machine for `gas ≥ 2 ·` (number of nodes of the executed call
tree) steps from the lattice request `(B, B')` with fuel `fuel` outputs `latticeF … fuel B B'`. -/
theorem machineRun_latticeF (h4 : c4.Computes (Machine.step4Spec PF BS MO HO G G') N4)
    (h5 : c5.Computes (Machine.step5Spec PF MO HO G G') N5) (fuel : ℕ) (B : List (Vec n))
    (B' : List (Vec n')) {gas : ℕ}
    (hgas : 2 * machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 fuel (.lattice B B') ≤ gas) :
    machineRun (machineCo PF HO VO GO SO G G' c4 c5) gas
        (Machine.Config.init fuel (.lattice B B')) =
      some (latticeF PF BS MO HO VO GO SO G G' fuel B B') := by
  have h := Machine.machineRun_eq_fuelRec_of_nodes
    (machineCo_computes PF BS MO HO VO GO SO G G' h4 h5) fuel (.lattice B B') hgas
  rw [fuelRec_machineSpec] at h
  exact h

/-- **The machine computes the finite call `shellF`.** For every fuel and all inputs, given that
the coroutines `c4`, `c5` compute Steps 4 and 5 as `shellStepF` calls them: running the machine for
`gas ≥ 2 ·` (number of nodes of the executed call tree) steps from the shell request
`(D, X, ρ, X', ρ')` with fuel `fuel` outputs `shellF … fuel D X ρ X' ρ'`. -/
theorem machineRun_shellF (h4 : c4.Computes (Machine.step4Spec PF BS MO HO G G') N4)
    (h5 : c5.Computes (Machine.step5Spec PF MO HO G G') N5) (fuel D : ℕ) (X : List (Vec n))
    (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ) {gas : ℕ}
    (hgas : 2 * machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 fuel (.shell D X ρ X' ρ') ≤
      gas) :
    machineRun (machineCo PF HO VO GO SO G G' c4 c5) gas
        (Machine.Config.init fuel (.shell D X ρ X' ρ')) =
      some (shellF PF BS MO HO VO GO SO G G' fuel D X ρ X' ρ') := by
  have h := Machine.machineRun_eq_fuelRec_of_nodes
    (machineCo_computes PF BS MO HO VO GO SO G G' h4 h5) fuel (.shell D X ρ X' ρ') hgas
  rw [fuelRec_machineSpec] at h
  exact h

/-- **Algorithm 1.1 on the machine**: started on the lattice request of the input bases
`inputBasisF n`, `inputBasisF n'` with fuel `fuelBound n`, the machine outputs, after conversion
by `toAnswerF` (line 20), the answer `lipF … G G'` of Theorem 1, given at least `2 ·` (number of
nodes of the executed call tree) steps. -/
theorem machineRun_lipF (h4 : c4.Computes (Machine.step4Spec PF BS MO HO G G') N4)
    (h5 : c5.Computes (Machine.step5Spec PF MO HO G G') N5) {gas : ℕ}
    (hgas : 2 * machineNodes PF BS MO HO VO GO SO G G' c4 c5 N4 N5 (fuelBound n)
      (.lattice (inputBasisF n) (inputBasisF n')) ≤ gas) :
    (machineRun (machineCo PF HO VO GO SO G G' c4 c5) gas
        (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n')))).map
      toAnswerF = some (lipF PF BS MO HO VO GO SO G G') := by
  rw [machineRun_latticeF PF BS MO HO VO GO SO G G' h4 h5 _ _ _ hgas]
  rfl

end Instance

end SingleExponentialLIP.Algorithm
