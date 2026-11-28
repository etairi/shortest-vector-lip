import SingleExponentialLIP.Algorithm.GenCoroutine
import SingleExponentialLIP.WordRAM.Machine.Driver

/-!
# The generic word-RAM stack driver

`WordRAM/Machine/Driver.lean` implements on the word RAM the explicit-stack machine of
`Algorithm/Machine.lean`, which runs the recursion of Algorithm 1.1 and `Shell_D` of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* (Proposition 2) on the
requests `Req n n'` and the answers `Ans n n'`. Other recursions of the algorithm, such as the
assembly of indexed point sets (Lemma 18, `Algorithm/AssemblyCo.lean`), run on the generic machine
`gMachineStep c a₀` of `Algorithm/GenCoroutine.lean`, with arbitrary types `Q` of requests and `A` of
answers and a default answer `a₀` for the calls with no fuel left. This module is the word-RAM
driver of that machine, generic in the transitions (given as word-RAM code with contracts) and in
the memory representations of requests, answers and states, together with the cost decomposition
of `Cost/DriverCost.lean`. The program and the proofs are those of `Driver.lean`; no result of the
paper is proved here.

## The interface

* `GCoRep Q A`: memory representations (`MemRep`) of requests `ReqAt`, answers `AnsAt` and an
  environment `EnvAt` (data read by every transition and never changed).
* `GYieldAt R S w m p y f`: the outcome `y : GYield σ Q A` of a transition as a tagged record at
  `p`: `[0, →r, →s]` for `call r s` and `[1, →a]` for `done a`.
* `GTransitionCode R c` for a coroutine `c : GStepCo α Q A`: representations `ArgAt` of the
  arguments and `StateAt` of the suspended states, a register file with the roles `pa`, `pb`,
  `env`, `beta`, `half`, `frontier`, `res`, and two programs with contracts in the shape `CitedRun`
  of `WordRAM/OracleContracts.lean`, exactly as `TransitionCode`: `startCode` writes the record of
  `c.start a` within `startTime w a` instructions, `resumeCode` the record of `c.resume s a` within
  `resumeTime w s a` instructions; memory below the initial frontier `f` unchanged, final frontier
  in `[f, f + T]`, `env`, `beta`, `half` preserved, the single width hypothesis `Fits w (f + T)`.
* `GCodeData`, `GTransitionCode.codeData`: the code part of a transition code (register count, the
  two programs, the register roles).

## The driver (`GMachineDriver`)

The registers `frontier, sp, tag, fuel, ptr, pnone, go, zero, one, two, three, yp, tmp, stp` are
`0–13`; register `i` of the transition codes is `14 + i` (`bank`). The stack is a linked list of
three-cell frames `[fuel, →state, →next]` (`MachineDriver.StackAt`), the top at `sp`, allocated at
the frontier and never freed. The event is in `tag`, `fuel`, `ptr` (`EventAt`), and `pnone` points
to a representation of the default answer `a₀`. `Rep T a₀ w x cfg` states that the registers and
memory of `x` represent the configuration `cfg`. `program T` sets the constants and runs one loop
whose body (`body T`) implements `gMachineStep c a₀` exactly:

* a request with fuel `0` is answered `a₀`;
* a request with fuel `k + 1` runs `startCode` (`startStep`);
* an answer above a frame `(k, s)` pops the frame and runs `resumeCode` (`resumeStep`);
* both continue with `pushYield`, which pushes the frame and starts the new request with fuel
  `k - 1` on `call r s`, or returns the answer on `done a` (`GMachine.push`);
* an answer above the empty stack halts the loop.

**One program.** `program T` reads only the code part of `T` (`program_eq_codeData`, proof `rfl`):
it does not depend on the representations, the contracts, the time functions, the coroutine, the
types `Q`, `A`, `σ`, or any instance data.

**The reserved-cell hazard** (`docs/BIGNUM_BRIEF.md`, 2026-11-24). The driver reserves no cells and
never writes below the current frontier: a transition returns its outcome record, and everything it
points to, below its final frontier `F'`; the driver then writes only the new frame, at `F'`,
`F' + 1`, `F' + 2`, and moves the frontier to `F' + 3`. So no output of a transition is overwritten,
even if it shares cells anywhere below the frontier.

## Main results

* `GMachineDriver.body_exec`: one iteration of the loop refines one `gMachineStep c a₀`, within the
  time `stepTime` of the transition it runs plus `32` instructions.
* **`GMachineDriver.exec`** (the refinement theorem): if the registers and memory below the frontier
  `f` represent `cfg` and `gMachineRun c a₀ gas cfg = some a`, the driver halts with a pointer `ptr`
  to `a`, within `time T a₀ w gas cfg = transitionTime T a₀ w gas cfg + 34 gas + 10` instructions,
  where `transitionTime T a₀ w gas cfg = Σ_{i < gas} stepTime T w ((gMachineStep c a₀)^[i] cfg)`;
  the final frontier lies in `[f, f + alloc T a₀ w gas cfg]`, `alloc = transitionTime + 3 gas`, and
  memory below `f` is unchanged. `exec_citedRun` and `exec_rename` state the same as a `CitedRun`
  contract, also in a register bank.
* **The cost decomposition** (`transitionTime_request_eq_callCost`,
  `transitionTime_init_eq_callCost`): the transition time of the run is the cost
  `GMachine.callCost` of the executed call tree.
* **The time bound** (`time_init_le_of_exec`, `time_init_nodes_le_of_exec`): if every executed start
  transition (`GMachine.ExecStart`) and every executed resume transition (`GMachine.ExecResume`) costs
  at most `B` instructions, the driver run from `Config.init k r` with gas `2 · nodes`, where
  `nodes = GMachine.execNodes c a₀ N step k r` is the number of executed calls, takes at most
  `2 · nodes · (B + 34) + 10` instructions and allocates at most `2 · nodes · (B + 3)` cells
  (`alloc_init_nodes_le_of_exec`).

## Notes

* Fuels must fit a word (`Fits w k` in `StackAt` and `EventAt`); along a run they never increase.
* The requests issued by the transitions are handed to `startCode` unchanged, so the driver assumes
  that `ReqAt` implies `ArgAt` (hypothesis `hreq`; for a coroutine on requests, `ArgAt` can be
  `ReqAt` itself).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Representations and transition codes -/

/-- The representations shared by all transitions of a generic recursion with requests `Q` and
answers `A`: requests, answers, and the environment (data read by every transition and never
changed). -/
structure GCoRep (Q A : Type) where
  /-- Requests. -/
  ReqAt : MemRep Q
  /-- Answers. -/
  AnsAt : MemRep A
  /-- The environment. -/
  EnvAt : MemRep Unit

/-- **The outcome of a transition** as a tagged record at `p`: `call r s` is `[0, →r, →s]` with a
pointer to the request `r` and a pointer to the suspended state `s`; `done a` is `[1, →a]`. -/
def GYieldAt {Q A : Type} (R : GCoRep Q A) {σ : Type} (S : MemRep σ) (w : ℕ) (m : ℕ → ℕ)
    (p : ℕ) : Algorithm.GYield σ Q A → ℕ → Prop
  | .call rq st, f => p + 2 < f ∧ m p = 0 ∧ R.ReqAt.At w m (m (p + 1)) rq f ∧
      S.At w m (m (p + 2)) st f
  | .done a, f => p + 1 < f ∧ m p = 1 ∧ R.AnsAt.At w m (m (p + 1)) a f

namespace GYieldAt

variable {Q A : Type} {R : GCoRep Q A} {σ : Type} {S : MemRep σ} {w : ℕ} {m m' : ℕ → ℕ}
  {p f : ℕ}

/-- **Frame.** An outcome record stays valid when memory below the bound is unchanged. -/
theorem mono_mem {y : Algorithm.GYield σ Q A} (h : GYieldAt R S w m p y f)
    (hm : ∀ a < f, m' a = m a) : GYieldAt R S w m' p y f := by
  cases y with
  | call rq st =>
    obtain ⟨hp, h0, hr, hs⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], ?_, ?_⟩
    · rw [hm (p + 1) (by omega)]
      exact R.ReqAt.mono_mem hr hm
    · rw [hm (p + 2) hp]
      exact S.mono_mem hs hm
  | done a =>
    obtain ⟨hp, h1, ha⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h1], ?_⟩
    rw [hm (p + 1) hp]
    exact R.AnsAt.mono_mem ha hm

/-- Raising the bound keeps an outcome record valid. -/
theorem mono {y : Algorithm.GYield σ Q A} {f' : ℕ} (h : GYieldAt R S w m p y f) (hf : f ≤ f') :
    GYieldAt R S w m p y f' := by
  cases y with
  | call rq st =>
    obtain ⟨hp, h0, hr, hs⟩ := h
    exact ⟨by omega, h0, R.ReqAt.mono hr hf, S.mono hs hf⟩
  | done a =>
    obtain ⟨hp, h1, ha⟩ := h
    exact ⟨by omega, h1, R.AnsAt.mono ha hf⟩

end GYieldAt

/-- **Word-RAM code for the transitions of a generic coroutine** `c : GStepCo α Q A`, with the
requests, answers and environment represented by `R`: representations `ArgAt` of the arguments and
`StateAt` of the suspended states, a register file `Fin r` with distinct roles, and two programs
with contracts in the shape `CitedRun` of `WordRAM/OracleContracts.lean` (as `TransitionCode`):

* `startCode`, from a pointer `pa` to arguments `a`, writes the outcome `c.start a` as a record
  (`GYieldAt`) and puts its address in `res`, within `startTime w a` instructions;
* `resumeCode`, from a pointer `pa` to a state `s` and a pointer `pb` to an answer `a`, does the
  same for `c.resume s a` within `resumeTime w s a` instructions.

Both read `radix w` in `beta`, `w / 2` in `half` and the environment at the pointer in `env`, all
preserved, never write memory below the initial frontier `f`, and leave the frontier in
`[f, f + T]`; the outcome may share data below `f`. -/
structure GTransitionCode {Q A : Type} (R : GCoRep Q A) {α : Type}
    (c : Algorithm.GStepCo α Q A) where
  /-- The representation of the arguments of `c.start`. -/
  ArgAt : MemRep α
  /-- The representation of the suspended states. -/
  StateAt : MemRep c.σ
  /-- The number of registers. -/
  r : ℕ
  /-- The code of `c.start`. -/
  startCode : Code .standard r
  /-- The code of `c.resume`. -/
  resumeCode : Code .standard r
  /-- First input: a pointer to the arguments (start) or to the state (resume). -/
  pa : Fin r
  /-- Second input (resume only): a pointer to the answer. -/
  pb : Fin r
  /-- A pointer to the environment (preserved). -/
  env : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the outcome record (`GYieldAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pa, pb, env, beta, half, frontier, res].Nodup
  /-- The instruction bound of `startCode`. -/
  startTime : ℕ → α → ℕ
  /-- The instruction bound of `resumeCode`. -/
  resumeTime : ℕ → c.σ → A → ℕ
  /-- The contract of `startCode`. -/
  exec_start : ∀ {w : ℕ} (x : Data r) {f : ℕ} {a : α}, 2 ≤ w → x.regs beta = radix w →
    x.regs half = w / 2 → x.regs frontier = f → R.EnvAt.At w x.mem (x.regs env) () f →
    ArgAt.At w x.mem (x.regs pa) a f → Fits w (f + startTime w a) →
    CitedRun w startCode x frontier [env, beta, half] f (startTime w a)
      fun y => GYieldAt R StateAt w y.mem (y.regs res) (c.start a) (y.regs frontier)
  /-- The contract of `resumeCode`. -/
  exec_resume : ∀ {w : ℕ} (x : Data r) {f : ℕ} {st : c.σ} {a : A}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    R.EnvAt.At w x.mem (x.regs env) () f → StateAt.At w x.mem (x.regs pa) st f →
    R.AnsAt.At w x.mem (x.regs pb) a f → Fits w (f + resumeTime w st a) →
    CitedRun w resumeCode x frontier [env, beta, half] f (resumeTime w st a)
      fun y => GYieldAt R StateAt w y.mem (y.regs res) (c.resume st a) (y.regs frontier)

/-- **The code part of a generic transition code**: the register count, the two programs and the
register roles; the driver reads nothing else (`GMachineDriver.program_eq_codeData`). -/
structure GCodeData where
  /-- The number of registers. -/
  r : ℕ
  /-- The start code. -/
  startCode : Code .standard r
  /-- The resume code. -/
  resumeCode : Code .standard r
  /-- First input. -/
  pa : Fin r
  /-- Second input. -/
  pb : Fin r
  /-- The environment. -/
  env : Fin r
  /-- The radix. -/
  beta : Fin r
  /-- `w / 2`. -/
  half : Fin r
  /-- The frontier. -/
  frontier : Fin r
  /-- The outcome record. -/
  res : Fin r
  /-- The roles are distinct. -/
  roles_nodup : [pa, pb, env, beta, half, frontier, res].Nodup

namespace GTransitionCode

variable {Q A : Type} {R : GCoRep Q A} {α : Type} {c : Algorithm.GStepCo α Q A}

/-- The code part of a transition code. -/
def codeData (T : GTransitionCode R c) : GCodeData :=
  ⟨T.r, T.startCode, T.resumeCode, T.pa, T.pb, T.env, T.beta, T.half, T.frontier, T.res,
    T.roles_nodup⟩

/-- The register roles of a transition code are distinct. -/
theorem roles_ne (T : GTransitionCode R c) :
    T.pa ≠ T.pb ∧ T.pa ≠ T.env ∧ T.pa ≠ T.beta ∧ T.pa ≠ T.half ∧ T.pa ≠ T.frontier ∧
    T.pa ≠ T.res ∧ T.pb ≠ T.env ∧ T.pb ≠ T.beta ∧ T.pb ≠ T.half ∧ T.pb ≠ T.frontier ∧
    T.pb ≠ T.res ∧ T.env ≠ T.beta ∧ T.env ≠ T.half ∧ T.env ≠ T.frontier ∧ T.env ≠ T.res ∧
    T.beta ≠ T.half ∧ T.beta ≠ T.frontier ∧ T.beta ≠ T.res ∧ T.half ≠ T.frontier ∧
    T.half ≠ T.res ∧ T.frontier ≠ T.res := by
  have h := T.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- `exec_start` for the start code run on the registers chosen by an injective `g`. -/
theorem exec_start_rename (T : GTransitionCode R c) {r' : ℕ} {g : Fin T.r → Fin r'}
    (hg : g.Injective) {w : ℕ} (x : Data r') {f : ℕ} {a : α} (hw : 2 ≤ w)
    (hbeta : x.regs (g T.beta) = radix w) (hhalf : x.regs (g T.half) = w / 2)
    (hf : x.regs (g T.frontier) = f) (henv : R.EnvAt.At w x.mem (x.regs (g T.env)) () f)
    (harg : T.ArgAt.At w x.mem (x.regs (g T.pa)) a f) (hfit : Fits w (f + T.startTime w a)) :
    CitedRunIn g w T.startCode x T.frontier [T.env, T.beta, T.half] f (T.startTime w a)
      fun y => GYieldAt R T.StateAt w y.mem (y.regs T.res) (c.start a) (y.regs T.frontier) :=
  (T.exec_start (x.comap g) hw hbeta hhalf hf henv harg hfit).rename hg

/-- `exec_resume` for the resume code run on the registers chosen by an injective `g`. -/
theorem exec_resume_rename (T : GTransitionCode R c) {r' : ℕ} {g : Fin T.r → Fin r'}
    (hg : g.Injective) {w : ℕ} (x : Data r') {f : ℕ} {st : c.σ} {a : A}
    (hw : 2 ≤ w) (hbeta : x.regs (g T.beta) = radix w) (hhalf : x.regs (g T.half) = w / 2)
    (hf : x.regs (g T.frontier) = f) (henv : R.EnvAt.At w x.mem (x.regs (g T.env)) () f)
    (hst : T.StateAt.At w x.mem (x.regs (g T.pa)) st f)
    (hans : R.AnsAt.At w x.mem (x.regs (g T.pb)) a f)
    (hfit : Fits w (f + T.resumeTime w st a)) :
    CitedRunIn g w T.resumeCode x T.frontier [T.env, T.beta, T.half] f (T.resumeTime w st a)
      fun y => GYieldAt R T.StateAt w y.mem (y.regs T.res) (c.resume st a) (y.regs T.frontier) :=
  (T.exec_resume (x.comap g) hw hbeta hhalf hf henv hst hans hfit).rename hg

end GTransitionCode

namespace GMachineDriver

/-! ### Registers -/

variable {r : ℕ}

/-- The first free address. -/
abbrev frontier : Fin (14 + r) := ⟨0, by omega⟩
/-- The top of the stack: the address of the top frame, `0` for the empty stack. -/
abbrev sp : Fin (14 + r) := ⟨1, by omega⟩
/-- The kind of the event: `0` for a request, `1` for an answer. -/
abbrev tag : Fin (14 + r) := ⟨2, by omega⟩
/-- The fuel of a request event; during a transition, the fuel of its frame. -/
abbrev fuel : Fin (14 + r) := ⟨3, by omega⟩
/-- The address of the request or of the answer of the event. -/
abbrev ptr : Fin (14 + r) := ⟨4, by omega⟩
/-- The address of the answer `a₀` (preserved). -/
abbrev pnone : Fin (14 + r) := ⟨5, by omega⟩
/-- `1` while the machine runs, `0` once it has halted. -/
abbrev go : Fin (14 + r) := ⟨6, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin (14 + r) := ⟨7, by omega⟩
/-- Constant one. -/
abbrev one : Fin (14 + r) := ⟨8, by omega⟩
/-- Constant two. -/
abbrev two : Fin (14 + r) := ⟨9, by omega⟩
/-- Constant three. -/
abbrev three : Fin (14 + r) := ⟨10, by omega⟩
/-- The address of the outcome record of a transition; the frame being popped. -/
abbrev yp : Fin (14 + r) := ⟨11, by omega⟩
/-- Scratch: addresses and tags. -/
abbrev tmp : Fin (14 + r) := ⟨12, by omega⟩
/-- The address of a suspended state. -/
abbrev stp : Fin (14 + r) := ⟨13, by omega⟩
/-- The register bank of the transition codes: register `i` of `T.r` is register `14 + i`. -/
abbrev bank : Fin r → Fin (14 + r) := Fin.natAdd 14

/-- The bank is an injective choice of registers. -/
theorem bank_injective : Function.Injective (bank (r := r)) := Fin.natAdd_injective r 14

/-- The driver's own registers lie outside the bank. -/
theorem bank_ne {k : Fin r} {j : Fin (14 + r)} (hj : j.val < 14) : bank k ≠ j := by
  intro h
  have := congrArg Fin.val h
  simp only [bank, Fin.val_natAdd] at this
  omega

/-! ### The program -/

variable {Q A : Type} {R : GCoRep Q A} {c : Algorithm.GStepCo Q Q A}
  {a₀ : A}

/-- Handle the outcome record at `yp` of a transition of a frame with fuel `fuel`: on `call r s`,
push the frame `(fuel, s)` at the frontier and start `r` with fuel `fuel - 1`; on `done a`,
return `a`. -/
def pushYield : Code .standard (14 + r) := ram[
  tmp ← *yp;
  if tmp = zero then [
    tmp ← yp + one; ptr ← *tmp; tmp ← yp + two; stp ← *tmp;
    *frontier ← fuel; tmp ← frontier + one; *tmp ← stp; tmp ← frontier + two; *tmp ← sp;
    sp ← frontier; frontier ← frontier + three; fuel ← fuel - one; tag ← zero ]
  else [ tmp ← yp + one; ptr ← *tmp; tag ← one ] ]

/-- Start the request of the event with the start code of `T`, then handle its outcome. -/
def startStep (T : GTransitionCode R c) : Code .standard (14 + T.r) := ram[
  ⟪.op (.copy (bank T.pa) ptr)⟫; ⟪.op (.copy (bank T.frontier) frontier)⟫;
  ⟪T.startCode.rename bank⟫;
  ⟪.op (.copy frontier (bank T.frontier))⟫; ⟪.op (.copy yp (bank T.res))⟫; ⟪pushYield⟫ ]

/-- Pop the top frame, resume its state with the answer of the event (the resume code of `T`),
then handle the outcome. -/
def resumeStep (T : GTransitionCode R c) : Code .standard (14 + T.r) := ram[
  yp ← sp; fuel ← *yp; tmp ← yp + one; stp ← *tmp; tmp ← yp + two; sp ← *tmp;
  ⟪.op (.copy (bank T.pa) stp)⟫; ⟪.op (.copy (bank T.pb) ptr)⟫;
  ⟪.op (.copy (bank T.frontier) frontier)⟫; ⟪T.resumeCode.rename bank⟫;
  ⟪.op (.copy frontier (bank T.frontier))⟫; ⟪.op (.copy yp (bank T.res))⟫; ⟪pushYield⟫ ]

/-- Set `go` to `0` if the machine has halted (an answer event above the empty stack), and to
`1` otherwise. -/
def setGo : Code .standard (14 + r) := ram[
  if tag = one then [ if sp = zero then [ go ← zero ] else [ go ← one ] ] else [ go ← one ] ]

/-- **One step of the machine** (`gMachineStep c a₀`): a request with fuel `0` is answered `a₀`; a
request with positive fuel is started; an answer is returned to the top frame. -/
def body (T : GTransitionCode R c) : Code .standard (14 + T.r) := ram[
  if tag = zero then [ if fuel = zero then [ ptr ← pnone; tag ← one ] else [ ⟪startStep T⟫ ] ]
  else [ ⟪resumeStep T⟫ ];
  ⟪setGo⟫ ]

/-- The machine loop: one step while the machine has not halted. -/
def loop (T : GTransitionCode R c) : Code .standard (14 + T.r) := .loop (.eq go one) (body T)

/-- **The driver**: set the constants, then run the machine loop. -/
def program (T : GTransitionCode R c) : Code .standard (14 + T.r) := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3; ⟪setGo⟫; ⟪loop T⟫ ]

/-! ### Representation of a configuration -/

/-- **The event** in the registers: a request `request k r` is `tag = 0`, `fuel = k` and a
pointer `ptr` to `r` (in the argument representation of `T`); an answer `answer a` is `tag = 1`
and a pointer `ptr` to `a`. -/
def EventAt (T : GTransitionCode R c) (w : ℕ) (x : Data (14 + T.r)) :
    Algorithm.GMachine.Event Q A → Prop
  | .request k rq => x.regs tag = 0 ∧ x.regs fuel = k ∧ Fits w k ∧
      T.ArgAt.At w x.mem (x.regs ptr) rq (x.regs frontier)
  | .answer a => x.regs tag = 1 ∧ R.AnsAt.At w x.mem (x.regs ptr) a (x.regs frontier)

/-- **The registers and the memory represent the configuration `cfg`**, below the frontier:
the stack at `sp`, the event in `tag`, `fuel`, `ptr`, the environment at the pointer in the
bank's `env`, the answer `a₀` at `pnone`, and `radix w`, `w / 2` in the bank's `beta`, `half`. -/
structure Rep (T : GTransitionCode R c) (a₀ : A) (w : ℕ) (x : Data (14 + T.r))
    (cfg : Algorithm.GMachine.Config c.σ Q A) : Prop where
  /-- The stack of suspended frames at `sp`. -/
  stack : MachineDriver.StackAt T.StateAt w x.mem (x.regs sp) cfg.stack (x.regs frontier)
  /-- The event in `tag`, `fuel`, `ptr`. -/
  event : EventAt T w x cfg.event
  /-- The environment at the pointer in the bank's `env`. -/
  env : R.EnvAt.At w x.mem (x.regs (bank T.env)) () (x.regs frontier)
  /-- The answer `a₀` at `pnone`. -/
  ans_none : R.AnsAt.At w x.mem (x.regs pnone) a₀ (x.regs frontier)
  /-- The bank's `beta` holds `radix w`. -/
  beta : x.regs (bank T.beta) = radix w
  /-- The bank's `half` holds `w / 2`. -/
  half : x.regs (bank T.half) = w / 2

/-- `0` for a halted configuration (an answer above the empty stack), `1` otherwise. -/
def goFlag {σ : Type} (cfg : Algorithm.GMachine.Config σ Q A) : ℕ :=
  match cfg.event with
  | .request _ _ => 1
  | .answer _ =>
    match cfg.stack with
    | [] => 0
    | _ :: _ => 1

/-- **The initial configuration** `Config.init k r` (the request `r` with fuel `k` above the empty
stack) is represented by `sp = 0`, `tag = 0`, `fuel = k` and a pointer `ptr` to `r`. -/
theorem Rep.init (T : GTransitionCode R c) {w : ℕ} {x : Data (14 + T.r)} {k : ℕ}
    {rq : Q} (hsp : x.regs sp = 0) (htag : x.regs tag = 0)
    (hfuel : x.regs fuel = k) (hk : Fits w k)
    (harg : T.ArgAt.At w x.mem (x.regs ptr) rq (x.regs frontier))
    (henv : R.EnvAt.At w x.mem (x.regs (bank T.env)) () (x.regs frontier))
    (hnone : R.AnsAt.At w x.mem (x.regs pnone) a₀ (x.regs frontier))
    (hbeta : x.regs (bank T.beta) = radix w) (hhalf : x.regs (bank T.half) = w / 2) :
    Rep T a₀ w x (Algorithm.GMachine.Config.init k rq) :=
  ⟨hsp, ⟨htag, hfuel, hk, harg⟩, henv, hnone, hbeta, hhalf⟩

/-- The registers a step of the driver leaves unchanged: the constants, `pnone` and the
environment pointer. -/
def Keeps (T : GTransitionCode R c) (x z : Data (14 + T.r)) : Prop :=
  z.regs zero = x.regs zero ∧ z.regs one = x.regs one ∧ z.regs two = x.regs two ∧
    z.regs three = x.regs three ∧ z.regs pnone = x.regs pnone ∧
    z.regs (bank T.env) = x.regs (bank T.env)

/-- Writing a driver register that the representation does not read keeps it. -/
theorem Rep.set {T : GTransitionCode R c} {w : ℕ} {x : Data (14 + T.r)}
    {cfg : Algorithm.GMachine.Config c.σ Q A} (h : Rep T a₀ w x cfg) {i : Fin (14 + T.r)}
    (hi : i.val < 14) (a₁ : i ≠ sp) (a₂ : i ≠ tag) (a₃ : i ≠ fuel) (a₄ : i ≠ ptr)
    (a₅ : i ≠ frontier) (a₆ : i ≠ pnone) (v : ℕ) : Rep T a₀ w (x.set i v) cfg := by
  obtain ⟨L, ev⟩ := cfg
  obtain ⟨hst, hev, henv, hnone, hbeta, hhalf⟩ := h
  have b₁ : bank T.env ≠ i := bank_ne hi
  have b₂ : bank T.beta ≠ i := bank_ne hi
  have b₃ : bank T.half ≠ i := bank_ne hi
  have esp : (x.set i v).regs sp = x.regs sp := by wram_simp
  have efr : (x.set i v).regs frontier = x.regs frontier := by wram_simp
  have eenv : (x.set i v).regs (bank T.env) = x.regs (bank T.env) := by wram_simp
  have enone : (x.set i v).regs pnone = x.regs pnone := by wram_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show MachineDriver.StackAt T.StateAt w x.mem _ L _
    rw [esp, efr]
    exact hst
  · cases ev with
    | request k rq =>
      obtain ⟨htag, hk, hkfit, harg⟩ := hev
      have etag : (x.set i v).regs tag = x.regs tag := by wram_simp
      have efuel : (x.set i v).regs fuel = x.regs fuel := by wram_simp
      have eptr : (x.set i v).regs ptr = x.regs ptr := by wram_simp
      refine ⟨by rw [etag, htag], by rw [efuel, hk], hkfit, ?_⟩
      show T.ArgAt.At w x.mem _ rq _
      rw [eptr, efr]
      exact harg
    | answer a =>
      obtain ⟨htag, ha⟩ := hev
      have etag : (x.set i v).regs tag = x.regs tag := by wram_simp
      have eptr : (x.set i v).regs ptr = x.regs ptr := by wram_simp
      refine ⟨by rw [etag, htag], ?_⟩
      show R.AnsAt.At w x.mem _ a _
      rw [eptr, efr]
      exact ha
  · show R.EnvAt.At w x.mem _ () _
    rw [eenv, efr]
    exact henv
  · show R.AnsAt.At w x.mem _ a₀ _
    rw [enone, efr]
    exact hnone
  · rw [← hbeta]
    wram_simp
  · rw [← hhalf]
    wram_simp

/-- Setting `go` keeps the representation. -/
theorem Rep.set_go {T : GTransitionCode R c} {w : ℕ} {x : Data (14 + T.r)}
    {cfg : Algorithm.GMachine.Config c.σ Q A} (h : Rep T a₀ w x cfg) (v : ℕ) :
    Rep T a₀ w (x.set go v) cfg :=
  h.set (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) v

/-- Setting `go` keeps the preserved registers. -/
theorem Keeps.set_go {T : GTransitionCode R c} {x z : Data (14 + T.r)} (h : Keeps T x z)
    (v : ℕ) : Keeps T x (z.set go v) := by
  obtain ⟨k0, k1, k2, k3, kn, ke⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← k0]; wram_simp
  · rw [← k1]; wram_simp
  · rw [← k2]; wram_simp
  · rw [← k3]; wram_simp
  · rw [← kn]; wram_simp
  · rw [← ke]; wram_simp

/-! ### Time and memory along a run -/

/-- The instruction bound of the transition run by one step of the machine from `cfg`: the start
code on a request with positive fuel, the resume code on an answer to a frame, and nothing
otherwise. -/
def stepTime (T : GTransitionCode R c) (w : ℕ) (cfg : Algorithm.GMachine.Config c.σ Q A) : ℕ :=
  match cfg.event with
  | .request 0 _ => 0
  | .request (_ + 1) rq => T.startTime w rq
  | .answer a =>
    match cfg.stack with
    | [] => 0
    | (_, st) :: _ => T.resumeTime w st a

/-- A request with fuel `0` runs no transition. -/
@[simp]
theorem stepTime_request_zero (T : GTransitionCode R c) (w : ℕ) (L : List (ℕ × c.σ))
    (rq : Q) : stepTime T w ⟨L, .request 0 rq⟩ = 0 := rfl

/-- A request with positive fuel runs the start code. -/
@[simp]
theorem stepTime_request_succ (T : GTransitionCode R c) (w k : ℕ) (L : List (ℕ × c.σ))
    (rq : Q) : stepTime T w ⟨L, .request (k + 1) rq⟩ = T.startTime w rq := rfl

/-- The halted configuration runs no transition. -/
@[simp]
theorem stepTime_answer_nil (T : GTransitionCode R c) (w : ℕ) (a : A) :
    stepTime T w ⟨[], .answer a⟩ = 0 := rfl

/-- An answer to a frame runs the resume code on its state. -/
@[simp]
theorem stepTime_answer_cons (T : GTransitionCode R c) (w k : ℕ) (st : c.σ) (L : List (ℕ × c.σ))
    (a : A) : stepTime T w ⟨(k, st) :: L, .answer a⟩ = T.resumeTime w st a :=
  rfl

/-- **The transition time of a run**: the sum of the instruction bounds of the transitions run by
the first `gas` steps of the machine from `cfg`, a fold over the configurations
`(gMachineStep c a₀)^[i] cfg`, `i < gas`. -/
def transitionTime (T : GTransitionCode R c) (a₀ : A) (w gas : ℕ)
    (cfg : Algorithm.GMachine.Config c.σ Q A) : ℕ :=
  ∑ i ∈ Finset.range gas, stepTime T w ((Algorithm.gMachineStep c a₀)^[i] cfg)

/-- **The instruction bound of the driver**: the transition time plus `34` instructions per step
of the machine and `10` for the setup. -/
def time (T : GTransitionCode R c) (a₀ : A) (w gas : ℕ)
    (cfg : Algorithm.GMachine.Config c.σ Q A) : ℕ :=
  transitionTime T a₀ w gas cfg + 34 * gas + 10

/-- **The cells allocated by the driver**: those of the transitions and three per frame pushed. -/
def alloc (T : GTransitionCode R c) (a₀ : A) (w gas : ℕ)
    (cfg : Algorithm.GMachine.Config c.σ Q A) : ℕ :=
  transitionTime T a₀ w gas cfg + 3 * gas

/-- **Bounding the transition time** by a bound `B` on each transition along the run:
`transitionTime T a₀ w gas cfg ≤ gas · B`. -/
theorem transitionTime_le (T : GTransitionCode R c) (w gas : ℕ)
    (cfg : Algorithm.GMachine.Config c.σ Q A) {B : ℕ}
    (h : ∀ i < gas, stepTime T w ((Algorithm.gMachineStep c a₀)^[i] cfg) ≤ B) :
    transitionTime T a₀ w gas cfg ≤ gas * B := by
  unfold transitionTime
  calc ∑ i ∈ Finset.range gas, stepTime T w ((Algorithm.gMachineStep c a₀)^[i] cfg)
      ≤ ∑ _i ∈ Finset.range gas, B :=
        Finset.sum_le_sum fun i hi => h i (Finset.mem_range.1 hi)
    _ = gas * B := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- With a bound `B` on each transition along the run, the driver runs within
`gas (B + 34) + 10` instructions. -/
theorem time_le (T : GTransitionCode R c) (w gas : ℕ) (cfg : Algorithm.GMachine.Config c.σ Q A)
    {B : ℕ} (h : ∀ i < gas, stepTime T w ((Algorithm.gMachineStep c a₀)^[i] cfg) ≤ B) :
    time T a₀ w gas cfg ≤ gas * (B + 34) + 10 := by
  have := transitionTime_le T w gas cfg h
  unfold time
  rw [Nat.mul_add]
  omega

/-- With a bound `B` on each transition along the run, the driver allocates at most
`gas (B + 3)` cells. -/
theorem alloc_le (T : GTransitionCode R c) (w gas : ℕ) (cfg : Algorithm.GMachine.Config c.σ Q A)
    {B : ℕ} (h : ∀ i < gas, stepTime T w ((Algorithm.gMachineStep c a₀)^[i] cfg) ≤ B) :
    alloc T a₀ w gas cfg ≤ gas * (B + 3) := by
  have := transitionTime_le T w gas cfg h
  unfold alloc
  rw [Nat.mul_add]
  omega

/-- The driver allocates no more cells than its instruction bound. -/
theorem alloc_le_time (T : GTransitionCode R c) (a₀ : A) (w gas : ℕ)
    (cfg : Algorithm.GMachine.Config c.σ Q A) : alloc T a₀ w gas cfg ≤ time T a₀ w gas cfg := by
  unfold alloc time
  omega

/-- The cells allocated in the first `j` steps (bound). -/
def prefixAlloc (T : GTransitionCode R c) (a₀ : A) (w : ℕ)
    (cfg : Algorithm.GMachine.Config c.σ Q A) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, (stepTime T w ((Algorithm.gMachineStep c a₀)^[i] cfg) + 3)

/-- The instructions left after `j` steps (bound), the potential of the loop. -/
def potential (T : GTransitionCode R c) (a₀ : A) (w gas : ℕ)
    (cfg : Algorithm.GMachine.Config c.σ Q A) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico j gas, (stepTime T w ((Algorithm.gMachineStep c a₀)^[i] cfg) + 34)

/-- The initial potential: the transition time plus `34` instructions per step. -/
theorem potential_zero (T : GTransitionCode R c) (a₀ : A) (w gas : ℕ)
    (cfg : Algorithm.GMachine.Config c.σ Q A) :
    potential T a₀ w gas cfg 0 = transitionTime T a₀ w gas cfg + 34 * gas := by
  unfold potential transitionTime
  rw [← Finset.range_eq_Ico, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, Nat.mul_comm]

/-- The allocation bound of a prefix of the run is at most that of the run. -/
theorem prefixAlloc_le_alloc (T : GTransitionCode R c) (a₀ : A) (w : ℕ)
    (cfg : Algorithm.GMachine.Config c.σ Q A) {j gas : ℕ} (hj : j ≤ gas) :
    prefixAlloc T a₀ w cfg j ≤ alloc T a₀ w gas cfg := by
  have h : prefixAlloc T a₀ w cfg gas = alloc T a₀ w gas cfg := by
    unfold prefixAlloc alloc transitionTime
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  rw [← h]
  exact Finset.sum_le_sum_of_subset
    (Finset.range_subset.2 fun i hi => Finset.mem_range.2 (by omega))

/-! ### One step of the machine -/

/-- **`setGo`** sets `go` to the flag of the configuration represented. -/
theorem setGo_exec (T : GTransitionCode R c) {w : ℕ} (x : Data (14 + T.r))
    {cfg : Algorithm.GMachine.Config c.σ Q A} (hrep : Rep T a₀ w x cfg)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) :
    ExecWithin w setGo x (x.set go (goFlag cfg)) 4 := by
  obtain ⟨L, ev⟩ := cfg
  have hst := hrep.stack
  have hev := hrep.event
  cases ev with
  | request k rq =>
    obtain ⟨htag, -⟩ := hev
    show ExecWithin w setGo x (x.set go 1) 4
    unfold setGo
    wram_exec [htag, h1, h0]
  | answer a =>
    obtain ⟨htag, -⟩ := hev
    cases L with
    | nil =>
      have hsp : x.regs sp = 0 := hst
      show ExecWithin w setGo x (x.set go 0) 4
      unfold setGo
      wram_exec [htag, h1, h0, hsp]
    | cons e L =>
      obtain ⟨k, st⟩ := e
      have hsp : 0 < x.regs sp := hst.1
      show ExecWithin w setGo x (x.set go 1) 4
      unfold setGo
      wram_exec [htag, h1, h0]


/-- **Handling an outcome.** With the outcome record of `y` at `q` (in `yp`, below the frontier
`F`), the fuel `k` of the frame in `fuel` and the stack `L` at `sp`, `pushYield` produces the stack
and the event of `push k L y`: on `call r s` it writes the frame `(k, s)` at `F` and sets the event
`request (k - 1) r`; on `done a` it sets the event `answer a`. It runs within `15` instructions,
allocates at most `3` cells, and writes only the registers `tmp, ptr, stp, sp, frontier, fuel,
tag`. -/
theorem pushYield_exec (T : GTransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (x : Data (14 + T.r)) {F q k : ℕ} {L : List (ℕ × c.σ)}
    {y : Algorithm.GYield c.σ Q A}
    (hF : x.regs frontier = F) (hQ : x.regs yp = q) (hk : x.regs fuel = k) (hkfit : Fits w k)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2) (h3 : x.regs three = 3)
    (hy : GYieldAt R T.StateAt w x.mem q y F)
    (hst : MachineDriver.StackAt T.StateAt w x.mem (x.regs sp) L F)
    (hfit : Fits w (F + 3)) :
    ∃ z, ExecWithin w pushYield x z 15 ∧
      MachineDriver.StackAt T.StateAt w z.mem (z.regs sp) (Algorithm.GMachine.push k L y).stack
        (z.regs frontier) ∧
      EventAt T w z (Algorithm.GMachine.push k L y).event ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + 3 ∧ (∀ b < F, z.mem b = x.mem b) ∧
      ∀ i : Fin (14 + T.r), i ≠ tmp → i ≠ ptr → i ≠ stp → i ≠ sp → i ≠ frontier → i ≠ fuel →
        i ≠ tag → z.regs i = x.regs i := by
  have hf1 : Fits w (F + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (F + 2) := hfit.of_le (by omega)
  cases y with
  | call rq st =>
    obtain ⟨hQF, hQ0, hrq, hs⟩ := hy
    have hq1 : Fits w (q + 1) := hfit.of_le (by omega)
    have hq2 : Fits w (q + 2) := hfit.of_le (by omega)
    have hk1 : Fits w (k - 1) := hkfit.of_le (Nat.sub_le _ _)
    unfold pushYield
    wram_exec [hQ, hQ0, h0, h1, h2, h3, hF, hk]
    have hM : ∀ a < F, Function.update (Function.update (Function.update x.mem F k) (F + 1)
        (x.mem (q + 2))) (F + 2) (x.regs sp) a = x.mem a := fun a ha => MachineDriver.update3_apply_of_lt _ _ _ ha
    refine ⟨?_, ?_, ?_, ?_, fun b hb => by wram_simp, fun i h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by wram_simp⟩
    · simp only [Algorithm.GMachine.push]
      wram_simp
      refine ⟨by omega, by omega, ?_, hkfit, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_self]
        exact T.StateAt.mono (T.StateAt.mono_mem hs hM) (by omega)
      · rw [Function.update_self]
        exact (hst.mono_mem hM).mono (by omega)
    · simp only [Algorithm.GMachine.push, EventAt]
      wram_simp
      exact ⟨hk1, T.ArgAt.mono (T.ArgAt.mono_mem (hreq hrq) hM) (by omega)⟩
    · wram_simp
      omega
    · wram_simp
      omega
  | done a =>
    obtain ⟨hQF, hQ1, ha⟩ := hy
    have hq1 : Fits w (q + 1) := hfit.of_le (by omega)
    unfold pushYield
    wram_exec [hQ, hQ1, h0, h1, hF]
    refine ⟨?_, ?_, ?_, ?_, fun b hb => by wram_simp, fun i h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by wram_simp⟩
    · simp only [Algorithm.GMachine.push]
      wram_simp [hF]
      exact hst
    · simp only [Algorithm.GMachine.push, EventAt]
      wram_simp [hF]
      exact ha
    · wram_simp [hF]
      omega
    · wram_simp [hF]
      omega

/-- **Starting a request** with positive fuel `k + 1`: the start code of `T` in the bank, then
`pushYield`, give the configuration `push (k + 1) L (c.start r)`. -/
theorem startStep_exec (T : GTransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (14 + T.r)) {F k : ℕ} {L : List (ℕ × c.σ)}
    {rq : Q}
    (hrep : Rep T a₀ w x ⟨L, .request (k + 1) rq⟩) (hF : x.regs frontier = F)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2) (h3 : x.regs three = 3)
    (hfit : Fits w (F + T.startTime w rq + 3)) :
    ∃ z, ExecWithin w (startStep T) x z (T.startTime w rq + 19) ∧
      Rep T a₀ w z (Algorithm.GMachine.push (k + 1) L (c.start rq)) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + T.startTime w rq + 3 ∧
      (∀ b < F, z.mem b = x.mem b) ∧ Keeps T x z := by
  have hst : MachineDriver.StackAt T.StateAt w x.mem (x.regs sp) L F := hF ▸ hrep.stack
  have hev : x.regs tag = 0 ∧ x.regs fuel = k + 1 ∧ Fits w (k + 1) ∧
      T.ArgAt.At w x.mem (x.regs ptr) rq (x.regs frontier) := hrep.event
  obtain ⟨htag, hk, hkfit, harg⟩ := hev
  rw [hF] at harg
  have henv : R.EnvAt.At w x.mem (x.regs (bank T.env)) () F := hF ▸ hrep.env
  have hnone : R.AnsAt.At w x.mem (x.regs pnone) a₀ F := hF ▸ hrep.ans_none
  have hbeta := hrep.beta
  have hhalf := hrep.half
  obtain ⟨n01, n02, n03, n04, n05, n06, n12, n13, n14, n15, n16, n23, n24, n25, n26, n34, n35,
    n36, n45, n46, n56⟩ := T.roles_ne
  have hbinj : Function.Injective (bank (r := T.r)) := bank_injective
  unfold startStep
  wram_exec [hF]
  refine WP.name fun x₁ hx₁ => ?_
  have e_pa : x₁.regs (bank T.pa) = x.regs ptr := by subst hx₁; wram_simp
  have e_fr : x₁.regs (bank T.frontier) = F := by subst hx₁; wram_simp
  have e_env : x₁.regs (bank T.env) = x.regs (bank T.env) := by subst hx₁; wram_simp
  have e_beta : x₁.regs (bank T.beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e_half : x₁.regs (bank T.half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ j : Fin (14 + T.r), j.val < 14 → x₁.regs j = x.regs j := by
    intro j hj
    have n₁ : j ≠ bank T.pa := (bank_ne hj).symm
    have n₂ : j ≠ bank T.frontier := (bank_ne hj).symm
    subst hx₁
    wram_simp
  obtain ⟨y, hy, hout, hf₁, hf₂, hmem, hkeep, hframe⟩ :=
    (T.exec_start (x₁.comap bank) (a := rq) (f := F) hw e_beta e_half e_fr
      (by show R.EnvAt.At w x₁.mem (x₁.regs (bank T.env)) () F; rw [em₁, e_env]; exact henv)
      (by show T.ArgAt.At w x₁.mem (x₁.regs (bank T.pa)) rq F; rw [em₁, e_pa]; exact harg)
      (hfit.of_le (by omega))).rename bank_injective
  have hout' : GYieldAt R T.StateAt w y.mem (y.regs (bank T.res)) (c.start rq)
      (y.regs (bank T.frontier)) := hout
  refine WP.of_execWithin hy ?_
  obtain ⟨F', hF'⟩ : ∃ F', y.regs (bank T.frontier) = F' := ⟨_, rfl⟩
  obtain ⟨q, hQ⟩ : ∃ q, y.regs (bank T.res) = q := ⟨_, rfl⟩
  rw [hF', hQ] at hout'
  rw [hF'] at hf₁ hf₂
  have gy : ∀ j : Fin (14 + T.r), j.val < 14 → y.regs j = x.regs j := fun j hj =>
    (hframe j fun k => bank_ne hj).trans (g₁ j hj)
  wram_exec [hF', hQ]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y.mem := by subst hx₂; rfl
  have g₂ : ∀ j : Fin (14 + T.r), j ≠ frontier → j ≠ yp → x₂.regs j = y.regs j := by
    intro j hj₁ hj₂
    subst hx₂
    wram_simp
  have hyx : ∀ b < F, y.mem b = x.mem b := fun b hb => (hmem b hb).trans (by rw [em₁])
  obtain ⟨z, hz, hzst, hzev, hzf₁, hzf₂, hzmem, hzregs⟩ :=
    pushYield_exec T hreq x₂ (F := F') (q := q) (k := k + 1) (L := L) (y := c.start rq)
      (by subst hx₂; wram_simp) (by subst hx₂; wram_simp)
      (by rw [g₂ fuel (by simp) (by simp), gy fuel (by simp), hk]) hkfit
      (by rw [g₂ zero (by simp) (by simp), gy zero (by simp), h0])
      (by rw [g₂ one (by simp) (by simp), gy one (by simp), h1])
      (by rw [g₂ two (by simp) (by simp), gy two (by simp), h2])
      (by rw [g₂ three (by simp) (by simp), gy three (by simp), h3])
      (by rw [em₂]; exact hout')
      (by
        rw [em₂, g₂ sp (by simp) (by simp), gy sp (by simp)]
        exact (hst.mono_mem hyx).mono hf₁)
      (hfit.of_le (by omega))
  have hzx : ∀ b < F, z.mem b = x.mem b := fun b hb =>
    (hzmem b (by omega)).trans (by rw [em₂]; exact hyx b hb)
  have kz : ∀ j : Fin (14 + T.r), j ≠ tmp → j ≠ ptr → j ≠ stp → j ≠ sp → j ≠ frontier →
      j ≠ fuel → j ≠ tag → j ≠ yp → z.regs j = y.regs j := fun j a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ =>
    (hzregs j a₁ a₂ a₃ a₄ a₅ a₆ a₇).trans (g₂ j a₅ a₈)
  have kbank : ∀ i : Fin T.r, z.regs (bank i) = y.regs (bank i) := fun i =>
    kz (bank i) (bank_ne (by simp)) (bank_ne (by simp)) (bank_ne (by simp))
      (bank_ne (by simp)) (bank_ne (by simp)) (bank_ne (by simp)) (bank_ne (by simp))
      (bank_ne (by simp))
  have kdrv : ∀ j : Fin (14 + T.r), j.val < 14 → j ≠ tmp → j ≠ ptr → j ≠ stp → j ≠ sp →
      j ≠ frontier → j ≠ fuel → j ≠ tag → j ≠ yp → z.regs j = x.regs j :=
    fun j hj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ => (kz j a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈).trans (gy j hj)
  have zenv : z.regs (bank T.env) = x.regs (bank T.env) := by
    rw [kbank, hkeep T.env (by simp), e_env]
  have znone : z.regs pnone = x.regs pnone :=
    kdrv pnone (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
  refine WP.of_execWithin hz ⟨by omega, ⟨hzst, hzev, ?_, ?_, ?_, ?_⟩, by omega, by omega, hzx,
    ?_⟩
  · rw [zenv]
    exact R.EnvAt.mono (R.EnvAt.mono_mem henv hzx) (by omega)
  · rw [znone]
    exact R.AnsAt.mono (R.AnsAt.mono_mem hnone hzx) (by omega)
  · rw [kbank, hkeep T.beta (by simp), e_beta]
  · rw [kbank, hkeep T.half (by simp), e_half]
  · exact ⟨kdrv zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp),
      kdrv one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp),
      kdrv two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp),
      kdrv three (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), znone, zenv⟩

/-- **Returning an answer** to the top frame `(k, s)`: pop it, run the resume code of `T` in the
bank, then `pushYield`; this gives the configuration `push k L (c.resume s a)`. -/
theorem resumeStep_exec (T : GTransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (14 + T.r)) {F k : ℕ} {st : c.σ} {L : List (ℕ × c.σ)}
    {a : A}
    (hrep : Rep T a₀ w x ⟨(k, st) :: L, .answer a⟩) (hF : x.regs frontier = F)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2) (h3 : x.regs three = 3)
    (hfit : Fits w (F + T.resumeTime w st a + 3)) :
    ∃ z, ExecWithin w (resumeStep T) x z (T.resumeTime w st a + 26) ∧
      Rep T a₀ w z (Algorithm.GMachine.push k L (c.resume st a)) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + T.resumeTime w st a + 3 ∧
      (∀ b < F, z.mem b = x.mem b) ∧ Keeps T x z := by
  have hst : MachineDriver.StackAt T.StateAt w x.mem (x.regs sp) ((k, st) :: L) F := hF ▸ hrep.stack
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, x.regs sp = S₀ := ⟨_, rfl⟩
  rw [hS₀] at hst
  obtain ⟨hsp0, hspF, hspk, hkfit, hsst, hsL⟩ := hst
  have hev : x.regs tag = 1 ∧ R.AnsAt.At w x.mem (x.regs ptr) a (x.regs frontier) := hrep.event
  obtain ⟨htag, hans⟩ := hev
  rw [hF] at hans
  have henv : R.EnvAt.At w x.mem (x.regs (bank T.env)) () F := hF ▸ hrep.env
  have hnone : R.AnsAt.At w x.mem (x.regs pnone) a₀ F := hF ▸ hrep.ans_none
  have hbeta := hrep.beta
  have hhalf := hrep.half
  obtain ⟨n01, n02, n03, n04, n05, n06, n12, n13, n14, n15, n16, n23, n24, n25, n26, n34, n35,
    n36, n45, n46, n56⟩ := T.roles_ne
  have hbinj : Function.Injective (bank (r := T.r)) := bank_injective
  have hs1 : Fits w (S₀ + 1) := hfit.of_le (by omega)
  have hs2 : Fits w (S₀ + 2) := hfit.of_le (by omega)
  unfold resumeStep
  wram_exec [hF, hS₀, hspk, h1, h2]
  refine WP.name fun x₁ hx₁ => ?_
  have e_pa : x₁.regs (bank T.pa) = x.mem (S₀ + 1) := by subst hx₁; wram_simp
  have e_pb : x₁.regs (bank T.pb) = x.regs ptr := by subst hx₁; wram_simp
  have e_fr : x₁.regs (bank T.frontier) = F := by subst hx₁; wram_simp
  have e_env : x₁.regs (bank T.env) = x.regs (bank T.env) := by subst hx₁; wram_simp
  have e_beta : x₁.regs (bank T.beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e_half : x₁.regs (bank T.half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e_fuel : x₁.regs fuel = k := by subst hx₁; wram_simp
  have e_sp : x₁.regs sp = x.mem (S₀ + 2) := by subst hx₁; wram_simp
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ j : Fin (14 + T.r), j.val < 14 → j ≠ yp → j ≠ fuel → j ≠ tmp → j ≠ stp →
      j ≠ sp → x₁.regs j = x.regs j := by
    intro j hj a₁ a₂ a₃ a₄ a₅
    have n₁ : j ≠ bank T.pa := (bank_ne hj).symm
    have n₂ : j ≠ bank T.pb := (bank_ne hj).symm
    have n₃ : j ≠ bank T.frontier := (bank_ne hj).symm
    subst hx₁
    wram_simp
  obtain ⟨y, hy, hout, hf₁, hf₂, hmem, hkeep, hframe⟩ :=
    (T.exec_resume (x₁.comap bank) (st := st) (a := a) (f := F) hw e_beta e_half e_fr
      (by show R.EnvAt.At w x₁.mem (x₁.regs (bank T.env)) () F; rw [em₁, e_env]; exact henv)
      (by show T.StateAt.At w x₁.mem (x₁.regs (bank T.pa)) st F; rw [em₁, e_pa]; exact hsst)
      (by show R.AnsAt.At w x₁.mem (x₁.regs (bank T.pb)) a F; rw [em₁, e_pb]; exact hans)
      (hfit.of_le (by omega))).rename bank_injective
  have hout' : GYieldAt R T.StateAt w y.mem (y.regs (bank T.res)) (c.resume st a)
      (y.regs (bank T.frontier)) := hout
  refine WP.of_execWithin hy ?_
  obtain ⟨F', hF'⟩ : ∃ F', y.regs (bank T.frontier) = F' := ⟨_, rfl⟩
  obtain ⟨q, hQ⟩ : ∃ q, y.regs (bank T.res) = q := ⟨_, rfl⟩
  rw [hF', hQ] at hout'
  rw [hF'] at hf₁ hf₂
  have gy : ∀ j : Fin (14 + T.r), j.val < 14 → y.regs j = x₁.regs j := fun j hj =>
    hframe j fun k => bank_ne hj
  wram_exec [hF', hQ]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y.mem := by subst hx₂; rfl
  have g₂ : ∀ j : Fin (14 + T.r), j ≠ frontier → j ≠ yp → x₂.regs j = y.regs j := by
    intro j hj₁ hj₂
    subst hx₂
    wram_simp
  have hyx : ∀ b < F, y.mem b = x.mem b := fun b hb => (hmem b hb).trans (by rw [em₁])
  have c₀ : ∀ j : Fin (14 + T.r), j.val < 14 → j ≠ yp → j ≠ fuel → j ≠ tmp → j ≠ stp →
      j ≠ sp → j ≠ frontier → x₂.regs j = x.regs j :=
    fun j hj a₁ a₂ a₃ a₄ a₅ a₆ => (g₂ j a₆ a₁).trans ((gy j hj).trans (g₁ j hj a₁ a₂ a₃ a₄ a₅))
  obtain ⟨z, hz, hzst, hzev, hzf₁, hzf₂, hzmem, hzregs⟩ :=
    pushYield_exec T hreq x₂ (F := F') (q := q) (k := k) (L := L) (y := c.resume st a)
      (by subst hx₂; wram_simp) (by subst hx₂; wram_simp)
      (by rw [g₂ fuel (by simp) (by simp), gy fuel (by simp), e_fuel]) hkfit
      (by rw [c₀ zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h0])
      (by rw [c₀ one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h1])
      (by rw [c₀ two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), h2])
      (by rw [c₀ three (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        h3])
      (by rw [em₂]; exact hout')
      (by
        rw [em₂, g₂ sp (by simp) (by simp), gy sp (by simp), e_sp]
        exact (hsL.mono_mem hyx).mono hf₁)
      (hfit.of_le (by omega))
  have hzx : ∀ b < F, z.mem b = x.mem b := fun b hb =>
    (hzmem b (by omega)).trans (by rw [em₂]; exact hyx b hb)
  have kz : ∀ j : Fin (14 + T.r), j ≠ tmp → j ≠ ptr → j ≠ stp → j ≠ sp → j ≠ frontier →
      j ≠ fuel → j ≠ tag → j ≠ yp → z.regs j = y.regs j := fun j a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ =>
    (hzregs j a₁ a₂ a₃ a₄ a₅ a₆ a₇).trans (g₂ j a₅ a₈)
  have kbank : ∀ i : Fin T.r, z.regs (bank i) = y.regs (bank i) := fun i =>
    kz (bank i) (bank_ne (by simp)) (bank_ne (by simp)) (bank_ne (by simp))
      (bank_ne (by simp)) (bank_ne (by simp)) (bank_ne (by simp)) (bank_ne (by simp))
      (bank_ne (by simp))
  have kdrv : ∀ j : Fin (14 + T.r), j.val < 14 → j ≠ tmp → j ≠ ptr → j ≠ stp → j ≠ sp →
      j ≠ frontier → j ≠ fuel → j ≠ tag → j ≠ yp → z.regs j = x.regs j :=
    fun j hj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ =>
      (kz j a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈).trans ((gy j hj).trans (g₁ j hj a₈ a₆ a₁ a₃ a₄))
  have zenv : z.regs (bank T.env) = x.regs (bank T.env) := by
    rw [kbank, hkeep T.env (by simp), e_env]
  have znone : z.regs pnone = x.regs pnone :=
    kdrv pnone (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)
  refine WP.of_execWithin hz ⟨by omega, ⟨hzst, hzev, ?_, ?_, ?_, ?_⟩, by omega, by omega, hzx,
    ?_⟩
  · rw [zenv]
    exact R.EnvAt.mono (R.EnvAt.mono_mem henv hzx) (by omega)
  · rw [znone]
    exact R.AnsAt.mono (R.AnsAt.mono_mem hnone hzx) (by omega)
  · rw [kbank, hkeep T.beta (by simp), e_beta]
  · rw [kbank, hkeep T.half (by simp), e_half]
  · exact ⟨kdrv zero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp),
      kdrv one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp),
      kdrv two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp),
      kdrv three (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), znone, zenv⟩

/-- **One step of the machine.** If the registers and memory represent a configuration `cfg`
that has not halted, the loop body leads to a representation of `gMachineStep c a₀ cfg`, within the
transition time `stepTime T w cfg` plus `32` instructions, allocating at most
`stepTime T w cfg + 3` cells. -/
theorem body_exec (T : GTransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (14 + T.r)) {cfg : Algorithm.GMachine.Config c.σ Q A}
    {F : ℕ} (hrep : Rep T a₀ w x cfg) (hF : x.regs frontier = F)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2) (h3 : x.regs three = 3)
    (hgo : goFlag cfg = 1) (hfit : Fits w (F + stepTime T w cfg + 3)) :
    ∃ z, ExecWithin w (body T) x z (stepTime T w cfg + 32) ∧
      Rep T a₀ w z (Algorithm.gMachineStep c a₀ cfg) ∧
      z.regs go = goFlag (Algorithm.gMachineStep c a₀ cfg) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + stepTime T w cfg + 3 ∧
      (∀ b < F, z.mem b = x.mem b) ∧ Keeps T x z := by
  obtain ⟨L, ev⟩ := cfg
  cases ev with
  | request k rq =>
    have hev : x.regs tag = 0 ∧ x.regs fuel = k ∧ Fits w k ∧
        T.ArgAt.At w x.mem (x.regs ptr) rq (x.regs frontier) := hrep.event
    obtain ⟨htag, hk, -, -⟩ := hev
    cases k with
    | zero =>
      have hstep : Algorithm.gMachineStep c a₀ ⟨L, .request 0 rq⟩ = ⟨L, .answer a₀⟩ := rfl
      have htime : stepTime T w ⟨L, .request 0 rq⟩ = 0 := rfl
      rw [hstep, htime]
      unfold body
      wram_exec [htag, h0, hk, h1]
      refine WP.name fun x' hx' => ?_
      have e0 : x'.regs zero = 0 := by subst hx'; wram_simp [h0]
      have e1 : x'.regs one = 1 := by subst hx'; wram_simp [h1]
      have hrep' : Rep T a₀ w x' ⟨L, .answer a₀⟩ := by
        obtain ⟨hst, -, henv, hnone, hbeta, hhalf⟩ := hrep
        have esp : x'.regs sp = x.regs sp := by subst hx'; wram_simp
        have efr : x'.regs frontier = x.regs frontier := by subst hx'; wram_simp
        have eenv : x'.regs (bank T.env) = x.regs (bank T.env) := by subst hx'; wram_simp
        have enone : x'.regs pnone = x.regs pnone := by subst hx'; wram_simp
        have etag : x'.regs tag = 1 := by subst hx'; wram_simp
        have eptr : x'.regs ptr = x.regs pnone := by subst hx'; wram_simp
        have em : x'.mem = x.mem := by subst hx'; rfl
        refine ⟨?_, ⟨etag, ?_⟩, ?_, ?_, ?_, ?_⟩
        · show MachineDriver.StackAt T.StateAt w x'.mem (x'.regs sp) L (x'.regs frontier)
          rw [em, esp, efr]
          exact hst
        · rw [em, eptr, efr]
          exact hnone
        · rw [em, eenv, efr]
          exact henv
        · rw [em, enone, efr]
          exact hnone
        · rw [← hbeta]; subst hx'; wram_simp
        · rw [← hhalf]; subst hx'; wram_simp
      refine WP.of_execWithin (setGo_exec T x' hrep' e0 e1) ⟨by omega, hrep'.set_go _, ?_, ?_, ?_,
        fun b hb => ?_, ?_⟩
      · wram_simp
      · subst hx'
        wram_simp [hF]
        omega
      · subst hx'
        wram_simp [hF]
        omega
      · subst hx'; wram_simp
      · refine Keeps.set_go ?_ _
        subst hx'
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp
    | succ k =>
      have hstep : Algorithm.gMachineStep c a₀ ⟨L, .request (k + 1) rq⟩ =
          Algorithm.GMachine.push (k + 1) L (c.start rq) := rfl
      have htime : stepTime T w ⟨L, .request (k + 1) rq⟩ = T.startTime w rq := rfl
      rw [hstep, htime]
      rw [htime] at hfit
      unfold body
      wram_exec [htag, h0, hk]
      obtain ⟨z, hz, hzrep, hzf₁, hzf₂, hzmem, hzkeep⟩ :=
        startStep_exec T hreq hw x hrep hF h0 h1 h2 h3 hfit
      refine WP.of_execWithin hz ?_
      refine WP.of_execWithin (setGo_exec T z hzrep (by rw [hzkeep.1, h0])
        (by rw [hzkeep.2.1, h1]))
        ⟨by omega, hzrep.set_go _, by wram_simp, ?_, ?_, fun b hb => ?_, hzkeep.set_go _⟩
      · wram_simp
        exact hzf₁
      · wram_simp
        exact hzf₂
      · wram_simp
        exact hzmem b hb
  | answer a =>
    cases L with
    | nil => exact absurd hgo (by simp [goFlag])
    | cons e L =>
      obtain ⟨k, st⟩ := e
      have htag : x.regs tag = 1 := hrep.event.1
      have hstep : Algorithm.gMachineStep c a₀ ⟨(k, st) :: L, .answer a⟩ =
          Algorithm.GMachine.push k L (c.resume st a) := rfl
      have htime : stepTime T w ⟨(k, st) :: L, .answer a⟩ = T.resumeTime w st a := rfl
      rw [hstep, htime]
      rw [htime] at hfit
      unfold body
      wram_exec [htag, h0]
      obtain ⟨z, hz, hzrep, hzf₁, hzf₂, hzmem, hzkeep⟩ :=
        resumeStep_exec T hreq hw x hrep hF h0 h1 h2 h3 hfit
      refine WP.of_execWithin hz ?_
      refine WP.of_execWithin (setGo_exec T z hzrep (by rw [hzkeep.1, h0])
        (by rw [hzkeep.2.1, h1]))
        ⟨by omega, hzrep.set_go _, by wram_simp, ?_, ?_, fun b hb => ?_, hzkeep.set_go _⟩
      · wram_simp
        exact hzf₁
      · wram_simp
        exact hzf₂
      · wram_simp
        exact hzmem b hb

/-! ### Halting -/

/-- A configuration with flag `0` has halted: an answer above the empty stack. -/
theorem eq_of_goFlag_ne_one {σ : Type} {cfg : Algorithm.GMachine.Config σ Q A}
    (h : goFlag cfg ≠ 1) : ∃ a, cfg = ⟨[], .answer a⟩ := by
  obtain ⟨L, ev⟩ := cfg
  cases ev with
  | request k rq => exact absurd rfl h
  | answer a =>
    cases L with
    | nil => exact ⟨a, rfl⟩
    | cons e L => exact absurd rfl h

/-- A run that outputs `a` after `gas` steps is in the halted configuration with answer `a`. -/
theorem iterate_eq_of_gMachineRun {gas : ℕ} {cfg : Algorithm.GMachine.Config c.σ Q A}
    {a : A} (h : Algorithm.gMachineRun c a₀ gas cfg = some a) :
    (Algorithm.gMachineStep c a₀)^[gas] cfg = ⟨[], .answer a⟩ := by
  unfold Algorithm.gMachineRun at h
  generalize (Algorithm.gMachineStep c a₀)^[gas] cfg = cfg' at h ⊢
  obtain ⟨L, ev⟩ := cfg'
  cases ev with
  | request k rq => cases L <;> simp [Algorithm.GMachine.Config.output] at h
  | answer a' =>
    cases L with
    | nil =>
      simp only [Algorithm.GMachine.Config.output, Option.some.injEq] at h
      rw [h]
    | cons e L => simp [Algorithm.GMachine.Config.output] at h

/-- Before a run halts, fewer steps than its length have been made: the halted configuration is
a fixed point of `gMachineStep`. -/
theorem lt_of_goFlag_eq_one {gas j : ℕ} {cfg : Algorithm.GMachine.Config c.σ Q A}
    {a : A} (hrun : (Algorithm.gMachineStep c a₀)^[gas] cfg = ⟨[], .answer a⟩)
    (hgo : goFlag ((Algorithm.gMachineStep c a₀)^[j] cfg) = 1) : j < gas := by
  by_contra hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hj)
  rw [Nat.add_comm, Function.iterate_add_apply, hrun,
    Function.iterate_fixed (f := Algorithm.gMachineStep c a₀) (x := ⟨[], .answer a⟩) rfl d] at hgo
  exact absurd hgo (by simp [goFlag])

/-! ### The machine loop -/

/-- **The invariant of the machine loop** after `j` steps from `cfg`, started from `x₀` with
frontier `f`. -/
structure LoopInv (T : GTransitionCode R c) (a₀ : A) (w f gas : ℕ)
    (cfg : Algorithm.GMachine.Config c.σ Q A)
    (x₀ : Data (14 + T.r)) (j : ℕ) (x : Data (14 + T.r)) : Prop where
  /-- The configuration after `j` steps is represented. -/
  rep : Rep T a₀ w x ((Algorithm.gMachineStep c a₀)^[j] cfg)
  /-- `go` is its flag. -/
  flag : x.regs go = goFlag ((Algorithm.gMachineStep c a₀)^[j] cfg)
  /-- At most `gas` steps were made. -/
  le_gas : j ≤ gas
  /-- The frontier only grew. -/
  lo : f ≤ x.regs frontier
  /-- The allocation of the first `j` steps is within its bound. -/
  hi : x.regs frontier ≤ f + prefixAlloc T a₀ w cfg j
  /-- Memory below `f` is unchanged. -/
  below : ∀ b < f, x.mem b = x₀.mem b
  /-- Constant `0`. -/
  c0 : x.regs zero = 0
  /-- Constant `1`. -/
  c1 : x.regs one = 1
  /-- Constant `2`. -/
  c2 : x.regs two = 2
  /-- Constant `3`. -/
  c3 : x.regs three = 3
  /-- `pnone` is unchanged. -/
  none_eq : x.regs pnone = x₀.regs pnone
  /-- The environment pointer is unchanged. -/
  env_eq : x.regs (bank T.env) = x₀.regs (bank T.env)

/-- **The machine loop simulates the run.** If the machine halts with the answer `a` within
`gas` steps from `cfg`, the loop, started from a representation of `cfg`, ends with a
representation of the halted configuration `⟨[], answer a⟩` within the potential plus two
instructions. -/
theorem loop_exec (T : GTransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (hw : 2 ≤ w) {f gas : ℕ} {cfg : Algorithm.GMachine.Config c.σ Q A}
    {a : A} (hrun : (Algorithm.gMachineStep c a₀)^[gas] cfg = ⟨[], .answer a⟩)
    (x₀ x : Data (14 + T.r)) (hx : LoopInv T a₀ w f gas cfg x₀ 0 x)
    (hfit : Fits w (f + alloc T a₀ w gas cfg)) :
    ∃ y, ExecWithin w (loop T) x y (potential T a₀ w gas cfg 0 + 2) ∧
      ∃ j, j ≤ gas ∧ LoopInv T a₀ w f gas cfg x₀ j y ∧
        (Algorithm.gMachineStep c a₀)^[j] cfg = ⟨[], .answer a⟩ := by
  have hbody : ∀ j (x : Data (14 + T.r)), LoopInv T a₀ w f gas cfg x₀ j x →
      (Cond.eq go one).Holds x → ∃ j' y t, ExecWithin w (body T) x y t ∧
        LoopInv T a₀ w f gas cfg x₀ j' y ∧ t + 2 + potential T a₀ w gas cfg j' ≤
          potential T a₀ w gas cfg j := by
    intro j x hx hc
    have hgo1 : goFlag ((Algorithm.gMachineStep c a₀)^[j] cfg) = 1 := by
      have h := hc
      simp only [Cond.holds_eq] at h
      rw [← hx.flag, h, hx.c1]
    have hj : j < gas := lt_of_goFlag_eq_one hrun hgo1
    have hpre : prefixAlloc T a₀ w cfg (j + 1) = prefixAlloc T a₀ w cfg j +
        (stepTime T w ((Algorithm.gMachineStep c a₀)^[j] cfg) + 3) := Finset.sum_range_succ _ _
    have hpre' := prefixAlloc_le_alloc T a₀ w cfg (j := j + 1) (gas := gas) (by omega)
    have hlo := hx.lo
    have hhi := hx.hi
    obtain ⟨z, hz, hzrep, hzgo, hzf₁, hzf₂, hzmem, hzkeep⟩ :=
      body_exec T hreq hw x (cfg := (Algorithm.gMachineStep c a₀)^[j] cfg) (F := x.regs frontier)
        hx.rep rfl hx.c0 hx.c1 hx.c2 hx.c3 hgo1 (hfit.of_le (by omega))
    obtain ⟨k0, k1, k2, k3, kn, ke⟩ := hzkeep
    have hstep : Algorithm.gMachineStep c a₀ ((Algorithm.gMachineStep c a₀)^[j] cfg) =
        (Algorithm.gMachineStep c a₀)^[j + 1] cfg := (Function.iterate_succ_apply' _ _ _).symm
    rw [hstep] at hzrep hzgo
    refine ⟨j + 1, z, stepTime T w ((Algorithm.gMachineStep c a₀)^[j] cfg) + 32, hz,
      ⟨hzrep, hzgo, by omega, by omega, by omega, fun b hb => ?_, by rw [k0, hx.c0],
        by rw [k1, hx.c1], by rw [k2, hx.c2], by rw [k3, hx.c3], by rw [kn, hx.none_eq],
        by rw [ke, hx.env_eq]⟩, ?_⟩
    · rw [hzmem b (by omega), hx.below b hb]
    · have hsplit := Finset.sum_eq_sum_Ico_succ_bot hj
        (fun i => stepTime T w ((Algorithm.gMachineStep c a₀)^[i] cfg) + 34)
      unfold potential
      omega
  obtain ⟨j, y, hy, hinv, hcond⟩ := ExecWithin.loop_potential_state
    (LoopInv T a₀ w f gas cfg x₀) (potential T a₀ w gas cfg) hbody hx
  refine ⟨y, hy, j, hinv.le_gas, hinv, ?_⟩
  have hflag : goFlag ((Algorithm.gMachineStep c a₀)^[j] cfg) ≠ 1 := by
    intro h
    apply hcond
    simp only [Cond.holds_eq]
    rw [hinv.flag, hinv.c1, h]
  obtain ⟨a', ha'⟩ := eq_of_goFlag_ne_one hflag
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hinv.le_gas
  have h' : (Algorithm.gMachineStep c a₀)^[gas] cfg = ⟨[], .answer a'⟩ := by
    rw [hd, Nat.add_comm, Function.iterate_add_apply, ha',
      Function.iterate_fixed (f := Algorithm.gMachineStep c a₀) (x := ⟨[], .answer a'⟩) rfl d]
  rw [hrun] at h'
  rw [ha', h']

/-! ### The driver -/

/-- **Refinement theorem of the stack driver.** Let `T` implement the transitions of the request
coroutine `c`, with requests issued in the representation of the arguments (`hreq`). If the
registers and memory below the frontier `f` represent a configuration `cfg` of the Level-F machine
(`Rep`), and the machine outputs `a` within `gas` steps (`gMachineRun c a₀ gas cfg = some a`), then the
driver halts with a pointer `ptr` to `a`, within `time T a₀ w gas cfg` instructions (the transition
time of the run plus `34 gas + 10`), allocating at most `alloc T a₀ w gas cfg` cells above `f` (the
transition time plus `3 gas`), with memory below `f` unchanged. -/
theorem exec (T : GTransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (14 + T.r)) {f gas : ℕ}
    {cfg : Algorithm.GMachine.Config c.σ Q A} {a : A}
    (hrun : Algorithm.gMachineRun c a₀ gas cfg = some a) (hrep : Rep T a₀ w x cfg)
    (hf : x.regs frontier = f) (hfit : Fits w (f + alloc T a₀ w gas cfg)) :
    ∃ y, ExecWithin w (program T) x y (time T a₀ w gas cfg) ∧
      R.AnsAt.At w y.mem (y.regs ptr) a (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc T a₀ w gas cfg ∧
      (∀ b < f, y.mem b = x.mem b) ∧ y.regs sp = 0 ∧ y.regs tag = 1 ∧
      y.regs pnone = x.regs pnone ∧ y.regs (bank T.env) = x.regs (bank T.env) ∧
      y.regs (bank T.beta) = radix w ∧ y.regs (bank T.half) = w / 2 := by
  have hit := iterate_eq_of_gMachineRun hrun
  have hf3 : Fits w 3 := by
    show 3 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have hf1 : Fits w 1 := hf3.of_le (by norm_num)
  have hf2 : Fits w 2 := hf3.of_le (by norm_num)
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hrep₁ : Rep T a₀ w x₁ cfg := by
    subst hx₁
    refine (((hrep.set ?_ ?_ ?_ ?_ ?_ ?_ ?_ 0).set ?_ ?_ ?_ ?_ ?_ ?_ ?_ 1).set ?_ ?_ ?_ ?_ ?_ ?_ ?_
      2).set ?_ ?_ ?_ ?_ ?_ ?_ ?_ 3 <;> simp
  have e0 : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have e1 : x₁.regs one = 1 := by subst hx₁; wram_simp
  have e2 : x₁.regs two = 2 := by subst hx₁; wram_simp
  have e3 : x₁.regs three = 3 := by subst hx₁; wram_simp
  have efr : x₁.regs frontier = f := by subst hx₁; wram_simp [hf]
  have enone : x₁.regs pnone = x.regs pnone := by subst hx₁; wram_simp
  have eenv : x₁.regs (bank T.env) = x.regs (bank T.env) := by subst hx₁; wram_simp
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  refine WP.of_execWithin (setGo_exec T x₁ hrep₁ e0 e1) ?_
  have hinv₀ : LoopInv T a₀ w f gas cfg x 0 (x₁.set go (goFlag cfg)) := by
    refine ⟨hrep₁.set_go _, by wram_simp; rfl, Nat.zero_le _, ?_, ?_, fun b hb => ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · wram_simp [efr]
      exact le_rfl
    · wram_simp [efr]
      simp [prefixAlloc]
    · wram_simp
      rw [em₁]
    · wram_simp [e0]
    · wram_simp [e1]
    · wram_simp [e2]
    · wram_simp [e3]
    · wram_simp [enone]
    · wram_simp [eenv]
  obtain ⟨y, hy, j, hj, hinv, hfin⟩ := loop_exec T hreq hw hit x _ hinv₀ hfit
  have hrepy := hinv.rep
  rw [hfin] at hrepy
  obtain ⟨hst, ⟨htag, hans⟩, -, -, hbeta, hhalf⟩ := hrepy
  have hpre := prefixAlloc_le_alloc T a₀ w cfg (gas := gas) hj
  have hhi := hinv.hi
  refine WP.of_execWithin hy ⟨?_, hans, hinv.lo, by omega, hinv.below, hst, htag, hinv.none_eq,
    hinv.env_eq, hbeta, hhalf⟩
  rw [potential_zero]
  unfold time
  omega

/-- **The driver as a contract**, in the shape `CitedRun` of `WordRAM/OracleContracts.lean`:
within `time T a₀ w gas cfg` instructions it reaches a pointer `ptr` to the answer `a`, the final
frontier lies in `[f, f + time]` (in fact below `f + alloc`), memory below `f` is unchanged, and
`pnone` and the bank's `env`, `beta`, `half` are preserved. -/
theorem exec_citedRun (T : GTransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (14 + T.r)) {f gas : ℕ}
    {cfg : Algorithm.GMachine.Config c.σ Q A} {a : A}
    (hrun : Algorithm.gMachineRun c a₀ gas cfg = some a) (hrep : Rep T a₀ w x cfg)
    (hf : x.regs frontier = f) (hfit : Fits w (f + alloc T a₀ w gas cfg)) :
    CitedRun w (program T) x frontier [pnone, bank T.env, bank T.beta, bank T.half] f
      (time T a₀ w gas cfg) fun y => R.AnsAt.At w y.mem (y.regs ptr) a (y.regs frontier) ∧
        y.regs frontier ≤ f + alloc T a₀ w gas cfg := by
  obtain ⟨y, hy, hans, hlo, hhi, hmem, -, -, hnone, henv, hbeta, hhalf⟩ :=
    exec T hreq hw x hrun hrep hf hfit
  have hat := alloc_le_time T a₀ w gas cfg
  refine ⟨y, hy, ⟨hans, hhi⟩, hlo, by omega, hmem, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact hnone
  · exact henv
  · rw [hbeta, hrep.beta]
  · rw [hhalf, hrep.half]

/-- `exec_citedRun` for the driver run on the registers chosen by an injective `g`; the
configuration is represented in the bank view `x.comap g`. -/
theorem exec_rename (T : GTransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {r' : ℕ} {g : Fin (14 + T.r) → Fin r'} (hg : g.Injective) {w : ℕ} (hw : 2 ≤ w)
    (x : Data r') {f gas : ℕ} {cfg : Algorithm.GMachine.Config c.σ Q A}
    {a : A} (hrun : Algorithm.gMachineRun c a₀ gas cfg = some a)
    (hrep : Rep T a₀ w (x.comap g) cfg) (hf : x.regs (g frontier) = f)
    (hfit : Fits w (f + alloc T a₀ w gas cfg)) :
    CitedRunIn g w (program T) x frontier [pnone, bank T.env, bank T.beta, bank T.half] f
      (time T a₀ w gas cfg) fun y => R.AnsAt.At w y.mem (y.regs ptr) a (y.regs frontier) ∧
        y.regs frontier ≤ f + alloc T a₀ w gas cfg :=
  (exec_citedRun T hreq hw (x.comap g) hrun hrep hf hfit).rename hg

/-! ### The running time as a sum over the executed calls -/

section Cost

variable {N : Q → ℕ} {step : (Q → A) → Q → A}

/-- The instruction bound `stepTime` of one step of the driver is the step cost for the bounds
`T.startTime w`, `T.resumeTime w` of the transition code. -/
theorem stepTime_eq_stepCost (T : GTransitionCode R c) (w : ℕ)
    (cfg : Algorithm.GMachine.Config c.σ Q A) :
    stepTime T w cfg = Algorithm.GMachine.stepCost (T.startTime w) (T.resumeTime w) cfg := by
  obtain ⟨L, ev⟩ := cfg
  cases ev with
  | request k r => cases k <;> rfl
  | answer a =>
    cases L with
    | nil => rfl
    | cons e L => rfl

/-- The transition time of the driver is the cost of the run for the bounds `T.startTime w`,
`T.resumeTime w`. -/
theorem transitionTime_eq_runCost (T : GTransitionCode R c) (a₀ : A) (w gas : ℕ)
    (cfg : Algorithm.GMachine.Config c.σ Q A) :
    transitionTime T a₀ w gas cfg =
      Algorithm.GMachine.runCost c a₀ (T.startTime w) (T.resumeTime w) gas cfg :=
  Finset.sum_congr rfl fun _ _ => stepTime_eq_stepCost T w _

/-- **The per-call decomposition of the transition time**: if `c` computes `step` (request bound
`N`), then from the request `r` with fuel `k` above any stack `st`, the transition time of the
`execTransitions c a₀ N step k r` steps of the simulation (`GMachine.iterate_request`) is the cost
`callCost … k r` of the executed call (its start, its resumes, and its child calls). -/
theorem transitionTime_request_eq_callCost (T : GTransitionCode R c) (a₀ : A)
    (hc : c.Computes step N) (w k : ℕ) (r : Q) (st : List (ℕ × c.σ)) :
    transitionTime T a₀ w (Algorithm.GMachine.execTransitions c a₀ N step k r)
        ⟨st, .request k r⟩ =
      Algorithm.GMachine.callCost c a₀ N step (T.startTime w) (T.resumeTime w) k r := by
  rw [transitionTime_eq_runCost]
  exact Algorithm.GMachine.runCost_request _ _ a₀ hc k r st

/-- **The transition time from the initial configuration**: with any gas at least
`execTransitions c a₀ N step k r`, the transition time of the run from `Config.init k r` is
`callCost … k r` (the halted configuration costs nothing). -/
theorem transitionTime_init_eq_callCost (T : GTransitionCode R c) (a₀ : A)
    (hc : c.Computes step N) (w k : ℕ) (r : Q) {gas : ℕ}
    (hgas : Algorithm.GMachine.execTransitions c a₀ N step k r ≤ gas) :
    transitionTime T a₀ w gas (Algorithm.GMachine.Config.init k r) =
      Algorithm.GMachine.callCost c a₀ N step (T.startTime w) (T.resumeTime w) k r := by
  rw [transitionTime_eq_runCost]
  exact Algorithm.GMachine.runCost_init_of_le _ _ a₀ hc k r hgas

/-- **The transition time under a uniform bound on the executed transitions**: if every executed
start (`ExecStart`) and resume (`ExecResume`) transition of the call of `r` with fuel `k` costs at
most `B`, the transition time from `Config.init k r` with gas at least `execTransitions` is at most
`execTransitions c a₀ N step k r · B`. -/
theorem transitionTime_init_le_of_exec (T : GTransitionCode R c) (a₀ : A)
    (hc : c.Computes step N) (w : ℕ) {k : ℕ} {r : Q} {gas B : ℕ}
    (hgas : Algorithm.GMachine.execTransitions c a₀ N step k r ≤ gas)
    (hstart : ∀ r', Algorithm.GMachine.ExecStart c a₀ N step k r r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, Algorithm.GMachine.ExecResume c a₀ N step k r r'' s a →
      T.resumeTime w s a ≤ B) :
    transitionTime T a₀ w gas (Algorithm.GMachine.Config.init k r) ≤
      Algorithm.GMachine.execTransitions c a₀ N step k r * B := by
  rw [transitionTime_init_eq_callCost T a₀ hc w k r hgas]
  exact Algorithm.GMachine.callCost_le (T.startTime w) (T.resumeTime w) hstart hresume

/-- **The running time of the driver under a uniform bound on the executed transitions**: if every
executed start and resume transition of the call of `r` with fuel `k` costs at most `B`, then for
every gas at least `2 · execNodes` (`2 ·` the number of executed calls), the driver started on
`Config.init k r` runs within `gas (B + 34) + 10` instructions. -/
theorem time_init_le_of_exec (T : GTransitionCode R c) (a₀ : A) (hc : c.Computes step N)
    (w : ℕ) {k : ℕ} {r : Q} {gas B : ℕ}
    (hgas : 2 * Algorithm.GMachine.execNodes c a₀ N step k r ≤ gas)
    (hstart : ∀ r', Algorithm.GMachine.ExecStart c a₀ N step k r r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, Algorithm.GMachine.ExecResume c a₀ N step k r r'' s a →
      T.resumeTime w s a ≤ B) :
    time T a₀ w gas (Algorithm.GMachine.Config.init k r) ≤ gas * (B + 34) + 10 := by
  have he := Algorithm.GMachine.execTransitions_add_one c a₀ N step k r
  have hE : Algorithm.GMachine.execTransitions c a₀ N step k r ≤ gas := by omega
  have h1 := transitionTime_init_le_of_exec T a₀ hc w hE hstart hresume
  have h2 : Algorithm.GMachine.execTransitions c a₀ N step k r * B ≤ gas * B :=
    Nat.mul_le_mul_right B hE
  unfold time
  rw [Nat.mul_add]
  omega

/-- **The cells allocated by the driver under a uniform bound on the executed transitions**: at
most `gas (B + 3)` for every gas at least `2 · execNodes`. -/
theorem alloc_init_le_of_exec (T : GTransitionCode R c) (a₀ : A) (hc : c.Computes step N)
    (w : ℕ) {k : ℕ} {r : Q} {gas B : ℕ}
    (hgas : 2 * Algorithm.GMachine.execNodes c a₀ N step k r ≤ gas)
    (hstart : ∀ r', Algorithm.GMachine.ExecStart c a₀ N step k r r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, Algorithm.GMachine.ExecResume c a₀ N step k r r'' s a →
      T.resumeTime w s a ≤ B) :
    alloc T a₀ w gas (Algorithm.GMachine.Config.init k r) ≤ gas * (B + 3) := by
  have he := Algorithm.GMachine.execTransitions_add_one c a₀ N step k r
  have hE : Algorithm.GMachine.execTransitions c a₀ N step k r ≤ gas := by omega
  have h1 := transitionTime_init_le_of_exec T a₀ hc w hE hstart hresume
  have h2 : Algorithm.GMachine.execTransitions c a₀ N step k r * B ≤ gas * B :=
    Nat.mul_le_mul_right B hE
  unfold alloc
  rw [Nat.mul_add]
  omega

/-- **The running time of the driver at gas `2 · nodes`**: if every executed start and resume
transition of the call of `r` with fuel `k` costs at most `B`, the driver run with gas
`2 · execNodes c a₀ N step k r` (twice the number of executed calls) from `Config.init k r` takes at
most `2 · execNodes c a₀ N step k r · (B + 34) + 10` instructions. -/
theorem time_init_nodes_le_of_exec (T : GTransitionCode R c) (a₀ : A) (hc : c.Computes step N)
    (w : ℕ) {k : ℕ} {r : Q} {B : ℕ}
    (hstart : ∀ r', Algorithm.GMachine.ExecStart c a₀ N step k r r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, Algorithm.GMachine.ExecResume c a₀ N step k r r'' s a →
      T.resumeTime w s a ≤ B) :
    time T a₀ w (2 * Algorithm.GMachine.execNodes c a₀ N step k r)
        (Algorithm.GMachine.Config.init k r) ≤
      2 * Algorithm.GMachine.execNodes c a₀ N step k r * (B + 34) + 10 :=
  time_init_le_of_exec T a₀ hc w le_rfl hstart hresume

/-- **The cells allocated by the driver at gas `2 · nodes`**: under the hypotheses of
`time_init_nodes_le_of_exec`, at most `2 · execNodes c a₀ N step k r · (B + 3)`. -/
theorem alloc_init_nodes_le_of_exec (T : GTransitionCode R c) (a₀ : A) (hc : c.Computes step N)
    (w : ℕ) {k : ℕ} {r : Q} {B : ℕ}
    (hstart : ∀ r', Algorithm.GMachine.ExecStart c a₀ N step k r r' → T.startTime w r' ≤ B)
    (hresume : ∀ r'' s a, Algorithm.GMachine.ExecResume c a₀ N step k r r'' s a →
      T.resumeTime w s a ≤ B) :
    alloc T a₀ w (2 * Algorithm.GMachine.execNodes c a₀ N step k r)
        (Algorithm.GMachine.Config.init k r) ≤
      2 * Algorithm.GMachine.execNodes c a₀ N step k r * (B + 3) :=
  alloc_init_le_of_exec T a₀ hc w le_rfl hstart hresume

end Cost

/-! ### The program depends only on the code part -/

section Indep

/-- The trivial representation: every memory holds every value. -/
def gTrueRep (V : Type) : MemRep V :=
  ⟨fun _ _ _ _ _ => True, fun _ _ => trivial, fun _ _ => trivial⟩

/-- The empty environment representation: no memory holds an environment. -/
def gVoidEnv : MemRep Unit :=
  ⟨fun _ _ _ _ _ => False, fun h _ => h, fun h _ => h⟩

/-- **The reference representations**: unit requests and answers, and the empty environment, so
that every transition contract is vacuous. -/
def gRefRep : GCoRep Unit Unit :=
  ⟨gTrueRep Unit, gTrueRep Unit, gVoidEnv⟩

/-- The reference coroutine: it answers at once. -/
def gRefCo : Algorithm.GStepCo Unit Unit Unit :=
  ⟨Unit, fun _ => .done (), fun _ _ => .done ()⟩

/-- **A transition code with a given code part** for the reference instance: its contracts are
vacuous (no memory holds the environment). -/
def gRefCode (D : GCodeData) : GTransitionCode gRefRep gRefCo where
  ArgAt := gTrueRep Unit
  StateAt := gTrueRep gRefCo.σ
  r := D.r
  startCode := D.startCode
  resumeCode := D.resumeCode
  pa := D.pa
  pb := D.pb
  env := D.env
  beta := D.beta
  half := D.half
  frontier := D.frontier
  res := D.res
  roles_nodup := D.roles_nodup
  startTime := fun _ _ => 0
  resumeTime := fun _ _ _ => 0
  exec_start := by
    intro _ _ _ _ _ _ _ _ henv
    exact henv.elim
  exec_resume := by
    intro _ _ _ _ _ _ _ _ _ henv
    exact henv.elim

/-- The code part of `gRefCode D` is `D`. -/
theorem codeData_gRefCode (D : GCodeData) : (gRefCode D).codeData = D :=
  rfl

/-- **The driver depends only on the code part of its transition code** (the rule "one fixed
program"): `program T` is the driver of the reference transition code with the code part of `T`,
whatever the types, the representations, the contracts and the instance. -/
theorem program_eq_codeData (T : GTransitionCode R c) :
    program T = program (gRefCode T.codeData) :=
  rfl

end Indep

end GMachineDriver

end SingleExponentialLIP.WordRAM
