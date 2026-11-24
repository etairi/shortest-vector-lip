import SingleExponentialLIP.Algorithm.Machine
import SingleExponentialLIP.WordRAM.OracleContracts
import CslibFrontier.Computability.WordRAM.GhostLoop

/-!
# The word-RAM stack driver of the recursion

The recursion of Algorithm 1.1 and `Shell_D` (`latticeF`/`shellF`, Proposition 2) runs on the
Level-F machine of `Algorithm/Machine.lean`: a configuration is a stack of suspended frames
`(fuel, state)` and an event (`request k r` or `answer a`), and `machineStep c` makes one step for
a request coroutine `c` (`Algorithm/Coroutine.lean`). The running-time bound (Theorem 3) needs one
fixed word-RAM program for all inputs, so this module implements that machine on the word RAM
(design: `docs/WORDRAM_DESIGN.md`, "Recursion on the word RAM"), generically in the transitions:
they are given as word-RAM code with contracts (`TransitionCode`), and the driver runs them in a
register bank. The concrete steps (the lattice step, Steps 3, 4 and 5 of `Shell_D`) supply
instances later.

## The interface

* `MemRep V`: a memory representation `At w m p v f` of the values of type `V` ("at width `w`,
  the memory `m` holds `v` at `p`, using cells below `f`"), with the two frame lemmas of the
  allocation discipline, `mono_mem` and `mono`, as for `NatAt`, `RatAt`, ….
* `CoRep n n'`: the representations shared by all transitions: requests `ReqAt`, answers `AnsAt`,
  and an environment `EnvAt` (data read by every transition and never changed, such as the Gram
  matrices).
* `YieldAt R S w m p y f`: the outcome `y` of a transition as a tagged record at `p`:
  `[0, →r, →s]` for `call r s` and `[1, →a]` for `done a`.
* `TransitionCode R c` for a coroutine `c : StepCo α n n'`: representations `ArgAt` of the
  arguments and `StateAt` of the suspended states, a register file with the roles `pa`, `pb`, `env`,
  `beta`, `half`, `frontier`, `res`, and two programs. `startCode` writes the record of
  `c.start a` within `startTime w a` instructions; `resumeCode` writes the record of
  `c.resume s a` within `resumeTime w s a` instructions. Both contracts have the shape `CitedRun`
  of `WordRAM/OracleContracts.lean`: memory below the initial frontier `f` unchanged, final
  frontier in `[f, f + T]`, `env`, `beta`, `half` preserved, and the single width hypothesis
  `Fits w (f + T)`.

## The driver (`MachineDriver`)

The registers `frontier, sp, tag, fuel, ptr, pnone, go, zero, one, two, three, yp, tmp, stp` are
`0–13`; register `i` of the transition codes is `14 + i` (`bank`). The stack is a linked list of
three-cell frames `[fuel, →state, →next]`, the top at `sp` and `0` for the empty stack
(`StackAt`). Frames are allocated at the frontier and never freed, which keeps the allocation
discipline: memory below the frontier is never written. The event is in `tag`, `fuel`, `ptr`
(`EventAt`), and `pnone` points to a representation of the answer `none`, which answers requests
with fuel `0`. `Rep T w x cfg` states that the registers and memory of `x` represent the
configuration `cfg`. `program T` sets the constants and runs one loop. Its body (`body T`)
implements `machineStep` exactly:

* a request with fuel `0` is answered `none`;
* a request with fuel `k + 1` runs `startCode` (`startStep`);
* an answer above a frame `(k, s)` pops the frame and runs `resumeCode` (`resumeStep`);
* both continue with `pushYield`, which pushes the frame and starts the new request with fuel
  `k - 1` on `call r s`, or returns the answer on `done a` (`Machine.push`);
* an answer above the empty stack halts the loop.

## Main results

* `MachineDriver.body_exec`: one iteration of the loop refines one `machineStep`, within the
  time `stepTime` of the transition it runs plus `32` instructions.
* `MachineDriver.exec`, the **refinement theorem**: if the registers and memory below the
  frontier `f` represent `cfg` and `machineRun c gas cfg = some a`, the driver halts with a
  pointer `ptr` to `a`. It runs within `time T w gas cfg = transitionTime T w gas cfg + 34 gas + 10`
  instructions, where `transitionTime T w gas cfg = Σ_{i < gas} stepTime T w ((machineStep c)^[i]
  cfg)`. The final frontier lies in `[f, f + alloc T w gas cfg]` with
  `alloc T w gas cfg = transitionTime T w gas cfg + 3 gas`, and memory below `f` is unchanged.
  `exec_citedRun` and `exec_rename` state the same as a `CitedRun` contract, also in a register
  bank.
* `MachineDriver.transitionTime_le`, `time_le`, `alloc_le`: with a bound `B` on every transition
  along the run, `time ≤ gas (B + 34) + 10` and `alloc ≤ gas (B + 3)`.

## Notes

* The Level-F machine needs no change: its unbounded stack is a persistent linked list in memory,
  whose growth is paid by the term `3 gas` of `alloc`.
* Fuels must fit a word (`Fits w k` in `StackAt` and `EventAt`); along a run they never increase.
* The requests issued by the transitions are handed to `startCode` unchanged, so the driver assumes
  that `ReqAt` implies `ArgAt` (hypothesis `hreq`; for a coroutine on requests, `ArgAt` can be
  `ReqAt` itself).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

/-! ### Memory representations -/

/-- A memory representation of the values of type `V`: `At w m p v f` says that at width `w`
the memory `m` holds `v` at the address `p`, reading only cells below the bound `f`. The two frame
properties are those the allocation discipline needs. -/
structure MemRep (V : Type*) where
  /-- The memory `m` holds `v` at `p`, below `f`, at width `w`. -/
  At : ℕ → (ℕ → ℕ) → ℕ → V → ℕ → Prop
  /-- **Frame.** The representation stays valid when memory below the bound is unchanged. -/
  mono_mem : ∀ {w : ℕ} {m m' : ℕ → ℕ} {p : ℕ} {v : V} {f : ℕ}, At w m p v f →
    (∀ a < f, m' a = m a) → At w m' p v f
  /-- Raising the bound keeps the representation valid. -/
  mono : ∀ {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {v : V} {f f' : ℕ}, At w m p v f → f ≤ f' →
    At w m p v f'

variable {n n' : ℕ}

/-- The representations shared by all transitions of the recursion: requests, answers, and the
environment (data read by every transition and never changed, such as the Gram matrices). -/
structure CoRep (n n' : ℕ) where
  /-- Requests. -/
  ReqAt : MemRep (Algorithm.Req n n')
  /-- Answers. -/
  AnsAt : MemRep (Algorithm.Ans n n')
  /-- The environment. -/
  EnvAt : MemRep Unit

/-- **The outcome of a transition** as a tagged record at `p`: `call r s` is `[0, →r, →s]` with a
pointer to the request `r` and a pointer to the suspended state `s`; `done a` is `[1, →a]`. -/
def YieldAt (R : CoRep n n') {σ : Type} (S : MemRep σ) (w : ℕ) (m : ℕ → ℕ) (p : ℕ) :
    Algorithm.Yield σ n n' → ℕ → Prop
  | .call rq st, f => p + 2 < f ∧ m p = 0 ∧ R.ReqAt.At w m (m (p + 1)) rq f ∧
      S.At w m (m (p + 2)) st f
  | .done a, f => p + 1 < f ∧ m p = 1 ∧ R.AnsAt.At w m (m (p + 1)) a f

namespace YieldAt

variable {R : CoRep n n'} {σ : Type} {S : MemRep σ} {w : ℕ} {m m' : ℕ → ℕ} {p f : ℕ}

/-- **Frame.** An outcome record stays valid when memory below the bound is unchanged. -/
theorem mono_mem {y : Algorithm.Yield σ n n'} (h : YieldAt R S w m p y f)
    (hm : ∀ a < f, m' a = m a) : YieldAt R S w m' p y f := by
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
theorem mono {y : Algorithm.Yield σ n n'} {f' : ℕ} (h : YieldAt R S w m p y f) (hf : f ≤ f') :
    YieldAt R S w m p y f' := by
  cases y with
  | call rq st =>
    obtain ⟨hp, h0, hr, hs⟩ := h
    exact ⟨by omega, h0, R.ReqAt.mono hr hf, S.mono hs hf⟩
  | done a =>
    obtain ⟨hp, h1, ha⟩ := h
    exact ⟨by omega, h1, R.AnsAt.mono ha hf⟩

end YieldAt

/-! ### Transition codes -/

/-- **Word-RAM code for the transitions of a coroutine** `c : StepCo α n n'`, with the requests,
answers and environment represented by `R`. It consists of representations `ArgAt` of the
arguments and `StateAt` of the suspended states, a register file `Fin r` with distinct roles, and
two programs with contracts in the shape `CitedRun` of `WordRAM/OracleContracts.lean`:

* `startCode`, from a pointer `pa` to arguments `a`, writes the outcome `c.start a` as a record
  (`YieldAt`) and puts its address in `res`, within `startTime w a` instructions;
* `resumeCode`, from a pointer `pa` to a state `s` and a pointer `pb` to an answer `a`, does the
  same for `c.resume s a` within `resumeTime w s a` instructions.

Both read `radix w` in `beta`, `w / 2` in `half` and the environment at the pointer in `env`, all
preserved, never write memory below the initial frontier `f`, and leave the frontier in
`[f, f + T]`; the outcome may share data below `f`. -/
structure TransitionCode (R : CoRep n n') {α : Type} (c : Algorithm.StepCo α n n') where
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
  /-- Output: a pointer to the outcome record (`YieldAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pa, pb, env, beta, half, frontier, res].Nodup
  /-- The instruction bound of `startCode`. -/
  startTime : ℕ → α → ℕ
  /-- The instruction bound of `resumeCode`. -/
  resumeTime : ℕ → c.σ → Algorithm.Ans n n' → ℕ
  /-- The contract of `startCode`. -/
  exec_start : ∀ {w : ℕ} (x : Data r) {f : ℕ} {a : α}, 2 ≤ w → x.regs beta = radix w →
    x.regs half = w / 2 → x.regs frontier = f → R.EnvAt.At w x.mem (x.regs env) () f →
    ArgAt.At w x.mem (x.regs pa) a f → Fits w (f + startTime w a) →
    CitedRun w startCode x frontier [env, beta, half] f (startTime w a)
      fun y => YieldAt R StateAt w y.mem (y.regs res) (c.start a) (y.regs frontier)
  /-- The contract of `resumeCode`. -/
  exec_resume : ∀ {w : ℕ} (x : Data r) {f : ℕ} {st : c.σ} {a : Algorithm.Ans n n'}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    R.EnvAt.At w x.mem (x.regs env) () f → StateAt.At w x.mem (x.regs pa) st f →
    R.AnsAt.At w x.mem (x.regs pb) a f → Fits w (f + resumeTime w st a) →
    CitedRun w resumeCode x frontier [env, beta, half] f (resumeTime w st a)
      fun y => YieldAt R StateAt w y.mem (y.regs res) (c.resume st a) (y.regs frontier)

namespace TransitionCode

variable {R : CoRep n n'} {α : Type} {c : Algorithm.StepCo α n n'}

/-- The register roles of a transition code are distinct. -/
theorem roles_ne (T : TransitionCode R c) :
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
theorem exec_start_rename (T : TransitionCode R c) {r' : ℕ} {g : Fin T.r → Fin r'}
    (hg : g.Injective) {w : ℕ} (x : Data r') {f : ℕ} {a : α} (hw : 2 ≤ w)
    (hbeta : x.regs (g T.beta) = radix w) (hhalf : x.regs (g T.half) = w / 2)
    (hf : x.regs (g T.frontier) = f) (henv : R.EnvAt.At w x.mem (x.regs (g T.env)) () f)
    (harg : T.ArgAt.At w x.mem (x.regs (g T.pa)) a f) (hfit : Fits w (f + T.startTime w a)) :
    CitedRunIn g w T.startCode x T.frontier [T.env, T.beta, T.half] f (T.startTime w a)
      fun y => YieldAt R T.StateAt w y.mem (y.regs T.res) (c.start a) (y.regs T.frontier) :=
  (T.exec_start (x.comap g) hw hbeta hhalf hf henv harg hfit).rename hg

/-- `exec_resume` for the resume code run on the registers chosen by an injective `g`. -/
theorem exec_resume_rename (T : TransitionCode R c) {r' : ℕ} {g : Fin T.r → Fin r'}
    (hg : g.Injective) {w : ℕ} (x : Data r') {f : ℕ} {st : c.σ} {a : Algorithm.Ans n n'}
    (hw : 2 ≤ w) (hbeta : x.regs (g T.beta) = radix w) (hhalf : x.regs (g T.half) = w / 2)
    (hf : x.regs (g T.frontier) = f) (henv : R.EnvAt.At w x.mem (x.regs (g T.env)) () f)
    (hst : T.StateAt.At w x.mem (x.regs (g T.pa)) st f)
    (hans : R.AnsAt.At w x.mem (x.regs (g T.pb)) a f)
    (hfit : Fits w (f + T.resumeTime w st a)) :
    CitedRunIn g w T.resumeCode x T.frontier [T.env, T.beta, T.half] f (T.resumeTime w st a)
      fun y => YieldAt R T.StateAt w y.mem (y.regs T.res) (c.resume st a) (y.regs T.frontier) :=
  (T.exec_resume (x.comap g) hw hbeta hhalf hf henv hst hans hfit).rename hg

end TransitionCode

namespace MachineDriver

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
/-- The address of the answer `none` (preserved). -/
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

variable {R : CoRep n n'} {c : Algorithm.StepCo (Algorithm.Req n n') n n'}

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
def startStep (T : TransitionCode R c) : Code .standard (14 + T.r) := ram[
  ⟪.op (.copy (bank T.pa) ptr)⟫; ⟪.op (.copy (bank T.frontier) frontier)⟫;
  ⟪T.startCode.rename bank⟫;
  ⟪.op (.copy frontier (bank T.frontier))⟫; ⟪.op (.copy yp (bank T.res))⟫; ⟪pushYield⟫ ]

/-- Pop the top frame, resume its state with the answer of the event (the resume code of `T`),
then handle the outcome. -/
def resumeStep (T : TransitionCode R c) : Code .standard (14 + T.r) := ram[
  yp ← sp; fuel ← *yp; tmp ← yp + one; stp ← *tmp; tmp ← yp + two; sp ← *tmp;
  ⟪.op (.copy (bank T.pa) stp)⟫; ⟪.op (.copy (bank T.pb) ptr)⟫;
  ⟪.op (.copy (bank T.frontier) frontier)⟫; ⟪T.resumeCode.rename bank⟫;
  ⟪.op (.copy frontier (bank T.frontier))⟫; ⟪.op (.copy yp (bank T.res))⟫; ⟪pushYield⟫ ]

/-- Set `go` to `0` if the machine has halted (an answer event above the empty stack), and to
`1` otherwise. -/
def setGo : Code .standard (14 + r) := ram[
  if tag = one then [ if sp = zero then [ go ← zero ] else [ go ← one ] ] else [ go ← one ] ]

/-- **One step of the machine** (`machineStep`): a request with fuel `0` is answered `none`; a
request with positive fuel is started; an answer is returned to the top frame. -/
def body (T : TransitionCode R c) : Code .standard (14 + T.r) := ram[
  if tag = zero then [ if fuel = zero then [ ptr ← pnone; tag ← one ] else [ ⟪startStep T⟫ ] ]
  else [ ⟪resumeStep T⟫ ];
  ⟪setGo⟫ ]

/-- The machine loop: one step while the machine has not halted. -/
def loop (T : TransitionCode R c) : Code .standard (14 + T.r) := .loop (.eq go one) (body T)

/-- **The driver**: set the constants, then run the machine loop. -/
def program (T : TransitionCode R c) : Code .standard (14 + T.r) := ram[
  zero ← #0; one ← #1; two ← #2; three ← #3; ⟪setGo⟫; ⟪loop T⟫ ]

/-! ### Representation of a configuration -/

/-- **The stack** of suspended frames `(fuel, state)` as a linked list of three-cell frames
`[fuel, →state, →next]` at `p`, the top first; the empty stack is the address `0`. -/
def StackAt {σ : Type} (S : MemRep σ) (w : ℕ) (m : ℕ → ℕ) : ℕ → List (ℕ × σ) → ℕ → Prop
  | p, [], _ => p = 0
  | p, (k, st) :: rest, f => 0 < p ∧ p + 2 < f ∧ m p = k ∧ Fits w k ∧
      S.At w m (m (p + 1)) st f ∧ StackAt S w m (m (p + 2)) rest f

section StackAt

variable {σ : Type} {S : MemRep σ} {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

/-- **Frame.** A stack below `f` stays valid when memory below `f` is unchanged. -/
theorem StackAt.mono_mem {p : ℕ} {L : List (ℕ × σ)} (h : StackAt S w m p L f)
    (hm : ∀ a < f, m' a = m a) : StackAt S w m' p L f := by
  induction L generalizing p with
  | nil => exact h
  | cons e L ih =>
    obtain ⟨k, st⟩ := e
    obtain ⟨hp, hpf, hk, hfit, hs, hL⟩ := h
    refine ⟨hp, hpf, by rw [hm p (by omega), hk], hfit, ?_, ?_⟩
    · rw [hm (p + 1) (by omega)]
      exact S.mono_mem hs hm
    · rw [hm (p + 2) hpf]
      exact ih hL

/-- Raising the bound keeps a stack valid. -/
theorem StackAt.mono {p f' : ℕ} {L : List (ℕ × σ)} (h : StackAt S w m p L f) (hf : f ≤ f') :
    StackAt S w m p L f' := by
  induction L generalizing p with
  | nil => exact h
  | cons e L ih =>
    obtain ⟨k, st⟩ := e
    obtain ⟨hp, hpf, hk, hfit, hs, hL⟩ := h
    exact ⟨hp, by omega, hk, hfit, S.mono hs hf, ih hL⟩

/-- The stack is empty exactly when its address is `0`. -/
theorem StackAt.eq_zero_iff {p : ℕ} {L : List (ℕ × σ)} (h : StackAt S w m p L f) :
    p = 0 ↔ L = [] := by
  cases L with
  | nil => exact ⟨fun _ => rfl, fun _ => h⟩
  | cons e L =>
    obtain ⟨k, st⟩ := e
    obtain ⟨hp, -⟩ := h
    exact ⟨fun h0 => by omega, fun h0 => by cases h0⟩

end StackAt

/-- **The event** in the registers: a request `request k r` is `tag = 0`, `fuel = k` and a
pointer `ptr` to `r` (in the argument representation of `T`); an answer `answer a` is `tag = 1`
and a pointer `ptr` to `a`. -/
def EventAt (T : TransitionCode R c) (w : ℕ) (x : Data (14 + T.r)) :
    Algorithm.Machine.Event n n' → Prop
  | .request k rq => x.regs tag = 0 ∧ x.regs fuel = k ∧ Fits w k ∧
      T.ArgAt.At w x.mem (x.regs ptr) rq (x.regs frontier)
  | .answer a => x.regs tag = 1 ∧ R.AnsAt.At w x.mem (x.regs ptr) a (x.regs frontier)

/-- **The registers and the memory represent the configuration `cfg`**, below the frontier:
the stack at `sp`, the event in `tag`, `fuel`, `ptr`, the environment at the pointer in the
bank's `env`, the answer `none` at `pnone`, and `radix w`, `w / 2` in the bank's `beta`, `half`. -/
structure Rep (T : TransitionCode R c) (w : ℕ) (x : Data (14 + T.r))
    (cfg : Algorithm.Machine.Config c.σ n n') : Prop where
  /-- The stack of suspended frames at `sp`. -/
  stack : StackAt T.StateAt w x.mem (x.regs sp) cfg.stack (x.regs frontier)
  /-- The event in `tag`, `fuel`, `ptr`. -/
  event : EventAt T w x cfg.event
  /-- The environment at the pointer in the bank's `env`. -/
  env : R.EnvAt.At w x.mem (x.regs (bank T.env)) () (x.regs frontier)
  /-- The answer `none` at `pnone`. -/
  ans_none : R.AnsAt.At w x.mem (x.regs pnone) none (x.regs frontier)
  /-- The bank's `beta` holds `radix w`. -/
  beta : x.regs (bank T.beta) = radix w
  /-- The bank's `half` holds `w / 2`. -/
  half : x.regs (bank T.half) = w / 2

/-- `0` for a halted configuration (an answer above the empty stack), `1` otherwise. -/
def goFlag {σ : Type} (cfg : Algorithm.Machine.Config σ n n') : ℕ :=
  match cfg.event with
  | .request _ _ => 1
  | .answer _ =>
    match cfg.stack with
    | [] => 0
    | _ :: _ => 1

/-- **The initial configuration** `Config.init k r` (the request `r` with fuel `k` above the empty
stack) is represented by `sp = 0`, `tag = 0`, `fuel = k` and a pointer `ptr` to `r`. -/
theorem Rep.init (T : TransitionCode R c) {w : ℕ} {x : Data (14 + T.r)} {k : ℕ}
    {rq : Algorithm.Req n n'} (hsp : x.regs sp = 0) (htag : x.regs tag = 0)
    (hfuel : x.regs fuel = k) (hk : Fits w k)
    (harg : T.ArgAt.At w x.mem (x.regs ptr) rq (x.regs frontier))
    (henv : R.EnvAt.At w x.mem (x.regs (bank T.env)) () (x.regs frontier))
    (hnone : R.AnsAt.At w x.mem (x.regs pnone) none (x.regs frontier))
    (hbeta : x.regs (bank T.beta) = radix w) (hhalf : x.regs (bank T.half) = w / 2) :
    Rep T w x (Algorithm.Machine.Config.init k rq) :=
  ⟨hsp, ⟨htag, hfuel, hk, harg⟩, henv, hnone, hbeta, hhalf⟩

/-- The registers a step of the driver leaves unchanged: the constants, `pnone` and the
environment pointer. -/
def Keeps (T : TransitionCode R c) (x z : Data (14 + T.r)) : Prop :=
  z.regs zero = x.regs zero ∧ z.regs one = x.regs one ∧ z.regs two = x.regs two ∧
    z.regs three = x.regs three ∧ z.regs pnone = x.regs pnone ∧
    z.regs (bank T.env) = x.regs (bank T.env)

/-- Writing a driver register that the representation does not read keeps it. -/
theorem Rep.set {T : TransitionCode R c} {w : ℕ} {x : Data (14 + T.r)}
    {cfg : Algorithm.Machine.Config c.σ n n'} (h : Rep T w x cfg) {i : Fin (14 + T.r)}
    (hi : i.val < 14) (a₁ : i ≠ sp) (a₂ : i ≠ tag) (a₃ : i ≠ fuel) (a₄ : i ≠ ptr)
    (a₅ : i ≠ frontier) (a₆ : i ≠ pnone) (v : ℕ) : Rep T w (x.set i v) cfg := by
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
  · show StackAt T.StateAt w x.mem _ L _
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
  · show R.AnsAt.At w x.mem _ none _
    rw [enone, efr]
    exact hnone
  · rw [← hbeta]
    wram_simp
  · rw [← hhalf]
    wram_simp

/-- Setting `go` keeps the representation. -/
theorem Rep.set_go {T : TransitionCode R c} {w : ℕ} {x : Data (14 + T.r)}
    {cfg : Algorithm.Machine.Config c.σ n n'} (h : Rep T w x cfg) (v : ℕ) :
    Rep T w (x.set go v) cfg :=
  h.set (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) v

/-- Setting `go` keeps the preserved registers. -/
theorem Keeps.set_go {T : TransitionCode R c} {x z : Data (14 + T.r)} (h : Keeps T x z)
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
def stepTime (T : TransitionCode R c) (w : ℕ) (cfg : Algorithm.Machine.Config c.σ n n') : ℕ :=
  match cfg.event with
  | .request 0 _ => 0
  | .request (_ + 1) rq => T.startTime w rq
  | .answer a =>
    match cfg.stack with
    | [] => 0
    | (_, st) :: _ => T.resumeTime w st a

/-- A request with fuel `0` runs no transition. -/
@[simp]
theorem stepTime_request_zero (T : TransitionCode R c) (w : ℕ) (L : List (ℕ × c.σ))
    (rq : Algorithm.Req n n') : stepTime T w ⟨L, .request 0 rq⟩ = 0 := rfl

/-- A request with positive fuel runs the start code. -/
@[simp]
theorem stepTime_request_succ (T : TransitionCode R c) (w k : ℕ) (L : List (ℕ × c.σ))
    (rq : Algorithm.Req n n') : stepTime T w ⟨L, .request (k + 1) rq⟩ = T.startTime w rq := rfl

/-- The halted configuration runs no transition. -/
@[simp]
theorem stepTime_answer_nil (T : TransitionCode R c) (w : ℕ) (a : Algorithm.Ans n n') :
    stepTime T w ⟨[], .answer a⟩ = 0 := rfl

/-- An answer to a frame runs the resume code on its state. -/
@[simp]
theorem stepTime_answer_cons (T : TransitionCode R c) (w k : ℕ) (st : c.σ) (L : List (ℕ × c.σ))
    (a : Algorithm.Ans n n') : stepTime T w ⟨(k, st) :: L, .answer a⟩ = T.resumeTime w st a :=
  rfl

/-- **The transition time of a run**: the sum of the instruction bounds of the transitions run by
the first `gas` steps of the machine from `cfg`, a fold over the configurations
`(machineStep c)^[i] cfg`, `i < gas`. -/
def transitionTime (T : TransitionCode R c) (w gas : ℕ)
    (cfg : Algorithm.Machine.Config c.σ n n') : ℕ :=
  ∑ i ∈ Finset.range gas, stepTime T w ((Algorithm.machineStep c)^[i] cfg)

/-- **The instruction bound of the driver**: the transition time plus `34` instructions per step
of the machine and `10` for the setup. -/
def time (T : TransitionCode R c) (w gas : ℕ) (cfg : Algorithm.Machine.Config c.σ n n') : ℕ :=
  transitionTime T w gas cfg + 34 * gas + 10

/-- **The cells allocated by the driver**: those of the transitions and three per frame pushed. -/
def alloc (T : TransitionCode R c) (w gas : ℕ) (cfg : Algorithm.Machine.Config c.σ n n') : ℕ :=
  transitionTime T w gas cfg + 3 * gas

/-- **Bounding the transition time** by a bound `B` on each transition along the run:
`transitionTime T w gas cfg ≤ gas · B`. -/
theorem transitionTime_le (T : TransitionCode R c) (w gas : ℕ)
    (cfg : Algorithm.Machine.Config c.σ n n') {B : ℕ}
    (h : ∀ i < gas, stepTime T w ((Algorithm.machineStep c)^[i] cfg) ≤ B) :
    transitionTime T w gas cfg ≤ gas * B := by
  unfold transitionTime
  calc ∑ i ∈ Finset.range gas, stepTime T w ((Algorithm.machineStep c)^[i] cfg)
      ≤ ∑ _i ∈ Finset.range gas, B :=
        Finset.sum_le_sum fun i hi => h i (Finset.mem_range.1 hi)
    _ = gas * B := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- With a bound `B` on each transition along the run, the driver runs within
`gas (B + 34) + 10` instructions. -/
theorem time_le (T : TransitionCode R c) (w gas : ℕ) (cfg : Algorithm.Machine.Config c.σ n n')
    {B : ℕ} (h : ∀ i < gas, stepTime T w ((Algorithm.machineStep c)^[i] cfg) ≤ B) :
    time T w gas cfg ≤ gas * (B + 34) + 10 := by
  have := transitionTime_le T w gas cfg h
  unfold time
  rw [Nat.mul_add]
  omega

/-- With a bound `B` on each transition along the run, the driver allocates at most
`gas (B + 3)` cells. -/
theorem alloc_le (T : TransitionCode R c) (w gas : ℕ) (cfg : Algorithm.Machine.Config c.σ n n')
    {B : ℕ} (h : ∀ i < gas, stepTime T w ((Algorithm.machineStep c)^[i] cfg) ≤ B) :
    alloc T w gas cfg ≤ gas * (B + 3) := by
  have := transitionTime_le T w gas cfg h
  unfold alloc
  rw [Nat.mul_add]
  omega

/-- The driver allocates no more cells than its instruction bound. -/
theorem alloc_le_time (T : TransitionCode R c) (w gas : ℕ)
    (cfg : Algorithm.Machine.Config c.σ n n') : alloc T w gas cfg ≤ time T w gas cfg := by
  unfold alloc time
  omega

/-- The cells allocated in the first `j` steps (bound). -/
def prefixAlloc (T : TransitionCode R c) (w : ℕ) (cfg : Algorithm.Machine.Config c.σ n n')
    (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, (stepTime T w ((Algorithm.machineStep c)^[i] cfg) + 3)

/-- The instructions left after `j` steps (bound), the potential of the loop. -/
def potential (T : TransitionCode R c) (w gas : ℕ) (cfg : Algorithm.Machine.Config c.σ n n')
    (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico j gas, (stepTime T w ((Algorithm.machineStep c)^[i] cfg) + 34)

/-- The initial potential: the transition time plus `34` instructions per step. -/
theorem potential_zero (T : TransitionCode R c) (w gas : ℕ)
    (cfg : Algorithm.Machine.Config c.σ n n') :
    potential T w gas cfg 0 = transitionTime T w gas cfg + 34 * gas := by
  unfold potential transitionTime
  rw [← Finset.range_eq_Ico, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, Nat.mul_comm]

/-- The allocation bound of a prefix of the run is at most that of the run. -/
theorem prefixAlloc_le_alloc (T : TransitionCode R c) (w : ℕ)
    (cfg : Algorithm.Machine.Config c.σ n n') {j gas : ℕ} (hj : j ≤ gas) :
    prefixAlloc T w cfg j ≤ alloc T w gas cfg := by
  have h : prefixAlloc T w cfg gas = alloc T w gas cfg := by
    unfold prefixAlloc alloc transitionTime
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  rw [← h]
  exact Finset.sum_le_sum_of_subset
    (Finset.range_subset.2 fun i hi => Finset.mem_range.2 (by omega))

/-! ### One step of the machine -/

/-- **`setGo`** sets `go` to the flag of the configuration represented. -/
theorem setGo_exec (T : TransitionCode R c) {w : ℕ} (x : Data (14 + T.r))
    {cfg : Algorithm.Machine.Config c.σ n n'} (hrep : Rep T w x cfg)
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

/-- Three writes at `F`, `F + 1`, `F + 2` leave memory below `F` unchanged. -/
theorem update3_apply_of_lt {m : ℕ → ℕ} {F a : ℕ} (v₀ v₁ v₂ : ℕ) (ha : a < F) :
    Function.update (Function.update (Function.update m F v₀) (F + 1) v₁) (F + 2) v₂ a = m a := by
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

/-- **Handling an outcome.** With the outcome record of `y` at `Q` (in `yp`, below the frontier
`F`), the fuel `k` of the frame in `fuel` and the stack `L` at `sp`, `pushYield` produces the stack
and the event of `push k L y`: on `call r s` it writes the frame `(k, s)` at `F` and sets the event
`request (k - 1) r`; on `done a` it sets the event `answer a`. It runs within `15` instructions,
allocates at most `3` cells, and writes only the registers `tmp, ptr, stp, sp, frontier, fuel,
tag`. -/
theorem pushYield_exec (T : TransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (x : Data (14 + T.r)) {F Q k : ℕ} {L : List (ℕ × c.σ)}
    {y : Algorithm.Yield c.σ n n'}
    (hF : x.regs frontier = F) (hQ : x.regs yp = Q) (hk : x.regs fuel = k) (hkfit : Fits w k)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2) (h3 : x.regs three = 3)
    (hy : YieldAt R T.StateAt w x.mem Q y F)
    (hst : StackAt T.StateAt w x.mem (x.regs sp) L F)
    (hfit : Fits w (F + 3)) :
    ∃ z, ExecWithin w pushYield x z 15 ∧
      StackAt T.StateAt w z.mem (z.regs sp) (Algorithm.Machine.push k L y).stack
        (z.regs frontier) ∧
      EventAt T w z (Algorithm.Machine.push k L y).event ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + 3 ∧ (∀ b < F, z.mem b = x.mem b) ∧
      ∀ i : Fin (14 + T.r), i ≠ tmp → i ≠ ptr → i ≠ stp → i ≠ sp → i ≠ frontier → i ≠ fuel →
        i ≠ tag → z.regs i = x.regs i := by
  have hf1 : Fits w (F + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (F + 2) := hfit.of_le (by omega)
  cases y with
  | call rq st =>
    obtain ⟨hQF, hQ0, hrq, hs⟩ := hy
    have hq1 : Fits w (Q + 1) := hfit.of_le (by omega)
    have hq2 : Fits w (Q + 2) := hfit.of_le (by omega)
    have hk1 : Fits w (k - 1) := hkfit.of_le (Nat.sub_le _ _)
    unfold pushYield
    wram_exec [hQ, hQ0, h0, h1, h2, h3, hF, hk]
    have hM : ∀ a < F, Function.update (Function.update (Function.update x.mem F k) (F + 1)
        (x.mem (Q + 2))) (F + 2) (x.regs sp) a = x.mem a := fun a ha => update3_apply_of_lt _ _ _ ha
    refine ⟨?_, ?_, ?_, ?_, fun b hb => by wram_simp, fun i h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by wram_simp⟩
    · simp only [Algorithm.Machine.push]
      wram_simp
      refine ⟨by omega, by omega, ?_, hkfit, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_self]
        exact T.StateAt.mono (T.StateAt.mono_mem hs hM) (by omega)
      · rw [Function.update_self]
        exact (hst.mono_mem hM).mono (by omega)
    · simp only [Algorithm.Machine.push, EventAt]
      wram_simp
      exact ⟨hk1, T.ArgAt.mono (T.ArgAt.mono_mem (hreq hrq) hM) (by omega)⟩
    · wram_simp
      omega
    · wram_simp
      omega
  | done a =>
    obtain ⟨hQF, hQ1, ha⟩ := hy
    have hq1 : Fits w (Q + 1) := hfit.of_le (by omega)
    unfold pushYield
    wram_exec [hQ, hQ1, h0, h1, hF]
    refine ⟨?_, ?_, ?_, ?_, fun b hb => by wram_simp, fun i h₁ h₂ h₃ h₄ h₅ h₆ h₇ => by wram_simp⟩
    · simp only [Algorithm.Machine.push]
      wram_simp [hF]
      exact hst
    · simp only [Algorithm.Machine.push, EventAt]
      wram_simp [hF]
      exact ha
    · wram_simp [hF]
      omega
    · wram_simp [hF]
      omega

/-- **Starting a request** with positive fuel `k + 1`: the start code of `T` in the bank, then
`pushYield`, give the configuration `push (k + 1) L (c.start r)`. -/
theorem startStep_exec (T : TransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (14 + T.r)) {F k : ℕ} {L : List (ℕ × c.σ)}
    {rq : Algorithm.Req n n'}
    (hrep : Rep T w x ⟨L, .request (k + 1) rq⟩) (hF : x.regs frontier = F)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2) (h3 : x.regs three = 3)
    (hfit : Fits w (F + T.startTime w rq + 3)) :
    ∃ z, ExecWithin w (startStep T) x z (T.startTime w rq + 19) ∧
      Rep T w z (Algorithm.Machine.push (k + 1) L (c.start rq)) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + T.startTime w rq + 3 ∧
      (∀ b < F, z.mem b = x.mem b) ∧ Keeps T x z := by
  have hst : StackAt T.StateAt w x.mem (x.regs sp) L F := hF ▸ hrep.stack
  have hev : x.regs tag = 0 ∧ x.regs fuel = k + 1 ∧ Fits w (k + 1) ∧
      T.ArgAt.At w x.mem (x.regs ptr) rq (x.regs frontier) := hrep.event
  obtain ⟨htag, hk, hkfit, harg⟩ := hev
  rw [hF] at harg
  have henv : R.EnvAt.At w x.mem (x.regs (bank T.env)) () F := hF ▸ hrep.env
  have hnone : R.AnsAt.At w x.mem (x.regs pnone) none F := hF ▸ hrep.ans_none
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
  have hout' : YieldAt R T.StateAt w y.mem (y.regs (bank T.res)) (c.start rq)
      (y.regs (bank T.frontier)) := hout
  refine WP.of_execWithin hy ?_
  obtain ⟨F', hF'⟩ : ∃ F', y.regs (bank T.frontier) = F' := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, y.regs (bank T.res) = Q := ⟨_, rfl⟩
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
    pushYield_exec T hreq x₂ (F := F') (Q := Q) (k := k + 1) (L := L) (y := c.start rq)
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
theorem resumeStep_exec (T : TransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (14 + T.r)) {F k : ℕ} {st : c.σ} {L : List (ℕ × c.σ)}
    {a : Algorithm.Ans n n'}
    (hrep : Rep T w x ⟨(k, st) :: L, .answer a⟩) (hF : x.regs frontier = F)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2) (h3 : x.regs three = 3)
    (hfit : Fits w (F + T.resumeTime w st a + 3)) :
    ∃ z, ExecWithin w (resumeStep T) x z (T.resumeTime w st a + 26) ∧
      Rep T w z (Algorithm.Machine.push k L (c.resume st a)) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + T.resumeTime w st a + 3 ∧
      (∀ b < F, z.mem b = x.mem b) ∧ Keeps T x z := by
  have hst : StackAt T.StateAt w x.mem (x.regs sp) ((k, st) :: L) F := hF ▸ hrep.stack
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, x.regs sp = S₀ := ⟨_, rfl⟩
  rw [hS₀] at hst
  obtain ⟨hsp0, hspF, hspk, hkfit, hsst, hsL⟩ := hst
  have hev : x.regs tag = 1 ∧ R.AnsAt.At w x.mem (x.regs ptr) a (x.regs frontier) := hrep.event
  obtain ⟨htag, hans⟩ := hev
  rw [hF] at hans
  have henv : R.EnvAt.At w x.mem (x.regs (bank T.env)) () F := hF ▸ hrep.env
  have hnone : R.AnsAt.At w x.mem (x.regs pnone) none F := hF ▸ hrep.ans_none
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
  have hout' : YieldAt R T.StateAt w y.mem (y.regs (bank T.res)) (c.resume st a)
      (y.regs (bank T.frontier)) := hout
  refine WP.of_execWithin hy ?_
  obtain ⟨F', hF'⟩ : ∃ F', y.regs (bank T.frontier) = F' := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, y.regs (bank T.res) = Q := ⟨_, rfl⟩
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
    pushYield_exec T hreq x₂ (F := F') (Q := Q) (k := k) (L := L) (y := c.resume st a)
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
that has not halted, the loop body leads to a representation of `machineStep c cfg`, within the
transition time `stepTime T w cfg` plus `32` instructions, allocating at most
`stepTime T w cfg + 3` cells. -/
theorem body_exec (T : TransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (14 + T.r)) {cfg : Algorithm.Machine.Config c.σ n n'}
    {F : ℕ} (hrep : Rep T w x cfg) (hF : x.regs frontier = F)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2) (h3 : x.regs three = 3)
    (hgo : goFlag cfg = 1) (hfit : Fits w (F + stepTime T w cfg + 3)) :
    ∃ z, ExecWithin w (body T) x z (stepTime T w cfg + 32) ∧
      Rep T w z (Algorithm.machineStep c cfg) ∧
      z.regs go = goFlag (Algorithm.machineStep c cfg) ∧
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
      have hstep : Algorithm.machineStep c ⟨L, .request 0 rq⟩ = ⟨L, .answer none⟩ := rfl
      have htime : stepTime T w ⟨L, .request 0 rq⟩ = 0 := rfl
      rw [hstep, htime]
      unfold body
      wram_exec [htag, h0, hk, h1]
      refine WP.name fun x' hx' => ?_
      have e0 : x'.regs zero = 0 := by subst hx'; wram_simp [h0]
      have e1 : x'.regs one = 1 := by subst hx'; wram_simp [h1]
      have hrep' : Rep T w x' ⟨L, .answer none⟩ := by
        obtain ⟨hst, -, henv, hnone, hbeta, hhalf⟩ := hrep
        have esp : x'.regs sp = x.regs sp := by subst hx'; wram_simp
        have efr : x'.regs frontier = x.regs frontier := by subst hx'; wram_simp
        have eenv : x'.regs (bank T.env) = x.regs (bank T.env) := by subst hx'; wram_simp
        have enone : x'.regs pnone = x.regs pnone := by subst hx'; wram_simp
        have etag : x'.regs tag = 1 := by subst hx'; wram_simp
        have eptr : x'.regs ptr = x.regs pnone := by subst hx'; wram_simp
        have em : x'.mem = x.mem := by subst hx'; rfl
        refine ⟨?_, ⟨etag, ?_⟩, ?_, ?_, ?_, ?_⟩
        · show StackAt T.StateAt w x'.mem (x'.regs sp) L (x'.regs frontier)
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
      have hstep : Algorithm.machineStep c ⟨L, .request (k + 1) rq⟩ =
          Algorithm.Machine.push (k + 1) L (c.start rq) := rfl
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
      have hstep : Algorithm.machineStep c ⟨(k, st) :: L, .answer a⟩ =
          Algorithm.Machine.push k L (c.resume st a) := rfl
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
theorem eq_of_goFlag_ne_one {σ : Type} {cfg : Algorithm.Machine.Config σ n n'}
    (h : goFlag cfg ≠ 1) : ∃ a, cfg = ⟨[], .answer a⟩ := by
  obtain ⟨L, ev⟩ := cfg
  cases ev with
  | request k rq => exact absurd rfl h
  | answer a =>
    cases L with
    | nil => exact ⟨a, rfl⟩
    | cons e L => exact absurd rfl h

/-- A run that outputs `a` after `gas` steps is in the halted configuration with answer `a`. -/
theorem iterate_eq_of_machineRun {gas : ℕ} {cfg : Algorithm.Machine.Config c.σ n n'}
    {a : Algorithm.Ans n n'} (h : Algorithm.machineRun c gas cfg = some a) :
    (Algorithm.machineStep c)^[gas] cfg = ⟨[], .answer a⟩ := by
  unfold Algorithm.machineRun at h
  generalize (Algorithm.machineStep c)^[gas] cfg = cfg' at h ⊢
  obtain ⟨L, ev⟩ := cfg'
  cases ev with
  | request k rq => cases L <;> simp [Algorithm.Machine.Config.output] at h
  | answer a' =>
    cases L with
    | nil =>
      simp only [Algorithm.Machine.Config.output, Option.some.injEq] at h
      rw [h]
    | cons e L => simp [Algorithm.Machine.Config.output] at h

/-- Before a run halts, fewer steps than its length have been made: the halted configuration is
a fixed point of `machineStep`. -/
theorem lt_of_goFlag_eq_one {gas j : ℕ} {cfg : Algorithm.Machine.Config c.σ n n'}
    {a : Algorithm.Ans n n'} (hrun : (Algorithm.machineStep c)^[gas] cfg = ⟨[], .answer a⟩)
    (hgo : goFlag ((Algorithm.machineStep c)^[j] cfg) = 1) : j < gas := by
  by_contra hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hj)
  rw [Nat.add_comm, Function.iterate_add_apply, hrun,
    Function.iterate_fixed (f := Algorithm.machineStep c) (x := ⟨[], .answer a⟩) rfl d] at hgo
  exact absurd hgo (by simp [goFlag])

/-! ### The machine loop -/

/-- **The invariant of the machine loop** after `j` steps from `cfg`, started from `x₀` with
frontier `f`. -/
structure LoopInv (T : TransitionCode R c) (w f gas : ℕ) (cfg : Algorithm.Machine.Config c.σ n n')
    (x₀ : Data (14 + T.r)) (j : ℕ) (x : Data (14 + T.r)) : Prop where
  /-- The configuration after `j` steps is represented. -/
  rep : Rep T w x ((Algorithm.machineStep c)^[j] cfg)
  /-- `go` is its flag. -/
  flag : x.regs go = goFlag ((Algorithm.machineStep c)^[j] cfg)
  /-- At most `gas` steps were made. -/
  le_gas : j ≤ gas
  /-- The frontier only grew. -/
  lo : f ≤ x.regs frontier
  /-- The allocation of the first `j` steps is within its bound. -/
  hi : x.regs frontier ≤ f + prefixAlloc T w cfg j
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
theorem loop_exec (T : TransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (hw : 2 ≤ w) {f gas : ℕ} {cfg : Algorithm.Machine.Config c.σ n n'}
    {a : Algorithm.Ans n n'} (hrun : (Algorithm.machineStep c)^[gas] cfg = ⟨[], .answer a⟩)
    (x₀ x : Data (14 + T.r)) (hx : LoopInv T w f gas cfg x₀ 0 x)
    (hfit : Fits w (f + alloc T w gas cfg)) :
    ∃ y, ExecWithin w (loop T) x y (potential T w gas cfg 0 + 2) ∧
      ∃ j, j ≤ gas ∧ LoopInv T w f gas cfg x₀ j y ∧
        (Algorithm.machineStep c)^[j] cfg = ⟨[], .answer a⟩ := by
  have hbody : ∀ j (x : Data (14 + T.r)), LoopInv T w f gas cfg x₀ j x →
      (Cond.eq go one).Holds x → ∃ j' y t, ExecWithin w (body T) x y t ∧
        LoopInv T w f gas cfg x₀ j' y ∧ t + 2 + potential T w gas cfg j' ≤
          potential T w gas cfg j := by
    intro j x hx hc
    have hgo1 : goFlag ((Algorithm.machineStep c)^[j] cfg) = 1 := by
      have h := hc
      simp only [Cond.holds_eq] at h
      rw [← hx.flag, h, hx.c1]
    have hj : j < gas := lt_of_goFlag_eq_one hrun hgo1
    have hpre : prefixAlloc T w cfg (j + 1) = prefixAlloc T w cfg j +
        (stepTime T w ((Algorithm.machineStep c)^[j] cfg) + 3) := Finset.sum_range_succ _ _
    have hpre' := prefixAlloc_le_alloc T w cfg (j := j + 1) (gas := gas) (by omega)
    have hlo := hx.lo
    have hhi := hx.hi
    obtain ⟨z, hz, hzrep, hzgo, hzf₁, hzf₂, hzmem, hzkeep⟩ :=
      body_exec T hreq hw x (cfg := (Algorithm.machineStep c)^[j] cfg) (F := x.regs frontier)
        hx.rep rfl hx.c0 hx.c1 hx.c2 hx.c3 hgo1 (hfit.of_le (by omega))
    obtain ⟨k0, k1, k2, k3, kn, ke⟩ := hzkeep
    have hstep : Algorithm.machineStep c ((Algorithm.machineStep c)^[j] cfg) =
        (Algorithm.machineStep c)^[j + 1] cfg := (Function.iterate_succ_apply' _ _ _).symm
    rw [hstep] at hzrep hzgo
    refine ⟨j + 1, z, stepTime T w ((Algorithm.machineStep c)^[j] cfg) + 32, hz,
      ⟨hzrep, hzgo, by omega, by omega, by omega, fun b hb => ?_, by rw [k0, hx.c0],
        by rw [k1, hx.c1], by rw [k2, hx.c2], by rw [k3, hx.c3], by rw [kn, hx.none_eq],
        by rw [ke, hx.env_eq]⟩, ?_⟩
    · rw [hzmem b (by omega), hx.below b hb]
    · have hsplit := Finset.sum_eq_sum_Ico_succ_bot hj
        (fun i => stepTime T w ((Algorithm.machineStep c)^[i] cfg) + 34)
      unfold potential
      omega
  obtain ⟨j, y, hy, hinv, hcond⟩ := ExecWithin.loop_potential_state
    (LoopInv T w f gas cfg x₀) (potential T w gas cfg) hbody hx
  refine ⟨y, hy, j, hinv.le_gas, hinv, ?_⟩
  have hflag : goFlag ((Algorithm.machineStep c)^[j] cfg) ≠ 1 := by
    intro h
    apply hcond
    simp only [Cond.holds_eq]
    rw [hinv.flag, hinv.c1, h]
  obtain ⟨a', ha'⟩ := eq_of_goFlag_ne_one hflag
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hinv.le_gas
  have h' : (Algorithm.machineStep c)^[gas] cfg = ⟨[], .answer a'⟩ := by
    rw [hd, Nat.add_comm, Function.iterate_add_apply, ha',
      Function.iterate_fixed (f := Algorithm.machineStep c) (x := ⟨[], .answer a'⟩) rfl d]
  rw [hrun] at h'
  rw [ha', h']

/-! ### The driver -/

/-- **Refinement theorem of the stack driver.** Let `T` implement the transitions of the request
coroutine `c`, with requests issued in the representation of the arguments (`hreq`). If the
registers and memory below the frontier `f` represent a configuration `cfg` of the Level-F machine
(`Rep`), and the machine outputs `a` within `gas` steps (`machineRun c gas cfg = some a`), then the
driver halts with a pointer `ptr` to `a`, within `time T w gas cfg` instructions (the transition
time of the run plus `34 gas + 10`), allocating at most `alloc T w gas cfg` cells above `f` (the
transition time plus `3 gas`), with memory below `f` unchanged. -/
theorem exec (T : TransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (14 + T.r)) {f gas : ℕ}
    {cfg : Algorithm.Machine.Config c.σ n n'} {a : Algorithm.Ans n n'}
    (hrun : Algorithm.machineRun c gas cfg = some a) (hrep : Rep T w x cfg)
    (hf : x.regs frontier = f) (hfit : Fits w (f + alloc T w gas cfg)) :
    ∃ y, ExecWithin w (program T) x y (time T w gas cfg) ∧
      R.AnsAt.At w y.mem (y.regs ptr) a (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc T w gas cfg ∧
      (∀ b < f, y.mem b = x.mem b) ∧ y.regs sp = 0 ∧ y.regs tag = 1 ∧
      y.regs pnone = x.regs pnone ∧ y.regs (bank T.env) = x.regs (bank T.env) ∧
      y.regs (bank T.beta) = radix w ∧ y.regs (bank T.half) = w / 2 := by
  have hit := iterate_eq_of_machineRun hrun
  have hf3 : Fits w 3 := by
    show 3 < 2 ^ w
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have hf1 : Fits w 1 := hf3.of_le (by norm_num)
  have hf2 : Fits w 2 := hf3.of_le (by norm_num)
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have hrep₁ : Rep T w x₁ cfg := by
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
  have hinv₀ : LoopInv T w f gas cfg x 0 (x₁.set go (goFlag cfg)) := by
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
  have hpre := prefixAlloc_le_alloc T w cfg (gas := gas) hj
  have hhi := hinv.hi
  refine WP.of_execWithin hy ⟨?_, hans, hinv.lo, by omega, hinv.below, hst, htag, hinv.none_eq,
    hinv.env_eq, hbeta, hhalf⟩
  rw [potential_zero]
  unfold time
  omega

/-- **The driver as a contract**, in the shape `CitedRun` of `WordRAM/OracleContracts.lean`:
within `time T w gas cfg` instructions it reaches a pointer `ptr` to the answer `a`, the final
frontier lies in `[f, f + time]` (in fact below `f + alloc`), memory below `f` is unchanged, and
`pnone` and the bank's `env`, `beta`, `half` are preserved. -/
theorem exec_citedRun (T : TransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (14 + T.r)) {f gas : ℕ}
    {cfg : Algorithm.Machine.Config c.σ n n'} {a : Algorithm.Ans n n'}
    (hrun : Algorithm.machineRun c gas cfg = some a) (hrep : Rep T w x cfg)
    (hf : x.regs frontier = f) (hfit : Fits w (f + alloc T w gas cfg)) :
    CitedRun w (program T) x frontier [pnone, bank T.env, bank T.beta, bank T.half] f
      (time T w gas cfg) fun y => R.AnsAt.At w y.mem (y.regs ptr) a (y.regs frontier) ∧
        y.regs frontier ≤ f + alloc T w gas cfg := by
  obtain ⟨y, hy, hans, hlo, hhi, hmem, -, -, hnone, henv, hbeta, hhalf⟩ :=
    exec T hreq hw x hrun hrep hf hfit
  have hat := alloc_le_time T w gas cfg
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
theorem exec_rename (T : TransitionCode R c)
    (hreq : ∀ {w m p rq f}, R.ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    {r' : ℕ} {g : Fin (14 + T.r) → Fin r'} (hg : g.Injective) {w : ℕ} (hw : 2 ≤ w)
    (x : Data r') {f gas : ℕ} {cfg : Algorithm.Machine.Config c.σ n n'}
    {a : Algorithm.Ans n n'} (hrun : Algorithm.machineRun c gas cfg = some a)
    (hrep : Rep T w (x.comap g) cfg) (hf : x.regs (g frontier) = f)
    (hfit : Fits w (f + alloc T w gas cfg)) :
    CitedRunIn g w (program T) x frontier [pnone, bank T.env, bank T.beta, bank T.half] f
      (time T w gas cfg) fun y => R.AnsAt.At w y.mem (y.regs ptr) a (y.regs frontier) ∧
        y.regs frontier ≤ f + alloc T w gas cfg :=
  (exec_citedRun T hreq hw (x.comap g) hrun hrep hf hfit).rename hg

end MachineDriver

end SingleExponentialLIP.WordRAM
