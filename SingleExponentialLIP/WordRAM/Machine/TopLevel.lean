import SingleExponentialLIP.WordRAM.Machine.Unwind
import SingleExponentialLIP.WordRAM.IO
import SingleExponentialLIP.WordRAM.Groups.TupleTransporter2
import SingleExponentialLIP.Cost.MachineGas
import SingleExponentialLIP.WordRAM.Machine.Step5Triples

/-!
# The top level of Algorithm 1.1 on the word RAM, part 1: dispatcher, conversion, independence

The recursion of Algorithm 1.1 and `Shell_D` of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors* (Proposition 2) runs on the explicit-stack driver
`MachineDriver.program` of `WordRAM/Machine/Driver.lean`, which needs one transition code for the
request coroutine `Machine.dispatchCo cl cs` of `Algorithm/Machine.lean`. This file builds it from
the lattice step (with its backward pass, Theorem 2 and Lemma 3) and the shell step, implements the
answer conversion `toAnswerF` of Algorithm 1.1, line 20, and proves that the composed code does not
depend on the instance. `WordRAM/Machine/TopLevel2.lean` assembles the top-level program and the
skeleton of Theorem 1.

## The dispatcher (`DispatchW`)

* `DispStateAt S₁ S₂` (`dispRep`): a suspended state of `dispatchCo cl cs` (type `cl.σ ⊕ cs.σ`) is
  the wrapper `[0, →s]` for a lattice state and `[1, →s]` for a shell state.
* The arguments of `dispatchCo` are the requests themselves (`ArgAt := R.ReqAt`), so the driver's
  hypothesis `hreq` is the identity (`dispatchCode_argAt`).
* `DispCompat R TL TS`: a lattice request at `p` has the tag `0` in the cell `p` and is an argument
  record of the lattice step `TL` at the same address; a shell request has the tag `1` and is an
  argument record of the shell step `TS`.
* Programs on `Fin (zone TL TS + 16)` (both step codes in the bank below `zone TL TS = TL.r + TS.r`,
  through `Fin.castLE`): `callStart`, `callResume` (a transition code in a bank), `liftRec`/`lift`
  (the outcome `call r s` relabelled as `call r (inl s)` or `call r (inr s)` by a new wrapper and
  record; `done a` unchanged), `start` (the tag of the request, the start code of `TL` or `TS`,
  `lift`), `resume` (the tag of the wrapper, the resume code on the inner state, `lift`).
* **`dispatchCode hD : TransitionCode R (Machine.dispatchCo cl cs)`** refines `dispatchStart` and
  `dispatchResume` exactly; `startTime`, `resumeTime` are those of the step run plus `40`
  (`dispatchCode_startTime`, `dispatchCode_resumeTime`).
* **`machineCode hR hR' hL CV CH CS CG P S : TransitionCode R (machineCo PF (hermiteOf O) VO GO SO G
  G' c4 c5)`**: the dispatcher on `UnwindW.latticeTransitionCode hR hR' CV CH P` and
  `ShellCoW.transitionCode hR' CH CS CG P S` (`dispCompat_machine`, for representations with the
  request layout `ReqLayout` of `LatticeCoW.reqRep`); the point filter `P` and the codes `S` of
  Steps 4 and 5 remain parameters. `coRepMachineCode` for `LatticeCoW.coRep G G'`, and
  **`lipCode`** for the machine `lipMachine` (with `step4Co`, `step5Co`). The bounds:
  `machineCode_startTime_lattice`, `_shell`, `machineCode_resumeTime_inl`, `_inr`.

## Instance independence (item 4)

`CompactLatticeIsomorphismTheorem` needs one program for all instances. `CodeData` is the code part
of a transition code (register count, the two programs, the roles; `codeData T`). Programs are
compared with a **reference instance** (ranks `0`, the representations `refRep` whose environment
predicate is `False`, so that every contract is vacuous): `refCode c D` is a transition code with
the code part `D`, `refSub` codes of Steps 4 and 5 with given code parts, `refMachineCode CV CH CS
CG P D4 D5` the code of the whole recursion at the reference instance.

* **`codeData_machineCode`** (proof `rfl`): on every instance the code part of `machineCode` is that
  of `refMachineCode CV CH CS CG P (codeData S.T4) (codeData S.T5)`; `codeData_lipCode` for
  `lipCode`. So the lattice step, its backward pass, the shell step and the dispatcher read the
  instance (`n`, `n'`, `G`, `G'`) only from memory; the code depends on the instance only through
  the code parts of the parameters `S.T4`, `S.T5`.
* **`driver_program_eq`** (`rfl`): `MachineDriver.program T` depends only on `codeData T`.
* **`codeData_step5`** (`rfl`): the Step 5 transitions `Step5TriplesW.transitionCode hR T` (frame,
  greedy pivots, level comparisons) depend on the instance only through the code part
  `tupleData T` of the tuple code (`refTuple`, `refRep_compat5`).

## The answer conversion (item 2)

* `RepTabW` (24 registers): the integer table of the numerators of an `r × d` rational matrix given
  by its columns, with the integrality test of `intMat?` (`ok`); `time r d = 25 r d + 20`,
  `alloc r d = 2 + r d`.
* `UnitBasisW` (24 registers): the standard basis of `ℚⁿ` (`VecListAt` of `unitVecF n`), as the
  columns (`ColsOfIntW`) of the identity of `GL_n(ℤ)` (`GLOneW`); `time n = GLOneW.time n +
  ColsOfIntW.time n + 12`, `alloc n = GLOneW.alloc n + ColsOfIntW.alloc n`. It also writes the
  input bases `inputBasisF n` (`vecListAt_inputBasisF`) and `castBasisF h`
  (`vecListAt_castBasisF`).
* **`ToAnswerW`** (245 registers; `UnitBasisW`, `RebaseW`, `RepTabW` in the bank below `221`):
  **`ToAnswerW.exec`** refines `toAnswerF` exactly on every optional coset `T₀` (`OptCosetAt`),
  producing the representation of the printer (`AnswerAt` in `flag`, `pu`, `ps`): `none` and a
  coset of rank other than `n` (read from the header of `G`) give the flag `0`; otherwise the
  rebasing onto `castBasisF h` (`RebaseW` at the heights `famHt C.src`, `gensHt C.gens`,
  `famHt C.rep`) and, on success, the table phase (`readAnswerF`: the integer table of the
  representative images and the generators as integer tables, `intMatrixListAt_of_glListAt`).
  `time n n' none = 20`, `time n n' (some C) = convTime n n' C + 30` (both bound the cells).
  No validity of `T₀` is assumed. Level F: `readAnswerF_eq_ite`, `toAnswerF_some_of_eq`,
  `toAnswerF_some_of_ne`, the height lemmas `num_den_le_famHt`, `ratBits_le_gensHt`.

## Notes

* No existing file or Level-F definition was changed. Every record is written at the frontier after
  the called programs of its stage (the hazard of `docs/BIGNUM_BRIEF.md` does not arise).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace TopLevelW

open Algorithm

variable {n n' : ℕ}

/-! ### The suspended states of the dispatcher -/

/-- **A suspended state of the request coroutine** `dispatchCo cl cs` at `p`: the wrapper `[0, →s]`
for a state `s` of the lattice step (representation `S₁`) and `[1, →s]` for a state `s` of the
shell step (representation `S₂`); both cells below `f`. -/
def DispStateAt {σ₁ σ₂ : Type} (S₁ : MemRep σ₁) (S₂ : MemRep σ₂) (w : ℕ) (m : ℕ → ℕ) (p : ℕ) :
    σ₁ ⊕ σ₂ → ℕ → Prop
  | .inl s, f => p + 1 < f ∧ m p = 0 ∧ S₁.At w m (m (p + 1)) s f
  | .inr s, f => p + 1 < f ∧ m p = 1 ∧ S₂.At w m (m (p + 1)) s f

/-- **Frame.** A suspended state of the dispatcher stays valid when memory below `f` is
unchanged. -/
theorem DispStateAt.mono_mem {σ₁ σ₂ : Type} {S₁ : MemRep σ₁} {S₂ : MemRep σ₂} {w : ℕ}
    {m m' : ℕ → ℕ} {p f : ℕ} {s : σ₁ ⊕ σ₂} (h : DispStateAt S₁ S₂ w m p s f)
    (hm : ∀ a < f, m' a = m a) : DispStateAt S₁ S₂ w m' p s f := by
  rcases s with s | s
  · obtain ⟨hp, h0, hs⟩ := h
    exact ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) hp]; exact S₁.mono_mem hs hm⟩
  · obtain ⟨hp, h0, hs⟩ := h
    exact ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) hp]; exact S₂.mono_mem hs hm⟩

/-- Raising the bound keeps a suspended state of the dispatcher valid. -/
theorem DispStateAt.mono {σ₁ σ₂ : Type} {S₁ : MemRep σ₁} {S₂ : MemRep σ₂} {w : ℕ}
    {m : ℕ → ℕ} {p f f' : ℕ} {s : σ₁ ⊕ σ₂} (h : DispStateAt S₁ S₂ w m p s f) (hf : f ≤ f') :
    DispStateAt S₁ S₂ w m p s f' := by
  rcases s with s | s
  · exact ⟨by have := h.1; omega, h.2.1, S₁.mono h.2.2 hf⟩
  · exact ⟨by have := h.1; omega, h.2.1, S₂.mono h.2.2 hf⟩

/-- The suspended states of the dispatcher as a `MemRep`. -/
def dispRep {σ₁ σ₂ : Type} (S₁ : MemRep σ₁) (S₂ : MemRep σ₂) : MemRep (σ₁ ⊕ σ₂) :=
  ⟨DispStateAt S₁ S₂, DispStateAt.mono_mem, DispStateAt.mono⟩

/-! ### Registers

All programs of the dispatcher run on `Fin (z + 16)`: the registers below `z` form the bank of the
step codes, and the registers `z, …, z + 15` are those below. -/

namespace DispatchW

/-- First input: the request (start) or the suspended state (resume). -/
abbrev pa {z : ℕ} : Fin (z + 16) := ⟨z, by omega⟩
/-- Second input (resume): the answer. -/
abbrev pb {z : ℕ} : Fin (z + 16) := ⟨z + 1, by omega⟩
/-- The environment (preserved). -/
abbrev env {z : ℕ} : Fin (z + 16) := ⟨z + 2, by omega⟩
/-- The radix (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 16) := ⟨z + 3, by omega⟩
/-- `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 16) := ⟨z + 4, by omega⟩
/-- The first free address. -/
abbrev frontier {z : ℕ} : Fin (z + 16) := ⟨z + 5, by omega⟩
/-- Output: the outcome record. -/
abbrev res {z : ℕ} : Fin (z + 16) := ⟨z + 6, by omega⟩
/-- The inner state of a suspended state (resume). -/
abbrev pst {z : ℕ} : Fin (z + 16) := ⟨z + 7, by omega⟩
/-- The outcome record of the step run. -/
abbrev pyd {z : ℕ} : Fin (z + 16) := ⟨z + 8, by omega⟩
/-- Constant zero. -/
abbrev cZero {z : ℕ} : Fin (z + 16) := ⟨z + 9, by omega⟩
/-- Constant one. -/
abbrev cOne {z : ℕ} : Fin (z + 16) := ⟨z + 10, by omega⟩
/-- Constant two. -/
abbrev cTwo {z : ℕ} : Fin (z + 16) := ⟨z + 11, by omega⟩
/-- The tag of the request or of the wrapper. -/
abbrev l1 {z : ℕ} : Fin (z + 16) := ⟨z + 12, by omega⟩
/-- Scratch. -/
abbrev ta {z : ℕ} : Fin (z + 16) := ⟨z + 13, by omega⟩
/-- Scratch. -/
abbrev tb {z : ℕ} : Fin (z + 16) := ⟨z + 14, by omega⟩
/-- Scratch. -/
abbrev tc {z : ℕ} : Fin (z + 16) := ⟨z + 15, by omega⟩

/-! ### Running a transition code in a bank -/

section Call

variable {R : CoRep n n'} {α : Type} {c : StepCo α n n'}

/-- **The start code of `T`** run in the bank `g` on the arguments at `pa`: the role registers of
`T` are loaded from ours, the outcome record goes to `pyd` and the frontier is copied back. -/
def callStart (T : TransitionCode R c) {z : ℕ} (g : Fin T.r → Fin (z + 16)) :
    Code .standard (z + 16) :=
  .seq (.op (.copy (g T.pa) pa)) <|
  .seq (.op (.copy (g T.env) env)) <|
  .seq (.op (.copy (g T.beta) beta)) <|
  .seq (.op (.copy (g T.half) half)) <|
  .seq (.op (.copy (g T.frontier) frontier)) <|
  .seq (T.startCode.rename g) <|
  .seq (.op (.copy pyd (g T.res))) <|
  .op (.copy frontier (g T.frontier))

/-- **The resume code of `T`** run in the bank `g` on the state at `pst` and the answer at `pb`. -/
def callResume (T : TransitionCode R c) {z : ℕ} (g : Fin T.r → Fin (z + 16)) :
    Code .standard (z + 16) :=
  .seq (.op (.copy (g T.pa) pst)) <|
  .seq (.op (.copy (g T.pb) pb)) <|
  .seq (.op (.copy (g T.env) env)) <|
  .seq (.op (.copy (g T.beta) beta)) <|
  .seq (.op (.copy (g T.half) half)) <|
  .seq (.op (.copy (g T.frontier) frontier)) <|
  .seq (T.resumeCode.rename g) <|
  .seq (.op (.copy pyd (g T.res))) <|
  .op (.copy frontier (g T.frontier))

/-- **The start code of a transition code in a bank** `g` below `z`: `callStart T g` leaves the
outcome `c.start a` (in the state representation of `T`) at `pyd`, within `T.startTime w a + 10`
instructions; the frontier grows by at most `T.startTime w a`, memory below `f` is unchanged, and
the registers from `z` on other than `pyd` and `frontier` keep their values. -/
theorem callStart_exec (T : TransitionCode R c) {z : ℕ} {g : Fin T.r → Fin (z + 16)}
    (hg : g.Injective) (hgz : ∀ i, (g i : ℕ) < z) {w : ℕ} (hw : 2 ≤ w) (x : Data (z + 16))
    {f : ℕ} {a : α} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (harg : T.ArgAt.At w x.mem (x.regs pa) a f) (hfit : Fits w (f + T.startTime w a + 10)) :
    ∃ y, ExecWithin w (callStart T g) x y (T.startTime w a + 10) ∧
      YieldAt R T.StateAt w y.mem (y.regs pyd) (c.start a) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + T.startTime w a ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 16), z ≤ (j : ℕ) → j ≠ pyd → j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁⟩ := T.roles_ne
  have hne : ∀ i {q : Fin (z + 16)}, z ≤ (q : ℕ) → g i ≠ q := fun i q hq e => by
    have := hgz i
    rw [e] at this
    omega
  have o₁ : ∀ i, g i ≠ pa := fun i => hne i (by simp)
  have o₂ : ∀ i, g i ≠ env := fun i => hne i (by simp)
  have o₃ : ∀ i, g i ≠ beta := fun i => hne i (by simp)
  have o₄ : ∀ i, g i ≠ half := fun i => hne i (by simp)
  have o₅ : ∀ i, g i ≠ frontier := fun i => hne i (by simp)
  have o₆ : ∀ i, g i ≠ pyd := fun i => hne i (by simp)
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPA] at harg
  rw [hPE] at henv
  unfold callStart
  wram_exec [hPA, hPE, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (g T.pa) = PA := by subst hx₁; wram_simp
  have a₂ : x₁.regs (g T.env) = PE := by subst hx₁; wram_simp
  have a₃ : x₁.regs (g T.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (g T.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (g T.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (z + 16), z ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := hne T.pa hq
    have m₂ := hne T.env hq
    have m₃ := hne T.beta hq
    have m₄ := hne T.half hq
    have m₅ := hne T.frontier hq
    subst hx₁; wram_simp
  wram_call (T.exec_start_rename hg x₁ (a := a) hw a₃ a₄ a₅
    (by rw [a₂, em₁]; exact henv) (by rw [a₁, em₁]; exact harg) (hfit.of_le (by omega)))
    with y₁ ⟨hY₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PY, hPY⟩ : ∃ p, y₁.regs (g T.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (g T.frontier) = F := ⟨_, rfl⟩
  rw [hPY, hF₁r] at hY₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (z + 16), z ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => hne j hq).trans (g₁ q hq)
  wram_exec [hPY, hF₁r]
  refine ⟨by wram_simp; exact hY₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The resume code of a transition code in a bank** `g` below `z`: `callResume T g` leaves the
outcome `c.resume st a` at `pyd`, within `T.resumeTime w st a + 10` instructions. -/
theorem callResume_exec (T : TransitionCode R c) {z : ℕ} {g : Fin T.r → Fin (z + 16)}
    (hg : g.Injective) (hgz : ∀ i, (g i : ℕ) < z) {w : ℕ} (hw : 2 ≤ w) (x : Data (z + 16))
    {f : ℕ} {st : c.σ} {a : Ans n n'} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hst : T.StateAt.At w x.mem (x.regs pst) st f) (hans : R.AnsAt.At w x.mem (x.regs pb) a f)
    (hfit : Fits w (f + T.resumeTime w st a + 10)) :
    ∃ y, ExecWithin w (callResume T g) x y (T.resumeTime w st a + 10) ∧
      YieldAt R T.StateAt w y.mem (y.regs pyd) (c.resume st a) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + T.resumeTime w st a ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 16), z ≤ (j : ℕ) → j ≠ pyd → j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁⟩ := T.roles_ne
  have hne : ∀ i {q : Fin (z + 16)}, z ≤ (q : ℕ) → g i ≠ q := fun i q hq e => by
    have := hgz i
    rw [e] at this
    omega
  have o₁ : ∀ i, g i ≠ pst := fun i => hne i (by simp)
  have o₇ : ∀ i, g i ≠ pb := fun i => hne i (by simp)
  have o₂ : ∀ i, g i ≠ env := fun i => hne i (by simp)
  have o₃ : ∀ i, g i ≠ beta := fun i => hne i (by simp)
  have o₄ : ∀ i, g i ≠ half := fun i => hne i (by simp)
  have o₅ : ∀ i, g i ≠ frontier := fun i => hne i (by simp)
  have o₆ : ∀ i, g i ≠ pyd := fun i => hne i (by simp)
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPS] at hst
  rw [hPB] at hans
  rw [hPE] at henv
  unfold callResume
  wram_exec [hPS, hPB, hPE, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (g T.pa) = PS := by subst hx₁; wram_simp
  have a₆ : x₁.regs (g T.pb) = PB := by subst hx₁; wram_simp
  have a₂ : x₁.regs (g T.env) = PE := by subst hx₁; wram_simp
  have a₃ : x₁.regs (g T.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (g T.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (g T.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (z + 16), z ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := hne T.pa hq
    have m₆ := hne T.pb hq
    have m₂ := hne T.env hq
    have m₃ := hne T.beta hq
    have m₄ := hne T.half hq
    have m₅ := hne T.frontier hq
    subst hx₁; wram_simp
  wram_call (T.exec_resume_rename hg x₁ (st := st) (a := a) hw a₃ a₄ a₅
    (by rw [a₂, em₁]; exact henv) (by rw [a₁, em₁]; exact hst) (by rw [a₆, em₁]; exact hans)
    (hfit.of_le (by omega)))
    with y₁ ⟨hY₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PY, hPY⟩ : ∃ p, y₁.regs (g T.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (g T.frontier) = F := ⟨_, rfl⟩
  rw [hPY, hF₁r] at hY₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (z + 16), z ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => hne j hq).trans (g₁ q hq)
  wram_exec [hPY, hF₁r]
  refine ⟨by wram_simp; exact hY₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

end Call

/-! ### Relabelling an outcome into the sum of the state types -/

/-- **The relabelled outcome of a call**: for the outcome record `[0, →r, →s]` at `pyd`, the
wrapper `[k, →s]` at the frontier `F` (with `k` in the register `kr`) and the record
`[0, →r, F]` at `F + 2`; the frontier moves to `F + 5`. -/
def liftRec {z : ℕ} (kr : Fin (z + 16)) : Code .standard (z + 16) := ram[
  tb ← pyd + cTwo; tb ← *tb; tc ← pyd + cOne; tc ← *tc;
  *frontier ← kr; ta ← frontier + cOne; *ta ← tb; ta ← ta + cOne; res ← ta;
  *ta ← cZero; ta ← ta + cOne; *ta ← tc; ta ← ta + cOne; *ta ← frontier;
  frontier ← ta + cOne ]

/-- `liftRec kr` writes its five cells at the frontier `F`, within `15` instructions. -/
theorem liftRec_exec {w z : ℕ} (x : Data (z + 16)) (kr : Fin (z + 16)) {F P : ℕ}
    (hkb : kr ≠ tb) (hkc : kr ≠ tc) (hF : x.regs frontier = F)
    (hP : x.regs pyd = P) (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (hPF : P + 2 < F) (hfit : Fits w (F + 5)) :
    ∃ y, ExecWithin w (liftRec kr) x y 15 ∧ y.regs res = F + 2 ∧ y.regs frontier = F + 5 ∧
      y.mem F = x.regs kr ∧ y.mem (F + 1) = x.mem (P + 2) ∧ y.mem (F + 2) = 0 ∧
      y.mem (F + 3) = x.mem (P + 1) ∧ y.mem (F + 4) = F ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 16), j ≠ ta → j ≠ tb → j ≠ tc → j ≠ res → j ≠ frontier →
        y.regs j = x.regs j := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  have f3 : Fits w (F + 3) := hfit.of_le (by omega)
  have f4 : Fits w (F + 4) := hfit.of_le (by omega)
  have fP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have fP2 : Fits w (P + 2) := hfit.of_le (by omega)
  unfold liftRec
  wram_exec [hF, hP, h0, h1, h2]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, fun a ha => by wram_simp, fun j a₁ a₂ a₃ a₄ a₅ => by wram_simp⟩

/-- The cells written by `liftRec` hold the relabelled outcome `call r (g s)`. -/
theorem yieldAt_liftRec {R : CoRep n n'} {σ τ : Type} {S : MemRep σ} {S' : MemRep τ}
    {g : σ → τ} {k : ℕ} (hwrap : ∀ {w : ℕ} {m : ℕ → ℕ} {q f : ℕ} {s : σ}, q + 1 < f → m q = k →
      S.At w m (m (q + 1)) s f → S'.At w m q (g s) f)
    {w : ℕ} {m₀ m : ℕ → ℕ} {F pR pS : ℕ} {rq : Req n n'} {st : σ} (c0 : m F = k)
    (c1 : m (F + 1) = pS) (c2 : m (F + 2) = 0) (c3 : m (F + 3) = pR) (c4 : m (F + 4) = F)
    (hm : ∀ a < F, m a = m₀ a) (hr : R.ReqAt.At w m₀ pR rq F) (hs : S.At w m₀ pS st F) :
    YieldAt R S' w m (F + 2) (.call rq (g st)) (F + 5) := by
  refine ⟨by omega, c2, ?_, ?_⟩
  · rw [show F + 2 + 1 = F + 3 by omega, c3]
    exact R.ReqAt.mono (R.ReqAt.mono_mem hr hm) (by omega)
  · rw [show F + 2 + 2 = F + 4 by omega, c4]
    exact hwrap (by omega) c0 (by rw [c1]; exact S.mono (S.mono_mem hs hm) (by omega))

/-- **Relabelling an outcome**: for the outcome record at `pyd` of a step, on `call r s` (tag `0`)
the wrapper and the new record (`liftRec`); on `done a` the record itself. -/
def lift {z : ℕ} (kr : Fin (z + 16)) : Code .standard (z + 16) := ram[
  ta ← *pyd; if ta = cZero then [ ⟪liftRec kr⟫ ] else [ res ← pyd ] ]

/-- `lift kr` relabels the outcome record at `pyd` of a step: from `y` (in the representation `S`
of the step's states) it writes `mapYield g y` (in the representation `S'`), within `20`
instructions and `5` cells, provided a wrapper `[k, →s]` represents `g s`. -/
theorem lift_exec {R : CoRep n n'} {σ τ : Type} {S : MemRep σ} {S' : MemRep τ} {g : σ → τ}
    {k : ℕ} (hwrap : ∀ {w : ℕ} {m : ℕ → ℕ} {q f : ℕ} {s : σ}, q + 1 < f → m q = k →
      S.At w m (m (q + 1)) s f → S'.At w m q (g s) f)
    {w z : ℕ} (x : Data (z + 16)) (kr : Fin (z + 16)) {F : ℕ} {y : Yield σ n n'}
    (hka : kr ≠ ta) (hkb : kr ≠ tb) (hkc : kr ≠ tc) (hkr : x.regs kr = k)
    (hF : x.regs frontier = F) (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1)
    (h2 : x.regs cTwo = 2) (hY : YieldAt R S w x.mem (x.regs pyd) y F)
    (hfit : Fits w (F + 5)) :
    ∃ y', ExecWithin w (lift kr) x y' 20 ∧
      YieldAt R S' w y'.mem (y'.regs res) (Machine.mapYield g y) (y'.regs frontier) ∧
      F ≤ y'.regs frontier ∧ y'.regs frontier ≤ F + 5 ∧ (∀ a < F, y'.mem a = x.mem a) ∧
      ∀ j : Fin (z + 16), j ≠ ta → j ≠ tb → j ≠ tc → j ≠ res → j ≠ frontier →
        y'.regs j = x.regs j := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pyd = p := ⟨_, rfl⟩
  rw [hP] at hY
  cases y with
  | call rq st =>
    obtain ⟨hp, ht, hr, hs⟩ := hY
    unfold lift
    wram_exec [hP, ht, h0]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : ∀ j : Fin (z + 16), j ≠ ta → x₁.regs j = x.regs j := by
      intro j hj; subst hx₁; wram_simp
    wram_call (liftRec_exec x₁ kr hkb hkc ((e₁ _ (by simp)).trans hF)
      ((e₁ _ (by simp)).trans hP) ((e₁ _ (by simp)).trans h0) ((e₁ _ (by simp)).trans h1)
      ((e₁ _ (by simp)).trans h2) hp hfit) with y ⟨hres, hfr, c0, c1, c2, c3, c4, hmem, hregs⟩
    refine ⟨by omega, ?_, by omega, by omega, fun a ha => by rw [hmem a ha, em₁],
      fun j a₁ a₂ a₃ a₄ a₅ => ?_⟩
    · rw [hres, hfr, Machine.mapYield_call]
      rw [e₁ kr hka, hkr] at c0
      rw [em₁] at c1 c3
      exact yieldAt_liftRec hwrap (m₀ := x.mem) c0 c1 c2 c3 c4
        (fun a ha => by rw [hmem a ha, em₁]) hr hs
    · rw [hregs j a₁ a₂ a₃ a₄ a₅, e₁ j a₁]
  | done a =>
    obtain ⟨hp, ht, ha⟩ := hY
    have ht' : x.mem P ≠ 0 := by rw [ht]; omega
    unfold lift
    wram_exec [hP, ht', h0]
    exact ⟨⟨by wram_simp; omega, by wram_simp; exact ht, by wram_simp; rw [hF]; exact ha⟩,
      by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp,
      fun j a₁ a₂ a₃ a₄ a₅ => by wram_simp⟩

/-! ### The dispatcher -/

section Dispatch

variable {R : CoRep n n'} {cl : StepCo (Machine.LatticeArgs n n') n n'}
  {cs : StepCo (Machine.ShellArgs n n') n n'}

/-- The bank of the step codes: registers `0, …, TL.r + TS.r - 1` (each step code runs in a prefix
of it, through `Fin.castLE`). -/
def zone (TL : TransitionCode R cl) (TS : TransitionCode R cs) : ℕ := TL.r + TS.r

/-- The bank of the lattice step. -/
def bL (TL : TransitionCode R cl) (TS : TransitionCode R cs) : Fin TL.r → Fin (zone TL TS + 16) :=
  Fin.castLE (by unfold zone; omega)

/-- The bank of the shell step. -/
def bS (TL : TransitionCode R cl) (TS : TransitionCode R cs) : Fin TS.r → Fin (zone TL TS + 16) :=
  Fin.castLE (by unfold zone; omega)

/-- The bank `bL` is injective. -/
theorem bL_injective (TL : TransitionCode R cl) (TS : TransitionCode R cs) :
    (bL TL TS).Injective :=
  Fin.castLE_injective _

/-- The bank `bS` is injective. -/
theorem bS_injective (TL : TransitionCode R cl) (TS : TransitionCode R cs) :
    (bS TL TS).Injective :=
  Fin.castLE_injective _

/-- The bank `bL` lies below `zone`. -/
theorem bL_lt (TL : TransitionCode R cl) (TS : TransitionCode R cs) (i : Fin TL.r) :
    (bL TL TS i : ℕ) < zone TL TS := by
  show (i : ℕ) < TL.r + TS.r
  have := i.2
  omega

/-- The bank `bS` lies below `zone`. -/
theorem bS_lt (TL : TransitionCode R cl) (TS : TransitionCode R cs) (i : Fin TS.r) :
    (bS TL TS i : ℕ) < zone TL TS := by
  show (i : ℕ) < TL.r + TS.r
  have := i.2
  omega

/-- **What the dispatcher needs of the shared representations** `R`: a lattice request at `p` has
the tag `0` in the cell `p` (below the bound) and is an argument record of the lattice step `TL`
at the same address; a shell request has the tag `1` and is an argument record of the shell step
`TS`. -/
structure DispCompat (R : CoRep n n') (TL : TransitionCode R cl) (TS : TransitionCode R cs) :
    Prop where
  /-- Lattice requests. -/
  lattice : ∀ {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} {B : List (Vec n)} {B' : List (Vec n')},
    R.ReqAt.At w m p (.lattice B B') f → p < f ∧ m p = 0 ∧ TL.ArgAt.At w m p (B, B') f
  /-- Shell requests. -/
  shell : ∀ {w : ℕ} {m : ℕ → ℕ} {p f D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
    {ρ' : ℚ}, R.ReqAt.At w m p (.shell D X ρ X' ρ') f →
    p < f ∧ m p = 1 ∧ TS.ArgAt.At w m p (D, X, ρ, X', ρ') f

/-- **The start code of the dispatcher** (`dispatchStart`): the tag of the request at `pa`, then
the start code of the lattice step (tag `0`) or of the shell step, and the relabelling of its
outcome into the sum of the state types. -/
def start (TL : TransitionCode R cl) (TS : TransitionCode R cs) :
    Code .standard (zone TL TS + 16) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2; l1 ← *pa;
  if l1 = cZero then [ ⟪callStart TL (bL TL TS)⟫; ⟪lift cZero⟫ ]
  else [ ⟪callStart TS (bS TL TS)⟫; ⟪lift cOne⟫ ] ]

/-- The instruction bound (and allocation) of the start code: that of the step started, plus
`40`. -/
def startTime (TL : TransitionCode R cl) (TS : TransitionCode R cs) (w : ℕ) : Req n n' → ℕ
  | .lattice B B' => TL.startTime w (B, B') + 40
  | .shell D X ρ X' ρ' => TS.startTime w (D, X, ρ, X', ρ') + 40

/-- **The start code of the dispatcher on the word RAM**, in the form of
`TransitionCode.exec_start`: from a request at `pa` (`R.ReqAt`) and the environment at `env`, it
writes the outcome `(dispatchCo cl cs).start rq` and puts its address in `res`, within
`startTime TL TS w rq` instructions and cells, preserving `env`, `beta` and `half`. -/
theorem start_exec {TL : TransitionCode R cl} {TS : TransitionCode R cs}
    (hD : DispCompat R TL TS) {w : ℕ} (x : Data (zone TL TS + 16)) {f : ℕ} {rq : Req n n'}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (harg : R.ReqAt.At w x.mem (x.regs pa) rq f) (hfit : Fits w (f + startTime TL TS w rq)) :
    CitedRun w (start TL TS) x frontier [env, beta, half] f (startTime TL TS w rq)
      fun y => YieldAt R (dispRep TL.StateAt TS.StateAt) w y.mem (y.regs res)
        ((Machine.dispatchCo cl cs).start rq) (y.regs frontier) := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hP] at harg
  rw [hE] at henv
  have hfits : ∀ v, v ≤ f + startTime TL TS w rq → Fits w v := fun v hv => hfit.of_le hv
  have h40 : 40 ≤ startTime TL TS w rq := by
    cases rq with
    | lattice B B' => show 40 ≤ TL.startTime w (B, B') + 40; omega
    | shell D X ρ X' ρ' => show 40 ≤ TS.startTime w (D, X, ρ, X', ρ') + 40; omega
  have f1 : Fits w 1 := hfits _ (by omega)
  have f2 : Fits w 2 := hfits _ (by omega)
  show ∃ y, _
  cases rq with
  | lattice B B' =>
    obtain ⟨hPf, ht0, hA⟩ := hD.lattice harg
    have fP : Fits w P := hfits _ (by omega)
    have hT : startTime TL TS w (.lattice B B') = TL.startTime w (B, B') + 40 := rfl
    rw [hT] at hfits ⊢
    unfold start
    wram_exec [hP, ht0]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨em₁, c₀, c₁, c₂, v₁, v₂, v₃, v₄, v₅⟩ :
        x₁.mem = x.mem ∧ x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
        x₁.regs pa = P ∧ x₁.regs env = E ∧ x₁.regs beta = radix w ∧ x₁.regs half = w / 2 ∧
        x₁.regs frontier = f := by
      subst hx₁
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hP], by wram_simp [hE],
        by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp [hf]⟩
    wram_call (DispatchW.callStart_exec TL (bL_injective TL TS) (bL_lt TL TS) hw x₁ (a := (B, B'))
      v₃ v₄ v₅ (by rw [v₂, em₁]; exact henv) (by rw [v₁, em₁]; exact hA) (hfits _ (by omega)))
      with y₁ ⟨hY₁, hF0₁, hF1₁, hm₁, hfr₁⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
    rw [hF₁] at hY₁ hF0₁ hF1₁
    have k₁ : ∀ j : Fin (zone TL TS + 16), j ∈ [cZero, cOne, cTwo, env, beta, half] →
        y₁.regs j = x₁.regs j := by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hfr₁ _ (by simp) (by simp) (by simp)
    wram_call (DispatchW.lift_exec (S := TL.StateAt) (S' := dispRep TL.StateAt TS.StateAt)
      (g := Sum.inl) (k := 0) (fun h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩) y₁ cZero
      (by simp) (by simp) (by simp) (by rw [k₁ cZero (by simp)]; exact c₀) hF₁
      (by rw [k₁ cZero (by simp)]; exact c₀) (by rw [k₁ cOne (by simp)]; exact c₁)
      (by rw [k₁ cTwo (by simp)]; exact c₂) hY₁ (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, hregs⟩
    refine ⟨by omega, hY, by omega, by omega,
      fun a ha => by rw [hm a (by omega), hm₁ a ha, em₁], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [hregs env (by simp) (by simp) (by simp) (by simp) (by simp), k₁ env (by simp), v₂, hE]
    · rw [hregs beta (by simp) (by simp) (by simp) (by simp) (by simp), k₁ beta (by simp), v₃,
        hbeta]
    · rw [hregs half (by simp) (by simp) (by simp) (by simp) (by simp), k₁ half (by simp), v₄,
        hhalf]
  | shell D X ρ X' ρ' =>
    obtain ⟨hPf, ht1, hA⟩ := hD.shell harg
    have ht1' : x.mem P ≠ 0 := by rw [ht1]; omega
    have fP : Fits w P := hfits _ (by omega)
    have hT : startTime TL TS w (.shell D X ρ X' ρ') = TS.startTime w (D, X, ρ, X', ρ') + 40 :=
      rfl
    rw [hT] at hfits ⊢
    unfold start
    wram_exec [hP, ht1, ht1']
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨em₁, c₀, c₁, c₂, v₁, v₂, v₃, v₄, v₅⟩ :
        x₁.mem = x.mem ∧ x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
        x₁.regs pa = P ∧ x₁.regs env = E ∧ x₁.regs beta = radix w ∧ x₁.regs half = w / 2 ∧
        x₁.regs frontier = f := by
      subst hx₁
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hP], by wram_simp [hE],
        by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp [hf]⟩
    wram_call (DispatchW.callStart_exec TS (bS_injective TL TS) (bS_lt TL TS) hw x₁
      (a := (D, X, ρ, X', ρ')) v₃ v₄ v₅ (by rw [v₂, em₁]; exact henv)
      (by rw [v₁, em₁]; exact hA) (hfits _ (by omega)))
      with y₁ ⟨hY₁, hF0₁, hF1₁, hm₁, hfr₁⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
    rw [hF₁] at hY₁ hF0₁ hF1₁
    have k₁ : ∀ j : Fin (zone TL TS + 16), j ∈ [cZero, cOne, cTwo, env, beta, half] →
        y₁.regs j = x₁.regs j := by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hfr₁ _ (by simp) (by simp) (by simp)
    wram_call (DispatchW.lift_exec (S := TS.StateAt) (S' := dispRep TL.StateAt TS.StateAt)
      (g := Sum.inr) (k := 1) (fun h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩) y₁ cOne
      (by simp) (by simp) (by simp) (by rw [k₁ cOne (by simp)]; exact c₁) hF₁
      (by rw [k₁ cZero (by simp)]; exact c₀) (by rw [k₁ cOne (by simp)]; exact c₁)
      (by rw [k₁ cTwo (by simp)]; exact c₂) hY₁ (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, hregs⟩
    refine ⟨by omega, hY, by omega, by omega,
      fun a ha => by rw [hm a (by omega), hm₁ a ha, em₁], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [hregs env (by simp) (by simp) (by simp) (by simp) (by simp), k₁ env (by simp), v₂, hE]
    · rw [hregs beta (by simp) (by simp) (by simp) (by simp) (by simp), k₁ beta (by simp), v₃,
        hbeta]
    · rw [hregs half (by simp) (by simp) (by simp) (by simp) (by simp), k₁ half (by simp), v₄,
        hhalf]

/-- **The resume code of the dispatcher** (`dispatchResume`): the tag of the wrapper at `pa` and
the address of the inner state, then the resume code of the lattice step (tag `0`) or of the
shell step on the inner state and the answer at `pb`, and the relabelling of its outcome. -/
def resume (TL : TransitionCode R cl) (TS : TransitionCode R cs) :
    Code .standard (zone TL TS + 16) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2; l1 ← *pa; ta ← pa + cOne; pst ← *ta;
  if l1 = cZero then [ ⟪callResume TL (bL TL TS)⟫; ⟪lift cZero⟫ ]
  else [ ⟪callResume TS (bS TL TS)⟫; ⟪lift cOne⟫ ] ]

/-- The instruction bound (and allocation) of the resume code: that of the step resumed, plus
`40`. -/
def resumeTime (TL : TransitionCode R cl) (TS : TransitionCode R cs) (w : ℕ) :
    cl.σ ⊕ cs.σ → Ans n n' → ℕ
  | .inl s, a => TL.resumeTime w s a + 40
  | .inr s, a => TS.resumeTime w s a + 40

/-- **The resume code of the dispatcher on the word RAM**, in the form of
`TransitionCode.exec_resume`: from a suspended state at `pa` (`DispStateAt`), the answer at `pb`
and the environment at `env`, it writes the outcome `(dispatchCo cl cs).resume st a` and puts its
address in `res`, within `resumeTime TL TS w st a` instructions and cells, preserving `env`,
`beta` and `half`. -/
theorem resume_exec (TL : TransitionCode R cl) (TS : TransitionCode R cs) {w : ℕ}
    (x : Data (zone TL TS + 16)) {f : ℕ} {st : cl.σ ⊕ cs.σ} {a : Ans n n'} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hst : (dispRep TL.StateAt TS.StateAt).At w x.mem (x.regs pa) st f)
    (hans : R.AnsAt.At w x.mem (x.regs pb) a f) (hfit : Fits w (f + resumeTime TL TS w st a)) :
    CitedRun w (resume TL TS) x frontier [env, beta, half] f (resumeTime TL TS w st a)
      fun y => YieldAt R (dispRep TL.StateAt TS.StateAt) w y.mem (y.regs res)
        ((Machine.dispatchCo cl cs).resume st a) (y.regs frontier) := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hP] at hst
  rw [hE] at henv
  rw [hPB] at hans
  have hfits : ∀ v, v ≤ f + resumeTime TL TS w st a → Fits w v := fun v hv => hfit.of_le hv
  have h40 : 40 ≤ resumeTime TL TS w st a := by
    rcases st with s | s
    · show 40 ≤ TL.resumeTime w s a + 40; omega
    · show 40 ≤ TS.resumeTime w s a + 40; omega
  have f1 : Fits w 1 := hfits _ (by omega)
  have f2 : Fits w 2 := hfits _ (by omega)
  have hP1 : P + 1 < f := by rcases st with s | s <;> exact hst.1
  have fP : Fits w P := hfits _ (by omega)
  have fP1 : Fits w (P + 1) := hfits _ (by omega)
  show ∃ y, _
  rcases st with s | s
  · obtain ⟨-, ht0, hs⟩ := hst
    have hT : resumeTime TL TS w (.inl s) a = TL.resumeTime w s a + 40 := rfl
    rw [hT] at hfits ⊢
    unfold resume
    wram_exec [hP, ht0]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨em₁, c₀, c₁, c₂, v₁, v₂, v₃, v₄, v₅, v₆⟩ :
        x₁.mem = x.mem ∧ x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
        x₁.regs pst = x.mem (P + 1) ∧ x₁.regs env = E ∧ x₁.regs beta = radix w ∧
        x₁.regs half = w / 2 ∧ x₁.regs frontier = f ∧ x₁.regs pb = PB := by
      subst hx₁
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hP], by wram_simp [hE],
        by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp [hf], by wram_simp [hPB]⟩
    wram_call (DispatchW.callResume_exec TL (bL_injective TL TS) (bL_lt TL TS) hw x₁ (st := s)
      (a := a) v₃ v₄ v₅ (by rw [v₂, em₁]; exact henv) (by rw [v₁, em₁]; exact hs)
      (by rw [v₆, em₁]; exact hans) (hfits _ (by omega)))
      with y₁ ⟨hY₁, hF0₁, hF1₁, hm₁, hfr₁⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
    rw [hF₁] at hY₁ hF0₁ hF1₁
    have k₁ : ∀ j : Fin (zone TL TS + 16), j ∈ [cZero, cOne, cTwo, env, beta, half] →
        y₁.regs j = x₁.regs j := by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hfr₁ _ (by simp) (by simp) (by simp)
    wram_call (DispatchW.lift_exec (S := TL.StateAt) (S' := dispRep TL.StateAt TS.StateAt)
      (g := Sum.inl) (k := 0) (fun h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩) y₁ cZero
      (by simp) (by simp) (by simp) (by rw [k₁ cZero (by simp)]; exact c₀) hF₁
      (by rw [k₁ cZero (by simp)]; exact c₀) (by rw [k₁ cOne (by simp)]; exact c₁)
      (by rw [k₁ cTwo (by simp)]; exact c₂) hY₁ (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, hregs⟩
    refine ⟨by omega, hY, by omega, by omega,
      fun a ha => by rw [hm a (by omega), hm₁ a ha, em₁], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [hregs env (by simp) (by simp) (by simp) (by simp) (by simp), k₁ env (by simp), v₂, hE]
    · rw [hregs beta (by simp) (by simp) (by simp) (by simp) (by simp), k₁ beta (by simp), v₃,
        hbeta]
    · rw [hregs half (by simp) (by simp) (by simp) (by simp) (by simp), k₁ half (by simp), v₄,
        hhalf]
  · obtain ⟨-, ht1, hs⟩ := hst
    have ht1' : x.mem P ≠ 0 := by rw [ht1]; omega
    have hT : resumeTime TL TS w (.inr s) a = TS.resumeTime w s a + 40 := rfl
    rw [hT] at hfits ⊢
    unfold resume
    wram_exec [hP, ht1, ht1']
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨em₁, c₀, c₁, c₂, v₁, v₂, v₃, v₄, v₅, v₆⟩ :
        x₁.mem = x.mem ∧ x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
        x₁.regs pst = x.mem (P + 1) ∧ x₁.regs env = E ∧ x₁.regs beta = radix w ∧
        x₁.regs half = w / 2 ∧ x₁.regs frontier = f ∧ x₁.regs pb = PB := by
      subst hx₁
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hP], by wram_simp [hE],
        by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp [hf], by wram_simp [hPB]⟩
    wram_call (DispatchW.callResume_exec TS (bS_injective TL TS) (bS_lt TL TS) hw x₁ (st := s)
      (a := a) v₃ v₄ v₅ (by rw [v₂, em₁]; exact henv) (by rw [v₁, em₁]; exact hs)
      (by rw [v₆, em₁]; exact hans) (hfits _ (by omega)))
      with y₁ ⟨hY₁, hF0₁, hF1₁, hm₁, hfr₁⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
    rw [hF₁] at hY₁ hF0₁ hF1₁
    have k₁ : ∀ j : Fin (zone TL TS + 16), j ∈ [cZero, cOne, cTwo, env, beta, half] →
        y₁.regs j = x₁.regs j := by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hfr₁ _ (by simp) (by simp) (by simp)
    wram_call (DispatchW.lift_exec (S := TS.StateAt) (S' := dispRep TL.StateAt TS.StateAt)
      (g := Sum.inr) (k := 1) (fun h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩) y₁ cOne
      (by simp) (by simp) (by simp) (by rw [k₁ cOne (by simp)]; exact c₁) hF₁
      (by rw [k₁ cZero (by simp)]; exact c₀) (by rw [k₁ cOne (by simp)]; exact c₁)
      (by rw [k₁ cTwo (by simp)]; exact c₂) hY₁ (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, hregs⟩
    refine ⟨by omega, hY, by omega, by omega,
      fun a ha => by rw [hm a (by omega), hm₁ a ha, em₁], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [hregs env (by simp) (by simp) (by simp) (by simp) (by simp), k₁ env (by simp), v₂, hE]
    · rw [hregs beta (by simp) (by simp) (by simp) (by simp) (by simp), k₁ beta (by simp), v₃,
        hbeta]
    · rw [hregs half (by simp) (by simp) (by simp) (by simp) (by simp), k₁ half (by simp), v₄,
        hhalf]

/-- **Word-RAM code for the request coroutine** `dispatchCo cl cs` (one coroutine for all
requests: lattice requests to `cl`, shell requests to `cs`), from transition codes `TL` for `cl`
and `TS` for `cs` meeting `DispCompat`: arguments are requests in the representation `R.ReqAt`
(so the driver's hypothesis `hreq` is the identity), states are `dispRep TL.StateAt TS.StateAt`,
the codes are `start` and `resume` on `zone TL TS + 16` registers, with the bounds `startTime`
and `resumeTime`. -/
def dispatchCode {TL : TransitionCode R cl} {TS : TransitionCode R cs}
    (hD : DispCompat R TL TS) : TransitionCode R (Machine.dispatchCo cl cs) where
  ArgAt := R.ReqAt
  StateAt := dispRep TL.StateAt TS.StateAt
  r := zone TL TS + 16
  startCode := start TL TS
  resumeCode := resume TL TS
  pa := pa
  pb := pb
  env := env
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := by simp
  startTime := startTime TL TS
  resumeTime := resumeTime TL TS
  exec_start := start_exec hD
  exec_resume := resume_exec TL TS

/-- The start bound of `dispatchCode`. -/
theorem dispatchCode_startTime {TL : TransitionCode R cl} {TS : TransitionCode R cs}
    (hD : DispCompat R TL TS) (w : ℕ) (rq : Req n n') :
    (dispatchCode hD).startTime w rq = startTime TL TS w rq := rfl

/-- The resume bound of `dispatchCode`. -/
theorem dispatchCode_resumeTime {TL : TransitionCode R cl} {TS : TransitionCode R cs}
    (hD : DispCompat R TL TS) (w : ℕ) (st : cl.σ ⊕ cs.σ) (a : Ans n n') :
    (dispatchCode hD).resumeTime w st a = resumeTime TL TS w st a := rfl

/-- The arguments of `dispatchCode` are the requests themselves (the driver's `hreq`). -/
theorem dispatchCode_argAt {TL : TransitionCode R cl} {TS : TransitionCode R cs}
    (hD : DispCompat R TL TS) {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {rq : Req n n'} {f : ℕ}
    (h : R.ReqAt.At w m p rq f) : (dispatchCode hD).ArgAt.At w m p rq f :=
  h

end Dispatch

end DispatchW

/-! ### The transition code of the whole recursion -/

section Machine

variable {R : CoRep n n'} {PF : PointFilter} {O : SquareHNFOracle} {VO : VoronoiOracle}
  {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {c4 : StepCo (Machine.Step4Args n n') n n'}
  {c5 : StepCo (Machine.Step5Args n n') n n'}

/-- **Requests in the record layout of `LatticeCoW.reqRep`**: in the shared representations `R`, a
lattice request is the record `[0, →B, →B']` (`LatticeCoW.ArgAt`) and a shell request the record
`[1, D, →X, →ρ, →X', →ρ']` (`LatticeCoW.ShellArgAt`), the argument records of the lattice and the
shell step codes at the same address. -/
structure ReqLayout (R : CoRep n n') : Prop where
  /-- Lattice requests. -/
  lattice : ∀ {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} {B : List (Vec n)} {B' : List (Vec n')},
    R.ReqAt.At w m p (.lattice B B') f → m p = 0 ∧ LatticeCoW.ArgAt w m p (B, B') f
  /-- Shell requests. -/
  shell : ∀ {w : ℕ} {m : ℕ → ℕ} {p f D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
    {ρ' : ℚ}, R.ReqAt.At w m p (.shell D X ρ X' ρ') f →
    m p = 1 ∧ LatticeCoW.ShellArgAt w m p (D, X, ρ, X', ρ') f

/-- The shared representations `LatticeCoW.coRep G G'` have the request layout of `reqRep`. -/
theorem reqLayout_coRep (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    ReqLayout (LatticeCoW.coRep G G') :=
  ⟨fun h => h, fun h => h⟩

/-- **The dispatcher can hand requests to the step codes**: with the request layout of `reqRep`,
the lattice step with its backward pass (`UnwindW.latticeTransitionCode`) and the shell step
(`ShellCoW.transitionCode`) meet `DispCompat`. -/
theorem dispCompat_machine (hR : LatticeCoW.Compat R (LatticeCoW.hermiteOf O) VO G G')
    (hR' : ShellCoW.Compat R G G') (hL : ReqLayout R) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes R O SO G G' c4 c5) :
    DispatchW.DispCompat R (UnwindW.latticeTransitionCode hR hR' CV CH P)
      (ShellCoW.transitionCode hR' CH CS CG P S) where
  lattice h := by
    obtain ⟨h0, hA⟩ := hL.lattice h
    exact ⟨by have := hA.1; omega, h0, hA⟩
  shell h := by
    obtain ⟨h1, hA⟩ := hL.shell h
    exact ⟨by have := hA.1; omega, h1, hA⟩

/-- **Word-RAM code for the whole recursion** (`machineCo`, the request coroutine of Algorithm 1.1
and `Shell_D`): the dispatcher on the lattice step with its backward pass (cited programs `CV`
for [MV13] and `CH` for [KB79], the point filter `P`) and the shell step (`CH`, `CS` for [FSG23],
`CG` for [Bab16], `P`, and the codes `S` of Steps 4 and 5 as parameters). -/
def machineCode (hR : LatticeCoW.Compat R (LatticeCoW.hermiteOf O) VO G G')
    (hR' : ShellCoW.Compat R G G') (hL : ReqLayout R) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes R O SO G G' c4 c5) :
    TransitionCode R (machineCo PF (LatticeCoW.hermiteOf O) VO GO SO G G' c4 c5) :=
  DispatchW.dispatchCode (dispCompat_machine hR hR' hL CV CH CS CG P S)

/-- The start bound of `machineCode` on a lattice request: that of the lattice step plus `40`. -/
theorem machineCode_startTime_lattice (hR : LatticeCoW.Compat R (LatticeCoW.hermiteOf O) VO G G')
    (hR' : ShellCoW.Compat R G G') (hL : ReqLayout R) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes R O SO G G' c4 c5) (w : ℕ) (B : List (Vec n)) (B' : List (Vec n')) :
    (machineCode hR hR' hL CV CH CS CG P S).startTime w (.lattice B B') =
      LatticeCoW.startTime CV CH (UnwindW.unwindCode hR' CV P) w (B, B') + 40 := rfl

/-- The start bound of `machineCode` on a shell request: that of the shell step plus `40`. -/
theorem machineCode_startTime_shell (hR : LatticeCoW.Compat R (LatticeCoW.hermiteOf O) VO G G')
    (hR' : ShellCoW.Compat R G G') (hL : ReqLayout R) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes R O SO G G' c4 c5) (w D : ℕ) (X : List (Vec n)) (ρ : ℚ)
    (X' : List (Vec n')) (ρ' : ℚ) :
    (machineCode hR hR' hL CV CH CS CG P S).startTime w (.shell D X ρ X' ρ') =
      ShellCoW.startTime ⟨CH, CS, CG, P, S⟩ w (D, X, ρ, X', ρ') + 40 := rfl

/-- The resume bound of `machineCode` on a suspended lattice step. -/
theorem machineCode_resumeTime_inl (hR : LatticeCoW.Compat R (LatticeCoW.hermiteOf O) VO G G')
    (hR' : ShellCoW.Compat R G G') (hL : ReqLayout R) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes R O SO G G' c4 c5) (w : ℕ) (s : LatticeCoState n n') (a : Ans n n') :
    (machineCode hR hR' hL CV CH CS CG P S).resumeTime w (.inl s) a =
      LatticeCoW.resumeTime CV CH (UnwindW.unwindCode hR' CV P) w s a + 40 := rfl

/-- The resume bound of `machineCode` on a suspended shell step. -/
theorem machineCode_resumeTime_inr (hR : LatticeCoW.Compat R (LatticeCoW.hermiteOf O) VO G G')
    (hR' : ShellCoW.Compat R G G') (hL : ReqLayout R) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes R O SO G G' c4 c5) (w : ℕ) (s : Step3CoState n n' ⊕ c4.σ ⊕ c5.σ)
    (a : Ans n n') :
    (machineCode hR hR' hL CV CH CS CG P S).resumeTime w (.inr s) a =
      ShellCoW.resumeTime ⟨CH, CS, CG, P, S⟩ w s a + 40 := rfl

/-- `machineCode` for the shared representations `LatticeCoW.coRep G G'`. -/
def coRepMachineCode (CV : VoronoiCode VO) (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO)
    (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G' c4 c5) :
    TransitionCode (LatticeCoW.coRep G G')
      (machineCo PF (LatticeCoW.hermiteOf O) VO GO SO G G' c4 c5) :=
  machineCode (LatticeCoW.compat_coRep _ VO G G') (ShellCoW.compat_coRep G G')
    (reqLayout_coRep G G') CV CH CS CG P S

/-- **Word-RAM code for the machine of the whole recursion** `lipMachine` (with the Step 4 and
Step 5 coroutines `step4Co`, `step5Co`), for the shared representations `LatticeCoW.coRep G G'`;
the codes `S` of Steps 4 and 5 remain parameters. -/
def lipCode (BS : BalancedSplit) (MO : MembershipOracle) (CV : VoronoiCode VO)
    (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO)
    (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G')) :
    TransitionCode (LatticeCoW.coRep G G')
      (lipMachine PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G') :=
  coRepMachineCode CV CH CS CG P S

end Machine


/-! ### Instance independence -/

section Indep

/-- **The code part of a transition code**: the register count, the two programs and the register
roles; everything the driver and the composed programs read of a transition code. -/
structure CodeData where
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

/-- The code part of a transition code. -/
def codeData {R : CoRep n n'} {α : Type} {c : StepCo α n n'} (T : TransitionCode R c) : CodeData :=
  ⟨T.r, T.startCode, T.resumeCode, T.pa, T.pb, T.env, T.beta, T.half, T.frontier, T.res,
    T.roles_nodup⟩

/-- The empty environment representation: no memory holds an environment. -/
def voidEnv : MemRep Unit := ⟨fun _ _ _ _ _ => False, fun h _ => h, fun h _ => h⟩

/-- **The reference representations** (ranks `0`, `0`): the requests and answers of
`LatticeCoW.coRep`, and the empty environment, so that every transition contract is vacuous. -/
def refRep : CoRep 0 0 := ⟨LatticeCoW.reqRep, LatticeCoW.ansRep, voidEnv⟩

/-- The trivial representation. -/
def trueRep (V : Type) : MemRep V := ⟨fun _ _ _ _ _ => True, fun _ _ => trivial, fun _ _ => trivial⟩

/-- **A transition code with given code part** for the reference representations: its contracts
are vacuous (no memory holds the environment). -/
def refCode {α : Type} (c : StepCo α 0 0) (D : CodeData) : TransitionCode refRep c where
  ArgAt := trueRep α
  StateAt := trueRep c.σ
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

/-- The code part of `refCode c D` is `D`. -/
theorem codeData_refCode {α : Type} (c : StepCo α 0 0) (D : CodeData) :
    codeData (refCode c D) = D := rfl

/-- The reference Gram matrix (rank `0`). -/
def refG : Matrix (Fin 0) (Fin 0) ℚ := 0

/-- The reference representations meet the requirements of the lattice step. -/
theorem refRep_compatL (HO : HermiteOracle) (VO : VoronoiOracle) :
    LatticeCoW.Compat refRep HO VO refG refG where
  env h := h.elim
  ans h := h
  ans_none h := h
  shell _ _ _ _ _ _ _ h1 h := ⟨h1, h⟩

/-- The reference representations meet the requirements of the shell step. -/
theorem refRep_compatS : ShellCoW.Compat refRep refG refG where
  env h := h.elim
  ans h := h
  ans_mk h := h
  lattice h0 hp h1 h2 i1 i2 := ⟨h0, hp, h1, h2, i1, i2⟩

/-- The reference representations have the request layout of `reqRep`. -/
theorem refRep_layout : ReqLayout refRep := ⟨fun h => h, fun h => h⟩

/-- **Codes of Steps 4 and 5 with given code parts** for the reference representations. -/
def refSub (O : SquareHNFOracle) (SO : ShrunkSubspaceOracle)
    (c4 : StepCo (Machine.Step4Args 0 0) 0 0) (c5 : StepCo (Machine.Step5Args 0 0) 0 0)
    (D4 D5 : CodeData) : ShellCoW.SubCodes refRep O SO refG refG c4 c5 where
  T4 := refCode c4 D4
  T5 := refCode c5 D5
  arg4 _ _ := trivial
  arg5 _ _ := trivial

variable {PF : PointFilter} {O : SquareHNFOracle} {VO : VoronoiOracle}
  {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}

/-- A coroutine that answers `none` at once (for the reference instance). -/
def voidCo (α : Type) : StepCo α 0 0 := ⟨Unit, fun _ => .done none, fun _ _ => .done none⟩

/-- **The reference transition code of the whole recursion**: `machineCode` at the reference
instance (ranks `0`, the reference representations), with the given code parts `D4`, `D5` for the
codes of Steps 4 and 5. Its code part depends only on the cited codes `CV`, `CH`, `CS`, `CG`, the
point filter `P` and `D4`, `D5`. -/
def refMachineCode (CV : VoronoiCode VO) (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO)
    (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF) (D4 D5 : CodeData) :
    TransitionCode refRep
      (machineCo PF (LatticeCoW.hermiteOf O) VO GO SO refG refG (voidCo _) (voidCo _)) :=
  machineCode (refRep_compatL _ VO) refRep_compatS refRep_layout CV CH CS CG P
    (refSub O SO (voidCo _) (voidCo _) D4 D5)

/-- **The code of the whole recursion does not depend on the instance** (item 4): for every
instance (ranks `n`, `n'`, Gram matrices `G`, `G'`, shared representations `R`, coroutines `c4`,
`c5` of Steps 4 and 5), the code part of `machineCode` is that of the reference code
`refMachineCode` with the code parts of the codes `S` of Steps 4 and 5. So the code depends only on
the cited codes, the point filter and the code parts of `S.T4`, `S.T5`; the proof is `rfl`: no
routine of the lattice step, its backward pass, the shell step or the dispatcher reads `n`, `n'`,
`G`, `G'` other than from memory. -/
theorem codeData_machineCode {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {c4 : StepCo (Machine.Step4Args n n') n n'}
    {c5 : StepCo (Machine.Step5Args n n') n n'}
    (hR : LatticeCoW.Compat R (LatticeCoW.hermiteOf O) VO G G') (hR' : ShellCoW.Compat R G G')
    (hL : ReqLayout R) (CV : VoronoiCode VO) (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO)
    (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes R O SO G G' c4 c5) :
    codeData (machineCode hR hR' hL CV CH CS CG P S) =
      codeData (refMachineCode CV CH CS CG P (codeData S.T4) (codeData S.T5)) :=
  rfl

/-- `codeData_machineCode` for `lipCode` (the instance `lipMachine`, representations
`LatticeCoW.coRep G G'`). -/
theorem codeData_lipCode {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    (BS : BalancedSplit) (MO : MembershipOracle) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G')) :
    codeData (lipCode BS MO CV CH CS CG P S) =
      codeData (refMachineCode CV CH CS CG P (codeData S.T4) (codeData S.T5)) :=
  rfl

/-- **The driver depends only on the code part of its transition code**: `MachineDriver.program T`
is the driver of the reference transition code with the code part of `T`. -/
theorem driver_program_eq {R : CoRep n n'} {c : StepCo (Req n n') n n'} (T : TransitionCode R c) :
    MachineDriver.program T = MachineDriver.program (refCode (voidCo (Req 0 0)) (codeData T)) :=
  rfl

end Indep


/-! ### The integer table of a representative (the test of `intMat?`) -/

/-- One more entry `(k', i')` with `k' d + i' = e` in a row-major test of an `r × d` matrix. -/
theorem ok_step_rect {r d e : ℕ} {M : Matrix (Fin r) (Fin d) ℚ} {kk' ii' : ℕ} (hkd : kk' < r)
    (hid : ii' < d) (hnkd : kk' * d + ii' = e) (Ok : ℕ) (Pc : Prop) [Decidable Pc]
    (hP : (M ⟨kk', hkd⟩ ⟨ii', hid⟩).den = 1 ↔ Pc)
    (hok : Ok = if ∀ (k : Fin r) (i : Fin d), k.val * d + i.val < e → (M k i).den = 1 then 1
      else 0) :
    (if Pc then Ok else 0) =
      if ∀ (k : Fin r) (i : Fin d), k.val * d + i.val < e + 1 → (M k i).den = 1 then 1 else 0 := by
  have key : ∀ (k : Fin r) (i : Fin d), k.val * d + i.val = e →
      k = ⟨kk', hkd⟩ ∧ i = ⟨ii', hid⟩ := by
    intro k i h
    have h1 := ColTableW.rowcol_div_mod_cosets (a := k.val) i.2
    have h2 := ColTableW.rowcol_div_mod_cosets (a := kk') hid
    rw [h, ← hnkd] at h1
    exact ⟨Fin.ext (h1.1.symm.trans h2.1), Fin.ext (h1.2.symm.trans h2.2)⟩
  by_cases hc : Pc
  · rw [ite_eq_left hc, hok]
    refine if_congr ⟨fun hA k i hki => ?_, fun hA k i hki => hA k i (by omega)⟩ rfl rfl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hki with h | h
    · exact hA k i h
    · obtain ⟨rfl, rfl⟩ := key k i h
      exact hP.2 hc
  · rw [ite_eq_right hc, ite_eq_right]
    intro hA
    exact hc (hP.1 (hA _ _ (by simp only; omega)))

/-- Row-major indices of an `r × d` table are below `r d`. -/
theorem idx_lt_rect {r d k i : ℕ} (hk : k < r) (hi : i < d) : k * d + i < r * d := by
  have : k * d + i < (k + 1) * d := by rw [Nat.succ_mul]; omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hk)

namespace RepTabW

/-- The array of column pointers (preserved). -/
abbrev pp : Fin 24 := 0
/-- The number `d` of columns (preserved). -/
abbrev dd : Fin 24 := 1
/-- The number `r` of rows (preserved). -/
abbrev rr : Fin 24 := 2
/-- The frontier. -/
abbrev frontier : Fin 24 := 3
/-- The result: the integer table of the numerators, at the initial frontier. -/
abbrev resA : Fin 24 := 4
/-- Output: `1` if every entry is an integer, `0` otherwise. -/
abbrev ok : Fin 24 := 5
/-- Loop index: the entry `e = k d + i`. -/
abbrev e : Fin 24 := 6
/-- The row `k = e / d`. -/
abbrev k : Fin 24 := 7
/-- The column `i = e % d`. -/
abbrev i : Fin 24 := 8
/-- Scratch address. -/
abbrev a : Fin 24 := 9
/-- The address of the rational entry. -/
abbrev p : Fin 24 := 10
/-- The address of its numerator. -/
abbrev nn : Fin 24 := 11
/-- The address of its denominator. -/
abbrev b : Fin 24 := 12
/-- The digit count of the denominator. -/
abbrev lb : Fin 24 := 13
/-- The lowest digit of the denominator. -/
abbrev db : Fin 24 := 14
/-- Scratch address. -/
abbrev c : Fin 24 := 15
/-- Constant one. -/
abbrev one : Fin 24 := 16
/-- Constant two. -/
abbrev two : Fin 24 := 17
/-- Constant zero. -/
abbrev zero : Fin 24 := 18
/-- `r d`. -/
abbrev ndd : Fin 24 := 19
/-- `resA + 2`. -/
abbrev tA : Fin 24 := 20

/-- `ok ← 0` unless the digit count `lb` and the lowest digit `db` of a denominator are both `1`. -/
def denTest : Code .standard 24 := ram[
  if lb = one then [ if db = one then [ ok ← ok ] else [ ok ← zero ] ] else [ ok ← zero ] ]

/-- The denominator test. -/
theorem denTest_exec {w : ℕ} (y : Data 24) (hone : y.regs one = 1) (hzero : y.regs zero = 0) :
    ExecWithin w denTest y
      (y.set ok (if y.regs lb = 1 ∧ y.regs db = 1 then y.regs ok else 0)) 4 := by
  apply WP.execWithin
  unfold denTest
  wram_exec [hone, hzero]
  all_goals simp_all

/-- The entry `(k, i)`: the pointer to the numerator of entry `k` of column `i` in the table, and
the test of its denominator. -/
def body : Code .standard 24 := ram[
  k ← e / dd; i ← e % dd; a ← pp + i; a ← *a; a ← a + one; a ← a + k; p ← *a;
  nn ← *p; c ← tA + e; *c ← nn; b ← p + one; b ← *b; lb ← *b; b ← b + one; db ← *b;
  ⟪denTest⟫; e ← e + one ]

/-- All entries. -/
def loop : Code .standard 24 := .loop (.lt e ndd) body

/-- The header `r, d` of the table at the frontier, then the entries. -/
def program : Code .standard 24 := ram[
  one ← #1; two ← #2; zero ← #0; ok ← #1; resA ← frontier; ndd ← rr * dd; *resA ← rr;
  a ← resA + one; *a ← dd; tA ← resA + two; frontier ← tA + ndd; e ← #0; ⟪loop⟫ ]

/-- The instruction bound for an `r × d` matrix. -/
def time (r d : ℕ) : ℕ := 25 * (r * d) + 20

/-- The cells allocated: the table with its header. -/
def alloc (r d : ℕ) : ℕ := 2 + r * d

/-- The invariant after `n` entries. -/
def Inv (x : Data 24) {r d : ℕ} (M : Matrix (Fin r) (Fin d) ℚ) (f : ℕ) (n : ℕ) (y : Data 24) :
    Prop :=
  y.regs pp = x.regs pp ∧ y.regs dd = d ∧ y.regs rr = r ∧ y.regs resA = f ∧
    y.regs ndd = r * d ∧ y.regs tA = f + 2 ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
    y.regs frontier = f + 2 + r * d ∧
    y.regs ok = (if ∀ (k : Fin r) (i : Fin d), k.val * d + i.val < n → (M k i).den = 1 then 1
      else 0) ∧
    (∀ c < f, y.mem c = x.mem c) ∧ y.mem f = r ∧ y.mem (f + 1) = d ∧
    ∀ (k : Fin r) (i : Fin d), k.val * d + i.val < n →
      y.mem (f + 2 + (k.val * d + i.val)) = x.mem (x.mem (x.mem (x.regs pp + i) + 1 + k))

/-- **One entry.** -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {x : Data 24} {r d : ℕ} {M : Matrix (Fin r) (Fin d) ℚ}
    {f : ℕ} (hpp : x.regs pp + d ≤ f)
    (hP : ∀ i : Fin d, VecAt w x.mem (x.mem (x.regs pp + i)) (fun k : Fin r => M k i) f)
    (hfit : Fits w (f + alloc r d)) (y : Data 24) (hy : Inv x M f (y.regs e) y)
    (hlt : y.regs e < r * d) :
    ∃ z, ExecWithin w body y z 23 ∧ Inv x M f (y.regs e + 1) z ∧ z.regs e = y.regs e + 1 := by
  obtain ⟨n, hn⟩ : ∃ n, y.regs e = n := ⟨_, rfl⟩
  rw [hn] at hy hlt ⊢
  obtain ⟨hpp', hdd, hrr, hresA, hndd, htA, hone, hzero, hfr, hok, hmem, hA0, hA1, hcells⟩ := hy
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0] at hlt; simp at hlt
    · exact h0
  obtain ⟨kk', hkk'⟩ : ∃ v, n / d = v := ⟨_, rfl⟩
  obtain ⟨ii', hii'⟩ : ∃ v, n % d = v := ⟨_, rfl⟩
  have hid : ii' < d := hii' ▸ Nat.mod_lt _ hdpos
  have hkd : kk' < r := by rw [← hkk', Nat.div_lt_iff_lt_mul hdpos]; exact hlt
  have hnkd : kk' * d + ii' = n := by
    rw [← hkk', ← hii', Nat.mul_comm]; exact Nat.div_add_mod n d
  have hal : alloc r d = 2 + r * d := rfl
  have hVi := hP ⟨ii', hid⟩
  obtain ⟨hVb, -, hVe⟩ := hVi
  obtain ⟨hR1, hRnum, hRden⟩ := hVe ⟨kk', hkd⟩
  dsimp only at hR1 hRnum hRden
  obtain ⟨V, hV⟩ : ∃ v, x.mem (x.regs pp + ii') = v := ⟨_, rfl⟩
  rw [hV] at hVb hR1 hRnum hRden
  obtain ⟨R, hR⟩ : ∃ v, x.mem (V + 1 + kk') = v := ⟨_, rfl⟩
  rw [hR] at hR1 hRnum hRden
  obtain ⟨D, hD⟩ : ∃ v, x.mem (R + 1) = v := ⟨_, rfl⟩
  rw [hD] at hRden
  have hdpos' : 0 < (M ⟨kk', hkd⟩ ⟨ii', hid⟩).den := Rat.den_pos _
  have hdenb := hRden.2
  unfold blockEnd at hdenb
  have hlen1 : 1 ≤ digitLen w (M ⟨kk', hkd⟩ ⟨ii', hid⟩).den := digitLen_pos hw hdpos'
  have hfpi : Fits w (x.regs pp + ii') := hfit.of_le (by omega)
  have hfV : Fits w (V + 1 + kk') := hfit.of_le (by omega)
  have hfR : Fits w (R + 1) := hfit.of_le (by omega)
  have hfD : Fits w (D + 1) := hfit.of_le (by omega)
  have hfA : Fits w (f + 2 + n) := hfit.of_le (by rw [hal]; omega)
  have hfn : Fits w (n + 1) := hfit.of_le (by rw [hal]; omega)
  have r₁ : y.mem (x.regs pp + ii') = V := by rw [hmem _ (by omega), hV]
  have r₂ : y.mem (V + 1 + kk') = R := by rw [hmem _ (by omega), hR]
  have r₃ : y.mem R = x.mem R := hmem _ (by omega)
  have r₄ : y.mem (R + 1) = D := by rw [hmem _ (by omega), hD]
  have r₅ : y.mem D = x.mem D := hmem _ (by omega)
  have r₆ : y.mem (D + 1) = x.mem (D + 1) := hmem _ (by omega)
  have hDen := holds_eq_one_iff_cosets hw hRden.1
  unfold body
  wram_exec [hn, hdd, hpp', hkk', hii', r₁, hone, r₂, htA, r₃, r₄, r₅, r₆]
  refine WP.name fun y₁ hy₁ => ?_
  have e₁ : y₁.regs e = n := by subst hy₁; wram_simp [hn]
  have o₁ : y₁.regs one = 1 := by subst hy₁; wram_simp [hone]
  refine WP.of_execWithin (denTest_exec y₁ o₁ (by subst hy₁; wram_simp [hzero])) ?_
  wram_exec [e₁, o₁]
  have l₁ : y₁.regs lb = x.mem D := by subst hy₁; wram_simp
  have d₁ : y₁.regs db = x.mem (D + 1) := by subst hy₁; wram_simp
  have ok₁ : y₁.regs ok = y.regs ok := by subst hy₁; wram_simp
  have g₁ : ∀ q : Fin 24, q ≠ k → q ≠ i → q ≠ a → q ≠ p → q ≠ c → q ≠ nn → q ≠ b → q ≠ lb →
      q ≠ db → y₁.regs q = y.regs q := by
    intro q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    subst hy₁
    wram_simp
  have mA : y₁.mem (f + 2 + n) = x.mem R := by subst hy₁; wram_simp
  have mO : ∀ c', c' ≠ f + 2 + n → y₁.mem c' = y.mem c' := by
    intro c' h₁
    subst hy₁
    wram_simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c' hc' => ?_, ?_, ?_,
    fun k' i' hki => ?_⟩, by wram_simp⟩
  · wram_simp; rw [g₁ pp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hpp']
  · wram_simp; rw [g₁ dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hdd]
  · wram_simp; rw [g₁ rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hrr]
  · wram_simp; rw [g₁ resA (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hresA]
  · wram_simp; rw [g₁ ndd (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hndd]
  · wram_simp; rw [g₁ tA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), htA]
  · wram_simp; exact o₁
  · wram_simp; rw [g₁ zero (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hzero]
  · wram_simp; rw [g₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), hfr]
  · wram_simp
    rw [l₁, d₁, ok₁]
    exact ok_step_rect hkd hid hnkd _ _ hDen hok
  · wram_simp
    rw [mO c' (by omega)]
    exact hmem c' hc'
  · wram_simp; rw [mO f (by omega)]; exact hA0
  · wram_simp; rw [mO (f + 1) (by omega)]; exact hA1
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hki with h | h
    · rw [mO _ (by omega)]
      exact hcells k' i' h
    · have hk' : k'.val = kk' := by
        have h1 := ColTableW.rowcol_div_mod_cosets (a := k'.val) i'.2
        have h2 := ColTableW.rowcol_div_mod_cosets (a := kk') hid
        rw [h, ← hnkd] at h1
        exact h1.1.symm.trans h2.1
      have hi' : i'.val = ii' := by
        have h1 := ColTableW.rowcol_div_mod_cosets (a := k'.val) i'.2
        have h2 := ColTableW.rowcol_div_mod_cosets (a := kk') hid
        rw [h, ← hnkd] at h1
        exact h1.2.symm.trans h2.2
      rw [h, mA, hk', hi', hV, hR]

/-- **The integer table of a rational matrix given by columns** (refines the test of `intMat?`).
With an array at `pp` of `d` pointers below the frontier `f`, the pointer `i` to the column
`k ↦ M k i` of an `r × d` rational matrix (`VecAt`), `d` in `dd`, `r` in `rr`, and `f + alloc r d`
fitting a word, the program writes at `f` the integer table of the numerators of `M`
(`IntMatTableAt`; entries shared with the rationals), and sets `ok` to `1` iff every entry is an
integer, within `time r d = 25 r d + 20` instructions. Memory below `f` and the registers `pp`,
`dd`, `rr` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 24) {r d : ℕ} {M : Matrix (Fin r) (Fin d) ℚ} {f : ℕ}
    (hf : x.regs frontier = f) (hdd : x.regs dd = d) (hrr : x.regs rr = r)
    (hpp : x.regs pp + d ≤ f)
    (hP : ∀ i : Fin d, VecAt w x.mem (x.mem (x.regs pp + i)) (fun k : Fin r => M k i) f)
    (hfit : Fits w (f + alloc r d)) :
    ∃ y, ExecWithin w program x y (time r d) ∧
      y.regs ok = (if ∀ (k : Fin r) (i : Fin d), (M k i).den = 1 then 1 else 0) ∧
      y.regs resA = f ∧
      IntMatTableAt w y.mem f (Matrix.of fun (k : Fin r) (i : Fin d) => (M k i).num)
        (y.regs frontier) ∧
      y.regs frontier = f + alloc r d ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pp = x.regs pp ∧ y.regs dd = d ∧ y.regs rr = r := by
  have hal : alloc r d = 2 + r * d := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfe : Fits w (f + 2 + r * d) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hdd, hrr]
  refine WP.name fun y₁ hy₁ => ?_
  have he₁ : y₁.regs e = 0 := by subst hy₁; wram_simp
  have hI₁ : Inv x M f (y₁.regs e) y₁ := by
    rw [he₁]
    subst hy₁
    refine ⟨by wram_simp, by wram_simp [hdd], by wram_simp [hrr], by wram_simp [hf],
      by wram_simp [hdd, hrr], by wram_simp [hf], by wram_simp, by wram_simp,
      by wram_simp [hf, hdd, hrr], ?_, fun c hc => by wram_simp, by wram_simp [hf, hrr],
      by wram_simp [hf, hdd], fun k i hki => absurd hki (Nat.not_lt_zero _)⟩
    wram_simp
    exact (ite_eq_left fun k i h => h.elim).symm
  obtain ⟨y₂, hy₂, ⟨hpp₂, hdd₂, hrr₂, hresA₂, -, -, -, -, hfr₂, hok₂, hmem₂, hA0, hA1,
    hcells₂⟩, -⟩ := ExecWithin.loop_count (index := e) (limit := ndd) (body := body)
      (Inv x M f) (fun y hy => hy.2.2.2.2.1) (body_step hw hpp hP hfit)
      (by rw [he₁]; exact Nat.zero_le _) hI₁
  rw [he₁, Nat.sub_zero] at hy₂
  refine WP.of_execWithin hy₂ ⟨by unfold time; omega, ?_, hresA₂, ?_,
    by rw [hfr₂, hal]; omega, hmem₂, hpp₂, hdd₂, hrr₂⟩
  · rw [hok₂]
    exact if_congr ⟨fun h k i => h k i (idx_lt_rect k.2 i.2), fun h k i _ => h k i⟩ rfl rfl
  · refine intMatTableAt_iff.2 ⟨by rw [hfr₂], hA0, hA1, fun k i => ?_⟩
    have hc := hcells₂ k i (idx_lt_rect k.2 i.2)
    rw [hc, hfr₂]
    have hR := ((hP i).2.2 k).2.1
    simp only at hR
    simp only [Matrix.of_apply]
    exact (hR.mono_mem hmem₂).mono (by omega)

/-- **The integer table on renamed registers.** -/
theorem exec_rename {r' w : ℕ} (g : Fin 24 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {r d : ℕ} {M : Matrix (Fin r) (Fin d) ℚ} {f : ℕ}
    (hf : x.regs (g frontier) = f) (hdd : x.regs (g dd) = d) (hrr : x.regs (g rr) = r)
    (hpp : x.regs (g pp) + d ≤ f)
    (hP : ∀ i : Fin d, VecAt w x.mem (x.mem (x.regs (g pp) + i)) (fun k : Fin r => M k i) f)
    (hfit : Fits w (f + alloc r d)) :
    ∃ y, ExecWithin w (program.rename g) x y (time r d) ∧
      y.regs (g ok) = (if ∀ (k : Fin r) (i : Fin d), (M k i).den = 1 then 1 else 0) ∧
      y.regs (g resA) = f ∧
      IntMatTableAt w y.mem f (Matrix.of fun (k : Fin r) (i : Fin d) => (M k i).num)
        (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc r d ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pp) = x.regs (g pp) ∧ y.regs (g dd) = d ∧ y.regs (g rr) = r ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hdd hrr hpp hP hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end RepTabW


/-! ### The standard basis -/

/-- The columns of the identity matrix are the standard basis vectors. -/
theorem cols_one_eq_unitVecF (d : ℕ) :
    (fun i l : Fin d => (((1 : GL (Fin d) ℤ).1 l i : ℤ) : ℚ)) = unitVecF d := by
  funext i l
  simp only [Units.val_one, Matrix.one_apply, unitVecF, Pi.single_apply]
  by_cases h : l = i <;> simp [h]

/-- A list of vectors indexed through an equality of index types. -/
theorem vecListAt_cast {w : ℕ} {m : ℕ → ℕ} {p k d n f : ℕ} {V : Fin n → Fin k → ℚ}
    (hV : VecListAt w m p V f) (h : d = n) :
    VecListAt w m p (fun j : Fin d => V (Fin.cast h j)) f := by
  subst h
  exact hV

/-- The reindexed standard basis `castBasisF h` from the standard basis. -/
theorem vecListAt_castBasisF {w : ℕ} {m : ℕ → ℕ} {p d n f : ℕ}
    (hV : VecListAt w m p (unitVecF n) f) (h : d = n) : VecListAt w m p (castBasisF h) f :=
  vecListAt_cast hV h

/-- The input basis `inputBasisF n` from the standard basis. -/
theorem vecListAt_inputBasisF {w : ℕ} {m : ℕ → ℕ} {p n f : ℕ}
    (hV : VecListAt w m p (unitVecF n) f) : VecListAt w m p (inputBasisF n).get f := by
  have h : (inputBasisF n).get = fun j => unitVecF n (Fin.cast (length_inputBasisF n) j) := by
    funext i
    exact List.get_ofFn (unitVecF n) i
  rw [h]
  exact vecListAt_cast hV (length_inputBasisF n)

namespace UnitBasisW

/-- Bank register `0`: `GLOneW.dd`, `ColsOfIntW.pu`. -/
abbrev b0 : Fin 24 := 0
/-- Bank register `1`: `GLOneW.frontier`, `ColsOfIntW.frontier`. -/
abbrev b1 : Fin 24 := 1
/-- Bank register `2`: `GLOneW.res`, `ColsOfIntW.res`. -/
abbrev b2 : Fin 24 := 2
/-- The dimension `n` (preserved). -/
abbrev nn : Fin 24 := 16
/-- The frontier. -/
abbrev frontier : Fin 24 := 17
/-- The result: the list of the standard basis vectors. -/
abbrev res : Fin 24 := 18
/-- The identity record. -/
abbrev pid : Fin 24 := 19
/-- Scratch. -/
abbrev t : Fin 24 := 20

/-- **The standard basis of `ℚⁿ`** as a list of vectors: the identity of `GL_n(ℤ)` (`GLOneW`),
then its columns as rational vectors (`ColsOfIntW`). -/
def program : Code .standard 24 := ram[
  b0 ← nn; b1 ← frontier; ⟪GLOneW.program.rename (natBank (by norm_num))⟫; pid ← b2;
  frontier ← b1; t ← *pid; b0 ← t; b1 ← frontier;
  ⟪ColsOfIntW.program.rename (natBank (by norm_num))⟫; res ← b2; frontier ← b1 ]

/-- The instruction bound. -/
def time (n : ℕ) : ℕ := GLOneW.time n + ColsOfIntW.time n + 12

/-- The cells allocated. -/
def alloc (n : ℕ) : ℕ := GLOneW.alloc n + ColsOfIntW.alloc n

/-- **The standard basis on the word RAM.** For `w ≥ 2`, `n` in `nn` and `f + alloc n` fitting a
word, the program writes the list of the standard basis vectors of `ℚⁿ` (`VecListAt` of
`unitVecF n`) in `[f, f + alloc n)`, leaves its address in `res` and the frontier at
`f + alloc n`, within `time n` instructions. Memory below `f` and `nn` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 24) {n f : ℕ} (hn : x.regs nn = n)
    (hf : x.regs frontier = f) (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w program x y (time n) ∧ f ≤ y.regs res ∧
      VecListAt w y.mem (y.regs res) (unitVecF n) (y.regs frontier) ∧
      y.regs frontier = f + alloc n ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs nn = n := by
  have hal : alloc n = GLOneW.alloc n + ColsOfIntW.alloc n := rfl
  have hg := natBank_injective (k := 16) (n := 24) (by norm_num)
  have hne : ∀ q : Fin 24, 16 ≤ q.val → ∀ k : Fin 16, natBank (by norm_num) k ≠ q :=
    fun q hq k => natBank_ne _ hq k
  unfold program
  wram_exec [hn, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have e₀ : x₁.regs b0 = n := by subst hx₁; wram_simp
  have e₁ : x₁.regs b1 = f := by subst hx₁; wram_simp
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (GLOneW.exec_rename (natBank (k := 16) (n := 24) (by norm_num)) hg hw x₁ (dim := n)
    (f := f) e₀ e₁ (hfit.of_le (by rw [hal]; omega)))
    with y₁ ⟨hres₁, hGL, hfr₁, hmem₁, -, hout₁⟩
  have hres₁' : y₁.regs b2 = f := hres₁
  have hfr₁' : y₁.regs b1 = f + GLOneW.alloc n := hfr₁
  obtain ⟨hp1, hT, -⟩ := hGL y₁.mem (fun _ _ _ => rfl)
  have fF : Fits w f := hfit.of_le (by omega)
  have g₁ : ∀ q : Fin 24, 16 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (hne q hq)
  wram_exec [hres₁', hfr₁']
  refine WP.name fun x₂ hx₂ => ?_
  have e₂₀ : x₂.regs b0 = y₁.mem f := by subst hx₂; wram_simp
  have e₂₁ : x₂.regs b1 = f + GLOneW.alloc n := by subst hx₂; wram_simp
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : x₂.regs nn = y₁.regs nn := by subst hx₂; wram_simp
  wram_call (ColsOfIntW.exec_rename (natBank (k := 16) (n := 24) (by norm_num)) hg hw x₂
    (d := n) (M := (1 : GL (Fin n) ℤ).1) (f := f + GLOneW.alloc n) e₂₁
    (by show IntMatTableAt w x₂.mem (x₂.regs b0) _ _; rw [e₂₀, em₂]; exact hT)
    (hfit.of_le (by rw [hal]; omega)))
    with y₂ ⟨hres₂, hV, hfr₂, hmem₂, -, hout₂⟩
  have hres₂' : y₂.regs b2 = f + GLOneW.alloc n := hres₂
  have hfr₂' : y₂.regs b1 = f + GLOneW.alloc n + ColsOfIntW.alloc n := hfr₂
  rw [cols_one_eq_unitVecF] at hV
  have hV' : VecListAt w y₂.mem (f + GLOneW.alloc n) (unitVecF n)
      (f + GLOneW.alloc n + ColsOfIntW.alloc n) := hfr₂ ▸ hV
  have g₃ : ∀ q : Fin 24, 16 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (hne q hq)
  wram_exec [hres₂', hfr₂']
  refine ⟨by unfold time; omega, by wram_simp; omega, ?_, by wram_simp; rw [hal]; omega,
    fun c hc => ?_, ?_⟩
  · wram_simp
    exact hV'
  · wram_simp
    rw [hmem₂ c (by omega), em₂, hmem₁ c hc, em₁]
  · wram_simp
    rw [g₃ nn (by decide), g₂, g₁ nn (by decide)]
    subst hx₁; wram_simp [hn]

/-- **The standard basis on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 24 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n f : ℕ} (hn : x.regs (g nn) = n) (hf : x.regs (g frontier) = f)
    (hfit : Fits w (f + alloc n)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n) ∧ f ≤ y.regs (g res) ∧
      VecListAt w y.mem (y.regs (g res)) (unitVecF n) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc n ∧ (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g nn) = n ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hn hf hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end UnitBasisW


/-! ### Level F: heights for the rebasing, and the conversion unfolded -/

section ConvLevelF

/-- The largest bit size `ratBits` of the entries of a family of vectors. -/
def famHt {d k : ℕ} (V : Fin d → Fin k → ℚ) : ℕ :=
  Finset.univ.sup fun p : Fin d × Fin k => ratBits (V p.1 p.2)

/-- Every entry of a family is within `famHt`. -/
theorem ratBits_le_famHt {d k : ℕ} (V : Fin d → Fin k → ℚ) (i : Fin d) (j : Fin k) :
    ratBits (V i j) ≤ famHt V :=
  Finset.le_sup (f := fun p : Fin d × Fin k => ratBits (V p.1 p.2)) (Finset.mem_univ (i, j))

/-- The largest bit size of the entries of an element of `GL_d(ℤ)`. -/
def glHt {d : ℕ} (g : GL (Fin d) ℤ) : ℕ :=
  Finset.univ.sup fun p : Fin d × Fin d => ratBits (g.1 p.1 p.2 : ℚ)

/-- The largest bit size of the entries of a list of elements of `GL_d(ℤ)`. -/
def gensHt {d : ℕ} (l : List (GL (Fin d) ℤ)) : ℕ := l.foldr (fun g acc => max (glHt g) acc) 0

/-- Every entry of an element of the list is within `gensHt`. -/
theorem ratBits_le_gensHt {d : ℕ} {l : List (GL (Fin d) ℤ)} {g : GL (Fin d) ℤ} (hg : g ∈ l)
    (i j : Fin d) : ratBits (g.1 i j : ℚ) ≤ gensHt l := by
  have h1 : ratBits (g.1 i j : ℚ) ≤ glHt g :=
    Finset.le_sup (f := fun p : Fin d × Fin d => ratBits (g.1 p.1 p.2 : ℚ)) (Finset.mem_univ (i, j))
  refine h1.trans ?_
  induction l with
  | nil => exact absurd hg List.not_mem_nil
  | cons x xs ih =>
    simp only [gensHt, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hg with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- `|num q| ≤ 2^{ratBits q}`. -/
theorem natAbs_num_le_two_pow_ratBits (q : ℚ) : q.num.natAbs ≤ 2 ^ ratBits q := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q.num.natAbs
  have h' : 2 ^ (Nat.log 2 q.num.natAbs).succ ≤ 2 ^ ratBits q :=
    Nat.pow_le_pow_right (by norm_num) (by unfold ratBits; omega)
  omega

/-- `den q ≤ 2^{ratBits q}`. -/
theorem den_le_two_pow_ratBits (q : ℚ) : q.den ≤ 2 ^ ratBits q := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q.den
  have h' : 2 ^ (Nat.log 2 q.den).succ ≤ 2 ^ ratBits q :=
    Nat.pow_le_pow_right (by norm_num) (by unfold ratBits; omega)
  omega

/-- The entries of a family have numerators and denominators at most `2^{famHt}`. -/
theorem num_den_le_famHt {d k : ℕ} (V : Fin d → Fin k → ℚ) (i : Fin d) (j : Fin k) :
    (V i j).num.natAbs ≤ 2 ^ famHt V ∧ (V i j).den ≤ 2 ^ famHt V :=
  ⟨(natAbs_num_le_two_pow_ratBits _).trans (Nat.pow_le_pow_right (by norm_num)
      (ratBits_le_famHt V i j)),
    (den_le_two_pow_ratBits _).trans (Nat.pow_le_pow_right (by norm_num) (ratBits_le_famHt V i j))⟩

/-- The entries of the reindexed standard basis are `0` or `1`. -/
theorem num_den_castBasisF_le {d n : ℕ} (h : d = n) (b : ℕ) (i : Fin d) (j : Fin n) :
    (castBasisF h i j).num.natAbs ≤ 2 ^ b ∧ (castBasisF h i j).den ≤ 2 ^ b := by
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  simp only [castBasisF, unitVecF, Pi.single_apply]
  split_ifs <;> simp [hb]

/-- **`readAnswerF` unfolded**: on a coset of rank `n`, the integrality test of the
representative images and, if it passes, their numerators with the reindexed generators. -/
theorem readAnswerF_eq_ite {n n' : ℕ} (D : CosetF n n') (h : D.d = n) :
    readAnswerF D =
      if ∀ (k : Fin n') (i : Fin n), (D.rep (Fin.cast h.symm i) k).den = 1 then
        some (Matrix.of fun (k : Fin n') (i : Fin n) => (D.rep (Fin.cast h.symm i) k).num,
          D.gens.map fun g => Matrix.of fun i j => g.1 (Fin.cast h.symm i) (Fin.cast h.symm j))
      else none := by
  rw [readAnswerF_of_eq D h]
  unfold intMat?
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (fun k i => h₁ k i) h₂
  · exact absurd (fun k i => h₂ k i) h₁
  · rfl

/-- **`toAnswerF` on a coset of rank `n`**: the rebasing onto the standard basis, then
`readAnswerF`. -/
theorem toAnswerF_some_of_eq {n n' : ℕ} (C : CosetF n n') (h : C.d = n) :
    toAnswerF (some C) = (C.rebase (castBasisF h)).bind readAnswerF := by
  show (if h : C.d = n then (C.rebase (castBasisF h)).bind readAnswerF else none) = _
  rw [dite_eq_left h]

/-- `toAnswerF` on a coset of another rank. -/
theorem toAnswerF_some_of_ne {n n' : ℕ} (C : CosetF n n') (h : ¬C.d = n) :
    toAnswerF (some C) = none := by
  show (if h : C.d = n then (C.rebase (castBasisF h)).bind readAnswerF else none) = _
  rw [dite_eq_right h]

/-- **The generators as printer input**: a list of elements of `GL_d(ℤ)` (`GLListAt`) is a list
of integer tables (`IntMatrixListAt`) of their matrices, reindexed along `d = n`. -/
theorem intMatrixListAt_of_glListAt {w : ℕ} {m : ℕ → ℕ} {q d n f : ℕ}
    {l : List (GL (Fin d) ℤ)} (h : d = n) (hl : GLListAt w m q l f) :
    IntMatrixListAt w m q
      (l.map fun g => Matrix.of fun i j : Fin n => g.1 (Fin.cast h.symm i) (Fin.cast h.symm j))
      f := by
  subst h
  obtain ⟨hq, hlen, hk⟩ := hl
  refine ⟨by simp only [List.length_map]; omega, by simp only [List.length_map]; exact hlen,
    fun i hi => ?_⟩
  have hi' : i < l.length := by simpa using hi
  have hT := hk i hi'
  simp only [List.getElem_map]
  have e : (Matrix.of fun i' j' : Fin d => (l[i]).1 (Fin.cast rfl i') (Fin.cast rfl j')) =
      (l[i]).1 := by
    ext i' j'
    simp
  rw [e]
  exact hT

end ConvLevelF


/-! ### The answer conversion `toAnswerF` on the word RAM -/

namespace ToAnswerW

/-- `UnitBasisW.nn` in the bank. -/
abbrev uNn : Fin 245 := 16
/-- `UnitBasisW.frontier` in the bank. -/
abbrev uFr : Fin 245 := 17
/-- `UnitBasisW.res` in the bank. -/
abbrev uRes : Fin 245 := 18
/-- `RebaseW.pc` in the bank. -/
abbrev rPc : Fin 245 := 192
/-- `RebaseW.ps` in the bank. -/
abbrev rPs : Fin 245 := 193
/-- `RebaseW.beta` in the bank. -/
abbrev rBeta : Fin 245 := 194
/-- `RebaseW.half` in the bank. -/
abbrev rHalf : Fin 245 := 195
/-- `RebaseW.frontier` in the bank. -/
abbrev rFr : Fin 245 := 196
/-- `RebaseW.res` in the bank. -/
abbrev rRes : Fin 245 := 197
/-- `RepTabW.pp` in the bank. -/
abbrev tPp : Fin 245 := 0
/-- `RepTabW.dd` in the bank. -/
abbrev tDd : Fin 245 := 1
/-- `RepTabW.rr` in the bank. -/
abbrev tRr : Fin 245 := 2
/-- `RepTabW.frontier` in the bank. -/
abbrev tFr : Fin 245 := 3
/-- `RepTabW.resA` in the bank. -/
abbrev tRes : Fin 245 := 4
/-- `RepTabW.ok` in the bank. -/
abbrev tOk : Fin 245 := 5
/-- Input: the answer `T₀` (`OptCosetAt`; preserved). -/
abbrev pa : Fin 245 := 221
/-- Input: the matrix `G` (`MatAt`; its header gives `n`; preserved). -/
abbrev pg : Fin 245 := 222
/-- The radix (preserved). -/
abbrev beta : Fin 245 := 223
/-- `w / 2` (preserved). -/
abbrev half : Fin 245 := 224
/-- The frontier. -/
abbrev frontier : Fin 245 := 225
/-- Output: `0` for the answer `none`, `1` for `some (U, S)`. -/
abbrev flag : Fin 245 := 226
/-- Output: the integer table of `U`. -/
abbrev pu : Fin 245 := 227
/-- Output: the list of the tables of `S`. -/
abbrev ps : Fin 245 := 228
/-- The tag of an optional coset. -/
abbrev tg : Fin 245 := 229
/-- The coset `C`. -/
abbrev pc : Fin 245 := 230
/-- Its rank. -/
abbrev dd : Fin 245 := 231
/-- The dimension `n`. -/
abbrev nn : Fin 245 := 232
/-- The standard basis. -/
abbrev pb : Fin 245 := 233
/-- The rebased coset (`OptCosetAt`). -/
abbrev pr : Fin 245 := 234
/-- The rebased coset (`CosetAt`). -/
abbrev pc2 : Fin 245 := 235
/-- Its representative images. -/
abbrev prep : Fin 245 := 236
/-- Constant one. -/
abbrev one : Fin 245 := 237
/-- Constant zero. -/
abbrev zero : Fin 245 := 238
/-- Constant two. -/
abbrev two : Fin 245 := 239
/-- Constant three. -/
abbrev three : Fin 245 := 240
/-- Scratch. -/
abbrev t : Fin 245 := 241
/-- The result of the integrality test. -/
abbrev ok : Fin 245 := 242

/-- **The table phase** (`readAnswerF` on the rebased coset at `pr`, tag `1`): the addresses of
its representative images and generators, the integer table of the images (`RepTabW`), and the
flag. -/
def tabPhase : Code .standard 245 := ram[
  t ← pr + one; pc2 ← *t; t ← pc2 + two; prep ← *t; t ← pc2 + three; ps ← *t;
  tPp ← prep + two; tDd ← nn; t ← prep + one; tRr ← *t; tFr ← frontier;
  ⟪RepTabW.program.rename (natBank (by norm_num))⟫; pu ← tRes; frontier ← tFr; ok ← tOk;
  if ok = one then [ flag ← one ] else [ flag ← zero ] ]

/-- The instruction bound of the table phase. -/
def tabTime (n n' : ℕ) : ℕ := RepTabW.time n' n + 30

set_option maxHeartbeats 4000000 in
/-- **The table phase on the word RAM**: on a rebased coset `C'` of rank `n` at `pr` (tag `1`),
it writes the answer `readAnswerF C'` (`AnswerAt` in `flag`, `pu`, `ps`). -/
theorem tabPhase_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 245) {n n' : ℕ} {C' : CosetF n n'}
    {F : ℕ} (hd : C'.d = n) (hF : x.regs frontier = F) (hn : x.regs nn = n)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2) (h3 : x.regs three = 3)
    (hC : OptCosetAt w x.mem (x.regs pr) (some C') F)
    (hfit : Fits w (F + RepTabW.alloc n' n)) :
    ∃ y, ExecWithin w tabPhase x y (tabTime n n') ∧
      AnswerAt w y.mem (y.regs flag) (y.regs pu) (y.regs ps) (readAnswerF C') (y.regs frontier) ∧
      y.regs frontier = F + RepTabW.alloc n' n ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ j : Fin 245, 221 ≤ j.val → j ≠ flag → j ≠ pu → j ≠ ps → j ≠ frontier → j ≠ t →
        j ≠ pc2 → j ≠ prep → j ≠ ok → y.regs j = x.regs j := by
  obtain ⟨Pr, hPr⟩ : ∃ p, x.regs pr = p := ⟨_, rfl⟩
  rw [hPr] at hC
  obtain ⟨hPr2, -, hCa⟩ := hC
  obtain ⟨Pc, hPc⟩ : ∃ p, x.mem (Pr + 1) = p := ⟨_, rfl⟩
  rw [hPc] at hCa
  obtain ⟨hPc4, -, -, hrep, hgens⟩ := hCa
  obtain ⟨Pp, hPp⟩ : ∃ p, x.mem (Pc + 2) = p := ⟨_, rfl⟩
  obtain ⟨Pg, hPg⟩ : ∃ p, x.mem (Pc + 3) = p := ⟨_, rfl⟩
  rw [hPp] at hrep
  rw [hPg] at hgens
  have hrep' := hrep
  obtain ⟨hPpb, hPpd, hPpn, hcols⟩ := hrep'
  have hal : RepTabW.alloc n' n = 2 + n' * n := rfl
  have f1 : Fits w (Pr + 1) := hfit.of_le (by omega)
  have f2 : Fits w (Pc + 2) := hfit.of_le (by omega)
  have f3 : Fits w (Pc + 3) := hfit.of_le (by omega)
  have f4 : Fits w (Pp + 2) := hfit.of_le (by omega)
  have f5 : Fits w (Pp + 1) := hfit.of_le (by omega)
  have hg := natBank_injective (k := 24) (n := 245) (by norm_num)
  have hne : ∀ q : Fin 245, 221 ≤ q.val → ∀ k : Fin 24, natBank (by norm_num) k ≠ q :=
    fun q hq k => natBank_ne _ (le_trans (by norm_num) hq) k
  unfold tabPhase
  wram_exec [hPr, h1, h2, h3, hPc, hPp, hPg, hn, hF, hPpn]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs tPp = Pp + 2 := by subst hx₁; wram_simp
  have e₂ : x₁.regs tDd = n := by subst hx₁; wram_simp
  have e₃ : x₁.regs tRr = n' := by subst hx₁; wram_simp
  have e₄ : x₁.regs tFr = F := by subst hx₁; wram_simp
  have e₅ : x₁.regs ps = Pg := by subst hx₁; wram_simp
  have g₁ : ∀ j : Fin 245, 221 ≤ j.val → j ≠ ps → j ≠ t → j ≠ pc2 → j ≠ prep →
      x₁.regs j = x.regs j := by
    intro j hj a₁ a₂ a₃ a₄
    have b₁ : j ≠ tPp := fun h => by rw [h] at hj; simp at hj
    have b₂ : j ≠ tDd := fun h => by rw [h] at hj; simp at hj
    have b₃ : j ≠ tRr := fun h => by rw [h] at hj; simp at hj
    have b₄ : j ≠ tFr := fun h => by rw [h] at hj; simp at hj
    subst hx₁; wram_simp
  -- the integer table of the representative images
  have hcolsV : ∀ i : Fin n, VecAt w x₁.mem (x₁.mem (x₁.regs tPp + i))
      (fun k : Fin n' => (Matrix.of fun (k : Fin n') (i : Fin n) =>
        C'.rep (Fin.cast hd.symm i) k) k i) F := by
    intro i
    rw [e₁, em₁]
    have := hcols (Fin.cast hd.symm i)
    simp only [Fin.val_cast] at this
    rw [show Pp + 2 + (i : ℕ) = Pp + 2 + ((Fin.cast hd.symm i : Fin C'.d) : ℕ) from rfl]
    exact this
  wram_call (RepTabW.exec_rename (natBank (k := 24) (n := 245) (by norm_num)) hg hw x₁
    (r := n') (d := n)
    (M := Matrix.of fun (k : Fin n') (i : Fin n) => C'.rep (Fin.cast hd.symm i) k) (f := F)
    e₄ e₂ e₃ (by show x₁.regs tPp + n ≤ F; rw [e₁]; have := hd ▸ hPpb; omega) hcolsV hfit)
    with y₁ ⟨hok₁, hres₁, hT₁, hfr₁, hmem₁, -, -, -, hout₁⟩
  have hok₁' : y₁.regs tOk = (if ∀ (k : Fin n') (i : Fin n),
      (C'.rep (Fin.cast hd.symm i) k).den = 1 then 1 else 0) := hok₁
  have hres₁' : y₁.regs tRes = F := hres₁
  have hfr₁' : y₁.regs tFr = F + RepTabW.alloc n' n := hfr₁
  have g₂ : ∀ q : Fin 245, 221 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (hne q hq)
  have hgl : GLListAt w y₁.mem Pg C'.gens (F + RepTabW.alloc n' n) :=
    (hgens.mono_mem fun c hc => by rw [hmem₁ c hc, em₁]).mono (by omega)
  have hT₁' : IntMatTableAt w y₁.mem F
      (Matrix.of fun (k : Fin n') (i : Fin n) => (C'.rep (Fin.cast hd.symm i) k).num)
      (F + RepTabW.alloc n' n) := by
    rw [← hfr₁]
    exact hT₁
  have hone₁ : y₁.regs one = 1 := by
    rw [g₂ one (by decide), g₁ one (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h1
  have hzero₁ : y₁.regs zero = 0 := by
    rw [g₂ zero (by decide), g₁ zero (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    exact h0
  rw [readAnswerF_eq_ite C' hd]
  by_cases hint : ∀ (k : Fin n') (i : Fin n), (C'.rep (Fin.cast hd.symm i) k).den = 1
  · rw [ite_eq_left hint] at hok₁' ⊢
    wram_exec [hres₁', hfr₁', hok₁', hone₁]
    refine ⟨by unfold tabTime; omega, ⟨?_, ?_, ?_⟩, by wram_simp, fun c hc => ?_, fun j hj a₁ a₂ a₃
      a₄ a₅ a₆ a₇ a₈ => ?_⟩
    · wram_simp
    · wram_simp
      exact hT₁'
    · wram_simp
      rw [g₂ ps (by decide), e₅]
      exact intMatrixListAt_of_glListAt hd hgl
    · wram_simp
      rw [hmem₁ c hc, em₁]
    · wram_simp
      rw [g₂ j hj, g₁ j hj a₃ a₅ a₆ a₇]
  · rw [ite_eq_right hint] at hok₁' ⊢
    wram_exec [hres₁', hfr₁', hok₁', hone₁]
    refine ⟨by unfold tabTime; omega, ?_, by wram_simp, fun c hc => ?_, fun j hj a₁ a₂ a₃
      a₄ a₅ a₆ a₇ a₈ => ?_⟩
    · show _ = 0
      wram_simp
      exact hzero₁
    · wram_simp
      rw [hmem₁ c hc, em₁]
    · wram_simp
      rw [g₂ j hj, g₁ j hj a₃ a₅ a₆ a₇]

/-- **The conversion of a coset of rank `n`** (`toAnswerF (some C)` for `C.d = n`): the standard
basis (`UnitBasisW`), the rebasing onto it (`RebaseW`, `C.rebase (castBasisF h)`), and on success
the table phase (`readAnswerF`). -/
def convPhase : Code .standard 245 := ram[
  uNn ← nn; uFr ← frontier; ⟪UnitBasisW.program.rename (natBank (by norm_num))⟫; pb ← uRes;
  frontier ← uFr; rPc ← pc; rPs ← pb; rBeta ← beta; rHalf ← half; rFr ← frontier;
  ⟪RebaseW.program.rename (natBank (by norm_num))⟫; pr ← rRes; frontier ← rFr; tg ← *pr;
  if tg = zero then [ flag ← zero ] else [ ⟪tabPhase⟫ ] ]

/-- The instruction bound (and allocation) of the conversion of a coset `C` of rank `n`: the
standard basis, the rebasing at the heights of `C` (`famHt C.src`, `gensHt C.gens`,
`famHt C.rep`), and the table phase. -/
def convTime (n n' : ℕ) (C : CosetF n n') : ℕ :=
  UnitBasisW.time n + UnitBasisW.alloc n +
    RebaseW.time n n' C.d (famHt C.src) (gensHt C.gens) (famHt C.rep) C.gens.length +
    RebaseW.alloc n n' C.d (famHt C.src) (gensHt C.gens) (famHt C.rep) C.gens.length +
    tabTime n n' + RepTabW.alloc n' n + 50

set_option maxHeartbeats 4000000 in
/-- **The conversion of a coset of rank `n` on the word RAM**: for a coset `C` at `pc`
(`CosetAt`) with `C.d = n`, `convPhase` writes the answer `toAnswerF (some C)` (`AnswerAt` in
`flag`, `pu`, `ps`) within `convTime n n' C` instructions and cells. -/
theorem convPhase_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 245) {n n' : ℕ} {C : CosetF n n'}
    {f : ℕ} (hd : C.d = n) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hn : x.regs nn = n) (h0 : x.regs zero = 0)
    (h1 : x.regs one = 1) (h2 : x.regs two = 2) (h3 : x.regs three = 3)
    (hC : CosetAt w x.mem (x.regs pc) C f) (hfit : Fits w (f + convTime n n' C)) :
    ∃ y, ExecWithin w convPhase x y (convTime n n' C) ∧
      AnswerAt w y.mem (y.regs flag) (y.regs pu) (y.regs ps) (toAnswerF (some C))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + convTime n n' C ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half ∧
      y.regs pa = x.regs pa ∧ y.regs pg = x.regs pg := by
  obtain ⟨Pc, hPc⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  rw [hPc] at hC
  obtain ⟨A₁, hA₁⟩ : ∃ A, UnitBasisW.alloc n = A := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A,
      RebaseW.alloc n n' C.d (famHt C.src) (gensHt C.gens) (famHt C.rep) C.gens.length = A :=
    ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T,
      RebaseW.time n n' C.d (famHt C.src) (gensHt C.gens) (famHt C.rep) C.gens.length = T :=
    ⟨_, rfl⟩
  have hT : convTime n n' C = UnitBasisW.time n + A₁ + T₂ + A₂ + tabTime n n' +
      RepTabW.alloc n' n + 50 := by rw [← hA₁, ← hA₂, ← hT₂]; rfl
  rw [hT] at hfit ⊢
  have hg24 := natBank_injective (k := 24) (n := 245) (by norm_num)
  have hg221 := natBank_injective (k := 221) (n := 245) (by norm_num)
  have hne24 : ∀ q : Fin 245, 221 ≤ q.val → ∀ k : Fin 24, natBank (by norm_num) k ≠ q :=
    fun q hq k => natBank_ne _ (le_trans (by norm_num) hq) k
  have hne221 : ∀ q : Fin 245, 221 ≤ q.val → ∀ k : Fin 221, natBank (by norm_num) k ≠ q :=
    fun q hq k => natBank_ne _ hq k
  -- 1. the standard basis
  unfold convPhase
  wram_exec [hn, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs uNn = n := by subst hx₁; wram_simp
  have e₂ : x₁.regs uFr = f := by subst hx₁; wram_simp
  have k₁ : ∀ j : Fin 245, 221 ≤ j.val → x₁.regs j = x.regs j := by
    intro j hj
    have b₁ : j ≠ uNn := fun h => by rw [h] at hj; simp at hj
    have b₂ : j ≠ uFr := fun h => by rw [h] at hj; simp at hj
    subst hx₁; wram_simp
  wram_call (UnitBasisW.exec_rename (natBank (k := 24) (n := 245) (by norm_num)) hg24 hw x₁
    (n := n) (f := f) e₁ e₂ (hfit.of_le (by rw [hA₁]; omega)))
    with y₁ ⟨hres₁, hV₁, hfr₁, hmem₁, -, hout₁⟩
  obtain ⟨PB, hPB⟩ : ∃ p, y₁.regs uRes = p := ⟨_, rfl⟩
  have hres₁' : f ≤ PB := hPB ▸ hres₁
  have hfr₁' : y₁.regs uFr = f + A₁ := by rw [← hA₁]; exact hfr₁
  have hV₁' : VecListAt w y₁.mem PB (unitVecF n) (f + A₁) := by
    rw [← hPB, ← hA₁, ← hfr₁]; exact hV₁
  have g₁ : ∀ j : Fin 245, 221 ≤ j.val → y₁.regs j = x.regs j := fun j hj =>
    (hout₁ j (hne24 j hj)).trans (k₁ j hj)
  -- 2. the rebasing onto the standard basis
  wram_exec [hPB, hfr₁', g₁ pc (by decide), hPc, g₁ beta (by decide), hbeta,
    g₁ half (by decide), hhalf]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have e₃ : x₂.regs rPc = Pc := by subst hx₂; wram_simp
  have e₄ : x₂.regs rPs = PB := by subst hx₂; wram_simp
  have e₅ : x₂.regs rBeta = radix w := by subst hx₂; wram_simp
  have e₆ : x₂.regs rHalf = w / 2 := by subst hx₂; wram_simp
  have e₇ : x₂.regs rFr = f + A₁ := by subst hx₂; wram_simp
  have k₂ : ∀ j : Fin 245, 221 ≤ j.val → j ≠ pb → j ≠ frontier → x₂.regs j = y₁.regs j := by
    intro j hj a₁ a₂
    have b₁ : j ≠ rPc := fun h => by rw [h] at hj; simp at hj
    have b₂ : j ≠ rPs := fun h => by rw [h] at hj; simp at hj
    have b₃ : j ≠ rBeta := fun h => by rw [h] at hj; simp at hj
    have b₄ : j ≠ rHalf := fun h => by rw [h] at hj; simp at hj
    have b₅ : j ≠ rFr := fun h => by rw [h] at hj; simp at hj
    subst hx₂; wram_simp
  have hmem₁' : ∀ c < f, x₂.mem c = x.mem c := fun c hc => by rw [em₂, hmem₁ c hc, em₁]
  have hC₂ : CosetAt w x₂.mem Pc C (f + A₁) := (hC.mono_mem hmem₁').mono (by omega)
  have hS₂ : VecListAt w x₂.mem PB (castBasisF hd) (f + A₁) := by
    rw [em₂]; exact vecListAt_castBasisF hV₁' hd
  wram_call (RebaseW.exec_rename (natBank (k := 221) (n := 245) (by norm_num)) hg221 hw x₂
    (C := C) (src' := castBasisF hd) (f := f + A₁) (b := famHt C.src) (βg := gensHt C.gens)
    (βr := famHt C.rep) e₅ e₆ e₇
    (by show CosetAt w x₂.mem (x₂.regs rPc) C (f + A₁); rw [e₃]; exact hC₂)
    (by show VecListAt w x₂.mem (x₂.regs rPs) (castBasisF hd) (f + A₁); rw [e₄]; exact hS₂)
    (num_den_le_famHt C.src) (num_den_castBasisF_le hd _)
    (fun g hg i j => ratBits_le_gensHt hg i j) (ratBits_le_famHt C.rep)
    (hfit.of_le (by rw [hA₂]; omega)))
    with y₂ ⟨hO₂, hres₂, hfr₂, hmem₂, -, -, -, -, hout₂⟩
  obtain ⟨PR, hPR⟩ : ∃ p, y₂.regs rRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs rFr = F := ⟨_, rfl⟩
  have hO₂' : OptCosetAt w y₂.mem PR (C.rebase (castBasisF hd)) F₂ := by
    rw [← hPR, ← hF₂]; exact hO₂
  have hres₂' : f + A₁ ≤ PR := hPR ▸ hres₂
  have hfr₂' : F₂ ≤ f + A₁ + A₂ := by rw [← hF₂, ← hA₂]; exact hfr₂
  have g₂ : ∀ j : Fin 245, 221 ≤ j.val → j ≠ pb → j ≠ frontier → y₂.regs j = x.regs j :=
    fun j hj a₁ a₂ => ((hout₂ j (hne221 j hj)).trans (k₂ j hj a₁ a₂)).trans (g₁ j hj)
  have hPRF : PR + 2 ≤ F₂ := by
    cases h : C.rebase (castBasisF hd) with
    | none => rw [h] at hO₂'; exact hO₂'.1
    | some C' => rw [h] at hO₂'; exact hO₂'.1
  have fPR : Fits w PR := hfit.of_le (by omega)
  have hmem₂' : ∀ c < f, y₂.mem c = x.mem c := fun c hc => by
    rw [hmem₂ c (by omega), hmem₁' c hc]
  rw [toAnswerF_some_of_eq C hd]
  cases hreb : C.rebase (castBasisF hd) with
  | none =>
    rw [hreb] at hO₂'
    obtain ⟨-, ht0⟩ := hO₂'
    have hz₂ : y₂.regs zero = 0 := by
      rw [g₂ zero (by decide) (by decide) (by decide)]; exact h0
    wram_exec [hPR, hF₂, ht0, hz₂]
    refine ⟨?_, by wram_simp; omega, by wram_simp; omega,
      fun c hc => by wram_simp; exact hmem₂' c hc, ?_, ?_, ?_, ?_⟩
    · show _ = 0
      wram_simp
    · wram_simp; exact g₂ beta (by decide) (by decide) (by decide)
    · wram_simp; exact g₂ half (by decide) (by decide) (by decide)
    · wram_simp; exact g₂ pa (by decide) (by decide) (by decide)
    · wram_simp; exact g₂ pg (by decide) (by decide) (by decide)
  | some C' =>
    rw [hreb] at hO₂'
    have hO₂c := hO₂'
    obtain ⟨-, ht1, -⟩ := hO₂c
    have ht1' : y₂.mem PR ≠ 0 := by rw [ht1]; omega
    have hz₂ : y₂.regs zero = 0 := by
      rw [g₂ zero (by decide) (by decide) (by decide)]; exact h0
    have hd' : C'.d = n := by
      obtain ⟨P, P', -, -, -, rfl⟩ := CosetF.rebase_spec hreb
      exact hd
    wram_exec [hPR, hF₂, ht1, ht1', hz₂]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have k₃ : ∀ j : Fin 245, j ≠ pr → j ≠ frontier → j ≠ tg → x₃.regs j = y₂.regs j := by
      intro j a₁ a₂ a₃; subst hx₃; wram_simp
    wram_call (tabPhase_exec hw x₃ (C' := C') (F := F₂) hd' (by subst hx₃; wram_simp)
      (by rw [k₃ nn (by decide) (by decide) (by decide), g₂ nn (by decide) (by decide)
        (by decide)]; exact hn)
      (by rw [k₃ zero (by decide) (by decide) (by decide)]; exact hz₂)
      (by rw [k₃ one (by decide) (by decide) (by decide), g₂ one (by decide) (by decide)
        (by decide)]; exact h1)
      (by rw [k₃ two (by decide) (by decide) (by decide), g₂ two (by decide) (by decide)
        (by decide)]; exact h2)
      (by rw [k₃ three (by decide) (by decide) (by decide), g₂ three (by decide) (by decide)
        (by decide)]; exact h3)
      (by rw [em₃, show x₃.regs pr = PR by subst hx₃; wram_simp]; exact hO₂')
      (hfit.of_le (by omega)))
      with y ⟨hY, hfrY, hmemY, hframeY⟩
    refine ⟨by omega, hY, by omega, by omega, fun c hc => by rw [hmemY c (by omega), em₃,
      hmem₂' c hc], ?_, ?_, ?_, ?_⟩
    · rw [hframeY beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), k₃ beta (by decide) (by decide) (by decide),
        g₂ beta (by decide) (by decide) (by decide)]
    · rw [hframeY half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), k₃ half (by decide) (by decide) (by decide),
        g₂ half (by decide) (by decide) (by decide)]
    · rw [hframeY pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), k₃ pa (by decide) (by decide) (by decide),
        g₂ pa (by decide) (by decide) (by decide)]
    · rw [hframeY pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), k₃ pg (by decide) (by decide) (by decide),
        g₂ pg (by decide) (by decide) (by decide)]

/-- **The answer conversion** `toAnswerF` (Algorithm 1.1, line 20) on the word RAM: on the
answer at `pa` (`OptCosetAt`), the flag `0` for `none` and for a coset of a rank other than `n`
(read from the header of `G` at `pg`); otherwise `convPhase`. -/
def program : Code .standard 245 := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3; tg ← *pa;
  if tg = zero then [ flag ← zero ] else [
    t ← pa + one; pc ← *t; dd ← *pc; nn ← *pg;
    if dd = nn then [ ⟪convPhase⟫ ] else [ flag ← zero ] ] ]

/-- **The instruction bound (and allocation) of the answer conversion**, on the answer `T₀`:
`20` for `none`; for a coset `C`, `convTime n n' C + 30` (the standard basis of `ℚⁿ`, the
rebasing of `C` onto it at the heights of `C`, and the integer table of the representative). -/
def time (n n' : ℕ) : Option (CosetF n n') → ℕ
  | none => 20
  | some C => convTime n n' C + 30

set_option maxHeartbeats 4000000 in
/-- **The answer conversion on the word RAM** (refines `toAnswerF` exactly, on every optional
coset). For `w ≥ 2`, the answer `T₀` at `pa` (`OptCosetAt`) and `G` at `pg` (`MatAt`, giving
`n`) below the frontier `f`, the radix in `beta`, `w / 2` in `half`, and `f + time n n' T₀`
fitting a word, the program writes the answer `toAnswerF T₀` in the representation of the printer
(`AnswerAt` in `flag`, `pu`, `ps`), within `time n n' T₀` instructions; the frontier stays in
`[f, f + time n n' T₀]`, memory below `f` is unchanged, and `beta`, `half`, `pa`, `pg` are
preserved. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 245) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {T₀ : Option (CosetF n n')} {f : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hG : MatAt w x.mem (x.regs pg) G f) (hT₀ : OptCosetAt w x.mem (x.regs pa) T₀ f)
    (hfit : Fits w (f + time n n' T₀)) :
    ∃ y, ExecWithin w program x y (time n n' T₀) ∧
      AnswerAt w y.mem (y.regs flag) (y.regs pu) (y.regs ps) (toAnswerF T₀) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + time n n' T₀ ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half ∧
      y.regs pa = x.regs pa ∧ y.regs pg = x.regs pg := by
  obtain ⟨Pa, hPa⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨Pg, hPg⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  rw [hPa] at hT₀
  rw [hPg] at hG
  obtain ⟨hGb, hGn, -, -⟩ := hG
  have fPg : Fits w Pg := hfit.of_le (by omega)
  cases T₀ with
  | none =>
    obtain ⟨hPa2, ht0⟩ := hT₀
    have fPa : Fits w Pa := hfit.of_le (by omega)
    have hT : time n n' none = 20 := rfl
    rw [hT] at hfit ⊢
    unfold program
    wram_exec [hPa, ht0]
    refine ⟨?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun c hc => by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
    show _ = 0
    wram_simp
  | some C =>
    obtain ⟨hPa2, ht1, hC⟩ := hT₀
    obtain ⟨Pc, hPc⟩ : ∃ p, x.mem (Pa + 1) = p := ⟨_, rfl⟩
    rw [hPc] at hC
    have hC' := hC
    obtain ⟨hPc4, hPcd, -⟩ := hC'
    have ht1' : x.mem Pa ≠ 0 := by rw [ht1]; omega
    have hT : time n n' (some C) = convTime n n' C + 30 := rfl
    rw [hT] at hfit ⊢
    have fPa : Fits w (Pa + 1) := hfit.of_le (by omega)
    have fPc : Fits w Pc := hfit.of_le (by omega)
    by_cases hd : C.d = n
    · unfold program
      wram_exec [hPa, ht1, ht1', hPc, hPcd, hPg, hGn, hd]
      refine WP.name fun x₁ hx₁ => ?_
      have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
      have k₁ : ∀ j : Fin 245, j ≠ one → j ≠ zero → j ≠ two → j ≠ three → j ≠ tg → j ≠ t →
          j ≠ pc → j ≠ dd → j ≠ nn → x₁.regs j = x.regs j := by
        intro j a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉; subst hx₁; wram_simp
      wram_call (convPhase_exec hw x₁ (C := C) (f := f) hd
        (by rw [k₁ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]; exact hbeta)
        (by rw [k₁ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]; exact hhalf)
        (by rw [k₁ frontier (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; exact hf)
        (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
        (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
        (by rw [show x₁.regs pc = Pc by subst hx₁; wram_simp, em₁]; exact hC)
        (hfit.of_le (by omega)))
        with y ⟨hY, hF0, hF1, hm, hbe, hh, hpa', hpg'⟩
      refine ⟨by omega, hY, hF0, by omega, fun c hc => by rw [hm c hc, em₁], ?_, ?_, ?_, ?_⟩
      · rw [hbe, k₁ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]
      · rw [hh, k₁ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]
      · rw [hpa', k₁ pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]
      · rw [hpg', k₁ pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]
    · rw [toAnswerF_some_of_ne C hd]
      unfold program
      wram_exec [hPa, ht1, ht1', hPc, hPcd, hPg, hGn, hd]
      refine ⟨?_, by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun c hc => by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
      show _ = 0
      wram_simp

/-- **The answer conversion on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 245 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {T₀ : Option (CosetF n n')} {f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hG : MatAt w x.mem (x.regs (g pg)) G f)
    (hT₀ : OptCosetAt w x.mem (x.regs (g pa)) T₀ f) (hfit : Fits w (f + time n n' T₀)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n n' T₀) ∧
      AnswerAt w y.mem (y.regs (g flag)) (y.regs (g pu)) (y.regs (g ps)) (toAnswerF T₀)
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + time n n' T₀ ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g beta) = x.regs (g beta) ∧
      y.regs (g half) = x.regs (g half) ∧ y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pg) = x.regs (g pg) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hG hT₀ hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end ToAnswerW



/-! ### Instance independence of the Step 5 transitions -/

section Step5Indep

/-- **The code part of a tuple code** of Step 5 (`Step5CoW.TupleCode`). -/
structure TupleData where
  /-- The number of registers. -/
  r : ℕ
  /-- The entry code. -/
  enterCode : Code .standard r
  /-- The resume code. -/
  resumeCode : Code .standard r
  /-- The roles. -/
  pfr : Fin r
  /-- The roles. -/
  pans : Fin r
  /-- The roles. -/
  pst : Fin r
  /-- The roles. -/
  pb : Fin r
  /-- The roles. -/
  env : Fin r
  /-- The roles. -/
  beta : Fin r
  /-- The roles. -/
  half : Fin r
  /-- The roles. -/
  frontier : Fin r
  /-- The roles. -/
  res : Fin r
  /-- The roles are distinct. -/
  roles_nodup : [pfr, pans, pst, pb, env, beta, half, frontier, res].Nodup

/-- The code part of a tuple code. -/
def tupleData {R : CoRep n n'} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    (T : Step5CoW.TupleCode R PF MO HO G G') : TupleData :=
  ⟨T.r, T.enterCode, T.resumeCode, T.pfr, T.pans, T.pst, T.pb, T.env, T.beta, T.half, T.frontier,
    T.res, T.roles_nodup⟩

/-- A tuple code with the given code part for the reference representations (vacuous
contracts). -/
def refTuple (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle) (D : TupleData) :
    Step5CoW.TupleCode refRep PF MO HO refG refG where
  StarAt := trueRep _
  r := D.r
  enterCode := D.enterCode
  resumeCode := D.resumeCode
  pfr := D.pfr
  pans := D.pans
  pst := D.pst
  pb := D.pb
  env := D.env
  beta := D.beta
  half := D.half
  frontier := D.frontier
  res := D.res
  roles_nodup := D.roles_nodup
  enterTime := fun _ _ _ => 0
  resumeTime := fun _ _ _ => 0
  exec_enter := by
    intro _ _ _ _ _ _ _ _ _ henv
    exact henv.elim
  exec_resume := by
    intro _ _ _ _ _ _ _ _ _ henv
    exact henv.elim

/-- The reference representations meet the requirements of Step 5. -/
theorem refRep_compat5 : Step5CoW.Compat refRep refG refG where
  env h := h.elim
  ans h := h
  ans_mk h := h
  req h := h

set_option maxHeartbeats 4000000 in
/-- **The Step 5 transitions do not depend on the instance** beyond the code part of their tuple
code: the code part of `Step5TriplesW.transitionCode hR T` (the frame, the greedy pivots, the level
comparisons at Level W, the tuple phase `T`) is that of the reference code with `tupleData T`
(proof `rfl`). -/
theorem codeData_step5 {R : CoRep n n'} {PF : PointFilter} {MO : MembershipOracle}
    {HO : HermiteOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    (hR : Step5CoW.Compat R G G') (T : Step5CoW.TupleCode R PF MO HO G G') :
    codeData (Step5TriplesW.transitionCode hR T) =
      codeData (Step5TriplesW.transitionCode refRep_compat5 (refTuple PF MO HO (tupleData T))) :=
  rfl

end Step5Indep


end TopLevelW

end SingleExponentialLIP.WordRAM
