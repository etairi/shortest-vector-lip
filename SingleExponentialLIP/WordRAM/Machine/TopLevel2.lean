import SingleExponentialLIP.WordRAM.Machine.TopLevel

/-!
# The top level of Algorithm 1.1 on the word RAM, part 2: the program and Theorem 1's skeleton

Continuation of `WordRAM/Machine/TopLevel.lean`. This file assembles the top-level program of
Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest
Vectors* on the word RAM (parse the input, set up the environment and the initial request, run the
explicit-stack driver, convert and print the answer), proves that it outputs the encoding of the
answer `lipF` of Theorem 1, and reduces `CompactLatticeIsomorphismTheorem` to the codes of Steps 4
and 5 and the cost bounds (item 3).

## The program (`TopW`)

Registers `Fin (z + 277)` with `z = 14 + T.r`: the driver of the transition code `T` in the bank
`0, …, z - 1` (`drvBank`), the input/output routines in the bank `0, …, 244` (`ioBank`), and the
registers of this file from `z + 245` on.

* `frontA`: the radix, `w / 2`, the frontier `b + 1` after the input, constants, and the matrices
  `G`, `G'` (`ParseInstance`); `frontB`: the environment record `[→G, →G']` and the answer `none`
  as `[0, 0]`, the ranks `n`, `n'`; `frontC1`: the input bases of `ℚⁿ`, `ℚⁿ'` (`UnitBasisW`);
  `frontC2`: the initial request `[0, →B₀, →B₀']` and the fuel `fuelBound n = 6 n + 2`;
  `front = (frontA; frontB); (frontC1; frontC2)`.
* `drive T`: the registers of the driver (empty stack, the request event with the fuel, `pnone`,
  the environment, radix and `w / 2` in the bank of `T`) and `MachineDriver.program T`.
* `back`: the answer conversion (`ToAnswerW`) and the input registers of the printer.
* `pre T = (front; drive T); back`, `topCode T = pre T; PrintAnswer`, and
  **`topProgram T`** = `topCode T` with `halt` on the printer's result register.
  `topProgram_eq_codeData` (`rfl`): it depends only on `codeData T`.

## Main results

* `frontA_exec`, `frontB_exec` (with `envAt_of_frontB`), `frontC1_exec`, `frontC2_exec` (with
  `reqAt_of_frontC2`), `drive_exec` (from `MachineDriver.exec_rename`), `back_exec` (from
  `ToAnswerW.exec_rename`), and **`pre_exec`**: from the initial data of `bitWords (encInstance a)`,
  if the Level-F machine started on the lattice request of the input bases with fuel `fuelBound n`
  outputs `ans` within `gas` steps, `pre T` leaves `toAnswerF ans` in the printer's registers within
  `preTime a T w gas ans = frontTime a + (MachineDriver.time T w gas cfg + 20) +
  (ToAnswerW.time n n' ans + 20)` instructions, given `preAlloc a T w gas ans` fitting a word.
* **`topProgram_executesList`**: then `topProgram T` returns `bitWords (encAnswer n n'
  (toAnswerF ans))` (`ExecutesList`) within `preTime … + PrintAnswer.time L + 1` instructions.
* **`refTopProgram CV CH CS CG P D4 D5`** (the program of `refMachineCode`) and
  **`topProgram_lipCode`** (`rfl`): on every instance the top-level program of `lipCode … S` is
  `refTopProgram … (codeData S.T4) (codeData S.T5)` (instance independence, item 4).
* **`lip_executesList`**: for every instance with positive definite Gram matrices and `w ≥ 2` with
  `lipAlloc … a S w` fitting a word, `refTopProgram … (codeData S.T4) (codeData S.T5)` returns the
  encoding of `lipF … a.G a.G'` within `lipTime … a S w` instructions, and the answer is correct
  (`isCompactIso_lipF`). Here the driver runs at the gas `lipGas n = 2 · 2^{2^199 n}`
  (`machineRun_latticeF_lipMachine`, `lipMachineNodes_lipF_le`), and
  `lipTime = preTime a (lipCode … S) w (lipGas n) (lipAns …) + PrintAnswer.time L + 1`.
* **`compactLatticeIsomorphismTheorem_of_codes`** (the skeleton of Theorem 1): uniform codes of
  Steps 4 and 5 (the same code parts `D4`, `D5` on every instance) and constants `c`, `k > 0` with
  `2 ≤ w`, `Fits w (lipAlloc …)` and `lipTime … ≤ 2^{c n} (b + 1)^c` at every width
  `w ≥ logWidth k (2ⁿ b)` give `CompactLatticeIsomorphismTheorem`, with the one program
  `refTopProgram CV CH CS CG P D4 D5`.

## Notes: invariants (item 5)

* The composition proved here uses only the invariants the representations already carry:
  `G`, `G'` positive definite (`LatticeCoW.EnvAt`), independent bases with at most `D` vectors and
  the fuel below the frontier (`LatticeCoW.ArgAt`, `StateAt`, `AccAt`); the answer conversion needs
  none (it refines `toAnswerF` on every optional coset). All contracts of the step codes, of the
  point filter (`ShellCoW.PointFilterCode`, total) and of `RebaseW` hold on all represented data.
* A Level-W Corollary 1 built from the existing components needs more: `JTransW.exec`
  (`Groups/CanonTransporter2.lean`) and `TupleTransW.exec_isometry` assume `Q.PosDef` and
  `∀ g ∈ gens, IsQIsometry Q g` for `Q = C.gram G`, i.e. the source half of `CosetF.Valid G G'`
  (independent `C.src`, which with `G.PosDef` gives `(C.gram G).PosDef`, and isometric generators).
  The point filter is called on products: `C₁.prod C` in Theorem 2 (`UnwindW.filt`, the shell
  coset of a level and the deeper answer), `C₁.prod C₂` in Step 3 (`ShellCoW.finish`, the answers
  on the sections and on the projections), and in Lemma 5 (`GlueW`) and Lemma 18 (Steps 4 and 5).
  By `CosetF.Valid.prod` and `isQIsometry_blockGL`, the product of two such cosets has these
  properties when both factors have them **and** their source spans are `G`-orthogonal
  (`form G (C₁.src i) (C₂.src j) = 0`); without orthogonality the concatenated basis may be
  dependent (`C₁.src = C₂.src = [e₁]`) or the block generators may fail to be isometries
  (`G = 1`, `C₁.src = [e₁]` with the generator `-1`, `C₂.src = [e₁ + e₂]`: `diag(-1, 1)` does not
  preserve `[[1, 1], [1, 2]]`). That orthogonality is a property of the answers *relative to
  their requests* (the source span of the answer equals the span of the request's source data:
  `X` for a shell request, `B` for a lattice request), not of an answer alone, so an `AnsAt` that
  carries `CosetF.Valid G G'` is not preserved by the transitions on arbitrary valid answers, and
  `CoRep.AnsAt` (a predicate on answers only) cannot carry the span condition.
* Hence either (a) the driver interface needs request-indexed answer invariants (`exec_resume`
  assuming the answer is valid with the source span of the request issued by the state, outcomes
  `done a` meeting it for the request served), which holds along the executed run by Proposition 2
  only under its full call invariants; or (b), the smallest change, the validity-dependent codes are
  **guarded at run time**: a new Level-F point filter `guardedPF PF₀` with
  `run G G' C X Y = if (C.src independent ∧ ∀ g ∈ C.gens, IsQIsometry (C.gram G) g) then PF₀.run …
  else none` (a test decidable in polynomial time: a rank and the identities `gᵀ Q g = Q`) meets
  `PointFilter.spec` (its hypotheses `C.Valid G G'` imply the guard), so `isCompactIso_lipF` and
  `lipMachineNodes_lipF_le` apply unchanged, and its Level-W code has a total contract of the
  existing shape `PointFilterCode`; the same for the code of Lemma 16 (`BalancedSplit`, whose
  specification assumes `Q.PosDef` and isometric generators). No representation invariant then
  has to be added.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace TopLevelW

open Algorithm

variable {n n' : ℕ}

/-! ### The top-level program

The top-level program runs on `Fin (z + 277)` with `z = 14 + T.r` for the transition code `T` of
the driver: the driver in the bank `0, …, z - 1`, the input/output routines (`ParseInstance`,
`UnitBasisW`, `ToAnswerW`, `PrintAnswer`) in the bank `0, …, 244`, all through `Fin.castLE`, and
its own registers from `z + 245` on. -/

namespace TopW

/-- Always `0` (the address of the input length). -/
abbrev pz {z : ℕ} : Fin (z + 277) := ⟨z + 245, by omega⟩
/-- The radix. -/
abbrev beta {z : ℕ} : Fin (z + 277) := ⟨z + 246, by omega⟩
/-- `w / 2`. -/
abbrev half {z : ℕ} : Fin (z + 277) := ⟨z + 247, by omega⟩
/-- The frontier. -/
abbrev frontier {z : ℕ} : Fin (z + 277) := ⟨z + 248, by omega⟩
/-- Constant one. -/
abbrev one {z : ℕ} : Fin (z + 277) := ⟨z + 249, by omega⟩
/-- Constant two. -/
abbrev two {z : ℕ} : Fin (z + 277) := ⟨z + 250, by omega⟩
/-- Constant zero. -/
abbrev zero {z : ℕ} : Fin (z + 277) := ⟨z + 251, by omega⟩
/-- Constant six. -/
abbrev six {z : ℕ} : Fin (z + 277) := ⟨z + 252, by omega⟩
/-- Scratch. -/
abbrev t {z : ℕ} : Fin (z + 277) := ⟨z + 253, by omega⟩
/-- The matrix `G`. -/
abbrev pG {z : ℕ} : Fin (z + 277) := ⟨z + 254, by omega⟩
/-- The matrix `G'`. -/
abbrev pG' {z : ℕ} : Fin (z + 277) := ⟨z + 255, by omega⟩
/-- The environment record `[→G, →G']`. -/
abbrev penv {z : ℕ} : Fin (z + 277) := ⟨z + 256, by omega⟩
/-- The answer `none` (`[0, 0]`). -/
abbrev pnn {z : ℕ} : Fin (z + 277) := ⟨z + 257, by omega⟩
/-- The rank `n`. -/
abbrev nn {z : ℕ} : Fin (z + 277) := ⟨z + 258, by omega⟩
/-- The rank `n'`. -/
abbrev nn' {z : ℕ} : Fin (z + 277) := ⟨z + 259, by omega⟩
/-- The input basis of `ℚⁿ`. -/
abbrev pB {z : ℕ} : Fin (z + 277) := ⟨z + 260, by omega⟩
/-- The input basis of `ℚⁿ'`. -/
abbrev pB' {z : ℕ} : Fin (z + 277) := ⟨z + 261, by omega⟩
/-- The initial request `[0, →B₀, →B₀']`. -/
abbrev preq {z : ℕ} : Fin (z + 277) := ⟨z + 262, by omega⟩
/-- The fuel `fuelBound n = 6 n + 2`. -/
abbrev fu {z : ℕ} : Fin (z + 277) := ⟨z + 263, by omega⟩
/-- The answer of the driver. -/
abbrev pans {z : ℕ} : Fin (z + 277) := ⟨z + 264, by omega⟩
/-- The flag of the converted answer. -/
abbrev flag {z : ℕ} : Fin (z + 277) := ⟨z + 265, by omega⟩
/-- The table of `U`. -/
abbrev pu {z : ℕ} : Fin (z + 277) := ⟨z + 266, by omega⟩
/-- The tables of `S`. -/
abbrev ps {z : ℕ} : Fin (z + 277) := ⟨z + 267, by omega⟩
/-- Constant three. -/
abbrev three {z : ℕ} : Fin (z + 277) := ⟨z + 268, by omega⟩

/-- `ParseInstance.pa` in the bank. -/
abbrev pPa {z : ℕ} : Fin (z + 277) := ⟨33, by omega⟩
/-- `ParseInstance.beta` in the bank. -/
abbrev pBeta {z : ℕ} : Fin (z + 277) := ⟨34, by omega⟩
/-- `ParseInstance.frontier` in the bank. -/
abbrev pFr {z : ℕ} : Fin (z + 277) := ⟨35, by omega⟩
/-- `ParseInstance.resG` in the bank. -/
abbrev pResG {z : ℕ} : Fin (z + 277) := ⟨36, by omega⟩
/-- `ParseInstance.resG'` in the bank. -/
abbrev pResG' {z : ℕ} : Fin (z + 277) := ⟨37, by omega⟩
/-- `UnitBasisW.nn` in the bank. -/
abbrev uNn {z : ℕ} : Fin (z + 277) := ⟨16, by omega⟩
/-- `UnitBasisW.frontier` in the bank. -/
abbrev uFr {z : ℕ} : Fin (z + 277) := ⟨17, by omega⟩
/-- `UnitBasisW.res` in the bank. -/
abbrev uRes {z : ℕ} : Fin (z + 277) := ⟨18, by omega⟩
/-- `ToAnswerW.pa` in the bank. -/
abbrev aPa {z : ℕ} : Fin (z + 277) := ⟨221, by omega⟩
/-- `ToAnswerW.pg` in the bank. -/
abbrev aPg {z : ℕ} : Fin (z + 277) := ⟨222, by omega⟩
/-- `ToAnswerW.beta` in the bank. -/
abbrev aBeta {z : ℕ} : Fin (z + 277) := ⟨223, by omega⟩
/-- `ToAnswerW.half` in the bank. -/
abbrev aHalf {z : ℕ} : Fin (z + 277) := ⟨224, by omega⟩
/-- `ToAnswerW.frontier` in the bank. -/
abbrev aFr {z : ℕ} : Fin (z + 277) := ⟨225, by omega⟩
/-- `ToAnswerW.flag` in the bank. -/
abbrev aFlag {z : ℕ} : Fin (z + 277) := ⟨226, by omega⟩
/-- `ToAnswerW.pu` in the bank. -/
abbrev aPu {z : ℕ} : Fin (z + 277) := ⟨227, by omega⟩
/-- `ToAnswerW.ps` in the bank. -/
abbrev aPs {z : ℕ} : Fin (z + 277) := ⟨228, by omega⟩
/-- `PrintAnswer.flag` in the bank. -/
abbrev qFlag {z : ℕ} : Fin (z + 277) := ⟨31, by omega⟩
/-- `PrintAnswer.pu` in the bank. -/
abbrev qPu {z : ℕ} : Fin (z + 277) := ⟨32, by omega⟩
/-- `PrintAnswer.ps` in the bank. -/
abbrev qPs {z : ℕ} : Fin (z + 277) := ⟨33, by omega⟩
/-- `PrintAnswer.beta` in the bank. -/
abbrev qBeta {z : ℕ} : Fin (z + 277) := ⟨34, by omega⟩
/-- `PrintAnswer.frontier` in the bank. -/
abbrev qFr {z : ℕ} : Fin (z + 277) := ⟨35, by omega⟩
/-- `MachineDriver.frontier` in the bank. -/
abbrev dFr {z : ℕ} : Fin (z + 277) := ⟨0, by omega⟩
/-- `MachineDriver.sp` in the bank. -/
abbrev dSp {z : ℕ} : Fin (z + 277) := ⟨1, by omega⟩
/-- `MachineDriver.tag` in the bank. -/
abbrev dTag {z : ℕ} : Fin (z + 277) := ⟨2, by omega⟩
/-- `MachineDriver.fuel` in the bank. -/
abbrev dFuel {z : ℕ} : Fin (z + 277) := ⟨3, by omega⟩
/-- `MachineDriver.ptr` in the bank. -/
abbrev dPtr {z : ℕ} : Fin (z + 277) := ⟨4, by omega⟩
/-- `MachineDriver.pnone` in the bank. -/
abbrev dNone {z : ℕ} : Fin (z + 277) := ⟨5, by omega⟩

/-- The bank of a routine with `k ≤ 245` registers. -/
abbrev ioBank {z k : ℕ} (h : k ≤ 245) : Fin k → Fin (z + 277) := Fin.castLE (by omega)

/-- The bank of the driver of a transition code with `r` registers. -/
abbrev drvBank {r : ℕ} : Fin (14 + r) → Fin (14 + r + 277) := Fin.castLE (by omega)

/-- **The setup and the parsing**: the radix, `w / 2` and the frontier after the input, the
constants, and the matrices `G`, `G'` (`ParseInstance`). -/
def frontA {z : ℕ} : Code .standard (z + 277) := ram[
  t ← width%; two ← #2; half ← t / two; one ← #1; beta ← one <<< half; frontier ← *pz;
  frontier ← frontier + one; three ← #3; zero ← #0; six ← #6;
  pPa ← pz; pBeta ← beta; pFr ← frontier;
  ⟪ParseInstance.program.rename (ioBank (by norm_num))⟫;
  pG ← pResG; pG' ← pResG'; frontier ← pFr ]

/-- **The environment and the empty answer**: the record `[→G, →G']`, the answer `none` as
`[0, 0]`, and the ranks `n`, `n'` from the headers of `G`, `G'`. -/
def frontB {z : ℕ} : Code .standard (z + 277) := ram[
  *frontier ← pG; t ← frontier + one; *t ← pG'; penv ← frontier; t ← frontier + two;
  *t ← zero; pnn ← t; t ← t + one; *t ← zero; frontier ← t + one; nn ← *pG; nn' ← *pG' ]

/-- **The input bases**: the standard bases of `ℚⁿ` and `ℚⁿ'` (`UnitBasisW` twice). -/
def frontC1 {z : ℕ} : Code .standard (z + 277) := ram[
  uNn ← nn; uFr ← frontier; ⟪UnitBasisW.program.rename (ioBank (by norm_num))⟫; pB ← uRes;
  frontier ← uFr; uNn ← nn'; uFr ← frontier;
  ⟪UnitBasisW.program.rename (ioBank (by norm_num))⟫; pB' ← uRes; frontier ← uFr ]

/-- **The initial request**: the record `[0, →B₀, →B₀']` and the fuel `6 n + 2`. -/
def frontC2 {z : ℕ} : Code .standard (z + 277) := ram[
  *frontier ← zero; t ← frontier + one; *t ← pB; t ← t + one; *t ← pB'; preq ← frontier;
  frontier ← t + one; fu ← nn * six; fu ← fu + two ]

/-- **The initial request with its bases**: `frontC1`, then `frontC2`. -/
def frontC {z : ℕ} : Code .standard (z + 277) := frontC1.seq frontC2

/-- **The front of the top-level program**: `frontA`, `frontB`, `frontC`. -/
def front {z : ℕ} : Code .standard (z + 277) := (frontA.seq frontB).seq frontC

/-- **The driver phase**: the registers of the driver (frontier, empty stack, the request event
with the fuel, the answer `none`, the environment, the radix and `w / 2` in the bank of `T`), the
driver, and its answer. -/
def drive {n n' : ℕ} {R : CoRep n n'} {c : StepCo (Req n n') n n'} (T : TransitionCode R c) :
    Code .standard (14 + T.r + 277) := ram[
  dFr ← frontier; dSp ← zero; dTag ← zero; dFuel ← fu; dPtr ← preq; dNone ← pnn;
  ⟪.op (.copy (drvBank (MachineDriver.bank T.env)) penv)⟫;
  ⟪.op (.copy (drvBank (MachineDriver.bank T.beta)) beta)⟫;
  ⟪.op (.copy (drvBank (MachineDriver.bank T.half)) half)⟫;
  ⟪(MachineDriver.program T).rename drvBank⟫; pans ← dPtr; frontier ← dFr ]

/-- **The back of the top-level program**: the answer conversion (`ToAnswerW`) and the input
registers of the printer. -/
def back {z : ℕ} : Code .standard (z + 277) := ram[
  aPa ← pans; aPg ← pG; aBeta ← beta; aHalf ← half; aFr ← frontier;
  ⟪ToAnswerW.program.rename (ioBank (by norm_num))⟫; flag ← aFlag; pu ← aPu; ps ← aPs;
  frontier ← aFr; qFlag ← flag; qPu ← pu; qPs ← ps; qBeta ← beta; qFr ← frontier ]

/-- **The top-level code** for the transition code `T` of the driver: the front, the driver
phase, the back and the printer. -/
def topCode {n n' : ℕ} {R : CoRep n n'} {c : StepCo (Req n n') n n'} (T : TransitionCode R c) :
    Code .standard (14 + T.r + 277) :=
  ((front.seq (drive T)).seq back).seq (PrintAnswer.program.rename (ioBank (by norm_num)))

/-- **The top-level program**: `topCode T` followed by `halt` on the result register of the
printer. -/
def topProgram {n n' : ℕ} {R : CoRep n n'} {c : StepCo (Req n n') n n'}
    (T : TransitionCode R c) : Program .standard (14 + T.r + 277) :=
  (topCode T).program (ioBank (z := 14 + T.r) (by norm_num) PrintAnswer.res)

/-- **The top-level program depends only on the code part of `T`.** -/
theorem topProgram_eq_codeData {n n' : ℕ} {R : CoRep n n'} {c : StepCo (Req n n') n n'}
    (T : TransitionCode R c) :
    topProgram T = topProgram (refCode (voidCo (Req 0 0)) (codeData T)) :=
  rfl

/-- The registers of the top level are outside the banks of the input/output routines. -/
theorem ioBank_ne {z k : ℕ} (h : k ≤ 245) {j : Fin (z + 277)} (hj : z + 245 ≤ j.val) (i : Fin k) :
    ioBank (z := z) h i ≠ j := by
  intro e
  have h1 := congrArg Fin.val e
  simp only [ioBank, Fin.val_castLE] at h1
  have := i.2
  omega

/-- The input length is the bit length of the instance. -/
theorem init_mem_zero_bits {r : ℕ} (a : Instance) :
    (Data.init (r := r) (bitWords (encInstance a))).mem 0 = a.bits := by
  simp [bitWords, Instance.bits]

set_option maxHeartbeats 4000000 in
/-- **The setup and the parsing on the word RAM**: from the initial data on the input
`bitWords (encInstance a)`, `frontA` leaves the radix in `beta`, `w / 2` in `half`, the constants,
and the matrices `G`, `G'` (`MatAt`) at `pG`, `pG'` above the input, below the frontier, within
`ParseInstance.time b + 20` instructions. -/
theorem frontA_exec {z w : ℕ} (hw : 2 ≤ w) {a : Instance}
    (hfit : Fits w (a.bits + 1 + ParseInstance.alloc a.bits)) :
    ∃ y, ExecWithin w (frontA (z := z)) (Data.init (bitWords (encInstance a))) y
        (ParseInstance.time a.bits + 20) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
      y.regs three = 3 ∧ y.regs zero = 0 ∧ y.regs six = 6 ∧
      a.bits + 1 ≤ y.regs pG ∧ MatAt w y.mem (y.regs pG) a.G (y.regs frontier) ∧
      a.bits + 1 ≤ y.regs pG' ∧ MatAt w y.mem (y.regs pG') a.G' (y.regs frontier) ∧
      a.bits + 1 ≤ y.regs frontier ∧
      y.regs frontier ≤ a.bits + 1 + ParseInstance.alloc a.bits := by
  have h2 : Fits w 2 := lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
    (Nat.pow_le_pow_right (by decide) hw)
  have h3 : Fits w 3 := lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
    (Nat.pow_le_pow_right (by decide) hw)
  have hhalf : Fits w (w / 2) := (fits_self w).of_le (Nat.div_le_self _ _)
  have h1 : Fits w 1 := fits_one (by omega)
  have hβ := radix_fits hw
  have hshift : 1 <<< (w / 2) = radix w := by rw [Nat.shiftLeft_eq, one_mul]; rfl
  have hlen := init_mem_zero_bits (r := z + 277) a
  have hf1 : Fits w (a.bits + 1) := hfit.of_le (by omega)
  have hal3 : 3 ≤ ParseInstance.alloc a.bits := by unfold ParseInstance.alloc; omega
  have h6 : Fits w 6 := by
    have : 6 ≤ a.bits + 1 + ParseInstance.alloc a.bits ∨ Fits w 6 := by
      by_cases hb : 6 ≤ a.bits + 1 + ParseInstance.alloc a.bits
      · exact Or.inl hb
      · right
        have : 3 ≤ w := by
          by_contra hw3
          have : w = 2 := by omega
          subst this
          unfold ParseInstance.alloc at hb hfit
          simp only [Fits] at hfit
          omega
        exact lt_of_lt_of_le (by decide : 6 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) this)
    rcases this with h | h
    · exact hfit.of_le h
    · exact h
  have hpz : (Data.init (r := z + 277) (bitWords (encInstance a))).regs pz = 0 := rfl
  unfold frontA
  wram_exec [hshift, hlen, hpz]
  refine WP.name fun x hx => ?_
  have em : x.mem = (Data.init (r := z + 277) (bitWords (encInstance a))).mem := by
    subst hx; rfl
  have e₁ : x.regs pPa = 0 := by subst hx; wram_simp
  have e₂ : x.regs pBeta = radix w := by subst hx; wram_simp
  have e₃ : x.regs pFr = a.bits + 1 := by subst hx; wram_simp
  have hg : Function.Injective (ioBank (z := z) (k := 41) (by norm_num)) :=
    Fin.castLE_injective _
  have hne : ∀ j : Fin (z + 277), z + 245 ≤ j.val → ∀ i : Fin 41,
      ioBank (z := z) (by norm_num) i ≠ j := fun j hj i => ioBank_ne _ hj i
  wram_call (ParseInstance.exec_rename (ioBank (z := z) (k := 41) (by norm_num)) hg hw x (a := a)
    (f := a.bits + 1) e₂ e₃
    (by show BitsHolds w x.mem (x.regs pPa) _; rw [e₁, em]; exact bitsHolds_init w _)
    (by show bitsEnd (x.regs pPa) _ ≤ _; rw [e₁]; unfold bitsEnd Instance.bits; omega) hfit)
    with y ⟨hG₁, hMG, hG₁', hMG', hfr, -, -, -, hout⟩
  obtain ⟨PG, hPG⟩ : ∃ p, y.regs pResG = p := ⟨_, rfl⟩
  obtain ⟨PG', hPG'⟩ : ∃ p, y.regs pResG' = p := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ p, y.regs pFr = p := ⟨_, rfl⟩
  have hMG₁ : MatAt w y.mem PG a.G F := by rw [← hPG, ← hF]; exact hMG
  have hMG₁' : MatAt w y.mem PG' a.G' F := by rw [← hPG', ← hF]; exact hMG'
  have hG₂ : a.bits + 1 ≤ PG := hPG ▸ hG₁
  have hG₂' : a.bits + 1 ≤ PG' := hPG' ▸ hG₁'
  have hfr' : F ≤ a.bits + 1 + ParseInstance.alloc a.bits := hF ▸ hfr
  have hPGF : PG < F := by have := hMG₁.1; omega
  have k : ∀ j : Fin (z + 277), z + 245 ≤ j.val → y.regs j = x.regs j := fun j hj =>
    hout j (hne j hj)
  have kx : ∀ j : Fin (z + 277), j ∈ [beta, half, one, two, three, zero, six] →
      y.regs j = x.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact k _ (by simp)
  wram_exec [hPG, hPG', hF]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; exact hMG₁, by wram_simp; omega, by wram_simp; exact hMG₁', by wram_simp; omega,
    by wram_simp; omega⟩
  · wram_simp; rw [kx beta (by simp)]; subst hx; wram_simp
  · wram_simp; rw [kx half (by simp)]; subst hx; wram_simp
  · wram_simp; rw [kx one (by simp)]; subst hx; wram_simp
  · wram_simp; rw [kx two (by simp)]; subst hx; wram_simp
  · wram_simp; rw [kx three (by simp)]; subst hx; wram_simp
  · wram_simp; rw [kx zero (by simp)]; subst hx; wram_simp
  · wram_simp; rw [kx six (by simp)]; subst hx; wram_simp

/-- **The environment and the empty answer on the word RAM**: at the frontier `F`, `frontB`
writes the environment record `[→G, →G']` and the answer `none` `[0, 0]`, and reads the ranks
`n`, `n'` from the headers of `G`, `G'`, within `14` instructions. -/
theorem frontB_exec {z w : ℕ} (x : Data (z + 277)) {F PG PG' n n' : ℕ}
    (hF : x.regs frontier = F) (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (h2 : x.regs two = 2) (hPG : x.regs pG = PG) (hPG' : x.regs pG' = PG') (hlt : PG < F)
    (hlt' : PG' < F) (hn : x.mem PG = n) (hn' : x.mem PG' = n') (hfit : Fits w (F + 4)) :
    ∃ y, ExecWithin w frontB x y 14 ∧ y.regs frontier = F + 4 ∧ y.regs penv = F ∧
      y.regs pnn = F + 2 ∧ y.regs nn = n ∧ y.regs nn' = n' ∧ y.mem F = PG ∧
      y.mem (F + 1) = PG' ∧ y.mem (F + 2) = 0 ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ j : Fin (z + 277), j ≠ t → j ≠ penv → j ≠ pnn → j ≠ frontier → j ≠ nn → j ≠ nn' →
        y.regs j = x.regs j := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  have f3 : Fits w (F + 3) := hfit.of_le (by omega)
  have fG : Fits w PG := hfit.of_le (by omega)
  have fG' : Fits w PG' := hfit.of_le (by omega)
  unfold frontB
  wram_exec [hF, hPG, hPG', h0, h1, h2, hn, hn']
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, fun c hc => by wram_simp, fun j a₁ a₂ a₃ a₄ a₅ a₆ => by
      wram_simp⟩

/-- The cells written by `frontB` hold the environment and the answer `none`. -/
theorem envAt_of_frontB {w : ℕ} {m₀ m : ℕ → ℕ} {a : Instance} {F PG PG' : ℕ}
    (hGd : a.G.PosDef) (hGd' : a.G'.PosDef) (hpG : MatAt w m₀ PG a.G F)
    (hpG' : MatAt w m₀ PG' a.G' F) (c0 : m F = PG) (c1 : m (F + 1) = PG')
    (hm : ∀ c < F, m c = m₀ c) : LatticeCoW.EnvAt a.G a.G' w m F (F + 4) :=
  ⟨by omega, by rw [c0]; exact RatVec.matAt_mono (hpG.mono_mem hm) (by omega),
    by rw [c1]; exact RatVec.matAt_mono (hpG'.mono_mem hm) (by omega), hGd, hGd'⟩

set_option maxHeartbeats 4000000 in
/-- **The input bases on the word RAM**: from the ranks `n`, `n'` in `nn`, `nn'` and the frontier
`F`, `frontC1` writes the standard bases of `ℚⁿ` (at `pB`) and `ℚⁿ'` (at `pB'`) in
`[F, F + A₁ + A₂)` for `A₁ = UnitBasisW.alloc n`, `A₂ = UnitBasisW.alloc n'`. -/
theorem frontC1_exec {z w : ℕ} (hw : 2 ≤ w) (x : Data (z + 277)) {F n n' : ℕ}
    (hF : x.regs frontier = F) (hn : x.regs nn = n) (hn' : x.regs nn' = n')
    (hfit : Fits w (F + UnitBasisW.alloc n + UnitBasisW.alloc n')) :
    ∃ y, ExecWithin w frontC1 x y (UnitBasisW.time n + UnitBasisW.time n' + 10) ∧
      y.regs frontier = F + UnitBasisW.alloc n + UnitBasisW.alloc n' ∧
      F ≤ y.regs pB ∧ y.regs pB < F + UnitBasisW.alloc n ∧
      VecListAt w y.mem (y.regs pB) (unitVecF n) (F + UnitBasisW.alloc n) ∧
      F + UnitBasisW.alloc n ≤ y.regs pB' ∧
      VecListAt w y.mem (y.regs pB') (unitVecF n')
        (F + UnitBasisW.alloc n + UnitBasisW.alloc n') ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ j : Fin (z + 277), z + 245 ≤ j.val → j ≠ pB → j ≠ pB' → j ≠ frontier →
        y.regs j = x.regs j := by
  have hg : Function.Injective (ioBank (z := z) (k := 24) (by norm_num)) := Fin.castLE_injective _
  have hne : ∀ j : Fin (z + 277), z + 245 ≤ j.val → ∀ i : Fin 24,
      ioBank (z := z) (by norm_num) i ≠ j := fun j hj i => ioBank_ne _ hj i
  have bne : ∀ j : Fin (z + 277), z + 245 ≤ j.val → j ≠ uNn ∧ j ≠ uFr := fun j hj =>
    ⟨fun h => by rw [h] at hj; simp at hj, fun h => by rw [h] at hj; simp at hj⟩
  unfold frontC1
  wram_exec [hn, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ j : Fin (z + 277), z + 245 ≤ j.val → x₁.regs j = x.regs j := by
    intro j hj
    obtain ⟨b₁, b₂⟩ := bne j hj
    subst hx₁; wram_simp
  wram_call (UnitBasisW.exec_rename (ioBank (z := z) (k := 24) (by norm_num)) hg hw x₁ (n := n)
    (f := F) (by show x₁.regs uNn = n; subst hx₁; wram_simp)
    (by show x₁.regs uFr = F; subst hx₁; wram_simp) (hfit.of_le (by omega)))
    with y₁ ⟨hres₁, hV₁, hfr₁, hmem₁, -, hout₁⟩
  obtain ⟨PB, hPB⟩ : ∃ p, y₁.regs uRes = p := ⟨_, rfl⟩
  have hfr₁' : y₁.regs uFr = F + UnitBasisW.alloc n := hfr₁
  have hV₁' : VecListAt w y₁.mem PB (unitVecF n) (F + UnitBasisW.alloc n) := by
    rw [← hPB, ← hfr₁']; exact hV₁
  have hres₁' : F ≤ PB := hPB ▸ hres₁
  have hPBlt : PB < F + UnitBasisW.alloc n := by have := hV₁'.1; omega
  have g₁ : ∀ j : Fin (z + 277), z + 245 ≤ j.val → y₁.regs j = x.regs j := fun j hj =>
    (hout₁ j (hne j hj)).trans (k₁ j hj)
  wram_exec [hPB, hfr₁', g₁ nn' (by simp), hn']
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have k₂ : ∀ j : Fin (z + 277), z + 245 ≤ j.val → j ≠ pB → j ≠ frontier →
      x₂.regs j = y₁.regs j := by
    intro j hj a₁ a₂
    obtain ⟨b₁, b₂⟩ := bne j hj
    subst hx₂; wram_simp
  wram_call (UnitBasisW.exec_rename (ioBank (z := z) (k := 24) (by norm_num)) hg hw x₂ (n := n')
    (f := F + UnitBasisW.alloc n) (by show x₂.regs uNn = n'; subst hx₂; wram_simp)
    (by show x₂.regs uFr = F + UnitBasisW.alloc n; subst hx₂; wram_simp)
    (hfit.of_le (by omega)))
    with y₂ ⟨hres₂, hV₂, hfr₂, hmem₂, -, hout₂⟩
  obtain ⟨PB', hPB'⟩ : ∃ p, y₂.regs uRes = p := ⟨_, rfl⟩
  have hfr₂' : y₂.regs uFr = F + UnitBasisW.alloc n + UnitBasisW.alloc n' := hfr₂
  have hV₂' : VecListAt w y₂.mem PB' (unitVecF n') (F + UnitBasisW.alloc n + UnitBasisW.alloc n') :=
    by rw [← hPB', ← hfr₂']; exact hV₂
  have hres₂' : F + UnitBasisW.alloc n ≤ PB' := hPB' ▸ hres₂
  have g₂ : ∀ j : Fin (z + 277), z + 245 ≤ j.val → j ≠ pB → j ≠ frontier →
      y₂.regs j = x.regs j := fun j hj a₁ a₂ =>
    ((hout₂ j (hne j hj)).trans (k₂ j hj a₁ a₂)).trans (g₁ j hj)
  have hpB₂ : y₂.regs pB = PB := by
    rw [hout₂ pB (hne pB (by simp))]; subst hx₂; wram_simp
  wram_exec [hPB', hfr₂']
  refine ⟨by wram_simp, by wram_simp; rw [hpB₂]; exact hres₁',
    by wram_simp; rw [hpB₂]; exact hPBlt, ?_, by wram_simp; exact hres₂', by wram_simp; exact hV₂',
    fun c hc => by wram_simp; rw [hmem₂ c (by omega), em₂, hmem₁ c hc, em₁],
    fun j hj a₁ a₂ a₃ => by wram_simp; exact g₂ j hj a₁ a₃⟩
  wram_simp
  rw [hpB₂]
  exact hV₁'.mono_mem fun c hc => by rw [hmem₂ c hc, em₂]

/-- **The initial request on the word RAM**: at the frontier `F`, `frontC2` writes the record
`[0, →B₀, →B₀']` and computes the fuel `6 n + 2`, within `12` instructions. -/
theorem frontC2_exec {z w : ℕ} (x : Data (z + 277)) {F n : ℕ} (hF : x.regs frontier = F)
    (hn : x.regs nn = n) (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (h6 : x.regs six = 6) (hfit : Fits w (F + 3)) (hfu : Fits w (fuelBound n)) :
    ∃ y, ExecWithin w frontC2 x y 12 ∧ y.regs frontier = F + 3 ∧ y.regs preq = F ∧
      y.mem F = 0 ∧ y.mem (F + 1) = x.regs pB ∧ y.mem (F + 2) = x.regs pB' ∧
      y.regs fu = fuelBound n ∧ (∀ c < F, y.mem c = x.mem c) ∧
      ∀ j : Fin (z + 277), j ≠ t → j ≠ preq → j ≠ frontier → j ≠ fu → y.regs j = x.regs j := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  have f6 : Fits w (n * 6) := hfu.of_le (by unfold fuelBound; omega)
  have hfb : n * 6 + 2 = fuelBound n := by unfold fuelBound; ring
  unfold frontC2
  wram_exec [hF, hn, h0, h1, h2, h6, hfb]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun c hc => by wram_simp, fun j a₁ a₂ a₃ a₄ => by wram_simp⟩

/-- The cells written by `frontC2` hold the initial request `.lattice B₀ B₀'` on the input bases
(`LatticeCoW.ReqAt`). -/
theorem reqAt_of_frontC2 {w : ℕ} {m : ℕ → ℕ} {F PB PB' n n' : ℕ}
    (hV : VecListAt w m PB (unitVecF n) F) (hV' : VecListAt w m PB' (unitVecF n') F)
    (c0 : m F = 0) (c1 : m (F + 1) = PB) (c2 : m (F + 2) = PB') :
    LatticeCoW.ReqAt w m F (.lattice (inputBasisF n) (inputBasisF n')) (F + 3) :=
  ⟨c0, by omega, by rw [c1]; exact Proj.vecListAt_mono (vecListAt_inputBasisF hV) (by omega),
    by rw [c2]; exact Proj.vecListAt_mono (vecListAt_inputBasisF hV') (by omega),
    linearIndependent_inputBasisF n, linearIndependent_inputBasisF n'⟩

set_option maxHeartbeats 4000000 in
/-- **The driver phase on the word RAM**: from the request `rq` at `preq` (`R.ReqAt`), the fuel
`k` in `fu`, the environment at `penv` and the answer `none` at `pnn`, below the frontier `F`, if
the Level-F machine outputs `a` within `gas` steps (`machineRun c gas (Config.init k rq) =
some a`), `drive T` leaves a pointer to `a` (`R.AnsAt`) in `pans`, within the driver's time
`MachineDriver.time T w gas cfg` plus `20` instructions, allocating at most
`MachineDriver.alloc T w gas cfg` cells. -/
theorem drive_exec {n n' : ℕ} {R : CoRep n n'} {c : StepCo (Req n n') n n'}
    (T : TransitionCode R c)
    (hreq : ∀ {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {rq : Req n n'} {f : ℕ}, R.ReqAt.At w m p rq f →
      T.ArgAt.At w m p rq f)
    {w : ℕ} (hw : 2 ≤ w) (x : Data (14 + T.r + 277)) {F k gas : ℕ} {rq : Req n n'}
    {a : Ans n n'} (hrun : machineRun c gas (Machine.Config.init k rq) = some a)
    (hF : x.regs frontier = F) (h0 : x.regs zero = 0) (hfu : x.regs fu = k) (hk : Fits w k)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hreqP : R.ReqAt.At w x.mem (x.regs preq) rq F)
    (henvP : R.EnvAt.At w x.mem (x.regs penv) () F)
    (hnoneP : R.AnsAt.At w x.mem (x.regs pnn) none F)
    (hfit : Fits w (F + MachineDriver.alloc T w gas (Machine.Config.init k rq))) :
    ∃ y, ExecWithin w (drive T) x y
        (MachineDriver.time T w gas (Machine.Config.init k rq) + 20) ∧
      R.AnsAt.At w y.mem (y.regs pans) a (y.regs frontier) ∧ F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + MachineDriver.alloc T w gas (Machine.Config.init k rq) ∧
      (∀ c < F, y.mem c = x.mem c) ∧
      ∀ j : Fin (14 + T.r + 277), 14 + T.r + 245 ≤ j.val → j ≠ pans → j ≠ frontier →
        y.regs j = x.regs j := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁⟩ := T.roles_ne
  have hg : Function.Injective (drvBank (r := T.r)) := Fin.castLE_injective _
  have hvb : ∀ i : Fin T.r, ((drvBank (MachineDriver.bank i) : Fin (14 + T.r + 277)) : ℕ) =
      14 + i.val := fun i => rfl
  have hbE : ∀ i : Fin T.r, drvBank (r := T.r) (MachineDriver.bank i) ≠ dFr ∧
      drvBank (r := T.r) (MachineDriver.bank i) ≠ dSp ∧
      drvBank (r := T.r) (MachineDriver.bank i) ≠ dTag ∧
      drvBank (r := T.r) (MachineDriver.bank i) ≠ dFuel ∧
      drvBank (r := T.r) (MachineDriver.bank i) ≠ dPtr ∧
      drvBank (r := T.r) (MachineDriver.bank i) ≠ dNone := by
    intro i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;>
      rw [hvb] at this <;> simp at this <;> omega
  have hbH : ∀ i : Fin T.r, ∀ j : Fin (14 + T.r + 277), 14 + T.r + 245 ≤ j.val →
      drvBank (r := T.r) (MachineDriver.bank i) ≠ j := by
    intro i j hj h
    have := congrArg Fin.val h
    rw [hvb] at this
    have := i.2
    omega
  have hbI : ∀ {i i' : Fin T.r}, i ≠ i' →
      drvBank (r := T.r) (MachineDriver.bank i) ≠ drvBank (MachineDriver.bank i') := by
    intro i i' hii h
    apply hii
    apply Fin.ext
    have := congrArg Fin.val h
    rw [hvb, hvb] at this
    omega
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hbE T.env
  obtain ⟨b₇, b₈, b₉, b₁₀, b₁₁, b₁₂⟩ := hbE T.beta
  obtain ⟨b₁₃, b₁₄, b₁₅, b₁₆, b₁₇, b₁₈⟩ := hbE T.half
  have b₁₉ := hbI n₁₂
  have b₂₀ := hbI n₁₃
  have b₂₁ := hbI n₁₆
  have hdr : ∀ j : Fin (14 + T.r + 277), 14 + T.r + 245 ≤ j.val →
      j ≠ dFr ∧ j ≠ dSp ∧ j ≠ dTag ∧ j ≠ dFuel ∧ j ≠ dPtr ∧ j ≠ dNone := by
    intro j hj
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [h] at hj <;> simp at hj
  obtain ⟨PQ, hPQ⟩ : ∃ p, x.regs preq = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs penv = p := ⟨_, rfl⟩
  obtain ⟨PN, hPN⟩ : ∃ p, x.regs pnn = p := ⟨_, rfl⟩
  rw [hPQ] at hreqP
  rw [hPE] at henvP
  rw [hPN] at hnoneP
  unfold drive
  wram_exec [hF, h0, hfu, hPQ, hPN, hPE, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ j : Fin (14 + T.r + 277), 14 + T.r + 245 ≤ j.val → x₁.regs j = x.regs j := by
    intro j hj
    obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := hdr j hj
    have d₇ := hbH T.env j hj
    have d₈ := hbH T.beta j hj
    have d₉ := hbH T.half j hj
    subst hx₁; wram_simp
  have hrep : MachineDriver.Rep T w (x₁.comap drvBank) (Machine.Config.init k rq) := by
    refine MachineDriver.Rep.init T (k := k) (rq := rq) ?_ ?_ ?_ hk ?_ ?_ ?_ ?_ ?_
    · show x₁.regs dSp = 0; subst hx₁; wram_simp
    · show x₁.regs dTag = 0; subst hx₁; wram_simp
    · show x₁.regs dFuel = k; subst hx₁; wram_simp
    · show T.ArgAt.At w x₁.mem (x₁.regs dPtr) rq (x₁.regs dFr)
      have e₁ : x₁.regs dPtr = PQ := by subst hx₁; wram_simp
      have e₂ : x₁.regs dFr = F := by subst hx₁; wram_simp
      rw [e₁, e₂, em₁]
      exact hreq hreqP
    · show R.EnvAt.At w x₁.mem (x₁.regs (drvBank (MachineDriver.bank T.env))) () (x₁.regs dFr)
      have e₁ : x₁.regs (drvBank (MachineDriver.bank T.env)) = PE := by subst hx₁; wram_simp
      have e₂ : x₁.regs dFr = F := by subst hx₁; wram_simp
      rw [e₁, e₂, em₁]
      exact henvP
    · show R.AnsAt.At w x₁.mem (x₁.regs dNone) none (x₁.regs dFr)
      have e₁ : x₁.regs dNone = PN := by subst hx₁; wram_simp
      have e₂ : x₁.regs dFr = F := by subst hx₁; wram_simp
      rw [e₁, e₂, em₁]
      exact hnoneP
    · show x₁.regs (drvBank (MachineDriver.bank T.beta)) = radix w; subst hx₁; wram_simp
    · show x₁.regs (drvBank (MachineDriver.bank T.half)) = w / 2; subst hx₁; wram_simp
  wram_call (MachineDriver.exec_rename T hreq hg hw x₁ hrun hrep
    (by show x₁.regs dFr = F; subst hx₁; wram_simp) hfit)
    with y₁ ⟨⟨hans, hle⟩, hF0, hF1, hmem, -, hout⟩
  obtain ⟨PA, hPA⟩ : ∃ p, y₁.regs dPtr = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ p, y₁.regs dFr = p := ⟨_, rfl⟩
  have hans' : R.AnsAt.At w y₁.mem PA a F₁ := by rw [← hPA, ← hF₁]; exact hans
  have hle' : F₁ ≤ F + MachineDriver.alloc T w gas (Machine.Config.init k rq) := hF₁ ▸ hle
  have hF0' : F ≤ F₁ := hF₁ ▸ hF0
  have g₁ : ∀ j : Fin (14 + T.r + 277), 14 + T.r + 245 ≤ j.val → y₁.regs j = x.regs j := by
    intro j hj
    refine (hout j fun i h => ?_).trans (k₁ j hj)
    have := congrArg Fin.val h
    simp only [drvBank, Fin.val_castLE] at this
    have := i.2
    omega
  wram_exec [hPA, hF₁]
  refine ⟨by wram_simp; exact hans', by wram_simp; exact hF0', by wram_simp; exact hle',
    fun c hc => by wram_simp; rw [hmem c hc, em₁], fun j hj a₁ a₂ => by wram_simp; exact g₁ j hj⟩

set_option maxHeartbeats 4000000 in
/-- **The back of the top-level program on the word RAM**: from the answer `T₀` at `pans`
(`OptCosetAt`) and `G` at `pG` (`MatAt`) below the frontier `F`, `back` writes the answer
`toAnswerF T₀` (`AnswerAt`) in the input registers of the printer, within
`ToAnswerW.time n n' T₀ + 20` instructions. -/
theorem back_exec {z w : ℕ} (hw : 2 ≤ w) (x : Data (z + 277)) {n n' : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {T₀ : Option (CosetF n n')} {F : ℕ}
    (hF : x.regs frontier = F) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hG : MatAt w x.mem (x.regs pG) G F) (hT₀ : OptCosetAt w x.mem (x.regs pans) T₀ F)
    (hfit : Fits w (F + ToAnswerW.time n n' T₀)) :
    ∃ y, ExecWithin w back x y (ToAnswerW.time n n' T₀ + 20) ∧
      AnswerAt w y.mem (y.regs qFlag) (y.regs qPu) (y.regs qPs) (toAnswerF T₀) (y.regs qFr) ∧
      y.regs qBeta = radix w ∧ F ≤ y.regs qFr ∧ y.regs qFr ≤ F + ToAnswerW.time n n' T₀ ∧
      (∀ c < F, y.mem c = x.mem c) := by
  have hg : Function.Injective (ioBank (z := z) (k := 245) (by norm_num)) :=
    Fin.castLE_injective _
  have hne : ∀ j : Fin (z + 277), z + 245 ≤ j.val → ∀ i : Fin 245,
      ioBank (z := z) (by norm_num) i ≠ j := fun j hj i => ioBank_ne _ hj i
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pans = p := ⟨_, rfl⟩
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pG = p := ⟨_, rfl⟩
  rw [hPA] at hT₀
  rw [hPG] at hG
  unfold back
  wram_exec [hPA, hPG, hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ j : Fin (z + 277), z + 245 ≤ j.val → x₁.regs j = x.regs j := by
    intro j hj
    have d₁ : j ≠ aPa := fun h => by rw [h] at hj; simp at hj
    have d₂ : j ≠ aPg := fun h => by rw [h] at hj; simp at hj
    have d₃ : j ≠ aBeta := fun h => by rw [h] at hj; simp at hj
    have d₄ : j ≠ aHalf := fun h => by rw [h] at hj; simp at hj
    have d₅ : j ≠ aFr := fun h => by rw [h] at hj; simp at hj
    subst hx₁; wram_simp
  wram_call (ToAnswerW.exec_rename (ioBank (z := z) (k := 245) (by norm_num)) hg hw x₁
    (G := G) (T₀ := T₀) (f := F) (by show x₁.regs aBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs aHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs aFr = F; subst hx₁; wram_simp)
    (by show MatAt w x₁.mem (x₁.regs aPg) G F
        rw [show x₁.regs aPg = PG by subst hx₁; wram_simp, em₁]; exact hG)
    (by show OptCosetAt w x₁.mem (x₁.regs aPa) T₀ F
        rw [show x₁.regs aPa = PA by subst hx₁; wram_simp, em₁]; exact hT₀) hfit)
    with y₁ ⟨hA, hF0, hF1, hmem, -, -, -, -, hout⟩
  have hA' : AnswerAt w y₁.mem (y₁.regs aFlag) (y₁.regs aPu) (y₁.regs aPs) (toAnswerF T₀)
      (y₁.regs aFr) := hA
  have hF0' : F ≤ y₁.regs aFr := hF0
  have hF1' : y₁.regs aFr ≤ F + ToAnswerW.time n n' T₀ := hF1
  have hb₁ : y₁.regs beta = radix w := by
    rw [hout beta (hne beta (by simp)), k₁ beta (by simp), hbeta]
  wram_exec [hb₁]
  refine ⟨by wram_simp; exact hA', by wram_simp, by wram_simp; exact hF0',
    by wram_simp; exact hF1', fun c hc => by wram_simp; rw [hmem c hc, em₁]⟩

/-- **The program before the printer**: the front, the driver phase and the back. -/
def pre {n n' : ℕ} {R : CoRep n n'} {c : StepCo (Req n n') n n'} (T : TransitionCode R c) :
    Code .standard (14 + T.r + 277) :=
  (front.seq (drive T)).seq back

/-- The initial configuration of the Level-F machine for Algorithm 1.1: the lattice request on the
input bases with fuel `fuelBound n`. -/
abbrev initCfg (σ : Type) (n n' : ℕ) : Machine.Config σ n n' :=
  Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n'))

/-- The cells used by the front of the top-level program (the input, the parsed matrices, the
environment, the answer `none`, the input bases and the request). -/
def frontAlloc (a : Instance) : ℕ :=
  a.bits + 1 + ParseInstance.alloc a.bits + 4 + UnitBasisW.alloc a.n + UnitBasisW.alloc a.n' + 3

/-- The instruction bound of the front of the top-level program. -/
def frontTime (a : Instance) : ℕ :=
  ParseInstance.time a.bits + UnitBasisW.time a.n + UnitBasisW.time a.n' + 56

/-- **The word size the program before the printer needs**: the front, the fuel, the driver's
allocation and the answer conversion. -/
def preAlloc (a : Instance) {c : StepCo (Req a.n a.n') a.n a.n'}
    (T : TransitionCode (LatticeCoW.coRep a.G a.G') c) (w gas : ℕ) (ans : Ans a.n a.n') : ℕ :=
  frontAlloc a + fuelBound a.n + MachineDriver.alloc T w gas (initCfg c.σ a.n a.n') +
    ToAnswerW.time a.n a.n' ans

/-- **The instruction bound of the program before the printer**: the front, the driver
(`MachineDriver.time`) and the answer conversion (`ToAnswerW.time`), plus `40`. -/
def preTime (a : Instance) {c : StepCo (Req a.n a.n') a.n a.n'}
    (T : TransitionCode (LatticeCoW.coRep a.G a.G') c) (w gas : ℕ) (ans : Ans a.n a.n') : ℕ :=
  frontTime a + (MachineDriver.time T w gas (initCfg c.σ a.n a.n') + 20) +
    (ToAnswerW.time a.n a.n' ans + 20)

set_option maxHeartbeats 8000000 in
/-- **The program before the printer on the word RAM.** For an instance `a` with positive definite
Gram matrices, a transition code `T` of a request coroutine `c` for the representations
`LatticeCoW.coRep a.G a.G'` (requests handed over unchanged, `hreq`), and a run of the Level-F
machine from the lattice request on the input bases with fuel `fuelBound n` that outputs `ans`
within `gas` steps, the program `pre T`, started on the initial data of the input
`bitWords (encInstance a)`, leaves the answer `toAnswerF ans` (`AnswerAt`) in the input registers
of the printer, within `preTime a T w gas ans` instructions, for `w ≥ 2` and
`preAlloc a T w gas ans` fitting a word. -/
theorem pre_exec {a : Instance} {c : StepCo (Req a.n a.n') a.n a.n'}
    (T : TransitionCode (LatticeCoW.coRep a.G a.G') c)
    (hreq : ∀ {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {rq : Req a.n a.n'} {f : ℕ},
      (LatticeCoW.coRep a.G a.G').ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    (hGd : a.G.PosDef) (hGd' : a.G'.PosDef) {w gas : ℕ} {ans : Ans a.n a.n'} (hw : 2 ≤ w)
    (hrun : machineRun c gas (initCfg c.σ a.n a.n') = some ans)
    (hfit : Fits w (preAlloc a T w gas ans)) :
    ∃ y, ExecWithin w (pre T) (Data.init (bitWords (encInstance a))) y (preTime a T w gas ans) ∧
      AnswerAt w y.mem (y.regs qFlag) (y.regs qPu) (y.regs qPs) (toAnswerF ans) (y.regs qFr) ∧
      y.regs qBeta = radix w ∧ y.regs qFr ≤ preAlloc a T w gas ans := by
  have hpa : preAlloc a T w gas ans = frontAlloc a + fuelBound a.n +
      MachineDriver.alloc T w gas
        (Machine.Config.init (fuelBound a.n) (.lattice (inputBasisF a.n) (inputBasisF a.n'))) +
      ToAnswerW.time a.n a.n' ans := rfl
  have hpt : preTime a T w gas ans = frontTime a +
      (MachineDriver.time T w gas
        (Machine.Config.init (fuelBound a.n) (.lattice (inputBasisF a.n) (inputBasisF a.n'))) +
        20) + (ToAnswerW.time a.n a.n' ans + 20) := rfl
  have hfa : frontAlloc a = a.bits + 1 + ParseInstance.alloc a.bits + 4 + UnitBasisW.alloc a.n +
      UnitBasisW.alloc a.n' + 3 := rfl
  -- 1. the setup and the parsing
  obtain ⟨y₁, hy₁, b₁, h₁, o₁, t₁, th₁, z₁, s₁, hG₁, hMG₁, hG₁', hMG₁', hF₁lo, hF₁hi⟩ :=
    frontA_exec (z := 14 + T.r) hw (a := a) (hfit.of_le (by rw [hpa, hfa]; omega))
  obtain ⟨PG, hPG⟩ : ∃ p, y₁.regs pG = p := ⟨_, rfl⟩
  obtain ⟨PG', hPG'⟩ : ∃ p, y₁.regs pG' = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ p, y₁.regs frontier = p := ⟨_, rfl⟩
  rw [hPG, hF₁] at hMG₁
  rw [hPG', hF₁] at hMG₁'
  rw [hF₁] at hF₁lo hF₁hi
  have hPGlt : PG < F₁ := by have := hMG₁.1; omega
  have hPGlt' : PG' < F₁ := by have := hMG₁'.1; omega
  -- 2. the environment, the answer `none`, the ranks
  obtain ⟨y₂, hy₂, hF₂, hpenv, hpnn, hnn, hnn', c0, c1, c2, hmem₂, hreg₂⟩ :=
    frontB_exec y₁ (F := F₁) (PG := PG) (PG' := PG') (n := a.n) (n' := a.n') hF₁ z₁ o₁ t₁ hPG
      hPG' hPGlt hPGlt' hMG₁.2.1 hMG₁'.2.1 (hfit.of_le (by rw [hpa, hfa]; omega))
  have henv₂ : LatticeCoW.EnvAt a.G a.G' w y₂.mem F₁ (F₁ + 4) :=
    envAt_of_frontB hGd hGd' hMG₁ hMG₁' c0 c1 hmem₂
  have hnone₂ : OptCosetAt w y₂.mem (F₁ + 2) (none : Ans a.n a.n') (F₁ + 4) := ⟨by omega, c2⟩
  have hMG₂ : MatAt w y₂.mem PG a.G (F₁ + 4) := RatVec.matAt_mono (hMG₁.mono_mem hmem₂) (by omega)
  have r₂ : ∀ j : Fin (14 + T.r + 277), j ∈ [beta, half, zero, one, two, six, pG] →
      y₂.regs j = y₁.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hreg₂ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  -- 3. the input bases
  obtain ⟨y₃, hy₃, hF₃, hPB₃, hPBlt₃, hV₃, hPB₃', hV₃', hmem₃, hreg₃⟩ :=
    frontC1_exec hw y₂ (F := F₁ + 4) (n := a.n) (n' := a.n') hF₂ hnn hnn'
      (hfit.of_le (by rw [hpa, hfa]; omega))
  have r₃ : ∀ j : Fin (14 + T.r + 277), j ∈ [beta, half, zero, one, two, six, pG, penv, pnn, nn] →
      y₃.regs j = y₂.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hreg₃ _ (by simp) (by simp) (by simp) (by simp)
  -- 4. the request and the fuel
  obtain ⟨y₄, hy₄, hF₄, hpreq, d0, d1, d2, hfu₄, hmem₄, hreg₄⟩ :=
    frontC2_exec y₃ (F := F₁ + 4 + UnitBasisW.alloc a.n + UnitBasisW.alloc a.n') (n := a.n) hF₃
      (by rw [r₃ nn (by simp)]; exact hnn) (by rw [r₃ zero (by simp), r₂ zero (by simp)]; exact z₁)
      (by rw [r₃ one (by simp), r₂ one (by simp)]; exact o₁)
      (by rw [r₃ two (by simp), r₂ two (by simp)]; exact t₁)
      (by rw [r₃ six (by simp), r₂ six (by simp)]; exact s₁)
      (hfit.of_le (by rw [hpa, hfa]; omega)) (hfit.of_le (by rw [hpa]; omega))
  have r₄ : ∀ j : Fin (14 + T.r + 277), j ∈ [beta, half, zero, pG, penv, pnn] →
      y₄.regs j = y₃.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hreg₄ _ (by simp) (by simp) (by simp) (by simp)
  set F₄ := F₁ + 4 + UnitBasisW.alloc a.n + UnitBasisW.alloc a.n' + 3 with hF₄def
  have hF₄le : F₄ ≤ frontAlloc a := by rw [hF₄def, hfa]; omega
  have hreq₄ : LatticeCoW.ReqAt w y₄.mem (y₄.regs preq)
      (.lattice (inputBasisF a.n) (inputBasisF a.n')) (y₄.regs frontier) := by
    rw [hpreq, hF₄]
    refine reqAt_of_frontC2 (PB := y₃.regs pB) (PB' := y₃.regs pB') ?_ ?_ d0 d1 d2
    · exact Proj.vecListAt_mono (hV₃.mono_mem fun c hc => hmem₄ c (by omega)) (by omega)
    · exact hV₃'.mono_mem fun c hc => hmem₄ c hc
  have hmem₄₂ : ∀ c < F₁ + 4, y₄.mem c = y₂.mem c := fun c hc => by
    rw [hmem₄ c (by omega), hmem₃ c hc]
  have henv₄ : LatticeCoW.EnvAt a.G a.G' w y₄.mem (y₄.regs penv) (y₄.regs frontier) := by
    rw [r₄ penv (by simp), r₃ penv (by simp), hpenv, hF₄]
    exact LatticeCoW.EnvAt.mono (LatticeCoW.EnvAt.mono_mem henv₂ hmem₄₂) (by omega)
  have hnone₄ : OptCosetAt w y₄.mem (y₄.regs pnn) (none : Ans a.n a.n') (y₄.regs frontier) := by
    rw [r₄ pnn (by simp), r₃ pnn (by simp), hpnn, hF₄]
    exact OptCosetAt.mono (OptCosetAt.mono_mem hnone₂ hmem₄₂) (by omega)
  have hMG₄ : MatAt w y₄.mem (y₄.regs pG) a.G (y₄.regs frontier) := by
    rw [r₄ pG (by simp), r₃ pG (by simp), r₂ pG (by simp), hPG, hF₄]
    exact RatVec.matAt_mono (hMG₂.mono_mem hmem₄₂) (by omega)
  have hb₄ : y₄.regs beta = radix w := by
    rw [r₄ beta (by simp), r₃ beta (by simp), r₂ beta (by simp)]; exact b₁
  have hh₄ : y₄.regs half = w / 2 := by
    rw [r₄ half (by simp), r₃ half (by simp), r₂ half (by simp)]; exact h₁
  have hz₄ : y₄.regs zero = 0 := by
    rw [r₄ zero (by simp), r₃ zero (by simp), r₂ zero (by simp)]; exact z₁
  -- 5. the driver
  obtain ⟨y₅, hy₅, hans₅, hF₅lo, hF₅hi, hmem₅, hreg₅⟩ :=
    drive_exec T hreq hw y₄ (F := F₄) (k := fuelBound a.n) hrun hF₄ hz₄ hfu₄
      (hfit.of_le (by rw [hpa]; omega)) hb₄ hh₄ (by rw [← hF₄]; exact hreq₄)
      (by rw [← hF₄]; exact henv₄) (by rw [← hF₄]; exact hnone₄)
      (hfit.of_le (by rw [hpa]; omega))
  have hMG₅ : MatAt w y₅.mem (y₅.regs pG) a.G (y₅.regs frontier) := by
    rw [hreg₅ pG (by simp) (by simp) (by simp)]
    rw [hF₄] at hMG₄
    exact RatVec.matAt_mono (hMG₄.mono_mem hmem₅) hF₅lo
  -- 6. the back
  obtain ⟨y₆, hy₆, hA, hqb, hF₆lo, hF₆hi, -⟩ :=
    back_exec hw y₅ (G := a.G) (T₀ := ans) rfl
      (by rw [hreg₅ beta (by simp) (by simp) (by simp)]; exact hb₄)
      (by rw [hreg₅ half (by simp) (by simp) (by simp)]; exact hh₄) hMG₅ hans₅
      (hfit.of_le (by rw [hpa]; omega))
  refine ⟨y₆, ((((hy₁.seq hy₂).seq (hy₃.seq hy₄)).seq hy₅).seq hy₆).mono ?_, hA, hqb, by
    rw [hpa]; omega⟩
  rw [hpt]
  unfold frontTime
  omega

/-- **The top-level program on the word RAM** (generic in the transition code). Under the
hypotheses of `pre_exec` and `preAlloc a T w gas ans + PrintAnswer.alloc L` fitting a word (`L`
the length of the output), `topProgram T` returns the bit string `encAnswer n n' (toAnswerF ans)`,
one bit per word, from the initial state on the input `bitWords (encInstance a)`
(`ExecutesList`), within `preTime a T w gas ans + PrintAnswer.time L + 1` instructions. -/
theorem topProgram_executesList {a : Instance} {c : StepCo (Req a.n a.n') a.n a.n'}
    (T : TransitionCode (LatticeCoW.coRep a.G a.G') c)
    (hreq : ∀ {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {rq : Req a.n a.n'} {f : ℕ},
      (LatticeCoW.coRep a.G a.G').ReqAt.At w m p rq f → T.ArgAt.At w m p rq f)
    (hGd : a.G.PosDef) (hGd' : a.G'.PosDef) {w gas : ℕ} {ans : Ans a.n a.n'} (hw : 2 ≤ w)
    (hrun : machineRun c gas (initCfg c.σ a.n a.n') = some ans)
    (hfit : Fits w (preAlloc a T w gas ans +
      PrintAnswer.alloc (encAnswer a.n a.n' (toAnswerF ans)).length)) :
    ∃ steps ≤ preTime a T w gas ans +
        PrintAnswer.time (encAnswer a.n a.n' (toAnswerF ans)).length + 1,
      ExecutesList w (topProgram T) (State.init (bitWords (encInstance a)))
        (bitWords (encAnswer a.n a.n' (toAnswerF ans))) steps := by
  obtain ⟨y, hy, hA, hqb, hqf⟩ := pre_exec T hreq hGd hGd' hw hrun (hfit.of_le (by omega))
  exact PrintAnswer.executesList (ioBank (z := 14 + T.r) (k := 43) (by norm_num))
    (Fin.castLE_injective _) hw hy hqb (f := y.regs qFr) rfl hA (hfit.of_le (by omega))

end TopW

/-! ### The final assembly for Algorithm 1.1 -/

section Final

variable {PF : PointFilter} {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle}
  {SO : ShrunkSubspaceOracle}

/-- **The reference top-level program**: the top-level program of the reference transition code
`refMachineCode` with the code parts `D4`, `D5` of the codes of Steps 4 and 5. It is one fixed
program for all instances: it depends only on the cited codes `CV`, `CH`, `CS`, `CG`, the point
filter `P` and `D4`, `D5`. -/
def refTopProgram (CV : VoronoiCode VO) (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO)
    (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF) (D4 D5 : CodeData) :
    Program .standard (14 + (refMachineCode CV CH CS CG P D4 D5).r + 277) :=
  TopW.topProgram (refMachineCode CV CH CS CG P D4 D5)

/-- **Instance independence of the top-level program** (item 4): on every instance, the
top-level program of `lipCode` is the reference program `refTopProgram` with the code parts of the
codes `S` of Steps 4 and 5 (proof `rfl`). In particular, codes of Steps 4 and 5 with the same code
parts on all instances give one fixed program for all instances. -/
theorem topProgram_lipCode {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    (BS : BalancedSplit) (MO : MembershipOracle) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G')) :
    TopW.topProgram (lipCode BS MO CV CH CS CG P S) =
      refTopProgram CV CH CS CG P (codeData S.T4) (codeData S.T5) :=
  rfl

/-- The gas of the run: twice the node bound `2^{2^199 n}` of the executed call tree. -/
abbrev lipGas (n : ℕ) : ℕ := 2 * 2 ^ (2 ^ 199 * n)

/-- The answer of the top-level lattice call of Algorithm 1.1 (before the conversion
`toAnswerF`). -/
abbrev lipAns (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle) (O : SquareHNFOracle)
    (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle) (a : Instance) :
    Ans a.n a.n' :=
  latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO a.G a.G' (fuelBound a.n) (inputBasisF a.n)
    (inputBasisF a.n')

/-- **The instruction bound of the top-level program on an instance** `a`: the front
(`frontTime`: setup, parsing, environment, input bases, request), the driver at the gas
`2 · 2^{2^199 n}` (`MachineDriver.time`), the answer conversion (`ToAnswerW.time` on the answer of
the top-level lattice call) and the printer (`PrintAnswer.time` of the output length), plus `41`. -/
def lipTime (BS : BalancedSplit) (MO : MembershipOracle) (CV : VoronoiCode VO)
    (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO)
    (P : ShellCoW.PointFilterCode PF) (a : Instance)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep a.G a.G') O SO a.G a.G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) a.G a.G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) a.G a.G')) (w : ℕ) : ℕ :=
  TopW.preTime a (lipCode BS MO CV CH CS CG P S) w (lipGas a.n) (lipAns PF BS MO O VO GO SO a) +
    PrintAnswer.time
      (encAnswer a.n a.n' (lipF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO a.G a.G')).length + 1

/-- **The word size the top-level program needs on an instance** `a`: the cells of the front,
the fuel, the driver's allocation at the gas `2 · 2^{2^199 n}`, the answer conversion and the
printer. -/
def lipAlloc (BS : BalancedSplit) (MO : MembershipOracle) (CV : VoronoiCode VO)
    (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO)
    (P : ShellCoW.PointFilterCode PF) (a : Instance)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep a.G a.G') O SO a.G a.G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) a.G a.G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) a.G a.G')) (w : ℕ) : ℕ :=
  TopW.preAlloc a (lipCode BS MO CV CH CS CG P S) w (lipGas a.n) (lipAns PF BS MO O VO GO SO a) +
    PrintAnswer.alloc
      (encAnswer a.n a.n' (lipF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO a.G a.G')).length

/-- **Algorithm 1.1 on the word RAM, given the codes of Steps 4 and 5** (item 3). For every
instance `a` whose Gram matrices are positive definite, every word size `w ≥ 2` with
`lipAlloc … a S w` fitting a word, the reference top-level program
`refTopProgram CV CH CS CG P (codeData S.T4) (codeData S.T5)`, started on the input
`bitWords (encInstance a)`, returns the encoding of the answer `lipF … a.G a.G'` of Algorithm 1.1
(`ExecutesList`, one bit per word) within `lipTime … a S w` instructions, and this answer is
correct (`Answer.IsCompactIso`, by `isCompactIso_lipF`). The hypotheses on the oracles are those
carried by their structures; the codes `CV` ([MV13]), `CH` ([KB79]), `CS` ([FSG23]), `CG`
([Bab16]), the point filter `P` (Corollary 1) and the codes `S` of Steps 4 and 5 are parameters
with their contracts. -/
theorem lip_executesList (BS : BalancedSplit) (MO : MembershipOracle) (CV : VoronoiCode VO)
    (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO)
    (P : ShellCoW.PointFilterCode PF) (a : Instance)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep a.G a.G') O SO a.G a.G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) a.G a.G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) a.G a.G'))
    (hGd : a.G.PosDef) (hGd' : a.G'.PosDef) {w : ℕ} (hw : 2 ≤ w)
    (hfit : Fits w (lipAlloc BS MO CV CH CS CG P a S w)) :
    ∃ steps ≤ lipTime BS MO CV CH CS CG P a S w,
      ExecutesList w (refTopProgram CV CH CS CG P (codeData S.T4) (codeData S.T5))
        (State.init (bitWords (encInstance a)))
        (bitWords (encAnswer a.n a.n' (lipF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO a.G a.G')))
        steps ∧
      (lipF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO a.G a.G').IsCompactIso a.G a.G' := by
  have hrun : machineRun (lipMachine PF BS MO (LatticeCoW.hermiteOf O) VO GO SO a.G a.G')
      (lipGas a.n) (TopW.initCfg _ a.n a.n') = some (lipAns PF BS MO O VO GO SO a) :=
    machineRun_latticeF_lipMachine PF BS MO (LatticeCoW.hermiteOf O) VO GO SO a.G a.G'
      (fuelBound a.n) (inputBasisF a.n) (inputBasisF a.n')
      (Nat.mul_le_mul_left 2 (lipMachineNodes_lipF_le PF BS MO (LatticeCoW.hermiteOf O) VO GO SO
        hGd hGd'))
  obtain ⟨steps, hsteps, hex⟩ := TopW.topProgram_executesList (lipCode BS MO CV CH CS CG P S)
    (fun h => h) hGd hGd' hw hrun hfit
  exact ⟨steps, hsteps, hex, isCompactIso_lipF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO hGd hGd'⟩

/-- **The skeleton of Theorem 1** (`CompactLatticeIsomorphismTheorem`). Let the codes of Steps 4
and 5 be given on every instance (`S a`) with the same code parts `D4`, `D5` on all instances
(uniform codes, `hS4`, `hS5`), and suppose that constants `c`, `k > 0` bound the instruction count
and the allocation of the top-level program at every width `w ≥ k (n + ⌊log₂ b⌋ + 1)` on every
instance with positive definite Gram matrices (`hbd`: `2 ≤ w`, `lipAlloc` fits a word, and
`lipTime ≤ 2^{c n} (b + 1)^c`). Then Theorem 1 holds on the word RAM, with the one fixed program
`refTopProgram CV CH CS CG P D4 D5`. What remains to prove it outright is exactly: Level-W codes
of Steps 4 and 5 and of the point filter with uniform code parts, and the cost and width bounds
`hbd` (Lemma 20 heights, the node bound, the cited bounds). -/
theorem compactLatticeIsomorphismTheorem_of_codes (PF : PointFilter) (BS : BalancedSplit)
    (MO : MembershipOracle) (O : SquareHNFOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle)
    (SO : ShrunkSubspaceOracle) (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : ShellCoW.PointFilterCode PF)
    (D4 D5 : CodeData)
    (S : ∀ a : Instance, ShellCoW.SubCodes (LatticeCoW.coRep a.G a.G') O SO a.G a.G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) a.G a.G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) a.G a.G'))
    (hS4 : ∀ a, codeData (S a).T4 = D4) (hS5 : ∀ a, codeData (S a).T5 = D5) (c k : ℕ) (hk : 0 < k)
    (hbd : ∀ a : Instance, a.G.PosDef → a.G'.PosDef → ∀ w : ℕ,
      logWidth k (2 ^ a.n * a.bits) ≤ w → 2 ≤ w ∧ Fits w (lipAlloc BS MO CV CH CS CG P a (S a) w) ∧
        lipTime BS MO CV CH CS CG P a (S a) w ≤ 2 ^ (c * a.n) * (a.bits + 1) ^ c) :
    CompactLatticeIsomorphismTheorem := by
  refine ⟨_, refTopProgram CV CH CS CG P D4 D5, c, k, hk, fun a hG hG' w hw => ?_⟩
  obtain ⟨hw2, hfit, htime⟩ := hbd a hG hG' w hw
  obtain ⟨steps, hsteps, hex, hiso⟩ := lip_executesList BS MO CV CH CS CG P a (S a) hG hG' hw2 hfit
  rw [hS4 a, hS5 a] at hex
  exact ⟨_, steps, hex, hsteps.trans htime, hiso⟩


end Final

end TopLevelW

end SingleExponentialLIP.WordRAM
