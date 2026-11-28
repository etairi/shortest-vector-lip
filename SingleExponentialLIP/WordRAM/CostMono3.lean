import SingleExponentialLIP.WordRAM.CostMono3.Step4
import SingleExponentialLIP.WordRAM.CostMono3.Step5
import SingleExponentialLIP.WordRAM.CostMono3.Driver

/-!
# Monotonicity of the word-RAM cost functions, continued (version 3)

`WordRAM/CostMono.lean` and `WordRAM/CostMono2.lean` prove `@[gcongr]` monotonicity lemmas for the
cost functions of the word-RAM modules of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors* (Algorithm 1.1, Theorem 1) up to commit ac79da7. This file and the
three files it imports do the same for the modules integrated since, so that `gcongr` goes through
every cost composition when the final running-time theorem evaluates the costs at uniform bounds.

* `CostMono3/Step4.lean`: `Machine/Step4Co`–`Step4Co5` (Step 4);
* `CostMono3/Step5.lean`: `Machine/Step5Tuples5`–`Step5Tuples9` (Step 5's tuple routines) and the
  digit counts `digitLen`, `ratDigits` (`Bignum/Basic`, `Bignum/Rat`) that their costs use;
* `CostMono3/Driver.lean`: `Algorithm/GenCoroutine`, `Machine/GDriver` (the generic stack driver),
  `Machine/AssemblyDriver` (Lemma 18's driver), `Machine/TopLevel3` (the rank test), and
  `Cost/LatticeStepBounds` (the uniform bounds of the lattice-step transitions), with the heights
  `lipCallHt` (`Cost/AnswerHeights`) and `blockFactor` (`Cost/BlockHeights`) they use.

## Coverage

The natural-number-valued definitions of `SingleExponentialLIP` (in the imported modules) whose name
contains `time`, `alloc` or `cost` (in any case), the closed-form bounds `startBound`,
`resumeRestBound`, `relBound`, `levelBound`, `latticeStepBound`, `latticeStepHt` of
`Cost/LatticeStepBounds`, the gas bound `GMachineDriver.asmGas`, and the definitions they use,
transitively, that have an explicit natural-number argument not occurring in a later type: 1302
definitions, 1253 of them in the closure of `CostMono2.lean` (covered there or by `CostMono.lean`,
or listed there as without a lemma). Of the 49 others, 31 get a new lemma here and 1 (`digitLen`) is
covered by tagging the existing `digitLen_mono` `@[gcongr]`; 16 have only fixed arguments (no lemma,
see below); and `Algorithm.GMachine.callCost` is excluded (not monotone, below). In addition: 9
antitone lemmas `F_anti` for the costs that decrease as the word size grows, and 10 counterexamples
`F_not_mono_wordSize`, `callCost_not_mono_fuel`.

The other natural-number-valued definitions of these modules with such an argument are not cost
bounds and are not covered (as `MachineDriver.potential` in `CostMono.lean`): the counts of the
executed call tree in the fuel (`Algorithm.GMachine.execNodes`, `execTransitions`,
`Algorithm.asmCoNodes`), the potentials of loops (`GMachineDriver.potential`, `Step4CoW.loopμ`) and
an address (`Step4CoW.tblPtr`).

## Method

As for `CostMono.lean` and `CostMono2.lean`, the lemmas are generated mechanically: an enumeration
of the natural-number-valued definitions of the environment and of the existing `@[gcongr]` and
monotonicity lemmas, the closure of the cost functions, an order in which the functions a cost calls
come first, and statements printed by a meta-program, each proved by `unfold F; gcongr` except
`lipCallHt_mono` (a case split at a vanishing base). The antitone lemmas and the counterexamples are
written by hand: `digitLen_anti` from `Nat.digits_length_le_iff` and
`Nat.lt_base_pow_length_digits`, the others by `gcongr` and inductions over lists; the
counterexamples by `decide` (which evaluates `Nat.digits`; for `PairCosetW` after computing the
squared norm by `simp`) and, for `callCost`, an explicit coroutine.

## Arguments kept fixed, and functions without a lemma

* The word size `w` where it enters only through abstract instruction bounds of codes, about which
  nothing is assumed (as in `CostMono.lean`, `CostMono2.lean`): `GTransitionCode.startTime`/
  `resumeTime` (`GMachineDriver.transitionTime`, `time`, `alloc`, `prefixAlloc`, with `w` fixed),
  `AssemblyCode.time` and `PointFilterCode.time` (Step 4's and Step 5's transitions), and
  `TopLevelW.lipTime`/`lipAlloc`. The costs whose only natural-number argument is such a `w` get no
  lemma: `GMachineDriver.stepTime`, `Step4CoW.advTime`, `Step4CoW.finTime`, `Step4CoW.labelTime`,
  `Step4CoW.postTime`, `Step4CoW.resumeTime`, `Step5TuplesW.CosetW.someTime`,
  `Step5TuplesW.CosetW.time`, `TopLevelW.lipAlloc2`, `TopLevelW.lipTime2`.
* **Not monotone: the word size of digit counts.** `digitLen w N` counts the base-`radix w` digits
  of `N` (`radix w = 2^{⌊w/2⌋}`), so it decreases as `w` grows
  (`digitLen_not_mono_wordSize : digitLen 4 4 < digitLen 2 4`), and so do `ratDigits` and the costs
  of Step 5 stated at the digit counts of the actual data. Without a lemma (only argument `w`):
  `Step5TuplesW.LookupW.dig2`, `Step5TuplesW.LookupW.entryTime`, `Step5TuplesW.LookupW.loopTime`,
  `Step5TuplesW.LookupW.time`, `Step5TuplesW.LookupW.vdig`, `ratDigits`. `w` is fixed in
  `Step5TuplesW.PairCosetW.formsTime_mono`, `time_mono` (which vary `β`, `ℓ`). For all nine
  functions (with `digitLen`), `F_not_mono_wordSize` is a counterexample and `F_anti` (`@[gcongr]`)
  the antitonicity in `w`, monotone in the other size arguments: a bound at a word size `w₀` holds
  at every `w ≥ w₀`. No side condition makes them monotone in `w`.
* **Not monotone: the fuel.** `Algorithm.GMachine.callCost` gets no lemma
  (`Algorithm.GMachine.callCost_not_mono_fuel`: at fuel `1` the default answers make a coroutine
  issue two requests, at fuel `2` the real answer makes it stop after one, and its call costs `5`,
  then `4`). There is no side-condition version; the running time uses `GMachine.callCost_le`.
-/
