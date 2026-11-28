import SingleExponentialLIP.WordRAM.CostMono4.Machine
import SingleExponentialLIP.WordRAM.CostMono4.Halving
import SingleExponentialLIP.WordRAM.CostMono4.Lemma16
import SingleExponentialLIP.WordRAM.CostMono4.Bounds
import SingleExponentialLIP.WordRAM.CostMono4.AsmBounds

/-!
# Monotonicity of the word-RAM cost functions, continued (version 4)

`WordRAM/CostMono.lean`, `WordRAM/CostMono2.lean` and `WordRAM/CostMono3.lean` prove `@[gcongr]`
monotonicity lemmas for the cost functions of the word-RAM modules of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors* (Algorithm 1.1, Theorem 1). This file
and the five files it imports do the same for the modules integrated after `CostMono3.lean` and for
the closed-form cost bounds of `Cost/`, so that `gcongr` goes through every cost composition when
the final running-time theorem evaluates the costs at uniform bounds.

* `CostMono4/Machine.lean`: `Machine/Step5Tuples10` (the table of Eq. (16) of Step 5); the costs of
  `Machine/AsmCoW`–`AsmCoW8` (Lemma 18's transitions) and `Groups/PointFilter5` (the point filter of
  the final theorem) have no varying argument;
* `CostMono4/Halving.lean`: `Linear/HalvingTools7`, `HalvingTools8` (Lemma 16's tools);
* `CostMono4/Lemma16.lean`: `Linear/Lemma16W`, `Lemma16WF`, `Lemma16WLoop`, `Lemma16WStepF`,
  `Lemma16WChain`, `Lemma16WGuard`, `Lemma16WGuard2`, `Lemma16WSym`, `Lemma16WCode`, `Lemma16WTerm`,
  `Lemma16WTerm2`, `Lemma16WSummand`, `Lemma16WSummand2`, `Lemma16WSummand3`, `Lemma16WTail`,
  `Lemma16WFinal` (Lemma 16 relative to the halving step's contract);
* `CostMono4/Bounds.lean`: `Cost/Step4Bounds`, `Step4Bounds2`, `Step5Bounds`–`Step5Bounds4`,
  `Step5Heights`–`Step5Heights4`, `FinalCost` (closed-form bounds, heights and exponents), with the
  functions of `Cost/AnswerHeights`, `BlockHeights`, `ShellStepBounds`, `ShellStepBounds2` they use;
* `CostMono4/AsmBounds.lean`: `Cost/AsmBounds`–`AsmBounds7` (the bounds of Lemma 18's assembly).

## Coverage

The natural-number-valued definitions of `SingleExponentialLIP` (in the imported modules) whose name
contains `time`, `alloc` or `cost` (in any case), the definitions with an explicit natural-number
argument of the cost-bound modules `Cost/Step4Bounds*`, `Step5Bounds*`, `AsmBounds*`,
`Step5Heights*`, `FinalCost`, the bit bounds `Lemma16W.outBits`, `Lemma16W.termBeta`, the roots of
the earlier versions, and the definitions they use, transitively, that have an explicit
natural-number argument not occurring in a later type: 1492 definitions, 1302 of them in the closure
of `CostMono3.lean` (covered there, by `CostMono2.lean` or `CostMono.lean`, or listed there as
without a lemma). Of the 190 others, 174 get a new lemma here and 2 (`answerGenHt`, `blockA`) are
covered by tagging the existing `WordRAM.Step5Heights.answerGenHt_mono`,
`LatticeStepBounds.blockA_mono` `@[gcongr]`; 14 have only fixed arguments (no lemma, see below). In
addition: 5 antitone lemmas `F_anti` for the costs of Step 5's table that decrease as the word size
grows, 6 counterexamples (`F_not_mono_wordSize`, `AsmBounds.asmLvlHt_not_mono_depth`), and 1
side-condition version (`AsmBounds.asmLvlHt_mono''`): 180 theorems tagged `@[gcongr]` in all.

The other natural-number-valued definitions of the new modules with such an argument are not cost
bounds and are not covered (as `MachineDriver.potential` in `CostMono.lean`): the potentials of
loops (`AsmCoW.loopμ`, `Lemma16W.LoopW.LPot`) and an index (`Lemma16W.halfLo`).

## Method

As for `CostMono.lean`–`CostMono3.lean`, the lemmas are generated mechanically (generator
`docs/tools/costmono4-gen`): an enumeration of the natural-number-valued definitions of the
environment and of the existing `@[gcongr]` and monotonicity lemmas, the closure of the cost
functions, an order in which the functions a cost calls come first, and statements printed by a
meta-program, each proved by `unfold F; gcongr`, except: the stabilizers of `HalvingTools7`
(unfolded down to the code fields, as in `CostMono2`), `Step5TuplesW.MTabW.levMax` (a maximum over a
list, by induction), `Lemma16W.LoopW.loopTime` and `AsmBounds.asmLvlHt` (by induction on the
recursion), and `expPolyBound`, `asmSHt` (a side goal `1 ≤ _ + 1` closed by `omega`). The antitone
lemmas, the side-condition version and the counterexamples are written by hand: the antitone lemmas
by `gcongr` from those of `CostMono3`, the counterexamples from the counterexamples of `CostMono3`
(empty point lists) and, for `asmLvlHt`, by `decide`.

## Arguments kept fixed, and functions without a lemma

* The word size `w` where it enters only through abstract instruction bounds of codes, about which
  nothing is assumed (as in `CostMono.lean`–`CostMono3.lean`): the gluing codes of Step 5's table
  (`GlueW.GlueFoldW.time`, `alloc`), the phases of Lemma 18 (`AsmCoW.Phases`), the codes of the
  point filter (`PointFilterW.vtime`), and the halving step and terminal codes of Lemma 16
  (`StepCode`, `TermCode`). It is fixed in `Step5TuplesW.MTabW.midT`, `midA`, `pairT` and
  `Lemma16W.LoopW.stepCost`, `loopTime`. The costs whose only natural-number argument is such a `w`
  get no lemma: `AsmCoW.advTime`, `AsmCoW.nextTime`, `AsmCoW.pairCost`, `AsmCoW.resumeTime`,
  `AsmCoW.startTime`, `Lemma16W.Lemma16CodeW.mainTime`, `Lemma16W.Lemma16CodeW.time`,
  `Lemma16W.LoopW.termCost`, `PointFilterW.ttimeG`, `Step5TuplesW.MTabW.glueA`,
  `Step5TuplesW.MTabW.glueT`, `Step5TuplesW.MTabW.pairMax`, `Step5TuplesW.MTabW.time`.
* **Not monotone: the word size of digit counts.** The costs of the pieces of Step 5's table are
  stated at digit counts (`digitLen w N`, base `2^{⌊w/2⌋}`), which decrease as `w` grows: for
  `Step5TuplesW.MTabW.pieceCost` (without a lemma: only argument `w`), `levT`, `levMax`, `piecesT`,
  `piecesA` (whose `_mono` lemmas vary `β` with `w` fixed), `F_anti` (`@[gcongr]`) is the
  antitonicity in `w` and `F_not_mono_wordSize` a counterexample to monotonicity in `w`. A bound at
  a word size `w₀` holds at every `w ≥ w₀`.
* **Not monotone: the depth of a recursion.** `AsmBounds.asmLvlHt` is monotone in its depth only for
  a positive dimension (`AsmBounds.asmLvlHt_not_mono_depth`); `AsmBounds.asmLvlHt_mono'` keeps the
  depth fixed, `AsmBounds.asmLvlHt_mono''` varies it under the side condition `0 < n'`.
* **The fuel of Lemma 16's loop.** `Lemma16W.LoopW.loopTime` keeps its fuel fixed: at fuel `0` it
  charges the terminal cost, at a larger fuel possibly a balanced step instead (abstract bounds of
  different codes, not comparable); no counterexample is proved, which would need instances of the
  contracts `StepCode`, `TermCode`.
-/
