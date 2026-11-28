import SingleExponentialLIP.WordRAM.CostMono2.Linear
import SingleExponentialLIP.WordRAM.CostMono2.Machine

/-!
# Monotonicity of the word-RAM cost functions, continued

`WordRAM/CostMono.lean` proves `@[gcongr]` monotonicity lemmas for the cost functions of the
word-RAM modules of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest
Vectors* (Algorithm 1.1, Theorem 1) that existed on 2026-11-24. This file and the four files it
imports do the same for the modules added since, so that `gcongr` goes through every cost
composition when the final running-time theorem evaluates the costs at uniform bounds.

* `CostMono2/Groups.lean`: `Groups/TupleTransporter2`, `TupleTransporter3`, `CosetOps`,
  `AltFactors2`, `AltFactors3`, `SocleFiltration`, `CanonTransporter`, `CanonTransporter2`;
* `CostMono2/Groups2.lean`: `Groups/RadicalRemoval`–`RadicalRemoval5`, `RemoveRadical`,
  `RemoveRadical2`, `PairStabilizer`, `PairStabilizer2`, `PairStabilizer3`, `Lemma10`,
  `PointFilter`–`PointFilter4`;
* `CostMono2/Linear.lean`: `Linear/Isotypic*`, `IsotypicSummands`, `IsotypicSummands2`,
  `HalvingTools`–`HalvingTools6`;
* `CostMono2/Machine.lean`: `Shell/BaseCosets`, `Shell/Glue`, `Machine/ShellCo`, `Unwind`,
  `Step5Co`, `Step5Triples`, `Step5Tuples`–`Step5Tuples4`, `TopLevel`, `TopLevel2`,
  `Cost/DriverCost`, `Cost/PotentialTreeFuel`.

## Coverage

The natural-number-valued definitions of `SingleExponentialLIP` (in the imported modules) whose name
contains `time`, `alloc` or `cost` (in any case) and the definitions they use, transitively, that
have an explicit natural-number argument not occurring in a later type: 1253 definitions. 534 are
covered by `CostMono.lean` (4 of them, `MachineDriver.time`, `alloc`, `transitionTime`,
`prefixAlloc`, with the word size fixed as there); 677 get a lemma here (668 by a new lemma, with
two lemmas each for `IsoAlg.wordBound` and `RadicalRemovalW.ResPermW.time`, and 9 by tagging an
existing lemma of their module `@[gcongr]`); 41 have only fixed arguments (no lemma, see below;
among them `MachineDriver.stepTime` and `LatticeCoW.startTime`, `resumeTime`, `advanceTime`, as in
`CostMono.lean`); and `Algorithm.Machine.callCost` is excluded (not monotone, below). In addition:
16 lemmas at the codes of `PairStabW.ActOrbitW` (2 on the code fields, 14 on the costs) and the
counterexamples `IsoAlg.wordBound_not_mono_exponent`, `RadicalRemovalW.ResPermW.time_not_mono_dim`.

## Method

As for `CostMono.lean`, the lemmas are generated mechanically: an enumeration of the
natural-number-valued definitions of the environment and of the existing `@[gcongr]` and
monotonicity lemmas, the closure of the cost functions, an order in which the functions a cost calls
come first, and statements printed by a meta-program, each proved by `unfold F; gcongr` except in
the cases described in the headers of the four files (side goals of powers, case splits at a
vanishing base, inductions over recursions and lists, and the codes of `PairStabW.ActOrbitW`). An
existing lemma of a module is tagged `@[gcongr]` instead when it varies all the arguments and has
the `gcongr` shape; where the name `F_mono` was taken by a lemma of another shape (fewer varying
arguments, specialized codes), the lemma here is `F_mono'` (26 cases; `IsoAlg.wordBound_mono'` and
`RadicalRemovalW.ResPermW.time_mono'` are the versions with a side condition).

## Arguments kept fixed, and functions without a lemma

* The word size `w` of the shell-step, gluing, Step 5, unwinding, point-filter and top-level costs,
  which enter `w` only through abstract instruction bounds of codes (`PointFilterCode.time`,
  `TransitionCode.startTime`/`resumeTime`, `Step5CoW.PrepCode.time`, `TriplesCode.time`,
  `TupleCode.enterTime`/`resumeTime`, `Step5TuplesW.TupSpec`'s `X.time`, `M.time`, `C.time`,
  `PointFilterW.Lemma10Code.time`, `MachineDriver.time`/`alloc`, as in `CostMono.lean`). Nothing is
  assumed about these fields, so the costs whose only natural-number argument is `w` get no lemma:
  `GlueW.Glue2W.alloc`, `GlueW.Glue2W.pfAlloc`, `GlueW.Glue2W.pfTime`, `GlueW.Glue2W.time`,
  `GlueW.GlueFoldW.alloc`, `GlueW.GlueFoldW.pickAlloc`, `GlueW.GlueFoldW.pickTime`,
  `GlueW.GlueFoldW.time`, `PointFilterW.tailCost`, `PointFilterW.ttime`, `PointFilterW.vtime`,
  `ShellCoW.dispatchCost`, `ShellCoW.finishCost`, `ShellCoW.resumeTime`, `ShellCoW.startTime`,
  `ShellCoW.step3ResumeTime`, `Step5CoW.PrepW.time`, `Step5CoW.levelTime`, `Step5CoW.resumeTime`,
  `Step5CoW.startTail`, `Step5CoW.startTime`, `Step5TuplesW.TopW.enterTime`,
  `Step5TuplesW.TopW.resumeTime`, `TopLevelW.DispatchW.resumeTime`, `TopLevelW.DispatchW.startTime`,
  `TopLevelW.lipAlloc`, `TopLevelW.lipTime`, `UnwindW.filtCost`, `UnwindW.levelCost`,
  `UnwindW.liftCost`, `UnwindW.loopTime`, `UnwindW.time`.
* The arguments `N`, `cs`, `s` of the generic `PairStabW.ActOrbitW` costs (abstract `Ca.time`,
  `Ce.time`), and correspondingly of `HalvingToolsW.StabSearchW`, `StabFW`; at the library's codes
  all arguments vary (`ActOrbitW.F_mono_conjPairs` at `conjPairsCode`, `pairSetEqvCode C`;
  `HalvingToolsW.StabConjW.time_mono`, `alloc_mono` at `refConj d β`, `refAgree d β`;
  `HalvingToolsW.StabVecSpanW.time_mono`, `alloc_mono` at `refVec d β`, `refSpan d β s`).
* Indices: of the pieces of `GlueW.GlueFoldW` (`stepTime`, `stepAlloc`: no lemma; `restTime`: its
  start index is fixed) and of the tuples of Step 5 (`Step5TuplesW.TupStepW.time`, `LoopW.time`: no
  lemma); `Step5TuplesW.LoopW.loopTime` is not monotone in its iteration count (early exit): no
  lemma.
* `Algorithm.Machine.callCost` (`Cost/DriverCost.lean`, the exact cost of the executed call tree at
  a given fuel) gets no lemma: it is not monotone in the fuel in general, since the answers
  `fuelRec step k r'` that drive the suspensions change with the fuel `k`.
* Side conditions: `IsoAlg.wordBound` in its exponent and `RadicalRemovalW.ResPermW.time` in the
  dimension are monotone only for a positive base (`wordBound_not_mono_exponent`,
  `ResPermW.time_not_mono_dim`); their `_mono'` lemmas carry the side condition `0 < D'` (resp.
  `0 < B'`), which `gcongr` discharges at all uses.
-/
