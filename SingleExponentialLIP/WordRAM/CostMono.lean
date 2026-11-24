import SingleExponentialLIP.WordRAM.Machine.LatticeCo
import SingleExponentialLIP.WordRAM.Shell.Branch
import SingleExponentialLIP.WordRAM.Shell.GramGraph
import SingleExponentialLIP.WordRAM.Groups.CosetMerge
import SingleExponentialLIP.WordRAM.Groups.AltFactors
import SingleExponentialLIP.WordRAM.Groups.TupleTransporter
import SingleExponentialLIP.WordRAM.IO

/-!
# Monotonicity of the word-RAM cost functions

Every word-RAM routine implementing Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (Theorem 1) comes with explicit instruction and
allocation bounds (`time`, `alloc`, `polyTime`, `polyAlloc`, `bodyTime`, …), composed from the
bounds of its sub-routines and evaluated at size parameters: dimensions, list lengths, bit and digit
bounds, heights. The final cost theorem evaluates them at uniform bounds (the heights of Lemma 20,
`Cost/BlockHeights.lean`; at most `2 (2^r − 1)` relevant vectors for rank `r`, Lemma 2; ranks at
most `n`), which needs monotonicity in the size arguments. This file proves it, bottom-up, and
applies it to the lattice-step transitions.

## Main results

* **One `@[gcongr]` lemma per cost function** of the library: `Bignum/` (`ℕ`, `ℤ`, `ℚ`
  arithmetic, bit I/O), `LinAlg/` (`Bareiss`, `RatSolve`, `RatVec`, `Proj`, `GramRealize`),
  `IO`, `OracleContracts`, `Lattice/` (`ShortestShellSqrt`, `ShortestShellRealize`,
  `ShortestShellRelevant`, `ShortestShell`, `HNF`, `SpanBasis`, `Sections`), `Shell/`
  (`ShellData`, `Dichotomy`, `Branch`, `GramGraph`), `Groups/` (`Perm`, `Orbit`, `SocleFactors`,
  `Order`, `AltFactors`, `Cosets`, `CosetRelGL`, `CosetMerge`, `TupleTransporter`), `Machine/`
  (`Driver`, `LatticeCo`): for a cost function `F`, `F_mono` states
  `F a₁ … aₖ ≤ F a₁' … aₖ'` under `aᵢ ≤ aᵢ'` for **all** its explicit natural-number arguments
  that do not occur in the types of later arguments; the other arguments (cited programs, matrices,
  lists, flags, and the word size `w` of `MachineDriver` and `LatticeCoW`) are fixed. For example
  `GramTableW.time_mono`, `LDLW.time_mono`, `GramRealizeW.time_mono`, `RowGramW.time_mono`,
  `RelLoopW.time_mono`, `NormsW.time_mono`, `SelectW.time_mono`, `ProjListW.time_mono`,
  `ShortestShellW.time_mono` and `ProjBasisW.time_mono` (in the height `H`),
  `LatticeCoW.sidePoly_mono`, `quotPoly_mono`, `cmpPoly_mono`. Since all of them are `gcongr`
  lemmas, `gcongr` proves the monotonicity of any expression built from these functions.
* Names: where a lemma `F_mono` with fewer varying arguments already exists, the lemma here is
  `F_mono'` (`PivotRowW` and `SchurW` `time`/`alloc`, `RelevantW.polyTime`/`polyAlloc`,
  `ShellBranchW.BranchW.tailTime`/`tailAlloc`, `AltFactorsW.altAllocBound`/`altTestBound`/
  `memAllTime`); where it exists in this form it is only tagged `@[gcongr]` (`RatMake`,
  `SqrtListW`, `IsAltTestW.factIterTime`/`factIterAlloc`).
* Also `stageEntryBound_mono` (cslib-frontier's Bareiss bound), `citedPolyBound_mono`,
  `citedExpPolyBound_mono`, `citedQuasiPolyBound_mono`, and the size bounds
  `DichotomyW.famBound`, `denExp`, `familySizeBound`, `NatGcd.cells`, and
  `SocleFactorsW.prodBound_mono'` (by induction).
* Cases needing more than `unfold F; gcongr`: `citedPolyBound c s = (c (s + 1))^c` and
  `citedExpPolyBound` (the exponent `c` varies and the base vanishes at `c = 0`: case split),
  `citedQuasiPolyBound` (side condition `1 ≤ Nat.log 2 (n + 2)`), `stageEntryBound` and
  `SpanBasisW.zBound` (side conditions `1 ≤ B + 1`, `1 ≤ 2^x` for varying exponents),
  `HNFW.stageBound` (the integer bound `hnfRedBound` under `Int.toNat`, rewritten as a natural
  number), the conditional `IndivSearchW.initTime`, and the recursions
  `SocleFactorsW.loopTime`/`loopAlloc` (monotone in the fuel, by induction). Factorials, `Nat.log`
  and `Nat.clog` (`RelLoopW.solK`, `HNFW.elimBits`, `ShellBranchW.GateW.time`, …), the sums of
  `MachineDriver` (in the number of steps) and the truncated subtraction of
  `LatticeCoW.relCount r = 2 (2^r − 1)` go through `gcongr` directly.
* **The payoff** (namespace `LatticeCoW`): `sideTime_le_of_le`, `quotCost_le_of_le` and
  `quotTime_le_of_le` (`ShortestShellW.time`/`alloc` and `ProjBasisW.time`/`alloc` at a uniform
  height bound the costs at the actual heights `sideH`, `quotH`), `length_shellOf_le_of_le`
  (`|X| ≤ 2 (2^r − 1)` for `|B| ≤ r`), `quotH_shellOf_le_of_le` (`quotH ≤ H + relHt n r H`),
  `sideTime_le_uniform`, `cmpCost_le_uniform`, `quotCost_shellOf_le_uniform`,
  `levelTime_le_uniform`, and **`startTime_le_uniform`**, **`resumeTime_le_uniform`**: the closed
  forms `startTime_le` and `resumeTime_le` with the actual ranks, shell sizes and heights replaced
  by uniform bounds `r`, `relCount r` and `H`. Glue: `sideH_eq_htCall`,
  `RelevantW.callBound_le_of_le`.

## Notes

* Coverage: the natural-number-valued definitions of `SingleExponentialLIP.WordRAM` (in the modules
  imported here) whose name contains `time` or `alloc` (in any case), the definitions they use,
  `citedExpPolyBound`, `DichotomyW.famBound`, `denExp`, `familySizeBound`, `NatGcd.cells` and
  `SocleFactorsW.prodBound`: 539 definitions (533 new lemmas, 6 tagged existing ones; plus
  cslib-frontier's `stageEntryBound`), each monotone in all its explicit natural-number arguments
  not occurring in later types; none had to be excluded as non-monotone. The only such arguments
  left fixed are the word size `w` of `MachineDriver.stepTime`, `transitionTime`, `time`, `alloc`,
  `prefixAlloc` and of `LatticeCoW.advanceTime`, `startTime`, `resumeTime`: these depend on `w` only
  through the abstract fields `TransitionCode.startTime`, `TransitionCode.resumeTime` and
  `UnwindCode.time`, about which nothing is assumed (so `stepTime`, `advanceTime`, `startTime`,
  `resumeTime` get no lemma). The driver's `MachineDriver.potential` is antitone in its step index
  by design; it is a potential, not a cost bound.
* The [MV13] and [KB79] contract bounds at the actual call arguments (`RelevantW.callBound`,
  `HNFW.callBound`) are not functions of the heights; they are kept as they are.
* Apart from the cases listed above, each lemma `F_mono` is proved by `unfold F; gcongr`, in an
  order where the lemmas of the functions that `F` calls come first.
-/

namespace SingleExponentialLIP.WordRAM

/-! ### `stageEntryBound` (cslib-frontier) -/

/-- `stageEntryBound m n B = (min m n + 1)! (B + 1)^(min m n + 1)` (cslib-frontier) is monotone
in all three arguments. -/
@[gcongr] theorem stageEntryBound_mono {m m' n n' B B' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hB : B ≤ B') :
    Cslib.LinearAlgebra.stageEntryBound m n B ≤ Cslib.LinearAlgebra.stageEntryBound m' n' B' := by
  unfold Cslib.LinearAlgebra.stageEntryBound
  gcongr
  omega

/-! ### `WordRAM/Bignum/Compare.lean` -/

/-- `NatCmp.time` is monotone in `la`, `lb`. -/
@[gcongr] theorem NatCmp.time_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    NatCmp.time la lb ≤ NatCmp.time la' lb' := by
  unfold NatCmp.time; gcongr

/-- `NatCopy.alloc` is monotone in `la`. -/
@[gcongr] theorem NatCopy.alloc_mono {la la' : ℕ} (hla : la ≤ la') :
    NatCopy.alloc la ≤ NatCopy.alloc la' := by
  unfold NatCopy.alloc; gcongr

/-- `NatCopy.time` is monotone in `la`. -/
@[gcongr] theorem NatCopy.time_mono {la la' : ℕ} (hla : la ≤ la') :
    NatCopy.time la ≤ NatCopy.time la' := by
  unfold NatCopy.time; gcongr

/-! ### `WordRAM/Bignum/Add.lean` -/

/-- `NatAdd.alloc` is monotone in `la`, `lb`. -/
@[gcongr] theorem NatAdd.alloc_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    NatAdd.alloc la lb ≤ NatAdd.alloc la' lb' := by
  unfold NatAdd.alloc; gcongr

/-- `NatAdd.time` is monotone in `la`, `lb`. -/
@[gcongr] theorem NatAdd.time_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    NatAdd.time la lb ≤ NatAdd.time la' lb' := by
  unfold NatAdd.time; gcongr

/-! ### `WordRAM/Bignum/Sub.lean` -/

/-- `NatSub.alloc` is monotone in `la`, `lb`. -/
@[gcongr] theorem NatSub.alloc_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (_hlb : lb ≤ lb') :
    NatSub.alloc la lb ≤ NatSub.alloc la' lb' := by
  unfold NatSub.alloc; gcongr

/-- `NatSub.time` is monotone in `la`, `lb`. -/
@[gcongr] theorem NatSub.time_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    NatSub.time la lb ≤ NatSub.time la' lb' := by
  unfold NatSub.time; gcongr

/-- `NatTrim.time` is monotone in `n`. -/
@[gcongr] theorem NatTrim.time_mono {n n' : ℕ} (hn : n ≤ n') :
    NatTrim.time n ≤ NatTrim.time n' := by
  unfold NatTrim.time; gcongr

/-! ### `WordRAM/Bignum/Shift.lean` -/

/-- `NatBitLen.time` is monotone in `nbits`. -/
@[gcongr] theorem NatBitLen.time_mono {nbits nbits' : ℕ} (hnbits : nbits ≤ nbits') :
    NatBitLen.time nbits ≤ NatBitLen.time nbits' := by
  unfold NatBitLen.time; gcongr

/-- `NatOfWord.alloc` is monotone in `ℓ`. -/
@[gcongr] theorem NatOfWord.alloc_mono {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') :
    NatOfWord.alloc ℓ ≤ NatOfWord.alloc ℓ' := by
  unfold NatOfWord.alloc; gcongr

/-- `NatOfWord.time` is monotone in `ℓ`. -/
@[gcongr] theorem NatOfWord.time_mono {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') :
    NatOfWord.time ℓ ≤ NatOfWord.time ℓ' := by
  unfold NatOfWord.time; gcongr

/-- `NatShl1.alloc` is monotone in `la`. -/
@[gcongr] theorem NatShl1.alloc_mono {la la' : ℕ} (hla : la ≤ la') :
    NatShl1.alloc la ≤ NatShl1.alloc la' := by
  unfold NatShl1.alloc; gcongr

/-- `NatShl1.time` is monotone in `la`. -/
@[gcongr] theorem NatShl1.time_mono {la la' : ℕ} (hla : la ≤ la') :
    NatShl1.time la ≤ NatShl1.time la' := by
  unfold NatShl1.time; gcongr

/-- `NatShr1.alloc` is monotone in `la`. -/
@[gcongr] theorem NatShr1.alloc_mono {la la' : ℕ} (hla : la ≤ la') :
    NatShr1.alloc la ≤ NatShr1.alloc la' := by
  unfold NatShr1.alloc; gcongr

/-- `NatShr1.time` is monotone in `la`. -/
@[gcongr] theorem NatShr1.time_mono {la la' : ℕ} (hla : la ≤ la') :
    NatShr1.time la ≤ NatShr1.time la' := by
  unfold NatShr1.time; gcongr

/-! ### `WordRAM/Bignum/Mul.lean` -/

/-- `NatMul.alloc` is monotone in `la`, `lb`. -/
@[gcongr] theorem NatMul.alloc_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    NatMul.alloc la lb ≤ NatMul.alloc la' lb' := by
  unfold NatMul.alloc; gcongr

/-- `NatMul.time` is monotone in `la`, `lb`. -/
@[gcongr] theorem NatMul.time_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    NatMul.time la lb ≤ NatMul.time la' lb' := by
  unfold NatMul.time; gcongr

/-! ### `WordRAM/Bignum/Int.lean` -/

/-- `IntAdd.alloc` is monotone in `la`, `lb`. -/
@[gcongr] theorem IntAdd.alloc_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    IntAdd.alloc la lb ≤ IntAdd.alloc la' lb' := by
  unfold IntAdd.alloc; gcongr

/-- `IntAdd.coreTime` is monotone in `la`, `lb`. -/
@[gcongr] theorem IntAdd.coreTime_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    IntAdd.coreTime la lb ≤ IntAdd.coreTime la' lb' := by
  unfold IntAdd.coreTime; gcongr

/-- `IntAdd.time` is monotone in `la`, `lb`. -/
@[gcongr] theorem IntAdd.time_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    IntAdd.time la lb ≤ IntAdd.time la' lb' := by
  unfold IntAdd.time; gcongr

/-- `IntCmp.time` is monotone in `la`, `lb`. -/
@[gcongr] theorem IntCmp.time_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    IntCmp.time la lb ≤ IntCmp.time la' lb' := by
  unfold IntCmp.time; gcongr

/-- `IntMul.alloc` is monotone in `la`, `lb`. -/
@[gcongr] theorem IntMul.alloc_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    IntMul.alloc la lb ≤ IntMul.alloc la' lb' := by
  unfold IntMul.alloc; gcongr

/-- `IntMul.time` is monotone in `la`, `lb`. -/
@[gcongr] theorem IntMul.time_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    IntMul.time la lb ≤ IntMul.time la' lb' := by
  unfold IntMul.time; gcongr

/-- `IntNeg.alloc` is monotone in `la`. -/
@[gcongr] theorem IntNeg.alloc_mono {la la' : ℕ} (hla : la ≤ la') :
    IntNeg.alloc la ≤ IntNeg.alloc la' := by
  unfold IntNeg.alloc; gcongr

/-- `IntNeg.time` is monotone in `la`. -/
@[gcongr] theorem IntNeg.time_mono {la la' : ℕ} (hla : la ≤ la') :
    IntNeg.time la ≤ IntNeg.time la' := by
  unfold IntNeg.time; gcongr

/-- `IntOfNat.alloc` is monotone in `la`. -/
@[gcongr] theorem IntOfNat.alloc_mono {la la' : ℕ} (hla : la ≤ la') :
    IntOfNat.alloc la ≤ IntOfNat.alloc la' := by
  unfold IntOfNat.alloc; gcongr

/-- `IntOfNat.time` is monotone in `la`. -/
@[gcongr] theorem IntOfNat.time_mono {la la' : ℕ} (hla : la ≤ la') :
    IntOfNat.time la ≤ IntOfNat.time la' := by
  unfold IntOfNat.time; gcongr

/-- `IntSub.alloc` is monotone in `la`, `lb`. -/
@[gcongr] theorem IntSub.alloc_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    IntSub.alloc la lb ≤ IntSub.alloc la' lb' := by
  unfold IntSub.alloc; gcongr

/-- `IntSub.time` is monotone in `la`, `lb`. -/
@[gcongr] theorem IntSub.time_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    IntSub.time la lb ≤ IntSub.time la' lb' := by
  unfold IntSub.time; gcongr

/-! ### `WordRAM/Bignum/DivMod.lean` -/

/-- `NatDivMod.alloc` is monotone in `nbits`, `la`, `lb`. -/
@[gcongr] theorem NatDivMod.alloc_mono {nbits nbits' la la' lb lb' : ℕ} (hnbits : nbits ≤ nbits')
    (hla : la ≤ la') (hlb : lb ≤ lb') :
    NatDivMod.alloc nbits la lb ≤ NatDivMod.alloc nbits' la' lb' := by
  unfold NatDivMod.alloc; gcongr

/-- `NatDivMod.bodyTime` is monotone in `la`, `lb`. -/
@[gcongr] theorem NatDivMod.bodyTime_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    NatDivMod.bodyTime la lb ≤ NatDivMod.bodyTime la' lb' := by
  unfold NatDivMod.bodyTime; gcongr

/-- `NatDivMod.roundAlloc` is monotone in `la`, `lb`. -/
@[gcongr] theorem NatDivMod.roundAlloc_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    NatDivMod.roundAlloc la lb ≤ NatDivMod.roundAlloc la' lb' := by
  unfold NatDivMod.roundAlloc; gcongr

/-- `NatDivMod.time` is monotone in `nbits`, `la`, `lb`. -/
@[gcongr] theorem NatDivMod.time_mono {nbits nbits' la la' lb lb' : ℕ} (hnbits : nbits ≤ nbits')
    (hla : la ≤ la') (hlb : lb ≤ lb') :
    NatDivMod.time nbits la lb ≤ NatDivMod.time nbits' la' lb' := by
  unfold NatDivMod.time; gcongr

/-! ### `WordRAM/Bignum/Gcd.lean` -/

/-- `NatGcd.alloc` is monotone in `n`, `d`. -/
@[gcongr] theorem NatGcd.alloc_mono {n n' d d' : ℕ} (hn : n ≤ n') (hd : d ≤ d') :
    NatGcd.alloc n d ≤ NatGcd.alloc n' d' := by
  unfold NatGcd.alloc; gcongr

/-- `NatGcd.bodyTime` is monotone in `d`. -/
@[gcongr] theorem NatGcd.bodyTime_mono {d d' : ℕ} (hd : d ≤ d') :
    NatGcd.bodyTime d ≤ NatGcd.bodyTime d' := by
  unfold NatGcd.bodyTime; gcongr

/-- `NatGcd.cells` is monotone in `d`. -/
@[gcongr] theorem NatGcd.cells_mono {d d' : ℕ} (hd : d ≤ d') :
    NatGcd.cells d ≤ NatGcd.cells d' := by
  unfold NatGcd.cells; gcongr

/-- `NatGcd.time` is monotone in `n`, `d`. -/
@[gcongr] theorem NatGcd.time_mono {n n' d d' : ℕ} (hn : n ≤ n') (hd : d ≤ d') :
    NatGcd.time n d ≤ NatGcd.time n' d' := by
  unfold NatGcd.time; gcongr

/-! ### `WordRAM/Bignum/IntDiv.lean` -/

/-- `IntDiv.alloc` is monotone in `nbits`, `la`, `lb`. -/
@[gcongr] theorem IntDiv.alloc_mono {nbits nbits' la la' lb lb' : ℕ} (hnbits : nbits ≤ nbits')
    (hla : la ≤ la') (hlb : lb ≤ lb') :
    IntDiv.alloc nbits la lb ≤ IntDiv.alloc nbits' la' lb' := by
  unfold IntDiv.alloc; gcongr

/-- `IntDiv.tailAlloc` is monotone in `lb`, `lq`. -/
@[gcongr] theorem IntDiv.tailAlloc_mono {lb lb' lq lq' : ℕ} (hlb : lb ≤ lb') (hlq : lq ≤ lq') :
    IntDiv.tailAlloc lb lq ≤ IntDiv.tailAlloc lb' lq' := by
  unfold IntDiv.tailAlloc; gcongr

/-- `IntDiv.tailTime` is monotone in `lb`, `lq`. -/
@[gcongr] theorem IntDiv.tailTime_mono {lb lb' lq lq' : ℕ} (hlb : lb ≤ lb') (hlq : lq ≤ lq') :
    IntDiv.tailTime lb lq ≤ IntDiv.tailTime lb' lq' := by
  unfold IntDiv.tailTime; gcongr

/-- `IntDiv.time` is monotone in `nbits`, `la`, `lb`. -/
@[gcongr] theorem IntDiv.time_mono {nbits nbits' la la' lb lb' : ℕ} (hnbits : nbits ≤ nbits')
    (hla : la ≤ la') (hlb : lb ≤ lb') :
    IntDiv.time nbits la lb ≤ IntDiv.time nbits' la' lb' := by
  unfold IntDiv.time; gcongr

/-! ### `WordRAM/Bignum/Rat.lean` -/

/-- `RatAdd.alloc` is monotone in `n`, `l`. -/
@[gcongr] theorem RatAdd.alloc_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatAdd.alloc n l ≤ RatAdd.alloc n' l' := by
  unfold RatAdd.alloc; gcongr

/-- `RatAdd.time` is monotone in `n`, `l`. -/
@[gcongr] theorem RatAdd.time_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatAdd.time n l ≤ RatAdd.time n' l' := by
  unfold RatAdd.time; gcongr

/-- `RatCmp.alloc` is monotone in `l`. -/
@[gcongr] theorem RatCmp.alloc_mono {l l' : ℕ} (hl : l ≤ l') :
    RatCmp.alloc l ≤ RatCmp.alloc l' := by
  unfold RatCmp.alloc; gcongr

/-- `RatCmp.time` is monotone in `l`. -/
@[gcongr] theorem RatCmp.time_mono {l l' : ℕ} (hl : l ≤ l') :
    RatCmp.time l ≤ RatCmp.time l' := by
  unfold RatCmp.time; gcongr

/-- `RatDiv.alloc` is monotone in `n`, `l`. -/
@[gcongr] theorem RatDiv.alloc_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatDiv.alloc n l ≤ RatDiv.alloc n' l' := by
  unfold RatDiv.alloc; gcongr

/-- `RatDiv.time` is monotone in `n`, `l`. -/
@[gcongr] theorem RatDiv.time_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatDiv.time n l ≤ RatDiv.time n' l' := by
  unfold RatDiv.time; gcongr

attribute [gcongr] RatMake.alloc_mono

attribute [gcongr] RatMake.time_mono

/-- `RatMul.alloc` is monotone in `n`, `l`. -/
@[gcongr] theorem RatMul.alloc_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatMul.alloc n l ≤ RatMul.alloc n' l' := by
  unfold RatMul.alloc; gcongr

/-- `RatMul.time` is monotone in `n`, `l`. -/
@[gcongr] theorem RatMul.time_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatMul.time n l ≤ RatMul.time n' l' := by
  unfold RatMul.time; gcongr

/-- `RatNeg.alloc` is monotone in `l`. -/
@[gcongr] theorem RatNeg.alloc_mono {l l' : ℕ} (hl : l ≤ l') :
    RatNeg.alloc l ≤ RatNeg.alloc l' := by
  unfold RatNeg.alloc; gcongr

/-- `RatNeg.time` is monotone in `l`. -/
@[gcongr] theorem RatNeg.time_mono {l l' : ℕ} (hl : l ≤ l') :
    RatNeg.time l ≤ RatNeg.time l' := by
  unfold RatNeg.time; gcongr

/-- `RatOfInt.alloc` is monotone in `l`. -/
@[gcongr] theorem RatOfInt.alloc_mono {l l' : ℕ} (hl : l ≤ l') :
    RatOfInt.alloc l ≤ RatOfInt.alloc l' := by
  unfold RatOfInt.alloc; gcongr

/-- `RatOfInt.time` is monotone in `l`. -/
@[gcongr] theorem RatOfInt.time_mono {l l' : ℕ} (hl : l ≤ l') :
    RatOfInt.time l ≤ RatOfInt.time l' := by
  unfold RatOfInt.time; gcongr

/-- `RatSub.alloc` is monotone in `n`, `l`. -/
@[gcongr] theorem RatSub.alloc_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatSub.alloc n l ≤ RatSub.alloc n' l' := by
  unfold RatSub.alloc; gcongr

/-- `RatSub.time` is monotone in `n`, `l`. -/
@[gcongr] theorem RatSub.time_mono {n n' l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') :
    RatSub.time n l ≤ RatSub.time n' l' := by
  unfold RatSub.time; gcongr

/-! ### `WordRAM/Bignum/Bits.lean` -/

/-- `Append.alloc` is monotone in `lu`, `lv`. -/
@[gcongr] theorem Append.alloc_mono {lu lu' lv lv' : ℕ} (hlu : lu ≤ lu') (hlv : lv ≤ lv') :
    Append.alloc lu lv ≤ Append.alloc lu' lv' := by
  unfold Append.alloc; gcongr

/-- `Append.time` is monotone in `lu`, `lv`. -/
@[gcongr] theorem Append.time_mono {lu lu' lv lv' : ℕ} (hlu : lu ≤ lu') (hlv : lv ≤ lv') :
    Append.time lu lv ≤ Append.time lu' lv' := by
  unfold Append.time; gcongr

/-- `Frame.alloc` is monotone in `lv`. -/
@[gcongr] theorem Frame.alloc_mono {lv lv' : ℕ} (hlv : lv ≤ lv') :
    Frame.alloc lv ≤ Frame.alloc lv' := by
  unfold Frame.alloc; gcongr

/-- `Frame.time` is monotone in `lv`. -/
@[gcongr] theorem Frame.time_mono {lv lv' : ℕ} (hlv : lv ≤ lv') :
    Frame.time lv ≤ Frame.time lv' := by
  unfold Frame.time; gcongr

/-- `ReadFramedNat.alloc` is monotone in `lb`. -/
@[gcongr] theorem ReadFramedNat.alloc_mono {lb lb' : ℕ} (hlb : lb ≤ lb') :
    ReadFramedNat.alloc lb ≤ ReadFramedNat.alloc lb' := by
  unfold ReadFramedNat.alloc; gcongr

/-- `ReadFramedNat.time` is monotone in `lb`. -/
@[gcongr] theorem ReadFramedNat.time_mono {lb lb' : ℕ} (hlb : lb ≤ lb') :
    ReadFramedNat.time lb ≤ ReadFramedNat.time lb' := by
  unfold ReadFramedNat.time; gcongr

/-- `ReadInt.alloc` is monotone in `lz`. -/
@[gcongr] theorem ReadInt.alloc_mono {lz lz' : ℕ} (hlz : lz ≤ lz') :
    ReadInt.alloc lz ≤ ReadInt.alloc lz' := by
  unfold ReadInt.alloc; gcongr

/-- `ReadInt.time` is monotone in `lz`. -/
@[gcongr] theorem ReadInt.time_mono {lz lz' : ℕ} (hlz : lz ≤ lz') :
    ReadInt.time lz ≤ ReadInt.time lz' := by
  unfold ReadInt.time; gcongr

/-- `ReadNat.alloc` is monotone in `lb`. -/
@[gcongr] theorem ReadNat.alloc_mono {lb lb' : ℕ} (hlb : lb ≤ lb') :
    ReadNat.alloc lb ≤ ReadNat.alloc lb' := by
  unfold ReadNat.alloc; gcongr

/-- `ReadNat.time` is monotone in `lb`. -/
@[gcongr] theorem ReadNat.time_mono {lb lb' : ℕ} (hlb : lb ≤ lb') :
    ReadNat.time lb ≤ ReadNat.time lb' := by
  unfold ReadNat.time; gcongr

/-- `ReadRat.alloc` is monotone in `lq`. -/
@[gcongr] theorem ReadRat.alloc_mono {lq lq' : ℕ} (hlq : lq ≤ lq') :
    ReadRat.alloc lq ≤ ReadRat.alloc lq' := by
  unfold ReadRat.alloc; gcongr

/-- `ReadRat.time` is monotone in `lq`. -/
@[gcongr] theorem ReadRat.time_mono {lq lq' : ℕ} (hlq : lq ≤ lq') :
    ReadRat.time lq ≤ ReadRat.time lq' := by
  unfold ReadRat.time; gcongr

/-- `Unframe.alloc` is monotone in `lv`. -/
@[gcongr] theorem Unframe.alloc_mono {lv lv' : ℕ} (hlv : lv ≤ lv') :
    Unframe.alloc lv ≤ Unframe.alloc lv' := by
  unfold Unframe.alloc; gcongr

/-- `Unframe.time` is monotone in `lv`. -/
@[gcongr] theorem Unframe.time_mono {lv lv' : ℕ} (hlv : lv ≤ lv') :
    Unframe.time lv ≤ Unframe.time lv' := by
  unfold Unframe.time; gcongr

/-- `WriteInt.alloc` is monotone in `lz`. -/
@[gcongr] theorem WriteInt.alloc_mono {lz lz' : ℕ} (hlz : lz ≤ lz') :
    WriteInt.alloc lz ≤ WriteInt.alloc lz' := by
  unfold WriteInt.alloc; gcongr

/-- `WriteInt.time` is monotone in `lz`. -/
@[gcongr] theorem WriteInt.time_mono {lz lz' : ℕ} (hlz : lz ≤ lz') :
    WriteInt.time lz ≤ WriteInt.time lz' := by
  unfold WriteInt.time; gcongr

/-- `WriteNat.alloc` is monotone in `lb`. -/
@[gcongr] theorem WriteNat.alloc_mono {lb lb' : ℕ} (hlb : lb ≤ lb') :
    WriteNat.alloc lb ≤ WriteNat.alloc lb' := by
  unfold WriteNat.alloc; gcongr

/-- `WriteNat.time` is monotone in `lb`. -/
@[gcongr] theorem WriteNat.time_mono {lb lb' : ℕ} (hlb : lb ≤ lb') :
    WriteNat.time lb ≤ WriteNat.time lb' := by
  unfold WriteNat.time; gcongr

/-! ### `WordRAM/LinAlg/Bareiss.lean` -/

/-- `BareissEntry.alloc` is monotone in `K`. -/
@[gcongr] theorem BareissEntry.alloc_mono {K K' : ℕ} (hK : K ≤ K') :
    BareissEntry.alloc K ≤ BareissEntry.alloc K' := by
  unfold BareissEntry.alloc; gcongr

/-- `BareissStepW.alloc` is monotone in `m`, `n`, `K`. -/
@[gcongr] theorem BareissStepW.alloc_mono {m m' n n' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hK : K ≤ K') :
    BareissStepW.alloc m n K ≤ BareissStepW.alloc m' n' K' := by
  unfold BareissStepW.alloc; gcongr

/-- `BareissElimColsW.alloc` is monotone in `m`, `n`, `colLimit`, `K`. -/
@[gcongr] theorem BareissElimColsW.alloc_mono {m m' n n' colLimit colLimit' K K' : ℕ} (hm : m ≤ m')
    (hn : n ≤ n') (hcolLimit : colLimit ≤ colLimit') (hK : K ≤ K') :
    BareissElimColsW.alloc m n colLimit K ≤ BareissElimColsW.alloc m' n' colLimit' K' := by
  unfold BareissElimColsW.alloc; gcongr

/-- `BareissEntry.time` is monotone in `K`. -/
@[gcongr] theorem BareissEntry.time_mono {K K' : ℕ} (hK : K ≤ K') :
    BareissEntry.time K ≤ BareissEntry.time K' := by
  unfold BareissEntry.time; gcongr

/-- `BareissStepW.time` is monotone in `m`, `n`, `K`. -/
@[gcongr] theorem BareissStepW.time_mono {m m' n n' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hK : K ≤ K') :
    BareissStepW.time m n K ≤ BareissStepW.time m' n' K' := by
  unfold BareissStepW.time; gcongr

/-- `BareissElimColsW.time` is monotone in `m`, `n`, `colLimit`, `K`. -/
@[gcongr] theorem BareissElimColsW.time_mono {m m' n n' colLimit colLimit' K K' : ℕ} (hm : m ≤ m')
    (hn : n ≤ n') (hcolLimit : colLimit ≤ colLimit') (hK : K ≤ K') :
    BareissElimColsW.time m n colLimit K ≤ BareissElimColsW.time m' n' colLimit' K' := by
  unfold BareissElimColsW.time; gcongr

/-! ### `WordRAM/LinAlg/RatSolve.lean` -/

/-- `AugmentW.alloc` is monotone in `m`, `n`. -/
@[gcongr] theorem AugmentW.alloc_mono {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    AugmentW.alloc m n ≤ AugmentW.alloc m' n' := by
  unfold AugmentW.alloc; gcongr

/-- `AugmentW.time` is monotone in `m`, `n`. -/
@[gcongr] theorem AugmentW.time_mono {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    AugmentW.time m n ≤ AugmentW.time m' n' := by
  unfold AugmentW.time; gcongr

/-- `ClearDenomsW.prodAlloc` is monotone in `L`. -/
@[gcongr] theorem ClearDenomsW.prodAlloc_mono {L L' : ℕ} (hL : L ≤ L') :
    ClearDenomsW.prodAlloc L ≤ ClearDenomsW.prodAlloc L' := by
  unfold ClearDenomsW.prodAlloc; gcongr

/-- `ClearDenomsW.entryAlloc` is monotone in `L`. -/
@[gcongr] theorem ClearDenomsW.entryAlloc_mono {L L' : ℕ} (hL : L ≤ L') :
    ClearDenomsW.entryAlloc L ≤ ClearDenomsW.entryAlloc L' := by
  unfold ClearDenomsW.entryAlloc; gcongr

/-- `ClearDenomsW.rowAlloc` is monotone in `n`, `L`. -/
@[gcongr] theorem ClearDenomsW.rowAlloc_mono {n n' L L' : ℕ} (hn : n ≤ n') (hL : L ≤ L') :
    ClearDenomsW.rowAlloc n L ≤ ClearDenomsW.rowAlloc n' L' := by
  unfold ClearDenomsW.rowAlloc; gcongr

/-- `ClearDenomsW.size` is monotone in `n`, `b`. -/
@[gcongr] theorem ClearDenomsW.size_mono {n n' b b' : ℕ} (hn : n ≤ n') (hb : b ≤ b') :
    ClearDenomsW.size n b ≤ ClearDenomsW.size n' b' := by
  unfold ClearDenomsW.size; gcongr

/-- `ClearDenomsW.alloc` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem ClearDenomsW.alloc_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hb : b ≤ b') :
    ClearDenomsW.alloc m n b ≤ ClearDenomsW.alloc m' n' b' := by
  unfold ClearDenomsW.alloc; gcongr

/-- `ClearDenomsW.entryTime` is monotone in `L`. -/
@[gcongr] theorem ClearDenomsW.entryTime_mono {L L' : ℕ} (hL : L ≤ L') :
    ClearDenomsW.entryTime L ≤ ClearDenomsW.entryTime L' := by
  unfold ClearDenomsW.entryTime; gcongr

/-- `ClearDenomsW.prodTime` is monotone in `L`. -/
@[gcongr] theorem ClearDenomsW.prodTime_mono {L L' : ℕ} (hL : L ≤ L') :
    ClearDenomsW.prodTime L ≤ ClearDenomsW.prodTime L' := by
  unfold ClearDenomsW.prodTime; gcongr

/-- `ClearDenomsW.time` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem ClearDenomsW.time_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hb : b ≤ b') :
    ClearDenomsW.time m n b ≤ ClearDenomsW.time m' n' b' := by
  unfold ClearDenomsW.time; gcongr

/-- `RatSolveTail.colAlloc` is monotone in `K`. -/
@[gcongr] theorem RatSolveTail.colAlloc_mono {K K' : ℕ} (hK : K ≤ K') :
    RatSolveTail.colAlloc K ≤ RatSolveTail.colAlloc K' := by
  unfold RatSolveTail.colAlloc; gcongr

/-- `RatSolveTail.alloc` is monotone in `n`, `K`. -/
@[gcongr] theorem RatSolveTail.alloc_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    RatSolveTail.alloc n K ≤ RatSolveTail.alloc n' K' := by
  unfold RatSolveTail.alloc; gcongr

/-- `RatSolveTail.pivotTime` is monotone in `K`. -/
@[gcongr] theorem RatSolveTail.pivotTime_mono {K K' : ℕ} (hK : K ≤ K') :
    RatSolveTail.pivotTime K ≤ RatSolveTail.pivotTime K' := by
  unfold RatSolveTail.pivotTime; gcongr

/-- `RatSolveTail.colTime` is monotone in `m`, `K`. -/
@[gcongr] theorem RatSolveTail.colTime_mono {m m' K K' : ℕ} (hm : m ≤ m') (hK : K ≤ K') :
    RatSolveTail.colTime m K ≤ RatSolveTail.colTime m' K' := by
  unfold RatSolveTail.colTime; gcongr

/-- `RatSolveTail.time` is monotone in `m`, `n`, `K`. -/
@[gcongr] theorem RatSolveTail.time_mono {m m' n n' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hK : K ≤ K') :
    RatSolveTail.time m n K ≤ RatSolveTail.time m' n' K' := by
  unfold RatSolveTail.time; gcongr

/-- `RatSolveW.alloc` is monotone in `m`, `n`, `b`, `K`. -/
@[gcongr] theorem RatSolveW.alloc_mono {m m' n n' b b' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hb : b ≤ b') (hK : K ≤ K') :
    RatSolveW.alloc m n b K ≤ RatSolveW.alloc m' n' b' K' := by
  unfold RatSolveW.alloc; gcongr

/-- `RatSolveW.time` is monotone in `m`, `n`, `b`, `K`. -/
@[gcongr] theorem RatSolveW.time_mono {m m' n n' b b' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hb : b ≤ b') (hK : K ≤ K') :
    RatSolveW.time m n b K ≤ RatSolveW.time m' n' b' K' := by
  unfold RatSolveW.time; gcongr

/-! ### `WordRAM/LinAlg/RatVec.lean` -/

/-- `RatDot.bodyAlloc` is monotone in `k`, `β`, `ℓ`. -/
@[gcongr] theorem RatDot.bodyAlloc_mono {k k' β β' ℓ ℓ' : ℕ} (hk : k ≤ k') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    RatDot.bodyAlloc k β ℓ ≤ RatDot.bodyAlloc k' β' ℓ' := by
  unfold RatDot.bodyAlloc; gcongr

/-- `RatDot.alloc` is monotone in `k`, `β`, `ℓ`. -/
@[gcongr] theorem RatDot.alloc_mono {k k' β β' ℓ ℓ' : ℕ} (hk : k ≤ k') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    RatDot.alloc k β ℓ ≤ RatDot.alloc k' β' ℓ' := by
  unfold RatDot.alloc; gcongr

/-- `MatVec.alloc` is monotone in `k`, `l`, `β`, `ℓ`. -/
@[gcongr] theorem MatVec.alloc_mono {k k' l l' β β' ℓ ℓ' : ℕ} (hk : k ≤ k') (hl : l ≤ l')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    MatVec.alloc k l β ℓ ≤ MatVec.alloc k' l' β' ℓ' := by
  unfold MatVec.alloc; gcongr

/-- `Form.bits` is monotone in `n`, `β`. -/
@[gcongr] theorem Form.bits_mono {n n' β β' : ℕ} (hn : n ≤ n') (hβ : β ≤ β') :
    Form.bits n β ≤ Form.bits n' β' := by
  unfold Form.bits; gcongr

/-- `Form.digits` is monotone in `n`, `ℓ`. -/
@[gcongr] theorem Form.digits_mono {n n' ℓ ℓ' : ℕ} (hn : n ≤ n') (hℓ : ℓ ≤ ℓ') :
    Form.digits n ℓ ≤ Form.digits n' ℓ' := by
  unfold Form.digits; gcongr

/-- `Form.alloc` is monotone in `n`, `β`, `ℓ`. -/
@[gcongr] theorem Form.alloc_mono {n n' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    Form.alloc n β ℓ ≤ Form.alloc n' β' ℓ' := by
  unfold Form.alloc; gcongr

/-- `RatDot.bodyTime` is monotone in `k`, `β`, `ℓ`. -/
@[gcongr] theorem RatDot.bodyTime_mono {k k' β β' ℓ ℓ' : ℕ} (hk : k ≤ k') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    RatDot.bodyTime k β ℓ ≤ RatDot.bodyTime k' β' ℓ' := by
  unfold RatDot.bodyTime; gcongr

/-- `RatDot.coreTime` is monotone in `k`, `β`, `ℓ`. -/
@[gcongr] theorem RatDot.coreTime_mono {k k' β β' ℓ ℓ' : ℕ} (hk : k ≤ k') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    RatDot.coreTime k β ℓ ≤ RatDot.coreTime k' β' ℓ' := by
  unfold RatDot.coreTime; gcongr

/-- `MatVec.time` is monotone in `k`, `l`, `β`, `ℓ`. -/
@[gcongr] theorem MatVec.time_mono {k k' l l' β β' ℓ ℓ' : ℕ} (hk : k ≤ k') (hl : l ≤ l')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    MatVec.time k l β ℓ ≤ MatVec.time k' l' β' ℓ' := by
  unfold MatVec.time; gcongr

/-- `RatDot.time` is monotone in `k`, `β`, `ℓ`. -/
@[gcongr] theorem RatDot.time_mono {k k' β β' ℓ ℓ' : ℕ} (hk : k ≤ k') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    RatDot.time k β ℓ ≤ RatDot.time k' β' ℓ' := by
  unfold RatDot.time; gcongr

/-- `Form.time` is monotone in `n`, `β`, `ℓ`. -/
@[gcongr] theorem Form.time_mono {n n' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    Form.time n β ℓ ≤ Form.time n' β' ℓ' := by
  unfold Form.time; gcongr

/-- `LinComb.bodyAlloc` is monotone in `n`, `β`, `ℓ`. -/
@[gcongr] theorem LinComb.bodyAlloc_mono {n n' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    LinComb.bodyAlloc n β ℓ ≤ LinComb.bodyAlloc n' β' ℓ' := by
  unfold LinComb.bodyAlloc; gcongr

/-- `LinComb.alloc` is monotone in `k`, `n`, `β`, `ℓ`. -/
@[gcongr] theorem LinComb.alloc_mono {k k' n n' β β' ℓ ℓ' : ℕ} (hk : k ≤ k') (hn : n ≤ n')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    LinComb.alloc k n β ℓ ≤ LinComb.alloc k' n' β' ℓ' := by
  unfold LinComb.alloc; gcongr

/-- `LinComb.bodyTime` is monotone in `n`, `β`, `ℓ`. -/
@[gcongr] theorem LinComb.bodyTime_mono {n n' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    LinComb.bodyTime n β ℓ ≤ LinComb.bodyTime n' β' ℓ' := by
  unfold LinComb.bodyTime; gcongr

/-- `LinComb.time` is monotone in `k`, `n`, `β`, `ℓ`. -/
@[gcongr] theorem LinComb.time_mono {k k' n n' β β' ℓ ℓ' : ℕ} (hk : k ≤ k') (hn : n ≤ n')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    LinComb.time k n β ℓ ≤ LinComb.time k' n' β' ℓ' := by
  unfold LinComb.time; gcongr

/-! ### `WordRAM/Groups/Perm.lean` -/

/-- `PermEq.time` is monotone in `N`. -/
@[gcongr] theorem PermEq.time_mono {N N' : ℕ} (hN : N ≤ N') :
    PermEq.time N ≤ PermEq.time N' := by
  unfold PermEq.time; gcongr

/-- `PermInv.alloc` is monotone in `N`. -/
@[gcongr] theorem PermInv.alloc_mono {N N' : ℕ} (hN : N ≤ N') :
    PermInv.alloc N ≤ PermInv.alloc N' := by
  unfold PermInv.alloc; gcongr

/-- `PermInv.time` is monotone in `N`. -/
@[gcongr] theorem PermInv.time_mono {N N' : ℕ} (hN : N ≤ N') :
    PermInv.time N ≤ PermInv.time N' := by
  unfold PermInv.time; gcongr

/-- `PermMul.alloc` is monotone in `N`. -/
@[gcongr] theorem PermMul.alloc_mono {N N' : ℕ} (hN : N ≤ N') :
    PermMul.alloc N ≤ PermMul.alloc N' := by
  unfold PermMul.alloc; gcongr

/-- `PermMul.time` is monotone in `N`. -/
@[gcongr] theorem PermMul.time_mono {N N' : ℕ} (hN : N ≤ N') :
    PermMul.time N ≤ PermMul.time N' := by
  unfold PermMul.time; gcongr

/-- `PermOf3W.alloc` is monotone in `dim`. -/
@[gcongr] theorem PermOf3W.alloc_mono {dim dim' : ℕ} (hdim : dim ≤ dim') :
    PermOf3W.alloc dim ≤ PermOf3W.alloc dim' := by
  unfold PermOf3W.alloc; gcongr

/-- `PermOf3W.rowBodyTime` is monotone in `dim`. -/
@[gcongr] theorem PermOf3W.rowBodyTime_mono {dim dim' : ℕ} (hdim : dim ≤ dim') :
    PermOf3W.rowBodyTime dim ≤ PermOf3W.rowBodyTime dim' := by
  unfold PermOf3W.rowBodyTime; gcongr

/-- `PermOf3W.mainBodyTime` is monotone in `dim`. -/
@[gcongr] theorem PermOf3W.mainBodyTime_mono {dim dim' : ℕ} (hdim : dim ≤ dim') :
    PermOf3W.mainBodyTime dim ≤ PermOf3W.mainBodyTime dim' := by
  unfold PermOf3W.mainBodyTime; gcongr

/-- `PermOf3W.resTime` is monotone in `L`. -/
@[gcongr] theorem PermOf3W.resTime_mono {L L' : ℕ} (hL : L ≤ L') :
    PermOf3W.resTime L ≤ PermOf3W.resTime L' := by
  unfold PermOf3W.resTime; gcongr

/-- `PermOf3W.redBodyTime` is monotone in `L`. -/
@[gcongr] theorem PermOf3W.redBodyTime_mono {L L' : ℕ} (hL : L ≤ L') :
    PermOf3W.redBodyTime L ≤ PermOf3W.redBodyTime L' := by
  unfold PermOf3W.redBodyTime; gcongr

/-- `PermOf3W.time` is monotone in `dim`, `L`. -/
@[gcongr] theorem PermOf3W.time_mono {dim dim' L L' : ℕ} (hdim : dim ≤ dim') (hL : L ≤ L') :
    PermOf3W.time dim L ≤ PermOf3W.time dim' L' := by
  unfold PermOf3W.time; gcongr

/-- `PermOne.alloc` is monotone in `N`. -/
@[gcongr] theorem PermOne.alloc_mono {N N' : ℕ} (hN : N ≤ N') :
    PermOne.alloc N ≤ PermOne.alloc N' := by
  unfold PermOne.alloc; gcongr

/-- `PermOne.time` is monotone in `N`. -/
@[gcongr] theorem PermOne.time_mono {N N' : ℕ} (hN : N ≤ N') :
    PermOne.time N ≤ PermOne.time N' := by
  unfold PermOne.time; gcongr

/-- `SLPEvalPerm.alloc` is monotone in `N`, `L`. -/
@[gcongr] theorem SLPEvalPerm.alloc_mono {N N' L L' : ℕ} (hN : N ≤ N') (hL : L ≤ L') :
    SLPEvalPerm.alloc N L ≤ SLPEvalPerm.alloc N' L' := by
  unfold SLPEvalPerm.alloc; gcongr

/-- `SLPEvalPerm.dispatchTime` is monotone in `N`. -/
@[gcongr] theorem SLPEvalPerm.dispatchTime_mono {N N' : ℕ} (hN : N ≤ N') :
    SLPEvalPerm.dispatchTime N ≤ SLPEvalPerm.dispatchTime N' := by
  unfold SLPEvalPerm.dispatchTime; gcongr

/-- `SLPEvalPerm.bodyTime` is monotone in `N`. -/
@[gcongr] theorem SLPEvalPerm.bodyTime_mono {N N' : ℕ} (hN : N ≤ N') :
    SLPEvalPerm.bodyTime N ≤ SLPEvalPerm.bodyTime N' := by
  unfold SLPEvalPerm.bodyTime; gcongr

/-- `SLPEvalPerm.time` is monotone in `N`, `L`. -/
@[gcongr] theorem SLPEvalPerm.time_mono {N N' L L' : ℕ} (hN : N ≤ N') (hL : L ≤ L') :
    SLPEvalPerm.time N L ≤ SLPEvalPerm.time N' L' := by
  unfold SLPEvalPerm.time; gcongr

/-! ### `WordRAM/OracleContracts.lean` -/

/-- `citedExpPolyBound` is monotone in `c`, `k`, `s`. -/
@[gcongr] theorem citedExpPolyBound_mono {c c' k k' s s' : ℕ} (hc : c ≤ c') (hk : k ≤ k')
    (hs : s ≤ s') :
    citedExpPolyBound c k s ≤ citedExpPolyBound c' k' s' := by
  unfold citedExpPolyBound
  rcases Nat.eq_zero_or_pos c' with rfl | hc'
  · obtain rfl : c = 0 := Nat.le_zero.1 hc
    simp
  · gcongr
    exact Nat.mul_pos hc' (Nat.succ_pos _)

/-- `citedPolyBound` is monotone in `c`, `s`. -/
@[gcongr] theorem citedPolyBound_mono {c c' s s' : ℕ} (hc : c ≤ c') (hs : s ≤ s') :
    citedPolyBound c s ≤ citedPolyBound c' s' := by
  unfold citedPolyBound
  rcases Nat.eq_zero_or_pos c' with rfl | hc'
  · obtain rfl : c = 0 := Nat.le_zero.1 hc
    exact le_rfl
  · gcongr
    exact Nat.mul_pos hc' (Nat.succ_pos _)

/-- `citedQuasiPolyBound` is monotone in `c`, `n`. -/
@[gcongr] theorem citedQuasiPolyBound_mono {c c' n n' : ℕ} (hc : c ≤ c') (hn : n ≤ n') :
    citedQuasiPolyBound c n ≤ citedQuasiPolyBound c' n' := by
  unfold citedQuasiPolyBound
  gcongr
  exact Nat.log_pos (by norm_num) (by omega)

/-! ### `WordRAM/IO.lean` -/

/-- `Extend.time` is monotone in `lv`. -/
@[gcongr] theorem Extend.time_mono {lv lv' : ℕ} (hlv : lv ≤ lv') :
    Extend.time lv ≤ Extend.time lv' := by
  unfold Extend.time; gcongr

/-- `ParseInstance.alloc` is monotone in `b`. -/
@[gcongr] theorem ParseInstance.alloc_mono {b b' : ℕ} (hb : b ≤ b') :
    ParseInstance.alloc b ≤ ParseInstance.alloc b' := by
  unfold ParseInstance.alloc; gcongr

/-- `ParseInstance.time` is monotone in `b`. -/
@[gcongr] theorem ParseInstance.time_mono {b b' : ℕ} (hb : b ≤ b') :
    ParseInstance.time b ≤ ParseInstance.time b' := by
  unfold ParseInstance.time; gcongr

/-- `ParseMatrix.alloc` is monotone in `L`. -/
@[gcongr] theorem ParseMatrix.alloc_mono {L L' : ℕ} (hL : L ≤ L') :
    ParseMatrix.alloc L ≤ ParseMatrix.alloc L' := by
  unfold ParseMatrix.alloc; gcongr

/-- `ParseMatrix.entryTime` is monotone in `lq`. -/
@[gcongr] theorem ParseMatrix.entryTime_mono {lq lq' : ℕ} (hlq : lq ≤ lq') :
    ParseMatrix.entryTime lq ≤ ParseMatrix.entryTime lq' := by
  unfold ParseMatrix.entryTime; gcongr

/-- `ParseMatrix.rowTime` is monotone in `lr`. -/
@[gcongr] theorem ParseMatrix.rowTime_mono {lr lr' : ℕ} (hlr : lr ≤ lr') :
    ParseMatrix.rowTime lr ≤ ParseMatrix.rowTime lr' := by
  unfold ParseMatrix.rowTime; gcongr

/-- `ParseMatrix.time` is monotone in `L`. -/
@[gcongr] theorem ParseMatrix.time_mono {L L' : ℕ} (hL : L ≤ L') :
    ParseMatrix.time L ≤ ParseMatrix.time L' := by
  unfold ParseMatrix.time; gcongr

/-- `PrintAnswer.alloc` is monotone in `L`. -/
@[gcongr] theorem PrintAnswer.alloc_mono {L L' : ℕ} (hL : L ≤ L') :
    PrintAnswer.alloc L ≤ PrintAnswer.alloc L' := by
  unfold PrintAnswer.alloc; gcongr

/-- `PrintAnswer.matTime` is monotone in `L`. -/
@[gcongr] theorem PrintAnswer.matTime_mono {L L' : ℕ} (hL : L ≤ L') :
    PrintAnswer.matTime L ≤ PrintAnswer.matTime L' := by
  unfold PrintAnswer.matTime; gcongr

/-- `PrintAnswer.time` is monotone in `L`. -/
@[gcongr] theorem PrintAnswer.time_mono {L L' : ℕ} (hL : L ≤ L') :
    PrintAnswer.time L ≤ PrintAnswer.time L' := by
  unfold PrintAnswer.time; gcongr

/-- `WriteMatrix.alloc` is monotone in `L`. -/
@[gcongr] theorem WriteMatrix.alloc_mono {L L' : ℕ} (hL : L ≤ L') :
    WriteMatrix.alloc L ≤ WriteMatrix.alloc L' := by
  unfold WriteMatrix.alloc; gcongr

/-- `WriteMatrix.entryTime` is monotone in `le`. -/
@[gcongr] theorem WriteMatrix.entryTime_mono {le le' : ℕ} (hle : le ≤ le') :
    WriteMatrix.entryTime le ≤ WriteMatrix.entryTime le' := by
  unfold WriteMatrix.entryTime; gcongr

/-- `WriteMatrix.rowTime` is monotone in `lr`. -/
@[gcongr] theorem WriteMatrix.rowTime_mono {lr lr' : ℕ} (hlr : lr ≤ lr') :
    WriteMatrix.rowTime lr ≤ WriteMatrix.rowTime lr' := by
  unfold WriteMatrix.rowTime; gcongr

/-- `WriteMatrix.time` is monotone in `L`. -/
@[gcongr] theorem WriteMatrix.time_mono {L L' : ℕ} (hL : L ≤ L') :
    WriteMatrix.time L ≤ WriteMatrix.time L' := by
  unfold WriteMatrix.time; gcongr

/-! ### `WordRAM/LinAlg/Proj.lean` -/

/-- `GramTableW.alloc` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem GramTableW.alloc_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    GramTableW.alloc n k β ℓ ≤ GramTableW.alloc n' k' β' ℓ' := by
  unfold GramTableW.alloc; gcongr

/-- `GramTableW.time` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem GramTableW.time_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    GramTableW.time n k β ℓ ≤ GramTableW.time n' k' β' ℓ' := by
  unfold GramTableW.time; gcongr

/-- `Proj.solBits` is monotone in `k`, `b`. -/
@[gcongr] theorem Proj.solBits_mono {k k' b b' : ℕ} (hk : k ≤ k') (hb : b ≤ b') :
    Proj.solBits k b ≤ Proj.solBits k' b' := by
  unfold Proj.solBits; gcongr

/-- `Proj.formBits` is monotone in `n`, `β`. -/
@[gcongr] theorem Proj.formBits_mono {n n' β β' : ℕ} (hn : n ≤ n') (hβ : β ≤ β') :
    Proj.formBits n β ≤ Proj.formBits n' β' := by
  unfold Proj.formBits; gcongr

/-- `Proj.coeffBits` is monotone in `n`, `k`, `β`. -/
@[gcongr] theorem Proj.coeffBits_mono {n n' k k' β β' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') :
    Proj.coeffBits n k β ≤ Proj.coeffBits n' k' β' := by
  unfold Proj.coeffBits; gcongr

/-- `Proj.formDigits` is monotone in `n`, `ℓ`. -/
@[gcongr] theorem Proj.formDigits_mono {n n' ℓ ℓ' : ℕ} (hn : n ≤ n') (hℓ : ℓ ≤ ℓ') :
    Proj.formDigits n ℓ ≤ Proj.formDigits n' ℓ' := by
  unfold Proj.formDigits; gcongr

/-- `Proj.projBits` is monotone in `n`, `k`, `β`. -/
@[gcongr] theorem Proj.projBits_mono {n n' k k' β β' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') :
    Proj.projBits n k β ≤ Proj.projBits n' k' β' := by
  unfold Proj.projBits; gcongr

/-- `Proj.projDigits` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem Proj.projDigits_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    Proj.projDigits n k β ℓ ≤ Proj.projDigits n' k' β' ℓ' := by
  unfold Proj.projDigits; gcongr

/-- `RhsW.alloc` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem RhsW.alloc_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    RhsW.alloc n k β ℓ ≤ RhsW.alloc n' k' β' ℓ' := by
  unfold RhsW.alloc; gcongr

/-- `ZeroVecW.alloc` is monotone in `k`. -/
@[gcongr] theorem ZeroVecW.alloc_mono {k k' : ℕ} (hk : k ≤ k') :
    ZeroVecW.alloc k ≤ ZeroVecW.alloc k' := by
  unfold ZeroVecW.alloc; gcongr

/-- `ProjW.alloc` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ProjW.alloc_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ProjW.alloc n k β ℓ ≤ ProjW.alloc n' k' β' ℓ' := by
  unfold ProjW.alloc; gcongr

/-- `VecSubW.alloc` is monotone in `n`, `β`, `ℓ`. -/
@[gcongr] theorem VecSubW.alloc_mono {n n' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    VecSubW.alloc n β ℓ ≤ VecSubW.alloc n' β' ℓ' := by
  unfold VecSubW.alloc; gcongr

/-- `ProjAwayW.alloc` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ProjAwayW.alloc_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ProjAwayW.alloc n k β ℓ ≤ ProjAwayW.alloc n' k' β' ℓ' := by
  unfold ProjAwayW.alloc; gcongr

/-- `RhsW.time` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem RhsW.time_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    RhsW.time n k β ℓ ≤ RhsW.time n' k' β' ℓ' := by
  unfold RhsW.time; gcongr

/-- `ZeroVecW.time` is monotone in `k`. -/
@[gcongr] theorem ZeroVecW.time_mono {k k' : ℕ} (hk : k ≤ k') :
    ZeroVecW.time k ≤ ZeroVecW.time k' := by
  unfold ZeroVecW.time; gcongr

/-- `ProjW.time` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ProjW.time_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ProjW.time n k β ℓ ≤ ProjW.time n' k' β' ℓ' := by
  unfold ProjW.time; gcongr

/-- `VecSubW.time` is monotone in `n`, `β`, `ℓ`. -/
@[gcongr] theorem VecSubW.time_mono {n n' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    VecSubW.time n β ℓ ≤ VecSubW.time n' β' ℓ' := by
  unfold VecSubW.time; gcongr

/-- `ProjAwayW.time` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ProjAwayW.time_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ProjAwayW.time n k β ℓ ≤ ProjAwayW.time n' k' β' ℓ' := by
  unfold ProjAwayW.time; gcongr

/-- `ProjW.frontAlloc` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ProjW.frontAlloc_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ProjW.frontAlloc n k β ℓ ≤ ProjW.frontAlloc n' k' β' ℓ' := by
  unfold ProjW.frontAlloc; gcongr

/-- `ProjW.frontTime` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ProjW.frontTime_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ProjW.frontTime n k β ℓ ≤ ProjW.frontTime n' k' β' ℓ' := by
  unfold ProjW.frontTime; gcongr

/-! ### `Cost/LDLHeights.lean` -/

/-- `ldlHtBound` is monotone in `r`, `H`. -/
@[gcongr] theorem ldlHtBound_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    ldlHtBound r H ≤ ldlHtBound r' H' := by
  unfold ldlHtBound; gcongr

/-! ### `WordRAM/LinAlg/GramRealize.lean` -/

/-- `PivotRowW.alloc` is monotone in `m`, `β`, `ℓ`. -/
@[gcongr] theorem PivotRowW.alloc_mono' {m m' β β' ℓ ℓ' : ℕ} (hm : m ≤ m') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    PivotRowW.alloc m β ℓ ≤ PivotRowW.alloc m' β' ℓ' := by
  unfold PivotRowW.alloc; gcongr

/-- `SchurW.bodyAlloc` is monotone in `β`, `ℓ`. -/
@[gcongr] theorem SchurW.bodyAlloc_mono {β β' ℓ ℓ' : ℕ} (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    SchurW.bodyAlloc β ℓ ≤ SchurW.bodyAlloc β' ℓ' := by
  unfold SchurW.bodyAlloc; gcongr

/-- `SchurW.alloc` is monotone in `m`, `β`, `ℓ`. -/
@[gcongr] theorem SchurW.alloc_mono' {m m' β β' ℓ ℓ' : ℕ} (hm : m ≤ m') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    SchurW.alloc m β ℓ ≤ SchurW.alloc m' β' ℓ' := by
  unfold SchurW.alloc; gcongr

/-- `LDLW.stageAlloc` is monotone in `r`, `b`. -/
@[gcongr] theorem LDLW.stageAlloc_mono {r r' b b' : ℕ} (hr : r ≤ r') (hb : b ≤ b') :
    LDLW.stageAlloc r b ≤ LDLW.stageAlloc r' b' := by
  unfold LDLW.stageAlloc; gcongr

/-- `LDLW.ldlBits` is monotone in `r`, `H`. -/
@[gcongr] theorem LDLW.ldlBits_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    LDLW.ldlBits r H ≤ LDLW.ldlBits r' H' := by
  unfold LDLW.ldlBits; gcongr

/-- `LDLW.alloc` is monotone in `r`, `H`. -/
@[gcongr] theorem LDLW.alloc_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    LDLW.alloc r H ≤ LDLW.alloc r' H' := by
  unfold LDLW.alloc; gcongr

/-- `PivotRowW.time` is monotone in `m`, `β`, `ℓ`. -/
@[gcongr] theorem PivotRowW.time_mono' {m m' β β' ℓ ℓ' : ℕ} (hm : m ≤ m') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    PivotRowW.time m β ℓ ≤ PivotRowW.time m' β' ℓ' := by
  unfold PivotRowW.time; gcongr

/-- `SchurW.time` is monotone in `m`, `β`, `ℓ`. -/
@[gcongr] theorem SchurW.time_mono' {m m' β β' ℓ ℓ' : ℕ} (hm : m ≤ m') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    SchurW.time m β ℓ ≤ SchurW.time m' β' ℓ' := by
  unfold SchurW.time; gcongr

/-- `LDLW.stageTime` is monotone in `r`, `b`. -/
@[gcongr] theorem LDLW.stageTime_mono {r r' b b' : ℕ} (hr : r ≤ r') (hb : b ≤ b') :
    LDLW.stageTime r b ≤ LDLW.stageTime r' b' := by
  unfold LDLW.stageTime; gcongr

/-- `LDLW.time` is monotone in `r`, `H`. -/
@[gcongr] theorem LDLW.time_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    LDLW.time r H ≤ LDLW.time r' H' := by
  unfold LDLW.time; gcongr

/-! ### `WordRAM/Lattice/ShortestShellSqrt.lean` -/

/-- `ColsW.time` is monotone in `r`, `L`. -/
@[gcongr] theorem ColsW.time_mono {r r' L L' : ℕ} (hr : r ≤ r') (hL : L ≤ L') :
    ColsW.time r L ≤ ColsW.time r' L' := by
  unfold ColsW.time; gcongr

/-- `DenProdW.alloc` is monotone in `k`, `ℓ`. -/
@[gcongr] theorem DenProdW.alloc_mono {k k' ℓ ℓ' : ℕ} (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') :
    DenProdW.alloc k ℓ ≤ DenProdW.alloc k' ℓ' := by
  unfold DenProdW.alloc; gcongr

/-- `DenProdW.time` is monotone in `k`, `ℓ`. -/
@[gcongr] theorem DenProdW.time_mono {k k' ℓ ℓ' : ℕ} (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') :
    DenProdW.time k ℓ ≤ DenProdW.time k' ℓ' := by
  unfold DenProdW.time; gcongr

/-- `SqrtListW.bodyAlloc` is monotone in `b`. -/
@[gcongr] theorem SqrtListW.bodyAlloc_mono {b b' : ℕ} (hb : b ≤ b') :
    SqrtListW.bodyAlloc b ≤ SqrtListW.bodyAlloc b' := by
  unfold SqrtListW.bodyAlloc; gcongr

attribute [gcongr] SqrtListW.alloc_mono

/-- `SqrtListW.bodyTime` is monotone in `b`. -/
@[gcongr] theorem SqrtListW.bodyTime_mono {b b' : ℕ} (hb : b ≤ b') :
    SqrtListW.bodyTime b ≤ SqrtListW.bodyTime b' := by
  unfold SqrtListW.bodyTime; gcongr

attribute [gcongr] SqrtListW.time_mono

/-- `SqrtsW.alloc` is monotone in `r`, `b`. -/
@[gcongr] theorem SqrtsW.alloc_mono {r r' b b' : ℕ} (hr : r ≤ r') (hb : b ≤ b') :
    SqrtsW.alloc r b ≤ SqrtsW.alloc r' b' := by
  unfold SqrtsW.alloc; gcongr

/-- `SqrtsW.time` is monotone in `r`, `b`. -/
@[gcongr] theorem SqrtsW.time_mono {r r' b b' : ℕ} (hr : r ≤ r') (hb : b ≤ b') :
    SqrtsW.time r b ≤ SqrtsW.time r' b' := by
  unfold SqrtsW.time; gcongr

/-! ### `WordRAM/Lattice/ShortestShellRealize.lean` -/

/-- `FillW.bodyAlloc` is monotone in `b`, `c`. -/
@[gcongr] theorem FillW.bodyAlloc_mono {b b' c c' : ℕ} (hb : b ≤ b') (hc : c ≤ c') :
    FillW.bodyAlloc b c ≤ FillW.bodyAlloc b' c' := by
  unfold FillW.bodyAlloc; gcongr

/-- `FillW.alloc` is monotone in `r`, `N`, `b`, `c`. -/
@[gcongr] theorem FillW.alloc_mono {r r' N N' b b' c c' : ℕ} (hr : r ≤ r') (hN : N ≤ N')
    (hb : b ≤ b') (hc : c ≤ c') :
    FillW.alloc r N b c ≤ FillW.alloc r' N' b' c' := by
  unfold FillW.alloc; gcongr

/-- `FillW.bodyTime` is monotone in `b`, `c`. -/
@[gcongr] theorem FillW.bodyTime_mono {b b' c c' : ℕ} (hb : b ≤ b') (hc : c ≤ c') :
    FillW.bodyTime b c ≤ FillW.bodyTime b' c' := by
  unfold FillW.bodyTime; gcongr

/-- `FillW.time` is monotone in `r`, `N`, `b`, `c`. -/
@[gcongr] theorem FillW.time_mono {r r' N N' b b' c c' : ℕ} (hr : r ≤ r') (hN : N ≤ N')
    (hb : b ≤ b') (hc : c ≤ c') :
    FillW.time r N b c ≤ FillW.time r' N' b' c' := by
  unfold FillW.time; gcongr

/-- `GramRealizeW.hB` is monotone in `r`, `H`. -/
@[gcongr] theorem GramRealizeW.hB_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    GramRealizeW.hB r H ≤ GramRealizeW.hB r' H' := by
  unfold GramRealizeW.hB; gcongr

/-- `GramRealizeW.NB` is monotone in `r`, `H`. -/
@[gcongr] theorem GramRealizeW.NB_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    GramRealizeW.NB r H ≤ GramRealizeW.NB r' H' := by
  unfold GramRealizeW.NB; gcongr

/-- `GramRealizeW.frontAlloc` is monotone in `r`, `H`. -/
@[gcongr] theorem GramRealizeW.frontAlloc_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    GramRealizeW.frontAlloc r H ≤ GramRealizeW.frontAlloc r' H' := by
  unfold GramRealizeW.frontAlloc; gcongr

/-- `GramRealizeW.scaleAlloc` is monotone in `r`, `ℓ`. -/
@[gcongr] theorem GramRealizeW.scaleAlloc_mono {r r' ℓ ℓ' : ℕ} (hr : r ≤ r') (hℓ : ℓ ≤ ℓ') :
    GramRealizeW.scaleAlloc r ℓ ≤ GramRealizeW.scaleAlloc r' ℓ' := by
  unfold GramRealizeW.scaleAlloc; gcongr

/-- `GramRealizeW.ℓB` is monotone in `r`, `H`. -/
@[gcongr] theorem GramRealizeW.ℓB_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    GramRealizeW.ℓB r H ≤ GramRealizeW.ℓB r' H' := by
  unfold GramRealizeW.ℓB; gcongr

/-- `GramRealizeW.cB` is monotone in `r`, `H`. -/
@[gcongr] theorem GramRealizeW.cB_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    GramRealizeW.cB r H ≤ GramRealizeW.cB r' H' := by
  unfold GramRealizeW.cB; gcongr

/-- `GramRealizeW.alloc` is monotone in `r`, `H`. -/
@[gcongr] theorem GramRealizeW.alloc_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    GramRealizeW.alloc r H ≤ GramRealizeW.alloc r' H' := by
  unfold GramRealizeW.alloc; gcongr

/-- `GramRealizeW.frontTime` is monotone in `r`, `H`. -/
@[gcongr] theorem GramRealizeW.frontTime_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    GramRealizeW.frontTime r H ≤ GramRealizeW.frontTime r' H' := by
  unfold GramRealizeW.frontTime; gcongr

/-- `GramRealizeW.scaleTime` is monotone in `r`, `ℓ`. -/
@[gcongr] theorem GramRealizeW.scaleTime_mono {r r' ℓ ℓ' : ℕ} (hr : r ≤ r') (hℓ : ℓ ≤ ℓ') :
    GramRealizeW.scaleTime r ℓ ≤ GramRealizeW.scaleTime r' ℓ' := by
  unfold GramRealizeW.scaleTime; gcongr

/-- `GramRealizeW.time` is monotone in `r`, `H`. -/
@[gcongr] theorem GramRealizeW.time_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    GramRealizeW.time r H ≤ GramRealizeW.time r' H' := by
  unfold GramRealizeW.time; gcongr

/-! ### `WordRAM/Lattice/ShortestShellRelevant.lean` -/

/-- `RelLoopW.solK` is monotone in `r`, `b`. -/
@[gcongr] theorem RelLoopW.solK_mono {r r' b b' : ℕ} (hr : r ≤ r') (hb : b ≤ b') :
    RelLoopW.solK r b ≤ RelLoopW.solK r' b' := by
  unfold RelLoopW.solK; gcongr

/-- `RelLoopW.bodyAlloc` is monotone in `r`, `N`, `n`, `β`, `ℓ`, `b`, `β'`, `ℓ'`. -/
@[gcongr] theorem RelLoopW.bodyAlloc_mono {r r₂ N N₂ n n₂ β β₂ ℓ ℓ₂ b b₂ β' β'₂ ℓ' ℓ'₂ : ℕ}
    (hr : r ≤ r₂) (hN : N ≤ N₂) (hn : n ≤ n₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) (hb : b ≤ b₂)
    (hβ' : β' ≤ β'₂) (hℓ' : ℓ' ≤ ℓ'₂) :
    RelLoopW.bodyAlloc r N n β ℓ b β' ℓ' ≤ RelLoopW.bodyAlloc r₂ N₂ n₂ β₂ ℓ₂ b₂ β'₂ ℓ'₂ := by
  unfold RelLoopW.bodyAlloc; gcongr

/-- `RelLoopW.alloc` is monotone in `K`, `r`, `N`, `n`, `β`, `ℓ`, `b`, `β'`, `ℓ'`. -/
@[gcongr] theorem RelLoopW.alloc_mono {K K₂ r r₂ N N₂ n n₂ β β₂ ℓ ℓ₂ b b₂ β' β'₂ ℓ' ℓ'₂ : ℕ}
    (hK : K ≤ K₂) (hr : r ≤ r₂) (hN : N ≤ N₂) (hn : n ≤ n₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂)
    (hb : b ≤ b₂) (hβ' : β' ≤ β'₂) (hℓ' : ℓ' ≤ ℓ'₂) :
    RelLoopW.alloc K r N n β ℓ b β' ℓ' ≤ RelLoopW.alloc K₂ r₂ N₂ n₂ β₂ ℓ₂ b₂ β'₂ ℓ'₂ := by
  unfold RelLoopW.alloc; gcongr

/-- `RelLoopW.bodyTime` is monotone in `r`, `N`, `n`, `β`, `ℓ`, `b`, `β'`, `ℓ'`. -/
@[gcongr] theorem RelLoopW.bodyTime_mono {r r₂ N N₂ n n₂ β β₂ ℓ ℓ₂ b b₂ β' β'₂ ℓ' ℓ'₂ : ℕ}
    (hr : r ≤ r₂) (hN : N ≤ N₂) (hn : n ≤ n₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) (hb : b ≤ b₂)
    (hβ' : β' ≤ β'₂) (hℓ' : ℓ' ≤ ℓ'₂) :
    RelLoopW.bodyTime r N n β ℓ b β' ℓ' ≤ RelLoopW.bodyTime r₂ N₂ n₂ β₂ ℓ₂ b₂ β'₂ ℓ'₂ := by
  unfold RelLoopW.bodyTime; gcongr

/-- `RelLoopW.time` is monotone in `K`, `r`, `N`, `n`, `β`, `ℓ`, `b`, `β'`, `ℓ'`. -/
@[gcongr] theorem RelLoopW.time_mono {K K₂ r r₂ N N₂ n n₂ β β₂ ℓ ℓ₂ b b₂ β' β'₂ ℓ' ℓ'₂ : ℕ}
    (hK : K ≤ K₂) (hr : r ≤ r₂) (hN : N ≤ N₂) (hn : n ≤ n₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂)
    (hb : b ≤ b₂) (hβ' : β' ≤ β'₂) (hℓ' : ℓ' ≤ ℓ'₂) :
    RelLoopW.time K r N n β ℓ b β' ℓ' ≤ RelLoopW.time K₂ r₂ N₂ n₂ β₂ ℓ₂ b₂ β'₂ ℓ'₂ := by
  unfold RelLoopW.time; gcongr

/-- `RelevantW.HQ` is monotone in `n`, `H`. -/
@[gcongr] theorem RelevantW.HQ_mono {n n' H H' : ℕ} (hn : n ≤ n') (hH : H ≤ H') :
    RelevantW.HQ n H ≤ RelevantW.HQ n' H' := by
  unfold RelevantW.HQ; gcongr

/-- `RowGramW.alloc` is monotone in `r`, `N`, `β`, `ℓ`. -/
@[gcongr] theorem RowGramW.alloc_mono {r r' N N' β β' ℓ ℓ' : ℕ} (hr : r ≤ r') (hN : N ≤ N')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    RowGramW.alloc r N β ℓ ≤ RowGramW.alloc r' N' β' ℓ' := by
  unfold RowGramW.alloc; gcongr

/-- `RelevantW.hCB` is monotone in `n`, `H`. -/
@[gcongr] theorem RelevantW.hCB_mono {n n' H H' : ℕ} (hn : n ≤ n') (hH : H ≤ H') :
    RelevantW.hCB n H ≤ RelevantW.hCB n' H' := by
  unfold RelevantW.hCB; gcongr

/-- `RelevantW.hMB` is monotone in `r`, `n`, `H`. -/
@[gcongr] theorem RelevantW.hMB_mono {r r' n n' H H' : ℕ} (hr : r ≤ r') (hn : n ≤ n')
    (hH : H ≤ H') :
    RelevantW.hMB r n H ≤ RelevantW.hMB r' n' H' := by
  unfold RelevantW.hMB; gcongr

/-- `RelevantW.hVB` is monotone in `r`, `n`, `H`. -/
@[gcongr] theorem RelevantW.hVB_mono {r r' n n' H H' : ℕ} (hr : r ≤ r') (hn : n ≤ n')
    (hH : H ≤ H') :
    RelevantW.hVB r n H ≤ RelevantW.hVB r' n' H' := by
  unfold RelevantW.hVB; gcongr

/-- `RelevantW.βV` is monotone in `r`, `n`, `H`. -/
@[gcongr] theorem RelevantW.βV_mono {r r' n n' H H' : ℕ} (hr : r ≤ r') (hn : n ≤ n') (hH : H ≤ H') :
    RelevantW.βV r n H ≤ RelevantW.βV r' n' H' := by
  unfold RelevantW.βV; gcongr

/-- `RelevantW.bSB` is monotone in `r`, `n`, `H`. -/
@[gcongr] theorem RelevantW.bSB_mono {r r' n n' H H' : ℕ} (hr : r ≤ r') (hn : n ≤ n')
    (hH : H ≤ H') :
    RelevantW.bSB r n H ≤ RelevantW.bSB r' n' H' := by
  unfold RelevantW.bSB; gcongr

/-- `RelevantW.βC` is monotone in `n`, `H`. -/
@[gcongr] theorem RelevantW.βC_mono {n n' H H' : ℕ} (hn : n ≤ n') (hH : H ≤ H') :
    RelevantW.βC n H ≤ RelevantW.βC n' H' := by
  unfold RelevantW.βC; gcongr

/-- `RelevantW.polyAlloc` is monotone in `n`, `r`, `N`, `K`, `H`. -/
@[gcongr] theorem RelevantW.polyAlloc_mono' {n n' r r' N N' K K' H H' : ℕ} (hn : n ≤ n')
    (hr : r ≤ r') (hN : N ≤ N') (hK : K ≤ K') (hH : H ≤ H') :
    RelevantW.polyAlloc n r N K H ≤ RelevantW.polyAlloc n' r' N' K' H' := by
  unfold RelevantW.polyAlloc; gcongr

/-- `RelevantW.alloc` is monotone in `H`. -/
@[gcongr] theorem RelevantW.alloc_mono {O : Algorithm.VoronoiOracle} {C : VoronoiCode O} {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Algorithm.Vec n)} {H H' : ℕ} (hH : H ≤ H') :
    RelevantW.alloc C G B H ≤ RelevantW.alloc C G B H' := by
  unfold RelevantW.alloc; gcongr

/-- `RowGramW.time` is monotone in `r`, `N`, `β`, `ℓ`. -/
@[gcongr] theorem RowGramW.time_mono {r r' N N' β β' ℓ ℓ' : ℕ} (hr : r ≤ r') (hN : N ≤ N')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    RowGramW.time r N β ℓ ≤ RowGramW.time r' N' β' ℓ' := by
  unfold RowGramW.time; gcongr

/-- `RelevantW.polyTime` is monotone in `n`, `r`, `N`, `K`, `H`. -/
@[gcongr] theorem RelevantW.polyTime_mono' {n n' r r' N N' K K' H H' : ℕ} (hn : n ≤ n')
    (hr : r ≤ r') (hN : N ≤ N') (hK : K ≤ K') (hH : H ≤ H') :
    RelevantW.polyTime n r N K H ≤ RelevantW.polyTime n' r' N' K' H' := by
  unfold RelevantW.polyTime; gcongr

/-- `RelevantW.time` is monotone in `H`. -/
@[gcongr] theorem RelevantW.time_mono {O : Algorithm.VoronoiOracle} {C : VoronoiCode O} {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Algorithm.Vec n)} {H H' : ℕ} (hH : H ≤ H') :
    RelevantW.time C G B H ≤ RelevantW.time C G B H' := by
  unfold RelevantW.time; gcongr

/-! ### `WordRAM/Lattice/ShortestShell.lean` -/

/-- `NormsW.alloc` is monotone in `K`, `n`, `β`, `ℓ`. -/
@[gcongr] theorem NormsW.alloc_mono {K K' n n' β β' ℓ ℓ' : ℕ} (hK : K ≤ K') (hn : n ≤ n')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    NormsW.alloc K n β ℓ ≤ NormsW.alloc K' n' β' ℓ' := by
  unfold NormsW.alloc; gcongr

/-- `NormsW.time` is monotone in `K`, `n`, `β`, `ℓ`. -/
@[gcongr] theorem NormsW.time_mono {K K' n n' β β' ℓ ℓ' : ℕ} (hK : K ≤ K') (hn : n ≤ n')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    NormsW.time K n β ℓ ≤ NormsW.time K' n' β' ℓ' := by
  unfold NormsW.time; gcongr

/-- `SelectW.alloc` is monotone in `K`, `D`. -/
@[gcongr] theorem SelectW.alloc_mono {K K' D D' : ℕ} (hK : K ≤ K') (hD : D ≤ D') :
    SelectW.alloc K D ≤ SelectW.alloc K' D' := by
  unfold SelectW.alloc; gcongr

/-- `SelectW.innerTime` is monotone in `D`. -/
@[gcongr] theorem SelectW.innerTime_mono {D D' : ℕ} (hD : D ≤ D') :
    SelectW.innerTime D ≤ SelectW.innerTime D' := by
  unfold SelectW.innerTime; gcongr

/-- `SelectW.outerTime` is monotone in `K`, `D`. -/
@[gcongr] theorem SelectW.outerTime_mono {K K' D D' : ℕ} (hK : K ≤ K') (hD : D ≤ D') :
    SelectW.outerTime K D ≤ SelectW.outerTime K' D' := by
  unfold SelectW.outerTime; gcongr

/-- `SelectW.time` is monotone in `K`, `D`. -/
@[gcongr] theorem SelectW.time_mono {K K' D D' : ℕ} (hK : K ≤ K') (hD : D ≤ D') :
    SelectW.time K D ≤ SelectW.time K' D' := by
  unfold SelectW.time; gcongr

/-- `ShortestShellW.βR` is monotone in `r`, `n`, `H`. -/
@[gcongr] theorem ShortestShellW.βR_mono {r r' n n' H H' : ℕ} (hr : r ≤ r') (hn : n ≤ n')
    (hH : H ≤ H') :
    ShortestShellW.βR r n H ≤ ShortestShellW.βR r' n' H' := by
  unfold ShortestShellW.βR; gcongr

/-- `ShortestShellW.alloc` is monotone in `H`. -/
@[gcongr] theorem ShortestShellW.alloc_mono {O : Algorithm.VoronoiOracle} {C : VoronoiCode O}
    {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Algorithm.Vec n)} {H H' : ℕ} (hH : H ≤ H') :
    ShortestShellW.alloc C G B H ≤ ShortestShellW.alloc C G B H' := by
  unfold ShortestShellW.alloc; gcongr

/-- `ShortestShellW.time` is monotone in `H`. -/
@[gcongr] theorem ShortestShellW.time_mono {O : Algorithm.VoronoiOracle} {C : VoronoiCode O} {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Algorithm.Vec n)} {H H' : ℕ} (hH : H ≤ H') :
    ShortestShellW.time C G B H ≤ ShortestShellW.time C G B H' := by
  unfold ShortestShellW.time; gcongr

/-! ### `WordRAM/Lattice/HNF.lean` -/

/-- `HNFRedStep.cellAlloc` is monotone in `K`. -/
@[gcongr] theorem HNFRedStep.cellAlloc_mono {K K' : ℕ} (hK : K ≤ K') :
    HNFRedStep.cellAlloc K ≤ HNFRedStep.cellAlloc K' := by
  unfold HNFRedStep.cellAlloc; gcongr

/-- `HNFRedStep.quotAlloc` is monotone in `K`. -/
@[gcongr] theorem HNFRedStep.quotAlloc_mono {K K' : ℕ} (hK : K ≤ K') :
    HNFRedStep.quotAlloc K ≤ HNFRedStep.quotAlloc K' := by
  unfold HNFRedStep.quotAlloc; gcongr

/-- `HNFRedStep.rowAlloc` is monotone in `n`, `K`. -/
@[gcongr] theorem HNFRedStep.rowAlloc_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    HNFRedStep.rowAlloc n K ≤ HNFRedStep.rowAlloc n' K' := by
  unfold HNFRedStep.rowAlloc; gcongr

/-- `HNFRedStep.alloc` is monotone in `n`, `K`. -/
@[gcongr] theorem HNFRedStep.alloc_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    HNFRedStep.alloc n K ≤ HNFRedStep.alloc n' K' := by
  unfold HNFRedStep.alloc; gcongr

/-- `HNFRedLoop.alloc` is monotone in `n`, `K`. -/
@[gcongr] theorem HNFRedLoop.alloc_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    HNFRedLoop.alloc n K ≤ HNFRedLoop.alloc n' K' := by
  unfold HNFRedLoop.alloc; gcongr

/-- `HNFLift.dotAlloc` is monotone in `L`. -/
@[gcongr] theorem HNFLift.dotAlloc_mono {L L' : ℕ} (hL : L ≤ L') :
    HNFLift.dotAlloc L ≤ HNFLift.dotAlloc L' := by
  unfold HNFLift.dotAlloc; gcongr

/-- `HNFLift.entryAlloc` is monotone in `k`, `L`. -/
@[gcongr] theorem HNFLift.entryAlloc_mono {k k' L L' : ℕ} (hk : k ≤ k') (hL : L ≤ L') :
    HNFLift.entryAlloc k L ≤ HNFLift.entryAlloc k' L' := by
  unfold HNFLift.entryAlloc; gcongr

/-- `HNFLift.alloc` is monotone in `k`, `N`, `L`. -/
@[gcongr] theorem HNFLift.alloc_mono {k k' N N' L L' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hL : L ≤ L') :
    HNFLift.alloc k N L ≤ HNFLift.alloc k' N' L' := by
  unfold HNFLift.alloc; gcongr

/-- `HNFLift.sizeL` is monotone in `k`, `H`, `S`. -/
@[gcongr] theorem HNFLift.sizeL_mono {k k' H H' S S' : ℕ} (hk : k ≤ k') (hH : H ≤ H')
    (hS : S ≤ S') :
    HNFLift.sizeL k H S ≤ HNFLift.sizeL k' H' S' := by
  unfold HNFLift.sizeL; gcongr

/-- `HNFBack.alloc` is monotone in `k`, `N`, `R`, `S`. -/
@[gcongr] theorem HNFBack.alloc_mono {k k' N N' R R' S S' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hR : R ≤ R') (hS : S ≤ S') :
    HNFBack.alloc k N R S ≤ HNFBack.alloc k' N' R' S' := by
  unfold HNFBack.alloc; gcongr

/-- `HNFGather.time` is monotone in `n`. -/
@[gcongr] theorem HNFGather.time_mono {n n' : ℕ} (hn : n ≤ n') :
    HNFGather.time n ≤ HNFGather.time n' := by
  unfold HNFGather.time; gcongr

/-- `HNFRedStep.cellTime` is monotone in `K`. -/
@[gcongr] theorem HNFRedStep.cellTime_mono {K K' : ℕ} (hK : K ≤ K') :
    HNFRedStep.cellTime K ≤ HNFRedStep.cellTime K' := by
  unfold HNFRedStep.cellTime; gcongr

/-- `HNFRedStep.quotTime` is monotone in `K`. -/
@[gcongr] theorem HNFRedStep.quotTime_mono {K K' : ℕ} (hK : K ≤ K') :
    HNFRedStep.quotTime K ≤ HNFRedStep.quotTime K' := by
  unfold HNFRedStep.quotTime; gcongr

/-- `HNFRedStep.rowTime` is monotone in `n`, `K`. -/
@[gcongr] theorem HNFRedStep.rowTime_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    HNFRedStep.rowTime n K ≤ HNFRedStep.rowTime n' K' := by
  unfold HNFRedStep.rowTime; gcongr

/-- `HNFRedStep.time` is monotone in `n`, `K`. -/
@[gcongr] theorem HNFRedStep.time_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    HNFRedStep.time n K ≤ HNFRedStep.time n' K' := by
  unfold HNFRedStep.time; gcongr

/-- `HNFRedLoop.time` is monotone in `n`, `K`. -/
@[gcongr] theorem HNFRedLoop.time_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    HNFRedLoop.time n K ≤ HNFRedLoop.time n' K' := by
  unfold HNFRedLoop.time; gcongr

/-- `HNFLift.dotTime` is monotone in `L`. -/
@[gcongr] theorem HNFLift.dotTime_mono {L L' : ℕ} (hL : L ≤ L') :
    HNFLift.dotTime L ≤ HNFLift.dotTime L' := by
  unfold HNFLift.dotTime; gcongr

/-- `HNFLift.entryTime` is monotone in `k`, `L`. -/
@[gcongr] theorem HNFLift.entryTime_mono {k k' L L' : ℕ} (hk : k ≤ k') (hL : L ≤ L') :
    HNFLift.entryTime k L ≤ HNFLift.entryTime k' L' := by
  unfold HNFLift.entryTime; gcongr

/-- `HNFLift.rowTime` is monotone in `k`, `N`, `L`. -/
@[gcongr] theorem HNFLift.rowTime_mono {k k' N N' L L' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hL : L ≤ L') :
    HNFLift.rowTime k N L ≤ HNFLift.rowTime k' N' L' := by
  unfold HNFLift.rowTime; gcongr

/-- `HNFLift.time` is monotone in `k`, `N`, `L`. -/
@[gcongr] theorem HNFLift.time_mono {k k' N N' L L' : ℕ} (hk : k ≤ k') (hN : N ≤ N') (hL : L ≤ L') :
    HNFLift.time k N L ≤ HNFLift.time k' N' L' := by
  unfold HNFLift.time; gcongr

/-- `HNFBack.time` is monotone in `k`, `N`, `R`, `S`. -/
@[gcongr] theorem HNFBack.time_mono {k k' N N' R R' S S' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hR : R ≤ R') (hS : S ≤ S') :
    HNFBack.time k N R S ≤ HNFBack.time k' N' R' S' := by
  unfold HNFBack.time; gcongr

/-- `HNFFront.alloc` is monotone in `k`, `N`, `K`. -/
@[gcongr] theorem HNFFront.alloc_mono {k k' N N' K K' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hK : K ≤ K') :
    HNFFront.alloc k N K ≤ HNFFront.alloc k' N' K' := by
  unfold HNFFront.alloc; gcongr

/-- `HNFFront.scanTime` is monotone in `N`. -/
@[gcongr] theorem HNFFront.scanTime_mono {N N' : ℕ} (hN : N ≤ N') :
    HNFFront.scanTime N ≤ HNFFront.scanTime N' := by
  unfold HNFFront.scanTime; gcongr

/-- `HNFFront.time` is monotone in `k`, `N`, `K`. -/
@[gcongr] theorem HNFFront.time_mono {k k' N N' K K' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hK : K ≤ K') :
    HNFFront.time k N K ≤ HNFFront.time k' N' K' := by
  unfold HNFFront.time; gcongr

/-- `HNFW.elimBound` is monotone in `k`, `N`, `s`. -/
@[gcongr] theorem HNFW.elimBound_mono {k k' N N' s s' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hs : s ≤ s') :
    HNFW.elimBound k N s ≤ HNFW.elimBound k' N' s' := by
  unfold HNFW.elimBound; gcongr

/-- `HNFW.elimBits` is monotone in `k`, `N`, `s`. -/
@[gcongr] theorem HNFW.elimBits_mono {k k' N N' s s' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hs : s ≤ s') :
    HNFW.elimBits k N s ≤ HNFW.elimBits k' N' s' := by
  unfold HNFW.elimBits; gcongr

/-- `HNFW.stageBound` is monotone in `k`, `s`. -/
@[gcongr] theorem HNFW.stageBound_mono {k k' s s' : ℕ} (hk : k ≤ k') (hs : s ≤ s') :
    HNFW.stageBound k s ≤ HNFW.stageBound k' s' := by
  have e : ∀ k s : ℕ, HNFW.stageBound k s = k * (k * Nat.factorial k *
      (Nat.factorial k * (2 ^ s) ^ k) ^ k) * (Nat.factorial k * (2 ^ s) ^ k) := by
    intro k s
    unfold HNFW.stageBound Algorithm.hnfRedBound
    rw [← Int.toNat_natCast (k * (k * Nat.factorial k * (Nat.factorial k * (2 ^ s) ^ k) ^ k) *
      (Nat.factorial k * (2 ^ s) ^ k))]
    push_cast
    rfl
  rw [e, e]
  have h1 : 1 ≤ Nat.factorial k' * (2 ^ s') ^ k' :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.two_pow_pos _))
  have h2 : 1 ≤ 2 ^ s' := Nat.one_le_two_pow
  gcongr

/-- `HNFW.polyAlloc` is monotone in `k`, `N`, `s`. -/
@[gcongr] theorem HNFW.polyAlloc_mono {k k' N N' s s' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hs : s ≤ s') :
    HNFW.polyAlloc k N s ≤ HNFW.polyAlloc k' N' s' := by
  unfold HNFW.polyAlloc; gcongr

/-- `HNFW.polyTime` is monotone in `k`, `N`, `s`. -/
@[gcongr] theorem HNFW.polyTime_mono {k k' N N' s s' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hs : s ≤ s') :
    HNFW.polyTime k N s ≤ HNFW.polyTime k' N' s' := by
  unfold HNFW.polyTime; gcongr

/-! ### `WordRAM/Lattice/SpanBasis.lean` -/

/-- `HNFAug.cellAlloc` is monotone in `L`. -/
@[gcongr] theorem HNFAug.cellAlloc_mono {L L' : ℕ} (hL : L ≤ L') :
    HNFAug.cellAlloc L ≤ HNFAug.cellAlloc L' := by
  unfold HNFAug.cellAlloc; gcongr

/-- `HNFAug.sizeL` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem HNFAug.sizeL_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    HNFAug.sizeL m n b ≤ HNFAug.sizeL m' n' b' := by
  unfold HNFAug.sizeL; gcongr

/-- `HNFAug.alloc` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem HNFAug.alloc_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    HNFAug.alloc m n b ≤ HNFAug.alloc m' n' b' := by
  unfold HNFAug.alloc; gcongr

/-- `HNFAug.cellTime` is monotone in `L`. -/
@[gcongr] theorem HNFAug.cellTime_mono {L L' : ℕ} (hL : L ≤ L') :
    HNFAug.cellTime L ≤ HNFAug.cellTime L' := by
  unfold HNFAug.cellTime; gcongr

/-- `HNFAug.time` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem HNFAug.time_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    HNFAug.time m n b ≤ HNFAug.time m' n' b' := by
  unfold HNFAug.time; gcongr

/-- `HNFDen.cellAlloc` is monotone in `L`. -/
@[gcongr] theorem HNFDen.cellAlloc_mono {L L' : ℕ} (hL : L ≤ L') :
    HNFDen.cellAlloc L ≤ HNFDen.cellAlloc L' := by
  unfold HNFDen.cellAlloc; gcongr

/-- `HNFDen.sizeL` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem HNFDen.sizeL_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    HNFDen.sizeL m n b ≤ HNFDen.sizeL m' n' b' := by
  unfold HNFDen.sizeL; gcongr

/-- `HNFDen.alloc` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem HNFDen.alloc_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    HNFDen.alloc m n b ≤ HNFDen.alloc m' n' b' := by
  unfold HNFDen.alloc; gcongr

/-- `HNFDen.cellTime` is monotone in `L`. -/
@[gcongr] theorem HNFDen.cellTime_mono {L L' : ℕ} (hL : L ≤ L') :
    HNFDen.cellTime L ≤ HNFDen.cellTime L' := by
  unfold HNFDen.cellTime; gcongr

/-- `HNFDen.time` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem HNFDen.time_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    HNFDen.time m n b ≤ HNFDen.time m' n' b' := by
  unfold HNFDen.time; gcongr

/-- `HNFOut.entryAlloc` is monotone in `L`. -/
@[gcongr] theorem HNFOut.entryAlloc_mono {L L' : ℕ} (hL : L ≤ L') :
    HNFOut.entryAlloc L ≤ HNFOut.entryAlloc L' := by
  unfold HNFOut.entryAlloc; gcongr

/-- `HNFOut.sizeL` is monotone in `Z`. -/
@[gcongr] theorem HNFOut.sizeL_mono {Z Z' : ℕ} (hZ : Z ≤ Z') :
    HNFOut.sizeL Z ≤ HNFOut.sizeL Z' := by
  unfold HNFOut.sizeL; gcongr

/-- `HNFOut.alloc` is monotone in `m`, `n`, `Z`. -/
@[gcongr] theorem HNFOut.alloc_mono {m m' n n' Z Z' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hZ : Z ≤ Z') :
    HNFOut.alloc m n Z ≤ HNFOut.alloc m' n' Z' := by
  unfold HNFOut.alloc; gcongr

/-- `HNFOut.entryTime` is monotone in `L`. -/
@[gcongr] theorem HNFOut.entryTime_mono {L L' : ℕ} (hL : L ≤ L') :
    HNFOut.entryTime L ≤ HNFOut.entryTime L' := by
  unfold HNFOut.entryTime; gcongr

/-- `HNFOut.time` is monotone in `m`, `n`, `Z`. -/
@[gcongr] theorem HNFOut.time_mono {m m' n n' Z Z' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hZ : Z ≤ Z') :
    HNFOut.time m n Z ≤ HNFOut.time m' n' Z' := by
  unfold HNFOut.time; gcongr

/-- `HNFPre.alloc` is monotone in `m`, `n`. -/
@[gcongr] theorem HNFPre.alloc_mono {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    HNFPre.alloc m n ≤ HNFPre.alloc m' n' := by
  unfold HNFPre.alloc; gcongr

/-- `HNFPre.time` is monotone in `m`, `n`. -/
@[gcongr] theorem HNFPre.time_mono {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    HNFPre.time m n ≤ HNFPre.time m' n' := by
  unfold HNFPre.time; gcongr

/-- `IntRowsW.alloc` is monotone in `m`, `n`, `S`. -/
@[gcongr] theorem IntRowsW.alloc_mono {m m' n n' S S' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hS : S ≤ S') :
    IntRowsW.alloc m n S ≤ IntRowsW.alloc m' n' S' := by
  unfold IntRowsW.alloc; gcongr

/-- `IntRowsW.time` is monotone in `m`, `n`, `S`. -/
@[gcongr] theorem IntRowsW.time_mono {m m' n n' S S' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hS : S ≤ S') :
    IntRowsW.time m n S ≤ IntRowsW.time m' n' S' := by
  unfold IntRowsW.time; gcongr

/-- `SpanBasisW.augSize` is monotone in `m`, `n`, `S`. -/
@[gcongr] theorem SpanBasisW.augSize_mono {m m' n n' S S' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hS : S ≤ S') :
    SpanBasisW.augSize m n S ≤ SpanBasisW.augSize m' n' S' := by
  unfold SpanBasisW.augSize; gcongr

/-- `SpanBasisW.zBound` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem SpanBasisW.zBound_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hb : b ≤ b') :
    SpanBasisW.zBound m n b ≤ SpanBasisW.zBound m' n' b' := by
  unfold SpanBasisW.zBound
  gcongr
  exact Nat.one_le_two_pow

/-- `SpanBasisW.polyAlloc` is monotone in `m`, `n`, `S`. -/
@[gcongr] theorem SpanBasisW.polyAlloc_mono {m m' n n' S S' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hS : S ≤ S') :
    SpanBasisW.polyAlloc m n S ≤ SpanBasisW.polyAlloc m' n' S' := by
  unfold SpanBasisW.polyAlloc; gcongr

/-- `SpanBasisW.polyTime` is monotone in `m`, `n`, `S`. -/
@[gcongr] theorem SpanBasisW.polyTime_mono {m m' n n' S S' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hS : S ≤ S') :
    SpanBasisW.polyTime m n S ≤ SpanBasisW.polyTime m' n' S' := by
  unfold SpanBasisW.polyTime; gcongr

/-! ### `WordRAM/Lattice/Sections.lean` -/

/-- `ComboW.rowAlloc` is monotone in `k`, `n`, `β`, `ℓ`. -/
@[gcongr] theorem ComboW.rowAlloc_mono {k k' n n' β β' ℓ ℓ' : ℕ} (hk : k ≤ k') (hn : n ≤ n')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ComboW.rowAlloc k n β ℓ ≤ ComboW.rowAlloc k' n' β' ℓ' := by
  unfold ComboW.rowAlloc; gcongr

/-- `ComboW.alloc` is monotone in `R`, `k`, `n`, `β`, `ℓ`. -/
@[gcongr] theorem ComboW.alloc_mono {R R' k k' n n' β β' ℓ ℓ' : ℕ} (hR : R ≤ R') (hk : k ≤ k')
    (hn : n ≤ n') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ComboW.alloc R k n β ℓ ≤ ComboW.alloc R' k' n' β' ℓ' := by
  unfold ComboW.alloc; gcongr

/-- `ComboW.time` is monotone in `R`, `k`, `n`, `β`, `ℓ`. -/
@[gcongr] theorem ComboW.time_mono {R R' k k' n n' β β' ℓ ℓ' : ℕ} (hR : R ≤ R') (hk : k ≤ k')
    (hn : n ≤ n') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ComboW.time R k n β ℓ ≤ ComboW.time R' k' n' β' ℓ' := by
  unfold ComboW.time; gcongr

/-- `IntAugW.alloc` is monotone in `k`, `N`. -/
@[gcongr] theorem IntAugW.alloc_mono {k k' N N' : ℕ} (hk : k ≤ k') (hN : N ≤ N') :
    IntAugW.alloc k N ≤ IntAugW.alloc k' N' := by
  unfold IntAugW.alloc; gcongr

/-- `IntAugW.time` is monotone in `k`, `N`. -/
@[gcongr] theorem IntAugW.time_mono {k k' N N' : ℕ} (hk : k ≤ k') (hN : N ≤ N') :
    IntAugW.time k N ≤ IntAugW.time k' N' := by
  unfold IntAugW.time; gcongr

/-- `KerOut.alloc` is monotone in `k`. -/
@[gcongr] theorem KerOut.alloc_mono {k k' : ℕ} (hk : k ≤ k') :
    KerOut.alloc k ≤ KerOut.alloc k' := by
  unfold KerOut.alloc; gcongr

/-- `IntKernelW.polyAlloc` is monotone in `k`, `N`, `s`. -/
@[gcongr] theorem IntKernelW.polyAlloc_mono {k k' N N' s s' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hs : s ≤ s') :
    IntKernelW.polyAlloc k N s ≤ IntKernelW.polyAlloc k' N' s' := by
  unfold IntKernelW.polyAlloc; gcongr

/-- `KerOut.time` is monotone in `k`, `N`. -/
@[gcongr] theorem KerOut.time_mono {k k' N N' : ℕ} (hk : k ≤ k') (hN : N ≤ N') :
    KerOut.time k N ≤ KerOut.time k' N' := by
  unfold KerOut.time; gcongr

/-- `IntKernelW.polyTime` is monotone in `k`, `N`, `s`. -/
@[gcongr] theorem IntKernelW.polyTime_mono {k k' N N' s s' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hs : s ≤ s') :
    IntKernelW.polyTime k N s ≤ IntKernelW.polyTime k' N' s' := by
  unfold IntKernelW.polyTime; gcongr

/-- `ProjListW.alloc` is monotone in `n`, `k`, `r`, `β`, `ℓ`. -/
@[gcongr] theorem ProjListW.alloc_mono {n n' k k' r r' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ProjListW.alloc n k r β ℓ ≤ ProjListW.alloc n' k' r' β' ℓ' := by
  unfold ProjListW.alloc; gcongr

/-- `SectionsW.entryBound` is monotone in `n`, `k`, `r`. -/
@[gcongr] theorem SectionsW.entryBound_mono {n n' k k' r r' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') :
    SectionsW.entryBound n k r ≤ SectionsW.entryBound n' k' r' := by
  unfold SectionsW.entryBound; gcongr

/-- `SectionsW.projHt` is monotone in `n`, `k`, `r`, `H`. -/
@[gcongr] theorem SectionsW.projHt_mono {n n' k k' r r' H H' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') (hH : H ≤ H') :
    SectionsW.projHt n k r H ≤ SectionsW.projHt n' k' r' H' := by
  unfold SectionsW.projHt; gcongr

/-- `ProjBasisW.projSize` is monotone in `n`, `k`, `r`, `H`. -/
@[gcongr] theorem ProjBasisW.projSize_mono {n n' k k' r r' H H' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') (hH : H ≤ H') :
    ProjBasisW.projSize n k r H ≤ ProjBasisW.projSize n' k' r' H' := by
  unfold ProjBasisW.projSize; gcongr

/-- `ProjBasisW.polyAlloc` is monotone in `n`, `k`, `r`, `H`. -/
@[gcongr] theorem ProjBasisW.polyAlloc_mono {n n' k k' r r' H H' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') (hH : H ≤ H') :
    ProjBasisW.polyAlloc n k r H ≤ ProjBasisW.polyAlloc n' k' r' H' := by
  unfold ProjBasisW.polyAlloc; gcongr

/-- `ProjBasisW.alloc` is monotone in `H`. -/
@[gcongr] theorem ProjBasisW.alloc_mono {O : Algorithm.SquareHNFOracle} {C : SquareHNFCode O}
    {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Algorithm.Vec n)} {W : List (Algorithm.Vec n)}
    {H H' : ℕ} (hH : H ≤ H') :
    ProjBasisW.alloc C G B W H ≤ ProjBasisW.alloc C G B W H' := by
  unfold ProjBasisW.alloc; gcongr

/-- `ProjListW.time` is monotone in `n`, `k`, `r`, `β`, `ℓ`. -/
@[gcongr] theorem ProjListW.time_mono {n n' k k' r r' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ProjListW.time n k r β ℓ ≤ ProjListW.time n' k' r' β' ℓ' := by
  unfold ProjListW.time; gcongr

/-- `ProjBasisW.polyTime` is monotone in `n`, `k`, `r`, `H`. -/
@[gcongr] theorem ProjBasisW.polyTime_mono {n n' k k' r r' H H' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') (hH : H ≤ H') :
    ProjBasisW.polyTime n k r H ≤ ProjBasisW.polyTime n' k' r' H' := by
  unfold ProjBasisW.polyTime; gcongr

/-- `ProjBasisW.time` is monotone in `H`. -/
@[gcongr] theorem ProjBasisW.time_mono {O : Algorithm.SquareHNFOracle} {C : SquareHNFCode O} {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Algorithm.Vec n)} {W : List (Algorithm.Vec n)}
    {H H' : ℕ} (hH : H ≤ H') :
    ProjBasisW.time C G B W H ≤ ProjBasisW.time C G B W H' := by
  unfold ProjBasisW.time; gcongr

/-- `SectionBasisW.frontAllocP` is monotone in `n`, `k`, `r`, `H`. -/
@[gcongr] theorem SectionBasisW.frontAllocP_mono {n n' k k' r r' H H' : ℕ} (hn : n ≤ n')
    (hk : k ≤ k') (hr : r ≤ r') (hH : H ≤ H') :
    SectionBasisW.frontAllocP n k r H ≤ SectionBasisW.frontAllocP n' k' r' H' := by
  unfold SectionBasisW.frontAllocP; gcongr

/-- `SectionsW.rowsHt` is monotone in `n`, `k`, `r`, `H`. -/
@[gcongr] theorem SectionsW.rowsHt_mono {n n' k k' r r' H H' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') (hH : H ≤ H') :
    SectionsW.rowsHt n k r H ≤ SectionsW.rowsHt n' k' r' H' := by
  unfold SectionsW.rowsHt; gcongr

/-- `SectionsW.kerHt` is monotone in `n`, `k`, `r`, `H`. -/
@[gcongr] theorem SectionsW.kerHt_mono {n n' k k' r r' H H' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') (hH : H ≤ H') :
    SectionsW.kerHt n k r H ≤ SectionsW.kerHt n' k' r' H' := by
  unfold SectionsW.kerHt; gcongr

/-- `SectionBasisW.comboBits` is monotone in `n`, `k`, `r`, `H`. -/
@[gcongr] theorem SectionBasisW.comboBits_mono {n n' k k' r r' H H' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') (hH : H ≤ H') :
    SectionBasisW.comboBits n k r H ≤ SectionBasisW.comboBits n' k' r' H' := by
  unfold SectionBasisW.comboBits; gcongr

/-- `SectionsW.comboHt` is monotone in `n`, `k`, `r`, `H`. -/
@[gcongr] theorem SectionsW.comboHt_mono {n n' k k' r r' H H' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') (hH : H ≤ H') :
    SectionsW.comboHt n k r H ≤ SectionsW.comboHt n' k' r' H' := by
  unfold SectionsW.comboHt; gcongr

/-- `SectionBasisW.comboSize` is monotone in `n`, `k`, `r`, `H`. -/
@[gcongr] theorem SectionBasisW.comboSize_mono {n n' k k' r r' H H' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') (hH : H ≤ H') :
    SectionBasisW.comboSize n k r H ≤ SectionBasisW.comboSize n' k' r' H' := by
  unfold SectionBasisW.comboSize; gcongr

/-- `SectionBasisW.polyAlloc` is monotone in `n`, `k`, `r`, `H`. -/
@[gcongr] theorem SectionBasisW.polyAlloc_mono {n n' k k' r r' H H' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') (hH : H ≤ H') :
    SectionBasisW.polyAlloc n k r H ≤ SectionBasisW.polyAlloc n' k' r' H' := by
  unfold SectionBasisW.polyAlloc; gcongr

/-- `SectionBasisW.alloc` is monotone in `H`. -/
@[gcongr] theorem SectionBasisW.alloc_mono {O : Algorithm.SquareHNFOracle} {C : SquareHNFCode O}
    {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Algorithm.Vec n)} {W : List (Algorithm.Vec n)}
    {H H' : ℕ} (hH : H ≤ H') :
    SectionBasisW.alloc C G B W H ≤ SectionBasisW.alloc C G B W H' := by
  unfold SectionBasisW.alloc; gcongr

/-- `SectionBasisW.frontAlloc` is monotone in `H`. -/
@[gcongr] theorem SectionBasisW.frontAlloc_mono {O : Algorithm.SquareHNFOracle}
    {C : SquareHNFCode O} {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Algorithm.Vec n)}
    {W : List (Algorithm.Vec n)} {H H' : ℕ} (hH : H ≤ H') :
    SectionBasisW.frontAlloc C G B W H ≤ SectionBasisW.frontAlloc C G B W H' := by
  unfold SectionBasisW.frontAlloc; gcongr

/-- `SectionBasisW.frontPoly` is monotone in `n`, `k`, `r`, `H`. -/
@[gcongr] theorem SectionBasisW.frontPoly_mono {n n' k k' r r' H H' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') (hH : H ≤ H') :
    SectionBasisW.frontPoly n k r H ≤ SectionBasisW.frontPoly n' k' r' H' := by
  unfold SectionBasisW.frontPoly; gcongr

/-- `SectionBasisW.frontTime` is monotone in `H`. -/
@[gcongr] theorem SectionBasisW.frontTime_mono {O : Algorithm.SquareHNFOracle} {C : SquareHNFCode O}
    {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Algorithm.Vec n)} {W : List (Algorithm.Vec n)}
    {H H' : ℕ} (hH : H ≤ H') :
    SectionBasisW.frontTime C G B W H ≤ SectionBasisW.frontTime C G B W H' := by
  unfold SectionBasisW.frontTime; gcongr

/-- `SectionBasisW.polyTime` is monotone in `n`, `k`, `r`, `H`. -/
@[gcongr] theorem SectionBasisW.polyTime_mono {n n' k k' r r' H H' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hr : r ≤ r') (hH : H ≤ H') :
    SectionBasisW.polyTime n k r H ≤ SectionBasisW.polyTime n' k' r' H' := by
  unfold SectionBasisW.polyTime; gcongr

/-- `SectionBasisW.time` is monotone in `H`. -/
@[gcongr] theorem SectionBasisW.time_mono {O : Algorithm.SquareHNFOracle} {C : SquareHNFCode O}
    {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Algorithm.Vec n)} {W : List (Algorithm.Vec n)}
    {H H' : ℕ} (hH : H ≤ H') :
    SectionBasisW.time C G B W H ≤ SectionBasisW.time C G B W H' := by
  unfold SectionBasisW.time; gcongr

/-! ### `WordRAM/Shell/ShellData.lean` -/

/-- `ShellW.MapSubW.alloc` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ShellW.MapSubW.alloc_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ShellW.MapSubW.alloc n k β ℓ ≤ ShellW.MapSubW.alloc n' k' β' ℓ' := by
  unfold ShellW.MapSubW.alloc; gcongr

/-- `ShellW.CenterW.alloc` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ShellW.CenterW.alloc_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ShellW.CenterW.alloc n k β ℓ ≤ ShellW.CenterW.alloc n' k' β' ℓ' := by
  unfold ShellW.CenterW.alloc; gcongr

/-- `ShellW.MapSubW.time` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ShellW.MapSubW.time_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ShellW.MapSubW.time n k β ℓ ≤ ShellW.MapSubW.time n' k' β' ℓ' := by
  unfold ShellW.MapSubW.time; gcongr

/-- `ShellW.CenterW.time` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ShellW.CenterW.time_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ShellW.CenterW.time n k β ℓ ≤ ShellW.CenterW.time n' k' β' ℓ' := by
  unfold ShellW.CenterW.time; gcongr

/-- `ShellW.centerBits` is monotone in `n`, `k`, `β`. -/
@[gcongr] theorem ShellW.centerBits_mono {n n' k k' β β' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') :
    ShellW.centerBits n k β ≤ ShellW.centerBits n' k' β' := by
  unfold ShellW.centerBits; gcongr

/-- `ShellW.centerDigits` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ShellW.centerDigits_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ShellW.centerDigits n k β ℓ ≤ ShellW.centerDigits n' k' β' ℓ' := by
  unfold ShellW.centerDigits; gcongr

/-- `ShellW.CenteredRho2W.alloc` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ShellW.CenteredRho2W.alloc_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n')
    (hk : k ≤ k') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ShellW.CenteredRho2W.alloc n k β ℓ ≤ ShellW.CenteredRho2W.alloc n' k' β' ℓ' := by
  unfold ShellW.CenteredRho2W.alloc; gcongr

/-- `ShellW.CenteredRho2W.time` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ShellW.CenteredRho2W.time_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n')
    (hk : k ≤ k') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ShellW.CenteredRho2W.time n k β ℓ ≤ ShellW.CenteredRho2W.time n' k' β' ℓ' := by
  unfold ShellW.CenteredRho2W.time; gcongr

/-- `ShellW.CenteredW.alloc` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ShellW.CenteredW.alloc_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ShellW.CenteredW.alloc n k β ℓ ≤ ShellW.CenteredW.alloc n' k' β' ℓ' := by
  unfold ShellW.CenteredW.alloc; gcongr

/-- `ShellW.CenteredW.time` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ShellW.CenteredW.time_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ShellW.CenteredW.time n k β ℓ ≤ ShellW.CenteredW.time n' k' β' ℓ' := by
  unfold ShellW.CenteredW.time; gcongr

/-- `ShellW.corrBits` is monotone in `n`, `β`. -/
@[gcongr] theorem ShellW.corrBits_mono {n n' β β' : ℕ} (hn : n ≤ n') (hβ : β ≤ β') :
    ShellW.corrBits n β ≤ ShellW.corrBits n' β' := by
  unfold ShellW.corrBits; gcongr

/-- `ShellW.corrDigits` is monotone in `n`, `ℓ`. -/
@[gcongr] theorem ShellW.corrDigits_mono {n n' ℓ ℓ' : ℕ} (hn : n ≤ n') (hℓ : ℓ ≤ ℓ') :
    ShellW.corrDigits n ℓ ≤ ShellW.corrDigits n' ℓ' := by
  unfold ShellW.corrDigits; gcongr

/-- `ShellW.CorrW.alloc` is monotone in `n`, `β`, `ℓ`. -/
@[gcongr] theorem ShellW.CorrW.alloc_mono {n n' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    ShellW.CorrW.alloc n β ℓ ≤ ShellW.CorrW.alloc n' β' ℓ' := by
  unfold ShellW.CorrW.alloc; gcongr

/-- `ShellW.CorrTableW.alloc` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ShellW.CorrTableW.alloc_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ShellW.CorrTableW.alloc n k β ℓ ≤ ShellW.CorrTableW.alloc n' k' β' ℓ' := by
  unfold ShellW.CorrTableW.alloc; gcongr

/-- `ShellW.CorrW.time` is monotone in `n`, `β`, `ℓ`. -/
@[gcongr] theorem ShellW.CorrW.time_mono {n n' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    ShellW.CorrW.time n β ℓ ≤ ShellW.CorrW.time n' β' ℓ' := by
  unfold ShellW.CorrW.time; gcongr

/-- `ShellW.CorrTableW.time` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem ShellW.CorrTableW.time_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    ShellW.CorrTableW.time n k β ℓ ≤ ShellW.CorrTableW.time n' k' β' ℓ' := by
  unfold ShellW.CorrTableW.time; gcongr

/-- `ShellW.VecEqW.alloc` is monotone in `ℓ`. -/
@[gcongr] theorem ShellW.VecEqW.alloc_mono {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') :
    ShellW.VecEqW.alloc ℓ ≤ ShellW.VecEqW.alloc ℓ' := by
  unfold ShellW.VecEqW.alloc; gcongr

/-- `ShellW.FilterW.alloc` is monotone in `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.FilterW.alloc_mono {k k' ℓ ℓ' L L' : ℕ} (hk : k ≤ k') (hℓ : ℓ ≤ ℓ')
    (hL : L ≤ L') :
    ShellW.FilterW.alloc k ℓ L ≤ ShellW.FilterW.alloc k' ℓ' L' := by
  unfold ShellW.FilterW.alloc; gcongr

/-- `ShellW.EligibleW.alloc` is monotone in `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.EligibleW.alloc_mono {k k' ℓ ℓ' L L' : ℕ} (hk : k ≤ k') (hℓ : ℓ ≤ ℓ')
    (hL : L ≤ L') :
    ShellW.EligibleW.alloc k ℓ L ≤ ShellW.EligibleW.alloc k' ℓ' L' := by
  unfold ShellW.EligibleW.alloc; gcongr

/-- `ShellW.VecEqW.time` is monotone in `k`, `ℓ`. -/
@[gcongr] theorem ShellW.VecEqW.time_mono {k k' ℓ ℓ' : ℕ} (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') :
    ShellW.VecEqW.time k ℓ ≤ ShellW.VecEqW.time k' ℓ' := by
  unfold ShellW.VecEqW.time; gcongr

/-- `ShellW.FilterW.bodyTime` is monotone in `n`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.FilterW.bodyTime_mono {n n' ℓ ℓ' L L' : ℕ} (hn : n ≤ n') (hℓ : ℓ ≤ ℓ')
    (hL : L ≤ L') :
    ShellW.FilterW.bodyTime n ℓ L ≤ ShellW.FilterW.bodyTime n' ℓ' L' := by
  unfold ShellW.FilterW.bodyTime; gcongr

/-- `ShellW.FilterW.time` is monotone in `n`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.FilterW.time_mono {n n' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellW.FilterW.time n k ℓ L ≤ ShellW.FilterW.time n' k' ℓ' L' := by
  unfold ShellW.FilterW.time; gcongr

/-- `ShellW.NeighborCountW.time` is monotone in `n`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.NeighborCountW.time_mono {n n' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n')
    (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellW.NeighborCountW.time n k ℓ L ≤ ShellW.NeighborCountW.time n' k' ℓ' L' := by
  unfold ShellW.NeighborCountW.time; gcongr

/-- `ShellW.EligibleW.bodyTime` is monotone in `n`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.EligibleW.bodyTime_mono {n n' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n')
    (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellW.EligibleW.bodyTime n k ℓ L ≤ ShellW.EligibleW.bodyTime n' k' ℓ' L' := by
  unfold ShellW.EligibleW.bodyTime; gcongr

/-- `ShellW.ShellQuotaW.time` is monotone in `A`. -/
@[gcongr] theorem ShellW.ShellQuotaW.time_mono {A A' : ℕ} (hA : A ≤ A') :
    ShellW.ShellQuotaW.time A ≤ ShellW.ShellQuotaW.time A' := by
  unfold ShellW.ShellQuotaW.time; gcongr

/-- `ShellW.EligibleW.time` is monotone in `n`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.EligibleW.time_mono {n n' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellW.EligibleW.time n k ℓ L ≤ ShellW.EligibleW.time n' k' ℓ' L' := by
  unfold ShellW.EligibleW.time; gcongr

/-- `ShellW.MemQW.alloc` is monotone in `L`. -/
@[gcongr] theorem ShellW.MemQW.alloc_mono {L L' : ℕ} (hL : L ≤ L') :
    ShellW.MemQW.alloc L ≤ ShellW.MemQW.alloc L' := by
  unfold ShellW.MemQW.alloc; gcongr

/-- `ShellW.LevelValuesW.alloc` is monotone in `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.LevelValuesW.alloc_mono {k k' ℓ ℓ' L L' : ℕ} (hk : k ≤ k') (hℓ : ℓ ≤ ℓ')
    (hL : L ≤ L') :
    ShellW.LevelValuesW.alloc k ℓ L ≤ ShellW.LevelValuesW.alloc k' ℓ' L' := by
  unfold ShellW.LevelValuesW.alloc; gcongr

/-- `ShellW.MemQW.time` is monotone in `k`, `L`. -/
@[gcongr] theorem ShellW.MemQW.time_mono {k k' L L' : ℕ} (hk : k ≤ k') (hL : L ≤ L') :
    ShellW.MemQW.time k L ≤ ShellW.MemQW.time k' L' := by
  unfold ShellW.MemQW.time; gcongr

/-- `ShellW.LevelValuesW.bodyTime` is monotone in `n`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.LevelValuesW.bodyTime_mono {n n' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n')
    (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellW.LevelValuesW.bodyTime n k ℓ L ≤ ShellW.LevelValuesW.bodyTime n' k' ℓ' L' := by
  unfold ShellW.LevelValuesW.bodyTime; gcongr

/-- `ShellW.LevelValuesW.time` is monotone in `n`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.LevelValuesW.time_mono {n n' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n')
    (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellW.LevelValuesW.time n k ℓ L ≤ ShellW.LevelValuesW.time n' k' ℓ' L' := by
  unfold ShellW.LevelValuesW.time; gcongr

/-- `ShellW.LevelW.time` is monotone in `n`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.LevelW.time_mono {n n' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellW.LevelW.time n k ℓ L ≤ ShellW.LevelW.time n' k' ℓ' L' := by
  unfold ShellW.LevelW.time; gcongr

/-- `ShellW.NeighborsW.time` is monotone in `n`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.NeighborsW.time_mono {n n' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellW.NeighborsW.time n k ℓ L ≤ ShellW.NeighborsW.time n' k' ℓ' L' := by
  unfold ShellW.NeighborsW.time; gcongr

/-- `ShellW.StarW.alloc` is monotone in `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.StarW.alloc_mono {k k' ℓ ℓ' L L' : ℕ} (hk : k ≤ k') (hℓ : ℓ ≤ ℓ')
    (hL : L ≤ L') :
    ShellW.StarW.alloc k ℓ L ≤ ShellW.StarW.alloc k' ℓ' L' := by
  unfold ShellW.StarW.alloc; gcongr

/-- `ShellW.StarW.time` is monotone in `n`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.StarW.time_mono {n n' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellW.StarW.time n k ℓ L ≤ ShellW.StarW.time n' k' ℓ' L' := by
  unfold ShellW.StarW.time; gcongr

/-- `ShellW.ThresholdW.alloc` is monotone in `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.ThresholdW.alloc_mono {k k' ℓ ℓ' L L' : ℕ} (hk : k ≤ k') (hℓ : ℓ ≤ ℓ')
    (hL : L ≤ L') :
    ShellW.ThresholdW.alloc k ℓ L ≤ ShellW.ThresholdW.alloc k' ℓ' L' := by
  unfold ShellW.ThresholdW.alloc; gcongr

/-- `ShellW.ThresholdW.testTime` is monotone in `n`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.ThresholdW.testTime_mono {n n' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n')
    (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellW.ThresholdW.testTime n k ℓ L ≤ ShellW.ThresholdW.testTime n' k' ℓ' L' := by
  unfold ShellW.ThresholdW.testTime; gcongr

/-- `ShellW.ThresholdW.updateTime` is monotone in `L`. -/
@[gcongr] theorem ShellW.ThresholdW.updateTime_mono {L L' : ℕ} (hL : L ≤ L') :
    ShellW.ThresholdW.updateTime L ≤ ShellW.ThresholdW.updateTime L' := by
  unfold ShellW.ThresholdW.updateTime; gcongr

/-- `ShellW.ThresholdW.bodyTime` is monotone in `n`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.ThresholdW.bodyTime_mono {n n' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n')
    (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellW.ThresholdW.bodyTime n k ℓ L ≤ ShellW.ThresholdW.bodyTime n' k' ℓ' L' := by
  unfold ShellW.ThresholdW.bodyTime; gcongr

/-- `ShellW.ThresholdW.time` is monotone in `n`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellW.ThresholdW.time_mono {n n' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellW.ThresholdW.time n k ℓ L ≤ ShellW.ThresholdW.time n' k' ℓ' L' := by
  unfold ShellW.ThresholdW.time; gcongr

/-! ### `WordRAM/Shell/Dichotomy.lean` -/

/-- `DichotomyW.Block.elimBits` is monotone in `n`, `N`, `β`. -/
@[gcongr] theorem DichotomyW.Block.elimBits_mono {n n' N N' β β' : ℕ} (hn : n ≤ n') (hN : N ≤ N')
    (hβ : β ≤ β') :
    DichotomyW.Block.elimBits n N β ≤ DichotomyW.Block.elimBits n' N' β' := by
  unfold DichotomyW.Block.elimBits; gcongr

/-- `DichotomyW.Block.frontAlloc` is monotone in `n`, `N`, `β`. -/
@[gcongr] theorem DichotomyW.Block.frontAlloc_mono {n n' N N' β β' : ℕ} (hn : n ≤ n') (hN : N ≤ N')
    (hβ : β ≤ β') :
    DichotomyW.Block.frontAlloc n N β ≤ DichotomyW.Block.frontAlloc n' N' β' := by
  unfold DichotomyW.Block.frontAlloc; gcongr

/-- `DichotomyW.coordBits` is monotone in `n`, `d`, `β`. -/
@[gcongr] theorem DichotomyW.coordBits_mono {n n' d d' β β' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hβ : β ≤ β') :
    DichotomyW.coordBits n d β ≤ DichotomyW.coordBits n' d' β' := by
  unfold DichotomyW.coordBits; gcongr

/-- `DichotomyW.Coord.bodyAlloc` is monotone in `n`, `d`, `β`. -/
@[gcongr] theorem DichotomyW.Coord.bodyAlloc_mono {n n' d d' β β' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hβ : β ≤ β') :
    DichotomyW.Coord.bodyAlloc n d β ≤ DichotomyW.Coord.bodyAlloc n' d' β' := by
  unfold DichotomyW.Coord.bodyAlloc; gcongr

/-- `DichotomyW.Coord.alloc` is monotone in `n`, `d`, `β`, `N`. -/
@[gcongr] theorem DichotomyW.Coord.alloc_mono {n n' d d' β β' N N' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hβ : β ≤ β') (hN : N ≤ N') :
    DichotomyW.Coord.alloc n d β N ≤ DichotomyW.Coord.alloc n' d' β' N' := by
  unfold DichotomyW.Coord.alloc; gcongr

/-- `DichotomyW.Block.midAlloc` is monotone in `n`, `d`, `β`. -/
@[gcongr] theorem DichotomyW.Block.midAlloc_mono {n n' d d' β β' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hβ : β ≤ β') :
    DichotomyW.Block.midAlloc n d β ≤ DichotomyW.Block.midAlloc n' d' β' := by
  unfold DichotomyW.Block.midAlloc; gcongr

/-- `DichotomyW.Block.backAlloc` is monotone in `n`, `d`, `β`. -/
@[gcongr] theorem DichotomyW.Block.backAlloc_mono {n n' d d' β β' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hβ : β ≤ β') :
    DichotomyW.Block.backAlloc n d β ≤ DichotomyW.Block.backAlloc n' d' β' := by
  unfold DichotomyW.Block.backAlloc; gcongr

/-- `DichotomyW.Block.blockAlloc` is monotone in `n`, `d`, `N`, `β`. -/
@[gcongr] theorem DichotomyW.Block.blockAlloc_mono {n n' d d' N N' β β' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hN : N ≤ N') (hβ : β ≤ β') :
    DichotomyW.Block.blockAlloc n d N β ≤ DichotomyW.Block.blockAlloc n' d' N' β' := by
  unfold DichotomyW.Block.blockAlloc; gcongr

/-- `DichotomyW.Block.alloc` is monotone in `n`, `d`, `s`, `N`, `β`. -/
@[gcongr] theorem DichotomyW.Block.alloc_mono {n n' d d' s s' N N' β β' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hs : s ≤ s') (hN : N ≤ N') (hβ : β ≤ β') :
    DichotomyW.Block.alloc n d s N β ≤ DichotomyW.Block.alloc n' d' s' N' β' := by
  unfold DichotomyW.Block.alloc; gcongr

/-- `DichotomyW.Gather.time` is monotone in `N`. -/
@[gcongr] theorem DichotomyW.Gather.time_mono {N N' : ℕ} (hN : N ≤ N') :
    DichotomyW.Gather.time N ≤ DichotomyW.Gather.time N' := by
  unfold DichotomyW.Gather.time; gcongr

/-- `DichotomyW.Block.backTime` is monotone in `n`, `d`, `β`. -/
@[gcongr] theorem DichotomyW.Block.backTime_mono {n n' d d' β β' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hβ : β ≤ β') :
    DichotomyW.Block.backTime n d β ≤ DichotomyW.Block.backTime n' d' β' := by
  unfold DichotomyW.Block.backTime; gcongr

/-- `DichotomyW.Select.time` is monotone in `N`. -/
@[gcongr] theorem DichotomyW.Select.time_mono {N N' : ℕ} (hN : N ≤ N') :
    DichotomyW.Select.time N ≤ DichotomyW.Select.time N' := by
  unfold DichotomyW.Select.time; gcongr

/-- `DichotomyW.Block.frontTime` is monotone in `n`, `N`, `β`. -/
@[gcongr] theorem DichotomyW.Block.frontTime_mono {n n' N N' β β' : ℕ} (hn : n ≤ n') (hN : N ≤ N')
    (hβ : β ≤ β') :
    DichotomyW.Block.frontTime n N β ≤ DichotomyW.Block.frontTime n' N' β' := by
  unfold DichotomyW.Block.frontTime; gcongr

/-- `DichotomyW.Coord.bodyTime` is monotone in `n`, `d`, `β`. -/
@[gcongr] theorem DichotomyW.Coord.bodyTime_mono {n n' d d' β β' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hβ : β ≤ β') :
    DichotomyW.Coord.bodyTime n d β ≤ DichotomyW.Coord.bodyTime n' d' β' := by
  unfold DichotomyW.Coord.bodyTime; gcongr

/-- `DichotomyW.Coord.time` is monotone in `n`, `d`, `β`, `N`. -/
@[gcongr] theorem DichotomyW.Coord.time_mono {n n' d d' β β' N N' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hβ : β ≤ β') (hN : N ≤ N') :
    DichotomyW.Coord.time n d β N ≤ DichotomyW.Coord.time n' d' β' N' := by
  unfold DichotomyW.Coord.time; gcongr

/-- `DichotomyW.ChainToArray.time` is monotone in `N`. -/
@[gcongr] theorem DichotomyW.ChainToArray.time_mono {N N' : ℕ} (hN : N ≤ N') :
    DichotomyW.ChainToArray.time N ≤ DichotomyW.ChainToArray.time N' := by
  unfold DichotomyW.ChainToArray.time; gcongr

/-- `DichotomyW.Block.midTime` is monotone in `n`, `d`, `β`. -/
@[gcongr] theorem DichotomyW.Block.midTime_mono {n n' d d' β β' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hβ : β ≤ β') :
    DichotomyW.Block.midTime n d β ≤ DichotomyW.Block.midTime n' d' β' := by
  unfold DichotomyW.Block.midTime; gcongr

/-- `DichotomyW.Block.blockTime` is monotone in `n`, `d`, `N`, `β`. -/
@[gcongr] theorem DichotomyW.Block.blockTime_mono {n n' d d' N N' β β' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hN : N ≤ N') (hβ : β ≤ β') :
    DichotomyW.Block.blockTime n d N β ≤ DichotomyW.Block.blockTime n' d' N' β' := by
  unfold DichotomyW.Block.blockTime; gcongr

/-- `DichotomyW.Block.time` is monotone in `n`, `d`, `s`, `N`, `β`. -/
@[gcongr] theorem DichotomyW.Block.time_mono {n n' d d' s s' N N' β β' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hs : s ≤ s') (hN : N ≤ N') (hβ : β ≤ β') :
    DichotomyW.Block.time n d s N β ≤ DichotomyW.Block.time n' d' s' N' β' := by
  unfold DichotomyW.Block.time; gcongr

/-- `DichotomyW.Coeff.time` is monotone in `N`. -/
@[gcongr] theorem DichotomyW.Coeff.time_mono {N N' : ℕ} (hN : N ≤ N') :
    DichotomyW.Coeff.time N ≤ DichotomyW.Coeff.time N' := by
  unfold DichotomyW.Coeff.time; gcongr

/-- `DichotomyW.Family.alloc` is monotone in `d`, `s`, `R`. -/
@[gcongr] theorem DichotomyW.Family.alloc_mono {d d' s s' R R' : ℕ} (hd : d ≤ d') (hs : s ≤ s')
    (hR : R ≤ R') :
    DichotomyW.Family.alloc d s R ≤ DichotomyW.Family.alloc d' s' R' := by
  unfold DichotomyW.Family.alloc; gcongr

/-- `DichotomyW.Family.time` is monotone in `d`, `s`, `R`. -/
@[gcongr] theorem DichotomyW.Family.time_mono {d d' s s' R R' : ℕ} (hd : d ≤ d') (hs : s ≤ s')
    (hR : R ≤ R') :
    DichotomyW.Family.time d s R ≤ DichotomyW.Family.time d' s' R' := by
  unfold DichotomyW.Family.time; gcongr

/-- `DichotomyW.PhaseA.alloc` is monotone in `n`, `d`, `s`, `N`, `β`. -/
@[gcongr] theorem DichotomyW.PhaseA.alloc_mono {n n' d d' s s' N N' β β' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hs : s ≤ s') (hN : N ≤ N') (hβ : β ≤ β') :
    DichotomyW.PhaseA.alloc n d s N β ≤ DichotomyW.PhaseA.alloc n' d' s' N' β' := by
  unfold DichotomyW.PhaseA.alloc; gcongr

/-- `DichotomyW.PhaseA.time` is monotone in `n`, `d`, `s`, `N`, `β`. -/
@[gcongr] theorem DichotomyW.PhaseA.time_mono {n n' d d' s s' N N' β β' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hs : s ≤ s') (hN : N ≤ N') (hβ : β ≤ β') :
    DichotomyW.PhaseA.time n d s N β ≤ DichotomyW.PhaseA.time n' d' s' N' β' := by
  unfold DichotomyW.PhaseA.time; gcongr

/-- `DichotomyW.PhaseB.noutBound` is monotone in `n`, `d`, `s`. -/
@[gcongr] theorem DichotomyW.PhaseB.noutBound_mono {n n' d d' s s' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hs : s ≤ s') :
    DichotomyW.PhaseB.noutBound n d s ≤ DichotomyW.PhaseB.noutBound n' d' s' := by
  unfold DichotomyW.PhaseB.noutBound; gcongr

/-- `DichotomyW.projBits` is monotone in `c`, `n`, `d`, `s`, `β`. -/
@[gcongr] theorem DichotomyW.projBits_mono {c c' n n' d d' s s' β β' : ℕ} (hc : c ≤ c')
    (hn : n ≤ n') (hd : d ≤ d') (hs : s ≤ s') (hβ : β ≤ β') :
    DichotomyW.projBits c n d s β ≤ DichotomyW.projBits c' n' d' s' β' := by
  unfold DichotomyW.projBits; gcongr

/-- `DichotomyW.PhaseB.outBits` is monotone in `c`, `n`, `d`, `s`, `β`. -/
@[gcongr] theorem DichotomyW.PhaseB.outBits_mono {c c' n n' d d' s s' β β' : ℕ} (hc : c ≤ c')
    (hn : n ≤ n') (hd : d ≤ d') (hs : s ≤ s') (hβ : β ≤ β') :
    DichotomyW.PhaseB.outBits c n d s β ≤ DichotomyW.PhaseB.outBits c' n' d' s' β' := by
  unfold DichotomyW.PhaseB.outBits; gcongr

/-- `DichotomyW.PhaseB.bodyAlloc` is monotone in `c`, `n`, `d`, `s`, `β`. -/
@[gcongr] theorem DichotomyW.PhaseB.bodyAlloc_mono {c c' n n' d d' s s' β β' : ℕ} (hc : c ≤ c')
    (hn : n ≤ n') (hd : d ≤ d') (hs : s ≤ s') (hβ : β ≤ β') :
    DichotomyW.PhaseB.bodyAlloc c n d s β ≤ DichotomyW.PhaseB.bodyAlloc c' n' d' s' β' := by
  unfold DichotomyW.PhaseB.bodyAlloc; gcongr

/-- `DichotomyW.PhaseB.alloc` is monotone in `c`, `n`, `d`, `s`, `β`. -/
@[gcongr] theorem DichotomyW.PhaseB.alloc_mono {c c' n n' d d' s s' β β' : ℕ} (hc : c ≤ c')
    (hn : n ≤ n') (hd : d ≤ d') (hs : s ≤ s') (hβ : β ≤ β') :
    DichotomyW.PhaseB.alloc c n d s β ≤ DichotomyW.PhaseB.alloc c' n' d' s' β' := by
  unfold DichotomyW.PhaseB.alloc; gcongr

/-- `DichotomyW.PhaseB.bodyTime` is monotone in `c`, `n`, `d`, `s`, `β`. -/
@[gcongr] theorem DichotomyW.PhaseB.bodyTime_mono {c c' n n' d d' s s' β β' : ℕ} (hc : c ≤ c')
    (hn : n ≤ n') (hd : d ≤ d') (hs : s ≤ s') (hβ : β ≤ β') :
    DichotomyW.PhaseB.bodyTime c n d s β ≤ DichotomyW.PhaseB.bodyTime c' n' d' s' β' := by
  unfold DichotomyW.PhaseB.bodyTime; gcongr

/-- `DichotomyW.PhaseB.time` is monotone in `c`, `n`, `d`, `s`, `β`. -/
@[gcongr] theorem DichotomyW.PhaseB.time_mono {c c' n n' d d' s s' β β' : ℕ} (hc : c ≤ c')
    (hn : n ≤ n') (hd : d ≤ d') (hs : s ≤ s') (hβ : β ≤ β') :
    DichotomyW.PhaseB.time c n d s β ≤ DichotomyW.PhaseB.time c' n' d' s' β' := by
  unfold DichotomyW.PhaseB.time; gcongr

/-- `DichotomyW.alloc` is monotone in `c`, `n`, `d`, `s`, `N`, `β`. -/
@[gcongr] theorem DichotomyW.alloc_mono {c c' n n' d d' s s' N N' β β' : ℕ} (hc : c ≤ c')
    (hn : n ≤ n') (hd : d ≤ d') (hs : s ≤ s') (hN : N ≤ N') (hβ : β ≤ β') :
    DichotomyW.alloc c n d s N β ≤ DichotomyW.alloc c' n' d' s' N' β' := by
  unfold DichotomyW.alloc; gcongr

/-- `DichotomyW.denExp` is monotone in `c`, `m`, `k`, `M`. -/
@[gcongr] theorem DichotomyW.denExp_mono {c c' m m' k k' M M' : ℕ} (hc : c ≤ c') (hm : m ≤ m')
    (hk : k ≤ k') (hM : M ≤ M') :
    DichotomyW.denExp c m k M ≤ DichotomyW.denExp c' m' k' M' := by
  unfold DichotomyW.denExp; gcongr

/-- `DichotomyW.famBound` is monotone in `n`, `d`, `β`. -/
@[gcongr] theorem DichotomyW.famBound_mono {n n' d d' β β' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hβ : β ≤ β') :
    DichotomyW.famBound n d β ≤ DichotomyW.famBound n' d' β' := by
  unfold DichotomyW.famBound; gcongr

/-- `DichotomyW.familySizeBound` is monotone in `n`, `d`, `s`, `β`. -/
@[gcongr] theorem DichotomyW.familySizeBound_mono {n n' d d' s s' β β' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hs : s ≤ s') (hβ : β ≤ β') :
    DichotomyW.familySizeBound n d s β ≤ DichotomyW.familySizeBound n' d' s' β' := by
  unfold DichotomyW.familySizeBound; gcongr

/-- `DichotomyW.time` is monotone in `c`, `n`, `d`, `s`, `N`, `β`. -/
@[gcongr] theorem DichotomyW.time_mono {c c' n n' d d' s s' N N' β β' : ℕ} (hc : c ≤ c')
    (hn : n ≤ n') (hd : d ≤ d') (hs : s ≤ s') (hN : N ≤ N') (hβ : β ≤ β') :
    DichotomyW.time c n d s N β ≤ DichotomyW.time c' n' d' s' N' β' := by
  unfold DichotomyW.time; gcongr

/-! ### `WordRAM/Shell/Branch.lean` -/

/-- `ShellBranchW.StarListsW.alloc` is monotone in `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellBranchW.StarListsW.alloc_mono {k k' ℓ ℓ' L L' : ℕ} (hk : k ≤ k')
    (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellBranchW.StarListsW.alloc k ℓ L ≤ ShellBranchW.StarListsW.alloc k' ℓ' L' := by
  unfold ShellBranchW.StarListsW.alloc; gcongr

/-- `ShellBranchW.CutCoreW.cutBits` is monotone in `c`, `n`, `d`, `s`, `β`. -/
@[gcongr] theorem ShellBranchW.CutCoreW.cutBits_mono {c c' n n' d d' s s' β β' : ℕ} (hc : c ≤ c')
    (hn : n ≤ n') (hd : d ≤ d') (hs : s ≤ s') (hβ : β ≤ β') :
    ShellBranchW.CutCoreW.cutBits c n d s β ≤ ShellBranchW.CutCoreW.cutBits c' n' d' s' β' := by
  unfold ShellBranchW.CutCoreW.cutBits; gcongr

/-- `ShellBranchW.CutCoreW.alloc` is monotone in `c`, `n`, `k`, `d`, `s`, `β`, `ℓ`, `L`. -/
@[gcongr] theorem ShellBranchW.CutCoreW.alloc_mono {c c' n n' k k' d d' s s' β β' ℓ ℓ' L L' : ℕ}
    (hc : c ≤ c') (hn : n ≤ n') (hk : k ≤ k') (hd : d ≤ d') (hs : s ≤ s') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellBranchW.CutCoreW.alloc c n k d s β ℓ L ≤
      ShellBranchW.CutCoreW.alloc c' n' k' d' s' β' ℓ' L' := by
  unfold ShellBranchW.CutCoreW.alloc; gcongr

/-- `ShellBranchW.BranchW.tailAlloc` is monotone in `c`, `n`, `n'`, `A`, `d`, `s`, `s'`, `β`,
`ℓ`. -/
@[gcongr] theorem ShellBranchW.BranchW.tailAlloc_mono'
    {c c₂ n n₂ n' n'₂ A A₂ d d₂ s s₂ s' s'₂ β β₂ ℓ ℓ₂ : ℕ} (hc : c ≤ c₂) (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hd : d ≤ d₂) (hs : s ≤ s₂) (hs' : s' ≤ s'₂) (hβ : β ≤ β₂)
    (hℓ : ℓ ≤ ℓ₂) :
    ShellBranchW.BranchW.tailAlloc c n n' A d s s' β ℓ ≤
      ShellBranchW.BranchW.tailAlloc c₂ n₂ n'₂ A₂ d₂ s₂ s'₂ β₂ ℓ₂ := by
  unfold ShellBranchW.BranchW.tailAlloc; gcongr

/-- `ShellBranchW.BranchW.midAlloc` is monotone in `c`, `n`, `n'`, `A`, `d`, `s`, `s'`, `β`, `ℓ`. -/
@[gcongr] theorem ShellBranchW.BranchW.midAlloc_mono
    {c c₂ n n₂ n' n'₂ A A₂ d d₂ s s₂ s' s'₂ β β₂ ℓ ℓ₂ : ℕ} (hc : c ≤ c₂) (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hd : d ≤ d₂) (hs : s ≤ s₂) (hs' : s' ≤ s'₂) (hβ : β ≤ β₂)
    (hℓ : ℓ ≤ ℓ₂) :
    ShellBranchW.BranchW.midAlloc c n n' A d s s' β ℓ ≤
      ShellBranchW.BranchW.midAlloc c₂ n₂ n'₂ A₂ d₂ s₂ s'₂ β₂ ℓ₂ := by
  unfold ShellBranchW.BranchW.midAlloc; gcongr

/-- `ShellBranchW.BranchW.alloc` is monotone in `c`, `n`, `n'`, `A`, `d`, `s`, `s'`, `β`, `ℓ`. -/
@[gcongr] theorem ShellBranchW.BranchW.alloc_mono
    {c c₂ n n₂ n' n'₂ A A₂ d d₂ s s₂ s' s'₂ β β₂ ℓ ℓ₂ : ℕ} (hc : c ≤ c₂) (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hd : d ≤ d₂) (hs : s ≤ s₂) (hs' : s' ≤ s'₂) (hβ : β ≤ β₂)
    (hℓ : ℓ ≤ ℓ₂) :
    ShellBranchW.BranchW.alloc c n n' A d s s' β ℓ ≤
      ShellBranchW.BranchW.alloc c₂ n₂ n'₂ A₂ d₂ s₂ s'₂ β₂ ℓ₂ := by
  unfold ShellBranchW.BranchW.alloc; gcongr

/-- `ShellBranchW.StarListsW.bodyTime` is monotone in `n`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellBranchW.StarListsW.bodyTime_mono {n n' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n')
    (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellBranchW.StarListsW.bodyTime n k ℓ L ≤ ShellBranchW.StarListsW.bodyTime n' k' ℓ' L' := by
  unfold ShellBranchW.StarListsW.bodyTime; gcongr

/-- `ShellBranchW.StarListsW.time` is monotone in `n`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem ShellBranchW.StarListsW.time_mono {n n' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n')
    (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellBranchW.StarListsW.time n k ℓ L ≤ ShellBranchW.StarListsW.time n' k' ℓ' L' := by
  unfold ShellBranchW.StarListsW.time; gcongr

/-- `ShellBranchW.CutCoreW.time` is monotone in `c`, `n`, `k`, `d`, `s`, `β`, `ℓ`, `L`. -/
@[gcongr] theorem ShellBranchW.CutCoreW.time_mono {c c' n n' k k' d d' s s' β β' ℓ ℓ' L L' : ℕ}
    (hc : c ≤ c') (hn : n ≤ n') (hk : k ≤ k') (hd : d ≤ d') (hs : s ≤ s') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    ShellBranchW.CutCoreW.time c n k d s β ℓ L ≤
      ShellBranchW.CutCoreW.time c' n' k' d' s' β' ℓ' L' := by
  unfold ShellBranchW.CutCoreW.time; gcongr

/-- `ShellBranchW.BranchW.tailTime` is monotone in `c`, `n`, `n'`, `A`, `d`, `s`, `s'`, `β`, `ℓ`. -/
@[gcongr] theorem ShellBranchW.BranchW.tailTime_mono'
    {c c₂ n n₂ n' n'₂ A A₂ d d₂ s s₂ s' s'₂ β β₂ ℓ ℓ₂ : ℕ} (hc : c ≤ c₂) (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hd : d ≤ d₂) (hs : s ≤ s₂) (hs' : s' ≤ s'₂) (hβ : β ≤ β₂)
    (hℓ : ℓ ≤ ℓ₂) :
    ShellBranchW.BranchW.tailTime c n n' A d s s' β ℓ ≤
      ShellBranchW.BranchW.tailTime c₂ n₂ n'₂ A₂ d₂ s₂ s'₂ β₂ ℓ₂ := by
  unfold ShellBranchW.BranchW.tailTime; gcongr

/-- `ShellBranchW.BranchW.midTime` is monotone in `c`, `n`, `n'`, `A`, `d`, `s`, `s'`, `β`, `ℓ`. -/
@[gcongr] theorem ShellBranchW.BranchW.midTime_mono
    {c c₂ n n₂ n' n'₂ A A₂ d d₂ s s₂ s' s'₂ β β₂ ℓ ℓ₂ : ℕ} (hc : c ≤ c₂) (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hd : d ≤ d₂) (hs : s ≤ s₂) (hs' : s' ≤ s'₂) (hβ : β ≤ β₂)
    (hℓ : ℓ ≤ ℓ₂) :
    ShellBranchW.BranchW.midTime c n n' A d s s' β ℓ ≤
      ShellBranchW.BranchW.midTime c₂ n₂ n'₂ A₂ d₂ s₂ s'₂ β₂ ℓ₂ := by
  unfold ShellBranchW.BranchW.midTime; gcongr

/-- `ShellBranchW.GateW.time` is monotone in `A`, `D`. -/
@[gcongr] theorem ShellBranchW.GateW.time_mono {A A' D D' : ℕ} (hA : A ≤ A') (hD : D ≤ D') :
    ShellBranchW.GateW.time A D ≤ ShellBranchW.GateW.time A' D' := by
  unfold ShellBranchW.GateW.time; gcongr

/-- `ShellBranchW.BranchW.time` is monotone in `c`, `n`, `n'`, `A`, `d`, `s`, `s'`, `β`, `ℓ`,
`D`. -/
@[gcongr] theorem ShellBranchW.BranchW.time_mono
    {c c₂ n n₂ n' n'₂ A A₂ d d₂ s s₂ s' s'₂ β β₂ ℓ ℓ₂ D D₂ : ℕ} (hc : c ≤ c₂) (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hd : d ≤ d₂) (hs : s ≤ s₂) (hs' : s' ≤ s'₂) (hβ : β ≤ β₂)
    (hℓ : ℓ ≤ ℓ₂) (hD : D ≤ D₂) :
    ShellBranchW.BranchW.time c n n' A d s s' β ℓ D ≤
      ShellBranchW.BranchW.time c₂ n₂ n'₂ A₂ d₂ s₂ s'₂ β₂ ℓ₂ D₂ := by
  unfold ShellBranchW.BranchW.time; gcongr

/-- `ShellBranchW.StarCutW.alloc` is monotone in `c`, `n`, `k`, `d`, `s`, `β`, `ℓ`. -/
@[gcongr] theorem ShellBranchW.StarCutW.alloc_mono {c c' n n' k k' d d' s s' β β' ℓ ℓ' : ℕ}
    (hc : c ≤ c') (hn : n ≤ n') (hk : k ≤ k') (hd : d ≤ d') (hs : s ≤ s') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    ShellBranchW.StarCutW.alloc c n k d s β ℓ ≤
      ShellBranchW.StarCutW.alloc c' n' k' d' s' β' ℓ' := by
  unfold ShellBranchW.StarCutW.alloc; gcongr

/-- `ShellBranchW.StarCutW.time` is monotone in `c`, `n`, `k`, `d`, `s`, `β`, `ℓ`. -/
@[gcongr] theorem ShellBranchW.StarCutW.time_mono {c c' n n' k k' d d' s s' β β' ℓ ℓ' : ℕ}
    (hc : c ≤ c') (hn : n ≤ n') (hk : k ≤ k') (hd : d ≤ d') (hs : s ≤ s') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    ShellBranchW.StarCutW.time c n k d s β ℓ ≤ ShellBranchW.StarCutW.time c' n' k' d' s' β' ℓ' := by
  unfold ShellBranchW.StarCutW.time; gcongr

/-! ### `WordRAM/Shell/GramGraph.lean` -/

/-- `GramColorsW.alloc` is monotone in `A`, `A'`. -/
@[gcongr] theorem GramColorsW.alloc_mono {A A₂ A' A'₂ : ℕ} (hA : A ≤ A₂) (hA' : A' ≤ A'₂) :
    GramColorsW.alloc A A' ≤ GramColorsW.alloc A₂ A'₂ := by
  unfold GramColorsW.alloc; gcongr

/-- `GramGraphW.gsize` is monotone in `A`. -/
@[gcongr] theorem GramGraphW.gsize_mono {A A' : ℕ} (hA : A ≤ A') :
    GramGraphW.gsize A ≤ GramGraphW.gsize A' := by
  unfold GramGraphW.gsize; gcongr

/-- `IndivSearchW.area` is monotone in `A`. -/
@[gcongr] theorem IndivSearchW.area_mono {A A' : ℕ} (hA : A ≤ A') :
    IndivSearchW.area A ≤ IndivSearchW.area A' := by
  unfold IndivSearchW.area; gcongr

/-- `GramQueryW.callBound` is monotone in `A`. -/
@[gcongr] theorem GramQueryW.callBound_mono {O : Algorithm.GraphIsoOracle} {C : GraphIsoCode O}
    {A A' : ℕ} (hA : A ≤ A') :
    GramQueryW.callBound C A ≤ GramQueryW.callBound C A' := by
  unfold GramQueryW.callBound; gcongr

/-- `AutGensW.alloc` is monotone in `A`. -/
@[gcongr] theorem AutGensW.alloc_mono {O : Algorithm.GraphIsoOracle} {C : GraphIsoCode O} {A A' : ℕ}
    (hA : A ≤ A') :
    AutGensW.alloc C A ≤ AutGensW.alloc C A' := by
  unfold AutGensW.alloc; gcongr

/-- `RatEqW.time` is monotone in `l₁`, `l₂`. -/
@[gcongr] theorem RatEqW.time_mono {l₁ l₁' l₂ l₂' : ℕ} (hl₁ : l₁ ≤ l₁') (hl₂ : l₂ ≤ l₂') :
    RatEqW.time l₁ l₂ ≤ RatEqW.time l₁' l₂' := by
  unfold RatEqW.time; gcongr

/-- `GramColorsW.eqTime` is monotone in `ℓ`. -/
@[gcongr] theorem GramColorsW.eqTime_mono {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') :
    GramColorsW.eqTime ℓ ≤ GramColorsW.eqTime ℓ' := by
  unfold GramColorsW.eqTime; gcongr

/-- `GramColorsW.time` is monotone in `A`, `A'`, `ℓ`. -/
@[gcongr] theorem GramColorsW.time_mono {A A₂ A' A'₂ ℓ ℓ₂ : ℕ} (hA : A ≤ A₂) (hA' : A' ≤ A'₂)
    (hℓ : ℓ ≤ ℓ₂) :
    GramColorsW.time A A' ℓ ≤ GramColorsW.time A₂ A'₂ ℓ₂ := by
  unfold GramColorsW.time; gcongr

/-- `GramGraphW.time` is monotone in `A`. -/
@[gcongr] theorem GramGraphW.time_mono {A A' : ℕ} (hA : A ≤ A') :
    GramGraphW.time A ≤ GramGraphW.time A' := by
  unfold GramGraphW.time; gcongr

/-- `IndivSearchW.frontTime` is monotone in `A`. -/
@[gcongr] theorem IndivSearchW.frontTime_mono {A A' : ℕ} (hA : A ≤ A') :
    IndivSearchW.frontTime A ≤ IndivSearchW.frontTime A' := by
  unfold IndivSearchW.frontTime; gcongr

/-- `GramQueryW.time` is monotone in `A`. -/
@[gcongr] theorem GramQueryW.time_mono {O : Algorithm.GraphIsoOracle} {C : GraphIsoCode O}
    {A A' : ℕ} (hA : A ≤ A') :
    GramQueryW.time C A ≤ GramQueryW.time C A' := by
  unfold GramQueryW.time; gcongr

/-- `IndivSearchW.initTime` is monotone in `A`. -/
@[gcongr] theorem IndivSearchW.initTime_mono {O : Algorithm.GraphIsoOracle} {C : GraphIsoCode O}
    {d : Bool} {A A' : ℕ} (hA : A ≤ A') :
    IndivSearchW.initTime C A d ≤ IndivSearchW.initTime C A' d := by
  unfold IndivSearchW.initTime
  split_ifs
  · gcongr
  · exact le_rfl

/-- `IndivSearchW.levelTime` is monotone in `A`. -/
@[gcongr] theorem IndivSearchW.levelTime_mono {O : Algorithm.GraphIsoOracle} {C : GraphIsoCode O}
    {A A' : ℕ} (hA : A ≤ A') :
    IndivSearchW.levelTime C A ≤ IndivSearchW.levelTime C A' := by
  unfold IndivSearchW.levelTime; gcongr

/-- `IndivSearchW.time` is monotone in `A`. -/
@[gcongr] theorem IndivSearchW.time_mono {O : Algorithm.GraphIsoOracle} {C : GraphIsoCode O}
    {d : Bool} {A A' : ℕ} (hA : A ≤ A') :
    IndivSearchW.time C A d ≤ IndivSearchW.time C A' d := by
  unfold IndivSearchW.time; gcongr

/-- `AutRepW.time` is monotone in `A`. -/
@[gcongr] theorem AutRepW.time_mono {O : Algorithm.GraphIsoOracle} {C : GraphIsoCode O} {A A' : ℕ}
    (hA : A ≤ A') :
    AutRepW.time C A ≤ AutRepW.time C A' := by
  unfold AutRepW.time; gcongr

/-- `AutGensW.time` is monotone in `A`, `ℓ`. -/
@[gcongr] theorem AutGensW.time_mono {O : Algorithm.GraphIsoOracle} {C : GraphIsoCode O}
    {A A' ℓ ℓ' : ℕ} (hA : A ≤ A') (hℓ : ℓ ≤ ℓ') :
    AutGensW.time C A ℓ ≤ AutGensW.time C A' ℓ' := by
  unfold AutGensW.time; gcongr

/-- `IndivSearchW.alloc` is monotone in `A`. -/
@[gcongr] theorem IndivSearchW.alloc_mono {O : Algorithm.GraphIsoOracle} {C : GraphIsoCode O}
    {A A' : ℕ} (hA : A ≤ A') :
    IndivSearchW.alloc C A ≤ IndivSearchW.alloc C A' := by
  unfold IndivSearchW.alloc; gcongr

/-- `AutRepW.alloc` is monotone in `A`. -/
@[gcongr] theorem AutRepW.alloc_mono {O : Algorithm.GraphIsoOracle} {C : GraphIsoCode O} {A A' : ℕ}
    (hA : A ≤ A') :
    AutRepW.alloc C A ≤ AutRepW.alloc C A' := by
  unfold AutRepW.alloc; gcongr

/-- `FindIsoW.alloc` is monotone in `A`, `A'`. -/
@[gcongr] theorem FindIsoW.alloc_mono {O : Algorithm.GraphIsoOracle} {C : GraphIsoCode O}
    {A A₂ A' A'₂ : ℕ} (hA : A ≤ A₂) (hA' : A' ≤ A'₂) :
    FindIsoW.alloc C A A' ≤ FindIsoW.alloc C A₂ A'₂ := by
  unfold FindIsoW.alloc; gcongr

/-- `FindIsoW.time` is monotone in `A`, `ℓ`. -/
@[gcongr] theorem FindIsoW.time_mono {O : Algorithm.GraphIsoOracle} {C : GraphIsoCode O}
    {A A' ℓ ℓ' : ℕ} (hA : A ≤ A') (hℓ : ℓ ≤ ℓ') :
    FindIsoW.time C A ℓ ≤ FindIsoW.time C A' ℓ' := by
  unfold FindIsoW.time; gcongr

/-- `GramTransporterW.alloc` is monotone in `A`, `A'`. -/
@[gcongr] theorem GramTransporterW.alloc_mono {O : Algorithm.GraphIsoOracle} {C : GraphIsoCode O}
    {A A₂ A' A'₂ : ℕ} (hA : A ≤ A₂) (hA' : A' ≤ A'₂) :
    GramTransporterW.alloc C A A' ≤ GramTransporterW.alloc C A₂ A'₂ := by
  unfold GramTransporterW.alloc; gcongr

/-- `GramTransporterW.polyTime` is monotone in `A`, `ℓ`. -/
@[gcongr] theorem GramTransporterW.polyTime_mono {A A' ℓ ℓ' : ℕ} (hA : A ≤ A') (hℓ : ℓ ≤ ℓ') :
    GramTransporterW.polyTime A ℓ ≤ GramTransporterW.polyTime A' ℓ' := by
  unfold GramTransporterW.polyTime; gcongr

/-- `GramTransporterW.time` is monotone in `A`, `ℓ`. -/
@[gcongr] theorem GramTransporterW.time_mono {O : Algorithm.GraphIsoOracle} {C : GraphIsoCode O}
    {A A' ℓ ℓ' : ℕ} (hA : A ≤ A') (hℓ : ℓ ≤ ℓ') :
    GramTransporterW.time C A ℓ ≤ GramTransporterW.time C A' ℓ' := by
  unfold GramTransporterW.time; gcongr

/-! ### `WordRAM/Groups/Orbit.lean` -/

/-- `OrbitTransversalW.entryAlloc` is monotone in `N`. -/
@[gcongr] theorem OrbitTransversalW.entryAlloc_mono {N N' : ℕ} (hN : N ≤ N') :
    OrbitTransversalW.entryAlloc N ≤ OrbitTransversalW.entryAlloc N' := by
  unfold OrbitTransversalW.entryAlloc; gcongr

/-- `OrbitTransversalW.alloc` is monotone in `N`. -/
@[gcongr] theorem OrbitTransversalW.alloc_mono {N N' : ℕ} (hN : N ≤ N') :
    OrbitTransversalW.alloc N ≤ OrbitTransversalW.alloc N' := by
  unfold OrbitTransversalW.alloc; gcongr

/-- `OrbitTransversalW.newTime` is monotone in `N`. -/
@[gcongr] theorem OrbitTransversalW.newTime_mono {N N' : ℕ} (hN : N ≤ N') :
    OrbitTransversalW.newTime N ≤ OrbitTransversalW.newTime N' := by
  unfold OrbitTransversalW.newTime; gcongr

/-- `OrbitTransversalW.taskTime` is monotone in `N`. -/
@[gcongr] theorem OrbitTransversalW.taskTime_mono {N N' : ℕ} (hN : N ≤ N') :
    OrbitTransversalW.taskTime N ≤ OrbitTransversalW.taskTime N' := by
  unfold OrbitTransversalW.taskTime; gcongr

/-- `OrbitTransversalW.entryTime` is monotone in `N`, `s`. -/
@[gcongr] theorem OrbitTransversalW.entryTime_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    OrbitTransversalW.entryTime N s ≤ OrbitTransversalW.entryTime N' s' := by
  unfold OrbitTransversalW.entryTime; gcongr

/-- `OrbitTransversalW.time` is monotone in `N`, `s`. -/
@[gcongr] theorem OrbitTransversalW.time_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    OrbitTransversalW.time N s ≤ OrbitTransversalW.time N' s' := by
  unfold OrbitTransversalW.time; gcongr

/-- `PruneW.alloc` is monotone in `N`, `m`. -/
@[gcongr] theorem PruneW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' m m' : ℕ} (hN : N ≤ N') (hm : m ≤ m') :
    PruneW.alloc C N m ≤ PruneW.alloc C N' m' := by
  unfold PruneW.alloc; gcongr

/-- `PruneW.bodyTime` is monotone in `N`, `m`. -/
@[gcongr] theorem PruneW.bodyTime_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' m m' : ℕ} (hN : N ≤ N') (hm : m ≤ m') :
    PruneW.bodyTime C N m ≤ PruneW.bodyTime C N' m' := by
  unfold PruneW.bodyTime; gcongr

/-- `PruneW.time` is monotone in `N`, `m`. -/
@[gcongr] theorem PruneW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' m m' : ℕ} (hN : N ≤ N') (hm : m ≤ m') :
    PruneW.time C N m ≤ PruneW.time C N' m' := by
  unfold PruneW.time; gcongr

/-- `SLPInvW.alloc` is monotone in `lp`. -/
@[gcongr] theorem SLPInvW.alloc_mono {lp lp' : ℕ} (hlp : lp ≤ lp') :
    SLPInvW.alloc lp ≤ SLPInvW.alloc lp' := by
  unfold SLPInvW.alloc; gcongr

/-- `SLPInvW.time` is monotone in `lp`. -/
@[gcongr] theorem SLPInvW.time_mono {lp lp' : ℕ} (hlp : lp ≤ lp') :
    SLPInvW.time lp ≤ SLPInvW.time lp' := by
  unfold SLPInvW.time; gcongr

/-- `SLPMulW.alloc` is monotone in `lp`, `lq`. -/
@[gcongr] theorem SLPMulW.alloc_mono {lp lp' lq lq' : ℕ} (hlp : lp ≤ lp') (hlq : lq ≤ lq') :
    SLPMulW.alloc lp lq ≤ SLPMulW.alloc lp' lq' := by
  unfold SLPMulW.alloc; gcongr

/-- `SLPMulW.time` is monotone in `lp`, `lq`. -/
@[gcongr] theorem SLPMulW.time_mono {lp lp' lq lq' : ℕ} (hlp : lp ≤ lp') (hlq : lq ≤ lq') :
    SLPMulW.time lp lq ≤ SLPMulW.time lp' lq' := by
  unfold SLPMulW.time; gcongr

/-- `SLPShiftW.time` is monotone in `n`. -/
@[gcongr] theorem SLPShiftW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    SLPShiftW.time n ≤ SLPShiftW.time n' := by
  unfold SLPShiftW.time; gcongr

/-- `SchreierW.genAlloc` is monotone in `N`. -/
@[gcongr] theorem SchreierW.genAlloc_mono {N N' : ℕ} (hN : N ≤ N') :
    SchreierW.genAlloc N ≤ SchreierW.genAlloc N' := by
  unfold SchreierW.genAlloc; gcongr

/-- `SchreierW.alloc` is monotone in `N`, `s`. -/
@[gcongr] theorem SchreierW.alloc_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    SchreierW.alloc N s ≤ SchreierW.alloc N' s' := by
  unfold SchreierW.alloc; gcongr

/-- `SchreierW.progTime` is monotone in `N`. -/
@[gcongr] theorem SchreierW.progTime_mono {N N' : ℕ} (hN : N ≤ N') :
    SchreierW.progTime N ≤ SchreierW.progTime N' := by
  unfold SchreierW.progTime; gcongr

/-- `SchreierW.permTime` is monotone in `N`. -/
@[gcongr] theorem SchreierW.permTime_mono {N N' : ℕ} (hN : N ≤ N') :
    SchreierW.permTime N ≤ SchreierW.permTime N' := by
  unfold SchreierW.permTime; gcongr

/-- `SchreierW.genTime` is monotone in `N`. -/
@[gcongr] theorem SchreierW.genTime_mono {N N' : ℕ} (hN : N ≤ N') :
    SchreierW.genTime N ≤ SchreierW.genTime N' := by
  unfold SchreierW.genTime; gcongr

/-- `SchreierW.entryTime` is monotone in `N`, `s`. -/
@[gcongr] theorem SchreierW.entryTime_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    SchreierW.entryTime N s ≤ SchreierW.entryTime N' s' := by
  unfold SchreierW.entryTime; gcongr

/-- `SchreierW.permAlloc` is monotone in `N`. -/
@[gcongr] theorem SchreierW.permAlloc_mono {N N' : ℕ} (hN : N ≤ N') :
    SchreierW.permAlloc N ≤ SchreierW.permAlloc N' := by
  unfold SchreierW.permAlloc; gcongr

/-- `SchreierW.progAlloc` is monotone in `N`. -/
@[gcongr] theorem SchreierW.progAlloc_mono {N N' : ℕ} (hN : N ≤ N') :
    SchreierW.progAlloc N ≤ SchreierW.progAlloc N' := by
  unfold SchreierW.progAlloc; gcongr

/-- `SchreierW.time` is monotone in `N`, `s`. -/
@[gcongr] theorem SchreierW.time_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    SchreierW.time N s ≤ SchreierW.time N' s' := by
  unfold SchreierW.time; gcongr

/-! ### `WordRAM/Groups/SocleFactors.lean` -/

/-- `PermListAppendW.time` is monotone in `la`, `lb`. -/
@[gcongr] theorem PermListAppendW.time_mono {la la' lb lb' : ℕ} (hla : la ≤ la') (hlb : lb ≤ lb') :
    PermListAppendW.time la lb ≤ PermListAppendW.time la' lb' := by
  unfold PermListAppendW.time; gcongr

/-- `SocleFactorsW.iterTimeBound` is monotone in `N`, `g`, `r`, `B`. -/
@[gcongr] theorem SocleFactorsW.iterTimeBound_mono {O11 : Algorithm.QuotientChiefSeriesOracle}
    {O6 : Algorithm.QuotientCentralizerOracle} {C11 : QuotientChiefSeriesCode O11}
    {C6 : QuotientCentralizerCode O6} {N N' g g' r r' B B' : ℕ} (hN : N ≤ N') (hg : g ≤ g')
    (hr : r ≤ r') (hB : B ≤ B') :
    SocleFactorsW.iterTimeBound C11 C6 N g r B ≤
      SocleFactorsW.iterTimeBound C11 C6 N' g' r' B' := by
  unfold SocleFactorsW.iterTimeBound; gcongr

/-- `SocleFactorsW.loopAlloc` is monotone in the fuel. -/
@[gcongr] theorem SocleFactorsW.loopAlloc_mono {O11 : Algorithm.QuotientChiefSeriesOracle}
    {O6 : Algorithm.QuotientCentralizerOracle} {N : ℕ} {C11 : QuotientChiefSeriesCode O11}
    {C6 : QuotientCentralizerCode O6} {gG gR gP : List (Equiv.Perm (Fin N))} {k k' : ℕ}
    (hk : k ≤ k') :
    SocleFactorsW.loopAlloc C11 C6 gG gR k gP ≤ SocleFactorsW.loopAlloc C11 C6 gG gR k' gP := by
  have step : ∀ k (gP : List (Equiv.Perm (Fin N))),
      SocleFactorsW.loopAlloc C11 C6 gG gR k gP ≤
        SocleFactorsW.loopAlloc C11 C6 gG gR (k + 1) gP := by
    intro k
    induction k with
    | zero => intro gP; simp only [SocleFactorsW.loopAlloc]; omega
    | succ k ih =>
      intro gP
      simp only [SocleFactorsW.loopAlloc]
      rcases (O11.run (gP ++ gR) gR).head? with _ | gT
      · exact le_rfl
      · exact Nat.add_le_add_left (Nat.add_le_add_left (ih _) _) _
  exact monotone_nat_of_le_succ (f := fun k => SocleFactorsW.loopAlloc C11 C6 gG gR k gP)
    (fun k => step k gP) hk

/-- `SocleFactorsW.loopTime` is monotone in the fuel. -/
@[gcongr] theorem SocleFactorsW.loopTime_mono {O11 : Algorithm.QuotientChiefSeriesOracle}
    {O6 : Algorithm.QuotientCentralizerOracle} {N : ℕ} {C11 : QuotientChiefSeriesCode O11}
    {C6 : QuotientCentralizerCode O6} {gG gR gP : List (Equiv.Perm (Fin N))} {k k' : ℕ}
    (hk : k ≤ k') :
    SocleFactorsW.loopTime C11 C6 gG gR k gP ≤ SocleFactorsW.loopTime C11 C6 gG gR k' gP := by
  have step : ∀ k (gP : List (Equiv.Perm (Fin N))),
      SocleFactorsW.loopTime C11 C6 gG gR k gP ≤
        SocleFactorsW.loopTime C11 C6 gG gR (k + 1) gP := by
    intro k
    induction k with
    | zero => intro gP; simp only [SocleFactorsW.loopTime]; omega
    | succ k ih =>
      intro gP
      simp only [SocleFactorsW.loopTime]
      rcases (O11.run (gP ++ gR) gR).head? with _ | gT
      · exact le_rfl
      · exact Nat.add_le_add_left (Nat.add_le_add_left (ih _) _) _
  exact monotone_nat_of_le_succ (f := fun k => SocleFactorsW.loopTime C11 C6 gG gR k gP)
    (fun k => step k gP) hk

/-- `SocleFactorsW.prodBound` is monotone in `N`, `g`, `r` and the number of iterations (the
existing `SocleFactorsW.prodBound_mono` varies only the number of iterations). -/
@[gcongr] theorem SocleFactorsW.prodBound_mono' {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {C15 : QuotientSocleCode O15} {C11 : QuotientChiefSeriesCode O11}
    {C6 : QuotientCentralizerCode O6} {N N' g g' r r' i i' : ℕ} (hN : N ≤ N') (hg : g ≤ g')
    (hr : r ≤ r') (hi : i ≤ i') :
    SocleFactorsW.prodBound C15 C11 C6 N g r i ≤
      SocleFactorsW.prodBound C15 C11 C6 N' g' r' i' := by
  have key : ∀ j, SocleFactorsW.prodBound C15 C11 C6 N g r j ≤
      SocleFactorsW.prodBound C15 C11 C6 N' g' r' j := by
    intro j
    induction j with
    | zero => simp only [SocleFactorsW.prodBound]; gcongr
    | succ j ih => simp only [SocleFactorsW.prodBound]; gcongr
  exact (key i).trans (SocleFactorsW.prodBound_mono N' g' r' hi)


/-! ### `WordRAM/Groups/Order.lean` -/

/-- `OrderW.iterAlloc` is monotone in `N`. -/
@[gcongr] theorem OrderW.iterAlloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' : ℕ} (hN : N ≤ N') :
    OrderW.iterAlloc C N ≤ OrderW.iterAlloc C N' := by
  unfold OrderW.iterAlloc; gcongr

/-- `OrderW.alloc` is monotone in `N`, `s`. -/
@[gcongr] theorem OrderW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    OrderW.alloc C N s ≤ OrderW.alloc C N' s' := by
  unfold OrderW.alloc; gcongr

attribute [gcongr] IsAltTestW.factIterAlloc_mono

/-- `IsAltTestW.alloc` is monotone in `N`, `sX`, `sR`. -/
@[gcongr] theorem IsAltTestW.alloc_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {N N' sX sX' sR sR' : ℕ} (hN : N ≤ N') (hsX : sX ≤ sX')
    (hsR : sR ≤ sR') :
    IsAltTestW.alloc CM CQ N sX sR ≤ IsAltTestW.alloc CM CQ N' sX' sR' := by
  unfold IsAltTestW.alloc; gcongr

attribute [gcongr] IsAltTestW.factIterTime_mono

/-- `PermProgToListW.time` is monotone in `n`. -/
@[gcongr] theorem PermProgToListW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    PermProgToListW.time n ≤ PermProgToListW.time n' := by
  unfold PermProgToListW.time; gcongr

/-- `OrderW.iterTime` is monotone in `N`. -/
@[gcongr] theorem OrderW.iterTime_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' : ℕ} (hN : N ≤ N') :
    OrderW.iterTime C N ≤ OrderW.iterTime C N' := by
  unfold OrderW.iterTime; gcongr

/-- `OrderW.time` is monotone in `N`, `s`. -/
@[gcongr] theorem OrderW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    OrderW.time C N s ≤ OrderW.time C N' s' := by
  unfold OrderW.time; gcongr

/-- `IsAltTestW.time` is monotone in `N`, `sX`, `sR`. -/
@[gcongr] theorem IsAltTestW.time_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {N N' sX sX' sR sR' : ℕ} (hN : N ≤ N') (hsX : sX ≤ sX')
    (hsR : sR ≤ sR') :
    IsAltTestW.time CM CQ N sX sR ≤ IsAltTestW.time CM CQ N' sX' sR' := by
  unfold IsAltTestW.time; gcongr

/-! ### `WordRAM/Groups/AltFactors.lean` -/

/-- `AltFactorsW.altAllocBound` is monotone in `N`, `s`. -/
@[gcongr] theorem AltFactorsW.altAllocBound_mono' {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    AltFactorsW.altAllocBound CM CQ N s ≤ AltFactorsW.altAllocBound CM CQ N' s' := by
  unfold AltFactorsW.altAllocBound; gcongr

/-- `AltFactorsW.altIdxAlloc` is monotone in `N`, `k`, `L`. -/
@[gcongr] theorem AltFactorsW.altIdxAlloc_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {N N' k k' L L' : ℕ} (hN : N ≤ N') (hk : k ≤ k') (hL : L ≤ L') :
    AltFactorsW.altIdxAlloc CM CQ N k L ≤ AltFactorsW.altIdxAlloc CM CQ N' k' L' := by
  unfold AltFactorsW.altIdxAlloc; gcongr

/-- `AltFactorsW.altTestBound` is monotone in `N`, `s`. -/
@[gcongr] theorem AltFactorsW.altTestBound_mono' {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    AltFactorsW.altTestBound CM CQ N s ≤ AltFactorsW.altTestBound CM CQ N' s' := by
  unfold AltFactorsW.altTestBound; gcongr

/-- `AltFactorsW.altIterTime` is monotone in `N`, `L`. -/
@[gcongr] theorem AltFactorsW.altIterTime_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {N N' L L' : ℕ} (hN : N ≤ N') (hL : L ≤ L') :
    AltFactorsW.altIterTime CM CQ N L ≤ AltFactorsW.altIterTime CM CQ N' L' := by
  unfold AltFactorsW.altIterTime; gcongr

/-- `AltFactorsW.altIdxTime` is monotone in `N`, `k`, `L`. -/
@[gcongr] theorem AltFactorsW.altIdxTime_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {N N' k k' L L' : ℕ} (hN : N ≤ N') (hk : k ≤ k') (hL : L ≤ L') :
    AltFactorsW.altIdxTime CM CQ N k L ≤ AltFactorsW.altIdxTime CM CQ N' k' L' := by
  unfold AltFactorsW.altIdxTime; gcongr

/-- `ConjListW.alloc` is monotone in `N`, `n`. -/
@[gcongr] theorem ConjListW.alloc_mono {N N' n n' : ℕ} (hN : N ≤ N') (hn : n ≤ n') :
    ConjListW.alloc N n ≤ ConjListW.alloc N' n' := by
  unfold ConjListW.alloc; gcongr

/-- `AltFactorsW.outerAlloc` is monotone in `N`, `L`. -/
@[gcongr] theorem AltFactorsW.outerAlloc_mono {N N' L L' : ℕ} (hN : N ≤ N') (hL : L ≤ L') :
    AltFactorsW.outerAlloc N L ≤ AltFactorsW.outerAlloc N' L' := by
  unfold AltFactorsW.outerAlloc; gcongr

/-- `AltFactorsW.factorPermAlloc` is monotone in `N`, `k`, `L`. -/
@[gcongr] theorem AltFactorsW.factorPermAlloc_mono {OM : Algorithm.MembershipOracle}
    {CM : MembershipCode OM} {N N' k k' L L' : ℕ} (hN : N ≤ N') (hk : k ≤ k') (hL : L ≤ L') :
    AltFactorsW.factorPermAlloc CM N k L ≤ AltFactorsW.factorPermAlloc CM N' k' L' := by
  unfold AltFactorsW.factorPermAlloc; gcongr

/-- `ConjListW.time` is monotone in `N`, `n`. -/
@[gcongr] theorem ConjListW.time_mono {N N' n n' : ℕ} (hN : N ≤ N') (hn : n ≤ n') :
    ConjListW.time N n ≤ ConjListW.time N' n' := by
  unfold ConjListW.time; gcongr

/-- `AltFactorsW.memAllTime` is monotone in `N`, `a`, `b`. -/
@[gcongr] theorem AltFactorsW.memAllTime_mono' {OM : Algorithm.MembershipOracle}
    {CM : MembershipCode OM} {N N' a a' b b' : ℕ} (hN : N ≤ N') (ha : a ≤ a') (hb : b ≤ b') :
    AltFactorsW.memAllTime CM N a b ≤ AltFactorsW.memAllTime CM N' a' b' := by
  unfold AltFactorsW.memAllTime; gcongr

/-- `AltFactorsW.testTime` is monotone in `N`, `L`. -/
@[gcongr] theorem AltFactorsW.testTime_mono {OM : Algorithm.MembershipOracle}
    {CM : MembershipCode OM} {N N' L L' : ℕ} (hN : N ≤ N') (hL : L ≤ L') :
    AltFactorsW.testTime CM N L ≤ AltFactorsW.testTime CM N' L' := by
  unfold AltFactorsW.testTime; gcongr

/-- `AltFactorsW.innerTime` is monotone in `N`, `k`, `L`. -/
@[gcongr] theorem AltFactorsW.innerTime_mono {OM : Algorithm.MembershipOracle}
    {CM : MembershipCode OM} {N N' k k' L L' : ℕ} (hN : N ≤ N') (hk : k ≤ k') (hL : L ≤ L') :
    AltFactorsW.innerTime CM N k L ≤ AltFactorsW.innerTime CM N' k' L' := by
  unfold AltFactorsW.innerTime; gcongr

/-- `AltFactorsW.outerTime` is monotone in `N`, `k`, `L`. -/
@[gcongr] theorem AltFactorsW.outerTime_mono {OM : Algorithm.MembershipOracle}
    {CM : MembershipCode OM} {N N' k k' L L' : ℕ} (hN : N ≤ N') (hk : k ≤ k') (hL : L ≤ L') :
    AltFactorsW.outerTime CM N k L ≤ AltFactorsW.outerTime CM N' k' L' := by
  unfold AltFactorsW.outerTime; gcongr

/-- `AltFactorsW.factorPermTime` is monotone in `N`, `k`, `L`. -/
@[gcongr] theorem AltFactorsW.factorPermTime_mono {OM : Algorithm.MembershipOracle}
    {CM : MembershipCode OM} {N N' k k' L L' : ℕ} (hN : N ≤ N') (hk : k ≤ k') (hL : L ≤ L') :
    AltFactorsW.factorPermTime CM N k L ≤ AltFactorsW.factorPermTime CM N' k' L' := by
  unfold AltFactorsW.factorPermTime; gcongr

/-- `PermOfFunW.alloc` is monotone in `n`. -/
@[gcongr] theorem PermOfFunW.alloc_mono {n n' : ℕ} (hn : n ≤ n') :
    PermOfFunW.alloc n ≤ PermOfFunW.alloc n' := by
  unfold PermOfFunW.alloc; gcongr

/-- `PermOfFunW.time` is monotone in `n`. -/
@[gcongr] theorem PermOfFunW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    PermOfFunW.time n ≤ PermOfFunW.time n' := by
  unfold PermOfFunW.time; gcongr

/-! ### `WordRAM/Groups/Cosets.lean` -/

/-- `PermOf3ListW.alloc` is monotone in `m`, `d`. -/
@[gcongr] theorem PermOf3ListW.alloc_mono {m m' d d' : ℕ} (hm : m ≤ m') (hd : d ≤ d') :
    PermOf3ListW.alloc m d ≤ PermOf3ListW.alloc m' d' := by
  unfold PermOf3ListW.alloc; gcongr

/-- `MatMemW.alloc` is monotone in `m`, `d`. -/
@[gcongr] theorem MatMemW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {m m' d d' : ℕ} (hm : m ≤ m') (hd : d ≤ d') :
    MatMemW.alloc C m d ≤ MatMemW.alloc C m' d' := by
  unfold MatMemW.alloc; gcongr

/-- `PermOf3ListW.time` is monotone in `m`, `d`, `L`. -/
@[gcongr] theorem PermOf3ListW.time_mono {m m' d d' L L' : ℕ} (hm : m ≤ m') (hd : d ≤ d')
    (hL : L ≤ L') :
    PermOf3ListW.time m d L ≤ PermOf3ListW.time m' d' L' := by
  unfold PermOf3ListW.time; gcongr

/-- `MatMemW.time` is monotone in `m`, `d`, `L`. -/
@[gcongr] theorem MatMemW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {m m' d d' L L' : ℕ} (hm : m ≤ m') (hd : d ≤ d') (hL : L ≤ L') :
    MatMemW.time C m d L ≤ MatMemW.time C m' d' L' := by
  unfold MatMemW.time; gcongr

/-- `MatPruneW.alloc` is monotone in `m`, `d`. -/
@[gcongr] theorem MatPruneW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {m m' d d' : ℕ} (hm : m ≤ m') (hd : d ≤ d') :
    MatPruneW.alloc C m d ≤ MatPruneW.alloc C m' d' := by
  unfold MatPruneW.alloc; gcongr

/-- `MatPruneW.time` is monotone in `m`, `d`, `L`. -/
@[gcongr] theorem MatPruneW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {m m' d d' L L' : ℕ} (hm : m ≤ m') (hd : d ≤ d') (hL : L ≤ L') :
    MatPruneW.time C m d L ≤ MatPruneW.time C m' d' L' := by
  unfold MatPruneW.time; gcongr

/-- `PermOf3ListW.bodyTime` is monotone in `d`, `L`. -/
@[gcongr] theorem PermOf3ListW.bodyTime_mono {d d' L L' : ℕ} (hd : d ≤ d') (hL : L ≤ L') :
    PermOf3ListW.bodyTime d L ≤ PermOf3ListW.bodyTime d' L' := by
  unfold PermOf3ListW.bodyTime; gcongr

/-! ### `WordRAM/Groups/CosetRelGL.lean` -/

/-- `ColTableW.alloc` is monotone in `m`, `d`. -/
@[gcongr] theorem ColTableW.alloc_mono {m m' d d' : ℕ} (hm : m ≤ m') (hd : d ≤ d') :
    ColTableW.alloc m d ≤ ColTableW.alloc m' d' := by
  unfold ColTableW.alloc; gcongr

/-- `ColTableW.time` is monotone in `m`, `d`. -/
@[gcongr] theorem ColTableW.time_mono {m m' d d' : ℕ} (hm : m ≤ m') (hd : d ≤ d') :
    ColTableW.time m d ≤ ColTableW.time m' d' := by
  unfold ColTableW.time; gcongr

/-- `relSolBound` is monotone in `m`, `d`, `b`. -/
@[gcongr] theorem relSolBound_mono {m m' d d' b b' : ℕ} (hm : m ≤ m') (hd : d ≤ d') (hb : b ≤ b') :
    relSolBound m d b ≤ relSolBound m' d' b' := by
  unfold relSolBound; gcongr

/-- `relK` is monotone in `m`, `d`, `b`. -/
@[gcongr] theorem relK_mono {m m' d d' b b' : ℕ} (hm : m ≤ m') (hd : d ≤ d') (hb : b ≤ b') :
    relK m d b ≤ relK m' d' b' := by
  unfold relK; gcongr

/-- `SolveAllW.stepAlloc` is monotone in `m`, `d`, `b`. -/
@[gcongr] theorem SolveAllW.stepAlloc_mono {m m' d d' b b' : ℕ} (hm : m ≤ m') (hd : d ≤ d')
    (hb : b ≤ b') :
    SolveAllW.stepAlloc m d b ≤ SolveAllW.stepAlloc m' d' b' := by
  unfold SolveAllW.stepAlloc; gcongr

/-- `SolveAllW.alloc` is monotone in `m`, `d`, `b`. -/
@[gcongr] theorem SolveAllW.alloc_mono {m m' d d' b b' : ℕ} (hm : m ≤ m') (hd : d ≤ d')
    (hb : b ≤ b') :
    SolveAllW.alloc m d b ≤ SolveAllW.alloc m' d' b' := by
  unfold SolveAllW.alloc; gcongr

/-- `CoordsW.alloc` is monotone in `m`, `d`, `b`. -/
@[gcongr] theorem CoordsW.alloc_mono {m m' d d' b b' : ℕ} (hm : m ≤ m') (hd : d ≤ d')
    (hb : b ≤ b') :
    CoordsW.alloc m d b ≤ CoordsW.alloc m' d' b' := by
  unfold CoordsW.alloc; gcongr

/-- `SolveAllW.bodyTime` is monotone in `m`, `d`, `b`. -/
@[gcongr] theorem SolveAllW.bodyTime_mono {m m' d d' b b' : ℕ} (hm : m ≤ m') (hd : d ≤ d')
    (hb : b ≤ b') :
    SolveAllW.bodyTime m d b ≤ SolveAllW.bodyTime m' d' b' := by
  unfold SolveAllW.bodyTime; gcongr

/-- `SolveAllW.time` is monotone in `m`, `d`, `b`. -/
@[gcongr] theorem SolveAllW.time_mono {m m' d d' b b' : ℕ} (hm : m ≤ m') (hd : d ≤ d')
    (hb : b ≤ b') :
    SolveAllW.time m d b ≤ SolveAllW.time m' d' b' := by
  unfold SolveAllW.time; gcongr

/-- `CoordsW.time` is monotone in `m`, `d`, `b`. -/
@[gcongr] theorem CoordsW.time_mono {m m' d d' b b' : ℕ} (hm : m ≤ m') (hd : d ≤ d') (hb : b ≤ b') :
    CoordsW.time m d b ≤ CoordsW.time m' d' b' := by
  unfold CoordsW.time; gcongr

/-- `IntCheckW.alloc` is monotone in `d`. -/
@[gcongr] theorem IntCheckW.alloc_mono {d d' : ℕ} (hd : d ≤ d') :
    IntCheckW.alloc d ≤ IntCheckW.alloc d' := by
  unfold IntCheckW.alloc; gcongr

/-- `IntCheckW.time` is monotone in `d`. -/
@[gcongr] theorem IntCheckW.time_mono {d d' : ℕ} (hd : d ≤ d') :
    IntCheckW.time d ≤ IntCheckW.time d' := by
  unfold IntCheckW.time; gcongr

/-- `ProdCheckW.alloc` is monotone in `d`, `β`, `ℓ`. -/
@[gcongr] theorem ProdCheckW.alloc_mono {d d' β β' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    ProdCheckW.alloc d β ℓ ≤ ProdCheckW.alloc d' β' ℓ' := by
  unfold ProdCheckW.alloc; gcongr

/-- `ProdCheckW.time` is monotone in `d`, `β`, `ℓ`. -/
@[gcongr] theorem ProdCheckW.time_mono {d d' β β' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    ProdCheckW.time d β ℓ ≤ ProdCheckW.time d' β' ℓ' := by
  unfold ProdCheckW.time; gcongr

/-- `RelGLW.tail2Alloc` is monotone in `d`, `β`, `ℓ`. -/
@[gcongr] theorem RelGLW.tail2Alloc_mono {d d' β β' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    RelGLW.tail2Alloc d β ℓ ≤ RelGLW.tail2Alloc d' β' ℓ' := by
  unfold RelGLW.tail2Alloc; gcongr

/-- `RelGLW.alloc` is monotone in `m`, `d`, `b`. -/
@[gcongr] theorem RelGLW.alloc_mono {m m' d d' b b' : ℕ} (hm : m ≤ m') (hd : d ≤ d') (hb : b ≤ b') :
    RelGLW.alloc m d b ≤ RelGLW.alloc m' d' b' := by
  unfold RelGLW.alloc; gcongr

/-- `RelGLW.tail2Time` is monotone in `d`, `β`, `ℓ`. -/
@[gcongr] theorem RelGLW.tail2Time_mono {d d' β β' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    RelGLW.tail2Time d β ℓ ≤ RelGLW.tail2Time d' β' ℓ' := by
  unfold RelGLW.tail2Time; gcongr

/-- `RelGLW.time` is monotone in `m`, `d`, `b`. -/
@[gcongr] theorem RelGLW.time_mono {m m' d d' b b' : ℕ} (hm : m ≤ m') (hd : d ≤ d') (hb : b ≤ b') :
    RelGLW.time m d b ≤ RelGLW.time m' d' b' := by
  unfold RelGLW.time; gcongr

/-! ### `WordRAM/Groups/CosetMerge.lean` -/

/-- `MergeW.stepAlloc` is monotone in `m`, `d`, `b`, `G`, `N`. -/
@[gcongr] theorem MergeW.stepAlloc_mono {m m' d d' b b' G G' N N' : ℕ} (hm : m ≤ m') (hd : d ≤ d')
    (hb : b ≤ b') (hG : G ≤ G') (hN : N ≤ N') :
    MergeW.stepAlloc m d b G N ≤ MergeW.stepAlloc m' d' b' G' N' := by
  unfold MergeW.stepAlloc; gcongr

/-- `MergeW.alloc` is monotone in `m`, `d`, `b`, `G`, `N`. -/
@[gcongr] theorem MergeW.alloc_mono {O : Algorithm.MembershipOracle} {MC : MembershipCode O}
    {m m' d d' b b' G G' N N' : ℕ} (hm : m ≤ m') (hd : d ≤ d') (hb : b ≤ b') (hG : G ≤ G')
    (hN : N ≤ N') :
    MergeW.alloc MC m d b G N ≤ MergeW.alloc MC m' d' b' G' N' := by
  unfold MergeW.alloc; gcongr

/-- `MergeW.appendTime` is monotone in `l`, `l'`. -/
@[gcongr] theorem MergeW.appendTime_mono {l l₂ l' l'₂ : ℕ} (hl : l ≤ l₂) (hl' : l' ≤ l'₂) :
    MergeW.appendTime l l' ≤ MergeW.appendTime l₂ l'₂ := by
  unfold MergeW.appendTime; gcongr

/-- `MergeW.bodyTime` is monotone in `m`, `d`, `b`, `G`, `N`. -/
@[gcongr] theorem MergeW.bodyTime_mono {m m' d d' b b' G G' N N' : ℕ} (hm : m ≤ m') (hd : d ≤ d')
    (hb : b ≤ b') (hG : G ≤ G') (hN : N ≤ N') :
    MergeW.bodyTime m d b G N ≤ MergeW.bodyTime m' d' b' G' N' := by
  unfold MergeW.bodyTime; gcongr

/-- `MergeW.mainTime` is monotone in `m`, `d`, `b`, `G`, `N`, `L`. -/
@[gcongr] theorem MergeW.mainTime_mono {O : Algorithm.MembershipOracle} {MC : MembershipCode O}
    {m m' d d' b b' G G' N N' L L' : ℕ} (hm : m ≤ m') (hd : d ≤ d') (hb : b ≤ b') (hG : G ≤ G')
    (hN : N ≤ N') (hL : L ≤ L') :
    MergeW.mainTime MC m d b G N L ≤ MergeW.mainTime MC m' d' b' G' N' L' := by
  unfold MergeW.mainTime; gcongr

/-- `MergeW.time` is monotone in `m`, `d`, `b`, `G`, `N`, `L`. -/
@[gcongr] theorem MergeW.time_mono {O : Algorithm.MembershipOracle} {MC : MembershipCode O}
    {m m' d d' b b' G G' N N' L L' : ℕ} (hm : m ≤ m') (hd : d ≤ d') (hb : b ≤ b') (hG : G ≤ G')
    (hN : N ≤ N') (hL : L ≤ L') :
    MergeW.time MC m d b G N L ≤ MergeW.time MC m' d' b' G' N' L' := by
  unfold MergeW.time; gcongr

/-! ### `WordRAM/Groups/TupleTransporter.lean` -/

/-- `IntDotW.alloc` is monotone in `n`, `L₁`, `L₂`. -/
@[gcongr] theorem IntDotW.alloc_mono {n n' L₁ L₁' L₂ L₂' : ℕ} (hn : n ≤ n') (hL₁ : L₁ ≤ L₁')
    (hL₂ : L₂ ≤ L₂') :
    IntDotW.alloc n L₁ L₂ ≤ IntDotW.alloc n' L₁' L₂' := by
  unfold IntDotW.alloc; gcongr

/-- `MatVecW.alloc` is monotone in `d`, `L₁`, `L₂`. -/
@[gcongr] theorem MatVecW.alloc_mono {d d' L₁ L₁' L₂ L₂' : ℕ} (hd : d ≤ d') (hL₁ : L₁ ≤ L₁')
    (hL₂ : L₂ ≤ L₂') :
    MatVecW.alloc d L₁ L₂ ≤ MatVecW.alloc d' L₁' L₂' := by
  unfold MatVecW.alloc; gcongr

/-- `LiftIdxW.alloc` is monotone in `d`, `L`. -/
@[gcongr] theorem LiftIdxW.alloc_mono {d d' L L' : ℕ} (hd : d ≤ d') (hL : L ≤ L') :
    LiftIdxW.alloc d L ≤ LiftIdxW.alloc d' L' := by
  unfold LiftIdxW.alloc; gcongr

/-- `LiftPermW.alloc` is monotone in `d`, `L`. -/
@[gcongr] theorem LiftPermW.alloc_mono {d d' L L' : ℕ} (hd : d ≤ d') (hL : L ≤ L') :
    LiftPermW.alloc d L ≤ LiftPermW.alloc d' L' := by
  unfold LiftPermW.alloc; gcongr

/-- `SumPermW.alloc` is monotone in `N₁`, `N₂`. -/
@[gcongr] theorem SumPermW.alloc_mono {N₁ N₁' N₂ N₂' : ℕ} (hN₁ : N₁ ≤ N₁') (hN₂ : N₂ ≤ N₂') :
    SumPermW.alloc N₁ N₂ ≤ SumPermW.alloc N₁' N₂' := by
  unfold SumPermW.alloc; gcongr

/-- `CombW.alloc` is monotone in `d`, `L`. -/
@[gcongr] theorem CombW.alloc_mono {d d' L L' : ℕ} (hd : d ≤ d') (hL : L ≤ L') :
    CombW.alloc d L ≤ CombW.alloc d' L' := by
  unfold CombW.alloc; gcongr

/-- `CombListW.alloc` is monotone in `d`, `L`, `s`. -/
@[gcongr] theorem CombListW.alloc_mono {d d' L L' s s' : ℕ} (hd : d ≤ d') (hL : L ≤ L')
    (hs : s ≤ s') :
    CombListW.alloc d L s ≤ CombListW.alloc d' L' s' := by
  unfold CombListW.alloc; gcongr

/-- `IntDotW.bodyTime` is monotone in `L₁`, `L₂`, `K`. -/
@[gcongr] theorem IntDotW.bodyTime_mono {L₁ L₁' L₂ L₂' K K' : ℕ} (hL₁ : L₁ ≤ L₁') (hL₂ : L₂ ≤ L₂')
    (hK : K ≤ K') :
    IntDotW.bodyTime L₁ L₂ K ≤ IntDotW.bodyTime L₁' L₂' K' := by
  unfold IntDotW.bodyTime; gcongr

/-- `IntDotW.time` is monotone in `n`, `L₁`, `L₂`. -/
@[gcongr] theorem IntDotW.time_mono {n n' L₁ L₁' L₂ L₂' : ℕ} (hn : n ≤ n') (hL₁ : L₁ ≤ L₁')
    (hL₂ : L₂ ≤ L₂') :
    IntDotW.time n L₁ L₂ ≤ IntDotW.time n' L₁' L₂' := by
  unfold IntDotW.time; gcongr

/-- `MatVecW.time` is monotone in `d`, `L₁`, `L₂`. -/
@[gcongr] theorem MatVecW.time_mono {d d' L₁ L₁' L₂ L₂' : ℕ} (hd : d ≤ d') (hL₁ : L₁ ≤ L₁')
    (hL₂ : L₂ ≤ L₂') :
    MatVecW.time d L₁ L₂ ≤ MatVecW.time d' L₁' L₂' := by
  unfold MatVecW.time; gcongr

/-- `LiftIdxW.bitTime` is monotone in `la`. -/
@[gcongr] theorem LiftIdxW.bitTime_mono {la la' : ℕ} (hla : la ≤ la') :
    LiftIdxW.bitTime la ≤ LiftIdxW.bitTime la' := by
  unfold LiftIdxW.bitTime; gcongr

/-- `LiftIdxW.bodyTime` is monotone in `L`. -/
@[gcongr] theorem LiftIdxW.bodyTime_mono {L L' : ℕ} (hL : L ≤ L') :
    LiftIdxW.bodyTime L ≤ LiftIdxW.bodyTime L' := by
  unfold LiftIdxW.bodyTime; gcongr

/-- `LiftIdxW.time` is monotone in `d`, `L`. -/
@[gcongr] theorem LiftIdxW.time_mono {d d' L L' : ℕ} (hd : d ≤ d') (hL : L ≤ L') :
    LiftIdxW.time d L ≤ LiftIdxW.time d' L' := by
  unfold LiftIdxW.time; gcongr

/-- `LiftPermW.time` is monotone in `d`, `L`. -/
@[gcongr] theorem LiftPermW.time_mono {d d' L L' : ℕ} (hd : d ≤ d') (hL : L ≤ L') :
    LiftPermW.time d L ≤ LiftPermW.time d' L' := by
  unfold LiftPermW.time; gcongr

/-- `SumPermW.time` is monotone in `N₁`, `N₂`. -/
@[gcongr] theorem SumPermW.time_mono {N₁ N₁' N₂ N₂' : ℕ} (hN₁ : N₁ ≤ N₁') (hN₂ : N₂ ≤ N₂') :
    SumPermW.time N₁ N₂ ≤ SumPermW.time N₁' N₂' := by
  unfold SumPermW.time; gcongr

/-- `CombW.time` is monotone in `d`, `L`. -/
@[gcongr] theorem CombW.time_mono {d d' L L' : ℕ} (hd : d ≤ d') (hL : L ≤ L') :
    CombW.time d L ≤ CombW.time d' L' := by
  unfold CombW.time; gcongr

/-- `CombListW.time` is monotone in `d`, `L`, `s`. -/
@[gcongr] theorem CombListW.time_mono {d d' L L' s s' : ℕ} (hd : d ≤ d') (hL : L ≤ L')
    (hs : s ≤ s') :
    CombListW.time d L s ≤ CombListW.time d' L' s' := by
  unfold CombListW.time; gcongr

/-- `SearchW.alloc` is monotone in `d`, `L`, `s`. -/
@[gcongr] theorem SearchW.alloc_mono {d d' L L' s s' : ℕ} (hd : d ≤ d') (hL : L ≤ L')
    (hs : s ≤ s') :
    SearchW.alloc d L s ≤ SearchW.alloc d' L' s' := by
  unfold SearchW.alloc; gcongr

/-- `SearchW.time` is monotone in `d`, `L`, `s`. -/
@[gcongr] theorem SearchW.time_mono {d d' L L' s s' : ℕ} (hd : d ≤ d') (hL : L ≤ L') (hs : s ≤ s') :
    SearchW.time d L s ≤ SearchW.time d' L' s' := by
  unfold SearchW.time; gcongr

/-! ### `WordRAM/Machine/Driver.lean` -/

/-- `MachineDriver.transitionTime` is monotone in `gas`. -/
@[gcongr] theorem MachineDriver.transitionTime_mono {n : ℕ} {n' : ℕ} {R : CoRep n n'}
    {c : Algorithm.StepCo (Algorithm.Req n n') n n'} {T : TransitionCode R c} {w : ℕ}
    {cfg : Algorithm.Machine.Config c.σ n n'} {gas gas₂ : ℕ} (hgas : gas ≤ gas₂) :
    MachineDriver.transitionTime T w gas cfg ≤ MachineDriver.transitionTime T w gas₂ cfg := by
  unfold MachineDriver.transitionTime; gcongr

/-- `MachineDriver.alloc` is monotone in `gas`. -/
@[gcongr] theorem MachineDriver.alloc_mono {n : ℕ} {n' : ℕ} {R : CoRep n n'}
    {c : Algorithm.StepCo (Algorithm.Req n n') n n'} {T : TransitionCode R c} {w : ℕ}
    {cfg : Algorithm.Machine.Config c.σ n n'} {gas gas₂ : ℕ} (hgas : gas ≤ gas₂) :
    MachineDriver.alloc T w gas cfg ≤ MachineDriver.alloc T w gas₂ cfg := by
  unfold MachineDriver.alloc; gcongr

/-- `MachineDriver.prefixAlloc` is monotone in `j`. -/
@[gcongr] theorem MachineDriver.prefixAlloc_mono {n : ℕ} {n' : ℕ} {R : CoRep n n'}
    {c : Algorithm.StepCo (Algorithm.Req n n') n n'} {T : TransitionCode R c} {w : ℕ}
    {cfg : Algorithm.Machine.Config c.σ n n'} {j j₂ : ℕ} (hj : j ≤ j₂) :
    MachineDriver.prefixAlloc T w cfg j ≤ MachineDriver.prefixAlloc T w cfg j₂ := by
  unfold MachineDriver.prefixAlloc; gcongr

/-- `MachineDriver.time` is monotone in `gas`. -/
@[gcongr] theorem MachineDriver.time_mono {n : ℕ} {n' : ℕ} {R : CoRep n n'}
    {c : Algorithm.StepCo (Algorithm.Req n n') n n'} {T : TransitionCode R c} {w : ℕ}
    {cfg : Algorithm.Machine.Config c.σ n n'} {gas gas₂ : ℕ} (hgas : gas ≤ gas₂) :
    MachineDriver.time T w gas cfg ≤ MachineDriver.time T w gas₂ cfg := by
  unfold MachineDriver.time; gcongr

/-! ### `WordRAM/Machine/LatticeCo.lean` -/

/-- `LatticeCoW.relHt` is monotone in `m`, `r`, `H`. -/
@[gcongr] theorem LatticeCoW.relHt_mono {m m' r r' H H' : ℕ} (hm : m ≤ m') (hr : r ≤ r')
    (hH : H ≤ H') :
    LatticeCoW.relHt m r H ≤ LatticeCoW.relHt m' r' H' := by
  unfold LatticeCoW.relHt; gcongr

/-- `LatticeCoW.sqMinBits` is monotone in `m`, `r`, `H`. -/
@[gcongr] theorem LatticeCoW.sqMinBits_mono {m m' r r' H H' : ℕ} (hm : m ≤ m') (hr : r ≤ r')
    (hH : H ≤ H') :
    LatticeCoW.sqMinBits m r H ≤ LatticeCoW.sqMinBits m' r' H' := by
  unfold LatticeCoW.sqMinBits; gcongr

/-- `LatticeCoW.cmpPoly` is monotone in `m`, `r`, `H`, `m'`, `r'`, `H'`. -/
@[gcongr] theorem LatticeCoW.cmpPoly_mono {m m₂ r r₂ H H₂ m' m'₂ r' r'₂ H' H'₂ : ℕ} (hm : m ≤ m₂)
    (hr : r ≤ r₂) (hH : H ≤ H₂) (hm' : m' ≤ m'₂) (hr' : r' ≤ r'₂) (hH' : H' ≤ H'₂) :
    LatticeCoW.cmpPoly m r H m' r' H' ≤ LatticeCoW.cmpPoly m₂ r₂ H₂ m'₂ r'₂ H'₂ := by
  unfold LatticeCoW.cmpPoly; gcongr

/-- `LatticeCoW.quotPoly` is monotone in `c`, `m`, `k`, `r`, `H`. -/
@[gcongr] theorem LatticeCoW.quotPoly_mono {c c' m m' k k' r r' H H' : ℕ} (hc : c ≤ c')
    (hm : m ≤ m') (hk : k ≤ k') (hr : r ≤ r') (hH : H ≤ H') :
    LatticeCoW.quotPoly c m k r H ≤ LatticeCoW.quotPoly c' m' k' r' H' := by
  unfold LatticeCoW.quotPoly; gcongr

/-- `LatticeCoW.relCount` is monotone in `r`. -/
@[gcongr] theorem LatticeCoW.relCount_mono {r r' : ℕ} (hr : r ≤ r') :
    LatticeCoW.relCount r ≤ LatticeCoW.relCount r' := by
  unfold LatticeCoW.relCount; gcongr

/-- `LatticeCoW.shellSize` is monotone in `m`, `r`, `H`. -/
@[gcongr] theorem LatticeCoW.shellSize_mono {m m' r r' H H' : ℕ} (hm : m ≤ m') (hr : r ≤ r')
    (hH : H ≤ H') :
    LatticeCoW.shellSize m r H ≤ LatticeCoW.shellSize m' r' H' := by
  unfold LatticeCoW.shellSize; gcongr

/-- `LatticeCoW.sidePoly` is monotone in `c`, `m`, `r`, `H`. -/
@[gcongr] theorem LatticeCoW.sidePoly_mono {c c' m m' r r' H H' : ℕ} (hc : c ≤ c') (hm : m ≤ m')
    (hr : r ≤ r') (hH : H ≤ H') :
    LatticeCoW.sidePoly c m r H ≤ LatticeCoW.sidePoly c' m' r' H' := by
  unfold LatticeCoW.sidePoly; gcongr

/-! ### The payoff: the lattice-step bounds at uniform heights and ranks

`LatticeCoW.startTime_le` and `resumeTime_le` bound the transitions by `sidePoly`, `cmpPoly` and
`quotPoly` at the actual ranks `|B|`, at the actual shell sizes `|shellOf VO G B|` and at the
actual heights `sideH G B`, `quotH G B (shellOf VO G B)`. By the monotonicity lemmas above, the
same bounds hold at any uniform rank bound `r ≥ |B|`, the shell bound `relCount r = 2 (2^r − 1)`
and any uniform height `H ≥ sideH G B` (the projection height is then at most
`H + relHt n r H`). The contract bounds of [MV13] (`RelevantW.callBound`) stay at the actual call
arguments. -/

/-- The [MV13] contract bound of `RelevantW` at size bounds: for `|B| ≤ r` and
`intMatSize M ≤ S` for the integer realization `M` of `gramOf G B`,
`RelevantW.callBound C G B ≤ citedExpPolyBound C.c r S`. -/
theorem RelevantW.callBound_le_of_le {O : Algorithm.VoronoiOracle} (C : VoronoiCode O) {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Algorithm.Vec n)} {r S : ℕ} (hr : B.length ≤ r)
    (hS : intMatSize (Algorithm.gramRealize (Algorithm.gramOf G B)).M ≤ S) :
    RelevantW.callBound C G B ≤ citedExpPolyBound C.c r S := by
  unfold RelevantW.callBound
  gcongr

namespace LatticeCoW

open Algorithm

variable {n n' : ℕ} {R : CoRep n n'} {PF : PointFilter} {VO : VoronoiOracle}
  {O : SquareHNFOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The height `sideH` of a side is the height `htCall` of the call (`Cost/BlockHeights.lean`). -/
theorem sideH_eq_htCall {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (L : List (Vec m)) :
    sideH M L = htCall M L := rfl

/-- **One side at a uniform height**: for `H ≥ sideH M L`, the bound `sideTime` of one side is at
most `ShortestShellW.time` and `alloc` at the height `H` plus the integral basis of the shell. -/
theorem sideTime_le_of_le (CV : VoronoiCode VO) (CH : SquareHNFCode O) {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)} {H : ℕ} (hH : sideH M L ≤ H) :
    sideTime CV CH M L ≤ ShortestShellW.time CV M L H + ShortestShellW.alloc CV M L H +
      SpanBasisW.time CH (shellOf VO M L) + SpanBasisW.alloc CH (shellOf VO M L) + 30 := by
  unfold sideTime
  gcongr

/-- **A projected basis at a uniform height**: for `H ≥ quotH M L X`, the bound `quotCost` is at
most `ProjBasisW.time` and `alloc` at the height `H`. -/
theorem quotCost_le_of_le (CH : SquareHNFCode O) {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ}
    {L X : List (Vec m)} {H : ℕ} (hH : quotH M L X ≤ H) :
    quotCost CH M L X ≤ ProjBasisW.time CH M L X H + ProjBasisW.alloc CH M L X H := by
  unfold quotCost
  gcongr

/-- The shell of `L` has at most `relCount r = 2 (2^r − 1)` vectors for `|L| ≤ r`. -/
theorem length_shellOf_le_of_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)}
    (hM : M.PosDef) (hL : LinearIndependent ℚ L.get) {r : ℕ} (hr : L.length ≤ r) :
    (shellOf VO M L).length ≤ relCount r :=
  (length_shellOf_le_relCount hM hL).trans (relCount_mono hr)

/-- The projection height of `L` away from its shell at uniform bounds: for `|L| ≤ r` and
`sideH M L ≤ H`, `quotH M L (shellOf VO M L) ≤ H + relHt m r H`. -/
theorem quotH_shellOf_le_of_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)}
    (hM : M.PosDef) (hL : LinearIndependent ℚ L.get) {r H : ℕ} (hr : L.length ≤ r)
    (hH : sideH M L ≤ H) :
    quotH M L (shellOf VO M L) ≤ H + relHt m r H :=
  (quotH_shellOf_le hM hL).trans (Nat.add_le_add hH (relHt_mono le_rfl hr hH))

/-- **The projected bases of a level at a uniform height** (`ProjBasisW.time` and `alloc` at
`H + relHt n r H`): for independent `B`, `B'` with `|B| ≤ r`, `|B'| ≤ r'`, `sideH G B ≤ H` and
`sideH G' B' ≤ H'`. -/
theorem quotTime_le_of_le (CH : SquareHNFCode O) {B : List (Vec n)} {B' : List (Vec n')}
    (hG : G.PosDef) (hG' : G'.PosDef) (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) {r r' H H' : ℕ} (hr : B.length ≤ r)
    (hr' : B'.length ≤ r') (hH : sideH G B ≤ H) (hH' : sideH G' B' ≤ H') :
    quotTime VO CH G G' B B' ≤
      ProjBasisW.time CH G B (shellOf VO G B) (H + relHt n r H) +
        ProjBasisW.alloc CH G B (shellOf VO G B) (H + relHt n r H) +
      (ProjBasisW.time CH G' B' (shellOf VO G' B') (H' + relHt n' r' H') +
        ProjBasisW.alloc CH G' B' (shellOf VO G' B') (H' + relHt n' r' H')) + 30 := by
  unfold quotTime
  gcongr
  · exact quotCost_le_of_le CH (quotH_shellOf_le_of_le hG hB hr hH)
  · exact quotCost_le_of_le CH (quotH_shellOf_le_of_le hG' hB' hr' hH')

/-- **The explicit part of one side at uniform bounds**: for `|L| ≤ r` and `sideH M L ≤ H`,
`sideTime` is at most twice the [MV13] bound at the actual call argument plus `sidePoly` at the
rank bound `r` and the height `H`. -/
theorem sideTime_le_uniform (CV : VoronoiCode VO) (CH : SquareHNFCode O) {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)} (hM : M.PosDef)
    (hL : LinearIndependent ℚ L.get) {r H : ℕ} (hr : L.length ≤ r) (hH : sideH M L ≤ H) :
    sideTime CV CH M L ≤ 2 * RelevantW.callBound CV M L + sidePoly CH.c m r H :=
  (sideTime_le CV CH hM hL).trans (by gcongr)

/-- **The comparison of the squared minima at uniform bounds.** -/
theorem cmpCost_le_uniform {m m' : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)}
    {M' : Matrix (Fin m') (Fin m') ℚ} {L' : List (Vec m')} (hM : M.PosDef)
    (hL : LinearIndependent ℚ L.get) (hM' : M'.PosDef) (hL' : LinearIndependent ℚ L'.get)
    {r r' H H' : ℕ} (hr : L.length ≤ r) (hr' : L'.length ≤ r') (hH : sideH M L ≤ H)
    (hH' : sideH M' L' ≤ H') :
    cmpCost (sqMinF VO M L) (sqMinF VO M' L') ≤ cmpPoly m r H m' r' H' :=
  (cmpCost_le hM hL hM' hL').trans (by gcongr)

/-- **A projected basis away from its shell at uniform bounds**: for `|L| ≤ r` and
`sideH M L ≤ H`, `quotCost CH M L (shellOf VO M L)` is at most `quotPoly` at `|L| ≤ r` vectors,
`relCount r = 2 (2^r − 1)` shell vectors and the height `H + relHt m r H`. -/
theorem quotCost_shellOf_le_uniform (CH : SquareHNFCode O) {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)} (hM : M.PosDef)
    (hL : LinearIndependent ℚ L.get) {r H : ℕ} (hr : L.length ≤ r) (hH : sideH M L ≤ H) :
    quotCost CH M L (shellOf VO M L) ≤ quotPoly CH.c m r (relCount r) (H + relHt m r H) :=
  (quotCost_le CH M L _).trans
    (quotPoly_mono le_rfl le_rfl hr (length_shellOf_le_of_le hM hL hr)
      (quotH_shellOf_le_of_le hM hL hr hH))

/-- **The level bound at uniform bounds** on independent bases `B`, `B'` with `|B| ≤ r`,
`|B'| ≤ r'`, `sideH G B ≤ H`, `sideH G' B' ≤ H'`. -/
theorem levelTime_le_uniform (CV : VoronoiCode VO) (CH : SquareHNFCode O) {B : List (Vec n)}
    {B' : List (Vec n')} (hG : G.PosDef) (hG' : G'.PosDef) (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) {r r' H H' : ℕ} (hr : B.length ≤ r)
    (hr' : B'.length ≤ r') (hH : sideH G B ≤ H) (hH' : sideH G' B' ≤ H') :
    levelTime CV CH G G' B B' ≤
      2 * RelevantW.callBound CV G B + 2 * RelevantW.callBound CV G' B' +
        sidePoly CH.c n r H + sidePoly CH.c n' r' H' + cmpPoly n r H n' r' H' + 100 :=
  (levelTime_le CV CH hG hG' hB hB').trans (by gcongr)

/-- **The start code at uniform bounds** (`startTime_le` with the ranks and heights replaced by
uniform bounds): for independent `B`, `B'` with `|B| ≤ r`, `|B'| ≤ r'`, `sideH G B ≤ H` and
`sideH G' B' ≤ H'`, the backward pass on no level, the [MV13] bounds at the actual call arguments,
`sidePoly` at `(r, H)` and `(r', H')`, and `cmpPoly`. -/
theorem startTime_le_uniform (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (U : UnwindCode R PF VO G G') (w : ℕ) {B : List (Vec n)} {B' : List (Vec n')}
    (hG : G.PosDef) (hG' : G'.PosDef) (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) {r r' H H' : ℕ} (hr : B.length ≤ r)
    (hr' : B'.length ≤ r') (hH : sideH G B ≤ H) (hH' : sideH G' B' ≤ H') :
    startTime CV CH U w (B, B') ≤ U.time w [] +
      2 * RelevantW.callBound CV G B + 2 * RelevantW.callBound CV G' B' +
        sidePoly CH.c n r H + sidePoly CH.c n' r' H' + cmpPoly n r H n' r' H' + 170 :=
  (startTime_le CV CH U w hG hG' hB hB').trans (by gcongr)

/-- **The resume code at uniform bounds** (`resumeTime_le` with the ranks, shell sizes and heights
replaced by uniform bounds): for a state whose bases `s.B`, `s.B'` are independent with
`|s.B| ≤ r`, `|s.B'| ≤ r'`, and heights `H`, `H'` bounding `sideH` of the current bases and of the
projected bases `quotientF (hermiteOf O) VO G s.B`, `quotientF (hermiteOf O) VO G' s.B'` of the next
level: the projected bases (`quotPoly` at `relCount r` shell vectors and the height
`H + relHt n r H`), the backward pass on the new list of finished levels, the [MV13] bounds at the
actual call arguments of the next level, and `sidePoly`, `cmpPoly` at the uniform bounds. -/
theorem resumeTime_le_uniform (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (U : UnwindCode R PF VO G G') (w : ℕ) (s : LatticeCoState n n') (C : CosetF n n')
    (hG : G.PosDef) (hG' : G'.PosDef) (hB : LinearIndependent ℚ s.B.get)
    (hB' : LinearIndependent ℚ s.B'.get) {r r' H H' : ℕ} (hr : s.B.length ≤ r)
    (hr' : s.B'.length ≤ r') (hH : sideH G s.B ≤ H) (hH' : sideH G' s.B' ≤ H')
    (hQ : sideH G (quotientF (hermiteOf O) VO G s.B) ≤ H)
    (hQ' : sideH G' (quotientF (hermiteOf O) VO G' s.B') ≤ H') :
    resumeTime CV CH U w s (some C) ≤
      quotPoly CH.c n r (relCount r) (H + relHt n r H) +
      quotPoly CH.c n' r' (relCount r') (H' + relHt n' r' H') +
      U.time w ((C, s.B, s.B') :: s.acc) +
      2 * RelevantW.callBound CV G (quotientF (hermiteOf O) VO G s.B) +
      2 * RelevantW.callBound CV G' (quotientF (hermiteOf O) VO G' s.B') +
      sidePoly CH.c n r H + sidePoly CH.c n' r' H' + cmpPoly n r H n' r' H' + 240 := by
  have hq : (quotientF (hermiteOf O) VO G s.B).length ≤ r :=
    (length_quotientF_le (hermiteOf O) VO G s.B).trans hr
  have hq' : (quotientF (hermiteOf O) VO G' s.B').length ≤ r' :=
    (length_quotientF_le (hermiteOf O) VO G' s.B').trans hr'
  refine (resumeTime_le CV CH U w s C hG hG').trans ?_
  gcongr
  · exact length_shellOf_le_of_le hG hB hr
  · exact quotH_shellOf_le_of_le hG hB hr hH
  · exact length_shellOf_le_of_le hG' hB' hr'
  · exact quotH_shellOf_le_of_le hG' hB' hr' hH'

end LatticeCoW

end SingleExponentialLIP.WordRAM
