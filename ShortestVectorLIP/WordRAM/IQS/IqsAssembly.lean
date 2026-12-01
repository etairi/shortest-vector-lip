import ShortestVectorLIP.WordRAM.IQS.EvCost
import ShortestVectorLIP.WordRAM.IQS.GridTestSpec
import ShortestVectorLIP.WordRAM.IQS.RoundUpRankWSpec
import ShortestVectorLIP.WordRAM.IQS.RegularizeWSized
import ShortestVectorLIP.WordRAM.IQS.IncRankWCost
import ShortestVectorLIP.WordRAM.IQS.MainLoopBounds

/-!
# [IQS18] on the word RAM: the assembled code of the shrunk-subspace oracle

The last stage of milestone M8: the word-RAM code of the oracle `Algorithm.iqsShrunkSubspaceOracle` (the deterministic
algorithm of [IQS18] Thm. 1.5 with the constructive regularity lemma [IQS18] Lemma 4.1), which replaces the cited
result [FSG23] behind Lemma 7 of the paper. Every contract of `Specs.lean` and `TopSpecs.lean` is instantiated with its
word-RAM implementation, from the bottom up:

* `IqsW.EvW.spec mode : EvSpec mode`: the evaluation at a grid point (`EvW.program mode`, `IQS/EvMain.lean`), with the
  closed form `2^42 (p + 1)³ (m + n + 1)² (d + 1)¹⁹ (h + 1)³ (l + 1)³` (`EvW.time_le`);
* `IqsW.iqsRoundUpRankSpec : RoundUpRankSpec`: `RoundUpRank` ([IQS17] Algorithm 1) with the grid tests of both lines
  (`RoundUpRankW.spec`, `GridTestW.testSpec`);
* `IqsW.iqsRegularizeSpec : RegularizeSpec`: the window loop of the regularity lemma (`RegularizeW.regularizeSpecW`);
* `IqsW.iqsMainLoopSpec : MainLoopSpec`: the main loop of [IQS18] Thm. 1.5 with the rank increment
  `IncRankW.incRankSpec` and the size parameters `mainLoopBounds`;
* **`WordRAM.iqsShrunkSubspaceCode : ShrunkSubspaceCode Algorithm.iqsShrunkSubspaceOracle`**: the code of the oracle
  (`iqsShrunkSubspaceCodeOf`, with the projector `ProjOutW.spec`). It is one fixed program: every contract is
  instantiated with a fixed code, and no program depends on instance data.

## The constant

The exponents of the contracts are `eP = 12`, `eMN = 18`, `eD = 111`, `eR = 21`, `eH = 10` for `RoundUpRank` and `192`
for every parameter of the regularity lemma, so the closed form of the main loop has the exponent
`mainLoopE = max (99 + 1) (max (15 · 192 + 3) 63) = 2883` (`IqsW.iqsMainLoopE_eq`). The constant of the closed form is
far beyond the bound `6 IR.loopK + 12 RG.loopK ≤ 10²⁰` of `mainLoopBounds_c_eq` (`RG.loopK` has `1534` bits), but its
binary logarithm (`1536`) stays below the exponent, so the contract constant is **`c = 2883`**
(`iqsShrunkSubspaceCode_c`): the code runs within `citedPolyBound 2883 s = (2883 (s + 1))^2883` instructions on
inputs of size `s`. It proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace IqsW

/-- **The evaluation at a grid point as a code of `EvSpec mode`**: the program `EvW.program mode`, the bound
`EvW.time mode` (monotone, `EvW.time_mono`), its closed form `EvW.time_le` (`C = 2^42`, exponents `3, 2, 19, 3, 3`) and
the contract `EvW.exec mode`. -/
def EvW.spec (mode : Bool) : EvSpec mode where
  program := EvW.program mode
  time := EvW.time mode
  time_mono := EvW.time_mono mode
  C := EvW.timeC
  eP := 3
  eMN := 2
  eD := 19
  eH := 3
  eL := 3
  time_le := EvW.time_le mode
  exec := EvW.exec mode

/-- **`RoundUpRank` on the word RAM** ([IQS17] Algorithm 1): `RoundUpRankW.spec` with the grid tests of lines 5 and 8 on
the evaluations of `EvW`. -/
def iqsRoundUpRankSpec : RoundUpRankSpec :=
  RoundUpRankW.spec (GridTestW.testSpec (EvW.spec false)) (GridTestW.testSpec (EvW.spec true))

/-- **The regularity lemma on the word RAM** ([IQS18] Lemma 4.1): the window loop `RegularizeW.regularizeSpecW` on
`iqsRoundUpRankSpec`. -/
def iqsRegularizeSpec : RegularizeSpec := RegularizeW.regularizeSpecW iqsRoundUpRankSpec

/-- **The main loop on the word RAM** ([IQS18] Thm. 1.5): `MainLoopW.spec` with the rank increment
`IncRankW.incRankSpec`, the regularity lemma `iqsRegularizeSpec` and the size parameters `mainLoopBounds`. -/
def iqsMainLoopSpec : MainLoopSpec :=
  MainLoopW.spec IncRankW.incRankSpec iqsRegularizeSpec (mainLoopBounds IncRankW.incRankSpec iqsRegularizeSpec)

/-- The exponents of `iqsRoundUpRankSpec`: `12, 18, 111, 21, 10`. -/
theorem iqsRoundUpRankSpec_exps : iqsRoundUpRankSpec.eP = 12 ∧ iqsRoundUpRankSpec.eMN = 18 ∧
    iqsRoundUpRankSpec.eD = 111 ∧ iqsRoundUpRankSpec.eR = 21 ∧ iqsRoundUpRankSpec.eH = 10 := by
  decide +kernel

/-- The exponents of `iqsRegularizeSpec` are all `192`. -/
theorem iqsRegularizeSpec_exps : iqsRegularizeSpec.eP = 192 ∧ iqsRegularizeSpec.eMN = 192 ∧
    iqsRegularizeSpec.eD = 192 ∧ iqsRegularizeSpec.eR = 192 ∧ iqsRegularizeSpec.eH = 192 := by
  decide +kernel

/-- **The exponent of the main loop**: `mainLoopE IncRankW.incRankSpec iqsRegularizeSpec = 2883`. -/
theorem iqsMainLoopE_eq : mainLoopE IncRankW.incRankSpec iqsRegularizeSpec = 2883 := by
  decide +kernel

/-- The constant `mainLoopTopK` of the oracle is below `2 ^ 1537`. -/
theorem iqsMainLoopTopK_lt : mainLoopTopK IncRankW.incRankSpec iqsRegularizeSpec < 2 ^ 1537 := by
  decide +kernel

end IqsW

/-- **The shrunk-subspace oracle of [IQS18] on the word RAM** (the construction of [IQS18] Thm. 1.5 with the
constructive regularity lemma [IQS18] Lemma 4.1, which replaces [FSG23, Thms. 3.14–3.15] in Lemma 7): the code
`IqsW.iqsShrunkSubspaceCodeOf` of the main loop `IqsW.iqsMainLoopSpec` and the rank increment
`IqsW.IncRankW.incRankSpec`. It computes `Algorithm.iqsShrunkSubspaceOracle.run A` exactly, within
`citedPolyBound c (intMatFamilySize A)` instructions and cells, with `c = 2883` (`iqsShrunkSubspaceCode_c`). -/
def iqsShrunkSubspaceCode : ShrunkSubspaceCode Algorithm.iqsShrunkSubspaceOracle :=
  IqsW.iqsShrunkSubspaceCodeOf IqsW.iqsMainLoopSpec IqsW.IncRankW.incRankSpec

set_option exponentiation.threshold 2048 in
/-- **The constant of the code** is `c = 2883`: by `mainLoopBounds_c` it is
`max (max 68 (mainLoopE …)) (⌊log₂ (mainLoopTopK …)⌋ + 2)`, with `mainLoopE … = 2883` and `mainLoopTopK … < 2 ^ 1537`. -/
theorem iqsShrunkSubspaceCode_c : iqsShrunkSubspaceCode.c = 2883 := by
  have h : iqsShrunkSubspaceCode.c =
      max (max 68 (IqsW.mainLoopE IqsW.IncRankW.incRankSpec IqsW.iqsRegularizeSpec))
        (Nat.log 2 (IqsW.mainLoopTopK IqsW.IncRankW.incRankSpec IqsW.iqsRegularizeSpec) + 2) :=
    IqsW.mainLoopBounds_c IqsW.IncRankW.incRankSpec IqsW.iqsRegularizeSpec
  obtain ⟨K, hK⟩ : ∃ K, IqsW.mainLoopTopK IqsW.IncRankW.incRankSpec IqsW.iqsRegularizeSpec = K := ⟨_, rfl⟩
  have hKlt : K < 2 ^ 1537 := by
    rw [← hK]
    exact IqsW.iqsMainLoopTopK_lt
  have hK0 : K ≠ 0 := by
    rw [← hK]
    unfold IqsW.mainLoopTopK
    omega
  have hlog : Nat.log 2 K < 1537 := Nat.log_lt_of_lt_pow hK0 hKlt
  rw [IqsW.iqsMainLoopE_eq, hK] at h
  rw [h]
  clear hKlt hK h
  omega

end ShortestVectorLIP.WordRAM
