import SingleExponentialLIP.WordRAM.Machine.AsmPhaseLeaf5
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseFrame4
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseNode3
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseFirst
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseMerge2
import SingleExponentialLIP.WordRAM.Machine.AsmPhasePts
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseSecond2

/-!
# Lemma 18 on the word RAM: the phases of the assembly

The seven phase routines `AsmCoW.Phases BS PF MO HO` (`Machine/AsmCoW.lean`) for
`HO = LatticeCoW.hermiteOf O` (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors*, §5.2), and the assembly code they give; no numbered statement of the
paper is proved here.

* **`phasesOf CH MC K BSC : AsmCoW.Phases BS PF MO (LatticeCoW.hermiteOf O)`** from the codes `CH`
  of the square Hermite normal form, `MC` of the membership test, `K` of the gluing and `BSC` of the
  balanced split: `ptsCode`, `leafCodeOf CH MC K`, `frameCodeOf CH BSC`, `nodeCodeOf`,
  `firstCodeOf`, `secondCodeOf` and `mergeCodeOf MC`. The point filter enters only through `K`.
* `phasesOf_code`: the program of every phase is a fixed program depending only on the codes
  (`rfl`).
* **`asmCodeOf CH MC K BSC := AsmCoW.assemblyCodeOfPhases (phasesOf CH MC K BSC)`**
  (`Step4CoW.AssemblyCode`); `asmCodeOf_code`: its program is
  `AsmCoW.Inst.program (AsmCoW.transitionData (phasesOf CH MC K BSC))` (`rfl`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}

/-- **The phases of the assembly** from the codes `CH` of the square Hermite normal form, `MC` of
the membership test, `K` of the gluing and `BSC` of the balanced split. -/
def phasesOf (CH : SquareHNFCode O) (MC : MembershipCode MO) (K : GlueW.GlueCodes PF MO O)
    (BSC : BalancedSplitCode BS) : AsmCoW.Phases BS PF MO (LatticeCoW.hermiteOf O) where
  pts := ptsCode
  leaf := leafCodeOf CH MC K
  frame := frameCodeOf CH BSC
  node := nodeCodeOf (LatticeCoW.hermiteOf O)
  first := firstCodeOf (LatticeCoW.hermiteOf O)
  second := secondCodeOf (LatticeCoW.hermiteOf O)
  merge := mergeCodeOf MC

/-- **One fixed program per phase**: the programs of `phasesOf CH MC K BSC` depend only on the codes
(proof `rfl`). -/
theorem phasesOf_code (CH : SquareHNFCode O) (MC : MembershipCode MO)
    (K : GlueW.GlueCodes PF MO O) (BSC : BalancedSplitCode BS) :
    (phasesOf CH MC K BSC).pts.code = PtsW.program ∧
      (phasesOf CH MC K BSC).leaf.code = LeafW.program (candData K getCData) CH MC ∧
      (phasesOf CH MC K BSC).frame.code = FrameW.program CH BSC ∧
      (phasesOf CH MC K BSC).node.code = NodeW.program ∧
      (phasesOf CH MC K BSC).first.code = FirstW.program ∧
      (phasesOf CH MC K BSC).second.code = SecondW.program ∧
      (phasesOf CH MC K BSC).merge.code = MergeCodeW.program MC :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Lemma 18 on the word RAM** from the codes: the assembly code of the phases `phasesOf`
(`Step4CoW.AssemblyCode`). -/
def asmCodeOf (CH : SquareHNFCode O) (MC : MembershipCode MO) (K : GlueW.GlueCodes PF MO O)
    (BSC : BalancedSplitCode BS) : Step4CoW.AssemblyCode BS PF MO (LatticeCoW.hermiteOf O) :=
  AsmCoW.assemblyCodeOfPhases (phasesOf CH MC K BSC)

/-- **One fixed program**: the program of `asmCodeOf CH MC K BSC` is
`AsmCoW.Inst.program (AsmCoW.transitionData (phasesOf CH MC K BSC))`, which mentions only the codes
(proof `rfl`). -/
theorem asmCodeOf_code (CH : SquareHNFCode O) (MC : MembershipCode MO)
    (K : GlueW.GlueCodes PF MO O) (BSC : BalancedSplitCode BS) :
    (asmCodeOf CH MC K BSC).code =
      AsmCoW.Inst.program (AsmCoW.transitionData (phasesOf CH MC K BSC)) :=
  rfl

end AsmPhaseW

end SingleExponentialLIP.WordRAM
