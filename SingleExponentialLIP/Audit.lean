import SingleExponentialLIP.Statement
import SingleExponentialLIP.Lattice.ShortestShell
import SingleExponentialLIP.Shell.Quantile
import SingleExponentialLIP.Shell.SubspaceDichotomy
import SingleExponentialLIP.Shell.Threshold
import SingleExponentialLIP.Geometry.SphericalCodes
import SingleExponentialLIP.Lattice.Restriction
import SingleExponentialLIP.Groups.CyclotomicBounds
import SingleExponentialLIP.Shell.ThresholdBound
import SingleExponentialLIP.Groups.ScalarCommutators
import SingleExponentialLIP.Groups.IntegralGroups
import SingleExponentialLIP.Groups.Cosets
import SingleExponentialLIP.Shell.Cut
import SingleExponentialLIP.Shell.Stars
import SingleExponentialLIP.Cost.WindowCharges
import SingleExponentialLIP.Shell.Fibers
import SingleExponentialLIP.Shell.Base
import SingleExponentialLIP.Lattice.RationalStructure
import SingleExponentialLIP.Lattice.Relevant
import SingleExponentialLIP.Shell.Assembly
import SingleExponentialLIP.Geometry.Gluing
import SingleExponentialLIP.Shell.Branch
import SingleExponentialLIP.Cost.CallTree
import SingleExponentialLIP.Cost.AssemblyCount
import SingleExponentialLIP.Shell.Children
import SingleExponentialLIP.Cost.PivotCount
import SingleExponentialLIP.Lattice.RationalForm
import SingleExponentialLIP.Shell.Greedy
import SingleExponentialLIP.Cost.PotentialTree
import SingleExponentialLIP.Cost.PotentialTreeFacts
import SingleExponentialLIP.Cost.PotentialTreeValid
import SingleExponentialLIP.Lattice.GramRealization
import SingleExponentialLIP.Groups.AbelianSections
import SingleExponentialLIP.WordRAM.Bignum.Basic
import SingleExponentialLIP.WordRAM.Numbers
import SingleExponentialLIP.WordRAM.Bignum.Compare
import SingleExponentialLIP.WordRAM.Bignum.Add
import SingleExponentialLIP.WordRAM.Bignum.Sub
import SingleExponentialLIP.WordRAM.Bignum.Shift
import SingleExponentialLIP.WordRAM.Bignum.Mul
import SingleExponentialLIP.WordRAM.Bignum.Int
import SingleExponentialLIP.WordRAM.Bignum.DivMod
import SingleExponentialLIP.WordRAM.Bignum.Bits
import SingleExponentialLIP.Cost.PotentialTreeFuel
import SingleExponentialLIP.WordRAM.Bignum.IntDiv
import SingleExponentialLIP.WordRAM.Bignum.Gcd
import SingleExponentialLIP.Algorithm.Ambient
import SingleExponentialLIP.Algorithm.Oracles
import SingleExponentialLIP.Algorithm.SLP
import SingleExponentialLIP.Algorithm.GramRealize
import SingleExponentialLIP.Algorithm.Lattices
import SingleExponentialLIP.Algorithm.MatrixGroups
import SingleExponentialLIP.WordRAM.Bignum.Rat
import SingleExponentialLIP.Algorithm.ShortestShellF
import SingleExponentialLIP.WordRAM.LinAlg.Bareiss
import SingleExponentialLIP.Algorithm.PermGroups
import SingleExponentialLIP.Algorithm.ShellData
import SingleExponentialLIP.Algorithm.ShellChainF
import SingleExponentialLIP.Algorithm.GramGraph
import SingleExponentialLIP.Algorithm.Hermite
import SingleExponentialLIP.Algorithm.Dichotomy
import SingleExponentialLIP.WordRAM.LinAlg.RatVec
import SingleExponentialLIP.Algorithm.TupleTransporter
import SingleExponentialLIP.Algorithm.Cosets
import SingleExponentialLIP.Algorithm.Interfaces
import SingleExponentialLIP.Algorithm.BranchF
import SingleExponentialLIP.WordRAM.LinAlg.RatSolve
import SingleExponentialLIP.Algorithm.Isotypic
import SingleExponentialLIP.Algorithm.LatticeFilter
import SingleExponentialLIP.Cited.Structural
import SingleExponentialLIP.WordRAM.IO
import SingleExponentialLIP.Algorithm.BaseCosets
import SingleExponentialLIP.Algorithm.Step3F
import SingleExponentialLIP.Algorithm.CitedOracles
import SingleExponentialLIP.Algorithm.LatticeStepF
import SingleExponentialLIP.Algorithm.GlueF
import SingleExponentialLIP.Groups.CentralSimpleIndex
import SingleExponentialLIP.Cost.Heights
import SingleExponentialLIP.WordRAM.LinAlg.Proj
import SingleExponentialLIP.Groups.RadicalBase
import SingleExponentialLIP.Algorithm.HNFFromSquare
import SingleExponentialLIP.Algorithm.SocleFiltration
import SingleExponentialLIP.Algorithm.AnswerF
import SingleExponentialLIP.Algorithm.RadicalRemoval
import SingleExponentialLIP.Groups.AlternatingAut
import SingleExponentialLIP.Algorithm.SocleFactors
import SingleExponentialLIP.Cost.RelevantBounds
import SingleExponentialLIP.Algorithm.HermiteUnique
import SingleExponentialLIP.Algorithm.AssemblyF
import SingleExponentialLIP.Algorithm.Step5F
import SingleExponentialLIP.Groups.DegreeBound
import SingleExponentialLIP.Algorithm.AltFactors
import SingleExponentialLIP.Groups.DoubleCentralizer
import SingleExponentialLIP.Groups.SimpleProductOrder
import SingleExponentialLIP.Cost.ChainHeights
import SingleExponentialLIP.WordRAM.Groups.Perm
import SingleExponentialLIP.Algorithm.PairStabilizer
import SingleExponentialLIP.Algorithm.Step4F
import SingleExponentialLIP.Algorithm.CanonTransporter
import SingleExponentialLIP.WordRAM.OracleContracts
import SingleExponentialLIP.Algorithm.RecursionF
import SingleExponentialLIP.Algorithm.Lemma10F
import SingleExponentialLIP.Algorithm.PointFilterF
import SingleExponentialLIP.Groups.Halving
import SingleExponentialLIP.Algorithm.Coroutine
import SingleExponentialLIP.Cost.ExecTree
import SingleExponentialLIP.Algorithm.Step4Co
import SingleExponentialLIP.Algorithm.Machine
import SingleExponentialLIP.Algorithm.Step5Co
import SingleExponentialLIP.Algorithm.MachineInst
import SingleExponentialLIP.Algorithm.AssemblyTab
import SingleExponentialLIP.Cost.MachineGas
import SingleExponentialLIP.Cost.LDLHeights
import SingleExponentialLIP.WordRAM.LinAlg.GramRealize
import SingleExponentialLIP.WordRAM.Shell.ShellData
import SingleExponentialLIP.WordRAM.Groups.Orbit
import SingleExponentialLIP.WordRAM.Machine.Driver
import SingleExponentialLIP.Algorithm.HalvingTools
import SingleExponentialLIP.Algorithm.BalancedSplitF
import SingleExponentialLIP.WordRAM.Lattice.HNF
import SingleExponentialLIP.WordRAM.Lattice.SpanBasis
import SingleExponentialLIP.Cost.BlockHeights
import SingleExponentialLIP.WordRAM.Groups.SocleFactors
import SingleExponentialLIP.WordRAM.Shell.Dichotomy
import SingleExponentialLIP.WordRAM.Shell.GramGraph
import SingleExponentialLIP.WordRAM.Groups.Cosets
import SingleExponentialLIP.WordRAM.Groups.CosetRelGL
import SingleExponentialLIP.WordRAM.Groups.CosetMerge
import SingleExponentialLIP.WordRAM.Lattice.Sections
import SingleExponentialLIP.WordRAM.Groups.TupleTransporter
import SingleExponentialLIP.WordRAM.Groups.Order
import SingleExponentialLIP.WordRAM.Lattice.ShortestShellSqrt
import SingleExponentialLIP.WordRAM.Lattice.ShortestShellRealize
import SingleExponentialLIP.WordRAM.Lattice.ShortestShellRelevant
import SingleExponentialLIP.WordRAM.Lattice.ShortestShell
import SingleExponentialLIP.WordRAM.Shell.Branch
import SingleExponentialLIP.WordRAM.Machine.LatticeCo
import SingleExponentialLIP.WordRAM.Groups.AltFactors
import SingleExponentialLIP.WordRAM.Groups.TupleTransporter2
import SingleExponentialLIP.WordRAM.Groups.CosetOps
import SingleExponentialLIP.WordRAM.Groups.AltFactors2
import SingleExponentialLIP.WordRAM.CostMono
import SingleExponentialLIP.WordRAM.Shell.BaseCosets
import SingleExponentialLIP.WordRAM.Groups.SocleFiltration
import SingleExponentialLIP.Cost.CallSizes
import SingleExponentialLIP.WordRAM.Groups.TupleTransporter3
import SingleExponentialLIP.WordRAM.Groups.AltFactors3
import SingleExponentialLIP.WordRAM.Machine.ShellCo
import SingleExponentialLIP.WordRAM.Machine.Unwind
import SingleExponentialLIP.WordRAM.Groups.PairStabilizer
import SingleExponentialLIP.WordRAM.Groups.CanonTransporter
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval2
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval3
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval4
import SingleExponentialLIP.WordRAM.Linear.Isotypic
import SingleExponentialLIP.WordRAM.Machine.Step5Co
import SingleExponentialLIP.WordRAM.Groups.CanonTransporter2
import SingleExponentialLIP.WordRAM.Groups.RadicalRemoval5
import SingleExponentialLIP.WordRAM.Linear.IsotypicSummands2
import SingleExponentialLIP.WordRAM.Shell.Glue
import SingleExponentialLIP.WordRAM.Machine.Step5Triples
import Lean.Util.CollectAxioms
import SingleExponentialLIP.WordRAM.Groups.RemoveRadical
import SingleExponentialLIP.WordRAM.Groups.RemoveRadical2
import SingleExponentialLIP.WordRAM.Machine.TopLevel
import SingleExponentialLIP.WordRAM.Machine.TopLevel2
import SingleExponentialLIP.WordRAM.Linear.HalvingTools
import SingleExponentialLIP.WordRAM.Linear.HalvingTools2
import SingleExponentialLIP.WordRAM.Linear.HalvingTools3
import SingleExponentialLIP.WordRAM.Groups.PairStabilizer2
import SingleExponentialLIP.WordRAM.Groups.PairStabilizer3
import SingleExponentialLIP.Cost.DriverCost
import SingleExponentialLIP.WordRAM.Groups.Lemma10
import SingleExponentialLIP.WordRAM.Groups.Lemma10Exec
import SingleExponentialLIP.Cost.AnswerHeights
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples2
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples3
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples4
import SingleExponentialLIP.WordRAM.Groups.PointFilter
import SingleExponentialLIP.WordRAM.Groups.PointFilter2
import SingleExponentialLIP.WordRAM.Groups.PointFilter3
import SingleExponentialLIP.WordRAM.Groups.PointFilter4
import SingleExponentialLIP.WordRAM.Linear.HalvingTools4
import SingleExponentialLIP.WordRAM.Linear.HalvingTools5
import SingleExponentialLIP.WordRAM.Linear.HalvingTools6

/-!
# Kernel audit

Every declaration in the `SingleExponentialLIP` namespace is checked recursively: its axiom
dependencies may only be Lean's standard foundations `propext`, `Classical.choice` and
`Quot.sound`. In particular no declaration depends on `sorryAx`, so no proof hole is used.
This checks proof dependencies; it does not check that a statement says what its name claims.
Imports are added here as modules join the build.
-/

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if (`SingleExponentialLIP).isPrefixOf name then
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Unexpected axiom {axiomName} in {name}"
      checked := checked + 1
  logInfo m!"SingleExponentialLIP: checked {checked} declarations; only propext, \
    Classical.choice and Quot.sound occur."
