import Lake

open Lake DSL

package «single-exponential-lip-certificate» where
  version := v!"0.1.0"
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

-- The word-RAM model comes from cslib-frontier. Mathlib and cslib are pinned transitively
-- through cslib-frontier's manifest; they are never pinned separately here.
require «cslib-frontier» from git
  "https://github.com/cslib-community/cslib-frontier.git" @
    "8d2c13693386a60dd7ea085d3fb64f1fde9bd17f"

-- Every proof module is an explicit root, so each one is built and checked independently.
@[default_target]
lean_lib SingleExponentialLIP where
  roots := #[`SingleExponentialLIP.Foundations, `SingleExponentialLIP.Statement,
    `SingleExponentialLIP.Geometry.PointIso, `SingleExponentialLIP.Geometry.Centering,
    `SingleExponentialLIP.Geometry.Packing, `SingleExponentialLIP.Lattice.ShortestShell,
    `SingleExponentialLIP.Shell.Quantile, `SingleExponentialLIP.Shell.SubspaceDichotomy,
    `SingleExponentialLIP.Shell.Threshold, `SingleExponentialLIP.Geometry.SphericalCodes,
    `SingleExponentialLIP.Geometry.SubspaceIso, `SingleExponentialLIP.Lattice.Restriction,
    `SingleExponentialLIP.Groups.CyclotomicBounds, `SingleExponentialLIP.Shell.ThresholdBound,
    `SingleExponentialLIP.Groups.ScalarCommutators, `SingleExponentialLIP.Groups.IntegralGroups,
    `SingleExponentialLIP.Lattice.Projection, `SingleExponentialLIP.Shell.Cut,
    `SingleExponentialLIP.Shell.Stars, `SingleExponentialLIP.Cost.WindowCharges,
    `SingleExponentialLIP.Shell.Fibers, `SingleExponentialLIP.Shell.Base,
    `SingleExponentialLIP.Lattice.RationalStructure, `SingleExponentialLIP.Lattice.Relevant,
    `SingleExponentialLIP.Shell.Assembly, `SingleExponentialLIP.Geometry.Gluing,
    `SingleExponentialLIP.Shell.Branch, `SingleExponentialLIP.Cost.CallTree,
    `SingleExponentialLIP.Cost.AssemblyCount, `SingleExponentialLIP.Shell.Children,
    `SingleExponentialLIP.Cost.PivotCount, `SingleExponentialLIP.Lattice.RationalForm,
    `SingleExponentialLIP.Cost.PotentialTree, `SingleExponentialLIP.Shell.Greedy,
    `SingleExponentialLIP.Cost.PotentialTreeFacts, `SingleExponentialLIP.Cost.PotentialTreeValid,
    `SingleExponentialLIP.Lattice.GramRealization, `SingleExponentialLIP.WordRAM.Bignum.Basic,
    `SingleExponentialLIP.WordRAM.Numbers, `SingleExponentialLIP.Groups.AbelianSections,
    `SingleExponentialLIP.WordRAM.Bignum.Compare, `SingleExponentialLIP.WordRAM.Bignum.Add,
    `SingleExponentialLIP.WordRAM.Bignum.Sub, `SingleExponentialLIP.WordRAM.Bignum.Shift,
    `SingleExponentialLIP.WordRAM.Bignum.Mul, `SingleExponentialLIP.WordRAM.Bignum.Int,
    `SingleExponentialLIP.WordRAM.Bignum.DivMod, `SingleExponentialLIP.WordRAM.Bignum.Bits,
    `SingleExponentialLIP.Cost.PotentialTreeFuel, `SingleExponentialLIP.WordRAM.Bignum.IntDiv,
    `SingleExponentialLIP.WordRAM.Bignum.Gcd, `SingleExponentialLIP.Algorithm.Ambient,
    `SingleExponentialLIP.Algorithm.Oracles, `SingleExponentialLIP.Algorithm.SLP,
    `SingleExponentialLIP.Algorithm.GramRealize, `SingleExponentialLIP.Algorithm.Lattices,
    `SingleExponentialLIP.Algorithm.MatrixGroups, `SingleExponentialLIP.WordRAM.Bignum.Rat,
    `SingleExponentialLIP.Algorithm.ShortestShellF, `SingleExponentialLIP.WordRAM.LinAlg.Bareiss,
    `SingleExponentialLIP.Algorithm.PermGroups, `SingleExponentialLIP.Algorithm.ShellData,
    `SingleExponentialLIP.Algorithm.ShellChainF, `SingleExponentialLIP.Algorithm.GramGraph,
    `SingleExponentialLIP.Algorithm.Hermite, `SingleExponentialLIP.Algorithm.Dichotomy,
    `SingleExponentialLIP.WordRAM.LinAlg.RatVec, `SingleExponentialLIP.Algorithm.TupleTransporter,
    `SingleExponentialLIP.Algorithm.Cosets, `SingleExponentialLIP.Algorithm.Interfaces,
    `SingleExponentialLIP.Algorithm.BranchF, `SingleExponentialLIP.WordRAM.LinAlg.RatSolve,
    `SingleExponentialLIP.Algorithm.Isotypic, `SingleExponentialLIP.Algorithm.LatticeFilter,
    `SingleExponentialLIP.Cited.Structural, `SingleExponentialLIP.WordRAM.IO,
    `SingleExponentialLIP.Algorithm.BaseCosets, `SingleExponentialLIP.Algorithm.Step3F,
    `SingleExponentialLIP.Algorithm.CitedOracles, `SingleExponentialLIP.Algorithm.LatticeStepF,
    `SingleExponentialLIP.Algorithm.GlueF, `SingleExponentialLIP.Groups.CentralSimpleIndex,
    `SingleExponentialLIP.Cost.Heights, `SingleExponentialLIP.WordRAM.LinAlg.Proj,
    `SingleExponentialLIP.Groups.RadicalBase, `SingleExponentialLIP.Algorithm.HNFFromSquare,
    `SingleExponentialLIP.Algorithm.SocleFiltration, `SingleExponentialLIP.Algorithm.AnswerF,
    `SingleExponentialLIP.Algorithm.RadicalRemoval, `SingleExponentialLIP.Groups.AlternatingAut,
    `SingleExponentialLIP.Algorithm.SocleFactors, `SingleExponentialLIP.Cost.RelevantBounds,
    `SingleExponentialLIP.Algorithm.HermiteUnique, `SingleExponentialLIP.Algorithm.AssemblyF,
    `SingleExponentialLIP.Algorithm.Step5F, `SingleExponentialLIP.Groups.DegreeBound,
    `SingleExponentialLIP.Algorithm.AltFactors, `SingleExponentialLIP.Groups.DoubleCentralizer,
    `SingleExponentialLIP.Groups.SimpleProductOrder, `SingleExponentialLIP.Cost.ChainHeights,
    `SingleExponentialLIP.WordRAM.Groups.Perm, `SingleExponentialLIP.Algorithm.PairStabilizer,
    `SingleExponentialLIP.Algorithm.Step4F, `SingleExponentialLIP.Algorithm.CanonTransporter,
    `SingleExponentialLIP.WordRAM.OracleContracts, `SingleExponentialLIP.Algorithm.RecursionF,
    `SingleExponentialLIP.Algorithm.Lemma10F, `SingleExponentialLIP.Algorithm.PointFilterF,
    `SingleExponentialLIP.Groups.Halving, `SingleExponentialLIP.Algorithm.Coroutine,
    `SingleExponentialLIP.Cost.ExecTree, `SingleExponentialLIP.Algorithm.Step4Co,
    `SingleExponentialLIP.Algorithm.Machine, `SingleExponentialLIP.Algorithm.Step5Co,
    `SingleExponentialLIP.Algorithm.MachineInst, `SingleExponentialLIP.Algorithm.AssemblyTab,
    `SingleExponentialLIP.Cost.MachineGas, `SingleExponentialLIP.Cost.LDLHeights,
    `SingleExponentialLIP.WordRAM.LinAlg.GramRealize, `SingleExponentialLIP.WordRAM.Shell.ShellData,
    `SingleExponentialLIP.WordRAM.Groups.Orbit, `SingleExponentialLIP.WordRAM.Machine.Driver,
    `SingleExponentialLIP.Algorithm.HalvingTools, `SingleExponentialLIP.Algorithm.BalancedSplitF,
    `SingleExponentialLIP.WordRAM.Lattice.HNF, `SingleExponentialLIP.WordRAM.Lattice.SpanBasis,
    `SingleExponentialLIP.Cost.BlockHeights, `SingleExponentialLIP.WordRAM.Groups.SocleFactors,
    `SingleExponentialLIP.WordRAM.Shell.Dichotomy, `SingleExponentialLIP.WordRAM.Shell.GramGraph,
    `SingleExponentialLIP.WordRAM.Groups.Cosets, `SingleExponentialLIP.WordRAM.Groups.CosetRelGL,
    `SingleExponentialLIP.WordRAM.Groups.CosetMerge, `SingleExponentialLIP.WordRAM.Lattice.Sections,
    `SingleExponentialLIP.WordRAM.Groups.TupleTransporter, `SingleExponentialLIP.WordRAM.Groups.Order,
    `SingleExponentialLIP.WordRAM.Lattice.ShortestShellSqrt, `SingleExponentialLIP.WordRAM.Lattice.ShortestShellRealize,
    `SingleExponentialLIP.WordRAM.Lattice.ShortestShellRelevant, `SingleExponentialLIP.WordRAM.Lattice.ShortestShell,
    `SingleExponentialLIP.WordRAM.Shell.Branch, `SingleExponentialLIP.WordRAM.Machine.LatticeCo,
    `SingleExponentialLIP.WordRAM.Groups.AltFactors, `SingleExponentialLIP.WordRAM.Groups.TupleTransporter2,
    `SingleExponentialLIP.WordRAM.Groups.CosetOps, `SingleExponentialLIP.WordRAM.Groups.AltFactors2,
    `SingleExponentialLIP.WordRAM.CostMono, `SingleExponentialLIP.WordRAM.Shell.BaseCosets,
    `SingleExponentialLIP.WordRAM.Groups.SocleFiltration, `SingleExponentialLIP.Cost.CallSizes,
    `SingleExponentialLIP.WordRAM.Groups.TupleTransporter3, `SingleExponentialLIP.WordRAM.Groups.AltFactors3,
    `SingleExponentialLIP.WordRAM.Machine.ShellCo, `SingleExponentialLIP.WordRAM.Machine.Unwind,
    `SingleExponentialLIP.WordRAM.Groups.PairStabilizer, `SingleExponentialLIP.WordRAM.Groups.CanonTransporter,
    `SingleExponentialLIP.WordRAM.Groups.RadicalRemoval, `SingleExponentialLIP.WordRAM.Groups.RadicalRemoval2,
    `SingleExponentialLIP.WordRAM.Groups.RadicalRemoval3, `SingleExponentialLIP.WordRAM.Groups.RadicalRemoval4,
    `SingleExponentialLIP.WordRAM.Linear.IsotypicKer, `SingleExponentialLIP.WordRAM.Linear.IsotypicMat,
    `SingleExponentialLIP.WordRAM.Linear.IsotypicAlg, `SingleExponentialLIP.WordRAM.Linear.IsotypicCenter,
    `SingleExponentialLIP.WordRAM.Linear.IsotypicMinpoly, `SingleExponentialLIP.WordRAM.Linear.Isotypic,
    `SingleExponentialLIP.WordRAM.Machine.Step5Co, `SingleExponentialLIP.Groups.Cosets,
    `SingleExponentialLIP.Audit]
  -- Mathlib and cslib-frontier use the module system; these files do not.
  allowNonModules := true
