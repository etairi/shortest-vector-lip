import ShortestVectorLIPWithCFSG.Main
import ShortestVectorLIPWithCFSG.Degree.TypeA
import ShortestVectorLIPWithCFSG.Degree.Bridges
import ShortestVectorLIPWithCFSG.Degree.Exceptional.Catalog
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Common
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Packed
import ShortestVectorLIPWithCFSG.Degree.Assembly.Dispatch
import ShortestVectorLIPWithCFSG.Degree.Multiplier
import ShortestVectorLIPWithCFSG.Degree.Exceptional.Adjoint
import ShortestVectorLIPWithCFSG.Degree.Assembly.Inputs
import ShortestVectorLIPWithCFSG.Degree.Assembly.LieAut
import ShortestVectorLIPWithCFSG.Degree.Assembly.Catalog
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Monster
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Baby
import ShortestVectorLIPWithCFSG.Degree.Sporadic.J4
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Fi24
import ShortestVectorLIPWithCFSG.Degree.Sporadic.McL
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Th
import ShortestVectorLIPWithCFSG.Degree.Classical.Symplectic
import ShortestVectorLIPWithCFSG.Degree.Classical.Orthogonal
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Mathieu
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Janko
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Conway
import ShortestVectorLIPWithCFSG.Degree.Sporadic.HigmanSims
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Held
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Rudvalis
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Suzuki
import ShortestVectorLIPWithCFSG.Degree.Sporadic.ONan
import ShortestVectorLIPWithCFSG.Degree.Sporadic.HaradaNorton
import ShortestVectorLIPWithCFSG.Degree.Twisted.Multiplier
import ShortestVectorLIPWithCFSG.Degree.Twisted.Suzuki
import ShortestVectorLIPWithCFSG.Degree.Twisted.Ree
import ShortestVectorLIPWithCFSG.Degree.Twisted.TrialityD4
import ShortestVectorLIPWithCFSG.Degree.Twisted.TwistedA
import ShortestVectorLIPWithCFSG.Degree.Twisted.TwistedE6
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Ly
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Fi23
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Co1
import ShortestVectorLIPWithCFSG.Degree.Special.O8Plus2
import ShortestVectorLIPWithCFSG.Degree.Special.O8Minus2
import ShortestVectorLIPWithCFSG.Degree.Special.O73
import ShortestVectorLIPWithCFSG.Degree.Special.U62
import ShortestVectorLIPWithCFSG.Degree.Special.E6Twisted2Cert
import ShortestVectorLIPWithCFSG.Degree.Special.E6Twisted2Facts
import ShortestVectorLIPWithCFSG.Degree.Special.E6Twisted2Model
import ShortestVectorLIPWithCFSG.Degree.Special.F4Two
import ShortestVectorLIPWithCFSG.Degree.Special.E6Twisted2
import ShortestVectorLIPWithCFSG.Degree.Special.F4Ree8
import ShortestVectorLIPWithCFSG.Degree.Sporadic.Fi22
import ShortestVectorLIPWithCFSG.Degree.Special.Base
import ShortestVectorLIPWithCFSG.Degree.Special.Alternating
import ShortestVectorLIPWithCFSG.Degree.Special.Sp6Two
import ShortestVectorLIPWithCFSG.Degree.Special.Unitary
import ShortestVectorLIPWithCFSG.Degree.Special.Tits
import ShortestVectorLIPWithCFSG.Degree.Special.G2
import ShortestVectorLIPWithCFSG.Degree.Special.Suzuki
import ShortestVectorLIPWithCFSG.Degree.Special.L34
import ShortestVectorLIPWithCFSG.Degree.Assembly.Final
import ShortestVectorLIPWithCFSG.Degree.Twisted.TwistedD
import Lean.Util.CollectAxioms

/-!
# Kernel audit of the CFSG build

This module imports every module of `ShortestVectorLIPWithCFSG`, including the degree bounds for
the finite simple groups (`Degree/`) that are not yet used by `Main`.

Every declaration of the modules of `ShortestVectorLIPWithCFSG` is checked recursively: its axiom
dependencies may only be Lean's standard foundations `propext`, `Classical.choice` and
`Quot.sound`. The check follows every constant used, so it runs through AxiomMath's proofs of the
classification of finite simple groups, of Schreier's conjecture and of the Feit–Thompson theorem
(AxiomMath/CFSG) and of two-generation ([GK00], AxiomMath/CFSGCorollary), and through the default
library `ShortestVectorLIP` (whose declarations its own `Audit.lean` checks in the default build).
In particular no `sorryAx` and no `Lean.ofReduceBool` (`native_decide`) is used. The axioms of the
main results are also printed. This checks proof dependencies; it does not check that a statement
says what its name claims.
-/

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for moduleName in env.header.moduleNames, data in env.header.moduleData do
    if (`ShortestVectorLIPWithCFSG).isPrefixOf moduleName then
      for name in data.constNames do
        let axioms ← Lean.collectAxioms name
        for axiomName in axioms do
          unless allowed.contains axiomName do
            throwError "Unexpected axiom {axiomName} in {name}"
        checked := checked + 1
  for name in [``ShortestVectorLIP.classificationStatement_holds,
      ``ShortestVectorLIP.guralnickKantor_holds, ``ShortestVectorLIP.schreierConjecture_holds,
      ``ShortestVectorLIP.feitThompson_holds, ``ShortestVectorLIP.cfsgConsequences_holds,
      ``ShortestVectorLIP.compactLatticeIsomorphismTheorem_of_citedCore,
      ``ShortestVectorLIP.compactLatticeIsomorphismTheorem_of_cfsg_unbundled,
      ``ShortestVectorLIP.Degree.degreeBound_typeA_all,
      ``ShortestVectorLIP.Degree.degreeBound_E8, ``ShortestVectorLIP.Degree.cfQ6_of_inputs,
      ``ShortestVectorLIP.compactLatticeIsomorphismTheorem_of_cfQ6Inputs,
      ``ShortestVectorLIP.Degree.cfQ6_holds, ``ShortestVectorLIP.citedResultsCore_holds,
      ``ShortestVectorLIP.citedResults_holds,
      ``ShortestVectorLIP.compactLatticeIsomorphismTheorem_holds] do
    logInfo m!"{name} depends on axioms: {← Lean.collectAxioms name}"
  logInfo m!"ShortestVectorLIPWithCFSG: checked {checked} declarations; only propext, \
    Classical.choice and Quot.sound occur."
