import GraphIso.Wielandt.Final
import Lean.Util.CollectAxioms

/-!
# Kernel audit of the vendored graph-iso-lean library

This file is not part of graph-iso-lean; it belongs to this repository (see `NOTICE`).

Every declaration of the vendored modules (the modules `GraphIso.*`, the import closure of
`GraphIso.Wielandt.Final`) is checked recursively, as
[`ShortestVectorLIP/Audit.lean`](../ShortestVectorLIP/Audit.lean) checks the `ShortestVectorLIP`
namespace: its axiom dependencies may only be Lean's standard foundations `propext`,
`Classical.choice` and `Quot.sound`. In particular no declaration depends on `sorryAx`, so no
proof hole is used. The three headline theorems `GraphIso.Wielandt.giSolve_final`,
`GraphIso.Wielandt.gi_simpleGraph_final` and `GraphIso.Wielandt.mainSolve_final` are checked first
and their axioms are printed, as `#print axioms` would. This checks proof dependencies; it does not
check that a statement says what its name claims.
-/

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``GraphIso.Wielandt.giSolve_final, ``GraphIso.Wielandt.gi_simpleGraph_final,
      ``GraphIso.Wielandt.mainSolve_final] do
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {name}"
    logInfo m!"'{name}' depends on axioms: {axioms.toList}"
  let moduleNames := env.allImportedModuleNames
  let vendored := moduleNames.filter fun m => (`GraphIso).isPrefixOf m
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := moduleNames[idx.toNat]? | continue
    if (`GraphIso).isPrefixOf mod then
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Unexpected axiom {axiomName} in {name}"
      checked := checked + 1
  logInfo m!"GraphIso (vendored, {vendored.size} modules): checked {checked} declarations; \
    only propext, Classical.choice and Quot.sound occur."
