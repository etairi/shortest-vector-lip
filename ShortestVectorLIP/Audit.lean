import ShortestVectorLIP
import Lean.Util.CollectAxioms

/-!
# Kernel audit

Every declaration in the `ShortestVectorLIP` namespace is checked recursively: its axiom
dependencies may only be Lean's standard foundations `propext`, `Classical.choice` and
`Quot.sound`. In particular no declaration depends on `sorryAx`, so no proof hole is used.
This checks proof dependencies; it does not check that a statement says what its name claims.
It imports the root module `ShortestVectorLIP`, which imports every module of the library.
-/

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if (`ShortestVectorLIP).isPrefixOf name then
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Unexpected axiom {axiomName} in {name}"
      checked := checked + 1
  logInfo m!"ShortestVectorLIP: checked {checked} declarations; only propext, \
    Classical.choice and Quot.sound occur."
