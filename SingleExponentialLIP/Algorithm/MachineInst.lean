import SingleExponentialLIP.Algorithm.Machine
import SingleExponentialLIP.Algorithm.Step4Co
import SingleExponentialLIP.Algorithm.Step5Co

/-!
# The explicit-stack machine with the Step 4 and Step 5 coroutines

`Algorithm/Machine.lean` runs the recursion of Algorithm 1.1 and `Shell_D` on a machine with an
explicit stack. It takes the Step 4 and Step 5 coroutines as parameters, together with their
correctness. This module instantiates them with `step4Co` (`Algorithm/Step4Co.lean`) and `step5Co`
(`Algorithm/Step5Co.lean`), so the machine below depends only on the oracles and the Gram matrices.

## Main definitions

* `lipMachine PF BS MO HO VO GO SO G G'`: the coroutine of the whole recursion.
* `lipMachineNodes … fuel r`: the number of calls it executes for the request `r`.

## Main results

* `machineRun_latticeF_lipMachine`, `machineRun_shellF_lipMachine`: the machine computes
  `latticeF` and `shellF` exactly, given gas at least twice the number of executed calls.
* `machineRun_lipF_lipMachine`: started on the input bases with fuel `fuelBound n`, it computes
  `lipF`.

None of these needs a hypothesis on the inputs or on the oracles: they say that the machine
re-executes the recursive definition, not that the result is correct. Correctness is
`isCompactIso_lipF`.
-/

namespace SingleExponentialLIP.Algorithm

variable {n n' : ℕ}

section

variable (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle) (HO : HermiteOracle)
  (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **The coroutine of the whole recursion**: `machineCo` with the Step 4 and Step 5
coroutines. -/
def lipMachine : StepCo (Req n n') n n' :=
  machineCo PF HO VO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')

/-- The number of calls executed by `lipMachine` for the request `r` with fuel `fuel`. -/
def lipMachineNodes (fuel : ℕ) (r : Req n n') : ℕ :=
  machineNodes PF BS MO HO VO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')
    (step4CoFuel HO G G') (step5CoFuel G G') fuel r

/-- **The machine computes `latticeF`.** -/
theorem machineRun_latticeF_lipMachine (fuel : ℕ) (B : List (Vec n)) (B' : List (Vec n'))
    {gas : ℕ} (hgas : 2 * lipMachineNodes PF BS MO HO VO GO SO G G' fuel (.lattice B B') ≤ gas) :
    machineRun (lipMachine PF BS MO HO VO GO SO G G') gas
        (Machine.Config.init fuel (.lattice B B')) =
      some (latticeF PF BS MO HO VO GO SO G G' fuel B B') :=
  machineRun_latticeF PF BS MO HO VO GO SO G G' (step4Co_computes BS PF MO HO G G')
    (step5Co_computes PF MO HO G G') fuel B B' hgas

/-- **The machine computes `shellF`.** -/
theorem machineRun_shellF_lipMachine (fuel D : ℕ) (X : List (Vec n)) (ρ : ℚ)
    (X' : List (Vec n')) (ρ' : ℚ) {gas : ℕ}
    (hgas : 2 * lipMachineNodes PF BS MO HO VO GO SO G G' fuel (.shell D X ρ X' ρ') ≤ gas) :
    machineRun (lipMachine PF BS MO HO VO GO SO G G') gas
        (Machine.Config.init fuel (.shell D X ρ X' ρ')) =
      some (shellF PF BS MO HO VO GO SO G G' fuel D X ρ X' ρ') :=
  machineRun_shellF PF BS MO HO VO GO SO G G' (step4Co_computes BS PF MO HO G G')
    (step5Co_computes PF MO HO G G') fuel D X ρ X' ρ' hgas

/-- **The machine computes `lipF`**: started on the input bases with fuel `fuelBound n`, its
answer converted by `toAnswerF` is the output of Algorithm 1.1. -/
theorem machineRun_lipF_lipMachine {gas : ℕ}
    (hgas : 2 * lipMachineNodes PF BS MO HO VO GO SO G G' (fuelBound n)
      (.lattice (inputBasisF n) (inputBasisF n')) ≤ gas) :
    (machineRun (lipMachine PF BS MO HO VO GO SO G G') gas
        (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n')))).map
      toAnswerF = some (lipF PF BS MO HO VO GO SO G G') :=
  machineRun_lipF PF BS MO HO VO GO SO G G' (step4Co_computes BS PF MO HO G G')
    (step5Co_computes PF MO HO G G') hgas

end

end SingleExponentialLIP.Algorithm
