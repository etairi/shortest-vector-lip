import SingleExponentialLIP.Algorithm.MachineInst
import SingleExponentialLIP.Cost.ExecTree

/-!
# The gas bound of the explicit-stack machine (Lemma 19, Theorem 3)

`Algorithm/MachineInst.lean` runs the recursion of Algorithm 1.1 and `Shell_D` of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* on a machine with an
explicit stack (`lipMachine`, with the coroutines of Steps 4 and 5), and proves that it outputs
`lipF` once its gas is at least `2 ·` `lipMachineNodes`, the number of calls it executes.
`Cost/ExecTree.lean` builds the executed call tree `execLatticeTree`/`execShellTree` of the same
recursion and bounds its number of nodes by `2^{2^199 n}` (the invariants of Lemma 19 and the
counting part of Theorem 3, `nodes_execLatticeTree_lipF_le`). This module identifies the two counts
and concludes the gas bound of the machine.

## Main results

* `lipMachineNodes_eq_nodes_execTree` (with `lipMachineNodes_lattice_eq_nodes` and
  `lipMachineNodes_shell_eq_nodes`): for every fuel and every family `b`, the number of calls that
  the machine executes on a lattice (shell) request equals the number of nodes of the executed
  call tree of that call. Both counts have one node per executed call, with the same children:
  calls with fuel `0`, rejections and the base cases of Step 1 are leaves; a lattice call has its
  finite calls `latticeStepCallsF`; Step 3 has the lattice call on the sections and, if its answer
  is nonempty, the lattice call on the projections; Step 4 has the label lattice call and the
  fiber comparisons `step4CallsF`; Step 5 has the level comparisons `step5LevelTriplesF` and the
  star lattice calls `step5TuplesF`. The equality is exact, including calls with fuel `0` and
  leaves (both count them as one node).
* `lipMachineNodes_lipF_le`: **the gas bound**. For positive definite `G`, `G'`, the machine
  executes at most `2^{2^199 n}` calls on the top-level request of `lipF`.
* `machineRun_lipMachine_lipF`: with gas `2 · 2^{2^199 n}`, the machine started on the input bases
  with fuel `fuelBound n` outputs `lipF` (after `toAnswerF`); `machineRun_lipMachine_lipF_of_le`
  for any larger gas. `isCompactIso_machineRun_lipMachine`: this output is a correct answer
  (Theorem 1's output specification `Answer.IsCompactIso`, by `isCompactIso_lipF`, which rests on
  Proposition 2).

## Notes

* The family `b` realizing the coordinates enters only the node parameters of the executed tree
  (ranks, dimensions, point counts, thresholds), never its children, so the node count of
  `execLatticeTree b …` does not depend on `b`.
* The word-RAM cost of the individual transitions of the machine is not treated here.
-/

namespace SingleExponentialLIP.Algorithm

variable {n n' : ℕ}

/-! ### Answering functions built from two solvers -/

/-- The lattice solver induced by answering requests with `L` and `S` is `L`. -/
private theorem machineGas_latticeOfAnswer_answer (L : List (Vec n) → List (Vec n') → Ans n n')
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Ans n n') :
    latticeOfAnswer (Req.answer L S) = L :=
  rfl

/-- The finite solver induced by answering requests with `L` and `S` is `S`. -/
private theorem machineGas_shellOfAnswer_answer (L : List (Vec n) → List (Vec n') → Ans n n')
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Ans n n') :
    shellOfAnswer (Req.answer L S) = S :=
  rfl

/-! ### The calls of the machine are the nodes of the executed call tree -/

section NodesEq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  (b : Fin n → E) (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
  (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **The machine executes exactly the calls of the executed call tree.** For every fuel and every
family `b` (which only enters the node parameters of the tree), the number of calls
`lipMachineNodes` executed by the machine on the lattice request `(B, B')` is the number of nodes
of `execLatticeTree b … fuel B B'`, and on the shell request `(D, X, ρ, X', ρ')` the number of
nodes of `execShellTree b … fuel D X ρ X' ρ'`. -/
theorem lipMachineNodes_eq_nodes_execTree (fuel : ℕ) :
    (∀ (B : List (Vec n)) (B' : List (Vec n')),
      lipMachineNodes PF BS MO HO VO GO SO G G' fuel (.lattice B B') =
        (execLatticeTree b PF BS MO HO VO GO SO G G' fuel B B').nodes) ∧
    (∀ (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ),
      lipMachineNodes PF BS MO HO VO GO SO G G' fuel (.shell D X ρ X' ρ') =
        (execShellTree b PF BS MO HO VO GO SO G G' fuel D X ρ X' ρ').nodes) := by
  unfold lipMachineNodes
  induction fuel with
  | zero =>
    refine ⟨fun B B' => ?_, fun D X ρ X' ρ' => ?_⟩
    · rw [machineNodes_zero, execLatticeTree_zero, CallTree.nodes_lattice]
      rfl
    · rw [machineNodes_zero, execShellTree_zero, execFiniteNode, CallTree.nodes_finite]
      rfl
  | succ k ih =>
    obtain ⟨ihL, ihS⟩ := ih
    refine ⟨fun B B' => ?_, fun D X ρ X' ρ' => ?_⟩
    · -- a lattice call: its executed finite calls `latticeStepCallsF`
      rw [machineNodes_succ_lattice, execLatticeTree_succ, CallTree.nodes_lattice, List.map_map]
      simp only [Function.comp_def, latticeShellReq, ihS]
    · -- a shell call: by the branch of Steps 1–2
      rw [execShellTree_succ]
      cases hbr : branchF SO HO D G G' X X' ρ ρ' with
      | reject =>
        rw [machineNodes_succ_shell_of_leaf (h := Or.inl hbr), execShellNode_of_reject hbr,
          execFiniteNode, CallTree.nodes_finite]
        rfl
      | trivial =>
        rw [machineNodes_succ_shell_of_leaf (h := Or.inr (Or.inl hbr)),
          execShellNode_of_trivial hbr, execFiniteNode, CallTree.nodes_finite]
        rfl
      | gramGraph =>
        rw [machineNodes_succ_shell_of_leaf (h := Or.inr (Or.inr hbr)),
          execShellNode_of_gramGraph hbr, execFiniteNode, CallTree.nodes_finite]
        rfl
      | cut3 W W' =>
        rw [machineNodes_succ_shell_of_cut3 (h := hbr), execShellNode_of_cut3 hbr,
          execFiniteNode, CallTree.nodes_finite, List.map_cons, List.sum_cons, ihL, ihL]
        split_ifs <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;>
          omega
      | cut4 W W' =>
        rw [machineNodes_succ_shell_of_cut4 (h := hbr), execShellNode_of_cut4 hbr,
          execFiniteNode, CallTree.nodes_finite, step4Co_callsOf,
          machineGas_latticeOfAnswer_answer]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_map, List.sum_cons,
          Function.comp_def, ihL, ihS]
      | stars =>
        rw [machineNodes_succ_shell_of_stars (h := hbr), execShellNode_of_stars hbr,
          execFiniteNode, CallTree.nodes_finite, step5Co_callsOf,
          machineGas_shellOfAnswer_answer]
        simp only [List.map_append, List.map_map, List.sum_append, Function.comp_def, ihL, ihS]

/-- **The calls of a lattice request**: the number of calls executed by the machine on the lattice
request `(B, B')` with fuel `fuel` is the number of nodes of the executed call tree
`execLatticeTree b … fuel B B'`, for every family `b`. -/
theorem lipMachineNodes_lattice_eq_nodes (fuel : ℕ) (B : List (Vec n)) (B' : List (Vec n')) :
    lipMachineNodes PF BS MO HO VO GO SO G G' fuel (.lattice B B') =
      (execLatticeTree b PF BS MO HO VO GO SO G G' fuel B B').nodes :=
  (lipMachineNodes_eq_nodes_execTree b PF BS MO HO VO GO SO G G' fuel).1 B B'

/-- **The calls of a shell request**: the number of calls executed by the machine on the shell
request `(D, X, ρ, X', ρ')` with fuel `fuel` is the number of nodes of the executed call tree
`execShellTree b … fuel D X ρ X' ρ'`, for every family `b`. -/
theorem lipMachineNodes_shell_eq_nodes (fuel D : ℕ) (X : List (Vec n)) (ρ : ℚ)
    (X' : List (Vec n')) (ρ' : ℚ) :
    lipMachineNodes PF BS MO HO VO GO SO G G' fuel (.shell D X ρ X' ρ') =
      (execShellTree b PF BS MO HO VO GO SO G G' fuel D X ρ X' ρ').nodes :=
  (lipMachineNodes_eq_nodes_execTree b PF BS MO HO VO GO SO G G' fuel).2 D X ρ X' ρ'

end NodesEq

/-! ### The gas bound -/

section Gas

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The gas bound of the machine** (Theorem 3, counting, via Lemma 19's invariants). For positive
definite rational Gram matrices `G` (of rank `n`) and `G'`, the machine executes at most
`2^{2^199 n}` calls on the top-level request of `lipF`: the lattice request on the input bases
`inputBasisF n`, `inputBasisF n'` with fuel `fuelBound n`. -/
theorem lipMachineNodes_lipF_le (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    (hG : G.PosDef) (hG' : G'.PosDef) :
    lipMachineNodes PF BS MO HO VO GO SO G G' (fuelBound n)
        (.lattice (inputBasisF n) (inputBasisF n')) ≤ 2 ^ (2 ^ 199 * n) := by
  classical
  have h := nodes_execLatticeTree_lipF_le PF BS MO HO VO GO SO hG hG'
  rw [← lipMachineNodes_lattice_eq_nodes (srcVec G n')] at h
  exact_mod_cast h

/-- **The machine computes `lipF` within the gas bound**: for positive definite `G`, `G'`, the
machine `lipMachine` started on the lattice request of the input bases with fuel `fuelBound n` and
run for `2 · 2^{2^199 n}` steps outputs, after conversion by `toAnswerF` (Algorithm 1.1, line 20),
the answer `lipF … G G'`. -/
theorem machineRun_lipMachine_lipF (PF : PointFilter) (BS : BalancedSplit)
    (MO : MembershipOracle) (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle)
    (SO : ShrunkSubspaceOracle) (hG : G.PosDef) (hG' : G'.PosDef) :
    (machineRun (lipMachine PF BS MO HO VO GO SO G G') (2 * 2 ^ (2 ^ 199 * n))
        (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n')))).map
      toAnswerF = some (lipF PF BS MO HO VO GO SO G G') :=
  machineRun_lipF_lipMachine PF BS MO HO VO GO SO G G'
    (Nat.mul_le_mul_left 2 (lipMachineNodes_lipF_le PF BS MO HO VO GO SO hG hG'))

/-- **Any larger gas also works**: for positive definite `G`, `G'` and every
`gas ≥ 2 · 2^{2^199 n}`, the machine started on the lattice request of the input bases with fuel
`fuelBound n` outputs `lipF … G G'` (after `toAnswerF`). -/
theorem machineRun_lipMachine_lipF_of_le (PF : PointFilter) (BS : BalancedSplit)
    (MO : MembershipOracle) (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle)
    (SO : ShrunkSubspaceOracle) (hG : G.PosDef) (hG' : G'.PosDef) {gas : ℕ}
    (hgas : 2 * 2 ^ (2 ^ 199 * n) ≤ gas) :
    (machineRun (lipMachine PF BS MO HO VO GO SO G G') gas
        (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n')))).map
      toAnswerF = some (lipF PF BS MO HO VO GO SO G G') :=
  machineRun_lipF_lipMachine PF BS MO HO VO GO SO G G'
    ((Nat.mul_le_mul_left 2 (lipMachineNodes_lipF_le PF BS MO HO VO GO SO hG hG')).trans hgas)

/-- **The machine outputs a correct answer within the gas bound** (Theorem 1's output
specification): for positive definite `G`, `G'`, running the machine for `2 · 2^{2^199 n}` steps
from the lattice request of the input bases with fuel `fuelBound n` gives, after `toAnswerF`, an
answer `ans` with `ans.IsCompactIso G G'`: `none` exactly when `Iso(G, G') = ∅`, and otherwise
`(U, S)` with `U ∈ Iso(G, G')`, `⟨S⟩ = Aut(G)` and `Iso(G, G') = U Aut(G)`. -/
theorem isCompactIso_machineRun_lipMachine (PF : PointFilter) (BS : BalancedSplit)
    (MO : MembershipOracle) (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle)
    (SO : ShrunkSubspaceOracle) (hG : G.PosDef) (hG' : G'.PosDef) :
    ∃ ans : Answer n n',
      (machineRun (lipMachine PF BS MO HO VO GO SO G G') (2 * 2 ^ (2 ^ 199 * n))
          (Machine.Config.init (fuelBound n) (.lattice (inputBasisF n) (inputBasisF n')))).map
        toAnswerF = some ans ∧ ans.IsCompactIso G G' :=
  ⟨lipF PF BS MO HO VO GO SO G G', machineRun_lipMachine_lipF PF BS MO HO VO GO SO hG hG',
    isCompactIso_lipF PF BS MO HO VO GO SO hG hG'⟩

end Gas

end SingleExponentialLIP.Algorithm
