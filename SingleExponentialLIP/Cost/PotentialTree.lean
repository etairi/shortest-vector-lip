import SingleExponentialLIP.Cost.CallTree
import SingleExponentialLIP.Cost.AssemblyCount
import SingleExponentialLIP.Shell.Branch
import SingleExponentialLIP.Shell.Children
import SingleExponentialLIP.Shell.Cut
import SingleExponentialLIP.Lattice.Projection
import SingleExponentialLIP.Lattice.RationalForm
import SingleExponentialLIP.Shell.ThresholdBound
import SingleExponentialLIP.Shell.Greedy
import SingleExponentialLIP.Cost.PivotCount

/-!
# The potential call tree of Algorithm 1.1 (Lemma 19, Theorem 3)

The proof of Lemma 19 counts the *potential* recursion tree: every call the algorithm may make, as
a function of the input data, ignoring early rejections (which only remove calls). This module
defines that tree for a pair of lattices, following §3.3 and Algorithm 1.1:

* a lattice call `L(K, K')` of rank `D` runs the projection chain `X(K₀), X(K₁), …` with
  `K_{i+1} = π_{⟨X(K_i)⟩⊥} K_i` and makes one finite call `Shell_D` per shell (`shellChain`);
* a finite call `Shell_D(X, X')` is a leaf in the base cases of Step 1 (at most one point, a small
  window, or unequal cardinalities); otherwise Step 2 selects Step 3 (two lattice calls at the cut
  `W`), Step 4 (the label lattice of the small side `E` and the pairs of fibers of equal size, each
  compared by `R_D`, i.e. after centering), or Step 5 (spanning stars).

The trees are defined with fuel; with enough fuel they contain every call. Under a rational form
containing the input lattice, every node satisfies the invariants of `CallTree.Valid`
(`valid_potentialTree`), so `CallTree.leaves_le` and `CallTree.nodes_le` bound its size by
`2^{O(n)}`.

In Step 5 the pivots are the greedy choices of `Shell/Greedy.lean` (an arbitrary maximizer at
each step; the paper's tie-break by input order satisfies the same bounds).
-/

noncomputable section

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [Module ℚ E] [IsScalarTower ℚ ℝ E]

/-! ### Ingredients -/

open Classical in
/-- The shells of the projection chain of a lattice call, with their radii (fuel `n`):
`X(K₀), X(K₁), …` with `K_{i+1} = π_{⟨X(K_i)⟩⊥} K_i`, while `K_i ≠ 0`. -/
def shellChain : ℕ → AddSubgroup E → List (Finset E × ℝ)
  | 0, _ => []
  | n + 1, K =>
    if h : LocallyFinite K ∧ ∃ v ∈ K, v ≠ 0 then
      (shortestShell K h.1, minNorm K) :: shellChain n (shellQuotient K h.1)
    else []

/-- The small side of a cut `W ≤ V`: `W` if `dim W ≤ dim V − dim W`, and `W⊥ ∩ V` otherwise. -/
def smallSide (W V : Submodule ℝ E) : Submodule ℝ E :=
  if Module.finrank ℝ W ≤ Module.finrank ℝ V - Module.finrank ℝ W then W else Wᗮ ⊓ V

/-- The pairs of labels whose fibers have equal size (the fiber comparisons of Step 4). -/
def fiberPairs (C : Submodule ℝ E) (X : Finset E) (C' : Submodule ℝ E) (X' : Finset E) :
    List (E × E) :=
  ((labels C X ×ˢ labels C' X').filter
    fun p => (fiber C X p.1).card = (fiber C' X' p.2).card).toList

/-- The number `k` of greedy pivots of Step 5 (`0` if no pivot is eligible). -/
def pivotCount (X : Finset E) (ρ : ℝ) : ℕ :=
  if hZ : (eligible X ρ).Nonempty then
    haveI := hZ.coe_sort
    greedyStop (ratStar X ρ)
  else 0

/-- The greedy pivot `z_{i+1}` of Step 5. -/
def pivot (X : Finset E) (ρ : ℝ) (i : ℕ) : E :=
  if hZ : (eligible X ρ).Nonempty then
    haveI := hZ.coe_sort
    ((greedyIndex (ratStar X ρ) i : eligible X ρ) : E)
  else 0

/-- The levels of a pivot `z`: the correlations `t(z, x) ≥ s` of its neighbors. -/
def levelValues (X : Finset E) (ρ : ℝ) (z : E) : Finset ℝ :=
  (neighbors X ρ (threshold X ρ) z).image (corr ρ z)

/-- The level comparisons of Step 5: triples `(i, z', a)` of a pivot index, a target pivot and a
level of the source pivot. -/
def levelTriples (X : Finset E) (ρ : ℝ) (X' : Finset E) (ρ' : ℝ) : List (ℕ × E × ℝ) :=
  (List.range (pivotCount X ρ)).flatMap fun i =>
    (eligible X' ρ').toList.flatMap fun z' =>
      (levelValues X ρ (pivot X ρ i)).toList.map fun a => (i, z', a)

/-- The ordered tuples of distinct target pivots, one star call each (Step 5). -/
def starTuples (k : ℕ) (X' : Finset E) (ρ' : ℝ) : List (Fin k ↪ eligible X' ρ') :=
  (Finset.univ : Finset (Fin k ↪ eligible X' ρ')).toList

/-! ### The trees -/

mutual
/-- The potential call tree of a lattice call `L(K, K')` (fuel `n`). -/
def latticeTree : ℕ → AddSubgroup E → AddSubgroup E → CallTree
  | 0, _, _ => .lattice 0 []
  | n + 1, K, K' =>
    .lattice (Module.finrank ℝ (latticeSpan K))
      (((shellChain (Module.finrank ℝ (latticeSpan K)) K).zip
          (shellChain (Module.finrank ℝ (latticeSpan K)) K')).map fun p =>
        finiteTree n (Module.finrank ℝ (latticeSpan K)) p.1.1 p.1.2 p.2.1 p.2.2)

/-- The potential call tree of a finite call `Shell_D(X, X')` with radii `ρ, ρ'` (fuel `n`). -/
def finiteTree : ℕ → ℕ → Finset E → ℝ → Finset E → ℝ → CallTree
  | 0, D, X, ρ, _, _ =>
    .finite D (Module.finrank ℝ (span ℝ (X : Set E))) X.card (threshold X ρ) 0 []
  | n + 1, D, X, ρ, X', ρ' =>
    if X.card ≤ 1 ∨ window X.card < largeShellCutoff D ∨ X'.card ≠ X.card then
      .finite D (Module.finrank ℝ (span ℝ (X : Set E))) X.card (threshold X ρ) 0 []
    else if 0 < dichotomyMax (ratStar X ρ) then
      if Module.finrank ℝ (span ℝ (X : Set E)) < 3 * min (Module.finrank ℝ (realCut X ρ))
          (Module.finrank ℝ (span ℝ (X : Set E)) - Module.finrank ℝ (realCut X ρ)) then
        -- Step 3: two lattice calls at the cut
        .finite D (Module.finrank ℝ (span ℝ (X : Set E))) X.card (threshold X ρ) 0
          [(.cutLattice, latticeTree n (cutLattice (AddSubgroup.closure (X : Set E)) (realCut X ρ))
              (cutLattice (AddSubgroup.closure (X' : Set E)) (realCut X' ρ'))),
            (.cutLattice, latticeTree n (projAway (realCut X ρ) (AddSubgroup.closure (X : Set E)))
              (projAway (realCut X' ρ') (AddSubgroup.closure (X' : Set E))))]
      else
        -- Step 4: the label lattice and the fiber comparisons
        .finite D (Module.finrank ℝ (span ℝ (X : Set E))) X.card (threshold X ρ) 0
          ((.labelLattice, latticeTree n
              (AddSubgroup.closure (labels (smallSide (realCut X ρ) (span ℝ (X : Set E))) X : Set E))
              (AddSubgroup.closure
                (labels (smallSide (realCut X' ρ') (span ℝ (X' : Set E))) X' : Set E))) ::
            (fiberPairs (smallSide (realCut X ρ) (span ℝ (X : Set E))) X
                (smallSide (realCut X' ρ') (span ℝ (X' : Set E))) X').map fun p =>
              (.fiber, finiteTree n D
                (centered (fiber (smallSide (realCut X ρ) (span ℝ (X : Set E))) X p.1))
                (centeredRadius (fiber (smallSide (realCut X ρ) (span ℝ (X : Set E))) X p.1) ρ)
                (centered (fiber (smallSide (realCut X' ρ') (span ℝ (X' : Set E))) X' p.2))
                (centeredRadius (fiber (smallSide (realCut X' ρ') (span ℝ (X' : Set E))) X' p.2)
                  ρ')))
    else
      -- Step 5: level comparisons and star lattice calls
      .finite D (Module.finrank ℝ (span ℝ (X : Set E))) X.card (threshold X ρ) (pivotCount X ρ)
        ((levelTriples X ρ X' ρ').map (fun q => (.level, finiteTree n D
            (centered (level X ρ q.2.2 (pivot X ρ q.1)))
            (centeredRadius (level X ρ q.2.2 (pivot X ρ q.1)) ρ)
            (centered (level X' ρ' q.2.2 q.2.1)) (centeredRadius (level X' ρ' q.2.2 q.2.1) ρ'))) ++
          (starTuples (pivotCount X ρ) X' ρ').map (fun w => (.starLattice, latticeTree n
            (projAway (starSpan X ρ fun i : Fin (pivotCount X ρ) => pivot X ρ i)
              (AddSubgroup.closure (X : Set E)))
            (projAway (starSpan X' ρ' fun i => (w i : E)) (AddSubgroup.closure (X' : Set E))))))
end

/-! ### Shapes -/

omit [IsScalarTower ℚ ℝ E] in
theorem latticeTree_shape (n : ℕ) (K K' : AddSubgroup E) :
    ∃ r cs, latticeTree n K K' = .lattice r cs ∧ r ≤ Module.finrank ℝ (latticeSpan K) := by
  cases n with
  | zero => exact ⟨0, [], by simp [latticeTree], Nat.zero_le _⟩
  | succ n => exact ⟨_, _, by rw [latticeTree], le_rfl⟩

omit [IsScalarTower ℚ ℝ E] in
theorem finiteTree_shape (n D : ℕ) (X : Finset E) (ρ : ℝ) (X' : Finset E) (ρ' : ℝ) :
    ∃ k cs, finiteTree n D X ρ X' ρ' =
      .finite D (Module.finrank ℝ (span ℝ (X : Set E))) X.card (threshold X ρ) k cs := by
  cases n with
  | zero => exact ⟨0, [], by rw [finiteTree]⟩
  | succ n =>
    rw [finiteTree]
    split_ifs <;> exact ⟨_, _, rfl⟩

end SingleExponentialLIP
