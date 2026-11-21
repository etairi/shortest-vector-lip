import SingleExponentialLIP.Shell.Quantile
import SingleExponentialLIP.Cost.WindowCharges

/-!
# The recursion tree has single-exponentially many nodes (Lemma 19, Theorem 3)

This module formalizes the counting part of Lemma 19 (*Cost between lattice calls*) and of
Theorem 3 (*Bit complexity*) of §6: a recursion tree of Algorithm 1.1 and `Shell_D` whose root is
a lattice call of rank `n` has at most `2^{O(n)}` leaves and `2^{O(n)}` nodes. The bit cost of
the nodes (Lemma 20 and the rest of Theorem 3) is not treated.

The tree is abstract: `CallTree` keeps only the parameters that the counting uses, and
`CallTree.Valid` records at each node the facts that the paper proves about the steps of §3.3:
at most `D` shell comparisons per rank-`D` lattice call; `A ≤ 3^d` and `d ≤ D`; leaves in the
base cases of Step 1; `0 < s`, and `1/s ≤ M_h` for `D ≥ 2^192` (Eq. (7)), in a large window;
and for each step the edge kinds of the table in the proof of Lemma 19, the ranks of Eq. (18),
the strict decrease of the dimension on finite edges (Proposition 2), the threshold monotonicity
of Lemma 6 on fibers, the increment of Eq. (9) on level edges, the bounds `∑ a² ≤ A²`, `kA²` and
`A^k` on the numbers of children, and `k log₂ A ≤ 16 d` (Eq. (34)).

## Main definitions

* `SingleExponentialLIP.EdgeKind`, `SingleExponentialLIP.CallTree`: recursion edges and trees.
* `SingleExponentialLIP.levelBound`: `M_h = 64 √(D log₂(2 + D/h)/h)`, the bound of Eq. (7).
* `CallTree.leaves`, `CallTree.nodes`: the numbers of leaves and of nodes.
* `CallTree.CutStep`, `CallTree.FiberStep`, `CallTree.StarStep`: the children of Steps 3–5.
* `CallTree.ValidWith m`: validity with fibers of at least `m` points, and
  `CallTree.Valid = CallTree.ValidWith 1`.
* `CallTree.weight`: the potential `2^Φ`, the inductive form of the mass of Lemma 19.

## Main results

* `CallTree.leaves_le`: **Theorem 3, tree bound.** A valid tree whose root is a lattice call of
  rank `n` has at most `2^{C n}` leaves, with `C = 2^198`.
* `CallTree.nodes_le`: it has at most `2^{C' n}` nodes, with `C' = 2^199`.
* `CallTree.leaves_le_weight`: the mass inequality (33) in inductive form, `leaves ≤ weight`.
* `CallTree.nodes_le_mul_leaves`: the depth bound, `nodes ≤ (6n + 2) · leaves` at the root.
* `CallTree.not_leaves_bounded_of_validWith_zero`: without nonempty fibers no bound
  `2^{C n}` holds.
* `CallTree.two_pow_le_of_leaves_le`: every constant `C` that works in `leaves_le` is at least
  `2^190`.

## Implementation notes

The mass distribution of Lemma 19 is used in inductive form: a weight `2^Φ` with
`∑_{children w} 2^{Φ(w)} ≤ 2^{Φ(v)}` at every node, so that `leaves t ≤ 2^{Φ(t)}` by induction.
With `α = 3 · 2^196`, the weight is `2^{2^198 D}` at a rank-`D` lattice call and
`2^{α D + d + E} · max(A, 1)²` at a finite call `(D, d, A, s)`. The budget `E` is `6Dd` for
`D < 2^192`; for `D ≥ 2^192` in a large window `h = window A` it is
`(M_h − 1/s + 1)(1 + 6h) + ∑_{g(D) ≤ h' < h} (1 + M_{h'})(1 + 6h')` over windows `h'` (powers of
two); otherwise it is `0`. Each edge of the table of Lemma 19 is checked separately.

* Fiber (`a²/(2A²)`): `d' < d` pays the factor `2`, the factor `a²/A²` is the ratio of the
  `max(A, 1)²` terms, and `E` does not increase. In the same window `1/s' ≥ 1/s` (Lemma 6); a
  smaller window keeps only the charges below `h`.
* Level (`1/(2kA²)`): `k · max(a, 1)² ≤ A³ < 2^{6h}`, and `E` drops by `1 + 6h`, since
  `1/s' ≥ 1/s + 1` in the same window (Eq. (9)) and `1/s ≤ M_h` (Eq. (7)). For `D < 2^192`,
  `A³ ≤ 2^{6d}` and `E` drops by `6D`.
* Lattice edges (`1/2`, `1/2`, `1/(2A^k)`): `A^k ≤ 2^{32d}`, and `2^198 r + 1 + 32 d ≤ α D` for
  the ranks `r` of Eq. (18).
* Shell comparisons of a lattice call (`1/D`): `E ≤ 2^195 D`, by `sum_window_charge_le`
  (`5000 D`) for `D ≥ 2^192` and by `6Dd ≤ 6 · 2^192 D` otherwise, and `max(A, 1)² ≤ 2^{4D}`.

Nodes are counted through the depth: `heightBound` (`6D + 1` at lattice calls, `5D + d` at
finite calls) drops by at least one along every edge.

Two points differ from a literal reading of the invariant list.

* **Nonempty fibers.** `Valid` requires `1 ≤ a` for every fiber child (the paper's fibers
  `F_y = X ∩ (y + E⊥)` with `y ∈ π_E X` are nonempty). Without it the tree bound is false: an
  empty fiber is a leaf that adds `0` to `∑ a²`, so nothing bounds the number of empty fibers
  (`not_leaves_bounded_of_validWith_zero`).
* "Exactly one of three steps" is a disjunction. The steps can only overlap at a node without
  children, and the disjunction makes `Valid` weaker, so the theorems are stronger.

The constants are large for a structural reason. For `D < 2^192`, Eq. (7) is not part of the
invariants and `1/s` is controlled only through the strictly decreasing dimension, so a block
may carry `Θ(D²)` logarithmic charge; the paper notes that it enlarges the absolute constant for
the finitely many smaller `D`. Accordingly `C ≥ 2^190` is forced (`two_pow_le_of_leaves_le`).
-/

namespace SingleExponentialLIP

/-- Kinds of recursion edges in the table of Lemma 19. -/
inductive EdgeKind
  | cutLattice    -- either lattice at a two-sided cut (Step 3), fraction 1/2
  | labelLattice  -- label lattice at a small-side cut (Step 4), fraction 1/2
  | fiber         -- pair of fibers of a common size a (Step 4), fraction a²/(2A²)
  | level         -- cached exact-level comparison for spanning stars (Step 5), 1/(2kA²)
  | starLattice   -- projected lattice at a surviving pivot tuple (Step 5), 1/(2A^k)
  deriving DecidableEq

/-- A recursion tree of Algorithm 1.1 and `Shell_D`. A lattice call records its rank `D` and its
children, the shell comparisons of its projection chain (fraction `1/D` each). A finite call
records the block parameter `D` (rank of the lattice call that produced its shell), the dimension
`d` of its centered span, its point count `A`, its threshold `s` (meaningful in large windows),
its pivot count `k` (meaningful in Step 5), and its children with their edge kinds. -/
inductive CallTree
  | lattice (D : ℕ) (children : List CallTree)
  | finite (D d A : ℕ) (s : ℝ) (k : ℕ) (children : List (EdgeKind × CallTree))

/-- `M_h = 64 √(D log₂(2 + D/h)/h)`, the bound on `1/s` from Eq. (7). -/
noncomputable def levelBound (D h : ℕ) : ℝ :=
  64 * Real.sqrt (D * Real.logb 2 (2 + D / h) / h)

namespace CallTree

/-! ### Leaves and nodes -/

mutual
/-- The number of leaves of a recursion tree: its nodes without children. -/
def leaves : CallTree → ℕ
  | lattice _ [] => 1
  | lattice _ (c :: cs) => leaves c + leavesList cs
  | finite _ _ _ _ _ [] => 1
  | finite _ _ _ _ _ ((_, c) :: cs) => leaves c + leavesEdges cs

/-- The total number of leaves of a list of recursion trees. -/
def leavesList : List CallTree → ℕ
  | [] => 0
  | c :: cs => leaves c + leavesList cs

/-- The total number of leaves of a list of recursion edges. -/
def leavesEdges : List (EdgeKind × CallTree) → ℕ
  | [] => 0
  | (_, c) :: cs => leaves c + leavesEdges cs
end

mutual
/-- The number of nodes of a recursion tree. -/
def nodes : CallTree → ℕ
  | lattice _ cs => 1 + nodesList cs
  | finite _ _ _ _ _ cs => 1 + nodesEdges cs

/-- The total number of nodes of a list of recursion trees. -/
def nodesList : List CallTree → ℕ
  | [] => 0
  | c :: cs => nodes c + nodesList cs

/-- The total number of nodes of a list of recursion edges. -/
def nodesEdges : List (EdgeKind × CallTree) → ℕ
  | [] => 0
  | (_, c) :: cs => nodes c + nodesEdges cs
end

/-- The leaves of a list of trees are the sum of their leaves. -/
theorem leavesList_eq (cs : List CallTree) : leavesList cs = (cs.map leaves).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

/-- The leaves of a list of edges are the sum of the leaves of their trees. -/
theorem leavesEdges_eq (cs : List (EdgeKind × CallTree)) :
    leavesEdges cs = (cs.map fun p => p.2.leaves).sum := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    obtain ⟨e, c⟩ := p
    rw [List.map_cons, List.sum_cons, ← ih]
    rfl

/-- The nodes of a list of trees are the sum of their nodes. -/
theorem nodesList_eq (cs : List CallTree) : nodesList cs = (cs.map nodes).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

/-- The nodes of a list of edges are the sum of the nodes of their trees. -/
theorem nodesEdges_eq (cs : List (EdgeKind × CallTree)) :
    nodesEdges cs = (cs.map fun p => p.2.nodes).sum := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    obtain ⟨e, c⟩ := p
    rw [List.map_cons, List.sum_cons, ← ih]
    rfl

/-- A lattice call without children is a leaf. -/
theorem leaves_lattice_nil (D : ℕ) : (lattice D []).leaves = 1 := rfl

/-- A finite call without children is a leaf. -/
theorem leaves_finite_nil (D d A : ℕ) (s : ℝ) (k : ℕ) : (finite D d A s k []).leaves = 1 := rfl

/-- The leaves of a lattice call with children are the leaves of its children. -/
theorem leaves_lattice_of_ne_nil {D : ℕ} {cs : List CallTree} (hcs : cs ≠ []) :
    (lattice D cs).leaves = (cs.map leaves).sum := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hcs
  rw [List.map_cons, List.sum_cons, ← leavesList_eq]
  rfl

/-- The leaves of a finite call with children are the leaves of its children. -/
theorem leaves_finite_of_ne_nil {D d A : ℕ} {s : ℝ} {k : ℕ} {cs : List (EdgeKind × CallTree)}
    (hcs : cs ≠ []) : (finite D d A s k cs).leaves = (cs.map fun p => p.2.leaves).sum := by
  obtain ⟨⟨e, c⟩, cs, rfl⟩ := List.exists_cons_of_ne_nil hcs
  rw [List.map_cons, List.sum_cons, ← leavesEdges_eq]
  rfl

/-- The nodes of a lattice call: itself and the nodes of its children. -/
theorem nodes_lattice (D : ℕ) (cs : List CallTree) :
    (lattice D cs).nodes = 1 + (cs.map nodes).sum := by
  rw [← nodesList_eq]
  rfl

/-- The nodes of a finite call: itself and the nodes of its children. -/
theorem nodes_finite (D d A : ℕ) (s : ℝ) (k : ℕ) (cs : List (EdgeKind × CallTree)) :
    (finite D d A s k cs).nodes = 1 + (cs.map fun p => p.2.nodes).sum := by
  rw [← nodesEdges_eq]
  rfl

/-! ### Validity -/

/-- The point count `A` of a finite call (and `0` for a lattice call). -/
def pointCount : CallTree → ℕ
  | lattice _ _ => 0
  | finite _ _ A _ _ _ => A

/-- **Step 3** (two lattice calls) at a finite call of dimension `d`: at most two children, all
along `cutLattice` edges to lattice calls of rank `r` with `3r ≤ 2d` (Eq. (18)). -/
def CutStep (d : ℕ) (cs : List (EdgeKind × CallTree)) : Prop :=
  cs.length ≤ 2 ∧ ∀ p ∈ cs, p.1 = .cutLattice ∧ ∃ r cs', p.2 = lattice r cs' ∧ 3 * r ≤ 2 * d

/-- **Step 4** (one lattice call and its fibers) at a finite call `(D, d, A, s)`: every edge is a
`labelLattice` or a `fiber` edge; at most one label lattice, of rank `r` with `3r ≤ d`
(Eq. (18)); every fiber is a finite call of the same block with smaller dimension and with
`m ≤ a ≤ A` points, whose threshold in the same window is at most `s` (Lemma 6); and the squared
fiber sizes sum to at most `A²` (proof of Lemma 19). The paper's fibers are nonempty, `m = 1`. -/
def FiberStep (m D d A : ℕ) (s : ℝ) (cs : List (EdgeKind × CallTree)) : Prop :=
  (∀ p ∈ cs, p.1 = .labelLattice ∨ p.1 = .fiber) ∧
  (cs.filter fun p => p.1 = .labelLattice).length ≤ 1 ∧
  (∀ p ∈ cs, p.1 = .labelLattice → ∃ r cs', p.2 = lattice r cs' ∧ 3 * r ≤ d) ∧
  (∀ p ∈ cs, p.1 = .fiber → ∃ d' a s' k' cs', p.2 = finite D d' a s' k' cs' ∧ d' < d ∧
    m ≤ a ∧ a ≤ A ∧ (window a = window A → 2 ≤ a → s' ≤ s)) ∧
  ((cs.filter fun p => p.1 = .fiber).map fun p => p.2.pointCount ^ 2).sum ≤ A ^ 2

/-- **Step 5** (spanning stars) at a finite call `(D, d, A, s)` with `k` pivots: `1 ≤ k ≤ A` and
`k log₂ A ≤ 16 d` (Eq. (34)); every edge is a `level` or a `starLattice` edge; every level child
is a finite call of the same block with smaller dimension and at most `A` points, whose reciprocal
threshold in the same window exceeds `1/s` by at least one (Eq. (9)); at most `kA²` level
children; and at most `A^k` star lattices, of rank `r` with `2r ≤ d` (Eq. (18)). -/
def StarStep (D d A : ℕ) (s : ℝ) (k : ℕ) (cs : List (EdgeKind × CallTree)) : Prop :=
  1 ≤ k ∧ k ≤ A ∧ k * Nat.log 2 A ≤ 16 * d ∧
  (∀ p ∈ cs, p.1 = .level ∨ p.1 = .starLattice) ∧
  (∀ p ∈ cs, p.1 = .level → ∃ d' a s' k' cs', p.2 = finite D d' a s' k' cs' ∧ d' < d ∧
    a ≤ A ∧ (window a = window A → 2 ≤ a → 1 / s ≤ 1 / s' - 1)) ∧
  (cs.filter fun p => p.1 = .level).length ≤ k * A ^ 2 ∧
  (cs.filter fun p => p.1 = .starLattice).length ≤ A ^ k ∧
  (∀ p ∈ cs, p.1 = .starLattice → ∃ r cs', p.2 = lattice r cs' ∧ 2 * r ≤ d)

/-- Validity of a recursion tree whose fibers have at least `m` points. A rank-`D` lattice call
has at most `D` children, all finite calls of block `D` and dimension at most `D`. A finite call
has `A ≤ 3^d` and `d ≤ D`; it is a leaf in the base cases `A ≤ 1` or `h = window A < g(D)`;
otherwise `0 < s`, `1/s ≤ M_h` when `D ≥ 2^192` (Eq. (7)), and its children come from Step 3,
Step 4 or Step 5. `Valid` is `ValidWith 1`; `ValidWith 0` is the variant without nonempty fibers,
see `CallTree.not_leaves_bounded_of_validWith_zero`. -/
inductive ValidWith (m : ℕ) : CallTree → Prop
  | lattice {D : ℕ} {cs : List CallTree} (hlen : cs.length ≤ D)
      (hshape : ∀ c ∈ cs, ∃ d A s k ccs, c = CallTree.finite D d A s k ccs ∧ d ≤ D)
      (hvalid : ∀ c ∈ cs, ValidWith m c) :
      ValidWith m (CallTree.lattice D cs)
  | finite {D d A : ℕ} {s : ℝ} {k : ℕ} {cs : List (EdgeKind × CallTree)}
      (hvalid : ∀ p ∈ cs, ValidWith m p.2) (hA : A ≤ 3 ^ d) (hd : d ≤ D)
      (hbase : A ≤ 1 ∨ window A < largeShellCutoff D → cs = [])
      (hlarge : 2 ≤ A → largeShellCutoff D ≤ window A →
        0 < s ∧ (2 ^ 192 ≤ D → 1 / s ≤ levelBound D (window A)) ∧
        (CutStep d cs ∨ FiberStep m D d A s cs ∨ StarStep D d A s k cs)) :
      ValidWith m (CallTree.finite D d A s k cs)

/-- **Validity** of a recursion tree: the invariants that the paper proves about each step of
§3.3, used in the proof of Lemma 19 (fibers are nonempty). -/
def Valid (t : CallTree) : Prop :=
  t.ValidWith 1

end CallTree

/-! ### The potential -/

/-- The large-shell windows below `h`: the powers of two `h'` with `g(D) ≤ h' < h`. -/
def windowsBelow (D h : ℕ) : Finset ℕ :=
  (Finset.range h).filter fun h' => largeShellCutoff D ≤ h' ∧ h' = 2 ^ Nat.log 2 h'

/-- The charge bound `(1 + M_h)(1 + 6h)` of Eq. (35) for the level edges in window `h`. -/
noncomputable def windowCharge (D h : ℕ) : ℝ :=
  (1 + levelBound D h) * (1 + 6 * (h : ℝ))

/-- The level budget `(M_h − P + 1)(1 + 6h) + ∑_{g(D) ≤ h' < h} (1 + M_{h'})(1 + 6h')` at
reciprocal threshold `P = 1/s` in window `h`. -/
noncomputable def levelBudget (D h : ℕ) (P : ℝ) : ℝ :=
  (levelBound D h - P + 1) * (1 + 6 * (h : ℝ)) + ∑ h' ∈ windowsBelow D h, windowCharge D h'

/-- The remaining logarithmic budget of a finite call: `6Dd` for `D < 2^192`, the level budget in
a large window for `D ≥ 2^192`, and `0` otherwise. -/
noncomputable def finiteBudget (D d A : ℕ) (s : ℝ) : ℝ :=
  if D < 2 ^ 192 then 6 * D * d
  else if 2 ≤ A ∧ largeShellCutoff D ≤ window A then levelBudget D (window A) (1 / s) else 0

/-- The exponent `3 · 2^196 · D + d + finiteBudget` of the weight of a finite call. -/
noncomputable def finiteExponent (D d A : ℕ) (s : ℝ) : ℝ :=
  3 * 2 ^ 196 * D + d + finiteBudget D d A s

/-- The facts about a finite call `(D, d, A, s)` that its validity provides and that the
potential uses. -/
def FiniteFacts (D d A : ℕ) (s : ℝ) : Prop :=
  A ≤ 3 ^ d ∧ d ≤ D ∧ (2 ≤ A → largeShellCutoff D ≤ window A →
    0 < s ∧ (2 ^ 192 ≤ D → 1 / s ≤ levelBound D (window A)))

namespace CallTree

/-- The weight `2^Φ` of a node, the inductive form of the mass of Lemma 19: `2^{2^198 D}` at a
rank-`D` lattice call and `2^{3·2^196 D + d + E} · max(A, 1)²`, with `E = finiteBudget D d A s`,
at a finite call. -/
noncomputable def weight : CallTree → ℝ
  | lattice D _ => 2 ^ (2 ^ 198 * D)
  | finite D d A s _ _ => 2 ^ finiteExponent D d A s * ((max A 1 : ℕ) : ℝ) ^ 2

/-- A valid finite call satisfies `FiniteFacts`. -/
theorem ValidWith.finiteFacts {m D d A : ℕ} {s : ℝ} {k : ℕ} {cs : List (EdgeKind × CallTree)}
    (h : (CallTree.finite D d A s k cs).ValidWith m) : FiniteFacts D d A s := by
  cases h with
  | finite hvalid hA hd hbase hlarge =>
    exact ⟨hA, hd, fun h1 h2 => ⟨(hlarge h1 h2).1, (hlarge h1 h2).2.1⟩⟩

end CallTree

/-! ### The level budget and the window sums -/

/-- `M_h ≥ 0`. -/
theorem levelBound_nonneg (D h : ℕ) : 0 ≤ levelBound D h := by
  unfold levelBound
  positivity

/-- The window charges are nonnegative. -/
theorem windowCharge_nonneg (D h : ℕ) : 0 ≤ windowCharge D h :=
  mul_nonneg (by linarith [levelBound_nonneg D h]) (by positivity)

/-- The charges of the windows below `h` sum to a nonnegative number. -/
theorem sum_windowCharge_nonneg (D h : ℕ) : 0 ≤ ∑ h' ∈ windowsBelow D h, windowCharge D h' :=
  Finset.sum_nonneg fun _ _ => windowCharge_nonneg _ _

/-- For `P ≥ 0`, the level budget is at most the charges of the windows up to `h`. -/
theorem levelBudget_le_of_nonneg {D h : ℕ} {P : ℝ} (hP : 0 ≤ P) :
    levelBudget D h P ≤ windowCharge D h + ∑ h' ∈ windowsBelow D h, windowCharge D h' := by
  have h6 : (0 : ℝ) ≤ 1 + 6 * (h : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_right
    (show levelBound D h - P + 1 ≤ 1 + levelBound D h by linarith) h6
  unfold levelBudget windowCharge
  linarith

/-- For `P ≤ M_h`, the level budget is at least `1 + 6h` plus the charges below `h`. -/
theorem le_levelBudget {D h : ℕ} {P : ℝ} (hP : P ≤ levelBound D h) :
    1 + 6 * (h : ℝ) + ∑ h' ∈ windowsBelow D h, windowCharge D h' ≤ levelBudget D h P := by
  have h6 : (0 : ℝ) ≤ 1 + 6 * (h : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_right (show 1 ≤ levelBound D h - P + 1 by linarith) h6
  unfold levelBudget
  linarith

/-- The level budget is antitone in the reciprocal threshold. -/
theorem levelBudget_antitone {D h : ℕ} {P P' : ℝ} (hPP' : P ≤ P') :
    levelBudget D h P' ≤ levelBudget D h P := by
  have h6 : (0 : ℝ) ≤ 1 + 6 * (h : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_right
    (show levelBound D h - P' + 1 ≤ levelBound D h - P + 1 by linarith) h6
  unfold levelBudget
  linarith

/-- Raising the reciprocal threshold by at least one lowers the level budget by `1 + 6h`. -/
theorem levelBudget_add_le {D h : ℕ} {P P' : ℝ} (hPP' : P + 1 ≤ P') :
    levelBudget D h P' + (1 + 6 * (h : ℝ)) ≤ levelBudget D h P := by
  have h6 : (0 : ℝ) ≤ 1 + 6 * (h : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_right
    (show levelBound D h - P' + 1 + 1 ≤ levelBound D h - P + 1 by linarith) h6
  have e : (levelBound D h - P' + 1 + 1) * (1 + 6 * (h : ℝ)) =
      (levelBound D h - P' + 1) * (1 + 6 * (h : ℝ)) + (1 + 6 * (h : ℝ)) := by ring
  unfold levelBudget
  linarith

/-- The window `window A` is the power of two `2^{log₂ (window A)}`. -/
theorem window_eq_two_pow_log (A : ℕ) : window A = 2 ^ Nat.log 2 (window A) := by
  unfold window
  rw [Nat.log_pow (by norm_num)]

/-- A smaller large window `h₁ < h₂` carries at most the charges strictly below `h₂`. -/
theorem windowCharge_add_sum_le {D h₁ h₂ : ℕ} (h12 : h₁ < h₂) (hg : largeShellCutoff D ≤ h₁)
    (hpow : h₁ = 2 ^ Nat.log 2 h₁) :
    windowCharge D h₁ + ∑ h' ∈ windowsBelow D h₁, windowCharge D h' ≤
      ∑ h' ∈ windowsBelow D h₂, windowCharge D h' := by
  have hnot : h₁ ∉ windowsBelow D h₁ := by simp [windowsBelow]
  have hsub : insert h₁ (windowsBelow D h₁) ⊆ windowsBelow D h₂ := by
    intro x hx
    rw [Finset.mem_insert] at hx
    simp only [windowsBelow, Finset.mem_filter, Finset.mem_range] at hx ⊢
    rcases hx with rfl | ⟨hx1, hx2, hx3⟩
    · exact ⟨h12, hg, hpow⟩
    · exact ⟨by omega, hx2, hx3⟩
  rw [← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => windowCharge_nonneg _ _

/-- `h ≤ D log₂ 3` for the window `h` of `2 ≤ A ≤ 3^D` (proof of Lemma 19). -/
theorem window_le_mul_logb {A D : ℕ} (hA : 2 ≤ A) (hA3 : A ≤ 3 ^ D) :
    (window A : ℝ) ≤ D * Real.logb 2 3 := by
  have h1 : 2 ^ window A ≤ 3 ^ D := (window_spec hA).1.trans hA3
  have h2 : (2 : ℝ) ^ (window A : ℝ) ≤ (3 : ℝ) ^ D := by
    rw [Real.rpow_natCast]
    exact_mod_cast h1
  rw [← Real.logb_pow]
  exact (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2 h2

/-- **Lemma 19, window charges**: the windows up to the window of `2 ≤ A ≤ 3^D` carry total
charge at most `5000 D`. -/
theorem windowCharge_add_sum_le_mul {D A : ℕ} (hD : 1 ≤ D) (hA : 2 ≤ A) (hA3 : A ≤ 3 ^ D)
    (hg : largeShellCutoff D ≤ window A) :
    windowCharge D (window A) + ∑ h' ∈ windowsBelow D (window A), windowCharge D h' ≤
      5000 * D := by
  have hnot : window A ∉ windowsBelow D (window A) := by simp [windowsBelow]
  rw [← Finset.sum_insert hnot]
  have hw := window_le_mul_logb hA hA3
  have h8 := eight_le_largeShellCutoff D
  refine sum_window_charge_le hD _ fun h hh => ?_
  rw [Finset.mem_insert] at hh
  rcases hh with rfl | hh
  · exact ⟨(window_spec hA).2.2, by omega, hw⟩
  · simp only [windowsBelow, Finset.mem_filter, Finset.mem_range] at hh
    refine ⟨⟨_, hh.2.2⟩, by omega, ?_⟩
    have : (h : ℝ) ≤ window A := by exact_mod_cast hh.1.le
    linarith

/-! ### The budget of a finite call -/

/-- The budget of a valid finite call is nonnegative. -/
theorem finiteBudget_nonneg {D d A : ℕ} {s : ℝ} (hf : FiniteFacts D d A s) :
    0 ≤ finiteBudget D d A s := by
  obtain ⟨-, -, hlarge⟩ := hf
  unfold finiteBudget
  split_ifs with h1 h2
  · positivity
  · obtain ⟨-, hM⟩ := hlarge h2.1 h2.2
    have := le_levelBudget (hM (by omega))
    have := sum_windowCharge_nonneg D (window A)
    have : (0 : ℝ) ≤ 1 + 6 * (window A : ℝ) := by positivity
    linarith
  · exact le_rfl

/-- The budget of a valid finite call is at most `2^195 D`. -/
theorem finiteBudget_le {D d A : ℕ} {s : ℝ} (hf : FiniteFacts D d A s) :
    finiteBudget D d A s ≤ 2 ^ 195 * D := by
  obtain ⟨hA3, hd, hlarge⟩ := hf
  unfold finiteBudget
  split_ifs with h1 h2
  · have h6 : 6 * D * d ≤ 2 ^ 195 * D := by
      have : 6 * d ≤ 2 ^ 195 := by omega
      calc 6 * D * d = 6 * d * D := by ring
        _ ≤ 2 ^ 195 * D := Nat.mul_le_mul_right D this
    exact_mod_cast h6
  · obtain ⟨hs, -⟩ := hlarge h2.1 h2.2
    have hD : 1 ≤ D := by omega
    have h3 := levelBudget_le_of_nonneg (D := D) (h := window A) (P := 1 / s) (by positivity)
    have h4 := windowCharge_add_sum_le_mul hD h2.1
      (hA3.trans (Nat.pow_le_pow_right (by norm_num) hd)) h2.2
    have h5 : (5000 : ℝ) * D ≤ 2 ^ 195 * D :=
      mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg D)
    linarith
  · positivity

/-- **Fiber edges** do not increase the budget (proof of Lemma 19): in the same window the
threshold does not increase (Lemma 6), and a smaller window only keeps the charges below. -/
theorem finiteBudget_fiber_le {D d A d' a : ℕ} {s s' : ℝ} (hA2 : 2 ≤ A)
    (hg : largeShellCutoff D ≤ window A) (hM : 2 ^ 192 ≤ D → 1 / s ≤ levelBound D (window A))
    (hf' : FiniteFacts D d' a s') (hdd' : d' ≤ d) (haA : a ≤ A)
    (hss' : window a = window A → 2 ≤ a → s' ≤ s) :
    finiteBudget D d' a s' ≤ finiteBudget D d A s := by
  obtain ⟨-, -, hlarge'⟩ := hf'
  unfold finiteBudget
  by_cases h1 : D < 2 ^ 192
  · simp only [h1, ↓reduceIte]
    have : (d' : ℝ) ≤ d := by exact_mod_cast hdd'
    have : (0 : ℝ) ≤ 6 * D := by positivity
    nlinarith
  · simp only [h1, ↓reduceIte, hA2, hg, and_self]
    have hpar := le_levelBudget (hM (by omega))
    have hS := sum_windowCharge_nonneg D (window A)
    have h6 : (0 : ℝ) ≤ 1 + 6 * (window A : ℝ) := by positivity
    split_ifs with h2
    · obtain ⟨hs', -⟩ := hlarge' h2.1 h2.2
      by_cases hw : window a = window A
      · rw [hw]
        exact levelBudget_antitone (one_div_le_one_div_of_le hs' (hss' hw h2.1))
      · have hlt : window a < window A := lt_of_le_of_ne (window_mono haA) hw
        have h3 := levelBudget_le_of_nonneg (D := D) (h := window a) (P := 1 / s')
          (by positivity)
        have h4 := windowCharge_add_sum_le hlt h2.2 (window_eq_two_pow_log a)
        linarith
    · linarith

/-- **Level edges** lower the budget by an amount `X` with `A³ ≤ 2^X` (proof of Lemma 19): for
`D ≥ 2^192` by `1 + 6h` with `A < 2^{2h}`, since `1/s` rises by one in the same window (Eq. (9))
and `1/s ≤ M_h` (Eq. (7)); for `D < 2^192` by `6D ≥ 6d` with `A ≤ 3^d`. -/
theorem finiteBudget_level_drop {D d A d' a : ℕ} {s s' : ℝ} (hA2 : 2 ≤ A)
    (hg : largeShellCutoff D ≤ window A) (hM : 2 ^ 192 ≤ D → 1 / s ≤ levelBound D (window A))
    (hA3 : A ≤ 3 ^ d) (hd : d ≤ D) (hf' : FiniteFacts D d' a s') (hdd' : d' < d)
    (haA : a ≤ A) (hss' : window a = window A → 2 ≤ a → 1 / s ≤ 1 / s' - 1) :
    ∃ X : ℕ, A ^ 3 ≤ 2 ^ X ∧ finiteBudget D d' a s' + X ≤ finiteBudget D d A s := by
  obtain ⟨-, -, hlarge'⟩ := hf'
  by_cases h1 : D < 2 ^ 192
  · refine ⟨6 * d, ?_, ?_⟩
    · calc A ^ 3 ≤ (3 ^ d) ^ 3 := Nat.pow_le_pow_left hA3 3
        _ ≤ (4 ^ d) ^ 3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by norm_num) d) 3
        _ = 2 ^ (6 * d) := by
          rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          ring_nf
    · unfold finiteBudget
      simp only [h1, ↓reduceIte]
      have h' : 6 * D * d' + 6 * d ≤ 6 * D * d := by
        have e1 : 6 * D * (d' + 1) ≤ 6 * D * d := Nat.mul_le_mul_left _ hdd'
        have e2 : 6 * d ≤ 6 * D := by omega
        rw [mul_add, mul_one] at e1
        linarith
      exact_mod_cast h'
  · refine ⟨6 * window A, ?_, ?_⟩
    · calc A ^ 3 ≤ (2 ^ (2 * window A)) ^ 3 := Nat.pow_le_pow_left (window_spec hA2).2.1.le 3
        _ = 2 ^ (6 * window A) := by
          rw [← pow_mul]
          ring_nf
    · unfold finiteBudget
      simp only [h1, ↓reduceIte, hA2, hg, and_self]
      have hpar := le_levelBudget (hM (by omega))
      have hS := sum_windowCharge_nonneg D (window A)
      push_cast
      split_ifs with h2
      · obtain ⟨hs', -⟩ := hlarge' h2.1 h2.2
        by_cases hw : window a = window A
        · rw [hw]
          have := levelBudget_add_le (D := D) (h := window A) (P := 1 / s) (P' := 1 / s')
            (by linarith [hss' hw h2.1])
          linarith
        · have hlt : window a < window A := lt_of_le_of_ne (window_mono haA) hw
          have h3 := levelBudget_le_of_nonneg (D := D) (h := window a) (P := 1 / s')
            (by positivity)
          have h4 := windowCharge_add_sum_le hlt h2.2 (window_eq_two_pow_log a)
          linarith
      · linarith

/-- `A^k ≤ 2^{32 d}` from `k log₂ A ≤ 16 d` (Eq. (34)) and `A ≥ 2`. -/
theorem pow_le_of_mul_log_le {A k d : ℕ} (hA2 : 2 ≤ A) (hk : k * Nat.log 2 A ≤ 16 * d) :
    A ^ k ≤ 2 ^ (32 * d) := by
  have hL : 1 ≤ Nat.log 2 A := Nat.le_log_of_pow_le (by norm_num) (by simpa using hA2)
  have h1 : A < 2 ^ (Nat.log 2 A + 1) := Nat.lt_pow_succ_log_self (by norm_num) A
  have h2 : A ≤ 2 ^ (2 * Nat.log 2 A) :=
    h1.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc A ^ k ≤ (2 ^ (2 * Nat.log 2 A)) ^ k := Nat.pow_le_pow_left h2 k
    _ = 2 ^ (2 * (k * Nat.log 2 A)) := by
      rw [← pow_mul]
      ring_nf
    _ ≤ 2 ^ (32 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### Weights along the recursion edges -/

namespace CallTree

/-- The weight of a rank-`D` lattice call. -/
theorem weight_lattice (D : ℕ) (cs : List CallTree) :
    (lattice D cs).weight = 2 ^ (2 ^ 198 * D) :=
  rfl

/-- The weight of a finite call. -/
theorem weight_finite (D d A : ℕ) (s : ℝ) (k : ℕ) (cs : List (EdgeKind × CallTree)) :
    (finite D d A s k cs).weight = 2 ^ finiteExponent D d A s * ((max A 1 : ℕ) : ℝ) ^ 2 :=
  rfl

/-- Weights are nonnegative. -/
theorem weight_nonneg (t : CallTree) : 0 ≤ t.weight := by
  cases t with
  | lattice D cs => rw [weight_lattice]; positivity
  | finite D d A s k cs => rw [weight_finite]; positivity

/-- A natural power of two is at most a real power of two with a larger exponent. -/
theorem two_pow_le_two_rpow {n : ℕ} {x : ℝ} (h : (n : ℝ) ≤ x) : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ x := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- A real power of two is at most a natural power of two with a larger exponent. -/
theorem two_rpow_le_two_pow {x : ℝ} {n : ℕ} (h : x ≤ n) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ n := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- A finite call with nonnegative budget has weight at least `2^{3·2^196 D}`. -/
theorem two_pow_le_weight_finite {D d A : ℕ} {s : ℝ} {k : ℕ} {cs : List (EdgeKind × CallTree)}
    (h0 : 0 ≤ finiteBudget D d A s) :
    (2 : ℝ) ^ (3 * 2 ^ 196 * D) ≤ (finite D d A s k cs).weight := by
  rw [weight_finite]
  have h1 : (2 : ℝ) ^ (3 * 2 ^ 196 * D) ≤ 2 ^ finiteExponent D d A s := by
    apply two_pow_le_two_rpow
    unfold finiteExponent
    push_cast
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h2 : (1 : ℝ) ≤ ((max A 1 : ℕ) : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast le_max_right A 1)
  have h3 : (0 : ℝ) ≤ 2 ^ finiteExponent D d A s := by positivity
  calc (2 : ℝ) ^ (3 * 2 ^ 196 * D) ≤ 2 ^ finiteExponent D d A s := h1
    _ = 2 ^ finiteExponent D d A s * 1 := (mul_one _).symm
    _ ≤ 2 ^ finiteExponent D d A s * ((max A 1 : ℕ) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 h3

/-- **Lattice edges of fraction `1/2`** (Steps 3 and 4): a lattice child of rank `r` with
`3r ≤ 2d` has at most half the weight of its parent. -/
theorem two_mul_weight_lattice_le {D d A r : ℕ} {s : ℝ} {k : ℕ}
    {cs : List (EdgeKind × CallTree)} {cs' : List CallTree} (hD : 1 ≤ D) (hd : d ≤ D)
    (h0 : 0 ≤ finiteBudget D d A s) (hr : 3 * r ≤ 2 * d) :
    2 * (lattice r cs').weight ≤ (finite D d A s k cs).weight := by
  rw [weight_lattice]
  calc (2 : ℝ) * 2 ^ (2 ^ 198 * r) = 2 ^ (2 ^ 198 * r + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (3 * 2 ^ 196 * D) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := two_pow_le_weight_finite h0

/-- **Star lattice edges, fraction `1/(2A^k)`** (Step 5): a lattice child of rank `r` with
`2r ≤ d` has at most a `1/(2A^k)` fraction of the weight of its parent, as `A^k ≤ 2^{32d}`. -/
theorem star_weight_le {D d A r : ℕ} {s : ℝ} {k : ℕ} {cs : List (EdgeKind × CallTree)}
    {cs' : List CallTree} (hD : 1 ≤ D) (hd : d ≤ D) (h0 : 0 ≤ finiteBudget D d A s)
    (hAk : A ^ k ≤ 2 ^ (32 * d)) (hr : 2 * r ≤ d) :
    2 * (A : ℝ) ^ k * (lattice r cs').weight ≤ (finite D d A s k cs).weight := by
  rw [weight_lattice]
  have hAk' : (A : ℝ) ^ k ≤ 2 ^ (32 * d) := by exact_mod_cast hAk
  calc 2 * (A : ℝ) ^ k * 2 ^ (2 ^ 198 * r) ≤ 2 * 2 ^ (32 * d) * 2 ^ (2 ^ 198 * r) := by gcongr
    _ = 2 ^ (1 + 32 * d + 2 ^ 198 * r) := by rw [pow_add, pow_add, pow_one]
    _ ≤ 2 ^ (3 * 2 ^ 196 * D) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := two_pow_le_weight_finite h0

/-- **Fiber edges, fraction `a²/(2A²)`** (Step 4). -/
theorem fiber_weight_le {D d A d' a k k' : ℕ} {s s' : ℝ} {cs cs' : List (EdgeKind × CallTree)}
    (hA2 : 2 ≤ A) (hg : largeShellCutoff D ≤ window A)
    (hM : 2 ^ 192 ≤ D → 1 / s ≤ levelBound D (window A)) (hf' : FiniteFacts D d' a s')
    (hdd' : d' < d) (ha1 : 1 ≤ a) (haA : a ≤ A)
    (hss' : window a = window A → 2 ≤ a → s' ≤ s) :
    2 * (A : ℝ) ^ 2 * (finite D d' a s' k' cs').weight ≤
      (a : ℝ) ^ 2 * (finite D d A s k cs).weight := by
  have hb := finiteBudget_fiber_le hA2 hg hM hf' hdd'.le haA hss'
  have hexp : finiteExponent D d' a s' + 1 ≤ finiteExponent D d A s := by
    unfold finiteExponent
    have : (d' : ℝ) + 1 ≤ d := by exact_mod_cast (hdd' : d' + 1 ≤ d)
    linarith
  have h2 : 2 * (2 : ℝ) ^ finiteExponent D d' a s' ≤ 2 ^ finiteExponent D d A s := by
    calc 2 * (2 : ℝ) ^ finiteExponent D d' a s' = 2 ^ (finiteExponent D d' a s' + 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      _ ≤ 2 ^ finiteExponent D d A s := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  rw [weight_finite, weight_finite, max_eq_left ha1, max_eq_left (by omega : 1 ≤ A)]
  have hpos : (0 : ℝ) ≤ (A : ℝ) ^ 2 * (a : ℝ) ^ 2 := by positivity
  calc 2 * (A : ℝ) ^ 2 * (2 ^ finiteExponent D d' a s' * (a : ℝ) ^ 2)
      = (2 * 2 ^ finiteExponent D d' a s') * ((A : ℝ) ^ 2 * (a : ℝ) ^ 2) := by ring
    _ ≤ 2 ^ finiteExponent D d A s * ((A : ℝ) ^ 2 * (a : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right h2 hpos
    _ = (a : ℝ) ^ 2 * (2 ^ finiteExponent D d A s * (A : ℝ) ^ 2) := by ring

/-- **Level edges, fraction `1/(2kA²)`** (Step 5). -/
theorem level_weight_le {D d A d' a k k' : ℕ} {s s' : ℝ} {cs cs' : List (EdgeKind × CallTree)}
    (hA2 : 2 ≤ A) (hg : largeShellCutoff D ≤ window A)
    (hM : 2 ^ 192 ≤ D → 1 / s ≤ levelBound D (window A)) (hA3 : A ≤ 3 ^ d) (hd : d ≤ D)
    (hkA : k ≤ A) (hf' : FiniteFacts D d' a s') (hdd' : d' < d) (haA : a ≤ A)
    (hss' : window a = window A → 2 ≤ a → 1 / s ≤ 1 / s' - 1) :
    2 * (k : ℝ) * (A : ℝ) ^ 2 * (finite D d' a s' k' cs').weight ≤
      (finite D d A s k cs).weight := by
  obtain ⟨X, hX, hbX⟩ := finiteBudget_level_drop hA2 hg hM hA3 hd hf' hdd' haA hss'
  have hexp : finiteExponent D d' a s' + 1 + X ≤ finiteExponent D d A s := by
    unfold finiteExponent
    have : (d' : ℝ) + 1 ≤ d := by exact_mod_cast (hdd' : d' + 1 ≤ d)
    linarith
  have hka : (k : ℝ) * ((max a 1 : ℕ) : ℝ) ^ 2 ≤ 2 ^ X := by
    have h1 : max a 1 ≤ A := max_le haA (by omega)
    have h2 : k * (max a 1) ^ 2 ≤ 2 ^ X :=
      calc k * (max a 1) ^ 2 ≤ A * A ^ 2 := Nat.mul_le_mul hkA (Nat.pow_le_pow_left h1 2)
        _ = A ^ 3 := by ring
        _ ≤ 2 ^ X := hX
    exact_mod_cast h2
  have h3 : 2 * (2 : ℝ) ^ finiteExponent D d' a s' * 2 ^ (X : ℝ) ≤
      2 ^ finiteExponent D d A s := by
    calc 2 * (2 : ℝ) ^ finiteExponent D d' a s' * 2 ^ (X : ℝ) =
          2 ^ (finiteExponent D d' a s' + 1 + X) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  rw [Real.rpow_natCast] at h3
  rw [weight_finite, weight_finite, max_eq_left (by omega : 1 ≤ A)]
  have hpos : (0 : ℝ) ≤ 2 * 2 ^ finiteExponent D d' a s' * (A : ℝ) ^ 2 := by positivity
  calc 2 * (k : ℝ) * (A : ℝ) ^ 2 * (2 ^ finiteExponent D d' a s' * ((max a 1 : ℕ) : ℝ) ^ 2)
      = (2 * 2 ^ finiteExponent D d' a s' * (A : ℝ) ^ 2) *
          ((k : ℝ) * ((max a 1 : ℕ) : ℝ) ^ 2) := by ring
    _ ≤ (2 * 2 ^ finiteExponent D d' a s' * (A : ℝ) ^ 2) * 2 ^ X :=
      mul_le_mul_of_nonneg_left hka hpos
    _ = (2 * 2 ^ finiteExponent D d' a s' * 2 ^ X) * (A : ℝ) ^ 2 := by ring
    _ ≤ 2 ^ finiteExponent D d A s * (A : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (by positivity)

/-- A valid finite call of block `D` has weight at most `2^{(3·2^196 + 5 + 2^195) D}`. -/
theorem weight_finite_le {D d A : ℕ} {s : ℝ} {k : ℕ} {cs : List (EdgeKind × CallTree)}
    (hf : FiniteFacts D d A s) :
    (finite D d A s k cs).weight ≤ 2 ^ ((3 * 2 ^ 196 + 5 + 2 ^ 195) * D) := by
  have hb := finiteBudget_le hf
  obtain ⟨hA3, hd, -⟩ := hf
  rw [weight_finite]
  have h1 : (2 : ℝ) ^ finiteExponent D d A s ≤ 2 ^ ((3 * 2 ^ 196 + 1 + 2 ^ 195) * D) := by
    apply two_rpow_le_two_pow
    unfold finiteExponent
    push_cast
    have : (d : ℝ) ≤ D := by exact_mod_cast hd
    linarith
  have h2 : ((max A 1 : ℕ) : ℝ) ^ 2 ≤ 2 ^ (4 * D) := by
    have h3 : max A 1 ≤ 4 ^ D := max_le (hA3.trans ((Nat.pow_le_pow_right (by norm_num) hd).trans
      (Nat.pow_le_pow_left (by norm_num) D))) (Nat.one_le_pow _ _ (by norm_num))
    have h4 : (max A 1) ^ 2 ≤ 2 ^ (4 * D) :=
      calc (max A 1) ^ 2 ≤ (4 ^ D) ^ 2 := Nat.pow_le_pow_left h3 2
        _ = 2 ^ (4 * D) := by
          rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          ring_nf
    exact_mod_cast h4
  calc 2 ^ finiteExponent D d A s * ((max A 1 : ℕ) : ℝ) ^ 2
      ≤ 2 ^ ((3 * 2 ^ 196 + 1 + 2 ^ 195) * D) * 2 ^ (4 * D) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 2 ^ ((3 * 2 ^ 196 + 5 + 2 ^ 195) * D) := by
        rw [← pow_add]
        congr 1
        ring

/-! ### The mass inequality (33) at each node -/

/-- A sum of `l.length` terms, each at most `c`, is at most `l.length · c`. -/
theorem sum_map_le_length_mul {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ)
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length * c := by
  have := List.sum_le_length_nsmul (l.map f) c (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact h x hx)
  rwa [List.length_map, nsmul_eq_mul] at this

/-- At most `q` children, each with a `1/q` fraction of `W`, carry total weight at most `W`. -/
theorem sum_map_le_of_mul_le {α : Type*} {l : List α} {f : α → ℝ} {q W : ℝ} (hq : 0 < q)
    (hW : 0 ≤ W) (hlen : (l.length : ℝ) ≤ q) (h : ∀ x ∈ l, q * f x ≤ W) :
    (l.map f).sum ≤ W := by
  have h' : ∀ x ∈ l, f x ≤ W / q := fun x hx => by
    rw [le_div_iff₀ hq]
    linarith [h x hx]
  calc (l.map f).sum ≤ l.length * (W / q) := sum_map_le_length_mul l f _ h'
    _ ≤ q * (W / q) := mul_le_mul_of_nonneg_right hlen (div_nonneg hW hq.le)
    _ = W := by field_simp

/-- A sum of naturals, each at most a real number, is at most the sum of these reals. -/
theorem cast_sum_le {α : Type*} {l : List α} {f : α → ℕ} {g : α → ℝ}
    (h : ∀ x ∈ l, (f x : ℝ) ≤ g x) : (((l.map f).sum : ℕ) : ℝ) ≤ (l.map g).sum := by
  rw [Nat.cast_list_sum, List.map_map]
  exact List.sum_le_sum fun x hx => h x hx

/-- **Eq. (33) at a lattice call**: the at most `D` shell comparisons of a rank-`D` lattice call,
of fraction `1/D` each, carry at most its weight. -/
theorem sum_weight_lattice_le {m D : ℕ} {cs : List CallTree} (hlen : cs.length ≤ D)
    (hshape : ∀ c ∈ cs, ∃ d A s k ccs, c = finite D d A s k ccs ∧ d ≤ D)
    (hvalid : ∀ c ∈ cs, c.ValidWith m) : (cs.map weight).sum ≤ (lattice D cs).weight := by
  have hc : ∀ c ∈ cs, c.weight ≤ 2 ^ ((3 * 2 ^ 196 + 5 + 2 ^ 195) * D) := by
    intro c hc
    obtain ⟨d, A, s, k, ccs, rfl, -⟩ := hshape c hc
    exact weight_finite_le (hvalid _ hc).finiteFacts
  have h1 := sum_map_le_length_mul cs weight _ hc
  have h2 : (cs.length : ℝ) ≤ 2 ^ D := by
    have : cs.length < 2 ^ D := hlen.trans_lt Nat.lt_two_pow_self
    exact_mod_cast this.le
  rw [weight_lattice]
  calc (cs.map weight).sum ≤ cs.length * 2 ^ ((3 * 2 ^ 196 + 5 + 2 ^ 195) * D) := h1
    _ ≤ 2 ^ D * 2 ^ ((3 * 2 ^ 196 + 5 + 2 ^ 195) * D) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 ^ ((3 * 2 ^ 196 + 6 + 2 ^ 195) * D) := by
      rw [← pow_add]
      congr 1
      ring
    _ ≤ 2 ^ (2 ^ 198 * D) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right D (by norm_num))

/-- **Eq. (33) at a Step-3 node**: two lattices of fraction `1/2`. -/
theorem sum_weight_cutStep_le {D d A : ℕ} {s : ℝ} {k : ℕ} {cs : List (EdgeKind × CallTree)}
    (hD : 1 ≤ D) (hd : d ≤ D) (h0 : 0 ≤ finiteBudget D d A s) (h3 : CutStep d cs) :
    (cs.map fun p => p.2.weight).sum ≤ (finite D d A s k cs).weight := by
  obtain ⟨hlen, hcs⟩ := h3
  refine sum_map_le_of_mul_le (q := 2) (by norm_num) (weight_nonneg _) (by exact_mod_cast hlen)
    fun p hp => ?_
  obtain ⟨-, r, cs', hp2, hr⟩ := hcs p hp
  rw [hp2]
  exact two_mul_weight_lattice_le hD hd h0 hr

/-- **Eq. (33) at a Step-4 node**: the label lattice carries fraction `1/2` and the fibers of
sizes `a`, with `∑ a² ≤ A²`, fractions `a²/(2A²)`. -/
theorem sum_weight_fiberStep_le {m D d A : ℕ} {s : ℝ} {k : ℕ} {cs : List (EdgeKind × CallTree)}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (hd : d ≤ D) (hA2 : 2 ≤ A) (hg : largeShellCutoff D ≤ window A)
    (hM : 2 ^ 192 ≤ D → 1 / s ≤ levelBound D (window A)) (h0 : 0 ≤ finiteBudget D d A s)
    (hvalid : ∀ p ∈ cs, p.2.ValidWith m) (h4 : FiberStep m D d A s cs) :
    (cs.map fun p => p.2.weight).sum ≤ (finite D d A s k cs).weight := by
  obtain ⟨hkind, hlab1, hlab, hfib, hsum⟩ := h4
  have hW0 := weight_nonneg (finite D d A s k cs)
  rw [← List.sum_map_filter_add_sum_map_filter_not
    (fun p : EdgeKind × CallTree => p.1 = .labelLattice)]
  have hcongr : (cs.filter fun p => decide ¬(p.1 = EdgeKind.labelLattice)) =
      cs.filter fun p => p.1 = .fiber := by
    apply List.filter_congr
    intro p hp
    rcases hkind p hp with h | h <;> simp [h]
  rw [hcongr]
  have hlabel : ((cs.filter fun p => p.1 = .labelLattice).map fun p => p.2.weight).sum ≤
      (finite D d A s k cs).weight / 2 := by
    refine sum_map_le_of_mul_le (q := 1) one_pos (by linarith) (by exact_mod_cast hlab1)
      fun p hp => ?_
    obtain ⟨hpcs, hpl⟩ := List.mem_filter.1 hp
    obtain ⟨r, cs', hp2, hr⟩ := hlab p hpcs (by simpa using hpl)
    rw [hp2, one_mul]
    have := two_mul_weight_lattice_le (k := k) (cs := cs) (cs' := cs') hD hd h0
      (by omega : 3 * r ≤ 2 * d)
    linarith
  have hfiber : ((cs.filter fun p => p.1 = .fiber).map fun p => p.2.weight).sum ≤
      (finite D d A s k cs).weight / 2 := by
    have hpt : ∀ p ∈ cs.filter (fun p => p.1 = .fiber),
        2 * (A : ℝ) ^ 2 * p.2.weight ≤ (p.2.pointCount : ℝ) ^ 2 * (finite D d A s k cs).weight := by
      intro p hp
      obtain ⟨hpcs, hpf⟩ := List.mem_filter.1 hp
      obtain ⟨d', a, s', k', cs', hp2, hdd', hma, haA, hss'⟩ := hfib p hpcs (by simpa using hpf)
      have hv := hvalid p hpcs
      rw [hp2] at hv ⊢
      exact fiber_weight_le hA2 hg hM hv.finiteFacts hdd' (hm.trans hma) haA hss'
    have h1 := List.sum_le_sum hpt
    rw [List.sum_map_mul_left, List.sum_map_mul_right] at h1
    have h2 : ((cs.filter fun p => p.1 = .fiber).map fun p => (p.2.pointCount : ℝ) ^ 2).sum ≤
        (A : ℝ) ^ 2 := by
      have : ((((cs.filter fun p => p.1 = .fiber).map fun p => p.2.pointCount ^ 2).sum : ℕ) : ℝ)
          ≤ ((A ^ 2 : ℕ) : ℝ) := by exact_mod_cast hsum
      have e : (Nat.cast ∘ fun p : EdgeKind × CallTree => p.2.pointCount ^ 2) =
          fun p : EdgeKind × CallTree => ((p.2.pointCount : ℝ)) ^ 2 := by
        funext p
        simp
      rw [Nat.cast_list_sum, List.map_map, e] at this
      push_cast at this
      exact this
    have hA0 : (0 : ℝ) < (A : ℝ) ^ 2 := pow_pos (by exact_mod_cast (by omega : 0 < A)) 2
    have h3 : (A : ℝ) ^ 2 * (2 * ((cs.filter fun p => p.1 = .fiber).map
        fun p => p.2.weight).sum) ≤ (A : ℝ) ^ 2 * (finite D d A s k cs).weight := by
      have := h1.trans (mul_le_mul_of_nonneg_right h2 hW0)
      linarith
    have := le_of_mul_le_mul_left h3 hA0
    linarith
  linarith

/-- **Eq. (33) at a Step-5 node**: at most `kA²` level comparisons of fraction `1/(2kA²)` and
at most `A^k` star lattices of fraction `1/(2A^k)`. -/
theorem sum_weight_starStep_le {m D d A : ℕ} {s : ℝ} {k : ℕ} {cs : List (EdgeKind × CallTree)}
    (hD : 1 ≤ D) (hd : d ≤ D) (hA3 : A ≤ 3 ^ d) (hA2 : 2 ≤ A)
    (hg : largeShellCutoff D ≤ window A) (hM : 2 ^ 192 ≤ D → 1 / s ≤ levelBound D (window A))
    (h0 : 0 ≤ finiteBudget D d A s) (hvalid : ∀ p ∈ cs, p.2.ValidWith m)
    (h5 : StarStep D d A s k cs) :
    (cs.map fun p => p.2.weight).sum ≤ (finite D d A s k cs).weight := by
  obtain ⟨hk1, hkA, hklog, hkind, hlev, hlevlen, hstarlen, hstar⟩ := h5
  have hW0 := weight_nonneg (finite D d A s k cs)
  rw [← List.sum_map_filter_add_sum_map_filter_not (fun p : EdgeKind × CallTree => p.1 = .level)]
  have hcongr : (cs.filter fun p => decide ¬(p.1 = EdgeKind.level)) =
      cs.filter fun p => p.1 = .starLattice := by
    apply List.filter_congr
    intro p hp
    rcases hkind p hp with h | h <;> simp [h]
  rw [hcongr]
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlevel : ((cs.filter fun p => p.1 = .level).map fun p => p.2.weight).sum ≤
      (finite D d A s k cs).weight / 2 := by
    refine sum_map_le_of_mul_le (q := k * (A : ℝ) ^ 2) (by positivity) (by linarith)
      (by exact_mod_cast hlevlen) fun p hp => ?_
    obtain ⟨hpcs, hpl⟩ := List.mem_filter.1 hp
    obtain ⟨d', a, s', k', cs', hp2, hdd', haA, hss'⟩ := hlev p hpcs (by simpa using hpl)
    have hv := hvalid p hpcs
    rw [hp2] at hv ⊢
    have := level_weight_le (k' := k') (cs := cs) (cs' := cs') hA2 hg hM hA3 hd hkA
      hv.finiteFacts hdd' haA hss'
    linarith
  have hstarsum : ((cs.filter fun p => p.1 = .starLattice).map fun p => p.2.weight).sum ≤
      (finite D d A s k cs).weight / 2 := by
    refine sum_map_le_of_mul_le (q := (A : ℝ) ^ k) (by positivity) (by linarith)
      (by exact_mod_cast hstarlen) fun p hp => ?_
    obtain ⟨hpcs, hps⟩ := List.mem_filter.1 hp
    obtain ⟨r, cs', hp2, hr⟩ := hstar p hpcs (by simpa using hps)
    rw [hp2]
    have := star_weight_le (k := k) (cs := cs) (cs' := cs') hD hd h0
      (pow_le_of_mul_log_le hA2 hklog) hr
    linarith
  linarith

/-! ### Leaves -/

/-- **Lemma 19 (mass distribution)**: in a valid tree with nonempty fibers, the number of leaves
is at most the weight of the root. -/
theorem leaves_le_weight {m : ℕ} (hm : 1 ≤ m) {t : CallTree} (h : t.ValidWith m) :
    (t.leaves : ℝ) ≤ t.weight := by
  induction h with
  | @lattice D cs hlen hshape hvalid ih =>
    rcases eq_or_ne cs [] with rfl | hcs
    · rw [leaves_lattice_nil, weight_lattice, Nat.cast_one]
      exact one_le_pow₀ (by norm_num)
    · rw [leaves_lattice_of_ne_nil hcs]
      exact (cast_sum_le fun c hc => ih c hc).trans (sum_weight_lattice_le hlen hshape hvalid)
  | @finite D d A s k cs hvalid hA hd hbase hlarge ih =>
    have hf : FiniteFacts D d A s :=
      ⟨hA, hd, fun h1 h2 => ⟨(hlarge h1 h2).1, (hlarge h1 h2).2.1⟩⟩
    have h0 := finiteBudget_nonneg hf
    rcases eq_or_ne cs [] with rfl | hcs
    · rw [leaves_finite_nil, Nat.cast_one]
      exact (one_le_pow₀ (by norm_num)).trans (two_pow_le_weight_finite h0)
    · have hA2 : 2 ≤ A := by
        by_contra hcon
        exact hcs (hbase (Or.inl (by omega)))
      have hg : largeShellCutoff D ≤ window A := by
        by_contra hcon
        exact hcs (hbase (Or.inr (by omega)))
      obtain ⟨-, hM, hstep⟩ := hlarge hA2 hg
      have hd1 : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with rfl | hpos
        · rw [pow_zero] at hA
          omega
        · exact hpos
      have hD : 1 ≤ D := hd1.trans hd
      rw [leaves_finite_of_ne_nil hcs]
      refine (cast_sum_le fun p hp => ih p hp).trans ?_
      rcases hstep with h3 | h4 | h5
      · exact sum_weight_cutStep_le hD hd h0 h3
      · exact sum_weight_fiberStep_le hm hD hd hA2 hg hM h0 hvalid h4
      · exact sum_weight_starStep_le hD hd hA hA2 hg hM h0 hvalid h5

/-! ### Depth and nodes -/

/-- The depth bound `6D + 1` at a rank-`D` lattice call and `5D + d` at a finite call: it drops
by at least one along every edge of a valid tree (proof of Theorem 3). -/
def heightBound : CallTree → ℕ
  | lattice D _ => 6 * D + 1
  | finite D d _ _ _ _ => 5 * D + d

/-- Every child of a finite call in Step 3, 4 or 5 is a lattice call of rank `r` with `3r ≤ 2d`
or a finite call of the same block with smaller dimension (Eq. (18), Proposition 2). -/
theorem child_shape {m D d A : ℕ} {s : ℝ} {k : ℕ} {cs : List (EdgeKind × CallTree)}
    (h : CutStep d cs ∨ FiberStep m D d A s cs ∨ StarStep D d A s k cs) :
    ∀ p ∈ cs, (∃ r cs', p.2 = lattice r cs' ∧ 3 * r ≤ 2 * d) ∨
      (∃ d' a s' k' cs', p.2 = finite D d' a s' k' cs' ∧ d' < d) := by
  intro p hp
  rcases h with ⟨-, h3⟩ | ⟨hkind, -, hlab, hfib, -⟩ | ⟨-, -, -, hkind, hlev, -, -, hstar⟩
  · obtain ⟨-, r, cs', h1, h2⟩ := h3 p hp
    exact Or.inl ⟨r, cs', h1, h2⟩
  · rcases hkind p hp with h | h
    · obtain ⟨r, cs', h1, h2⟩ := hlab p hp h
      exact Or.inl ⟨r, cs', h1, by omega⟩
    · obtain ⟨d', a, s', k', cs', h1, h2, -⟩ := hfib p hp h
      exact Or.inr ⟨d', a, s', k', cs', h1, h2⟩
  · rcases hkind p hp with h | h
    · obtain ⟨d', a, s', k', cs', h1, h2, -⟩ := hlev p hp h
      exact Or.inr ⟨d', a, s', k', cs', h1, h2⟩
    · obtain ⟨r, cs', h1, h2⟩ := hstar p hp h
      exact Or.inl ⟨r, cs', h1, by omega⟩

/-- A node whose children all have depth bound below `H` and at least one leaf satisfies
`nodes ≤ (H + 1) · leaves`. -/
theorem one_add_sum_le {α : Type*} {l : List α} {N L : α → ℕ} {H : ℕ} (hl : l ≠ [])
    (h : ∀ x ∈ l, 1 ≤ L x ∧ N x ≤ H * L x) :
    1 ≤ (l.map L).sum ∧ 1 + (l.map N).sum ≤ (H + 1) * (l.map L).sum := by
  have h1 : 1 ≤ (l.map L).sum := by
    obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    rw [List.map_cons, List.sum_cons]
    have := (h x (List.mem_cons_self ..)).1
    omega
  have h2 : (l.map N).sum ≤ (l.map fun x => H * L x).sum := List.sum_le_sum fun x hx => (h x hx).2
  rw [List.sum_map_mul_left] at h2
  refine ⟨h1, ?_⟩
  rw [add_mul, one_mul]
  omega

/-- **Theorem 3, depth**: a valid tree has at least one leaf and at most
`(heightBound + 1) · leaves` nodes. -/
theorem nodes_le_mul_leaves {m : ℕ} {t : CallTree} (h : t.ValidWith m) :
    1 ≤ t.leaves ∧ t.nodes ≤ (t.heightBound + 1) * t.leaves := by
  induction h with
  | @lattice D cs hlen hshape hvalid ih =>
    rcases eq_or_ne cs [] with rfl | hcs
    · rw [leaves_lattice_nil, nodes_lattice]
      exact ⟨le_rfl, by simp⟩
    · rw [leaves_lattice_of_ne_nil hcs, nodes_lattice]
      refine one_add_sum_le hcs fun c hc => ⟨(ih c hc).1, (ih c hc).2.trans ?_⟩
      obtain ⟨d, A, s, k, ccs, rfl, hd⟩ := hshape c hc
      exact Nat.mul_le_mul_right _ (by simp only [heightBound]; omega)
  | @finite D d A s k cs hvalid hA hd hbase hlarge ih =>
    rcases eq_or_ne cs [] with rfl | hcs
    · rw [leaves_finite_nil, nodes_finite]
      exact ⟨le_rfl, by simp⟩
    · have hA2 : 2 ≤ A := by
        by_contra hcon
        exact hcs (hbase (Or.inl (by omega)))
      have hg : largeShellCutoff D ≤ window A := by
        by_contra hcon
        exact hcs (hbase (Or.inr (by omega)))
      obtain ⟨-, -, hstep⟩ := hlarge hA2 hg
      have hd1 : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with rfl | hpos
        · rw [pow_zero] at hA
          omega
        · exact hpos
      rw [leaves_finite_of_ne_nil hcs, nodes_finite]
      refine one_add_sum_le hcs fun p hp => ⟨(ih p hp).1, (ih p hp).2.trans ?_⟩
      refine Nat.mul_le_mul_right _ ?_
      rcases child_shape hstep p hp with ⟨r, cs', h1, h2⟩ | ⟨d', a, s', k', cs', h1, h2⟩
      · rw [h1]
        simp only [heightBound]
        omega
      · rw [h1]
        simp only [heightBound]
        omega

/-- `6n + 2 ≤ 2^{3n}` for `n ≥ 1`. -/
theorem six_mul_add_two_le_two_pow {n : ℕ} (hn : 1 ≤ n) : 6 * n + 2 ≤ 2 ^ (3 * n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · norm_num
    · have := ih hpos
      rw [show 3 * (n + 1) = 3 * n + 3 by ring, pow_add]
      omega

end CallTree

/-! ### Theorem 3, tree bound -/

/-- **Theorem 3, tree bound** (via the mass distribution of Lemma 19): a valid recursion tree
whose root is a lattice call of rank `n` has at most `2^{C n}` leaves, for an absolute constant
`C`; here `C = 2^198`. -/
theorem CallTree.leaves_le {n : ℕ} {cs : List CallTree} (h : (CallTree.lattice n cs).Valid) :
    ((CallTree.lattice n cs).leaves : ℝ) ≤ 2 ^ (2 ^ 198 * n) :=
  CallTree.leaves_le_weight le_rfl h

/-- ... and at most `2^{C' n}` nodes in all; here `C' = 2^199`. -/
theorem CallTree.nodes_le {n : ℕ} {cs : List CallTree} (h : (CallTree.lattice n cs).Valid) :
    ((CallTree.lattice n cs).nodes : ℝ) ≤ 2 ^ (2 ^ 199 * n) := by
  have hv : (CallTree.lattice n cs).ValidWith 1 := h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcs : cs = [] := by
      cases hv with
      | lattice hlen _ _ => exact List.eq_nil_of_length_eq_zero (by omega)
    subst hcs
    rw [CallTree.nodes_lattice]
    simp
  · have h1 := (CallTree.nodes_le_mul_leaves hv).2
    have h2 := CallTree.leaves_le h
    have h3 : (CallTree.lattice n cs).nodes ≤ 2 ^ (3 * n) * (CallTree.lattice n cs).leaves :=
      h1.trans (Nat.mul_le_mul_right _ (CallTree.six_mul_add_two_le_two_pow hn))
    have h3' : ((CallTree.lattice n cs).nodes : ℝ) ≤
        (2 : ℝ) ^ (3 * n) * ((CallTree.lattice n cs).leaves : ℝ) := by
      exact_mod_cast h3
    calc ((CallTree.lattice n cs).nodes : ℝ)
        ≤ (2 : ℝ) ^ (3 * n) * ((CallTree.lattice n cs).leaves : ℝ) := h3'
      _ ≤ 2 ^ (3 * n) * 2 ^ (2 ^ 198 * n) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ ((3 + 2 ^ 198) * n) := by
        rw [← pow_add]
        congr 1
        ring
      _ ≤ 2 ^ (2 ^ 199 * n) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by norm_num))

/-! ### Nonempty fibers are necessary -/

/-- **Nonempty fibers are necessary.** If fibers may be empty (`ValidWith 0`: every invariant of
`Valid` except `1 ≤ a` for fiber children), no bound `2^{C n}` holds: a rank-`2048` lattice call
whose single finite child (`A = 2^{2048}`, window `2048 ≥ g(2048) = 1728`) takes Step 4 with
`N` empty fibers is valid and has `N` leaves, since empty fibers add `0` to `∑ a²`. -/
theorem CallTree.not_leaves_bounded_of_validWith_zero :
    ¬ ∃ C : ℕ, ∀ (n : ℕ) (cs : List CallTree), (CallTree.lattice n cs).ValidWith 0 →
      ((CallTree.lattice n cs).leaves : ℝ) ≤ 2 ^ (C * n) := by
  rintro ⟨C, hC⟩
  have hw : window (2 ^ 2048) = 2048 := by
    unfold window
    rw [Nat.log_pow (by norm_num), show (2048 : ℕ) = 2 ^ 11 by norm_num,
      Nat.log_pow (by norm_num)]
  have hg : largeShellCutoff 2048 = 1728 := by
    unfold largeShellCutoff
    rw [show 2 * 2048 = 2 ^ 12 by norm_num, Nat.clog_pow _ _ (by norm_num)]
    norm_num
  let e : CallTree := .finite 2048 0 0 1 0 []
  let N := 2 ^ (C * 2048) + 1
  let fibers : List (EdgeKind × CallTree) := List.replicate N (.fiber, e)
  have hmem : ∀ p ∈ fibers, p = (.fiber, e) := fun p hp => (List.mem_replicate.1 hp).2
  have he : e.ValidWith 0 :=
    .finite (fun p hp => absurd hp List.not_mem_nil) (by norm_num) (by norm_num) (fun _ => rfl)
      (fun h => absurd h (by norm_num))
  have hlab : (fibers.filter fun p => p.1 = .labelLattice) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    rw [hmem p hp]
    simp
  have hfstep : CallTree.FiberStep 0 2048 2048 (2 ^ 2048) 1 fibers := by
    refine ⟨fun p hp => Or.inr (by rw [hmem p hp]), by rw [hlab]; simp, fun p hp h => ?_,
      fun p hp _ => ?_, ?_⟩
    · rw [hmem p hp] at h
      exact absurd h (by simp)
    · rw [hmem p hp]
      exact ⟨0, 0, 1, 0, [], rfl, by norm_num, le_rfl, Nat.zero_le _, fun _ _ => le_rfl⟩
    · rw [List.sum_eq_zero]
      · exact Nat.zero_le _
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        rw [hmem p (List.mem_of_mem_filter hp)]
        rfl
  have ht : (CallTree.finite 2048 2048 (2 ^ 2048) 1 1 fibers).ValidWith 0 := by
    have h23 : 2 ^ 2048 ≤ 3 ^ 2048 := pow_le_pow_left₀ (by norm_num) (by norm_num) 2048
    refine .finite (fun p hp => by rw [hmem p hp]; exact he) h23 le_rfl ?_
      fun _ _ => ⟨by norm_num, fun h => absurd h (by norm_num), Or.inr (Or.inl hfstep)⟩
    rintro (h | h)
    · exact absurd h (not_le.2 (one_lt_pow₀ (by norm_num) (by norm_num)))
    · rw [hw, hg] at h
      exact absurd h (by norm_num)
  have hroot : (CallTree.lattice 2048 [.finite 2048 2048 (2 ^ 2048) 1 1 fibers]).ValidWith 0 := by
    refine .lattice (by rw [List.length_singleton]; norm_num) (fun c hc => ?_) (fun c hc => ?_)
    · rw [List.mem_singleton] at hc
      exact ⟨_, _, _, _, _, hc, le_rfl⟩
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact ht
  have hfib_ne : fibers ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [fibers, N] at this
  have hleaves : (CallTree.lattice 2048 [.finite 2048 2048 (2 ^ 2048) 1 1 fibers]).leaves = N := by
    rw [CallTree.leaves_lattice_of_ne_nil (List.cons_ne_nil _ _), List.map_singleton,
      List.sum_singleton, CallTree.leaves_finite_of_ne_nil hfib_ne]
    have : (fibers.map fun p => p.2.leaves) = List.replicate N 1 := by
      rw [List.map_replicate]
      rfl
    rw [this, List.sum_replicate, smul_eq_mul, mul_one]
  have h1 := hC 2048 _ hroot
  rw [hleaves] at h1
  have h2 : N ≤ 2 ^ (C * 2048) := by exact_mod_cast h1
  omega

/-! ### The constant must be large -/

namespace CallTree

/-- A chain of Step-5 calls of block `D`, each with `A` points and one pivot: the call at height
`i` has dimension `b + i`, reciprocal threshold `J + 1 − i`, and `A²` level children, all equal
to the call at height `i − 1`. -/
noncomputable def levelChain (D b A J : ℕ) : ℕ → CallTree
  | 0 => .finite D b A (1 / ((J + 1 : ℕ) : ℝ)) 1 []
  | i + 1 => .finite D (b + (i + 1)) A (1 / ((J + 1 - (i + 1) : ℕ) : ℝ)) 1
      (List.replicate (A ^ 2) (.level, levelChain D b A J i))

/-- The call at height `i` of the level chain. -/
theorem levelChain_eq (D b A J i : ℕ) :
    ∃ cs, levelChain D b A J i = .finite D (b + i) A (1 / ((J + 1 - i : ℕ) : ℝ)) 1 cs := by
  cases i with
  | zero => exact ⟨[], rfl⟩
  | succ i => exact ⟨_, rfl⟩

/-- The call at height `i` of the level chain has `(A²)^i` leaves. -/
theorem leaves_levelChain {D b A J : ℕ} (hA : 1 ≤ A) :
    ∀ i, (levelChain D b A J i).leaves = (A ^ 2) ^ i
  | 0 => rfl
  | i + 1 => by
    have hne : List.replicate (A ^ 2) (EdgeKind.level, levelChain D b A J i) ≠ [] := by
      rw [Ne, List.replicate_eq_nil_iff]
      exact pow_ne_zero 2 (by omega)
    rw [levelChain, leaves_finite_of_ne_nil hne, List.map_replicate, List.sum_replicate,
      smul_eq_mul, leaves_levelChain hA i, ← pow_succ']

/-- For `D < 2^192`, the level chain of height at most `J` is valid when the window of `A` is
large, `A ≤ 3^b`, `b + J ≤ D` and `log₂ A ≤ 16 b`. -/
theorem levelChain_valid {D b A J : ℕ} (hD : D < 2 ^ 192) (hA2 : 2 ≤ A)
    (hg : largeShellCutoff D ≤ window A) (hA3 : A ≤ 3 ^ b) (hbJ : b + J ≤ D)
    (hlog : Nat.log 2 A ≤ 16 * b) : ∀ i ≤ J, (levelChain D b A J i).ValidWith 1
  | 0, _ => .finite (fun p hp => absurd hp List.not_mem_nil) hA3 (by omega) (fun _ => rfl)
      fun _ _ => ⟨one_div_pos.2 (Nat.cast_pos.2 (by omega)), fun h => absurd h (by omega),
        Or.inl ⟨by simp, fun p hp => absurd hp List.not_mem_nil⟩⟩
  | i + 1, hi => by
    have ih := levelChain_valid hD hA2 hg hA3 hbJ hlog i (by omega)
    obtain ⟨cs, hcs⟩ := levelChain_eq D b A J i
    have hmem : ∀ p ∈ List.replicate (A ^ 2) (EdgeKind.level, levelChain D b A J i),
        p = (.level, levelChain D b A J i) := fun p hp => (List.mem_replicate.1 hp).2
    refine .finite (fun p hp => by rw [hmem p hp]; exact ih)
      (hA3.trans (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega)
      (fun h => absurd h (by omega)) fun _ _ => ⟨one_div_pos.2 (Nat.cast_pos.2 (by omega)),
        fun h => absurd h (by omega), Or.inr (Or.inr ⟨le_rfl, by omega, by omega,
          fun p hp => Or.inl (by rw [hmem p hp]), fun p hp _ => ?_, ?_, ?_, fun p hp h => ?_⟩)⟩
    · rw [hmem p hp]
      refine ⟨b + i, A, _, 1, cs, hcs, by omega, le_rfl, fun _ _ => ?_⟩
      rw [one_div_one_div, one_div_one_div]
      have : J + 1 - i = (J + 1 - (i + 1)) + 1 := by omega
      rw [this]
      push_cast
      linarith
    · exact (List.length_filter_le _ _).trans (by rw [List.length_replicate, one_mul])
    · rw [List.filter_eq_nil_iff.2 fun p hp => by rw [hmem p hp]; simp]
      simp
    · rw [hmem p hp] at h
      exact absurd h (by simp)

end CallTree

/-- **The constant must be large.** For block parameters `D < 2^192` the invariants control `1/s`
only through the dimension, so the level edges of a block can carry `Θ(D²)` logarithmic charge.
A chain of `2^190` Step-5 calls with `A = 2^{2^190}` points and `A²` level children each fits in a
lattice call of rank `n = 2^191` and has `2^{2^381}` leaves. Hence every constant `C` that works
in `CallTree.leaves_le` is at least `2^190`; `C = 2^198` is used there. -/
theorem CallTree.two_pow_le_of_leaves_le {C : ℕ}
    (hC : ∀ (n : ℕ) (cs : List CallTree), (CallTree.lattice n cs).Valid →
      ((CallTree.lattice n cs).leaves : ℝ) ≤ 2 ^ (C * n)) : 2 ^ 190 ≤ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ 190 := ⟨_, rfl⟩
  rw [← ht]
  have ht0 : 0 < t := by rw [ht]; positivity
  have hlogt : Nat.log 2 t = 190 := by rw [ht, Nat.log_pow (by norm_num)]
  have hlogA : Nat.log 2 (2 ^ t) = t := Nat.log_pow (by norm_num) t
  have hw : window (2 ^ t) = t := by
    unfold window
    rw [hlogA, hlogt, ht]
  have hg : largeShellCutoff (2 * t) = 192 ^ 3 := by
    unfold largeShellCutoff
    rw [show 2 * (2 * t) = 2 ^ 192 by rw [ht]; ring, Nat.clog_pow _ _ (by norm_num)]
    norm_num
  have hg' : largeShellCutoff (2 * t) ≤ window (2 ^ t) := by
    rw [hg, hw, ht]
    norm_num
  have hA1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hA2 : 2 ≤ 2 ^ t :=
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht0
  have hA3 : 2 ^ t ≤ 3 ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
  have hD : 2 * t < 2 ^ 192 := by
    rw [ht]
    norm_num
  have hvalid := CallTree.levelChain_valid hD hA2 hg' hA3 (by omega : t + t ≤ 2 * t)
    (by rw [hlogA]; omega) t le_rfl
  obtain ⟨cs, hcs⟩ := CallTree.levelChain_eq (2 * t) t (2 ^ t) t t
  have hroot :
      (CallTree.lattice (2 * t) [CallTree.levelChain (2 * t) t (2 ^ t) t t]).ValidWith 1 := by
    refine .lattice (by rw [List.length_singleton]; omega) (fun c hc => ?_) (fun c hc => ?_)
    · exact ⟨_, _, _, _, _, (List.mem_singleton.1 hc).trans hcs, by omega⟩
    · rw [List.mem_singleton.1 hc]
      exact hvalid
  have h1 := hC _ _ hroot
  rw [CallTree.leaves_lattice_of_ne_nil (List.cons_ne_nil _ _), List.map_singleton,
    List.sum_singleton, CallTree.leaves_levelChain hA1 t] at h1
  have h2 : ((2 ^ t) ^ 2) ^ t = 2 ^ (t * (2 * t)) := by
    rw [← pow_mul, ← pow_mul]
  rw [h2] at h1
  have h3 : 2 ^ (t * (2 * t)) ≤ 2 ^ (C * (2 * t)) := by exact_mod_cast h1
  exact Nat.le_of_mul_le_mul_right ((Nat.pow_le_pow_iff_right (by norm_num)).1 h3) (by omega)

end SingleExponentialLIP
