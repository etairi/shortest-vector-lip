import SingleExponentialLIP.Algorithm.GenCoroutine
import SingleExponentialLIP.Algorithm.AssemblyTab

/-!
# Lemma 18 as a coroutine: the assembly with an explicit stack

`Algorithm/AssemblyTab.lean` restates the recursion of Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors* (§5.2, the assembly of indexed point
sets) on first-order instances: `assemblyTabF Bs F O H fuel G G' T`, a fuel recursion whose node
`asmTabStep` rejects, returns the zero coset, solves a leaf (`asmTabLeaf`) or splits
(`asmTabSplit`: Lemma 16 through `Bs`, then for each element `t` of its transversal the first
calls `asmTabFirst` tabulated by `asmTabTable`, one second call `asmTabSecond` whose instance
depends on their answers, and the merge `asmMerge`). The word RAM has no recursion, so this module
presents the node as a coroutine of `Algorithm/GenCoroutine.lean` with requests and arguments
`AsmTab n n'` and answers `Option (CosetF n n')`, and runs the recursion on the generic machine.

## The coroutine (`asmCo Bs F O H G G'`)

1. Start (`asmCoStart`): the tests of `asmTabStep`; a rejection, the zero coset and a leaf finish
   at once. A split node computes its frame (`asmCoFrameOf`: the node, Lemma 16's transversal `R`,
   the child bases `B₁ = M ∩ E₁`, `B₂ = M ∩ E₂` and the restricted generators, computed once) and
   enters the transversal loop.
2. The transversal loop (`asmCoNext`): the next element `t` relabels the node (`AsmTab.relabel`)
   and starts the table loop on the label pairs `(a, a') ∈ π₁ Y × π₁ Z` (`asmCoPairs`); with no
   element left, the second-call answers are merged (Lemma 17).
3. The table loop (`asmCoAdvance`): a pair failing the point-count test of `asmTabFirst`
   (`asmCoTest`) gets the row `none` with no request; at a pair passing it, the first call
   (`asmCoFirstReq`, `AsmTab.firstCall`) is requested, suspending in `AsmCoState.first`, and its
   answer is stored. After the last pair the second call (`asmCoSecondReq`, `AsmTab.secondCall`) is
   requested on the completed table, suspending in `AsmCoState.second`; its answer joins the merge
   list and the transversal loop continues.

The states (`AsmCoState`) are first-order: the frame (an instance, a list of integer matrices, two
lists of vectors and two lists of integer matrices); the transversal elements still to visit; in
the table phase, the relabeled node (an instance), the rows stored so far (most recent first: label
pairs with optional compact cosets), the pair being answered and the pairs after it; and the merge
list so far (optional compact cosets, most recent first). Their memory representations are built
from those of `WordRAM/Machine/Step4Co.lean` (instances `AsmTabAt`, tables, keys, cosets).

## Main results

* **`asmCo_computes`**: `(asmCo Bs F O H G G').Computes (asmTabStep Bs F O H G G') (asmCoFuel Bs H
  G)`: for every answering function, the coroutine computes one node of `assemblyTabF`.
* **`asmCo_callsOf`**: its requests are exactly the invocations `asmTabCalls Bs H G f T` of the node.
* `fuelRec_asmTabStep`: `GMachine.fuelRec none (asmTabStep …) (k + 1) = assemblyTabF … k`.
* **`gMachineRun_asmCo`**: started on `T` with fuel `fuel + 1`, the machine outputs
  `assemblyTabF Bs F O H fuel G G' T` for every gas at least `2 · asmCoNodes … (fuel + 1) T`.
* **The node count** (`asmCoNodes_eq_size`): for `T.w ≤ fuel` and valid label data, the executed
  call tree of the machine is the recursion tree `asmTabTree … fuel … T`, so (`asmCoNodes_le`,
  from `asmTabTree_size_le`, Lemma 18's call count) it has at most `2^{3(c+2) w} M²` nodes, where
  `w = T.w`, `M = |X|` (`T.pts.dedup.length ≥ 1`), and `c = Bs.c` (transversals of Lemma 16 of
  length at most `2^{c w}`); with `M = 0` the node is a leaf (`asmCoNodes_le_add_one`).
* **`gMachineRun_asmCo_of_size`**: under the hypotheses of `asmTabTree_size_le` (valid label data,
  nonempty pairwise disjoint pieces, `1 ≤ M`, `T.w ≤ fuel`), the gas
  `2 · 2^{3(c+2) w} · M²` suffices: `gMachineRun (asmCo Bs F O H G G') none gas (Config.init
  (fuel + 1) T) = some (assemblyTabF Bs F O H fuel G G' T)`.

## Notes

* No hypothesis is needed for the simulation (`asmCo_computes`, `gMachineRun_asmCo`): it is a pure
  restatement, for every answering function. The hypotheses of the node bound are those of
  `asmTabTree_size_le`, used only through the dimension decrease of the children
  (`asmTabCalls_w_lt`: each child has a smaller label dimension and valid label data).
* `assemblyTabF k` runs one node even at `k = 0` (with all recursive answers `none`); the machine,
  whose calls with no fuel are answered `none` without a node, therefore starts with fuel
  `fuel + 1`. Under `T.w ≤ fuel` the calls of fuel `0` never occur (the label dimension drops at
  each level), which is why the machine's nodes are exactly those of `asmTabTree … fuel`.
-/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace
open Submodule

variable {n n' : ℕ}

/-! ### The coroutine -/

section Defs

/-- A table of first-call answers: label pairs with optional compact cosets (`asmTabTable`); the
states keep it most recent row first. -/
abbrev AsmCoTable (n n' : ℕ) : Type :=
  List ((Vec n × Vec n) × Option (CosetF n n'))

/-- **The frame of a split node**, computed once by the first transition: the node, the left
transversal `R` of Lemma 16's subgroup `H` of the label group, the bases `B₁`, `B₂` of the child
label lattices `M ∩ E₁`, `M ∩ E₂`, and the generators of `H` restricted to `E₁`, `E₂`. -/
structure AsmCoFrame (n n' : ℕ) where
  /-- The node. -/
  node : AsmTab n n'
  /-- Lemma 16's left transversal `R` (label maps in the label basis of the node). -/
  R : List (GL (Fin node.w) ℤ)
  /-- A basis of `M ∩ E₁`, the label lattice of the second calls. -/
  B₁ : List (Vec n)
  /-- A basis of `M ∩ E₂`, the label lattice of the first calls. -/
  B₂ : List (Vec n)
  /-- The generators of `H` restricted to `E₁`, in the basis `B₁`. -/
  gens₁ : List (GL (Fin B₁.length) ℤ)
  /-- The generators of `H` restricted to `E₂`, in the basis `B₂`. -/
  gens₂ : List (GL (Fin B₂.length) ℤ)

/-- **The suspended states of the assembly** (first-order data: instances, integer matrices,
vectors and optional compact cosets). -/
inductive AsmCoState (n n' : ℕ) where
  /-- Waiting for the answer to the first call at the label pair `p` of the transversal element
  whose relabeled node is `T'`, with the transversal elements `ts` still to visit, the second-call
  answers `cands` of the elements before it (most recent first), the rows `tbl` of the pairs before
  `p` (most recent first) and the pairs `rest` after `p`. -/
  | first (fr : AsmCoFrame n n') (ts : List (GL (Fin fr.node.w) ℤ)) (T' : AsmTab n n')
      (cands : List (Option (CosetF n n'))) (tbl : AsmCoTable n n') (p : Vec n × Vec n)
      (rest : List (Vec n × Vec n))
  /-- Waiting for the answer to the second call of a transversal element, with the transversal
  elements `ts` still to visit and the second-call answers `cands` of the elements before it (most
  recent first). -/
  | second (fr : AsmCoFrame n n') (ts : List (GL (Fin fr.node.w) ℤ))
      (cands : List (Option (CosetF n n')))

/-- **The frame of a split node** `T`: Lemma 16 on the label group (`AsmTab.splitOut`), its
transversal, the child bases `AsmTab.splitB₁`, `AsmTab.splitB₂` and the restricted generators
(`AsmTab.restrictGens`), exactly as `asmTabSecond` and `asmTabTable` use them. -/
def asmCoFrameOf (Bs : BalancedSplit) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (T : AsmTab n n') : AsmCoFrame n n' where
  node := T
  R := (T.splitOut Bs G).2.1
  B₁ := T.splitB₁ Bs H G
  B₂ := T.splitB₂ Bs H G
  gens₁ := T.restrictGens (T.splitB₁ Bs H G) (T.splitOut Bs G).1
  gens₂ := T.restrictGens (T.splitB₂ Bs H G) (T.splitOut Bs G).1

/-- The label pairs `(a, a') ∈ π₁ Y × π₁ Z` of the first calls of the relabeled node `T'`, in the
order of `asmTabTable`. -/
def asmCoPairs (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n') (T' : AsmTab n n') :
    List (Vec n × Vec n) :=
  (T'.Y.map (projF G fr.B₁)).dedup.flatMap fun a =>
    (T'.Z.map (projF G fr.B₁)).dedup.map fun a' => (a, a')

/-- **The first call** at the label pair `p` of the relabeled node `T'` (`AsmTab.firstCall`). -/
def asmCoFirstReq (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n') (T' : AsmTab n n')
    (p : Vec n × Vec n) : AsmTab n n' :=
  T'.firstCall fr.B₂ fr.gens₂ (projF G fr.B₁) (projF G fr.B₂) p.1 p.2

/-- **The test of a first call** (`asmTabFirst`): equal point counts. Exactly the pairs passing it
issue a request. -/
def asmCoTest (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n') (T' : AsmTab n n')
    (p : Vec n × Vec n) : Bool :=
  decide ((asmCoFirstReq G fr T' p).pts.dedup.length = (asmCoFirstReq G fr T' p).pts'.dedup.length)

/-- **The second call** of the relabeled node `T'` on the completed table `tbl`
(`AsmTab.secondCall`). -/
def asmCoSecondReq (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n') (T' : AsmTab n n')
    (tbl : AsmCoTable n n') : AsmTab n n' :=
  T'.secondCall fr.B₁ fr.gens₁ (projF G fr.B₁) (projF G fr.B₂) tbl

/-- **The table loop** of the transversal element whose relabeled node is `T'`, from the rows `tbl`
already stored (most recent first) and the label pairs `rest` still to visit: a pair failing the
test gets the row `none` with no request; at the first pair passing it, its first call is issued
(suspending in `first`); when no pair is left, the second call is issued on the completed table
(suspending in `second`). -/
def asmCoAdvance (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n')
    (ts : List (GL (Fin fr.node.w) ℤ)) (T' : AsmTab n n') (cands : List (Option (CosetF n n'))) :
    AsmCoTable n n' → List (Vec n × Vec n) →
      GYield (AsmCoState n n') (AsmTab n n') (Option (CosetF n n'))
  | tbl, [] => .call (asmCoSecondReq G fr T' tbl.reverse) (.second fr ts cands)
  | tbl, p :: rest =>
    if asmCoTest G fr T' p then .call (asmCoFirstReq G fr T' p) (.first fr ts T' cands tbl p rest)
    else asmCoAdvance G fr ts T' cands ((p, none) :: tbl) rest

/-- **The transversal loop**: the next transversal element `t` relabels the node and starts the
table loop on its label pairs; with no element left, the second-call answers (`cands`, most recent
first) are merged (Lemma 17, `asmMerge`). -/
def asmCoNext (O : MembershipOracle) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (fr : AsmCoFrame n n') :
    List (GL (Fin fr.node.w) ℤ) → List (Option (CosetF n n')) →
      GYield (AsmCoState n n') (AsmTab n n') (Option (CosetF n n'))
  | [], cands => .done (asmMerge O H fr.node.pts cands.reverse)
  | t :: ts, cands =>
    asmCoAdvance G fr ts (fr.node.relabel t) cands [] (asmCoPairs G fr (fr.node.relabel t))

/-- **The first transition** on an instance `T`: the tests of `asmTabStep`; a rejection, the zero
coset and a leaf (`asmTabLeaf`, no recursive call) finish at once; a split node enters the
transversal loop with its frame. -/
def asmCoStart (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (T : AsmTab n n') :
    GYield (AsmCoState n n') (AsmTab n n') (Option (CosetF n n')) :=
  if T.pts.dedup.length ≠ T.pts'.dedup.length then .done none
  else if T.pts.dedup.length = 0 then .done (some (zeroCosetF n n'))
  else if T.w ≤ 1 then .done (asmTabLeaf F O H G G' T)
  else asmCoNext O H G (asmCoFrameOf Bs H G T) (asmCoFrameOf Bs H G T).R []

/-- **Resuming the assembly** with the answer `a` to the last request: after a first call, its row
is stored and the table loop continues; after a second call, the answer joins the merge list and
the transversal loop continues. -/
def asmCoResume (O : MembershipOracle) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) :
    AsmCoState n n' → Option (CosetF n n') →
      GYield (AsmCoState n n') (AsmTab n n') (Option (CosetF n n'))
  | .first fr ts T' cands tbl p rest, a => asmCoAdvance G fr ts T' cands ((p, a) :: tbl) rest
  | .second fr ts cands, a => asmCoNext O H G fr ts (a :: cands)

/-- **One node of Lemma 18 as a coroutine**: requests and arguments are first-order instances
`AsmTab n n'`, answers optional compact cosets; state type `AsmCoState`, first transition
`asmCoStart`, resumption `asmCoResume`. -/
def asmCo (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    GStepCo (AsmTab n n') (AsmTab n n') (Option (CosetF n n')) where
  σ := AsmCoState n n'
  start := asmCoStart Bs F O H G G'
  resume := asmCoResume O H G

/-- The requests of the transversal elements `ts`: for each, one per label pair and the second
call. -/
def asmCoTsFuel (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n')
    (ts : List (GL (Fin fr.node.w) ℤ)) : ℕ :=
  (ts.map fun t => (asmCoPairs G fr (fr.node.relabel t)).length + 1).sum

/-- **The request budget of a node**: for each transversal element, one request per label pair of
its first calls and one for its second call (`asmCoFuel_le`: at most `|R| (|Y| |Z| + 1)`). -/
def asmCoFuel (Bs : BalancedSplit) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (T : AsmTab n n') : ℕ :=
  asmCoTsFuel G (asmCoFrameOf Bs H G T) (asmCoFrameOf Bs H G T).R

/-- The second call of the transversal element `t` when the first calls are answered by `f`. -/
def asmCoSecondOf (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n')
    (f : AsmTab n n' → Option (CosetF n n')) (t : GL (Fin fr.node.w) ℤ) : AsmTab n n' :=
  asmCoSecondReq G fr (fr.node.relabel t) ((asmCoPairs G fr (fr.node.relabel t)).map fun p =>
    (p, asmTabFirst f (asmCoFirstReq G fr (fr.node.relabel t) p)))

/-- The first calls requested for the transversal element `t`: those of the label pairs passing
the test, in order. -/
def asmCoFirstCallsOf (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n')
    (t : GL (Fin fr.node.w) ℤ) : List (AsmTab n n') :=
  ((asmCoPairs G fr (fr.node.relabel t)).filter (asmCoTest G fr (fr.node.relabel t))).map
    (asmCoFirstReq G fr (fr.node.relabel t))

end Defs

/-! ### Unfolding -/

section Unfold

variable (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- Running `asmCo` is running its transitions `asmCoStart` and `asmCoResume`. -/
theorem run_asmCo (f : AsmTab n n' → Option (CosetF n n')) (k : ℕ) (T : AsmTab n n') :
    GYield.run (asmCo Bs F O H G G').resume f k ((asmCo Bs F O H G G').start T) =
      GYield.run (asmCoResume O H G) f k (asmCoStart Bs F O H G G' T) :=
  rfl

/-- The requests of `asmCo` are those of its transitions `asmCoStart` and `asmCoResume`. -/
theorem calls_asmCo (f : AsmTab n n' → Option (CosetF n n')) (k : ℕ) (T : AsmTab n n') :
    GYield.calls (asmCo Bs F O H G G').resume f k ((asmCo Bs F O H G G').start T) =
      GYield.calls (asmCoResume O H G) f k (asmCoStart Bs F O H G G' T) :=
  rfl

variable (fr : AsmCoFrame n n') (ts : List (GL (Fin fr.node.w) ℤ)) (T' : AsmTab n n')
  (cands : List (Option (CosetF n n'))) (tbl : AsmCoTable n n')

/-- The table loop with no pair left issues the second call on the completed table. -/
theorem asmCoAdvance_nil :
    asmCoAdvance G fr ts T' cands tbl [] =
      .call (asmCoSecondReq G fr T' tbl.reverse) (.second fr ts cands) := by
  rw [asmCoAdvance]

/-- At a pair passing the test, the table loop issues its first call. -/
theorem asmCoAdvance_cons_of_true (rest : List (Vec n × Vec n)) {p : Vec n × Vec n}
    (hp : asmCoTest G fr T' p = true) :
    asmCoAdvance G fr ts T' cands tbl (p :: rest) =
      .call (asmCoFirstReq G fr T' p) (.first fr ts T' cands tbl p rest) := by
  rw [asmCoAdvance, ite_eq_left hp]

/-- At a pair failing the test, the table loop stores `none` and goes on. -/
theorem asmCoAdvance_cons_of_false (rest : List (Vec n × Vec n)) {p : Vec n × Vec n}
    (hp : asmCoTest G fr T' p = false) :
    asmCoAdvance G fr ts T' cands tbl (p :: rest) =
      asmCoAdvance G fr ts T' cands ((p, none) :: tbl) rest := by
  rw [asmCoAdvance, ite_eq_right (by simp [hp])]

/-- With no transversal element left, the second-call answers are merged. -/
theorem asmCoNext_nil :
    asmCoNext O H G fr [] cands = .done (asmMerge O H fr.node.pts cands.reverse) :=
  rfl

/-- The next transversal element relabels the node and starts the table loop. -/
theorem asmCoNext_cons (t : GL (Fin fr.node.w) ℤ) :
    asmCoNext O H G fr (t :: ts) cands =
      asmCoAdvance G fr ts (fr.node.relabel t) cands [] (asmCoPairs G fr (fr.node.relabel t)) :=
  rfl

/-- After a first call, its row is stored and the table loop continues. -/
theorem asmCoResume_first (p : Vec n × Vec n) (rest : List (Vec n × Vec n))
    (a : Option (CosetF n n')) :
    asmCoResume O H G (.first fr ts T' cands tbl p rest) a =
      asmCoAdvance G fr ts T' cands ((p, a) :: tbl) rest :=
  rfl

/-- After a second call, its answer joins the merge list and the transversal loop continues. -/
theorem asmCoResume_second (a : Option (CosetF n n')) :
    asmCoResume O H G (.second fr ts cands) a = asmCoNext O H G fr ts (a :: cands) :=
  rfl

/-- The budget of no transversal element is `0`. -/
theorem asmCoTsFuel_nil : asmCoTsFuel G fr [] = 0 :=
  rfl

/-- The budget of a transversal element: its label pairs and the second call. -/
theorem asmCoTsFuel_cons (t : GL (Fin fr.node.w) ℤ) :
    asmCoTsFuel G fr (t :: ts) =
      (asmCoPairs G fr (fr.node.relabel t)).length + 1 + asmCoTsFuel G fr ts := by
  unfold asmCoTsFuel
  rw [List.map_cons, List.sum_cons]

end Unfold

/-! ### The request budget -/

section Budget

/-- The pairs of two lists, in order, have `|L₁| · |L₂|` entries. -/
theorem asmCo_length_pairs {α β : Type*} (L₁ : List α) (L₂ : List β) :
    (L₁.flatMap fun a => L₂.map fun b => (a, b)).length = L₁.length * L₂.length := by
  induction L₁ with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    ring

/-- A relabeled node has at most `|Y| · |Z|` label pairs. -/
theorem length_asmCoPairs_le (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n')
    (T' : AsmTab n n') : (asmCoPairs G fr T').length ≤ T'.Y.length * T'.Z.length := by
  unfold asmCoPairs
  rw [asmCo_length_pairs]
  have h1 : (T'.Y.map (projF G fr.B₁)).dedup.length ≤ T'.Y.length :=
    (List.dedup_sublist _).length_le.trans (by simp)
  have h2 : (T'.Z.map (projF G fr.B₁)).dedup.length ≤ T'.Z.length :=
    (List.dedup_sublist _).length_le.trans (by simp)
  exact Nat.mul_le_mul h1 h2

/-- The budget of the transversal elements `ts` is at most `|ts| (|Y| |Z| + 1)`. -/
theorem asmCoTsFuel_le (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n') :
    ∀ ts : List (GL (Fin fr.node.w) ℤ),
      asmCoTsFuel G fr ts ≤ ts.length * (fr.node.Y.length * fr.node.Z.length + 1)
  | [] => by
    rw [asmCoTsFuel_nil]
    exact Nat.zero_le _
  | t :: ts => by
    have h1 := length_asmCoPairs_le G fr (fr.node.relabel t)
    have hZ : (fr.node.relabel t).Z.length = fr.node.Z.length := by
      show (fr.node.Z.map (fr.node.act t⁻¹)).length = _
      simp
    have hY : (fr.node.relabel t).Y.length = fr.node.Y.length := rfl
    rw [hY, hZ] at h1
    have h2 := asmCoTsFuel_le G fr ts
    rw [asmCoTsFuel_cons, List.length_cons, Nat.succ_mul]
    calc (asmCoPairs G fr (fr.node.relabel t)).length + 1 + asmCoTsFuel G fr ts
        ≤ fr.node.Y.length * fr.node.Z.length + 1 +
            ts.length * (fr.node.Y.length * fr.node.Z.length + 1) :=
          Nat.add_le_add (Nat.add_le_add_right h1 1) h2
      _ = ts.length * (fr.node.Y.length * fr.node.Z.length + 1) +
            (fr.node.Y.length * fr.node.Z.length + 1) := Nat.add_comm _ _

/-- **The request budget of a node** is at most `|R| (|Y| |Z| + 1)`, with `R` Lemma 16's
transversal: one request per label pair and one second call for each transversal element. -/
theorem asmCoFuel_le (Bs : BalancedSplit) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (T : AsmTab n n') :
    asmCoFuel Bs H G T ≤ (T.splitOut Bs G).2.1.length * (T.Y.length * T.Z.length + 1) :=
  asmCoTsFuel_le G (asmCoFrameOf Bs H G T) (asmCoFrameOf Bs H G T).R

end Budget

/-! ### The table and the requests of one transversal element -/

section Table

variable (G : Matrix (Fin n) (Fin n) ℚ) (f : AsmTab n n' → Option (CosetF n n'))
  (fr : AsmCoFrame n n') (T' : AsmTab n n')

/-- **The rows of the label pairs are the table of first-call answers** (`asmTabTable`). -/
theorem asmCoTable_eq :
    (asmCoPairs G fr T').map (fun p => (p, asmTabFirst f (asmCoFirstReq G fr T' p))) =
      asmTabTable f T' fr.B₂ fr.gens₂ (projF G fr.B₁) (projF G fr.B₂) := by
  unfold asmCoPairs asmTabTable
  rw [List.map_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  rw [List.map_map]
  rfl

/-- At a pair passing the test, the row is the answer to its first call. -/
theorem asmTabFirst_of_asmCoTest_true {p : Vec n × Vec n} (hp : asmCoTest G fr T' p = true) :
    asmTabFirst f (asmCoFirstReq G fr T' p) = f (asmCoFirstReq G fr T' p) := by
  unfold asmTabFirst
  rw [ite_eq_left (of_decide_eq_true hp)]

/-- At a pair failing the test, the row is `none`, whatever the answers are. -/
theorem asmTabFirst_of_asmCoTest_false {p : Vec n × Vec n} (hp : asmCoTest G fr T' p = false) :
    asmTabFirst f (asmCoFirstReq G fr T' p) = none := by
  unfold asmTabFirst
  rw [ite_eq_right (of_decide_eq_false hp)]

/-- **The second call of the frame of a node** is `asmTabSecond`. -/
theorem asmCoSecondOf_frameOf (Bs : BalancedSplit) (H : HermiteOracle) (T : AsmTab n n')
    (t : GL (Fin (asmCoFrameOf Bs H G T).node.w) ℤ) :
    asmCoSecondOf G (asmCoFrameOf Bs H G T) f t = asmTabSecond Bs H G f T t := by
  unfold asmCoSecondOf asmCoSecondReq asmTabSecond
  rw [asmCoTable_eq]
  rfl

/-- **The first calls requested at the frame of a node** are those of `asmTabFirstCalls`. -/
theorem asmCoFirstCallsOf_frameOf (Bs : BalancedSplit) (H : HermiteOracle) (T : AsmTab n n')
    (t : GL (Fin (asmCoFrameOf Bs H G T).node.w) ℤ) :
    asmCoFirstCallsOf G (asmCoFrameOf Bs H G T) t =
      asmTabFirstCalls (T.relabel t) (T.splitB₂ Bs H G)
        (T.restrictGens (T.splitB₂ Bs H G) (T.splitOut Bs G).1) (projF G (T.splitB₁ Bs H G))
        (projF G (T.splitB₂ Bs H G)) := by
  unfold asmCoFirstCallsOf asmCoPairs asmTabFirstCalls
  rw [List.filter_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  simp only [List.filter_map, List.map_map]
  rfl

end Table

/-! ### The coroutine computes one node -/

section Run

/-- **The table loop**: run from the stored rows `tbl` (most recent first) on the remaining label
pairs `rest`, with enough requests answered by `f` for the rest of the node, the coroutine ends with
the merge of the earlier answers `cands`, the answer of `f` to the second call on the completed
table, and the answers of the second calls of the later transversal elements `ts` (given the same
for the transversal loop on `ts`, `hts`). -/
theorem run_asmCoAdvance (O : MembershipOracle) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (f : AsmTab n n' → Option (CosetF n n')) (fr : AsmCoFrame n n')
    (ts : List (GL (Fin fr.node.w) ℤ)) (T' : AsmTab n n')
    (hts : ∀ (cands : List (Option (CosetF n n'))) (k : ℕ), asmCoTsFuel G fr ts ≤ k →
      GYield.run (asmCoResume O H G) f k (asmCoNext O H G fr ts cands) =
        some (asmMerge O H fr.node.pts
          (cands.reverse ++ ts.map fun t => f (asmCoSecondOf G fr f t)))) :
    ∀ (rest : List (Vec n × Vec n)) (tbl : AsmCoTable n n') (cands : List (Option (CosetF n n')))
      (k : ℕ), rest.length + 1 + asmCoTsFuel G fr ts ≤ k →
      GYield.run (asmCoResume O H G) f k (asmCoAdvance G fr ts T' cands tbl rest) =
        some (asmMerge O H fr.node.pts
          (((f (asmCoSecondReq G fr T' (tbl.reverse ++ rest.map fun p =>
            (p, asmTabFirst f (asmCoFirstReq G fr T' p))))) :: cands).reverse ++
            ts.map fun t => f (asmCoSecondOf G fr f t))) := by
  intro rest
  induction rest with
  | nil =>
    intro tbl cands k hk
    rw [List.length_nil] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [asmCoAdvance_nil, GYield.run_succ_call, asmCoResume_second, hts _ k (by omega),
      List.map_nil, List.append_nil]
  | cons p rest ih =>
    intro tbl cands k hk
    rw [List.length_cons] at hk
    by_cases hp : asmCoTest G fr T' p = true
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [asmCoAdvance_cons_of_true G fr ts T' cands tbl rest hp, GYield.run_succ_call,
        asmCoResume_first, ih _ _ k (by omega), List.map_cons,
        asmTabFirst_of_asmCoTest_true G f fr T' hp]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · have hp' : asmCoTest G fr T' p = false := by simpa using hp
      rw [asmCoAdvance_cons_of_false G fr ts T' cands tbl rest hp', ih _ _ k (by omega),
        List.map_cons, asmTabFirst_of_asmCoTest_false G f fr T' hp']
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **The transversal loop**: run on the transversal elements `ts` with the earlier answers `cands`
(most recent first) and enough requests answered by `f`, the coroutine ends with the merge of
`cands` and the answers of `f` to the second calls of `ts`. -/
theorem run_asmCoNext (O : MembershipOracle) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (f : AsmTab n n' → Option (CosetF n n')) (fr : AsmCoFrame n n') :
    ∀ (ts : List (GL (Fin fr.node.w) ℤ)) (cands : List (Option (CosetF n n'))) (k : ℕ),
      asmCoTsFuel G fr ts ≤ k →
      GYield.run (asmCoResume O H G) f k (asmCoNext O H G fr ts cands) =
        some (asmMerge O H fr.node.pts
          (cands.reverse ++ ts.map fun t => f (asmCoSecondOf G fr f t)))
  | [], cands, k, _ => by
    rw [asmCoNext_nil, GYield.run_done, List.map_nil, List.append_nil]
  | t :: ts, cands, k, hk => by
    rw [asmCoTsFuel_cons] at hk
    rw [asmCoNext_cons, run_asmCoAdvance O H G f fr ts (fr.node.relabel t)
      (run_asmCoNext O H G f fr ts) _ [] cands k (by omega)]
    simp only [List.reverse_nil, List.nil_append, List.reverse_cons, List.map_cons,
      List.append_assoc, List.singleton_append]
    rfl

/-- **The coroutine computes one node of Lemma 18**: for every way `f` of answering requests,
`asmCo Bs F O H G G'` started on `T` returns `asmTabStep Bs F O H G G' f T` within
`asmCoFuel Bs H G T` requests. -/
theorem asmCo_computes (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    (asmCo Bs F O H G G').Computes (asmTabStep Bs F O H G G') (asmCoFuel Bs H G) := by
  intro f T
  show GYield.run (asmCoResume O H G) f (asmCoFuel Bs H G T) (asmCoStart Bs F O H G G' T) =
    some (asmTabStep Bs F O H G G' f T)
  unfold asmCoStart asmTabStep
  by_cases h1 : T.pts.dedup.length ≠ T.pts'.dedup.length
  · rw [ite_eq_left h1, ite_eq_left h1, GYield.run_done]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : T.pts.dedup.length = 0
  · rw [ite_eq_left h2, ite_eq_left h2, GYield.run_done]
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : T.w ≤ 1
  · rw [ite_eq_left h3, ite_eq_left h3, GYield.run_done]
  rw [ite_eq_right h3, ite_eq_right h3, run_asmCoNext O H G f (asmCoFrameOf Bs H G T)
    (asmCoFrameOf Bs H G T).R [] (asmCoFuel Bs H G T) le_rfl]
  unfold asmTabSplit
  simp only [List.reverse_nil, List.nil_append]
  congr 2
  exact List.map_congr_left fun t _ => by rw [asmCoSecondOf_frameOf]

/-- **The table loop, requests**: the first calls of the remaining pairs passing the test, then the
second call on the completed table, then the requests of the transversal loop on `ts` (given them,
`hts`). -/
theorem calls_asmCoAdvance (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (f : AsmTab n n' → Option (CosetF n n'))
    (fr : AsmCoFrame n n') (ts : List (GL (Fin fr.node.w) ℤ)) (T' : AsmTab n n')
    (hts : ∀ (cands : List (Option (CosetF n n'))) (k : ℕ), asmCoTsFuel G fr ts ≤ k →
      GYield.calls (asmCoResume O H G) f k (asmCoNext O H G fr ts cands) =
        ts.flatMap fun t => asmCoFirstCallsOf G fr t ++ [asmCoSecondOf G fr f t]) :
    ∀ (rest : List (Vec n × Vec n)) (tbl : AsmCoTable n n') (cands : List (Option (CosetF n n')))
      (k : ℕ), rest.length + 1 + asmCoTsFuel G fr ts ≤ k →
      GYield.calls (asmCoResume O H G) f k (asmCoAdvance G fr ts T' cands tbl rest) =
        (rest.filter (asmCoTest G fr T')).map (asmCoFirstReq G fr T') ++
          asmCoSecondReq G fr T' (tbl.reverse ++ rest.map fun p =>
            (p, asmTabFirst f (asmCoFirstReq G fr T' p))) ::
          ts.flatMap fun t => asmCoFirstCallsOf G fr t ++ [asmCoSecondOf G fr f t] := by
  intro rest
  induction rest with
  | nil =>
    intro tbl cands k hk
    rw [List.length_nil] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [asmCoAdvance_nil, GYield.calls_succ_call, asmCoResume_second, hts _ k (by omega),
      List.map_nil, List.append_nil, List.filter_nil, List.map_nil, List.nil_append]
  | cons p rest ih =>
    intro tbl cands k hk
    rw [List.length_cons] at hk
    by_cases hp : asmCoTest G fr T' p = true
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [asmCoAdvance_cons_of_true G fr ts T' cands tbl rest hp, GYield.calls_succ_call,
        asmCoResume_first, ih _ _ k (by omega), List.filter_cons_of_pos hp, List.map_cons,
        List.map_cons, asmTabFirst_of_asmCoTest_true G f fr T' hp]
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    · have hp' : asmCoTest G fr T' p = false := by simpa using hp
      rw [asmCoAdvance_cons_of_false G fr ts T' cands tbl rest hp', ih _ _ k (by omega),
        List.filter_cons_of_neg hp, List.map_cons, asmTabFirst_of_asmCoTest_false G f fr T' hp']
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **The transversal loop, requests**: for each remaining transversal element, its first calls
passing the test and its second call. -/
theorem calls_asmCoNext (O : MembershipOracle) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (f : AsmTab n n' → Option (CosetF n n')) (fr : AsmCoFrame n n') :
    ∀ (ts : List (GL (Fin fr.node.w) ℤ)) (cands : List (Option (CosetF n n'))) (k : ℕ),
      asmCoTsFuel G fr ts ≤ k →
      GYield.calls (asmCoResume O H G) f k (asmCoNext O H G fr ts cands) =
        ts.flatMap fun t => asmCoFirstCallsOf G fr t ++ [asmCoSecondOf G fr f t]
  | [], cands, k, _ => by
    rw [asmCoNext_nil, GYield.calls_done, List.flatMap_nil]
  | t :: ts, cands, k, hk => by
    rw [asmCoTsFuel_cons] at hk
    rw [asmCoNext_cons, calls_asmCoAdvance O H G f fr ts (fr.node.relabel t)
      (calls_asmCoNext O H G f fr ts) _ [] cands k (by omega), List.flatMap_cons]
    simp only [List.reverse_nil, List.nil_append, List.append_assoc, List.singleton_append]
    rfl

/-- **The requests of one node** are exactly its invocations `asmTabCalls Bs H G f T`: none for a
rejection, the zero coset or a leaf; otherwise, for each transversal element, the first calls with
equal point counts and the second call. -/
theorem asmCo_callsOf (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (f : AsmTab n n' → Option (CosetF n n')) (T : AsmTab n n') :
    (asmCo Bs F O H G G').callsOf f (asmCoFuel Bs H G) T = asmTabCalls Bs H G f T := by
  show GYield.calls (asmCoResume O H G) f (asmCoFuel Bs H G T) (asmCoStart Bs F O H G G' T) =
    asmTabCalls Bs H G f T
  unfold asmCoStart asmTabCalls
  by_cases hc : T.pts.dedup.length ≠ T.pts'.dedup.length ∨ T.pts.dedup.length = 0 ∨ T.w ≤ 1
  · rw [ite_eq_left hc]
    by_cases h1 : T.pts.dedup.length ≠ T.pts'.dedup.length
    · rw [ite_eq_left h1, GYield.calls_done]
    rw [ite_eq_right h1]
    by_cases h2 : T.pts.dedup.length = 0
    · rw [ite_eq_left h2, GYield.calls_done]
    have h3 : T.w ≤ 1 := by tauto
    rw [ite_eq_right h2, ite_eq_left h3, GYield.calls_done]
  · rw [ite_eq_right hc]
    obtain ⟨h1, h23⟩ := not_or.1 hc
    obtain ⟨h2, h3⟩ := not_or.1 h23
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, calls_asmCoNext O H G f
      (asmCoFrameOf Bs H G T) (asmCoFrameOf Bs H G T).R [] (asmCoFuel Bs H G T) le_rfl]
    exact List.flatMap_congr fun t _ => by
      rw [asmCoFirstCallsOf_frameOf, asmCoSecondOf_frameOf]

end Run

/-! ### The machine computes `assemblyTabF` -/

section Machine

variable (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **The fuel recursion of the node is `assemblyTabF`**, shifted by one: at fuel `k + 1`, the
recursion tied by fuel with default answer `none` is `assemblyTabF … k` (which runs one node with
all recursive answers `none` at `k = 0`). -/
theorem fuelRec_asmTabStep (k : ℕ) :
    GMachine.fuelRec none (asmTabStep Bs F O H G G') (k + 1) = assemblyTabF Bs F O H k G G' := by
  induction k with
  | zero =>
    funext T
    rw [GMachine.fuelRec_succ]
    rfl
  | succ k ih =>
    funext T
    rw [GMachine.fuelRec_succ, ih]
    rfl

/-- **The number of nodes of the executed call tree** of the assembly machine from the instance
`T` with fuel `fuel`. -/
abbrev asmCoNodes (fuel : ℕ) (T : AsmTab n n') : ℕ :=
  GMachine.execNodes (asmCo Bs F O H G G') none (asmCoFuel Bs H G) (asmTabStep Bs F O H G G')
    fuel T

/-- **The children of an executed node** with fuel `k + 1` are its invocations `asmTabCalls`,
answered by the recursion one fuel level down. -/
theorem asmCoNodes_succ (k : ℕ) (T : AsmTab n n') :
    asmCoNodes Bs F O H G G' (k + 1) T =
      1 + ((asmTabCalls Bs H G (GMachine.fuelRec none (asmTabStep Bs F O H G G') k) T).map
        (asmCoNodes Bs F O H G G' k)).sum := by
  rw [asmCoNodes, GMachine.execNodes_succ, asmCo_callsOf]

/-- **The machine computes Lemma 18 on first-order instances**: started on `T` with fuel
`fuel + 1` and the default answer `none`, with gas at least `2 ·` (number of nodes of the executed
call tree), the machine outputs `assemblyTabF Bs F O H fuel G G' T`. No hypothesis on `T`. -/
theorem gMachineRun_asmCo (fuel : ℕ) (T : AsmTab n n') {gas : ℕ}
    (hgas : 2 * asmCoNodes Bs F O H G G' (fuel + 1) T ≤ gas) :
    gMachineRun (asmCo Bs F O H G G') none gas (GMachine.Config.init (fuel + 1) T) =
      some (assemblyTabF Bs F O H fuel G G' T) := by
  have h := GMachine.gMachineRun_eq_fuelRec_of_nodes none (asmCo_computes Bs F O H G G')
    (fuel + 1) T hgas
  rw [fuelRec_asmTabStep] at h
  exact h

end Machine

/-! ### The node count (Lemma 18, Eqs. (31), (32)) -/

section NodeCount

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Qr : Submodule ℚ E} {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ}

/-- **The children of a node have smaller label dimension and valid label data**: for valid label
data, every invocation of a node (`asmTabCalls`, with any recursive answers) has a label dimension
smaller than the node's (Lemma 16's split, `dim E₁, dim E₂ < w`) and valid label data. -/
theorem asmTabCalls_w_lt (Bs : BalancedSplit) (H : HermiteOracle) (hQ : IsRationalForm Qr)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Qr) (hbli : LinearIndependent ℝ b)
    (rec : AsmTab n n' → Option (CosetF n n')) {T : AsmTab n n'} (hL : T.toInst.LabelsOK G) :
    ∀ J ∈ asmTabCalls Bs H G rec T, J.w < T.w ∧ J.toInst.LabelsOK G := by
  intro J hJ
  unfold asmTabCalls at hJ
  by_cases hc : T.pts.dedup.length ≠ T.pts'.dedup.length ∨ T.pts.dedup.length = 0 ∨ T.w ≤ 1
  · rw [ite_eq_left hc] at hJ
    exact absurd hJ List.not_mem_nil
  rw [ite_eq_right hc] at hJ
  obtain ⟨-, h23⟩ := not_or.1 hc
  obtain ⟨-, h3⟩ := not_or.1 h23
  have hw2 : 2 ≤ T.toInst.w := by
    show 2 ≤ T.w
    omega
  obtain ⟨-, -, -, -, hSli, -, hw3, hw3'⟩ := T.toInst.splitOut_spec Bs hb hbli hL hw2
  obtain ⟨hlen₁, hlen₂⟩ := T.toInst.lengths_split Bs H hQ hb hbQ hbli hL.li hSli
  have e₁ : (T.splitB₁ Bs H G).length = (T.toInst.splitOut Bs G).2.2.length := hlen₁
  have e₂ : (T.splitB₂ Bs H G).length + (T.toInst.splitOut Bs G).2.2.length = T.w := hlen₂
  have e₃ : T.w ≤ 3 * (T.toInst.splitOut Bs G).2.2.length := hw3
  have e₄ : 3 * (T.toInst.splitOut Bs G).2.2.length ≤ 2 * T.w := hw3'
  obtain ⟨t, -, hJt⟩ := List.mem_flatMap.1 hJ
  rcases List.mem_append.1 hJt with hJf | hJs
  · obtain ⟨a, -, hJa⟩ := List.mem_flatMap.1 hJf
    obtain ⟨hJa', -⟩ := List.mem_filter.1 hJa
    obtain ⟨a', -, rfl⟩ := List.mem_map.1 hJa'
    refine ⟨?_, T.toInst.labelsOK_firstCall Bs H hb hbli hL hw2 t a a'⟩
    show (T.splitB₂ Bs H G).length < T.w
    omega
  · rw [List.mem_singleton] at hJs
    subst hJs
    refine ⟨?_, ?_⟩
    · show (T.splitB₁ Bs H G).length < T.w
      omega
    · have h := T.toInst.labelsOK_asmSecond Bs H hb hbli hL hw2 (fun _ => none) t
      exact ⟨h.li, h.iso, h.memY, h.memZ⟩

variable (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
  (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **The executed call tree of the machine is the recursion tree of `assemblyTabF`**: for valid
label data and `T.w ≤ fuel`, the machine started on `T` with fuel `fuel + 1` executes exactly the
`(asmTabTree … fuel … T).size` invocations of Lemma 18 (the calls with no fuel left never occur,
since the label dimension drops at each level). -/
theorem asmCoNodes_eq_size (hQ : IsRationalForm Qr) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Qr) (hbli : LinearIndependent ℝ b) :
    ∀ (fuel : ℕ) (T : AsmTab n n'), T.w ≤ fuel → T.toInst.LabelsOK G →
      asmCoNodes Bs F O H G G' (fuel + 1) T = (asmTabTree Bs F O H fuel G G' T).size
  | 0, T, hw, _ => by
    have hcalls : asmTabCalls Bs H G (GMachine.fuelRec none (asmTabStep Bs F O H G G') 0) T =
        [] := by
      unfold asmTabCalls
      rw [ite_eq_left (Or.inr (Or.inr (by omega)))]
    rw [asmCoNodes_succ, hcalls]
    rfl
  | k + 1, T, hw, hL => by
    rw [asmCoNodes_succ, fuelRec_asmTabStep,
      show asmTabTree Bs F O H (k + 1) G G' T = AssemblyTree.node T.w T.pts.dedup.length
        ((asmTabCalls Bs H G (assemblyTabF Bs F O H k G G') T).map
          (asmTabTree Bs F O H k G G')) from rfl, AssemblyTree.size_node, List.map_map]
    congr 2
    refine List.map_congr_left fun J hJ => ?_
    obtain ⟨hJw, hJL⟩ := asmTabCalls_w_lt Bs H hQ hb hbQ hbli _ hL J hJ
    exact asmCoNodes_eq_size hQ hb hbQ hbli k J (by omega) hJL

/-- **Lemma 18's call count for the machine** (`asmTabTree_size_le`): for `T.w ≤ fuel`, valid label
data, nonempty pairwise disjoint pieces and `M = |X| ≥ 1` points, the executed call tree of the
assembly machine from `T` with fuel `fuel + 1` has at most `2^{3(c+2) w} M²` nodes, `w = T.w`,
`c = Bs.c`. -/
theorem asmCoNodes_le (hQ : IsRationalForm Qr) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Qr) (hbli : LinearIndependent ℝ b) {fuel : ℕ} {T : AsmTab n n'}
    (hw : T.w ≤ fuel) (hL : T.toInst.LabelsOK G) (hP : T.toInst.PiecesOK)
    (hM : 1 ≤ T.pts.dedup.length) :
    asmCoNodes Bs F O H G G' (fuel + 1) T ≤
      2 ^ (3 * (Bs.c + 2) * T.w) * T.pts.dedup.length ^ 2 := by
  rw [asmCoNodes_eq_size Bs F O H G' hQ hb hbQ hbli fuel T hw hL]
  exact asmTabTree_size_le Bs F O H G' hQ hb hbQ hbli hw hL hP hM

/-- The node count without the hypothesis `1 ≤ M`: a node with no points is a leaf, so in all
cases at most `2^{3(c+2) w} M² + 1` nodes. -/
theorem asmCoNodes_le_add_one (hQ : IsRationalForm Qr) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Qr) (hbli : LinearIndependent ℝ b) {fuel : ℕ} {T : AsmTab n n'}
    (hw : T.w ≤ fuel) (hL : T.toInst.LabelsOK G) (hP : T.toInst.PiecesOK) :
    asmCoNodes Bs F O H G G' (fuel + 1) T ≤
      2 ^ (3 * (Bs.c + 2) * T.w) * T.pts.dedup.length ^ 2 + 1 := by
  rcases Nat.eq_zero_or_pos T.pts.dedup.length with h0 | hpos
  · have hcalls : asmTabCalls Bs H G (GMachine.fuelRec none (asmTabStep Bs F O H G G') fuel) T =
        [] := by
      unfold asmTabCalls
      rw [ite_eq_left (Or.inr (Or.inl h0))]
    rw [asmCoNodes_succ, hcalls]
    simp
  · exact (asmCoNodes_le Bs F O H G' hQ hb hbQ hbli hw hL hP hpos).trans (Nat.le_succ _)

/-- **The assembly machine with the gas of Lemma 18's call count**: under the hypotheses of
`asmTabTree_size_le` (`T.w ≤ fuel`, valid label data, nonempty pairwise disjoint pieces, `M ≥ 1`),
every gas at least `2 · 2^{3(c+2) w} · M²` (`w = T.w`, `M = T.pts.dedup.length`, `c = Bs.c`) makes
the machine started on `T` with fuel `fuel + 1` output `assemblyTabF Bs F O H fuel G G' T`. -/
theorem gMachineRun_asmCo_of_size (hQ : IsRationalForm Qr) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Qr) (hbli : LinearIndependent ℝ b) {fuel : ℕ} {T : AsmTab n n'}
    (hw : T.w ≤ fuel) (hL : T.toInst.LabelsOK G) (hP : T.toInst.PiecesOK)
    (hM : 1 ≤ T.pts.dedup.length) {gas : ℕ}
    (hgas : 2 * (2 ^ (3 * (Bs.c + 2) * T.w) * T.pts.dedup.length ^ 2) ≤ gas) :
    gMachineRun (asmCo Bs F O H G G') none gas (GMachine.Config.init (fuel + 1) T) =
      some (assemblyTabF Bs F O H fuel G G' T) :=
  gMachineRun_asmCo Bs F O H G G' fuel T
    ((Nat.mul_le_mul_left 2 (asmCoNodes_le Bs F O H G' hQ hb hbQ hbli hw hL hP hM)).trans hgas)

end NodeCount

end SingleExponentialLIP.Algorithm
