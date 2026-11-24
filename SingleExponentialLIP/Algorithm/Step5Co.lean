import SingleExponentialLIP.Algorithm.Coroutine
import SingleExponentialLIP.Algorithm.RecursionF

/-!
# Step 5 of `Shell_D` as a coroutine

The word RAM has no recursion, so the recursion of `Algorithm/RecursionF.lean` is run by a driver
with an explicit stack, every step being a coroutine with a first-order state
(`Algorithm/Coroutine.lean`). This module presents Step 5 of the finite comparison `Shell_D(X, X')`
of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* (§3.3,
"Spanning stars": the greedy pivots of Eq. (15), the cosets `M_{i,z'}` of Eq. (16), the cosets
`C_w = Φ(G_w ⊕ L_w; X, X'; z, w)` of Eq. (17) and their union in compact form, Lemma 17) as a
coroutine `step5Co`, exactly as `shellStepF` calls it:
`step5F PF MO HO (centeredSolverF S G G' D) L G G' X X' rho2 rho2'`.

## The coroutine

The arguments are `(D, X, X', rho2, rho2')` (`Step5CoArgs`); the oracles `PF`, `MO`, `HO` and the
Gram matrices `G`, `G'` are parameters. The phases:

1. Start (`step5CoStart`): the frame of the call (`step5CoFrameOf`: the block, the shells, the
   squared radii and the greedy pivots `z = greedyPivotsF G X rho2` of Eq. (15), computed once).
2. The level comparisons (`step5CoLevels`): the triples `(i, z', a)` of `step5LevelTriplesF`
   (`step5CoTriples`: the level comparisons `R_D(F_{zᵢ,a}, F'_{z',a})` at which `rD` calls the
   finite solver, i.e. the level test of `(zᵢ, z')` passes, which gives equal sizes, and the squared
   center norms agree), in the order of `starTableF`. For each, the shell
   request `Shell_D(F_{zᵢ,a} − o, F'_{z',a} − o')` of `centeredSolverF` is issued
   (`step5CoShellReq`), suspending in `Step5CoState.level`; the answer is stored with the arguments
   of the finite solver as its key (`step5CoEntry`).
3. After the last level request: the table of the cosets `M_{zᵢ,z'}` (`step5CoMTable`:
   `starTableF` with the finite solver replaced by the lookup `step5CoSolver` in the stored
   answers) and the candidate tuples `w` (`step5CoCandidates`: the ordered tuples of distinct
   target pivots, `injTuplesF`).
4. The tuples (`step5CoTuples`), in order: the rank test `dim U = dim U'` and the named gluing
   `G_w` (`step5CoGlue`); a tuple failing either gets `C_w = none` with no request. Otherwise the
   star lattice request `L(π_{U⊥} J, π_{U'⊥} J')` on `step5LatticeArgsF` is issued
   (`step5CoLatticeReq`), suspending in `Step5CoState.star`; on resumption `C_w` is the point filter
   on `G_w ⊕ L_w` followed by the rebase to `spanBasis H X` (`step5CoTupleCoset`), and it is kept
   if it is nonempty (`step5CoPush`).
5. After the last tuple: the union of the kept `C_w` in compact form (`CosetF.merge`, Lemma 17).

The states (`Step5CoState`) are first-order: a frame (`Step5CoFrame`: a number, three lists of
vectors and two rationals), and in the level phase the stored answers (a list of pairs of point
lists with optional compact cosets, most recent first), the triple being compared and the
remaining triples (numbers, vectors, rationals); in the tuple phase the table of the cosets
`M_{z,z'}` (pairs of vectors with optional compact cosets), the cosets `C_w` kept so far (most
recent first), the tuple being processed, its named gluing `G_w` (a compact coset) and the
remaining tuples (lists of vectors).

## Main results

* `step5Co_computes`: `StepCo.Computes (step5Co PF MO HO G G') (fun f a => step5F PF MO HO
  (centeredSolverF (shellOfAnswer f) G G' D) (latticeOfAnswer f) G G' X X' rho2 rho2')
  (step5CoFuel G G')` for `a = (D, X, X', rho2, rho2')`, with the explicit budget
  `step5CoFuel a = |step5LevelTriplesF … z| + |injTuplesF |z| Z'|` (one request per executed level
  comparison and at most one per candidate tuple; it depends neither on the oracles nor on the
  answers); `step5Co_computes_of_le` (any larger budget) and `step5Co_computes_length` (the
  budget `|X|² |X'| + (|X'| + 1)^|X|`, free of the oracles, from `step5CoFuel_le`).
* `step5Co_callsOf`: the requests issued are exactly the executed calls of Step 5 counted by
  `execShellNode` (`Cost/ExecTree.lean`) in the stars branch: the shell requests
  `.shell D Y (headRho2F G Y) Y' (headRho2F G' Y')` with `(Y, Y') = step5SolverArgsF … q` for the
  level comparisons `q ∈ step5LevelTriplesF … (greedyPivotsF G X rho2)`, then the lattice requests
  on `step5LatticeArgsF … ws` for the tuples `ws ∈ step5TuplesF PF MO HO (centeredSolverF
  (shellOfAnswer f) G G' D) … (greedyPivotsF G X rho2)`, in that order. Also
  `length_step5Co_callsOf` and `step5Co_calls_of_le` (the same requests for any larger fuel).
* The level phase: `run_step5CoLevels`, `calls_step5CoLevels` (all level requests, with the
  answers stored); the stored answers reproduce the solver on every executed comparison
  (`step5CoSolver_eq`), so the table assembled from them is `starTableF` with the finite solver
  `centeredSolverF (shellOfAnswer f) G G' D` (`step5CoMTable_eq`,
  `lookupCosetF_step5CoMTable` = `step5MF`).
* The tuple phase: `run_step5CoTuples` (the kept cosets are the `filterMap` of `tupleCosetF` with
  the lattice solver `latticeOfAnswer f`), `calls_step5CoTuples` (the lattice requests of the tuples
  passing the rank test with a nonempty named gluing), `step5TuplesF_eq_filter_step5CoGlue`.
* Congruences used for the restatement: `step5Co_rD_congr`, `step5Co_starCosetF_congr` (the cosets
  `M_{z,z'}` depend on the finite solver only at the executed comparisons),
  `step5Co_mem_step5LevelTriplesF` (every executed comparison of the table is a triple of
  `step5LevelTriplesF`).

## Notes

* No hypothesis on the oracles or on the answers is needed: the statements are pure restatements,
  for every answering function `f`.
* The answers of the level phase are stored with the arguments `(Y, Y')` of the finite solver as
  keys; two triples with the same arguments issue the same request and hence receive the same
  answer, so the lookup is well defined (`step5Co_lookup_eq`).
* The transition after the last level request evaluates the gluings of the cosets `M_{z,z'}`
  (`starTableF`, with `glueF` and the point filter), and the one after the last tuple the merge;
  they make no request.
-/

namespace SingleExponentialLIP.Algorithm

variable {n n' : ℕ}

/-! ### The coroutine -/

section Defs

/-- The arguments `(D, X, X', rho2, rho2')` of Step 5 as `shellStepF` calls it: the block `D` of
the finite calls, the shells `X`, `X'`, and their squared radii `rho2`, `rho2'`. -/
abbrev Step5CoArgs (n n' : ℕ) : Type :=
  ℕ × List (Vec n) × List (Vec n') × ℚ × ℚ

/-- The stored answers of the level phase: the arguments `(Y, Y')` of the finite solver at an
executed level comparison (the centered levels) with the answer to its shell request. -/
abbrev Step5CoAnswers (n n' : ℕ) : Type :=
  List ((List (Vec n) × List (Vec n')) × Ans n n')

/-- A table of the cosets `M_{z,z'}`: pairs of a pivot and a target pivot with the stored coset
(`none` for the empty coset), as in `starTableF`. -/
abbrev Step5CoTable (n n' : ℕ) : Type :=
  List ((Vec n × Vec n') × Option (CosetF n n'))

/-- The data of a Step 5 call kept across its requests: the block `D`, the shells `X`, `X'`, their
squared radii `rho2`, `rho2'`, and the greedy pivots `zs` (Eq. (15)). -/
structure Step5CoFrame (n n' : ℕ) where
  /-- The block rank `D` of the finite calls. -/
  D : ℕ
  /-- The source shell `X`. -/
  X : List (Vec n)
  /-- The target shell `X'`. -/
  X' : List (Vec n')
  /-- The squared radius of `X`. -/
  rho2 : ℚ
  /-- The squared radius of `X'`. -/
  rho2' : ℚ
  /-- The greedy pivots `z = (z₁, …, z_k)` of Eq. (15). -/
  zs : List (Vec n)

/-- **The suspended states of Step 5** (first-order data: numbers, rationals, lists of vectors,
compact cosets, and tables of optional compact cosets). -/
inductive Step5CoState (n n' : ℕ) where
  /-- Waiting for the answer to the shell request of the level comparison `q = (i, z', a)`, with
  the answers `ans` stored so far (most recent first) and the comparisons `rest` after `q`. -/
  | level (fr : Step5CoFrame n n') (ans : Step5CoAnswers n n') (q : ℕ × Vec n' × ℚ)
      (rest : List (ℕ × Vec n' × ℚ))
  /-- Waiting for the answer to the star lattice request of the tuple `ws`, with the table `Mt` of
  the cosets `M_{z,z'}`, the nonempty cosets `Cs` kept so far (most recent first), the named
  gluing `Gw` of `ws`, and the tuples `rest` after `ws`. -/
  | star (fr : Step5CoFrame n n') (Mt : Step5CoTable n n') (Cs : List (CosetF n n'))
      (ws : List (Vec n')) (Gw : CosetF n n') (rest : List (List (Vec n')))

/-- The frame of a Step 5 call on the arguments `(D, X, X', rho2, rho2')`: the greedy pivots are
computed once (`greedyPivotsF`). -/
def step5CoFrameOf (G : Matrix (Fin n) (Fin n) ℚ) (a : Step5CoArgs n n') : Step5CoFrame n n' where
  D := a.1
  X := a.2.1
  X' := a.2.2.1
  rho2 := a.2.2.2.1
  rho2' := a.2.2.2.2
  zs := greedyPivotsF G a.2.1 a.2.2.2.1

/-- The executed level comparisons `(i, z', a)` of a frame (`step5LevelTriplesF` at its pivots),
in order. -/
def step5CoTriples (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step5CoFrame n n') : List (ℕ × Vec n' × ℚ) :=
  step5LevelTriplesF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs

/-- **The shell request** of the level comparison `q = (i, z', a)`: `Shell_D` on the centered
levels `(Y, Y') = step5SolverArgsF … q`, with the squared radii read off their first points (the
request made by `centeredSolverF`). -/
def step5CoShellReq (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step5CoFrame n n') (q : ℕ × Vec n' × ℚ) : Req n n' :=
  .shell fr.D (step5SolverArgsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs q).1
    (headRho2F G (step5SolverArgsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs q).1)
    (step5SolverArgsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs q).2
    (headRho2F G' (step5SolverArgsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs q).2)

/-- **The stored answer** of the level comparison `q`: the arguments of the finite solver with the
answer `a` to the shell request. -/
def step5CoEntry (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step5CoFrame n n') (q : ℕ × Vec n' × ℚ) (a : Ans n n') :
    (List (Vec n) × List (Vec n')) × Ans n n' :=
  (step5SolverArgsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs q, a)

/-- **The finite solver read off the stored answers**: the answer stored for the arguments
`(Y, Y')` (`none` if there is none). -/
def step5CoSolver (ans : Step5CoAnswers n n') (Y : List (Vec n)) (Y' : List (Vec n')) :
    Option (CosetF n n') :=
  (ans.lookup (Y, Y')).getD none

/-- **The table of the cosets `M_{zᵢ,z'}`** from the stored answers: `starTableF` (Eq. (16), the
level comparisons `rD` glued with the pivot line) with the finite solver `step5CoSolver ans`, for
the pivots of the frame and the eligible target pivots. -/
def step5CoMTable (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n')
    (ans : Step5CoAnswers n n') : Step5CoTable n n' :=
  starTableF PF MO HO (step5CoSolver ans) G G' fr.X fr.X' fr.rho2 fr.rho2'
    (thresholdF G fr.X fr.rho2) (thresholdF G' fr.X' fr.rho2') fr.zs
    (eligibleF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2'))

/-- The candidate tuples `w` of a frame: the ordered `k`-tuples of distinct eligible target pivots
(`injTuplesF`, `k` the number of pivots), in the order of `step5WithF`. -/
def step5CoCandidates (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') :
    List (List (Vec n')) :=
  injTuplesF fr.zs.length (eligibleF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2'))

/-- **The rank test and the named gluing** of a tuple `ws` (the first two steps of `tupleCosetF`):
`none` if `dim U ≠ dim U'`, and otherwise `G_w = tupleGlueF` with the cosets looked up in the
table `Mt`. -/
def step5CoGlue (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n')
    (Mt : Step5CoTable n n') (ws : List (Vec n')) : Option (CosetF n n') :=
  if rankF (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs) ≠
      rankF (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws) then none
  else tupleGlueF PF MO HO G G' fr.X fr.X' fr.rho2 fr.rho2' (thresholdF G fr.X fr.rho2)
    (thresholdF G' fr.X' fr.rho2') (lookupCosetF Mt) fr.zs ws

/-- **The star lattice request** of a tuple `ws`: `L(π_{U⊥} J, π_{U'⊥} J')` on the bases
`step5LatticeArgsF`. -/
def step5CoLatticeReq (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') (ws : List (Vec n')) : Req n n' :=
  .lattice (step5LatticeArgsF HO G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs ws).1
    (step5LatticeArgsF HO G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs ws).2

/-- **The coset `C_w`** of a tuple `ws` with named gluing `Gw`, from the answer `a` to its star
lattice request (the last steps of `tupleCosetF`): the point filter
`Φ(G_w ⊕ L_w; X, X'; z, w)` (records `pivotRecordsF`), then the rebase to `spanBasis H X`. -/
def step5CoTupleCoset (PF : PointFilter) (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') (ws : List (Vec n'))
    (Gw : CosetF n n') (a : Ans n n') : Option (CosetF n n') :=
  a.bind fun Lw =>
    (PF.run G G' (Gw.prod Lw) (pivotRecordsF fr.X fr.zs) (pivotRecordsF fr.X' ws)).bind fun p =>
      ((Gw.prod Lw).withRep p.1 p.2).rebaseList (spanBasis HO fr.X)

/-- Keeping a nonempty coset `C_w` (at the front of the list). -/
def step5CoPush : Option (CosetF n n') → List (CosetF n n') → List (CosetF n n')
  | none, Cs => Cs
  | some C, Cs => C :: Cs

/-- **The tuple loop** of Step 5, from the cosets `Cs` kept so far (most recent first) and the
tuples `rest` still to visit: a tuple failing the rank test or with an empty named gluing is
skipped with no request; at the first tuple passing both, its star lattice request is issued
(suspending in `star`); when no tuple is left, the kept cosets are merged (Lemma 17). -/
def step5CoTuples (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n')
    (Mt : Step5CoTable n n') :
    List (CosetF n n') → List (List (Vec n')) → Yield (Step5CoState n n') n n'
  | Cs, [] => .done (CosetF.merge MO Cs.reverse)
  | Cs, ws :: rest =>
    match step5CoGlue PF MO HO G G' fr Mt ws with
    | some Gw => .call (step5CoLatticeReq HO G G' fr ws) (.star fr Mt Cs ws Gw rest)
    | none => step5CoTuples PF MO HO G G' fr Mt Cs rest

/-- **The level loop** of Step 5, from the answers `ans` stored so far and the level comparisons
`rest` still to make: the next comparison issues its shell request (suspending in `level`); when
none is left, the table of the cosets `M_{z,z'}` is assembled from the stored answers and the
tuple loop starts on all candidate tuples. -/
def step5CoLevels (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n') :
    Step5CoAnswers n n' → List (ℕ × Vec n' × ℚ) → Yield (Step5CoState n n') n n'
  | ans, [] =>
    step5CoTuples PF MO HO G G' fr (step5CoMTable PF MO HO G G' fr ans) []
      (step5CoCandidates G' fr)
  | ans, q :: rest => .call (step5CoShellReq G G' fr q) (.level fr ans q rest)

/-- **The first transition** of Step 5: the frame (greedy pivots), then the level loop on all
executed level comparisons with no answer stored. -/
def step5CoStart (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (a : Step5CoArgs n n') :
    Yield (Step5CoState n n') n n' :=
  step5CoLevels PF MO HO G G' (step5CoFrameOf G a) [] (step5CoTriples G G' (step5CoFrameOf G a))

/-- **Resuming Step 5** with the answer `a` to the last request: after a shell request, the answer
is stored and the level loop continues; after a star lattice request, the coset `C_w` is computed
and kept if nonempty, and the tuple loop continues. -/
def step5CoResume (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    Step5CoState n n' → Ans n n' → Yield (Step5CoState n n') n n'
  | .level fr ans q rest, a =>
    step5CoLevels PF MO HO G G' fr (step5CoEntry G G' fr q a :: ans) rest
  | .star fr Mt Cs ws Gw rest, a =>
    step5CoTuples PF MO HO G G' fr Mt (step5CoPush (step5CoTupleCoset PF HO G G' fr ws Gw a) Cs)
      rest

/-- **Step 5 of `Shell_D` as a coroutine**: arguments `(D, X, X', rho2, rho2')` (`Step5CoArgs`),
state type `Step5CoState`, first transition `step5CoStart`, resumption `step5CoResume`. -/
def step5Co (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    StepCo (Step5CoArgs n n') n n' where
  σ := Step5CoState n n'
  start := step5CoStart PF MO HO G G'
  resume := step5CoResume PF MO HO G G'

/-- The request budget of Step 5 on `(D, X, X', rho2, rho2')`: one request per executed level
comparison (`step5LevelTriplesF` at the greedy pivots `z`) and at most one per candidate tuple
(`injTuplesF |z| Z'`, `Z'` the eligible target pivots). It depends neither on the oracles nor on
the answers. -/
def step5CoFuel (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (a : Step5CoArgs n n') : ℕ :=
  (step5LevelTriplesF G G' a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
      (greedyPivotsF G a.2.1 a.2.2.2.1)).length +
    (injTuplesF (greedyPivotsF G a.2.1 a.2.2.2.1).length
      (eligibleF G' a.2.2.1 a.2.2.2.2 (thresholdF G' a.2.2.1 a.2.2.2.2))).length

end Defs

/-! ### Unfolding -/

section Unfold

variable (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- Running `step5Co` is running its transitions `step5CoStart` and `step5CoResume`. -/
theorem run_step5Co (f : Req n n' → Ans n n') (k : ℕ) (a : Step5CoArgs n n') :
    Yield.run (step5Co PF MO HO G G').resume f k ((step5Co PF MO HO G G').start a) =
      Yield.run (step5CoResume PF MO HO G G') f k (step5CoStart PF MO HO G G' a) :=
  rfl

/-- The requests of `step5Co` are those of its transitions `step5CoStart` and
`step5CoResume`. -/
theorem calls_step5Co (f : Req n n' → Ans n n') (k : ℕ) (a : Step5CoArgs n n') :
    Yield.calls (step5Co PF MO HO G G').resume f k ((step5Co PF MO HO G G').start a) =
      Yield.calls (step5CoResume PF MO HO G G') f k (step5CoStart PF MO HO G G' a) :=
  rfl

/-- The level loop with no comparison left assembles the table and starts the tuple loop. -/
theorem step5CoLevels_nil (fr : Step5CoFrame n n') (ans : Step5CoAnswers n n') :
    step5CoLevels PF MO HO G G' fr ans [] =
      step5CoTuples PF MO HO G G' fr (step5CoMTable PF MO HO G G' fr ans) []
        (step5CoCandidates G' fr) :=
  rfl

/-- The level loop issues the shell request of the next comparison. -/
theorem step5CoLevels_cons (fr : Step5CoFrame n n') (ans : Step5CoAnswers n n')
    (q : ℕ × Vec n' × ℚ) (rest : List (ℕ × Vec n' × ℚ)) :
    step5CoLevels PF MO HO G G' fr ans (q :: rest) =
      .call (step5CoShellReq G G' fr q) (.level fr ans q rest) :=
  rfl

/-- After a shell request, its answer is stored and the level loop continues. -/
theorem step5CoResume_level (fr : Step5CoFrame n n') (ans : Step5CoAnswers n n')
    (q : ℕ × Vec n' × ℚ) (rest : List (ℕ × Vec n' × ℚ)) (a : Ans n n') :
    step5CoResume PF MO HO G G' (.level fr ans q rest) a =
      step5CoLevels PF MO HO G G' fr (step5CoEntry G G' fr q a :: ans) rest :=
  rfl

/-- After a star lattice request, the coset `C_w` is kept if nonempty and the tuple loop
continues. -/
theorem step5CoResume_star (fr : Step5CoFrame n n') (Mt : Step5CoTable n n')
    (Cs : List (CosetF n n')) (ws : List (Vec n')) (Gw : CosetF n n')
    (rest : List (List (Vec n'))) (a : Ans n n') :
    step5CoResume PF MO HO G G' (.star fr Mt Cs ws Gw rest) a =
      step5CoTuples PF MO HO G G' fr Mt (step5CoPush (step5CoTupleCoset PF HO G G' fr ws Gw a) Cs)
        rest :=
  rfl

/-- The tuple loop with no tuple left merges the kept cosets. -/
theorem step5CoTuples_nil (fr : Step5CoFrame n n') (Mt : Step5CoTable n n')
    (Cs : List (CosetF n n')) :
    step5CoTuples PF MO HO G G' fr Mt Cs [] = .done (CosetF.merge MO Cs.reverse) := by
  rw [step5CoTuples]

/-- At a tuple passing the rank test with a nonempty named gluing, the tuple loop issues its star
lattice request. -/
theorem step5CoTuples_cons_of_eq_some (fr : Step5CoFrame n n') (Mt : Step5CoTable n n')
    (Cs : List (CosetF n n')) (ws : List (Vec n')) (rest : List (List (Vec n')))
    {Gw : CosetF n n'} (h : step5CoGlue PF MO HO G G' fr Mt ws = some Gw) :
    step5CoTuples PF MO HO G G' fr Mt Cs (ws :: rest) =
      .call (step5CoLatticeReq HO G G' fr ws) (.star fr Mt Cs ws Gw rest) := by
  rw [step5CoTuples, h]

/-- At a tuple failing the rank test or with an empty named gluing, the tuple loop goes on with no
request. -/
theorem step5CoTuples_cons_of_eq_none (fr : Step5CoFrame n n') (Mt : Step5CoTable n n')
    (Cs : List (CosetF n n')) (ws : List (Vec n')) (rest : List (List (Vec n')))
    (h : step5CoGlue PF MO HO G G' fr Mt ws = none) :
    step5CoTuples PF MO HO G G' fr Mt Cs (ws :: rest) =
      step5CoTuples PF MO HO G G' fr Mt Cs rest := by
  rw [step5CoTuples, h]

/-- The budget `step5CoFuel` is the number of executed level comparisons plus the number of
candidate tuples. -/
theorem step5CoFuel_eq (a : Step5CoArgs n n') :
    step5CoFuel G G' a = (step5CoTriples G G' (step5CoFrameOf G a)).length +
      (step5CoCandidates G' (step5CoFrameOf G a)).length :=
  rfl

end Unfold

/-! ### The level phase -/

section Levels

variable (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **The level loop makes all its requests**: run from the stored answers `ans` on the remaining
comparisons `rest`, after `|rest|` requests answered by `f` the loop is at its end, with the
answers of `rest` stored (most recent first) in front of `ans`. -/
theorem run_step5CoLevels (f : Req n n' → Ans n n') (fr : Step5CoFrame n n')
    (rest : List (ℕ × Vec n' × ℚ)) (ans : Step5CoAnswers n n') (k : ℕ) :
    Yield.run (step5CoResume PF MO HO G G') f (rest.length + k)
        (step5CoLevels PF MO HO G G' fr ans rest) =
      Yield.run (step5CoResume PF MO HO G G') f k
        (step5CoLevels PF MO HO G G' fr
          ((rest.map fun q => step5CoEntry G G' fr q (f (step5CoShellReq G G' fr q))).reverse ++
            ans) []) := by
  induction rest generalizing ans with
  | nil => simp
  | cons q rest ih =>
    rw [List.length_cons, show rest.length + 1 + k = (rest.length + k) + 1 by omega,
      step5CoLevels_cons, Yield.run_succ_call, step5CoResume_level, ih]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **The requests of the level loop**: the shell requests of the remaining comparisons, in order,
followed by the requests made after the loop. -/
theorem calls_step5CoLevels (f : Req n n' → Ans n n') (fr : Step5CoFrame n n')
    (rest : List (ℕ × Vec n' × ℚ)) (ans : Step5CoAnswers n n') (k : ℕ) :
    Yield.calls (step5CoResume PF MO HO G G') f (rest.length + k)
        (step5CoLevels PF MO HO G G' fr ans rest) =
      rest.map (step5CoShellReq G G' fr) ++
        Yield.calls (step5CoResume PF MO HO G G') f k
          (step5CoLevels PF MO HO G G' fr
            ((rest.map fun q => step5CoEntry G G' fr q (f (step5CoShellReq G G' fr q))).reverse ++
              ans) []) := by
  induction rest generalizing ans with
  | nil => simp
  | cons q rest ih =>
    rw [List.length_cons, show rest.length + 1 + k = (rest.length + k) + 1 by omega,
      step5CoLevels_cons, Yield.calls_succ_call, step5CoResume_level, ih]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]

end Levels

/-! ### The table of the cosets `M_{z,z'}` from the stored answers -/

section Table

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- Lookup in an association list whose values are a function of the keys. -/
theorem step5Co_lookup_eq {α β : Type*} [BEq α] [LawfulBEq α] (g : α → β) :
    ∀ {l : List (α × β)} {a : α}, (∀ e ∈ l, e.2 = g e.1) → a ∈ l.map Prod.fst →
      l.lookup a = some (g a)
  | [], _, _, h => absurd h List.not_mem_nil
  | (k, b) :: l, a, hl, h => by
    rw [List.lookup_cons]
    cases hak : a == k with
    | true =>
      have e : a = k := beq_iff_eq.1 hak
      subst e
      have hb : b = g a := hl (a, b) List.mem_cons_self
      rw [hb]
    | false =>
      have hne : a ≠ k := fun e => by rw [e, beq_self_eq_true] at hak; exact Bool.noConfusion hak
      have ha : a ∈ l.map Prod.fst := by
        rcases List.mem_cons.1 h with e | e
        · exact absurd e hne
        · exact e
      exact step5Co_lookup_eq g (fun e he => hl e (List.mem_cons_of_mem _ he)) ha

/-- **`R_D` depends on the solver only where it calls it**: two finite solvers agreeing on the
centered configurations whenever the size and center-norm tests of `rD` pass give the same
`R_D(F, F')`. -/
theorem step5Co_rD_congr {S₁ S₂ : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    {F : List (Vec n)} {F' : List (Vec n')}
    (h : F.length = F'.length →
      form G (centerF G F) (centerF G F) = form G' (centerF G' F') (centerF G' F') →
        S₁ (centeredF G F) (centeredF G' F') = S₂ (centeredF G F) (centeredF G' F')) :
    rD S₁ G G' F F' = rD S₂ G G' F F' := by
  by_cases h₁ : F.length = F'.length
  · by_cases h₂ : form G (centerF G F) (centerF G F) = form G' (centerF G' F') (centerF G' F')
    · rw [rD_eq_map h₁ h₂, rD_eq_map h₁ h₂, h h₁ h₂]
    · rw [rD_eq_none_of_form_ne h₂, rD_eq_none_of_form_ne h₂]
  · rw [rD_eq_none_of_length_ne h₁, rD_eq_none_of_length_ne h₁]

/-- **The coset `M_{z,z'}` depends on the solver only at the executed comparisons**: two finite
solvers agreeing on the centered levels `F_{z,a} − o`, `F'_{z',a} − o'` of `z` whenever the level
test of `(z, z')` and the tests of `rD` pass give the same `starCosetF`. -/
theorem step5Co_starCosetF_congr (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    {S₁ S₂ : List (Vec n) → List (Vec n') → Option (CosetF n n')} (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' s s' : ℚ) (z : Vec n) (z' : Vec n')
    (h : levelTestF G G' X X' rho2 rho2' s s' z z' = true → ∀ a ∈ levelValuesF G X rho2 s z,
      (levelF G X rho2 a z).length = (levelF G' X' rho2' a z').length →
      form G (centerF G (levelF G X rho2 a z)) (centerF G (levelF G X rho2 a z)) =
        form G' (centerF G' (levelF G' X' rho2' a z')) (centerF G' (levelF G' X' rho2' a z')) →
      S₁ (centeredF G (levelF G X rho2 a z)) (centeredF G' (levelF G' X' rho2' a z')) =
        S₂ (centeredF G (levelF G X rho2 a z)) (centeredF G' (levelF G' X' rho2' a z'))) :
    starCosetF F O H S₁ G G' X X' rho2 rho2' s s' z z' =
      starCosetF F O H S₂ G G' X X' rho2 rho2' s s' z z' := by
  unfold starCosetF
  by_cases ht : levelTestF G G' X X' rho2 rho2' s s' z z' = true
  · rw [ite_eq_left ht, ite_eq_left ht]
    congr 1
    unfold starPiecesF
    congr 1
    refine List.map_congr_left fun a ha => ?_
    rw [step5Co_rD_congr (h ht a ha)]
  · rw [ite_eq_right ht, ite_eq_right ht]

/-- **Every executed comparison of the table is a level triple**: for a pivot index `i`, an
eligible target pivot `z'` passing the level test with `zᵢ`, a level `a` of `zᵢ`, and equal squared
center norms, `(i, z', a)` is a triple of `step5LevelTriplesF`. -/
theorem step5Co_mem_step5LevelTriplesF {X : List (Vec n)} {X' : List (Vec n')} {rho2 rho2' : ℚ}
    {zs : List (Vec n)} {i : ℕ} {z' : Vec n'} {a : ℚ} (hi : i < zs.length)
    (hz' : z' ∈ eligibleF G' X' rho2' (thresholdF G' X' rho2'))
    (ht : levelTestF G G' X X' rho2 rho2' (thresholdF G X rho2) (thresholdF G' X' rho2')
      (zs.getD i 0) z' = true)
    (ha : a ∈ levelValuesF G X rho2 (thresholdF G X rho2) (zs.getD i 0))
    (hc : form G (centerF G (levelF G X rho2 a (zs.getD i 0)))
        (centerF G (levelF G X rho2 a (zs.getD i 0))) =
      form G' (centerF G' (levelF G' X' rho2' a z')) (centerF G' (levelF G' X' rho2' a z'))) :
    (i, z', a) ∈ step5LevelTriplesF G G' X X' rho2 rho2' zs := by
  unfold step5LevelTriplesF
  refine List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_flatMap.2 ⟨z', hz', ?_⟩⟩
  rw [ite_eq_left ht]
  exact List.mem_filterMap.2 ⟨a, ha, by rw [ite_eq_left hc]⟩

/-- **The stored answers reproduce the solver**: after the shell requests of the comparisons
`qs`, answered by `f`, the lookup solver `step5CoSolver` agrees with
`centeredSolverF (shellOfAnswer f) G G' D` on the arguments of every comparison of `qs`. -/
theorem step5CoSolver_eq (f : Req n n' → Ans n n') (fr : Step5CoFrame n n')
    (qs : List (ℕ × Vec n' × ℚ)) {Y : List (Vec n)} {Y' : List (Vec n')}
    (h : (Y, Y') ∈ qs.map (step5SolverArgsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs)) :
    step5CoSolver
        ((qs.map fun q => step5CoEntry G G' fr q (f (step5CoShellReq G G' fr q))).reverse) Y Y' =
      centeredSolverF (shellOfAnswer f) G G' fr.D Y Y' := by
  set g : List (Vec n) × List (Vec n') → Ans n n' := fun p =>
    centeredSolverF (shellOfAnswer f) G G' fr.D p.1 p.2
  have hvals : ∀ e ∈ (qs.map fun q =>
      step5CoEntry G G' fr q (f (step5CoShellReq G G' fr q))).reverse, e.2 = g e.1 := by
    intro e he
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
    rfl
  have hkey : (Y, Y') ∈ ((qs.map fun q => step5CoEntry G G' fr q
      (f (step5CoShellReq G G' fr q))).reverse).map Prod.fst := by
    rw [List.map_reverse, List.mem_reverse, List.map_map]
    exact h
  unfold step5CoSolver
  rw [step5Co_lookup_eq g hvals hkey]
  rfl

variable (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)

/-- **The table assembled from the stored answers is `starTableF` with the solver**: after the
shell requests of all executed level comparisons, answered by `f`, the table `step5CoMTable` is
the table of the cosets `M_{zᵢ,z'}` of Step 5 with the finite solver
`centeredSolverF (shellOfAnswer f) G G' D`. -/
theorem step5CoMTable_eq (f : Req n n' → Ans n n') (fr : Step5CoFrame n n') :
    step5CoMTable PF MO HO G G' fr
        ((step5CoTriples G G' fr).map fun q =>
          step5CoEntry G G' fr q (f (step5CoShellReq G G' fr q))).reverse =
      starTableF PF MO HO (centeredSolverF (shellOfAnswer f) G G' fr.D) G G' fr.X fr.X' fr.rho2
        fr.rho2' (thresholdF G fr.X fr.rho2) (thresholdF G' fr.X' fr.rho2') fr.zs
        (eligibleF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2')) := by
  unfold step5CoMTable starTableF
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨z, hz, hp'⟩ := List.mem_flatMap.1 hp
  obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hp'
  obtain ⟨i, hi, rfl⟩ : ∃ i, ∃ _ : i < fr.zs.length, fr.zs.getD i 0 = z := by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hz
    exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi, e]⟩
  congr 1
  refine step5Co_starCosetF_congr PF MO HO fr.X fr.X' fr.rho2 fr.rho2' _ _ _ _ fun ht a ha _ hc =>
    step5CoSolver_eq f fr _ (List.mem_map.2 ⟨(i, z', a),
      step5Co_mem_step5LevelTriplesF hi hz' ht ha hc, rfl⟩)

/-- **The cosets `M_{zᵢ,z'}` from the stored answers**: looking up the assembled table is
`step5MF` with the finite solver `centeredSolverF (shellOfAnswer f) G G' D`. -/
theorem lookupCosetF_step5CoMTable (f : Req n n' → Ans n n') (fr : Step5CoFrame n n') :
    lookupCosetF (step5CoMTable PF MO HO G G' fr
        ((step5CoTriples G G' fr).map fun q =>
          step5CoEntry G G' fr q (f (step5CoShellReq G G' fr q))).reverse) =
      step5MF PF MO HO (centeredSolverF (shellOfAnswer f) G G' fr.D) G G' fr.X fr.X' fr.rho2
        fr.rho2' fr.zs := by
  rw [step5CoMTable_eq]
  rfl

end Table

/-! ### The tuple phase -/

section Tuples

variable (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **The coset `C_w` from an answer**: at a tuple passing the rank test with named gluing `Gw`,
the coset computed from the answer of `f` to its star lattice request is `tupleCosetF` with the
lattice solver `latticeOfAnswer f`. -/
theorem tupleCosetF_eq_step5CoTupleCoset (f : Req n n' → Ans n n') (fr : Step5CoFrame n n')
    (Mt : Step5CoTable n n') (ws : List (Vec n')) {Gw : CosetF n n'}
    (h : step5CoGlue PF MO HO G G' fr Mt ws = some Gw) :
    tupleCosetF PF MO HO (latticeOfAnswer f) G G' fr.X fr.X' fr.rho2 fr.rho2'
        (thresholdF G fr.X fr.rho2) (thresholdF G' fr.X' fr.rho2') (lookupCosetF Mt) fr.zs ws =
      step5CoTupleCoset PF HO G G' fr ws Gw (f (step5CoLatticeReq HO G G' fr ws)) := by
  unfold step5CoGlue at h
  by_cases hr : rankF (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs) ≠
      rankF (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws)
  · rw [ite_eq_left hr] at h
    exact absurd h (by simp)
  · rw [ite_eq_right hr] at h
    unfold tupleCosetF
    rw [ite_eq_right hr, h]
    rfl

/-- **No coset without a request**: at a tuple failing the rank test or with an empty named
gluing, `tupleCosetF` is `none`, whatever the lattice solver. -/
theorem tupleCosetF_eq_none_of_step5CoGlue_eq_none
    (L : List (Vec n) → List (Vec n') → Option (CosetF n n')) (fr : Step5CoFrame n n')
    (Mt : Step5CoTable n n') (ws : List (Vec n'))
    (h : step5CoGlue PF MO HO G G' fr Mt ws = none) :
    tupleCosetF PF MO HO L G G' fr.X fr.X' fr.rho2 fr.rho2' (thresholdF G fr.X fr.rho2)
      (thresholdF G' fr.X' fr.rho2') (lookupCosetF Mt) fr.zs ws = none := by
  unfold step5CoGlue at h
  unfold tupleCosetF
  by_cases hr : rankF (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs) ≠
      rankF (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws)
  · rw [ite_eq_left hr]
  · rw [ite_eq_right hr] at h
    rw [ite_eq_right hr, h]
    rfl

/-- **The tuple loop computes the union of the `C_w`**: run from the kept cosets `Cs` (most recent
first) on the remaining tuples `rest`, with at least `|rest|` requests answered by `f`, the loop
finishes with the merge of `Cs` (in order) followed by the nonempty `tupleCosetF … ws`, `ws ∈ rest`,
for the lattice solver `latticeOfAnswer f` and the cosets looked up in `Mt`. -/
theorem run_step5CoTuples (f : Req n n' → Ans n n') (fr : Step5CoFrame n n')
    (Mt : Step5CoTable n n') (rest : List (List (Vec n'))) (Cs : List (CosetF n n')) (k : ℕ)
    (hk : rest.length ≤ k) :
    Yield.run (step5CoResume PF MO HO G G') f k (step5CoTuples PF MO HO G G' fr Mt Cs rest) =
      some (CosetF.merge MO (Cs.reverse ++ rest.filterMap
        (tupleCosetF PF MO HO (latticeOfAnswer f) G G' fr.X fr.X' fr.rho2 fr.rho2'
          (thresholdF G fr.X fr.rho2) (thresholdF G' fr.X' fr.rho2') (lookupCosetF Mt)
          fr.zs))) := by
  induction rest generalizing Cs k with
  | nil =>
    rw [step5CoTuples_nil, Yield.run_done, List.filterMap_nil, List.append_nil]
  | cons ws rest ih =>
    rw [List.length_cons] at hk
    rcases hg : step5CoGlue PF MO HO G G' fr Mt ws with _ | Gw
    · rw [step5CoTuples_cons_of_eq_none PF MO HO G G' fr Mt Cs ws rest hg, ih Cs k (by omega),
        List.filterMap_cons_none
          (tupleCosetF_eq_none_of_step5CoGlue_eq_none PF MO HO G G' _ fr Mt ws hg)]
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [step5CoTuples_cons_of_eq_some PF MO HO G G' fr Mt Cs ws rest hg, Yield.run_succ_call,
        step5CoResume_star, ih _ k (by omega), List.filterMap_cons,
        tupleCosetF_eq_step5CoTupleCoset PF MO HO G G' f fr Mt ws hg]
      cases step5CoTupleCoset PF HO G G' fr ws Gw (f (step5CoLatticeReq HO G G' fr ws)) with
      | none => rfl
      | some C =>
        simp only [step5CoPush, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **The requests of the tuple loop**: the star lattice requests of the remaining tuples that pass
the rank test with a nonempty named gluing, in order (whatever the answers are). -/
theorem calls_step5CoTuples (f : Req n n' → Ans n n') (fr : Step5CoFrame n n')
    (Mt : Step5CoTable n n') (rest : List (List (Vec n'))) (Cs : List (CosetF n n')) (k : ℕ)
    (hk : rest.length ≤ k) :
    Yield.calls (step5CoResume PF MO HO G G') f k (step5CoTuples PF MO HO G G' fr Mt Cs rest) =
      (rest.filter fun ws => (step5CoGlue PF MO HO G G' fr Mt ws).isSome).map
        (step5CoLatticeReq HO G G' fr) := by
  induction rest generalizing Cs k with
  | nil =>
    rw [step5CoTuples_nil, Yield.calls_done]
    rfl
  | cons ws rest ih =>
    rw [List.length_cons] at hk
    rcases hg : step5CoGlue PF MO HO G G' fr Mt ws with _ | Gw
    · rw [step5CoTuples_cons_of_eq_none PF MO HO G G' fr Mt Cs ws rest hg, ih Cs k (by omega),
        List.filter_cons_of_neg (by simp [hg])]
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [step5CoTuples_cons_of_eq_some PF MO HO G G' fr Mt Cs ws rest hg, Yield.calls_succ_call,
        step5CoResume_star, ih _ k (by omega), List.filter_cons_of_pos (by simp [hg]),
        List.map_cons]

/-- The rank test and the named gluing pass exactly at the filter of `step5TuplesF`. -/
theorem isSome_step5CoGlue (fr : Step5CoFrame n n') (Mt : Step5CoTable n n')
    (ws : List (Vec n')) :
    (step5CoGlue PF MO HO G G' fr Mt ws).isSome =
      (decide (rankF (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs) =
          rankF (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws)) &&
        (tupleGlueF PF MO HO G G' fr.X fr.X' fr.rho2 fr.rho2' (thresholdF G fr.X fr.rho2)
          (thresholdF G' fr.X' fr.rho2') (lookupCosetF Mt) fr.zs ws).isSome) := by
  unfold step5CoGlue
  by_cases hr : rankF (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs) =
      rankF (starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws)
  · rw [ite_eq_right (not_not.2 hr)]
    simp [hr]
  · rw [ite_eq_left hr]
    simp [hr]

/-- **The star lattice calls of Step 5 in the shape of the coroutine**: `step5TuplesF` with the
finite solver induced by `f` is the filter of the candidate tuples by the rank test and the named
gluing, with the table assembled from the stored answers. -/
theorem step5TuplesF_eq_filter_step5CoGlue (f : Req n n' → Ans n n') (fr : Step5CoFrame n n') :
    step5TuplesF PF MO HO (centeredSolverF (shellOfAnswer f) G G' fr.D) G G' fr.X fr.X' fr.rho2
        fr.rho2' fr.zs =
      (step5CoCandidates G' fr).filter fun ws =>
        (step5CoGlue PF MO HO G G' fr (step5CoMTable PF MO HO G G' fr
          ((step5CoTriples G G' fr).map fun q =>
            step5CoEntry G G' fr q (f (step5CoShellReq G G' fr q))).reverse) ws).isSome := by
  unfold step5TuplesF step5CoCandidates
  refine List.filter_congr fun ws _ => ?_
  rw [isSome_step5CoGlue, lookupCosetF_step5CoMTable]

end Tuples

/-! ### Correctness and requests of the coroutine -/

section Budget

variable (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

private theorem step5Co_length_flatMap_le {α β : Type*} (l : List α) (g : α → List β) (c : ℕ)
    (h : ∀ x ∈ l, (g x).length ≤ c) : (l.flatMap g).length ≤ l.length * c := by
  rw [List.length_flatMap]
  have hs := List.sum_le_length_nsmul (l.map fun x => (g x).length) c fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact h x hx
  rwa [List.length_map, smul_eq_mul] at hs

private theorem step5Co_length_levelValuesF_le (X : List (Vec n)) (rho2 s : ℚ) (z : Vec n) :
    (levelValuesF G X rho2 s z).length ≤ X.length := by
  unfold levelValuesF
  calc _ ≤ ((neighborsF G X rho2 s z).map (corrF G rho2 z)).length :=
        (List.dedup_sublist _).length_le
    _ = (neighborsF G X rho2 s z).length := List.length_map _
    _ ≤ X.length := List.length_filter_le _ _

private theorem step5Co_length_step5LevelTriplesF_le (X : List (Vec n)) (X' : List (Vec n'))
    (rho2 rho2' : ℚ) (zs : List (Vec n)) :
    (step5LevelTriplesF G G' X X' rho2 rho2' zs).length ≤ zs.length * (X'.length * X.length) := by
  unfold step5LevelTriplesF
  refine (step5Co_length_flatMap_le _ _ _ fun i _ => ?_).trans (by rw [List.length_range])
  refine (step5Co_length_flatMap_le _ _ _ fun z' _ => ?_).trans
    (Nat.mul_le_mul_right _ (List.length_filter_le _ _))
  split_ifs
  · exact (List.length_filterMap_le _ _).trans (step5Co_length_levelValuesF_le G _ _ _ _)
  · exact Nat.zero_le _

private theorem step5Co_length_injTuplesF_le {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (Z : List α), (injTuplesF k Z).length ≤ Z.length ^ k
  | 0, Z => by simp [injTuplesF]
  | k + 1, Z => by
    rw [injTuplesF, pow_succ']
    refine step5Co_length_flatMap_le _ _ _ fun w _ => ?_
    rw [List.length_map]
    exact (step5Co_length_injTuplesF_le k _).trans (Nat.pow_le_pow_left List.length_erase_le k)

private theorem step5Co_length_greedyPivotsF_le (X : List (Vec n)) (rho2 : ℚ) :
    (greedyPivotsF G X rho2).length ≤ X.length := by
  obtain ⟨hnd, hsub⟩ := greedyPivotsF_spec G X rho2
  refine (hnd.subperm fun z hz => ?_).length_le
  have hz' := hsub z hz
  unfold eligibleF at hz'
  exact List.mem_of_mem_filter hz'

/-- **An oracle-free bound on the budget**: `step5CoFuel (D, X, X', rho2, rho2')` is at most
`|X| (|X'| |X|) + (|X'| + 1)^|X|` (at most `|X|` pivots, `|X'|` eligible target pivots and `|X|`
levels per pivot; at most `|X'|^k` candidate tuples). -/
theorem step5CoFuel_le (a : Step5CoArgs n n') :
    step5CoFuel G G' a ≤
      a.2.1.length * (a.2.2.1.length * a.2.1.length) + (a.2.2.1.length + 1) ^ a.2.1.length := by
  have hk := step5Co_length_greedyPivotsF_le G a.2.1 a.2.2.2.1
  have hZ : (eligibleF G' a.2.2.1 a.2.2.2.2 (thresholdF G' a.2.2.1 a.2.2.2.2)).length ≤
      a.2.2.1.length := List.length_filter_le _ _
  unfold step5CoFuel
  refine Nat.add_le_add ((step5Co_length_step5LevelTriplesF_le G G' _ _ _ _ _).trans
    (Nat.mul_le_mul_right _ hk)) ((step5Co_length_injTuplesF_le _ _).trans ?_)
  calc _ ≤ (a.2.2.1.length + 1) ^ (greedyPivotsF G a.2.1 a.2.2.2.1).length :=
        Nat.pow_le_pow_left (by omega) _
    _ ≤ (a.2.2.1.length + 1) ^ a.2.1.length := Nat.pow_le_pow_right (by omega) hk

end Budget

section Main

variable (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **Step 5 as a coroutine computes Step 5.** For every answering function `f` and arguments
`a = (D, X, X', rho2, rho2')`, the coroutine `step5Co` started on `a` returns, within
`step5CoFuel a` requests answered by `f` (the number of executed level comparisons plus the number
of candidate tuples), the value of Step 5 as `shellStepF` calls it:
`step5F PF MO HO (centeredSolverF (shellOfAnswer f) G G' D) (latticeOfAnswer f) G G' X X' rho2
rho2'`. -/
theorem step5Co_computes :
    (step5Co PF MO HO G G').Computes
      (fun f a => step5F PF MO HO (centeredSolverF (shellOfAnswer f) G G' a.1)
        (latticeOfAnswer f) G G' a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
      (step5CoFuel G G') := by
  intro f a
  show Yield.run (step5CoResume PF MO HO G G') f (step5CoFuel G G' a)
      (step5CoStart PF MO HO G G' a) =
    some (step5F PF MO HO (centeredSolverF (shellOfAnswer f) G G' a.1) (latticeOfAnswer f) G G'
      a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
  rw [step5CoFuel_eq, step5CoStart, run_step5CoLevels, List.append_nil, step5CoLevels_nil,
    run_step5CoTuples PF MO HO G G' f _ _ _ [] _ le_rfl, List.reverse_nil, List.nil_append,
    lookupCosetF_step5CoMTable]
  rfl

/-- **Any larger budget works**: `step5Co` computes Step 5 within `N a` requests whenever
`step5CoFuel a ≤ N a`. -/
theorem step5Co_computes_of_le {N : Step5CoArgs n n' → ℕ}
    (hN : ∀ a, step5CoFuel G G' a ≤ N a) :
    (step5Co PF MO HO G G').Computes
      (fun f a => step5F PF MO HO (centeredSolverF (shellOfAnswer f) G G' a.1)
        (latticeOfAnswer f) G G' a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) N :=
  fun f a => Yield.run_of_le (step5Co_computes PF MO HO G G' f a) (hN a)

/-- **An oracle-free budget**: `step5Co` computes Step 5 within `|X|² |X'| + (|X'| + 1)^|X|`
requests on `(D, X, X', rho2, rho2')`. -/
theorem step5Co_computes_length :
    (step5Co PF MO HO G G').Computes
      (fun f a => step5F PF MO HO (centeredSolverF (shellOfAnswer f) G G' a.1)
        (latticeOfAnswer f) G G' a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
      (fun a => a.2.1.length * (a.2.2.1.length * a.2.1.length) +
        (a.2.2.1.length + 1) ^ a.2.1.length) :=
  step5Co_computes_of_le PF MO HO G G' (step5CoFuel_le G G')

/-- **The requests of `step5Co`** (general form): the shell requests of the executed level
comparisons, then the star lattice requests of the tuples of `step5TuplesF` (for the finite solver
induced by `f`), in order. -/
theorem step5Co_callsOf_eq (f : Req n n' → Ans n n') (a : Step5CoArgs n n') :
    (step5Co PF MO HO G G').callsOf f (step5CoFuel G G') a =
      (step5CoTriples G G' (step5CoFrameOf G a)).map
          (step5CoShellReq G G' (step5CoFrameOf G a)) ++
        (step5TuplesF PF MO HO (centeredSolverF (shellOfAnswer f) G G' a.1) G G' a.2.1 a.2.2.1
            a.2.2.2.1 a.2.2.2.2 (greedyPivotsF G a.2.1 a.2.2.2.1)).map
          (step5CoLatticeReq HO G G' (step5CoFrameOf G a)) := by
  show Yield.calls (step5CoResume PF MO HO G G') f (step5CoFuel G G' a)
      (step5CoStart PF MO HO G G' a) = _
  rw [step5CoFuel_eq, step5CoStart, calls_step5CoLevels, List.append_nil, step5CoLevels_nil,
    calls_step5CoTuples PF MO HO G G' f _ _ _ [] _ le_rfl]
  exact congrArg (fun l => _ ++ List.map _ l)
    (step5TuplesF_eq_filter_step5CoGlue PF MO HO G G' f (step5CoFrameOf G a)).symm

/-- **The requests of `step5Co`** on `(D, X, X', rho2, rho2')`: exactly the executed calls of Step 5
counted by `execShellNode` (`Cost/ExecTree.lean`) in the stars branch, in the same order: for each
level comparison `q ∈ step5LevelTriplesF … (greedyPivotsF G X rho2)`, the shell request
`Shell_D(Y, Y')` on its centered levels `(Y, Y') = step5SolverArgsF … q` with the squared radii
`headRho2F` (the request of `centeredSolverF`); then, for each tuple
`ws ∈ step5TuplesF PF MO HO (centeredSolverF (shellOfAnswer f) G G' D) … (greedyPivotsF G X rho2)`,
the lattice request on `step5LatticeArgsF … ws`. -/
theorem step5Co_callsOf (f : Req n n' → Ans n n') (D : ℕ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' : ℚ) :
    (step5Co PF MO HO G G').callsOf f (step5CoFuel G G') (D, X, X', rho2, rho2') =
      (step5LevelTriplesF G G' X X' rho2 rho2' (greedyPivotsF G X rho2)).map (fun q =>
          Req.shell D (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).1
            (headRho2F G (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).1)
            (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).2
            (headRho2F G' (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).2)) ++
        (step5TuplesF PF MO HO (centeredSolverF (shellOfAnswer f) G G' D) G G' X X' rho2 rho2'
            (greedyPivotsF G X rho2)).map (fun ws =>
          Req.lattice (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).1
            (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).2) :=
  step5Co_callsOf_eq PF MO HO G G' f (D, X, X', rho2, rho2')

/-- **The number of requests of `step5Co`**: the number of executed level comparisons plus the
number of executed star lattice calls. -/
theorem length_step5Co_callsOf (f : Req n n' → Ans n n') (D : ℕ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' : ℚ) :
    ((step5Co PF MO HO G G').callsOf f (step5CoFuel G G') (D, X, X', rho2, rho2')).length =
      (step5LevelTriplesF G G' X X' rho2 rho2' (greedyPivotsF G X rho2)).length +
        (step5TuplesF PF MO HO (centeredSolverF (shellOfAnswer f) G G' D) G G' X X' rho2 rho2'
          (greedyPivotsF G X rho2)).length := by
  rw [step5Co_callsOf, List.length_append, List.length_map, List.length_map]

/-- **The requests do not depend on the fuel beyond the budget**: with any fuel
`k ≥ step5CoFuel a`, the requests issued are those of `step5Co_callsOf`. -/
theorem step5Co_calls_of_le (f : Req n n' → Ans n n') (a : Step5CoArgs n n') {k : ℕ}
    (hk : step5CoFuel G G' a ≤ k) :
    Yield.calls (step5Co PF MO HO G G').resume f k ((step5Co PF MO HO G G').start a) =
      (step5Co PF MO HO G G').callsOf f (step5CoFuel G G') a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact Yield.calls_mono (step5Co_computes PF MO HO G G' f a) m

end Main

end SingleExponentialLIP.Algorithm
