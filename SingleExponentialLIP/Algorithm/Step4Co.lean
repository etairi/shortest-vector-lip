import SingleExponentialLIP.Algorithm.Coroutine
import SingleExponentialLIP.Algorithm.RecursionF

/-!
# Step 4 of `Shell_D` as a coroutine

The word RAM has no recursion, so the recursion of `Algorithm/RecursionF.lean` is run by a driver
with an explicit stack, every step being a coroutine with a first-order state
(`Algorithm/Coroutine.lean`). This module presents Step 4 of the finite comparison `Shell_D(X, X')`
of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* (§3.3, "One
lattice call and its fibers", with Lemma 18 and Corollary 2) as a coroutine `step4Co`, exactly as
`shellStepF` calls it: `step4F BS PF MO HO (centeredSolverF S G G' D) L G G' X X' W W'`.

## The coroutine

The arguments are `(D, X, X', W, W')` (`Step4CoArgs`); the oracles `BS`, `PF`, `MO`, `HO` and the
Gram matrices `G`, `G'` are parameters. The phases:

1. Start (`step4CoStart`): the label lattice request `L(ℤY, ℤY')` on `step4LatticeArgsF`
   (`step4CoLatticeReq`), suspending in `Step4CoState.label` with the frame of the call
   (`step4CoFrameOf`: the block, the shells and the small sides `smallSideF`, computed once).
2. Resuming in `label` (`step4CoResume`): the label coset `C_Y = Φ(L(ℤY, ℤY'); Y, Y')`, the point
   filter on the answer (`step4CoLabel`, as in `step4LabelCosetF`); `none` finishes with `none`.
3. The table of fiber comparisons (`step4CoAdvance`): the label pairs `(y, y') ∈ Y × Y'` are visited
   in the order of `step4TableF` (`step4CoPairs`). A pair failing the tests of `R_D` (`rD`: equal
   fiber sizes and equal squared center norms, `step4CoTest`) gets the row `none` with no request.
   At a pair passing them, the shell request `Shell_D(F_y − o, F'_{y'} − o')` of `centeredSolverF`
   is issued (`step4CoShellReq`), suspending in `Step4CoState.fiber`; on resumption the answer is
   extended by the centers (`centerExtend`, the last step of `rD`) and stored (`step4CoEntry`).
4. After the last pair (`step4CoFinish`): Lemma 18 (`assemblyF`, fuel `dim ⟨Y⟩`) on the instance
   built from the completed table (`step4CoInst`), and the rebase to `spanBasis H X`.

The states (`Step4CoState`) are first-order: a frame (`Step4CoFrame`: a number and four lists of
vectors), and in the table phase also the label coset (a compact coset), the rows stored so far
(a list of label pairs with optional compact cosets, most recent first), the pair being compared,
and the list of the remaining pairs.

## Main results

* `step4Co_computes`: `StepCo.Computes (step4Co …) (fun f a => step4F BS PF MO HO
  (centeredSolverF (shellOfAnswer f) G G' D) (latticeOfAnswer f) G G' X X' W W') (step4CoFuel …)`
  for `a = (D, X, X', W, W')`, with the budget `step4CoFuel a = |Y| · |Y'| + 1` (the label request
  and at most one request per label pair); `step4Co_computes_of_le` (any larger budget) and
  `step4Co_computes_length` (the budget `|X| · |X'| + 1`, free of the oracles).
* `step4Co_callsOf`: the requests issued are exactly
  `[.lattice (step4LatticeArgsF …).1 (step4LatticeArgsF …).2] ++ (step4CallsF …).map (fun p =>
  .shell D Y (headRho2F G Y) Y' (headRho2F G' Y'))` with `(Y, Y') = step4SolverArgsF … p`; in
  particular only the label request when the label coset is empty (`step4Co_callsOf_of_eq_none`).
  Also `step4Co_calls_of_le` (the same requests for any larger fuel) and `length_step4Co_callsOf`.
* The table: `run_step4CoAdvance` (the table loop from any intermediate state stores the rows of
  `step4TableF`), `run_step4CoAdvance_pairs` (started on all label pairs, it completes exactly
  `step4TableF` with the solver `centeredSolverF (shellOfAnswer f) G G' D`), `calls_step4CoAdvance`
  (its requests: the shell requests of the pairs passing the tests, in order), and
  `step4CoInst_step4TableF` (the instance of the completed table is `step4InstF`).
* `run_step4Co`, `calls_step4Co`: running `step4Co` is running `step4CoStart`/`step4CoResume`
  (use these, or `show`, rather than rewriting `(step4Co …).resume`, whose state type is
  `(step4Co …).σ`).

## Notes

* No hypothesis on the oracles or on the answers is needed: the statements are pure restatements,
  for every answering function `f`.
* The last transition evaluates `assemblyF` (fuel `C_Y.d`), whose own recursion (Lemma 18) makes
  no request: all its pair cosets are rows of the completed table. That recursion runs on
  `AsmInst`, whose pieces and pair cosets are functions (built here by `step4CoInst` from the
  first-order frame, label coset and table); a word-RAM implementation of this transition needs its
  own first-order representation of the assembly recursion.
-/

namespace SingleExponentialLIP.Algorithm

variable {n n' : ℕ}

/-! ### The coroutine -/

section Defs

/-- The arguments `(D, X, X', W, W')` of Step 4 as `shellStepF` calls it: the block `D` of the
finite calls, the shells `X`, `X'`, and the cut bases `W`, `W'` returned by Step 2. -/
abbrev Step4CoArgs (n n' : ℕ) : Type :=
  ℕ × List (Vec n) × List (Vec n') × List (Vec n) × List (Vec n')

/-- A table of fiber comparisons: label pairs with their stored comparisons (`none` for the
empty coset), as in `step4TableF`. -/
abbrev Step4CoTable (n n' : ℕ) : Type :=
  List ((Vec n × Vec n') × Option (CosetF n n'))

/-- The data of a Step 4 call kept across its requests: the block `D`, the shells `X`, `X'`, and
the bases `Eb`, `Eb'` of the small sides `E`, `E'` (`smallSideF`). -/
structure Step4CoFrame (n n' : ℕ) where
  /-- The block rank `D` of the finite calls. -/
  D : ℕ
  /-- The source shell `X`. -/
  X : List (Vec n)
  /-- The target shell `X'`. -/
  X' : List (Vec n')
  /-- A basis of the source small side `E`. -/
  Eb : List (Vec n)
  /-- A basis of the target small side `E'`. -/
  Eb' : List (Vec n')

/-- **The suspended states of Step 4** (first-order data: numbers, lists of vectors, compact
cosets, and a table of optional compact cosets). -/
inductive Step4CoState (n n' : ℕ) where
  /-- Waiting for the answer to the label lattice request `L(ℤY, ℤY')`. -/
  | label (fr : Step4CoFrame n n')
  /-- Waiting for the answer to the shell request of the label pair `p`, with the label coset
  `C`, the rows `tbl` of the pairs before `p` (most recent first) and the pairs `rest` after
  `p`. -/
  | fiber (fr : Step4CoFrame n n') (C : CosetF n n') (tbl : Step4CoTable n n')
      (p : Vec n × Vec n') (rest : List (Vec n × Vec n'))

/-- The frame of a Step 4 call on the arguments `(D, X, X', W, W')`: the small sides are computed
once (`smallSideF`). -/
def step4CoFrameOf (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (a : Step4CoArgs n n') : Step4CoFrame n n' where
  D := a.1
  X := a.2.1
  X' := a.2.2.1
  Eb := smallSideF HO G a.2.1 a.2.2.2.1
  Eb' := smallSideF HO G' a.2.2.1 a.2.2.2.2

/-- **The label lattice request** of Step 4: `L(ℤY, ℤY')` on the integral bases
`step4LatticeArgsF` of the label lattices. -/
def step4CoLatticeReq (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (a : Step4CoArgs n n') : Req n n' :=
  .lattice (step4LatticeArgsF HO G G' a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).1
    (step4LatticeArgsF HO G G' a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).2

/-- **The label coset** `C_Y = Φ(L(ℤY, ℤY'); Y, Y')` from the answer `a` to the label lattice
request: the point filter on the one-color singleton records of the labels (as in
`step4LabelCosetF`). -/
def step4CoLabel (PF : PointFilter) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step4CoFrame n n') (a : Ans n n') :
    Option (CosetF n n') :=
  a.bind fun C =>
    (PF.run G G' C (singletonRecords (labelsF G fr.Eb fr.X))
      (singletonRecords (labelsF G' fr.Eb' fr.X'))).map fun p => C.withRep p.1 p.2

/-- The label pairs `(y, y') ∈ Y × Y'`, in the order of `step4TableF`. -/
def step4CoPairs (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') : List (Vec n × Vec n') :=
  (labelsF G fr.Eb fr.X).flatMap fun y => (labelsF G' fr.Eb' fr.X').map fun y' => (y, y')

/-- **The tests of `R_D`** (`rD`) at a label pair `(y, y')`: equal fiber sizes and equal squared
center norms. Exactly the pairs passing them issue a shell request (the filter of
`step4CallsWithF`). -/
def step4CoTest (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') (p : Vec n × Vec n') : Bool :=
  decide ((fiberF G fr.Eb fr.X p.1).length = (fiberF G' fr.Eb' fr.X' p.2).length) &&
    decide (form G (centerF G (fiberF G fr.Eb fr.X p.1)) (centerF G (fiberF G fr.Eb fr.X p.1)) =
      form G' (centerF G' (fiberF G' fr.Eb' fr.X' p.2)) (centerF G' (fiberF G' fr.Eb' fr.X' p.2)))

/-- **The shell request** of the fiber comparison at a label pair `(y, y')`: `Shell_D` on the
centered fibers `F_y − o`, `F'_{y'} − o'`, with the squared radii read off their first points
(the request made by `centeredSolverF`). -/
def step4CoShellReq (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') (p : Vec n × Vec n') : Req n n' :=
  .shell fr.D (centeredF G (fiberF G fr.Eb fr.X p.1))
    (headRho2F G (centeredF G (fiberF G fr.Eb fr.X p.1)))
    (centeredF G' (fiberF G' fr.Eb' fr.X' p.2))
    (headRho2F G' (centeredF G' (fiberF G' fr.Eb' fr.X' p.2)))

/-- **The stored row** of a label pair `(y, y')` from the answer `a` to its shell request: the
answer extended by the centers `o_{F_y} ↦ o_{F'_{y'}}` (`centerExtend`, the last step of
`rD`). -/
def step4CoEntry (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') (p : Vec n × Vec n') (a : Ans n n') :
    (Vec n × Vec n') × Option (CosetF n n') :=
  (p, a.map fun C => centerExtend C (centerF G (fiberF G fr.Eb fr.X p.1))
    (centerF G' (fiberF G' fr.Eb' fr.X' p.2)))

/-- **The instance of Lemma 18 from a table** of fiber comparisons: `step4InstF` with the table
`tbl` in place of `step4TableF` (`step4CoInst_step4TableF`). -/
def step4CoInst (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (X : List (Vec n)) (X' : List (Vec n')) (Eb : List (Vec n)) (Eb' : List (Vec n'))
    (C : CosetF n n') (tbl : Step4CoTable n n') : AsmInst n n' where
  w := C.d
  basis := C.src
  gens := C.gens
  Y := labelsF G Eb X
  Z := (labelsF G' Eb' X').map (step4BwdF C)
  P := fiberF G Eb X
  P' := fun z => fiberF G' Eb' X' (step4FwdF C z)
  C := step4PairF tbl C

/-- **The last phase of Step 4**: Lemma 18 (`assemblyF`, fuel `dim ⟨Y⟩`) on the instance of the
completed table, then rebasing to the basis `spanBasis H X` of `ℤX`. -/
def step4CoFinish (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle)
    (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') (C : CosetF n n') (tbl : Step4CoTable n n') : Ans n n' :=
  (assemblyF BS PF MO HO C.d G G' (step4CoInst G G' fr.X fr.X' fr.Eb fr.Eb' C tbl)).bind
    fun A => A.rebaseList (spanBasis HO fr.X)

/-- **The table loop** of Step 4, from the rows `tbl` already stored (most recent first) and the
label pairs `rest` still to visit: a pair failing the tests of `R_D` gets the row `none` with no
request; at the first pair passing them, its shell request is issued (suspending in `fiber`);
when no pair is left, the last phase runs on the completed table. -/
def step4CoAdvance (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle)
    (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') (C : CosetF n n') :
    Step4CoTable n n' → List (Vec n × Vec n') → Yield (Step4CoState n n') n n'
  | tbl, [] => .done (step4CoFinish BS PF MO HO G G' fr C tbl.reverse)
  | tbl, p :: rest =>
    if step4CoTest G G' fr p then .call (step4CoShellReq G G' fr p) (.fiber fr C tbl p rest)
    else step4CoAdvance BS PF MO HO G G' fr C ((p, none) :: tbl) rest

/-- **The first transition** of Step 4: the label lattice request, suspending in `label`. -/
def step4CoStart (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (a : Step4CoArgs n n') : Yield (Step4CoState n n') n n' :=
  .call (step4CoLatticeReq HO G G' a) (.label (step4CoFrameOf HO G G' a))

/-- **Resuming Step 4** with the answer `a` to the last request: after the label lattice request,
the label coset (`none` finishes with `none`) and the table loop from the first label pair; after
a shell request, its row is stored and the table loop continues. -/
def step4CoResume (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle)
    (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    Step4CoState n n' → Ans n n' → Yield (Step4CoState n n') n n'
  | .label fr, a =>
    match step4CoLabel PF G G' fr a with
    | none => .done none
    | some C => step4CoAdvance BS PF MO HO G G' fr C [] (step4CoPairs G G' fr)
  | .fiber fr C tbl p rest, a =>
    step4CoAdvance BS PF MO HO G G' fr C (step4CoEntry G G' fr p a :: tbl) rest

/-- **Step 4 of `Shell_D` as a coroutine**: arguments `(D, X, X', W, W')` (`Step4CoArgs`), state
type `Step4CoState`, first transition `step4CoStart`, resumption `step4CoResume`. -/
def step4Co (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    StepCo (Step4CoArgs n n') n n' where
  σ := Step4CoState n n'
  start := step4CoStart HO G G'
  resume := step4CoResume BS PF MO HO G G'

/-- The request budget of Step 4 on `(D, X, X', W, W')`: the label request and one request per
label pair, `|Y| · |Y'| + 1`. -/
def step4CoFuel (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (a : Step4CoArgs n n') : ℕ :=
  (labelsF G (smallSideF HO G a.2.1 a.2.2.2.1) a.2.1).length *
    (labelsF G' (smallSideF HO G' a.2.2.1 a.2.2.2.2) a.2.2.1).length + 1

end Defs

/-! ### Unfolding -/

section Unfold

variable (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- Running `step4Co` is running its transitions `step4CoStart` and `step4CoResume`. -/
theorem run_step4Co (f : Req n n' → Ans n n') (k : ℕ) (a : Step4CoArgs n n') :
    Yield.run (step4Co BS PF MO HO G G').resume f k ((step4Co BS PF MO HO G G').start a) =
      Yield.run (step4CoResume BS PF MO HO G G') f k (step4CoStart HO G G' a) :=
  rfl

/-- The requests of `step4Co` are those of its transitions `step4CoStart` and
`step4CoResume`. -/
theorem calls_step4Co (f : Req n n' → Ans n n') (k : ℕ) (a : Step4CoArgs n n') :
    Yield.calls (step4Co BS PF MO HO G G').resume f k ((step4Co BS PF MO HO G G').start a) =
      Yield.calls (step4CoResume BS PF MO HO G G') f k (step4CoStart HO G G' a) :=
  rfl

/-- After the label lattice request, an empty label coset finishes Step 4 with `none`. -/
theorem step4CoResume_label_of_eq_none {fr : Step4CoFrame n n'} {a : Ans n n'}
    (h : step4CoLabel PF G G' fr a = none) :
    step4CoResume BS PF MO HO G G' (.label fr) a = .done none := by
  simp only [step4CoResume, h]

/-- After the label lattice request, a label coset `C` starts the table loop on all label
pairs. -/
theorem step4CoResume_label_of_eq_some {fr : Step4CoFrame n n'} {a : Ans n n'} {C : CosetF n n'}
    (h : step4CoLabel PF G G' fr a = some C) :
    step4CoResume BS PF MO HO G G' (.label fr) a =
      step4CoAdvance BS PF MO HO G G' fr C [] (step4CoPairs G G' fr) := by
  simp only [step4CoResume, h]

/-- After a shell request, its row is stored and the table loop continues. -/
theorem step4CoResume_fiber (fr : Step4CoFrame n n') (C : CosetF n n') (tbl : Step4CoTable n n')
    (p : Vec n × Vec n') (rest : List (Vec n × Vec n')) (a : Ans n n') :
    step4CoResume BS PF MO HO G G' (.fiber fr C tbl p rest) a =
      step4CoAdvance BS PF MO HO G G' fr C (step4CoEntry G G' fr p a :: tbl) rest :=
  rfl

/-- The table loop with no pair left runs the last phase on the completed table. -/
theorem step4CoAdvance_nil (fr : Step4CoFrame n n') (C : CosetF n n') (tbl : Step4CoTable n n') :
    step4CoAdvance BS PF MO HO G G' fr C tbl [] =
      .done (step4CoFinish BS PF MO HO G G' fr C tbl.reverse) := by
  rw [step4CoAdvance]

/-- At a pair passing the tests of `R_D`, the table loop issues its shell request. -/
theorem step4CoAdvance_cons_of_true (fr : Step4CoFrame n n') (C : CosetF n n')
    (tbl : Step4CoTable n n') (rest : List (Vec n × Vec n')) {p : Vec n × Vec n'}
    (hp : step4CoTest G G' fr p = true) :
    step4CoAdvance BS PF MO HO G G' fr C tbl (p :: rest) =
      .call (step4CoShellReq G G' fr p) (.fiber fr C tbl p rest) := by
  rw [step4CoAdvance, ite_eq_left hp]

/-- At a pair failing the tests of `R_D`, the table loop stores `none` and goes on. -/
theorem step4CoAdvance_cons_of_false (fr : Step4CoFrame n n') (C : CosetF n n')
    (tbl : Step4CoTable n n') (rest : List (Vec n × Vec n')) {p : Vec n × Vec n'}
    (hp : step4CoTest G G' fr p = false) :
    step4CoAdvance BS PF MO HO G G' fr C tbl (p :: rest) =
      step4CoAdvance BS PF MO HO G G' fr C ((p, none) :: tbl) rest := by
  rw [step4CoAdvance, ite_eq_right (by simp [hp])]

/-- The tests of `R_D` at a label pair. -/
theorem step4CoTest_eq_true_iff (fr : Step4CoFrame n n') (p : Vec n × Vec n') :
    step4CoTest G G' fr p = true ↔
      (fiberF G fr.Eb fr.X p.1).length = (fiberF G' fr.Eb' fr.X' p.2).length ∧
        form G (centerF G (fiberF G fr.Eb fr.X p.1)) (centerF G (fiberF G fr.Eb fr.X p.1)) =
          form G' (centerF G' (fiberF G' fr.Eb' fr.X' p.2))
            (centerF G' (fiberF G' fr.Eb' fr.X' p.2)) := by
  simp only [step4CoTest, Bool.and_eq_true, decide_eq_true_eq]

/-- The number of label pairs is `|Y| · |Y'|`. -/
theorem length_step4CoPairs (fr : Step4CoFrame n n') :
    (step4CoPairs G G' fr).length =
      (labelsF G fr.Eb fr.X).length * (labelsF G' fr.Eb' fr.X').length := by
  unfold step4CoPairs
  generalize labelsF G fr.Eb fr.X = Y
  induction Y with
  | nil => simp
  | cons y Y ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    ring

/-- The budget `step4CoFuel` is the number of label pairs plus one. -/
theorem step4CoFuel_eq (a : Step4CoArgs n n') :
    step4CoFuel HO G G' a = (step4CoPairs G G' (step4CoFrameOf HO G G' a)).length + 1 := by
  rw [length_step4CoPairs]
  rfl

end Unfold

/-! ### The table of fiber comparisons -/

section Table

variable (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **A row from an answer**: at a label pair passing the tests of `R_D`, the row stored from the
answer of `f` to its shell request is the row of `step4TableF` for the solver
`centeredSolverF (shellOfAnswer f) G G' D`, namely `R_D(F_y, F'_{y'})`. -/
theorem step4CoEntry_eq_rD (f : Req n n' → Ans n n') (fr : Step4CoFrame n n')
    {p : Vec n × Vec n'} (hp : step4CoTest G G' fr p = true) :
    step4CoEntry G G' fr p (f (step4CoShellReq G G' fr p)) =
      (p, rD (centeredSolverF (shellOfAnswer f) G G' fr.D) G G' (fiberF G fr.Eb fr.X p.1)
        (fiberF G' fr.Eb' fr.X' p.2)) := by
  obtain ⟨h₁, h₂⟩ := (step4CoTest_eq_true_iff G G' fr p).1 hp
  rw [rD_eq_map h₁ h₂]
  rfl

/-- **A row without a request**: at a label pair failing the tests, `R_D` is `none`, whatever the
solver. -/
theorem rD_eq_none_of_step4CoTest_eq_false
    (S : List (Vec n) → List (Vec n') → Option (CosetF n n')) (fr : Step4CoFrame n n')
    {p : Vec n × Vec n'} (hp : step4CoTest G G' fr p = false) :
    rD S G G' (fiberF G fr.Eb fr.X p.1) (fiberF G' fr.Eb' fr.X' p.2) = none := by
  by_cases h₁ : (fiberF G fr.Eb fr.X p.1).length = (fiberF G' fr.Eb' fr.X' p.2).length
  · refine rD_eq_none_of_form_ne fun h₂ => ?_
    have h := (step4CoTest_eq_true_iff G G' fr p).2 ⟨h₁, h₂⟩
    rw [hp] at h
    exact Bool.false_ne_true h
  · exact rD_eq_none_of_length_ne h₁

/-- **The table loop computes the rows of `step4TableF`**: run from the stored rows `tbl` (most
recent first) on the remaining label pairs `rest`, with at least `|rest|` requests answered by
`f`, the loop finishes with the last phase on `tbl` (in order) followed by the rows
`(p, R_D(F_{p.1}, F'_{p.2}))` of the pairs `p ∈ rest`, for the solver
`centeredSolverF (shellOfAnswer f) G G' D`. -/
theorem run_step4CoAdvance (f : Req n n' → Ans n n') (fr : Step4CoFrame n n') (C : CosetF n n')
    (rest : List (Vec n × Vec n')) (tbl : Step4CoTable n n') (k : ℕ) (hk : rest.length ≤ k) :
    Yield.run (step4CoResume BS PF MO HO G G') f k
        (step4CoAdvance BS PF MO HO G G' fr C tbl rest) =
      some (step4CoFinish BS PF MO HO G G' fr C (tbl.reverse ++ rest.map fun p =>
        (p, rD (centeredSolverF (shellOfAnswer f) G G' fr.D) G G' (fiberF G fr.Eb fr.X p.1)
          (fiberF G' fr.Eb' fr.X' p.2)))) := by
  induction rest generalizing tbl k with
  | nil =>
    rw [step4CoAdvance_nil, Yield.run_done, List.map_nil, List.append_nil]
  | cons p rest ih =>
    rw [List.length_cons] at hk
    by_cases hp : step4CoTest G G' fr p = true
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [step4CoAdvance_cons_of_true BS PF MO HO G G' fr C tbl rest hp, Yield.run_succ_call,
        step4CoResume_fiber, ih _ k (by omega), step4CoEntry_eq_rD G G' f fr hp]
      simp only [List.reverse_cons, List.map_cons, List.append_assoc, List.singleton_append]
    · have hp' : step4CoTest G G' fr p = false := by simpa using hp
      rw [step4CoAdvance_cons_of_false BS PF MO HO G G' fr C tbl rest hp', ih _ k (by omega)]
      simp only [List.reverse_cons, List.map_cons, List.append_assoc, List.singleton_append,
        rD_eq_none_of_step4CoTest_eq_false G G' (centeredSolverF (shellOfAnswer f) G G' fr.D) fr
          hp']

/-- **The completed table is `step4TableF`**: the table loop started on all label pairs with no
row stored, with at least `|Y| · |Y'|` requests answered by `f`, finishes with the last phase on
`step4TableF` for the solver `centeredSolverF (shellOfAnswer f) G G' D` of Step 4. -/
theorem run_step4CoAdvance_pairs (f : Req n n' → Ans n n') (fr : Step4CoFrame n n')
    (C : CosetF n n') {k : ℕ} (hk : (step4CoPairs G G' fr).length ≤ k) :
    Yield.run (step4CoResume BS PF MO HO G G') f k
        (step4CoAdvance BS PF MO HO G G' fr C [] (step4CoPairs G G' fr)) =
      some (step4CoFinish BS PF MO HO G G' fr C
        (step4TableF (centeredSolverF (shellOfAnswer f) G G' fr.D) G G' (labelsF G fr.Eb fr.X)
          (labelsF G' fr.Eb' fr.X') (fiberF G fr.Eb fr.X) (fiberF G' fr.Eb' fr.X'))) := by
  rw [run_step4CoAdvance BS PF MO HO G G' f fr C _ [] k hk]
  rfl

/-- **The requests of the table loop**: the shell requests of the remaining label pairs that pass
the tests of `R_D`, in order (whatever the answers are). -/
theorem calls_step4CoAdvance (f : Req n n' → Ans n n') (fr : Step4CoFrame n n')
    (C : CosetF n n') (rest : List (Vec n × Vec n')) (tbl : Step4CoTable n n') (k : ℕ)
    (hk : rest.length ≤ k) :
    Yield.calls (step4CoResume BS PF MO HO G G') f k
        (step4CoAdvance BS PF MO HO G G' fr C tbl rest) =
      (rest.filter (step4CoTest G G' fr)).map (step4CoShellReq G G' fr) := by
  induction rest generalizing tbl k with
  | nil =>
    rw [step4CoAdvance_nil, Yield.calls_done]
    rfl
  | cons p rest ih =>
    rw [List.length_cons] at hk
    by_cases hp : step4CoTest G G' fr p = true
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [step4CoAdvance_cons_of_true BS PF MO HO G G' fr C tbl rest hp, Yield.calls_succ_call,
        step4CoResume_fiber, ih _ k (by omega), List.filter_cons_of_pos hp, List.map_cons]
    · have hp' : step4CoTest G G' fr p = false := by simpa using hp
      rw [step4CoAdvance_cons_of_false BS PF MO HO G G' fr C tbl rest hp', ih _ k (by omega),
        List.filter_cons_of_neg hp]

/-- **The instance of the completed table is `step4InstF`**. -/
theorem step4CoInst_step4TableF (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (X : List (Vec n)) (X' : List (Vec n')) (Eb : List (Vec n)) (Eb' : List (Vec n'))
    (C : CosetF n n') :
    step4CoInst G G' X X' Eb Eb' C
        (step4TableF S G G' (labelsF G Eb X) (labelsF G' Eb' X') (fiberF G Eb X)
          (fiberF G' Eb' X')) =
      step4InstF S G G' X X' Eb Eb' C :=
  rfl

/-- `step4F` with the solvers induced by an answering function `f`, in the shape of the
coroutine: the label coset from the answer to the label lattice request, then the last phase on
`step4TableF`. -/
theorem step4F_eq_bind_step4CoLabel (f : Req n n' → Ans n n') (a : Step4CoArgs n n') :
    step4F BS PF MO HO (centeredSolverF (shellOfAnswer f) G G' a.1) (latticeOfAnswer f) G G'
        a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 =
      (step4CoLabel PF G G' (step4CoFrameOf HO G G' a) (f (step4CoLatticeReq HO G G' a))).bind
        fun C => step4CoFinish BS PF MO HO G G' (step4CoFrameOf HO G G' a) C
          (step4TableF (centeredSolverF (shellOfAnswer f) G G' (step4CoFrameOf HO G G' a).D) G G'
            (labelsF G (step4CoFrameOf HO G G' a).Eb (step4CoFrameOf HO G G' a).X)
            (labelsF G' (step4CoFrameOf HO G G' a).Eb' (step4CoFrameOf HO G G' a).X')
            (fiberF G (step4CoFrameOf HO G G' a).Eb (step4CoFrameOf HO G G' a).X)
            (fiberF G' (step4CoFrameOf HO G G' a).Eb' (step4CoFrameOf HO G G' a).X')) :=
  rfl

/-- The fiber comparisons executed by `step4F` (with the lattice solver induced by `f`), in the
shape of the coroutine: the label pairs passing the tests of `R_D` if the label coset is
nonempty, none otherwise. -/
theorem step4CallsF_eq_step4Co (f : Req n n' → Ans n n') (a : Step4CoArgs n n') :
    step4CallsF PF HO (latticeOfAnswer f) G G' a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 =
      if (step4CoLabel PF G G' (step4CoFrameOf HO G G' a)
          (f (step4CoLatticeReq HO G G' a))).isSome then
        (step4CoPairs G G' (step4CoFrameOf HO G G' a)).filter
          (step4CoTest G G' (step4CoFrameOf HO G G' a))
      else [] :=
  rfl

end Table

/-! ### Correctness and requests of the coroutine -/

section Main

variable (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **Step 4 as a coroutine computes Step 4.** For every answering function `f` and arguments
`a = (D, X, X', W, W')`, the coroutine `step4Co` started on `a` returns, within
`step4CoFuel a = |Y| · |Y'| + 1` requests answered by `f`, the value of Step 4 as `shellStepF`
calls it: `step4F BS PF MO HO (centeredSolverF (shellOfAnswer f) G G' D) (latticeOfAnswer f) G G'
X X' W W'`. -/
theorem step4Co_computes :
    (step4Co BS PF MO HO G G').Computes
      (fun f a => step4F BS PF MO HO (centeredSolverF (shellOfAnswer f) G G' a.1)
        (latticeOfAnswer f) G G' a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
      (step4CoFuel HO G G') := by
  intro f a
  show Yield.run (step4CoResume BS PF MO HO G G') f (step4CoFuel HO G G' a)
      (step4CoStart HO G G' a) =
    some (step4F BS PF MO HO (centeredSolverF (shellOfAnswer f) G G' a.1) (latticeOfAnswer f) G G'
      a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
  rw [step4CoFuel_eq, step4CoStart, Yield.run_succ_call,
    step4F_eq_bind_step4CoLabel BS PF MO HO G G' f a]
  rcases Option.eq_none_or_eq_some
      (step4CoLabel PF G G' (step4CoFrameOf HO G G' a) (f (step4CoLatticeReq HO G G' a))) with
    h | ⟨C, h⟩
  · rw [step4CoResume_label_of_eq_none BS PF MO HO G G' h, Yield.run_done, h]
    rfl
  · rw [step4CoResume_label_of_eq_some BS PF MO HO G G' h,
      run_step4CoAdvance_pairs BS PF MO HO G G' f _ C le_rfl, h]
    rfl

/-- **Any larger budget works**: `step4Co` computes Step 4 within `N a` requests whenever
`step4CoFuel a ≤ N a`. -/
theorem step4Co_computes_of_le {N : Step4CoArgs n n' → ℕ}
    (hN : ∀ a, step4CoFuel HO G G' a ≤ N a) :
    (step4Co BS PF MO HO G G').Computes
      (fun f a => step4F BS PF MO HO (centeredSolverF (shellOfAnswer f) G G' a.1)
        (latticeOfAnswer f) G G' a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) N :=
  fun f a => Yield.run_of_le (step4Co_computes BS PF MO HO G G' f a) (hN a)

private theorem step4Co_length_labelsF_le (G : Matrix (Fin n) (Fin n) ℚ) (Eb X : List (Vec n)) :
    (labelsF G Eb X).length ≤ X.length := by
  unfold labelsF
  calc (X.map (projF G Eb)).dedup.length ≤ (X.map (projF G Eb)).length :=
        (List.dedup_sublist _).length_le
    _ = X.length := by simp

/-- **An oracle-free budget**: `step4Co` computes Step 4 within `|X| · |X'| + 1` requests on
`(D, X, X', W, W')`. -/
theorem step4Co_computes_length :
    (step4Co BS PF MO HO G G').Computes
      (fun f a => step4F BS PF MO HO (centeredSolverF (shellOfAnswer f) G G' a.1)
        (latticeOfAnswer f) G G' a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
      (fun a => a.2.1.length * a.2.2.1.length + 1) :=
  step4Co_computes_of_le BS PF MO HO G G' fun _ =>
    Nat.add_le_add_right (Nat.mul_le_mul (step4Co_length_labelsF_le G _ _)
      (step4Co_length_labelsF_le G' _ _)) 1

/-- **The requests of `step4Co`** (general form): the label lattice request, then the shell
requests of the fiber comparisons executed by `step4F` (`step4CallsF`, for the lattice solver
induced by `f`), in order. -/
theorem step4Co_callsOf_eq (f : Req n n' → Ans n n') (a : Step4CoArgs n n') :
    (step4Co BS PF MO HO G G').callsOf f (step4CoFuel HO G G') a =
      step4CoLatticeReq HO G G' a ::
        (step4CallsF PF HO (latticeOfAnswer f) G G' a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).map
          (step4CoShellReq G G' (step4CoFrameOf HO G G' a)) := by
  show Yield.calls (step4CoResume BS PF MO HO G G') f (step4CoFuel HO G G' a)
      (step4CoStart HO G G' a) = _
  rw [step4CoFuel_eq, step4CoStart, Yield.calls_succ_call,
    step4CallsF_eq_step4Co PF HO G G' f a]
  rcases Option.eq_none_or_eq_some
      (step4CoLabel PF G G' (step4CoFrameOf HO G G' a) (f (step4CoLatticeReq HO G G' a))) with
    h | ⟨C, h⟩
  · rw [step4CoResume_label_of_eq_none BS PF MO HO G G' h, Yield.calls_done, h]
    rfl
  · rw [step4CoResume_label_of_eq_some BS PF MO HO G G' h,
      calls_step4CoAdvance BS PF MO HO G G' f _ C _ [] _ le_rfl, h]
    rfl

/-- **The requests of `step4Co`** on `(D, X, X', W, W')`: exactly the label lattice request on
`step4LatticeArgsF`, followed, for each fiber comparison `p` executed by `step4F`
(`step4CallsF`, the label pairs passing the tests of `R_D` when the label coset is nonempty, in
the order of `step4TableF`), by the shell request `Shell_D(Y, Y')` on its centered fibers
`(Y, Y') = step4SolverArgsF … p` with the squared radii `headRho2F` (the request of
`centeredSolverF`). -/
theorem step4Co_callsOf (f : Req n n' → Ans n n') (D : ℕ) (X : List (Vec n))
    (X' : List (Vec n')) (W : List (Vec n)) (W' : List (Vec n')) :
    (step4Co BS PF MO HO G G').callsOf f (step4CoFuel HO G G') (D, X, X', W, W') =
      [.lattice (step4LatticeArgsF HO G G' X X' W W').1 (step4LatticeArgsF HO G G' X X' W W').2] ++
        (step4CallsF PF HO (latticeOfAnswer f) G G' X X' W W').map fun p =>
          .shell D (step4SolverArgsF HO G G' X X' W W' p).1
            (headRho2F G (step4SolverArgsF HO G G' X X' W W' p).1)
            (step4SolverArgsF HO G G' X X' W W' p).2
            (headRho2F G' (step4SolverArgsF HO G G' X X' W W' p).2) :=
  step4Co_callsOf_eq BS PF MO HO G G' f (D, X, X', W, W')

/-- **Only the label request after an empty label coset**: if the label coset
`C_Y = Φ(L(ℤY, ℤY'); Y, Y')` (for the lattice solver induced by `f`) is empty, `step4Co` issues
only the label lattice request. -/
theorem step4Co_callsOf_of_eq_none (f : Req n n' → Ans n n') (D : ℕ) (X : List (Vec n))
    (X' : List (Vec n')) (W : List (Vec n)) (W' : List (Vec n'))
    (h : step4LabelCosetF PF HO (latticeOfAnswer f) G G' (labelsF G (smallSideF HO G X W) X)
      (labelsF G' (smallSideF HO G' X' W') X') = none) :
    (step4Co BS PF MO HO G G').callsOf f (step4CoFuel HO G G') (D, X, X', W, W') =
      [.lattice (step4LatticeArgsF HO G G' X X' W W').1
        (step4LatticeArgsF HO G G' X X' W W').2] := by
  have hcalls : step4CallsF PF HO (latticeOfAnswer f) G G' X X' W W' = [] := by
    unfold step4CallsF step4CallsWithF
    rw [h]
    rfl
  rw [step4Co_callsOf, hcalls]
  rfl

/-- **The number of requests of `step4Co`**: one plus the number of executed fiber
comparisons. -/
theorem length_step4Co_callsOf (f : Req n n' → Ans n n') (a : Step4CoArgs n n') :
    ((step4Co BS PF MO HO G G').callsOf f (step4CoFuel HO G G') a).length =
      (step4CallsF PF HO (latticeOfAnswer f) G G' a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).length + 1 := by
  rw [step4Co_callsOf_eq, List.length_cons, List.length_map]

/-- **The requests do not depend on the fuel beyond the budget**: with any fuel
`k ≥ step4CoFuel a`, the requests issued are those of `step4Co_callsOf`. -/
theorem step4Co_calls_of_le (f : Req n n' → Ans n n') (a : Step4CoArgs n n') {k : ℕ}
    (hk : step4CoFuel HO G G' a ≤ k) :
    Yield.calls (step4Co BS PF MO HO G G').resume f k ((step4Co BS PF MO HO G G').start a) =
      (step4Co BS PF MO HO G G').callsOf f (step4CoFuel HO G G') a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact Yield.calls_mono (step4Co_computes BS PF MO HO G G' f a) m

end Main

end SingleExponentialLIP.Algorithm
