import SingleExponentialLIP.Algorithm.Step3F
import SingleExponentialLIP.Algorithm.GlueF
import SingleExponentialLIP.Algorithm.LatticeFilter

/-!
# Level F: Step 5 of `Shell_D` (spanning stars, Eqs. (15)–(17), (19), Proposition 2)

Step 5 of the finite comparison `Shell_D(X, X')` of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (§3.3) is reached when both least maximizers of
Lemma 7 vanish. It takes greedy pivots `z = (z₁, …, z_k)` (Eq. (15)); computes, for every pivot
`zᵢ` and every target pivot `z'`, the coset `M_{i,z'}` of the isometries `U_{zᵢ} → U'_{z'}` sending
`zᵢ ↦ z'` and `N_{zᵢ}` onto `N'_{z'}` (Eq. (16)), by comparing the levels with `R_D` and gluing
them with the map on the line `zᵢ ↦ z'`; and, for every ordered tuple `w` of distinct target
pivots, the coset `C_w = Φ(G_w ⊕ L_w; X, X'; z, w)` (Eq. (17)), where `G_w` glues the `M_{i,wᵢ}`
(Lemma 5) and `L_w = L(π_{U⊥} J, π_{U'⊥} J')` is a lattice call. The proof of Proposition 2 shows
`C_w = {u ∈ Iso(X, X') : u zᵢ = wᵢ}` (Eq. (19)) and returns the union of the `C_w` in compact form
(Lemma 17). This module implements Step 5 as computable Level-F functions, with the finite solver
`S` (for `R_D` on the levels) and the lattice solver `L` as arguments, and proves it correct
against the Layer-2 transporter `Iso(X, X')` (`pointTransporter`), through
`mem_pointTransporter_and_pivots_iff` and `carries_neighbors_iff_levels` (`Shell/Stars.lean`).

## The procedure

* `greedyPivotsF G X rho2` (Eq. (15)): `T₀ = 0`; while `2 dim T_j < d` (`d = rankF X = dim ⟨X⟩`),
  the first eligible pivot in input order (`firstMaxF`) among the maximizers of `dim (T_j + U_z)`
  (`greedyGainF`; dimensions are `rankF`, the length of `basisF`), with a guard that stops when no
  star enlarges `T_j` (it makes the pivots distinct in every case).
* `starCosetF` (Eq. (16)): the level test `levelTestF` (equal multiplicities on every nonempty
  level of either side); the pieces `starPiecesF` (the line, `pairCosetF`, and `rD S` once per
  level `a` of `zᵢ`), glued by `gluePiecesF` (`glueF`). `starTableF`, `lookupCosetF`, `step5MF`:
  the cosets `M_{zᵢ,z'}`, computed once per pair and stored.
* `tupleCosetF` (Eq. (17)): the rank test `dim U = dim U'`; `G_w = tupleGlueF` (`glueF` on the
  stars); `L_w = L` on the bases `projBasis` of `π_{U⊥} J`, `π_{U'⊥} J'`; the product
  `CosetF.prod`; the point filter (Corollary 1, `PointFilter`) on `pivotRecordsF` (the points with
  color `0`, the marks `zᵢ ↦ wᵢ` with the distinct colors `1, …, k`, `markRecordsF`); rebasing to
  `spanBasis H X`.
* `step5WithF … zs` (any pivots) and `step5F = step5WithF … (greedyPivotsF G X rho2)`: the merge
  (`CosetF.merge`, Lemma 17) of the `C_w` over the ordered tuples `injTuplesF k Z'` of distinct
  target pivots.
* The executed recursive calls: `step5LevelTriplesF` with `step5SolverArgsF` (the calls of `S` made
  by `R_D`: level test passed and equal squared center norms) and `step5TuplesF` with
  `step5LatticeArgsF` (the calls of `L`: equal sum ranks and `G_w ≠ ∅`).

## Main results

Realizations as in `docs/LEVELF_API.md`: independent `b`, `b'` with Gram matrices `G`, `G'` in
rational forms `Q`, `Q'`; duplicate-free `X`, `X'`; `ρ² = rho2 = rho2'` and equal thresholds
`s_h(X) = s_h(X')` (the tests of Step 1, automatic in the Step 5 branch). No sphericity is used.

* **(16)** `optRealizes_starCosetF`: `M_{z,z'}` realizes `starIsoSet` on `U_z → U'_{z'}`, given
  `S` correct at the level pairs where `R_D` calls it (`SolverSpecAt`).
* **(17), (19)** `prod_spec_of_stars` (the product `G_w ⊕ L_w`) and `tupleCosetF_spec`: `C_w` is
  `none` exactly when `{u ∈ Iso(X, X') : u zᵢ = wᵢ} = ∅` (`pivotTransporter`), and otherwise a
  valid coset over `spanBasis H X` realizing it.
* **Proposition 2 (Step 5)** `step5WithF_spec`, `step5F_spec`, `step5F_spec_of_branchF_eq_stars`:
  with `S` and `L` correct at the executed calls, Step 5 is `none` exactly when `Iso(X, X') = ∅`,
  and otherwise a valid coset over `spanBasis H X` realizing `Iso(X, X')`. Ingredients:
  `exists_mem_injTuplesF_of_mem_pointTransporter` ("every isometry occurs at the tuple of its
  pivot images, regardless of how ties in (15) were broken") and `merge_spec_of_cover` (the union
  in compact form: `Iso(X, X')` is a coset, `setOf_carries_eq_isoCoset`).
* **Eq. (15)** `greedyPivotsF_spec` (distinct eligible pivots), `greedyPivotsF_chain` (each pivot
  is the first maximizer in input order, chosen while `2 dim T_j < d`, strictly enlarging `T_j`;
  at the end `d ≤ 2 dim T_k` or no star enlarges `T_k`), `le_two_mul_rankF_greedyPivotsF` (in the
  Step 5 branch, `δ = 0`, with nonzero stars, the chain stops exactly when `d ≤ 2 dim T_k`: the
  guard never fires, by Lemma 7), realized by `rankF_eq_finrank_span`, `rankF_starsOfF_eq_finrank`,
  `greedyGainF_eq_finrank` (real dimensions of the star sums `starSpan`) and
  `finrank_span_rat_realize` (rational dimensions).
* **The potential tree's pivots** `pivot_eq_greedyPivotsF_of_unique`: in the Step 5 branch, if the
  greedy maximizer is unique at every step, `pivotCount = k` and `pivot i = zᵢ` (realized).
* **The executed calls and the potential tree** (Lemma 19) `subperm_step5LevelTriplesF`,
  `subperm_step5LevelChildren`, `toFinset_map_step5SolverArgsF`, `perm_map_injTuplesF`,
  `subperm_step5LatticeChildren`, `exists_finiteTree_succ_step5`: the potential subtrees of the
  executed calls form sub-multisets of the level children (`levelTriples`) and of the star lattice
  children (`starTuples`) of the Step 5 node of `finiteTree`, under the hypotheses `hk`, `hpiv`
  that the potential tree's pivots are the realized Level-F pivots;
  `exists_finiteTree_succ_step5_of_unique`: the same with no such hypothesis when the greedy
  maximizers are unique.
* Reusable: `rebaseList_spanBasis_spec` (Step 3's rebasing for any set of isometries carrying `X`
  onto `X'`), `gluePiecesF_spec`, `computesTransporter_pairCosetF`,
  `recordsMatch_pivotRecordsF_iff_carries`, `SubIso.exists_carries_agree_iff`,
  `isIsoGroup_setOf_carries`, `CosetF.Realizes.congr_spans`, `mem_injTuplesF`.

## Notes

* Correctness does not use the greedy property, only that the pivots are distinct and eligible
  (`step5WithF_spec`), as the proof of Proposition 2 says.
* `pivot`/`pivotCount` of the potential tree come from `greedyChoice` (`Shell/Greedy.lean`), an
  arbitrary maximizer chosen with `Classical.choose`, not the first maximizer in input order. No
  computable rule can be proved equal to it when maximizers tie, so the general correspondence with
  `finiteTree` is stated under `hk`, `hpiv` (proved without ties). The cost bounds of the potential
  tree only use the maximizing property and the stopping rule, which the Level-F chain satisfies
  (`greedyPivotsF_chain`, `le_two_mul_rankF_greedyPivotsF`); a potential tree parameterized by the
  tie-breaking rule would make `hk`, `hpiv` provable in general.
* Costs and heights are not treated here.
-/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace Matrix
open Submodule

variable {n n' : ℕ}

/-! ### The procedure -/

section Defs

/-- The rank `dim_ℚ ⟨L⟩` of a list of rational vectors: the number of independent vectors chosen
among them by `basisF`. -/
def rankF (L : List (Vec n)) : ℕ := (basisF L).length

/-- The concatenated stars `z :: N_z` of a list of pivots at threshold `s`: they span the sum
`T = Σ U_z` of the star spans (Step 5). -/
def starsOfF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 s : ℚ)
    (zs : List (Vec n)) : List (Vec n) :=
  zs.flatMap (starF G X rho2 s)

/-- The maximum of `f` over a list (`0` for the empty list). -/
def listMaxF {α : Type*} (f : α → ℕ) (Z : List α) : ℕ := ((Z.map f).max?).getD 0

/-- The first element of `Z`, in input order, at which `f` attains its maximum over `Z`. -/
def firstMaxF {α : Type*} (f : α → ℕ) (Z : List α) : Option α :=
  Z.find? fun z => decide (f z = listMaxF f Z)

/-- The objective of Eq. (15) at a pivot `z`: `dim (T + U_z)` for `T` spanned by the stars of the
pivots `zs` chosen so far. -/
def greedyGainF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 s : ℚ)
    (zs : List (Vec n)) (z : Vec n) : ℕ :=
  rankF (starsOfF G X rho2 s zs ++ starF G X rho2 s z)

/-- **The greedy chain of Eq. (15)**, with fuel, from the pivots `zs` chosen so far: stop when
`d ≤ 2 dim T`; otherwise take the first eligible pivot in input order among the maximizers of
`dim (T + U_z)` and continue with `T + U_z`. The guard `dim T < dim (T + U_z)` stops the chain if no
star enlarges `T`; under the second alternative of Lemma 7 it never fires before `d ≤ 2 dim T`
(each increment is positive), and it makes the chosen pivots distinct in every case. -/
def greedyAuxF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 s : ℚ) (d : ℕ) :
    ℕ → List (Vec n) → List (Vec n)
  | 0, zs => zs
  | fuel + 1, zs =>
    if d ≤ 2 * rankF (starsOfF G X rho2 s zs) then zs
    else
      match firstMaxF (greedyGainF G X rho2 s zs) (eligibleF G X rho2 s) with
      | none => zs
      | some z =>
        if rankF (starsOfF G X rho2 s zs) < greedyGainF G X rho2 s zs z then
          greedyAuxF G X rho2 s d fuel (zs ++ [z])
        else zs

/-- **The pivots `z = (z₁, …, z_k)` of Step 5** (Eq. (15)): the greedy chain from `T₀ = 0` at the
threshold `s = s_h(X)`, with `d = dim ⟨X⟩` and fuel `d + 1` (each step raises `dim T`, which is at
most `d`). -/
def greedyPivotsF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 : ℚ) : List (Vec n) :=
  greedyAuxF G X rho2 (thresholdF G X rho2) (rankF X) (rankF X + 1) []

/-- The ordered `k`-tuples of distinct elements of a list (the tuples `w` of Step 5). -/
def injTuplesF {α : Type*} [DecidableEq α] : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | k + 1, Z => Z.flatMap fun w => (injTuplesF k (Z.erase w)).map (w :: ·)

/-- **The level test of Step 5**: every nonempty level `a ≥ s` of `z` or of `z'` has the same
multiplicity on both sides, `|F_{z,a}| = |F'_{z',a}|`. -/
def levelTestF (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' s s' : ℚ) (z : Vec n) (z' : Vec n') :
    Bool :=
  (levelValuesF G X rho2 s z ++ levelValuesF G' X' rho2' s' z').all fun a =>
    decide ((levelF G X rho2 a z).length = (levelF G' X' rho2' a z').length)

/-- The compact coset of the pivot line `z ↦ z'`: the rank-one coset `lineCosetF z z'` when
`z ≠ 0` and the squared norms agree, the zero-space map for `z = z' = 0`, and `none` otherwise. -/
def pairCosetF (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (z : Vec n)
    (z' : Vec n') : Option (CosetF n n') :=
  if z = 0 then (if z' = 0 then some (zeroCosetF n n') else none)
  else if form G' z' z' = form G z z then some (lineCosetF z z') else none

/-- A piece of a gluing: source points, target points, and a compact coset (or `none`). -/
abbrev GluePiece (n n' : ℕ) : Type := List (Vec n) × List (Vec n') × Option (CosetF n n')

/-- Lemma 5 (`glueF`) on a list of pieces. -/
def gluePiecesF (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (ps : List (GluePiece n n')) :
    Option (CosetF n n') :=
  glueF F O H G G' ps.length (fun i => (ps.get i).1) (fun i => (ps.get i).2.1)
    (fun i => (ps.get i).2.2)

/-- The pieces of `M_{z,z'}` (Step 5): the pivot line `z ↦ z'` and, for every level `a` of `z`,
the level comparison `R_D(F_{z,a}, F'_{z',a})`. -/
def starPiecesF (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' s : ℚ) (z : Vec n) (z' : Vec n') : List (GluePiece n n') :=
  ([z], [z'], pairCosetF G G' z z') ::
    (levelValuesF G X rho2 s z).map fun a =>
      (levelF G X rho2 a z, levelF G' X' rho2' a z',
        rD S G G' (levelF G X rho2 a z) (levelF G' X' rho2' a z'))

/-- **The coset `M_{z,z'}` of Step 5** (specification (16)): `none` if the level test fails;
otherwise the level comparisons `R_D(F_{z,a}, F'_{z',a})`, one per common level, glued with the map
on the line `z ↦ z'` (Lemma 5). -/
def starCosetF (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' s s' : ℚ) (z : Vec n) (z' : Vec n') : Option (CosetF n n') :=
  if levelTestF G G' X X' rho2 rho2' s s' z z' then
    gluePiecesF F O H G G' (starPiecesF S G G' X X' rho2 rho2' s z z')
  else none

/-- The table of the cosets `M_{z,z'}`, one entry per pair of a pivot `z ∈ zs` and a target
pivot `z' ∈ Z'` (computed once per pair, as in Step 5). -/
def starTableF (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' s s' : ℚ) (zs : List (Vec n)) (Z' : List (Vec n')) :
    List ((Vec n × Vec n') × Option (CosetF n n')) :=
  (zs.flatMap fun z => Z'.map fun z' => (z, z')).map fun p =>
    (p, starCosetF F O H S G G' X X' rho2 rho2' s s' p.1 p.2)

/-- Looking up a stored coset (`none` if absent). -/
def lookupCosetF (tbl : List ((Vec n × Vec n') × Option (CosetF n n'))) (z : Vec n)
    (z' : Vec n') : Option (CosetF n n') :=
  (tbl.lookup (z, z')).getD none

/-- Colored singleton records `(c, [z₁]), (c + 1, [z₂]), …` of an ordered list of marks, each
with its own color. -/
def markRecordsF : ℕ → List (Vec n) → List (Record n)
  | _, [] => []
  | c, z :: zs => (c, [z]) :: markRecordsF (c + 1) zs

/-- The records of the point filter `Φ(·; X, X'; z, w)` (Eq. (12)): the points with one color `0`
and the marked pivots with the distinct colors `1, …, k`. -/
def pivotRecordsF (X zs : List (Vec n)) : List (Record n) :=
  singletonRecords X ++ markRecordsF 1 zs

/-- **The named gluing `G_w = G((M_{zᵢ,wᵢ})ᵢ)`** of Step 5 (Lemma 5): the stars `zᵢ :: N_{zᵢ}` and
`wᵢ :: N'_{wᵢ}` with the stored cosets `Mt zᵢ wᵢ = M_{zᵢ,wᵢ}`. -/
def tupleGlueF (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' s s' : ℚ) (Mt : Vec n → Vec n' → Option (CosetF n n'))
    (zs : List (Vec n)) (ws : List (Vec n')) : Option (CosetF n n') :=
  glueF F O H G G' zs.length (fun i => starF G X rho2 s (zs.get i))
    (fun i => starF G' X' rho2' s' (ws.getD i 0)) (fun i => Mt (zs.get i) (ws.getD i 0))

/-- **The coset `C_w` of Step 5** (Eq. (17)) for pivots `zs` and a tuple `ws` of target pivots,
with the stored cosets `Mt z w = M_{z,w}`: skip unequal sum ranks `dim U ≠ dim U'`; the named
gluing `G_w = G((M_{zᵢ,wᵢ})ᵢ)` (Lemma 5); the lattice call `L_w = L(π_{U⊥} J, π_{U'⊥} J')` on the
bases `projBasis` of the projections of `J = ℤX`, `J' = ℤX'`; the point filter
`Φ(G_w ⊕ L_w; X, X'; z, w)` (Corollary 1, records `pivotRecordsF`); and rebasing to the basis
`spanBasis H X` of `ℤX`. Any `none` gives `none`. -/
def tupleCosetF (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (L : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' s s' : ℚ) (Mt : Vec n → Vec n' → Option (CosetF n n'))
    (zs : List (Vec n)) (ws : List (Vec n')) : Option (CosetF n n') :=
  if rankF (starsOfF G X rho2 s zs) ≠ rankF (starsOfF G' X' rho2' s' ws) then none
  else
    (tupleGlueF F O H G G' X X' rho2 rho2' s s' Mt zs ws).bind fun Gw =>
      (L (projBasis H G (spanBasis H X) (starsOfF G X rho2 s zs))
          (projBasis H G' (spanBasis H X') (starsOfF G' X' rho2' s' ws))).bind fun Lw =>
        (F.run G G' (Gw.prod Lw) (pivotRecordsF X zs) (pivotRecordsF X' ws)).bind fun p =>
          ((Gw.prod Lw).withRep p.1 p.2).rebaseList (spanBasis H X)

/-- The cosets `M_{zᵢ,z'}` of Step 5 for pivots `zs` and the target pivots `z' ∈ Z'`, computed
once per pair (`starTableF`) and looked up. -/
def step5MF (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' : ℚ) (zs : List (Vec n)) :
    Vec n → Vec n' → Option (CosetF n n') :=
  lookupCosetF (starTableF F O H S G G' X X' rho2 rho2' (thresholdF G X rho2)
    (thresholdF G' X' rho2') zs (eligibleF G' X' rho2' (thresholdF G' X' rho2')))

/-- **Step 5 with given pivots `zs`**: the cosets `M_{zᵢ,z'}` for all `i` and all target pivots
`z' ∈ Z'` (Eq. (16), stored in a table, `step5MF`); the cosets `C_w` of all ordered tuples `w` of
distinct target pivots (Eq. (17)); and their union in compact form by merging (Lemma 17). -/
def step5WithF (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (L : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' : ℚ) (zs : List (Vec n)) : Option (CosetF n n') :=
  CosetF.merge O ((injTuplesF zs.length (eligibleF G' X' rho2' (thresholdF G' X' rho2'))).filterMap
    (tupleCosetF F O H L G G' X X' rho2 rho2' (thresholdF G X rho2) (thresholdF G' X' rho2')
      (step5MF F O H S G G' X X' rho2 rho2' zs) zs))

/-- **Step 5 of `Shell_D(X, X')`** (§3.3, Proposition 2): `step5WithF` at the greedy pivots
`z = greedyPivotsF G X rho2` of Eq. (15), at the threshold `s = s_h(X)`. The finite solver `S`
(used by `R_D` on the levels) and the lattice solver `L` are arguments. -/
def step5F (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (L : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' : ℚ) : Option (CosetF n n') :=
  step5WithF F O H S L G G' X X' rho2 rho2' (greedyPivotsF G X rho2)

/-- **The level comparisons executed by Step 5** (pivots `zs`): the triples `(i, z', a)` of a
pivot index, a target pivot and a level `a` of `zᵢ` at which `R_D(F_{zᵢ,a}, F'_{z',a})` calls the
finite solver (the level test of `(zᵢ, z')` passes and the squared center norms agree), in the
order of the calls. -/
def step5LevelTriplesF (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ) (zs : List (Vec n)) :
    List (ℕ × Vec n' × ℚ) :=
  (List.range zs.length).flatMap fun i =>
    (eligibleF G' X' rho2' (thresholdF G' X' rho2')).flatMap fun z' =>
      if levelTestF G G' X X' rho2 rho2' (thresholdF G X rho2) (thresholdF G' X' rho2')
          (zs.getD i 0) z' then
        (levelValuesF G X rho2 (thresholdF G X rho2) (zs.getD i 0)).filterMap fun a =>
          if form G (centerF G (levelF G X rho2 a (zs.getD i 0)))
              (centerF G (levelF G X rho2 a (zs.getD i 0))) =
            form G' (centerF G' (levelF G' X' rho2' a z')) (centerF G' (levelF G' X' rho2' a z'))
          then some (i, z', a) else none
      else []

/-- The arguments of the finite solver at an executed level comparison `(i, z', a)`: the centered
levels `F_{zᵢ,a} − o` and `F'_{z',a} − o'`. -/
def step5SolverArgsF (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ) (zs : List (Vec n))
    (q : ℕ × Vec n' × ℚ) : List (Vec n) × List (Vec n') :=
  (centeredF G (levelF G X rho2 q.2.2 (zs.getD q.1 0)),
    centeredF G' (levelF G' X' rho2' q.2.2 q.2.1))

/-- **The star lattice calls executed by Step 5** (pivots `zs`): the tuples `w` (in order) with
equal sum ranks and a nonempty named gluing `G_w`, at which `L_w = L(π_{U⊥} J, π_{U'⊥} J')` is
called. -/
def step5TuplesF (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' : ℚ) (zs : List (Vec n)) : List (List (Vec n')) :=
  (injTuplesF zs.length (eligibleF G' X' rho2' (thresholdF G' X' rho2'))).filter fun ws =>
    decide (rankF (starsOfF G X rho2 (thresholdF G X rho2) zs) =
        rankF (starsOfF G' X' rho2' (thresholdF G' X' rho2') ws)) &&
      (tupleGlueF F O H G G' X X' rho2 rho2' (thresholdF G X rho2) (thresholdF G' X' rho2')
        (step5MF F O H S G G' X X' rho2 rho2' zs) zs ws).isSome

/-- The arguments `(π_{U⊥} J, π_{U'⊥} J')` (as `projBasis` bases) of the lattice solver at an
executed tuple `w` (pivots `zs`). -/
def step5LatticeArgsF (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n)) (X' : List (Vec n')) (rho2 rho2' : ℚ)
    (zs : List (Vec n)) (ws : List (Vec n')) : List (Vec n) × List (Vec n') :=
  (projBasis H G (spanBasis H X) (starsOfF G X rho2 (thresholdF G X rho2) zs),
    projBasis H G' (spanBasis H X') (starsOfF G' X' rho2' (thresholdF G' X' rho2') ws))

end Defs

/-! ### Combinatorics of the procedure -/

section Combinatorics

/-- Membership in the `k`-tuples of distinct elements. -/
theorem mem_injTuplesF {α : Type*} [DecidableEq α] :
    ∀ {k : ℕ} {Z : List α}, Z.Nodup → ∀ {t : List α},
      t ∈ injTuplesF k Z ↔ t.length = k ∧ t.Nodup ∧ ∀ x ∈ t, x ∈ Z
  | 0, Z, _, t => by
    simp only [injTuplesF, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨rfl, List.nodup_nil, fun x hx => absurd hx List.not_mem_nil⟩
    · exact fun h => h.1
  | k + 1, Z, hZ, t => by
    simp only [injTuplesF, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨w, hw, t', ht', rfl⟩
      obtain ⟨hl, hnd, hsub⟩ := (mem_injTuplesF (hZ.erase w)).1 ht'
      refine ⟨by rw [List.length_cons, hl], List.nodup_cons.2 ⟨fun hwt => ?_, hnd⟩, ?_⟩
      · exact (hZ.not_mem_erase) (hsub w hwt)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hw
        · exact List.mem_of_mem_erase (hsub x hx)
    · rintro ⟨hl, hnd, hsub⟩
      obtain ⟨w, t', rfl⟩ : ∃ w t', t = w :: t' := by
        cases t with
        | nil => exact absurd hl (by simp)
        | cons w t' => exact ⟨w, t', rfl⟩
      obtain ⟨hwt, hnd'⟩ := List.nodup_cons.1 hnd
      refine ⟨w, hsub w List.mem_cons_self, t', (mem_injTuplesF (hZ.erase w)).2
        ⟨by simpa using hl, hnd', fun x hx => ?_⟩, rfl⟩
      rw [hZ.mem_erase_iff]
      exact ⟨fun h => hwt (h ▸ hx), hsub x (List.mem_cons_of_mem w hx)⟩

/-- The `k`-tuples of distinct elements of a duplicate-free list are listed once each. -/
theorem nodup_injTuplesF {α : Type*} [DecidableEq α] :
    ∀ {k : ℕ} {Z : List α}, Z.Nodup → (injTuplesF k Z).Nodup
  | 0, _, _ => List.nodup_singleton _
  | k + 1, Z, hZ => by
    rw [injTuplesF, List.nodup_flatMap]
    refine ⟨fun w _ => (nodup_injTuplesF (hZ.erase w)).map fun a b h => List.cons_injective h, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.1 hZ)
    intro w w' _ _ hww' t ht ht'
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ht
    obtain ⟨a', -, he⟩ := List.mem_map.1 ht'
    exact hww' (List.cons.inj he).1.symm

/-- Membership in the colored mark records. -/
theorem mem_markRecordsF :
    ∀ {c : ℕ} {zs : List (Vec n)} {r : Record n},
      r ∈ markRecordsF c zs ↔ ∃ i, ∃ h : i < zs.length, r = (c + i, [zs[i]])
  | c, [], r => by simp [markRecordsF]
  | c, z :: zs, r => by
    rw [markRecordsF, List.mem_cons, mem_markRecordsF]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨i + 1, by simp [hi], by simp [Nat.add_assoc, Nat.add_comm 1 i]⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl (by simp)
      | succ i =>
        refine Or.inr ⟨i, by simpa using hi, ?_⟩
        simp [Nat.add_assoc, Nat.add_comm 1 i]

/-- Two lists of mark records with the same first color agree as sets exactly when the marks
agree as lists. -/
theorem toFinset_markRecordsF_eq_iff {c : ℕ} {A B : List (Vec n)} :
    (markRecordsF c A).toFinset = (markRecordsF c B).toFinset ↔ A = B := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have key : ∀ {A B : List (Vec n)}, (markRecordsF c A).toFinset = (markRecordsF c B).toFinset →
      ∀ i (hi : i < A.length), ∃ hj : i < B.length, A[i] = B[i] := by
    intro A B h i hi
    have hmem : ((c + i, [A[i]]) : Record n) ∈ markRecordsF c B := by
      rw [← List.mem_toFinset, ← h, List.mem_toFinset]
      exact mem_markRecordsF.2 ⟨i, hi, rfl⟩
    obtain ⟨j, hj, he⟩ := mem_markRecordsF.1 hmem
    have hij : i = j := by
      have := congrArg Prod.fst he
      simp only at this
      omega
    subst hij
    refine ⟨hj, ?_⟩
    have := congrArg Prod.snd he
    simpa using this
  have hAB := key h
  have hBA := key h.symm
  have hlen : A.length = B.length := by
    apply le_antisymm
    · by_contra hlt
      obtain ⟨hj, -⟩ := hAB B.length (by omega)
      exact lt_irrefl _ hj
    · by_contra hlt
      obtain ⟨hj, -⟩ := hBA A.length (by omega)
      exact lt_irrefl _ hj
  exact List.ext_getElem hlen fun i h₁ _ => (hAB i h₁).2

/-- `mapRecordsF` on an appended record list. -/
theorem mapRecordsF_append {d : ℕ} (src : Fin d → Vec n) (m : Fin d → Vec n') :
    ∀ (A B : List (Record n)), mapRecordsF src m (A ++ B) =
      (mapRecordsF src m A).bind fun A' => (mapRecordsF src m B).map fun B' => A' ++ B'
  | [], B => by
    simp only [List.nil_append, mapRecordsF, Option.bind_some, List.nil_append, Option.map_id']
  | r :: A, B => by
    simp only [List.cons_append, mapRecordsF]
    rw [mapRecordsF_append src m A B]
    cases r.2.mapM (linApplyF src m) <;> cases mapRecordsF src m A <;>
      cases mapRecordsF src m B <;> rfl

/-- `mapRecordsF` on mark records maps each mark by `linApplyF`. -/
theorem mapRecordsF_markRecordsF {d : ℕ} (src : Fin d → Vec n) (m : Fin d → Vec n')
    (f : Vec n → Vec n') :
    ∀ {c : ℕ} {zs : List (Vec n)}, (∀ x ∈ zs, linApplyF src m x = some (f x)) →
      mapRecordsF src m (markRecordsF c zs) = some (markRecordsF c (zs.map f))
  | c, [], _ => rfl
  | c, z :: zs, h => by
    have hz := h z List.mem_cons_self
    have hzs := mapRecordsF_markRecordsF src m f (c := c + 1) fun y hy =>
      h y (List.mem_cons_of_mem z hy)
    simp only [markRecordsF, List.map_cons, mapRecordsF, List.mapM_cons, List.mapM_nil, hz, hzs]
    rfl

/-- Records of color `0` and records of positive colors: a union of the two kinds determines each
kind. -/
theorem toFinset_append_eq_iff_of_colors {A₁ B₁ A₂ B₂ : List (Record n')}
    (hA₁ : ∀ r ∈ A₁, r.1 = 0) (hA₂ : ∀ r ∈ A₂, r.1 = 0) (hB₁ : ∀ r ∈ B₁, r.1 ≠ 0)
    (hB₂ : ∀ r ∈ B₂, r.1 ≠ 0) :
    (A₁ ++ B₁).toFinset = (A₂ ++ B₂).toFinset ↔ A₁.toFinset = A₂.toFinset ∧
      B₁.toFinset = B₂.toFinset := by
  constructor
  · intro h
    have hmem : ∀ r, r ∈ A₁ ∨ r ∈ B₁ ↔ r ∈ A₂ ∨ r ∈ B₂ := by
      intro r
      have := congrArg (r ∈ ·) h
      simpa [List.mem_append] using this
    refine ⟨Finset.ext fun r => ?_, Finset.ext fun r => ?_⟩
    · simp only [List.mem_toFinset]
      constructor
      · intro hr
        rcases (hmem r).1 (Or.inl hr) with h2 | h2
        · exact h2
        · exact absurd (hA₁ r hr) (hB₂ r h2)
      · intro hr
        rcases (hmem r).2 (Or.inl hr) with h2 | h2
        · exact h2
        · exact absurd (hA₂ r hr) (hB₁ r h2)
    · simp only [List.mem_toFinset]
      constructor
      · intro hr
        rcases (hmem r).1 (Or.inr hr) with h2 | h2
        · exact absurd (hA₂ r h2) (hB₁ r hr)
        · exact h2
      · intro hr
        rcases (hmem r).2 (Or.inr hr) with h2 | h2
        · exact absurd (hA₁ r h2) (hB₂ r hr)
        · exact h2
  · rintro ⟨h1, h2⟩
    rw [List.toFinset_append, List.toFinset_append, h1, h2]

/-- The mark records have positive colors (from the first color `c ≥ 1`). -/
theorem markRecordsF_color_ne_zero {c : ℕ} (hc : 0 < c) {zs : List (Vec n)} :
    ∀ r ∈ markRecordsF c zs, r.1 ≠ 0 := by
  intro r hr
  obtain ⟨i, -, rfl⟩ := mem_markRecordsF.1 hr
  simp only
  omega

/-- The singleton records have color `0`. -/
theorem singletonRecords_color {L : List (Vec n)} : ∀ r ∈ singletonRecords L, r.1 = 0 := by
  intro r hr
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr
  rfl

/-- Lookup in a table whose values are a function of the keys. -/
theorem lookup_map_pair {α β : Type*} [DecidableEq α] (f : α → β) :
    ∀ {keys : List α} {a : α}, a ∈ keys → (keys.map fun p => (p, f p)).lookup a = some (f a)
  | [], _, h => absurd h List.not_mem_nil
  | k :: keys, a, h => by
    rw [List.map_cons, List.lookup_cons]
    by_cases hak : a = k
    · subst hak
      simp
    · have ha : a ∈ keys := (List.mem_cons.1 h).resolve_left hak
      have hne : (a == k) = false := by simpa using hak
      rw [hne]
      exact lookup_map_pair f ha

/-- **The table of the cosets `M_{z,z'}`**: looking up a pair of a pivot `z ∈ zs` and a target
pivot `z' ∈ Z'` gives `starCosetF … z z'`. -/
theorem lookupCosetF_starTableF (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' s s' : ℚ) {zs : List (Vec n)} {Z' : List (Vec n')}
    {z : Vec n} {z' : Vec n'} (hz : z ∈ zs) (hz' : z' ∈ Z') :
    lookupCosetF (starTableF F O H S G G' X X' rho2 rho2' s s' zs Z') z z' =
      starCosetF F O H S G G' X X' rho2 rho2' s s' z z' := by
  rw [lookupCosetF, starTableF,
    lookup_map_pair (fun p : Vec n × Vec n' => starCosetF F O H S G G' X X' rho2 rho2' s s' p.1 p.2)
      (List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨z', hz', rfl⟩⟩)]
  rfl

end Combinatorics


/-! ### Level-F set identities for the levels of a pivot -/

section LevelSets

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Vec n)}
  {X' : List (Vec n')} {rho2 rho2' s s' : ℚ}

/-- The neighbors of `z` at threshold `s` are the union of its levels `a ≥ s`. -/
theorem setOf_mem_neighborsF (z : Vec n) :
    {x | x ∈ neighborsF G X rho2 s z} =
      ⋃ a ∈ levelValuesF G X rho2 s z, {x | x ∈ levelF G X rho2 a z} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_neighborsF, mem_levelF, mem_levelValuesF]
  constructor
  · rintro ⟨hx, hxz, hs⟩
    refine ⟨corrF G rho2 z x, ⟨hs, List.ne_nil_of_mem (mem_levelF.2 ⟨hx, hxz, rfl⟩)⟩, hx, hxz, rfl⟩
  · rintro ⟨a, ⟨hs, -⟩, hx, hxz, rfl⟩
    exact ⟨hx, hxz, hs⟩

/-- The star `z :: N_z` as a set: `{z}` and the levels `a ≥ s` of `z`. -/
theorem setOf_mem_starF (z : Vec n) :
    {x | x ∈ starF G X rho2 s z} =
      {z} ∪ ⋃ a ∈ levelValuesF G X rho2 s z, {x | x ∈ levelF G X rho2 a z} := by
  rw [← setOf_mem_neighborsF]
  ext x
  simp [starF]

/-- The level test gives equal multiplicities on every listed level. -/
theorem length_levelF_eq_of_levelTestF {z : Vec n} {z' : Vec n'}
    (h : levelTestF G G' X X' rho2 rho2' s s' z z' = true) {a : ℚ}
    (ha : a ∈ levelValuesF G X rho2 s z ∨ a ∈ levelValuesF G' X' rho2' s' z') :
    (levelF G X rho2 a z).length = (levelF G' X' rho2' a z').length := by
  unfold levelTestF at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h a (List.mem_append.2 ha))

/-- **The target neighbors through the source levels**: if the level test passes and `s = s'`,
the neighbors of `z'` are the union of the levels `F'_{z',a}` over the levels `a` of `z`. -/
theorem setOf_mem_neighborsF_of_levelTestF {z : Vec n} {z' : Vec n'}
    (h : levelTestF G G' X X' rho2 rho2' s s' z z' = true) (hss : s = s') :
    {x | x ∈ neighborsF G' X' rho2' s' z'} =
      ⋃ a ∈ levelValuesF G X rho2 s z, {x | x ∈ levelF G' X' rho2' a z'} := by
  subst hss
  rw [setOf_mem_neighborsF]
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, hx⟩
    refine ⟨a, ?_, hx⟩
    have hlen := length_levelF_eq_of_levelTestF h (Or.inr ha)
    obtain ⟨hsa, hne⟩ := mem_levelValuesF.1 ha
    refine mem_levelValuesF.2 ⟨hsa, fun h0 => hne ?_⟩
    rw [h0, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero hlen.symm
  · rintro ⟨a, ha, hx⟩
    refine ⟨a, mem_levelValuesF.2 ⟨(mem_levelValuesF.1 ha).1, List.ne_nil_of_mem hx⟩, hx⟩

/-- The target star through the source levels (level test passed, `s = s'`). -/
theorem setOf_mem_starF_of_levelTestF {z : Vec n} {z' : Vec n'}
    (h : levelTestF G G' X X' rho2 rho2' s s' z z' = true) (hss : s = s') :
    {x | x ∈ starF G' X' rho2' s' z'} =
      {z'} ∪ ⋃ a ∈ levelValuesF G X rho2 s z, {x | x ∈ levelF G' X' rho2' a z'} := by
  rw [← setOf_mem_neighborsF_of_levelTestF h hss]
  ext x
  simp [starF]

end LevelSets

/-! ### Realization basics -/

section RealizeBasics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The realized points of a list, as a set. -/
theorem coe_toFinset_map_realize [DecidableEq E] (b : Fin n → E) (L : List (Vec n)) :
    ((L.map (realize b)).toFinset : Set E) = realize b '' {x | x ∈ L} := by
  ext y
  simp

/-- The realization of a rational combination lies in the real span of the realized vectors. -/
theorem realize_mem_span_of_mem_span_rat (b : Fin n → E) {S : Set (Vec n)} {x : Vec n}
    (hx : x ∈ span ℚ S) : realize b x ∈ span ℝ (realize b '' S) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact subset_span ⟨y, hy, rfl⟩
  | zero => rw [realize_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [realize_add]; exact add_mem hy hz
  | smul q y _ hy => rw [realize_smul]; exact Submodule.smul_mem _ _ hy

/-- Sets of coordinate vectors with the same rational span realize to sets with the same real
span. -/
theorem span_realize_eq_of_span_rat_eq (b : Fin n → E) {S T : Set (Vec n)}
    (h : span ℚ S = span ℚ T) : span ℝ (realize b '' S) = span ℝ (realize b '' T) := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact realize_mem_span_of_mem_span_rat b (h ▸ subset_span hx)
  · rw [span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact realize_mem_span_of_mem_span_rat b (h.symm ▸ subset_span hx)

/-- **Rank, realized.** `rankF L` is the real dimension of the span of the realized vectors (for
an independent realization). -/
theorem rankF_eq_finrank {b : Fin n → E} (hbli : LinearIndependent ℝ b) (L : List (Vec n)) :
    rankF L = Module.finrank ℝ (span ℝ (realize b '' {x | x ∈ L})) := by
  have h1 : span ℝ (Set.range (realize b ∘ (basisF L).get)) =
      span ℝ (realize b '' {x | x ∈ L}) := by
    rw [Set.range_comp]
    exact span_realize_eq_of_span_rat_eq b (span_basisF L)
  rw [← h1, finrank_span_eq_card (linearIndependent_realize hbli (linearIndependent_basisF L)),
    Fintype.card_fin]
  rfl

/-- `rankF L = dim_ℚ ⟨L⟩`. -/
theorem rankF_eq_finrank_rat (L : List (Vec n)) :
    rankF L = Module.finrank ℚ (span ℚ {x | x ∈ L}) := by
  rw [rankF, ← Fintype.card_fin (basisF L).length,
    ← finrank_span_eq_card (linearIndependent_basisF L), span_basisF]

/-- `rankF` is monotone along inclusions of the listed vectors. -/
theorem rankF_le_of_subset {L M : List (Vec n)} (h : ∀ x ∈ L, x ∈ M) : rankF L ≤ rankF M := by
  rw [rankF_eq_finrank_rat, rankF_eq_finrank_rat]
  exact Submodule.finrank_mono (span_mono fun x hx => h x hx)

/-- Appending vectors of the rational span does not change `rankF`. -/
theorem rankF_append_of_mem_span {L M : List (Vec n)} (h : ∀ x ∈ M, x ∈ span ℚ {y | y ∈ L}) :
    rankF (L ++ M) = rankF L := by
  rw [rankF_eq_finrank_rat, rankF_eq_finrank_rat]
  have e : span ℚ {x | x ∈ L ++ M} = span ℚ {x | x ∈ L} := by
    apply le_antisymm
    · rw [span_le]
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact subset_span hx
      · exact h x hx
    · exact span_mono fun x hx => List.mem_append_left _ hx
  rw [e]

end RealizeBasics

/-! ### Isometries carrying sets -/

section CarriesLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Agreeing with a piece map.** An isometry `f` carries `S` onto `S'` exactly when it agrees on
`⟨S⟩` with an isometry `⟨S⟩ → ⟨S'⟩` carrying `S` onto `S'`. -/
theorem _root_.SingleExponentialLIP.SubIso.exists_carries_agree_iff {V V' : Submodule ℝ E}
    (f : SubIso V V') {S S' : Set E}
    (hSV : span ℝ S ≤ V) :
    (∃ t : SubIso (span ℝ S) (span ℝ S'), t.Carries S S' ∧ ∀ x ∈ span ℝ S, f x = t x) ↔
      f.Carries S S' := by
  constructor
  · rintro ⟨t, ht, hft⟩
    show f '' S = S'
    rw [Set.image_congr fun x hx => hft x (subset_span hx)]
    exact ht
  · intro hf
    have hmap : (span ℝ S).map f.toLinearMap = span ℝ S' := by
      rw [Submodule.map_span]
      exact congrArg (span ℝ) hf
    refine ⟨f.restrict hSV hmap, ?_, fun x hx => (f.restrict_apply_of_mem hSV hmap hx).symm⟩
    show (f.restrict hSV hmap) '' S = S'
    rw [Set.image_congr fun x hx => f.restrict_apply_of_mem hSV hmap (subset_span hx)]
    exact hf

/-- The isometries of `V` carrying a set `S ⊆ V` onto itself form a group of isometries. -/
theorem isIsoGroup_setOf_carries {V : Submodule ℝ E} {S : Set E} (hS : S ⊆ V) :
    IsIsoGroup {w : SubIso V V | w.Carries S S} where
  refl_mem := by
    show (SubIso.refl V) '' S = S
    rw [Set.image_congr fun x hx => SubIso.refl_apply_of_mem (hS hx), Set.image_id']
  trans_mem := by
    intro f g hf hg
    show (f.trans g) '' S = S
    have e : ⇑(f.trans g) = ⇑g ∘ ⇑f := rfl
    rw [e, Set.image_comp]
    show g '' (f '' S) = S
    rw [show f '' S = S from hf]
    exact hg
  symm_mem := by
    intro f hf
    show f.symm '' S = S
    conv_lhs => rw [← show f '' S = S from hf]
    rw [Set.image_image, Set.image_congr fun x hx => f.symm_apply_apply (hS hx), Set.image_id']

/-- **The transporter is a coset.** For `u₀` carrying `S ⊆ V` onto `S'`, the isometries
`V → V'` carrying `S` onto `S'` are the coset `u₀ ∘ Aut(S)`. -/
theorem setOf_carries_eq_isoCoset {V V' : Submodule ℝ E} {S S' : Set E} (hS : S ⊆ V)
    {u₀ : SubIso V V'} (hu₀ : u₀.Carries S S') :
    {u : SubIso V V' | u.Carries S S'} = isoCoset u₀ {w : SubIso V V | w.Carries S S} := by
  have hS' : S' ⊆ V' := by
    rw [← show u₀ '' S = S' from hu₀]
    rintro _ ⟨x, hx, rfl⟩
    exact u₀.map_mem (hS hx)
  ext u
  constructor
  · intro hu
    refine ⟨u.trans u₀.symm, ?_, SubIso.ext fun x hx => ?_⟩
    · show (u.trans u₀.symm) '' S = S
      have e : ⇑(u.trans u₀.symm) = ⇑u₀.symm ∘ ⇑u := rfl
      rw [e, Set.image_comp, show u '' S = S' from hu, ← show u₀ '' S = S' from hu₀,
        Set.image_image, Set.image_congr fun x hx => u₀.symm_apply_apply (hS hx), Set.image_id']
    · rw [SubIso.trans_apply, SubIso.trans_apply, u₀.apply_symm_apply (u.map_mem hx)]
  · rintro ⟨w, hw, rfl⟩
    show (w.trans u₀) '' S = S'
    have e : ⇑(w.trans u₀) = ⇑u₀ ∘ ⇑w := rfl
    rw [e, Set.image_comp, show w '' S = S from hw]
    exact hu₀

end CarriesLemmas

/-! ### Transport of realized sets along equal spans -/

section Transport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : Fin n → E}
  {b' : Fin n' → E}

/-- A coset realizing `T` on `V → V'` realizes, on equal spans `W = V`, `W' = V'`, every set
whose members are those of `T` after transport. -/
theorem CosetF.Realizes.congr_spans {C : CosetF n n'} {V V' W W' : Submodule ℝ E}
    {T : Set (SubIso V V')} {T₂ : Set (SubIso W W')} (h : C.Realizes b b' V V' T) (hW : W = V)
    (hW' : W' = V') (hT : ∀ u : SubIso W W', u ∈ T₂ ↔ u.congr hW hW' ∈ T) :
    C.Realizes b b' W W' T₂ := by
  subst hW hW'
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, fun u => (hT u).trans (h3 _)⟩

end Transport

/-! ### Specifications -/

section Specs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]

/-- **Specification (16)**: the isometries `u : V → V'` (of `U_z = ⟨{z} ∪ N_z⟩` onto
`U'_{z'}`) with `u z = z'` and `u N_z = N'_{z'}`. -/
def starIsoSet {V V' : Submodule ℝ E} (X X' : Finset E) (ρ : ℝ) (z z' : E) : Set (SubIso V V') :=
  {u | u z = z' ∧ u.Carries (neighbors X ρ (threshold X ρ) z : Set E)
    (neighbors X' ρ (threshold X' ρ) z' : Set E)}

/-- The finite solver `S` is correct at the pair `(F, F')` whenever `R_D(F, F')` calls it (equal
sizes and equal squared center norms): it computes the transporter of the centered
configurations (`ComputesTransporter`). This is the hypothesis of `computesTransporter_rD`. -/
def SolverSpecAt (b : Fin n → E) (b' : Fin n' → E) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (F : List (Vec n)) (F' : List (Vec n')) : Prop :=
  F.length = F'.length →
    form G (centerF G F) (centerF G F) = form G' (centerF G' F') (centerF G' F') →
      ComputesTransporter b b' G G' ((centeredF G F).map (realize b)).toFinset
        ((centeredF G' F').map (realize b')).toFinset (S (centeredF G F) (centeredF G' F'))

end Specs

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The pivot line.** `pairCosetF G G' z z'` computes `Iso({z}, {z'})`, the map `z ↦ z'` on the
line. -/
theorem computesTransporter_pairCosetF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli' : LinearIndependent ℝ b') (z : Vec n)
    (z' : Vec n') :
    ComputesTransporter b b' G G' ([z].map (realize b)).toFinset ([z'].map (realize b')).toFinset
      (pairCosetF G G' z z') := by
  have e1 : ([z].map (realize b)).toFinset = {realize b z} := by simp
  have e2 : ([z'].map (realize b')).toFinset = {realize b' z'} := by simp
  rw [e1, e2]
  have hmem : ∀ u : SubIso (span ℝ (({realize b z} : Finset E) : Set E))
      (span ℝ (({realize b' z'} : Finset E) : Set E)),
      u ∈ pointTransporter {realize b z} {realize b' z'} ↔ u (realize b z) = realize b' z' := by
    intro u
    show u '' ((({realize b z} : Finset E)) : Set E) = (({realize b' z'} : Finset E) : Set E) ↔ _
    constructor
    · intro h
      have hm : u (realize b z) ∈ u '' ((({realize b z} : Finset E)) : Set E) :=
        Set.mem_image_of_mem _ (by simp)
      rw [h] at hm
      simpa using hm
    · intro h
      ext y
      simp only [Set.mem_image, Finset.coe_singleton, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl, rfl⟩
        exact h
      · rintro rfl
        exact ⟨_, rfl, h⟩
  unfold pairCosetF
  by_cases hz : z = 0
  · rw [ite_eq_left hz]
    by_cases hz' : z' = 0
    · rw [ite_eq_left hz']
      refine computesTransporter_some hb hb' valid_zeroCosetF
        (realizes_zeroCosetF (fun x hx => ?_) (fun x hx => ?_) (by simp))
      · rw [Finset.mem_singleton.1 hx, hz, realize_zero]
      · rw [Finset.mem_singleton.1 hx, hz', realize_zero]
    · rw [ite_eq_right hz']
      refine computesTransporter_none (Set.eq_empty_iff_forall_notMem.2 fun u hu => hz' ?_)
      rw [hmem] at hu
      have hzr : realize b z = 0 := by rw [hz, realize_zero]
      have h1 : u (realize b z) = 0 := (congrArg (⇑u) hzr).trans u.map_zero
      exact realize_injective hbli' ((hu.symm.trans h1).trans (realize_zero b').symm)
  · rw [ite_eq_right hz]
    by_cases hf : form G' z' z' = form G z z
    · rw [ite_eq_left hf]
      have hline : (lineCosetF z z').group = ⊥ := by
        show Subgroup.closure {x | x ∈ ([] : List (GL (Fin 1) ℤ))} = ⊥
        rw [show {x | x ∈ ([] : List (GL (Fin 1) ℤ))} = ∅ from
          Set.eq_empty_of_forall_notMem fun x hx => List.not_mem_nil hx, Subgroup.closure_empty]
      refine computesTransporter_some hb hb' (valid_lineCosetF hz hf) ⟨?_, ?_, fun u => ?_⟩
      · show span ℝ ((({realize b z} : Finset E)) : Set E) =
          span ℝ (Set.range fun _ : Fin 1 => realize b z)
        rw [Finset.coe_singleton, Set.range_const]
      · show span ℝ ((({realize b' z'} : Finset E)) : Set E) =
          span ℝ (Set.range fun _ : Fin 1 => realize b' z')
        rw [Finset.coe_singleton, Set.range_const]
      · rw [hmem]
        constructor
        · intro h
          exact ⟨1, one_mem _, fun i => by rw [CosetF.image_one]; exact h⟩
        · rintro ⟨g, hg, h⟩
          have hg' : g ∈ (lineCosetF z z').group := hg
          rw [hline, Subgroup.mem_bot] at hg'
          subst hg'
          have h0 := h 0
          rw [CosetF.image_one] at h0
          exact h0
    · rw [ite_eq_right hf]
      refine computesTransporter_none (Set.eq_empty_iff_forall_notMem.2 fun u hu => hf ?_)
      rw [hmem] at hu
      have hn : ‖realize b' z'‖ = ‖realize b z‖ := by
        rw [← hu]
        exact u.norm_map (subset_span (by simp))
      have h2 : ‖realize b' z'‖ ^ 2 = ‖realize b z‖ ^ 2 := by rw [hn]
      rw [norm_sq_realize_eq_form hb', norm_sq_realize_eq_form hb] at h2
      exact_mod_cast h2

/-- A union over a list `q :: l.map f`. -/
theorem biUnion_cons_map {α β γ : Type*} (q : α) (l : List β) (f : β → α) (g : α → Set γ) :
    (⋃ p ∈ q :: l.map f, g p) = g q ∪ ⋃ a ∈ l, g (f a) := by
  ext y
  simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons, List.mem_map, exists_prop]
  constructor
  · rintro ⟨p, rfl | ⟨a, ha, rfl⟩, hy⟩
    · exact Or.inl hy
    · exact Or.inr ⟨a, ha, hy⟩
  · rintro (hy | ⟨a, ha, hy⟩)
    · exact ⟨q, Or.inl rfl, hy⟩
    · exact ⟨f a, Or.inr ⟨a, ha, rfl⟩, hy⟩

/-- A union over a list, as a union over its positions. -/
theorem biUnion_list_eq_iUnion_get {α γ : Type*} (ps : List α) (g : α → Set γ) :
    (⋃ p ∈ ps, g p) = ⋃ i : Fin ps.length, g (ps.get i) := by
  ext y
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, hp, hy⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    exact ⟨i, hy⟩
  · rintro ⟨i, hy⟩
    exact ⟨ps.get i, List.get_mem ps i, hy⟩

/-- **Lemma 5 on a list of pieces.** If every piece `(P, P', C)` has a correct coset `C` for
`Iso(P, P')` (`ComputesTransporter`), then `gluePiecesF` realizes (as an optional coset) the set of
isometries `Σ ⟨P⟩ → Σ ⟨P'⟩` that carry every `P` onto its `P'`. -/
theorem gluePiecesF_spec (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') (ps : List (GluePiece n n'))
    (hps : ∀ p ∈ ps, ComputesTransporter b b' G G' (p.1.map (realize b)).toFinset
      (p.2.1.map (realize b')).toFinset p.2.2) :
    OptRealizes b b' G G' (gluePiecesF F O H G G' ps)
      (span ℝ (⋃ p ∈ ps, realize b '' {x | x ∈ p.1}))
      (span ℝ (⋃ p ∈ ps, realize b' '' {x | x ∈ p.2.1}))
      {f | ∀ p ∈ ps, f.Carries (realize b '' {x | x ∈ p.1}) (realize b' '' {x | x ∈ p.2.1})} := by
  have hC : ∀ i : Fin ps.length, OptRealizes b b' G G' (ps.get i).2.2
      (span ℝ (realize b '' {x | x ∈ (ps.get i).1}))
      (span ℝ (realize b' '' {x | x ∈ (ps.get i).2.1}))
      {t | t.Carries (realize b '' {x | x ∈ (ps.get i).1})
        (realize b' '' {x | x ∈ (ps.get i).2.1})} := by
    intro i
    have h := hps (ps.get i) (List.get_mem ps i)
    have hW : span ℝ (realize b '' {x | x ∈ (ps.get i).1}) =
        span ℝ ((((ps.get i).1.map (realize b)).toFinset : Finset E) : Set E) := by
      rw [coe_toFinset_map_realize]
    have hW' : span ℝ (realize b' '' {x | x ∈ (ps.get i).2.1}) =
        span ℝ ((((ps.get i).2.1.map (realize b')).toFinset : Finset E) : Set E) := by
      rw [coe_toFinset_map_realize]
    have hT : ∀ t : SubIso (span ℝ (realize b '' {x | x ∈ (ps.get i).1}))
        (span ℝ (realize b' '' {x | x ∈ (ps.get i).2.1})),
        t ∈ {t : SubIso (span ℝ (realize b '' {x | x ∈ (ps.get i).1}))
          (span ℝ (realize b' '' {x | x ∈ (ps.get i).2.1})) |
          t.Carries (realize b '' {x | x ∈ (ps.get i).1})
            (realize b' '' {x | x ∈ (ps.get i).2.1})} ↔
        t.congr hW hW' ∈ pointTransporter ((ps.get i).1.map (realize b)).toFinset
          ((ps.get i).2.1.map (realize b')).toFinset := by
      intro t
      show t '' _ = _ ↔ t '' _ = _
      rw [coe_toFinset_map_realize, coe_toFinset_map_realize]
    rcases hci : (ps.get i).2.2 with _ | c
    · rw [hci] at h
      show {t | _} = ∅
      rw [Set.eq_empty_iff_forall_notMem]
      intro t ht
      have h1 := (hT t).1 ht
      rw [h.1.1 rfl] at h1
      exact h1
    · rw [hci] at h
      obtain ⟨hcv, hcr⟩ := h.2 c rfl
      exact ⟨hcv, hcr.congr_spans hW hW' hT⟩
  obtain ⟨hnone, hsome⟩ := glueF_spec F O H hb hb' hbli hbli' (k := ps.length)
    (P := fun i => (ps.get i).1) (P' := fun i => (ps.get i).2.1) (C := fun i => (ps.get i).2.2)
    (W := fun i => span ℝ (realize b '' {x | x ∈ (ps.get i).1}))
    (W' := fun i => span ℝ (realize b' '' {x | x ∈ (ps.get i).2.1})) (fun i => rfl)
    (T := fun i => {t | t.Carries (realize b '' {x | x ∈ (ps.get i).1})
      (realize b' '' {x | x ∈ (ps.get i).2.1})}) hC (fun i t ht => ht)
  have hV : span ℝ (⋃ p ∈ ps, realize b '' {x | x ∈ p.1}) =
      ⨆ i : Fin ps.length, span ℝ (realize b '' {x | x ∈ (ps.get i).1}) := by
    rw [biUnion_list_eq_iUnion_get ps (fun p => realize b '' {x | x ∈ p.1}), span_iUnion]
  have hV' : span ℝ (⋃ p ∈ ps, realize b' '' {x | x ∈ p.2.1}) =
      ⨆ i : Fin ps.length, span ℝ (realize b' '' {x | x ∈ (ps.get i).2.1}) := by
    rw [biUnion_list_eq_iUnion_get ps (fun p => realize b' '' {x | x ∈ p.2.1}), span_iUnion]
  have hle : ∀ i : Fin ps.length, span ℝ (realize b '' {x | x ∈ (ps.get i).1}) ≤
      span ℝ (⋃ p ∈ ps, realize b '' {x | x ∈ p.1}) := fun i =>
    span_mono fun y hy => Set.mem_iUnion₂.2 ⟨ps.get i, List.get_mem ps i, hy⟩
  unfold gluePiecesF
  rcases hg : glueF F O H G G' ps.length (fun i => (ps.get i).1) (fun i => (ps.get i).2.1)
    (fun i => (ps.get i).2.2) with _ | D
  · have h0 := hnone.1 hg
    show {f | _} = ∅
    rw [Set.eq_empty_iff_forall_notMem]
    intro f hf
    refine Set.eq_empty_iff_forall_notMem.1 h0 (f.congr hV hV') fun i => ?_
    exact (f.exists_carries_agree_iff (hle i)).2 (hf _ (List.get_mem ps i))
  · obtain ⟨hDv, hDr, -⟩ := hsome D hg
    refine ⟨hDv, hDr.congr_spans hV hV' fun f => ⟨fun hf i => ?_, fun hf p hp => ?_⟩⟩
    · exact (f.exists_carries_agree_iff (hle i)).2 (hf _ (List.get_mem ps i))
    · obtain ⟨i, rfl⟩ := List.get_of_mem hp
      exact (f.exists_carries_agree_iff (hle i)).1 (hf i)

end Pieces

/-! ### The cosets `M_{z,z'}` (specification (16)) -/

section StarCoset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- An isometry carrying a finite set onto another one preserves its cardinality. -/
theorem card_eq_of_carries {V V' : Submodule ℝ E} (u : SubIso V V') {A B : Finset E}
    (hA : (A : Set E) ⊆ V) (h : u.Carries (A : Set E) (B : Set E)) : B.card = A.card := by
  have hAB : A.image u = B := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact h
  rw [← hAB, Finset.card_image_of_injOn (u.injOn.mono hA)]

/-- **Specification (16).** Let `b`, `b'` be independent families with Gram matrices `G`, `G'` in
rational forms, `X`, `X'` duplicate-free, `ρ² = rho2 = rho2'`, and `s = s'` the thresholds
(`(s : ℝ) = s_h(X)`, `(s' : ℝ) = s_h(X')`). If the finite solver is correct on the level pairs at
which `R_D` calls it (when the level test passes), then `M_{z,z'}` (`starCosetF`) realizes, as an
optional coset, the set (16) of isometries `U_z → U'_{z'}` sending `z ↦ z'` and `N_z` onto
`N'_{z'}`; here `U_z` and `U'_{z'}` are the real spans of the realized stars `starF`. -/
theorem optRealizes_starCosetF (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    {S : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {rho2 rho2' s s' : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) (hρ' : ρ ^ 2 = rho2')
    (hsX : (s : ℝ) = threshold (X.map (realize b)).toFinset ρ)
    (hsX' : (s' : ℝ) = threshold (X'.map (realize b')).toFinset ρ) (hss : s = s')
    (z : Vec n) (z' : Vec n')
    (hS : levelTestF G G' X X' rho2 rho2' s s' z z' = true → ∀ a ∈ levelValuesF G X rho2 s z,
      SolverSpecAt b b' G G' S (levelF G X rho2 a z) (levelF G' X' rho2' a z')) :
    OptRealizes b b' G G' (starCosetF F O H S G G' X X' rho2 rho2' s s' z z')
      (span ℝ (realize b '' {x | x ∈ starF G X rho2 s z}))
      (span ℝ (realize b' '' {x | x ∈ starF G' X' rho2' s' z'}))
      (starIsoSet (X.map (realize b)).toFinset (X'.map (realize b')).toFinset ρ (realize b z)
        (realize b' z')) := by
  set Xr := (X.map (realize b)).toFinset with hXr
  set X'r := (X'.map (realize b')).toFinset with hX'r
  -- realized stars, neighbors and levels
  have hstar : realize b '' {x | x ∈ starF G X rho2 s z} = (star Xr ρ (realize b z) : Set E) := by
    rw [← coe_toFinset_map_realize, toFinset_map_starF hb hbli hρ X hsX]
  have hstar' : realize b' '' {x | x ∈ starF G' X' rho2' s' z'} =
      (star X'r ρ (realize b' z') : Set E) := by
    rw [← coe_toFinset_map_realize, toFinset_map_starF hb' hbli' hρ' X' hsX']
  have hN : realize b '' {x | x ∈ neighborsF G X rho2 s z} =
      (neighbors Xr ρ (threshold Xr ρ) (realize b z) : Set E) := by
    rw [← coe_toFinset_map_realize, toFinset_map_neighborsF hb hbli hρ X s z, hsX]
  have hN' : realize b' '' {x | x ∈ neighborsF G' X' rho2' s' z'} =
      (neighbors X'r ρ (threshold X'r ρ) (realize b' z') : Set E) := by
    rw [← coe_toFinset_map_realize, toFinset_map_neighborsF hb' hbli' hρ' X' s' z', hsX']
  have hlev : ∀ a : ℚ, realize b '' {x | x ∈ levelF G X rho2 a z} =
      (level Xr ρ a (realize b z) : Set E) := fun a => by
    rw [← coe_toFinset_map_realize, toFinset_map_levelF hb hbli hρ X a z]
  have hlev' : ∀ a : ℚ, realize b' '' {x | x ∈ levelF G' X' rho2' a z'} =
      (level X'r ρ a (realize b' z') : Set E) := fun a => by
    rw [← coe_toFinset_map_realize, toFinset_map_levelF hb' hbli' hρ' X' a z']
  have hthr : threshold X'r ρ = threshold Xr ρ := by rw [← hsX', ← hsX, hss]
  have hzV : realize b z ∈ span ℝ (realize b '' {x | x ∈ starF G X rho2 s z}) :=
    subset_span ⟨z, List.mem_cons_self, rfl⟩
  -- an element of (16) carries every level `a ≥ s` onto the corresponding level
  have hcarlev : ∀ u : SubIso (span ℝ (realize b '' {x | x ∈ starF G X rho2 s z}))
      (span ℝ (realize b' '' {x | x ∈ starF G' X' rho2' s' z'})),
      u ∈ (starIsoSet Xr X'r ρ (realize b z) (realize b' z') : Set (SubIso _ _)) →
      ∀ a : ℚ, s ≤ a →
        u.Carries (level Xr ρ a (realize b z) : Set E) (level X'r ρ a (realize b' z') : Set E) := by
    intro u hu a ha
    obtain ⟨hu1, hu2⟩ := hu
    have e : span ℝ (realize b '' {x | x ∈ starF G X rho2 s z}) =
        span ℝ (star Xr ρ (realize b z) : Set E) := by rw [hstar]
    have e' : span ℝ (realize b' '' {x | x ∈ starF G' X' rho2' s' z'}) =
        span ℝ (star X'r ρ (realize b' z') : Set E) := by rw [hstar']
    have hm : ∀ x ∈ star Xr ρ (realize b z),
        ⟪(u.congr e e') x, realize b' z'⟫ = ⟪x, realize b z⟫ := by
      intro x hx
      rw [SubIso.congr_apply, ← hu1]
      exact u.inner_map (by rw [hstar]; exact subset_span (Finset.mem_coe.2 hx)) hzV
    have hN2 : (u.congr e e').Carries (neighbors Xr ρ (threshold Xr ρ) (realize b z) : Set E)
        (neighbors X'r ρ (threshold Xr ρ) (realize b' z') : Set E) := by
      rw [hthr] at hu2
      exact hu2
    exact (carries_neighbors_iff_levels rfl hm).1 hN2 a (by rw [← hsX]; exact_mod_cast ha)
  unfold starCosetF
  by_cases htest : levelTestF G G' X X' rho2 rho2' s s' z z' = true
  · rw [ite_eq_left htest]
    have hps : ∀ p ∈ starPiecesF S G G' X X' rho2 rho2' s z z',
        ComputesTransporter b b' G G' (p.1.map (realize b)).toFinset
          (p.2.1.map (realize b')).toFinset p.2.2 := by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact computesTransporter_pairCosetF hb hb' hbli' z z'
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
        exact computesTransporter_rD hQ hQ' hb hb' hbQ hbQ' hbli hbli' (nodup_levelF hX a z)
          (nodup_levelF hX' a z') (hS htest a ha)
    have hglue := gluePiecesF_spec F O H hb hb' hbli hbli' _ hps
    have hP : (⋃ p ∈ starPiecesF S G G' X X' rho2 rho2' s z z', realize b '' {x | x ∈ p.1}) =
        realize b '' {x | x ∈ starF G X rho2 s z} := by
      rw [starPiecesF, biUnion_cons_map, setOf_mem_starF, Set.image_union, Set.image_iUnion₂]
      congr 1
      ext y
      simp
    have hP' : (⋃ p ∈ starPiecesF S G G' X X' rho2 rho2' s z z',
        realize b' '' {x | x ∈ p.2.1}) = realize b' '' {x | x ∈ starF G' X' rho2' s' z'} := by
      rw [starPiecesF, biUnion_cons_map, setOf_mem_starF_of_levelTestF htest hss, Set.image_union,
        Set.image_iUnion₂]
      congr 1
      ext y
      simp
    have hV : span ℝ (realize b '' {x | x ∈ starF G X rho2 s z}) =
        span ℝ (⋃ p ∈ starPiecesF S G G' X X' rho2 rho2' s z z', realize b '' {x | x ∈ p.1}) := by
      rw [hP]
    have hV' : span ℝ (realize b' '' {x | x ∈ starF G' X' rho2' s' z'}) =
        span ℝ (⋃ p ∈ starPiecesF S G G' X X' rho2 rho2' s z z',
          realize b' '' {x | x ∈ p.2.1}) := by
      rw [hP']
    -- the two descriptions of `M_{z,z'}`
    have key : ∀ u : SubIso (span ℝ (realize b '' {x | x ∈ starF G X rho2 s z}))
        (span ℝ (realize b' '' {x | x ∈ starF G' X' rho2' s' z'})),
        u ∈ (starIsoSet Xr X'r ρ (realize b z) (realize b' z') : Set (SubIso _ _)) ↔
          ∀ p ∈ starPiecesF S G G' X X' rho2 rho2' s z z',
            u.Carries (realize b '' {x | x ∈ p.1}) (realize b' '' {x | x ∈ p.2.1}) := by
      intro u
      have hsing : ∀ {m : ℕ} (c : Fin m → E) (y : Vec m),
          realize c '' {x | x ∈ [y]} = {realize c y} := by
        intro m c y
        ext w
        simp
      constructor
      · intro hu p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · show u '' (realize b '' {x | x ∈ [z]}) = realize b' '' {x | x ∈ [z']}
          rw [hsing, hsing, Set.image_singleton, hu.1]
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
          show u '' (realize b '' {x | x ∈ levelF G X rho2 a z}) =
            realize b' '' {x | x ∈ levelF G' X' rho2' a z'}
          rw [hlev, hlev']
          exact hcarlev u hu a (mem_levelValuesF.1 ha).1
      · intro h
        have h0 := h _ List.mem_cons_self
        have hu1 : u (realize b z) = realize b' z' := by
          have h0' : u '' (realize b '' {x | x ∈ [z]}) = realize b' '' {x | x ∈ [z']} := h0
          rw [hsing, hsing, Set.image_singleton] at h0'
          exact Set.singleton_eq_singleton_iff.1 h0'
        refine ⟨hu1, ?_⟩
        show u '' (neighbors Xr ρ (threshold Xr ρ) (realize b z) : Set E) =
          (neighbors X'r ρ (threshold X'r ρ) (realize b' z') : Set E)
        rw [← hN, ← hN', setOf_mem_neighborsF, setOf_mem_neighborsF_of_levelTestF htest hss,
          Set.image_iUnion₂, Set.image_iUnion₂, Set.image_iUnion₂]
        refine Set.iUnion₂_congr fun a ha => ?_
        exact h _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨a, ha, rfl⟩))
    rcases hg : gluePiecesF F O H G G' (starPiecesF S G G' X X' rho2 rho2' s z z') with _ | D
    · rw [hg] at hglue
      show (starIsoSet Xr X'r ρ (realize b z) (realize b' z') : Set (SubIso _ _)) = ∅
      rw [Set.eq_empty_iff_forall_notMem]
      intro u hu
      have hmem : u.congr hV hV' ∈ ({f | ∀ p ∈ starPiecesF S G G' X X' rho2 rho2' s z z',
          f.Carries (realize b '' {x | x ∈ p.1}) (realize b' '' {x | x ∈ p.2.1})} :
            Set (SubIso _ _)) := (key u).1 hu
      have h0 : ({f | ∀ p ∈ starPiecesF S G G' X X' rho2 rho2' s z z',
          f.Carries (realize b '' {x | x ∈ p.1}) (realize b' '' {x | x ∈ p.2.1})} :
            Set (SubIso _ _)) = ∅ := hglue
      rw [h0] at hmem
      exact hmem
    · rw [hg] at hglue
      obtain ⟨hDv, hDr⟩ := hglue
      exact ⟨hDv, hDr.congr_spans hV hV' key⟩
  · rw [ite_eq_right htest]
    show (starIsoSet Xr X'r ρ (realize b z) (realize b' z') : Set (SubIso _ _)) = ∅
    rw [Set.eq_empty_iff_forall_notMem]
    intro u hu
    apply htest
    unfold levelTestF
    rw [List.all_eq_true]
    intro a ha
    have hsa : s ≤ a := by
      rcases List.mem_append.1 ha with ha | ha
      · exact (mem_levelValuesF.1 ha).1
      · rw [hss]
        exact (mem_levelValuesF.1 ha).1
    have hcar := hcarlev u hu a hsa
    have hsub : (level Xr ρ a (realize b z) : Set E) ⊆
        span ℝ (realize b '' {x | x ∈ starF G X rho2 s z}) := by
      rw [← hlev]
      refine fun y hy => subset_span ?_
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨hxX, hxz, hxa⟩ := mem_levelF.1 hx
      refine ⟨x, List.mem_cons_of_mem _ (mem_neighborsF.2 ⟨hxX, hxz, ?_⟩), rfl⟩
      rw [hxa]
      exact hsa
    have hc := card_eq_of_carries u hsub hcar
    rw [← toFinset_map_levelF hb hbli hρ X a z, ← toFinset_map_levelF hb' hbli' hρ' X' a z',
      card_toFinset_map hbli (nodup_levelF hX a z),
      card_toFinset_map hbli' (nodup_levelF hX' a z')] at hc
    exact decide_eq_true hc.symm

end StarCoset

/-! ### The point filter with marks -/

section MarkRecords

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : Fin n → E}
  {b' : Fin n' → E}

/-- **The records of `Φ(·; X, X'; z, w)`.** For an isometry `u` sending the realized `src i` to the
realized `m i`, and points and marks in the rational span of `src`, the records match under `m`
exactly when `u` carries `X` onto `X'` and sends every mark `zᵢ` to `wᵢ`. -/
theorem recordsMatch_pivotRecordsF_iff {V V' : Submodule ℝ E} (u : SubIso V V')
    (hb'li : LinearIndependent ℝ b') {d : ℕ} {src : Fin d → Vec n} {m : Fin d → Vec n'}
    (hu : ∀ i, u (realize b (src i)) = realize b' (m i)) {X zs : List (Vec n)}
    {X' ws : List (Vec n')} (hX : ∀ x ∈ X, x ∈ span ℚ (Set.range src))
    (hzs : ∀ z ∈ zs, z ∈ span ℚ (Set.range src)) :
    RecordsMatch src m (pivotRecordsF X zs) (pivotRecordsF X' ws) ↔
      u '' (realize b '' {x | x ∈ X}) = realize b' '' {y | y ∈ X'} ∧
        zs.map (fun z => u (realize b z)) = ws.map (realize b') := by
  set f : Vec n → Vec n' := fun x => (linApplyF src m x).getD 0 with hf
  have hfx : ∀ x, x ∈ span ℚ (Set.range src) → linApplyF src m x = some (f x) := by
    intro x hx
    have hs := isSome_linApplyF m hx
    simp only [hf]
    rcases h : linApplyF src m x with _ | y
    · rw [h] at hs
      cases hs
    · rfl
  have hreal : ∀ x, x ∈ span ℚ (Set.range src) → realize b' (f x) = u (realize b x) :=
    fun x hx => realize_linApplyF u hu (hfx x hx)
  have hmap : mapRecordsF src m (pivotRecordsF X zs) =
      some (singletonRecords (X.map f) ++ markRecordsF 1 (zs.map f)) := by
    rw [pivotRecordsF, mapRecordsF_append, mapRecordsF_singletonRecords src m f
      (fun x hx => hfx x (hX x hx)), mapRecordsF_markRecordsF src m f
      (fun x hx => hfx x (hzs x hx))]
    rfl
  have himg : u '' (realize b '' {x | x ∈ X}) = realize b' '' {y | y ∈ X.map f} := by
    rw [Set.image_image]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, List.mem_map_of_mem hx, hreal x (hX x hx)⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ⟨x, hx, (hreal x (hX x hx)).symm⟩
  have hzmap : zs.map (fun z => u (realize b z)) = (zs.map f).map (realize b') := by
    rw [List.map_map]
    exact List.map_congr_left fun z hz => (hreal z (hzs z hz)).symm
  unfold RecordsMatch
  rw [hmap, himg, hzmap]
  have hcol := toFinset_append_eq_iff_of_colors (A₁ := singletonRecords (X.map f))
    (B₁ := markRecordsF 1 (zs.map f)) (A₂ := singletonRecords X') (B₂ := markRecordsF 1 ws)
    singletonRecords_color singletonRecords_color (markRecordsF_color_ne_zero one_pos)
    (markRecordsF_color_ne_zero one_pos)
  constructor
  · rintro ⟨X'', hX'', hX''eq⟩
    cases hX''
    obtain ⟨h1, h2⟩ := hcol.1 hX''eq
    refine ⟨congrArg _ (toFinset_singletonRecords_eq_iff.1 h1), ?_⟩
    rw [toFinset_markRecordsF_eq_iff.1 h2]
  · rintro ⟨h1, h2⟩
    refine ⟨_, rfl, hcol.2 ⟨toFinset_singletonRecords_eq_iff.2
      ((Set.image_injective.2 (realize_injective hb'li)) h1), ?_⟩⟩
    rw [List.map_injective_iff.2 (realize_injective hb'li) h2]

/-- **The records of `Φ(·; X, X'; z, w)`**, with the configurations as `Finset`s: the records
match exactly when `u` carries `X` onto `X'` and sends the marks `zᵢ` to `wᵢ`. -/
theorem recordsMatch_pivotRecordsF_iff_carries [DecidableEq E] {V V' : Submodule ℝ E}
    (u : SubIso V V') (hb'li : LinearIndependent ℝ b') {d : ℕ} {src : Fin d → Vec n}
    {m : Fin d → Vec n'} (hu : ∀ i, u (realize b (src i)) = realize b' (m i))
    {X zs : List (Vec n)} {X' ws : List (Vec n')} (hX : ∀ x ∈ X, x ∈ span ℚ (Set.range src))
    (hzs : ∀ z ∈ zs, z ∈ span ℚ (Set.range src)) :
    RecordsMatch src m (pivotRecordsF X zs) (pivotRecordsF X' ws) ↔
      u.Carries ((X.map (realize b)).toFinset : Set E) ((X'.map (realize b')).toFinset : Set E) ∧
        (zs.map (realize b)).map u = ws.map (realize b') := by
  rw [recordsMatch_pivotRecordsF_iff u hb'li hu hX hzs, List.map_map]
  unfold SubIso.Carries
  rw [coe_toFinset_map_realize, coe_toFinset_map_realize]
  rfl

end MarkRecords

/-! ### Rebasing a coset of isometries of configurations -/

section Rebase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

omit [FiniteDimensional ℝ E] in
private theorem step5_span_realize_colComb_le (b' : Fin n' → E) {d e : ℕ} (R : Fin d → Vec n')
    (M : Matrix (Fin d) (Fin e) ℚ) :
    span ℝ (Set.range fun i => realize b' (colComb R M i)) ≤
      span ℝ (Set.range fun k => realize b' (R k)) := by
  rw [span_le]
  rintro _ ⟨i, rfl⟩
  show realize b' (colComb R M i) ∈ span ℝ (Set.range fun k => realize b' (R k))
  rw [realize_colComb]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (subset_span ⟨k, rfl⟩)

omit [FiniteDimensional ℝ E] in
private theorem step5_exists_ratMat_eq_conj (hbli : LinearIndependent ℝ b) {D : CosetF n n'}
    {src' : Fin D.d → Vec n} (hsrc' : LinearIndependent ℚ src')
    {P P' : Matrix (Fin D.d) (Fin D.d) ℚ} (hP : colComb D.src P = src')
    (hP' : colComb src' P' = D.src) {V : Submodule ℝ E} {w : SubIso V V} {g : GL (Fin D.d) ℤ}
    (hw : ∀ i, w (realize b (D.src i)) = realize b (D.srcImage g i))
    (hwJ : ∀ j, w (realize b (src' j)) ∈
      AddSubgroup.closure (Set.range fun i => realize b (src' i))) :
    ∃ A : Matrix (Fin D.d) (Fin D.d) ℤ, ratMat A = P' * ratMat g.1 * P := by
  choose c hc using fun j => mem_closure_range_iff_sum.1 (hwJ j)
  refine ⟨Matrix.of fun i j => c j i, ?_⟩
  apply colComb_injective hsrc'
  funext j
  apply realize_injective hbli
  rw [realize_colComb_ratMat]
  simp only [Matrix.of_apply]
  rw [hc j, Matrix.mul_assoc, ← colComb_colComb, hP', ← colComb_colComb,
    ← CosetF.srcImage_eq_colComb, realize_colComb, ← hP, apply_realize_colComb]
  simp only [hw]

private theorem step5_srcIso_mem_closure (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) {D : CosetF n n'} (hD : D.Valid G G')
    {Y Y' : Set E} (hYV : Y ⊆ D.srcSpan b)
    (hcarry : ∀ u ∈ D.realized b b', u.Carries Y Y')
    {g : GL (Fin D.d) ℤ} (hg : g ∈ D.group) {x : E} (hx : x ∈ AddSubgroup.closure Y) :
    CosetF.srcIso hb D g x ∈ AddSubgroup.closure Y := by
  have hgQ := CosetF.isQIsometry_of_mem_group hD hg
  obtain ⟨a, ha⟩ := CosetF.exists_isoOf hb hb' hD
    (CosetF.isQIsometry_of_mem_group hD (one_mem D.group))
  obtain ⟨ag, hag⟩ := CosetF.exists_isoOf hb hb' hD hgQ
  have ha' : ∀ i, a (realize b (D.src i)) = realize b' (D.rep i) := fun i => by
    rw [ha, CosetF.image_one]
  have hcarry_a : a '' Y = Y' := hcarry a ⟨1, one_mem _, ha⟩
  have hcarry_ag : ag '' Y = Y' := hcarry ag ⟨g, hg, hag⟩
  have hagw : ag = (CosetF.srcIso hb D g).trans a := CosetF.eq_srcIso_trans hb ha' hgQ hag
  have hwY : ∀ y ∈ Y, CosetF.srcIso hb D g y ∈ Y := by
    intro y hy
    have h1 : a (CosetF.srcIso hb D g y) ∈ Y' := by
      have h2 : ag y ∈ Y' := hcarry_ag ▸ Set.mem_image_of_mem ag hy
      rw [hagw] at h2
      exact h2
    rw [← hcarry_a] at h1
    obtain ⟨z, hz, hza⟩ := h1
    have hzw : z = CosetF.srcIso hb D g y :=
      a.injOn (hYV hz) ((CosetF.srcIso hb D g).map_mem (hYV hy)) hza
    exact hzw ▸ hz
  have hle : AddSubgroup.closure Y ≤
      (AddSubgroup.closure Y).comap (CosetF.srcIso hb D g).toLinearMap.toAddMonoidHom := by
    rw [AddSubgroup.closure_le]
    intro y hy
    exact AddSubgroup.subset_closure (hwY y hy)
  exact hle hx

/-- **Rebasing a coset of isometries of configurations to `spanBasis H X`.** A valid coset
realizing, on `⟨Xr⟩ → ⟨X'r⟩`, a set `T` of isometries all carrying `Xr` onto `X'r` can be rebased to
the basis `spanBasis H X` of `ℤXr`; the rebased coset is valid, has that basis, and realizes `T`.
(The same argument as for Step 3, for any such `T`.) -/
theorem rebaseList_spanBasis_spec [DecidableEq E] (H : HermiteOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) {X : List (Vec n)} {X' : List (Vec n')} {D : CosetF n n'}
    (hD : D.Valid G G')
    {T : Set (SubIso (span ℝ ((X.map (realize b)).toFinset : Set E))
      (span ℝ ((X'.map (realize b')).toFinset : Set E)))}
    (hDR : D.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
      (span ℝ ((X'.map (realize b')).toFinset : Set E)) T)
    (hT : ∀ u ∈ T, u.Carries ((X.map (realize b)).toFinset : Set E)
      ((X'.map (realize b')).toFinset : Set E)) :
    (D.rebaseList (spanBasis H X)).isSome ∧
      ∀ C, D.rebaseList (spanBasis H X) = some C → C.Valid G G' ∧
        List.ofFn C.src = spanBasis H X ∧
        C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
          (span ℝ ((X'.map (realize b')).toFinset : Set E)) T := by
  obtain ⟨hDsrc, hDrep, hDT⟩ := CosetF.realizes_iff.1 hDR
  have hSJ : AddSubgroup.closure (Set.range fun i => realize b ((spanBasis H X).get i)) =
      AddSubgroup.closure ((X.map (realize b)).toFinset : Set E) := by
    have h1 : latticeOf b (spanBasis H X) = latticeOf b X := latticeOf_spanBasis H b X
    have h2 : (Set.range fun i => realize b ((spanBasis H X).get i)) =
        realize b '' {x | x ∈ spanBasis H X} := by
      rw [← Set.range_list_get, ← Set.range_comp]
      rfl
    rw [h2, coe_toFinset_map_realize]
    exact h1
  have hSV : span ℝ (Set.range fun i => realize b ((spanBasis H X).get i)) =
      span ℝ ((X.map (realize b)).toFinset : Set E) := by
    rw [← latticeSpan_closure, hSJ, latticeSpan_closure]
  have hSli : LinearIndependent ℚ (spanBasis H X).get := linearIndependent_spanBasis H X
  have hlen : D.d = (spanBasis H X).length := by
    have h1 : Module.finrank ℝ (D.srcSpan b) = D.d := by
      show Module.finrank ℝ (span ℝ (Set.range fun i => realize b (D.src i))) = D.d
      rw [finrank_span_eq_card (CosetF.linearIndependent_realize_src hbli hD), Fintype.card_fin]
    have h2 : Module.finrank ℝ (span ℝ (Set.range fun i => realize b ((spanBasis H X).get i))) =
        (spanBasis H X).length := by
      rw [finrank_span_eq_card (linearIndependent_realize_of_li hbli hSli), Fintype.card_fin]
    rw [← h1, ← h2, hSV, hDsrc]
  set src' : Fin D.d → Vec n := fun i => (spanBasis H X).get (Fin.cast hlen i) with hsrc'
  have hsrc'li : LinearIndependent ℚ src' := hSli.comp _ (Fin.cast_injective hlen)
  have hrange' : (Set.range fun i => realize b (src' i)) =
      Set.range fun i => realize b ((spanBasis H X).get i) :=
    (finCongr hlen).surjective.range_comp fun i => realize b ((spanBasis H X).get i)
  have hspan' : span ℝ (Set.range fun i => realize b (src' i)) = D.srcSpan b := by
    rw [hrange', hSV, hDsrc]
  have hclos' : AddSubgroup.closure (Set.range fun i => realize b (src' i)) =
      AddSubgroup.closure ((X.map (realize b)).toFinset : Set E) := by
    rw [hrange', hSJ]
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin D.d) (Fin D.d) ℚ, colComb D.src P = src' := by
    have h : ∀ j, ∃ c : Fin D.d → ℚ, ∑ k, c k • D.src k = src' j := fun j =>
      (mem_span_range_iff_exists_fun ℚ).1 (mem_span_rat_of_realize_mem_span hbli
        hD.linearIndependent (by
          have h := (subset_span ⟨j, rfl⟩ :
            realize b (src' j) ∈ span ℝ (Set.range fun i => realize b (src' i)))
          rw [hspan'] at h
          exact h))
    choose c hc using h
    exact ⟨Matrix.of fun k j => c j k, funext fun j => hc j⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Matrix (Fin D.d) (Fin D.d) ℚ, colComb src' P' = D.src := by
    have h : ∀ i, ∃ c : Fin D.d → ℚ, ∑ k, c k • src' k = D.src i := fun i =>
      (mem_span_range_iff_exists_fun ℚ).1 (mem_span_rat_of_realize_mem_span hbli hsrc'li
        (by rw [hspan']; exact subset_span ⟨i, rfl⟩))
    choose c hc using h
    exact ⟨Matrix.of fun k i => c i k, funext fun i => hc i⟩
  have hcarry : ∀ u ∈ D.realized b b', u.Carries ((X.map (realize b)).toFinset : Set E)
      ((X'.map (realize b')).toFinset : Set E) := by
    intro u hu
    have h : u.congr hDsrc.symm hDrep.symm ∈ T := by
      rw [hDT]
      exact hu
    exact hT _ h
  have hYV : ((X.map (realize b)).toFinset : Set E) ⊆ D.srcSpan b := by
    rw [← hDsrc]
    exact subset_span
  have hconj : ∀ g ∈ D.group, ∃ A : Matrix (Fin D.d) (Fin D.d) ℤ,
      ratMat A = P' * ratMat g.1 * P := by
    intro g hg
    have hgQ := CosetF.isQIsometry_of_mem_group hD hg
    refine step5_exists_ratMat_eq_conj hbli hsrc'li hP hP' (w := CosetF.srcIso hb D g)
      (fun i => CosetF.srcIso_apply hb hgQ i) fun j => ?_
    rw [hclos']
    refine step5_srcIso_mem_closure hb hb' hD hYV hcarry hg ?_
    rw [← hclos']
    exact AddSubgroup.subset_closure ⟨j, rfl⟩
  have hsome : (D.rebase src').isSome := CosetF.isSome_rebase hD hP hP' fun g hg => by
    obtain ⟨A, hA⟩ := hconj g (Subgroup.subset_closure hg)
    obtain ⟨A', hA'⟩ := hconj g⁻¹ (inv_mem (Subgroup.subset_closure hg))
    exact ⟨A, A', hA, hA'⟩
  have hreb : D.rebaseList (spanBasis H X) = D.rebase src' := by
    rw [CosetF.rebaseList, dite_eq_left hlen]
  refine ⟨by rw [hreb]; exact hsome, fun C hC => ?_⟩
  rw [hreb] at hC
  obtain ⟨hCv, -⟩ := CosetF.valid_rebase hD hC
  have hCreal := CosetF.realizedIn_rebase hD hC (b := b) (b' := b')
    (span ℝ ((X.map (realize b)).toFinset : Set E))
    (span ℝ ((X'.map (realize b')).toFinset : Set E))
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, -, rfl⟩ := CosetF.rebase_spec hC
  refine ⟨hCv, ?_, ?_⟩
  · show List.ofFn src' = spanBasis H X
    apply List.ext_get (by rw [List.length_ofFn, hlen])
    intro i h₁ h₂
    simp [hsrc']
  · refine CosetF.realizes_iff.2 ⟨hDsrc.trans hspan'.symm, ?_, ?_⟩
    · have hQQ : Q₁ * Q₂ = 1 := CosetF.mul_eq_one_of_colComb hD hQ₁ hQ₂
      have hrep : colComb (colComb D.rep Q₁) Q₂ = D.rep := by
        rw [colComb_colComb, hQQ, colComb_one]
      rw [hDrep]
      apply le_antisymm
      · calc D.repSpan b' =
            span ℝ (Set.range fun i => realize b' (colComb (colComb D.rep Q₁) Q₂ i)) := by
              rw [hrep]
          _ ≤ _ := step5_span_realize_colComb_le b' _ Q₂
      · exact step5_span_realize_colComb_le b' D.rep Q₁
    · rw [hCreal]
      exact hDT

end Rebase

/-! ### The realized star sums -/

section StarSums

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  {b : Fin n → E} {G : Matrix (Fin n) (Fin n) ℚ} {rho2 s : ℚ} {ρ : ℝ}

/-- The realized star of a pivot is the Layer-2 star. -/
theorem image_realize_starF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hρ : ρ ^ 2 = rho2) (X : List (Vec n))
    (hs : (s : ℝ) = threshold (X.map (realize b)).toFinset ρ) (z : Vec n) :
    realize b '' {x | x ∈ starF G X rho2 s z} =
      (star (X.map (realize b)).toFinset ρ (realize b z) : Set E) := by
  rw [← coe_toFinset_map_realize, toFinset_map_starF hb hbli hρ X hs]

/-- The realized concatenated stars are the union of the Layer-2 stars of the pivots. -/
theorem image_realize_starsOfF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2) (X : List (Vec n))
    (hs : (s : ℝ) = threshold (X.map (realize b)).toFinset ρ) (zs : List (Vec n)) :
    realize b '' {x | x ∈ starsOfF G X rho2 s zs} =
      ⋃ z ∈ zs, (star (X.map (realize b)).toFinset ρ (realize b z) : Set E) := by
  have e : {x | x ∈ starsOfF G X rho2 s zs} = ⋃ z ∈ zs, {x | x ∈ starF G X rho2 s z} := by
    ext x
    simp only [starsOfF, Set.mem_ofPred_eq, List.mem_flatMap, Set.mem_iUnion, exists_prop]
  rw [e, Set.image_iUnion₂]
  exact Set.iUnion₂_congr fun z _ => image_realize_starF hb hbli hρ X hs z

/-- A union over the members of a list, as a union over the positions `i < k`, `k` its length,
with `getD`. -/
theorem biUnion_list_eq_iUnion_getD {α γ : Type*} (ws : List α) (d : α) {k : ℕ}
    (hk : ws.length = k) (g : α → Set γ) :
    (⋃ w ∈ ws, g w) = ⋃ i : Fin k, g (ws.getD i d) := by
  subst hk
  ext y
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨w, hw, hy⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hw
    exact ⟨i, by rwa [List.getD_eq_getElem _ _ i.2]⟩
  · rintro ⟨i, hy⟩
    rw [List.getD_eq_getElem _ _ i.2] at hy
    exact ⟨_, List.getElem_mem i.2, hy⟩

/-- **The star sum `U = Σᵢ U_{zᵢ}`.** The real span of the realized concatenated stars of a list of
pivots is `starSpan` of the realized pivots. -/
theorem span_realize_starsOfF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2) (X : List (Vec n))
    (hs : (s : ℝ) = threshold (X.map (realize b)).toFinset ρ) (zs : List (Vec n)) {k : ℕ}
    (hk : zs.length = k) :
    span ℝ (realize b '' {x | x ∈ starsOfF G X rho2 s zs}) =
      starSpan (X.map (realize b)).toFinset ρ fun i : Fin k => realize b (zs.getD i 0) := by
  rw [image_realize_starsOfF hb hbli hρ X hs,
    biUnion_list_eq_iUnion_getD zs 0 hk
      (fun z => (star (X.map (realize b)).toFinset ρ (realize b z) : Set E))]
  rfl

end StarSums

/-! ### The product `G_w ⊕ L_w` (Eq. (17)) -/

section Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Eq. (19), the set.** `{u ∈ Iso(X, X') : u zᵢ = wᵢ for all i}` for lists `z`, `w` of pivots
and targets. -/
def pivotTransporter (X X' : Finset E) (z w : List E) :
    Set (SubIso (span ℝ (X : Set E)) (span ℝ (X' : Set E))) :=
  {u | u ∈ pointTransporter X X' ∧ z.map u = w}

/-- An isometry agrees on `U_z` with a member of (16) exactly when it sends `z ↦ z'` and `N_z`
onto `N'_{z'}`. -/
theorem exists_starIsoSet_agree_iff {V V' W W' : Submodule ℝ E} (f : SubIso V V')
    {X X' : Finset E} {ρ : ℝ} {z z' : E} (hW : W = span ℝ (SingleExponentialLIP.star X ρ z : Set E))
    (hW' : W' = span ℝ (SingleExponentialLIP.star X' ρ z' : Set E)) (hWV : W ≤ V) :
    (∃ t ∈ (starIsoSet X X' ρ z z' : Set (SubIso W W')), ∀ x ∈ W, f x = t x) ↔
      f z = z' ∧ f.Carries (neighbors X ρ (threshold X ρ) z : Set E)
        (neighbors X' ρ (threshold X' ρ) z' : Set E) := by
  subst hW hW'
  have hzW : z ∈ span ℝ (SingleExponentialLIP.star X ρ z : Set E) :=
    subset_span (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  have hNW : (neighbors X ρ (threshold X ρ) z : Set E) ⊆
      span ℝ (SingleExponentialLIP.star X ρ z : Set E) :=
    fun x hx => subset_span (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hx)))
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, hft⟩
    refine ⟨(hft z hzW).trans ht1, ?_⟩
    show f '' _ = _
    rw [Set.image_congr fun x hx => hft x (hNW hx)]
    exact ht2
  · rintro ⟨h1, h2⟩
    have hmap : (span ℝ (SingleExponentialLIP.star X ρ z : Set E)).map f.toLinearMap =
        span ℝ (SingleExponentialLIP.star X' ρ z' : Set E) := by
      rw [Submodule.map_span]
      congr 1
      show f '' (SingleExponentialLIP.star X ρ z : Set E) =
        (SingleExponentialLIP.star X' ρ z' : Set E)
      rw [SingleExponentialLIP.star, SingleExponentialLIP.star, Finset.coe_insert,
        Finset.coe_insert, Set.image_insert_eq, h1,
        show f '' (neighbors X ρ (threshold X ρ) z : Set E) = _ from h2]
    refine ⟨f.restrict hWV hmap, ⟨?_, ?_⟩,
      fun x hx => (f.restrict_apply_of_mem hWV hmap hx).symm⟩
    · rw [f.restrict_apply_of_mem hWV hmap hzW, h1]
    · show (f.restrict hWV hmap) '' _ = _
      rw [Set.image_congr fun x hx => f.restrict_apply_of_mem hWV hmap (hNW hx)]
      exact h2

omit [FiniteDimensional ℝ E] in
/-- Members of (16) carry the star of `z` onto the star of `z'`. -/
theorem carries_star_of_mem_starIsoSet {V V' : Submodule ℝ E} {X X' : Finset E} {ρ : ℝ}
    {z z' : E} {t : SubIso V V'} (ht : t ∈ (starIsoSet X X' ρ z z' : Set (SubIso V V'))) :
    t.Carries (SingleExponentialLIP.star X ρ z : Set E)
      (SingleExponentialLIP.star X' ρ z' : Set E) := by
  obtain ⟨ht1, ht2⟩ := ht
  show t '' _ = _
  rw [SingleExponentialLIP.star, SingleExponentialLIP.star, Finset.coe_insert, Finset.coe_insert,
    Set.image_insert_eq, ht1, show t '' (neighbors X ρ (threshold X ρ) z : Set E) = _ from ht2]

/-- **The product `G_w ⊕ L_w` of Eq. (17).** Let `X`, `X'` be finite configurations with
`J = ℤX`, `J' = ℤX'`, pivots `zᵢ ∈ X` and targets `wᵢ ∈ X'`, `U = Σ U_{zᵢ}`, `U' = Σ U'_{wᵢ}`. If
`G_w` is valid and realizes the named gluing of the sets (16) on `Σ U_{zᵢ} → Σ U'_{wᵢ}`, and `L_w`
is valid and realizes `Iso(π_{U⊥} J, π_{U'⊥} J')`, then `G_w ⊕ L_w` is valid and realizes, on
`⟨X⟩ → ⟨X'⟩`, the set of `u = f + g` with `f : U → U'` sending `zᵢ ↦ wᵢ` and `N_{zᵢ}` onto
`N'_{wᵢ}` and `g ∈ Iso(π_{U⊥} J, π_{U'⊥} J')` (the first conjunct of Eq. (19),
`mem_pointTransporter_and_pivots_iff`). -/
theorem prod_spec_of_stars (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    {X X' : Finset E} {ρ : ℝ} {k : ℕ} {z w : Fin k → E} (hzX : ∀ i, z i ∈ X)
    (hwX : ∀ i, w i ∈ X') {Gw Lw : CosetF n n'} (hGv : Gw.Valid G G') (hLv : Lw.Valid G G')
    {W W' : Fin k → Submodule ℝ E}
    (hW : ∀ i, W i = span ℝ (SingleExponentialLIP.star X ρ (z i) : Set E))
    (hW' : ∀ i, W' i = span ℝ (SingleExponentialLIP.star X' ρ (w i) : Set E))
    (hGr : Gw.Realizes b b' (⨆ i, W i) (⨆ i, W' i)
      (gluedSet fun i => (starIsoSet X X' ρ (z i) (w i) : Set (SubIso (W i) (W' i)))))
    (hLr : Lw.Realizes b b'
      (latticeSpan (projAway (starSpan X ρ z) (AddSubgroup.closure (X : Set E))))
      (latticeSpan (projAway (starSpan X' ρ w) (AddSubgroup.closure (X' : Set E))))
      (latticeTransporter (projAway (starSpan X ρ z) (AddSubgroup.closure (X : Set E)))
        (projAway (starSpan X' ρ w) (AddSubgroup.closure (X' : Set E))))) :
    (Gw.prod Lw).Valid G G' ∧
      (Gw.prod Lw).Realizes b b' (span ℝ (X : Set E)) (span ℝ (X' : Set E))
        {u | ∃ f : SubIso (starSpan X ρ z) (starSpan X' ρ w),
          (∀ i, f (z i) = w i ∧ f.Carries (neighbors X ρ (threshold X ρ) (z i) : Set E)
            (neighbors X' ρ (threshold X' ρ) (w i) : Set E)) ∧
          ∃ g ∈ latticeTransporter (projAway (starSpan X ρ z) (AddSubgroup.closure (X : Set E)))
            (projAway (starSpan X' ρ w) (AddSubgroup.closure (X' : Set E))),
            ∀ x, u x = f x + g x} := by
  have hWU : (⨆ i, W i) = starSpan X ρ z := by
    rw [starSpan, span_iUnion]
    exact iSup_congr hW
  have hWU' : (⨆ i, W' i) = starSpan X' ρ w := by
    rw [starSpan, span_iUnion]
    exact iSup_congr hW'
  have hUJ : starSpan X ρ z ≤ latticeSpan (AddSubgroup.closure (X : Set E)) := by
    rw [latticeSpan_closure]
    exact starSpan_le hzX
  have hUJ' : starSpan X' ρ w ≤ latticeSpan (AddSubgroup.closure (X' : Set E)) := by
    rw [latticeSpan_closure]
    exact starSpan_le hwX
  have hort : (⨆ i, W i) ⟂
      latticeSpan (projAway (starSpan X ρ z) (AddSubgroup.closure (X : Set E))) := by
    rw [hWU]
    exact isOrtho_latticeSpan_projAway hUJ
  have hort' : (⨆ i, W' i) ⟂
      latticeSpan (projAway (starSpan X' ρ w) (AddSubgroup.closure (X' : Set E))) := by
    rw [hWU']
    exact isOrtho_latticeSpan_projAway hUJ'
  have hsup : (⨆ i, W i) ⊔
      latticeSpan (projAway (starSpan X ρ z) (AddSubgroup.closure (X : Set E))) =
        span ℝ (X : Set E) := by
    rw [hWU, sup_span_projAway hUJ, latticeSpan_closure]
  have hsup' : (⨆ i, W' i) ⊔
      latticeSpan (projAway (starSpan X' ρ w) (AddSubgroup.closure (X' : Set E))) =
        span ℝ (X' : Set E) := by
    rw [hWU', sup_span_projAway hUJ', latticeSpan_closure]
  have hvalid : (Gw.prod Lw).Valid G G' := by
    refine CosetF.Valid.prod_of_isOrtho hb hb' hbli hGv hLv ?_ ?_
    · have h := hort
      rw [hGr.1, hLr.1] at h
      exact h
    · have h := hort'
      rw [hGr.2.1, hLr.2.1] at h
      exact h
  have hP := CosetF.Realizes.prod hb hb' hGv hLv hGr hLr hort hort'
  refine ⟨hvalid, hP.congr_spans hsup.symm hsup'.symm fun u => ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf, g, hg, hfg⟩
    refine ⟨f.congr hWU.symm hWU'.symm, fun i => ?_, g, hg, DFunLike.ext _ _ fun x => ?_⟩
    · exact (exists_starIsoSet_agree_iff (f.congr hWU.symm hWU'.symm) (hW i) (hW' i)
        (le_iSup W i)).2 (hf i)
    · rw [SubIso.orthSum_apply, SubIso.congr_apply, SubIso.congr_apply]
      exact hfg x
  · rintro ⟨f, hf, g, hg, hfg⟩
    refine ⟨f.congr hWU hWU', fun i => ?_, g, hg, fun x => ?_⟩
    · exact (exists_starIsoSet_agree_iff f (hW i) (hW' i) (le_iSup W i)).1 (hf i)
    · have h := DFunLike.congr_fun hfg x
      rw [SubIso.orthSum_apply, SubIso.congr_apply] at h
      rw [SubIso.congr_apply]
      exact h

end Product

/-! ### The cosets `C_w` (Eqs. (17) and (19)) -/

section TupleCoset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Eq. (19) for one tuple** (Proposition 2, the Step 5 case). Let `b`, `b'` be independent
families with Gram matrices `G`, `G'` in rational forms, `ρ² = rho2 = rho2'`, and `s`, `s'` the
realized thresholds. For pivots `zs ⊆ X` and targets `ws ⊆ X'` of the same length, assume that the
stored cosets realize the sets (16) (`hM`) and that the lattice call is correct whenever it is made
(`hL`). Then `C_w = tupleCosetF … zs ws` is `none` exactly when
`{u ∈ Iso(X, X') : u zᵢ = wᵢ} = ∅`, and otherwise it is a valid compact coset with reference basis
`spanBasis H X` realizing that set on `⟨X⟩ → ⟨X'⟩`. -/
theorem tupleCosetF_spec (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} {rho2 rho2' s s' : ℚ} {ρ : ℝ} (hρ : ρ ^ 2 = rho2)
    (hρ' : ρ ^ 2 = rho2') (hsX : (s : ℝ) = threshold (X.map (realize b)).toFinset ρ)
    (hsX' : (s' : ℝ) = threshold (X'.map (realize b')).toFinset ρ)
    {Mt : Vec n → Vec n' → Option (CosetF n n')} {zs : List (Vec n)} {ws : List (Vec n')}
    (hzs : ∀ z ∈ zs, z ∈ X) (hws : ∀ w ∈ ws, w ∈ X') (hlen : ws.length = zs.length)
    (hM : ∀ i : Fin zs.length, OptRealizes b b' G G' (Mt (zs.get i) (ws.getD i 0))
      (span ℝ (realize b '' {x | x ∈ starF G X rho2 s (zs.get i)}))
      (span ℝ (realize b' '' {x | x ∈ starF G' X' rho2' s' (ws.getD i 0)}))
      (starIsoSet (X.map (realize b)).toFinset (X'.map (realize b')).toFinset ρ
        (realize b (zs.get i)) (realize b' (ws.getD i 0))))
    (hL : rankF (starsOfF G X rho2 s zs) = rankF (starsOfF G' X' rho2' s' ws) →
      (tupleGlueF F O H G G' X X' rho2 rho2' s s' Mt zs ws).isSome →
      LatticeCallSpec G G' b b' L (projBasis H G (spanBasis H X) (starsOfF G X rho2 s zs))
        (projBasis H G' (spanBasis H X') (starsOfF G' X' rho2' s' ws))) :
    (tupleCosetF F O H L G G' X X' rho2 rho2' s s' Mt zs ws = none ↔
        pivotTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset
          (zs.map (realize b)) (ws.map (realize b')) = ∅) ∧
      ∀ C, tupleCosetF F O H L G G' X X' rho2 rho2' s s' Mt zs ws = some C →
        C.Valid G G' ∧ List.ofFn C.src = spanBasis H X ∧
          C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
            (span ℝ ((X'.map (realize b')).toFinset : Set E))
            (pivotTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset
              (zs.map (realize b)) (ws.map (realize b'))) := by
  set Xr := (X.map (realize b)).toFinset with hXr
  set X'r := (X'.map (realize b')).toFinset with hX'r
  have hXrc : (Xr : Set E) = realize b '' {x | x ∈ X} := coe_toFinset_map_realize b X
  have hX'rc : (X'r : Set E) = realize b' '' {x | x ∈ X'} := coe_toFinset_map_realize b' X'
  set zr : Fin zs.length → E := fun i => realize b (zs.get i) with hzr
  set wr : Fin zs.length → E := fun i => realize b' (ws.getD i 0) with hwr
  have hzX : ∀ i, zr i ∈ Xr := fun i =>
    List.mem_toFinset.2 (List.mem_map_of_mem (hzs _ (List.get_mem zs i)))
  have hwX : ∀ i, wr i ∈ X'r := fun i => by
    have hi : (i : ℕ) < ws.length := lt_of_lt_of_eq i.2 hlen.symm
    refine List.mem_toFinset.2 (List.mem_map_of_mem (hws _ ?_))
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hU : span ℝ (realize b '' {x | x ∈ starsOfF G X rho2 s zs}) = starSpan Xr ρ zr := by
    rw [span_realize_starsOfF hb hbli hρ X hsX zs rfl]
    congr 1
    funext i
    rw [List.getD_eq_getElem _ _ i.2]
    rfl
  have hU' : span ℝ (realize b' '' {x | x ∈ starsOfF G' X' rho2' s' ws}) =
      starSpan X'r ρ wr :=
    span_realize_starsOfF hb' hbli' hρ' X' hsX' ws hlen
  -- the pivot condition, pointwise
  have hpw : ∀ u : SubIso (span ℝ (Xr : Set E)) (span ℝ (X'r : Set E)),
      (zs.map (realize b)).map u = ws.map (realize b') ↔ ∀ i, u (zr i) = wr i := by
    intro u
    rw [List.ext_getElem_iff]
    simp only [List.length_map]
    constructor
    · rintro ⟨-, h⟩ i
      have hi : (i : ℕ) < ws.length := lt_of_lt_of_eq i.2 hlen.symm
      have h1 := h i i.2 hi
      simp only [List.getElem_map] at h1
      simp only [hzr, hwr, List.get_eq_getElem, List.getD_eq_getElem _ _ hi]
      exact h1
    · intro h
      refine ⟨hlen.symm, fun i h₁ h₂ => ?_⟩
      have h1 := h ⟨i, h₁⟩
      simp only [hzr, hwr, List.get_eq_getElem, List.getD_eq_getElem _ _ h₂] at h1
      simp only [List.getElem_map]
      exact h1
  -- Eq. (19) at Layer 2
  have h19 : ∀ u : SubIso (span ℝ (Xr : Set E)) (span ℝ (X'r : Set E)),
      u ∈ pivotTransporter Xr X'r (zs.map (realize b)) (ws.map (realize b')) ↔
        (∃ f : SubIso (starSpan Xr ρ zr) (starSpan X'r ρ wr),
          (∀ i, f (zr i) = wr i ∧ f.Carries (neighbors Xr ρ (threshold Xr ρ) (zr i) : Set E)
            (neighbors X'r ρ (threshold X'r ρ) (wr i) : Set E)) ∧
          ∃ g ∈ latticeTransporter
            (projAway (starSpan Xr ρ zr) (AddSubgroup.closure (Xr : Set E)))
            (projAway (starSpan X'r ρ wr) (AddSubgroup.closure (X'r : Set E))),
            ∀ x, u x = f x + g x) ∧
          (u.Carries (Xr : Set E) (X'r : Set E) ∧
            (zs.map (realize b)).map u = ws.map (realize b')) := by
    intro u
    show (u ∈ pointTransporter Xr X'r ∧ _) ↔ _
    rw [hpw u, mem_pointTransporter_and_pivots_iff ρ hzX]
  have hTcar : ∀ u ∈ pivotTransporter Xr X'r (zs.map (realize b)) (ws.map (realize b')),
      u.Carries (Xr : Set E) (X'r : Set E) := fun u hu => hu.1
  unfold tupleCosetF
  by_cases hrank : rankF (starsOfF G X rho2 s zs) ≠ rankF (starsOfF G' X' rho2' s' ws)
  · rw [ite_eq_left hrank]
    refine ⟨iff_of_true rfl ?_, fun C hC => by cases hC⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro u ⟨hu, hmap⟩
    apply hrank
    have hm := map_starSpan hu ρ hzX ((hpw u).1 hmap)
    rw [rankF_eq_finrank hbli, rankF_eq_finrank hbli', hU, hU']
    exact (u.restrict (starSpan_le hzX) hm).toLinearEquiv.finrank_eq
  rw [ite_eq_right hrank]
  have hrank' := not_not.1 hrank
  -- the named gluing `G_w` (Lemma 5)
  have hWi : ∀ i : Fin zs.length,
      span ℝ (realize b '' {x | x ∈ starF G X rho2 s (zs.get i)}) =
        span ℝ (SingleExponentialLIP.star Xr ρ (zr i) : Set E) := fun i => by
    rw [image_realize_starF hb hbli hρ X hsX]
  have hW'i : ∀ i : Fin zs.length,
      span ℝ (realize b' '' {x | x ∈ starF G' X' rho2' s' (ws.getD i 0)}) =
        span ℝ (SingleExponentialLIP.star X'r ρ (wr i) : Set E) := fun i => by
    rw [image_realize_starF hb' hbli' hρ' X' hsX']
  have hcarM : ∀ i : Fin zs.length, ∀ t ∈ (starIsoSet Xr X'r ρ (zr i) (wr i) :
      Set (SubIso (span ℝ (realize b '' {x | x ∈ starF G X rho2 s (zs.get i)}))
        (span ℝ (realize b' '' {x | x ∈ starF G' X' rho2' s' (ws.getD i 0)})))),
      t.Carries (realize b '' {x | x ∈ starF G X rho2 s (zs.get i)})
        (realize b' '' {x | x ∈ starF G' X' rho2' s' (ws.getD i 0)}) := by
    intro i t ht
    have h := carries_star_of_mem_starIsoSet ht
    show ⇑t '' _ = _
    calc ⇑t '' (realize b '' {x | x ∈ starF G X rho2 s (zs.get i)})
        = ⇑t '' (SingleExponentialLIP.star Xr ρ (zr i) : Set E) :=
          congrArg (⇑t '' ·) (image_realize_starF hb hbli hρ X hsX (zs.get i))
      _ = (SingleExponentialLIP.star X'r ρ (wr i) : Set E) := h
      _ = _ := (image_realize_starF hb' hbli' hρ' X' hsX' (ws.getD i 0)).symm
  obtain ⟨hGnone, hGsome⟩ := glueF_spec F O H hb hb' hbli hbli' (k := zs.length)
    (P := fun i => starF G X rho2 s (zs.get i))
    (P' := fun i => starF G' X' rho2' s' (ws.getD i 0))
    (C := fun i => Mt (zs.get i) (ws.getD i 0))
    (W := fun i => span ℝ (realize b '' {x | x ∈ starF G X rho2 s (zs.get i)}))
    (W' := fun i => span ℝ (realize b' '' {x | x ∈ starF G' X' rho2' s' (ws.getD i 0)}))
    (fun i => rfl) (T := fun i => starIsoSet Xr X'r ρ (zr i) (wr i)) hM hcarM
  have hWU : (⨆ i : Fin zs.length,
      span ℝ (realize b '' {x | x ∈ starF G X rho2 s (zs.get i)})) = starSpan Xr ρ zr := by
    rw [starSpan, span_iUnion]
    exact iSup_congr hWi
  have hWU' : (⨆ i : Fin zs.length,
      span ℝ (realize b' '' {x | x ∈ starF G' X' rho2' s' (ws.getD i 0)})) =
        starSpan X'r ρ wr := by
    rw [starSpan, span_iUnion]
    exact iSup_congr hW'i
  rcases hGw : tupleGlueF F O H G G' X X' rho2 rho2' s s' Mt zs ws with _ | Gw
  · -- the glued set is empty, hence so is (19)
    have h0 := hGnone.1 hGw
    refine ⟨iff_of_true rfl ?_, fun C hC => by cases hC⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨f, hf, -⟩ := ((h19 u).1 hu).1
    refine Set.eq_empty_iff_forall_notMem.1 h0 (f.congr hWU.symm hWU'.symm) fun i => ?_
    exact (exists_starIsoSet_agree_iff (f.congr hWU.symm hWU'.symm) (hWi i) (hW'i i)
      (le_iSup (fun i : Fin zs.length =>
        span ℝ (realize b '' {x | x ∈ starF G X rho2 s (zs.get i)})) i)).2 (hf i)
  obtain ⟨hGv, hGr, -⟩ := hGsome Gw hGw
  have hLs := hL hrank' (by rw [hGw]; rfl)
  have hK : latticeOf b (projBasis H G (spanBasis H X) (starsOfF G X rho2 s zs)) =
      projAway (starSpan Xr ρ zr) (AddSubgroup.closure (Xr : Set E)) := by
    rw [latticeOf_projBasis H hQ hb hbQ, hU, latticeOf_spanBasis, latticeOf, hXrc]
  have hK' : latticeOf b' (projBasis H G' (spanBasis H X') (starsOfF G' X' rho2' s' ws)) =
      projAway (starSpan X'r ρ wr) (AddSubgroup.closure (X'r : Set E)) := by
    rw [latticeOf_projBasis H hQ' hb' hbQ', hU', latticeOf_spanBasis, latticeOf, hX'rc]
  have hLn := hLs.eq_none_iff
  rw [hK, hK'] at hLn
  rcases hLw : L (projBasis H G (spanBasis H X) (starsOfF G X rho2 s zs))
      (projBasis H G' (spanBasis H X') (starsOfF G' X' rho2' s' ws)) with _ | Lw
  · -- the lattice transporter is empty, hence so is (19)
    have h0 := hLn.1 hLw
    refine ⟨iff_of_true rfl ?_, fun C hC => by cases hC⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨f, -, g, hg, -⟩ := ((h19 u).1 hu).1
    rw [h0] at hg
    exact hg
  have hLr := hLs.valid_realizes Lw hLw
  rw [hK, hK'] at hLr
  obtain ⟨hLv, hLr⟩ := hLr
  obtain ⟨hPv, hPr⟩ := prod_spec_of_stars hb hb' hbli hzX hwX hGv hLv hWi hW'i hGr hLr
  simp only [Option.bind_some]
  -- the records lie in the rational span of the product basis
  have hmemspan : ∀ x ∈ X, x ∈ span ℚ (Set.range (Gw.prod Lw).src) := fun x hx =>
    mem_span_rat_of_realize_mem_span hbli hPv.linearIndependent (by
      rw [← hPr.1]
      exact subset_span (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hx))))
  have hrec : ∀ r ∈ pivotRecordsF X zs, ∀ x ∈ r.2, x ∈ span ℚ (Set.range (Gw.prod Lw).src) := by
    intro r hr x hx
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      rw [List.mem_singleton.1 hx]
      exact hmemspan y hy
    · obtain ⟨i, hi, rfl⟩ := mem_markRecordsF.1 hr
      rw [List.mem_singleton.1 hx]
      exact hmemspan _ (hzs _ (List.getElem_mem hi))
  have hP : ∀ (u : SubIso (span ℝ (Xr : Set E)) (span ℝ (X'r : Set E)))
      (m : Fin (Gw.prod Lw).d → Vec n'),
      (∀ i, u (realize b ((Gw.prod Lw).src i)) = realize b' (m i)) →
      (RecordsMatch (Gw.prod Lw).src m (pivotRecordsF X zs) (pivotRecordsF X' ws) ↔
        u.Carries (Xr : Set E) (X'r : Set E) ∧
          (zs.map (realize b)).map u = ws.map (realize b')) :=
    fun u m hu => recordsMatch_pivotRecordsF_iff_carries u hbli' hu hmemspan
      (fun z hz => hmemspan z (hzs z hz))
  have hnone := PointFilter.run_eq_none_iff_of_realizes F hb hb' hbli hPv hPr hrec hP
  have hsome := fun r gs (h : F.run G G' (Gw.prod Lw) (pivotRecordsF X zs)
      (pivotRecordsF X' ws) = some (r, gs)) =>
    PointFilter.realizes_of_run_eq_some F hb hbli hPv hPr hrec hP h
  have hset : {u | u ∈ {u : SubIso (span ℝ (Xr : Set E)) (span ℝ (X'r : Set E)) |
      ∃ f : SubIso (starSpan Xr ρ zr) (starSpan X'r ρ wr),
        (∀ i, f (zr i) = wr i ∧ f.Carries (neighbors Xr ρ (threshold Xr ρ) (zr i) : Set E)
          (neighbors X'r ρ (threshold X'r ρ) (wr i) : Set E)) ∧
        ∃ g ∈ latticeTransporter
          (projAway (starSpan Xr ρ zr) (AddSubgroup.closure (Xr : Set E)))
          (projAway (starSpan X'r ρ wr) (AddSubgroup.closure (X'r : Set E))),
          ∀ x, u x = f x + g x} ∧
        (u.Carries (Xr : Set E) (X'r : Set E) ∧
          (zs.map (realize b)).map u = ws.map (realize b'))} =
      pivotTransporter Xr X'r (zs.map (realize b)) (ws.map (realize b')) :=
    Set.ext fun u => (h19 u).symm
  have hval : ∀ C, ((F.run G G' (Gw.prod Lw) (pivotRecordsF X zs) (pivotRecordsF X' ws)).bind
      fun p => ((Gw.prod Lw).withRep p.1 p.2).rebaseList (spanBasis H X)) = some C →
      C.Valid G G' ∧ List.ofFn C.src = spanBasis H X ∧
        C.Realizes b b' (span ℝ (Xr : Set E)) (span ℝ (X'r : Set E))
          (pivotTransporter Xr X'r (zs.map (realize b)) (ws.map (realize b'))) := by
    intro C hC
    obtain ⟨⟨r, gs⟩, hp, hC⟩ := Option.bind_eq_some_iff.1 hC
    obtain ⟨hvD, hRD⟩ := hsome r gs hp
    rw [hset] at hRD
    exact (rebaseList_spanBasis_spec H hb hb' hbli hvD hRD hTcar).2 C hC
  refine ⟨⟨fun hnone' => ?_, fun hempty => ?_⟩, hval⟩
  · rcases hp : F.run G G' (Gw.prod Lw) (pivotRecordsF X zs) (pivotRecordsF X' ws) with _ | ⟨r, gs⟩
    · have h0 := hnone.1 hp
      rw [Set.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨h1, h2⟩ := (h19 u).1 hu
      exact h0 u h1 h2
    · obtain ⟨hvD, hRD⟩ := hsome r gs hp
      rw [hset] at hRD
      obtain ⟨C, hC⟩ :=
        Option.isSome_iff_exists.1 (rebaseList_spanBasis_spec H hb hb' hbli hvD hRD hTcar).1
      rw [hp, Option.bind_some] at hnone'
      rw [hC] at hnone'
      cases hnone'
  · rcases h : (F.run G G' (Gw.prod Lw) (pivotRecordsF X zs) (pivotRecordsF X' ws)).bind
      fun p => ((Gw.prod Lw).withRep p.1 p.2).rebaseList (spanBasis H X) with _ | C
    · rfl
    · exfalso
      obtain ⟨hv, -, hR⟩ := hval C h
      obtain ⟨u, hu⟩ := hR.nonempty_of_valid hb hb' hv
      rw [hempty] at hu
      exact hu

end TupleCoset

/-! ### The greedy pivots are distinct eligible pivots -/

section GreedyBasic

variable {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 s : ℚ}

/-- A pivot already chosen does not enlarge `T`. -/
theorem greedyGainF_of_mem {zs : List (Vec n)} {z : Vec n} (hz : z ∈ zs) :
    greedyGainF G X rho2 s zs z = rankF (starsOfF G X rho2 s zs) := by
  unfold greedyGainF
  exact rankF_append_of_mem_span fun x hx =>
    subset_span (List.mem_flatMap.2 ⟨z, hz, hx⟩)

/-- The first maximizer lies in the list. -/
theorem mem_of_firstMaxF_eq_some {α : Type*} {f : α → ℕ} {Z : List α} {z : α}
    (h : firstMaxF f Z = some z) : z ∈ Z :=
  List.mem_of_find?_eq_some h

/-- **The greedy chain extends a list of distinct eligible pivots by distinct eligible pivots.** -/
theorem greedyAuxF_spec (d : ℕ) :
    ∀ (fuel : ℕ) (zs : List (Vec n)), zs.Nodup → (∀ z ∈ zs, z ∈ eligibleF G X rho2 s) →
      (greedyAuxF G X rho2 s d fuel zs).Nodup ∧
        ∀ z ∈ greedyAuxF G X rho2 s d fuel zs, z ∈ eligibleF G X rho2 s
  | 0, zs, h1, h2 => ⟨h1, h2⟩
  | fuel + 1, zs, h1, h2 => by
    unfold greedyAuxF
    split_ifs with hstop
    · exact ⟨h1, h2⟩
    · split
      · exact ⟨h1, h2⟩
      · rename_i z hz
        split_ifs with hgain
        · have hzZ : z ∈ eligibleF G X rho2 s := mem_of_firstMaxF_eq_some hz
          have hzn : z ∉ zs := fun hzs =>
            lt_irrefl _ (hgain.trans_eq (greedyGainF_of_mem hzs))
          refine greedyAuxF_spec d fuel (zs ++ [z]) ?_ ?_
          · refine List.nodup_append.2 ⟨h1, List.nodup_singleton z, fun a ha b hb => ?_⟩
            rw [List.mem_singleton.1 hb]
            exact fun h => hzn (h ▸ ha)
          · intro y hy
            rcases List.mem_append.1 hy with hy | hy
            · exact h2 y hy
            · rw [List.mem_singleton.1 hy]
              exact hzZ
        · exact ⟨h1, h2⟩

/-- **The pivots of Step 5 are distinct eligible pivots** (whatever the branch). -/
theorem greedyPivotsF_spec (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 : ℚ) :
    (greedyPivotsF G X rho2).Nodup ∧
      ∀ z ∈ greedyPivotsF G X rho2, z ∈ eligibleF G X rho2 (thresholdF G X rho2) :=
  greedyAuxF_spec _ _ [] List.nodup_nil fun _ hz => absurd hz List.not_mem_nil

end GreedyBasic

/-! ### The union in compact form (Lemma 17) -/

section Union

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The realized sets of a coset on two equal pairs of spans correspond. -/
theorem CosetF.mem_realizedIn_congr {C : CosetF n n'} {V V' W W' : Submodule ℝ E} (hW : W = V)
    (hW' : W' = V') (u : SubIso W W') :
    u ∈ C.realizedIn b b' W W' ↔ u.congr hW hW' ∈ C.realizedIn b b' V V' :=
  Iff.rfl

omit [DecidableEq E] in
/-- **The union of the cosets `C_w` in compact form (Lemma 17).** Let `Cs` be valid cosets over a
common reference basis `B` of `ℤX` (realized: `ℤB = ℤX`), each realizing on `⟨X⟩ → ⟨X'⟩` a set of
isometries carrying `X` onto `X'`, and together covering `Iso(X, X')`. Then their merge is `none`
exactly when `Iso(X, X') = ∅`, and otherwise a valid coset over `B` realizing `Iso(X, X')`. -/
theorem merge_spec_of_cover (O : MembershipOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {X X' : Finset E} {B : List (Vec n)}
    (hB : AddSubgroup.closure (realize b '' {x | x ∈ B}) = AddSubgroup.closure (X : Set E))
    {Cs : List (CosetF n n')}
    (hCs : ∀ C ∈ Cs, C.Valid G G' ∧ List.ofFn C.src = B ∧ span ℝ (X : Set E) = C.srcSpan b ∧
      span ℝ (X' : Set E) = C.repSpan b' ∧
      ∀ u ∈ C.realizedIn b b' (span ℝ (X : Set E)) (span ℝ (X' : Set E)),
        u.Carries (X : Set E) (X' : Set E))
    (hcover : ∀ u ∈ pointTransporter X X', ∃ C ∈ Cs,
      u ∈ C.realizedIn b b' (span ℝ (X : Set E)) (span ℝ (X' : Set E))) :
    (CosetF.merge O Cs = none ↔ pointTransporter X X' = ∅) ∧
      ∀ M, CosetF.merge O Cs = some M → M.Valid G G' ∧ List.ofFn M.src = B ∧
        M.Realizes b b' (span ℝ (X : Set E)) (span ℝ (X' : Set E)) (pointTransporter X X') := by
  rcases Cs with _ | ⟨C₀, Ds⟩
  · refine ⟨iff_of_true rfl (Set.eq_empty_iff_forall_notMem.2 fun u hu => ?_),
      fun M hM => by cases hM⟩
    obtain ⟨C, hC, -⟩ := hcover u hu
    exact List.not_mem_nil hC
  obtain ⟨hC₀v, hC₀B, hV, hV', hC₀car⟩ := hCs C₀ List.mem_cons_self
  -- the realized target lattice of every coset is `ℤX'`
  have hrep : ∀ C ∈ C₀ :: Ds, (AddSubgroup.closure (Set.range C.rep)).map (realizeHom b') =
      AddSubgroup.closure (X' : Set E) := by
    intro C hC
    obtain ⟨hCv, hCB, hCV, hCV', hCcar⟩ := hCs C hC
    obtain ⟨a, ha⟩ := CosetF.exists_isoOf hb hb' hCv
      (CosetF.isQIsometry_of_mem_group hCv (one_mem C.group))
    have ha' : ∀ i, a (realize b (C.src i)) = realize b' (C.rep i) := fun i => by
      rw [ha, CosetF.image_one]
    have hacar : a.Carries (X : Set E) (X' : Set E) :=
      hCcar (a.congr hCV.symm hCV'.symm) ⟨1, one_mem _, ha⟩
    have hsrc : realize b '' {x | x ∈ B} = Set.range fun i => realize b (C.src i) := by
      rw [← hCB]
      ext y
      simp [List.mem_ofFn]
    have h1 := carries_closure a hacar
    rw [← hB, hsrc] at h1
    have himg : ⇑(realizeHom b') '' Set.range C.rep =
        ⇑(a.toLinearMap.toAddMonoidHom) '' Set.range fun i => realize b (C.src i) := by
      rw [← Set.range_comp, ← Set.range_comp]
      congr 1
      funext i
      exact (ha' i).symm
    rw [AddMonoidHom.map_closure, himg,
      ← AddMonoidHom.map_closure a.toLinearMap.toAddMonoidHom
        (Set.range fun i => realize b (C.src i))]
    apply SetLike.coe_injective
    rw [AddSubgroup.coe_map]
    exact h1
  have hQ := CosetF.posDef_gram hb hbli hC₀v.linearIndependent
  have hDs : ∀ D ∈ Ds, D.Valid G G' ∧ C₀.SameBasis D ∧
      AddSubgroup.closure (Set.range D.rep) = AddSubgroup.closure (Set.range C₀.rep) := by
    intro D hD
    obtain ⟨hDv, hDB, -, -, -⟩ := hCs D (List.mem_cons_of_mem _ hD)
    refine ⟨hDv, CosetF.sameBasis_of_ofFn_src_eq (hC₀B.trans hDB.symm), ?_⟩
    exact AddSubgroup.map_injective (f := realizeHom b') (realize_injective hbli')
      ((hrep D (List.mem_cons_of_mem _ hD)).trans (hrep C₀ List.mem_cons_self).symm)
  refine ⟨iff_of_false (Option.some_ne_none _) fun h0 => ?_, fun M hM => ?_⟩
  · obtain ⟨u, hu⟩ := CosetF.realized_nonempty hb hC₀v hb'
    have hmem : u.congr hV.symm hV'.symm ∈ pointTransporter X X' := hC₀car _ hu
    rw [h0] at hmem
    exact hmem
  rw [CosetF.merge_cons, Option.some.injEq] at hM
  subst hM
  obtain ⟨-, hsub, hmin⟩ := CosetF.isSmallestCoset_mergeWith hC₀v hQ hDs O hb hb'
  have hunion : ∀ u : SubIso (C₀.srcSpan b) (C₀.repSpan b'),
      u ∈ C₀.realizedIn b b' (C₀.srcSpan b) (C₀.repSpan b') ∪
          ⋃ D ∈ Ds, D.realizedIn b b' (C₀.srcSpan b) (C₀.repSpan b') ↔
        u.Carries (X : Set E) (X' : Set E) := by
    intro u
    constructor
    · rintro (hu | hu)
      · exact hC₀car (u.congr hV.symm hV'.symm) hu
      · obtain ⟨D, hD, hu⟩ := Set.mem_iUnion₂.1 hu
        exact (hCs D (List.mem_cons_of_mem _ hD)).2.2.2.2 (u.congr hV.symm hV'.symm) hu
    · intro hu
      obtain ⟨C, hC, huC⟩ := hcover (u.congr hV.symm hV'.symm) hu
      rcases List.mem_cons.1 hC with rfl | hC
      · exact Or.inl huC
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨C, hC, huC⟩)
  obtain ⟨u₁, hu₁⟩ := CosetF.realized_nonempty hb hC₀v hb'
  have hu₁car : u₁.Carries (X : Set E) (X' : Set E) := (hunion u₁).1 (Or.inl hu₁)
  have hXV : (X : Set E) ⊆ C₀.srcSpan b := by
    rw [← hV]
    exact subset_span
  have hcoset := setOf_carries_eq_isoCoset hXV hu₁car
  have hMeq : (C₀.mergeWith O Ds).realizedIn b b' (C₀.srcSpan b) (C₀.repSpan b') =
      {u : SubIso (C₀.srcSpan b) (C₀.repSpan b') | u.Carries (X : Set E) (X' : Set E)} := by
    apply le_antisymm
    · rw [hcoset]
      refine hmin u₁ _ (isIsoGroup_setOf_carries hXV) ?_
      rw [← hcoset]
      intro u hu
      exact (hunion u).1 hu
    · intro u hu
      exact hsub ((hunion u).2 hu)
  refine ⟨CosetF.valid_mergeWith hC₀v hQ hDs O, hC₀B, CosetF.realizes_iff.2 ⟨hV, hV', ?_⟩⟩
  ext u
  show u.Carries (X : Set E) (X' : Set E) ↔
    u ∈ (C₀.mergeWith O Ds).realizedIn b b' (span ℝ (X : Set E)) (span ℝ (X' : Set E))
  rw [CosetF.mem_realizedIn_congr hV hV', hMeq]
  rfl

end Union

/-! ### Step 5 computes `Iso(X, X')` (Proposition 2) -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **Every isometry occurs at the tuple of its pivot images** (proof of Proposition 2): for
distinct eligible pivots `zs` and `u ∈ Iso(X, X')`, the images `u zᵢ` form an ordered tuple of
distinct eligible target pivots. -/
theorem exists_mem_injTuplesF_of_mem_pointTransporter (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {X : List (Vec n)} {X' : List (Vec n')} (hX : X.Nodup)
    (hX' : X'.Nodup) {rho2 rho2' s s' : ℚ} {ρ : ℝ} (hρ : ρ ^ 2 = rho2) (hρ' : ρ ^ 2 = rho2')
    (hsX : (s : ℝ) = threshold (X.map (realize b)).toFinset ρ)
    (hsX' : (s' : ℝ) = threshold (X'.map (realize b')).toFinset ρ) {zs : List (Vec n)}
    (hzs : ∀ z ∈ zs, z ∈ eligibleF G X rho2 s) (hnd : zs.Nodup)
    {u : SubIso (span ℝ ((X.map (realize b)).toFinset : Set E))
      (span ℝ ((X'.map (realize b')).toFinset : Set E))}
    (hu : u ∈ pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) :
    ∃ ws ∈ injTuplesF zs.length (eligibleF G' X' rho2' s'),
      (zs.map (realize b)).map u = ws.map (realize b') := by
  have hZ := toFinset_map_eligibleF hb hbli hρ hX hsX
  have hZ' := toFinset_map_eligibleF hb' hbli' hρ' hX' hsX'
  have hex : ∀ z, ∃ z' : Vec n', z ∈ zs →
      z' ∈ eligibleF G' X' rho2' s' ∧ realize b' z' = u (realize b z) := by
    intro z
    by_cases hz : z ∈ zs
    · have h1 : realize b z ∈ eligible (X.map (realize b)).toFinset ρ := by
        rw [← hZ]
        exact List.mem_toFinset.2 (List.mem_map_of_mem (hzs z hz))
      have h2 : u (realize b z) ∈ eligible (X'.map (realize b')).toFinset ρ := by
        rw [← image_eligible hu ρ]
        exact Finset.mem_image_of_mem _ h1
      rw [← hZ'] at h2
      obtain ⟨z', hz', he⟩ := List.mem_map.1 (List.mem_toFinset.1 h2)
      exact ⟨z', fun _ => ⟨hz', he⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose f hf using hex
  have hzX : ∀ z ∈ zs, realize b z ∈ span ℝ ((X.map (realize b)).toFinset : Set E) :=
    fun z hz => subset_span (Finset.mem_coe.2
      (List.mem_toFinset.2 (List.mem_map_of_mem (mem_eligibleF.1 (hzs z hz)).1)))
  refine ⟨zs.map f, (mem_injTuplesF (nodup_eligibleF hX' s')).2
    ⟨List.length_map _, ?_, ?_⟩, ?_⟩
  · refine hnd.map_on fun x hx y hy hxy => ?_
    have h1 : u (realize b x) = u (realize b y) := by
      rw [← (hf x hx).2, ← (hf y hy).2, hxy]
    exact realize_injective hbli (u.injOn (hzX x hx) (hzX y hy) h1)
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
    exact (hf z hz).1
  · rw [List.map_map, List.map_map]
    exact List.map_congr_left fun z hz => ((hf z hz).2).symm

/-- **Step 5 computes `Iso(X, X')` for any distinct eligible pivots** (Proposition 2, the Step 5
case: "Every isometry occurs at the tuple of its pivot images, regardless of how ties in (15) were
broken"). Let `b`, `b'` be independent families with Gram matrices `G`, `G'` in rational forms,
`X`, `X'` duplicate-free, `ρ² = rho2 = rho2'`, and equal thresholds `s_h(X) = s_h(X')` (the tests
of Step 1). If `zs` are distinct eligible pivots, the finite solver is correct at the executed
level comparisons and the lattice solver at the executed tuples, then `step5WithF … zs` is `none`
exactly when `Iso(X, X') = ∅`, and otherwise a valid compact coset with reference basis
`spanBasis H X` realizing `Iso(X, X')` on `⟨X⟩ → ⟨X'⟩`. -/
theorem step5WithF_spec (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    {S L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {rho2 rho2' : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) (hρ' : ρ ^ 2 = rho2') (hs : thresholdF G X rho2 = thresholdF G' X' rho2')
    {zs : List (Vec n)} (hnd : zs.Nodup)
    (hzs : ∀ z ∈ zs, z ∈ eligibleF G X rho2 (thresholdF G X rho2))
    (hS : ∀ q ∈ step5LevelTriplesF G G' X X' rho2 rho2' zs,
      ComputesTransporter b b' G G'
        ((step5SolverArgsF G G' X X' rho2 rho2' zs q).1.map (realize b)).toFinset
        ((step5SolverArgsF G G' X X' rho2 rho2' zs q).2.map (realize b')).toFinset
        (S (step5SolverArgsF G G' X X' rho2 rho2' zs q).1
          (step5SolverArgsF G G' X X' rho2 rho2' zs q).2))
    (hL : ∀ ws ∈ step5TuplesF F O H S G G' X X' rho2 rho2' zs,
      LatticeCallSpec G G' b b' L (step5LatticeArgsF H G G' X X' rho2 rho2' zs ws).1
        (step5LatticeArgsF H G G' X X' rho2 rho2' zs ws).2) :
    (step5WithF F O H S L G G' X X' rho2 rho2' zs = none ↔
        pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅) ∧
      ∀ C, step5WithF F O H S L G G' X X' rho2 rho2' zs = some C →
        C.Valid G G' ∧ List.ofFn C.src = spanBasis H X ∧
          C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
            (span ℝ ((X'.map (realize b')).toFinset : Set E))
            (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) := by
  have hsX : ((thresholdF G X rho2 : ℚ) : ℝ) = threshold (X.map (realize b)).toFinset ρ :=
    realize_thresholdF hb hbli hρ hX
  have hsX' : ((thresholdF G' X' rho2' : ℚ) : ℝ) = threshold (X'.map (realize b')).toFinset ρ :=
    realize_thresholdF hb' hbli' hρ' hX'
  have hzsX : ∀ z ∈ zs, z ∈ X := fun z hz => (mem_eligibleF.1 (hzs z hz)).1
  have hZ'nd := nodup_eligibleF (G := G') (rho2 := rho2') hX' (thresholdF G' X' rho2')
  -- every tuple of target pivots gives a correct coset `C_w`
  have htuple : ∀ ws ∈ injTuplesF zs.length (eligibleF G' X' rho2' (thresholdF G' X' rho2')),
      (tupleCosetF F O H L G G' X X' rho2 rho2' (thresholdF G X rho2) (thresholdF G' X' rho2')
          (step5MF F O H S G G' X X' rho2 rho2' zs) zs ws = none ↔
        pivotTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset
          (zs.map (realize b)) (ws.map (realize b')) = ∅) ∧
      ∀ C, tupleCosetF F O H L G G' X X' rho2 rho2' (thresholdF G X rho2)
          (thresholdF G' X' rho2') (step5MF F O H S G G' X X' rho2 rho2' zs) zs ws = some C →
        C.Valid G G' ∧ List.ofFn C.src = spanBasis H X ∧
          C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
            (span ℝ ((X'.map (realize b')).toFinset : Set E))
            (pivotTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset
              (zs.map (realize b)) (ws.map (realize b'))) := by
    intro ws hws
    obtain ⟨hlen, -, hsub⟩ := (mem_injTuplesF hZ'nd).1 hws
    refine tupleCosetF_spec F O H hQ hQ' hb hb' hbQ hbQ' hbli hbli' hρ hρ' hsX hsX' hzsX
      (fun w hw => (mem_eligibleF.1 (hsub w hw)).1) hlen (fun i => ?_) (fun hr hg => ?_)
    · -- the stored cosets realize (16)
      have hi : (i : ℕ) < ws.length := lt_of_lt_of_eq i.2 hlen.symm
      have hwi : ws.getD i 0 ∈ eligibleF G' X' rho2' (thresholdF G' X' rho2') := by
        rw [List.getD_eq_getElem _ _ hi]
        exact hsub _ (List.getElem_mem hi)
      have hgi : zs.getD i 0 = zs.get i := by
        rw [List.getD_eq_getElem _ _ i.2, List.get_eq_getElem]
      rw [step5MF, lookupCosetF_starTableF F O H S G G' X X' rho2 rho2' _ _ (List.get_mem zs i)
        hwi]
      refine optRealizes_starCosetF F O H hQ hQ' hb hb' hbQ hbQ' hbli hbli' hX hX' hρ hρ' hsX hsX'
        hs (zs.get i) (ws.getD i 0) fun htest a ha hlen' hform => ?_
      have hq : (i.1, ws.getD i 0, a) ∈ step5LevelTriplesF G G' X X' rho2 rho2' zs := by
        unfold step5LevelTriplesF
        refine List.mem_flatMap.2 ⟨i.1, List.mem_range.2 i.2, List.mem_flatMap.2
          ⟨ws.getD i 0, hwi, ?_⟩⟩
        rw [hgi, ite_eq_left htest]
        refine List.mem_filterMap.2 ⟨a, ha, ?_⟩
        rw [ite_eq_left hform]
      have h := hS _ hq
      simp only [step5SolverArgsF, hgi] at h
      exact h
    · -- the lattice call is made at an executed tuple
      refine hL ws (List.mem_filter.2 ⟨hws, ?_⟩)
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hr, hg⟩
  refine merge_spec_of_cover O hb hb' hbli hbli' (B := spanBasis H X) ?_ (fun C hC => ?_)
    (fun u hu => ?_)
  · rw [coe_toFinset_map_realize]
    exact latticeOf_spanBasis H b X
  · obtain ⟨ws, hws, hC⟩ := List.mem_filterMap.1 hC
    obtain ⟨hv, hB, hR⟩ := (htuple ws hws).2 C hC
    obtain ⟨hV, hV', hT⟩ := CosetF.realizes_iff.1 hR
    refine ⟨hv, hB, hV, hV', fun u hu => ?_⟩
    rw [← hT] at hu
    exact hu.1
  · obtain ⟨ws, hws, hmap⟩ := exists_mem_injTuplesF_of_mem_pointTransporter hb hb' hbli hbli' hX hX'
      hρ hρ' hsX hsX' hzs hnd hu
    have hne : tupleCosetF F O H L G G' X X' rho2 rho2' (thresholdF G X rho2)
        (thresholdF G' X' rho2') (step5MF F O H S G G' X X' rho2 rho2' zs) zs ws ≠ none := by
      intro h0
      have h1 := (htuple ws hws).1.1 h0
      have h2 : u ∈ pivotTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset
          (zs.map (realize b)) (ws.map (realize b')) := ⟨hu, hmap⟩
      rw [h1] at h2
      exact h2
    obtain ⟨C, hC⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨-, -, hR⟩ := (htuple ws hws).2 C hC
    obtain ⟨-, -, hT⟩ := CosetF.realizes_iff.1 hR
    refine ⟨C, List.mem_filterMap.2 ⟨ws, hws, hC⟩, ?_⟩
    rw [← hT]
    exact ⟨hu, hmap⟩

/-- **Step 5 of `Shell_D` computes `Iso(X, X')`** (Proposition 2, the Step 5 case, Eq. (19) and
the union in compact form). With the greedy pivots of Eq. (15) and under the hypotheses of
`step5WithF_spec` (no hypothesis on the pivots is needed: they are distinct eligible pivots by
construction, `greedyPivotsF_spec`), `step5F` is `none` exactly when `Iso(X, X') = ∅`, and
otherwise a valid compact coset with reference basis `spanBasis H X` realizing `Iso(X, X')`. -/
theorem step5F_spec (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    {S L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {rho2 rho2' : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) (hρ' : ρ ^ 2 = rho2') (hs : thresholdF G X rho2 = thresholdF G' X' rho2')
    (hS : ∀ q ∈ step5LevelTriplesF G G' X X' rho2 rho2' (greedyPivotsF G X rho2),
      ComputesTransporter b b' G G'
        ((step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).1.map
          (realize b)).toFinset
        ((step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).2.map
          (realize b')).toFinset
        (S (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).1
          (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).2))
    (hL : ∀ ws ∈ step5TuplesF F O H S G G' X X' rho2 rho2' (greedyPivotsF G X rho2),
      LatticeCallSpec G G' b b' L
        (step5LatticeArgsF H G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).1
        (step5LatticeArgsF H G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).2) :
    (step5F F O H S L G G' X X' rho2 rho2' = none ↔
        pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅) ∧
      ∀ C, step5F F O H S L G G' X X' rho2 rho2' = some C →
        C.Valid G G' ∧ List.ofFn C.src = spanBasis H X ∧
          C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
            (span ℝ ((X'.map (realize b')).toFinset : Set E))
            (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) :=
  step5WithF_spec F O H hQ hQ' hb hb' hbQ hbQ' hbli hbli' hX hX' hρ hρ' hs
    (greedyPivotsF_spec G X rho2).1 (greedyPivotsF_spec G X rho2).2 hS hL

end Main

/-! ### Step 5 in the Step 5 branch of `branchF` -/

section Branch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Step 5 in its branch.** If Steps 1–2 select Step 5, `branchF Fd H D G G' X X' rho2 rho2' =
.stars` (for duplicate-free `X`, `X'` and `ρ² = rho2`), then the tests of Step 1 give
`rho2 = rho2'` and equal thresholds, and with the solvers correct at the executed calls, `step5F`
computes `Iso(X, X')` (as in `step5F_spec`). -/
theorem step5F_spec_of_branchF_eq_stars (F : PointFilter) (O : MembershipOracle)
    (Fd : ShrunkSubspaceOracle) (H : HermiteOracle)
    {S L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {D : ℕ} {rho2 rho2' : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) (hbr : branchF Fd H D G G' X X' rho2 rho2' = .stars)
    (hS : ∀ q ∈ step5LevelTriplesF G G' X X' rho2 rho2' (greedyPivotsF G X rho2),
      ComputesTransporter b b' G G'
        ((step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).1.map
          (realize b)).toFinset
        ((step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).2.map
          (realize b')).toFinset
        (S (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).1
          (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).2))
    (hL : ∀ ws ∈ step5TuplesF F O H S G G' X X' rho2 rho2' (greedyPivotsF G X rho2),
      LatticeCallSpec G G' b b' L
        (step5LatticeArgsF H G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).1
        (step5LatticeArgsF H G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).2) :
    (step5F F O H S L G G' X X' rho2 rho2' = none ↔
        pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅) ∧
      ∀ C, step5F F O H S L G G' X X' rho2 rho2' = some C →
        C.Valid G G' ∧ List.ofFn C.src = spanBasis H X ∧
          C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
            (span ℝ ((X'.map (realize b')).toFinset : Set E))
            (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) := by
  have hne : branchF Fd H D G G' X X' rho2 rho2' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF Fd H D G G' X X' rho2 rho2').IsLeaf := by
    rw [hbr]
    exact id
  have hp := branchTestsPass_of_branchF hne hnl
  have hρ' : ρ ^ 2 = rho2' := by rw [hρ, hp.rho2_eq]
  exact step5F_spec F O H hQ hQ' hb hb' hbQ hbQ' hbli hbli' hX hX' hρ hρ' hp.thresholdF_eq hS hL

end Branch

/-! ### The greedy chain of Eq. (15) -/

section GreedyChain

variable {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 s : ℚ}

/-- The maximum of `f` over a nonempty list is attained and bounds `f`. -/
theorem listMaxF_spec {α : Type*} (f : α → ℕ) {Z : List α} (hZ : Z ≠ []) :
    (∃ y ∈ Z, f y = listMaxF f Z) ∧ ∀ y ∈ Z, f y ≤ listMaxF f Z := by
  have hne : Z.map f ≠ [] := by simpa using hZ
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 (mt List.max?_eq_none_iff.1 hne)
  obtain ⟨hmem, hle⟩ := List.max?_eq_some_iff.1 hm
  have hL : listMaxF f Z = m := by rw [listMaxF, hm, Option.getD_some]
  rw [hL]
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hmem
  exact ⟨⟨y, hy, rfl⟩, fun y' hy' => hle _ (List.mem_map_of_mem hy')⟩

/-- **The first maximizer**: it lies in the list, maximizes `f`, and every earlier element has a
strictly smaller value (the first index in input order among the maximizers, Eq. (15)). -/
theorem firstMaxF_spec {α : Type*} {f : α → ℕ} {Z : List α} {z : α}
    (h : firstMaxF f Z = some z) :
    z ∈ Z ∧ (∀ y ∈ Z, f y ≤ f z) ∧ ∃ l₁ l₂, Z = l₁ ++ z :: l₂ ∧ ∀ y ∈ l₁, f y < f z := by
  have h' : Z.find? (fun z => decide (f z = listMaxF f Z)) = some z := h
  have hz : z ∈ Z := List.mem_of_find?_eq_some h'
  have hfz : f z = listMaxF f Z := by
    have hp := List.find?_some h'
    simpa using hp
  have hmax := (listMaxF_spec f (List.ne_nil_of_mem hz)).2
  refine ⟨hz, fun y hy => hfz ▸ hmax y hy, ?_⟩
  obtain ⟨-, l₁, l₂, hZ, hl₁⟩ := List.find?_eq_some_iff_append.1 h'
  refine ⟨l₁, l₂, hZ, fun y hy => ?_⟩
  have hne : f y ≠ listMaxF f Z := by simpa using hl₁ y hy
  have hle := hmax y (by rw [hZ]; exact List.mem_append_left _ hy)
  omega

/-- The first maximizer exists for a nonempty list. -/
theorem firstMaxF_eq_none {α : Type*} {f : α → ℕ} {Z : List α} (h : firstMaxF f Z = none) :
    Z = [] := by
  by_contra hZ
  obtain ⟨y, hy, hfy⟩ := (listMaxF_spec f hZ).1
  exact List.find?_eq_none.1 h y hy (decide_eq_true hfy)

/-- The concatenated stars of an extended list of pivots. -/
theorem starsOfF_append_singleton (zs : List (Vec n)) (z : Vec n) :
    starsOfF G X rho2 s (zs ++ [z]) = starsOfF G X rho2 s zs ++ starF G X rho2 s z := by
  simp [starsOfF, List.flatMap_append]

/-- `dim T ≤ dim ⟨X⟩` for pivots in `X`. -/
theorem rankF_starsOfF_le {zs : List (Vec n)} (hzs : ∀ z ∈ zs, z ∈ X) :
    rankF (starsOfF G X rho2 s zs) ≤ rankF X := by
  refine rankF_le_of_subset fun x hx => ?_
  obtain ⟨z, hz, hx⟩ := List.mem_flatMap.1 hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hzs _ hz
  · exact (mem_neighborsF.1 hx).1

/-- **The greedy chain, invariant form.** From pivots `zs ⊆ X` with `d < dim T(zs) + fuel` and
`dim ⟨X⟩ ≤ d`, the chain appends pivots `ext`; each appended pivot is the first maximizer (in input
order) of `dim (T + U_z)` over the eligible pivots, chosen while `2 dim T < d`, and strictly
enlarges `T`; at the end either `d ≤ 2 dim T` or no eligible star enlarges `T`. -/
theorem greedyAuxF_chain {d : ℕ} (hd : rankF X ≤ d) :
    ∀ (fuel : ℕ) (zs : List (Vec n)), (∀ z ∈ zs, z ∈ X) →
      d < rankF (starsOfF G X rho2 s zs) + fuel →
      ∃ ext, greedyAuxF G X rho2 s d fuel zs = zs ++ ext ∧
        (∀ j, j < (zs ++ ext).length → zs.length ≤ j →
          firstMaxF (greedyGainF G X rho2 s ((zs ++ ext).take j)) (eligibleF G X rho2 s) =
            some ((zs ++ ext).getD j 0) ∧
          2 * rankF (starsOfF G X rho2 s ((zs ++ ext).take j)) < d ∧
          rankF (starsOfF G X rho2 s ((zs ++ ext).take j)) <
            greedyGainF G X rho2 s ((zs ++ ext).take j) ((zs ++ ext).getD j 0)) ∧
        (d ≤ 2 * rankF (starsOfF G X rho2 s (zs ++ ext)) ∨
          ∀ z ∈ eligibleF G X rho2 s,
            greedyGainF G X rho2 s (zs ++ ext) z ≤ rankF (starsOfF G X rho2 s (zs ++ ext))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro zs hzs hinv
    have := rankF_starsOfF_le (G := G) (rho2 := rho2) (s := s) hzs
    omega
  | succ fuel ih =>
    intro zs hzs hinv
    unfold greedyAuxF
    split_ifs with hstop
    · refine ⟨[], (List.append_nil zs).symm, fun j hj hj' => ?_, Or.inl (by rwa [List.append_nil])⟩
      exfalso
      simp only [List.append_nil] at hj
      omega
    · split
      · rename_i hnone
        refine ⟨[], (List.append_nil zs).symm, fun j hj hj' => ?_, Or.inr ?_⟩
        · exfalso
          simp only [List.append_nil] at hj
          omega
        · rw [firstMaxF_eq_none hnone]
          exact fun z hz => absurd hz List.not_mem_nil
      · rename_i z hz
        obtain ⟨hzZ, hzmax, -⟩ := firstMaxF_spec hz
        split_ifs with hgain
        · have hzX : z ∈ X := (mem_eligibleF.1 hzZ).1
          have hinv' : d < rankF (starsOfF G X rho2 s (zs ++ [z])) + fuel := by
            rw [starsOfF_append_singleton]
            unfold greedyGainF at hgain
            omega
          obtain ⟨ext, he, hstep, hend⟩ := ih (zs ++ [z]) (fun y hy => by
            rcases List.mem_append.1 hy with hy | hy
            · exact hzs y hy
            · rw [List.mem_singleton.1 hy]
              exact hzX) hinv'
          have hassoc : zs ++ [z] ++ ext = zs ++ (z :: ext) := by simp
          rw [hassoc] at hstep hend
          refine ⟨z :: ext, he.trans hassoc, fun j hj hj' => ?_, hend⟩
          rcases Nat.eq_or_lt_of_le hj' with hjz | hjz
          · subst hjz
            have htake : (zs ++ z :: ext).take zs.length = zs := List.take_left' rfl
            have hget : (zs ++ z :: ext).getD zs.length 0 = z := by
              rw [List.getD_eq_getElem _ _ hj, List.getElem_append_right (le_refl _)]
              simp
            rw [htake, hget]
            exact ⟨hz, by omega, hgain⟩
          · exact hstep j hj (by simp; omega)
        · refine ⟨[], (List.append_nil zs).symm, fun j hj hj' => ?_, Or.inr ?_⟩
          · exfalso
            simp only [List.append_nil] at hj
            omega
          · rw [List.append_nil]
            exact fun y hy => (hzmax y hy).trans (not_lt.1 hgain)

/-- **The greedy pivots follow Eq. (15).** With `d = dim ⟨X⟩` and `T_j` spanned by the stars of
the first `j` pivots: for every `j < k` the pivot `z_{j+1}` is the first eligible pivot, in input
order, among the maximizers of `dim (T_j + U_z)`, it is chosen while `2 dim T_j < d`, and it
strictly enlarges `T_j`; at the stopping index `k`, either `d ≤ 2 dim T_k` or no eligible star
enlarges `T_k` (under the second alternative of Lemma 7, `δ = 0`, the latter forces `d ≤ 2 dim T_k`
as well, by `exists_le_finrank_sup_sub`, when the stars are nonzero). -/
theorem greedyPivotsF_chain (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 : ℚ) :
    (∀ j (hj : j < (greedyPivotsF G X rho2).length),
      firstMaxF (greedyGainF G X rho2 (thresholdF G X rho2) ((greedyPivotsF G X rho2).take j))
          (eligibleF G X rho2 (thresholdF G X rho2)) = some (greedyPivotsF G X rho2)[j] ∧
        2 * rankF (starsOfF G X rho2 (thresholdF G X rho2) ((greedyPivotsF G X rho2).take j)) <
          rankF X ∧
        rankF (starsOfF G X rho2 (thresholdF G X rho2) ((greedyPivotsF G X rho2).take j)) <
          greedyGainF G X rho2 (thresholdF G X rho2) ((greedyPivotsF G X rho2).take j)
            (greedyPivotsF G X rho2)[j]) ∧
      (rankF X ≤ 2 * rankF (starsOfF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2)) ∨
        ∀ z ∈ eligibleF G X rho2 (thresholdF G X rho2),
          greedyGainF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2) z ≤
            rankF (starsOfF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2))) := by
  obtain ⟨ext, he, hstep, hend⟩ := greedyAuxF_chain (G := G) (X := X) (rho2 := rho2)
    (s := thresholdF G X rho2) (le_refl (rankF X)) (rankF X + 1) []
    (fun z hz => absurd hz List.not_mem_nil) (by omega)
  have he' : greedyPivotsF G X rho2 = ext := by
    rw [greedyPivotsF, he, List.nil_append]
  rw [he']
  refine ⟨fun j hj => ?_, by simpa using hend⟩
  have h := hstep j (by simpa using hj) (Nat.zero_le _)
  simp only [List.nil_append] at h
  rw [List.getD_eq_getElem _ _ hj] at h
  exact h

end GreedyChain

/-! ### The executed calls and the potential call tree (Lemma 19) -/

section Calls

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

private theorem step5_subperm_map {α β : Type*} (f : α → β) {l₁ l₂ : List α}
    (h : l₁.Subperm l₂) : (l₁.map f).Subperm (l₂.map f) := by
  obtain ⟨l, hp, hs⟩ := h
  exact ⟨l.map f, hp.map f, hs.map f⟩

private theorem step5_subperm_flatMap {α β : Type*} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).Subperm (g a)) → (l.flatMap f).Subperm (l.flatMap g)
  | [], _ => List.Subperm.refl _
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a List.mem_cons_self).append
      (step5_subperm_flatMap fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem step5_filterMap_ite_sublist {α β : Type*} (c : α → Prop) [DecidablePred c]
    (f : α → β) : ∀ l : List α,
      (l.filterMap fun a => if c a then some (f a) else none).Sublist (l.map f)
  | [] => List.Sublist.slnil
  | a :: l => by
    by_cases hc : c a
    · simp only [List.filterMap_cons, hc, ite_true, List.map_cons]
      exact (step5_filterMap_ite_sublist c f l).cons_cons _
    · simp only [List.filterMap_cons, hc, ite_false, List.map_cons]
      exact (step5_filterMap_ite_sublist c f l).cons _

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The realized target pivots list the Layer-2 eligible pivots, up to order. -/
theorem perm_map_eligibleF (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli' : LinearIndependent ℝ b') {X' : List (Vec n')} (hX' : X'.Nodup) {rho2' : ℚ} {ρ : ℝ}
    (hρ' : ρ ^ 2 = rho2') :
    ((eligibleF G' X' rho2' (thresholdF G' X' rho2')).map (realize b')).Perm
      (eligible (X'.map (realize b')).toFinset ρ).toList := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact (nodup_eligibleF hX' _).map (realize_injective hbli')
  · exact Finset.nodup_toList _
  · rw [Finset.toList_toFinset, toFinset_map_eligibleF hb' hbli' hρ' hX'
      (realize_thresholdF hb' hbli' hρ' hX')]

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The realized levels of a pivot list the Layer-2 levels, up to order. -/
theorem perm_map_levelValuesF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {X : List (Vec n)} (hX : X.Nodup) {rho2 : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) (z : Vec n) :
    ((levelValuesF G X rho2 (thresholdF G X rho2) z).map fun a : ℚ => (a : ℝ)).Perm
      (levelValues (X.map (realize b)).toFinset ρ (realize b z)).toList := by
  have hN := toFinset_map_neighborsF hb hbli hρ X (thresholdF G X rho2) z
  rw [realize_thresholdF hb hbli hρ hX] at hN
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact (nodup_levelValuesF _ z).map Rat.cast_injective
  · exact Finset.nodup_toList _
  · rw [Finset.toList_toFinset]
    ext x
    simp only [List.mem_toFinset, List.mem_map, levelValues, Finset.mem_image, levelValuesF,
      List.mem_dedup]
    constructor
    · rintro ⟨a, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨realize b y, ?_, (realize_corrF hb hρ z y).symm⟩
      rw [← hN]
      exact List.mem_toFinset.2 (List.mem_map_of_mem hy)
    · rintro ⟨y', hy', rfl⟩
      rw [← hN] at hy'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy')
      exact ⟨corrF G rho2 z y, ⟨y, hy, rfl⟩, realize_corrF hb hρ z y⟩

/-- The executed level comparisons concern pivot indices `i < k`. -/
theorem fst_lt_of_mem_step5LevelTriplesF {X : List (Vec n)} {X' : List (Vec n')} {rho2 rho2' : ℚ}
    {zs : List (Vec n)} {q : ℕ × Vec n' × ℚ} (hq : q ∈ step5LevelTriplesF G G' X X' rho2 rho2' zs) :
    q.1 < zs.length := by
  unfold step5LevelTriplesF at hq
  obtain ⟨i, hi, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨z', -, hq⟩ := List.mem_flatMap.1 hq
  split_ifs at hq
  · obtain ⟨a, -, ha⟩ := List.mem_filterMap.1 hq
    split_ifs at ha
    cases ha
    exact List.mem_range.1 hi
  · exact absurd hq List.not_mem_nil

omit [FiniteDimensional ℝ E] [IsScalarTower ℚ ℝ E] in
/-- **The executed level comparisons are among the potential ones** (Lemma 19: "early rejections
only remove calls"). If the potential tree's greedy pivots are the realized Level-F pivots
(`hk`, `hpiv`), the realized triples `(i, z', a)` of the executed level comparisons form a
sub-multiset of `levelTriples`. -/
theorem subperm_step5LevelTriplesF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {X : List (Vec n)} {X' : List (Vec n')} (hX : X.Nodup)
    (hX' : X'.Nodup) {rho2 rho2' : ℚ} {ρ : ℝ} (hρ : ρ ^ 2 = rho2) (hρ' : ρ ^ 2 = rho2')
    {zs : List (Vec n)} (hk : pivotCount (X.map (realize b)).toFinset ρ = zs.length)
    (hpiv : ∀ i < zs.length, pivot (X.map (realize b)).toFinset ρ i = realize b (zs.getD i 0)) :
    ((step5LevelTriplesF G G' X X' rho2 rho2' zs).map fun q =>
        (q.1, realize b' q.2.1, (q.2.2 : ℝ))).Subperm
      (levelTriples (X.map (realize b)).toFinset ρ (X'.map (realize b')).toFinset ρ) := by
  unfold step5LevelTriplesF levelTriples
  rw [hk, List.map_flatMap]
  refine step5_subperm_flatMap fun i hi => ?_
  have hi' := List.mem_range.1 hi
  rw [List.map_flatMap, hpiv i hi']
  have hsub : ((eligibleF G' X' rho2' (thresholdF G' X' rho2')).flatMap fun z' =>
      (if levelTestF G G' X X' rho2 rho2' (thresholdF G X rho2) (thresholdF G' X' rho2')
          (zs.getD i 0) z' then
        (levelValuesF G X rho2 (thresholdF G X rho2) (zs.getD i 0)).filterMap fun a =>
          if form G (centerF G (levelF G X rho2 a (zs.getD i 0)))
              (centerF G (levelF G X rho2 a (zs.getD i 0))) =
            form G' (centerF G' (levelF G' X' rho2' a z')) (centerF G' (levelF G' X' rho2' a z'))
          then some (i, z', a) else none
      else []).map fun q => (q.1, realize b' q.2.1, (q.2.2 : ℝ))).Sublist
      ((eligibleF G' X' rho2' (thresholdF G' X' rho2')).flatMap fun z' =>
        (levelValuesF G X rho2 (thresholdF G X rho2) (zs.getD i 0)).map fun a : ℚ =>
          (i, realize b' z', (a : ℝ))) := by
    refine List.Sublist.flatMap_right _ fun z' _ => ?_
    split_ifs
    · have h := step5_filterMap_ite_sublist (fun a => form G (centerF G (levelF G X rho2 a
        (zs.getD i 0))) (centerF G (levelF G X rho2 a (zs.getD i 0))) =
          form G' (centerF G' (levelF G' X' rho2' a z')) (centerF G' (levelF G' X' rho2' a z')))
        (fun a => (i, z', a)) (levelValuesF G X rho2 (thresholdF G X rho2) (zs.getD i 0))
      have h2 := h.map fun q : ℕ × Vec n' × ℚ => (q.1, realize b' q.2.1, (q.2.2 : ℝ))
      rw [List.map_map] at h2
      exact h2
    · exact List.nil_sublist _
  refine hsub.subperm.trans (List.Perm.subperm ?_)
  have e : ((eligibleF G' X' rho2' (thresholdF G' X' rho2')).flatMap fun z' =>
      (levelValuesF G X rho2 (thresholdF G X rho2) (zs.getD i 0)).map fun a : ℚ =>
        (i, realize b' z', (a : ℝ))) =
      ((eligibleF G' X' rho2' (thresholdF G' X' rho2')).map (realize b')).flatMap fun z'' =>
        ((levelValuesF G X rho2 (thresholdF G X rho2) (zs.getD i 0)).map
          fun a : ℚ => (a : ℝ)).map fun a => (i, z'', a) := by
    rw [List.flatMap_map]
    congr 1
    funext z'
    rw [List.map_map]
    rfl
  rw [e]
  exact (List.Perm.flatMap_right _ (perm_map_eligibleF hb' hbli' hX' hρ')).trans
    (List.Perm.flatMap_left _ fun z'' _ => (perm_map_levelValuesF hb hbli hX hρ _).map _)

omit [IsScalarTower ℚ ℝ E] in
/-- **The executed level comparisons as children of the potential tree.** Under `hk`, `hpiv`,
the potential subtrees of the realized executed level comparisons (`R_D` on
`(F_{zᵢ,a}, F'_{z',a})`, i.e. the finite trees of the centered levels) form a sub-multiset of the
level children of the Step 5 node of `finiteTree`. -/
theorem subperm_step5LevelChildren (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {X : List (Vec n)} {X' : List (Vec n')} (hX : X.Nodup)
    (hX' : X'.Nodup) {rho2 rho2' : ℚ} {ρ : ℝ} (hρ : ρ ^ 2 = rho2) (hρ' : ρ ^ 2 = rho2')
    {zs : List (Vec n)} (hk : pivotCount (X.map (realize b)).toFinset ρ = zs.length)
    (hpiv : ∀ i < zs.length, pivot (X.map (realize b)).toFinset ρ i = realize b (zs.getD i 0))
    (m D : ℕ) :
    ((step5LevelTriplesF G G' X X' rho2 rho2' zs).map fun q => (EdgeKind.level, finiteTree m D
        (centered (level (X.map (realize b)).toFinset ρ q.2.2 (realize b (zs.getD q.1 0))))
        (centeredRadius (level (X.map (realize b)).toFinset ρ q.2.2 (realize b (zs.getD q.1 0))) ρ)
        (centered (level (X'.map (realize b')).toFinset ρ q.2.2 (realize b' q.2.1)))
        (centeredRadius (level (X'.map (realize b')).toFinset ρ q.2.2 (realize b' q.2.1))
          ρ))).Subperm
      ((levelTriples (X.map (realize b)).toFinset ρ (X'.map (realize b')).toFinset ρ).map fun q =>
        (EdgeKind.level, finiteTree m D
          (centered (level (X.map (realize b)).toFinset ρ q.2.2
            (pivot (X.map (realize b)).toFinset ρ q.1)))
          (centeredRadius (level (X.map (realize b)).toFinset ρ q.2.2
            (pivot (X.map (realize b)).toFinset ρ q.1)) ρ)
          (centered (level (X'.map (realize b')).toFinset ρ q.2.2 q.2.1))
          (centeredRadius (level (X'.map (realize b')).toFinset ρ q.2.2 q.2.1) ρ))) := by
  have h := step5_subperm_map (fun q : ℕ × E × ℝ => (EdgeKind.level, finiteTree m D
      (centered (level (X.map (realize b)).toFinset ρ q.2.2
        (pivot (X.map (realize b)).toFinset ρ q.1)))
      (centeredRadius (level (X.map (realize b)).toFinset ρ q.2.2
        (pivot (X.map (realize b)).toFinset ρ q.1)) ρ)
      (centered (level (X'.map (realize b')).toFinset ρ q.2.2 q.2.1))
      (centeredRadius (level (X'.map (realize b')).toFinset ρ q.2.2 q.2.1) ρ)))
    (subperm_step5LevelTriplesF hb hb' hbli hbli' hX hX' hρ hρ' hk hpiv)
  rw [List.map_map] at h
  refine (List.map_congr_left fun q hq => ?_).symm ▸ h
  simp only [Function.comp_apply, hpiv q.1 (fst_lt_of_mem_step5LevelTriplesF hq)]

/-- **The arguments of an executed level comparison, realized**: the realized centered levels. -/
theorem toFinset_map_step5SolverArgsF (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {X : List (Vec n)} {X' : List (Vec n')} {rho2 rho2' : ℚ}
    {ρ : ℝ} (hρ : ρ ^ 2 = rho2) (hρ' : ρ ^ 2 = rho2') (zs : List (Vec n)) (q : ℕ × Vec n' × ℚ) :
    ((step5SolverArgsF G G' X X' rho2 rho2' zs q).1.map (realize b)).toFinset =
        centered (level (X.map (realize b)).toFinset ρ q.2.2 (realize b (zs.getD q.1 0))) ∧
      ((step5SolverArgsF G G' X X' rho2 rho2' zs q).2.map (realize b')).toFinset =
        centered (level (X'.map (realize b')).toFinset ρ q.2.2 (realize b' q.2.1)) := by
  refine ⟨?_, ?_⟩
  · rw [step5SolverArgsF, toFinset_map_centeredF hQ hb hbQ, toFinset_map_levelF hb hbli hρ]
  · rw [step5SolverArgsF, toFinset_map_centeredF hQ' hb' hbQ', toFinset_map_levelF hb' hbli' hρ']

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The ordered tuples of distinct eligible target pivots, realized, list the embeddings
`Fin k ↪ Z'` of the potential tree (`starTuples`), up to order. -/
theorem perm_map_injTuplesF (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli' : LinearIndependent ℝ b') {X' : List (Vec n')} (hX' : X'.Nodup) {rho2' : ℚ} {ρ : ℝ}
    (hρ' : ρ ^ 2 = rho2') (k : ℕ) :
    ((injTuplesF k (eligibleF G' X' rho2' (thresholdF G' X' rho2'))).map
        fun ws (i : Fin k) => realize b' (ws.getD i 0)).Perm
      ((starTuples k (X'.map (realize b')).toFinset ρ).map
        fun w (i : Fin k) => ((w i : eligible (X'.map (realize b')).toFinset ρ) : E)) := by
  classical
  have hZnd := nodup_eligibleF (G := G') (rho2 := rho2') hX' (thresholdF G' X' rho2')
  have hZ := toFinset_map_eligibleF hb' hbli' hρ' hX' (realize_thresholdF hb' hbli' hρ' hX')
  apply List.perm_of_nodup_nodup_toFinset_eq
  · refine (nodup_injTuplesF hZnd).map_on fun ws₁ h₁ ws₂ h₂ he => ?_
    obtain ⟨hl₁, -, -⟩ := (mem_injTuplesF hZnd).1 h₁
    obtain ⟨hl₂, -, -⟩ := (mem_injTuplesF hZnd).1 h₂
    refine List.ext_getElem (hl₁.trans hl₂.symm) fun i hi₁ hi₂ => ?_
    have h := congrFun he ⟨i, hl₁ ▸ hi₁⟩
    simp only [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at h
    exact realize_injective hbli' h
  · refine (Finset.nodup_toList _).map fun w₁ w₂ he => ?_
    ext i
    exact congrFun he i
  · ext f
    simp only [List.mem_toFinset, List.mem_map, starTuples, Finset.mem_toList, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨ws, hws, rfl⟩
      obtain ⟨hl, hnd, hsub⟩ := (mem_injTuplesF hZnd).1 hws
      have hmem : ∀ i : Fin k,
          realize b' (ws.getD i 0) ∈ eligible (X'.map (realize b')).toFinset ρ := by
        intro i
        rw [← hZ]
        refine List.mem_toFinset.2 (List.mem_map_of_mem (hsub _ ?_))
        rw [List.getD_eq_getElem _ _ (hl ▸ i.2)]
        exact List.getElem_mem _
      refine ⟨⟨fun i => ⟨_, hmem i⟩, fun i j hij => ?_⟩, rfl⟩
      have h := realize_injective hbli' (congrArg Subtype.val hij)
      rw [List.getD_eq_getElem _ _ (hl ▸ i.2), List.getD_eq_getElem _ _ (hl ▸ j.2)] at h
      exact Fin.ext ((hnd.getElem_inj_iff).1 h)
    · rintro ⟨w, rfl⟩
      have key : ∀ y : E, y ∈ eligible (X'.map (realize b')).toFinset ρ →
          y ∈ ((eligibleF G' X' rho2' (thresholdF G' X' rho2')).map (realize b')).toFinset :=
        fun y hy => hZ ▸ hy
      have hex : ∀ i : Fin k, ∃ z' ∈ eligibleF G' X' rho2' (thresholdF G' X' rho2'),
          realize b' z' = (w i : E) := fun i =>
        List.mem_map.1 (List.mem_toFinset.1 (key _ (w i).2))
      choose g hg hge using hex
      refine ⟨List.ofFn g, (mem_injTuplesF hZnd).2 ⟨List.length_ofFn, List.nodup_ofFn.2
        fun i j hij => ?_, fun z' hz' => ?_⟩, ?_⟩
      · have h := congrArg (realize b') hij
        rw [hge, hge] at h
        exact w.injective (Subtype.ext h)
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz'
        exact hg i
      · funext i
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, hge]

/-- **The executed star lattice calls as children of the potential tree** (Lemma 19). If the
potential tree's greedy pivots are the realized Level-F pivots (`hk`, `hpiv`), the latticeTrees of
the realized executed calls `L_w = L(π_{U⊥} J, π_{U'⊥} J')` form a sub-multiset of the star
lattice children of the Step 5 node of `finiteTree` (one per tuple in `starTuples`). -/
theorem subperm_step5LatticeChildren (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {rho2 rho2' : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) (hρ' : ρ ^ 2 = rho2') {zs : List (Vec n)}
    (hk : pivotCount (X.map (realize b)).toFinset ρ = zs.length)
    (hpiv : ∀ i < zs.length, pivot (X.map (realize b)).toFinset ρ i = realize b (zs.getD i 0))
    (m : ℕ) :
    ((step5TuplesF F O H S G G' X X' rho2 rho2' zs).map fun ws => (EdgeKind.starLattice,
        latticeTree m (latticeOf b (step5LatticeArgsF H G G' X X' rho2 rho2' zs ws).1)
          (latticeOf b' (step5LatticeArgsF H G G' X X' rho2 rho2' zs ws).2))).Subperm
      ((starTuples (pivotCount (X.map (realize b)).toFinset ρ) (X'.map (realize b')).toFinset
          ρ).map fun w => (EdgeKind.starLattice, latticeTree m
        (projAway (starSpan (X.map (realize b)).toFinset ρ
            fun i : Fin (pivotCount (X.map (realize b)).toFinset ρ) =>
              pivot (X.map (realize b)).toFinset ρ i)
          (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E)))
        (projAway (starSpan (X'.map (realize b')).toFinset ρ fun i => (w i : E))
          (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E))))) := by
  have hZnd := nodup_eligibleF (G := G') (rho2 := rho2') hX' (thresholdF G' X' rho2')
  have hsX := realize_thresholdF hb hbli hρ hX
  have hsX' := realize_thresholdF hb' hbli' hρ' hX'
  -- the source star sum through the potential pivots
  have hpivspan : (starSpan (X.map (realize b)).toFinset ρ
      fun i : Fin zs.length => pivot (X.map (realize b)).toFinset ρ i) =
      starSpan (X.map (realize b)).toFinset ρ fun i : Fin zs.length => realize b (zs.getD i 0) := by
    congr 1
    funext i
    exact hpiv i i.2
  rw [hk, hpivspan]
  set Ψ : (Fin zs.length → E) → EdgeKind × CallTree := fun f => (EdgeKind.starLattice,
    latticeTree m (projAway (starSpan (X.map (realize b)).toFinset ρ
        fun i : Fin zs.length => realize b (zs.getD i 0))
      (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E)))
      (projAway (starSpan (X'.map (realize b')).toFinset ρ f)
        (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E)))) with hΨ
  -- the executed children through `Ψ`
  have hexec : ((step5TuplesF F O H S G G' X X' rho2 rho2' zs).map fun ws => (EdgeKind.starLattice,
      latticeTree m (latticeOf b (step5LatticeArgsF H G G' X X' rho2 rho2' zs ws).1)
        (latticeOf b' (step5LatticeArgsF H G G' X X' rho2 rho2' zs ws).2))) =
      ((step5TuplesF F O H S G G' X X' rho2 rho2' zs).map
        fun ws (i : Fin zs.length) => realize b' (ws.getD i 0)).map Ψ := by
    rw [List.map_map]
    refine List.map_congr_left fun ws hws => ?_
    obtain ⟨hws', -⟩ := List.mem_filter.1 hws
    obtain ⟨hl, -, -⟩ := (mem_injTuplesF hZnd).1 hws'
    simp only [Function.comp_apply, hΨ, step5LatticeArgsF]
    rw [latticeOf_projBasis H hQ hb hbQ, latticeOf_projBasis H hQ' hb' hbQ',
      span_realize_starsOfF hb hbli hρ X hsX zs rfl,
      span_realize_starsOfF hb' hbli' hρ' X' hsX' ws hl, latticeOf_spanBasis, latticeOf_spanBasis,
      latticeOf, latticeOf, coe_toFinset_map_realize, coe_toFinset_map_realize]
  have hpot : ((starTuples zs.length (X'.map (realize b')).toFinset ρ).map fun w => Ψ fun i =>
      ((w i : eligible (X'.map (realize b')).toFinset ρ) : E)) =
      ((starTuples zs.length (X'.map (realize b')).toFinset ρ).map
        fun w (i : Fin zs.length) => ((w i : eligible (X'.map (realize b')).toFinset ρ) : E)).map
          Ψ := by
    rw [List.map_map]
    rfl
  rw [hexec]
  refine (step5_subperm_map Ψ (((List.filter_sublist).map _).subperm.trans
    (perm_map_injTuplesF hb' hbli' hX' hρ' zs.length).subperm)).trans ?_
  rw [← hpot]

/-- **The executed recursive calls of Step 5 are among the children of the potential tree**
(Lemma 19, as in `exists_latticeTree_succ_eq_append`). In the Step 5 branch, if the greedy pivots
of the potential tree (`pivotCount`, `pivot`, defined with an arbitrary maximizer in
`Shell/Greedy.lean`) are the realized Level-F pivots (`hk`, `hpiv`), then the node
`finiteTree (m + 1) D Xr ρ X'r ρ` has children `L₁ ++ L₂` (level comparisons, star lattice calls)
such that the potential subtrees of the executed level comparisons form a sub-multiset of `L₁`
and the latticeTrees of the realized executed star lattice calls a sub-multiset of `L₂`. -/
theorem exists_finiteTree_succ_step5 (F : PointFilter) (O : MembershipOracle)
    (Fd : ShrunkSubspaceOracle) (H : HermiteOracle)
    (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {D : ℕ} {rho2 rho2' : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) (hbr : branchF Fd H D G G' X X' rho2 rho2' = .stars)
    (hk : pivotCount (X.map (realize b)).toFinset ρ = (greedyPivotsF G X rho2).length)
    (hpiv : ∀ i < (greedyPivotsF G X rho2).length,
      pivot (X.map (realize b)).toFinset ρ i = realize b ((greedyPivotsF G X rho2).getD i 0))
    (m : ℕ) :
    ∃ L₁ L₂ : List (EdgeKind × CallTree),
      finiteTree (m + 1) D (X.map (realize b)).toFinset ρ (X'.map (realize b')).toFinset ρ =
        .finite D (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)))
          (X.map (realize b)).toFinset.card (threshold (X.map (realize b)).toFinset ρ)
          (pivotCount (X.map (realize b)).toFinset ρ) (L₁ ++ L₂) ∧
      ((step5LevelTriplesF G G' X X' rho2 rho2' (greedyPivotsF G X rho2)).map fun q =>
          (EdgeKind.level, finiteTree m D
            (centered (level (X.map (realize b)).toFinset ρ q.2.2
              (realize b ((greedyPivotsF G X rho2).getD q.1 0))))
            (centeredRadius (level (X.map (realize b)).toFinset ρ q.2.2
              (realize b ((greedyPivotsF G X rho2).getD q.1 0))) ρ)
            (centered (level (X'.map (realize b')).toFinset ρ q.2.2 (realize b' q.2.1)))
            (centeredRadius (level (X'.map (realize b')).toFinset ρ q.2.2 (realize b' q.2.1))
              ρ))).Subperm L₁ ∧
      ((step5TuplesF F O H S G G' X X' rho2 rho2' (greedyPivotsF G X rho2)).map fun ws =>
          (EdgeKind.starLattice, latticeTree m
            (latticeOf b (step5LatticeArgsF H G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).1)
            (latticeOf b'
              (step5LatticeArgsF H G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).2))).Subperm
        L₂ := by
  have hne : branchF Fd H D G G' X X' rho2 rho2' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF Fd H D G G' X X' rho2 rho2').IsLeaf := by
    rw [hbr]
    exact id
  have hp := branchTestsPass_of_branchF hne hnl
  have hρ' : ρ ^ 2 = rho2' := by rw [hρ, hp.rho2_eq]
  exact ⟨_, _, finiteTree_succ_of_branchF_eq_stars hb hbli hbli' hX hX' hρ hbr m,
    subperm_step5LevelChildren hb hb' hbli hbli' hX hX' hρ hρ' hk hpiv m D,
    subperm_step5LatticeChildren F O H S hQ hQ' hb hb' hbQ hbQ' hbli hbli' hX hX' hρ hρ' hk hpiv m⟩

end Calls

/-! ### The greedy chain, realized -/

section GreedyRealized

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  {b : Fin n → E} {G : Matrix (Fin n) (Fin n) ℚ} {rho2 s : ℚ} {ρ : ℝ}

/-- **`d = dim ⟨X⟩`, realized.** -/
theorem rankF_eq_finrank_span (hbli : LinearIndependent ℝ b) (X : List (Vec n)) :
    rankF X = Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) := by
  rw [rankF_eq_finrank hbli, coe_toFinset_map_realize]

/-- **`dim T`, realized**: the rank of the concatenated stars of pivots `zs` is the real dimension
of the star sum `Σᵢ U_{zᵢ}` of the realized pivots. -/
theorem rankF_starsOfF_eq_finrank (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2) (X : List (Vec n))
    (hs : (s : ℝ) = threshold (X.map (realize b)).toFinset ρ) (zs : List (Vec n)) :
    rankF (starsOfF G X rho2 s zs) = Module.finrank ℝ (starSpan (X.map (realize b)).toFinset ρ
      fun i : Fin zs.length => realize b (zs.getD i 0)) := by
  rw [rankF_eq_finrank hbli, span_realize_starsOfF hb hbli hρ X hs zs rfl]

/-- **The objective of Eq. (15), realized**: `greedyGainF zs z = dim (T + U_z)` for the star sum
`T` of the realized pivots `zs` and the star span `U_z` of the realized `z`. -/
theorem greedyGainF_eq_finrank (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2) (X : List (Vec n))
    (hs : (s : ℝ) = threshold (X.map (realize b)).toFinset ρ) (zs : List (Vec n)) (z : Vec n) :
    greedyGainF G X rho2 s zs z = Module.finrank ℝ ↥((starSpan (X.map (realize b)).toFinset ρ
      fun i : Fin zs.length => realize b (zs.getD i 0)) ⊔
        span ℝ (SingleExponentialLIP.star (X.map (realize b)).toFinset ρ (realize b z) :
          Set E)) := by
  have e : {x | x ∈ starsOfF G X rho2 s zs ++ starF G X rho2 s z} =
      {x | x ∈ starsOfF G X rho2 s zs} ∪ {x | x ∈ starF G X rho2 s z} :=
    Set.ext fun x => List.mem_append
  rw [greedyGainF, rankF_eq_finrank hbli, e, Set.image_union, span_union,
    image_realize_starF hb hbli hρ X hs z, span_realize_starsOfF hb hbli hρ X hs zs rfl]

end GreedyRealized


/-! ### The stopping rule in the Step 5 branch (Lemma 7) -/

section GreedyStop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℚ E]
  [IsScalarTower ℚ ℝ E] [DecidableEq E] {b : Fin n → E} {G : Matrix (Fin n) (Fin n) ℚ}

omit [DecidableEq E] in
/-- `dim_ℚ ⟨realized L⟩_ℚ = rankF L`. -/
theorem finrank_span_rat_realize (hbli : LinearIndependent ℝ b) (L : List (Vec n)) :
    Module.finrank ℚ (span ℚ (realize b '' {x | x ∈ L})) = rankF L := by
  have e : span ℚ (realize b '' {x | x ∈ L}) = (span ℚ {x | x ∈ L}).map (realizeRat b) := by
    rw [Submodule.map_span]
    rfl
  rw [rankF_eq_finrank_rat, e,
    ← (Submodule.equivMapOfInjective (realizeRat b) (realize_injective hbli) _).finrank_eq]

/-- **The stopping rule of Eq. (15) in the Step 5 branch.** If the objective of Lemma 7 vanishes
on the rational stars (`δ = 0`, the condition of Step 5) and the stars do not all vanish
(`R > 0`), the greedy chain stops with `d ≤ 2 dim T_k`: the guard of `greedyAuxF` never fires, by
the second alternative of Lemma 7 (`exists_le_finrank_sup_sub`). With `greedyPivotsF_chain`, the
pivots are then exactly those of Eq. (15) (first maximizers in input order, until
`dim T_j ≥ d/2`). -/
theorem le_two_mul_rankF_greedyPivotsF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {X : List (Vec n)} (hX : X.Nodup) {rho2 : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) [Nonempty (eligible (X.map (realize b)).toFinset ρ)]
    (h0 : dichotomyMax (ratStar (X.map (realize b)).toFinset ρ) = 0)
    (hR : 0 < totalRank (ratStar (X.map (realize b)).toFinset ρ)) :
    rankF X ≤ 2 * rankF (starsOfF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2)) := by
  obtain ⟨-, hend⟩ := greedyPivotsF_chain G X rho2
  rcases hend with h | hguard
  · exact h
  by_contra hlt
  rw [not_le] at hlt
  have hs := realize_thresholdF hb hbli hρ hX
  have hzsZ := (greedyPivotsF_spec G X rho2).2
  -- `T` and `⟨X⟩_ℚ`
  have hTW : span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2)
      (greedyPivotsF G X rho2)}) ≤ span ℚ ((X.map (realize b)).toFinset : Set E) := by
    rw [coe_toFinset_map_realize]
    refine span_mono (Set.image_mono fun x hx => ?_)
    obtain ⟨z, hz, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (mem_eligibleF.1 (hzsZ _ hz)).1
    · exact (mem_neighborsF.1 hx).1
  have hT'map : (Submodule.comap (span ℚ ((X.map (realize b)).toFinset : Set E)).subtype
      (span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2)
        (greedyPivotsF G X rho2)}))).map
        (span ℚ ((X.map (realize b)).toFinset : Set E)).subtype =
      span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2)
        (greedyPivotsF G X rho2)}) := by
    rw [Submodule.map_comap_subtype, inf_eq_right.2 hTW]
  have hfT : Module.finrank ℚ (Submodule.comap
      (span ℚ ((X.map (realize b)).toFinset : Set E)).subtype
      (span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2)
        (greedyPivotsF G X rho2)}))) =
      rankF (starsOfF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2)) := by
    rw [← Submodule.finrank_map_subtype_eq, hT'map, finrank_span_rat_realize hbli]
  have hfW : Module.finrank ℚ (span ℚ ((X.map (realize b)).toFinset : Set E)) = rankF X := by
    rw [coe_toFinset_map_realize, finrank_span_rat_realize hbli]
  obtain ⟨i₀, hi₀⟩ := exists_le_finrank_sup_sub (ratStar (X.map (realize b)).toFinset ρ) h0
    (Submodule.comap (span ℚ ((X.map (realize b)).toFinset : Set E)).subtype
      (span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2)
        (greedyPivotsF G X rho2)}))) (by rw [hfT, hfW]; exact hlt)
  obtain ⟨y, hy⟩ := i₀
  have hy' : y ∈ ((eligibleF G X rho2 (thresholdF G X rho2)).map (realize b)).toFinset := by
    rw [toFinset_map_eligibleF hb hbli hρ hX hs]
    exact hy
  obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy')
  have hz₀X : realize b z₀ ∈ (X.map (realize b)).toFinset :=
    List.mem_toFinset.2 (List.mem_map_of_mem (mem_eligibleF.1 hz₀).1)
  have hstarW : span ℚ (SingleExponentialLIP.star (X.map (realize b)).toFinset ρ (realize b z₀) :
      Set E) ≤ span ℚ ((X.map (realize b)).toFinset : Set E) :=
    span_mono (Finset.coe_subset.2 (star_subset hz₀X))
  have hsup : Module.finrank ℚ ↥(Submodule.comap
      (span ℚ ((X.map (realize b)).toFinset : Set E)).subtype
      (span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2)
        (greedyPivotsF G X rho2)})) ⊔
      ratStar (X.map (realize b)).toFinset ρ ⟨realize b z₀, hy⟩) =
      greedyGainF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2) z₀ := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_sup, hT'map, ratStar,
      Submodule.map_comap_subtype, inf_eq_right.2 hstarW, greedyGainF,
      ← finrank_span_rat_realize hbli]
    have e : {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2) ++
        starF G X rho2 (thresholdF G X rho2) z₀} =
        {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2)} ∪
          {x | x ∈ starF G X rho2 (thresholdF G X rho2) z₀} :=
      Set.ext fun x => List.mem_append
    rw [e, Set.image_union, span_union, image_realize_starF hb hbli hρ X hs z₀]
  have hpos := totalRank_div_pos (ratStar (X.map (realize b)).toFinset ρ) hR
  rw [hfT, hsup] at hi₀
  have hlt2 : rankF (starsOfF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2)) <
      greedyGainF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2) z₀ := by
    have : ((rankF (starsOfF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2)) : ℕ) : ℚ) <
        (greedyGainF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2) z₀ : ℚ) := by
      linarith
    exact_mod_cast this
  exact absurd (hguard z₀ hz₀) (not_le.2 hlt2)

omit [IsScalarTower ℚ ℝ E] in
private theorem step5_span_starsOfF_le {X : List (Vec n)} {rho2 s : ℚ} {zs : List (Vec n)}
    (hzs : ∀ z ∈ zs, z ∈ X) :
    span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 s zs}) ≤
      span ℚ ((X.map (realize b)).toFinset : Set E) := by
  rw [coe_toFinset_map_realize]
  refine span_mono (Set.image_mono fun x hx => ?_)
  obtain ⟨z, hz, hx⟩ := List.mem_flatMap.1 hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hzs _ hz
  · exact (mem_neighborsF.1 hx).1

/-- **The pivots of the potential tree are the Level-F pivots when the greedy maximizers are
unique.** `pivot`/`pivotCount` (`Cost/PotentialTree.lean`) use an arbitrary maximizer
(`greedyChoice`, by `Classical.choose`). In the Step 5 branch (`δ = 0`, `R > 0`), if at every step
`j < k` the maximizer of `dim (T_j + U_z)` over the eligible pivots is unique, then the potential
tree has the realized Level-F pivots: `pivotCount = k` and `pivot i = zᵢ` (the hypotheses `hk`,
`hpiv` of `exists_finiteTree_succ_step5`). With ties, no computable rule can be shown to agree
with `Classical.choose`. -/
theorem pivot_eq_greedyPivotsF_of_unique (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {X : List (Vec n)} (hX : X.Nodup) {rho2 : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) [hne : Nonempty (eligible (X.map (realize b)).toFinset ρ)]
    (h0 : dichotomyMax (ratStar (X.map (realize b)).toFinset ρ) = 0)
    (hR : 0 < totalRank (ratStar (X.map (realize b)).toFinset ρ))
    (huniq : ∀ j < (greedyPivotsF G X rho2).length,
      ∀ z ∈ eligibleF G X rho2 (thresholdF G X rho2),
        greedyGainF G X rho2 (thresholdF G X rho2) ((greedyPivotsF G X rho2).take j) z =
          greedyGainF G X rho2 (thresholdF G X rho2) ((greedyPivotsF G X rho2).take j)
            ((greedyPivotsF G X rho2).getD j 0) →
        z = (greedyPivotsF G X rho2).getD j 0) :
    pivotCount (X.map (realize b)).toFinset ρ = (greedyPivotsF G X rho2).length ∧
      ∀ i < (greedyPivotsF G X rho2).length,
        pivot (X.map (realize b)).toFinset ρ i = realize b ((greedyPivotsF G X rho2).getD i 0) := by
  have hs := realize_thresholdF hb hbli hρ hX
  obtain ⟨hchain, -⟩ := greedyPivotsF_chain G X rho2
  have hzsZ := (greedyPivotsF_spec G X rho2).2
  have hZ : (eligible (X.map (realize b)).toFinset ρ).Nonempty := by
    obtain ⟨⟨y, hy⟩⟩ := hne
    exact ⟨y, hy⟩
  have hEl := toFinset_map_eligibleF hb hbli hρ hX hs
  -- eligible realized pivots
  have helig : ∀ z ∈ eligibleF G X rho2 (thresholdF G X rho2),
      realize b z ∈ eligible (X.map (realize b)).toFinset ρ := fun z hz => by
    rw [← hEl]
    exact List.mem_toFinset.2 (List.mem_map_of_mem hz)
  have hpre : ∀ y ∈ eligible (X.map (realize b)).toFinset ρ,
      ∃ z ∈ eligibleF G X rho2 (thresholdF G X rho2), realize b z = y := fun y hy => by
    have hy' : y ∈ ((eligibleF G X rho2 (thresholdF G X rho2)).map (realize b)).toFinset :=
      hEl ▸ hy
    exact List.mem_map.1 (List.mem_toFinset.1 hy')
  -- pivots in `X`
  have hsubX : ∀ ys : List (Vec n), (∀ z ∈ ys, z ∈ eligibleF G X rho2 (thresholdF G X rho2)) →
      ∀ z ∈ ys, z ∈ X := fun ys h z hz => (mem_eligibleF.1 (h z hz)).1
  -- the rational star sums inside `⟨X⟩_ℚ`
  have hmap : ∀ ys : List (Vec n), (∀ z ∈ ys, z ∈ X) →
      (Submodule.comap (span ℚ ((X.map (realize b)).toFinset : Set E)).subtype
        (span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2) ys}))).map
          (span ℚ ((X.map (realize b)).toFinset : Set E)).subtype =
        span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2) ys}) :=
    fun ys h => by rw [Submodule.map_comap_subtype, inf_eq_right.2 (step5_span_starsOfF_le h)]
  have hfin : ∀ ys : List (Vec n), (∀ z ∈ ys, z ∈ X) →
      Module.finrank ℚ (Submodule.comap (span ℚ ((X.map (realize b)).toFinset : Set E)).subtype
        (span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2) ys}))) =
        rankF (starsOfF G X rho2 (thresholdF G X rho2) ys) := fun ys h => by
    rw [← Submodule.finrank_map_subtype_eq, hmap ys h, finrank_span_rat_realize hbli]
  have hsup : ∀ ys : List (Vec n), (∀ z ∈ ys, z ∈ X) → ∀ z (hz : z ∈ X)
      (hzE : realize b z ∈ eligible (X.map (realize b)).toFinset ρ),
      Submodule.comap (span ℚ ((X.map (realize b)).toFinset : Set E)).subtype
          (span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2) ys})) ⊔
        ratStar (X.map (realize b)).toFinset ρ ⟨realize b z, hzE⟩ =
      Submodule.comap (span ℚ ((X.map (realize b)).toFinset : Set E)).subtype
        (span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2) (ys ++ [z])})) := by
    intro ys h z hz hzE
    have hzX : realize b z ∈ (X.map (realize b)).toFinset :=
      List.mem_toFinset.2 (List.mem_map_of_mem hz)
    have hyz : ∀ y ∈ ys ++ [z], y ∈ X := fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      · exact h y hy
      · rw [List.mem_singleton.1 hy]
        exact hz
    apply Submodule.map_injective_of_injective
      (span ℚ ((X.map (realize b)).toFinset : Set E)).injective_subtype
    rw [Submodule.map_sup, hmap ys h, hmap _ hyz, ratStar, Submodule.map_comap_subtype,
      inf_eq_right.2 (span_mono (Finset.coe_subset.2 (star_subset hzX))),
      starsOfF_append_singleton]
    have e : {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2) ys ++
        starF G X rho2 (thresholdF G X rho2) z} =
        {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2) ys} ∪
          {x | x ∈ starF G X rho2 (thresholdF G X rho2) z} :=
      Set.ext fun x => List.mem_append
    rw [e, Set.image_union, span_union, image_realize_starF hb hbli hρ X hs z]
  -- Claim: the greedy chain of the rational stars follows the Level-F pivots
  have hA : ∀ j, j ≤ (greedyPivotsF G X rho2).length →
      greedySpan (ratStar (X.map (realize b)).toFinset ρ) j =
        Submodule.comap (span ℚ ((X.map (realize b)).toFinset : Set E)).subtype
          (span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2)
            ((greedyPivotsF G X rho2).take j)})) ∧
      ∀ i < j, ((greedyIndex (ratStar (X.map (realize b)).toFinset ρ) i :
        eligible (X.map (realize b)).toFinset ρ) : E) =
          realize b ((greedyPivotsF G X rho2).getD i 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      rw [greedySpan_zero, List.take_zero]
      have e : {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2) ([] : List (Vec n))} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => List.not_mem_nil hx
      rw [e, Set.image_empty, span_empty, Submodule.comap_bot, Submodule.ker_subtype]
    | succ j ih =>
      intro hj
      obtain ⟨ihT, ihI⟩ := ih (by omega)
      have hjl : j < (greedyPivotsF G X rho2).length := by omega
      have htake_sub : ∀ z ∈ (greedyPivotsF G X rho2).take j, z ∈ X :=
        hsubX _ fun z hz => hzsZ z (List.mem_of_mem_take hz)
      obtain ⟨hfirst, -, -⟩ := hchain j hjl
      rw [← List.getD_eq_getElem _ 0 hjl] at hfirst
      obtain ⟨hzjZ, hzjmax, -⟩ := firstMaxF_spec hfirst
      -- the chosen index
      rcases hgi : greedyIndex (ratStar (X.map (realize b)).toFinset ρ) j with ⟨y, hy⟩
      have hmaxi := finrank_sup_le_finrank_greedySpan_succ
        (ratStar (X.map (realize b)).toFinset ρ) j
      rw [greedySpan_succ, hgi, ihT] at hmaxi
      obtain ⟨z, hzZ, rfl⟩ := hpre y hy
      have hgain : ∀ w (hwZ : w ∈ eligibleF G X rho2 (thresholdF G X rho2)),
          Module.finrank ℚ ↥(Submodule.comap (span ℚ ((X.map (realize b)).toFinset : Set E)).subtype
            (span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2)
              ((greedyPivotsF G X rho2).take j)})) ⊔
            ratStar (X.map (realize b)).toFinset ρ ⟨realize b w, helig w hwZ⟩) =
          greedyGainF G X rho2 (thresholdF G X rho2) ((greedyPivotsF G X rho2).take j) w := by
        intro w hwZ
        rw [hsup _ htake_sub w (mem_eligibleF.1 hwZ).1 (helig w hwZ), hfin _ (fun y hy => by
          rcases List.mem_append.1 hy with hy | hy
          · exact htake_sub y hy
          · rw [List.mem_singleton.1 hy]
            exact (mem_eligibleF.1 hwZ).1), starsOfF_append_singleton]
        rfl
      have hz_eq : z = (greedyPivotsF G X rho2).getD j 0 := by
        apply huniq j hjl z hzZ
        apply le_antisymm (hzjmax z hzZ)
        have h1 := hmaxi ⟨realize b ((greedyPivotsF G X rho2).getD j 0), helig _ hzjZ⟩
        rw [hgain _ hzjZ] at h1
        have hgz := hgain z hzZ
        have hsame : (⟨realize b z, helig z hzZ⟩ : eligible (X.map (realize b)).toFinset ρ) =
            ⟨realize b z, hy⟩ := rfl
        rw [hsame] at hgz
        rw [hgz] at h1
        exact h1
      refine ⟨?_, fun i hi => ?_⟩
      · rw [greedySpan_succ, hgi, ihT]
        have hsame : (⟨realize b z, hy⟩ : eligible (X.map (realize b)).toFinset ρ) =
            ⟨realize b z, helig z hzZ⟩ := rfl
        rw [hsame, hsup _ htake_sub z (mem_eligibleF.1 hzZ).1 (helig z hzZ), hz_eq,
          List.getD_eq_getElem _ 0 hjl, List.take_add_one, List.getElem?_eq_getElem hjl,
          Option.toList_some]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact ihI i hi
        · rw [hgi]
          exact congrArg (realize b) hz_eq
  -- the stopping index
  have hk : greedyStop (ratStar (X.map (realize b)).toFinset ρ) =
      (greedyPivotsF G X rho2).length := by
    have hfW : Module.finrank ℚ (span ℚ ((X.map (realize b)).toFinset : Set E)) = rankF X := by
      rw [coe_toFinset_map_realize, finrank_span_rat_realize hbli]
    have hall := hsubX _ hzsZ
    apply le_antisymm
    · apply greedyStop_le
      rw [(hA _ le_rfl).1, List.take_length, hfin _ hall, hfW]
      exact le_two_mul_rankF_greedyPivotsF hb hbli hX hρ h0 hR
    · by_contra hlt
      rw [not_le] at hlt
      have hspec := greedyStop_spec (ratStar (X.map (realize b)).toFinset ρ) h0 hR
      rw [(hA _ hlt.le).1, hfin _ (hsubX _ fun z hz => hzsZ z (List.mem_of_mem_take hz)), hfW]
        at hspec
      have h2 := (hchain _ hlt).2.1
      omega
  refine ⟨?_, fun i hi => ?_⟩
  · rw [pivotCount, dite_eq_left hZ]
    exact hk
  · rw [pivot, dite_eq_left hZ]
    exact (hA _ le_rfl).2 i hi

end GreedyStop


/-! ### The executed calls in the absence of ties -/

section CallsUnique

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The executed recursive calls of Step 5 are among the children of the potential tree, without
ties** (Lemma 19). In the Step 5 branch, with nonzero stars (`R > 0`) and a unique maximizer of
`dim (T_j + U_z)` at every greedy step, the conclusion of `exists_finiteTree_succ_step5` holds with
no hypothesis on the pivots of the potential tree (`pivot_eq_greedyPivotsF_of_unique`). -/
theorem exists_finiteTree_succ_step5_of_unique (F : PointFilter) (O : MembershipOracle)
    (Fd : ShrunkSubspaceOracle) (H : HermiteOracle)
    (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {D : ℕ} {rho2 rho2' : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) (hbr : branchF Fd H D G G' X X' rho2 rho2' = .stars)
    (hR : 0 < totalRank (ratStar (X.map (realize b)).toFinset ρ))
    (huniq : ∀ j < (greedyPivotsF G X rho2).length,
      ∀ z ∈ eligibleF G X rho2 (thresholdF G X rho2),
        greedyGainF G X rho2 (thresholdF G X rho2) ((greedyPivotsF G X rho2).take j) z =
          greedyGainF G X rho2 (thresholdF G X rho2) ((greedyPivotsF G X rho2).take j)
            ((greedyPivotsF G X rho2).getD j 0) →
        z = (greedyPivotsF G X rho2).getD j 0)
    (m : ℕ) :
    ∃ L₁ L₂ : List (EdgeKind × CallTree),
      finiteTree (m + 1) D (X.map (realize b)).toFinset ρ (X'.map (realize b')).toFinset ρ =
        .finite D (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)))
          (X.map (realize b)).toFinset.card (threshold (X.map (realize b)).toFinset ρ)
          (pivotCount (X.map (realize b)).toFinset ρ) (L₁ ++ L₂) ∧
      ((step5LevelTriplesF G G' X X' rho2 rho2' (greedyPivotsF G X rho2)).map fun q =>
          (EdgeKind.level, finiteTree m D
            (centered (level (X.map (realize b)).toFinset ρ q.2.2
              (realize b ((greedyPivotsF G X rho2).getD q.1 0))))
            (centeredRadius (level (X.map (realize b)).toFinset ρ q.2.2
              (realize b ((greedyPivotsF G X rho2).getD q.1 0))) ρ)
            (centered (level (X'.map (realize b')).toFinset ρ q.2.2 (realize b' q.2.1)))
            (centeredRadius (level (X'.map (realize b')).toFinset ρ q.2.2 (realize b' q.2.1))
              ρ))).Subperm L₁ ∧
      ((step5TuplesF F O H S G G' X X' rho2 rho2' (greedyPivotsF G X rho2)).map fun ws =>
          (EdgeKind.starLattice, latticeTree m
            (latticeOf b (step5LatticeArgsF H G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).1)
            (latticeOf b'
              (step5LatticeArgsF H G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).2))).Subperm
        L₂ := by
  have hne : Nonempty (eligible (X.map (realize b)).toFinset ρ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [totalRank] at hR
  have hrej : branchF Fd H D G G' X X' rho2 rho2' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hδ := ((branchF_eq_stars_iff hb hbli hbli' hX hX' hρ hrej).1 hbr).2
  have h0 : dichotomyMax (ratStar (X.map (realize b)).toFinset ρ) = 0 :=
    le_antisymm (not_lt.1 hδ) (dichotomyMax_nonneg _)
  obtain ⟨hk, hpiv⟩ := pivot_eq_greedyPivotsF_of_unique hb hbli hX hρ h0 hR huniq
  exact exists_finiteTree_succ_step5 F O Fd H S hQ hQ' hb hb' hbQ hbQ' hbli hbli' hX hX' hρ hbr
    hk hpiv m

end CallsUnique

end SingleExponentialLIP.Algorithm
