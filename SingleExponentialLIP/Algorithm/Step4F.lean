import SingleExponentialLIP.Algorithm.AssemblyF
import SingleExponentialLIP.Algorithm.LatticeFilter

/-!
# Level F: Step 4 of `Shell_D` (one lattice call and its fibers; Lemma 18, Corollary 2)

Step 4 of the finite comparison `Shell_D(X, X')` of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (§3.3) is reached when Step 2 returns an intrinsic cut
`W` with `e = min(dim W, d − dim W) ≤ d/3`. It reads: "One lattice call and its fibers. Let `E` be
the unique member of `{W, W⊥}` of dimension `e`. Set `Y = π_E X`, `F_y = X ∩ (y + E⊥)` for
`y ∈ Y`, and `C_Y = Φ(L(ℤY, ℤY'); Y, Y')`. If `C_Y = ∅` return `∅`. For each `(y, y') ∈ Y × Y'`
compute once `C_{yy'} = R_D(F_y, F'_{y'})` if `|F_y| = |F'_{y'}|`, and `∅` otherwise. Return the
coset from Lemma 18 on the partitions `(F_y)_y`, `(F'_{y'})_{y'}`, label coset `C_Y`, and array
`(C_{yy'})`." This module implements Step 4 as computable Level-F functions, with the finite solver
`S` (used through `R_D`, `rD`) and the lattice solver `L` as arguments, and proves it correct
against `Iso(X, X')` (`pointTransporter`): Corollary 2 with the sandwich (30) of Lemma 18.

## The procedure

* `smallSideF H G X W`: a basis of `E`, namely `W` if `|W| ≤ d − |W|` (`d = |spanBasis H X|`), and
  otherwise the integral basis `projBasis H G (spanBasis H X) W` of `π_{W⊥} ℤX`, which spans
  `W⊥ ∩ ⟨X⟩` (Lemma 1).
* `labelsF G Eb X` (`Y = π_E X`, by the exact projections `projF`, without repetitions) and
  `fiberF G Eb X y` (`F_y = {x ∈ X : π_E x = y}`).
* `step4LabelCosetF` (`C_Y`): `L` on `spanBasis H Y`, `spanBasis H Y'`, then the point filter
  (Corollary 1, `PointFilter`) on the one-color singleton records of `Y` and `Y'`.
* Lemma 18 for the coset `C_Y = γG` ("replacing `Z` with `γ⁻¹Z` and indexing the target pieces and
  pair cosets accordingly"): `step4InstF` is the `AsmInst` with label basis `C_Y.src`, label group
  `⟨C_Y.gens⟩`, labels `Y`, target labels `γ⁻¹ Y'` (`step4BwdF`), pieces `F_y` and `F'_{γ z}`
  (`step4FwdF`), and pair cosets `C_{y, γ z}` (`step4PairF`) looked up (`step4LookupF`) in the table
  `step4TableF` of the fiber comparisons `R_D(F_y, F'_{y'})`, `(y, y') ∈ Y × Y'`, each computed
  once (`rD` answers `none` without a recursive call when `|F_y| ≠ |F'_{y'}|`).
* `step4WithF` (for given small sides) and `step4F`: `C_Y` (`none` gives `none`); `assemblyF`
  (Lemma 18) with fuel `dim ⟨Y⟩`; rebasing (`CosetF.rebaseList`) to the basis `spanBasis H X` of
  `ℤX`, the convention under which results on `X` can be merged (Lemma 17).
* The executed recursive calls: the label lattice call, on `step4LatticeArgsF`; and the fiber
  comparisons `step4CallsF` (after a nonempty `C_Y`, the pairs `(y, y')` at which `R_D` calls `S`:
  equal fiber sizes and equal squared center norms), on `step4SolverArgsF` (the centered fibers).

## Main results

Realizations as in `docs/LEVELF_API.md`: independent `b`, `b'` with Gram matrices `G`, `G'` in
rational forms `Q`, `Q'`; duplicate-free `X`, `X'`; `Xr`, `X'r` the realized configurations.

* Realization: `span_realize_smallSideF` (`smallSide W ⟨X⟩`), `toFinset_map_labelsF` (`labels`),
  `toFinset_map_fiberF` (`fiber`); `map_smallSide_of_map` (an intrinsic cut has an intrinsic
  small side).
* `computesTransporter_step4LabelCosetF`: `C_Y` computes `Iso(Y, Y')` (no rational form needed).
* `step4InstF_labelsOK`, `step4InstF_matches`: the instance has valid label data and realizes
  `fiberInstance E E' X X' γ` (the instance of Corollary 2) for the realized representative `γ`
  of `C_Y`; `step4_assembled_fiberWitnesses_subset`: the witnesses `γ⁻¹ Iso(Y, Y')` of
  Corollary 2 act on the labels as the realized label group of the instance. Also
  `step4LookupF_step4TableF` (the table returns `R_D(F_y, F'_{y'})`), `step4_rebase` (rebasing a
  coset realizing `Iso(X, X')` to `spanBasis H X` succeeds), and `step4InstF_piecesOK` with
  `step4FwdF_step4BwdF_of_labelCoset` (the pieces are nonempty and pairwise disjoint, the
  hypothesis of the call count `asmTree_size_le`); `step4BwdF_mem_of_labelCoset` (`γ⁻¹ Y' ⊆ Y`).
* **At a nonempty label coset** (the core of the correctness proof):
  `step4InstF_spec_of_labelCoset` (the instance has valid label data and realizes the instance of
  Corollary 2, with no hypothesis on the small sides) and `step4WithF_assemblyF_spec` (Lemma 18 on
  it returns `none` exactly when `Iso(X, X') = ∅`, and otherwise a valid coset realizing
  `Iso(X, X')`).
* **Correctness** (`step4WithF_spec`, `step4F_spec_of_intrinsic`, `step4F_spec_of_realCut`,
  `step4F_spec_of_branchF_eq_cut4`): with `L` correct on the label lattices and `S` correct at the
  executed fiber comparisons, Step 4 returns `none` exactly when `Iso(X, X') = ∅`, and otherwise a
  valid coset with reference basis `spanBasis H X` realizing `Iso(X, X')`, by the sandwich
  `Iso(X, X') ⊆ A(I) ⊆ D(I) ⊆ Iso(X, X')` (`pointTransporter_subset_assembled_fiberInstance`,
  `assemblyF_correct`).
* **Executed calls** (Lemma 19; `latticeOf_step4LatticeArgsF`, `subperm_step4CallsWithF`,
  `toFinset_map_step4SolverArgsF`, `exists_finiteTree_succ_step4`): in the Step 4 branch, the label
  lattice call is the `labelLattice` child of the node of `finiteTree`, and the potential subtrees
  of the executed fiber comparisons form a sub-multiset of its `fiber` children (`fiberPairs`).

## Notes

* `PointFilter`, `BalancedSplit`, `MembershipOracle` and `HermiteOracle` carry their
  specifications; no hypothesis on them is added.
* `smallSideF` compares `|W|` with `d − |W|`, so the cut basis must be independent (as `starCutF`
  is) for it to choose the small side; the `branchF` version derives this.
* The label basis `C_Y.src` is the basis returned by `L` (a basis of `⟨Y⟩`, not necessarily of
  `ℤY`); `AsmInst.LabelsOK` only needs it independent, with integral generators.
* Costs and heights are not treated here.
-/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace Matrix
open Submodule

variable {n n' : ℕ}

/-! ### The procedure -/

section Defs

/-- **The small side `E` of the cut** (Step 4: "the unique member of `{W, W⊥}` of dimension `e`",
with `W⊥` taken in `⟨X⟩`): `W` itself if `dim W ≤ d − dim W`, and otherwise a basis of
`W⊥ ∩ ⟨X⟩`, the integral basis `projBasis` of the projection `π_{W⊥} ℤX` of the basis
`spanBasis H X` of `ℤX` (Lemma 1). The dimensions are `dim W = |W|` (an independent cut basis, as
returned by Lemma 7) and `d = |spanBasis H X|`, as in `selectBranchF`. -/
def smallSideF (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (X W : List (Vec n)) :
    List (Vec n) :=
  if W.length ≤ (spanBasis H X).length - W.length then W
  else projBasis H G (spanBasis H X) W

/-- **The labels** `Y = π_E X` (Step 4) for a basis `Eb` of `E`: the exact projections `projF`,
without repetitions, in the order of `X`. -/
def labelsF (G : Matrix (Fin n) (Fin n) ℚ) (Eb X : List (Vec n)) : List (Vec n) :=
  (X.map (projF G Eb)).dedup

/-- **The fiber** `F_y = X ∩ (y + E⊥) = {x ∈ X : π_E x = y}` (Step 4). -/
def fiberF (G : Matrix (Fin n) (Fin n) ℚ) (Eb X : List (Vec n)) (y : Vec n) : List (Vec n) :=
  X.filter fun x => projF G Eb x = y

/-- **The label coset** `C_Y = Φ(L(ℤY, ℤY'); Y, Y')` (Step 4): the lattice call `L` on the
integral bases `spanBasis H Y`, `spanBasis H Y'` of `ℤY`, `ℤY'`, filtered by the one-color
singleton records of `Y` and `Y'` (Corollary 1, `PointFilter`). Any `none` gives `none`. -/
def step4LabelCosetF (F : PointFilter) (H : HermiteOracle)
    (L : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (Y : List (Vec n))
    (Y' : List (Vec n')) : Option (CosetF n n') :=
  (L (spanBasis H Y) (spanBasis H Y')).bind fun C =>
    (F.run G G' C (singletonRecords Y) (singletonRecords Y')).map fun p => C.withRep p.1 p.2

/-- The representative `γ` of a label coset `C` on source labels: the image of `z ∈ ⟨C.src⟩_ℚ`
under the linear map sending `C.src i` to `C.rep i` (`0` outside the span). -/
def step4FwdF (C : CosetF n n') (z : Vec n) : Vec n' :=
  (linApplyF C.src C.rep z).getD 0

/-- The inverse `γ⁻¹` of the representative on target labels: the image of `y' ∈ ⟨C.rep⟩_ℚ` under
the linear map sending `C.rep i` to `C.src i` (`0` outside the span). -/
def step4BwdF (C : CosetF n n') (y' : Vec n') : Vec n :=
  (linApplyF C.rep C.src y').getD 0

/-- **The fiber comparisons** of Step 4: `C_{yy'} = R_D(P y, P' y')` for every pair
`(y, y') ∈ Y × Y'`, each computed once and stored with its key. (`R_D` answers `none` without a
recursive call when `|P y| ≠ |P' y'|`, `rD_eq_none_of_length_ne`.) -/
def step4TableF (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (Y : List (Vec n))
    (Y' : List (Vec n')) (P : Vec n → List (Vec n)) (P' : Vec n' → List (Vec n')) :
    List ((Vec n × Vec n') × Option (CosetF n n')) :=
  (Y.flatMap fun y => Y'.map fun y' => (y, y')).map fun p => (p, rD S G G' (P p.1) (P' p.2))

/-- Looking up a stored fiber comparison (`none` if absent). -/
def step4LookupF (tbl : List ((Vec n × Vec n') × Option (CosetF n n'))) (y : Vec n)
    (y' : Vec n') : Option (CosetF n n') :=
  (tbl.lookup (y, y')).getD none

/-- The pair cosets of the assembly instance, re-indexed by the relabeled target labels:
`C_{y, γ z}` for a source label `y` and a relabeled target label `z` (Lemma 18 for a coset). -/
def step4PairF (tbl : List ((Vec n × Vec n') × Option (CosetF n n'))) (C : CosetF n n')
    (y z : Vec n) : Option (CosetF n n') :=
  step4LookupF tbl y (step4FwdF C z)

/-- **The instance of Lemma 18** built from the label coset `C = γG` (Step 4; Lemma 18 for a
coset): label basis `C.src` and label group `⟨C.gens⟩`; the source labels `Y` with the pieces
`F_y`; the target labels relabeled by `γ⁻¹` (`Z = γ⁻¹ Y'`) with the pieces `F'_{γ z}`; and the
pair cosets `C_{y, γ z}`, looked up in the table of fiber comparisons. -/
def step4InstF (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (Eb : List (Vec n)) (Eb' : List (Vec n')) (C : CosetF n n') :
    AsmInst n n' where
  w := C.d
  basis := C.src
  gens := C.gens
  Y := labelsF G Eb X
  Z := (labelsF G' Eb' X').map (step4BwdF C)
  P := fiberF G Eb X
  P' := fun z => fiberF G' Eb' X' (step4FwdF C z)
  C := step4PairF (step4TableF S G G' (labelsF G Eb X) (labelsF G' Eb' X') (fiberF G Eb X)
    (fiberF G' Eb' X')) C

/-- **Step 4 with given small sides** (bases `Eb`, `Eb'` of `E`, `E'`): the label coset `C_Y`
(`none` gives `none`); Lemma 18 (`assemblyF`, fuel `dim ⟨Y⟩`) on the instance `step4InstF`; and
rebasing to the basis `spanBasis H X` of `ℤX` (the merge convention). -/
def step4WithF (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (S L : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (Eb : List (Vec n)) (Eb' : List (Vec n')) : Option (CosetF n n') :=
  (step4LabelCosetF F H L G G' (labelsF G Eb X) (labelsF G' Eb' X')).bind fun C =>
    (assemblyF Bs F O H C.d G G' (step4InstF S G G' X X' Eb Eb' C)).bind fun D =>
      D.rebaseList (spanBasis H X)

/-- **Step 4 of `Shell_D(X, X')`** (§3.3) at the cut bases `W`, `W'` returned by Step 2
(`branchF … = .cut4 W W'`): `step4WithF` at the small sides `smallSideF` of both sides. The
finite solver `S` (used by `R_D` on the fibers) and the lattice solver `L` (on the label
lattices) are arguments. -/
def step4F (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (S L : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (W : List (Vec n)) (W' : List (Vec n')) : Option (CosetF n n') :=
  step4WithF Bs F O H S L G G' X X' (smallSideF H G X W) (smallSideF H G' X' W')

/-- **The fiber comparisons executed by Step 4** (small sides `Eb`, `Eb'`): if the label coset is
nonempty, the pairs `(y, y') ∈ Y × Y'`, in order, at which `R_D(F_y, F'_{y'})` calls the finite
solver (equal fiber sizes and equal squared center norms); none otherwise. -/
def step4CallsWithF (F : PointFilter) (H : HermiteOracle)
    (L : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (Eb : List (Vec n)) (Eb' : List (Vec n')) : List (Vec n × Vec n') :=
  if (step4LabelCosetF F H L G G' (labelsF G Eb X) (labelsF G' Eb' X')).isSome then
    ((labelsF G Eb X).flatMap fun y => (labelsF G' Eb' X').map fun y' => (y, y')).filter fun p =>
      decide ((fiberF G Eb X p.1).length = (fiberF G' Eb' X' p.2).length) &&
        decide (form G (centerF G (fiberF G Eb X p.1)) (centerF G (fiberF G Eb X p.1)) =
          form G' (centerF G' (fiberF G' Eb' X' p.2)) (centerF G' (fiberF G' Eb' X' p.2)))
  else []

/-- The arguments of the finite solver at an executed fiber comparison `(y, y')`: the centered
fibers `F_y − o` and `F'_{y'} − o'` (small sides `Eb`, `Eb'`). -/
def step4SolverArgsWithF (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (X : List (Vec n)) (X' : List (Vec n')) (Eb : List (Vec n)) (Eb' : List (Vec n'))
    (p : Vec n × Vec n') : List (Vec n) × List (Vec n') :=
  (centeredF G (fiberF G Eb X p.1), centeredF G' (fiberF G' Eb' X' p.2))

/-- **The fiber comparisons executed by `step4F`** (at the cut bases `W`, `W'`). -/
def step4CallsF (F : PointFilter) (H : HermiteOracle)
    (L : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (W : List (Vec n)) (W' : List (Vec n')) : List (Vec n × Vec n') :=
  step4CallsWithF F H L G G' X X' (smallSideF H G X W) (smallSideF H G' X' W')

/-- The arguments of the finite solver at an executed fiber comparison of `step4F`. -/
def step4SolverArgsF (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n)) (X' : List (Vec n')) (W : List (Vec n))
    (W' : List (Vec n')) (p : Vec n × Vec n') : List (Vec n) × List (Vec n') :=
  step4SolverArgsWithF G G' X X' (smallSideF H G X W) (smallSideF H G' X' W') p

/-- The arguments of the label lattice call of `step4F`: the integral bases of `ℤY`, `ℤY'`. -/
def step4LatticeArgsF (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n)) (X' : List (Vec n')) (W : List (Vec n))
    (W' : List (Vec n')) : List (Vec n) × List (Vec n') :=
  (spanBasis H (labelsF G (smallSideF H G X W) X),
    spanBasis H (labelsF G' (smallSideF H G' X' W') X'))

end Defs

/-! ### Small helpers -/

section Helpers

private theorem step4_lookup_map_pair {α β : Type*} [DecidableEq α] (f : α → β) :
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
      exact step4_lookup_map_pair f ha

/-- **The table of fiber comparisons**: looking up a pair `(y, y') ∈ Y × Y'` gives
`R_D(F_y, F'_{y'})`. -/
theorem step4LookupF_step4TableF (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) {Y : List (Vec n)}
    {Y' : List (Vec n')} (P : Vec n → List (Vec n)) (P' : Vec n' → List (Vec n')) {y : Vec n}
    {y' : Vec n'} (hy : y ∈ Y) (hy' : y' ∈ Y') :
    step4LookupF (step4TableF S G G' Y Y' P P') y y' = rD S G G' (P y) (P' y') := by
  rw [step4LookupF, step4TableF,
    step4_lookup_map_pair (fun p : Vec n × Vec n' => rD S G G' (P p.1) (P' p.2))
      (List.mem_flatMap.2 ⟨y, hy, List.mem_map.2 ⟨y', hy', rfl⟩⟩)]
  rfl

/-- `γ⁻¹ y'` lies in the rational span of the label basis. -/
theorem step4BwdF_mem (C : CosetF n n') (y' : Vec n') :
    step4BwdF C y' ∈ span ℚ (Set.range C.src) := by
  unfold step4BwdF linApplyF
  rcases coordsIn C.rep y' with _ | c
  · exact Submodule.zero_mem _
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)

private theorem step4_subperm_map {α β : Type*} (f : α → β) {l₁ l₂ : List α}
    (h : l₁.Subperm l₂) : (l₁.map f).Subperm (l₂.map f) := by
  obtain ⟨l, hp, hs⟩ := h
  exact ⟨l.map f, hp.map f, hs.map f⟩

/-- The small side lies in the span. -/
private theorem step4_smallSide_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W V : Submodule ℝ E} (hWV : W ≤ V) : smallSide W V ≤ V := by
  unfold smallSide
  split_ifs
  · exact hWV
  · exact inf_le_right

end Helpers

/-! ### Realization of the small side, the labels and the fibers -/

section Realized

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {b : Fin n → E} {G : Matrix (Fin n) (Fin n) ℚ}

/-- **The labels, realized**: if `projF G Eb` realizes the projection onto `E`, the realized
labels are `Y = π_E X` (`labels`). -/
theorem toFinset_map_labelsF {Eb : List (Vec n)} {Er : Submodule ℝ E}
    (hπ : ∀ x, realize b (projF G Eb x) = Er.starProjection (realize b x)) (X : List (Vec n)) :
    ((labelsF G Eb X).map (realize b)).toFinset = labels Er (X.map (realize b)).toFinset := by
  ext z
  simp only [labelsF, labels, List.mem_toFinset, List.mem_map, List.mem_dedup, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨realize b x, ⟨x, hx, rfl⟩, (hπ x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨projF G Eb x, ⟨x, hx, rfl⟩, hπ x⟩

/-- **The fibers, realized**: if `projF G Eb` realizes the projection onto `E`, the realized
fiber of `y` is `F_y = {x ∈ X : π_E x = y}` (`fiber`). -/
theorem toFinset_map_fiberF (hbli : LinearIndependent ℝ b) {Eb : List (Vec n)}
    {Er : Submodule ℝ E}
    (hπ : ∀ x, realize b (projF G Eb x) = Er.starProjection (realize b x)) (X : List (Vec n))
    (y : Vec n) :
    ((fiberF G Eb X y).map (realize b)).toFinset =
      fiber Er (X.map (realize b)).toFinset (realize b y) := by
  ext z
  simp only [fiberF, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
    mem_fiber_iff]
  constructor
  · rintro ⟨x, ⟨hx, hxy⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by rw [← hπ, hxy]⟩
  · rintro ⟨⟨x, hx, rfl⟩, hxy⟩
    exact ⟨x, ⟨hx, realize_injective hbli (by rw [hπ, hxy])⟩, rfl⟩

variable [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q : Submodule ℚ E}

omit [DecidableEq E] in
/-- The exact projection `projF G Eb` realizes the orthogonal projection onto the real span of
the realized `Eb`. -/
theorem realize_projF_eq_starProjection (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (Eb : List (Vec n)) (x : Vec n) :
    realize b (projF G Eb x) =
      (span ℝ (realize b '' {y | y ∈ Eb})).starProjection (realize b x) := by
  rw [realize_projF hQ hb hbQ Eb x]
  exact starProjection_congr_of_eq (span_range_realize_get b Eb) _

/-- **The small side, realized** (Step 4). For an independent cut basis `W` whose real span lies
in `⟨X⟩`, the real span of `smallSideF H G X W` is the small side `smallSide W ⟨X⟩`: `W` if
`dim W ≤ dim ⟨X⟩ − dim W`, and `W⊥ ∩ ⟨X⟩` otherwise. -/
theorem span_realize_smallSideF (H : HermiteOracle) (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    {X W : List (Vec n)} (hWli : LinearIndependent ℚ W.get)
    (hWV : span ℝ (realize b '' {x | x ∈ W}) ≤ span ℝ ((X.map (realize b)).toFinset : Set E)) :
    span ℝ (realize b '' {x | x ∈ smallSideF H G X W}) =
      smallSide (span ℝ (realize b '' {x | x ∈ W}))
        (span ℝ ((X.map (realize b)).toFinset : Set E)) := by
  have hlenW : W.length = Module.finrank ℝ (span ℝ (realize b '' {x | x ∈ W})) := by
    rw [length_eq_finrank hbli hWli, latticeOf, latticeSpan_closure]
  have hlenX := length_spanBasis_eq_finrank_span_toFinset H hbli X
  have hXspan : latticeSpan (latticeOf b (spanBasis H X)) =
      span ℝ ((X.map (realize b)).toFinset : Set E) := by
    rw [latticeOf_spanBasis, latticeOf, latticeSpan_closure, asm_coe_toFinset_map]
  unfold smallSideF smallSide
  rw [← hlenW, ← hlenX]
  split_ifs with h
  · rfl
  · have h1 : span ℝ (realize b '' {x | x ∈ projBasis H G (spanBasis H X) W}) =
        latticeSpan (latticeOf b (projBasis H G (spanBasis H X) W)) :=
      (latticeSpan_closure _).symm
    rw [h1, latticeOf_projBasis H hQ hb hbQ, latticeSpan_projAway_eq (hXspan ▸ hWV), hXspan]

omit [DecidableEq E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **The small side is intrinsic.** An isometry `u : V → V'` mapping `W ≤ V` onto `W'` maps the
small side of `W` in `V` onto the small side of `W'` in `V'` (the dimensions agree, so both sides
make the same choice; for `W⊥ ∩ V` use `SubIso.map_inf_orthogonal`). -/
theorem map_smallSide_of_map {V V' W W' : Submodule ℝ E} (hWV : W ≤ V) {u : SubIso V V'}
    (hmap : W.map u.toLinearMap = W') :
    (smallSide W V).map u.toLinearMap = smallSide W' V' := by
  have hW : Module.finrank ℝ W' = Module.finrank ℝ W :=
    ((u.restrict hWV hmap).toLinearEquiv.finrank_eq).symm
  have hV : Module.finrank ℝ V' = Module.finrank ℝ V := u.toLinearEquiv.finrank_eq.symm
  unfold smallSide
  rw [hW, hV]
  split_ifs
  · exact hmap
  · exact u.map_inf_orthogonal hWV hmap

end Realized

/-! ### The label coset `C_Y = Φ(L(ℤY, ℤY'); Y, Y')` -/

section LabelCoset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The label coset computes the label transporter** (Step 4, `C_Y = Φ(L(ℤY, ℤY'); Y, Y')`).
If the lattice call is correct on `ℤY`, `ℤY'` (`LatticeCallSpec`, on the integral bases
`spanBasis`), then `step4LabelCosetF` is `none` exactly when `Iso(Y, Y') = ∅`, and otherwise a
valid coset realizing `Iso(Y, Y')` on `⟨Y⟩ → ⟨Y'⟩`: an isometry carrying `Y` onto `Y'` carries
`ℤY` onto `ℤY'` (`carries_closure`), so filtering `Iso(ℤY, ℤY')` by the singleton records of the
labels (Corollary 1) leaves exactly `Iso(Y, Y')`. No rational form is needed. -/
theorem computesTransporter_step4LabelCosetF (F : PointFilter) (H : HermiteOracle)
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {Y : List (Vec n)}
    {Y' : List (Vec n')} (hL : LatticeCallSpec G G' b b' L (spanBasis H Y) (spanBasis H Y')) :
    ComputesTransporter b b' G G' (Y.map (realize b)).toFinset (Y'.map (realize b')).toFinset
      (step4LabelCosetF F H L G G' Y Y') := by
  set Yr := (Y.map (realize b)).toFinset with hYr
  set Y'r := (Y'.map (realize b')).toFinset with hY'r
  have hK : latticeOf b (spanBasis H Y) = AddSubgroup.closure (Yr : Set E) := by
    rw [latticeOf_spanBasis, latticeOf, hYr, asm_coe_toFinset_map]
  have hK' : latticeOf b' (spanBasis H Y') = AddSubgroup.closure (Y'r : Set E) := by
    rw [latticeOf_spanBasis, latticeOf, hY'r, asm_coe_toFinset_map]
  have hKs : latticeSpan (latticeOf b (spanBasis H Y)) = span ℝ (Yr : Set E) := by
    rw [hK, latticeSpan_closure]
  have hK's : latticeSpan (latticeOf b' (spanBasis H Y')) = span ℝ (Y'r : Set E) := by
    rw [hK', latticeSpan_closure]
  -- the members of the label transporter, transported, carry the label lattices
  have hlift : ∀ u ∈ pointTransporter Yr Y'r, u.congr hKs.symm hK's.symm ∈
      latticeTransporter (latticeOf b (spanBasis H Y)) (latticeOf b' (spanBasis H Y')) := by
    intro u hu
    show ⇑u '' ((latticeOf b (spanBasis H Y) : AddSubgroup E) : Set E) =
      ((latticeOf b' (spanBasis H Y') : AddSubgroup E) : Set E)
    rw [hK, hK']
    exact carries_closure u hu
  rcases hLC : L (spanBasis H Y) (spanBasis H Y') with _ | C
  · -- the lattice call is empty
    have hnone : step4LabelCosetF F H L G G' Y Y' = none := by
      simp [step4LabelCosetF, hLC]
    rw [hnone]
    apply computesTransporter_none
    have h0 := hL.eq_none_iff.1 hLC
    refine Set.eq_empty_of_forall_notMem fun u hu => ?_
    have h1 := hlift u hu
    rw [h0] at h1
    exact h1
  · obtain ⟨hCv, hCR⟩ := hL.valid_realizes C hLC
    have hsrc : span ℝ (Yr : Set E) = C.srcSpan b := hKs.symm.trans hCR.1
    have hR : ∀ x ∈ Y, x ∈ span ℚ (Set.range C.src) := by
      intro y hy
      refine mem_span_rat_of_realize_mem hbli ?_
      show realize b y ∈ C.srcSpan b
      rw [← hsrc]
      exact subset_span (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hy)))
    have hX : ∀ r ∈ singletonRecords Y, ∀ x ∈ r.2, x ∈ span ℚ (Set.range C.src) :=
      mem_of_mem_singletonRecords hR
    have hP : ∀ (u : SubIso (latticeSpan (latticeOf b (spanBasis H Y)))
        (latticeSpan (latticeOf b' (spanBasis H Y')))) (m : Fin C.d → Vec n'),
        (∀ i, u (realize b (C.src i)) = realize b' (m i)) →
        (RecordsMatch C.src m (singletonRecords Y) (singletonRecords Y') ↔
          u.Carries (Yr : Set E) (Y'r : Set E)) := by
      intro u m hu
      rw [recordsMatch_singletonRecords_iff u hbli' hu hR, hYr, hY'r, asm_coe_toFinset_map,
        asm_coe_toFinset_map]
      rfl
    rcases hrun : F.run G G' C (singletonRecords Y) (singletonRecords Y') with _ | ⟨r, gs⟩
    · have hnone : step4LabelCosetF F H L G G' Y Y' = none := by
        simp [step4LabelCosetF, hLC, hrun]
      rw [hnone]
      apply computesTransporter_none
      have h0 := (PointFilter.run_eq_none_iff_of_realizes F hb hb' hbli hCv hCR hX hP).1 hrun
      exact Set.eq_empty_of_forall_notMem fun u hu => h0 _ (hlift u hu) hu
    · have hsome : step4LabelCosetF F H L G G' Y Y' = some (C.withRep r gs) := by
        simp [step4LabelCosetF, hLC, hrun]
      rw [hsome]
      obtain ⟨hv, hRw⟩ := PointFilter.realizes_of_run_eq_some F hb hbli hCv hCR hX hP hrun
      refine computesTransporter_some hb hb' hv ?_
      obtain ⟨hV, hV', hT⟩ := hRw
      refine ⟨hKs.symm.trans hV, hK's.symm.trans hV', fun u => ?_⟩
      exact (show u ∈ pointTransporter Yr Y'r ↔ u.congr hKs.symm hK's.symm ∈
          {v | v ∈ latticeTransporter (latticeOf b (spanBasis H Y))
            (latticeOf b' (spanBasis H Y')) ∧ v.Carries (Yr : Set E) (Y'r : Set E)} from
        ⟨fun hu => ⟨hlift u hu, hu⟩, fun h => h.2⟩).trans (hT _)

end LabelCoset

/-! ### The representative `γ` and its inverse on labels -/

section Representative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {C : CosetF n n'} {V V' : Submodule ℝ E}
  {γ : SubIso V V'}

omit [FiniteDimensional ℝ E] in
/-- `γ z`, realized: an isometry `γ` sending the realized `C.src i` to the realized `C.rep i`
sends a realized `z ∈ ⟨C.src⟩_ℚ` to the realized `step4FwdF C z`. -/
theorem realize_step4FwdF (hγ : ∀ i, γ (realize b (C.src i)) = realize b' (C.rep i))
    {z : Vec n} (hz : z ∈ span ℚ (Set.range C.src)) :
    realize b' (step4FwdF C z) = γ (realize b z) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (isSome_linApplyF C.rep hz)
  rw [step4FwdF, hw]
  exact realize_linApplyF γ hγ hw

/-- `γ⁻¹ y'`, realized: for `y' ∈ ⟨C.rep⟩_ℚ`, the realized `step4BwdF C y'` is `γ⁻¹` of the
realized `y'`. -/
theorem realize_step4BwdF (hγ : ∀ i, γ (realize b (C.src i)) = realize b' (C.rep i))
    (hsrc : ∀ i, realize b (C.src i) ∈ V) {y' : Vec n'} (hy' : y' ∈ span ℚ (Set.range C.rep)) :
    realize b (step4BwdF C y') = γ.symm (realize b' y') := by
  have hγ' : ∀ i, γ.symm (realize b' (C.rep i)) = realize b (C.src i) := fun i => by
    rw [← hγ i, γ.symm_apply_apply (hsrc i)]
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (isSome_linApplyF C.src hy')
  rw [step4BwdF, hw]
  exact realize_linApplyF γ.symm hγ' hw

/-- `γ (γ⁻¹ y') = y'` on target labels `y' ∈ ⟨C.rep⟩_ℚ`. -/
theorem step4FwdF_step4BwdF (hbli' : LinearIndependent ℝ b')
    (hγ : ∀ i, γ (realize b (C.src i)) = realize b' (C.rep i))
    (hsrc : ∀ i, realize b (C.src i) ∈ V) (hrep : ∀ i, realize b' (C.rep i) ∈ V') {y' : Vec n'}
    (hy' : y' ∈ span ℚ (Set.range C.rep)) : step4FwdF C (step4BwdF C y') = y' := by
  have hmem : realize b' y' ∈ V' := by
    have h := asm_realize_mem_span_real (b := b') hy'
    refine (span_le.2 ?_) h
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hrep i
  apply realize_injective hbli'
  rw [realize_step4FwdF hγ (step4BwdF_mem C y'), realize_step4BwdF hγ hsrc hy',
    γ.apply_symm_apply hmem]

end Representative

/-! ### The instance of Lemma 18 and Corollary 2 -/

section Instance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- **The label data of the instance are valid** (`AsmInst.LabelsOK`): for a valid label coset
whose realized basis spans the realized source labels. -/
theorem step4InstF_labelsOK (hbli : LinearIndependent ℝ b)
    (S : List (Vec n) → List (Vec n') → Option (CosetF n n')) {X : List (Vec n)}
    {X' : List (Vec n')} {Eb : List (Vec n)} {Eb' : List (Vec n')} {C : CosetF n n'}
    (hC : C.Valid G G') (hY : ∀ y ∈ labelsF G Eb X, realize b y ∈ C.srcSpan b) :
    (step4InstF S G G' X X' Eb Eb' C).LabelsOK G :=
  ⟨hC.linearIndependent, fun g hg => hC.isQIsometry g hg,
    fun y hy => mem_span_rat_of_realize_mem hbli (hY y hy),
    fun z hz => by
      obtain ⟨y', -, rfl⟩ := List.mem_map.1 hz
      exact step4BwdF_mem C y'⟩

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A correct answer realizes its transporter as an optional coset. -/
private theorem step4_optRealizes_of_computes {P P' : Finset E} {r : Option (CosetF n n')}
    (h : ComputesTransporter b b' G G' P P' r) :
    OptRealizes b b' G G' r (span ℝ (P : Set E)) (span ℝ (P' : Set E)) (pointTransporter P P') := by
  rcases r with _ | C
  · exact h.1.1 rfl
  · exact h.2 C rfl

/-- **The instance of Step 4 realizes the instance of Corollary 2** (`AsmInst.Matches`). Let
`projF G Eb`, `projF G' Eb'` realize the projections onto `E`, `E'`, and let `γ` be an isometry
`⟨Y⟩ → ⟨Y'⟩` (`Y = π_E X`) sending the realized `C.src i` to the realized `C.rep i`, with the
target labels in `⟨C.rep⟩_ℚ`. If every fiber comparison `R_D(F_y, F'_{y'})` (`y ∈ Y`, `y' ∈ Y'`)
computes `Iso(F_y, F'_{y'})`, then `step4InstF` realizes `fiberInstance E E' X X' γ`: labels `Y`,
target labels `γ⁻¹ Y'`, the fibers as pieces, and the fiber transporters as pair cosets. -/
theorem step4InstF_matches (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b')
    (S : List (Vec n) → List (Vec n') → Option (CosetF n n')) {X : List (Vec n)}
    {X' : List (Vec n')} {Eb : List (Vec n)} {Eb' : List (Vec n')} {Er E'r : Submodule ℝ E}
    (hπ : ∀ x, realize b (projF G Eb x) = Er.starProjection (realize b x))
    (hπ' : ∀ x, realize b' (projF G' Eb' x) = E'r.starProjection (realize b' x))
    {C : CosetF n n'}
    (γ : SubIso (span ℝ (labels Er (X.map (realize b)).toFinset : Set E))
      (span ℝ (labels E'r (X'.map (realize b')).toFinset : Set E)))
    (hγ : ∀ i, γ (realize b (C.src i)) = realize b' (C.rep i))
    (hsrc : ∀ i, realize b (C.src i) ∈ span ℝ (labels Er (X.map (realize b)).toFinset : Set E))
    (hrep : ∀ i, realize b' (C.rep i) ∈
      span ℝ (labels E'r (X'.map (realize b')).toFinset : Set E))
    (hY' : ∀ y' ∈ labelsF G' Eb' X', y' ∈ span ℚ (Set.range C.rep))
    (hfib : ∀ y ∈ labelsF G Eb X, ∀ y' ∈ labelsF G' Eb' X',
      ComputesTransporter b b' G G' ((fiberF G Eb X y).map (realize b)).toFinset
        ((fiberF G' Eb' X' y').map (realize b')).toFinset
        (rD S G G' (fiberF G Eb X y) (fiberF G' Eb' X' y'))) :
    (step4InstF S G G' X X' Eb Eb' C).Matches b b' G G'
      (fiberInstance Er E'r (X.map (realize b)).toFinset (X'.map (realize b')).toFinset γ) := by
  refine ⟨(toFinset_map_labelsF hπ X).symm, ?_, fun y _ => (toFinset_map_fiberF hbli hπ X y).symm,
    fun z hz => ?_, fun y hy z hz => ?_⟩
  · -- the relabeled target labels `γ⁻¹ Y'`
    show (labels E'r (X'.map (realize b')).toFinset).image γ.symm =
      (((labelsF G' Eb' X').map (step4BwdF C)).map (realize b)).toFinset
    have hl : ∀ z, z ∈ labels E'r (X'.map (realize b')).toFinset ↔
        ∃ y' ∈ labelsF G' Eb' X', realize b' y' = z := by
      intro z
      rw [← toFinset_map_labelsF hπ' X', List.mem_toFinset, List.mem_map]
    ext x
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y', hy', rfl⟩ := (hl z).1 hz
      exact ⟨step4BwdF C y', ⟨y', hy', rfl⟩, realize_step4BwdF hγ hsrc (hY' y' hy')⟩
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
      exact ⟨realize b' y', (hl _).2 ⟨y', hy', rfl⟩,
        (realize_step4BwdF hγ hsrc (hY' y' hy')).symm⟩
  · -- the target pieces `F'_{γ z}`
    obtain ⟨y', -, rfl⟩ := List.mem_map.1 hz
    show fiber E'r (X'.map (realize b')).toFinset (γ (realize b (step4BwdF C y'))) =
      ((fiberF G' Eb' X' (step4FwdF C (step4BwdF C y'))).map (realize b')).toFinset
    rw [toFinset_map_fiberF hbli' hπ' X', realize_step4FwdF hγ (step4BwdF_mem C y')]
  · -- the pair cosets `C_{y, γ z}`
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hz
    have hfb := step4FwdF_step4BwdF hbli' hγ hsrc hrep (hY' y' hy')
    have hγz : γ (realize b (step4BwdF C y')) = realize b' y' := by
      rw [← realize_step4FwdF hγ (step4BwdF_mem C y'), hfb]
    show OptRealizes b b' G G' (step4PairF (step4TableF S G G' (labelsF G Eb X)
        (labelsF G' Eb' X') (fiberF G Eb X) (fiberF G' Eb' X')) C y (step4BwdF C y'))
      (span ℝ (fiber Er (X.map (realize b)).toFinset (realize b y) : Set E))
      (span ℝ (fiber E'r (X'.map (realize b')).toFinset (γ (realize b (step4BwdF C y'))) : Set E))
      (pointTransporter (fiber Er (X.map (realize b)).toFinset (realize b y))
        (fiber E'r (X'.map (realize b')).toFinset (γ (realize b (step4BwdF C y')))))
    have hy0 : y ∈ labelsF G Eb X := hy
    rw [hγz, step4PairF, hfb, step4LookupF_step4TableF S G G' _ _ hy0 hy']
    have h := hfib y hy y' hy'
    rw [toFinset_map_fiberF hbli hπ X y, toFinset_map_fiberF hbli' hπ' X' y'] at h
    exact step4_optRealizes_of_computes h

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- **The pieces of the instance are nonempty and pairwise disjoint** (`AsmInst.PiecesOK`, the
standing assumption of §5.2 used by the call count `asmTree_size_le`): the fibers over distinct
labels are disjoint and each label has a point; on the target side this needs `γ (γ⁻¹ y') = y'`
on the target labels. -/
theorem step4InstF_piecesOK (S : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    {X : List (Vec n)} {X' : List (Vec n')} {Eb : List (Vec n)} {Eb' : List (Vec n')}
    {C : CosetF n n'} (hfb : ∀ y' ∈ labelsF G' Eb' X', step4FwdF C (step4BwdF C y') = y') :
    (step4InstF S G G' X X' Eb Eb' C).PiecesOK := by
  refine ⟨⟨fun y hy => ?_, fun y _ y₂ _ hne x hx hx₂ => ?_⟩,
    ⟨fun z hz => ?_, fun z hz z₂ hz₂ hne x hx hx₂ => ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hy)
    exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true rfl⟩)
  · have h1 := of_decide_eq_true (List.mem_filter.1 hx).2
    have h2 := of_decide_eq_true (List.mem_filter.1 hx₂).2
    exact hne (h1.symm.trans h2)
  · obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hz
    show fiberF G' Eb' X' (step4FwdF C (step4BwdF C y')) ≠ []
    rw [hfb y' hy']
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hy')
    exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true rfl⟩)
  · obtain ⟨y'₁, hy'₁, rfl⟩ := List.mem_map.1 hz
    obtain ⟨y'₂, hy'₂, rfl⟩ := List.mem_map.1 hz₂
    have h1 := of_decide_eq_true (List.mem_filter.1 hx).2
    have h2 := of_decide_eq_true (List.mem_filter.1 hx₂).2
    rw [hfb y'₁ hy'₁] at h1
    rw [hfb y'₂ hy'₂] at h2
    exact hne (congrArg (step4BwdF C) (h1.symm.trans h2))

omit [DecidableEq E] in
/-- On a label coset computed by `step4LabelCosetF` (with the lattice call correct on the label
lattices), `γ (γ⁻¹ y') = y'` for every target label `y'`. -/
theorem step4FwdF_step4BwdF_of_labelCoset (F : PointFilter) (H : HermiteOracle)
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {Y : List (Vec n)}
    {Y' : List (Vec n')} (hL : LatticeCallSpec G G' b b' L (spanBasis H Y) (spanBasis H Y'))
    {C : CosetF n n'} (hC : step4LabelCosetF F H L G G' Y Y' = some C) :
    ∀ y' ∈ Y', step4FwdF C (step4BwdF C y') = y' := by
  classical
  obtain ⟨hCv, hCR⟩ := (computesTransporter_step4LabelCosetF F H hb hb' hbli hbli' hL).2 C hC
  obtain ⟨a, ha⟩ := CosetF.exists_isoOf hb hb' hCv
    (CosetF.isQIsometry_of_mem_group hCv (one_mem C.group))
  have ha' : ∀ i, a (realize b (C.src i)) = realize b' (C.rep i) := fun i => by
    rw [ha, CosetF.image_one]
  intro y' hy'
  refine step4FwdF_step4BwdF hbli' ha' (fun i => subset_span ⟨i, rfl⟩)
    (fun i => subset_span ⟨i, rfl⟩) (mem_span_rat_of_realize_mem hbli' ?_)
  show realize b' y' ∈ span ℝ (Set.range fun i => realize b' (C.rep i))
  rw [← hCR.2.1]
  exact subset_span (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hy')))

omit [DecidableEq E] in
/-- On a label coset computed by `step4LabelCosetF` (with the lattice call correct on the label
lattices), `γ⁻¹ y' ∈ Y` for every target label `y' ∈ Y'`: the representative `γ` carries the
realized `Y` onto the realized `Y'`. -/
theorem step4BwdF_mem_of_labelCoset (F : PointFilter) (H : HermiteOracle)
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {Y : List (Vec n)}
    {Y' : List (Vec n')} (hL : LatticeCallSpec G G' b b' L (spanBasis H Y) (spanBasis H Y'))
    {C : CosetF n n'} (hC : step4LabelCosetF F H L G G' Y Y' = some C) :
    ∀ y' ∈ Y', step4BwdF C y' ∈ Y := by
  classical
  obtain ⟨hCv, hCR⟩ := (computesTransporter_step4LabelCosetF F H hb hb' hbli hbli' hL).2 C hC
  have hV := hCR.1
  have hV' := hCR.2.1
  obtain ⟨a, ha⟩ := CosetF.exists_isoOf hb hb' hCv
    (CosetF.isQIsometry_of_mem_group hCv (one_mem C.group))
  have hγ : ∀ i, (a.congr hV.symm hV'.symm) (realize b (C.src i)) = realize b' (C.rep i) :=
    fun i => by rw [SubIso.congr_apply, ha, CosetF.image_one]
  have hsrc : ∀ i, realize b (C.src i) ∈ span ℝ (((Y.map (realize b)).toFinset : Finset E) :
      Set E) := fun i => by rw [hV]; exact subset_span ⟨i, rfl⟩
  -- the realization of the representative lies in `Iso(Y, Y')`
  have hγT : (a.congr hV.symm hV'.symm) '' ((Y.map (realize b)).toFinset : Set E) =
      ((Y'.map (realize b')).toFinset : Set E) :=
    (hCR.2.2 (a.congr hV.symm hV'.symm)).2 ⟨1, one_mem _, fun i => by rw [hγ i, CosetF.image_one]⟩
  intro y' hy'
  have hy'r : realize b' y' ∈ ((Y'.map (realize b')).toFinset : Set E) :=
    Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hy'))
  have hy'Q : y' ∈ span ℚ (Set.range C.rep) := by
    refine mem_span_rat_of_realize_mem hbli' ?_
    show realize b' y' ∈ span ℝ (Set.range fun i => realize b' (C.rep i))
    rw [← hV']
    exact subset_span hy'r
  have hbwd := realize_step4BwdF hγ hsrc hy'Q
  rw [← hγT] at hy'r
  obtain ⟨z, hzY, hzγ⟩ := hy'r
  rw [← hzγ, (a.congr hV.symm hV'.symm).symm_apply_apply (subset_span hzY)] at hbwd
  obtain ⟨y, hy, hyz⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hzY))
  rw [← hyz] at hbwd
  rw [realize_injective hbli hbwd]
  exact hy

/-- **Lemma 18 for a coset, the witnesses** (Corollary 2). Let `C` realize `Iso(Y, Y')` on
`⟨Y⟩ → ⟨Y'⟩` and let `γ` realize its representative. The label witnesses `γ⁻¹ Iso(Y, Y')` of
Corollary 2 (`fiberWitnesses`) act on `⟨Y⟩` as the realized label group of the instance
(`labelCoset.realizedGroup`): for `g = a ∘ h` (`h` in the group of `C`), `γ⁻¹ ∘ g` is the
realization of `h`. Hence `A(I)` for the witnesses lies in `A(I)` for the realized label group. -/
theorem step4_assembled_fiberWitnesses_subset
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (S : List (Vec n) → List (Vec n') → Option (CosetF n n')) {X : List (Vec n)}
    {X' : List (Vec n')} {Eb : List (Vec n)} {Eb' : List (Vec n')} {Er E'r : Submodule ℝ E}
    {C : CosetF n n'} (hC : C.Valid G G')
    (hT : C.Realizes b b' (span ℝ (labels Er (X.map (realize b)).toFinset : Set E))
      (span ℝ (labels E'r (X'.map (realize b')).toFinset : Set E))
      (pointTransporter (labels Er (X.map (realize b)).toFinset)
        (labels E'r (X'.map (realize b')).toFinset)))
    (γ : SubIso (span ℝ (labels Er (X.map (realize b)).toFinset : Set E))
      (span ℝ (labels E'r (X'.map (realize b')).toFinset : Set E)))
    (hγ : ∀ i, γ (realize b (C.src i)) = realize b' (C.rep i)) (J : IndexedPoints E) :
    J.assembled (fiberWitnesses Er E'r (X.map (realize b)).toFinset
        (X'.map (realize b')).toFinset γ) ⊆
      J.assembled ((step4InstF S G G' X X' Eb Eb' C).labelCoset.realizedGroup b) := by
  obtain ⟨hV, -, hTg⟩ := hT
  set I := step4InstF S G G' X X' Eb Eb' C with hI
  have hv : I.labelCoset.Valid G G := ⟨hC.linearIndependent, fun _ _ => rfl, hC.isQIsometry⟩
  intro u hu
  obtain ⟨k, ⟨g, hg, rfl⟩, hku⟩ := J.mem_assembled.1 hu
  obtain ⟨h, hh, hgh⟩ := (hTg g).1 hg
  have hhQ : IsQIsometry (I.labelCoset.gram G) h := CosetF.isQIsometry_of_mem_group hv hh
  refine J.mem_assembled.2 ⟨CosetF.srcIso hb I.labelCoset h,
    (I.mem_realizedGroup_iff hb hv).2 ⟨h, hh, rfl⟩, ?_⟩
  have hw : (g.trans γ.symm).congr hV hV = CosetF.srcIso hb I.labelCoset h := by
    apply CosetF.eq_of_apply_src_eq
    intro i
    have e : CosetF.srcIso hb I.labelCoset h (realize b (C.src i)) =
        realize b (C.srcImage h i) :=
      CosetF.srcIso_apply hb hhQ i
    have hmem : realize b (C.srcImage h i) ∈
        span ℝ (labels Er (X.map (realize b)).toFinset : Set E) := by
      rw [hV]
      exact CosetF.realize_srcImage_mem_srcSpan C h i
    have himg : γ (realize b (C.srcImage h i)) = realize b' (C.image h i) := by
      rw [CosetF.srcImage_eq_colComb, apply_realize_colComb_ratMat, CosetF.realize_image]
      simp only [hγ]
    have key : γ.symm (g (realize b (C.src i))) = realize b (C.srcImage h i) := by
      rw [hgh i, ← himg, γ.symm_apply_apply hmem]
    exact key.trans e.symm
  rw [asm_admissible_congr J (g := g.trans γ.symm) (g' := CosetF.srcIso hb I.labelCoset h)
    (fun y _ => DFunLike.congr_fun hw y)] at hku
  exact hku

end Instance

/-! ### Correctness of Step 4 (Corollary 2 with Lemma 18) -/

section Correctness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- Rebasing a valid coset realizing `Iso(X, X')` to the basis `spanBasis H X` of `ℤX` succeeds,
and the rebased coset is valid, has that basis, and realizes `Iso(X, X')`
(`rebaseList_spanBasis_of_carries`). -/
theorem step4_rebase (H : HermiteOracle) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    {X : List (Vec n)} {X' : List (Vec n')} {D : CosetF n n'} (hD : D.Valid G G')
    (hDR : D.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
      (span ℝ ((X'.map (realize b')).toFinset : Set E))
      (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset)) :
    ∃ C, D.rebaseList (spanBasis H X) = some C ∧ C.Valid G G' ∧
      List.ofFn C.src = spanBasis H X ∧
      C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
        (span ℝ ((X'.map (realize b')).toFinset : Set E))
        (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) := by
  obtain ⟨hDs, hDr, hDT⟩ := CosetF.realizes_iff.1 hDR
  obtain ⟨C, hC, hCv, hCb, hCs, hCr, hCreal⟩ := rebaseList_spanBasis_of_carries H hb hb' hbli
    (asm_coe_toFinset_map (realize b) X) hD hDs.symm hDr.symm
    (fun u hu => by rw [← hDT] at hu; exact hu)
  exact ⟨C, hC, hCv, hCb, CosetF.realizes_iff.2 ⟨hCs.symm, hCr.symm, by rw [hCreal]; exact hDT⟩⟩

/-- **The instance of Lemma 18 at a nonempty label coset** (Corollary 2; the core of
`step4WithF_spec`, without the hypotheses on the small sides). Let `b`, `b'` be independent
families with Gram matrices `G`, `G'` in rational forms `Q`, `Q'`, and `X`, `X'` duplicate-free.
If the lattice call is correct on the label lattices `ℤY`, `ℤY'` (`Y = π_E X`, `Y' = π_{E'} X'`)
and the finite solver is correct at the executed fiber comparisons, then for a nonempty label coset
`C_Y` the instance `step4InstF` has valid label data, and there is a realization `γ` of the
representative of `C_Y` for which the instance realizes `fiberInstance E E' X X' γ` of Corollary 2
and the label witnesses `γ⁻¹ Iso(Y, Y')` act on the labels as the realized label group of the
instance (`step4InstF_labelsOK`, `step4InstF_matches`, `step4_assembled_fiberWitnesses_subset`). -/
theorem step4InstF_spec_of_labelCoset (F : PointFilter) (H : HermiteOracle)
    {S L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {Eb : List (Vec n)}
    {Eb' : List (Vec n')}
    (hL : LatticeCallSpec G G' b b' L (spanBasis H (labelsF G Eb X))
      (spanBasis H (labelsF G' Eb' X')))
    (hS : ∀ p ∈ step4CallsWithF F H L G G' X X' Eb Eb',
      ComputesTransporter b b' G G'
        ((step4SolverArgsWithF G G' X X' Eb Eb' p).1.map (realize b)).toFinset
        ((step4SolverArgsWithF G G' X X' Eb Eb' p).2.map (realize b')).toFinset
        (S (step4SolverArgsWithF G G' X X' Eb Eb' p).1
          (step4SolverArgsWithF G G' X X' Eb Eb' p).2))
    {C : CosetF n n'}
    (hC : step4LabelCosetF F H L G G' (labelsF G Eb X) (labelsF G' Eb' X') = some C) :
    (step4InstF S G G' X X' Eb Eb' C).LabelsOK G ∧
      ∃ γ : SubIso (span ℝ (labels (span ℝ (realize b '' {x | x ∈ Eb}))
          (X.map (realize b)).toFinset : Set E))
        (span ℝ (labels (span ℝ (realize b' '' {x | x ∈ Eb'}))
          (X'.map (realize b')).toFinset : Set E)),
        (step4InstF S G G' X X' Eb Eb' C).Matches b b' G G'
          (fiberInstance (span ℝ (realize b '' {x | x ∈ Eb}))
            (span ℝ (realize b' '' {x | x ∈ Eb'})) (X.map (realize b)).toFinset
            (X'.map (realize b')).toFinset γ) ∧
        ∀ J : IndexedPoints E,
          J.assembled (fiberWitnesses (span ℝ (realize b '' {x | x ∈ Eb}))
              (span ℝ (realize b' '' {x | x ∈ Eb'})) (X.map (realize b)).toFinset
              (X'.map (realize b')).toFinset γ) ⊆
            J.assembled ((step4InstF S G G' X X' Eb Eb' C).labelCoset.realizedGroup b) := by
  have hπ := realize_projF_eq_starProjection hQ hb hbQ Eb
  have hπ' := realize_projF_eq_starProjection hQ' hb' hbQ' Eb'
  have hYr := toFinset_map_labelsF hπ X
  have hY'r := toFinset_map_labelsF hπ' X'
  have hlab := computesTransporter_step4LabelCosetF F H hb hb' hbli hbli' hL
  rw [hYr, hY'r] at hlab
  obtain ⟨hCv, hCR⟩ := hlab.2 C hC
  have hV := hCR.1
  have hV' := hCR.2.1
  obtain ⟨a, ha⟩ := CosetF.exists_isoOf hb hb' hCv
    (CosetF.isQIsometry_of_mem_group hCv (one_mem C.group))
  have hγ : ∀ i, (a.congr hV.symm hV'.symm) (realize b (C.src i)) = realize b' (C.rep i) :=
    fun i => by rw [SubIso.congr_apply, ha, CosetF.image_one]
  have hsrc : ∀ i, realize b (C.src i) ∈ span ℝ
      (labels (span ℝ (realize b '' {x | x ∈ Eb})) (X.map (realize b)).toFinset : Set E) :=
    fun i => by rw [hV]; exact subset_span ⟨i, rfl⟩
  have hrep : ∀ i, realize b' (C.rep i) ∈ span ℝ
      (labels (span ℝ (realize b' '' {x | x ∈ Eb'})) (X'.map (realize b')).toFinset : Set E) :=
    fun i => by rw [hV']; exact subset_span ⟨i, rfl⟩
  have hY' : ∀ y' ∈ labelsF G' Eb' X', y' ∈ span ℚ (Set.range C.rep) := by
    intro y' hy'
    refine mem_span_rat_of_realize_mem hbli' ?_
    show realize b' y' ∈ span ℝ (Set.range fun i => realize b' (C.rep i))
    rw [← hV', ← hY'r]
    exact subset_span (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hy')))
  have hYsrc : ∀ y ∈ labelsF G Eb X, realize b y ∈ C.srcSpan b := by
    intro y hy
    show realize b y ∈ span ℝ (Set.range fun i => realize b (C.src i))
    rw [← hV, ← hYr]
    exact subset_span (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hy)))
  have hfib : ∀ y ∈ labelsF G Eb X, ∀ y' ∈ labelsF G' Eb' X',
      ComputesTransporter b b' G G' ((fiberF G Eb X y).map (realize b)).toFinset
        ((fiberF G' Eb' X' y').map (realize b')).toFinset
        (rD S G G' (fiberF G Eb X y) (fiberF G' Eb' X' y')) := by
    intro y hy y' hy'
    refine computesTransporter_rD hQ hQ' hb hb' hbQ hbQ' hbli hbli'
      (F := fiberF G Eb X y) (F' := fiberF G' Eb' X' y') (hX.filter _) (hX'.filter _)
      fun hlen hform => ?_
    have hp : (y, y') ∈ step4CallsWithF F H L G G' X X' Eb Eb' := by
      rw [step4CallsWithF, ite_eq_left (by rw [hC]; rfl)]
      refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨y, hy, List.mem_map.2 ⟨y', hy', rfl⟩⟩, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlen, hform⟩
    have h := hS _ hp
    simp only [step4SolverArgsWithF] at h
    exact h
  exact ⟨step4InstF_labelsOK hbli S hCv hYsrc, a.congr hV.symm hV'.symm,
    step4InstF_matches hbli hbli' S hπ hπ' _ hγ hsrc hrep hY' hfib,
    fun J => step4_assembled_fiberWitnesses_subset hb S hCv hCR _ hγ J⟩

/-- **Lemma 18 at a nonempty label coset** (Corollary 2 with Lemma 18; the core of
`step4WithF_spec`). Under the hypotheses of `step4WithF_spec`, for a nonempty label coset `C_Y`,
Lemma 18 (`assemblyF` with fuel `dim ⟨Y⟩`) on the instance `step4InstF` returns `none` exactly
when `Iso(X, X') = ∅`, and otherwise a valid coset realizing `Iso(X, X')` on `⟨X⟩ → ⟨X'⟩`, by the
sandwich `Iso(X, X') ⊆ A(I) ⊆ D(I) ⊆ Iso(X, X')` (`step4InstF_spec_of_labelCoset`,
`pointTransporter_subset_assembled_fiberInstance`, `assemblyF_correct`). -/
theorem step4WithF_assemblyF_spec (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) {S L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {Eb : List (Vec n)}
    {Eb' : List (Vec n')}
    (hEV : span ℝ (realize b '' {x | x ∈ Eb}) ≤ span ℝ ((X.map (realize b)).toFinset : Set E))
    (hE'V : span ℝ (realize b' '' {x | x ∈ Eb'}) ≤
      span ℝ ((X'.map (realize b')).toFinset : Set E))
    (hint : ∀ u ∈ pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset,
      (span ℝ (realize b '' {x | x ∈ Eb})).map u.toLinearMap =
        span ℝ (realize b' '' {x | x ∈ Eb'}))
    (hL : LatticeCallSpec G G' b b' L (spanBasis H (labelsF G Eb X))
      (spanBasis H (labelsF G' Eb' X')))
    (hS : ∀ p ∈ step4CallsWithF F H L G G' X X' Eb Eb',
      ComputesTransporter b b' G G'
        ((step4SolverArgsWithF G G' X X' Eb Eb' p).1.map (realize b)).toFinset
        ((step4SolverArgsWithF G G' X X' Eb Eb' p).2.map (realize b')).toFinset
        (S (step4SolverArgsWithF G G' X X' Eb Eb' p).1
          (step4SolverArgsWithF G G' X X' Eb Eb' p).2))
    {C : CosetF n n'}
    (hC : step4LabelCosetF F H L G G' (labelsF G Eb X) (labelsF G' Eb' X') = some C) :
    (assemblyF Bs F O H C.d G G' (step4InstF S G G' X X' Eb Eb' C) = none ↔
        pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅) ∧
      ∀ D, assemblyF Bs F O H C.d G G' (step4InstF S G G' X X' Eb Eb' C) = some D →
        D.Valid G G' ∧ D.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
          (span ℝ ((X'.map (realize b')).toFinset : Set E))
          (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) := by
  obtain ⟨hLab, γ, hM, hW⟩ :=
    step4InstF_spec_of_labelCoset F H hQ hQ' hb hb' hbQ hbQ' hbli hbli' hX hX' hL hS hC
  obtain ⟨hA1, hA2, hA3⟩ := assemblyF_correct Bs F O H hQ hb hbQ hb' hbli hbli' (le_refl C.d) hM
    hLab
  have hIso := (pointTransporter_subset_assembled_fiberInstance hEV hE'V hint γ).trans (hW _)
  refine ⟨⟨fun hn => Set.subset_empty_iff.1 (hIso.trans (hA1 hn).le), hA2⟩, fun D hD => ?_⟩
  obtain ⟨hDv, T, hT, hAT, hTP⟩ := hA3 D hD
  have hTeq : T =
      pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset :=
    hTP.antisymm (hIso.trans hAT)
  rw [hTeq] at hT
  exact ⟨hDv, hT⟩

/-- **Step 4 of `Shell_D`, correctness, for given small sides** (Corollary 2 with Lemma 18). Let
`b`, `b'` be independent families with Gram matrices `G`, `G'` in rational forms `Q`, `Q'`,
`X`, `X'` duplicate-free, and let `Eb`, `Eb'` be lists whose real spans `E ≤ ⟨X⟩`, `E' ≤ ⟨X'⟩`
are carried onto each other by every element of `Iso(X, X')`. If the lattice call is correct on
the label lattices `ℤY`, `ℤY'` (`Y = π_E X`, `Y' = π_{E'} X'`) and the finite solver is correct at
the executed fiber comparisons, then `step4WithF` is `none` exactly when `Iso(X, X') = ∅`, and
otherwise a valid compact coset with reference basis `spanBasis H X` realizing `Iso(X, X')` on
`⟨X⟩ → ⟨X'⟩`. Proof: `C_Y` computes `Iso(Y, Y')`; for its representative `γ`, the instance
`step4InstF` realizes `fiberInstance E E' X X' γ` with the realized label group of `C_Y`, and
Lemma 18 gives `A(I) ⊆ D(I) ⊆ Iso(X, X')`, while Corollary 2 gives `Iso(X, X') ⊆ A(I)`
(`pointTransporter_subset_assembled_fiberInstance`, `step4_assembled_fiberWitnesses_subset`); an
empty `C_Y` forces `Iso(X, X') = ∅` (`pointTransporter_eq_empty_of_labels`). -/
theorem step4WithF_spec (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) {S L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {Eb : List (Vec n)}
    {Eb' : List (Vec n')}
    (hEV : span ℝ (realize b '' {x | x ∈ Eb}) ≤ span ℝ ((X.map (realize b)).toFinset : Set E))
    (hE'V : span ℝ (realize b' '' {x | x ∈ Eb'}) ≤
      span ℝ ((X'.map (realize b')).toFinset : Set E))
    (hint : ∀ u ∈ pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset,
      (span ℝ (realize b '' {x | x ∈ Eb})).map u.toLinearMap =
        span ℝ (realize b' '' {x | x ∈ Eb'}))
    (hL : LatticeCallSpec G G' b b' L (spanBasis H (labelsF G Eb X))
      (spanBasis H (labelsF G' Eb' X')))
    (hS : ∀ p ∈ step4CallsWithF F H L G G' X X' Eb Eb',
      ComputesTransporter b b' G G'
        ((step4SolverArgsWithF G G' X X' Eb Eb' p).1.map (realize b)).toFinset
        ((step4SolverArgsWithF G G' X X' Eb Eb' p).2.map (realize b')).toFinset
        (S (step4SolverArgsWithF G G' X X' Eb Eb' p).1
          (step4SolverArgsWithF G G' X X' Eb Eb' p).2)) :
    (step4WithF Bs F O H S L G G' X X' Eb Eb' = none ↔
        pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅) ∧
      ∀ C, step4WithF Bs F O H S L G G' X X' Eb Eb' = some C →
        C.Valid G G' ∧ List.ofFn C.src = spanBasis H X ∧
          C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
            (span ℝ ((X'.map (realize b')).toFinset : Set E))
            (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) := by
  have hlab := computesTransporter_step4LabelCosetF F H hb hb' hbli hbli' hL
  rw [toFinset_map_labelsF (realize_projF_eq_starProjection hQ hb hbQ Eb) X,
    toFinset_map_labelsF (realize_projF_eq_starProjection hQ' hb' hbQ' Eb') X'] at hlab
  -- the assembly at a nonempty label coset
  have hmain := fun {CY : CosetF n n'}
      (hCY : step4LabelCosetF F H L G G' (labelsF G Eb X) (labelsF G' Eb' X') = some CY) =>
    step4WithF_assemblyF_spec Bs F O H hQ hQ' hb hb' hbQ hbQ' hbli hbli' hX hX' hEV hE'V hint hL
      hS hCY
  have hsome : ∀ C, step4WithF Bs F O H S L G G' X X' Eb Eb' = some C →
      C.Valid G G' ∧ List.ofFn C.src = spanBasis H X ∧
        C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
          (span ℝ ((X'.map (realize b')).toFinset : Set E))
          (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) := by
    intro C hC
    simp only [step4WithF, Option.bind_eq_some_iff] at hC
    obtain ⟨CY, hCY, D, hD, hDC⟩ := hC
    obtain ⟨hDv, hDR⟩ := (hmain hCY).2 D hD
    obtain ⟨C', hC', hC'v, hC'b, hC'R⟩ := step4_rebase H hb hb' hbli hDv hDR
    rw [hC'] at hDC
    cases hDC
    exact ⟨hC'v, hC'b, hC'R⟩
  refine ⟨⟨fun hnone => ?_, fun hempty => ?_⟩, hsome⟩
  · rcases hCY : step4LabelCosetF F H L G G' (labelsF G Eb X) (labelsF G' Eb' X') with _ | CY
    · exact pointTransporter_eq_empty_of_labels hEV hE'V hint (hlab.1.1 hCY)
    · rcases hD : assemblyF Bs F O H CY.d G G' (step4InstF S G G' X X' Eb Eb' CY) with _ | D
      · exact (hmain hCY).1.1 hD
      · exfalso
        obtain ⟨hDv, hDR⟩ := (hmain hCY).2 D hD
        obtain ⟨C, hC, -⟩ := step4_rebase H hb hb' hbli hDv hDR
        have hval : step4WithF Bs F O H S L G G' X X' Eb Eb' = some C := by
          rw [step4WithF, hCY, Option.bind_some, hD, Option.bind_some, hC]
        rw [hval] at hnone
        exact Option.some_ne_none C hnone
  · rcases hCY : step4LabelCosetF F H L G G' (labelsF G Eb X) (labelsF G' Eb' X') with _ | CY
    · rw [step4WithF, hCY, Option.bind_none]
    · rw [step4WithF, hCY, Option.bind_some, (hmain hCY).1.2 hempty, Option.bind_none]

/-- **Step 4 of `Shell_D`, correctness, at an intrinsic cut** (Corollary 2). As
`step4WithF_spec`, for the small sides `smallSideF` of independent cut bases `W`, `W'` whose real
spans lie in `⟨X⟩`, `⟨X'⟩` and are carried onto each other by every element of `Iso(X, X')`: the
small sides are then intrinsic as well (`map_smallSide_of_map`). -/
theorem step4F_spec_of_intrinsic (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) {S L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {W : List (Vec n)} {W' : List (Vec n')}
    (hWli : LinearIndependent ℚ W.get) (hW'li : LinearIndependent ℚ W'.get)
    (hWV : span ℝ (realize b '' {x | x ∈ W}) ≤ span ℝ ((X.map (realize b)).toFinset : Set E))
    (hW'V : span ℝ (realize b' '' {x | x ∈ W'}) ≤
      span ℝ ((X'.map (realize b')).toFinset : Set E))
    (hint : ∀ u ∈ pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset,
      (span ℝ (realize b '' {x | x ∈ W})).map u.toLinearMap =
        span ℝ (realize b' '' {x | x ∈ W'}))
    (hL : LatticeCallSpec G G' b b' L (step4LatticeArgsF H G G' X X' W W').1
      (step4LatticeArgsF H G G' X X' W W').2)
    (hS : ∀ p ∈ step4CallsF F H L G G' X X' W W',
      ComputesTransporter b b' G G'
        ((step4SolverArgsF H G G' X X' W W' p).1.map (realize b)).toFinset
        ((step4SolverArgsF H G G' X X' W W' p).2.map (realize b')).toFinset
        (S (step4SolverArgsF H G G' X X' W W' p).1 (step4SolverArgsF H G G' X X' W W' p).2)) :
    (step4F Bs F O H S L G G' X X' W W' = none ↔
        pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅) ∧
      ∀ C, step4F Bs F O H S L G G' X X' W W' = some C →
        C.Valid G G' ∧ List.ofFn C.src = spanBasis H X ∧
          C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
            (span ℝ ((X'.map (realize b')).toFinset : Set E))
            (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) := by
  have hE := span_realize_smallSideF H hQ hb hbQ hbli hWli hWV
  have hE' := span_realize_smallSideF H hQ' hb' hbQ' hbli' hW'li hW'V
  refine step4WithF_spec Bs F O H hQ hQ' hb hb' hbQ hbQ' hbli hbli' hX hX'
    (Eb := smallSideF H G X W) (Eb' := smallSideF H G' X' W') ?_ ?_ ?_ hL hS
  · rw [hE]
    exact step4_smallSide_le hWV
  · rw [hE']
    exact step4_smallSide_le hW'V
  · intro u hu
    rw [hE, hE']
    exact map_smallSide_of_map hWV (hint u hu)

/-- **Step 4 of `Shell_D` at the cuts of Step 2, correctness.** As `step4F_spec_of_intrinsic`,
for independent `W`, `W'` realizing the real cuts `realCut Xr ρ` and `realCut X'r ρ'` with
`ρ² = ρ'²` (Lemma 7: `span_realize_of_branchF_eq_cut`); the cut is intrinsic (`map_realCut`,
`realCut_eq_of_sq_eq`). -/
theorem step4F_spec_of_realCut (Bs : BalancedSplit) (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) {S L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {W : List (Vec n)} {W' : List (Vec n')}
    (hWli : LinearIndependent ℚ W.get) (hW'li : LinearIndependent ℚ W'.get) {ρ ρ' : ℝ}
    (hρρ' : ρ ^ 2 = ρ' ^ 2)
    (hW : span ℝ (realize b '' {x | x ∈ W}) = realCut (X.map (realize b)).toFinset ρ)
    (hW' : span ℝ (realize b' '' {x | x ∈ W'}) = realCut (X'.map (realize b')).toFinset ρ')
    (hL : LatticeCallSpec G G' b b' L (step4LatticeArgsF H G G' X X' W W').1
      (step4LatticeArgsF H G G' X X' W W').2)
    (hS : ∀ p ∈ step4CallsF F H L G G' X X' W W',
      ComputesTransporter b b' G G'
        ((step4SolverArgsF H G G' X X' W W' p).1.map (realize b)).toFinset
        ((step4SolverArgsF H G G' X X' W W' p).2.map (realize b')).toFinset
        (S (step4SolverArgsF H G G' X X' W W' p).1 (step4SolverArgsF H G G' X X' W W' p).2)) :
    (step4F Bs F O H S L G G' X X' W W' = none ↔
        pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅) ∧
      ∀ C, step4F Bs F O H S L G G' X X' W W' = some C →
        C.Valid G G' ∧ List.ofFn C.src = spanBasis H X ∧
          C.Realizes b b' (span ℝ ((X.map (realize b)).toFinset : Set E))
            (span ℝ ((X'.map (realize b')).toFinset : Set E))
            (pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset) :=
  step4F_spec_of_intrinsic Bs F O H hQ hQ' hb hb' hbQ hbQ' hbli hbli' hX hX' hWli hW'li
    (by rw [hW]; exact realCut_le_span ρ) (by rw [hW']; exact realCut_le_span ρ')
    (fun u hu => by rw [hW, hW', ← realCut_eq_of_sq_eq _ hρρ']; exact map_realCut hu ρ) hL hS

/-- **Step 4 of `Shell_D` in the Step 4 branch, correctness** (Corollary 2, the Step 4 case of
Proposition 2). If Steps 1–2 select Step 4, `branchF Fd H D G G' X X' rho2 rho2' = .cut4 W W'`
(duplicate-free `X`, `X'`, `ρ² = rho2`), then with the lattice call correct on the label lattices
and the finite solver correct at the executed fiber comparisons, `step4F` returns `none` exactly
when `Iso(X, X') = ∅`, and otherwise a valid compact coset with reference basis `spanBasis H X`
realizing `Iso(X, X')`. -/
theorem step4F_spec_of_branchF_eq_cut4 (Bs : BalancedSplit) (F : PointFilter)
    (O : MembershipOracle) (Fd : ShrunkSubspaceOracle) (H : HermiteOracle)
    {S L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {D : ℕ} {rho2 rho2' : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) {W : List (Vec n)} {W' : List (Vec n')}
    (hbr : branchF Fd H D G G' X X' rho2 rho2' = .cut4 W W')
    (hL : LatticeCallSpec G G' b b' L (step4LatticeArgsF H G G' X X' W W').1
      (step4LatticeArgsF H G G' X X' W W').2)
    (hS : ∀ p ∈ step4CallsF F H L G G' X X' W W',
      ComputesTransporter b b' G G'
        ((step4SolverArgsF H G G' X X' W W' p).1.map (realize b)).toFinset
        ((step4SolverArgsF H G G' X X' W W' p).2.map (realize b')).toFinset
        (S (step4SolverArgsF H G G' X X' W W' p).1 (step4SolverArgsF H G G' X X' W W' p).2)) :
    (step4F Bs F O H S L G G' X X' W W' = none ↔
        pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅) ∧
      ∀ C, step4F Bs F O H S L G G' X X' W W' = some C →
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
  have hrho : rho2 = rho2' := (branchTestsPass_of_branchF hne hnl).rho2_eq
  have hρ' : ρ ^ 2 = rho2' := by rw [hρ, hrho]
  obtain ⟨hW, hW'⟩ := span_realize_of_branchF_eq_cut hb hb' hbli hbli' hX hX' hρ hρ' (Or.inr hbr)
  have hWli : LinearIndependent ℚ W.get := by
    rw [(eq_starCutF_of_branchF_eq_cut4 hbr).1]
    exact linearIndependent_starCutF Fd H G X rho2
  have hW'li : LinearIndependent ℚ W'.get := by
    rw [(eq_starCutF_of_branchF_eq_cut4 hbr).2]
    exact linearIndependent_starCutF Fd H G' X' rho2'
  exact step4F_spec_of_realCut Bs F O H hQ hQ' hb hb' hbQ hbQ' hbli hbli' hX hX' hWli hW'li rfl
    hW hW' hL hS

end Correctness

/-! ### The executed calls and the potential tree (Lemma 19) -/

section Calls

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The arguments of an executed fiber comparison, realized**: the centered fibers
`F_y − o`, `F'_{y'} − o'` of the realized configurations. -/
theorem toFinset_map_step4SolverArgsWithF (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') (X : List (Vec n)) (X' : List (Vec n'))
    (Eb : List (Vec n)) (Eb' : List (Vec n')) (p : Vec n × Vec n') :
    ((step4SolverArgsWithF G G' X X' Eb Eb' p).1.map (realize b)).toFinset =
        centered (fiber (span ℝ (realize b '' {x | x ∈ Eb})) (X.map (realize b)).toFinset
          (realize b p.1)) ∧
      ((step4SolverArgsWithF G G' X X' Eb Eb' p).2.map (realize b')).toFinset =
        centered (fiber (span ℝ (realize b' '' {x | x ∈ Eb'})) (X'.map (realize b')).toFinset
          (realize b' p.2)) := by
  refine ⟨?_, ?_⟩
  · show ((centeredF G (fiberF G Eb X p.1)).map (realize b)).toFinset = _
    rw [toFinset_map_centeredF hQ hb hbQ,
      toFinset_map_fiberF hbli (realize_projF_eq_starProjection hQ hb hbQ Eb)]
  · show ((centeredF G' (fiberF G' Eb' X' p.2)).map (realize b')).toFinset = _
    rw [toFinset_map_centeredF hQ' hb' hbQ',
      toFinset_map_fiberF hbli' (realize_projF_eq_starProjection hQ' hb' hbQ' Eb')]

/-- **The arguments of an executed fiber comparison, realized** (at the cut bases `W`, `W'`):
the centered fibers over the small sides `smallSide W ⟨X⟩`, `smallSide W' ⟨X'⟩`. -/
theorem toFinset_map_step4SolverArgsF (H : HermiteOracle) (hQ : IsRationalForm Q)
    (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} {W : List (Vec n)} {W' : List (Vec n')}
    (hWli : LinearIndependent ℚ W.get) (hW'li : LinearIndependent ℚ W'.get)
    (hWV : span ℝ (realize b '' {x | x ∈ W}) ≤ span ℝ ((X.map (realize b)).toFinset : Set E))
    (hW'V : span ℝ (realize b' '' {x | x ∈ W'}) ≤
      span ℝ ((X'.map (realize b')).toFinset : Set E)) (p : Vec n × Vec n') :
    ((step4SolverArgsF H G G' X X' W W' p).1.map (realize b)).toFinset =
        centered (fiber (smallSide (span ℝ (realize b '' {x | x ∈ W}))
          (span ℝ ((X.map (realize b)).toFinset : Set E))) (X.map (realize b)).toFinset
          (realize b p.1)) ∧
      ((step4SolverArgsF H G G' X X' W W' p).2.map (realize b')).toFinset =
        centered (fiber (smallSide (span ℝ (realize b' '' {x | x ∈ W'}))
          (span ℝ ((X'.map (realize b')).toFinset : Set E))) (X'.map (realize b')).toFinset
          (realize b' p.2)) := by
  rw [← span_realize_smallSideF H hQ hb hbQ hbli hWli hWV,
    ← span_realize_smallSideF H hQ' hb' hbQ' hbli' hW'li hW'V]
  exact toFinset_map_step4SolverArgsWithF hQ hQ' hb hb' hbQ hbQ' hbli hbli' X X' _ _ p

/-- **The executed fiber comparisons are among the potential ones** (Lemma 19: "early
rejections only remove calls"). The realized label pairs `(y, y')` of the executed fiber
comparisons form a sub-multiset of `fiberPairs E X E' X'` (the label pairs whose fibers have
equal size): they are distinct, and each has fibers of equal size. -/
theorem subperm_step4CallsWithF (F : PointFilter) (H : HermiteOracle)
    (L : List (Vec n) → List (Vec n') → Option (CosetF n n')) (hQ : IsRationalForm Q)
    (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) (Eb : List (Vec n))
    (Eb' : List (Vec n')) :
    ((step4CallsWithF F H L G G' X X' Eb Eb').map fun p => (realize b p.1, realize b' p.2)).Subperm
      (fiberPairs (span ℝ (realize b '' {x | x ∈ Eb})) (X.map (realize b)).toFinset
        (span ℝ (realize b' '' {x | x ∈ Eb'})) (X'.map (realize b')).toFinset) := by
  have hπ := realize_projF_eq_starProjection hQ hb hbQ Eb
  have hπ' := realize_projF_eq_starProjection hQ' hb' hbQ' Eb'
  unfold step4CallsWithF
  split_ifs
  · apply List.Nodup.subperm
    · refine List.Nodup.map_on ?_ (List.Nodup.filter _ ?_)
      · intro p _ q _ hpq
        simp only [Prod.mk.injEq] at hpq
        exact Prod.ext (realize_injective hbli hpq.1) (realize_injective hbli' hpq.2)
      · rw [List.nodup_flatMap]
        refine ⟨fun y _ => (List.nodup_dedup _).map fun a c h => (Prod.mk.inj h).2, ?_⟩
        refine (List.nodup_dedup _).imp fun {y₁ y₂} hne => ?_
        intro q hq₁ hq₂
        obtain ⟨c₁, -, rfl⟩ := List.mem_map.1 hq₁
        obtain ⟨c₂, -, hc⟩ := List.mem_map.1 hq₂
        exact hne (Prod.mk.inj hc).1.symm
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      obtain ⟨hpY, hpc⟩ := List.mem_filter.1 hp
      obtain ⟨y, hy, hpy⟩ := List.mem_flatMap.1 hpY
      obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hpy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc
      rw [fiberPairs, Finset.mem_toList, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← toFinset_map_labelsF hπ X]
        exact List.mem_toFinset.2 (List.mem_map_of_mem hy)
      · rw [← toFinset_map_labelsF hπ' X']
        exact List.mem_toFinset.2 (List.mem_map_of_mem hy')
      · rw [← toFinset_map_fiberF hbli hπ X, ← toFinset_map_fiberF hbli' hπ' X',
          card_toFinset_map hbli (X := fiberF G Eb X y) (hX.filter _),
          card_toFinset_map hbli' (X := fiberF G' Eb' X' y') (hX'.filter _)]
        exact hpc.1
  · exact List.nil_subperm

/-- **The label lattice call, realized**: `L` is called on bases of the label lattices
`ℤY = ℤ π_E X` and `ℤY' = ℤ π_{E'} X'` over the small sides. -/
theorem latticeOf_step4LatticeArgsF (H : HermiteOracle) (hQ : IsRationalForm Q)
    (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} {W : List (Vec n)} {W' : List (Vec n')}
    (hWli : LinearIndependent ℚ W.get) (hW'li : LinearIndependent ℚ W'.get)
    (hWV : span ℝ (realize b '' {x | x ∈ W}) ≤ span ℝ ((X.map (realize b)).toFinset : Set E))
    (hW'V : span ℝ (realize b' '' {x | x ∈ W'}) ≤
      span ℝ ((X'.map (realize b')).toFinset : Set E)) :
    latticeOf b (step4LatticeArgsF H G G' X X' W W').1 =
        AddSubgroup.closure (labels (smallSide (span ℝ (realize b '' {x | x ∈ W}))
          (span ℝ ((X.map (realize b)).toFinset : Set E))) (X.map (realize b)).toFinset : Set E) ∧
      latticeOf b' (step4LatticeArgsF H G G' X X' W W').2 =
        AddSubgroup.closure (labels (smallSide (span ℝ (realize b' '' {x | x ∈ W'}))
          (span ℝ ((X'.map (realize b')).toFinset : Set E)))
          (X'.map (realize b')).toFinset : Set E) := by
  refine ⟨?_, ?_⟩
  · show latticeOf b (spanBasis H (labelsF G (smallSideF H G X W) X)) = _
    rw [latticeOf_spanBasis, latticeOf, ← asm_coe_toFinset_map,
      toFinset_map_labelsF (realize_projF_eq_starProjection hQ hb hbQ _) X,
      span_realize_smallSideF H hQ hb hbQ hbli hWli hWV]
  · show latticeOf b' (spanBasis H (labelsF G' (smallSideF H G' X' W') X')) = _
    rw [latticeOf_spanBasis, latticeOf, ← asm_coe_toFinset_map,
      toFinset_map_labelsF (realize_projF_eq_starProjection hQ' hb' hbQ' _) X',
      span_realize_smallSideF H hQ' hb' hbQ' hbli' hW'li hW'V]

/-- **The executed recursive calls of Step 4 are among the children of the potential tree**
(Lemma 19, as in `exists_finiteTree_succ_step5`). In the Step 4 branch, the node
`finiteTree (k + 1) D Xr ρ X'r ρ'` has children `(labelLattice, T) :: L₂`, where `T` is the
potential tree of the executed label lattice call (on the realized `step4LatticeArgsF`), and the
potential subtrees of the executed fiber comparisons (`R_D` on `(F_y, F'_{y'})`, i.e. the finite
trees of the centered fibers over the small sides) form a sub-multiset of `L₂` (the fiber
children, one per pair in `fiberPairs`). -/
theorem exists_finiteTree_succ_step4 (F : PointFilter) (Fd : ShrunkSubspaceOracle)
    (H : HermiteOracle) (L : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {X : List (Vec n)}
    {X' : List (Vec n')} (hX : X.Nodup) (hX' : X'.Nodup) {D : ℕ} {rho2 rho2' : ℚ} {ρ ρ' : ℝ}
    (hρ : ρ ^ 2 = rho2) (hρ' : ρ' ^ 2 = rho2') {W : List (Vec n)} {W' : List (Vec n')}
    (hbr : branchF Fd H D G G' X X' rho2 rho2' = .cut4 W W') (k : ℕ) :
    ∃ L₂ : List (EdgeKind × CallTree),
      finiteTree (k + 1) D (X.map (realize b)).toFinset ρ (X'.map (realize b')).toFinset ρ' =
        .finite D (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)))
          (X.map (realize b)).toFinset.card (threshold (X.map (realize b)).toFinset ρ) 0
          ((.labelLattice, latticeTree k (latticeOf b (step4LatticeArgsF H G G' X X' W W').1)
              (latticeOf b' (step4LatticeArgsF H G G' X X' W W').2)) :: L₂) ∧
      ((step4CallsF F H L G G' X X' W W').map fun p => (EdgeKind.fiber, finiteTree k D
          (centered (fiber (smallSide (span ℝ (realize b '' {x | x ∈ W}))
            (span ℝ ((X.map (realize b)).toFinset : Set E))) (X.map (realize b)).toFinset
            (realize b p.1)))
          (centeredRadius (fiber (smallSide (span ℝ (realize b '' {x | x ∈ W}))
            (span ℝ ((X.map (realize b)).toFinset : Set E))) (X.map (realize b)).toFinset
            (realize b p.1)) ρ)
          (centered (fiber (smallSide (span ℝ (realize b' '' {x | x ∈ W'}))
            (span ℝ ((X'.map (realize b')).toFinset : Set E))) (X'.map (realize b')).toFinset
            (realize b' p.2)))
          (centeredRadius (fiber (smallSide (span ℝ (realize b' '' {x | x ∈ W'}))
            (span ℝ ((X'.map (realize b')).toFinset : Set E))) (X'.map (realize b')).toFinset
            (realize b' p.2)) ρ'))).Subperm L₂ := by
  obtain ⟨hW, hW'⟩ := span_realize_of_branchF_eq_cut hb hb' hbli hbli' hX hX' hρ hρ' (Or.inr hbr)
  have hWli : LinearIndependent ℚ W.get := by
    rw [(eq_starCutF_of_branchF_eq_cut4 hbr).1]
    exact linearIndependent_starCutF Fd H G X rho2
  have hW'li : LinearIndependent ℚ W'.get := by
    rw [(eq_starCutF_of_branchF_eq_cut4 hbr).2]
    exact linearIndependent_starCutF Fd H G' X' rho2'
  have hWV : span ℝ (realize b '' {x | x ∈ W}) ≤
      span ℝ ((X.map (realize b)).toFinset : Set E) := by
    rw [hW]
    exact realCut_le_span ρ
  have hW'V : span ℝ (realize b' '' {x | x ∈ W'}) ≤
      span ℝ ((X'.map (realize b')).toFinset : Set E) := by
    rw [hW']
    exact realCut_le_span ρ'
  obtain ⟨hlat, hlat'⟩ := latticeOf_step4LatticeArgsF H hQ hQ' hb hb' hbQ hbQ' hbli hbli' hWli
    hW'li hWV hW'V
  rw [finiteTree_succ_of_branchF_eq_cut4 hb hb' hbli hbli' hX hX' hρ hρ' hbr k, hlat, hlat']
  refine ⟨_, rfl, ?_⟩
  have h := subperm_step4CallsWithF F H L hQ hQ' hb hb' hbQ hbQ' hbli hbli' hX hX'
    (smallSideF H G X W) (smallSideF H G' X' W')
  rw [span_realize_smallSideF H hQ hb hbQ hbli hWli hWV,
    span_realize_smallSideF H hQ' hb' hbQ' hbli' hW'li hW'V] at h
  have h2 := step4_subperm_map (fun p : E × E => (EdgeKind.fiber, finiteTree k D
    (centered (fiber (smallSide (span ℝ (realize b '' {x | x ∈ W}))
      (span ℝ ((X.map (realize b)).toFinset : Set E))) (X.map (realize b)).toFinset p.1))
    (centeredRadius (fiber (smallSide (span ℝ (realize b '' {x | x ∈ W}))
      (span ℝ ((X.map (realize b)).toFinset : Set E))) (X.map (realize b)).toFinset p.1) ρ)
    (centered (fiber (smallSide (span ℝ (realize b' '' {x | x ∈ W'}))
      (span ℝ ((X'.map (realize b')).toFinset : Set E))) (X'.map (realize b')).toFinset p.2))
    (centeredRadius (fiber (smallSide (span ℝ (realize b' '' {x | x ∈ W'}))
      (span ℝ ((X'.map (realize b')).toFinset : Set E))) (X'.map (realize b')).toFinset p.2)
      ρ'))) h
  rw [List.map_map] at h2
  exact h2

end Calls

end SingleExponentialLIP.Algorithm
