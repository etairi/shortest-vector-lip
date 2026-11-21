import SingleExponentialLIP.Algorithm.Dichotomy
import SingleExponentialLIP.Algorithm.ShellData
import SingleExponentialLIP.Algorithm.Lattices
import SingleExponentialLIP.Algorithm.Hermite
import SingleExponentialLIP.Cost.PotentialTree

/-!
# Level F: branch selection in `Shell_D` (Steps 1–2 of §3.3)

Steps 1–2 of the finite comparison `Shell_D(X, X')` of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (§3.3) choose, in execution order, between a rejection,
the two base cases of Step 1, and Steps 3, 4 and 5. This module implements that choice as a
computable Level-F function, proves that it takes the branch of the potential call tree
`finiteTree` (`Cost/PotentialTree.lean`, Lemma 19) at the realized data, and proves that every
rejection is sound.

## The procedure

* `Branch n n'`: `reject`, `trivial` (`|X| = |X'| ≤ 1`), `gramGraph` (a small window `h < g(D)`),
  `cut3 W W'` (Step 3), `cut4 W W'` (Step 4) and `stars` (Step 5). `Branch.IsLeaf`, `Branch.IsCut`
  and `Branch.IsCut3` group them as the branches of `finiteTree`.
* `starListsF`: the stars `{z} ∪ N_z` of the eligible pivots `z ∈ Z` (`eligibleF`, `starF`).
* `starCutF F H G X rho2`: Lemma 7 on the star spans `(U_z)_{z∈Z}` at the threshold `s_h(X)`
  (`thresholdF`): `dichotomyF` with the `ℚ`-basis `BV = spanBasis H X` of `⟨X⟩`, then
  independent vectors chosen among its output (`basisF`). It is a basis of the least maximizer
  `W*` (`length_starCutF`, `span_realize_starCutF`), empty exactly when `δ = 0`
  (`length_starCutF_pos_iff`).
* `selectBranchF d W W'`: the end of Step 2: reject a mismatch of the alternatives or of the cut
  ranks; Step 5 if both least maximizers vanish; otherwise, with `e = min(dim W, d − dim W)`,
  Step 3 for `e > d/3` (`d < 3e`) and Step 4 for `e ≤ d/3`.
* `branchF F H D G G' X X' rho2 rho2'`: the tests of Step 1 in the order of the paper
  (cardinalities, `A ≤ 1`, dimensions `(spanBasis H X).length`, squared radii, the window test
  `window A < largeShellCutoff D`, thresholds), then Lemma 7 on both sides and `selectBranchF`.
  `BranchTestsPass` collects the tests of Step 1 that lead to Step 2.

## Main results

The realized data are `Xr = (X.map (realize b)).toFinset` and `X'r = (X'.map (realize b')).toFinset`
for real families `b`, `b'` with Gram matrices `G`, `G'`, linearly independent, duplicate-free
lists `X`, `X'`, and radii `ρ, ρ'` with `ρ² = rho2`, `ρ'² = rho2'`.

* `SingleExponentialLIP.dichotomyMax_pos_iff`: `0 < δ ↔ W* ≠ 0` (the alternative of Lemma 7).
* **Correspondence with the potential tree.** Unless `branchF` rejects:
  `isLeaf_branchF_iff` (a base case exactly under the leaf condition
  `|Xr| ≤ 1 ∨ window |Xr| < g(D) ∨ |X'r| ≠ |Xr|`), `isCut_branchF_iff` (a cut exactly when moreover
  `0 < dichotomyMax (ratStar Xr ρ)`), `isCut3_branchF_iff` (Step 3 exactly when moreover
  `dim ⟨Xr⟩ < 3 min(dim W, dim ⟨Xr⟩ − dim W)` for `W = realCut Xr ρ`), `branchF_eq_stars_iff`
  (Step 5 exactly when there is no leaf and `δ = 0`). In the cut branches the returned `W`, `W'`
  realize `realCut Xr ρ` and `realCut X'r ρ'` (`span_realize_of_branchF_eq_cut`). Consequently the
  node `finiteTree (k + 1) D Xr ρ X'r ρ'` is, in each branch, the corresponding node of the
  definition, with the Step 3 and Step 4 children written through `W`, `W'`
  (`finiteTree_succ_of_isLeaf_branchF`, `finiteTree_succ_of_branchF_eq_cut3`,
  `finiteTree_succ_of_branchF_eq_cut4`, `finiteTree_succ_of_branchF_eq_stars`).
* **Soundness of the rejections** (`pointTransporter_eq_empty_of_branchF_eq_reject`): for
  spherical configurations (`xᵀ G x = rho2` on `X`, `xᵀ G' x = rho2'` on `X'`), a rejection means
  `Iso(Xr, X'r) = ∅`. Each test compares an isometry invariant: the cardinality, the dimension, the
  squared radius, the threshold (`threshold_eq_of_mem_pointTransporter`), and the alternative and
  the cut rank of Lemma 7 (`finrank_ratCut_eq_of_mem_pointTransporter`).

## Implementation notes

* No rational form is assumed: a configuration realized in a family with a rational Gram matrix
  generates a lattice (`locallyFinite_closure_toFinset_map_realize`, through the rational form
  `⟨b⟩_ℚ`), which is what `finrank_realCut` needs. Sphericity is used only by the soundness
  theorem, for the radius and threshold tests.
* Both rejections of Step 2 compare lengths of independent lists: `0 < |W|` against `0 < |W'|`
  (the alternatives) and `|W|` against `|W'|` (the cut ranks). Together they reject exactly when
  `|W| ≠ |W'|` (`selectBranchF_eq_reject_iff`), that is when `rk W* ≠ rk W'*`.
* The cut is returned as independent vectors chosen among the output of `dichotomyF`, as in the
  proof of Lemma 7 ("choosing independent columns after applying the inclusions"). Its height
  bound `(md)^{O(1)} (H + 1)` is not treated here.
-/

namespace SingleExponentialLIP

/-- **Lemma 7, the alternative.** The maximum `δ` of Eq. (10) is positive exactly when the least
maximizer `W*` is nonzero. -/
theorem dichotomyMax_pos_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {ι : Type*} [Fintype ι] (U : ι → Submodule K V) :
    0 < dichotomyMax U ↔ leastMaximizer U ≠ ⊥ := by
  rw [Ne, leastMaximizer_eq_bot_iff]
  constructor
  · intro h h0
    rw [h0] at h
    exact lt_irrefl 0 h
  · intro h
    exact lt_of_le_of_ne (dichotomyMax_nonneg U) (Ne.symm h)

namespace Algorithm

open scoped RealInnerProductSpace
open Submodule

variable {n n' : ℕ}

/-! ### The branch -/

/-- The outcome of Steps 1–2 of `Shell_D(X, X')` (§3.3): a rejection, one of the two base cases
of Step 1, or the step chosen in Step 2, with the cuts `W`, `W'` in Steps 3 and 4. -/
inductive Branch (n n' : ℕ) where
  /-- An isometry invariant differs (Steps 1–2): the transporter is empty. -/
  | reject
  /-- `|X| = |X'| ≤ 1` (Step 1): the unique zero-space map. -/
  | trivial
  /-- A small window `h < g(D)` (Step 1): the Gram-graph transporter. -/
  | gramGraph
  /-- Step 3: two lattice calls at the cuts, given by bases `W`, `W'` of `W*`, `W'*`. -/
  | cut3 (W : List (Vec n)) (W' : List (Vec n'))
  /-- Step 4: one lattice call on the small side of the cuts, given by bases `W`, `W'`. -/
  | cut4 (W : List (Vec n)) (W' : List (Vec n'))
  /-- Step 5: spanning stars (both least maximizers vanish). -/
  | stars
  deriving DecidableEq

namespace Branch

/-- The branches that are leaves of the potential call tree: the base cases of Step 1. -/
def IsLeaf : Branch n n' → Prop
  | .reject => False
  | .trivial => True
  | .gramGraph => True
  | .cut3 _ _ => False
  | .cut4 _ _ => False
  | .stars => False

/-- The cut branches (Steps 3 and 4). -/
def IsCut : Branch n n' → Prop
  | .reject => False
  | .trivial => False
  | .gramGraph => False
  | .cut3 _ _ => True
  | .cut4 _ _ => True
  | .stars => False

/-- Step 3. -/
def IsCut3 : Branch n n' → Prop
  | .reject => False
  | .trivial => False
  | .gramGraph => False
  | .cut3 _ _ => True
  | .cut4 _ _ => False
  | .stars => False

/-- A cut branch is not a leaf. -/
theorem not_isLeaf_of_isCut {β : Branch n n'} (h : β.IsCut) : ¬β.IsLeaf := by
  cases β <;> simp_all [IsCut, IsLeaf]

/-- Step 3 is a cut branch. -/
theorem IsCut3.isCut {β : Branch n n'} (h : β.IsCut3) : β.IsCut := by
  cases β <;> simp_all [IsCut, IsCut3]

end Branch

/-! ### The procedure -/

/-- The stars `{z} ∪ N_z` of the eligible pivots `z ∈ Z` at threshold `s` (§3.1, Step 2), one list
per pivot, in the order of `X`. -/
def starListsF (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 s : ℚ) :
    List (List (Vec n)) :=
  (eligibleF G X rho2 s).map (starF G X rho2 s)

/-- **Lemma 7 on the stars (Step 2).** A basis of the least maximizer `W*` of Eq. (10) for the
star spans `U_z`, `z ∈ Z`, inside `⟨X⟩`, at the threshold `s = s_h(X)`: `dichotomyF` with the
basis `spanBasis H X` of `⟨X⟩`, then independent vectors chosen among its output (`basisF`, as in
the proof of Lemma 7). It is empty exactly in the second alternative (`δ = 0`). -/
def starCutF (F : ShrunkSubspaceOracle) (H : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (X : List (Vec n)) (rho2 : ℚ) : List (Vec n) :=
  basisF (dichotomyF F (spanBasis H X) (starListsF G X rho2 (thresholdF G X rho2)))

/-- **Step 2, after Lemma 7 on both sides.** For bases `W`, `W'` of the two least maximizers and
the dimension `d`: reject a mismatch of the alternatives (`W* = 0` on one side only); Step 5 if
both least maximizers vanish; reject a mismatch of the cut ranks; otherwise, with
`e = min(dim W, d − dim W)`, Step 3 if `e > d/3` (that is, `d < 3e`) and Step 4 if `e ≤ d/3`. -/
def selectBranchF (d : ℕ) (W : List (Vec n)) (W' : List (Vec n')) : Branch n n' :=
  if ¬(0 < W.length ↔ 0 < W'.length) then .reject
  else if W.length = 0 then .stars
  else if W.length ≠ W'.length then .reject
  else if d < 3 * min W.length (d - W.length) then .cut3 W W'
  else .cut4 W W'

/-- **Steps 1–2 of `Shell_D(X, X')`** (§3.3), in execution order, for configurations `X`, `X'`
with Gram matrices `G`, `G'`, squared radii `rho2`, `rho2'` and block parameter `D`: reject
unequal cardinalities; `trivial` for `|X| ≤ 1`; reject unequal dimensions (ranks of `spanBasis`)
or squared radii; `gramGraph` in a small window `h < g(D)`; reject unequal thresholds `s_h`; then
Lemma 7 on the stars of the eligible pivots on both sides (`starCutF`) and `selectBranchF`. -/
def branchF (F : ShrunkSubspaceOracle) (H : HermiteOracle) (D : ℕ)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' : ℚ) : Branch n n' :=
  if X.length ≠ X'.length then .reject
  else if X.length ≤ 1 then .trivial
  else if (spanBasis H X).length ≠ (spanBasis H X').length then .reject
  else if rho2 ≠ rho2' then .reject
  else if window X.length < largeShellCutoff D then .gramGraph
  else if thresholdF G X rho2 ≠ thresholdF G' X' rho2' then .reject
  else selectBranchF (spanBasis H X).length (starCutF F H G X rho2) (starCutF F H G' X' rho2')

/-- The tests of Step 1 pass in a large window, so that Step 2 is reached: equal cardinalities
`|X| = |X'| ≥ 2`, equal dimensions and squared radii, `h ≥ g(D)`, and equal thresholds. -/
structure BranchTestsPass (H : HermiteOracle) (D : ℕ) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n)) (X' : List (Vec n'))
    (rho2 rho2' : ℚ) : Prop where
  /-- Equal cardinalities. -/
  length_eq : X.length = X'.length
  /-- At least two points. -/
  one_lt_length : 1 < X.length
  /-- Equal dimensions. -/
  length_spanBasis_eq : (spanBasis H X).length = (spanBasis H X').length
  /-- Equal squared radii. -/
  rho2_eq : rho2 = rho2'
  /-- A large window, `h ≥ g(D)`. -/
  largeShellCutoff_le : largeShellCutoff D ≤ window X.length
  /-- Equal thresholds `s_h(X) = s_h(X')`. -/
  thresholdF_eq : thresholdF G X rho2 = thresholdF G' X' rho2'

/-! ### The selection of Step 2 -/

section Select

variable {d : ℕ} {W V : List (Vec n)} {W' V' : List (Vec n')}

/-- `selectBranchF` rejects exactly the bases of different lengths (the mismatches of
alternatives and of cut ranks). -/
theorem selectBranchF_eq_reject_iff :
    selectBranchF d W W' = .reject ↔ W.length ≠ W'.length := by
  unfold selectBranchF
  by_cases h1 : (0 < W.length ↔ 0 < W'.length)
  · rw [ite_eq_right (not_not.2 h1)]
    by_cases h2 : W.length = 0
    · have h2' : W'.length = 0 := by
        by_contra h
        have := h1.2 (Nat.pos_of_ne_zero h)
        omega
      rw [ite_eq_left h2]
      constructor
      · intro h
        cases h
      · intro h
        exact absurd (h2.trans h2'.symm) h
    · rw [ite_eq_right h2]
      by_cases h3 : W.length ≠ W'.length
      · rw [ite_eq_left h3]
        exact ⟨fun _ => h3, fun _ => rfl⟩
      · rw [ite_eq_right h3]
        constructor
        · by_cases h4 : d < 3 * min W.length (d - W.length)
          · rw [ite_eq_left h4]
            exact fun h => by cases h
          · rw [ite_eq_right h4]
            exact fun h => by cases h
        · intro h
          exact absurd h h3
  · rw [ite_eq_left h1]
    exact ⟨fun _ hWW => h1 (by rw [hWW]), fun _ => rfl⟩

/-- `selectBranchF` never returns a base case of Step 1. -/
theorem not_isLeaf_selectBranchF : ¬(selectBranchF d W W').IsLeaf := by
  unfold selectBranchF
  split_ifs <;> simp [Branch.IsLeaf]

/-- Unless it rejects, `selectBranchF` returns a cut exactly when `W* ≠ 0`. -/
theorem isCut_selectBranchF_iff (h : selectBranchF d W W' ≠ .reject) :
    (selectBranchF d W W').IsCut ↔ 0 < W.length := by
  have hWW := not_not.1 (mt selectBranchF_eq_reject_iff.2 h)
  unfold selectBranchF
  have h1 : (0 < W.length ↔ 0 < W'.length) := by rw [hWW]
  rw [ite_eq_right (not_not.2 h1), ite_eq_right (not_not.2 hWW)]
  by_cases h2 : W.length = 0
  · rw [ite_eq_left h2, h2]
    simp [Branch.IsCut]
  · rw [ite_eq_right h2]
    split_ifs <;> simp [Branch.IsCut] <;> omega

/-- Unless it rejects, `selectBranchF` returns Step 3 exactly for a cut with `d < 3e`,
`e = min(dim W, d − dim W)`. -/
theorem isCut3_selectBranchF_iff (h : selectBranchF d W W' ≠ .reject) :
    (selectBranchF d W W').IsCut3 ↔ 0 < W.length ∧ d < 3 * min W.length (d - W.length) := by
  have hWW := not_not.1 (mt selectBranchF_eq_reject_iff.2 h)
  unfold selectBranchF
  have h1 : (0 < W.length ↔ 0 < W'.length) := by rw [hWW]
  rw [ite_eq_right (not_not.2 h1), ite_eq_right (not_not.2 hWW)]
  by_cases h2 : W.length = 0
  · rw [ite_eq_left h2, h2]
    simp [Branch.IsCut3]
  · rw [ite_eq_right h2]
    have h2' : 0 < W.length := Nat.pos_of_ne_zero h2
    split_ifs with h3 <;> simp [Branch.IsCut3, h2', h3]

/-- Unless it rejects, `selectBranchF` returns Step 5 exactly when `W* = 0`. -/
theorem selectBranchF_eq_stars_iff (h : selectBranchF d W W' ≠ .reject) :
    selectBranchF d W W' = .stars ↔ ¬0 < W.length := by
  have hWW := not_not.1 (mt selectBranchF_eq_reject_iff.2 h)
  unfold selectBranchF
  have h1 : (0 < W.length ↔ 0 < W'.length) := by rw [hWW]
  rw [ite_eq_right (not_not.2 h1), ite_eq_right (not_not.2 hWW)]
  by_cases h2 : W.length = 0
  · rw [ite_eq_left h2, h2]
    simp
  · rw [ite_eq_right h2]
    have h2' : 0 < W.length := Nat.pos_of_ne_zero h2
    split_ifs <;> simp [h2']

/-- The cuts returned by `selectBranchF` (Step 3) are its arguments. -/
theorem eq_of_selectBranchF_eq_cut3 (h : selectBranchF d W W' = .cut3 V V') :
    V = W ∧ V' = W' := by
  revert h
  unfold selectBranchF
  split_ifs <;> intro h <;> cases h
  exact ⟨rfl, rfl⟩

/-- The cuts returned by `selectBranchF` (Step 4) are its arguments. -/
theorem eq_of_selectBranchF_eq_cut4 (h : selectBranchF d W W' = .cut4 V V') :
    V = W ∧ V' = W' := by
  revert h
  unfold selectBranchF
  split_ifs <;> intro h <;> cases h
  exact ⟨rfl, rfl⟩

end Select

/-! ### The tests of Step 1 -/

section Tests

variable {F : ShrunkSubspaceOracle} {H : HermiteOracle} {D : ℕ}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Vec n)}
  {X' : List (Vec n')} {rho2 rho2' : ℚ}

/-- Base case `|X| = |X'| ≤ 1`. -/
theorem branchF_eq_trivial (h1 : X.length = X'.length) (h2 : X.length ≤ 1) :
    branchF F H D G G' X X' rho2 rho2' = .trivial := by
  unfold branchF
  rw [ite_eq_right (not_not.2 h1), ite_eq_left h2]

/-- Base case of a small window. -/
theorem branchF_eq_gramGraph (h1 : X.length = X'.length) (h2 : ¬X.length ≤ 1)
    (h3 : (spanBasis H X).length = (spanBasis H X').length) (h4 : rho2 = rho2')
    (h5 : window X.length < largeShellCutoff D) :
    branchF F H D G G' X X' rho2 rho2' = .gramGraph := by
  unfold branchF
  rw [ite_eq_right (not_not.2 h1), ite_eq_right h2, ite_eq_right (not_not.2 h3),
    ite_eq_right (not_not.2 h4), ite_eq_left h5]

/-- When the tests of Step 1 pass, `branchF` is the selection of Step 2. -/
theorem branchF_eq_selectBranchF (h : BranchTestsPass H D G G' X X' rho2 rho2') :
    branchF F H D G G' X X' rho2 rho2' =
      selectBranchF (spanBasis H X).length (starCutF F H G X rho2) (starCutF F H G' X' rho2') := by
  unfold branchF
  rw [ite_eq_right (not_not.2 h.length_eq), ite_eq_right (by have := h.one_lt_length; omega),
    ite_eq_right (not_not.2 h.length_spanBasis_eq), ite_eq_right (not_not.2 h.rho2_eq),
    ite_eq_right (by have := h.largeShellCutoff_le; omega),
    ite_eq_right (not_not.2 h.thresholdF_eq)]

/-- With equal cardinalities `≥ 2` in a large window, `branchF` either rejects or is the selection
of Step 2. -/
theorem branchF_eq_reject_or_selectBranchF (h1 : X.length = X'.length) (h2 : ¬X.length ≤ 1)
    (h5 : ¬window X.length < largeShellCutoff D) :
    branchF F H D G G' X X' rho2 rho2' = .reject ∨
      branchF F H D G G' X X' rho2 rho2' =
        selectBranchF (spanBasis H X).length (starCutF F H G X rho2)
          (starCutF F H G' X' rho2') := by
  unfold branchF
  rw [ite_eq_right (not_not.2 h1), ite_eq_right h2]
  by_cases h3 : (spanBasis H X).length ≠ (spanBasis H X').length
  · rw [ite_eq_left h3]
    exact Or.inl rfl
  rw [ite_eq_right h3]
  by_cases h4 : rho2 ≠ rho2'
  · rw [ite_eq_left h4]
    exact Or.inl rfl
  rw [ite_eq_right h4, ite_eq_right h5]
  by_cases h6 : thresholdF G X rho2 ≠ thresholdF G' X' rho2'
  · rw [ite_eq_left h6]
    exact Or.inl rfl
  rw [ite_eq_right h6]
  exact Or.inr rfl

/-- Unless `branchF` rejects or returns a base case, the tests of Step 1 pass. -/
theorem branchTestsPass_of_branchF (h : branchF F H D G G' X X' rho2 rho2' ≠ .reject)
    (hl : ¬(branchF F H D G G' X X' rho2 rho2').IsLeaf) :
    BranchTestsPass H D G G' X X' rho2 rho2' := by
  unfold branchF at h hl
  by_cases t1 : X.length ≠ X'.length
  · rw [ite_eq_left t1] at h
    exact absurd rfl h
  rw [ite_eq_right t1] at h hl
  by_cases t2 : X.length ≤ 1
  · rw [ite_eq_left t2] at hl
    exact absurd True.intro hl
  rw [ite_eq_right t2] at h hl
  by_cases t3 : (spanBasis H X).length ≠ (spanBasis H X').length
  · rw [ite_eq_left t3] at h
    exact absurd rfl h
  rw [ite_eq_right t3] at h hl
  by_cases t4 : rho2 ≠ rho2'
  · rw [ite_eq_left t4] at h
    exact absurd rfl h
  rw [ite_eq_right t4] at h hl
  by_cases t5 : window X.length < largeShellCutoff D
  · rw [ite_eq_left t5] at hl
    exact absurd True.intro hl
  rw [ite_eq_right t5] at h hl
  by_cases t6 : thresholdF G X rho2 ≠ thresholdF G' X' rho2'
  · rw [ite_eq_left t6] at h
    exact absurd rfl h
  exact ⟨not_not.1 t1, by omega, not_not.1 t3, not_not.1 t4, by omega, not_not.1 t6⟩

/-- Unless `branchF` rejects, the leaf condition of the potential tree gives a base case. -/
theorem isLeaf_branchF_of (h : branchF F H D G G' X X' rho2 rho2' ≠ .reject)
    (hc : X.length ≤ 1 ∨ window X.length < largeShellCutoff D ∨ X'.length ≠ X.length) :
    (branchF F H D G G' X X' rho2 rho2').IsLeaf := by
  unfold branchF at h ⊢
  by_cases h1 : X.length ≠ X'.length
  · rw [ite_eq_left h1] at h
    exact absurd rfl h
  rw [ite_eq_right h1] at h ⊢
  by_cases h2 : X.length ≤ 1
  · rw [ite_eq_left h2]
    exact True.intro
  rw [ite_eq_right h2] at h ⊢
  have h5 : window X.length < largeShellCutoff D := by
    rcases hc with hc | hc | hc
    · exact absurd hc h2
    · exact hc
    · exact absurd hc.symm h1
  by_cases h3 : (spanBasis H X).length ≠ (spanBasis H X').length
  · rw [ite_eq_left h3] at h
    exact absurd rfl h
  rw [ite_eq_right h3] at h ⊢
  by_cases h4 : rho2 ≠ rho2'
  · rw [ite_eq_left h4] at h
    exact absurd rfl h
  rw [ite_eq_right h4, ite_eq_left h5]
  exact True.intro

/-- The leaf condition, for lists. -/
theorem isLeaf_branchF_iff_length (h : branchF F H D G G' X X' rho2 rho2' ≠ .reject) :
    (branchF F H D G G' X X' rho2 rho2').IsLeaf ↔
      (X.length ≤ 1 ∨ window X.length < largeShellCutoff D ∨ X'.length ≠ X.length) := by
  refine ⟨fun hl => ?_, isLeaf_branchF_of h⟩
  by_contra hc
  obtain ⟨h2, hc⟩ := not_or.1 hc
  obtain ⟨h5, h1⟩ := not_or.1 hc
  rcases branchF_eq_reject_or_selectBranchF (F := F) (G := G) (G' := G') (rho2 := rho2)
    (rho2' := rho2') (not_not.1 h1).symm h2 h5 with he | he
  · exact h he
  · rw [he] at hl
    exact not_isLeaf_selectBranchF hl

/-- The cut condition, for lists. -/
theorem isCut_branchF_iff_length (h : branchF F H D G G' X X' rho2 rho2' ≠ .reject) :
    (branchF F H D G G' X X' rho2 rho2').IsCut ↔
      ¬(X.length ≤ 1 ∨ window X.length < largeShellCutoff D ∨ X'.length ≠ X.length) ∧
        0 < (starCutF F H G X rho2).length := by
  constructor
  · intro hc
    have hnl : ¬(X.length ≤ 1 ∨ window X.length < largeShellCutoff D ∨ X'.length ≠ X.length) :=
      fun hl => Branch.not_isLeaf_of_isCut hc (isLeaf_branchF_of h hl)
    refine ⟨hnl, ?_⟩
    have hp := branchTestsPass_of_branchF h (Branch.not_isLeaf_of_isCut hc)
    rw [branchF_eq_selectBranchF hp] at h hc
    exact (isCut_selectBranchF_iff h).1 hc
  · rintro ⟨hnl, hpos⟩
    obtain ⟨h2, hc⟩ := not_or.1 hnl
    obtain ⟨h5, h1⟩ := not_or.1 hc
    rcases branchF_eq_reject_or_selectBranchF (F := F) (G := G) (G' := G') (rho2 := rho2)
      (rho2' := rho2') (not_not.1 h1).symm h2 h5 with he | he
    · exact absurd he h
    · rw [he] at h ⊢
      exact (isCut_selectBranchF_iff h).2 hpos

/-- The Step 3 condition, for lists. -/
theorem isCut3_branchF_iff_length (h : branchF F H D G G' X X' rho2 rho2' ≠ .reject) :
    (branchF F H D G G' X X' rho2 rho2').IsCut3 ↔
      ¬(X.length ≤ 1 ∨ window X.length < largeShellCutoff D ∨ X'.length ≠ X.length) ∧
        0 < (starCutF F H G X rho2).length ∧
        (spanBasis H X).length < 3 * min (starCutF F H G X rho2).length
          ((spanBasis H X).length - (starCutF F H G X rho2).length) := by
  constructor
  · intro hc
    have hnl : ¬(X.length ≤ 1 ∨ window X.length < largeShellCutoff D ∨ X'.length ≠ X.length) :=
      fun hl => Branch.not_isLeaf_of_isCut hc.isCut (isLeaf_branchF_of h hl)
    refine ⟨hnl, ?_⟩
    have hp := branchTestsPass_of_branchF h (Branch.not_isLeaf_of_isCut hc.isCut)
    rw [branchF_eq_selectBranchF hp] at h hc
    exact (isCut3_selectBranchF_iff h).1 hc
  · rintro ⟨hnl, hpos⟩
    obtain ⟨h2, hc⟩ := not_or.1 hnl
    obtain ⟨h5, h1⟩ := not_or.1 hc
    rcases branchF_eq_reject_or_selectBranchF (F := F) (G := G) (G' := G') (rho2 := rho2)
      (rho2' := rho2') (not_not.1 h1).symm h2 h5 with he | he
    · exact absurd he h
    · rw [he] at h ⊢
      exact (isCut3_selectBranchF_iff h).2 hpos

/-- The Step 5 condition, for lists. -/
theorem branchF_eq_stars_iff_length (h : branchF F H D G G' X X' rho2 rho2' ≠ .reject) :
    branchF F H D G G' X X' rho2 rho2' = .stars ↔
      ¬(X.length ≤ 1 ∨ window X.length < largeShellCutoff D ∨ X'.length ≠ X.length) ∧
        ¬0 < (starCutF F H G X rho2).length := by
  constructor
  · intro hs
    have hnl' : ¬(branchF F H D G G' X X' rho2 rho2').IsLeaf := by
      rw [hs]
      exact id
    have hnl : ¬(X.length ≤ 1 ∨ window X.length < largeShellCutoff D ∨ X'.length ≠ X.length) :=
      fun hl => hnl' (isLeaf_branchF_of h hl)
    refine ⟨hnl, ?_⟩
    have hp := branchTestsPass_of_branchF h hnl'
    rw [branchF_eq_selectBranchF hp] at h hs
    exact (selectBranchF_eq_stars_iff h).1 hs
  · rintro ⟨hnl, hpos⟩
    obtain ⟨h2, hc⟩ := not_or.1 hnl
    obtain ⟨h5, h1⟩ := not_or.1 hc
    rcases branchF_eq_reject_or_selectBranchF (F := F) (G := G) (G' := G') (rho2 := rho2)
      (rho2' := rho2') (not_not.1 h1).symm h2 h5 with he | he
    · exact absurd he h
    · rw [he] at h ⊢
      exact (selectBranchF_eq_stars_iff h).2 hpos

/-- In Step 3, the returned cuts are the bases `starCutF` of the least maximizers. -/
theorem eq_starCutF_of_branchF_eq_cut3 {W : List (Vec n)} {W' : List (Vec n')}
    (h : branchF F H D G G' X X' rho2 rho2' = .cut3 W W') :
    W = starCutF F H G X rho2 ∧ W' = starCutF F H G' X' rho2' := by
  have hne : branchF F H D G G' X X' rho2 rho2' ≠ .reject := by
    rw [h]
    exact fun h' => by cases h'
  have hnl : ¬(branchF F H D G G' X X' rho2 rho2').IsLeaf := by
    rw [h]
    exact id
  rw [branchF_eq_selectBranchF (branchTestsPass_of_branchF hne hnl)] at h
  exact eq_of_selectBranchF_eq_cut3 h

/-- In Step 4, the returned cuts are the bases `starCutF` of the least maximizers. -/
theorem eq_starCutF_of_branchF_eq_cut4 {W : List (Vec n)} {W' : List (Vec n')}
    (h : branchF F H D G G' X X' rho2 rho2' = .cut4 W W') :
    W = starCutF F H G X rho2 ∧ W' = starCutF F H G' X' rho2' := by
  have hne : branchF F H D G G' X X' rho2 rho2' ≠ .reject := by
    rw [h]
    exact fun h' => by cases h'
  have hnl : ¬(branchF F H D G G' X X' rho2 rho2').IsLeaf := by
    rw [h]
    exact id
  rw [branchF_eq_selectBranchF (branchTestsPass_of_branchF hne hnl)] at h
  exact eq_of_selectBranchF_eq_cut4 h

end Tests

/-! ### Realization of the cut of one side -/

section RealizedCut

/-- The realized points of a list, as a set. -/
private theorem coe_toFinset_map_eq_image {α β : Type*} [DecidableEq β] (f : α → β) (L : List α) :
    ((L.map f).toFinset : Set β) = f '' {x | x ∈ L} := by
  ext y
  simp

/-- `spanBasis H X` spans `⟨X⟩_ℚ`. -/
private theorem span_rat_spanBasis (H : HermiteOracle) (X : List (Vec n)) :
    span ℚ {x | x ∈ spanBasis H X} = span ℚ {x | x ∈ X} := by
  rw [← Submodule.span_span_of_tower ℤ ℚ {x | x ∈ spanBasis H X}, span_spanBasis,
    Submodule.span_span_of_tower]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℚ E]
  [IsScalarTower ℚ ℝ E]

/-- The image of a rational span under the realization. -/
private theorem map_realizeRat_span (b : Fin n → E) (S : Set (Vec n)) :
    (span ℚ S).map (realizeRat b) = span ℚ (realize b '' S) := by
  rw [Submodule.map_span]
  rfl

/-- Sets of coordinate vectors with the same rational span have realizations with the same real
span. -/
private theorem span_realize_eq_of_span_rat_eq (b : Fin n → E) {S T : Set (Vec n)}
    (h : span ℚ S = span ℚ T) : span ℝ (realize b '' S) = span ℝ (realize b '' T) := by
  rw [← Submodule.span_span_of_tower ℚ ℝ (realize b '' S), ← map_realizeRat_span, h,
    map_realizeRat_span, Submodule.span_span_of_tower]

variable [DecidableEq E] {b : Fin n → E} {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)}
  {rho2 : ℚ} {ρ : ℝ}

/-- The realized basis `spanBasis H X` spans `⟨X⟩_ℚ` of the realized configuration. -/
private theorem map_span_spanBasis (H : HermiteOracle) (b : Fin n → E) (X : List (Vec n)) :
    (span ℚ {x | x ∈ spanBasis H X}).map (realizeRat b) =
      span ℚ ((X.map (realize b)).toFinset : Set E) := by
  rw [span_rat_spanBasis, map_realizeRat_span, coe_toFinset_map_eq_image]

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **Dimension (Step 1).** The length of `spanBasis H X` is the dimension of the realized
configuration. -/
theorem length_spanBasis_eq_finrank_span_toFinset (H : HermiteOracle)
    (hbli : LinearIndependent ℝ b) (X : List (Vec n)) :
    (spanBasis H X).length = Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) := by
  rw [length_spanBasis H hbli X, latticeOf, latticeSpan_closure, coe_toFinset_map_eq_image]

/-- The star lists enumerate the eligible pivots of the realized configuration, and realize their
rational stars. -/
theorem exists_equiv_starListsF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2) (hX : X.Nodup) :
    ∃ e : Fin (starListsF G X rho2 (thresholdF G X rho2)).length ≃
        eligible (X.map (realize b)).toFinset ρ,
      ∀ i, (span ℚ {x | x ∈ (starListsF G X rho2 (thresholdF G X rho2)).get i}).map
          (realizeRat b) = span ℚ (star (X.map (realize b)).toFinset ρ (e i) : Set E) := by
  have hs : ((thresholdF G X rho2 : ℚ) : ℝ) = threshold (X.map (realize b)).toFinset ρ :=
    realize_thresholdF hb hbli hρ hX
  have hZnd : (eligibleF G X rho2 (thresholdF G X rho2)).Nodup := nodup_eligibleF hX _
  have hZset : ((eligibleF G X rho2 (thresholdF G X rho2)).map (realize b)).toFinset =
      eligible (X.map (realize b)).toFinset ρ := toFinset_map_eligibleF hb hbli hρ hX hs
  have hmem : ∀ j : Fin (eligibleF G X rho2 (thresholdF G X rho2)).length,
      realize b ((eligibleF G X rho2 (thresholdF G X rho2)).get j) ∈
        eligible (X.map (realize b)).toFinset ρ := by
    intro j
    rw [← hZset]
    exact List.mem_toFinset.2 (List.mem_map_of_mem (List.get_mem _ _))
  let f : Fin (eligibleF G X rho2 (thresholdF G X rho2)).length →
      eligible (X.map (realize b)).toFinset ρ := fun j => ⟨_, hmem j⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact hZnd.get_inj_iff.1 (realize_injective hbli (congrArg Subtype.val hij))
    · rintro ⟨y, hy⟩
      rw [← hZset] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      obtain ⟨j, rfl⟩ := List.get_of_mem hz
      exact ⟨j, rfl⟩
  have hlen : (starListsF G X rho2 (thresholdF G X rho2)).length =
      (eligibleF G X rho2 (thresholdF G X rho2)).length := by
    simp [starListsF]
  refine ⟨(finCongr hlen).trans (Equiv.ofBijective f hf), fun i => ?_⟩
  have hget : (starListsF G X rho2 (thresholdF G X rho2)).get i =
      starF G X rho2 (thresholdF G X rho2)
        ((eligibleF G X rho2 (thresholdF G X rho2)).get (finCongr hlen i)) :=
    List.getElem_map _
  rw [hget, map_realizeRat_span, ← coe_toFinset_map_eq_image, toFinset_map_starF hb hbli hρ X hs]
  rfl

/-- **Lemma 7 on the stars, realized.** The output of `dichotomyF` on the star lists spans the
rational cut `W* = ratCut X ρ` of the realized configuration. -/
theorem map_span_dichotomyF_starListsF (F : ShrunkSubspaceOracle) (H : HermiteOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2)
    (hX : X.Nodup) :
    (span ℚ {x | x ∈ dichotomyF F (spanBasis H X)
        (starListsF G X rho2 (thresholdF G X rho2))}).map (realizeRat b) =
      (ratCut (X.map (realize b)).toFinset ρ).map
        (span ℚ ((X.map (realize b)).toFinset : Set E)).subtype := by
  obtain ⟨e, he⟩ := exists_equiv_starListsF hb hbli hρ hX
  exact map_span_dichotomyF_eq_ratCut F (linearIndependent_spanBasis H X) hbli e
    (map_span_spanBasis H b X) he

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E]
  [DecidableEq E] in
/-- `starCutF` spans the span of the output of `dichotomyF`. -/
theorem span_starCutF (F : ShrunkSubspaceOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 : ℚ) :
    span ℚ {x | x ∈ starCutF F H G X rho2} =
      span ℚ {x | x ∈ dichotomyF F (spanBasis H X)
        (starListsF G X rho2 (thresholdF G X rho2))} := by
  have h := span_basisF (dichotomyF F (spanBasis H X) (starListsF G X rho2 (thresholdF G X rho2)))
  rwa [Set.range_list_get] at h

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E]
  [DecidableEq E] in
/-- `starCutF` is linearly independent. -/
theorem linearIndependent_starCutF (F : ShrunkSubspaceOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 : ℚ) :
    LinearIndependent ℚ (starCutF F H G X rho2).get :=
  linearIndependent_basisF _

/-- **Cut rank (Step 2).** The length of `starCutF` is the rank of the rational cut `W*`. -/
theorem length_starCutF (F : ShrunkSubspaceOracle) (H : HermiteOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2)
    (hX : X.Nodup) :
    (starCutF F H G X rho2).length =
      Module.finrank ℚ (ratCut (X.map (realize b)).toFinset ρ) := by
  have h1 : (starCutF F H G X rho2).length =
      Module.finrank ℚ (span ℚ {x | x ∈ starCutF F H G X rho2}) := by
    rw [← Set.range_list_get, finrank_span_eq_card (linearIndependent_starCutF F H G X rho2),
      Fintype.card_fin]
  rw [h1, span_starCutF,
    (Submodule.equivMapOfInjective (realizeRat b) (realize_injective hbli) _).finrank_eq,
    map_span_dichotomyF_starListsF F H hb hbli hρ hX, Submodule.finrank_map_subtype_eq]

/-- **The returned cut (Step 2).** The realized real span of `starCutF` is the real cut
`W = realCut X ρ`. -/
theorem span_realize_starCutF (F : ShrunkSubspaceOracle) (H : HermiteOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2)
    (hX : X.Nodup) :
    span ℝ (realize b '' {x | x ∈ starCutF F H G X rho2}) =
      realCut (X.map (realize b)).toFinset ρ := by
  obtain ⟨e, he⟩ := exists_equiv_starListsF hb hbli hρ hX
  rw [span_realize_eq_of_span_rat_eq b (span_starCutF F H G X rho2)]
  exact span_realize_dichotomyF_eq_realCut F (linearIndependent_spanBasis H X) hbli e
    (map_span_spanBasis H b X) he

/-- **The alternative (Step 2).** `starCutF` is nonempty exactly in the first alternative of
Lemma 7, `δ > 0`. -/
theorem length_starCutF_pos_iff (F : ShrunkSubspaceOracle) (H : HermiteOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2)
    (hX : X.Nodup) :
    0 < (starCutF F H G X rho2).length ↔
      0 < dichotomyMax (ratStar (X.map (realize b)).toFinset ρ) := by
  rw [length_starCutF F H hb hbli hρ hX, dichotomyMax_pos_iff, Nat.pos_iff_ne_zero, Ne, Ne,
    Submodule.finrank_eq_zero]
  rfl

variable [FiniteDimensional ℝ E]

/-- A realized configuration with a rational Gram matrix generates a lattice. -/
theorem locallyFinite_closure_toFinset_map_realize (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (X : List (Vec n)) :
    LocallyFinite (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E)) := by
  have hQ : IsRationalForm (span ℚ (Set.range b)) :=
    isRationalForm_span_iff.2 (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨G i j, hb i j⟩)
  refine hQ.locallyFinite_closure (Finset.finite_toSet _) ?_
  intro y hy
  rw [coe_toFinset_map_eq_image] at hy
  obtain ⟨x, -, rfl⟩ := hy
  exact realize_mem_rat (Q := span ℚ (Set.range b)) (fun i => subset_span ⟨i, rfl⟩) x

/-- **Cut rank, real (Step 2).** The length of `starCutF` is the dimension of the real cut. -/
theorem length_starCutF_eq_finrank_realCut (F : ShrunkSubspaceOracle) (H : HermiteOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b) (hρ : ρ ^ 2 = rho2)
    (hX : X.Nodup) :
    (starCutF F H G X rho2).length =
      Module.finrank ℝ (realCut (X.map (realize b)).toFinset ρ) := by
  rw [finrank_realCut (locallyFinite_closure_toFinset_map_realize hb X),
    length_starCutF F H hb hbli hρ hX]

end RealizedCut

/-! ### Correspondence with the potential call tree -/

section Tree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [Module ℚ E] [IsScalarTower ℚ ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Vec n)} {X' : List (Vec n')} {rho2 rho2' : ℚ}
  {ρ ρ' : ℝ} {F : ShrunkSubspaceOracle} {H : HermiteOracle} {D : ℕ}

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **Correspondence with the potential tree: the leaf condition.** Unless `branchF` rejects, it
returns a base case of Step 1 exactly when `finiteTree` has a leaf at the realized data. -/
theorem isLeaf_branchF_iff (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b')
    (hX : X.Nodup) (hX' : X'.Nodup) (h : branchF F H D G G' X X' rho2 rho2' ≠ .reject) :
    (branchF F H D G G' X X' rho2 rho2').IsLeaf ↔
      ((X.map (realize b)).toFinset.card ≤ 1 ∨
        window (X.map (realize b)).toFinset.card < largeShellCutoff D ∨
        (X'.map (realize b')).toFinset.card ≠ (X.map (realize b)).toFinset.card) := by
  rw [card_toFinset_map hbli hX, card_toFinset_map hbli' hX']
  exact isLeaf_branchF_iff_length h

omit [FiniteDimensional ℝ E] in
/-- **Correspondence with the potential tree: the cut condition.** Unless `branchF` rejects, it
returns a cut (Step 3 or 4) exactly when `finiteTree` takes the cut branch at the realized data:
no leaf, and `δ > 0` for the rational stars. -/
theorem isCut_branchF_iff (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') (hX : X.Nodup)
    (hX' : X'.Nodup) (hρ : ρ ^ 2 = rho2) (h : branchF F H D G G' X X' rho2 rho2' ≠ .reject) :
    (branchF F H D G G' X X' rho2 rho2').IsCut ↔
      ¬((X.map (realize b)).toFinset.card ≤ 1 ∨
          window (X.map (realize b)).toFinset.card < largeShellCutoff D ∨
          (X'.map (realize b')).toFinset.card ≠ (X.map (realize b)).toFinset.card) ∧
        0 < dichotomyMax (ratStar (X.map (realize b)).toFinset ρ) := by
  rw [card_toFinset_map hbli hX, card_toFinset_map hbli' hX',
    ← length_starCutF_pos_iff F H hb hbli hρ hX]
  exact isCut_branchF_iff_length h

/-- **Correspondence with the potential tree: the Step 3 condition.** Unless `branchF` rejects, it
returns Step 3 exactly when `finiteTree` takes the Step 3 branch at the realized data: no leaf,
`δ > 0`, and `dim V < 3 min(dim W, dim V − dim W)` for the real cut `W`. -/
theorem isCut3_branchF_iff (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') (hX : X.Nodup)
    (hX' : X'.Nodup) (hρ : ρ ^ 2 = rho2) (h : branchF F H D G G' X X' rho2 rho2' ≠ .reject) :
    (branchF F H D G G' X X' rho2 rho2').IsCut3 ↔
      ¬((X.map (realize b)).toFinset.card ≤ 1 ∨
          window (X.map (realize b)).toFinset.card < largeShellCutoff D ∨
          (X'.map (realize b')).toFinset.card ≠ (X.map (realize b)).toFinset.card) ∧
        0 < dichotomyMax (ratStar (X.map (realize b)).toFinset ρ) ∧
        Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) <
          3 * min (Module.finrank ℝ (realCut (X.map (realize b)).toFinset ρ))
            (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) -
              Module.finrank ℝ (realCut (X.map (realize b)).toFinset ρ)) := by
  rw [card_toFinset_map hbli hX, card_toFinset_map hbli' hX',
    ← length_starCutF_pos_iff F H hb hbli hρ hX,
    ← length_spanBasis_eq_finrank_span_toFinset H hbli X,
    ← length_starCutF_eq_finrank_realCut F H hb hbli hρ hX]
  exact isCut3_branchF_iff_length h

omit [FiniteDimensional ℝ E] in
/-- **Correspondence with the potential tree: Step 5.** Unless `branchF` rejects, it returns
Step 5 exactly when `finiteTree` takes the Step 5 branch at the realized data: no leaf and
`δ = 0`. -/
theorem branchF_eq_stars_iff (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') (hX : X.Nodup)
    (hX' : X'.Nodup) (hρ : ρ ^ 2 = rho2) (h : branchF F H D G G' X X' rho2 rho2' ≠ .reject) :
    branchF F H D G G' X X' rho2 rho2' = .stars ↔
      ¬((X.map (realize b)).toFinset.card ≤ 1 ∨
          window (X.map (realize b)).toFinset.card < largeShellCutoff D ∨
          (X'.map (realize b')).toFinset.card ≠ (X.map (realize b)).toFinset.card) ∧
        ¬0 < dichotomyMax (ratStar (X.map (realize b)).toFinset ρ) := by
  rw [card_toFinset_map hbli hX, card_toFinset_map hbli' hX',
    ← length_starCutF_pos_iff F H hb hbli hρ hX]
  exact branchF_eq_stars_iff_length h

omit [FiniteDimensional ℝ E] in
/-- **The returned cuts realize the real cuts.** In Steps 3 and 4 the returned `W`, `W'` realize
`realCut X ρ` and `realCut X' ρ'`. -/
theorem span_realize_of_branchF_eq_cut (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') (hX : X.Nodup) (hX' : X'.Nodup) (hρ : ρ ^ 2 = rho2)
    (hρ' : ρ' ^ 2 = rho2') {W : List (Vec n)} {W' : List (Vec n')}
    (h : branchF F H D G G' X X' rho2 rho2' = .cut3 W W' ∨
      branchF F H D G G' X X' rho2 rho2' = .cut4 W W') :
    span ℝ (realize b '' {x | x ∈ W}) = realCut (X.map (realize b)).toFinset ρ ∧
      span ℝ (realize b' '' {x | x ∈ W'}) = realCut (X'.map (realize b')).toFinset ρ' := by
  obtain ⟨rfl, rfl⟩ := h.elim eq_starCutF_of_branchF_eq_cut3 eq_starCutF_of_branchF_eq_cut4
  exact ⟨span_realize_starCutF F H hb hbli hρ hX, span_realize_starCutF F H hb' hbli' hρ' hX'⟩

/-! #### The node of the potential tree in each branch -/

omit [IsScalarTower ℚ ℝ E] in
/-- **The potential tree at a base case of Step 1**: a leaf. -/
theorem finiteTree_succ_of_isLeaf_branchF (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') (hX : X.Nodup) (hX' : X'.Nodup)
    (h : (branchF F H D G G' X X' rho2 rho2').IsLeaf) (k : ℕ) :
    finiteTree (k + 1) D (X.map (realize b)).toFinset ρ (X'.map (realize b')).toFinset ρ' =
      .finite D (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)))
        (X.map (realize b)).toFinset.card (threshold (X.map (realize b)).toFinset ρ) 0 [] := by
  have hne : branchF F H D G G' X X' rho2 rho2' ≠ .reject := by
    intro he
    rw [he] at h
    exact h
  rw [finiteTree, ite_eq_left ((isLeaf_branchF_iff hbli hbli' hX hX' hne).1 h)]

/-- **The potential tree at Step 3**: the two lattice calls at the returned cuts,
`K₁ = J ∩ ⟨W⟩` and `K₂ = π_{⟨W⟩⊥} J` (and likewise in the target). -/
theorem finiteTree_succ_of_branchF_eq_cut3 (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') (hX : X.Nodup) (hX' : X'.Nodup) (hρ : ρ ^ 2 = rho2)
    (hρ' : ρ' ^ 2 = rho2') {W : List (Vec n)} {W' : List (Vec n')}
    (h : branchF F H D G G' X X' rho2 rho2' = .cut3 W W') (k : ℕ) :
    finiteTree (k + 1) D (X.map (realize b)).toFinset ρ (X'.map (realize b')).toFinset ρ' =
      .finite D (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)))
        (X.map (realize b)).toFinset.card (threshold (X.map (realize b)).toFinset ρ) 0
        [(.cutLattice, latticeTree k
            (cutLattice (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E))
              (span ℝ (realize b '' {x | x ∈ W})))
            (cutLattice (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E))
              (span ℝ (realize b' '' {x | x ∈ W'})))),
          (.cutLattice, latticeTree k
            (projAway (span ℝ (realize b '' {x | x ∈ W}))
              (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E)))
            (projAway (span ℝ (realize b' '' {x | x ∈ W'}))
              (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E))))] := by
  have hne : branchF F H D G G' X X' rho2 rho2' ≠ .reject := by
    rw [h]
    exact fun h' => by cases h'
  have h3 : (branchF F H D G G' X X' rho2 rho2').IsCut3 := by
    rw [h]
    exact True.intro
  obtain ⟨hleaf, hcut, hstep⟩ := (isCut3_branchF_iff hb hbli hbli' hX hX' hρ hne).1 h3
  obtain ⟨hW, hW'⟩ := span_realize_of_branchF_eq_cut hb hb' hbli hbli' hX hX' hρ hρ' (Or.inl h)
  rw [finiteTree, ite_eq_right hleaf, ite_eq_left hcut, ite_eq_left hstep, hW, hW']

/-- **The potential tree at Step 4**: the label lattice of the small side `E` of the returned cut
and the comparisons of the fibers of equal size, after centering. -/
theorem finiteTree_succ_of_branchF_eq_cut4 (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') (hX : X.Nodup) (hX' : X'.Nodup) (hρ : ρ ^ 2 = rho2)
    (hρ' : ρ' ^ 2 = rho2') {W : List (Vec n)} {W' : List (Vec n')}
    (h : branchF F H D G G' X X' rho2 rho2' = .cut4 W W') (k : ℕ) :
    finiteTree (k + 1) D (X.map (realize b)).toFinset ρ (X'.map (realize b')).toFinset ρ' =
      .finite D (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)))
        (X.map (realize b)).toFinset.card (threshold (X.map (realize b)).toFinset ρ) 0
        ((.labelLattice, latticeTree k
            (AddSubgroup.closure (labels (smallSide (span ℝ (realize b '' {x | x ∈ W}))
              (span ℝ ((X.map (realize b)).toFinset : Set E))) (X.map (realize b)).toFinset :
                Set E))
            (AddSubgroup.closure (labels (smallSide (span ℝ (realize b' '' {x | x ∈ W'}))
              (span ℝ ((X'.map (realize b')).toFinset : Set E))) (X'.map (realize b')).toFinset :
                Set E))) ::
          (fiberPairs (smallSide (span ℝ (realize b '' {x | x ∈ W}))
                (span ℝ ((X.map (realize b)).toFinset : Set E))) (X.map (realize b)).toFinset
              (smallSide (span ℝ (realize b' '' {x | x ∈ W'}))
                (span ℝ ((X'.map (realize b')).toFinset : Set E)))
              (X'.map (realize b')).toFinset).map fun p =>
            (.fiber, finiteTree k D
              (centered (fiber (smallSide (span ℝ (realize b '' {x | x ∈ W}))
                (span ℝ ((X.map (realize b)).toFinset : Set E))) (X.map (realize b)).toFinset p.1))
              (centeredRadius (fiber (smallSide (span ℝ (realize b '' {x | x ∈ W}))
                (span ℝ ((X.map (realize b)).toFinset : Set E))) (X.map (realize b)).toFinset p.1)
                ρ)
              (centered (fiber (smallSide (span ℝ (realize b' '' {x | x ∈ W'}))
                (span ℝ ((X'.map (realize b')).toFinset : Set E))) (X'.map (realize b')).toFinset
                  p.2))
              (centeredRadius (fiber (smallSide (span ℝ (realize b' '' {x | x ∈ W'}))
                (span ℝ ((X'.map (realize b')).toFinset : Set E))) (X'.map (realize b')).toFinset
                  p.2) ρ'))) := by
  have hne : branchF F H D G G' X X' rho2 rho2' ≠ .reject := by
    rw [h]
    exact fun h' => by cases h'
  have hc : (branchF F H D G G' X X' rho2 rho2').IsCut := by
    rw [h]
    exact True.intro
  have h3 : ¬(branchF F H D G G' X X' rho2 rho2').IsCut3 := by
    rw [h]
    exact id
  obtain ⟨hleaf, hcut⟩ := (isCut_branchF_iff hb hbli hbli' hX hX' hρ hne).1 hc
  have hstep := fun hs => h3 ((isCut3_branchF_iff hb hbli hbli' hX hX' hρ hne).2 ⟨hleaf, hcut, hs⟩)
  obtain ⟨hW, hW'⟩ := span_realize_of_branchF_eq_cut hb hb' hbli hbli' hX hX' hρ hρ' (Or.inr h)
  rw [finiteTree, ite_eq_right hleaf, ite_eq_left hcut, ite_eq_right hstep, hW, hW']

omit [IsScalarTower ℚ ℝ E] in
/-- **The potential tree at Step 5**: the level comparisons and the star lattice calls. -/
theorem finiteTree_succ_of_branchF_eq_stars (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') (hX : X.Nodup)
    (hX' : X'.Nodup) (hρ : ρ ^ 2 = rho2) (h : branchF F H D G G' X X' rho2 rho2' = .stars)
    (k : ℕ) :
    finiteTree (k + 1) D (X.map (realize b)).toFinset ρ (X'.map (realize b')).toFinset ρ' =
      .finite D (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)))
        (X.map (realize b)).toFinset.card (threshold (X.map (realize b)).toFinset ρ)
        (pivotCount (X.map (realize b)).toFinset ρ)
        ((levelTriples (X.map (realize b)).toFinset ρ (X'.map (realize b')).toFinset ρ').map
            (fun q => (.level, finiteTree k D
              (centered (level (X.map (realize b)).toFinset ρ q.2.2
                (pivot (X.map (realize b)).toFinset ρ q.1)))
              (centeredRadius (level (X.map (realize b)).toFinset ρ q.2.2
                (pivot (X.map (realize b)).toFinset ρ q.1)) ρ)
              (centered (level (X'.map (realize b')).toFinset ρ' q.2.2 q.2.1))
              (centeredRadius (level (X'.map (realize b')).toFinset ρ' q.2.2 q.2.1) ρ'))) ++
          (starTuples (pivotCount (X.map (realize b)).toFinset ρ) (X'.map (realize b')).toFinset
              ρ').map (fun w => (.starLattice, latticeTree k
            (projAway (starSpan (X.map (realize b)).toFinset ρ
                fun i : Fin (pivotCount (X.map (realize b)).toFinset ρ) =>
                  pivot (X.map (realize b)).toFinset ρ i)
              (AddSubgroup.closure ((X.map (realize b)).toFinset : Set E)))
            (projAway (starSpan (X'.map (realize b')).toFinset ρ' fun i => (w i : E))
              (AddSubgroup.closure ((X'.map (realize b')).toFinset : Set E)))))) := by
  have hne : branchF F H D G G' X X' rho2 rho2' ≠ .reject := by
    rw [h]
    exact fun h' => by cases h'
  obtain ⟨hleaf, hcut⟩ := (branchF_eq_stars_iff hb hbli hbli' hX hX' hρ hne).1 h
  rw [finiteTree, ite_eq_right hleaf, ite_eq_right hcut]

end Tree

/-! ### Soundness of the rejections -/

section Reject

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Vec n)} {X' : List (Vec n')} {rho2 rho2' : ℚ}
  {F : ShrunkSubspaceOracle} {H : HermiteOracle} {D : ℕ}

/-- **Soundness of the rejections (Steps 1–2).** For duplicate-free spherical configurations
(`xᵀ G x = rho2` on `X`, `xᵀ G' x = rho2'` on `X'`) realized in linearly independent families with
Gram matrices `G`, `G'`, a rejection by `branchF` means that the realized configurations are not
isometric: each test compares an isometry invariant (cardinality, dimension, squared radius,
threshold, and the alternative and the cut rank of Lemma 7). -/
theorem pointTransporter_eq_empty_of_branchF_eq_reject (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') (hX : X.Nodup) (hX' : X'.Nodup)
    (hXs : ∀ x ∈ X, form G x x = rho2) (hX's : ∀ x ∈ X', form G' x x = rho2')
    (h : branchF F H D G G' X X' rho2 rho2' = .reject) :
    pointTransporter (X.map (realize b)).toFinset (X'.map (realize b')).toFinset = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro u hu
  -- cardinality
  have hcard : X.length = X'.length := by
    have h1 : (X'.map (realize b')).toFinset.card = (X.map (realize b)).toFinset.card := by
      rw [← image_eq_of_mem_pointTransporter hu,
        Finset.card_image_of_injOn injOn_of_pointTransporter]
    rw [card_toFinset_map hbli hX, card_toFinset_map hbli' hX'] at h1
    exact h1.symm
  -- dimension
  have hdim : (spanBasis H X).length = (spanBasis H X').length := by
    rw [length_spanBasis_eq_finrank_span_toFinset H hbli X,
      length_spanBasis_eq_finrank_span_toFinset H hbli' X']
    exact u.toLinearEquiv.finrank_eq
  by_cases h2 : X.length ≤ 1
  · rw [branchF_eq_trivial hcard h2] at h
    cases h
  obtain ⟨x, hx⟩ : ∃ x, x ∈ X := List.exists_mem_of_length_pos (by omega)
  -- squared radius
  have hxr : realize b x ∈ (X.map (realize b)).toFinset :=
    List.mem_toFinset.2 (List.mem_map_of_mem hx)
  obtain ⟨x', hx', hxx'⟩ :=
    List.mem_map.1 (List.mem_toFinset.1 (mem_of_mem_pointTransporter hu hxr))
  have hnorm : ‖realize b' x'‖ = ‖realize b x‖ := by
    rw [hxx']
    exact u.norm_map (subset_span (Finset.mem_coe.2 hxr))
  have hrad : rho2 = rho2' := by
    have e1 := norm_sq_realize_eq_form hb x
    have e2 := norm_sq_realize_eq_form hb' x'
    rw [hnorm, e1, hXs x hx, hX's x' hx'] at e2
    exact_mod_cast e2
  have hnn : 0 ≤ rho2 := by
    have e1 := norm_sq_realize_eq_form hb x
    rw [hXs x hx] at e1
    have : (0 : ℝ) ≤ rho2 := by
      rw [← e1]
      positivity
    exact_mod_cast this
  by_cases h5 : window X.length < largeShellCutoff D
  · rw [branchF_eq_gramGraph hcard h2 hdim hrad h5] at h
    cases h
  -- threshold
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ ^ 2 = rho2 := ⟨_, sqrt_rho2_sq hnn⟩
  have hρ' : ρ ^ 2 = rho2' := by rw [hρ, hrad]
  have hthr : thresholdF G X rho2 = thresholdF G' X' rho2' := by
    have e1 := realize_thresholdF hb hbli hρ hX
    have e2 := realize_thresholdF hb' hbli' hρ' hX'
    have e3 : threshold (X'.map (realize b')).toFinset ρ =
        threshold (X.map (realize b)).toFinset ρ :=
      threshold_eq_of_mem_pointTransporter hu
    have : ((thresholdF G X rho2 : ℚ) : ℝ) = thresholdF G' X' rho2' := by rw [e1, e2, e3]
    exact_mod_cast this
  -- the alternative and the cut rank of Lemma 7
  rw [branchF_eq_selectBranchF ⟨hcard, by omega, hdim, hrad, by omega, hthr⟩] at h
  apply selectBranchF_eq_reject_iff.1 h
  rw [length_starCutF F H hb hbli hρ hX, length_starCutF F H hb' hbli' hρ' hX',
    finrank_ratCut_eq_of_mem_pointTransporter hu ρ]

end Reject

end Algorithm

end SingleExponentialLIP
