import SingleExponentialLIP.Algorithm.RecursionF

/-!
# The executed call tree of Algorithm 1.1 and its node bound (Lemma 19, Theorem 3)

The potential call tree (`Cost/PotentialTree.lean`) contains every call that Algorithm 1.1 and
`Shell_D` of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
may make, with the Step 5 pivots chosen by an arbitrary classical maximizer (`greedyChoice`).
The executed recursion `latticeF`/`shellF` (`Algorithm/RecursionF.lean`) takes the first
maximizer in input order (`greedyPivotsF`), so with ties its Step 5 calls need not be children of
the potential tree. This module builds the call tree of the executed recursion itself and proves
that it satisfies the invariants of Lemma 19 (`CallTree.Valid`) directly; Theorem 3's counting
(`CallTree.nodes_le`) then bounds its size.

## The tree

`execLatticeTree b … fuel B B'` and `execShellTree b … fuel D X rho2 X' rho2'` follow the fuel
recursion of `latticeF` and `shellF`. Each node carries the `CallTree` parameters computed from
the realized data (through `realize b`) as in `latticeTree`/`finiteTree`: the rank
`D = rk(ℤB)` of a lattice call; the block `D`, the dimension `d = dim ⟨X⟩`, the number of points
`A = |X|` and the threshold `s = s_h(X)` (radius `√rho2`) of a finite call; in Step 5 the number
`k` of executed greedy pivots. The children are the executed calls, in order:

* lattice call: the shell calls `latticeStepCallsF` of `latticeStepF` with the finite solver
  `shellF … fuel` (block `|B|`);
* Step 3: the lattice call on `J ∩ W`, then the one on `π_{W⊥} J` if the first is nonempty
  (`step3F` binds the first result before making the second call);
* Step 4: the label lattice call, then the fiber comparisons `step4CallsF`;
* Step 5: the level comparisons `step5LevelTriplesF`, then the star lattice calls
  `step5TuplesF`, with the solvers `centeredSolverF (shellF … fuel)` and `latticeF … fuel`.

Leaves: fuel `0`, rejections and the base cases of Step 1.

## Main results

* `valid_execTree`: **the executed tree is valid** (Lemma 19's invariants), for every fuel: from
  a lattice call on independent bases, and from a finite call under `ShellCallInv`, the
  configuration property (5) and `d ≤ D`.
* `nodes_execLatticeTree_le`: **Theorem 3, counting**: the executed tree of a lattice call on an
  independent basis `B` has at most `2^{2^199 |B|}` nodes.
* `nodes_execLatticeTree_lipF_le`: the executed tree of `lipF`'s top-level call on rank-`n`
  positive definite inputs has at most `2^{2^199 n}` nodes; `execLatticeTree_lipF`: its root is a
  rank-`n` lattice node whose children are the trees of exactly the calls `latticeStepCallsF`
  made by `lipF`'s top-level lattice step.
* Step 5 with the executed pivots (Eq. (34)): `sub_one_mul_totalRank_lt_of_greedySteps`, the
  hypothesis-parametrized form of `greedyStop_sub_one_mul_lt` (any chain with the maximizing
  property of Eq. (15)); `greedyPivotsF_maximizing` (the executed chain has it, by the
  first-maximizer rule); `mul_log_le_greedyPivotsF` (`k log₂ A ≤ 16 d`).
* One step at a time: `valid_execLatticeNode` (lattice nodes), `valid_execShellNode_cut3`,
  `valid_execShellNode_cut4`, `valid_execShellNode_stars`, `valid_execShellNode`.
* `exists_shellCallInv_not_valid_execShellTree`: the configuration hypothesis of the finite-call
  statement cannot be dropped (see the notes).

## Notes

* **All invariants of `CallTree.ValidWith 1` hold for the executed nodes**, including the child
  counts: the executed calls of Steps 3 and 4 are among the potential ones (at most two lattice
  calls; distinct label pairs with fibers of equal size, `subperm_step4CallsWithF`, so
  `∑ a² ≤ A²`); in Step 5, with `k` the executed pivot count, there are at most `kA²` level
  comparisons and at most `A^k` star lattice calls, and `1 ≤ k ≤ A`, `k log₂ A ≤ 16 d` follow
  from the maximizing property alone, as in the proof of Lemma 19. No gap in Lemma 19 was found.
* **The finite-call statement needs the configuration property (5)** of the realized source
  list (radius `√rho2`, pairwise distances at least the radius), in addition to the standing
  hypotheses `ShellCallInv` of `recursionF_spec`: validity requires `A ≤ 3^d` at every finite
  node (Lemma 2's packing bound), and `ShellCallInv` alone allows the `12` integer points of
  norm `5` in `ℚ²` (`d ≤ 2`, `A = 12 > 3²`; `exists_shellCallInv_not_valid_execShellTree`).
  Every executed finite call is on a configuration (`execShellCall_of_mem_latticeStepCallsF`,
  `execChild_spec`), so the lattice statement needs no extra hypothesis.
* No fuel bound is needed for validity (as for the potential tree). The lattice node records the
  realized rank `rk(ℤB)`; its children have block `|B|`, which is the same number for
  independent `B` (`length_eq_finrank`).
-/

noncomputable section

namespace SingleExponentialLIP

/-- **Eq. (34) for any maximizing chain** (hypothesis-parametrized form of
`greedyStop_sub_one_mul_lt`). Let `T₀, T₁, …` be subspaces such that for every `j < k` the
stopping condition fails, `2 dim T_j < d`, and `T_{j+1}` is at least as large as every
`T_j ⊔ U_i` (the maximizing property of Eq. (15), whatever the tie-breaking rule). If `δ = 0`,
then `(k − 1) R < d m`. -/
theorem sub_one_mul_totalRank_lt_of_greedySteps {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype ι] [Nonempty ι] (U : ι → Submodule K V)
    (h0 : dichotomyMax U = 0) (T : ℕ → Submodule K V) {k : ℕ}
    (hstep : ∀ j < k, 2 * Module.finrank K (T j) < Module.finrank K V ∧
      ∀ i, Module.finrank K ↥(T j ⊔ U i) ≤ Module.finrank K (T (j + 1)))
    (hd : 0 < Module.finrank K V) :
    (k - 1) * totalRank U < Module.finrank K V * Fintype.card ι := by
  have hm : 0 < Fintype.card ι := Fintype.card_pos
  -- every step before the stopping index raises `2m dim T` by at least `R` (Lemma 7)
  have hinc : ∀ j < k, totalRank U + 2 * Fintype.card ι * Module.finrank K (T j) ≤
      2 * Fintype.card ι * Module.finrank K (T (j + 1)) := by
    intro j hj
    obtain ⟨hT, hmax⟩ := hstep j hj
    obtain ⟨i₀, hi₀⟩ := exists_le_finrank_sup_sub U h0 (T j) hT
    have hle : (Module.finrank K ↥(T j ⊔ U i₀) : ℚ) ≤ Module.finrank K (T (j + 1)) := by
      exact_mod_cast hmax i₀
    have hm' : (0 : ℚ) < 2 * Fintype.card ι := by
      have : (0 : ℚ) < Fintype.card ι := by exact_mod_cast hm
      linarith
    rw [div_le_iff₀ hm'] at hi₀
    have hexp : ((Module.finrank K ↥(T j ⊔ U i₀) : ℚ) - Module.finrank K (T j)) *
        (2 * Fintype.card ι) = 2 * Fintype.card ι * (Module.finrank K ↥(T j ⊔ U i₀) : ℚ) -
          2 * Fintype.card ι * (Module.finrank K (T j) : ℚ) := by ring
    have hle2 : 2 * (Fintype.card ι : ℚ) * Module.finrank K ↥(T j ⊔ U i₀) ≤
        2 * Fintype.card ι * Module.finrank K (T (j + 1)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h' : (totalRank U : ℚ) + 2 * Fintype.card ι * Module.finrank K (T j) ≤
        2 * Fintype.card ι * Module.finrank K (T (j + 1)) := by linarith
    exact_mod_cast h'
  -- summing the increments
  have hsum : ∀ j ≤ k, j * totalRank U ≤ 2 * Fintype.card ι * Module.finrank K (T j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hinc j (by omega)
      rw [add_one_mul]
      omega
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, Nat.zero_sub, Nat.zero_mul]
    exact Nat.mul_pos hd hm
  · have hlt : k - 1 < k := Nat.sub_lt hk Nat.one_pos
    have h1 := hsum (k - 1) hlt.le
    have h2 := (hstep (k - 1) hlt).1
    calc (k - 1) * totalRank U ≤ 2 * Fintype.card ι * Module.finrank K (T (k - 1)) := h1
      _ = Fintype.card ι * (2 * Module.finrank K (T (k - 1))) := by ring
      _ < Fintype.card ι * Module.finrank K V := Nat.mul_lt_mul_of_pos_left h2 hm
      _ = Module.finrank K V * Fintype.card ι := Nat.mul_comm _ _

end SingleExponentialLIP

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace Matrix
open Submodule

variable {n n' : ℕ}

/-! ### The executed call tree -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]

/-- A finite node of the executed tree for the call `Shell_D(X, ·)` with squared radius `rho2`:
block `D`, and the parameters of the realized configuration `X ↦ realize b X` with radius
`√rho2`, as in `finiteTree`: dimension `dim ⟨X⟩`, `|X|` points and threshold `s_h(X)`; `k` is the
pivot count (Step 5) and `cs` the children. -/
def execFiniteNode (b : Fin n → E) (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (k : ℕ)
    (cs : List (EdgeKind × CallTree)) : CallTree :=
  .finite D (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)))
    (X.map (realize b)).toFinset.card
    (threshold (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ))) k cs

/-- **One executed finite node** (the shape of `shellStepF`): `S` and `L` are the finite and
lattice solvers of the executed recursion (they decide which calls are made), `TS` and `TL` the
trees of its finite and lattice calls. After a rejection and in the base cases of Step 1 the node
is a leaf. In Step 3 the children are the lattice call on `J ∩ W` and, if it is nonempty, the
lattice call on `π_{W⊥} J`; in Step 4 the label lattice call and the executed fiber comparisons
`step4CallsF`; in Step 5 the executed level comparisons `step5LevelTriplesF` and star lattice
calls `step5TuplesF` at the executed greedy pivots `greedyPivotsF`, whose number is the node's
`k`. -/
def execShellNode (b : Fin n → E) (SO : ShrunkSubspaceOracle) (PF : PointFilter)
    (MO : MembershipOracle) (HO : HermiteOracle)
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    (L : List (Vec n) → List (Vec n') → Option (CosetF n n'))
    (TS : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → CallTree)
    (TL : List (Vec n) → List (Vec n') → CallTree)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (D : ℕ)
    (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ) : CallTree :=
  match branchF SO HO D G G' X X' rho2 rho2' with
  | .reject => execFiniteNode b D X rho2 0 []
  | .trivial => execFiniteNode b D X rho2 0 []
  | .gramGraph => execFiniteNode b D X rho2 0 []
  | .cut3 W W' => execFiniteNode b D X rho2 0
      ((.cutLattice, TL (sectionBasis HO G (spanBasis HO X) W)
          (sectionBasis HO G' (spanBasis HO X') W')) ::
        if (L (sectionBasis HO G (spanBasis HO X) W)
            (sectionBasis HO G' (spanBasis HO X') W')).isSome then
          [(.cutLattice, TL (projBasis HO G (spanBasis HO X) W)
            (projBasis HO G' (spanBasis HO X') W'))]
        else [])
  | .cut4 W W' => execFiniteNode b D X rho2 0
      ((.labelLattice, TL (step4LatticeArgsF HO G G' X X' W W').1
          (step4LatticeArgsF HO G G' X X' W W').2) ::
        (step4CallsF PF HO L G G' X X' W W').map fun p =>
          (.fiber, TS D (step4SolverArgsF HO G G' X X' W W' p).1
            (headRho2F G (step4SolverArgsF HO G G' X X' W W' p).1)
            (step4SolverArgsF HO G G' X X' W W' p).2
            (headRho2F G' (step4SolverArgsF HO G G' X X' W W' p).2)))
  | .stars => execFiniteNode b D X rho2 (greedyPivotsF G X rho2).length
      ((step5LevelTriplesF G G' X X' rho2 rho2' (greedyPivotsF G X rho2)).map (fun q =>
          (.level, TS D (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).1
            (headRho2F G (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).1)
            (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).2
            (headRho2F G'
              (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).2))) ++
        (step5TuplesF PF MO HO (centeredSolverF S G G' D) G G' X X' rho2 rho2'
            (greedyPivotsF G X rho2)).map (fun ws =>
          (.starLattice,
            TL (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).1
              (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).2)))

variable (b : Fin n → E) (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
  (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

mutual
/-- **The executed call tree of a lattice call** `latticeF … fuel B B'`: a lattice node of rank
`rk(ℤB)` (realized by `b`); with fuel `fuel + 1` its children are the trees of the shell calls
`latticeStepCallsF` executed by `latticeStepF` with the finite solver `shellF … fuel`, in
order. -/
def execLatticeTree : ℕ → List (Vec n) → List (Vec n') → CallTree
  | 0, B, _ => .lattice (Module.finrank ℝ (latticeSpan (latticeOf b B))) []
  | fuel + 1, B, B' => .lattice (Module.finrank ℝ (latticeSpan (latticeOf b B)))
      ((latticeStepCallsF HO VO (shellF PF BS MO HO VO GO SO G G' fuel) G G' B B').map fun p =>
        execShellTree fuel B.length p.1.1 p.1.2 p.2.1 p.2.2)
/-- **The executed call tree of a finite call** `shellF … fuel D X rho2 X' rho2'`: a leaf with
no fuel, and otherwise the node `execShellNode` of `shellStepF`, with the solvers `shellF … fuel`,
`latticeF … fuel` and the trees of the calls one fuel level down. -/
def execShellTree : ℕ → ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → CallTree
  | 0, D, X, rho2, _, _ => execFiniteNode b D X rho2 0 []
  | fuel + 1, D, X, rho2, X', rho2' => execShellNode b SO PF MO HO
      (shellF PF BS MO HO VO GO SO G G' fuel) (latticeF PF BS MO HO VO GO SO G G' fuel)
      (execShellTree fuel) (execLatticeTree fuel) G G' D X rho2 X' rho2'
end

end Defs

/-! ### Unfolding and shapes -/

section Unfold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  (b : Fin n → E) (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
  (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
  (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- With no fuel the executed lattice call is a leaf. -/
theorem execLatticeTree_zero (B : List (Vec n)) (B' : List (Vec n')) :
    execLatticeTree b PF BS MO HO VO GO SO G G' 0 B B' =
      .lattice (Module.finrank ℝ (latticeSpan (latticeOf b B))) [] := rfl

/-- **The node of an executed lattice call**: its children are the trees of the executed shell
calls `latticeStepCallsF` of `latticeF … (fuel + 1) = latticeStepF … (shellF … fuel)`, in order,
with block `|B|`. -/
theorem execLatticeTree_succ (fuel : ℕ) (B : List (Vec n)) (B' : List (Vec n')) :
    execLatticeTree b PF BS MO HO VO GO SO G G' (fuel + 1) B B' =
      .lattice (Module.finrank ℝ (latticeSpan (latticeOf b B)))
        ((latticeStepCallsF HO VO (shellF PF BS MO HO VO GO SO G G' fuel) G G' B B').map fun p =>
          execShellTree b PF BS MO HO VO GO SO G G' fuel B.length p.1.1 p.1.2 p.2.1 p.2.2) :=
  rfl

/-- With no fuel the executed finite call is a leaf. -/
theorem execShellTree_zero (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n'))
    (rho2' : ℚ) :
    execShellTree b PF BS MO HO VO GO SO G G' 0 D X rho2 X' rho2' =
      execFiniteNode b D X rho2 0 [] := rfl

/-- One unfolding of the executed finite call. -/
theorem execShellTree_succ (fuel D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n'))
    (rho2' : ℚ) :
    execShellTree b PF BS MO HO VO GO SO G G' (fuel + 1) D X rho2 X' rho2' =
      execShellNode b SO PF MO HO (shellF PF BS MO HO VO GO SO G G' fuel)
        (latticeF PF BS MO HO VO GO SO G G' fuel) (execShellTree b PF BS MO HO VO GO SO G G' fuel)
        (execLatticeTree b PF BS MO HO VO GO SO G G' fuel) G G' D X rho2 X' rho2' := rfl

variable {b SO PF MO HO G G'}
  {S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n')}
  {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
  {TS : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → CallTree}
  {TL : List (Vec n) → List (Vec n') → CallTree} {D : ℕ} {X : List (Vec n)} {rho2 : ℚ}
  {X' : List (Vec n')} {rho2' : ℚ}

/-- The executed node after a rejection of Steps 1–2: a leaf. -/
theorem execShellNode_of_reject (h : branchF SO HO D G G' X X' rho2 rho2' = .reject) :
    execShellNode b SO PF MO HO S L TS TL G G' D X rho2 X' rho2' =
      execFiniteNode b D X rho2 0 [] := by
  rw [execShellNode, h]

/-- The executed node in the base case `|X| = |X'| ≤ 1`: a leaf. -/
theorem execShellNode_of_trivial (h : branchF SO HO D G G' X X' rho2 rho2' = .trivial) :
    execShellNode b SO PF MO HO S L TS TL G G' D X rho2 X' rho2' =
      execFiniteNode b D X rho2 0 [] := by
  rw [execShellNode, h]

/-- The executed node in the base case of a small window: a leaf. -/
theorem execShellNode_of_gramGraph (h : branchF SO HO D G G' X X' rho2 rho2' = .gramGraph) :
    execShellNode b SO PF MO HO S L TS TL G G' D X rho2 X' rho2' =
      execFiniteNode b D X rho2 0 [] := by
  rw [execShellNode, h]

/-- The executed node in Step 3: the lattice call on `J ∩ W`, then (if it is nonempty) the lattice
call on `π_{W⊥} J`. -/
theorem execShellNode_of_cut3 {W : List (Vec n)} {W' : List (Vec n')}
    (h : branchF SO HO D G G' X X' rho2 rho2' = .cut3 W W') :
    execShellNode b SO PF MO HO S L TS TL G G' D X rho2 X' rho2' =
      execFiniteNode b D X rho2 0
        ((.cutLattice, TL (sectionBasis HO G (spanBasis HO X) W)
            (sectionBasis HO G' (spanBasis HO X') W')) ::
          if (L (sectionBasis HO G (spanBasis HO X) W)
              (sectionBasis HO G' (spanBasis HO X') W')).isSome then
            [(.cutLattice, TL (projBasis HO G (spanBasis HO X) W)
              (projBasis HO G' (spanBasis HO X') W'))]
          else []) := by
  rw [execShellNode, h]

/-- The executed node in Step 4: the label lattice call, then the executed fiber comparisons. -/
theorem execShellNode_of_cut4 {W : List (Vec n)} {W' : List (Vec n')}
    (h : branchF SO HO D G G' X X' rho2 rho2' = .cut4 W W') :
    execShellNode b SO PF MO HO S L TS TL G G' D X rho2 X' rho2' =
      execFiniteNode b D X rho2 0
        ((.labelLattice, TL (step4LatticeArgsF HO G G' X X' W W').1
            (step4LatticeArgsF HO G G' X X' W W').2) ::
          (step4CallsF PF HO L G G' X X' W W').map fun p =>
            (.fiber, TS D (step4SolverArgsF HO G G' X X' W W' p).1
              (headRho2F G (step4SolverArgsF HO G G' X X' W W' p).1)
              (step4SolverArgsF HO G G' X X' W W' p).2
              (headRho2F G' (step4SolverArgsF HO G G' X X' W W' p).2))) := by
  rw [execShellNode, h]

/-- The executed node in Step 5: the executed level comparisons, then the executed star lattice
calls, with `k` the number of executed greedy pivots. -/
theorem execShellNode_of_stars (h : branchF SO HO D G G' X X' rho2 rho2' = .stars) :
    execShellNode b SO PF MO HO S L TS TL G G' D X rho2 X' rho2' =
      execFiniteNode b D X rho2 (greedyPivotsF G X rho2).length
        ((step5LevelTriplesF G G' X X' rho2 rho2' (greedyPivotsF G X rho2)).map (fun q =>
            (.level, TS D (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).1
              (headRho2F G (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).1)
              (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).2
              (headRho2F G'
                (step5SolverArgsF G G' X X' rho2 rho2' (greedyPivotsF G X rho2) q).2))) ++
          (step5TuplesF PF MO HO (centeredSolverF S G G' D) G G' X X' rho2 rho2'
              (greedyPivotsF G X rho2)).map (fun ws =>
            (.starLattice,
              TL (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).1
                (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).2))) := by
  rw [execShellNode, h]

/-- An executed finite node carries the parameters of its realized configuration. -/
theorem execShellNode_shape :
    ∃ k cs, execShellNode b SO PF MO HO S L TS TL G G' D X rho2 X' rho2' =
      execFiniteNode b D X rho2 k cs := by
  unfold execShellNode
  split <;> exact ⟨_, _, rfl⟩

variable (b PF MO HO SO G G')

/-- **Shape of an executed lattice call**: a lattice node of rank `rk(ℤB)` (realized). -/
theorem execLatticeTree_shape (fuel : ℕ) (B : List (Vec n)) (B' : List (Vec n')) :
    ∃ cs, execLatticeTree b PF BS MO HO VO GO SO G G' fuel B B' =
      .lattice (Module.finrank ℝ (latticeSpan (latticeOf b B))) cs := by
  cases fuel with
  | zero => exact ⟨[], rfl⟩
  | succ fuel => exact ⟨_, rfl⟩

/-- **Shape of an executed finite call**: a finite node of block `D` with the parameters
`d = dim ⟨X⟩`, `A = |X|`, `s = s_h(X)` of the realized configuration with radius `√rho2`. -/
theorem execShellTree_shape (fuel D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n'))
    (rho2' : ℚ) :
    ∃ k cs, execShellTree b PF BS MO HO VO GO SO G G' fuel D X rho2 X' rho2' =
      execFiniteNode b D X rho2 k cs := by
  cases fuel with
  | zero => exact ⟨0, [], rfl⟩
  | succ fuel => exact execShellNode_shape

end Unfold

/-! ### The executed greedy chain is a maximizing chain -/

section GreedyExec

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℚ E]
  [IsScalarTower ℚ ℝ E] [DecidableEq E] {b : Fin n → E} {G : Matrix (Fin n) (Fin n) ℚ}

/-- The rational star sum `T = Σ U_z` of a list of pivots `zs`, as a subspace of `⟨X⟩_ℚ`. -/
def execStarSum (b : Fin n → E) (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n))
    (rho2 s : ℚ) (zs : List (Vec n)) :
    Submodule ℚ (span ℚ ((X.map (realize b)).toFinset : Set E)) :=
  Submodule.comap (span ℚ ((X.map (realize b)).toFinset : Set E)).subtype
    (span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 s zs}))

omit [IsScalarTower ℚ ℝ E] in
/-- The realized stars of pivots in `X` span a subspace of `⟨X⟩_ℚ`. -/
theorem execTree_span_rat_starsOfF_le {X : List (Vec n)} {rho2 s : ℚ} {zs : List (Vec n)}
    (hzs : ∀ z ∈ zs, z ∈ X) :
    span ℚ (realize b '' {x | x ∈ starsOfF G X rho2 s zs}) ≤
      span ℚ ((X.map (realize b)).toFinset : Set E) := by
  rw [coe_toFinset_map_realize]
  refine span_mono (Set.image_mono fun x hx => ?_)
  obtain ⟨z, hz, hx⟩ := List.mem_flatMap.1 hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hzs _ hz
  · exact (mem_neighborsF.1 hx).1

omit [IsScalarTower ℚ ℝ E] in
/-- `dim T = rankF` of the concatenated stars. -/
theorem finrank_execStarSum (hbli : LinearIndependent ℝ b) {X : List (Vec n)} {rho2 s : ℚ}
    {zs : List (Vec n)} (hzs : ∀ z ∈ zs, z ∈ X) :
    Module.finrank ℚ (execStarSum b G X rho2 s zs) = rankF (starsOfF G X rho2 s zs) := by
  rw [execStarSum, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    inf_eq_right.2 (execTree_span_rat_starsOfF_le hzs), finrank_span_rat_realize hbli]

omit [IsScalarTower ℚ ℝ E] in
/-- `T(ys) ⊔ U_z = T(ys ++ [z])` for an eligible pivot `z`. -/
theorem execStarSum_sup_ratStar (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {X : List (Vec n)} {rho2 : ℚ} {ρ : ℝ} (hρ : ρ ^ 2 = rho2)
    {s : ℚ} (hs : (s : ℝ) = threshold (X.map (realize b)).toFinset ρ) {ys : List (Vec n)}
    (hys : ∀ y ∈ ys, y ∈ X) {z : Vec n} (hz : z ∈ X)
    (hzE : realize b z ∈ eligible (X.map (realize b)).toFinset ρ) :
    execStarSum b G X rho2 s ys ⊔ ratStar (X.map (realize b)).toFinset ρ ⟨realize b z, hzE⟩ =
      execStarSum b G X rho2 s (ys ++ [z]) := by
  have hzX : realize b z ∈ (X.map (realize b)).toFinset :=
    List.mem_toFinset.2 (List.mem_map_of_mem hz)
  have hyz : ∀ y ∈ ys ++ [z], y ∈ X := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact hys y hy
    · rw [List.mem_singleton.1 hy]
      exact hz
  apply Submodule.map_injective_of_injective
    (span ℚ ((X.map (realize b)).toFinset : Set E)).injective_subtype
  rw [Submodule.map_sup, execStarSum, execStarSum, Submodule.map_comap_subtype,
    Submodule.map_comap_subtype, inf_eq_right.2 (execTree_span_rat_starsOfF_le hys),
    inf_eq_right.2 (execTree_span_rat_starsOfF_le hyz), ratStar, Submodule.map_comap_subtype,
    inf_eq_right.2 (span_mono (Finset.coe_subset.2 (star_subset hzX))),
    starsOfF_append_singleton]
  have e : {x | x ∈ starsOfF G X rho2 s ys ++ starF G X rho2 s z} =
      {x | x ∈ starsOfF G X rho2 s ys} ∪ {x | x ∈ starF G X rho2 s z} :=
    Set.ext fun x => List.mem_append
  rw [e, Set.image_union, span_union, image_realize_starF hb hbli hρ X hs z]

omit [IsScalarTower ℚ ℝ E] in
/-- **The executed greedy chain is a maximizing chain** (Eq. (15) with the first maximizer in input
order). For `j < k`: `2 dim T_j < d`, and `T_{j+1}` is at least as large as `T_j ⊔ U_z` for every
eligible pivot `z`. -/
theorem greedyPivotsF_maximizing (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {X : List (Vec n)} (hX : X.Nodup) {rho2 : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) :
    ∀ j < (greedyPivotsF G X rho2).length,
      2 * Module.finrank ℚ (execStarSum b G X rho2 (thresholdF G X rho2)
          ((greedyPivotsF G X rho2).take j)) <
        Module.finrank ℚ (span ℚ ((X.map (realize b)).toFinset : Set E)) ∧
      ∀ i : eligible (X.map (realize b)).toFinset ρ,
        Module.finrank ℚ ↥(execStarSum b G X rho2 (thresholdF G X rho2)
            ((greedyPivotsF G X rho2).take j) ⊔ ratStar (X.map (realize b)).toFinset ρ i) ≤
          Module.finrank ℚ (execStarSum b G X rho2 (thresholdF G X rho2)
            ((greedyPivotsF G X rho2).take (j + 1))) := by
  intro j hj
  have hs := realize_thresholdF hb hbli hρ hX
  have hzsZ := (greedyPivotsF_spec G X rho2).2
  have hsubX : ∀ m, ∀ z ∈ (greedyPivotsF G X rho2).take m, z ∈ X := fun m z hz =>
    (mem_eligibleF.1 (hzsZ z (List.mem_of_mem_take hz))).1
  obtain ⟨hfirst, hlt, -⟩ := (greedyPivotsF_chain G X rho2).1 j hj
  have hfW : Module.finrank ℚ (span ℚ ((X.map (realize b)).toFinset : Set E)) = rankF X := by
    rw [coe_toFinset_map_realize, finrank_span_rat_realize hbli]
  refine ⟨?_, fun i => ?_⟩
  · rw [finrank_execStarSum hbli (hsubX j), hfW]
    exact hlt
  · obtain ⟨y, hy⟩ := i
    have hy' : y ∈ ((eligibleF G X rho2 (thresholdF G X rho2)).map (realize b)).toFinset := by
      rw [toFinset_map_eligibleF hb hbli hρ hX hs]
      exact hy
    obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy')
    have hz₀X : z₀ ∈ X := (mem_eligibleF.1 hz₀).1
    have htake : (greedyPivotsF G X rho2).take (j + 1) =
        (greedyPivotsF G X rho2).take j ++ [(greedyPivotsF G X rho2)[j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
    have hzjX : (greedyPivotsF G X rho2)[j] ∈ X :=
      (mem_eligibleF.1 (hzsZ _ (List.getElem_mem hj))).1
    rw [execStarSum_sup_ratStar hb hbli hρ hs (hsubX j) hz₀X hy, htake,
      finrank_execStarSum hbli (fun z hz => by
        rcases List.mem_append.1 hz with hz | hz
        · exact hsubX j z hz
        · rw [List.mem_singleton.1 hz]
          exact hz₀X),
      finrank_execStarSum hbli (fun z hz => by
        rcases List.mem_append.1 hz with hz | hz
        · exact hsubX j z hz
        · rw [List.mem_singleton.1 hz]
          exact hzjX),
      starsOfF_append_singleton, starsOfF_append_singleton]
    exact (firstMaxF_spec hfirst).2.1 z₀ hz₀

omit [IsScalarTower ℚ ℝ E] in
/-- **Eq. (34) for the executed pivots, product form**: in the Step 5 branch (`δ = 0`),
`(k − 1) R < d m` for the number `k` of executed greedy pivots. -/
theorem sub_one_mul_totalRank_lt_greedyPivotsF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {X : List (Vec n)} (hX : X.Nodup) {rho2 : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) [Nonempty (eligible (X.map (realize b)).toFinset ρ)]
    (h0 : dichotomyMax (ratStar (X.map (realize b)).toFinset ρ) = 0)
    (hd : 0 < Module.finrank ℚ (span ℚ ((X.map (realize b)).toFinset : Set E))) :
    ((greedyPivotsF G X rho2).length - 1) * totalRank (ratStar (X.map (realize b)).toFinset ρ) <
      Module.finrank ℚ (span ℚ ((X.map (realize b)).toFinset : Set E)) *
        Fintype.card (eligible (X.map (realize b)).toFinset ρ) :=
  sub_one_mul_totalRank_lt_of_greedySteps _ h0
    (fun j => execStarSum b G X rho2 (thresholdF G X rho2) ((greedyPivotsF G X rho2).take j))
    (greedyPivotsF_maximizing hb hbli hX hρ) hd

end GreedyExec

/-! ### Eq. (34) for the executed pivots -/

section PivotBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ}

/-- The stars of the eligible pivots of a configuration are nonzero. -/
theorem execTree_one_le_finrank_ratStar {X : Finset E} {ρ : ℝ} (hconf : IsShellConfig X ρ)
    (hJ : LocallyFinite (AddSubgroup.closure (X : Set E))) (z : eligible X ρ) :
    1 ≤ Module.finrank ℚ (ratStar X ρ z) := by
  rw [finrank_ratStar hJ ρ z]
  have hz0 : (z : E) ≠ 0 := by
    intro h0
    have := hconf.norm_eq z (eligible_subset X ρ z.2)
    rw [h0, norm_zero] at this
    exact hconf.radius_pos.ne this
  have hzmem : (z : E) ∈ span ℝ (SingleExponentialLIP.star X ρ z : Set E) :=
    subset_span (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  have hne0 : span ℝ (SingleExponentialLIP.star X ρ z : Set E) ≠ ⊥ := fun h => hz0 (by
    rw [h] at hzmem
    exact (Submodule.mem_bot ℝ).1 hzmem)
  exact Nat.one_le_iff_ne_zero.2 fun h0 => hne0 (Submodule.finrank_eq_zero.1 h0)

/-- **Eq. (34) for the executed pivots** (`k log₂ A ≤ 16 d`). In the Step 5 branch (`δ = 0`) of a
configuration in a large window, the number `k` of executed greedy pivots (`greedyPivotsF`,
first maximizers in input order) satisfies `k ⌊log₂ A⌋ ≤ 16 d`. The proof is that of
`valid_potentialTree` with the maximizing property of the executed chain
(`greedyPivotsF_maximizing`) in place of that of `greedyChoice`. -/
theorem mul_log_le_greedyPivotsF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {X : List (Vec n)} (hX : X.Nodup) {rho2 : ℚ} {ρ : ℝ}
    (hρ : ρ ^ 2 = rho2) {D : ℕ} (hconf : IsShellConfig (X.map (realize b)).toFinset ρ)
    (hX2 : 2 ≤ (X.map (realize b)).toFinset.card)
    (hwin : largeShellCutoff D ≤ window (X.map (realize b)).toFinset.card)
    (h0 : dichotomyMax (ratStar (X.map (realize b)).toFinset ρ) = 0) :
    (greedyPivotsF G X rho2).length * Nat.log 2 (X.map (realize b)).toFinset.card ≤
      16 * Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) := by
  set Xr := (X.map (realize b)).toFinset with hXr
  have hZ : (eligible Xr ρ).Nonempty := eligible_nonempty hX2 hwin
  have := hZ.coe_sort
  have hJ : LocallyFinite (AddSubgroup.closure (Xr : Set E)) :=
    locallyFinite_closure_toFinset_map_realize hb X
  have hdQ : Module.finrank ℝ (span ℝ (Xr : Set E)) = Module.finrank ℚ (span ℚ (Xr : Set E)) :=
    finrank_span_real_eq hJ subset_rfl
  have hA3 : Xr.card ≤ 3 ^ Module.finrank ℝ (span ℝ (Xr : Set E)) :=
    card_le_three_pow_finrank_span Xr hconf.radius_pos hconf.norm_eq hconf.dist_ge
  obtain ⟨z₁⟩ := ‹Nonempty (eligible Xr ρ)›
  have hd0 : 0 < Module.finrank ℚ (span ℚ (Xr : Set E)) :=
    lt_of_lt_of_le (execTree_one_le_finrank_ratStar hconf hJ z₁) (Submodule.finrank_le _)
  obtain ⟨z₀, -, hz₀min⟩ := Finset.exists_min_image Finset.univ
    (fun z : eligible Xr ρ => Module.finrank ℚ (ratStar Xr ρ z)) Finset.univ_nonempty
  set t := Module.finrank ℚ (ratStar Xr ρ z₀) with ht
  have hRt : Fintype.card (eligible Xr ρ) * t ≤ totalRank (ratStar Xr ρ) := by
    unfold totalRank
    rw [← smul_eq_mul, ← Finset.card_univ]
    exact Finset.card_nsmul_le_sum _ _ _ fun z _ => hz₀min z (Finset.mem_univ z)
  have hlt := sub_one_mul_totalRank_lt_greedyPivotsF (G := G) hb hbli hX hρ h0 hd0
  have hm : 0 < Fintype.card (eligible Xr ρ) := Fintype.card_pos
  have hkt : ((greedyPivotsF G X rho2).length - 1) * t <
      Module.finrank ℝ (span ℝ (Xr : Set E)) := by
    rw [hdQ]
    by_contra hcon
    push Not at hcon
    have h1 := Nat.mul_le_mul_right (Fintype.card (eligible Xr ρ)) hcon
    have h2 := Nat.mul_le_mul_left ((greedyPivotsF G X rho2).length - 1) hRt
    nlinarith
  have hB : 2 ^ (window Xr.card / 4) < 3 ^ t := by
    have hz₀X : (z₀ : E) ∈ Xr := eligible_subset Xr ρ z₀.2
    have helig := (Finset.mem_filter.1 z₀.2).2
    have h := succ_neighborQuota_le_three_pow_finrank hconf hz₀X helig
    have ht' : Module.finrank ℝ (span ℝ ((insert (z₀ : E)
        (neighbors Xr ρ (threshold Xr ρ) z₀) : Finset E) : Set E)) = t := by
      rw [ht, finrank_ratStar hJ ρ z₀]
      rfl
    rw [ht'] at h
    unfold shellQuota neighborQuota at h
    omega
  exact mul_log_le_of_greedy hX2 hA3 ((eight_le_largeShellCutoff D).trans hwin) hB hkt

end PivotBound


/-! ### Validity: headers, leaves and lattice nodes -/

section ValidBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The point count of an executed finite node. -/
theorem pointCount_execFiniteNode (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (k : ℕ)
    (cs : List (EdgeKind × CallTree)) :
    (execFiniteNode b D X rho2 k cs).pointCount = (X.map (realize b)).toFinset.card := rfl

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **A leaf of the executed tree is valid**: the header invariants `A ≤ 3^d`, `d ≤ D`, and in a
large window `0 < s`, `1/s ≤ M_h` (Lemma 6, Eq. (7)) hold for a configuration. -/
theorem valid_execFiniteNode_nil {D : ℕ} {X : List (Vec n)} {rho2 : ℚ} (k : ℕ)
    (hconf : 2 ≤ (X.map (realize b)).toFinset.card →
      IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)))
    (hdim : Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D) :
    (execFiniteNode b D X rho2 k []).Valid := by
  obtain ⟨hA3, hhead⟩ := header_valid hconf hdim
  exact valid_finite_of (by simp) hA3 hdim (fun _ => rfl)
    fun hA hw => ⟨(hhead hA hw).1, (hhead hA hw).2, Or.inl ⟨by simp, by simp⟩⟩

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **An inner executed finite node is valid** once its children are valid and come from Step 3,
4 or 5: the header invariants hold for a configuration, and a node past the tests of Step 1
(`|X| ≥ 2`, `h ≥ g(D)`) is not a base case. -/
theorem valid_execFiniteNode_of (hbli : LinearIndependent ℝ b) {D : ℕ} {X : List (Vec n)}
    {rho2 : ℚ} {k : ℕ} {cs : List (EdgeKind × CallTree)} (hX : X.Nodup)
    (hconf : 2 ≤ (X.map (realize b)).toFinset.card →
      IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)))
    (hdim : Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D)
    (h1 : 1 < X.length) (hw : largeShellCutoff D ≤ window X.length)
    (hvalid : ∀ p ∈ cs, p.2.Valid)
    (hstep : CallTree.CutStep (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)))
        cs ∨
      CallTree.FiberStep 1 D (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)))
        (X.map (realize b)).toFinset.card
        (threshold (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ))) cs ∨
      CallTree.StarStep D (Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)))
        (X.map (realize b)).toFinset.card
        (threshold (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ))) k cs) :
    (execFiniteNode b D X rho2 k cs).Valid := by
  obtain ⟨hA3, hhead⟩ := header_valid hconf hdim
  have hcard := card_toFinset_map hbli hX
  exact valid_finite_of hvalid hA3 hdim (fun hbase => absurd hbase (by rw [hcard]; omega))
    fun hA hw' => ⟨(hhead hA hw').1, (hhead hA hw').2, hstep⟩

/-- **The executed shell calls of a lattice call satisfy the standing hypotheses**, the
configuration property (5) (they are shortest shells, `isShellConfig_shortestShell`) and
`d ≤ D = |B|`. -/
theorem execShellCall_of_mem_latticeStepCallsF (HO : HermiteOracle) (VO : VoronoiOracle)
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b')
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n')) {B : List (Vec n)}
    {B' : List (Vec n')} (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get)
    {p : (List (Vec n) × ℚ) × (List (Vec n') × ℚ)} (hp : p ∈ latticeStepCallsF HO VO S G G' B B') :
    ShellCallInv b b' G G' p.1.1 p.1.2 p.2.1 p.2.2 ∧
      (2 ≤ (p.1.1.map (realize b)).toFinset.card →
        IsShellConfig (p.1.1.map (realize b)).toFinset (Real.sqrt (p.1.2 : ℝ))) ∧
      Module.finrank ℝ (span ℝ ((p.1.1.map (realize b)).toFinset : Set E)) ≤ B.length := by
  obtain ⟨⟨X, q⟩, ⟨X', q'⟩⟩ := p
  obtain ⟨hp1, hp2⟩ := List.of_mem_zip ((latticeStepCallsF_isPrefix HO VO S G G' B B').subset hp)
  obtain ⟨B₀, hB₀, hB₀ne, hB₀len, he⟩ := exists_of_mem_shellChainF HO VO hQ hb hbQ hbli hB hp1
  obtain ⟨B₀', hB₀', -, -, he'⟩ := exists_of_mem_shellChainF HO VO hQ' hb' hbQ' hbli' hB' hp2
  simp only [Prod.mk.injEq] at he he'
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, rfl⟩ := he'
  have hK := locallyFinite_latticeOf hQ hbQ B₀
  refine ⟨shellCallInv_shellOf VO hb hb' hbli hbli' hB₀ hB₀' hB₀ne, fun _ => ?_,
    (finrank_span_shellOf_le VO hb hbli hB₀).trans hB₀len⟩
  dsimp only
  rw [toFinset_map_realize_shellOf VO hb hbli hB₀ hK, sqrt_sqMinF VO hb hbli hB₀ hK]
  exact isShellConfig_shortestShell hK (exists_ne_zero_latticeOf hbli hB₀ hB₀ne)

/-- **Validity of an executed lattice node**, given validity of the executed shell calls: at most
`D = rk(ℤB)` children (the chain has at most `|B|` steps), each a finite call of block `D` and
dimension at most `D`. Any finite solver `S` may have determined which calls were executed. -/
theorem valid_execLatticeNode (HO : HermiteOracle) (VO : VoronoiOracle)
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b')
    (S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n'))
    {TS : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → CallTree}
    (hTS : ∀ (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ),
      ShellCallInv b b' G G' X rho2 X' rho2' →
      (2 ≤ (X.map (realize b)).toFinset.card →
        IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ))) →
      Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D →
      (TS D X rho2 X' rho2').Valid)
    (hTSshape : ∀ (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ),
      ∃ k cs, TS D X rho2 X' rho2' = execFiniteNode b D X rho2 k cs)
    {B : List (Vec n)} {B' : List (Vec n')} (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) :
    (CallTree.lattice (Module.finrank ℝ (latticeSpan (latticeOf b B)))
      ((latticeStepCallsF HO VO S G G' B B').map fun p =>
        TS B.length p.1.1 p.1.2 p.2.1 p.2.2)).Valid := by
  rw [← length_eq_finrank hbli hB]
  refine CallTree.ValidWith.lattice ?_ ?_ ?_
  · rw [List.length_map]
    refine (latticeStepCallsF_isPrefix HO VO S G G' B B').length_le.trans ?_
    rw [List.length_zip]
    exact (min_le_left _ _).trans (length_shellChainF_le HO VO hQ hb hbQ hbli _ hB)
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    obtain ⟨k, cs, he⟩ := hTSshape B.length p.1.1 p.1.2 p.2.1 p.2.2
    exact ⟨_, _, _, k, cs, he, (execShellCall_of_mem_latticeStepCallsF HO VO hQ hQ' hb hb' hbQ
      hbQ' hbli hbli' S hB hB' hp).2.2⟩
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    obtain ⟨h1, h2, h3⟩ := execShellCall_of_mem_latticeStepCallsF HO VO hQ hQ' hb hb' hbQ hbQ'
      hbli hbli' S hB hB' hp
    exact hTS _ _ _ _ _ h1 h2 h3

/-! ### Centered children (Steps 4 and 5) -/

/-- **A centered child satisfies the standing hypotheses and (5)**: for sublists `F ⊆ X`,
`F' ⊆ X'` (duplicate-free, `F` nonempty), the call on `F − o_F`, `F' − o_{F'}` with the squared
radii read off the lists is again a call on configurations (`IsShellConfig.centered`). -/
theorem execChild_spec (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q') {X : List (Vec n)} {rho2 : ℚ}
    {X' : List (Vec n')} {rho2' : ℚ} (h : ShellCallInv b b' G G' X rho2 X' rho2')
    (hconf : 2 ≤ (X.map (realize b)).toFinset.card →
      IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)))
    {F : List (Vec n)} {F' : List (Vec n')} (hFX : ∀ x ∈ F, x ∈ X) (hF'X' : ∀ x ∈ F', x ∈ X')
    (hFnd : F.Nodup) (hF'nd : F'.Nodup) (hne : F ≠ []) :
    ShellCallInv b b' G G' (centeredF G F) (headRho2F G (centeredF G F)) (centeredF G' F')
        (headRho2F G' (centeredF G' F')) ∧
      (2 ≤ ((centeredF G F).map (realize b)).toFinset.card →
        IsShellConfig ((centeredF G F).map (realize b)).toFinset
          (Real.sqrt (headRho2F G (centeredF G F) : ℝ))) := by
  have hFs : ∀ x ∈ F, form G x x = rho2 := fun x hx => h.form_eq x (hFX x hx)
  refine ⟨shellCallInv_centeredF hQ hQ' hb hb' hbQ hbQ' hFnd hF'nd hFs
    (fun x hx => h.form_eq' x (hF'X' x hx)), fun h2 => ?_⟩
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil F hne
  have hρ : Real.sqrt (rho2 : ℝ) ^ 2 = rho2 :=
    sqrt_rho2_sq (rho2_nonneg_of_forall_form_eq hb hFs hx₀)
  have hsub : (F.map (realize b)).toFinset ⊆ (X.map (realize b)).toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    exact List.mem_toFinset.2 (List.mem_map_of_mem (hFX x hx))
  rw [toFinset_map_centeredF hQ hb hbQ, card_centered] at h2
  rw [toFinset_map_centeredF hQ hb hbQ, ← centeredRadius_eq_sqrt_headRho2F hQ hb hbQ hρ hFs hne]
  exact (hconf (h2.trans (Finset.card_le_card hsub))).centered hsub h2

/-- **The parameters of a centered child**, realized: dimension of `F − o_F`, `|F|` points, and
the threshold of `F − o_F` with the centered radius (as in the potential call tree). -/
theorem execFiniteNode_centeredF (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) {rho2 : ℚ} {ρ : ℝ} (hρ : ρ ^ 2 = rho2) {F : List (Vec n)}
    (hFs : ∀ x ∈ F, form G x x = rho2) (hne : F ≠ []) (D k : ℕ)
    (cs : List (EdgeKind × CallTree)) :
    execFiniteNode b D (centeredF G F) (headRho2F G (centeredF G F)) k cs =
      .finite D (Module.finrank ℝ (span ℝ (centered (F.map (realize b)).toFinset : Set E)))
        (F.map (realize b)).toFinset.card
        (threshold (centered (F.map (realize b)).toFinset)
          (centeredRadius (F.map (realize b)).toFinset ρ)) k cs := by
  rw [execFiniteNode, toFinset_map_centeredF hQ hb hbQ, card_centered,
    ← centeredRadius_eq_sqrt_headRho2F hQ hb hbQ hρ hFs hne]

/-! ### Step 3 -/

/-- Membership in a list `a :: (if c then [a'] else [])`. -/
theorem execTree_mem_cons_ite {α : Type*} {a a' p : α} {c : Bool}
    (hp : p ∈ a :: (if c then [a'] else [])) : p = a ∨ p = a' := by
  cases c <;> simp_all

/-- The length of a list `a :: (if c then [a'] else [])`. -/
theorem execTree_length_cons_ite_le {α : Type*} (a a' : α) (c : Bool) :
    (a :: (if c then [a'] else [])).length ≤ 2 := by
  cases c <;> simp

/-- **Validity of an executed Step 3 node**: at most two lattice children (the second call is made
only if the first is nonempty), each of rank `r` with `3r ≤ 2d` (Eq. (18)). -/
theorem valid_execShellNode_cut3 (SO : ShrunkSubspaceOracle) (PF : PointFilter)
    (MO : MembershipOracle) (HO : HermiteOracle) (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli' : LinearIndependent ℝ b')
    {S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n')}
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    {TS : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → CallTree}
    {TL : List (Vec n) → List (Vec n') → CallTree}
    (hTL : ∀ (B : List (Vec n)) (B' : List (Vec n')), LinearIndependent ℚ B.get →
      LinearIndependent ℚ B'.get → (TL B B').Valid)
    (hTLshape : ∀ (B : List (Vec n)) (B' : List (Vec n')),
      ∃ cs, TL B B' = .lattice (Module.finrank ℝ (latticeSpan (latticeOf b B))) cs)
    {D : ℕ} {X : List (Vec n)} {rho2 : ℚ} {X' : List (Vec n')} {rho2' : ℚ}
    (h : ShellCallInv b b' G G' X rho2 X' rho2')
    (hconf : 2 ≤ (X.map (realize b)).toFinset.card →
      IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)))
    (hdim : Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D)
    {W : List (Vec n)} {W' : List (Vec n')}
    (hbr : branchF SO HO D G G' X X' rho2 rho2' = .cut3 W W') :
    (execShellNode b SO PF MO HO S L TS TL G G' D X rho2 X' rho2').Valid := by
  rw [execShellNode_of_cut3 hbr]
  have hne : branchF SO HO D G G' X X' rho2 rho2' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF SO HO D G G' X X' rho2 rho2').IsLeaf := by
    rw [hbr]
    exact id
  have hp := branchTestsPass_of_branchF hne hnl
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ X :=
    List.exists_mem_of_length_pos (by have := hp.one_lt_length; omega)
  have hρ : Real.sqrt (rho2 : ℝ) ^ 2 = rho2 :=
    sqrt_rho2_sq (rho2_nonneg_of_forall_form_eq hb h.form_eq hx₀)
  obtain ⟨-, hr1, hr2⟩ := step3_ranks_of_branchF_eq_cut3 SO HO hQ hb hbQ hbli hb' hbli'
    h.nodup h.nodup' hρ hbr
  have hchild : ∀ (B : List (Vec n)) (B' : List (Vec n')), LinearIndependent ℚ B.get →
      LinearIndependent ℚ B'.get →
      3 * B.length < 2 * Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) →
      (TL B B').Valid ∧ ∃ r cs', TL B B' = .lattice r cs' ∧
        3 * r ≤ 2 * Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) := by
    intro B B' hB hB' hr
    obtain ⟨cs', he⟩ := hTLshape B B'
    exact ⟨hTL B B' hB hB', _, cs', he, by rw [← length_eq_finrank hbli hB]; omega⟩
  obtain ⟨hv1, hs1⟩ := hchild _ _ (linearIndependent_sectionBasis HO G _ W)
    (linearIndependent_sectionBasis HO G' _ W') hr1
  obtain ⟨hv2, hs2⟩ := hchild _ _ (linearIndependent_projBasis HO G _ W)
    (linearIndependent_projBasis HO G' _ W') hr2
  refine valid_execFiniteNode_of hbli h.nodup hconf hdim hp.one_lt_length
    hp.largeShellCutoff_le (fun p hp => ?_) (Or.inl ⟨execTree_length_cons_ite_le _ _ _,
      fun p hp => ?_⟩)
  · rcases execTree_mem_cons_ite hp with rfl | rfl
    · exact hv1
    · exact hv2
  · rcases execTree_mem_cons_ite hp with rfl | rfl
    · exact ⟨rfl, hs1⟩
    · exact ⟨rfl, hs2⟩

end ValidBasic

/-! ### Steps 4 and 5: counting lemmas -/

section Counting

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- A sum of `l.length` natural numbers, each at most `c`, is at most `l.length * c`. -/
theorem execTree_sum_map_le {α : Type*} (l : List α) (g : α → ℕ) (c : ℕ)
    (h : ∀ a ∈ l, g a ≤ c) : (l.map g).sum ≤ l.length * c := by
  have := List.sum_le_length_nsmul (l.map g) c (by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact h a ha)
  rwa [List.length_map, smul_eq_mul] at this

/-- The executed fiber comparisons are pairs of labels. -/
theorem execTree_mem_labelsF_of_mem_step4CallsWithF {F : PointFilter} {H : HermiteOracle}
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')} {X : List (Vec n)}
    {X' : List (Vec n')} {Eb : List (Vec n)} {Eb' : List (Vec n')} {p : Vec n × Vec n'}
    (hp : p ∈ step4CallsWithF F H L G G' X X' Eb Eb') :
    p.1 ∈ labelsF G Eb X ∧ p.2 ∈ labelsF G' Eb' X' := by
  unfold step4CallsWithF at hp
  split_ifs at hp
  · obtain ⟨hpY, -⟩ := List.mem_filter.1 hp
    obtain ⟨y, hy, hpy⟩ := List.mem_flatMap.1 hpY
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hpy
    exact ⟨hy, hy'⟩
  · exact absurd hp List.not_mem_nil

/-- The fiber of a label is nonempty. -/
theorem execTree_fiberF_ne_nil_of_mem_labelsF {Eb X : List (Vec n)} {y : Vec n}
    (hy : y ∈ labelsF G Eb X) : fiberF G Eb X y ≠ [] := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hy)
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true rfl⟩)

/-- The executed level comparisons `(i, z', a)`: `i < k`, `a` is a level of `zᵢ`, and `z'` is an
eligible target pivot. -/
theorem execTree_mem_step5LevelTriplesF {X : List (Vec n)} {X' : List (Vec n')}
    {rho2 rho2' : ℚ} {zs : List (Vec n)} {q : ℕ × Vec n' × ℚ}
    (hq : q ∈ step5LevelTriplesF G G' X X' rho2 rho2' zs) :
    q.1 < zs.length ∧ q.2.2 ∈ levelValuesF G X rho2 (thresholdF G X rho2) (zs.getD q.1 0) ∧
      q.2.1 ∈ eligibleF G' X' rho2' (thresholdF G' X' rho2') := by
  unfold step5LevelTriplesF at hq
  obtain ⟨i, hi, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨z', hz', hq⟩ := List.mem_flatMap.1 hq
  split_ifs at hq
  · obtain ⟨a, ha, ha'⟩ := List.mem_filterMap.1 hq
    split_ifs at ha'
    cases ha'
    exact ⟨List.mem_range.1 hi, ha, hz'⟩
  · exact absurd hq List.not_mem_nil

/-- A pivot has at most `|X|` levels. -/
theorem execTree_length_levelValuesF_le (X : List (Vec n)) (rho2 s : ℚ) (z : Vec n) :
    (levelValuesF G X rho2 s z).length ≤ X.length := by
  unfold levelValuesF
  calc _ ≤ ((neighborsF G X rho2 s z).map (corrF G rho2 z)).length :=
        (List.dedup_sublist _).length_le
    _ = (neighborsF G X rho2 s z).length := List.length_map _
    _ ≤ X.length := List.length_filter_le _ _

/-- **At most `k |X'| |X|` executed level comparisons** (Step 5). -/
theorem execTree_length_step5LevelTriplesF_le (X : List (Vec n)) (X' : List (Vec n'))
    (rho2 rho2' : ℚ) (zs : List (Vec n)) :
    (step5LevelTriplesF G G' X X' rho2 rho2' zs).length ≤ zs.length * (X'.length * X.length) := by
  unfold step5LevelTriplesF
  rw [List.length_flatMap]
  refine (execTree_sum_map_le _ _ (X'.length * X.length) fun i _ => ?_).trans
    (Nat.le_of_eq (by rw [List.length_range]))
  rw [List.length_flatMap]
  refine (execTree_sum_map_le _ _ X.length fun z' _ => ?_).trans
    (Nat.mul_le_mul_right _ (List.length_filter_le _ _))
  split_ifs
  · exact (List.length_filterMap_le _ _).trans (execTree_length_levelValuesF_le _ _ _ _)
  · exact Nat.zero_le _

/-- There are at most `|Z|^k` ordered `k`-tuples of distinct elements of `Z`. -/
theorem execTree_length_injTuplesF_le {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (Z : List α), (injTuplesF k Z).length ≤ Z.length ^ k
  | 0, Z => by simp [injTuplesF]
  | k + 1, Z => by
    rw [injTuplesF, List.length_flatMap, pow_succ']
    refine execTree_sum_map_le _ _ _ fun w _ => ?_
    rw [List.length_map]
    exact (execTree_length_injTuplesF_le k _).trans (Nat.pow_le_pow_left List.length_erase_le k)

/-- **At most `|X'|^k` executed star lattice calls** (Step 5). -/
theorem execTree_length_step5TuplesF_le (F : PointFilter) (O : MembershipOracle)
    (H : HermiteOracle) (S : List (Vec n) → List (Vec n') → Option (CosetF n n')) (X : List (Vec n))
    (X' : List (Vec n')) (rho2 rho2' : ℚ) (zs : List (Vec n)) :
    (step5TuplesF F O H S G G' X X' rho2 rho2' zs).length ≤ X'.length ^ zs.length :=
  (List.length_filter_le _ _).trans ((execTree_length_injTuplesF_le _ _).trans
    (Nat.pow_le_pow_left (List.length_filter_le _ _) _))

end Counting

/-! ### Steps 4 and 5: validity -/

section ValidSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **Eq. (31) on label pairs**: the squared sizes of the fibers of the pairs in `fiberPairs`
sum to at most `|X| |X'|`. -/
theorem execTree_sum_sq_fiberPairs_le (C C' : Submodule ℝ E) (X X' : Finset E) :
    ((fiberPairs C X C' X').map fun q => (fiber C X q.1).card ^ 2).sum ≤ X.card * X'.card := by
  rw [fiberPairs, Finset.sum_map_toList]
  calc ∑ q ∈ (labels C X ×ˢ labels C' X').filter
        (fun p => (fiber C X p.1).card = (fiber C' X' p.2).card), (fiber C X q.1).card ^ 2
      ≤ (∑ y ∈ labels C X, (fiber C X y).card) * ∑ y' ∈ labels C' X', (fiber C' X' y').card :=
        sum_sq_of_eq_le _ _ (fun y => (fiber C X y).card) (fun y' => (fiber C' X' y').card)
    _ = X.card * X'.card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := C.starProjection) (s := X)
            (t := labels C X) fun x hx => Finset.mem_image_of_mem _ hx,
          Finset.card_eq_sum_card_fiberwise (f := C'.starProjection) (s := X')
            (t := labels C' X') fun x hx => Finset.mem_image_of_mem _ hx]
        rfl

/-- **A centered child is valid and has the potential tree's parameters**: for sublists `F ⊆ X`,
`F' ⊆ X'` (duplicate-free, `F` nonempty) whose centered `F − o_F` spans at most `D` dimensions, the
executed call on `(F − o_F, F' − o_{F'})` is valid, and it is a finite node with dimension
`dim ⟨F − o_F⟩`, `|F|` points and threshold `s_h(F − o_F)` for the centered radius. -/
theorem execChild_valid_shape (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q')
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    {TS : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → CallTree}
    (hTS : ∀ (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ),
      ShellCallInv b b' G G' X rho2 X' rho2' →
      (2 ≤ (X.map (realize b)).toFinset.card →
        IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ))) →
      Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D →
      (TS D X rho2 X' rho2').Valid)
    (hTSshape : ∀ (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ),
      ∃ k cs, TS D X rho2 X' rho2' = execFiniteNode b D X rho2 k cs)
    {D : ℕ} {X : List (Vec n)} {rho2 : ℚ} {X' : List (Vec n')} {rho2' : ℚ}
    (h : ShellCallInv b b' G G' X rho2 X' rho2')
    (hconf : 2 ≤ (X.map (realize b)).toFinset.card →
      IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)))
    {F : List (Vec n)} {F' : List (Vec n')} (hFX : ∀ x ∈ F, x ∈ X) (hF'X' : ∀ x ∈ F', x ∈ X')
    (hFnd : F.Nodup) (hF'nd : F'.Nodup) (hne : F ≠ [])
    (hdimF : Module.finrank ℝ (span ℝ (((centeredF G F).map (realize b)).toFinset : Set E)) ≤ D) :
    (TS D (centeredF G F) (headRho2F G (centeredF G F)) (centeredF G' F')
        (headRho2F G' (centeredF G' F'))).Valid ∧
      ∃ k cs, TS D (centeredF G F) (headRho2F G (centeredF G F)) (centeredF G' F')
          (headRho2F G' (centeredF G' F')) =
        .finite D (Module.finrank ℝ (span ℝ (centered (F.map (realize b)).toFinset : Set E)))
          (F.map (realize b)).toFinset.card
          (threshold (centered (F.map (realize b)).toFinset)
            (centeredRadius (F.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)))) k cs := by
  have hFs : ∀ x ∈ F, form G x x = rho2 := fun x hx => h.form_eq x (hFX x hx)
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil F hne
  have hρ : Real.sqrt (rho2 : ℝ) ^ 2 = rho2 :=
    sqrt_rho2_sq (rho2_nonneg_of_forall_form_eq hb hFs hx₀)
  obtain ⟨hinv, hcc⟩ := execChild_spec hQ hQ' hb hb' hbQ hbQ' h hconf hFX hF'X' hFnd hF'nd hne
  refine ⟨hTS _ _ _ _ _ hinv hcc hdimF, ?_⟩
  obtain ⟨k, cs, he⟩ := hTSshape D (centeredF G F) (headRho2F G (centeredF G F)) (centeredF G' F')
    (headRho2F G' (centeredF G' F'))
  exact ⟨k, cs, he.trans (execFiniteNode_centeredF hQ hb hbQ hρ hFs hne D k cs)⟩

/-- **Validity of an executed Step 4 node**: one label lattice of rank `r` with `3r ≤ d`
(Eq. (18)) and the executed fiber comparisons, each a finite call of the same block with smaller
dimension, at least one and at most `A` points, threshold at most `s` in the same window
(Lemma 6), and squared sizes summing to at most `A²` (Eq. (31)): the executed pairs are among the
label pairs with fibers of equal size (`subperm_step4CallsWithF`), whatever the label lattice
call returned. -/
theorem valid_execShellNode_cut4 (SO : ShrunkSubspaceOracle) (PF : PointFilter)
    (MO : MembershipOracle) (HO : HermiteOracle) (hQ : IsRationalForm Q)
    (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b')
    {S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n')}
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    {TS : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → CallTree}
    {TL : List (Vec n) → List (Vec n') → CallTree}
    (hTL : ∀ (B : List (Vec n)) (B' : List (Vec n')), LinearIndependent ℚ B.get →
      LinearIndependent ℚ B'.get → (TL B B').Valid)
    (hTLshape : ∀ (B : List (Vec n)) (B' : List (Vec n')),
      ∃ cs, TL B B' = .lattice (Module.finrank ℝ (latticeSpan (latticeOf b B))) cs)
    (hTS : ∀ (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ),
      ShellCallInv b b' G G' X rho2 X' rho2' →
      (2 ≤ (X.map (realize b)).toFinset.card →
        IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ))) →
      Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D →
      (TS D X rho2 X' rho2').Valid)
    (hTSshape : ∀ (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ),
      ∃ k cs, TS D X rho2 X' rho2' = execFiniteNode b D X rho2 k cs)
    {D : ℕ} {X : List (Vec n)} {rho2 : ℚ} {X' : List (Vec n')} {rho2' : ℚ}
    (h : ShellCallInv b b' G G' X rho2 X' rho2')
    (hconf : 2 ≤ (X.map (realize b)).toFinset.card →
      IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)))
    (hdim : Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D)
    {W : List (Vec n)} {W' : List (Vec n')}
    (hbr : branchF SO HO D G G' X X' rho2 rho2' = .cut4 W W') :
    (execShellNode b SO PF MO HO S L TS TL G G' D X rho2 X' rho2').Valid := by
  rw [execShellNode_of_cut4 hbr,
    show step4CallsF PF HO L G G' X X' W W' = step4CallsWithF PF HO L G G' X X'
      (smallSideF HO G X W) (smallSideF HO G' X' W') from rfl,
    show step4SolverArgsF HO G G' X X' W W' = step4SolverArgsWithF G G' X X'
      (smallSideF HO G X W) (smallSideF HO G' X' W') from rfl]
  have hne : branchF SO HO D G G' X X' rho2 rho2' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF SO HO D G G' X X' rho2 rho2').IsLeaf := by
    rw [hbr]
    exact id
  have hp := branchTestsPass_of_branchF hne hnl
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ X :=
    List.exists_mem_of_length_pos (by have := hp.one_lt_length; omega)
  have hρ : Real.sqrt (rho2 : ℝ) ^ 2 = rho2 :=
    sqrt_rho2_sq (rho2_nonneg_of_forall_form_eq hb h.form_eq hx₀)
  obtain ⟨-, hr, hfib⟩ := step4_ranks_of_branchF_eq_cut4 SO HO hQ hQ' hb hb' hbQ hbQ' hbli hbli'
    h.nodup h.nodup' hρ hbr
  have hcard : (X.map (realize b)).toFinset.card = X.length := card_toFinset_map hbli h.nodup
  have hcard' : (X'.map (realize b')).toFinset.card = X.length := by
    rw [card_toFinset_map hbli' h.nodup', ← hp.length_eq]
  have hX2 : 2 ≤ (X.map (realize b)).toFinset.card := by
    rw [hcard]
    have := hp.one_lt_length
    omega
  have hwin : largeShellCutoff D ≤ window (X.map (realize b)).toFinset.card := by
    rw [hcard]
    exact hp.largeShellCutoff_le
  have hconf' := hconf hX2
  have hπ := realize_projF_eq_starProjection hQ hb hbQ (smallSideF HO G X W)
  -- an executed fiber comparison
  have hpair : ∀ p ∈ step4CallsWithF PF HO L G G' X X' (smallSideF HO G X W)
      (smallSideF HO G' X' W'),
      (TS D (centeredF G (fiberF G (smallSideF HO G X W) X p.1))
          (headRho2F G (centeredF G (fiberF G (smallSideF HO G X W) X p.1)))
          (centeredF G' (fiberF G' (smallSideF HO G' X' W') X' p.2))
          (headRho2F G' (centeredF G' (fiberF G' (smallSideF HO G' X' W') X' p.2)))).Valid ∧
        (∃ k cs, TS D (centeredF G (fiberF G (smallSideF HO G X W) X p.1))
          (headRho2F G (centeredF G (fiberF G (smallSideF HO G X W) X p.1)))
          (centeredF G' (fiberF G' (smallSideF HO G' X' W') X' p.2))
          (headRho2F G' (centeredF G' (fiberF G' (smallSideF HO G' X' W') X' p.2))) =
          .finite D (Module.finrank ℝ (span ℝ (centered (fiber
              (span ℝ (realize b '' {x | x ∈ smallSideF HO G X W}))
              (X.map (realize b)).toFinset (realize b p.1)) : Set E)))
            (fiber (span ℝ (realize b '' {x | x ∈ smallSideF HO G X W}))
              (X.map (realize b)).toFinset (realize b p.1)).card
            (threshold (centered (fiber (span ℝ (realize b '' {x | x ∈ smallSideF HO G X W}))
                (X.map (realize b)).toFinset (realize b p.1)))
              (centeredRadius (fiber (span ℝ (realize b '' {x | x ∈ smallSideF HO G X W}))
                (X.map (realize b)).toFinset (realize b p.1)) (Real.sqrt (rho2 : ℝ)))) k cs) ∧
        Module.finrank ℝ (span ℝ (centered (fiber
              (span ℝ (realize b '' {x | x ∈ smallSideF HO G X W}))
              (X.map (realize b)).toFinset (realize b p.1)) : Set E)) <
          Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ∧
        1 ≤ (fiber (span ℝ (realize b '' {x | x ∈ smallSideF HO G X W}))
              (X.map (realize b)).toFinset (realize b p.1)).card := by
    intro p hp
    have hFne := execTree_fiberF_ne_nil_of_mem_labelsF
      (execTree_mem_labelsF_of_mem_step4CallsWithF hp).1
    have hFr := toFinset_map_fiberF hbli hπ X p.1
    have hlt := hfib p
    rw [show ((step4SolverArgsF HO G G' X X' W W' p).1.map (realize b)).toFinset =
      centered (fiber (span ℝ (realize b '' {x | x ∈ smallSideF HO G X W}))
        (X.map (realize b)).toFinset (realize b p.1)) from
      (toFinset_map_step4SolverArgsWithF hQ hQ' hb hb' hbQ hbQ' hbli hbli' X X'
        (smallSideF HO G X W) (smallSideF HO G' X' W') p).1] at hlt
    obtain ⟨hv, k, cs, he⟩ := execChild_valid_shape hQ hQ' hb hb' hbQ hbQ' hTS hTSshape (D := D) h
      hconf (F := fiberF G (smallSideF HO G X W) X p.1)
      (F' := fiberF G' (smallSideF HO G' X' W') X' p.2)
      (fun x hx => (List.mem_filter.1 hx).1) (fun x hx => (List.mem_filter.1 hx).1)
      (h.nodup.filter _) (h.nodup'.filter _) hFne (by
        rw [toFinset_map_centeredF hQ hb hbQ, hFr]
        exact hlt.le.trans hdim)
    rw [hFr] at he
    refine ⟨hv, ⟨k, cs, he⟩, hlt, ?_⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hFne
    rw [← hFr]
    exact Finset.card_pos.2 ⟨realize b x, List.mem_toFinset.2 (List.mem_map_of_mem hx)⟩
  -- the label lattice child
  obtain ⟨csl, hel⟩ := hTLshape (step4LatticeArgsF HO G G' X X' W W').1
    (step4LatticeArgsF HO G G' X X' W W').2
  have hrl : Module.finrank ℝ (latticeSpan (latticeOf b (step4LatticeArgsF HO G G' X X' W W').1)) =
      (step4LatticeArgsF HO G G' X X' W W').1.length :=
    (length_eq_finrank hbli (linearIndependent_spanBasis HO _)).symm
  -- the fiber children are fibers
  have hkind : ∀ p ∈ (step4CallsWithF PF HO L G G' X X' (smallSideF HO G X W)
      (smallSideF HO G' X' W')).map (fun p => (EdgeKind.fiber,
        TS D (step4SolverArgsWithF G G' X X' (smallSideF HO G X W) (smallSideF HO G' X' W') p).1
          (headRho2F G (step4SolverArgsWithF G G' X X' (smallSideF HO G X W)
            (smallSideF HO G' X' W') p).1)
          (step4SolverArgsWithF G G' X X' (smallSideF HO G X W) (smallSideF HO G' X' W') p).2
          (headRho2F G' (step4SolverArgsWithF G G' X X' (smallSideF HO G X W)
            (smallSideF HO G' X' W') p).2))), p.1 = .fiber := by
    intro p hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    rfl
  refine valid_execFiniteNode_of hbli h.nodup hconf hdim hp.one_lt_length hp.largeShellCutoff_le
    (fun p hp => ?_) (Or.inr (Or.inl ⟨fun p hp => ?_, ?_, fun p hp hpk => ?_,
      fun p hp hpk => ?_, ?_⟩))
  · -- children are valid
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hTL _ _ (linearIndependent_spanBasis HO _) (linearIndependent_spanBasis HO _)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (hpair q hq).1
  · -- edge kinds
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inl rfl
    · exact Or.inr (hkind p hp)
  · -- one label lattice
    rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2 fun p hp => by
      simp [hkind p hp]]
    simp
  · -- the label lattice has rank at most `d/3`
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, csl, hel, by rw [hrl]; exact hr⟩
    · rw [hkind p hp] at hpk
      exact absurd hpk (by simp)
  · -- the fibers
    rcases List.mem_cons.1 hp with rfl | hp
    · exact absurd hpk (by simp)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨-, ⟨k, cs, he⟩, hlt, h1⟩ := hpair q hq
      refine ⟨_, _, _, k, cs, he, hlt, h1, Finset.card_le_card (fiber_subset _ _ _),
        fun hwq h2 => ?_⟩
      have hq' : shellQuota (centered (fiber (span ℝ (realize b '' {x | x ∈ smallSideF HO G X W}))
          (X.map (realize b)).toFinset (realize b q.1))) =
          shellQuota (X.map (realize b)).toFinset := by
        unfold shellQuota
        rw [card_centered, hwq]
      rw [threshold, hq']
      exact quantile_centered_le hconf' hX2 hwin (fiber_subset _ _ _) h2 hwq
  · -- the squared fiber sizes sum to at most `A²`
    rw [List.filter_cons_of_neg (by simp), List.filter_eq_self.2 fun p hp => by
      simp [hkind p hp], List.map_map]
    have hpc : ∀ q ∈ step4CallsWithF PF HO L G G' X X' (smallSideF HO G X W)
        (smallSideF HO G' X' W'),
        (TS D (centeredF G (fiberF G (smallSideF HO G X W) X q.1))
          (headRho2F G (centeredF G (fiberF G (smallSideF HO G X W) X q.1)))
          (centeredF G' (fiberF G' (smallSideF HO G' X' W') X' q.2))
          (headRho2F G' (centeredF G' (fiberF G' (smallSideF HO G' X' W') X' q.2)))).pointCount
            ^ 2 =
        (fiber (span ℝ (realize b '' {x | x ∈ smallSideF HO G X W}))
          (X.map (realize b)).toFinset (realize b q.1)).card ^ 2 := by
      intro q hq
      obtain ⟨-, ⟨k, cs, he⟩, -, -⟩ := hpair q hq
      rw [he]
      rfl
    refine (le_of_eq (congrArg List.sum (List.map_congr_left hpc))).trans ?_
    obtain ⟨l, hperm, hsub⟩ := subperm_step4CallsWithF PF HO L hQ hQ' hb hb' hbQ hbQ' hbli hbli'
      h.nodup h.nodup' (smallSideF HO G X W) (smallSideF HO G' X' W')
    have e : ((step4CallsWithF PF HO L G G' X X' (smallSideF HO G X W)
        (smallSideF HO G' X' W')).map fun q =>
          (fiber (span ℝ (realize b '' {x | x ∈ smallSideF HO G X W}))
            (X.map (realize b)).toFinset (realize b q.1)).card ^ 2) =
        (((step4CallsWithF PF HO L G G' X X' (smallSideF HO G X W)
          (smallSideF HO G' X' W')).map fun p => (realize b p.1, realize b' p.2)).map
            fun r : E × E => (fiber (span ℝ (realize b '' {x | x ∈ smallSideF HO G X W}))
              (X.map (realize b)).toFinset r.1).card ^ 2) := by
      rw [List.map_map]
      rfl
    rw [e, ← (hperm.map fun r : E × E =>
      (fiber (span ℝ (realize b '' {x | x ∈ smallSideF HO G X W}))
        (X.map (realize b)).toFinset r.1).card ^ 2).sum_eq]
    refine ((hsub.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans ?_
    refine (execTree_sum_sq_fiberPairs_le _ _ _ _).trans ?_
    rw [hcard', hcard, sq]

end ValidSteps

/-! ### Step 5 -/

/-- The children `l₁ ++ l₂` with all edges of `l₁` of kind `e` and none of `l₂`: `l₁.length`
edges of kind `e`. -/
theorem execTree_length_filter_append {l₁ l₂ : List (EdgeKind × CallTree)} {e : EdgeKind}
    (h₁ : ∀ p ∈ l₁, p.1 = e) (h₂ : ∀ p ∈ l₂, p.1 ≠ e) :
    ((l₁ ++ l₂).filter fun p => p.1 = e).length = l₁.length := by
  have e₁ : l₁.filter (fun p => decide (p.1 = e)) = l₁ :=
    List.filter_eq_self.2 fun p hp => by simp [h₁ p hp]
  have e₂ : l₂.filter (fun p => decide (p.1 = e)) = [] :=
    List.filter_eq_nil_iff.2 fun p hp => by simp [h₂ p hp]
  rw [List.filter_append, e₁, e₂, List.append_nil]

/-- The children `l₁ ++ l₂` with no edge of `l₁` of kind `e` and all of `l₂`: `l₂.length`
edges of kind `e`. -/
theorem execTree_length_filter_append' {l₁ l₂ : List (EdgeKind × CallTree)} {e : EdgeKind}
    (h₁ : ∀ p ∈ l₁, p.1 ≠ e) (h₂ : ∀ p ∈ l₂, p.1 = e) :
    ((l₁ ++ l₂).filter fun p => p.1 = e).length = l₂.length := by
  have e₁ : l₁.filter (fun p => decide (p.1 = e)) = [] :=
    List.filter_eq_nil_iff.2 fun p hp => by simp [h₁ p hp]
  have e₂ : l₂.filter (fun p => decide (p.1 = e)) = l₂ :=
    List.filter_eq_self.2 fun p hp => by simp [h₂ p hp]
  rw [List.filter_append, e₁, e₂, List.nil_append]

section ValidStars

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Validity of an executed Step 5 node** with the executed greedy pivots `z = greedyPivotsF`
(first maximizers in input order), `k = |z|`: `1 ≤ k ≤ A` and `k log₂ A ≤ 16 d`
(`mul_log_le_greedyPivotsF`, Eq. (34)); the executed level comparisons are finite calls of the
same block with smaller dimension, at most `A` points, and reciprocal threshold increased by one
in the same window (Eq. (9)), at most `kA²` of them; and at most `A^k` executed star lattice
calls, of rank `r` with `2r ≤ d` (Eq. (18)). -/
theorem valid_execShellNode_stars (SO : ShrunkSubspaceOracle) (PF : PointFilter)
    (MO : MembershipOracle) (HO : HermiteOracle) (hQ : IsRationalForm Q)
    (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b')
    {S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n')}
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    {TS : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → CallTree}
    {TL : List (Vec n) → List (Vec n') → CallTree}
    (hTL : ∀ (B : List (Vec n)) (B' : List (Vec n')), LinearIndependent ℚ B.get →
      LinearIndependent ℚ B'.get → (TL B B').Valid)
    (hTLshape : ∀ (B : List (Vec n)) (B' : List (Vec n')),
      ∃ cs, TL B B' = .lattice (Module.finrank ℝ (latticeSpan (latticeOf b B))) cs)
    (hTS : ∀ (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ),
      ShellCallInv b b' G G' X rho2 X' rho2' →
      (2 ≤ (X.map (realize b)).toFinset.card →
        IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ))) →
      Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D →
      (TS D X rho2 X' rho2').Valid)
    (hTSshape : ∀ (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ),
      ∃ k cs, TS D X rho2 X' rho2' = execFiniteNode b D X rho2 k cs)
    {D : ℕ} {X : List (Vec n)} {rho2 : ℚ} {X' : List (Vec n')} {rho2' : ℚ}
    (h : ShellCallInv b b' G G' X rho2 X' rho2')
    (hconf : 2 ≤ (X.map (realize b)).toFinset.card →
      IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)))
    (hdim : Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D)
    (hbr : branchF SO HO D G G' X X' rho2 rho2' = .stars) :
    (execShellNode b SO PF MO HO S L TS TL G G' D X rho2 X' rho2').Valid := by
  rw [execShellNode_of_stars hbr]
  have hne : branchF SO HO D G G' X X' rho2 rho2' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF SO HO D G G' X X' rho2 rho2').IsLeaf := by
    rw [hbr]
    exact id
  have hp := branchTestsPass_of_branchF hne hnl
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ X :=
    List.exists_mem_of_length_pos (by have := hp.one_lt_length; omega)
  have hρ : Real.sqrt (rho2 : ℝ) ^ 2 = rho2 :=
    sqrt_rho2_sq (rho2_nonneg_of_forall_form_eq hb h.form_eq hx₀)
  have hρ' : Real.sqrt (rho2 : ℝ) ^ 2 = rho2' := by rw [hρ, hp.rho2_eq]
  obtain ⟨hd1, hr, hlev⟩ := step5_ranks_of_branchF_eq_stars SO HO hQ hQ' hb hb' hbQ hbQ' hbli
    hbli' h.nodup h.nodup' hρ h.form_eq hbr
  have hcard : (X.map (realize b)).toFinset.card = X.length := card_toFinset_map hbli h.nodup
  have hX2 : 2 ≤ (X.map (realize b)).toFinset.card := by
    rw [hcard]
    have := hp.one_lt_length
    omega
  have hwin : largeShellCutoff D ≤ window (X.map (realize b)).toFinset.card := by
    rw [hcard]
    exact hp.largeShellCutoff_le
  have hconf' := hconf hX2
  obtain ⟨-, hcut⟩ := (branchF_eq_stars_iff hb hbli hbli' h.nodup h.nodup' hρ hne).1 hbr
  have h0 : dichotomyMax (ratStar (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ))) = 0 :=
    le_antisymm (not_lt.1 hcut) (dichotomyMax_nonneg _)
  have hZ : (eligible (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ))).Nonempty :=
    eligible_nonempty hX2 hwin
  have := hZ.coe_sort
  have hJ := locallyFinite_closure_toFinset_map_realize hb X
  have hR : 0 < totalRank (ratStar (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ))) := by
    obtain ⟨z₁⟩ := ‹Nonempty (eligible (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)))›
    unfold totalRank
    exact lt_of_lt_of_le (execTree_one_le_finrank_ratStar hconf' hJ z₁)
      (Finset.single_le_sum (f := fun z => Module.finrank ℚ
        (ratStar (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)) z))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ z₁))
  have hzsZ := greedyPivotsF_spec G X rho2
  have hzsX : ∀ z ∈ greedyPivotsF G X rho2, z ∈ X := fun z hz =>
    (mem_eligibleF.1 (hzsZ.2 z hz)).1
  -- `1 ≤ k ≤ A` and `k log₂ A ≤ 16 d`
  have hk1 : 1 ≤ (greedyPivotsF G X rho2).length := by
    have hstop := le_two_mul_rankF_greedyPivotsF hb hbli h.nodup hρ h0 hR
    rw [rankF_eq_finrank_span hbli X] at hstop
    by_contra hk0
    have hnil : greedyPivotsF G X rho2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hstop
    have h00 : rankF (starsOfF G X rho2 (thresholdF G X rho2) ([] : List (Vec n))) = 0 := by
      rw [rankF_eq_finrank_rat]
      have e : {x | x ∈ starsOfF G X rho2 (thresholdF G X rho2) ([] : List (Vec n))} =
          (∅ : Set (Vec n)) :=
        Set.eq_empty_of_forall_notMem fun x hx => by simp [starsOfF] at hx
      rw [e, span_empty, finrank_bot]
    omega
  have hkA : (greedyPivotsF G X rho2).length ≤ (X.map (realize b)).toFinset.card := by
    rw [hcard]
    exact (hzsZ.1.subperm hzsX).length_le
  have hklog := mul_log_le_greedyPivotsF (G := G) hb hbli h.nodup hρ hconf' hX2 hwin h0
  -- an executed level comparison
  have hlevel : ∀ q ∈ step5LevelTriplesF G G' X X' rho2 rho2' (greedyPivotsF G X rho2),
      (TS D (centeredF G (levelF G X rho2 q.2.2 ((greedyPivotsF G X rho2).getD q.1 0)))
          (headRho2F G (centeredF G (levelF G X rho2 q.2.2 ((greedyPivotsF G X rho2).getD q.1 0))))
          (centeredF G' (levelF G' X' rho2' q.2.2 q.2.1))
          (headRho2F G' (centeredF G' (levelF G' X' rho2' q.2.2 q.2.1)))).Valid ∧
        (∃ k cs, TS D (centeredF G (levelF G X rho2 q.2.2 ((greedyPivotsF G X rho2).getD q.1 0)))
          (headRho2F G (centeredF G (levelF G X rho2 q.2.2 ((greedyPivotsF G X rho2).getD q.1 0))))
          (centeredF G' (levelF G' X' rho2' q.2.2 q.2.1))
          (headRho2F G' (centeredF G' (levelF G' X' rho2' q.2.2 q.2.1))) =
          .finite D (Module.finrank ℝ (span ℝ (centered (level (X.map (realize b)).toFinset
              (Real.sqrt (rho2 : ℝ)) q.2.2
              (realize b ((greedyPivotsF G X rho2).getD q.1 0))) : Set E)))
            (level (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)) q.2.2
              (realize b ((greedyPivotsF G X rho2).getD q.1 0))).card
            (threshold (centered (level (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)) q.2.2
                (realize b ((greedyPivotsF G X rho2).getD q.1 0))))
              (centeredRadius (level (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)) q.2.2
                (realize b ((greedyPivotsF G X rho2).getD q.1 0))) (Real.sqrt (rho2 : ℝ)))) k cs) ∧
        Module.finrank ℝ (span ℝ (centered (level (X.map (realize b)).toFinset
            (Real.sqrt (rho2 : ℝ)) q.2.2
            (realize b ((greedyPivotsF G X rho2).getD q.1 0))) : Set E)) <
          Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ∧
        realize b ((greedyPivotsF G X rho2).getD q.1 0) ∈ (X.map (realize b)).toFinset ∧
        threshold (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)) ≤ (q.2.2 : ℝ) := by
    intro q hq
    obtain ⟨hq1, hqa, -⟩ := execTree_mem_step5LevelTriplesF hq
    have hzmem : (greedyPivotsF G X rho2).getD q.1 0 ∈ greedyPivotsF G X rho2 := by
      rw [List.getD_eq_getElem _ _ hq1]
      exact List.getElem_mem hq1
    have hzX := hzsX _ hzmem
    obtain ⟨hsa, hLne⟩ := mem_levelValuesF.1 hqa
    have hLr := toFinset_map_levelF hb hbli hρ X q.2.2 ((greedyPivotsF G X rho2).getD q.1 0)
    have hlt := hlev q hq
    rw [(toFinset_map_step5SolverArgsF hQ hQ' hb hb' hbQ hbQ' hbli hbli' hρ hρ' _ q).1] at hlt
    obtain ⟨hv, k, cs, he⟩ := execChild_valid_shape hQ hQ' hb hb' hbQ hbQ' hTS hTSshape (D := D) h
      hconf (F := levelF G X rho2 q.2.2 ((greedyPivotsF G X rho2).getD q.1 0))
      (F' := levelF G' X' rho2' q.2.2 q.2.1) (fun x hx => (mem_levelF.1 hx).1)
      (fun x hx => (mem_levelF.1 hx).1) (nodup_levelF h.nodup _ _) (nodup_levelF h.nodup' _ _)
      hLne (by
        rw [toFinset_map_centeredF hQ hb hbQ, hLr]
        exact hlt.le.trans hdim)
    rw [hLr] at he
    refine ⟨hv, ⟨k, cs, he⟩, hlt, List.mem_toFinset.2 (List.mem_map_of_mem hzX), ?_⟩
    rw [← realize_thresholdF hb hbli hρ h.nodup]
    exact_mod_cast hsa
  -- an executed star lattice call
  have hstar : ∀ ws : List (Vec n'),
      (TL (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).1
          (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).2).Valid ∧
        ∃ r cs', TL (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).1
            (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).2 =
          .lattice r cs' ∧
          2 * r ≤ Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) := by
    intro ws
    have hli : LinearIndependent ℚ
        (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).1.get :=
      linearIndependent_projBasis HO G _ _
    have hli' : LinearIndependent ℚ
        (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).2.get :=
      linearIndependent_projBasis HO G' _ _
    obtain ⟨cs', he⟩ := hTLshape
      (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).1
      (step5LatticeArgsF HO G G' X X' rho2 rho2' (greedyPivotsF G X rho2) ws).2
    refine ⟨hTL _ _ hli hli', _, cs', he, ?_⟩
    rw [← length_eq_finrank hbli hli]
    exact hr ws
  refine valid_execFiniteNode_of hbli h.nodup hconf hdim hp.one_lt_length hp.largeShellCutoff_le
    (fun p hp => ?_) (Or.inr (Or.inr ⟨hk1, hkA, hklog, fun p hp => ?_, fun p hp hpk => ?_, ?_,
      ?_, fun p hp hpk => ?_⟩))
  · -- children are valid
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (hlevel q hq).1
    · obtain ⟨ws, -, rfl⟩ := List.mem_map.1 hp
      exact (hstar ws).1
  · -- edge kinds
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
      exact Or.inl rfl
    · obtain ⟨ws, -, rfl⟩ := List.mem_map.1 hp
      exact Or.inr rfl
  · -- level children (Eq. (9))
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨-, ⟨k, cs, he⟩, hlt, hzX, hsa⟩ := hlevel q hq
      refine ⟨_, _, _, k, cs, he, hlt, Finset.card_le_card (level_subset _ _ _ _),
        fun hwq h2 => ?_⟩
      have hq' : shellQuota (centered (level (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ))
          q.2.2 (realize b ((greedyPivotsF G X rho2).getD q.1 0)))) =
          shellQuota (X.map (realize b)).toFinset := by
        unfold shellQuota
        rw [card_centered, hwq]
      have hcfg := hconf'.centered (level_subset _ _ _ _) h2
      have hpos := threshold_pos hcfg (by rw [card_centered]; exact h2) (hlt.le.trans hdim)
        (by rw [card_centered, hwq]; exact hwin)
      have hs' : threshold (centered (level (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ))
            q.2.2 (realize b ((greedyPivotsF G X rho2).getD q.1 0))))
          (centeredRadius (level (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)) q.2.2
            (realize b ((greedyPivotsF G X rho2).getD q.1 0))) (Real.sqrt (rho2 : ℝ))) =
          quantile (centered (level (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)) q.2.2
              (realize b ((greedyPivotsF G X rho2).getD q.1 0))))
            (corr (centeredRadius (level (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)) q.2.2
              (realize b ((greedyPivotsF G X rho2).getD q.1 0))) (Real.sqrt (rho2 : ℝ))))
            (shellQuota (X.map (realize b)).toFinset) := by
        rw [threshold, hq']
      rw [hs'] at hpos ⊢
      have key := one_le_inv_quantile_centered_level_sub hconf' hX2 hwin hzX hsa h2 hwq hdim hpos
      linarith
    · obtain ⟨ws, -, rfl⟩ := List.mem_map.1 hp
      exact absurd hpk (by simp)
  · -- at most `k A²` level children
    refine (le_of_eq (execTree_length_filter_append (fun p hp => ?_) (fun p hp => ?_))).trans ?_
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
      rfl
    · obtain ⟨ws, -, rfl⟩ := List.mem_map.1 hp
      simp
    · rw [List.length_map]
      refine (execTree_length_step5LevelTriplesF_le X X' rho2 rho2' _).trans (le_of_eq ?_)
      rw [hcard, sq, ← hp.length_eq]
  · -- at most `A^k` star lattices
    refine (le_of_eq (execTree_length_filter_append' (fun p hp => ?_) (fun p hp => ?_))).trans ?_
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
      simp
    · obtain ⟨ws, -, rfl⟩ := List.mem_map.1 hp
      rfl
    · rw [List.length_map]
      refine (execTree_length_step5TuplesF_le PF MO HO _ X X' rho2 rho2' _).trans (le_of_eq ?_)
      rw [hcard, hp.length_eq]
  · -- star lattices have rank at most `d/2` (Eq. (18))
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
      exact absurd hpk (by simp)
    · obtain ⟨ws, -, rfl⟩ := List.mem_map.1 hp
      exact (hstar ws).2

/-- **Validity of one executed finite node**, given the validity and shapes of the executed
recursive calls, in every branch of `branchF`: leaves after a rejection and in the base cases,
Step 3, Step 4 and Step 5. -/
theorem valid_execShellNode (SO : ShrunkSubspaceOracle) (PF : PointFilter)
    (MO : MembershipOracle) (HO : HermiteOracle) (hQ : IsRationalForm Q)
    (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b')
    {S : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → Option (CosetF n n')}
    {L : List (Vec n) → List (Vec n') → Option (CosetF n n')}
    {TS : ℕ → List (Vec n) → ℚ → List (Vec n') → ℚ → CallTree}
    {TL : List (Vec n) → List (Vec n') → CallTree}
    (hTL : ∀ (B : List (Vec n)) (B' : List (Vec n')), LinearIndependent ℚ B.get →
      LinearIndependent ℚ B'.get → (TL B B').Valid)
    (hTLshape : ∀ (B : List (Vec n)) (B' : List (Vec n')),
      ∃ cs, TL B B' = .lattice (Module.finrank ℝ (latticeSpan (latticeOf b B))) cs)
    (hTS : ∀ (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ),
      ShellCallInv b b' G G' X rho2 X' rho2' →
      (2 ≤ (X.map (realize b)).toFinset.card →
        IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ))) →
      Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D →
      (TS D X rho2 X' rho2').Valid)
    (hTSshape : ∀ (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ),
      ∃ k cs, TS D X rho2 X' rho2' = execFiniteNode b D X rho2 k cs)
    {D : ℕ} {X : List (Vec n)} {rho2 : ℚ} {X' : List (Vec n')} {rho2' : ℚ}
    (h : ShellCallInv b b' G G' X rho2 X' rho2')
    (hconf : 2 ≤ (X.map (realize b)).toFinset.card →
      IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ)))
    (hdim : Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D) :
    (execShellNode b SO PF MO HO S L TS TL G G' D X rho2 X' rho2').Valid := by
  rcases hbr : branchF SO HO D G G' X X' rho2 rho2' with _ | _ | _ | ⟨W, W'⟩ | ⟨W, W'⟩ | _
  · rw [execShellNode_of_reject hbr]
    exact valid_execFiniteNode_nil 0 hconf hdim
  · rw [execShellNode_of_trivial hbr]
    exact valid_execFiniteNode_nil 0 hconf hdim
  · rw [execShellNode_of_gramGraph hbr]
    exact valid_execFiniteNode_nil 0 hconf hdim
  · exact valid_execShellNode_cut3 SO PF MO HO hQ hb hbQ hbli hb' hbli' hTL hTLshape h hconf
      hdim hbr
  · exact valid_execShellNode_cut4 SO PF MO HO hQ hQ' hb hb' hbQ hbQ' hbli hbli' hTL hTLshape
      hTS hTSshape h hconf hdim hbr
  · exact valid_execShellNode_stars SO PF MO HO hQ hQ' hb hb' hbQ hbQ' hbli hbli' hTL hTLshape
      hTS hTSshape h hconf hdim hbr

end ValidStars

/-! ### Validity of the executed call tree and the node bound -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] [DecidableEq E] {Q Q' : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The executed call tree is valid** (the invariants of Lemma 19 at every executed node), by
induction on the fuel, for every amount of fuel. For independent families `b`, `b'` with Gram
matrices `G`, `G'` in rational forms `Q`, `Q'`:

* **lattice calls**: for independent bases `B`, `B'`, the tree of `latticeF … fuel B B'` is
  `CallTree.Valid`;
* **finite calls**: under the standing hypotheses `ShellCallInv`, the configuration property (5)
  of the realized source list (`IsShellConfig`, when it has at least two points) and
  `d = dim ⟨X⟩ ≤ D`, the tree of `shellF … fuel D X rho2 X' rho2'` is `CallTree.Valid`.

The configuration property is not part of `ShellCallInv` (which suffices for Proposition 2) but
is needed for `A ≤ 3^d` (Lemma 2's packing bound; it cannot be dropped,
`exists_shellCallInv_not_valid_execShellTree`). Every executed finite call satisfies it (shortest
shells and their centered fibers and levels, `execShellCall_of_mem_latticeStepCallsF`,
`execChild_spec`). -/
theorem valid_execTree (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') (fuel : ℕ) :
    (∀ (B : List (Vec n)) (B' : List (Vec n')), LinearIndependent ℚ B.get →
      LinearIndependent ℚ B'.get →
      (execLatticeTree b PF BS MO HO VO GO SO G G' fuel B B').Valid) ∧
    (∀ (D : ℕ) (X : List (Vec n)) (rho2 : ℚ) (X' : List (Vec n')) (rho2' : ℚ),
      ShellCallInv b b' G G' X rho2 X' rho2' →
      (2 ≤ (X.map (realize b)).toFinset.card →
        IsShellConfig (X.map (realize b)).toFinset (Real.sqrt (rho2 : ℝ))) →
      Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset : Set E)) ≤ D →
      (execShellTree b PF BS MO HO VO GO SO G G' fuel D X rho2 X' rho2').Valid) := by
  induction fuel with
  | zero =>
    refine ⟨fun B B' _ _ => ?_, fun D X rho2 X' rho2' _ hconf hdim => ?_⟩
    · rw [execLatticeTree_zero]
      exact CallTree.ValidWith.lattice (by simp) (by simp) (by simp)
    · rw [execShellTree_zero]
      exact valid_execFiniteNode_nil 0 hconf hdim
  | succ f ih =>
    obtain ⟨ihL, ihF⟩ := ih
    refine ⟨fun B B' hB hB' => ?_, fun D X rho2 X' rho2' h hconf hdim => ?_⟩
    · rw [execLatticeTree_succ]
      exact valid_execLatticeNode HO VO hQ hQ' hb hb' hbQ hbQ' hbli hbli' _ ihF
        (execShellTree_shape b PF BS MO HO VO GO SO G G' f) hB hB'
    · rw [execShellTree_succ]
      exact valid_execShellNode SO PF MO HO hQ hQ' hb hb' hbQ hbQ' hbli hbli' ihL
        (execLatticeTree_shape b PF BS MO HO VO GO SO G G' f) ihF
        (execShellTree_shape b PF BS MO HO VO GO SO G G' f) h hconf hdim

/-- **The executed call tree of a lattice call is valid**: for independent bases `B`, `B'`
(and every amount of fuel), the tree of `latticeF … fuel B B'` is `CallTree.Valid`. -/
theorem valid_execLatticeTree (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') (fuel : ℕ)
    {B : List (Vec n)} {B' : List (Vec n')} (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) :
    (execLatticeTree b PF BS MO HO VO GO SO G G' fuel B B').Valid :=
  (valid_execTree PF BS MO HO VO GO SO hQ hQ' hb hb' hbQ hbQ' hbli hbli' fuel).1 B B' hB hB'

/-- **Theorem 3, counting for the executed recursion.** For independent bases `B`, `B'` (with
`b`, `b'` as in `valid_execTree`), the executed call tree of `latticeF … fuel B B'` has at most
`2^{2^199 |B|}` nodes, for every amount of fuel (`CallTree.nodes_le`). -/
theorem nodes_execLatticeTree_le (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    (hQ : IsRationalForm Q) (hQ' : IsRationalForm Q') (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbQ' : ∀ i, b' i ∈ Q')
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') (fuel : ℕ)
    {B : List (Vec n)} {B' : List (Vec n')} (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) :
    ((execLatticeTree b PF BS MO HO VO GO SO G G' fuel B B').nodes : ℝ) ≤
      2 ^ (2 ^ 199 * B.length) := by
  have hv := valid_execLatticeTree PF BS MO HO VO GO SO hQ hQ' hb hb' hbQ hbQ' hbli hbli' fuel
    hB hB'
  obtain ⟨cs, he⟩ := execLatticeTree_shape b PF BS MO HO VO GO SO G G' fuel B B'
  rw [he, ← length_eq_finrank hbli hB] at hv ⊢
  exact CallTree.nodes_le hv

end Main

/-! ### The top-level call of `lipF` -/

section Top

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  [DecidableEq (EuclideanSpace ℝ (Fin (n + n')))]

/-- **The executed tree of `lipF`'s top-level call** (sanity check). `lipF` converts the lattice
call `latticeF … (fuelBound n)` on the input bases, which is `latticeStepF` with the finite solver
`shellF … (6n + 1)`; the root of its executed tree (realized by the source vectors `srcVec G n'`)
is a lattice node of rank `n` whose children are the trees of exactly the shell calls
`latticeStepCallsF` executed by that step, in order. -/
theorem execLatticeTree_lipF (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    (hG : G.PosDef) :
    lipF PF BS MO HO VO GO SO G G' =
        toAnswerF (latticeStepF PF HO VO (shellF PF BS MO HO VO GO SO G G' (6 * n + 1)) G G'
          (inputBasisF n) (inputBasisF n')) ∧
      execLatticeTree (srcVec G n') PF BS MO HO VO GO SO G G' (fuelBound n) (inputBasisF n)
          (inputBasisF n') =
        .lattice n ((latticeStepCallsF HO VO (shellF PF BS MO HO VO GO SO G G' (6 * n + 1)) G G'
            (inputBasisF n) (inputBasisF n')).map fun p =>
          execShellTree (srcVec G n') PF BS MO HO VO GO SO G G' (6 * n + 1) n p.1.1 p.1.2 p.2.1
            p.2.2) := by
  refine ⟨rfl, ?_⟩
  rw [show fuelBound n = 6 * n + 1 + 1 from rfl, execLatticeTree_succ,
    ← length_eq_finrank (linearIndependent_srcVec hG) (linearIndependent_inputBasisF n),
    length_inputBasisF]

/-- **Theorem 3, counting, for Algorithm 1.1 at Level F.** For positive definite rational Gram
matrices `G` (of rank `n`) and `G'`, the executed call tree of `lipF`'s top-level call
`latticeF … (fuelBound n) (inputBasisF n) (inputBasisF n')` has at most `2^{2^199 n}` nodes. -/
theorem nodes_execLatticeTree_lipF_le (PF : PointFilter) (BS : BalancedSplit)
    (MO : MembershipOracle) (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle)
    (SO : ShrunkSubspaceOracle) (hG : G.PosDef) (hG' : G'.PosDef) :
    ((execLatticeTree (srcVec G n') PF BS MO HO VO GO SO G G' (fuelBound n) (inputBasisF n)
        (inputBasisF n')).nodes : ℝ) ≤ 2 ^ (2 ^ 199 * n) := by
  have h := nodes_execLatticeTree_le (b' := tgtVec n G') PF BS MO HO VO GO SO
    (isRationalForm_pairForm hG hG') (isRationalForm_pairForm hG hG') (inner_srcVec hG)
    (inner_tgtVec hG') (fun i => srcVec_mem_pairForm i) (fun j => tgtVec_mem_pairForm j)
    (linearIndependent_srcVec hG) (linearIndependent_tgtVec hG') (fuelBound n)
    (linearIndependent_inputBasisF n) (linearIndependent_inputBasisF n')
  rwa [length_inputBasisF] at h

/-- **The executed call tree of `lipF` is valid** (the hypothesis of `CallTree.nodes_le`). -/
theorem valid_execLatticeTree_lipF (PF : PointFilter) (BS : BalancedSplit)
    (MO : MembershipOracle) (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle)
    (SO : ShrunkSubspaceOracle) (hG : G.PosDef) (hG' : G'.PosDef) :
    (execLatticeTree (srcVec G n') PF BS MO HO VO GO SO G G' (fuelBound n) (inputBasisF n)
        (inputBasisF n')).Valid :=
  valid_execLatticeTree (b' := tgtVec n G') PF BS MO HO VO GO SO
    (isRationalForm_pairForm hG hG') (isRationalForm_pairForm hG hG') (inner_srcVec hG)
    (inner_tgtVec hG') (fun i => srcVec_mem_pairForm i) (fun j => tgtVec_mem_pairForm j)
    (linearIndependent_srcVec hG) (linearIndependent_tgtVec hG') (fuelBound n)
    (linearIndependent_inputBasisF n) (linearIndependent_inputBasisF n')

end Top

/-! ### The configuration hypothesis of finite calls is necessary -/

section Necessity

/-- **The configuration property (5) cannot be dropped from the finite-call statement of
`valid_execTree`.** The standing hypotheses of `recursionF_spec` (a rational form containing an
independent family with Gram matrix `G`, `ShellCallInv`, `d ≤ D`) do not imply validity: the `12`
integer points of norm `5` in `ℚ²` (`G = 1`, `D = 2`) form a duplicate-free list on a sphere
spanning at most `2` dimensions, with `A = 12 > 3²`, so the root violates `A ≤ 3^d`, for all
oracles and every amount of fuel. -/
theorem exists_shellCallInv_not_valid_execShellTree
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] (PF : PointFilter) (BS : BalancedSplit)
    (MO : MembershipOracle) (HO : HermiteOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle)
    (SO : ShrunkSubspaceOracle) (fuel : ℕ) :
    ∃ (b : Fin 2 → EuclideanSpace ℝ (Fin 2)) (X : List (Vec 2)),
      IsRationalForm (span ℚ (Set.range b)) ∧ (∀ i, b i ∈ span ℚ (Set.range b)) ∧
      (∀ i j, ⟪b i, b j⟫ = ((1 : Matrix (Fin 2) (Fin 2) ℚ) i j : ℝ)) ∧ LinearIndependent ℝ b ∧
      ShellCallInv b b 1 1 X 25 X 25 ∧
      Module.finrank ℝ (span ℝ ((X.map (realize b)).toFinset :
        Set (EuclideanSpace ℝ (Fin 2)))) ≤ 2 ∧
      ¬(execShellTree b PF BS MO HO VO GO SO 1 1 fuel 2 X 25 X 25).Valid := by
  have hb : ∀ i j, ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ =
      ((1 : Matrix (Fin 2) (Fin 2) ℚ) i j : ℝ) := by
    intro i j
    rw [orthonormal_iff_ite.1 EuclideanSpace.orthonormal_single i j, Matrix.one_apply]
    split_ifs <;> simp
  have hbli : LinearIndependent ℝ fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ) :=
    EuclideanSpace.orthonormal_single.linearIndependent
  have hnd : ([![5, 0], ![-5, 0], ![0, 5], ![0, -5], ![3, 4], ![-3, 4], ![3, -4], ![-3, -4],
      ![4, 3], ![-4, 3], ![4, -3], ![-4, -3]] : List (Vec 2)).Nodup := by
    decide
  have hform : ∀ x ∈ ([![5, 0], ![-5, 0], ![0, 5], ![0, -5], ![3, 4], ![-3, 4], ![3, -4],
      ![-3, -4], ![4, 3], ![-4, 3], ![4, -3], ![-4, -3]] : List (Vec 2)),
      form (1 : Matrix (Fin 2) (Fin 2) ℚ) x x = 25 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [form, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
  have hdim : Module.finrank ℝ (span ℝ ((([![5, 0], ![-5, 0], ![0, 5], ![0, -5], ![3, 4],
      ![-3, 4], ![3, -4], ![-3, -4], ![4, 3], ![-4, 3], ![4, -3], ![-4, -3]] : List (Vec 2)).map
        (realize fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ))).toFinset :
          Set (EuclideanSpace ℝ (Fin 2)))) ≤ 2 :=
    (Submodule.finrank_le _).trans (by rw [finrank_euclideanSpace_fin])
  refine ⟨fun i => EuclideanSpace.single i (1 : ℝ), [![5, 0], ![-5, 0], ![0, 5], ![0, -5],
    ![3, 4], ![-3, 4], ![3, -4], ![-3, -4], ![4, 3], ![-4, 3], ![4, -3], ![-4, -3]],
    isRationalForm_span_iff.2 (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨_, hb i j⟩), fun i => subset_span ⟨i, rfl⟩, hb, hbli,
    ⟨hnd, hnd, hform, hform, fun h => absurd h (by simp)⟩, hdim, fun hv => ?_⟩
  obtain ⟨k, cs, he⟩ := execShellTree_shape (fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ))
    PF BS MO HO VO GO SO 1 1 fuel 2 _ 25 _ 25
  rw [he] at hv
  obtain ⟨hA, -, -⟩ := CallTree.ValidWith.finiteFacts hv
  rw [card_toFinset_map hbli hnd] at hA
  have h9 := Nat.pow_le_pow_right (show 0 < 3 by norm_num) hdim
  simp only [List.length_cons, List.length_nil] at hA
  omega

end Necessity

end SingleExponentialLIP.Algorithm
