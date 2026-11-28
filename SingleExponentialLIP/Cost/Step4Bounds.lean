import SingleExponentialLIP.Cost.ShellStepBounds
import SingleExponentialLIP.Algorithm.AssemblyCo
import SingleExponentialLIP.Algorithm.HermiteUnique

/-!
# The executed transitions of Step 4 (Lemma 18, Corollary 2, Lemma 20), Level F

`Cost/ShellStepBounds2.lean` bounds the shell transitions of the driver of Algorithm 1.1 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* given bounds on the
start and resume transitions of the code of Step 4 (§3.3, "One lattice call and its fibers", with
Lemma 18 and Corollary 2) at the states of the executed recursion (`SubTimeLe`). This module
collects the Level-F facts about those states that the word-RAM bounds of
`Cost/Step4Bounds2.lean` need: sizes and heights of every datum the Step 4 coroutine `step4Co`
reads in an executed call, in terms of the uniform heights of `Cost/ShellStepBounds.lean`.

## Main definitions

* `Step4ReqFacts HO SO G G' H D X ρ X' ρ' W W'`: the facts about a Step 4 call at the height `H`:
  `ShellReqFacts`, the cuts `W = starCutF … X ρ` of Step 2, the small sides `smallSideF` (at most
  `D` vectors), the projections `π_E x` (the labels), and the centered fibers `F_y − o_{F_y}`, all
  of height at most `H`.
* `step4Row G G' f fr p`: the row of the completed table of fiber comparisons at the label pair
  `p` for the answering function `f`; `step4Tbl G G' f fr` the completed table (`step4TableF` with
  the solver of `f`); `step4AsmTab G G' f fr C` the first-order instance of Lemma 18 on it
  (`step4Tab`).
* `asmHt c n n' b₀`: the height bound of the coset returned by Lemma 18 on the executed instances
  (reference basis `spanBasis X`, Lemma 8's (20) for the generators, images in `ℤX'`);
  `pairHt c n n' b₀`: the height bound of their pair cosets (answers of the fiber comparisons,
  `answerHt`, extended by the centers of the fibers).
* **`Step4AsmOccurs … d T`**: the instances `(d, T)` of Lemma 18 (the arguments of the assembly
  code `K.A`) that occur in the executed recursion of `lipF` (fuel `d = C.d` and
  `T = step4AsmTab … C` for the label coset `C` of an executed Step 4 call); **`Step4TabFacts`**:
  their sizes and heights (`T.w`, `|T.pts.dedup|`, labels, pieces, label basis and generators, pair
  cosets) and the hypotheses `LabelsOK`, `PiecesOK` of the call count `asmCoNodes_le`.

## Main results

* `isBlockPts_step4_facts`, **`step4ReqFacts_of_lipExecCall`** (Lemma 20 for Step 4): at an
  executed call `Shell_D(X, X')` in the branch `cut4 W W'`, `Step4ReqFacts` holds at `shellHt`;
  the small sides and labels are lattice-restart data of the block (`restartHt`), the centered
  fibers block configurations (`IsBlockPts.centeredF_fiberF`).
* **The suspensions of Step 4**: `suspensions_step4CoAdvance`, `suspensions_step4Co`: a suspension
  is either the label lattice request in the state `label fr`, or the shell request of a label pair
  `q` passing the tests of `R_D`, in a state `fiber fr C tbl q rest` with `C` the label coset,
  `step4CoPairs = pre ++ q :: rest` and the rows `tbl` those of the completed table on `pre`;
  `labelReq_mem_suspensions`, `shellReq_mem_suspensions` (the requests issued), `step4_resume_cases`
  (the resume triples of `lipF` in Step 4), `step4_suspension_execCall` (the requests of an
  executed Step 4 call are executed calls).
* `step4Label_facts`, `step4LabelCoset_facts`: the answer `C₀` of the label lattice call (valid,
  `3 C₀.d ≤ D` by Eq. (18), at most `2 n²` generators, `htCoset ≤ answerHt`) and the label coset
  `C₀.withRep r gs` (valid, at most `2 n²` generators, `htCoset ≤ filterHt`; `htCoset_withRep_le`).
* **`step4Asm_facts`** (Corollary 2 with Lemma 18, the core of `step4WithF_spec` at the executed
  instance): `LabelsOK`, `PiecesOK`, `γ⁻¹ Y' ⊆ Y`, and every answer of Lemma 18 is valid, the zero
  map or a merge over `spanBasis X` (`assemblyF_eq_some_src`, `mem_flatMap_fiberF_iff`), with
  images in `ℤX'`; `step4Asm_out_le` (rank `≤ D`, at most `2 n²` generators, `htCoset ≤ asmHt`).
* `step4Pair_facts`, **`step4TabFacts_of_occurs`**: the instances that occur meet `Step4TabFacts`
  at the heights `shellHt`, `filterHt`, `pairHt`; `asmCoNodes_le_of_occurs` (Lemma 18's call count
  `asmCoNodes_le` at these instances: at most `2^{3(c+2) T.w} (blockA n)²` nodes, `3 T.w ≤ n`).
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace Matrix
open Algorithm Submodule

namespace Step4Bounds

/-! ### The facts about a Step 4 call -/

/-- **The facts about a Step 4 call** `Shell_D(X, X')` at the cut bases `W`, `W'` (branch `cut4`)
at the height `H`: the request facts (`ShellReqFacts`), the cuts of Step 2, at most `D` vectors in
the small sides `E = smallSideF … X W`, and height at most `H` for the entries of the small sides,
of the projections `π_E x` of the points (the labels) and of the centered fibers `F_y − o_{F_y}`;
`H ≥ 2`. -/
structure Step4ReqFacts {n n' : ℕ} (HO : HermiteOracle) (SO : ShrunkSubspaceOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (H D : ℕ) (X : List (Vec n))
    (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ) (W : List (Vec n)) (W' : List (Vec n')) : Prop where
  /-- The facts of the shell request. -/
  req : ShellStepBounds.ShellReqFacts HO SO G G' H D X ρ X' ρ'
  /-- The source cut of Step 2. -/
  hW : W = starCutF SO HO G X ρ
  /-- The target cut of Step 2. -/
  hW' : W' = starCutF SO HO G' X' ρ'
  /-- The source small side has at most `D` vectors. -/
  eb_length : (smallSideF HO G X W).length ≤ D
  /-- The target small side has at most `D` vectors. -/
  eb_length' : (smallSideF HO G' X' W').length ≤ D
  /-- The entries of the source small side. -/
  htEb : ∀ v ∈ smallSideF HO G X W, ∀ k, ht (v k) ≤ H
  /-- The entries of the target small side. -/
  htEb' : ∀ v ∈ smallSideF HO G' X' W', ∀ k, ht (v k) ≤ H
  /-- The entries of the source projections (the labels). -/
  htProj : ∀ x ∈ X, ∀ k, ht (projF G (smallSideF HO G X W) x k) ≤ H
  /-- The entries of the target projections. -/
  htProj' : ∀ x ∈ X', ∀ k, ht (projF G' (smallSideF HO G' X' W') x k) ≤ H
  /-- The entries of the centered source fibers. -/
  htCen : ∀ (y : Vec n), ∀ x ∈ centeredF G (fiberF G (smallSideF HO G X W) X y), ∀ k, ht (x k) ≤ H
  /-- The entries of the centered target fibers. -/
  htCen' : ∀ (y : Vec n'), ∀ x ∈ centeredF G' (fiberF G' (smallSideF HO G' X' W') X' y), ∀ k,
    ht (x k) ≤ H
  /-- The height bound is at least `2`. -/
  two_le : 2 ≤ H

section ReqFacts

variable {n n' : ℕ} {HO : HermiteOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {H D : ℕ} {X : List (Vec n)}
  {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ} {W : List (Vec n)} {W' : List (Vec n')}

/-- The labels of a side have at most as many entries as its points. -/
theorem length_labelsF_le (M : Matrix (Fin n) (Fin n) ℚ) (Eb L : List (Vec n)) :
    (labelsF M Eb L).length ≤ L.length := by
  unfold labelsF
  exact (List.dedup_sublist _).length_le.trans (List.length_map _).le

/-- A fiber has at most as many entries as the points. -/
theorem length_fiberF_le (M : Matrix (Fin n) (Fin n) ℚ) (Eb L : List (Vec n)) (y : Vec n) :
    (fiberF M Eb L y).length ≤ L.length :=
  List.length_filter_le _ _

/-- A point of a fiber is a point. -/
theorem mem_of_mem_fiberF {M : Matrix (Fin n) (Fin n) ℚ} {Eb L : List (Vec n)} {y x : Vec n}
    (hx : x ∈ fiberF M Eb L y) : x ∈ L :=
  List.mem_of_mem_filter hx

/-- A label is the projection of a point. -/
theorem exists_of_mem_labelsF {M : Matrix (Fin n) (Fin n) ℚ} {Eb L : List (Vec n)} {y : Vec n}
    (hy : y ∈ labelsF M Eb L) : ∃ x ∈ L, projF M Eb x = y := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hy)
  exact ⟨x, hx, rfl⟩

/-- **The source labels** have entries of height at most `H`. -/
theorem Step4ReqFacts.htY (hf : Step4ReqFacts HO SO G G' H D X ρ X' ρ' W W') :
    ∀ y ∈ labelsF G (smallSideF HO G X W) X, ∀ k, ht (y k) ≤ H := by
  intro y hy k
  obtain ⟨x, hx, rfl⟩ := exists_of_mem_labelsF hy
  exact hf.htProj x hx k

/-- **The target labels** have entries of height at most `H`. -/
theorem Step4ReqFacts.htY' (hf : Step4ReqFacts HO SO G G' H D X ρ X' ρ' W W') :
    ∀ y ∈ labelsF G' (smallSideF HO G' X' W') X', ∀ k, ht (y k) ≤ H := by
  intro y hy k
  obtain ⟨x, hx, rfl⟩ := exists_of_mem_labelsF hy
  exact hf.htProj' x hx k

/-- The source labels number at most `blockA D`. -/
theorem Step4ReqFacts.labels_length (hf : Step4ReqFacts HO SO G G' H D X ρ X' ρ' W W') :
    (labelsF G (smallSideF HO G X W) X).length ≤ blockA D :=
  (length_labelsF_le _ _ _).trans hf.req.length_le

/-- The target labels number at most `blockA D`. -/
theorem Step4ReqFacts.labels_length' (hf : Step4ReqFacts HO SO G G' H D X ρ X' ρ' W W') :
    (labelsF G' (smallSideF HO G' X' W') X').length ≤ blockA D :=
  (length_labelsF_le _ _ _).trans hf.req.length_le'

/-- The entries of a source fiber have height at most `H`. -/
theorem Step4ReqFacts.htFib (hf : Step4ReqFacts HO SO G G' H D X ρ X' ρ' W W') (y : Vec n) :
    ∀ x ∈ fiberF G (smallSideF HO G X W) X y, ∀ k, ht (x k) ≤ H :=
  fun x hx k => hf.req.htX x (mem_of_mem_fiberF hx) k

/-- The entries of a target fiber have height at most `H`. -/
theorem Step4ReqFacts.htFib' (hf : Step4ReqFacts HO SO G G' H D X ρ X' ρ' W W') (y : Vec n') :
    ∀ x ∈ fiberF G' (smallSideF HO G' X' W') X' y, ∀ k, ht (x k) ≤ H :=
  fun x hx k => hf.req.htX' x (mem_of_mem_fiberF hx) k

end ReqFacts

/-! ### Lemma 20 for the data of Step 4 -/

section Block

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q : Submodule ℚ E} {n : ℕ} {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ} {VO : VoronoiOracle} {B X : List (Vec n)}

/-- **The small side and the labels of a block configuration** (Step 4; Lemma 20): with a Hermite
normal form oracle `N` and the cut `W = starCutF … X ρ` of Step 2, the small side has at most `|B|`
vectors, and the entries of the small side and of the projections `π_E x` (`x ∈ X`) have height at
most `restartHt c n |B| H` (they are the data of the label lattice restart,
`ht_mem_labelBasis_le`: small side `102 m⁶ (h + 1)`, labels `32 m⁴ (· + 1)`, `m = n² |B|`,
`h = blockCutHt c n |B| H`). -/
theorem isBlockPts_step4_facts (N : HNFOracle) (SO : ShrunkSubspaceOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H)
    (hX : IsBlockPts N.toHermiteOracle VO G B X) (hn : 1 ≤ n) (hD : 1 ≤ B.length) (ρ : ℚ) :
    (smallSideF N.toHermiteOracle G X (starCutF SO N.toHermiteOracle G X ρ)).length ≤
        B.length ∧
      (∀ v ∈ smallSideF N.toHermiteOracle G X (starCutF SO N.toHermiteOracle G X ρ), ∀ a,
        ht (v a) ≤ restartHt SO.c n B.length H) ∧
      ∀ x ∈ X, ∀ a, ht (projF G (smallSideF N.toHermiteOracle G X
        (starCutF SO N.toHermiteOracle G X ρ)) x a) ≤ restartHt SO.c n B.length H := by
  obtain ⟨hA, hXH, hBVH, hBV, -⟩ := hX.restart_facts N hQ hb hbQ hbli hB hG hBH hn hD
  obtain ⟨hW, hWlen⟩ := hX.starCutF_facts N SO hQ hb hbQ hbli hB hG hBH hn hD ρ
  set h := blockCutHt SO.c n B.length H with hh
  set m := n * n * B.length with hm
  have hsc := blockSpanHt_le_blockCutHt (c := SO.c) (n := n) hD H
  have hGc : ∀ i j, ht (G i j) ≤ h := fun i j =>
    (hG i j).trans ((le_blockPtHt n B.length H).trans
      ((blockPtHt_le_blockSpanHt hn hD H).trans hsc))
  set W := starCutF SO N.toHermiteOracle G X ρ with hWdef
  set Eb := smallSideF N.toHermiteOracle G X W with hEb
  set hE := 102 * m ^ 6 * (h + 1) with hhE
  have hm₁ : 1 ≤ m := le_trans (Nat.mul_le_mul hn hn) (Nat.le_mul_of_pos_right _ hD)
  have hhE₁ : h ≤ hE := le_trans (Nat.le_succ h)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (Nat.pow_pos hm₁)))
  have hEbH : ∀ v ∈ Eb, ∀ a, ht (v a) ≤ hE := by
    intro v hv a
    rw [hEb, smallSideF] at hv
    split_ifs at hv
    · exact (hW v hv a).trans hhE₁
    · exact ht_mem_projBasis_restart_le N hn hD hGc (fun v hv a => (hBVH v hv a).trans hsc) hBV
        hW hWlen hv a
  have hEblen : Eb.length ≤ B.length := by
    rw [hEb, smallSideF]
    split_ifs
    · exact hWlen
    · exact (length_projBasis_le' _ _ _).trans hBV
  have hl : ∀ k, k ≤ B.length → k * n ≤ m := fun k hk =>
    calc k * n ≤ B.length * n := Nat.mul_le_mul_right _ hk
      _ = 1 * n * B.length := by ring
      _ ≤ n * n * B.length := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
  have hproj : ∀ x ∈ X, ∀ a, ht (projF G Eb x a) ≤ 32 * m ^ 4 * (hE + 1) := fun x hx a =>
    ht_projF_le_poly (Nat.le_mul_of_pos_right _ hD) (hl _ hEblen)
      (fun i j => (hGc i j).trans hhE₁) hEbH (fun a => ((hXH x hx a).trans hsc).trans hhE₁) a
  have hA₁ : 1 ≤ blockA B.length := one_le_blockA hD
  have hlb : 32 * m ^ 4 * (hE + 1) ≤ labelBasisHt n (blockA B.length) B.length h := by
    have h₁ : 1 ≤ 3 * (blockA B.length * n) ^ 2 :=
      Nat.mul_pos (by norm_num) (Nat.pow_pos (Nat.mul_pos hA₁ hn))
    unfold labelBasisHt
    rw [← hm, ← hhE]
    calc 32 * m ^ 4 * (hE + 1) ≤ 32 * m ^ 4 * (hE + 1) + 1 := Nat.le_succ _
      _ ≤ 3 * (blockA B.length * n) ^ 2 * (32 * m ^ 4 * (hE + 1) + 1) :=
        Nat.le_mul_of_pos_left _ h₁
  have hrs : labelBasisHt n (blockA B.length) B.length h ≤ restartHt SO.c n B.length H := by
    unfold restartHt
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hEE : hE ≤ 32 * m ^ 4 * (hE + 1) :=
    calc hE ≤ hE + 1 := Nat.le_succ _
      _ ≤ 32 * m ^ 4 * (hE + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (Nat.pow_pos hm₁))
  exact ⟨hEblen, fun v hv a => ((hEbH v hv a).trans hEE).trans (hlb.trans hrs),
    fun x hx a => (hproj x hx a).trans (hlb.trans hrs)⟩

end Block

section Executed

variable {n n' : ℕ} {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle}
  {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Lemma 20 for an executed Step 4 call**: an executed shell call `Shell_D(X, X')` of `lipF` (for
positive definite `G`, `G'` with entries of height at most `b₀ ≥ 2`) in the branch `cut4 W W'`
meets `Step4ReqFacts` at the uniform height `shellHt c n n' b₀`. -/
theorem step4ReqFacts_of_lipExecCall (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {k D : ℕ}
    {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ} {W : List (Vec n)}
    {W' : List (Vec n')}
    (h : LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W') :
    Step4ReqFacts (WordRAM.LatticeCoW.hermiteOf O) SO G G' (ShellStepBounds.shellHt SO.c n n' b₀)
      D X ρ X' ρ' W W' := by
  classical
  have hfacts := ShellStepBounds.shellReqFacts_of_lipExecCall hG hG' h2 hGH hGH' h
  obtain ⟨hW, hW'⟩ := eq_starCutF_of_branchF_eq_cut4 hbr
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbQ' : ∀ j, tgtVec n G' j ∈ pairForm G G' := fun j => tgtVec_mem_pairForm j
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  obtain ⟨d, B, B', hex, hfin⟩ := ReachedReq.of_lipExecCall PF BS MO _ VO GO SO G G' h
  obtain ⟨hB, hB', hBn, hBn', hBU, hBU'⟩ :=
    latticeStepBounds_execLattice_facts hG hG' h2 hGH hGH' hex
  have hlen := hfin.length_eq
  have hB1 := hfin.one_le_length
  have hn : 1 ≤ n := hB1.trans hBn
  have hn' : 1 ≤ n' := (hB1.trans_eq hlen).trans hBn'
  have hGU : ∀ i j, ht (G i j) ≤ lipCallHt SO.c n n' b₀ := fun i j =>
    (hGH i j).trans (le_lipCallHt (by omega))
  have hGU' : ∀ i j, ht (G' i j) ≤ lipCallHt SO.c n n' b₀ := fun i j =>
    (hGH' i j).trans (le_lipCallHt (by omega))
  obtain ⟨hX, hX', -, -, hD⟩ := hfin.isBlockPts hQ hQ hb hb' hbQ hbQ' hbli hbli'
  obtain ⟨l₁, l₂, l₃⟩ := isBlockPts_step4_facts (SquareHNFOracle.toHNFOracle O) SO hQ hb hbQ hbli hB
    hGU hBU hX hn hB1 ρ
  obtain ⟨l₁', l₂', l₃'⟩ := isBlockPts_step4_facts (SquareHNFOracle.toHNFOracle O) SO hQ hb' hbQ'
    hbli' hB' hGU' hBU' hX' hn' (hB1.trans_eq hlen) ρ'
  obtain ⟨e₁, -, -, -, e₅⟩ := ShellStepBounds.block_hts_le_shellHt (c := SO.c) (n := n) (n' := n')
    (b₀ := b₀) (m := n) hn (by omega) hB1 hBn
  obtain ⟨e₁', -, -, -, e₅'⟩ := ShellStepBounds.block_hts_le_shellHt (c := SO.c) (n := n)
    (n' := n') (b₀ := b₀) (m := n') hn' (by omega) hB1 hBn
  rw [← hlen] at l₁' l₂' l₃'
  have hH2 : 2 ≤ ShellStepBounds.shellHt SO.c n n' b₀ :=
    h2.trans (ShellStepBounds.le_shellHt (by omega))
  subst hD hW hW'
  exact {
    req := hfacts
    hW := rfl
    hW' := rfl
    eb_length := l₁
    eb_length' := l₁'
    htEb := fun v hv k => (l₂ v hv k).trans e₅
    htEb' := fun v hv k => (l₂' v hv k).trans e₅'
    htProj := fun x hx k => (l₃ x hx k).trans e₅
    htProj' := fun x hx k => (l₃' x hx k).trans e₅'
    htCen := fun y x hx k =>
      ((hX.centeredF_fiberF hQ hb hbQ hbli _ y).ht_le hQ hb hbQ hbli hB hGU hBU hx k).trans e₁
    htCen' := fun y x hx k =>
      ((hX'.centeredF_fiberF hQ hb' hbQ' hbli' _ y).ht_le hQ hb' hbQ' hbli' hB' hGU' hBU' hx
        k).trans (by rw [← hlen]; exact e₁')
    two_le := hH2 }

end Executed

/-! ### The suspensions of Step 4 -/

section Suspensions

variable {n n' : ℕ} (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle)
  (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- **The row of the completed table** of fiber comparisons at a label pair `p`, for the answering
function `f`: `(p, R_D(F_{p.1}, F'_{p.2}))` with the solver `centeredSolverF (shellOfAnswer f)` of
Step 4 (the row of `step4TableF`). -/
def step4Row (f : Req n n' → Ans n n') (fr : Step4CoFrame n n') (p : Vec n × Vec n') :
    (Vec n × Vec n') × Option (CosetF n n') :=
  (p, rD (centeredSolverF (shellOfAnswer f) G G' fr.D) G G' (fiberF G fr.Eb fr.X p.1)
    (fiberF G' fr.Eb' fr.X' p.2))

/-- **The completed table** of fiber comparisons: the rows of all label pairs. -/
def step4Tbl (f : Req n n' → Ans n n') (fr : Step4CoFrame n n') : Step4CoTable n n' :=
  (step4CoPairs G G' fr).map (step4Row G G' f fr)

/-- The completed table is `step4TableF` for the solver of `f`. -/
theorem step4Tbl_eq (f : Req n n' → Ans n n') (fr : Step4CoFrame n n') :
    step4Tbl G G' f fr = step4TableF (centeredSolverF (shellOfAnswer f) G G' fr.D) G G'
      (labelsF G fr.Eb fr.X) (labelsF G' fr.Eb' fr.X') (fiberF G fr.Eb fr.X)
      (fiberF G' fr.Eb' fr.X') :=
  rfl

/-- The completed table has a row per label pair. -/
theorem length_step4Tbl (f : Req n n' → Ans n n') (fr : Step4CoFrame n n') :
    (step4Tbl G G' f fr).length = (step4CoPairs G G' fr).length :=
  List.length_map _

/-- At a label pair failing the tests of `R_D`, the row is empty. -/
theorem step4Row_of_test_false (f : Req n n' → Ans n n') (fr : Step4CoFrame n n')
    {p : Vec n × Vec n'} (hp : step4CoTest G G' fr p = false) : step4Row G G' f fr p = (p, none) := by
  unfold step4Row
  rw [rD_eq_none_of_step4CoTest_eq_false G G' _ fr hp]

/-- **The suspensions of the table loop**: a suspension of the table loop of Step 4 from the rows
`tbl` on the remaining pairs `rest` is the shell request of a pair `q` passing the tests of `R_D`,
with `rest = pre ++ q :: rest'`, in the state `fiber fr C tbl' q rest'` whose rows are `tbl`
followed by the rows of the completed table on `pre`. -/
theorem suspensions_step4CoAdvance (f : Req n n' → Ans n n') (fr : Step4CoFrame n n')
    (C : CosetF n n') :
    ∀ (rest : List (Vec n × Vec n')) (tbl : Step4CoTable n n') (k : ℕ) (r : Req n n')
      (s : Step4CoState n n'),
      (r, s) ∈ Yield.suspensions (step4CoResume BS PF MO HO G G') f k
        (step4CoAdvance BS PF MO HO G G' fr C tbl rest) →
      ∃ pre q rest', rest = pre ++ q :: rest' ∧ step4CoTest G G' fr q = true ∧
        r = step4CoShellReq G G' fr q ∧ ∃ tbl', s = .fiber fr C tbl' q rest' ∧
          tbl'.reverse = tbl.reverse ++ pre.map (step4Row G G' f fr)
  | [], tbl, k, r, s, h => by
    rw [step4CoAdvance_nil BS PF MO HO G G' fr C tbl, Yield.suspensions_done] at h
    exact absurd h List.not_mem_nil
  | p :: rest, tbl, k, r, s, h => by
    by_cases hp : step4CoTest G G' fr p = true
    · rw [step4CoAdvance_cons_of_true BS PF MO HO G G' fr C tbl rest hp] at h
      cases k with
      | zero => exact absurd h (by simp)
      | succ k =>
        rw [Yield.suspensions_succ_call, List.mem_cons] at h
        rcases h with he | h
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨[], p, rest, rfl, hp, rfl, tbl, rfl, by simp⟩
        · rw [step4CoResume_fiber] at h
          obtain ⟨pre, q, rest', hrest, hq, hr, tbl', hs, htbl⟩ :=
            suspensions_step4CoAdvance f fr C rest _ k r s h
          refine ⟨p :: pre, q, rest', by rw [hrest]; rfl, hq, hr, tbl', hs, ?_⟩
          rw [htbl, step4CoEntry_eq_rD G G' f fr hp]
          simp [step4Row]
    · have hp' : step4CoTest G G' fr p = false := by simpa using hp
      rw [step4CoAdvance_cons_of_false BS PF MO HO G G' fr C tbl rest hp'] at h
      obtain ⟨pre, q, rest', hrest, hq, hr, tbl', hs, htbl⟩ :=
        suspensions_step4CoAdvance f fr C rest _ k r s h
      refine ⟨p :: pre, q, rest', by rw [hrest]; rfl, hq, hr, tbl', hs, ?_⟩
      rw [htbl, List.map_cons, step4Row_of_test_false G G' f fr hp']
      simp

/-- **The suspensions of Step 4**: a suspension of `step4Co` on `a` is either the label lattice
request in the state `label fr` (`fr` the frame of `a`), or, after a nonempty label coset `C`, the
shell request of a label pair `q` passing the tests of `R_D` (`step4CoPairs = pre ++ q :: rest`)
in a state `fiber fr C tbl q rest` whose rows `tbl` are those of the completed table on `pre`. -/
theorem suspensions_step4Co (f : Req n n' → Ans n n') (a : Step4CoArgs n n') (k : ℕ)
    {r : Req n n'} {s : Step4CoState n n'}
    (h : (r, s) ∈ Yield.suspensions (step4Co BS PF MO HO G G').resume f k
      ((step4Co BS PF MO HO G G').start a)) :
    (s = .label (step4CoFrameOf HO G G' a) ∧ r = step4CoLatticeReq HO G G' a) ∨
      ∃ C, step4CoLabel PF G G' (step4CoFrameOf HO G G' a) (f (step4CoLatticeReq HO G G' a)) =
          some C ∧
        ∃ pre q rest, step4CoPairs G G' (step4CoFrameOf HO G G' a) = pre ++ q :: rest ∧
          step4CoTest G G' (step4CoFrameOf HO G G' a) q = true ∧
          r = step4CoShellReq G G' (step4CoFrameOf HO G G' a) q ∧
          ∃ tbl, s = .fiber (step4CoFrameOf HO G G' a) C tbl q rest ∧
            tbl.reverse = pre.map (step4Row G G' f (step4CoFrameOf HO G G' a)) := by
  change (r, s) ∈ Yield.suspensions (step4CoResume BS PF MO HO G G') f k
    (step4CoStart HO G G' a) at h
  cases k with
  | zero => exact absurd h (by simp [step4CoStart])
  | succ k =>
    rw [step4CoStart, Yield.suspensions_succ_call, List.mem_cons] at h
    rcases h with he | h
    · simp only [Prod.mk.injEq] at he
      exact Or.inl ⟨he.2, he.1⟩
    · right
      rcases hC : step4CoLabel PF G G' (step4CoFrameOf HO G G' a)
          (f (step4CoLatticeReq HO G G' a)) with _ | C
      · rw [step4CoResume_label_of_eq_none BS PF MO HO G G' hC, Yield.suspensions_done] at h
        exact absurd h List.not_mem_nil
      · rw [step4CoResume_label_of_eq_some BS PF MO HO G G' hC] at h
        obtain ⟨pre, q, rest, hrest, hq, hr, tbl, hs, htbl⟩ :=
          suspensions_step4CoAdvance BS PF MO HO G G' f _ C _ [] k r s h
        exact ⟨C, rfl, pre, q, rest, hrest, hq, hr, tbl, hs, by simpa using htbl⟩

/-- **The label lattice request is the first suspension** of Step 4 (within its budget). -/
theorem labelReq_mem_suspensions (f : Req n n' → Ans n n') (a : Step4CoArgs n n') :
    (step4CoLatticeReq HO G G' a, Step4CoState.label (step4CoFrameOf HO G G' a)) ∈
      Yield.suspensions (step4Co BS PF MO HO G G').resume f (step4CoFuel HO G G' a)
        ((step4Co BS PF MO HO G G').start a) := by
  change _ ∈ Yield.suspensions (step4CoResume BS PF MO HO G G') f (step4CoFuel HO G G' a)
    (step4CoStart HO G G' a)
  unfold step4CoFuel
  rw [step4CoStart, Yield.suspensions_succ_call]
  exact List.mem_cons_self

/-- **The shell request of every label pair passing the tests of `R_D` is issued** after a nonempty
label coset: it is the request of a suspension of Step 4 (within its budget). -/
theorem shellReq_mem_suspensions (f : Req n n' → Ans n n') (a : Step4CoArgs n n')
    {C : CosetF n n'}
    (hC : step4CoLabel PF G G' (step4CoFrameOf HO G G' a) (f (step4CoLatticeReq HO G G' a)) =
      some C) {p : Vec n × Vec n'} (hp : p ∈ step4CoPairs G G' (step4CoFrameOf HO G G' a))
    (ht : step4CoTest G G' (step4CoFrameOf HO G G' a) p = true) :
    ∃ s, (step4CoShellReq G G' (step4CoFrameOf HO G G' a) p, s) ∈
      Yield.suspensions (step4Co BS PF MO HO G G').resume f (step4CoFuel HO G G' a)
        ((step4Co BS PF MO HO G G').start a) := by
  have hcalls := step4Co_callsOf_eq BS PF MO HO G G' f a
  rw [step4CallsF_eq_step4Co PF HO G G' f a, hC] at hcalls
  have hmem : step4CoShellReq G G' (step4CoFrameOf HO G G' a) p ∈
      (step4Co BS PF MO HO G G').callsOf f (step4CoFuel HO G G') a := by
    rw [hcalls]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hp, ht⟩))
  rw [StepCo.callsOf, ← Yield.map_fst_suspensions] at hmem
  obtain ⟨⟨r, s⟩, hrs, he⟩ := List.mem_map.1 hmem
  exact ⟨s, by rw [← he]; exact hrs⟩

end Suspensions

/-! ### The resume transitions of Step 4 -/

section Resume

variable {n n' : ℕ} {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle}
  {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The resume triples of `lipF` in a suspended Step 4** (`ShellStepBounds.step4_of_lipExecResume`
with the suspensions of `suspensions_step4Co`): a resume triple `(r'', Sum.inr (Sum.inr
(Sum.inl s)), a)` comes from an executed shell call `Shell_D(X, X')` with fuel `k' + 1` in the
branch `cut4 W W'` meeting `Step4ReqFacts` at `shellHt`; the label lattice request and `r''` are
executed calls with fuel `k'`, `a` is the answer of `latticeF … k'`, `shellF … k'` to `r''`, and
either `s = label fr` waits for the label lattice request, or `s = fiber fr C tbl q rest` waits
for the shell request of a label pair `q` passing the tests of `R_D`, after the label coset `C`,
with the rows `tbl` of the completed table on the pairs before `q`. -/
theorem step4_resume_cases (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {r'' : Req n n'}
    {s : (step4Co BS PF MO (WordRAM.LatticeCoW.hermiteOf O) G G').σ} {a : Ans n n'}
    (h : LipExecResume PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' r''
      (Sum.inr (Sum.inr (Sum.inl s))) a) :
    ∃ k' D X ρ X' ρ' W W',
      LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
        (.shell D X ρ X' ρ') ∧
      branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W' ∧
      Step4ReqFacts (WordRAM.LatticeCoW.hermiteOf O) SO G G'
        (ShellStepBounds.shellHt SO.c n n' b₀) D X ρ X' ρ' W W' ∧
      LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'
        (step4CoLatticeReq (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) ∧
      LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k' r'' ∧
      a = Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k') r'' ∧
      ((s = .label (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) ∧
          r'' = step4CoLatticeReq (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) ∨
        ∃ C, step4CoLabel PF G G'
            (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))
            (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
              (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
              (step4CoLatticeReq (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))) =
            some C ∧
          ∃ pre q rest,
            step4CoPairs G G'
                (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) =
              pre ++ q :: rest ∧
            step4CoTest G G'
              (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) q = true ∧
            r'' = step4CoShellReq G G'
              (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) q ∧
            ∃ tbl, s = .fiber
                (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) C tbl q
                rest ∧
              tbl.reverse = pre.map (step4Row G G'
                (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
                  (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'))
                (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')))) := by
  obtain ⟨k', D, X, ρ, X', ρ', W, W', hc, hbr, hm, hall, ha⟩ :=
    ShellStepBounds.step4_of_lipExecResume PF BS MO _ VO GO SO G G' h
  refine ⟨k', D, X, ρ, X', ρ', W, W', hc, hbr,
    step4ReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc hbr,
    hall _ (labelReq_mem_suspensions BS PF MO _ G G' _ _), hall _ hm, ha,
    suspensions_step4Co BS PF MO _ G G' _ _ _ hm⟩

end Resume

/-! ### Heights of filtered cosets and of the shape of Lemma 18's answers -/

section Shapes

variable {n n' : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The heights of a coset filtered from `C₀`**: if the maps of `C₀` send its reference basis
into `ℤT`, and `C₀.withRep r gs` is valid with maps among those of `C₀` (`PointFilter.ValidOut`),
then its entries have height at most the bound `hA` of the reference basis, the generator bound
`answerGenHt d (answerFormHt n hA)` of Lemma 8's (20), and the representative bound of
`answerHt_ht_rep_le` with `L ≥ |T|` target points (as `htCoset_withRep_prod_le`, without the
product). -/
theorem htCoset_withRep_le (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli' : LinearIndependent ℝ b')
    {C₀ : CosetF n n'} {T : List (Vec n')}
    (hm₀ : ∀ g ∈ C₀.group, ∀ i, C₀.image g i ∈ span ℤ {x | x ∈ T})
    {r : Fin C₀.d → Vec n'} {gs : List (GL (Fin C₀.d) ℤ)} (hv : (C₀.withRep r gs).Valid G G')
    (hmaps : ∀ m ∈ (C₀.withRep r gs).maps, m ∈ C₀.maps)
    {hA hT d L : ℕ} (hGA : ∀ i j, ht (G i j) ≤ hA) (hG'A : ∀ i j, ht (G' i j) ≤ hA)
    (hsrc : ∀ i k, ht (C₀.src i k) ≤ hA) (hd : C₀.d ≤ d) (hTH : ∀ x ∈ T, ∀ k, ht (x k) ≤ hT)
    (hTL : T.length ≤ L) :
    htCoset (C₀.withRep r gs) ≤
      hA + answerGenHt d (answerFormHt n hA) +
        (L * n' * hT + cramerExp n' hA + answerFormHt n hA + 2) := by
  have hmapsT : ∀ g ∈ (C₀.withRep r gs).group, ∀ i,
      (C₀.withRep r gs).image g i ∈ span ℤ {x | x ∈ T} := by
    intro g hg i
    obtain ⟨g', hg', he⟩ := hmaps _ ⟨g, hg, rfl⟩
    rw [he]
    exact hm₀ g' hg' i
  refine htCoset_le_iff.2 ⟨fun i k => (hsrc i k).trans (by omega), fun i a => ?_,
    fun g hg i j => ?_⟩
  · have h1 := answerHt_ht_rep_le hb' hbli' hv hmapsT hTH hG'A hGA hsrc i a
    have h2 : T.length * n' * hT ≤ L * n' * hT :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hTL)
    omega
  · have := answerHt_ht_gen_le hb hbli hv hGA hsrc hd (Subgroup.subset_closure hg) i j
    omega

end Shapes

/-- **The shape of Lemma 18's answer**: `assemblyF` returns the zero-space map, or the merge
(Lemma 17) of a coset rebased onto `spanBasis H I.pts` with other cosets (`asmMerge`), whose
reference basis is that rebased basis. -/
theorem assemblyF_eq_some_src {n n' : ℕ} {Bs : BalancedSplit} {F : PointFilter}
    {O : MembershipOracle} {H : HermiteOracle} {fuel : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {I : AsmInst n n'} {D : CosetF n n'}
    (h : assemblyF Bs F O H fuel G G' I = some D) :
    D = zeroCosetF n n' ∨ ∃ (C₀ : CosetF n n') (Ds : List (CosetF n n')),
      D = C₀.mergeWith O Ds ∧ List.ofFn C₀.src = spanBasis H I.pts := by
  have hmerge : ∀ cands : List (Option (CosetF n n')), asmMerge O H I.pts cands = some D →
      ∃ (C₀ : CosetF n n') (Ds : List (CosetF n n')),
        D = C₀.mergeWith O Ds ∧ List.ofFn C₀.src = spanBasis H I.pts := by
    intro cands hm
    unfold asmMerge at hm
    obtain ⟨C₀, Ds, hmem, rfl⟩ := answerHt_merge_eq_some hm
    obtain ⟨D', -, hD'⟩ := List.mem_filterMap.1 hmem
    exact ⟨C₀, Ds, rfl, answerHt_ofFn_src_rebaseList hD'⟩
  have hstep : ∀ rec : AsmInst n n' → Option (CosetF n n'),
      asmStep Bs F O H G G' rec I = some D →
      D = zeroCosetF n n' ∨ ∃ (C₀ : CosetF n n') (Ds : List (CosetF n n')),
        D = C₀.mergeWith O Ds ∧ List.ofFn C₀.src = spanBasis H I.pts := by
    intro rec h
    unfold asmStep at h
    by_cases h₁ : I.pts.dedup.length ≠ I.pts'.dedup.length
    · rw [ite_eq_left h₁] at h
      cases h
    · rw [ite_eq_right h₁] at h
      by_cases h₂ : I.pts.dedup.length = 0
      · rw [ite_eq_left h₂] at h
        cases h
        exact Or.inl rfl
      · rw [ite_eq_right h₂] at h
        by_cases h₃ : I.w ≤ 1
        · rw [ite_eq_left h₃] at h
          unfold asmLeaf at h
          exact Or.inr (hmerge _ h)
        · rw [ite_eq_right h₃] at h
          unfold asmSplit at h
          exact Or.inr (hmerge _ h)
  cases fuel with
  | zero => exact hstep _ (by rw [← assemblyF_zero]; exact h)
  | succ k => exact hstep _ (by rw [← assemblyF_succ]; exact h)

/-- **The points of the instance of Step 4** are the points of the configuration: the union of
the fibers over the labels is `X` (as sets). -/
theorem mem_flatMap_fiberF_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ} {Eb L : List (Vec n)}
    {x : Vec n} : x ∈ (labelsF M Eb L).flatMap (fiberF M Eb L) ↔ x ∈ L := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨y, -, hx⟩
    exact mem_of_mem_fiberF hx
  · intro hx
    exact ⟨projF M Eb x, List.mem_dedup.2 (List.mem_map_of_mem hx),
      List.mem_filter.2 ⟨hx, decide_eq_true rfl⟩⟩

/-! ### The label coset and Lemma 18 at an executed Step 4 call -/

/-- **The first-order instance of Lemma 18** of a Step 4 call with frame `fr`, label coset `C` and
the completed table of the answering function `f` (the instance of the last phase of `step4Co`). -/
def step4AsmTab {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (f : Req n n' → Ans n n') (fr : Step4CoFrame n n') (C : CosetF n n') : AsmTab n n' :=
  step4Tab G G' fr.X fr.X' fr.Eb fr.Eb' C (step4Tbl G G' f fr)

/-- **The height bound of Lemma 18's answer** at the executed Step 4 calls: the reference basis
`spanBasis X` (height `shellHt`), the generators by Lemma 8's (20), and the representative images
in `ℤX'` (`answerHt_ht_rep_le` with at most `blockA n` target points of height `shellHt`). -/
def asmHt (c n n' b₀ : ℕ) : ℕ :=
  ShellStepBounds.shellHt c n n' b₀ +
    answerGenHt n (answerFormHt n (ShellStepBounds.shellHt c n n' b₀)) +
    (blockA n * n' * ShellStepBounds.shellHt c n n' b₀ +
      cramerExp n' (ShellStepBounds.shellHt c n n' b₀) +
      answerFormHt n (ShellStepBounds.shellHt c n n' b₀) + 2)

section Facts

variable {n n' : ℕ} {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle}
  {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The label lattice answer and the label coset of an executed Step 4 call** (Lemma 20 for the
answers, as in `ShellStepBounds.step3Finish_facts`): for an executed shell call `Shell_D(X, X')`
with fuel `k' + 1` in the branch `cut4 W W'` whose label lattice request `L(ℤY, ℤY')` is an
executed call with fuel `k'`, the answer `C₀` of that call is valid, of rank `C₀.d` with
`3 C₀.d ≤ D` (Eq. (18)), with at most `2 n²` generators and `htCoset C₀ ≤ answerHt`; and for a
point filter with valid pruned outputs, every output `(r, gs)` of the point filter on the
singleton records of the labels gives the label coset `C₀.withRep r gs`, valid, with at most
`2 n²` generators and `htCoset ≤ filterHt`. -/
theorem step4Label_facts (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef)
    {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀)
    {k' D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ} {W : List (Vec n)}
    {W' : List (Vec n')}
    (hc : LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W')
    (hlab : LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'
      (step4CoLatticeReq (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')))
    {C₀ : CosetF n n'}
    (h₀ : Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
      (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
      (step4CoLatticeReq (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) = some C₀) :
    C₀.Valid G G' ∧ 3 * C₀.d ≤ D ∧ C₀.gens.length ≤ 2 * (n * n) ∧
      htCoset C₀ ≤ ShellStepBounds.answerHt SO.c n n' b₀ ∧
      ∀ r gs, PF.run G G' C₀
          (singletonRecords (labelsF G (smallSideF (WordRAM.LatticeCoW.hermiteOf O) G X W) X))
          (singletonRecords (labelsF G' (smallSideF (WordRAM.LatticeCoW.hermiteOf O) G' X' W') X'))
          = some (r, gs) →
        (C₀.withRep r gs).Valid G G' ∧ gs.length ≤ 2 * (n * n) ∧
          htCoset (C₀.withRep r gs) ≤ ShellStepBounds.filterHt SO.c n n' b₀ := by
  classical
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbQ' : ∀ j, tgtVec n G' j ∈ pairForm G G' := fun j => tgtVec_mem_pairForm j
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  set HO := WordRAM.LatticeCoW.hermiteOf O with hHO
  set K := (step4LatticeArgsF HO G G' X X' W W').1 with hK
  set K' := (step4LatticeArgsF HO G G' X X' W W').2 with hK'
  have hfacts := ShellStepBounds.shellReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc
  have hn : 1 ≤ n := hfacts.one_le.trans hfacts.le_left
  have hn' : 1 ≤ n' := hfacts.one_le.trans hfacts.le_right
  have hnn : 1 ≤ n + n' := by omega
  -- the answer of the label lattice call
  have hans := lipAnswerBounds_of_lipExecCall PF BS MO VO GO SO (SquareHNFOracle.toHNFOracle O)
    hPF hG hG' h2 hGH hGH' hlab h₀
  have hC₀ht := htCoset_le_of_lipAnswerBounds hans hn
  obtain ⟨hKn, -, hd₀, -, -, -, hg₀⟩ := hans
  have hok := ExecCallOK.of_lipExecCall PF BS MO _ VO GO SO hG hG' hlab
  obtain ⟨hKli, hK'li, hf₁⟩ := execCallOK_lattice.1 hok
  have h₀' : latticeF PF BS MO HO VO GO SO G G' k' K K' = some C₀ := h₀
  obtain ⟨hv₀, -, -, hm₀, -⟩ := latticeF_answer_spec PF BS MO HO VO GO SO hQ hQ hb hb' hbQ hbQ'
    hbli hbli' hPF hok h₀'
  -- Eq. (18) for the label lattice
  obtain ⟨hinv, hdim, -⟩ :=
    execCallOK_shell.1 (ExecCallOK.of_lipExecCall PF BS MO _ VO GO SO hG hG' hc)
  have hne : branchF SO HO D G G' X X' ρ ρ' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF SO HO D G G' X X' ρ ρ').IsLeaf := by
    rw [hbr]
    exact id
  have hp := branchTestsPass_of_branchF hne hnl
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ X :=
    List.exists_mem_of_length_pos (by have := hp.one_lt_length; omega)
  have hρ : Real.sqrt (ρ : ℝ) ^ 2 = ρ :=
    sqrt_rho2_sq (rho2_nonneg_of_forall_form_eq hb hinv.form_eq hx₀)
  obtain ⟨-, hr, -⟩ := step4_ranks_of_branchF_eq_cut4 SO HO hQ hQ hb hb' hbQ hbQ' hbli hbli'
    hinv.nodup hinv.nodup' hρ hbr
  have h3d : 3 * C₀.d ≤ D := by
    rw [hd₀]
    exact hr.trans hdim
  have hdn : C₀.d ≤ n := by omega
  have hgen₀ : C₀.gens.length ≤ 2 * (n * n) :=
    hg₀.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hKn hKn))
  refine ⟨hv₀, h3d, hgen₀, hC₀ht, fun r gs hrun => ?_⟩
  -- the filtered coset
  have hPD : (C₀.gram G).PosDef := CosetF.posDef_gram hb hbli hv₀.linearIndependent
  obtain ⟨hv, hmaps⟩ := hPV G G' C₀ _ _ r gs hv₀ hPD hrun
  have hgs := hPF G G' C₀ _ _ r gs hrun hPD hv.isQIsometry
  have hlog := answerHt_log_three_pow_le (C₀.d * C₀.d)
  have hdd : C₀.d * C₀.d ≤ n * n := Nat.mul_le_mul hdn hdn
  refine ⟨hv, by omega, ?_⟩
  -- the target chain points of the label lattice call
  obtain ⟨d₁, hex₁⟩ := ReachedReq.of_lipExecCall PF BS MO _ VO GO SO G G' hlab
  obtain ⟨-, -, -, -, -, hK'U⟩ := latticeStepBounds_execLattice_facts hG hG' h2 hGH hGH' hex₁
  have hk1 : 1 ≤ k' := by
    unfold fuelBound at hf₁
    omega
  have hlen₁ : K.length = K'.length := ShellStepBounds.length_eq_of_latticeF hk1 h₀'
  have hG'U : ∀ i j, ht (G' i j) ≤ lipCallHt SO.c n n' b₀ := fun i j =>
    (hGH' i j).trans (le_lipCallHt hnn)
  have hTH : ∀ x ∈ chainPtsF HO VO G' K.length K', ∀ k,
      ht (x k) ≤ ShellStepBounds.shellHt SO.c n n' b₀ := by
    intro x hx k
    rcases Nat.eq_zero_or_pos K.length with h0 | hpos
    · rw [h0, chainPtsF_zero] at hx
      exact absurd hx List.not_mem_nil
    obtain ⟨j, hj⟩ := answerHt_exists_of_mem_chainPtsF hx
    have hx' := (isBlockPts_shellOf HO VO G' K' j).ht_le hQ hb' hbQ' hbli' hK'li hG'U hK'U hj k
    rw [← hlen₁] at hx'
    exact hx'.trans (ShellStepBounds.block_hts_le_shellHt (c := SO.c) (n := n) (n' := n')
      (b₀ := b₀) (m := n') hn' (by omega) hpos hKn).1
  have hTL : (chainPtsF HO VO G' K.length K').length ≤ n * blockA n := by
    refine (answerHt_length_chainPtsF_le HO VO hQ hb' hbQ' hbli' K.length hK'li).trans ?_
    rw [← hlen₁]
    exact Nat.mul_le_mul hKn (LatticeStepBounds.blockA_mono hKn)
  have hUA : lipCallHt SO.c n n' b₀ ≤ ShellStepBounds.answerHt SO.c n n' b₀ :=
    ShellStepBounds.lipCallHt_le_answerHt hnn
  have hGA : ∀ i j, ht (G i j) ≤ ShellStepBounds.answerHt SO.c n n' b₀ := fun i j =>
    ((hGH i j).trans (le_lipCallHt hnn)).trans hUA
  have hG'A : ∀ i j, ht (G' i j) ≤ ShellStepBounds.answerHt SO.c n n' b₀ := fun i j =>
    ((hGH' i j).trans (le_lipCallHt hnn)).trans hUA
  have hsrcA : ∀ i k, ht (C₀.src i k) ≤ ShellStepBounds.answerHt SO.c n n' b₀ :=
    (htCoset_le_iff.1 hC₀ht).1
  have hb₁ := htCoset_withRep_le hb hbli hb' hbli' hm₀ hv hmaps hGA hG'A hsrcA hdn hTH hTL
  have hL₂ : n * blockA n * n' * ShellStepBounds.shellHt SO.c n n' b₀ ≤
      2 * (n * blockA n) * n' * ShellStepBounds.shellHt SO.c n n' b₀ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num)))
  unfold ShellStepBounds.filterHt
  omega

end Facts

/-! ### Lemma 18 at an executed Step 4 call -/

section Assembly

variable {n n' : ℕ} {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle}
  {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Lemma 18 at an executed Step 4 call** (the core of `step4WithF_spec` at the executed
instance; Corollary 2): for an executed shell call `Shell_D(X, X')` with fuel `k' + 1` in the branch
`cut4 W W'` and a nonempty label coset `C` (for the answers of `latticeF … k'`, `shellF … k'`), the
first-order instance `T = step4AsmTab …` of the completed table has valid label data
(`AsmInst.LabelsOK`), nonempty pairwise disjoint pieces (`AsmInst.PiecesOK`; the hypotheses of the
call count `asmCoNodes_le`), relabeled target labels among the labels (`γ⁻¹ Y' ⊆ Y`), and every
answer `A` of Lemma 18 (`assemblyTabF` with fuel `C.d`) is valid, is the zero-space map or a merge
over the basis `spanBasis X` (Lemma 17), and its maps send the reference basis into `ℤX'`. The
correctness of the label lattice call and of the fiber comparisons comes from Proposition 2 at fuel
`k'` (`latticeCallSpec_latticeF`, `computesTransporter_shellF`, with the fuel arithmetic of
`recursionF_spec`). -/
theorem step4Asm_facts (hG : G.PosDef) (hG' : G'.PosDef) {k' D : ℕ} {X : List (Vec n)} {ρ : ℚ}
    {X' : List (Vec n')} {ρ' : ℚ} {W : List (Vec n)} {W' : List (Vec n')}
    (hc : LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W')
    {C : CosetF n n'}
    (hC : step4CoLabel PF G G'
      (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))
      (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (step4CoLatticeReq (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))) = some C)
    {T : AsmTab n n'}
    (hT : T = step4AsmTab G G'
      (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'))
      (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) C) :
    T.toInst.LabelsOK G ∧ T.toInst.PiecesOK ∧ (∀ z ∈ T.Z, z ∈ T.Y) ∧
      ∀ A, assemblyTabF BS PF MO (WordRAM.LatticeCoW.hermiteOf O) C.d G G' T = some A →
        A.Valid G G' ∧
          (A = zeroCosetF n n' ∨ ∃ (C₀ : CosetF n n') (Ds : List (CosetF n n')),
            A = C₀.mergeWith MO Ds ∧
              List.ofFn C₀.src = spanBasis (WordRAM.LatticeCoW.hermiteOf O) X) ∧
          ∀ g ∈ A.group, ∀ i, A.image g i ∈ span ℤ {x | x ∈ X'} := by
  classical
  subst hT
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbQ' : ∀ j, tgtVec n G' j ∈ pairForm G G' := fun j => tgtVec_mem_pairForm j
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  set HO := WordRAM.LatticeCoW.hermiteOf O with hHO
  set f := Req.answer (latticeF PF BS MO HO VO GO SO G G' k')
    (shellF PF BS MO HO VO GO SO G G' k') with hf
  obtain ⟨hinv, hdim, hfuel⟩ :=
    execCallOK_shell.1 (ExecCallOK.of_lipExecCall PF BS MO _ VO GO SO hG hG' hc)
  have hne : branchF SO HO D G G' X X' ρ ρ' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF SO HO D G G' X X' ρ ρ').IsLeaf := by
    rw [hbr]
    exact id
  have hp := branchTestsPass_of_branchF hne hnl
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ X :=
    List.exists_mem_of_length_pos (by have := hp.one_lt_length; omega)
  have hρ : Real.sqrt (ρ : ℝ) ^ 2 = ρ :=
    sqrt_rho2_sq (rho2_nonneg_of_forall_form_eq hb hinv.form_eq hx₀)
  obtain ⟨hd1, hr, hfibr⟩ := step4_ranks_of_branchF_eq_cut4 SO HO hQ hQ hb hb' hbQ hbQ' hbli hbli'
    hinv.nodup hinv.nodup' hρ hbr
  set Eb := smallSideF HO G X W with hEb
  set Eb' := smallSideF HO G' X' W' with hEb'
  set S := centeredSolverF (shellOfAnswer f) G G' D with hS
  -- the label lattice call is correct (Proposition 2 at fuel `k'`)
  have hr' : 3 * (spanBasis HO (labelsF G Eb X)).length ≤
      Module.finrank ℝ (span ℝ ((X.map (realize (srcVec G n'))).toFinset :
        Set (EuclideanSpace ℝ (Fin (n + n'))))) := hr
  have hL : LatticeCallSpec G G' (srcVec G n') (tgtVec n G') (latticeOfAnswer f)
      (spanBasis HO (labelsF G Eb X)) (spanBasis HO (labelsF G' Eb' X')) := by
    have hfb : fuelBound (spanBasis HO (labelsF G Eb X)).length ≤ k' := by
      have := fuelBound_add_one_le (r := (spanBasis HO (labelsF G Eb X)).length) hdim hd1
        (by omega)
      omega
    exact latticeCallSpec_latticeF PF BS MO HO VO GO SO hQ hQ hb hb' hbQ hbQ' hbli hbli'
      (linearIndependent_spanBasis HO _) (linearIndependent_spanBasis HO _) hfb
  -- the fiber comparisons are correct (Proposition 2 at fuel `k'`)
  have hScorr : ∀ p : Vec n × Vec n', ComputesTransporter (srcVec G n') (tgtVec n G') G G'
      ((step4SolverArgsF HO G G' X X' W W' p).1.map (realize (srcVec G n'))).toFinset
      ((step4SolverArgsF HO G G' X X' W W' p).2.map (realize (tgtVec n G'))).toFinset
      (S (step4SolverArgsF HO G G' X X' W W' p).1 (step4SolverArgsF HO G G' X X' W W' p).2) := by
    intro p
    have hlt := hfibr p
    rw [hS, centeredSolverF_apply]
    exact computesTransporter_shellF PF BS MO HO VO GO SO hQ hQ hb hb' hbQ hbQ' hbli hbli'
      (shellCallInv_centeredF hQ hQ hb hb' hbQ hbQ' (hinv.nodup.filter _) (hinv.nodup'.filter _)
        (fun x hx => hinv.form_eq x (List.mem_filter.1 hx).1)
        (fun x hx => hinv.form_eq' x (List.mem_filter.1 hx).1))
      (by omega) (by have := finiteFuelBound_lt (D := D) hlt; omega)
  -- the label coset (`step4WithF_spec`)
  have hπ := realize_projF_eq_starProjection hQ hb hbQ Eb
  have hπ' := realize_projF_eq_starProjection hQ hb' hbQ' Eb'
  have hYr := toFinset_map_labelsF hπ X
  have hY'r := toFinset_map_labelsF hπ' X'
  have hlab := computesTransporter_step4LabelCosetF PF HO hb hb' hbli hbli' hL
  rw [hYr, hY'r] at hlab
  have hCY : step4LabelCosetF PF HO (latticeOfAnswer f) G G' (labelsF G Eb X)
      (labelsF G' Eb' X') = some C := hC
  obtain ⟨hCYv, hCYR⟩ := hlab.2 C hCY
  have hV := hCYR.1
  have hV' := hCYR.2.1
  obtain ⟨a, ha⟩ := CosetF.exists_isoOf hb hb' hCYv
    (CosetF.isQIsometry_of_mem_group hCYv (one_mem C.group))
  have hγ : ∀ i, (a.congr hV.symm hV'.symm) (realize (srcVec G n') (C.src i)) =
      realize (tgtVec n G') (C.rep i) :=
    fun i => by rw [SubIso.congr_apply, ha, CosetF.image_one]
  have hsrc : ∀ i, realize (srcVec G n') (C.src i) ∈ span ℝ
      (labels (span ℝ (realize (srcVec G n') '' {x | x ∈ Eb}))
        (X.map (realize (srcVec G n'))).toFinset : Set (EuclideanSpace ℝ (Fin (n + n')))) :=
    fun i => by rw [hV]; exact subset_span ⟨i, rfl⟩
  have hrep : ∀ i, realize (tgtVec n G') (C.rep i) ∈ span ℝ
      (labels (span ℝ (realize (tgtVec n G') '' {x | x ∈ Eb'}))
        (X'.map (realize (tgtVec n G'))).toFinset : Set (EuclideanSpace ℝ (Fin (n + n')))) :=
    fun i => by rw [hV']; exact subset_span ⟨i, rfl⟩
  have hY' : ∀ y' ∈ labelsF G' Eb' X', y' ∈ span ℚ (Set.range C.rep) := by
    intro y' hy'
    refine mem_span_rat_of_realize_mem hbli' ?_
    show realize (tgtVec n G') y' ∈ span ℝ (Set.range fun i => realize (tgtVec n G') (C.rep i))
    rw [← hV', ← hY'r]
    exact subset_span (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hy')))
  have hYsrc : ∀ y ∈ labelsF G Eb X, realize (srcVec G n') y ∈ C.srcSpan (srcVec G n') := by
    intro y hy
    show realize (srcVec G n') y ∈ span ℝ (Set.range fun i => realize (srcVec G n') (C.src i))
    rw [← hV, ← hYr]
    exact subset_span (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hy)))
  have hfib : ∀ y ∈ labelsF G Eb X, ∀ y' ∈ labelsF G' Eb' X',
      ComputesTransporter (srcVec G n') (tgtVec n G') G G'
        ((fiberF G Eb X y).map (realize (srcVec G n'))).toFinset
        ((fiberF G' Eb' X' y').map (realize (tgtVec n G'))).toFinset
        (rD S G G' (fiberF G Eb X y) (fiberF G' Eb' X' y')) := fun y _ y' _ =>
    computesTransporter_rD hQ hQ hb hb' hbQ hbQ' hbli hbli' (F := fiberF G Eb X y)
      (F' := fiberF G' Eb' X' y') (hinv.nodup.filter _) (hinv.nodup'.filter _)
      fun _ _ => hScorr (y, y')
  have hLab := step4InstF_labelsOK hbli S (Eb' := Eb') (X' := X') hCYv hYsrc
  have hM := step4InstF_matches hbli hbli' S hπ hπ' (a.congr hV.symm hV'.symm) hγ hsrc hrep hY'
    hfib
  obtain ⟨-, -, hA3⟩ := assemblyF_correct BS PF MO HO hQ hb hbQ hb' hbli hbli' (le_refl C.d) hM
    hLab
  have hfwd := step4FwdF_step4BwdF_of_labelCoset PF HO hb hb' hbli hbli' hL hCY
  have hPOK := step4InstF_piecesOK S (G := G) (X := X) (Eb := Eb) (Eb' := Eb') (C := C) hfwd
  have hInst : (step4AsmTab G G' f (step4CoFrameOf HO G G' (D, X, X', W, W')) C).toInst =
      step4InstF S G G' X X' Eb Eb' C :=
    (step4InstF_eq_toInst S G G' X X' Eb Eb' C).symm
  refine ⟨by rw [hInst]; exact hLab, by rw [hInst]; exact hPOK, fun z hz => ?_, fun A hA => ?_⟩
  · -- `γ⁻¹ Y' ⊆ Y`: the representative of the label coset carries `Y` onto `Y'`
    change z ∈ (labelsF G' Eb' X').map (step4BwdF C) at hz
    change z ∈ labelsF G Eb X
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hz
    have hγT := (hCYR.2.2 (a.congr hV.symm hV'.symm)).2
      ⟨1, one_mem _, fun i => by rw [hγ i, CosetF.image_one]⟩
    have hy'r : realize (tgtVec n G') y' ∈
        ((labels (span ℝ (realize (tgtVec n G') '' {x | x ∈ Eb'}))
          (X'.map (realize (tgtVec n G'))).toFinset : Finset _) : Set _) := by
      rw [← hY'r]
      exact Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hy'))
    have hγT' : (a.congr hV.symm hV'.symm) '' _ = _ := hγT
    rw [← hγT'] at hy'r
    obtain ⟨z, hzY, hzγ⟩ := hy'r
    have hbwd := realize_step4BwdF hγ hsrc (hY' y' hy')
    rw [← hzγ, (a.congr hV.symm hV'.symm).symm_apply_apply (subset_span hzY)] at hbwd
    rw [← hYr] at hzY
    obtain ⟨y, hy, hyz⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hzY))
    rw [← hyz] at hbwd
    rw [realize_injective hbli hbwd]
    exact hy
  · -- the answer of Lemma 18
    rw [assemblyTabF_eq, hInst] at hA
    obtain ⟨hAv, T, hT, -, hTP⟩ := hA3 A hA
    have hshape : A = zeroCosetF n n' ∨ ∃ (C₀ : CosetF n n') (Ds : List (CosetF n n')),
        A = C₀.mergeWith MO Ds ∧ List.ofFn C₀.src = spanBasis HO X := by
      rcases assemblyF_eq_some_src hA with h0 | ⟨C₀, Ds, hAe, hsrc₀⟩
      · exact Or.inl h0
      · refine Or.inr ⟨C₀, Ds, hAe, ?_⟩
        rw [hsrc₀]
        refine spanBasis_eq_of_span_eq (SquareHNFOracle.toHNFOracle O) ?_
        congr 1
        ext x
        exact mem_flatMap_fiberF_iff
    refine ⟨hAv, hshape, fun g hg i => ?_⟩
    have hk : ∀ k, A.src k ∈ spanBasis HO X := by
      intro k
      rcases hshape with h0 | ⟨C₀, Ds, h0, hsrc₀⟩
      · subst h0
        exact Fin.elim0 k
      · subst h0
        show C₀.src k ∈ spanBasis HO X
        rw [← hsrc₀]
        exact List.mem_ofFn.2 ⟨k, rfl⟩
    refine answerHt_mem_span_int_of_realize_mem hbli' (answerHt_realize_image_mem hb hb' hAv hT
      (fun u hu k => ?_) hg i)
    have hu' := hTP hu
    have h1 : realize (srcVec G n') (A.src k) ∈ AddSubgroup.closure
        (((X.map (realize (srcVec G n'))).toFinset : Finset (EuclideanSpace ℝ (Fin (n + n')))) :
          Set (EuclideanSpace ℝ (Fin (n + n')))) := by
      have := realize_mem_latticeOf (srcVec G n') (hk k)
      rwa [latticeOf_spanBasis, latticeOf, ← coe_toFinset_map_realize] at this
    have h2 := answerHt_apply_mem_closure u hu' h1
    have e : AddSubgroup.closure (((X'.map (realize (tgtVec n G'))).toFinset :
        Finset (EuclideanSpace ℝ (Fin (n + n')))) : Set (EuclideanSpace ℝ (Fin (n + n')))) =
        latticeOf (tgtVec n G') X' := by
      rw [coe_toFinset_map_realize]
      rfl
    rw [← e]
    exact h2

end Assembly

/-! ### Sizes and heights of the label coset, of Lemma 18's answers and instances -/

section Sizes

variable {n n' : ℕ} {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle}
  {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The label coset of an executed Step 4 call** (`step4Label_facts` on the label coset itself):
valid, `3 C.d ≤ D` (Eq. (18)), at most `2 n²` generators, `htCoset C ≤ filterHt`. -/
theorem step4LabelCoset_facts (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef)
    (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {k' D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
    {ρ' : ℚ} {W : List (Vec n)} {W' : List (Vec n')}
    (hc : LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W')
    (hlab : LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'
      (step4CoLatticeReq (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')))
    {C : CosetF n n'}
    (hC : step4CoLabel PF G G'
      (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))
      (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (step4CoLatticeReq (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))) = some C) :
    C.Valid G G' ∧ 3 * C.d ≤ D ∧ C.gens.length ≤ 2 * (n * n) ∧
      htCoset C ≤ ShellStepBounds.filterHt SO.c n n' b₀ := by
  unfold step4CoLabel at hC
  obtain ⟨C₀, h₀, hC⟩ := Option.bind_eq_some_iff.1 hC
  obtain ⟨⟨r, gs⟩, hrun, rfl⟩ := Option.map_eq_some_iff.1 hC
  obtain ⟨-, h3d, -, -, hfil⟩ := step4Label_facts hPV hPF hG hG' h2 hGH hGH' hc hbr hlab h₀
  obtain ⟨hv, hgs, hht⟩ := hfil r gs hrun
  exact ⟨hv, h3d, hgs, hht⟩

/-- **The answer of Lemma 18 at an executed Step 4 call**: every answer `A` of `assemblyTabF`
(fuel `C.d`) on the instance `step4AsmTab …` of a nonempty label coset `C` has rank at most `D`,
at most `2 n²` generators (Lemma 17's pruning) and `htCoset A ≤ asmHt` (reference basis
`spanBasis X`, Lemma 8's (20), images in `ℤX'`). -/
theorem step4Asm_out_le (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {k' D : ℕ}
    {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ} {W : List (Vec n)}
    {W' : List (Vec n')}
    (hc : LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W')
    {C : CosetF n n'}
    (hC : step4CoLabel PF G G'
      (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))
      (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (step4CoLatticeReq (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))) = some C)
    {A : CosetF n n'}
    (hA : assemblyTabF BS PF MO (WordRAM.LatticeCoW.hermiteOf O) C.d G G'
      (step4AsmTab G G'
        (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'))
        (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) C) = some A) :
    A.d ≤ D ∧ A.gens.length ≤ 2 * (n * n) ∧ htCoset A ≤ asmHt SO.c n n' b₀ := by
  classical
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  have hf := step4ReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc hbr
  obtain ⟨-, -, -, hA'⟩ := step4Asm_facts hG hG' hc hbr hC rfl
  obtain ⟨hAv, hshape, himg⟩ := hA' A hA
  have hDn := hf.req.le_left
  set H := ShellStepBounds.shellHt SO.c n n' b₀ with hH
  rcases hshape with rfl | ⟨C₀, Ds, rfl, hsrc₀⟩
  · refine ⟨Nat.zero_le _, Nat.zero_le _, htCoset_le_iff.2 ⟨fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun g hg => absurd hg List.not_mem_nil⟩⟩
  · have hd : C₀.d = (spanBasis (WordRAM.LatticeCoW.hermiteOf O) X).length := by
      rw [← hsrc₀, List.length_ofFn]
    have hdD : C₀.d ≤ D := hd ▸ hf.req.span_length
    have hdn : C₀.d ≤ n := hdD.trans hDn
    have hsrcH : ∀ i k, ht (C₀.src i k) ≤ H := fun i k =>
      hf.req.htSpan _ (by rw [← hsrc₀]; exact List.mem_ofFn.2 ⟨i, rfl⟩) k
    have hPD : (C₀.gram G).PosDef := CosetF.posDef_gram hb hbli hAv.linearIndependent
    have hgens := answerHt_length_gens_mergeWith_le MO hAv hPD
    have hlog := answerHt_log_three_pow_le (C₀.d * C₀.d)
    have hdd : C₀.d * C₀.d ≤ n * n := Nat.mul_le_mul hdn hdn
    refine ⟨hdD, by omega, htCoset_le_iff.2 ⟨fun i k => ?_, fun i a => ?_, fun g hg i j => ?_⟩⟩
    · exact (hsrcH i k).trans (by unfold asmHt; rw [← hH]; omega)
    · have h1 := answerHt_ht_rep_le hb' hbli' hAv himg hf.req.htX' hf.req.htG' hf.req.htG hsrcH i a
      have h3 : X'.length * n' * H ≤ blockA n * n' * H :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (hf.req.length_le'.trans (LatticeStepBounds.blockA_mono hDn)))
      unfold asmHt
      rw [← hH]
      omega
    · have := answerHt_ht_gen_le hb hbli hAv hf.req.htG hsrcH hdn (Subgroup.subset_closure hg) i j
      unfold asmHt
      rw [← hH]
      omega

end Sizes

/-! ### The pair cosets of the instances of Lemma 18 -/

section Pairs

variable {n n' : ℕ} {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle}
  {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The requests of an executed Step 4 call are executed calls** one fuel level down: every
suspension of the Step 4 coroutine of an executed shell call with fuel `k' + 1` in the branch
`cut4` (requests answered by `latticeF … k'`, `shellF … k'`) issues an executed call with fuel
`k'` (as in `ShellStepBounds.shell_of_lipExecResume_inr`). -/
theorem step4_suspension_execCall {HO : HermiteOracle} {k' D : ℕ} {X : List (Vec n)} {ρ : ℚ}
    {X' : List (Vec n')} {ρ' : ℚ} {W : List (Vec n)} {W' : List (Vec n')}
    (hc : LipExecCall PF BS MO HO VO GO SO G G' (k' + 1) (.shell D X ρ X' ρ'))
    (hbr : branchF SO HO D G G' X X' ρ ρ' = .cut4 W W') :
    ∀ p ∈ Yield.suspensions (step4Co BS PF MO HO G G').resume
        (Req.answer (latticeF PF BS MO HO VO GO SO G G' k') (shellF PF BS MO HO VO GO SO G G' k'))
        (step4CoFuel HO G G' (D, X, X', W, W'))
        ((step4Co BS PF MO HO G G').start (D, X, X', W, W')),
      LipExecCall PF BS MO HO VO GO SO G G' k' p.1 := by
  intro p hp
  set f := Req.answer (latticeF PF BS MO HO VO GO SO G G' k')
    (shellF PF BS MO HO VO GO SO G G' k') with hf
  refine Machine.ExecCall.child hc ((Machine.mem_execCalls_iff _ _ _ k' _ p.1).2
    ⟨Sum.inr (Sum.inr (Sum.inl p.2)), ?_⟩)
  rw [execSuspensions_lipMachine_shell]
  refine List.mem_map.2 ⟨(p.1, Sum.inr (Sum.inl p.2)), ?_, rfl⟩
  change (p.1, Sum.inr (Sum.inl p.2)) ∈ Yield.suspensions
    (shellCoResume PF HO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G')) f
    (shellCoBoundAt HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') D X ρ X' ρ')
    (shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X' ρ')
  have e : shellCoStart HO GO SO G G' (step4Co BS PF MO HO G G') (step5Co PF MO HO G G') D X ρ X'
      ρ' = Machine.mapYield (fun s => Sum.inr (Sum.inl s))
        ((step4Co BS PF MO HO G G').start (D, X, X', W, W')) := by
    simp only [shellCoStart, hbr]
  have eb : shellCoBoundAt HO SO G G' (step4CoFuel HO G G') (step5CoFuel G G') D X ρ X' ρ' =
      step4CoFuel HO G G' (D, X, X', W, W') := by
    simp only [shellCoBoundAt, hbr]
  rw [e, eb, Machine.suspensions_mapYield (resume := (step4Co BS PF MO HO G G').resume)
    (g := fun s => Sum.inr (Sum.inl s)) (fun _ _ => rfl)]
  exact List.mem_map.2 ⟨p, hp, rfl⟩

/-- A key found by `List.lookup` is in the list with its value. -/
theorem step4_mem_of_lookup_eq_some {α β : Type*} [DecidableEq α] :
    ∀ (l : List (α × β)) (a : α) (v : β), l.lookup a = some v → (a, v) ∈ l
  | [], _, _, h => by simp at h
  | (k, b) :: l, a, v, h => by
    rw [List.lookup_cons] at h
    by_cases hak : a = k
    · subst hak
      simp at h
      subst h
      exact List.mem_cons_self
    · have hne : (a == k) = false := by simpa using hak
      rw [hne] at h
      exact List.mem_cons_of_mem _ (step4_mem_of_lookup_eq_some l a v h)

/-- **The height bound of the pair cosets** of the executed instances of Lemma 18: the answers of
the fiber comparisons (`answerHt`), extended by the centers of the fibers (`≤ 2 shellHt + 1`). -/
def pairHt (c n n' b₀ : ℕ) : ℕ :=
  ShellStepBounds.answerHt c n n' b₀ + (2 * ShellStepBounds.shellHt c n n' b₀ + 1)

/-- **The pair cosets of an executed instance of Lemma 18** (the rows of the completed table, read
by `AsmTab.getC`): every pair coset `C'` read at labels `y`, `z` is `R_D(F_y, F'_{γ z})`, the
answer `C''` of an executed fiber comparison extended by the centers (`centerExtend`); it has rank
at most `D + 1`, at most `(blockA D)² + 2 D²` generators and `htCoset C' ≤ pairHt`. -/
theorem step4Pair_facts (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {k' D : ℕ}
    {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ} {W : List (Vec n)}
    {W' : List (Vec n')}
    (hc : LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W')
    {C : CosetF n n'}
    (hC : step4CoLabel PF G G'
      (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))
      (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (step4CoLatticeReq (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))) = some C)
    {y z : Vec n} {C' : CosetF n n'}
    (h : (step4AsmTab G G'
      (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'))
      (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) C).getC y z =
        some C') :
    C'.d ≤ D + 1 ∧ C'.gens.length ≤ blockA D * blockA D + 2 * (D * D) ∧
      htCoset C' ≤ pairHt SO.c n n' b₀ := by
  classical
  have hf := step4ReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc hbr
  have hn : 1 ≤ n := hf.req.one_le.trans hf.req.le_left
  set HO := WordRAM.LatticeCoW.hermiteOf O with hHO
  set f := Req.answer (latticeF PF BS MO HO VO GO SO G G' k')
    (shellF PF BS MO HO VO GO SO G G' k') with hfd
  set fr := step4CoFrameOf HO G G' (D, X, X', W, W') with hfr
  set H := ShellStepBounds.shellHt SO.c n n' b₀ with hH
  change (((step4Tbl G G' f fr).lookup (y, (linApplyF C.src C.rep z).getD 0)).getD none) =
    some C' at h
  rcases hl : (step4Tbl G G' f fr).lookup (y, (linApplyF C.src C.rep z).getD 0) with _ | e
  · rw [hl] at h
    simp at h
  rw [hl] at h
  simp only [Option.getD_some] at h
  subst h
  obtain ⟨p, hp, hpe⟩ := List.mem_map.1 (step4_mem_of_lookup_eq_some _ _ _ hl)
  unfold step4Row at hpe
  simp only [Prod.mk.injEq] at hpe
  obtain ⟨hpq, hrD⟩ := hpe
  -- the row is `R_D` of the two fibers, through the shell request of the pair
  have hy : p.1 ∈ labelsF G fr.Eb fr.X := by
    obtain ⟨y₀, hy₀, hm⟩ := List.mem_flatMap.1 hp
    obtain ⟨y₁, -, rfl⟩ := List.mem_map.1 hm
    exact hy₀
  unfold rD at hrD
  split_ifs at hrD with hlen hform
  obtain ⟨C'', hC'', hCe⟩ := Option.map_eq_some_iff.1 hrD
  have htest : step4CoTest G G' fr p = true :=
    (step4CoTest_eq_true_iff G G' fr p).2 ⟨not_not.1 hlen, not_not.1 hform⟩
  obtain ⟨s, hs⟩ := shellReq_mem_suspensions BS PF MO HO G G' f (D, X, X', W, W') hC hp htest
  have hex := step4_suspension_execCall hc hbr _ hs
  have hans := lipAnswerBounds_of_lipExecCall PF BS MO VO GO SO (SquareHNFOracle.toHNFOracle O)
    hPF hG hG' h2 hGH hGH' hex (C := C'') hC''
  have hht := htCoset_le_of_lipAnswerBounds hans hn
  obtain ⟨-, -, -, hdD, -, -, -, hg⟩ := hans
  have hfrD : fr.D = D := rfl
  rw [hfrD] at hdD hg
  -- the centers of the fibers
  have hctr : ∀ {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {F : List (Vec m)}, F ≠ [] →
      (∀ x ∈ F, ∀ k, ht (x k) ≤ H) → (∀ x ∈ centeredF M F, ∀ k, ht (x k) ≤ H) →
      ∀ k, ht (centerF M F k) ≤ 2 * H + 1 := by
    intro m M F hne hF hcF k
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil F hne
    have hxc : x - centerF M F ∈ centeredF M F := List.mem_map_of_mem hx
    have e : centerF M F k = x k - (x - centerF M F) k := by simp [Pi.sub_apply]
    rw [e]
    have := ht_sub_le (x k) ((x - centerF M F) k)
    have h₁ := hF x hx k
    have h₂ := hcF _ hxc k
    omega
  have hne : fiberF G fr.Eb fr.X p.1 ≠ [] := by
    obtain ⟨x, hx, hxy⟩ := exists_of_mem_labelsF hy
    exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true hxy⟩)
  have hlen' : (fiberF G fr.Eb fr.X p.1).length = (fiberF G' fr.Eb' fr.X' p.2).length :=
    not_not.1 hlen
  have hne' : fiberF G' fr.Eb' fr.X' p.2 ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hlen'
    exact hne (List.eq_nil_of_length_eq_zero hlen')
  have ho := hctr hne (hf.htFib p.1) (hf.htCen p.1)
  have ho' := hctr hne' (hf.htFib' p.2) (hf.htCen' p.2)
  have hAP : ShellStepBounds.answerHt SO.c n n' b₀ ≤ pairHt SO.c n n' b₀ := by
    unfold pairHt
    omega
  have hHP : 2 * H + 1 ≤ pairHt SO.c n n' b₀ := by
    unfold pairHt
    omega
  have hP2 : 2 ≤ pairHt SO.c n n' b₀ := hf.two_le.trans (by unfold pairHt; omega)
  rw [← hCe]
  by_cases h0 : centerF G (fiberF G fr.Eb fr.X p.1) = 0
  · have e : centerExtend C'' (centerF G (fiberF G fr.Eb fr.X p.1))
        (centerF G' (fiberF G' fr.Eb' fr.X' p.2)) = C'' := by
      unfold centerExtend
      rw [ite_eq_left h0]
    rw [e]
    exact ⟨by omega, hg, hht.trans hAP⟩
  · have e : centerExtend C'' (centerF G (fiberF G fr.Eb fr.X p.1))
        (centerF G' (fiberF G' fr.Eb' fr.X' p.2)) = C''.prod (lineCosetF
          (centerF G (fiberF G fr.Eb fr.X p.1)) (centerF G' (fiberF G' fr.Eb' fr.X' p.2))) := by
      unfold centerExtend
      rw [ite_eq_right h0]
    rw [e]
    refine ⟨by show C''.d + 1 ≤ D + 1; omega, ?_, ?_⟩
    · have hl : (C''.prod (lineCosetF (centerF G (fiberF G fr.Eb fr.X p.1))
          (centerF G' (fiberF G' fr.Eb' fr.X' p.2)))).gens.length = C''.gens.length := by
        simp [CosetF.prod]
      rw [hl]
      exact hg
    · refine LatticeStepBounds.htCoset_prod_le (hht.trans hAP) ?_ hP2
      exact htCoset_le_iff.2 ⟨fun _ k => (ho k).trans hHP, fun _ k => (ho' k).trans hHP,
        fun g hg => absurd hg List.not_mem_nil⟩

end Pairs

/-! ### The instances of Lemma 18 that occur -/

/-- **The instances `(d, T)` of Lemma 18 that occur** in the executed recursion of `lipF` (the
arguments of the assembly code `K.A` in the last phase of Step 4): an executed shell call
`Shell_D(X, X')` with fuel `k' + 1` in the branch `cut4 W W'`, whose label lattice request is an
executed call with fuel `k'`, with a nonempty label coset `C` (for the answers of `latticeF … k'`,
`shellF … k'`), the fuel `d = C.d` and the first-order instance `T = step4AsmTab …` of the
completed table. -/
def Step4AsmOccurs {n n' : ℕ} (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (O : SquareHNFOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (d : ℕ) (T : AsmTab n n') :
    Prop :=
  ∃ (k' D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ) (W : List (Vec n))
    (W' : List (Vec n')) (C : CosetF n n'),
    LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ') ∧
    branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W' ∧
    LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'
      (step4CoLatticeReq (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) ∧
    step4CoLabel PF G G' (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))
      (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (step4CoLatticeReq (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))) = some C ∧
    d = C.d ∧
    T = step4AsmTab G G'
      (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'))
      (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) C

/-- **The sizes and heights of an instance of Lemma 18 that occurs** (for the bound `BA` of the
assembly code; `asmCoNodes_le` applies with `LabelsOK`, `PiecesOK`, `T.w ≤ d` and
`1 ≤ |T.pts.dedup|`): block rank `D ≤ n`, label dimension `T.w = d` with `3 T.w ≤ D` (Eq. (18)),
at most `blockA D` points, labels and points per piece, entries of the labels and pieces of height
at most `H`, of the label basis and generators at most `FH`, at most `2 n²` generators, and pair
cosets of rank at most `D + 1` with at most `(blockA D)² + 2 D²` generators and entries of height at
most `PH`. -/
structure Step4TabFacts {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (H FH PH D d : ℕ)
    (T : AsmTab n n') : Prop where
  /-- The label dimension is the fuel. -/
  w_eq : T.w = d
  /-- Eq. (18): the label dimension is at most a third of the block rank. -/
  three_mul_w_le : 3 * T.w ≤ D
  /-- The block rank is positive. -/
  one_le_D : 1 ≤ D
  /-- The block rank is at most `n`. -/
  D_le : D ≤ n
  /-- Valid label data. -/
  labelsOK : T.toInst.LabelsOK G
  /-- Nonempty pairwise disjoint pieces. -/
  piecesOK : T.toInst.PiecesOK
  /-- At least one point. -/
  pts_pos : 1 ≤ T.pts.dedup.length
  /-- At most `blockA D` points. -/
  pts_le : T.pts.dedup.length ≤ blockA D
  /-- At most `blockA D` source labels. -/
  Y_length : T.Y.length ≤ blockA D
  /-- At most `blockA D` target labels. -/
  Z_length : T.Z.length ≤ blockA D
  /-- The entries of the source labels. -/
  htY : ∀ y ∈ T.Y, ∀ k, ht (y k) ≤ H
  /-- The entries of the target labels (among the source labels). -/
  htZ : ∀ z ∈ T.Z, ∀ k, ht (z k) ≤ H
  /-- The entries of the source pieces. -/
  htP : ∀ y, ∀ x ∈ T.getP y, ∀ k, ht (x k) ≤ H
  /-- The entries of the target pieces. -/
  htP' : ∀ z, ∀ x ∈ T.getP' z, ∀ k, ht (x k) ≤ H
  /-- The sizes of the source pieces. -/
  P_length : ∀ y, (T.getP y).length ≤ blockA D
  /-- The sizes of the target pieces. -/
  P'_length : ∀ z, (T.getP' z).length ≤ blockA D
  /-- The entries of the label basis. -/
  htBasis : ∀ i k, ht (T.basis i k) ≤ FH
  /-- The entries of the generators. -/
  htGens : ∀ g ∈ T.gens, ∀ i j, ht (g.1 i j : ℚ) ≤ FH
  /-- At most `2 n²` generators. -/
  gens_length : T.gens.length ≤ 2 * (n * n)
  /-- The pair cosets: rank at most `D + 1`, at most `(blockA D)² + 2 D²` generators, entries of
  height at most `PH`. -/
  pairOK : ∀ (y z : Vec n) (C' : CosetF n n'), T.getC y z = some C' →
    C'.d ≤ D + 1 ∧ C'.gens.length ≤ blockA D * blockA D + 2 * (D * D) ∧ htCoset C' ≤ PH

section Occurs

variable {n n' : ℕ} {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle}
  {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The instances of Lemma 18 that occur meet `Step4TabFacts`** at the heights `shellHt` (labels
and pieces), `filterHt` (label basis and generators) and `pairHt` (pair cosets), for positive
definite `G`, `G'` with entries of height at most `b₀ ≥ 2` and a point filter with valid pruned
outputs. -/
theorem step4TabFacts_of_occurs (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef)
    (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {d : ℕ} {T : AsmTab n n'}
    (h : Step4AsmOccurs PF BS MO O VO GO SO G G' d T) :
    ∃ D, Step4TabFacts G (ShellStepBounds.shellHt SO.c n n' b₀)
      (ShellStepBounds.filterHt SO.c n n' b₀) (pairHt SO.c n n' b₀) D d T := by
  obtain ⟨k', D, X, ρ, X', ρ', W, W', C, hc, hbr, hlab, hC, rfl, rfl⟩ := h
  have hf := step4ReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc hbr
  obtain ⟨-, h3d, hCg, hCht⟩ := step4LabelCoset_facts hPV hPF hG hG' h2 hGH hGH' hc hbr hlab hC
  obtain ⟨hLOK, hPOK, hZY, -⟩ := step4Asm_facts hG hG' hc hbr hC rfl
  set HO := WordRAM.LatticeCoW.hermiteOf O with hHO
  set Eb := smallSideF HO G X W with hEb
  set Eb' := smallSideF HO G' X' W' with hEb'
  set f := Req.answer (latticeF PF BS MO HO VO GO SO G G' k')
    (shellF PF BS MO HO VO GO SO G G' k') with hfd
  set fr := step4CoFrameOf HO G G' (D, X, X', W, W') with hfr
  have hP : (step4AsmTab G G' f fr C).getP = fiberF G Eb X :=
    congrArg AsmInst.P (step4CoInst_eq_toInst G G' X X' Eb Eb' C (step4Tbl G G' f fr)).symm
  have hP' : (step4AsmTab G G' f fr C).getP' = fun z => fiberF G' Eb' X' (step4FwdF C z) :=
    congrArg AsmInst.P' (step4CoInst_eq_toInst G G' X X' Eb Eb' C (step4Tbl G G' f fr)).symm
  have hpts : ∀ x, x ∈ (step4AsmTab G G' f fr C).pts ↔ x ∈ X := by
    intro x
    show x ∈ (labelsF G Eb X).flatMap (step4AsmTab G G' f fr C).getP ↔ x ∈ X
    rw [hP]
    exact mem_flatMap_fiberF_iff
  have hne : branchF SO HO D G G' X X' ρ ρ' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF SO HO D G G' X X' ρ ρ').IsLeaf := by
    rw [hbr]
    exact id
  have hp := branchTestsPass_of_branchF hne hnl
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ X :=
    List.exists_mem_of_length_pos (by have := hp.one_lt_length; omega)
  have hXA := hf.req.length_le
  have hX'A := hf.req.length_le'
  refine ⟨D, {
    w_eq := rfl
    three_mul_w_le := h3d
    one_le_D := hf.req.one_le
    D_le := hf.req.le_left
    labelsOK := hLOK
    piecesOK := hPOK
    pts_pos := List.length_pos_of_mem (List.mem_dedup.2 ((hpts x₀).2 hx₀))
    pts_le := (((List.nodup_dedup _).subperm fun x hx =>
      (hpts x).1 (List.mem_dedup.1 hx)).length_le).trans hXA
    Y_length := hf.labels_length
    Z_length := by
      show ((labelsF G' Eb' X').map (step4BwdF C)).length ≤ blockA D
      rw [List.length_map]
      exact hf.labels_length'
    htY := hf.htY
    htZ := fun z hz k => hf.htY z (hZY z hz) k
    htP := fun y x hx k => by
      rw [hP] at hx
      exact hf.htFib y x hx k
    htP' := fun z x hx k => by
      rw [hP'] at hx
      exact hf.htFib' _ x hx k
    P_length := fun y => by
      rw [hP]
      exact (length_fiberF_le _ _ _ _).trans hXA
    P'_length := fun z => by
      rw [hP']
      exact (length_fiberF_le _ _ _ _).trans hX'A
    htBasis := (htCoset_le_iff.1 hCht).1
    htGens := (htCoset_le_iff.1 hCht).2.2
    gens_length := hCg
    pairOK := fun _ _ _ hyz => step4Pair_facts hPF hG hG' h2 hGH hGH' hc hbr hC hyz }⟩

/-- **Lemma 18's call count at the instances that occur** (`asmCoNodes_le` with
`step4TabFacts_of_occurs`): the assembly machine started on an instance `(d, T)` that occurs, with
fuel `d + 1`, executes at most `2^{3(c+2) T.w} (blockA n)²` invocations of Lemma 18 (`c = BS.c`),
and `3 T.w ≤ n` (Eq. (18)). -/
theorem asmCoNodes_le_of_occurs (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef)
    (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {d : ℕ} {T : AsmTab n n'}
    (h : Step4AsmOccurs PF BS MO O VO GO SO G G' d T) :
    asmCoNodes BS PF MO (WordRAM.LatticeCoW.hermiteOf O) G G' (d + 1) T ≤
        2 ^ (3 * (BS.c + 2) * T.w) * blockA n ^ 2 ∧ 3 * T.w ≤ n := by
  obtain ⟨D, hT⟩ := step4TabFacts_of_occurs hPV hPF hG hG' h2 hGH hGH' h
  have hN := asmCoNodes_le BS PF MO (WordRAM.LatticeCoW.hermiteOf O) G'
    (isRationalForm_pairForm hG hG') (inner_srcVec (n' := n') hG)
    (fun i => srcVec_mem_pairForm i) (linearIndependent_srcVec (n' := n') hG) hT.w_eq.le
    hT.labelsOK hT.piecesOK hT.pts_pos
  have hpts : T.pts.dedup.length ^ 2 ≤ blockA n ^ 2 :=
    Nat.pow_le_pow_left (hT.pts_le.trans (LatticeStepBounds.blockA_mono hT.D_le)) 2
  exact ⟨hN.trans (Nat.mul_le_mul_left _ hpts), hT.three_mul_w_le.trans hT.D_le⟩

end Occurs

end Step4Bounds

end SingleExponentialLIP
