import SingleExponentialLIP.Cost.AsmBounds5

/-!
# Lemma 18 at Level F: the root of the executed recursion

The executed recursion of the assembly of indexed point sets (Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2) starts at an instance
`(d, T₀)` that occurs in Step 4 (`Step4Bounds.Step4AsmOccurs`): the first-order instance of the
completed table of fiber comparisons of an executed Step 4 call `Shell_D(X, X')` with label coset
`C` (Corollary 2). This module proves that `T₀` meets the invariant `AsmInv` at depth `0` with root
points `X`, `X'` and the uniform bounds of the final theorem, and builds the context `AsmCtx`.

* `step4AsmTab_matches`: `T₀` realizes a Layer-2 instance, and `γ (γ⁻¹ y') = y'` on the target
  labels (the core of `step4Asm_facts`, whose matching is not exported).
* `step4Tbl_rows_bounded`: every row of the completed table of fiber comparisons (not only the rows
  read by `getC`) is a coset of rank at most `D + 1` with at most `(blockA D)² + 2 D²` generators and
  height at most `pairHt` (the argument of `step4Pair_facts`, for all rows).
* `asmRootHt`, **`asmBd`** (the uniform bounds of the final theorem), **`asmCtx_of_occurs`**,
  **`asmInv_root`**.
-/

namespace SingleExponentialLIP.AsmBounds

open scoped RealInnerProductSpace
open Algorithm Submodule WordRAM.AsmBounds Step4Bounds

variable {n n' : ℕ} {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle}
  {O : SquareHNFOracle} {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-! ### The root matching -/

/-- **The root instance realizes a Layer-2 instance** (Corollary 2 with Lemma 18 at an executed
Step 4 call, as in `step4Asm_facts`), and the representative of the label coset inverts its inverse
on the target labels. -/
theorem step4AsmTab_matches (hG : G.PosDef) (hG' : G'.PosDef) {k' D : ℕ} {X : List (Vec n)}
    {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ} {W : List (Vec n)} {W' : List (Vec n')}
    (hc : LipExecCall PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (WordRAM.LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W')
    {C : CosetF n n'}
    (hC : step4CoLabel PF G G'
      (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))
      (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (step4CoLatticeReq (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))) = some C) :
    (∃ J : IndexedPoints (EuclideanSpace ℝ (Fin (n + n'))),
      (step4AsmTab G G'
        (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'))
        (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) C).toInst.Matches
        (srcVec G n') (tgtVec n G') G G' J) ∧
      ∀ y' ∈ labelsF G' (smallSideF (WordRAM.LatticeCoW.hermiteOf O) G' X' W') X',
        step4FwdF C (step4BwdF C y') = y' := by
  classical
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
  have hM := step4InstF_matches hbli hbli' S hπ hπ' (a.congr hV.symm hV'.symm) hγ hsrc hrep hY'
    hfib
  have hfwd := step4FwdF_step4BwdF_of_labelCoset PF HO hb hb' hbli hbli' hL hCY
  have hInst : (step4AsmTab G G' f (step4CoFrameOf HO G G' (D, X, X', W, W')) C).toInst =
      step4InstF S G G' X X' Eb Eb' C :=
    (step4InstF_eq_toInst S G G' X X' Eb Eb' C).symm
  refine ⟨?_, hfwd⟩
  rw [hInst]
  exact ⟨_, hM⟩

/-! ### The rows of the table of fiber comparisons -/

/-- **Every row of the completed table of fiber comparisons** of an executed Step 4 call with a
nonempty label coset is `none` or a coset of rank at most `D + 1`, with at most
`(blockA D)² + 2 D²` generators and height at most `pairHt` (the argument of `step4Pair_facts`, for
all rows rather than the rows read by `getC`). -/
theorem step4Tbl_rows_bounded (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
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
    {e : (Vec n × Vec n') × Option (CosetF n n')}
    (he : e ∈ step4Tbl G G'
      (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'))
      (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')))
    {C' : CosetF n n'} (heC : e.2 = some C') :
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
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  have hrD : rD (centeredSolverF (shellOfAnswer f) G G' fr.D) G G' (fiberF G fr.Eb fr.X p.1)
      (fiberF G' fr.Eb' fr.X' p.2) = some C' := heC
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

/-! ### The uniform bounds of the final theorem -/

/-- **The root height of the recursion**: the shell data (`shellHt`), the label coset (`filterHt`),
the pair cosets (`pairHt`) and the answers (`asmAnsHt` at `blockA n` points of height `shellHt`). -/
def asmRootHt (c n n' b₀ : ℕ) : ℕ :=
  max (max (ShellStepBounds.shellHt c n n' b₀) (ShellStepBounds.filterHt c n n' b₀))
    (max (pairHt c n n' b₀) (asmAnsHt n n' (blockA n) (ShellStepBounds.shellHt c n n' b₀)))

/-- **The uniform bounds of the assembly** for dimension `n`, Lemma 16's constants `cS`
(`BSBounded`) and `cR` (transversals), and the root height `h₀`: label dimensions `≤ n`, `blockA n`
labels and points, `2 ⌊log₂ n²⌋ + 2` pending maps, `2 n² + cS (n + 1)^cS` generators, `2^{cR n}`
transversal elements, heights `asmLvlHt cS n h₀ ⌊log₂ n²⌋`, cosets of rank `≤ n + 1` with at most
`(blockA n)² + 2 n²` generators. -/
def asmBd (cS cR n h₀ : ℕ) : AsmBd where
  W := n
  A := blockA n
  K := 2 * asmDepth n + 2
  NG := 2 * (n * n) + cS * (n + 1) ^ cS
  NR := 2 ^ (cR * n)
  H := asmLvlHt cS n h₀ (asmDepth n)
  CD := n + 1
  CG := blockA n * blockA n + 2 * (n * n)

/-- The uniform bounds meet their requirements. -/
theorem asmBdOK_asmBd (cS cR n h₀ : ℕ) :
    AsmBdOK n cS cR (blockA n) (asmDepth n) h₀ (asmBd cS cR n h₀) where
  W_le := le_rfl
  A_le := le_rfl
  K_le := le_rfl
  NG₀_le := Nat.le_add_right _ _
  NG_le := Nat.le_add_left _ _
  NR_le := le_rfl
  CD_le := le_rfl
  CG_le := le_rfl
  H_le := le_rfl

/-- `(l.map fun _ => 1).sum = l.length`. -/
theorem asm_sum_map_one {α : Type*} (l : List α) : (l.map fun _ => (1 : ℕ)).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]

/-- **The fibers partition the points** (with multiplicity): `Σ_{y ∈ labels} |F_y| = |X|`. -/
theorem length_flatMap_fiberF {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (Eb L : List (Vec m)) :
    ((labelsF M Eb L).flatMap (fiberF M Eb L)).length = L.length := by
  rw [length_flatMap_eq_sum]
  have e : ∀ y, (fiberF M Eb L y).length =
      ((L.filter fun x => projF M Eb x = y).map fun _ => (1 : ℕ)).sum := fun y =>
    (asm_sum_map_one _).symm
  simp only [e]
  unfold labelsF
  rw [sum_map_filter_dedup (projF M Eb) (fun _ => (1 : ℕ)) L, asm_sum_map_one]

/-- **The context of the executed recursion from an instance that occurs**, with the root points
`X`, `X'` of the Step 4 call, the root label dimension `C.d`, and the uniform bounds `asmBd`. -/
theorem asmCtx_of_occurs (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef)
    {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀)
    {cS : ℕ} (hBS : BSBounded BS cS) {k' D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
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
    AsmCtx BS G G' X X' C.d cS (blockA n) (asmDepth n) (ShellStepBounds.shellHt SO.c n n' b₀)
      (asmRootHt SO.c n n' b₀) (asmBd cS BS.c n (asmRootHt SO.c n n' b₀)) := by
  have hf := step4ReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc hbr
  obtain ⟨-, h3d, -, -⟩ := step4LabelCoset_facts hPV hPF hG hG' h2 hGH hGH' hc hbr hlab hC
  have hDn := hf.req.le_left
  have hAn : blockA D ≤ blockA n := LatticeStepBounds.blockA_mono hDn
  exact {
    posDef := hG
    posDef' := hG'
    one_le := hf.req.one_le.trans hDn
    w₀_le := by omega
    dmax_eq := rfl
    X₀_len := hf.req.length_le.trans hAn
    X'₀_len := hf.req.length_le'.trans hAn
    htG := hf.req.htG
    htG' := hf.req.htG'
    htX₀ := hf.req.htX
    htX'₀ := hf.req.htX'
    Hpt_le := (le_max_left _ _).trans (le_max_left _ _)
    ans_le := (le_max_right _ _).trans (le_max_right _ _)
    bs := hBS
    bd := asmBdOK_asmBd cS BS.c n _ }

/-- **The root of the executed recursion meets the invariant** at depth `0`: the instance
`step4AsmTab …` of an executed Step 4 call with a nonempty label coset `C`, with root points `X`,
`X'`, root label dimension `C.d`, depth bounds `asmLvlHt cS n (asmRootHt …)` and the uniform bounds
`asmBd`. -/
theorem asmInv_root (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef)
    {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀)
    (cS : ℕ) {k' D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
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
    AsmInv G G' X X' C.d (asmLvlHt cS n (asmRootHt SO.c n n' b₀))
      (asmBd cS BS.c n (asmRootHt SO.c n n' b₀)) 0
      (step4AsmTab G G'
        (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'))
        (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) C) := by
  classical
  have hf := step4ReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc hbr
  obtain ⟨-, h3d, hCg, hCht⟩ := step4LabelCoset_facts hPV hPF hG hG' h2 hGH hGH' hc hbr hlab hC
  obtain ⟨hLOK, hPOK, hZY, -⟩ := step4Asm_facts hG hG' hc hbr hC rfl
  obtain ⟨hM, hfwd⟩ := step4AsmTab_matches hG hG' hc hbr hC
  set HO := WordRAM.LatticeCoW.hermiteOf O with hHO
  set Eb := smallSideF HO G X W with hEb
  set Eb' := smallSideF HO G' X' W' with hEb'
  set f := Req.answer (latticeF PF BS MO HO VO GO SO G G' k')
    (shellF PF BS MO HO VO GO SO G G' k') with hfd
  set fr := step4CoFrameOf HO G G' (D, X, X', W, W') with hfr
  set h₀ := asmRootHt SO.c n n' b₀ with hh₀
  set B := asmBd cS BS.c n h₀ with hB
  set H := ShellStepBounds.shellHt SO.c n n' b₀ with hH
  have hDn := hf.req.le_left
  have hn : 1 ≤ n := hf.req.one_le.trans hDn
  have hAn : blockA D ≤ blockA n := LatticeStepBounds.blockA_mono hDn
  have hH₀ : h₀ ≤ B.H := le_asmLvlHt hn h₀ _
  have hHh : H ≤ h₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hFh : ShellStepBounds.filterHt SO.c n n' b₀ ≤ h₀ :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hPh : pairHt SO.c n n' b₀ ≤ h₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hP : (step4AsmTab G G' f fr C).getP = fiberF G Eb X :=
    congrArg AsmInst.P (step4CoInst_eq_toInst G G' X X' Eb Eb' C (step4Tbl G G' f fr)).symm
  have hP' : (step4AsmTab G G' f fr C).getP' = fun z => fiberF G' Eb' X' (step4FwdF C z) :=
    congrArg AsmInst.P' (step4CoInst_eq_toInst G G' X X' Eb Eb' C (step4Tbl G G' f fr)).symm
  have hpts : (step4AsmTab G G' f fr C).pts = (labelsF G Eb X).flatMap (fiberF G Eb X) := by
    show (labelsF G Eb X).flatMap (step4AsmTab G G' f fr C).getP = _
    rw [hP]
  have hpts' : (step4AsmTab G G' f fr C).pts' = (labelsF G' Eb' X').flatMap (fiberF G' Eb' X') := by
    show ((labelsF G' Eb' X').map (step4BwdF C)).flatMap (step4AsmTab G G' f fr C).getP' = _
    rw [hP', List.flatMap_map]
    exact List.flatMap_congr fun y' hy' => by rw [hfwd y' hy']
  have hLH : ∀ y ∈ labelsF G Eb X, VecB B y := fun y hy k =>
    ((hf.htY y hy k).trans hHh).trans hH₀
  have hLH' : ∀ y ∈ labelsF G' Eb' X', VecB B y := fun y hy k =>
    ((hf.htY' y hy k).trans hHh).trans hH₀
  have hXH : ∀ x ∈ X, VecB B x := fun x hx k => ((hf.req.htX x hx k).trans hHh).trans hH₀
  have hX'H : ∀ x ∈ X', VecB B x := fun x hx k => ((hf.req.htX' x hx k).trans hHh).trans hH₀
  have hCsrc : ∀ i, VecB B (C.src i) := fun i k =>
    (((htCoset_le_iff.1 hCht).1 i k).trans hFh).trans hH₀
  have hCrep : ∀ i, VecB B (C.rep i) := fun i k =>
    (((htCoset_le_iff.1 hCht).2.1 i k).trans hFh).trans hH₀
  have hdn : C.d ≤ n := by omega
  have hYlen : (labelsF G Eb X).length ≤ blockA n := hf.labels_length.trans hAn
  have hY'len : (labelsF G' Eb' X').length ≤ blockA n := hf.labels_length'.trans hAn
  have hpiece : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (E L : List (Vec m)),
      (labelsF M E L).length ≤ blockA n → L.length ≤ blockA n → (∀ y ∈ labelsF M E L, VecB B y) →
      (∀ x ∈ L, VecB B x) →
      PieceTabB B ((labelsF M E L).map fun y => (y, fiberF M E L y)) := by
    intro m M E L hl hL hy hx
    refine ⟨by rw [List.length_map]; exact hl, fun e he => ?_⟩
    obtain ⟨y, hyL, rfl⟩ := List.mem_map.1 he
    exact ⟨hy y hyL, (length_fiberF_le _ _ _ _).trans hL,
      fun x hx' => hx x (mem_of_mem_fiberF hx')⟩
  have hrows : PairRowsB B (step4Tbl G G' f fr) := by
    refine ⟨?_, fun e he => ?_⟩
    · rw [length_step4Tbl, length_step4CoPairs]
      exact Nat.mul_le_mul hYlen hY'len
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      obtain ⟨y, hy, hpm⟩ := List.mem_flatMap.1 hp
      obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hpm
      refine ⟨hLH y hy, hLH' y' hy', fun C' hC' => ?_⟩
      obtain ⟨h₁, h₂, h₃⟩ := step4Tbl_rows_bounded hPF hG hG' h2 hGH hGH' hc hbr hC he hC'
      refine ⟨by show C'.d ≤ n + 1; omega, ?_, h₃.trans (hPh.trans hH₀)⟩
      show C'.gens.length ≤ blockA n * blockA n + 2 * (n * n)
      have : blockA D * blockA D + 2 * (D * D) ≤ blockA n * blockA n + 2 * (n * n) :=
        Nat.add_le_add (Nat.mul_le_mul hAn hAn) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hDn hDn))
      omega
  refine ⟨le_rfl, by rw [pow_zero, pow_zero, one_mul, one_mul]; exact le_rfl, fun h => absurd rfl h, hLOK, hPOK, hM, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _, Nat.zero_le _⟩
  · intro x hx
    rw [hpts] at hx
    obtain ⟨y, -, hxy⟩ := List.mem_flatMap.1 hx
    exact mem_of_mem_fiberF hxy
  · intro x hx
    rw [hpts'] at hx
    obtain ⟨y, -, hxy⟩ := List.mem_flatMap.1 hx
    exact mem_of_mem_fiberF hxy
  · rw [hpts, length_flatMap_fiberF]
  · rw [hpts', length_flatMap_fiberF]
  · exact fun i k => (((htCoset_le_iff.1 hCht).1 i k).trans hFh).trans (le_asmLvlHt hn h₀ 0)
  · exact fun y hy k => ((hf.htY y hy k).trans hHh).trans (le_asmLvlHt hn h₀ 0)
  · intro z hz k
    exact ((hf.htY z (hZY z hz) k).trans hHh).trans (le_asmLvlHt hn h₀ 0)
  · exact {
      w_le := hdn
      basis := hCsrc
      gens_len := hCg.trans (Nat.le_add_right _ _)
      gens := fun g hg i l => (((htCoset_le_iff.1 hCht).2.2 g hg i l).trans hFh).trans hH₀
      Y_len := hYlen
      Y := hLH
      Z_len := by
        show ((labelsF G' Eb' X').map (step4BwdF C)).length ≤ blockA n
        rw [List.length_map]
        exact hY'len
      Z := fun z hz => hLH z (hZY z hz)
      P := hpiece G Eb X hYlen (hf.req.length_le.trans hAn) hLH hXH
      P' := ⟨hdn, hCsrc, hCrep,
        hpiece G' Eb' X' hY'len (hf.req.length_le'.trans hAn) hLH' hX'H⟩
      C := ⟨hdn, hCsrc, hCrep, hrows⟩
      keysY := ⟨Nat.zero_le _, fun k hk => absurd hk List.not_mem_nil⟩
      keysZ := ⟨Nat.zero_le _, fun k hk => absurd hk List.not_mem_nil⟩ }

end SingleExponentialLIP.AsmBounds
