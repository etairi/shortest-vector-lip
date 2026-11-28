import SingleExponentialLIP.Cost.Step5Heights

/-!
# The internal cosets of an executed Step 5 call (Level F; Eq. (16), Lemmas 4, 5)

The hypotheses `Step5CosetHts` (`Cost/Step5Bounds3.lean`) and `Step5TableHts`
(`Cost/Step5Bounds4.lean`) of the Step 5 bounds of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors* (§3.3, "Spanning stars") are uniform bounds on the internal
cosets of the executed Step 5 calls of `lipF`. This module proves the correctness facts behind
them and the bounds of the gluings (`GlueHts`, through `glueHts_of_pieceOK` of
`Cost/Step5Heights.lean`).

## Main results

* `stars_basic`: the standing facts of an executed Step 5 call (Proposition 2's invariants,
  `ρ² = rho2 = rho2'`, equal thresholds).
* `stars_level_computes`: the level comparisons are executed calls with fuel `k'`, and their
  answers compute the transporters of the centered levels (Proposition 2).
* `step5CoSolver_eq_some`: the finite solver read off the stored answers returns only answers of
  level comparisons, so every comparison `R_D` of the table that returns a coset (whatever the
  level test of its pair) uses the answer of an executed call.
* **`stars_tablePiece`**: the pieces of every `M_{z,z'}` (the pivot line and the comparisons
  `R_D(F_{z,a}, F'_{z',a})`, Lemma 4) are correct pieces, of rank at most `n`, with at most
  `4^{n+1} + 2 n²` generators and height at most `tablePieceHt = answerHt + 2 shellHt + 1`.
* `lookupCosetF_step5Table`: the stored cosets `M_{z,w}` are the gluings of these pieces (when the
  level test passes, Eq. (16)).
* **`stars_tableHts`**: `GlueHts` for the gluing of the pieces of every `M_{z,z'}`.
* `stars_tuple_optRealizes`, `stars_tuplePiece`: the stored cosets realize (16)
  (`optRealizes_starCosetF`), so they are correct pieces for the stars.
* **`stars_glueHts`**: `GlueHts` for the named gluing `G_w` of every candidate tuple (the field
  `glue` of `Step5CallHts`).
* `stars_lattice_lipExecCall`: the star lattice request of a tuple with a nonempty named gluing is
  an executed call (`step5Co_callsOf_eq`).
-/

namespace SingleExponentialLIP.WordRAM.Step5Heights

open scoped RealInnerProductSpace Matrix
open Algorithm Submodule SingleExponentialLIP.ShellStepBounds
  SingleExponentialLIP.WordRAM.Step5Bounds

variable {n n' : ℕ}

/-! ### The finite solver of the stored answers -/

/-- **The finite solver read off the stored answers returns only answers of level
comparisons**: a nonempty value at `(Y, Y')` is the answer to the shell request of a level
comparison `q` whose arguments are `(Y, Y')`. -/
theorem step5CoSolver_eq_some {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {fr : Step5CoFrame n n'} {f : Req n n' → Ans n n'} {Y : List (Vec n)} {Y' : List (Vec n')}
    {C : CosetF n n'} (h : step5CoSolver (step5Answers G G' fr f) Y Y' = some C) :
    ∃ q ∈ step5CoTriples G G' fr,
      step5SolverArgsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs q = (Y, Y') ∧
        f (step5CoShellReq G G' fr q) = some C := by
  unfold step5CoSolver at h
  rcases hl : (step5Answers G G' fr f).lookup (Y, Y') with _ | o
  · rw [hl] at h
    simp at h
  · rw [hl, Option.getD_some] at h
    subst h
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hl
    have hmem : ((Y, Y'), some C) ∈ step5Answers G G' fr f := by
      rw [e]
      simp
    obtain ⟨q, hq, he⟩ := mem_step5Answers hmem
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact ⟨q, hq, h1.symm, h2.symm⟩

/-! ### Executed Step 5 calls -/

section Exec

variable {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle} {O : SquareHNFOracle}
  {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The standing facts of an executed Step 5 call** `Shell_D(X, X')` (fuel `k' + 1`, branch
`stars`): the invariants of the call (Proposition 2's hypotheses, `ExecCallOK`), `ρ² = rho2 =
rho2'` for `ρ = √rho2`, and equal thresholds `s_h(X) = s_h(X')` (the tests of Step 1). -/
theorem stars_basic (hG : G.PosDef) (hG' : G'.PosDef) {k' D : ℕ} {X : List (Vec n)} {ρ : ℚ}
    {X' : List (Vec n')} {ρ' : ℚ}
    (hc : LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars) :
    ShellCallInv (srcVec G n') (tgtVec n G') G G' X ρ X' ρ' ∧
      Real.sqrt (ρ : ℝ) ^ 2 = ρ ∧ Real.sqrt (ρ : ℝ) ^ 2 = ρ' ∧
      thresholdF G X ρ = thresholdF G' X' ρ' := by
  classical
  have hb := inner_srcVec (n' := n') hG
  obtain ⟨hinv, -, -⟩ :=
    execCallOK_shell.1 (ExecCallOK.of_lipExecCall PF BS MO _ VO GO SO hG hG' hc)
  have hne : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' ≠ .reject := by
    rw [hbr]
    exact fun h => by cases h
  have hnl : ¬(branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ').IsLeaf := by
    rw [hbr]
    exact id
  have hp := branchTestsPass_of_branchF hne hnl
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ X :=
    List.exists_mem_of_length_pos (by have := hp.one_lt_length; omega)
  have hρ : Real.sqrt (ρ : ℝ) ^ 2 = ρ :=
    sqrt_rho2_sq (rho2_nonneg_of_forall_form_eq hb hinv.form_eq hx₀)
  exact ⟨hinv, hρ, by rw [hρ, hp.rho2_eq], hp.thresholdF_eq⟩

/-- **The level comparisons of an executed Step 5 call are correct**: the shell request of every
level comparison is an executed call with fuel `k'` (`step5_lipExecCall_level`), and its answer
computes the transporter of the centered levels (Proposition 2, `computesTransporter_shellF`). -/
theorem stars_level_computes (hG : G.PosDef) (hG' : G'.PosDef) {k' D : ℕ} {X : List (Vec n)}
    {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hc : LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars)
    {q : ℕ × Vec n' × ℚ} (hq : q ∈ step5CoTriples G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))) :
    LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k'
        (step5CoShellReq G G' (step5CoFrameOf G (D, X, X', ρ, ρ')) q) ∧
      ComputesTransporter (srcVec G n') (tgtVec n G') G G'
        ((step5SolverArgsF G G' X X' ρ ρ' (greedyPivotsF G X ρ) q).1.map
          (realize (srcVec G n'))).toFinset
        ((step5SolverArgsF G G' X X' ρ ρ' (greedyPivotsF G X ρ) q).2.map
          (realize (tgtVec n G'))).toFinset
        (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (step5CoShellReq G G' (step5CoFrameOf G (D, X, X', ρ, ρ')) q)) := by
  classical
  have hex := step5_lipExecCall_level hc hbr hq
  refine ⟨hex, ?_⟩
  have hok := ExecCallOK.of_lipExecCall PF BS MO _ VO GO SO hG hG' hex
  obtain ⟨hinv, hdim, hfuel⟩ := execCallOK_shell.1 hok
  exact computesTransporter_shellF PF BS MO _ VO GO SO (isRationalForm_pairForm hG hG')
    (isRationalForm_pairForm hG hG') (inner_srcVec hG) (inner_tgtVec hG')
    (fun i => srcVec_mem_pairForm i) (fun j => tgtVec_mem_pairForm j)
    (linearIndependent_srcVec hG) (linearIndependent_tgtVec hG') hinv hdim hfuel

end Exec

/-- **The height bound of the pieces of the cosets `M_{z,z'}`** of the executed Step 5 calls: the
stored answers of the level comparisons (`answerHt`) extended by the centers of the levels
(`≤ 2 shellHt + 1`, as `Step4Bounds.pairHt`). -/
def tablePieceHt (c n n' b₀ : ℕ) : ℕ := answerHt c n n' b₀ + (2 * shellHt c n n' b₀ + 1)

/-- The center of a list of points of height at most `H` whose centered points have height at
most `H` has height at most `2 H + 1`. -/
theorem ht_centerF_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {F : List (Vec m)} {H : ℕ}
    (hne : F ≠ []) (hF : ∀ x ∈ F, ∀ k, ht (x k) ≤ H)
    (hcF : ∀ x ∈ centeredF M F, ∀ k, ht (x k) ≤ H) (k : Fin m) :
    ht (centerF M F k) ≤ 2 * H + 1 := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil F hne
  have hxc : x - centerF M F ∈ centeredF M F := List.mem_map_of_mem hx
  have e : centerF M F k = x k - (x - centerF M F) k := by simp [Pi.sub_apply]
  rw [e]
  have := ht_sub_le (x k) ((x - centerF M F) k)
  have h₁ := hF x hx k
  have h₂ := hcF _ hxc k
  omega

section Table

variable {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle} {O : SquareHNFOracle}
  {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The pieces of the cosets `M_{z,z'}` of an executed Step 5 call are correct and bounded**:
for a pivot `z ∈ X`, a target point `z' ∈ X'` and any level values `LV`, every nonempty piece
`pcC` of the table routine with the finite solver of the stored answers (the pivot line, or a
comparison `R_D(F_{z,a}, F'_{z',a})` of levels) is a correct piece for its points `pcP`, `pcP2`
(Lemma 4 for `R_D`, `computesTransporter_rD`; the stored answer is the answer of an executed
level comparison), of rank at most `n`, with at most `4^{n+1} + 2 n²` generators and height at
most `tablePieceHt`. -/
theorem stars_tablePiece (hPFp : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {k' D : ℕ}
    {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hc : LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars) {z : Vec n}
    (hz : z ∈ X) {z' : Vec n'} (hz' : z' ∈ X') (LV : List ℚ) (e : ℕ) {c : CosetF n n'}
    (he : Step5TuplesW.MTabW.pcC (step5CoSolver (step5Answers G G'
      (step5CoFrameOf G (D, X, X', ρ, ρ'))
      (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k'))))
      G G' X X' ρ ρ' LV z z' e = some c) :
    PieceOK (srcVec G n') (tgtVec n G') G G' (Step5TuplesW.MTabW.pcP G X ρ LV z e)
        (Step5TuplesW.MTabW.pcP2 G' X' ρ' LV z' e) c ∧
      CosetBd n (4 ^ (n + 1) + 2 * (n * n)) (tablePieceHt SO.c n n' b₀) c := by
  classical
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbQ' : ∀ j, tgtVec n G' j ∈ pairForm G G' := fun j => tgtVec_mem_pairForm j
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  obtain ⟨hinv, -, -, -⟩ := stars_basic hG hG' hc hbr
  have hf := shellReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc
  have hn : 1 ≤ n := hf.one_le.trans hf.le_left
  have hn' : 1 ≤ n' := hf.one_le.trans hf.le_right
  have hnn : 1 ≤ n + n' := by omega
  set H := shellHt SO.c n n' b₀ with hHdef
  have hA2 := two_le_answerHt (c := SO.c) (b₀ := b₀) hnn
  have hHT : H ≤ tablePieceHt SO.c n n' b₀ := by unfold tablePieceHt; omega
  have hAT : answerHt SO.c n n' b₀ ≤ tablePieceHt SO.c n n' b₀ := by
    unfold tablePieceHt; omega
  have hCT : 2 * H + 1 ≤ tablePieceHt SO.c n n' b₀ := by unfold tablePieceHt; omega
  have hdn : ∀ {C : CosetF n n'}, C.Valid G G' → C.d ≤ n := fun hv => by
    have := hv.linearIndependent.fintype_card_le_finrank
    simpa using this
  cases e with
  | zero =>
    -- the pivot line `z ↦ z'`
    have he' : pairCosetF G G' z z' = some c := he
    have hpc := computesTransporter_pairCosetF hb hb' hbli' z z'
    rw [he'] at hpc
    obtain ⟨hcv, hcr⟩ := hpc.2 c rfl
    refine ⟨pieceOK_of_pointTransporter hcv hcr, hdn hcv, ?_, ?_⟩
    · unfold pairCosetF at he'
      split_ifs at he' <;> cases he' <;> exact Nat.zero_le _
    · unfold pairCosetF at he'
      split_ifs at he' with h0 h0' hfz
      · cases he'
        exact htCoset_le_iff.2 ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun g hg => absurd hg List.not_mem_nil⟩
      · cases he'
        exact htCoset_le_iff.2 ⟨fun _ k => (hf.htX z hz k).trans hHT,
          fun _ k => (hf.htX' z' hz' k).trans hHT, fun g hg => absurd hg List.not_mem_nil⟩
  | succ e =>
    -- a comparison `R_D(F, F')` of levels
    have he' : rD (step5CoSolver (step5Answers G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')))) G G'
        (levelF G X ρ (LV.getD e 0) z) (levelF G' X' ρ' (LV.getD e 0) z') = some c := he
    have hlen : (levelF G X ρ (LV.getD e 0) z).length =
        (levelF G' X' ρ' (LV.getD e 0) z').length := by
      by_contra hne
      rw [rD_eq_none_of_length_ne hne] at he'
      cases he'
    have hform : form G (centerF G (levelF G X ρ (LV.getD e 0) z))
        (centerF G (levelF G X ρ (LV.getD e 0) z)) =
        form G' (centerF G' (levelF G' X' ρ' (LV.getD e 0) z'))
          (centerF G' (levelF G' X' ρ' (LV.getD e 0) z')) := by
      by_contra hne
      rw [rD_eq_none_of_form_ne hne] at he'
      cases he'
    have he'' := he'
    rw [rD_eq_map hlen hform] at he''
    obtain ⟨C₀, hC₀, hc₀⟩ := Option.map_eq_some_iff.1 he''
    -- the stored answer is the answer of an executed level comparison
    obtain ⟨q, hq, hqargs, hqans⟩ := step5CoSolver_eq_some hC₀
    obtain ⟨hex, hct⟩ := stars_level_computes hG hG' hc hbr hq
    have hqargs' : step5SolverArgsF G G' X X' ρ ρ' (greedyPivotsF G X ρ) q =
        (centeredF G (levelF G X ρ (LV.getD e 0) z),
          centeredF G' (levelF G' X' ρ' (LV.getD e 0) z')) := hqargs
    rw [hqargs', hqans] at hct
    have hrD := computesTransporter_rD hQ hQ hb hb' hbQ hbQ' hbli hbli'
      (nodup_levelF hinv.nodup _ _) (nodup_levelF hinv.nodup' _ _)
      (shell := step5CoSolver (step5Answers G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k'))))
      (fun _ _ => by rw [hC₀]; exact hct)
    rw [he'] at hrD
    obtain ⟨hcv, hcr⟩ := hrD.2 c rfl
    refine ⟨pieceOK_of_pointTransporter hcv hcr, ?_⟩
    have hcd := hdn hcv
    -- the bounds of the stored answer and of the centers
    have hans := lipAnswerBounds_of_lipExecCall PF BS MO VO GO SO (SquareHNFOracle.toHNFOracle O)
      hPFp hG hG' h2 hGH hGH' hex hqans
    have hC₀ht := htCoset_le_of_lipAnswerBounds hans hn
    have hC₀g := length_gens_le_of_lipAnswerBounds hans
    have hfq := shellReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hex
    have hcen : ∀ x ∈ centeredF G (levelF G X ρ (LV.getD e 0) z), ∀ k, ht (x k) ≤ H := by
      intro x hx k
      have hx' : x ∈ (step5SolverArgsF G G' X X' ρ ρ' (greedyPivotsF G X ρ) q).1 := by
        rw [hqargs']
        exact hx
      exact hfq.htX x hx' k
    have hcen' : ∀ x ∈ centeredF G' (levelF G' X' ρ' (LV.getD e 0) z'), ∀ k, ht (x k) ≤ H := by
      intro x hx k
      have hx' : x ∈ (step5SolverArgsF G G' X X' ρ ρ' (greedyPivotsF G X ρ) q).2 := by
        rw [hqargs']
        exact hx
      exact hfq.htX' x hx' k
    have hlevH : ∀ x ∈ levelF G X ρ (LV.getD e 0) z, ∀ k, ht (x k) ≤ H := fun x hx k =>
      hf.htX x (mem_levelF.1 hx).1 k
    have hlevH' : ∀ x ∈ levelF G' X' ρ' (LV.getD e 0) z', ∀ k, ht (x k) ≤ H := fun x hx k =>
      hf.htX' x (mem_levelF.1 hx).1 k
    subst hc₀
    by_cases h0 : centerF G (levelF G X ρ (LV.getD e 0) z) = 0
    · have e0 : centerExtend C₀ (centerF G (levelF G X ρ (LV.getD e 0) z))
          (centerF G' (levelF G' X' ρ' (LV.getD e 0) z')) = C₀ := by
        unfold centerExtend
        rw [ite_eq_left h0]
      rw [e0] at hcd ⊢
      exact ⟨hcd, hC₀g, hC₀ht.trans hAT⟩
    · have e0 : centerExtend C₀ (centerF G (levelF G X ρ (LV.getD e 0) z))
          (centerF G' (levelF G' X' ρ' (LV.getD e 0) z')) =
          C₀.prod (lineCosetF (centerF G (levelF G X ρ (LV.getD e 0) z))
            (centerF G' (levelF G' X' ρ' (LV.getD e 0) z'))) := by
        unfold centerExtend
        rw [ite_eq_right h0]
      rw [e0] at hcd ⊢
      have hne : levelF G X ρ (LV.getD e 0) z ≠ [] := by
        intro h
        rw [h] at h0
        exact h0 rfl
      have hne' : levelF G' X' ρ' (LV.getD e 0) z' ≠ [] := by
        intro h
        rw [h, List.length_nil] at hlen
        exact hne (List.eq_nil_of_length_eq_zero hlen)
      have ho := ht_centerF_le hne hlevH hcen
      have ho' := ht_centerF_le hne' hlevH' hcen'
      refine ⟨hcd, ?_, SingleExponentialLIP.LatticeStepBounds.htCoset_prod_le
        (hC₀ht.trans hAT) ?_ (hA2.trans hAT)⟩
      · have hl : (C₀.prod (lineCosetF (centerF G (levelF G X ρ (LV.getD e 0) z))
            (centerF G' (levelF G' X' ρ' (LV.getD e 0) z')))).gens.length = C₀.gens.length := by
          simp [CosetF.prod]
        rw [hl]
        exact hC₀g
      · exact htCoset_le_iff.2 ⟨fun _ k => (ho k).trans hCT, fun _ k => (ho' k).trans hCT,
          fun g hg => absurd hg List.not_mem_nil⟩

end Table

/-- **The cosets `M_{z,w}` of the table of a Step 5 call**: for a pivot `z` and an eligible target
pivot `w`, the stored coset is the gluing (Lemma 5) of the pieces `pcP`, `pcP2`, `pcC` of the table
routine, with the finite solver of the stored answers, when the level test passes, and `none`
otherwise (Eq. (16)). -/
theorem lookupCosetF_step5Table (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n')
    (f : Req n n' → Ans n n') {z : Vec n} {w : Vec n'} (hz : z ∈ fr.zs)
    (hw : w ∈ Step5TuplesW.tgtF G' fr) :
    lookupCosetF (step5Table PF MO HO G G' fr f) z w =
      if levelTestF G G' fr.X fr.X' fr.rho2 fr.rho2' (thresholdF G fr.X fr.rho2)
          (thresholdF G' fr.X' fr.rho2') z w then
        glueF PF MO HO G G' ((Step5TuplesW.MTabW.lvF G fr.X fr.rho2 z).length + 1)
          (fun e => Step5TuplesW.MTabW.pcP G fr.X fr.rho2
            (Step5TuplesW.MTabW.lvF G fr.X fr.rho2 z) z e)
          (fun e => Step5TuplesW.MTabW.pcP2 G' fr.X' fr.rho2'
            (Step5TuplesW.MTabW.lvF G fr.X fr.rho2 z) w e)
          (fun e => Step5TuplesW.MTabW.pcC (step5CoSolver (step5Answers G G' fr f)) G G' fr.X
            fr.X' fr.rho2 fr.rho2' (Step5TuplesW.MTabW.lvF G fr.X fr.rho2 z) z w e)
      else none := by
  unfold step5Table step5CoMTable
  rw [lookupCosetF_starTableF PF MO HO _ G G' _ _ _ _ _ _ hz hw]
  unfold starCosetF
  rw [Step5TuplesW.MTabW.gluePiecesF_starPiecesF]

section TableHts

variable {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle} {O : SquareHNFOracle}
  {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **`GlueHts` for the table of an executed Step 5 call** (the gluings of the pieces of every
`M_{z,z'}`, `z` a pivot and `z'` any target point): under the bounds `4^{n+1} + 2 n² ≤ m`,
`tablePieceHt ≤ h`, `prefixHt n n' (A + 1)² H ≤ h` (`A = blockA n`, `H = shellHt`),
`8 n² ≤ mP` and `glueBits n h (A + 1)² H ≤ βP`. -/
theorem stars_tableHts (hPFp : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {k' D : ℕ}
    {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hc : LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars) {m h mP βP : ℕ}
    (hm : 4 ^ (n + 1) + 2 * (n * n) ≤ m) (hh₁ : tablePieceHt SO.c n n' b₀ ≤ h)
    (hh₂ : prefixHt n n' ((blockA n + 1) * (blockA n + 1)) (shellHt SO.c n n' b₀) ≤ h)
    (hmP : 8 * (n * n) ≤ mP)
    (hβ : glueBits n h ((blockA n + 1) * (blockA n + 1)) (shellHt SO.c n n' b₀) ≤ βP)
    {z : Vec n} (hz : z ∈ X) {z' : Vec n'} (hz' : z' ∈ X') :
    GlueHts PF MO O G G'
      (fun i : Fin ((Step5TuplesW.MTabW.lvF G X ρ z).length + 1) =>
        Step5TuplesW.MTabW.pcP G X ρ (Step5TuplesW.MTabW.lvF G X ρ z) z i)
      (fun i : Fin ((Step5TuplesW.MTabW.lvF G X ρ z).length + 1) =>
        Step5TuplesW.MTabW.pcP2 G' X' ρ' (Step5TuplesW.MTabW.lvF G X ρ z) z' i)
      (fun i : Fin ((Step5TuplesW.MTabW.lvF G X ρ z).length + 1) =>
        Step5TuplesW.MTabW.pcC (step5CoSolver (step5Answers G G'
          (step5CoFrameOf G (D, X, X', ρ, ρ'))
          (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
            (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k'))))
          G G' X X' ρ ρ' (Step5TuplesW.MTabW.lvF G X ρ z) z z' i) n m h mP βP := by
  classical
  have hf := shellReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc
  have hn : 1 ≤ n := hf.one_le.trans hf.le_left
  have hXA : X.length ≤ blockA n := hf.length_le.trans (LatticeStepBounds.blockA_mono hf.le_left)
  have hX'A : X'.length ≤ blockA n :=
    hf.length_le'.trans (LatticeStepBounds.blockA_mono hf.le_left)
  have hH2 : 2 ≤ shellHt SO.c n n' b₀ := h2.trans (le_shellHt (by omega))
  have hHh : shellHt SO.c n n' b₀ ≤ h := by
    refine le_trans ?_ hh₁
    unfold tablePieceHt
    omega
  have hLV : (Step5TuplesW.MTabW.lvF G X ρ z).length + 1 ≤ blockA n + 1 :=
    Nat.succ_le_succ ((Step5TriplesW.length_levelValuesF_le X ρ _ z).trans hXA)
  refine glueHts_of_pieceOK PF MO O hPFp (inner_srcVec hG) (inner_tgtVec hG')
    (linearIndependent_srcVec hG) (linearIndependent_tgtVec hG') (a₁ := blockA n + 1)
    (K := blockA n + 1) (H := shellHt SO.c n n' b₀) (fun i c hci => ?_) hLV
    (fun i => (pcP_facts hXA (hf.htX z hz) hf.htX (i : ℕ)).1)
    (fun i => (pcP2_facts hX'A (hf.htX' z' hz') hf.htX' (i : ℕ)).1)
    (fun i => (pcP_facts hXA (hf.htX z hz) hf.htX (i : ℕ)).2)
    (fun i => (pcP2_facts hX'A (hf.htX' z' hz') hf.htX' (i : ℕ)).2) hf.htG hf.htG' hH2
    ((Nat.le_add_left _ _).trans hm) hh₂ hHh hmP hβ
  obtain ⟨hok, hbd⟩ := stars_tablePiece hPFp hG hG' h2 hGH hGH' hc hbr hz hz' _ (i : ℕ) hci
  exact ⟨hok, cosetBd_mono hbd le_rfl hm hh₁⟩

/-- **The stored cosets of an executed Step 5 call realize (16)**: for a tuple `ws` of eligible
target pivots with one entry per pivot, the stored coset `M_{zᵢ,wᵢ}` (`lookupCosetF` in the table
of the stored answers) realizes, as an optional coset, the isometries `U_{zᵢ} → U'_{wᵢ}` sending
`zᵢ ↦ wᵢ` and `N_{zᵢ}` onto `N'_{wᵢ}` (`optRealizes_starCosetF`; the finite solver of the stored
answers is correct at the executed level comparisons). -/
theorem stars_tuple_optRealizes (hG : G.PosDef) (hG' : G'.PosDef) {k' D : ℕ} {X : List (Vec n)}
    {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hc : LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars) {ws : List (Vec n')}
    (hws : ∀ i : Fin (step5CoFrameOf G (D, X, X', ρ, ρ')).zs.length,
      ws.getD i 0 ∈ Step5TuplesW.tgtF G' (step5CoFrameOf G (D, X, X', ρ, ρ')))
    (i : Fin (step5CoFrameOf G (D, X, X', ρ, ρ')).zs.length) :
    OptRealizes (srcVec G n') (tgtVec n G') G G'
      (lookupCosetF (step5Table PF MO (LatticeCoW.hermiteOf O) G G'
        (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')))
        ((step5CoFrameOf G (D, X, X', ρ, ρ')).zs.get i) (ws.getD i 0))
      (span ℝ (realize (srcVec G n') '' {x | x ∈ starF G X ρ (thresholdF G X ρ)
        ((step5CoFrameOf G (D, X, X', ρ, ρ')).zs.get i)}))
      (span ℝ (realize (tgtVec n G') '' {x | x ∈ starF G' X' ρ' (thresholdF G' X' ρ')
        (ws.getD i 0)}))
      (starIsoSet (X.map (realize (srcVec G n'))).toFinset (X'.map (realize (tgtVec n G'))).toFinset
        (Real.sqrt ρ) (realize (srcVec G n') ((step5CoFrameOf G (D, X, X', ρ, ρ')).zs.get i))
        (realize (tgtVec n G') (ws.getD i 0))) := by
  classical
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbQ' : ∀ j, tgtVec n G' j ∈ pairForm G G' := fun j => tgtVec_mem_pairForm j
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  obtain ⟨hinv, hρ, hρ', hs⟩ := stars_basic hG hG' hc hbr
  have hsX := realize_thresholdF hb hbli hρ hinv.nodup
  have hsX' := realize_thresholdF hb' hbli' hρ' hinv.nodup'
  set f := Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
    (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k') with hfdef
  have hzi : (step5CoFrameOf G (D, X, X', ρ, ρ')).zs.getD i 0 =
      (step5CoFrameOf G (D, X, X', ρ, ρ')).zs.get i := by
    rw [List.getD_eq_getElem _ _ i.2, List.get_eq_getElem]
  have hzmem : (step5CoFrameOf G (D, X, X', ρ, ρ')).zs.get i ∈
      (step5CoFrameOf G (D, X, X', ρ, ρ')).zs := List.get_mem _ i
  have hwmem := hws i
  -- the stored coset is `M_{zᵢ,wᵢ}` with the finite solver of the stored answers
  have hlk : lookupCosetF (step5Table PF MO (LatticeCoW.hermiteOf O) G G'
      (step5CoFrameOf G (D, X, X', ρ, ρ')) f) ((step5CoFrameOf G (D, X, X', ρ, ρ')).zs.get i)
      (ws.getD i 0) = starCosetF PF MO (LatticeCoW.hermiteOf O) (step5CoSolver (step5Answers G G'
        (step5CoFrameOf G (D, X, X', ρ, ρ')) f)) G G' X X' ρ ρ' (thresholdF G X ρ)
        (thresholdF G' X' ρ') ((step5CoFrameOf G (D, X, X', ρ, ρ')).zs.get i)
        (ws.getD i 0) := by
    unfold step5Table step5CoMTable
    exact lookupCosetF_starTableF PF MO _ _ G G' _ _ _ _ _ _ hzmem hwmem
  -- (16), with the finite solver correct at the executed level comparisons
  have hM := optRealizes_starCosetF PF MO (LatticeCoW.hermiteOf O) hQ hQ hb hb' hbQ hbQ' hbli
    hbli' hinv.nodup hinv.nodup' hρ hρ' hsX hsX' hs
    ((step5CoFrameOf G (D, X, X', ρ, ρ')).zs.get i) (ws.getD i 0)
    (S := step5CoSolver (step5Answers G G' (step5CoFrameOf G (D, X, X', ρ, ρ')) f))
    (fun htest a ha hlen hform => by
      have hq : ((i : ℕ), ws.getD i 0, a) ∈
          step5CoTriples G G' (step5CoFrameOf G (D, X, X', ρ, ρ')) := by
        refine step5Co_mem_step5LevelTriplesF i.2 hwmem ?_ ?_ ?_
        · rw [hzi]
          exact htest
        · rw [hzi]
          exact ha
        · rw [hzi]
          exact hform
      have hsol := step5CoSolver_eq (G := G) (G' := G') f (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (step5CoTriples G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))) (List.mem_map.2 ⟨_, hq, rfl⟩)
      obtain ⟨-, hct⟩ := stars_level_computes hG hG' hc hbr hq
      have e1 : step5SolverArgsF G G' X X' ρ ρ' (greedyPivotsF G X ρ)
          ((i : ℕ), ws.getD i 0, a) =
          (centeredF G (levelF G X ρ a ((step5CoFrameOf G (D, X, X', ρ, ρ')).zs.get i)),
            centeredF G' (levelF G' X' ρ' a (ws.getD i 0))) := by
        show (centeredF G (levelF G X ρ a ((step5CoFrameOf G (D, X, X', ρ, ρ')).zs.getD i 0)),
          centeredF G' (levelF G' X' ρ' a (ws.getD i 0))) = _
        rw [hzi]
      have e2 : step5CoSolver (step5Answers G G' (step5CoFrameOf G (D, X, X', ρ, ρ')) f)
          (centeredF G (levelF G X ρ a ((step5CoFrameOf G (D, X, X', ρ, ρ')).zs.get i)))
          (centeredF G' (levelF G' X' ρ' a (ws.getD i 0))) =
          f (step5CoShellReq G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
            ((i : ℕ), ws.getD i 0, a)) := by
        rw [← hzi]
        exact hsol
      rw [e1] at hct
      rw [e2]
      exact hct)
  rw [hlk]
  exact hM

/-- **The pieces of the named gluings of an executed Step 5 call are correct**: for a tuple `ws`
of eligible target pivots with one entry per pivot, every nonempty stored coset
`M_{zᵢ,wᵢ}` (`cosP`) realizes (16) (`optRealizes_starCosetF`, the finite solver being correct at
the executed level comparisons), so it is a correct piece for the stars `srcP`, `tgtP`. -/
theorem stars_tuplePiece (hG : G.PosDef) (hG' : G'.PosDef) {k' D : ℕ} {X : List (Vec n)}
    {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hc : LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars) {ws : List (Vec n')}
    (hws : ∀ i : Fin (step5CoFrameOf G (D, X, X', ρ, ρ')).zs.length,
      ws.getD i 0 ∈ Step5TuplesW.tgtF G' (step5CoFrameOf G (D, X, X', ρ, ρ')))
    (i : Fin (step5CoFrameOf G (D, X, X', ρ, ρ')).zs.length) {c : CosetF n n'}
    (hci : Step5TuplesW.TupStepW.cosP (step5CoFrameOf G (D, X, X', ρ, ρ'))
      (step5Table PF MO (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k'))) ws i = some c) :
    PieceOK (srcVec G n') (tgtVec n G') G G'
      (Step5TuplesW.TupStepW.srcP G (step5CoFrameOf G (D, X, X', ρ, ρ')) i)
      (Step5TuplesW.TupStepW.tgtP G' (step5CoFrameOf G (D, X, X', ρ, ρ')) ws i) c := by
  classical
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  obtain ⟨hinv, hρ, hρ', -⟩ := stars_basic hG hG' hc hbr
  have hsX := realize_thresholdF hb hbli hρ hinv.nodup
  have hsX' := realize_thresholdF hb' hbli' hρ' hinv.nodup'
  have hM := stars_tuple_optRealizes hG hG' hc hbr hws i
  have hci' : lookupCosetF (step5Table PF MO (LatticeCoW.hermiteOf O) G G'
      (step5CoFrameOf G (D, X, X', ρ, ρ'))
      (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')))
      ((step5CoFrameOf G (D, X, X', ρ, ρ')).zs.get i) (ws.getD i 0) = some c := hci
  rw [hci'] at hM
  obtain ⟨hcv, hcr⟩ := hM
  obtain ⟨hV, hV', hT⟩ := hcr
  refine ⟨hcv, hV, hV', fun t ht => ?_⟩
  have h1 := carries_star_of_mem_starIsoSet ((hT t).2 ht)
  have h2 : (⇑t : EuclideanSpace ℝ (Fin (n + n')) → EuclideanSpace ℝ (Fin (n + n'))) ''
      ((SingleExponentialLIP.star (X.map (realize (srcVec G n'))).toFinset (Real.sqrt ρ)
        (realize (srcVec G n') ((step5CoFrameOf G (D, X, X', ρ, ρ')).zs.get i)) :
          Finset (EuclideanSpace ℝ (Fin (n + n')))) : Set (EuclideanSpace ℝ (Fin (n + n')))) =
      ((SingleExponentialLIP.star (X'.map (realize (tgtVec n G'))).toFinset (Real.sqrt ρ)
        (realize (tgtVec n G') (ws.getD i 0)) : Finset (EuclideanSpace ℝ (Fin (n + n')))) :
          Set (EuclideanSpace ℝ (Fin (n + n')))) := h1
  rw [← image_realize_starF hb hbli hρ X hsX, ← image_realize_starF hb' hbli' hρ' X' hsX'] at h2
  exact h2

/-- The candidate tuple of a cursor `t` is a tuple of distinct eligible target pivots, one per
pivot. -/
theorem wsT_facts (G' : Matrix (Fin n') (Fin n') ℚ) {fr : Step5CoFrame n n'}
    (hX' : fr.X'.Nodup) {t : ℕ} (ht : t < (Step5TuplesW.jsF G' fr).length) :
    (Step5TuplesW.TupStepW.wsT G' fr t).length = fr.zs.length ∧
      ∀ w ∈ Step5TuplesW.TupStepW.wsT G' fr t, w ∈ Step5TuplesW.tgtF G' fr := by
  have ht' : t < ((Step5TuplesW.jsF G' fr).map (Step5TuplesW.wsOf G' fr)).length := by
    rw [List.length_map]
    exact ht
  have hmem : Step5TuplesW.TupStepW.wsT G' fr t ∈ step5CoCandidates G' fr := by
    rw [Step5TuplesW.step5CoCandidates_eq, ← step5_getElem_map_wsOf_jsF G' fr ht']
    exact List.getElem_mem ht'
  obtain ⟨hlen, -, hsub⟩ := (mem_injTuplesF (nodup_eligibleF hX' _)).1 hmem
  exact ⟨hlen, hsub⟩

/-- **`GlueHts` for the named gluings of an executed Step 5 call** (the field `glue` of
`Step5CallHts`): for the tuple of every cursor `t`, the named gluing of the stars with the cosets
`M_{zᵢ,wᵢ}` of the table meets `GlueHts … n m h mP βP` under the bounds of `stars_tableHts`. -/
theorem stars_glueHts (hPFp : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {k' D : ℕ}
    {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hc : LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars) {m h mP βP : ℕ}
    (hm : 4 ^ (n + 1) + 2 * (n * n) ≤ m) (hh₁ : tablePieceHt SO.c n n' b₀ ≤ h)
    (hh₂ : prefixHt n n' ((blockA n + 1) * (blockA n + 1)) (shellHt SO.c n n' b₀) ≤ h)
    (hmP : 8 * (n * n) ≤ mP)
    (hβ : glueBits n h ((blockA n + 1) * (blockA n + 1)) (shellHt SO.c n n' b₀) ≤ βP) {t : ℕ}
    (ht : t < (Step5TuplesW.jsF G' (step5CoFrameOf G (D, X, X', ρ, ρ'))).length) :
    GlueHts PF MO O G G' (Step5TuplesW.TupStepW.srcP G (step5CoFrameOf G (D, X, X', ρ, ρ')))
      (Step5TuplesW.TupStepW.tgtP G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t))
      (Step5TuplesW.TupStepW.cosP (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (step5Table PF MO (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
          (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
            (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')))
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t)) n m h mP βP := by
  classical
  have hf := shellReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc
  have hp := step5PivotFacts_of_lipExecCall hG hG' hc hbr
  have hff := frameFacts_of_facts h2 hf hp
  have hn : 1 ≤ n := hf.one_le.trans hf.le_left
  obtain ⟨hinv, -, -, -⟩ := stars_basic hG hG' hc hbr
  obtain ⟨hwlen, hwsub⟩ := wsT_facts G' (fr := step5CoFrameOf G (D, X, X', ρ, ρ')) hinv.nodup' ht
  have hws : ∀ i : Fin (step5CoFrameOf G (D, X, X', ρ, ρ')).zs.length,
      (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t).getD i 0 ∈
        Step5TuplesW.tgtF G' (step5CoFrameOf G (D, X, X', ρ, ρ')) := fun i => by
    have hi : (i : ℕ) <
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t).length :=
      lt_of_lt_of_eq i.2 hwlen.symm
    rw [List.getD_eq_getElem _ _ hi]
    exact hwsub _ (List.getElem_mem hi)
  have hH2 : 2 ≤ shellHt SO.c n n' b₀ := h2.trans (le_shellHt (by omega))
  have hHh : shellHt SO.c n n' b₀ ≤ h := by
    refine le_trans ?_ hh₁
    unfold tablePieceHt
    omega
  obtain ⟨hs₁, hs₂⟩ := srcP_facts hff
  obtain ⟨ht₁, ht₂⟩ := tgtP_facts hff (Step5TuplesW.decodeF
    (step5CoFrameOf G (D, X, X', ρ, ρ')).zs.length
    (Step5TuplesW.clF G' (step5CoFrameOf G (D, X, X', ρ, ρ'))) t)
  refine glueHts_of_pieceOK PF MO O hPFp (inner_srcVec hG) (inner_tgtVec hG')
    (linearIndependent_srcVec hG) (linearIndependent_tgtVec hG') (a₁ := blockA n + 1)
    (K := blockA n + 1) (H := shellHt SO.c n n' b₀) (fun i c hci => ?_)
    (hff.len_zs.trans (Nat.le_succ _)) hs₁ ht₁ hs₂ ht₂ hf.htG hf.htG' hH2
    ((Nat.le_add_left _ _).trans hm) hh₂ hHh hmP hβ
  refine ⟨stars_tuplePiece hG hG' hc hbr hws i hci, ?_⟩
  -- the stored coset is the gluing of the pieces of `M_{zᵢ,wᵢ}`
  have hzi : (step5CoFrameOf G (D, X, X', ρ, ρ')).zs.get i ∈ X :=
    hff.zs_sub _ (List.get_mem _ i)
  have hci' := hci
  change lookupCosetF _ _ _ = some c at hci'
  rw [lookupCosetF_step5Table PF MO _ G G' _ _ (List.get_mem _ i) (hws i)] at hci'
  split_ifs at hci' with htest
  have hT := stars_tableHts hPFp hG hG' h2 hGH hGH' hc hbr hm hh₁ hh₂ hmP hβ hzi
    (FrameFacts.mem_tgtF (hws i))
  exact hT.prefix_bd _ le_rfl c hci'

end TableHts

section Lattice

variable {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle} {O : SquareHNFOracle}
  {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The star lattice requests of an executed Step 5 call are executed calls**: for the tuple of
a cursor `t` with a nonempty named gluing (with the table of the stored answers), the lattice
request `L(π_{U⊥} J, π_{U'⊥} J')` is an executed call with fuel `k'` (`step5Co_callsOf_eq`,
`step5TuplesF_eq_filter_step5CoGlue`). -/
theorem stars_lattice_lipExecCall {k' D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
    {ρ' : ℚ}
    (hc : LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars) {t : ℕ}
    (ht : t < (Step5TuplesW.jsF G' (step5CoFrameOf G (D, X, X', ρ, ρ'))).length)
    {Gw : CosetF n n'}
    (hg : step5CoGlue PF MO (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
      (step5Table PF MO (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')))
      (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t) = some Gw) :
    LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k'
      (step5CoLatticeReq (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t)) := by
  refine Machine.ExecCall.child hc ?_
  change _ ∈ (Machine.dispatchCo (latticeCo PF (LatticeCoW.hermiteOf O) VO G G')
      (shellCo PF (LatticeCoW.hermiteOf O) GO SO G G'
        (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
        (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))).callsOf
      (Machine.fuelRec (machineSpec PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G') k')
      (Machine.dispatchBound (fun a => a.1.length)
        (shellCoBound (LatticeCoW.hermiteOf O) SO G G' (step4CoFuel (LatticeCoW.hermiteOf O) G G')
          (step5CoFuel G G'))) (.shell D X ρ X' ρ')
  rw [Machine.dispatchCo_callsOf_shell]
  simp only [shellCo_callsOf, hbr]
  rw [step5Co_callsOf_eq, fuelRec_machineSpec]
  refine List.mem_append_right _ (List.mem_map.2 ⟨_, ?_, rfl⟩)
  show _ ∈ step5TuplesF PF MO (LatticeCoW.hermiteOf O)
    (centeredSolverF (shellOfAnswer (Req.answer
      (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
      (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')))
      G G' (step5CoFrameOf G (D, X, X', ρ, ρ')).D) G G' (step5CoFrameOf G (D, X, X', ρ, ρ')).X
    (step5CoFrameOf G (D, X, X', ρ, ρ')).X' (step5CoFrameOf G (D, X, X', ρ, ρ')).rho2
    (step5CoFrameOf G (D, X, X', ρ, ρ')).rho2' (step5CoFrameOf G (D, X, X', ρ, ρ')).zs
  rw [step5TuplesF_eq_filter_step5CoGlue]
  have ht' : t < ((Step5TuplesW.jsF G' (step5CoFrameOf G (D, X, X', ρ, ρ'))).map
      (Step5TuplesW.wsOf G' (step5CoFrameOf G (D, X, X', ρ, ρ')))).length := by
    rw [List.length_map]
    exact ht
  refine List.mem_filter.2 ⟨?_, ?_⟩
  · rw [Step5TuplesW.step5CoCandidates_eq, ← step5_getElem_map_wsOf_jsF G' _ ht']
    exact List.getElem_mem ht'
  · have e : step5CoMTable PF MO (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
        ((step5CoTriples G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))).map fun q =>
          step5CoEntry G G' (step5CoFrameOf G (D, X, X', ρ, ρ')) q
            (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
              (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
              (step5CoShellReq G G' (step5CoFrameOf G (D, X, X', ρ, ρ')) q))).reverse =
        step5Table PF MO (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
          (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
            (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')) := rfl
    rw [e, hg]
    rfl

end Lattice

end SingleExponentialLIP.WordRAM.Step5Heights
