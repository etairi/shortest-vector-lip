import SingleExponentialLIP.Cost.AsmBounds6
import SingleExponentialLIP.Cost.Step4Bounds2

/-!
# Lemma 18 on the word RAM: the time of the assembly code from the phase hypotheses

The Step 4 bound of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest
Vectors* (`Cost/Step4Bounds2.lean`, `resume4_le`) takes the time of the assembly code of Lemma 18 as
the hypothesis `AsmTimeLe K w VO GO SO G G' BA`: `K.A.time w G G' d T ≤ BA` at every instance
`(d, T)` that occurs (`Step4AsmOccurs`). This module proves it for the assembly code built from the
phases, `AsmCoW.assemblyCodeOfPhases Φ`, relative to the phase hypotheses
`AsmPhaseTimeLe Φ w G G' B BP BL BF BN B1 B2 BM` (`Cost/AsmBounds.lean`) at the uniform bounds
`B = asmBd cS BS.c n (asmRootHt SO.c n n' b₀)` (`Cost/AsmBounds6.lean`) and Lemma 16's bounds
`BSBounded BS cS` (`Cost/AsmBounds3.lean`).

## The argument

* **Level F** (`asmInv_of_execCall`): every executed call of the assembly machine from `T₀` with
  fuel `d + 1` (`d = T₀.w`) meets the invariant `AsmInv` at its depth `d + 1 − k` (`k` its fuel),
  by induction over `GMachine.ExecCall`: the root by `asmInv_root`, the children of a node (its
  first calls with equal point counts and its second calls) by `firstCall_inv`, `secondCall_inv`
  (`Cost/AsmBounds5.lean`), the answers below a node being `assemblyTabF … (k − 1)` and bounded by
  `AsmCtx.ansB` (`assemblyTabF_correct` through the Layer-2 matching kept by the invariant).
* **The executed transitions** (`asmNodeB_of_execCall`): every executed call is bounded
  (`AsmTabB`), and an executed split node meets `AsmNodeB` with the answers of the recursion
  (`node_bounded`), so its start and resume transitions cost at most `asmStepBound`
  (`startTime_le_of_node`, `resumeTime_le_of_node`).
* **The driver** (`AsmCoW.assemblyCodeOfPhases_time_le`): at most
  `2 · asmCoNodes … (d + 1) T · (asmStepBound + 34) + d + 50`, and Lemma 18's call count
  `asmCoNodes_le_of_occurs` (`≤ 2^{3(BS.c + 2) T.w} (blockA n)²`, `3 T.w ≤ n`).

## Main results

* **`WordRAM.AsmBounds.asmTransitions_le`**: at every instance that occurs, every executed start and
  resume transition of `AsmCoW.transitionCode Φ G G'` costs at most `asmStepBound`.
* **`WordRAM.AsmBounds.asmTimeLe_of_phases`**: `AsmTimeLe ⟨CH, P, assemblyCodeOfPhases Φ⟩ w VO GO SO G G' BA` with
  `BA = asmTimeBound BS.c n (asmStepBound (asmBd cS BS.c n (asmRootHt SO.c n n' b₀)) BP … BM)`,
  `asmTimeBound c n S = 2 (2^{(c + 2) n} (blockA n)²) (S + 34) + n + 50`.
-/

namespace SingleExponentialLIP.AsmBounds

open scoped RealInnerProductSpace
open Algorithm Submodule WordRAM.AsmBounds Step4Bounds

variable {n n' : ℕ}

/-! ### The answers of the recursion -/

section Answers

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {X₀ : List (Vec n)}
  {X'₀ : List (Vec n')} {w₀ c A dmax Hpt h₀ : ℕ} {B : AsmBd}

/-- **The answers of the recursion at a node meeting the invariant** (with fuel at least its label
dimension) are bounded (`ansB_assemblyTabF`). -/
theorem AsmCtx.ansB (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B) {j k : ℕ} {J : AsmTab n n'}
    (hJ : AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j J) (hk : J.w ≤ k) :
    AnsB B (assemblyTabF BS PF MO (WordRAM.LatticeCoW.hermiteOf O) k G G' J) := by
  intro D hD
  obtain ⟨Jl, hM⟩ := hJ.realizes
  obtain ⟨h₁, h₂, h₃⟩ := ansB_assemblyTabF ctx.posDef ctx.posDef' ctx.X₀_len ctx.X'₀_len
    ctx.htX₀ ctx.htX'₀ ctx.htG ctx.htG' hM hJ.labelsOK hJ.mem_pts hJ.mem_pts' hJ.mass hk hD
  have hCD := ctx.bd.CD_le
  have hCG := ctx.bd.CG_le
  exact ⟨by omega, by omega,
    h₃.trans (ctx.ans_le.trans ((le_asmLvlHt ctx.one_le h₀ dmax).trans ctx.bd.H_le))⟩

/-- **The integral basis of the points of a node meeting the invariant** is bounded. -/
theorem AsmCtx.spanB (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B) {j : ℕ} {T : AsmTab n n'}
    (hT : AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j T) :
    ∀ v ∈ spanBasis (WordRAM.LatticeCoW.hermiteOf O) T.pts, VecB B v := by
  intro v hv k
  have hm : T.pts.length * n ≤ A * n + 1 := by
    have := Nat.mul_le_mul_right n (hT.mass.trans ctx.X₀_len)
    omega
  have h₁ := ht_spanBasis_le_poly (SquareHNFOracle.toHNFOracle O) hm
    (fun x hx k => ctx.htX₀ x (hT.mem_pts x hx) k) hv k
  have h₂ : asmSpanHt n A Hpt ≤ asmAnsHt n n' A Hpt := by
    unfold asmAnsHt
    omega
  exact h₁.trans (h₂.trans (ctx.ans_le.trans
    ((le_asmLvlHt ctx.one_le h₀ dmax).trans ctx.bd.H_le)))

end Answers

/-! ### The executed calls -/

section Exec

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {X₀ : List (Vec n)}
  {X'₀ : List (Vec n')} {w₀ c A dmax Hpt h₀ : ℕ} {B : AsmBd}

/-- The answers by fuel of the recursion: `fuelRec … (k + 1) = assemblyTabF … k`. -/
theorem fuelRec_succ_eq (k : ℕ) :
    GMachine.fuelRec none (asmTabStep BS PF MO HO G G') (k + 1) = assemblyTabF BS PF MO HO k G G' :=
  fuelRec_asmTabStep BS PF MO HO G G' k

/-- **Every executed call meets the invariant** at its depth `w₀ + 1 − k` (`k` its fuel), for the
machine started on a root `T₀` meeting it at depth `0` with fuel `w₀ + 1`; the split facts, the
bound of the integral bases and of the answers are supplied for the Hermite oracle `HO` (generic, so
that no unfolding of a concrete oracle occurs). -/
theorem asmInv_of_execCall (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B)
    (hsd : ∀ (j : ℕ) (T : AsmTab n n'), AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j T →
      2 ≤ T.w → SplitData BS HO G c (asmLvlHt c n h₀ j) T)
    (hans : ∀ (j k : ℕ) (J : AsmTab n n'), AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j J →
      J.w ≤ k → AnsB B (assemblyTabF BS PF MO HO k G G' J))
    {T₀ : AsmTab n n'} (hroot : AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B 0 T₀) {k : ℕ}
    {r : AsmTab n n'}
    (h : GMachine.ExecCall (asmCo BS PF MO HO G G') none (asmCoFuel BS HO G)
      (asmTabStep BS PF MO HO G G') (w₀ + 1) T₀ k r) :
    k ≤ w₀ + 1 ∧ AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B (w₀ + 1 - k) r := by
  have hG := ctx.posDef
  have hG' := ctx.posDef'
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  induction h with
  | root =>
    refine ⟨le_rfl, ?_⟩
    rw [Nat.sub_self]
    exact hroot
  | @child k' r' r'' hpar hr ih =>
    obtain ⟨hk, hinv⟩ := ih
    have e : w₀ + 1 - k' = (w₀ + 1 - (k' + 1)) + 1 := by omega
    refine ⟨by omega, ?_⟩
    rw [e]
    set j := w₀ + 1 - (k' + 1) with hj
    have hr' : r'' ∈ asmTabCalls BS HO G
        (GMachine.fuelRec none (asmTabStep BS PF MO HO G G') k') r' := by
      have := hr
      unfold GMachine.execCalls at this
      rwa [asmCo_callsOf] at this
    unfold asmTabCalls at hr'
    by_cases hc : r'.pts.dedup.length ≠ r'.pts'.dedup.length ∨ r'.pts.dedup.length = 0 ∨
        r'.w ≤ 1
    · rw [ite_eq_left hc] at hr'
      exact absurd hr' List.not_mem_nil
    rw [ite_eq_right hc] at hr'
    have hw : 2 ≤ r'.w := by omega
    have sd := hsd j r' hinv hw
    obtain ⟨t, htR, hrt⟩ := List.mem_flatMap.1 hr'
    rcases List.mem_append.1 hrt with hJf | hJs
    · obtain ⟨a, ha, hJa⟩ := List.mem_flatMap.1 hJf
      obtain ⟨hJa', -⟩ := List.mem_filter.1 hJa
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hJa'
      have hq : (a, a') ∈ asmCoPairs G (asmCoFrameOf BS HO G r') (r'.relabel t) :=
        List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨a', ha', rfl⟩⟩
      exact (firstCall_inv ctx hinv hw sd htR hq).2.2
    · rw [List.mem_singleton] at hJs
      subst hJs
      have hwk : r'.w ≤ k' := by have := hinv.w_add; omega
      obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
      rw [fuelRec_succ_eq]
      refine secondCall_inv ctx hinv hw sd (recI := assemblyF BS PF MO HO k'' G G')
        (fun T => assemblyTabF_eq BS PF MO HO k'' G G' T)
        (fun I' J' hI' hM hL => assemblyF_spec BS PF MO HO hQ hb hbQ hb' hbli hbli' k'' I' J'
          (by have : r'.toInst.w = r'.w := rfl; omega) hM hL)
        (fun J hJ hJinv => hans (j + 1) k'' J hJinv (by omega)) htR

/-- **The executed calls are bounded, and the executed split nodes meet `AsmNodeB`** with the
answers of the recursion one fuel level down. -/
theorem asmNodeB_of_execCall (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B)
    (hsd : ∀ (j : ℕ) (T : AsmTab n n'), AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j T →
      2 ≤ T.w → SplitData BS HO G c (asmLvlHt c n h₀ j) T)
    (hspan : ∀ (j : ℕ) (T : AsmTab n n'), AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j T →
      ∀ v ∈ spanBasis HO T.pts, VecB B v)
    (hans : ∀ (j k : ℕ) (J : AsmTab n n'), AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j J →
      J.w ≤ k → AnsB B (assemblyTabF BS PF MO HO k G G' J))
    {T₀ : AsmTab n n'} (hroot : AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B 0 T₀) {k' : ℕ}
    {r : AsmTab n n'}
    (h : GMachine.ExecCall (asmCo BS PF MO HO G G') none (asmCoFuel BS HO G)
      (asmTabStep BS PF MO HO G G') (w₀ + 1) T₀ (k' + 1) r) :
    AsmTabB B r ∧ (r.pts.dedup.length = r.pts'.dedup.length → r.pts.dedup.length ≠ 0 →
      2 ≤ r.w → AsmNodeB G HO B (asmCoFrameOf BS HO G r)
        (GMachine.fuelRec none (asmTabStep BS PF MO HO G G') k')) := by
  have hG := ctx.posDef
  have hG' := ctx.posDef'
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  obtain ⟨hk, hinv⟩ := asmInv_of_execCall ctx hsd hans hroot h
  refine ⟨hinv.bounded, fun _ _ hw => ?_⟩
  set j := w₀ + 1 - (k' + 1) with hj
  have hwk : r.w ≤ k' := by have := hinv.w_add; omega
  obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
  rw [fuelRec_succ_eq]
  exact node_bounded ctx hinv hw (hsd j r hinv hw) (hspan j r hinv)
    (recI := assemblyF BS PF MO HO k'' G G') (fun T => assemblyTabF_eq BS PF MO HO k'' G G' T)
    (fun I' J' hI' hM hL => assemblyF_spec BS PF MO HO hQ hb hbQ hb' hbli hbli' k'' I' J'
      (by have : r.toInst.w = r.w := rfl; omega) hM hL)
    (fun J hJ hJinv => hans (j + 1) k'' J hJinv (by omega))

end Exec

end SingleExponentialLIP.AsmBounds

namespace SingleExponentialLIP.WordRAM.AsmBounds

open Algorithm SingleExponentialLIP.AsmBounds SingleExponentialLIP.Step4Bounds

variable {n n' : ℕ}

/-! ### The time of the assembly code -/

/-- **The time bound of the assembly code**: Lemma 18's call count `2^{(c + 2) n} (blockA n)²`
(with `3 w ≤ n`) times the per-transition bound `S` (plus the driver's `34` per step), and
`n + 50`. -/
def asmTimeBound (c n S : ℕ) : ℕ :=
  2 * (2 ^ ((c + 2) * n) * blockA n ^ 2) * (S + 34) + n + 50

section Final

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
  {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The executed transitions of the assembly cost at most `asmStepBound`** (the per-transition
bound): for positive definite `G`, `G'` with entries of height at most `b₀ ≥ 2`, a point filter with
valid pruned outputs, Lemma 16 with the bounds `BSBounded BS cS`, and phases `Φ` meeting
`AsmPhaseTimeLe Φ w G G' B BP BL BF BN B1 B2 BM` at `B = asmBd cS BS.c n (asmRootHt SO.c n n' b₀)`,
at every instance `(d, T)` that occurs, every executed start transition (`AsmExecStart`, costed by
`AsmCoW.startTime`) and every executed resume transition (`AsmExecResume`, costed by
`AsmCoW.resumeTime`) of the transition code `AsmCoW.transitionCode Φ G G'` costs at most
`asmStepBound B BP BL BF BN B1 B2 BM`. -/
theorem asmTransitions_le (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef)
    (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {cS : ℕ} (hBS : BSBounded BS cS)
    (Φ : AsmCoW.Phases BS PF MO (WordRAM.LatticeCoW.hermiteOf O)) (w : ℕ)
    {BP BL BF BN B1 B2 BM : ℕ}
    (hΦ : AsmPhaseTimeLe Φ w G G' (asmBd cS BS.c n (asmRootHt SO.c n n' b₀)) BP BL BF BN B1 B2
      BM) {d : ℕ} {T : AsmTab n n'} (hocc : Step4AsmOccurs PF BS MO O VO GO SO G G' d T) :
    (∀ r', GMachineDriver.AsmExecStart BS PF MO (WordRAM.LatticeCoW.hermiteOf O) G G' d T r' →
      AsmCoW.startTime Φ w G G' r' ≤
        asmStepBound (asmBd cS BS.c n (asmRootHt SO.c n n' b₀)) BP BL BF BN B1 B2 BM) ∧
    ∀ r'' s a, GMachineDriver.AsmExecResume BS PF MO (WordRAM.LatticeCoW.hermiteOf O) G G' d T
      r'' s a → AsmCoW.resumeTime Φ w G s a ≤
        asmStepBound (asmBd cS BS.c n (asmRootHt SO.c n n' b₀)) BP BL BF BN B1 B2 BM := by
  obtain ⟨k', D, X, ρ, X', ρ', W, W', C, hc, hbr, hlab, hC, rfl, rfl⟩ := hocc
  have ctx := asmCtx_of_occurs hPV hPF hG hG' h2 hGH hGH' hBS hc hbr hlab hC
  have hroot := asmInv_root hPV hPF hG hG' h2 hGH hGH' cS hc hbr hlab hC
  set B := asmBd cS BS.c n (asmRootHt SO.c n n' b₀) with hB
  set T := step4AsmTab G G'
    (Req.answer (latticeF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k')
      (shellF PF BS MO (WordRAM.LatticeCoW.hermiteOf O) VO GO SO G G' k'))
    (step4CoFrameOf (WordRAM.LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) C with hT
  have hfacts : ∀ {k : ℕ} {r : AsmTab n n'},
      GMachine.ExecCall (asmCo BS PF MO (WordRAM.LatticeCoW.hermiteOf O) G G') none
        (asmCoFuel BS (WordRAM.LatticeCoW.hermiteOf O) G)
        (asmTabStep BS PF MO (WordRAM.LatticeCoW.hermiteOf O) G G') (C.d + 1) T (k + 1) r →
      AsmTabB B r ∧ (r.pts.dedup.length = r.pts'.dedup.length → r.pts.dedup.length ≠ 0 →
        2 ≤ r.w → AsmNodeB G (WordRAM.LatticeCoW.hermiteOf O) B
          (asmCoFrameOf BS (WordRAM.LatticeCoW.hermiteOf O) G r)
          (GMachine.fuelRec none (asmTabStep BS PF MO (WordRAM.LatticeCoW.hermiteOf O) G G') k)) :=
    fun h => asmNodeB_of_execCall ctx (fun j T hT hw => splitData_of ctx hT hw)
      (fun j T hT => ctx.spanB hT) (fun j k J hJ hk => ctx.ansB hJ hk) hroot h
  refine ⟨fun r' ⟨k, hex⟩ => ?_, fun r'' s a ⟨k, r', hex, hs, ha⟩ => ?_⟩
  · obtain ⟨hTB, hnode⟩ := hfacts hex
    exact (startTime_le_of_node Φ w hΦ hTB hnode).trans (startBd_le_asmStepBound _ _ _ _ _ _ _ _)
  · obtain ⟨-, hnode⟩ := hfacts hex
    rw [ha]
    exact (resumeTime_le_of_node Φ w hΦ hnode _ (r'', s) hs).trans
      (resumeBd_le_asmStepBound _ _ _ _ _ _ _ _)

/-- **Lemma 18 on the word RAM: the time of the assembly code at the instances that occur.** For
positive definite `G`, `G'` with entries of height at most `b₀ ≥ 2`, a point filter with valid
pruned outputs, Lemma 16 with the bounds `BSBounded BS cS`, and phases `Φ` meeting the phase-time
hypotheses `AsmPhaseTimeLe Φ w G G' B BP BL BF BN B1 B2 BM` at the uniform bounds
`B = asmBd cS BS.c n (asmRootHt SO.c n n' b₀)`, the assembly code `assemblyCodeOfPhases Φ` meets
`AsmTimeLe` with `BA = asmTimeBound BS.c n (asmStepBound B BP BL BF BN B1 B2 BM)`. -/
theorem asmTimeLe_of_phases (hPV : PF.ValidOut) (hPF : PF.Pruned) (hG : G.PosDef)
    (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {cS : ℕ} (hBS : BSBounded BS cS)
    (Φ : AsmCoW.Phases BS PF MO (WordRAM.LatticeCoW.hermiteOf O)) (CH : SquareHNFCode O)
    (P : ShellCoW.PointFilterCode PF) (w : ℕ) {BP BL BF BN B1 B2 BM : ℕ}
    (hΦ : AsmPhaseTimeLe Φ w G G' (asmBd cS BS.c n (asmRootHt SO.c n n' b₀)) BP BL BF BN B1 B2
      BM) :
    Step4Bounds.AsmTimeLe
      (⟨CH, P, AsmCoW.assemblyCodeOfPhases Φ⟩ : Step4CoW.Codes BS PF MO O) w VO GO SO G G'
      (asmTimeBound BS.c n
        (asmStepBound (asmBd cS BS.c n (asmRootHt SO.c n n' b₀)) BP BL BF BN B1 B2 BM)) := by
  intro d T hocc
  obtain ⟨hstart, hresume⟩ := asmTransitions_le hPV hPF hG hG' h2 hGH hGH' hBS Φ w hΦ hocc
  have hN := asmCoNodes_le_of_occurs hPV hPF hG hG' h2 hGH hGH' hocc
  obtain ⟨k', D, X, ρ, X', ρ', W, W', C, hc, hbr, hlab, hC, rfl, hT⟩ := hocc
  have hTw : T.w = C.d := by rw [hT]; rfl
  set S := asmStepBound (asmBd cS BS.c n (asmRootHt SO.c n n' b₀)) BP BL BF BN B1 B2 BM with hS
  have htime := AsmCoW.assemblyCodeOfPhases_time_le Φ w hstart hresume
  obtain ⟨hN₁, hN₂⟩ := hN
  rw [hTw] at hN₁ hN₂
  have hpow : 2 ^ (3 * (BS.c + 2) * C.d) ≤ 2 ^ ((BS.c + 2) * n) := by
    refine Nat.pow_le_pow_right (by norm_num) ?_
    calc 3 * (BS.c + 2) * C.d = (BS.c + 2) * (3 * C.d) := by ring
      _ ≤ (BS.c + 2) * n := Nat.mul_le_mul_left _ hN₂
  have h₁ : 2 * asmCoNodes BS PF MO (WordRAM.LatticeCoW.hermiteOf O) G G' (C.d + 1) T * (S + 34) ≤
      2 * (2 ^ ((BS.c + 2) * n) * blockA n ^ 2) * (S + 34) := by
    gcongr
    exact hN₁.trans (Nat.mul_le_mul_right _ hpow)
  show (AsmCoW.assemblyCodeOfPhases Φ).time w G G' C.d T ≤ _
  unfold asmTimeBound
  omega

end Final

end SingleExponentialLIP.WordRAM.AsmBounds
