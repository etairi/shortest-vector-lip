import SingleExponentialLIP.Cost.Step5Heights2

/-!
# The Level-F hypotheses of the Step 5 bounds (Lemma 20 for Step 5)

`Cost/Step5Bounds3.lean` and `Cost/Step5Bounds4.lean` bound the Step 5 transitions of the final
code of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*
relative to two Level-F hypotheses, `Step5CosetHts` (the tuple phase) and `Step5TableHts` (the
table of the cosets `M_{z,z'}`). This module discharges both, with explicit parameters that are
polynomial in `n`, `2^n` and the heights `shellHt`, `answerHt` (as `filterHt`), and states the
Step 5 fields of `SubTimeLe` for the final code with no Level-F hypothesis.

## The parameters

* The rank bound `d = n` (every internal coset is valid).
* `step5M n = 4^{n+1} + 2 n²` generators (the stored answers of the level comparisons may be base
  cases of Step 1 with Gram-graph generators); `step5MP n = 8 n²` generators of the point filter
  outputs (`PointFilter.Pruned` on external products of rank at most `2 n`).
* `step5H = prefixHt n n' (blockA n + 1)² shellHt + tablePieceHt + keptHt` (the gluings, the pieces
  of the table, the cosets `C_w`).
* `step5BetaP = glueBits n step5H (blockA n + 1)² shellHt` bits of the point filter outputs and of
  the descended generators of the gluing steps.
* `filtHt` for the filtered cosets `(G_w ⊕ L_w).withRep r gs` of Eq. (17).

## Main results

* `stars_kept` (the field `kept`): every coset `C_w` is valid over `spanBasis X` with maps into
  `ℤX'` (`tupleCosetF_spec`, Eq. (19)), with at most `2 n²` generators and height at most `keptHt`.
* `stars_filt` (the field `filt`): `G_w ⊕ L_w` is valid (the stars span `U`, the answer of the star
  lattice request lies in `U⊥`, `CosetF.Valid.prod_of_isOrtho`), and every output of a point
  filter with valid outputs (`PointFilter.ValidOut`) gives a coset of height at most `filtHt`
  (`htCoset_withRep_prod_le`, as `step3Finish_facts`) with at most `2 n²` generators.
* **`step5CosetHts_holds`**, **`step5TableHts_holds`**: the two hypotheses, for a point filter with
  valid pruned outputs and positive definite `G`, `G'` with entries of height at most `b₀ ≥ 2`.
* **`subTimeLe_ofStep4_heights`**: `SubTimeLe` for the codes of the final theorem
  (`subTimeLe_ofStep4_full` with both hypotheses discharged, using `h.PF_validOut`,
  `h.PF_pruned`); besides the Step 4 fields, only the point filter hypothesis
  `Step5PointFilterTimeLe` and `2 ≤ w` remain.
-/

namespace SingleExponentialLIP.WordRAM.Step5Heights

open scoped RealInnerProductSpace Matrix
open Algorithm Submodule SingleExponentialLIP.ShellStepBounds
  SingleExponentialLIP.WordRAM.Step5Bounds

variable {n n' : ℕ}

/-! ### The bounds -/

/-- **The height bound of the cosets `C_w`** (Eq. (17)): the reference basis `spanBasis X`
(height `shellHt`), the generators (Lemma 8's (20)) and the representative images in `ℤX'` (at most
`blockA n` target points of height `shellHt`), as `Step4Bounds.asmHt`. -/
def keptHt (c n n' b₀ : ℕ) : ℕ :=
  shellHt c n n' b₀ + answerGenHt n (answerFormHt n (shellHt c n n' b₀)) +
    (blockA n * n' * shellHt c n n' b₀ + cramerExp n' (shellHt c n n' b₀) +
      answerFormHt n (shellHt c n n' b₀) + 2)

/-- The reference-basis bound of the filtered cosets `(G_w ⊕ L_w).withRep r gs`: the named gluing
over at most `(blockA n + 1)²` star points (`gbHt`), the answer of the star lattice request
(`answerHt`). -/
def filtSrcHt (c n n' b₀ : ℕ) : ℕ :=
  gbHt n ((blockA n + 1) * (blockA n + 1)) (shellHt c n n' b₀) + answerHt c n n' b₀

/-- **The height bound of the filtered cosets** `(G_w ⊕ L_w).withRep r gs` of the cosets `C_w`
(as `filterHt` for Step 3): the reference bases (`filtSrcHt`), the generators (Lemma 8's (20)) and
the representative images (`answerHt_ht_rep_le` with the target star points and the target chain
points of the star lattice request, at most `(blockA n + 1)² + n blockA n` points of height
`shellHt`). -/
def filtHt (c n n' b₀ : ℕ) : ℕ :=
  filtSrcHt c n n' b₀ + answerGenHt n (answerFormHt n (filtSrcHt c n n' b₀)) +
    (((blockA n + 1) * (blockA n + 1) + n * blockA n) * n' * shellHt c n n' b₀ +
      cramerExp n' (filtSrcHt c n n' b₀) + answerFormHt n (filtSrcHt c n n' b₀) + 2)

/-- **The generator bound** of the internal cosets of Step 5: `4^{n+1} + 2 n²` (the stored answers
of the level comparisons, `length_gens_le_of_lipAnswerBounds`; pruned lists have at most `2 n²`). -/
def step5M (n : ℕ) : ℕ := 4 ^ (n + 1) + 2 * (n * n)

/-- **The height bound** of the internal cosets of Step 5: the gluings over at most
`(blockA n + 1)²` points (`prefixHt`), the pieces of the cosets `M_{z,z'}` (`tablePieceHt`) and the
cosets `C_w` (`keptHt`). -/
def step5H (c n n' b₀ : ℕ) : ℕ :=
  prefixHt n n' ((blockA n + 1) * (blockA n + 1)) (shellHt c n n' b₀) + tablePieceHt c n n' b₀ +
    keptHt c n n' b₀

/-- **The generator bound of the point filter outputs** of Step 5: `8 n²` (`PointFilter.Pruned` on
external products of rank at most `2 n`). -/
def step5MP (n : ℕ) : ℕ := 8 * (n * n)

/-- **The bit bound of the point filter outputs** of the gluing steps of Step 5
(`glueBits` at `step5H`). -/
def step5BetaP (c n n' b₀ : ℕ) : ℕ :=
  glueBits n (step5H c n n' b₀) ((blockA n + 1) * (blockA n + 1)) (shellHt c n n' b₀)

/-! ### The cosets `C_w` and their filtered cosets -/

/-- The concatenated source stars are the stars of the pivots. -/
theorem piecePts_srcP (G : Matrix (Fin n) (Fin n) ℚ) (fr : Step5CoFrame n n') :
    piecePts (Step5TuplesW.TupStepW.srcP G fr) =
      starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs := by
  rw [piecePts, Step5TuplesW.TupStepW.ofFn_srcP]
  rfl

/-- The concatenated target stars of a tuple with one entry per pivot are its stars. -/
theorem piecePts_tgtP (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n')
    {ws : List (Vec n')} (h : ws.length = fr.zs.length) :
    piecePts (Step5TuplesW.TupStepW.tgtP G' fr ws) =
      starsOfF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2') ws := by
  rw [piecePts, Step5TuplesW.TupStepW.ofFn_tgtP G' fr h]
  rfl

/-- The stars of points of `X` lie in `X`. -/
theorem mem_of_mem_starsOfF {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 s : ℚ}
    {zs : List (Vec n)} (hzs : ∀ z ∈ zs, z ∈ X) {x : Vec n}
    (hx : x ∈ starsOfF G X rho2 s zs) : x ∈ X := by
  simp only [starsOfF, List.mem_flatMap] at hx
  obtain ⟨z, hz, hx⟩ := hx
  rcases step5_mem_starF hx with rfl | hx
  · exact hzs _ hz
  · exact hx

section Tuples

variable {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle} {O : SquareHNFOracle}
  {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The cosets `C_w` of an executed Step 5 call are bounded** (the field `kept` of
`Step5CallHts`): every coset `C_w` of a tuple with a nonempty named gluing is valid over
`spanBasis X` with maps into `ℤX'` (`tupleCosetF_spec`, Eq. (19)), so it has rank at most `n`, at
most `2 n²` generators (`PointFilter.Pruned`) and height at most `keptHt`. -/
theorem stars_kept (hPFp : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {k' D : ℕ}
    {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hc : LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars) {t : ℕ}
    (htj : t < (Step5TuplesW.jsF G' (step5CoFrameOf G (D, X, X', ρ, ρ'))).length)
    {Gw C : CosetF n n'}
    (hg : step5CoGlue PF MO (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
      (step5Table PF MO (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')))
      (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t) = some Gw)
    (hC : step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
      (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t) Gw
      (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (step5CoLatticeReq (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
          (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t))) = some C) :
    CosetBd n (2 * (n * n)) (keptHt SO.c n n' b₀) C := by
  classical
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbQ' : ∀ j, tgtVec n G' j ∈ pairForm G G' := fun j => tgtVec_mem_pairForm j
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  obtain ⟨hinv, hρ, hρ', -⟩ := stars_basic hG hG' hc hbr
  have hsX := realize_thresholdF hb hbli hρ hinv.nodup
  have hsX' := realize_thresholdF hb' hbli' hρ' hinv.nodup'
  have hf := shellReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc
  have hp := step5PivotFacts_of_lipExecCall hG hG' hc hbr
  have hff := frameFacts_of_facts h2 hf hp
  have hn : 1 ≤ n := hf.one_le.trans hf.le_left
  have hn' : 1 ≤ n' := hf.one_le.trans hf.le_right
  obtain ⟨hwlen, hwsub⟩ := wsT_facts G' (fr := step5CoFrameOf G (D, X, X', ρ, ρ')) hinv.nodup' htj
  have hws : ∀ i : Fin (step5CoFrameOf G (D, X, X', ρ, ρ')).zs.length,
      (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t).getD i 0 ∈
        Step5TuplesW.tgtF G' (step5CoFrameOf G (D, X, X', ρ, ρ')) := fun i => by
    have hi : (i : ℕ) <
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t).length :=
      lt_of_lt_of_eq i.2 hwlen.symm
    rw [List.getD_eq_getElem _ _ hi]
    exact hwsub _ (List.getElem_mem hi)
  -- `C` is `tupleCosetF` with the lattice solver of the answers
  have hC' := hC
  rw [← tupleCosetF_eq_step5CoTupleCoset PF MO _ G G' _ _ _ _ hg] at hC'
  -- the star lattice call is correct (it is an executed call)
  have hlat := stars_lattice_lipExecCall hc hbr htj hg
  have hok := ExecCallOK.of_lipExecCall PF BS MO _ VO GO SO hG hG' hlat
  obtain ⟨hKli, hK'li, hfuel⟩ := execCallOK_lattice.1 hok
  have hLs := latticeCallSpec_latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO hQ hQ hb hb'
    hbQ hbQ' hbli hbli' hKli hK'li hfuel
  obtain ⟨-, hsome⟩ := tupleCosetF_spec PF MO (LatticeCoW.hermiteOf O) hQ hQ hb hb' hbQ hbQ' hbli
    hbli' hρ hρ' hsX hsX' (fun z hz => hff.zs_sub z hz)
    (fun w hw => FrameFacts.mem_tgtF (hwsub w hw)) hwlen
    (fun i => stars_tuple_optRealizes hG hG' hc hbr hws i) (fun _ _ => hLs)
  obtain ⟨hv, hsrc, hR⟩ := hsome C hC'
  have hdn : C.d ≤ n := by
    have := hv.linearIndependent.fintype_card_le_finrank
    simpa using this
  -- the maps send the reference basis into `ℤX'`
  have hmem : ∀ k, C.src k ∈ spanBasis (LatticeCoW.hermiteOf O) X := fun k => by
    rw [← hsrc]
    exact List.mem_ofFn.2 ⟨k, rfl⟩
  have hmaps : ∀ g ∈ C.group, ∀ i, C.image g i ∈ span ℤ {x | x ∈ X'} := by
    intro g hg i
    refine answerHt_mem_span_int_of_realize_mem hbli' (answerHt_realize_image_mem hb hb' hv hR
      (S := (latticeOf (tgtVec n G') X' : Set (EuclideanSpace ℝ (Fin (n + n')))))
      (fun u hu k => ?_) hg i)
    have h1 : realize (srcVec G n') (C.src k) ∈ AddSubgroup.closure
        (((X.map (realize (srcVec G n'))).toFinset : Finset (EuclideanSpace ℝ (Fin (n + n')))) :
          Set (EuclideanSpace ℝ (Fin (n + n')))) := by
      have := realize_mem_latticeOf_of_mem_spanBasis (b := srcVec G n') _ (hmem k)
      rwa [latticeOf, ← coe_toFinset_map_realize] at this
    have h2 := answerHt_apply_mem_closure u hu.1 h1
    have e : AddSubgroup.closure (((X'.map (realize (tgtVec n G'))).toFinset :
        Finset (EuclideanSpace ℝ (Fin (n + n')))) : Set (EuclideanSpace ℝ (Fin (n + n')))) =
        latticeOf (tgtVec n G') X' := by
      rw [coe_toFinset_map_realize]
      rfl
    rw [← e]
    exact h2
  -- the generators: the point filter output, pruned
  have hglen : C.gens.length ≤ 2 * (n * n) := by
    unfold step5CoTupleCoset at hC
    obtain ⟨Lw, -, hC⟩ := Option.bind_eq_some_iff.1 hC
    obtain ⟨p, hrun, hreb⟩ := Option.bind_eq_some_iff.1 hC
    obtain ⟨hd₁, hg₁⟩ := answerHt_rebaseList_d_gens hreb
    have hv₁ := answerHt_valid_of_rebaseList hreb hv
    have hPD : ((Gw.prod Lw).gram G).PosDef := CosetF.posDef_gram hb hbli hv₁.linearIndependent
    have h1 := hPFp G G' (Gw.prod Lw) _ _ p.1 p.2 hrun hPD hv₁.isQIsometry
    have h3 := answerHt_log_three_pow_le ((Gw.prod Lw).d * (Gw.prod Lw).d)
    have hd₂ : (Gw.prod Lw).d ≤ n := by
      have : (Gw.prod Lw).d = C.d := hd₁.symm
      omega
    have h4 : (Gw.prod Lw).d * (Gw.prod Lw).d ≤ n * n := Nat.mul_le_mul hd₂ hd₂
    have h5 : C.gens.length = p.2.length := hg₁
    omega
  -- the heights
  have hsrcH : ∀ i k, ht (C.src i k) ≤ (shellHt SO.c n n' b₀) := fun i k => hf.htSpan _ (hmem i) k
  have hX'A : X'.length ≤ blockA n :=
    hf.length_le'.trans (LatticeStepBounds.blockA_mono hf.le_left)
  refine ⟨hdn, hglen, htCoset_le_iff.2 ⟨fun i k => (hsrcH i k).trans ?_, fun i a => ?_,
    fun g hg i j => ?_⟩⟩
  · unfold keptHt
    omega
  · have h1 := answerHt_ht_rep_le hb' hbli' hv hmaps hf.htX' hf.htG' hf.htG hsrcH i a
    have h2 : X'.length * n' * (shellHt SO.c n n' b₀) ≤ blockA n * n' * (shellHt SO.c n n' b₀) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hX'A)
    unfold keptHt
    omega
  · have h1 := answerHt_ht_gen_le hb hbli hv hf.htG hsrcH hdn (Subgroup.subset_closure hg) i j
    unfold keptHt
    omega

/-- **The filtered cosets of the cosets `C_w` of an executed Step 5 call are bounded** (the field
`filt` of `Step5CallHts`): for a tuple with a nonempty named gluing `G_w` and a nonempty answer
`L_w` of its star lattice request, `G_w ⊕ L_w` is valid (the stars span `U`, the lattice lies in
`U⊥`, `CosetF.Valid.prod_of_isOrtho`), so every output `(r, gs)` of a point filter with valid
pruned outputs gives a coset of height at most `filtHt` (as `step3Finish_facts`) with at most
`2 n²` generators. -/
theorem stars_filt (hPV : PF.ValidOut) (hPFp : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef)
    {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀)
    {k' D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hc : LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars) {t : ℕ}
    (htj : t < (Step5TuplesW.jsF G' (step5CoFrameOf G (D, X, X', ρ, ρ'))).length)
    {Gw Lw : CosetF n n'}
    (hg : step5CoGlue PF MO (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
      (step5Table PF MO (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')))
      (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t) = some Gw)
    (hLw : Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
      (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
      (step5CoLatticeReq (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t)) = some Lw)
    {p : (Fin (Gw.prod Lw).d → Vec n') × List (GL (Fin (Gw.prod Lw).d) ℤ)}
    (hp : PF.run G G' (Gw.prod Lw) (pivotRecordsF (step5CoFrameOf G (D, X, X', ρ, ρ')).X
      (step5CoFrameOf G (D, X, X', ρ, ρ')).zs)
      (pivotRecordsF (step5CoFrameOf G (D, X, X', ρ, ρ')).X'
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t)) = some p) :
    htCoset ((Gw.prod Lw).withRep p.1 p.2) ≤ filtHt SO.c n n' b₀ ∧ p.2.length ≤ 2 * (n * n) := by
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
  have hpv := step5PivotFacts_of_lipExecCall hG hG' hc hbr
  have hff := frameFacts_of_facts h2 hf hpv
  have hn : 1 ≤ n := hf.one_le.trans hf.le_left
  have hn' : 1 ≤ n' := hf.one_le.trans hf.le_right
  have hnn : 1 ≤ n + n' := by omega
  obtain ⟨hwlen, hwsub⟩ := wsT_facts G' (fr := step5CoFrameOf G (D, X, X', ρ, ρ')) hinv.nodup' htj
  have hws : ∀ i : Fin (step5CoFrameOf G (D, X, X', ρ, ρ')).zs.length,
      (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t).getD i 0 ∈
        Step5TuplesW.tgtF G' (step5CoFrameOf G (D, X, X', ρ, ρ')) := fun i => by
    have hi : (i : ℕ) <
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t).length :=
      lt_of_lt_of_eq i.2 hwlen.symm
    rw [List.getD_eq_getElem _ _ hi]
    exact hwsub _ (List.getElem_mem hi)
  -- the named gluing is a correct piece over the stars
  have hgl := glueF_of_step5CoGlue hg
  obtain ⟨hGok, -⟩ := glueF_pieceOK PF MO (LatticeCoW.hermiteOf O) hb hb' hbli hbli'
    (fun i c hci => stars_tuplePiece hG hG' hc hbr hws i hci) hgl
  -- the answer of the star lattice call
  have hlat := stars_lattice_lipExecCall hc hbr htj hg
  have hok := ExecCallOK.of_lipExecCall PF BS MO _ VO GO SO hG hG' hlat
  obtain ⟨hKli, hK'li, hfuel⟩ := execCallOK_lattice.1 hok
  have hLs := latticeCallSpec_latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO hQ hQ hb hb' hbQ
    hbQ' hbli hbli' hKli hK'li hfuel
  obtain ⟨hLv, hLr⟩ := hLs.valid_realizes Lw hLw
  -- `G_w ⊕ L_w` is valid: the stars span `U`, the answer lies in `U⊥` (and likewise in `X'`)
  have hzsX : ∀ z ∈ (step5CoFrameOf G (D, X, X', ρ, ρ')).zs, z ∈ X := fun z hz => hff.zs_sub z hz
  have hwsX' : ∀ w ∈ Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t,
      w ∈ X' := fun w hw => FrameFacts.mem_tgtF (hwsub w hw)
  have hGsrc : span ℝ (realize (srcVec G n') '' {x | x ∈ starsOfF G X ρ (thresholdF G X ρ)
      (step5CoFrameOf G (D, X, X', ρ, ρ')).zs}) = Gw.srcSpan (srcVec G n') := by
    have h := hGok.srcSpan_eq
    rw [piecePts_srcP] at h
    exact h
  have hGrep : span ℝ (realize (tgtVec n G') '' {x | x ∈ starsOfF G' X' ρ' (thresholdF G' X' ρ')
      (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t)}) =
      Gw.repSpan (tgtVec n G') := by
    have h := hGok.repSpan_eq
    rw [piecePts_tgtP G' _ hwlen] at h
    exact h
  have hUJ : span ℝ (realize (srcVec G n') '' {x | x ∈ starsOfF G X ρ (thresholdF G X ρ)
      (step5CoFrameOf G (D, X, X', ρ, ρ')).zs}) ≤
      latticeSpan (latticeOf (srcVec G n') (spanBasis (LatticeCoW.hermiteOf O) X)) := by
    rw [latticeOf_spanBasis, latticeOf, latticeSpan_closure]
    exact span_mono (Set.image_mono fun x hx => mem_of_mem_starsOfF hzsX hx)
  have hUJ' : span ℝ (realize (tgtVec n G') '' {x | x ∈ starsOfF G' X' ρ' (thresholdF G' X' ρ')
      (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t)}) ≤
      latticeSpan (latticeOf (tgtVec n G') (spanBasis (LatticeCoW.hermiteOf O) X')) := by
    rw [latticeOf_spanBasis, latticeOf, latticeSpan_closure]
    exact span_mono (Set.image_mono fun x hx => mem_of_mem_starsOfF hwsX' hx)
  have hL1 : latticeSpan (latticeOf (srcVec G n') (projBasis (LatticeCoW.hermiteOf O) G
      (spanBasis (LatticeCoW.hermiteOf O) X) (starsOfF G X ρ (thresholdF G X ρ)
        (step5CoFrameOf G (D, X, X', ρ, ρ')).zs))) = Lw.srcSpan (srcVec G n') := hLr.1
  have hL2 : latticeSpan (latticeOf (tgtVec n G') (projBasis (LatticeCoW.hermiteOf O) G'
      (spanBasis (LatticeCoW.hermiteOf O) X') (starsOfF G' X' ρ' (thresholdF G' X' ρ')
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t)))) =
      Lw.repSpan (tgtVec n G') := hLr.2.1
  have hVW : Gw.srcSpan (srcVec G n') ⟂ Lw.srcSpan (srcVec G n') := by
    have h := isOrtho_latticeSpan_projAway hUJ
    rw [← latticeOf_projBasis (LatticeCoW.hermiteOf O) hQ hb hbQ, hL1, hGsrc] at h
    exact h
  have hVW' : Gw.repSpan (tgtVec n G') ⟂ Lw.repSpan (tgtVec n G') := by
    have h := isOrtho_latticeSpan_projAway hUJ'
    rw [← latticeOf_projBasis (LatticeCoW.hermiteOf O) hQ hb' hbQ', hL2, hGrep] at h
    exact h
  have hPv : (Gw.prod Lw).Valid G G' :=
    CosetF.Valid.prod_of_isOrtho hb hb' hbli hGok.valid hLv hVW hVW'
  have hPD : ((Gw.prod Lw).gram G).PosDef := CosetF.posDef_gram hb hbli hPv.linearIndependent
  have hdn : (Gw.prod Lw).d ≤ n := by
    have := hPv.linearIndependent.fintype_card_le_finrank
    simpa using this
  -- the filtered coset
  obtain ⟨hv, hmaps⟩ := hPV G G' (Gw.prod Lw) _ _ p.1 p.2 hPv hPD hp
  have hglen : p.2.length ≤ 2 * (n * n) := by
    have h1 := hPFp G G' (Gw.prod Lw) _ _ p.1 p.2 hp hPD hv.isQIsometry
    have h3 := answerHt_log_three_pow_le ((Gw.prod Lw).d * (Gw.prod Lw).d)
    have h4 : (Gw.prod Lw).d * (Gw.prod Lw).d ≤ n * n := Nat.mul_le_mul hdn hdn
    omega
  refine ⟨?_, hglen⟩
  -- the maps of the two factors
  have hm₁ : ∀ g ∈ Gw.group, ∀ i, Gw.image g i ∈ span ℤ {x | x ∈ piecePts
      (Step5TuplesW.TupStepW.tgtP G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t))} :=
    fun g hg i => hGok.image_mem_span hb hb' hbli'
      (fun j => realize_mem_latticeOf_of_mem_spanBasis _ (glueF_src_mem hgl j)) hg i
  obtain ⟨-, -, -, hm₂, -⟩ := latticeF_answer_spec PF BS MO (LatticeCoW.hermiteOf O) VO GO SO hQ hQ
    hb hb' hbQ hbQ' hbli hbli' hPFp hok hLw
  -- the heights of the reference bases
  have hans := lipAnswerBounds_of_lipExecCall PF BS MO VO GO SO (SquareHNFOracle.toHNFOracle O)
    hPFp hG hG' h2 hGH hGH' hlat hLw
  have hLht := htCoset_le_of_lipAnswerBounds hans hn
  obtain ⟨hs₁, hs₂⟩ := srcP_facts hff
  obtain ⟨ht₁, ht₂⟩ := tgtP_facts hff (Step5TuplesW.decodeF
    (step5CoFrameOf G (D, X, X', ρ, ρ')).zs.length
    (Step5TuplesW.clF G' (step5CoFrameOf G (D, X, X', ρ, ρ'))) t)
  have hzA : (step5CoFrameOf G (D, X, X', ρ, ρ')).zs.length * (blockA n + 1) ≤
      (blockA n + 1) * (blockA n + 1) := Nat.mul_le_mul_right _ (hff.len_zs.trans (Nat.le_succ _))
  have hP₁len :
      (piecePts (Step5TuplesW.TupStepW.srcP G (step5CoFrameOf G (D, X, X', ρ, ρ')))).length ≤
        (blockA n + 1) * (blockA n + 1) :=
    (step5_length_piecePts_restrF_le hs₁ _ le_rfl).trans hzA
  have hT₁len : (piecePts (Step5TuplesW.TupStepW.tgtP G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
      (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t))).length ≤
      (blockA n + 1) * (blockA n + 1) :=
    (step5_length_piecePts_restrF_le ht₁ _ le_rfl).trans hzA
  have hP₁H := step5_ht_piecePts_restrF hs₂ _ le_rfl
  have hT₁H := step5_ht_piecePts_restrF ht₂ _ le_rfl
  have hUA : lipCallHt SO.c n n' b₀ ≤ answerHt SO.c n n' b₀ := lipCallHt_le_answerHt hnn
  have hAF : answerHt SO.c n n' b₀ ≤ filtSrcHt SO.c n n' b₀ := by unfold filtSrcHt; omega
  have hGA : ∀ i j, ht (G i j) ≤ filtSrcHt SO.c n n' b₀ := fun i j =>
    (((hGH i j).trans (le_lipCallHt hnn)).trans hUA).trans hAF
  have hG'A : ∀ i j, ht (G' i j) ≤ filtSrcHt SO.c n n' b₀ := fun i j =>
    (((hGH' i j).trans (le_lipCallHt hnn)).trans hUA).trans hAF
  have hsrc : ∀ i k, ht ((Gw.prod Lw).src i k) ≤ filtSrcHt SO.c n n' b₀ := by
    intro i k
    induction i using Fin.addCases with
    | left i =>
      rw [CosetF.prod_src_castAdd]
      refine (step5_ht_spanBasis_le O hP₁len hP₁H _ (glueF_src_mem hgl i) k).trans ?_
      unfold filtSrcHt
      omega
    | right i =>
      rw [CosetF.prod_src_natAdd]
      exact ((htCoset_le_iff.1 hLht).1 i k).trans hAF
  -- the target chain points of the star lattice call
  obtain ⟨d₁, hex₁⟩ := ReachedReq.of_lipExecCall PF BS MO _ VO GO SO G G' hlat
  obtain ⟨-, -, hKn, -, -, hK'U⟩ := latticeStepBounds_execLattice_facts hG hG' h2 hGH hGH' hex₁
  have hk1 : 1 ≤ k' := by
    unfold fuelBound at hfuel
    omega
  have hlen₁ := length_eq_of_latticeF hk1 hLw
  have hG'U : ∀ i j, ht (G' i j) ≤ lipCallHt SO.c n n' b₀ := fun i j =>
    (hGH' i j).trans (le_lipCallHt hnn)
  have hT₂H : ∀ x ∈ chainPtsF (LatticeCoW.hermiteOf O) VO G'
      (step5LatticeArgsF (LatticeCoW.hermiteOf O) G G' X X' ρ ρ' (greedyPivotsF G X ρ)
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t)).1.length
      (step5LatticeArgsF (LatticeCoW.hermiteOf O) G G' X X' ρ ρ' (greedyPivotsF G X ρ)
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t)).2, ∀ k,
      ht (x k) ≤ shellHt SO.c n n' b₀ := by
    intro x hx k
    rcases Nat.eq_zero_or_pos (step5LatticeArgsF (LatticeCoW.hermiteOf O) G G' X X' ρ ρ'
        (greedyPivotsF G X ρ)
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t)).1.length with
      h0 | hpos
    · rw [h0, chainPtsF_zero] at hx
      exact absurd hx List.not_mem_nil
    obtain ⟨j, hj⟩ := answerHt_exists_of_mem_chainPtsF hx
    have hx' := (isBlockPts_shellOf (LatticeCoW.hermiteOf O) VO G' _ j).ht_le hQ hb' hbQ' hbli'
      hK'li hG'U hK'U hj k
    rw [← hlen₁] at hx'
    exact hx'.trans (block_hts_le_shellHt (c := SO.c) (n := n) (n' := n') (b₀ := b₀) (m := n')
      hn' (by omega) hpos hKn).1
  have hT₂len : (chainPtsF (LatticeCoW.hermiteOf O) VO G'
      (step5LatticeArgsF (LatticeCoW.hermiteOf O) G G' X X' ρ ρ' (greedyPivotsF G X ρ)
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t)).1.length
      (step5LatticeArgsF (LatticeCoW.hermiteOf O) G G' X X' ρ ρ' (greedyPivotsF G X ρ)
        (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t)).2).length ≤
      n * blockA n := by
    refine (answerHt_length_chainPtsF_le (LatticeCoW.hermiteOf O) VO hQ hb' hbQ' hbli' _
      hK'li).trans ?_
    rw [← hlen₁]
    exact Nat.mul_le_mul hKn (LatticeStepBounds.blockA_mono hKn)
  exact htCoset_withRep_prod_le hb hbli hb' hbli' hm₁ hm₂ hv hmaps hGA hG'A hsrc hdn
    (fun x hx k => (List.mem_append.1 hx).elim (fun h => hT₁H x h k) (fun h => hT₂H x h k))
    (by rw [List.length_append]; exact Nat.add_le_add hT₁len hT₂len)

end Tuples

/-! ### The two Level-F hypotheses of the Step 5 bounds -/

section Hyps

variable {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle} {O : SquareHNFOracle}
  {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- `step5H` bounds the heights of the pieces of the table, of the gluings and of the cosets
`C_w`. -/
theorem step5H_bounds (c n n' b₀ : ℕ) :
    tablePieceHt c n n' b₀ ≤ step5H c n n' b₀ ∧
      prefixHt n n' ((blockA n + 1) * (blockA n + 1)) (shellHt c n n' b₀) ≤ step5H c n n' b₀ ∧
      keptHt c n n' b₀ ≤ step5H c n n' b₀ := by
  unfold step5H
  omega

/-- **Lemma 20 for the cosets of the tuple phase of Step 5** (the hypothesis `Step5CosetHts` of
`Cost/Step5Bounds3.lean`, discharged): for a point filter with valid pruned outputs and positive
definite `G`, `G'` with entries of height at most `b₀ ≥ 2`, every executed Step 5 call meets
`Step5CallHts` at the rank bound `d = n`, `m = step5M n`, `h = step5H`, `mP = step5MP n`,
`βP = step5BetaP` and `FH = filtHt`. -/
theorem step5CosetHts_holds (hPV : PF.ValidOut) (hPFp : PF.Pruned) (hG : G.PosDef)
    (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) :
    Step5CosetHts PF BS MO O VO GO SO G G' n (step5M n) (step5H SO.c n n' b₀) (step5MP n)
      (step5BetaP SO.c n n' b₀) (filtHt SO.c n n' b₀) := by
  intro k' D X ρ X' ρ' hc hbr
  obtain ⟨hb1, hb2, hb3⟩ := step5H_bounds SO.c n n' b₀
  refine ⟨fun t htj => ?_, fun t htj Gw Lw hg hLw p hp => ?_, fun t htj Gw C hg hC => ?_⟩
  · exact stars_glueHts hPFp hG hG' h2 hGH hGH' hc hbr le_rfl hb1 hb2 le_rfl le_rfl htj
  · obtain ⟨e1, e2⟩ := stars_filt hPV hPFp hG hG' h2 hGH hGH' hc hbr htj hg hLw hp
    refine ⟨e1, e2.trans ?_⟩
    unfold step5MP
    omega
  · exact cosetBd_mono (stars_kept hPFp hG hG' h2 hGH hGH' hc hbr htj hg hC) le_rfl
      (Nat.le_add_left _ _) hb3

/-- **Lemma 20 for the cosets of the table of Step 5** (the hypothesis `Step5TableHts` of
`Cost/Step5Bounds4.lean`, discharged): for a pruned point filter and positive definite `G`, `G'`
with entries of height at most `b₀ ≥ 2`, the gluings of the pieces of every `M_{z,z'}` of every
executed Step 5 call meet `GlueHts` at `d = n`, `m = step5M n`, `h = step5H`, `mP = step5MP n` and
`βP = step5BetaP`. -/
theorem step5TableHts_holds (hPFp : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) :
    Step5TableHts PF BS MO O VO GO SO G G' n (step5M n) (step5H SO.c n n' b₀) (step5MP n)
      (step5BetaP SO.c n n' b₀) := by
  intro k' D X ρ X' ρ' hc hbr z hz z' hz'
  obtain ⟨hb1, hb2, -⟩ := step5H_bounds SO.c n n' b₀
  have hf := shellReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc
  have hp := step5PivotFacts_of_lipExecCall hG hG' hc hbr
  have hff := frameFacts_of_facts h2 hf hp
  exact stars_tableHts hPFp hG hG' h2 hGH hGH' hc hbr le_rfl hb1 hb2 le_rfl le_rfl
    (hff.zs_sub z hz) (FrameFacts.mem_tgtF hz')

end Hyps

/-! ### The Step 5 fields of `SubTimeLe` for the final code -/

open Cslib.WordRAM SingleExponentialLIP.WordRAM.ShellStepBounds in

/-- **`SubTimeLe` for the codes of the final theorem with no Level-F hypothesis on Step 5**
(`StepCodes.ofStep4`, Step 5 code `step5CodeFull h.glueCodes a.G a.G'`): `subTimeLe_ofStep4_full`
with `Step5CosetHts` and `Step5TableHts` discharged (`step5CosetHts_holds`,
`step5TableHts_holds`, using `h.PF_validOut` and `h.PF_pruned`) at the rank bound `d = n` and the
explicit bounds `step5M`, `step5H`, `step5MP`, `step5BetaP`, `filtHt`. Besides the Step 4 fields
`start4`, `resume4`, only the point filter hypothesis `Step5PointFilterTimeLe` and `2 ≤ w`
remain. -/
theorem subTimeLe_ofStep4_heights (h : CitedResults) (D4 : TopLevelW.CodeData)
    (step4 : ∀ a : Instance, Step4Code h a)
    (step4_codeData : ∀ a : Instance, TopLevelW.codeData (step4 a).T4 = D4) (a : Instance)
    (hG : a.G.PosDef) (hG' : a.G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (a.G i j) ≤ b₀) (hGH' : ∀ i j, ht (a.G' i j) ≤ b₀) {w : ℕ} (hw : 2 ≤ w)
    {B4 PB : ℕ}
    (start4 : ∀ (D : ℕ) (X : List (Vec a.n)) (ρ : ℚ) (X' : List (Vec a.n')) (ρ' : ℚ)
      (W : List (Vec a.n)) (W' : List (Vec a.n')),
      LipExecStart h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G'
        (.shell D X ρ X' ρ') →
      branchF h.SO (LatticeCoW.hermiteOf h.O) D a.G a.G' X X' ρ ρ' = .cut4 W W' →
      (step4 a).T4.startTime w (D, X, X', W, W') ≤ B4)
    (resume4 : ∀ (r'' : Req a.n a.n')
      (s : (step4Co h.BS h.PF h.MO (LatticeCoW.hermiteOf h.O) a.G a.G').σ) (ans : Ans a.n a.n'),
      LipExecResume h.PF h.BS h.MO (LatticeCoW.hermiteOf h.O) h.VO h.GO h.SO a.G a.G' r''
        (Sum.inr (Sum.inr (Sum.inl s))) ans →
      (step4 a).T4.resumeTime w s ans ≤ B4)
    (hPF : Step5PointFilterTimeLe h.P w a.G a.G' (blockA a.n) (shellHt h.SO.c a.n a.n' b₀) a.n
      (step5M a.n) (step5H h.SO.c a.n a.n' b₀) a.n (4 ^ (a.n + 1) + 2 * (a.n * a.n))
      (answerHt h.SO.c a.n a.n' b₀) PB) :
    SubTimeLe ((StepCodes.ofStep4 h D4 step4 step4_codeData).subCodes a) h.VO h.GO w B4
      (step5Bound h.CH.c h.MC a.n a.n' (blockA a.n) (2 ^ (32 * a.n)) (shellHt h.SO.c a.n a.n' b₀)
        a.n (step5M a.n) (step5H h.SO.c a.n a.n' b₀) a.n (4 ^ (a.n + 1) + 2 * (a.n * a.n))
        (filtHt h.SO.c a.n a.n' b₀) (step5MP a.n) (step5BetaP h.SO.c a.n a.n' b₀) PB
        (mtabBound h.CH.c h.MC a.n a.n' (blockA a.n) (shellHt h.SO.c a.n a.n' b₀)
          (blockA a.n * (blockA a.n * blockA a.n))
          (centDig a.n a.n' (blockA a.n) (shellHt h.SO.c a.n a.n' b₀))
          (4 ^ (a.n + 1) + 2 * (a.n * a.n)) a.n (step5M a.n) (step5H h.SO.c a.n a.n' b₀)
          (step5MP a.n) (step5BetaP h.SO.c a.n a.n' b₀) PB)) :=
  subTimeLe_ofStep4_full h D4 step4 step4_codeData a hG hG' h2 hGH hGH' hw start4 resume4 hPF
    (step5CosetHts_holds h.PF_validOut h.PF_pruned hG hG' h2 hGH hGH')
    (step5TableHts_holds h.PF_pruned hG hG' h2 hGH hGH')

end SingleExponentialLIP.WordRAM.Step5Heights
