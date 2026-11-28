import SingleExponentialLIP.Cost.Step5Bounds2
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples11

/-!
# The Step 5 fields of `SubTimeLe` (Theorem 3, Lemma 20, Eq. (34))

`Cost/ShellStepBounds2.lean` bounds the shell transitions of the driver of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors* given the hypothesis
`ShellStepBounds.SubTimeLe S VO GO w B4 B5` on the transition codes `S.T4`, `S.T5` of Steps 4 and
5 at the executed states. This module proves its Step 5 fields `start5` and `resume5` for the code
`Step5TuplesW.step5Code K G G' SM` with the explicit bound `step5Bound` of
`Cost/Step5Bounds.lean`, at

* `A = blockA n` points per side, the uniform height `H = shellHt c n n' b₀` of the shell requests
  (Lemma 20) and `T = 2^{32 n}` candidate tuples (Eq. (34): `|X|^k ≤ 2^{32 d}`,
  `Cost/Step5Bounds2.lean`);
* the answers of the star lattice requests: rank at most `n`, at most `4^{n+1} + 2 n²` generators,
  height at most `answerHt c n n' b₀` (`Cost/AnswerHeights.lean`, needing `PF.Pruned`);

under three hypotheses on the arguments that occur:

* **`Step5PointFilterTimeLe K.P w G G' …  PB`** (`Cost/Step5Bounds.lean`): the point filter costs
  at most `PB` on the gluing steps and on the cosets `C_w`;
* **`MTabTimeLe SM … w BM`**: the table routine costs at most `BM` at the frame and the stored
  answers of every executed Step 5 call;
* **`Step5CosetHts … d m h mP βP FH`** (Level F, Lemma 20 for the internal cosets of Step 5): in
  every executed Step 5 call, the named gluings of all tuples meet `GlueHts` (the prefix gluings
  and the table cosets have rank `≤ d`, at most `m` generators, height `≤ h`; the point filter
  outputs of the gluing steps have at most `mP` generators and entries of at most `βP` bits), the
  filtered cosets `(G_w ⊕ L_w)` of the cosets `C_w` have height `≤ FH` and at most `mP`
  generators, and the cosets `C_w` meet `CosetBd d m h`.

## Main results

* **`start5_le`**, **`resume5_le`**: exactly the fields `start5`, `resume5` of `SubTimeLe` for
  `step5Code K G G' SM` and `B5 = step5Bound …`.
* **`subTimeLe_of_step5`**: `SubTimeLe` for `Step5TuplesW.subCodes T4 arg4 … (tupSpecOf K G G' SM)`
  from the Step 4 fields and the hypotheses above.
* **`subTimeLe_ofStep4`**: the same for the codes of the final theorem,
  `(StepCodes.ofStep4 h D4 step4 step4_codeData).subCodes a`, whose Step 5 code is
  `Step5TuplesW.step5CodeFull h.glueCodes a.G a.G'` (the table routine `mtabSpec`), with
  `PF.Pruned` from `h.PF_pruned`.
-/

namespace SingleExponentialLIP.WordRAM.Step5Bounds

open Cslib.WordRAM Algorithm SingleExponentialLIP.ShellStepBounds
  SingleExponentialLIP.WordRAM.ShellStepBounds

variable {n n' : ℕ}

/-! ### The hypotheses on the arguments that occur -/

/-- **Uniform bounds on the cosets of the tuple phase of a Step 5 call** with frame `fr`, the
requests answered by `f` (a Level-F statement): for the tuple `w = wsT G' fr t` of every cursor
`t`,

* `glue`: the named gluing of `w` with the table `step5Table … fr f` meets `GlueHts … d m h mP βP`;
* `filt`: if `w` has a nonempty named gluing `G_w` and its star lattice request the answer `L_w`,
  every output `p` of the point filter on `G_w ⊕ L_w` gives a coset `(G_w ⊕ L_w).withRep p.1 p.2`
  of height at most `FH` and at most `mP` generators;
* `kept`: every coset `C_w` (with the answer of `f`) meets `CosetBd d m h`. -/
structure Step5CallHts (PF : PointFilter) (MO : MembershipOracle) (O : SquareHNFOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (fr : Step5CoFrame n n')
    (f : Req n n' → Ans n n') (d m h mP βP FH : ℕ) : Prop where
  /-- The named gluings. -/
  glue : ∀ t < (Step5TuplesW.jsF G' fr).length, GlueHts PF MO O G G'
    (Step5TuplesW.TupStepW.srcP G fr)
    (Step5TuplesW.TupStepW.tgtP G' fr (Step5TuplesW.TupStepW.wsT G' fr t))
    (Step5TuplesW.TupStepW.cosP fr (step5Table PF MO (LatticeCoW.hermiteOf O) G G' fr f)
      (Step5TuplesW.TupStepW.wsT G' fr t)) d m h mP βP
  /-- The filtered cosets of the cosets `C_w`. -/
  filt : ∀ t < (Step5TuplesW.jsF G' fr).length, ∀ (Gw Lw : CosetF n n'),
    step5CoGlue PF MO (LatticeCoW.hermiteOf O) G G' fr
      (step5Table PF MO (LatticeCoW.hermiteOf O) G G' fr f)
      (Step5TuplesW.TupStepW.wsT G' fr t) = some Gw →
    f (step5CoLatticeReq (LatticeCoW.hermiteOf O) G G' fr (Step5TuplesW.TupStepW.wsT G' fr t)) =
      some Lw →
    ∀ p, PF.run G G' (Gw.prod Lw) (pivotRecordsF fr.X fr.zs)
        (pivotRecordsF fr.X' (Step5TuplesW.TupStepW.wsT G' fr t)) = some p →
      htCoset ((Gw.prod Lw).withRep p.1 p.2) ≤ FH ∧ p.2.length ≤ mP
  /-- The cosets `C_w`. -/
  kept : ∀ t < (Step5TuplesW.jsF G' fr).length, ∀ (Gw C : CosetF n n'),
    step5CoGlue PF MO (LatticeCoW.hermiteOf O) G G' fr
      (step5Table PF MO (LatticeCoW.hermiteOf O) G G' fr f)
      (Step5TuplesW.TupStepW.wsT G' fr t) = some Gw →
    step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G' fr (Step5TuplesW.TupStepW.wsT G' fr t) Gw
      (f (step5CoLatticeReq (LatticeCoW.hermiteOf O) G G' fr
        (Step5TuplesW.TupStepW.wsT G' fr t))) = some C →
    CosetBd d m h C

/-- **Lemma 20 for the cosets of the tuple phase of Step 5 (hypothesis)**: every executed Step 5
call `Shell_D(X, X')` of `lipF` (an executed shell call with fuel `k' + 1` in the branch `stars`,
its requests answered by `latticeF … k'`, `shellF … k'`) meets `Step5CallHts` at its frame. -/
def Step5CosetHts (PF : PointFilter) (BS : BalancedSplit) (MO : MembershipOracle)
    (O : SquareHNFOracle) (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (d m h mP βP FH : ℕ) :
    Prop :=
  ∀ (k' D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ),
    LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1) (.shell D X ρ X' ρ') →
    branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars →
    Step5CallHts PF MO O G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
      (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')) d m h mP βP FH

/-- **The hypothesis on the table routine**: `SM.time w` is at most `BM` at the frame and the
stored answers (`step5Answers`) of every executed Step 5 call of `lipF`. -/
def MTabTimeLe {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {DM : Step5TuplesW.MTabData}
    (SM : Step5TuplesW.MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM) (BS : BalancedSplit)
    (VO : VoronoiOracle) (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle) (w BM : ℕ) : Prop :=
  ∀ (k' D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ),
    LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1) (.shell D X ρ X' ρ') →
    branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars →
    SM.time w (step5CoFrameOf G (D, X, X', ρ, ρ'))
      (step5Answers G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
        (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k'))) ≤ BM

/-! ### Small facts -/

/-- With no level comparison, there is no stored answer. -/
theorem step5Answers_eq_nil {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {fr : Step5CoFrame n n'} (f : Req n n' → Ans n n') (h : step5CoTriples G G' fr = []) :
    step5Answers G G' fr f = [] := by
  unfold step5Answers
  rw [h]
  rfl

/-- The stored answers after the last level comparison `q` (`triples = pre ++ [q]`). -/
theorem step5Answers_eq_cons {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {fr : Step5CoFrame n n'} (f : Req n n' → Ans n n') {pre : List (ℕ × Vec n' × ℚ)}
    {q : ℕ × Vec n' × ℚ} (h : step5CoTriples G G' fr = pre ++ [q]) :
    step5Answers G G' fr f = step5CoEntry G G' fr q (f (step5CoShellReq G G' fr q)) ::
      (pre.map fun q => step5CoEntry G G' fr q (f (step5CoShellReq G G' fr q))).reverse := by
  unfold step5Answers
  rw [h, List.map_append, List.reverse_append]
  rfl

/-- **A nonempty named gluing is the gluing of all pieces** (`TupStepW.step5CoGlue_eq`). -/
theorem glueF_of_step5CoGlue {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'}
    {Mt : Step5CoTable n n'} {ws : List (Vec n')} {Gw : CosetF n n'}
    (h : step5CoGlue PF MO HO G G' fr Mt ws = some Gw) :
    glueF PF MO HO G G' fr.zs.length (Step5TuplesW.TupStepW.srcP G fr)
      (Step5TuplesW.TupStepW.tgtP G' fr ws) (Step5TuplesW.TupStepW.cosP fr Mt ws) = some Gw := by
  rw [Step5TuplesW.TupStepW.step5CoGlue_eq] at h
  split at h
  · cases h
  · exact h

/-- The named gluing of a tuple meets the bounds of the prefix gluings of `GlueHts`. -/
theorem cosetBd_of_step5CoGlue {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Step5CoFrame n n'}
    {Mt : Step5CoTable n n'} {ws : List (Vec n')} {Gw : CosetF n n'} {d m h mP βP : ℕ}
    (hgl : GlueHts PF MO O G G' (Step5TuplesW.TupStepW.srcP G fr)
      (Step5TuplesW.TupStepW.tgtP G' fr ws) (Step5TuplesW.TupStepW.cosP fr Mt ws) d m h mP βP)
    (hg : step5CoGlue PF MO (LatticeCoW.hermiteOf O) G G' fr Mt ws = some Gw) :
    CosetBd d m h Gw :=
  hgl.prefix_bd fr.zs.length le_rfl Gw (glueF_of_step5CoGlue hg)

/-! ### The Step 5 fields of `SubTimeLe` -/

variable {PF : PointFilter} {BS : BalancedSplit} {MO : MembershipOracle} {O : SquareHNFOracle}
  {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The starts of Step 5 at the uniform bounds** (the field `start5` of `SubTimeLe` for
`step5Code K G G' SM` and `B5 = step5Bound …`): for positive definite `G`, `G'` with entries of
height at most `b₀ ≥ 2`, under the point filter hypothesis `Step5PointFilterTimeLe`, the table
hypothesis `MTabTimeLe` and the Level-F hypothesis `Step5CosetHts`, every executed start of
Step 5 costs at most `step5Bound K.CH.c K.MC n n' (blockA n) (2^{32 n}) (shellHt …) d m h n
(4^{n+1} + 2 n²) FH mP βP PB BM` instructions. -/
theorem start5_le (K : GlueW.GlueCodes PF MO O) {DM : Step5TuplesW.MTabData}
    (SM : Step5TuplesW.MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM) (hG : G.PosDef)
    (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {d m h mP βP FH PB BM : ℕ}
    (hPF : Step5PointFilterTimeLe K.P w G G' (blockA n) (shellHt SO.c n n' b₀) d m h n
      (4 ^ (n + 1) + 2 * (n * n)) (answerHt SO.c n n' b₀) PB)
    (hM : MTabTimeLe SM BS VO GO SO w BM)
    (hC : Step5CosetHts PF BS MO O VO GO SO G G' d m h mP βP FH) :
    ∀ (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ),
      LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.shell D X ρ X' ρ') →
      branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars →
      (Step5TuplesW.step5Code K G G' SM).startTime w (D, X, X', ρ, ρ') ≤
        step5Bound K.CH.c K.MC n n' (blockA n) (2 ^ (32 * n)) (shellHt SO.c n n' b₀) d m h n
          (4 ^ (n + 1) + 2 * (n * n)) FH mP βP PB BM := by
  intro D X ρ X' ρ' hs hbr
  have hf := shellReqFacts_of_lipExecStart hG hG' h2 hGH hGH' hs
  have hp := step5PivotFacts_of_lipExecStart hG hG' hs hbr
  have hff := frameFacts_of_facts h2 hf hp
  obtain ⟨k', hc⟩ := hs
  have hCall := hC k' D X ρ X' ρ' hc hbr
  have hMt := hM k' D X ρ X' ρ' hc hbr
  refine step5Code_startTime_le K G G' SM w hff (fun hq => ?_) (fun hq t ht => ?_) hPF
  · rw [step5Answers_eq_nil _ hq] at hMt
    exact hMt
  · have := hCall.glue t ht
    unfold step5Table at this
    rw [step5Answers_eq_nil _ hq] at this
    exact this

/-- **The resumes of Step 5 at the uniform bounds** (the field `resume5` of `SubTimeLe` for
`step5Code K G G' SM` and `B5 = step5Bound …`): under the hypotheses of `start5_le` and
`PF.Pruned` (for the answers of the star lattice requests, `Cost/AnswerHeights.lean`), every
executed resume of a suspended Step 5 coroutine costs at most `step5Bound …` instructions. -/
theorem resume5_le (K : GlueW.GlueCodes PF MO O) {DM : Step5TuplesW.MTabData}
    (SM : Step5TuplesW.MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM) (hPFp : PF.Pruned)
    (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {d m h mP βP FH PB BM : ℕ}
    (hPF : Step5PointFilterTimeLe K.P w G G' (blockA n) (shellHt SO.c n n' b₀) d m h n
      (4 ^ (n + 1) + 2 * (n * n)) (answerHt SO.c n n' b₀) PB)
    (hM : MTabTimeLe SM BS VO GO SO w BM)
    (hC : Step5CosetHts PF BS MO O VO GO SO G G' d m h mP βP FH) :
    ∀ (r'' : Req n n') (s : (step5Co PF MO (LatticeCoW.hermiteOf O) G G').σ) (a : Ans n n'),
      LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r''
        (Sum.inr (Sum.inr (Sum.inr s))) a →
      (Step5TuplesW.step5Code K G G' SM).resumeTime w s a ≤
        step5Bound K.CH.c K.MC n n' (blockA n) (2 ^ (32 * n)) (shellHt SO.c n n' b₀) d m h n
          (4 ^ (n + 1) + 2 * (n * n)) FH mP βP PB BM := by
  intro r'' s a hex
  obtain ⟨k', D, X, ρ, X', ρ', hc, hbr, hp, hf, hm, ha⟩ :=
    step5_of_lipExecResume_facts hG hG' h2 hGH hGH' hex
  have hff := frameFacts_of_facts h2 hf hp
  have hCall := hC k' D X ρ X' ρ' hc hbr
  have hMt := hM k' D X ρ X' ρ' hc hbr
  have hn : 1 ≤ n := hf.one_le.trans hf.le_left
  rcases step5_mem_suspensions PF MO (LatticeCoW.hermiteOf O) G G' _ (D, X, X', ρ, ρ') hm with
    ⟨pre, q, rest, e, hs, hr⟩ | ⟨t, ht, Cs, Gw, hs, hg, hr, hlen, hCs⟩
  · -- a level state
    subst hs
    refine step5Code_resumeTime_level_le K G G' SM w (fun hrest => ?_) hPF
    subst hrest
    have hans := step5Answers_eq_cons (Req.answer
      (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
      (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')) e
    rw [← hr, ← ha] at hans
    refine ⟨hff, by rw [← hans]; exact hMt, fun t ht => ?_⟩
    have := hCall.glue t ht
    unfold step5Table at this
    rw [hans] at this
    exact this
  · -- a state of the tuple phase
    subst hs
    have hgl := hCall.glue
    have hGw := cosetBd_of_step5CoGlue (hgl t ht) hg
    have hlenJ := hff.len_jsF
    have hws : (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t).length ≤
        blockA n := by
      rw [Step5TuplesW.TupStepW.wsT, List.length_map, Step5TuplesW.length_decodeF]
      exact hff.len_zs
    refine step5Code_resumeTime_star_le K G G' SM w hff hws (hff.ht_wsOf _) hGw
      (fun Lw hLw => ?_) (fun Lw hLw p hp => ?_) ?_ ?_ hgl hPF
    · exact cosetBd_of_lipAnswerBounds (lipAnswerBounds_of_lipExecResume PF BS MO VO GO SO
        O.toHNFOracle hPFp hG hG' h2 hGH hGH' hex hLw) hn
    · rw [ha, hr] at hLw
      exact hCall.filt t ht Gw Lw hg hLw p hp
    · rw [ha, hr]
      refine (Nat.le_trans ?_ (Nat.succ_le_of_lt ht)).trans hlenJ
      cases step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
          (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t) Gw
          (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
            (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
            (step5CoLatticeReq (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
              (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t))) <;>
        simp [step5CoPush] <;> omega
    · rw [ha, hr]
      intro C hC
      have hold : C ∈ Cs → CosetBd d m h C := fun hC' => by
        obtain ⟨t', ht', Gw', h₁, h₂⟩ := hCs C hC'
        exact hCall.kept t' (by omega) Gw' C h₁ h₂
      rcases hcw : step5CoTupleCoset PF (LatticeCoW.hermiteOf O) G G'
          (step5CoFrameOf G (D, X, X', ρ, ρ'))
          (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t) Gw
          (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
            (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
            (step5CoLatticeReq (LatticeCoW.hermiteOf O) G G' (step5CoFrameOf G (D, X, X', ρ, ρ'))
              (Step5TuplesW.TupStepW.wsT G' (step5CoFrameOf G (D, X, X', ρ, ρ')) t))) with
        _ | Cw
      · rw [hcw] at hC
        exact hold hC
      · rw [hcw] at hC
        rcases List.mem_cons.1 hC with rfl | hC
        · exact hCall.kept t ht Gw C hg hcw
        · exact hold hC

/-- **`SubTimeLe` from the Step 4 fields and the Step 5 hypotheses**: for the codes of Steps 4
and 5 `Step5TuplesW.subCodes T4 arg4 (compat_coRep G G') (tupSpecOf K G G' SM)` (Step 5 is
`step5Code K G G' SM`), the start and resume bounds `B4` of `T4` at the executed states, and the
hypotheses of `start5_le`, `resume5_le`, the hypothesis `SubTimeLe` of
`ShellStepBounds.lipCode_transition_le` holds with `B5 = step5Bound …`. -/
theorem subTimeLe_of_step5 (K : GlueW.GlueCodes PF MO O) {DM : Step5TuplesW.MTabData}
    (SM : Step5TuplesW.MTabSpec PF MO (LatticeCoW.hermiteOf O) G G' DM)
    (T4 : TransitionCode (LatticeCoW.coRep G G') (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G'))
    (arg4 : ∀ {w : ℕ} {m : ℕ → ℕ} {p f d : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
      {ρ' : ℚ} {W : List (Vec n)} {W' : List (Vec n')},
      branchF SO (LatticeCoW.hermiteOf O) d G G' X X' ρ ρ' = .cut4 W W' →
      ShellCoW.Step4ArgAt w m p (d, X, X', W, W') f → T4.ArgAt.At w m p (d, X, X', W, W') f)
    (hPFp : PF.Pruned) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ)
    {B4 d m h mP βP FH PB BM : ℕ}
    (start4 : ∀ (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ)
      (W : List (Vec n)) (W' : List (Vec n')),
      LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.shell D X ρ X' ρ') →
      branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W' →
      T4.startTime w (D, X, X', W, W') ≤ B4)
    (resume4 : ∀ (r'' : Req n n') (s : (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G').σ)
      (a : Ans n n'),
      LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r''
        (Sum.inr (Sum.inr (Sum.inl s))) a →
      T4.resumeTime w s a ≤ B4)
    (hPF : Step5PointFilterTimeLe K.P w G G' (blockA n) (shellHt SO.c n n' b₀) d m h n
      (4 ^ (n + 1) + 2 * (n * n)) (answerHt SO.c n n' b₀) PB)
    (hM : MTabTimeLe SM BS VO GO SO w BM)
    (hC : Step5CosetHts PF BS MO O VO GO SO G G' d m h mP βP FH) :
    SubTimeLe (Step5TuplesW.subCodes (SO := SO) T4 arg4 (Step5CoW.compat_coRep G G')
        (Step5TuplesW.tupSpecOf K G G' SM)) VO GO w B4
      (step5Bound K.CH.c K.MC n n' (blockA n) (2 ^ (32 * n)) (shellHt SO.c n n' b₀) d m h n
        (4 ^ (n + 1) + 2 * (n * n)) FH mP βP PB BM) where
  start4 := start4
  resume4 := resume4
  start5 := start5_le K SM hG hG' h2 hGH hGH' w hPF hM hC
  resume5 := resume5_le K SM hPFp hG hG' h2 hGH hGH' w hPF hM hC

/-! ### The codes of the final theorem -/

/-- **`SubTimeLe` for the codes of the final theorem** (`StepCodes.ofStep4`, whose Step 5 code on
the instance `a` is `Step5TuplesW.step5CodeFull h.glueCodes a.G a.G'`, the table routine
`mtabSpec`): from the Step 4 fields, the point filter hypothesis for `h.P`, the table hypothesis
for `mtabSpec h.glueCodes a.G a.G'` and the Level-F hypothesis `Step5CosetHts` (`PF.Pruned` is
`h.PF_pruned`). -/
theorem subTimeLe_ofStep4 (h : CitedResults) (D4 : TopLevelW.CodeData)
    (step4 : ∀ a : Instance, Step4Code h a)
    (step4_codeData : ∀ a : Instance, TopLevelW.codeData (step4 a).T4 = D4) (a : Instance)
    (hG : a.G.PosDef) (hG' : a.G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀)
    (hGH : ∀ i j, ht (a.G i j) ≤ b₀) (hGH' : ∀ i j, ht (a.G' i j) ≤ b₀) (w : ℕ)
    {B4 d m hh mP βP FH PB BM : ℕ}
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
    (hPF : Step5PointFilterTimeLe h.P w a.G a.G' (blockA a.n) (shellHt h.SO.c a.n a.n' b₀) d m hh
      a.n (4 ^ (a.n + 1) + 2 * (a.n * a.n)) (answerHt h.SO.c a.n a.n' b₀) PB)
    (hM : MTabTimeLe (Step5TuplesW.mtabSpec h.glueCodes a.G a.G') h.BS h.VO h.GO h.SO w BM)
    (hC : Step5CosetHts h.PF h.BS h.MO h.O h.VO h.GO h.SO a.G a.G' d m hh mP βP FH) :
    SubTimeLe ((StepCodes.ofStep4 h D4 step4 step4_codeData).subCodes a) h.VO h.GO w B4
      (step5Bound h.CH.c h.MC a.n a.n' (blockA a.n) (2 ^ (32 * a.n)) (shellHt h.SO.c a.n a.n' b₀)
        d m hh a.n (4 ^ (a.n + 1) + 2 * (a.n * a.n)) FH mP βP PB BM) :=
  subTimeLe_of_step5 h.glueCodes (Step5TuplesW.mtabSpec h.glueCodes a.G a.G') (step4 a).T4
    (step4 a).arg4 h.PF_pruned hG hG' h2 hGH hGH' w start4 resume4 hPF hM hC


/-- **The starts of the full Step 5 code** `Step5TuplesW.step5CodeFull K G G'` (the table routine
`mtabSpec K G G'`, implemented): `start5_le` at `SM := mtabSpec K G G'`. -/
theorem start5_le_full (K : GlueW.GlueCodes PF MO O) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ)
    {d m h mP βP FH PB BM : ℕ}
    (hPF : Step5PointFilterTimeLe K.P w G G' (blockA n) (shellHt SO.c n n' b₀) d m h n
      (4 ^ (n + 1) + 2 * (n * n)) (answerHt SO.c n n' b₀) PB)
    (hM : MTabTimeLe (Step5TuplesW.mtabSpec K G G') BS VO GO SO w BM)
    (hC : Step5CosetHts PF BS MO O VO GO SO G G' d m h mP βP FH) :
    ∀ (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ),
      LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.shell D X ρ X' ρ') →
      branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars →
      (Step5TuplesW.step5CodeFull K G G').startTime w (D, X, X', ρ, ρ') ≤
        step5Bound K.CH.c K.MC n n' (blockA n) (2 ^ (32 * n)) (shellHt SO.c n n' b₀) d m h n
          (4 ^ (n + 1) + 2 * (n * n)) FH mP βP PB BM :=
  start5_le K (Step5TuplesW.mtabSpec K G G') hG hG' h2 hGH hGH' w hPF hM hC

/-- **The resumes of the full Step 5 code** `Step5TuplesW.step5CodeFull K G G'`: `resume5_le` at
`SM := mtabSpec K G G'`. -/
theorem resume5_le_full (K : GlueW.GlueCodes PF MO O) (hPFp : PF.Pruned) (hG : G.PosDef)
    (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {d m h mP βP FH PB BM : ℕ}
    (hPF : Step5PointFilterTimeLe K.P w G G' (blockA n) (shellHt SO.c n n' b₀) d m h n
      (4 ^ (n + 1) + 2 * (n * n)) (answerHt SO.c n n' b₀) PB)
    (hM : MTabTimeLe (Step5TuplesW.mtabSpec K G G') BS VO GO SO w BM)
    (hC : Step5CosetHts PF BS MO O VO GO SO G G' d m h mP βP FH) :
    ∀ (r'' : Req n n') (s : (step5Co PF MO (LatticeCoW.hermiteOf O) G G').σ) (a : Ans n n'),
      LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r''
        (Sum.inr (Sum.inr (Sum.inr s))) a →
      (Step5TuplesW.step5CodeFull K G G').resumeTime w s a ≤
        step5Bound K.CH.c K.MC n n' (blockA n) (2 ^ (32 * n)) (shellHt SO.c n n' b₀) d m h n
          (4 ^ (n + 1) + 2 * (n * n)) FH mP βP PB BM :=
  resume5_le K (Step5TuplesW.mtabSpec K G G') hPFp hG hG' h2 hGH hGH' w hPF hM hC

end SingleExponentialLIP.WordRAM.Step5Bounds
