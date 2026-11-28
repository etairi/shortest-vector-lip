import SingleExponentialLIP.Cost.AsmPhaseTimesLeaf
import SingleExponentialLIP.Cost.AsmPhaseTimesMerge
import SingleExponentialLIP.Cost.AsmPhaseTimesGlue
import SingleExponentialLIP.Cost.PointFilterClosedTailStep5
import SingleExponentialLIP.Cost.PolyB.ShellStep
import SingleExponentialLIP.Cost.PointFilterClosedPolyB

/-!
# The phases of Lemma 18's assembly: the leaf

At a leaf (`w ≤ 1`) the assembly of indexed point sets (Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2) glues, for the identity and
each generator of the label group, the pieces of the labels (Lemma 5, `GlueW.GlueFoldW`, with the
point filter of Corollary 1, `h.P`, inside), and merges the candidates (`MergeCoreW`). This file
completes the bound of the leaf of the final theorem (`(h.phases SC).leaf`, `LeafW.time` with the
candidate cost `CandW.time h.glueCodes`): the gluing of the candidate pieces of every bounded
instance by `Step5Bounds.glueFold_le` with the heights of the gluings of arbitrary bounded pieces
(`glueHts_of_bounded`, `Cost/AsmPhaseTimesGlue.lean`: the representative images grow by a bounded
number of bits per gluing step) and Corollary 1's closed form (`step5PointFilterTimeLe_P`), the merge
by `mergeCoreTime_le` (`Cost/AsmPhaseTimesMerge.lean`), and the rest by `Cost/AsmPhaseTimesLeaf.lean`.
No numbered statement of the paper is proved here.

## Main results (namespace `WordRAM.AsmPhaseTimes`)

* `leafGlueBound`, **`leafGlueTime_le`**: the gluing of the candidate of a label map.
* `leafCand_cosetBd`: the candidates (glued cosets) are bounded (for the merge).
* `leafBound`, **`leafTime_le_bound`**: the leaf at the uniform bounds; `leafBound_polyB`.
* **`leaf_le_asmBdSize`**: the phase bound of the final theorem.
-/

namespace SingleExponentialLIP.WordRAM.AsmPhaseTimes

open Algorithm WordRAM.AsmBounds PointFilterClosed

variable {n n' : ℕ}

/-! ### The gluing of a candidate -/

/-- **The uniform bound of the gluing of a candidate** (`GlueFoldW.time` plus `alloc`, through
`Step5Bounds.glueFoldBound`): at most `A` pieces of at most `A` points of height at most `H`,
piece cosets of rank at most `CD` with at most `CG` generators, Gram matrices of height at most
`b₀` (and at most `H`). -/
noncomputable def leafGlueBound (h : CitedResults) (n n' A H CD CG b₀ : ℕ) : ℕ :=
  Step5Bounds.glueFoldBound h.CH.c h.MC n n' A H (glueRk n CD) (glueGensB n CD CG)
    (glueHtB n n' A H CD) (glueMPB n CD) (glueBPB n n' A H CD)
    (step5PB h n n' A H (glueRk n CD) (glueGensB n CD CG) (glueHtB n n' A H CD) 0 0 0 b₀)

/-- `GlueW.restrF` at the full length is the family itself. -/
private theorem restrF_self {α : Type*} {k : ℕ} (P : Fin k → α) :
    GlueW.restrF P k le_rfl = P := by
  funext j
  rfl

variable {B : AsmBd} {T : AsmTab n n'}

/-- **The gluing of the candidate of a label map at the uniform bound**: for a bounded instance,
positive definite `G`, entries of `G`, `G'` of height at most `b₀`, `H ≥ B.H`, `H ≥ b₀`, every
word size `w` and every label map `g`, the gluing of the candidate pieces costs at most
`leafGlueBound h n n' B.A H B.CD B.CG b₀`. -/
theorem leafGlueTime_le (h : CitedResults) (w : ℕ) (hT : AsmTabB B T)
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} (hG : G.PosDef) {b₀ H : ℕ}
    (hGb : ∀ i j, ht (G i j) ≤ b₀) (hG'b : ∀ i j, ht (G' i j) ≤ b₀) (hHB : B.H ≤ H) (hHb : b₀ ≤ H)
    (g : GL (Fin T.w) ℤ) :
    GlueW.GlueFoldW.time h.glueCodes w G G' (AsmPhaseW.candP T) (AsmPhaseW.candP' T g)
        (AsmPhaseW.candC T g) +
      GlueW.GlueFoldW.alloc h.glueCodes w G G' (AsmPhaseW.candP T) (AsmPhaseW.candP' T g)
        (AsmPhaseW.candC T g) ≤
      leafGlueBound h n n' B.A H B.CD B.CG b₀ := by
  have hk : T.Y.length ≤ B.A := hT.Y_len
  have hP : ∀ i, (AsmPhaseW.candP T i).length ≤ B.A := length_candP_le hT
  have hP' : ∀ i, (AsmPhaseW.candP' T g i).length ≤ B.A := length_candP'_le hT g
  have hPH : ∀ i, ∀ x ∈ AsmPhaseW.candP T i, ∀ j, ht (x j) ≤ H := fun i x hx j =>
    (ht_candP_le hT i x hx j).trans hHB
  have hPH' : ∀ i, ∀ x ∈ AsmPhaseW.candP' T g i, ∀ j, ht (x j) ≤ H := fun i x hx j =>
    (ht_candP'_le hT g i x hx j).trans hHB
  have hGH : ∀ i j, ht (G i j) ≤ H := fun i j => (hGb i j).trans hHb
  have hG'H : ∀ i j, ht (G' i j) ≤ H := fun i j => (hG'b i j).trans hHb
  have hC : ∀ i c, AsmPhaseW.candC T g i = some c → Step5Bounds.CosetBd B.CD B.CG H c :=
    fun i c hc => by
      obtain ⟨h₁, h₂, h₃⟩ := candC_cosetBd hT g i hc
      exact ⟨h₁, h₂, h₃.trans hHB⟩
  have hgl := glueHts_of_bounded (G' := G') (P' := AsmPhaseW.candP' T g) h hG hk hP hPH hGH hC
  have hPF := step5PointFilterTimeLe_P h w G' hG hGb B.A H (glueRk n B.CD)
    (glueGensB n B.CD B.CG) (glueHtB n n' B.A H B.CD) 0 0 0
  exact Step5Bounds.glueFold_le h.glueCodes w hk (fun i => (hP i).trans (Nat.le_succ _))
    (fun i => (hP' i).trans (Nat.le_succ _)) hPH hPH' hGH hG'H hgl hPF

/-- **The candidates of a bounded leaf are bounded**: a candidate `asmTabLeafCand … T g = some C`
(the gluing of the candidate pieces) has `CosetBd (glueRk n B.CD) (glueGensB n B.CD B.CG)
(glueHtB n n' B.A H B.CD)` (the prefix bound of `glueHts_of_bounded` at the full length). -/
theorem leafCand_cosetBd (h : CitedResults) (hT : AsmTabB B T) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hG : G.PosDef) {b₀ H : ℕ} (hGb : ∀ i j, ht (G i j) ≤ b₀)
    (hHB : B.H ≤ H) (hHb : b₀ ≤ H) (g : GL (Fin T.w) ℤ) {C : CosetF n n'}
    (hC : asmTabLeafCand h.PF h.MO (LatticeCoW.hermiteOf h.O) G G' T g = some C) :
    Step5Bounds.CosetBd (glueRk n B.CD) (glueGensB n B.CD B.CG) (glueHtB n n' B.A H B.CD) C := by
  have hk : T.Y.length ≤ B.A := hT.Y_len
  have hP : ∀ i, (AsmPhaseW.candP T i).length ≤ B.A := length_candP_le hT
  have hPH : ∀ i, ∀ x ∈ AsmPhaseW.candP T i, ∀ j, ht (x j) ≤ H := fun i x hx j =>
    (ht_candP_le hT i x hx j).trans hHB
  have hGH : ∀ i j, ht (G i j) ≤ H := fun i j => (hGb i j).trans hHb
  have hCb : ∀ i c, AsmPhaseW.candC T g i = some c → Step5Bounds.CosetBd B.CD B.CG H c :=
    fun i c hc => by
      obtain ⟨h₁, h₂, h₃⟩ := candC_cosetBd hT g i hc
      exact ⟨h₁, h₂, h₃.trans hHB⟩
  have hgl := glueHts_of_bounded (G' := G') (P' := AsmPhaseW.candP' T g) h hG hk hP hPH hGH hCb
  unfold asmTabLeafCand at hC
  by_cases ht : (T.Y.map (T.act g)).toFinset = T.Z.toFinset
  · rw [ite_eq_left ht] at hC
    refine hgl.prefix_bd T.Y.length le_rfl C ?_
    rw [restrF_self, restrF_self, restrF_self]
    exact hC
  · rw [ite_eq_right ht] at hC
    exact absurd hC (by simp)

/-! ### The leaf -/

/-- **The uniform bound of the leaf** (`LeafW.time` of the final theorem's leaf code) at the
arguments `a : AsmArgs`, with `a.X` the heights after the pending maps: the preparation, the
candidates of the at most `NG + 1` label maps (their lookups and their gluings), the integral basis
of the points and the merge of the candidates. -/
noncomputable def leafBound (h : CitedResults) (a : AsmArgs) : ℕ :=
  (GLOneW.time a.W + GLOneW.alloc a.W + AsmPhaseW.ConsW.time a.NG + 30) +
    ((a.NG + 1) * ((a.NG + 1) *
      (candPartBound a.n a.n' a.W a.A a.K (max a.H 2) a.X +
        leafGlueBound h a.n a.n' a.A (max (max a.H 2) a.b₀) a.CD a.CG a.b₀) + 50) + 40) +
    ShellStepBounds.spanTimeBound h.CH.c a.n (a.A * a.A) a.H +
    ShellStepBounds.spanAllocBound h.CH.c a.n (a.A * a.A) a.H +
    mergeCoreBound h.MC a.n a.n' (a.NG + 1) (glueRk a.n a.CD) (glueGensB a.n a.CD a.CG)
      (max (Step5Bounds.gbHt a.n (a.A * a.A) a.H)
        (glueHtB a.n a.n' a.A (max (max a.H 2) a.b₀) a.CD)) + 40

/-- **The leaf of the final theorem at the uniform bounds**: for a bounded instance, positive
definite `G`, entries of `G`, `G'` of height at most `b₀` and every word size `w ≥ 2`,
`(h.phases SC).leaf.time w G G' T ≤ leafBound h (argsOf n n' b₀ B X)` with
`X = keysHt B.W (leafHt B.W (max B.H 2)) B.K`. -/
theorem leafTime_le_bound (h : CitedResults)
    (SC : Lemma16W.StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) {w : ℕ} (hw : 2 ≤ w)
    (hT : AsmTabB B T) {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    (hG : G.PosDef) {b₀ : ℕ} (hGb : ∀ i j, ht (G i j) ≤ b₀) (hG'b : ∀ i j, ht (G' i j) ≤ b₀) :
    (h.phases SC).leaf.time w G G' T ≤
      leafBound h (argsOf n n' b₀ B (keysHt B.W (leafHt B.W (max B.H 2)) B.K)) := by
  have e₀ : (h.phases SC).leaf.time w G G' T = AsmPhaseW.LeafW.time h.CH h.MC h.PF w G G' T
      (AsmPhaseW.CandW.time h.glueCodes (AsmPhaseW.getCCode n n' n) w G G' T) := rfl
  rw [e₀]
  have hHB₁ : B.H ≤ max B.H 2 := le_max_left _ _
  have hHB₂ : B.H ≤ max (max B.H 2) b₀ := hHB₁.trans (le_max_left _ _)
  have hHb₂ : b₀ ≤ max (max B.H 2) b₀ := le_max_right _ _
  -- the label maps `1 :: T.gens`
  have hg : ∀ g ∈ (1 :: T.gens), ∀ i j, ht (g.1 i j : ℚ) ≤ max B.H 2 := by
    intro g hg i j
    rcases List.mem_cons.1 hg with rfl | hg
    · exact (ht_one_le i j).trans (le_max_right _ _)
    · exact (hT.gens g hg i j).trans hHB₁
  have hct : ∀ g ∈ (1 :: T.gens),
      AsmPhaseW.CandW.time h.glueCodes (AsmPhaseW.getCCode n n' n) w G G' T g ≤
        candPartBound n n' B.W B.A B.K (max B.H 2) (keysHt B.W (leafHt B.W (max B.H 2)) B.K) +
          leafGlueBound h n n' B.A (max (max B.H 2) b₀) B.CD B.CG b₀ := by
    intro g hgm
    have h₁ := candTime_le h.glueCodes hw hT G G' hHB₁ (hg g hgm)
    have h₂ := leafGlueTime_le h w hT hG hGb hG'b hHB₂ hHb₂ g
    omega
  have hL := leafTime_le h.CH h.MC h.PF w G G' hT hct
  -- the merge of the candidates
  have hS : ∀ v ∈ spanBasis (LatticeCoW.hermiteOf h.O) T.pts, ∀ i,
      ht (v i) ≤ max (Step5Bounds.gbHt n (B.A * B.A) B.H)
        (glueHtB n n' B.A (max (max B.H 2) b₀) B.CD) := by
    have hp : T.pts.length ≤ B.A * B.A :=
      length_flatMap_le hT.Y_len fun y _ => length_getP_le hT y
    have hph : ∀ x ∈ T.pts, ∀ j, ht (x j) ≤ B.H := fun x hx j => by
      obtain ⟨y, -, hxy⟩ := List.mem_flatMap.1 hx
      exact ht_getP_le hT y x hxy j
    exact fun v hv i =>
      (Step5Bounds.step5_ht_spanBasis_le h.O hp hph v hv i).trans (le_max_left _ _)
  have hN : ((1 :: T.gens).map (asmTabLeafCand h.PF h.MO (LatticeCoW.hermiteOf h.O) G G' T)).length
      ≤ B.NG + 1 := by
    rw [List.length_map, List.length_cons]
    exact Nat.succ_le_succ hT.gens_len
  have hc : ∀ c ∈ (1 :: T.gens).map (asmTabLeafCand h.PF h.MO (LatticeCoW.hermiteOf h.O) G G' T),
      ∀ C, c = some C → C.d ≤ glueRk n B.CD ∧ C.gens.length ≤ glueGensB n B.CD B.CG ∧
        htCoset C ≤ max (Step5Bounds.gbHt n (B.A * B.A) B.H)
          (glueHtB n n' B.A (max (max B.H 2) b₀) B.CD) := by
    intro c hcm C hcC
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hcm
    obtain ⟨h₁, h₂, h₃⟩ := leafCand_cosetBd h hT hG hGb hHB₂ hHb₂ g hcC
    exact ⟨h₁, h₂, h₃.trans (le_max_right _ _)⟩
  have hM := mergeCoreTime_le h.MC hw hS hN hc
  show _ ≤ (GLOneW.time B.W + GLOneW.alloc B.W + AsmPhaseW.ConsW.time B.NG + 30) +
    ((B.NG + 1) * ((B.NG + 1) *
      (candPartBound n n' B.W B.A B.K (max B.H 2) (keysHt B.W (leafHt B.W (max B.H 2)) B.K) +
        leafGlueBound h n n' B.A (max (max B.H 2) b₀) B.CD B.CG b₀) + 50) + 40) +
    ShellStepBounds.spanTimeBound h.CH.c n (B.A * B.A) B.H +
    ShellStepBounds.spanAllocBound h.CH.c n (B.A * B.A) B.H +
    mergeCoreBound h.MC n n' (B.NG + 1) (glueRk n B.CD) (glueGensB n B.CD B.CG)
      (max (Step5Bounds.gbHt n (B.A * B.A) B.H)
        (glueHtB n n' B.A (max (max B.H 2) b₀) B.CD)) + 40
  omega

/-- Corollary 1's bound in Step 5's gluing form is polynomial for `LogB` ranks. -/
private theorem step5PB_polyB {α : Type*} {sz : SizeFun α} (h : CitedResults)
    {n n' A H d m h₀ dL mL hL b₀ : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n') (hA : PolyB sz A)
    (hH : PolyB sz H) (hd : LogB sz d) (hm : PolyB sz m) (hh₀ : PolyB sz h₀) (hdL : LogB sz dL)
    (hmL : PolyB sz mL) (hhL : PolyB sz hL) (hb₀ : PolyB sz b₀) :
    PolyB sz (fun x => step5PB h (n x) (n' x) (A x) (H x) (d x) (m x) (h₀ x) (dL x) (mL x) (hL x)
      (b₀ x)) := by
  have hdp := hd.polyB
  have hdLp := hdL.polyB
  unfold step5PB step5Sz pfSize step5Ht
  fun_prop

/-- **`leafBound` is polynomial** in the size of its arguments. -/
theorem leafBound_polyB (h : CitedResults) : PolyB AsmArgs.size (leafBound h) := by
  have hn := logB_n.polyB
  have hn' := logB_n'.polyB
  have hW := logB_W.polyB
  have hCDl := logB_CD
  have hCD := logB_CD.polyB
  have hA := polyB_A
  have hK := polyB_K
  have hNG := polyB_NG
  have hH := polyB_H
  have hCG := polyB_CG
  have hb := polyB_b₀
  have hX := polyB_X
  have hnl := logB_n
  have hrk : LogB AsmArgs.size (fun a : AsmArgs => glueRk a.n a.CD) := by
    unfold glueRk; fun_prop
  have hPB : PolyB AsmArgs.size (fun a : AsmArgs =>
      step5PB h a.n a.n' a.A (max (max a.H 2) a.b₀) (glueRk a.n a.CD) (glueGensB a.n a.CD a.CG)
        (glueHtB a.n a.n' a.A (max (max a.H 2) a.b₀) a.CD) 0 0 0 a.b₀) :=
    step5PB_polyB h hn hn' hA (by fun_prop) hrk (by fun_prop) (by fun_prop) (LogB.const 0)
      (PolyB.const 0) (PolyB.const 0) hb
  have hglue : PolyB AsmArgs.size (fun a : AsmArgs =>
      leafGlueBound h a.n a.n' a.A (max (max a.H 2) a.b₀) a.CD a.CG a.b₀) := by
    unfold leafGlueBound
    exact Step5Bounds.glueFoldBound_polyB h.CH.c h.MC hnl hn' hA (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hPB
  have hmerge : PolyB AsmArgs.size (fun a : AsmArgs =>
      mergeCoreBound h.MC a.n a.n' (a.NG + 1) (glueRk a.n a.CD) (glueGensB a.n a.CD a.CG)
        (max (Step5Bounds.gbHt a.n (a.A * a.A) a.H)
          (glueHtB a.n a.n' a.A (max (max a.H 2) a.b₀) a.CD))) :=
    mergeCoreBound_polyB h.MC hn hn' (by fun_prop) hrk (by fun_prop) (by fun_prop)
  have hspan : PolyB AsmArgs.size (fun a : AsmArgs =>
      ShellStepBounds.spanTimeBound h.CH.c a.n (a.A * a.A) a.H +
        ShellStepBounds.spanAllocBound h.CH.c a.n (a.A * a.A) a.H) := by
    fun_prop
  have hprep : PolyB AsmArgs.size (fun a : AsmArgs =>
      GLOneW.time a.W + GLOneW.alloc a.W + AsmPhaseW.ConsW.time a.NG + 30) := by
    fun_prop
  have hcand : PolyB AsmArgs.size (fun a : AsmArgs =>
      candPartBound a.n a.n' a.W a.A a.K (max a.H 2) a.X) := by
    fun_prop
  unfold leafBound
  fun_prop

/-- **The leaf in the form of the final theorem**: there are `A`, `e` such that at the uniform
bounds `B = FinalCompose.asmBdOf h cS a` of every instance `a` with positive definite `G`, every
word size `w ≥ 2` and every bounded instance `AsmTabB B T`,
`(h.phases SC).leaf.time w a.G a.G' T ≤ A (asmBdSize … + 1)^e`. -/
theorem leaf_le_asmBdSize (h : CitedResults)
    (SC : Lemma16W.StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) (cS : ℕ) :
    ∃ A e : ℕ, ∀ (a : Instance), a.G.PosDef → a.G'.PosDef → ∀ (w : ℕ), 2 ≤ w →
      ∀ T : AsmTab a.n a.n', AsmTabB (FinalCompose.asmBdOf h cS a) T → T.w ≤ 1 →
        (h.phases SC).leaf.time w a.G a.G' T ≤
          A * (SingleExponentialLIP.AsmBounds.asmBdSize a.n a.n' a.entryHt
            (FinalCompose.asmBdOf h cS a) + 1) ^ e := by
  -- the start height of the pending maps, polynomial in the size
  have hu : PolyB AsmArgs.size (fun a : AsmArgs => leafHt a.W (max a.H 2) + 1) := by
    have hW := logB_W.polyB
    have hH := polyB_H
    fun_prop
  obtain ⟨Au, eu, hAu⟩ := le_asmBdSize_of_polyB hu 1 0
  obtain ⟨E, hE⟩ := keysHt_asmBd_le_size
  obtain ⟨A, e, hAe⟩ := le_asmBdSize_of_polyB (leafBound_polyB h) Au (E + eu)
  refine ⟨A, e, fun a hG _ w hw T hT _ => ?_⟩
  set B := FinalCompose.asmBdOf h cS a with hB
  have h₁ := leafTime_le_bound h SC hw hT hG a.ht_G_le_entryHt a.ht_G'_le_entryHt
  have h₂ : leafHt B.W (max B.H 2) + 1 ≤
      Au * (SingleExponentialLIP.AsmBounds.asmBdSize a.n a.n' a.entryHt B + 1) ^ eu :=
    hAu a.n a.n' a.entryHt B 0 (by rw [pow_zero, mul_one])
  have h₃ := hE cS h.BS.c a.n _ a.n' a.entryHt _ Au eu h₂
  exact h₁.trans (hAe a.n a.n' a.entryHt B _ h₃)

end SingleExponentialLIP.WordRAM.AsmPhaseTimes
