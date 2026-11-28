import SingleExponentialLIP.Cost.AsmBounds4

/-!
# Lemma 18 at Level F: the children of an executed node keep the invariant

For a node of the assembly of indexed point sets (Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2) meeting the invariant
`AsmInv` at depth `j` with label dimension `w ≥ 2` (a split node), this module proves that its frame
(Lemma 16's transversal, the child bases, the restricted generators), its relabeled nodes, the first
calls at all label pairs, and its second calls are within the uniform bounds, and that the first
and second calls meet `AsmInv` at depth `j + 1`: the label dimension drops by a factor `2/3`
(Lemma 16's balance `w/3 ≤ dim S ≤ 2w/3`), the labels stay valid, the pieces nonempty and
disjoint, the Layer-2 matching is kept (`exists_matches_firstCall`, `exists_matches_asmSecond`),
the points are points of the root with no more multiplicity, and the label data have height at most
`asmLvlHt c n h₀ (j + 1) = asmStepHt c n (asmLvlHt c n h₀ j)` (`Cost/AsmBounds3.lean`).

## Main definitions and results

* **`AsmCtx`**: the context of the recursion (positive definite Gram matrices, root points and
  heights, `BSBounded`, the uniform bounds `AsmBdOK`).
* `SplitData`, `splitData_of`: the facts about Lemma 16's split at a node.
* **`relabel_bounded`**, **`firstCall_inv`**, **`secondCall_inv`**, **`frame_bounded`**.
-/

namespace SingleExponentialLIP.AsmBounds

open scoped RealInnerProductSpace
open Algorithm Submodule WordRAM.AsmBounds

variable {n n' : ℕ}

/-- **The context of the executed recursion**: positive definite Gram matrices `G`, `G'`, `n ≥ 1`,
root label dimension `w₀ ≤ n`, depth bound `dmax = asmDepth n`, at most `A` root points per side,
Gram entries and root points of height at most `Hpt`, the root height `h₀` at least `Hpt` and the
answer height `asmAnsHt n n' A Hpt`, Lemma 16's bounds `BSBounded BS c`, and uniform bounds `B`
meeting `AsmBdOK`. -/
structure AsmCtx (BS : BalancedSplit) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X₀ : List (Vec n)) (X'₀ : List (Vec n'))
    (w₀ c A dmax Hpt h₀ : ℕ) (B : AsmBd) : Prop where
  /-- `G` is positive definite. -/
  posDef : G.PosDef
  /-- `G'` is positive definite. -/
  posDef' : G'.PosDef
  /-- `n ≥ 1`. -/
  one_le : 1 ≤ n
  /-- The root label dimension. -/
  w₀_le : w₀ ≤ n
  /-- The depth bound. -/
  dmax_eq : dmax = asmDepth n
  /-- The root source points. -/
  X₀_len : X₀.length ≤ A
  /-- The root target points. -/
  X'₀_len : X'₀.length ≤ A
  /-- The entries of `G`. -/
  htG : ∀ i j, ht (G i j) ≤ Hpt
  /-- The entries of `G'`. -/
  htG' : ∀ i j, ht (G' i j) ≤ Hpt
  /-- The root source points. -/
  htX₀ : ∀ x ∈ X₀, ∀ k, ht (x k) ≤ Hpt
  /-- The root target points. -/
  htX'₀ : ∀ x ∈ X'₀, ∀ k, ht (x k) ≤ Hpt
  /-- The root height bounds the points. -/
  Hpt_le : Hpt ≤ h₀
  /-- The root height bounds the answers. -/
  ans_le : asmAnsHt n n' A Hpt ≤ h₀
  /-- Lemma 16's bounds. -/
  bs : BSBounded BS c
  /-- The uniform bounds. -/
  bd : AsmBdOK n c BS.c A dmax h₀ B

section Ctx

variable {BS : BalancedSplit} {O : SquareHNFOracle} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {X₀ : List (Vec n)} {X'₀ : List (Vec n')}
  {w₀ c A dmax Hpt h₀ : ℕ} {B : AsmBd}

/-- The depth bounds up to `dmax` are within the uniform height. -/
theorem AsmCtx.lvl_le (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B) {j : ℕ}
    (hj : j ≤ dmax) : asmLvlHt c n h₀ j ≤ B.H :=
  (asmLvlHt_mono ctx.one_le h₀ hj).trans ctx.bd.H_le

/-- The entries of `G` are within every depth bound. -/
theorem AsmCtx.htG_lvl (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B) (j : ℕ) :
    ∀ i k, ht (G i k) ≤ asmLvlHt c n h₀ j := fun i k =>
  ((ctx.htG i k).trans ctx.Hpt_le).trans (le_asmLvlHt ctx.one_le h₀ j)

/-- A split node at depth `j` has `j + 1 ≤ dmax`. -/
theorem AsmCtx.succ_le_dmax (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B) {j : ℕ}
    {T : AsmTab n n'} (hT : AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j T) (hw : 2 ≤ T.w) :
    j + 1 ≤ dmax := by
  rw [ctx.dmax_eq]
  refine succ_le_asmDepth ?_
  have h₁ := hT.w_geom
  have h₂ : 3 ^ j * 2 ≤ 3 ^ j * T.w := Nat.mul_le_mul_left _ hw
  have h₃ : 2 ^ j * w₀ ≤ 2 ^ j * n := Nat.mul_le_mul_left _ ctx.w₀_le
  linarith

/-- A point of the root has height at most `B.H`. -/
theorem AsmCtx.htX₀_B (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B) :
    ∀ x ∈ X₀, VecB B x := fun x hx k =>
  ((ctx.htX₀ x hx k).trans ctx.Hpt_le).trans
    ((le_asmLvlHt ctx.one_le h₀ dmax).trans ctx.bd.H_le)

/-- A target point of the root has height at most `B.H`. -/
theorem AsmCtx.htX'₀_B (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B) :
    ∀ x ∈ X'₀, VecB B x := fun x hx k =>
  ((ctx.htX'₀ x hx k).trans ctx.Hpt_le).trans
    ((le_asmLvlHt ctx.one_le h₀ dmax).trans ctx.bd.H_le)

end Ctx

/-! ### Lemma 16's split at a node -/

/-- **The facts about Lemma 16's split at a node** with height bound `h`: the child dimensions
(positive, smaller, at most `2w/3`), the child bases' heights, the transversal (at most
`2^{BS.c w}` elements of the label group), the subgroup's generators, and `π₁ y + π₂ y = y` on the
label span. -/
structure SplitData (BS : BalancedSplit) (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (c h : ℕ) (T : AsmTab n n') : Prop where
  /-- `dim E₁ < w`. -/
  len₁ : (T.splitB₁ BS HO G).length < T.w
  /-- `dim E₂ < w`. -/
  len₂ : (T.splitB₂ BS HO G).length < T.w
  /-- `3 dim E₁ ≤ 2 w`. -/
  geom₁ : 3 * (T.splitB₁ BS HO G).length ≤ 2 * T.w
  /-- `3 dim E₂ ≤ 2 w`. -/
  geom₂ : 3 * (T.splitB₂ BS HO G).length ≤ 2 * T.w
  /-- `dim E₁ ≥ 1`. -/
  pos₁ : 1 ≤ (T.splitB₁ BS HO G).length
  /-- `dim E₂ ≥ 1`. -/
  pos₂ : 1 ≤ (T.splitB₂ BS HO G).length
  /-- The basis of `M ∩ E₁`. -/
  ht₁ : ∀ v ∈ T.splitB₁ BS HO G, ∀ k, ht (v k) ≤ asmBHt c n h
  /-- The basis of `M ∩ E₂`. -/
  ht₂ : ∀ v ∈ T.splitB₂ BS HO G, ∀ k, ht (v k) ≤ asmBHt c n h
  /-- The transversal is short. -/
  R_len : (T.splitOut BS G).2.1.length ≤ 2 ^ (BS.c * T.w)
  /-- The transversal lies in the label group. -/
  R_mem : ∀ t ∈ (T.splitOut BS G).2.1, t ∈ T.labelCoset.group
  /-- The subgroup's generators lie in the label group. -/
  H_mem : ∀ g ∈ (T.splitOut BS G).1, g ∈ T.labelCoset.group
  /-- The subgroup has few generators. -/
  H_len : (T.splitOut BS G).1.length ≤ c * (n + 1) ^ c
  /-- `π₁ y + π₂ y = y` on the label span. -/
  sum : ∀ y ∈ span ℚ (Set.range T.basis),
    projF G (T.splitB₁ BS HO G) y + projF G (T.splitB₂ BS HO G) y = y

section Split

variable {BS : BalancedSplit} {O : SquareHNFOracle} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {X₀ : List (Vec n)} {X'₀ : List (Vec n')}
  {w₀ c A dmax Hpt h₀ : ℕ} {B : AsmBd}

/-- **Lemma 16's split at a node meeting the invariant** (`w ≥ 2`). -/
theorem splitData_of (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B) {j : ℕ}
    {T : AsmTab n n'} (hT : AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j T) (hw : 2 ≤ T.w) :
    SplitData BS (WordRAM.LatticeCoW.hermiteOf O) G c (asmLvlHt c n h₀ j) T := by
  have hG := ctx.posDef
  have hG' := ctx.posDef'
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hL := hT.labelsOK
  have hwn : T.w ≤ n := by have := hT.w_add; have := ctx.w₀_le; omega
  obtain ⟨hHmem, hRmem, -, hRlen, hSli, -, hw3, hw3'⟩ := T.toInst.splitOut_spec BS hb hbli hL hw
  obtain ⟨hlen₁, hlen₂⟩ := T.toInst.lengths_split BS (WordRAM.LatticeCoW.hermiteOf O) hQ hb hbQ
    hbli hL.li hSli
  have e₁ : (T.splitB₁ BS (WordRAM.LatticeCoW.hermiteOf O) G).length =
      (T.splitOut BS G).2.2.length := hlen₁
  have e₂ : (T.splitB₂ BS (WordRAM.LatticeCoW.hermiteOf O) G).length +
      (T.splitOut BS G).2.2.length = T.w := hlen₂
  have e₃ : T.w ≤ 3 * (T.splitOut BS G).2.2.length := hw3
  have e₄ : 3 * (T.splitOut BS G).2.2.length ≤ 2 * T.w := hw3'
  obtain ⟨hH, -, -⟩ := splitOut_bounds ctx.bs hb hbli hL hw hwn ctx.one_le (ctx.htG_lvl j)
    hT.basis_ht
  obtain ⟨hB₁, hB₂⟩ := ht_splitB_le O ctx.bs hb hbli hL hw hwn ctx.one_le (ctx.htG_lvl j)
    hT.basis_ht
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hB₁, hB₂, hRlen, hRmem, hHmem,
    hH, fun y hy => T.toInst.split_sum BS (WordRAM.LatticeCoW.hermiteOf O) hQ hb hbQ hbli hy⟩

end Split

/-! ### The children of a split node -/

section Children

variable {BS : BalancedSplit} {O : SquareHNFOracle} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {X₀ : List (Vec n)} {X'₀ : List (Vec n')}
  {w₀ c A dmax Hpt h₀ : ℕ} {B : AsmBd}

/-- **The relabeled node** of a split node meeting the invariant, for a transversal element `t`:
bounded (`AsmTabB`), with relabeled target labels `t⁻¹ z` of height at most `asmRelHt n h`. -/
theorem relabel_bounded (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B) {j : ℕ}
    {T : AsmTab n n'} (hT : AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j T) (hw : 2 ≤ T.w)
    {t : GL (Fin T.w) ℤ} (htR : t ∈ (T.splitOut BS G).2.1) :
    AsmTabB B (T.relabel t) ∧
      ∀ z ∈ (T.relabel t).Z, ∀ k, ht (z k) ≤ asmRelHt n (asmLvlHt c n h₀ j) := by
  have hG := ctx.posDef
  have hb := inner_srcVec (n' := n') hG
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hL := hT.labelsOK
  have hwn : T.w ≤ n := by have := hT.w_add; have := ctx.w₀_le; omega
  have hj1 := ctx.succ_le_dmax hT hw
  have hB1 : asmStepHt c n (asmLvlHt c n h₀ j) ≤ B.H := ctx.lvl_le hj1
  have hZ : ∀ z ∈ (T.relabel t).Z, ∀ k, ht (z k) ≤ asmRelHt n (asmLvlHt c n h₀ j) := by
    intro z hz k
    obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.1 hz
    exact ht_act_inv_le hb hbli hL hw hwn (ctx.htG_lvl j) hT.basis_ht htR (hT.Z_ht z₀ hz₀) k
  have hTB := hT.bounded
  have htB := ht_transversal_le hb hbli hL hw hwn (ctx.htG_lvl j) hT.basis_ht htR
  refine ⟨⟨hTB.w_le, hTB.basis, hTB.gens_len, hTB.gens, hTB.Y_len, hTB.Y, ?_, ?_, hTB.P, hTB.P',
    hTB.C, hTB.keysY, ⟨?_, ?_⟩⟩, hZ⟩
  · show (T.Z.map (T.act t⁻¹)).length ≤ B.A
    rw [List.length_map]
    exact hTB.Z_len
  · intro z hz k
    exact (hZ z hz k).trans ((asmRelHt_le_asmStepHt ctx.one_le).trans hB1)
  · show (AsmKey.act T.w T.basis t :: T.keysZ).length ≤ B.K
    rw [List.length_cons]
    have := hT.keysZ_len
    have := ctx.bd.K_le
    omega
  · intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨hTB.w_le, hTB.basis, fun i l =>
        (htB.1 i l).trans ((asmGrpHt_le_asmStepHt ctx.one_le).trans hB1)⟩
    · exact hTB.keysZ.2 k hk

/-- The pairs of the relabeled node: a source label `π₁ y` and a target label `π₁ (t⁻¹ z)`. -/
theorem mem_asmCoPairs_iff {HO : HermiteOracle} {T : AsmTab n n'} {t : GL (Fin T.w) ℤ}
    {q : Vec n × Vec n} (hq : q ∈ asmCoPairs G (asmCoFrameOf BS HO G T) (T.relabel t)) :
    q.1 ∈ (T.Y.map (projF G (T.splitB₁ BS HO G))).dedup ∧
      q.2 ∈ ((T.relabel t).Z.map (projF G (T.splitB₁ BS HO G))).dedup := by
  obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.1 hq
  obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hqa
  exact ⟨ha, ha'⟩

/-- **A first call meeting the invariant**, for abstract data of the call (the facts are supplied
separately; the statement only repackages them). -/
theorem firstCall_inv_of {L : ℕ → ℕ} {j : ℕ} {T' : AsmTab n n'} {B₂ : List (Vec n)}
    {gens₂ : List (GL (Fin B₂.length) ℤ)} {π₁ π₂ : Vec n → Vec n} {a a' : Vec n}
    (h_add : B₂.length + (j + 1) ≤ w₀) (h_geom : 3 ^ (j + 1) * B₂.length ≤ 2 ^ (j + 1) * w₀)
    (h_pos : 1 ≤ B₂.length) (hLab : (T'.toInst.firstCall B₂ gens₂ π₁ π₂ a a').LabelsOK G)
    (hPc : (T'.toInst.firstCall B₂ gens₂ π₁ π₂ a a').PiecesOK)
    (hM : ∃ J : IndexedPoints (EuclideanSpace ℝ (Fin (n + n'))),
      (T'.toInst.firstCall B₂ gens₂ π₁ π₂ a a').Matches (srcVec G n') (tgtVec n G') G G' J)
    (hmem : ∀ x ∈ asmSlicePts π₁ π₂ T'.Y T'.getP a, x ∈ X₀)
    (hmem' : ∀ x ∈ asmSlicePts π₁ π₂ T'.Z T'.getP' a', x ∈ X'₀)
    (hmass : (asmSlicePts π₁ π₂ T'.Y T'.getP a).length ≤ X₀.length)
    (hmass' : (asmSlicePts π₁ π₂ T'.Z T'.getP' a').length ≤ X'₀.length)
    (hbasis : ∀ i k, ht (B₂.get i k) ≤ L (j + 1))
    (hY : ∀ y ∈ asmSlice π₁ π₂ T'.Y a, ∀ k, ht (y k) ≤ L (j + 1))
    (hZ : ∀ z ∈ asmSlice π₁ π₂ T'.Z a', ∀ k, ht (z k) ≤ L (j + 1))
    (hbd : AsmTabB B (T'.firstCall B₂ gens₂ π₁ π₂ a a'))
    (hkY : T'.keysY.length + 1 ≤ j + 1) (hkZ : T'.keysZ.length + 1 ≤ 2 * (j + 1)) :
    AsmInv G G' X₀ X'₀ w₀ L B (j + 1) (T'.firstCall B₂ gens₂ π₁ π₂ a a') :=
  ⟨h_add, h_geom, fun _ => h_pos, hLab, hPc, hM, hmem, hmem', hmass, hmass', hbasis, hY, hZ, hbd,
    by show (AsmKey.shift a :: T'.keysY).length ≤ j + 1; rw [List.length_cons]; exact hkY,
    by show (AsmKey.shift a' :: T'.keysZ).length ≤ 2 * (j + 1); rw [List.length_cons]; exact hkZ⟩

/-- **The first calls of a split node meeting the invariant meet it one level down**, at every
label pair (also the pairs failing the point-count test, whose instances the table loop builds),
and the label pairs are bounded. -/
theorem firstCall_inv (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B) {HO : HermiteOracle}
    {j : ℕ} {T : AsmTab n n'} (hT : AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j T)
    (hw : 2 ≤ T.w) (sd : SplitData BS HO G c (asmLvlHt c n h₀ j) T)
    {t : GL (Fin T.w) ℤ} (htR : t ∈ (T.splitOut BS G).2.1) {q : Vec n × Vec n}
    (hq : q ∈ asmCoPairs G (asmCoFrameOf BS HO G T) (T.relabel t)) :
    VecB B q.1 ∧ VecB B q.2 ∧
      AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B (j + 1)
        (asmCoFirstReq G (asmCoFrameOf BS HO G T) (T.relabel t) q) := by
  have hG := ctx.posDef
  have hG' := ctx.posDef'
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hL := hT.labelsOK
  have hP := hT.piecesOK
  have hn := ctx.one_le
  have hwn : T.w ≤ n := by have := hT.w_add; have := ctx.w₀_le; omega
  have hj1 := ctx.succ_le_dmax hT hw
  have hB1 : asmStepHt c n (asmLvlHt c n h₀ j) ≤ B.H := ctx.lvl_le hj1
  obtain ⟨hTt, hZt⟩ := relabel_bounded ctx hT hw htR
  obtain ⟨ha, ha'⟩ := mem_asmCoPairs_iff hq
  obtain ⟨a, a'⟩ := q
  simp only at ha ha'
  set Lj := asmLvlHt c n h₀ j with hLj
  have hlen₁ : (T.splitB₁ BS HO G).length ≤ n := sd.len₁.le.trans hwn
  have hlen₂ : (T.splitB₂ BS HO G).length ≤ n := sd.len₂.le.trans hwn
  have htiso : IsQIsometry (T.toInst.labelCoset.gram G) t :=
    CosetF.isQIsometry_of_mem_group hL.valid (sd.R_mem t htR)
  have hinv : ∀ z ∈ T.Z, T.act t (T.act t⁻¹ z) = z := fun z hz =>
    T.toInst.act_act_inv hb hbli hL.li htiso (hL.memZ z hz)
  have hsumY : ∀ y ∈ (T.relabel t).Y,
      projF G (T.splitB₁ BS HO G) y + projF G (T.splitB₂ BS HO G) y = y :=
    fun y hy => sd.sum y (hL.memY y hy)
  have hsumZ : ∀ z ∈ (T.relabel t).Z,
      projF G (T.splitB₁ BS HO G) z + projF G (T.splitB₂ BS HO G) z = z := by
    intro z hz
    obtain ⟨z₀, -, rfl⟩ := List.mem_map.1 hz
    exact sd.sum _ (T.toInst.act_mem_span _ _)
  have hPt := (T.toInst.relabel_pieces hb hbli hL hP htiso).1
  have hL₁ := T.toInst.labelsOK_firstCall BS HO hb hbli hL hw t a a'
  -- heights of the projected labels
  have hYrel : ∀ y ∈ (T.relabel t).Y, ∀ k, ht (y k) ≤ asmRelHt n Lj := fun y hy k =>
    (hT.Y_ht y hy k).trans (le_asmRelHt hn)
  have hprojY : ∀ (V : List (Vec n)), V.length ≤ n → (∀ v ∈ V, ∀ k, ht (v k) ≤ asmBHt c n Lj) →
      ∀ y ∈ (T.relabel t).Y, ∀ k, ht (projF G V y k) ≤ asmStepHt c n Lj :=
    fun V hV hVH y hy k =>
      (ht_proj_le hn hV (ctx.htG_lvl j) hVH (hYrel y hy) k).trans asmLabHt_le_asmStepHt
  have hprojZ : ∀ (V : List (Vec n)), V.length ≤ n → (∀ v ∈ V, ∀ k, ht (v k) ≤ asmBHt c n Lj) →
      ∀ z ∈ (T.relabel t).Z, ∀ k, ht (projF G V z k) ≤ asmStepHt c n Lj :=
    fun V hV hVH z hz k =>
      (ht_proj_le hn hV (ctx.htG_lvl j) hVH (hZt z hz) k).trans asmLabHt_le_asmStepHt
  have hav : ∀ k, ht (a k) ≤ asmStepHt c n Lj := by
    intro k
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 ha)
    exact hprojY _ hlen₁ sd.ht₁ y hy k
  have hav' : ∀ k, ht (a' k) ≤ asmStepHt c n Lj := by
    intro k
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 ha')
    exact hprojZ _ hlen₁ sd.ht₁ z hz k
  refine ⟨fun k => (hav k).trans hB1, fun k => (hav' k).trans hB1, ?_⟩
  have hTB := hT.bounded
  have hsliceY : ∀ y ∈ asmSlice (projF G (T.splitB₁ BS HO G)) (projF G (T.splitB₂ BS HO G))
      (T.relabel t).Y a, ∀ k, ht (y k) ≤ asmStepHt c n Lj := by
    intro y hy k
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.1 hy
    exact hprojY _ hlen₂ sd.ht₂ y₀ (List.mem_of_mem_filter hy₀) k
  have hsliceZ : ∀ z ∈ asmSlice (projF G (T.splitB₁ BS HO G)) (projF G (T.splitB₂ BS HO G))
      (T.relabel t).Z a', ∀ k, ht (z k) ≤ asmStepHt c n Lj := by
    intro z hz k
    obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.1 hz
    exact hprojZ _ hlen₂ sd.ht₂ z₀ (List.mem_of_mem_filter hz₀) k
  have hgens₂ : ∀ g ∈ T.restrictGens (T.splitB₂ BS HO G) (T.splitOut BS G).1, GLB B g :=
    fun g hg i l => (ht_child_gens_le hn hb hbli hL₁.valid hlen₂ (ctx.htG_lvl j)
      (fun i k => sd.ht₂ _ (List.get_mem _ i) k) hg i l).trans (asmGrpB_le_asmStepHt.trans hB1)
  have hpts : (T.relabel t).pts = T.pts := pts_relabel T t
  have hpts' : (T.relabel t).pts' = T.pts' := pts'_relabel_eq T t hinv
  have hmass₀ : ((T.relabel t).Y.flatMap (T.relabel t).getP).length = T.pts.length := by
    rw [← hpts]
    rfl
  have hmass₀' : ((T.relabel t).Z.flatMap (T.relabel t).getP').length = T.pts'.length := by
    rw [← hpts']
    rfl
  have hkZ : (T.relabel t).keysZ.length = T.keysZ.length + 1 := List.length_cons
  have hbas₀ : ∀ (i : Fin (T.splitB₂ BS HO G).length) (k : Fin n),
      ht ((T.splitB₂ BS HO G).get i k) ≤ asmStepHt c n Lj :=
    fun i k => (sd.ht₂ _ (List.get_mem _ i) k).trans (asmBHt_le_asmStepHt hn)
  show AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B (j + 1)
    ((T.relabel t).firstCall (T.splitB₂ BS HO G)
      (T.restrictGens (T.splitB₂ BS HO G) (T.splitOut BS G).1) (projF G (T.splitB₁ BS HO G))
      (projF G (T.splitB₂ BS HO G)) a a')
  refine firstCall_inv_of ?_ ?_ sd.pos₂ hL₁
    ⟨asmPiecesOK_first hsumY hPt.1 a, asmPiecesOK_first hsumZ hPt.2 a'⟩ ?_ ?_ ?_ ?_ ?_
    hbas₀ hsliceY hsliceZ ?_ ?_ ?_
  · have := sd.len₂
    have := hT.w_add
    omega
  · have h1 := hT.w_geom
    have h2 := sd.geom₂
    calc 3 ^ (j + 1) * (T.splitB₂ BS HO G).length
        = 3 ^ j * (3 * (T.splitB₂ BS HO G).length) := by ring
      _ ≤ 3 ^ j * (2 * T.w) := Nat.mul_le_mul_left _ h2
      _ = 2 * (3 ^ j * T.w) := by ring
      _ ≤ 2 * (2 ^ j * w₀) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (j + 1) * w₀ := by ring
  · obtain ⟨J, hM⟩ := hT.realizes
    exact exists_matches_firstCall BS HO hQ hb hbQ hbli hM hL (sd.R_mem t htR) a a'
  · intro x hx
    have : x ∈ (T.relabel t).pts := mem_of_mem_asmSlicePts hsumY hx
    rw [hpts] at this
    exact hT.mem_pts x this
  · intro x hx
    have : x ∈ (T.relabel t).pts' := mem_of_mem_asmSlicePts hsumZ hx
    rw [hpts'] at this
    exact hT.mem_pts' x this
  · have h1 := length_asmSlicePts_le (PF := (T.relabel t).getP) hsumY a
    have h3 := hT.mass
    omega
  · have h1 := length_asmSlicePts_le (PF := (T.relabel t).getP') hsumZ a'
    have h3 := hT.mass'
    omega
  · have hbas : ∀ i : Fin (T.splitB₂ BS HO G).length, VecB B ((T.splitB₂ BS HO G).get i) :=
      fun i k => ((sd.ht₂ _ (List.get_mem _ i) k).trans (asmBHt_le_asmStepHt hn)).trans hB1
    exact {
      w_le := (sd.len₂.le.trans hwn).trans ctx.bd.W_le
      basis := hbas
      gens_len := (List.length_filterMap_le _ _).trans (sd.H_len.trans ctx.bd.NG_le)
      gens := hgens₂
      Y_len := by
        show ((T.Y.filter _).map _).length ≤ B.A
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans hTB.Y_len
      Y := fun y hy k => (hsliceY y hy k).trans hB1
      Z_len := by
        show (((T.relabel t).Z.filter _).map _).length ≤ B.A
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans hTt.Z_len
      Z := fun z hz k => (hsliceZ z hz k).trans hB1
      P := hTB.P
      P' := hTB.P'
      C := hTB.C
      keysY := by
        refine ⟨?_, fun k hk => ?_⟩
        · show (AsmKey.shift a :: T.keysY).length ≤ B.K
          rw [List.length_cons]
          have := hT.keysY_len
          have := ctx.bd.K_le
          omega
        · rcases List.mem_cons.1 hk with rfl | hk
          · exact fun i => (hav i).trans hB1
          · exact hTB.keysY.2 k hk
      keysZ := by
        refine ⟨?_, fun k hk => ?_⟩
        · show (AsmKey.shift a' :: (T.relabel t).keysZ).length ≤ B.K
          rw [List.length_cons, hkZ]
          have := hT.keysZ_len
          have := ctx.bd.K_le
          omega
        · rcases List.mem_cons.1 hk with rfl | hk
          · exact fun i => (hav' i).trans hB1
          · exact hTt.keysZ.2 k hk }
  · show T.keysY.length + 1 ≤ j + 1
    have := hT.keysY_len
    omega
  · rw [hkZ]
    have := hT.keysZ_len
    omega

/-- **The completed table of first-call answers** of a transversal element of a split node meeting
the invariant, for an answering function `rec` bounded on the instances meeting the invariant one
level down: at most `A²` rows, bounded label pairs and bounded answers. -/
theorem table_bounded (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B) {HO : HermiteOracle}
    {j : ℕ} {T : AsmTab n n'} (hT : AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j T)
    (hw : 2 ≤ T.w) (sd : SplitData BS HO G c (asmLvlHt c n h₀ j) T)
    {rec : AsmTab n n' → Option (CosetF n n')}
    (hans : ∀ J : AsmTab n n', J.w < T.w →
      AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B (j + 1) J → AnsB B (rec J))
    {t : GL (Fin T.w) ℤ} (htR : t ∈ (T.splitOut BS G).2.1) :
    PairRowsB B ((asmCoPairs G (asmCoFrameOf BS HO G T) (T.relabel t)).map
      (rowOf G (asmCoFrameOf BS HO G T) (T.relabel t) rec)) := by
  obtain ⟨hTt, -⟩ := relabel_bounded ctx hT hw htR
  refine ⟨?_, fun e he => ?_⟩
  · rw [List.length_map]
    exact (length_asmCoPairs_le _ _ _).trans (Nat.mul_le_mul hTt.Y_len hTt.Z_len)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨hp₁, hp₂, hpinv⟩ := firstCall_inv ctx hT hw sd htR hp
    refine ⟨hp₁, hp₂, fun C hC => ?_⟩
    change asmTabFirst rec (asmCoFirstReq G (asmCoFrameOf BS HO G T) (T.relabel t) p) = some C
      at hC
    unfold asmTabFirst at hC
    split_ifs at hC
    exact hans _ sd.len₂ hpinv C hC

/-- **A second call meeting the invariant**, for abstract data of the call (the facts are supplied
separately; the statement only repackages them). -/
theorem secondCall_inv_of {L : ℕ → ℕ} {j : ℕ} {T' : AsmTab n n'} {B₁ : List (Vec n)}
    {gens₁ : List (GL (Fin B₁.length) ℤ)} {π₁ π₂ : Vec n → Vec n}
    {tbl : List ((Vec n × Vec n) × Option (CosetF n n'))}
    (h_add : B₁.length + (j + 1) ≤ w₀) (h_geom : 3 ^ (j + 1) * B₁.length ≤ 2 ^ (j + 1) * w₀)
    (h_pos : 1 ≤ B₁.length) (hLab : (T'.secondCall B₁ gens₁ π₁ π₂ tbl).toInst.LabelsOK G)
    (hPc : (T'.secondCall B₁ gens₁ π₁ π₂ tbl).toInst.PiecesOK)
    (hM : ∃ J : IndexedPoints (EuclideanSpace ℝ (Fin (n + n'))),
      (T'.secondCall B₁ gens₁ π₁ π₂ tbl).toInst.Matches (srcVec G n') (tgtVec n G') G G' J)
    (hmem : ∀ x ∈ T'.pts, x ∈ X₀) (hmem' : ∀ x ∈ T'.pts', x ∈ X'₀)
    (hmass : T'.pts.length ≤ X₀.length) (hmass' : T'.pts'.length ≤ X'₀.length)
    (hsumY : ∀ y ∈ T'.Y, π₁ y + π₂ y = y) (hsumZ : ∀ z ∈ T'.Z, π₁ z + π₂ z = z)
    (hbasis : ∀ i k, ht (B₁.get i k) ≤ L (j + 1))
    (hY : ∀ y ∈ (T'.Y.map π₁).dedup, ∀ k, ht (y k) ≤ L (j + 1))
    (hZ : ∀ z ∈ (T'.Z.map π₁).dedup, ∀ k, ht (z k) ≤ L (j + 1))
    (hbd : AsmTabB B (T'.secondCall B₁ gens₁ π₁ π₂ tbl)) :
    AsmInv G G' X₀ X'₀ w₀ L B (j + 1) (T'.secondCall B₁ gens₁ π₁ π₂ tbl) := by
  refine ⟨h_add, h_geom, fun _ => h_pos, hLab, hPc, hM, fun x hx => ?_, fun x hx => ?_, ?_, ?_,
    hbasis, hY, hZ, hbd, Nat.zero_le _, Nat.zero_le _⟩
  · rw [pts_secondCall] at hx
    obtain ⟨a, -, hxa⟩ := List.mem_flatMap.1 hx
    exact hmem x (mem_of_mem_asmSlicePts hsumY hxa)
  · rw [pts'_secondCall] at hx
    obtain ⟨a, -, hxa⟩ := List.mem_flatMap.1 hx
    exact hmem' x (mem_of_mem_asmSlicePts hsumZ hxa)
  · rw [pts_secondCall, length_flatMap_asmSlicePts hsumY]
    exact hmass
  · rw [pts'_secondCall, length_flatMap_asmSlicePts hsumZ]
    exact hmass'

/-- **The second calls of a split node meeting the invariant meet it one level down**, for an
answering function `rec` (read at Level F as `recI`) whose answers on the instances of smaller label
dimension satisfy (30) (`hspec`) and are bounded on the instances meeting the invariant one level
down (`hans`). -/
theorem secondCall_inv (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B) {HO : HermiteOracle}
    {j : ℕ} {T : AsmTab n n'} (hT : AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j T)
    (hw : 2 ≤ T.w) (sd : SplitData BS HO G c (asmLvlHt c n h₀ j) T)
    {rec : AsmTab n n' → Option (CosetF n n')} {recI : AsmInst n n' → Option (CosetF n n')}
    (hrecI : ∀ T, rec T = recI T.toInst)
    (hspec : ∀ (I' : AsmInst n n') (J' : IndexedPoints (EuclideanSpace ℝ (Fin (n + n')))),
      I'.w < T.toInst.w → I'.Matches (srcVec G n') (tgtVec n G') G G' J' → I'.LabelsOK G →
        AsmSpec (srcVec G n') (tgtVec n G') G G' J' (I'.labelCoset.realizedGroup (srcVec G n'))
          (recI I'))
    (hans : ∀ J : AsmTab n n', J.w < T.w →
      AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B (j + 1) J → AnsB B (rec J))
    {t : GL (Fin T.w) ℤ} (htR : t ∈ (T.splitOut BS G).2.1) :
    AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B (j + 1) (asmTabSecond BS HO G rec T t) := by
  have hG := ctx.posDef
  have hG' := ctx.posDef'
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hL := hT.labelsOK
  have hP := hT.piecesOK
  have hn := ctx.one_le
  have hwn : T.w ≤ n := by have := hT.w_add; have := ctx.w₀_le; omega
  have hj1 := ctx.succ_le_dmax hT hw
  have hB1 : asmStepHt c n (asmLvlHt c n h₀ j) ≤ B.H := ctx.lvl_le hj1
  obtain ⟨hTt, hZt⟩ := relabel_bounded ctx hT hw htR
  set Lj := asmLvlHt c n h₀ j with hLj
  have hlen₁ : (T.splitB₁ BS HO G).length ≤ n := sd.len₁.le.trans hwn
  have htiso : IsQIsometry (T.toInst.labelCoset.gram G) t :=
    CosetF.isQIsometry_of_mem_group hL.valid (sd.R_mem t htR)
  have hinv : ∀ z ∈ T.Z, T.act t (T.act t⁻¹ z) = z := fun z hz =>
    T.toInst.act_act_inv hb hbli hL.li htiso (hL.memZ z hz)
  have hsumY : ∀ y ∈ (T.relabel t).Y,
      projF G (T.splitB₁ BS HO G) y + projF G (T.splitB₂ BS HO G) y = y :=
    fun y hy => sd.sum y (hL.memY y hy)
  have hsumZ : ∀ z ∈ (T.relabel t).Z,
      projF G (T.splitB₁ BS HO G) z + projF G (T.splitB₂ BS HO G) z = z := by
    intro z hz
    obtain ⟨z₀, -, rfl⟩ := List.mem_map.1 hz
    exact sd.sum _ (T.toInst.act_mem_span _ _)
  have hPt := (T.toInst.relabel_pieces hb hbli hL hP htiso).1
  have hpts : (T.relabel t).pts = T.pts := pts_relabel T t
  have hpts' : (T.relabel t).pts' = T.pts' := pts'_relabel_eq T t hinv
  have hprojY : ∀ y ∈ (T.relabel t).Y, ∀ k,
      ht (projF G (T.splitB₁ BS HO G) y k) ≤ asmStepHt c n Lj := fun y hy k =>
    (ht_proj_le hn hlen₁ (ctx.htG_lvl j) sd.ht₁
      (fun k => (hT.Y_ht y hy k).trans (le_asmRelHt hn)) k).trans asmLabHt_le_asmStepHt
  have hprojZ : ∀ z ∈ (T.relabel t).Z, ∀ k,
      ht (projF G (T.splitB₁ BS HO G) z k) ≤ asmStepHt c n Lj := fun z hz k =>
    (ht_proj_le hn hlen₁ (ctx.htG_lvl j) sd.ht₁ (hZt z hz) k).trans asmLabHt_le_asmStepHt
  have hY : ∀ y ∈ ((T.relabel t).Y.map (projF G (T.splitB₁ BS HO G))).dedup, ∀ k,
      ht (y k) ≤ asmStepHt c n Lj := by
    intro y hy k
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hy)
    exact hprojY y₀ hy₀ k
  have hZ : ∀ z ∈ ((T.relabel t).Z.map (projF G (T.splitB₁ BS HO G))).dedup, ∀ k,
      ht (z k) ≤ asmStepHt c n Lj := by
    intro z hz k
    obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hz)
    exact hprojZ z₀ hz₀ k
  have e₂ : (asmTabSecond BS HO G rec T t).toInst = asmSecond BS HO G recI T.toInst t :=
    asmTabSecond_toInst BS HO G hrecI T t
  have hL₂ : (asmTabSecond BS HO G rec T t).toInst.LabelsOK G := by
    rw [e₂]
    exact T.toInst.labelsOK_asmSecond BS HO hb hbli hL hw recI t
  have hgens₁ : ∀ g ∈ T.restrictGens (T.splitB₁ BS HO G) (T.splitOut BS G).1, GLB B g :=
    fun g hg i l => (ht_child_gens_le hn hb hbli hL₂.valid hlen₁ (ctx.htG_lvl j)
      (fun i k => sd.ht₁ _ (List.get_mem _ i) k) hg i l).trans (asmGrpB_le_asmStepHt.trans hB1)
  have hbas : ∀ i : Fin (T.splitB₁ BS HO G).length, VecB B ((T.splitB₁ BS HO G).get i) :=
    fun i k => ((sd.ht₁ _ (List.get_mem _ i) k).trans (asmBHt_le_asmStepHt hn)).trans hB1
  have hbas₀ : ∀ (i : Fin (T.splitB₁ BS HO G).length) (k : Fin n),
      ht ((T.splitB₁ BS HO G).get i k) ≤ asmStepHt c n Lj :=
    fun i k => (sd.ht₁ _ (List.get_mem _ i) k).trans (asmBHt_le_asmStepHt hn)
  have hTB := hT.bounded
  have hmassA : T.pts.length ≤ B.A := hT.mass.trans (ctx.X₀_len.trans ctx.bd.A_le)
  have hmassA' : T.pts'.length ≤ B.A := hT.mass'.trans (ctx.X'₀_len.trans ctx.bd.A_le)
  have htab := table_bounded ctx hT hw sd hans htR
  have htab' : asmTabTable rec (T.relabel t) (T.splitB₂ BS HO G)
      (T.restrictGens (T.splitB₂ BS HO G) (T.splitOut BS G).1) (projF G (T.splitB₁ BS HO G))
      (projF G (T.splitB₂ BS HO G)) =
      (asmCoPairs G (asmCoFrameOf BS HO G T) (T.relabel t)).map
        (rowOf G (asmCoFrameOf BS HO G T) (T.relabel t) rec) :=
    (asmCoTable_eq G rec (asmCoFrameOf BS HO G T) (T.relabel t)).symm
  show AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B (j + 1)
    ((T.relabel t).secondCall (T.splitB₁ BS HO G)
      (T.restrictGens (T.splitB₁ BS HO G) (T.splitOut BS G).1) (projF G (T.splitB₁ BS HO G))
      (projF G (T.splitB₂ BS HO G))
      (asmTabTable rec (T.relabel t) (T.splitB₂ BS HO G)
        (T.restrictGens (T.splitB₂ BS HO G) (T.splitOut BS G).1) (projF G (T.splitB₁ BS HO G))
        (projF G (T.splitB₂ BS HO G))))
  refine secondCall_inv_of ?_ ?_ sd.pos₁ hL₂ ?_ ?_ (by rw [hpts]; exact hT.mem_pts)
    (by rw [hpts']; exact hT.mem_pts') (by rw [hpts]; exact hT.mass)
    (by rw [hpts']; exact hT.mass') hsumY hsumZ hbas₀ hY hZ ?_
  · have := sd.len₁
    have := hT.w_add
    omega
  · have h1 := hT.w_geom
    have h2 := sd.geom₁
    calc 3 ^ (j + 1) * (T.splitB₁ BS HO G).length
        = 3 ^ j * (3 * (T.splitB₁ BS HO G).length) := by ring
      _ ≤ 3 ^ j * (2 * T.w) := Nat.mul_le_mul_left _ h2
      _ = 2 * (3 ^ j * T.w) := by ring
      _ ≤ 2 * (2 ^ j * w₀) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (j + 1) * w₀ := by ring
  · show (asmTabSecond BS HO G rec T t).toInst.PiecesOK
    rw [e₂]
    exact ⟨asmPiecesOK_second hsumY hPt.1, asmPiecesOK_second hsumZ hPt.2⟩
  · show ∃ J, (asmTabSecond BS HO G rec T t).toInst.Matches (srcVec G n') (tgtVec n G') G G' J
    rw [e₂]
    obtain ⟨J, hM⟩ := hT.realizes
    exact exists_matches_asmSecond BS HO hQ hb hbQ hbli hM hL hw recI hspec (sd.R_mem t htR)
  · have hpiece : ∀ {m : ℕ} (Ys : List (Vec n)) (PF : Vec n → List (Vec m)) (X : List (Vec m)),
        (∀ y ∈ Ys, projF G (T.splitB₁ BS HO G) y + projF G (T.splitB₂ BS HO G) y = y) →
        (∀ x ∈ Ys.flatMap PF, x ∈ X) → (Ys.flatMap PF).length ≤ B.A → (∀ x ∈ X, VecB B x) →
        (∀ y ∈ Ys, ∀ k, ht (projF G (T.splitB₁ BS HO G) y k) ≤ asmStepHt c n Lj) →
        Ys.length ≤ B.A →
        PieceTabB B ((Ys.map (projF G (T.splitB₁ BS HO G))).dedup.map fun a =>
          (a, asmSlicePts (projF G (T.splitB₁ BS HO G)) (projF G (T.splitB₂ BS HO G)) Ys PF a)) := by
      intro m Ys PF X hs hX hlen hXB hpr hYs
      refine ⟨?_, fun e he => ?_⟩
      · rw [List.length_map]
        exact ((List.dedup_sublist _).length_le.trans (List.length_map _).le).trans hYs
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 ha)
        exact ⟨fun k => (hpr y hy k).trans hB1, (length_asmSlicePts_le hs _).trans hlen,
          fun x hx => hXB x (hX x (mem_of_mem_asmSlicePts hs hx))⟩
    exact {
      w_le := (sd.len₁.le.trans hwn).trans ctx.bd.W_le
      basis := hbas
      gens_len := (List.length_filterMap_le _ _).trans (sd.H_len.trans ctx.bd.NG_le)
      gens := hgens₁
      Y_len := ((List.dedup_sublist _).length_le.trans (List.length_map _).le).trans hTB.Y_len
      Y := fun y hy k => (hY y hy k).trans hB1
      Z_len := ((List.dedup_sublist _).length_le.trans (List.length_map _).le).trans hTt.Z_len
      Z := fun z hz k => (hZ z hz k).trans hB1
      P := hpiece _ _ X₀ hsumY (by rw [show (T.relabel t).Y.flatMap (T.relabel t).getP =
          (T.relabel t).pts from rfl, hpts]; exact hT.mem_pts)
        (by rw [show (T.relabel t).Y.flatMap (T.relabel t).getP = (T.relabel t).pts from rfl,
          hpts]; exact hmassA) ctx.htX₀_B hprojY hTB.Y_len
      P' := hpiece _ _ X'₀ hsumZ (by rw [show (T.relabel t).Z.flatMap (T.relabel t).getP' =
          (T.relabel t).pts' from rfl, hpts']; exact hT.mem_pts')
        (by rw [show (T.relabel t).Z.flatMap (T.relabel t).getP' = (T.relabel t).pts' from rfl,
          hpts']; exact hmassA') ctx.htX'₀_B hprojZ hTt.Z_len
      C := by
        show PairRowsB B _
        rw [htab']
        exact htab
      keysY := ⟨Nat.zero_le _, fun k hk => absurd hk List.not_mem_nil⟩
      keysZ := ⟨Nat.zero_le _, fun k hk => absurd hk List.not_mem_nil⟩ }

/-- **The frame of a split node meeting the invariant** is bounded, given the bound on the integral
basis of its points (`hspan`, proved for the Hermite oracle of the instance). -/
theorem frame_bounded (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B) {HO : HermiteOracle}
    {j : ℕ} {T : AsmTab n n'} (hT : AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j T)
    (hw : 2 ≤ T.w) (sd : SplitData BS HO G c (asmLvlHt c n h₀ j) T)
    (hspan : ∀ v ∈ spanBasis HO T.pts, VecB B v) :
    AsmFrameB B HO (asmCoFrameOf BS HO G T) := by
  have hG := ctx.posDef
  have hb := inner_srcVec (n' := n') hG
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hL := hT.labelsOK
  have hn := ctx.one_le
  have hwn : T.w ≤ n := by have := hT.w_add; have := ctx.w₀_le; omega
  have hj1 := ctx.succ_le_dmax hT hw
  have hB1 : asmStepHt c n (asmLvlHt c n h₀ j) ≤ B.H := ctx.lvl_le hj1
  have hlen₁ : (T.splitB₁ BS HO G).length ≤ n := sd.len₁.le.trans hwn
  have hlen₂ : (T.splitB₂ BS HO G).length ≤ n := sd.len₂.le.trans hwn
  have hV₁ : (⟨(T.splitB₁ BS HO G).length, (T.splitB₁ BS HO G).get, (T.splitB₁ BS HO G).get,
      T.restrictGens (T.splitB₁ BS HO G) (T.splitOut BS G).1⟩ : CosetF n n).Valid G G :=
    ⟨T.toInst.linearIndependent_splitB₁ BS HO (G := G), fun _ _ => rfl,
      T.toInst.isQIsometry_restrictGens BS hb hbli hL hw (T.toInst.splitB_mem HO _)⟩
  have hV₂ : (⟨(T.splitB₂ BS HO G).length, (T.splitB₂ BS HO G).get, (T.splitB₂ BS HO G).get,
      T.restrictGens (T.splitB₂ BS HO G) (T.splitOut BS G).1⟩ : CosetF n n).Valid G G :=
    ⟨T.toInst.linearIndependent_splitB₂ BS HO (G := G), fun _ _ => rfl,
      T.toInst.isQIsometry_restrictGens BS hb hbli hL hw (T.toInst.splitB_mem HO _)⟩
  exact {
    node := hT.bounded
    R_len := sd.R_len.trans ((Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left _ hwn)).trans ctx.bd.NR_le)
    R := fun t htR => by
      have h := ht_transversal_le hb hbli hL hw hwn (ctx.htG_lvl j) hT.basis_ht htR
      exact ⟨fun i l => (h.1 i l).trans ((asmGrpHt_le_asmStepHt hn).trans hB1),
        fun i l => (h.2 i l).trans ((asmGrpHt_le_asmStepHt hn).trans hB1)⟩
    B₁_len := (sd.len₁.le.trans hwn).trans ctx.bd.W_le
    B₁ := fun v hv k => ((sd.ht₁ v hv k).trans (asmBHt_le_asmStepHt hn)).trans hB1
    B₂_len := (sd.len₂.le.trans hwn).trans ctx.bd.W_le
    B₂ := fun v hv k => ((sd.ht₂ v hv k).trans (asmBHt_le_asmStepHt hn)).trans hB1
    gens₁_len := (List.length_filterMap_le _ _).trans (sd.H_len.trans ctx.bd.NG_le)
    gens₁ := fun g hg i l => (ht_child_gens_le hn hb hbli hV₁ hlen₁ (ctx.htG_lvl j)
      (fun i k => sd.ht₁ _ (List.get_mem _ i) k) hg i l).trans (asmGrpB_le_asmStepHt.trans hB1)
    gens₂_len := (List.length_filterMap_le _ _).trans (sd.H_len.trans ctx.bd.NG_le)
    gens₂ := fun g hg i l => (ht_child_gens_le hn hb hbli hV₂ hlen₂ (ctx.htG_lvl j)
      (fun i k => sd.ht₂ _ (List.get_mem _ i) k) hg i l).trans (asmGrpB_le_asmStepHt.trans hB1)
    span_len := (length_spanBasis_le_dim HO _).trans ctx.bd.W_le
    span := hspan }

/-- **The bounded data of a split node meeting the invariant** (`AsmNodeB`), for an answering
function as in `secondCall_inv`. -/
theorem node_bounded (ctx : AsmCtx BS G G' X₀ X'₀ w₀ c A dmax Hpt h₀ B) {HO : HermiteOracle}
    {j : ℕ} {T : AsmTab n n'} (hT : AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B j T)
    (hw : 2 ≤ T.w) (sd : SplitData BS HO G c (asmLvlHt c n h₀ j) T)
    (hspan : ∀ v ∈ spanBasis HO T.pts, VecB B v)
    {rec : AsmTab n n' → Option (CosetF n n')} {recI : AsmInst n n' → Option (CosetF n n')}
    (hrecI : ∀ T, rec T = recI T.toInst)
    (hspec : ∀ (I' : AsmInst n n') (J' : IndexedPoints (EuclideanSpace ℝ (Fin (n + n')))),
      I'.w < T.toInst.w → I'.Matches (srcVec G n') (tgtVec n G') G G' J' → I'.LabelsOK G →
        AsmSpec (srcVec G n') (tgtVec n G') G G' J' (I'.labelCoset.realizedGroup (srcVec G n'))
          (recI I'))
    (hans : ∀ J : AsmTab n n', J.w < T.w →
      AsmInv G G' X₀ X'₀ w₀ (asmLvlHt c n h₀) B (j + 1) J → AnsB B (rec J)) :
    AsmNodeB G HO B (asmCoFrameOf BS HO G T) rec where
  frame := frame_bounded ctx hT hw sd hspan
  relabel := fun t htR => (relabel_bounded ctx hT hw htR).1
  first := fun t htR q hq => by
    obtain ⟨h₁, h₂, h₃⟩ := firstCall_inv ctx hT hw sd htR hq
    exact ⟨h₁, h₂, h₃.bounded⟩
  table := fun t htR => table_bounded ctx hT hw sd hans htR
  second := fun t htR => by
    rw [asmCoSecondOf_frameOf]
    exact hans _ sd.len₁ (secondCall_inv ctx hT hw sd hrecI hspec hans htR)

end Children

end SingleExponentialLIP.AsmBounds
