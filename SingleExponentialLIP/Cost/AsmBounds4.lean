import SingleExponentialLIP.Cost.AsmBounds3
import SingleExponentialLIP.Cost.Step4Bounds

/-!
# Lemma 18 at Level F: the invariant of the executed recursion, the answers, the depth

The executed recursion of the assembly of indexed point sets (Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2) starts at the first-order
instance `T₀` of an executed Step 4 call. This module states the invariant `AsmInv` that every
executed node satisfies at its depth `j` (its label dimension decreases, by a factor `2/3` at each
level by Lemma 16's balance; its labels are valid; its pieces nonempty and disjoint; it realizes a
Layer-2 instance; its points are points of `T₀`; its label data have height at most
`asmLvlHt c n h₀ j`; all its data are within the uniform bounds `B`), and proves the two facts used
at every node:

* **`ansB_assemblyTabF`**: the answer of the recursion at a node meeting the invariant is `none` or
  a coset of rank at most `n` with at most `2 n²` generators and height at most `asmAnsHt n n' A H`
  (through the correctness `assemblyTabF_correct`: the answer is valid, a merge over
  `spanBasis X`, and its maps send `X` onto `X'`; Lemma 8's (20) for the generators; the images of
  the reference basis lie in `ℤX'₀`). The bound does not depend on the depth: answers do not
  compound.
* **`succ_le_asmDepth`**: a split node at depth `j` (label dimension `≥ 2`, `3^j w ≤ 2^j w₀`,
  `w₀ ≤ n`) has `j + 1 ≤ asmDepth n = ⌊log₂ n²⌋`: the depth is logarithmic, so the height bound
  `asmLvlHt c n h₀ (asmDepth n)` is a product of `O(log n)` one-level factors `(n + 1)^{O(1)}`
  (the paper's `2^{O(log² (2w))}`).

## Main definitions

* `asmSpanHt`, `asmAnsHt`: the height bounds of the reference bases and of the answers.
* `asmDepth n = Nat.log 2 (n * n)`.
* **`AsmBdOK n c cR A dmax h₀ B`**: the requirements on the uniform bounds `B`.
* **`AsmInv G G' X₀ X'₀ w₀ L B j T`**: the invariant of an executed node at depth `j`.
-/

namespace SingleExponentialLIP.AsmBounds

open scoped RealInnerProductSpace
open Algorithm Submodule WordRAM.AsmBounds

variable {n n' : ℕ}

/-! ### The bounds -/

/-- The height bound of the integral basis `spanBasis` of at most `A` points of height at most `H`
(`ht_spanBasis_le_poly` with `m = A n + 1`). -/
def asmSpanHt (n A H : ℕ) : ℕ :=
  3 * (A * n + 1) ^ 2 * (H + 1)

/-- **The height bound of the answers of the assembly**: the reference basis (`asmSpanHt`), the
generators (Lemma 8's (20) with Cramer, `answerGenHt`), and the representative images in `ℤX'₀`
(at most `A` target points of height at most `H`, `answerHt_ht_rep_le`). -/
def asmAnsHt (n n' A H : ℕ) : ℕ :=
  asmSpanHt n A H + answerGenHt n (answerFormHt n (asmSpanHt n A H)) +
    (A * n' * H + cramerExp n' H + answerFormHt n (asmSpanHt n A H) + 2)

/-- The depth bound of the recursion: `⌊log₂ n²⌋`. -/
def asmDepth (n : ℕ) : ℕ :=
  Nat.log 2 (n * n)

/-- **The requirements on the uniform bounds** `B` for root data of dimension `n`, Lemma 16 with
constants `c` (`BSBounded`) and `cR` (transversals of at most `2^{cR w}` elements), at most `A`
points per side, depth at most `dmax` and root height `h₀`. -/
structure AsmBdOK (n c cR A dmax h₀ : ℕ) (B : AsmBd) : Prop where
  /-- Dimensions. -/
  W_le : n ≤ B.W
  /-- Points and labels. -/
  A_le : A ≤ B.A
  /-- Pending maps. -/
  K_le : 2 * dmax + 2 ≤ B.K
  /-- Generators at the root. -/
  NG₀_le : 2 * (n * n) ≤ B.NG
  /-- Generators below the root (Lemma 16's subgroup). -/
  NG_le : c * (n + 1) ^ c ≤ B.NG
  /-- Transversals. -/
  NR_le : 2 ^ (cR * n) ≤ B.NR
  /-- Ranks of cosets. -/
  CD_le : n + 1 ≤ B.CD
  /-- Generators of cosets. -/
  CG_le : A * A + 2 * (n * n) ≤ B.CG
  /-- Heights. -/
  H_le : asmLvlHt c n h₀ dmax ≤ B.H

/-! ### The invariant -/

/-- **The invariant of an executed node at depth `j`** of the recursion from a root with points
`X₀`, `X'₀` and label dimension `w₀`, with the depth height bounds `L` and the uniform bounds `B`. -/
structure AsmInv (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (X₀ : List (Vec n)) (X'₀ : List (Vec n')) (w₀ : ℕ) (L : ℕ → ℕ) (B : AsmBd) (j : ℕ)
    (T : AsmTab n n') : Prop where
  /-- The label dimension decreases strictly with the depth. -/
  w_add : T.w + j ≤ w₀
  /-- The label dimension decreases by a factor `2/3` per level (Lemma 16's balance). -/
  w_geom : 3 ^ j * T.w ≤ 2 ^ j * w₀
  /-- Below the root, the label dimension is positive. -/
  w_pos : j ≠ 0 → 1 ≤ T.w
  /-- Valid label data. -/
  labelsOK : T.toInst.LabelsOK G
  /-- Nonempty pairwise disjoint pieces. -/
  piecesOK : T.toInst.PiecesOK
  /-- The node realizes a Layer-2 instance. -/
  realizes : ∃ J : IndexedPoints (EuclideanSpace ℝ (Fin (n + n'))),
    T.toInst.Matches (srcVec G n') (tgtVec n G') G G' J
  /-- The source points are points of the root. -/
  mem_pts : ∀ x ∈ T.pts, x ∈ X₀
  /-- The target points are points of the root. -/
  mem_pts' : ∀ x ∈ T.pts', x ∈ X'₀
  /-- At most as many source points (with multiplicity) as the root. -/
  mass : T.pts.length ≤ X₀.length
  /-- At most as many target points (with multiplicity) as the root. -/
  mass' : T.pts'.length ≤ X'₀.length
  /-- The label basis at depth `j`. -/
  basis_ht : ∀ i k, ht (T.basis i k) ≤ L j
  /-- The source labels at depth `j`. -/
  Y_ht : ∀ y ∈ T.Y, ∀ k, ht (y k) ≤ L j
  /-- The target labels at depth `j`. -/
  Z_ht : ∀ z ∈ T.Z, ∀ k, ht (z k) ≤ L j
  /-- All data within the uniform bounds. -/
  bounded : AsmTabB B T
  /-- One pending translation per level of consecutive first calls. -/
  keysY_len : T.keysY.length ≤ j
  /-- One label map and one translation per level. -/
  keysZ_len : T.keysZ.length ≤ 2 * j

/-! ### The depth -/

/-- **The depth of a split node is logarithmic**: from `2 · 3^j ≤ 2^j n` (a node of label dimension
`≥ 2` at depth `j` with `3^j w ≤ 2^j w₀ ≤ 2^j n`), `j + 1 ≤ ⌊log₂ n²⌋`. -/
theorem succ_le_asmDepth {j : ℕ} (h : 2 * 3 ^ j ≤ 2 ^ j * n) : j + 1 ≤ asmDepth n := by
  have h₁ : (2 * 3 ^ j) ^ 2 ≤ (2 ^ j * n) ^ 2 := Nat.pow_le_pow_left h 2
  have e₁ : (2 * 3 ^ j) ^ 2 = 4 * 9 ^ j := by
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  have e₂ : (2 ^ j * n) ^ 2 = 4 ^ j * (n * n) := by
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
    ring
  have h₂ : 8 ^ j ≤ 9 ^ j := Nat.pow_le_pow_left (by norm_num) j
  have e₃ : 8 ^ j = 2 ^ j * 4 ^ j := by
    rw [← mul_pow]
    norm_num
  have h₃ : 4 * 2 ^ j * 4 ^ j ≤ (n * n) * 4 ^ j := by
    rw [e₁, e₂] at h₁
    nlinarith
  have h₄ : 4 * 2 ^ j ≤ n * n := Nat.le_of_mul_le_mul_right h₃ (by positivity)
  have h₅ : 2 ^ (j + 2) ≤ n * n := by
    rw [pow_add]
    omega
  have := Nat.le_log_of_pow_le (by norm_num) h₅
  unfold asmDepth
  omega

/-! ### The answers -/

section Answers

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- An integral basis has at most `n` vectors. -/
theorem length_spanBasis_le_dim (H : HermiteOracle) (L : List (Vec n)) :
    (spanBasis H L).length ≤ n := by
  have h := (linearIndependent_spanBasis H L).fintype_card_le_finrank
  rwa [Fintype.card_fin, Module.finrank_fin_fun] at h

/-- **The answers of the recursion at a node** that realizes a Layer-2 instance, with valid labels,
points among `X₀`, `X'₀` (at most `A` each, of height at most `H`), at most `|X₀|` source points and
fuel at least its label dimension: `none`, or a coset of rank at most `n` with at most `2 n²`
generators and height at most `asmAnsHt n n' A H`. -/
theorem ansB_assemblyTabF (hG : G.PosDef) (hG' : G'.PosDef) {X₀ : List (Vec n)}
    {X'₀ : List (Vec n')} {A H : ℕ} (hX₀ : X₀.length ≤ A) (hX'₀ : X'₀.length ≤ A)
    (hXH : ∀ x ∈ X₀, ∀ k, ht (x k) ≤ H) (hX'H : ∀ x ∈ X'₀, ∀ k, ht (x k) ≤ H)
    (hGH : ∀ i j, ht (G i j) ≤ H) (hG'H : ∀ i j, ht (G' i j) ≤ H) {T : AsmTab n n'}
    {J : IndexedPoints (EuclideanSpace ℝ (Fin (n + n')))}
    (hM : T.toInst.Matches (srcVec G n') (tgtVec n G') G G' J) (hL : T.toInst.LabelsOK G)
    (hmem : ∀ x ∈ T.pts, x ∈ X₀) (hmem' : ∀ x ∈ T.pts', x ∈ X'₀)
    (hmass : T.pts.length ≤ X₀.length) {k : ℕ} (hk : T.w ≤ k) {D : CosetF n n'}
    (hD : assemblyTabF BS PF MO (WordRAM.LatticeCoW.hermiteOf O) k G G' T = some D) :
    D.d ≤ n ∧ D.gens.length ≤ 2 * (n * n) ∧ htCoset D ≤ asmAnsHt n n' A H := by
  classical
  have hQ := isRationalForm_pairForm hG hG'
  have hb := inner_srcVec (n' := n') hG
  have hb' := inner_tgtVec (n := n) hG'
  have hbQ : ∀ i, srcVec G n' i ∈ pairForm G G' := fun i => srcVec_mem_pairForm i
  have hbli := linearIndependent_srcVec (n' := n') hG
  have hbli' := linearIndependent_tgtVec (n := n) hG'
  set HO := WordRAM.LatticeCoW.hermiteOf O with hHO
  obtain ⟨hDv, Tr, hTr, -, hTP⟩ :=
    (assemblyTabF_correct BS PF MO HO hQ hb hbQ hb' hbli hbli' hk hM hL).2.2 D hD
  have hD' : assemblyF BS PF MO HO k G G' T.toInst = some D := by
    rw [← assemblyTabF_eq]
    exact hD
  set Hs := asmSpanHt n A H with hHs
  have hHHs : H ≤ Hs := by
    have h₁ : 1 ≤ (A * n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [hHs]
    unfold asmSpanHt
    nlinarith
  have hGs : ∀ i j, ht (G i j) ≤ Hs := fun i j => (hGH i j).trans hHHs
  rcases Step4Bounds.assemblyF_eq_some_src hD' with rfl | ⟨C₀, Ds, rfl, hsrc₀⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, htCoset_le_iff.2 ⟨fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun g hg => absurd hg List.not_mem_nil⟩⟩
  · have hd : C₀.d = (spanBasis HO T.toInst.pts).length := by
      rw [← hsrc₀, List.length_ofFn]
    have hdn : C₀.d ≤ n := hd ▸ length_spanBasis_le_dim HO _
    have hmemS : ∀ i, C₀.src i ∈ spanBasis HO T.toInst.pts := fun i => by
      rw [← hsrc₀]
      exact List.mem_ofFn.2 ⟨i, rfl⟩
    have hm : T.pts.length * n ≤ A * n + 1 := by
      have := Nat.mul_le_mul_right n (hmass.trans hX₀)
      omega
    have hptsH : ∀ x ∈ T.pts, ∀ k, ht (x k) ≤ H := fun x hx k => hXH x (hmem x hx) k
    have hsrcH : ∀ i k, ht (C₀.src i k) ≤ Hs := fun i k =>
      ht_spanBasis_le_poly (SquareHNFOracle.toHNFOracle O) hm hptsH (hmemS i) k
    have hPD : (C₀.gram G).PosDef := CosetF.posDef_gram hb hbli hDv.linearIndependent
    have hgens := answerHt_length_gens_mergeWith_le MO hDv hPD
    have hlog := answerHt_log_three_pow_le (C₀.d * C₀.d)
    have hdd : C₀.d * C₀.d ≤ n * n := Nat.mul_le_mul hdn hdn
    have himg : ∀ g ∈ (C₀.mergeWith MO Ds).group, ∀ i,
        (C₀.mergeWith MO Ds).image g i ∈ span ℤ {x | x ∈ X'₀} := by
      intro g hg i
      refine answerHt_mem_span_int_of_realize_mem hbli' (answerHt_realize_image_mem hb hb' hDv hTr
        (fun u hu k => ?_) hg i)
      have hu' := hTP hu
      have h1 : realize (srcVec G n') ((C₀.mergeWith MO Ds).src k) ∈
          AddSubgroup.closure (J.X : Set (EuclideanSpace ℝ (Fin (n + n')))) := by
        have := realize_mem_latticeOf (srcVec G n') (hmemS k)
        rw [latticeOf_spanBasis, latticeOf] at this
        rw [hM.X_eq, coe_toFinset_map_realize]
        exact this
      have h2 := answerHt_apply_mem_closure u hu' h1
      show _ ∈ AddSubgroup.closure (realize (tgtVec n G') '' {x | x ∈ X'₀})
      refine AddSubgroup.closure_mono (fun y hy => ?_) h2
      have hy' : y ∈ ((T.toInst.pts'.map (realize (tgtVec n G'))).toFinset :
          Set (EuclideanSpace ℝ (Fin (n + n')))) := by
        rw [← hM.X'_eq]
        exact hy
      rw [coe_toFinset_map_realize] at hy'
      obtain ⟨x, hx, rfl⟩ := hy'
      exact ⟨x, hmem' x hx, rfl⟩
    refine ⟨hdn, by omega, htCoset_le_iff.2 ⟨fun i k => ?_, fun i a => ?_, fun g hg i j => ?_⟩⟩
    · refine (hsrcH i k).trans ?_
      unfold asmAnsHt
      rw [← hHs]
      omega
    · have h1 := answerHt_ht_rep_le hb' hbli' hDv himg hX'H hG'H hGs hsrcH i a
      have h3 : X'₀.length * n' * H ≤ A * n' * H :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hX'₀)
      unfold asmAnsHt
      rw [← hHs]
      omega
    · have := answerHt_ht_gen_le hb hbli hDv hGs hsrcH hdn (Subgroup.subset_closure hg) i j
      unfold asmAnsHt
      rw [← hHs]
      omega

end Answers

end SingleExponentialLIP.AsmBounds
