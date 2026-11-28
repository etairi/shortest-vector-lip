import SingleExponentialLIP.Cost.AsmBounds

/-!
# Lemma 18 at Level F: the children of a node keep the invariant of the recursion

The bounds of `Cost/AsmBounds.lean` on the transitions of the assembly of indexed point sets
(Lemma 18 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest
Vectors*, §5.2) need, at every executed node, the sizes and heights of its data, and the answers of
its recursive calls (the first-call answers stored in the tables, the second-call answers merged).
The answers are bounded through the correctness of the recursion (`assemblyF_correct`: an answer is
a valid coset whose maps send the points onto the points), which needs the Layer-2 matching
`AsmInst.Matches` at the node. This module propagates the structural facts from a node to its
children (the relabeled node, the first calls and the second call), at the level of `AsmInst`:

* **`matches_asmSecond`**: the second call of a node with valid labels that realizes a Layer-2
  instance realizes one too, given the specification (30) for the recursive answers of smaller label
  dimension (the construction of the proof of `asmSecond_spec`, whose matching is not exported);
  `matches_firstCall` (relabeling, then `AsmInst.Matches.firstCall`).
* Points: `mem_pts_relabel`, `length_pts'_relabel`, `mem_pts_firstCall`, `length_pts_firstCall_le`,
  `mem_pts_asmSecond`, `length_pts_asmSecond`: the points of the children are points of the node,
  and their numbers (as lists, with multiplicity) do not increase; the partition identity
  `sum_map_filter_dedup` (summing over the fibers of a map).

No new statement of the paper is proved; these are the facts behind Lemma 18's induction, in the
form needed for the cost analysis.
-/

namespace SingleExponentialLIP.AsmBounds

open scoped RealInnerProductSpace
open Algorithm Submodule

variable {n n' : ℕ}

/-! ### Sums over the fibers of a map -/

section Fibers

variable {α β : Type*} [DecidableEq β]

/-- A sum over a nodup list of indicator values of one key: the value once. -/
theorem sum_map_ite_eq_of_nodup (c : ℕ) {b₀ : β} :
    ∀ {K : List β}, K.Nodup → b₀ ∈ K → (K.map fun a => if b₀ = a then c else 0).sum = c
  | [], _, h => absurd h List.not_mem_nil
  | a :: K, hK, h => by
    rw [List.map_cons, List.sum_cons]
    obtain ⟨haK, hK'⟩ := List.nodup_cons.1 hK
    by_cases hb : b₀ = a
    · subst hb
      rw [ite_eq_left rfl]
      have : (K.map fun a => if b₀ = a then c else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hx
        have hne : b₀ ≠ a' := fun h => haK (h ▸ ha')
        rw [ite_eq_right hne]
      omega
    · rw [ite_eq_right hb, Nat.zero_add]
      exact sum_map_ite_eq_of_nodup c hK' ((List.mem_cons.1 h).resolve_left hb)

/-- **Summing over the fibers of a map**: for a nodup list `K` of keys containing every value
`π y`, `Σ_{a ∈ K} Σ_{y ∈ L, π y = a} g y = Σ_{y ∈ L} g y`. -/
theorem sum_map_filter_of_nodup (π : α → β) (g : α → ℕ) :
    ∀ (L : List α) {K : List β}, K.Nodup → (∀ y ∈ L, π y ∈ K) →
      (K.map fun a => ((L.filter fun y => π y = a).map g).sum).sum = (L.map g).sum
  | [], K, _, _ => by
    simp
  | y :: L, K, hK, hL => by
    have ih := sum_map_filter_of_nodup π g L hK fun y' hy' => hL y' (List.mem_cons_of_mem _ hy')
    have e : ∀ a, ((((y :: L).filter fun y => π y = a)).map g).sum =
        (if π y = a then g y else 0) + ((L.filter fun y => π y = a).map g).sum := by
      intro a
      by_cases h : π y = a
      · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons,
          ite_eq_left h]
      · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_right h, Nat.zero_add]
    simp only [e, List.sum_map_add]
    rw [ih, sum_map_ite_eq_of_nodup (g y) hK (hL y List.mem_cons_self), List.map_cons,
      List.sum_cons]

/-- **Summing over the fibers of a map**, with the keys `(L.map π).dedup`. -/
theorem sum_map_filter_dedup (π : α → β) (g : α → ℕ) (L : List α) :
    ((L.map π).dedup.map fun a => ((L.filter fun y => π y = a).map g).sum).sum =
      (L.map g).sum :=
  sum_map_filter_of_nodup π g L (List.nodup_dedup _) fun _ hy =>
    List.mem_dedup.2 (List.mem_map_of_mem hy)

end Fibers

/-! ### The points of the children -/

section Points

variable {m : ℕ} {π₁ π₂ : Vec n → Vec n} {Ys : List (Vec n)} {PF : Vec n → List (Vec m)}

/-- The length of a flattened list is the sum of the lengths. -/
theorem length_flatMap_eq_sum {α γ : Type*} (L : List α) (g : α → List γ) :
    (L.flatMap g).length = (L.map fun y => (g y).length).sum := by
  induction L with
  | nil => simp
  | cons y L ih => simp [List.flatMap_cons, ih]

/-- **The points of a slice, with multiplicity**: `X_a` has at most as many entries as `X`. -/
theorem length_asmSlicePts_le (hsum : ∀ y ∈ Ys, π₁ y + π₂ y = y) (a : Vec n) :
    (asmSlicePts π₁ π₂ Ys PF a).length ≤ (Ys.flatMap PF).length := by
  unfold asmSlicePts asmSlice
  rw [List.flatMap_map, length_flatMap_eq_sum, length_flatMap_eq_sum]
  have e : ((Ys.filter fun y => π₁ y = a).map fun y => (PF (a + π₂ y)).length) =
      ((Ys.filter fun y => π₁ y = a).map fun y => (PF y).length) := by
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨hyY, hya⟩ := List.mem_filter.1 hy
    have h1 : π₁ y = a := of_decide_eq_true hya
    rw [← h1, hsum y hyY]
  rw [e]
  exact (List.filter_sublist.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- **The points of the second call, with multiplicity**: the slices of the new labels partition
the points (`sum_map_filter_dedup`). -/
theorem length_flatMap_asmSlicePts (hsum : ∀ y ∈ Ys, π₁ y + π₂ y = y) :
    ((Ys.map π₁).dedup.flatMap (asmSlicePts π₁ π₂ Ys PF)).length = (Ys.flatMap PF).length := by
  rw [length_flatMap_eq_sum, length_flatMap_eq_sum]
  have e : ∀ a, (asmSlicePts π₁ π₂ Ys PF a).length =
      ((Ys.filter fun y => π₁ y = a).map fun y => (PF y).length).sum := by
    intro a
    unfold asmSlicePts asmSlice
    rw [List.flatMap_map, length_flatMap_eq_sum]
    congr 1
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨hyY, hya⟩ := List.mem_filter.1 hy
    have h1 : π₁ y = a := of_decide_eq_true hya
    rw [← h1, hsum y hyY]
  simp only [e]
  exact sum_map_filter_dedup π₁ (fun y => (PF y).length) Ys

/-- The points of a slice are points. -/
theorem mem_of_mem_asmSlicePts (hsum : ∀ y ∈ Ys, π₁ y + π₂ y = y) {a : Vec n} {x : Vec m}
    (hx : x ∈ asmSlicePts π₁ π₂ Ys PF a) : x ∈ Ys.flatMap PF := by
  obtain ⟨y, hy, -, hxy⟩ := (asm_mem_slicePts hsum).1 hx
  exact List.mem_flatMap.2 ⟨y, hy, hxy⟩

end Points

/-! ### The children of a node, realized -/

section Children

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [Module ℚ E] [IsScalarTower ℚ ℝ E] {Qr : Submodule ℚ E}
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ} {I : AsmInst n n'} {J : IndexedPoints E}

omit [DecidableEq E] in
/-- `π₁ y + π₂ y = y` for the source labels of a relabeled node with valid labels. -/
theorem split_sum_relabel_Y (Bs : BalancedSplit) (H : HermiteOracle) (hQ : IsRationalForm Qr)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Qr) (hbli : LinearIndependent ℝ b)
    (hL : I.LabelsOK G) (t : GL (Fin I.w) ℤ) :
    ∀ y ∈ (I.relabel t).Y, projF G (I.splitB₁ Bs H G) y + projF G (I.splitB₂ Bs H G) y = y :=
  fun y hy => I.split_sum Bs H hQ hb hbQ hbli (hL.memY y hy)

omit [DecidableEq E] in
/-- `π₁ z + π₂ z = z` for the target labels of a relabeled node. -/
theorem split_sum_relabel_Z (Bs : BalancedSplit) (H : HermiteOracle) (hQ : IsRationalForm Qr)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Qr) (hbli : LinearIndependent ℝ b)
    (t : GL (Fin I.w) ℤ) :
    ∀ z ∈ (I.relabel t).Z, projF G (I.splitB₁ Bs H G) z + projF G (I.splitB₂ Bs H G) z = z := by
  intro z hz
  obtain ⟨z₀, -, rfl⟩ := List.mem_map.1 hz
  exact I.split_sum Bs H hQ hb hbQ hbli (I.act_mem_span _ _)

omit [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The relabeled node realizes the relabeled Layer-2 instance. -/
theorem exists_matches_relabel (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hM : I.Matches b b' G G' J) (hL : I.LabelsOK G)
    {t : GL (Fin I.w) ℤ} (ht : t ∈ I.labelCoset.group) :
    ∃ J' : IndexedPoints E, (I.relabel t).Matches b b' G G' J' := by
  have htiso : IsQIsometry (I.labelCoset.gram G) t := CosetF.isQIsometry_of_mem_group hL.valid ht
  have hZL : ∀ z ∈ J.Z, z ∈ I.labelCoset.srcSpan b := by
    intro z hz
    rw [hM.Z_eq, List.mem_toFinset, List.mem_map] at hz
    obtain ⟨zF, hzF, rfl⟩ := hz
    exact I.realize_mem_labelSpan (hL.memZ zF hzF)
  exact ⟨_, hM.relabel hb hbli hL htiso hZL⟩

/-- **The first calls of a relabeled node realize Layer-2 instances.** -/
theorem exists_matches_firstCall (Bs : BalancedSplit) (H : HermiteOracle)
    (hQ : IsRationalForm Qr) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Qr)
    (hbli : LinearIndependent ℝ b) (hM : I.Matches b b' G G' J) (hL : I.LabelsOK G)
    {t : GL (Fin I.w) ℤ} (ht : t ∈ I.labelCoset.group) (a a' : Vec n) :
    ∃ J₁ : IndexedPoints E, ((I.relabel t).firstCall (I.splitB₂ Bs H G)
      (I.restrictGens (I.splitB₂ Bs H G) (I.splitOut Bs G).1) (projF G (I.splitB₁ Bs H G))
      (projF G (I.splitB₂ Bs H G)) a a').Matches b b' G G' J₁ := by
  obtain ⟨Jt, hMt⟩ := exists_matches_relabel hb hbli hM hL ht
  have hπ₁ : ∀ x, realize b (projF G (I.splitB₁ Bs H G) x) =
      (I.E₁r b Bs H G).starProjection (realize b x) := fun x => realize_projF hQ hb hbQ _ x
  have hπ₂ : ∀ x, realize b (projF G (I.splitB₂ Bs H G) x) =
      (I.E₂r b Bs H G).starProjection (realize b x) := fun x => realize_projF hQ hb hbQ _ x
  exact ⟨_, hMt.firstCall hbli hπ₁ hπ₂ (split_sum_relabel_Y Bs H hQ hb hbQ hbli hL t)
    (split_sum_relabel_Z Bs H hQ hb hbQ hbli t) _ _ a a'⟩

/-- **The second call of a node realizes a Layer-2 instance**, given the specification (30) for the
recursive answers of smaller label dimension (`hrec`, as in `asmSecond_spec`): the first-call
answers are pair cosets realizing subsets of the point transporters of the slices. -/
theorem exists_matches_asmSecond (Bs : BalancedSplit) (H : HermiteOracle)
    (hQ : IsRationalForm Qr) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Qr)
    (hbli : LinearIndependent ℝ b) (hM : I.Matches b b' G G' J) (hL : I.LabelsOK G)
    (hw : 2 ≤ I.w) (rec : AsmInst n n' → Option (CosetF n n'))
    (hrec : ∀ (I' : AsmInst n n') (J' : IndexedPoints E), I'.w < I.w →
      I'.Matches b b' G G' J' → I'.LabelsOK G →
        AsmSpec b b' G G' J' (I'.labelCoset.realizedGroup b) (rec I'))
    {t : GL (Fin I.w) ℤ} (ht : t ∈ I.labelCoset.group) :
    ∃ J₂ : IndexedPoints E, (asmSecond Bs H G rec I t).Matches b b' G G' J₂ := by
  obtain ⟨-, -, -, -, hSli, -, hw3, -⟩ := I.splitOut_spec Bs hb hbli hL hw
  have hE : I.E₁r b Bs H G ⟂ I.E₂r b Bs H G := I.E₁r_isOrtho Bs H hQ hb hbQ hbli
  have hsup : I.E₁r b Bs H G ⊔ I.E₂r b Bs H G = I.labelCoset.srcSpan b :=
    I.E₁r_sup_E₂r Bs H hQ hb hbQ hbli
  obtain ⟨-, hlen₂⟩ := I.lengths_split Bs H hQ hb hbQ hbli hL.li hSli
  have hw₂ : (I.splitB₂ Bs H G).length < I.w := by omega
  have hπ₁ : ∀ x, realize b (projF G (I.splitB₁ Bs H G) x) =
      (I.E₁r b Bs H G).starProjection (realize b x) := fun x => realize_projF hQ hb hbQ _ x
  have hπ₂ : ∀ x, realize b (projF G (I.splitB₂ Bs H G) x) =
      (I.E₂r b Bs H G).starProjection (realize b x) := fun x => realize_projF hQ hb hbQ _ x
  have htiso : IsQIsometry (I.labelCoset.gram G) t := CosetF.isQIsometry_of_mem_group hL.valid ht
  have hYL : ∀ y ∈ J.Y, y ∈ I.labelCoset.srcSpan b := by
    intro y hy
    rw [hM.Y_eq, List.mem_toFinset, List.mem_map] at hy
    obtain ⟨yF, hyF, rfl⟩ := hy
    exact I.realize_mem_labelSpan (hL.memY yF hyF)
  have hZL : ∀ z ∈ J.Z, z ∈ I.labelCoset.srcSpan b := by
    intro z hz
    rw [hM.Z_eq, List.mem_toFinset, List.mem_map] at hz
    obtain ⟨zF, hzF, rfl⟩ := hz
    exact I.realize_mem_labelSpan (hL.memZ zF hzF)
  have hMt := hM.relabel hb hbli hL htiso hZL
  have hsumY := split_sum_relabel_Y Bs H hQ hb hbQ hbli hL t
  have hsumZ := split_sum_relabel_Z (I := I) Bs H hQ hb hbQ hbli t
  have hYt : ∀ y ∈ (J.relabel (CosetF.srcIso hb I.labelCoset t) hZL).Y,
      y ∈ I.E₁r b Bs H G ⊔ I.E₂r b Bs H G := fun y hy => hsup.symm ▸ hYL y hy
  have hZt : ∀ z ∈ (J.relabel (CosetF.srcIso hb I.labelCoset t) hZL).Z,
      z ∈ I.E₁r b Bs H G ⊔ I.E₂r b Bs H G := by
    intro z hz
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hz
    rw [hsup]
    exact SubIso.symm_map_mem _ (hZL z₀ hz₀)
  have hfirst : ∀ a a', AsmSpec b b' G G'
      ((J.relabel (CosetF.srcIso hb I.labelCoset t) hZL).firstCall (I.E₁r b Bs H G)
        (I.E₂r b Bs H G) (realize b a) (realize b a'))
      (((I.relabel t).firstCall (I.splitB₂ Bs H G)
        (I.restrictGens (I.splitB₂ Bs H G) (I.splitOut Bs G).1) (projF G (I.splitB₁ Bs H G))
        (projF G (I.splitB₂ Bs H G)) a a').labelCoset.realizedGroup b)
      (rec ((I.relabel t).firstCall (I.splitB₂ Bs H G)
        (I.restrictGens (I.splitB₂ Bs H G) (I.splitOut Bs G).1) (projF G (I.splitB₁ Bs H G))
        (projF G (I.splitB₂ Bs H G)) a a')) := by
    intro a a'
    exact hrec _ _ hw₂ (hMt.firstCall hbli hπ₁ hπ₂ hsumY hsumZ _ _ a a')
      (I.labelsOK_firstCall Bs H hb hbli hL hw t a a')
  let invF := Function.invFun (realize b)
  have hinv : ∀ x, invF (realize b x) = x := Function.leftInverse_invFun (realize_injective hbli)
  let Jt := J.relabel (CosetF.srcIso hb I.labelCoset t) hZL
  let firstF : Vec n → Vec n → Option (CosetF n n') := fun a a' =>
    asmFirst rec ((I.relabel t).firstCall (I.splitB₂ Bs H G)
      (I.restrictGens (I.splitB₂ Bs H G) (I.splitOut Bs G).1) (projF G (I.splitB₁ Bs H G))
      (projF G (I.splitB₂ Bs H G)) a a')
  let Dr : (a a' : E) → Set (SubIso
      (span ℝ (slicePoints (I.E₁r b Bs H G) (I.E₂r b Bs H G) Jt.Y Jt.P a : Set E))
      (span ℝ (slicePoints (I.E₁r b Bs H G) (I.E₂r b Bs H G) Jt.Z Jt.P' a' : Set E))) :=
    fun a a' => {v | v ∈ pointTransporter
        (slicePoints (I.E₁r b Bs H G) (I.E₂r b Bs H G) Jt.Y Jt.P a)
        (slicePoints (I.E₁r b Bs H G) (I.E₂r b Bs H G) Jt.Z Jt.P' a') ∧
      ∃ Dc, firstF (invF a) (invF a') = some Dc ∧ v ∈ Dc.realizedIn b b'
        (span ℝ (slicePoints (I.E₁r b Bs H G) (I.E₂r b Bs H G) Jt.Y Jt.P a : Set E))
        (span ℝ (slicePoints (I.E₁r b Bs H G) (I.E₂r b Bs H G) Jt.Z Jt.P' a' : Set E))}
  have hDr : ∀ a a', Dr a a' ⊆ pointTransporter
      (slicePoints (I.E₁r b Bs H G) (I.E₂r b Bs H G) Jt.Y Jt.P a)
      (slicePoints (I.E₁r b Bs H G) (I.E₂r b Bs H G) Jt.Z Jt.P' a') := fun a a' v hv => hv.1
  have hD : ∀ a ∈ ((I.relabel t).Y.map (projF G (I.splitB₁ Bs H G))).dedup,
      ∀ a' ∈ ((I.relabel t).Z.map (projF G (I.splitB₁ Bs H G))).dedup,
        OptRealizes b b' G G' (asmLookup (asmTable rec (I.relabel t) (I.splitB₂ Bs H G)
          (I.restrictGens (I.splitB₂ Bs H G) (I.splitOut Bs G).1) (projF G (I.splitB₁ Bs H G))
          (projF G (I.splitB₂ Bs H G))) a a')
        (span ℝ (slicePoints (I.E₁r b Bs H G) (I.E₂r b Bs H G) Jt.Y Jt.P (realize b a) : Set E))
        (span ℝ (slicePoints (I.E₁r b Bs H G) (I.E₂r b Bs H G) Jt.Z Jt.P' (realize b a') :
          Set E))
        (Dr (realize b a) (realize b a')) := by
    intro a ha a' ha'
    rw [asmLookup_asmTable rec _ _ _ _ _ ha ha']
    change OptRealizes b b' G G' (firstF a a') _ _ _
    rcases hfa : firstF a a' with _ | Dc
    · show Dr (realize b a) (realize b a') = ∅
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, Dc, hDc, -⟩
      rw [hinv, hinv, hfa] at hDc
      cases hDc
    · have hrecs : rec ((I.relabel t).firstCall (I.splitB₂ Bs H G)
          (I.restrictGens (I.splitB₂ Bs H G) (I.splitOut Bs G).1) (projF G (I.splitB₁ Bs H G))
          (projF G (I.splitB₂ Bs H G)) a a') = some Dc := by
        change asmFirst rec _ = some Dc at hfa
        unfold asmFirst at hfa
        split_ifs at hfa
        exact hfa
      obtain ⟨⟨hDv, hDs, hDr', hDc⟩, -⟩ := (hfirst a a').2 Dc hrecs
      refine ⟨hDv, hDs.symm, hDr'.symm, fun v => ⟨?_, ?_⟩⟩
      · rintro ⟨-, Dc', hDc', hv⟩
        rw [hinv, hinv, hfa] at hDc'
        cases hDc'
        exact hv
      · intro hv
        exact ⟨hDc v hv, Dc, by rw [hinv, hinv, hfa], hv⟩
  exact ⟨_, hMt.secondCall hbli hπ₁ hπ₂ hsumY hsumZ _ _ hE hYt hZt _ Dr hDr hD⟩

end Children

/-! ### The points of the children, first-order -/

section TabPoints

variable {G : Matrix (Fin n) (Fin n) ℚ}

/-- The source pieces of the relabeled node (a pure unfolding). -/
theorem getP_relabel (T : AsmTab n n') (t : GL (Fin T.w) ℤ) (y : Vec n) :
    (T.relabel t).getP y = asmPieceGet T.P (asmKeys T.keysY y) :=
  rfl

/-- The target pieces of the relabeled node: `P'^t_z = P'_{t z}` (a pure unfolding). -/
theorem getP'_relabel (T : AsmTab n n') (t : GL (Fin T.w) ℤ) (z : Vec n) :
    (T.relabel t).getP' z = T.getP' (T.act t z) :=
  rfl

/-- The relabeled node has the source points of the node. -/
theorem pts_relabel (T : AsmTab n n') (t : GL (Fin T.w) ℤ) : (T.relabel t).pts = T.pts := by
  unfold AsmTab.pts
  exact List.flatMap_congr fun y _ => by rw [getP_relabel]; rfl

/-- **The target points of the relabeled node** are those of the node (with multiplicity), for
target labels in the label span and an invertible label map (`act t (act t⁻¹ z) = z`). -/
theorem pts'_relabel_eq (T : AsmTab n n') (t : GL (Fin T.w) ℤ)
    (hinv : ∀ z ∈ T.Z, T.act t (T.act t⁻¹ z) = z) : (T.relabel t).pts' = T.pts' := by
  unfold AsmTab.pts'
  rw [show (T.relabel t).Z = T.Z.map (T.act t⁻¹) from rfl, List.flatMap_map]
  exact List.flatMap_congr fun z hz => by rw [getP'_relabel, hinv z hz]

/-- The points of a first call are the slice points of the relabeled node. -/
theorem pts_firstCall (T : AsmTab n n') (B₂ : List (Vec n)) (gens₂ : List (GL (Fin B₂.length) ℤ))
    (π₁ π₂ : Vec n → Vec n) (a a' : Vec n) :
    (T.firstCall B₂ gens₂ π₁ π₂ a a').pts = asmSlicePts π₁ π₂ T.Y T.getP a :=
  rfl

/-- The target points of a first call are the slice points of the relabeled node. -/
theorem pts'_firstCall (T : AsmTab n n') (B₂ : List (Vec n))
    (gens₂ : List (GL (Fin B₂.length) ℤ)) (π₁ π₂ : Vec n → Vec n) (a a' : Vec n) :
    (T.firstCall B₂ gens₂ π₁ π₂ a a').pts' = asmSlicePts π₁ π₂ T.Z T.getP' a' :=
  rfl

/-- The points of a second call: the tabulated slices. -/
theorem pts_secondCall (T : AsmTab n n') (B₁ : List (Vec n))
    (gens₁ : List (GL (Fin B₁.length) ℤ)) (π₁ π₂ : Vec n → Vec n)
    (tbl : List ((Vec n × Vec n) × Option (CosetF n n'))) :
    (T.secondCall B₁ gens₁ π₁ π₂ tbl).pts =
      (T.Y.map π₁).dedup.flatMap (asmSlicePts π₁ π₂ T.Y T.getP) := by
  show (T.Y.map π₁).dedup.flatMap (T.secondCall B₁ gens₁ π₁ π₂ tbl).getP = _
  refine List.flatMap_congr fun a ha => ?_
  exact asmPieceGet_map _ _ (fun _ ha' => asmSlicePts_eq_nil ha') a

/-- The target points of a second call: the tabulated slices. -/
theorem pts'_secondCall (T : AsmTab n n') (B₁ : List (Vec n))
    (gens₁ : List (GL (Fin B₁.length) ℤ)) (π₁ π₂ : Vec n → Vec n)
    (tbl : List ((Vec n × Vec n) × Option (CosetF n n'))) :
    (T.secondCall B₁ gens₁ π₁ π₂ tbl).pts' =
      (T.Z.map π₁).dedup.flatMap (asmSlicePts π₁ π₂ T.Z T.getP') := by
  show (T.Z.map π₁).dedup.flatMap (T.secondCall B₁ gens₁ π₁ π₂ tbl).getP' = _
  refine List.flatMap_congr fun a ha => ?_
  exact asmPieceGet_map _ _ (fun _ ha' => asmSlicePts_eq_nil ha') a

end TabPoints

end SingleExponentialLIP.AsmBounds
