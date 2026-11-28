import SingleExponentialLIP.Cost.Step5Bounds4

/-!
# Correct pieces of a gluing and one gluing step at Level F (Lemma 5, Lemma 8's (20))

`Cost/Step5Bounds.lean` bounds the word-RAM gluing of Lemma 5 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors* (`GlueW.GlueFoldW`) under the Level-F
hypothesis `GlueHts`: uniform bounds on the prefix gluings and the piece cosets (`CosetBd`), and on
the outputs of the point filter in every gluing step (generator counts, bit lengths of the
representative images, of the generators and of the descended generators before pruning). This
module derives `GlueHts` from the correctness of the pieces (Lemma 5, `glueF_spec`).

## Main definitions

* `PieceOK b b' G G' P P' c`: a valid coset whose reference basis spans `⟨P⟩`, whose images span
  `⟨P'⟩`, and whose realized maps carry `P` onto `P'` (the hypotheses of Lemma 5 on one piece).
* `prefixHt n n' a H`: the height bound of a gluing over at most `a` points of height `H`
  (Lemma 1's `gbHt` for the integral basis, Lemma 8's (20) for the generators, the representative
  images in `ℤ` of the target points); `glueBits n h a H`: the bit bound of a gluing step.

## Main results

* `pieceOK_of_pointTransporter` (from `ComputesTransporter`), `PieceOK.image_mem_span` (the maps
  send a reference basis in `ℤP` into `ℤP'`).
* **`glueF_pieceOK`** (Lemma 5): a gluing of correct pieces is a correct piece for the concatenated
  points, with at most `⌊log₂ 3^{d²}⌋` generators; `ofFn_src_glueF_succ`, `glueF_src_mem`: its
  reference basis is the integral basis `spanBasis` of the concatenated points.
* **`glueStep_facts`** (one gluing step, the descent of Lemma 5): for correct pieces `C₁`, `C₂`, an
  output `(r, gs)` of the point filter (`PointFilter.spec`) on the external product `C₁ ⊕ C₂` with
  the cross records is valid, `r` is the image of an element of the product group, and every
  descended generator (`GlueW.Glue2W.descGens`, before the pruning `matPrune`) is an integral
  isometry of the Gram matrix of `spanBasis (P₁ ++ P₂)` (`descGen_isQIsometry`). This re-derives,
  from the public lemmas of `Algorithm/GlueF.lean`, the descent argument of its private `GlueHyp`
  lemmas: the descended map agrees with the source automorphisms `h₁`, `h₂` on the two pieces, and
  it is an isometry since both `(a₁, a₂)` and `(a₁ h₁, a₂ h₂)` preserve the cross products.
* Entry bounds: `ht_entry_le_of_isQIsometry` (Lemma 8's (20) with Cramer's rule for an integral
  isometry of a positive definite form, without a realization), `ht_image_apply_le`,
  `ht_gram_extProd_le`, `ht_rep_extProd_le`, `ht_gramOf_le`.
* **`glueHts_of_pieceOK`**: `GlueHts … n m h mP βP` for the gluing of correct pieces with
  `CosetBd n m h`, at most `K` pieces of at most `a₁` points of height at most `H`, under
  `2 n² ≤ m`, `prefixHt n n' (K a₁) H ≤ h`, `H ≤ h`, `8 n² ≤ mP`, `glueBits n h (K a₁) H ≤ βP`
  (`prefix_bd_of_pieceOK`, `out_bd_of_pieceOK`). The rank bound is `d = n` throughout: every coset
  met is valid, so its reference basis is independent in `ℚⁿ`.
-/

namespace SingleExponentialLIP.WordRAM.Step5Heights

open scoped RealInnerProductSpace Matrix
open Algorithm Submodule SingleExponentialLIP.ShellStepBounds
  SingleExponentialLIP.WordRAM.Step5Bounds

variable {n n' : ℕ}

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : Fin n → E}
  {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **A correct piece of a gluing** (the hypotheses of Lemma 5 on one piece, `GlueF`): a valid
compact coset whose reference basis spans `⟨P⟩`, whose representative images span `⟨P'⟩`, and all
of whose realized maps `⟨P⟩ → ⟨P'⟩` carry the realized points of `P` onto those of `P'`. -/
structure PieceOK (b : Fin n → E) (b' : Fin n' → E) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (P : List (Vec n)) (P' : List (Vec n'))
    (c : CosetF n n') : Prop where
  /-- The coset is valid. -/
  valid : c.Valid G G'
  /-- The reference basis spans `⟨P⟩`. -/
  srcSpan_eq : span ℝ (realize b '' {x | x ∈ P}) = c.srcSpan b
  /-- The representative images span `⟨P'⟩`. -/
  repSpan_eq : span ℝ (realize b' '' {x | x ∈ P'}) = c.repSpan b'
  /-- The realized maps carry `P` onto `P'`. -/
  carries : ∀ t ∈ c.realizedIn b b' (span ℝ (realize b '' {x | x ∈ P}))
      (span ℝ (realize b' '' {x | x ∈ P'})),
    t.Carries (realize b '' {x | x ∈ P}) (realize b' '' {x | x ∈ P'})

/-- A correct piece realizes its realized maps on `⟨P⟩ → ⟨P'⟩`. -/
theorem PieceOK.realizes {P : List (Vec n)} {P' : List (Vec n')} {c : CosetF n n'}
    (h : PieceOK b b' G G' P P' c) :
    c.Realizes b b' (span ℝ (realize b '' {x | x ∈ P})) (span ℝ (realize b' '' {x | x ∈ P'}))
      (c.realizedIn b b' _ _) :=
  CosetF.realizes_iff.2 ⟨h.srcSpan_eq, h.repSpan_eq, rfl⟩

/-- **A coset computing the transporter of two point lists is a correct piece**
(`ComputesTransporter`'s nonempty case). -/
theorem pieceOK_of_pointTransporter [DecidableEq E] {P : List (Vec n)} {P' : List (Vec n')}
    {c : CosetF n n'} (hv : c.Valid G G')
    (hR : c.Realizes b b' (span ℝ (((P.map (realize b)).toFinset : Finset E) : Set E))
      (span ℝ (((P'.map (realize b')).toFinset : Finset E) : Set E))
      (pointTransporter (P.map (realize b)).toFinset (P'.map (realize b')).toFinset)) :
    PieceOK b b' G G' P P' c := by
  have e : ((P.map (realize b)).toFinset : Set E) = realize b '' {x | x ∈ P} :=
    coe_toFinset_map_realize b P
  have e' : ((P'.map (realize b')).toFinset : Set E) = realize b' '' {x | x ∈ P'} :=
    coe_toFinset_map_realize b' P'
  obtain ⟨hV, hV', hT⟩ := hR
  refine ⟨hv, by rw [← e]; exact hV, by rw [← e']; exact hV', fun t ht => ?_⟩
  have hW : span ℝ (realize b '' {x | x ∈ P}) =
      span ℝ (((P.map (realize b)).toFinset : Finset E) : Set E) := by rw [e]
  have hW' : span ℝ (realize b' '' {x | x ∈ P'}) =
      span ℝ (((P'.map (realize b')).toFinset : Finset E) : Set E) := by rw [e']
  have h1 : t.congr hW hW' ∈
      pointTransporter (P.map (realize b)).toFinset (P'.map (realize b')).toFinset :=
    (hT _).2 ht
  have h2 : (t.congr hW hW') '' ((P.map (realize b)).toFinset : Set E) =
      ((P'.map (realize b')).toFinset : Set E) := h1
  have h3 : (⇑t : E → E) '' ((P.map (realize b)).toFinset : Set E) =
      ((P'.map (realize b')).toFinset : Set E) := h2
  rw [e, e'] at h3
  exact h3

/-- The vectors of the integral basis of `ℤP` lie in the lattice of `P`. -/
theorem realize_mem_latticeOf_of_mem_spanBasis (H : HermiteOracle) {P : List (Vec n)} {x : Vec n}
    (hx : x ∈ spanBasis H P) : realize b x ∈ latticeOf b P := by
  have := realize_mem_latticeOf b hx
  rwa [latticeOf_spanBasis] at this

variable [FiniteDimensional ℝ E]

/-- **The realized maps of a correct piece carry `P` onto `P'`**, for every element of its
group. -/
theorem PieceOK.carries_of_mem_group (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) {P : List (Vec n)} {P' : List (Vec n')}
    {c : CosetF n n'} (h : PieceOK b b' G G' P P' c) {g : GL (Fin c.d) ℤ} (hg : g ∈ c.group) :
    ∃ u : SubIso (c.srcSpan b) (c.repSpan b'),
      (∀ i, u (realize b (c.src i)) = realize b' (c.image g i)) ∧
        u.Carries (realize b '' {x | x ∈ P}) (realize b' '' {x | x ∈ P'}) := by
  obtain ⟨u, hu⟩ := CosetF.exists_isoOf hb hb' h.valid (CosetF.isQIsometry_of_mem_group h.valid hg)
  refine ⟨u, hu, ?_⟩
  have := h.carries (u.congr h.srcSpan_eq.symm h.repSpan_eq.symm) ⟨g, hg, fun i => hu i⟩
  exact this

/-- **The images of a correct piece lie in `ℤP'`** when its reference basis lies in `ℤP` (for an
independent target realization). -/
theorem PieceOK.image_mem_span (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli' : LinearIndependent ℝ b')
    {P : List (Vec n)} {P' : List (Vec n')} {c : CosetF n n'} (h : PieceOK b b' G G' P P' c)
    (hsrc : ∀ i, realize b (c.src i) ∈ latticeOf b P) {g : GL (Fin c.d) ℤ} (hg : g ∈ c.group)
    (i : Fin c.d) : c.image g i ∈ span ℤ {x | x ∈ P'} := by
  obtain ⟨u, hu, hcar⟩ := h.carries_of_mem_group hb hb' hg
  refine answerHt_mem_span_int_of_realize_mem hbli' ?_
  rw [← hu i]
  exact answerHt_apply_mem_closure u hcar (hsrc i)

omit [FiniteDimensional ℝ E] in
/-- The points of a correct piece lie in the rational span of its reference basis. -/
theorem PieceOK.mem_span_src (hbli : LinearIndependent ℝ b) {P : List (Vec n)}
    {P' : List (Vec n')} {c : CosetF n n'} (h : PieceOK b b' G G' P P' c) :
    ∀ x ∈ P, x ∈ span ℚ (Set.range c.src) := fun x hx =>
  mem_span_rat_of_realize_mem hbli (by
    rw [show span ℝ (Set.range fun i => realize b (c.src i)) = c.srcSpan b from rfl,
      ← h.srcSpan_eq]
    exact subset_span ⟨x, hx, rfl⟩)

/-- The images of the points of a correct piece under an element of its group. -/
theorem PieceOK.image_applyF (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {P : List (Vec n)} {P' : List (Vec n')} {c : CosetF n n'}
    (h : PieceOK b b' G G' P P' c) {g : GL (Fin c.d) ℤ} (hg : g ∈ c.group) :
    c.applyF g '' {x | x ∈ P} = {x | x ∈ P'} := by
  obtain ⟨u, hu, hcar⟩ := h.carries_of_mem_group hb hb' hg
  exact image_applyF_eq_of_carries h.valid.linearIndependent hbli' hu (h.mem_span_src hbli) hcar

/-- The record test of a gluing step: a pair `(g₁, g₂)` of the external product matches the cross
records exactly when it preserves the cross products. -/
theorem PieceOK.recordsMatch_iff (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')}
    {C₁ C₂ : CosetF n n'} (h₁ : PieceOK b b' G G' P₁ P₁' C₁) (h₂ : PieceOK b b' G G' P₂ P₂' C₂)
    {g₁ : GL (Fin C₁.d) ℤ} {g₂ : GL (Fin C₂.d) ℤ} (hg₁ : g₁ ∈ C₁.group) (hg₂ : g₂ ∈ C₂.group) :
    RecordsMatch (extProd C₁ C₂).src ((extProd C₁ C₂).image (blockGL g₁ g₂))
        (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
        (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') ↔
      GlueCross G G' C₁ C₂ P₁ P₂ g₁ g₂ :=
  recordsMatch_pairRecords_iff h₁.valid.linearIndependent h₂.valid.linearIndependent
    (h₁.mem_span_src hbli) (h₂.mem_span_src hbli) (h₁.image_applyF hb hb' hbli hbli' hg₁)
    (h₂.image_applyF hb hb' hbli hbli' hg₂)

omit [FiniteDimensional ℝ E] in
/-- Realized cross products of a pair, in rational coordinates. -/
theorem PieceOK.cross_iff (hbli : LinearIndependent ℝ b) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) {P₁ P₂ : List (Vec n)}
    {P₁' P₂' : List (Vec n')} {C₁ C₂ : CosetF n n'} (h₁ : PieceOK b b' G G' P₁ P₁' C₁)
    (h₂ : PieceOK b b' G G' P₂ P₂' C₂) {W₁ W₁' W₂ W₂' : Submodule ℝ E} {t₁ : SubIso W₁ W₁'}
    {t₂ : SubIso W₂ W₂'} {g₁ : GL (Fin C₁.d) ℤ} {g₂ : GL (Fin C₂.d) ℤ}
    (ht₁ : ∀ i, t₁ (realize b (C₁.src i)) = realize b' (C₁.image g₁ i))
    (ht₂ : ∀ i, t₂ (realize b (C₂.src i)) = realize b' (C₂.image g₂ i)) :
    GlueCross G G' C₁ C₂ P₁ P₂ g₁ g₂ ↔
      ∀ x ∈ P₁, ∀ y ∈ P₂, ⟪t₁ (realize b x), t₂ (realize b y)⟫ = ⟪realize b x, realize b y⟫ := by
  refine forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
  rw [realize_applyF h₁.valid.linearIndependent ht₁ (h₁.mem_span_src hbli x hx),
    realize_applyF h₂.valid.linearIndependent ht₂ (h₂.mem_span_src hbli y hy), inner_realize hb',
    inner_realize hb]
  exact Rat.cast_inj.symm

/-- Gluing two isometries of correct pieces preserving the realized cross products of the
points (`exists_subIso_sup_of_cross`). -/
theorem PieceOK.exists_glue {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')}
    {C₁ C₂ : CosetF n n'} (h₁ : PieceOK b b' G G' P₁ P₁' C₁) (h₂ : PieceOK b b' G G' P₂ P₂' C₂)
    {V₁' V₂' : Submodule ℝ E} (t₁ : SubIso (C₁.srcSpan b) V₁') (t₂ : SubIso (C₂.srcSpan b) V₂')
    (hcross : ∀ x ∈ P₁, ∀ y ∈ P₂,
      ⟪t₁ (realize b x), t₂ (realize b y)⟫ = ⟪realize b x, realize b y⟫) :
    ∃ f : SubIso (C₁.srcSpan b ⊔ C₂.srcSpan b) (V₁' ⊔ V₂'),
      (∀ x ∈ C₁.srcSpan b, f x = t₁ x) ∧ ∀ x ∈ C₂.srcSpan b, f x = t₂ x :=
  exists_subIso_sup_of_cross (h₁.srcSpan_eq.symm.trans (span_range_realize_get b P₁).symm)
    (h₂.srcSpan_eq.symm.trans (span_range_realize_get b P₂).symm) t₁ t₂ fun i j =>
      hcross _ (List.get_mem P₁ i) _ (List.get_mem P₂ j)

end Pieces

/-! ### Gluing correct pieces (Lemma 5) -/

section Glue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Lemma 5 for correct pieces**: if every nonempty piece coset of a gluing is a correct piece,
the gluing (when nonempty) is a correct piece for the concatenated point lists, with at most
`⌊log₂ 3^{d²}⌋` generators (`glueF_spec`). -/
theorem glueF_pieceOK (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {k : ℕ}
    {P : Fin k → List (Vec n)} {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')}
    (hC : ∀ i c, C i = some c → PieceOK b b' G G' (P i) (P' i) c) {A : CosetF n n'}
    (hA : glueF F O H G G' k P P' C = some A) :
    PieceOK b b' G G' (piecePts P) (piecePts P') A ∧
      A.gens.length ≤ Nat.log 2 (3 ^ (A.d * A.d)) := by
  set W : Fin k → Submodule ℝ E := fun i => span ℝ (realize b '' {x | x ∈ P i}) with hWdef
  set W' : Fin k → Submodule ℝ E := fun i => span ℝ (realize b' '' {x | x ∈ P' i}) with hW'def
  let T : ∀ i, Set (SubIso (W i) (W' i)) := fun i =>
    {t | ∃ c, C i = some c ∧ t ∈ c.realizedIn b b' (W i) (W' i)}
  have hCT : ∀ i, OptRealizes b b' G G' (C i) (W i) (W' i) (T i) := by
    intro i
    rcases hci : C i with _ | c
    · show T i = ∅
      refine Set.eq_empty_iff_forall_notMem.2 fun t ⟨c, hc, _⟩ => ?_
      rw [hci] at hc
      cases hc
    · have hp := hC i c hci
      refine ⟨hp.valid, CosetF.realizes_iff.2 ⟨hp.srcSpan_eq, hp.repSpan_eq, ?_⟩⟩
      ext t
      constructor
      · rintro ⟨c', hc', ht⟩
        rw [hci] at hc'
        cases hc'
        exact ht
      · intro ht
        exact ⟨c, hci, ht⟩
  have hcar : ∀ i, ∀ t ∈ T i,
      t.Carries (realize b '' {x | x ∈ P i}) (realize b' '' {x | x ∈ P' i}) := by
    rintro i t ⟨c, hc, ht⟩
    exact (hC i c hc).carries t ht
  obtain ⟨-, hsome⟩ := glueF_spec F O H hb hb' hbli hbli' (W := W) (W' := W') (fun i => rfl)
    (T := T) hCT hcar
  obtain ⟨hAv, hAr, hAg⟩ := hsome A hA
  have hV : span ℝ (realize b '' {x | x ∈ piecePts P}) = ⨆ i, W i := span_piecePts b P
  have hV' : span ℝ (realize b' '' {x | x ∈ piecePts P'}) = ⨆ i, W' i := span_piecePts b' P'
  obtain ⟨hAV, hAV', hAT⟩ := hAr
  refine ⟨⟨hAv, hV.trans hAV, hV'.trans hAV', fun t ht => ?_⟩, hAg⟩
  have hmem : t.congr hV hV' ∈ (gluedSet T : Set (SubIso (⨆ i, W i) (⨆ i, W' i))) := by
    obtain ⟨g, hg, hgt⟩ := ht
    exact (hAT _).2 ⟨g, hg, fun i => hgt i⟩
  have := carries_of_mem_gluedSet (P := P) (P' := P') (fun i => subset_span) hcar hmem
  exact this

/-- **The reference basis of a gluing of at least one piece** is the integral basis of the
concatenated points (the last step is `glue2F`, a descent onto `spanBasis H (P₁ ++ P₂)`). -/
theorem ofFn_src_glueF_succ (F : PointFilter) (O : MembershipOracle) (H : HermiteOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) {k : ℕ}
    {P : Fin (k + 1) → List (Vec n)} {P' : Fin (k + 1) → List (Vec n')}
    {C : Fin (k + 1) → Option (CosetF n n')} {A : CosetF n n'}
    (hA : glueF F O H G G' (k + 1) P P' C = some A) :
    List.ofFn A.src = spanBasis H (piecePts P) := by
  rw [glueF_succ] at hA
  obtain ⟨A₀, -, hA⟩ := Option.bind_eq_some_iff.1 hA
  obtain ⟨c, -, hA⟩ := Option.bind_eq_some_iff.1 hA
  obtain ⟨r, gs, -, rfl⟩ := glue2F_eq_some_iff.1 hA
  have e : piecePts P = piecePts (fun i : Fin k => P i.castSucc) ++ P (Fin.last k) := by
    simp only [piecePts, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
      List.flatten_singleton]
  rw [e]
  exact List.ofFn_get _

/-- **The reference basis of a gluing lies in the integral basis of the concatenated points**
(vacuous for the zero-space map of no piece). -/
theorem glueF_src_mem {F : PointFilter} {O : MembershipOracle} {H : HermiteOracle} {k : ℕ}
    {P : Fin k → List (Vec n)} {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')}
    {A : CosetF n n'} (hA : glueF F O H G G' k P P' C = some A) (i : Fin A.d) :
    A.src i ∈ spanBasis H (piecePts P) := by
  cases k with
  | zero =>
    rw [glueF_zero] at hA
    cases hA
    exact Fin.elim0 i
  | succ k =>
    rw [← ofFn_src_glueF_succ F O H G G' hA]
    exact List.mem_ofFn.2 ⟨i, rfl⟩

/-- A gluing of no piece is the zero-space map. -/
theorem glueF_zero_eq {F : PointFilter} {O : MembershipOracle} {H : HermiteOracle}
    {P : Fin 0 → List (Vec n)} {P' : Fin 0 → List (Vec n')} {C : Fin 0 → Option (CosetF n n')}
    {A : CosetF n n'} (hA : glueF F O H G G' 0 P P' C = some A) : A = zeroCosetF n n' := by
  rw [glueF_zero] at hA
  exact (Option.some.inj hA).symm

end Glue


/-! ### Entry bounds -/

section Entries

/-- **The entries of an integral isometry** of a positive definite rational form `Q` whose entries
have height at most `q` (Lemma 8's bound (20) with Cramer's rule, as `ht_entry_le_of_mem_group`
without a realization): height at most `answerGenHt d q`. -/
theorem ht_entry_le_of_isQIsometry {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef)
    {q : ℕ} (hQH : ∀ k l, ht (Q k l) ≤ q) {g : GL (Fin d) ℤ} (hg : IsQIsometry Q g)
    (i j : Fin d) : ht (g.1 i j : ℚ) ≤ answerGenHt d q := by
  set E₁ := d * d + d * q + d * (d * d * q) with hE₁
  have habs := abs_entry_le_ceil_of_mem_closure hQ (S := [g])
    (fun s hs => by rw [List.mem_singleton.1 hs]; exact hg)
    (Subgroup.subset_closure (List.mem_singleton_self g)) i j
  have h₁ : |Q⁻¹ i i| ≤ 2 ^ E₁ := abs_inv_apply_le_two_pow hQ.det_pos.ne' hQH i i
  have h₂ : |Q j j| ≤ 2 ^ q :=
    (abs_le_two_pow_ht _).trans (pow_le_pow_right₀ (by norm_num) (hQH j j))
  have h₃ : Q⁻¹ i i * Q j j ≤ ((2 ^ (E₁ + q) : ℤ) : ℚ) := by
    calc Q⁻¹ i i * Q j j ≤ |Q⁻¹ i i * Q j j| := le_abs_self _
      _ = |Q⁻¹ i i| * |Q j j| := abs_mul _ _
      _ ≤ 2 ^ E₁ * 2 ^ q := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
      _ = ((2 ^ (E₁ + q) : ℤ) : ℚ) := by rw [← pow_add]; push_cast; rfl
  have h₄ : |g.1 i j| ≤ 2 ^ (E₁ + q) := habs.trans (Int.ceil_le.2 h₃)
  have h₅ : (g.1 i j).natAbs ≤ 2 ^ (E₁ + q) := by
    have : ((g.1 i j).natAbs : ℤ) ≤ 2 ^ (E₁ + q) := by rw [Int.natCast_natAbs]; exact h₄
    exact_mod_cast this
  refine (ht_intCast_le_of_natAbs_le h₅).trans ?_
  unfold answerGenHt
  omega

/-- **The entries of the images `(a ∘ g)(src i) = Σₖ g k i • rep k`** from bounds on the entries of
`g` and of the representative images. -/
theorem ht_image_apply_le (C : CosetF n n') {g : GL (Fin C.d) ℤ} {hg hr : ℕ}
    (hgH : ∀ i j, ht (g.1 i j : ℚ) ≤ hg) (hrH : ∀ i a, ht (C.rep i a) ≤ hr) (i : Fin C.d)
    (a : Fin n') : ht (C.image g i a) ≤ C.d * (hg + hr + 1) + 2 := by
  have e : C.image g i a = ∑ k, (g.1 k i : ℚ) * C.rep k a := by
    simp only [CosetF.image, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  have h := ht_sum_le_of_le (s := (Finset.univ : Finset (Fin C.d)))
    (f := fun k => (g.1 k i : ℚ) * C.rep k a) (h := hg + hr) fun k _ =>
      (ht_mul_le _ _).trans (Nat.add_le_add (hgH k i) (hrH k a))
  simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- The Gram entries of the external product: those of the two pieces, and `0`. -/
theorem ht_gram_extProd_le {G : Matrix (Fin n) (Fin n) ℚ} {C₁ C₂ : CosetF n n'} {h : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ h) (h₁ : ∀ i k, ht (C₁.src i k) ≤ h)
    (h₂ : ∀ i k, ht (C₂.src i k) ≤ h) (i j : Fin (C₁.d + C₂.d)) :
    ht ((extProd C₁ C₂).gram (extGram G) i j) ≤ answerFormHt n h := by
  have h0 : ht (0 : ℚ) ≤ answerFormHt n h := by
    rw [ht_zero]
    unfold answerFormHt
    omega
  rw [CosetF.gram_apply]
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [extProd_src_castAdd, extProd_src_castAdd, form_extGram_inl_inl]
      exact ht_form_le hG (h₁ i) (h₁ j)
    | right j =>
      rw [extProd_src_castAdd, extProd_src_natAdd, form_extGram_inl_inr]
      exact h0
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [extProd_src_natAdd, extProd_src_castAdd, form_extGram_inr_inl]
      exact h0
    | right j =>
      rw [extProd_src_natAdd, extProd_src_natAdd, form_extGram_inr_inr]
      exact ht_form_le hG (h₂ i) (h₂ j)

/-- The representative images of the external product: those of the two pieces, padded by `0`. -/
theorem ht_rep_extProd_le {C₁ C₂ : CosetF n n'} {h : ℕ} (h₁ : ∀ i k, ht (C₁.rep i k) ≤ h)
    (h₂ : ∀ i k, ht (C₂.rep i k) ≤ h) (i : Fin (C₁.d + C₂.d)) (k : Fin (n' + n')) :
    ht ((extProd C₁ C₂).rep i k) ≤ max h 2 := by
  induction i using Fin.addCases with
  | left i =>
    rw [extProd_rep_castAdd, extInl_apply]
    exact (step5_ht_append_zero_le (h₁ i) k).1
  | right i =>
    rw [extProd_rep_natAdd, extInr_apply]
    exact (step5_ht_append_zero_le (h₂ i) k).2

/-- The Gram entries of a list of vectors of height at most `h`. -/
theorem ht_gramOf_le {G : Matrix (Fin n) (Fin n) ℚ} {B : List (Vec n)} {h : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ h) (hB : ∀ x ∈ B, ∀ k, ht (x k) ≤ h) (i j : Fin B.length) :
    ht (gramOf G B i j) ≤ answerFormHt n h := by
  rw [gramOf_apply]
  exact ht_form_le hG (hB _ (List.getElem_mem i.2)) (hB _ (List.getElem_mem j.2))

end Entries



/-! ### One gluing step: the outputs of the point filter and the descended generators -/

section Step

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

omit [FiniteDimensional ℝ E] in
/-- **A matrix relating an integral basis to its images under an isometry is an isometry of the
Gram matrix**: if `B g = Y` and `Y j` realizes `w (B j)` for an isometry `w` of a space containing
the realized basis, then `g` is an integral isometry of `gramOf G B`. -/
theorem descGen_isQIsometry (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) {B : List (Vec n)}
    {Y : Fin B.length → Vec n} {g : GL (Fin B.length) ℤ} (hcol : colComb B.get (ratMat g.1) = Y)
    {V : Submodule ℝ E} (w : SubIso V V) (hBV : ∀ j, realize b (B.get j) ∈ V)
    (hwB : ∀ j, realize b (Y j) = w (realize b (B.get j))) : IsQIsometry (gramOf G B) g := by
  let D : CosetF n n := ⟨B.length, B.get, B.get, []⟩
  have hD : IsQIsometry (D.gram G) g := by
    rw [CosetF.isQIsometry_iff_form_srcImage]
    intro i j
    have hsi : D.srcImage g = Y := by
      rw [CosetF.srcImage_eq_colComb]
      exact hcol
    rw [hsi]
    have e : (form G (Y i) (Y j) : ℝ) = (form G (B.get i) (B.get j) : ℝ) := by
      rw [← inner_realize hb, ← inner_realize hb, hwB, hwB, w.inner_map (hBV i) (hBV j)]
    exact_mod_cast e
  exact hD

/-- **One gluing step of Lemma 5 on correct pieces** (the content of the descent in `GlueF`): for
correct pieces `C₁` (points `P₁ → P₁'`) and `C₂` (points `P₂ → P₂'`), every output `p` of the
point filter on the external product `C₁ ⊕ C₂` with the cross records gives a valid filtered coset
whose representative is the image of an element of the product group, and every descended
generator (`GlueW.Glue2W.descGens`, before pruning) is an integral isometry of the Gram matrix of
the integral basis `spanBasis (P₁ ++ P₂)`. -/
theorem glueStep_facts (PF : PointFilter) (O : SquareHNFOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b')
    {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')} {C₁ C₂ : CosetF n n'}
    (h₁ : PieceOK b b' G G' P₁ P₁' C₁) (h₂ : PieceOK b b' G G' P₂ P₂' C₂)
    {p : (Fin (C₁.d + C₂.d) → Vec (n' + n')) × List (GL (Fin (C₁.d + C₂.d)) ℤ)}
    (hp : PF.run (extGram G) (extGram G') (extProd C₁ C₂)
      (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') = some p) :
    ((extProd C₁ C₂).withRep p.1 p.2).Valid (extGram G) (extGram G') ∧
      (∃ k ∈ (extProd C₁ C₂).group, p.1 = (extProd C₁ C₂).image k) ∧
      ∀ g' ∈ GlueW.Glue2W.descGens O P₁ P₂ C₁ C₂ p.2,
        IsQIsometry (gramOf G (GlueW.Glue2W.gBasis O P₁ P₂)) g' := by
  have hv₁ := h₁.valid
  have hv₂ := h₂.valid
  have hext := valid_extProd hv₁ hv₂
  have hPD := posDef_gram_extProd hb hbli hv₁.linearIndependent hv₂.linearIndependent
  have hrec : ∀ r ∈ pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂, ∀ v ∈ r.2,
      v ∈ span ℚ (Set.range (extProd C₁ C₂).src) := by
    intro r hr v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_pairRecords.1 hr
    rcases List.mem_cons.1 hv with rfl | hv
    · exact extInl_mem_span_extProd (h₁.mem_span_src hbli x hx)
    · rw [List.mem_singleton.1 hv]
      exact extInr_mem_span_extProd (h₂.mem_span_src hbli y hy)
  obtain ⟨-, hsome⟩ := PF.spec _ _ _ _ _ hext hPD hrec
  obtain ⟨hv, hmaps⟩ := hsome p.1 p.2 hp
  -- the representative
  have hrep : p.1 ∈ ((extProd C₁ C₂).withRep p.1 p.2).maps :=
    ⟨1, one_mem _, (CosetF.image_one ((extProd C₁ C₂).withRep p.1 p.2)).symm⟩
  obtain ⟨⟨k₀, hk₀, hk₀e⟩, hrm₀⟩ := (hmaps _).1 hrep
  refine ⟨hv, ⟨k₀, hk₀, hk₀e⟩, fun g' hg' => ?_⟩
  -- a descended generator comes from an element `h` of the filtered generators
  obtain ⟨h, hh, hg'h⟩ := List.mem_filterMap.1 hg'
  have hhg : h ∈ ((extProd C₁ C₂).withRep p.1 p.2).group := Subgroup.subset_closure hh
  have hmh : ((extProd C₁ C₂).withRep p.1 p.2).image h ∈
      ((extProd C₁ C₂).withRep p.1 p.2).maps := ⟨h, hhg, rfl⟩
  obtain ⟨⟨k', hk', hk'e⟩, hrm⟩ := (hmaps _).1 hmh
  have himg : ((extProd C₁ C₂).withRep p.1 p.2).image h = (extProd C₁ C₂).image (k₀ * h) := by
    rw [CosetF.image_eq_colComb, CosetF.image_mul]
    show colComb p.1 (ratMat h.1) = colComb ((extProd C₁ C₂).image k₀) (ratMat h.1)
    rw [← hk₀e]
  -- `h` lies in the product group
  have hli := CosetF.linearIndependent_rep hext hPD
  have hk0h : k₀ * h = k' := by
    have e1 : colComb (extProd C₁ C₂).rep (ratMat (k₀ * h).1) =
        colComb (extProd C₁ C₂).rep (ratMat k'.1) := by
      rw [← CosetF.image_eq_colComb, ← CosetF.image_eq_colComb, ← himg, ← hk'e]
    have e2 := colComb_injective hli e1
    exact Units.ext (Matrix.map_injective Int.cast_injective e2)
  have hhmem : h ∈ (extProd C₁ C₂).group := by
    have : h = k₀⁻¹ * k' := by rw [← hk0h, inv_mul_cancel_left]
    rw [this]
    exact mul_mem (inv_mem hk₀) hk'
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := mem_extProd_group.1 hk₀
  obtain ⟨h₁', hh₁, h₂', hh₂, rfl⟩ := mem_extProd_group.1 hhmem
  -- the cross products of `(a₁, a₂)` and `(a₁ h₁, a₂ h₂)`
  have hc₀ : GlueCross G G' C₁ C₂ P₁ P₂ a₁ a₂ := by
    refine (h₁.recordsMatch_iff hb hb' hbli hbli' h₂ ha₁ ha₂).1 ?_
    rw [← hk₀e]
    exact hrm₀
  have hc₁ : GlueCross G G' C₁ C₂ P₁ P₂ (a₁ * h₁') (a₂ * h₂') := by
    refine (h₁.recordsMatch_iff hb hb' hbli hbli' h₂ (mul_mem ha₁ hh₁) (mul_mem ha₂ hh₂)).1 ?_
    rw [← blockGL_mul, ← himg]
    exact hrm
  -- the glued representative `f₀`
  obtain ⟨t₁, ht₁⟩ := CosetF.exists_isoOf hb hb' hv₁ (CosetF.isQIsometry_of_mem_group hv₁ ha₁)
  obtain ⟨t₂, ht₂⟩ := CosetF.exists_isoOf hb hb' hv₂ (CosetF.isQIsometry_of_mem_group hv₂ ha₂)
  obtain ⟨f₀, hf₁, hf₂⟩ := h₁.exists_glue h₂ t₁ t₂ ((h₁.cross_iff hbli hb hb' h₂ ht₁ ht₂).1 hc₀)
  -- the descended isometry `w`
  have q₁ := CosetF.isQIsometry_of_mem_group hv₁ hh₁
  have q₂ := CosetF.isQIsometry_of_mem_group hv₂ hh₂
  have hreal := (h₁.cross_iff hbli hb hb' h₂ (CosetF.srcIso_trans_apply_mul hb ht₁ q₁)
    (CosetF.srcIso_trans_apply_mul hb ht₂ q₂)).1 hc₁
  obtain ⟨w, hw₁, hw₂⟩ := h₁.exists_glue h₂ (CosetF.srcIso hb C₁ h₁') (CosetF.srcIso hb C₂ h₂')
    (fun x hx y hy => by
      have hx' : realize b x ∈ C₁.srcSpan b := h₁.srcSpan_eq ▸ subset_span ⟨x, hx, rfl⟩
      have hy' : realize b y ∈ C₂.srcSpan b := h₂.srcSpan_eq ▸ subset_span ⟨y, hy, rfl⟩
      have hu₁ := (CosetF.srcIso hb C₁ h₁').map_mem hx'
      have hu₂ := (CosetF.srcIso hb C₂ h₂').map_mem hy'
      have e := hreal x hx y hy
      rw [SubIso.trans_apply, SubIso.trans_apply, ← hf₁ _ hu₁, ← hf₂ _ hu₂,
        f₀.inner_map (mem_sup_left hu₁) (mem_sup_right hu₂)] at e
      exact e)
  -- `w` on the concatenated bases and on the integral basis
  have hws : ∀ m, w (realize b (Fin.append C₁.src C₂.src m)) =
      realize b (extAdd ((extProd C₁ C₂).srcImage (blockGL h₁' h₂') m)) := by
    intro m
    rw [extAdd_extProd_srcImage]
    exact apply_append_eq w
      (fun i => by rw [hw₁ _ (subset_span ⟨i, rfl⟩), CosetF.srcIso_apply hb q₁])
      (fun i => by rw [hw₂ _ (subset_span ⟨i, rfl⟩), CosetF.srcIso_apply hb q₂]) m
  have hBspan : span ℝ (Set.range fun j => realize b ((GlueW.Glue2W.gBasis O P₁ P₂).get j)) =
      C₁.srcSpan b ⊔ C₂.srcSpan b := by
    rw [span_range_realize_get, span_realize_eq_of_span_int_eq b (span_spanBasis _ (P₁ ++ P₂)),
      ← h₁.srcSpan_eq, ← h₂.srcSpan_eq, ← span_union, ← Set.image_union]
    congr 2
    ext x
    exact List.mem_append
  have hBV : ∀ j, realize b ((GlueW.Glue2W.gBasis O P₁ P₂).get j) ∈
      C₁.srcSpan b ⊔ C₂.srcSpan b := fun j => hBspan ▸ subset_span ⟨j, rfl⟩
  have hBmem : ∀ j, (GlueW.Glue2W.gBasis O P₁ P₂).get j ∈
      span ℚ (Set.range (Fin.append C₁.src C₂.src)) := fun j =>
    mem_span_rat_of_realize_mem hbli (by rw [span_realize_append]; exact hBV j)
  exact descGen_isQIsometry hb (relGL_spec hg'h) w hBV
    fun j => (realize_glueApply w hws (hBmem j)).symm

end Step

/-! ### Uniform bounds for the gluings of correct pieces (`GlueHts`) -/

section Hts

/-- **The height bound of a gluing over at most `a` points** of height at most `H`: the integral
basis of the points (`gbHt n a H`, Lemma 1), the generators (Lemma 8's (20), `answerGenHt`) and
the representative images (vectors of `ℤ` of at most `a` target points, `answerHt_ht_rep_le`). -/
def prefixHt (n n' a H : ℕ) : ℕ :=
  (gbHt n a H + H) + answerGenHt n (answerFormHt n (gbHt n a H + H)) +
    (a * n' * H + cramerExp n' (gbHt n a H + H) + answerFormHt n (gbHt n a H + H) + 2)

/-- **The bit bound of the gluing steps** over pieces of height at most `h` (the larger of the two
heights of every gluing step) and at most `a` points of height at most `H`: the representative
images and the generators of the point filter outputs (isometries of the Gram matrix of the
external product, Lemma 8's (20)), and the descended generators (isometries of the Gram matrix of
the integral basis of the glued points). -/
def glueBits (n h a H : ℕ) : ℕ :=
  2 * ((n + n) * (answerGenHt (n + n) (answerFormHt n h) + h + 1) + 2 +
    answerGenHt (n + n) (answerFormHt n h) + answerGenHt n (answerFormHt n (gbHt n a H + H)))

/-- `answerGenHt` is monotone. -/
theorem answerGenHt_mono {d d' q q' : ℕ} (hd : d ≤ d') (hq : q ≤ q') :
    answerGenHt d q ≤ answerGenHt d' q' := by
  unfold answerGenHt
  gcongr

/-- `answerFormHt` is monotone. -/
theorem answerFormHt_mono {h h' : ℕ} (hh : h ≤ h') : answerFormHt n h ≤ answerFormHt n h' := by
  unfold answerFormHt
  gcongr

/-- `GlueW.bitsGLs` from a bound on every entry. -/
theorem bitsGLs_le {d : ℕ} {l : List (GL (Fin d) ℤ)} {β : ℕ}
    (h : ∀ g ∈ l, ∀ i j, ratBits ((g.1 i j : ℤ) : ℚ) ≤ β) : GlueW.bitsGLs l ≤ β := by
  unfold GlueW.bitsGLs
  refine step5_foldr_max_le fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
  exact step5_bitsVecs_le fun i j => h g hg i j

/-- `CosetBd` is monotone in its bounds. -/
theorem cosetBd_mono {d d' m m' h h' : ℕ} {C : CosetF n n'} (hC : CosetBd d m h C) (hd : d ≤ d')
    (hm : m ≤ m') (hh : h ≤ h') : CosetBd d' m' h' C :=
  ⟨hC.d_le.trans hd, hC.gens_le.trans hm, hC.ht_le.trans hh⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : Fin n → E} {b' : Fin n' → E} {G : Matrix (Fin n) (Fin n) ℚ}
  {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The prefix gluings of correct pieces are correct and bounded** (Lemma 5, Lemma 1, Lemma 8's
(20)): for at most `K` pieces of at most `a₁` points of height at most `H` per side, every prefix
gluing is a correct piece for the concatenated points, of rank at most `n`, with at most `2 n²`
generators and height at most `prefixHt n n' (K a₁) H`. -/
theorem prefix_bd_of_pieceOK (F : PointFilter) (MO : MembershipOracle) (O : SquareHNFOracle)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b') {k : ℕ}
    {P : Fin k → List (Vec n)} {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')}
    {a₁ K H : ℕ} (hC : ∀ i c, C i = some c → PieceOK b b' G G' (P i) (P' i) c) (hk : k ≤ K)
    (hPa : ∀ i, (P i).length ≤ a₁) (hP'a : ∀ i, (P' i).length ≤ a₁)
    (hPH : ∀ i, ∀ x ∈ P i, ∀ j, ht (x j) ≤ H) (hP'H : ∀ i, ∀ x ∈ P' i, ∀ j, ht (x j) ≤ H)
    (hGH : ∀ i j, ht (G i j) ≤ H) (hG'H : ∀ i j, ht (G' i j) ≤ H) (i : ℕ) (hi : i ≤ k)
    {A : CosetF n n'}
    (hA : glueF F MO (LatticeCoW.hermiteOf O) G G' i (GlueW.restrF P i hi) (GlueW.restrF P' i hi)
      (GlueW.restrF C i hi) = some A) :
    PieceOK b b' G G' (piecePts (GlueW.restrF P i hi)) (piecePts (GlueW.restrF P' i hi)) A ∧
      CosetBd n (2 * (n * n)) (prefixHt n n' (K * a₁) H) A := by
  obtain ⟨hAok, hAg⟩ := glueF_pieceOK F MO _ hb hb' hbli hbli'
    (P := GlueW.restrF P i hi) (P' := GlueW.restrF P' i hi) (C := GlueW.restrF C i hi)
    (fun j c h => hC _ c h) hA
  have hv := hAok.valid
  have hdn : A.d ≤ n := by
    have := hv.linearIndependent.fintype_card_le_finrank
    simpa using this
  have hiK : i * a₁ ≤ K * a₁ := Nat.mul_le_mul_right _ (hi.trans hk)
  have hlen : (piecePts (GlueW.restrF P i hi)).length ≤ K * a₁ :=
    (step5_length_piecePts_restrF_le hPa i hi).trans hiK
  have hlen' : (piecePts (GlueW.restrF P' i hi)).length ≤ K * a₁ :=
    (step5_length_piecePts_restrF_le hP'a i hi).trans hiK
  have hpH := step5_ht_piecePts_restrF hPH i hi
  have hpH' : ∀ x ∈ piecePts (GlueW.restrF P' i hi), ∀ l, ht (x l) ≤ H := by
    intro x hx l
    obtain ⟨j, hj⟩ := mem_piecePts.1 hx
    exact hP'H (Fin.castLE hi j) x hj l
  have hsrcmem := glueF_src_mem hA
  have hsrc : ∀ j l, ht (A.src j l) ≤ gbHt n (K * a₁) H + H := fun j l =>
    (step5_ht_spanBasis_le O hlen hpH _ (hsrcmem j) l).trans (Nat.le_add_right _ _)
  have hGs : ∀ i j, ht (G i j) ≤ gbHt n (K * a₁) H + H := fun i j =>
    (hGH i j).trans (Nat.le_add_left _ _)
  have hG's : ∀ i j, ht (G' i j) ≤ gbHt n (K * a₁) H + H := fun i j =>
    (hG'H i j).trans (Nat.le_add_left _ _)
  have hmaps : ∀ g ∈ A.group, ∀ j,
      A.image g j ∈ span ℤ {x | x ∈ piecePts (GlueW.restrF P' i hi)} := fun g hg j =>
    hAok.image_mem_span hb hb' hbli'
      (fun j => realize_mem_latticeOf_of_mem_spanBasis _ (hsrcmem j)) hg j
  have hlog := answerHt_log_three_pow_le (A.d * A.d)
  have hdd : A.d * A.d ≤ n * n := Nat.mul_le_mul hdn hdn
  refine ⟨hAok, hdn, by omega, htCoset_le_iff.2 ⟨fun j l => (hsrc j l).trans ?_, fun j t => ?_,
    fun g hg j l => ?_⟩⟩
  · unfold prefixHt
    omega
  · have h1 := answerHt_ht_rep_le hb' hbli' hv hmaps hpH' hG's hGs hsrc j t
    have h2 : (piecePts (GlueW.restrF P' i hi)).length * n' * H ≤ K * a₁ * n' * H :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen')
    unfold prefixHt
    omega
  · have h1 := answerHt_ht_gen_le hb hbli hv hGs hsrc hdn (Subgroup.subset_closure hg) j l
    unfold prefixHt
    omega

/-- **The outputs of one gluing step on correct bounded pieces are bounded**: at most `8 n²`
generators (`PointFilter.Pruned`), and representative images, generators and descended
generators of at most `glueBits n h a H` bits (`glueStep_facts`, Lemma 8's (20)). -/
theorem out_bd_of_pieceOK (PF : PointFilter) (O : SquareHNFOracle) (hPFp : PF.Pruned)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ))
    (hbli : LinearIndependent ℝ b) (hbli' : LinearIndependent ℝ b')
    {P₁ P₂ : List (Vec n)} {P₁' P₂' : List (Vec n')} {C₁ C₂ : CosetF n n'}
    (h₁ : PieceOK b b' G G' P₁ P₁' C₁) (h₂ : PieceOK b b' G G' P₂ P₂' C₂) {m₁ m₂ h a H : ℕ}
    (hb₁ : CosetBd n m₁ h C₁) (hb₂ : CosetBd n m₂ h C₂) (hGh : ∀ i j, ht (G i j) ≤ h)
    (h2 : 2 ≤ h) (hlen : (P₁ ++ P₂).length ≤ a) (hPH : ∀ x ∈ P₁ ++ P₂, ∀ j, ht (x j) ≤ H)
    (hGH : ∀ i j, ht (G i j) ≤ H)
    {p : (Fin (C₁.d + C₂.d) → Vec (n' + n')) × List (GL (Fin (C₁.d + C₂.d)) ℤ)}
    (hp : PF.run (extGram G) (extGram G') (extProd C₁ C₂)
      (pairRecords G (glueValues G G' P₁ P₂ P₁' P₂') P₁ P₂)
      (pairRecords G' (glueValues G G' P₁ P₂ P₁' P₂') P₁' P₂') = some p) :
    p.2.length ≤ 8 * (n * n) ∧ GlueW.bitsVecs p.1 ≤ glueBits n h a H ∧
      GlueW.bitsGLs p.2 ≤ glueBits n h a H ∧
      GlueW.bitsGLs (GlueW.Glue2W.descGens O P₁ P₂ C₁ C₂ p.2) ≤ glueBits n h a H := by
  obtain ⟨hv, ⟨k₀, hk₀, hk₀e⟩, hdesc⟩ := glueStep_facts PF O hb hb' hbli hbli' h₁ h₂ hp
  have hd : C₁.d + C₂.d ≤ n + n := Nat.add_le_add hb₁.d_le hb₂.d_le
  have hPD := posDef_gram_extProd hb hbli h₁.valid.linearIndependent h₂.valid.linearIndependent
  obtain ⟨hs₁, hr₁, -⟩ := htCoset_le_iff.1 hb₁.ht_le
  obtain ⟨hs₂, hr₂, -⟩ := htCoset_le_iff.1 hb₂.ht_le
  have hQH := ht_gram_extProd_le hGh hs₁ hs₂
  -- the generators of the filtered coset
  have hgs : ∀ g ∈ p.2, IsQIsometry ((extProd C₁ C₂).gram (extGram G)) g := hv.isQIsometry
  have hent : ∀ {g : GL (Fin (C₁.d + C₂.d)) ℤ}, IsQIsometry ((extProd C₁ C₂).gram (extGram G)) g →
      ∀ i j, ht (g.1 i j : ℚ) ≤ answerGenHt (n + n) (answerFormHt n h) := fun hg i j =>
    (ht_entry_le_of_isQIsometry hPD hQH hg i j).trans (answerGenHt_mono hd le_rfl)
  have hglen : p.2.length ≤ 8 * (n * n) := by
    have h1 := hPFp (extGram G) (extGram G') (extProd C₁ C₂) _ _ p.1 p.2 hp hPD hgs
    have hd' : (extProd C₁ C₂).d ≤ n + n := hd
    have h3 := answerHt_log_three_pow_le ((extProd C₁ C₂).d * (extProd C₁ C₂).d)
    have h4 : (extProd C₁ C₂).d * (extProd C₁ C₂).d ≤ (n + n) * (n + n) := Nat.mul_le_mul hd' hd'
    have h5 : (n + n) * (n + n) = 4 * (n * n) := by ring
    omega
  -- the representative images
  have hk₀Q := CosetF.isQIsometry_of_mem_group (valid_extProd h₁.valid h₂.valid) hk₀
  have hrep : ∀ i l, ht (p.1 i l) ≤
      (n + n) * (answerGenHt (n + n) (answerFormHt n h) + h + 1) + 2 := by
    intro i l
    rw [hk₀e]
    have h1 := ht_image_apply_le (extProd C₁ C₂) (hent hk₀Q) (fun i k => ht_rep_extProd_le
      (h := h) hr₁ hr₂ i k) i l
    have h2 : max h 2 = h := max_eq_left h2
    rw [h2] at h1
    have hd' : (extProd C₁ C₂).d ≤ n + n := hd
    have h3 : (extProd C₁ C₂).d * (answerGenHt (n + n) (answerFormHt n h) + h + 1) ≤
        (n + n) * (answerGenHt (n + n) (answerFormHt n h) + h + 1) := Nat.mul_le_mul_right _ hd'
    exact h1.trans (by omega)
  -- the descended generators
  have hBli := linearIndependent_spanBasis (LatticeCoW.hermiteOf O) (P₁ ++ P₂)
  have hBPD := posDef_gramOf hb hbli hBli
  have hBlen : (GlueW.Glue2W.gBasis O P₁ P₂).length ≤ n :=
    step5_length_spanBasis_le (LatticeCoW.hermiteOf O) (P₁ ++ P₂)
  have hBH : ∀ x ∈ GlueW.Glue2W.gBasis O P₁ P₂, ∀ k, ht (x k) ≤ gbHt n a H + H := fun x hx k =>
    (step5_ht_spanBasis_le O hlen hPH x hx k).trans (Nat.le_add_right _ _)
  have hGs : ∀ i j, ht (G i j) ≤ gbHt n a H + H := fun i j => (hGH i j).trans (Nat.le_add_left _ _)
  have hBQ := ht_gramOf_le hGs hBH
  have hdes : ∀ g ∈ GlueW.Glue2W.descGens O P₁ P₂ C₁ C₂ p.2, ∀ i j,
      ht (g.1 i j : ℚ) ≤ answerGenHt n (answerFormHt n (gbHt n a H + H)) := fun g hg i j =>
    (ht_entry_le_of_isQIsometry hBPD hBQ (hdesc g hg) i j).trans (answerGenHt_mono hBlen le_rfl)
  refine ⟨hglen, step5_bitsVecs_le fun i l => (step5_ratBits_le (hrep i l)).trans ?_,
    bitsGLs_le fun g hg i j => (step5_ratBits_le (hent (hgs g hg) i j)).trans ?_,
    bitsGLs_le fun g hg i j => (step5_ratBits_le (hdes g hg i j)).trans ?_⟩
  · unfold glueBits
    omega
  · unfold glueBits
    omega
  · unfold glueBits
    omega

/-- **`GlueHts` for the gluing of correct bounded pieces**: for at most `K` pieces of at most
`a₁` points of height at most `H ≥ 2` per side, every nonempty piece a correct piece with
`CosetBd n m h`, and bounds `2 n² ≤ m`, `prefixHt n n' (K a₁) H ≤ h`, `H ≤ h`, `8 n² ≤ mP`,
`glueBits n h (K a₁) H ≤ βP`, the gluing meets `GlueHts … n m h mP βP`. -/
theorem glueHts_of_pieceOK (PF : PointFilter) (MO : MembershipOracle) (O : SquareHNFOracle)
    (hPFp : PF.Pruned) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hb' : ∀ i j, ⟪b' i, b' j⟫ = (G' i j : ℝ)) (hbli : LinearIndependent ℝ b)
    (hbli' : LinearIndependent ℝ b') {k : ℕ} {P : Fin k → List (Vec n)}
    {P' : Fin k → List (Vec n')} {C : Fin k → Option (CosetF n n')} {a₁ K H m h mP βP : ℕ}
    (hC : ∀ i c, C i = some c → PieceOK b b' G G' (P i) (P' i) c ∧ CosetBd n m h c)
    (hk : k ≤ K) (hPa : ∀ i, (P i).length ≤ a₁) (hP'a : ∀ i, (P' i).length ≤ a₁)
    (hPH : ∀ i, ∀ x ∈ P i, ∀ j, ht (x j) ≤ H) (hP'H : ∀ i, ∀ x ∈ P' i, ∀ j, ht (x j) ≤ H)
    (hGH : ∀ i j, ht (G i j) ≤ H) (hG'H : ∀ i j, ht (G' i j) ≤ H) (hH2 : 2 ≤ H)
    (hm : 2 * (n * n) ≤ m) (hh : prefixHt n n' (K * a₁) H ≤ h) (hHh : H ≤ h)
    (hmP : 8 * (n * n) ≤ mP) (hβ : glueBits n h (K * a₁) H ≤ βP) :
    GlueHts PF MO O G G' P P' C n m h mP βP := by
  have hpre := fun i hi A hA => prefix_bd_of_pieceOK PF MO O hb hb' hbli hbli' (a₁ := a₁)
    (K := K) (H := H) (fun i c h => (hC i c h).1) hk hPa hP'a hPH hP'H hGH hG'H i hi (A := A) hA
  refine ⟨fun i hi A hA => cosetBd_mono (hpre i hi A hA).2 le_rfl hm hh,
    fun i hi c hc => (hC _ c hc).2, fun i hi A c p hA hc hp => ?_⟩
  obtain ⟨hAok, hAbd⟩ := hpre i hi.le A hA
  obtain ⟨hcok, hcbd⟩ := hC _ c hc
  have hlen : (piecePts (GlueW.restrF P i hi.le) ++ P ⟨i, hi⟩).length ≤ K * a₁ := by
    rw [List.length_append]
    have h1 := step5_length_piecePts_restrF_le hPa i hi.le
    have h2 := hPa ⟨i, hi⟩
    have h3 : i * a₁ + a₁ ≤ K * a₁ := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hPH₂ : ∀ x ∈ piecePts (GlueW.restrF P i hi.le) ++ P ⟨i, hi⟩, ∀ j, ht (x j) ≤ H := by
    intro x hx j
    rcases List.mem_append.1 hx with hx | hx
    · exact step5_ht_piecePts_restrF hPH i hi.le x hx j
    · exact hPH _ x hx j
  obtain ⟨o₁, o₂, o₃, o₄⟩ := out_bd_of_pieceOK PF O hPFp hb hb' hbli hbli' hAok hcok
    (cosetBd_mono hAbd le_rfl hm hh) hcbd (fun i j => (hGH i j).trans hHh) (hH2.trans hHh) hlen
    hPH₂ hGH hp
  exact ⟨o₁.trans hmP, o₂.trans hβ, o₃.trans hβ, o₄.trans hβ⟩

end Hts

end SingleExponentialLIP.WordRAM.Step5Heights
