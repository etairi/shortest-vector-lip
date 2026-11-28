import SingleExponentialLIP.Cost.AsmPhaseTimesNode
import SingleExponentialLIP.Cost.CallSizes
import SingleExponentialLIP.Cost.ShellStepBounds2
import SingleExponentialLIP.Cost.Step5Heights
import SingleExponentialLIP.Cost.BlockHeights
import SingleExponentialLIP.Cost.AsmBounds4
import SingleExponentialLIP.Cost.PointFilterClosedPolyB
import SingleExponentialLIP.Cost.PolyB.LinAlg
import SingleExponentialLIP.Cost.PolyB.ShellData
import SingleExponentialLIP.Cost.PolyB.Lattice
import SingleExponentialLIP.Cost.PolyB.ShellStep
import SingleExponentialLIP.WordRAM.Linear.Lemma16WStepFinal

/-!
# The phases of Lemma 18's assembly: the time of the frame of a split node

The frame phase of the assembly of indexed point sets (Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2; `AsmPhaseW.frameCodeOf CH BSC`,
`WordRAM/Machine/AsmPhaseFrame3.lean`, `AsmPhaseFrame4.lean`) computes, at a split node of label
dimension `w ≥ 2`, the Gram matrix of the label basis (`GramW`), Lemma 16 on it (the balanced split
code `BSC`), the subspace `S` in source coordinates (`MapW` with `LinComb`), the child bases
`M ∩ E₁`, `M ∩ E₂` (`SectionBasisW`, `ProjBasisW`, with the cited [KB79] code `CH`), the
generators of `H` restricted to both children (`MapW` with `RestrictElem`: `ActListW` and
`RelGLW`), the inverses of the transversal (`MapW` with `GLInvW`) and the integral basis of the
points (`SpanBasisW`). Its instruction bound is stated at the actual data. This file bounds it by an
explicit function of the dimensions, counts and heights, relative to a closed-form bound of Lemma 16
on positive definite Gram matrices with isometric generators (the hypothesis `hBT`, in the form the
Lemma 16 time analysis delivers), and puts the frame phase of the final theorem in the form of the
phase bounds of `compactLatticeIsomorphismTheorem_of_phases_poly` (`FinalCompose2.lean`). No
numbered statement of the paper is proved here.

## The two cases of Lemma 16's guard

The balanced split of the final theorem is guarded (`guardedBS`, `h.BS_run`): on a positive
definite Gram matrix `Q` with isometric generators `S` and `w ≥ 2` (`bsGuard Q S`) it runs Lemma 16
(whose outputs satisfy `BalancedSplit.spec` and Lemma 16's bounds `BSBounded`); otherwise it returns
`([], [], [])`, and the code of Lemma 16 costs only its guard (`Lemma16W.GuardW`, the
`ite_eq_right` branch of `Lemma16CodeW.time`), polynomial in `w + |S| + matBits Q + gensBits S`.
Under the guard the elements of `H` and of the transversal lie in `⟨S⟩ ≤ Aut(Q)`, so their entries
are bounded by Lemma 8's (20) (`Step5Heights.ht_entry_le_of_isQIsometry`); `H` has at most
`cS (w + 1)^{cS} ≤ B.NG` generators and the transversal at most `2^{c w} ≤ B.NR` elements.

## Main results (namespace `WordRAM.AsmPhaseTimes`)

* Heights: `frameQHt` (label Gram), `frameSHt` (Lemma 16's `S`), `frameW1Ht` (`S` in source
  coordinates), `frameH₁`, `frameProjHt` (`projBasis`), `frameH₂`, `frameSecHt` (the child bases,
  Lemma 1), `frameIsoHt` (elements of the label group).
* `frameBound` (and its parts), **`frameTime_le`**: the frame of a bounded instance at the uniform
  bounds, at every word size; **`frameBound_polyB`**.
* **`frame_le_asmBdSize`**: the frame phase of `h.phases SC` at the uniform bounds
  `FinalCompose.asmBdOf h cS a` is at most `A (asmBdSize n n' b₀ B + 1)^e`, given
  `BSBounded h.BS cS` and the closed-form bound of `h.bsCodeOfStep SC` on positive definite Gram
  matrices with isometric generators.
-/

namespace SingleExponentialLIP.WordRAM.AsmPhaseTimes

open Algorithm PointFilterW.Heights

variable {n n' : ℕ}

/-! ### Level-F facts on bounded instances -/

section Facts

/-- A key found in an association list is the key of one of its entries. -/
private theorem frame_mem_of_lookup {β : Type*} {k : ℕ} :
    ∀ {t : List (Vec k × β)} {y : Vec k} {l : β}, t.lookup y = some l → ∃ p ∈ t, p.2 = l
  | [], _, _, h => by simp at h
  | (a, b) :: t, y, l, h => by
    rw [List.lookup_cons] at h
    split at h
    · exact ⟨(a, b), List.mem_cons_self, Option.some.inj h⟩
    · obtain ⟨p, hp, hpl⟩ := frame_mem_of_lookup h
      exact ⟨p, List.mem_cons_of_mem _ hp, hpl⟩

/-- A piece read from a bounded piece table: at most `A` points meeting `VecB`. -/
theorem frame_asmPieceGet_bounds {B : AsmBounds.AsmBd} {k m : ℕ} {t : List (Vec k × List (Vec m))}
    (ht : AsmBounds.PieceTabB B t) (y : Vec k) :
    (asmPieceGet t y).length ≤ B.A ∧ ∀ x ∈ asmPieceGet t y, AsmBounds.VecB B x := by
  unfold asmPieceGet
  rcases hl : t.lookup y with _ | l
  · exact ⟨by simp, fun x hx => by simp at hx⟩
  · obtain ⟨p, hp, rfl⟩ := frame_mem_of_lookup hl
    obtain ⟨-, h₁, h₂⟩ := ht.2 p hp
    exact ⟨h₁, fun x hx => h₂ x hx⟩

/-- **The points of a bounded instance**: at most `A²` points meeting `VecB`. -/
theorem frame_pts_bounds {B : AsmBounds.AsmBd} {T : AsmTab n n'} (hT : AsmBounds.AsmTabB B T) :
    T.pts.length ≤ B.A * B.A ∧ ∀ x ∈ T.pts, AsmBounds.VecB B x := by
  refine ⟨?_, fun x hx => ?_⟩
  · show (T.Y.flatMap T.getP).length ≤ _
    rw [List.length_flatMap]
    calc (T.Y.map fun y => (T.getP y).length).sum ≤ (T.Y.map fun _ => B.A).sum :=
          List.sum_le_sum fun y _ => (frame_asmPieceGet_bounds hT.P _).1
      _ = T.Y.length * B.A := by rw [List.map_const', List.sum_replicate, smul_eq_mul]
      _ ≤ B.A * B.A := Nat.mul_le_mul_right _ hT.Y_len
  · obtain ⟨y, -, hxy⟩ := List.mem_flatMap.1 hx
    exact (frame_asmPieceGet_bounds hT.P _).2 x hxy

/-- **The label Gram matrix** of an instance with basis and `G` of height at most `h₀`: entries of
height at most `n² (3 h₀ + 1) + 2` (`ht_form_le`). -/
def frameQHt (n h₀ : ℕ) : ℕ := n * n * (3 * h₀ + 1) + 2

/-- The label Gram entries. -/
theorem frame_ht_labelGram_le {T : AsmTab n n'} {G : Matrix (Fin n) (Fin n) ℚ} {h₀ : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ h₀) (hB : ∀ i k, ht (T.basis i k) ≤ h₀) (i j : Fin T.w) :
    ht (T.labelGram G i j) ≤ frameQHt n h₀ :=
  ht_form_le hG (hB i) (hB j)

/-- **Elements of the group generated by isometries** of a positive definite `Q` with entries of
height at most `q`: entries of height at most `answerGenHt d q` (Lemma 8's (20)). -/
theorem frame_ht_mem_closure_le {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} (hQ : Q.PosDef) {q : ℕ}
    (hQH : ∀ k l, ht (Q k l) ≤ q) {S : List (GL (Fin d) ℤ)} (hS : ∀ s ∈ S, IsQIsometry Q s)
    {g : GL (Fin d) ℤ} (hg : g ∈ Subgroup.closure {x | x ∈ S}) (i j : Fin d) :
    ht (g.1 i j : ℚ) ≤ answerGenHt d q :=
  Step5Heights.ht_entry_le_of_isQIsometry hQ hQH (closure_le_aut hS hg) i j

end Facts

/-! ### The heights of the frame -/

section Heights

/-- The height bound of Lemma 16's basis of `S` (`BSBounded`, with `cS (w + 1)^{cS} ≤ NG`). -/
def frameSHt (n NG h₀ : ℕ) : ℕ := NG * (frameQHt n h₀ + 1)

/-- The height bound of `S` in source coordinates (`ht_splitW₁_le`). -/
def frameW1Ht (n NG H h₀ : ℕ) : ℕ := n * (frameSHt n NG h₀ + H + 1) + 2

/-- The entry count parameter of Lemma 1's bounds: `n² + W n`. -/
def frameM (n W : ℕ) : ℕ := n * n + W * n

/-- The height bound of `G`, the label basis and `S` in source coordinates. -/
def frameH₁ (n NG H h₀ : ℕ) : ℕ := max h₀ (frameW1Ht n NG H h₀)

/-- The height bound of the projected basis (`ht_projBasis_le_poly`). -/
def frameProjHt (n W NG H h₀ : ℕ) : ℕ := 102 * frameM n W ^ 6 * (frameH₁ n NG H h₀ + 1)

/-- The height bound of the data of the second child basis. -/
def frameH₂ (n W NG H h₀ : ℕ) : ℕ := max (frameH₁ n NG H h₀) (frameProjHt n W NG H h₀)

/-- The height bound of both child bases (`ht_sectionBasis_le_poly`). -/
def frameSecHt (n W NG H h₀ : ℕ) : ℕ := 633 * frameM n W ^ 10 * (frameH₂ n W NG H h₀ + 1)

/-- The height bound of the elements of the label group (Lemma 8's (20)). -/
def frameIsoHt (n W h₀ : ℕ) : ℕ := answerGenHt W (frameQHt n h₀)

end Heights

/-! ### The bound of the frame -/

section Bound

/-- The Gram matrix of the label basis. -/
def frameGramBound (n W h₀ : ℕ) : ℕ := GramW.time n W (2 * h₀) + GramW.alloc n W (2 * h₀)

/-- Lemma 16 under the guard (the closed form `A₁ (2^w (…))^{e₁}` of the hypothesis) plus the guard
alone (`GuardW`, when the guard fails). -/
def frameBSBound (A₁ e₁ W NG H qH : ℕ) : ℕ :=
  A₁ * (2 ^ W * (W + NG + 2 * qH + 2 * H + 1)) ^ e₁ +
    (Lemma16W.GuardW.time W (2 * qH) (2 * H) NG + Lemma16W.GuardW.alloc W (2 * qH) (2 * H) NG + 100)

/-- The subspace `S` in source coordinates (`MapW` with `LinComb`, at most `W` vectors). -/
def frameLinBound (n W H hS : ℕ) : ℕ :=
  W * (W * (LinComb.time n W (2 * max H hS) (2 * max H hS) +
    LinComb.alloc n W (2 * max H hS) (2 * max H hS) + 20) + 50) + 40

/-- A section basis (`SectionBasisW`, instructions and cells) on at most `W` + `W` vectors of height
at most `H'`. -/
def frameSecBound (c n W H' : ℕ) : ℕ :=
  (citedPolyBound c (136 * (n + W + W + 1) ^ 12 * (H' + 1)) +
      citedPolyBound c (168 * (n + W + W + 1) ^ 16 * (H' + 1)) + SectionBasisW.polyTime n W W H') +
    (citedPolyBound c (136 * (n + W + W + 1) ^ 12 * (H' + 1)) +
      citedPolyBound c (168 * (n + W + W + 1) ^ 16 * (H' + 1)) + SectionBasisW.polyAlloc n W W H')

/-- A projection basis (`ProjBasisW`, instructions and cells). -/
def frameProjBound (c n W H' : ℕ) : ℕ :=
  (citedPolyBound c (136 * (n + W + W + 1) ^ 12 * (H' + 1)) + ProjBasisW.polyTime n W W H') +
    (citedPolyBound c (136 * (n + W + W + 1) ^ 12 * (H' + 1)) + ProjBasisW.polyAlloc n W W H')

/-- The bit bound of a restricted generator. -/
def frameRestrictHt (W Hg hs : ℕ) : ℕ := max hs (AsmBounds.asmActHt W (max Hg hs) Hg)

/-- One restricted generator (`RestrictElem`: `ActListW` on at most `n` vectors and `RelGLW`). -/
def frameRestrictElemBound (n W Hg hs : ℕ) : ℕ :=
  actListBound n W n Hg hs + RelGLW.time n n (2 * frameRestrictHt W Hg hs) +
    RelGLW.alloc n n (2 * frameRestrictHt W Hg hs) + 40

/-- The restriction of at most `NG` generators (`MapW` with `RestrictElem`). -/
def frameRestrictBound (n W NG Hg hs : ℕ) : ℕ :=
  NG * (NG * frameRestrictElemBound n W Hg hs + 50) + 40

/-- The inverses of at most `NR` transversal elements (`MapW` with `GLInvW`). -/
def frameInvBound (W NR hI : ℕ) : ℕ :=
  NR * (NR * (RadicalRemovalW.GLInvW.time W (2 * hI) + RadicalRemovalW.GLInvW.alloc W (2 * hI) + 20)
    + 50) + 40

/-- The integral basis of at most `A²` points (`SpanBasisW`, instructions and cells). -/
def frameSpanBound (c n A H : ℕ) : ℕ :=
  ShellStepBounds.spanTimeBound c n (A * A) H + ShellStepBounds.spanAllocBound c n (A * A) H

/-- **The uniform bound of the frame** (`FrameW`), for the [KB79] constant `c`, Lemma 16's closed
form `A₁ (2^w (…))^{e₁}`, dimension `n`, label dimension `W`, at most `A` labels and points per
piece, at most `NG` generators (and `cS (W + 1)^{cS} ≤ NG`), at most `NR` transversal elements,
heights `H` and Gram entries of height at most `b₀`. -/
def frameBound (c A₁ e₁ n W A NG NR H b₀ : ℕ) : ℕ :=
  (frameGramBound n W (max b₀ H) + frameBSBound A₁ e₁ W NG H (frameQHt n (max b₀ H)) +
      frameLinBound n W H (frameSHt n NG (max b₀ H)) +
      frameSecBound c n W (frameH₁ n NG H (max b₀ H)) +
      frameProjBound c n W (frameH₁ n NG H (max b₀ H)) +
      frameSecBound c n W (frameH₂ n W NG H (max b₀ H)) + 200) +
    2 * frameRestrictBound n W NG (max H (frameIsoHt n W (max b₀ H)))
      (frameSecHt n W NG H (max b₀ H)) +
    frameInvBound W NR (frameIsoHt n W (max b₀ H)) + frameSpanBound c n A H + 300

end Bound

/-! ### The frame at the uniform bounds -/

section Time

/-- The bits of the generators of a bounded instance (`Lemma16W.gensBits`): at most `2 B.H`. -/
private theorem frame_gensBits_le {B : AsmBounds.AsmBd} {T : AsmTab n n'}
    (hT : AsmBounds.AsmTabB B T) : Lemma16W.gensBits T.gens ≤ 2 * B.H :=
  PointFilterClosed.lmax_le_of fun a ha => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
    exact intMatBits_le_of_ht (hT.gens g hg)

/-- **Lemma 16's outputs at a bounded instance** (both cases of the guard): at most `NG`
generators of `H` and at most `NR` transversal elements, all with entries of height at most
`frameIsoHt`, and at most `W` vectors of `S` with entries of height at most `frameSHt`. -/
theorem frame_splitOut_bounds (h : CitedResults) {cS : ℕ} (hBS : AsmBounds.BSBounded h.BS cS)
    {G : Matrix (Fin n) (Fin n) ℚ} {b₀ : ℕ} (hG : ∀ i j, ht (G i j) ≤ b₀) {B : AsmBounds.AsmBd}
    (hNG : cS * (B.W + 1) ^ cS ≤ B.NG) (hNR : 2 ^ (h.BS.c * B.W) ≤ B.NR) {T : AsmTab n n'}
    (hT : AsmBounds.AsmTabB B T) :
    (T.splitOut h.BS G).1.length ≤ B.NG ∧
      (∀ g ∈ (T.splitOut h.BS G).1, ∀ i j,
        ht (g.1 i j : ℚ) ≤ frameIsoHt n B.W (max b₀ B.H)) ∧
      (T.splitOut h.BS G).2.1.length ≤ B.NR ∧
      (∀ t ∈ (T.splitOut h.BS G).2.1, ∀ i j,
        ht (t.1 i j : ℚ) ≤ frameIsoHt n B.W (max b₀ B.H)) ∧
      (T.splitOut h.BS G).2.2.length ≤ B.W ∧
      ∀ s ∈ (T.splitOut h.BS G).2.2, ∀ i, ht (s i) ≤ frameSHt n B.NG (max b₀ B.H) := by
  have hwW := hT.w_le
  have hG₀ : ∀ i j, ht (G i j) ≤ max b₀ B.H := fun i j => (hG i j).trans (le_max_left _ _)
  have hb₀ : ∀ i k, ht (T.basis i k) ≤ max b₀ B.H := fun i k =>
    (hT.basis i k).trans (le_max_right _ _)
  have hQ := frame_ht_labelGram_le (T := T) hG₀ hb₀
  have hso : T.splitOut h.BS G = h.BS.run (T.labelGram G) T.gens := rfl
  by_cases hg : bsGuard (T.labelGram G) T.gens
  · have hQPD := posDef_of_bsGuard hg
    have hiso := isQIsometry_of_bsGuard hg
    have hw2 : 2 ≤ T.w := hg.1
    obtain ⟨hH, hR, -, hRlen, -, -, -, hSlen⟩ := h.BS.spec (T.labelGram G) T.gens hQPD hiso hw2
    have hgl := hBS.gens_le (T.labelGram G) T.gens hQPD hiso hw2
    have hsh := hBS.ht_le (T.labelGram G) T.gens hQPD hiso hw2 hQ
    have hpow : cS * (T.w + 1) ^ cS ≤ cS * (B.W + 1) ^ cS :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have hiso' : ∀ g ∈ Subgroup.closure {x | x ∈ T.gens}, ∀ i j,
        ht (g.1 i j : ℚ) ≤ frameIsoHt n B.W (max b₀ B.H) := fun g hgm i j =>
      (frame_ht_mem_closure_le hQPD hQ hiso hgm i j).trans
        (Step5Heights.answerGenHt_mono hwW le_rfl)
    rw [hso]
    refine ⟨hgl.trans (hpow.trans hNG), fun g hgm => hiso' g (hH g hgm), ?_,
      fun t htm => hiso' t (hR t htm), by omega, fun s hs i => ?_⟩
    · refine hRlen.trans (le_trans ?_ hNR)
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hwW)
    · refine (hsh s hs i).trans ?_
      unfold frameSHt
      exact Nat.mul_le_mul_right _ (hpow.trans hNG)
  · have e : T.splitOut h.BS G = ([], [], []) := by
      rw [hso, h.BS_run, ite_eq_right hg]
    rw [e]
    refine ⟨Nat.zero_le _, fun g hgm => absurd hgm List.not_mem_nil, Nat.zero_le _,
      fun t htm => absurd htm List.not_mem_nil, Nat.zero_le _,
      fun s hs => absurd hs List.not_mem_nil⟩

/-- **Lemma 16 at a bounded instance**: the balanced split code costs at most `frameBSBound`
(under the guard by the closed form `hBT`, otherwise only its guard). -/
theorem frame_bsTime_le (h : CitedResults)
    (SC : Lemma16W.StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) {A₁ e₁ : ℕ}
    (hBT : ∀ (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)),
      Q.PosDef → (∀ s ∈ S, IsQIsometry Q s) →
      (h.bsCodeOfStep SC).time w Q S ≤
        A₁ * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e₁)
    (w : ℕ) {G : Matrix (Fin n) (Fin n) ℚ} {b₀ : ℕ} (hG : ∀ i j, ht (G i j) ≤ b₀)
    {B : AsmBounds.AsmBd} {T : AsmTab n n'} (hT : AsmBounds.AsmTabB B T) :
    (h.bsCodeOfStep SC).time w (T.labelGram G) T.gens ≤
      frameBSBound A₁ e₁ B.W B.NG B.H (frameQHt n (max b₀ B.H)) := by
  have hwW := hT.w_le
  have hG₀ : ∀ i j, ht (G i j) ≤ max b₀ B.H := fun i j => (hG i j).trans (le_max_left _ _)
  have hb₀ : ∀ i k, ht (T.basis i k) ≤ max b₀ B.H := fun i k =>
    (hT.basis i k).trans (le_max_right _ _)
  have hQ := frame_ht_labelGram_le (T := T) hG₀ hb₀
  have hmb : matBits (T.labelGram G) ≤ 2 * frameQHt n (max b₀ B.H) :=
    PointFilterClosed.matBits_le_of_ht hQ
  have hgb := frame_gensBits_le hT
  by_cases hg : bsGuard (T.labelGram G) T.gens
  · have h₁ := hBT w (T.labelGram G) T.gens (posDef_of_bsGuard hg) (isQIsometry_of_bsGuard hg)
    have h₂ : A₁ * (2 ^ T.w * (T.w + T.gens.length + matBits (T.labelGram G) +
        Lemma16W.gensBits T.gens + 1)) ^ e₁ ≤
        A₁ * (2 ^ B.W * (B.W + B.NG + 2 * frameQHt n (max b₀ B.H) + 2 * B.H + 1)) ^ e₁ := by
      have hpow : 2 ^ T.w ≤ 2 ^ B.W := Nat.pow_le_pow_right (by norm_num) hwW
      have hsum : T.w + T.gens.length + matBits (T.labelGram G) + Lemma16W.gensBits T.gens + 1 ≤
          B.W + B.NG + 2 * frameQHt n (max b₀ B.H) + 2 * B.H + 1 := by
        have := hT.gens_len
        omega
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul hpow hsum) _)
    unfold frameBSBound
    omega
  · have e : (h.bsCodeOfStep SC).time w (T.labelGram G) T.gens =
        Lemma16W.GuardW.time T.w (matBits (T.labelGram G)) (Lemma16W.gensBits T.gens)
          T.gens.length + Lemma16W.GuardW.alloc T.w (matBits (T.labelGram G))
          (Lemma16W.gensBits T.gens) T.gens.length + 100 := by
      show Lemma16W.Lemma16CodeW.time h.lemma10Codes SC (Lemma16W.termCode h.MC) w
        (T.labelGram G) T.gens = _
      unfold Lemma16W.Lemma16CodeW.time
      rw [ite_eq_right hg]
    rw [e]
    have h₁ := Lemma16W.GuardW.time_mono hwW hmb hgb hT.gens_len
    have h₂ := Lemma16W.GuardW.alloc_mono hwW hmb hgb hT.gens_len
    unfold frameBSBound
    omega

/-- **A section basis at the uniform bound**: the [KB79] contract bound at the height argument
`H₀` and its monotonicity up to `H'` (`CallSizes.sectionBasis_time_le`). -/
private theorem frame_sec_le {O : SquareHNFOracle} (CH : SquareHNFCode O)
    {G : Matrix (Fin n) (Fin n) ℚ} {Bs Ws : List (Vec n)} {W H₀ H' : ℕ} (hBl : Bs.length ≤ W)
    (hWl : Ws.length ≤ W) (hG : ∀ i j, ht (G i j) ≤ H₀) (hB : ∀ b ∈ Bs, ∀ j, ht (b j) ≤ H₀)
    (hWs : ∀ v ∈ Ws, ∀ j, ht (v j) ≤ H₀) (hH : H₀ ≤ H') :
    SectionBasisW.time CH G Bs Ws H₀ + SectionBasisW.alloc CH G Bs Ws H₀ ≤
      frameSecBound CH.c n W H' := by
  have h₁ := CallSizes.sectionBasis_time_le CH hBl hWl hG hB hWs
  have h₂ := CallSizes.sectionBasis_alloc_le CH hBl hWl hG hB hWs
  have m₁ : citedPolyBound CH.c (136 * (n + W + W + 1) ^ 12 * (H₀ + 1)) ≤
      citedPolyBound CH.c (136 * (n + W + W + 1) ^ 12 * (H' + 1)) := by gcongr
  have m₂ : citedPolyBound CH.c (168 * (n + W + W + 1) ^ 16 * (H₀ + 1)) ≤
      citedPolyBound CH.c (168 * (n + W + W + 1) ^ 16 * (H' + 1)) := by gcongr
  have m₃ := SectionBasisW.polyTime_mono (le_refl n) hBl hWl hH
  have m₄ := SectionBasisW.polyAlloc_mono (le_refl n) hBl hWl hH
  unfold frameSecBound
  omega

/-- **A projection basis at the uniform bound** (`CallSizes.projBasis_time_le`). -/
private theorem frame_proj_le {O : SquareHNFOracle} (CH : SquareHNFCode O)
    {G : Matrix (Fin n) (Fin n) ℚ} {Bs Ws : List (Vec n)} {W H₀ H' : ℕ} (hBl : Bs.length ≤ W)
    (hWl : Ws.length ≤ W) (hG : ∀ i j, ht (G i j) ≤ H₀) (hB : ∀ b ∈ Bs, ∀ j, ht (b j) ≤ H₀)
    (hWs : ∀ v ∈ Ws, ∀ j, ht (v j) ≤ H₀) (hH : H₀ ≤ H') :
    ProjBasisW.time CH G Bs Ws H₀ + ProjBasisW.alloc CH G Bs Ws H₀ ≤
      frameProjBound CH.c n W H' := by
  have h₁ := CallSizes.projBasis_time_le CH hBl hWl hG hB hWs
  have h₂ := CallSizes.projBasis_alloc_le CH hBl hWl hG hB hWs
  have m₁ : citedPolyBound CH.c (136 * (n + W + W + 1) ^ 12 * (H₀ + 1)) ≤
      citedPolyBound CH.c (136 * (n + W + W + 1) ^ 12 * (H' + 1)) := by gcongr
  have m₃ := ProjBasisW.polyTime_mono (le_refl n) hBl hWl hH
  have m₄ := ProjBasisW.polyAlloc_mono (le_refl n) hBl hWl hH
  unfold frameProjBound
  omega

/-- The height argument `htB` of the frame's [KB79] calls bounds the heights of its data. -/
private theorem frame_le_htB {G : Matrix (Fin n) (Fin n) ℚ} {T : AsmTab n n'} {Ws : List (Vec n)} :
    (∀ i j, ht (G i j) ≤ AsmPhaseW.FrameSplitW.htB G T Ws) ∧
      (∀ b ∈ List.ofFn T.basis, ∀ j, ht (b j) ≤ AsmPhaseW.FrameSplitW.htB G T Ws) ∧
      ∀ v ∈ Ws, ∀ j, ht (v j) ≤ AsmPhaseW.FrameSplitW.htB G T Ws := by
  refine ⟨fun i j => (AsmPhaseW.ht_le_matHt G i j).trans (le_max_left _ _),
    fun b hb j => ?_, fun v hv j => ?_⟩
  · exact (AsmPhaseW.ht_le_listHt hb j).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (AsmPhaseW.ht_le_listHt hv j).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The height argument `htB` from bounds on the data. -/
private theorem frame_htB_le {G : Matrix (Fin n) (Fin n) ℚ} {T : AsmTab n n'} {Ws : List (Vec n)}
    {H' : ℕ} (hG : ∀ i j, ht (G i j) ≤ H') (hB : ∀ i k, ht (T.basis i k) ≤ H')
    (hWs : ∀ v ∈ Ws, ∀ j, ht (v j) ≤ H') : AsmPhaseW.FrameSplitW.htB G T Ws ≤ H' := by
  refine max_le (matHt_le_of_ht hG)
    (max_le (listHt_le_of_ht fun b hb j => ?_) (listHt_le_of_ht hWs))
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
  exact hB i j

/-- **The frame at the uniform bounds** (`FrameW.time`, Level W): for the cited results `h`, a step
code `SC` whose balanced split code meets the closed form `hBT` on positive definite Gram matrices
with isometric generators, Lemma 16's bounds `BSBounded h.BS cS`, Gram entries of height at most
`b₀`, a bound `B` with `B.W ≤ n`, `cS (B.W + 1)^{cS} ≤ B.NG`, `2^{c B.W} ≤ B.NR` (`c = h.BS.c`)
and a bounded instance, the frame costs at most `frameBound h.CH.c A₁ e₁ n B.W B.A B.NG B.NR B.H b₀`
at every word size `w` (its costs are stated at bit lengths only). -/
theorem frameTime_le (h : CitedResults)
    (SC : Lemma16W.StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) {cS A₁ e₁ : ℕ}
    (hBS : AsmBounds.BSBounded h.BS cS)
    (hBT : ∀ (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)),
      Q.PosDef → (∀ s ∈ S, IsQIsometry Q s) →
      (h.bsCodeOfStep SC).time w Q S ≤
        A₁ * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e₁)
    (w : ℕ) {G : Matrix (Fin n) (Fin n) ℚ} {b₀ : ℕ} (hG : ∀ i j, ht (G i j) ≤ b₀)
    {B : AsmBounds.AsmBd} (hWn : B.W ≤ n) (hNG : cS * (B.W + 1) ^ cS ≤ B.NG)
    (hNR : 2 ^ (h.BS.c * B.W) ≤ B.NR) {T : AsmTab n n'} (hT : AsmBounds.AsmTabB B T) :
    (h.phases SC).frame.time w G T ≤ frameBound h.CH.c A₁ e₁ n B.W B.A B.NG B.NR B.H b₀ := by
  have hwW := hT.w_le
  have hwn : T.w ≤ n := hwW.trans hWn
  have hb : ∀ i k, ht (T.basis i k) ≤ B.H := fun i k => hT.basis i k
  have hG₀ : ∀ i j, ht (G i j) ≤ max b₀ B.H := fun i j => (hG i j).trans (le_max_left _ _)
  have hb₀ : ∀ i k, ht (T.basis i k) ≤ max b₀ B.H := fun i k => (hb i k).trans (le_max_right _ _)
  obtain ⟨hHl, hHh, hRl, hRh, hSl, hSh⟩ := frame_splitOut_bounds h hBS hG hNG hNR hT
  show AsmPhaseW.FrameW.time h.CH (h.bsCodeOfStep SC) w G T ≤ _
  unfold AsmPhaseW.FrameW.time AsmPhaseW.FrameSplitW.time frameBound
  -- abbreviations of the data
  set S := (T.splitOut h.BS G).2.2 with hSdef
  set W1 := AsmPhaseW.FrameSplitW.w1 h.BS G T with hW1def
  set P1 := AsmPhaseW.FrameSplitW.p1 h.BS (LatticeCoW.hermiteOf h.O) G T with hP1def
  have hW1len : W1.length ≤ B.W := by
    show (T.splitW₁ S).length ≤ B.W
    unfold AsmTab.splitW₁
    rw [List.length_map]
    exact hSl
  have hW1h : ∀ v ∈ W1, ∀ k, ht (v k) ≤ frameW1Ht n B.NG B.H (max b₀ B.H) :=
    AsmBounds.ht_splitW₁_le hwn hSh hb
  have hBlen : (List.ofFn T.basis).length ≤ B.W := by rw [List.length_ofFn]; exact hwW
  have hP1len : P1.length ≤ B.W := (length_projBasis_le' _ _ _).trans hBlen
  -- heights of the data of the child bases
  have hH₁G : ∀ i j, ht (G i j) ≤ frameH₁ n B.NG B.H (max b₀ B.H) := fun i j =>
    (hG₀ i j).trans (le_max_left _ _)
  have hH₁B : ∀ b ∈ List.ofFn T.basis, ∀ j, ht (b j) ≤ frameH₁ n B.NG B.H (max b₀ B.H) := by
    intro b hbm j
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hbm
    exact (hb₀ i j).trans (le_max_left _ _)
  have hH₁W : ∀ v ∈ W1, ∀ j, ht (v j) ≤ frameH₁ n B.NG B.H (max b₀ B.H) := fun v hv j =>
    (hW1h v hv j).trans (le_max_right _ _)
  have hm : n * n ≤ frameM n B.W := Nat.le_add_right _ _
  have hmB : (List.ofFn T.basis).length * n ≤ frameM n B.W :=
    (Nat.mul_le_mul_right n hBlen).trans (Nat.le_add_left _ _)
  have hmW : W1.length * n ≤ frameM n B.W :=
    (Nat.mul_le_mul_right n hW1len).trans (Nat.le_add_left _ _)
  have hmP : P1.length * n ≤ frameM n B.W :=
    (Nat.mul_le_mul_right n hP1len).trans (Nat.le_add_left _ _)
  have hP1h : ∀ v ∈ P1, ∀ j, ht (v j) ≤ frameProjHt n B.W B.NG B.H (max b₀ B.H) := fun v hv j =>
    ht_projBasis_le_poly (SquareHNFOracle.toHNFOracle h.O) hm hmB hmW hH₁G hH₁B hH₁W hv j
  have hH₂G : ∀ i j, ht (G i j) ≤ frameH₂ n B.W B.NG B.H (max b₀ B.H) := fun i j =>
    (hH₁G i j).trans (le_max_left _ _)
  have hH₂B : ∀ b ∈ List.ofFn T.basis, ∀ j, ht (b j) ≤ frameH₂ n B.W B.NG B.H (max b₀ B.H) :=
    fun b hb j => (hH₁B b hb j).trans (le_max_left _ _)
  have hH₂P : ∀ v ∈ P1, ∀ j, ht (v j) ≤ frameH₂ n B.W B.NG B.H (max b₀ B.H) := fun v hv j =>
    (hP1h v hv j).trans (le_max_right _ _)
  have hB₁h : ∀ v ∈ T.splitB₁ h.BS (LatticeCoW.hermiteOf h.O) G, ∀ j,
      ht (v j) ≤ frameSecHt n B.W B.NG B.H (max b₀ B.H) := by
    intro v hv j
    refine (ht_sectionBasis_le_poly (SquareHNFOracle.toHNFOracle h.O) hm hmB hmW hH₁G hH₁B hH₁W
      hv j).trans ?_
    unfold frameSecHt
    have : frameH₁ n B.NG B.H (max b₀ B.H) ≤ frameH₂ n B.W B.NG B.H (max b₀ B.H) :=
      le_max_left _ _
    gcongr
  have hB₂h : ∀ v ∈ T.splitB₂ h.BS (LatticeCoW.hermiteOf h.O) G, ∀ j,
      ht (v j) ≤ frameSecHt n B.W B.NG B.H (max b₀ B.H) := fun v hv j =>
    ht_sectionBasis_le_poly (SquareHNFOracle.toHNFOracle h.O) hm hmB hmP hH₂G hH₂B hH₂P hv j
  have hB₁l : (T.splitB₁ h.BS (LatticeCoW.hermiteOf h.O) G).length ≤ n :=
    AsmBounds.length_spanBasis_le_dim _ _
  have hB₂l : (T.splitB₂ h.BS (LatticeCoW.hermiteOf h.O) G).length ≤ n :=
    AsmBounds.length_spanBasis_le_dim _ _
  -- (1) the Gram matrix of the label basis
  have hgram : GramW.time n T.labelCoset.d (AsmPhaseW.FrameSplitW.gramB G T) +
      GramW.alloc n T.labelCoset.d (AsmPhaseW.FrameSplitW.gramB G T) ≤
      frameGramBound n B.W (max b₀ B.H) := by
    have hgB : AsmPhaseW.FrameSplitW.gramB G T ≤ 2 * max b₀ B.H :=
      max_le (PointFilterClosed.matBits_le_of_ht hG₀) (PointFilterClosed.famBits_le_of_ht hb₀)
    have h₁ := GramW.time_mono (le_refl n) hwW hgB
    have h₂ := GramW.alloc_mono (le_refl n) hwW hgB
    unfold frameGramBound
    exact Nat.add_le_add h₁ h₂
  -- (2) Lemma 16
  have hbs := frame_bsTime_le h SC hBT w hG hT
  -- (3) the subspace in source coordinates
  have hlin : AsmPhaseW.MapW.time (AsmPhaseW.linCombCode n T.w) w T.basis S ≤
      frameLinBound n B.W B.H (frameSHt n B.NG (max b₀ B.H)) := by
    refine (mapTime_le (AsmPhaseW.linCombCode n T.w) w T.basis hSl fun s hs => ?_).trans le_rfl
    show AsmPhaseW.LinCombElem.time T.basis s ≤ _
    have hbits : AsmPhaseW.LinCombElem.bits T.basis s ≤
        2 * max B.H (frameSHt n B.NG (max b₀ B.H)) :=
      max_le ((PointFilterClosed.famBits_le_of_ht hb).trans
          (Nat.mul_le_mul_left 2 (le_max_left _ _)))
        ((vecBits_le_of_ht (hSh s hs)).trans (Nat.mul_le_mul_left 2 (le_max_right _ _)))
    have h₁ := LinComb.time_mono (le_refl n) hwW hbits hbits
    have h₂ := LinComb.alloc_mono (le_refl n) hwW hbits hbits
    unfold AsmPhaseW.LinCombElem.time
    omega
  -- (4)-(6) the child bases
  obtain ⟨hhG₁, hhB₁, hhW₁⟩ := frame_le_htB (G := G) (T := T) (Ws := W1)
  have hsec1 := frame_sec_le h.CH hBlen hW1len hhG₁ hhB₁ hhW₁
    (frame_htB_le hH₁G (fun i k => (hb₀ i k).trans (le_max_left _ _)) hH₁W)
  have hproj := frame_proj_le h.CH hBlen hW1len hhG₁ hhB₁ hhW₁
    (frame_htB_le hH₁G (fun i k => (hb₀ i k).trans (le_max_left _ _)) hH₁W)
  obtain ⟨hhG₂, hhB₂, hhP₂⟩ := frame_le_htB (G := G) (T := T) (Ws := P1)
  have hsec2 := frame_sec_le h.CH hBlen hP1len hhG₂ hhB₂ hhP₂
    (frame_htB_le hH₂G (fun i k => ((hb₀ i k).trans (le_max_left _ _)).trans (le_max_left _ _))
      hH₂P)
  -- (7) the restricted generators
  have hres : ∀ (Bc : List (Vec n)), Bc.length ≤ n →
      (∀ v ∈ Bc, ∀ j, ht (v j) ≤ frameSecHt n B.W B.NG B.H (max b₀ B.H)) →
      AsmPhaseW.MapW.time (AsmPhaseW.restrictCode n T.w Bc.length) w (T.basis, Bc.get)
        (T.splitOut h.BS G).1 ≤
        frameRestrictBound n B.W B.NG (max B.H (frameIsoHt n B.W (max b₀ B.H)))
          (frameSecHt n B.W B.NG B.H (max b₀ B.H)) := by
    intro Bc hBcl hBch
    refine mapTime_le (AsmPhaseW.restrictCode n T.w Bc.length) w (T.basis, Bc.get) hHl
      fun g hg => ?_
    show AsmPhaseW.RestrictElem.time (T.basis, Bc.get) g ≤ _
    set Hg := max B.H (frameIsoHt n B.W (max b₀ B.H)) with hHg
    set hs := frameSecHt n B.W B.NG B.H (max b₀ B.H) with hhs
    have hbg : ∀ i k, ht (T.basis i k) ≤ Hg := fun i k => (hb i k).trans (le_max_left _ _)
    have hgg : ∀ i j, ht (g.1 i j : ℚ) ≤ Hg := fun i j => (hHh g hg i j).trans (le_max_right _ _)
    have hL : ∀ v ∈ List.ofFn Bc.get, ∀ k, ht (v k) ≤ hs := by
      intro v hv k
      rw [List.ofFn_get] at hv
      exact hBch v hv k
    have hLl : (List.ofFn Bc.get).length ≤ n := by rw [List.length_ofFn]; exact hBcl
    have h₁ := actListTime_le hwW hbg hgg hLl hL
    have hbits : AsmPhaseW.RestrictElem.bits (T.basis, Bc.get) g ≤
        2 * frameRestrictHt B.W Hg hs := by
      unfold AsmPhaseW.RestrictElem.bits frameRestrictHt
      refine max_le ?_ ?_
      · exact (PointFilterClosed.famBits_le_of_ht fun i j => hBch _ (List.get_mem Bc i) j).trans
          (Nat.mul_le_mul_left 2 (le_max_left _ _))
      · refine (PointFilterClosed.famBits_le_of_ht fun i j => ?_).trans
          (Nat.mul_le_mul_left 2 (le_max_right _ _))
        exact ht_actF_le hwW hbg hgg (fun k => hBch _ (List.get_mem Bc i) k) j
    have h₂ := RelGLW.time_mono (le_refl n) hBcl hbits
    have h₃ := RelGLW.alloc_mono (le_refl n) hBcl hbits
    show AsmPhaseW.ActListW.time T.basis g (List.ofFn Bc.get) +
        RelGLW.time n Bc.length (AsmPhaseW.RestrictElem.bits (T.basis, Bc.get) g) +
        RelGLW.alloc n Bc.length (AsmPhaseW.RestrictElem.bits (T.basis, Bc.get) g) + 40 ≤ _
    unfold frameRestrictElemBound
    omega
  have hres1 := hres _ hB₁l hB₁h
  have hres2 := hres _ hB₂l hB₂h
  -- (8) the inverses of the transversal
  have hinv : AsmPhaseW.MapW.time (AsmPhaseW.glInvCode T.w) w () (T.splitOut h.BS G).2.1 ≤
      frameInvBound B.W B.NR (frameIsoHt n B.W (max b₀ B.H)) := by
    refine mapTime_le (AsmPhaseW.glInvCode T.w) w () hRl fun t ht' => ?_
    show AsmPhaseW.GLInvElem.time t ≤ _
    have hbits : intMatBits (t : Matrix (Fin T.w) (Fin T.w) ℤ) ≤
        2 * frameIsoHt n B.W (max b₀ B.H) := intMatBits_le_of_ht (hRh t ht')
    have h₁ := RadicalRemovalW.GLInvW.time_mono hwW hbits
    have h₂ := RadicalRemovalW.GLInvW.alloc_mono hwW hbits
    unfold AsmPhaseW.GLInvElem.time
    omega
  -- (9) the integral basis of the points
  obtain ⟨hptl, hpth⟩ := frame_pts_bounds hT
  have hspan : SpanBasisW.time h.CH T.pts + SpanBasisW.alloc h.CH T.pts ≤
      frameSpanBound h.CH.c n B.A B.H := by
    have h₁ := ShellStepBounds.spanTime_le_bound h.CH hptl fun x hx j => hpth x hx j
    have h₂ := ShellStepBounds.spanAlloc_le_bound h.CH hptl fun x hx j => hpth x hx j
    unfold frameSpanBound
    omega
  omega

end Time

/-! ### Growth -/

section Growth

variable {α : Type*} {sz : SizeFun α}

/-- The guard of Lemma 16 (`GuardW`, instructions and cells) is polynomial. -/
private theorem frameGuard_polyB {k b g s : α → ℕ} (hk : PolyB sz k) (hb : PolyB sz b)
    (hg : PolyB sz g) (hs : PolyB sz s) :
    PolyB sz (fun x => Lemma16W.GuardW.time (k x) (b x) (g x) (s x) +
      Lemma16W.GuardW.alloc (k x) (b x) (g x) (s x)) := by
  unfold Lemma16W.GuardW.time Lemma16W.GuardW.alloc Lemma16W.GuardW.symTime Lemma16W.TransW.time
    Lemma16W.TransW.alloc Lemma16W.PosDefW.time Lemma16W.PosDefW.alloc Lemma16W.PosDefW.stageTime
    Lemma16W.PosDefW.stageAlloc Lemma16W.PosDefW.pdBits
  fun_prop

/-- The heights of the frame are polynomial. -/
private theorem frameHts_polyB {n W NG H b₀ : α → ℕ} (hn : PolyB sz n) (hW : PolyB sz W)
    (hNG : PolyB sz NG) (hH : PolyB sz H) (hb₀ : PolyB sz b₀) :
    PolyB sz (fun x => frameQHt (n x) (max (b₀ x) (H x))) ∧
      PolyB sz (fun x => frameSHt (n x) (NG x) (max (b₀ x) (H x))) ∧
      PolyB sz (fun x => frameH₁ (n x) (NG x) (H x) (max (b₀ x) (H x))) ∧
      PolyB sz (fun x => frameH₂ (n x) (W x) (NG x) (H x) (max (b₀ x) (H x))) ∧
      PolyB sz (fun x => frameSecHt (n x) (W x) (NG x) (H x) (max (b₀ x) (H x))) ∧
      PolyB sz (fun x => frameIsoHt (n x) (W x) (max (b₀ x) (H x))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold frameQHt
    fun_prop
  · unfold frameSHt frameQHt
    fun_prop
  · unfold frameH₁ frameW1Ht frameSHt frameQHt
    fun_prop
  · unfold frameH₂ frameProjHt frameH₁ frameW1Ht frameSHt frameQHt frameM
    fun_prop
  · unfold frameSecHt frameH₂ frameProjHt frameH₁ frameW1Ht frameSHt frameQHt frameM
    fun_prop
  · unfold frameIsoHt answerGenHt frameQHt
    fun_prop

/-- **The frame bound is polynomial** (`PolyB`) for fixed `c`, `A₁`, `e₁`, a `LogB` label
dimension `W` (in `2^W`, Lemma 16's `2^{O(w)}`) and `PolyB` dimension, counts and heights. -/
theorem frameBound_polyB (c A₁ e₁ : ℕ) {n W A NG NR H b₀ : α → ℕ} (hn : PolyB sz n)
    (hW : LogB sz W) (hA : PolyB sz A) (hNG : PolyB sz NG) (hNR : PolyB sz NR) (hH : PolyB sz H)
    (hb₀ : PolyB sz b₀) :
    PolyB sz (fun x => frameBound c A₁ e₁ (n x) (W x) (A x) (NG x) (NR x) (H x) (b₀ x)) := by
  have hW' := hW.polyB
  obtain ⟨hq, hS, h₁, h₂, hs, hI⟩ := frameHts_polyB hn hW' hNG hH hb₀
  have hg := frameGuard_polyB hW' (PolyB.mul (PolyB.const 2) hq) (PolyB.mul (PolyB.const 2) hH) hNG
  have hHg : PolyB sz (fun x => max (H x) (frameIsoHt (n x) (W x) (max (b₀ x) (H x)))) :=
    PolyB.max hH hI
  have hact := nodeActListBound_polyB hn hW' hn hHg hs
  have hR : PolyB sz (fun x => frameRestrictHt (W x)
      (max (H x) (frameIsoHt (n x) (W x) (max (b₀ x) (H x))))
      (frameSecHt (n x) (W x) (NG x) (H x) (max (b₀ x) (H x)))) := by
    unfold frameRestrictHt AsmBounds.asmActHt AsmBounds.asmCoordHt
    fun_prop
  unfold frameBound frameGramBound frameBSBound frameLinBound frameSecBound frameProjBound
    frameRestrictBound frameRestrictElemBound frameInvBound frameSpanBound
  fun_prop

/-- The frame bound at the uniform bounds is polynomial on the closed-form domain. -/
theorem framePhaseBound_polyB (c A₁ e₁ : ℕ) :
    PolyB mergeDomSize (fun x : AsmBounds.AsmBd × ℕ × ℕ × ℕ =>
      frameBound c A₁ e₁ x.2.1 x.1.W x.1.A x.1.NG x.1.NR x.1.H x.2.2.2) :=
  frameBound_polyB c A₁ e₁ mergeDom_n_logB.polyB mergeDom_W_logB mergeDom_A_polyB
    mergeDom_NG_polyB mergeDom_NR_polyB mergeDom_H_polyB mergeDom_b₀_polyB

end Growth

/-! ### The frame phase of the final theorem -/

section Phase

/-- **The frame phase of the final theorem** (`(h.phases SC).frame = frameCodeOf h.CH
(h.bsCodeOfStep SC)`), relative to Lemma 16's time: if the balanced split code `h.bsCodeOfStep SC`
costs at most `A₁ (2^d (d + |S| + matBits Q + gensBits S + 1))^{e₁}` on every positive definite
Gram matrix `Q` of size `d` with isometric generators `S` (`hBT`, the form the Lemma 16 time
analysis delivers), then for Lemma 16's bounds `BSBounded h.BS cS`, at the uniform bounds
`B = FinalCompose.asmBdOf h cS a` of an instance `a`, for every word size `w ≥ 2` and every
instance `T` meeting `AsmTabB B T` with `2 ≤ T.w`, the time is at most
`A (asmBdSize n n' b₀ B + 1)^e` (`b₀ = a.entryHt`). This is the frame bound `BF` of
`compactLatticeIsomorphismTheorem_of_phases_poly`. When the guard of Lemma 16 fails at `T` (label
Gram matrix not positive definite, or a generator not an isometry), the code costs only its guard,
which is bounded here without `hBT`. -/
theorem frame_le_asmBdSize (h : CitedResults)
    (SC : Lemma16W.StepCode h.MO h.FO h.P16 h.O15 h.O11 h.O6 h.OL) (cS : ℕ)
    (hBS : AsmBounds.BSBounded h.BS cS)
    (hBT : ∃ A e : ℕ, ∀ (w : ℕ) {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℚ) (S : List (GL (Fin d) ℤ)),
      Q.PosDef → (∀ s ∈ S, IsQIsometry Q s) →
      (h.bsCodeOfStep SC).time w Q S ≤
        A * (2 ^ d * (d + S.length + matBits Q + Lemma16W.gensBits S + 1)) ^ e) :
    ∃ A e : ℕ, ∀ (a : Instance), a.G.PosDef → ∀ (w : ℕ), 2 ≤ w →
      ∀ T : AsmTab a.n a.n', AsmBounds.AsmTabB (FinalCompose.asmBdOf h cS a) T → 2 ≤ T.w →
        (h.phases SC).frame.time w a.G T ≤
          A * (SingleExponentialLIP.AsmBounds.asmBdSize a.n a.n' a.entryHt
            (FinalCompose.asmBdOf h cS a) + 1) ^ e := by
  obtain ⟨A₁, e₁, hA₁⟩ := hBT
  obtain ⟨A, e, hAe⟩ := mergeDom_le_asmBdSize (framePhaseBound_polyB h.CH.c A₁ e₁)
  refine ⟨A, e, fun a _ w _ T hT _ => ?_⟩
  have hWn : (FinalCompose.asmBdOf h cS a).W ≤ a.n := le_rfl
  have hNG :
      cS * ((FinalCompose.asmBdOf h cS a).W + 1) ^ cS ≤ (FinalCompose.asmBdOf h cS a).NG := by
    show cS * (a.n + 1) ^ cS ≤ 2 * (a.n * a.n) + cS * (a.n + 1) ^ cS
    omega
  have hNR : 2 ^ (h.BS.c * (FinalCompose.asmBdOf h cS a).W) ≤ (FinalCompose.asmBdOf h cS a).NR :=
    le_rfl
  exact (frameTime_le h SC hBS hA₁ w a.ht_G_le_entryHt hWn hNG hNR hT).trans
    (hAe (FinalCompose.asmBdOf h cS a) a.n a.n' a.entryHt)

end Phase

end SingleExponentialLIP.WordRAM.AsmPhaseTimes
