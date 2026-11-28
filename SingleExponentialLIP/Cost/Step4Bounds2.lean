import SingleExponentialLIP.Cost.Step4Bounds
import SingleExponentialLIP.Cost.ShellStepBounds2
import SingleExponentialLIP.WordRAM.Machine.Step4Co5

/-!
# Uniform bounds for the transitions of Step 4 (Lemma 18, Corollary 2, Theorem 3)

`Cost/ShellStepBounds2.lean` bounds the shell transitions of the driver of Algorithm 1.1 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* given the hypotheses
`SubTimeLe S VO GO w B4 B5` on the start and resume times of the codes `S.T4`, `S.T5` of Steps 4
and 5 at the states of the executed recursion. This module proves the two Step 4 fields `start4`
and `resume4` for the Step 4 code `Step4CoW.coRepTransitionCode G G' K` (`Machine/Step4Co5.lean`;
§3.3, "One lattice call and its fibers", with Lemma 18 and Corollary 2), with an explicit bound
`B4 = step4Bound …`, at the uniform heights of Lemma 20 (`Cost/ShellStepBounds.lean`,
`Cost/Step4Bounds.lean`).

## The costs

`Step4CoW.startTime` (the frame: the integral bases of `ℤX`, `ℤX'`, the small sides `smallCost`, the
labels and pieces `sideCost`; the integral bases of the label lattices), and `Step4CoW.resumeTime`:
after the label lattice request `labelTime` (the singleton records of the labels, the point filter
`K.P.time` and, on success, the table loop `advTime` from the first label pair), after a shell
request `postTime` (`postCost`: the extension by the centers, then `advTime`). The table loop
charges per label pair `pairCost` (the tests of `R_D`) and either `reqCost` (the shell request) or
`60` (an empty row); at its end `finTime`: `ChainToArray`, the relabeled target labels `bwdCost`,
the assembly `K.A.time` (Lemma 18) and the rebase `rebCostL` of its answer.

## Hypotheses

* The point filter of the label coset: `WordRAM.ShellStepBounds.ShellPointFilterTimeLe` (the
  hypothesis of Step 3, `PointFilterTimeLeAll.shell`): its arguments in Step 4 (the answer of the
  label lattice call and the singleton records of the labels) meet the same size and height
  conditions (`Step4Bounds.step4Label_facts`, `Step4ReqFacts.htY`).
* The assembly: **`AsmTimeLe K w … BA`**: `K.A.time w G G' d T ≤ BA` at the instances `(d, T)` of
  Lemma 18 that occur (`Step4Bounds.Step4AsmOccurs`; their sizes and heights are
  `Step4Bounds.step4TabFacts_of_occurs`).

## Main definitions and results (namespace `WordRAM.Step4Bounds`)

* Component bounds: `sideBound`, `startBound`, `pairBound`, `reqBound`, `postBound`, `bwdBound`,
  `rebLBound`, `finBound`, `advBound`, `labelBound`, and **`step4Bound cH n n' H FH AH PB BA`**
  (the sum of the bounds of all transitions; linear in `PB` and `BA`, `step4Bound_eq_add`), used at
  `H = shellHt`, `FH = filterHt`, `AH = asmHt`.
* `startTime_le`, `advTime_le` (the table loop, by induction over the remaining pairs, with the rows
  of the completed table), `finTime_le`, `resumeTime_le`.
* **`start4_le`**, **`resume4_le`**: exactly the fields `start4`, `resume4` of `SubTimeLe` for
  `Step4CoW.coRepTransitionCode G G' K`; `subTimeLe_of_step4` assembles `SubTimeLe` from them and
  the two Step 5 fields.

## Notes

* The number of label pairs is `|Y| |Y'| ≤ (blockA n)²` (`Step4ReqFacts.labels_length`); the table
  loop of one transition visits at most all of them.
* `finTime` is charged only at the completed table of the executed run (`step4Tbl`), whose rows are
  the answers of the executed fiber calls (`Step4Bounds.suspensions_step4Co`), so `AsmTimeLe` is
  needed only at the instances of `Step4AsmOccurs`.
* Closed forms (polynomial bounds of the library cost functions) are not treated here.
-/

namespace SingleExponentialLIP.WordRAM.Step4Bounds

open Cslib.WordRAM Algorithm SingleExponentialLIP.Step4Bounds
open SingleExponentialLIP.ShellStepBounds (shellHt filterHt answerHt)
open SingleExponentialLIP.WordRAM.ShellStepBounds (spanTimeBound spanAllocBound spanCost_le_bound
  projCost_le ShellPointFilterTimeLe SubTimeLe)

/-! ### Monotonicity of the cost functions local to Step 4 -/

private theorem projFList_time_mono {a a₂ k k₂ r r₂ β β₂ ℓ ℓ₂ : ℕ} (ha : a ≤ a₂) (hk : k ≤ k₂)
    (hr : r ≤ r₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) :
    Step4CoW.ProjFListW.time a k r β ℓ ≤ Step4CoW.ProjFListW.time a₂ k₂ r₂ β₂ ℓ₂ := by
  unfold Step4CoW.ProjFListW.time
  gcongr

private theorem projFList_alloc_mono {a a₂ k k₂ r r₂ β β₂ ℓ ℓ₂ : ℕ} (ha : a ≤ a₂) (hk : k ≤ k₂)
    (hr : r ≤ r₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) :
    Step4CoW.ProjFListW.alloc a k r β ℓ ≤ Step4CoW.ProjFListW.alloc a₂ k₂ r₂ β₂ ℓ₂ := by
  unfold Step4CoW.ProjFListW.alloc
  gcongr

private theorem keyFilter_time_mono {a a₂ k k₂ ℓ ℓ₂ : ℕ} (ha : a ≤ a₂) (hk : k ≤ k₂)
    (hℓ : ℓ ≤ ℓ₂) : Step4CoW.KeyFilterW.time a k ℓ ≤ Step4CoW.KeyFilterW.time a₂ k₂ ℓ₂ := by
  unfold Step4CoW.KeyFilterW.time Step4CoW.KeyFilterW.bodyTime
  gcongr

private theorem keyFilter_alloc_mono {k k₂ ℓ ℓ₂ : ℕ} (hk : k ≤ k₂) (hℓ : ℓ ≤ ℓ₂) :
    Step4CoW.KeyFilterW.alloc k ℓ ≤ Step4CoW.KeyFilterW.alloc k₂ ℓ₂ := by
  unfold Step4CoW.KeyFilterW.alloc
  gcongr

/-- `Step4CoW.SideW.time` is monotone. -/
theorem sideW_time_mono {a a₂ k k₂ r r₂ β β₂ ℓ ℓ₂ ℓ' ℓ'₂ : ℕ} (ha : a ≤ a₂) (hk : k ≤ k₂)
    (hr : r ≤ r₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) (hℓ' : ℓ' ≤ ℓ'₂) :
    Step4CoW.SideW.time a k r β ℓ ℓ' ≤ Step4CoW.SideW.time a₂ k₂ r₂ β₂ ℓ₂ ℓ'₂ := by
  have h₁ := projFList_time_mono ha hk hr hβ hℓ
  have h₂ := keyFilter_time_mono ha hk hℓ'
  have h₃ := DichotomyW.ChainToArray.time_mono hk
  unfold Step4CoW.SideW.time Step4CoW.SideW.bodyTime
  have h₄ : k * (Step4CoW.KeyFilterW.time a k ℓ' + 40 + 2) ≤
      k₂ * (Step4CoW.KeyFilterW.time a₂ k₂ ℓ'₂ + 40 + 2) :=
    Nat.mul_le_mul hk (by omega)
  omega

/-- `Step4CoW.SideW.alloc` is monotone. -/
theorem sideW_alloc_mono {a a₂ k k₂ r r₂ β β₂ ℓ ℓ₂ ℓ' ℓ'₂ : ℕ} (ha : a ≤ a₂) (hk : k ≤ k₂)
    (hr : r ≤ r₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) (hℓ' : ℓ' ≤ ℓ'₂) :
    Step4CoW.SideW.alloc a k r β ℓ ℓ' ≤ Step4CoW.SideW.alloc a₂ k₂ r₂ β₂ ℓ₂ ℓ'₂ := by
  have h₁ := projFList_alloc_mono ha hk hr hβ hℓ
  have h₂ := keyFilter_alloc_mono hk hℓ'
  have h₃ : k * (k + 8) ≤ k₂ * (k₂ + 8) := Nat.mul_le_mul hk (by omega)
  unfold Step4CoW.SideW.alloc
  omega

/-- `Step4CoW.BwdW.time` is monotone. -/
theorem bwdW_time_mono {a a₂ a' a'₂ d d₂ b b₂ β β₂ k k₂ : ℕ} (ha : a ≤ a₂) (ha' : a' ≤ a'₂)
    (hd : d ≤ d₂) (hb : b ≤ b₂) (hβ : β ≤ β₂) (hk : k ≤ k₂) :
    Step4CoW.BwdW.time a a' d b β k ≤ Step4CoW.BwdW.time a₂ a'₂ d₂ b₂ β₂ k₂ := by
  unfold Step4CoW.BwdW.time Step4CoW.BwdW.stepTime
  gcongr

/-- `Step4CoW.BwdW.alloc` is monotone. -/
theorem bwdW_alloc_mono {a a₂ a' a'₂ d d₂ b b₂ β β₂ k k₂ : ℕ} (ha : a ≤ a₂) (ha' : a' ≤ a'₂)
    (hd : d ≤ d₂) (hb : b ≤ b₂) (hβ : β ≤ β₂) (hk : k ≤ k₂) :
    Step4CoW.BwdW.alloc a a' d b β k ≤ Step4CoW.BwdW.alloc a₂ a'₂ d₂ b₂ β₂ k₂ := by
  unfold Step4CoW.BwdW.alloc Step4CoW.BwdW.stepAlloc
  gcongr

variable {n n' : ℕ}

/-! ### The start of Step 4 -/

/-- **The bound of one side of the frame** (`Step4CoW.sideCost`: `SideW`, the labels and pieces)
for dimension `m`, at most `A` points, a small side of at most `r` vectors and heights at most
`H`. -/
def sideBound (m A r H : ℕ) : ℕ :=
  Step4CoW.SideW.time m A r (2 * H) (2 * H) (2 * H) +
    Step4CoW.SideW.alloc m A r (2 * H) (2 * H) (2 * H) + 20

/-- **`Step4CoW.sideCost` at the uniform bounds.** -/
theorem sideCost_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {Eb X : List (Vec m)} {A r H : ℕ}
    (hA : X.length ≤ A) (hr : Eb.length ≤ r) (hM : ∀ i j, ht (M i j) ≤ H)
    (hEb : ∀ v ∈ Eb, ∀ k, ht (v k) ≤ H) (hX : ∀ x ∈ X, ∀ k, ht (x k) ≤ H)
    (hP : ∀ x ∈ X, ∀ k, ht (projF M Eb x k) ≤ H) :
    Step4CoW.sideCost M Eb X ≤ sideBound m A r H := by
  have hs : Step4CoW.sideHt M Eb X ≤ H :=
    max_le (htMat_le_iff.2 hM) (max_le (htPts_le_iff.2 hEb) (htPts_le_iff.2 hX))
  have hp : htPts (X.map (projF M Eb)) ≤ H := by
    refine htPts_le_iff.2 fun y hy k => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hP x hx k
  have h₁ := sideW_time_mono (le_refl m) hA hr (Nat.mul_le_mul_left 2 hs)
    (Nat.mul_le_mul_left 2 hs) (Nat.mul_le_mul_left 2 hp)
  have h₂ := sideW_alloc_mono (le_refl m) hA hr (Nat.mul_le_mul_left 2 hs)
    (Nat.mul_le_mul_left 2 hs) (Nat.mul_le_mul_left 2 hp)
  unfold Step4CoW.sideCost sideBound
  omega

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {O : SquareHNFOracle}
  {VO : VoronoiOracle} {GO : GraphIsoOracle} {SO : ShrunkSubspaceOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **`Step4CoW.smallCost` at the uniform bounds**: no cost when the cut is the small side, and the
projection basis (`ShellCoW.projCost`) otherwise. -/
theorem smallCost_le (CH : SquareHNFCode O) {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ}
    {X W : List (Vec m)} {k r H : ℕ} (hk : (spanBasis (LatticeCoW.hermiteOf O) X).length ≤ k)
    (hr : W.length ≤ r) (hH : LatticeCoW.quotH M (spanBasis (LatticeCoW.hermiteOf O) X) W ≤ H) :
    Step4CoW.smallCost CH M X W ≤ LatticeCoW.quotPoly CH.c m k r H + 40 := by
  have h := projCost_le CH hk hr hH
  unfold Step4CoW.smallCost
  split_ifs <;> omega

/-- **The bound of the start of Step 4** for dimensions `n`, `n'`, at most `A` points per side and
the uniform height `H`: the integral bases of `ℤX`, `ℤX'` (`SpanBasisW`), the small sides (a
projection basis of at most `n` vectors away from at most `n` cut vectors), the labels and pieces of
both sides (`SideW`, small sides of at most `n` vectors), and the integral bases of the label
lattices. -/
def startBound (cH n n' A H : ℕ) : ℕ :=
  ((spanTimeBound cH n A H + spanAllocBound cH n A H + 10) +
      (spanTimeBound cH n' A H + spanAllocBound cH n' A H + 10) +
      (LatticeCoW.quotPoly cH n n n H + 40) + (LatticeCoW.quotPoly cH n' n n H + 40) + 40) +
    (sideBound n A n H + sideBound n' A n H + 40) + 2 +
    (spanTimeBound cH n A H + spanAllocBound cH n A H + 10) +
    (spanTimeBound cH n' A H + spanAllocBound cH n' A H + 10) + 60

/-- **The start transitions of Step 4 at the uniform bounds**: for positive definite `G`, `G'` with
entries of height at most `b₀ ≥ 2`, every shell request `Shell_D(X, X')` started in the executed
recursion of `lipF` in the branch `cut4 W W'` costs at most
`startBound K.CH.c n n' (blockA n) (shellHt …)` instructions in `Step4CoW.startTime`. -/
theorem startTime_le (K : Step4CoW.Codes BS PF MO O) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀) {D : ℕ}
    {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ} {W : List (Vec n)}
    {W' : List (Vec n')}
    (h : LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.shell D X ρ X' ρ'))
    (hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W') :
    Step4CoW.startTime K G G' (D, X, X', W, W') ≤
      startBound K.CH.c n n' (blockA n) (shellHt SO.c n n' b₀) := by
  obtain ⟨_, hc⟩ := h
  have hf := step4ReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc hbr
  set H := shellHt SO.c n n' b₀ with hH
  set HO := LatticeCoW.hermiteOf O with hHO
  have hDn := hf.req.le_left
  have hAn : blockA D ≤ blockA n := LatticeStepBounds.blockA_mono hDn
  have hXA : X.length ≤ blockA n := hf.req.length_le.trans hAn
  have hX'A : X'.length ≤ blockA n := hf.req.length_le'.trans hAn
  have hW := hf.hW
  have hW' := hf.hW'
  -- the integral bases of `ℤX`, `ℤX'`
  have s₁ := spanCost_le_bound K.CH hXA hf.req.htX
  have s₂ := spanCost_le_bound K.CH hX'A hf.req.htX'
  -- the small sides
  have hq : LatticeCoW.quotH G (spanBasis HO X) W ≤ H := by
    rw [hW]
    exact max_le (htMat_le_iff.2 hf.req.htG)
      (max_le (htPts_le_iff.2 hf.req.htSpan) (htPts_le_iff.2 hf.req.htCut))
  have hq' : LatticeCoW.quotH G' (spanBasis HO X') W' ≤ H := by
    rw [hW']
    exact max_le (htMat_le_iff.2 hf.req.htG')
      (max_le (htPts_le_iff.2 hf.req.htSpan') (htPts_le_iff.2 hf.req.htCut'))
  have hWn : W.length ≤ n := by rw [hW]; exact hf.req.cut_length.trans hDn
  have hW'n : W'.length ≤ n := by rw [hW']; exact hf.req.cut_length'.trans hDn
  have m₁ := smallCost_le K.CH (hf.req.span_length.trans hDn) hWn hq
  have m₂ := smallCost_le K.CH (hf.req.span_length'.trans hDn) hW'n hq'
  -- the labels and pieces
  have e₁ := sideCost_le hXA (hf.eb_length.trans hDn) hf.req.htG hf.htEb hf.req.htX hf.htProj
  have e₂ := sideCost_le hX'A (hf.eb_length'.trans hDn) hf.req.htG' hf.htEb' hf.req.htX'
    hf.htProj'
  -- the integral bases of the label lattices
  have l₁ := spanCost_le_bound K.CH (hf.labels_length.trans hAn) hf.htY
  have l₂ := spanCost_le_bound K.CH (hf.labels_length'.trans hAn) hf.htY'
  have hT : Step4CoW.startTime K G G' (D, X, X', W, W') =
      (ShellCoW.spanCost K.CH X + ShellCoW.spanCost K.CH X' + Step4CoW.smallCost K.CH G X W +
          Step4CoW.smallCost K.CH G' X' W' + 40) +
        (Step4CoW.sideCost G (smallSideF HO G X W) X +
          Step4CoW.sideCost G' (smallSideF HO G' X' W') X' + 40) + 2 +
        ShellCoW.spanCost K.CH (labelsF G (smallSideF HO G X W) X) +
        ShellCoW.spanCost K.CH (labelsF G' (smallSideF HO G' X' W') X') + 60 := rfl
  rw [hT]
  unfold startBound
  omega

/-! ### The table loop of Step 4 -/

/-- **The bound of the tests of `R_D` at a label pair** (`Step4CoW.pairCost`, `RDPreW` on the two
fibers) for at most `A` points per fiber and heights at most `H`. -/
def pairBound (n n' A H : ℕ) : ℕ :=
  BaseCosetsW.RDPreW.time n n' A (2 * H) (2 * H) + BaseCosetsW.RDPreW.alloc n n' A (2 * H) (2 * H) +
    20 + 30

/-- **`Step4CoW.pairCost` at the uniform bounds.** -/
theorem pairCost_le {fr : Step4CoFrame n n'} {p : Vec n × Vec n'} {A H : ℕ}
    (hA : (fiberF G fr.Eb fr.X p.1).length ≤ A) (hG : ∀ i j, ht (G i j) ≤ H)
    (hG' : ∀ i j, ht (G' i j) ≤ H) (hF : ∀ x ∈ fiberF G fr.Eb fr.X p.1, ∀ k, ht (x k) ≤ H)
    (hF' : ∀ x ∈ fiberF G' fr.Eb' fr.X' p.2, ∀ k, ht (x k) ≤ H) :
    Step4CoW.pairCost G G' fr p ≤ pairBound n n' A H := by
  have hr : Step4CoW.rdHt G G' (fiberF G fr.Eb fr.X p.1) (fiberF G' fr.Eb' fr.X' p.2) ≤ H :=
    max_le (max_le (htMat_le_iff.2 hG) (htMat_le_iff.2 hG'))
      (max_le (htPts_le_iff.2 hF) (htPts_le_iff.2 hF'))
  have h₁ := BaseCosetsW.RDPreW.time_mono (le_refl n) (le_refl n') hA
    (Nat.mul_le_mul_left 2 hr) (Nat.mul_le_mul_left 2 hr)
  have h₂ := BaseCosetsW.RDPreW.alloc_mono (le_refl n) (le_refl n') hA
    (Nat.mul_le_mul_left 2 hr) (Nat.mul_le_mul_left 2 hr)
  unfold Step4CoW.pairCost Step4CoW.rdCost pairBound
  omega

/-- The height of the first point of a list (`0` for the empty list) is at most `H ≥ 2` when all
its points have entries of height at most `H`. -/
theorem htVec_headD_le {m : ℕ} {L : List (Vec m)} {H : ℕ} (h2 : 2 ≤ H)
    (hL : ∀ x ∈ L, ∀ k, ht (x k) ≤ H) : htVec (L.headD 0) ≤ H := by
  cases L with
  | nil =>
    refine htVec_le_iff.2 fun k => ?_
    show ht ((0 : Vec m) k) ≤ H
    rw [Pi.zero_apply, ht_zero]
    exact h2
  | cons x L => exact htVec_le_iff.2 (hL x List.mem_cons_self)

/-- **The bound of the shell request of a label pair** (`Step4CoW.reqCost`: the squared radii of
the two centered fibers, `Form`) at heights at most `H`. -/
def reqBound (n n' H : ℕ) : ℕ :=
  (Form.time n (2 * H) (2 * H) + Form.alloc n (2 * H) (2 * H) + 20) +
    (Form.time n' (2 * H) (2 * H) + Form.alloc n' (2 * H) (2 * H) + 20) + 80

/-- `Step4CoW.formCost` at a height bound. -/
theorem formCost_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {u : Vec m} {H : ℕ}
    (hM : ∀ i j, ht (M i j) ≤ H) (hu : htVec u ≤ H) :
    Step4CoW.formCost M u ≤ Form.time m (2 * H) (2 * H) + Form.alloc m (2 * H) (2 * H) + 20 := by
  have hf : Step4CoW.formHt M u ≤ H := max_le (htMat_le_iff.2 hM) hu
  have h₁ := Form.time_mono (le_refl m) (Nat.mul_le_mul_left 2 hf) (Nat.mul_le_mul_left 2 hf)
  have h₂ := Form.alloc_mono (le_refl m) (Nat.mul_le_mul_left 2 hf) (Nat.mul_le_mul_left 2 hf)
  unfold Step4CoW.formCost
  omega

/-- **`Step4CoW.reqCost` at the uniform bounds.** -/
theorem reqCost_le {fr : Step4CoFrame n n'} {p : Vec n × Vec n'} {H : ℕ} (h2 : 2 ≤ H)
    (hG : ∀ i j, ht (G i j) ≤ H) (hG' : ∀ i j, ht (G' i j) ≤ H)
    (hF : ∀ x ∈ centeredF G (fiberF G fr.Eb fr.X p.1), ∀ k, ht (x k) ≤ H)
    (hF' : ∀ x ∈ centeredF G' (fiberF G' fr.Eb' fr.X' p.2), ∀ k, ht (x k) ≤ H) :
    Step4CoW.reqCost G G' fr p ≤ reqBound n n' H := by
  have h₁ := formCost_le hG (htVec_headD_le h2 hF)
  have h₂ := formCost_le hG' (htVec_headD_le h2 hF')
  unfold Step4CoW.reqCost reqBound
  omega

/-- **The bound of the extension by the centers** (`Step4CoW.postCost`, `RDPostW`) of an answer of
rank at most `n` with at most `(blockA n)² + 2 n²` generators. -/
def postBound (n : ℕ) : ℕ :=
  BaseCosetsW.CenterExtendW.time n n (blockA n * blockA n + 2 * (n * n)) + 20 +
    (BaseCosetsW.CenterExtendW.alloc n (blockA n * blockA n + 2 * (n * n)) + 2) + 20 + 34

/-- **`Step4CoW.postCost` at the uniform bounds.** -/
theorem postCost_le {a : Ans n n'}
    (ha : ∀ C, a = some C → C.d ≤ n ∧ C.gens.length ≤ blockA n * blockA n + 2 * (n * n)) :
    Step4CoW.postCost a ≤ postBound n := by
  rcases a with _ | C
  · show 12 + 2 + 20 ≤ _
    unfold postBound
    omega
  · obtain ⟨hd, hg⟩ := ha C rfl
    have h₁ := BaseCosetsW.CenterExtendW.time_mono (le_refl n) hd hg
    have h₂ := BaseCosetsW.CenterExtendW.alloc_mono hd hg
    show BaseCosetsW.CenterExtendW.time n C.d C.gens.length + 20 +
      (BaseCosetsW.CenterExtendW.alloc C.d C.gens.length + 2) + 20 ≤ _
    unfold postBound
    omega

/-- **The bound of the relabeled target labels** (`Step4CoW.bwdCost`, `BwdW`) for a label coset of
rank at most `n` with `htCoset ≤ FH` and at most `A` target labels of height at most `H`. -/
def bwdBound (n n' A H FH : ℕ) : ℕ :=
  Step4CoW.BwdW.time n n' n (FH + H) (max (2 * FH) (2 * relK n' n (FH + H))) A +
    Step4CoW.BwdW.alloc n n' n (FH + H) (max (2 * FH) (2 * relK n' n (FH + H))) A + 20

/-- **`Step4CoW.bwdCost` at the uniform bounds.** -/
theorem bwdCost_le {C : CosetF n n'} {L : List (Vec n')} {A H FH : ℕ} (hd : C.d ≤ n)
    (hC : htCoset C ≤ FH) (hL : ∀ x ∈ L, ∀ k, ht (x k) ≤ H) (hA : L.length ≤ A) :
    Step4CoW.bwdCost C L ≤ bwdBound n n' A H FH := by
  have hb : Step4CoW.bwdHt C L ≤ FH + H :=
    max_le (hC.trans (Nat.le_add_right _ _)) ((htPts_le_iff.2 hL).trans (Nat.le_add_left _ _))
  have hβ : Step4CoW.bwdβ C L ≤ max (2 * FH) (2 * relK n' n (FH + H)) :=
    max_le_max (Nat.mul_le_mul_left 2 hC)
      (Nat.mul_le_mul_left 2 (relK_mono (le_refl n') hd hb))
  have h₁ := bwdW_time_mono (le_refl n) (le_refl n') hd hb hβ hA
  have h₂ := bwdW_alloc_mono (le_refl n) (le_refl n') hd hb hβ hA
  unfold Step4CoW.bwdCost bwdBound
  omega

/-- **The bound of the rebase of Lemma 18's answer** onto `spanBasis X` (`Step4CoW.rebCostL`,
`RebaseListW`) for an answer of rank at most `n` with at most `2 n²` generators and
`htCoset ≤ AH`, and a basis of height at most `H`. -/
def rebLBound (n n' H AH : ℕ) : ℕ :=
  RebaseListW.time n n' n (AH + H) (2 * AH) (2 * AH) (2 * (n * n)) +
    RebaseListW.alloc n n' n (AH + H) (2 * AH) (2 * AH) (2 * (n * n)) + 20

/-- **`Step4CoW.rebCostL` at the uniform bounds.** -/
theorem rebCostL_le {A : CosetF n n'} {S : List (Vec n)} {H AH : ℕ} (hd : A.d ≤ n)
    (hA : htCoset A ≤ AH) (hS : ∀ x ∈ S, ∀ k, ht (x k) ≤ H) (hg : A.gens.length ≤ 2 * (n * n)) :
    Step4CoW.rebCostL A S ≤ rebLBound n n' H AH := by
  have hb : Step4CoW.rebHtL A S ≤ AH + H :=
    max_le (hA.trans (Nat.le_add_right _ _)) ((htPts_le_iff.2 hS).trans (Nat.le_add_left _ _))
  have h₁ := RebaseListW.time_mono (le_refl n) (le_refl n') hd hb (Nat.mul_le_mul_left 2 hA)
    (Nat.mul_le_mul_left 2 hA) hg
  have h₂ := RebaseListW.alloc_mono (le_refl n) (le_refl n') hd hb (Nat.mul_le_mul_left 2 hA)
    (Nat.mul_le_mul_left 2 hA) hg
  unfold Step4CoW.rebCostL rebLBound
  omega

/-- **The bound of the last phase of Step 4** (`Step4CoW.finTime`) for at most `A²` rows: the table
array, the relabeled target labels (`bwdBound`), the assembly (`BA`) and the rebase of its answer
(`rebLBound`). -/
def finBound (n n' A H FH AH BA : ℕ) : ℕ :=
  DichotomyW.ChainToArray.time (A * A) + A * A + 22 + bwdBound n n' A H FH + BA + 20 +
    rebLBound n n' H AH + 100

/-- **The hypothesis on the cost of the assembly code** `K.A` (Lemma 18, being implemented): its
time is at most `BA` on every instance `(d, T)` of Lemma 18 that occurs in the executed recursion
of `lipF` (`Step4Bounds.Step4AsmOccurs`; their sizes and heights are
`Step4Bounds.step4TabFacts_of_occurs`, to which `asmCoNodes_le` applies). -/
def AsmTimeLe (K : Step4CoW.Codes BS PF MO O) (w : ℕ) (VO : VoronoiOracle) (GO : GraphIsoOracle)
    (SO : ShrunkSubspaceOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (BA : ℕ) : Prop :=
  ∀ (d : ℕ) (T : AsmTab n n'), Step4AsmOccurs PF BS MO O VO GO SO G G' d T →
    K.A.time w G G' d T ≤ BA

/-- **The last phase of Step 4 at the uniform bounds**: at the completed table of an executed Step 4
call with a nonempty label coset `C`, `Step4CoW.finTime` is at most
`finBound n n' (blockA n) (shellHt …) (filterHt …) (asmHt …) BA`, under `AsmTimeLe`. -/
theorem finTime_le (K : Step4CoW.Codes BS PF MO O) (hPV : PF.ValidOut) (hPF : PF.Pruned)
    (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {BA : ℕ} (hBA : AsmTimeLe K w VO GO SO G G' BA)
    {k' D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ} {W : List (Vec n)}
    {W' : List (Vec n')}
    (hc : LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (k' + 1)
      (.shell D X ρ X' ρ'))
    (hbr : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W')
    (hlab : LipExecCall PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k'
      (step4CoLatticeReq (LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')))
    {C : CosetF n n'}
    (hC : step4CoLabel PF G G' (step4CoFrameOf (LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))
      (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
        (step4CoLatticeReq (LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))) = some C) :
    Step4CoW.finTime K w G G' (step4CoFrameOf (LatticeCoW.hermiteOf O) G G' (D, X, X', W, W')) C
        (step4Tbl G G' (Req.answer (latticeF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k')
          (shellF PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' k'))
          (step4CoFrameOf (LatticeCoW.hermiteOf O) G G' (D, X, X', W, W'))) ≤
      finBound n n' (blockA n) (shellHt SO.c n n' b₀) (filterHt SO.c n n' b₀)
        (asmHt SO.c n n' b₀) BA := by
  have hf := step4ReqFacts_of_lipExecCall hG hG' h2 hGH hGH' hc hbr
  obtain ⟨-, h3d, -, hCht⟩ := step4LabelCoset_facts hPV hPF hG hG' h2 hGH hGH' hc hbr hlab hC
  set HO := LatticeCoW.hermiteOf O with hHO
  set f := Req.answer (latticeF PF BS MO HO VO GO SO G G' k')
    (shellF PF BS MO HO VO GO SO G G' k') with hfd
  set fr := step4CoFrameOf HO G G' (D, X, X', W, W') with hfr
  have hDn := hf.req.le_left
  have hAn : blockA D ≤ blockA n := LatticeStepBounds.blockA_mono hDn
  have hYA : (labelsF G fr.Eb fr.X).length ≤ blockA n := hf.labels_length.trans hAn
  have hY'A : (labelsF G' fr.Eb' fr.X').length ≤ blockA n := hf.labels_length'.trans hAn
  have hpairs : (step4Tbl G G' f fr).length ≤ blockA n * blockA n := by
    rw [length_step4Tbl, length_step4CoPairs]
    exact Nat.mul_le_mul hYA hY'A
  have h₁ := DichotomyW.ChainToArray.time_mono hpairs
  have h₃ : Step4CoW.bwdCost C (labelsF G' fr.Eb' fr.X') ≤
      bwdBound n n' (blockA n) (shellHt SO.c n n' b₀) (filterHt SO.c n n' b₀) :=
    bwdCost_le (by omega) hCht hf.htY' hY'A
  have h₄ : K.A.time w G G' C.d (step4Tab G G' fr.X fr.X' fr.Eb fr.Eb' C (step4Tbl G G' f fr)) ≤
      BA :=
    hBA C.d _ ⟨k', D, X, ρ, X', ρ', W, W', C, hc, hbr, hlab, hC, rfl, rfl⟩
  unfold Step4CoW.finTime finBound
  rcases hfa : Step4CoW.finAns BS PF MO O G G' fr C (step4Tbl G G' f fr) with _ | A
  · simp only
    omega
  · obtain ⟨hAd, hAg, hAht⟩ := step4Asm_out_le hG hG' h2 hGH hGH' hc hbr hC hfa
    have h₅ := rebCostL_le (n' := n') (S := spanBasis (LatticeCoW.hermiteOf O) fr.X)
      (H := shellHt SO.c n n' b₀) (hAd.trans hDn) hAht hf.req.htSpan hAg
    simp only
    omega

/-- **The table loop of Step 4** (`Step4CoW.advTime`), by induction over the remaining label pairs:
if the rows `tbl` stored so far are those of the completed table on the pairs before `rest`
(`step4CoPairs = pre ++ rest`), and every pair costs at most `PC` in its tests, at most `RC` in its
shell request, and the last phase on the completed table at most `FT`, then the loop costs at most
`|rest| (PC + 60) + (RC + |pairs|) + (FT + 20)`. -/
theorem advTime_le (K : Step4CoW.Codes BS PF MO O) (w : ℕ) (fr : Step4CoFrame n n')
    (C : CosetF n n') (f : Req n n' → Ans n n') {PC RC FT : ℕ}
    (hPC : ∀ p ∈ step4CoPairs G G' fr, Step4CoW.pairCost G G' fr p ≤ PC)
    (hRC : ∀ p ∈ step4CoPairs G G' fr, step4CoTest G G' fr p = true →
      Step4CoW.reqCost G G' fr p ≤ RC)
    (hFT : Step4CoW.finTime K w G G' fr C (step4Tbl G G' f fr) ≤ FT) :
    ∀ (rest pre : List (Vec n × Vec n')) (tbl : Step4CoTable n n'),
      step4CoPairs G G' fr = pre ++ rest → tbl.reverse = pre.map (step4Row G G' f fr) →
      Step4CoW.advTime K w G G' fr C tbl rest ≤
        rest.length * (PC + 60) + (RC + (step4CoPairs G G' fr).length) + (FT + 20)
  | [], pre, tbl, hp, ht => by
    rw [Step4CoW.advTime_nil, ht]
    rw [List.append_nil] at hp
    have e : pre.map (step4Row G G' f fr) = step4Tbl G G' f fr := by rw [step4Tbl, hp]
    rw [e]
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
    omega
  | p :: rest, pre, tbl, hp, ht => by
    rw [Step4CoW.advTime_cons]
    have hpmem : p ∈ step4CoPairs G G' fr := by
      rw [hp]
      exact List.mem_append_right _ List.mem_cons_self
    have h₁ := hPC p hpmem
    have e : (p :: rest).length * (PC + 60) = rest.length * (PC + 60) + (PC + 60) := by
      rw [List.length_cons]
      ring
    rw [e]
    by_cases hq : step4CoTest G G' fr p = true
    · rw [ite_eq_left hq]
      have h₂ := hRC p hpmem hq
      have h₃ : tbl.length ≤ (step4CoPairs G G' fr).length := by
        have := congrArg List.length ht
        rw [List.length_reverse, List.length_map] at this
        rw [hp, List.length_append]
        omega
      omega
    · rw [ite_eq_right hq]
      have hq' : step4CoTest G G' fr p = false := by simpa using hq
      have ih := advTime_le K w fr C f hPC hRC hFT rest (pre ++ [p]) ((p, none) :: tbl)
        (by rw [hp, List.append_assoc]; rfl)
        (by rw [List.reverse_cons, ht, List.map_append, List.map_singleton,
          step4Row_of_test_false G G' f fr hq'])
      omega

/-- **The bound of the table loop of one transition**: at most `A²` label pairs. -/
def advBound (n n' A H FH AH BA : ℕ) : ℕ :=
  A * A * (pairBound n n' A H + 60) + (reqBound n n' H + A * A) +
    (finBound n n' A H FH AH BA + 20)

/-- **The bound of the resumption after the label lattice request**: the singleton records of at
most `A` labels per side, the point filter (`PB`) and the table loop. -/
def labelBound (n n' A H FH AH PB BA : ℕ) : ℕ :=
  ShellCoW.singCost A + ShellCoW.singCost A + PB + 100 + advBound n n' A H FH AH BA

/-- **The uniform bound of the transitions of Step 4** for dimensions `n`, `n'`, the uniform
heights `H` (shell data, labels, pieces: `shellHt`), `FH` (label cosets: `filterHt`) and `AH`
(Lemma 18's answers: `asmHt`), the point filter bound `PB` and the assembly bound `BA`: the sum of
the bounds of the start and of the two kinds of resumption (`20` for the dispatch of each), with
`blockA n` points per side. -/
def step4Bound (cH n n' H FH AH PB BA : ℕ) : ℕ :=
  startBound cH n n' (blockA n) H + (labelBound n n' (blockA n) H FH AH PB BA + 20) +
    (postBound n + advBound n n' (blockA n) H FH AH BA + 80 + 20) + 30

/-- `step4Bound` is linear in the point filter's bound `PB` and the assembly's bound `BA`. -/
theorem step4Bound_eq_add (cH n n' H FH AH PB BA : ℕ) :
    step4Bound cH n n' H FH AH PB BA = step4Bound cH n n' H FH AH 0 0 + PB + 2 * BA := by
  unfold step4Bound labelBound advBound finBound
  ring

/-- The table loop of one transition at the uniform bounds (`advTime_le` with at most `A²`
pairs). -/
theorem advTime_le_advBound (K : Step4CoW.Codes BS PF MO O) (w : ℕ) (fr : Step4CoFrame n n')
    (C : CosetF n n') (f : Req n n' → Ans n n') {A H FH AH BA : ℕ}
    (hpairs : (step4CoPairs G G' fr).length ≤ A * A)
    (hPC : ∀ p ∈ step4CoPairs G G' fr, Step4CoW.pairCost G G' fr p ≤ pairBound n n' A H)
    (hRC : ∀ p ∈ step4CoPairs G G' fr, step4CoTest G G' fr p = true →
      Step4CoW.reqCost G G' fr p ≤ reqBound n n' H)
    (hFT : Step4CoW.finTime K w G G' fr C (step4Tbl G G' f fr) ≤ finBound n n' A H FH AH BA)
    {pre rest : List (Vec n × Vec n')} {tbl : Step4CoTable n n'}
    (hp : step4CoPairs G G' fr = pre ++ rest) (ht : tbl.reverse = pre.map (step4Row G G' f fr)) :
    Step4CoW.advTime K w G G' fr C tbl rest ≤ advBound n n' A H FH AH BA := by
  have h := advTime_le K w fr C f hPC hRC hFT rest pre tbl hp ht
  have hr : rest.length ≤ A * A := by
    have := congrArg List.length hp
    rw [List.length_append] at this
    omega
  have hm : rest.length * (pairBound n n' A H + 60) ≤ A * A * (pairBound n n' A H + 60) :=
    Nat.mul_le_mul_right _ hr
  unfold advBound
  omega

/-! ### The resumptions of Step 4 -/

/-- **The resume transitions of Step 4 at the uniform bounds** (Theorem 3): for positive definite
`G`, `G'` with entries of height at most `b₀ ≥ 2`, a point filter with valid pruned outputs whose
code costs at most `PB` on the arguments of `ShellPointFilterTimeLe` and an assembly code costing
at most `BA` on the instances that occur (`AsmTimeLe`), every resume transition of a suspended
Step 4 in the executed recursion of `lipF` costs at most `step4Bound …` instructions in
`Step4CoW.resumeTime`. -/
theorem resumeTime_le (K : Step4CoW.Codes BS PF MO O) (hPV : PF.ValidOut) (hPF : PF.Pruned)
    (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {PB BA : ℕ}
    (hPB : ShellPointFilterTimeLe K.P w G G' SO.c b₀ PB) (hBA : AsmTimeLe K w VO GO SO G G' BA)
    {r'' : Req n n'} {s : (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G').σ} {a : Ans n n'}
    (h : LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r''
      (Sum.inr (Sum.inr (Sum.inl s))) a) :
    Step4CoW.resumeTime K w G G' s a ≤
      step4Bound K.CH.c n n' (shellHt SO.c n n' b₀) (filterHt SO.c n n' b₀) (asmHt SO.c n n' b₀)
        PB BA := by
  obtain ⟨k', D, X, ρ, X', ρ', W, W', hc, hbr, hf, hlab, -, ha, hcases⟩ :=
    step4_resume_cases hG hG' h2 hGH hGH' h
  set HO := LatticeCoW.hermiteOf O with hHO
  set f := Req.answer (latticeF PF BS MO HO VO GO SO G G' k')
    (shellF PF BS MO HO VO GO SO G G' k') with hfd
  set fr := step4CoFrameOf HO G G' (D, X, X', W, W') with hfr
  set H := shellHt SO.c n n' b₀ with hH
  set FH := filterHt SO.c n n' b₀ with hFH
  set AH := asmHt SO.c n n' b₀ with hAH
  have hDn := hf.req.le_left
  have hAn : blockA D ≤ blockA n := LatticeStepBounds.blockA_mono hDn
  have hXA : X.length ≤ blockA n := hf.req.length_le.trans hAn
  have hYA : (labelsF G fr.Eb fr.X).length ≤ blockA n := hf.labels_length.trans hAn
  have hY'A : (labelsF G' fr.Eb' fr.X').length ≤ blockA n := hf.labels_length'.trans hAn
  have hpairs : (step4CoPairs G G' fr).length ≤ blockA n * blockA n := by
    rw [length_step4CoPairs]
    exact Nat.mul_le_mul hYA hY'A
  -- the tests and the shell requests of the label pairs
  have hPC : ∀ p ∈ step4CoPairs G G' fr, Step4CoW.pairCost G G' fr p ≤ pairBound n n' (blockA n) H :=
    fun p _ => pairCost_le ((length_fiberF_le _ _ _ _).trans hXA) hf.req.htG hf.req.htG'
      (hf.htFib p.1) (hf.htFib' p.2)
  have hRC : ∀ p ∈ step4CoPairs G G' fr, step4CoTest G G' fr p = true →
      Step4CoW.reqCost G G' fr p ≤ reqBound n n' H :=
    fun p _ _ => reqCost_le hf.two_le hf.req.htG hf.req.htG' (hf.htCen p.1) (hf.htCen' p.2)
  -- the table loop after a nonempty label coset
  have hadv : ∀ C, step4CoLabel PF G G' fr (f (step4CoLatticeReq HO G G' (D, X, X', W, W'))) =
      some C → ∀ {pre rest : List (Vec n × Vec n')} {tbl : Step4CoTable n n'},
      step4CoPairs G G' fr = pre ++ rest → tbl.reverse = pre.map (step4Row G G' f fr) →
      Step4CoW.advTime K w G G' fr C tbl rest ≤ advBound n n' (blockA n) H FH AH BA :=
    fun C hC _ _ _ hp ht => advTime_le_advBound K w fr C f hpairs hPC hRC
      (finTime_le K hPV hPF hG hG' h2 hGH hGH' w hBA hc hbr hlab hC) hp ht
  rcases hcases with ⟨rfl, rfl⟩ | ⟨C, hC, pre, q, rest, hp, hq, rfl, tbl, rfl, htbl⟩
  · -- after the label lattice request
    show Step4CoW.labelTime K w G G' fr a + 20 ≤ _
    rcases a with _ | C₀
    · show 10 + 20 ≤ _
      unfold step4Bound
      omega
    · obtain ⟨-, h3d, hg₀, hht₀, -⟩ := step4Label_facts hPV hPF hG hG' h2 hGH hGH' hc hbr hlab
        ha.symm
      have hP := hPB C₀ (labelsF G fr.Eb fr.X) (labelsF G' fr.Eb' fr.X') (by omega)
        (hg₀.trans (by omega)) hht₀ hYA hY'A hf.htY hf.htY'
      have hs₁ := LatticeStepBounds.singCost_mono hYA
      have hs₂ := LatticeStepBounds.singCost_mono hY'A
      have hT : Step4CoW.labelTime K w G G' fr (some C₀) =
          ShellCoW.singCost (labelsF G fr.Eb fr.X).length +
            ShellCoW.singCost (labelsF G' fr.Eb' fr.X').length +
            K.P.time w G G' C₀ (singletonRecords (labelsF G fr.Eb fr.X))
              (singletonRecords (labelsF G' fr.Eb' fr.X')) + 100 +
            (match PF.run G G' C₀ (singletonRecords (labelsF G fr.Eb fr.X))
                (singletonRecords (labelsF G' fr.Eb' fr.X')) with
              | none => 0
              | some p => Step4CoW.advTime K w G G' fr (C₀.withRep p.1 p.2) []
                  (step4CoPairs G G' fr)) := rfl
      rw [hT]
      rcases hrun : PF.run G G' C₀ (singletonRecords (labelsF G fr.Eb fr.X))
          (singletonRecords (labelsF G' fr.Eb' fr.X')) with _ | ⟨r, gs⟩
      · simp only
        unfold step4Bound labelBound
        omega
      · have hC : step4CoLabel PF G G' fr (f (step4CoLatticeReq HO G G' (D, X, X', W, W'))) =
            some (C₀.withRep r gs) := by
          rw [← ha]
          simp [step4CoLabel, hrun]
        have hA := hadv _ hC (pre := []) (rest := step4CoPairs G G' fr) (tbl := []) rfl rfl
        simp only
        unfold step4Bound labelBound
        omega
  · -- after the shell request of the label pair `q`
    show Step4CoW.postTime K w G G' fr C tbl q rest a + 20 ≤ _
    have hpost : Step4CoW.postCost a ≤ postBound n := by
      refine postCost_le fun C' hC' => ?_
      have hans := lipAnswerBounds_of_lipExecResume PF BS MO VO GO SO
        (SquareHNFOracle.toHNFOracle O) hPF hG hG' h2 hGH hGH' h hC'
      obtain ⟨-, -, -, hdD, -, -, -, hg⟩ := hans
      have hfrD : fr.D = D := rfl
      rw [hfrD] at hdD hg
      have hAA : blockA D * blockA D ≤ blockA n * blockA n := Nat.mul_le_mul hAn hAn
      have hDD : D * D ≤ n * n := Nat.mul_le_mul hDn hDn
      exact ⟨hdD.trans hDn, hg.trans (by omega)⟩
    have hentry : step4CoEntry G G' fr q a = step4Row G G' f fr q := by
      rw [ha]
      exact step4CoEntry_eq_rD G G' f fr hq
    have hA := hadv C hC (pre := pre ++ [q]) (rest := rest)
      (tbl := step4CoEntry G G' fr q a :: tbl) (by rw [hp, List.append_assoc]; rfl)
      (by rw [List.reverse_cons, htbl, List.map_append, List.map_singleton, hentry])
    show Step4CoW.postCost a + Step4CoW.advTime K w G G' fr C (step4CoEntry G G' fr q a :: tbl)
      rest + 80 + 20 ≤ _
    unfold step4Bound
    omega

/-! ### The fields of `SubTimeLe` for Step 4 -/

/-- **The field `start4` of `SubTimeLe`** for the Step 4 code `Step4CoW.coRepTransitionCode G G' K`,
with `B4 = step4Bound K.CH.c n n' (shellHt …) (filterHt …) (asmHt …) PB BA`. -/
theorem start4_le (K : Step4CoW.Codes BS PF MO O) (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ}
    (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀) (hGH' : ∀ i j, ht (G' i j) ≤ b₀)
    (w PB BA : ℕ) :
    ∀ (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ) (W : List (Vec n))
      (W' : List (Vec n')),
      LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.shell D X ρ X' ρ') →
      branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W' →
      (Step4CoW.coRepTransitionCode G G' K).startTime w (D, X, X', W, W') ≤
        step4Bound K.CH.c n n' (shellHt SO.c n n' b₀) (filterHt SO.c n n' b₀)
          (asmHt SO.c n n' b₀) PB BA := by
  intro D X ρ X' ρ' W W' h hbr
  have h₁ := startTime_le K hG hG' h2 hGH hGH' h hbr
  show Step4CoW.startTime K G G' (D, X, X', W, W') ≤ _
  unfold step4Bound
  omega

/-- **The field `resume4` of `SubTimeLe`** for the Step 4 code `Step4CoW.coRepTransitionCode G G' K`,
with `B4 = step4Bound K.CH.c n n' (shellHt …) (filterHt …) (asmHt …) PB BA`, for a point filter with
valid pruned outputs costing at most `PB` on the arguments of `ShellPointFilterTimeLe` and an
assembly costing at most `BA` on the instances that occur (`AsmTimeLe`). -/
theorem resume4_le (K : Step4CoW.Codes BS PF MO O) (hPV : PF.ValidOut) (hPF : PF.Pruned)
    (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {PB BA : ℕ}
    (hPB : ShellPointFilterTimeLe K.P w G G' SO.c b₀ PB) (hBA : AsmTimeLe K w VO GO SO G G' BA) :
    ∀ (r'' : Req n n') (s : (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G').σ) (a : Ans n n'),
      LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r''
        (Sum.inr (Sum.inr (Sum.inl s))) a →
      (Step4CoW.coRepTransitionCode G G' K).resumeTime w s a ≤
        step4Bound K.CH.c n n' (shellHt SO.c n n' b₀) (filterHt SO.c n n' b₀)
          (asmHt SO.c n n' b₀) PB BA :=
  fun _ _ _ h => resumeTime_le K hPV hPF hG hG' h2 hGH hGH' w hPB hBA h

/-- **`SubTimeLe` from the Step 4 bounds**: for shell sub-codes `S` whose Step 4 code is
`Step4CoW.coRepTransitionCode G G' K`, the hypotheses of `resume4_le` and the two Step 5 fields
give `SubTimeLe S VO GO w (step4Bound …) B5`. -/
theorem subTimeLe_of_step4 (K : Step4CoW.Codes BS PF MO O)
    (S : ShellCoW.SubCodes (LatticeCoW.coRep G G') O SO G G'
      (step4Co BS PF MO (LatticeCoW.hermiteOf O) G G')
      (step5Co PF MO (LatticeCoW.hermiteOf O) G G'))
    (hT4 : S.T4 = Step4CoW.coRepTransitionCode G G' K) (hPV : PF.ValidOut) (hPF : PF.Pruned)
    (hG : G.PosDef) (hG' : G'.PosDef) {b₀ : ℕ} (h2 : 2 ≤ b₀) (hGH : ∀ i j, ht (G i j) ≤ b₀)
    (hGH' : ∀ i j, ht (G' i j) ≤ b₀) (w : ℕ) {PB BA B5 : ℕ}
    (hPB : ShellPointFilterTimeLe K.P w G G' SO.c b₀ PB) (hBA : AsmTimeLe K w VO GO SO G G' BA)
    (h5s : ∀ (D : ℕ) (X : List (Vec n)) (ρ : ℚ) (X' : List (Vec n')) (ρ' : ℚ),
      LipExecStart PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' (.shell D X ρ X' ρ') →
      branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars →
      S.T5.startTime w (D, X, X', ρ, ρ') ≤ B5)
    (h5r : ∀ (r'' : Req n n') (s : (step5Co PF MO (LatticeCoW.hermiteOf O) G G').σ)
      (a : Ans n n'),
      LipExecResume PF BS MO (LatticeCoW.hermiteOf O) VO GO SO G G' r''
        (Sum.inr (Sum.inr (Sum.inr s))) a →
      S.T5.resumeTime w s a ≤ B5) :
    SubTimeLe S VO GO w (step4Bound K.CH.c n n' (shellHt SO.c n n' b₀) (filterHt SO.c n n' b₀)
      (asmHt SO.c n n' b₀) PB BA) B5 where
  start4 := by
    rw [hT4]
    exact start4_le K hG hG' h2 hGH hGH' w PB BA
  resume4 := by
    rw [hT4]
    exact resume4_le K hPV hPF hG hG' h2 hGH hGH' w hPB hBA
  start5 := h5s
  resume5 := h5r

end SingleExponentialLIP.WordRAM.Step4Bounds
