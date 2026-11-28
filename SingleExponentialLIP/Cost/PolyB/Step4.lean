import SingleExponentialLIP.Cost.PolyB.Step4RD
import SingleExponentialLIP.WordRAM.Machine.Step4Co
import SingleExponentialLIP.Cost.Step4Bounds2

/-!
# Growth classes of the word-RAM cost functions: Step 4

Compositional growth lemmas (`Cost/PolyB.lean`), tagged `@[fun_prop]`, for the cost functions of the
Step 4 code of Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of
Shortest Vectors* (§3.3, "One lattice call and its fibers", with Lemma 18 and Corollary 2): the
projections onto the small side, the key filter and the labels and pieces of one side
(`WordRAM/Machine/Step4Co.lean`: `Step4CoW.ProjFListW`, `Step4CoW.KeyFilterW`,
`Step4CoW.SideW`), the relabeled target labels (`Step4CoW.BwdW`), and the uniform bounds of the
Step 4 transitions (`Cost/Step4Bounds2.lean`). Continues `Cost/PolyB/Step4RD.lean`.

## Main results

* `F_polyB` for each such cost function `F`, for `PolyB` arguments, except as follows.
* `Step4Bounds.postBound_polyB`: the extension by the centers of an answer with at most
  `(blockA n)² + 2 n²` generators is `PolyB` for a `LogB` dimension `n`.
* **`Step4Bounds.step4Bound_polyB`**: `step4Bound cH n n' H FH AH PB BA` is `PolyB` for a fixed
  constant `cH` (of the [KB79] code), a `LogB` dimension `n` (in `blockA n`) and `PolyB` `n'`, `H`,
  `FH`, `AH`, `PB`, `BA`. The closed form is derived in `Cost/Step4Closed.lean`.

The statements are generated and proved as described in `Cost/PolyB/Step4RD.lean`.
-/

namespace SingleExponentialLIP.WordRAM

variable {α : Type*} {sz : SizeFun α}

/-! ### `WordRAM/Machine/Step4Co.lean` -/

/-- `Step4CoW.ProjFListW.time` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `r`, `β`, `ℓ`. -/
@[fun_prop]
theorem Step4CoW.ProjFListW.time_polyB {n k r β ℓ : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hr : PolyB sz r) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => Step4CoW.ProjFListW.time (n x) (k x) (r x) (β x) (ℓ x)) := by
  unfold Step4CoW.ProjFListW.time; fun_prop

/-- `Step4CoW.KeyFilterW.bodyTime` is polynomial (`PolyB`) for `PolyB` `n`, `ℓ`. -/
@[fun_prop]
theorem Step4CoW.KeyFilterW.bodyTime_polyB {n ℓ : α → ℕ} (hn : PolyB sz n) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => Step4CoW.KeyFilterW.bodyTime (n x) (ℓ x)) := by
  unfold Step4CoW.KeyFilterW.bodyTime; fun_prop

/-- `Step4CoW.KeyFilterW.time` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `ℓ`. -/
@[fun_prop]
theorem Step4CoW.KeyFilterW.time_polyB {n k ℓ : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => Step4CoW.KeyFilterW.time (n x) (k x) (ℓ x)) := by
  unfold Step4CoW.KeyFilterW.time; fun_prop

/-- `Step4CoW.SideW.bodyTime` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `ℓ'`. -/
@[fun_prop]
theorem Step4CoW.SideW.bodyTime_polyB {n k ℓ' : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hℓ' : PolyB sz ℓ') :
    PolyB sz (fun x => Step4CoW.SideW.bodyTime (n x) (k x) (ℓ' x)) := by
  unfold Step4CoW.SideW.bodyTime; fun_prop

/-- `Step4CoW.SideW.time` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `r`, `β`, `ℓ`, `ℓ'`. -/
@[fun_prop]
theorem Step4CoW.SideW.time_polyB {n k r β ℓ ℓ' : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hr : PolyB sz r) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) (hℓ' : PolyB sz ℓ') :
    PolyB sz (fun x => Step4CoW.SideW.time (n x) (k x) (r x) (β x) (ℓ x) (ℓ' x)) := by
  unfold Step4CoW.SideW.time; fun_prop

/-- `Step4CoW.ProjFListW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `r`, `β`, `ℓ`. -/
@[fun_prop]
theorem Step4CoW.ProjFListW.alloc_polyB {n k r β ℓ : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hr : PolyB sz r) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => Step4CoW.ProjFListW.alloc (n x) (k x) (r x) (β x) (ℓ x)) := by
  unfold Step4CoW.ProjFListW.alloc; fun_prop

/-- `Step4CoW.KeyFilterW.alloc` is polynomial (`PolyB`) for `PolyB` `k`, `ℓ`. -/
@[fun_prop]
theorem Step4CoW.KeyFilterW.alloc_polyB {k ℓ : α → ℕ} (hk : PolyB sz k) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => Step4CoW.KeyFilterW.alloc (k x) (ℓ x)) := by
  unfold Step4CoW.KeyFilterW.alloc; fun_prop

/-- `Step4CoW.SideW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `r`, `β`, `ℓ`, `ℓ'`. -/
@[fun_prop]
theorem Step4CoW.SideW.alloc_polyB {n k r β ℓ ℓ' : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hr : PolyB sz r) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) (hℓ' : PolyB sz ℓ') :
    PolyB sz (fun x => Step4CoW.SideW.alloc (n x) (k x) (r x) (β x) (ℓ x) (ℓ' x)) := by
  unfold Step4CoW.SideW.alloc; fun_prop

/-- `Step4CoW.BwdW.stepTime` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `d`, `b`, `β`. -/
@[fun_prop]
theorem Step4CoW.BwdW.stepTime_polyB {n n' d b β : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hd : PolyB sz d) (hb : PolyB sz b) (hβ : PolyB sz β) :
    PolyB sz (fun x => Step4CoW.BwdW.stepTime (n x) (n' x) (d x) (b x) (β x)) := by
  unfold Step4CoW.BwdW.stepTime; fun_prop

/-- `Step4CoW.BwdW.time` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `d`, `b`, `β`, `k`. -/
@[fun_prop]
theorem Step4CoW.BwdW.time_polyB {n n' d b β k : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hd : PolyB sz d) (hb : PolyB sz b) (hβ : PolyB sz β) (hk : PolyB sz k) :
    PolyB sz (fun x => Step4CoW.BwdW.time (n x) (n' x) (d x) (b x) (β x) (k x)) := by
  unfold Step4CoW.BwdW.time; fun_prop

/-- `Step4CoW.BwdW.stepAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `d`, `b`, `β`. -/
@[fun_prop]
theorem Step4CoW.BwdW.stepAlloc_polyB {n n' d b β : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hd : PolyB sz d) (hb : PolyB sz b) (hβ : PolyB sz β) :
    PolyB sz (fun x => Step4CoW.BwdW.stepAlloc (n x) (n' x) (d x) (b x) (β x)) := by
  unfold Step4CoW.BwdW.stepAlloc; fun_prop

/-- `Step4CoW.BwdW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `d`, `b`, `β`, `k`. -/
@[fun_prop]
theorem Step4CoW.BwdW.alloc_polyB {n n' d b β k : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hd : PolyB sz d) (hb : PolyB sz b) (hβ : PolyB sz β) (hk : PolyB sz k) :
    PolyB sz (fun x => Step4CoW.BwdW.alloc (n x) (n' x) (d x) (b x) (β x) (k x)) := by
  unfold Step4CoW.BwdW.alloc; fun_prop

/-! ### `Cost/Step4Bounds2.lean` -/

/-- `Step4Bounds.sideBound` is polynomial (`PolyB`) for `PolyB` `m`, `A`, `r`, `H`. -/
@[fun_prop]
theorem Step4Bounds.sideBound_polyB {m A r H : α → ℕ} (hm : PolyB sz m) (hA : PolyB sz A)
    (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => Step4Bounds.sideBound (m x) (A x) (r x) (H x)) := by
  unfold Step4Bounds.sideBound; fun_prop

/-- `Step4Bounds.startBound` is polynomial (`PolyB`) for fixed `cH` and `PolyB` `n`, `n'`, `A`, `H`.
-/
@[fun_prop]
theorem Step4Bounds.startBound_polyB (cH : ℕ) {n n' A H : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hH : PolyB sz H) :
    PolyB sz (fun x => Step4Bounds.startBound cH (n x) (n' x) (A x) (H x)) := by
  unfold Step4Bounds.startBound; fun_prop

/-- `Step4Bounds.pairBound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `H`. -/
@[fun_prop]
theorem Step4Bounds.pairBound_polyB {n n' A H : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hH : PolyB sz H) :
    PolyB sz (fun x => Step4Bounds.pairBound (n x) (n' x) (A x) (H x)) := by
  unfold Step4Bounds.pairBound; fun_prop

/-- `Step4Bounds.reqBound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `H`. -/
@[fun_prop]
theorem Step4Bounds.reqBound_polyB {n n' H : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hH : PolyB sz H) :
    PolyB sz (fun x => Step4Bounds.reqBound (n x) (n' x) (H x)) := by
  unfold Step4Bounds.reqBound; fun_prop

/-- `Step4Bounds.bwdBound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `H`, `FH`. -/
@[fun_prop]
theorem Step4Bounds.bwdBound_polyB {n n' A H FH : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hH : PolyB sz H) (hFH : PolyB sz FH) :
    PolyB sz (fun x => Step4Bounds.bwdBound (n x) (n' x) (A x) (H x) (FH x)) := by
  unfold Step4Bounds.bwdBound; fun_prop

/-- `Step4Bounds.rebLBound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `H`, `AH`. -/
@[fun_prop]
theorem Step4Bounds.rebLBound_polyB {n n' H AH : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hH : PolyB sz H) (hAH : PolyB sz AH) :
    PolyB sz (fun x => Step4Bounds.rebLBound (n x) (n' x) (H x) (AH x)) := by
  unfold Step4Bounds.rebLBound; fun_prop

/-- `Step4Bounds.finBound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `H`, `FH`, `AH`,
`BA`. -/
@[fun_prop]
theorem Step4Bounds.finBound_polyB {n n' A H FH AH BA : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hH : PolyB sz H) (hFH : PolyB sz FH) (hAH : PolyB sz AH)
    (hBA : PolyB sz BA) :
    PolyB sz (fun x => Step4Bounds.finBound (n x) (n' x) (A x) (H x) (FH x) (AH x) (BA x)) := by
  unfold Step4Bounds.finBound; fun_prop

/-- `Step4Bounds.advBound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `H`, `FH`, `AH`,
`BA`. -/
@[fun_prop]
theorem Step4Bounds.advBound_polyB {n n' A H FH AH BA : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hH : PolyB sz H) (hFH : PolyB sz FH) (hAH : PolyB sz AH)
    (hBA : PolyB sz BA) :
    PolyB sz (fun x => Step4Bounds.advBound (n x) (n' x) (A x) (H x) (FH x) (AH x) (BA x)) := by
  unfold Step4Bounds.advBound; fun_prop

/-- `Step4Bounds.labelBound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `H`, `FH`, `AH`,
`PB`, `BA`. -/
@[fun_prop]
theorem Step4Bounds.labelBound_polyB {n n' A H FH AH PB BA : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hH : PolyB sz H) (hFH : PolyB sz FH) (hAH : PolyB sz AH)
    (hPB : PolyB sz PB) (hBA : PolyB sz BA) :
    PolyB sz (fun x => Step4Bounds.labelBound (n x) (n' x) (A x) (H x) (FH x) (AH x) (PB x)
      (BA x)) := by
  unfold Step4Bounds.labelBound; fun_prop

/-- `Step4Bounds.postBound` is polynomial (`PolyB`) for `LogB` `n`. -/
@[fun_prop]
theorem Step4Bounds.postBound_polyB {n : α → ℕ} (hn : LogB sz n) :
    PolyB sz (fun x => Step4Bounds.postBound (n x)) := by
  unfold Step4Bounds.postBound; fun_prop

/-- `Step4Bounds.step4Bound` is polynomial (`PolyB`) for fixed `cH`, `LogB` `n` and `PolyB` `n'`,
`H`, `FH`, `AH`, `PB`, `BA`. -/
@[fun_prop]
theorem Step4Bounds.step4Bound_polyB (cH : ℕ) {n n' H FH AH PB BA : α → ℕ} (hn : LogB sz n)
    (hn' : PolyB sz n') (hH : PolyB sz H) (hFH : PolyB sz FH) (hAH : PolyB sz AH)
    (hPB : PolyB sz PB) (hBA : PolyB sz BA) :
    PolyB sz (fun x => Step4Bounds.step4Bound cH (n x) (n' x) (H x) (FH x) (AH x) (PB x)
      (BA x)) := by
  unfold Step4Bounds.step4Bound; fun_prop

end SingleExponentialLIP.WordRAM
