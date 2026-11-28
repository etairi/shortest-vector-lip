import SingleExponentialLIP.Cost.PolyB.ShellCosets
import SingleExponentialLIP.Cost.ShellStepBounds
import SingleExponentialLIP.Cost.ShellStepBounds2

/-!
# Growth classes of the word-RAM cost functions: the shell step

Compositional growth lemmas (`Cost/PolyB.lean`, `Cost/PolyB/LogLog.lean`), tagged `@[fun_prop]`, for
the uniform bounds of the shell transitions of Algorithm 1.1 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors* (`Cost/ShellStepBounds2.lean`) and the
bound `baseA` on the points of the base cases (`Cost/ShellStepBounds.lean`). Continues
`Cost/PolyB/ShellCosets.lean`.

## Main results

* **`ShellStepBounds.baseA_expLogLogB`**: `baseA D = 2^{2 g(D)}`, `g(D) = max 8 ⌈log₂ 2D⌉³`, is
  `ExpLogLogB` for an `ExpLogLogB` (for example `LogB`) `D`: `⌊log₂ (baseA D)⌋ = 2 g(D)` is
  polylogarithmic in `D`.
* `ShellStepBounds.baseBound_polyB`: the base cases of Step 1 are `PolyB` for a fixed code `CG` of
  [Bab16], a fixed [KB79] constant `cH` and an `ExpLogLogB` number of points `A`.
* `ShellStepBounds.branchBound_polyB` (`ExpB` in the block parameter `D`), `step3Bound_polyB`,
  `finishBound_polyB`, `rebBound_polyB`, `spanTimeBound_polyB`, `spanAllocBound_polyB`,
  `sectBound_polyB`, `prodBound_polyB`.
* **`ShellStepBounds.shellStepBound_polyB`**: `shellStepBound CG cS cO cH n n' H FH PB B4 B5` is
  `PolyB` for a fixed code `CG`, fixed constants `cS`, `cH` (of the [FSG23] and [KB79] codes), a
  `LogB` dimension `n` (in `blockA n` and `baseA n`) and `PolyB` `cO`, `n'`, `H`, `FH`, `PB`, `B4`,
  `B5`. The closed form is derived in `Cost/ShellStepClosed.lean`.

The statements are generated and proved as described in `Cost/PolyB/ShellData.lean`.
-/

namespace SingleExponentialLIP.WordRAM

variable {α : Type*} {sz : SizeFun α}

/-! ### `Cost/ShellStepBounds.lean` -/

/-- `ShellStepBounds.baseA` is exponential in a `LogLogB` function (`ExpLogLogB`) for `ExpLogLogB`
`D`. -/
@[fun_prop]
theorem ShellStepBounds.baseA_expLogLogB {D : α → ℕ} (hD : ExpLogLogB sz D) :
    ExpLogLogB sz (fun x => ShellStepBounds.baseA (D x)) := by
  unfold ShellStepBounds.baseA; fun_prop

/-! ### `Cost/ShellStepBounds2.lean` -/

/-- `ShellStepBounds.listSize` is polynomial (`PolyB`) for `PolyB` `m`, `A`, `h`. -/
@[fun_prop]
theorem ShellStepBounds.listSize_polyB {m A h : α → ℕ} (hm : PolyB sz m) (hA : PolyB sz A)
    (hh : PolyB sz h) :
    PolyB sz (fun x => ShellStepBounds.listSize (m x) (A x) (h x)) := by
  unfold ShellStepBounds.listSize; fun_prop

/-- `ShellStepBounds.spanTimeBound` is polynomial (`PolyB`) for fixed `c` and `PolyB` `m`, `A`, `h`.
-/
@[fun_prop]
theorem ShellStepBounds.spanTimeBound_polyB (c : ℕ) {m A h : α → ℕ} (hm : PolyB sz m)
    (hA : PolyB sz A) (hh : PolyB sz h) :
    PolyB sz (fun x => ShellStepBounds.spanTimeBound c (m x) (A x) (h x)) := by
  unfold ShellStepBounds.spanTimeBound; fun_prop

/-- `ShellStepBounds.spanAllocBound` is polynomial (`PolyB`) for fixed `c` and `PolyB` `m`, `A`,
`h`. -/
@[fun_prop]
theorem ShellStepBounds.spanAllocBound_polyB (c : ℕ) {m A h : α → ℕ} (hm : PolyB sz m)
    (hA : PolyB sz A) (hh : PolyB sz h) :
    PolyB sz (fun x => ShellStepBounds.spanAllocBound c (m x) (A x) (h x)) := by
  unfold ShellStepBounds.spanAllocBound; fun_prop

/-- `ShellStepBounds.branchBound` is polynomial (`PolyB`) for fixed `cS`, `PolyB` `cO`, `n`, `n'`,
`A`, `d`, `H` and `ExpB` `D`. -/
@[fun_prop]
theorem ShellStepBounds.branchBound_polyB (cS : ℕ) {cO n n' A d H D : α → ℕ} (hcO : PolyB sz cO)
    (hn : PolyB sz n) (hn' : PolyB sz n') (hA : PolyB sz A) (hd : PolyB sz d) (hH : PolyB sz H)
    (hD : ExpB sz D) :
    PolyB sz (fun x => ShellStepBounds.branchBound cS (cO x) (n x) (n' x) (A x) (d x) (H x)
      (D x)) := by
  unfold ShellStepBounds.branchBound; fun_prop

/-- `ShellStepBounds.baseBound` is polynomial (`PolyB`) for fixed `CG`, `cH`, `ExpLogLogB` `A` and
`PolyB` `n`, `n'`, `d`, `H`. -/
@[fun_prop]
theorem ShellStepBounds.baseBound_polyB {GO : Algorithm.GraphIsoOracle} (CG : GraphIsoCode GO)
    (cH : ℕ) {n n' A d H : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n') (hA : ExpLogLogB sz A)
    (hd : PolyB sz d) (hH : PolyB sz H) :
    PolyB sz (fun x => ShellStepBounds.baseBound CG cH (n x) (n' x) (A x) (d x) (H x)) := by
  unfold ShellStepBounds.baseBound; fun_prop

/-- `ShellStepBounds.sectBound` is polynomial (`PolyB`) for fixed `c` and `PolyB` `m`, `k`, `r`,
`H`. -/
@[fun_prop]
theorem ShellStepBounds.sectBound_polyB (c : ℕ) {m k r H : α → ℕ} (hm : PolyB sz m)
    (hk : PolyB sz k) (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => ShellStepBounds.sectBound c (m x) (k x) (r x) (H x)) := by
  unfold ShellStepBounds.sectBound; fun_prop

/-- `ShellStepBounds.step3Bound` is polynomial (`PolyB`) for fixed `c` and `PolyB` `n`, `n'`, `d`,
`H`. -/
@[fun_prop]
theorem ShellStepBounds.step3Bound_polyB (c : ℕ) {n n' d H : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hd : PolyB sz d) (hH : PolyB sz H) :
    PolyB sz (fun x => ShellStepBounds.step3Bound c (n x) (n' x) (d x) (H x)) := by
  unfold ShellStepBounds.step3Bound; fun_prop

/-- `ShellStepBounds.prodBound` is polynomial (`PolyB`) for `PolyB` `n`. -/
@[fun_prop]
theorem ShellStepBounds.prodBound_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun x => ShellStepBounds.prodBound (n x)) := by
  unfold ShellStepBounds.prodBound; fun_prop

/-- `ShellStepBounds.rebBound` is polynomial (`PolyB`) for fixed `cH` and `PolyB` `n`, `n'`, `A`,
`H`, `FH`. -/
@[fun_prop]
theorem ShellStepBounds.rebBound_polyB (cH : ℕ) {n n' A H FH : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hH : PolyB sz H) (hFH : PolyB sz FH) :
    PolyB sz (fun x => ShellStepBounds.rebBound cH (n x) (n' x) (A x) (H x) (FH x)) := by
  unfold ShellStepBounds.rebBound; fun_prop

/-- `ShellStepBounds.finishBound` is polynomial (`PolyB`) for fixed `cH` and `PolyB` `n`, `n'`, `A`,
`H`, `FH`, `PB`. -/
@[fun_prop]
theorem ShellStepBounds.finishBound_polyB (cH : ℕ) {n n' A H FH PB : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hH : PolyB sz H) (hFH : PolyB sz FH)
    (hPB : PolyB sz PB) :
    PolyB sz (fun x => ShellStepBounds.finishBound cH (n x) (n' x) (A x) (H x) (FH x) (PB x)) := by
  unfold ShellStepBounds.finishBound; fun_prop

/-- `ShellStepBounds.shellStepBound` is polynomial (`PolyB`) for fixed `CG`, `cS`, `cH`, `LogB` `n`
and `PolyB` `cO`, `n'`, `H`, `FH`, `PB`, `B4`, `B5`. -/
@[fun_prop]
theorem ShellStepBounds.shellStepBound_polyB {GO : Algorithm.GraphIsoOracle} (CG : GraphIsoCode GO)
    (cS : ℕ) (cH : ℕ) {cO n n' H FH PB B4 B5 : α → ℕ} (hcO : PolyB sz cO) (hn : LogB sz n)
    (hn' : PolyB sz n') (hH : PolyB sz H) (hFH : PolyB sz FH) (hPB : PolyB sz PB)
    (hB4 : PolyB sz B4) (hB5 : PolyB sz B5) :
    PolyB sz (fun x => ShellStepBounds.shellStepBound CG cS (cO x) cH (n x) (n' x) (H x) (FH x)
      (PB x) (B4 x) (B5 x)) := by
  unfold ShellStepBounds.shellStepBound; fun_prop

end SingleExponentialLIP.WordRAM
