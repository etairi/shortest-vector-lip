import SingleExponentialLIP.Cost.PolyB.Lattice
import SingleExponentialLIP.WordRAM.Machine.LatticeCo
import SingleExponentialLIP.WordRAM.Machine.ShellCo
import SingleExponentialLIP.Cost.LatticeStepBounds

/-!
# Growth classes of the word-RAM cost functions: the lattice step

Compositional growth lemmas (`Cost/PolyB.lean`), tagged `@[fun_prop]`, for the explicit parts of the
lattice step's transition bounds (Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors* with Lemma 3 and Theorem 2): `LatticeCoW.sidePoly`, `cmpPoly`,
`quotPoly` and their helpers (`WordRAM/Machine/LatticeCo.lean`), `ShellCoW.singCost`
(`WordRAM/Machine/ShellCo.lean`), and the uniform bounds `startBound`, `resumeRestBound`,
`relBound`, `levelBound`, `latticeStepBound` of `Cost/LatticeStepBounds.lean`. Continues
`Cost/PolyB/Lattice.lean`.

## Main results

* `LatticeCoW.relCount_polyB`: `relCount r = 2 (2^r − 1)` (Lemma 2's bound on the relevant vectors)
  is `PolyB` for `LogB` ranks `r`; so are `shellSize`, `sidePoly` in `r`. (`relCount`, `relHt`,
  `shellSize` and `sqMinBits` are reducible: their lemmas are not `fun_prop` lemmas, as `fun_prop`
  unfolds them.)
* `LatticeCoW.sidePoly_polyB`, `quotPoly_polyB` (fixed [KB79] constant `c`), `cmpPoly_polyB`.
* **`LatticeStepBounds.latticeStepBound_polyB`**: `latticeStepBound cV cH n n' r H PB` is `PolyB`
  for fixed `cV`, `cH` (the constants of the [MV13] and [KB79] codes), `LogB` `n` and `r` (they
  occur in exponents: `citedExpPolyBound cV r _ = 2^{cV r} …`, `relCount r`, `4^{n + 1}`) and
  `PolyB` `n'`, `H`, `PB`. The closed form is derived in `Cost/LatticeStepClosed.lean`.

The statements are generated and proved as described in `Cost/PolyB/LinAlg.lean`.
-/

namespace SingleExponentialLIP.WordRAM

variable {α : Type*} {sz : SizeFun α}

/-! ### `WordRAM/Machine/LatticeCo.lean` -/

/-- `LatticeCoW.relCount` is polynomial (`PolyB`) for `LogB` `r`. Not a `fun_prop` lemma:
`LatticeCoW.relCount` is reducible, and `fun_prop` unfolds it. -/
theorem LatticeCoW.relCount_polyB {r : α → ℕ} (hr : LogB sz r) :
    PolyB sz (fun x => LatticeCoW.relCount (r x)) := by
  unfold LatticeCoW.relCount; fun_prop

/-- `LatticeCoW.relHt` is polynomial (`PolyB`) for `PolyB` `m`, `r`, `H`. Not a `fun_prop` lemma:
`LatticeCoW.relHt` is reducible, and `fun_prop` unfolds it. -/
theorem LatticeCoW.relHt_polyB {m r H : α → ℕ} (hm : PolyB sz m) (hr : PolyB sz r)
    (hH : PolyB sz H) :
    PolyB sz (fun x => LatticeCoW.relHt (m x) (r x) (H x)) := by
  unfold LatticeCoW.relHt; fun_prop

/-- `LatticeCoW.shellSize` is polynomial (`PolyB`) for `LogB` `r` and `PolyB` `m`, `H`. Not a
`fun_prop` lemma: `LatticeCoW.shellSize` is reducible, and `fun_prop` unfolds it. -/
theorem LatticeCoW.shellSize_polyB {m r H : α → ℕ} (hm : PolyB sz m) (hr : LogB sz r)
    (hH : PolyB sz H) :
    PolyB sz (fun x => LatticeCoW.shellSize (m x) (r x) (H x)) := by
  unfold LatticeCoW.shellSize; fun_prop

/-- `LatticeCoW.sidePoly` is polynomial (`PolyB`) for fixed `c`, `LogB` `r` and `PolyB` `m`, `H`. -/
@[fun_prop]
theorem LatticeCoW.sidePoly_polyB (c : ℕ) {m r H : α → ℕ} (hm : PolyB sz m) (hr : LogB sz r)
    (hH : PolyB sz H) :
    PolyB sz (fun x => LatticeCoW.sidePoly c (m x) (r x) (H x)) := by
  unfold LatticeCoW.sidePoly; fun_prop

/-- `LatticeCoW.sqMinBits` is polynomial (`PolyB`) for `PolyB` `m`, `r`, `H`. Not a `fun_prop`
lemma: `LatticeCoW.sqMinBits` is reducible, and `fun_prop` unfolds it. -/
theorem LatticeCoW.sqMinBits_polyB {m r H : α → ℕ} (hm : PolyB sz m) (hr : PolyB sz r)
    (hH : PolyB sz H) :
    PolyB sz (fun x => LatticeCoW.sqMinBits (m x) (r x) (H x)) := by
  unfold LatticeCoW.sqMinBits; fun_prop

/-- `LatticeCoW.cmpPoly` is polynomial (`PolyB`) for `PolyB` `m`, `r`, `H`, `m'`, `r'`, `H'`. -/
@[fun_prop]
theorem LatticeCoW.cmpPoly_polyB {m r H m' r' H' : α → ℕ} (hm : PolyB sz m) (hr : PolyB sz r)
    (hH : PolyB sz H) (hm' : PolyB sz m') (hr' : PolyB sz r') (hH' : PolyB sz H') :
    PolyB sz (fun x => LatticeCoW.cmpPoly (m x) (r x) (H x) (m' x) (r' x) (H' x)) := by
  unfold LatticeCoW.cmpPoly; fun_prop

/-- `LatticeCoW.quotPoly` is polynomial (`PolyB`) for fixed `c` and `PolyB` `m`, `k`, `r`, `H`. -/
@[fun_prop]
theorem LatticeCoW.quotPoly_polyB (c : ℕ) {m k r H : α → ℕ} (hm : PolyB sz m) (hk : PolyB sz k)
    (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => LatticeCoW.quotPoly c (m x) (k x) (r x) (H x)) := by
  unfold LatticeCoW.quotPoly; fun_prop

/-! ### `WordRAM/Machine/ShellCo.lean` -/

/-- `ShellCoW.SingletonsW.time` is polynomial (`PolyB`) for `PolyB` `A`. -/
@[fun_prop]
theorem ShellCoW.SingletonsW.time_polyB {A : α → ℕ} (hA : PolyB sz A) :
    PolyB sz (fun x => ShellCoW.SingletonsW.time (A x)) := by
  unfold ShellCoW.SingletonsW.time; fun_prop

/-- `ShellCoW.SingletonsW.alloc` is polynomial (`PolyB`) for `PolyB` `A`. -/
@[fun_prop]
theorem ShellCoW.SingletonsW.alloc_polyB {A : α → ℕ} (hA : PolyB sz A) :
    PolyB sz (fun x => ShellCoW.SingletonsW.alloc (A x)) := by
  unfold ShellCoW.SingletonsW.alloc; fun_prop

/-- `ShellCoW.singCost` is polynomial (`PolyB`) for `PolyB` `A`. -/
@[fun_prop]
theorem ShellCoW.singCost_polyB {A : α → ℕ} (hA : PolyB sz A) :
    PolyB sz (fun x => ShellCoW.singCost (A x)) := by
  unfold ShellCoW.singCost; fun_prop

/-! ### `Cost/LatticeStepBounds.lean` -/

/-- `LatticeStepBounds.startBound` is polynomial (`PolyB`) for fixed `cV`, `cH`, `LogB` `r` and
`PolyB` `n`, `n'`, `H`. -/
@[fun_prop]
theorem LatticeStepBounds.startBound_polyB (cV cH : ℕ) {n n' r H : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hr : LogB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => LatticeStepBounds.startBound cV cH (n x) (n' x) (r x) (H x)) := by
  unfold LatticeStepBounds.startBound; fun_prop

/-- `LatticeStepBounds.resumeRestBound` is polynomial (`PolyB`) for fixed `cV`, `cH`, `LogB` `r` and
`PolyB` `n`, `n'`, `H`. -/
@[fun_prop]
theorem LatticeStepBounds.resumeRestBound_polyB (cV cH : ℕ) {n n' r H : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hr : LogB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => LatticeStepBounds.resumeRestBound cV cH (n x) (n' x) (r x) (H x)) := by
  unfold LatticeStepBounds.resumeRestBound; fun_prop

/-- `LatticeStepBounds.relBound` is polynomial (`PolyB`) for fixed `cV`, `LogB` `r` and `PolyB` `m`,
`H`. -/
@[fun_prop]
theorem LatticeStepBounds.relBound_polyB (cV : ℕ) {m r H : α → ℕ} (hm : PolyB sz m) (hr : LogB sz r)
    (hH : PolyB sz H) :
    PolyB sz (fun x => LatticeStepBounds.relBound cV (m x) (r x) (H x)) := by
  unfold LatticeStepBounds.relBound; fun_prop

/-- `LatticeStepBounds.levelBound` is polynomial (`PolyB`) for fixed `cV`, `LogB` `n`, `r` and
`PolyB` `n'`, `H`, `PB`. -/
@[fun_prop]
theorem LatticeStepBounds.levelBound_polyB (cV : ℕ) {n n' r H PB : α → ℕ} (hn : LogB sz n)
    (hn' : PolyB sz n') (hr : LogB sz r) (hH : PolyB sz H) (hPB : PolyB sz PB) :
    PolyB sz (fun x => LatticeStepBounds.levelBound cV (n x) (n' x) (r x) (H x) (PB x)) := by
  unfold LatticeStepBounds.levelBound; fun_prop

/-- `LatticeStepBounds.latticeStepBound` is polynomial (`PolyB`) for fixed `cV`, `cH`, `LogB` `n`,
`r` and `PolyB` `n'`, `H`, `PB`. -/
@[fun_prop]
theorem LatticeStepBounds.latticeStepBound_polyB (cV cH : ℕ) {n n' r H PB : α → ℕ} (hn : LogB sz n)
    (hn' : PolyB sz n') (hr : LogB sz r) (hH : PolyB sz H) (hPB : PolyB sz PB) :
    PolyB sz (fun x => LatticeStepBounds.latticeStepBound cV cH (n x) (n' x) (r x) (H x)
      (PB x)) := by
  unfold LatticeStepBounds.latticeStepBound; fun_prop

end SingleExponentialLIP.WordRAM
