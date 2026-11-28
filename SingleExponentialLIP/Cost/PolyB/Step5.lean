import SingleExponentialLIP.Cost.PolyB.Step5Glue
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples4
import SingleExponentialLIP.Cost.Step5Bounds
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples7
import SingleExponentialLIP.Cost.Step5Bounds4

/-!
# Growth classes of the word-RAM cost functions: Step 5

Compositional growth lemmas (`Cost/PolyB.lean`), tagged `@[fun_prop]`, for the cost functions of the
tuple phase of Step 5 of Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential Time via the
Geometry of Shortest Vectors* (§3.3, "Spanning stars": Eqs. (15)–(17), Lemmas 5 and 17;
`WordRAM/Machine/Step5Tuples*.lean`: canonical indices, radices, stars, pivot records, decoding,
list comparisons), of the uniform bounds of the Step 5 transitions (`Cost/Step5Bounds.lean`) and of
the table routine of the cosets `M_{z,z'}` of Eq. (16) (`Cost/Step5Bounds4.lean`). Continues
`Cost/PolyB/Step5Glue.lean`.

## Main results

* `F_polyB` for each such cost function `F`, for `PolyB` arguments, except as follows.
* `Step5Bounds.glue2Bound_polyB`, `glue2AllocBound_polyB`, `glueStepBound_polyB`,
  `glueStepAllocBound_polyB`, `glueFoldBound_polyB`, `tupStepBound_polyB`, `pairBound_polyB`:
  `LogB` dimension `n` (the pruning of a gluing step runs on the `3^n` points of Lemma 8).
* `Step5Bounds.mergeBound_polyB`, `enterBound_polyB`, `starBound_polyB`: `LogB` rank `d` (the merge
  of Lemma 17 prunes on `3^d` points).
* **`Step5Bounds.step5Bound_polyB`**: `step5Bound cH MC n n' A T H d m h dL mL FH mP βP PB BM` is
  `PolyB` for a fixed constant `cH` (of the [KB79] code), a fixed membership code `MC`, a `LogB`
  dimension `n` and rank `d`, and `PolyB` `n'`, `A`, `T`, `H`, `m`, `h`, `dL`, `mL`, `FH`, `mP`,
  `βP`, `PB`, `BM`.
* **`Step5Bounds.mtabBound_polyB`**: the bound of the table routine is `PolyB` for fixed `cH`, `MC`,
  a `LogB` dimension `n` and `PolyB` other arguments (the rank `d` only polynomially);
  `Step5Bounds.centDig_polyB`. The closed forms are derived in `Cost/Step5Closed.lean`.

The statements are generated and proved as described in `Cost/PolyB/Step5Groups.lean`.
-/

namespace SingleExponentialLIP.WordRAM

variable {α : Type*} {sz : SizeFun α}

/-! ### `WordRAM/Machine/Step5Tuples.lean` -/

/-- `Step5TuplesW.CanonW.innerTime` is polynomial (`PolyB`) for `PolyB` `k`, `ℓ`. -/
@[fun_prop]
theorem Step5TuplesW.CanonW.innerTime_polyB {k ℓ : α → ℕ} (hk : PolyB sz k) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => Step5TuplesW.CanonW.innerTime (k x) (ℓ x)) := by
  unfold Step5TuplesW.CanonW.innerTime; fun_prop

/-- `Step5TuplesW.CanonW.time` is polynomial (`PolyB`) for `PolyB` `k`, `N`, `ℓ`. -/
@[fun_prop]
theorem Step5TuplesW.CanonW.time_polyB {k N ℓ : α → ℕ} (hk : PolyB sz k) (hN : PolyB sz N)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => Step5TuplesW.CanonW.time (k x) (N x) (ℓ x)) := by
  unfold Step5TuplesW.CanonW.time; fun_prop

/-- `Step5TuplesW.RadixW.time` is polynomial (`PolyB`) for `PolyB` `k`. -/
@[fun_prop]
theorem Step5TuplesW.RadixW.time_polyB {k : α → ℕ} (hk : PolyB sz k) :
    PolyB sz (fun x => Step5TuplesW.RadixW.time (k x)) := by
  unfold Step5TuplesW.RadixW.time; fun_prop

/-- `Step5TuplesW.StarsW.bodyTime` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `k`, `ℓ`, `L`. -/
@[fun_prop]
theorem Step5TuplesW.StarsW.bodyTime_polyB {n A k ℓ L : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hk : PolyB sz k) (hℓ : PolyB sz ℓ) (hL : PolyB sz L) :
    PolyB sz (fun x => Step5TuplesW.StarsW.bodyTime (n x) (A x) (k x) (ℓ x) (L x)) := by
  unfold Step5TuplesW.StarsW.bodyTime; fun_prop

/-- `Step5TuplesW.StarsW.time` is polynomial (`PolyB`) for `PolyB` `n`, `A`, `k`, `ℓ`, `L`. -/
@[fun_prop]
theorem Step5TuplesW.StarsW.time_polyB {n A k ℓ L : α → ℕ} (hn : PolyB sz n) (hA : PolyB sz A)
    (hk : PolyB sz k) (hℓ : PolyB sz ℓ) (hL : PolyB sz L) :
    PolyB sz (fun x => Step5TuplesW.StarsW.time (n x) (A x) (k x) (ℓ x) (L x)) := by
  unfold Step5TuplesW.StarsW.time; fun_prop

/-- `Step5TuplesW.StarsW.stepGrow` is polynomial (`PolyB`) for `PolyB` `A`, `k`. -/
@[fun_prop]
theorem Step5TuplesW.StarsW.stepGrow_polyB {A k : α → ℕ} (hA : PolyB sz A) (hk : PolyB sz k) :
    PolyB sz (fun x => Step5TuplesW.StarsW.stepGrow (A x) (k x)) := by
  unfold Step5TuplesW.StarsW.stepGrow; fun_prop

/-- `Step5TuplesW.StarsW.stepAlloc` is polynomial (`PolyB`) for `PolyB` `A`, `k`, `ℓ`, `L`. -/
@[fun_prop]
theorem Step5TuplesW.StarsW.stepAlloc_polyB {A k ℓ L : α → ℕ} (hA : PolyB sz A) (hk : PolyB sz k)
    (hℓ : PolyB sz ℓ) (hL : PolyB sz L) :
    PolyB sz (fun x => Step5TuplesW.StarsW.stepAlloc (A x) (k x) (ℓ x) (L x)) := by
  unfold Step5TuplesW.StarsW.stepAlloc; fun_prop

/-- `Step5TuplesW.StarsW.alloc` is polynomial (`PolyB`) for `PolyB` `A`, `k`, `ℓ`, `L`. -/
@[fun_prop]
theorem Step5TuplesW.StarsW.alloc_polyB {A k ℓ L : α → ℕ} (hA : PolyB sz A) (hk : PolyB sz k)
    (hℓ : PolyB sz ℓ) (hL : PolyB sz L) :
    PolyB sz (fun x => Step5TuplesW.StarsW.alloc (A x) (k x) (ℓ x) (L x)) := by
  unfold Step5TuplesW.StarsW.alloc; fun_prop

/-- `Step5TuplesW.PivRecsW.time` is polynomial (`PolyB`) for `PolyB` `ns`, `nk`. -/
@[fun_prop]
theorem Step5TuplesW.PivRecsW.time_polyB {ns nk : α → ℕ} (hns : PolyB sz ns) (hnk : PolyB sz nk) :
    PolyB sz (fun x => Step5TuplesW.PivRecsW.time (ns x) (nk x)) := by
  unfold Step5TuplesW.PivRecsW.time; fun_prop

/-- `Step5TuplesW.EraseW.time` is polynomial (`PolyB`) for `PolyB` `l`. -/
@[fun_prop]
theorem Step5TuplesW.EraseW.time_polyB {l : α → ℕ} (hl : PolyB sz l) :
    PolyB sz (fun x => Step5TuplesW.EraseW.time (l x)) := by
  unfold Step5TuplesW.EraseW.time; fun_prop

/-- `Step5TuplesW.DecodeW.time` is polynomial (`PolyB`) for `PolyB` `k`, `N`. -/
@[fun_prop]
theorem Step5TuplesW.DecodeW.time_polyB {k N : α → ℕ} (hk : PolyB sz k) (hN : PolyB sz N) :
    PolyB sz (fun x => Step5TuplesW.DecodeW.time (k x) (N x)) := by
  unfold Step5TuplesW.DecodeW.time; fun_prop

/-! ### `WordRAM/Machine/Step5Tuples4.lean` -/

/-- `Step5TuplesW.CSnocW.time` is polynomial (`PolyB`) for `PolyB` `na`. -/
@[fun_prop]
theorem Step5TuplesW.CSnocW.time_polyB {na : α → ℕ} (hna : PolyB sz na) :
    PolyB sz (fun x => Step5TuplesW.CSnocW.time (na x)) := by
  unfold Step5TuplesW.CSnocW.time; fun_prop

/-- `Step5TuplesW.CSnocW.alloc` is polynomial (`PolyB`) for `PolyB` `na`. -/
@[fun_prop]
theorem Step5TuplesW.CSnocW.alloc_polyB {na : α → ℕ} (hna : PolyB sz na) :
    PolyB sz (fun x => Step5TuplesW.CSnocW.alloc (na x)) := by
  unfold Step5TuplesW.CSnocW.alloc; fun_prop

/-! ### `Cost/Step5Bounds.lean` -/

/-- `Step5Bounds.frameBound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `H`. -/
@[fun_prop]
theorem Step5Bounds.frameBound_polyB {n n' A H : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hH : PolyB sz H) :
    PolyB sz (fun x => Step5Bounds.frameBound (n x) (n' x) (A x) (H x)) := by
  unfold Step5Bounds.frameBound; fun_prop

/-- `Step5Bounds.triplesBound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `H`. -/
@[fun_prop]
theorem Step5Bounds.triplesBound_polyB {n n' A H : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hH : PolyB sz H) :
    PolyB sz (fun x => Step5Bounds.triplesBound (n x) (n' x) (A x) (H x)) := by
  unfold Step5Bounds.triplesBound; fun_prop

/-- `Step5Bounds.ctxBound` is polynomial (`PolyB`) for fixed `cH` and `PolyB` `n`, `n'`, `A`, `T`,
`H`. -/
@[fun_prop]
theorem Step5Bounds.ctxBound_polyB (cH : ℕ) {n n' A T H : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hT : PolyB sz T) (hH : PolyB sz H) :
    PolyB sz (fun x => Step5Bounds.ctxBound cH (n x) (n' x) (A x) (T x) (H x)) := by
  unfold Step5Bounds.ctxBound; fun_prop

/-- `Step5Bounds.tupFrontBound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `T`, `H`. -/
@[fun_prop]
theorem Step5Bounds.tupFrontBound_polyB {n n' A T H : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hT : PolyB sz T) (hH : PolyB sz H) :
    PolyB sz (fun x => Step5Bounds.tupFrontBound (n x) (n' x) (A x) (T x) (H x)) := by
  unfold Step5Bounds.tupFrontBound; fun_prop

/-- `Step5Bounds.valBits` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `H`. -/
@[fun_prop]
theorem Step5Bounds.valBits_polyB {n n' H : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hH : PolyB sz H) :
    PolyB sz (fun x => Step5Bounds.valBits (n x) (n' x) (H x)) := by
  unfold Step5Bounds.valBits; fun_prop

/-- `Step5Bounds.gbHt` is polynomial (`PolyB`) for `PolyB` `n`, `a`, `H`. -/
@[fun_prop]
theorem Step5Bounds.gbHt_polyB {n a H : α → ℕ} (hn : PolyB sz n) (ha : PolyB sz a)
    (hH : PolyB sz H) :
    PolyB sz (fun x => Step5Bounds.gbHt (n x) (a x) (H x)) := by
  unfold Step5Bounds.gbHt; fun_prop

/-- `Step5Bounds.glue2Bound` is polynomial (`PolyB`) for fixed `cH`, `MC`, `LogB` `n` and `PolyB`
`n'`, `a₁`, `a₂`, `H`, `d`, `m`, `h`, `mP`, `βP`, `PB`. -/
@[fun_prop]
theorem Step5Bounds.glue2Bound_polyB (cH : ℕ) {MO : Algorithm.MembershipOracle}
    (MC : MembershipCode MO) {n n' a₁ a₂ H d m h mP βP PB : α → ℕ} (hn : LogB sz n)
    (hn' : PolyB sz n') (ha₁ : PolyB sz a₁) (ha₂ : PolyB sz a₂) (hH : PolyB sz H) (hd : PolyB sz d)
    (hm : PolyB sz m) (hh : PolyB sz h) (hmP : PolyB sz mP) (hβP : PolyB sz βP)
    (hPB : PolyB sz PB) :
    PolyB sz (fun x => Step5Bounds.glue2Bound cH MC (n x) (n' x) (a₁ x) (a₂ x) (H x) (d x) (m x)
      (h x) (mP x) (βP x) (PB x)) := by
  unfold Step5Bounds.glue2Bound; fun_prop

/-- `Step5Bounds.glueStepBound` is polynomial (`PolyB`) for fixed `cH`, `MC`, `LogB` `n` and `PolyB`
`n'`, `A`, `H`, `d`, `m`, `h`, `mP`, `βP`, `PB`. -/
@[fun_prop]
theorem Step5Bounds.glueStepBound_polyB (cH : ℕ) {MO : Algorithm.MembershipOracle}
    (MC : MembershipCode MO) {n n' A H d m h mP βP PB : α → ℕ} (hn : LogB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hH : PolyB sz H) (hd : PolyB sz d) (hm : PolyB sz m) (hh : PolyB sz h)
    (hmP : PolyB sz mP) (hβP : PolyB sz βP) (hPB : PolyB sz PB) :
    PolyB sz (fun x => Step5Bounds.glueStepBound cH MC (n x) (n' x) (A x) (H x) (d x) (m x) (h x)
      (mP x) (βP x) (PB x)) := by
  unfold Step5Bounds.glueStepBound; fun_prop

/-- `Step5Bounds.glue2AllocBound` is polynomial (`PolyB`) for fixed `cH`, `MC`, `LogB` `n` and
`PolyB` `n'`, `a₁`, `a₂`, `H`, `d`, `m`, `h`, `mP`, `βP`, `PB`. -/
@[fun_prop]
theorem Step5Bounds.glue2AllocBound_polyB (cH : ℕ) {MO : Algorithm.MembershipOracle}
    (MC : MembershipCode MO) {n n' a₁ a₂ H d m h mP βP PB : α → ℕ} (hn : LogB sz n)
    (hn' : PolyB sz n') (ha₁ : PolyB sz a₁) (ha₂ : PolyB sz a₂) (hH : PolyB sz H) (hd : PolyB sz d)
    (hm : PolyB sz m) (hh : PolyB sz h) (hmP : PolyB sz mP) (hβP : PolyB sz βP)
    (hPB : PolyB sz PB) :
    PolyB sz (fun x => Step5Bounds.glue2AllocBound cH MC (n x) (n' x) (a₁ x) (a₂ x) (H x) (d x)
      (m x) (h x) (mP x) (βP x) (PB x)) := by
  unfold Step5Bounds.glue2AllocBound; fun_prop

/-- `Step5Bounds.glueStepAllocBound` is polynomial (`PolyB`) for fixed `cH`, `MC`, `LogB` `n` and
`PolyB` `n'`, `A`, `H`, `d`, `m`, `h`, `mP`, `βP`, `PB`. -/
@[fun_prop]
theorem Step5Bounds.glueStepAllocBound_polyB (cH : ℕ) {MO : Algorithm.MembershipOracle}
    (MC : MembershipCode MO) {n n' A H d m h mP βP PB : α → ℕ} (hn : LogB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hH : PolyB sz H) (hd : PolyB sz d) (hm : PolyB sz m) (hh : PolyB sz h)
    (hmP : PolyB sz mP) (hβP : PolyB sz βP) (hPB : PolyB sz PB) :
    PolyB sz (fun x => Step5Bounds.glueStepAllocBound cH MC (n x) (n' x) (A x) (H x) (d x) (m x)
      (h x) (mP x) (βP x) (PB x)) := by
  unfold Step5Bounds.glueStepAllocBound; fun_prop

/-- `Step5Bounds.glueFoldBound` is polynomial (`PolyB`) for fixed `cH`, `MC`, `LogB` `n` and `PolyB`
`n'`, `A`, `H`, `d`, `m`, `h`, `mP`, `βP`, `PB`. -/
@[fun_prop]
theorem Step5Bounds.glueFoldBound_polyB (cH : ℕ) {MO : Algorithm.MembershipOracle}
    (MC : MembershipCode MO) {n n' A H d m h mP βP PB : α → ℕ} (hn : LogB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hH : PolyB sz H) (hd : PolyB sz d) (hm : PolyB sz m) (hh : PolyB sz h)
    (hmP : PolyB sz mP) (hβP : PolyB sz βP) (hPB : PolyB sz PB) :
    PolyB sz (fun x => Step5Bounds.glueFoldBound cH MC (n x) (n' x) (A x) (H x) (d x) (m x) (h x)
      (mP x) (βP x) (PB x)) := by
  unfold Step5Bounds.glueFoldBound; fun_prop

/-- `Step5Bounds.tupStepBound` is polynomial (`PolyB`) for fixed `cH`, `MC`, `LogB` `n` and `PolyB`
`n'`, `A`, `T`, `H`, `d`, `m`, `h`, `mP`, `βP`, `PB`. -/
@[fun_prop]
theorem Step5Bounds.tupStepBound_polyB (cH : ℕ) {MO : Algorithm.MembershipOracle}
    (MC : MembershipCode MO) {n n' A T H d m h mP βP PB : α → ℕ} (hn : LogB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hT : PolyB sz T) (hH : PolyB sz H) (hd : PolyB sz d)
    (hm : PolyB sz m) (hh : PolyB sz h) (hmP : PolyB sz mP) (hβP : PolyB sz βP)
    (hPB : PolyB sz PB) :
    PolyB sz (fun x => Step5Bounds.tupStepBound cH MC (n x) (n' x) (A x) (T x) (H x) (d x) (m x)
      (h x) (mP x) (βP x) (PB x)) := by
  unfold Step5Bounds.tupStepBound; fun_prop

/-- `Step5Bounds.mergeBound` is polynomial (`PolyB`) for fixed `MC`, `LogB` `d` and `PolyB` `n'`,
`h`, `m`, `T`. -/
@[fun_prop]
theorem Step5Bounds.mergeBound_polyB {MO : Algorithm.MembershipOracle} (MC : MembershipCode MO)
    {n' d h m T : α → ℕ} (hn' : PolyB sz n') (hd : LogB sz d) (hh : PolyB sz h) (hm : PolyB sz m)
    (hT : PolyB sz T) :
    PolyB sz (fun x => Step5Bounds.mergeBound MC (n' x) (d x) (h x) (m x) (T x)) := by
  unfold Step5Bounds.mergeBound; fun_prop

/-- `Step5Bounds.enterBound` is polynomial (`PolyB`) for fixed `cH`, `MC`, `LogB` `n`, `d` and
`PolyB` `n'`, `A`, `T`, `H`, `m`, `h`, `mP`, `βP`, `PB`, `BM`. -/
@[fun_prop]
theorem Step5Bounds.enterBound_polyB (cH : ℕ) {MO : Algorithm.MembershipOracle}
    (MC : MembershipCode MO) {n n' A T H d m h mP βP PB BM : α → ℕ} (hn : LogB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hT : PolyB sz T) (hH : PolyB sz H) (hd : LogB sz d)
    (hm : PolyB sz m) (hh : PolyB sz h) (hmP : PolyB sz mP) (hβP : PolyB sz βP) (hPB : PolyB sz PB)
    (hBM : PolyB sz BM) :
    PolyB sz (fun x => Step5Bounds.enterBound cH MC (n x) (n' x) (A x) (T x) (H x) (d x) (m x) (h x)
      (mP x) (βP x) (PB x) (BM x)) := by
  unfold Step5Bounds.enterBound; fun_prop

/-- `Step5Bounds.cosetBound` is polynomial (`PolyB`) for fixed `cH` and `PolyB` `n`, `n'`, `A`, `H`,
`d`, `m`, `dL`, `mL`, `FH`, `mP`, `PB`. -/
@[fun_prop]
theorem Step5Bounds.cosetBound_polyB (cH : ℕ) {n n' A H d m dL mL FH mP PB : α → ℕ}
    (hn : PolyB sz n) (hn' : PolyB sz n') (hA : PolyB sz A) (hH : PolyB sz H) (hd : PolyB sz d)
    (hm : PolyB sz m) (hdL : PolyB sz dL) (hmL : PolyB sz mL) (hFH : PolyB sz FH)
    (hmP : PolyB sz mP) (hPB : PolyB sz PB) :
    PolyB sz (fun x => Step5Bounds.cosetBound cH (n x) (n' x) (A x) (H x) (d x) (m x) (dL x) (mL x)
      (FH x) (mP x) (PB x)) := by
  unfold Step5Bounds.cosetBound; fun_prop

/-- `Step5Bounds.starBound` is polynomial (`PolyB`) for fixed `cH`, `MC`, `LogB` `n`, `d` and
`PolyB` `n'`, `A`, `T`, `H`, `m`, `h`, `dL`, `mL`, `FH`, `mP`, `βP`, `PB`. -/
@[fun_prop]
theorem Step5Bounds.starBound_polyB (cH : ℕ) {MO : Algorithm.MembershipOracle}
    (MC : MembershipCode MO) {n n' A T H d m h dL mL FH mP βP PB : α → ℕ} (hn : LogB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hT : PolyB sz T) (hH : PolyB sz H) (hd : LogB sz d)
    (hm : PolyB sz m) (hh : PolyB sz h) (hdL : PolyB sz dL) (hmL : PolyB sz mL) (hFH : PolyB sz FH)
    (hmP : PolyB sz mP) (hβP : PolyB sz βP) (hPB : PolyB sz PB) :
    PolyB sz (fun x => Step5Bounds.starBound cH MC (n x) (n' x) (A x) (T x) (H x) (d x) (m x) (h x)
      (dL x) (mL x) (FH x) (mP x) (βP x) (PB x)) := by
  unfold Step5Bounds.starBound; fun_prop

/-- `Step5Bounds.step5Bound` is polynomial (`PolyB`) for fixed `cH`, `MC`, `LogB` `n`, `d` and
`PolyB` `n'`, `A`, `T`, `H`, `m`, `h`, `dL`, `mL`, `FH`, `mP`, `βP`, `PB`, `BM`. -/
@[fun_prop]
theorem Step5Bounds.step5Bound_polyB (cH : ℕ) {MO : Algorithm.MembershipOracle}
    (MC : MembershipCode MO) {n n' A T H d m h dL mL FH mP βP PB BM : α → ℕ} (hn : LogB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hT : PolyB sz T) (hH : PolyB sz H) (hd : LogB sz d)
    (hm : PolyB sz m) (hh : PolyB sz h) (hdL : PolyB sz dL) (hmL : PolyB sz mL) (hFH : PolyB sz FH)
    (hmP : PolyB sz mP) (hβP : PolyB sz βP) (hPB : PolyB sz PB) (hBM : PolyB sz BM) :
    PolyB sz (fun x => Step5Bounds.step5Bound cH MC (n x) (n' x) (A x) (T x) (H x) (d x) (m x) (h x)
      (dL x) (mL x) (FH x) (mP x) (βP x) (PB x) (BM x)) := by
  unfold Step5Bounds.step5Bound; fun_prop

/-! ### `WordRAM/Machine/Step5Tuples7.lean` -/

/-- `Step5TuplesW.VecListEqW.innerTime` is polynomial (`PolyB`) for `PolyB` `k`, `ℓ`. -/
@[fun_prop]
theorem Step5TuplesW.VecListEqW.innerTime_polyB {k ℓ : α → ℕ} (hk : PolyB sz k) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => Step5TuplesW.VecListEqW.innerTime (k x) (ℓ x)) := by
  unfold Step5TuplesW.VecListEqW.innerTime; fun_prop

/-- `Step5TuplesW.VecListEqW.time` is polynomial (`PolyB`) for `PolyB` `k`, `N`, `ℓ`. -/
@[fun_prop]
theorem Step5TuplesW.VecListEqW.time_polyB {k N ℓ : α → ℕ} (hk : PolyB sz k) (hN : PolyB sz N)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => Step5TuplesW.VecListEqW.time (k x) (N x) (ℓ x)) := by
  unfold Step5TuplesW.VecListEqW.time; fun_prop

/-! ### `Cost/Step5Bounds4.lean` -/

/-- `Step5Bounds.pairCosetBound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `H`. -/
@[fun_prop]
theorem Step5Bounds.pairCosetBound_polyB {n n' H : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hH : PolyB sz H) :
    PolyB sz (fun x => Step5Bounds.pairCosetBound (n x) (n' x) (H x)) := by
  unfold Step5Bounds.pairCosetBound; fun_prop

/-- `Step5Bounds.lookupBound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `NA`, `dB`. -/
@[fun_prop]
theorem Step5Bounds.lookupBound_polyB {n n' A NA dB : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hNA : PolyB sz NA) (hdB : PolyB sz dB) :
    PolyB sz (fun x => Step5Bounds.lookupBound (n x) (n' x) (A x) (NA x) (dB x)) := by
  unfold Step5Bounds.lookupBound; fun_prop

/-- `Step5Bounds.levBound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `H`, `NA`, `dB`,
`mL`. -/
@[fun_prop]
theorem Step5Bounds.levBound_polyB {n n' A H NA dB mL : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hH : PolyB sz H) (hNA : PolyB sz NA) (hdB : PolyB sz dB)
    (hmL : PolyB sz mL) :
    PolyB sz (fun x => Step5Bounds.levBound (n x) (n' x) (A x) (H x) (NA x) (dB x) (mL x)) := by
  unfold Step5Bounds.levBound; fun_prop

/-- `Step5Bounds.piecesBound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `H`, `NA`, `dB`,
`mS`. -/
@[fun_prop]
theorem Step5Bounds.piecesBound_polyB {n n' A H NA dB mS : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hH : PolyB sz H) (hNA : PolyB sz NA) (hdB : PolyB sz dB)
    (hmS : PolyB sz mS) :
    PolyB sz (fun x => Step5Bounds.piecesBound (n x) (n' x) (A x) (H x) (NA x) (dB x) (mS x)) := by
  unfold Step5Bounds.piecesBound; fun_prop

/-- `Step5Bounds.piecesABound` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `H`, `NA`, `dB`,
`mS`. -/
@[fun_prop]
theorem Step5Bounds.piecesABound_polyB {n n' A H NA dB mS : α → ℕ} (hn : PolyB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hH : PolyB sz H) (hNA : PolyB sz NA) (hdB : PolyB sz dB)
    (hmS : PolyB sz mS) :
    PolyB sz (fun x => Step5Bounds.piecesABound (n x) (n' x) (A x) (H x) (NA x) (dB x) (mS x)) := by
  unfold Step5Bounds.piecesABound; fun_prop

/-- `Step5Bounds.pairBound` is polynomial (`PolyB`) for fixed `cH`, `MC`, `LogB` `n` and `PolyB`
`n'`, `A`, `H`, `NA`, `dB`, `mS`, `d`, `m`, `h`, `mP`, `βP`, `PB`. -/
@[fun_prop]
theorem Step5Bounds.pairBound_polyB (cH : ℕ) {MO : Algorithm.MembershipOracle}
    (MC : MembershipCode MO) {n n' A H NA dB mS d m h mP βP PB : α → ℕ} (hn : LogB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hH : PolyB sz H) (hNA : PolyB sz NA) (hdB : PolyB sz dB)
    (hmS : PolyB sz mS) (hd : PolyB sz d) (hm : PolyB sz m) (hh : PolyB sz h) (hmP : PolyB sz mP)
    (hβP : PolyB sz βP) (hPB : PolyB sz PB) :
    PolyB sz (fun x => Step5Bounds.pairBound cH MC (n x) (n' x) (A x) (H x) (NA x) (dB x) (mS x)
      (d x) (m x) (h x) (mP x) (βP x) (PB x)) := by
  unfold Step5Bounds.pairBound; fun_prop

/-- `Step5Bounds.mtabBound` is polynomial (`PolyB`) for fixed `cH`, `MC`, `LogB` `n` and `PolyB`
`n'`, `A`, `H`, `NA`, `dB`, `mS`, `d`, `m`, `h`, `mP`, `βP`, `PB`. -/
@[fun_prop]
theorem Step5Bounds.mtabBound_polyB (cH : ℕ) {MO : Algorithm.MembershipOracle}
    (MC : MembershipCode MO) {n n' A H NA dB mS d m h mP βP PB : α → ℕ} (hn : LogB sz n)
    (hn' : PolyB sz n') (hA : PolyB sz A) (hH : PolyB sz H) (hNA : PolyB sz NA) (hdB : PolyB sz dB)
    (hmS : PolyB sz mS) (hd : PolyB sz d) (hm : PolyB sz m) (hh : PolyB sz h) (hmP : PolyB sz mP)
    (hβP : PolyB sz βP) (hPB : PolyB sz PB) :
    PolyB sz (fun x => Step5Bounds.mtabBound cH MC (n x) (n' x) (A x) (H x) (NA x) (dB x) (mS x)
      (d x) (m x) (h x) (mP x) (βP x) (PB x)) := by
  unfold Step5Bounds.mtabBound; fun_prop

/-- `Step5Bounds.centDig` is polynomial (`PolyB`) for `PolyB` `n`, `n'`, `A`, `H`. -/
@[fun_prop]
theorem Step5Bounds.centDig_polyB {n n' A H : α → ℕ} (hn : PolyB sz n) (hn' : PolyB sz n')
    (hA : PolyB sz A) (hH : PolyB sz H) :
    PolyB sz (fun x => Step5Bounds.centDig (n x) (n' x) (A x) (H x)) := by
  unfold Step5Bounds.centDig; fun_prop

end SingleExponentialLIP.WordRAM
