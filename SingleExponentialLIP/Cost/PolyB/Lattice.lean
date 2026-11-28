import SingleExponentialLIP.Cost.PolyB.LinAlg
import SingleExponentialLIP.WordRAM.Lattice.ShortestShellSqrt
import SingleExponentialLIP.WordRAM.Lattice.ShortestShellRealize
import SingleExponentialLIP.WordRAM.Lattice.ShortestShellRelevant
import SingleExponentialLIP.WordRAM.Lattice.ShortestShell
import SingleExponentialLIP.WordRAM.Lattice.HNF
import SingleExponentialLIP.WordRAM.Lattice.SpanBasis
import SingleExponentialLIP.WordRAM.Lattice.Sections

/-!
# Growth classes of the word-RAM cost functions: lattice routines

Compositional growth lemmas (`Cost/PolyB.lean`), tagged `@[fun_prop]`, for the cost functions of the
lattice routines of the lattice step of Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (Lemma 3, Theorem 2): `WordRAM/Lattice/` with
`ShortestShellSqrt`, `ShortestShellRealize` (Gram realization), `ShortestShellRelevant` (Lemma 2
through [MV13]), `ShortestShell`, `HNF` and `SpanBasis` (Hermite normal forms, [KB79]) and
`Sections` (projected bases). Continues `Cost/PolyB/LinAlg.lean`.

## Main results

* `F_polyB` for each cost function `F` of these modules in the closure of `latticeStepBound`, for
  `PolyB` arguments, except as follows.
* **Magnitude bounds** get `ExpB` conclusions: `SpanBasisW.zBound_expB`
  (`m · m! · 2^{(m n + 1) b m} + 2^{m n b}`), `HNFW.elimBound_expB` (`stageEntryBound k N 2^s`) and
  `HNFW.stageBound_expB` (`hnfRedBound k (k! (2^s)^k)` under `Int.toNat`, by hand: rewritten as a
  natural number, then `fun_prop`).
* Their consumers take `ExpB` hypotheses on these arguments and are polynomial, because the
  magnitudes enter only through `Nat.log` (bit lengths): `HNFOut.sizeL Z = ⌊log₂ Z⌋ + 1`,
  `HNFLift.sizeL k H S = ⌊log₂ ((k + 1)(H + 1)(S + 1))⌋ + 1`, `HNFBack.time`/`alloc` in `R`, `S`,
  `HNFOut.time`/`alloc` in `Z`, and `HNFW.elimBits`, `RelLoopW.solK` (logarithms of Bareiss
  bounds).
* Arguments without hypothesis: `N` of `HNFW.elimBound`, `HNFW.elimBits` (it enters only through
  the second argument of a `min`).

The statements are generated and proved as described in `Cost/PolyB/LinAlg.lean`.
-/

namespace SingleExponentialLIP.WordRAM

variable {α : Type*} {sz : SizeFun α}

/-! ### `WordRAM/Lattice/ShortestShellSqrt.lean` -/

/-- `SqrtListW.bodyTime` is polynomial (`PolyB`) for `PolyB` `b`. -/
@[fun_prop]
theorem SqrtListW.bodyTime_polyB {b : α → ℕ} (hb : PolyB sz b) :
    PolyB sz (fun x => SqrtListW.bodyTime (b x)) := by
  unfold SqrtListW.bodyTime; fun_prop

/-- `SqrtListW.time` is polynomial (`PolyB`) for `PolyB` `b`. -/
@[fun_prop]
theorem SqrtListW.time_polyB {b : α → ℕ} (hb : PolyB sz b) :
    PolyB sz (fun x => SqrtListW.time (b x)) := by
  unfold SqrtListW.time; fun_prop

/-- `SqrtsW.time` is polynomial (`PolyB`) for `PolyB` `r`, `b`. -/
@[fun_prop]
theorem SqrtsW.time_polyB {r b : α → ℕ} (hr : PolyB sz r) (hb : PolyB sz b) :
    PolyB sz (fun x => SqrtsW.time (r x) (b x)) := by
  unfold SqrtsW.time; fun_prop

/-- `ColsW.time` is polynomial (`PolyB`) for `PolyB` `r`, `L`. -/
@[fun_prop]
theorem ColsW.time_polyB {r L : α → ℕ} (hr : PolyB sz r) (hL : PolyB sz L) :
    PolyB sz (fun x => ColsW.time (r x) (L x)) := by
  unfold ColsW.time; fun_prop

/-- `DenProdW.time` is polynomial (`PolyB`) for `PolyB` `k`, `ℓ`. -/
@[fun_prop]
theorem DenProdW.time_polyB {k ℓ : α → ℕ} (hk : PolyB sz k) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => DenProdW.time (k x) (ℓ x)) := by
  unfold DenProdW.time; fun_prop

/-- `SqrtListW.bodyAlloc` is polynomial (`PolyB`) for `PolyB` `b`. -/
@[fun_prop]
theorem SqrtListW.bodyAlloc_polyB {b : α → ℕ} (hb : PolyB sz b) :
    PolyB sz (fun x => SqrtListW.bodyAlloc (b x)) := by
  unfold SqrtListW.bodyAlloc; fun_prop

/-- `SqrtListW.alloc` is polynomial (`PolyB`) for `PolyB` `b`. -/
@[fun_prop]
theorem SqrtListW.alloc_polyB {b : α → ℕ} (hb : PolyB sz b) :
    PolyB sz (fun x => SqrtListW.alloc (b x)) := by
  unfold SqrtListW.alloc; fun_prop

/-- `SqrtsW.alloc` is polynomial (`PolyB`) for `PolyB` `r`, `b`. -/
@[fun_prop]
theorem SqrtsW.alloc_polyB {r b : α → ℕ} (hr : PolyB sz r) (hb : PolyB sz b) :
    PolyB sz (fun x => SqrtsW.alloc (r x) (b x)) := by
  unfold SqrtsW.alloc; fun_prop

/-- `DenProdW.alloc` is polynomial (`PolyB`) for `PolyB` `k`, `ℓ`. -/
@[fun_prop]
theorem DenProdW.alloc_polyB {k ℓ : α → ℕ} (hk : PolyB sz k) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => DenProdW.alloc (k x) (ℓ x)) := by
  unfold DenProdW.alloc; fun_prop

/-! ### `WordRAM/Lattice/ShortestShellRealize.lean` -/

/-- `GramRealizeW.hB` is polynomial (`PolyB`) for `PolyB` `r`, `H`. Not a `fun_prop` lemma:
`GramRealizeW.hB` is reducible, and `fun_prop` unfolds it. -/
theorem GramRealizeW.hB_polyB {r H : α → ℕ} (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => GramRealizeW.hB (r x) (H x)) := by
  unfold GramRealizeW.hB; fun_prop

/-- `GramRealizeW.frontTime` is polynomial (`PolyB`) for `PolyB` `r`, `H`. -/
@[fun_prop]
theorem GramRealizeW.frontTime_polyB {r H : α → ℕ} (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => GramRealizeW.frontTime (r x) (H x)) := by
  unfold GramRealizeW.frontTime; fun_prop

/-- `GramRealizeW.scaleTime` is polynomial (`PolyB`) for `PolyB` `r`, `ℓ`. -/
@[fun_prop]
theorem GramRealizeW.scaleTime_polyB {r ℓ : α → ℕ} (hr : PolyB sz r) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => GramRealizeW.scaleTime (r x) (ℓ x)) := by
  unfold GramRealizeW.scaleTime; fun_prop

/-- `GramRealizeW.ℓB` is polynomial (`PolyB`) for `PolyB` `r`, `H`. Not a `fun_prop` lemma:
`GramRealizeW.ℓB` is reducible, and `fun_prop` unfolds it. -/
theorem GramRealizeW.ℓB_polyB {r H : α → ℕ} (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => GramRealizeW.ℓB (r x) (H x)) := by
  unfold GramRealizeW.ℓB; fun_prop

/-- `FillW.bodyTime` is polynomial (`PolyB`) for `PolyB` `b`, `c`. -/
@[fun_prop]
theorem FillW.bodyTime_polyB {b c : α → ℕ} (hb : PolyB sz b) (hc : PolyB sz c) :
    PolyB sz (fun x => FillW.bodyTime (b x) (c x)) := by
  unfold FillW.bodyTime; fun_prop

/-- `FillW.time` is polynomial (`PolyB`) for `PolyB` `r`, `N`, `b`, `c`. -/
@[fun_prop]
theorem FillW.time_polyB {r N b c : α → ℕ} (hr : PolyB sz r) (hN : PolyB sz N) (hb : PolyB sz b)
    (hc : PolyB sz c) :
    PolyB sz (fun x => FillW.time (r x) (N x) (b x) (c x)) := by
  unfold FillW.time; fun_prop

/-- `GramRealizeW.NB` is polynomial (`PolyB`) for `PolyB` `r`, `H`. Not a `fun_prop` lemma:
`GramRealizeW.NB` is reducible, and `fun_prop` unfolds it. -/
theorem GramRealizeW.NB_polyB {r H : α → ℕ} (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => GramRealizeW.NB (r x) (H x)) := by
  unfold GramRealizeW.NB; fun_prop

/-- `GramRealizeW.cB` is polynomial (`PolyB`) for `PolyB` `r`, `H`. Not a `fun_prop` lemma:
`GramRealizeW.cB` is reducible, and `fun_prop` unfolds it. -/
theorem GramRealizeW.cB_polyB {r H : α → ℕ} (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => GramRealizeW.cB (r x) (H x)) := by
  unfold GramRealizeW.cB; fun_prop

/-- `GramRealizeW.time` is polynomial (`PolyB`) for `PolyB` `r`, `H`. -/
@[fun_prop]
theorem GramRealizeW.time_polyB {r H : α → ℕ} (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => GramRealizeW.time (r x) (H x)) := by
  unfold GramRealizeW.time; fun_prop

/-- `GramRealizeW.frontAlloc` is polynomial (`PolyB`) for `PolyB` `r`, `H`. -/
@[fun_prop]
theorem GramRealizeW.frontAlloc_polyB {r H : α → ℕ} (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => GramRealizeW.frontAlloc (r x) (H x)) := by
  unfold GramRealizeW.frontAlloc; fun_prop

/-- `GramRealizeW.scaleAlloc` is polynomial (`PolyB`) for `PolyB` `r`, `ℓ`. -/
@[fun_prop]
theorem GramRealizeW.scaleAlloc_polyB {r ℓ : α → ℕ} (hr : PolyB sz r) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => GramRealizeW.scaleAlloc (r x) (ℓ x)) := by
  unfold GramRealizeW.scaleAlloc; fun_prop

/-- `FillW.bodyAlloc` is polynomial (`PolyB`) for `PolyB` `b`, `c`. -/
@[fun_prop]
theorem FillW.bodyAlloc_polyB {b c : α → ℕ} (hb : PolyB sz b) (hc : PolyB sz c) :
    PolyB sz (fun x => FillW.bodyAlloc (b x) (c x)) := by
  unfold FillW.bodyAlloc; fun_prop

/-- `FillW.alloc` is polynomial (`PolyB`) for `PolyB` `r`, `N`, `b`, `c`. -/
@[fun_prop]
theorem FillW.alloc_polyB {r N b c : α → ℕ} (hr : PolyB sz r) (hN : PolyB sz N) (hb : PolyB sz b)
    (hc : PolyB sz c) :
    PolyB sz (fun x => FillW.alloc (r x) (N x) (b x) (c x)) := by
  unfold FillW.alloc; fun_prop

/-- `GramRealizeW.alloc` is polynomial (`PolyB`) for `PolyB` `r`, `H`. -/
@[fun_prop]
theorem GramRealizeW.alloc_polyB {r H : α → ℕ} (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => GramRealizeW.alloc (r x) (H x)) := by
  unfold GramRealizeW.alloc; fun_prop

/-! ### `WordRAM/Lattice/ShortestShellRelevant.lean` -/

/-- `RelevantW.HQ` is polynomial (`PolyB`) for `PolyB` `n`, `H`. Not a `fun_prop` lemma:
`RelevantW.HQ` is reducible, and `fun_prop` unfolds it. -/
theorem RelevantW.HQ_polyB {n H : α → ℕ} (hn : PolyB sz n) (hH : PolyB sz H) :
    PolyB sz (fun x => RelevantW.HQ (n x) (H x)) := by
  unfold RelevantW.HQ; fun_prop

/-- `RowGramW.time` is polynomial (`PolyB`) for `PolyB` `r`, `N`, `β`, `ℓ`. -/
@[fun_prop]
theorem RowGramW.time_polyB {r N β ℓ : α → ℕ} (hr : PolyB sz r) (hN : PolyB sz N) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => RowGramW.time (r x) (N x) (β x) (ℓ x)) := by
  unfold RowGramW.time; fun_prop

/-- `RelevantW.hCB` is polynomial (`PolyB`) for `PolyB` `n`, `H`. Not a `fun_prop` lemma:
`RelevantW.hCB` is reducible, and `fun_prop` unfolds it. -/
theorem RelevantW.hCB_polyB {n H : α → ℕ} (hn : PolyB sz n) (hH : PolyB sz H) :
    PolyB sz (fun x => RelevantW.hCB (n x) (H x)) := by
  unfold RelevantW.hCB; fun_prop

/-- `RelevantW.hMB` is polynomial (`PolyB`) for `PolyB` `r`, `n`, `H`. Not a `fun_prop` lemma:
`RelevantW.hMB` is reducible, and `fun_prop` unfolds it. -/
theorem RelevantW.hMB_polyB {r n H : α → ℕ} (hr : PolyB sz r) (hn : PolyB sz n) (hH : PolyB sz H) :
    PolyB sz (fun x => RelevantW.hMB (r x) (n x) (H x)) := by
  unfold RelevantW.hMB; fun_prop

/-- `RelevantW.hVB` is polynomial (`PolyB`) for `PolyB` `r`, `n`, `H`. Not a `fun_prop` lemma:
`RelevantW.hVB` is reducible, and `fun_prop` unfolds it. -/
theorem RelevantW.hVB_polyB {r n H : α → ℕ} (hr : PolyB sz r) (hn : PolyB sz n) (hH : PolyB sz H) :
    PolyB sz (fun x => RelevantW.hVB (r x) (n x) (H x)) := by
  unfold RelevantW.hVB; fun_prop

/-- `RelevantW.βV` is polynomial (`PolyB`) for `PolyB` `r`, `n`, `H`. Not a `fun_prop` lemma:
`RelevantW.βV` is reducible, and `fun_prop` unfolds it. -/
theorem RelevantW.βV_polyB {r n H : α → ℕ} (hr : PolyB sz r) (hn : PolyB sz n) (hH : PolyB sz H) :
    PolyB sz (fun x => RelevantW.βV (r x) (n x) (H x)) := by
  unfold RelevantW.βV; fun_prop

/-- `RelLoopW.solK` is polynomial (`PolyB`) for `PolyB` `r`, `b`. -/
@[fun_prop]
theorem RelLoopW.solK_polyB {r b : α → ℕ} (hr : PolyB sz r) (hb : PolyB sz b) :
    PolyB sz (fun x => RelLoopW.solK (r x) (b x)) := by
  unfold RelLoopW.solK; fun_prop

/-- `RelLoopW.bodyTime` is polynomial (`PolyB`) for `PolyB` `r`, `N`, `n`, `β`, `ℓ`, `b`, `β'`,
`ℓ'`. -/
@[fun_prop]
theorem RelLoopW.bodyTime_polyB {r N n β ℓ b β' ℓ' : α → ℕ} (hr : PolyB sz r) (hN : PolyB sz N)
    (hn : PolyB sz n) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) (hb : PolyB sz b) (hβ' : PolyB sz β')
    (hℓ' : PolyB sz ℓ') :
    PolyB sz (fun x => RelLoopW.bodyTime (r x) (N x) (n x) (β x) (ℓ x) (b x) (β' x) (ℓ' x)) := by
  unfold RelLoopW.bodyTime; fun_prop

/-- `RelLoopW.time` is polynomial (`PolyB`) for `PolyB` `K`, `r`, `N`, `n`, `β`, `ℓ`, `b`, `β'`,
`ℓ'`. -/
@[fun_prop]
theorem RelLoopW.time_polyB {K r N n β ℓ b β' ℓ' : α → ℕ} (hK : PolyB sz K) (hr : PolyB sz r)
    (hN : PolyB sz N) (hn : PolyB sz n) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) (hb : PolyB sz b)
    (hβ' : PolyB sz β') (hℓ' : PolyB sz ℓ') :
    PolyB sz (fun x => RelLoopW.time (K x) (r x) (N x) (n x) (β x) (ℓ x) (b x) (β' x) (ℓ' x)) := by
  unfold RelLoopW.time; fun_prop

/-- `RelevantW.bSB` is polynomial (`PolyB`) for `PolyB` `r`, `n`, `H`. Not a `fun_prop` lemma:
`RelevantW.bSB` is reducible, and `fun_prop` unfolds it. -/
theorem RelevantW.bSB_polyB {r n H : α → ℕ} (hr : PolyB sz r) (hn : PolyB sz n) (hH : PolyB sz H) :
    PolyB sz (fun x => RelevantW.bSB (r x) (n x) (H x)) := by
  unfold RelevantW.bSB; fun_prop

/-- `RelevantW.βC` is polynomial (`PolyB`) for `PolyB` `n`, `H`. Not a `fun_prop` lemma:
`RelevantW.βC` is reducible, and `fun_prop` unfolds it. -/
theorem RelevantW.βC_polyB {n H : α → ℕ} (hn : PolyB sz n) (hH : PolyB sz H) :
    PolyB sz (fun x => RelevantW.βC (n x) (H x)) := by
  unfold RelevantW.βC; fun_prop

/-- `RelevantW.polyTime` is polynomial (`PolyB`) for `PolyB` `n`, `r`, `N`, `K`, `H`. -/
@[fun_prop]
theorem RelevantW.polyTime_polyB {n r N K H : α → ℕ} (hn : PolyB sz n) (hr : PolyB sz r)
    (hN : PolyB sz N) (hK : PolyB sz K) (hH : PolyB sz H) :
    PolyB sz (fun x => RelevantW.polyTime (n x) (r x) (N x) (K x) (H x)) := by
  unfold RelevantW.polyTime; fun_prop

/-- `RowGramW.alloc` is polynomial (`PolyB`) for `PolyB` `r`, `N`, `β`, `ℓ`. -/
@[fun_prop]
theorem RowGramW.alloc_polyB {r N β ℓ : α → ℕ} (hr : PolyB sz r) (hN : PolyB sz N) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => RowGramW.alloc (r x) (N x) (β x) (ℓ x)) := by
  unfold RowGramW.alloc; fun_prop

/-- `RelLoopW.bodyAlloc` is polynomial (`PolyB`) for `PolyB` `r`, `N`, `n`, `β`, `ℓ`, `b`, `β'`,
`ℓ'`. -/
@[fun_prop]
theorem RelLoopW.bodyAlloc_polyB {r N n β ℓ b β' ℓ' : α → ℕ} (hr : PolyB sz r) (hN : PolyB sz N)
    (hn : PolyB sz n) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) (hb : PolyB sz b) (hβ' : PolyB sz β')
    (hℓ' : PolyB sz ℓ') :
    PolyB sz (fun x => RelLoopW.bodyAlloc (r x) (N x) (n x) (β x) (ℓ x) (b x) (β' x) (ℓ' x)) := by
  unfold RelLoopW.bodyAlloc; fun_prop

/-- `RelLoopW.alloc` is polynomial (`PolyB`) for `PolyB` `K`, `r`, `N`, `n`, `β`, `ℓ`, `b`, `β'`,
`ℓ'`. -/
@[fun_prop]
theorem RelLoopW.alloc_polyB {K r N n β ℓ b β' ℓ' : α → ℕ} (hK : PolyB sz K) (hr : PolyB sz r)
    (hN : PolyB sz N) (hn : PolyB sz n) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) (hb : PolyB sz b)
    (hβ' : PolyB sz β') (hℓ' : PolyB sz ℓ') :
    PolyB sz (fun x => RelLoopW.alloc (K x) (r x) (N x) (n x) (β x) (ℓ x) (b x) (β' x) (ℓ' x)) := by
  unfold RelLoopW.alloc; fun_prop

/-- `RelevantW.polyAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `r`, `N`, `K`, `H`. -/
@[fun_prop]
theorem RelevantW.polyAlloc_polyB {n r N K H : α → ℕ} (hn : PolyB sz n) (hr : PolyB sz r)
    (hN : PolyB sz N) (hK : PolyB sz K) (hH : PolyB sz H) :
    PolyB sz (fun x => RelevantW.polyAlloc (n x) (r x) (N x) (K x) (H x)) := by
  unfold RelevantW.polyAlloc; fun_prop

/-! ### `WordRAM/Lattice/ShortestShell.lean` -/

/-- `NormsW.time` is polynomial (`PolyB`) for `PolyB` `K`, `n`, `β`, `ℓ`. -/
@[fun_prop]
theorem NormsW.time_polyB {K n β ℓ : α → ℕ} (hK : PolyB sz K) (hn : PolyB sz n) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => NormsW.time (K x) (n x) (β x) (ℓ x)) := by
  unfold NormsW.time; fun_prop

/-- `ShortestShellW.βR` is polynomial (`PolyB`) for `PolyB` `r`, `n`, `H`. Not a `fun_prop` lemma:
`ShortestShellW.βR` is reducible, and `fun_prop` unfolds it. -/
theorem ShortestShellW.βR_polyB {r n H : α → ℕ} (hr : PolyB sz r) (hn : PolyB sz n)
    (hH : PolyB sz H) :
    PolyB sz (fun x => ShortestShellW.βR (r x) (n x) (H x)) := by
  unfold ShortestShellW.βR; fun_prop

/-- `NormsW.alloc` is polynomial (`PolyB`) for `PolyB` `K`, `n`, `β`, `ℓ`. -/
@[fun_prop]
theorem NormsW.alloc_polyB {K n β ℓ : α → ℕ} (hK : PolyB sz K) (hn : PolyB sz n) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => NormsW.alloc (K x) (n x) (β x) (ℓ x)) := by
  unfold NormsW.alloc; fun_prop

/-- `SelectW.innerTime` is polynomial (`PolyB`) for `PolyB` `D`. -/
@[fun_prop]
theorem SelectW.innerTime_polyB {D : α → ℕ} (hD : PolyB sz D) :
    PolyB sz (fun x => SelectW.innerTime (D x)) := by
  unfold SelectW.innerTime; fun_prop

/-- `SelectW.outerTime` is polynomial (`PolyB`) for `PolyB` `K`, `D`. -/
@[fun_prop]
theorem SelectW.outerTime_polyB {K D : α → ℕ} (hK : PolyB sz K) (hD : PolyB sz D) :
    PolyB sz (fun x => SelectW.outerTime (K x) (D x)) := by
  unfold SelectW.outerTime; fun_prop

/-- `SelectW.time` is polynomial (`PolyB`) for `PolyB` `K`, `D`. -/
@[fun_prop]
theorem SelectW.time_polyB {K D : α → ℕ} (hK : PolyB sz K) (hD : PolyB sz D) :
    PolyB sz (fun x => SelectW.time (K x) (D x)) := by
  unfold SelectW.time; fun_prop

/-- `SelectW.alloc` is polynomial (`PolyB`) for `PolyB` `K`, `D`. -/
@[fun_prop]
theorem SelectW.alloc_polyB {K D : α → ℕ} (hK : PolyB sz K) (hD : PolyB sz D) :
    PolyB sz (fun x => SelectW.alloc (K x) (D x)) := by
  unfold SelectW.alloc; fun_prop

/-! ### `WordRAM/Lattice/HNF.lean` -/

/-- `HNFFront.scanTime` is polynomial (`PolyB`) for `PolyB` `N`. -/
@[fun_prop]
theorem HNFFront.scanTime_polyB {N : α → ℕ} (hN : PolyB sz N) :
    PolyB sz (fun x => HNFFront.scanTime (N x)) := by
  unfold HNFFront.scanTime; fun_prop

/-- `HNFGather.time` is polynomial (`PolyB`) for `PolyB` `n`. -/
@[fun_prop]
theorem HNFGather.time_polyB {n : α → ℕ} (hn : PolyB sz n) :
    PolyB sz (fun x => HNFGather.time (n x)) := by
  unfold HNFGather.time; fun_prop

/-- `HNFFront.time` is polynomial (`PolyB`) for `PolyB` `k`, `N`, `K`. -/
@[fun_prop]
theorem HNFFront.time_polyB {k N K : α → ℕ} (hk : PolyB sz k) (hN : PolyB sz N) (hK : PolyB sz K) :
    PolyB sz (fun x => HNFFront.time (k x) (N x) (K x)) := by
  unfold HNFFront.time; fun_prop

/-- `HNFW.elimBound` is single-exponential (`ExpB`) for `PolyB` `k`, `s` and any `N`. -/
@[fun_prop]
theorem HNFW.elimBound_expB {k N s : α → ℕ} (hk : PolyB sz k) (hs : PolyB sz s) :
    ExpB sz (fun x => HNFW.elimBound (k x) (N x) (s x)) := by
  unfold HNFW.elimBound; fun_prop

/-- `HNFW.elimBits` is polynomial (`PolyB`) for `PolyB` `k`, `s` and any `N`. -/
@[fun_prop]
theorem HNFW.elimBits_polyB {k N s : α → ℕ} (hk : PolyB sz k) (hs : PolyB sz s) :
    PolyB sz (fun x => HNFW.elimBits (k x) (N x) (s x)) := by
  unfold HNFW.elimBits; fun_prop

/-- `HNFRedStep.cellTime` is polynomial (`PolyB`) for `PolyB` `K`. -/
@[fun_prop]
theorem HNFRedStep.cellTime_polyB {K : α → ℕ} (hK : PolyB sz K) :
    PolyB sz (fun x => HNFRedStep.cellTime (K x)) := by
  unfold HNFRedStep.cellTime; fun_prop

/-- `HNFRedStep.quotTime` is polynomial (`PolyB`) for `PolyB` `K`. -/
@[fun_prop]
theorem HNFRedStep.quotTime_polyB {K : α → ℕ} (hK : PolyB sz K) :
    PolyB sz (fun x => HNFRedStep.quotTime (K x)) := by
  unfold HNFRedStep.quotTime; fun_prop

/-- `HNFRedStep.rowTime` is polynomial (`PolyB`) for `PolyB` `n`, `K`. -/
@[fun_prop]
theorem HNFRedStep.rowTime_polyB {n K : α → ℕ} (hn : PolyB sz n) (hK : PolyB sz K) :
    PolyB sz (fun x => HNFRedStep.rowTime (n x) (K x)) := by
  unfold HNFRedStep.rowTime; fun_prop

/-- `HNFRedStep.time` is polynomial (`PolyB`) for `PolyB` `n`, `K`. -/
@[fun_prop]
theorem HNFRedStep.time_polyB {n K : α → ℕ} (hn : PolyB sz n) (hK : PolyB sz K) :
    PolyB sz (fun x => HNFRedStep.time (n x) (K x)) := by
  unfold HNFRedStep.time; fun_prop

/-- `HNFRedLoop.time` is polynomial (`PolyB`) for `PolyB` `n`, `K`. -/
@[fun_prop]
theorem HNFRedLoop.time_polyB {n K : α → ℕ} (hn : PolyB sz n) (hK : PolyB sz K) :
    PolyB sz (fun x => HNFRedLoop.time (n x) (K x)) := by
  unfold HNFRedLoop.time; fun_prop

/-- `HNFLift.dotTime` is polynomial (`PolyB`) for `PolyB` `L`. -/
@[fun_prop]
theorem HNFLift.dotTime_polyB {L : α → ℕ} (hL : PolyB sz L) :
    PolyB sz (fun x => HNFLift.dotTime (L x)) := by
  unfold HNFLift.dotTime; fun_prop

/-- `HNFLift.entryTime` is polynomial (`PolyB`) for `PolyB` `k`, `L`. -/
@[fun_prop]
theorem HNFLift.entryTime_polyB {k L : α → ℕ} (hk : PolyB sz k) (hL : PolyB sz L) :
    PolyB sz (fun x => HNFLift.entryTime (k x) (L x)) := by
  unfold HNFLift.entryTime; fun_prop

/-- `HNFLift.rowTime` is polynomial (`PolyB`) for `PolyB` `k`, `N`, `L`. -/
@[fun_prop]
theorem HNFLift.rowTime_polyB {k N L : α → ℕ} (hk : PolyB sz k) (hN : PolyB sz N)
    (hL : PolyB sz L) :
    PolyB sz (fun x => HNFLift.rowTime (k x) (N x) (L x)) := by
  unfold HNFLift.rowTime; fun_prop

/-- `HNFLift.time` is polynomial (`PolyB`) for `PolyB` `k`, `N`, `L`. -/
@[fun_prop]
theorem HNFLift.time_polyB {k N L : α → ℕ} (hk : PolyB sz k) (hN : PolyB sz N) (hL : PolyB sz L) :
    PolyB sz (fun x => HNFLift.time (k x) (N x) (L x)) := by
  unfold HNFLift.time; fun_prop

/-- `HNFLift.sizeL` is polynomial (`PolyB`) for `ExpB` `k`, `H`, `S`. -/
@[fun_prop]
theorem HNFLift.sizeL_polyB {k H S : α → ℕ} (hk : ExpB sz k) (hH : ExpB sz H) (hS : ExpB sz S) :
    PolyB sz (fun x => HNFLift.sizeL (k x) (H x) (S x)) := by
  unfold HNFLift.sizeL; fun_prop

/-- `HNFBack.time` is polynomial (`PolyB`) for `PolyB` `k`, `N` and `ExpB` `R`, `S`. -/
@[fun_prop]
theorem HNFBack.time_polyB {k N R S : α → ℕ} (hk : PolyB sz k) (hN : PolyB sz N) (hR : ExpB sz R)
    (hS : ExpB sz S) :
    PolyB sz (fun x => HNFBack.time (k x) (N x) (R x) (S x)) := by
  unfold HNFBack.time; fun_prop

/-- `HNFW.stageBound` is single-exponential (`ExpB`) for `PolyB` `k`, `s`. -/
@[fun_prop]
theorem HNFW.stageBound_expB {k s : α → ℕ} (hk : PolyB sz k) (hs : PolyB sz s) :
    ExpB sz (fun x => HNFW.stageBound (k x) (s x)) := by
  -- the integer bound `hnfRedBound` under `Int.toNat`, rewritten as a natural number
  have e : ∀ k s : ℕ, HNFW.stageBound k s = k * (k * Nat.factorial k *
      (Nat.factorial k * (2 ^ s) ^ k) ^ k) * (Nat.factorial k * (2 ^ s) ^ k) := by
    intro k s
    unfold HNFW.stageBound Algorithm.hnfRedBound
    rw [← Int.toNat_natCast (k * (k * Nat.factorial k * (Nat.factorial k * (2 ^ s) ^ k) ^ k) *
      (Nat.factorial k * (2 ^ s) ^ k))]
    push_cast
    rfl
  simp only [e]
  fun_prop

/-- `HNFW.polyTime` is polynomial (`PolyB`) for `PolyB` `k`, `N`, `s`. -/
@[fun_prop]
theorem HNFW.polyTime_polyB {k N s : α → ℕ} (hk : PolyB sz k) (hN : PolyB sz N) (hs : PolyB sz s) :
    PolyB sz (fun x => HNFW.polyTime (k x) (N x) (s x)) := by
  unfold HNFW.polyTime; fun_prop

/-- `HNFFront.alloc` is polynomial (`PolyB`) for `PolyB` `k`, `N`, `K`. -/
@[fun_prop]
theorem HNFFront.alloc_polyB {k N K : α → ℕ} (hk : PolyB sz k) (hN : PolyB sz N) (hK : PolyB sz K) :
    PolyB sz (fun x => HNFFront.alloc (k x) (N x) (K x)) := by
  unfold HNFFront.alloc; fun_prop

/-- `HNFRedStep.cellAlloc` is polynomial (`PolyB`) for `PolyB` `K`. -/
@[fun_prop]
theorem HNFRedStep.cellAlloc_polyB {K : α → ℕ} (hK : PolyB sz K) :
    PolyB sz (fun x => HNFRedStep.cellAlloc (K x)) := by
  unfold HNFRedStep.cellAlloc; fun_prop

/-- `HNFRedStep.quotAlloc` is polynomial (`PolyB`) for `PolyB` `K`. -/
@[fun_prop]
theorem HNFRedStep.quotAlloc_polyB {K : α → ℕ} (hK : PolyB sz K) :
    PolyB sz (fun x => HNFRedStep.quotAlloc (K x)) := by
  unfold HNFRedStep.quotAlloc; fun_prop

/-- `HNFRedStep.rowAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `K`. -/
@[fun_prop]
theorem HNFRedStep.rowAlloc_polyB {n K : α → ℕ} (hn : PolyB sz n) (hK : PolyB sz K) :
    PolyB sz (fun x => HNFRedStep.rowAlloc (n x) (K x)) := by
  unfold HNFRedStep.rowAlloc; fun_prop

/-- `HNFRedStep.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `K`. -/
@[fun_prop]
theorem HNFRedStep.alloc_polyB {n K : α → ℕ} (hn : PolyB sz n) (hK : PolyB sz K) :
    PolyB sz (fun x => HNFRedStep.alloc (n x) (K x)) := by
  unfold HNFRedStep.alloc; fun_prop

/-- `HNFRedLoop.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `K`. -/
@[fun_prop]
theorem HNFRedLoop.alloc_polyB {n K : α → ℕ} (hn : PolyB sz n) (hK : PolyB sz K) :
    PolyB sz (fun x => HNFRedLoop.alloc (n x) (K x)) := by
  unfold HNFRedLoop.alloc; fun_prop

/-- `HNFLift.dotAlloc` is polynomial (`PolyB`) for `PolyB` `L`. -/
@[fun_prop]
theorem HNFLift.dotAlloc_polyB {L : α → ℕ} (hL : PolyB sz L) :
    PolyB sz (fun x => HNFLift.dotAlloc (L x)) := by
  unfold HNFLift.dotAlloc; fun_prop

/-- `HNFLift.entryAlloc` is polynomial (`PolyB`) for `PolyB` `k`, `L`. -/
@[fun_prop]
theorem HNFLift.entryAlloc_polyB {k L : α → ℕ} (hk : PolyB sz k) (hL : PolyB sz L) :
    PolyB sz (fun x => HNFLift.entryAlloc (k x) (L x)) := by
  unfold HNFLift.entryAlloc; fun_prop

/-- `HNFLift.alloc` is polynomial (`PolyB`) for `PolyB` `k`, `N`, `L`. -/
@[fun_prop]
theorem HNFLift.alloc_polyB {k N L : α → ℕ} (hk : PolyB sz k) (hN : PolyB sz N) (hL : PolyB sz L) :
    PolyB sz (fun x => HNFLift.alloc (k x) (N x) (L x)) := by
  unfold HNFLift.alloc; fun_prop

/-- `HNFBack.alloc` is polynomial (`PolyB`) for `PolyB` `k`, `N` and `ExpB` `R`, `S`. -/
@[fun_prop]
theorem HNFBack.alloc_polyB {k N R S : α → ℕ} (hk : PolyB sz k) (hN : PolyB sz N) (hR : ExpB sz R)
    (hS : ExpB sz S) :
    PolyB sz (fun x => HNFBack.alloc (k x) (N x) (R x) (S x)) := by
  unfold HNFBack.alloc; fun_prop

/-- `HNFW.polyAlloc` is polynomial (`PolyB`) for `PolyB` `k`, `N`, `s`. -/
@[fun_prop]
theorem HNFW.polyAlloc_polyB {k N s : α → ℕ} (hk : PolyB sz k) (hN : PolyB sz N) (hs : PolyB sz s) :
    PolyB sz (fun x => HNFW.polyAlloc (k x) (N x) (s x)) := by
  unfold HNFW.polyAlloc; fun_prop

/-! ### `WordRAM/Lattice/SpanBasis.lean` -/

/-- `SpanBasisW.augSize` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `S`. -/
@[fun_prop]
theorem SpanBasisW.augSize_polyB {m n S : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n)
    (hS : PolyB sz S) :
    PolyB sz (fun x => SpanBasisW.augSize (m x) (n x) (S x)) := by
  unfold SpanBasisW.augSize; fun_prop

/-- `HNFDen.cellTime` is polynomial (`PolyB`) for `PolyB` `L`. -/
@[fun_prop]
theorem HNFDen.cellTime_polyB {L : α → ℕ} (hL : PolyB sz L) :
    PolyB sz (fun x => HNFDen.cellTime (L x)) := by
  unfold HNFDen.cellTime; fun_prop

/-- `HNFDen.sizeL` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `b`. -/
@[fun_prop]
theorem HNFDen.sizeL_polyB {m n b : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n) (hb : PolyB sz b) :
    PolyB sz (fun x => HNFDen.sizeL (m x) (n x) (b x)) := by
  unfold HNFDen.sizeL; fun_prop

/-- `HNFDen.time` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `b`. -/
@[fun_prop]
theorem HNFDen.time_polyB {m n b : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n) (hb : PolyB sz b) :
    PolyB sz (fun x => HNFDen.time (m x) (n x) (b x)) := by
  unfold HNFDen.time; fun_prop

/-- `HNFAug.cellTime` is polynomial (`PolyB`) for `PolyB` `L`. -/
@[fun_prop]
theorem HNFAug.cellTime_polyB {L : α → ℕ} (hL : PolyB sz L) :
    PolyB sz (fun x => HNFAug.cellTime (L x)) := by
  unfold HNFAug.cellTime; fun_prop

/-- `HNFAug.sizeL` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `b`. -/
@[fun_prop]
theorem HNFAug.sizeL_polyB {m n b : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n) (hb : PolyB sz b) :
    PolyB sz (fun x => HNFAug.sizeL (m x) (n x) (b x)) := by
  unfold HNFAug.sizeL; fun_prop

/-- `HNFAug.time` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `b`. -/
@[fun_prop]
theorem HNFAug.time_polyB {m n b : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n) (hb : PolyB sz b) :
    PolyB sz (fun x => HNFAug.time (m x) (n x) (b x)) := by
  unfold HNFAug.time; fun_prop

/-- `HNFOut.entryTime` is polynomial (`PolyB`) for `PolyB` `L`. -/
@[fun_prop]
theorem HNFOut.entryTime_polyB {L : α → ℕ} (hL : PolyB sz L) :
    PolyB sz (fun x => HNFOut.entryTime (L x)) := by
  unfold HNFOut.entryTime; fun_prop

/-- `HNFOut.sizeL` is polynomial (`PolyB`) for `ExpB` `Z`. -/
@[fun_prop]
theorem HNFOut.sizeL_polyB {Z : α → ℕ} (hZ : ExpB sz Z) :
    PolyB sz (fun x => HNFOut.sizeL (Z x)) := by
  unfold HNFOut.sizeL; fun_prop

/-- `HNFOut.time` is polynomial (`PolyB`) for `PolyB` `m`, `n` and `ExpB` `Z`. -/
@[fun_prop]
theorem HNFOut.time_polyB {m n Z : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n) (hZ : ExpB sz Z) :
    PolyB sz (fun x => HNFOut.time (m x) (n x) (Z x)) := by
  unfold HNFOut.time; fun_prop

/-- `SpanBasisW.zBound` is single-exponential (`ExpB`) for `PolyB` `m`, `n`, `b`. -/
@[fun_prop]
theorem SpanBasisW.zBound_expB {m n b : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n)
    (hb : PolyB sz b) :
    ExpB sz (fun x => SpanBasisW.zBound (m x) (n x) (b x)) := by
  unfold SpanBasisW.zBound; fun_prop

/-- `SpanBasisW.polyTime` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `S`. -/
@[fun_prop]
theorem SpanBasisW.polyTime_polyB {m n S : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n)
    (hS : PolyB sz S) :
    PolyB sz (fun x => SpanBasisW.polyTime (m x) (n x) (S x)) := by
  unfold SpanBasisW.polyTime; fun_prop

/-- `HNFDen.cellAlloc` is polynomial (`PolyB`) for `PolyB` `L`. -/
@[fun_prop]
theorem HNFDen.cellAlloc_polyB {L : α → ℕ} (hL : PolyB sz L) :
    PolyB sz (fun x => HNFDen.cellAlloc (L x)) := by
  unfold HNFDen.cellAlloc; fun_prop

/-- `HNFDen.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `b`. -/
@[fun_prop]
theorem HNFDen.alloc_polyB {m n b : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n) (hb : PolyB sz b) :
    PolyB sz (fun x => HNFDen.alloc (m x) (n x) (b x)) := by
  unfold HNFDen.alloc; fun_prop

/-- `HNFAug.cellAlloc` is polynomial (`PolyB`) for `PolyB` `L`. -/
@[fun_prop]
theorem HNFAug.cellAlloc_polyB {L : α → ℕ} (hL : PolyB sz L) :
    PolyB sz (fun x => HNFAug.cellAlloc (L x)) := by
  unfold HNFAug.cellAlloc; fun_prop

/-- `HNFAug.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `b`. -/
@[fun_prop]
theorem HNFAug.alloc_polyB {m n b : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n) (hb : PolyB sz b) :
    PolyB sz (fun x => HNFAug.alloc (m x) (n x) (b x)) := by
  unfold HNFAug.alloc; fun_prop

/-- `HNFOut.entryAlloc` is polynomial (`PolyB`) for `PolyB` `L`. -/
@[fun_prop]
theorem HNFOut.entryAlloc_polyB {L : α → ℕ} (hL : PolyB sz L) :
    PolyB sz (fun x => HNFOut.entryAlloc (L x)) := by
  unfold HNFOut.entryAlloc; fun_prop

/-- `HNFOut.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `n` and `ExpB` `Z`. -/
@[fun_prop]
theorem HNFOut.alloc_polyB {m n Z : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n) (hZ : ExpB sz Z) :
    PolyB sz (fun x => HNFOut.alloc (m x) (n x) (Z x)) := by
  unfold HNFOut.alloc; fun_prop

/-- `SpanBasisW.polyAlloc` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `S`. -/
@[fun_prop]
theorem SpanBasisW.polyAlloc_polyB {m n S : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n)
    (hS : PolyB sz S) :
    PolyB sz (fun x => SpanBasisW.polyAlloc (m x) (n x) (S x)) := by
  unfold SpanBasisW.polyAlloc; fun_prop

/-! ### `WordRAM/Lattice/Sections.lean` -/

/-- `SectionsW.entryBound` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `r`. -/
@[fun_prop]
theorem SectionsW.entryBound_polyB {n k r : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hr : PolyB sz r) :
    PolyB sz (fun x => SectionsW.entryBound (n x) (k x) (r x)) := by
  unfold SectionsW.entryBound; fun_prop

/-- `SectionsW.projHt` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `r`, `H`. -/
@[fun_prop]
theorem SectionsW.projHt_polyB {n k r H : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => SectionsW.projHt (n x) (k x) (r x) (H x)) := by
  unfold SectionsW.projHt; fun_prop

/-- `ProjBasisW.projSize` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `r`, `H`. -/
@[fun_prop]
theorem ProjBasisW.projSize_polyB {n k r H : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => ProjBasisW.projSize (n x) (k x) (r x) (H x)) := by
  unfold ProjBasisW.projSize; fun_prop

/-- `ProjListW.time` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `r`, `β`, `ℓ`. -/
@[fun_prop]
theorem ProjListW.time_polyB {n k r β ℓ : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hr : PolyB sz r) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ProjListW.time (n x) (k x) (r x) (β x) (ℓ x)) := by
  unfold ProjListW.time; fun_prop

/-- `ProjBasisW.polyTime` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `r`, `H`. -/
@[fun_prop]
theorem ProjBasisW.polyTime_polyB {n k r H : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => ProjBasisW.polyTime (n x) (k x) (r x) (H x)) := by
  unfold ProjBasisW.polyTime; fun_prop

/-- `ProjListW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `r`, `β`, `ℓ`. -/
@[fun_prop]
theorem ProjListW.alloc_polyB {n k r β ℓ : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hr : PolyB sz r) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ProjListW.alloc (n x) (k x) (r x) (β x) (ℓ x)) := by
  unfold ProjListW.alloc; fun_prop

/-- `ProjBasisW.polyAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `r`, `H`. -/
@[fun_prop]
theorem ProjBasisW.polyAlloc_polyB {n k r H : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => ProjBasisW.polyAlloc (n x) (k x) (r x) (H x)) := by
  unfold ProjBasisW.polyAlloc; fun_prop

end SingleExponentialLIP.WordRAM
