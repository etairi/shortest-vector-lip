import SingleExponentialLIP.Cost.PolyB
import SingleExponentialLIP.WordRAM.Bignum.Mul
import SingleExponentialLIP.WordRAM.Bignum.Int
import SingleExponentialLIP.WordRAM.LinAlg.Bareiss
import SingleExponentialLIP.WordRAM.Bignum.Rat
import SingleExponentialLIP.WordRAM.LinAlg.RatSolve
import SingleExponentialLIP.WordRAM.OracleContracts
import SingleExponentialLIP.WordRAM.LinAlg.RatVec
import SingleExponentialLIP.WordRAM.LinAlg.Proj
import SingleExponentialLIP.Cost.LDLHeights
import SingleExponentialLIP.WordRAM.LinAlg.GramRealize

/-!
# Growth classes of the word-RAM cost functions: arithmetic and linear algebra

The cost bounds of the lattice step of Algorithm 1.1 of *Lattice Isomorphism in Single-Exponential
Time via the Geometry of Shortest Vectors* (Lemma 3, Theorem 2; `latticeStepBound` in
`Cost/LatticeStepBounds.lean`) are compositions of the library's cost functions. This file and
`Cost/PolyB/Lattice.lean`, `Cost/PolyB/LatticeStep.lean` give each cost function in that closure
a compositional growth lemma (`Cost/PolyB.lean`), tagged `@[fun_prop]`. This file covers the
multi-word arithmetic (`WordRAM/Bignum/`: `NatMul`, `IntOfNat`, `RatAdd`, `RatSub`, `RatMul`,
`RatDiv`, `RatMake`, `RatCmp`), the linear algebra (`WordRAM/LinAlg/`: `Bareiss`, `RatSolve`,
`RatVec`, `Proj`, `GramRealize`), the cited contract bounds `citedPolyBound` and
`citedExpPolyBound` (`WordRAM/OracleContracts.lean`), the height bound `ldlHtBound` of
`Cost/LDLHeights.lean` and cslib-frontier's Bareiss entry bound `stageEntryBound`.

## Main results

For a cost function `F` with explicit natural-number arguments, `F_polyB` states
`PolyB sz (fun x => F (g₁ x) … (gₖ x))` for `gᵢ : α → ℕ` in the weakest classes for which it holds
by the rules of `Cost/PolyB.lean`: `PolyB` hypotheses in general, `LogB` for the arguments that
occur in exponents (the `k` of `citedExpPolyBound c k s = 2^{c k} (c (s + 1))^c`), no hypothesis for
arguments that are only subtracted or are the second argument of a `min`, and fixed natural numbers
for the constants of cited codes (the `c` of `citedPolyBound c s = (c (s + 1))^c`). The magnitude
bound `stageEntryBound m n B = (min m n + 1)! (B + 1)^{min m n + 1}` gets `stageEntryBound_expB`, an
`ExpB` conclusion for `PolyB` `m` and `ExpB` `B`; it is used only through `Nat.log`. All other
functions of this file are `PolyB` for `PolyB` arguments.

## Method

The statements are generated (`docs/tools/costpoly-gen`: `Gen.lean` infers the classes from the
definitions, `assemble.py` prints the lemmas in an order where callees come first), and each lemma
is proved by `unfold F; fun_prop`, with the lemmas of the functions `F` calls. The lemmas about
reducible definitions (`ldlHtBound` here; `GramRealizeW.hB`, `NB`, `RelevantW.HQ`, … in
`Cost/PolyB/Lattice.lean`) are not tagged `@[fun_prop]`, since `fun_prop` unfolds them (see
`Cost/PolyB.lean`).
-/

namespace SingleExponentialLIP.WordRAM

variable {α : Type*} {sz : SizeFun α}

/-! ### `CslibFrontier.Algorithms.LinearAlgebra.BareissElimination` -/

/-- `Cslib.LinearAlgebra.stageEntryBound` is single-exponential (`ExpB`) for `PolyB` `m`, `ExpB` `B`
and any `n`. -/
@[fun_prop]
theorem stageEntryBound_expB {m n B : α → ℕ} (hm : PolyB sz m) (hB : ExpB sz B) :
    ExpB sz (fun x => Cslib.LinearAlgebra.stageEntryBound (m x) (n x) (B x)) := by
  unfold Cslib.LinearAlgebra.stageEntryBound; fun_prop

/-! ### `WordRAM/Bignum/Mul.lean` -/

/-- `NatMul.time` is polynomial (`PolyB`) for `PolyB` `la`, `lb`. -/
@[fun_prop]
theorem NatMul.time_polyB {la lb : α → ℕ} (hla : PolyB sz la) (hlb : PolyB sz lb) :
    PolyB sz (fun x => NatMul.time (la x) (lb x)) := by
  unfold NatMul.time; fun_prop

/-- `NatMul.alloc` is polynomial (`PolyB`) for `PolyB` `la`, `lb`. -/
@[fun_prop]
theorem NatMul.alloc_polyB {la lb : α → ℕ} (hla : PolyB sz la) (hlb : PolyB sz lb) :
    PolyB sz (fun x => NatMul.alloc (la x) (lb x)) := by
  unfold NatMul.alloc; fun_prop

/-! ### `WordRAM/Bignum/Int.lean` -/

/-- `IntOfNat.time` is polynomial (`PolyB`) for `PolyB` `la`. -/
@[fun_prop]
theorem IntOfNat.time_polyB {la : α → ℕ} (hla : PolyB sz la) :
    PolyB sz (fun x => IntOfNat.time (la x)) := by
  unfold IntOfNat.time; fun_prop

/-- `IntOfNat.alloc` is polynomial (`PolyB`) for `PolyB` `la`. -/
@[fun_prop]
theorem IntOfNat.alloc_polyB {la : α → ℕ} (hla : PolyB sz la) :
    PolyB sz (fun x => IntOfNat.alloc (la x)) := by
  unfold IntOfNat.alloc; fun_prop

/-! ### `WordRAM/LinAlg/Bareiss.lean` -/

/-- `BareissEntry.time` is polynomial (`PolyB`) for `PolyB` `K`. -/
@[fun_prop]
theorem BareissEntry.time_polyB {K : α → ℕ} (hK : PolyB sz K) :
    PolyB sz (fun x => BareissEntry.time (K x)) := by
  unfold BareissEntry.time; fun_prop

/-- `BareissStepW.time` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `K`. -/
@[fun_prop]
theorem BareissStepW.time_polyB {m n K : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n)
    (hK : PolyB sz K) :
    PolyB sz (fun x => BareissStepW.time (m x) (n x) (K x)) := by
  unfold BareissStepW.time; fun_prop

/-- `BareissElimColsW.time` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `colLimit`, `K`. -/
@[fun_prop]
theorem BareissElimColsW.time_polyB {m n colLimit K : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n)
    (hcolLimit : PolyB sz colLimit) (hK : PolyB sz K) :
    PolyB sz (fun x => BareissElimColsW.time (m x) (n x) (colLimit x) (K x)) := by
  unfold BareissElimColsW.time; fun_prop

/-- `BareissEntry.alloc` is polynomial (`PolyB`) for `PolyB` `K`. -/
@[fun_prop]
theorem BareissEntry.alloc_polyB {K : α → ℕ} (hK : PolyB sz K) :
    PolyB sz (fun x => BareissEntry.alloc (K x)) := by
  unfold BareissEntry.alloc; fun_prop

/-- `BareissStepW.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `K`. -/
@[fun_prop]
theorem BareissStepW.alloc_polyB {m n K : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n)
    (hK : PolyB sz K) :
    PolyB sz (fun x => BareissStepW.alloc (m x) (n x) (K x)) := by
  unfold BareissStepW.alloc; fun_prop

/-- `BareissElimColsW.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `colLimit`, `K`. -/
@[fun_prop]
theorem BareissElimColsW.alloc_polyB {m n colLimit K : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n)
    (hcolLimit : PolyB sz colLimit) (hK : PolyB sz K) :
    PolyB sz (fun x => BareissElimColsW.alloc (m x) (n x) (colLimit x) (K x)) := by
  unfold BareissElimColsW.alloc; fun_prop

/-! ### `WordRAM/Bignum/Rat.lean` -/

/-- `RatMul.time` is polynomial (`PolyB`) for `PolyB` `n`, `l`. -/
@[fun_prop]
theorem RatMul.time_polyB {n l : α → ℕ} (hn : PolyB sz n) (hl : PolyB sz l) :
    PolyB sz (fun x => RatMul.time (n x) (l x)) := by
  unfold RatMul.time; fun_prop

/-- `RatAdd.time` is polynomial (`PolyB`) for `PolyB` `n`, `l`. -/
@[fun_prop]
theorem RatAdd.time_polyB {n l : α → ℕ} (hn : PolyB sz n) (hl : PolyB sz l) :
    PolyB sz (fun x => RatAdd.time (n x) (l x)) := by
  unfold RatAdd.time; fun_prop

/-- `RatDiv.time` is polynomial (`PolyB`) for `PolyB` `n`, `l`. -/
@[fun_prop]
theorem RatDiv.time_polyB {n l : α → ℕ} (hn : PolyB sz n) (hl : PolyB sz l) :
    PolyB sz (fun x => RatDiv.time (n x) (l x)) := by
  unfold RatDiv.time; fun_prop

/-- `RatSub.time` is polynomial (`PolyB`) for `PolyB` `n`, `l`. -/
@[fun_prop]
theorem RatSub.time_polyB {n l : α → ℕ} (hn : PolyB sz n) (hl : PolyB sz l) :
    PolyB sz (fun x => RatSub.time (n x) (l x)) := by
  unfold RatSub.time; fun_prop

/-- `RatMake.time` is polynomial (`PolyB`) for `PolyB` `n`, `l`. -/
@[fun_prop]
theorem RatMake.time_polyB {n l : α → ℕ} (hn : PolyB sz n) (hl : PolyB sz l) :
    PolyB sz (fun x => RatMake.time (n x) (l x)) := by
  unfold RatMake.time; fun_prop

/-- `RatMul.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `l`. -/
@[fun_prop]
theorem RatMul.alloc_polyB {n l : α → ℕ} (hn : PolyB sz n) (hl : PolyB sz l) :
    PolyB sz (fun x => RatMul.alloc (n x) (l x)) := by
  unfold RatMul.alloc; fun_prop

/-- `RatAdd.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `l`. -/
@[fun_prop]
theorem RatAdd.alloc_polyB {n l : α → ℕ} (hn : PolyB sz n) (hl : PolyB sz l) :
    PolyB sz (fun x => RatAdd.alloc (n x) (l x)) := by
  unfold RatAdd.alloc; fun_prop

/-- `RatDiv.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `l`. -/
@[fun_prop]
theorem RatDiv.alloc_polyB {n l : α → ℕ} (hn : PolyB sz n) (hl : PolyB sz l) :
    PolyB sz (fun x => RatDiv.alloc (n x) (l x)) := by
  unfold RatDiv.alloc; fun_prop

/-- `RatSub.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `l`. -/
@[fun_prop]
theorem RatSub.alloc_polyB {n l : α → ℕ} (hn : PolyB sz n) (hl : PolyB sz l) :
    PolyB sz (fun x => RatSub.alloc (n x) (l x)) := by
  unfold RatSub.alloc; fun_prop

/-- `RatMake.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `l`. -/
@[fun_prop]
theorem RatMake.alloc_polyB {n l : α → ℕ} (hn : PolyB sz n) (hl : PolyB sz l) :
    PolyB sz (fun x => RatMake.alloc (n x) (l x)) := by
  unfold RatMake.alloc; fun_prop

/-- `RatCmp.time` is polynomial (`PolyB`) for `PolyB` `l`. -/
@[fun_prop]
theorem RatCmp.time_polyB {l : α → ℕ} (hl : PolyB sz l) :
    PolyB sz (fun x => RatCmp.time (l x)) := by
  unfold RatCmp.time; fun_prop

/-- `RatCmp.alloc` is polynomial (`PolyB`) for `PolyB` `l`. -/
@[fun_prop]
theorem RatCmp.alloc_polyB {l : α → ℕ} (hl : PolyB sz l) :
    PolyB sz (fun x => RatCmp.alloc (l x)) := by
  unfold RatCmp.alloc; fun_prop

/-! ### `WordRAM/LinAlg/RatSolve.lean` -/

/-- `AugmentW.time` is polynomial (`PolyB`) for `PolyB` `m`, `n`. -/
@[fun_prop]
theorem AugmentW.time_polyB {m n : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n) :
    PolyB sz (fun x => AugmentW.time (m x) (n x)) := by
  unfold AugmentW.time; fun_prop

/-- `ClearDenomsW.prodTime` is polynomial (`PolyB`) for `PolyB` `L`. -/
@[fun_prop]
theorem ClearDenomsW.prodTime_polyB {L : α → ℕ} (hL : PolyB sz L) :
    PolyB sz (fun x => ClearDenomsW.prodTime (L x)) := by
  unfold ClearDenomsW.prodTime; fun_prop

/-- `ClearDenomsW.size` is polynomial (`PolyB`) for `PolyB` `n`, `b`. -/
@[fun_prop]
theorem ClearDenomsW.size_polyB {n b : α → ℕ} (hn : PolyB sz n) (hb : PolyB sz b) :
    PolyB sz (fun x => ClearDenomsW.size (n x) (b x)) := by
  unfold ClearDenomsW.size; fun_prop

/-- `ClearDenomsW.entryTime` is polynomial (`PolyB`) for `PolyB` `L`. -/
@[fun_prop]
theorem ClearDenomsW.entryTime_polyB {L : α → ℕ} (hL : PolyB sz L) :
    PolyB sz (fun x => ClearDenomsW.entryTime (L x)) := by
  unfold ClearDenomsW.entryTime; fun_prop

/-- `ClearDenomsW.time` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `b`. -/
@[fun_prop]
theorem ClearDenomsW.time_polyB {m n b : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n)
    (hb : PolyB sz b) :
    PolyB sz (fun x => ClearDenomsW.time (m x) (n x) (b x)) := by
  unfold ClearDenomsW.time; fun_prop

/-- `RatSolveTail.pivotTime` is polynomial (`PolyB`) for `PolyB` `K`. -/
@[fun_prop]
theorem RatSolveTail.pivotTime_polyB {K : α → ℕ} (hK : PolyB sz K) :
    PolyB sz (fun x => RatSolveTail.pivotTime (K x)) := by
  unfold RatSolveTail.pivotTime; fun_prop

/-- `RatSolveTail.colTime` is polynomial (`PolyB`) for `PolyB` `m`, `K`. -/
@[fun_prop]
theorem RatSolveTail.colTime_polyB {m K : α → ℕ} (hm : PolyB sz m) (hK : PolyB sz K) :
    PolyB sz (fun x => RatSolveTail.colTime (m x) (K x)) := by
  unfold RatSolveTail.colTime; fun_prop

/-- `RatSolveTail.time` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `K`. -/
@[fun_prop]
theorem RatSolveTail.time_polyB {m n K : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n)
    (hK : PolyB sz K) :
    PolyB sz (fun x => RatSolveTail.time (m x) (n x) (K x)) := by
  unfold RatSolveTail.time; fun_prop

/-- `RatSolveW.time` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `b`, `K`. -/
@[fun_prop]
theorem RatSolveW.time_polyB {m n b K : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n) (hb : PolyB sz b)
    (hK : PolyB sz K) :
    PolyB sz (fun x => RatSolveW.time (m x) (n x) (b x) (K x)) := by
  unfold RatSolveW.time; fun_prop

/-- `AugmentW.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `n`. -/
@[fun_prop]
theorem AugmentW.alloc_polyB {m n : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n) :
    PolyB sz (fun x => AugmentW.alloc (m x) (n x)) := by
  unfold AugmentW.alloc; fun_prop

/-- `ClearDenomsW.prodAlloc` is polynomial (`PolyB`) for `PolyB` `L`. -/
@[fun_prop]
theorem ClearDenomsW.prodAlloc_polyB {L : α → ℕ} (hL : PolyB sz L) :
    PolyB sz (fun x => ClearDenomsW.prodAlloc (L x)) := by
  unfold ClearDenomsW.prodAlloc; fun_prop

/-- `ClearDenomsW.entryAlloc` is polynomial (`PolyB`) for `PolyB` `L`. -/
@[fun_prop]
theorem ClearDenomsW.entryAlloc_polyB {L : α → ℕ} (hL : PolyB sz L) :
    PolyB sz (fun x => ClearDenomsW.entryAlloc (L x)) := by
  unfold ClearDenomsW.entryAlloc; fun_prop

/-- `ClearDenomsW.rowAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `L`. -/
@[fun_prop]
theorem ClearDenomsW.rowAlloc_polyB {n L : α → ℕ} (hn : PolyB sz n) (hL : PolyB sz L) :
    PolyB sz (fun x => ClearDenomsW.rowAlloc (n x) (L x)) := by
  unfold ClearDenomsW.rowAlloc; fun_prop

/-- `ClearDenomsW.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `b`. -/
@[fun_prop]
theorem ClearDenomsW.alloc_polyB {m n b : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n)
    (hb : PolyB sz b) :
    PolyB sz (fun x => ClearDenomsW.alloc (m x) (n x) (b x)) := by
  unfold ClearDenomsW.alloc; fun_prop

/-- `RatSolveTail.colAlloc` is polynomial (`PolyB`) for `PolyB` `K`. -/
@[fun_prop]
theorem RatSolveTail.colAlloc_polyB {K : α → ℕ} (hK : PolyB sz K) :
    PolyB sz (fun x => RatSolveTail.colAlloc (K x)) := by
  unfold RatSolveTail.colAlloc; fun_prop

/-- `RatSolveTail.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `K`. -/
@[fun_prop]
theorem RatSolveTail.alloc_polyB {n K : α → ℕ} (hn : PolyB sz n) (hK : PolyB sz K) :
    PolyB sz (fun x => RatSolveTail.alloc (n x) (K x)) := by
  unfold RatSolveTail.alloc; fun_prop

/-- `RatSolveW.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `n`, `b`, `K`. -/
@[fun_prop]
theorem RatSolveW.alloc_polyB {m n b K : α → ℕ} (hm : PolyB sz m) (hn : PolyB sz n)
    (hb : PolyB sz b) (hK : PolyB sz K) :
    PolyB sz (fun x => RatSolveW.alloc (m x) (n x) (b x) (K x)) := by
  unfold RatSolveW.alloc; fun_prop

/-! ### `WordRAM/OracleContracts.lean` -/

/-- `citedExpPolyBound` is polynomial (`PolyB`) for fixed `c`, `LogB` `k` and `PolyB` `s`. -/
@[fun_prop]
theorem citedExpPolyBound_polyB (c : ℕ) {k s : α → ℕ} (hk : LogB sz k) (hs : PolyB sz s) :
    PolyB sz (fun x => citedExpPolyBound c (k x) (s x)) := by
  unfold citedExpPolyBound; fun_prop

/-- `citedPolyBound` is polynomial (`PolyB`) for fixed `c` and `PolyB` `s`. -/
@[fun_prop]
theorem citedPolyBound_polyB (c : ℕ) {s : α → ℕ} (hs : PolyB sz s) :
    PolyB sz (fun x => citedPolyBound c (s x)) := by
  unfold citedPolyBound; fun_prop

/-! ### `WordRAM/LinAlg/RatVec.lean` -/

/-- `RatDot.bodyTime` is polynomial (`PolyB`) for `PolyB` `k`, `β`, `ℓ`. -/
@[fun_prop]
theorem RatDot.bodyTime_polyB {k β ℓ : α → ℕ} (hk : PolyB sz k) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => RatDot.bodyTime (k x) (β x) (ℓ x)) := by
  unfold RatDot.bodyTime; fun_prop

/-- `RatDot.coreTime` is polynomial (`PolyB`) for `PolyB` `k`, `β`, `ℓ`. -/
@[fun_prop]
theorem RatDot.coreTime_polyB {k β ℓ : α → ℕ} (hk : PolyB sz k) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => RatDot.coreTime (k x) (β x) (ℓ x)) := by
  unfold RatDot.coreTime; fun_prop

/-- `MatVec.time` is polynomial (`PolyB`) for `PolyB` `k`, `l`, `β`, `ℓ`. -/
@[fun_prop]
theorem MatVec.time_polyB {k l β ℓ : α → ℕ} (hk : PolyB sz k) (hl : PolyB sz l) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => MatVec.time (k x) (l x) (β x) (ℓ x)) := by
  unfold MatVec.time; fun_prop

/-- `RatDot.time` is polynomial (`PolyB`) for `PolyB` `k`, `β`, `ℓ`. -/
@[fun_prop]
theorem RatDot.time_polyB {k β ℓ : α → ℕ} (hk : PolyB sz k) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => RatDot.time (k x) (β x) (ℓ x)) := by
  unfold RatDot.time; fun_prop

/-- `Form.bits` is polynomial (`PolyB`) for `PolyB` `n`, `β`. -/
@[fun_prop]
theorem Form.bits_polyB {n β : α → ℕ} (hn : PolyB sz n) (hβ : PolyB sz β) :
    PolyB sz (fun x => Form.bits (n x) (β x)) := by
  unfold Form.bits; fun_prop

/-- `Form.digits` is polynomial (`PolyB`) for `PolyB` `n`, `ℓ`. -/
@[fun_prop]
theorem Form.digits_polyB {n ℓ : α → ℕ} (hn : PolyB sz n) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => Form.digits (n x) (ℓ x)) := by
  unfold Form.digits; fun_prop

/-- `Form.time` is polynomial (`PolyB`) for `PolyB` `n`, `β`, `ℓ`. -/
@[fun_prop]
theorem Form.time_polyB {n β ℓ : α → ℕ} (hn : PolyB sz n) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => Form.time (n x) (β x) (ℓ x)) := by
  unfold Form.time; fun_prop

/-- `LinComb.bodyTime` is polynomial (`PolyB`) for `PolyB` `n`, `β`, `ℓ`. -/
@[fun_prop]
theorem LinComb.bodyTime_polyB {n β ℓ : α → ℕ} (hn : PolyB sz n) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => LinComb.bodyTime (n x) (β x) (ℓ x)) := by
  unfold LinComb.bodyTime; fun_prop

/-- `LinComb.time` is polynomial (`PolyB`) for `PolyB` `k`, `n`, `β`, `ℓ`. -/
@[fun_prop]
theorem LinComb.time_polyB {k n β ℓ : α → ℕ} (hk : PolyB sz k) (hn : PolyB sz n) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => LinComb.time (k x) (n x) (β x) (ℓ x)) := by
  unfold LinComb.time; fun_prop

/-- `RatDot.bodyAlloc` is polynomial (`PolyB`) for `PolyB` `k`, `β`, `ℓ`. -/
@[fun_prop]
theorem RatDot.bodyAlloc_polyB {k β ℓ : α → ℕ} (hk : PolyB sz k) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => RatDot.bodyAlloc (k x) (β x) (ℓ x)) := by
  unfold RatDot.bodyAlloc; fun_prop

/-- `RatDot.alloc` is polynomial (`PolyB`) for `PolyB` `k`, `β`, `ℓ`. -/
@[fun_prop]
theorem RatDot.alloc_polyB {k β ℓ : α → ℕ} (hk : PolyB sz k) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => RatDot.alloc (k x) (β x) (ℓ x)) := by
  unfold RatDot.alloc; fun_prop

/-- `MatVec.alloc` is polynomial (`PolyB`) for `PolyB` `k`, `l`, `β`, `ℓ`. -/
@[fun_prop]
theorem MatVec.alloc_polyB {k l β ℓ : α → ℕ} (hk : PolyB sz k) (hl : PolyB sz l) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => MatVec.alloc (k x) (l x) (β x) (ℓ x)) := by
  unfold MatVec.alloc; fun_prop

/-- `Form.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `β`, `ℓ`. -/
@[fun_prop]
theorem Form.alloc_polyB {n β ℓ : α → ℕ} (hn : PolyB sz n) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => Form.alloc (n x) (β x) (ℓ x)) := by
  unfold Form.alloc; fun_prop

/-- `LinComb.bodyAlloc` is polynomial (`PolyB`) for `PolyB` `n`, `β`, `ℓ`. -/
@[fun_prop]
theorem LinComb.bodyAlloc_polyB {n β ℓ : α → ℕ} (hn : PolyB sz n) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => LinComb.bodyAlloc (n x) (β x) (ℓ x)) := by
  unfold LinComb.bodyAlloc; fun_prop

/-- `LinComb.alloc` is polynomial (`PolyB`) for `PolyB` `k`, `n`, `β`, `ℓ`. -/
@[fun_prop]
theorem LinComb.alloc_polyB {k n β ℓ : α → ℕ} (hk : PolyB sz k) (hn : PolyB sz n) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => LinComb.alloc (k x) (n x) (β x) (ℓ x)) := by
  unfold LinComb.alloc; fun_prop

/-! ### `WordRAM/LinAlg/Proj.lean` -/

/-- `GramTableW.time` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `β`, `ℓ`. -/
@[fun_prop]
theorem GramTableW.time_polyB {n k β ℓ : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => GramTableW.time (n x) (k x) (β x) (ℓ x)) := by
  unfold GramTableW.time; fun_prop

/-- `GramTableW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `β`, `ℓ`. -/
@[fun_prop]
theorem GramTableW.alloc_polyB {n k β ℓ : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => GramTableW.alloc (n x) (k x) (β x) (ℓ x)) := by
  unfold GramTableW.alloc; fun_prop

/-- `Proj.formDigits` is polynomial (`PolyB`) for `PolyB` `n`, `ℓ`. -/
@[fun_prop]
theorem Proj.formDigits_polyB {n ℓ : α → ℕ} (hn : PolyB sz n) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => Proj.formDigits (n x) (ℓ x)) := by
  unfold Proj.formDigits; fun_prop

/-- `ZeroVecW.time` is polynomial (`PolyB`) for `PolyB` `k`. -/
@[fun_prop]
theorem ZeroVecW.time_polyB {k : α → ℕ} (hk : PolyB sz k) :
    PolyB sz (fun x => ZeroVecW.time (k x)) := by
  unfold ZeroVecW.time; fun_prop

/-- `ZeroVecW.alloc` is polynomial (`PolyB`) for `PolyB` `k`. -/
@[fun_prop]
theorem ZeroVecW.alloc_polyB {k : α → ℕ} (hk : PolyB sz k) :
    PolyB sz (fun x => ZeroVecW.alloc (k x)) := by
  unfold ZeroVecW.alloc; fun_prop

/-- `RhsW.time` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `β`, `ℓ`. -/
@[fun_prop]
theorem RhsW.time_polyB {n k β ℓ : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => RhsW.time (n x) (k x) (β x) (ℓ x)) := by
  unfold RhsW.time; fun_prop

/-- `Proj.formBits` is polynomial (`PolyB`) for `PolyB` `n`, `β`. -/
@[fun_prop]
theorem Proj.formBits_polyB {n β : α → ℕ} (hn : PolyB sz n) (hβ : PolyB sz β) :
    PolyB sz (fun x => Proj.formBits (n x) (β x)) := by
  unfold Proj.formBits; fun_prop

/-- `Proj.solBits` is polynomial (`PolyB`) for `PolyB` `k`, `b`. -/
@[fun_prop]
theorem Proj.solBits_polyB {k b : α → ℕ} (hk : PolyB sz k) (hb : PolyB sz b) :
    PolyB sz (fun x => Proj.solBits (k x) (b x)) := by
  unfold Proj.solBits; fun_prop

/-- `Proj.coeffBits` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `β`. -/
@[fun_prop]
theorem Proj.coeffBits_polyB {n k β : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k) (hβ : PolyB sz β) :
    PolyB sz (fun x => Proj.coeffBits (n x) (k x) (β x)) := by
  unfold Proj.coeffBits; fun_prop

/-- `ProjW.time` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `β`, `ℓ`. -/
@[fun_prop]
theorem ProjW.time_polyB {n k β ℓ : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ProjW.time (n x) (k x) (β x) (ℓ x)) := by
  unfold ProjW.time; fun_prop

/-- `VecSubW.time` is polynomial (`PolyB`) for `PolyB` `n`, `β`, `ℓ`. -/
@[fun_prop]
theorem VecSubW.time_polyB {n β ℓ : α → ℕ} (hn : PolyB sz n) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => VecSubW.time (n x) (β x) (ℓ x)) := by
  unfold VecSubW.time; fun_prop

/-- `Proj.projBits` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `β`. -/
@[fun_prop]
theorem Proj.projBits_polyB {n k β : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k) (hβ : PolyB sz β) :
    PolyB sz (fun x => Proj.projBits (n x) (k x) (β x)) := by
  unfold Proj.projBits; fun_prop

/-- `Proj.projDigits` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `β`, `ℓ`. -/
@[fun_prop]
theorem Proj.projDigits_polyB {n k β ℓ : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => Proj.projDigits (n x) (k x) (β x) (ℓ x)) := by
  unfold Proj.projDigits; fun_prop

/-- `ProjAwayW.time` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `β`, `ℓ`. -/
@[fun_prop]
theorem ProjAwayW.time_polyB {n k β ℓ : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ProjAwayW.time (n x) (k x) (β x) (ℓ x)) := by
  unfold ProjAwayW.time; fun_prop

/-- `RhsW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `β`, `ℓ`. -/
@[fun_prop]
theorem RhsW.alloc_polyB {n k β ℓ : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => RhsW.alloc (n x) (k x) (β x) (ℓ x)) := by
  unfold RhsW.alloc; fun_prop

/-- `ProjW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `β`, `ℓ`. -/
@[fun_prop]
theorem ProjW.alloc_polyB {n k β ℓ : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ProjW.alloc (n x) (k x) (β x) (ℓ x)) := by
  unfold ProjW.alloc; fun_prop

/-- `VecSubW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `β`, `ℓ`. -/
@[fun_prop]
theorem VecSubW.alloc_polyB {n β ℓ : α → ℕ} (hn : PolyB sz n) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => VecSubW.alloc (n x) (β x) (ℓ x)) := by
  unfold VecSubW.alloc; fun_prop

/-- `ProjAwayW.alloc` is polynomial (`PolyB`) for `PolyB` `n`, `k`, `β`, `ℓ`. -/
@[fun_prop]
theorem ProjAwayW.alloc_polyB {n k β ℓ : α → ℕ} (hn : PolyB sz n) (hk : PolyB sz k)
    (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => ProjAwayW.alloc (n x) (k x) (β x) (ℓ x)) := by
  unfold ProjAwayW.alloc; fun_prop

/-! ### `Cost/LDLHeights.lean` -/

/-- `ldlHtBound` is polynomial (`PolyB`) for `PolyB` `r`, `H`. Not a `fun_prop` lemma: `ldlHtBound`
is reducible, and `fun_prop` unfolds it. -/
theorem ldlHtBound_polyB {r H : α → ℕ} (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => ldlHtBound (r x) (H x)) := by
  unfold ldlHtBound; fun_prop

/-! ### `WordRAM/LinAlg/GramRealize.lean` -/

/-- `PivotRowW.time` is polynomial (`PolyB`) for `PolyB` `m`, `β`, `ℓ`. -/
@[fun_prop]
theorem PivotRowW.time_polyB {m β ℓ : α → ℕ} (hm : PolyB sz m) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => PivotRowW.time (m x) (β x) (ℓ x)) := by
  unfold PivotRowW.time; fun_prop

/-- `SchurW.time` is polynomial (`PolyB`) for `PolyB` `m`, `β`, `ℓ`. -/
@[fun_prop]
theorem SchurW.time_polyB {m β ℓ : α → ℕ} (hm : PolyB sz m) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => SchurW.time (m x) (β x) (ℓ x)) := by
  unfold SchurW.time; fun_prop

/-- `LDLW.stageTime` is polynomial (`PolyB`) for `PolyB` `r`, `b`. -/
@[fun_prop]
theorem LDLW.stageTime_polyB {r b : α → ℕ} (hr : PolyB sz r) (hb : PolyB sz b) :
    PolyB sz (fun x => LDLW.stageTime (r x) (b x)) := by
  unfold LDLW.stageTime; fun_prop

/-- `LDLW.ldlBits` is polynomial (`PolyB`) for `PolyB` `r`, `H`. -/
@[fun_prop]
theorem LDLW.ldlBits_polyB {r H : α → ℕ} (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => LDLW.ldlBits (r x) (H x)) := by
  unfold LDLW.ldlBits; fun_prop

/-- `LDLW.time` is polynomial (`PolyB`) for `PolyB` `r`, `H`. -/
@[fun_prop]
theorem LDLW.time_polyB {r H : α → ℕ} (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => LDLW.time (r x) (H x)) := by
  unfold LDLW.time; fun_prop

/-- `PivotRowW.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `β`, `ℓ`. -/
@[fun_prop]
theorem PivotRowW.alloc_polyB {m β ℓ : α → ℕ} (hm : PolyB sz m) (hβ : PolyB sz β)
    (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => PivotRowW.alloc (m x) (β x) (ℓ x)) := by
  unfold PivotRowW.alloc; fun_prop

/-- `SchurW.bodyAlloc` is polynomial (`PolyB`) for `PolyB` `β`, `ℓ`. -/
@[fun_prop]
theorem SchurW.bodyAlloc_polyB {β ℓ : α → ℕ} (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => SchurW.bodyAlloc (β x) (ℓ x)) := by
  unfold SchurW.bodyAlloc; fun_prop

/-- `SchurW.alloc` is polynomial (`PolyB`) for `PolyB` `m`, `β`, `ℓ`. -/
@[fun_prop]
theorem SchurW.alloc_polyB {m β ℓ : α → ℕ} (hm : PolyB sz m) (hβ : PolyB sz β) (hℓ : PolyB sz ℓ) :
    PolyB sz (fun x => SchurW.alloc (m x) (β x) (ℓ x)) := by
  unfold SchurW.alloc; fun_prop

/-- `LDLW.stageAlloc` is polynomial (`PolyB`) for `PolyB` `r`, `b`. -/
@[fun_prop]
theorem LDLW.stageAlloc_polyB {r b : α → ℕ} (hr : PolyB sz r) (hb : PolyB sz b) :
    PolyB sz (fun x => LDLW.stageAlloc (r x) (b x)) := by
  unfold LDLW.stageAlloc; fun_prop

/-- `LDLW.alloc` is polynomial (`PolyB`) for `PolyB` `r`, `H`. -/
@[fun_prop]
theorem LDLW.alloc_polyB {r H : α → ℕ} (hr : PolyB sz r) (hH : PolyB sz H) :
    PolyB sz (fun x => LDLW.alloc (r x) (H x)) := by
  unfold LDLW.alloc; fun_prop

end SingleExponentialLIP.WordRAM
