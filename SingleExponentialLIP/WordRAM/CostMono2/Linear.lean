import SingleExponentialLIP.WordRAM.CostMono2.Groups2
import SingleExponentialLIP.WordRAM.Linear.IsotypicKer
import SingleExponentialLIP.WordRAM.Linear.IsotypicMat
import SingleExponentialLIP.WordRAM.Linear.IsotypicAlg
import SingleExponentialLIP.WordRAM.Linear.IsotypicCenter
import SingleExponentialLIP.WordRAM.Linear.IsotypicMinpoly
import SingleExponentialLIP.WordRAM.Linear.IsotypicSummands
import SingleExponentialLIP.WordRAM.Linear.IsotypicSummands2
import SingleExponentialLIP.WordRAM.Linear.HalvingTools
import SingleExponentialLIP.WordRAM.Linear.HalvingTools2
import SingleExponentialLIP.WordRAM.Linear.HalvingTools3
import SingleExponentialLIP.WordRAM.Linear.HalvingTools4
import SingleExponentialLIP.WordRAM.Linear.HalvingTools5
import SingleExponentialLIP.WordRAM.Linear.HalvingTools6

/-!
# Monotonicity of the word-RAM cost functions, IV: Lemma 15 and Lemma 16's tools

Continuation of `WordRAM/CostMono2/Groups2.lean` (see `WordRAM/CostMono2.lean` for the overview):
`@[gcongr]` lemmas for the cost functions and size bounds of `Linear/IsotypicKer`, `IsotypicMat`,
`IsotypicAlg`, `IsotypicCenter`, `IsotypicMinpoly`, `IsotypicSummands`, `IsotypicSummands2` (Lemma
15), `HalvingTools`–`HalvingTools6` (Lemma 16's tools), and `Algorithm.Isotypic.sepBound`.

## Special cases

* `IsoAlg.wordBound d D N L = (D (d N + 1)) ^ L` is not monotone in the exponent `L` at `D = 0`
  (`IsoAlg.wordBound_not_mono_exponent`). `IsoAlg.wordBound_mono` varies `d`, `D`, `N`;
  `IsoAlg.wordBound_mono'` varies all four under the side condition `0 < D'`.
* The bounds that use it, `IsoSum.cenNum` (exponent `d² + 1`), `IsoSum.evalNum` (exponent `S`) and
  `IsoSum.evalBits`, are monotone in all arguments: at `D' = 0` both sides are `0` (resp. `1`), else
  `gcongr` applies with the side condition. Proofs by this case split.
* `IsoSum.hornerNum`: the side goal `1 ≤ U + 1` of a power is closed by `omega`.
* `HalvingToolsW.StabSearchW` and `StabFW` are generic in the codes of `PairStabW.ActOrbitW`, so (as
  there) the arguments passed to the abstract bounds `Ca.time`, `Ce.time` are fixed. The stabilizer
  searches run them at reference codes that vary with the size arguments: `StabConjW` at
  `refConj d β`, `refAgree d β`, `StabVecSpanW` at `refVec d β`, `refSpan d β s`. Their lemmas
  (`StabConjW.time_mono`, `alloc_mono`, `StabVecSpanW.time_mono`, `alloc_mono`) vary all arguments,
  proved by unfolding `StabFW`, `StabSearchW` and `ActOrbitW` down to the code fields
  (`ConjEncW.time`, `AgreeEncW.time`, `VecEncW.time`, `SpanEqEncW.time`).
-/

namespace SingleExponentialLIP.WordRAM

/-! ### `Algorithm/Isotypic.lean` -/

/-- `Algorithm.Isotypic.sepBound` is monotone in `e`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.Algorithm.Isotypic.sepBound_mono {e e' : ℕ}
    (he : e ≤ e') :
    Algorithm.Isotypic.sepBound e ≤ Algorithm.Isotypic.sepBound e' := by
  unfold Algorithm.Isotypic.sepBound; gcongr

/-! ### `WordRAM/Linear/IsotypicKer.lean` -/

/-- `IsoKer.elimK` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem IsoKer.elimK_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    IsoKer.elimK m n b ≤ IsoKer.elimK m' n' b' := by
  unfold IsoKer.elimK; gcongr

/-- `IsoElimW.alloc` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem IsoElimW.alloc_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hb : b ≤ b') :
    IsoElimW.alloc m n b ≤ IsoElimW.alloc m' n' b' := by
  unfold IsoElimW.alloc; gcongr

/-- `IsoKerVecW.colAlloc` is monotone in `K`. -/
@[gcongr] theorem IsoKerVecW.colAlloc_mono {K K' : ℕ} (hK : K ≤ K') :
    IsoKerVecW.colAlloc K ≤ IsoKerVecW.colAlloc K' := by
  unfold IsoKerVecW.colAlloc; gcongr

/-- `IsoKerVecW.alloc` is monotone in `n`, `K`. -/
@[gcongr] theorem IsoKerVecW.alloc_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    IsoKerVecW.alloc n K ≤ IsoKerVecW.alloc n' K' := by
  unfold IsoKerVecW.alloc; gcongr

/-- `IsoKerTailW.alloc` is monotone in `n`, `K`. -/
@[gcongr] theorem IsoKerTailW.alloc_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    IsoKerTailW.alloc n K ≤ IsoKerTailW.alloc n' K' := by
  unfold IsoKerTailW.alloc; gcongr

/-- `IsoKerW.alloc` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem IsoKerW.alloc_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hb : b ≤ b') :
    IsoKerW.alloc m n b ≤ IsoKerW.alloc m' n' b' := by
  unfold IsoKerW.alloc; gcongr

/-- `IsoElimW.time` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem IsoElimW.time_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hb : b ≤ b') :
    IsoElimW.time m n b ≤ IsoElimW.time m' n' b' := by
  unfold IsoElimW.time; gcongr

/-- `IsoKerVecW.pivotTime` is monotone in `K`. -/
@[gcongr] theorem IsoKerVecW.pivotTime_mono {K K' : ℕ} (hK : K ≤ K') :
    IsoKerVecW.pivotTime K ≤ IsoKerVecW.pivotTime K' := by
  unfold IsoKerVecW.pivotTime; gcongr

/-- `IsoKerVecW.colTime` is monotone in `k`, `K`. -/
@[gcongr] theorem IsoKerVecW.colTime_mono {k k' K K' : ℕ} (hk : k ≤ k') (hK : K ≤ K') :
    IsoKerVecW.colTime k K ≤ IsoKerVecW.colTime k' K' := by
  unfold IsoKerVecW.colTime; gcongr

/-- `IsoKerVecW.time` is monotone in `n`, `k`, `K`. -/
@[gcongr] theorem IsoKerVecW.time_mono {n n' k k' K K' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hK : K ≤ K') :
    IsoKerVecW.time n k K ≤ IsoKerVecW.time n' k' K' := by
  unfold IsoKerVecW.time; gcongr

/-- `IsoKerTailW.colTime` is monotone in `n`, `K`. -/
@[gcongr] theorem IsoKerTailW.colTime_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    IsoKerTailW.colTime n K ≤ IsoKerTailW.colTime n' K' := by
  unfold IsoKerTailW.colTime; gcongr

/-- `IsoKerTailW.time` is monotone in `n`, `K`. -/
@[gcongr] theorem IsoKerTailW.time_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') :
    IsoKerTailW.time n K ≤ IsoKerTailW.time n' K' := by
  unfold IsoKerTailW.time; gcongr

/-- `IsoKerW.time` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem IsoKerW.time_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    IsoKerW.time m n b ≤ IsoKerW.time m' n' b' := by
  unfold IsoKerW.time; gcongr

/-- `IsoRankW.alloc` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem IsoRankW.alloc_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hb : b ≤ b') :
    IsoRankW.alloc m n b ≤ IsoRankW.alloc m' n' b' := by
  unfold IsoRankW.alloc; gcongr

/-- `IsoRankW.time` is monotone in `m`, `n`, `b`. -/
@[gcongr] theorem IsoRankW.time_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (hb : b ≤ b') :
    IsoRankW.time m n b ≤ IsoRankW.time m' n' b' := by
  unfold IsoRankW.time; gcongr

/-- `IsoPivSearchW.time` is monotone in `k`. -/
@[gcongr] theorem IsoPivSearchW.time_mono {k k' : ℕ} (hk : k ≤ k') :
    IsoPivSearchW.time k ≤ IsoPivSearchW.time k' := by
  unfold IsoPivSearchW.time; gcongr

/-! ### `WordRAM/Linear/IsotypicMat.lean` -/

/-- `IsoMatMulW.bodyAlloc` is monotone in `d`, `β`, `ℓ`. -/
@[gcongr] theorem IsoMatMulW.bodyAlloc_mono {d d' β β' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    IsoMatMulW.bodyAlloc d β ℓ ≤ IsoMatMulW.bodyAlloc d' β' ℓ' := by
  unfold IsoMatMulW.bodyAlloc; gcongr

/-- `IsoMatMulW.alloc` is monotone in `d`, `β`, `ℓ`. -/
@[gcongr] theorem IsoMatMulW.alloc_mono {d d' β β' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    IsoMatMulW.alloc d β ℓ ≤ IsoMatMulW.alloc d' β' ℓ' := by
  unfold IsoMatMulW.alloc; gcongr

/-- `IsoMatMulW.bodyTime` is monotone in `d`, `β`, `ℓ`. -/
@[gcongr] theorem IsoMatMulW.bodyTime_mono {d d' β β' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    IsoMatMulW.bodyTime d β ℓ ≤ IsoMatMulW.bodyTime d' β' ℓ' := by
  unfold IsoMatMulW.bodyTime; gcongr

/-- `IsoMatMulW.time` is monotone in `d`, `β`, `ℓ`. -/
@[gcongr] theorem IsoMatMulW.time_mono {d d' β β' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hℓ : ℓ ≤ ℓ') :
    IsoMatMulW.time d β ℓ ≤ IsoMatMulW.time d' β' ℓ' := by
  unfold IsoMatMulW.time; gcongr

/-- `IsoRowTabW.alloc` is monotone in `n`, `k`. -/
@[gcongr] theorem IsoRowTabW.alloc_mono {n n' k k' : ℕ} (hn : n ≤ n') (hk : k ≤ k') :
    IsoRowTabW.alloc n k ≤ IsoRowTabW.alloc n' k' := by
  unfold IsoRowTabW.alloc; gcongr

/-- `IsoRowTabW.time` is monotone in `n`, `k`. -/
@[gcongr] theorem IsoRowTabW.time_mono {n n' k k' : ℕ} (hn : n ≤ n') (hk : k ≤ k') :
    IsoRowTabW.time n k ≤ IsoRowTabW.time n' k' := by
  unfold IsoRowTabW.time; gcongr

/-- `IsoAppendW.alloc` is monotone in `n`. -/
@[gcongr] theorem IsoAppendW.alloc_mono {n n' : ℕ} (hn : n ≤ n') :
    IsoAppendW.alloc n ≤ IsoAppendW.alloc n' := by
  unfold IsoAppendW.alloc; gcongr

/-- `IsoAppendW.time` is monotone in `n`. -/
@[gcongr] theorem IsoAppendW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    IsoAppendW.time n ≤ IsoAppendW.time n' := by
  unfold IsoAppendW.time; gcongr

/-- `IsoIdW.alloc` is monotone in `d`. -/
@[gcongr] theorem IsoIdW.alloc_mono {d d' : ℕ} (hd : d ≤ d') :
    IsoIdW.alloc d ≤ IsoIdW.alloc d' := by
  unfold IsoIdW.alloc; gcongr

/-- `IsoIdW.time` is monotone in `d`. -/
@[gcongr] theorem IsoIdW.time_mono {d d' : ℕ} (hd : d ≤ d') :
    IsoIdW.time d ≤ IsoIdW.time d' := by
  unfold IsoIdW.time; gcongr

/-! ### `WordRAM/Linear/IsotypicAlg.lean` -/

/-- `IsoAlg.wordBits` is monotone in `d`, `D`, `N`, `L`. -/
@[gcongr] theorem IsoAlg.wordBits_mono {d d' D D' N N' L L' : ℕ} (hd : d ≤ d') (hD : D ≤ D')
    (hN : N ≤ N') (hL : L ≤ L') :
    IsoAlg.wordBits d D N L ≤ IsoAlg.wordBits d' D' N' L' := by
  unfold IsoAlg.wordBits; gcongr

/-- `IsoAlg.wordBound d D N L = (D (d N + 1)) ^ L` is monotone in `d`, `D`, `N` (for a fixed
exponent `L`). -/
@[gcongr] theorem IsoAlg.wordBound_mono {L : ℕ} {d d' D D' N N' : ℕ} (hd : d ≤ d') (hD : D ≤ D')
    (hN : N ≤ N') : IsoAlg.wordBound d D N L ≤ IsoAlg.wordBound d' D' N' L := by
  unfold IsoAlg.wordBound
  gcongr

/-- `IsoAlg.wordBound` is monotone in all four arguments when `0 < D'`. It is not monotone in `L`
without this side condition: `wordBound 0 0 0 0 = 1 > 0 = wordBound 0 0 0 1`. -/
@[gcongr] theorem IsoAlg.wordBound_mono' {d d' D D' N N' L L' : ℕ} (hd : d ≤ d') (hD : D ≤ D')
    (hN : N ≤ N') (hL : L ≤ L') (hD' : 0 < D') :
    IsoAlg.wordBound d D N L ≤ IsoAlg.wordBound d' D' N' L' := by
  unfold IsoAlg.wordBound
  have h1 : 1 ≤ D' * (d' * N' + 1) := Nat.mul_pos hD' (Nat.succ_pos _)
  gcongr

/-- `IsoAlg.wordBound` is not monotone in the exponent `L` without the side condition `0 < D'` of
`IsoAlg.wordBound_mono'`. -/
theorem IsoAlg.wordBound_not_mono_exponent :
    IsoAlg.wordBound 0 0 0 1 < IsoAlg.wordBound 0 0 0 0 := by
  simp [IsoAlg.wordBound]

/-- `IsoNotInSpanW.alloc` is monotone in `n`, `D`, `b`. -/
@[gcongr] theorem IsoNotInSpanW.alloc_mono {n n' D D' b b' : ℕ} (hn : n ≤ n') (hD : D ≤ D')
    (hb : b ≤ b') :
    IsoNotInSpanW.alloc n D b ≤ IsoNotInSpanW.alloc n' D' b' := by
  unfold IsoNotInSpanW.alloc; gcongr

/-- `IsoRoundW.bodyAlloc` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoRoundW.bodyAlloc_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoRoundW.bodyAlloc d b ≤ IsoRoundW.bodyAlloc d' b' := by
  unfold IsoRoundW.bodyAlloc; gcongr

/-- `IsoRoundW.alloc` is monotone in `d`, `ng`, `b`. -/
@[gcongr] theorem IsoRoundW.alloc_mono {d d' ng ng' b b' : ℕ} (hd : d ≤ d') (hng : ng ≤ ng')
    (hb : b ≤ b') :
    IsoRoundW.alloc d ng b ≤ IsoRoundW.alloc d' ng' b' := by
  unfold IsoRoundW.alloc; gcongr

/-- `IsoAlgBasisW.alloc` is monotone in `d`, `ng`, `b`. -/
@[gcongr] theorem IsoAlgBasisW.alloc_mono {d d' ng ng' b b' : ℕ} (hd : d ≤ d') (hng : ng ≤ ng')
    (hb : b ≤ b') :
    IsoAlgBasisW.alloc d ng b ≤ IsoAlgBasisW.alloc d' ng' b' := by
  unfold IsoAlgBasisW.alloc; gcongr

/-- `IsoNotInSpanW.time` is monotone in `n`, `D`, `b`. -/
@[gcongr] theorem IsoNotInSpanW.time_mono {n n' D D' b b' : ℕ} (hn : n ≤ n') (hD : D ≤ D')
    (hb : b ≤ b') :
    IsoNotInSpanW.time n D b ≤ IsoNotInSpanW.time n' D' b' := by
  unfold IsoNotInSpanW.time; gcongr

/-- `IsoRoundW.bodyTime` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoRoundW.bodyTime_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoRoundW.bodyTime d b ≤ IsoRoundW.bodyTime d' b' := by
  unfold IsoRoundW.bodyTime; gcongr

/-- `IsoRoundW.time` is monotone in `d`, `ng`, `b`. -/
@[gcongr] theorem IsoRoundW.time_mono {d d' ng ng' b b' : ℕ} (hd : d ≤ d') (hng : ng ≤ ng')
    (hb : b ≤ b') :
    IsoRoundW.time d ng b ≤ IsoRoundW.time d' ng' b' := by
  unfold IsoRoundW.time; gcongr

/-- `IsoAlgBasisW.time` is monotone in `d`, `ng`, `b`. -/
@[gcongr] theorem IsoAlgBasisW.time_mono {d d' ng ng' b b' : ℕ} (hd : d ≤ d') (hng : ng ≤ ng')
    (hb : b ≤ b') :
    IsoAlgBasisW.time d ng b ≤ IsoAlgBasisW.time d' ng' b' := by
  unfold IsoAlgBasisW.time; gcongr

/-! ### `WordRAM/Linear/IsotypicCenter.lean` -/

/-- `IsoComm.wbits` is monotone in `d`, `D`, `N`. -/
@[gcongr] theorem IsoComm.wbits_mono {d d' D D' N N' : ℕ} (hd : d ≤ d') (hD : D ≤ D')
    (hN : N ≤ N') :
    IsoComm.wbits d D N ≤ IsoComm.wbits d' D' N' := by
  unfold IsoComm.wbits; gcongr

/-- `IsoCommW.bodyAlloc` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoCommW.bodyAlloc_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoCommW.bodyAlloc d b ≤ IsoCommW.bodyAlloc d' b' := by
  unfold IsoCommW.bodyAlloc; gcongr

/-- `IsoCommW.alloc` is monotone in `d`, `nb`, `ng`, `b`. -/
@[gcongr] theorem IsoCommW.alloc_mono {d d' nb nb' ng ng' b b' : ℕ} (hd : d ≤ d') (hnb : nb ≤ nb')
    (hng : ng ≤ ng') (hb : b ≤ b') :
    IsoCommW.alloc d nb ng b ≤ IsoCommW.alloc d' nb' ng' b' := by
  unfold IsoCommW.alloc; gcongr

/-- `IsoCombAllW.alloc` is monotone in `d`, `n`, `m`, `β`. -/
@[gcongr] theorem IsoCombAllW.alloc_mono {d d' n n' m m' β β' : ℕ} (hd : d ≤ d') (hn : n ≤ n')
    (hm : m ≤ m') (hβ : β ≤ β') :
    IsoCombAllW.alloc d n m β ≤ IsoCombAllW.alloc d' n' m' β' := by
  unfold IsoCombAllW.alloc; gcongr

/-- `IsoComm.kerBound` is monotone in `d`, `ng`, `nb`, `D`, `N`. -/
@[gcongr] theorem IsoComm.kerBound_mono {d d' ng ng' nb nb' D D' N N' : ℕ} (hd : d ≤ d')
    (hng : ng ≤ ng') (hnb : nb ≤ nb') (hD : D ≤ D') (hN : N ≤ N') :
    IsoComm.kerBound d ng nb D N ≤ IsoComm.kerBound d' ng' nb' D' N' := by
  unfold IsoComm.kerBound; gcongr

/-- `IsoComm.centerBeta` is monotone in `d`, `ng`, `nb`, `D`, `N`. -/
@[gcongr] theorem IsoComm.centerBeta_mono {d d' ng ng' nb nb' D D' N N' : ℕ} (hd : d ≤ d')
    (hng : ng ≤ ng') (hnb : nb ≤ nb') (hD : D ≤ D') (hN : N ≤ N') :
    IsoComm.centerBeta d ng nb D N ≤ IsoComm.centerBeta d' ng' nb' D' N' := by
  unfold IsoComm.centerBeta; gcongr

/-- `IsoCenterW.alloc` is monotone in `d`, `ng`, `nb`, `m`, `D`, `N`. -/
@[gcongr] theorem IsoCenterW.alloc_mono {d d' ng ng' nb nb' m m' D D' N N' : ℕ} (hd : d ≤ d')
    (hng : ng ≤ ng') (hnb : nb ≤ nb') (hm : m ≤ m') (hD : D ≤ D') (hN : N ≤ N') :
    IsoCenterW.alloc d ng nb m D N ≤ IsoCenterW.alloc d' ng' nb' m' D' N' := by
  unfold IsoCenterW.alloc; gcongr

/-- `IsoCommW.bodyTime` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoCommW.bodyTime_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoCommW.bodyTime d b ≤ IsoCommW.bodyTime d' b' := by
  unfold IsoCommW.bodyTime; gcongr

/-- `IsoCommW.time` is monotone in `d`, `nb`, `ng`, `b`. -/
@[gcongr] theorem IsoCommW.time_mono {d d' nb nb' ng ng' b b' : ℕ} (hd : d ≤ d') (hnb : nb ≤ nb')
    (hng : ng ≤ ng') (hb : b ≤ b') :
    IsoCommW.time d nb ng b ≤ IsoCommW.time d' nb' ng' b' := by
  unfold IsoCommW.time; gcongr

/-- `IsoCombAllW.time` is monotone in `d`, `n`, `m`, `β`. -/
@[gcongr] theorem IsoCombAllW.time_mono {d d' n n' m m' β β' : ℕ} (hd : d ≤ d') (hn : n ≤ n')
    (hm : m ≤ m') (hβ : β ≤ β') :
    IsoCombAllW.time d n m β ≤ IsoCombAllW.time d' n' m' β' := by
  unfold IsoCombAllW.time; gcongr

/-- `IsoCenterW.time` is monotone in `d`, `ng`, `nb`, `m`, `D`, `N`. -/
@[gcongr] theorem IsoCenterW.time_mono {d d' ng ng' nb nb' m m' D D' N N' : ℕ} (hd : d ≤ d')
    (hng : ng ≤ ng') (hnb : nb ≤ nb') (hm : m ≤ m') (hD : D ≤ D') (hN : N ≤ N') :
    IsoCenterW.time d ng nb m D N ≤ IsoCenterW.time d' ng' nb' m' D' N' := by
  unfold IsoCenterW.time; gcongr

/-! ### `WordRAM/Linear/IsotypicMinpoly.lean` -/

/-- `IsoMinpolyW.bodyAlloc` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoMinpolyW.bodyAlloc_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoMinpolyW.bodyAlloc d b ≤ IsoMinpolyW.bodyAlloc d' b' := by
  unfold IsoMinpolyW.bodyAlloc; gcongr

/-- `IsoMinpolyW.solBits` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoMinpolyW.solBits_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoMinpolyW.solBits d b ≤ IsoMinpolyW.solBits d' b' := by
  unfold IsoMinpolyW.solBits; gcongr

/-- `IsoMinpolyW.alloc` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoMinpolyW.alloc_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoMinpolyW.alloc d b ≤ IsoMinpolyW.alloc d' b' := by
  unfold IsoMinpolyW.alloc; gcongr

/-- `IsoMinpolyW.bodyTime` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoMinpolyW.bodyTime_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoMinpolyW.bodyTime d b ≤ IsoMinpolyW.bodyTime d' b' := by
  unfold IsoMinpolyW.bodyTime; gcongr

/-- `IsoMinpolyW.time` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoMinpolyW.time_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoMinpolyW.time d b ≤ IsoMinpolyW.time d' b' := by
  unfold IsoMinpolyW.time; gcongr

/-! ### `WordRAM/Linear/IsotypicSummands.lean` -/

/-- `IsoPowListW.growAlloc` is monotone in `d`, `n`, `b`. -/
@[gcongr] theorem IsoPowListW.growAlloc_mono {d d' n n' b b' : ℕ} (hd : d ≤ d') (hn : n ≤ n')
    (hb : b ≤ b') :
    IsoPowListW.growAlloc d n b ≤ IsoPowListW.growAlloc d' n' b' := by
  unfold IsoPowListW.growAlloc; gcongr

/-- `IsoPowListW.alloc` is monotone in `d`, `n`, `b`. -/
@[gcongr] theorem IsoPowListW.alloc_mono {d d' n n' b b' : ℕ} (hd : d ≤ d') (hn : n ≤ n')
    (hb : b ≤ b') :
    IsoPowListW.alloc d n b ≤ IsoPowListW.alloc d' n' b' := by
  unfold IsoPowListW.alloc; gcongr

-- `IsoIntsToRatsW.alloc`: an existing lemma of the `gcongr` form.
attribute [gcongr] IsoSumMono.intsToRats_alloc_le

/-- `IsoEvalZW.alloc` is monotone in `d`, `n`, `b`. -/
@[gcongr] theorem IsoEvalZW.alloc_mono {d d' n n' b b' : ℕ} (hd : d ≤ d') (hn : n ≤ n')
    (hb : b ≤ b') :
    IsoEvalZW.alloc d n b ≤ IsoEvalZW.alloc d' n' b' := by
  unfold IsoEvalZW.alloc; gcongr

/-- `IsoPowListW.growTime` is monotone in `d`, `n`, `b`. -/
@[gcongr] theorem IsoPowListW.growTime_mono {d d' n n' b b' : ℕ} (hd : d ≤ d') (hn : n ≤ n')
    (hb : b ≤ b') :
    IsoPowListW.growTime d n b ≤ IsoPowListW.growTime d' n' b' := by
  unfold IsoPowListW.growTime; gcongr

/-- `IsoPowListW.time` is monotone in `d`, `n`, `b`. -/
@[gcongr] theorem IsoPowListW.time_mono {d d' n n' b b' : ℕ} (hd : d ≤ d') (hn : n ≤ n')
    (hb : b ≤ b') :
    IsoPowListW.time d n b ≤ IsoPowListW.time d' n' b' := by
  unfold IsoPowListW.time; gcongr

-- `IsoIntsToRatsW.time`: an existing lemma of the `gcongr` form.
attribute [gcongr] IsoSumMono.intsToRats_time_le

/-- `IsoEvalZW.time` is monotone in `d`, `n`, `b`. -/
@[gcongr] theorem IsoEvalZW.time_mono {d d' n n' b b' : ℕ} (hd : d ≤ d') (hn : n ≤ n')
    (hb : b ≤ b') :
    IsoEvalZW.time d n b ≤ IsoEvalZW.time d' n' b' := by
  unfold IsoEvalZW.time; gcongr

/-- `IsoMatTabW.alloc` is monotone in `d`. -/
@[gcongr] theorem IsoMatTabW.alloc_mono {d d' : ℕ} (hd : d ≤ d') :
    IsoMatTabW.alloc d ≤ IsoMatTabW.alloc d' := by
  unfold IsoMatTabW.alloc; gcongr

/-- `IsoKerBasisW.alloc` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoKerBasisW.alloc_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoKerBasisW.alloc d b ≤ IsoKerBasisW.alloc d' b' := by
  unfold IsoKerBasisW.alloc; gcongr

/-- `IsoMatTabW.time` is monotone in `d`. -/
@[gcongr] theorem IsoMatTabW.time_mono {d d' : ℕ} (hd : d ≤ d') :
    IsoMatTabW.time d ≤ IsoMatTabW.time d' := by
  unfold IsoMatTabW.time; gcongr

/-- `IsoKerBasisW.time` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoKerBasisW.time_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoKerBasisW.time d b ≤ IsoKerBasisW.time d' b' := by
  unfold IsoKerBasisW.time; gcongr

/-- `IsoSumBasisW.mulAlloc` is monotone in `d`, `n`, `b`, `bP`. -/
@[gcongr] theorem IsoSumBasisW.mulAlloc_mono {d d' n n' b b' bP bP' : ℕ} (hd : d ≤ d') (hn : n ≤ n')
    (hb : b ≤ b') (hbP : bP ≤ bP') :
    IsoSumBasisW.mulAlloc d n b bP ≤ IsoSumBasisW.mulAlloc d' n' b' bP' := by
  unfold IsoSumBasisW.mulAlloc; gcongr

/-- `IsoSumBasisW.alloc` is monotone in `d`, `m`, `n`, `b`, `bP`. -/
@[gcongr] theorem IsoSumBasisW.alloc_mono {d d' m m' n n' b b' bP bP' : ℕ} (hd : d ≤ d')
    (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') (hbP : bP ≤ bP') :
    IsoSumBasisW.alloc d m n b bP ≤ IsoSumBasisW.alloc d' m' n' b' bP' := by
  unfold IsoSumBasisW.alloc; gcongr

/-- `IsoSumBasisW.mulTime` is monotone in `d`, `n`, `b`, `bP`. -/
@[gcongr] theorem IsoSumBasisW.mulTime_mono {d d' n n' b b' bP bP' : ℕ} (hd : d ≤ d') (hn : n ≤ n')
    (hb : b ≤ b') (hbP : bP ≤ bP') :
    IsoSumBasisW.mulTime d n b bP ≤ IsoSumBasisW.mulTime d' n' b' bP' := by
  unfold IsoSumBasisW.mulTime; gcongr

/-- `IsoSumBasisW.time` is monotone in `d`, `m`, `n`, `b`, `bP`. -/
@[gcongr] theorem IsoSumBasisW.time_mono {d d' m m' n n' b b' bP bP' : ℕ} (hd : d ≤ d')
    (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') (hbP : bP ≤ bP') :
    IsoSumBasisW.time d m n b bP ≤ IsoSumBasisW.time d' m' n' b' bP' := by
  unfold IsoSumBasisW.time; gcongr

/-- `IsoSummandsW.bodyAlloc` is monotone in `d`, `n`, `b`, `bE`. -/
@[gcongr] theorem IsoSummandsW.bodyAlloc_mono {d d' n n' b b' bE bE' : ℕ} (hd : d ≤ d')
    (hn : n ≤ n') (hb : b ≤ b') (hbE : bE ≤ bE') :
    IsoSummandsW.bodyAlloc d n b bE ≤ IsoSummandsW.bodyAlloc d' n' b' bE' := by
  unfold IsoSummandsW.bodyAlloc; gcongr

/-- `IsoSummandsW.alloc` is monotone in `d`, `m`, `n`, `b`, `bE`. -/
@[gcongr] theorem IsoSummandsW.alloc_mono {d d' m m' n n' b b' bE bE' : ℕ} (hd : d ≤ d')
    (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') (hbE : bE ≤ bE') :
    IsoSummandsW.alloc d m n b bE ≤ IsoSummandsW.alloc d' m' n' b' bE' := by
  unfold IsoSummandsW.alloc; gcongr

/-- `IsoSummandsW.bodyTime` is monotone in `d`, `n`, `b`, `bE`. -/
@[gcongr] theorem IsoSummandsW.bodyTime_mono {d d' n n' b b' bE bE' : ℕ} (hd : d ≤ d') (hn : n ≤ n')
    (hb : b ≤ b') (hbE : bE ≤ bE') :
    IsoSummandsW.bodyTime d n b bE ≤ IsoSummandsW.bodyTime d' n' b' bE' := by
  unfold IsoSummandsW.bodyTime; gcongr

/-- `IsoSummandsW.time` is monotone in `d`, `m`, `n`, `b`, `bE`. -/
@[gcongr] theorem IsoSummandsW.time_mono {d d' m m' n n' b b' bE bE' : ℕ} (hd : d ≤ d')
    (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') (hbE : bE ≤ bE') :
    IsoSummandsW.time d m n b bE ≤ IsoSummandsW.time d' m' n' b' bE' := by
  unfold IsoSummandsW.time; gcongr

/-! ### `WordRAM/Linear/IsotypicSummands2.lean` -/

/-- `IsoSepElemW.initAlloc` is monotone in `d`, `U`, `b`. -/
@[gcongr] theorem IsoSepElemW.initAlloc_mono {d d' U U' b b' : ℕ} (hd : d ≤ d') (hU : U ≤ U')
    (hb : b ≤ b') :
    IsoSepElemW.initAlloc d U b ≤ IsoSepElemW.initAlloc d' U' b' := by
  unfold IsoSepElemW.initAlloc; gcongr

/-- `IsoSepElemW.stepAlloc` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoSepElemW.stepAlloc_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoSepElemW.stepAlloc d b ≤ IsoSepElemW.stepAlloc d' b' := by
  unfold IsoSepElemW.stepAlloc; gcongr

/-- `IsoSepElemW.alloc` is monotone in `d`, `e`, `U`, `b`. -/
@[gcongr] theorem IsoSepElemW.alloc_mono {d d' e e' U U' b b' : ℕ} (hd : d ≤ d') (he : e ≤ e')
    (hU : U ≤ U') (hb : b ≤ b') :
    IsoSepElemW.alloc d e U b ≤ IsoSepElemW.alloc d' e' U' b' := by
  unfold IsoSepElemW.alloc; gcongr

/-- `IsoSum.hornerNum` is monotone in `N`, `U`, `e`. The side goal `1 ≤ _ + 1` of a power is closed
by `omega`. -/
@[gcongr] theorem IsoSum.hornerNum_mono {N N' U U' e e' : ℕ} (hN : N ≤ N') (hU : U ≤ U')
    (he : e ≤ e') :
    IsoSum.hornerNum N U e ≤ IsoSum.hornerNum N' U' e' := by
  unfold IsoSum.hornerNum
  gcongr
  omega

/-- `IsoSum.sepBits` is monotone in `D`, `N`, `U`, `e`. -/
@[gcongr] theorem IsoSum.sepBits_mono {D D' N N' U U' e e' : ℕ} (hD : D ≤ D') (hN : N ≤ N')
    (hU : U ≤ U') (he : e ≤ e') :
    IsoSum.sepBits D N U e ≤ IsoSum.sepBits D' N' U' e' := by
  unfold IsoSum.sepBits; gcongr

/-- `IsoSearchW.bS` is monotone in `e`, `D`, `N`. -/
@[gcongr] theorem IsoSearchW.bS_mono {e e' D D' N N' : ℕ} (he : e ≤ e') (hD : D ≤ D')
    (hN : N ≤ N') :
    IsoSearchW.bS e D N ≤ IsoSearchW.bS e' D' N' := by
  unfold IsoSearchW.bS; gcongr

/-- `IsoSearchW.bZ` is monotone in `d`, `e`, `D`, `N`. -/
@[gcongr] theorem IsoSearchW.bZ_mono {d d' e e' D D' N N' : ℕ} (hd : d ≤ d') (he : e ≤ e')
    (hD : D ≤ D') (hN : N ≤ N') :
    IsoSearchW.bZ d e D N ≤ IsoSearchW.bZ d' e' D' N' := by
  unfold IsoSearchW.bZ; gcongr

/-- `IsoSearchW.iterAlloc` is monotone in `d`, `e`, `D`, `N`. -/
@[gcongr] theorem IsoSearchW.iterAlloc_mono {d d' e e' D D' N N' : ℕ} (hd : d ≤ d') (he : e ≤ e')
    (hD : D ≤ D') (hN : N ≤ N') :
    IsoSearchW.iterAlloc d e D N ≤ IsoSearchW.iterAlloc d' e' D' N' := by
  unfold IsoSearchW.iterAlloc; gcongr

/-- `IsoSearchW.alloc` is monotone in `d`, `e`, `D`, `N`. -/
@[gcongr] theorem IsoSearchW.alloc_mono {d d' e e' D D' N N' : ℕ} (hd : d ≤ d') (he : e ≤ e')
    (hD : D ≤ D') (hN : N ≤ N') :
    IsoSearchW.alloc d e D N ≤ IsoSearchW.alloc d' e' D' N' := by
  unfold IsoSearchW.alloc; gcongr

/-- `IsoSum.cenNum` is monotone in `d`, `ng`, `nb`, `D`, `N`. By cases: at `D' = 0` both sides
vanish, else `gcongr` with the side condition `0 < D'` of `IsoAlg.wordBound_mono'`. -/
@[gcongr] theorem IsoSum.cenNum_mono {d d' ng ng' nb nb' D D' N N' : ℕ} (hd : d ≤ d')
    (hng : ng ≤ ng') (hnb : nb ≤ nb') (hD : D ≤ D') (hN : N ≤ N') :
    IsoSum.cenNum d ng nb D N ≤ IsoSum.cenNum d' ng' nb' D' N' := by
  rcases Nat.eq_zero_or_pos D' with h0 | hpos
  · subst h0
    obtain rfl : D = 0 := Nat.le_zero.1 hD
    have e : IsoSum.cenNum d ng nb 0 N = 0 := by
      unfold IsoSum.cenNum IsoAlg.wordBound
      simp
    rw [e]
    exact Nat.zero_le _
  · unfold IsoSum.cenNum
    gcongr

/-- `IsoCenterGenW.alloc` is monotone in `d`, `ng`, `nb`, `e`, `Dc`, `D`, `N`. -/
@[gcongr] theorem IsoCenterGenW.alloc_mono {d d' ng ng' nb nb' e e' Dc Dc' D D' N N' : ℕ}
    (hd : d ≤ d') (hng : ng ≤ ng') (hnb : nb ≤ nb') (he : e ≤ e') (hDc : Dc ≤ Dc') (hD : D ≤ D')
    (hN : N ≤ N') :
    IsoCenterGenW.alloc d ng nb e Dc D N ≤ IsoCenterGenW.alloc d' ng' nb' e' Dc' D' N' := by
  unfold IsoCenterGenW.alloc; gcongr

/-- `IsoSepElemW.initTime` is monotone in `d`, `U`, `b`. -/
@[gcongr] theorem IsoSepElemW.initTime_mono {d d' U U' b b' : ℕ} (hd : d ≤ d') (hU : U ≤ U')
    (hb : b ≤ b') :
    IsoSepElemW.initTime d U b ≤ IsoSepElemW.initTime d' U' b' := by
  unfold IsoSepElemW.initTime; gcongr

/-- `IsoSepElemW.stepTime` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoSepElemW.stepTime_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoSepElemW.stepTime d b ≤ IsoSepElemW.stepTime d' b' := by
  unfold IsoSepElemW.stepTime; gcongr

/-- `IsoSepElemW.time` is monotone in `d`, `e`, `U`, `b`. -/
@[gcongr] theorem IsoSepElemW.time_mono {d d' e e' U U' b b' : ℕ} (hd : d ≤ d') (he : e ≤ e')
    (hU : U ≤ U') (hb : b ≤ b') :
    IsoSepElemW.time d e U b ≤ IsoSepElemW.time d' e' U' b' := by
  unfold IsoSepElemW.time; gcongr

/-- `IsoSearchW.iterTime` is monotone in `d`, `e`, `D`, `N`. -/
@[gcongr] theorem IsoSearchW.iterTime_mono {d d' e e' D D' N N' : ℕ} (hd : d ≤ d') (he : e ≤ e')
    (hD : D ≤ D') (hN : N ≤ N') :
    IsoSearchW.iterTime d e D N ≤ IsoSearchW.iterTime d' e' D' N' := by
  unfold IsoSearchW.iterTime; gcongr

/-- `IsoSearchW.time` is monotone in `d`, `e`, `D`, `N`. -/
@[gcongr] theorem IsoSearchW.time_mono {d d' e e' D D' N N' : ℕ} (hd : d ≤ d') (he : e ≤ e')
    (hD : D ≤ D') (hN : N ≤ N') :
    IsoSearchW.time d e D N ≤ IsoSearchW.time d' e' D' N' := by
  unfold IsoSearchW.time; gcongr

/-- `IsoCenterGenW.time` is monotone in `d`, `ng`, `nb`, `e`, `Dc`, `D`, `N`. -/
@[gcongr] theorem IsoCenterGenW.time_mono {d d' ng ng' nb nb' e e' Dc Dc' D D' N N' : ℕ}
    (hd : d ≤ d') (hng : ng ≤ ng') (hnb : nb ≤ nb') (he : e ≤ e') (hDc : Dc ≤ Dc') (hD : D ≤ D')
    (hN : N ≤ N') :
    IsoCenterGenW.time d ng nb e Dc D N ≤ IsoCenterGenW.time d' ng' nb' e' Dc' D' N' := by
  unfold IsoCenterGenW.time; gcongr

/-- `IsoClearRowW.alloc` is monotone in `n`, `b`. -/
@[gcongr] theorem IsoClearRowW.alloc_mono {n n' b b' : ℕ} (hn : n ≤ n') (hb : b ≤ b') :
    IsoClearRowW.alloc n b ≤ IsoClearRowW.alloc n' b' := by
  unfold IsoClearRowW.alloc; gcongr

/-- `IsoClearRowW.time` is monotone in `n`, `b`. -/
@[gcongr] theorem IsoClearRowW.time_mono {n n' b b' : ℕ} (hn : n ≤ n') (hb : b ≤ b') :
    IsoClearRowW.time n b ≤ IsoClearRowW.time n' b' := by
  unfold IsoClearRowW.time; gcongr

/-- `IsoMinpolyZW.alloc` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoMinpolyZW.alloc_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoMinpolyZW.alloc d b ≤ IsoMinpolyZW.alloc d' b' := by
  unfold IsoMinpolyZW.alloc; gcongr

/-- `IsoMinpolyZW.time` is monotone in `d`, `b`. -/
@[gcongr] theorem IsoMinpolyZW.time_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IsoMinpolyZW.time d b ≤ IsoMinpolyZW.time d' b' := by
  unfold IsoMinpolyZW.time; gcongr

/-- `IsoSum.cenDen` is monotone in `D`. -/
@[gcongr] theorem IsoSum.cenDen_mono {d : ℕ} {gens : List (Algorithm.Isotypic.Mat d)} {D D' : ℕ}
    (hD : D ≤ D') :
    IsoSum.cenDen gens D ≤ IsoSum.cenDen gens D' := by
  unfold IsoSum.cenDen; gcongr

/-- `IsoSum.evalNum` is monotone in `d`, `Dz`, `Nz`, `S`. By cases: at `Dz' = 0` both sides vanish,
else `gcongr` with the side condition `0 < Dz'` of `IsoAlg.wordBound_mono'`. -/
@[gcongr] theorem IsoSum.evalNum_mono {d d' Dz Dz' Nz Nz' S S' : ℕ} (hd : d ≤ d') (hDz : Dz ≤ Dz')
    (hNz : Nz ≤ Nz') (hS : S ≤ S') :
    IsoSum.evalNum d Dz Nz S ≤ IsoSum.evalNum d' Dz' Nz' S' := by
  rcases Nat.eq_zero_or_pos Dz' with h0 | hpos
  · subst h0
    obtain rfl : Dz = 0 := Nat.le_zero.1 hDz
    have e : IsoSum.evalNum d 0 Nz S = 0 := by
      unfold IsoSum.evalNum IsoAlg.wordBound
      cases S <;> simp
    rw [e]
    exact Nat.zero_le _
  · unfold IsoSum.evalNum
    gcongr

/-- `IsoSum.evalBits` is monotone in `d`, `Dz`, `Nz`, `S`. By cases: at `Dz' = 0` the left side is
`1`, else `gcongr` with the side conditions `0 < Dz'`, `1 ≤ Dz'`. -/
@[gcongr] theorem IsoSum.evalBits_mono {d d' Dz Dz' Nz Nz' S S' : ℕ} (hd : d ≤ d') (hDz : Dz ≤ Dz')
    (hNz : Nz ≤ Nz') (hS : S ≤ S') :
    IsoSum.evalBits d Dz Nz S ≤ IsoSum.evalBits d' Dz' Nz' S' := by
  rcases Nat.eq_zero_or_pos Dz' with h0 | hpos
  · subst h0
    obtain rfl : Dz = 0 := Nat.le_zero.1 hDz
    have e : IsoSum.evalBits d 0 Nz S = 1 := by
      unfold IsoSum.evalBits IsoSum.evalNum IsoAlg.wordBound
      cases S <;> simp
    rw [e]
    unfold IsoSum.evalBits
    omega
  · have h1 : 1 ≤ Dz' := hpos
    unfold IsoSum.evalBits
    gcongr

/-- `IsoSum.sumBits` is monotone in `d`, `Dz`, `Nz`, `S`. -/
@[gcongr] theorem IsoSum.sumBits_mono {d d' Dz Dz' Nz Nz' S S' : ℕ} (hd : d ≤ d') (hDz : Dz ≤ Dz')
    (hNz : Nz ≤ Nz') (hS : S ≤ S') :
    IsoSum.sumBits d Dz Nz S ≤ IsoSum.sumBits d' Dz' Nz' S' := by
  unfold IsoSum.sumBits; gcongr

/-- `IsoSum.zNum` is monotone in `D`, `N`. -/
@[gcongr] theorem IsoSum.zNum_mono {d : ℕ} {gens : List (Algorithm.Isotypic.Mat d)} {D D' N N' : ℕ}
    (hD : D ≤ D') (hN : N ≤ N') :
    IsoSum.zNum gens D N ≤ IsoSum.zNum gens D' N' := by
  unfold IsoSum.zNum; gcongr

/-- `IsotypicW.bz` is monotone in `D`, `N`. -/
@[gcongr] theorem IsotypicW.bz_mono {d : ℕ} {gens : List (Algorithm.Isotypic.Mat d)} {D D' N N' : ℕ}
    (hD : D ≤ D') (hN : N ≤ N') :
    IsotypicW.bz gens D N ≤ IsotypicW.bz gens D' N' := by
  unfold IsotypicW.bz; gcongr

/-- `IsotypicW.frontAlloc` is monotone in `D`, `N`. -/
@[gcongr] theorem IsotypicW.frontAlloc_mono {F : Algorithm.FactorOracle} {d : ℕ} {C : FactorCode F}
    {gens : List (Algorithm.Isotypic.Mat d)} {D D' N N' : ℕ} (hD : D ≤ D') (hN : N ≤ N') :
    IsotypicW.frontAlloc C gens D N ≤ IsotypicW.frontAlloc C gens D' N' := by
  unfold IsotypicW.frontAlloc; gcongr

/-- `IsotypicW.bSum` is monotone in `D`, `N`. -/
@[gcongr] theorem IsotypicW.bSum_mono {F : Algorithm.FactorOracle} {d : ℕ} {C : FactorCode F}
    {gens : List (Algorithm.Isotypic.Mat d)} {D D' N N' : ℕ} (hD : D ≤ D') (hN : N ≤ N') :
    IsotypicW.bSum C gens D N ≤ IsotypicW.bSum C gens D' N' := by
  unfold IsotypicW.bSum; gcongr

/-- `IsotypicW.bEval` is monotone in `D`, `N`. -/
@[gcongr] theorem IsotypicW.bEval_mono {F : Algorithm.FactorOracle} {d : ℕ} {C : FactorCode F}
    {gens : List (Algorithm.Isotypic.Mat d)} {D D' N N' : ℕ} (hD : D ≤ D') (hN : N ≤ N') :
    IsotypicW.bEval C gens D N ≤ IsotypicW.bEval C gens D' N' := by
  unfold IsotypicW.bEval; gcongr

/-- `IsotypicW.alloc` is monotone in `D`, `N`. -/
@[gcongr] theorem IsotypicW.alloc_mono {F : Algorithm.FactorOracle} {d : ℕ} {C : FactorCode F}
    {gens : List (Algorithm.Isotypic.Mat d)} {D D' N N' : ℕ} (hD : D ≤ D') (hN : N ≤ N') :
    IsotypicW.alloc C gens D N ≤ IsotypicW.alloc C gens D' N' := by
  unfold IsotypicW.alloc; gcongr

/-- `IsotypicW.bProd` is monotone in `D`, `N`. -/
@[gcongr] theorem IsotypicW.bProd_mono {F : Algorithm.FactorOracle} {d : ℕ} {C : FactorCode F}
    {gens : List (Algorithm.Isotypic.Mat d)} {D D' N N' : ℕ} (hD : D ≤ D') (hN : N ≤ N') :
    IsotypicW.bProd C gens D N ≤ IsotypicW.bProd C gens D' N' := by
  unfold IsotypicW.bProd; gcongr

/-- `IsotypicW.frontTime` is monotone in `D`, `N`. -/
@[gcongr] theorem IsotypicW.frontTime_mono {F : Algorithm.FactorOracle} {d : ℕ} {C : FactorCode F}
    {gens : List (Algorithm.Isotypic.Mat d)} {D D' N N' : ℕ} (hD : D ≤ D') (hN : N ≤ N') :
    IsotypicW.frontTime C gens D N ≤ IsotypicW.frontTime C gens D' N' := by
  unfold IsotypicW.frontTime; gcongr

/-- `IsotypicW.sumAlloc` is monotone in `D`, `N`. -/
@[gcongr] theorem IsotypicW.sumAlloc_mono {F : Algorithm.FactorOracle} {d : ℕ} {C : FactorCode F}
    {gens : List (Algorithm.Isotypic.Mat d)} {D D' N N' : ℕ} (hD : D ≤ D') (hN : N ≤ N') :
    IsotypicW.sumAlloc C gens D N ≤ IsotypicW.sumAlloc C gens D' N' := by
  unfold IsotypicW.sumAlloc; gcongr

/-- `IsotypicW.sumTime` is monotone in `D`, `N`. -/
@[gcongr] theorem IsotypicW.sumTime_mono {F : Algorithm.FactorOracle} {d : ℕ} {C : FactorCode F}
    {gens : List (Algorithm.Isotypic.Mat d)} {D D' N N' : ℕ} (hD : D ≤ D') (hN : N ≤ N') :
    IsotypicW.sumTime C gens D N ≤ IsotypicW.sumTime C gens D' N' := by
  unfold IsotypicW.sumTime; gcongr

/-- `IsotypicW.time` is monotone in `D`, `N`. -/
@[gcongr] theorem IsotypicW.time_mono {F : Algorithm.FactorOracle} {d : ℕ} {C : FactorCode F}
    {gens : List (Algorithm.Isotypic.Mat d)} {D D' N N' : ℕ} (hD : D ≤ D') (hN : N ≤ N') :
    IsotypicW.time C gens D N ≤ IsotypicW.time C gens D' N' := by
  unfold IsotypicW.time; gcongr

/-! ### `WordRAM/Linear/HalvingTools.lean` -/

/-- `HalvingToolsW.ResVecW.time` is monotone in `n`, `d`, `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.ResVecW.time_mono {n n' d d' β β' ℓ ℓ' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.ResVecW.time n d β ℓ ≤ HalvingToolsW.ResVecW.time n' d' β' ℓ' := by
  unfold HalvingToolsW.ResVecW.time; gcongr

/-- `HalvingToolsW.AgreeW.valDigits` is monotone in `d`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.AgreeW.valDigits_mono {d d' ℓ ℓ' : ℕ} (hd : d ≤ d') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.AgreeW.valDigits d ℓ ≤ HalvingToolsW.AgreeW.valDigits d' ℓ' := by
  unfold HalvingToolsW.AgreeW.valDigits; gcongr

/-- `HalvingToolsW.AgreeW.bodyTime` is monotone in `n`, `d`, `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.AgreeW.bodyTime_mono {n n' d d' β β' ℓ ℓ' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.AgreeW.bodyTime n d β ℓ ≤ HalvingToolsW.AgreeW.bodyTime n' d' β' ℓ' := by
  unfold HalvingToolsW.AgreeW.bodyTime; gcongr

/-- `HalvingToolsW.AgreeW.time` is monotone in `nX`, `n`, `d`, `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.AgreeW.time_mono {nX nX' n n' d d' β β' ℓ ℓ' : ℕ} (hnX : nX ≤ nX')
    (hn : n ≤ n') (hd : d ≤ d') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.AgreeW.time nX n d β ℓ ≤ HalvingToolsW.AgreeW.time nX' n' d' β' ℓ' := by
  unfold HalvingToolsW.AgreeW.time; gcongr

/-- `HalvingToolsW.ResVecW.alloc` is monotone in `n`, `d`, `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.ResVecW.alloc_mono {n n' d d' β β' ℓ ℓ' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.ResVecW.alloc n d β ℓ ≤ HalvingToolsW.ResVecW.alloc n' d' β' ℓ' := by
  unfold HalvingToolsW.ResVecW.alloc; gcongr

/-- `HalvingToolsW.AgreeW.alloc` is monotone in `n`, `d`, `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.AgreeW.alloc_mono {n n' d d' β β' ℓ ℓ' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.AgreeW.alloc n d β ℓ ≤ HalvingToolsW.AgreeW.alloc n' d' β' ℓ' := by
  unfold HalvingToolsW.AgreeW.alloc; gcongr

/-- `HalvingToolsW.EqsBasisW.alloc` is monotone in `n`, `d`, `b`. -/
@[gcongr] theorem HalvingToolsW.EqsBasisW.alloc_mono {n n' d d' b b' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hb : b ≤ b') :
    HalvingToolsW.EqsBasisW.alloc n d b ≤ HalvingToolsW.EqsBasisW.alloc n' d' b' := by
  unfold HalvingToolsW.EqsBasisW.alloc; gcongr

/-- `HalvingToolsW.EqsBasisW.time` is monotone in `n`, `d`, `b`. -/
@[gcongr] theorem HalvingToolsW.EqsBasisW.time_mono {n n' d d' b b' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hb : b ≤ b') :
    HalvingToolsW.EqsBasisW.time n d b ≤ HalvingToolsW.EqsBasisW.time n' d' b' := by
  unfold HalvingToolsW.EqsBasisW.time; gcongr

/-- `HalvingToolsW.InSpanW.alloc` is monotone in `n`, `k`, `b`. -/
@[gcongr] theorem HalvingToolsW.InSpanW.alloc_mono {n n' k k' b b' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hb : b ≤ b') :
    HalvingToolsW.InSpanW.alloc n k b ≤ HalvingToolsW.InSpanW.alloc n' k' b' := by
  unfold HalvingToolsW.InSpanW.alloc; gcongr

/-- `HalvingToolsW.InSpanW.time` is monotone in `n`, `k`, `b`. -/
@[gcongr] theorem HalvingToolsW.InSpanW.time_mono {n n' k k' b b' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hb : b ≤ b') :
    HalvingToolsW.InSpanW.time n k b ≤ HalvingToolsW.InSpanW.time n' k' b' := by
  unfold HalvingToolsW.InSpanW.time; gcongr

/-- `HalvingToolsW.RankOfW.alloc` is monotone in `n`, `c`, `b`. -/
@[gcongr] theorem HalvingToolsW.RankOfW.alloc_mono {n n' c c' b b' : ℕ} (hn : n ≤ n') (hc : c ≤ c')
    (hb : b ≤ b') :
    HalvingToolsW.RankOfW.alloc n c b ≤ HalvingToolsW.RankOfW.alloc n' c' b' := by
  unfold HalvingToolsW.RankOfW.alloc; gcongr

/-- `HalvingToolsW.RankOfW.time` is monotone in `n`, `c`, `b`. -/
@[gcongr] theorem HalvingToolsW.RankOfW.time_mono {n n' c c' b b' : ℕ} (hn : n ≤ n') (hc : c ≤ c')
    (hb : b ≤ b') :
    HalvingToolsW.RankOfW.time n c b ≤ HalvingToolsW.RankOfW.time n' c' b' := by
  unfold HalvingToolsW.RankOfW.time; gcongr

/-- `HalvingToolsW.ResRankW.valBits` is monotone in `d`, `β`. -/
@[gcongr] theorem HalvingToolsW.ResRankW.valBits_mono {d d' β β' : ℕ} (hd : d ≤ d') (hβ : β ≤ β') :
    HalvingToolsW.ResRankW.valBits d β ≤ HalvingToolsW.ResRankW.valBits d' β' := by
  unfold HalvingToolsW.ResRankW.valBits; gcongr

/-- `HalvingToolsW.ResRankW.alloc` is monotone in `n`, `nT`, `d`, `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.ResRankW.alloc_mono {n n' nT nT' d d' β β' ℓ ℓ' : ℕ} (hn : n ≤ n')
    (hnT : nT ≤ nT') (hd : d ≤ d') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.ResRankW.alloc n nT d β ℓ ≤ HalvingToolsW.ResRankW.alloc n' nT' d' β' ℓ' := by
  unfold HalvingToolsW.ResRankW.alloc; gcongr

/-- `HalvingToolsW.ResRankW.time` is monotone in `n`, `nT`, `d`, `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.ResRankW.time_mono {n n' nT nT' d d' β β' ℓ ℓ' : ℕ} (hn : n ≤ n')
    (hnT : nT ≤ nT') (hd : d ≤ d') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.ResRankW.time n nT d β ℓ ≤ HalvingToolsW.ResRankW.time n' nT' d' β' ℓ' := by
  unfold HalvingToolsW.ResRankW.time; gcongr

/-- `HalvingToolsW.SpanEqW.time` is monotone in `nA`, `nB`, `k`, `b`. -/
@[gcongr] theorem HalvingToolsW.SpanEqW.time_mono {nA nA' nB nB' k k' b b' : ℕ} (hnA : nA ≤ nA')
    (hnB : nB ≤ nB') (hk : k ≤ k') (hb : b ≤ b') :
    HalvingToolsW.SpanEqW.time nA nB k b ≤ HalvingToolsW.SpanEqW.time nA' nB' k' b' := by
  unfold HalvingToolsW.SpanEqW.time; gcongr

/-- `HalvingToolsW.SpanEqW.alloc` is monotone in `nA`, `nB`, `k`, `b`. -/
@[gcongr] theorem HalvingToolsW.SpanEqW.alloc_mono {nA nA' nB nB' k k' b b' : ℕ} (hnA : nA ≤ nA')
    (hnB : nB ≤ nB') (hk : k ≤ k') (hb : b ≤ b') :
    HalvingToolsW.SpanEqW.alloc nA nB k b ≤ HalvingToolsW.SpanEqW.alloc nA' nB' k' b' := by
  unfold HalvingToolsW.SpanEqW.alloc; gcongr

/-- `HalvingToolsW.VecActW.time` is monotone in `d`, `n`, `β`. -/
@[gcongr] theorem HalvingToolsW.VecActW.time_mono {d d' n n' β β' : ℕ} (hd : d ≤ d') (hn : n ≤ n')
    (hβ : β ≤ β') :
    HalvingToolsW.VecActW.time d n β ≤ HalvingToolsW.VecActW.time d' n' β' := by
  unfold HalvingToolsW.VecActW.time; gcongr

/-- `HalvingToolsW.VecActW.alloc` is monotone in `d`, `n`, `β`. -/
@[gcongr] theorem HalvingToolsW.VecActW.alloc_mono {d d' n n' β β' : ℕ} (hd : d ≤ d') (hn : n ≤ n')
    (hβ : β ≤ β') :
    HalvingToolsW.VecActW.alloc d n β ≤ HalvingToolsW.VecActW.alloc d' n' β' := by
  unfold HalvingToolsW.VecActW.alloc; gcongr

/-! ### `WordRAM/Linear/HalvingTools2.lean` -/

/-- `HalvingToolsW.IntFlatW.alloc` is monotone in `d`. -/
@[gcongr] theorem HalvingToolsW.IntFlatW.alloc_mono {d d' : ℕ} (hd : d ≤ d') :
    HalvingToolsW.IntFlatW.alloc d ≤ HalvingToolsW.IntFlatW.alloc d' := by
  unfold HalvingToolsW.IntFlatW.alloc; gcongr

/-- `HalvingToolsW.conjBits` is monotone in `d`, `β`. -/
@[gcongr] theorem HalvingToolsW.conjBits_mono {d d' β β' : ℕ} (hd : d ≤ d') (hβ : β ≤ β') :
    HalvingToolsW.conjBits d β ≤ HalvingToolsW.conjBits d' β' := by
  unfold HalvingToolsW.conjBits; gcongr

/-- `HalvingToolsW.ConjActW.bodyAlloc` is monotone in `d`, `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.ConjActW.bodyAlloc_mono {d d' β β' ℓ ℓ' : ℕ} (hd : d ≤ d')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.ConjActW.bodyAlloc d β ℓ ≤ HalvingToolsW.ConjActW.bodyAlloc d' β' ℓ' := by
  unfold HalvingToolsW.ConjActW.bodyAlloc; gcongr

/-- `HalvingToolsW.ConjActW.alloc` is monotone in `d`, `n`, `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.ConjActW.alloc_mono {d d' n n' β β' ℓ ℓ' : ℕ} (hd : d ≤ d')
    (hn : n ≤ n') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.ConjActW.alloc d n β ℓ ≤ HalvingToolsW.ConjActW.alloc d' n' β' ℓ' := by
  unfold HalvingToolsW.ConjActW.alloc; gcongr

/-- `HalvingToolsW.ConjActW.bodyTime` is monotone in `d`, `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.ConjActW.bodyTime_mono {d d' β β' ℓ ℓ' : ℕ} (hd : d ≤ d')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.ConjActW.bodyTime d β ℓ ≤ HalvingToolsW.ConjActW.bodyTime d' β' ℓ' := by
  unfold HalvingToolsW.ConjActW.bodyTime; gcongr

/-- `HalvingToolsW.IntFlatW.time` is monotone in `d`. -/
@[gcongr] theorem HalvingToolsW.IntFlatW.time_mono {d d' : ℕ} (hd : d ≤ d') :
    HalvingToolsW.IntFlatW.time d ≤ HalvingToolsW.IntFlatW.time d' := by
  unfold HalvingToolsW.IntFlatW.time; gcongr

/-- `HalvingToolsW.ConjActW.time` is monotone in `d`, `n`, `β`, `ℓ`. -/
@[gcongr] theorem HalvingToolsW.ConjActW.time_mono {d d' n n' β β' ℓ ℓ' : ℕ} (hd : d ≤ d')
    (hn : n ≤ n') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.ConjActW.time d n β ℓ ≤ HalvingToolsW.ConjActW.time d' n' β' ℓ' := by
  unfold HalvingToolsW.ConjActW.time; gcongr

/-- `HalvingToolsW.FinsetActW.alloc` is monotone in `M`. -/
@[gcongr] theorem HalvingToolsW.FinsetActW.alloc_mono {M M' : ℕ} (hM : M ≤ M') :
    HalvingToolsW.FinsetActW.alloc M ≤ HalvingToolsW.FinsetActW.alloc M' := by
  unfold HalvingToolsW.FinsetActW.alloc; gcongr

/-- `HalvingToolsW.FinsetActW.time` is monotone in `M`. -/
@[gcongr] theorem HalvingToolsW.FinsetActW.time_mono {M M' : ℕ} (hM : M ≤ M') :
    HalvingToolsW.FinsetActW.time M ≤ HalvingToolsW.FinsetActW.time M' := by
  unfold HalvingToolsW.FinsetActW.time; gcongr

/-- `HalvingToolsW.FinsetEqW.time` is monotone in `M`. -/
@[gcongr] theorem HalvingToolsW.FinsetEqW.time_mono {M M' : ℕ} (hM : M ≤ M') :
    HalvingToolsW.FinsetEqW.time M ≤ HalvingToolsW.FinsetEqW.time M' := by
  unfold HalvingToolsW.FinsetEqW.time; gcongr

/-! ### `WordRAM/Linear/HalvingTools3.lean` -/

/-- `HalvingToolsW.KerGensW.alloc` is monotone in `d`, `k`, `n`, `L`, `b`, `s`. -/
@[gcongr] theorem HalvingToolsW.KerGensW.alloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {d d' k k' n n' L L' b b' s s' : ℕ} (hd : d ≤ d') (hk : k ≤ k')
    (hn : n ≤ n') (hL : L ≤ L') (hb : b ≤ b') (hs : s ≤ s') :
    HalvingToolsW.KerGensW.alloc C d k n L b s ≤
      HalvingToolsW.KerGensW.alloc C d' k' n' L' b' s' := by
  unfold HalvingToolsW.KerGensW.alloc; gcongr

/-- `HalvingToolsW.KerGensW.frontTime` is monotone in `N`, `d`, `L`, `b`, `n`, `k`. -/
@[gcongr] theorem HalvingToolsW.KerGensW.frontTime_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {N N' d d' L L' b b' n n' k k' : ℕ} (hN : N ≤ N') (hd : d ≤ d')
    (hL : L ≤ L') (hb : b ≤ b') (hn : n ≤ n') (hk : k ≤ k') :
    HalvingToolsW.KerGensW.frontTime C N d L b n k ≤
      HalvingToolsW.KerGensW.frontTime C N' d' L' b' n' k' := by
  unfold HalvingToolsW.KerGensW.frontTime; gcongr

/-- `HalvingToolsW.KerGensW.time` is monotone in `d`, `k`, `n`, `L`, `b`, `s`. -/
@[gcongr] theorem HalvingToolsW.KerGensW.time_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {d d' k k' n n' L L' b b' s s' : ℕ} (hd : d ≤ d') (hk : k ≤ k')
    (hn : n ≤ n') (hL : L ≤ L') (hb : b ≤ b') (hs : s ≤ s') :
    HalvingToolsW.KerGensW.time C d k n L b s ≤
      HalvingToolsW.KerGensW.time C d' k' n' L' b' s' := by
  unfold HalvingToolsW.KerGensW.time; gcongr

/-! ### `WordRAM/Linear/HalvingTools4.lean` -/

/-- `HalvingToolsW.EncGensW.alloc` is monotone in `n`. -/
@[gcongr] theorem HalvingToolsW.EncGensW.alloc_mono {n n' : ℕ} (hn : n ≤ n') :
    HalvingToolsW.EncGensW.alloc n ≤ HalvingToolsW.EncGensW.alloc n' := by
  unfold HalvingToolsW.EncGensW.alloc; gcongr

/-- `HalvingToolsW.EncGensW.time` is monotone in `n`. -/
@[gcongr] theorem HalvingToolsW.EncGensW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    HalvingToolsW.EncGensW.time n ≤ HalvingToolsW.EncGensW.time n' := by
  unfold HalvingToolsW.EncGensW.time; gcongr

/-- `HalvingToolsW.EvalProgsW.alloc` is monotone in `d`, `L`, `P`, `n`. -/
@[gcongr] theorem HalvingToolsW.EvalProgsW.alloc_mono {d d' L L' P P' n n' : ℕ} (hd : d ≤ d')
    (hL : L ≤ L') (hP : P ≤ P') (hn : n ≤ n') :
    HalvingToolsW.EvalProgsW.alloc d L P n ≤ HalvingToolsW.EvalProgsW.alloc d' L' P' n' := by
  unfold HalvingToolsW.EvalProgsW.alloc; gcongr

/-- `HalvingToolsW.EvalProgsW.bodyTime` is monotone in `d`, `L`, `P`. -/
@[gcongr] theorem HalvingToolsW.EvalProgsW.bodyTime_mono {d d' L L' P P' : ℕ} (hd : d ≤ d')
    (hL : L ≤ L') (hP : P ≤ P') :
    HalvingToolsW.EvalProgsW.bodyTime d L P ≤ HalvingToolsW.EvalProgsW.bodyTime d' L' P' := by
  unfold HalvingToolsW.EvalProgsW.bodyTime; gcongr

/-- `HalvingToolsW.EvalProgsW.time` is monotone in `d`, `L`, `P`, `n`. -/
@[gcongr] theorem HalvingToolsW.EvalProgsW.time_mono {d d' L L' P P' n n' : ℕ} (hd : d ≤ d')
    (hL : L ≤ L') (hP : P ≤ P') (hn : n ≤ n') :
    HalvingToolsW.EvalProgsW.time d L P n ≤ HalvingToolsW.EvalProgsW.time d' L' P' n' := by
  unfold HalvingToolsW.EvalProgsW.time; gcongr

/-- `HalvingToolsW.StabSearchW.alloc` is monotone in `ℓ`. Fixed: `N`, `cs`, `s`, which reach the
abstract bounds `Ca.time`, `Ce.time` of the codes through `ActOrbitW`; at the reference codes all
arguments vary (`StabConjW`, `StabVecSpanW`). -/
@[gcongr] theorem HalvingToolsW.StabSearchW.alloc_mono {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PairStabW.PtRep Cx}
    {rel : {N : ℕ} → Cx N → X N → X N → Bool} {Ca : PairStabW.ActCode R @act}
    {Ce : PairStabW.EqvCode R RC @rel} {N cs s ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.StabSearchW.alloc Ca Ce N cs s ℓ ≤
      HalvingToolsW.StabSearchW.alloc Ca Ce N cs s ℓ' := by
  unfold HalvingToolsW.StabSearchW.alloc; gcongr

/-- `HalvingToolsW.StabValsW.alloc` is monotone in `d`, `L`, `P₁`, `P₂`, `n₁`, `n₂`. -/
@[gcongr] theorem HalvingToolsW.StabValsW.alloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {d d' L L' P₁ P₁' P₂ P₂' n₁ n₁' n₂ n₂' : ℕ} (hd : d ≤ d') (hL : L ≤ L')
    (hP₁ : P₁ ≤ P₁') (hP₂ : P₂ ≤ P₂') (hn₁ : n₁ ≤ n₁') (hn₂ : n₂ ≤ n₂') :
    HalvingToolsW.StabValsW.alloc C d L P₁ P₂ n₁ n₂ ≤
      HalvingToolsW.StabValsW.alloc C d' L' P₁' P₂' n₁' n₂' := by
  unfold HalvingToolsW.StabValsW.alloc; gcongr

/-- `HalvingToolsW.StabFW.alloc` is monotone in `d`, `L`, `ℓ`. Fixed: `n`, `cs`, `s`, which reach
the abstract bounds `Ca.time`, `Ce.time` of the codes through `ActOrbitW`; at the reference codes
all arguments vary (`StabConjW`, `StabVecSpanW`). -/
@[gcongr] theorem HalvingToolsW.StabFW.alloc_mono {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PairStabW.PtRep Cx}
    {rel : {N : ℕ} → Cx N → X N → X N → Bool} {O : Algorithm.MembershipOracle}
    {Ca : PairStabW.ActCode R @act} {Ce : PairStabW.EqvCode R RC @rel} {C : MembershipCode O}
    {n cs s d d' L L' ℓ ℓ' : ℕ} (hd : d ≤ d') (hL : L ≤ L') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.StabFW.alloc Ca Ce C d L n cs s ℓ ≤
      HalvingToolsW.StabFW.alloc Ca Ce C d' L' n cs s ℓ' := by
  unfold HalvingToolsW.StabFW.alloc; gcongr

/-- `HalvingToolsW.StabSearchW.time` is monotone in `ℓ`. Fixed: `N`, `cs`, `s`, which reach the
abstract bounds `Ca.time`, `Ce.time` of the codes through `ActOrbitW`; at the reference codes all
arguments vary (`StabConjW`, `StabVecSpanW`). -/
@[gcongr] theorem HalvingToolsW.StabSearchW.time_mono {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PairStabW.PtRep Cx}
    {rel : {N : ℕ} → Cx N → X N → X N → Bool} {Ca : PairStabW.ActCode R @act}
    {Ce : PairStabW.EqvCode R RC @rel} {N cs s ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.StabSearchW.time Ca Ce N cs s ℓ ≤
      HalvingToolsW.StabSearchW.time Ca Ce N cs s ℓ' := by
  unfold HalvingToolsW.StabSearchW.time; gcongr

/-- `HalvingToolsW.StabValsW.time` is monotone in `d`, `L`, `P₁`, `P₂`, `n₁`, `n₂`. -/
@[gcongr] theorem HalvingToolsW.StabValsW.time_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {d d' L L' P₁ P₁' P₂ P₂' n₁ n₁' n₂ n₂' : ℕ} (hd : d ≤ d') (hL : L ≤ L')
    (hP₁ : P₁ ≤ P₁') (hP₂ : P₂ ≤ P₂') (hn₁ : n₁ ≤ n₁') (hn₂ : n₂ ≤ n₂') :
    HalvingToolsW.StabValsW.time C d L P₁ P₂ n₁ n₂ ≤
      HalvingToolsW.StabValsW.time C d' L' P₁' P₂' n₁' n₂' := by
  unfold HalvingToolsW.StabValsW.time; gcongr

/-- `HalvingToolsW.StabFW.time` is monotone in `d`, `L`, `ℓ`. Fixed: `n`, `cs`, `s`, which reach the
abstract bounds `Ca.time`, `Ce.time` of the codes through `ActOrbitW`; at the reference codes all
arguments vary (`StabConjW`, `StabVecSpanW`). -/
@[gcongr] theorem HalvingToolsW.StabFW.time_mono {X : ℕ → Type} {R : PairStabW.PtRep X}
    {act : {N : ℕ} → Equiv.Perm (Fin N) → X N → X N} {Cx : ℕ → Type} {RC : PairStabW.PtRep Cx}
    {rel : {N : ℕ} → Cx N → X N → X N → Bool} {O : Algorithm.MembershipOracle}
    {Ca : PairStabW.ActCode R @act} {Ce : PairStabW.EqvCode R RC @rel} {C : MembershipCode O}
    {n cs s d d' L L' ℓ ℓ' : ℕ} (hd : d ≤ d') (hL : L ≤ L') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.StabFW.time Ca Ce C d L n cs s ℓ ≤
      HalvingToolsW.StabFW.time Ca Ce C d' L' n cs s ℓ' := by
  unfold HalvingToolsW.StabFW.time; gcongr

/-! ### `WordRAM/Linear/HalvingTools5.lean` -/

/-- `HalvingToolsW.AgreeEncW.time` is monotone in `d`, `β`, `cs`, `s`. -/
@[gcongr] theorem HalvingToolsW.AgreeEncW.time_mono {d d' β β' cs cs' s s' : ℕ} (hd : d ≤ d')
    (hβ : β ≤ β') (hcs : cs ≤ cs') (hs : s ≤ s') :
    HalvingToolsW.AgreeEncW.time d β cs s ≤ HalvingToolsW.AgreeEncW.time d' β' cs' s' := by
  unfold HalvingToolsW.AgreeEncW.time; gcongr

/-- `HalvingToolsW.ConjEncW.time` is monotone in `d`, `s`, `β`. -/
@[gcongr] theorem HalvingToolsW.ConjEncW.time_mono {d d' s s' β β' : ℕ} (hd : d ≤ d') (hs : s ≤ s')
    (hβ : β ≤ β') :
    HalvingToolsW.ConjEncW.time d s β ≤ HalvingToolsW.ConjEncW.time d' s' β' := by
  unfold HalvingToolsW.ConjEncW.time; gcongr

/-- `HalvingToolsW.StabConjW.alloc` is monotone in `d`, `β`, `L`, `n`, `cs`, `s`, `ℓ`. The codes
`refConj d β`, `refAgree d β` vary with `d`, `β`: proof by unfolding `StabFW`, `StabSearchW` and
`ActOrbitW` down to the code fields `ConjEncW.time`, `AgreeEncW.time`. -/
@[gcongr] theorem HalvingToolsW.StabConjW.alloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {d d' β β' L L' n n' cs cs' s s' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hL : L ≤ L') (hn : n ≤ n') (hcs : cs ≤ cs') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.StabConjW.alloc C d β L n cs s ℓ ≤
      HalvingToolsW.StabConjW.alloc C d' β' L' n' cs' s' ℓ' := by
  unfold HalvingToolsW.StabConjW.alloc HalvingToolsW.StabFW.alloc HalvingToolsW.StabSearchW.alloc
    PairStabW.ActOrbitW.stabAlloc PairStabW.ActOrbitW.alloc PairStabW.ActOrbitW.entryAlloc
    PairStabW.ActOrbitW.schAlloc
  have e₁ : ∀ d β N s, (HalvingToolsW.refConj d β).time N s = HalvingToolsW.ConjEncW.time d s β :=
    fun _ _ _ _ => rfl
  have e₂ : ∀ d β N cs s, (HalvingToolsW.refAgree d β).time N cs s =
      HalvingToolsW.AgreeEncW.time d β cs s := fun _ _ _ _ _ => rfl
  simp only [e₁, e₂]
  gcongr

/-- `HalvingToolsW.StabConjW.time` is monotone in `d`, `β`, `L`, `n`, `cs`, `s`, `ℓ`. The codes
`refConj d β`, `refAgree d β` vary with `d`, `β`: proof by unfolding `StabFW`, `StabSearchW` and
`ActOrbitW` down to the code fields `ConjEncW.time`, `AgreeEncW.time`. -/
@[gcongr] theorem HalvingToolsW.StabConjW.time_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {d d' β β' L L' n n' cs cs' s s' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hL : L ≤ L') (hn : n ≤ n') (hcs : cs ≤ cs') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.StabConjW.time C d β L n cs s ℓ ≤
      HalvingToolsW.StabConjW.time C d' β' L' n' cs' s' ℓ' := by
  unfold HalvingToolsW.StabConjW.time HalvingToolsW.StabFW.time HalvingToolsW.StabSearchW.time
    PairStabW.ActOrbitW.stabTime PairStabW.ActOrbitW.time PairStabW.ActOrbitW.roundTime
    PairStabW.ActOrbitW.entryTime PairStabW.ActOrbitW.taskTime PairStabW.ActOrbitW.schTime
    PairStabW.ActOrbitW.schEntryTime PairStabW.ActOrbitW.schTaskTime
  have e₁ : ∀ d β N s, (HalvingToolsW.refConj d β).time N s = HalvingToolsW.ConjEncW.time d s β :=
    fun _ _ _ _ => rfl
  have e₂ : ∀ d β N cs s, (HalvingToolsW.refAgree d β).time N cs s =
      HalvingToolsW.AgreeEncW.time d β cs s := fun _ _ _ _ _ => rfl
  simp only [e₁, e₂]
  gcongr

/-! ### `WordRAM/Linear/HalvingTools6.lean` -/

/-- `HalvingToolsW.SpanEqEncW.time` is monotone in `d`, `β`, `n₀`. -/
@[gcongr] theorem HalvingToolsW.SpanEqEncW.time_mono {d d' β β' n₀ n₀' : ℕ} (hd : d ≤ d')
    (hβ : β ≤ β') (hn₀ : n₀ ≤ n₀') :
    HalvingToolsW.SpanEqEncW.time d β n₀ ≤ HalvingToolsW.SpanEqEncW.time d' β' n₀' := by
  unfold HalvingToolsW.SpanEqEncW.time; gcongr

/-- `HalvingToolsW.VecEncW.time` is monotone in `d`, `s`, `β`. -/
@[gcongr] theorem HalvingToolsW.VecEncW.time_mono {d d' s s' β β' : ℕ} (hd : d ≤ d') (hs : s ≤ s')
    (hβ : β ≤ β') :
    HalvingToolsW.VecEncW.time d s β ≤ HalvingToolsW.VecEncW.time d' s' β' := by
  unfold HalvingToolsW.VecEncW.time; gcongr

/-- `HalvingToolsW.StabVecSpanW.alloc` is monotone in `d`, `β`, `L`, `n`, `s`, `ℓ`. The codes
`refVec d β`, `refSpan d β s` vary with `d`, `β`, `s`: proof by unfolding `StabFW`, `StabSearchW`
and `ActOrbitW` down to the code fields `VecEncW.time`, `SpanEqEncW.time`. -/
@[gcongr] theorem HalvingToolsW.StabVecSpanW.alloc_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {d d' β β' L L' n n' s s' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hL : L ≤ L') (hn : n ≤ n') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.StabVecSpanW.alloc C d β L n s ℓ ≤
      HalvingToolsW.StabVecSpanW.alloc C d' β' L' n' s' ℓ' := by
  unfold HalvingToolsW.StabVecSpanW.alloc HalvingToolsW.StabFW.alloc
    HalvingToolsW.StabSearchW.alloc PairStabW.ActOrbitW.stabAlloc PairStabW.ActOrbitW.alloc
    PairStabW.ActOrbitW.entryAlloc PairStabW.ActOrbitW.schAlloc
  have e₁ : ∀ d β N s, (HalvingToolsW.refVec d β).time N s = HalvingToolsW.VecEncW.time d s β :=
    fun _ _ _ _ => rfl
  have e₂ : ∀ d β n₀ N cs s, (HalvingToolsW.refSpan d β n₀).time N cs s =
      HalvingToolsW.SpanEqEncW.time d β n₀ := fun _ _ _ _ _ _ => rfl
  simp only [e₁, e₂]
  gcongr

/-- `HalvingToolsW.StabVecSpanW.time` is monotone in `d`, `β`, `L`, `n`, `s`, `ℓ`. The codes `refVec
d β`, `refSpan d β s` vary with `d`, `β`, `s`: proof by unfolding `StabFW`, `StabSearchW` and
`ActOrbitW` down to the code fields `VecEncW.time`, `SpanEqEncW.time`. -/
@[gcongr] theorem HalvingToolsW.StabVecSpanW.time_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {d d' β β' L L' n n' s s' ℓ ℓ' : ℕ} (hd : d ≤ d') (hβ : β ≤ β')
    (hL : L ≤ L') (hn : n ≤ n') (hs : s ≤ s') (hℓ : ℓ ≤ ℓ') :
    HalvingToolsW.StabVecSpanW.time C d β L n s ℓ ≤
      HalvingToolsW.StabVecSpanW.time C d' β' L' n' s' ℓ' := by
  unfold HalvingToolsW.StabVecSpanW.time HalvingToolsW.StabFW.time HalvingToolsW.StabSearchW.time
    PairStabW.ActOrbitW.stabTime PairStabW.ActOrbitW.time PairStabW.ActOrbitW.roundTime
    PairStabW.ActOrbitW.entryTime PairStabW.ActOrbitW.taskTime PairStabW.ActOrbitW.schTime
    PairStabW.ActOrbitW.schEntryTime PairStabW.ActOrbitW.schTaskTime
  have e₁ : ∀ d β N s, (HalvingToolsW.refVec d β).time N s = HalvingToolsW.VecEncW.time d s β :=
    fun _ _ _ _ => rfl
  have e₂ : ∀ d β n₀ N cs s, (HalvingToolsW.refSpan d β n₀).time N cs s =
      HalvingToolsW.SpanEqEncW.time d β n₀ := fun _ _ _ _ _ _ => rfl
  simp only [e₁, e₂]
  gcongr

end SingleExponentialLIP.WordRAM
