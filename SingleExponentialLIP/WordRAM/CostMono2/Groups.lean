import SingleExponentialLIP.WordRAM.CostMono
import SingleExponentialLIP.WordRAM.Groups.TupleTransporter2
import SingleExponentialLIP.WordRAM.Groups.TupleTransporter3
import SingleExponentialLIP.WordRAM.Groups.CosetOps
import SingleExponentialLIP.WordRAM.Groups.AltFactors2
import SingleExponentialLIP.WordRAM.Groups.AltFactors3
import SingleExponentialLIP.WordRAM.Groups.SocleFiltration
import SingleExponentialLIP.WordRAM.Groups.CanonTransporter
import SingleExponentialLIP.WordRAM.Groups.CanonTransporter2

/-!
# Monotonicity of the word-RAM cost functions, II: groups (Lemma 11, cosets, Corollary 1)

Continuation of `WordRAM/CostMono.lean` for the word-RAM modules added after it (*Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, Algorithm 1.1): a
`@[gcongr]` lemma `F_mono` (or `F_mono'`, `F_mono''` where that name was taken) for every
natural-number-valued cost function `F` of these modules (`time`, `alloc`, `*Time`, `*Alloc`,
`*Cost`, and the size functions they call), monotone in all its explicit natural-number arguments
that do not occur in later types. See `WordRAM/CostMono2.lean` for the overview.

This file: `Groups/TupleTransporter2`, `TupleTransporter3` (Lemma 11), `CosetOps`, `AltFactors2`,
`AltFactors3` (Lemma 10, alternating factors), `SocleFiltration` (Lemma 9's filtration),
`CanonTransporter`, `CanonTransporter2` (Corollary 1's inner step). Every lemma is proved by
`unfold F; gcongr`, in an order where the lemmas of the functions that `F` calls come first.
-/

namespace SingleExponentialLIP.WordRAM

/-! ### `WordRAM/Groups/TupleTransporter2.lean` -/

/-- `GLOneW.alloc` is monotone in `d`. -/
@[gcongr] theorem GLOneW.alloc_mono {d d' : ℕ} (hd : d ≤ d') :
    GLOneW.alloc d ≤ GLOneW.alloc d' := by
  unfold GLOneW.alloc; gcongr

/-- `MatMulW.alloc` is monotone in `d`, `L₁`, `L₂`. -/
@[gcongr] theorem MatMulW.alloc_mono {d d' L₁ L₁' L₂ L₂' : ℕ} (hd : d ≤ d') (hL₁ : L₁ ≤ L₁')
    (hL₂ : L₂ ≤ L₂') :
    MatMulW.alloc d L₁ L₂ ≤ MatMulW.alloc d' L₁' L₂' := by
  unfold MatMulW.alloc; gcongr

/-- `GLMulW.alloc` is monotone in `d`, `L`. -/
@[gcongr] theorem GLMulW.alloc_mono {d d' L L' : ℕ} (hd : d ≤ d') (hL : L ≤ L') :
    GLMulW.alloc d L ≤ GLMulW.alloc d' L' := by
  unfold GLMulW.alloc; gcongr

/-- `SLPEvalGLW.alloc` is monotone in `d`, `L`, `n`. -/
@[gcongr] theorem SLPEvalGLW.alloc_mono {d d' L L' n n' : ℕ} (hd : d ≤ d') (hL : L ≤ L')
    (hn : n ≤ n') :
    SLPEvalGLW.alloc d L n ≤ SLPEvalGLW.alloc d' L' n' := by
  unfold SLPEvalGLW.alloc; gcongr

/-- `NewRepW.alloc` is monotone in `d`, `L`, `n`. -/
@[gcongr] theorem NewRepW.alloc_mono {d d' L L' n n' : ℕ} (hd : d ≤ d') (hL : L ≤ L')
    (hn : n ≤ n') :
    NewRepW.alloc d L n ≤ NewRepW.alloc d' L' n' := by
  unfold NewRepW.alloc; gcongr

/-- `StabGensW.allocA` is monotone in `N`, `s`, `NS`. -/
@[gcongr] theorem StabGensW.allocA_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' s s' NS NS' : ℕ} (hN : N ≤ N') (hs : s ≤ s') (hNS : NS ≤ NS') :
    StabGensW.allocA C N s NS ≤ StabGensW.allocA C N' s' NS' := by
  unfold StabGensW.allocA; gcongr

/-- `StabGensW.allocB` is monotone in `N`, `d`, `L`, `s`, `NS`. -/
@[gcongr] theorem StabGensW.allocB_mono {N N' d d' L L' s s' NS NS' : ℕ} (hN : N ≤ N') (hd : d ≤ d')
    (hL : L ≤ L') (hs : s ≤ s') (hNS : NS ≤ NS') :
    StabGensW.allocB N d L s NS ≤ StabGensW.allocB N' d' L' s' NS' := by
  unfold StabGensW.allocB; gcongr

/-- `StabGensW.allocC` is monotone in `d`, `NS`. -/
@[gcongr] theorem StabGensW.allocC_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' NS NS' : ℕ} (hd : d ≤ d') (hNS : NS ≤ NS') :
    StabGensW.allocC C d NS ≤ StabGensW.allocC C d' NS' := by
  unfold StabGensW.allocC; gcongr

/-- `StabGensW.alloc` is monotone in `N`, `d`, `L`, `s`. -/
@[gcongr] theorem StabGensW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' d d' L L' s s' : ℕ} (hN : N ≤ N') (hd : d ≤ d') (hL : L ≤ L') (hs : s ≤ s') :
    StabGensW.alloc C N d L s ≤ StabGensW.alloc C N' d' L' s' := by
  unfold StabGensW.alloc; gcongr

/-- `MatMulW.time` is monotone in `d`, `L₁`, `L₂`. -/
@[gcongr] theorem MatMulW.time_mono {d d' L₁ L₁' L₂ L₂' : ℕ} (hd : d ≤ d') (hL₁ : L₁ ≤ L₁')
    (hL₂ : L₂ ≤ L₂') :
    MatMulW.time d L₁ L₂ ≤ MatMulW.time d' L₁' L₂' := by
  unfold MatMulW.time; gcongr

/-- `GLMulW.time` is monotone in `d`, `L`. -/
@[gcongr] theorem GLMulW.time_mono {d d' L L' : ℕ} (hd : d ≤ d') (hL : L ≤ L') :
    GLMulW.time d L ≤ GLMulW.time d' L' := by
  unfold GLMulW.time; gcongr

/-- `SLPEvalGLW.dispatchTime` is monotone in `d`, `L`. -/
@[gcongr] theorem SLPEvalGLW.dispatchTime_mono {d d' L L' : ℕ} (hd : d ≤ d') (hL : L ≤ L') :
    SLPEvalGLW.dispatchTime d L ≤ SLPEvalGLW.dispatchTime d' L' := by
  unfold SLPEvalGLW.dispatchTime; gcongr

/-- `SLPEvalGLW.bodyTime` is monotone in `d`, `L`. -/
@[gcongr] theorem SLPEvalGLW.bodyTime_mono {d d' L L' : ℕ} (hd : d ≤ d') (hL : L ≤ L') :
    SLPEvalGLW.bodyTime d L ≤ SLPEvalGLW.bodyTime d' L' := by
  unfold SLPEvalGLW.bodyTime; gcongr

/-- `GLOneW.time` is monotone in `d`. -/
@[gcongr] theorem GLOneW.time_mono {d d' : ℕ} (hd : d ≤ d') :
    GLOneW.time d ≤ GLOneW.time d' := by
  unfold GLOneW.time; gcongr

/-- `SLPEvalGLW.time` is monotone in `d`, `L`, `n`. -/
@[gcongr] theorem SLPEvalGLW.time_mono {d d' L L' n n' : ℕ} (hd : d ≤ d') (hL : L ≤ L')
    (hn : n ≤ n') :
    SLPEvalGLW.time d L n ≤ SLPEvalGLW.time d' L' n' := by
  unfold SLPEvalGLW.time; gcongr

/-- `NewRepW.time` is monotone in `d`, `L`, `n`. -/
@[gcongr] theorem NewRepW.time_mono {d d' L L' n n' : ℕ} (hd : d ≤ d') (hL : L ≤ L') (hn : n ≤ n') :
    NewRepW.time d L n ≤ NewRepW.time d' L' n' := by
  unfold NewRepW.time; gcongr

/-- `StabGensW.timeA` is monotone in `N`, `s`, `NS`. -/
@[gcongr] theorem StabGensW.timeA_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' s s' NS NS' : ℕ} (hN : N ≤ N') (hs : s ≤ s') (hNS : NS ≤ NS') :
    StabGensW.timeA C N s NS ≤ StabGensW.timeA C N' s' NS' := by
  unfold StabGensW.timeA; gcongr

/-- `StabGensW.timeB` is monotone in `N`, `d`, `L`, `s`, `NS`. -/
@[gcongr] theorem StabGensW.timeB_mono {N N' d d' L L' s s' NS NS' : ℕ} (hN : N ≤ N') (hd : d ≤ d')
    (hL : L ≤ L') (hs : s ≤ s') (hNS : NS ≤ NS') :
    StabGensW.timeB N d L s NS ≤ StabGensW.timeB N' d' L' s' NS' := by
  unfold StabGensW.timeB; gcongr

/-- `StabGensW.timeC` is monotone in `d`, `L`, `NS`. -/
@[gcongr] theorem StabGensW.timeC_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' L L' NS NS' : ℕ} (hd : d ≤ d') (hL : L ≤ L') (hNS : NS ≤ NS') :
    StabGensW.timeC C d L NS ≤ StabGensW.timeC C d' L' NS' := by
  unfold StabGensW.timeC; gcongr

/-- `StabGensW.time` is monotone in `N`, `d`, `L`, `s`. -/
@[gcongr] theorem StabGensW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' d d' L L' s s' : ℕ} (hN : N ≤ N') (hd : d ≤ d') (hL : L ≤ L') (hs : s ≤ s') :
    StabGensW.time C N d L s ≤ StabGensW.time C N' d' L' s' := by
  unfold StabGensW.time; gcongr

/-! ### `WordRAM/Groups/TupleTransporter3.lean` -/

/-- `ClearDenW.alloc` is monotone in `d`, `b`. -/
@[gcongr] theorem ClearDenW.alloc_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    ClearDenW.alloc d b ≤ ClearDenW.alloc d' b' := by
  unfold ClearDenW.alloc; gcongr

/-- `IntBoundW.ibBits` is monotone in `d`, `b`. -/
@[gcongr] theorem IntBoundW.ibBits_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IntBoundW.ibBits d b ≤ IntBoundW.ibBits d' b' := by
  unfold IntBoundW.ibBits; gcongr

/-- `IntBoundW.digBound` is monotone in `d`, `b`. -/
@[gcongr] theorem IntBoundW.digBound_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IntBoundW.digBound d b ≤ IntBoundW.digBound d' b' := by
  unfold IntBoundW.digBound; gcongr

/-- `IntBoundW.alloc` is monotone in `d`, `b`. -/
@[gcongr] theorem IntBoundW.alloc_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IntBoundW.alloc d b ≤ IntBoundW.alloc d' b' := by
  unfold IntBoundW.alloc; gcongr

/-- `TwoAdicStepW.alloc` is monotone in `d`, `L`, `s`. -/
@[gcongr] theorem TwoAdicStepW.alloc_mono' {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' L L' s s' : ℕ} (hd : d ≤ d') (hL : L ≤ L') (hs : s ≤ s') :
    TwoAdicStepW.alloc C d L s ≤ TwoAdicStepW.alloc C d' L' s' := by
  unfold TwoAdicStepW.alloc; gcongr

/-- `TwoAdicIterW.alloc` is monotone in `d`, `L`, `n`, `s`. -/
@[gcongr] theorem TwoAdicIterW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' L L' n n' s s' : ℕ} (hd : d ≤ d') (hL : L ≤ L') (hn : n ≤ n') (hs : s ≤ s') :
    TwoAdicIterW.alloc C d L n s ≤ TwoAdicIterW.alloc C d' L' n' s' := by
  unfold TwoAdicIterW.alloc; gcongr

/-- `VecTransporterW.alloc` is monotone in `d`, `b`, `L`, `s`. -/
@[gcongr] theorem VecTransporterW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' L L' s s' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hL : L ≤ L') (hs : s ≤ s') :
    VecTransporterW.alloc C d b L s ≤ VecTransporterW.alloc C d' b' L' s' := by
  unfold VecTransporterW.alloc; gcongr

/-- `TupleTransW.eqAlloc` is monotone in `d`, `b`, `L`, `s`. -/
@[gcongr] theorem TupleTransW.eqAlloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' L L' s s' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hL : L ≤ L') (hs : s ≤ s') :
    TupleTransW.eqAlloc C d b L s ≤ TupleTransW.eqAlloc C d' b' L' s' := by
  unfold TupleTransW.eqAlloc; gcongr

/-- `TupleTransW.alloc` is monotone in `d`, `b`, `L`, `s`, `k`. -/
@[gcongr] theorem TupleTransW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' L L' s s' k k' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hL : L ≤ L') (hs : s ≤ s')
    (hk : k ≤ k') :
    TupleTransW.alloc C d b L s k ≤ TupleTransW.alloc C d' b' L' s' k' := by
  unfold TupleTransW.alloc; gcongr

/-- `IntBoundW.isoBits` is monotone in `d`, `b`. -/
@[gcongr] theorem IntBoundW.isoBits_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IntBoundW.isoBits d b ≤ IntBoundW.isoBits d' b' := by
  unfold IntBoundW.isoBits; gcongr

/-- `TupleTransW.tupL` is monotone in `d`, `b`. -/
@[gcongr] theorem TupleTransW.tupL_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    TupleTransW.tupL d b ≤ TupleTransW.tupL d' b' := by
  unfold TupleTransW.tupL; gcongr

/-- `ClearDenW.time` is monotone in `d`, `b`. -/
@[gcongr] theorem ClearDenW.time_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    ClearDenW.time d b ≤ ClearDenW.time d' b' := by
  unfold ClearDenW.time; gcongr

/-- `IntBoundW.time` is monotone in `d`, `b`. -/
@[gcongr] theorem IntBoundW.time_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    IntBoundW.time d b ≤ IntBoundW.time d' b' := by
  unfold IntBoundW.time; gcongr

/-- `TwoAdicStepW.time` is monotone in `d`, `L`, `s`. -/
@[gcongr] theorem TwoAdicStepW.time_mono' {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' L L' s s' : ℕ} (hd : d ≤ d') (hL : L ≤ L') (hs : s ≤ s') :
    TwoAdicStepW.time C d L s ≤ TwoAdicStepW.time C d' L' s' := by
  unfold TwoAdicStepW.time; gcongr

/-- `TwoAdicIterW.time` is monotone in `d`, `L`, `n`, `s`. -/
@[gcongr] theorem TwoAdicIterW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' L L' n n' s s' : ℕ} (hd : d ≤ d') (hL : L ≤ L') (hn : n ≤ n') (hs : s ≤ s') :
    TwoAdicIterW.time C d L n s ≤ TwoAdicIterW.time C d' L' n' s' := by
  unfold TwoAdicIterW.time; gcongr

/-- `VecTransporterW.time` is monotone in `d`, `b`, `L`, `s`. -/
@[gcongr] theorem VecTransporterW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' L L' s s' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hL : L ≤ L') (hs : s ≤ s') :
    VecTransporterW.time C d b L s ≤ VecTransporterW.time C d' b' L' s' := by
  unfold VecTransporterW.time; gcongr

/-- `TupleTransW.eqTime` is monotone in `d`, `b`, `L`, `s`. -/
@[gcongr] theorem TupleTransW.eqTime_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' L L' s s' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hL : L ≤ L') (hs : s ≤ s') :
    TupleTransW.eqTime C d b L s ≤ TupleTransW.eqTime C d' b' L' s' := by
  unfold TupleTransW.eqTime; gcongr

/-- `TupleTransW.time` is monotone in `d`, `b`, `L`, `s`, `k`. -/
@[gcongr] theorem TupleTransW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' L L' s s' k k' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hL : L ≤ L') (hs : s ≤ s')
    (hk : k ≤ k') :
    TupleTransW.time C d b L s k ≤ TupleTransW.time C d' b' L' s' k' := by
  unfold TupleTransW.time; gcongr

/-- `VecTransporterW.isoL` is monotone in `d`, `b`. -/
@[gcongr] theorem VecTransporterW.isoL_mono {d d' b b' : ℕ} (hd : d ≤ d') (hb : b ≤ b') :
    VecTransporterW.isoL d b ≤ VecTransporterW.isoL d' b' := by
  unfold VecTransporterW.isoL; gcongr

/-! ### `WordRAM/Groups/CosetOps.lean` -/

/-- `BlockW.alloc` is monotone in `D`. -/
@[gcongr] theorem BlockW.alloc_mono {D D' : ℕ} (hD : D ≤ D') :
    BlockW.alloc D ≤ BlockW.alloc D' := by
  unfold BlockW.alloc; gcongr

/-- `BlockW.time` is monotone in `D`. -/
@[gcongr] theorem BlockW.time_mono {D D' : ℕ} (hD : D ≤ D') :
    BlockW.time D ≤ BlockW.time D' := by
  unfold BlockW.time; gcongr

/-- `BlocksW.time` is monotone in `m`, `D`. -/
@[gcongr] theorem BlocksW.time_mono {m m' D D' : ℕ} (hm : m ≤ m') (hD : D ≤ D') :
    BlocksW.time m D ≤ BlocksW.time m' D' := by
  unfold BlocksW.time; gcongr

/-- `ColCombW.alloc` is monotone in `e`, `m`, `n`, `β`. -/
@[gcongr] theorem ColCombW.alloc_mono {e e' m m' n n' β β' : ℕ} (he : e ≤ e') (hm : m ≤ m')
    (hn : n ≤ n') (hβ : β ≤ β') :
    ColCombW.alloc e m n β ≤ ColCombW.alloc e' m' n' β' := by
  unfold ColCombW.alloc; gcongr

/-- `ColCombW.time` is monotone in `e`, `m`, `n`, `β`. -/
@[gcongr] theorem ColCombW.time_mono {e e' m m' n n' β β' : ℕ} (he : e ≤ e') (hm : m ≤ m')
    (hn : n ≤ n') (hβ : β ≤ β') :
    ColCombW.time e m n β ≤ ColCombW.time e' m' n' β' := by
  unfold ColCombW.time; gcongr

/-- `ColsOfIntW.alloc` is monotone in `d`. -/
@[gcongr] theorem ColsOfIntW.alloc_mono {d d' : ℕ} (hd : d ≤ d') :
    ColsOfIntW.alloc d ≤ ColsOfIntW.alloc d' := by
  unfold ColsOfIntW.alloc; gcongr

/-- `ColsOfIntW.time` is monotone in `d`. -/
@[gcongr] theorem ColsOfIntW.time_mono {d d' : ℕ} (hd : d ≤ d') :
    ColsOfIntW.time d ≤ ColsOfIntW.time d' := by
  unfold ColsOfIntW.time; gcongr

/-- `ConjW.bits1` is monotone in `d`, `β₀`. -/
@[gcongr] theorem ConjW.bits1_mono {d d' β₀ β₀' : ℕ} (hd : d ≤ d') (hβ₀ : β₀ ≤ β₀') :
    ConjW.bits1 d β₀ ≤ ConjW.bits1 d' β₀' := by
  unfold ConjW.bits1; gcongr

/-- `ConjW.bits3` is monotone in `d`, `β₀`. -/
@[gcongr] theorem ConjW.bits3_mono {d d' β₀ β₀' : ℕ} (hd : d ≤ d') (hβ₀ : β₀ ≤ β₀') :
    ConjW.bits3 d β₀ ≤ ConjW.bits3 d' β₀' := by
  unfold ConjW.bits3; gcongr

/-- `ConjW.bits2` is monotone in `d`, `β₀`. -/
@[gcongr] theorem ConjW.bits2_mono {d d' β₀ β₀' : ℕ} (hd : d ≤ d') (hβ₀ : β₀ ≤ β₀') :
    ConjW.bits2 d β₀ ≤ ConjW.bits2 d' β₀' := by
  unfold ConjW.bits2; gcongr

/-- `ConjW.bits4` is monotone in `d`, `β₀`. -/
@[gcongr] theorem ConjW.bits4_mono {d d' β₀ β₀' : ℕ} (hd : d ≤ d') (hβ₀ : β₀ ≤ β₀') :
    ConjW.bits4 d β₀ ≤ ConjW.bits4 d' β₀' := by
  unfold ConjW.bits4; gcongr

/-- `ConjW.bitsT` is monotone in `d`, `β₀`. -/
@[gcongr] theorem ConjW.bitsT_mono {d d' β₀ β₀' : ℕ} (hd : d ≤ d') (hβ₀ : β₀ ≤ β₀') :
    ConjW.bitsT d β₀ ≤ ConjW.bitsT d' β₀' := by
  unfold ConjW.bitsT; gcongr

/-- `ConjW.alloc` is monotone in `d`, `β₀`. -/
@[gcongr] theorem ConjW.alloc_mono {d d' β₀ β₀' : ℕ} (hd : d ≤ d') (hβ₀ : β₀ ≤ β₀') :
    ConjW.alloc d β₀ ≤ ConjW.alloc d' β₀' := by
  unfold ConjW.alloc; gcongr

/-- `ConjW.time` is monotone in `d`, `β₀`. -/
@[gcongr] theorem ConjW.time_mono {d d' β₀ β₀' : ℕ} (hd : d ≤ d') (hβ₀ : β₀ ≤ β₀') :
    ConjW.time d β₀ ≤ ConjW.time d' β₀' := by
  unfold ConjW.time; gcongr

/-- `VecCatW.alloc` is monotone in `d₁`, `d₂`. -/
@[gcongr] theorem VecCatW.alloc_mono {d₁ d₁' d₂ d₂' : ℕ} (hd₁ : d₁ ≤ d₁') (hd₂ : d₂ ≤ d₂') :
    VecCatW.alloc d₁ d₂ ≤ VecCatW.alloc d₁' d₂' := by
  unfold VecCatW.alloc; gcongr

/-- `ImageW.alloc` is monotone in `d`, `n'`, `β`. -/
@[gcongr] theorem ImageW.alloc_mono {d d' n' n'' β β' : ℕ} (hd : d ≤ d') (hn' : n' ≤ n'')
    (hβ : β ≤ β') :
    ImageW.alloc d n' β ≤ ImageW.alloc d' n'' β' := by
  unfold ImageW.alloc; gcongr

/-- `ImageW.time` is monotone in `d`, `n'`, `β`. -/
@[gcongr] theorem ImageW.time_mono {d d' n' n'' β β' : ℕ} (hd : d ≤ d') (hn' : n' ≤ n'')
    (hβ : β ≤ β') :
    ImageW.time d n' β ≤ ImageW.time d' n'' β' := by
  unfold ImageW.time; gcongr

/-- `VecCatW.time` is monotone in `d₁`, `d₂`. -/
@[gcongr] theorem VecCatW.time_mono {d₁ d₁' d₂ d₂' : ℕ} (hd₁ : d₁ ≤ d₁') (hd₂ : d₂ ≤ d₂') :
    VecCatW.time d₁ d₂ ≤ VecCatW.time d₁' d₂' := by
  unfold VecCatW.time; gcongr

/-- `ProdW.alloc` is monotone in `d₁`, `d₂`, `m`. -/
@[gcongr] theorem ProdW.alloc_mono {d₁ d₁' d₂ d₂' m m' : ℕ} (hd₁ : d₁ ≤ d₁') (hd₂ : d₂ ≤ d₂')
    (hm : m ≤ m') :
    ProdW.alloc d₁ d₂ m ≤ ProdW.alloc d₁' d₂' m' := by
  unfold ProdW.alloc; gcongr

/-- `ProdW.gensTime` is monotone in `D`, `m₁`, `m₂`. -/
@[gcongr] theorem ProdW.gensTime_mono {D D' m₁ m₁' m₂ m₂' : ℕ} (hD : D ≤ D') (hm₁ : m₁ ≤ m₁')
    (hm₂ : m₂ ≤ m₂') :
    ProdW.gensTime D m₁ m₂ ≤ ProdW.gensTime D' m₁' m₂' := by
  unfold ProdW.gensTime; gcongr

/-- `ProdW.time` is monotone in `d₁`, `d₂`, `m₁`, `m₂`. -/
@[gcongr] theorem ProdW.time_mono {d₁ d₁' d₂ d₂' m₁ m₁' m₂ m₂' : ℕ} (hd₁ : d₁ ≤ d₁')
    (hd₂ : d₂ ≤ d₂') (hm₁ : m₁ ≤ m₁') (hm₂ : m₂ ≤ m₂') :
    ProdW.time d₁ d₂ m₁ m₂ ≤ ProdW.time d₁' d₂' m₁' m₂' := by
  unfold ProdW.time; gcongr

/-- `GramW.alloc` is monotone in `n`, `d`, `β`. -/
@[gcongr] theorem GramW.alloc_mono {n n' d d' β β' : ℕ} (hn : n ≤ n') (hd : d ≤ d') (hβ : β ≤ β') :
    GramW.alloc n d β ≤ GramW.alloc n' d' β' := by
  unfold GramW.alloc; gcongr

/-- `GramW.time` is monotone in `n`, `d`, `β`. -/
@[gcongr] theorem GramW.time_mono {n n' d d' β β' : ℕ} (hn : n ≤ n') (hd : d ≤ d') (hβ : β ≤ β') :
    GramW.time n d β ≤ GramW.time n' d' β' := by
  unfold GramW.time; gcongr

/-- `HeaderW.time` is monotone in `n`. -/
@[gcongr] theorem HeaderW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    HeaderW.time n ≤ HeaderW.time n' := by
  unfold HeaderW.time; gcongr

/-- `MemCosetW.alloc` is monotone in `n'`, `d`, `b`, `G`. -/
@[gcongr] theorem MemCosetW.alloc_mono {O : Algorithm.MembershipOracle} {MC : MembershipCode O}
    {n' n'' d d' b b' G G' : ℕ} (hn' : n' ≤ n'') (hd : d ≤ d') (hb : b ≤ b') (hG : G ≤ G') :
    MemCosetW.alloc MC n' d b G ≤ MemCosetW.alloc MC n'' d' b' G' := by
  unfold MemCosetW.alloc; gcongr

/-- `MemCosetW.time` is monotone in `n'`, `d`, `b`, `G`, `L`. -/
@[gcongr] theorem MemCosetW.time_mono {O : Algorithm.MembershipOracle} {MC : MembershipCode O}
    {n' n'' d d' b b' G G' L L' : ℕ} (hn' : n' ≤ n'') (hd : d ≤ d') (hb : b ≤ b') (hG : G ≤ G')
    (hL : L ≤ L') :
    MemCosetW.time MC n' d b G L ≤ MemCosetW.time MC n'' d' b' G' L' := by
  unfold MemCosetW.time; gcongr

/-- `RebaseW.stepAlloc` is monotone in `d`, `β₀`, `m`. -/
@[gcongr] theorem RebaseW.stepAlloc_mono {d d' β₀ β₀' m m' : ℕ} (hd : d ≤ d') (hβ₀ : β₀ ≤ β₀')
    (hm : m ≤ m') :
    RebaseW.stepAlloc d β₀ m ≤ RebaseW.stepAlloc d' β₀' m' := by
  unfold RebaseW.stepAlloc; gcongr

/-- `RebaseW.beta0` is monotone in `n`, `d`, `b`, `βg`. -/
@[gcongr] theorem RebaseW.beta0_mono {n n' d d' b b' βg βg' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hb : b ≤ b') (hβg : βg ≤ βg') :
    RebaseW.beta0 n d b βg ≤ RebaseW.beta0 n' d' b' βg' := by
  unfold RebaseW.beta0; gcongr

/-- `RebaseW.betaR` is monotone in `n`, `d`, `b`, `βr`. -/
@[gcongr] theorem RebaseW.betaR_mono {n n' d d' b b' βr βr' : ℕ} (hn : n ≤ n') (hd : d ≤ d')
    (hb : b ≤ b') (hβr : βr ≤ βr') :
    RebaseW.betaR n d b βr ≤ RebaseW.betaR n' d' b' βr' := by
  unfold RebaseW.betaR; gcongr

/-- `RebaseW.alloc` is monotone in `n`, `n'`, `d`, `b`, `βg`, `βr`, `m`. -/
@[gcongr] theorem RebaseW.alloc_mono {n n₂ n' n'₂ d d₂ b b₂ βg βg₂ βr βr₂ m m₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hd : d ≤ d₂) (hb : b ≤ b₂) (hβg : βg ≤ βg₂) (hβr : βr ≤ βr₂) (hm : m ≤ m₂) :
    RebaseW.alloc n n' d b βg βr m ≤ RebaseW.alloc n₂ n'₂ d₂ b₂ βg₂ βr₂ m₂ := by
  unfold RebaseW.alloc; gcongr

/-- `RebaseListW.alloc` is monotone in `n`, `n'`, `d`, `b`, `βg`, `βr`, `m`. -/
@[gcongr] theorem RebaseListW.alloc_mono {n n₂ n' n'₂ d d₂ b b₂ βg βg₂ βr βr₂ m m₂ : ℕ}
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hd : d ≤ d₂) (hb : b ≤ b₂) (hβg : βg ≤ βg₂) (hβr : βr ≤ βr₂)
    (hm : m ≤ m₂) :
    RebaseListW.alloc n n' d b βg βr m ≤ RebaseListW.alloc n₂ n'₂ d₂ b₂ βg₂ βr₂ m₂ := by
  unfold RebaseListW.alloc; gcongr

/-- `RebaseW.bodyTime` is monotone in `d`, `β₀`, `m`. -/
@[gcongr] theorem RebaseW.bodyTime_mono {d d' β₀ β₀' m m' : ℕ} (hd : d ≤ d') (hβ₀ : β₀ ≤ β₀')
    (hm : m ≤ m') :
    RebaseW.bodyTime d β₀ m ≤ RebaseW.bodyTime d' β₀' m' := by
  unfold RebaseW.bodyTime; gcongr

/-- `RebaseW.time` is monotone in `n`, `n'`, `d`, `b`, `βg`, `βr`, `m`. -/
@[gcongr] theorem RebaseW.time_mono {n n₂ n' n'₂ d d₂ b b₂ βg βg₂ βr βr₂ m m₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hd : d ≤ d₂) (hb : b ≤ b₂) (hβg : βg ≤ βg₂) (hβr : βr ≤ βr₂) (hm : m ≤ m₂) :
    RebaseW.time n n' d b βg βr m ≤ RebaseW.time n₂ n'₂ d₂ b₂ βg₂ βr₂ m₂ := by
  unfold RebaseW.time; gcongr

/-- `RebaseListW.time` is monotone in `n`, `n'`, `d`, `b`, `βg`, `βr`, `m`. -/
@[gcongr] theorem RebaseListW.time_mono {n n₂ n' n'₂ d d₂ b b₂ βg βg₂ βr βr₂ m m₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hd : d ≤ d₂) (hb : b ≤ b₂) (hβg : βg ≤ βg₂) (hβr : βr ≤ βr₂) (hm : m ≤ m₂) :
    RebaseListW.time n n' d b βg βr m ≤ RebaseListW.time n₂ n'₂ d₂ b₂ βg₂ βr₂ m₂ := by
  unfold RebaseListW.time; gcongr

/-- `RebaseSpanW.alloc` is monotone in `n'`, `d`, `b`, `βg`, `βr`, `m`. -/
@[gcongr] theorem RebaseSpanW.alloc_mono {O : Algorithm.SquareHNFOracle} {SC : SquareHNFCode O}
    {n : ℕ} {X : List (Algorithm.Vec n)} {n' n'₂ d d₂ b b₂ βg βg₂ βr βr₂ m m₂ : ℕ} (hn' : n' ≤ n'₂)
    (hd : d ≤ d₂) (hb : b ≤ b₂) (hβg : βg ≤ βg₂) (hβr : βr ≤ βr₂) (hm : m ≤ m₂) :
    RebaseSpanW.alloc SC X n' d b βg βr m ≤ RebaseSpanW.alloc SC X n'₂ d₂ b₂ βg₂ βr₂ m₂ := by
  unfold RebaseSpanW.alloc; gcongr

/-- `RebaseSpanW.time` is monotone in `n'`, `d`, `b`, `βg`, `βr`, `m`. -/
@[gcongr] theorem RebaseSpanW.time_mono {O : Algorithm.SquareHNFOracle} {SC : SquareHNFCode O}
    {n : ℕ} {X : List (Algorithm.Vec n)} {n' n'₂ d d₂ b b₂ βg βg₂ βr βr₂ m m₂ : ℕ} (hn' : n' ≤ n'₂)
    (hd : d ≤ d₂) (hb : b ≤ b₂) (hβg : βg ≤ βg₂) (hβr : βr ≤ βr₂) (hm : m ≤ m₂) :
    RebaseSpanW.time SC X n' d b βg βr m ≤ RebaseSpanW.time SC X n'₂ d₂ b₂ βg₂ βr₂ m₂ := by
  unfold RebaseSpanW.time; gcongr

/-! ### `WordRAM/Groups/AltFactors2.lean` -/

/-- `BetaSearchW.entryAlloc` is monotone in `t`, `t'`. -/
@[gcongr] theorem BetaSearchW.entryAlloc_mono {t t₂ t' t'₂ : ℕ} (ht : t ≤ t₂) (ht' : t' ≤ t'₂) :
    BetaSearchW.entryAlloc t t' ≤ BetaSearchW.entryAlloc t₂ t'₂ := by
  unfold BetaSearchW.entryAlloc; gcongr

/-- `BetaSearchW.frontAlloc` is monotone in `t`, `t'`. -/
@[gcongr] theorem BetaSearchW.frontAlloc_mono {t t₂ t' t'₂ : ℕ} (ht : t ≤ t₂) (ht' : t' ≤ t'₂) :
    BetaSearchW.frontAlloc t t' ≤ BetaSearchW.frontAlloc t₂ t'₂ := by
  unfold BetaSearchW.frontAlloc; gcongr

/-- `BetaSearchW.alloc` is monotone in `t`, `t'`, `na`. -/
@[gcongr] theorem BetaSearchW.alloc_mono {t t₂ t' t'₂ na na₂ : ℕ} (ht : t ≤ t₂) (ht' : t' ≤ t'₂)
    (hna : na ≤ na₂) :
    BetaSearchW.alloc t t' na ≤ BetaSearchW.alloc t₂ t'₂ na₂ := by
  unfold BetaSearchW.alloc; gcongr

/-- `BetaSearchW.entryTime` is monotone in `t`, `t'`. -/
@[gcongr] theorem BetaSearchW.entryTime_mono {t t₂ t' t'₂ : ℕ} (ht : t ≤ t₂) (ht' : t' ≤ t'₂) :
    BetaSearchW.entryTime t t' ≤ BetaSearchW.entryTime t₂ t'₂ := by
  unfold BetaSearchW.entryTime; gcongr

/-- `BetaSearchW.frontTime` is monotone in `t`, `t'`, `na`. -/
@[gcongr] theorem BetaSearchW.frontTime_mono {t t₂ t' t'₂ na na₂ : ℕ} (ht : t ≤ t₂) (ht' : t' ≤ t'₂)
    (hna : na ≤ na₂) :
    BetaSearchW.frontTime t t' na ≤ BetaSearchW.frontTime t₂ t'₂ na₂ := by
  unfold BetaSearchW.frontTime; gcongr

/-- `BetaSearchW.testTime` is monotone in `t`, `t'`, `na`. -/
@[gcongr] theorem BetaSearchW.testTime_mono {t t₂ t' t'₂ na na₂ : ℕ} (ht : t ≤ t₂) (ht' : t' ≤ t'₂)
    (hna : na ≤ na₂) :
    BetaSearchW.testTime t t' na ≤ BetaSearchW.testTime t₂ t'₂ na₂ := by
  unfold BetaSearchW.testTime; gcongr

/-- `BetaSearchW.time` is monotone in `t`, `t'`, `na`. -/
@[gcongr] theorem BetaSearchW.time_mono {t t₂ t' t'₂ na na₂ : ℕ} (ht : t ≤ t₂) (ht' : t' ≤ t'₂)
    (hna : na ≤ na₂) :
    BetaSearchW.time t t' na ≤ BetaSearchW.time t₂ t'₂ na₂ := by
  unfold BetaSearchW.time; gcongr

/-! ### `WordRAM/Groups/AltFactors3.lean` -/

/-- `AltFactors3W.cjIterAlloc` is monotone in `N`, `ly`, `t`. -/
@[gcongr] theorem AltFactors3W.cjIterAlloc_mono {OM : Algorithm.MembershipOracle}
    {CM : MembershipCode OM} {N N' ly ly' t t' : ℕ} (hN : N ≤ N') (hly : ly ≤ ly') (ht : t ≤ t') :
    AltFactors3W.cjIterAlloc CM N ly t ≤ AltFactors3W.cjIterAlloc CM N' ly' t' := by
  unfold AltFactors3W.cjIterAlloc; gcongr

/-- `AltFactors3W.cjAlloc` is monotone in `N`, `lx`, `ly`, `t`. -/
@[gcongr] theorem AltFactors3W.cjAlloc_mono' {OM : Algorithm.MembershipOracle}
    {CM : MembershipCode OM} {N N' lx lx' ly ly' t t' : ℕ} (hN : N ≤ N') (hlx : lx ≤ lx')
    (hly : ly ≤ ly') (ht : t ≤ t') :
    AltFactors3W.cjAlloc CM N lx ly t ≤ AltFactors3W.cjAlloc CM N' lx' ly' t' := by
  unfold AltFactors3W.cjAlloc; gcongr

/-- `AltFactors3W.btAlloc` is monotone in `N`, `L`. -/
@[gcongr] theorem AltFactors3W.btAlloc_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {N N' L L' : ℕ} (hN : N ≤ N') (hL : L ≤ L') :
    AltFactors3W.btAlloc CM CQ N L ≤ AltFactors3W.btAlloc CM CQ N' L' := by
  unfold AltFactors3W.btAlloc; gcongr

/-- `AltFactors3W.acAlloc` is monotone in `N`, `k`, `L`. -/
@[gcongr] theorem AltFactors3W.acAlloc_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {N N' k k' L L' : ℕ} (hN : N ≤ N') (hk : k ≤ k') (hL : L ≤ L') :
    AltFactors3W.acAlloc CM CQ N k L ≤ AltFactors3W.acAlloc CM CQ N' k' L' := by
  unfold AltFactors3W.acAlloc; gcongr

/-- `AltFactors3W.cjIterTime` is monotone in `N`, `ly`, `t`. -/
@[gcongr] theorem AltFactors3W.cjIterTime_mono {OM : Algorithm.MembershipOracle}
    {CM : MembershipCode OM} {N N' ly ly' t t' : ℕ} (hN : N ≤ N') (hly : ly ≤ ly') (ht : t ≤ t') :
    AltFactors3W.cjIterTime CM N ly t ≤ AltFactors3W.cjIterTime CM N' ly' t' := by
  unfold AltFactors3W.cjIterTime; gcongr

/-- `AltFactors3W.cjTime` is monotone in `N`, `lx`, `ly`, `t`. -/
@[gcongr] theorem AltFactors3W.cjTime_mono' {OM : Algorithm.MembershipOracle}
    {CM : MembershipCode OM} {N N' lx lx' ly ly' t t' : ℕ} (hN : N ≤ N') (hlx : lx ≤ lx')
    (hly : ly ≤ ly') (ht : t ≤ t') :
    AltFactors3W.cjTime CM N lx ly t ≤ AltFactors3W.cjTime CM N' lx' ly' t' := by
  unfold AltFactors3W.cjTime; gcongr

/-- `AltFactors3W.btTime` is monotone in `N`, `L`. -/
@[gcongr] theorem AltFactors3W.btTime_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {N N' L L' : ℕ} (hN : N ≤ N') (hL : L ≤ L') :
    AltFactors3W.btTime CM CQ N L ≤ AltFactors3W.btTime CM CQ N' L' := by
  unfold AltFactors3W.btTime; gcongr

/-- `AltFactors3W.facTime` is monotone in `N`, `L`. -/
@[gcongr] theorem AltFactors3W.facTime_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {N N' L L' : ℕ} (hN : N ≤ N') (hL : L ≤ L') :
    AltFactors3W.facTime CM CQ N L ≤ AltFactors3W.facTime CM CQ N' L' := by
  unfold AltFactors3W.facTime; gcongr

/-- `AltFactors3W.acTime` is monotone in `N`, `k`, `L`. -/
@[gcongr] theorem AltFactors3W.acTime_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {N N' k k' L L' : ℕ} (hN : N ≤ N') (hk : k ≤ k') (hL : L ≤ L') :
    AltFactors3W.acTime CM CQ N k L ≤ AltFactors3W.acTime CM CQ N' k' L' := by
  unfold AltFactors3W.acTime; gcongr

/-- `AltFactors3W.pickTime` is monotone in `t`, `Lp`. -/
@[gcongr] theorem AltFactors3W.pickTime_mono {t t' Lp Lp' : ℕ} (ht : t ≤ t') (hLp : Lp ≤ Lp') :
    AltFactors3W.pickTime t Lp ≤ AltFactors3W.pickTime t' Lp' := by
  unfold AltFactors3W.pickTime; gcongr

/-! ### `WordRAM/Groups/SocleFiltration.lean` -/

/-- `SocleFiltrationW.alloc` is monotone in `D`, `NH`. -/
@[gcongr] theorem SocleFiltrationW.alloc_mono {D D' NH NH' : ℕ} (hD : D ≤ D') (hNH : NH ≤ NH') :
    SocleFiltrationW.alloc D NH ≤ SocleFiltrationW.alloc D' NH' := by
  unfold SocleFiltrationW.alloc; gcongr

/-- `SocleCombW.time` is monotone in `D`, `N`. -/
@[gcongr] theorem SocleCombW.time_mono {D D' N N' : ℕ} (hD : D ≤ D') (hN : N ≤ N') :
    SocleCombW.time D N ≤ SocleCombW.time D' N' := by
  unfold SocleCombW.time; gcongr

/-- `SocleInSpanW.time` is monotone in `D`, `N`. -/
@[gcongr] theorem SocleInSpanW.time_mono {D D' N N' : ℕ} (hD : D ≤ D') (hN : N ≤ N') :
    SocleInSpanW.time D N ≤ SocleInSpanW.time D' N' := by
  unfold SocleInSpanW.time; gcongr

/-- `SocleSimpleW.memTime` is monotone in `D`. -/
@[gcongr] theorem SocleSimpleW.memTime_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleSimpleW.memTime D ≤ SocleSimpleW.memTime D' := by
  unfold SocleSimpleW.memTime; gcongr

/-- `SocleExtendW.time` is monotone in `D`, `N`. -/
@[gcongr] theorem SocleExtendW.time_mono {D D' N N' : ℕ} (hD : D ≤ D') (hN : N ≤ N') :
    SocleExtendW.time D N ≤ SocleExtendW.time D' N' := by
  unfold SocleExtendW.time; gcongr

/-- `SocleClosureW.extTime` is monotone in `D`. -/
@[gcongr] theorem SocleClosureW.extTime_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleClosureW.extTime D ≤ SocleClosureW.extTime D' := by
  unfold SocleClosureW.extTime; gcongr

/-- `SocleMatVecW.time` is monotone in `D`. -/
@[gcongr] theorem SocleMatVecW.time_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleMatVecW.time D ≤ SocleMatVecW.time D' := by
  unfold SocleMatVecW.time; gcongr

/-- `SocleClosureW.kTime` is monotone in `D`. -/
@[gcongr] theorem SocleClosureW.kTime_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleClosureW.kTime D ≤ SocleClosureW.kTime D' := by
  unfold SocleClosureW.kTime; gcongr

/-- `SocleClosureW.aTime` is monotone in `D`. -/
@[gcongr] theorem SocleClosureW.aTime_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleClosureW.aTime D ≤ SocleClosureW.aTime D' := by
  unfold SocleClosureW.aTime; gcongr

/-- `SocleClosureW.rTime` is monotone in `D`, `NG`. -/
@[gcongr] theorem SocleClosureW.rTime_mono {D D' NG NG' : ℕ} (hD : D ≤ D') (hNG : NG ≤ NG') :
    SocleClosureW.rTime D NG ≤ SocleClosureW.rTime D' NG' := by
  unfold SocleClosureW.rTime; gcongr

/-- `SocleClosureW.time` is monotone in `D`, `NA`, `NG`. -/
@[gcongr] theorem SocleClosureW.time_mono' {D D' NA NA' NG NG' : ℕ} (hD : D ≤ D') (hNA : NA ≤ NA')
    (hNG : NG ≤ NG') :
    SocleClosureW.time D NA NG ≤ SocleClosureW.time D' NA' NG' := by
  unfold SocleClosureW.time; gcongr

/-- `SocleSimpleW.closTime` is monotone in `D`, `NW`, `NG`. -/
@[gcongr] theorem SocleSimpleW.closTime_mono {D D' NW NW' NG NG' : ℕ} (hD : D ≤ D') (hNW : NW ≤ NW')
    (hNG : NG ≤ NG') :
    SocleSimpleW.closTime D NW NG ≤ SocleSimpleW.closTime D' NW' NG' := by
  unfold SocleSimpleW.closTime; gcongr

/-- `SocleSimpleW.uTime` is monotone in `D`. -/
@[gcongr] theorem SocleSimpleW.uTime_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleSimpleW.uTime D ≤ SocleSimpleW.uTime D' := by
  unfold SocleSimpleW.uTime; gcongr

/-- `SocleSimpleW.inner2Time` is monotone in `D`, `NW`, `NG`. -/
@[gcongr] theorem SocleSimpleW.inner2Time_mono {D D' NW NW' NG NG' : ℕ} (hD : D ≤ D')
    (hNW : NW ≤ NW') (hNG : NG ≤ NG') :
    SocleSimpleW.inner2Time D NW NG ≤ SocleSimpleW.inner2Time D' NW' NG' := by
  unfold SocleSimpleW.inner2Time; gcongr

/-- `SocleSimpleW.innerTime` is monotone in `D`, `NW`, `NG`. -/
@[gcongr] theorem SocleSimpleW.innerTime_mono {D D' NW NW' NG NG' : ℕ} (hD : D ≤ D')
    (hNW : NW ≤ NW') (hNG : NG ≤ NG') :
    SocleSimpleW.innerTime D NW NG ≤ SocleSimpleW.innerTime D' NW' NG' := by
  unfold SocleSimpleW.innerTime; gcongr

/-- `SocleSimpleW.tTime` is monotone in `D`, `NW`, `NG`. -/
@[gcongr] theorem SocleSimpleW.tTime_mono {D D' NW NW' NG NG' : ℕ} (hD : D ≤ D') (hNW : NW ≤ NW')
    (hNG : NG ≤ NG') :
    SocleSimpleW.tTime D NW NG ≤ SocleSimpleW.tTime D' NW' NG' := by
  unfold SocleSimpleW.tTime; gcongr

/-- `SocleSimpleW.time` is monotone in `D`, `NW`, `NG`. -/
@[gcongr] theorem SocleSimpleW.time_mono' {D D' NW NW' NG NG' : ℕ} (hD : D ≤ D') (hNW : NW ≤ NW')
    (hNG : NG ≤ NG') :
    SocleSimpleW.time D NW NG ≤ SocleSimpleW.time D' NW' NG' := by
  unfold SocleSimpleW.time; gcongr

/-- `SocleStepW.simpTime` is monotone in `D`, `NW`, `NG`. -/
@[gcongr] theorem SocleStepW.simpTime_mono {D D' NW NW' NG NG' : ℕ} (hD : D ≤ D') (hNW : NW ≤ NW')
    (hNG : NG ≤ NG') :
    SocleStepW.simpTime D NW NG ≤ SocleStepW.simpTime D' NW' NG' := by
  unfold SocleStepW.simpTime; gcongr

/-- `SocleStepW.extTime` is monotone in `D`. -/
@[gcongr] theorem SocleStepW.extTime_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleStepW.extTime D ≤ SocleStepW.extTime D' := by
  unfold SocleStepW.extTime; gcongr

/-- `SocleStepW.tTime` is monotone in `D`, `NW`, `NG`. -/
@[gcongr] theorem SocleStepW.tTime_mono {D D' NW NW' NG NG' : ℕ} (hD : D ≤ D') (hNW : NW ≤ NW')
    (hNG : NG ≤ NG') :
    SocleStepW.tTime D NW NG ≤ SocleStepW.tTime D' NW' NG' := by
  unfold SocleStepW.tTime; gcongr

/-- `SocleStepW.time` is monotone in `D`, `NW`, `NG`. -/
@[gcongr] theorem SocleStepW.time_mono' {D D' NW NW' NG NG' : ℕ} (hD : D ≤ D') (hNW : NW ≤ NW')
    (hNG : NG ≤ NG') :
    SocleStepW.time D NW NG ≤ SocleStepW.time D' NW' NG' := by
  unfold SocleStepW.time; gcongr

/-- `SocleChainW.stepTime` is monotone in `D`, `NG`. -/
@[gcongr] theorem SocleChainW.stepTime_mono {D D' NG NG' : ℕ} (hD : D ≤ D') (hNG : NG ≤ NG') :
    SocleChainW.stepTime D NG ≤ SocleChainW.stepTime D' NG' := by
  unfold SocleChainW.stepTime; gcongr

/-- `SocleChainW.time` is monotone in `D`, `NG`. -/
@[gcongr] theorem SocleChainW.time_mono {D D' NG NG' : ℕ} (hD : D ≤ D') (hNG : NG ≤ NG') :
    SocleChainW.time D NG ≤ SocleChainW.time D' NG' := by
  unfold SocleChainW.time; gcongr

/-- `SocleBasisInvW.tTime` is monotone in `D`. -/
@[gcongr] theorem SocleBasisInvW.tTime_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleBasisInvW.tTime D ≤ SocleBasisInvW.tTime D' := by
  unfold SocleBasisInvW.tTime; gcongr

/-- `SocleBasisInvW.time` is monotone in `D`. -/
@[gcongr] theorem SocleBasisInvW.time_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleBasisInvW.time D ≤ SocleBasisInvW.time D' := by
  unfold SocleBasisInvW.time; gcongr

/-- `SocleGradedW.mvTime` is monotone in `D`. -/
@[gcongr] theorem SocleGradedW.mvTime_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleGradedW.mvTime D ≤ SocleGradedW.mvTime D' := by
  unfold SocleGradedW.mvTime; gcongr

/-- `SocleGradedW.time` is monotone in `D`. -/
@[gcongr] theorem SocleGradedW.time_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleGradedW.time D ≤ SocleGradedW.time D' := by
  unfold SocleGradedW.time; gcongr

/-- `SocleGradedListW.time` is monotone in `D`, `NH`. -/
@[gcongr] theorem SocleGradedListW.time_mono {D D' NH NH' : ℕ} (hD : D ≤ D') (hNH : NH ≤ NH') :
    SocleGradedListW.time D NH ≤ SocleGradedListW.time D' NH' := by
  unfold SocleGradedListW.time; gcongr

/-- `SocleFiltrationW.time` is monotone in `D`, `NG`, `NH`. -/
@[gcongr] theorem SocleFiltrationW.time_mono {D D' NG NG' NH NH' : ℕ} (hD : D ≤ D') (hNG : NG ≤ NG')
    (hNH : NH ≤ NH') :
    SocleFiltrationW.time D NG NH ≤ SocleFiltrationW.time D' NG' NH' := by
  unfold SocleFiltrationW.time; gcongr

/-- `SocleBasisInvW.alloc` is monotone in `D`. -/
@[gcongr] theorem SocleBasisInvW.alloc_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleBasisInvW.alloc D ≤ SocleBasisInvW.alloc D' := by
  unfold SocleBasisInvW.alloc; gcongr

/-- `SocleChainW.alloc` is monotone in `D`. -/
@[gcongr] theorem SocleChainW.alloc_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleChainW.alloc D ≤ SocleChainW.alloc D' := by
  unfold SocleChainW.alloc; gcongr

/-- `SocleClosureW.alloc` is monotone in `D`. -/
@[gcongr] theorem SocleClosureW.alloc_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleClosureW.alloc D ≤ SocleClosureW.alloc D' := by
  unfold SocleClosureW.alloc; gcongr

/-- `SocleGradedListW.alloc` is monotone in `D`, `NH`. -/
@[gcongr] theorem SocleGradedListW.alloc_mono {D D' NH NH' : ℕ} (hD : D ≤ D') (hNH : NH ≤ NH') :
    SocleGradedListW.alloc D NH ≤ SocleGradedListW.alloc D' NH' := by
  unfold SocleGradedListW.alloc; gcongr

/-- `SocleGradedW.alloc` is monotone in `D`. -/
@[gcongr] theorem SocleGradedW.alloc_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleGradedW.alloc D ≤ SocleGradedW.alloc D' := by
  unfold SocleGradedW.alloc; gcongr

/-- `SocleSimpleW.alloc` is monotone in `D`. -/
@[gcongr] theorem SocleSimpleW.alloc_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleSimpleW.alloc D ≤ SocleSimpleW.alloc D' := by
  unfold SocleSimpleW.alloc; gcongr

/-- `SocleStepW.alloc` is monotone in `D`. -/
@[gcongr] theorem SocleStepW.alloc_mono {D D' : ℕ} (hD : D ≤ D') :
    SocleStepW.alloc D ≤ SocleStepW.alloc D' := by
  unfold SocleStepW.alloc; gcongr

/-! ### `WordRAM/Groups/CanonTransporter.lean` -/

/-- `SameOrbitW.alloc` is monotone in `d`, `b`, `s`, `k`. -/
@[gcongr] theorem SameOrbitW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' k k' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s') (hk : k ≤ k') :
    SameOrbitW.alloc C d b s k ≤ SameOrbitW.alloc C d' b' s' k' := by
  unfold SameOrbitW.alloc; gcongr

/-- `ClassRepW.alloc` is monotone in `d`, `b`, `s`, `k`, `N`. -/
@[gcongr] theorem ClassRepW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' k k' N N' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s') (hk : k ≤ k')
    (hN : N ≤ N') :
    ClassRepW.alloc C d b s k N ≤ ClassRepW.alloc C d' b' s' k' N' := by
  unfold ClassRepW.alloc; gcongr

/-- `ClassRepW.bodyTime` is monotone in `d`, `b`, `s`, `k`. -/
@[gcongr] theorem ClassRepW.bodyTime_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' k k' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s') (hk : k ≤ k') :
    ClassRepW.bodyTime C d b s k ≤ ClassRepW.bodyTime C d' b' s' k' := by
  unfold ClassRepW.bodyTime; gcongr

/-- `ClassRepW.time` is monotone in `d`, `b`, `s`, `k`, `N`. -/
@[gcongr] theorem ClassRepW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' k k' N N' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s') (hk : k ≤ k')
    (hN : N ≤ N') :
    ClassRepW.time C d b s k N ≤ ClassRepW.time C d' b' s' k' N' := by
  unfold ClassRepW.time; gcongr

/-- `EncodeW.frontAlloc` is monotone in `d`, `b`, `s`, `K`, `nR`, `nX`. -/
@[gcongr] theorem EncodeW.frontAlloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' K K' nR nR' nX nX' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s') (hK : K ≤ K')
    (hnR : nR ≤ nR') (hnX : nX ≤ nX') :
    EncodeW.frontAlloc C d b s K nR nX ≤ EncodeW.frontAlloc C d' b' s' K' nR' nX' := by
  unfold EncodeW.frontAlloc; gcongr

/-- `ToPermJW.alloc` is monotone in `s`, `d`, `m`. -/
@[gcongr] theorem ToPermJW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {s s' d d' m m' : ℕ} (hs : s ≤ s') (hd : d ≤ d') (hm : m ≤ m') :
    ToPermJW.alloc C s d m ≤ ToPermJW.alloc C s' d' m' := by
  unfold ToPermJW.alloc; gcongr

/-- `LabelCosetW.someAlloc` is monotone in `s₀`, `d`, `m`, `s`. -/
@[gcongr] theorem LabelCosetW.someAlloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {s₀ s₀' d d' m m' s s' : ℕ} (hs₀ : s₀ ≤ s₀') (hd : d ≤ d') (hm : m ≤ m') (hs : s ≤ s') :
    LabelCosetW.someAlloc C s₀ d m s ≤ LabelCosetW.someAlloc C s₀' d' m' s' := by
  unfold LabelCosetW.someAlloc; gcongr

/-- `LabelCosetW.gensBound` is monotone in `s`, `d`. -/
@[gcongr] theorem LabelCosetW.gensBound_mono {s s' d d' : ℕ} (hs : s ≤ s') (hd : d ≤ d') :
    LabelCosetW.gensBound s d ≤ LabelCosetW.gensBound s' d' := by
  unfold LabelCosetW.gensBound; gcongr

/-- `LabelCosetW.alloc` is monotone in `d`, `b`, `s`, `k`, `m`. -/
@[gcongr] theorem LabelCosetW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' k k' m m' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s') (hk : k ≤ k')
    (hm : m ≤ m') :
    LabelCosetW.alloc C d b s k m ≤ LabelCosetW.alloc C d' b' s' k' m' := by
  unfold LabelCosetW.alloc; gcongr

/-- `EncodeW.midAlloc` is monotone in `d`, `b`, `s`, `K`, `m`, `nR`, `nX`. -/
@[gcongr] theorem EncodeW.midAlloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' K K' m m' nR nR' nX nX' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s')
    (hK : K ≤ K') (hm : m ≤ m') (hnR : nR ≤ nR') (hnX : nX ≤ nX') :
    EncodeW.midAlloc C d b s K m nR nX ≤ EncodeW.midAlloc C d' b' s' K' m' nR' nX' := by
  unfold EncodeW.midAlloc; gcongr

/-- `EncodeW.backAlloc` is monotone in `m`, `nR`, `nX`. -/
@[gcongr] theorem EncodeW.backAlloc_mono {m m' nR nR' nX nX' : ℕ} (hm : m ≤ m') (hnR : nR ≤ nR')
    (hnX : nX ≤ nX') :
    EncodeW.backAlloc m nR nX ≤ EncodeW.backAlloc m' nR' nX' := by
  unfold EncodeW.backAlloc; gcongr

/-- `EncodeW.alloc` is monotone in `d`, `b`, `s`, `K`, `m`, `nR`, `nX`. -/
@[gcongr] theorem EncodeW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' K K' m m' nR nR' nX nX' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s')
    (hK : K ≤ K') (hm : m ≤ m') (hnR : nR ≤ nR') (hnX : nX ≤ nX') :
    EncodeW.alloc C d b s K m nR nX ≤ EncodeW.alloc C d' b' s' K' m' nR' nX' := by
  unfold EncodeW.alloc; gcongr

/-- `ToPermJW.time` is monotone in `s`, `d`, `L`, `m`. -/
@[gcongr] theorem ToPermJW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {s s' d d' L L' m m' : ℕ} (hs : s ≤ s') (hd : d ≤ d') (hL : L ≤ L') (hm : m ≤ m') :
    ToPermJW.time C s d L m ≤ ToPermJW.time C s' d' L' m' := by
  unfold ToPermJW.time; gcongr

/-- `LabelCosetW.someTime` is monotone in `s₀`, `d`, `L`, `m`, `s`. -/
@[gcongr] theorem LabelCosetW.someTime_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {s₀ s₀' d d' L L' m m' s s' : ℕ} (hs₀ : s₀ ≤ s₀') (hd : d ≤ d') (hL : L ≤ L') (hm : m ≤ m')
    (hs : s ≤ s') :
    LabelCosetW.someTime C s₀ d L m s ≤ LabelCosetW.someTime C s₀' d' L' m' s' := by
  unfold LabelCosetW.someTime; gcongr

/-- `LabelCosetW.time` is monotone in `d`, `b`, `s`, `k`, `m`. -/
@[gcongr] theorem LabelCosetW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' k k' m m' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s') (hk : k ≤ k')
    (hm : m ≤ m') :
    LabelCosetW.time C d b s k m ≤ LabelCosetW.time C d' b' s' k' m' := by
  unfold LabelCosetW.time; gcongr

/-- `EncodeW.atomBodyTime` is monotone in `d`, `b`, `s`, `K`, `m`. -/
@[gcongr] theorem EncodeW.atomBodyTime_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' K K' m m' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s') (hK : K ≤ K')
    (hm : m ≤ m') :
    EncodeW.atomBodyTime C d b s K m ≤ EncodeW.atomBodyTime C d' b' s' K' m' := by
  unfold EncodeW.atomBodyTime; gcongr

/-- `EncodeW.cellBodyTime` is monotone in `N`. -/
@[gcongr] theorem EncodeW.cellBodyTime_mono {N N' : ℕ} (hN : N ≤ N') :
    EncodeW.cellBodyTime N ≤ EncodeW.cellBodyTime N' := by
  unfold EncodeW.cellBodyTime; gcongr

/-- `EncodeW.backTime` is monotone in `m`, `nR`, `nX`. -/
@[gcongr] theorem EncodeW.backTime_mono {m m' nR nR' nX nX' : ℕ} (hm : m ≤ m') (hnR : nR ≤ nR')
    (hnX : nX ≤ nX') :
    EncodeW.backTime m nR nX ≤ EncodeW.backTime m' nR' nX' := by
  unfold EncodeW.backTime; gcongr

/-- `EncodeW.dedupBodyTime` is monotone in `N`. -/
@[gcongr] theorem EncodeW.dedupBodyTime_mono {N N' : ℕ} (hN : N ≤ N') :
    EncodeW.dedupBodyTime N ≤ EncodeW.dedupBodyTime N' := by
  unfold EncodeW.dedupBodyTime; gcongr

/-- `EncodeW.idxBodyTime` is monotone in `d`, `b`, `s`, `K`, `N`. -/
@[gcongr] theorem EncodeW.idxBodyTime_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' K K' N N' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s') (hK : K ≤ K')
    (hN : N ≤ N') :
    EncodeW.idxBodyTime C d b s K N ≤ EncodeW.idxBodyTime C d' b' s' K' N' := by
  unfold EncodeW.idxBodyTime; gcongr

/-- `EncodeW.frontTime` is monotone in `d`, `b`, `s`, `K`, `nR`, `nX`. -/
@[gcongr] theorem EncodeW.frontTime_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' K K' nR nR' nX nX' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s') (hK : K ≤ K')
    (hnR : nR ≤ nR') (hnX : nX ≤ nX') :
    EncodeW.frontTime C d b s K nR nX ≤ EncodeW.frontTime C d' b' s' K' nR' nX' := by
  unfold EncodeW.frontTime; gcongr

/-- `EncodeW.midTime` is monotone in `d`, `b`, `s`, `K`, `m`, `nR`, `nX`. -/
@[gcongr] theorem EncodeW.midTime_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' K K' m m' nR nR' nX nX' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s')
    (hK : K ≤ K') (hm : m ≤ m') (hnR : nR ≤ nR') (hnX : nX ≤ nX') :
    EncodeW.midTime C d b s K m nR nX ≤ EncodeW.midTime C d' b' s' K' m' nR' nX' := by
  unfold EncodeW.midTime; gcongr

/-- `EncodeW.time` is monotone in `d`, `b`, `s`, `K`, `m`, `nR`, `nX`. -/
@[gcongr] theorem EncodeW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' K K' m m' nR nR' nX nX' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s')
    (hK : K ≤ K') (hm : m ≤ m') (hnR : nR ≤ nR') (hnX : nX ≤ nX') :
    EncodeW.time C d b s K m nR nX ≤ EncodeW.time C d' b' s' K' m' nR' nX' := by
  unfold EncodeW.time; gcongr

/-- `ToMatJW.alloc` is monotone in `s`, `m`, `d`, `L`. -/
@[gcongr] theorem ToMatJW.alloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {s s' m m' d d' L L' : ℕ} (hs : s ≤ s') (hm : m ≤ m') (hd : d ≤ d') (hL : L ≤ L') :
    ToMatJW.alloc C s m d L ≤ ToMatJW.alloc C s' m' d' L' := by
  unfold ToMatJW.alloc; gcongr

/-- `ToMatJW.time` is monotone in `s`, `m`, `d`, `L`. -/
@[gcongr] theorem ToMatJW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {s s' m m' d d' L L' : ℕ} (hs : s ≤ s') (hm : m ≤ m') (hd : d ≤ d') (hL : L ≤ L') :
    ToMatJW.time C s m d L ≤ ToMatJW.time C s' m' d' L' := by
  unfold ToMatJW.time; gcongr

/-- `LabelCosetW.gensBodyTime` is monotone in `s₀`, `d`, `L`, `m`. -/
@[gcongr] theorem LabelCosetW.gensBodyTime_mono {O : Algorithm.MembershipOracle}
    {C : MembershipCode O} {s₀ s₀' d d' L L' m m' : ℕ} (hs₀ : s₀ ≤ s₀') (hd : d ≤ d') (hL : L ≤ L')
    (hm : m ≤ m') :
    LabelCosetW.gensBodyTime C s₀ d L m ≤ LabelCosetW.gensBodyTime C s₀' d' L' m' := by
  unfold LabelCosetW.gensBodyTime; gcongr

/-- `SameOrbitW.time` is monotone in `d`, `b`, `s`, `k`. -/
@[gcongr] theorem SameOrbitW.time_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' k k' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s') (hk : k ≤ k') :
    SameOrbitW.time C d b s k ≤ SameOrbitW.time C d' b' s' k' := by
  unfold SameOrbitW.time; gcongr

/-! ### `WordRAM/Groups/CanonTransporter2.lean` -/

/-- `ConjGensW.alloc` is monotone in `N`, `n`. -/
@[gcongr] theorem ConjGensW.alloc_mono {N N' n n' : ℕ} (hN : N ≤ N') (hn : n ≤ n') :
    ConjGensW.alloc N n ≤ ConjGensW.alloc N' n' := by
  unfold ConjGensW.alloc; gcongr

/-- `ConjGensW.time` is monotone in `N`, `n`. -/
@[gcongr] theorem ConjGensW.time_mono {N N' n n' : ℕ} (hN : N ≤ N') (hn : n ≤ n') :
    ConjGensW.time N n ≤ ConjGensW.time N' n' := by
  unfold ConjGensW.time; gcongr

/-- `SymGensW.alloc` is monotone in `m`. -/
@[gcongr] theorem SymGensW.alloc_mono {m m' : ℕ} (hm : m ≤ m') :
    SymGensW.alloc m ≤ SymGensW.alloc m' := by
  unfold SymGensW.alloc; gcongr

/-- `JTransW.encsAlloc` is monotone in `d`, `b`, `s`, `K`, `m`, `nx`, `ny`. -/
@[gcongr] theorem JTransW.encsAlloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' K K' m m' nx nx' ny ny' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s')
    (hK : K ≤ K') (hm : m ≤ m') (hnx : nx ≤ nx') (hny : ny ≤ ny') :
    JTransW.encsAlloc C d b s K m nx ny ≤ JTransW.encsAlloc C d' b' s' K' m' nx' ny' := by
  unfold JTransW.encsAlloc; gcongr

/-- `JTransW.encBound` is monotone in `d`, `s`, `np`, `nR`. -/
@[gcongr] theorem JTransW.encBound_mono {d d' s s' np np' nR nR' : ℕ} (hd : d ≤ d') (hs : s ≤ s')
    (hnp : np ≤ np') (hnR : nR ≤ nR') :
    JTransW.encBound d s np nR ≤ JTransW.encBound d' s' np' nR' := by
  unfold JTransW.encBound; gcongr

/-- `JTransW.clBound` is monotone in `d`, `m`, `s`, `np`, `nR`. -/
@[gcongr] theorem JTransW.clBound_mono {OC : Algorithm.CanonLabelingOracle}
    {CL : CanonLabelingCode OC} {d d' m m' s s' np np' nR nR' : ℕ} (hd : d ≤ d') (hm : m ≤ m')
    (hs : s ≤ s') (hnp : np ≤ np') (hnR : nR ≤ nR') :
    JTransW.clBound CL d m s np nR ≤ JTransW.clBound CL d' m' s' np' nR' := by
  unfold JTransW.clBound; gcongr

/-- `RelabelEncW.cosetAlloc` is monotone in `N`, `s`. -/
@[gcongr] theorem RelabelEncW.cosetAlloc_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    RelabelEncW.cosetAlloc N s ≤ RelabelEncW.cosetAlloc N' s' := by
  unfold RelabelEncW.cosetAlloc; gcongr

/-- `RelabelEncW.cellAlloc` is monotone in `N`, `s`, `na`. -/
@[gcongr] theorem RelabelEncW.cellAlloc_mono {N N' s s' na na' : ℕ} (hN : N ≤ N') (hs : s ≤ s')
    (hna : na ≤ na') :
    RelabelEncW.cellAlloc N s na ≤ RelabelEncW.cellAlloc N' s' na' := by
  unfold RelabelEncW.cellAlloc; gcongr

/-- `RelabelEncW.alloc` is monotone in `N`, `s`, `nc`, `nA`. -/
@[gcongr] theorem RelabelEncW.alloc_mono {N N' s s' nc nc' nA nA' : ℕ} (hN : N ≤ N') (hs : s ≤ s')
    (hnc : nc ≤ nc') (hnA : nA ≤ nA') :
    RelabelEncW.alloc N s nc nA ≤ RelabelEncW.alloc N' s' nc' nA' := by
  unfold RelabelEncW.alloc; gcongr

/-- `JTransW.gensB` is monotone in `d`, `s`, `np`. -/
@[gcongr] theorem JTransW.gensB_mono {d d' s s' np np' : ℕ} (hd : d ≤ d') (hs : s ≤ s')
    (hnp : np ≤ np') :
    JTransW.gensB d s np ≤ JTransW.gensB d' s' np' := by
  unfold JTransW.gensB; gcongr

/-- `JTransW.canonAlloc` is monotone in `d`, `m`, `s`, `np`, `nR`. -/
@[gcongr] theorem JTransW.canonAlloc_mono {O : Algorithm.MembershipOracle}
    {OC : Algorithm.CanonLabelingOracle} {C : MembershipCode O} {CL : CanonLabelingCode OC}
    {d d' m m' s s' np np' nR nR' : ℕ} (hd : d ≤ d') (hm : m ≤ m') (hs : s ≤ s') (hnp : np ≤ np')
    (hnR : nR ≤ nR') :
    JTransW.canonAlloc C CL d m s np nR ≤ JTransW.canonAlloc C CL d' m' s' np' nR' := by
  unfold JTransW.canonAlloc; gcongr

/-- `JTransW.backAlloc` is monotone in `m`, `d`, `np`, `L`, `HB`. -/
@[gcongr] theorem JTransW.backAlloc_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {m m' d d' np np' L L' HB HB' : ℕ} (hm : m ≤ m') (hd : d ≤ d') (hnp : np ≤ np') (hL : L ≤ L')
    (hHB : HB ≤ HB') :
    JTransW.backAlloc C m d np L HB ≤ JTransW.backAlloc C m' d' np' L' HB' := by
  unfold JTransW.backAlloc; gcongr

/-- `JTransW.alloc` is monotone in `d`, `b`, `K`, `m`, `s`, `np`, `nx`, `ny`. -/
@[gcongr] theorem JTransW.alloc_mono {O : Algorithm.MembershipOracle}
    {OC : Algorithm.CanonLabelingOracle} {C : MembershipCode O} {CL : CanonLabelingCode OC}
    {d d' b b' K K' m m' s s' np np' nx nx' ny ny' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hK : K ≤ K')
    (hm : m ≤ m') (hs : s ≤ s') (hnp : np ≤ np') (hnx : nx ≤ nx') (hny : ny ≤ ny') :
    JTransW.alloc C CL d b K m s np nx ny ≤ JTransW.alloc C CL d' b' K' m' s' np' nx' ny' := by
  unfold JTransW.alloc; gcongr

/-- `JTransW.backTime` is monotone in `m`, `d`, `np`, `L`, `HB`. -/
@[gcongr] theorem JTransW.backTime_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {m m' d d' np np' L L' HB HB' : ℕ} (hm : m ≤ m') (hd : d ≤ d') (hnp : np ≤ np') (hL : L ≤ L')
    (hHB : HB ≤ HB') :
    JTransW.backTime C m d np L HB ≤ JTransW.backTime C m' d' np' L' HB' := by
  unfold JTransW.backTime; gcongr

/-- `RelabelEncW.cosetTime` is monotone in `N`, `s`. -/
@[gcongr] theorem RelabelEncW.cosetTime_mono {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    RelabelEncW.cosetTime N s ≤ RelabelEncW.cosetTime N' s' := by
  unfold RelabelEncW.cosetTime; gcongr

/-- `RelabelEncW.cellTime` is monotone in `N`, `s`, `na`. -/
@[gcongr] theorem RelabelEncW.cellTime_mono {N N' s s' na na' : ℕ} (hN : N ≤ N') (hs : s ≤ s')
    (hna : na ≤ na') :
    RelabelEncW.cellTime N s na ≤ RelabelEncW.cellTime N' s' na' := by
  unfold RelabelEncW.cellTime; gcongr

/-- `RelabelEncW.time` is monotone in `N`, `s`, `nc`, `nA`. -/
@[gcongr] theorem RelabelEncW.time_mono {N N' s s' nc nc' nA nA' : ℕ} (hN : N ≤ N') (hs : s ≤ s')
    (hnc : nc ≤ nc') (hnA : nA ≤ nA') :
    RelabelEncW.time N s nc nA ≤ RelabelEncW.time N' s' nc' nA' := by
  unfold RelabelEncW.time; gcongr

/-- `ObjEqW.cosetEqTime` is monotone in `N`, `s`. -/
@[gcongr] theorem ObjEqW.cosetEqTime_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' s s' : ℕ} (hN : N ≤ N') (hs : s ≤ s') :
    ObjEqW.cosetEqTime C N s ≤ ObjEqW.cosetEqTime C N' s' := by
  unfold ObjEqW.cosetEqTime; gcongr

/-- `ObjEqW.subsetTime` is monotone in `N`, `s`, `na`. -/
@[gcongr] theorem ObjEqW.subsetTime_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' s s' na na' : ℕ} (hN : N ≤ N') (hs : s ≤ s') (hna : na ≤ na') :
    ObjEqW.subsetTime C N s na ≤ ObjEqW.subsetTime C N' s' na' := by
  unfold ObjEqW.subsetTime; gcongr

/-- `ObjEqW.objEqTime` is monotone in `N`, `s`, `nc`, `na`. -/
@[gcongr] theorem ObjEqW.objEqTime_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' s s' nc nc' na na' : ℕ} (hN : N ≤ N') (hs : s ≤ s') (hnc : nc ≤ nc') (hna : na ≤ na') :
    ObjEqW.objEqTime C N s nc na ≤ ObjEqW.objEqTime C N' s' nc' na' := by
  unfold ObjEqW.objEqTime; gcongr

/-- `JTransW.canonTime` is monotone in `d`, `m`, `s`, `np`, `nR`. -/
@[gcongr] theorem JTransW.canonTime_mono {O : Algorithm.MembershipOracle}
    {OC : Algorithm.CanonLabelingOracle} {C : MembershipCode O} {CL : CanonLabelingCode OC}
    {d d' m m' s s' np np' nR nR' : ℕ} (hd : d ≤ d') (hm : m ≤ m') (hs : s ≤ s') (hnp : np ≤ np')
    (hnR : nR ≤ nR') :
    JTransW.canonTime C CL d m s np nR ≤ JTransW.canonTime C CL d' m' s' np' nR' := by
  unfold JTransW.canonTime; gcongr

/-- `SymGensW.time` is monotone in `m`. -/
@[gcongr] theorem SymGensW.time_mono {m m' : ℕ} (hm : m ≤ m') :
    SymGensW.time m ≤ SymGensW.time m' := by
  unfold SymGensW.time; gcongr

/-- `JTransW.encsTime` is monotone in `d`, `b`, `s`, `K`, `m`, `nx`, `ny`. -/
@[gcongr] theorem JTransW.encsTime_mono {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {d d' b b' s s' K K' m m' nx nx' ny ny' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hs : s ≤ s')
    (hK : K ≤ K') (hm : m ≤ m') (hnx : nx ≤ nx') (hny : ny ≤ ny') :
    JTransW.encsTime C d b s K m nx ny ≤ JTransW.encsTime C d' b' s' K' m' nx' ny' := by
  unfold JTransW.encsTime; gcongr

/-- `JTransW.prepTime` is monotone in `nx`, `ny`. -/
@[gcongr] theorem JTransW.prepTime_mono {nx nx' ny ny' : ℕ} (hnx : nx ≤ nx') (hny : ny ≤ ny') :
    JTransW.prepTime nx ny ≤ JTransW.prepTime nx' ny' := by
  unfold JTransW.prepTime; gcongr

/-- `JTransW.time` is monotone in `d`, `b`, `K`, `m`, `s`, `np`, `nx`, `ny`. -/
@[gcongr] theorem JTransW.time_mono {O : Algorithm.MembershipOracle}
    {OC : Algorithm.CanonLabelingOracle} {C : MembershipCode O} {CL : CanonLabelingCode OC}
    {d d' b b' K K' m m' s s' np np' nx nx' ny ny' : ℕ} (hd : d ≤ d') (hb : b ≤ b') (hK : K ≤ K')
    (hm : m ≤ m') (hs : s ≤ s') (hnp : np ≤ np') (hnx : nx ≤ nx') (hny : ny ≤ ny') :
    JTransW.time C CL d b K m s np nx ny ≤ JTransW.time C CL d' b' K' m' s' np' nx' ny' := by
  unfold JTransW.time; gcongr

/-- `ObjEqW.allMemTime` is monotone in `N`, `a`, `b`. -/
@[gcongr] theorem ObjEqW.allMemTime_mono' {O : Algorithm.MembershipOracle} {C : MembershipCode O}
    {N N' a a' b b' : ℕ} (hN : N ≤ N') (ha : a ≤ a') (hb : b ≤ b') :
    ObjEqW.allMemTime C N a b ≤ ObjEqW.allMemTime C N' a' b' := by
  unfold ObjEqW.allMemTime; gcongr

end SingleExponentialLIP.WordRAM
