import SingleExponentialLIP.WordRAM.CostMono4.Halving
import SingleExponentialLIP.WordRAM.Linear.Lemma16W
import SingleExponentialLIP.WordRAM.Linear.Lemma16WF
import SingleExponentialLIP.WordRAM.Linear.Lemma16WLoop
import SingleExponentialLIP.WordRAM.Linear.Lemma16WStepF
import SingleExponentialLIP.WordRAM.Linear.Lemma16WChain
import SingleExponentialLIP.WordRAM.Linear.Lemma16WGuard
import SingleExponentialLIP.WordRAM.Linear.Lemma16WGuard2
import SingleExponentialLIP.WordRAM.Linear.Lemma16WSym
import SingleExponentialLIP.WordRAM.Linear.Lemma16WCode
import SingleExponentialLIP.WordRAM.Linear.Lemma16WTerm
import SingleExponentialLIP.WordRAM.Linear.Lemma16WTerm2
import SingleExponentialLIP.WordRAM.Linear.Lemma16WSummand
import SingleExponentialLIP.WordRAM.Linear.Lemma16WSummand2
import SingleExponentialLIP.WordRAM.Linear.Lemma16WSummand3
import SingleExponentialLIP.WordRAM.Linear.Lemma16WTail
import SingleExponentialLIP.WordRAM.Linear.Lemma16WFinal

/-!
# Monotonicity of the word-RAM cost functions, XI: Lemma 16

Continuation of `WordRAM/CostMono3.lean` (see `WordRAM/CostMono4.lean` for the overview):
`@[gcongr]` lemmas `F_mono` for the cost functions of Lemma 16 on the word RAM (`Linear/Lemma16W*`,
relative to the contract `StepCode` of the halving step): the guard (`Lemma16W.PosDefW`, `TransW`,
`GuardW`), the symmetric actions (`SymW`, `SymListW`, `RhoDataW`), the terminal step (`RmListW`,
`FinsetLowW`, `TakeVecsW`, `TermW`, and the bit bound `termBeta`), the summands (`FlagsW`, `PickW`,
`DimsW`, `SummandW`, the sums `bSum1`, `neSum`, `bpSum`, and the bit bound `outBits`), the tail of
the balanced split (`BalTailW`), the chain extension (`ChainExtW`) and the loop (`LoopW`), monotone
in all their explicit natural-number arguments that do not occur in later types, in an order where
the lemmas of the functions that a cost calls come first. It imports `CostMono4/Halving.lean` (the
summands use `HalvingToolsW.SumEqsBasisW`).

## Arguments kept fixed, and functions without a lemma

* **The word size** of the loop and of the whole routine enters only through the abstract
  instruction bounds of the codes (`StepCode.time`, `TermCode.time`): it is fixed in
  `Lemma16W.LoopW.stepCost`, `loopTime`, and `LoopW.termCost`, `Lemma16CodeW.mainTime`,
  `Lemma16CodeW.time` (only argument `w`) get no lemma. `Lemma16W.TermW.time` does not depend on its
  word-size argument; its lemma varies it.
* **The fuel of the loop.** `Lemma16W.LoopW.loopTime SC TC w Q S L n D tr` is monotone in the digit
  bound `L` (by induction on the fuel `n`), with `n` fixed: at fuel `0` the loop is charged the
  terminal cost `termCost`, at fuel `n + 1` possibly a balanced step `stepCost` instead, and the two
  are not comparable (they are abstract bounds of different codes). No counterexample is proved: it
  would need instances of the contracts `StepCode` and `TermCode` with such costs.
* `Lemma16W.LoopW.LPot` (`Linear/Lemma16WLoop`) is the potential of the loop and `Lemma16W.halfLo`
  (`Linear/Lemma16WSym`) an index (the first symbol of a half), not cost bounds. `Linear/Lemma16W`,
  `Lemma16WF`, `Lemma16WStepF` and `Lemma16WFinal` define no cost function with an explicit
  natural-number argument.
-/

namespace SingleExponentialLIP.WordRAM

/-! ### `WordRAM/Linear/Lemma16WLoop.lean` -/

/-- `Lemma16W.LoopW.stepCost` is monotone in `L`. The word size `w` is fixed: it enters only through
abstract instruction bounds of the codes. -/
@[gcongr] theorem Lemma16W.LoopW.stepCost_mono {M : Algorithm.MembershipOracle}
    {FO : Algorithm.FactorOracle} {P16 : Algorithm.QuotientSolvableRadicalOracle}
    {O15 : Algorithm.QuotientSocleOracle} {O11 : Algorithm.QuotientChiefSeriesOracle}
    {O6 : Algorithm.QuotientCentralizerOracle} {OL : Algorithm.SimpleQuotientRepOracle}
    {SC : Lemma16W.StepCode M FO P16 O15 O11 O6 OL} {w d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {S : List (GL (Fin d) ℤ)} {D : Lemma16W.HData d} {tr tr' : List (GL (Fin d) ℤ)} {L L₂ : ℕ}
    (hL : L ≤ L₂) :
    Lemma16W.LoopW.stepCost SC w Q S D tr tr' L ≤ Lemma16W.LoopW.stepCost SC w Q S D tr tr' L₂ := by
  unfold Lemma16W.LoopW.stepCost; gcongr

/-- `Lemma16W.LoopW.loopTime` is monotone in `L`. The word size `w` is fixed (it enters only through
the abstract instruction bounds of `SC`, `TC`), and so is the fuel `n` (at fuel `0` the terminal
cost is charged, at a larger fuel possibly a balanced step instead, and the two are not comparable).
By induction on the fuel. -/
@[gcongr] theorem Lemma16W.LoopW.loopTime_mono {M : Algorithm.MembershipOracle}
    {FO : Algorithm.FactorOracle} {P16 : Algorithm.QuotientSolvableRadicalOracle}
    {O15 : Algorithm.QuotientSocleOracle} {O11 : Algorithm.QuotientChiefSeriesOracle}
    {O6 : Algorithm.QuotientCentralizerOracle} {OL : Algorithm.SimpleQuotientRepOracle}
    {SC : Lemma16W.StepCode M FO P16 O15 O11 O6 OL} {TC : Lemma16W.TermCode M} {w d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)} {n : ℕ} {D : Lemma16W.HData d}
    {tr : List (GL (Fin d) ℤ)} {L L' : ℕ} (hL : L ≤ L') :
    Lemma16W.LoopW.loopTime SC TC w Q S L n D tr ≤
      Lemma16W.LoopW.loopTime SC TC w Q S L' n D tr := by
  induction n generalizing D tr with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Lemma16W.LoopW.loopTime, Lemma16W.LoopW.loopTime]
    split_ifs
    · exact le_rfl
    · split
      · exact Lemma16W.LoopW.stepCost_mono hL
      · exact add_le_add (Lemma16W.LoopW.stepCost_mono hL) ih

/-! ### `WordRAM/Linear/Lemma16WChain.lean` -/

/-- `Lemma16W.ChainExtW.time` is monotone in `n`. -/
@[gcongr] theorem Lemma16W.ChainExtW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    Lemma16W.ChainExtW.time n ≤ Lemma16W.ChainExtW.time n' := by
  unfold Lemma16W.ChainExtW.time; gcongr

/-! ### `WordRAM/Linear/Lemma16WGuard.lean` -/

/-- `Lemma16W.TransW.alloc` is monotone in `k`. -/
@[gcongr] theorem Lemma16W.TransW.alloc_mono {k k' : ℕ} (hk : k ≤ k') :
    Lemma16W.TransW.alloc k ≤ Lemma16W.TransW.alloc k' := by
  unfold Lemma16W.TransW.alloc; gcongr

/-- `Lemma16W.PosDefW.stageAlloc` is monotone in `r`, `b`. -/
@[gcongr] theorem Lemma16W.PosDefW.stageAlloc_mono {r r' b b' : ℕ} (hr : r ≤ r') (hb : b ≤ b') :
    Lemma16W.PosDefW.stageAlloc r b ≤ Lemma16W.PosDefW.stageAlloc r' b' := by
  unfold Lemma16W.PosDefW.stageAlloc; gcongr

/-- `Lemma16W.PosDefW.pdBits` is monotone in `r`, `H`. -/
@[gcongr] theorem Lemma16W.PosDefW.pdBits_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    Lemma16W.PosDefW.pdBits r H ≤ Lemma16W.PosDefW.pdBits r' H' := by
  unfold Lemma16W.PosDefW.pdBits; gcongr

/-- `Lemma16W.PosDefW.alloc` is monotone in `r`, `H`. -/
@[gcongr] theorem Lemma16W.PosDefW.alloc_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    Lemma16W.PosDefW.alloc r H ≤ Lemma16W.PosDefW.alloc r' H' := by
  unfold Lemma16W.PosDefW.alloc; gcongr

/-- `Lemma16W.TransW.time` is monotone in `k`. -/
@[gcongr] theorem Lemma16W.TransW.time_mono {k k' : ℕ} (hk : k ≤ k') :
    Lemma16W.TransW.time k ≤ Lemma16W.TransW.time k' := by
  unfold Lemma16W.TransW.time; gcongr

/-- `Lemma16W.PosDefW.stageTime` is monotone in `r`, `b`. -/
@[gcongr] theorem Lemma16W.PosDefW.stageTime_mono {r r' b b' : ℕ} (hr : r ≤ r') (hb : b ≤ b') :
    Lemma16W.PosDefW.stageTime r b ≤ Lemma16W.PosDefW.stageTime r' b' := by
  unfold Lemma16W.PosDefW.stageTime; gcongr

/-- `Lemma16W.PosDefW.time` is monotone in `r`, `H`. -/
@[gcongr] theorem Lemma16W.PosDefW.time_mono {r r' H H' : ℕ} (hr : r ≤ r') (hH : H ≤ H') :
    Lemma16W.PosDefW.time r H ≤ Lemma16W.PosDefW.time r' H' := by
  unfold Lemma16W.PosDefW.time; gcongr

/-! ### `WordRAM/Linear/Lemma16WGuard2.lean` -/

/-- `Lemma16W.GuardW.alloc` is monotone in `k`, `b`, `g`, `s`. -/
@[gcongr] theorem Lemma16W.GuardW.alloc_mono {k k' b b' g g' s s' : ℕ} (hk : k ≤ k') (hb : b ≤ b')
    (hg : g ≤ g') (hs : s ≤ s') :
    Lemma16W.GuardW.alloc k b g s ≤ Lemma16W.GuardW.alloc k' b' g' s' := by
  unfold Lemma16W.GuardW.alloc; gcongr

/-- `Lemma16W.GuardW.symTime` is monotone in `k`, `b`, `g`, `s`. -/
@[gcongr] theorem Lemma16W.GuardW.symTime_mono {k k' b b' g g' s s' : ℕ} (hk : k ≤ k') (hb : b ≤ b')
    (hg : g ≤ g') (hs : s ≤ s') :
    Lemma16W.GuardW.symTime k b g s ≤ Lemma16W.GuardW.symTime k' b' g' s' := by
  unfold Lemma16W.GuardW.symTime; gcongr

/-- `Lemma16W.GuardW.time` is monotone in `k`, `b`, `g`, `s`. -/
@[gcongr] theorem Lemma16W.GuardW.time_mono {k k' b b' g g' s s' : ℕ} (hk : k ≤ k') (hb : b ≤ b')
    (hg : g ≤ g') (hs : s ≤ s') :
    Lemma16W.GuardW.time k b g s ≤ Lemma16W.GuardW.time k' b' g' s' := by
  unfold Lemma16W.GuardW.time; gcongr

/-! ### `WordRAM/Linear/Lemma16WSym.lean` -/

/-- `Lemma16W.RhoDataW.time` is monotone in `L`. -/
@[gcongr] theorem Lemma16W.RhoDataW.time_mono {M : Algorithm.MembershipOracle}
    {P16 : Algorithm.QuotientSolvableRadicalOracle} {O15 : Algorithm.QuotientSocleOracle}
    {O11 : Algorithm.QuotientChiefSeriesOracle} {O6 : Algorithm.QuotientCentralizerOracle}
    {OL : Algorithm.SimpleQuotientRepOracle} {K : Lemma10W.Codes M P16 O15 O11 O6 OL} {d : ℕ}
    {S : List (GL (Fin d) ℤ)} {L L' : ℕ} (hL : L ≤ L') :
    Lemma16W.RhoDataW.time K S L ≤ Lemma16W.RhoDataW.time K S L' := by
  unfold Lemma16W.RhoDataW.time; gcongr

/-- `Lemma16W.SymW.stepAlloc` is monotone in `m`. -/
@[gcongr] theorem Lemma16W.SymW.stepAlloc_mono {m m' : ℕ} (hm : m ≤ m') :
    Lemma16W.SymW.stepAlloc m ≤ Lemma16W.SymW.stepAlloc m' := by
  unfold Lemma16W.SymW.stepAlloc; gcongr

/-- `Lemma16W.SymW.alloc` is monotone in `d`, `k`, `L`, `m`, `n`. -/
@[gcongr] theorem Lemma16W.SymW.alloc_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {d d' k k' L L' m m' n n' : ℕ} (hd : d ≤ d') (hk : k ≤ k')
    (hL : L ≤ L') (hm : m ≤ m') (hn : n ≤ n') :
    Lemma16W.SymW.alloc CM CQ d k L m n ≤ Lemma16W.SymW.alloc CM CQ d' k' L' m' n' := by
  unfold Lemma16W.SymW.alloc; gcongr

/-- `Lemma16W.SymListW.alloc` is monotone in `d`, `k`, `L`, `m`, `nb`, `s`. -/
@[gcongr] theorem Lemma16W.SymListW.alloc_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {d d' k k' L L' m m' nb nb' s s' : ℕ} (hd : d ≤ d')
    (hk : k ≤ k') (hL : L ≤ L') (hm : m ≤ m') (hnb : nb ≤ nb') (hs : s ≤ s') :
    Lemma16W.SymListW.alloc CM CQ d k L m nb s ≤
      Lemma16W.SymListW.alloc CM CQ d' k' L' m' nb' s' := by
  unfold Lemma16W.SymListW.alloc; gcongr

/-- `Lemma16W.SymW.stepTime` is monotone in `m`. -/
@[gcongr] theorem Lemma16W.SymW.stepTime_mono {m m' : ℕ} (hm : m ≤ m') :
    Lemma16W.SymW.stepTime m ≤ Lemma16W.SymW.stepTime m' := by
  unfold Lemma16W.SymW.stepTime; gcongr

/-- `Lemma16W.SymW.time` is monotone in `d`, `k`, `Lg`, `L`, `m`, `n`. -/
@[gcongr] theorem Lemma16W.SymW.time_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {d d' k k' Lg Lg' L L' m m' n n' : ℕ} (hd : d ≤ d')
    (hk : k ≤ k') (hLg : Lg ≤ Lg') (hL : L ≤ L') (hm : m ≤ m') (hn : n ≤ n') :
    Lemma16W.SymW.time CM CQ d k Lg L m n ≤ Lemma16W.SymW.time CM CQ d' k' Lg' L' m' n' := by
  unfold Lemma16W.SymW.time; gcongr

/-- `Lemma16W.SymListW.bodyTime` is monotone in `d`, `k`, `Lg`, `L`, `m`, `nb`. -/
@[gcongr] theorem Lemma16W.SymListW.bodyTime_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {d d' k k' Lg Lg' L L' m m' nb nb' : ℕ} (hd : d ≤ d')
    (hk : k ≤ k') (hLg : Lg ≤ Lg') (hL : L ≤ L') (hm : m ≤ m') (hnb : nb ≤ nb') :
    Lemma16W.SymListW.bodyTime CM CQ d k Lg L m nb ≤
      Lemma16W.SymListW.bodyTime CM CQ d' k' Lg' L' m' nb' := by
  unfold Lemma16W.SymListW.bodyTime; gcongr

/-- `Lemma16W.SymListW.time` is monotone in `d`, `k`, `Lg`, `L`, `m`, `nb`, `s`. -/
@[gcongr] theorem Lemma16W.SymListW.time_mono {OM : Algorithm.MembershipOracle}
    {OQ : Algorithm.SimpleQuotientRepOracle} {CM : MembershipCode OM}
    {CQ : SimpleQuotientRepCode OQ} {d d' k k' Lg Lg' L L' m m' nb nb' s s' : ℕ} (hd : d ≤ d')
    (hk : k ≤ k') (hLg : Lg ≤ Lg') (hL : L ≤ L') (hm : m ≤ m') (hnb : nb ≤ nb') (hs : s ≤ s') :
    Lemma16W.SymListW.time CM CQ d k Lg L m nb s ≤
      Lemma16W.SymListW.time CM CQ d' k' Lg' L' m' nb' s' := by
  unfold Lemma16W.SymListW.time; gcongr

/-- `Lemma16W.SymW.tailTime` is monotone in `N`. -/
@[gcongr] theorem Lemma16W.SymW.tailTime_mono {N N' : ℕ} (hN : N ≤ N') :
    Lemma16W.SymW.tailTime N ≤ Lemma16W.SymW.tailTime N' := by
  unfold Lemma16W.SymW.tailTime; gcongr

/-! ### `WordRAM/Linear/Lemma16WTerm.lean` -/

/-- `Lemma16W.FinsetLowW.alloc` is monotone in `m`. -/
@[gcongr] theorem Lemma16W.FinsetLowW.alloc_mono {m m' : ℕ} (hm : m ≤ m') :
    Lemma16W.FinsetLowW.alloc m ≤ Lemma16W.FinsetLowW.alloc m' := by
  unfold Lemma16W.FinsetLowW.alloc; gcongr

/-- `Lemma16W.FinsetLowW.time` is monotone in `m`. -/
@[gcongr] theorem Lemma16W.FinsetLowW.time_mono {m m' : ℕ} (hm : m ≤ m') :
    Lemma16W.FinsetLowW.time m ≤ Lemma16W.FinsetLowW.time m' := by
  unfold Lemma16W.FinsetLowW.time; gcongr

/-- `Lemma16W.RmListW.alloc` is monotone in `n`, `d`. -/
@[gcongr] theorem Lemma16W.RmListW.alloc_mono {n n' d d' : ℕ} (hn : n ≤ n') (hd : d ≤ d') :
    Lemma16W.RmListW.alloc n d ≤ Lemma16W.RmListW.alloc n' d' := by
  unfold Lemma16W.RmListW.alloc; gcongr

/-- `Lemma16W.RmListW.time` is monotone in `n`, `d`. -/
@[gcongr] theorem Lemma16W.RmListW.time_mono {n n' d d' : ℕ} (hn : n ≤ n') (hd : d ≤ d') :
    Lemma16W.RmListW.time n d ≤ Lemma16W.RmListW.time n' d' := by
  unfold Lemma16W.RmListW.time; gcongr

/-- `Lemma16W.TakeVecsW.alloc` is monotone in `c`. -/
@[gcongr] theorem Lemma16W.TakeVecsW.alloc_mono {c c' : ℕ} (hc : c ≤ c') :
    Lemma16W.TakeVecsW.alloc c ≤ Lemma16W.TakeVecsW.alloc c' := by
  unfold Lemma16W.TakeVecsW.alloc; gcongr

/-- `Lemma16W.TakeVecsW.time` is monotone in `c`. -/
@[gcongr] theorem Lemma16W.TakeVecsW.time_mono {c c' : ℕ} (hc : c ≤ c') :
    Lemma16W.TakeVecsW.time c ≤ Lemma16W.TakeVecsW.time c' := by
  unfold Lemma16W.TakeVecsW.time; gcongr

/-! ### `WordRAM/Linear/Lemma16WTerm2.lean` -/

/-- `Lemma16W.TermW.kCost` is monotone in `d`. -/
@[gcongr] theorem Lemma16W.TermW.kCost_mono {d d' : ℕ} (hd : d ≤ d') :
    Lemma16W.TermW.kCost d ≤ Lemma16W.TermW.kCost d' := by
  unfold Lemma16W.TermW.kCost; gcongr

/-- `Lemma16W.TermW.time` is monotone in `w`. It does not depend on `w`. -/
@[gcongr] theorem Lemma16W.TermW.time_mono {M : Algorithm.MembershipOracle} {MC : MembershipCode M}
    {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {S : List (GL (Fin d) ℤ)} {D : Lemma16W.HData d}
    {tr : List (GL (Fin d) ℤ)} {w w' : ℕ} (_hw : w ≤ w') :
    Lemma16W.TermW.time MC w Q S D tr ≤ Lemma16W.TermW.time MC w' Q S D tr := by
  unfold Lemma16W.TermW.time; gcongr

/-- `Lemma16W.termBeta` is monotone in `d`, `bq`, `β₁`. -/
@[gcongr] theorem Lemma16W.termBeta_mono {d d' bq bq' β₁ β₁' : ℕ} (hd : d ≤ d') (hbq : bq ≤ bq')
    (hβ₁ : β₁ ≤ β₁') :
    Lemma16W.termBeta d bq β₁ ≤ Lemma16W.termBeta d' bq' β₁' := by
  unfold Lemma16W.termBeta; gcongr

/-! ### `WordRAM/Linear/Lemma16WSummand.lean` -/

/-- `Lemma16W.FlagsW.time` is monotone in `N`. -/
@[gcongr] theorem Lemma16W.FlagsW.time_mono {N N' : ℕ} (hN : N ≤ N') :
    Lemma16W.FlagsW.time N ≤ Lemma16W.FlagsW.time N' := by
  unfold Lemma16W.FlagsW.time; gcongr

/-- `Lemma16W.FlagsW.alloc` is monotone in `N`. -/
@[gcongr] theorem Lemma16W.FlagsW.alloc_mono {N N' : ℕ} (hN : N ≤ N') :
    Lemma16W.FlagsW.alloc N ≤ Lemma16W.FlagsW.alloc N' := by
  unfold Lemma16W.FlagsW.alloc; gcongr

/-- `Lemma16W.PickW.time` is monotone in `n`. -/
@[gcongr] theorem Lemma16W.PickW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    Lemma16W.PickW.time n ≤ Lemma16W.PickW.time n' := by
  unfold Lemma16W.PickW.time; gcongr

/-! ### `WordRAM/Linear/Lemma16WSummand2.lean` -/

/-- `Lemma16W.DimsW.alloc` is monotone in `d`, `ne`, `m`, `n`, `b`, `be`, `bP`. -/
@[gcongr] theorem Lemma16W.DimsW.alloc_mono {d d' ne ne' m m' n n' b b' be be' bP bP' : ℕ}
    (hd : d ≤ d') (hne : ne ≤ ne') (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') (hbe : be ≤ be')
    (hbP : bP ≤ bP') :
    Lemma16W.DimsW.alloc d ne m n b be bP ≤ Lemma16W.DimsW.alloc d' ne' m' n' b' be' bP' := by
  unfold Lemma16W.DimsW.alloc; gcongr

/-- `Lemma16W.DimsW.time` is monotone in `d`, `ne`, `m`, `n`, `b`, `be`, `bP`. -/
@[gcongr] theorem Lemma16W.DimsW.time_mono {d d' ne ne' m m' n n' b b' be be' bP bP' : ℕ}
    (hd : d ≤ d') (hne : ne ≤ ne') (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') (hbe : be ≤ be')
    (hbP : bP ≤ bP') :
    Lemma16W.DimsW.time d ne m n b be bP ≤ Lemma16W.DimsW.time d' ne' m' n' b' be' bP' := by
  unfold Lemma16W.DimsW.time; gcongr

/-! ### `WordRAM/Linear/Lemma16WSummand3.lean` -/

/-- `Lemma16W.bSum1` is monotone in `N`. -/
@[gcongr] theorem Lemma16W.bSum1_mono {FO : Algorithm.FactorOracle} {CF : FactorCode FO} {d : ℕ}
    {mats : List (Algorithm.Isotypic.Mat d)} {N N' : ℕ} (hN : N ≤ N') :
    Lemma16W.bSum1 CF mats N ≤ Lemma16W.bSum1 CF mats N' := by
  unfold Lemma16W.bSum1; gcongr

/-- `Lemma16W.neSum` is monotone in `N`. -/
@[gcongr] theorem Lemma16W.neSum_mono {FO : Algorithm.FactorOracle} {CF : FactorCode FO} {d : ℕ}
    {mats : List (Algorithm.Isotypic.Mat d)} {N N' : ℕ} (hN : N ≤ N') :
    Lemma16W.neSum CF mats N ≤ Lemma16W.neSum CF mats N' := by
  unfold Lemma16W.neSum; gcongr

/-- `Lemma16W.bpSum` is monotone in `N`. -/
@[gcongr] theorem Lemma16W.bpSum_mono {FO : Algorithm.FactorOracle} {CF : FactorCode FO} {d : ℕ}
    {mats : List (Algorithm.Isotypic.Mat d)} {N N' : ℕ} (hN : N ≤ N') :
    Lemma16W.bpSum CF mats N ≤ Lemma16W.bpSum CF mats N' := by
  unfold Lemma16W.bpSum; gcongr

/-- `Lemma16W.SummandW.alloc` is monotone in `ne`, `N`, `be`. -/
@[gcongr] theorem Lemma16W.SummandW.alloc_mono {FO : Algorithm.FactorOracle} {CF : FactorCode FO}
    {d : ℕ} {mats : List (Algorithm.Isotypic.Mat d)} {ne ne' N N' be be' : ℕ} (hne : ne ≤ ne')
    (hN : N ≤ N') (hbe : be ≤ be') :
    Lemma16W.SummandW.alloc CF mats ne N be ≤ Lemma16W.SummandW.alloc CF mats ne' N' be' := by
  unfold Lemma16W.SummandW.alloc; gcongr

/-- `Lemma16W.SummandW.time` is monotone in `ne`, `N`, `be`. -/
@[gcongr] theorem Lemma16W.SummandW.time_mono {FO : Algorithm.FactorOracle} {CF : FactorCode FO}
    {d : ℕ} {mats : List (Algorithm.Isotypic.Mat d)} {ne ne' N N' be be' : ℕ} (hne : ne ≤ ne')
    (hN : N ≤ N') (hbe : be ≤ be') :
    Lemma16W.SummandW.time CF mats ne N be ≤ Lemma16W.SummandW.time CF mats ne' N' be' := by
  unfold Lemma16W.SummandW.time; gcongr

/-- `Lemma16W.outBits` is monotone in `d`, `ne`, `be`, `bP`. -/
@[gcongr] theorem Lemma16W.outBits_mono {d d' ne ne' be be' bP bP' : ℕ} (hd : d ≤ d')
    (hne : ne ≤ ne') (hbe : be ≤ be') (hbP : bP ≤ bP') :
    Lemma16W.outBits d ne be bP ≤ Lemma16W.outBits d' ne' be' bP' := by
  unfold Lemma16W.outBits; gcongr

/-! ### `WordRAM/Linear/Lemma16WTail.lean` -/

/-- `Lemma16W.BalTailW.betaO` is monotone in `βS`. -/
@[gcongr] theorem Lemma16W.BalTailW.betaO_mono {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℚ} {βS βS' : ℕ}
    (hβS : βS ≤ βS') :
    Lemma16W.BalTailW.betaO Q βS ≤ Lemma16W.BalTailW.betaO Q βS' := by
  unfold Lemma16W.BalTailW.betaO; gcongr

/-- `Lemma16W.BalTailW.cost` is monotone in `βS`. -/
@[gcongr] theorem Lemma16W.BalTailW.cost_mono {M : Algorithm.MembershipOracle} {d : ℕ}
    {C : MembershipCode M} {Q : Matrix (Fin d) (Fin d) ℚ} {g₂ : List (GL (Fin d) ℤ)}
    {Sb : List (Algorithm.Vec d)} {t₁ t₂ : List (GL (Fin d) ℤ)} {βS βS' : ℕ} (hβS : βS ≤ βS') :
    Lemma16W.BalTailW.cost C Q g₂ Sb t₁ t₂ βS ≤ Lemma16W.BalTailW.cost C Q g₂ Sb t₁ t₂ βS' := by
  unfold Lemma16W.BalTailW.cost; gcongr

end SingleExponentialLIP.WordRAM
