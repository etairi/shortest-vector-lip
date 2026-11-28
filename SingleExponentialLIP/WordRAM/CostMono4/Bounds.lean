import SingleExponentialLIP.WordRAM.CostMono3
import SingleExponentialLIP.Cost.ShellStepBounds
import SingleExponentialLIP.Cost.ShellStepBounds2
import SingleExponentialLIP.Cost.Step4Bounds
import SingleExponentialLIP.Cost.Step4Bounds2
import SingleExponentialLIP.Cost.Step5Bounds
import SingleExponentialLIP.Cost.Step5Bounds2
import SingleExponentialLIP.Cost.Step5Bounds3
import SingleExponentialLIP.Cost.Step5Bounds4
import SingleExponentialLIP.Cost.Step5Heights
import SingleExponentialLIP.Cost.Step5Heights2
import SingleExponentialLIP.Cost.Step5Heights3
import SingleExponentialLIP.Cost.Step5Heights4
import SingleExponentialLIP.Cost.FinalCost

/-!
# Monotonicity of the word-RAM cost functions, XII: the closed-form bounds of Steps 4 and 5

Continuation of `WordRAM/CostMono3.lean` (see `WordRAM/CostMono4.lean` for the overview):
`@[gcongr]` lemmas `F_mono` for every natural-number-valued definition with an explicit
natural-number argument of the cost-bound modules `Cost/Step4Bounds`, `Step4Bounds2` (the heights
`Step4Bounds.asmHt`, `pairHt` and the bounds of Step 4's transitions, `step4Bound`, …),
`Cost/Step5Bounds`, `Step5Bounds4` (the bounds of Step 5's transitions and of its table,
`step5Bound`, `mtabBound`, …, and the digit and bit bounds `centDig`, `valBits`, `gbHt`),
`Cost/Step5Heights`–`Step5Heights4` (the heights of Step 5's data) and `Cost/FinalCost` (the
exponents `ansExp`, `toAnswerExp`, `finalExp` and the bound `expPolyBound`), and for the functions
of `Cost/AnswerHeights`, `Cost/BlockHeights`, `Cost/ShellStepBounds` and `Cost/ShellStepBounds2`
that they use (`answerFormHt`, `cramerExp`, `ShellStepBounds.shellT`, `shellHt`, `answerHt`,
`filterHt`, `listSize`, `spanTimeBound`, `spanAllocBound`; `ShellStepBounds*` were not imported by
`CostMono3`). Each is monotone in all its arguments, proved by `unfold F; gcongr` in an order where
the lemmas of the functions that `F` calls come first (`expPolyBound`: with the side goal
`1 ≤ b' + 1` of the power `(b + 1)^e` closed by `omega`). Two existing lemmas of the `gcongr` shape
are tagged `@[gcongr]` instead: `WordRAM.Step5Heights.answerGenHt_mono` (for `answerGenHt`) and
`LatticeStepBounds.blockA_mono` (for `blockA`). Where a lemma `F_mono` of another shape exists
(`FinalCost.expPolyBound_mono` in `e` only; `WordRAM.Step5Heights.answerFormHt_mono` and
`FinalCost.cramerExp_mono`, in other namespaces, with fewer varying arguments), the lemma here is
`F_mono'`. `Cost/Step5Bounds2`, `Step5Bounds3` define no such function.
-/

namespace SingleExponentialLIP.WordRAM

/-! ### `Cost/AnswerHeights.lean` -/

-- `answerGenHt`: an existing lemma of the `gcongr` form.
attribute [gcongr] Step5Heights.answerGenHt_mono

/-- `answerFormHt` is monotone in `n`, `h`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.answerFormHt_mono' {n n' h h' : ℕ} (hn : n ≤ n')
    (hh : h ≤ h') :
    answerFormHt n h ≤ answerFormHt n' h' := by
  unfold answerFormHt; gcongr

/-- `cramerExp` is monotone in `d`, `H`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.cramerExp_mono' {d d' H H' : ℕ} (hd : d ≤ d')
    (hH : H ≤ H') :
    cramerExp d H ≤ cramerExp d' H' := by
  unfold cramerExp; gcongr

/-! ### `Cost/BlockHeights.lean` -/

-- `blockA`: an existing lemma of the `gcongr` form.
attribute [gcongr] LatticeStepBounds.blockA_mono

/-! ### `Cost/ShellStepBounds.lean` -/

/-- `ShellStepBounds.shellT` is monotone in `c`, `n`, `n'`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.ShellStepBounds.shellT_mono {c c₂ n n₂ n' n'₂ : ℕ}
    (hc : c ≤ c₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) :
    ShellStepBounds.shellT c n n' ≤ ShellStepBounds.shellT c₂ n₂ n'₂ := by
  unfold ShellStepBounds.shellT; gcongr

/-- `ShellStepBounds.shellHt` is monotone in `c`, `n`, `n'`, `b₀`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.ShellStepBounds.shellHt_mono
    {c c₂ n n₂ n' n'₂ b₀ b₀₂ : ℕ} (hc : c ≤ c₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hb₀ : b₀ ≤ b₀₂) :
    ShellStepBounds.shellHt c n n' b₀ ≤ ShellStepBounds.shellHt c₂ n₂ n'₂ b₀₂ := by
  unfold ShellStepBounds.shellHt; gcongr

/-- `ShellStepBounds.answerHt` is monotone in `c`, `n`, `n'`, `b₀`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.ShellStepBounds.answerHt_mono
    {c c₂ n n₂ n' n'₂ b₀ b₀₂ : ℕ} (hc : c ≤ c₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hb₀ : b₀ ≤ b₀₂) :
    ShellStepBounds.answerHt c n n' b₀ ≤ ShellStepBounds.answerHt c₂ n₂ n'₂ b₀₂ := by
  unfold ShellStepBounds.answerHt; gcongr

/-- `ShellStepBounds.filterHt` is monotone in `c`, `n`, `n'`, `b₀`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.ShellStepBounds.filterHt_mono
    {c c₂ n n₂ n' n'₂ b₀ b₀₂ : ℕ} (hc : c ≤ c₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hb₀ : b₀ ≤ b₀₂) :
    ShellStepBounds.filterHt c n n' b₀ ≤ ShellStepBounds.filterHt c₂ n₂ n'₂ b₀₂ := by
  unfold ShellStepBounds.filterHt; gcongr

/-! ### `Cost/ShellStepBounds2.lean` -/

/-- `ShellStepBounds.listSize` is monotone in `m`, `A`, `h`. -/
@[gcongr] theorem ShellStepBounds.listSize_mono {m m' A A' h h' : ℕ} (hm : m ≤ m') (hA : A ≤ A')
    (hh : h ≤ h') :
    ShellStepBounds.listSize m A h ≤ ShellStepBounds.listSize m' A' h' := by
  unfold ShellStepBounds.listSize; gcongr

/-- `ShellStepBounds.spanAllocBound` is monotone in `c`, `m`, `A`, `h`. -/
@[gcongr] theorem ShellStepBounds.spanAllocBound_mono {c c' m m' A A' h h' : ℕ} (hc : c ≤ c')
    (hm : m ≤ m') (hA : A ≤ A') (hh : h ≤ h') :
    ShellStepBounds.spanAllocBound c m A h ≤ ShellStepBounds.spanAllocBound c' m' A' h' := by
  unfold ShellStepBounds.spanAllocBound; gcongr

/-- `ShellStepBounds.spanTimeBound` is monotone in `c`, `m`, `A`, `h`. -/
@[gcongr] theorem ShellStepBounds.spanTimeBound_mono {c c' m m' A A' h h' : ℕ} (hc : c ≤ c')
    (hm : m ≤ m') (hA : A ≤ A') (hh : h ≤ h') :
    ShellStepBounds.spanTimeBound c m A h ≤ ShellStepBounds.spanTimeBound c' m' A' h' := by
  unfold ShellStepBounds.spanTimeBound; gcongr

/-! ### `Cost/Step4Bounds.lean` -/

/-- `Step4Bounds.pairHt` is monotone in `c`, `n`, `n'`, `b₀`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.Step4Bounds.pairHt_mono {c c₂ n n₂ n' n'₂ b₀ b₀₂ : ℕ}
    (hc : c ≤ c₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hb₀ : b₀ ≤ b₀₂) :
    Step4Bounds.pairHt c n n' b₀ ≤ Step4Bounds.pairHt c₂ n₂ n'₂ b₀₂ := by
  unfold Step4Bounds.pairHt; gcongr

/-- `Step4Bounds.asmHt` is monotone in `c`, `n`, `n'`, `b₀`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.Step4Bounds.asmHt_mono {c c₂ n n₂ n' n'₂ b₀ b₀₂ : ℕ}
    (hc : c ≤ c₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hb₀ : b₀ ≤ b₀₂) :
    Step4Bounds.asmHt c n n' b₀ ≤ Step4Bounds.asmHt c₂ n₂ n'₂ b₀₂ := by
  unfold Step4Bounds.asmHt; gcongr

/-! ### `Cost/Step4Bounds2.lean` -/

/-- `Step4Bounds.pairBound` is monotone in `n`, `n'`, `A`, `H`. -/
@[gcongr] theorem Step4Bounds.pairBound_mono {n n₂ n' n'₂ A A₂ H H₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) :
    Step4Bounds.pairBound n n' A H ≤ Step4Bounds.pairBound n₂ n'₂ A₂ H₂ := by
  unfold Step4Bounds.pairBound; gcongr

/-- `Step4Bounds.reqBound` is monotone in `n`, `n'`, `H`. -/
@[gcongr] theorem Step4Bounds.reqBound_mono {n n₂ n' n'₂ H H₂ : ℕ} (hn : n ≤ n₂) (hn' : n' ≤ n'₂)
    (hH : H ≤ H₂) :
    Step4Bounds.reqBound n n' H ≤ Step4Bounds.reqBound n₂ n'₂ H₂ := by
  unfold Step4Bounds.reqBound; gcongr

/-- `Step4Bounds.bwdBound` is monotone in `n`, `n'`, `A`, `H`, `FH`. -/
@[gcongr] theorem Step4Bounds.bwdBound_mono {n n₂ n' n'₂ A A₂ H H₂ FH FH₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) (hFH : FH ≤ FH₂) :
    Step4Bounds.bwdBound n n' A H FH ≤ Step4Bounds.bwdBound n₂ n'₂ A₂ H₂ FH₂ := by
  unfold Step4Bounds.bwdBound; gcongr

/-- `Step4Bounds.rebLBound` is monotone in `n`, `n'`, `H`, `AH`. -/
@[gcongr] theorem Step4Bounds.rebLBound_mono {n n₂ n' n'₂ H H₂ AH AH₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hH : H ≤ H₂) (hAH : AH ≤ AH₂) :
    Step4Bounds.rebLBound n n' H AH ≤ Step4Bounds.rebLBound n₂ n'₂ H₂ AH₂ := by
  unfold Step4Bounds.rebLBound; gcongr

/-- `Step4Bounds.finBound` is monotone in `n`, `n'`, `A`, `H`, `FH`, `AH`, `BA`. -/
@[gcongr] theorem Step4Bounds.finBound_mono {n n₂ n' n'₂ A A₂ H H₂ FH FH₂ AH AH₂ BA BA₂ : ℕ}
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) (hFH : FH ≤ FH₂) (hAH : AH ≤ AH₂)
    (hBA : BA ≤ BA₂) :
    Step4Bounds.finBound n n' A H FH AH BA ≤ Step4Bounds.finBound n₂ n'₂ A₂ H₂ FH₂ AH₂ BA₂ := by
  unfold Step4Bounds.finBound; gcongr

/-- `Step4Bounds.advBound` is monotone in `n`, `n'`, `A`, `H`, `FH`, `AH`, `BA`. -/
@[gcongr] theorem Step4Bounds.advBound_mono {n n₂ n' n'₂ A A₂ H H₂ FH FH₂ AH AH₂ BA BA₂ : ℕ}
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) (hFH : FH ≤ FH₂) (hAH : AH ≤ AH₂)
    (hBA : BA ≤ BA₂) :
    Step4Bounds.advBound n n' A H FH AH BA ≤ Step4Bounds.advBound n₂ n'₂ A₂ H₂ FH₂ AH₂ BA₂ := by
  unfold Step4Bounds.advBound; gcongr

/-- `Step4Bounds.labelBound` is monotone in `n`, `n'`, `A`, `H`, `FH`, `AH`, `PB`, `BA`. -/
@[gcongr] theorem Step4Bounds.labelBound_mono
    {n n₂ n' n'₂ A A₂ H H₂ FH FH₂ AH AH₂ PB PB₂ BA BA₂ : ℕ} (hn : n ≤ n₂) (hn' : n' ≤ n'₂)
    (hA : A ≤ A₂) (hH : H ≤ H₂) (hFH : FH ≤ FH₂) (hAH : AH ≤ AH₂) (hPB : PB ≤ PB₂)
    (hBA : BA ≤ BA₂) :
    Step4Bounds.labelBound n n' A H FH AH PB BA ≤
      Step4Bounds.labelBound n₂ n'₂ A₂ H₂ FH₂ AH₂ PB₂ BA₂ := by
  unfold Step4Bounds.labelBound; gcongr

/-- `Step4Bounds.postBound` is monotone in `n`. -/
@[gcongr] theorem Step4Bounds.postBound_mono {n n' : ℕ} (hn : n ≤ n') :
    Step4Bounds.postBound n ≤ Step4Bounds.postBound n' := by
  unfold Step4Bounds.postBound; gcongr

/-- `Step4Bounds.sideBound` is monotone in `m`, `A`, `r`, `H`. -/
@[gcongr] theorem Step4Bounds.sideBound_mono {m m' A A' r r' H H' : ℕ} (hm : m ≤ m') (hA : A ≤ A')
    (hr : r ≤ r') (hH : H ≤ H') :
    Step4Bounds.sideBound m A r H ≤ Step4Bounds.sideBound m' A' r' H' := by
  unfold Step4Bounds.sideBound; gcongr

/-- `Step4Bounds.startBound` is monotone in `cH`, `n`, `n'`, `A`, `H`. -/
@[gcongr] theorem Step4Bounds.startBound_mono {cH cH₂ n n₂ n' n'₂ A A₂ H H₂ : ℕ} (hcH : cH ≤ cH₂)
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) :
    Step4Bounds.startBound cH n n' A H ≤ Step4Bounds.startBound cH₂ n₂ n'₂ A₂ H₂ := by
  unfold Step4Bounds.startBound; gcongr

/-- `Step4Bounds.step4Bound` is monotone in `cH`, `n`, `n'`, `H`, `FH`, `AH`, `PB`, `BA`. -/
@[gcongr] theorem Step4Bounds.step4Bound_mono
    {cH cH₂ n n₂ n' n'₂ H H₂ FH FH₂ AH AH₂ PB PB₂ BA BA₂ : ℕ} (hcH : cH ≤ cH₂) (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hH : H ≤ H₂) (hFH : FH ≤ FH₂) (hAH : AH ≤ AH₂) (hPB : PB ≤ PB₂)
    (hBA : BA ≤ BA₂) :
    Step4Bounds.step4Bound cH n n' H FH AH PB BA ≤
      Step4Bounds.step4Bound cH₂ n₂ n'₂ H₂ FH₂ AH₂ PB₂ BA₂ := by
  unfold Step4Bounds.step4Bound; gcongr

/-! ### `Cost/Step5Bounds.lean` -/

/-- `Step5Bounds.cosetBound` is monotone in `cH`, `n`, `n'`, `A`, `H`, `d`, `m`, `dL`, `mL`, `FH`,
`mP`, `PB`. -/
@[gcongr] theorem Step5Bounds.cosetBound_mono
    {cH cH₂ n n₂ n' n'₂ A A₂ H H₂ d d₂ m m₂ dL dL₂ mL mL₂ FH FH₂ mP mP₂ PB PB₂ : ℕ} (hcH : cH ≤ cH₂)
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) (hd : d ≤ d₂) (hm : m ≤ m₂)
    (hdL : dL ≤ dL₂) (hmL : mL ≤ mL₂) (hFH : FH ≤ FH₂) (hmP : mP ≤ mP₂) (hPB : PB ≤ PB₂) :
    Step5Bounds.cosetBound cH n n' A H d m dL mL FH mP PB ≤
      Step5Bounds.cosetBound cH₂ n₂ n'₂ A₂ H₂ d₂ m₂ dL₂ mL₂ FH₂ mP₂ PB₂ := by
  unfold Step5Bounds.cosetBound; gcongr

/-- `Step5Bounds.ctxBound` is monotone in `cH`, `n`, `n'`, `A`, `T`, `H`. -/
@[gcongr] theorem Step5Bounds.ctxBound_mono {cH cH₂ n n₂ n' n'₂ A A₂ T T₂ H H₂ : ℕ} (hcH : cH ≤ cH₂)
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hT : T ≤ T₂) (hH : H ≤ H₂) :
    Step5Bounds.ctxBound cH n n' A T H ≤ Step5Bounds.ctxBound cH₂ n₂ n'₂ A₂ T₂ H₂ := by
  unfold Step5Bounds.ctxBound; gcongr

/-- `Step5Bounds.tupFrontBound` is monotone in `n`, `n'`, `A`, `T`, `H`. -/
@[gcongr] theorem Step5Bounds.tupFrontBound_mono {n n₂ n' n'₂ A A₂ T T₂ H H₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hT : T ≤ T₂) (hH : H ≤ H₂) :
    Step5Bounds.tupFrontBound n n' A T H ≤ Step5Bounds.tupFrontBound n₂ n'₂ A₂ T₂ H₂ := by
  unfold Step5Bounds.tupFrontBound; gcongr

/-- `Step5Bounds.valBits` is monotone in `n`, `n'`, `H`. -/
@[gcongr] theorem Step5Bounds.valBits_mono {n n₂ n' n'₂ H H₂ : ℕ} (hn : n ≤ n₂) (hn' : n' ≤ n'₂)
    (hH : H ≤ H₂) :
    Step5Bounds.valBits n n' H ≤ Step5Bounds.valBits n₂ n'₂ H₂ := by
  unfold Step5Bounds.valBits; gcongr

/-- `Step5Bounds.gbHt` is monotone in `n`, `a`, `H`. -/
@[gcongr] theorem Step5Bounds.gbHt_mono {n n' a a' H H' : ℕ} (hn : n ≤ n') (ha : a ≤ a')
    (hH : H ≤ H') :
    Step5Bounds.gbHt n a H ≤ Step5Bounds.gbHt n' a' H' := by
  unfold Step5Bounds.gbHt; gcongr

/-- `Step5Bounds.glue2Bound` is monotone in `cH`, `n`, `n'`, `a₁`, `a₂`, `H`, `d`, `m`, `h`, `mP`,
`βP`, `PB`. -/
@[gcongr] theorem Step5Bounds.glue2Bound_mono {MO : Algorithm.MembershipOracle}
    {MC : MembershipCode MO}
    {cH cH₂ n n₂ n' n'₂ a₁ a₁₂ a₂ a₂₂ H H₂ d d₂ m m₂ h h₂ mP mP₂ βP βP₂ PB PB₂ : ℕ} (hcH : cH ≤ cH₂)
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (ha₁ : a₁ ≤ a₁₂) (ha₂ : a₂ ≤ a₂₂) (hH : H ≤ H₂) (hd : d ≤ d₂)
    (hm : m ≤ m₂) (hh : h ≤ h₂) (hmP : mP ≤ mP₂) (hβP : βP ≤ βP₂) (hPB : PB ≤ PB₂) :
    Step5Bounds.glue2Bound cH MC n n' a₁ a₂ H d m h mP βP PB ≤
      Step5Bounds.glue2Bound cH₂ MC n₂ n'₂ a₁₂ a₂₂ H₂ d₂ m₂ h₂ mP₂ βP₂ PB₂ := by
  unfold Step5Bounds.glue2Bound; gcongr

/-- `Step5Bounds.glueStepBound` is monotone in `cH`, `n`, `n'`, `A`, `H`, `d`, `m`, `h`, `mP`, `βP`,
`PB`. -/
@[gcongr] theorem Step5Bounds.glueStepBound_mono {MO : Algorithm.MembershipOracle}
    {MC : MembershipCode MO} {cH cH₂ n n₂ n' n'₂ A A₂ H H₂ d d₂ m m₂ h h₂ mP mP₂ βP βP₂ PB PB₂ : ℕ}
    (hcH : cH ≤ cH₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) (hd : d ≤ d₂)
    (hm : m ≤ m₂) (hh : h ≤ h₂) (hmP : mP ≤ mP₂) (hβP : βP ≤ βP₂) (hPB : PB ≤ PB₂) :
    Step5Bounds.glueStepBound cH MC n n' A H d m h mP βP PB ≤
      Step5Bounds.glueStepBound cH₂ MC n₂ n'₂ A₂ H₂ d₂ m₂ h₂ mP₂ βP₂ PB₂ := by
  unfold Step5Bounds.glueStepBound; gcongr

/-- `Step5Bounds.glue2AllocBound` is monotone in `cH`, `n`, `n'`, `a₁`, `a₂`, `H`, `d`, `m`, `h`,
`mP`, `βP`, `PB`. -/
@[gcongr] theorem Step5Bounds.glue2AllocBound_mono {MO : Algorithm.MembershipOracle}
    {MC : MembershipCode MO}
    {cH cH₂ n n₂ n' n'₂ a₁ a₁₂ a₂ a₂₂ H H₂ d d₂ m m₂ h h₂ mP mP₂ βP βP₂ PB PB₂ : ℕ} (hcH : cH ≤ cH₂)
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (ha₁ : a₁ ≤ a₁₂) (ha₂ : a₂ ≤ a₂₂) (hH : H ≤ H₂) (hd : d ≤ d₂)
    (hm : m ≤ m₂) (hh : h ≤ h₂) (hmP : mP ≤ mP₂) (hβP : βP ≤ βP₂) (hPB : PB ≤ PB₂) :
    Step5Bounds.glue2AllocBound cH MC n n' a₁ a₂ H d m h mP βP PB ≤
      Step5Bounds.glue2AllocBound cH₂ MC n₂ n'₂ a₁₂ a₂₂ H₂ d₂ m₂ h₂ mP₂ βP₂ PB₂ := by
  unfold Step5Bounds.glue2AllocBound; gcongr

/-- `Step5Bounds.glueStepAllocBound` is monotone in `cH`, `n`, `n'`, `A`, `H`, `d`, `m`, `h`, `mP`,
`βP`, `PB`. -/
@[gcongr] theorem Step5Bounds.glueStepAllocBound_mono {MO : Algorithm.MembershipOracle}
    {MC : MembershipCode MO} {cH cH₂ n n₂ n' n'₂ A A₂ H H₂ d d₂ m m₂ h h₂ mP mP₂ βP βP₂ PB PB₂ : ℕ}
    (hcH : cH ≤ cH₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) (hd : d ≤ d₂)
    (hm : m ≤ m₂) (hh : h ≤ h₂) (hmP : mP ≤ mP₂) (hβP : βP ≤ βP₂) (hPB : PB ≤ PB₂) :
    Step5Bounds.glueStepAllocBound cH MC n n' A H d m h mP βP PB ≤
      Step5Bounds.glueStepAllocBound cH₂ MC n₂ n'₂ A₂ H₂ d₂ m₂ h₂ mP₂ βP₂ PB₂ := by
  unfold Step5Bounds.glueStepAllocBound; gcongr

/-- `Step5Bounds.glueFoldBound` is monotone in `cH`, `n`, `n'`, `A`, `H`, `d`, `m`, `h`, `mP`, `βP`,
`PB`. -/
@[gcongr] theorem Step5Bounds.glueFoldBound_mono {MO : Algorithm.MembershipOracle}
    {MC : MembershipCode MO} {cH cH₂ n n₂ n' n'₂ A A₂ H H₂ d d₂ m m₂ h h₂ mP mP₂ βP βP₂ PB PB₂ : ℕ}
    (hcH : cH ≤ cH₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) (hd : d ≤ d₂)
    (hm : m ≤ m₂) (hh : h ≤ h₂) (hmP : mP ≤ mP₂) (hβP : βP ≤ βP₂) (hPB : PB ≤ PB₂) :
    Step5Bounds.glueFoldBound cH MC n n' A H d m h mP βP PB ≤
      Step5Bounds.glueFoldBound cH₂ MC n₂ n'₂ A₂ H₂ d₂ m₂ h₂ mP₂ βP₂ PB₂ := by
  unfold Step5Bounds.glueFoldBound; gcongr

/-- `Step5Bounds.tupStepBound` is monotone in `cH`, `n`, `n'`, `A`, `T`, `H`, `d`, `m`, `h`, `mP`,
`βP`, `PB`. -/
@[gcongr] theorem Step5Bounds.tupStepBound_mono {MO : Algorithm.MembershipOracle}
    {MC : MembershipCode MO}
    {cH cH₂ n n₂ n' n'₂ A A₂ T T₂ H H₂ d d₂ m m₂ h h₂ mP mP₂ βP βP₂ PB PB₂ : ℕ} (hcH : cH ≤ cH₂)
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hT : T ≤ T₂) (hH : H ≤ H₂) (hd : d ≤ d₂)
    (hm : m ≤ m₂) (hh : h ≤ h₂) (hmP : mP ≤ mP₂) (hβP : βP ≤ βP₂) (hPB : PB ≤ PB₂) :
    Step5Bounds.tupStepBound cH MC n n' A T H d m h mP βP PB ≤
      Step5Bounds.tupStepBound cH₂ MC n₂ n'₂ A₂ T₂ H₂ d₂ m₂ h₂ mP₂ βP₂ PB₂ := by
  unfold Step5Bounds.tupStepBound; gcongr

/-- `Step5Bounds.mergeBound` is monotone in `n'`, `d`, `h`, `m`, `T`. -/
@[gcongr] theorem Step5Bounds.mergeBound_mono {MO : Algorithm.MembershipOracle}
    {MC : MembershipCode MO} {n' n'' d d' h h' m m' T T' : ℕ} (hn' : n' ≤ n'') (hd : d ≤ d')
    (hh : h ≤ h') (hm : m ≤ m') (hT : T ≤ T') :
    Step5Bounds.mergeBound MC n' d h m T ≤ Step5Bounds.mergeBound MC n'' d' h' m' T' := by
  unfold Step5Bounds.mergeBound; gcongr

/-- `Step5Bounds.enterBound` is monotone in `cH`, `n`, `n'`, `A`, `T`, `H`, `d`, `m`, `h`, `mP`,
`βP`, `PB`, `BM`. -/
@[gcongr] theorem Step5Bounds.enterBound_mono {MO : Algorithm.MembershipOracle}
    {MC : MembershipCode MO}
    {cH cH₂ n n₂ n' n'₂ A A₂ T T₂ H H₂ d d₂ m m₂ h h₂ mP mP₂ βP βP₂ PB PB₂ BM BM₂ : ℕ}
    (hcH : cH ≤ cH₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hT : T ≤ T₂) (hH : H ≤ H₂)
    (hd : d ≤ d₂) (hm : m ≤ m₂) (hh : h ≤ h₂) (hmP : mP ≤ mP₂) (hβP : βP ≤ βP₂) (hPB : PB ≤ PB₂)
    (hBM : BM ≤ BM₂) :
    Step5Bounds.enterBound cH MC n n' A T H d m h mP βP PB BM ≤
      Step5Bounds.enterBound cH₂ MC n₂ n'₂ A₂ T₂ H₂ d₂ m₂ h₂ mP₂ βP₂ PB₂ BM₂ := by
  unfold Step5Bounds.enterBound; gcongr

/-- `Step5Bounds.frameBound` is monotone in `n`, `n'`, `A`, `H`. -/
@[gcongr] theorem Step5Bounds.frameBound_mono {n n₂ n' n'₂ A A₂ H H₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) :
    Step5Bounds.frameBound n n' A H ≤ Step5Bounds.frameBound n₂ n'₂ A₂ H₂ := by
  unfold Step5Bounds.frameBound; gcongr

/-- `Step5Bounds.starBound` is monotone in `cH`, `n`, `n'`, `A`, `T`, `H`, `d`, `m`, `h`, `dL`,
`mL`, `FH`, `mP`, `βP`, `PB`. -/
@[gcongr] theorem Step5Bounds.starBound_mono {MO : Algorithm.MembershipOracle}
    {MC : MembershipCode MO}
    {cH cH₂ n n₂ n' n'₂ A A₂ T T₂ H H₂ d d₂ m m₂ h h₂ dL dL₂ mL mL₂ FH FH₂ mP mP₂ βP βP₂ : ℕ}
    {PB PB₂ : ℕ} (hcH : cH ≤ cH₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hT : T ≤ T₂)
    (hH : H ≤ H₂) (hd : d ≤ d₂) (hm : m ≤ m₂) (hh : h ≤ h₂) (hdL : dL ≤ dL₂) (hmL : mL ≤ mL₂)
    (hFH : FH ≤ FH₂) (hmP : mP ≤ mP₂) (hβP : βP ≤ βP₂) (hPB : PB ≤ PB₂) :
    Step5Bounds.starBound cH MC n n' A T H d m h dL mL FH mP βP PB ≤
      Step5Bounds.starBound cH₂ MC n₂ n'₂ A₂ T₂ H₂ d₂ m₂ h₂ dL₂ mL₂ FH₂ mP₂ βP₂ PB₂ := by
  unfold Step5Bounds.starBound; gcongr

/-- `Step5Bounds.triplesBound` is monotone in `n`, `n'`, `A`, `H`. -/
@[gcongr] theorem Step5Bounds.triplesBound_mono {n n₂ n' n'₂ A A₂ H H₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) :
    Step5Bounds.triplesBound n n' A H ≤ Step5Bounds.triplesBound n₂ n'₂ A₂ H₂ := by
  unfold Step5Bounds.triplesBound; gcongr

/-- `Step5Bounds.step5Bound` is monotone in `cH`, `n`, `n'`, `A`, `T`, `H`, `d`, `m`, `h`, `dL`,
`mL`, `FH`, `mP`, `βP`, `PB`, `BM`. -/
@[gcongr] theorem Step5Bounds.step5Bound_mono {MO : Algorithm.MembershipOracle}
    {MC : MembershipCode MO}
    {cH cH₂ n n₂ n' n'₂ A A₂ T T₂ H H₂ d d₂ m m₂ h h₂ dL dL₂ mL mL₂ FH FH₂ mP mP₂ βP βP₂ : ℕ}
    {PB PB₂ BM BM₂ : ℕ} (hcH : cH ≤ cH₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hT : T ≤ T₂)
    (hH : H ≤ H₂) (hd : d ≤ d₂) (hm : m ≤ m₂) (hh : h ≤ h₂) (hdL : dL ≤ dL₂) (hmL : mL ≤ mL₂)
    (hFH : FH ≤ FH₂) (hmP : mP ≤ mP₂) (hβP : βP ≤ βP₂) (hPB : PB ≤ PB₂) (hBM : BM ≤ BM₂) :
    Step5Bounds.step5Bound cH MC n n' A T H d m h dL mL FH mP βP PB BM ≤
      Step5Bounds.step5Bound cH₂ MC n₂ n'₂ A₂ T₂ H₂ d₂ m₂ h₂ dL₂ mL₂ FH₂ mP₂ βP₂ PB₂ BM₂ := by
  unfold Step5Bounds.step5Bound; gcongr

/-! ### `Cost/Step5Bounds4.lean` -/

/-- `Step5Bounds.centDig` is monotone in `n`, `n'`, `A`, `H`. -/
@[gcongr] theorem Step5Bounds.centDig_mono {n n₂ n' n'₂ A A₂ H H₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) :
    Step5Bounds.centDig n n' A H ≤ Step5Bounds.centDig n₂ n'₂ A₂ H₂ := by
  unfold Step5Bounds.centDig; gcongr

/-- `Step5Bounds.lookupBound` is monotone in `n`, `n'`, `A`, `NA`, `dB`. -/
@[gcongr] theorem Step5Bounds.lookupBound_mono {n n₂ n' n'₂ A A₂ NA NA₂ dB dB₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hNA : NA ≤ NA₂) (hdB : dB ≤ dB₂) :
    Step5Bounds.lookupBound n n' A NA dB ≤ Step5Bounds.lookupBound n₂ n'₂ A₂ NA₂ dB₂ := by
  unfold Step5Bounds.lookupBound; gcongr

/-- `Step5Bounds.levBound` is monotone in `n`, `n'`, `A`, `H`, `NA`, `dB`, `mL`. -/
@[gcongr] theorem Step5Bounds.levBound_mono {n n₂ n' n'₂ A A₂ H H₂ NA NA₂ dB dB₂ mL mL₂ : ℕ}
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) (hNA : NA ≤ NA₂) (hdB : dB ≤ dB₂)
    (hmL : mL ≤ mL₂) :
    Step5Bounds.levBound n n' A H NA dB mL ≤ Step5Bounds.levBound n₂ n'₂ A₂ H₂ NA₂ dB₂ mL₂ := by
  unfold Step5Bounds.levBound; gcongr

/-- `Step5Bounds.pairCosetBound` is monotone in `n`, `n'`, `H`. -/
@[gcongr] theorem Step5Bounds.pairCosetBound_mono {n n₂ n' n'₂ H H₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hH : H ≤ H₂) :
    Step5Bounds.pairCosetBound n n' H ≤ Step5Bounds.pairCosetBound n₂ n'₂ H₂ := by
  unfold Step5Bounds.pairCosetBound; gcongr

/-- `Step5Bounds.piecesBound` is monotone in `n`, `n'`, `A`, `H`, `NA`, `dB`, `mS`. -/
@[gcongr] theorem Step5Bounds.piecesBound_mono {n n₂ n' n'₂ A A₂ H H₂ NA NA₂ dB dB₂ mS mS₂ : ℕ}
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) (hNA : NA ≤ NA₂) (hdB : dB ≤ dB₂)
    (hmS : mS ≤ mS₂) :
    Step5Bounds.piecesBound n n' A H NA dB mS ≤
      Step5Bounds.piecesBound n₂ n'₂ A₂ H₂ NA₂ dB₂ mS₂ := by
  unfold Step5Bounds.piecesBound; gcongr

/-- `Step5Bounds.piecesABound` is monotone in `n`, `n'`, `A`, `H`, `NA`, `dB`, `mS`. -/
@[gcongr] theorem Step5Bounds.piecesABound_mono {n n₂ n' n'₂ A A₂ H H₂ NA NA₂ dB dB₂ mS mS₂ : ℕ}
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) (hNA : NA ≤ NA₂) (hdB : dB ≤ dB₂)
    (hmS : mS ≤ mS₂) :
    Step5Bounds.piecesABound n n' A H NA dB mS ≤
      Step5Bounds.piecesABound n₂ n'₂ A₂ H₂ NA₂ dB₂ mS₂ := by
  unfold Step5Bounds.piecesABound; gcongr

/-- `Step5Bounds.pairBound` is monotone in `cH`, `n`, `n'`, `A`, `H`, `NA`, `dB`, `mS`, `d`, `m`,
`h`, `mP`, `βP`, `PB`. -/
@[gcongr] theorem Step5Bounds.pairBound_mono {MO : Algorithm.MembershipOracle}
    {MC : MembershipCode MO}
    {cH cH₂ n n₂ n' n'₂ A A₂ H H₂ NA NA₂ dB dB₂ mS mS₂ d d₂ m m₂ h h₂ mP mP₂ βP βP₂ PB PB₂ : ℕ}
    (hcH : cH ≤ cH₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) (hNA : NA ≤ NA₂)
    (hdB : dB ≤ dB₂) (hmS : mS ≤ mS₂) (hd : d ≤ d₂) (hm : m ≤ m₂) (hh : h ≤ h₂) (hmP : mP ≤ mP₂)
    (hβP : βP ≤ βP₂) (hPB : PB ≤ PB₂) :
    Step5Bounds.pairBound cH MC n n' A H NA dB mS d m h mP βP PB ≤
      Step5Bounds.pairBound cH₂ MC n₂ n'₂ A₂ H₂ NA₂ dB₂ mS₂ d₂ m₂ h₂ mP₂ βP₂ PB₂ := by
  unfold Step5Bounds.pairBound; gcongr

/-- `Step5Bounds.mtabBound` is monotone in `cH`, `n`, `n'`, `A`, `H`, `NA`, `dB`, `mS`, `d`, `m`,
`h`, `mP`, `βP`, `PB`. -/
@[gcongr] theorem Step5Bounds.mtabBound_mono {MO : Algorithm.MembershipOracle}
    {MC : MembershipCode MO}
    {cH cH₂ n n₂ n' n'₂ A A₂ H H₂ NA NA₂ dB dB₂ mS mS₂ d d₂ m m₂ h h₂ mP mP₂ βP βP₂ PB PB₂ : ℕ}
    (hcH : cH ≤ cH₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hH : H ≤ H₂) (hNA : NA ≤ NA₂)
    (hdB : dB ≤ dB₂) (hmS : mS ≤ mS₂) (hd : d ≤ d₂) (hm : m ≤ m₂) (hh : h ≤ h₂) (hmP : mP ≤ mP₂)
    (hβP : βP ≤ βP₂) (hPB : PB ≤ PB₂) :
    Step5Bounds.mtabBound cH MC n n' A H NA dB mS d m h mP βP PB ≤
      Step5Bounds.mtabBound cH₂ MC n₂ n'₂ A₂ H₂ NA₂ dB₂ mS₂ d₂ m₂ h₂ mP₂ βP₂ PB₂ := by
  unfold Step5Bounds.mtabBound; gcongr

/-! ### `Cost/Step5Heights.lean` -/

/-- `Step5Heights.glueBits` is monotone in `n`, `h`, `a`, `H`. -/
@[gcongr] theorem Step5Heights.glueBits_mono {n n' h h' a a' H H' : ℕ} (hn : n ≤ n') (hh : h ≤ h')
    (ha : a ≤ a') (hH : H ≤ H') :
    Step5Heights.glueBits n h a H ≤ Step5Heights.glueBits n' h' a' H' := by
  unfold Step5Heights.glueBits; gcongr

/-- `Step5Heights.prefixHt` is monotone in `n`, `n'`, `a`, `H`. -/
@[gcongr] theorem Step5Heights.prefixHt_mono {n n₂ n' n'₂ a a₂ H H₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (ha : a ≤ a₂) (hH : H ≤ H₂) :
    Step5Heights.prefixHt n n' a H ≤ Step5Heights.prefixHt n₂ n'₂ a₂ H₂ := by
  unfold Step5Heights.prefixHt; gcongr

/-! ### `Cost/Step5Heights2.lean` -/

/-- `Step5Heights.tablePieceHt` is monotone in `c`, `n`, `n'`, `b₀`. -/
@[gcongr] theorem Step5Heights.tablePieceHt_mono {c c₂ n n₂ n' n'₂ b₀ b₀₂ : ℕ} (hc : c ≤ c₂)
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hb₀ : b₀ ≤ b₀₂) :
    Step5Heights.tablePieceHt c n n' b₀ ≤ Step5Heights.tablePieceHt c₂ n₂ n'₂ b₀₂ := by
  unfold Step5Heights.tablePieceHt; gcongr

/-! ### `Cost/Step5Heights3.lean` -/

/-- `Step5Heights.filtSrcHt` is monotone in `c`, `n`, `n'`, `b₀`. -/
@[gcongr] theorem Step5Heights.filtSrcHt_mono {c c₂ n n₂ n' n'₂ b₀ b₀₂ : ℕ} (hc : c ≤ c₂)
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hb₀ : b₀ ≤ b₀₂) :
    Step5Heights.filtSrcHt c n n' b₀ ≤ Step5Heights.filtSrcHt c₂ n₂ n'₂ b₀₂ := by
  unfold Step5Heights.filtSrcHt; gcongr

/-- `Step5Heights.filtHt` is monotone in `c`, `n`, `n'`, `b₀`. -/
@[gcongr] theorem Step5Heights.filtHt_mono {c c₂ n n₂ n' n'₂ b₀ b₀₂ : ℕ} (hc : c ≤ c₂) (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hb₀ : b₀ ≤ b₀₂) :
    Step5Heights.filtHt c n n' b₀ ≤ Step5Heights.filtHt c₂ n₂ n'₂ b₀₂ := by
  unfold Step5Heights.filtHt; gcongr

/-- `Step5Heights.keptHt` is monotone in `c`, `n`, `n'`, `b₀`. -/
@[gcongr] theorem Step5Heights.keptHt_mono {c c₂ n n₂ n' n'₂ b₀ b₀₂ : ℕ} (hc : c ≤ c₂) (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hb₀ : b₀ ≤ b₀₂) :
    Step5Heights.keptHt c n n' b₀ ≤ Step5Heights.keptHt c₂ n₂ n'₂ b₀₂ := by
  unfold Step5Heights.keptHt; gcongr

/-- `Step5Heights.step5H` is monotone in `c`, `n`, `n'`, `b₀`. -/
@[gcongr] theorem Step5Heights.step5H_mono {c c₂ n n₂ n' n'₂ b₀ b₀₂ : ℕ} (hc : c ≤ c₂) (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hb₀ : b₀ ≤ b₀₂) :
    Step5Heights.step5H c n n' b₀ ≤ Step5Heights.step5H c₂ n₂ n'₂ b₀₂ := by
  unfold Step5Heights.step5H; gcongr

/-- `Step5Heights.step5BetaP` is monotone in `c`, `n`, `n'`, `b₀`. -/
@[gcongr] theorem Step5Heights.step5BetaP_mono {c c₂ n n₂ n' n'₂ b₀ b₀₂ : ℕ} (hc : c ≤ c₂)
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hb₀ : b₀ ≤ b₀₂) :
    Step5Heights.step5BetaP c n n' b₀ ≤ Step5Heights.step5BetaP c₂ n₂ n'₂ b₀₂ := by
  unfold Step5Heights.step5BetaP; gcongr

/-- `Step5Heights.step5M` is monotone in `n`. -/
@[gcongr] theorem Step5Heights.step5M_mono {n n' : ℕ} (hn : n ≤ n') :
    Step5Heights.step5M n ≤ Step5Heights.step5M n' := by
  unfold Step5Heights.step5M; gcongr

/-- `Step5Heights.step5MP` is monotone in `n`. -/
@[gcongr] theorem Step5Heights.step5MP_mono {n n' : ℕ} (hn : n ≤ n') :
    Step5Heights.step5MP n ≤ Step5Heights.step5MP n' := by
  unfold Step5Heights.step5MP; gcongr

/-! ### `Cost/Step5Heights4.lean` -/

/-- `Step5Heights.filtSrcHtOf` is monotone in `n`, `H`, `A'`. -/
@[gcongr] theorem Step5Heights.filtSrcHtOf_mono {n n' H H' A' A'' : ℕ} (hn : n ≤ n') (hH : H ≤ H')
    (hA' : A' ≤ A'') :
    Step5Heights.filtSrcHtOf n H A' ≤ Step5Heights.filtSrcHtOf n' H' A'' := by
  unfold Step5Heights.filtSrcHtOf; gcongr

/-- `Step5Heights.filtHtOf` is monotone in `n`, `n'`, `H`, `A'`. -/
@[gcongr] theorem Step5Heights.filtHtOf_mono {n n₂ n' n'₂ H H₂ A' A'₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hH : H ≤ H₂) (hA' : A' ≤ A'₂) :
    Step5Heights.filtHtOf n n' H A' ≤ Step5Heights.filtHtOf n₂ n'₂ H₂ A'₂ := by
  unfold Step5Heights.filtHtOf; gcongr

/-- `Step5Heights.keptHtOf` is monotone in `n`, `n'`, `H`. -/
@[gcongr] theorem Step5Heights.keptHtOf_mono {n n₂ n' n'₂ H H₂ : ℕ} (hn : n ≤ n₂) (hn' : n' ≤ n'₂)
    (hH : H ≤ H₂) :
    Step5Heights.keptHtOf n n' H ≤ Step5Heights.keptHtOf n₂ n'₂ H₂ := by
  unfold Step5Heights.keptHtOf; gcongr

/-- `Step5Heights.step5HOf` is monotone in `n`, `n'`, `H`, `A'`. -/
@[gcongr] theorem Step5Heights.step5HOf_mono {n n₂ n' n'₂ H H₂ A' A'₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hH : H ≤ H₂) (hA' : A' ≤ A'₂) :
    Step5Heights.step5HOf n n' H A' ≤ Step5Heights.step5HOf n₂ n'₂ H₂ A'₂ := by
  unfold Step5Heights.step5HOf; gcongr

/-- `Step5Heights.step5ParamsOf` is monotone in `n`, `n'`, `H`, `A'`. -/
@[gcongr] theorem Step5Heights.step5ParamsOf_mono {n n₂ n' n'₂ H H₂ A' A'₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hH : H ≤ H₂) (hA' : A' ≤ A'₂) :
    Step5Heights.step5ParamsOf n n' H A' ≤ Step5Heights.step5ParamsOf n₂ n'₂ H₂ A'₂ := by
  unfold Step5Heights.step5ParamsOf; gcongr

/-! ### `Cost/FinalCost.lean` -/

/-- `FinalCost.ansExp` is monotone in `c`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.FinalCost.ansExp_mono {c c' : ℕ} (hc : c ≤ c') :
    FinalCost.ansExp c ≤ FinalCost.ansExp c' := by
  unfold FinalCost.ansExp; gcongr

/-- `FinalCost.expPolyBound` is monotone in `e`, `n`, `b`. The side goal `1 ≤ _ + 1` of a power is
closed by `omega`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.FinalCost.expPolyBound_mono' {e e' n n' b b' : ℕ}
    (he : e ≤ e') (hn : n ≤ n') (hb : b ≤ b') :
    FinalCost.expPolyBound e n b ≤ FinalCost.expPolyBound e' n' b' := by
  unfold FinalCost.expPolyBound
  gcongr
  omega

/-- `FinalCost.toAnswerExp` is monotone in `c`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.FinalCost.toAnswerExp_mono {c c' : ℕ} (hc : c ≤ c') :
    FinalCost.toAnswerExp c ≤ FinalCost.toAnswerExp c' := by
  unfold FinalCost.toAnswerExp; gcongr

/-- `FinalCost.finalExp` is monotone in `c`, `E`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.FinalCost.finalExp_mono {c c' E E' : ℕ} (hc : c ≤ c')
    (hE : E ≤ E') :
    FinalCost.finalExp c E ≤ FinalCost.finalExp c' E' := by
  unfold FinalCost.finalExp; gcongr

end SingleExponentialLIP.WordRAM
