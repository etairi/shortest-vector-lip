import SingleExponentialLIP.WordRAM.CostMono2.Groups
import SingleExponentialLIP.Cost.DriverCost
import SingleExponentialLIP.WordRAM.Shell.BaseCosets
import SingleExponentialLIP.WordRAM.Shell.Glue
import SingleExponentialLIP.WordRAM.Machine.ShellCo
import SingleExponentialLIP.WordRAM.Machine.Unwind
import SingleExponentialLIP.WordRAM.Machine.Step5Co
import SingleExponentialLIP.WordRAM.Machine.Step5Triples
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples2
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples3
import SingleExponentialLIP.WordRAM.Machine.Step5Tuples4
import SingleExponentialLIP.WordRAM.Machine.TopLevel
import SingleExponentialLIP.WordRAM.Machine.TopLevel2
import SingleExponentialLIP.Cost.CallSizes

/-!
# Monotonicity of the word-RAM cost functions, V: shell steps, gluing and the top level

Continuation of `WordRAM/CostMono2/Groups.lean` (see `WordRAM/CostMono2.lean` for the overview):
`@[gcongr]` lemmas for the cost functions of `Shell/BaseCosets`, `Shell/Glue` (Lemma 5),
`Machine/ShellCo`, `Machine/Unwind`, `Machine/Step5Co`, `Machine/Step5Triples`,
`Machine/Step5Tuples`–`Step5Tuples4` (Step 5's tuple phase), `Machine/TopLevel`,
`Machine/TopLevel2`, and of `Cost/PotentialTreeFuel.fuelBound` and `Cost/DriverCost`'s
`Machine.runCost` (monotone in the number of steps).

## Arguments kept fixed

* **The word size `w`.** The costs of the transitions and of the gluing are stated at the actual
  arguments and depend on `w` only through abstract instruction bounds of the codes they call:
  `ShellCoW.PointFilterCode.time` (`GlueW.Glue2W.pfAlloc`, `UnwindW.filtCost`,
  `ShellCoW.finishCost`), `TransitionCode.startTime`/`resumeTime` (`ShellCoW.dispatchCost`,
  `ShellCoW.resumeTime`, `TopLevelW.DispatchW.startTime`/`resumeTime`), `Step5CoW.PrepCode.time`,
  `TriplesCode.time`, `TupleCode.enterTime`/`resumeTime` (`Step5CoW.startTime`, `PrepW.time`,
  `levelTime`, `startTail`, `resumeTime`), the fields `X.time`, `M.time`, `C.time` of
  `Step5TuplesW.TupSpec` (`Step5TuplesW.TopW.enterTime`, `resumeTime`), and
  `MachineDriver.time`/`alloc` at `w` (`TopW.preTime`, `TopW.preAlloc`; `CostMono.lean` keeps `w`
  fixed there too). Nothing is assumed about these fields, so `w` is fixed, and the costs whose only
  natural-number argument is `w` get no lemma (listed in `WordRAM/CostMono2.lean`).
* **Piece indices.** `GlueW.GlueFoldW.stepTime`/`stepAlloc` take the index `i` of a piece (the cost
  of piece `i` depends on its data, and is `0` for `i ≥ k`): no lemma.
  `GlueFoldW.restTime K w … j i` is monotone in the number `j` of iterations (by induction), with
  the start index `i` fixed; `GlueFoldW.allocUpTo` in its iteration count (existing lemma, tagged).
* **Step 5's tuple loop.** `Step5TuplesW.TupStepW.time … t` takes the index `t` of a tuple, and
  `LoopW.time … Cs t = LoopW.loopTime … Cs (|jsF| - t) t + 10` its start index (which also enters
  through the truncated subtraction `|jsF| - t`, decreasing in `t`): no lemma.
  `LoopW.loopTime … r t` is not monotone in the number `r` of remaining iterations in general: when
  the gluing at `t` succeeds, the loop stops and the term `mergeCost` of `loopTime … 0 t` is not
  charged.
* `BaseCosetsW.RDPostW.time k x` (a `match` on an optional coset) is monotone in `k`, by cases.
-/

namespace SingleExponentialLIP.WordRAM

/-! ### `Cost/PotentialTreeFuel.lean` -/

/-- `fuelBound` is monotone in `D`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.fuelBound_mono {D D' : ℕ} (hD : D ≤ D') :
    fuelBound D ≤ fuelBound D' := by
  unfold fuelBound; gcongr

/-! ### `Cost/DriverCost.lean` -/

/-- `Algorithm.Machine.runCost` is monotone in `gas`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.Algorithm.Machine.runCost_mono {n n' : ℕ}
    {c : Algorithm.StepCo (Algorithm.Req n n') n n'} {startTime : Algorithm.Req n n' → ℕ}
    {resumeTime : c.σ → Algorithm.Ans n n' → ℕ} {cfg : Algorithm.Machine.Config c.σ n n'}
    {gas gas₂ : ℕ} (hgas : gas ≤ gas₂) :
    Algorithm.Machine.runCost c startTime resumeTime gas cfg ≤
      Algorithm.Machine.runCost c startTime resumeTime gas₂ cfg := by
  unfold Algorithm.Machine.runCost; gcongr

/-! ### `WordRAM/Shell/BaseCosets.lean` -/

/-- `BaseCosetsW.BaseCaseW.inBits` is monotone in `H`. -/
@[gcongr] theorem BaseCosetsW.BaseCaseW.inBits_mono {H H' : ℕ} (hH : H ≤ H') :
    BaseCosetsW.BaseCaseW.inBits H ≤ BaseCosetsW.BaseCaseW.inBits H' := by
  unfold BaseCosetsW.BaseCaseW.inBits; gcongr

/-- `BaseCosetsW.CoeffsW.alloc` is monotone in `n`, `A`, `β`, `d`. -/
@[gcongr] theorem BaseCosetsW.CoeffsW.alloc_mono {n n' A A' β β' d d' : ℕ} (hn : n ≤ n')
    (hA : A ≤ A') (hβ : β ≤ β') (hd : d ≤ d') :
    BaseCosetsW.CoeffsW.alloc n A β d ≤ BaseCosetsW.CoeffsW.alloc n' A' β' d' := by
  unfold BaseCosetsW.CoeffsW.alloc; gcongr

/-- `BaseCosetsW.PointImagesW.imgAlloc` is monotone in `n'`, `A`, `β`, `ℓ`. -/
@[gcongr] theorem BaseCosetsW.PointImagesW.imgAlloc_mono {n' n'' A A' β β' ℓ ℓ' : ℕ}
    (hn' : n' ≤ n'') (hA : A ≤ A') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    BaseCosetsW.PointImagesW.imgAlloc n' A β ℓ ≤
      BaseCosetsW.PointImagesW.imgAlloc n'' A' β' ℓ' := by
  unfold BaseCosetsW.PointImagesW.imgAlloc; gcongr

/-- `BaseCosetsW.PointImagesW.alloc` is monotone in `n'`, `A`, `d`, `β`, `ℓ`. -/
@[gcongr] theorem BaseCosetsW.PointImagesW.alloc_mono {n' n'' A A' d d' β β' ℓ ℓ' : ℕ}
    (hn' : n' ≤ n'') (hA : A ≤ A') (hd : d ≤ d') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    BaseCosetsW.PointImagesW.alloc n' A d β ℓ ≤ BaseCosetsW.PointImagesW.alloc n'' A' d' β' ℓ' := by
  unfold BaseCosetsW.PointImagesW.alloc; gcongr

/-- `BaseCosetsW.PermGLW.alloc` is monotone in `n`, `A`, `d`, `β`, `ℓ`, `b`. -/
@[gcongr] theorem BaseCosetsW.PermGLW.alloc_mono {n n' A A' d d' β β' ℓ ℓ' b b' : ℕ} (hn : n ≤ n')
    (hA : A ≤ A') (hd : d ≤ d') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') (hb : b ≤ b') :
    BaseCosetsW.PermGLW.alloc n A d β ℓ b ≤ BaseCosetsW.PermGLW.alloc n' A' d' β' ℓ' b' := by
  unfold BaseCosetsW.PermGLW.alloc; gcongr

/-- `BaseCosetsW.PointCosetTail.genAlloc` is monotone in `n`, `A`, `d`, `β`, `ℓ`, `b`. -/
@[gcongr] theorem BaseCosetsW.PointCosetTail.genAlloc_mono {n n' A A' d d' β β' ℓ ℓ' b b' : ℕ}
    (hn : n ≤ n') (hA : A ≤ A') (hd : d ≤ d') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') (hb : b ≤ b') :
    BaseCosetsW.PointCosetTail.genAlloc n A d β ℓ b ≤
      BaseCosetsW.PointCosetTail.genAlloc n' A' d' β' ℓ' b' := by
  unfold BaseCosetsW.PointCosetTail.genAlloc; gcongr

/-- `BaseCosetsW.PointCosetTail.alloc` is monotone in `n`, `n'`, `A`, `d`, `M`, `β₁`, `β`, `ℓ`, `b`.
-/
@[gcongr] theorem BaseCosetsW.PointCosetTail.alloc_mono
    {n n₂ n' n'₂ A A₂ d d₂ M M₂ β₁ β₁₂ β β₂ ℓ ℓ₂ b b₂ : ℕ} (hn : n ≤ n₂) (hn' : n' ≤ n'₂)
    (hA : A ≤ A₂) (hd : d ≤ d₂) (hM : M ≤ M₂) (hβ₁ : β₁ ≤ β₁₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂)
    (hb : b ≤ b₂) :
    BaseCosetsW.PointCosetTail.alloc n n' A d M β₁ β ℓ b ≤
      BaseCosetsW.PointCosetTail.alloc n₂ n'₂ A₂ d₂ M₂ β₁₂ β₂ ℓ₂ b₂ := by
  unfold BaseCosetsW.PointCosetTail.alloc; gcongr

/-- `BaseCosetsW.spanHt` is monotone in `A`, `n`, `H`. -/
@[gcongr] theorem BaseCosetsW.spanHt_mono {A A' n n' H H' : ℕ} (hA : A ≤ A') (hn : n ≤ n')
    (hH : H ≤ H') :
    BaseCosetsW.spanHt A n H ≤ BaseCosetsW.spanHt A' n' H' := by
  unfold BaseCosetsW.spanHt; gcongr

/-- `BaseCosetsW.coeffBits` is monotone in `A`, `n`, `H`. -/
@[gcongr] theorem BaseCosetsW.coeffBits_mono {A A' n n' H H' : ℕ} (hA : A ≤ A') (hn : n ≤ n')
    (hH : H ≤ H') :
    BaseCosetsW.coeffBits A n H ≤ BaseCosetsW.coeffBits A' n' H' := by
  unfold BaseCosetsW.coeffBits; gcongr

/-- `BaseCosetsW.imgBits` is monotone in `A`, `n`, `H`. -/
@[gcongr] theorem BaseCosetsW.imgBits_mono {A A' n n' H H' : ℕ} (hA : A ≤ A') (hn : n ≤ n')
    (hH : H ≤ H') :
    BaseCosetsW.imgBits A n H ≤ BaseCosetsW.imgBits A' n' H' := by
  unfold BaseCosetsW.imgBits; gcongr

/-- `BaseCosetsW.relBits` is monotone in `A`, `n`, `H`. -/
@[gcongr] theorem BaseCosetsW.relBits_mono {A A' n n' H H' : ℕ} (hA : A ≤ A') (hn : n ≤ n')
    (hH : H ≤ H') :
    BaseCosetsW.relBits A n H ≤ BaseCosetsW.relBits A' n' H' := by
  unfold BaseCosetsW.relBits; gcongr

/-- `BaseCosetsW.PointCosetW.tailAlloc` is monotone in `n`, `n'`, `A`, `d`, `M`, `H`. -/
@[gcongr] theorem BaseCosetsW.PointCosetW.tailAlloc_mono {n n₂ n' n'₂ A A₂ d d₂ M M₂ H H₂ : ℕ}
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hd : d ≤ d₂) (hM : M ≤ M₂) (hH : H ≤ H₂) :
    BaseCosetsW.PointCosetW.tailAlloc n n' A d M H ≤
      BaseCosetsW.PointCosetW.tailAlloc n₂ n'₂ A₂ d₂ M₂ H₂ := by
  unfold BaseCosetsW.PointCosetW.tailAlloc; gcongr

/-- `BaseCosetsW.PointCosetW.alloc` is monotone in `n'`, `M`, `H`. -/
@[gcongr] theorem BaseCosetsW.PointCosetW.alloc_mono' {O : Algorithm.SquareHNFOracle}
    {C : SquareHNFCode O} {n : ℕ} {X : List (Algorithm.Vec n)} {n' n'₂ M M₂ H H₂ : ℕ}
    (hn' : n' ≤ n'₂) (hM : M ≤ M₂) (hH : H ≤ H₂) :
    BaseCosetsW.PointCosetW.alloc C X n' M H ≤ BaseCosetsW.PointCosetW.alloc C X n'₂ M₂ H₂ := by
  unfold BaseCosetsW.PointCosetW.alloc; gcongr

/-- `BaseCosetsW.BaseCaseW.alloc` is monotone in `n'`, `H`. -/
@[gcongr] theorem BaseCosetsW.BaseCaseW.alloc_mono {OG : Algorithm.GraphIsoOracle}
    {OH : Algorithm.SquareHNFOracle} {CG : GraphIsoCode OG} {CH : SquareHNFCode OH} {n : ℕ}
    {X : List (Algorithm.Vec n)} {n' n'₂ H H₂ : ℕ} (hn' : n' ≤ n'₂) (hH : H ≤ H₂) :
    BaseCosetsW.BaseCaseW.alloc CG CH X n' H ≤ BaseCosetsW.BaseCaseW.alloc CG CH X n'₂ H₂ := by
  unfold BaseCosetsW.BaseCaseW.alloc; gcongr

/-- `BaseCosetsW.BaseCaseW.gramDigits` is monotone in `n`, `n'`, `H`. -/
@[gcongr] theorem BaseCosetsW.BaseCaseW.gramDigits_mono {n n₂ n' n'₂ H H₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hH : H ≤ H₂) :
    BaseCosetsW.BaseCaseW.gramDigits n n' H ≤ BaseCosetsW.BaseCaseW.gramDigits n₂ n'₂ H₂ := by
  unfold BaseCosetsW.BaseCaseW.gramDigits; gcongr

/-- `BaseCosetsW.CoeffsW.time` is monotone in `n`, `A`, `β`, `d`. -/
@[gcongr] theorem BaseCosetsW.CoeffsW.time_mono {n n' A A' β β' d d' : ℕ} (hn : n ≤ n')
    (hA : A ≤ A') (hβ : β ≤ β') (hd : d ≤ d') :
    BaseCosetsW.CoeffsW.time n A β d ≤ BaseCosetsW.CoeffsW.time n' A' β' d' := by
  unfold BaseCosetsW.CoeffsW.time; gcongr

/-- `BaseCosetsW.PointImagesW.imgTime` is monotone in `n'`, `A`, `β`, `ℓ`. -/
@[gcongr] theorem BaseCosetsW.PointImagesW.imgTime_mono {n' n'' A A' β β' ℓ ℓ' : ℕ} (hn' : n' ≤ n'')
    (hA : A ≤ A') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    BaseCosetsW.PointImagesW.imgTime n' A β ℓ ≤ BaseCosetsW.PointImagesW.imgTime n'' A' β' ℓ' := by
  unfold BaseCosetsW.PointImagesW.imgTime; gcongr

/-- `BaseCosetsW.PointImagesW.time` is monotone in `n'`, `A`, `d`, `β`, `ℓ`. -/
@[gcongr] theorem BaseCosetsW.PointImagesW.time_mono {n' n'' A A' d d' β β' ℓ ℓ' : ℕ}
    (hn' : n' ≤ n'') (hA : A ≤ A') (hd : d ≤ d') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    BaseCosetsW.PointImagesW.time n' A d β ℓ ≤ BaseCosetsW.PointImagesW.time n'' A' d' β' ℓ' := by
  unfold BaseCosetsW.PointImagesW.time; gcongr

/-- `BaseCosetsW.PermGLW.time` is monotone in `n`, `A`, `d`, `β`, `ℓ`, `b`. -/
@[gcongr] theorem BaseCosetsW.PermGLW.time_mono {n n' A A' d d' β β' ℓ ℓ' b b' : ℕ} (hn : n ≤ n')
    (hA : A ≤ A') (hd : d ≤ d') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') (hb : b ≤ b') :
    BaseCosetsW.PermGLW.time n A d β ℓ b ≤ BaseCosetsW.PermGLW.time n' A' d' β' ℓ' b' := by
  unfold BaseCosetsW.PermGLW.time; gcongr

/-- `BaseCosetsW.PointCosetTail.genTime` is monotone in `n`, `A`, `d`, `β`, `ℓ`, `b`. -/
@[gcongr] theorem BaseCosetsW.PointCosetTail.genTime_mono {n n' A A' d d' β β' ℓ ℓ' b b' : ℕ}
    (hn : n ≤ n') (hA : A ≤ A') (hd : d ≤ d') (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') (hb : b ≤ b') :
    BaseCosetsW.PointCosetTail.genTime n A d β ℓ b ≤
      BaseCosetsW.PointCosetTail.genTime n' A' d' β' ℓ' b' := by
  unfold BaseCosetsW.PointCosetTail.genTime; gcongr

/-- `BaseCosetsW.PointCosetTail.time` is monotone in `n`, `n'`, `A`, `d`, `M`, `β₁`, `β`, `ℓ`, `b`.
-/
@[gcongr] theorem BaseCosetsW.PointCosetTail.time_mono
    {n n₂ n' n'₂ A A₂ d d₂ M M₂ β₁ β₁₂ β β₂ ℓ ℓ₂ b b₂ : ℕ} (hn : n ≤ n₂) (hn' : n' ≤ n'₂)
    (hA : A ≤ A₂) (hd : d ≤ d₂) (hM : M ≤ M₂) (hβ₁ : β₁ ≤ β₁₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂)
    (hb : b ≤ b₂) :
    BaseCosetsW.PointCosetTail.time n n' A d M β₁ β ℓ b ≤
      BaseCosetsW.PointCosetTail.time n₂ n'₂ A₂ d₂ M₂ β₁₂ β₂ ℓ₂ b₂ := by
  unfold BaseCosetsW.PointCosetTail.time; gcongr

/-- `BaseCosetsW.PointCosetW.tailTime` is monotone in `n`, `n'`, `A`, `d`, `M`, `H`. -/
@[gcongr] theorem BaseCosetsW.PointCosetW.tailTime_mono {n n₂ n' n'₂ A A₂ d d₂ M M₂ H H₂ : ℕ}
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hd : d ≤ d₂) (hM : M ≤ M₂) (hH : H ≤ H₂) :
    BaseCosetsW.PointCosetW.tailTime n n' A d M H ≤
      BaseCosetsW.PointCosetW.tailTime n₂ n'₂ A₂ d₂ M₂ H₂ := by
  unfold BaseCosetsW.PointCosetW.tailTime; gcongr

/-- `BaseCosetsW.PointCosetW.time` is monotone in `n'`, `M`, `H`. -/
@[gcongr] theorem BaseCosetsW.PointCosetW.time_mono' {O : Algorithm.SquareHNFOracle}
    {C : SquareHNFCode O} {n : ℕ} {X : List (Algorithm.Vec n)} {n' n'₂ M M₂ H H₂ : ℕ}
    (hn' : n' ≤ n'₂) (hM : M ≤ M₂) (hH : H ≤ H₂) :
    BaseCosetsW.PointCosetW.time C X n' M H ≤ BaseCosetsW.PointCosetW.time C X n'₂ M₂ H₂ := by
  unfold BaseCosetsW.PointCosetW.time; gcongr

/-- `BaseCosetsW.BaseCaseW.mainTime` is monotone in `n'`, `H`. -/
@[gcongr] theorem BaseCosetsW.BaseCaseW.mainTime_mono {OG : Algorithm.GraphIsoOracle}
    {OH : Algorithm.SquareHNFOracle} {CG : GraphIsoCode OG} {CH : SquareHNFCode OH} {n : ℕ}
    {X : List (Algorithm.Vec n)} {n' n'₂ H H₂ : ℕ} (hn' : n' ≤ n'₂) (hH : H ≤ H₂) :
    BaseCosetsW.BaseCaseW.mainTime CG CH X n' H ≤
      BaseCosetsW.BaseCaseW.mainTime CG CH X n'₂ H₂ := by
  unfold BaseCosetsW.BaseCaseW.mainTime; gcongr

/-- `BaseCosetsW.BaseCaseW.time` is monotone in `n'`, `H`. -/
@[gcongr] theorem BaseCosetsW.BaseCaseW.time_mono {OG : Algorithm.GraphIsoOracle}
    {OH : Algorithm.SquareHNFOracle} {CG : GraphIsoCode OG} {CH : SquareHNFCode OH} {n : ℕ}
    {X : List (Algorithm.Vec n)} {n' n'₂ H H₂ : ℕ} (hn' : n' ≤ n'₂) (hH : H ≤ H₂) :
    BaseCosetsW.BaseCaseW.time CG CH X n' H ≤ BaseCosetsW.BaseCaseW.time CG CH X n'₂ H₂ := by
  unfold BaseCosetsW.BaseCaseW.time; gcongr

/-- `BaseCosetsW.CenterExtendW.alloc` is monotone in `d`, `m`. -/
@[gcongr] theorem BaseCosetsW.CenterExtendW.alloc_mono {d d' m m' : ℕ} (hd : d ≤ d') (hm : m ≤ m') :
    BaseCosetsW.CenterExtendW.alloc d m ≤ BaseCosetsW.CenterExtendW.alloc d' m' := by
  unfold BaseCosetsW.CenterExtendW.alloc; gcongr

/-- `BaseCosetsW.CenterExtendW.buildTime` is monotone in `d`, `m`. -/
@[gcongr] theorem BaseCosetsW.CenterExtendW.buildTime_mono {d d' m m' : ℕ} (hd : d ≤ d')
    (hm : m ≤ m') :
    BaseCosetsW.CenterExtendW.buildTime d m ≤ BaseCosetsW.CenterExtendW.buildTime d' m' := by
  unfold BaseCosetsW.CenterExtendW.buildTime; gcongr

/-- `BaseCosetsW.CenterExtendW.time` is monotone in `n`, `d`, `m`. -/
@[gcongr] theorem BaseCosetsW.CenterExtendW.time_mono {n n' d d' m m' : ℕ} (hn : n ≤ n')
    (hd : d ≤ d') (hm : m ≤ m') :
    BaseCosetsW.CenterExtendW.time n d m ≤ BaseCosetsW.CenterExtendW.time n' d' m' := by
  unfold BaseCosetsW.CenterExtendW.time; gcongr

/-- `BaseCosetsW.RDPostW.time` is monotone in `k`. By cases on the optional coset. -/
@[gcongr] theorem BaseCosetsW.RDPostW.time_mono {n n' : ℕ} {x3 : Option (Algorithm.CosetF n n')}
    {k k₂ : ℕ} (hk : k ≤ k₂) :
    BaseCosetsW.RDPostW.time k x3 ≤ BaseCosetsW.RDPostW.time k₂ x3 := by
  unfold BaseCosetsW.RDPostW.time
  rcases x3 with _ | C
  · exact le_rfl
  · dsimp only
    gcongr

/-- `BaseCosetsW.RDPreW.cβ` is monotone in `n`, `k`, `β`. -/
@[gcongr] theorem BaseCosetsW.RDPreW.cβ_mono {n n' k k' β β' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') :
    BaseCosetsW.RDPreW.cβ n k β ≤ BaseCosetsW.RDPreW.cβ n' k' β' := by
  unfold BaseCosetsW.RDPreW.cβ; gcongr

/-- `BaseCosetsW.RDPreW.cℓ` is monotone in `n`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem BaseCosetsW.RDPreW.cℓ_mono {n n' k k' β β' ℓ ℓ' : ℕ} (hn : n ≤ n') (hk : k ≤ k')
    (hβ : β ≤ β') (hℓ : ℓ ≤ ℓ') :
    BaseCosetsW.RDPreW.cℓ n k β ℓ ≤ BaseCosetsW.RDPreW.cℓ n' k' β' ℓ' := by
  unfold BaseCosetsW.RDPreW.cℓ; gcongr

/-- `BaseCosetsW.RDPreW.tailAlloc` is monotone in `n`, `n'`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem BaseCosetsW.RDPreW.tailAlloc_mono {n n₂ n' n'₂ k k₂ β β₂ ℓ ℓ₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hk : k ≤ k₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) :
    BaseCosetsW.RDPreW.tailAlloc n n' k β ℓ ≤ BaseCosetsW.RDPreW.tailAlloc n₂ n'₂ k₂ β₂ ℓ₂ := by
  unfold BaseCosetsW.RDPreW.tailAlloc; gcongr

/-- `BaseCosetsW.RDPreW.alloc` is monotone in `n`, `n'`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem BaseCosetsW.RDPreW.alloc_mono {n n₂ n' n'₂ k k₂ β β₂ ℓ ℓ₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hk : k ≤ k₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) :
    BaseCosetsW.RDPreW.alloc n n' k β ℓ ≤ BaseCosetsW.RDPreW.alloc n₂ n'₂ k₂ β₂ ℓ₂ := by
  unfold BaseCosetsW.RDPreW.alloc; gcongr

/-- `BaseCosetsW.RDPreW.tailTime` is monotone in `n`, `n'`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem BaseCosetsW.RDPreW.tailTime_mono {n n₂ n' n'₂ k k₂ β β₂ ℓ ℓ₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hk : k ≤ k₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) :
    BaseCosetsW.RDPreW.tailTime n n' k β ℓ ≤ BaseCosetsW.RDPreW.tailTime n₂ n'₂ k₂ β₂ ℓ₂ := by
  unfold BaseCosetsW.RDPreW.tailTime; gcongr

/-- `BaseCosetsW.RDPreW.mainTime` is monotone in `n`, `n'`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem BaseCosetsW.RDPreW.mainTime_mono {n n₂ n' n'₂ k k₂ β β₂ ℓ ℓ₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hk : k ≤ k₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) :
    BaseCosetsW.RDPreW.mainTime n n' k β ℓ ≤ BaseCosetsW.RDPreW.mainTime n₂ n'₂ k₂ β₂ ℓ₂ := by
  unfold BaseCosetsW.RDPreW.mainTime; gcongr

/-- `BaseCosetsW.RDPreW.time` is monotone in `n`, `n'`, `k`, `β`, `ℓ`. -/
@[gcongr] theorem BaseCosetsW.RDPreW.time_mono {n n₂ n' n'₂ k k₂ β β₂ ℓ ℓ₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hk : k ≤ k₂) (hβ : β ≤ β₂) (hℓ : ℓ ≤ ℓ₂) :
    BaseCosetsW.RDPreW.time n n' k β ℓ ≤ BaseCosetsW.RDPreW.time n₂ n'₂ k₂ β₂ ℓ₂ := by
  unfold BaseCosetsW.RDPreW.time; gcongr

/-! ### `WordRAM/Shell/Glue.lean` -/

/-- `GlueW.CoordsDW.stepAlloc` is monotone in `m`, `D`, `e`, `b`. -/
@[gcongr] theorem GlueW.CoordsDW.stepAlloc_mono {m m' D D' e e' b b' : ℕ} (hm : m ≤ m')
    (hD : D ≤ D') (he : e ≤ e') (hb : b ≤ b') :
    GlueW.CoordsDW.stepAlloc m D e b ≤ GlueW.CoordsDW.stepAlloc m' D' e' b' := by
  unfold GlueW.CoordsDW.stepAlloc; gcongr

/-- `GlueW.CoordsDW.alloc` is monotone in `m`, `D`, `e`, `b`. -/
@[gcongr] theorem GlueW.CoordsDW.alloc_mono {m m' D D' e e' b b' : ℕ} (hm : m ≤ m') (hD : D ≤ D')
    (he : e ≤ e') (hb : b ≤ b') :
    GlueW.CoordsDW.alloc m D e b ≤ GlueW.CoordsDW.alloc m' D' e' b' := by
  unfold GlueW.CoordsDW.alloc; gcongr

/-- `GlueW.CoordsDW.bodyTime` is monotone in `m`, `D`, `e`, `b`. -/
@[gcongr] theorem GlueW.CoordsDW.bodyTime_mono {m m' D D' e e' b b' : ℕ} (hm : m ≤ m') (hD : D ≤ D')
    (he : e ≤ e') (hb : b ≤ b') :
    GlueW.CoordsDW.bodyTime m D e b ≤ GlueW.CoordsDW.bodyTime m' D' e' b' := by
  unfold GlueW.CoordsDW.bodyTime; gcongr

/-- `GlueW.CoordsDW.time` is monotone in `m`, `D`, `e`, `b`. -/
@[gcongr] theorem GlueW.CoordsDW.time_mono {m m' D D' e e' b b' : ℕ} (hm : m ≤ m') (hD : D ≤ D')
    (he : e ≤ e') (hb : b ≤ b') :
    GlueW.CoordsDW.time m D e b ≤ GlueW.CoordsDW.time m' D' e' b' := by
  unfold GlueW.CoordsDW.time; gcongr

/-- `GlueW.CrossW.alloc` is monotone in `n`, `N`, `β`. -/
@[gcongr] theorem GlueW.CrossW.alloc_mono {n n' N N' β β' : ℕ} (hn : n ≤ n') (hN : N ≤ N')
    (hβ : β ≤ β') :
    GlueW.CrossW.alloc n N β ≤ GlueW.CrossW.alloc n' N' β' := by
  unfold GlueW.CrossW.alloc; gcongr

/-- `GlueW.CrossW.time` is monotone in `n`, `N`, `β`. -/
@[gcongr] theorem GlueW.CrossW.time_mono {n n' N N' β β' : ℕ} (hn : n ≤ n') (hN : N ≤ N')
    (hβ : β ≤ β') :
    GlueW.CrossW.time n N β ≤ GlueW.CrossW.time n' N' β' := by
  unfold GlueW.CrossW.time; gcongr

/-- `GlueW.HalvesW.alloc` is monotone in `D`, `m`. -/
@[gcongr] theorem GlueW.HalvesW.alloc_mono {D D' m m' : ℕ} (hD : D ≤ D') (hm : m ≤ m') :
    GlueW.HalvesW.alloc D m ≤ GlueW.HalvesW.alloc D' m' := by
  unfold GlueW.HalvesW.alloc; gcongr

/-- `GlueW.bitsC` is monotone in `m`, `D`, `b`. -/
@[gcongr] theorem GlueW.bitsC_mono {m m' D D' b b' : ℕ} (hm : m ≤ m') (hD : D ≤ D') (hb : b ≤ b') :
    GlueW.bitsC m D b ≤ GlueW.bitsC m' D' b' := by
  unfold GlueW.bitsC; gcongr

/-- `GlueW.DescW.prepAlloc` is monotone in `n`, `n'`, `d₁`, `d₂`, `e`, `bS`, `βr`. -/
@[gcongr] theorem GlueW.DescW.prepAlloc_mono {n n₂ n' n'₂ d₁ d₁₂ d₂ d₂₂ e e₂ bS bS₂ βr βr₂ : ℕ}
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hd₁ : d₁ ≤ d₁₂) (hd₂ : d₂ ≤ d₂₂) (he : e ≤ e₂) (hbS : bS ≤ bS₂)
    (hβr : βr ≤ βr₂) :
    GlueW.DescW.prepAlloc n n' d₁ d₂ e bS βr ≤ GlueW.DescW.prepAlloc n₂ n'₂ d₁₂ d₂₂ e₂ bS₂ βr₂ := by
  unfold GlueW.DescW.prepAlloc; gcongr

/-- `GlueW.DescW.bitsT` is monotone in `D`, `βs`, `βh`. -/
@[gcongr] theorem GlueW.DescW.bitsT_mono {D D' βs βs' βh βh' : ℕ} (hD : D ≤ D') (hβs : βs ≤ βs')
    (hβh : βh ≤ βh') :
    GlueW.DescW.bitsT D βs βh ≤ GlueW.DescW.bitsT D' βs' βh' := by
  unfold GlueW.DescW.bitsT; gcongr

/-- `GlueW.DescW.bitsD` is monotone in `n`, `D`, `bS`, `βs`, `βh`. -/
@[gcongr] theorem GlueW.DescW.bitsD_mono {n n' D D' bS bS' βs βs' βh βh' : ℕ} (hn : n ≤ n')
    (hD : D ≤ D') (hbS : bS ≤ bS') (hβs : βs ≤ βs') (hβh : βh ≤ βh') :
    GlueW.DescW.bitsD n D bS βs βh ≤ GlueW.DescW.bitsD n' D' bS' βs' βh' := by
  unfold GlueW.DescW.bitsD; gcongr

/-- `GlueW.DescW.bitsR` is monotone in `n`, `D`, `bS`, `βs`, `βh`. -/
@[gcongr] theorem GlueW.DescW.bitsR_mono {n n' D D' bS bS' βs βs' βh βh' : ℕ} (hn : n ≤ n')
    (hD : D ≤ D') (hbS : bS ≤ bS') (hβs : βs ≤ βs') (hβh : βh ≤ βh') :
    GlueW.DescW.bitsR n D bS βs βh ≤ GlueW.DescW.bitsR n' D' bS' βs' βh' := by
  unfold GlueW.DescW.bitsR; gcongr

/-- `GlueW.DescW.genAlloc` is monotone in `n`, `D`, `e`, `m`, `bS`, `βs`, `βh`. -/
@[gcongr] theorem GlueW.DescW.genAlloc_mono {n n' D D' e e' m m' bS bS' βs βs' βh βh' : ℕ}
    (hn : n ≤ n') (hD : D ≤ D') (he : e ≤ e') (hm : m ≤ m') (hbS : bS ≤ bS') (hβs : βs ≤ βs')
    (hβh : βh ≤ βh') :
    GlueW.DescW.genAlloc n D e m bS βs βh ≤ GlueW.DescW.genAlloc n' D' e' m' bS' βs' βh' := by
  unfold GlueW.DescW.genAlloc; gcongr

/-- `GlueW.DescW.alloc` is monotone in `n`, `n'`, `d₁`, `d₂`, `e`, `m`, `bS`, `βr`, `βs`, `βh`. -/
@[gcongr] theorem GlueW.DescW.alloc_mono
    {n n₂ n' n'₂ d₁ d₁₂ d₂ d₂₂ e e₂ m m₂ bS bS₂ βr βr₂ βs βs₂ βh βh₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hd₁ : d₁ ≤ d₁₂) (hd₂ : d₂ ≤ d₂₂) (he : e ≤ e₂) (hm : m ≤ m₂) (hbS : bS ≤ bS₂)
    (hβr : βr ≤ βr₂) (hβs : βs ≤ βs₂) (hβh : βh ≤ βh₂) :
    GlueW.DescW.alloc n n' d₁ d₂ e m bS βr βs βh ≤
      GlueW.DescW.alloc n₂ n'₂ d₁₂ d₂₂ e₂ m₂ bS₂ βr₂ βs₂ βh₂ := by
  unfold GlueW.DescW.alloc; gcongr

/-- `GlueW.HalvesW.time` is monotone in `D`, `m`. -/
@[gcongr] theorem GlueW.HalvesW.time_mono {D D' m m' : ℕ} (hD : D ≤ D') (hm : m ≤ m') :
    GlueW.HalvesW.time D m ≤ GlueW.HalvesW.time D' m' := by
  unfold GlueW.HalvesW.time; gcongr

/-- `GlueW.DescW.genTime` is monotone in `n`, `D`, `e`, `m`, `bS`, `βs`, `βh`. -/
@[gcongr] theorem GlueW.DescW.genTime_mono {n n' D D' e e' m m' bS bS' βs βs' βh βh' : ℕ}
    (hn : n ≤ n') (hD : D ≤ D') (he : e ≤ e') (hm : m ≤ m') (hbS : bS ≤ bS') (hβs : βs ≤ βs')
    (hβh : βh ≤ βh') :
    GlueW.DescW.genTime n D e m bS βs βh ≤ GlueW.DescW.genTime n' D' e' m' bS' βs' βh' := by
  unfold GlueW.DescW.genTime; gcongr

/-- `GlueW.DescW.prepTime` is monotone in `n`, `n'`, `d₁`, `d₂`, `e`, `bS`, `βr`. -/
@[gcongr] theorem GlueW.DescW.prepTime_mono {n n₂ n' n'₂ d₁ d₁₂ d₂ d₂₂ e e₂ bS bS₂ βr βr₂ : ℕ}
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hd₁ : d₁ ≤ d₁₂) (hd₂ : d₂ ≤ d₂₂) (he : e ≤ e₂) (hbS : bS ≤ bS₂)
    (hβr : βr ≤ βr₂) :
    GlueW.DescW.prepTime n n' d₁ d₂ e bS βr ≤ GlueW.DescW.prepTime n₂ n'₂ d₁₂ d₂₂ e₂ bS₂ βr₂ := by
  unfold GlueW.DescW.prepTime; gcongr

/-- `GlueW.DescW.time` is monotone in `n`, `n'`, `d₁`, `d₂`, `e`, `m`, `bS`, `βr`, `βs`, `βh`. -/
@[gcongr] theorem GlueW.DescW.time_mono
    {n n₂ n' n'₂ d₁ d₁₂ d₂ d₂₂ e e₂ m m₂ bS bS₂ βr βr₂ βs βs₂ βh βh₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hd₁ : d₁ ≤ d₁₂) (hd₂ : d₂ ≤ d₂₂) (he : e ≤ e₂) (hm : m ≤ m₂) (hbS : bS ≤ bS₂)
    (hβr : βr ≤ βr₂) (hβs : βs ≤ βs₂) (hβh : βh ≤ βh₂) :
    GlueW.DescW.time n n' d₁ d₂ e m bS βr βs βh ≤
      GlueW.DescW.time n₂ n'₂ d₁₂ d₂₂ e₂ m₂ bS₂ βr₂ βs₂ βh₂ := by
  unfold GlueW.DescW.time; gcongr

/-- `GlueW.ExtGramW.alloc` is monotone in `n`. -/
@[gcongr] theorem GlueW.ExtGramW.alloc_mono {n n' : ℕ} (hn : n ≤ n') :
    GlueW.ExtGramW.alloc n ≤ GlueW.ExtGramW.alloc n' := by
  unfold GlueW.ExtGramW.alloc; gcongr

/-- `GlueW.ExtGramW.time` is monotone in `n`. -/
@[gcongr] theorem GlueW.ExtGramW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    GlueW.ExtGramW.time n ≤ GlueW.ExtGramW.time n' := by
  unfold GlueW.ExtGramW.time; gcongr

/-- `GlueW.ExtVecW.alloc` is monotone in `n`. -/
@[gcongr] theorem GlueW.ExtVecW.alloc_mono {n n' : ℕ} (hn : n ≤ n') :
    GlueW.ExtVecW.alloc n ≤ GlueW.ExtVecW.alloc n' := by
  unfold GlueW.ExtVecW.alloc; gcongr

/-- `GlueW.ExtListW.alloc` is monotone in `d`, `n`. -/
@[gcongr] theorem GlueW.ExtListW.alloc_mono {d d' n n' : ℕ} (hd : d ≤ d') (hn : n ≤ n') :
    GlueW.ExtListW.alloc d n ≤ GlueW.ExtListW.alloc d' n' := by
  unfold GlueW.ExtListW.alloc; gcongr

/-- `GlueW.ExtVecW.time` is monotone in `n`. -/
@[gcongr] theorem GlueW.ExtVecW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    GlueW.ExtVecW.time n ≤ GlueW.ExtVecW.time n' := by
  unfold GlueW.ExtVecW.time; gcongr

/-- `GlueW.ExtListW.time` is monotone in `d`, `n`. -/
@[gcongr] theorem GlueW.ExtListW.time_mono {d d' n n' : ℕ} (hd : d ≤ d') (hn : n ≤ n') :
    GlueW.ExtListW.time d n ≤ GlueW.ExtListW.time d' n' := by
  unfold GlueW.ExtListW.time; gcongr

/-- `GlueW.RecordsW.alloc` is monotone in `N`. -/
@[gcongr] theorem GlueW.RecordsW.alloc_mono {N N' : ℕ} (hN : N ≤ N') :
    GlueW.RecordsW.alloc N ≤ GlueW.RecordsW.alloc N' := by
  unfold GlueW.RecordsW.alloc; gcongr

/-- `GlueW.FrontW.allocB` is monotone in `n`, `n'`, `N₁`, `N₂`, `β`. -/
@[gcongr] theorem GlueW.FrontW.allocB_mono {n n₂ n' n'₂ N₁ N₁₂ N₂ N₂₂ β β₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hN₁ : N₁ ≤ N₁₂) (hN₂ : N₂ ≤ N₂₂) (hβ : β ≤ β₂) :
    GlueW.FrontW.allocB n n' N₁ N₂ β ≤ GlueW.FrontW.allocB n₂ n'₂ N₁₂ N₂₂ β₂ := by
  unfold GlueW.FrontW.allocB; gcongr

/-- `GlueW.FrontW.alloc` is monotone in `n`, `n'`, `a₁`, `a₂`, `a₁'`, `a₂'`, `d₁`, `d₂`, `m₁`, `m₂`,
`β`. -/
@[gcongr] theorem GlueW.FrontW.alloc_mono
    {n n₂ n' n'₂ a₁ a₁₂ a₂ a₂₂ a₁' a₁'₂ a₂' a₂'₂ d₁ d₁₂ d₂ d₂₂ m₁ m₁₂ m₂ m₂₂ β β₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (ha₁ : a₁ ≤ a₁₂) (ha₂ : a₂ ≤ a₂₂) (ha₁' : a₁' ≤ a₁'₂) (ha₂' : a₂' ≤ a₂'₂)
    (hd₁ : d₁ ≤ d₁₂) (hd₂ : d₂ ≤ d₂₂) (hm₁ : m₁ ≤ m₁₂) (hm₂ : m₂ ≤ m₂₂) (hβ : β ≤ β₂) :
    GlueW.FrontW.alloc n n' a₁ a₂ a₁' a₂' d₁ d₂ m₁ m₂ β ≤
      GlueW.FrontW.alloc n₂ n'₂ a₁₂ a₂₂ a₁'₂ a₂'₂ d₁₂ d₂₂ m₁₂ m₂₂ β₂ := by
  unfold GlueW.FrontW.alloc; gcongr

/-- `GlueW.IdxOfW.time` is monotone in `L`, `β`. -/
@[gcongr] theorem GlueW.IdxOfW.time_mono {L L' β β' : ℕ} (hL : L ≤ L') (hβ : β ≤ β') :
    GlueW.IdxOfW.time L β ≤ GlueW.IdxOfW.time L' β' := by
  unfold GlueW.IdxOfW.time; gcongr

/-- `GlueW.RecordsW.time` is monotone in `N`, `L`, `β`. -/
@[gcongr] theorem GlueW.RecordsW.time_mono {N N' L L' β β' : ℕ} (hN : N ≤ N') (hL : L ≤ L')
    (hβ : β ≤ β') :
    GlueW.RecordsW.time N L β ≤ GlueW.RecordsW.time N' L' β' := by
  unfold GlueW.RecordsW.time; gcongr

/-- `GlueW.FrontW.timeB` is monotone in `n`, `n'`, `N₁`, `N₂`, `β`, `βv`. -/
@[gcongr] theorem GlueW.FrontW.timeB_mono {n n₂ n' n'₂ N₁ N₁₂ N₂ N₂₂ β β₂ βv βv₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hN₁ : N₁ ≤ N₁₂) (hN₂ : N₂ ≤ N₂₂) (hβ : β ≤ β₂) (hβv : βv ≤ βv₂) :
    GlueW.FrontW.timeB n n' N₁ N₂ β βv ≤ GlueW.FrontW.timeB n₂ n'₂ N₁₂ N₂₂ β₂ βv₂ := by
  unfold GlueW.FrontW.timeB; gcongr

/-- `GlueW.FrontW.time` is monotone in `n`, `n'`, `a₁`, `a₂`, `a₁'`, `a₂'`, `d₁`, `d₂`, `m₁`, `m₂`,
`β`, `βv`. -/
@[gcongr] theorem GlueW.FrontW.time_mono
    {n n₂ n' n'₂ a₁ a₁₂ a₂ a₂₂ a₁' a₁'₂ a₂' a₂'₂ d₁ d₁₂ d₂ d₂₂ m₁ m₁₂ m₂ m₂₂ β β₂ βv βv₂ : ℕ}
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (ha₁ : a₁ ≤ a₁₂) (ha₂ : a₂ ≤ a₂₂) (ha₁' : a₁' ≤ a₁'₂)
    (ha₂' : a₂' ≤ a₂'₂) (hd₁ : d₁ ≤ d₁₂) (hd₂ : d₂ ≤ d₂₂) (hm₁ : m₁ ≤ m₁₂) (hm₂ : m₂ ≤ m₂₂)
    (hβ : β ≤ β₂) (hβv : βv ≤ βv₂) :
    GlueW.FrontW.time n n' a₁ a₂ a₁' a₂' d₁ d₂ m₁ m₂ β βv ≤
      GlueW.FrontW.time n₂ n'₂ a₁₂ a₂₂ a₁'₂ a₂'₂ d₁₂ d₂₂ m₁₂ m₂₂ β₂ βv₂ := by
  unfold GlueW.FrontW.time; gcongr

-- `GlueW.GlueFoldW.allocUpTo`: an existing lemma of the `gcongr` form.
attribute [gcongr] GlueW.GlueFoldW.allocUpTo_mono

/-- `GlueW.GlueFoldW.restTime K w G G' P P' C j i` (the instruction bound of `j` iterations of the
gluing fold, from piece `i` on) is monotone in the number `j` of iterations, by induction. The word
size `w` (it enters through the point-filter bound `K.P.time w`) and the start index `i` (the cost
of a piece depends on its data, and is `0` past the last piece) are fixed. -/
@[gcongr] theorem GlueW.GlueFoldW.restTime_mono {PF : Algorithm.PointFilter}
    {MO : Algorithm.MembershipOracle} {HO : Algorithm.SquareHNFOracle}
    {K : GlueW.GlueCodes PF MO HO} {w n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {k : ℕ} {P : Fin k → List (Algorithm.Vec n)}
    {P' : Fin k → List (Algorithm.Vec n')} {C : Fin k → Option (Algorithm.CosetF n n')}
    {i j j' : ℕ} (hj : j ≤ j') :
    GlueW.GlueFoldW.restTime K w G G' P P' C j i ≤
      GlueW.GlueFoldW.restTime K w G G' P P' C j' i := by
  have step : ∀ j i, GlueW.GlueFoldW.restTime K w G G' P P' C j i ≤
      GlueW.GlueFoldW.restTime K w G G' P P' C (j + 1) i := by
    intro j
    induction j with
    | zero => intro i; simp only [GlueW.GlueFoldW.restTime]; omega
    | succ j ih =>
      intro i
      have := ih (i + 1)
      simp only [GlueW.GlueFoldW.restTime] at this ⊢
      omega
  exact monotone_nat_of_le_succ (f := fun j => GlueW.GlueFoldW.restTime K w G G' P P' C j i)
    (fun j => step j i) hj

/-! ### `WordRAM/Machine/ShellCo.lean` -/

/-- `ShellCoW.SingletonsW.alloc` is monotone in `A`. -/
@[gcongr] theorem ShellCoW.SingletonsW.alloc_mono {A A' : ℕ} (hA : A ≤ A') :
    ShellCoW.SingletonsW.alloc A ≤ ShellCoW.SingletonsW.alloc A' := by
  unfold ShellCoW.SingletonsW.alloc; gcongr

/-- `ShellCoW.SingletonsW.time` is monotone in `A`. -/
@[gcongr] theorem ShellCoW.SingletonsW.time_mono {A A' : ℕ} (hA : A ≤ A') :
    ShellCoW.SingletonsW.time A ≤ ShellCoW.SingletonsW.time A' := by
  unfold ShellCoW.SingletonsW.time; gcongr

/-- `ShellCoW.branchCost` is monotone in `D`. -/
@[gcongr] theorem ShellCoW.branchCost_mono {n n' : ℕ} {SO : Algorithm.ShrunkSubspaceOracle}
    {CS : ShrunkSubspaceCode SO} {O : Algorithm.SquareHNFOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {X : List (Algorithm.Vec n)} {X' : List (Algorithm.Vec n')}
    {ρ ρ' : ℚ} {D D₂ : ℕ} (hD : D ≤ D₂) :
    ShellCoW.branchCost CS O G G' X X' ρ ρ' D ≤ ShellCoW.branchCost CS O G G' X X' ρ ρ' D₂ := by
  unfold ShellCoW.branchCost; gcongr

/-- `ShellCoW.singCost` is monotone in `A`. -/
@[gcongr] theorem ShellCoW.singCost_mono {A A' : ℕ} (hA : A ≤ A') :
    ShellCoW.singCost A ≤ ShellCoW.singCost A' := by
  unfold ShellCoW.singCost; gcongr

/-! ### `WordRAM/Machine/Step5Co.lean` -/

/-- `Step5CoW.ConcatW.alloc` is monotone in `na`, `nb`. -/
@[gcongr] theorem Step5CoW.ConcatW.alloc_mono {na na' nb nb' : ℕ} (hna : na ≤ na')
    (hnb : nb ≤ nb') :
    Step5CoW.ConcatW.alloc na nb ≤ Step5CoW.ConcatW.alloc na' nb' := by
  unfold Step5CoW.ConcatW.alloc; gcongr

/-- `Step5CoW.ConcatW.time` is monotone in `na`, `nb`. -/
@[gcongr] theorem Step5CoW.ConcatW.time_mono {na na' nb nb' : ℕ} (hna : na ≤ na') (hnb : nb ≤ nb') :
    Step5CoW.ConcatW.time na nb ≤ Step5CoW.ConcatW.time na' nb' := by
  unfold Step5CoW.ConcatW.time; gcongr

/-- `Step5CoW.RankW.alloc` is monotone in `n`, `N`, `β`. -/
@[gcongr] theorem Step5CoW.RankW.alloc_mono {n n' N N' β β' : ℕ} (hn : n ≤ n') (hN : N ≤ N')
    (hβ : β ≤ β') :
    Step5CoW.RankW.alloc n N β ≤ Step5CoW.RankW.alloc n' N' β' := by
  unfold Step5CoW.RankW.alloc; gcongr

/-- `Step5CoW.GreedyW.lenB` is monotone in `A`. -/
@[gcongr] theorem Step5CoW.GreedyW.lenB_mono {A A' : ℕ} (hA : A ≤ A') :
    Step5CoW.GreedyW.lenB A ≤ Step5CoW.GreedyW.lenB A' := by
  unfold Step5CoW.GreedyW.lenB; gcongr

/-- `Step5CoW.GreedyW.candAlloc` is monotone in `n`, `A`, `β`, `L`. -/
@[gcongr] theorem Step5CoW.GreedyW.candAlloc_mono {n n' A A' β β' L L' : ℕ} (hn : n ≤ n')
    (hA : A ≤ A') (hβ : β ≤ β') (hL : L ≤ L') :
    Step5CoW.GreedyW.candAlloc n A β L ≤ Step5CoW.GreedyW.candAlloc n' A' β' L' := by
  unfold Step5CoW.GreedyW.candAlloc; gcongr

/-- `Step5CoW.VSnocW.alloc` is monotone in `na`. -/
@[gcongr] theorem Step5CoW.VSnocW.alloc_mono {na na' : ℕ} (hna : na ≤ na') :
    Step5CoW.VSnocW.alloc na ≤ Step5CoW.VSnocW.alloc na' := by
  unfold Step5CoW.VSnocW.alloc; gcongr

/-- `Step5CoW.ISnocW.alloc` is monotone in `na`. -/
@[gcongr] theorem Step5CoW.ISnocW.alloc_mono {na na' : ℕ} (hna : na ≤ na') :
    Step5CoW.ISnocW.alloc na ≤ Step5CoW.ISnocW.alloc na' := by
  unfold Step5CoW.ISnocW.alloc; gcongr

/-- `Step5CoW.GreedyW.appendAlloc` is monotone in `k`. -/
@[gcongr] theorem Step5CoW.GreedyW.appendAlloc_mono {k k' : ℕ} (hk : k ≤ k') :
    Step5CoW.GreedyW.appendAlloc k ≤ Step5CoW.GreedyW.appendAlloc k' := by
  unfold Step5CoW.GreedyW.appendAlloc; gcongr

/-- `Step5CoW.GreedyW.roundAlloc` is monotone in `n`, `A`, `β`, `L`. -/
@[gcongr] theorem Step5CoW.GreedyW.roundAlloc_mono {n n' A A' β β' L L' : ℕ} (hn : n ≤ n')
    (hA : A ≤ A') (hβ : β ≤ β') (hL : L ≤ L') :
    Step5CoW.GreedyW.roundAlloc n A β L ≤ Step5CoW.GreedyW.roundAlloc n' A' β' L' := by
  unfold Step5CoW.GreedyW.roundAlloc; gcongr

/-- `Step5CoW.GreedyW.alloc` is monotone in `n`, `A`, `β`, `L`. -/
@[gcongr] theorem Step5CoW.GreedyW.alloc_mono {n n' A A' β β' L L' : ℕ} (hn : n ≤ n') (hA : A ≤ A')
    (hβ : β ≤ β') (hL : L ≤ L') :
    Step5CoW.GreedyW.alloc n A β L ≤ Step5CoW.GreedyW.alloc n' A' β' L' := by
  unfold Step5CoW.GreedyW.alloc; gcongr

/-- `Step5CoW.VSnocW.time` is monotone in `na`. -/
@[gcongr] theorem Step5CoW.VSnocW.time_mono {na na' : ℕ} (hna : na ≤ na') :
    Step5CoW.VSnocW.time na ≤ Step5CoW.VSnocW.time na' := by
  unfold Step5CoW.VSnocW.time; gcongr

/-- `Step5CoW.ISnocW.time` is monotone in `na`. -/
@[gcongr] theorem Step5CoW.ISnocW.time_mono {na na' : ℕ} (hna : na ≤ na') :
    Step5CoW.ISnocW.time na ≤ Step5CoW.ISnocW.time na' := by
  unfold Step5CoW.ISnocW.time; gcongr

/-- `Step5CoW.GreedyW.appendTime` is monotone in `k`. -/
@[gcongr] theorem Step5CoW.GreedyW.appendTime_mono {k k' : ℕ} (hk : k ≤ k') :
    Step5CoW.GreedyW.appendTime k ≤ Step5CoW.GreedyW.appendTime k' := by
  unfold Step5CoW.GreedyW.appendTime; gcongr

/-- `Step5CoW.RankW.time` is monotone in `n`, `N`, `β`. -/
@[gcongr] theorem Step5CoW.RankW.time_mono {n n' N N' β β' : ℕ} (hn : n ≤ n') (hN : N ≤ N')
    (hβ : β ≤ β') :
    Step5CoW.RankW.time n N β ≤ Step5CoW.RankW.time n' N' β' := by
  unfold Step5CoW.RankW.time; gcongr

/-- `Step5CoW.GreedyW.candTime` is monotone in `n`, `A`, `β`, `L`. -/
@[gcongr] theorem Step5CoW.GreedyW.candTime_mono {n n' A A' β β' L L' : ℕ} (hn : n ≤ n')
    (hA : A ≤ A') (hβ : β ≤ β') (hL : L ≤ L') :
    Step5CoW.GreedyW.candTime n A β L ≤ Step5CoW.GreedyW.candTime n' A' β' L' := by
  unfold Step5CoW.GreedyW.candTime; gcongr

/-- `Step5CoW.GreedyW.roundTime` is monotone in `n`, `A`, `β`, `L`. -/
@[gcongr] theorem Step5CoW.GreedyW.roundTime_mono {n n' A A' β β' L L' : ℕ} (hn : n ≤ n')
    (hA : A ≤ A') (hβ : β ≤ β') (hL : L ≤ L') :
    Step5CoW.GreedyW.roundTime n A β L ≤ Step5CoW.GreedyW.roundTime n' A' β' L' := by
  unfold Step5CoW.GreedyW.roundTime; gcongr

/-- `Step5CoW.GreedyW.time` is monotone in `n`, `A`, `β`, `L`. -/
@[gcongr] theorem Step5CoW.GreedyW.time_mono {n n' A A' β β' L L' : ℕ} (hn : n ≤ n') (hA : A ≤ A')
    (hβ : β ≤ β') (hL : L ≤ L') :
    Step5CoW.GreedyW.time n A β L ≤ Step5CoW.GreedyW.time n' A' β' L' := by
  unfold Step5CoW.GreedyW.time; gcongr

/-- `Step5CoW.IdxOfW.alloc` is monotone in `nz`. -/
@[gcongr] theorem Step5CoW.IdxOfW.alloc_mono {nz nz' : ℕ} (hnz : nz ≤ nz') :
    Step5CoW.IdxOfW.alloc nz ≤ Step5CoW.IdxOfW.alloc nz' := by
  unfold Step5CoW.IdxOfW.alloc; gcongr

/-- `Step5CoW.IdxOfW.time` is monotone in `nz`, `nx`. -/
@[gcongr] theorem Step5CoW.IdxOfW.time_mono {nz nz' nx nx' : ℕ} (hnz : nz ≤ nz') (hnx : nx ≤ nx') :
    Step5CoW.IdxOfW.time nz nx ≤ Step5CoW.IdxOfW.time nz' nx' := by
  unfold Step5CoW.IdxOfW.time; gcongr

/-- `Step5CoW.SideW.cL` is monotone in `n`, `β`. -/
@[gcongr] theorem Step5CoW.SideW.cL_mono {n n' β β' : ℕ} (hn : n ≤ n') (hβ : β ≤ β') :
    Step5CoW.SideW.cL n β ≤ Step5CoW.SideW.cL n' β' := by
  unfold Step5CoW.SideW.cL; gcongr

/-- `Step5CoW.SideW.alloc` is monotone in `n`, `A`, `β`. -/
@[gcongr] theorem Step5CoW.SideW.alloc_mono {n n' A A' β β' : ℕ} (hn : n ≤ n') (hA : A ≤ A')
    (hβ : β ≤ β') :
    Step5CoW.SideW.alloc n A β ≤ Step5CoW.SideW.alloc n' A' β' := by
  unfold Step5CoW.SideW.alloc; gcongr

/-- `Step5CoW.SideW.time` is monotone in `n`, `A`, `β`. -/
@[gcongr] theorem Step5CoW.SideW.time_mono {n n' A A' β β' : ℕ} (hn : n ≤ n') (hA : A ≤ A')
    (hβ : β ≤ β') :
    Step5CoW.SideW.time n A β ≤ Step5CoW.SideW.time n' A' β' := by
  unfold Step5CoW.SideW.time; gcongr

/-! ### `WordRAM/Machine/Step5Triples.lean` -/

/-- `Step5TriplesW.cL` is monotone in `n`, `n'`, `β`. -/
@[gcongr] theorem Step5TriplesW.cL_mono {n n₂ n' n'₂ β β₂ : ℕ} (hn : n ≤ n₂) (hn' : n' ≤ n'₂)
    (hβ : β ≤ β₂) :
    Step5TriplesW.cL n n' β ≤ Step5TriplesW.cL n₂ n'₂ β₂ := by
  unfold Step5TriplesW.cL; gcongr

/-- `Step5TriplesW.cbF` is monotone in `n`, `A`, `β`. -/
@[gcongr] theorem Step5TriplesW.cbF_mono {n n' A A' β β' : ℕ} (hn : n ≤ n') (hA : A ≤ A')
    (hβ : β ≤ β') :
    Step5TriplesW.cbF n A β ≤ Step5TriplesW.cbF n' A' β' := by
  unfold Step5TriplesW.cbF; gcongr

/-- `Step5TriplesW.cdF` is monotone in `n`, `A`, `β`. -/
@[gcongr] theorem Step5TriplesW.cdF_mono {n n' A A' β β' : ℕ} (hn : n ≤ n') (hA : A ≤ A')
    (hβ : β ≤ β') :
    Step5TriplesW.cdF n A β ≤ Step5TriplesW.cdF n' A' β' := by
  unfold Step5TriplesW.cdF; gcongr

/-- `Step5TriplesW.levelsAlloc` is monotone in `A`, `A'`, `β`, `L`. -/
@[gcongr] theorem Step5TriplesW.levelsAlloc_mono {A A₂ A' A'₂ β β₂ L L₂ : ℕ} (hA : A ≤ A₂)
    (hA' : A' ≤ A'₂) (hβ : β ≤ β₂) (hL : L ≤ L₂) :
    Step5TriplesW.levelsAlloc A A' β L ≤ Step5TriplesW.levelsAlloc A₂ A'₂ β₂ L₂ := by
  unfold Step5TriplesW.levelsAlloc; gcongr

/-- `Step5TriplesW.frontAlloc` is monotone in `n`, `n'`, `A`, `A'`, `β`. -/
@[gcongr] theorem Step5TriplesW.frontAlloc_mono {n n₂ n' n'₂ A A₂ A' A'₂ β β₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hA' : A' ≤ A'₂) (hβ : β ≤ β₂) :
    Step5TriplesW.frontAlloc n n' A A' β ≤ Step5TriplesW.frontAlloc n₂ n'₂ A₂ A'₂ β₂ := by
  unfold Step5TriplesW.frontAlloc; gcongr

/-- `Step5TriplesW.levelsTime` is monotone in `n`, `n'`, `A`, `A'`, `β`, `L`. -/
@[gcongr] theorem Step5TriplesW.levelsTime_mono {n n₂ n' n'₂ A A₂ A' A'₂ β β₂ L L₂ : ℕ}
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hA' : A' ≤ A'₂) (hβ : β ≤ β₂) (hL : L ≤ L₂) :
    Step5TriplesW.levelsTime n n' A A' β L ≤ Step5TriplesW.levelsTime n₂ n'₂ A₂ A'₂ β₂ L₂ := by
  unfold Step5TriplesW.levelsTime; gcongr

/-- `Step5TriplesW.testTime` is monotone in `n`, `n'`, `A`, `A'`, `β`. -/
@[gcongr] theorem Step5TriplesW.testTime_mono {n n₂ n' n'₂ A A₂ A' A'₂ β β₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hA' : A' ≤ A'₂) (hβ : β ≤ β₂) :
    Step5TriplesW.testTime n n' A A' β ≤ Step5TriplesW.testTime n₂ n'₂ A₂ A'₂ β₂ := by
  unfold Step5TriplesW.testTime; gcongr

/-- `Step5TriplesW.frontTime` is monotone in `n`, `n'`, `A`, `A'`, `β`. -/
@[gcongr] theorem Step5TriplesW.frontTime_mono {n n₂ n' n'₂ A A₂ A' A'₂ β β₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hA' : A' ≤ A'₂) (hβ : β ≤ β₂) :
    Step5TriplesW.frontTime n n' A A' β ≤ Step5TriplesW.frontTime n₂ n'₂ A₂ A'₂ β₂ := by
  unfold Step5TriplesW.frontTime; gcongr

/-- `Step5TriplesW.rhoAlloc` is monotone in `n`, `n'`, `A`, `A'`, `β`. -/
@[gcongr] theorem Step5TriplesW.rhoAlloc_mono {n n₂ n' n'₂ A A₂ A' A'₂ β β₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hA' : A' ≤ A'₂) (hβ : β ≤ β₂) :
    Step5TriplesW.rhoAlloc n n' A A' β ≤ Step5TriplesW.rhoAlloc n₂ n'₂ A₂ A'₂ β₂ := by
  unfold Step5TriplesW.rhoAlloc; gcongr

/-- `Step5TriplesW.tripleAlloc` is monotone in `n`, `n'`, `A`, `A'`, `β`. -/
@[gcongr] theorem Step5TriplesW.tripleAlloc_mono {n n₂ n' n'₂ A A₂ A' A'₂ β β₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hA' : A' ≤ A'₂) (hβ : β ≤ β₂) :
    Step5TriplesW.tripleAlloc n n' A A' β ≤ Step5TriplesW.tripleAlloc n₂ n'₂ A₂ A'₂ β₂ := by
  unfold Step5TriplesW.tripleAlloc; gcongr

/-- `Step5TriplesW.pairAlloc` is monotone in `n`, `n'`, `A`, `A'`, `β`. -/
@[gcongr] theorem Step5TriplesW.pairAlloc_mono {n n₂ n' n'₂ A A₂ A' A'₂ β β₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hA' : A' ≤ A'₂) (hβ : β ≤ β₂) :
    Step5TriplesW.pairAlloc n n' A A' β ≤ Step5TriplesW.pairAlloc n₂ n'₂ A₂ A'₂ β₂ := by
  unfold Step5TriplesW.pairAlloc; gcongr

/-- `Step5TriplesW.rhoTime` is monotone in `n`, `n'`, `A`, `A'`, `β`. -/
@[gcongr] theorem Step5TriplesW.rhoTime_mono {n n₂ n' n'₂ A A₂ A' A'₂ β β₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hA' : A' ≤ A'₂) (hβ : β ≤ β₂) :
    Step5TriplesW.rhoTime n n' A A' β ≤ Step5TriplesW.rhoTime n₂ n'₂ A₂ A'₂ β₂ := by
  unfold Step5TriplesW.rhoTime; gcongr

/-- `Step5TriplesW.tripleTime` is monotone in `n`, `n'`, `A`, `A'`, `β`. -/
@[gcongr] theorem Step5TriplesW.tripleTime_mono {n n₂ n' n'₂ A A₂ A' A'₂ β β₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hA' : A' ≤ A'₂) (hβ : β ≤ β₂) :
    Step5TriplesW.tripleTime n n' A A' β ≤ Step5TriplesW.tripleTime n₂ n'₂ A₂ A'₂ β₂ := by
  unfold Step5TriplesW.tripleTime; gcongr

/-- `Step5TriplesW.pairTime` is monotone in `n`, `n'`, `A`, `A'`, `β`. -/
@[gcongr] theorem Step5TriplesW.pairTime_mono {n n₂ n' n'₂ A A₂ A' A'₂ β β₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hA : A ≤ A₂) (hA' : A' ≤ A'₂) (hβ : β ≤ β₂) :
    Step5TriplesW.pairTime n n' A A' β ≤ Step5TriplesW.pairTime n₂ n'₂ A₂ A'₂ β₂ := by
  unfold Step5TriplesW.pairTime; gcongr

/-- `Step5TriplesW.time` is monotone in `w`. -/
@[gcongr] theorem Step5TriplesW.time_mono {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Algorithm.Step5CoFrame n n'} {w w₂ : ℕ} (_hw : w ≤ w₂) :
    Step5TriplesW.time G G' w fr ≤ Step5TriplesW.time G G' w₂ fr := by
  unfold Step5TriplesW.time; gcongr

/-! ### `WordRAM/Machine/Step5Tuples.lean` -/

/-- `Step5TuplesW.CanonW.innerTime` is monotone in `k`, `ℓ`. -/
@[gcongr] theorem Step5TuplesW.CanonW.innerTime_mono {k k' ℓ ℓ' : ℕ} (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') :
    Step5TuplesW.CanonW.innerTime k ℓ ≤ Step5TuplesW.CanonW.innerTime k' ℓ' := by
  unfold Step5TuplesW.CanonW.innerTime; gcongr

/-- `Step5TuplesW.CanonW.time` is monotone in `k`, `N`, `ℓ`. -/
@[gcongr] theorem Step5TuplesW.CanonW.time_mono {k k' N N' ℓ ℓ' : ℕ} (hk : k ≤ k') (hN : N ≤ N')
    (hℓ : ℓ ≤ ℓ') :
    Step5TuplesW.CanonW.time k N ℓ ≤ Step5TuplesW.CanonW.time k' N' ℓ' := by
  unfold Step5TuplesW.CanonW.time; gcongr

/-- `Step5TuplesW.EraseW.time` is monotone in `l`. -/
@[gcongr] theorem Step5TuplesW.EraseW.time_mono {l l' : ℕ} (hl : l ≤ l') :
    Step5TuplesW.EraseW.time l ≤ Step5TuplesW.EraseW.time l' := by
  unfold Step5TuplesW.EraseW.time; gcongr

/-- `Step5TuplesW.DecodeW.time` is monotone in `k`, `N`. -/
@[gcongr] theorem Step5TuplesW.DecodeW.time_mono {k k' N N' : ℕ} (hk : k ≤ k') (hN : N ≤ N') :
    Step5TuplesW.DecodeW.time k N ≤ Step5TuplesW.DecodeW.time k' N' := by
  unfold Step5TuplesW.DecodeW.time; gcongr

/-- `Step5TuplesW.PivRecsW.alloc` is monotone in `ns`, `nk`. -/
@[gcongr] theorem Step5TuplesW.PivRecsW.alloc_mono {ns ns' nk nk' : ℕ} (hns : ns ≤ ns')
    (hnk : nk ≤ nk') :
    Step5TuplesW.PivRecsW.alloc ns nk ≤ Step5TuplesW.PivRecsW.alloc ns' nk' := by
  unfold Step5TuplesW.PivRecsW.alloc; gcongr

/-- `Step5TuplesW.PivRecsW.time` is monotone in `ns`, `nk`. -/
@[gcongr] theorem Step5TuplesW.PivRecsW.time_mono {ns ns' nk nk' : ℕ} (hns : ns ≤ ns')
    (hnk : nk ≤ nk') :
    Step5TuplesW.PivRecsW.time ns nk ≤ Step5TuplesW.PivRecsW.time ns' nk' := by
  unfold Step5TuplesW.PivRecsW.time; gcongr

/-- `Step5TuplesW.RadixW.time` is monotone in `k`. -/
@[gcongr] theorem Step5TuplesW.RadixW.time_mono {k k' : ℕ} (hk : k ≤ k') :
    Step5TuplesW.RadixW.time k ≤ Step5TuplesW.RadixW.time k' := by
  unfold Step5TuplesW.RadixW.time; gcongr

/-- `Step5TuplesW.StarsW.stepGrow` is monotone in `A`, `k`. -/
@[gcongr] theorem Step5TuplesW.StarsW.stepGrow_mono {A A' k k' : ℕ} (hA : A ≤ A') (hk : k ≤ k') :
    Step5TuplesW.StarsW.stepGrow A k ≤ Step5TuplesW.StarsW.stepGrow A' k' := by
  unfold Step5TuplesW.StarsW.stepGrow; gcongr

/-- `Step5TuplesW.StarsW.stepAlloc` is monotone in `A`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem Step5TuplesW.StarsW.stepAlloc_mono {A A' k k' ℓ ℓ' L L' : ℕ} (hA : A ≤ A')
    (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    Step5TuplesW.StarsW.stepAlloc A k ℓ L ≤ Step5TuplesW.StarsW.stepAlloc A' k' ℓ' L' := by
  unfold Step5TuplesW.StarsW.stepAlloc; gcongr

/-- `Step5TuplesW.StarsW.alloc` is monotone in `A`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem Step5TuplesW.StarsW.alloc_mono {A A' k k' ℓ ℓ' L L' : ℕ} (hA : A ≤ A')
    (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    Step5TuplesW.StarsW.alloc A k ℓ L ≤ Step5TuplesW.StarsW.alloc A' k' ℓ' L' := by
  unfold Step5TuplesW.StarsW.alloc; gcongr

/-- `Step5TuplesW.StarsW.bodyTime` is monotone in `n`, `A`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem Step5TuplesW.StarsW.bodyTime_mono {n n' A A' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n')
    (hA : A ≤ A') (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    Step5TuplesW.StarsW.bodyTime n A k ℓ L ≤ Step5TuplesW.StarsW.bodyTime n' A' k' ℓ' L' := by
  unfold Step5TuplesW.StarsW.bodyTime; gcongr

/-- `Step5TuplesW.StarsW.time` is monotone in `n`, `A`, `k`, `ℓ`, `L`. -/
@[gcongr] theorem Step5TuplesW.StarsW.time_mono {n n' A A' k k' ℓ ℓ' L L' : ℕ} (hn : n ≤ n')
    (hA : A ≤ A') (hk : k ≤ k') (hℓ : ℓ ≤ ℓ') (hL : L ≤ L') :
    Step5TuplesW.StarsW.time n A k ℓ L ≤ Step5TuplesW.StarsW.time n' A' k' ℓ' L' := by
  unfold Step5TuplesW.StarsW.time; gcongr

/-! ### `WordRAM/Machine/Step5Tuples2.lean` -/

/-- `Step5TuplesW.TupStepW.frontTime` is monotone in `t`. -/
@[gcongr] theorem Step5TuplesW.TupStepW.frontTime_mono {n n' : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {fr : Algorithm.Step5CoFrame n n'} {t t₂ : ℕ} (ht : t ≤ t₂) :
    Step5TuplesW.TupStepW.frontTime G G' fr t ≤ Step5TuplesW.TupStepW.frontTime G G' fr t₂ := by
  unfold Step5TuplesW.TupStepW.frontTime; gcongr

/-! ### `WordRAM/Machine/Step5Tuples3.lean` -/

/-- `Step5TuplesW.mergeCost` is monotone in `w`. -/
@[gcongr] theorem Step5TuplesW.mergeCost_mono {n n' : ℕ} {PF : Algorithm.PointFilter}
    {MO : Algorithm.MembershipOracle} {O : Algorithm.SquareHNFOracle} {K : GlueW.GlueCodes PF MO O}
    {Cs : List (Algorithm.CosetF n n')} {w w₂ : ℕ} (_hw : w ≤ w₂) :
    Step5TuplesW.mergeCost K w Cs ≤ Step5TuplesW.mergeCost K w₂ Cs := by
  unfold Step5TuplesW.mergeCost; gcongr

/-! ### `WordRAM/Machine/Step5Tuples4.lean` -/

/-- `Step5TuplesW.CSnocW.alloc` is monotone in `na`. -/
@[gcongr] theorem Step5TuplesW.CSnocW.alloc_mono {na na' : ℕ} (hna : na ≤ na') :
    Step5TuplesW.CSnocW.alloc na ≤ Step5TuplesW.CSnocW.alloc na' := by
  unfold Step5TuplesW.CSnocW.alloc; gcongr

/-- `Step5TuplesW.CSnocW.time` is monotone in `na`. -/
@[gcongr] theorem Step5TuplesW.CSnocW.time_mono {na na' : ℕ} (hna : na ≤ na') :
    Step5TuplesW.CSnocW.time na ≤ Step5TuplesW.CSnocW.time na' := by
  unfold Step5TuplesW.CSnocW.time; gcongr

/-! ### `WordRAM/Machine/TopLevel.lean` -/

/-- `TopLevelW.RepTabW.alloc` is monotone in `r`, `d`. -/
@[gcongr] theorem TopLevelW.RepTabW.alloc_mono {r r' d d' : ℕ} (hr : r ≤ r') (hd : d ≤ d') :
    TopLevelW.RepTabW.alloc r d ≤ TopLevelW.RepTabW.alloc r' d' := by
  unfold TopLevelW.RepTabW.alloc; gcongr

/-- `TopLevelW.RepTabW.time` is monotone in `r`, `d`. -/
@[gcongr] theorem TopLevelW.RepTabW.time_mono {r r' d d' : ℕ} (hr : r ≤ r') (hd : d ≤ d') :
    TopLevelW.RepTabW.time r d ≤ TopLevelW.RepTabW.time r' d' := by
  unfold TopLevelW.RepTabW.time; gcongr

/-- `TopLevelW.ToAnswerW.tabTime` is monotone in `n`, `n'`. -/
@[gcongr] theorem TopLevelW.ToAnswerW.tabTime_mono {n n₂ n' n'₂ : ℕ} (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) :
    TopLevelW.ToAnswerW.tabTime n n' ≤ TopLevelW.ToAnswerW.tabTime n₂ n'₂ := by
  unfold TopLevelW.ToAnswerW.tabTime; gcongr

/-- `TopLevelW.UnitBasisW.alloc` is monotone in `n`. -/
@[gcongr] theorem TopLevelW.UnitBasisW.alloc_mono {n n' : ℕ} (hn : n ≤ n') :
    TopLevelW.UnitBasisW.alloc n ≤ TopLevelW.UnitBasisW.alloc n' := by
  unfold TopLevelW.UnitBasisW.alloc; gcongr

/-- `TopLevelW.UnitBasisW.time` is monotone in `n`. -/
@[gcongr] theorem TopLevelW.UnitBasisW.time_mono {n n' : ℕ} (hn : n ≤ n') :
    TopLevelW.UnitBasisW.time n ≤ TopLevelW.UnitBasisW.time n' := by
  unfold TopLevelW.UnitBasisW.time; gcongr

/-! ### `WordRAM/Machine/TopLevel2.lean` -/

/-- `TopLevelW.TopW.preAlloc` is monotone in `gas`. The word size `w` is fixed: it enters only
through abstract instruction bounds of the codes (via `MachineDriver.time`/`alloc` at `w`). -/
@[gcongr] theorem TopLevelW.TopW.preAlloc_mono {a : Instance}
    {c : Algorithm.StepCo (Algorithm.Req a.n a.n') a.n a.n'}
    {T : TransitionCode (LatticeCoW.coRep a.G a.G') c} {w : ℕ} {ans : Algorithm.Ans a.n a.n'}
    {gas gas' : ℕ} (hgas : gas ≤ gas') :
    TopLevelW.TopW.preAlloc a T w gas ans ≤ TopLevelW.TopW.preAlloc a T w gas' ans := by
  unfold TopLevelW.TopW.preAlloc; gcongr

/-- `TopLevelW.TopW.preTime` is monotone in `gas`. The word size `w` is fixed: it enters only
through abstract instruction bounds of the codes (via `MachineDriver.time`/`alloc` at `w`). -/
@[gcongr] theorem TopLevelW.TopW.preTime_mono {a : Instance}
    {c : Algorithm.StepCo (Algorithm.Req a.n a.n') a.n a.n'}
    {T : TransitionCode (LatticeCoW.coRep a.G a.G') c} {w : ℕ} {ans : Algorithm.Ans a.n a.n'}
    {gas gas' : ℕ} (hgas : gas ≤ gas') :
    TopLevelW.TopW.preTime a T w gas ans ≤ TopLevelW.TopW.preTime a T w gas' ans := by
  unfold TopLevelW.TopW.preTime; gcongr

/-- `TopLevelW.lipGas` is monotone in `n`. -/
@[gcongr] theorem TopLevelW.lipGas_mono {n n' : ℕ} (hn : n ≤ n') :
    TopLevelW.lipGas n ≤ TopLevelW.lipGas n' := by
  unfold TopLevelW.lipGas; gcongr

end SingleExponentialLIP.WordRAM
