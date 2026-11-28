import SingleExponentialLIP.WordRAM.CostMono2
import SingleExponentialLIP.Algorithm.GenCoroutine
import SingleExponentialLIP.WordRAM.Machine.GDriver
import SingleExponentialLIP.WordRAM.Machine.AssemblyDriver
import SingleExponentialLIP.WordRAM.Machine.TopLevel3
import SingleExponentialLIP.Cost.LatticeStepBounds

/-!
# Monotonicity of the word-RAM cost functions, VIII: drivers, top level, lattice-step bounds

Continuation of `WordRAM/CostMono2.lean` (see `WordRAM/CostMono3.lean` for the overview):
`@[gcongr]` lemmas for the cost functions of the generic coroutine machine and its word-RAM driver
(`Algorithm/GenCoroutine`, `Machine/GDriver`), of Lemma 18's driver (`Machine/AssemblyDriver`: the
gas bound `GMachineDriver.asmGas`), and for the closed-form bounds of the lattice-step transitions
(`Cost/LatticeStepBounds`: `startBound`, `resumeRestBound`, `relBound`, `levelBound`,
`latticeStepBound`, and the uniform height `latticeStepHt`, with `lipCallHt` of `Cost/AnswerHeights`
and `blockFactor` of `Cost/BlockHeights`). The module docstring of `Cost/LatticeStepBounds` states
that these bounds are monotone in all their arguments; the lemmas here prove it.

## Special cases

* **The word size of the driver.** `GMachineDriver.transitionTime`, `time`, `alloc` (in the gas) and
  `prefixAlloc` (in the number of steps) depend on `w` only through the abstract instruction bounds
  `GTransitionCode.startTime`/`resumeTime` of the transition code: `w` is fixed, as for
  `MachineDriver` in `CostMono.lean`, and `GMachineDriver.stepTime` (only `w`) gets no lemma.
* `TopLevelW.lipTime2`, `lipAlloc2` (`Machine/TopLevel3`, the top level with the rank test) depend
  on `w` only through `TopLevelW.lipTime`, `lipAlloc` (without a lemma in `CostMono2`, for the same
  reason): no lemma.
* `lipCallHt c n n' b₀ = blockFactor c n n' ^ (2 ⌊log₂ n⌋ + 2) 2^{246 n} (b₀ + 1) − 1` has a varying
  exponent over a base that vanishes at `n + n' = 0`: proof by cases.
* **The fuel.** `Algorithm.GMachine.callCost` (the cost of the executed call tree at a given fuel,
  as `Algorithm.Machine.callCost` in `CostMono2`) is not monotone in the fuel: the answers that
  drive the suspensions change with the fuel (counterexample
  `Algorithm.GMachine.callCost_not_mono_fuel`, for a coroutine that computes its step, with constant
  transition costs). No lemma, and no side-condition version; the running time uses the uniform
  bound `GMachine.callCost_le` (at most `execTransitions · B`). `GMachine.runCost`, the cost of the
  first `gas` steps, is monotone in `gas`.
-/

namespace SingleExponentialLIP.WordRAM

/-! ### `Algorithm/GenCoroutine.lean` -/

/-- `Algorithm.GMachine.runCost` is monotone in `gas`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.Algorithm.GMachine.runCost_mono {Q A : Type}
    {c : Algorithm.GStepCo Q Q A} {a₀ : A} {startTime : Q → ℕ} {resumeTime : c.σ → A → ℕ}
    {cfg : Algorithm.GMachine.Config c.σ Q A} {gas gas' : ℕ} (hgas : gas ≤ gas') :
    Algorithm.GMachine.runCost c a₀ startTime resumeTime gas cfg ≤
      Algorithm.GMachine.runCost c a₀ startTime resumeTime gas' cfg := by
  unfold Algorithm.GMachine.runCost; gcongr

/-- `Algorithm.GMachine.callCost` (the cost of the executed call tree of a request at a given
fuel) is not monotone in the fuel, even for a coroutine that computes its step (`Computes`) and
constant transition costs (`1` per start, `2` per resume): the coroutine on `true` asks `false`,
and asks it again only when the answer is the default `false`; the coroutine on `false` finishes at
once. At fuel `1` both requests are answered by the default (two suspensions: `1 + 2 + 2 = 5`); at
fuel `2` the first one is answered `true` and the call finishes (one suspension, whose child costs
`1`: `1 + 1 + 2 = 4`). -/
theorem _root_.SingleExponentialLIP.Algorithm.GMachine.callCost_not_mono_fuel :
    ∃ (c : Algorithm.GStepCo Bool Bool Bool) (step : (Bool → Bool) → Bool → Bool)
      (N : Bool → ℕ), c.Computes step N ∧
        Algorithm.GMachine.callCost c false N step (fun _ => 1) (fun _ _ => 2) 2 true <
          Algorithm.GMachine.callCost c false N step (fun _ => 1) (fun _ _ => 2) 1 true := by
  refine ⟨⟨Bool, fun q => if q then .call false false else .done true,
    fun s a => if s then .done true else if a then .done true else .call false true⟩,
    fun _ _ => true, fun _ => 2, ?_, by decide⟩
  intro f a
  cases a
  · rfl
  · cases h : f false <;> simp [h]

/-! ### `WordRAM/Machine/GDriver.lean` -/

/-- `GMachineDriver.transitionTime` is monotone in `gas`. -/
@[gcongr] theorem GMachineDriver.transitionTime_mono {Q A : Type} {R : GCoRep Q A}
    {c : Algorithm.GStepCo Q Q A} {T : GTransitionCode R c} {a₀ : A} {w : ℕ}
    {cfg : Algorithm.GMachine.Config c.σ Q A} {gas gas' : ℕ} (hgas : gas ≤ gas') :
    GMachineDriver.transitionTime T a₀ w gas cfg ≤
      GMachineDriver.transitionTime T a₀ w gas' cfg := by
  unfold GMachineDriver.transitionTime; gcongr

/-- `GMachineDriver.alloc` is monotone in `gas`. -/
@[gcongr] theorem GMachineDriver.alloc_mono {Q A : Type} {R : GCoRep Q A}
    {c : Algorithm.GStepCo Q Q A} {T : GTransitionCode R c} {a₀ : A} {w : ℕ}
    {cfg : Algorithm.GMachine.Config c.σ Q A} {gas gas' : ℕ} (hgas : gas ≤ gas') :
    GMachineDriver.alloc T a₀ w gas cfg ≤ GMachineDriver.alloc T a₀ w gas' cfg := by
  unfold GMachineDriver.alloc; gcongr

/-- `GMachineDriver.prefixAlloc` is monotone in `j`. -/
@[gcongr] theorem GMachineDriver.prefixAlloc_mono {Q A : Type} {R : GCoRep Q A}
    {c : Algorithm.GStepCo Q Q A} {T : GTransitionCode R c} {a₀ : A} {w : ℕ}
    {cfg : Algorithm.GMachine.Config c.σ Q A} {j j' : ℕ} (hj : j ≤ j') :
    GMachineDriver.prefixAlloc T a₀ w cfg j ≤ GMachineDriver.prefixAlloc T a₀ w cfg j' := by
  unfold GMachineDriver.prefixAlloc; gcongr

/-- `GMachineDriver.time` is monotone in `gas`. -/
@[gcongr] theorem GMachineDriver.time_mono {Q A : Type} {R : GCoRep Q A}
    {c : Algorithm.GStepCo Q Q A} {T : GTransitionCode R c} {a₀ : A} {w : ℕ}
    {cfg : Algorithm.GMachine.Config c.σ Q A} {gas gas' : ℕ} (hgas : gas ≤ gas') :
    GMachineDriver.time T a₀ w gas cfg ≤ GMachineDriver.time T a₀ w gas' cfg := by
  unfold GMachineDriver.time; gcongr

/-! ### `WordRAM/Machine/AssemblyDriver.lean` -/

/-- `GMachineDriver.asmGas` is monotone in `c`. -/
@[gcongr] theorem GMachineDriver.asmGas_mono {n n' : ℕ} {T : Algorithm.AsmTab n n'} {c c₂ : ℕ}
    (hc : c ≤ c₂) :
    GMachineDriver.asmGas c T ≤ GMachineDriver.asmGas c₂ T := by
  unfold GMachineDriver.asmGas; gcongr

/-! ### `Cost/BlockHeights.lean` -/

/-- `blockFactor` is monotone in `c`, `n`, `n'`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.blockFactor_mono {c c₂ n n₂ n' n'₂ : ℕ} (hc : c ≤ c₂)
    (hn : n ≤ n₂) (hn' : n' ≤ n'₂) :
    blockFactor c n n' ≤ blockFactor c₂ n₂ n'₂ := by
  unfold blockFactor; gcongr

/-! ### `Cost/AnswerHeights.lean` -/

/-- `lipCallHt` is monotone in `c`, `n`, `n'`, `b₀`. By cases: at `n₂ + n'₂ = 0` the left side is
`0`; otherwise `gcongr`, with the side condition `1 ≤ blockFactor c₂ n₂ n'₂` of the varying exponent
`2 ⌊log₂ n⌋ + 2`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.lipCallHt_mono {c c₂ n n₂ n' n'₂ b₀ b₀₂ : ℕ}
    (hc : c ≤ c₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hb₀ : b₀ ≤ b₀₂) :
    lipCallHt c n n' b₀ ≤ lipCallHt c₂ n₂ n'₂ b₀₂ := by
  rcases Nat.eq_zero_or_pos (n₂ + n'₂) with h0 | hpos
  · obtain rfl : n = 0 := by omega
    obtain rfl : n' = 0 := by omega
    have e : lipCallHt c 0 0 b₀ = 0 := by
      unfold lipCallHt blockFactor
      simp
    rw [e]
    exact Nat.zero_le _
  · have h1 : 1 ≤ blockFactor c₂ n₂ n'₂ := by
      unfold blockFactor
      exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.mul_pos hpos (Nat.succ_pos _)))
    unfold lipCallHt
    gcongr

/-! ### `Cost/LatticeStepBounds.lean` -/

/-- `LatticeStepBounds.resumeRestBound` is monotone in `cV`, `cH`, `n`, `n'`, `r`, `H`. -/
@[gcongr] theorem LatticeStepBounds.resumeRestBound_mono {cV cV₂ cH cH₂ n n₂ n' n'₂ r r₂ H H₂ : ℕ}
    (hcV : cV ≤ cV₂) (hcH : cH ≤ cH₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hr : r ≤ r₂) (hH : H ≤ H₂) :
    LatticeStepBounds.resumeRestBound cV cH n n' r H ≤
      LatticeStepBounds.resumeRestBound cV₂ cH₂ n₂ n'₂ r₂ H₂ := by
  unfold LatticeStepBounds.resumeRestBound; gcongr

/-- `LatticeStepBounds.relBound` is monotone in `cV`, `m`, `r`, `H`. -/
@[gcongr] theorem LatticeStepBounds.relBound_mono {cV cV' m m' r r' H H' : ℕ} (hcV : cV ≤ cV')
    (hm : m ≤ m') (hr : r ≤ r') (hH : H ≤ H') :
    LatticeStepBounds.relBound cV m r H ≤ LatticeStepBounds.relBound cV' m' r' H' := by
  unfold LatticeStepBounds.relBound; gcongr

/-- `LatticeStepBounds.levelBound` is monotone in `cV`, `n`, `n'`, `r`, `H`, `PB`. -/
@[gcongr] theorem LatticeStepBounds.levelBound_mono {cV cV₂ n n₂ n' n'₂ r r₂ H H₂ PB PB₂ : ℕ}
    (hcV : cV ≤ cV₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hr : r ≤ r₂) (hH : H ≤ H₂) (hPB : PB ≤ PB₂) :
    LatticeStepBounds.levelBound cV n n' r H PB ≤
      LatticeStepBounds.levelBound cV₂ n₂ n'₂ r₂ H₂ PB₂ := by
  unfold LatticeStepBounds.levelBound; gcongr

/-- `LatticeStepBounds.latticeStepBound` is monotone in `cV`, `cH`, `n`, `n'`, `r`, `H`, `PB`. -/
@[gcongr] theorem LatticeStepBounds.latticeStepBound_mono
    {cV cV₂ cH cH₂ n n₂ n' n'₂ r r₂ H H₂ PB PB₂ : ℕ} (hcV : cV ≤ cV₂) (hcH : cH ≤ cH₂) (hn : n ≤ n₂)
    (hn' : n' ≤ n'₂) (hr : r ≤ r₂) (hH : H ≤ H₂) (hPB : PB ≤ PB₂) :
    LatticeStepBounds.latticeStepBound cV cH n n' r H PB ≤
      LatticeStepBounds.latticeStepBound cV₂ cH₂ n₂ n'₂ r₂ H₂ PB₂ := by
  unfold LatticeStepBounds.latticeStepBound; gcongr

/-- `LatticeStepBounds.startBound` is monotone in `cV`, `cH`, `n`, `n'`, `r`, `H`. -/
@[gcongr] theorem LatticeStepBounds.startBound_mono {cV cV₂ cH cH₂ n n₂ n' n'₂ r r₂ H H₂ : ℕ}
    (hcV : cV ≤ cV₂) (hcH : cH ≤ cH₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hr : r ≤ r₂) (hH : H ≤ H₂) :
    LatticeStepBounds.startBound cV cH n n' r H ≤
      LatticeStepBounds.startBound cV₂ cH₂ n₂ n'₂ r₂ H₂ := by
  unfold LatticeStepBounds.startBound; gcongr

/-- `latticeStepHt` is monotone in `c`, `n`, `n'`, `b₀`. -/
@[gcongr] theorem _root_.SingleExponentialLIP.latticeStepHt_mono {c c₂ n n₂ n' n'₂ b₀ b₀₂ : ℕ}
    (hc : c ≤ c₂) (hn : n ≤ n₂) (hn' : n' ≤ n'₂) (hb₀ : b₀ ≤ b₀₂) :
    latticeStepHt c n n' b₀ ≤ latticeStepHt c₂ n₂ n'₂ b₀₂ := by
  unfold latticeStepHt; gcongr

end SingleExponentialLIP.WordRAM
