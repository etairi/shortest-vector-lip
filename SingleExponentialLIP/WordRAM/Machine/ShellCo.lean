import SingleExponentialLIP.WordRAM.Machine.LatticeCo
import SingleExponentialLIP.WordRAM.Shell.Branch
import SingleExponentialLIP.WordRAM.Shell.BaseCosets
import SingleExponentialLIP.WordRAM.Groups.CosetOps

/-!
# One step of `Shell_D` as word-RAM transitions

`Algorithm/Machine.lean` presents one step `shellStepF` of the finite comparison `Shell_D(X, X')`
(§3.3 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*, the
recursion of Proposition 2) as a coroutine `shellCo PF HO GO SO G G' c4 c5`: Steps 1–2
(`branchF`), then a rejection, a base case of Step 1 (`baseCaseF`), Step 3 (Eq. (13), the coroutine
`step3Co` with the states `first X X' W W'` and `second C₁ X X'`), or the coroutines `c4`, `c5` of
Steps 4 and 5,
which are parameters; its state type is `Step3CoState n n' ⊕ c4.σ ⊕ c5.σ`. This file implements its
two transitions on the word RAM (Level W) as a `TransitionCode` for the explicit-stack driver of
`WordRAM/Machine/Driver.lean`, refining `shellCoStart` and `shellCoResume` exactly, for the Hermite
oracle `LatticeCoW.hermiteOf O` derived from a program `CH : SquareHNFCode O` for [KB79] (Lemma 1),
a program `CS : ShrunkSubspaceCode SO` for [FSG23] (Lemma 7, inside `BranchW`) and a program
`CG : GraphIsoCode GO` for [Bab16] (Step 1, inside `BaseCaseW`). Corollary 1 (the point filter)
and Steps 4 and 5 are not yet at Level W: they are parameters with contracts, so everything else is
proved.

## Parameters

* `PointFilterCode PF`: a program computing `PF.run G G' C X Y` (Corollary 1) from `G`, `G'`
  (`MatAt`, positive definite), a coset `C` (`CosetAt`) and record lists `X`, `Y`
  (`RecordListAt`), with output `OptRepGensAt`, within `time w G G' C X Y` instructions (an
  arbitrary function of the inputs); no validity of `C` or of the records is assumed, and only
  `beta`, `half` are preserved (`exec_rename` for a register bank).
* `SubCodes R O SO G G' c4 c5`: transition codes `T4`, `T5` for `c4`, `c5`, whose argument
  representations accept the records `Step4ArgAt` / `Step5ArgAt` written when `branchF` selects
  `cut4 W W'` / `stars` (the branch is a premise, so they may carry what Steps 1–2 established).
* `Compat R G G'`: what the shell step needs of the shared `CoRep`: the environment `G`, `G'`
  (`LatticeCoW.EnvAt`), answers read and written as `OptCosetAt`, and lattice requests written as
  `[0, →B, →B']` (`LatticeCoW.ArgAt`); `compat_coRep` for `LatticeCoW.coRep G G'`, which also meets
  `LatticeCoW.Compat`.
* `ShellCodes`: the bundle `⟨CH, CS, CG, P, S⟩`.

## Representations

* `RecordAt` (a record `(c, [x₁, …, x_k])`: the color, then a pointer to a `VecListAt`),
  `RecordListAt` (length, then pointers to records), `OptRepGensAt` (`0`, or `1` with pointers to
  `VecListAt` images and `GLListAt` generators), `Step4ArgAt`, `Step5ArgAt`.
* `Step3StateAt` (`step3Rep`): `first X X' W W'` is `[0, →X, →X', →K₂, →K₂']`, where
  `K₂ = projBasis G (spanBasis X) W`, `K₂'` are the bases of the second lattice call, computed at
  the start and kept; `second C₁ X X'` is `[1, →C₁, →X, →X']`.
* `SumStateAt` (`sumRep`, `shellStateRep`): the wrapper `[k, →s]` with `k = 0, 1, 2` for Steps 3, 4,
  5 and the inner state in `step3Rep`, `T4.StateAt`, `T5.StateAt`.
* The arguments are `LatticeCoW.ShellArgAt` (`LatticeCoW.shellArgRep`): a shell request of
  `LatticeCoW.reqRep` is an argument record at the same address (`transitionCode_argAt_of_reqAt`),
  so a request dispatcher can hand it over unchanged.

## Programs

All run on `Fin (zone K + 56)`; every called program runs in a bank of registers below `zone K`
(`bSpan`, `bBranch`, `bBase`, `bSect`, `bProd`, `bWith`, `bReb`, `bPF`, `bT4`, `bT5`, `bSing`, all
`Fin.castLE`).

* Records: `doneRec`, `reject`, `req3`, `req3b`, `arg4Rec`, `arg5Rec`, and `lift` (`liftCall`),
  which relabels the outcome of Step 4 or 5 into the sum (`Machine.mapYield`).
* Called programs: `span1`/`spanAt` (`SpanBasisW`), `branch1` (`BranchW`), `base1` (`BaseCaseW`),
  `sect1`/`sectAt` (`SectionBasisW`), `proj1`/`projAt` (`ProjBasisW`), `prod1` (`ProdW`),
  `sing1`/`singAt` (`SingletonsW`, new: the singleton records `X.map fun x => (0, [x])`), `pf1`
  (the point filter), `with1` (`WithRepW`), `reb1` (`RebaseSpanW`), `t4s`, `t5s`, `t4r`, `t5r` (the
  codes of Steps 4 and 5).
* Step 3: `step3Start` (`step3CoStart`: `K₁ = sectionBasis G (spanBasis X) W`, `K₁'`, `K₂`, `K₂'`,
  then the request `L(K₁, K₁')` with the state `first`); `resume3`, which on `none` finishes with
  the same answer and otherwise runs `resumeFirst` (the request `L(K₂, K₂')` with the state
  `second C₁ X X'`) or `resumeSecond`/`finish` (`step3CoFinish`: the product `C₁.prod C₂`, the
  singleton records of `X`, `X'`, the point filter, and on success `withRep` and the rebasing to
  `spanBasis X`).
* The shell step: `pre` (the arguments and `G`, `G'`, `SpanBasisW` on `X` and `X'`, `BranchW`),
  `dispatch` (by the tag of the branch: `reject`; `baseStart`; `step3Start`; `step4Start`;
  `step5Start`), `start = pre; dispatch`; `resume` (by the tag of the wrapper: `resume3`, or the
  resume code of `T4`/`T5` and `lift`).

## Main results

* `start_exec`, `resume_exec`: the contracts `exec_start` and `exec_resume` (`CitedRun` form) of
  the transitions, refining `shellCoStart` and `shellCoResume` exactly; from the phase lemmas
  `pre_exec`, `dispatch_exec`, `baseStart_exec`, `step3Start_exec`, `step4Start_exec`,
  `step5Start_exec`, `resumeFirst_exec`, `finish_exec`, `resume3_exec`, and one `exec` lemma per
  record writer and called program (`SingletonsW.exec` with `exec_rename`).
* **`transitionCode hR CH CS CG P S`**, of type
  `TransitionCode R (shellCo PF (hermiteOf O) GO SO G G' c4 c5)`, and `coRepTransitionCode` for
  `coRep G G'`.
* The bounds (each bounds both the instructions and the cells allocated), at the actual arguments
  and heights: `startTime K w (D, X, ρ, X', ρ') = preCost + dispatchCost`, with
  `preCost = spanCost X + spanCost X' + branchCost + 4 D + 60` and `dispatchCost` by branch: `30`
  (reject), `baseCost + 30` (base cases), `step3Cost + 30` (Step 3, four section and projection
  bases), `T4.startTime w (D, X, X', W, W') + 90`, `T5.startTime w (D, X, X', ρ, ρ') + 90`;
  `resumeTime K w s a` is `step3ResumeTime + 30` for Step 3 (`20` on `none`, `90` after the first
  answer, `finishCost + 50` after the second) and `T4.resumeTime w s a + 80`,
  `T5.resumeTime w s a + 80` otherwise. The component costs (`spanCost`, `branchCost`, `baseCost`,
  `sectCost`, `projCost`, `prodCost`, `singCost`, `rebCost`, `finishCost`) are the routines' time
  and allocation bounds at the actual call arguments and heights (`htMat`, `htPts`, `htCoset`,
  `LatticeCoW.quotH`, `baseHt`, `branchHt`, `rebHt`) plus constants; `finishCost` contains the point
  filter's time bound and, on success, `rebCost` of the filtered coset.

## Notes

* Hazard of shared cited outputs (`docs/BIGNUM_BRIEF.md`): every record is written at the frontier
  after the called programs of its stage and never modified afterwards; no cell is reserved across
  a call (the singleton records and the argument records of Steps 4 and 5 are complete before the
  call that reads them).
* `LatticeCoW.ShellArgAt` does not bound the block rank `D`, while `GateW` (inside `BranchW`) needs
  `Fits w (4 D + 8)`: `preCost` contains `4 D`, so the single width hypothesis supplies it.
* The bounds are stated at the actual heights of the data; uniform bounds need monotonicity lemmas
  for the new cost functions (`CostMono.lean` does not cover this file yet).
* No Level-F definition was changed.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace ShellCoW

open Algorithm

variable {n n' : ℕ}

/-! ### Records and record lists -/

/-- **A record** `(c, [x₁, …, x_k])` (a colored ordered tuple of vectors) at `q`: the color `c` in
the cell `q` and a pointer to the list of its vectors (`VecListAt`) in the cell `q + 1`, all below
`f`. -/
def RecordAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) (r : Record n) (f : ℕ) : Prop :=
  q + 1 < f ∧ m q = r.1 ∧ VecListAt w m (m (q + 1)) r.2.get f

/-- **A list of records** at `p`: the cell `p` holds the length and the cell `p + 1 + i` a pointer
to the record `L[i]` (`RecordAt`), all below `f`. -/
def RecordListAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (L : List (Record n)) (f : ℕ) : Prop :=
  p + L.length < f ∧ m p = L.length ∧
    ∀ (i : ℕ) (hi : i < L.length), RecordAt w m (m (p + 1 + i)) L[i] f

/-- **The output of the point filter** at `p`: `0` in the cell `p` for `none`; for
`some (r, gs)`, `1` in the cell `p` and pointers to the representative images `r` (`VecListAt`)
and to the generators `gs` (`GLListAt`) in the cells `p + 1`, `p + 2`; all below `f`. -/
def OptRepGensAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {d k : ℕ} :
    Option ((Fin d → Vec k) × List (GL (Fin d) ℤ)) → ℕ → Prop
  | none, f => p + 2 ≤ f ∧ m p = 0
  | some o, f => p + 3 ≤ f ∧ m p = 1 ∧ VecListAt w m (m (p + 1)) o.1 f ∧
      GLListAt w m (m (p + 2)) o.2 f

/-- **The arguments `(D, X, X', W, W')` of Step 4** at `p`: `D` in the cell `p` and pointers to
`X`, `X'`, `W`, `W'` (`VecListAt`) in the cells `p + 1, …, p + 4`, all below `f`. -/
def Step4ArgAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (a : Machine.Step4Args n n') (f : ℕ) : Prop :=
  p + 4 < f ∧ m p = a.1 ∧ VecListAt w m (m (p + 1)) a.2.1.get f ∧
    VecListAt w m (m (p + 2)) a.2.2.1.get f ∧ VecListAt w m (m (p + 3)) a.2.2.2.1.get f ∧
    VecListAt w m (m (p + 4)) a.2.2.2.2.get f

/-- **The arguments `(D, X, X', ρ, ρ')` of Step 5** at `p`: `D` in the cell `p` and pointers to
`X`, `X'` (`VecListAt`) and `ρ`, `ρ'` (`RatAt`) in the cells `p + 1, …, p + 4`, all below `f`. -/
def Step5ArgAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (a : Machine.Step5Args n n') (f : ℕ) : Prop :=
  p + 4 < f ∧ m p = a.1 ∧ VecListAt w m (m (p + 1)) a.2.1.get f ∧
    VecListAt w m (m (p + 2)) a.2.2.1.get f ∧ RatAt w m (m (p + 3)) a.2.2.2.1 f ∧
    RatAt w m (m (p + 4)) a.2.2.2.2 f

/-- **A suspended Step 3** at `p`, for the Hermite oracle derived from `O`: the state
`first X X' W W'` is the block `[0, →X, →X', →K₂, →K₂']` with the bases
`K₂ = projBasis G (spanBasis X) W`, `K₂' = projBasis G' (spanBasis X') W'` of the second lattice
call (computed at the start and kept for the resumption); the state `second C₁ X X'` is the block
`[1, →C₁, →X, →X']` (`CosetAt`, `VecListAt`). All below `f`. -/
def Step3StateAt (O : SquareHNFOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (m : ℕ → ℕ) (p : ℕ) :
    Step3CoState n n' → ℕ → Prop
  | .first X X' W W', f => p + 4 < f ∧ m p = 0 ∧ VecListAt w m (m (p + 1)) X.get f ∧
      VecListAt w m (m (p + 2)) X'.get f ∧
      VecListAt w m (m (p + 3))
        (projBasis (LatticeCoW.hermiteOf O) G (spanBasis (LatticeCoW.hermiteOf O) X) W).get f ∧
      VecListAt w m (m (p + 4))
        (projBasis (LatticeCoW.hermiteOf O) G' (spanBasis (LatticeCoW.hermiteOf O) X') W').get f
  | .second C₁ X X', f => p + 3 < f ∧ m p = 1 ∧ CosetAt w m (m (p + 1)) C₁ f ∧
      VecListAt w m (m (p + 2)) X.get f ∧ VecListAt w m (m (p + 3)) X'.get f

/-- **A suspended step of `Shell_D`** at `p`: the wrapper `[k, →s]` with the tag `k = 0, 1, 2`
of the summand (Step 3, 4 or 5) and a pointer to the inner state `s` in the representation `S3`,
`S4` or `S5`; both cells below `f`. -/
def SumStateAt {σ₃ σ₄ σ₅ : Type} (S3 : MemRep σ₃) (S4 : MemRep σ₄) (S5 : MemRep σ₅) (w : ℕ)
    (m : ℕ → ℕ) (p : ℕ) : σ₃ ⊕ σ₄ ⊕ σ₅ → ℕ → Prop
  | .inl s, f => p + 1 < f ∧ m p = 0 ∧ S3.At w m (m (p + 1)) s f
  | .inr (.inl s), f => p + 1 < f ∧ m p = 1 ∧ S4.At w m (m (p + 1)) s f
  | .inr (.inr s), f => p + 1 < f ∧ m p = 2 ∧ S5.At w m (m (p + 1)) s f

section Frame

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

/-- **Frame.** A record below `f` stays valid when memory below `f` is unchanged. -/
theorem RecordAt.mono_mem {q : ℕ} {r : Record n} (h : RecordAt w m q r f)
    (hm : ∀ b < f, m' b = m b) : RecordAt w m' q r f := by
  obtain ⟨hq, hc, hv⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hc], ?_⟩
  rw [hm (q + 1) hq]
  exact hv.mono_mem hm

/-- Raising the bound keeps a record valid. -/
theorem RecordAt.mono {q f' : ℕ} {r : Record n} (h : RecordAt w m q r f) (hf : f ≤ f') :
    RecordAt w m q r f' :=
  ⟨by have := h.1; omega, h.2.1, Proj.vecListAt_mono h.2.2 hf⟩

/-- **Frame.** A list of records below `f` stays valid when memory below `f` is unchanged. -/
theorem RecordListAt.mono_mem {p : ℕ} {L : List (Record n)} (h : RecordListAt w m p L f)
    (hm : ∀ b < f, m' b = m b) : RecordListAt w m' p L f := by
  obtain ⟨hp, hlen, hL⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hlen], fun i hi => ?_⟩
  rw [hm (p + 1 + i) (by omega)]
  exact (hL i hi).mono_mem hm

/-- Raising the bound keeps a list of records valid. -/
theorem RecordListAt.mono {p f' : ℕ} {L : List (Record n)} (h : RecordListAt w m p L f)
    (hf : f ≤ f') : RecordListAt w m p L f' :=
  ⟨by have := h.1; omega, h.2.1, fun i hi => (h.2.2 i hi).mono hf⟩

/-- **Frame.** An output of the point filter below `f` stays valid when memory below `f` is
unchanged. -/
theorem OptRepGensAt.mono_mem {p d k : ℕ} {o : Option ((Fin d → Vec k) × List (GL (Fin d) ℤ))}
    (h : OptRepGensAt w m p o f) (hm : ∀ b < f, m' b = m b) : OptRepGensAt w m' p o f := by
  cases o with
  | none =>
    obtain ⟨hp, h0⟩ := h
    exact ⟨hp, by rw [hm p (by omega), h0]⟩
  | some o =>
    obtain ⟨hp, h1, hr, hg⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h1], ?_, ?_⟩
    · rw [hm (p + 1) (by omega)]; exact hr.mono_mem hm
    · rw [hm (p + 2) (by omega)]; exact hg.mono_mem hm

/-- Raising the bound keeps an output of the point filter valid. -/
theorem OptRepGensAt.mono {p d k f' : ℕ} {o : Option ((Fin d → Vec k) × List (GL (Fin d) ℤ))}
    (h : OptRepGensAt w m p o f) (hf : f ≤ f') : OptRepGensAt w m p o f' := by
  cases o with
  | none => exact ⟨h.1.trans hf, h.2⟩
  | some o => exact ⟨h.1.trans hf, h.2.1, Proj.vecListAt_mono h.2.2.1 hf, h.2.2.2.mono hf⟩

/-- **Frame.** An argument record of Step 4 stays valid when memory below `f` is unchanged. -/
theorem Step4ArgAt.mono_mem {p : ℕ} {a : Machine.Step4Args n n'} (h : Step4ArgAt w m p a f)
    (hm : ∀ b < f, m' b = m b) : Step4ArgAt w m' p a f := by
  obtain ⟨hp, hD, h1, h2, h3, h4⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hD], ?_, ?_, ?_, ?_⟩
  · rw [hm (p + 1) (by omega)]; exact h1.mono_mem hm
  · rw [hm (p + 2) (by omega)]; exact h2.mono_mem hm
  · rw [hm (p + 3) (by omega)]; exact h3.mono_mem hm
  · rw [hm (p + 4) hp]; exact h4.mono_mem hm

/-- Raising the bound keeps an argument record of Step 4 valid. -/
theorem Step4ArgAt.mono {p f' : ℕ} {a : Machine.Step4Args n n'} (h : Step4ArgAt w m p a f)
    (hf : f ≤ f') : Step4ArgAt w m p a f' :=
  ⟨by have := h.1; omega, h.2.1, Proj.vecListAt_mono h.2.2.1 hf,
    Proj.vecListAt_mono h.2.2.2.1 hf, Proj.vecListAt_mono h.2.2.2.2.1 hf,
    Proj.vecListAt_mono h.2.2.2.2.2 hf⟩

/-- **Frame.** An argument record of Step 5 stays valid when memory below `f` is unchanged. -/
theorem Step5ArgAt.mono_mem {p : ℕ} {a : Machine.Step5Args n n'} (h : Step5ArgAt w m p a f)
    (hm : ∀ b < f, m' b = m b) : Step5ArgAt w m' p a f := by
  obtain ⟨hp, hD, h1, h2, h3, h4⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hD], ?_, ?_, ?_, ?_⟩
  · rw [hm (p + 1) (by omega)]; exact h1.mono_mem hm
  · rw [hm (p + 2) (by omega)]; exact h2.mono_mem hm
  · rw [hm (p + 3) (by omega)]; exact h3.mono_mem hm
  · rw [hm (p + 4) hp]; exact h4.mono_mem hm

/-- Raising the bound keeps an argument record of Step 5 valid. -/
theorem Step5ArgAt.mono {p f' : ℕ} {a : Machine.Step5Args n n'} (h : Step5ArgAt w m p a f)
    (hf : f ≤ f') : Step5ArgAt w m p a f' :=
  ⟨by have := h.1; omega, h.2.1, Proj.vecListAt_mono h.2.2.1 hf,
    Proj.vecListAt_mono h.2.2.2.1 hf, h.2.2.2.2.1.mono hf, h.2.2.2.2.2.mono hf⟩

/-- **Frame.** A suspended Step 3 stays valid when memory below `f` is unchanged. -/
theorem Step3StateAt.mono_mem {O : SquareHNFOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {p : ℕ} {s : Step3CoState n n'}
    (h : Step3StateAt O G G' w m p s f) (hm : ∀ b < f, m' b = m b) :
    Step3StateAt O G G' w m' p s f := by
  cases s with
  | first X X' W W' =>
    obtain ⟨hp, h0, h1, h2, h3, h4⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], ?_, ?_, ?_, ?_⟩
    · rw [hm (p + 1) (by omega)]; exact h1.mono_mem hm
    · rw [hm (p + 2) (by omega)]; exact h2.mono_mem hm
    · rw [hm (p + 3) (by omega)]; exact h3.mono_mem hm
    · rw [hm (p + 4) hp]; exact h4.mono_mem hm
  | second C₁ X X' =>
    obtain ⟨hp, h0, h1, h2, h3⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], ?_, ?_, ?_⟩
    · rw [hm (p + 1) (by omega)]; exact h1.mono_mem hm
    · rw [hm (p + 2) (by omega)]; exact h2.mono_mem hm
    · rw [hm (p + 3) hp]; exact h3.mono_mem hm

/-- Raising the bound keeps a suspended Step 3 valid. -/
theorem Step3StateAt.mono {O : SquareHNFOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {p f' : ℕ} {s : Step3CoState n n'}
    (h : Step3StateAt O G G' w m p s f) (hf : f ≤ f') : Step3StateAt O G G' w m p s f' := by
  cases s with
  | first X X' W W' =>
    obtain ⟨hp, h0, h1, h2, h3, h4⟩ := h
    exact ⟨by omega, h0, Proj.vecListAt_mono h1 hf, Proj.vecListAt_mono h2 hf,
      Proj.vecListAt_mono h3 hf, Proj.vecListAt_mono h4 hf⟩
  | second C₁ X X' =>
    obtain ⟨hp, h0, h1, h2, h3⟩ := h
    exact ⟨by omega, h0, h1.mono hf, Proj.vecListAt_mono h2 hf, Proj.vecListAt_mono h3 hf⟩

/-- **Frame.** A suspended shell step stays valid when memory below `f` is unchanged. -/
theorem SumStateAt.mono_mem {σ₃ σ₄ σ₅ : Type} {S3 : MemRep σ₃} {S4 : MemRep σ₄}
    {S5 : MemRep σ₅} {p : ℕ} {s : σ₃ ⊕ σ₄ ⊕ σ₅} (h : SumStateAt S3 S4 S5 w m p s f)
    (hm : ∀ b < f, m' b = m b) : SumStateAt S3 S4 S5 w m' p s f := by
  rcases s with s | s | s
  · obtain ⟨hp, h0, hs⟩ := h
    exact ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) hp]; exact S3.mono_mem hs hm⟩
  · obtain ⟨hp, h0, hs⟩ := h
    exact ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) hp]; exact S4.mono_mem hs hm⟩
  · obtain ⟨hp, h0, hs⟩ := h
    exact ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) hp]; exact S5.mono_mem hs hm⟩

/-- Raising the bound keeps a suspended shell step valid. -/
theorem SumStateAt.mono {σ₃ σ₄ σ₅ : Type} {S3 : MemRep σ₃} {S4 : MemRep σ₄}
    {S5 : MemRep σ₅} {p f' : ℕ} {s : σ₃ ⊕ σ₄ ⊕ σ₅} (h : SumStateAt S3 S4 S5 w m p s f)
    (hf : f ≤ f') : SumStateAt S3 S4 S5 w m p s f' := by
  rcases s with s | s | s
  · exact ⟨by have := h.1; omega, h.2.1, S3.mono h.2.2 hf⟩
  · exact ⟨by have := h.1; omega, h.2.1, S4.mono h.2.2 hf⟩
  · exact ⟨by have := h.1; omega, h.2.1, S5.mono h.2.2 hf⟩

end Frame

/-- The suspended Step 3 as a `MemRep`. -/
def step3Rep (O : SquareHNFOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) : MemRep (Step3CoState n n') :=
  ⟨Step3StateAt O G G', Step3StateAt.mono_mem, Step3StateAt.mono⟩

/-- The tagged sum of three state representations as a `MemRep`. -/
def sumRep {σ₃ σ₄ σ₅ : Type} (S3 : MemRep σ₃) (S4 : MemRep σ₄) (S5 : MemRep σ₅) :
    MemRep (σ₃ ⊕ σ₄ ⊕ σ₅) :=
  ⟨SumStateAt S3 S4 S5, SumStateAt.mono_mem, SumStateAt.mono⟩

/-! ### The point filter (Corollary 1) as a parameter -/

/-- **Word-RAM code for the point filter** `PF.run G G' C X Y` (Corollary 1, to be implemented
later at Level W), as a parameter with a contract in the shape of the cited contracts of
`WordRAM/OracleContracts.lean`: from pointers to the Gram matrices `G`, `G'` (`MatAt`, positive
definite), the coset `C` (`CosetAt`) and the record lists `X`, `Y` (`RecordListAt`), below the
frontier `f`, it writes the output `PF.run G G' C X Y` (`OptRepGensAt`) and puts its address in
`res`, within `time w G G' C X Y` instructions; `beta` and `half` are preserved. The contract
covers all such inputs (no validity of `C` or of the records is assumed), and the time may depend
arbitrarily on the inputs. -/
structure PointFilterCode (PF : PointFilter) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to `G`. -/
  pg : Fin r
  /-- Input: a pointer to `G'`. -/
  pg' : Fin r
  /-- Input: a pointer to the coset `C`. -/
  pc : Fin r
  /-- Input: a pointer to the source records `X`. -/
  px : Fin r
  /-- Input: a pointer to the target records `Y`. -/
  py : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the result (`OptRepGensAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pg, pg', pc, px, py, beta, half, frontier, res].Nodup
  /-- The instruction bound. -/
  time : ℕ → {n n' : ℕ} → Matrix (Fin n) (Fin n) ℚ → Matrix (Fin n') (Fin n') ℚ →
    CosetF n n' → List (Record n) → List (Record n') → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {n n' f : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')}, 2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 →
    x.regs frontier = f → G.PosDef → G'.PosDef → MatAt w x.mem (x.regs pg) G f →
    MatAt w x.mem (x.regs pg') G' f → CosetAt w x.mem (x.regs pc) C f →
    RecordListAt w x.mem (x.regs px) X f → RecordListAt w x.mem (x.regs py) Y f →
    Fits w (f + time w G G' C X Y) →
    CitedRun w code x frontier [beta, half] f (time w G G' C X Y)
      fun y => OptRepGensAt w y.mem (y.regs res) (PF.run G G' C X Y) (y.regs frontier)

/-- `PointFilterCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem PointFilterCode.exec_rename {PF : PointFilter} (P : PointFilterCode PF) {r' : ℕ}
    {g : Fin P.r → Fin r'} (hg : g.Injective) {w : ℕ} (x : Data r') {f : ℕ}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ} {C : CosetF n n'}
    {X : List (Record n)} {Y : List (Record n')} (hw : 2 ≤ w)
    (hbeta : x.regs (g P.beta) = radix w) (hhalf : x.regs (g P.half) = w / 2)
    (hf : x.regs (g P.frontier) = f) (hG : G.PosDef) (hG' : G'.PosDef)
    (hpg : MatAt w x.mem (x.regs (g P.pg)) G f) (hpg' : MatAt w x.mem (x.regs (g P.pg')) G' f)
    (hpc : CosetAt w x.mem (x.regs (g P.pc)) C f)
    (hpx : RecordListAt w x.mem (x.regs (g P.px)) X f)
    (hpy : RecordListAt w x.mem (x.regs (g P.py)) Y f)
    (hfit : Fits w (f + P.time w G G' C X Y)) :
    CitedRunIn g w P.code x P.frontier [P.beta, P.half] f (P.time w G G' C X Y)
      fun y => OptRepGensAt w y.mem (y.regs P.res) (PF.run G G' C X Y) (y.regs P.frontier) :=
  (P.exec (x.comap g) hw hbeta hhalf hf hG hG' hpg hpg' hpc hpx hpy hfit).rename hg

/-! ### The codes of Steps 4 and 5 as parameters -/

/-- **Word-RAM codes for the coroutines `c4`, `c5` of Steps 4 and 5** (not yet at Level W), as
parameters: transition codes `T4`, `T5` for the shared representations `R`, whose argument
representations accept the records `[D, →X, →X', →W, →W']` (`Step4ArgAt`) and
`[D, →X, →X', →ρ, →ρ']` (`Step5ArgAt`) written by the shell step when `branchF` selects Step 4
(`cut4 W W'`) or Step 5 (`stars`); the branch is part of the premise, so that the argument
representations may carry what Steps 1–2 established. -/
structure SubCodes (R : CoRep n n') (O : SquareHNFOracle) (SO : ShrunkSubspaceOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (c4 : StepCo (Machine.Step4Args n n') n n') (c5 : StepCo (Machine.Step5Args n n') n n') where
  /-- The transition code of Step 4. -/
  T4 : TransitionCode R c4
  /-- The transition code of Step 5. -/
  T5 : TransitionCode R c5
  /-- The argument records of Step 4 written by the shell step. -/
  arg4 : ∀ {w : ℕ} {m : ℕ → ℕ} {p f D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
    {ρ' : ℚ} {W : List (Vec n)} {W' : List (Vec n')},
    branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W' →
    Step4ArgAt w m p (D, X, X', W, W') f → T4.ArgAt.At w m p (D, X, X', W, W') f
  /-- The argument records of Step 5 written by the shell step. -/
  arg5 : ∀ {w : ℕ} {m : ℕ → ℕ} {p f D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
    {ρ' : ℚ}, branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars →
    Step5ArgAt w m p (D, X, X', ρ, ρ') f → T5.ArgAt.At w m p (D, X, X', ρ, ρ') f

/-! ### What the shell step needs of the shared representations -/

/-- **What the shell step needs of the shared representations** `R`: the environment holds `G`
and `G'` (`LatticeCoW.EnvAt`); answers are optional cosets (`OptCosetAt`), read and written; and the
lattice requests it issues (Step 3), written as `[0, →B, →B']` with independent bases, are
requests. `coRep G G'` meets them (`compat_coRep`), as it meets `LatticeCoW.Compat`. -/
structure Compat (R : CoRep n n') (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) : Prop where
  /-- The environment holds `G` and `G'`. -/
  env : ∀ {w : ℕ} {m : ℕ → ℕ} {p f : ℕ}, R.EnvAt.At w m p () f → LatticeCoW.EnvAt G G' w m p f
  /-- Answers are optional cosets. -/
  ans : ∀ {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} {a : Ans n n'}, R.AnsAt.At w m p a f →
    OptCosetAt w m p a f
  /-- Optional cosets are answers. -/
  ans_mk : ∀ {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} {a : Ans n n'}, OptCosetAt w m p a f →
    R.AnsAt.At w m p a f
  /-- The lattice requests of Step 3: the records `[0, →B, →B']` (`LatticeCoW.ArgAt`). -/
  lattice : ∀ {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} {B : List (Vec n)} {B' : List (Vec n')}, m p = 0 →
    p + 2 < f → VecListAt w m (m (p + 1)) B.get f → VecListAt w m (m (p + 2)) B'.get f →
    LinearIndependent ℚ B.get → LinearIndependent ℚ B'.get → R.ReqAt.At w m p (.lattice B B') f

/-- The shared representations `coRep G G'` meet the requirements of the shell step. -/
theorem compat_coRep (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    Compat (LatticeCoW.coRep G G') G G' where
  env h := h
  ans h := h
  ans_mk h := h
  lattice h0 hp h1 h2 i1 i2 := ⟨h0, hp, h1, h2, i1, i2⟩


/-! ### The codes called by the shell step -/

/-- **The codes called by the shell step**: the cited programs for [KB79] (`CH`), [FSG23] (`CS`)
and [Bab16] (`CG`), the point filter `P` (Corollary 1) and the codes `S` of Steps 4 and 5. -/
structure ShellCodes (R : CoRep n n') (PF : PointFilter) (O : SquareHNFOracle)
    (GO : GraphIsoOracle) (SO : ShrunkSubspaceOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (c4 : StepCo (Machine.Step4Args n n') n n')
    (c5 : StepCo (Machine.Step5Args n n') n n') where
  /-- The cited program of [KB79]. -/
  CH : SquareHNFCode O
  /-- The cited program of [FSG23]. -/
  CS : ShrunkSubspaceCode SO
  /-- The cited program of [Bab16]. -/
  CG : GraphIsoCode GO
  /-- The point filter. -/
  P : PointFilterCode PF
  /-- The codes of Steps 4 and 5. -/
  S : SubCodes R O SO G G' c4 c5

/-! ### Registers

All programs of this file run on the register file `Fin (z + 56)`: the registers below `z` form the
bank shared by the called programs (`zone`), and the registers `z, …, z + 47` are those below. -/

/-- First input: the arguments (start) or the suspended state (resume). -/
abbrev pa {z : ℕ} : Fin (z + 56) := ⟨z, by omega⟩
/-- Second input (resume): the answer. -/
abbrev pb {z : ℕ} : Fin (z + 56) := ⟨z + 1, by omega⟩
/-- The environment (preserved). -/
abbrev env {z : ℕ} : Fin (z + 56) := ⟨z + 2, by omega⟩
/-- The radix (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 56) := ⟨z + 3, by omega⟩
/-- `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 56) := ⟨z + 4, by omega⟩
/-- The first free address. -/
abbrev frontier {z : ℕ} : Fin (z + 56) := ⟨z + 5, by omega⟩
/-- Output: the outcome record. -/
abbrev res {z : ℕ} : Fin (z + 56) := ⟨z + 6, by omega⟩
/-- The address of `G`. -/
abbrev pg1 {z : ℕ} : Fin (z + 56) := ⟨z + 7, by omega⟩
/-- The address of `G'`. -/
abbrev pg2 {z : ℕ} : Fin (z + 56) := ⟨z + 8, by omega⟩
/-- The block rank `D`. -/
abbrev dd {z : ℕ} : Fin (z + 56) := ⟨z + 9, by omega⟩
/-- The address of `X`. -/
abbrev px1 {z : ℕ} : Fin (z + 56) := ⟨z + 10, by omega⟩
/-- The address of `ρ`. -/
abbrev pr1 {z : ℕ} : Fin (z + 56) := ⟨z + 11, by omega⟩
/-- The address of `X'`. -/
abbrev px2 {z : ℕ} : Fin (z + 56) := ⟨z + 12, by omega⟩
/-- The address of `ρ'`. -/
abbrev pr2 {z : ℕ} : Fin (z + 56) := ⟨z + 13, by omega⟩
/-- The address of `spanBasis X`. -/
abbrev ps1 {z : ℕ} : Fin (z + 56) := ⟨z + 14, by omega⟩
/-- The address of `spanBasis X'`. -/
abbrev ps2 {z : ℕ} : Fin (z + 56) := ⟨z + 15, by omega⟩
/-- The address of the branch record. -/
abbrev pbr {z : ℕ} : Fin (z + 56) := ⟨z + 16, by omega⟩
/-- The address of the cut basis `W`. -/
abbrev pw1 {z : ℕ} : Fin (z + 56) := ⟨z + 17, by omega⟩
/-- The address of the cut basis `W'`. -/
abbrev pw2 {z : ℕ} : Fin (z + 56) := ⟨z + 18, by omega⟩
/-- The address of the section basis `K₁`. -/
abbrev pk1 {z : ℕ} : Fin (z + 56) := ⟨z + 19, by omega⟩
/-- The address of the section basis `K₁'`. -/
abbrev pk2 {z : ℕ} : Fin (z + 56) := ⟨z + 20, by omega⟩
/-- The address of the projection basis `K₂`. -/
abbrev pq1 {z : ℕ} : Fin (z + 56) := ⟨z + 21, by omega⟩
/-- The address of the projection basis `K₂'`. -/
abbrev pq2 {z : ℕ} : Fin (z + 56) := ⟨z + 22, by omega⟩
/-- The address of the coset `C₁`. -/
abbrev pcA {z : ℕ} : Fin (z + 56) := ⟨z + 23, by omega⟩
/-- The address of the coset `C₂`. -/
abbrev pcB {z : ℕ} : Fin (z + 56) := ⟨z + 24, by omega⟩
/-- The address of the product `C₁.prod C₂`. -/
abbrev pcP {z : ℕ} : Fin (z + 56) := ⟨z + 25, by omega⟩
/-- The address of the singleton records of `X`. -/
abbrev prX {z : ℕ} : Fin (z + 56) := ⟨z + 26, by omega⟩
/-- The address of the singleton records of `X'`. -/
abbrev prY {z : ℕ} : Fin (z + 56) := ⟨z + 27, by omega⟩
/-- The address of the output of the point filter. -/
abbrev pfo {z : ℕ} : Fin (z + 56) := ⟨z + 28, by omega⟩
/-- The address of the coset with the filtered data. -/
abbrev pcW {z : ℕ} : Fin (z + 56) := ⟨z + 29, by omega⟩
/-- The address of an answer. -/
abbrev ans {z : ℕ} : Fin (z + 56) := ⟨z + 30, by omega⟩
/-- The address of an inner state, or of the arguments of Step 4 or 5. -/
abbrev pst {z : ℕ} : Fin (z + 56) := ⟨z + 31, by omega⟩
/-- The address of the outcome record of Step 4 or 5. -/
abbrev pyd {z : ℕ} : Fin (z + 56) := ⟨z + 32, by omega⟩
/-- Constant `0`. -/
abbrev cZero {z : ℕ} : Fin (z + 56) := ⟨z + 33, by omega⟩
/-- Constant `1`. -/
abbrev cOne {z : ℕ} : Fin (z + 56) := ⟨z + 34, by omega⟩
/-- Constant `2`. -/
abbrev cTwo {z : ℕ} : Fin (z + 56) := ⟨z + 35, by omega⟩
/-- Constant `3`. -/
abbrev cThree {z : ℕ} : Fin (z + 56) := ⟨z + 36, by omega⟩
/-- Constant `4`. -/
abbrev cFour {z : ℕ} : Fin (z + 56) := ⟨z + 37, by omega⟩
/-- Constant `5`. -/
abbrev cFive {z : ℕ} : Fin (z + 56) := ⟨z + 38, by omega⟩
/-- Scratch. -/
abbrev ta {z : ℕ} : Fin (z + 56) := ⟨z + 39, by omega⟩
/-- Scratch. -/
abbrev tb {z : ℕ} : Fin (z + 56) := ⟨z + 40, by omega⟩
/-- Scratch. -/
abbrev tc {z : ℕ} : Fin (z + 56) := ⟨z + 41, by omega⟩
/-- A tag. -/
abbrev l1 {z : ℕ} : Fin (z + 56) := ⟨z + 42, by omega⟩
/-- A tag. -/
abbrev l2 {z : ℕ} : Fin (z + 56) := ⟨z + 43, by omega⟩
/-- Input of a called routine: a Gram matrix. -/
abbrev sg {z : ℕ} : Fin (z + 56) := ⟨z + 44, by omega⟩
/-- Input of a called routine: a list of vectors. -/
abbrev sb {z : ℕ} : Fin (z + 56) := ⟨z + 45, by omega⟩
/-- Input of a called routine: a second list of vectors. -/
abbrev sw {z : ℕ} : Fin (z + 56) := ⟨z + 46, by omega⟩
/-- Output of a called routine. -/
abbrev so {z : ℕ} : Fin (z + 56) := ⟨z + 47, by omega⟩

/-! ### Writing outcome records -/

/-- **A finished step**: the record `[1, →a]` at the frontier `F`, with the address of the answer
in `ans`; the frontier moves to `F + 2`. -/
def doneRec {z : ℕ} : Code .standard (z + 56) := ram[
  *frontier ← cOne; ta ← frontier + cOne; *ta ← ans; res ← frontier; frontier ← ta + cOne ]

/-- `doneRec` writes `[1, ans]` at the frontier `F`, within `5` instructions. -/
theorem doneRec_exec {w z : ℕ} (x : Data (z + 56)) {F : ℕ} (hF : x.regs frontier = F)
    (h1 : x.regs cOne = 1) (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w doneRec x y 5 ∧ y.regs res = F ∧ y.regs frontier = F + 2 ∧
      y.mem F = 1 ∧ y.mem (F + 1) = x.regs ans ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 56), j ≠ ta → j ≠ res → j ≠ frontier → y.regs j = x.regs j := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  unfold doneRec
  wram_exec [hF, h1]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun a ha => by wram_simp,
    fun j a₁ a₂ a₃ => by wram_simp⟩

/-- The cells written by `doneRec` hold the outcome `done a`. -/
theorem yieldAt_doneRec {R : CoRep n n'} {σ : Type} (S : MemRep σ) {w : ℕ} {m : ℕ → ℕ}
    {F A : ℕ} {a : Ans n n'} (h1 : m F = 1) (h2 : m (F + 1) = A)
    (ha : R.AnsAt.At w m A a (F + 2)) : YieldAt R S w m F (.done a) (F + 2) :=
  ⟨by omega, h1, by rw [h2]; exact ha⟩

/-- **Rejection**: the outcome `done none`, as the record `[1, →a]` at the frontier `F` and the
empty answer `[0]` at `F + 2`; the frontier moves to `F + 4`. -/
def reject {z : ℕ} : Code .standard (z + 56) := ram[
  *frontier ← cOne; ta ← frontier + cOne; tb ← frontier + cTwo; *ta ← tb; *tb ← cZero;
  res ← frontier; frontier ← tb + cTwo ]

/-- `reject` writes `[1, F + 2, 0]` at the frontier `F`, within `8` instructions. -/
theorem reject_exec {w z : ℕ} (x : Data (z + 56)) {F : ℕ} (hF : x.regs frontier = F)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (hfit : Fits w (F + 4)) :
    ∃ y, ExecWithin w reject x y 8 ∧ y.regs res = F ∧ y.regs frontier = F + 4 ∧
      y.mem F = 1 ∧ y.mem (F + 1) = F + 2 ∧ y.mem (F + 2) = 0 ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 56), j ≠ ta → j ≠ tb → j ≠ res → j ≠ frontier → y.regs j = x.regs j := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  unfold reject
  wram_exec [hF, h0, h1, h2]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun a ha => by wram_simp, fun j a₁ a₂ a₃ a₄ => by wram_simp⟩

/-- The cells written by `reject` hold the outcome `done none`. -/
theorem yieldAt_reject {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {R : CoRep n n'} (hR : Compat R G G') {σ : Type} (S : MemRep σ) {w : ℕ} {m : ℕ → ℕ}
    {F : ℕ} (h1 : m F = 1) (h2 : m (F + 1) = F + 2) (h3 : m (F + 2) = 0) :
    YieldAt R S w m F (.done none) (F + 4) :=
  ⟨by omega, h1, by rw [h2]; exact hR.ans_mk ⟨by omega, h3⟩⟩

/-- **The outcome of the start of Step 3**: at the frontier `F`, the request
`[0, →K₁, →K₁']` (`F, F + 1, F + 2`), the state `first` `[0, →X, →X', →K₂, →K₂']` (`F + 3, …,
F + 7`), its wrapper `[0, F + 3]` (`F + 8, F + 9`) and the outcome record `[0, F, F + 8]`
(`F + 10, …, F + 12`), from the registers `pk1`, `pk2`, `px1`, `px2`, `pq1`, `pq2`; the frontier
moves to `F + 13`. -/
def req3 {z : ℕ} : Code .standard (z + 56) := ram[
  tb ← frontier; *tb ← cZero; tb ← tb + cOne; *tb ← pk1; tb ← tb + cOne; *tb ← pk2;
  tb ← tb + cOne; tc ← tb;
  *tb ← cZero; tb ← tb + cOne; *tb ← px1; tb ← tb + cOne; *tb ← px2; tb ← tb + cOne; *tb ← pq1;
  tb ← tb + cOne; *tb ← pq2;
  tb ← tb + cOne; ta ← tb; *tb ← cZero; tb ← tb + cOne; *tb ← tc;
  tb ← tb + cOne; res ← tb; *tb ← cZero; tb ← tb + cOne; *tb ← frontier; tb ← tb + cOne; *tb ← ta;
  frontier ← tb + cOne ]

/-- The thirteen cells written by `req3` at `F`. -/
def Req3Cells (m : ℕ → ℕ) (F pK pK' pX pX' pQ pQ' : ℕ) : Prop :=
  m F = 0 ∧ m (F + 1) = pK ∧ m (F + 2) = pK' ∧ m (F + 3) = 0 ∧ m (F + 4) = pX ∧
    m (F + 5) = pX' ∧ m (F + 6) = pQ ∧ m (F + 7) = pQ' ∧ m (F + 8) = 0 ∧ m (F + 9) = F + 3 ∧
    m (F + 10) = 0 ∧ m (F + 11) = F ∧ m (F + 12) = F + 8

/-- `req3` writes its thirteen cells at the frontier `F`, within `40` instructions. -/
theorem req3_exec {w z : ℕ} (x : Data (z + 56)) {F : ℕ} (hF : x.regs frontier = F)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (hfit : Fits w (F + 13)) :
    ∃ y, ExecWithin w req3 x y 40 ∧ y.regs res = F + 10 ∧ y.regs frontier = F + 13 ∧
      Req3Cells y.mem F (x.regs pk1) (x.regs pk2) (x.regs px1) (x.regs px2) (x.regs pq1)
        (x.regs pq2) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 56), j ≠ ta → j ≠ tb → j ≠ tc → j ≠ res → j ≠ frontier →
        y.regs j = x.regs j := by
  have hfs : ∀ i, i ≤ 13 → Fits w (F + i) := fun i hi => hfit.of_le (by omega)
  have f1 := hfs 1 (by omega)
  have f2 := hfs 2 (by omega)
  have f3 := hfs 3 (by omega)
  have f4 := hfs 4 (by omega)
  have f5 := hfs 5 (by omega)
  have f6 := hfs 6 (by omega)
  have f7 := hfs 7 (by omega)
  have f8 := hfs 8 (by omega)
  have f9 := hfs 9 (by omega)
  have f10 := hfs 10 (by omega)
  have f11 := hfs 11 (by omega)
  have f12 := hfs 12 (by omega)
  unfold req3
  wram_exec [hF, h0, h1]
  refine ⟨by wram_simp, by wram_simp, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun a ha => by wram_simp, fun j a₁ a₂ a₃ a₄ a₅ => by wram_simp⟩ <;> wram_simp

/-- **The outcome of the resumption of Step 3 after the first lattice call**: at the frontier
`F`, the request `[0, →K₂, →K₂']` (`F, F + 1, F + 2`), the state `second` `[1, →C₁, →X, →X']`
(`F + 3, …, F + 6`), its wrapper `[0, F + 3]` (`F + 7, F + 8`) and the outcome record
`[0, F, F + 7]` (`F + 9, …, F + 11`), from the registers `pq1`, `pq2`, `pcA`, `px1`, `px2`; the
frontier moves to `F + 12`. -/
def req3b {z : ℕ} : Code .standard (z + 56) := ram[
  tb ← frontier; *tb ← cZero; tb ← tb + cOne; *tb ← pq1; tb ← tb + cOne; *tb ← pq2;
  tb ← tb + cOne; tc ← tb;
  *tb ← cOne; tb ← tb + cOne; *tb ← pcA; tb ← tb + cOne; *tb ← px1; tb ← tb + cOne; *tb ← px2;
  tb ← tb + cOne; ta ← tb; *tb ← cZero; tb ← tb + cOne; *tb ← tc;
  tb ← tb + cOne; res ← tb; *tb ← cZero; tb ← tb + cOne; *tb ← frontier; tb ← tb + cOne; *tb ← ta;
  frontier ← tb + cOne ]

/-- The twelve cells written by `req3b` at `F`. -/
def Req3bCells (m : ℕ → ℕ) (F pQ pQ' pC pX pX' : ℕ) : Prop :=
  m F = 0 ∧ m (F + 1) = pQ ∧ m (F + 2) = pQ' ∧ m (F + 3) = 1 ∧ m (F + 4) = pC ∧
    m (F + 5) = pX ∧ m (F + 6) = pX' ∧ m (F + 7) = 0 ∧ m (F + 8) = F + 3 ∧ m (F + 9) = 0 ∧
    m (F + 10) = F ∧ m (F + 11) = F + 7

/-- `req3b` writes its twelve cells at the frontier `F`, within `40` instructions. -/
theorem req3b_exec {w z : ℕ} (x : Data (z + 56)) {F : ℕ} (hF : x.regs frontier = F)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (hfit : Fits w (F + 12)) :
    ∃ y, ExecWithin w req3b x y 40 ∧ y.regs res = F + 9 ∧ y.regs frontier = F + 12 ∧
      Req3bCells y.mem F (x.regs pq1) (x.regs pq2) (x.regs pcA) (x.regs px1) (x.regs px2) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 56), j ≠ ta → j ≠ tb → j ≠ tc → j ≠ res → j ≠ frontier →
        y.regs j = x.regs j := by
  have hfs : ∀ i, i ≤ 12 → Fits w (F + i) := fun i hi => hfit.of_le (by omega)
  have f1 := hfs 1 (by omega)
  have f2 := hfs 2 (by omega)
  have f3 := hfs 3 (by omega)
  have f4 := hfs 4 (by omega)
  have f5 := hfs 5 (by omega)
  have f6 := hfs 6 (by omega)
  have f7 := hfs 7 (by omega)
  have f8 := hfs 8 (by omega)
  have f9 := hfs 9 (by omega)
  have f10 := hfs 10 (by omega)
  have f11 := hfs 11 (by omega)
  unfold req3b
  wram_exec [hF, h0, h1]
  refine ⟨by wram_simp, by wram_simp, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun a ha => by wram_simp, fun j a₁ a₂ a₃ a₄ a₅ => by wram_simp⟩ <;> wram_simp

/-- **The arguments of Step 4**: the record `[D, →X, →X', →W, →W']` at the frontier `F` from
`dd`, `px1`, `px2`, `pw1`, `pw2`, its address in `pst`; the frontier moves to `F + 5`. -/
def arg4Rec {z : ℕ} : Code .standard (z + 56) := ram[
  pst ← frontier; tb ← frontier; *tb ← dd; tb ← tb + cOne; *tb ← px1; tb ← tb + cOne; *tb ← px2;
  tb ← tb + cOne; *tb ← pw1; tb ← tb + cOne; *tb ← pw2; frontier ← tb + cOne ]

/-- `arg4Rec` writes its five cells at the frontier `F`, within `12` instructions. -/
theorem arg4Rec_exec {w z : ℕ} (x : Data (z + 56)) {F : ℕ} (hF : x.regs frontier = F)
    (h1 : x.regs cOne = 1) (hfit : Fits w (F + 5)) :
    ∃ y, ExecWithin w arg4Rec x y 12 ∧ y.regs pst = F ∧ y.regs frontier = F + 5 ∧
      y.mem F = x.regs dd ∧ y.mem (F + 1) = x.regs px1 ∧ y.mem (F + 2) = x.regs px2 ∧
      y.mem (F + 3) = x.regs pw1 ∧ y.mem (F + 4) = x.regs pw2 ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 56), j ≠ tb → j ≠ pst → j ≠ frontier → y.regs j = x.regs j := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  have f3 : Fits w (F + 3) := hfit.of_le (by omega)
  have f4 : Fits w (F + 4) := hfit.of_le (by omega)
  unfold arg4Rec
  wram_exec [hF, h1]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, fun a ha => by wram_simp, fun j a₁ a₂ a₃ => by wram_simp⟩

/-- **The arguments of Step 5**: the record `[D, →X, →X', →ρ, →ρ']` at the frontier `F` from
`dd`, `px1`, `px2`, `pr1`, `pr2`, its address in `pst`; the frontier moves to `F + 5`. -/
def arg5Rec {z : ℕ} : Code .standard (z + 56) := ram[
  pst ← frontier; tb ← frontier; *tb ← dd; tb ← tb + cOne; *tb ← px1; tb ← tb + cOne; *tb ← px2;
  tb ← tb + cOne; *tb ← pr1; tb ← tb + cOne; *tb ← pr2; frontier ← tb + cOne ]

/-- `arg5Rec` writes its five cells at the frontier `F`, within `12` instructions. -/
theorem arg5Rec_exec {w z : ℕ} (x : Data (z + 56)) {F : ℕ} (hF : x.regs frontier = F)
    (h1 : x.regs cOne = 1) (hfit : Fits w (F + 5)) :
    ∃ y, ExecWithin w arg5Rec x y 12 ∧ y.regs pst = F ∧ y.regs frontier = F + 5 ∧
      y.mem F = x.regs dd ∧ y.mem (F + 1) = x.regs px1 ∧ y.mem (F + 2) = x.regs px2 ∧
      y.mem (F + 3) = x.regs pr1 ∧ y.mem (F + 4) = x.regs pr2 ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 56), j ≠ tb → j ≠ pst → j ≠ frontier → y.regs j = x.regs j := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  have f3 : Fits w (F + 3) := hfit.of_le (by omega)
  have f4 : Fits w (F + 4) := hfit.of_le (by omega)
  unfold arg5Rec
  wram_exec [hF, h1]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, fun a ha => by wram_simp, fun j a₁ a₂ a₃ => by wram_simp⟩

/-- **The relabelled outcome of a call of Step 4 or 5**: for the outcome record `[0, →r, →s]` at
`pyd`, the wrapper `[k, →s]` at the frontier `F` (with `k` in the register `kr`) and the record
`[0, →r, F]` at `F + 2`; the frontier moves to `F + 5`. -/
def liftCall {z : ℕ} (kr : Fin (z + 56)) : Code .standard (z + 56) := ram[
  tb ← pyd + cTwo; tb ← *tb; tc ← pyd + cOne; tc ← *tc;
  *frontier ← kr; ta ← frontier + cOne; *ta ← tb; ta ← ta + cOne; res ← ta;
  *ta ← cZero; ta ← ta + cOne; *ta ← tc; ta ← ta + cOne; *ta ← frontier;
  frontier ← ta + cOne ]

/-- `liftCall kr` writes its five cells at the frontier `F`, within `15` instructions. -/
theorem liftCall_exec {w z : ℕ} (x : Data (z + 56)) (kr : Fin (z + 56)) {F P : ℕ}
    (hkb : kr ≠ tb) (hkc : kr ≠ tc) (hF : x.regs frontier = F)
    (hP : x.regs pyd = P) (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (hPF : P + 2 < F) (hfit : Fits w (F + 5)) :
    ∃ y, ExecWithin w (liftCall kr) x y 15 ∧ y.regs res = F + 2 ∧ y.regs frontier = F + 5 ∧
      y.mem F = x.regs kr ∧ y.mem (F + 1) = x.mem (P + 2) ∧ y.mem (F + 2) = 0 ∧
      y.mem (F + 3) = x.mem (P + 1) ∧ y.mem (F + 4) = F ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 56), j ≠ ta → j ≠ tb → j ≠ tc → j ≠ res → j ≠ frontier →
        y.regs j = x.regs j := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  have f3 : Fits w (F + 3) := hfit.of_le (by omega)
  have f4 : Fits w (F + 4) := hfit.of_le (by omega)
  have fP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have fP2 : Fits w (P + 2) := hfit.of_le (by omega)
  unfold liftCall
  wram_exec [hF, hP, h0, h1, h2]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, fun a ha => by wram_simp, fun j a₁ a₂ a₃ a₄ a₅ => by wram_simp⟩

/-- The cells written by `liftCall` hold the relabelled outcome `call r (g s)`. -/
theorem yieldAt_liftCall {R : CoRep n n'} {σ τ : Type} {S : MemRep σ} {S' : MemRep τ}
    {g : σ → τ} {k : ℕ} (hwrap : ∀ {w : ℕ} {m : ℕ → ℕ} {q f : ℕ} {s : σ}, q + 1 < f → m q = k →
      S.At w m (m (q + 1)) s f → S'.At w m q (g s) f)
    {w : ℕ} {m₀ m : ℕ → ℕ} {F pR pS : ℕ} {rq : Req n n'} {st : σ} (c0 : m F = k)
    (c1 : m (F + 1) = pS) (c2 : m (F + 2) = 0) (c3 : m (F + 3) = pR) (c4 : m (F + 4) = F)
    (hm : ∀ a < F, m a = m₀ a) (hr : R.ReqAt.At w m₀ pR rq F) (hs : S.At w m₀ pS st F) :
    YieldAt R S' w m (F + 2) (.call rq (g st)) (F + 5) := by
  refine ⟨by omega, c2, ?_, ?_⟩
  · rw [show F + 2 + 1 = F + 3 by omega, c3]
    exact R.ReqAt.mono (R.ReqAt.mono_mem hr hm) (by omega)
  · rw [show F + 2 + 2 = F + 4 by omega, c4]
    exact hwrap (by omega) c0 (by rw [c1]; exact S.mono (S.mono_mem hs hm) (by omega))

/-- **Relabelling the outcome of Step 4 or 5**: for the outcome record at `pyd` of a transition of
a summand, on `call r s` (tag `0`) the wrapper and the new record (`liftCall`); on `done a` the
record itself. -/
def lift {z : ℕ} (kr : Fin (z + 56)) : Code .standard (z + 56) := ram[
  ta ← *pyd; if ta = cZero then [ ⟪liftCall kr⟫ ] else [ res ← pyd ] ]

/-- `lift kr` relabels the outcome record at `pyd` of a summand: from `y` (in the representation
`S` of the summand's states) it writes `mapYield g y` (in the representation `S'`), within `20`
instructions and `5` cells, provided a wrapper `[k, →s]` represents `g s`. -/
theorem lift_exec {R : CoRep n n'} {σ τ : Type} {S : MemRep σ} {S' : MemRep τ} {g : σ → τ}
    {k : ℕ} (hwrap : ∀ {w : ℕ} {m : ℕ → ℕ} {q f : ℕ} {s : σ}, q + 1 < f → m q = k →
      S.At w m (m (q + 1)) s f → S'.At w m q (g s) f)
    {w z : ℕ} (x : Data (z + 56)) (kr : Fin (z + 56)) {F : ℕ} {y : Yield σ n n'}
    (hka : kr ≠ ta) (hkb : kr ≠ tb) (hkc : kr ≠ tc) (hkr : x.regs kr = k)
    (hF : x.regs frontier = F) (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1)
    (h2 : x.regs cTwo = 2) (hY : YieldAt R S w x.mem (x.regs pyd) y F)
    (hfit : Fits w (F + 5)) :
    ∃ y', ExecWithin w (lift kr) x y' 20 ∧
      YieldAt R S' w y'.mem (y'.regs res) (Machine.mapYield g y) (y'.regs frontier) ∧
      F ≤ y'.regs frontier ∧ y'.regs frontier ≤ F + 5 ∧ (∀ a < F, y'.mem a = x.mem a) ∧
      ∀ j : Fin (z + 56), j ≠ ta → j ≠ tb → j ≠ tc → j ≠ res → j ≠ frontier →
        y'.regs j = x.regs j := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pyd = p := ⟨_, rfl⟩
  rw [hP] at hY
  cases y with
  | call rq st =>
    obtain ⟨hp, ht, hr, hs⟩ := hY
    unfold lift
    wram_exec [hP, ht, h0]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : ∀ j : Fin (z + 56), j ≠ ta → x₁.regs j = x.regs j := by
      intro j hj; subst hx₁; wram_simp
    wram_call (liftCall_exec x₁ kr hkb hkc ((e₁ _ (by simp)).trans hF)
      ((e₁ _ (by simp)).trans hP) ((e₁ _ (by simp)).trans h0) ((e₁ _ (by simp)).trans h1)
      ((e₁ _ (by simp)).trans h2) hp hfit) with y ⟨hres, hfr, c0, c1, c2, c3, c4, hmem, hregs⟩
    refine ⟨by omega, ?_, by omega, by omega, fun a ha => by rw [hmem a ha, em₁],
      fun j a₁ a₂ a₃ a₄ a₅ => ?_⟩
    · rw [hres, hfr, Machine.mapYield_call]
      rw [e₁ kr hka, hkr] at c0
      rw [em₁] at c1 c3
      exact yieldAt_liftCall hwrap (m₀ := x.mem) c0 c1 c2 c3 c4 (fun a ha => by rw [hmem a ha, em₁])
        hr hs
    · rw [hregs j a₁ a₂ a₃ a₄ a₅, e₁ j a₁]
  | done a =>
    obtain ⟨hp, ht, ha⟩ := hY
    have ht' : x.mem P ≠ 0 := by rw [ht]; omega
    unfold lift
    wram_exec [hP, ht', h0]
    exact ⟨⟨by wram_simp; omega, by wram_simp; exact ht, by wram_simp; rw [hF]; exact ha⟩,
      by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp,
      fun j a₁ a₂ a₃ a₄ a₅ => by wram_simp⟩

/-- The cells written by `req3` hold the outcome of the start of Step 3, relabelled into the
states of the shell step. -/
theorem yieldAt_req3 {O : SquareHNFOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {R : CoRep n n'} (hR : Compat R G G') {σ₄ σ₅ : Type}
    (S4 : MemRep σ₄) (S5 : MemRep σ₅) {w : ℕ} {m₀ m : ℕ → ℕ} {F pK pK' pX pX' pQ pQ' : ℕ}
    {X : List (Vec n)} {X' : List (Vec n')} {W : List (Vec n)} {W' : List (Vec n')}
    (hc : Req3Cells m F pK pK' pX pX' pQ pQ') (hm : ∀ a < F, m a = m₀ a)
    (hK : VecListAt w m₀ pK
      (sectionBasis (LatticeCoW.hermiteOf O) G (spanBasis (LatticeCoW.hermiteOf O) X) W).get F)
    (hK' : VecListAt w m₀ pK'
      (sectionBasis (LatticeCoW.hermiteOf O) G' (spanBasis (LatticeCoW.hermiteOf O) X') W').get F)
    (hX : VecListAt w m₀ pX X.get F) (hX' : VecListAt w m₀ pX' X'.get F)
    (hQ : VecListAt w m₀ pQ
      (projBasis (LatticeCoW.hermiteOf O) G (spanBasis (LatticeCoW.hermiteOf O) X) W).get F)
    (hQ' : VecListAt w m₀ pQ'
      (projBasis (LatticeCoW.hermiteOf O) G' (spanBasis (LatticeCoW.hermiteOf O) X') W').get F) :
    YieldAt R (sumRep (step3Rep O G G') S4 S5) w m (F + 10)
      (Machine.mapYield Sum.inl (step3CoStart (LatticeCoW.hermiteOf O) G G' X X' W W'))
      (F + 13) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hc
  have mv : ∀ {p r k' : ℕ} {V : Fin r → Fin k' → ℚ}, VecListAt w m₀ p V F →
      VecListAt w m p V (F + 13) := fun h =>
    Proj.vecListAt_mono (h.mono_mem fun a ha => hm a ha) (by omega)
  have e : Machine.mapYield Sum.inl (step3CoStart (LatticeCoW.hermiteOf O) G G' X X' W W') =
      (.call (.lattice
        (sectionBasis (LatticeCoW.hermiteOf O) G (spanBasis (LatticeCoW.hermiteOf O) X) W)
        (sectionBasis (LatticeCoW.hermiteOf O) G' (spanBasis (LatticeCoW.hermiteOf O) X') W'))
        (Sum.inl (.first X X' W W')) : Yield (Step3CoState n n' ⊕ σ₄ ⊕ σ₅) n n') := rfl
  rw [e]
  refine ⟨by omega, c10, ?_, ?_⟩
  · rw [show F + 10 + 1 = F + 11 by omega, c11]
    have li₁ := linearIndependent_sectionBasis (LatticeCoW.hermiteOf O) G
      (spanBasis (LatticeCoW.hermiteOf O) X) W
    have li₂ := linearIndependent_sectionBasis (LatticeCoW.hermiteOf O) G'
      (spanBasis (LatticeCoW.hermiteOf O) X') W'
    have k₁ := mv hK
    have k₂ := mv hK'
    rw [← c1] at k₁
    rw [← c2] at k₂
    exact hR.lattice c0 (by omega) k₁ k₂ li₁ li₂
  · rw [show F + 10 + 2 = F + 12 by omega, c12]
    refine ⟨by omega, c8, ?_⟩
    rw [show F + 8 + 1 = F + 9 by omega, c9]
    exact ⟨by omega, c3, by rw [c4]; exact mv hX, by rw [c5]; exact mv hX',
      by rw [c6]; exact mv hQ, by rw [c7]; exact mv hQ'⟩

/-- The cells written by `req3b` hold the outcome of the resumption of Step 3 after a nonempty
first answer `C₁`, relabelled into the states of the shell step. -/
theorem yieldAt_req3b {PF : PointFilter} {O : SquareHNFOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {R : CoRep n n'} (hR : Compat R G G') {σ₄ σ₅ : Type}
    (S4 : MemRep σ₄) (S5 : MemRep σ₅) {w : ℕ} {m₀ m : ℕ → ℕ} {F pQ pQ' pC pX pX' : ℕ}
    {X : List (Vec n)} {X' : List (Vec n')} {W : List (Vec n)} {W' : List (Vec n')}
    {C₁ : CosetF n n'} (hc : Req3bCells m F pQ pQ' pC pX pX') (hm : ∀ a < F, m a = m₀ a)
    (hQ : VecListAt w m₀ pQ
      (projBasis (LatticeCoW.hermiteOf O) G (spanBasis (LatticeCoW.hermiteOf O) X) W).get F)
    (hQ' : VecListAt w m₀ pQ'
      (projBasis (LatticeCoW.hermiteOf O) G' (spanBasis (LatticeCoW.hermiteOf O) X') W').get F)
    (hC : CosetAt w m₀ pC C₁ F) (hX : VecListAt w m₀ pX X.get F)
    (hX' : VecListAt w m₀ pX' X'.get F) :
    YieldAt R (sumRep (step3Rep O G G') S4 S5) w m (F + 9)
      (Machine.mapYield Sum.inl
        (step3CoResume PF (LatticeCoW.hermiteOf O) G G' (.first X X' W W') (some C₁)))
      (F + 12) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hc
  have mv : ∀ {p r k' : ℕ} {V : Fin r → Fin k' → ℚ}, VecListAt w m₀ p V F →
      VecListAt w m p V (F + 12) := fun h =>
    Proj.vecListAt_mono (h.mono_mem fun a ha => hm a ha) (by omega)
  have e : Machine.mapYield Sum.inl
      (step3CoResume PF (LatticeCoW.hermiteOf O) G G' (.first X X' W W') (some C₁)) =
      (.call (.lattice
        (projBasis (LatticeCoW.hermiteOf O) G (spanBasis (LatticeCoW.hermiteOf O) X) W)
        (projBasis (LatticeCoW.hermiteOf O) G' (spanBasis (LatticeCoW.hermiteOf O) X') W'))
        (Sum.inl (.second C₁ X X')) : Yield (Step3CoState n n' ⊕ σ₄ ⊕ σ₅) n n') := rfl
  rw [e]
  refine ⟨by omega, c9, ?_, ?_⟩
  · rw [show F + 9 + 1 = F + 10 by omega, c10]
    have li₁ := linearIndependent_projBasis (LatticeCoW.hermiteOf O) G
      (spanBasis (LatticeCoW.hermiteOf O) X) W
    have li₂ := linearIndependent_projBasis (LatticeCoW.hermiteOf O) G'
      (spanBasis (LatticeCoW.hermiteOf O) X') W'
    have k₁ := mv hQ
    have k₂ := mv hQ'
    rw [← c1] at k₁
    rw [← c2] at k₂
    exact hR.lattice c0 (by omega) k₁ k₂ li₁ li₂
  · rw [show F + 9 + 2 = F + 11 by omega, c11]
    refine ⟨by omega, c7, ?_⟩
    rw [show F + 7 + 1 = F + 8 by omega, c8]
    exact ⟨by omega, c3, by rw [c4]; exact (hC.mono_mem fun a ha => hm a ha).mono (by omega),
      by rw [c5]; exact mv hX, by rw [c6]; exact mv hX'⟩

/-! ### Banks of the called programs -/

section Banks

variable {R : CoRep n n'} {PF : PointFilter} {O : SquareHNFOracle} {GO : GraphIsoOracle}
  {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {c4 : StepCo (Machine.Step4Args n n') n n'} {c5 : StepCo (Machine.Step5Args n n') n n'}

/-- The bank of the called programs: registers `0, …, zone K - 1` (each called program runs in a
prefix of it, through `Fin.castLE`). -/
def zone (K : ShellCodes R PF O GO SO G G' c4 c5) : ℕ :=
  K.CH.r + K.CS.r + K.CG.r + K.P.r + K.S.T4.r + K.S.T5.r + 500

/-- A bank register below `zone` is not a register of this file. -/
theorem castLE_ne_of_le {k N : ℕ} {h : k ≤ N + 56} (hk : k ≤ N) (i : Fin k) {q : Fin (N + 56)}
    (hq : N ≤ (q : ℕ)) : Fin.castLE h i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [Fin.val_castLE] at h₁
  have := i.2
  omega

/-- The bank of `SpanBasisW`. -/
def bSpan (K : ShellCodes R PF O GO SO G G' c4 c5) :
    Fin (K.CH.r + 170) → Fin (zone K + 56) := Fin.castLE (by unfold zone; omega)
/-- The bank of `BranchW`. -/
def bBranch (K : ShellCodes R PF O GO SO G G' c4 c5) :
    Fin (32 + (16 + (186 + K.CS.r))) → Fin (zone K + 56) := Fin.castLE (by unfold zone; omega)
/-- The bank of `BaseCaseW`. -/
def bBase (K : ShellCodes R PF O GO SO G G' c4 c5) :
    Fin (BaseCosetsW.BaseCaseW.R K.CG K.CH) → Fin (zone K + 56) :=
  Fin.castLE (by unfold zone BaseCosetsW.BaseCaseW.R; omega)
/-- The bank of `SectionBasisW` and `ProjBasisW`. -/
def bSect (K : ShellCodes R PF O GO SO G G' c4 c5) :
    Fin (K.CH.r + 200) → Fin (zone K + 56) := Fin.castLE (by unfold zone; omega)
/-- The bank of `ProdW`. -/
def bProd (K : ShellCodes R PF O GO SO G G' c4 c5) : Fin 56 → Fin (zone K + 56) :=
  Fin.castLE (by unfold zone; omega)
/-- The bank of `WithRepW`. -/
def bWith (K : ShellCodes R PF O GO SO G G' c4 c5) : Fin 8 → Fin (zone K + 56) :=
  Fin.castLE (by unfold zone; omega)
/-- The bank of `RebaseSpanW`. -/
def bReb (K : ShellCodes R PF O GO SO G G' c4 c5) :
    Fin (K.CH.r + 409) → Fin (zone K + 56) := Fin.castLE (by unfold zone; omega)
/-- The bank of the point filter. -/
def bPF (K : ShellCodes R PF O GO SO G G' c4 c5) : Fin K.P.r → Fin (zone K + 56) :=
  Fin.castLE (by unfold zone; omega)
/-- The bank of the code of Step 4. -/
def bT4 (K : ShellCodes R PF O GO SO G G' c4 c5) : Fin K.S.T4.r → Fin (zone K + 56) :=
  Fin.castLE (by unfold zone; omega)
/-- The bank of the code of Step 5. -/
def bT5 (K : ShellCodes R PF O GO SO G G' c4 c5) : Fin K.S.T5.r → Fin (zone K + 56) :=
  Fin.castLE (by unfold zone; omega)
/-- The bank of the singleton records (`SingletonsW`, 16 registers). -/
def bSing (K : ShellCodes R PF O GO SO G G' c4 c5) : Fin 16 → Fin (zone K + 56) :=
  Fin.castLE (by unfold zone; omega)

/-- The bank `bSpan` is injective. -/
theorem bSpan_injective (K : ShellCodes R PF O GO SO G G' c4 c5) : (bSpan K).Injective :=
  Fin.castLE_injective _
/-- The bank `bBranch` is injective. -/
theorem bBranch_injective (K : ShellCodes R PF O GO SO G G' c4 c5) : (bBranch K).Injective :=
  Fin.castLE_injective _
/-- The bank `bBase` is injective. -/
theorem bBase_injective (K : ShellCodes R PF O GO SO G G' c4 c5) : (bBase K).Injective :=
  Fin.castLE_injective _
/-- The bank `bSect` is injective. -/
theorem bSect_injective (K : ShellCodes R PF O GO SO G G' c4 c5) : (bSect K).Injective :=
  Fin.castLE_injective _
/-- The bank `bProd` is injective. -/
theorem bProd_injective (K : ShellCodes R PF O GO SO G G' c4 c5) : (bProd K).Injective :=
  Fin.castLE_injective _
/-- The bank `bWith` is injective. -/
theorem bWith_injective (K : ShellCodes R PF O GO SO G G' c4 c5) : (bWith K).Injective :=
  Fin.castLE_injective _
/-- The bank `bReb` is injective. -/
theorem bReb_injective (K : ShellCodes R PF O GO SO G G' c4 c5) : (bReb K).Injective :=
  Fin.castLE_injective _
/-- The bank `bPF` is injective. -/
theorem bPF_injective (K : ShellCodes R PF O GO SO G G' c4 c5) : (bPF K).Injective :=
  Fin.castLE_injective _
/-- The bank `bT4` is injective. -/
theorem bT4_injective (K : ShellCodes R PF O GO SO G G' c4 c5) : (bT4 K).Injective :=
  Fin.castLE_injective _
/-- The bank `bT5` is injective. -/
theorem bT5_injective (K : ShellCodes R PF O GO SO G G' c4 c5) : (bT5 K).Injective :=
  Fin.castLE_injective _
/-- The bank `bSing` is injective. -/
theorem bSing_injective (K : ShellCodes R PF O GO SO G G' c4 c5) : (bSing K).Injective :=
  Fin.castLE_injective _

/-- The registers from `zone` on lie outside the bank of `SpanBasisW`. -/
theorem bSpan_ne (K : ShellCodes R PF O GO SO G G' c4 c5) (i : Fin (K.CH.r + 170))
    {q : Fin (zone K + 56)} (hq : zone K ≤ (q : ℕ)) : bSpan K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq
/-- The registers from `zone` on lie outside the bank of `BranchW`. -/
theorem bBranch_ne (K : ShellCodes R PF O GO SO G G' c4 c5) (i : Fin (32 + (16 + (186 + K.CS.r))))
    {q : Fin (zone K + 56)} (hq : zone K ≤ (q : ℕ)) : bBranch K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq
/-- The registers from `zone` on lie outside the bank of `BaseCaseW`. -/
theorem bBase_ne (K : ShellCodes R PF O GO SO G G' c4 c5)
    (i : Fin (BaseCosetsW.BaseCaseW.R K.CG K.CH)) {q : Fin (zone K + 56)}
    (hq : zone K ≤ (q : ℕ)) : bBase K i ≠ q :=
  castLE_ne_of_le (by unfold zone BaseCosetsW.BaseCaseW.R; omega) i hq
/-- The registers from `zone` on lie outside the bank of `SectionBasisW` and `ProjBasisW`. -/
theorem bSect_ne (K : ShellCodes R PF O GO SO G G' c4 c5) (i : Fin (K.CH.r + 200))
    {q : Fin (zone K + 56)} (hq : zone K ≤ (q : ℕ)) : bSect K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq
/-- The registers from `zone` on lie outside the bank of `ProdW`. -/
theorem bProd_ne (K : ShellCodes R PF O GO SO G G' c4 c5) (i : Fin 56)
    {q : Fin (zone K + 56)} (hq : zone K ≤ (q : ℕ)) : bProd K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq
/-- The registers from `zone` on lie outside the bank of `WithRepW`. -/
theorem bWith_ne (K : ShellCodes R PF O GO SO G G' c4 c5) (i : Fin 8)
    {q : Fin (zone K + 56)} (hq : zone K ≤ (q : ℕ)) : bWith K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq
/-- The registers from `zone` on lie outside the bank of `RebaseSpanW`. -/
theorem bReb_ne (K : ShellCodes R PF O GO SO G G' c4 c5) (i : Fin (K.CH.r + 409))
    {q : Fin (zone K + 56)} (hq : zone K ≤ (q : ℕ)) : bReb K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq
/-- The registers from `zone` on lie outside the bank of the point filter. -/
theorem bPF_ne (K : ShellCodes R PF O GO SO G G' c4 c5) (i : Fin K.P.r)
    {q : Fin (zone K + 56)} (hq : zone K ≤ (q : ℕ)) : bPF K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq
/-- The registers from `zone` on lie outside the bank of the code of Step 4. -/
theorem bT4_ne (K : ShellCodes R PF O GO SO G G' c4 c5) (i : Fin K.S.T4.r)
    {q : Fin (zone K + 56)} (hq : zone K ≤ (q : ℕ)) : bT4 K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq
/-- The registers from `zone` on lie outside the bank of the code of Step 5. -/
theorem bT5_ne (K : ShellCodes R PF O GO SO G G' c4 c5) (i : Fin K.S.T5.r)
    {q : Fin (zone K + 56)} (hq : zone K ≤ (q : ℕ)) : bT5 K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq
/-- The registers from `zone` on lie outside the bank of `SingletonsW`. -/
theorem bSing_ne (K : ShellCodes R PF O GO SO G G' c4 c5) (i : Fin 16)
    {q : Fin (zone K + 56)} (hq : zone K ≤ (q : ℕ)) : bSing K i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq

end Banks

/-! ### Integral bases of spans: `span1` -/

section Span

variable {R : CoRep n n'} {PF : PointFilter} {O : SquareHNFOracle} {GO : GraphIsoOracle}
  {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {c4 : StepCo (Machine.Step4Args n n') n n'} {c5 : StepCo (Machine.Step5Args n n') n n'}

/-- The instruction bound (and allocation) of `span1` on the list `L`. -/
def spanCost (CH : SquareHNFCode O) {m : ℕ} (L : List (Vec m)) : ℕ :=
  SpanBasisW.time CH L + SpanBasisW.alloc CH L + 10

/-- **An integral basis of the span** of the list at `sb` (`SpanBasisW`), result in `so`. -/
def span1 (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (.op (.copy (bSpan K (SpanBasisW.pv K.CH)) sb)) <|
  .seq (.op (.copy (bSpan K (SpanBasisW.beta K.CH)) beta)) <|
  .seq (.op (.copy (bSpan K (SpanBasisW.half K.CH)) half)) <|
  .seq (.op (.copy (bSpan K (SpanBasisW.frontier K.CH)) frontier)) <|
  .seq ((SpanBasisW.program K.CH).rename (bSpan K)) <|
  .seq (.op (.copy so (bSpan K (SpanBasisW.res K.CH)))) <|
  .op (.copy frontier (bSpan K (SpanBasisW.frontier K.CH)))

/-- **An integral basis of the span on the word RAM**: for a list `L` at `sb` below the frontier
`f`, `span1` leaves `spanBasis (hermiteOf O) L` at `so`, within `spanCost K.CH L` instructions and
cells; memory below `f` and the registers from `zone` on other than `so` and the frontier are
unchanged. -/
theorem span1_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {m : ℕ} {L : List (Vec m)} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hL : VecListAt w x.mem (x.regs sb) L.get f) (hfit : Fits w (f + spanCost K.CH L)) :
    ∃ y, ExecWithin w (span1 K) x y (spanCost K.CH L) ∧
      VecListAt w y.mem (y.regs so) (spanBasis (LatticeCoW.hermiteOf O) L).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + spanCost K.CH L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ so → j ≠ frontier → y.regs j = x.regs j := by
  have hT : spanCost K.CH L = SpanBasisW.time K.CH L + SpanBasisW.alloc K.CH L + 10 := rfl
  have o₁ : ∀ i, bSpan K i ≠ beta := fun i => bSpan_ne K i (by simp)
  have o₂ : ∀ i, bSpan K i ≠ half := fun i => bSpan_ne K i (by simp)
  have o₃ : ∀ i, bSpan K i ≠ frontier := fun i => bSpan_ne K i (by simp)
  have o₄ : ∀ i, bSpan K i ≠ so := fun i => bSpan_ne K i (by simp)
  have o₅ : ∀ i, bSpan K i ≠ sb := fun i => bSpan_ne K i (by simp)
  have hinj := bSpan_injective K
  have u₁ : ((SpanBasisW.pv K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 150 := rfl
  have u₂ : ((SpanBasisW.beta K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 151 := rfl
  have u₃ : ((SpanBasisW.half K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 152 := rfl
  have u₄ : ((SpanBasisW.frontier K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 153 := rfl
  have u₅ : ((SpanBasisW.res K.CH : Fin (K.CH.r + 170)) : ℕ) = K.CH.r + 154 := rfl
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs sb = p := ⟨_, rfl⟩
  rw [hPL] at hL
  unfold span1
  wram_exec [hPL, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bSpan K (SpanBasisW.pv K.CH)) = PL := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bSpan K (SpanBasisW.beta K.CH)) = radix w := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bSpan K (SpanBasisW.half K.CH)) = w / 2 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bSpan K (SpanBasisW.frontier K.CH)) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bSpan_ne K (SpanBasisW.pv K.CH) hq
    have n₂ := bSpan_ne K (SpanBasisW.beta K.CH) hq
    have n₃ := bSpan_ne K (SpanBasisW.half K.CH) hq
    have n₄ := bSpan_ne K (SpanBasisW.frontier K.CH) hq
    subst hx₁; wram_simp
  wram_call (SpanBasisW.exec K.CH hw (x₁.comap (bSpan K)) a₂ a₃ a₄
    (by show VecListAt w x₁.mem (x₁.regs (bSpan K (SpanBasisW.pv K.CH))) _ f
        rw [a₁, em₁]; exact hL)
    (hfit.of_le (by rw [hT]; omega)))
    renamed (bSpan_injective K) with y₁ ⟨⟨hSB₁, -, -, hF0₁, hF₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨PS, hPS⟩ : ∃ p, y₁.regs (bSpan K (SpanBasisW.res K.CH)) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bSpan K (SpanBasisW.frontier K.CH)) = F := ⟨_, rfl⟩
  rw [hPS, hF₁r] at hSB₁
  rw [hF₁r] at hF0₁ hF₁
  have hfr₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bSpan_ne K j hq).trans (g₁ q hq)
  wram_exec [hPS, hF₁r]
  refine ⟨by wram_simp; exact hSB₁, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

end Span

/-! ### The singleton records of a point list: `SingletonsW` -/

namespace SingletonsW

/-- The address of the list `X` (`VecListAt`; preserved). -/
abbrev px : Fin 16 := 0
/-- The frontier. -/
abbrev frontier : Fin 16 := 1
/-- The result: the address of the record list, the initial frontier. -/
abbrev res : Fin 16 := 2
/-- Constant one. -/
abbrev one : Fin 16 := 3
/-- Constant two. -/
abbrev two : Fin 16 := 4
/-- Constant zero. -/
abbrev zero : Fin 16 := 5
/-- The number of points. -/
abbrev nn : Fin 16 := 7
/-- The dimension. -/
abbrev kk : Fin 16 := 8
/-- The counter. -/
abbrev ii : Fin 16 := 9
/-- The address of the current pointer cell of the list. -/
abbrev hdr : Fin 16 := 10
/-- The address of the current record. -/
abbrev rec : Fin 16 := 11
/-- Scratch. -/
abbrev t : Fin 16 := 12
/-- Scratch. -/
abbrev s : Fin 16 := 13
/-- Scratch. -/
abbrev ptr : Fin 16 := 14
/-- The address of the first pointer cell of the list. -/
abbrev base : Fin 16 := 15

/-- One record: the pointer cell, the record `[0, →T]` and the one-vector list `T = [1, k, →xᵢ]`
(five cells at `rec`, the vector shared with `X`); `rec` then points past them. -/
def body : Code .standard 16 := ram[
  hdr ← base + ii; *hdr ← rec;
  *rec ← zero; t ← rec + one; s ← rec + two; *t ← s;
  *s ← one; t ← s + one; *t ← kk;
  t ← t + one; ptr ← px + two; ptr ← ptr + ii; ptr ← *ptr; *t ← ptr;
  rec ← t + one; ii ← ii + one ]

/-- **The singleton records** `X.map fun x => (0, [x])` of the list at `px`, at the frontier:
the list `[A, →r₀, …, →r_{A-1}]` and then the records, five cells each. -/
def program : Code .standard 16 := ram[
  one ← #1; two ← #2; zero ← #0;
  nn ← *px; t ← px + one; kk ← *t;
  res ← frontier; *res ← nn; base ← res + one; rec ← base + nn; ii ← #0;
  while ii < nn do [ ⟪body⟫ ];
  frontier ← rec ]

/-- The instruction bound for `A` points. -/
def time (A : ℕ) : ℕ := 18 * A + 20

/-- The cells allocated for `A` points. -/
def alloc (A : ℕ) : ℕ := 6 * A + 1

/-- The invariant of the loop after `i` records, for the frontier `F`, `A` points of dimension
`k` and the list at `P`. -/
def LoopInv (x : Data 16) (F A k P : ℕ) (i : ℕ) (y : Data 16) : Prop :=
  y.regs px = P ∧ y.regs res = F ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs zero = 0 ∧
    y.regs nn = A ∧ y.regs kk = k ∧ y.regs base = F + 1 ∧ y.regs rec = F + 1 + A + 5 * i ∧
    y.regs frontier = F ∧ (∀ c < F, y.mem c = x.mem c) ∧ y.mem F = A ∧
    ∀ j < i, y.mem (F + 1 + j) = F + 1 + A + 5 * j ∧ y.mem (F + 1 + A + 5 * j) = 0 ∧
      y.mem (F + 1 + A + 5 * j + 1) = F + 1 + A + 5 * j + 2 ∧
      y.mem (F + 1 + A + 5 * j + 2) = 1 ∧ y.mem (F + 1 + A + 5 * j + 3) = k ∧
      y.mem (F + 1 + A + 5 * j + 4) = x.mem (P + 2 + j)

/-- **One record.** -/
private theorem singletons_step {w : ℕ} {x : Data 16} {F A k P : ℕ} (hPF : P + 1 + A < F)
    (hfit : Fits w (F + 6 * A + 1)) (y : Data 16) (hy : LoopInv x F A k P (y.regs ii) y)
    (hlt : y.regs ii < A) :
    ∃ z, ExecWithin w body y z 16 ∧ LoopInv x F A k P (y.regs ii + 1) z ∧
      z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨g_px, g_res, g_one, g_two, g_zero, g_nn, g_kk, g_base, g_rec, g_fr, hmem, hF,
    hcells⟩ := hy
  have f₁ : Fits w (F + 1 + i) := hfit.of_le (by omega)
  have f₂ : Fits w (F + 1 + A + 5 * i + 1) := hfit.of_le (by omega)
  have f₃ : Fits w (F + 1 + A + 5 * i + 2) := hfit.of_le (by omega)
  have f₄ : Fits w (F + 1 + A + 5 * i + 2 + 1) := hfit.of_le (by omega)
  have f₅ : Fits w (F + 1 + A + 5 * i + 2 + 1 + 1) := hfit.of_le (by omega)
  have f₆ : Fits w (P + 2) := hfit.of_le (by omega)
  have f₇ : Fits w (P + 2 + i) := hfit.of_le (by omega)
  have f₈ : Fits w (F + 1 + A + 5 * i + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have f₉ : Fits w (i + 1) := hfit.of_le (by omega)
  have hrd : y.mem (P + 2 + i) = x.mem (P + 2 + i) := hmem _ (by omega)
  unfold body
  wram_exec [g_base, hi, g_rec, g_zero, g_one, g_two, g_kk, g_px, hrd]
  refine ⟨⟨by wram_simp [g_px], by wram_simp [g_res], by wram_simp [g_one], by wram_simp [g_two],
    by wram_simp [g_zero], by wram_simp [g_nn], by wram_simp [g_kk], by wram_simp [g_base],
    by wram_simp; omega, by wram_simp [g_fr], fun c hc => by wram_simp [hmem c hc],
    by wram_simp [hF], fun j hj => ?_⟩, by wram_simp⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
  · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hcells j hj'
    exact ⟨by wram_simp [c0], by wram_simp [c1], by wram_simp [c2], by wram_simp [c3],
      by wram_simp [c4], by wram_simp [c5]⟩
  · exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp⟩

/-- **The singleton records on the word RAM.** For a list `X` of vectors at `px` below the
frontier `f` (`VecListAt`) with `f + alloc |X|` fitting a word, the program writes the record list
`X.map fun x => (0, [x])` (`RecordListAt`, vectors shared with `X`) at `f`, leaves `f` in `res` and
sets the frontier to `f + alloc |X|`, within `time |X|` instructions. Memory below `f` and `px` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 16) {m f : ℕ} {X : List (Vec m)}
    (hf : x.regs frontier = f) (hX : VecListAt w x.mem (x.regs px) X.get f)
    (hfit : Fits w (f + alloc X.length)) :
    ∃ y, ExecWithin w program x y (time X.length) ∧ y.regs res = f ∧
      RecordListAt w y.mem f (X.map fun v => ((0 : ℕ), [v])) (y.regs frontier) ∧
      y.regs frontier = f + alloc X.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs px = x.regs px := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  rw [hP] at hX
  obtain ⟨hPf, hlen, hdim, hvec⟩ := hX
  have hal : alloc X.length = 6 * X.length + 1 := rfl
  have htm : time X.length = 18 * X.length + 20 := rfl
  rw [hal] at hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have fP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ffA : Fits w (f + 1 + X.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hP, hlen, hdim, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁ii : x₁.regs ii = 0 := by subst hx₁; wram_simp
  have hinv : LoopInv x f X.length m P (x₁.regs ii) x₁ := by
    rw [hx₁ii]
    subst hx₁
    refine ⟨by wram_simp [hP], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hf],
      fun c hc => by wram_simp, by wram_simp, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := nn) (N := X.length)
    (body := body) (LoopInv x f X.length m P) (fun y hy => hy.2.2.2.2.2.1)
    (singletons_step hPf hfit) (by omega) hinv
  rw [hx₁ii, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_px, g_res, -, -, -, -, -, -, g_rec, -, hmem, hF, hcells⟩ := hPy
  wram_exec [g_rec]
  refine ⟨by wram_simp [g_res], ?_, by wram_simp; omega, fun a ha => by wram_simp [hmem a ha],
    by wram_simp [g_px, hP]⟩
  wram_simp
  refine ⟨by rw [List.length_map]; omega, by rw [List.length_map]; exact hF, fun i hi => ?_⟩
  rw [List.length_map] at hi
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hcells i hi
  rw [c0, List.getElem_map]
  refine ⟨by omega, c1, ?_⟩
  rw [c2]
  refine ⟨by simp only [List.length_singleton]; omega, by rw [c3]; simp,
    by rw [show f + 1 + X.length + 5 * i + 2 + 1 = f + 1 + X.length + 5 * i + 3 by omega, c4],
    fun j => ?_⟩
  have hj0 : (j : ℕ) = 0 := by have := j.2; simp only [List.length_singleton] at this; omega
  rw [hj0, Nat.add_zero, show f + 1 + X.length + 5 * i + 2 + 2 = f + 1 + X.length + 5 * i + 4 by
    omega, c5]
  have hji : [X[i]].get j = X.get ⟨i, hi⟩ := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp only [hj0, List.getElem_singleton]
  rw [hji]
  exact RatVec.vecAt_mono ((hvec ⟨i, hi⟩).mono_mem fun a ha => hmem a ha) (by omega)

/-- **The singleton records on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {m f : ℕ} {X : List (Vec m)} (hf : x.regs (g frontier) = f)
    (hX : VecListAt w x.mem (x.regs (g px)) X.get f) (hfit : Fits w (f + alloc X.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time X.length) ∧ y.regs (g res) = f ∧
      RecordListAt w y.mem f (X.map fun v => ((0 : ℕ), [v])) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc X.length ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g px) = x.regs (g px) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hf hX hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end SingletonsW

/-! ### Heights and costs of the called programs -/

section Costs

/-- The height bound of the base case: the largest height of an entry of `G`, `G'`, `X`, `X'`. -/
def baseHt (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) : ℕ :=
  max (max (htMat G) (htMat G')) (max (htPts X) (htPts X'))

/-- The height bound of Steps 1–2: the base heights, the squared radii and the integral bases of
the spans. -/
def branchHt (O : SquareHNFOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n)) (X' : List (Vec n')) (ρ ρ' : ℚ) : ℕ :=
  max (max (baseHt G G' X X') (max (ht ρ) (ht ρ')))
    (max (htPts (spanBasis (LatticeCoW.hermiteOf O) X))
      (htPts (spanBasis (LatticeCoW.hermiteOf O) X')))

/-- The instruction bound (and allocation) of `branch1`: the two cited bounds of [FSG23] at the
actual call arguments and the fixed parts of `BranchW` at the bit bound `2 branchHt`. -/
def branchCost {SO : ShrunkSubspaceOracle} (CS : ShrunkSubspaceCode SO) (O : SquareHNFOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n))
    (X' : List (Vec n')) (ρ ρ' : ℚ) (D : ℕ) : ℕ :=
  2 * (citedPolyBound CS.c (intMatFamilySize
      (dichotomyMatrices (spanBasis (LatticeCoW.hermiteOf O) X)
        (starListsF G X ρ (thresholdF G X ρ)))) +
    citedPolyBound CS.c (intMatFamilySize
      (dichotomyMatrices (spanBasis (LatticeCoW.hermiteOf O) X')
        (starListsF G' X' ρ' (thresholdF G' X' ρ'))))) +
  ShellBranchW.BranchW.time SO.c n n' X.length (spanBasis (LatticeCoW.hermiteOf O) X).length
    (starListsF G X ρ (thresholdF G X ρ)).length (starListsF G' X' ρ' (thresholdF G' X' ρ')).length
    (2 * branchHt O G G' X X' ρ ρ') (2 * branchHt O G G' X X' ρ ρ') D +
  ShellBranchW.BranchW.alloc SO.c n n' X.length (spanBasis (LatticeCoW.hermiteOf O) X).length
    (starListsF G X ρ (thresholdF G X ρ)).length (starListsF G' X' ρ' (thresholdF G' X' ρ')).length
    (2 * branchHt O G G' X X' ρ ρ') (2 * branchHt O G G' X X' ρ ρ') + 30

/-- The instruction bound (and allocation) of `base1`. -/
def baseCost {GO : GraphIsoOracle} {O : SquareHNFOracle} (CG : GraphIsoCode GO)
    (CH : SquareHNFCode O) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (X : List (Vec n)) (X' : List (Vec n')) : ℕ :=
  BaseCosetsW.BaseCaseW.time CG CH X n' (baseHt G G' X X') +
    BaseCosetsW.BaseCaseW.alloc CG CH X n' (baseHt G G' X X') + 20

/-- The instruction bound (and allocation) of `sect1` on `(M, L, W)`. -/
def sectCost {O : SquareHNFOracle} (CH : SquareHNFCode O) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℚ) (L W : List (Vec m)) : ℕ :=
  SectionBasisW.time CH M L W (LatticeCoW.quotH M L W) +
    SectionBasisW.alloc CH M L W (LatticeCoW.quotH M L W) + 20

/-- The instruction bound (and allocation) of `proj1` on `(M, L, W)`. -/
def projCost {O : SquareHNFOracle} (CH : SquareHNFCode O) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℚ) (L W : List (Vec m)) : ℕ :=
  LatticeCoW.quotCost CH M L W + 20

/-- The instruction bound (and allocation) of `prod1`. -/
def prodCost (C₁ C₂ : CosetF n n') : ℕ :=
  ProdW.time C₁.d C₂.d C₁.gens.length C₂.gens.length +
    ProdW.alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length) + 10

/-- The instruction bound (and allocation) of `sing1` on `A` points. -/
def singCost (A : ℕ) : ℕ := SingletonsW.time A + SingletonsW.alloc A + 10

/-- The height bound `b` of the rebasing (`RebaseSpanW`): the coset and the integral basis. -/
def rebHt (O : SquareHNFOracle) (C : CosetF n n') (X : List (Vec n)) : ℕ :=
  max (htCoset C) (htPts (spanBasis (LatticeCoW.hermiteOf O) X))

/-- The instruction bound (and allocation) of `reb1`. -/
def rebCost {O : SquareHNFOracle} (CH : SquareHNFCode O) (C : CosetF n n') (X : List (Vec n)) :
    ℕ :=
  RebaseSpanW.time CH X n' C.d (rebHt O C X) (2 * htCoset C) (2 * htCoset C) C.gens.length +
    RebaseSpanW.alloc CH X n' C.d (rebHt O C X) (2 * htCoset C) (2 * htCoset C)
      C.gens.length + 10

end Costs

/-! ### The called programs in their banks -/

section Called

variable {R : CoRep n n'} {PF : PointFilter} {O : SquareHNFOracle} {GO : GraphIsoOracle}
  {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {c4 : StepCo (Machine.Step4Args n n') n n'} {c5 : StepCo (Machine.Step5Args n n') n n'}

/-- **Steps 1–2** (`BranchW`) on `D`, `G`, `G'`, `X`, `X'`, `ρ`, `ρ'` and the integral bases of the
spans, from the registers `dd`, `pg1`, `pg2`, `px1`, `px2`, `pr1`, `pr2`, `ps1`, `ps2`; the
branch record in `pbr`. -/
def branch1 (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (.op (.copy (bBranch K (ShellBranchW.BranchW.dd K.CS)) dd)) <|
  .seq (.op (.copy (bBranch K (ShellBranchW.BranchW.pg K.CS)) pg1)) <|
  .seq (.op (.copy (bBranch K (ShellBranchW.BranchW.pg' K.CS)) pg2)) <|
  .seq (.op (.copy (bBranch K (ShellBranchW.BranchW.pv K.CS)) px1)) <|
  .seq (.op (.copy (bBranch K (ShellBranchW.BranchW.pv' K.CS)) px2)) <|
  .seq (.op (.copy (bBranch K (ShellBranchW.BranchW.pr K.CS)) pr1)) <|
  .seq (.op (.copy (bBranch K (ShellBranchW.BranchW.pr' K.CS)) pr2)) <|
  .seq (.op (.copy (bBranch K (ShellBranchW.BranchW.pb K.CS)) ps1)) <|
  .seq (.op (.copy (bBranch K (ShellBranchW.BranchW.pb' K.CS)) ps2)) <|
  .seq (.op (.copy (bBranch K (ShellBranchW.BranchW.beta K.CS)) beta)) <|
  .seq (.op (.copy (bBranch K (ShellBranchW.BranchW.half K.CS)) half)) <|
  .seq (.op (.copy (bBranch K (ShellBranchW.BranchW.frontier K.CS)) frontier)) <|
  .seq ((ShellBranchW.BranchW.program K.CS).rename (bBranch K)) <|
  .seq (.op (.copy pbr (bBranch K (ShellBranchW.BranchW.res K.CS)))) <|
  .op (.copy frontier (bBranch K (ShellBranchW.BranchW.frontier K.CS)))

/-- **Steps 1–2 on the word RAM**: `branch1` writes the branch `branchF SO (hermiteOf O) D G G' X
X' ρ ρ'` (`BranchAt`) at the address in `pbr`, within `branchCost` instructions and cells. -/
theorem branch1_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {f D : ℕ} {X : List (Vec n)} {X' : List (Vec n')} {ρ ρ' : ℚ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hD : x.regs dd = D) (hpg : MatAt w x.mem (x.regs pg1) G f)
    (hpg' : MatAt w x.mem (x.regs pg2) G' f) (hpx : VecListAt w x.mem (x.regs px1) X.get f)
    (hpx' : VecListAt w x.mem (x.regs px2) X'.get f) (hpr : RatAt w x.mem (x.regs pr1) ρ f)
    (hpr' : RatAt w x.mem (x.regs pr2) ρ' f)
    (hps : VecListAt w x.mem (x.regs ps1) (spanBasis (LatticeCoW.hermiteOf O) X).get f)
    (hps' : VecListAt w x.mem (x.regs ps2) (spanBasis (LatticeCoW.hermiteOf O) X').get f)
    (hD8 : Fits w (4 * D + 8)) (hfit : Fits w (f + branchCost K.CS O G G' X X' ρ ρ' D)) :
    ∃ y, ExecWithin w (branch1 K) x y (branchCost K.CS O G G' X X' ρ ρ' D) ∧
      ShellBranchW.BranchAt w y.mem (y.regs pbr)
        (branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + branchCost K.CS O G G' X X' ρ ρ' D ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ pbr → j ≠ frontier →
        y.regs j = x.regs j := by
  have hT : branchCost K.CS O G G' X X' ρ ρ' D =
      2 * (citedPolyBound K.CS.c (intMatFamilySize
        (dichotomyMatrices (spanBasis (LatticeCoW.hermiteOf O) X)
          (starListsF G X ρ (thresholdF G X ρ)))) +
      citedPolyBound K.CS.c (intMatFamilySize
        (dichotomyMatrices (spanBasis (LatticeCoW.hermiteOf O) X')
          (starListsF G' X' ρ' (thresholdF G' X' ρ'))))) +
      ShellBranchW.BranchW.time SO.c n n' X.length (spanBasis (LatticeCoW.hermiteOf O) X).length
        (starListsF G X ρ (thresholdF G X ρ)).length
        (starListsF G' X' ρ' (thresholdF G' X' ρ')).length
        (2 * branchHt O G G' X X' ρ ρ') (2 * branchHt O G G' X X' ρ ρ') D +
      ShellBranchW.BranchW.alloc SO.c n n' X.length (spanBasis (LatticeCoW.hermiteOf O) X).length
        (starListsF G X ρ (thresholdF G X ρ)).length
        (starListsF G' X' ρ' (thresholdF G' X' ρ')).length
        (2 * branchHt O G G' X X' ρ ρ') (2 * branchHt O G G' X X' ρ ρ') + 30 := rfl
  have bG : htMat G ≤ branchHt O G G' X X' ρ ρ' := by
    unfold branchHt baseHt
    exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  have bG' : htMat G' ≤ branchHt O G G' X X' ρ ρ' := by
    unfold branchHt baseHt
    exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
  have bX : htPts X ≤ branchHt O G G' X X' ρ ρ' := by
    unfold branchHt baseHt
    exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))
  have bX' : htPts X' ≤ branchHt O G G' X X' ρ ρ' := by
    unfold branchHt baseHt
    exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
  have bρ : ht ρ ≤ branchHt O G G' X X' ρ ρ' := by
    unfold branchHt
    exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have bρ' : ht ρ' ≤ branchHt O G G' X X' ρ ρ' := by
    unfold branchHt
    exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have bS : htPts (spanBasis (LatticeCoW.hermiteOf O) X) ≤ branchHt O G G' X X' ρ ρ' := by
    unfold branchHt
    exact le_max_of_le_right (le_max_left _ _)
  have bS' : htPts (spanBasis (LatticeCoW.hermiteOf O) X') ≤ branchHt O G G' X X' ρ ρ' := by
    unfold branchHt
    exact le_max_of_le_right (le_max_right _ _)
  have hb : ∀ {q : ℚ}, ht q ≤ branchHt O G G' X X' ρ ρ' →
      ratBits q ≤ 2 * branchHt O G G' X X' ρ ρ' ∧
        ratDigits w q ≤ 2 * branchHt O G G' X X' ρ ρ' := fun h => SectionsW.bits_of_ht hw h
  have hGb : ∀ i j, ratBits (G i j) ≤ 2 * branchHt O G G' X X' ρ ρ' := fun i j =>
    (hb ((htMat_le_iff.1 le_rfl i j).trans bG)).1
  have hGd : ∀ i j, ratDigits w (G i j) ≤ 2 * branchHt O G G' X X' ρ ρ' := fun i j =>
    (hb ((htMat_le_iff.1 le_rfl i j).trans bG)).2
  have hGb' : ∀ i j, ratBits (G' i j) ≤ 2 * branchHt O G G' X X' ρ ρ' := fun i j =>
    (hb ((htMat_le_iff.1 le_rfl i j).trans bG')).1
  have hGd' : ∀ i j, ratDigits w (G' i j) ≤ 2 * branchHt O G G' X X' ρ ρ' := fun i j =>
    (hb ((htMat_le_iff.1 le_rfl i j).trans bG')).2
  have hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ 2 * branchHt O G G' X X' ρ ρ' := fun v hv i =>
    (hb ((htPts_le_iff.1 le_rfl v hv i).trans bX)).1
  have hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ 2 * branchHt O G G' X X' ρ ρ' := fun v hv i =>
    (hb ((htPts_le_iff.1 le_rfl v hv i).trans bX)).2
  have hXb' : ∀ v ∈ X', ∀ i, ratBits (v i) ≤ 2 * branchHt O G G' X X' ρ ρ' := fun v hv i =>
    (hb ((htPts_le_iff.1 le_rfl v hv i).trans bX')).1
  have hXd' : ∀ v ∈ X', ∀ i, ratDigits w (v i) ≤ 2 * branchHt O G G' X X' ρ ρ' := fun v hv i =>
    (hb ((htPts_le_iff.1 le_rfl v hv i).trans bX')).2
  have hBb : ∀ v ∈ spanBasis (LatticeCoW.hermiteOf O) X, ∀ j,
      ratBits (v j) ≤ 2 * branchHt O G G' X X' ρ ρ' := fun v hv j =>
    (hb ((htPts_le_iff.1 le_rfl v hv j).trans bS)).1
  have hBb' : ∀ v ∈ spanBasis (LatticeCoW.hermiteOf O) X', ∀ j,
      ratBits (v j) ≤ 2 * branchHt O G G' X X' ρ ρ' := fun v hv j =>
    (hb ((htPts_le_iff.1 le_rfl v hv j).trans bS')).1
  have o0 : ∀ i, bBranch K i ≠ dd := fun i => bBranch_ne K i (by simp)
  have o1 : ∀ i, bBranch K i ≠ pg1 := fun i => bBranch_ne K i (by simp)
  have o2 : ∀ i, bBranch K i ≠ pg2 := fun i => bBranch_ne K i (by simp)
  have o3 : ∀ i, bBranch K i ≠ px1 := fun i => bBranch_ne K i (by simp)
  have o4 : ∀ i, bBranch K i ≠ px2 := fun i => bBranch_ne K i (by simp)
  have o5 : ∀ i, bBranch K i ≠ pr1 := fun i => bBranch_ne K i (by simp)
  have o6 : ∀ i, bBranch K i ≠ pr2 := fun i => bBranch_ne K i (by simp)
  have o7 : ∀ i, bBranch K i ≠ ps1 := fun i => bBranch_ne K i (by simp)
  have o8 : ∀ i, bBranch K i ≠ ps2 := fun i => bBranch_ne K i (by simp)
  have o9 : ∀ i, bBranch K i ≠ beta := fun i => bBranch_ne K i (by simp)
  have o10 : ∀ i, bBranch K i ≠ half := fun i => bBranch_ne K i (by simp)
  have o11 : ∀ i, bBranch K i ≠ frontier := fun i => bBranch_ne K i (by simp)
  have o12 : ∀ i, bBranch K i ≠ pbr := fun i => bBranch_ne K i (by simp)
  have hinj := bBranch_injective K
  have u0 : ((ShellBranchW.BranchW.dd K.CS : Fin (32 + (16 + (186 + K.CS.r)))) : ℕ) = 0 := rfl
  have u1 : ((ShellBranchW.BranchW.pg K.CS : Fin (32 + (16 + (186 + K.CS.r)))) : ℕ) = 1 := rfl
  have u2 : ((ShellBranchW.BranchW.pg' K.CS : Fin (32 + (16 + (186 + K.CS.r)))) : ℕ) = 2 := rfl
  have u3 : ((ShellBranchW.BranchW.pv K.CS : Fin (32 + (16 + (186 + K.CS.r)))) : ℕ) = 3 := rfl
  have u4 : ((ShellBranchW.BranchW.pv' K.CS : Fin (32 + (16 + (186 + K.CS.r)))) : ℕ) = 4 := rfl
  have u5 : ((ShellBranchW.BranchW.pr K.CS : Fin (32 + (16 + (186 + K.CS.r)))) : ℕ) = 5 := rfl
  have u6 : ((ShellBranchW.BranchW.pr' K.CS : Fin (32 + (16 + (186 + K.CS.r)))) : ℕ) = 6 := rfl
  have u7 : ((ShellBranchW.BranchW.pb K.CS : Fin (32 + (16 + (186 + K.CS.r)))) : ℕ) = 7 := rfl
  have u8 : ((ShellBranchW.BranchW.pb' K.CS : Fin (32 + (16 + (186 + K.CS.r)))) : ℕ) = 8 := rfl
  have u9 : ((ShellBranchW.BranchW.beta K.CS : Fin (32 + (16 + (186 + K.CS.r)))) : ℕ) = 9 := rfl
  have u10 : ((ShellBranchW.BranchW.half K.CS : Fin (32 + (16 + (186 + K.CS.r)))) : ℕ) = 10 := rfl
  have u11 : ((ShellBranchW.BranchW.frontier K.CS : Fin (32 + (16 + (186 + K.CS.r)))) : ℕ) = 11 :=
    rfl
  have u12 : ((ShellBranchW.BranchW.res K.CS : Fin (32 + (16 + (186 + K.CS.r)))) : ℕ) = 12 := rfl
  obtain ⟨PD, hPD⟩ : ∃ p, x.regs dd = p := ⟨_, rfl⟩
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨PG', hPG'⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ p, x.regs px1 = p := ⟨_, rfl⟩
  obtain ⟨PX', hPX'⟩ : ∃ p, x.regs px2 = p := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ : ∃ p, x.regs pr1 = p := ⟨_, rfl⟩
  obtain ⟨PR', hPR'⟩ : ∃ p, x.regs pr2 = p := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs ps1 = p := ⟨_, rfl⟩
  obtain ⟨PS', hPS'⟩ : ∃ p, x.regs ps2 = p := ⟨_, rfl⟩
  rw [hPD] at hD
  rw [hPG] at hpg
  rw [hPG'] at hpg'
  rw [hPX] at hpx
  rw [hPX'] at hpx'
  rw [hPR] at hpr
  rw [hPR'] at hpr'
  rw [hPS] at hps
  rw [hPS'] at hps'
  unfold branch1
  wram_exec [hPD, hPG, hPG', hPX, hPX', hPR, hPR', hPS, hPS', hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a0 : x₁.regs (bBranch K (ShellBranchW.BranchW.dd K.CS)) = PD := by subst hx₁; wram_simp
  have a1 : x₁.regs (bBranch K (ShellBranchW.BranchW.pg K.CS)) = PG := by subst hx₁; wram_simp
  have a2 : x₁.regs (bBranch K (ShellBranchW.BranchW.pg' K.CS)) = PG' := by subst hx₁; wram_simp
  have a3 : x₁.regs (bBranch K (ShellBranchW.BranchW.pv K.CS)) = PX := by subst hx₁; wram_simp
  have a4 : x₁.regs (bBranch K (ShellBranchW.BranchW.pv' K.CS)) = PX' := by subst hx₁; wram_simp
  have a5 : x₁.regs (bBranch K (ShellBranchW.BranchW.pr K.CS)) = PR := by subst hx₁; wram_simp
  have a6 : x₁.regs (bBranch K (ShellBranchW.BranchW.pr' K.CS)) = PR' := by subst hx₁; wram_simp
  have a7 : x₁.regs (bBranch K (ShellBranchW.BranchW.pb K.CS)) = PS := by subst hx₁; wram_simp
  have a8 : x₁.regs (bBranch K (ShellBranchW.BranchW.pb' K.CS)) = PS' := by subst hx₁; wram_simp
  have a9 : x₁.regs (bBranch K (ShellBranchW.BranchW.beta K.CS)) = radix w := by
    subst hx₁; wram_simp
  have a10 : x₁.regs (bBranch K (ShellBranchW.BranchW.half K.CS)) = w / 2 := by subst hx₁; wram_simp
  have a11 : x₁.regs (bBranch K (ShellBranchW.BranchW.frontier K.CS)) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n0 := bBranch_ne K (ShellBranchW.BranchW.dd K.CS) hq
    have n1 := bBranch_ne K (ShellBranchW.BranchW.pg K.CS) hq
    have n2 := bBranch_ne K (ShellBranchW.BranchW.pg' K.CS) hq
    have n3 := bBranch_ne K (ShellBranchW.BranchW.pv K.CS) hq
    have n4 := bBranch_ne K (ShellBranchW.BranchW.pv' K.CS) hq
    have n5 := bBranch_ne K (ShellBranchW.BranchW.pr K.CS) hq
    have n6 := bBranch_ne K (ShellBranchW.BranchW.pr' K.CS) hq
    have n7 := bBranch_ne K (ShellBranchW.BranchW.pb K.CS) hq
    have n8 := bBranch_ne K (ShellBranchW.BranchW.pb' K.CS) hq
    have n9 := bBranch_ne K (ShellBranchW.BranchW.beta K.CS) hq
    have n10 := bBranch_ne K (ShellBranchW.BranchW.half K.CS) hq
    have n11 := bBranch_ne K (ShellBranchW.BranchW.frontier K.CS) hq
    subst hx₁; wram_simp
  wram_call (ShellBranchW.BranchW.exec K.CS (LatticeCoW.hermiteOf O) hw (x₁.comap (bBranch K))
    (G := G) (G' := G') (X := X) (X' := X') (rho2 := ρ) (rho2' := ρ') (D := D) (f := f)
    (β := 2 * branchHt O G G' X X' ρ ρ') (ℓ := 2 * branchHt O G G' X X' ρ ρ') a9 a10 a11
    (a0.trans hD)
    (by show MatAt w x₁.mem (x₁.regs (bBranch K (ShellBranchW.BranchW.pg K.CS))) G f
        rw [a1, em₁]; exact hpg)
    (by show MatAt w x₁.mem (x₁.regs (bBranch K (ShellBranchW.BranchW.pg' K.CS))) G' f
        rw [a2, em₁]; exact hpg')
    (by show VecListAt w x₁.mem (x₁.regs (bBranch K (ShellBranchW.BranchW.pv K.CS))) X.get f
        rw [a3, em₁]; exact hpx)
    (by show VecListAt w x₁.mem (x₁.regs (bBranch K (ShellBranchW.BranchW.pv' K.CS))) X'.get f
        rw [a4, em₁]; exact hpx')
    (by show RatAt w x₁.mem (x₁.regs (bBranch K (ShellBranchW.BranchW.pr K.CS))) ρ f
        rw [a5, em₁]; exact hpr)
    (by show RatAt w x₁.mem (x₁.regs (bBranch K (ShellBranchW.BranchW.pr' K.CS))) ρ' f
        rw [a6, em₁]; exact hpr')
    (by show VecListAt w x₁.mem (x₁.regs (bBranch K (ShellBranchW.BranchW.pb K.CS)))
          (spanBasis (LatticeCoW.hermiteOf O) X).get f
        rw [a7, em₁]; exact hps)
    (by show VecListAt w x₁.mem (x₁.regs (bBranch K (ShellBranchW.BranchW.pb' K.CS)))
          (spanBasis (LatticeCoW.hermiteOf O) X').get f
        rw [a8, em₁]; exact hps')
    hGb hGd hXb hXd (hb bρ).1 (hb bρ).2 hBb hGb' hGd' hXb' hXd' (hb bρ').1 (hb bρ').2 hBb' hD8
    (hfit.of_le (by rw [hT]; omega)))
    renamed (bBranch_injective K) with y₁ ⟨⟨hB₁, hF0₁, hF₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨PB, hPB⟩ : ∃ p, y₁.regs (bBranch K (ShellBranchW.BranchW.res K.CS)) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bBranch K (ShellBranchW.BranchW.frontier K.CS)) = F :=
    ⟨_, rfl⟩
  rw [hPB, hF₁r] at hB₁
  rw [hF₁r] at hF0₁ hF₁
  have hfr₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bBranch_ne K j hq).trans (g₁ q hq)
  wram_exec [hPB, hF₁r]
  refine ⟨by wram_simp; exact hB₁, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The base cases of Step 1** (`BaseCaseW`) on `G`, `G'`, `X`, `X'` from `pg1`, `pg2`, `px1`,
`px2`; the answer in `ans`. -/
def base1 (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (.op (.copy (bBase K (BaseCosetsW.BaseCaseW.pg K.CG K.CH)) pg1)) <|
  .seq (.op (.copy (bBase K (BaseCosetsW.BaseCaseW.pg2 K.CG K.CH)) pg2)) <|
  .seq (.op (.copy (bBase K (BaseCosetsW.BaseCaseW.px K.CG K.CH)) px1)) <|
  .seq (.op (.copy (bBase K (BaseCosetsW.BaseCaseW.px2 K.CG K.CH)) px2)) <|
  .seq (.op (.copy (bBase K (BaseCosetsW.BaseCaseW.beta K.CG K.CH)) beta)) <|
  .seq (.op (.copy (bBase K (BaseCosetsW.BaseCaseW.half K.CG K.CH)) half)) <|
  .seq (.op (.copy (bBase K (BaseCosetsW.BaseCaseW.frontier K.CG K.CH)) frontier)) <|
  .seq ((BaseCosetsW.BaseCaseW.program K.CG K.CH).rename (bBase K)) <|
  .seq (.op (.copy ans (bBase K (BaseCosetsW.BaseCaseW.res K.CG K.CH)))) <|
  .op (.copy frontier (bBase K (BaseCosetsW.BaseCaseW.frontier K.CG K.CH)))

/-- **The base cases on the word RAM**: `base1` leaves `baseCaseF GO (hermiteOf O) G G' X X'`
(`OptCosetAt`) at the address in `ans`, within `baseCost` instructions and cells. -/
theorem base1_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {f : ℕ} {X : List (Vec n)} {X' : List (Vec n')}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hpg' : MatAt w x.mem (x.regs pg2) G' f)
    (hpx : VecListAt w x.mem (x.regs px1) X.get f) (hpx' : VecListAt w x.mem (x.regs px2) X'.get f)
    (hfit : Fits w (f + baseCost K.CG K.CH G G' X X')) :
    ∃ y, ExecWithin w (base1 K) x y (baseCost K.CG K.CH G G' X X') ∧
      OptCosetAt w y.mem (y.regs ans) (baseCaseF GO (LatticeCoW.hermiteOf O) G G' X X')
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + baseCost K.CG K.CH G G' X X' ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ ans → j ≠ frontier →
        y.regs j = x.regs j := by
  have hT : baseCost K.CG K.CH G G' X X' =
      BaseCosetsW.BaseCaseW.time K.CG K.CH X n' (baseHt G G' X X') +
        BaseCosetsW.BaseCaseW.alloc K.CG K.CH X n' (baseHt G G' X X') + 20 := rfl
  have hGH : ∀ i j, ht (G i j) ≤ baseHt G G' X X' := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hG'H : ∀ i j, ht (G' i j) ≤ baseHt G G' X X' := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hXH : ∀ v ∈ X, ∀ j, ht (v j) ≤ baseHt G G' X X' := fun v hv j =>
    (htPts_le_iff.1 le_rfl v hv j).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hX'H : ∀ v ∈ X', ∀ j, ht (v j) ≤ baseHt G G' X X' := fun v hv j =>
    (htPts_le_iff.1 le_rfl v hv j).trans ((le_max_right _ _).trans (le_max_right _ _))
  have o₁ : ∀ i, bBase K i ≠ beta := fun i => bBase_ne K i (by simp)
  have o₂ : ∀ i, bBase K i ≠ half := fun i => bBase_ne K i (by simp)
  have o₃ : ∀ i, bBase K i ≠ frontier := fun i => bBase_ne K i (by simp)
  have o₄ : ∀ i, bBase K i ≠ ans := fun i => bBase_ne K i (by simp)
  have o₅ : ∀ i, bBase K i ≠ pg1 := fun i => bBase_ne K i (by simp)
  have o₆ : ∀ i, bBase K i ≠ pg2 := fun i => bBase_ne K i (by simp)
  have o₇ : ∀ i, bBase K i ≠ px1 := fun i => bBase_ne K i (by simp)
  have o₈ : ∀ i, bBase K i ≠ px2 := fun i => bBase_ne K i (by simp)
  have hinj := bBase_injective K
  have u₁ : ((BaseCosetsW.BaseCaseW.pg K.CG K.CH : Fin (BaseCosetsW.BaseCaseW.R K.CG K.CH)) :
      ℕ) = K.CG.r + K.CH.r + 211 := rfl
  have u₂ : ((BaseCosetsW.BaseCaseW.pg2 K.CG K.CH : Fin (BaseCosetsW.BaseCaseW.R K.CG K.CH)) :
      ℕ) = K.CG.r + K.CH.r + 212 := rfl
  have u₃ : ((BaseCosetsW.BaseCaseW.px K.CG K.CH : Fin (BaseCosetsW.BaseCaseW.R K.CG K.CH)) :
      ℕ) = K.CG.r + K.CH.r + 213 := rfl
  have u₄ : ((BaseCosetsW.BaseCaseW.px2 K.CG K.CH : Fin (BaseCosetsW.BaseCaseW.R K.CG K.CH)) :
      ℕ) = K.CG.r + K.CH.r + 214 := rfl
  have u₅ : ((BaseCosetsW.BaseCaseW.beta K.CG K.CH : Fin (BaseCosetsW.BaseCaseW.R K.CG K.CH)) :
      ℕ) = K.CG.r + K.CH.r + 215 := rfl
  have u₆ : ((BaseCosetsW.BaseCaseW.half K.CG K.CH : Fin (BaseCosetsW.BaseCaseW.R K.CG K.CH)) :
      ℕ) = K.CG.r + K.CH.r + 216 := rfl
  have u₇ : ((BaseCosetsW.BaseCaseW.frontier K.CG K.CH :
      Fin (BaseCosetsW.BaseCaseW.R K.CG K.CH)) : ℕ) = K.CG.r + K.CH.r + 217 := rfl
  have u₈ : ((BaseCosetsW.BaseCaseW.res K.CG K.CH : Fin (BaseCosetsW.BaseCaseW.R K.CG K.CH)) :
      ℕ) = K.CG.r + K.CH.r + 218 := rfl
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨PG', hPG'⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ p, x.regs px1 = p := ⟨_, rfl⟩
  obtain ⟨PX', hPX'⟩ : ∃ p, x.regs px2 = p := ⟨_, rfl⟩
  rw [hPG] at hpg
  rw [hPG'] at hpg'
  rw [hPX] at hpx
  rw [hPX'] at hpx'
  unfold base1
  wram_exec [hPG, hPG', hPX, hPX', hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bBase K (BaseCosetsW.BaseCaseW.pg K.CG K.CH)) = PG := by
    subst hx₁; wram_simp
  have a₂ : x₁.regs (bBase K (BaseCosetsW.BaseCaseW.pg2 K.CG K.CH)) = PG' := by
    subst hx₁; wram_simp
  have a₃ : x₁.regs (bBase K (BaseCosetsW.BaseCaseW.px K.CG K.CH)) = PX := by
    subst hx₁; wram_simp
  have a₄ : x₁.regs (bBase K (BaseCosetsW.BaseCaseW.px2 K.CG K.CH)) = PX' := by
    subst hx₁; wram_simp
  have a₅ : x₁.regs (bBase K (BaseCosetsW.BaseCaseW.beta K.CG K.CH)) = radix w := by
    subst hx₁; wram_simp
  have a₆ : x₁.regs (bBase K (BaseCosetsW.BaseCaseW.half K.CG K.CH)) = w / 2 := by
    subst hx₁; wram_simp
  have a₇ : x₁.regs (bBase K (BaseCosetsW.BaseCaseW.frontier K.CG K.CH)) = f := by
    subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bBase_ne K (BaseCosetsW.BaseCaseW.pg K.CG K.CH) hq
    have n₂ := bBase_ne K (BaseCosetsW.BaseCaseW.pg2 K.CG K.CH) hq
    have n₃ := bBase_ne K (BaseCosetsW.BaseCaseW.px K.CG K.CH) hq
    have n₄ := bBase_ne K (BaseCosetsW.BaseCaseW.px2 K.CG K.CH) hq
    have n₅ := bBase_ne K (BaseCosetsW.BaseCaseW.beta K.CG K.CH) hq
    have n₆ := bBase_ne K (BaseCosetsW.BaseCaseW.half K.CG K.CH) hq
    have n₇ := bBase_ne K (BaseCosetsW.BaseCaseW.frontier K.CG K.CH) hq
    subst hx₁; wram_simp
  wram_call (BaseCosetsW.BaseCaseW.exec K.CG K.CH hw (x₁.comap (bBase K)) (G := G) (G' := G')
    (X := X) (X' := X') (H := baseHt G G' X X') a₅ a₆ a₇
    (by show MatAt w x₁.mem (x₁.regs (bBase K (BaseCosetsW.BaseCaseW.pg K.CG K.CH))) G f
        rw [a₁, em₁]; exact hpg)
    (by show MatAt w x₁.mem (x₁.regs (bBase K (BaseCosetsW.BaseCaseW.pg2 K.CG K.CH))) G' f
        rw [a₂, em₁]; exact hpg')
    (by show VecListAt w x₁.mem (x₁.regs (bBase K (BaseCosetsW.BaseCaseW.px K.CG K.CH))) X.get f
        rw [a₃, em₁]; exact hpx)
    (by show VecListAt w x₁.mem (x₁.regs (bBase K (BaseCosetsW.BaseCaseW.px2 K.CG K.CH)))
          X'.get f
        rw [a₄, em₁]; exact hpx')
    hGH hG'H hXH hX'H (hfit.of_le (by rw [hT]; omega)))
    renamed (bBase_injective K) with
      y₁ ⟨⟨hB₁, hF0₁, hF₁, hmem₁, -, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨PA, hPA⟩ : ∃ p, y₁.regs (bBase K (BaseCosetsW.BaseCaseW.res K.CG K.CH)) = p :=
    ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bBase K (BaseCosetsW.BaseCaseW.frontier K.CG K.CH)) = F :=
    ⟨_, rfl⟩
  rw [hPA, hF₁r] at hB₁
  rw [hF₁r] at hF0₁ hF₁
  have hfr₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bBase_ne K j hq).trans (g₁ q hq)
  wram_exec [hPA, hF₁r]
  refine ⟨by wram_simp; exact hB₁, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **A basis of a section** (`SectionBasisW`) on the Gram matrix at `sg` and the lists at `sb`,
`sw`; result in `so`. -/
def sect1 (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (.op (.copy (bSect K (SectionBasisW.pg K.CH)) sg)) <|
  .seq (.op (.copy (bSect K (SectionBasisW.pb K.CH)) sb)) <|
  .seq (.op (.copy (bSect K (SectionBasisW.pw K.CH)) sw)) <|
  .seq (.op (.copy (bSect K (SectionBasisW.beta K.CH)) beta)) <|
  .seq (.op (.copy (bSect K (SectionBasisW.half K.CH)) half)) <|
  .seq (.op (.copy (bSect K (SectionBasisW.frontier K.CH)) frontier)) <|
  .seq ((SectionBasisW.program K.CH).rename (bSect K)) <|
  .seq (.op (.copy so (bSect K (SectionBasisW.res K.CH)))) <|
  .op (.copy frontier (bSect K (SectionBasisW.frontier K.CH)))

/-- **A basis of a section on the word RAM**: `sect1` leaves
`sectionBasis (hermiteOf O) M L W` at `so`, within `sectCost` instructions and cells. -/
theorem sect1_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {m f : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {L W : List (Vec m)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : MatAt w x.mem (x.regs sg) M f) (hL : VecListAt w x.mem (x.regs sb) L.get f)
    (hW : VecListAt w x.mem (x.regs sw) W.get f) (hfit : Fits w (f + sectCost K.CH M L W)) :
    ∃ y, ExecWithin w (sect1 K) x y (sectCost K.CH M L W) ∧
      VecListAt w y.mem (y.regs so) (sectionBasis (LatticeCoW.hermiteOf O) M L W).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + sectCost K.CH M L W ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ so → j ≠ frontier → y.regs j = x.regs j := by
  have hT : sectCost K.CH M L W = SectionBasisW.time K.CH M L W (LatticeCoW.quotH M L W) +
      SectionBasisW.alloc K.CH M L W (LatticeCoW.quotH M L W) + 20 := rfl
  have hH₁ : ∀ i j, ht (M i j) ≤ LatticeCoW.quotH M L W := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have hH₂ : ∀ b ∈ L, ∀ j, ht (b j) ≤ LatticeCoW.quotH M L W := fun b hb j =>
    (htPts_le_iff.1 le_rfl b hb j).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hH₃ : ∀ v ∈ W, ∀ j, ht (v j) ≤ LatticeCoW.quotH M L W := fun v hv j =>
    (htPts_le_iff.1 le_rfl v hv j).trans ((le_max_right _ _).trans (le_max_right _ _))
  have o₁ : ∀ i, bSect K i ≠ beta := fun i => bSect_ne K i (by simp)
  have o₂ : ∀ i, bSect K i ≠ half := fun i => bSect_ne K i (by simp)
  have o₃ : ∀ i, bSect K i ≠ frontier := fun i => bSect_ne K i (by simp)
  have o₄ : ∀ i, bSect K i ≠ so := fun i => bSect_ne K i (by simp)
  have o₅ : ∀ i, bSect K i ≠ sg := fun i => bSect_ne K i (by simp)
  have o₆ : ∀ i, bSect K i ≠ sb := fun i => bSect_ne K i (by simp)
  have o₇ : ∀ i, bSect K i ≠ sw := fun i => bSect_ne K i (by simp)
  have hinj := bSect_injective K
  have u₁ : ((SectionBasisW.pg K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 170 := rfl
  have u₂ : ((SectionBasisW.pb K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 171 := rfl
  have u₃ : ((SectionBasisW.pw K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 172 := rfl
  have u₄ : ((SectionBasisW.beta K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 173 := rfl
  have u₅ : ((SectionBasisW.half K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 174 := rfl
  have u₆ : ((SectionBasisW.frontier K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 175 := rfl
  have u₇ : ((SectionBasisW.res K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 176 := rfl
  obtain ⟨PM, hPM⟩ : ∃ p, x.regs sg = p := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs sb = p := ⟨_, rfl⟩
  obtain ⟨PW, hPW⟩ : ∃ p, x.regs sw = p := ⟨_, rfl⟩
  rw [hPM] at hM
  rw [hPL] at hL
  rw [hPW] at hW
  unfold sect1
  wram_exec [hPM, hPL, hPW, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bSect K (SectionBasisW.pg K.CH)) = PM := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bSect K (SectionBasisW.pb K.CH)) = PL := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bSect K (SectionBasisW.pw K.CH)) = PW := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bSect K (SectionBasisW.beta K.CH)) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bSect K (SectionBasisW.half K.CH)) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bSect K (SectionBasisW.frontier K.CH)) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bSect_ne K (SectionBasisW.pg K.CH) hq
    have n₂ := bSect_ne K (SectionBasisW.pb K.CH) hq
    have n₃ := bSect_ne K (SectionBasisW.pw K.CH) hq
    have n₄ := bSect_ne K (SectionBasisW.beta K.CH) hq
    have n₅ := bSect_ne K (SectionBasisW.half K.CH) hq
    have n₆ := bSect_ne K (SectionBasisW.frontier K.CH) hq
    subst hx₁; wram_simp
  wram_call (SectionBasisW.exec K.CH hw (x₁.comap (bSect K)) (H := LatticeCoW.quotH M L W) a₄ a₅ a₆
    (by show MatAt w x₁.mem (x₁.regs (bSect K (SectionBasisW.pg K.CH))) M f
        rw [a₁, em₁]; exact hM)
    (by show VecListAt w x₁.mem (x₁.regs (bSect K (SectionBasisW.pb K.CH))) L.get f
        rw [a₂, em₁]; exact hL)
    (by show VecListAt w x₁.mem (x₁.regs (bSect K (SectionBasisW.pw K.CH))) W.get f
        rw [a₃, em₁]; exact hW)
    hH₁ hH₂ hH₃ (hfit.of_le (by rw [hT]; omega)))
    renamed (bSect_injective K) with y₁ ⟨⟨hSB₁, hF0₁, hF₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨PS, hPS⟩ : ∃ p, y₁.regs (bSect K (SectionBasisW.res K.CH)) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bSect K (SectionBasisW.frontier K.CH)) = F := ⟨_, rfl⟩
  rw [hPS, hF₁r] at hSB₁
  rw [hF₁r] at hF0₁ hF₁
  have hfr₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bSect_ne K j hq).trans (g₁ q hq)
  wram_exec [hPS, hF₁r]
  refine ⟨by wram_simp; exact hSB₁, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **A basis of a projected lattice** (`ProjBasisW`) on the Gram matrix at `sg` and the lists at
`sb`, `sw`; result in `so`. -/
def proj1 (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (.op (.copy (bSect K (ProjBasisW.pg K.CH)) sg)) <|
  .seq (.op (.copy (bSect K (ProjBasisW.pb K.CH)) sb)) <|
  .seq (.op (.copy (bSect K (ProjBasisW.pw K.CH)) sw)) <|
  .seq (.op (.copy (bSect K (ProjBasisW.beta K.CH)) beta)) <|
  .seq (.op (.copy (bSect K (ProjBasisW.half K.CH)) half)) <|
  .seq (.op (.copy (bSect K (ProjBasisW.frontier K.CH)) frontier)) <|
  .seq ((ProjBasisW.program K.CH).rename (bSect K)) <|
  .seq (.op (.copy so (bSect K (ProjBasisW.res K.CH)))) <|
  .op (.copy frontier (bSect K (ProjBasisW.frontier K.CH)))

/-- **A basis of a projected lattice on the word RAM**: `proj1` leaves
`projBasis (hermiteOf O) M L W` at `so`, within `projCost` instructions and cells. -/
theorem proj1_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {m f : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {L W : List (Vec m)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : MatAt w x.mem (x.regs sg) M f) (hL : VecListAt w x.mem (x.regs sb) L.get f)
    (hW : VecListAt w x.mem (x.regs sw) W.get f) (hfit : Fits w (f + projCost K.CH M L W)) :
    ∃ y, ExecWithin w (proj1 K) x y (projCost K.CH M L W) ∧
      VecListAt w y.mem (y.regs so) (projBasis (LatticeCoW.hermiteOf O) M L W).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + projCost K.CH M L W ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ so → j ≠ frontier → y.regs j = x.regs j := by
  have hT : projCost K.CH M L W = ProjBasisW.time K.CH M L W (LatticeCoW.quotH M L W) +
      ProjBasisW.alloc K.CH M L W (LatticeCoW.quotH M L W) + 20 := rfl
  have hH₁ : ∀ i j, ht (M i j) ≤ LatticeCoW.quotH M L W := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have hH₂ : ∀ b ∈ L, ∀ j, ht (b j) ≤ LatticeCoW.quotH M L W := fun b hb j =>
    (htPts_le_iff.1 le_rfl b hb j).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hH₃ : ∀ v ∈ W, ∀ j, ht (v j) ≤ LatticeCoW.quotH M L W := fun v hv j =>
    (htPts_le_iff.1 le_rfl v hv j).trans ((le_max_right _ _).trans (le_max_right _ _))
  have o₁ : ∀ i, bSect K i ≠ beta := fun i => bSect_ne K i (by simp)
  have o₂ : ∀ i, bSect K i ≠ half := fun i => bSect_ne K i (by simp)
  have o₃ : ∀ i, bSect K i ≠ frontier := fun i => bSect_ne K i (by simp)
  have o₄ : ∀ i, bSect K i ≠ so := fun i => bSect_ne K i (by simp)
  have o₅ : ∀ i, bSect K i ≠ sg := fun i => bSect_ne K i (by simp)
  have o₆ : ∀ i, bSect K i ≠ sb := fun i => bSect_ne K i (by simp)
  have o₇ : ∀ i, bSect K i ≠ sw := fun i => bSect_ne K i (by simp)
  have hinj := bSect_injective K
  have u₁ : ((ProjBasisW.pg K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 170 := rfl
  have u₂ : ((ProjBasisW.pb K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 171 := rfl
  have u₃ : ((ProjBasisW.pw K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 172 := rfl
  have u₄ : ((ProjBasisW.beta K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 173 := rfl
  have u₅ : ((ProjBasisW.half K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 174 := rfl
  have u₆ : ((ProjBasisW.frontier K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 175 := rfl
  have u₇ : ((ProjBasisW.res K.CH : Fin (K.CH.r + 200)) : ℕ) = K.CH.r + 176 := rfl
  obtain ⟨PM, hPM⟩ : ∃ p, x.regs sg = p := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs sb = p := ⟨_, rfl⟩
  obtain ⟨PW, hPW⟩ : ∃ p, x.regs sw = p := ⟨_, rfl⟩
  rw [hPM] at hM
  rw [hPL] at hL
  rw [hPW] at hW
  unfold proj1
  wram_exec [hPM, hPL, hPW, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bSect K (ProjBasisW.pg K.CH)) = PM := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bSect K (ProjBasisW.pb K.CH)) = PL := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bSect K (ProjBasisW.pw K.CH)) = PW := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bSect K (ProjBasisW.beta K.CH)) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bSect K (ProjBasisW.half K.CH)) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bSect K (ProjBasisW.frontier K.CH)) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bSect_ne K (ProjBasisW.pg K.CH) hq
    have n₂ := bSect_ne K (ProjBasisW.pb K.CH) hq
    have n₃ := bSect_ne K (ProjBasisW.pw K.CH) hq
    have n₄ := bSect_ne K (ProjBasisW.beta K.CH) hq
    have n₅ := bSect_ne K (ProjBasisW.half K.CH) hq
    have n₆ := bSect_ne K (ProjBasisW.frontier K.CH) hq
    subst hx₁; wram_simp
  wram_call (ProjBasisW.exec K.CH hw (x₁.comap (bSect K)) (H := LatticeCoW.quotH M L W) a₄ a₅ a₆
    (by show MatAt w x₁.mem (x₁.regs (bSect K (ProjBasisW.pg K.CH))) M f
        rw [a₁, em₁]; exact hM)
    (by show VecListAt w x₁.mem (x₁.regs (bSect K (ProjBasisW.pb K.CH))) L.get f
        rw [a₂, em₁]; exact hL)
    (by show VecListAt w x₁.mem (x₁.regs (bSect K (ProjBasisW.pw K.CH))) W.get f
        rw [a₃, em₁]; exact hW)
    hH₁ hH₂ hH₃ (hfit.of_le (by rw [hT]; omega)))
    renamed (bSect_injective K) with y₁ ⟨⟨hSB₁, hF0₁, hF₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨PS, hPS⟩ : ∃ p, y₁.regs (bSect K (ProjBasisW.res K.CH)) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bSect K (ProjBasisW.frontier K.CH)) = F := ⟨_, rfl⟩
  rw [hPS, hF₁r] at hSB₁
  rw [hF₁r] at hF0₁ hF₁
  have hfr₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bSect_ne K j hq).trans (g₁ q hq)
  wram_exec [hPS, hF₁r]
  refine ⟨by wram_simp; exact hSB₁, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The orthogonal product** (`ProdW`) of the cosets at `pcA`, `pcB`; result in `pcP`. -/
def prod1 (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (.op (.copy (bProd K ProdW.pc1) pcA)) <|
  .seq (.op (.copy (bProd K ProdW.pc2) pcB)) <|
  .seq (.op (.copy (bProd K ProdW.frontier) frontier)) <|
  .seq (ProdW.program.rename (bProd K)) <|
  .seq (.op (.copy pcP (bProd K ProdW.res))) <|
  .op (.copy frontier (bProd K ProdW.frontier))

/-- **The orthogonal product on the word RAM**: `prod1` leaves `C₁.prod C₂` (`CosetAt`) at
`pcP`, within `prodCost C₁ C₂` instructions and cells. -/
theorem prod1_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {f : ℕ} {C₁ C₂ : CosetF n n'} (hf : x.regs frontier = f)
    (hC₁ : CosetAt w x.mem (x.regs pcA) C₁ f) (hC₂ : CosetAt w x.mem (x.regs pcB) C₂ f)
    (hfit : Fits w (f + prodCost C₁ C₂)) :
    ∃ y, ExecWithin w (prod1 K) x y (prodCost C₁ C₂) ∧
      CosetAt w y.mem (y.regs pcP) (C₁.prod C₂) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + prodCost C₁ C₂ ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ pcP → j ≠ frontier →
        y.regs j = x.regs j := by
  have hT : prodCost C₁ C₂ = ProdW.time C₁.d C₂.d C₁.gens.length C₂.gens.length +
      ProdW.alloc C₁.d C₂.d (C₁.gens.length + C₂.gens.length) + 10 := rfl
  have o₁ : ∀ i, bProd K i ≠ pcA := fun i => bProd_ne K i (by simp)
  have o₂ : ∀ i, bProd K i ≠ pcB := fun i => bProd_ne K i (by simp)
  have o₃ : ∀ i, bProd K i ≠ frontier := fun i => bProd_ne K i (by simp)
  have o₄ : ∀ i, bProd K i ≠ pcP := fun i => bProd_ne K i (by simp)
  have hinj := bProd_injective K
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pcA = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pcB = p := ⟨_, rfl⟩
  rw [hPA] at hC₁
  rw [hPB] at hC₂
  unfold prod1
  wram_exec [hPA, hPB, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bProd K ProdW.pc1) = PA := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bProd K ProdW.pc2) = PB := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bProd K ProdW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bProd_ne K ProdW.pc1 hq
    have n₂ := bProd_ne K ProdW.pc2 hq
    have n₃ := bProd_ne K ProdW.frontier hq
    subst hx₁; wram_simp
  wram_call (ProdW.exec hw (x₁.comap (bProd K)) (C₁ := C₁) (C₂ := C₂) a₃
    (by show CosetAt w x₁.mem (x₁.regs (bProd K ProdW.pc1)) C₁ f
        rw [a₁, em₁]; exact hC₁)
    (by show CosetAt w x₁.mem (x₁.regs (bProd K ProdW.pc2)) C₂ f
        rw [a₂, em₁]; exact hC₂)
    (hfit.of_le (by rw [hT]; omega)))
    renamed (bProd_injective K) with y₁ ⟨⟨hres₁, hP₁, hfr₁, hmem₁, -, -⟩, hout₁⟩
  obtain ⟨PP, hPP⟩ : ∃ p, y₁.regs (bProd K ProdW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bProd K ProdW.frontier) = F := ⟨_, rfl⟩
  rw [hPP, hF₁r] at hP₁
  rw [hF₁r] at hfr₁
  have hfr₁' : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bProd_ne K j hq).trans (g₁ q hq)
  wram_exec [hPP, hF₁r]
  refine ⟨by wram_simp; exact hP₁, by wram_simp; omega, by wram_simp; rw [hT]; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁' j hj⟩

/-- **The singleton records** (`SingletonsW`) of the list at `sb`; result in `so`. -/
def sing1 (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (.op (.copy (bSing K SingletonsW.px) sb)) <|
  .seq (.op (.copy (bSing K SingletonsW.frontier) frontier)) <|
  .seq (SingletonsW.program.rename (bSing K)) <|
  .seq (.op (.copy so (bSing K SingletonsW.res))) <|
  .op (.copy frontier (bSing K SingletonsW.frontier))

/-- **The singleton records on the word RAM**: `sing1` leaves `X.map fun x => (0, [x])`
(`RecordListAt`) at `so`, within `singCost |X|` instructions and cells. -/
theorem sing1_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {m f : ℕ} {X : List (Vec m)} (hf : x.regs frontier = f)
    (hX : VecListAt w x.mem (x.regs sb) X.get f) (hfit : Fits w (f + singCost X.length)) :
    ∃ y, ExecWithin w (sing1 K) x y (singCost X.length) ∧
      RecordListAt w y.mem (y.regs so) (X.map fun v => ((0 : ℕ), [v])) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + singCost X.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ so → j ≠ frontier → y.regs j = x.regs j := by
  have hT : singCost X.length = SingletonsW.time X.length + SingletonsW.alloc X.length + 10 :=
    rfl
  have o₁ : ∀ i, bSing K i ≠ frontier := fun i => bSing_ne K i (by simp)
  have o₂ : ∀ i, bSing K i ≠ so := fun i => bSing_ne K i (by simp)
  have o₃ : ∀ i, bSing K i ≠ sb := fun i => bSing_ne K i (by simp)
  have hinj := bSing_injective K
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs sb = p := ⟨_, rfl⟩
  rw [hPL] at hX
  unfold sing1
  wram_exec [hPL, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bSing K SingletonsW.px) = PL := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bSing K SingletonsW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := bSing_ne K SingletonsW.px hq
    have n₂ := bSing_ne K SingletonsW.frontier hq
    subst hx₁; wram_simp
  wram_call (SingletonsW.exec hw (x₁.comap (bSing K)) a₂
    (by show VecListAt w x₁.mem (x₁.regs (bSing K SingletonsW.px)) _ f
        rw [a₁, em₁]; exact hX)
    (hfit.of_le (by rw [hT]; omega)))
    renamed (bSing_injective K) with y₁ ⟨⟨hres₁, hrec₁, hfr₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bSing K SingletonsW.frontier) = F := ⟨_, rfl⟩
  rw [hF₁r] at hrec₁ hfr₁
  have hfr : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bSing_ne K j hq).trans (g₁ q hq)
  wram_exec [hres₁, hF₁r]
  refine ⟨by wram_simp; exact hrec₁, by wram_simp; omega, by wram_simp; rw [hT]; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁], fun j hj e₁ e₂ => by wram_simp; exact hfr j hj⟩

/-- **The point filter** (the code `K.P`) on `G`, `G'`, the coset at `pcP` and the record lists at
`prX`, `prY`; result in `pfo`. -/
def pf1 (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (.op (.copy (bPF K K.P.pg) pg1)) <|
  .seq (.op (.copy (bPF K K.P.pg') pg2)) <|
  .seq (.op (.copy (bPF K K.P.pc) pcP)) <|
  .seq (.op (.copy (bPF K K.P.px) prX)) <|
  .seq (.op (.copy (bPF K K.P.py) prY)) <|
  .seq (.op (.copy (bPF K K.P.beta) beta)) <|
  .seq (.op (.copy (bPF K K.P.half) half)) <|
  .seq (.op (.copy (bPF K K.P.frontier) frontier)) <|
  .seq (K.P.code.rename (bPF K)) <|
  .seq (.op (.copy pfo (bPF K K.P.res))) <|
  .op (.copy frontier (bPF K K.P.frontier))

/-- **The point filter on the word RAM**: `pf1` leaves `PF.run G G' C X Y` (`OptRepGensAt`) at
`pfo`, within `K.P.time w G G' C X Y + 20` instructions and cells. -/
theorem pf1_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {f : ℕ} {C : CosetF n n'} {X : List (Record n)}
    {Y : List (Record n')} (hG : G.PosDef) (hG' : G'.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hpg' : MatAt w x.mem (x.regs pg2) G' f)
    (hC : CosetAt w x.mem (x.regs pcP) C f) (hX : RecordListAt w x.mem (x.regs prX) X f)
    (hY : RecordListAt w x.mem (x.regs prY) Y f) (hfit : Fits w (f + K.P.time w G G' C X Y + 20)) :
    ∃ y, ExecWithin w (pf1 K) x y (K.P.time w G G' C X Y + 20) ∧
      OptRepGensAt w y.mem (y.regs pfo) (PF.run G G' C X Y) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + K.P.time w G G' C X Y + 20 ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ pfo → j ≠ frontier →
        y.regs j = x.regs j := by
  have hnd := K.P.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩, ⟨e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅⟩,
    ⟨e₁₆, e₁₇, e₁₈, e₁₉, e₂₀, e₂₁⟩, ⟨e₂₂, e₂₃, e₂₄, e₂₅, e₂₆⟩, ⟨e₂₇, e₂₈, e₂₉, e₃₀⟩,
    ⟨e₃₁, e₃₂, e₃₃⟩, ⟨e₃₄, e₃₅⟩, e₃₆⟩ := hnd
  have o₁ : ∀ i, bPF K i ≠ pg1 := fun i => bPF_ne K i (by simp)
  have o₂ : ∀ i, bPF K i ≠ pg2 := fun i => bPF_ne K i (by simp)
  have o₃ : ∀ i, bPF K i ≠ pcP := fun i => bPF_ne K i (by simp)
  have o₄ : ∀ i, bPF K i ≠ prX := fun i => bPF_ne K i (by simp)
  have o₅ : ∀ i, bPF K i ≠ prY := fun i => bPF_ne K i (by simp)
  have o₆ : ∀ i, bPF K i ≠ beta := fun i => bPF_ne K i (by simp)
  have o₇ : ∀ i, bPF K i ≠ half := fun i => bPF_ne K i (by simp)
  have o₈ : ∀ i, bPF K i ≠ frontier := fun i => bPF_ne K i (by simp)
  have o₉ : ∀ i, bPF K i ≠ pfo := fun i => bPF_ne K i (by simp)
  have hinj := bPF_injective K
  obtain ⟨P1, hP1⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ p, x.regs pcP = p := ⟨_, rfl⟩
  obtain ⟨P4, hP4⟩ : ∃ p, x.regs prX = p := ⟨_, rfl⟩
  obtain ⟨P5, hP5⟩ : ∃ p, x.regs prY = p := ⟨_, rfl⟩
  rw [hP1] at hpg
  rw [hP2] at hpg'
  rw [hP3] at hC
  rw [hP4] at hX
  rw [hP5] at hY
  unfold pf1
  wram_exec [hP1, hP2, hP3, hP4, hP5, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bPF K K.P.pg) = P1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bPF K K.P.pg') = P2 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bPF K K.P.pc) = P3 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bPF K K.P.px) = P4 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bPF K K.P.py) = P5 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bPF K K.P.beta) = radix w := by subst hx₁; wram_simp
  have a₇ : x₁.regs (bPF K K.P.half) = w / 2 := by subst hx₁; wram_simp
  have a₈ : x₁.regs (bPF K K.P.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bPF_ne K K.P.pg hq
    have m₂ := bPF_ne K K.P.pg' hq
    have m₃ := bPF_ne K K.P.pc hq
    have m₄ := bPF_ne K K.P.px hq
    have m₅ := bPF_ne K K.P.py hq
    have m₆ := bPF_ne K K.P.beta hq
    have m₇ := bPF_ne K K.P.half hq
    have m₈ := bPF_ne K K.P.frontier hq
    subst hx₁; wram_simp
  wram_call ((K.P.exec (x₁.comap (bPF K)) (G := G) (G' := G') (C := C) (X := X) (Y := Y) hw
    a₆ a₇ a₈ hG hG'
    (by show MatAt w x₁.mem (x₁.regs (bPF K K.P.pg)) G f
        rw [a₁, em₁]; exact hpg)
    (by show MatAt w x₁.mem (x₁.regs (bPF K K.P.pg')) G' f
        rw [a₂, em₁]; exact hpg')
    (by show CosetAt w x₁.mem (x₁.regs (bPF K K.P.pc)) C f
        rw [a₃, em₁]; exact hC)
    (by show RecordListAt w x₁.mem (x₁.regs (bPF K K.P.px)) X f
        rw [a₄, em₁]; exact hX)
    (by show RecordListAt w x₁.mem (x₁.regs (bPF K K.P.py)) Y f
        rw [a₅, em₁]; exact hY)
    (hfit.of_le (by omega))).rename (bPF_injective K))
    with y₁ ⟨hO₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PO, hPO⟩ : ∃ p, y₁.regs (bPF K K.P.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bPF K K.P.frontier) = F := ⟨_, rfl⟩
  rw [hPO, hF₁r] at hO₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bPF_ne K j hq).trans (g₁ q hq)
  wram_exec [hPO, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The coset with the filtered data** (`WithRepW`): `C.withRep r gs` for the coset at `pcP`
and the output `some (r, gs)` of the point filter at `pfo`; result in `pcW`. -/
def with1 (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (.op (.bin .add ta pfo cOne)) <| .seq (.op (.load ta ta)) <|
  .seq (.op (.bin .add tb pfo cTwo)) <| .seq (.op (.load tb tb)) <|
  .seq (.op (.copy (bWith K WithRepW.pc) pcP)) <|
  .seq (.op (.copy (bWith K WithRepW.pr) ta)) <|
  .seq (.op (.copy (bWith K WithRepW.pg) tb)) <|
  .seq (.op (.copy (bWith K WithRepW.frontier) frontier)) <|
  .seq (WithRepW.program.rename (bWith K)) <|
  .seq (.op (.copy pcW (bWith K WithRepW.res))) <|
  .op (.copy frontier (bWith K WithRepW.frontier))

/-- **The coset with the filtered data on the word RAM**: `with1` leaves `C.withRep r gs`
(`CosetAt`) at `pcW`, within `30` instructions and `4` cells. -/
theorem with1_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {f : ℕ} {C : CosetF n n'} {r : Fin C.d → Vec n'}
    {gs : List (GL (Fin C.d) ℤ)} (hf : x.regs frontier = f) (h1 : x.regs cOne = 1)
    (h2 : x.regs cTwo = 2) (hC : CosetAt w x.mem (x.regs pcP) C f)
    (ho : OptRepGensAt w x.mem (x.regs pfo) (some (r, gs)) f) (hfit : Fits w (f + 4)) :
    ∃ y, ExecWithin w (with1 K) x y 30 ∧
      CosetAt w y.mem (y.regs pcW) (C.withRep r gs) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + 4 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ ta → j ≠ tb → j ≠ pcW → j ≠ frontier →
        y.regs j = x.regs j := by
  have _ := hw
  have hwt : WithRepW.time = 13 := rfl
  have hwa : WithRepW.alloc = 4 := rfl
  have o₁ : ∀ i, bWith K i ≠ pcP := fun i => bWith_ne K i (by simp)
  have o₂ : ∀ i, bWith K i ≠ ta := fun i => bWith_ne K i (by simp)
  have o₃ : ∀ i, bWith K i ≠ tb := fun i => bWith_ne K i (by simp)
  have o₄ : ∀ i, bWith K i ≠ frontier := fun i => bWith_ne K i (by simp)
  have o₅ : ∀ i, bWith K i ≠ pcW := fun i => bWith_ne K i (by simp)
  have hinj := bWith_injective K
  obtain ⟨PO, hPO⟩ : ∃ p, x.regs pfo = p := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pcP = p := ⟨_, rfl⟩
  rw [hPO] at ho
  rw [hPC] at hC
  obtain ⟨hp3, -, hr, hg⟩ := ho
  have fP1 : Fits w (PO + 1) := hfit.of_le (by omega)
  have fP2 : Fits w (PO + 2) := hfit.of_le (by omega)
  unfold with1
  wram_exec [hPO, hPC, h1, h2, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bWith K WithRepW.pc) = PC := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bWith K WithRepW.pr) = x.mem (PO + 1) := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bWith K WithRepW.pg) = x.mem (PO + 2) := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bWith K WithRepW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → q ≠ ta → q ≠ tb →
      x₁.regs q = x.regs q := by
    intro q hq e₁ e₂
    have n₁ := bWith_ne K WithRepW.pc hq
    have n₂ := bWith_ne K WithRepW.pr hq
    have n₃ := bWith_ne K WithRepW.pg hq
    have n₄ := bWith_ne K WithRepW.frontier hq
    subst hx₁; wram_simp
  wram_call (WithRepW.exec (x₁.comap (bWith K)) (C := C) (r := r) (gs := gs) a₄
    (by show CosetAt w x₁.mem (x₁.regs (bWith K WithRepW.pc)) C f
        rw [a₁, em₁]; exact hC)
    (by show VecListAt w x₁.mem (x₁.regs (bWith K WithRepW.pr)) r f
        rw [a₂, em₁]; exact hr)
    (by show GLListAt w x₁.mem (x₁.regs (bWith K WithRepW.pg)) gs f
        rw [a₃, em₁]; exact hg)
    (by rw [hwa]; exact hfit))
    renamed (bWith_injective K) with y₁ ⟨⟨hres₁, hC₁, hfr₁, hmem₁, -, -, -⟩, hout₁⟩
  rw [hwa] at hfr₁
  rw [hfr₁] at hC₁
  have hfr₁' : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → q ≠ ta → q ≠ tb →
      y₁.regs q = x.regs q :=
    fun q hq e₁ e₂ => (hout₁ q fun j => bWith_ne K j hq).trans (g₁ q hq e₁ e₂)
  wram_exec [hres₁, hfr₁]
  refine ⟨by wram_simp; exact hC₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ e₃ e₄ => by wram_simp; exact hfr₁' j hj e₁ e₂⟩

/-- **The rebasing to the integral basis of the span of `X`** (`RebaseSpanW`) of the coset at
`pcW`, for the list at `px1`; the answer in `ans`. -/
def reb1 (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (.op (.copy (bReb K RebaseSpanW.pc) pcW)) <|
  .seq (.op (.copy (bReb K RebaseSpanW.px) px1)) <|
  .seq (.op (.copy (bReb K RebaseSpanW.beta) beta)) <|
  .seq (.op (.copy (bReb K RebaseSpanW.half) half)) <|
  .seq (.op (.copy (bReb K RebaseSpanW.frontier) frontier)) <|
  .seq ((RebaseSpanW.program K.CH).rename (bReb K)) <|
  .seq (.op (.copy ans (bReb K RebaseSpanW.res))) <|
  .op (.copy frontier (bReb K RebaseSpanW.frontier))

/-- **The rebasing on the word RAM**: `reb1` leaves `C.rebaseList (spanBasis (hermiteOf O) X)`
(`OptCosetAt`) at `ans`, within `rebCost K.CH C X` instructions and cells. -/
theorem reb1_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {f : ℕ} {C : CosetF n n'} {X : List (Vec n)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hC : CosetAt w x.mem (x.regs pcW) C f) (hX : VecListAt w x.mem (x.regs px1) X.get f)
    (hfit : Fits w (f + rebCost K.CH C X)) :
    ∃ y, ExecWithin w (reb1 K) x y (rebCost K.CH C X) ∧
      OptCosetAt w y.mem (y.regs ans) (C.rebaseList (spanBasis (LatticeCoW.hermiteOf O) X))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + rebCost K.CH C X ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ ans → j ≠ frontier → y.regs j = x.regs j := by
  have hT : rebCost K.CH C X = RebaseSpanW.time K.CH X n' C.d (rebHt O C X) (2 * htCoset C)
      (2 * htCoset C) C.gens.length + RebaseSpanW.alloc K.CH X n' C.d (rebHt O C X)
      (2 * htCoset C) (2 * htCoset C) C.gens.length + 10 := rfl
  obtain ⟨hsrc, hrep, hgen⟩ := htCoset_le_iff.1 (le_refl (htCoset C))
  have hsb : ∀ k l, (C.src k l).num.natAbs ≤ 2 ^ rebHt O C X ∧ (C.src k l).den ≤ 2 ^ rebHt O C X :=
    fun k l => by
      have h := ht_le_iff.1 ((hsrc k l).trans (le_max_left _ _) : ht (C.src k l) ≤ rebHt O C X)
      exact ⟨by have := le_max_left (C.src k l).num.natAbs (C.src k l).den; omega,
        by have := le_max_right (C.src k l).num.natAbs (C.src k l).den; omega⟩
  have hSb : ∀ v ∈ spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle X, ∀ l,
      (v l).num.natAbs ≤ 2 ^ rebHt O C X ∧ (v l).den ≤ 2 ^ rebHt O C X := fun v hv l => by
    have h := ht_le_iff.1 (((htPts_le_iff.1 le_rfl) v hv l).trans (le_max_right _ _) :
      ht (v l) ≤ rebHt O C X)
    exact ⟨by have := le_max_left (v l).num.natAbs (v l).den; omega,
      by have := le_max_right (v l).num.natAbs (v l).den; omega⟩
  have hgb : ∀ g ∈ C.gens, ∀ i j, ratBits (g.1 i j : ℚ) ≤ 2 * htCoset C := fun g hg i j =>
    (SectionsW.ratBits_le_two_mul_ht _).trans (by have := hgen g hg i j; omega)
  have hrb : ∀ k l, ratBits (C.rep k l) ≤ 2 * htCoset C := fun k l =>
    (SectionsW.ratBits_le_two_mul_ht _).trans (by have := hrep k l; omega)
  have o₁ : ∀ i, bReb K i ≠ pcW := fun i => bReb_ne K i (by simp)
  have o₂ : ∀ i, bReb K i ≠ px1 := fun i => bReb_ne K i (by simp)
  have o₃ : ∀ i, bReb K i ≠ beta := fun i => bReb_ne K i (by simp)
  have o₄ : ∀ i, bReb K i ≠ half := fun i => bReb_ne K i (by simp)
  have o₅ : ∀ i, bReb K i ≠ frontier := fun i => bReb_ne K i (by simp)
  have o₆ : ∀ i, bReb K i ≠ ans := fun i => bReb_ne K i (by simp)
  have hinj := bReb_injective K
  have u₁ : ((RebaseSpanW.pc : Fin (K.CH.r + 409)) : ℕ) = K.CH.r + 402 := rfl
  have u₂ : ((RebaseSpanW.px : Fin (K.CH.r + 409)) : ℕ) = K.CH.r + 403 := rfl
  have u₃ : ((RebaseSpanW.beta : Fin (K.CH.r + 409)) : ℕ) = K.CH.r + 404 := rfl
  have u₄ : ((RebaseSpanW.half : Fin (K.CH.r + 409)) : ℕ) = K.CH.r + 405 := rfl
  have u₅ : ((RebaseSpanW.frontier : Fin (K.CH.r + 409)) : ℕ) = K.CH.r + 406 := rfl
  have u₆ : ((RebaseSpanW.res : Fin (K.CH.r + 409)) : ℕ) = K.CH.r + 407 := rfl
  obtain ⟨PC, hPC⟩ : ∃ p, x.regs pcW = p := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ p, x.regs px1 = p := ⟨_, rfl⟩
  rw [hPC] at hC
  rw [hPX] at hX
  unfold reb1
  wram_exec [hPC, hPX, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bReb K RebaseSpanW.pc) = PC := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bReb K RebaseSpanW.px) = PX := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bReb K RebaseSpanW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bReb K RebaseSpanW.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bReb K RebaseSpanW.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bReb_ne K (RebaseSpanW.pc (SC := K.CH)) hq
    have m₂ := bReb_ne K (RebaseSpanW.px (SC := K.CH)) hq
    have m₃ := bReb_ne K (RebaseSpanW.beta (SC := K.CH)) hq
    have m₄ := bReb_ne K (RebaseSpanW.half (SC := K.CH)) hq
    have m₅ := bReb_ne K (RebaseSpanW.frontier (SC := K.CH)) hq
    subst hx₁; wram_simp
  wram_call (RebaseSpanW.exec K.CH hw (x₁.comap (bReb K)) (C := C) (X := X)
    (b := rebHt O C X) (βg := 2 * htCoset C) (βr := 2 * htCoset C) a₃ a₄ a₅
    (by show CosetAt w x₁.mem (x₁.regs (bReb K RebaseSpanW.pc)) C f
        rw [a₁, em₁]; exact hC)
    (by show VecListAt w x₁.mem (x₁.regs (bReb K RebaseSpanW.px)) X.get f
        rw [a₂, em₁]; exact hX)
    hsb hSb hgb hrb (hfit.of_le (by rw [hT]; omega)))
    renamed (bReb_injective K) with y₁ ⟨⟨hO₁, hres₁, hF1₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨PA, hPA⟩ : ∃ p, y₁.regs (bReb K RebaseSpanW.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bReb K RebaseSpanW.frontier) = F := ⟨_, rfl⟩
  rw [hPA, hF₁r] at hO₁
  rw [hPA] at hres₁
  rw [hF₁r] at hF1₁
  have hF0₁ : f ≤ F₁ := by
    have := OptCosetAt.mono hO₁ le_rfl
    cases hc : C.rebaseList (spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle X) with
    | none => rw [hc] at hO₁; have := hO₁.1; omega
    | some D => rw [hc] at hO₁; have := hO₁.1; omega
  have hfr₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bReb_ne K j hq).trans (g₁ q hq)
  wram_exec [hPA, hF₁r]
  refine ⟨by wram_simp; exact hO₁, by wram_simp; omega, by wram_simp; rw [hT]; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The start of Step 4** (the start code of `K.S.T4`) on the arguments at `pst`; the outcome
record in `pyd`. -/
def t4s (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (.op (.copy (bT4 K K.S.T4.pa) pst)) <|
  .seq (.op (.copy (bT4 K K.S.T4.env) env)) <|
  .seq (.op (.copy (bT4 K K.S.T4.beta) beta)) <|
  .seq (.op (.copy (bT4 K K.S.T4.half) half)) <|
  .seq (.op (.copy (bT4 K K.S.T4.frontier) frontier)) <|
  .seq (K.S.T4.startCode.rename (bT4 K)) <|
  .seq (.op (.copy pyd (bT4 K K.S.T4.res))) <|
  .op (.copy frontier (bT4 K K.S.T4.frontier))

/-- **The start of Step 4 on the word RAM**: `t4s` leaves the outcome `c4.start a` (in the state
representation of `K.S.T4`) at `pyd`, within `K.S.T4.startTime w a + 10` instructions and cells. -/
theorem t4s_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {f : ℕ} {a : Machine.Step4Args n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (harg : K.S.T4.ArgAt.At w x.mem (x.regs pst) a f)
    (hfit : Fits w (f + K.S.T4.startTime w a + 10)) :
    ∃ y, ExecWithin w (t4s K) x y (K.S.T4.startTime w a + 10) ∧
      YieldAt R K.S.T4.StateAt w y.mem (y.regs pyd) (c4.start a) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + K.S.T4.startTime w a ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ pyd → j ≠ frontier →
        y.regs j = x.regs j := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁⟩ := K.S.T4.roles_ne
  have o₁ : ∀ i, bT4 K i ≠ pst := fun i => bT4_ne K i (by simp)
  have o₂ : ∀ i, bT4 K i ≠ env := fun i => bT4_ne K i (by simp)
  have o₃ : ∀ i, bT4 K i ≠ beta := fun i => bT4_ne K i (by simp)
  have o₄ : ∀ i, bT4 K i ≠ half := fun i => bT4_ne K i (by simp)
  have o₅ : ∀ i, bT4 K i ≠ frontier := fun i => bT4_ne K i (by simp)
  have o₆ : ∀ i, bT4 K i ≠ pyd := fun i => bT4_ne K i (by simp)
  have hinj := bT4_injective K
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPS] at harg
  rw [hPE] at henv
  unfold t4s
  wram_exec [hPS, hPE, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bT4 K K.S.T4.pa) = PS := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bT4 K K.S.T4.env) = PE := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bT4 K K.S.T4.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bT4 K K.S.T4.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bT4 K K.S.T4.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bT4_ne K K.S.T4.pa hq
    have m₂ := bT4_ne K K.S.T4.env hq
    have m₃ := bT4_ne K K.S.T4.beta hq
    have m₄ := bT4_ne K K.S.T4.half hq
    have m₅ := bT4_ne K K.S.T4.frontier hq
    subst hx₁; wram_simp
  wram_call (K.S.T4.exec_start_rename (bT4_injective K) x₁ (a := a) hw a₃ a₄ a₅
    (by rw [a₂, em₁]; exact henv) (by rw [a₁, em₁]; exact harg) (hfit.of_le (by omega)))
    with y₁ ⟨hY₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PY, hPY⟩ : ∃ p, y₁.regs (bT4 K K.S.T4.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bT4 K K.S.T4.frontier) = F := ⟨_, rfl⟩
  rw [hPY, hF₁r] at hY₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bT4_ne K j hq).trans (g₁ q hq)
  wram_exec [hPY, hF₁r]
  refine ⟨by wram_simp; exact hY₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The start of Step 5** (the start code of `K.S.T5`) on the arguments at `pst`; the outcome
record in `pyd`. -/
def t5s (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (.op (.copy (bT5 K K.S.T5.pa) pst)) <|
  .seq (.op (.copy (bT5 K K.S.T5.env) env)) <|
  .seq (.op (.copy (bT5 K K.S.T5.beta) beta)) <|
  .seq (.op (.copy (bT5 K K.S.T5.half) half)) <|
  .seq (.op (.copy (bT5 K K.S.T5.frontier) frontier)) <|
  .seq (K.S.T5.startCode.rename (bT5 K)) <|
  .seq (.op (.copy pyd (bT5 K K.S.T5.res))) <|
  .op (.copy frontier (bT5 K K.S.T5.frontier))

/-- **The start of Step 5 on the word RAM.** -/
theorem t5s_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {f : ℕ} {a : Machine.Step5Args n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (harg : K.S.T5.ArgAt.At w x.mem (x.regs pst) a f)
    (hfit : Fits w (f + K.S.T5.startTime w a + 10)) :
    ∃ y, ExecWithin w (t5s K) x y (K.S.T5.startTime w a + 10) ∧
      YieldAt R K.S.T5.StateAt w y.mem (y.regs pyd) (c5.start a) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + K.S.T5.startTime w a ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ pyd → j ≠ frontier →
        y.regs j = x.regs j := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁⟩ := K.S.T5.roles_ne
  have o₁ : ∀ i, bT5 K i ≠ pst := fun i => bT5_ne K i (by simp)
  have o₂ : ∀ i, bT5 K i ≠ env := fun i => bT5_ne K i (by simp)
  have o₃ : ∀ i, bT5 K i ≠ beta := fun i => bT5_ne K i (by simp)
  have o₄ : ∀ i, bT5 K i ≠ half := fun i => bT5_ne K i (by simp)
  have o₅ : ∀ i, bT5 K i ≠ frontier := fun i => bT5_ne K i (by simp)
  have o₆ : ∀ i, bT5 K i ≠ pyd := fun i => bT5_ne K i (by simp)
  have hinj := bT5_injective K
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPS] at harg
  rw [hPE] at henv
  unfold t5s
  wram_exec [hPS, hPE, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bT5 K K.S.T5.pa) = PS := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bT5 K K.S.T5.env) = PE := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bT5 K K.S.T5.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bT5 K K.S.T5.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bT5 K K.S.T5.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bT5_ne K K.S.T5.pa hq
    have m₂ := bT5_ne K K.S.T5.env hq
    have m₃ := bT5_ne K K.S.T5.beta hq
    have m₄ := bT5_ne K K.S.T5.half hq
    have m₅ := bT5_ne K K.S.T5.frontier hq
    subst hx₁; wram_simp
  wram_call (K.S.T5.exec_start_rename (bT5_injective K) x₁ (a := a) hw a₃ a₄ a₅
    (by rw [a₂, em₁]; exact henv) (by rw [a₁, em₁]; exact harg) (hfit.of_le (by omega)))
    with y₁ ⟨hY₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PY, hPY⟩ : ∃ p, y₁.regs (bT5 K K.S.T5.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bT5 K K.S.T5.frontier) = F := ⟨_, rfl⟩
  rw [hPY, hF₁r] at hY₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bT5_ne K j hq).trans (g₁ q hq)
  wram_exec [hPY, hF₁r]
  refine ⟨by wram_simp; exact hY₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The resumption of Step 4** (the resume code of `K.S.T4`) on the state at `pst` and the
answer at `pb`; the outcome record in `pyd`. -/
def t4r (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (.op (.copy (bT4 K K.S.T4.pa) pst)) <|
  .seq (.op (.copy (bT4 K K.S.T4.pb) pb)) <|
  .seq (.op (.copy (bT4 K K.S.T4.env) env)) <|
  .seq (.op (.copy (bT4 K K.S.T4.beta) beta)) <|
  .seq (.op (.copy (bT4 K K.S.T4.half) half)) <|
  .seq (.op (.copy (bT4 K K.S.T4.frontier) frontier)) <|
  .seq (K.S.T4.resumeCode.rename (bT4 K)) <|
  .seq (.op (.copy pyd (bT4 K K.S.T4.res))) <|
  .op (.copy frontier (bT4 K K.S.T4.frontier))

/-- **The resumption of Step 4 on the word RAM.** -/
theorem t4r_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {f : ℕ} {st : c4.σ} {a : Ans n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hst : K.S.T4.StateAt.At w x.mem (x.regs pst) st f)
    (hans : R.AnsAt.At w x.mem (x.regs pb) a f)
    (hfit : Fits w (f + K.S.T4.resumeTime w st a + 10)) :
    ∃ y, ExecWithin w (t4r K) x y (K.S.T4.resumeTime w st a + 10) ∧
      YieldAt R K.S.T4.StateAt w y.mem (y.regs pyd) (c4.resume st a) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + K.S.T4.resumeTime w st a ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ pyd → j ≠ frontier →
        y.regs j = x.regs j := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁⟩ := K.S.T4.roles_ne
  have o₁ : ∀ i, bT4 K i ≠ pst := fun i => bT4_ne K i (by simp)
  have o₇ : ∀ i, bT4 K i ≠ pb := fun i => bT4_ne K i (by simp)
  have o₂ : ∀ i, bT4 K i ≠ env := fun i => bT4_ne K i (by simp)
  have o₃ : ∀ i, bT4 K i ≠ beta := fun i => bT4_ne K i (by simp)
  have o₄ : ∀ i, bT4 K i ≠ half := fun i => bT4_ne K i (by simp)
  have o₅ : ∀ i, bT4 K i ≠ frontier := fun i => bT4_ne K i (by simp)
  have o₆ : ∀ i, bT4 K i ≠ pyd := fun i => bT4_ne K i (by simp)
  have hinj := bT4_injective K
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPS] at hst
  rw [hPB] at hans
  rw [hPE] at henv
  unfold t4r
  wram_exec [hPS, hPB, hPE, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bT4 K K.S.T4.pa) = PS := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bT4 K K.S.T4.pb) = PB := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bT4 K K.S.T4.env) = PE := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bT4 K K.S.T4.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bT4 K K.S.T4.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bT4 K K.S.T4.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bT4_ne K K.S.T4.pa hq
    have m₆ := bT4_ne K K.S.T4.pb hq
    have m₂ := bT4_ne K K.S.T4.env hq
    have m₃ := bT4_ne K K.S.T4.beta hq
    have m₄ := bT4_ne K K.S.T4.half hq
    have m₅ := bT4_ne K K.S.T4.frontier hq
    subst hx₁; wram_simp
  wram_call (K.S.T4.exec_resume_rename (bT4_injective K) x₁ (st := st) (a := a) hw a₃ a₄ a₅
    (by rw [a₂, em₁]; exact henv) (by rw [a₁, em₁]; exact hst) (by rw [a₆, em₁]; exact hans)
    (hfit.of_le (by omega)))
    with y₁ ⟨hY₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PY, hPY⟩ : ∃ p, y₁.regs (bT4 K K.S.T4.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bT4 K K.S.T4.frontier) = F := ⟨_, rfl⟩
  rw [hPY, hF₁r] at hY₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bT4_ne K j hq).trans (g₁ q hq)
  wram_exec [hPY, hF₁r]
  refine ⟨by wram_simp; exact hY₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-- **The resumption of Step 5** (the resume code of `K.S.T5`). -/
def t5r (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (.op (.copy (bT5 K K.S.T5.pa) pst)) <|
  .seq (.op (.copy (bT5 K K.S.T5.pb) pb)) <|
  .seq (.op (.copy (bT5 K K.S.T5.env) env)) <|
  .seq (.op (.copy (bT5 K K.S.T5.beta) beta)) <|
  .seq (.op (.copy (bT5 K K.S.T5.half) half)) <|
  .seq (.op (.copy (bT5 K K.S.T5.frontier) frontier)) <|
  .seq (K.S.T5.resumeCode.rename (bT5 K)) <|
  .seq (.op (.copy pyd (bT5 K K.S.T5.res))) <|
  .op (.copy frontier (bT5 K K.S.T5.frontier))

/-- **The resumption of Step 5 on the word RAM.** -/
theorem t5r_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {f : ℕ} {st : c5.σ} {a : Ans n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hst : K.S.T5.StateAt.At w x.mem (x.regs pst) st f)
    (hans : R.AnsAt.At w x.mem (x.regs pb) a f)
    (hfit : Fits w (f + K.S.T5.resumeTime w st a + 10)) :
    ∃ y, ExecWithin w (t5r K) x y (K.S.T5.resumeTime w st a + 10) ∧
      YieldAt R K.S.T5.StateAt w y.mem (y.regs pyd) (c5.resume st a) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + K.S.T5.resumeTime w st a ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ pyd → j ≠ frontier →
        y.regs j = x.regs j := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁⟩ := K.S.T5.roles_ne
  have o₁ : ∀ i, bT5 K i ≠ pst := fun i => bT5_ne K i (by simp)
  have o₇ : ∀ i, bT5 K i ≠ pb := fun i => bT5_ne K i (by simp)
  have o₂ : ∀ i, bT5 K i ≠ env := fun i => bT5_ne K i (by simp)
  have o₃ : ∀ i, bT5 K i ≠ beta := fun i => bT5_ne K i (by simp)
  have o₄ : ∀ i, bT5 K i ≠ half := fun i => bT5_ne K i (by simp)
  have o₅ : ∀ i, bT5 K i ≠ frontier := fun i => bT5_ne K i (by simp)
  have o₆ : ∀ i, bT5 K i ≠ pyd := fun i => bT5_ne K i (by simp)
  have hinj := bT5_injective K
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPS] at hst
  rw [hPB] at hans
  rw [hPE] at henv
  unfold t5r
  wram_exec [hPS, hPB, hPE, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bT5 K K.S.T5.pa) = PS := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bT5 K K.S.T5.pb) = PB := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bT5 K K.S.T5.env) = PE := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bT5 K K.S.T5.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bT5 K K.S.T5.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bT5 K K.S.T5.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bT5_ne K K.S.T5.pa hq
    have m₆ := bT5_ne K K.S.T5.pb hq
    have m₂ := bT5_ne K K.S.T5.env hq
    have m₃ := bT5_ne K K.S.T5.beta hq
    have m₄ := bT5_ne K K.S.T5.half hq
    have m₅ := bT5_ne K K.S.T5.frontier hq
    subst hx₁; wram_simp
  wram_call (K.S.T5.exec_resume_rename (bT5_injective K) x₁ (st := st) (a := a) hw a₃ a₄ a₅
    (by rw [a₂, em₁]; exact henv) (by rw [a₁, em₁]; exact hst) (by rw [a₆, em₁]; exact hans)
    (hfit.of_le (by omega)))
    with y₁ ⟨hY₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PY, hPY⟩ : ∃ p, y₁.regs (bT5 K K.S.T5.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bT5 K K.S.T5.frontier) = F := ⟨_, rfl⟩
  rw [hPY, hF₁r] at hY₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₁ : ∀ q : Fin (zone K + 56), zone K ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bT5_ne K j hq).trans (g₁ q hq)
  wram_exec [hPY, hF₁r]
  refine ⟨by wram_simp; exact hY₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₁ j hj⟩

/-! ### Calls with copied inputs and outputs -/

/-- `span1` on the list at `rb`, the result copied to `ro`. -/
def spanAt (K : ShellCodes R PF O GO SO G G' c4 c5) (rb ro : Fin (zone K + 56)) :
    Code .standard (zone K + 56) := ram[ sb ← rb; ⟪span1 K⟫; ro ← so ]

/-- `spanAt` leaves `spanBasis (hermiteOf O) L` at `ro`. -/
theorem spanAt_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {m : ℕ} {L : List (Vec m)} {f : ℕ} (rb ro : Fin (zone K + 56))
    (hro : ro ≠ frontier) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hL : VecListAt w x.mem (x.regs rb) L.get f)
    (hfit : Fits w (f + spanCost K.CH L)) :
    ∃ y, ExecWithin w (spanAt K rb ro) x y (spanCost K.CH L + 2) ∧
      VecListAt w y.mem (y.regs ro) (spanBasis (LatticeCoW.hermiteOf O) L).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + spanCost K.CH L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ sb → j ≠ so → j ≠ ro → j ≠ frontier →
        y.regs j = x.regs j := by
  unfold spanAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ j : Fin (zone K + 56), j ≠ sb → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  have esb : x₁.regs sb = x.regs rb := by subst hx₁; wram_simp
  wram_call (span1_exec K hw x₁ ((e₁ beta (by simp)).trans hbeta) ((e₁ half (by simp)).trans hhalf)
    ((e₁ frontier (by simp)).trans hf) (by rw [esb, em₁]; exact hL) hfit)
    with y₁ ⟨hS, hF0, hF1, hm, hfr⟩
  wram_exec
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun j hj a₁ a₂ a₃ a₄ => ?_⟩
  · wram_simp [hro]; exact hS
  · wram_simp [hro]; exact hF0
  · wram_simp [hro]; exact hF1
  · wram_simp; rw [hm a ha, em₁]
  · wram_simp [a₃]; rw [hfr j hj a₂ a₄, e₁ j a₁]

/-- `sect1` on `(M, L, W)` at `rg`, `rb`, `rw`, the result copied to `ro`. -/
def sectAt (K : ShellCodes R PF O GO SO G G' c4 c5) (rg rb rw ro : Fin (zone K + 56)) :
    Code .standard (zone K + 56) := ram[ sg ← rg; sb ← rb; sw ← rw; ⟪sect1 K⟫; ro ← so ]

/-- `sectAt` leaves `sectionBasis (hermiteOf O) M L W` at `ro`. -/
theorem sectAt_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {m f : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {L W : List (Vec m)}
    (rg rb rw ro : Fin (zone K + 56)) (hb : rb ≠ sg) (hw₁ : rw ≠ sg) (hw₂ : rw ≠ sb)
    (hro : ro ≠ frontier) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hM : MatAt w x.mem (x.regs rg) M f)
    (hL : VecListAt w x.mem (x.regs rb) L.get f) (hW : VecListAt w x.mem (x.regs rw) W.get f)
    (hfit : Fits w (f + sectCost K.CH M L W)) :
    ∃ y, ExecWithin w (sectAt K rg rb rw ro) x y (sectCost K.CH M L W + 4) ∧
      VecListAt w y.mem (y.regs ro) (sectionBasis (LatticeCoW.hermiteOf O) M L W).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + sectCost K.CH M L W ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ sg → j ≠ sb → j ≠ sw → j ≠ so → j ≠ ro →
        j ≠ frontier → y.regs j = x.regs j := by
  unfold sectAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ j : Fin (zone K + 56), j ≠ sg → j ≠ sb → j ≠ sw → x₁.regs j = x.regs j := by
    intro j h₁ h₂ h₃; subst hx₁; wram_simp
  have esg : x₁.regs sg = x.regs rg := by subst hx₁; wram_simp
  have esb : x₁.regs sb = x.regs rb := by subst hx₁; wram_simp
  have esw : x₁.regs sw = x.regs rw := by subst hx₁; wram_simp
  wram_call (sect1_exec K hw x₁ ((e₁ beta (by simp) (by simp) (by simp)).trans hbeta)
    ((e₁ half (by simp) (by simp) (by simp)).trans hhalf)
    ((e₁ frontier (by simp) (by simp) (by simp)).trans hf) (by rw [esg, em₁]; exact hM)
    (by rw [esb, em₁]; exact hL) (by rw [esw, em₁]; exact hW) hfit)
    with y₁ ⟨hS, hF0, hF1, hm, hfr⟩
  wram_exec
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun j hj a₁ a₂ a₃ a₄ a₅ a₆ => ?_⟩
  · wram_simp [hro]; exact hS
  · wram_simp [hro]; exact hF0
  · wram_simp [hro]; exact hF1
  · wram_simp; rw [hm a ha, em₁]
  · wram_simp [a₅]; rw [hfr j hj a₄ a₆, e₁ j a₁ a₂ a₃]

/-- `proj1` on `(M, L, W)` at `rg`, `rb`, `rw`, the result copied to `ro`. -/
def projAt (K : ShellCodes R PF O GO SO G G' c4 c5) (rg rb rw ro : Fin (zone K + 56)) :
    Code .standard (zone K + 56) := ram[ sg ← rg; sb ← rb; sw ← rw; ⟪proj1 K⟫; ro ← so ]

/-- `projAt` leaves `projBasis (hermiteOf O) M L W` at `ro`. -/
theorem projAt_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {m f : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {L W : List (Vec m)}
    (rg rb rw ro : Fin (zone K + 56)) (hb : rb ≠ sg) (hw₁ : rw ≠ sg) (hw₂ : rw ≠ sb)
    (hro : ro ≠ frontier) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hM : MatAt w x.mem (x.regs rg) M f)
    (hL : VecListAt w x.mem (x.regs rb) L.get f) (hW : VecListAt w x.mem (x.regs rw) W.get f)
    (hfit : Fits w (f + projCost K.CH M L W)) :
    ∃ y, ExecWithin w (projAt K rg rb rw ro) x y (projCost K.CH M L W + 4) ∧
      VecListAt w y.mem (y.regs ro) (projBasis (LatticeCoW.hermiteOf O) M L W).get
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + projCost K.CH M L W ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ sg → j ≠ sb → j ≠ sw → j ≠ so → j ≠ ro →
        j ≠ frontier → y.regs j = x.regs j := by
  unfold projAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ j : Fin (zone K + 56), j ≠ sg → j ≠ sb → j ≠ sw → x₁.regs j = x.regs j := by
    intro j h₁ h₂ h₃; subst hx₁; wram_simp
  have esg : x₁.regs sg = x.regs rg := by subst hx₁; wram_simp
  have esb : x₁.regs sb = x.regs rb := by subst hx₁; wram_simp
  have esw : x₁.regs sw = x.regs rw := by subst hx₁; wram_simp
  wram_call (proj1_exec K hw x₁ ((e₁ beta (by simp) (by simp) (by simp)).trans hbeta)
    ((e₁ half (by simp) (by simp) (by simp)).trans hhalf)
    ((e₁ frontier (by simp) (by simp) (by simp)).trans hf) (by rw [esg, em₁]; exact hM)
    (by rw [esb, em₁]; exact hL) (by rw [esw, em₁]; exact hW) hfit)
    with y₁ ⟨hS, hF0, hF1, hm, hfr⟩
  wram_exec
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun j hj a₁ a₂ a₃ a₄ a₅ a₆ => ?_⟩
  · wram_simp [hro]; exact hS
  · wram_simp [hro]; exact hF0
  · wram_simp [hro]; exact hF1
  · wram_simp; rw [hm a ha, em₁]
  · wram_simp [a₅]; rw [hfr j hj a₄ a₆, e₁ j a₁ a₂ a₃]

/-- `sing1` on the list at `rb`, the result copied to `ro`. -/
def singAt (K : ShellCodes R PF O GO SO G G' c4 c5) (rb ro : Fin (zone K + 56)) :
    Code .standard (zone K + 56) := ram[ sb ← rb; ⟪sing1 K⟫; ro ← so ]

/-- `singAt` leaves `X.map fun x => (0, [x])` at `ro`. -/
theorem singAt_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {m f : ℕ} {X : List (Vec m)} (rb ro : Fin (zone K + 56))
    (hro : ro ≠ frontier) (hf : x.regs frontier = f) (hX : VecListAt w x.mem (x.regs rb) X.get f)
    (hfit : Fits w (f + singCost X.length)) :
    ∃ y, ExecWithin w (singAt K rb ro) x y (singCost X.length + 2) ∧
      RecordListAt w y.mem (y.regs ro) (X.map fun v => ((0 : ℕ), [v])) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + singCost X.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ sb → j ≠ so → j ≠ ro → j ≠ frontier →
        y.regs j = x.regs j := by
  unfold singAt
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ j : Fin (zone K + 56), j ≠ sb → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  have esb : x₁.regs sb = x.regs rb := by subst hx₁; wram_simp
  wram_call (sing1_exec K hw x₁ ((e₁ frontier (by simp)).trans hf) (by rw [esb, em₁]; exact hX)
    hfit) with y₁ ⟨hS, hF0, hF1, hm, hfr⟩
  wram_exec
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun j hj a₁ a₂ a₃ a₄ => ?_⟩
  · wram_simp [hro]; exact hS
  · wram_simp [hro]; exact hF0
  · wram_simp [hro]; exact hF1
  · wram_simp; rw [hm a ha, em₁]
  · wram_simp [a₃]; rw [hfr j hj a₂ a₄, e₁ j a₁]

end Called

/-! ### The transitions -/

section Transitions

variable {R : CoRep n n'} {PF : PointFilter} {O : SquareHNFOracle} {GO : GraphIsoOracle}
  {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {c4 : StepCo (Machine.Step4Args n n') n n'} {c5 : StepCo (Machine.Step5Args n n') n n'}

/-- The state representation of the shell step: the tagged sum of the states of Step 3
(`step3Rep`) and of the codes of Steps 4 and 5. -/
abbrev shellStateRep (K : ShellCodes R PF O GO SO G G' c4 c5) :
    MemRep (Step3CoState n n' ⊕ c4.σ ⊕ c5.σ) :=
  sumRep (step3Rep O G G') K.S.T4.StateAt K.S.T5.StateAt

/-- The instruction bound (and allocation) of the start of Step 3: two section bases and two
projection bases. -/
def step3Cost (CH : SquareHNFCode O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (X : List (Vec n)) (X' : List (Vec n')) (W : List (Vec n))
    (W' : List (Vec n')) : ℕ :=
  sectCost CH G (spanBasis (LatticeCoW.hermiteOf O) X) W +
    sectCost CH G' (spanBasis (LatticeCoW.hermiteOf O) X') W' +
    projCost CH G (spanBasis (LatticeCoW.hermiteOf O) X) W +
    projCost CH G' (spanBasis (LatticeCoW.hermiteOf O) X') W' + 100

/-- **The start of Step 3** (`step3CoStart`, Eq. (13)): the section bases `K₁`, `K₁'`
(`SectionBasisW`) and the projection bases `K₂`, `K₂'` (`ProjBasisW`) of the integral bases of
the spans (at `ps1`, `ps2`) with respect to the cut bases (at `pw1`, `pw2`), then the request
`L(K₁, K₁')` with the state `first` (`req3`). -/
def step3Start (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) := ram[
  ⟪sectAt K pg1 ps1 pw1 pk1⟫; ⟪sectAt K pg2 ps2 pw2 pk2⟫; ⟪projAt K pg1 ps1 pw1 pq1⟫;
  ⟪projAt K pg2 ps2 pw2 pq2⟫; ⟪req3⟫ ]

/-- **The start of Step 3 on the word RAM.** -/
theorem step3Start_exec (hR : Compat R G G') (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (zone K + 56)) {f : ℕ} {X : List (Vec n)} {X' : List (Vec n')}
    {W : List (Vec n)} {W' : List (Vec n')}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hpg' : MatAt w x.mem (x.regs pg2) G' f)
    (hpx : VecListAt w x.mem (x.regs px1) X.get f) (hpx' : VecListAt w x.mem (x.regs px2) X'.get f)
    (hps : VecListAt w x.mem (x.regs ps1) (spanBasis (LatticeCoW.hermiteOf O) X).get f)
    (hps' : VecListAt w x.mem (x.regs ps2) (spanBasis (LatticeCoW.hermiteOf O) X').get f)
    (hpw : VecListAt w x.mem (x.regs pw1) W.get f) (hpw' : VecListAt w x.mem (x.regs pw2) W'.get f)
    (hfit : Fits w (f + step3Cost K.CH G G' X X' W W')) :
    ∃ y, ExecWithin w (step3Start K) x y (step3Cost K.CH G G' X X' W W') ∧
      YieldAt R (shellStateRep K) w y.mem (y.regs res)
        (Machine.mapYield Sum.inl (step3CoStart (LatticeCoW.hermiteOf O) G G' X X' W W'))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + step3Cost K.CH G G' X X' W W' ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  have hT : step3Cost K.CH G G' X X' W W' =
      sectCost K.CH G (spanBasis (LatticeCoW.hermiteOf O) X) W +
      sectCost K.CH G' (spanBasis (LatticeCoW.hermiteOf O) X') W' +
      projCost K.CH G (spanBasis (LatticeCoW.hermiteOf O) X) W +
      projCost K.CH G' (spanBasis (LatticeCoW.hermiteOf O) X') W' + 100 := rfl
  have hfits : ∀ v, v ≤ f + step3Cost K.CH G G' X X' W W' → Fits w v := fun v hv => hfit.of_le hv
  unfold step3Start
  -- the frame of the four calls: the registers they do not write
  have keep : ∀ j : Fin (zone K + 56), j ∈ [pg1, pg2, ps1, ps2, pw1, pw2, px1, px2, cZero, cOne,
      env, beta, half] → zone K ≤ (j : ℕ) ∧ j ≠ sg ∧ j ≠ sb ∧ j ≠ sw ∧ j ≠ so ∧ j ≠ frontier ∧
      j ≠ pk1 ∧ j ≠ pk2 ∧ j ≠ pq1 ∧ j ≠ pq2 := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  -- 1. the section basis of `X`
  wram_exec
  wram_call (sectAt_exec K hw x pg1 ps1 pw1 pk1 (by simp) (by simp) (by simp) (by simp) hbeta hhalf
    hf hpg hps hpw (hfits _ (by rw [hT]; omega))) with y₁ ⟨hK₁, hF0₁, hF1₁, hm₁, hfr₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hK₁ hF0₁ hF1₁
  have k₁ : ∀ j, j ∈ [pg1, pg2, ps1, ps2, pw1, pw2, px1, px2, cZero, cOne, env, beta, half] →
      y₁.regs j = x.regs j := fun j hj => by
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, -, -, -, -⟩ := keep j hj
    exact hfr₁ j h₀ h₁ h₂ h₃ h₄ (by rintro rfl; simp at hj) h₅
  have hm1 : ∀ a < f, y₁.mem a = x.mem a := hm₁
  have mv₁ : ∀ {p r k : ℕ} {V : Fin r → Fin k → ℚ}, VecListAt w x.mem p V f →
      VecListAt w y₁.mem p V F₁ := fun h => Proj.vecListAt_mono (h.mono_mem hm1) hF0₁
  -- 2. the section basis of `X'`
  wram_exec
  wram_call (sectAt_exec K hw y₁ pg2 ps2 pw2 pk2 (by simp) (by simp) (by simp) (by simp)
    (by rw [k₁ beta (by simp)]; exact hbeta) (by rw [k₁ half (by simp)]; exact hhalf) hF₁
    (by rw [k₁ pg2 (by simp)]; exact RatVec.matAt_mono (hpg'.mono_mem hm1) hF0₁)
    (by rw [k₁ ps2 (by simp)]; exact mv₁ hps')
    (by rw [k₁ pw2 (by simp)]; exact mv₁ hpw') (hfits _ (by rw [hT]; omega)))
    with y₂ ⟨hK₂, hF0₂, hF1₂, hm₂, hfr₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hK₂ hF0₂ hF1₂
  have k₂ : ∀ j, j ∈ [pg1, pg2, ps1, ps2, pw1, pw2, px1, px2, cZero, cOne, env, beta, half] →
      y₂.regs j = x.regs j := fun j hj => by
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, -, -, -, -⟩ := keep j hj
    rw [hfr₂ j h₀ h₁ h₂ h₃ h₄ (by rintro rfl; simp at hj) h₅, k₁ j hj]
  have hm2 : ∀ a < F₁, y₂.mem a = y₁.mem a := hm₂
  have mv₂ : ∀ {p r k : ℕ} {V : Fin r → Fin k → ℚ}, VecListAt w x.mem p V f →
      VecListAt w y₂.mem p V F₂ := fun h =>
    Proj.vecListAt_mono ((mv₁ h).mono_mem hm2) hF0₂
  have k₂pk1 : y₂.regs pk1 = y₁.regs pk1 :=
    hfr₂ pk1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  -- 3. the projection basis of `X`
  wram_exec
  wram_call (projAt_exec K hw y₂ pg1 ps1 pw1 pq1 (by simp) (by simp) (by simp) (by simp)
    (by rw [k₂ beta (by simp)]; exact hbeta) (by rw [k₂ half (by simp)]; exact hhalf) hF₂
    (by rw [k₂ pg1 (by simp)]
        exact RatVec.matAt_mono ((RatVec.matAt_mono (hpg.mono_mem hm1) hF0₁).mono_mem hm2) hF0₂)
    (by rw [k₂ ps1 (by simp)]; exact mv₂ hps)
    (by rw [k₂ pw1 (by simp)]; exact mv₂ hpw) (hfits _ (by rw [hT]; omega)))
    with y₃ ⟨hQ₁, hF0₃, hF1₃, hm₃, hfr₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at hQ₁ hF0₃ hF1₃
  have k₃ : ∀ j, j ∈ [pg1, pg2, ps1, ps2, pw1, pw2, px1, px2, cZero, cOne, env, beta, half] →
      y₃.regs j = x.regs j := fun j hj => by
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, -, -, -, -⟩ := keep j hj
    rw [hfr₃ j h₀ h₁ h₂ h₃ h₄ (by rintro rfl; simp at hj) h₅, k₂ j hj]
  have hm3 : ∀ a < F₂, y₃.mem a = y₂.mem a := hm₃
  have mv₃ : ∀ {p r k : ℕ} {V : Fin r → Fin k → ℚ}, VecListAt w x.mem p V f →
      VecListAt w y₃.mem p V F₃ := fun h =>
    Proj.vecListAt_mono ((mv₂ h).mono_mem hm3) hF0₃
  have k₃pk1 : y₃.regs pk1 = y₁.regs pk1 := by
    rw [hfr₃ pk1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), k₂pk1]
  have k₃pk2 : y₃.regs pk2 = y₂.regs pk2 :=
    hfr₃ pk2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  -- 4. the projection basis of `X'`
  wram_exec
  wram_call (projAt_exec K hw y₃ pg2 ps2 pw2 pq2 (by simp) (by simp) (by simp) (by simp)
    (by rw [k₃ beta (by simp)]; exact hbeta) (by rw [k₃ half (by simp)]; exact hhalf) hF₃
    (by rw [k₃ pg2 (by simp)]
        exact RatVec.matAt_mono ((RatVec.matAt_mono ((RatVec.matAt_mono (hpg'.mono_mem hm1)
          hF0₁).mono_mem hm2) hF0₂).mono_mem hm3) hF0₃)
    (by rw [k₃ ps2 (by simp)]; exact mv₃ hps')
    (by rw [k₃ pw2 (by simp)]; exact mv₃ hpw') (hfits _ (by rw [hT]; omega)))
    with y₄ ⟨hQ₂, hF0₄, hF1₄, hm₄, hfr₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
  rw [hF₄] at hQ₂ hF0₄ hF1₄
  have k₄ : ∀ j, j ∈ [pg1, pg2, ps1, ps2, pw1, pw2, px1, px2, cZero, cOne, env, beta, half] →
      y₄.regs j = x.regs j := fun j hj => by
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, -, -, -, -⟩ := keep j hj
    rw [hfr₄ j h₀ h₁ h₂ h₃ h₄ (by rintro rfl; simp at hj) h₅, k₃ j hj]
  have hm4 : ∀ a < F₃, y₄.mem a = y₃.mem a := hm₄
  have k₄pk1 : y₄.regs pk1 = y₁.regs pk1 := by
    rw [hfr₄ pk1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), k₃pk1]
  have k₄pk2 : y₄.regs pk2 = y₂.regs pk2 := by
    rw [hfr₄ pk2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), k₃pk2]
  have k₄pq1 : y₄.regs pq1 = y₃.regs pq1 :=
    hfr₄ pq1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  -- 5. the records
  wram_call (req3_exec y₄ hF₄ (by rw [k₄ cZero (by simp)]; exact h0)
    (by rw [k₄ cOne (by simp)]; exact h1) (hfits _ (by rw [hT]; omega)))
    with y₅ ⟨hres, hfr, hcells, hm₅, hregs⟩
  have hm5 : ∀ a < F₄, y₅.mem a = y₄.mem a := hm₅
  refine ⟨by rw [hT]; omega, ?_, by omega, by rw [hT]; omega, fun a ha => ?_, ?_, ?_, ?_⟩
  · rw [hres, hfr]
    have m₄₁ : ∀ a < F₁, y₄.mem a = y₁.mem a := fun a ha => by
      rw [hm4 a (by omega), hm3 a (by omega), hm2 a ha]
    have m₄₂ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by
      rw [hm4 a (by omega), hm3 a ha]
    refine yieldAt_req3 hR K.S.T4.StateAt K.S.T5.StateAt (m₀ := y₄.mem) hcells hm5 ?_ ?_ ?_ ?_
      ?_ hQ₂
    · rw [k₄pk1]; exact Proj.vecListAt_mono (hK₁.mono_mem m₄₁) (by omega)
    · rw [k₄pk2]; exact Proj.vecListAt_mono (hK₂.mono_mem m₄₂) (by omega)
    · rw [k₄ px1 (by simp)]
      exact Proj.vecListAt_mono ((mv₃ hpx).mono_mem hm4) hF0₄
    · rw [k₄ px2 (by simp)]
      exact Proj.vecListAt_mono ((mv₃ hpx').mono_mem hm4) hF0₄
    · rw [k₄pq1]; exact Proj.vecListAt_mono (hQ₁.mono_mem hm4) hF0₄
  · rw [hm5 a (by omega), hm4 a (by omega), hm3 a (by omega), hm2 a (by omega), hm1 a ha]
  · rw [hregs env (by simp) (by simp) (by simp) (by simp) (by simp), k₄ env (by simp)]
  · rw [hregs beta (by simp) (by simp) (by simp) (by simp) (by simp), k₄ beta (by simp)]
  · rw [hregs half (by simp) (by simp) (by simp) (by simp) (by simp), k₄ half (by simp)]

/-- **The start of Step 4**: the argument record (`arg4Rec`), the start code of `K.S.T4`, and
the relabelling of its outcome with the tag `1`. -/
def step4Start (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) := ram[
  ⟪arg4Rec⟫; ⟪t4s K⟫; ⟪lift cOne⟫ ]

/-- **The start of Step 4 on the word RAM.** -/
theorem step4Start_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {f D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    {W : List (Vec n)} {W' : List (Vec n')}
    (hb : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W')
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (hD : x.regs dd = D)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hpx : VecListAt w x.mem (x.regs px1) X.get f) (hpx' : VecListAt w x.mem (x.regs px2) X'.get f)
    (hpw : VecListAt w x.mem (x.regs pw1) W.get f) (hpw' : VecListAt w x.mem (x.regs pw2) W'.get f)
    (hfit : Fits w (f + K.S.T4.startTime w (D, X, X', W, W') + 60)) :
    ∃ y, ExecWithin w (step4Start K) x y (K.S.T4.startTime w (D, X, X', W, W') + 60) ∧
      YieldAt R (shellStateRep K) w y.mem (y.regs res)
        (Machine.mapYield (fun s => Sum.inr (Sum.inl s)) (c4.start (D, X, X', W, W')))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + K.S.T4.startTime w (D, X, X', W, W') + 60 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  obtain ⟨T, hT⟩ : ∃ T, K.S.T4.startTime w (D, X, X', W, W') = T := ⟨_, rfl⟩
  rw [hT] at hfit ⊢
  unfold step4Start
  wram_exec
  wram_call (arg4Rec_exec x hf h1 (hfit.of_le (by omega)))
    with y₁ ⟨hpst, hfr₁, e0, e1, e2, e3, e4, hm₁, hr₁⟩
  have mv : ∀ {p r k : ℕ} {V : Fin r → Fin k → ℚ}, VecListAt w x.mem p V f →
      VecListAt w y₁.mem p V (f + 5) := fun h =>
    Proj.vecListAt_mono (h.mono_mem fun a ha => hm₁ a ha) (by omega)
  have hA : Step4ArgAt w y₁.mem f (D, X, X', W, W') (f + 5) :=
    ⟨by omega, by rw [e0, hD], by rw [e1]; exact mv hpx, by rw [e2]; exact mv hpx',
      by rw [e3]; exact mv hpw, by rw [e4]; exact mv hpw'⟩
  have k₁ : ∀ j : Fin (zone K + 56), j ≠ tb → j ≠ pst → j ≠ frontier → y₁.regs j = x.regs j :=
    hr₁
  wram_exec
  wram_call (t4s_exec K hw y₁ (a := (D, X, X', W, W'))
    ((k₁ beta (by simp) (by simp) (by simp)).trans hbeta)
    ((k₁ half (by simp) (by simp) (by simp)).trans hhalf) hfr₁
    (by rw [k₁ env (by simp) (by simp) (by simp)]
        exact R.EnvAt.mono (R.EnvAt.mono_mem henv fun a ha => hm₁ a ha) (by omega))
    (by rw [hpst]; exact K.S.arg4 hb hA) (hfit.of_le (by omega)))
    with y₂ ⟨hY₂, hF0₂, hF1₂, hm₂, hr₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hY₂ hF0₂ hF1₂
  have k₂ : ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ pyd → j ≠ frontier → j ≠ tb →
      j ≠ pst → y₂.regs j = x.regs j := fun j hj e₁ e₂ e₃ e₄ =>
    (hr₂ j hj e₁ e₂).trans (k₁ j e₃ e₄ e₂)
  wram_call (lift_exec (S := K.S.T4.StateAt) (S' := shellStateRep K)
    (g := fun s => Sum.inr (Sum.inl s)) (k := 1) (fun hq h0' hs => ⟨hq, h0', hs⟩) y₂ cOne
    (by simp) (by simp) (by simp)
    ((k₂ cOne (by simp) (by simp) (by simp) (by simp) (by simp)).trans h1) hF₂
    ((k₂ cZero (by simp) (by simp) (by simp) (by simp) (by simp)).trans h0)
    ((k₂ cOne (by simp) (by simp) (by simp) (by simp) (by simp)).trans h1)
    ((k₂ cTwo (by simp) (by simp) (by simp) (by simp) (by simp)).trans h2) hY₂
    (hfit.of_le (by omega)))
    with y₃ ⟨hY₃, hF0₃, hF1₃, hm₃, hr₃⟩
  refine ⟨by omega, hY₃, by omega, by omega,
    fun a ha => by rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha], ?_, ?_, ?_⟩
  · rw [hr₃ env (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact k₂ env (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [hr₃ beta (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact k₂ beta (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [hr₃ half (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact k₂ half (by simp) (by simp) (by simp) (by simp) (by simp)

/-- **The start of Step 5**: the argument record (`arg5Rec`), the start code of `K.S.T5`, and
the relabelling of its outcome with the tag `2`. -/
def step5Start (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) := ram[
  ⟪arg5Rec⟫; ⟪t5s K⟫; ⟪lift cTwo⟫ ]

/-- **The start of Step 5 on the word RAM.** -/
theorem step5Start_exec (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone K + 56)) {f D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')} {ρ' : ℚ}
    (hb : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .stars)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (hD : x.regs dd = D)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hpx : VecListAt w x.mem (x.regs px1) X.get f) (hpx' : VecListAt w x.mem (x.regs px2) X'.get f)
    (hpr : RatAt w x.mem (x.regs pr1) ρ f) (hpr' : RatAt w x.mem (x.regs pr2) ρ' f)
    (hfit : Fits w (f + K.S.T5.startTime w (D, X, X', ρ, ρ') + 60)) :
    ∃ y, ExecWithin w (step5Start K) x y (K.S.T5.startTime w (D, X, X', ρ, ρ') + 60) ∧
      YieldAt R (shellStateRep K) w y.mem (y.regs res)
        (Machine.mapYield (fun s => Sum.inr (Sum.inr s)) (c5.start (D, X, X', ρ, ρ')))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + K.S.T5.startTime w (D, X, X', ρ, ρ') + 60 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  obtain ⟨T, hT⟩ : ∃ T, K.S.T5.startTime w (D, X, X', ρ, ρ') = T := ⟨_, rfl⟩
  rw [hT] at hfit ⊢
  unfold step5Start
  wram_exec
  wram_call (arg5Rec_exec x hf h1 (hfit.of_le (by omega)))
    with y₁ ⟨hpst, hfr₁, e0, e1, e2, e3, e4, hm₁, hr₁⟩
  have mv : ∀ {p r k : ℕ} {V : Fin r → Fin k → ℚ}, VecListAt w x.mem p V f →
      VecListAt w y₁.mem p V (f + 5) := fun h =>
    Proj.vecListAt_mono (h.mono_mem fun a ha => hm₁ a ha) (by omega)
  have mr : ∀ {p : ℕ} {q : ℚ}, RatAt w x.mem p q f → RatAt w y₁.mem p q (f + 5) := fun h =>
    (h.mono_mem fun a ha => hm₁ a ha).mono (by omega)
  have hA : Step5ArgAt w y₁.mem f (D, X, X', ρ, ρ') (f + 5) :=
    ⟨by omega, by rw [e0, hD], by rw [e1]; exact mv hpx, by rw [e2]; exact mv hpx',
      by rw [e3]; exact mr hpr, by rw [e4]; exact mr hpr'⟩
  have k₁ : ∀ j : Fin (zone K + 56), j ≠ tb → j ≠ pst → j ≠ frontier → y₁.regs j = x.regs j :=
    hr₁
  wram_exec
  wram_call (t5s_exec K hw y₁ (a := (D, X, X', ρ, ρ'))
    ((k₁ beta (by simp) (by simp) (by simp)).trans hbeta)
    ((k₁ half (by simp) (by simp) (by simp)).trans hhalf) hfr₁
    (by rw [k₁ env (by simp) (by simp) (by simp)]
        exact R.EnvAt.mono (R.EnvAt.mono_mem henv fun a ha => hm₁ a ha) (by omega))
    (by rw [hpst]; exact K.S.arg5 hb hA) (hfit.of_le (by omega)))
    with y₂ ⟨hY₂, hF0₂, hF1₂, hm₂, hr₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hY₂ hF0₂ hF1₂
  have k₂ : ∀ j : Fin (zone K + 56), zone K ≤ (j : ℕ) → j ≠ pyd → j ≠ frontier → j ≠ tb →
      j ≠ pst → y₂.regs j = x.regs j := fun j hj e₁ e₂ e₃ e₄ =>
    (hr₂ j hj e₁ e₂).trans (k₁ j e₃ e₄ e₂)
  wram_call (lift_exec (S := K.S.T5.StateAt) (S' := shellStateRep K)
    (g := fun s => Sum.inr (Sum.inr s)) (k := 2) (fun hq h0' hs => ⟨hq, h0', hs⟩) y₂ cTwo
    (by simp) (by simp) (by simp)
    ((k₂ cTwo (by simp) (by simp) (by simp) (by simp) (by simp)).trans h2) hF₂
    ((k₂ cZero (by simp) (by simp) (by simp) (by simp) (by simp)).trans h0)
    ((k₂ cOne (by simp) (by simp) (by simp) (by simp) (by simp)).trans h1)
    ((k₂ cTwo (by simp) (by simp) (by simp) (by simp) (by simp)).trans h2) hY₂
    (hfit.of_le (by omega)))
    with y₃ ⟨hY₃, hF0₃, hF1₃, hm₃, hr₃⟩
  refine ⟨by omega, hY₃, by omega, by omega,
    fun a ha => by rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha], ?_, ?_, ?_⟩
  · rw [hr₃ env (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact k₂ env (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [hr₃ beta (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact k₂ beta (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [hr₃ half (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact k₂ half (by simp) (by simp) (by simp) (by simp) (by simp)

/-- **The base cases of Step 1**: `BaseCaseW` (`base1`), then the record `[1, →a]`. -/
def baseStart (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) := ram[
  ⟪base1 K⟫; ⟪doneRec⟫ ]

/-- **The base cases on the word RAM**: `baseStart` writes `done (baseCaseF GO (hermiteOf O) G
G' X X')`. -/
theorem baseStart_exec (hR : Compat R G G') (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (zone K + 56)) {f : ℕ} {X : List (Vec n)} {X' : List (Vec n')}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (h1 : x.regs cOne = 1)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hpg' : MatAt w x.mem (x.regs pg2) G' f)
    (hpx : VecListAt w x.mem (x.regs px1) X.get f) (hpx' : VecListAt w x.mem (x.regs px2) X'.get f)
    (hfit : Fits w (f + baseCost K.CG K.CH G G' X X' + 10)) :
    ∃ y, ExecWithin w (baseStart K) x y (baseCost K.CG K.CH G G' X X' + 10) ∧
      YieldAt R (shellStateRep K) w y.mem (y.regs res)
        (.done (baseCaseF GO (LatticeCoW.hermiteOf O) G G' X X')) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + baseCost K.CG K.CH G G' X X' + 10 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  unfold baseStart
  wram_exec
  wram_call (base1_exec K hw x hbeta hhalf hf hpg hpg' hpx hpx' (hfit.of_le (by omega)))
    with y₁ ⟨hA, hF0, hF1, hm1, hfr1⟩
  obtain ⟨F, hFr⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hA hF0 hF1
  wram_call (doneRec_exec y₁ hFr (by rw [hfr1 cOne (by simp) (by simp) (by simp)]; exact h1)
    (hfit.of_le (by omega))) with y₂ ⟨hres, hfr, c0, c1, hm2, hregs⟩
  refine ⟨by omega, ?_, by omega, by omega, fun a ha => by rw [hm2 a (by omega), hm1 a ha], ?_,
    ?_, ?_⟩
  · rw [hres, hfr]
    exact yieldAt_doneRec _ c0 c1
      (hR.ans_mk ((hA.mono_mem fun a ha => hm2 a ha).mono (by omega)))
  · rw [hregs env (by simp) (by simp) (by simp), hfr1 env (by simp) (by simp) (by simp)]
  · rw [hregs beta (by simp) (by simp) (by simp), hfr1 beta (by simp) (by simp) (by simp)]
  · rw [hregs half (by simp) (by simp) (by simp), hfr1 half (by simp) (by simp) (by simp)]

/-- The instruction bound (and allocation) of the part `pre` of the start code: the integral
bases of both spans, Steps 1–2, the loads, and `4 D` (so that the width hypothesis gives
`Fits w (4 D + 8)`, needed by `GateW`). -/
def preCost (K : ShellCodes R PF O GO SO G G' c4 c5) (a : Machine.ShellArgs n n') : ℕ :=
  spanCost K.CH a.2.1 + spanCost K.CH a.2.2.2.1 +
    branchCost K.CS O G G' a.2.1 a.2.2.2.1 a.2.2.1 a.2.2.2.2 a.1 + 4 * a.1 + 60

/-- The instruction bound (and allocation) of the part `dispatch` of the start code, by branch. -/
def dispatchCost (K : ShellCodes R PF O GO SO G G' c4 c5) (w : ℕ) (a : Machine.ShellArgs n n') :
    ℕ :=
  match branchF SO (LatticeCoW.hermiteOf O) a.1 G G' a.2.1 a.2.2.2.1 a.2.2.1 a.2.2.2.2 with
  | .reject => 30
  | .trivial => baseCost K.CG K.CH G G' a.2.1 a.2.2.2.1 + 30
  | .gramGraph => baseCost K.CG K.CH G G' a.2.1 a.2.2.2.1 + 30
  | .cut3 W W' => step3Cost K.CH G G' a.2.1 a.2.2.2.1 W W' + 30
  | .cut4 W W' => K.S.T4.startTime w (a.1, a.2.1, a.2.2.2.1, W, W') + 90
  | .stars => K.S.T5.startTime w (a.1, a.2.1, a.2.2.2.1, a.2.2.1, a.2.2.2.2) + 90

/-- **The instruction bound (and allocation) of the start code** on the arguments
`(D, X, ρ, X', ρ')`: `preCost` (the integral bases of the spans and Steps 1–2) plus the cost of
the selected branch (`dispatchCost`). -/
def startTime (K : ShellCodes R PF O GO SO G G' c4 c5) (w : ℕ) (a : Machine.ShellArgs n n') : ℕ :=
  preCost K a + dispatchCost K w a

/-- **The first part of the start code**: the constants, the arguments and the Gram matrices, the
integral bases of both spans (`span1`), Steps 1–2 (`branch1`) and the tag of the branch. -/
def pre (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2; cThree ← #3; cFour ← #4; cFive ← #5;
  ta ← pa + cOne; dd ← *ta; ta ← pa + cTwo; px1 ← *ta; ta ← pa + cThree; pr1 ← *ta;
  ta ← pa + cFour; px2 ← *ta; ta ← pa + cFive; pr2 ← *ta;
  pg1 ← *env; ta ← env + cOne; pg2 ← *ta;
  ⟪spanAt K px1 ps1⟫; ⟪spanAt K px2 ps2⟫; ⟪branch1 K⟫; l1 ← *pbr ]

/-- **The first part of the start code on the word RAM.** -/
theorem pre_exec (hR : Compat R G G') (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (zone K + 56)) {f D : ℕ} {X : List (Vec n)} {ρ : ℚ}
    {X' : List (Vec n')} {ρ' : ℚ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (harg : LatticeCoW.ShellArgAt w x.mem (x.regs pa) (D, X, ρ, X', ρ') f)
    (hfit : Fits w (f + preCost K (D, X, ρ, X', ρ'))) :
    ∃ y, ExecWithin w (pre K) x y (preCost K (D, X, ρ, X', ρ')) ∧
      y.regs cZero = 0 ∧ y.regs cOne = 1 ∧ y.regs cTwo = 2 ∧ y.regs cThree = 3 ∧
      y.regs cFour = 4 ∧ y.regs cFive = 5 ∧ y.regs dd = D ∧
      y.regs l1 = ShellBranchW.tagOf (branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ') ∧
      MatAt w y.mem (y.regs pg1) G (y.regs frontier) ∧
      MatAt w y.mem (y.regs pg2) G' (y.regs frontier) ∧
      VecListAt w y.mem (y.regs px1) X.get (y.regs frontier) ∧
      VecListAt w y.mem (y.regs px2) X'.get (y.regs frontier) ∧
      RatAt w y.mem (y.regs pr1) ρ (y.regs frontier) ∧
      RatAt w y.mem (y.regs pr2) ρ' (y.regs frontier) ∧
      VecListAt w y.mem (y.regs ps1) (spanBasis (LatticeCoW.hermiteOf O) X).get (y.regs frontier) ∧
      VecListAt w y.mem (y.regs ps2) (spanBasis (LatticeCoW.hermiteOf O) X').get
        (y.regs frontier) ∧
      ShellBranchW.BranchAt w y.mem (y.regs pbr)
        (branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ') (y.regs frontier) ∧
      R.EnvAt.At w y.mem (y.regs env) () (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + preCost K (D, X, ρ, X', ρ') ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  have hT : preCost K (D, X, ρ, X', ρ') = spanCost K.CH X + spanCost K.CH X' +
      branchCost K.CS O G G' X X' ρ ρ' D + 4 * D + 60 := rfl
  have hfits : ∀ v, v ≤ f + preCost K (D, X, ρ, X', ρ') → Fits w v := fun v hv => hfit.of_le hv
  obtain ⟨P, hP⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hP] at harg
  rw [hE] at henv
  obtain ⟨hP5, hD, hX, hρ, hX', hρ'⟩ := harg
  obtain ⟨hE1, hG, hG', -, -⟩ := hR.env henv
  dsimp only at hD hX hρ hX' hρ'
  have f1 : Fits w 1 := hfits _ (by rw [hT]; omega)
  have f2 : Fits w 2 := hfits _ (by rw [hT]; omega)
  have f3 : Fits w 3 := hfits _ (by rw [hT]; omega)
  have f4 : Fits w 4 := hfits _ (by rw [hT]; omega)
  have f5 : Fits w 5 := hfits _ (by rw [hT]; omega)
  have fP1 : Fits w (P + 1) := hfits _ (by omega)
  have fP2 : Fits w (P + 2) := hfits _ (by omega)
  have fP3 : Fits w (P + 3) := hfits _ (by omega)
  have fP4 : Fits w (P + 4) := hfits _ (by omega)
  have fP5 : Fits w (P + 5) := hfits _ (by omega)
  have fE1 : Fits w (E + 1) := hfits _ (by omega)
  have keep : ∀ j : Fin (zone K + 56), j ∈ [cZero, cOne, cTwo, cThree, cFour, cFive, dd, pg1, pg2,
      px1, px2, pr1, pr2, env, beta, half] → zone K ≤ (j : ℕ) ∧ j ≠ sb ∧ j ≠ so ∧ j ≠ ps1 ∧
      j ≠ ps2 ∧ j ≠ pbr ∧ j ≠ frontier := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp
  unfold pre
  wram_exec [hP, hE]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉, v₁₀, v₁₁⟩ :
      x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧ x₁.regs cThree = 3 ∧
      x₁.regs cFour = 4 ∧ x₁.regs cFive = 5 ∧ x₁.regs dd = D ∧ x₁.regs px1 = x.mem (P + 2) ∧
      x₁.regs pr1 = x.mem (P + 3) ∧ x₁.regs px2 = x.mem (P + 4) ∧ x₁.regs pr2 = x.mem (P + 5) ∧
      x₁.regs pg1 = x.mem E ∧ x₁.regs pg2 = x.mem (E + 1) ∧ x₁.regs env = E ∧
      x₁.regs beta = radix w ∧ x₁.regs half = w / 2 ∧ x₁.regs frontier = f := by
    subst hx₁
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hD], by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp [hE], by wram_simp [hbeta], by wram_simp [hhalf],
      by wram_simp [hf]⟩
  -- 1. the integral basis of the span of `X`
  wram_call (spanAt_exec K hw x₁ px1 ps1 (by simp) v₉ v₁₀ v₁₁ (by rw [v₂, em₁]; exact hX)
    (hfits _ (by rw [hT]; omega))) with y₁ ⟨hS₁, hF0₁, hF1₁, hm₁, hfr₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hS₁ hF0₁ hF1₁
  have k₁ : ∀ j, j ∈ [cZero, cOne, cTwo, cThree, cFour, cFive, dd, pg1, pg2, px1, px2, pr1, pr2,
      env, beta, half] → y₁.regs j = x₁.regs j := fun j hj => by
    obtain ⟨h₀, h₁, h₂, h₃, -, -, h₆⟩ := keep j hj
    exact hfr₁ j h₀ h₁ h₂ h₃ h₆
  have hm1 : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  -- 2. the integral basis of the span of `X'`
  wram_exec
  wram_call (spanAt_exec K hw y₁ px2 ps2 (by simp) (by rw [k₁ beta (by simp)]; exact v₉)
    (by rw [k₁ half (by simp)]; exact v₁₀) hF₁
    (by rw [k₁ px2 (by simp), v₄]; exact Proj.vecListAt_mono (hX'.mono_mem hm1) hF0₁)
    (hfits _ (by rw [hT]; omega))) with y₂ ⟨hS₂, hF0₂, hF1₂, hm₂, hfr₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hS₂ hF0₂ hF1₂
  have k₂ : ∀ j, j ∈ [cZero, cOne, cTwo, cThree, cFour, cFive, dd, pg1, pg2, px1, px2, pr1, pr2,
      env, beta, half] → y₂.regs j = x₁.regs j := fun j hj => by
    obtain ⟨h₀, h₁, h₂, -, h₄, -, h₆⟩ := keep j hj
    rw [hfr₂ j h₀ h₁ h₂ h₄ h₆, k₁ j hj]
  have k₂ps1 : y₂.regs ps1 = y₁.regs ps1 :=
    hfr₂ ps1 (by simp) (by simp) (by simp) (by simp) (by simp)
  have hm2 : ∀ a < F₁, y₂.mem a = y₁.mem a := hm₂
  have m₂x : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm2 a (by omega), hm1 a ha]
  -- 3. Steps 1–2
  wram_exec
  wram_call (branch1_exec K hw y₂ (D := D) (X := X) (X' := X') (ρ := ρ) (ρ' := ρ')
    (by rw [k₂ beta (by simp)]; exact v₉) (by rw [k₂ half (by simp)]; exact v₁₀) hF₂
    (by rw [k₂ dd (by simp)]; exact v₁)
    (by rw [k₂ pg1 (by simp), v₆]; exact RatVec.matAt_mono (hG.mono_mem m₂x) (by omega))
    (by rw [k₂ pg2 (by simp), v₇]; exact RatVec.matAt_mono (hG'.mono_mem m₂x) (by omega))
    (by rw [k₂ px1 (by simp), v₂]; exact Proj.vecListAt_mono (hX.mono_mem m₂x) (by omega))
    (by rw [k₂ px2 (by simp), v₄]; exact Proj.vecListAt_mono (hX'.mono_mem m₂x) (by omega))
    (by rw [k₂ pr1 (by simp), v₃]; exact (hρ.mono_mem m₂x).mono (by omega))
    (by rw [k₂ pr2 (by simp), v₅]; exact (hρ'.mono_mem m₂x).mono (by omega))
    (by rw [k₂ps1]; exact Proj.vecListAt_mono (hS₁.mono_mem hm2) hF0₂) hS₂
    (hfits _ (by rw [hT]; omega)) (hfits _ (by rw [hT]; omega)))
    with y₃ ⟨hB₃, hF0₃, hF1₃, hm₃, hfr₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at hB₃ hF0₃ hF1₃
  have k₃ : ∀ j, j ∈ [cZero, cOne, cTwo, cThree, cFour, cFive, dd, pg1, pg2, px1, px2, pr1, pr2,
      env, beta, half] → y₃.regs j = x₁.regs j := fun j hj => by
    obtain ⟨h₀, -, -, -, -, h₅, h₆⟩ := keep j hj
    rw [hfr₃ j h₀ h₅ h₆, k₂ j hj]
  have k₃ps1 : y₃.regs ps1 = y₁.regs ps1 := by
    rw [hfr₃ ps1 (by simp) (by simp) (by simp), k₂ps1]
  have k₃ps2 : y₃.regs ps2 = y₂.regs ps2 := hfr₃ ps2 (by simp) (by simp) (by simp)
  have hm3 : ∀ a < F₂, y₃.mem a = y₂.mem a := hm₃
  have m₃x : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by rw [hm3 a (by omega), m₂x a ha]
  have m₃₁ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [hm3 a (by omega), hm2 a ha]
  obtain ⟨PB, hPB⟩ : ∃ p, y₃.regs pbr = p := ⟨_, rfl⟩
  rw [hPB] at hB₃
  have htag :
      y₃.mem PB = ShellBranchW.tagOf (branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ') :=
    hB₃.2.1
  -- 4. the tag of the branch
  wram_exec [hPB, htag]
  refine ⟨by wram_simp [k₃ cZero (by simp), c₀], by wram_simp [k₃ cOne (by simp), c₁],
    by wram_simp [k₃ cTwo (by simp), c₂], by wram_simp [k₃ cThree (by simp), c₃],
    by wram_simp [k₃ cFour (by simp), c₄], by wram_simp [k₃ cFive (by simp), c₅],
    by wram_simp [k₃ dd (by simp), v₁], by wram_simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by wram_simp [hF₃]; omega, by wram_simp [hF₃]; rw [hT]; omega,
    fun a ha => by wram_simp; exact m₃x a ha, by wram_simp [k₃ env (by simp), v₈, hE],
    by wram_simp [k₃ beta (by simp), v₉, hbeta], by wram_simp [k₃ half (by simp), v₁₀, hhalf]⟩
  · wram_simp [hF₃, k₃ pg1 (by simp), v₆]
    exact RatVec.matAt_mono (hG.mono_mem m₃x) (by omega)
  · wram_simp [hF₃, k₃ pg2 (by simp), v₇]
    exact RatVec.matAt_mono (hG'.mono_mem m₃x) (by omega)
  · wram_simp [hF₃, k₃ px1 (by simp), v₂]
    exact Proj.vecListAt_mono (hX.mono_mem m₃x) (by omega)
  · wram_simp [hF₃, k₃ px2 (by simp), v₄]
    exact Proj.vecListAt_mono (hX'.mono_mem m₃x) (by omega)
  · wram_simp [hF₃, k₃ pr1 (by simp), v₃]
    exact (hρ.mono_mem m₃x).mono (by omega)
  · wram_simp [hF₃, k₃ pr2 (by simp), v₅]
    exact (hρ'.mono_mem m₃x).mono (by omega)
  · wram_simp [hF₃, k₃ps1]
    exact Proj.vecListAt_mono (hS₁.mono_mem m₃₁) (by omega)
  · wram_simp [hF₃, k₃ps2]
    exact Proj.vecListAt_mono (hS₂.mono_mem hm3) hF0₃
  · wram_simp [hF₃, hPB]
    exact hB₃
  · wram_simp [hF₃, k₃ env (by simp), v₈]
    exact R.EnvAt.mono (R.EnvAt.mono_mem henv m₃x) (by omega)

/-- **The second part of the start code**: the branch on the tag in `l1` (`0` reject, `3` Step 3,
`4` Step 4, `5` Step 5, otherwise the base cases). -/
def dispatch (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) := ram[
  if l1 = cZero then [ ⟪reject⟫ ] else [
    if l1 = cThree then [ ta ← pbr + cOne; pw1 ← *ta; ta ← pbr + cTwo; pw2 ← *ta;
      ⟪step3Start K⟫ ] else [
      if l1 = cFour then [ ta ← pbr + cOne; pw1 ← *ta; ta ← pbr + cTwo; pw2 ← *ta;
        ⟪step4Start K⟫ ] else [
        if l1 = cFive then [ ⟪step5Start K⟫ ] else [ ⟪baseStart K⟫ ] ] ] ] ]

/-- **The second part of the start code on the word RAM**: from the data left by `pre`, it writes
the outcome `shellCoStart … D X ρ X' ρ'`. -/
theorem dispatch_exec (hR : Compat R G G') (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (zone K + 56)) {f D : ℕ} {X : List (Vec n)} {ρ : ℚ}
    {X' : List (Vec n')} {ρ' : ℚ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (h3 : x.regs cThree = 3) (h4 : x.regs cFour = 4) (h5 : x.regs cFive = 5) (hD : x.regs dd = D)
    (hl : x.regs l1 = ShellBranchW.tagOf (branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ'))
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hpg' : MatAt w x.mem (x.regs pg2) G' f)
    (hpx : VecListAt w x.mem (x.regs px1) X.get f) (hpx' : VecListAt w x.mem (x.regs px2) X'.get f)
    (hpr : RatAt w x.mem (x.regs pr1) ρ f) (hpr' : RatAt w x.mem (x.regs pr2) ρ' f)
    (hps : VecListAt w x.mem (x.regs ps1) (spanBasis (LatticeCoW.hermiteOf O) X).get f)
    (hps' : VecListAt w x.mem (x.regs ps2) (spanBasis (LatticeCoW.hermiteOf O) X').get f)
    (hbr : ShellBranchW.BranchAt w x.mem (x.regs pbr)
      (branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ') f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hfit : Fits w (f + dispatchCost K w (D, X, ρ, X', ρ'))) :
    ∃ y, ExecWithin w (dispatch K) x y (dispatchCost K w (D, X, ρ, X', ρ')) ∧
      YieldAt R (shellStateRep K) w y.mem (y.regs res)
        (shellCoStart (LatticeCoW.hermiteOf O) GO SO G G' c4 c5 D X ρ X' ρ') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + dispatchCost K w (D, X, ρ, X', ρ') ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  have hfits : ∀ v, v ≤ f + dispatchCost K w (D, X, ρ, X', ρ') → Fits w v :=
    fun v hv => hfit.of_le hv
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pbr = p := ⟨_, rfl⟩
  rw [hPB] at hbr
  obtain ⟨hpb2, -, hcuts⟩ := hbr
  cases hb : branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' with
  | reject =>
    have hC : dispatchCost K w (D, X, ρ, X', ρ') = 30 := by unfold dispatchCost; rw [hb]
    have hS : shellCoStart (LatticeCoW.hermiteOf O) GO SO G G' c4 c5 D X ρ X' ρ' = .done none := by
      unfold shellCoStart; rw [hb]
    rw [hb] at hl
    have hl' : x.regs l1 = 0 := hl
    rw [hC] at hfits ⊢
    rw [hS]
    unfold dispatch
    wram_exec [hl', h0]
    wram_call (reject_exec x hf h0 h1 h2 (hfits _ (by omega)))
      with y ⟨hres, hfr, c0, c1, c2, hm, hregs⟩
    refine ⟨by omega, ?_, by omega, by omega, hm, ?_, ?_, ?_⟩
    · rw [hres, hfr]; exact yieldAt_reject hR _ c0 c1 c2
    · exact hregs env (by simp) (by simp) (by simp) (by simp)
    · exact hregs beta (by simp) (by simp) (by simp) (by simp)
    · exact hregs half (by simp) (by simp) (by simp) (by simp)
  | trivial =>
    have hC : dispatchCost K w (D, X, ρ, X', ρ') = baseCost K.CG K.CH G G' X X' + 30 := by
      unfold dispatchCost; rw [hb]
    have hS : shellCoStart (LatticeCoW.hermiteOf O) GO SO G G' c4 c5 D X ρ X' ρ' =
        .done (baseCaseF GO (LatticeCoW.hermiteOf O) G G' X X') := by
      unfold shellCoStart; rw [hb]
    rw [hb] at hl
    have hl' : x.regs l1 = 1 := hl
    rw [hC] at hfits ⊢
    rw [hS]
    unfold dispatch
    wram_exec [hl', h0, h3, h4, h5]
    wram_call (baseStart_exec hR K hw x hbeta hhalf hf h1 hpg hpg' hpx hpx' (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, he, hbe, hh⟩
    exact ⟨by omega, hY, hF0, by omega, hm, he, hbe, hh⟩
  | gramGraph =>
    have hC : dispatchCost K w (D, X, ρ, X', ρ') = baseCost K.CG K.CH G G' X X' + 30 := by
      unfold dispatchCost; rw [hb]
    have hS : shellCoStart (LatticeCoW.hermiteOf O) GO SO G G' c4 c5 D X ρ X' ρ' =
        .done (baseCaseF GO (LatticeCoW.hermiteOf O) G G' X X') := by
      unfold shellCoStart; rw [hb]
    rw [hb] at hl
    have hl' : x.regs l1 = 2 := hl
    rw [hC] at hfits ⊢
    rw [hS]
    unfold dispatch
    wram_exec [hl', h0, h3, h4, h5]
    wram_call (baseStart_exec hR K hw x hbeta hhalf hf h1 hpg hpg' hpx hpx' (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, he, hbe, hh⟩
    exact ⟨by omega, hY, hF0, by omega, hm, he, hbe, hh⟩
  | cut3 W W' =>
    have hC : dispatchCost K w (D, X, ρ, X', ρ') = step3Cost K.CH G G' X X' W W' + 30 := by
      unfold dispatchCost; rw [hb]
    have hS : shellCoStart (LatticeCoW.hermiteOf O) GO SO G G' c4 c5 D X ρ X' ρ' =
        Machine.mapYield Sum.inl (step3CoStart (LatticeCoW.hermiteOf O) G G' X X' W W') := by
      unfold shellCoStart; rw [hb]
    rw [hb] at hl hcuts
    obtain ⟨hW, hW'⟩ := hcuts
    have hl' : x.regs l1 = 3 := hl
    rw [hC] at hfits ⊢
    rw [hS]
    have fB1 : Fits w (PB + 1) := hfits _ (by omega)
    have fB2 : Fits w (PB + 2) := hfits _ (by omega)
    unfold dispatch
    wram_exec [hl', h0, h1, h2, h3, hPB]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : ∀ j : Fin (zone K + 56), j ≠ ta → j ≠ pw1 → j ≠ pw2 → x₁.regs j = x.regs j := by
      intro j a₁ a₂ a₃; subst hx₁; wram_simp
    have ew₁ : x₁.regs pw1 = x.mem (PB + 1) := by subst hx₁; wram_simp
    have ew₂ : x₁.regs pw2 = x.mem (PB + 2) := by subst hx₁; wram_simp
    wram_call (step3Start_exec hR K hw x₁ (X := X) (X' := X') (W := W) (W' := W')
      ((e₁ beta (by simp) (by simp) (by simp)).trans hbeta)
      ((e₁ half (by simp) (by simp) (by simp)).trans hhalf)
      ((e₁ frontier (by simp) (by simp) (by simp)).trans hf)
      ((e₁ cZero (by simp) (by simp) (by simp)).trans h0)
      ((e₁ cOne (by simp) (by simp) (by simp)).trans h1)
      (by rw [e₁ pg1 (by simp) (by simp) (by simp), em₁]; exact hpg)
      (by rw [e₁ pg2 (by simp) (by simp) (by simp), em₁]; exact hpg')
      (by rw [e₁ px1 (by simp) (by simp) (by simp), em₁]; exact hpx)
      (by rw [e₁ px2 (by simp) (by simp) (by simp), em₁]; exact hpx')
      (by rw [e₁ ps1 (by simp) (by simp) (by simp), em₁]; exact hps)
      (by rw [e₁ ps2 (by simp) (by simp) (by simp), em₁]; exact hps')
      (by rw [ew₁, em₁]; exact hW) (by rw [ew₂, em₁]; exact hW') (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, he, hbe, hh⟩
    refine ⟨by omega, hY, hF0, by omega, fun a ha => by rw [hm a ha, em₁], ?_, ?_, ?_⟩
    · rw [he, e₁ env (by simp) (by simp) (by simp)]
    · rw [hbe, e₁ beta (by simp) (by simp) (by simp)]
    · rw [hh, e₁ half (by simp) (by simp) (by simp)]
  | cut4 W W' =>
    have hC : dispatchCost K w (D, X, ρ, X', ρ') =
        K.S.T4.startTime w (D, X, X', W, W') + 90 := by
      unfold dispatchCost; rw [hb]
    have hS : shellCoStart (LatticeCoW.hermiteOf O) GO SO G G' c4 c5 D X ρ X' ρ' =
        Machine.mapYield (fun s => Sum.inr (Sum.inl s)) (c4.start (D, X, X', W, W')) := by
      unfold shellCoStart; rw [hb]
    have hl₀ := hl
    rw [hb] at hl₀ hcuts
    obtain ⟨hW, hW'⟩ := hcuts
    have hl' : x.regs l1 = 4 := hl₀
    rw [hC] at hfits ⊢
    rw [hS]
    have fB1 : Fits w (PB + 1) := hfits _ (by omega)
    have fB2 : Fits w (PB + 2) := hfits _ (by omega)
    unfold dispatch
    wram_exec [hl', h0, h1, h2, h3, h4, hPB]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : ∀ j : Fin (zone K + 56), j ≠ ta → j ≠ pw1 → j ≠ pw2 → x₁.regs j = x.regs j := by
      intro j a₁ a₂ a₃; subst hx₁; wram_simp
    have ew₁ : x₁.regs pw1 = x.mem (PB + 1) := by subst hx₁; wram_simp
    have ew₂ : x₁.regs pw2 = x.mem (PB + 2) := by subst hx₁; wram_simp
    wram_call (step4Start_exec K hw x₁ hb
      ((e₁ beta (by simp) (by simp) (by simp)).trans hbeta)
      ((e₁ half (by simp) (by simp) (by simp)).trans hhalf)
      ((e₁ frontier (by simp) (by simp) (by simp)).trans hf)
      ((e₁ cZero (by simp) (by simp) (by simp)).trans h0)
      ((e₁ cOne (by simp) (by simp) (by simp)).trans h1)
      ((e₁ cTwo (by simp) (by simp) (by simp)).trans h2)
      ((e₁ dd (by simp) (by simp) (by simp)).trans hD)
      (by rw [e₁ env (by simp) (by simp) (by simp), em₁]; exact henv)
      (by rw [e₁ px1 (by simp) (by simp) (by simp), em₁]; exact hpx)
      (by rw [e₁ px2 (by simp) (by simp) (by simp), em₁]; exact hpx')
      (by rw [ew₁, em₁]; exact hW) (by rw [ew₂, em₁]; exact hW') (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, he, hbe, hh⟩
    refine ⟨by omega, hY, hF0, by omega, fun a ha => by rw [hm a ha, em₁], ?_, ?_, ?_⟩
    · rw [he, e₁ env (by simp) (by simp) (by simp)]
    · rw [hbe, e₁ beta (by simp) (by simp) (by simp)]
    · rw [hh, e₁ half (by simp) (by simp) (by simp)]
  | stars =>
    have hC : dispatchCost K w (D, X, ρ, X', ρ') =
        K.S.T5.startTime w (D, X, X', ρ, ρ') + 90 := by
      unfold dispatchCost; rw [hb]
    have hS : shellCoStart (LatticeCoW.hermiteOf O) GO SO G G' c4 c5 D X ρ X' ρ' =
        Machine.mapYield (fun s => Sum.inr (Sum.inr s)) (c5.start (D, X, X', ρ, ρ')) := by
      unfold shellCoStart; rw [hb]
    have hl₀ := hl
    rw [hb] at hl₀
    have hl' : x.regs l1 = 5 := hl₀
    rw [hC] at hfits ⊢
    rw [hS]
    unfold dispatch
    wram_exec [hl', h0, h3, h4, h5]
    wram_call (step5Start_exec K hw x hb hbeta hhalf hf h0 h1 h2 hD henv hpx hpx' hpr hpr'
      (hfits _ (by omega))) with y ⟨hY, hF0, hF1, hm, he, hbe, hh⟩
    exact ⟨by omega, hY, hF0, by omega, hm, he, hbe, hh⟩

/-- **The start code of the shell step**: `pre`, then `dispatch`. -/
def start (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) :=
  .seq (pre K) (dispatch K)

/-- **The start code on the word RAM**, in the form of `TransitionCode.exec_start`: from the
arguments at `pa` (`LatticeCoW.ShellArgAt`) and the environment at `env`, it writes the outcome
`(shellCo PF (hermiteOf O) GO SO G G' c4 c5).start a` and puts its address in `res`, within
`startTime K w a` instructions and cells, preserving `env`, `beta` and `half`. -/
theorem start_exec (hR : Compat R G G') (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ}
    (x : Data (zone K + 56)) {f : ℕ} {a : Machine.ShellArgs n n'} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (harg : LatticeCoW.ShellArgAt w x.mem (x.regs pa) a f) (hfit : Fits w (f + startTime K w a)) :
    CitedRun w (start K) x frontier [env, beta, half] f (startTime K w a)
      fun y => YieldAt R (shellStateRep K) w y.mem (y.regs res)
        ((shellCo PF (LatticeCoW.hermiteOf O) GO SO G G' c4 c5).start a) (y.regs frontier) := by
  obtain ⟨D, X, ρ, X', ρ'⟩ := a
  have hT : startTime K w (D, X, ρ, X', ρ') =
      preCost K (D, X, ρ, X', ρ') + dispatchCost K w (D, X, ρ, X', ρ') := rfl
  obtain ⟨y₁, hy₁, c₀, c₁, c₂, c₃, c₄, c₅, hD, hl, hpg, hpg', hpx, hpx', hpr, hpr', hps, hps',
    hbr, henv₁, hF0₁, hF1₁, hm₁, he₁, hb₁, hh₁⟩ :=
    pre_exec hR K hw x hbeta hhalf hf henv harg (hfit.of_le (by rw [hT]; omega))
  obtain ⟨y₂, hy₂, hY, hF0₂, hF1₂, hm₂, he₂, hb₂, hh₂⟩ :=
    dispatch_exec hR K hw y₁ (by rw [hb₁]; exact hbeta) (by rw [hh₁]; exact hhalf) rfl c₀ c₁ c₂
      c₃ c₄ c₅ hD hl hpg hpg' hpx hpx' hpr hpr' hps hps' hbr henv₁
      (hfit.of_le (by rw [hT] at *; omega))
  refine ⟨y₂, (hy₁.seq hy₂).mono (by rw [hT]), hY, by omega, by rw [hT]; omega,
    fun a ha => by rw [hm₂ a (by omega), hm₁ a ha], ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · rw [he₂, he₁]
  · rw [hb₂, hb₁]
  · rw [hh₂, hh₁]

/-- The instruction bound (and allocation) of the end of Step 3 after two nonempty answers
`C₁`, `C₂`: the product, the singleton records of both sides, the point filter, and on success the
coset with the filtered data and the rebasing. -/
def finishCost (K : ShellCodes R PF O GO SO G G' c4 c5) (w : ℕ) (C₁ C₂ : CosetF n n')
    (X : List (Vec n)) (X' : List (Vec n')) : ℕ :=
  prodCost C₁ C₂ + singCost X.length + singCost X'.length +
    K.P.time w G G' (C₁.prod C₂) (X.map fun v => ((0 : ℕ), [v]))
      (X'.map fun v => ((0 : ℕ), [v])) +
    (match PF.run G G' (C₁.prod C₂) (X.map fun v => ((0 : ℕ), [v]))
        (X'.map fun v => ((0 : ℕ), [v])) with
      | none => 20
      | some p => rebCost K.CH ((C₁.prod C₂).withRep p.1 p.2) X + 60) + 80

/-- **The end of Step 3** (`step3CoFinish`): the product (`prod1`), the singleton records of `X`
and `X'` (`sing1`), the point filter (`pf1`); on `none` the rejection, otherwise the coset with the
filtered data (`with1`), the rebasing (`reb1`) and the record `[1, →a]`. -/
def finish (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) := ram[
  ⟪prod1 K⟫; ⟪singAt K px1 prX⟫; ⟪singAt K px2 prY⟫; ⟪pf1 K⟫;
  l1 ← *pfo;
  if l1 = cZero then [ ⟪reject⟫ ] else [ ⟪with1 K⟫; ⟪reb1 K⟫; ⟪doneRec⟫ ] ]

/-- **The end of Step 3 on the word RAM**: `finish` writes `done (step3CoFinish PF (hermiteOf O)
G G' C₁ C₂ X X')`. -/
theorem finish_exec (hR : Compat R G G') (K : ShellCodes R PF O GO SO G G' c4 c5) {σ : Type}
    (S : MemRep σ) {w : ℕ} (hw : 2 ≤ w) (x : Data (zone K + 56)) {f : ℕ} {C₁ C₂ : CosetF n n'}
    {X : List (Vec n)} {X' : List (Vec n')} (hG : G.PosDef) (hG' : G'.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hpg' : MatAt w x.mem (x.regs pg2) G' f)
    (hC₁ : CosetAt w x.mem (x.regs pcA) C₁ f) (hC₂ : CosetAt w x.mem (x.regs pcB) C₂ f)
    (hpx : VecListAt w x.mem (x.regs px1) X.get f) (hpx' : VecListAt w x.mem (x.regs px2) X'.get f)
    (hfit : Fits w (f + finishCost K w C₁ C₂ X X')) :
    ∃ y, ExecWithin w (finish K) x y (finishCost K w C₁ C₂ X X') ∧
      YieldAt R S w y.mem (y.regs res)
        (.done (step3CoFinish PF (LatticeCoW.hermiteOf O) G G' C₁ C₂ X X')) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + finishCost K w C₁ C₂ X X' ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  obtain ⟨RX, hRX⟩ : ∃ L, (X.map fun v => ((0 : ℕ), [v])) = L := ⟨_, rfl⟩
  obtain ⟨RY, hRY⟩ : ∃ L, (X'.map fun v => ((0 : ℕ), [v])) = L := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ e, (match PF.run G G' (C₁.prod C₂) RX RY with
      | none => 20
      | some p => rebCost K.CH ((C₁.prod C₂).withRep p.1 p.2) X + 60) = e := ⟨_, rfl⟩
  have hT : finishCost K w C₁ C₂ X X' = prodCost C₁ C₂ + singCost X.length +
      singCost X'.length + K.P.time w G G' (C₁.prod C₂) RX RY + E + 80 := by
    rw [← hE, ← hRX, ← hRY]; rfl
  have hfits : ∀ v, v ≤ f + finishCost K w C₁ C₂ X X' → Fits w v := fun v hv => hfit.of_le hv
  have keep : ∀ j : Fin (zone K + 56), j ∈ [pg1, pg2, px1, px2, pcA, pcB, cZero, cOne, cTwo, env,
      beta, half] → zone K ≤ (j : ℕ) ∧ j ≠ pcP ∧ j ≠ frontier ∧ j ≠ sb ∧ j ≠ so ∧ j ≠ prX ∧
      j ≠ prY ∧ j ≠ pfo := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  unfold finish
  -- 1. the product
  wram_exec
  wram_call (prod1_exec K hw x hf hC₁ hC₂ (hfits _ (by rw [hT]; omega)))
    with y₁ ⟨hP₁, hF0₁, hF1₁, hm₁, hfr₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hF₁] at hP₁ hF0₁ hF1₁
  have k₁ : ∀ j, j ∈ [pg1, pg2, px1, px2, pcA, pcB, cZero, cOne, cTwo, env, beta, half] →
      y₁.regs j = x.regs j := fun j hj => by
    obtain ⟨h₀, h₁, h₂, -, -, -, -, -⟩ := keep j hj
    exact hfr₁ j h₀ h₁ h₂
  have hm1 : ∀ a < f, y₁.mem a = x.mem a := hm₁
  -- 2. the singleton records of `X`
  wram_exec
  wram_call (singAt_exec K hw y₁ px1 prX (by simp) hF₁
    (by rw [k₁ px1 (by simp)]; exact Proj.vecListAt_mono (hpx.mono_mem hm1) hF0₁)
    (hfits _ (by rw [hT]; omega))) with y₂ ⟨hX₂, hF0₂, hF1₂, hm₂, hfr₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hX₂ hF0₂ hF1₂
  rw [hRX] at hX₂
  have k₂ : ∀ j, j ∈ [pg1, pg2, px1, px2, pcA, pcB, cZero, cOne, cTwo, env, beta, half] →
      y₂.regs j = x.regs j := fun j hj => by
    obtain ⟨h₀, -, h₂, h₃, h₄, h₅, -, -⟩ := keep j hj
    rw [hfr₂ j h₀ h₃ h₄ h₅ h₂, k₁ j hj]
  have hm2 : ∀ a < F₁, y₂.mem a = y₁.mem a := hm₂
  have k₂pcP : y₂.regs pcP = y₁.regs pcP :=
    hfr₂ pcP (by simp) (by simp) (by simp) (by simp) (by simp)
  -- 3. the singleton records of `X'`
  wram_exec
  wram_call (singAt_exec K hw y₂ px2 prY (by simp) hF₂
    (by rw [k₂ px2 (by simp)]
        exact Proj.vecListAt_mono ((Proj.vecListAt_mono (hpx'.mono_mem hm1) hF0₁).mono_mem hm2)
          hF0₂)
    (hfits _ (by rw [hT]; omega))) with y₃ ⟨hY₃, hF0₃, hF1₃, hm₃, hfr₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs frontier = F := ⟨_, rfl⟩
  rw [hF₃] at hY₃ hF0₃ hF1₃
  rw [hRY] at hY₃
  have k₃ : ∀ j, j ∈ [pg1, pg2, px1, px2, pcA, pcB, cZero, cOne, cTwo, env, beta, half] →
      y₃.regs j = x.regs j := fun j hj => by
    obtain ⟨h₀, -, h₂, h₃, h₄, -, h₆, -⟩ := keep j hj
    rw [hfr₃ j h₀ h₃ h₄ h₆ h₂, k₂ j hj]
  have hm3 : ∀ a < F₂, y₃.mem a = y₂.mem a := hm₃
  have k₃pcP : y₃.regs pcP = y₁.regs pcP := by
    rw [hfr₃ pcP (by simp) (by simp) (by simp) (by simp) (by simp), k₂pcP]
  have k₃prX : y₃.regs prX = y₂.regs prX :=
    hfr₃ prX (by simp) (by simp) (by simp) (by simp) (by simp)
  have m₃₁ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by
    rw [hm3 a (by omega), hm2 a ha]
  have m₃x : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [m₃₁ a (by omega), hm1 a ha]
  -- 4. the point filter
  have hG₃ : MatAt w y₃.mem (y₃.regs pg1) G F₃ := by
    rw [k₃ pg1 (by simp)]; exact RatVec.matAt_mono (hpg.mono_mem m₃x) (by omega)
  have hG₃' : MatAt w y₃.mem (y₃.regs pg2) G' F₃ := by
    rw [k₃ pg2 (by simp)]; exact RatVec.matAt_mono (hpg'.mono_mem m₃x) (by omega)
  have hP₃ : CosetAt w y₃.mem (y₃.regs pcP) (C₁.prod C₂) F₃ := by
    rw [k₃pcP]; exact (hP₁.mono_mem m₃₁).mono (by omega)
  have hX₃ : RecordListAt w y₃.mem (y₃.regs prX) RX F₃ := by
    rw [k₃prX]; exact (hX₂.mono_mem hm3).mono hF0₃
  wram_exec
  wram_call (pf1_exec K hw y₃ hG hG' (by rw [k₃ beta (by simp)]; exact hbeta)
    (by rw [k₃ half (by simp)]; exact hhalf) hF₃ hG₃ hG₃' hP₃ hX₃ hY₃
    (hfits _ (by rw [hT]; omega))) with y₄ ⟨hO₄, hF0₄, hF1₄, hm₄, hfr₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs frontier = F := ⟨_, rfl⟩
  rw [hF₄] at hO₄ hF0₄ hF1₄
  have k₄ : ∀ j, j ∈ [pg1, pg2, px1, px2, pcA, pcB, cZero, cOne, cTwo, env, beta, half] →
      y₄.regs j = x.regs j := fun j hj => by
    obtain ⟨h₀, -, h₂, -, -, -, -, h₇⟩ := keep j hj
    rw [hfr₄ j h₀ h₇ h₂, k₃ j hj]
  have hm4 : ∀ a < F₃, y₄.mem a = y₃.mem a := hm₄
  have m₄x : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by rw [hm4 a (by omega), m₃x a ha]
  have k₄pcP : y₄.regs pcP = y₁.regs pcP := by
    rw [hfr₄ pcP (by simp) (by simp) (by simp), k₃pcP]
  obtain ⟨PO, hPO⟩ : ∃ p, y₄.regs pfo = p := ⟨_, rfl⟩
  rw [hPO] at hO₄
  -- 5. the branch on the output of the point filter
  cases hrun : PF.run G G' (C₁.prod C₂) RX RY with
  | none =>
    rw [hrun] at hO₄ hE
    obtain ⟨hpo, hpo0⟩ := hO₄
    have hres : step3CoFinish PF (LatticeCoW.hermiteOf O) G G' C₁ C₂ X X' = none := by
      rw [step3CoFinish, hRX, hRY, hrun]; rfl
    rw [hres]
    wram_exec [hPO, hpo0, k₄ cZero (by simp), h0]
    refine WP.name fun x₅ hx₅ => ?_
    have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
    have e₅ : ∀ j : Fin (zone K + 56), j ≠ l1 → x₅.regs j = y₄.regs j := by
      intro j hj; subst hx₅; wram_simp
    wram_call (reject_exec x₅ (F := F₄) ((e₅ frontier (by simp)).trans hF₄)
      (by rw [e₅ cZero (by simp), k₄ cZero (by simp)]; exact h0)
      (by rw [e₅ cOne (by simp), k₄ cOne (by simp)]; exact h1)
      (by rw [e₅ cTwo (by simp), k₄ cTwo (by simp)]; exact h2)
      (hfits _ (by rw [hT]; omega))) with y ⟨hres', hfr, c0, c1, c2, hm, hregs⟩
    refine ⟨by rw [hT]; omega, ?_, by omega, by rw [hT]; omega, fun a ha => ?_, ?_, ?_, ?_⟩
    · rw [hres', hfr]; exact yieldAt_reject hR _ c0 c1 c2
    · rw [hm a (by omega), em₅, m₄x a ha]
    · rw [hregs env (by simp) (by simp) (by simp) (by simp), e₅ env (by simp), k₄ env (by simp)]
    · rw [hregs beta (by simp) (by simp) (by simp) (by simp), e₅ beta (by simp),
        k₄ beta (by simp)]
    · rw [hregs half (by simp) (by simp) (by simp) (by simp), e₅ half (by simp),
        k₄ half (by simp)]
  | some pr =>
    obtain ⟨r, gs⟩ := pr
    rw [hrun] at hO₄ hE
    have hpo1 : y₄.mem PO ≠ 0 := by rw [hO₄.2.1]; omega
    have hres : step3CoFinish PF (LatticeCoW.hermiteOf O) G G' C₁ C₂ X X' =
        ((C₁.prod C₂).withRep r gs).rebaseList (spanBasis (LatticeCoW.hermiteOf O) X) := by
      rw [step3CoFinish, hRX, hRY, hrun]; rfl
    rw [hres]
    wram_exec [hPO, hpo1, k₄ cZero (by simp), h0]
    refine WP.name fun x₅ hx₅ => ?_
    have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
    have e₅ : ∀ j : Fin (zone K + 56), j ≠ l1 → x₅.regs j = y₄.regs j := by
      intro j hj; subst hx₅; wram_simp
    -- 6. the coset with the filtered data
    wram_call (with1_exec K hw x₅ (C := C₁.prod C₂) (r := r) (gs := gs) (f := F₄)
      ((e₅ frontier (by simp)).trans hF₄)
      (by rw [e₅ cOne (by simp), k₄ cOne (by simp)]; exact h1)
      (by rw [e₅ cTwo (by simp), k₄ cTwo (by simp)]; exact h2)
      (by rw [e₅ pcP (by simp), em₅, k₄pcP]; exact (hP₁.mono_mem fun a ha => by
            rw [hm4 a (by omega), m₃₁ a ha]).mono (by omega))
      (by rw [e₅ pfo (by simp), em₅, hPO]; exact hO₄)
      (hfits _ (by rw [hT]; omega))) with y₅ ⟨hW₅, hF0₅, hF1₅, hm₅, hfr₅⟩
    obtain ⟨F₅, hF₅⟩ : ∃ F, y₅.regs frontier = F := ⟨_, rfl⟩
    rw [hF₅] at hW₅ hF0₅ hF1₅
    have k₅ : ∀ j, j ∈ [pg1, pg2, px1, px2, pcA, pcB, cZero, cOne, cTwo, env, beta, half] →
        y₅.regs j = x.regs j := fun j hj => by
      obtain ⟨h₀, -, h₂, -, -, -, -, -⟩ := keep j hj
      rw [hfr₅ j h₀ (by rintro rfl; simp at hj) (by rintro rfl; simp at hj)
        (by rintro rfl; simp at hj) h₂, e₅ j (by rintro rfl; simp at hj), k₄ j hj]
    have m₅x : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by
      rw [hm₅ a (by omega), em₅, m₄x a ha]
    have hrb : E = rebCost K.CH ((C₁.prod C₂).withRep r gs) X + 60 := hE.symm
    -- 7. the rebasing
    wram_exec
    wram_call (reb1_exec K hw y₅ (C := (C₁.prod C₂).withRep r gs) (X := X)
      (by rw [k₅ beta (by simp)]; exact hbeta) (by rw [k₅ half (by simp)]; exact hhalf) hF₅ hW₅
      (by rw [k₅ px1 (by simp)]; exact Proj.vecListAt_mono (hpx.mono_mem m₅x) (by omega))
      (hfits _ (by rw [hT, hrb]; omega))) with y₆ ⟨hA₆, hF0₆, hF1₆, hm₆, hfr₆⟩
    obtain ⟨F₆, hF₆⟩ : ∃ F, y₆.regs frontier = F := ⟨_, rfl⟩
    rw [hF₆] at hA₆ hF0₆ hF1₆
    have k₆ : ∀ j, j ∈ [pg1, pg2, px1, px2, pcA, pcB, cZero, cOne, cTwo, env, beta, half] →
        y₆.regs j = x.regs j := fun j hj => by
      obtain ⟨h₀, -, h₂, -, -, -, -, -⟩ := keep j hj
      rw [hfr₆ j h₀ (by rintro rfl; simp at hj) h₂, k₅ j hj]
    -- 8. the record
    wram_call (doneRec_exec y₆ hF₆ (by rw [k₆ cOne (by simp)]; exact h1)
      (hfits _ (by rw [hT, hrb]; omega))) with y ⟨hres', hfr, c0, c1, hm, hregs⟩
    refine ⟨by rw [hT, hrb]; omega, ?_, by omega, by rw [hT, hrb]; omega, fun a ha => ?_, ?_, ?_,
      ?_⟩
    · rw [hres', hfr]
      exact yieldAt_doneRec _ c0 c1 (hR.ans_mk ((hA₆.mono_mem fun a ha => hm a ha).mono
        (by omega)))
    · rw [hm a (by omega), hm₆ a (by omega), m₅x a ha]
    · rw [hregs env (by simp) (by simp) (by simp), k₆ env (by simp)]
    · rw [hregs beta (by simp) (by simp) (by simp), k₆ beta (by simp)]
    · rw [hregs half (by simp) (by simp) (by simp), k₆ half (by simp)]

/-- **The resumption of Step 3 after a nonempty first answer**: the loads of `C₁` (from the
answer at `pb`) and of `X`, `X'`, `K₂`, `K₂'` (from the state at `pst`), then `req3b`. -/
def resumeFirst {z : ℕ} : Code .standard (z + 56) := ram[
  ta ← pb + cOne; pcA ← *ta; ta ← pst + cOne; px1 ← *ta; ta ← pst + cTwo; px2 ← *ta;
  ta ← pst + cThree; pq1 ← *ta; ta ← pst + cFour; pq2 ← *ta; ⟪req3b⟫ ]

/-- **The resumption of Step 3 after a nonempty first answer on the word RAM.** -/
theorem resumeFirst_exec (hR : Compat R G G') {σ₄ σ₅ : Type} (S4 : MemRep σ₄) (S5 : MemRep σ₅)
    {w z : ℕ} (x : Data (z + 56)) {f : ℕ} {X : List (Vec n)} {X' : List (Vec n')}
    {W : List (Vec n)} {W' : List (Vec n')} {C₁ : CosetF n n'} (hf : x.regs frontier = f)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (h3 : x.regs cThree = 3) (h4 : x.regs cFour = 4)
    (hst : Step3StateAt O G G' w x.mem (x.regs pst) (.first X X' W W') f)
    (hans : OptCosetAt w x.mem (x.regs pb) (some C₁) f) (hfit : Fits w (f + 40)) :
    ∃ y, ExecWithin w resumeFirst x y 70 ∧
      YieldAt R (sumRep (step3Rep O G G') S4 S5) w y.mem (y.regs res)
        (Machine.mapYield Sum.inl
          (step3CoResume PF (LatticeCoW.hermiteOf O) G G' (.first X X' W W') (some C₁)))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + 12 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half := by
  obtain ⟨P, hP⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hP] at hst
  rw [hQ] at hans
  obtain ⟨hp4, -, hX, hX', hK, hK'⟩ := hst
  obtain ⟨hq2, -, hC⟩ := hans
  have fQ1 : Fits w (Q + 1) := hfit.of_le (by omega)
  have fP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have fP2 : Fits w (P + 2) := hfit.of_le (by omega)
  have fP3 : Fits w (P + 3) := hfit.of_le (by omega)
  have fP4 : Fits w (P + 4) := hfit.of_le (by omega)
  unfold resumeFirst
  wram_exec [hP, hQ, h1, h2, h3, h4]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : ∀ j : Fin (z + 56), j ≠ ta → j ≠ pcA → j ≠ px1 → j ≠ px2 → j ≠ pq1 → j ≠ pq2 →
      x₁.regs j = x.regs j := by
    intro j a₁ a₂ a₃ a₄ a₅ a₆; subst hx₁; wram_simp
  have v₁ : x₁.regs pcA = x.mem (Q + 1) := by subst hx₁; wram_simp
  have v₂ : x₁.regs px1 = x.mem (P + 1) := by subst hx₁; wram_simp
  have v₃ : x₁.regs px2 = x.mem (P + 2) := by subst hx₁; wram_simp
  have v₄ : x₁.regs pq1 = x.mem (P + 3) := by subst hx₁; wram_simp
  have v₅ : x₁.regs pq2 = x.mem (P + 4) := by subst hx₁; wram_simp
  wram_call (req3b_exec x₁ (F := f)
    ((e₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hf)
    ((e₁ cZero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans h0)
    ((e₁ cOne (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans h1)
    (hfit.of_le (by omega))) with y ⟨hres, hfr, hcells, hm, hregs⟩
  rw [v₁, v₂, v₃, v₄, v₅] at hcells
  refine ⟨by omega, ?_, by omega, by omega, fun a ha => by rw [hm a ha, em₁], ?_, ?_, ?_⟩
  · rw [hres, hfr]
    exact yieldAt_req3b hR S4 S5 (m₀ := x.mem) hcells (fun a ha => by rw [hm a ha, em₁]) hK hK'
      hC hX hX'
  · rw [hregs env (by simp) (by simp) (by simp) (by simp) (by simp),
      e₁ env (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
  · rw [hregs beta (by simp) (by simp) (by simp) (by simp) (by simp),
      e₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
  · rw [hregs half (by simp) (by simp) (by simp) (by simp) (by simp),
      e₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]

/-- **The resumption of Step 3 after a nonempty second answer**: the loads of `C₁`, `X`, `X'`
(from the state at `pst`) and of `C₂` (from the answer at `pb`), then `finish`. -/
def resumeSecond (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) := ram[
  ta ← pst + cOne; pcA ← *ta; ta ← pst + cTwo; px1 ← *ta; ta ← pst + cThree; px2 ← *ta;
  ta ← pb + cOne; pcB ← *ta; ⟪finish K⟫ ]

/-- **The resumption of Step 3**: `resume3` dispatches on the answer and on the state of Step 3
(at `pst`): on `none` the outcome `done none` with the same answer, otherwise `resumeFirst` or
`resumeSecond`. -/
def resume3 (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) := ram[
  l2 ← *pb;
  if l2 = cZero then [ ans ← pb; ⟪doneRec⟫ ] else [
    l1 ← *pst; if l1 = cZero then [ ⟪resumeFirst⟫ ] else [ ⟪resumeSecond K⟫ ] ] ]

/-- The instruction bound (and allocation) of the resumption of Step 3 (`resume3`). -/
def step3ResumeTime (K : ShellCodes R PF O GO SO G G' c4 c5) (w : ℕ) :
    Step3CoState n n' → Ans n n' → ℕ
  | .first _ _ _ _, none => 20
  | .first _ _ _ _, some _ => 90
  | .second _ _ _, none => 20
  | .second C₁ X X', some C₂ => finishCost K w C₁ C₂ X X' + 50

/-- **The resumption of Step 3 on the word RAM**: `resume3` writes the outcome
`mapYield Sum.inl (step3CoResume PF (hermiteOf O) G G' s a)`. -/
theorem resume3_exec (hR : Compat R G G') (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ}
    (hw : 2 ≤ w) (x : Data (zone K + 56)) {f : ℕ} {s3 : Step3CoState n n'} {a : Ans n n'}
    (hG : G.PosDef) (hG' : G'.PosDef)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (h3 : x.regs cThree = 3) (h4 : x.regs cFour = 4)
    (hpg : MatAt w x.mem (x.regs pg1) G f) (hpg' : MatAt w x.mem (x.regs pg2) G' f)
    (hst : Step3StateAt O G G' w x.mem (x.regs pst) s3 f)
    (hans : R.AnsAt.At w x.mem (x.regs pb) a f) (hfit : Fits w (f + step3ResumeTime K w s3 a)) :
    ∃ y, ExecWithin w (resume3 K) x y (step3ResumeTime K w s3 a) ∧
      YieldAt R (shellStateRep K) w y.mem (y.regs res)
        (Machine.mapYield Sum.inl (step3CoResume PF (LatticeCoW.hermiteOf O) G G' s3 a))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + step3ResumeTime K w s3 a ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  have hopt := hR.ans hans
  obtain ⟨Q, hQ⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  rw [hQ] at hopt hans
  rw [hP] at hst
  cases a with
  | none =>
    obtain ⟨hq2, hq0⟩ := hopt
    have hT : step3ResumeTime K w s3 none = 20 := by cases s3 <;> rfl
    have hY : Machine.mapYield Sum.inl (step3CoResume PF (LatticeCoW.hermiteOf O) G G' s3 none) =
        (.done none : Yield (Step3CoState n n' ⊕ c4.σ ⊕ c5.σ) n n') := by cases s3 <;> rfl
    rw [hT] at hfit ⊢
    rw [hY]
    unfold resume3
    wram_exec [hQ, hq0, h0]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    have e₁ : ∀ j : Fin (zone K + 56), j ≠ l2 → j ≠ ans → x₁.regs j = x.regs j := by
      intro j a₁ a₂; subst hx₁; wram_simp
    have ea : x₁.regs ans = Q := by subst hx₁; wram_simp [hQ]
    wram_call (doneRec_exec x₁ (F := f) ((e₁ frontier (by simp) (by simp)).trans hf)
      ((e₁ cOne (by simp) (by simp)).trans h1) (hfit.of_le (by omega)))
      with y ⟨hres, hfr, c0, c1, hm, hregs⟩
    refine ⟨by omega, ?_, by omega, by omega, fun a ha => by rw [hm a ha, em₁], ?_, ?_, ?_⟩
    · rw [hres, hfr, ea] at *
      exact yieldAt_doneRec _ c0 c1
        (R.AnsAt.mono (R.AnsAt.mono_mem hans fun a ha => by rw [hm a ha, em₁]) (by omega))
    · rw [hregs env (by simp) (by simp) (by simp), e₁ env (by simp) (by simp)]
    · rw [hregs beta (by simp) (by simp) (by simp), e₁ beta (by simp) (by simp)]
    · rw [hregs half (by simp) (by simp) (by simp), e₁ half (by simp) (by simp)]
  | some C =>
    obtain ⟨hq2, hq1, hC⟩ := hopt
    have hq1' : x.mem Q ≠ 0 := by rw [hq1]; omega
    cases s3 with
    | first X X' W W' =>
      have hT : step3ResumeTime K w (.first X X' W W') (some C) = 90 := rfl
      rw [hT] at hfit ⊢
      have ht0 : x.mem P = 0 := hst.2.1
      unfold resume3
      wram_exec [hQ, hq1', h0, hP, ht0]
      refine WP.name fun x₁ hx₁ => ?_
      have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
      have e₁ : ∀ j : Fin (zone K + 56), j ≠ l2 → j ≠ l1 → x₁.regs j = x.regs j := by
        intro j a₁ a₂; subst hx₁; wram_simp
      wram_call (resumeFirst_exec (PF := PF) hR K.S.T4.StateAt K.S.T5.StateAt x₁ (f := f)
        ((e₁ frontier (by simp) (by simp)).trans hf) ((e₁ cZero (by simp) (by simp)).trans h0)
        ((e₁ cOne (by simp) (by simp)).trans h1) ((e₁ cTwo (by simp) (by simp)).trans h2)
        ((e₁ cThree (by simp) (by simp)).trans h3) ((e₁ cFour (by simp) (by simp)).trans h4)
        (by rw [e₁ pst (by simp) (by simp), em₁, hP]; exact hst)
        (by rw [e₁ pb (by simp) (by simp), em₁, hQ]; exact ⟨hq2, hq1, hC⟩)
        (hfit.of_le (by omega))) with y ⟨hY, hF0, hF1, hm, he, hbe, hh⟩
      refine ⟨by omega, hY, hF0, by omega, fun a ha => by rw [hm a ha, em₁], ?_, ?_, ?_⟩
      · rw [he, e₁ env (by simp) (by simp)]
      · rw [hbe, e₁ beta (by simp) (by simp)]
      · rw [hh, e₁ half (by simp) (by simp)]
    | second C₁ X X' =>
      have hT : step3ResumeTime K w (.second C₁ X X') (some C) =
          finishCost K w C₁ C X X' + 50 := rfl
      rw [hT] at hfit ⊢
      obtain ⟨hp3, ht1, hC₁, hX, hX'⟩ := hst
      have ht1' : x.mem P ≠ 0 := by rw [ht1]; omega
      have hY : Machine.mapYield Sum.inl
          (step3CoResume PF (LatticeCoW.hermiteOf O) G G' (.second C₁ X X') (some C)) =
          (.done (step3CoFinish PF (LatticeCoW.hermiteOf O) G G' C₁ C X X') :
            Yield (Step3CoState n n' ⊕ c4.σ ⊕ c5.σ) n n') := rfl
      rw [hY]
      have fP1 : Fits w (P + 1) := hfit.of_le (by omega)
      have fP2 : Fits w (P + 2) := hfit.of_le (by omega)
      have fP3 : Fits w (P + 3) := hfit.of_le (by omega)
      have fQ1 : Fits w (Q + 1) := hfit.of_le (by omega)
      unfold resume3 resumeSecond
      wram_exec [hQ, hq1', h0, h1, h2, h3, hP, ht1']
      refine WP.name fun x₁ hx₁ => ?_
      have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
      have e₁ : ∀ j : Fin (zone K + 56), j ≠ l2 → j ≠ l1 → j ≠ ta → j ≠ pcA → j ≠ px1 →
          j ≠ px2 → j ≠ pcB → x₁.regs j = x.regs j := by
        intro j a₁ a₂ a₃ a₄ a₅ a₆ a₇; subst hx₁; wram_simp
      have v₁ : x₁.regs pcA = x.mem (P + 1) := by subst hx₁; wram_simp
      have v₂ : x₁.regs px1 = x.mem (P + 2) := by subst hx₁; wram_simp
      have v₃ : x₁.regs px2 = x.mem (P + 3) := by subst hx₁; wram_simp
      have v₄ : x₁.regs pcB = x.mem (Q + 1) := by subst hx₁; wram_simp
      have k : ∀ j : Fin (zone K + 56), j ∈ [beta, half, frontier, cZero, cOne, cTwo, pg1, pg2,
          env] → x₁.regs j = x.regs j := by
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact e₁ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      wram_call (finish_exec hR K (shellStateRep K) hw x₁ (f := f) (C₁ := C₁) (C₂ := C) (X := X)
        (X' := X') hG hG' (by rw [k beta (by simp)]; exact hbeta)
        (by rw [k half (by simp)]; exact hhalf) (by rw [k frontier (by simp)]; exact hf)
        (by rw [k cZero (by simp)]; exact h0) (by rw [k cOne (by simp)]; exact h1)
        (by rw [k cTwo (by simp)]; exact h2)
        (by rw [k pg1 (by simp), em₁]; exact hpg) (by rw [k pg2 (by simp), em₁]; exact hpg')
        (by rw [v₁, em₁]; exact hC₁) (by rw [v₄, em₁]; exact hC)
        (by rw [v₂, em₁]; exact hX) (by rw [v₃, em₁]; exact hX') (hfit.of_le (by omega)))
        with y ⟨hY', hF0, hF1, hm, he, hbe, hh⟩
      refine ⟨by omega, hY', hF0, by omega, fun a ha => by rw [hm a ha, em₁], ?_, ?_, ?_⟩
      · rw [he, k env (by simp)]
      · rw [hbe, k beta (by simp)]
      · rw [hh, k half (by simp)]

/-- The instruction bound (and allocation) of the resume code: the resumption of Step 3
(`step3ResumeTime`), or the resume bound of the code of Step 4 or 5, plus the dispatch. -/
def resumeTime (K : ShellCodes R PF O GO SO G G' c4 c5) (w : ℕ) :
    Step3CoState n n' ⊕ c4.σ ⊕ c5.σ → Ans n n' → ℕ
  | .inl s, a => step3ResumeTime K w s a + 30
  | .inr (.inl s), a => K.S.T4.resumeTime w s a + 80
  | .inr (.inr s), a => K.S.T5.resumeTime w s a + 80

/-- **The resume code of the shell step**: the constants and the Gram matrices, the tag of the
suspended state at `pa` and the address of its inner state; then Step 3 (`resume3`), or the resume
code of `K.S.T4` or `K.S.T5` followed by the relabelling of its outcome. -/
def resume (K : ShellCodes R PF O GO SO G G' c4 c5) : Code .standard (zone K + 56) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2; cThree ← #3; cFour ← #4; cFive ← #5;
  pg1 ← *env; ta ← env + cOne; pg2 ← *ta;
  l1 ← *pa; ta ← pa + cOne; pst ← *ta;
  if l1 = cZero then [ ⟪resume3 K⟫ ] else [
    if l1 = cOne then [ ⟪t4r K⟫; ⟪lift cOne⟫ ] else [ ⟪t5r K⟫; ⟪lift cTwo⟫ ] ] ]

/-- **The resume code on the word RAM**, in the form of `TransitionCode.exec_resume`: from the
suspended state at `pa`, the answer at `pb` and the environment at `env`, it writes the outcome
`(shellCo PF (hermiteOf O) GO SO G G' c4 c5).resume st a` and puts its address in `res`, within
`resumeTime K w st a` instructions and cells, preserving `env`, `beta` and `half`. -/
theorem resume_exec (hR : Compat R G G') (K : ShellCodes R PF O GO SO G G' c4 c5) {w : ℕ}
    (x : Data (zone K + 56)) {f : ℕ} {st : Step3CoState n n' ⊕ c4.σ ⊕ c5.σ} {a : Ans n n'}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hst : (shellStateRep K).At w x.mem (x.regs pa) st f)
    (hans : R.AnsAt.At w x.mem (x.regs pb) a f) (hfit : Fits w (f + resumeTime K w st a)) :
    CitedRun w (resume K) x frontier [env, beta, half] f (resumeTime K w st a)
      fun y => YieldAt R (shellStateRep K) w y.mem (y.regs res)
        ((shellCo PF (LatticeCoW.hermiteOf O) GO SO G G' c4 c5).resume st a) (y.regs frontier) := by
  obtain ⟨E, hE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hE] at henv
  rw [hP] at hst
  obtain ⟨hE1, hG, hG', hGpd, hG'pd⟩ := hR.env henv
  have h30 : 30 ≤ resumeTime K w st a := by
    rcases st with s | s | s
    · show 30 ≤ step3ResumeTime K w s a + 30; omega
    · show 30 ≤ K.S.T4.resumeTime w s a + 80; omega
    · show 30 ≤ K.S.T5.resumeTime w s a + 80; omega
  have hfits : ∀ v, v ≤ f + resumeTime K w st a → Fits w v := fun v hv => hfit.of_le hv
  have f1 : Fits w 1 := hfits _ (by omega)
  have f2 : Fits w 2 := hfits _ (by omega)
  have f3 : Fits w 3 := hfits _ (by omega)
  have f4 : Fits w 4 := hfits _ (by omega)
  have f5 : Fits w 5 := hfits _ (by omega)
  have fE1 : Fits w (E + 1) := hfits _ (by omega)
  have hP1 : P + 1 < f := by rcases st with s | s | s <;> exact hst.1
  have fP1 : Fits w (P + 1) := hfits _ (by omega)
  show ∃ y, _
  rcases st with s3 | s4 | s5
  · -- Step 3
    obtain ⟨-, ht0, hs3⟩ := hst
    have hT : resumeTime K w (.inl s3) a = step3ResumeTime K w s3 a + 30 := rfl
    rw [hT] at hfits hfit ⊢
    unfold resume
    wram_exec [hE, hP, ht0]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨em₁, c₀, c₁, c₂, c₃, c₄, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈⟩ :
        x₁.mem = x.mem ∧ x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
        x₁.regs cThree = 3 ∧ x₁.regs cFour = 4 ∧ x₁.regs pg1 = x.mem E ∧
        x₁.regs pg2 = x.mem (E + 1) ∧ x₁.regs pst = x.mem (P + 1) ∧ x₁.regs env = E ∧
        x₁.regs beta = radix w ∧ x₁.regs half = w / 2 ∧ x₁.regs frontier = f ∧
        x₁.regs pb = x.regs pb := by
      subst hx₁
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, by wram_simp [hE], by wram_simp [hbeta],
        by wram_simp [hhalf], by wram_simp [hf], by wram_simp⟩
    wram_call (resume3_exec hR K hw x₁ (f := f) (s3 := s3) (a := a) hGpd hG'pd v₅ v₆ v₇ c₀ c₁ c₂
      c₃ c₄ (by rw [v₁, em₁]; exact hG) (by rw [v₂, em₁]; exact hG')
      (by rw [v₃, em₁]; exact hs3) (by rw [v₈, em₁]; exact hans) (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, he, hbe, hh⟩
    refine ⟨by omega, hY, hF0, by omega, fun a ha => by rw [hm a ha, em₁], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [he, v₄, hE]
    · rw [hbe, v₅, hbeta]
    · rw [hh, v₆, hhalf]
  · -- Step 4
    obtain ⟨-, ht1, hs4⟩ := hst
    have ht1' : x.mem P ≠ 0 := by rw [ht1]; omega
    have hT : resumeTime K w (.inr (.inl s4)) a = K.S.T4.resumeTime w s4 a + 80 := rfl
    rw [hT] at hfits hfit ⊢
    unfold resume
    wram_exec [hE, hP, ht1, ht1']
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨em₁, c₀, c₁, c₂, c₃, c₄, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈⟩ :
        x₁.mem = x.mem ∧ x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
        x₁.regs cThree = 3 ∧ x₁.regs cFour = 4 ∧ x₁.regs pg1 = x.mem E ∧
        x₁.regs pg2 = x.mem (E + 1) ∧ x₁.regs pst = x.mem (P + 1) ∧ x₁.regs env = E ∧
        x₁.regs beta = radix w ∧ x₁.regs half = w / 2 ∧ x₁.regs frontier = f ∧
        x₁.regs pb = x.regs pb := by
      subst hx₁
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, by wram_simp [hE], by wram_simp [hbeta],
        by wram_simp [hhalf], by wram_simp [hf], by wram_simp⟩
    wram_call (t4r_exec K hw x₁ (f := f) (st := s4) (a := a) v₅ v₆ v₇
      (by rw [v₄, em₁]; exact henv) (by rw [v₃, em₁]; exact hs4) (by rw [v₈, em₁]; exact hans)
      (hfits _ (by omega))) with y₁ ⟨hY₁, hF0₁, hF1₁, hm₁, hfr₁⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
    rw [hF₁] at hY₁ hF0₁ hF1₁
    have k₁ : ∀ j : Fin (zone K + 56), j ∈ [cZero, cOne, cTwo, env, beta, half] →
        y₁.regs j = x₁.regs j := by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hfr₁ _ (by simp) (by simp) (by simp)
    wram_call (lift_exec (S := K.S.T4.StateAt) (S' := shellStateRep K)
      (g := fun s => Sum.inr (Sum.inl s)) (k := 1) (fun h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩) y₁ cOne
      (by simp) (by simp) (by simp) (by rw [k₁ cOne (by simp)]; exact c₁) hF₁
      (by rw [k₁ cZero (by simp)]; exact c₀) (by rw [k₁ cOne (by simp)]; exact c₁)
      (by rw [k₁ cTwo (by simp)]; exact c₂) hY₁ (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, hregs⟩
    refine ⟨by omega, hY, by omega, by omega,
      fun a ha => by rw [hm a (by omega), hm₁ a ha, em₁], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [hregs env (by simp) (by simp) (by simp) (by simp) (by simp), k₁ env (by simp), v₄, hE]
    · rw [hregs beta (by simp) (by simp) (by simp) (by simp) (by simp), k₁ beta (by simp), v₅,
        hbeta]
    · rw [hregs half (by simp) (by simp) (by simp) (by simp) (by simp), k₁ half (by simp), v₆,
        hhalf]
  · -- Step 5
    obtain ⟨-, ht2, hs5⟩ := hst
    have ht2' : x.mem P ≠ 0 := by rw [ht2]; omega
    have ht2'' : x.mem P ≠ 1 := by rw [ht2]; omega
    have hT : resumeTime K w (.inr (.inr s5)) a = K.S.T5.resumeTime w s5 a + 80 := rfl
    rw [hT] at hfits hfit ⊢
    unfold resume
    wram_exec [hE, hP, ht2, ht2', ht2'']
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨em₁, c₀, c₁, c₂, c₃, c₄, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈⟩ :
        x₁.mem = x.mem ∧ x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
        x₁.regs cThree = 3 ∧ x₁.regs cFour = 4 ∧ x₁.regs pg1 = x.mem E ∧
        x₁.regs pg2 = x.mem (E + 1) ∧ x₁.regs pst = x.mem (P + 1) ∧ x₁.regs env = E ∧
        x₁.regs beta = radix w ∧ x₁.regs half = w / 2 ∧ x₁.regs frontier = f ∧
        x₁.regs pb = x.regs pb := by
      subst hx₁
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, by wram_simp [hE], by wram_simp [hbeta],
        by wram_simp [hhalf], by wram_simp [hf], by wram_simp⟩
    wram_call (t5r_exec K hw x₁ (f := f) (st := s5) (a := a) v₅ v₆ v₇
      (by rw [v₄, em₁]; exact henv) (by rw [v₃, em₁]; exact hs5) (by rw [v₈, em₁]; exact hans)
      (hfits _ (by omega))) with y₁ ⟨hY₁, hF0₁, hF1₁, hm₁, hfr₁⟩
    obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
    rw [hF₁] at hY₁ hF0₁ hF1₁
    have k₁ : ∀ j : Fin (zone K + 56), j ∈ [cZero, cOne, cTwo, env, beta, half] →
        y₁.regs j = x₁.regs j := by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hfr₁ _ (by simp) (by simp) (by simp)
    wram_call (lift_exec (S := K.S.T5.StateAt) (S' := shellStateRep K)
      (g := fun s => Sum.inr (Sum.inr s)) (k := 2) (fun h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩) y₁ cTwo
      (by simp) (by simp) (by simp) (by rw [k₁ cTwo (by simp)]; exact c₂) hF₁
      (by rw [k₁ cZero (by simp)]; exact c₀) (by rw [k₁ cOne (by simp)]; exact c₁)
      (by rw [k₁ cTwo (by simp)]; exact c₂) hY₁ (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, hregs⟩
    refine ⟨by omega, hY, by omega, by omega,
      fun a ha => by rw [hm a (by omega), hm₁ a ha, em₁], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [hregs env (by simp) (by simp) (by simp) (by simp) (by simp), k₁ env (by simp), v₄, hE]
    · rw [hregs beta (by simp) (by simp) (by simp) (by simp) (by simp), k₁ beta (by simp), v₅,
        hbeta]
    · rw [hregs half (by simp) (by simp) (by simp) (by simp) (by simp), k₁ half (by simp), v₆,
        hhalf]

end Transitions

/-! ### The transition code of the shell step -/

section Code

variable {R : CoRep n n'} {PF : PointFilter} {O : SquareHNFOracle} {GO : GraphIsoOracle}
  {SO : ShrunkSubspaceOracle} {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
  {c4 : StepCo (Machine.Step4Args n n') n n'} {c5 : StepCo (Machine.Step5Args n n') n n'}

/-- **Word-RAM code for one step of `Shell_D`** (`shellCo`, Steps 1–5 as a coroutine), for shared
representations `R` meeting `Compat`, the cited programs `CH` ([KB79]), `CS` ([FSG23]), `CG`
([Bab16]), the point filter `P` (Corollary 1) and the codes `S` of Steps 4 and 5 as parameters:
arguments `LatticeCoW.ShellArgAt` (the representation of the shell requests of
`LatticeCoW`, so that a request dispatcher can hand them over unchanged), states `shellStateRep`,
the start code `start` and the resume code `resume`, with the bounds `startTime` and
`resumeTime`. -/
def transitionCode (hR : Compat R G G') (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO)
    (CG : GraphIsoCode GO) (P : PointFilterCode PF) (S : SubCodes R O SO G G' c4 c5) :
    TransitionCode R (shellCo PF (LatticeCoW.hermiteOf O) GO SO G G' c4 c5) where
  ArgAt := LatticeCoW.shellArgRep
  StateAt := shellStateRep ⟨CH, CS, CG, P, S⟩
  r := zone (⟨CH, CS, CG, P, S⟩ : ShellCodes R PF O GO SO G G' c4 c5) + 56
  startCode := start ⟨CH, CS, CG, P, S⟩
  resumeCode := resume ⟨CH, CS, CG, P, S⟩
  pa := pa
  pb := pb
  env := env
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := by simp
  startTime := startTime ⟨CH, CS, CG, P, S⟩
  resumeTime := resumeTime ⟨CH, CS, CG, P, S⟩
  exec_start := start_exec hR ⟨CH, CS, CG, P, S⟩
  exec_resume := resume_exec hR ⟨CH, CS, CG, P, S⟩

/-- The start bound of `transitionCode`. -/
theorem transitionCode_startTime (hR : Compat R G G') (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : PointFilterCode PF)
    (S : SubCodes R O SO G G' c4 c5) (w : ℕ) (a : Machine.ShellArgs n n') :
    (transitionCode hR CH CS CG P S).startTime w a = startTime ⟨CH, CS, CG, P, S⟩ w a := rfl

/-- The resume bound of `transitionCode`. -/
theorem transitionCode_resumeTime (hR : Compat R G G') (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : PointFilterCode PF)
    (S : SubCodes R O SO G G' c4 c5) (w : ℕ) (s : Step3CoState n n' ⊕ c4.σ ⊕ c5.σ)
    (a : Ans n n') :
    (transitionCode hR CH CS CG P S).resumeTime w s a = resumeTime ⟨CH, CS, CG, P, S⟩ w s a :=
  rfl

/-- **A shell request is an argument record of the shell step** at the same address: a shell
request in `LatticeCoW.coRep` (`[1, D, →X, →ρ, →X', →ρ']`) is accepted by the start code of
`transitionCode`, so a dispatcher on requests can hand it over unchanged. -/
theorem transitionCode_argAt_of_reqAt (hR : Compat R G G') (CH : SquareHNFCode O)
    (CS : ShrunkSubspaceCode SO) (CG : GraphIsoCode GO) (P : PointFilterCode PF)
    (S : SubCodes R O SO G G' c4 c5) {w : ℕ} {m : ℕ → ℕ} {p f D : ℕ} {X : List (Vec n)} {ρ : ℚ}
    {X' : List (Vec n')} {ρ' : ℚ} (h : LatticeCoW.ReqAt w m p (.shell D X ρ X' ρ') f) :
    (transitionCode hR CH CS CG P S).ArgAt.At w m p (D, X, ρ, X', ρ') f :=
  LatticeCoW.shellArgAt_of_reqAt_shell h

/-- The shell step for the shared representations `coRep G G'` (positive definite `G`, `G'` in
the environment), the representations of `LatticeCoW.coRepTransitionCode`. -/
def coRepTransitionCode (CH : SquareHNFCode O) (CS : ShrunkSubspaceCode SO)
    (CG : GraphIsoCode GO) (P : PointFilterCode PF)
    (S : SubCodes (LatticeCoW.coRep G G') O SO G G' c4 c5) :
    TransitionCode (LatticeCoW.coRep G G') (shellCo PF (LatticeCoW.hermiteOf O) GO SO G G' c4 c5) :=
  transitionCode (compat_coRep G G') CH CS CG P S

end Code

end ShellCoW

end SingleExponentialLIP.WordRAM
