import SingleExponentialLIP.WordRAM.Machine.Driver
import SingleExponentialLIP.WordRAM.Lattice.ShortestShell
import SingleExponentialLIP.WordRAM.Lattice.Sections
import SingleExponentialLIP.WordRAM.Groups.Cosets
import SingleExponentialLIP.Cost.BlockHeights

/-!
# The lattice step of Algorithm 1.1 as word-RAM transitions

`Algorithm/Machine.lean` presents the lattice step `latticeStepF` (Algorithm 1.1 of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*) as a coroutine
`latticeCo PF HO VO G G'` with first-order states `LatticeCoState` (the block `D`, the chain fuel,
the current bases `Kᵢ,₀`, `Kᵢ,₁` and the finished levels `acc`). This file implements its two
transitions on the word RAM (Level W) as a `TransitionCode` for the explicit-stack driver of
`WordRAM/Machine/Driver.lean`. The Hermite oracle is `hermiteOf O`, derived from a program
`CH : SquareHNFCode O` for [KB79] (Lemma 1), and the shortest shells come from a program
`CV : VoronoiCode VO` for [MV13] (Lemma 2). The backward pass `latticeCoUnwind` (Algorithm 1.1,
lines 15–19, the `liftF` combinations of Theorem 2, not yet at Level W) is a parameter
`U : UnwindCode R PF VO G G'` with its own contract, so everything else is proved.

## Representations

* `ArgAt` (the arguments `(B, B')`: pointers in the cells `p + 1`, `p + 2`), `ShellArgAt`
  (`(D, X, ρ, X', ρ')` in the cells `p + 1, …, p + 5`), `ReqAt` (a tag `0` or `1` in the cell `p`
  followed by these, so a request pointer is also an argument pointer), `AccAt` (the finished
  levels as a linked list of blocks `[→C, →B, →B', →rest]`, `0` for the empty list), `EnvAt`
  (pointers to `G`, `G'`), `StateAt` (the block `[D, fuel, →B, →B', →acc, →X, →X']`, with the
  shells `X = shellOf VO G B`, `X'` of the current level kept for the projection on resumption).
  Answers are `OptCosetAt` (`Groups/Cosets.lean`). Each has the frame lemmas `mono_mem` and `mono`;
  the `MemRep`s are `argRep`, `shellArgRep`, `reqRep`, `ansRep`, `envRep`, `stateRep`, and
  `coRep G G'` is the driver's `CoRep`.
* The representations carry the invariants the called programs need: `G`, `G'` positive definite
  (`EnvAt`), bases linearly independent (`ArgAt`, `StateAt`, `AccAt`; maintained by
  `linearIndependent_quotientF`), `|B|, |B'| ≤ D`, and the chain fuel below the bound.
* `Compat R HO VO G G'` lists what the lattice step needs of a shared `CoRep` `R` (the environment,
  the answers, and the shell requests it issues, with everything known when they are issued), so
  that a richer request representation can be used later; `compat_coRep` for `coRep G G'`.

## Programs

All run on the registers `Fin (zone CV CH U + 48)`; the called programs share the bank below
`zone CV CH U` (`gV`, `gH`, `gQ`, `gR`, `gU`, all `Fin.castLE`).

* `reject`, `doneRec`, `callRec`: the outcome records `done none`, `done a` and
  `call (shell D X ρ X' ρ') ⟨D, k, B, B', acc⟩` (`yieldAt_reject`, `yieldAt_doneRec`,
  `yieldAt_callRec`).
* `side`: one side of a level, `ShortestShellW` (the shell and the squared minimum) and
  `SpanBasisW` on the shell (the rank of the shell span); `levelData`: both sides and `RatCmp` on
  the squared minima; `sigBranch`: the signature test `sigF` (Algorithm 1.1, line 7); `level`.
* `unwindStep`: the backward pass `U.code`, then `doneRec`; `advance`: `latticeCoAdvance`
  (lines 4–14: end of the chain, rejection, or a level with its shell request, line 9).
* `start`: `latticeCoStart` (the rank test, line 1, then `advance` with `D = fuel = |B|`).
* `quot`: the projected bases `quotientF` of both sides (`QuotientW`, line 13) from the stored
  shells; `consAcc`: records the finished level; `resume`: `latticeCoResume` (on `none`, done
  with the same answer, line 11; on `some C`, `quot`, `consAcc` and `advance`).

## Main results

* `start_exec`, `resume_exec`: the contracts `exec_start` and `exec_resume` (`CitedRun` form) of
  the transitions, refining `latticeCoStart` and `latticeCoResume` exactly.
* **`transitionCode hR CV CH U : TransitionCode R (latticeCo PF (hermiteOf O) VO G G')`**, and
  `coRepTransitionCode` for `coRep G G'`.
* The instruction bounds (each also bounds the cells allocated) `startTime CV CH U w (B, B') =
  advanceTime CV CH U w [] B B' + 30` and `resumeTime CV CH U w s a` (`30` for `none`;
  `quotTime + advanceTime + 60` for `some C`), with `advanceTime = U.time w acc + levelTime + 40`,
  `levelTime = sideTime (G, B) + sideTime (G', B') + cmpCost + 100`: the called programs' bounds
  at the actual arguments and at the actual heights `sideH`, `quotH` (`htMat`, `htPts` of
  `Cost/BlockHeights.lean`).
* Closed forms: `startTime_le`, `resumeTime_le`, `resumeTime_none`, from `levelTime_le`,
  `sideTime_le`, `cmpCost_le`, `quotCost_le`: the backward pass's bound, the [MV13] contract's
  bounds at the actual call arguments (`RelevantW.callBound`), and explicit functions `sidePoly`,
  `cmpPoly`, `quotPoly` of the dimensions, the ranks, `2^{rank}`, the heights and the [KB79]
  constant (through `ShortestShellW.time_le_bound`, `SectionsW.spanTime_le`,
  `ProjBasisW.time_le`). Helpers: `length_shellOf_le_relCount` (`|X| ≤ 2 (2^r − 1)`),
  `ht_mem_shellOf_le`, `quotH_shellOf_le`, `length_quotientF_le`.

## Notes

* Every record is written at the frontier after the called programs of its stage and never
  modified afterwards, so outputs of the cited programs that share cells below their frontiers are
  never overwritten (the hazard of `docs/BIGNUM_BRIEF.md`); `RatCmp`'s scratch lies above the
  frontier.
* `advanceTime` adds the costs of all branches (a uniform bound for the transition).
* The bounds are stated at the actual heights of the data. Bounding them at a uniform height
  (Lemma 20) needs the monotonicity in the height of the library cost functions
  (`ShortestShellW.time`, `ProjBasisW.time`, …), which is not formalized.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace LatticeCoW

open Algorithm

variable {n n' : ℕ}

/-! ### Memory representations -/

/-- **The arguments `(B, B')` of the lattice step** at `p`: pointers to the two bases (`VecListAt`)
in the cells `p + 1` and `p + 2`, both bases linearly independent. The cell `p` is not read (in a
lattice request it holds the tag `0`, so a request pointer is also an argument pointer). -/
def ArgAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (a : Machine.LatticeArgs n n') (f : ℕ) : Prop :=
  p + 2 < f ∧ VecListAt w m (m (p + 1)) a.1.get f ∧ VecListAt w m (m (p + 2)) a.2.get f ∧
    LinearIndependent ℚ a.1.get ∧ LinearIndependent ℚ a.2.get

/-- **The arguments `(D, X, ρ, X', ρ')` of a finite call** at `p`: the block rank `D` in the cell
`p + 1`, and pointers to `X` (`VecListAt`), `ρ` (`RatAt`), `X'` and `ρ'` in the cells `p + 2`, …,
`p + 5`. The cell `p` is not read (the tag `1` of a shell request). -/
def ShellArgAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (a : Machine.ShellArgs n n') (f : ℕ) : Prop :=
  p + 5 < f ∧ m (p + 1) = a.1 ∧ VecListAt w m (m (p + 2)) a.2.1.get f ∧
    RatAt w m (m (p + 3)) a.2.2.1 f ∧ VecListAt w m (m (p + 4)) a.2.2.2.1.get f ∧
    RatAt w m (m (p + 5)) a.2.2.2.2 f

/-- **A request** at `p`: a lattice request `lattice B B'` is the record `[0, →B, →B']` (`ArgAt`),
a finite request `shell D X ρ X' ρ'` the record `[1, D, →X, →ρ, →X', →ρ']` (`ShellArgAt`). -/
def ReqAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) : Req n n' → ℕ → Prop
  | .lattice B B', f => m p = 0 ∧ ArgAt w m p (B, B') f
  | .shell D X ρ X' ρ', f => m p = 1 ∧ ShellArgAt w m p (D, X, ρ, X', ρ') f

/-- **The finished levels** `acc` of a lattice step as a linked list at `p`: the address `0` for
the empty list, otherwise a block `[→C, →B, →B', →rest]` at `p > 0` with the coset `C`
(`CosetAt`), the two bases (`VecListAt`, linearly independent) and the rest of the list. -/
def AccAt (w : ℕ) (m : ℕ → ℕ) :
    ℕ → List (CosetF n n' × List (Vec n) × List (Vec n')) → ℕ → Prop
  | p, [], _ => p = 0
  | p, e :: rest, f => 0 < p ∧ p + 3 < f ∧ CosetAt w m (m p) e.1 f ∧
      VecListAt w m (m (p + 1)) e.2.1.get f ∧ VecListAt w m (m (p + 2)) e.2.2.get f ∧
      LinearIndependent ℚ e.2.1.get ∧ LinearIndependent ℚ e.2.2.get ∧
      AccAt w m (m (p + 3)) rest f

/-- **The environment** of the recursion at `p`: pointers to the Gram matrices `G` and `G'`
(`MatAt`) in the cells `p` and `p + 1`; both matrices are positive definite. -/
def EnvAt (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (m : ℕ → ℕ)
    (p f : ℕ) : Prop :=
  p + 1 < f ∧ MatAt w m (m p) G f ∧ MatAt w m (m (p + 1)) G' f ∧ G.PosDef ∧ G'.PosDef

/-- **A suspended lattice step** `⟨D, fuel, B, B', acc⟩` at `p`: the block `[D, fuel, →B, →B',
→acc, →X, →X']` with the bases (`VecListAt`), the finished levels (`AccAt`), and the shells
`X = shellOf VO G B`, `X' = shellOf VO G' B'` of the current level (`VecListAt`; they were computed
for the shell request and are kept for the projection on resumption). The bases are linearly
independent with at most `D` vectors, and the fuel is below the bound `f` (so it fits a word). -/
def StateAt (VO : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (s : LatticeCoState n n')
    (f : ℕ) : Prop :=
  p + 6 < f ∧ m p = s.D ∧ m (p + 1) = s.fuel ∧ s.fuel < f ∧
    VecListAt w m (m (p + 2)) s.B.get f ∧ VecListAt w m (m (p + 3)) s.B'.get f ∧
    AccAt w m (m (p + 4)) s.acc f ∧
    VecListAt w m (m (p + 5)) (shellOf VO G s.B).get f ∧
    VecListAt w m (m (p + 6)) (shellOf VO G' s.B').get f ∧
    LinearIndependent ℚ s.B.get ∧ LinearIndependent ℚ s.B'.get ∧
    s.B.length ≤ s.D ∧ s.B'.length ≤ s.D

section Frame

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

theorem ArgAt.mono_mem {p : ℕ} {a : Machine.LatticeArgs n n'} (h : ArgAt w m p a f)
    (hm : ∀ b < f, m' b = m b) : ArgAt w m' p a f := by
  obtain ⟨hp, h1, h2, i1, i2⟩ := h
  refine ⟨hp, ?_, ?_, i1, i2⟩
  · rw [hm (p + 1) (by omega)]; exact h1.mono_mem hm
  · rw [hm (p + 2) hp]; exact h2.mono_mem hm

theorem ArgAt.mono {p f' : ℕ} {a : Machine.LatticeArgs n n'} (h : ArgAt w m p a f)
    (hf : f ≤ f') : ArgAt w m p a f' :=
  ⟨by have := h.1; omega, Proj.vecListAt_mono h.2.1 hf, Proj.vecListAt_mono h.2.2.1 hf,
    h.2.2.2.1, h.2.2.2.2⟩

theorem ShellArgAt.mono_mem {p : ℕ} {a : Machine.ShellArgs n n'} (h : ShellArgAt w m p a f)
    (hm : ∀ b < f, m' b = m b) : ShellArgAt w m' p a f := by
  obtain ⟨hp, hD, h2, h3, h4, h5⟩ := h
  refine ⟨hp, by rw [hm (p + 1) (by omega), hD], ?_, ?_, ?_, ?_⟩
  · rw [hm (p + 2) (by omega)]; exact h2.mono_mem hm
  · rw [hm (p + 3) (by omega)]; exact h3.mono_mem hm
  · rw [hm (p + 4) (by omega)]; exact h4.mono_mem hm
  · rw [hm (p + 5) hp]; exact h5.mono_mem hm

theorem ShellArgAt.mono {p f' : ℕ} {a : Machine.ShellArgs n n'} (h : ShellArgAt w m p a f)
    (hf : f ≤ f') : ShellArgAt w m p a f' :=
  ⟨by have := h.1; omega, h.2.1, Proj.vecListAt_mono h.2.2.1 hf, h.2.2.2.1.mono hf,
    Proj.vecListAt_mono h.2.2.2.2.1 hf, h.2.2.2.2.2.mono hf⟩

theorem ReqAt.mono_mem {p : ℕ} {rq : Req n n'} (h : ReqAt w m p rq f)
    (hm : ∀ b < f, m' b = m b) : ReqAt w m' p rq f := by
  cases rq with
  | lattice B B' =>
    obtain ⟨h0, ha⟩ := h
    exact ⟨by rw [hm p (by have := ha.1; omega), h0], ha.mono_mem hm⟩
  | shell D X ρ X' ρ' =>
    obtain ⟨h1, ha⟩ := h
    exact ⟨by rw [hm p (by have := ha.1; omega), h1], ha.mono_mem hm⟩

theorem ReqAt.mono {p f' : ℕ} {rq : Req n n'} (h : ReqAt w m p rq f) (hf : f ≤ f') :
    ReqAt w m p rq f' := by
  cases rq with
  | lattice B B' => exact ⟨h.1, h.2.mono hf⟩
  | shell D X ρ X' ρ' => exact ⟨h.1, h.2.mono hf⟩

theorem AccAt.mono_mem {p : ℕ} {acc : List (CosetF n n' × List (Vec n) × List (Vec n'))}
    (h : AccAt w m p acc f) (hm : ∀ b < f, m' b = m b) : AccAt w m' p acc f := by
  induction acc generalizing p with
  | nil => exact h
  | cons e rest ih =>
    obtain ⟨hp0, hp, hC, h1, h2, i1, i2, hr⟩ := h
    refine ⟨hp0, hp, ?_, ?_, ?_, i1, i2, ?_⟩
    · rw [hm p (by omega)]; exact hC.mono_mem hm
    · rw [hm (p + 1) (by omega)]; exact h1.mono_mem hm
    · rw [hm (p + 2) (by omega)]; exact h2.mono_mem hm
    · rw [hm (p + 3) hp]; exact ih hr

theorem AccAt.mono {p f' : ℕ} {acc : List (CosetF n n' × List (Vec n) × List (Vec n'))}
    (h : AccAt w m p acc f) (hf : f ≤ f') : AccAt w m p acc f' := by
  induction acc generalizing p with
  | nil => exact h
  | cons e rest ih =>
    obtain ⟨hp0, hp, hC, h1, h2, i1, i2, hr⟩ := h
    exact ⟨hp0, by omega, hC.mono hf, Proj.vecListAt_mono h1 hf, Proj.vecListAt_mono h2 hf,
      i1, i2, ih hr⟩

theorem EnvAt.mono_mem {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {p : ℕ} (h : EnvAt G G' w m p f) (hm : ∀ b < f, m' b = m b) : EnvAt G G' w m' p f := by
  obtain ⟨hp, h1, h2, d1, d2⟩ := h
  refine ⟨hp, ?_, ?_, d1, d2⟩
  · rw [hm p (by omega)]; exact h1.mono_mem hm
  · rw [hm (p + 1) hp]; exact h2.mono_mem hm

theorem EnvAt.mono {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {p f' : ℕ} (h : EnvAt G G' w m p f) (hf : f ≤ f') : EnvAt G G' w m p f' :=
  ⟨by have := h.1; omega, RatVec.matAt_mono h.2.1 hf, RatVec.matAt_mono h.2.2.1 hf, h.2.2.2.1,
    h.2.2.2.2⟩

theorem StateAt.mono_mem {VO : VoronoiOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {p : ℕ} {s : LatticeCoState n n'}
    (h : StateAt VO G G' w m p s f) (hm : ∀ b < f, m' b = m b) : StateAt VO G G' w m' p s f := by
  obtain ⟨hp, hD, hk, hkf, h2, h3, h4, h5, h6, i1, i2, l1, l2⟩ := h
  refine ⟨hp, by rw [hm p (by omega), hD], by rw [hm (p + 1) (by omega), hk], hkf, ?_, ?_, ?_,
    ?_, ?_, i1, i2, l1, l2⟩
  · rw [hm (p + 2) (by omega)]; exact h2.mono_mem hm
  · rw [hm (p + 3) (by omega)]; exact h3.mono_mem hm
  · rw [hm (p + 4) (by omega)]; exact h4.mono_mem hm
  · rw [hm (p + 5) (by omega)]; exact h5.mono_mem hm
  · rw [hm (p + 6) hp]; exact h6.mono_mem hm

theorem StateAt.mono {VO : VoronoiOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {p f' : ℕ} {s : LatticeCoState n n'}
    (h : StateAt VO G G' w m p s f) (hf : f ≤ f') : StateAt VO G G' w m p s f' := by
  obtain ⟨hp, hD, hk, hkf, h2, h3, h4, h5, h6, i1, i2, l1, l2⟩ := h
  exact ⟨by omega, hD, hk, by omega, Proj.vecListAt_mono h2 hf, Proj.vecListAt_mono h3 hf,
    h4.mono hf, Proj.vecListAt_mono h5 hf, Proj.vecListAt_mono h6 hf, i1, i2, l1, l2⟩

end Frame

/-! ### The representations as `MemRep`s and the shared `CoRep` -/

/-- The arguments of the lattice step as a `MemRep`. -/
def argRep : MemRep (Machine.LatticeArgs n n') :=
  ⟨ArgAt, ArgAt.mono_mem, ArgAt.mono⟩

/-- The arguments of a finite call as a `MemRep`. -/
def shellArgRep : MemRep (Machine.ShellArgs n n') :=
  ⟨ShellArgAt, ShellArgAt.mono_mem, ShellArgAt.mono⟩

/-- Requests as a `MemRep`. -/
def reqRep : MemRep (Req n n') :=
  ⟨ReqAt, ReqAt.mono_mem, ReqAt.mono⟩

/-- Answers (optional compact cosets, `OptCosetAt`) as a `MemRep`. -/
def ansRep : MemRep (Ans n n') :=
  ⟨fun w m p a f => OptCosetAt w m p a f, OptCosetAt.mono_mem, fun h hf => OptCosetAt.mono h hf⟩

/-- The environment `G`, `G'` as a `MemRep`. -/
def envRep (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) : MemRep Unit :=
  ⟨fun w m p _ f => EnvAt G G' w m p f, EnvAt.mono_mem, EnvAt.mono⟩

/-- The suspended states of the lattice step as a `MemRep`. -/
def stateRep (VO : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) : MemRep (LatticeCoState n n') :=
  ⟨StateAt VO G G', StateAt.mono_mem, StateAt.mono⟩

/-- **The shared representations** of requests (`ReqAt`), answers (`OptCosetAt`) and the
environment (`EnvAt G G'`), as the driver's `CoRep`. -/
def coRep (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) : CoRep n n' :=
  ⟨reqRep, ansRep, envRep G G'⟩

/-- **What the lattice step needs of the shared representations** `R`: the environment holds
`G` and `G'` as in `EnvAt`; answers are optional cosets as in `OptCosetAt` (read, and written for
`none`); and the shell requests it issues, written as `[1, D, →X, →ρ, →X', →ρ']`, are requests.
The last field lists everything known at that point (independent nonempty bases of at most `D`
vectors with equal signatures), so that a richer request representation can be used. -/
structure Compat (R : CoRep n n') (HO : HermiteOracle) (VO : VoronoiOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) : Prop where
  /-- The environment holds `G` and `G'`. -/
  env : ∀ {w : ℕ} {m : ℕ → ℕ} {p f : ℕ}, R.EnvAt.At w m p () f → EnvAt G G' w m p f
  /-- Answers are optional cosets. -/
  ans : ∀ {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} {a : Ans n n'}, R.AnsAt.At w m p a f →
    OptCosetAt w m p a f
  /-- The empty answer is written as `[0, _]`. -/
  ans_none : ∀ {w : ℕ} {m : ℕ → ℕ} {p f : ℕ}, OptCosetAt w m p (none : Ans n n') f →
    R.AnsAt.At w m p none f
  /-- The shell requests of the lattice step. -/
  shell : ∀ {w : ℕ} {m : ℕ → ℕ} {p f D : ℕ} {B : List (Vec n)} {B' : List (Vec n')},
    LinearIndependent ℚ B.get → LinearIndependent ℚ B'.get → B ≠ [] → B' ≠ [] →
    B.length ≤ D → B'.length ≤ D → sigF HO VO G B = sigF HO VO G' B' → m p = 1 →
    ShellArgAt w m p (D, shellOf VO G B, sqMinF VO G B, shellOf VO G' B', sqMinF VO G' B') f →
    R.ReqAt.At w m p
      (.shell D (shellOf VO G B) (sqMinF VO G B) (shellOf VO G' B') (sqMinF VO G' B')) f

/-- The shared representations `coRep G G'` meet the requirements of the lattice step. -/
theorem compat_coRep (HO : HermiteOracle) (VO : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) : Compat (coRep G G') HO VO G G' where
  env h := h
  ans h := h
  ans_none h := h
  shell _ _ _ _ _ _ _ h1 h := ⟨h1, h⟩

/-- A lattice request in `coRep` is an argument record of the lattice step at the same address
(for the dispatch of requests). -/
theorem argAt_of_reqAt_lattice {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} {B : List (Vec n)}
    {B' : List (Vec n')} (h : ReqAt w m p (.lattice B B') f) : ArgAt w m p (B, B') f :=
  h.2

/-- A shell request in `coRep` is an argument record of a finite call at the same address. -/
theorem shellArgAt_of_reqAt_shell {w : ℕ} {m : ℕ → ℕ} {p f D : ℕ} {X : List (Vec n)} {ρ : ℚ}
    {X' : List (Vec n')} {ρ' : ℚ} (h : ReqAt w m p (.shell D X ρ X' ρ') f) :
    ShellArgAt w m p (D, X, ρ, X', ρ') f :=
  h.2

/-! ### The backward pass as a parameter -/

/-- **Word-RAM code for the backward pass** `latticeCoUnwind` (Algorithm 1.1, lines 15–19, the
`liftF` combinations of Theorem 2, not yet available at Level W), as a parameter with a contract in
the shape of `TransitionCode`: from a pointer `pa` to the finished levels `acc` (`AccAt`) it writes
the answer `latticeCoUnwind PF VO G G' acc (some (zeroRankCosetF n n'))` (in the answer
representation of `R`) and puts its address in `res`, within `time w acc` instructions; the
environment pointer, `beta` and `half` are preserved. -/
structure UnwindCode (R : CoRep n n') (PF : PointFilter) (VO : VoronoiOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the finished levels. -/
  pa : Fin r
  /-- A pointer to the environment (preserved). -/
  env : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the answer. -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pa, env, beta, half, frontier, res].Nodup
  /-- The instruction bound. -/
  time : ℕ → List (CosetF n n' × List (Vec n) × List (Vec n')) → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {f : ℕ} {acc : List (CosetF n n' × List (Vec n) × List (Vec n'))},
    2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    R.EnvAt.At w x.mem (x.regs env) () f → AccAt w x.mem (x.regs pa) acc f →
    Fits w (f + time w acc) →
    CitedRun w code x frontier [env, beta, half] f (time w acc)
      fun y => R.AnsAt.At w y.mem (y.regs res)
        (latticeCoUnwind PF VO G G' acc (some (zeroRankCosetF n n'))) (y.regs frontier)

/-! ### Registers

All programs of this file run on the register file `Fin (z + 48)`: the registers below `z` form
the bank shared by the called programs (`zone`), and the registers `z, …, z + 39` are those
below. -/

/-- The bank of the called programs (the shortest shell, the integral basis, the projected
lattice, the comparison of rationals, the backward pass): registers `0, …, zone - 1`. -/
def zone {R : CoRep n n'} {PF : PointFilter} {VO : VoronoiOracle} {O : SquareHNFOracle}
    {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') : ℕ :=
  CV.r + CH.r + U.r + 200

/-- First input: the arguments (start) or the suspended state (resume). -/
abbrev pa {z : ℕ} : Fin (z + 48) := ⟨z, by omega⟩
/-- Second input (resume): the answer. -/
abbrev pb {z : ℕ} : Fin (z + 48) := ⟨z + 1, by omega⟩
/-- The environment (preserved). -/
abbrev env {z : ℕ} : Fin (z + 48) := ⟨z + 2, by omega⟩
/-- The radix (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 48) := ⟨z + 3, by omega⟩
/-- `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 48) := ⟨z + 4, by omega⟩
/-- The first free address. -/
abbrev frontier {z : ℕ} : Fin (z + 48) := ⟨z + 5, by omega⟩
/-- Output: the outcome record. -/
abbrev res {z : ℕ} : Fin (z + 48) := ⟨z + 6, by omega⟩
/-- The address of `G`. -/
abbrev pg1 {z : ℕ} : Fin (z + 48) := ⟨z + 7, by omega⟩
/-- The address of `G'`. -/
abbrev pg2 {z : ℕ} : Fin (z + 48) := ⟨z + 8, by omega⟩
/-- The block rank `D`. -/
abbrev dd {z : ℕ} : Fin (z + 48) := ⟨z + 9, by omega⟩
/-- The chain fuel. -/
abbrev kk {z : ℕ} : Fin (z + 48) := ⟨z + 10, by omega⟩
/-- The address of the finished levels. -/
abbrev pacc {z : ℕ} : Fin (z + 48) := ⟨z + 11, by omega⟩
/-- The address of the basis `B`. -/
abbrev pb1 {z : ℕ} : Fin (z + 48) := ⟨z + 12, by omega⟩
/-- The address of the basis `B'`. -/
abbrev pb2 {z : ℕ} : Fin (z + 48) := ⟨z + 13, by omega⟩
/-- The address of the shell `X`. -/
abbrev px1 {z : ℕ} : Fin (z + 48) := ⟨z + 14, by omega⟩
/-- The address of the squared minimum `ρ`. -/
abbrev pr1 {z : ℕ} : Fin (z + 48) := ⟨z + 15, by omega⟩
/-- The number of vectors of `X`. -/
abbrev c1 {z : ℕ} : Fin (z + 48) := ⟨z + 16, by omega⟩
/-- The number of vectors of `spanBasis X`. -/
abbrev d1 {z : ℕ} : Fin (z + 48) := ⟨z + 17, by omega⟩
/-- The address of the shell `X'`. -/
abbrev px2 {z : ℕ} : Fin (z + 48) := ⟨z + 18, by omega⟩
/-- The address of the squared minimum `ρ'`. -/
abbrev pr2 {z : ℕ} : Fin (z + 48) := ⟨z + 19, by omega⟩
/-- The number of vectors of `X'`. -/
abbrev c2 {z : ℕ} : Fin (z + 48) := ⟨z + 20, by omega⟩
/-- The number of vectors of `spanBasis X'`. -/
abbrev d2 {z : ℕ} : Fin (z + 48) := ⟨z + 21, by omega⟩
/-- Constant `0`. -/
abbrev cZero {z : ℕ} : Fin (z + 48) := ⟨z + 22, by omega⟩
/-- Constant `1`. -/
abbrev cOne {z : ℕ} : Fin (z + 48) := ⟨z + 23, by omega⟩
/-- Constant `2`. -/
abbrev cTwo {z : ℕ} : Fin (z + 48) := ⟨z + 24, by omega⟩
/-- Scratch. -/
abbrev ta {z : ℕ} : Fin (z + 48) := ⟨z + 25, by omega⟩
/-- Scratch. -/
abbrev tb {z : ℕ} : Fin (z + 48) := ⟨z + 26, by omega⟩
/-- The length of `B` (or a tag). -/
abbrev l1 {z : ℕ} : Fin (z + 48) := ⟨z + 27, by omega⟩
/-- The length of `B'`. -/
abbrev l2 {z : ℕ} : Fin (z + 48) := ⟨z + 28, by omega⟩
/-- The address of an answer. -/
abbrev ans {z : ℕ} : Fin (z + 48) := ⟨z + 29, by omega⟩
/-- The address of the coset of a resumed level. -/
abbrev pc {z : ℕ} : Fin (z + 48) := ⟨z + 30, by omega⟩
/-- Input of `side`: the address of the Gram matrix. -/
abbrev spg {z : ℕ} : Fin (z + 48) := ⟨z + 31, by omega⟩
/-- Input of `side`: the address of the basis. -/
abbrev spb {z : ℕ} : Fin (z + 48) := ⟨z + 32, by omega⟩
/-- Output of `side`: the address of the shell. -/
abbrev sx {z : ℕ} : Fin (z + 48) := ⟨z + 33, by omega⟩
/-- Output of `side`: the address of the squared minimum. -/
abbrev sr {z : ℕ} : Fin (z + 48) := ⟨z + 34, by omega⟩
/-- Output of `side`: the number of shell vectors. -/
abbrev sc {z : ℕ} : Fin (z + 48) := ⟨z + 35, by omega⟩
/-- Output of `side`: the number of vectors of the integral basis of the shell. -/
abbrev sd {z : ℕ} : Fin (z + 48) := ⟨z + 36, by omega⟩
/-- The address of the projected basis of `B`. -/
abbrev q1 {z : ℕ} : Fin (z + 48) := ⟨z + 37, by omega⟩
/-- The address of the projected basis of `B'`. -/
abbrev q2 {z : ℕ} : Fin (z + 48) := ⟨z + 38, by omega⟩
/-- Scratch. -/
abbrev tc {z : ℕ} : Fin (z + 48) := ⟨z + 39, by omega⟩

/-! ### Writing outcome records -/

/-- **Rejection**: the outcome `done none`, as the record `[1, →a]` at the frontier `F` and the
empty answer `[0]` at `F + 2`; the frontier moves to `F + 4`. -/
def reject {z : ℕ} : Code .standard (z + 48) := ram[
  *frontier ← cOne; ta ← frontier + cOne; tb ← frontier + cTwo; *ta ← tb; *tb ← cZero;
  res ← frontier; frontier ← tb + cTwo ]

/-- `reject` writes `[1, F + 2, 0]` at the frontier `F`, within `8` instructions. -/
theorem reject_exec {w z : ℕ} (x : Data (z + 48)) {F : ℕ} (hF : x.regs frontier = F)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (hfit : Fits w (F + 4)) :
    ∃ y, ExecWithin w reject x y 8 ∧ y.regs res = F ∧ y.regs frontier = F + 4 ∧
      y.mem F = 1 ∧ y.mem (F + 1) = F + 2 ∧ y.mem (F + 2) = 0 ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 48), j ≠ ta → j ≠ tb → j ≠ res → j ≠ frontier → y.regs j = x.regs j := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  unfold reject
  wram_exec [hF, h0, h1, h2]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun a ha => by wram_simp, fun j a₁ a₂ a₃ a₄ => by wram_simp⟩

/-- The cells written by `reject` hold the outcome `done none`. -/
theorem yieldAt_reject {HO : HermiteOracle} {VO : VoronoiOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {R : CoRep n n'} (hR : Compat R HO VO G G') {σ : Type}
    (S : MemRep σ) {w : ℕ} {m : ℕ → ℕ} {F : ℕ} (h1 : m F = 1) (h2 : m (F + 1) = F + 2)
    (h3 : m (F + 2) = 0) : YieldAt R S w m F (.done none) (F + 4) :=
  ⟨by omega, h1, by rw [h2]; exact hR.ans_none ⟨by omega, h3⟩⟩

/-- **A finished step**: the record `[1, →a]` at the frontier `F`, with the address of the answer
in `ans`; the frontier moves to `F + 2`. -/
def doneRec {z : ℕ} : Code .standard (z + 48) := ram[
  *frontier ← cOne; ta ← frontier + cOne; *ta ← ans; res ← frontier; frontier ← ta + cOne ]

/-- `doneRec` writes `[1, ans]` at the frontier `F`, within `5` instructions. -/
theorem doneRec_exec {w z : ℕ} (x : Data (z + 48)) {F : ℕ} (hF : x.regs frontier = F)
    (h1 : x.regs cOne = 1) (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w doneRec x y 5 ∧ y.regs res = F ∧ y.regs frontier = F + 2 ∧
      y.mem F = 1 ∧ y.mem (F + 1) = x.regs ans ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 48), j ≠ ta → j ≠ res → j ≠ frontier → y.regs j = x.regs j := by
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

/-- **A shell request**: at the frontier `F`, the suspended state `[D, k - 1, →B, →B', →acc, →X,
→X']` (`F, …, F + 6`), the request `[1, D, →X, →ρ, →X', →ρ']` (`F + 7, …, F + 12`) and the outcome
record `[0, F + 7, F]` (`F + 13, …, F + 15`), from the registers `dd`, `kk`, `pb1`, `pb2`, `pacc`,
`px1`, `pr1`, `px2`, `pr2`; the frontier moves to `F + 16`. -/
def callRec {z : ℕ} : Code .standard (z + 48) := ram[
  ta ← kk - cOne; tb ← frontier;
  *tb ← dd; tb ← tb + cOne; *tb ← ta; tb ← tb + cOne; *tb ← pb1; tb ← tb + cOne; *tb ← pb2;
  tb ← tb + cOne; *tb ← pacc; tb ← tb + cOne; *tb ← px1; tb ← tb + cOne; *tb ← px2;
  tb ← tb + cOne; tc ← tb;
  *tb ← cOne; tb ← tb + cOne; *tb ← dd; tb ← tb + cOne; *tb ← px1; tb ← tb + cOne; *tb ← pr1;
  tb ← tb + cOne; *tb ← px2; tb ← tb + cOne; *tb ← pr2;
  tb ← tb + cOne; res ← tb;
  *tb ← cZero; tb ← tb + cOne; *tb ← tc; tb ← tb + cOne; *tb ← frontier;
  frontier ← tb + cOne ]

/-- The sixteen cells written by `callRec` at `F`. -/
def CallCells (m : ℕ → ℕ) (F D k pB pB' pA pX pR pX' pR' : ℕ) : Prop :=
  m F = D ∧ m (F + 1) = k ∧ m (F + 2) = pB ∧ m (F + 3) = pB' ∧ m (F + 4) = pA ∧
    m (F + 5) = pX ∧ m (F + 6) = pX' ∧ m (F + 7) = 1 ∧ m (F + 8) = D ∧ m (F + 9) = pX ∧
    m (F + 10) = pR ∧ m (F + 11) = pX' ∧ m (F + 12) = pR' ∧ m (F + 13) = 0 ∧
    m (F + 14) = F + 7 ∧ m (F + 15) = F

/-- `callRec` writes its sixteen cells at the frontier `F`, within `40` instructions. -/
theorem callRec_exec {w z : ℕ} (x : Data (z + 48)) {F k : ℕ} (hF : x.regs frontier = F)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (hk : x.regs kk = k + 1) (hkF : k < F)
    (hfit : Fits w (F + 16)) :
    ∃ y, ExecWithin w callRec x y 40 ∧ y.regs res = F + 13 ∧ y.regs frontier = F + 16 ∧
      CallCells y.mem F (x.regs dd) k (x.regs pb1) (x.regs pb2) (x.regs pacc) (x.regs px1)
        (x.regs pr1) (x.regs px2) (x.regs pr2) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 48), j ≠ ta → j ≠ tb → j ≠ tc → j ≠ res → j ≠ frontier →
        y.regs j = x.regs j := by
  have fk : Fits w k := hfit.of_le (by omega)
  have hfs : ∀ i, i ≤ 16 → Fits w (F + i) := fun i hi => hfit.of_le (by omega)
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
  have f13 := hfs 13 (by omega)
  have f14 := hfs 14 (by omega)
  have f15 := hfs 15 (by omega)
  unfold callRec
  wram_exec [hF, h0, h1, hk]
  refine ⟨by wram_simp, by wram_simp, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩, fun a ha => by wram_simp, fun j a₁ a₂ a₃ a₄ a₅ => by wram_simp⟩ <;> wram_simp

/-- The cells written by `callRec` hold the outcome `call (shell D X ρ X' ρ') ⟨D, k, B, B', acc⟩`
of a level with equal signatures (`X`, `ρ`, `X'`, `ρ'` the shells and squared minima of `B`,
`B'`), given the data below `F`. -/
theorem yieldAt_callRec {HO : HermiteOracle} {VO : VoronoiOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {R : CoRep n n'} (hR : Compat R HO VO G G') {w : ℕ}
    {m₀ m : ℕ → ℕ} {F D k pB pB' pA pX pR pX' pR' : ℕ} {B : List (Vec n)} {B' : List (Vec n')}
    {acc : List (CosetF n n' × List (Vec n) × List (Vec n'))}
    (hc : CallCells m F D k pB pB' pA pX pR pX' pR') (hm : ∀ a < F, m a = m₀ a)
    (hB : VecListAt w m₀ pB B.get F) (hB' : VecListAt w m₀ pB' B'.get F)
    (hacc : AccAt w m₀ pA acc F) (hX : VecListAt w m₀ pX (shellOf VO G B).get F)
    (hr : RatAt w m₀ pR (sqMinF VO G B) F) (hX' : VecListAt w m₀ pX' (shellOf VO G' B').get F)
    (hr' : RatAt w m₀ pR' (sqMinF VO G' B') F) (hiB : LinearIndependent ℚ B.get)
    (hiB' : LinearIndependent ℚ B'.get) (hne : B ≠ []) (hne' : B' ≠ []) (hlB : B.length ≤ D)
    (hlB' : B'.length ≤ D) (hsig : sigF HO VO G B = sigF HO VO G' B') (hkF : k < F) :
    YieldAt R (stateRep VO G G') w m (F + 13)
      (.call (.shell D (shellOf VO G B) (sqMinF VO G B) (shellOf VO G' B') (sqMinF VO G' B'))
        ⟨D, k, B, B', acc⟩) (F + 16) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := hc
  have mv : ∀ {p r k' : ℕ} {V : Fin r → Fin k' → ℚ}, VecListAt w m₀ p V F →
      VecListAt w m p V (F + 16) := fun h =>
    Proj.vecListAt_mono (h.mono_mem fun a ha => hm a ha) (by omega)
  have mr : ∀ {p : ℕ} {q : ℚ}, RatAt w m₀ p q F → RatAt w m p q (F + 16) := fun h =>
    (h.mono_mem fun a ha => hm a ha).mono (by omega)
  refine ⟨by omega, c13, ?_, ?_⟩
  · rw [c14]
    exact hR.shell hiB hiB' hne hne' hlB hlB' hsig c7
      ⟨by omega, c8, by rw [c9]; exact mv hX, by rw [c10]; exact mr hr, by rw [c11]; exact mv hX',
        by rw [c12]; exact mr hr'⟩
  · rw [c15]
    exact ⟨by omega, c0, c1, show k < F + 16 by omega, by rw [c2]; exact mv hB,
      by rw [c3]; exact mv hB',
      by rw [c4]; exact (hacc.mono_mem fun a ha => hm a ha).mono (by omega),
      by rw [c5]; exact mv hX, by rw [c6]; exact mv hX', hiB, hiB', hlB, hlB'⟩

/-! ### One side of a level: the shell, the squared minimum and the signature data -/

section Side

variable {R : CoRep n n'} {PF : PointFilter} {VO : VoronoiOracle} {O : SquareHNFOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The bank of `ShortestShellW`. -/
def gV (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') :
    Fin (CV.r + 180) → Fin (zone CV CH U + 48) := Fin.castLE (by unfold zone; omega)
/-- The bank of `SpanBasisW`. -/
def gH (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') :
    Fin (CH.r + 170) → Fin (zone CV CH U + 48) := Fin.castLE (by unfold zone; omega)
/-- The bank of `QuotientW` (`ProjBasisW`). -/
def gQ (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') :
    Fin (CH.r + 200) → Fin (zone CV CH U + 48) := Fin.castLE (by unfold zone; omega)
/-- The bank of `RatCmp`. -/
def gR (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') :
    Fin 77 → Fin (zone CV CH U + 48) := Fin.castLE (by unfold zone; omega)
/-- The bank of the backward pass. -/
def gU (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') :
    Fin U.r → Fin (zone CV CH U + 48) := Fin.castLE (by unfold zone; omega)

theorem gV_injective (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (U : UnwindCode R PF VO G G') : (gV CV CH U).Injective := Fin.castLE_injective _
theorem gH_injective (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (U : UnwindCode R PF VO G G') : (gH CV CH U).Injective := Fin.castLE_injective _
theorem gQ_injective (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (U : UnwindCode R PF VO G G') : (gQ CV CH U).Injective := Fin.castLE_injective _
theorem gR_injective (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (U : UnwindCode R PF VO G G') : (gR CV CH U).Injective := Fin.castLE_injective _
theorem gU_injective (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (U : UnwindCode R PF VO G G') : (gU CV CH U).Injective := Fin.castLE_injective _

/-- The registers from `zone` on lie outside the bank of `ShortestShellW`. -/
theorem gV_ne (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G')
    (i : Fin (CV.r + 180)) {q : Fin (zone CV CH U + 48)} (hq : zone CV CH U ≤ (q : ℕ)) :
    gV CV CH U i ≠ q := fun h => by
  have h₁ : ((gV CV CH U i : Fin (zone CV CH U + 48)) : ℕ) = i := rfl
  have h₂ := i.2
  have h₃ : zone CV CH U = CV.r + CH.r + U.r + 200 := rfl
  rw [h] at h₁; omega
/-- The registers from `zone` on lie outside the bank of `SpanBasisW`. -/
theorem gH_ne (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G')
    (i : Fin (CH.r + 170)) {q : Fin (zone CV CH U + 48)} (hq : zone CV CH U ≤ (q : ℕ)) :
    gH CV CH U i ≠ q := fun h => by
  have h₁ : ((gH CV CH U i : Fin (zone CV CH U + 48)) : ℕ) = i := rfl
  have h₂ := i.2
  have h₃ : zone CV CH U = CV.r + CH.r + U.r + 200 := rfl
  rw [h] at h₁; omega
/-- The registers from `zone` on lie outside the bank of `QuotientW`. -/
theorem gQ_ne (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G')
    (i : Fin (CH.r + 200)) {q : Fin (zone CV CH U + 48)} (hq : zone CV CH U ≤ (q : ℕ)) :
    gQ CV CH U i ≠ q := fun h => by
  have h₁ : ((gQ CV CH U i : Fin (zone CV CH U + 48)) : ℕ) = i := rfl
  have h₂ := i.2
  have h₃ : zone CV CH U = CV.r + CH.r + U.r + 200 := rfl
  rw [h] at h₁; omega
/-- The registers from `zone` on lie outside the bank of `RatCmp`. -/
theorem gR_ne (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G')
    (i : Fin 77) {q : Fin (zone CV CH U + 48)} (hq : zone CV CH U ≤ (q : ℕ)) :
    gR CV CH U i ≠ q := fun h => by
  have h₁ : ((gR CV CH U i : Fin (zone CV CH U + 48)) : ℕ) = i := rfl
  have h₂ := i.2
  have h₃ : zone CV CH U = CV.r + CH.r + U.r + 200 := rfl
  rw [h] at h₁; omega
/-- The registers from `zone` on lie outside the bank of the backward pass. -/
theorem gU_ne (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G')
    (i : Fin U.r) {q : Fin (zone CV CH U + 48)} (hq : zone CV CH U ≤ (q : ℕ)) :
    gU CV CH U i ≠ q := fun h => by
  have h₁ : ((gU CV CH U i : Fin (zone CV CH U + 48)) : ℕ) = i := rfl
  have h₂ := i.2
  have h₃ : zone CV CH U = CV.r + CH.r + U.r + 200 := rfl
  rw [h] at h₁; omega

/-- The height bound used for one side `(M, L)`: the largest height of an entry of `M` or `L`. -/
def sideH {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (L : List (Vec m)) : ℕ := max (htMat M) (htPts L)

/-- The instruction bound (and allocation) of `side` on `(M, L)`: the shortest shell
(`ShortestShellW.time` and `alloc` at the height `sideH M L`) and the integral basis of the shell
(`SpanBasisW.time` and `alloc`). -/
def sideTime (CV : VoronoiCode VO) (CH : SquareHNFCode O) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ)
    (L : List (Vec m)) : ℕ :=
  ShortestShellW.time CV M L (sideH M L) + ShortestShellW.alloc CV M L (sideH M L) +
    SpanBasisW.time CH (shellOf VO M L) + SpanBasisW.alloc CH (shellOf VO M L) + 30

/-- **One side of a level**: the shortest shell `X = shellOf VO M L` and the squared minimum
`sqMinF VO M L` (`ShortestShellW`), the integral basis `spanBasis X` (`SpanBasisW`), and the
numbers of vectors of `X` and of `spanBasis X` (the last two entries of the signature `sigF`), for
the Gram matrix at `spg` and the basis at `spb`. -/
def side (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') :
    Code .standard (zone CV CH U + 48) :=
  .seq (.op (.copy (gV CV CH U (ShortestShellW.pg CV)) spg)) <|
  .seq (.op (.copy (gV CV CH U (ShortestShellW.pb CV)) spb)) <|
  .seq (.op (.copy (gV CV CH U (ShortestShellW.beta CV)) beta)) <|
  .seq (.op (.copy (gV CV CH U (ShortestShellW.half CV)) half)) <|
  .seq (.op (.copy (gV CV CH U (ShortestShellW.frontier CV)) frontier)) <|
  .seq ((ShortestShellW.program CV).rename (gV CV CH U)) <|
  .seq (.op (.copy sx (gV CV CH U (ShortestShellW.resS CV)))) <|
  .seq (.op (.copy sr (gV CV CH U (ShortestShellW.resQ CV)))) <|
  .seq (.op (.copy frontier (gV CV CH U (ShortestShellW.frontier CV)))) <|
  .seq (.op (.copy (gH CV CH U (SpanBasisW.pv CH)) sx)) <|
  .seq (.op (.copy (gH CV CH U (SpanBasisW.beta CH)) beta)) <|
  .seq (.op (.copy (gH CV CH U (SpanBasisW.half CH)) half)) <|
  .seq (.op (.copy (gH CV CH U (SpanBasisW.frontier CH)) frontier)) <|
  .seq ((SpanBasisW.program CH).rename (gH CV CH U)) <|
  .seq (.op (.copy ta (gH CV CH U (SpanBasisW.res CH)))) <|
  .seq (.op (.copy frontier (gH CV CH U (SpanBasisW.frontier CH)))) <|
  .seq (.op (.load sc sx)) <|
  .op (.load sd ta)

set_option maxHeartbeats 4000000 in
/-- **One side of a level on the word RAM.** For a positive definite Gram matrix `M` at `spg`
(`MatAt`) and a linearly independent list `L` at `spb` (`VecListAt`) below the frontier `f`, the
radix in `beta`, `w / 2` in `half`, and `f + sideTime CV CH M L` fitting a word, `side` leaves the
shell `shellOf VO M L` at `sx`, the squared minimum at `sr`, the number of shell vectors in `sc` and
the number of vectors of its integral basis in `sd`, within `sideTime CV CH M L` instructions and
cells. Memory below `f` and the registers from `zone` on other than the outputs, `ta` and the
frontier are unchanged. -/
theorem side_exec (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G')
    {w : ℕ} (hw : 2 ≤ w) (x : Data (zone CV CH U + 48)) {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ}
    {L : List (Vec m)} {f : ℕ} (hM : M.PosDef) (hL : LinearIndependent ℚ L.get)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs spg) M f) (hpb : VecListAt w x.mem (x.regs spb) L.get f)
    (hfit : Fits w (f + sideTime CV CH M L)) :
    ∃ y, ExecWithin w (side CV CH U) x y (sideTime CV CH M L) ∧
      VecListAt w y.mem (y.regs sx) (shellOf VO M L).get (y.regs frontier) ∧
      RatAt w y.mem (y.regs sr) (sqMinF VO M L) (y.regs frontier) ∧
      y.regs sc = (shellOf VO M L).length ∧
      y.regs sd = (spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle
        (shellOf VO M L)).length ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + sideTime CV CH M L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone CV CH U + 48), zone CV CH U ≤ (j : ℕ) → j ≠ sx → j ≠ sr → j ≠ sc →
        j ≠ sd → j ≠ ta → j ≠ frontier → y.regs j = x.regs j := by
  have hz : zone CV CH U = CV.r + CH.r + U.r + 200 := rfl
  have hGH : ∀ i j, ht (M i j) ≤ sideH M L := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have hLH : ∀ v ∈ L, ∀ j, ht (v j) ≤ sideH M L := htPts_le_iff.1 (le_max_right _ _)
  have hT : sideTime CV CH M L = ShortestShellW.time CV M L (sideH M L) +
      ShortestShellW.alloc CV M L (sideH M L) + SpanBasisW.time CH (shellOf VO M L) +
      SpanBasisW.alloc CH (shellOf VO M L) + 30 := rfl
  have v₁ : ((ShortestShellW.pg CV : Fin (CV.r + 180)) : ℕ) = CV.r + 160 := rfl
  have v₂ : ((ShortestShellW.pb CV : Fin (CV.r + 180)) : ℕ) = CV.r + 161 := rfl
  have v₃ : ((ShortestShellW.beta CV : Fin (CV.r + 180)) : ℕ) = CV.r + 162 := rfl
  have v₄ : ((ShortestShellW.half CV : Fin (CV.r + 180)) : ℕ) = CV.r + 163 := rfl
  have v₅ : ((ShortestShellW.frontier CV : Fin (CV.r + 180)) : ℕ) = CV.r + 164 := rfl
  have v₆ : ((ShortestShellW.resS CV : Fin (CV.r + 180)) : ℕ) = CV.r + 167 := rfl
  have v₇ : ((ShortestShellW.resQ CV : Fin (CV.r + 180)) : ℕ) = CV.r + 169 := rfl
  have u₁ : ((SpanBasisW.pv CH : Fin (CH.r + 170)) : ℕ) = CH.r + 150 := rfl
  have u₂ : ((SpanBasisW.beta CH : Fin (CH.r + 170)) : ℕ) = CH.r + 151 := rfl
  have u₃ : ((SpanBasisW.half CH : Fin (CH.r + 170)) : ℕ) = CH.r + 152 := rfl
  have u₄ : ((SpanBasisW.frontier CH : Fin (CH.r + 170)) : ℕ) = CH.r + 153 := rfl
  have u₅ : ((SpanBasisW.res CH : Fin (CH.r + 170)) : ℕ) = CH.r + 154 := rfl
  have hfits : ∀ v, v ≤ f + sideTime CV CH M L → Fits w v := fun v hv => hfit.of_le hv
  obtain ⟨PG, hPG⟩ : ∃ p, x.regs spg = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs spb = p := ⟨_, rfl⟩
  rw [hPG] at hpg
  rw [hPB] at hpb
  unfold side
  wram_exec [hPG, hPB, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  -- 1. the shortest shell
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (gV CV CH U (ShortestShellW.pg CV)) = PG := by subst hx₁; wram_simp
  have a₂ : x₁.regs (gV CV CH U (ShortestShellW.pb CV)) = PB := by subst hx₁; wram_simp
  have a₃ : x₁.regs (gV CV CH U (ShortestShellW.beta CV)) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (gV CV CH U (ShortestShellW.half CV)) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (gV CV CH U (ShortestShellW.frontier CV)) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := gV_ne CV CH U (ShortestShellW.pg CV) hq
    have n₂ := gV_ne CV CH U (ShortestShellW.pb CV) hq
    have n₃ := gV_ne CV CH U (ShortestShellW.beta CV) hq
    have n₄ := gV_ne CV CH U (ShortestShellW.half CV) hq
    have n₅ := gV_ne CV CH U (ShortestShellW.frontier CV) hq
    subst hx₁; wram_simp
  wram_call (ShortestShellW.exec CV hw (x₁.comap (gV CV CH U)) hM hL hGH hLH a₃ a₄ a₅
    (by show MatAt w x₁.mem (x₁.regs (gV CV CH U (ShortestShellW.pg CV))) M f
        rw [a₁, em₁]; exact hpg)
    (by show VecListAt w x₁.mem (x₁.regs (gV CV CH U (ShortestShellW.pb CV))) L.get f
        rw [a₂, em₁]; exact hpb)
    (hfits _ (by rw [hT]; omega)))
    renamed (gV_injective CV CH U) with y₁ ⟨⟨-, hS₁, hQ₁, hF0₁, hF₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨PS, hPS⟩ : ∃ p, y₁.regs (gV CV CH U (ShortestShellW.resS CV)) = p := ⟨_, rfl⟩
  obtain ⟨PQ, hPQ⟩ : ∃ p, y₁.regs (gV CV CH U (ShortestShellW.resQ CV)) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (gV CV CH U (ShortestShellW.frontier CV)) = F := ⟨_, rfl⟩
  rw [hPS, hF₁r] at hS₁
  rw [hPQ, hF₁r] at hQ₁
  rw [hF₁r] at hF0₁ hF₁
  have hfr₁ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => gV_ne CV CH U j hq).trans (g₁ q hq)
  have k₁beta : y₁.regs beta = radix w := by
    rw [hfr₁ _ (by simp [hz])]; exact hbeta
  have k₁half : y₁.regs half = w / 2 := by
    rw [hfr₁ _ (by simp [hz])]; exact hhalf
  have hmx₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  wram_exec [hPS, hPQ, hF₁r, k₁beta, k₁half]
  refine WP.name fun x₂ hx₂ => ?_
  -- 2. the integral basis of the shell
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (gH CV CH U (SpanBasisW.pv CH)) = PS := by subst hx₂; wram_simp
  have b₂ : x₂.regs (gH CV CH U (SpanBasisW.beta CH)) = radix w := by subst hx₂; wram_simp
  have b₃ : x₂.regs (gH CV CH U (SpanBasisW.half CH)) = w / 2 := by subst hx₂; wram_simp
  have b₄ : x₂.regs (gH CV CH U (SpanBasisW.frontier CH)) = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → q ≠ sx → q ≠ sr →
      q ≠ frontier → x₂.regs q = y₁.regs q := by
    intro q hq e₁ e₂ e₃
    have n₁ := gH_ne CV CH U (SpanBasisW.pv CH) hq
    have n₂ := gH_ne CV CH U (SpanBasisW.beta CH) hq
    have n₃ := gH_ne CV CH U (SpanBasisW.half CH) hq
    have n₄ := gH_ne CV CH U (SpanBasisW.frontier CH) hq
    subst hx₂; wram_simp
  have e_sx : x₂.regs sx = PS := by subst hx₂; wram_simp
  have e_sr : x₂.regs sr = PQ := by subst hx₂; wram_simp
  wram_call (SpanBasisW.exec CH hw (x₂.comap (gH CV CH U)) b₂ b₃ b₄
    (by show VecListAt w x₂.mem (x₂.regs (gH CV CH U (SpanBasisW.pv CH))) _ F₁
        rw [b₁, em₂]; exact hS₁)
    (hfits _ (by rw [hT]; omega)))
    renamed (gH_injective CV CH U) with y₂ ⟨⟨hSB₂, -, -, hF0₂, hF₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨PT, hPT⟩ : ∃ p, y₂.regs (gH CV CH U (SpanBasisW.res CH)) = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂r⟩ : ∃ F, y₂.regs (gH CV CH U (SpanBasisW.frontier CH)) = F := ⟨_, rfl⟩
  rw [hPT, hF₂r] at hSB₂
  rw [hF₂r] at hF0₂ hF₂
  have hfr₂ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q fun j => gH_ne CV CH U j hq
  have k₂sx : y₂.regs sx = PS := by rw [hfr₂ _ (by simp [hz]), e_sx]
  have k₂sr : y₂.regs sr = PQ := by rw [hfr₂ _ (by simp [hz]), e_sr]
  have hm₂₁ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have hS₂ : VecListAt w y₂.mem PS (shellOf VO M L).get F₂ :=
    Proj.vecListAt_mono (hS₁.mono_mem hm₂₁) hF0₂
  have hQ₂ : RatAt w y₂.mem PQ (sqMinF VO M L) F₂ := (hQ₁.mono_mem hm₂₁).mono hF0₂
  have hcnt : y₂.mem PS = (shellOf VO M L).length := hS₂.2.1
  have hdim : y₂.mem PT = (spanBasis (SquareHNFOracle.toHNFOracle O).toHermiteOracle
      (shellOf VO M L)).length := hSB₂.2.1
  wram_exec [hPT, hF₂r, k₂sx, hcnt, hdim]
  refine ⟨?_, ?_, by wram_simp, by wram_simp, by wram_simp; omega,
    by wram_simp; rw [hT]; omega, fun a ha => ?_, fun j hj e₁ e₂ e₃ e₄ e₅ e₆ => ?_⟩
  · wram_simp; rw [k₂sx]; exact hS₂
  · wram_simp; rw [k₂sr]; exact hQ₂
  · wram_simp; rw [hm₂₁ a (by omega), hmx₁ a ha]
  · wram_simp
    rw [hfr₂ j hj, g₂ j hj e₁ e₂ e₆, hfr₁ j hj]

end Side

/-! ### The signature test -/

/-- **The signature test** (Algorithm 1.1, line 7) on the data of both sides: with the comparison
`ρ ? ρ'` in `l1` (`1` for equality), the numbers of shell vectors in `c1`, `c2` and the ranks of
the shell spans in `d1`, `d2`, write the shell request (`callRec`) if the signatures agree and the
rejection (`reject`) otherwise. -/
def sigBranch {z : ℕ} : Code .standard (z + 48) := ram[
  if l1 = cOne then [ if c1 = c2 then [ if d1 = d2 then [ ⟪callRec⟫ ] else [ ⟪reject⟫ ] ]
    else [ ⟪reject⟫ ] ] else [ ⟪reject⟫ ] ]

/-- The signatures agree exactly when the squared minima, the numbers of shell vectors and the
ranks of the shell spans agree. -/
theorem sigF_eq_iff (HO : HermiteOracle) (VO : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (B : List (Vec n)) (B' : List (Vec n')) :
    sigF HO VO G B = sigF HO VO G' B' ↔ sqMinF VO G B = sqMinF VO G' B' ∧
      (shellOf VO G B).length = (shellOf VO G' B').length ∧
      (spanBasis HO (shellOf VO G B)).length = (spanBasis HO (shellOf VO G' B')).length := by
  simp only [sigF, Prod.mk.injEq]

/-- The comparison value is `1` exactly for equal rationals. -/
theorem cmpVal_eq_one_iff (q q' : ℚ) :
    (if q < q' then 0 else if q = q' then 1 else 2) = 1 ↔ q = q' := by
  by_cases h : q = q'
  · subst h; simp
  · by_cases h' : q < q'
    · simp [h, h']
    · simp [h, h']

/-- **The signature test on the word RAM.** With the data of both sides of a level in the
registers (bases `B`, `B'`, finished levels `acc`, shells and squared minima below the frontier
`F`, the comparison in `l1`, the counts in `c1`, `c2`, `d1`, `d2`), the block `D` in `dd` and the
fuel `k + 1` in `kk`, `sigBranch` writes the outcome of `latticeCoAdvance` at a level with two
nonempty bases: the shell request with the suspended state `⟨D, k, B, B', acc⟩` if the signatures
agree, and `done none` otherwise. -/
theorem sigBranch_exec {HO : HermiteOracle} {VO : VoronoiOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {R : CoRep n n'} (hR : Compat R HO VO G G') {w z : ℕ}
    (x : Data (z + 48)) {F D k : ℕ} {B : List (Vec n)} {B' : List (Vec n')}
    {acc : List (CosetF n n' × List (Vec n) × List (Vec n'))}
    (hF : x.regs frontier = F) (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1)
    (h2 : x.regs cTwo = 2) (hD : x.regs dd = D) (hk : x.regs kk = k + 1) (hkF : k < F)
    (hpb1 : VecListAt w x.mem (x.regs pb1) B.get F)
    (hpb2 : VecListAt w x.mem (x.regs pb2) B'.get F)
    (hacc : AccAt w x.mem (x.regs pacc) acc F)
    (hpx1 : VecListAt w x.mem (x.regs px1) (shellOf VO G B).get F)
    (hpr1 : RatAt w x.mem (x.regs pr1) (sqMinF VO G B) F)
    (hpx2 : VecListAt w x.mem (x.regs px2) (shellOf VO G' B').get F)
    (hpr2 : RatAt w x.mem (x.regs pr2) (sqMinF VO G' B') F)
    (hc1 : x.regs c1 = (shellOf VO G B).length) (hc2 : x.regs c2 = (shellOf VO G' B').length)
    (hd1 : x.regs d1 = (spanBasis HO (shellOf VO G B)).length)
    (hd2 : x.regs d2 = (spanBasis HO (shellOf VO G' B')).length)
    (hl1 : x.regs l1 = if sqMinF VO G B < sqMinF VO G' B' then 0
      else if sqMinF VO G B = sqMinF VO G' B' then 1 else 2)
    (hiB : LinearIndependent ℚ B.get) (hiB' : LinearIndependent ℚ B'.get) (hne : B ≠ [])
    (hne' : B' ≠ []) (hlB : B.length ≤ D) (hlB' : B'.length ≤ D) (hfit : Fits w (F + 16)) :
    ∃ y, ExecWithin w sigBranch x y 50 ∧
      YieldAt R (stateRep VO G G') w y.mem (y.regs res)
        (if sigF HO VO G B = sigF HO VO G' B' then
          .call (.shell D (shellOf VO G B) (sqMinF VO G B) (shellOf VO G' B') (sqMinF VO G' B'))
            ⟨D, k, B, B', acc⟩
        else .done none) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + 16 ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 48), j ≠ ta → j ≠ tb → j ≠ tc → j ≠ res → j ≠ frontier →
        y.regs j = x.regs j := by
  have hfit4 : Fits w (F + 4) := hfit.of_le (by omega)
  by_cases hsig : sigF HO VO G B = sigF HO VO G' B'
  · obtain ⟨hq, hc, hd⟩ := (sigF_eq_iff HO VO G G' B B').1 hsig
    have hl : x.regs l1 = 1 := by rw [hl1]; exact (cmpVal_eq_one_iff _ _).2 hq
    rw [ite_eq_left hsig]
    unfold sigBranch
    wram_exec [hl, h1, hc1, hc2, hc, hd1, hd2, hd]
    wram_call (callRec_exec x hF h0 h1 hk hkF hfit) with y ⟨hres, hfr, hcells, hmem, hregs⟩
    refine ⟨by omega, ?_, by omega, by omega, hmem, hregs⟩
    rw [hres, hfr, hD] at *
    exact yieldAt_callRec hR (hD ▸ hcells) hmem hpb1 hpb2 hacc hpx1 hpr1 hpx2 hpr2 hiB hiB' hne
      hne' hlB hlB' hsig hkF
  · rw [ite_eq_right hsig]
    have fin : ∀ y : Data (z + 48), y.regs res = F → y.regs frontier = F + 4 → y.mem F = 1 →
        y.mem (F + 1) = F + 2 → y.mem (F + 2) = 0 →
        YieldAt R (stateRep VO G G') w y.mem (y.regs res) (.done none) (y.regs frontier) :=
      fun y hres hfr hm₀ hm₁ hm₂ => by
        rw [hres, hfr]; exact yieldAt_reject hR _ hm₀ hm₁ hm₂
    by_cases hq : sqMinF VO G B = sqMinF VO G' B'
    · have hl : x.regs l1 = 1 := by rw [hl1]; exact (cmpVal_eq_one_iff _ _).2 hq
      by_cases hc : (shellOf VO G B).length = (shellOf VO G' B').length
      · have hd : ¬(spanBasis HO (shellOf VO G B)).length =
            (spanBasis HO (shellOf VO G' B')).length :=
          fun hd => hsig ((sigF_eq_iff HO VO G G' B B').2 ⟨hq, hc, hd⟩)
        unfold sigBranch
        wram_exec [hl, h1, hc1, hc2, hc, hd1, hd2, hd]
        wram_call (reject_exec x hF h0 h1 h2 hfit4) with y ⟨hres, hfr, hm₀, hm₁, hm₂, hmem, hregs⟩
        exact ⟨by omega, fin y hres hfr hm₀ hm₁ hm₂, by omega, by omega, hmem,
          fun j a₁ a₂ _ a₄ a₅ => hregs j a₁ a₂ a₄ a₅⟩
      · unfold sigBranch
        wram_exec [hl, h1, hc1, hc2, hc]
        wram_call (reject_exec x hF h0 h1 h2 hfit4) with y ⟨hres, hfr, hm₀, hm₁, hm₂, hmem, hregs⟩
        exact ⟨by omega, fin y hres hfr hm₀ hm₁ hm₂, by omega, by omega, hmem,
          fun j a₁ a₂ _ a₄ a₅ => hregs j a₁ a₂ a₄ a₅⟩
    · have hl : x.regs l1 ≠ 1 := by rw [hl1]; exact fun h => hq ((cmpVal_eq_one_iff _ _).1 h)
      unfold sigBranch
      wram_exec [hl, h1]
      wram_call (reject_exec x hF h0 h1 h2 hfit4) with y ⟨hres, hfr, hm₀, hm₁, hm₂, hmem, hregs⟩
      exact ⟨by omega, fin y hres hfr hm₀ hm₁ hm₂, by omega, by omega, hmem,
        fun j a₁ a₂ _ a₄ a₅ => hregs j a₁ a₂ a₄ a₅⟩

/-! ### A level of the chain -/

/-- The Hermite oracle derived from the cited [KB79] oracle `O` (the oracle of `SpanBasisW` and
`QuotientW`). -/
abbrev hermiteOf (O : SquareHNFOracle) : HermiteOracle :=
  (SquareHNFOracle.toHNFOracle O).toHermiteOracle

/-- The instruction bound (and allocation) of the comparison of two rationals: `RatCmp` at the bit
lengths. -/
def cmpCost (q q' : ℚ) : ℕ :=
  RatCmp.time (ratBits q + ratBits q') + RatCmp.alloc (ratBits q + ratBits q')

section Level

variable {R : CoRep n n'} {PF : PointFilter} {VO : VoronoiOracle} {O : SquareHNFOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The instruction bound (and allocation) of `levelData`. -/
def levelDataTime (CV : VoronoiCode VO) (CH : SquareHNFCode O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (B : List (Vec n)) (B' : List (Vec n')) : ℕ :=
  sideTime CV CH G B + sideTime CV CH G' B' + cmpCost (sqMinF VO G B) (sqMinF VO G' B') + 30

/-- **The data of a level**: `side` on `(G, B)` (results in `px1`, `pr1`, `c1`, `d1`), `side` on
`(G', B')` (results in `px2`, `pr2`, `c2`, `d2`), and the comparison of the squared minima
(`RatCmp`, result in `l1`). -/
def levelData (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') :
    Code .standard (zone CV CH U + 48) :=
  .seq (.op (.copy spg pg1)) <| .seq (.op (.copy spb pb1)) <| .seq (side CV CH U) <|
  .seq (.op (.copy px1 sx)) <| .seq (.op (.copy pr1 sr)) <| .seq (.op (.copy c1 sc)) <|
  .seq (.op (.copy d1 sd)) <|
  .seq (.op (.copy spg pg2)) <| .seq (.op (.copy spb pb2)) <| .seq (side CV CH U) <|
  .seq (.op (.copy px2 sx)) <| .seq (.op (.copy pr2 sr)) <| .seq (.op (.copy c2 sc)) <|
  .seq (.op (.copy d2 sd)) <|
  .seq (.op (.copy (gR CV CH U RatArith.pa) pr1)) <|
  .seq (.op (.copy (gR CV CH U RatArith.pb) pr2)) <|
  .seq (.op (.copy (gR CV CH U RatArith.beta) beta)) <|
  .seq (.op (.copy (gR CV CH U RatArith.frontier) frontier)) <|
  .seq (RatCmp.program.rename (gR CV CH U)) <|
  .op (.copy l1 (gR CV CH U RatArith.ord))

set_option maxHeartbeats 8000000 in
/-- **The data of a level on the word RAM**: for positive definite `G`, `G'` at `pg1`, `pg2` and
linearly independent `B`, `B'` at `pb1`, `pb2`, below the frontier `f`, `levelData` leaves the
shells, squared minima and counts of both sides and the comparison of the squared minima in the
registers, within `levelDataTime` instructions and cells; memory below `f` is unchanged, and so are
the registers from `zone` on other than those written. -/
theorem levelData_exec (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (U : UnwindCode R PF VO G G') {w : ℕ} (hw : 2 ≤ w) (x : Data (zone CV CH U + 48)) {f : ℕ}
    {B : List (Vec n)} {B' : List (Vec n')} (hG : G.PosDef) (hG' : G'.PosDef)
    (hiB : LinearIndependent ℚ B.get) (hiB' : LinearIndependent ℚ B'.get)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg1 : MatAt w x.mem (x.regs pg1) G f) (hpg2 : MatAt w x.mem (x.regs pg2) G' f)
    (hpb1 : VecListAt w x.mem (x.regs pb1) B.get f)
    (hpb2 : VecListAt w x.mem (x.regs pb2) B'.get f)
    (hfit : Fits w (f + levelDataTime CV CH G G' B B')) :
    ∃ y, ExecWithin w (levelData CV CH U) x y (levelDataTime CV CH G G' B B') ∧
      VecListAt w y.mem (y.regs px1) (shellOf VO G B).get (y.regs frontier) ∧
      RatAt w y.mem (y.regs pr1) (sqMinF VO G B) (y.regs frontier) ∧
      VecListAt w y.mem (y.regs px2) (shellOf VO G' B').get (y.regs frontier) ∧
      RatAt w y.mem (y.regs pr2) (sqMinF VO G' B') (y.regs frontier) ∧
      y.regs c1 = (shellOf VO G B).length ∧ y.regs c2 = (shellOf VO G' B').length ∧
      y.regs d1 = (spanBasis (hermiteOf O) (shellOf VO G B)).length ∧
      y.regs d2 = (spanBasis (hermiteOf O) (shellOf VO G' B')).length ∧
      y.regs l1 = (if sqMinF VO G B < sqMinF VO G' B' then 0
        else if sqMinF VO G B = sqMinF VO G' B' then 1 else 2) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + levelDataTime CV CH G G' B B' ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone CV CH U + 48), zone CV CH U ≤ (j : ℕ) →
        j ∉ [spg, spb, sx, sr, sc, sd, ta, px1, pr1, c1, d1, px2, pr2, c2, d2, l1, frontier] →
        y.regs j = x.regs j := by
  have hz : zone CV CH U = CV.r + CH.r + U.r + 200 := rfl
  have r₁ : ((RatArith.pa : Fin 77) : ℕ) = 57 := rfl
  have r₂ : ((RatArith.pb : Fin 77) : ℕ) = 58 := rfl
  have r₃ : ((RatArith.beta : Fin 77) : ℕ) = 59 := rfl
  have r₄ : ((RatArith.frontier : Fin 77) : ℕ) = 61 := rfl
  have r₅ : ((RatArith.ord : Fin 77) : ℕ) = 64 := rfl
  have hT : levelDataTime CV CH G G' B B' = sideTime CV CH G B + sideTime CV CH G' B' +
      cmpCost (sqMinF VO G B) (sqMinF VO G' B') + 30 := rfl
  have hC : cmpCost (sqMinF VO G B) (sqMinF VO G' B') =
      RatCmp.time (ratBits (sqMinF VO G B) + ratBits (sqMinF VO G' B')) +
        RatCmp.alloc (ratBits (sqMinF VO G B) + ratBits (sqMinF VO G' B')) := rfl
  have hdl : ratDigits w (sqMinF VO G B) + ratDigits w (sqMinF VO G' B') ≤
      ratBits (sqMinF VO G B) + ratBits (sqMinF VO G' B') :=
    Nat.add_le_add (SectionsW.ratDigits_le_ratBits hw _) (SectionsW.ratDigits_le_ratBits hw _)
  have hcT := SelectW.cmp_time_le hdl
  have hcA : RatCmp.alloc (ratDigits w (sqMinF VO G B) + ratDigits w (sqMinF VO G' B')) ≤
      RatCmp.alloc (ratBits (sqMinF VO G B) + ratBits (sqMinF VO G' B')) := by
    unfold RatCmp.alloc; omega
  have hfits : ∀ v, v ≤ f + levelDataTime CV CH G G' B B' → Fits w v := fun v hv => hfit.of_le hv
  obtain ⟨PG1, hPG1⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨PG2, hPG2⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  obtain ⟨PB1, hPB1⟩ : ∃ p, x.regs pb1 = p := ⟨_, rfl⟩
  obtain ⟨PB2, hPB2⟩ : ∃ p, x.regs pb2 = p := ⟨_, rfl⟩
  rw [hPG1] at hpg1
  rw [hPG2] at hpg2
  rw [hPB1] at hpb1
  rw [hPB2] at hpb2
  unfold levelData
  wram_exec [hPG1, hPB1]
  refine WP.name fun x₁ hx₁ => ?_
  -- 1. the first side
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin (zone CV CH U + 48), q ≠ spg → q ≠ spb → x₁.regs q = x.regs q := by
    intro q e₁ e₂; subst hx₁; wram_simp
  have a₁ : x₁.regs spg = PG1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs spb = PB1 := by subst hx₁; wram_simp
  wram_call (side_exec CV CH U hw x₁ (M := G) (L := B) (f := f) hG hiB
    ((g₁ beta (by simp) (by simp)).trans hbeta)
    ((g₁ half (by simp) (by simp)).trans hhalf)
    ((g₁ frontier (by simp) (by simp)).trans hf)
    (by rw [a₁, em₁]; exact hpg1) (by rw [a₂, em₁]; exact hpb1)
    (hfits _ (by rw [hT]; omega))) with y₁ ⟨hS₁, hQ₁, hc₁, hd₁, hF0₁, hF₁, hm₁, hfr₁⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨PS1, hPS1⟩ : ∃ p, y₁.regs sx = p := ⟨_, rfl⟩
  obtain ⟨PQ1, hPQ1⟩ : ∃ p, y₁.regs sr = p := ⟨_, rfl⟩
  rw [hF₁r, hPS1] at hS₁
  rw [hF₁r, hPQ1] at hQ₁
  rw [hF₁r] at hF0₁ hF₁
  have k₁ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → q ≠ spg → q ≠ spb →
      q ≠ sx → q ≠ sr → q ≠ sc → q ≠ sd → q ≠ ta → q ≠ frontier → y₁.regs q = x.regs q :=
    fun q hq e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ => (hfr₁ q hq e₃ e₄ e₅ e₆ e₇ e₈).trans (g₁ q e₁ e₂)
  have k₁pg2 : y₁.regs pg2 = PG2 := by
    rw [k₁ pg2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]; exact hPG2
  have k₁pb2 : y₁.regs pb2 = PB2 := by
    rw [k₁ pb2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]; exact hPB2
  have k₁beta : y₁.regs beta = radix w := by
    rw [k₁ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]; exact hbeta
  have k₁half : y₁.regs half = w / 2 := by
    rw [k₁ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp)]; exact hhalf
  have hmx₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
  wram_exec [hPS1, hPQ1, hc₁, hd₁, k₁pg2, k₁pb2]
  refine WP.name fun x₂ hx₂ => ?_
  -- 2. the second side
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ q : Fin (zone CV CH U + 48), q ≠ spg → q ≠ spb → q ≠ px1 → q ≠ pr1 → q ≠ c1 →
      q ≠ d1 → x₂.regs q = y₁.regs q := by
    intro q e₁ e₂ e₃ e₄ e₅ e₆; subst hx₂; wram_simp
  have b₁ : x₂.regs spg = PG2 := by subst hx₂; wram_simp
  have b₂ : x₂.regs spb = PB2 := by subst hx₂; wram_simp
  have b₃ : x₂.regs px1 = PS1 := by subst hx₂; wram_simp
  have b₄ : x₂.regs pr1 = PQ1 := by subst hx₂; wram_simp
  have b₅ : x₂.regs c1 = (shellOf VO G B).length := by subst hx₂; wram_simp
  have b₆ : x₂.regs d1 = (spanBasis (hermiteOf O) (shellOf VO G B)).length := by
    subst hx₂; wram_simp
  have hG'₂ : MatAt w x₂.mem PG2 G' F₁ := by
    rw [em₂]; exact RatVec.matAt_mono (hpg2.mono_mem fun a ha => hmx₁ a ha) hF0₁
  have hB'₂ : VecListAt w x₂.mem PB2 B'.get F₁ := by
    rw [em₂]; exact Proj.vecListAt_mono (hpb2.mono_mem fun a ha => hmx₁ a ha) hF0₁
  wram_call (side_exec CV CH U hw x₂ (M := G') (L := B') (f := F₁) hG' hiB'
    ((g₂ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans k₁beta)
    ((g₂ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans k₁half)
    ((g₂ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).trans hF₁r)
    (by rw [b₁]; exact hG'₂) (by rw [b₂]; exact hB'₂)
    (hfits _ (by rw [hT]; omega))) with y₂ ⟨hS₂, hQ₂, hc₂, hd₂, hF0₂, hF₂, hm₂, hfr₂⟩
  obtain ⟨F₂, hF₂r⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨PS2, hPS2⟩ : ∃ p, y₂.regs sx = p := ⟨_, rfl⟩
  obtain ⟨PQ2, hPQ2⟩ : ∃ p, y₂.regs sr = p := ⟨_, rfl⟩
  rw [hF₂r, hPS2] at hS₂
  rw [hF₂r, hPQ2] at hQ₂
  rw [hF₂r] at hF0₂ hF₂
  have k₂ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → q ≠ sx → q ≠ sr → q ≠ sc →
      q ≠ sd → q ≠ ta → q ≠ frontier → y₂.regs q = x₂.regs q :=
    fun q hq e₃ e₄ e₅ e₆ e₇ e₈ => hfr₂ q hq e₃ e₄ e₅ e₆ e₇ e₈
  have k₂px1 : y₂.regs px1 = PS1 := by
    rw [k₂ px1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), b₃]
  have k₂pr1 : y₂.regs pr1 = PQ1 := by
    rw [k₂ pr1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), b₄]
  have k₂c1 : y₂.regs c1 = (shellOf VO G B).length := by
    rw [k₂ c1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), b₅]
  have k₂d1 : y₂.regs d1 = (spanBasis (hermiteOf O) (shellOf VO G B)).length := by
    rw [k₂ d1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), b₆]
  have k₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      g₂ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), k₁beta]
  have hm₂₁ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hm₂ a ha, em₂]
  have hS₁₂ : VecListAt w y₂.mem PS1 (shellOf VO G B).get F₂ :=
    Proj.vecListAt_mono (hS₁.mono_mem hm₂₁) hF0₂
  have hQ₁₂ : RatAt w y₂.mem PQ1 (sqMinF VO G B) F₂ := (hQ₁.mono_mem hm₂₁).mono hF0₂
  wram_exec [hPS2, hPQ2, hc₂, hd₂, k₂pr1, k₂beta, hF₂r]
  refine WP.name fun x₃ hx₃ => ?_
  -- 3. the comparison of the squared minima
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₁ : x₃.regs (gR CV CH U RatArith.pa) = PQ1 := by subst hx₃; wram_simp
  have c₂ : x₃.regs (gR CV CH U RatArith.pb) = PQ2 := by subst hx₃; wram_simp
  have c₃ : x₃.regs (gR CV CH U RatArith.beta) = radix w := by subst hx₃; wram_simp
  have c₄ : x₃.regs (gR CV CH U RatArith.frontier) = F₂ := by subst hx₃; wram_simp
  have g₃ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → x₃.regs q =
      (((((y₂.set px2 PS2).set pr2 PQ2).set c2 (shellOf VO G' B').length).set d2
        (spanBasis (hermiteOf O) (shellOf VO G' B')).length)).regs q := by
    intro q hq
    have n₁ := gR_ne CV CH U RatArith.pa hq
    have n₂ := gR_ne CV CH U RatArith.pb hq
    have n₃ := gR_ne CV CH U RatArith.beta hq
    have n₄ := gR_ne CV CH U RatArith.frontier hq
    subst hx₃; wram_simp
  wram_call (RatCmp.exec hw (x₃.comap (gR CV CH U)) c₃ c₄
    (by show RatAt w x₃.mem (x₃.regs (gR CV CH U RatArith.pa)) _ F₂
        rw [c₁, em₃]; exact hQ₁₂)
    (by show RatAt w x₃.mem (x₃.regs (gR CV CH U RatArith.pb)) _ F₂
        rw [c₂, em₃]; exact hQ₂)
    (hfits _ (by rw [hT, hC]; omega)))
    renamed (gR_injective CV CH U) with y₃ ⟨⟨hord, -, hm₃, -, -, -⟩, hout₃⟩
  have hfr₃ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q fun j => gR_ne CV CH U j hq
  have hm₃₂ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hm₃ a ha, em₃]
  have ekk : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → q ≠ px2 → q ≠ pr2 →
      q ≠ c2 → q ≠ d2 → y₃.regs q = y₂.regs q := by
    intro q hq e₁ e₂ e₃ e₄
    rw [hfr₃ q hq, g₃ q hq]; wram_simp
  wram_exec [hord]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun j hj hn => ?_⟩
  · wram_simp
    rw [ekk px1 (by simp) (by simp) (by simp) (by simp) (by simp), k₂px1,
      ekk frontier (by simp) (by simp) (by simp) (by simp) (by simp), hF₂r]
    exact Proj.vecListAt_mono (hS₁₂.mono_mem hm₃₂) le_rfl
  · wram_simp
    rw [ekk pr1 (by simp) (by simp) (by simp) (by simp) (by simp), k₂pr1,
      ekk frontier (by simp) (by simp) (by simp) (by simp) (by simp), hF₂r]
    exact hQ₁₂.mono_mem hm₃₂
  · wram_simp
    rw [hfr₃ px2 (by simp [hz]), g₃ px2 (by simp [hz]),
      ekk frontier (by simp) (by simp) (by simp) (by simp) (by simp), hF₂r]
    wram_simp
    exact Proj.vecListAt_mono (hS₂.mono_mem hm₃₂) le_rfl
  · wram_simp
    rw [hfr₃ pr2 (by simp [hz]), g₃ pr2 (by simp [hz]),
      ekk frontier (by simp) (by simp) (by simp) (by simp) (by simp), hF₂r]
    wram_simp
    exact hQ₂.mono_mem hm₃₂
  · wram_simp
    rw [ekk c1 (by simp) (by simp) (by simp) (by simp) (by simp), k₂c1]
  · wram_simp
    rw [hfr₃ c2 (by simp [hz]), g₃ c2 (by simp [hz])]
    wram_simp
  · wram_simp
    rw [ekk d1 (by simp) (by simp) (by simp) (by simp) (by simp), k₂d1]
  · wram_simp
    rw [hfr₃ d2 (by simp [hz]), g₃ d2 (by simp [hz])]
    wram_simp
  · wram_simp
  · wram_simp
    rw [ekk frontier (by simp) (by simp) (by simp) (by simp) (by simp), hF₂r]
    omega
  · wram_simp
    rw [ekk frontier (by simp) (by simp) (by simp) (by simp) (by simp), hF₂r, hT]
    omega
  · wram_simp
    rw [hm₃₂ a (by omega), hm₂₁ a (by omega), hmx₁ a ha]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅, e₁₆, e₁₇⟩ := hn
    wram_simp
    rw [ekk j hj e₁₂ e₁₃ e₁₄ e₁₅, k₂ j hj e₃ e₄ e₅ e₆ e₇ e₁₇, g₂ j e₁ e₂ e₈ e₉ e₁₀ e₁₁,
      k₁ j hj e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₁₇]

/-- The instruction bound (and allocation) of `level`. -/
def levelTime (CV : VoronoiCode VO) (CH : SquareHNFCode O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (B : List (Vec n)) (B' : List (Vec n')) : ℕ :=
  levelDataTime CV CH G G' B B' + 70

/-- **A level of the chain with two nonempty bases** (Algorithm 1.1, lines 6–9): the data of the
level (`levelData`), then the signature test (`sigBranch`). -/
def level (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') :
    Code .standard (zone CV CH U + 48) :=
  .seq (levelData CV CH U) sigBranch

/-- `latticeCoAdvance` at a level with fuel and two nonempty bases is the signature test. -/
theorem latticeCoAdvance_succ_of_ne_nil (PF : PointFilter) (HO : HermiteOracle)
    (VO : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (D k : ℕ) (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) {B : List (Vec n)}
    {B' : List (Vec n')} (hne : B ≠ []) (hne' : B' ≠ []) :
    latticeCoAdvance PF HO VO G G' D acc (k + 1) B B' =
      if sigF HO VO G B = sigF HO VO G' B' then
        .call (.shell D (shellOf VO G B) (sqMinF VO G B) (shellOf VO G' B') (sqMinF VO G' B'))
          ⟨D, k, B, B', acc⟩
      else .done none := by
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨b', bs', rfl⟩ := List.exists_cons_of_ne_nil hne'
  rfl

set_option maxHeartbeats 4000000 in
/-- **A level on the word RAM**: for nonempty independent bases `B`, `B'` (of at most `D` vectors)
with the chain fuel `k + 1`, `level` writes the outcome `latticeCoAdvance … D acc (k + 1) B B'`,
within `levelTime` instructions and cells. -/
theorem level_exec {R : CoRep n n'} (hR : Compat R (hermiteOf O) VO G G') (CV : VoronoiCode VO)
    (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone CV CH U + 48)) {f D k : ℕ} {B : List (Vec n)} {B' : List (Vec n')}
    {acc : List (CosetF n n' × List (Vec n) × List (Vec n'))} (hG : G.PosDef) (hG' : G'.PosDef)
    (hiB : LinearIndependent ℚ B.get) (hiB' : LinearIndependent ℚ B'.get) (hne : B ≠ [])
    (hne' : B' ≠ []) (hlB : B.length ≤ D) (hlB' : B'.length ≤ D)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (hD : x.regs dd = D) (hk : x.regs kk = k + 1) (hkf : k < f)
    (hpg1 : MatAt w x.mem (x.regs pg1) G f) (hpg2 : MatAt w x.mem (x.regs pg2) G' f)
    (hpb1 : VecListAt w x.mem (x.regs pb1) B.get f)
    (hpb2 : VecListAt w x.mem (x.regs pb2) B'.get f)
    (hacc : AccAt w x.mem (x.regs pacc) acc f)
    (hfit : Fits w (f + levelTime CV CH G G' B B')) :
    ∃ y, ExecWithin w (level CV CH U) x y (levelTime CV CH G G' B B') ∧
      YieldAt R (stateRep VO G G') w y.mem (y.regs res)
        (latticeCoAdvance PF (hermiteOf O) VO G G' D acc (k + 1) B B') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + levelTime CV CH G G' B B' ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  have hz : zone CV CH U = CV.r + CH.r + U.r + 200 := rfl
  have hT : levelTime CV CH G G' B B' = levelDataTime CV CH G G' B B' + 70 := rfl
  unfold level
  wram_exec
  wram_call (levelData_exec CV CH U hw x hG hG' hiB hiB' hbeta hhalf hf hpg1 hpg2 hpb1 hpb2
    (hfit.of_le (by rw [hT]; omega)))
    with y₁ ⟨hX, hr, hX', hr', hc1, hc2, hd1, hd2, hl1, hF0, hF1, hm1, hfr1⟩
  have e : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) →
      q ∉ [spg, spb, sx, sr, sc, sd, ta, px1, pr1, c1, d1, px2, pr2, c2, d2, l1, frontier] →
      y₁.regs q = x.regs q := hfr1
  obtain ⟨F, hFr⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hX hr hX' hr' hF0 hF1
  have mv : ∀ {p r k' : ℕ} {V : Fin r → Fin k' → ℚ}, VecListAt w x.mem p V f →
      VecListAt w y₁.mem p V F := fun h =>
    Proj.vecListAt_mono (h.mono_mem fun a ha => hm1 a ha) hF0
  wram_call (sigBranch_exec hR y₁ (D := D) (k := k) (acc := acc) hFr
    ((e cZero (by simp [hz]) (by simp)).trans h0) ((e cOne (by simp [hz]) (by simp)).trans h1)
    ((e cTwo (by simp [hz]) (by simp)).trans h2) ((e dd (by simp [hz]) (by simp)).trans hD)
    ((e kk (by simp [hz]) (by simp)).trans hk) (by omega)
    (by rw [e pb1 (by simp [hz]) (by simp)]; exact mv hpb1)
    (by rw [e pb2 (by simp [hz]) (by simp)]; exact mv hpb2)
    (by rw [e pacc (by simp [hz]) (by simp)]
        exact (hacc.mono_mem fun a ha => hm1 a ha).mono hF0)
    hX hr hX' hr' hc1 hc2 hd1 hd2 hl1 hiB hiB' hne hne' hlB hlB'
    (hfit.of_le (by rw [hT]; omega)))
    with y₂ ⟨hY, hF0', hF1', hm2, hfr2⟩
  refine ⟨by omega, ?_, by omega, by omega, fun a ha => by rw [hm2 a (by omega), hm1 a ha], ?_,
    ?_, ?_⟩
  · rw [latticeCoAdvance_succ_of_ne_nil PF (hermiteOf O) VO G G' D k acc hne hne']
    exact hY
  · rw [hfr2 env (by simp) (by simp) (by simp) (by simp) (by simp),
      e env (by simp [hz]) (by simp)]
  · rw [hfr2 beta (by simp) (by simp) (by simp) (by simp) (by simp),
      e beta (by simp [hz]) (by simp)]
  · rw [hfr2 half (by simp) (by simp) (by simp) (by simp) (by simp),
      e half (by simp [hz]) (by simp)]

/-! ### The end of the chain and the forward pass from one level -/

/-- The register roles of the backward-pass code are distinct. -/
theorem UnwindCode.roles_ne {R : CoRep n n'} (U : UnwindCode R PF VO G G') :
    U.pa ≠ U.env ∧ U.pa ≠ U.beta ∧ U.pa ≠ U.half ∧ U.pa ≠ U.frontier ∧ U.pa ≠ U.res ∧
    U.env ≠ U.beta ∧ U.env ≠ U.half ∧ U.env ≠ U.frontier ∧ U.env ≠ U.res ∧
    U.beta ≠ U.half ∧ U.beta ≠ U.frontier ∧ U.beta ≠ U.res ∧ U.half ≠ U.frontier ∧
    U.half ≠ U.res ∧ U.frontier ≠ U.res := by
  have h := U.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- **The end of the chain** (Algorithm 1.1, lines 15–19): the backward pass `U.code` on the
finished levels at `pacc`, then the outcome record `[1, →a]` (`doneRec`). -/
def unwindStep (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') :
    Code .standard (zone CV CH U + 48) :=
  .seq (.op (.copy (gU CV CH U U.pa) pacc)) <|
  .seq (.op (.copy (gU CV CH U U.env) env)) <|
  .seq (.op (.copy (gU CV CH U U.beta) beta)) <|
  .seq (.op (.copy (gU CV CH U U.half) half)) <|
  .seq (.op (.copy (gU CV CH U U.frontier) frontier)) <|
  .seq (U.code.rename (gU CV CH U)) <|
  .seq (.op (.copy ans (gU CV CH U U.res))) <|
  .seq (.op (.copy frontier (gU CV CH U U.frontier))) <|
  doneRec

set_option maxHeartbeats 2000000 in
/-- **The end of the chain on the word RAM**: `unwindStep` writes the outcome
`done (latticeCoUnwind PF VO G G' acc (some (zeroRankCosetF n n')))` for the finished levels `acc`
at `pacc`, within `U.time w acc + 20` instructions and `U.time w acc + 2` cells. -/
theorem unwindStep_exec {R : CoRep n n'} (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (U : UnwindCode R PF VO G G') {w : ℕ} (hw : 2 ≤ w) (x : Data (zone CV CH U + 48)) {f : ℕ}
    {acc : List (CosetF n n' × List (Vec n) × List (Vec n'))} {σ : Type} (S : MemRep σ)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (h1 : x.regs cOne = 1) (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hacc : AccAt w x.mem (x.regs pacc) acc f) (hfit : Fits w (f + U.time w acc + 2)) :
    ∃ y, ExecWithin w (unwindStep CV CH U) x y (U.time w acc + 20) ∧
      YieldAt R S w y.mem (y.regs res)
        (.done (latticeCoUnwind PF VO G G' acc (some (zeroRankCosetF n n')))) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + U.time w acc + 2 ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  have hz : zone CV CH U = CV.r + CH.r + U.r + 200 := rfl
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅⟩ := U.roles_ne
  have hinj := gU_injective CV CH U
  have o₁ : ∀ i, gU CV CH U i ≠ pacc := fun i => gU_ne CV CH U i (by simp [hz])
  have o₂ : ∀ i, gU CV CH U i ≠ env := fun i => gU_ne CV CH U i (by simp [hz])
  have o₃ : ∀ i, gU CV CH U i ≠ beta := fun i => gU_ne CV CH U i (by simp [hz])
  have o₄ : ∀ i, gU CV CH U i ≠ half := fun i => gU_ne CV CH U i (by simp [hz])
  have o₅ : ∀ i, gU CV CH U i ≠ frontier := fun i => gU_ne CV CH U i (by simp [hz])
  have o₆ : ∀ i, gU CV CH U i ≠ ans := fun i => gU_ne CV CH U i (by simp [hz])
  have o₇ : ∀ i, gU CV CH U i ≠ cOne := fun i => gU_ne CV CH U i (by simp [hz])
  have o₈ : ∀ i, gU CV CH U i ≠ res := fun i => gU_ne CV CH U i (by simp [hz])
  have o₉ : ∀ i, gU CV CH U i ≠ ta := fun i => gU_ne CV CH U i (by simp [hz])
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pacc = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPA] at hacc
  rw [hPE] at henv
  unfold unwindStep
  wram_exec [hPA, hPE, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (gU CV CH U U.pa) = PA := by subst hx₁; wram_simp
  have a₂ : x₁.regs (gU CV CH U U.env) = PE := by subst hx₁; wram_simp
  have a₃ : x₁.regs (gU CV CH U U.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (gU CV CH U U.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (gU CV CH U U.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := gU_ne CV CH U U.pa hq
    have m₂ := gU_ne CV CH U U.env hq
    have m₃ := gU_ne CV CH U U.beta hq
    have m₄ := gU_ne CV CH U U.half hq
    have m₅ := gU_ne CV CH U U.frontier hq
    subst hx₁; wram_simp
  wram_call ((U.exec (x₁.comap (gU CV CH U)) (acc := acc) hw a₃ a₄ a₅
    (by show R.EnvAt.At w x₁.mem (x₁.regs (gU CV CH U U.env)) () f
        rw [a₂, em₁]; exact henv)
    (by show AccAt w x₁.mem (x₁.regs (gU CV CH U U.pa)) acc f
        rw [a₁, em₁]; exact hacc)
    (hfit.of_le (by omega))).rename (gU_injective CV CH U))
    with y₁ ⟨hans, hF0, hF1, hm1, -, hout⟩
  obtain ⟨A, hA⟩ : ∃ p, y₁.regs (gU CV CH U U.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (gU CV CH U U.frontier) = F := ⟨_, rfl⟩
  have hans' : R.AnsAt.At w y₁.mem A
      (latticeCoUnwind PF VO G G' acc (some (zeroRankCosetF n n'))) F₁ := by
    rw [← hA, ← hF₁r]; exact hans
  rw [hF₁r] at hF0 hF1
  have hfr₁ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout q fun j => gU_ne CV CH U j hq).trans (g₁ q hq)
  have k₁one : y₁.regs cOne = 1 := by rw [hfr₁ _ (by simp [hz])]; exact h1
  wram_exec [hA, hF₁r]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (doneRec_exec x₂ (F := F₁) (by subst hx₂; wram_simp) (by subst hx₂; wram_simp [k₁one])
    (hfit.of_le (by omega))) with y₂ ⟨hres, hfr, hc0, hc1, hmem, hregs⟩
  have hc1' : y₂.mem (F₁ + 1) = A := by rw [hc1]; subst hx₂; wram_simp
  refine ⟨by omega, ?_, by omega, by omega, fun a ha => ?_, ?_, ?_, ?_⟩
  · rw [hres, hfr]
    refine yieldAt_doneRec S hc0 hc1' ?_
    exact R.AnsAt.mono (R.AnsAt.mono_mem hans' fun a ha => by rw [hmem a ha, em₂]) (by omega)
  · rw [hmem a (by omega), em₂, hm1 a ha, em₁]
  · rw [hregs env (by simp) (by simp) (by simp)]; subst hx₂; wram_simp
    exact hfr₁ env (by simp [hz])
  · rw [hregs beta (by simp) (by simp) (by simp)]; subst hx₂; wram_simp
    exact hfr₁ beta (by simp [hz])
  · rw [hregs half (by simp) (by simp) (by simp)]; subst hx₂; wram_simp
    exact hfr₁ half (by simp [hz])

/-- The instruction bound (and allocation) of `advance`: the backward pass, or a level. -/
def advanceTime (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G')
    (w : ℕ) (acc : List (CosetF n n' × List (Vec n) × List (Vec n'))) (B : List (Vec n))
    (B' : List (Vec n')) : ℕ :=
  U.time w acc + levelTime CV CH G G' B B' + 40

/-- **The forward pass from one level** (`latticeCoAdvance`, Algorithm 1.1, lines 4–14): with no
fuel or two empty bases, the backward pass (`unwindStep`); with exactly one empty basis, the
rejection; otherwise a level (`level`). -/
def advance (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') :
    Code .standard (zone CV CH U + 48) := ram[
  if kk = cZero then [ ⟪unwindStep CV CH U⟫ ] else [
    l1 ← *pb1; l2 ← *pb2;
    if l1 = cZero then [ if l2 = cZero then [ ⟪unwindStep CV CH U⟫ ] else [ ⟪reject⟫ ] ]
    else [ if l2 = cZero then [ ⟪reject⟫ ] else [ ⟪level CV CH U⟫ ] ] ] ]

set_option maxHeartbeats 4000000 in
/-- **The forward pass on the word RAM**: with the environment at `env`, `G`, `G'` at `pg1`,
`pg2`, independent bases `B`, `B'` of at most `D` vectors at `pb1`, `pb2`, the finished levels
`acc` at `pacc`, `D` in `dd` and the chain fuel `k < f` in `kk`, `advance` writes the outcome
`latticeCoAdvance PF (hermiteOf O) VO G G' D acc k B B'`, within `advanceTime` instructions and
cells. -/
theorem advance_exec {R : CoRep n n'} (hR : Compat R (hermiteOf O) VO G G')
    (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') {w : ℕ}
    (hw : 2 ≤ w) (x : Data (zone CV CH U + 48)) {f D k : ℕ} {B : List (Vec n)}
    {B' : List (Vec n')} {acc : List (CosetF n n' × List (Vec n) × List (Vec n'))}
    (hiB : LinearIndependent ℚ B.get) (hiB' : LinearIndependent ℚ B'.get) (hlB : B.length ≤ D)
    (hlB' : B'.length ≤ D) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1)
    (h2 : x.regs cTwo = 2) (hD : x.regs dd = D) (hk : x.regs kk = k) (hkf : k < f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hpg1 : MatAt w x.mem (x.regs pg1) G f) (hpg2 : MatAt w x.mem (x.regs pg2) G' f)
    (hpb1 : VecListAt w x.mem (x.regs pb1) B.get f)
    (hpb2 : VecListAt w x.mem (x.regs pb2) B'.get f)
    (hacc : AccAt w x.mem (x.regs pacc) acc f)
    (hfit : Fits w (f + advanceTime CV CH U w acc B B')) :
    ∃ y, ExecWithin w (advance CV CH U) x y (advanceTime CV CH U w acc B B') ∧
      YieldAt R (stateRep VO G G') w y.mem (y.regs res)
        (latticeCoAdvance PF (hermiteOf O) VO G G' D acc k B B') (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + advanceTime CV CH U w acc B B' ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  have hT : advanceTime CV CH U w acc B B' = U.time w acc + levelTime CV CH G G' B B' + 40 := rfl
  obtain ⟨-, -, -, hG, hG'⟩ := hR.env henv
  have hfit4 : Fits w (f + 4) := hfit.of_le (by rw [hT]; omega)
  cases k with
  | zero =>
    unfold advance
    wram_exec [hk, h0]
    wram_call (unwindStep_exec CV CH U hw x (stateRep VO G G') hbeta hhalf hf h1 henv hacc
      (hfit.of_le (by rw [hT]; omega))) with y ⟨hY, hF0, hF1, hm, he, hb, hh⟩
    exact ⟨by omega, hY, hF0, by rw [hT]; omega, hm, he, hb, hh⟩
  | succ k' =>
    have hl1 : x.mem (x.regs pb1) = B.length := hpb1.2.1
    have hl2 : x.mem (x.regs pb2) = B'.length := hpb2.2.1
    rcases B with _ | ⟨b, bs⟩ <;> rcases B' with _ | ⟨b', bs'⟩
    · unfold advance
      wram_exec [hk, h0, hl1, hl2, List.length_nil, List.length_cons]
      refine WP.name fun x₁ hx₁ => ?_
      have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
      wram_call (unwindStep_exec CV CH U hw x₁ (stateRep VO G G') (f := f)
        (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hhalf])
        (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp [h1])
        (by have e : x₁.regs env = x.regs env := by subst hx₁; wram_simp
            rw [e, em₁]; exact henv)
        (by have e : x₁.regs pacc = x.regs pacc := by subst hx₁; wram_simp
            rw [e, em₁]; exact hacc)
        (hfit.of_le (by rw [hT]; omega))) with y ⟨hY, hF0, hF1, hm, he, hb, hh⟩
      refine ⟨by omega, hY, hF0, by rw [hT]; omega, fun a ha => by rw [hm a ha, em₁], ?_, ?_, ?_⟩
      · rw [he]; subst hx₁; wram_simp
      · rw [hb]; subst hx₁; wram_simp
      · rw [hh]; subst hx₁; wram_simp
    · unfold advance
      wram_exec [hk, h0, hl1, hl2, List.length_nil, List.length_cons]
      refine WP.name fun x₁ hx₁ => ?_
      have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
      wram_call (reject_exec x₁ (F := f) (by subst hx₁; wram_simp [hf])
        (by subst hx₁; wram_simp [h0]) (by subst hx₁; wram_simp [h1])
        (by subst hx₁; wram_simp [h2]) hfit4) with y ⟨hres, hfr, hm₀, hm₁, hm₂, hmem, hregs⟩
      refine ⟨by omega, ?_, by omega, by rw [hT]; omega, fun a ha => by rw [hmem a ha, em₁],
        ?_, ?_, ?_⟩
      · rw [hres, hfr]; exact yieldAt_reject hR _ hm₀ hm₁ hm₂
      · rw [hregs env (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
      · rw [hregs beta (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
      · rw [hregs half (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
    · unfold advance
      wram_exec [hk, h0, hl1, hl2, List.length_nil, List.length_cons]
      refine WP.name fun x₁ hx₁ => ?_
      have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
      wram_call (reject_exec x₁ (F := f) (by subst hx₁; wram_simp [hf])
        (by subst hx₁; wram_simp [h0]) (by subst hx₁; wram_simp [h1])
        (by subst hx₁; wram_simp [h2]) hfit4) with y ⟨hres, hfr, hm₀, hm₁, hm₂, hmem, hregs⟩
      refine ⟨by omega, ?_, by omega, by rw [hT]; omega, fun a ha => by rw [hmem a ha, em₁],
        ?_, ?_, ?_⟩
      · rw [hres, hfr]; exact yieldAt_reject hR _ hm₀ hm₁ hm₂
      · rw [hregs env (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
      · rw [hregs beta (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
      · rw [hregs half (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
    · unfold advance
      wram_exec [hk, h0, hl1, hl2, List.length_nil, List.length_cons]
      refine WP.name fun x₁ hx₁ => ?_
      have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
      have e : ∀ q : Fin (zone CV CH U + 48), q ≠ l1 → q ≠ l2 → x₁.regs q = x.regs q := by
        intro q e₁ e₂; subst hx₁; wram_simp
      wram_call (level_exec hR CV CH U hw x₁ (f := f) (D := D) (k := k') (acc := acc) hG hG'
        hiB hiB' (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hlB hlB'
        ((e beta (by simp) (by simp)).trans hbeta) ((e half (by simp) (by simp)).trans hhalf)
        ((e frontier (by simp) (by simp)).trans hf) ((e cZero (by simp) (by simp)).trans h0)
        ((e cOne (by simp) (by simp)).trans h1) ((e cTwo (by simp) (by simp)).trans h2)
        ((e dd (by simp) (by simp)).trans hD) ((e kk (by simp) (by simp)).trans hk)
        (by omega)
        (by rw [e pg1 (by simp) (by simp), em₁]; exact hpg1)
        (by rw [e pg2 (by simp) (by simp), em₁]; exact hpg2)
        (by rw [e pb1 (by simp) (by simp), em₁]; exact hpb1)
        (by rw [e pb2 (by simp) (by simp), em₁]; exact hpb2)
        (by rw [e pacc (by simp) (by simp), em₁]; exact hacc)
        (hfit.of_le (by rw [hT]; omega))) with y ⟨hY, hF0, hF1, hm, he, hb, hh⟩
      refine ⟨by omega, hY, hF0, by rw [hT]; omega, fun a ha => by rw [hm a ha, em₁], ?_, ?_, ?_⟩
      · rw [he]; exact e env (by simp) (by simp)
      · rw [hb]; exact e beta (by simp) (by simp)
      · rw [hh]; exact e half (by simp) (by simp)

/-! ### Starting a lattice step -/

/-- The instruction bound (and allocation) of the start code on the arguments `(B, B')`. -/
def startTime (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G')
    (w : ℕ) (a : Machine.LatticeArgs n n') : ℕ :=
  advanceTime CV CH U w [] a.1 a.2 + 30

/-- **Starting a lattice step** (`latticeCoStart`, Algorithm 1.1, line 1): load the bases and the
Gram matrices, test `|B| = |B'|`, and run the forward pass (`advance`) with block and chain fuel
`|B|` and no finished level, or reject. -/
def start (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') :
    Code .standard (zone CV CH U + 48) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2;
  ta ← pa + cOne; pb1 ← *ta; ta ← pa + cTwo; pb2 ← *ta;
  pg1 ← *env; ta ← env + cOne; pg2 ← *ta;
  l1 ← *pb1; l2 ← *pb2;
  if l1 = l2 then [ dd ← l1; kk ← l1; pacc ← cZero; ⟪advance CV CH U⟫ ] else [ ⟪reject⟫ ] ]

set_option maxHeartbeats 4000000 in
/-- **The start code on the word RAM**, in the form of `TransitionCode.exec_start`: from the
arguments at `pa` (`ArgAt`) and the environment at `env`, it writes the outcome
`latticeCoStart PF (hermiteOf O) VO G G' B B'` and puts its address in `res`, within
`startTime CV CH U w (B, B')` instructions and cells, preserving `env`, `beta` and `half`. -/
theorem start_exec {R : CoRep n n'} (hR : Compat R (hermiteOf O) VO G G') (CV : VoronoiCode VO)
    (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') {w : ℕ} (x : Data (zone CV CH U + 48))
    {f : ℕ} {a : Machine.LatticeArgs n n'} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f) (harg : ArgAt w x.mem (x.regs pa) a f)
    (hfit : Fits w (f + startTime CV CH U w a)) :
    CitedRun w (start CV CH U) x frontier [env, beta, half] f (startTime CV CH U w a)
      fun y => YieldAt R (stateRep VO G G') w y.mem (y.regs res)
        ((latticeCo PF (hermiteOf O) VO G G').start a) (y.regs frontier) := by
  obtain ⟨B, B'⟩ := a
  obtain ⟨hpa2, hB, hB', hiB, hiB'⟩ := harg
  obtain ⟨henv1, hG, hG', -, -⟩ := hR.env henv
  have hT : startTime CV CH U w (B, B') = advanceTime CV CH U w [] B B' + 30 := rfl
  have hT' : advanceTime CV CH U w [] B B' = U.time w [] + levelTime CV CH G G' B B' + 40 := rfl
  have hfits : ∀ v, v ≤ f + startTime CV CH U w (B, B') → Fits w v := fun v hv => hfit.of_le hv
  obtain ⟨P, hP⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hP] at hpa2 hB hB'
  rw [hE] at henv1 hG hG' henv
  have fP1 : Fits w (P + 1) := hfits _ (by omega)
  have fP2 : Fits w (P + 2) := hfits _ (by omega)
  have fE1 : Fits w (E + 1) := hfits _ (by omega)
  have f1 : Fits w 1 := fits_one (by omega)
  have f2 : Fits w 2 := (fits_self w).of_le hw
  dsimp only at hB hB' hiB hiB'
  have hl1 : x.mem (x.mem (P + 1)) = B.length := hB.2.1
  have hl2 : x.mem (x.mem (P + 2)) = B'.length := hB'.2.1
  have hBf : B.length < f := by have := hB.1; omega
  show ∃ y, _
  by_cases hlen : B.length = B'.length
  · have hc : (B.length = B'.length) = True := eq_true hlen
    unfold start
    wram_exec [hP, hE, hl1, hl2, hc]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    wram_call (advance_exec hR CV CH U hw x₁ (f := f) (D := B.length) (k := B.length)
      (acc := []) hiB hiB' le_rfl hlen.symm.le
      (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hhalf])
      (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
      (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) hBf
      (by have e : x₁.regs env = E := by subst hx₁; wram_simp [hE]
          rw [e, em₁]; exact henv)
      (by have e : x₁.regs pg1 = x.mem E := by subst hx₁; wram_simp
          rw [e, em₁]; exact hG)
      (by have e : x₁.regs pg2 = x.mem (E + 1) := by subst hx₁; wram_simp
          rw [e, em₁]; exact hG')
      (by have e : x₁.regs pb1 = x.mem (P + 1) := by subst hx₁; wram_simp
          rw [e, em₁]; exact hB)
      (by have e : x₁.regs pb2 = x.mem (P + 2) := by subst hx₁; wram_simp
          rw [e, em₁]; exact hB')
      (by show x₁.regs pacc = 0; subst hx₁; wram_simp)
      (hfits _ (by rw [hT]; omega))) with y ⟨hY, hF0, hF1, hm, he, hb, hh⟩
    refine ⟨by rw [hT]; omega, ?_, hF0, by rw [hT]; omega, fun a ha => by rw [hm a ha, em₁], ?_⟩
    · show YieldAt R (stateRep VO G G') w y.mem (y.regs res)
        (latticeCoStart PF (hermiteOf O) VO G G' B B') (y.regs frontier)
      rw [latticeCoStart, ite_eq_left hlen]
      exact hY
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · rw [he]; subst hx₁; wram_simp [hE]
      · rw [hb]; subst hx₁; wram_simp
      · rw [hh]; subst hx₁; wram_simp
  · have hc : (B.length = B'.length) = False := eq_false hlen
    unfold start
    wram_exec [hP, hE, hl1, hl2, hc]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    wram_call (reject_exec x₁ (F := f) (by subst hx₁; wram_simp [hf])
      (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (by subst hx₁; wram_simp)
      (hfits _ (by rw [hT, hT']; omega))) with y ⟨hres, hfr, hm₀, hm₁, hm₂, hmem, hregs⟩
    refine ⟨by rw [hT]; omega, ?_, by omega, by rw [hT, hT']; omega,
      fun a ha => by rw [hmem a ha, em₁], ?_⟩
    · show YieldAt R (stateRep VO G G') w y.mem (y.regs res)
        (latticeCoStart PF (hermiteOf O) VO G G' B B') (y.regs frontier)
      rw [latticeCoStart, ite_eq_right hlen, hres, hfr]
      exact yieldAt_reject hR _ hm₀ hm₁ hm₂
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · rw [hregs env (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp [hE]
      · rw [hregs beta (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
      · rw [hregs half (by simp) (by simp) (by simp) (by simp)]; subst hx₁; wram_simp

/-! ### Resuming a lattice step -/

/-- The height bound used for the projection of `L` away from `X` with Gram matrix `M`. -/
def quotH {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (L X : List (Vec m)) : ℕ :=
  max (htMat M) (max (htPts L) (htPts X))

/-- The instruction bound (and allocation) of `QuotientW` on `L` and the shell `X`
(`ProjBasisW.time` and `alloc` at the height `quotH M L X`). -/
def quotCost (CH : SquareHNFCode O) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (L X : List (Vec m)) :
    ℕ :=
  ProjBasisW.time CH M L X (quotH M L X) + ProjBasisW.alloc CH M L X (quotH M L X)

/-- The instruction bound (and allocation) of `quot` on the bases `B`, `B'`. -/
def quotTime (VO : VoronoiOracle) (CH : SquareHNFCode O) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (B : List (Vec n)) (B' : List (Vec n')) : ℕ :=
  quotCost CH G B (shellOf VO G B) + quotCost CH G' B' (shellOf VO G' B') + 30

/-- **The projected bases** of a finished level (Algorithm 1.1, line 13): `QuotientW` on
`(G, B, X)` (result in `q1`) and on `(G', B', X')` (result in `q2`), with the shells at `px1`,
`px2`. -/
def quot (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') :
    Code .standard (zone CV CH U + 48) :=
  .seq (.op (.copy (gQ CV CH U (ProjBasisW.pg CH)) pg1)) <|
  .seq (.op (.copy (gQ CV CH U (ProjBasisW.pb CH)) pb1)) <|
  .seq (.op (.copy (gQ CV CH U (ProjBasisW.pw CH)) px1)) <|
  .seq (.op (.copy (gQ CV CH U (ProjBasisW.beta CH)) beta)) <|
  .seq (.op (.copy (gQ CV CH U (ProjBasisW.half CH)) half)) <|
  .seq (.op (.copy (gQ CV CH U (ProjBasisW.frontier CH)) frontier)) <|
  .seq ((QuotientW.program CH).rename (gQ CV CH U)) <|
  .seq (.op (.copy q1 (gQ CV CH U (ProjBasisW.res CH)))) <|
  .seq (.op (.copy frontier (gQ CV CH U (ProjBasisW.frontier CH)))) <|
  .seq (.op (.copy (gQ CV CH U (ProjBasisW.pg CH)) pg2)) <|
  .seq (.op (.copy (gQ CV CH U (ProjBasisW.pb CH)) pb2)) <|
  .seq (.op (.copy (gQ CV CH U (ProjBasisW.pw CH)) px2)) <|
  .seq (.op (.copy (gQ CV CH U (ProjBasisW.beta CH)) beta)) <|
  .seq (.op (.copy (gQ CV CH U (ProjBasisW.half CH)) half)) <|
  .seq (.op (.copy (gQ CV CH U (ProjBasisW.frontier CH)) frontier)) <|
  .seq ((QuotientW.program CH).rename (gQ CV CH U)) <|
  .seq (.op (.copy q2 (gQ CV CH U (ProjBasisW.res CH)))) <|
  .op (.copy frontier (gQ CV CH U (ProjBasisW.frontier CH)))

set_option maxHeartbeats 8000000 in
/-- **The projected bases on the word RAM**: with `G`, `G'`, `B`, `B'` and the shells
`shellOf VO G B`, `shellOf VO G' B'` below the frontier `f`, `quot` leaves the bases
`quotientF (hermiteOf O) VO G B` at `q1` and `quotientF (hermiteOf O) VO G' B'` at `q2`, within
`quotTime` instructions and cells. -/
theorem quot_exec (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G')
    {w : ℕ} (hw : 2 ≤ w) (x : Data (zone CV CH U + 48)) {f : ℕ} {B : List (Vec n)}
    {B' : List (Vec n')} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hpg1 : MatAt w x.mem (x.regs pg1) G f)
    (hpg2 : MatAt w x.mem (x.regs pg2) G' f) (hpb1 : VecListAt w x.mem (x.regs pb1) B.get f)
    (hpb2 : VecListAt w x.mem (x.regs pb2) B'.get f)
    (hpx1 : VecListAt w x.mem (x.regs px1) (shellOf VO G B).get f)
    (hpx2 : VecListAt w x.mem (x.regs px2) (shellOf VO G' B').get f)
    (hfit : Fits w (f + quotTime VO CH G G' B B')) :
    ∃ y, ExecWithin w (quot CV CH U) x y (quotTime VO CH G G' B B') ∧
      VecListAt w y.mem (y.regs q1) (quotientF (hermiteOf O) VO G B).get (y.regs frontier) ∧
      VecListAt w y.mem (y.regs q2) (quotientF (hermiteOf O) VO G' B').get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + quotTime VO CH G G' B B' ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone CV CH U + 48), zone CV CH U ≤ (j : ℕ) → j ∉ [q1, q2, frontier] →
        y.regs j = x.regs j := by
  have hz : zone CV CH U = CV.r + CH.r + U.r + 200 := rfl
  have v₁ : ((ProjBasisW.pg CH : Fin (CH.r + 200)) : ℕ) = CH.r + 170 := rfl
  have v₂ : ((ProjBasisW.pb CH : Fin (CH.r + 200)) : ℕ) = CH.r + 171 := rfl
  have v₃ : ((ProjBasisW.pw CH : Fin (CH.r + 200)) : ℕ) = CH.r + 172 := rfl
  have v₄ : ((ProjBasisW.beta CH : Fin (CH.r + 200)) : ℕ) = CH.r + 173 := rfl
  have v₅ : ((ProjBasisW.half CH : Fin (CH.r + 200)) : ℕ) = CH.r + 174 := rfl
  have v₆ : ((ProjBasisW.frontier CH : Fin (CH.r + 200)) : ℕ) = CH.r + 175 := rfl
  have v₇ : ((ProjBasisW.res CH : Fin (CH.r + 200)) : ℕ) = CH.r + 176 := rfl
  have hT : quotTime VO CH G G' B B' = quotCost CH G B (shellOf VO G B) +
      quotCost CH G' B' (shellOf VO G' B') + 30 := rfl
  have hC₁ : quotCost CH G B (shellOf VO G B) =
      ProjBasisW.time CH G B (shellOf VO G B) (quotH G B (shellOf VO G B)) +
        ProjBasisW.alloc CH G B (shellOf VO G B) (quotH G B (shellOf VO G B)) := rfl
  have hC₂ : quotCost CH G' B' (shellOf VO G' B') =
      ProjBasisW.time CH G' B' (shellOf VO G' B') (quotH G' B' (shellOf VO G' B')) +
        ProjBasisW.alloc CH G' B' (shellOf VO G' B') (quotH G' B' (shellOf VO G' B')) := rfl
  have hfits : ∀ v, v ≤ f + quotTime VO CH G G' B B' → Fits w v := fun v hv => hfit.of_le hv
  -- heights
  have hH₁ : ∀ i j, ht (G i j) ≤ quotH G B (shellOf VO G B) := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have hH₂ : ∀ b ∈ B, ∀ j, ht (b j) ≤ quotH G B (shellOf VO G B) := fun b hb j =>
    (htPts_le_iff.1 le_rfl b hb j).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hH₃ : ∀ v ∈ shellOf VO G B, ∀ j, ht (v j) ≤ quotH G B (shellOf VO G B) := fun v hv j =>
    (htPts_le_iff.1 le_rfl v hv j).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hH₁' : ∀ i j, ht (G' i j) ≤ quotH G' B' (shellOf VO G' B') := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have hH₂' : ∀ b ∈ B', ∀ j, ht (b j) ≤ quotH G' B' (shellOf VO G' B') := fun b hb j =>
    (htPts_le_iff.1 le_rfl b hb j).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hH₃' : ∀ v ∈ shellOf VO G' B', ∀ j, ht (v j) ≤ quotH G' B' (shellOf VO G' B') :=
    fun v hv j => (htPts_le_iff.1 le_rfl v hv j).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨PG1, hPG1⟩ : ∃ p, x.regs pg1 = p := ⟨_, rfl⟩
  obtain ⟨PG2, hPG2⟩ : ∃ p, x.regs pg2 = p := ⟨_, rfl⟩
  obtain ⟨PB1, hPB1⟩ : ∃ p, x.regs pb1 = p := ⟨_, rfl⟩
  obtain ⟨PB2, hPB2⟩ : ∃ p, x.regs pb2 = p := ⟨_, rfl⟩
  obtain ⟨PX1, hPX1⟩ : ∃ p, x.regs px1 = p := ⟨_, rfl⟩
  obtain ⟨PX2, hPX2⟩ : ∃ p, x.regs px2 = p := ⟨_, rfl⟩
  rw [hPG1] at hpg1
  rw [hPG2] at hpg2
  rw [hPB1] at hpb1
  rw [hPB2] at hpb2
  rw [hPX1] at hpx1
  rw [hPX2] at hpx2
  unfold quot
  wram_exec [hPG1, hPB1, hPX1, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  -- 1. the first projected basis
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (gQ CV CH U (ProjBasisW.pg CH)) = PG1 := by subst hx₁; wram_simp
  have a₂ : x₁.regs (gQ CV CH U (ProjBasisW.pb CH)) = PB1 := by subst hx₁; wram_simp
  have a₃ : x₁.regs (gQ CV CH U (ProjBasisW.pw CH)) = PX1 := by subst hx₁; wram_simp
  have a₄ : x₁.regs (gQ CV CH U (ProjBasisW.beta CH)) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (gQ CV CH U (ProjBasisW.half CH)) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (gQ CV CH U (ProjBasisW.frontier CH)) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have n₁ := gQ_ne CV CH U (ProjBasisW.pg CH) hq
    have n₂ := gQ_ne CV CH U (ProjBasisW.pb CH) hq
    have n₃ := gQ_ne CV CH U (ProjBasisW.pw CH) hq
    have n₄ := gQ_ne CV CH U (ProjBasisW.beta CH) hq
    have n₅ := gQ_ne CV CH U (ProjBasisW.half CH) hq
    have n₆ := gQ_ne CV CH U (ProjBasisW.frontier CH) hq
    subst hx₁; wram_simp
  wram_call (QuotientW.exec CH VO hw (x₁.comap (gQ CV CH U)) (G := G) (B := B) (f := f) a₄ a₅ a₆
    (by show MatAt w x₁.mem (x₁.regs (gQ CV CH U (ProjBasisW.pg CH))) G f
        rw [a₁, em₁]; exact hpg1)
    (by show VecListAt w x₁.mem (x₁.regs (gQ CV CH U (ProjBasisW.pb CH))) B.get f
        rw [a₂, em₁]; exact hpb1)
    (by show VecListAt w x₁.mem (x₁.regs (gQ CV CH U (ProjBasisW.pw CH))) _ f
        rw [a₃, em₁]; exact hpx1)
    hH₁ hH₂ hH₃ (hfits _ (by rw [hT, hC₁]; omega)))
    renamed (gQ_injective CV CH U) with y₁ ⟨⟨hQ₁, hF0₁, hF₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨R₁, hR₁⟩ : ∃ p, y₁.regs (gQ CV CH U (ProjBasisW.res CH)) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (gQ CV CH U (ProjBasisW.frontier CH)) = F := ⟨_, rfl⟩
  rw [hR₁, hF₁r] at hQ₁
  rw [hF₁r] at hF0₁ hF₁
  have hfr₁ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => gQ_ne CV CH U j hq).trans (g₁ q hq)
  have k₁pg2 : y₁.regs pg2 = PG2 := by rw [hfr₁ _ (by simp [hz])]; exact hPG2
  have k₁pb2 : y₁.regs pb2 = PB2 := by rw [hfr₁ _ (by simp [hz])]; exact hPB2
  have k₁px2 : y₁.regs px2 = PX2 := by rw [hfr₁ _ (by simp [hz])]; exact hPX2
  have k₁beta : y₁.regs beta = radix w := by rw [hfr₁ _ (by simp [hz])]; exact hbeta
  have k₁half : y₁.regs half = w / 2 := by rw [hfr₁ _ (by simp [hz])]; exact hhalf
  have hmx₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  wram_exec [hR₁, hF₁r, k₁pg2, k₁pb2, k₁px2, k₁beta, k₁half]
  refine WP.name fun x₂ hx₂ => ?_
  -- 2. the second projected basis
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (gQ CV CH U (ProjBasisW.pg CH)) = PG2 := by subst hx₂; wram_simp
  have b₂ : x₂.regs (gQ CV CH U (ProjBasisW.pb CH)) = PB2 := by subst hx₂; wram_simp
  have b₃ : x₂.regs (gQ CV CH U (ProjBasisW.pw CH)) = PX2 := by subst hx₂; wram_simp
  have b₄ : x₂.regs (gQ CV CH U (ProjBasisW.beta CH)) = radix w := by subst hx₂; wram_simp
  have b₅ : x₂.regs (gQ CV CH U (ProjBasisW.half CH)) = w / 2 := by subst hx₂; wram_simp
  have b₆ : x₂.regs (gQ CV CH U (ProjBasisW.frontier CH)) = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → q ≠ q1 → q ≠ frontier →
      x₂.regs q = y₁.regs q := by
    intro q hq e₁ e₂
    have n₁ := gQ_ne CV CH U (ProjBasisW.pg CH) hq
    have n₂ := gQ_ne CV CH U (ProjBasisW.pb CH) hq
    have n₃ := gQ_ne CV CH U (ProjBasisW.pw CH) hq
    have n₄ := gQ_ne CV CH U (ProjBasisW.beta CH) hq
    have n₅ := gQ_ne CV CH U (ProjBasisW.half CH) hq
    have n₆ := gQ_ne CV CH U (ProjBasisW.frontier CH) hq
    subst hx₂; wram_simp
  have e_q1 : x₂.regs q1 = R₁ := by subst hx₂; wram_simp
  wram_call (QuotientW.exec CH VO hw (x₂.comap (gQ CV CH U)) (G := G') (B := B') (f := F₁) b₄ b₅
    b₆
    (by show MatAt w x₂.mem (x₂.regs (gQ CV CH U (ProjBasisW.pg CH))) G' F₁
        rw [b₁, em₂]; exact RatVec.matAt_mono (hpg2.mono_mem fun a ha => hmx₁ a ha) hF0₁)
    (by show VecListAt w x₂.mem (x₂.regs (gQ CV CH U (ProjBasisW.pb CH))) B'.get F₁
        rw [b₂, em₂]; exact Proj.vecListAt_mono (hpb2.mono_mem fun a ha => hmx₁ a ha) hF0₁)
    (by show VecListAt w x₂.mem (x₂.regs (gQ CV CH U (ProjBasisW.pw CH))) _ F₁
        rw [b₃, em₂]; exact Proj.vecListAt_mono (hpx2.mono_mem fun a ha => hmx₁ a ha) hF0₁)
    hH₁' hH₂' hH₃' (hfits _ (by rw [hT, hC₁, hC₂]; omega)))
    renamed (gQ_injective CV CH U) with y₂ ⟨⟨hQ₂, hF0₂, hF₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs (gQ CV CH U (ProjBasisW.res CH)) = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂r⟩ : ∃ F, y₂.regs (gQ CV CH U (ProjBasisW.frontier CH)) = F := ⟨_, rfl⟩
  rw [hR₂, hF₂r] at hQ₂
  rw [hF₂r] at hF0₂ hF₂
  have hfr₂ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q fun j => gQ_ne CV CH U j hq
  have k₂q1 : y₂.regs q1 = R₁ := by rw [hfr₂ _ (by simp [hz]), e_q1]
  have hm₂₁ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  wram_exec [hR₂, hF₂r]
  refine ⟨?_, ?_, by wram_simp; omega, by wram_simp; rw [hT, hC₁, hC₂]; omega, fun a ha => ?_,
    fun j hj hn => ?_⟩
  · wram_simp
    rw [k₂q1]
    exact Proj.vecListAt_mono (hQ₁.mono_mem hm₂₁) hF0₂
  · wram_simp
    exact hQ₂
  · wram_simp
    rw [hm₂₁ a (by omega), hmx₁ a ha]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨e₁, e₂, e₃⟩ := hn
    wram_simp
    rw [hfr₂ j hj, g₂ j hj e₁ e₃, hfr₁ j hj]

/-- **Recording a finished level**: the cell block `[→C, →B, →B', →acc]` at the frontier `F`
from `pc`, `pb1`, `pb2`, `pacc`; `pacc` then points to it, and the frontier moves to `F + 4`. -/
def consAcc {z : ℕ} : Code .standard (z + 48) := ram[
  tb ← frontier; *tb ← pc; tb ← tb + cOne; *tb ← pb1; tb ← tb + cOne; *tb ← pb2;
  tb ← tb + cOne; *tb ← pacc; pacc ← frontier; frontier ← tb + cOne ]

/-- `consAcc` writes its four cells at the frontier `F`, within `10` instructions. -/
theorem consAcc_exec {w z : ℕ} (x : Data (z + 48)) {F : ℕ} (hF : x.regs frontier = F)
    (h1 : x.regs cOne = 1) (hfit : Fits w (F + 4)) :
    ∃ y, ExecWithin w consAcc x y 10 ∧ y.regs pacc = F ∧ y.regs frontier = F + 4 ∧
      y.mem F = x.regs pc ∧ y.mem (F + 1) = x.regs pb1 ∧ y.mem (F + 2) = x.regs pb2 ∧
      y.mem (F + 3) = x.regs pacc ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 48), j ≠ tb → j ≠ pacc → j ≠ frontier → y.regs j = x.regs j := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  have f3 : Fits w (F + 3) := hfit.of_le (by omega)
  unfold consAcc
  wram_exec [hF, h1]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun a ha => by wram_simp, fun j a₁ a₂ a₃ => by wram_simp⟩

/-- The cells written by `consAcc` hold the finished levels `(C, B, B') :: acc`. -/
theorem accAt_cons {w : ℕ} {m₀ m : ℕ → ℕ} {F pC pB pB' pA : ℕ} {C : CosetF n n'}
    {B : List (Vec n)} {B' : List (Vec n')}
    {acc : List (CosetF n n' × List (Vec n) × List (Vec n'))} (hF : 0 < F) (c0 : m F = pC)
    (c1 : m (F + 1) = pB) (c2 : m (F + 2) = pB') (c3 : m (F + 3) = pA)
    (hm : ∀ a < F, m a = m₀ a) (hC : CosetAt w m₀ pC C F) (hB : VecListAt w m₀ pB B.get F)
    (hB' : VecListAt w m₀ pB' B'.get F) (hiB : LinearIndependent ℚ B.get)
    (hiB' : LinearIndependent ℚ B'.get) (hacc : AccAt w m₀ pA acc F) :
    AccAt w m F ((C, B, B') :: acc) (F + 4) :=
  ⟨hF, by omega, by rw [c0]; exact (hC.mono_mem fun a ha => hm a ha).mono (by omega),
    by rw [c1]; exact Proj.vecListAt_mono (hB.mono_mem fun a ha => hm a ha) (by omega),
    by rw [c2]; exact Proj.vecListAt_mono (hB'.mono_mem fun a ha => hm a ha) (by omega), hiB,
    hiB', by rw [c3]; exact (hacc.mono_mem fun a ha => hm a ha).mono (by omega)⟩

/-- The instruction bound (and allocation) of the resume code: a constant for the answer `none`;
for `some C`, the projected bases and the forward pass from the next level. -/
def resumeTime (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G')
    (w : ℕ) (s : LatticeCoState n n') : Ans n n' → ℕ
  | none => 30
  | some C => quotTime VO CH G G' s.B s.B' +
      advanceTime CV CH U w ((C, s.B, s.B') :: s.acc) (quotientF (hermiteOf O) VO G s.B)
        (quotientF (hermiteOf O) VO G' s.B') + 60

/-- **Resuming a lattice step** (`latticeCoResume`): load the Gram matrices and the answer's tag;
on `none`, finish with the same answer; on `some C`, load the state, compute the projected bases
(`quot`), record the level (`consAcc`) and run the forward pass from the next level (`advance`). -/
def resume (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') :
    Code .standard (zone CV CH U + 48) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2;
  pg1 ← *env; ta ← env + cOne; pg2 ← *ta;
  l1 ← *pb;
  if l1 = cZero then [ ans ← pb; ⟪doneRec⟫ ] else [
    ta ← pb + cOne; pc ← *ta;
    dd ← *pa; ta ← pa + cOne; kk ← *ta; ta ← ta + cOne; pb1 ← *ta; ta ← ta + cOne; pb2 ← *ta;
    ta ← ta + cOne; pacc ← *ta; ta ← ta + cOne; px1 ← *ta; ta ← ta + cOne; px2 ← *ta;
    ⟪quot CV CH U⟫; ⟪consAcc⟫; pb1 ← q1; pb2 ← q2; ⟪advance CV CH U⟫ ] ]

/-- The projected basis has at most as many vectors as the basis. -/
theorem length_quotientF_le (HO : HermiteOracle) (VO : VoronoiOracle) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℚ) (L : List (Vec m)) : (quotientF HO VO M L).length ≤ L.length :=
  (length_spanBasis_le HO _).trans (le_of_eq (List.length_map _))

set_option maxHeartbeats 8000000 in
/-- **The resume code on the word RAM**, in the form of `TransitionCode.exec_resume`: from the
suspended state at `pa` (`StateAt`), the answer at `pb` and the environment at `env`, it writes the
outcome `latticeCoResume PF (hermiteOf O) VO G G' st a` and puts its address in `res`, within
`resumeTime CV CH U w st a` instructions and cells, preserving `env`, `beta` and `half`. -/
theorem resume_exec {R : CoRep n n'} (hR : Compat R (hermiteOf O) VO G G')
    (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') {w : ℕ}
    (x : Data (zone CV CH U + 48)) {f : ℕ} {st : LatticeCoState n n'} {a : Ans n n'}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hst : StateAt VO G G' w x.mem (x.regs pa) st f) (hans : R.AnsAt.At w x.mem (x.regs pb) a f)
    (hfit : Fits w (f + resumeTime CV CH U w st a)) :
    CitedRun w (resume CV CH U) x frontier [env, beta, half] f (resumeTime CV CH U w st a)
      fun y => YieldAt R (stateRep VO G G') w y.mem (y.regs res)
        ((latticeCo PF (hermiteOf O) VO G G').resume st a) (y.regs frontier) := by
  have hz : zone CV CH U = CV.r + CH.r + U.r + 200 := rfl
  obtain ⟨hE1, hG, hG', -, -⟩ := hR.env henv
  have hopt := hR.ans hans
  obtain ⟨E, hE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hE] at hE1 hG hG' henv
  rw [hP] at hst
  rw [hQ] at hopt hans
  have f1 : Fits w 1 := fits_one (by omega)
  have f2 : Fits w 2 := (fits_self w).of_le hw
  have hfits : ∀ v, v ≤ f + resumeTime CV CH U w st a → Fits w v := fun v hv => hfit.of_le hv
  have hP6 : P + 6 < f := hst.1
  have fE1 : Fits w (E + 1) := hfits _ (by omega)
  show ∃ y, _
  cases a with
  | none =>
    obtain ⟨hQ2, hQ0⟩ := hopt
    have hT : resumeTime CV CH U w st none = 30 := rfl
    rw [hT] at hfits
    unfold resume
    wram_exec [hE, hQ, hQ0]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    wram_call (doneRec_exec x₁ (F := f) (by subst hx₁; wram_simp [hf]) (by subst hx₁; wram_simp)
      (hfits _ (by omega))) with y ⟨hres, hfr, hc0, hc1, hmem, hregs⟩
    have hc1' : y.mem (f + 1) = Q := by rw [hc1]; subst hx₁; wram_simp
    refine ⟨by rw [hT]; omega, ?_, by omega, by rw [hT]; omega,
      fun a ha => by rw [hmem a ha, em₁], ?_⟩
    · show YieldAt R (stateRep VO G G') w y.mem (y.regs res)
        (latticeCoResume PF (hermiteOf O) VO G G' st none) (y.regs frontier)
      rw [hres, hfr]
      refine yieldAt_doneRec _ hc0 hc1' ?_
      exact R.AnsAt.mono (R.AnsAt.mono_mem hans fun a ha => by rw [hmem a ha, em₁]) (by omega)
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · rw [hregs env (by simp) (by simp) (by simp)]; subst hx₁; wram_simp [hE]
      · rw [hregs beta (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
      · rw [hregs half (by simp) (by simp) (by simp)]; subst hx₁; wram_simp
  | some C =>
    obtain ⟨hQ2, hQ1, hC⟩ := hopt
    obtain ⟨-, hD, hk, hkf, hB, hB', hacc, hX, hX', hiB, hiB', hlB, hlB'⟩ := hst
    have hT : resumeTime CV CH U w st (some C) = quotTime VO CH G G' st.B st.B' +
        advanceTime CV CH U w ((C, st.B, st.B') :: st.acc) (quotientF (hermiteOf O) VO G st.B)
          (quotientF (hermiteOf O) VO G' st.B') + 60 := rfl
    rw [hT] at hfits
    have fQ1 : Fits w (Q + 1) := hfits _ (by omega)
    have fP1 : Fits w (P + 1) := hfits _ (by omega)
    have fP2 : Fits w (P + 2) := hfits _ (by omega)
    have fP3 : Fits w (P + 3) := hfits _ (by omega)
    have fP4 : Fits w (P + 4) := hfits _ (by omega)
    have fP5 : Fits w (P + 5) := hfits _ (by omega)
    have fP6 : Fits w (P + 6) := hfits _ (by omega)
    unfold resume
    wram_exec [hE, hQ, hQ1, hP, hD, hk]
    refine WP.name fun x₁ hx₁ => ?_
    have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
    -- 1. the projected bases
    wram_call (quot_exec CV CH U hw x₁ (f := f) (B := st.B) (B' := st.B')
      (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hhalf])
      (by subst hx₁; wram_simp [hf])
      (by have e : x₁.regs pg1 = x.mem E := by subst hx₁; wram_simp
          rw [e, em₁]; exact hG)
      (by have e : x₁.regs pg2 = x.mem (E + 1) := by subst hx₁; wram_simp
          rw [e, em₁]; exact hG')
      (by have e : x₁.regs pb1 = x.mem (P + 2) := by subst hx₁; wram_simp
          rw [e, em₁]; exact hB)
      (by have e : x₁.regs pb2 = x.mem (P + 3) := by subst hx₁; wram_simp
          rw [e, em₁]; exact hB')
      (by have e : x₁.regs px1 = x.mem (P + 5) := by subst hx₁; wram_simp
          rw [e, em₁]; exact hX)
      (by have e : x₁.regs px2 = x.mem (P + 6) := by subst hx₁; wram_simp
          rw [e, em₁]; exact hX')
      (hfits _ (by omega))) with y₁ ⟨hq1, hq2, hF0₁, hF1₁, hm₁, hfr₁⟩
    obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
    obtain ⟨R₁, hR₁⟩ : ∃ p, y₁.regs q1 = p := ⟨_, rfl⟩
    obtain ⟨R₂, hR₂⟩ : ∃ p, y₁.regs q2 = p := ⟨_, rfl⟩
    rw [hF₁r, hR₁] at hq1
    rw [hF₁r, hR₂] at hq2
    rw [hF₁r] at hF0₁ hF1₁
    have k₁ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) → q ∉ [q1, q2, frontier] →
        y₁.regs q = x₁.regs q := hfr₁
    have k₁one : y₁.regs cOne = 1 := by
      rw [k₁ cOne (by simp [hz]) (by simp)]; subst hx₁; wram_simp
    have hmx₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hm₁ a ha, em₁]
    -- 2. recording the level
    wram_exec
    wram_call (consAcc_exec y₁ hF₁r k₁one (hfits _ (by omega)))
      with y₂ ⟨hpacc, hfr₂, c0, c1, c2, c3, hm₂, hregs₂⟩
    have k₂ : ∀ q : Fin (zone CV CH U + 48), q ≠ tb → q ≠ pacc → q ≠ frontier →
        y₂.regs q = y₁.regs q := hregs₂
    have hm₂₁ : ∀ a < F₁, y₂.mem a = y₁.mem a := hm₂
    have hmx₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
      rw [hm₂₁ a (by omega), hmx₁ a ha]
    have e₁ : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) →
        q ∉ [q1, q2, frontier, tb, pacc] → y₂.regs q = x₁.regs q := by
      intro q hq hn
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hn
      rw [k₂ q n₄ n₅ n₃, k₁ q hq (by simp [n₁, n₂, n₃])]
    have hacc' : AccAt w y₂.mem F₁ ((C, st.B, st.B') :: st.acc) (F₁ + 4) := by
      refine accAt_cons (m₀ := y₁.mem) (by omega) c0 c1 c2 c3 hm₂₁ ?_ ?_ ?_ hiB hiB' ?_
      · rw [k₁ pc (by simp [hz]) (by simp)]
        have e : x₁.regs pc = x.mem (Q + 1) := by subst hx₁; wram_simp
        rw [e]; exact (hC.mono_mem hmx₁).mono hF0₁
      · rw [k₁ pb1 (by simp [hz]) (by simp)]
        have e : x₁.regs pb1 = x.mem (P + 2) := by subst hx₁; wram_simp
        rw [e]; exact Proj.vecListAt_mono (hB.mono_mem hmx₁) hF0₁
      · rw [k₁ pb2 (by simp [hz]) (by simp)]
        have e : x₁.regs pb2 = x.mem (P + 3) := by subst hx₁; wram_simp
        rw [e]; exact Proj.vecListAt_mono (hB'.mono_mem hmx₁) hF0₁
      · rw [k₁ pacc (by simp [hz]) (by simp)]
        have e : x₁.regs pacc = x.mem (P + 4) := by subst hx₁; wram_simp
        rw [e]; exact (hacc.mono_mem hmx₁).mono hF0₁
    have k₂q1 : y₂.regs q1 = R₁ := by rw [k₂ q1 (by simp) (by simp) (by simp), hR₁]
    have k₂q2 : y₂.regs q2 = R₂ := by rw [k₂ q2 (by simp) (by simp) (by simp), hR₂]
    -- 3. the forward pass from the next level
    wram_exec [k₂q1, k₂q2]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have e₃ : ∀ q : Fin (zone CV CH U + 48), q ≠ pb1 → q ≠ pb2 → x₃.regs q = y₂.regs q := by
      intro q n₁ n₂; subst hx₃; wram_simp
    have ex : ∀ q : Fin (zone CV CH U + 48), zone CV CH U ≤ (q : ℕ) →
        q ∉ [q1, q2, frontier, tb, pacc, pb1, pb2] → x₃.regs q = x₁.regs q := by
      intro q hq hn
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := hn
      rw [e₃ q n₆ n₇, e₁ q hq (by simp [n₁, n₂, n₃, n₄, n₅])]
    wram_call (advance_exec hR CV CH U hw x₃ (f := F₁ + 4) (D := st.D) (k := st.fuel)
      (B := quotientF (hermiteOf O) VO G st.B) (B' := quotientF (hermiteOf O) VO G' st.B')
      (acc := (C, st.B, st.B') :: st.acc)
      (linearIndependent_quotientF _ _ _ _) (linearIndependent_quotientF _ _ _ _)
      ((length_quotientF_le _ _ _ _).trans hlB) ((length_quotientF_le _ _ _ _).trans hlB')
      (by rw [ex beta (by simp [hz]) (by simp)]; subst hx₁; wram_simp [hbeta])
      (by rw [ex half (by simp [hz]) (by simp)]; subst hx₁; wram_simp [hhalf])
      (by rw [e₃ frontier (by simp) (by simp)]; exact hfr₂)
      (by rw [ex cZero (by simp [hz]) (by simp)]; subst hx₁; wram_simp)
      (by rw [ex cOne (by simp [hz]) (by simp)]; subst hx₁; wram_simp)
      (by rw [ex cTwo (by simp [hz]) (by simp)]; subst hx₁; wram_simp)
      (by rw [ex dd (by simp [hz]) (by simp)]; subst hx₁; wram_simp)
      (by rw [ex kk (by simp [hz]) (by simp)]; subst hx₁; wram_simp)
      (by omega)
      (by rw [ex env (by simp [hz]) (by simp), em₃]
          have e : x₁.regs env = E := by subst hx₁; wram_simp [hE]
          rw [e]; exact R.EnvAt.mono (R.EnvAt.mono_mem henv hmx₂) (by omega))
      (by rw [ex pg1 (by simp [hz]) (by simp), em₃]
          have e : x₁.regs pg1 = x.mem E := by subst hx₁; wram_simp
          rw [e]; exact RatVec.matAt_mono (hG.mono_mem hmx₂) (by omega))
      (by rw [ex pg2 (by simp [hz]) (by simp), em₃]
          have e : x₁.regs pg2 = x.mem (E + 1) := by subst hx₁; wram_simp
          rw [e]; exact RatVec.matAt_mono (hG'.mono_mem hmx₂) (by omega))
      (by have e : x₃.regs pb1 = R₁ := by subst hx₃; wram_simp
          rw [e, em₃]; exact Proj.vecListAt_mono (hq1.mono_mem hm₂₁) (by omega))
      (by have e : x₃.regs pb2 = R₂ := by subst hx₃; wram_simp
          rw [e, em₃]; exact Proj.vecListAt_mono (hq2.mono_mem hm₂₁) (by omega))
      (by rw [e₃ pacc (by simp) (by simp), hpacc, em₃]; exact hacc')
      (hfits _ (by omega))) with y ⟨hY, hF0, hF1, hm, he, hb, hh⟩
    refine ⟨by omega, hY, by omega, by omega, fun a ha => ?_, ?_⟩
    · rw [hm a (by omega), em₃, hmx₂ a ha]
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · rw [he, ex env (by simp [hz]) (by simp)]; subst hx₁; wram_simp
      · rw [hb, ex beta (by simp [hz]) (by simp)]; subst hx₁; wram_simp
      · rw [hh, ex half (by simp [hz]) (by simp)]; subst hx₁; wram_simp

/-! ### The transition code of the lattice step -/

/-- **Word-RAM code for the lattice step `latticeCo`** (Algorithm 1.1 as a coroutine), for shared
representations `R` meeting `Compat`, the cited programs `CV` ([MV13]) and `CH` ([KB79]), and the
backward pass `U` as a parameter: arguments `ArgAt`, states `StateAt`, the start code `start` and
the resume code `resume` on the registers `zone CV CH U + 48`, with the bounds `startTime` and
`resumeTime`. -/
def transitionCode {R : CoRep n n'} (hR : Compat R (hermiteOf O) VO G G') (CV : VoronoiCode VO)
    (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') :
    TransitionCode R (latticeCo PF (hermiteOf O) VO G G') where
  ArgAt := argRep
  StateAt := stateRep VO G G'
  r := zone CV CH U + 48
  startCode := start CV CH U
  resumeCode := resume CV CH U
  pa := pa
  pb := pb
  env := env
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := by simp
  startTime := startTime CV CH U
  resumeTime := resumeTime CV CH U
  exec_start := start_exec hR CV CH U
  exec_resume := resume_exec hR CV CH U

/-- The start bound of `transitionCode`. -/
theorem transitionCode_startTime {R : CoRep n n'} (hR : Compat R (hermiteOf O) VO G G')
    (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') (w : ℕ)
    (a : Machine.LatticeArgs n n') :
    (transitionCode hR CV CH U).startTime w a = startTime CV CH U w a := rfl

/-- The resume bound of `transitionCode`. -/
theorem transitionCode_resumeTime {R : CoRep n n'} (hR : Compat R (hermiteOf O) VO G G')
    (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G') (w : ℕ)
    (s : LatticeCoState n n') (a : Ans n n') :
    (transitionCode hR CV CH U).resumeTime w s a = resumeTime CV CH U w s a := rfl

/-- The lattice step for the shared representations `coRep G G'` (positive definite `G`, `G'`
in the environment). -/
def coRepTransitionCode (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (U : UnwindCode (coRep G G') PF VO G G') :
    TransitionCode (coRep G G') (latticeCo PF (hermiteOf O) VO G G') :=
  transitionCode (compat_coRep (hermiteOf O) VO G G') CV CH U

end Level

/-! ### Closed-form bounds -/

section Bounds

variable {R : CoRep n n'} {PF : PointFilter} {VO : VoronoiOracle} {O : SquareHNFOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The bound `2 (2^r - 1)` on the number of relevant vectors of a lattice of rank `r`. -/
abbrev relCount (r : ℕ) : ℕ := 2 * (2 ^ r - 1)

/-- The bound `r (hCB m H + H + 1) + 2` on the heights of the relevant vectors
(`ShortestShellW.ht_relevant_le`), for entries of height at most `H`. -/
abbrev relHt (m r H : ℕ) : ℕ := r * (RelevantW.hCB m H + H + 1) + 2

/-- The bound on the size (`ratVecListSize`) of a shell. -/
abbrev shellSize (m r H : ℕ) : ℕ := relCount r + m + relCount r * (m * (2 * relHt m r H))

/-- The bound on the bit length of a squared minimum. -/
abbrev sqMinBits (m r H : ℕ) : ℕ := 2 * (m * m * (3 * (H + relHt m r H) + 1) + 2)

/-- **The explicit part of the bound of one side**, for dimension `m`, rank `r`, input heights
`H` and the constant `c` of the [KB79] program: the polynomial parts of `ShortestShellW` (time and
allocation, from `ShortestShellW.time_le_bound` and `alloc_le_bound`) and of `SpanBasisW` on the
shell (at most `2 (2^r - 1)` vectors of size `shellSize m r H`), and twice the [KB79] bound at the
size of its call argument. -/
def sidePoly (c m r H : ℕ) : ℕ :=
  RelevantW.polyTime m r (GramRealizeW.NB r (RelevantW.HQ m H)) (relCount r) H +
    RelevantW.polyAlloc m r (GramRealizeW.NB r (RelevantW.HQ m H)) (relCount r) H +
    NormsW.time (relCount r) m (ShortestShellW.βR r m H) (ShortestShellW.βR r m H) +
    NormsW.alloc (relCount r) m (ShortestShellW.βR r m H) (ShortestShellW.βR r m H) +
    SelectW.time (relCount r) (Proj.formDigits m (ShortestShellW.βR r m H)) +
    SelectW.alloc (relCount r) (Proj.formDigits m (ShortestShellW.βR r m H)) +
    ZeroVecW.time m + ZeroVecW.alloc m +
    Form.time m (ShortestShellW.βR r m H) (ShortestShellW.βR r m H) +
    Form.alloc m (ShortestShellW.βR r m H) (ShortestShellW.βR r m H) +
    2 * citedPolyBound c (SpanBasisW.augSize (relCount r) m (shellSize m r H)) +
    HNFW.polyTime (relCount r) (m + relCount r)
      (SpanBasisW.augSize (relCount r) m (shellSize m r H)) +
    HNFW.polyAlloc (relCount r) (m + relCount r)
      (SpanBasisW.augSize (relCount r) m (shellSize m r H)) +
    SpanBasisW.polyTime (relCount r) m (shellSize m r H) +
    SpanBasisW.polyAlloc (relCount r) m (shellSize m r H) + 90

/-- The shell of `L` has at most `2 (2^{|L|} - 1)` vectors. -/
theorem length_shellOf_le_relCount {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)}
    (hM : M.PosDef) (hL : LinearIndependent ℚ L.get) :
    (shellOf VO M L).length ≤ relCount L.length :=
  (shortestShellF_sublist VO M L _).length_le.trans (by
    rw [relevantF, List.length_map]; exact RelevantW.length_run_le hM hL VO)

/-- The shell vectors of `L` have entries of height at most `relHt m |L| (sideH M L)`. -/
theorem ht_mem_shellOf_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)}
    (hM : M.PosDef) (hL : LinearIndependent ℚ L.get) {v : Vec m} (hv : v ∈ shellOf VO M L)
    (j : Fin m) : ht (v j) ≤ relHt m L.length (sideH M L) :=
  ShortestShellW.ht_relevant_le hM hL
    (fun i j => (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _))
    (htPts_le_iff.1 (le_max_right _ _)) VO ((shortestShellF_sublist VO M L _).subset hv) j

/-- The height bound of the projection data is at most the input heights plus the shell heights:
`quotH M L (shellOf VO M L) ≤ sideH M L + relHt m |L| (sideH M L)`. -/
theorem quotH_shellOf_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)}
    (hM : M.PosDef) (hL : LinearIndependent ℚ L.get) :
    quotH M L (shellOf VO M L) ≤ sideH M L + relHt m L.length (sideH M L) := by
  have h : htPts (shellOf VO M L) ≤ relHt m L.length (sideH M L) :=
    htPts_le_iff.2 fun v hv j => ht_mem_shellOf_le hM hL hv j
  unfold quotH sideH at *
  omega

/-- **The bound of one side**: the [MV13] contract's bound at the actual call argument (time and
allocation) plus the explicit part `sidePoly`, in the dimension, the rank `|L|`, `2^{|L|}` and the
height `sideH M L` of the entries of `M` and `L`. -/
theorem sideTime_le (CV : VoronoiCode VO) (CH : SquareHNFCode O) {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)} (hM : M.PosDef)
    (hL : LinearIndependent ℚ L.get) :
    sideTime CV CH M L ≤ 2 * RelevantW.callBound CV M L + sidePoly CH.c m L.length (sideH M L) := by
  have hGH : ∀ i j, ht (M i j) ≤ sideH M L := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have hLH : ∀ v ∈ L, ∀ j, ht (v j) ≤ sideH M L := htPts_le_iff.1 (le_max_right _ _)
  have h₁ := ShortestShellW.time_le_bound CV hM hL hGH hLH
  have h₂ := ShortestShellW.alloc_le_bound CV hM hL hGH hLH
  have hXlen := length_shellOf_le_relCount (VO := VO) hM hL
  have hS : SpanBasisW.ratVecListSize (shellOf VO M L) ≤ shellSize m L.length (sideH M L) := by
    refine (SectionsW.ratVecListSize_le (fun v hv j => ht_mem_shellOf_le hM hL hv j)).trans ?_
    have := Nat.mul_le_mul_right (m * (2 * relHt m L.length (sideH M L))) hXlen
    unfold shellSize; omega
  have h₃ := SectionsW.spanTime_le CH hXlen hS
  have h₄ := SectionsW.spanAlloc_le CH hXlen hS
  have h₅ := SectionsW.callBound_intRows_le CH hXlen hS
  unfold sideTime sidePoly
  simp only [relCount, relHt, shellSize] at h₁ h₂ h₃ h₄ h₅ ⊢
  omega

/-- The squared minimum has at most `sqMinBits m |L| (sideH M L)` bits. -/
theorem ratBits_sqMinF_le {m : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)}
    (hM : M.PosDef) (hL : LinearIndependent ℚ L.get) :
    ratBits (sqMinF VO M L) ≤ sqMinBits m L.length (sideH M L) := by
  have hGH : ∀ i j, ht (M i j) ≤ sideH M L + relHt m L.length (sideH M L) := fun i j =>
    ((htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)).trans (Nat.le_add_right _ _)
  have hu : ∀ i, ht (((shellOf VO M L).headD 0) i) ≤
      sideH M L + relHt m L.length (sideH M L) := by
    intro i
    rcases hS : shellOf VO M L with _ | ⟨a, S'⟩
    · simp only [List.headD_nil, Pi.zero_apply, SingleExponentialLIP.ht_zero, relHt]
      omega
    · have ha : a ∈ shellOf VO M L := by rw [hS]; exact List.mem_cons_self
      simp only [List.headD_cons]
      exact (ht_mem_shellOf_le hM hL ha i).trans (Nat.le_add_left _ _)
  have h := ht_form_le hGH hu hu
  unfold sqMinF
  exact (SectionsW.ratBits_le_two_mul_ht _).trans (by unfold sqMinBits; omega)

/-- The explicit bound of the comparison of the squared minima of two sides. -/
def cmpPoly (m r H m' r' H' : ℕ) : ℕ :=
  RatCmp.time (sqMinBits m r H + sqMinBits m' r' H') +
    RatCmp.alloc (sqMinBits m r H + sqMinBits m' r' H')

/-- **The bound of the comparison** of the squared minima. -/
theorem cmpCost_le {m m' : ℕ} {M : Matrix (Fin m) (Fin m) ℚ} {L : List (Vec m)}
    {M' : Matrix (Fin m') (Fin m') ℚ} {L' : List (Vec m')} (hM : M.PosDef)
    (hL : LinearIndependent ℚ L.get) (hM' : M'.PosDef) (hL' : LinearIndependent ℚ L'.get) :
    cmpCost (sqMinF VO M L) (sqMinF VO M' L') ≤
      cmpPoly m L.length (sideH M L) m' L'.length (sideH M' L') := by
  have h₁ := ratBits_sqMinF_le (VO := VO) hM hL
  have h₂ := ratBits_sqMinF_le (VO := VO) hM' hL'
  have h₃ := SelectW.cmp_time_le (Nat.add_le_add h₁ h₂)
  have h₄ : RatCmp.alloc (ratBits (sqMinF VO M L) + ratBits (sqMinF VO M' L')) ≤
      RatCmp.alloc (sqMinBits m L.length (sideH M L) + sqMinBits m' L'.length (sideH M' L')) := by
    unfold RatCmp.alloc; omega
  unfold cmpCost cmpPoly
  omega

/-- **The bound of a level** on independent bases `B`, `B'`. -/
theorem levelTime_le (CV : VoronoiCode VO) (CH : SquareHNFCode O) {B : List (Vec n)}
    {B' : List (Vec n')} (hG : G.PosDef) (hG' : G'.PosDef) (hB : LinearIndependent ℚ B.get)
    (hB' : LinearIndependent ℚ B'.get) :
    levelTime CV CH G G' B B' ≤
      2 * RelevantW.callBound CV G B + 2 * RelevantW.callBound CV G' B' +
        sidePoly CH.c n B.length (sideH G B) + sidePoly CH.c n' B'.length (sideH G' B') +
        cmpPoly n B.length (sideH G B) n' B'.length (sideH G' B') + 100 := by
  have h₁ := sideTime_le CV CH hG hB
  have h₂ := sideTime_le CV CH hG' hB'
  have h₃ := cmpCost_le (VO := VO) hG hB hG' hB'
  unfold levelTime levelDataTime
  omega

/-- **The closed-form bound of the start code**: the backward pass on no level, the [MV13]
contract's bounds at the actual call arguments, and explicit functions of `n`, `n'`, `|B|`,
`|B'|`, `2^{|B|}`, `2^{|B'|}`, the heights `sideH G B`, `sideH G' B'` and the [KB79] constant. -/
theorem startTime_le (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G')
    (w : ℕ) {B : List (Vec n)} {B' : List (Vec n')} (hG : G.PosDef) (hG' : G'.PosDef)
    (hB : LinearIndependent ℚ B.get) (hB' : LinearIndependent ℚ B'.get) :
    startTime CV CH U w (B, B') ≤ U.time w [] +
      2 * RelevantW.callBound CV G B + 2 * RelevantW.callBound CV G' B' +
        sidePoly CH.c n B.length (sideH G B) + sidePoly CH.c n' B'.length (sideH G' B') +
        cmpPoly n B.length (sideH G B) n' B'.length (sideH G' B') + 170 := by
  have := levelTime_le CV CH hG hG' hB hB'
  unfold startTime advanceTime
  dsimp only
  omega

/-- The explicit bound of the projected basis of `k` vectors away from `r` shell vectors, for
heights at most `H` and the [KB79] constant `c` (from `ProjBasisW.time_le` and `alloc_le`). -/
def quotPoly (c m k r H : ℕ) : ℕ :=
  2 * citedPolyBound c (SpanBasisW.augSize k m (ProjBasisW.projSize m k r H)) +
    ProjBasisW.polyTime m k r H + ProjBasisW.polyAlloc m k r H

/-- **The bound of a projected basis.** -/
theorem quotCost_le (CH : SquareHNFCode O) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ)
    (L X : List (Vec m)) : quotCost CH M L X ≤ quotPoly CH.c m L.length X.length (quotH M L X) := by
  have hG : ∀ i j, ht (M i j) ≤ quotH M L X := fun i j =>
    (htMat_le_iff.1 le_rfl i j).trans (le_max_left _ _)
  have hB : ∀ b ∈ L, ∀ j, ht (b j) ≤ quotH M L X := fun b hb j =>
    (htPts_le_iff.1 le_rfl b hb j).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hW : ∀ v ∈ X, ∀ j, ht (v j) ≤ quotH M L X := fun v hv j =>
    (htPts_le_iff.1 le_rfl v hv j).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₁ := ProjBasisW.time_le CH hG hB hW
  have h₂ := ProjBasisW.alloc_le CH hG hB hW
  unfold quotCost quotPoly
  omega

/-- The resume code on the answer `none` takes `30` instructions and cells. -/
theorem resumeTime_none (CV : VoronoiCode VO) (CH : SquareHNFCode O)
    (U : UnwindCode R PF VO G G') (w : ℕ) (s : LatticeCoState n n') :
    resumeTime CV CH U w s none = 30 := rfl

/-- **The closed-form bound of the resume code** on `some C`: the projected bases of the state's
bases away from their shells (`quotPoly`, at the heights of `G`, the bases and the shells; see
`quotH_shellOf_le` and `length_shellOf_le_relCount`), the backward pass on the new list of
finished levels, and the bound of the next level (`levelTime_le`) on the projected bases
`Bᵢ₊₁ = quotientF (hermiteOf O) VO G s.B`, `B'ᵢ₊₁` (at most `|s.B|`, `|s.B'|` vectors,
`length_quotientF_le`; their heights are those of the chain bases, Lemma 20). -/
theorem resumeTime_le (CV : VoronoiCode VO) (CH : SquareHNFCode O) (U : UnwindCode R PF VO G G')
    (w : ℕ) (s : LatticeCoState n n') (C : CosetF n n') (hG : G.PosDef) (hG' : G'.PosDef) :
    resumeTime CV CH U w s (some C) ≤
      quotPoly CH.c n s.B.length (shellOf VO G s.B).length (quotH G s.B (shellOf VO G s.B)) +
      quotPoly CH.c n' s.B'.length (shellOf VO G' s.B').length
        (quotH G' s.B' (shellOf VO G' s.B')) +
      U.time w ((C, s.B, s.B') :: s.acc) +
      2 * RelevantW.callBound CV G (quotientF (hermiteOf O) VO G s.B) +
      2 * RelevantW.callBound CV G' (quotientF (hermiteOf O) VO G' s.B') +
      sidePoly CH.c n (quotientF (hermiteOf O) VO G s.B).length
        (sideH G (quotientF (hermiteOf O) VO G s.B)) +
      sidePoly CH.c n' (quotientF (hermiteOf O) VO G' s.B').length
        (sideH G' (quotientF (hermiteOf O) VO G' s.B')) +
      cmpPoly n (quotientF (hermiteOf O) VO G s.B).length
        (sideH G (quotientF (hermiteOf O) VO G s.B))
        n' (quotientF (hermiteOf O) VO G' s.B').length
        (sideH G' (quotientF (hermiteOf O) VO G' s.B')) + 240 := by
  have h₁ := quotCost_le CH G s.B (shellOf VO G s.B)
  have h₂ := quotCost_le CH G' s.B' (shellOf VO G' s.B')
  have h₃ := levelTime_le CV CH hG hG' (linearIndependent_quotientF (hermiteOf O) VO G s.B)
    (linearIndependent_quotientF (hermiteOf O) VO G' s.B')
  simp only [resumeTime, quotTime, advanceTime]
  omega

end Bounds

end LatticeCoW

end SingleExponentialLIP.WordRAM
