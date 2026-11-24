import SingleExponentialLIP.WordRAM.Machine.ShellCo
import SingleExponentialLIP.Algorithm.Step5Co

/-!
# Step 5 of `Shell_D` as word-RAM transitions (start and level phase)

`Algorithm/Step5Co.lean` presents Step 5 of the finite comparison `Shell_D(X, X')` of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* (§3.3, "Spanning
stars": the greedy pivots of Eq. (15), the cosets `M_{i,z'}` of Eq. (16), the cosets `C_w` of
Eq. (17) and their union by Lemma 17, in the proof of Proposition 2) as a coroutine
`step5Co PF MO HO G G'` with first-order states. This file implements its transitions on the word
RAM (Level W) as a `TransitionCode` for the explicit-stack driver of `WordRAM/Machine/Driver.lean`,
so that it can be supplied as `ShellCoW.SubCodes.T5` (`subCodes`). The start (with the frame and
the greedy pivots) and the level phase are implemented and proved; the computation of the level
comparisons themselves and the tuple phase are parameters with contracts (see "Status").

## Representations

* `FrameAt G G'` (`Step5CoFrame`): a 14-cell record `[D, →X, →X', →ρ, →ρ', →zs, →T, →T', →s, →s',
  →Z', →zsI, →Z'I, rank]` with the greedy pivots `zs = greedyPivotsF G X ρ` and, computed once at the
  start for the later transitions, the correlation tables, thresholds, eligible target pivots, the
  indices of `zs` in `X` and of `Z'` in `X'` (`IdxArrAt`) and `rankF (starsOfF G X ρ s zs)`.
* `TripChainAt G G' fr`: the remaining level comparisons as a linked list of 7-cell nodes whose first
  six cells are the shell request `step5CoShellReq G G' fr q` in the format of `LatticeCoW.ReqAt`
  (so a node is its request), the seventh the next node (`0` ends the list).
* `AnsChainAt`: the stored answers as a linked list `[→Y, →Y', →a, →next]` (`OptCosetAt` answers).
* `StateAt G G' StarAt` (`stateRep`): `level fr ans q rest` is `[0, →fr, →ans, →(q :: rest)]`; a state
  `star …` is `[1, →s]` with `s` in the representation `StarAt` of the tuple phase.
* Arguments: `ShellCoW.Step5ArgAt` (`argRep`), exactly the records written by the shell step.

## Parameters

* `Compat R G G'`: the environment holds `G`, `G'`; answers are `OptCosetAt`; requests in the format
  of `LatticeCoW.ReqAt` are requests (`compat_coRep`; `Compat.toShell`).
* `TriplesCode G G'`: from a frame, the chain of the level comparisons `step5CoTriples G G' fr`
  with their requests (`TripChainAt`), within an arbitrary time function.
* `TupleCode R PF MO HO G G'`: the tuple phase, as two contracts: entering it at the end of the level
  phase (`step5CoLevels PF MO HO G G' fr ans []`: the table of the cosets `M_{z,z'}`, the candidate
  tuples, the tuple loop, possibly finishing with the merge) and resuming a state `star …`
  (`step5CoResume`); its outcomes are `YieldAt` records in `stateRep G G' StarAt`.
* `PrepCode G G'` (the frame and the level comparisons together; `PrepW.prepCodeOf TC` builds one
  from `FrameW` and a `TriplesCode`).

## Programs

* Building blocks: `RankW` (`rankF L`, through the elimination front of `DichotomyW.Block`),
  `ConcatW` (`A ++ B`), `VSnocW` (`A ++ [v]`), `ISnocW` (indices), `IdxOfW` (the indices in `X` of
  a sublist given by shared pointers, as produced by `EligibleW`), `SideW` (the correlation table,
  threshold, eligible pivots and their indices of one shell).
* `GreedyW`: **the greedy pivots of Eq. (15)**, refining `greedyPivotsF` exactly: `d = rankF X`,
  then `d + 1` rounds (`step`/`round`), each testing `d ≤ 2 rankF T`, searching the first maximizer
  of `dim (T + U_z)` over the eligible pivots in one pass (`search`/`cand`, `BestInv`,
  `firstMaxF_eq_of_best`) and appending it if it enlarges `T` (`pick`/`append`); Level-F step lemmas
  `greedyAuxF_stop`, `greedyAuxF_none`, `greedyAuxF_some`, `greedyAuxF_reject`.
* `FrameW`: the arguments and environment, `SideW` on `X` and on `X'`, `GreedyW`, the frame record.
* Transitions: `start` (`prep1`, then `callRec` with no stored answer, or `enter1` when there is no
  level comparison), `levelResume` (store the answer with `ansNode`, then the next request or
  `enter1`), `resume` (by the tag: `levelResume` or the tuple phase's resume code `starRes1`).

## Main results

* `start_exec`, `resume_exec`, `levelResume_exec`: the contracts of the transitions, refining
  `step5CoStart` and `step5CoResume` exactly (no hypothesis on the answers).
* **`transitionCodeOf hR P T : TransitionCode R (step5Co PF MO HO G G')`** and
  **`transitionCode hR TC T := transitionCodeOf hR (PrepW.prepCodeOf TC) T`**, with
  `transitionCode_startTime` (`FrameW.time G G' a + TC.time w fr + 20 + startTail … + 30`) and
  `transitionCode_resumeTime`; `subCodes` (for `ShellCoW.SubCodes`), `coRepTransitionCode`.
* `GreedyW.exec`, `FrameW.exec`, `SideW.exec`, `RankW.exec`, `IdxOfW.exec`, … with explicit `time`
  and `alloc` functions at the bit bound `fβ G G' a = 2 · dataHt G G' a` of the data (heights of
  `G`, `G'`, `X`, `X'`, `ρ`, `ρ'`).
* Level F, toward a `TriplesCode`: `levelF_ne_nil_of_mem_levelValuesF` (the centered levels of the
  requests are nonempty) and `rDTest_iff_of_levelTestF` (under the level test, the center-norm test of
  `step5LevelTriplesF` is the test of `R_D` computed by `BaseCosetsW.RDPreW`).

## Status

* Proved: the representations, the level phase, the dispatch to the tuple phase, the frame with
  the greedy pivots of Eq. (15), and the assembled transition code.
* Parameters (not yet at Level W): the level comparisons (`TriplesCode`: the level tests, the tests
  of `R_D` via `BaseCosetsW.RDPreW`, the centered levels and `headRho2F` per triple) and the tuple
  phase (`TupleCode`: the table with the named gluing of Lemma 5, the candidate tuples, the rank
  test, the star lattice requests on `projBasis`, the point filter, the rebase, and the merge
  `CosetMergeW.MergeW`).
* No Level-F definition was changed.

## Notes

* Hazard of shared outputs (`docs/BIGNUM_BRIEF.md`): every record is written at the frontier after
  the programs whose outputs it references, chains are built by prepending, arrays are copied fresh
  (`ArrayCopy`), and no cell is reserved across a call; memory below the initial frontier is never
  written.
* The costs are stated at the actual data (lengths and the bit bound `fβ`); the time functions of
  the transitions also bound the cells allocated, as `CitedRun` requires.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace Step5CoW

open Algorithm

variable {n n' : ℕ}

/-! ### What Step 5 needs of the shared representations -/

/-- **What Step 5 needs of the shared representations** `R`: the environment holds `G` and `G'`
(`LatticeCoW.EnvAt`); answers are optional cosets (`OptCosetAt`), read and written; and the requests
it issues, written in the request format of `LatticeCoW` (`[1, D, →Y, →ρ, →Y', →ρ']` for a finite
call, `[0, →B, →B']` with independent bases for a lattice call), are requests.
`LatticeCoW.coRep G G'` meets it (`compat_coRep`). -/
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
  /-- Requests in the format of `LatticeCoW.ReqAt` are requests. -/
  req : ∀ {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} {rq : Req n n'}, LatticeCoW.ReqAt w m p rq f →
    R.ReqAt.At w m p rq f

/-- The shared representations `LatticeCoW.coRep G G'` meet the requirements of Step 5. -/
theorem compat_coRep (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    Compat (LatticeCoW.coRep G G') G G' where
  env h := h
  ans h := h
  ans_mk h := h
  req h := h

/-- Step 5's requirements contain those of the shell step (`ShellCoW.Compat`). -/
theorem Compat.toShell {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') : ShellCoW.Compat R G G' where
  env := hR.env
  ans := hR.ans
  ans_mk := hR.ans_mk
  lattice h0 hp h1 h2 i1 i2 := hR.req ⟨h0, hp, h1, h2, i1, i2⟩

/-! ### Memory representations -/

/-- **Indices of a sublist** at `q`: the cell `q` holds `|Z|` and the cell `q + 1 + k` an index
`j < |X|` with `X[j] = Z[k]`, all below `f`. -/
def IdxArrAt (m : ℕ → ℕ) (q : ℕ) (X Z : List (Vec n)) (f : ℕ) : Prop :=
  q + Z.length < f ∧ m q = Z.length ∧
    ∀ (k : ℕ) (hk : k < Z.length), ∃ hj : m (q + 1 + k) < X.length, X[m (q + 1 + k)] = Z[k]

/-- **The frame of a Step 5 call** at `p`, for the Gram matrices `G`, `G'`: the block `D` in the
cell `p`, then pointers to `X`, `X'` (`VecListAt`), `ρ`, `ρ'` (`RatAt`) and the pivots `zs`
(`VecListAt`) in the cells `p + 1, …, p + 5`; then data computed once at the start and kept for
the later transitions: the correlation tables `corrTable G X ρ`, `corrTable G' X' ρ'`
(`RatTableAt`, cells `p + 6`, `p + 7`), the thresholds `s = thresholdF G X ρ`,
`s' = thresholdF G' X' ρ'` (`RatAt`, `p + 8`, `p + 9`), the eligible target pivots
`Z' = eligibleF G' X' ρ' s'` (`VecListAt`, `p + 10`), the indices of the pivots in `X` and of `Z'`
in `X'` (`IdxArrAt`, `p + 11`, `p + 12`), and the number `rankF (starsOfF G X ρ s zs)` (`p + 13`).
The pivots are the greedy pivots of Eq. (15) (`greedyPivotsF`). All cells are below `f`. -/
def FrameAt (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ)
    (m : ℕ → ℕ) (p : ℕ) (fr : Step5CoFrame n n') (f : ℕ) : Prop :=
  p + 13 < f ∧ fr.zs = greedyPivotsF G fr.X fr.rho2 ∧ m p = fr.D ∧
    VecListAt w m (m (p + 1)) fr.X.get f ∧ VecListAt w m (m (p + 2)) fr.X'.get f ∧
    RatAt w m (m (p + 3)) fr.rho2 f ∧ RatAt w m (m (p + 4)) fr.rho2' f ∧
    VecListAt w m (m (p + 5)) fr.zs.get f ∧
    RatTableAt w m (m (p + 6)) (ShellW.corrTable G fr.X fr.rho2) f ∧
    RatTableAt w m (m (p + 7)) (ShellW.corrTable G' fr.X' fr.rho2') f ∧
    RatAt w m (m (p + 8)) (thresholdF G fr.X fr.rho2) f ∧
    RatAt w m (m (p + 9)) (thresholdF G' fr.X' fr.rho2') f ∧
    VecListAt w m (m (p + 10)) (eligibleF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2')).get f ∧
    IdxArrAt m (m (p + 11)) fr.X fr.zs f ∧
    IdxArrAt m (m (p + 12)) fr.X' (eligibleF G' fr.X' fr.rho2' (thresholdF G' fr.X' fr.rho2')) f ∧
    m (p + 13) = rankF (starsOfF G fr.X fr.rho2 (thresholdF G fr.X fr.rho2) fr.zs)

/-- **The level comparisons still to make** as a linked list at `p`, for the frame `fr`: the
address `0` for the empty list; otherwise a block of seven cells at `p > 0` whose first six cells
are the shell request of the comparison `q` in the format of `LatticeCoW.ReqAt`
(`[1, D, →Y, →ρ_Y, →Y', →ρ_Y']`, `step5CoShellReq G G' fr q`), so that the block is the request
itself, and whose last cell `p + 6` points to the rest of the list. -/
def TripChainAt (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step5CoFrame n n') (w : ℕ) (m : ℕ → ℕ) : ℕ → List (ℕ × Vec n' × ℚ) → ℕ → Prop
  | p, [], _ => p = 0
  | p, q :: qs, f => 0 < p ∧ p + 6 < f ∧ LatticeCoW.ReqAt w m p (step5CoShellReq G G' fr q) f ∧
      TripChainAt G G' fr w m (m (p + 6)) qs f

/-- **The stored answers** of the level phase as a linked list at `p`: the address `0` for the
empty list; otherwise a block `[→Y, →Y', →a, →rest]` at `p > 0` with the key `(Y, Y')`
(`VecListAt`), the answer `a` (`OptCosetAt`) and the rest of the list. -/
def AnsChainAt (w : ℕ) (m : ℕ → ℕ) : ℕ → Step5CoAnswers n n' → ℕ → Prop
  | p, [], _ => p = 0
  | p, e :: es, f => 0 < p ∧ p + 3 < f ∧ VecListAt w m (m p) e.1.1.get f ∧
      VecListAt w m (m (p + 1)) e.1.2.get f ∧ OptCosetAt w m (m (p + 2)) e.2 f ∧
      AnsChainAt w m (m (p + 3)) es f

/-- **A suspended Step 5** at `p`, for the Gram matrices `G`, `G'` and a representation `StarAt`
of the states of the tuple phase: the state `level fr ans q rest` is the block
`[0, →fr, →ans, →(q :: rest)]` (`FrameAt`, `AnsChainAt`, `TripChainAt`); a state `star …` is the
wrapper `[1, →s]` with the state `s` itself in the representation `StarAt`. All below `f`. -/
def StateAt (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (StarAt : MemRep (Step5CoState n n')) (w : ℕ) (m : ℕ → ℕ) (p : ℕ) :
    Step5CoState n n' → ℕ → Prop
  | .level fr ans q rest, f => p + 3 < f ∧ m p = 0 ∧ FrameAt G G' w m (m (p + 1)) fr f ∧
      AnsChainAt w m (m (p + 2)) ans f ∧ TripChainAt G G' fr w m (m (p + 3)) (q :: rest) f
  | .star fr Mt Cs ws Gw rest, f => p + 1 < f ∧ m p = 1 ∧
      StarAt.At w m (m (p + 1)) (.star fr Mt Cs ws Gw rest) f

section Frame

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

/-- **Frame.** An index array below `f` stays valid when memory below `f` is unchanged. -/
theorem IdxArrAt.mono_mem {q : ℕ} {X Z : List (Vec n)} (h : IdxArrAt m q X Z f)
    (hm : ∀ b < f, m' b = m b) : IdxArrAt m' q X Z f := by
  obtain ⟨hq, hlen, hZ⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hlen], fun k hk => ?_⟩
  rw [hm (q + 1 + k) (by omega)]
  exact hZ k hk

/-- Raising the bound keeps an index array valid. -/
theorem IdxArrAt.mono {q f' : ℕ} {X Z : List (Vec n)} (h : IdxArrAt m q X Z f) (hf : f ≤ f') :
    IdxArrAt m q X Z f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2⟩

/-- **Frame.** A frame record below `f` stays valid when memory below `f` is unchanged. -/
theorem FrameAt.mono_mem {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {p : ℕ} {fr : Step5CoFrame n n'} (h : FrameAt G G' w m p fr f)
    (hm : ∀ b < f, m' b = m b) : FrameAt G G' w m' p fr f := by
  obtain ⟨hp, hz, hD, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨hp, hz, by rw [hm p (by omega), hD], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hm (p + 13) hp, h13]⟩
  · rw [hm (p + 1) (by omega)]; exact h1.mono_mem hm
  · rw [hm (p + 2) (by omega)]; exact h2.mono_mem hm
  · rw [hm (p + 3) (by omega)]; exact h3.mono_mem hm
  · rw [hm (p + 4) (by omega)]; exact h4.mono_mem hm
  · rw [hm (p + 5) (by omega)]; exact h5.mono_mem hm
  · rw [hm (p + 6) (by omega)]; exact h6.mono_mem hm
  · rw [hm (p + 7) (by omega)]; exact h7.mono_mem hm
  · rw [hm (p + 8) (by omega)]; exact h8.mono_mem hm
  · rw [hm (p + 9) (by omega)]; exact h9.mono_mem hm
  · rw [hm (p + 10) (by omega)]; exact h10.mono_mem hm
  · rw [hm (p + 11) (by omega)]; exact h11.mono_mem hm
  · rw [hm (p + 12) (by omega)]; exact h12.mono_mem hm

/-- Raising the bound keeps a frame record valid. -/
theorem FrameAt.mono {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {p f' : ℕ} {fr : Step5CoFrame n n'} (h : FrameAt G G' w m p fr f) (hf : f ≤ f') :
    FrameAt G G' w m p fr f' := by
  obtain ⟨hp, hz, hD, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨by omega, hz, hD, Proj.vecListAt_mono h1 hf, Proj.vecListAt_mono h2 hf, h3.mono hf,
    h4.mono hf, Proj.vecListAt_mono h5 hf, h6.mono hf, h7.mono hf, h8.mono hf, h9.mono hf,
    Proj.vecListAt_mono h10 hf, h11.mono hf, h12.mono hf, h13⟩

/-- **Frame.** A chain of level comparisons below `f` stays valid when memory below `f` is
unchanged. -/
theorem TripChainAt.mono_mem {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {fr : Step5CoFrame n n'} (hm : ∀ b < f, m' b = m b) :
    ∀ {p : ℕ} {qs : List (ℕ × Vec n' × ℚ)}, TripChainAt G G' fr w m p qs f →
      TripChainAt G G' fr w m' p qs f
  | _, [], h => h
  | p, q :: qs, h => by
    obtain ⟨hp0, hp, hr, hrest⟩ := h
    refine ⟨hp0, hp, LatticeCoW.ReqAt.mono_mem hr hm, ?_⟩
    rw [hm (p + 6) hp]
    exact TripChainAt.mono_mem hm hrest

/-- Raising the bound keeps a chain of level comparisons valid. -/
theorem TripChainAt.mono {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {fr : Step5CoFrame n n'} {f' : ℕ} (hf : f ≤ f') :
    ∀ {p : ℕ} {qs : List (ℕ × Vec n' × ℚ)}, TripChainAt G G' fr w m p qs f →
      TripChainAt G G' fr w m p qs f'
  | _, [], h => h
  | _, _ :: _, h => ⟨h.1, by have := h.2.1; omega, LatticeCoW.ReqAt.mono h.2.2.1 hf,
      TripChainAt.mono hf h.2.2.2⟩

/-- **Frame.** A chain of stored answers below `f` stays valid when memory below `f` is
unchanged. -/
theorem AnsChainAt.mono_mem (hm : ∀ b < f, m' b = m b) :
    ∀ {p : ℕ} {ans : Step5CoAnswers n n'}, AnsChainAt w m p ans f → AnsChainAt w m' p ans f
  | _, [], h => h
  | p, e :: es, h => by
    obtain ⟨hp0, hp, h1, h2, h3, hrest⟩ := h
    refine ⟨hp0, hp, ?_, ?_, ?_, ?_⟩
    · rw [hm p (by omega)]; exact h1.mono_mem hm
    · rw [hm (p + 1) (by omega)]; exact h2.mono_mem hm
    · rw [hm (p + 2) (by omega)]; exact OptCosetAt.mono_mem h3 hm
    · rw [hm (p + 3) hp]; exact AnsChainAt.mono_mem hm hrest

/-- Raising the bound keeps a chain of stored answers valid. -/
theorem AnsChainAt.mono {f' : ℕ} (hf : f ≤ f') :
    ∀ {p : ℕ} {ans : Step5CoAnswers n n'}, AnsChainAt w m p ans f → AnsChainAt w m p ans f'
  | _, [], h => h
  | _, _ :: _, h => ⟨h.1, by have := h.2.1; omega, Proj.vecListAt_mono h.2.2.1 hf,
      Proj.vecListAt_mono h.2.2.2.1 hf, OptCosetAt.mono h.2.2.2.2.1 hf,
      AnsChainAt.mono hf h.2.2.2.2.2⟩

/-- **Frame.** A suspended Step 5 below `f` stays valid when memory below `f` is unchanged. -/
theorem StateAt.mono_mem {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {StarAt : MemRep (Step5CoState n n')} {p : ℕ} {s : Step5CoState n n'}
    (h : StateAt G G' StarAt w m p s f) (hm : ∀ b < f, m' b = m b) :
    StateAt G G' StarAt w m' p s f := by
  cases s with
  | level fr ans q rest =>
    obtain ⟨hp, h0, h1, h2, h3⟩ := h
    refine ⟨hp, by rw [hm p (by omega), h0], ?_, ?_, ?_⟩
    · rw [hm (p + 1) (by omega)]; exact h1.mono_mem hm
    · rw [hm (p + 2) (by omega)]; exact AnsChainAt.mono_mem hm h2
    · rw [hm (p + 3) hp]; exact TripChainAt.mono_mem hm h3
  | star fr Mt Cs ws Gw rest =>
    obtain ⟨hp, h1, hs⟩ := h
    exact ⟨hp, by rw [hm p (by omega), h1], by rw [hm (p + 1) hp]; exact StarAt.mono_mem hs hm⟩

/-- Raising the bound keeps a suspended Step 5 valid. -/
theorem StateAt.mono {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {StarAt : MemRep (Step5CoState n n')} {p f' : ℕ} {s : Step5CoState n n'}
    (h : StateAt G G' StarAt w m p s f) (hf : f ≤ f') : StateAt G G' StarAt w m p s f' := by
  cases s with
  | level fr ans q rest =>
    obtain ⟨hp, h0, h1, h2, h3⟩ := h
    exact ⟨by omega, h0, h1.mono hf, AnsChainAt.mono hf h2, TripChainAt.mono hf h3⟩
  | star fr Mt Cs ws Gw rest =>
    obtain ⟨hp, h1, hs⟩ := h
    exact ⟨by omega, h1, StarAt.mono hs hf⟩

end Frame

/-- The arguments `(D, X, X', ρ, ρ')` of Step 5 (`ShellCoW.Step5ArgAt`) as a `MemRep`. -/
def argRep : MemRep (Machine.Step5Args n n') :=
  ⟨ShellCoW.Step5ArgAt, ShellCoW.Step5ArgAt.mono_mem, ShellCoW.Step5ArgAt.mono⟩

/-- The suspended states of Step 5 as a `MemRep`. -/
def stateRep (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (StarAt : MemRep (Step5CoState n n')) : MemRep (Step5CoState n n') :=
  ⟨StateAt G G' StarAt, StateAt.mono_mem, StateAt.mono⟩

/-! ### The parameters: the preparation and the tuple phase -/

/-- **Word-RAM code for the preparation of Step 5** (the part of `step5CoStart` before the first
request), as a contract: from a pointer `pa` to the arguments `a = (D, X, X', ρ, ρ')`
(`ShellCoW.Step5ArgAt`) and the environment `G`, `G'` (`LatticeCoW.EnvAt`) below the frontier `f`,
it writes the frame `step5CoFrameOf G a` (`FrameAt`, address in `pfr`) and the chain of the level
comparisons `step5CoTriples G G' (step5CoFrameOf G a)` with their shell requests (`TripChainAt`,
address in `ptr`), within `time w a` instructions; `env`, `beta` and `half` are preserved. -/
structure PrepCode (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the arguments. -/
  pa : Fin r
  /-- A pointer to the environment (preserved). -/
  env : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: the address of the frame. -/
  pfr : Fin r
  /-- Output: the address of the chain of level comparisons. -/
  ptr : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pa, env, beta, half, frontier, pfr, ptr].Nodup
  /-- The instruction bound. -/
  time : ℕ → Machine.Step5Args n n' → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {f : ℕ} {a : Machine.Step5Args n n'}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    LatticeCoW.EnvAt G G' w x.mem (x.regs env) f → ShellCoW.Step5ArgAt w x.mem (x.regs pa) a f →
    Fits w (f + time w a) →
    CitedRun w code x frontier [env, beta, half] f (time w a) fun y =>
      FrameAt G G' w y.mem (y.regs pfr) (step5CoFrameOf G a) (y.regs frontier) ∧
        TripChainAt G G' (step5CoFrameOf G a) w y.mem (y.regs ptr)
          (step5CoTriples G G' (step5CoFrameOf G a)) (y.regs frontier)

/-- **Word-RAM code for the tuple phase of Step 5** (the transitions of `step5Co` after the level
comparisons: the table of the cosets `M_{z,z'}`, the tuple loop with the rank test, the named
gluing (Lemma 5) and the star lattice requests, the cosets `C_w` through the point filter and the
rebase, and the final merge, Lemma 17), as a contract. `StarAt` represents the states
`star …` of the tuple phase. `enterCode`, from a frame `fr` (`FrameAt`, at `pfr`) and the stored
answers `ans` (`AnsChainAt`, at `pans`), writes the outcome `step5CoLevels PF MO HO G G' fr ans []`
of the end of the level phase; `resumeCode`, from a state `s` (`StarAt`, at `pst`) and an answer
(`pb`), writes `step5CoResume PF MO HO G G' s a`. Outcomes are `YieldAt` records whose states are in
the representation `stateRep G G' StarAt`; `env`, `beta`, `half` are preserved and the contracts
have the shape `CitedRun`. -/
structure TupleCode (R : CoRep n n') (PF : PointFilter) (MO : MembershipOracle)
    (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) where
  /-- The representation of the states of the tuple phase. -/
  StarAt : MemRep (Step5CoState n n')
  /-- The number of registers. -/
  r : ℕ
  /-- The code entering the tuple phase. -/
  enterCode : Code .standard r
  /-- The code resuming a state of the tuple phase. -/
  resumeCode : Code .standard r
  /-- Input (enter): a pointer to the frame. -/
  pfr : Fin r
  /-- Input (enter): a pointer to the stored answers. -/
  pans : Fin r
  /-- Input (resume): a pointer to the state. -/
  pst : Fin r
  /-- Input (resume): a pointer to the answer. -/
  pb : Fin r
  /-- A pointer to the environment (preserved). -/
  env : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the outcome record. -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pfr, pans, pst, pb, env, beta, half, frontier, res].Nodup
  /-- The instruction bound of `enterCode`. -/
  enterTime : ℕ → Step5CoFrame n n' → Step5CoAnswers n n' → ℕ
  /-- The instruction bound of `resumeCode`. -/
  resumeTime : ℕ → Step5CoState n n' → Ans n n' → ℕ
  /-- The contract of `enterCode`. -/
  exec_enter : ∀ {w : ℕ} (x : Data r) {f : ℕ} {fr : Step5CoFrame n n'}
    {ans : Step5CoAnswers n n'}, 2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 →
    x.regs frontier = f → R.EnvAt.At w x.mem (x.regs env) () f →
    FrameAt G G' w x.mem (x.regs pfr) fr f → AnsChainAt w x.mem (x.regs pans) ans f →
    Fits w (f + enterTime w fr ans) →
    CitedRun w enterCode x frontier [env, beta, half] f (enterTime w fr ans) fun y =>
      YieldAt R (stateRep G G' StarAt) w y.mem (y.regs res)
        (step5CoLevels PF MO HO G G' fr ans []) (y.regs frontier)
  /-- The contract of `resumeCode`. -/
  exec_resume : ∀ {w : ℕ} (x : Data r) {f : ℕ} {s : Step5CoState n n'} {a : Ans n n'}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    R.EnvAt.At w x.mem (x.regs env) () f → StarAt.At w x.mem (x.regs pst) s f →
    R.AnsAt.At w x.mem (x.regs pb) a f → Fits w (f + resumeTime w s a) →
    CitedRun w resumeCode x frontier [env, beta, half] f (resumeTime w s a) fun y =>
      YieldAt R (stateRep G G' StarAt) w y.mem (y.regs res)
        (step5CoResume PF MO HO G G' s a) (y.regs frontier)

namespace PrepCode

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The register roles of a preparation code are distinct. -/
theorem roles_ne (P : PrepCode G G') :
    P.pa ≠ P.env ∧ P.pa ≠ P.beta ∧ P.pa ≠ P.half ∧ P.pa ≠ P.frontier ∧ P.pa ≠ P.pfr ∧
    P.pa ≠ P.ptr ∧ P.env ≠ P.beta ∧ P.env ≠ P.half ∧ P.env ≠ P.frontier ∧ P.env ≠ P.pfr ∧
    P.env ≠ P.ptr ∧ P.beta ≠ P.half ∧ P.beta ≠ P.frontier ∧ P.beta ≠ P.pfr ∧ P.beta ≠ P.ptr ∧
    P.half ≠ P.frontier ∧ P.half ≠ P.pfr ∧ P.half ≠ P.ptr ∧ P.frontier ≠ P.pfr ∧
    P.frontier ≠ P.ptr ∧ P.pfr ≠ P.ptr := by
  have h := P.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- `PrepCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename (P : PrepCode G G') {r' : ℕ} {g : Fin P.r → Fin r'} (hg : g.Injective)
    {w : ℕ} (x : Data r') {f : ℕ} {a : Machine.Step5Args n n'} (hw : 2 ≤ w)
    (hbeta : x.regs (g P.beta) = radix w) (hhalf : x.regs (g P.half) = w / 2)
    (hf : x.regs (g P.frontier) = f) (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs (g P.env)) f)
    (harg : ShellCoW.Step5ArgAt w x.mem (x.regs (g P.pa)) a f) (hfit : Fits w (f + P.time w a)) :
    CitedRunIn g w P.code x P.frontier [P.env, P.beta, P.half] f (P.time w a) fun y =>
      FrameAt G G' w y.mem (y.regs P.pfr) (step5CoFrameOf G a) (y.regs P.frontier) ∧
        TripChainAt G G' (step5CoFrameOf G a) w y.mem (y.regs P.ptr)
          (step5CoTriples G G' (step5CoFrameOf G a)) (y.regs P.frontier) :=
  (P.exec (x.comap g) hw hbeta hhalf hf henv harg hfit).rename hg

end PrepCode

namespace TupleCode

variable {R : CoRep n n'} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The register roles of a tuple-phase code are distinct. -/
theorem roles_ne (T : TupleCode R PF MO HO G G') :
    T.pfr ≠ T.env ∧ T.pfr ≠ T.beta ∧ T.pfr ≠ T.half ∧ T.pfr ≠ T.frontier ∧ T.pfr ≠ T.res ∧
    T.pans ≠ T.env ∧ T.pans ≠ T.beta ∧ T.pans ≠ T.half ∧ T.pans ≠ T.frontier ∧
    T.pans ≠ T.res ∧ T.pst ≠ T.env ∧ T.pst ≠ T.beta ∧ T.pst ≠ T.half ∧ T.pst ≠ T.frontier ∧
    T.pst ≠ T.res ∧ T.pb ≠ T.env ∧ T.pb ≠ T.beta ∧ T.pb ≠ T.half ∧ T.pb ≠ T.frontier ∧
    T.pb ≠ T.res ∧ T.env ≠ T.beta ∧ T.env ≠ T.half ∧ T.env ≠ T.frontier ∧ T.env ≠ T.res ∧
    T.beta ≠ T.half ∧ T.beta ≠ T.frontier ∧ T.beta ≠ T.res ∧ T.half ≠ T.frontier ∧
    T.half ≠ T.res ∧ T.frontier ≠ T.res ∧ T.pfr ≠ T.pans ∧ T.pst ≠ T.pb := by
  have h := T.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- `TupleCode.exec_enter` for the program run on the registers chosen by an injective `g`. -/
theorem exec_enter_rename (T : TupleCode R PF MO HO G G') {r' : ℕ} {g : Fin T.r → Fin r'}
    (hg : g.Injective) {w : ℕ} (x : Data r') {f : ℕ} {fr : Step5CoFrame n n'}
    {ans : Step5CoAnswers n n'} (hw : 2 ≤ w) (hbeta : x.regs (g T.beta) = radix w)
    (hhalf : x.regs (g T.half) = w / 2) (hf : x.regs (g T.frontier) = f)
    (henv : R.EnvAt.At w x.mem (x.regs (g T.env)) () f)
    (hfr : FrameAt G G' w x.mem (x.regs (g T.pfr)) fr f)
    (hans : AnsChainAt w x.mem (x.regs (g T.pans)) ans f)
    (hfit : Fits w (f + T.enterTime w fr ans)) :
    CitedRunIn g w T.enterCode x T.frontier [T.env, T.beta, T.half] f (T.enterTime w fr ans)
      fun y => YieldAt R (stateRep G G' T.StarAt) w y.mem (y.regs T.res)
        (step5CoLevels PF MO HO G G' fr ans []) (y.regs T.frontier) :=
  (T.exec_enter (x.comap g) hw hbeta hhalf hf henv hfr hans hfit).rename hg

/-- `TupleCode.exec_resume` for the program run on the registers chosen by an injective `g`. -/
theorem exec_resume_rename (T : TupleCode R PF MO HO G G') {r' : ℕ} {g : Fin T.r → Fin r'}
    (hg : g.Injective) {w : ℕ} (x : Data r') {f : ℕ} {s : Step5CoState n n'} {a : Ans n n'}
    (hw : 2 ≤ w) (hbeta : x.regs (g T.beta) = radix w) (hhalf : x.regs (g T.half) = w / 2)
    (hf : x.regs (g T.frontier) = f) (henv : R.EnvAt.At w x.mem (x.regs (g T.env)) () f)
    (hst : T.StarAt.At w x.mem (x.regs (g T.pst)) s f)
    (hans : R.AnsAt.At w x.mem (x.regs (g T.pb)) a f) (hfit : Fits w (f + T.resumeTime w s a)) :
    CitedRunIn g w T.resumeCode x T.frontier [T.env, T.beta, T.half] f (T.resumeTime w s a)
      fun y => YieldAt R (stateRep G G' T.StarAt) w y.mem (y.regs T.res)
        (step5CoResume PF MO HO G G' s a) (y.regs T.frontier) :=
  (T.exec_resume (x.comap g) hw hbeta hhalf hf henv hst hans hfit).rename hg

end TupleCode

/-! ### Registers

The transitions run on `Fin (z + 24)`: the registers below `z` form the bank of the called
programs (`zone`), the registers `z, …, z + 23` are those below. -/

/-- First input: the arguments (start) or the suspended state (resume). -/
abbrev pa {z : ℕ} : Fin (z + 24) := ⟨z, by omega⟩
/-- Second input (resume): the answer. -/
abbrev pb {z : ℕ} : Fin (z + 24) := ⟨z + 1, by omega⟩
/-- The environment (preserved). -/
abbrev env {z : ℕ} : Fin (z + 24) := ⟨z + 2, by omega⟩
/-- The radix (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 24) := ⟨z + 3, by omega⟩
/-- `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 24) := ⟨z + 4, by omega⟩
/-- The first free address. -/
abbrev frontier {z : ℕ} : Fin (z + 24) := ⟨z + 5, by omega⟩
/-- Output: the outcome record. -/
abbrev res {z : ℕ} : Fin (z + 24) := ⟨z + 6, by omega⟩
/-- The address of the frame. -/
abbrev pfr {z : ℕ} : Fin (z + 24) := ⟨z + 7, by omega⟩
/-- The address of the current node of the chain of level comparisons. -/
abbrev ptr {z : ℕ} : Fin (z + 24) := ⟨z + 8, by omega⟩
/-- The address of the chain of stored answers. -/
abbrev pans {z : ℕ} : Fin (z + 24) := ⟨z + 9, by omega⟩
/-- The address of an inner state of the tuple phase. -/
abbrev pst {z : ℕ} : Fin (z + 24) := ⟨z + 10, by omega⟩
/-- The tag of a suspended state. -/
abbrev tag {z : ℕ} : Fin (z + 24) := ⟨z + 11, by omega⟩
/-- The address of the next node of the chain of level comparisons. -/
abbrev nxt {z : ℕ} : Fin (z + 24) := ⟨z + 12, by omega⟩
/-- Scratch. -/
abbrev ta {z : ℕ} : Fin (z + 24) := ⟨z + 13, by omega⟩
/-- Scratch. -/
abbrev tb {z : ℕ} : Fin (z + 24) := ⟨z + 14, by omega⟩
/-- Constant `0`. -/
abbrev cZero {z : ℕ} : Fin (z + 24) := ⟨z + 15, by omega⟩
/-- Constant `1`. -/
abbrev cOne {z : ℕ} : Fin (z + 24) := ⟨z + 16, by omega⟩
/-- Constant `2`. -/
abbrev cTwo {z : ℕ} : Fin (z + 24) := ⟨z + 17, by omega⟩
/-- Constant `3`. -/
abbrev cThree {z : ℕ} : Fin (z + 24) := ⟨z + 18, by omega⟩
/-- Constant `4`. -/
abbrev cFour {z : ℕ} : Fin (z + 24) := ⟨z + 19, by omega⟩
/-- Constant `6`. -/
abbrev cSix {z : ℕ} : Fin (z + 24) := ⟨z + 20, by omega⟩

/-! ### Writing records -/

/-- **A level request**: the state `[0, →fr, →ans, →(q :: rest)]` at the frontier `F` (from
`pfr`, `pans`, `ptr`) and the outcome record `[0, →q, F]` at `F + 4` (the node of `q` is its shell
request); the frontier moves to `F + 7`. -/
def callRec {z : ℕ} : Code .standard (z + 24) := ram[
  tb ← frontier; *tb ← cZero; tb ← tb + cOne; *tb ← pfr; tb ← tb + cOne; *tb ← pans;
  tb ← tb + cOne; *tb ← ptr; tb ← tb + cOne; res ← tb; *tb ← cZero; tb ← tb + cOne; *tb ← ptr;
  tb ← tb + cOne; *tb ← frontier; frontier ← tb + cOne ]

/-- The seven cells written by `callRec` at `F`. -/
def CallCells (m : ℕ → ℕ) (F pF pA pT : ℕ) : Prop :=
  m F = 0 ∧ m (F + 1) = pF ∧ m (F + 2) = pA ∧ m (F + 3) = pT ∧ m (F + 4) = 0 ∧
    m (F + 5) = pT ∧ m (F + 6) = F

/-- `callRec` writes its seven cells at the frontier `F`, within `16` instructions. -/
theorem callRec_exec {w z : ℕ} (x : Data (z + 24)) {F : ℕ} (hF : x.regs frontier = F)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (hfit : Fits w (F + 7)) :
    ∃ y, ExecWithin w callRec x y 16 ∧ y.regs res = F + 4 ∧ y.regs frontier = F + 7 ∧
      CallCells y.mem F (x.regs pfr) (x.regs pans) (x.regs ptr) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 24), j ≠ tb → j ≠ res → j ≠ frontier → y.regs j = x.regs j := by
  have hfs : ∀ i, i ≤ 7 → Fits w (F + i) := fun i hi => hfit.of_le (by omega)
  have f1 := hfs 1 (by omega)
  have f2 := hfs 2 (by omega)
  have f3 := hfs 3 (by omega)
  have f4 := hfs 4 (by omega)
  have f5 := hfs 5 (by omega)
  have f6 := hfs 6 (by omega)
  unfold callRec
  wram_exec [hF, h0, h1]
  refine ⟨by wram_simp, by wram_simp, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun a ha => by wram_simp, fun j a₁ a₂ a₃ => by wram_simp⟩ <;> wram_simp

/-- **Storing an answer**: the node `[→Y, →Y', →a, →ans]` at the frontier `F`, with the key read
off the shell request at `ptr` (its cells `ptr + 2`, `ptr + 4`), the answer at `pb` and the
stored answers at `pans`; `pans` points to the new node and the frontier moves to `F + 4`. -/
def ansNode {z : ℕ} : Code .standard (z + 24) := ram[
  ta ← ptr + cTwo; ta ← *ta; tb ← frontier; *tb ← ta;
  ta ← ptr + cFour; ta ← *ta; tb ← tb + cOne; *tb ← ta;
  tb ← tb + cOne; *tb ← pb; tb ← tb + cOne; *tb ← pans;
  pans ← frontier; frontier ← tb + cOne ]

/-- `ansNode` writes its four cells at the frontier `F`, within `14` instructions. -/
theorem ansNode_exec {w z : ℕ} (x : Data (z + 24)) {F T : ℕ} (hF : x.regs frontier = F)
    (hT : x.regs ptr = T) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (h4 : x.regs cFour = 4)
    (hTF : T + 4 < F) (hfit : Fits w (F + 4)) :
    ∃ y, ExecWithin w ansNode x y 14 ∧ y.regs pans = F ∧ y.regs frontier = F + 4 ∧
      y.mem F = x.mem (T + 2) ∧ y.mem (F + 1) = x.mem (T + 4) ∧ y.mem (F + 2) = x.regs pb ∧
      y.mem (F + 3) = x.regs pans ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin (z + 24), j ≠ ta → j ≠ tb → j ≠ pans → j ≠ frontier → y.regs j = x.regs j := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 2) := hfit.of_le (by omega)
  have f3 : Fits w (F + 3) := hfit.of_le (by omega)
  have fT2 : Fits w (T + 2) := hfit.of_le (by omega)
  have fT4 : Fits w (T + 4) := hfit.of_le (by omega)
  unfold ansNode
  wram_exec [hF, hT, h1, h2, h4]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun a ha => by wram_simp, fun j a₁ a₂ a₃ a₄ => by wram_simp⟩

/-- The cells written by `callRec` hold the outcome `call (step5CoShellReq G G' fr q)
(level fr ans q rest)`: the request is the node of `q` itself. -/
theorem yieldAt_callRec {R : CoRep n n'} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} (hR : Compat R G G') (StarAt : MemRep (Step5CoState n n'))
    {w : ℕ} {m₀ m : ℕ → ℕ} {F pF pA pT : ℕ} {fr : Step5CoFrame n n'}
    {ans : Step5CoAnswers n n'} {q : ℕ × Vec n' × ℚ} {rest : List (ℕ × Vec n' × ℚ)}
    (hc : CallCells m F pF pA pT) (hm : ∀ a < F, m a = m₀ a) (hfr : FrameAt G G' w m₀ pF fr F)
    (hans : AnsChainAt w m₀ pA ans F) (htr : TripChainAt G G' fr w m₀ pT (q :: rest) F) :
    YieldAt R (stateRep G G' StarAt) w m (F + 4)
      (.call (step5CoShellReq G G' fr q) (.level fr ans q rest)) (F + 7) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := hc
  refine ⟨by omega, c4, ?_, ?_⟩
  · rw [show F + 4 + 1 = F + 5 by omega, c5]
    exact hR.req (LatticeCoW.ReqAt.mono (LatticeCoW.ReqAt.mono_mem htr.2.2.1 hm) (by omega))
  · rw [show F + 4 + 2 = F + 6 by omega, c6]
    refine ⟨by omega, c0, ?_, ?_, ?_⟩
    · rw [c1]; exact (hfr.mono_mem hm).mono (by omega)
    · rw [c2]; exact AnsChainAt.mono (by omega) (AnsChainAt.mono_mem hm hans)
    · rw [c3]; exact TripChainAt.mono (by omega) (TripChainAt.mono_mem hm htr)

/-- The cells written by `ansNode` hold the stored answers with the entry of the comparison `q`
(its key read off the shell request of `q`) in front. -/
theorem ansChainAt_ansNode {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}
    {w : ℕ} {m₀ m : ℕ → ℕ} {F pT pA pB : ℕ} {fr : Step5CoFrame n n'} {q : ℕ × Vec n' × ℚ}
    {qs : List (ℕ × Vec n' × ℚ)} {ans : Step5CoAnswers n n'} {a : Ans n n'} (hF0 : 0 < F)
    (c0 : m F = m₀ (pT + 2)) (c1 : m (F + 1) = m₀ (pT + 4)) (c2 : m (F + 2) = pB)
    (c3 : m (F + 3) = pA) (hm : ∀ b < F, m b = m₀ b)
    (htr : TripChainAt G G' fr w m₀ pT (q :: qs) F) (hans : AnsChainAt w m₀ pA ans F)
    (ha : OptCosetAt w m₀ pB a F) :
    AnsChainAt w m F (step5CoEntry G G' fr q a :: ans) (F + 4) := by
  have hreq : LatticeCoW.ReqAt w m₀ pT
      (.shell fr.D (step5SolverArgsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs q).1
        (headRho2F G (step5SolverArgsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs q).1)
        (step5SolverArgsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs q).2
        (headRho2F G' (step5SolverArgsF G G' fr.X fr.X' fr.rho2 fr.rho2' fr.zs q).2)) F :=
    htr.2.2.1
  obtain ⟨-, hp, -, hY, -, hY', -⟩ := hreq
  refine ⟨hF0, by omega, ?_, ?_, ?_, ?_⟩
  · rw [c0]
    exact Proj.vecListAt_mono (hY.mono_mem hm) (by omega)
  · rw [c1]
    exact Proj.vecListAt_mono (hY'.mono_mem hm) (by omega)
  · rw [c2]
    exact OptCosetAt.mono (OptCosetAt.mono_mem ha hm) (by omega)
  · rw [c3]
    exact AnsChainAt.mono (by omega) (AnsChainAt.mono_mem hm hans)

/-! ### The called programs -/

section Called

variable {R : CoRep n n'} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The bank of the called programs: registers `0, …, zone P T - 1` (each called program runs in a
prefix of it, through `Fin.castLE`). -/
def zone (P : PrepCode G G') (T : TupleCode R PF MO HO G G') : ℕ := P.r + T.r

/-- A bank register below `zone` is not a register of this file. -/
theorem castLE_ne_of_le {k N : ℕ} {h : k ≤ N + 24} (hk : k ≤ N) (i : Fin k) {q : Fin (N + 24)}
    (hq : N ≤ (q : ℕ)) : Fin.castLE h i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [Fin.val_castLE] at h₁
  have := i.2
  omega

/-- The bank of the preparation. -/
def bPrep (P : PrepCode G G') (T : TupleCode R PF MO HO G G') : Fin P.r → Fin (zone P T + 24) :=
  Fin.castLE (by unfold zone; omega)

/-- The bank of the tuple phase. -/
def bTup (P : PrepCode G G') (T : TupleCode R PF MO HO G G') : Fin T.r → Fin (zone P T + 24) :=
  Fin.castLE (by unfold zone; omega)

/-- The bank `bPrep` is injective. -/
theorem bPrep_injective (P : PrepCode G G') (T : TupleCode R PF MO HO G G') :
    (bPrep P T).Injective :=
  Fin.castLE_injective _

/-- The bank `bTup` is injective. -/
theorem bTup_injective (P : PrepCode G G') (T : TupleCode R PF MO HO G G') :
    (bTup P T).Injective :=
  Fin.castLE_injective _

/-- The bank `bPrep` avoids the registers from `zone` on. -/
theorem bPrep_ne (P : PrepCode G G') (T : TupleCode R PF MO HO G G') (i : Fin P.r)
    {q : Fin (zone P T + 24)} (hq : zone P T ≤ (q : ℕ)) : bPrep P T i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq

/-- The bank `bTup` avoids the registers from `zone` on. -/
theorem bTup_ne (P : PrepCode G G') (T : TupleCode R PF MO HO G G') (i : Fin T.r)
    {q : Fin (zone P T + 24)} (hq : zone P T ≤ (q : ℕ)) : bTup P T i ≠ q :=
  castLE_ne_of_le (by unfold zone; omega) i hq

/-- **The preparation** (the program of `P`) on the arguments at `pa`; the frame in `pfr`, the
chain of level comparisons in `ptr`. -/
def prep1 (P : PrepCode G G') (T : TupleCode R PF MO HO G G') : Code .standard (zone P T + 24) :=
  .seq (.op (.copy (bPrep P T P.pa) pa)) <|
  .seq (.op (.copy (bPrep P T P.env) env)) <|
  .seq (.op (.copy (bPrep P T P.beta) beta)) <|
  .seq (.op (.copy (bPrep P T P.half) half)) <|
  .seq (.op (.copy (bPrep P T P.frontier) frontier)) <|
  .seq (P.code.rename (bPrep P T)) <|
  .seq (.op (.copy pfr (bPrep P T P.pfr))) <|
  .seq (.op (.copy ptr (bPrep P T P.ptr))) <|
  .op (.copy frontier (bPrep P T P.frontier))

/-- **The preparation on the word RAM.** -/
theorem prep1_exec (P : PrepCode G G') (T : TupleCode R PF MO HO G G') {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone P T + 24)) {f : ℕ} {a : Machine.Step5Args n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (harg : ShellCoW.Step5ArgAt w x.mem (x.regs pa) a f) (hfit : Fits w (f + P.time w a + 10)) :
    ∃ y, ExecWithin w (prep1 P T) x y (P.time w a + 10) ∧
      FrameAt G G' w y.mem (y.regs pfr) (step5CoFrameOf G a) (y.regs frontier) ∧
      TripChainAt G G' (step5CoFrameOf G a) w y.mem (y.regs ptr)
        (step5CoTriples G G' (step5CoFrameOf G a)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + P.time w a ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone P T + 24), zone P T ≤ (j : ℕ) → j ≠ pfr → j ≠ ptr → j ≠ frontier →
        y.regs j = x.regs j := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁⟩ := P.roles_ne
  have o₁ : ∀ i, bPrep P T i ≠ pa := fun i => bPrep_ne P T i (by simp)
  have o₂ : ∀ i, bPrep P T i ≠ env := fun i => bPrep_ne P T i (by simp)
  have o₃ : ∀ i, bPrep P T i ≠ beta := fun i => bPrep_ne P T i (by simp)
  have o₄ : ∀ i, bPrep P T i ≠ half := fun i => bPrep_ne P T i (by simp)
  have o₅ : ∀ i, bPrep P T i ≠ frontier := fun i => bPrep_ne P T i (by simp)
  have o₆ : ∀ i, bPrep P T i ≠ pfr := fun i => bPrep_ne P T i (by simp)
  have o₇ : ∀ i, bPrep P T i ≠ ptr := fun i => bPrep_ne P T i (by simp)
  have hinj := bPrep_injective P T
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPA] at harg
  rw [hPE] at henv
  unfold prep1
  wram_exec [hPA, hPE, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bPrep P T P.pa) = PA := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bPrep P T P.env) = PE := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bPrep P T P.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bPrep P T P.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bPrep P T P.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone P T + 24), zone P T ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bPrep_ne P T P.pa hq
    have m₂ := bPrep_ne P T P.env hq
    have m₃ := bPrep_ne P T P.beta hq
    have m₄ := bPrep_ne P T P.half hq
    have m₅ := bPrep_ne P T P.frontier hq
    subst hx₁; wram_simp
  wram_call (P.exec_rename (bPrep_injective P T) x₁ (a := a) hw a₃ a₄ a₅
    (by rw [a₂, em₁]; exact henv) (by rw [a₁, em₁]; exact harg) (hfit.of_le (by omega)))
    with y₁ ⟨⟨hfr₁, htr₁⟩, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PF₁, hPF₁⟩ : ∃ p, y₁.regs (bPrep P T P.pfr) = p := ⟨_, rfl⟩
  obtain ⟨PT₁, hPT₁⟩ : ∃ p, y₁.regs (bPrep P T P.ptr) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bPrep P T P.frontier) = F := ⟨_, rfl⟩
  rw [hPF₁, hF₁r] at hfr₁
  rw [hPT₁, hF₁r] at htr₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₂ : ∀ q : Fin (zone P T + 24), zone P T ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bPrep_ne P T j hq).trans (g₁ q hq)
  wram_exec [hPF₁, hPT₁, hF₁r]
  refine ⟨by wram_simp; exact hfr₁, by wram_simp; exact htr₁, by wram_simp; omega,
    by wram_simp; omega, fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ e₃ => by wram_simp; exact hfr₂ j hj⟩

/-- **Entering the tuple phase** (the enter code of `T`) on the frame at `pfr` and the stored
answers at `pans`; the outcome record in `res`. -/
def enter1 (P : PrepCode G G') (T : TupleCode R PF MO HO G G') : Code .standard (zone P T + 24) :=
  .seq (.op (.copy (bTup P T T.pfr) pfr)) <|
  .seq (.op (.copy (bTup P T T.pans) pans)) <|
  .seq (.op (.copy (bTup P T T.env) env)) <|
  .seq (.op (.copy (bTup P T T.beta) beta)) <|
  .seq (.op (.copy (bTup P T T.half) half)) <|
  .seq (.op (.copy (bTup P T T.frontier) frontier)) <|
  .seq (T.enterCode.rename (bTup P T)) <|
  .seq (.op (.copy res (bTup P T T.res))) <|
  .op (.copy frontier (bTup P T T.frontier))

/-- **Entering the tuple phase on the word RAM.** -/
theorem enter1_exec (P : PrepCode G G') (T : TupleCode R PF MO HO G G') {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone P T + 24)) {f : ℕ} {fr : Step5CoFrame n n'} {ans : Step5CoAnswers n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hfr : FrameAt G G' w x.mem (x.regs pfr) fr f) (hans : AnsChainAt w x.mem (x.regs pans) ans f)
    (hfit : Fits w (f + T.enterTime w fr ans + 10)) :
    ∃ y, ExecWithin w (enter1 P T) x y (T.enterTime w fr ans + 10) ∧
      YieldAt R (stateRep G G' T.StarAt) w y.mem (y.regs res)
        (step5CoLevels PF MO HO G G' fr ans []) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + T.enterTime w fr ans ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone P T + 24), zone P T ≤ (j : ℕ) → j ≠ res → j ≠ frontier →
        y.regs j = x.regs j := by
  have o₁ : ∀ i, bTup P T i ≠ pfr := fun i => bTup_ne P T i (by simp)
  have o₂ : ∀ i, bTup P T i ≠ pans := fun i => bTup_ne P T i (by simp)
  have o₃ : ∀ i, bTup P T i ≠ env := fun i => bTup_ne P T i (by simp)
  have o₄ : ∀ i, bTup P T i ≠ beta := fun i => bTup_ne P T i (by simp)
  have o₅ : ∀ i, bTup P T i ≠ half := fun i => bTup_ne P T i (by simp)
  have o₆ : ∀ i, bTup P T i ≠ frontier := fun i => bTup_ne P T i (by simp)
  have o₇ : ∀ i, bTup P T i ≠ res := fun i => bTup_ne P T i (by simp)
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁, n₂₂, n₂₃, n₂₄, n₂₅, n₂₆, n₂₇, n₂₈, n₂₉, n₃₀, n₃₁, n₃₂⟩ := T.roles_ne
  have hinj := bTup_injective P T
  obtain ⟨PF₀, hPF₀⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pans = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPF₀] at hfr
  rw [hPA] at hans
  rw [hPE] at henv
  unfold enter1
  wram_exec [hPF₀, hPA, hPE, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bTup P T T.pfr) = PF₀ := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bTup P T T.pans) = PA := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bTup P T T.env) = PE := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bTup P T T.beta) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bTup P T T.half) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bTup P T T.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone P T + 24), zone P T ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bTup_ne P T T.pfr hq
    have m₂ := bTup_ne P T T.pans hq
    have m₃ := bTup_ne P T T.env hq
    have m₄ := bTup_ne P T T.beta hq
    have m₅ := bTup_ne P T T.half hq
    have m₆ := bTup_ne P T T.frontier hq
    subst hx₁; wram_simp
  wram_call (T.exec_enter_rename (bTup_injective P T) x₁ (fr := fr) (ans := ans) hw a₄ a₅ a₆
    (by rw [a₃, em₁]; exact henv) (by rw [a₁, em₁]; exact hfr) (by rw [a₂, em₁]; exact hans)
    (hfit.of_le (by omega)))
    with y₁ ⟨hY₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PY, hPY⟩ : ∃ p, y₁.regs (bTup P T T.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bTup P T T.frontier) = F := ⟨_, rfl⟩
  rw [hPY, hF₁r] at hY₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₂ : ∀ q : Fin (zone P T + 24), zone P T ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bTup_ne P T j hq).trans (g₁ q hq)
  wram_exec [hPY, hF₁r]
  refine ⟨by wram_simp; exact hY₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₂ j hj⟩

/-- **Resuming the tuple phase** (the resume code of `T`) on the state at `pst` and the answer at
`pb`; the outcome record in `res`. -/
def starRes1 (P : PrepCode G G') (T : TupleCode R PF MO HO G G') :
    Code .standard (zone P T + 24) :=
  .seq (.op (.copy (bTup P T T.pst) pst)) <|
  .seq (.op (.copy (bTup P T T.pb) pb)) <|
  .seq (.op (.copy (bTup P T T.env) env)) <|
  .seq (.op (.copy (bTup P T T.beta) beta)) <|
  .seq (.op (.copy (bTup P T T.half) half)) <|
  .seq (.op (.copy (bTup P T T.frontier) frontier)) <|
  .seq (T.resumeCode.rename (bTup P T)) <|
  .seq (.op (.copy res (bTup P T T.res))) <|
  .op (.copy frontier (bTup P T T.frontier))

/-- **Resuming the tuple phase on the word RAM.** -/
theorem starRes1_exec (P : PrepCode G G') (T : TupleCode R PF MO HO G G') {w : ℕ} (hw : 2 ≤ w)
    (x : Data (zone P T + 24)) {f : ℕ} {s : Step5CoState n n'} {a : Ans n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hst : T.StarAt.At w x.mem (x.regs pst) s f) (hans : R.AnsAt.At w x.mem (x.regs pb) a f)
    (hfit : Fits w (f + T.resumeTime w s a + 10)) :
    ∃ y, ExecWithin w (starRes1 P T) x y (T.resumeTime w s a + 10) ∧
      YieldAt R (stateRep G G' T.StarAt) w y.mem (y.regs res)
        (step5CoResume PF MO HO G G' s a) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + T.resumeTime w s a ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j : Fin (zone P T + 24), zone P T ≤ (j : ℕ) → j ≠ res → j ≠ frontier →
        y.regs j = x.regs j := by
  have o₁ : ∀ i, bTup P T i ≠ pst := fun i => bTup_ne P T i (by simp)
  have o₂ : ∀ i, bTup P T i ≠ pb := fun i => bTup_ne P T i (by simp)
  have o₃ : ∀ i, bTup P T i ≠ env := fun i => bTup_ne P T i (by simp)
  have o₄ : ∀ i, bTup P T i ≠ beta := fun i => bTup_ne P T i (by simp)
  have o₅ : ∀ i, bTup P T i ≠ half := fun i => bTup_ne P T i (by simp)
  have o₆ : ∀ i, bTup P T i ≠ frontier := fun i => bTup_ne P T i (by simp)
  have o₇ : ∀ i, bTup P T i ≠ res := fun i => bTup_ne P T i (by simp)
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
    n₂₀, n₂₁, n₂₂, n₂₃, n₂₄, n₂₅, n₂₆, n₂₇, n₂₈, n₂₉, n₃₀, n₃₁, n₃₂⟩ := T.roles_ne
  have hinj := bTup_injective P T
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPS] at hst
  rw [hPB] at hans
  rw [hPE] at henv
  unfold starRes1
  wram_exec [hPS, hPB, hPE, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bTup P T T.pst) = PS := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bTup P T T.pb) = PB := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bTup P T T.env) = PE := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bTup P T T.beta) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bTup P T T.half) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bTup P T T.frontier) = f := by subst hx₁; wram_simp
  have g₁ : ∀ q : Fin (zone P T + 24), zone P T ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := bTup_ne P T T.pst hq
    have m₂ := bTup_ne P T T.pb hq
    have m₃ := bTup_ne P T T.env hq
    have m₄ := bTup_ne P T T.beta hq
    have m₅ := bTup_ne P T T.half hq
    have m₆ := bTup_ne P T T.frontier hq
    subst hx₁; wram_simp
  wram_call (T.exec_resume_rename (bTup_injective P T) x₁ (s := s) (a := a) hw a₄ a₅ a₆
    (by rw [a₃, em₁]; exact henv) (by rw [a₁, em₁]; exact hst) (by rw [a₂, em₁]; exact hans)
    (hfit.of_le (by omega)))
    with y₁ ⟨hY₁, hF0₁, hF1₁, hmem₁, -, hout₁⟩
  obtain ⟨PY, hPY⟩ : ∃ p, y₁.regs (bTup P T T.res) = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁r⟩ : ∃ F, y₁.regs (bTup P T T.frontier) = F := ⟨_, rfl⟩
  rw [hPY, hF₁r] at hY₁
  rw [hF₁r] at hF0₁ hF1₁
  have hfr₂ : ∀ q : Fin (zone P T + 24), zone P T ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => bTup_ne P T j hq).trans (g₁ q hq)
  wram_exec [hPY, hF₁r]
  refine ⟨by wram_simp; exact hY₁, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem₁ a ha, em₁],
    fun j hj e₁ e₂ => by wram_simp; exact hfr₂ j hj⟩

end Called

/-! ### The transitions -/

section Transitions

variable {R : CoRep n n'} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The bound of the resumption of a level state `level fr ans q rest` with the answer `a`:
`50`, plus the bound of entering the tuple phase after the last comparison (`rest = []`). -/
def levelTime (T : TupleCode R PF MO HO G G') (w : ℕ) (fr : Step5CoFrame n n')
    (ans : Step5CoAnswers n n') (q : ℕ × Vec n' × ℚ) (a : Ans n n') :
    List (ℕ × Vec n' × ℚ) → ℕ
  | [] => T.enterTime w fr (step5CoEntry G G' fr q a :: ans) + 50
  | _ :: _ => 50

/-- **The resumption of a level state**: the frame, the stored answers and the current node from
the state at `pa`; the answer stored (`ansNode`); then, at the end of the chain, entering the tuple
phase (`enter1`), and otherwise the next level request (`callRec`). The constants must be set. -/
def levelResume (P : PrepCode G G') (T : TupleCode R PF MO HO G G') :
    Code .standard (zone P T + 24) := ram[
  ta ← pa + cOne; pfr ← *ta; ta ← pa + cTwo; pans ← *ta; ta ← pa + cThree; ptr ← *ta;
  ⟪ansNode⟫;
  ta ← ptr + cSix; nxt ← *ta;
  if nxt = cZero then [ ⟪enter1 P T⟫ ] else [ ptr ← nxt; ⟪callRec⟫ ] ]

/-- **The resumption of a level state on the word RAM**: from the state `level fr ans q rest` at
`pa` and an answer `a` at `pb`, the program writes the outcome
`step5CoResume PF MO HO G G' (level fr ans q rest) a` within `levelTime` instructions and cells. -/
theorem levelResume_exec (hR : Compat R G G') (P : PrepCode G G') (T : TupleCode R PF MO HO G G')
    {w : ℕ} (hw : 2 ≤ w) (x : Data (zone P T + 24)) {f P₀ : ℕ} {fr : Step5CoFrame n n'}
    {ans : Step5CoAnswers n n'} {q : ℕ × Vec n' × ℚ} {rest : List (ℕ × Vec n' × ℚ)}
    {a : Ans n n'} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hP : x.regs pa = P₀) (hst : StateAt G G' T.StarAt w x.mem P₀ (.level fr ans q rest) f)
    (hans : R.AnsAt.At w x.mem (x.regs pb) a f) (c₀ : x.regs cZero = 0) (c₁ : x.regs cOne = 1)
    (c₂ : x.regs cTwo = 2) (c₃ : x.regs cThree = 3) (c₄ : x.regs cFour = 4)
    (c₆ : x.regs cSix = 6) (hfit : Fits w (f + levelTime T w fr ans q a rest)) :
    ∃ y, ExecWithin w (levelResume P T) x y (levelTime T w fr ans q a rest) ∧
      YieldAt R (stateRep G G' T.StarAt) w y.mem (y.regs res)
        (step5CoResume PF MO HO G G' (.level fr ans q rest) a) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + levelTime T w fr ans q a rest ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half := by
  obtain ⟨hP3, ht0, hfr, hA, htr⟩ := hst
  obtain ⟨PF₀, hPF₀⟩ : ∃ p, x.mem (P₀ + 1) = p := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ p, x.mem (P₀ + 2) = p := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, x.mem (P₀ + 3) = p := ⟨_, rfl⟩
  rw [hPF₀] at hfr
  rw [hPA] at hA
  rw [hPT] at htr
  have htr' := htr
  obtain ⟨hPT0, hPT6, hreq, hrest⟩ := htr'
  have h50 : 50 ≤ levelTime T w fr ans q a rest := by
    cases rest with
    | nil => show 50 ≤ T.enterTime w fr (step5CoEntry G G' fr q a :: ans) + 50; omega
    | cons _ _ => exact le_rfl
  have hfits : ∀ v, v ≤ f + levelTime T w fr ans q a rest → Fits w v := fun v hv => hfit.of_le hv
  have fP1 : Fits w (P₀ + 1) := hfits _ (by omega)
  have fP2 : Fits w (P₀ + 2) := hfits _ (by omega)
  have fP3 : Fits w (P₀ + 3) := hfits _ (by omega)
  have fT6 : Fits w (PT + 6) := hfits _ (by omega)
  have hans' : OptCosetAt w x.mem (x.regs pb) a f := hR.ans hans
  unfold levelResume
  wram_exec [hP, c₁, c₂, c₃, hPF₀, hPA, hPT]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁pfr, x₁pans, x₁ptr, k₁⟩ : x₁.mem = x.mem ∧ x₁.regs pfr = PF₀ ∧
      x₁.regs pans = PA ∧ x₁.regs ptr = PT ∧
      ∀ j : Fin (zone P T + 24), j ≠ ta → j ≠ pfr → j ≠ pans → j ≠ ptr → x₁.regs j = x.regs j := by
    subst hx₁
    exact ⟨rfl, by wram_simp [hP, hPF₀], by wram_simp [hP, hPA], by wram_simp [hP, hPT],
      fun j a₁ a₂ a₃ a₄ => by wram_simp⟩
  wram_call (ansNode_exec x₁ (F := f) (T := PT) (by rw [k₁ frontier (by simp) (by simp) (by simp)
      (by simp), hf]) x₁ptr (by rw [k₁ cOne (by simp) (by simp) (by simp) (by simp), c₁])
      (by rw [k₁ cTwo (by simp) (by simp) (by simp) (by simp), c₂])
      (by rw [k₁ cFour (by simp) (by simp) (by simp) (by simp), c₄]) (by omega)
      (hfits _ (by omega)))
    with y₁ ⟨y₁pans, y₁fr, d0, d1, d2, d3, hmem₁, k₂⟩
  have hmx : ∀ b < f, y₁.mem b = x.mem b := fun b hb => by rw [hmem₁ b hb, em₁]
  have k₃ : ∀ j : Fin (zone P T + 24), j ≠ ta → j ≠ tb → j ≠ pfr → j ≠ pans → j ≠ ptr →
      j ≠ frontier → y₁.regs j = x.regs j := fun j a₁ a₂ a₃ a₄ a₅ a₆ =>
    (k₂ j a₁ a₂ a₄ a₆).trans (k₁ j a₁ a₃ a₄ a₅)
  have y₁ptr : y₁.regs ptr = PT := by rw [k₂ ptr (by simp) (by simp) (by simp) (by simp), x₁ptr]
  have y₁pfr : y₁.regs pfr = PF₀ := by rw [k₂ pfr (by simp) (by simp) (by simp) (by simp), x₁pfr]
  have y₁c0 : y₁.regs cZero = 0 := by
    rw [k₃ cZero (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), c₀]
  have y₁c1 : y₁.regs cOne = 1 := by
    rw [k₃ cOne (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), c₁]
  have y₁c6 : y₁.regs cSix = 6 := by
    rw [k₃ cSix (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), c₆]
  have y₁env : y₁.regs env = x.regs env :=
    k₃ env (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have y₁beta : y₁.regs beta = x.regs beta :=
    k₃ beta (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have y₁half : y₁.regs half = x.regs half :=
    k₃ half (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hN : y₁.mem (PT + 6) = x.mem (PT + 6) := hmx _ hPT6
  have hA' : AnsChainAt w y₁.mem f (step5CoEntry G G' fr q a :: ans) (f + 4) :=
    ansChainAt_ansNode (by omega) (by rw [d0, em₁]) (by rw [d1, em₁])
      (by rw [d2, k₁ pb (by simp) (by simp) (by simp) (by simp)]) (by rw [d3, x₁pans]) hmx htr hA
      hans'
  have hfr' : FrameAt G G' w y₁.mem PF₀ fr (f + 4) := (hfr.mono_mem hmx).mono (by omega)
  have henv' : R.EnvAt.At w y₁.mem (y₁.regs env) () (f + 4) := by
    rw [y₁env]; exact R.EnvAt.mono (R.EnvAt.mono_mem henv hmx) (by omega)
  cases rest with
  | nil =>
    have hN0 : x.mem (PT + 6) = 0 := hrest
    have hLT : levelTime T w fr ans q a [] =
        T.enterTime w fr (step5CoEntry G G' fr q a :: ans) + 50 := rfl
    rw [hLT] at hfits ⊢
    wram_exec [y₁ptr, y₁c6, hN, hN0, y₁c0]
    refine WP.name fun x₂ hx₂ => ?_
    obtain ⟨em₂, k₄⟩ : x₂.mem = y₁.mem ∧
        ∀ j : Fin (zone P T + 24), j ≠ ta → j ≠ nxt → x₂.regs j = y₁.regs j := by
      subst hx₂
      exact ⟨rfl, fun j a₁ a₂ => by wram_simp⟩
    wram_call (enter1_exec P T hw x₂ (f := f + 4) (fr := fr)
      (ans := step5CoEntry G G' fr q a :: ans)
      (by rw [k₄ beta (by simp) (by simp), y₁beta, hbeta])
      (by rw [k₄ half (by simp) (by simp), y₁half, hhalf])
      (by rw [k₄ frontier (by simp) (by simp), y₁fr])
      (by rw [k₄ env (by simp) (by simp), em₂]; exact henv')
      (by rw [k₄ pfr (by simp) (by simp), em₂, y₁pfr]; exact hfr')
      (by rw [k₄ pans (by simp) (by simp), em₂, y₁pans]; exact hA') (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, hregs⟩
    refine ⟨by omega, hY, by omega, by omega, fun b hb => ?_, ?_, ?_, ?_⟩
    · rw [hm b (by omega), em₂, hmx b hb]
    · rw [hregs env (by simp) (by simp) (by simp), k₄ env (by simp) (by simp), y₁env]
    · rw [hregs beta (by simp) (by simp) (by simp), k₄ beta (by simp) (by simp), y₁beta]
    · rw [hregs half (by simp) (by simp) (by simp), k₄ half (by simp) (by simp), y₁half]
  | cons q' rest' =>
    have hN0 : 0 < x.mem (PT + 6) := hrest.1
    have hN0' : x.mem (PT + 6) ≠ 0 := by omega
    have hLT : levelTime T w fr ans q a (q' :: rest') = 50 := rfl
    rw [hLT] at hfits ⊢
    wram_exec [y₁ptr, y₁c6, hN, hN0', y₁c0]
    refine WP.name fun x₂ hx₂ => ?_
    obtain ⟨em₂, x₂ptr, k₄⟩ : x₂.mem = y₁.mem ∧ x₂.regs ptr = x.mem (PT + 6) ∧
        ∀ j : Fin (zone P T + 24), j ≠ ta → j ≠ nxt → j ≠ ptr → x₂.regs j = y₁.regs j := by
      subst hx₂
      exact ⟨rfl, by wram_simp [y₁ptr, hN], fun j a₁ a₂ a₃ => by wram_simp⟩
    wram_call (callRec_exec x₂ (F := f + 4) (by rw [k₄ frontier (by simp) (by simp) (by simp),
        y₁fr]) (by rw [k₄ cZero (by simp) (by simp) (by simp), y₁c0])
        (by rw [k₄ cOne (by simp) (by simp) (by simp), y₁c1]) (hfits _ (by omega)))
      with y ⟨hres, hfrY, hcells, hm, hregs⟩
    rw [k₄ pfr (by simp) (by simp) (by simp), y₁pfr, k₄ pans (by simp) (by simp) (by simp), y₁pans,
      x₂ptr] at hcells
    have hrest' : TripChainAt G G' fr w y₁.mem (x.mem (PT + 6)) (q' :: rest') (f + 4) :=
      TripChainAt.mono (by omega) (TripChainAt.mono_mem hmx hrest)
    have hY := yieldAt_callRec hR T.StarAt (m₀ := y₁.mem) hcells
      (fun b hb => by rw [hm b hb, em₂]) hfr' hA' hrest'
    refine ⟨by omega, ?_, by omega, by omega, fun b hb => ?_, ?_, ?_, ?_⟩
    · rw [hres, hfrY]; exact hY
    · rw [hm b (by omega), em₂, hmx b hb]
    · rw [hregs env (by simp) (by simp) (by simp), k₄ env (by simp) (by simp) (by simp), y₁env]
    · rw [hregs beta (by simp) (by simp) (by simp), k₄ beta (by simp) (by simp) (by simp),
        y₁beta]
    · rw [hregs half (by simp) (by simp) (by simp), k₄ half (by simp) (by simp) (by simp),
        y₁half]

/-- **The bound of the resume code**: `levelTime + 20` for a level state, the bound of the tuple
phase's resume code plus `30` for a state of the tuple phase. -/
def resumeTime (T : TupleCode R PF MO HO G G') (w : ℕ) : Step5CoState n n' → Ans n n' → ℕ
  | .level fr ans q rest, a => levelTime T w fr ans q a rest + 20
  | .star fr Mt Cs ws Gw rest, a => T.resumeTime w (.star fr Mt Cs ws Gw rest) a + 30

/-- **The resume code of Step 5**: the constants, the tag of the suspended state at `pa`; then the
level resumption (`levelResume`) or the resume code of the tuple phase on the inner state. -/
def resume (P : PrepCode G G') (T : TupleCode R PF MO HO G G') :
    Code .standard (zone P T + 24) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2; cThree ← #3; cFour ← #4; cSix ← #6;
  tag ← *pa;
  if tag = cZero then [ ⟪levelResume P T⟫ ] else [ ta ← pa + cOne; pst ← *ta; ⟪starRes1 P T⟫ ] ]

/-- **The resume code on the word RAM**, in the form of `TransitionCode.exec_resume`: from the
suspended state at `pa`, the answer at `pb` and the environment at `env`, it writes the outcome
`(step5Co PF MO HO G G').resume st a` and puts its address in `res`, within `resumeTime T w st a`
instructions and cells, preserving `env`, `beta` and `half`. -/
theorem resume_exec (hR : Compat R G G') (P : PrepCode G G') (T : TupleCode R PF MO HO G G')
    {w : ℕ} (x : Data (zone P T + 24)) {f : ℕ} {st : Step5CoState n n'} {a : Ans n n'}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (henv : R.EnvAt.At w x.mem (x.regs env) () f)
    (hst : (stateRep G G' T.StarAt).At w x.mem (x.regs pa) st f)
    (hans : R.AnsAt.At w x.mem (x.regs pb) a f) (hfit : Fits w (f + resumeTime T w st a)) :
    CitedRun w (resume P T) x frontier [env, beta, half] f (resumeTime T w st a)
      fun y => YieldAt R (stateRep G G' T.StarAt) w y.mem (y.regs res)
        ((step5Co PF MO HO G G').resume st a) (y.regs frontier) := by
  obtain ⟨P₀, hP⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hP] at hst
  have hfits : ∀ v, v ≤ f + resumeTime T w st a → Fits w v := fun v hv => hfit.of_le hv
  have h20 : 20 ≤ resumeTime T w st a := by
    cases st with
    | level fr ans q rest => show 20 ≤ levelTime T w fr ans q a rest + 20; omega
    | star fr Mt Cs ws Gw rest =>
      show 20 ≤ T.resumeTime w (.star fr Mt Cs ws Gw rest) a + 30; omega
  have f1 : Fits w 1 := hfits _ (by omega)
  have f2 : Fits w 2 := hfits _ (by omega)
  have f3 : Fits w 3 := hfits _ (by omega)
  have f4 : Fits w 4 := hfits _ (by omega)
  have f6 : Fits w 6 := hfits _ (by omega)
  show ∃ y, _
  cases st with
  | level fr ans q rest =>
    have hst' := hst
    obtain ⟨hP3, ht0, -⟩ := hst'
    have hT : resumeTime T w (.level fr ans q rest) a = levelTime T w fr ans q a rest + 20 := rfl
    rw [hT] at hfits hfit ⊢
    unfold resume
    wram_exec [hP, ht0]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨em₁, c₀, c₁, c₂, c₃, c₄, c₆, v₁, v₂, v₃, v₄, v₅, v₆, v₇⟩ :
        x₁.mem = x.mem ∧ x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
        x₁.regs cThree = 3 ∧ x₁.regs cFour = 4 ∧ x₁.regs cSix = 6 ∧ x₁.regs pa = P₀ ∧
        x₁.regs env = x.regs env ∧ x₁.regs beta = radix w ∧ x₁.regs half = w / 2 ∧
        x₁.regs frontier = f ∧ x₁.regs pb = x.regs pb ∧ x₁.regs env = x.regs env := by
      subst hx₁
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp [hP], by wram_simp, by wram_simp [hbeta], by wram_simp [hhalf],
        by wram_simp [hf], by wram_simp, by wram_simp⟩
    wram_call (levelResume_exec hR P T hw x₁ (f := f) (a := a) v₃ v₄ v₅
      (by rw [v₂, em₁]; exact henv) v₁ (by rw [em₁]; exact hst) (by rw [v₆, em₁]; exact hans) c₀
      c₁ c₂ c₃ c₄ c₆ (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, he, hbe, hh⟩
    refine ⟨by omega, hY, hF0, by omega, fun b hb => by rw [hm b hb, em₁], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [he, v₂]
    · rw [hbe, v₃, hbeta]
    · rw [hh, v₄, hhalf]
  | star fr Mt Cs ws Gw rest =>
    have hst' := hst
    obtain ⟨hP1, ht1, hs⟩ := hst'
    have ht1' : x.mem P₀ ≠ 0 := by rw [ht1]; omega
    have hT : resumeTime T w (.star fr Mt Cs ws Gw rest) a =
        T.resumeTime w (.star fr Mt Cs ws Gw rest) a + 30 := rfl
    rw [hT] at hfits hfit ⊢
    have fP1 : Fits w (P₀ + 1) := hfits _ (by omega)
    unfold resume
    wram_exec [hP, ht1, ht1']
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨em₁, v₁, v₂, v₃, v₄, v₅, v₆⟩ :
        x₁.mem = x.mem ∧ x₁.regs pst = x.mem (P₀ + 1) ∧ x₁.regs env = x.regs env ∧
        x₁.regs beta = radix w ∧ x₁.regs half = w / 2 ∧ x₁.regs frontier = f ∧
        x₁.regs pb = x.regs pb := by
      subst hx₁
      exact ⟨rfl, by wram_simp [hP], by wram_simp, by wram_simp [hbeta], by wram_simp [hhalf],
        by wram_simp [hf], by wram_simp⟩
    wram_call (starRes1_exec P T hw x₁ (f := f) (s := .star fr Mt Cs ws Gw rest) (a := a) v₃ v₄ v₅
      (by rw [v₂, em₁]; exact henv) (by rw [v₁, em₁]; exact hs) (by rw [v₆, em₁]; exact hans)
      (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, hregs⟩
    refine ⟨by omega, hY, hF0, by omega, fun b hb => by rw [hm b hb, em₁], ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [hregs env (by simp) (by simp) (by simp), v₂]
    · rw [hregs beta (by simp) (by simp) (by simp), v₃, hbeta]
    · rw [hregs half (by simp) (by simp) (by simp), v₄, hhalf]

/-- The part of the start bound after the preparation: `30`, plus the bound of entering the
tuple phase when there is no level comparison. -/
def startTail (T : TupleCode R PF MO HO G G') (w : ℕ) (fr : Step5CoFrame n n') :
    List (ℕ × Vec n' × ℚ) → ℕ
  | [] => T.enterTime w fr [] + 30
  | _ :: _ => 30

/-- **The bound of the start code**: the preparation, then `startTail` at the frame and the level
comparisons. -/
def startTime (P : PrepCode G G') (T : TupleCode R PF MO HO G G') (w : ℕ)
    (a : Machine.Step5Args n n') : ℕ :=
  P.time w a + startTail T w (step5CoFrameOf G a) (step5CoTriples G G' (step5CoFrameOf G a)) + 30

/-- **The start code of Step 5**: the constants; the preparation (the frame, with the greedy
pivots, and the chain of level comparisons with their shell requests); then the first level
request (`callRec`, with no stored answer), or, if there is no level comparison, entering the
tuple phase. -/
def start (P : PrepCode G G') (T : TupleCode R PF MO HO G G') :
    Code .standard (zone P T + 24) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2; cThree ← #3; cFour ← #4; cSix ← #6;
  ⟪prep1 P T⟫;
  pans ← cZero;
  if ptr = cZero then [ ⟪enter1 P T⟫ ] else [ ⟪callRec⟫ ] ]

/-- **The start code on the word RAM**, in the form of `TransitionCode.exec_start`: from the
arguments at `pa` (`ShellCoW.Step5ArgAt`) and the environment at `env`, it writes the outcome
`(step5Co PF MO HO G G').start a` and puts its address in `res`, within `startTime P T w a`
instructions and cells, preserving `env`, `beta` and `half`. -/
theorem start_exec (hR : Compat R G G') (P : PrepCode G G') (T : TupleCode R PF MO HO G G')
    {w : ℕ} (x : Data (zone P T + 24)) {f : ℕ} {a : Machine.Step5Args n n'} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : R.EnvAt.At w x.mem (x.regs env) () f) (harg : argRep.At w x.mem (x.regs pa) a f)
    (hfit : Fits w (f + startTime P T w a)) :
    CitedRun w (start P T) x frontier [env, beta, half] f (startTime P T w a)
      fun y => YieldAt R (stateRep G G' T.StarAt) w y.mem (y.regs res)
        ((step5Co PF MO HO G G').start a) (y.regs frontier) := by
  have harg' : ShellCoW.Step5ArgAt w x.mem (x.regs pa) a f := harg
  have hpa5 : x.regs pa + 4 < f := harg'.1
  have hfits : ∀ v, v ≤ f + startTime P T w a → Fits w v := fun v hv => hfit.of_le hv
  have h30 : 30 ≤ startTime P T w a := by unfold startTime; omega
  have f1 : Fits w 1 := hfits _ (by omega)
  have f2 : Fits w 2 := hfits _ (by omega)
  have f3 : Fits w 3 := hfits _ (by omega)
  have f4 : Fits w 4 := hfits _ (by omega)
  have f6 : Fits w 6 := hfits _ (by omega)
  have hstart : (step5Co PF MO HO G G').start a = step5CoLevels PF MO HO G G' (step5CoFrameOf G a)
      [] (step5CoTriples G G' (step5CoFrameOf G a)) := rfl
  rw [hstart]
  show ∃ y, _
  unfold start
  wram_exec []
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, c₀, c₁, k₁⟩ : x₁.mem = x.mem ∧ x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧
      ∀ j : Fin (zone P T + 24), j ≠ cZero → j ≠ cOne → j ≠ cTwo → j ≠ cThree → j ≠ cFour →
        j ≠ cSix → x₁.regs j = x.regs j := by
    subst hx₁
    exact ⟨rfl, by wram_simp, by wram_simp, fun j a₁ a₂ a₃ a₄ a₅ a₆ => by wram_simp⟩
  have x₁env : x₁.regs env = x.regs env := k₁ env (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  have x₁beta : x₁.regs beta = x.regs beta := k₁ beta (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  have x₁half : x₁.regs half = x.regs half := k₁ half (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  wram_call (prep1_exec P T hw x₁ (f := f) (a := a) (by rw [x₁beta, hbeta])
    (by rw [x₁half, hhalf])
    (by rw [k₁ frontier (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hf])
    (by rw [x₁env, em₁]; exact hR.env henv)
    (by rw [k₁ pa (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), em₁]; exact harg')
    (hfits _ (by unfold startTime; omega)))
    with y₁ ⟨hfr₁, htr₁, hF0₁, hF1₁, hmem₁, k₂⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs frontier = F := ⟨_, rfl⟩
  obtain ⟨PF₁, hPF₁⟩ : ∃ p, y₁.regs pfr = p := ⟨_, rfl⟩
  obtain ⟨PT₁, hPT₁⟩ : ∃ p, y₁.regs ptr = p := ⟨_, rfl⟩
  rw [hF₁, hPF₁] at hfr₁
  rw [hF₁, hPT₁] at htr₁
  rw [hF₁] at hF0₁ hF1₁
  have hmx : ∀ b < f, y₁.mem b = x.mem b := fun b hb => by rw [hmem₁ b hb, em₁]
  have k₃ : ∀ j : Fin (zone P T + 24), j ∈ [cZero, cOne, env, beta, half] →
      y₁.regs j = x₁.regs j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;>
      exact k₂ _ (by simp) (by simp) (by simp) (by simp)
  have y₁c0 : y₁.regs cZero = 0 := by rw [k₃ cZero (by simp), c₀]
  have y₁c1 : y₁.regs cOne = 1 := by rw [k₃ cOne (by simp), c₁]
  have y₁env : y₁.regs env = x.regs env := by rw [k₃ env (by simp), x₁env]
  have y₁beta : y₁.regs beta = x.regs beta := by rw [k₃ beta (by simp), x₁beta]
  have y₁half : y₁.regs half = x.regs half := by rw [k₃ half (by simp), x₁half]
  have hf0 : 0 < f := by omega
  have henv₁ : R.EnvAt.At w y₁.mem (y₁.regs env) () F₁ := by
    rw [y₁env]; exact R.EnvAt.mono (R.EnvAt.mono_mem henv hmx) hF0₁
  unfold startTime at hfits ⊢
  generalize htri : step5CoTriples G G' (step5CoFrameOf G a) = tri at hfits htr₁ ⊢
  cases tri with
  | nil =>
    have hPT0 : PT₁ = 0 := htr₁
    have hTl : startTail T w (step5CoFrameOf G a) [] = T.enterTime w (step5CoFrameOf G a) [] + 30 :=
      rfl
    rw [hTl] at hfits ⊢
    wram_exec [hPT₁, hPT0, y₁c0]
    refine WP.name fun x₂ hx₂ => ?_
    obtain ⟨em₂, x₂pans, k₄⟩ : x₂.mem = y₁.mem ∧ x₂.regs pans = 0 ∧
        ∀ j : Fin (zone P T + 24), j ≠ pans → x₂.regs j = y₁.regs j := by
      subst hx₂
      exact ⟨rfl, by wram_simp [y₁c0], fun j a₁ => by wram_simp⟩
    wram_call (enter1_exec P T hw x₂ (f := F₁) (fr := step5CoFrameOf G a) (ans := [])
      (by rw [k₄ beta (by simp), y₁beta, hbeta]) (by rw [k₄ half (by simp), y₁half, hhalf])
      (by rw [k₄ frontier (by simp), hF₁]) (by rw [k₄ env (by simp), em₂]; exact henv₁)
      (by rw [k₄ pfr (by simp), em₂, hPF₁]; exact hfr₁) (by rw [x₂pans]; rfl)
      (hfits _ (by omega)))
      with y ⟨hY, hF0, hF1, hm, hregs⟩
    refine ⟨by omega, hY, by omega, by omega, fun b hb => ?_, ?_⟩
    · rw [hm b (by omega), em₂, hmx b hb]
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · rw [hregs env (by simp) (by simp) (by simp), k₄ env (by simp), y₁env]
      · rw [hregs beta (by simp) (by simp) (by simp), k₄ beta (by simp), y₁beta]
      · rw [hregs half (by simp) (by simp) (by simp), k₄ half (by simp), y₁half]
  | cons q rest =>
    have hPT0 : PT₁ ≠ 0 := by have := htr₁.1; omega
    have hTl : startTail T w (step5CoFrameOf G a) (q :: rest) = 30 := rfl
    rw [hTl] at hfits ⊢
    wram_exec [hPT₁, hPT0, y₁c0]
    refine WP.name fun x₂ hx₂ => ?_
    obtain ⟨em₂, x₂pans, k₄⟩ : x₂.mem = y₁.mem ∧ x₂.regs pans = 0 ∧
        ∀ j : Fin (zone P T + 24), j ≠ pans → x₂.regs j = y₁.regs j := by
      subst hx₂
      exact ⟨rfl, by wram_simp [y₁c0], fun j a₁ => by wram_simp⟩
    wram_call (callRec_exec x₂ (F := F₁) (by rw [k₄ frontier (by simp), hF₁])
        (by rw [k₄ cZero (by simp), y₁c0]) (by rw [k₄ cOne (by simp), y₁c1]) (hfits _ (by omega)))
      with y ⟨hres, hfrY, hcells, hm, hregs⟩
    rw [k₄ pfr (by simp), hPF₁, x₂pans, k₄ ptr (by simp), hPT₁] at hcells
    have hY := yieldAt_callRec hR T.StarAt (m₀ := y₁.mem) (ans := []) hcells
      (fun b hb => by rw [hm b hb, em₂]) hfr₁ rfl htr₁
    refine ⟨by omega, ?_, by omega, by omega, fun b hb => ?_, ?_⟩
    · rw [hres, hfrY]; exact hY
    · rw [hm b (by omega), em₂, hmx b hb]
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · rw [hregs env (by simp) (by simp) (by simp), k₄ env (by simp), y₁env]
      · rw [hregs beta (by simp) (by simp) (by simp), k₄ beta (by simp), y₁beta]
      · rw [hregs half (by simp) (by simp) (by simp), k₄ half (by simp), y₁half]

end Transitions

/-! ### The transition code of Step 5 -/

section Code

variable {R : CoRep n n'} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **Word-RAM code for Step 5 of `Shell_D`** (`step5Co PF MO HO G G'`), for shared representations
`R` meeting `Compat`, from a preparation code `P` (the frame with the greedy pivots and the level
comparisons with their requests) and a code `T` for the tuple phase: arguments
`ShellCoW.Step5ArgAt` (the records written by the shell step), states `stateRep G G' T.StarAt`, the
start code `start` and the resume code `resume`, with the bounds `startTime` and `resumeTime`. -/
def transitionCodeOf (hR : Compat R G G') (P : PrepCode G G') (T : TupleCode R PF MO HO G G') :
    TransitionCode R (step5Co PF MO HO G G') where
  ArgAt := argRep
  StateAt := stateRep G G' T.StarAt
  r := zone P T + 24
  startCode := start P T
  resumeCode := resume P T
  pa := pa
  pb := pb
  env := env
  beta := beta
  half := half
  frontier := frontier
  res := res
  roles_nodup := by simp
  startTime := startTime P T
  resumeTime := resumeTime T
  exec_start := start_exec hR P T
  exec_resume := resume_exec hR P T

/-- The start bound of `transitionCodeOf`. -/
theorem transitionCodeOf_startTime (hR : Compat R G G') (P : PrepCode G G')
    (T : TupleCode R PF MO HO G G') (w : ℕ) (a : Machine.Step5Args n n') :
    (transitionCodeOf hR P T).startTime w a = startTime P T w a := rfl

/-- The resume bound of `transitionCodeOf`. -/
theorem transitionCodeOf_resumeTime (hR : Compat R G G') (P : PrepCode G G')
    (T : TupleCode R PF MO HO G G') (w : ℕ) (s : Step5CoState n n') (a : Ans n n') :
    (transitionCodeOf hR P T).resumeTime w s a = resumeTime T w s a := rfl

/-- **The argument records of the shell step are accepted**: the record `[D, →X, →X', →ρ, →ρ']`
(`ShellCoW.Step5ArgAt`) written by the shell step when `branchF` selects Step 5 is an argument of
`transitionCodeOf` (no use of the branch is needed). -/
theorem transitionCodeOf_argAt (hR : Compat R G G') (P : PrepCode G G')
    (T : TupleCode R PF MO HO G G') {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} {a : Machine.Step5Args n n'}
    (h : ShellCoW.Step5ArgAt w m p a f) : (transitionCodeOf hR P T).ArgAt.At w m p a f :=
  h

/-- **The codes of Steps 4 and 5 for the shell step** (`ShellCoW.SubCodes`), with Step 5 given by
`transitionCodeOf hR P T` for the Hermite oracle `LatticeCoW.hermiteOf O`. -/
def subCodes {O : SquareHNFOracle} {SO : ShrunkSubspaceOracle}
    {c4 : StepCo (Machine.Step4Args n n') n n'} (T4 : TransitionCode R c4)
    (arg4 : ∀ {w : ℕ} {m : ℕ → ℕ} {p f D : ℕ} {X : List (Vec n)} {ρ : ℚ} {X' : List (Vec n')}
      {ρ' : ℚ} {W : List (Vec n)} {W' : List (Vec n')},
      branchF SO (LatticeCoW.hermiteOf O) D G G' X X' ρ ρ' = .cut4 W W' →
      ShellCoW.Step4ArgAt w m p (D, X, X', W, W') f → T4.ArgAt.At w m p (D, X, X', W, W') f)
    (hR : Compat R G G') (P : PrepCode G G')
    (T : TupleCode R PF MO (LatticeCoW.hermiteOf O) G G') :
    ShellCoW.SubCodes R O SO G G' c4 (step5Co PF MO (LatticeCoW.hermiteOf O) G G') where
  T4 := T4
  T5 := transitionCodeOf hR P T
  arg4 := arg4
  arg5 := fun _ h => h

end Code

/-! ### Small routines of the preparation -/

/-- Two vectors at the same address are equal. -/
theorem vecAt_unique' {w : ℕ} {m : ℕ → ℕ} {p f f' k : ℕ} {u v : Fin k → ℚ}
    (hu : VecAt w m p u f) (hv : VecAt w m p v f') : u = v := by
  funext i
  exact RatAt.unique (hu.2.2 i) (hv.2.2 i)

/-! #### The rank of a list of vectors: `RankW` -/

namespace RankW

/-- Bank register `Block.pUs`. -/
abbrev kPUs : Fin 180 := 140
/-- Bank register `Block.nn`. -/
abbrev kNn : Fin 180 := 142
/-- Bank register `Block.beta`. -/
abbrev kBeta : Fin 180 := 145
/-- Bank register `Block.half`. -/
abbrev kHalf : Fin 180 := 146
/-- Bank register `Block.frontier`. -/
abbrev kFrontier : Fin 180 := 147
/-- Bank register `Block.bi`. -/
abbrev kBi : Fin 180 := 148
/-- Bank register `Block.one`. -/
abbrev kOne : Fin 180 := 151
/-- Bank register `Block.two`. -/
abbrev kTwo : Fin 180 := 152
/-- Bank register `Block.rr`. -/
abbrev kRr : Fin 180 := 158
/-- Bank register `Block.zero`. -/
abbrev kZero : Fin 180 := 167
/-- The address of the list `L` (`VecListAt`; preserved). -/
abbrev pl : Fin 180 := 170
/-- The radix (preserved). -/
abbrev beta : Fin 180 := 171
/-- `w / 2` (preserved). -/
abbrev half : Fin 180 := 172
/-- The frontier. -/
abbrev frontier : Fin 180 := 173
/-- Output: `rankF L`. -/
abbrev rk : Fin 180 := 174
/-- Scratch. -/
abbrev t : Fin 180 := 175
/-- Scratch. -/
abbrev u : Fin 180 := 176

/-- **The rank `rankF L`**: the one-list record `[1, →L]` at the frontier, then the first part of
a block of `DichotomyW` (row table, cleared table, Bareiss–Jordan elimination over the `n`
columns), whose number of pivot rows is `rankF L`. -/
def program : Code .standard 180 := ram[
  t ← #1; *frontier ← t; u ← frontier + t; *u ← pl;
  kPUs ← frontier; kBi ← #0; u ← pl + t; kNn ← *u; kOne ← #1; kTwo ← #2; kZero ← #0;
  kBeta ← beta; kHalf ← half; t ← #2; kFrontier ← frontier + t;
  ⟪DichotomyW.Block.front.rename (natBank (by norm_num))⟫;
  rk ← kRr; frontier ← kFrontier ]

/-- The instruction bound, for vectors of length `n`, lists of at most `N` vectors and entries of
at most `β` bits. -/
def time (n N β : ℕ) : ℕ := DichotomyW.Block.frontTime n N β + 20

/-- The cells allocated. -/
def alloc (n N β : ℕ) : ℕ := DichotomyW.Block.frontAlloc n N β + 3

/-- **The rank of a list on the word RAM.** For a list `L` of at most `N` vectors of length `n` at
`pl` (`VecListAt`) below the frontier `f`, entries of at most `β` bits, the program leaves
`rankF L` in `rk`, within `time n N β` instructions and `alloc n N β` cells. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 180) {n : ℕ} {L : List (Vec n)} {f N β : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpl : VecListAt w x.mem (x.regs pl) L.get f) (hN : L.length ≤ N)
    (hb : ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β) (hfit : Fits w (f + alloc n N β)) :
    ∃ y, ExecWithin w program x y (time n N β) ∧ y.regs rk = rankF L ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n N β ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pl = x.regs pl ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half := by
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hPL] at hpl
  have hpl' := hpl
  obtain ⟨hPLf, -, hk, -⟩ := hpl'
  have hal : alloc n N β = DichotomyW.Block.frontAlloc n N β + 3 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hp1 : Fits w (PL + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hPL, hk]
  refine WP.name fun x₁ hx₁ => ?_
  have hUs : DichotomyW.VecListListAt w x₁.mem f [L] (f + 2) := by
    refine ⟨by simp, by subst hx₁; wram_simp; rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    have e : x₁.mem (f + 1 + 0) = PL := by subst hx₁; wram_simp
    rw [e]
    refine Proj.vecListAt_mono (hpl.mono_mem fun a ha => ?_) (by omega)
    subst hx₁; wram_simp
  wram_call (DichotomyW.Block.front_exec hw (x₁.comap (natBank (k := 170) (n := 180) (by norm_num)))
    (Us := [L]) (i := 0) (N := N) (β := β) (pU := f) (f := f + 2) (F := f + 2) (by simp) hUs
    le_rfl (by simpa using hN) (by simpa using hb)
    (by show x₁.regs kPUs = f; subst hx₁; wram_simp)
    (by show x₁.regs kBi = 0; subst hx₁; wram_simp)
    (by show x₁.regs kNn = n; subst hx₁; wram_simp)
    (by show x₁.regs kOne = 1; subst hx₁; wram_simp)
    (by show x₁.regs kTwo = 2; subst hx₁; wram_simp)
    (by show x₁.regs kZero = 0; subst hx₁; wram_simp)
    (by show x₁.regs kBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs kHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs kFrontier = f + 2; subst hx₁; wram_simp)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨-, hrr, hF0, hF1, hmem₁, -⟩, hout₁⟩
  have hrr' : y₁.regs kRr = rankF L := hrr
  have hF0' : f + 2 ≤ y₁.regs kFrontier := hF0
  have hF1' : y₁.regs kFrontier ≤ f + 2 + DichotomyW.Block.frontAlloc n N β := hF1
  have k₁ : ∀ r : Fin 180, 170 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  wram_exec [hrr']
  refine ⟨by unfold time; omega, by wram_simp, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [show y₁.mem a = x₁.mem a from hmem₁ a (by omega)]
    subst hx₁; wram_simp
  · wram_simp; rw [k₁ pl (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [k₁ beta (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [k₁ half (by decide)]; subst hx₁; wram_simp

/-- **The rank of a list on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 180 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {L : List (Vec n)} {f N β : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hpl : VecListAt w x.mem (x.regs (g pl)) L.get f)
    (hN : L.length ≤ N) (hb : ∀ v ∈ L, ∀ j, ratBits (v j) ≤ β)
    (hfit : Fits w (f + alloc n N β)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n N β) ∧ y.regs (g rk) = rankF L ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc n N β ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g pl) = x.regs (g pl) ∧ y.regs (g beta) = x.regs (g beta) ∧
      y.regs (g half) = x.regs (g half) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hpl hN hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end RankW

/-! #### Concatenating lists of vectors: `ConcatW` -/

namespace ConcatW

/-- Bank register `ArrayCopy.src`. -/
abbrev aSrc : Fin 16 := 0
/-- Bank register `ArrayCopy.dst`. -/
abbrev aDst : Fin 16 := 1
/-- Bank register `ArrayCopy.len`. -/
abbrev aLen : Fin 16 := 2
/-- The address of the first list `A` (`VecListAt`; preserved). -/
abbrev pa : Fin 16 := 7
/-- The address of the second list `B` (`VecListAt`; preserved). -/
abbrev pb : Fin 16 := 8
/-- The frontier. -/
abbrev frontier : Fin 16 := 9
/-- The result: the address of `A ++ B`, the initial frontier. -/
abbrev res : Fin 16 := 10
/-- `|A|`. -/
abbrev na : Fin 16 := 11
/-- `|B|`. -/
abbrev nb : Fin 16 := 12
/-- The length of the vectors. -/
abbrev kk : Fin 16 := 13
/-- Scratch. -/
abbrev s : Fin 16 := 14
/-- Scratch. -/
abbrev t : Fin 16 := 15

/-- **The list `A ++ B`** at the frontier: the header `|A| + |B|, k`, a copy of the pointers of
`A`, then a copy of the pointers of `B` (both with `ArrayCopy`). -/
def program : Code .standard 16 := ram[
  t ← #1; res ← frontier; na ← *pa; s ← pa + t; kk ← *s; nb ← *pb; s ← na + nb;
  *res ← s; s ← res + t; *s ← kk;
  t ← #2; aSrc ← pa + t; aDst ← res + t; aLen ← na;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  aSrc ← pb + t; s ← res + t; aDst ← s + na; aLen ← nb;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  s ← aDst + nb; frontier ← s ]

/-- The instruction bound. -/
def time (na nb : ℕ) : ℕ := 7 * (na + nb) + 40

/-- The cells allocated. -/
def alloc (na nb : ℕ) : ℕ := na + nb + 2

/-- **Concatenating two lists of vectors on the word RAM.** For lists `A`, `B` of vectors of
length `k` at `pa`, `pb` (`VecListAt`) below the frontier `f`, the program writes `A ++ B` at `f`
(sharing the vectors), leaves `f` in `res` and sets the frontier to `f + alloc |A| |B|`. -/
theorem exec {w : ℕ} (x : Data 16) {k : ℕ} {A B : List (Fin k → ℚ)} {f : ℕ}
    (hf : x.regs frontier = f) (hA : VecListAt w x.mem (x.regs pa) A.get f)
    (hB : VecListAt w x.mem (x.regs pb) B.get f) (hfit : Fits w (f + alloc A.length B.length)) :
    ∃ y, ExecWithin w program x y (time A.length B.length) ∧ y.regs res = f ∧
      VecListAt w y.mem f (A ++ B).get (y.regs frontier) ∧
      y.regs frontier = f + alloc A.length B.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPA] at hA
  rw [hPB] at hB
  have hA' := hA
  have hB' := hB
  obtain ⟨hAf, hAn, hAk, hAV⟩ := hA'
  obtain ⟨hBf, hBn, hBk, hBV⟩ := hB'
  have hal : alloc A.length B.length = A.length + B.length + 2 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hpa1 : Fits w (PA + 1) := hfit.of_le (by omega)
  have hpa2 : Fits w (PA + 2) := hfit.of_le (by omega)
  have hpb2 : Fits w (PB + 2) := hfit.of_le (by omega)
  have hnab : Fits w (A.length + B.length) := hfit.of_le (by omega)
  have hf2a : Fits w (f + 2 + A.length) := hfit.of_le (by omega)
  have hf2ab : Fits w (f + 2 + A.length + B.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hPA, hPB, hAn, hAk, hBn]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨m₁f, m₁f1, m₁lo, x₁s, x₁d, x₁l⟩ : x₁.mem f = A.length + B.length ∧
      x₁.mem (f + 1) = k ∧ (∀ c, c ≠ f → c ≠ f + 1 → x₁.mem c = x.mem c) ∧
      x₁.regs aSrc = PA + 2 ∧ x₁.regs aDst = f + 2 ∧ x₁.regs aLen = A.length := by
    subst hx₁
    exact ⟨by wram_simp, by wram_simp, fun c h₁ h₂ => by wram_simp, by wram_simp, by wram_simp,
      by wram_simp⟩
  wram_call (ArrayCopy.exec (x₁.comap (natBank (k := 7) (n := 16) (by norm_num))) h1
    (by show Fits w (x₁.regs aSrc + x₁.regs aLen); rw [x₁s, x₁l]; exact hfit.of_le (by omega))
    (by show Fits w (x₁.regs aDst + x₁.regs aLen); rw [x₁d, x₁l]; exact hf2a)
    (by show x₁.regs aSrc + x₁.regs aLen ≤ x₁.regs aDst; rw [x₁s, x₁l, x₁d]; omega))
    renamed (natBank_injective _) with y₁ ⟨⟨hm₁, hs₁, hd₁, hl₁⟩, hout₁⟩
  have hm₁' : y₁.mem = ArrayCopy.copyPrefix x₁.mem (PA + 2) (f + 2) A.length := by
    rw [hm₁]; show ArrayCopy.copyPrefix x₁.mem (x₁.regs aSrc) (x₁.regs aDst) (x₁.regs aLen) = _
    rw [x₁s, x₁d, x₁l]
  have k₁ : ∀ r : Fin 16, 7 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  have y₁pb : y₁.regs pb = PB := by rw [k₁ pb (by decide)]; subst hx₁; wram_simp [hPB]
  have y₁res : y₁.regs res = f := by rw [k₁ res (by decide)]; subst hx₁; wram_simp [hf]
  have y₁na : y₁.regs na = A.length := by rw [k₁ na (by decide)]; subst hx₁; wram_simp [hPA, hAn]
  have y₁nb : y₁.regs nb = B.length := by rw [k₁ nb (by decide)]; subst hx₁; wram_simp [hPB, hBn]
  have y₁t : y₁.regs t = 2 := by rw [k₁ t (by decide)]; subst hx₁; wram_simp
  wram_exec [y₁pb, y₁res, y₁na, y₁nb, y₁t]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, x₂s, x₂d, x₂l, k₂⟩ : x₂.mem = y₁.mem ∧ x₂.regs aSrc = PB + 2 ∧
      x₂.regs aDst = f + 2 + A.length ∧ x₂.regs aLen = B.length ∧
      ∀ r : Fin 16, r ≠ aSrc → r ≠ s → r ≠ aDst → r ≠ aLen → x₂.regs r = y₁.regs r := by
    subst hx₂
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun r a₁ a₂ a₃ a₄ => by wram_simp⟩
  wram_call (ArrayCopy.exec (x₂.comap (natBank (k := 7) (n := 16) (by norm_num))) h1
    (by show Fits w (x₂.regs aSrc + x₂.regs aLen); rw [x₂s, x₂l]; exact hfit.of_le (by omega))
    (by show Fits w (x₂.regs aDst + x₂.regs aLen); rw [x₂d, x₂l]; exact hf2ab)
    (by show x₂.regs aSrc + x₂.regs aLen ≤ x₂.regs aDst; rw [x₂s, x₂l, x₂d]; omega))
    renamed (natBank_injective _) with y₂ ⟨⟨hm₂, hs₂, hd₂, hl₂⟩, hout₂⟩
  have hm₂' : y₂.mem = ArrayCopy.copyPrefix x₂.mem (PB + 2) (f + 2 + A.length) B.length := by
    rw [hm₂]; show ArrayCopy.copyPrefix x₂.mem (x₂.regs aSrc) (x₂.regs aDst) (x₂.regs aLen) = _
    rw [x₂s, x₂d, x₂l]
  have k₃ : ∀ r : Fin 16, 7 ≤ r.val → y₂.regs r = x₂.regs r :=
    fun r hr => hout₂ r (natBank_ne _ hr)
  have y₂d : y₂.regs aDst = f + 2 + A.length := hd₂.trans x₂d
  have y₂nb : y₂.regs nb = B.length := by
    rw [k₃ nb (by decide), k₂ nb (by decide) (by decide) (by decide) (by decide), y₁nb]
  -- the memory after both copies
  have hlow : ∀ c < f, y₂.mem c = x.mem c := by
    intro c hc
    rw [hm₂', ArrayCopy.copyPrefix_outside (by omega), em₂, hm₁',
      ArrayCopy.copyPrefix_outside (by omega), m₁lo c (by omega) (by omega)]
  have hcA : ∀ j < A.length, y₂.mem (f + 2 + j) = x.mem (PA + 2 + j) := by
    intro j hj
    rw [hm₂', ArrayCopy.copyPrefix_outside (by omega), em₂, hm₁',
      ArrayCopy.copyPrefix_read hj, m₁lo _ (by omega) (by omega)]
  have hcB : ∀ j < B.length, y₂.mem (f + 2 + A.length + j) = x.mem (PB + 2 + j) := by
    intro j hj
    rw [hm₂', ArrayCopy.copyPrefix_read hj, em₂, hm₁', ArrayCopy.copyPrefix_outside (by omega),
      m₁lo _ (by omega) (by omega)]
  have hc0 : y₂.mem f = A.length + B.length := by
    rw [hm₂', ArrayCopy.copyPrefix_outside (by omega), em₂, hm₁',
      ArrayCopy.copyPrefix_outside (by omega), m₁f]
  have hc1 : y₂.mem (f + 1) = k := by
    rw [hm₂', ArrayCopy.copyPrefix_outside (by omega), em₂, hm₁',
      ArrayCopy.copyPrefix_outside (by omega), m₁f1]
  have x₁l' : x₁.regs (natBank (k := 7) (n := 16) (by norm_num) ArrayCopy.len) = A.length := x₁l
  have x₂l' : x₂.regs (natBank (k := 7) (n := 16) (by norm_num) ArrayCopy.len) = B.length := x₂l
  wram_exec [y₂d, y₂nb]
  refine ⟨by unfold time; rw [x₁l', x₂l']; omega, ?_, ?_, ?_,
    fun c hc => by wram_simp; exact hlow c hc, ?_, ?_⟩
  · wram_simp
    rw [k₃ res (by decide), k₂ res (by decide) (by decide) (by decide) (by decide), y₁res]
  · wram_simp
    refine ⟨by simp; omega, by simp [hc0], hc1, fun j => ?_⟩
    have hj : (j : ℕ) < A.length + B.length := by simpa using j.2
    by_cases hjA : (j : ℕ) < A.length
    · have hget : (A ++ B).get j = A.get ⟨j, hjA⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hjA]
      rw [hget, hcA j hjA]
      exact RatVec.vecAt_mono ((hAV ⟨j, hjA⟩).mono_mem hlow) (by omega)
    · have hjB : (j : ℕ) - A.length < B.length := by omega
      have hget : (A ++ B).get j = B.get ⟨j - A.length, hjB⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right (by omega : A.length ≤ (j : ℕ))]
      rw [hget, show f + 2 + (j : ℕ) = f + 2 + A.length + ((j : ℕ) - A.length) by omega,
        hcB _ hjB]
      exact RatVec.vecAt_mono ((hBV ⟨j - A.length, hjB⟩).mono_mem hlow) (by omega)
  · wram_simp; omega
  · wram_simp
    rw [k₃ pa (by decide), k₂ pa (by decide) (by decide) (by decide) (by decide), k₁ pa (by decide)]
    subst hx₁; wram_simp
  · wram_simp
    rw [k₃ pb (by decide), k₂ pb (by decide) (by decide) (by decide) (by decide), y₁pb, hPB]

/-- **Concatenation on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r) {k : ℕ}
    {A B : List (Fin k → ℚ)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hA : VecListAt w x.mem (x.regs (g pa)) A.get f)
    (hB : VecListAt w x.mem (x.regs (g pb)) B.get f) (hfit : Fits w (f + alloc A.length B.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time A.length B.length) ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (A ++ B).get (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc A.length B.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pa) = x.regs (g pa) ∧ y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hA hB hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end ConcatW

/-! #### Appending a vector to a list: `VSnocW` -/

namespace VSnocW

/-- Bank register `ArrayCopy.src`. -/
abbrev aSrc : Fin 16 := 0
/-- Bank register `ArrayCopy.dst`. -/
abbrev aDst : Fin 16 := 1
/-- Bank register `ArrayCopy.len`. -/
abbrev aLen : Fin 16 := 2
/-- The address of the input array (preserved). -/
abbrev pa : Fin 16 := 7
/-- The appended entry (preserved). -/
abbrev pb : Fin 16 := 8
/-- The frontier. -/
abbrev frontier : Fin 16 := 9
/-- The result: the address of the new array, the initial frontier. -/
abbrev res : Fin 16 := 10
/-- The length of the input array. -/
abbrev na : Fin 16 := 11
/-- The length of the vectors. -/
abbrev kk : Fin 16 := 13
/-- Scratch. -/
abbrev s : Fin 16 := 14
/-- Scratch. -/
abbrev t : Fin 16 := 15

/-- **The list `A ++ [v]`** at the frontier: the header `|A| + 1, k`, a copy of the pointers of
`A` (`ArrayCopy`), and the pointer `pb` of `v`. Same register layout as `ConcatW`. -/
def program : Code .standard 16 := ram[
  t ← #1; res ← frontier; na ← *pa; s ← pa + t; kk ← *s; s ← na + t;
  *res ← s; s ← res + t; *s ← kk;
  t ← #2; aSrc ← pa + t; aDst ← res + t; aLen ← na;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  s ← aDst + na; *s ← pb; t ← #1; s ← s + t; frontier ← s ]

/-- The instruction bound. -/
def time (na : ℕ) : ℕ := 7 * na + 30

/-- The cells allocated. -/
def alloc (na : ℕ) : ℕ := na + 3

/-- **Appending a vector on the word RAM.** For a list `A` at `pa` (`VecListAt`) and a vector `v`
at `pb` (`VecAt`) below the frontier `f`, the program writes `A ++ [v]` at `f`. -/
theorem exec {w : ℕ} (x : Data 16) {k : ℕ} {A : List (Fin k → ℚ)} {v : Fin k → ℚ} {f : ℕ}
    (hf : x.regs frontier = f) (hA : VecListAt w x.mem (x.regs pa) A.get f)
    (hv : VecAt w x.mem (x.regs pb) v f) (hfit : Fits w (f + alloc A.length)) :
    ∃ y, ExecWithin w program x y (time A.length) ∧ y.regs res = f ∧
      VecListAt w y.mem f (A ++ [v]).get (y.regs frontier) ∧
      y.regs frontier = f + alloc A.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨PV, hPV⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  rw [hPA] at hA
  rw [hPV] at hv
  have hA' := hA
  obtain ⟨hAf, hAn, hAk, hAV⟩ := hA'
  have hal : alloc A.length = A.length + 3 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hpa1 : Fits w (PA + 1) := hfit.of_le (by omega)
  have hpa2 : Fits w (PA + 2) := hfit.of_le (by omega)
  have hna1 : Fits w (A.length + 1) := hfit.of_le (by omega)
  have hf2a : Fits w (f + 2 + A.length) := hfit.of_le (by omega)
  have hf2a1 : Fits w (f + 2 + A.length + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hPA, hAn, hAk]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨m₁f, m₁f1, m₁lo, x₁s, x₁d, x₁l⟩ : x₁.mem f = A.length + 1 ∧
      x₁.mem (f + 1) = k ∧ (∀ c, c ≠ f → c ≠ f + 1 → x₁.mem c = x.mem c) ∧
      x₁.regs aSrc = PA + 2 ∧ x₁.regs aDst = f + 2 ∧ x₁.regs aLen = A.length := by
    subst hx₁
    exact ⟨by wram_simp, by wram_simp, fun c h₁ h₂ => by wram_simp, by wram_simp, by wram_simp,
      by wram_simp⟩
  wram_call (ArrayCopy.exec (x₁.comap (natBank (k := 7) (n := 16) (by norm_num))) h1
    (by show Fits w (x₁.regs aSrc + x₁.regs aLen); rw [x₁s, x₁l]; exact hfit.of_le (by omega))
    (by show Fits w (x₁.regs aDst + x₁.regs aLen); rw [x₁d, x₁l]; exact hf2a)
    (by show x₁.regs aSrc + x₁.regs aLen ≤ x₁.regs aDst; rw [x₁s, x₁l, x₁d]; omega))
    renamed (natBank_injective _) with y₁ ⟨⟨hm₁, hs₁, hd₁, hl₁⟩, hout₁⟩
  have hm₁' : y₁.mem = ArrayCopy.copyPrefix x₁.mem (PA + 2) (f + 2) A.length := by
    rw [hm₁]; show ArrayCopy.copyPrefix x₁.mem (x₁.regs aSrc) (x₁.regs aDst) (x₁.regs aLen) = _
    rw [x₁s, x₁d, x₁l]
  have k₁ : ∀ r : Fin 16, 7 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  have y₁d : y₁.regs aDst = f + 2 := hd₁.trans x₁d
  have y₁pb : y₁.regs pb = PV := by rw [k₁ pb (by decide)]; subst hx₁; wram_simp [hPV]
  have y₁na : y₁.regs na = A.length := by rw [k₁ na (by decide)]; subst hx₁; wram_simp [hPA, hAn]
  have hlow : ∀ c < f, y₁.mem c = x.mem c := by
    intro c hc
    rw [hm₁', ArrayCopy.copyPrefix_outside (by omega), m₁lo c (by omega) (by omega)]
  have hcA : ∀ j < A.length, y₁.mem (f + 2 + j) = x.mem (PA + 2 + j) := by
    intro j hj
    rw [hm₁', ArrayCopy.copyPrefix_read hj, m₁lo _ (by omega) (by omega)]
  have hc0 : y₁.mem f = A.length + 1 := by
    rw [hm₁', ArrayCopy.copyPrefix_outside (by omega), m₁f]
  have hc1 : y₁.mem (f + 1) = k := by
    rw [hm₁', ArrayCopy.copyPrefix_outside (by omega), m₁f1]
  have x₁l' : x₁.regs (natBank (k := 7) (n := 16) (by norm_num) ArrayCopy.len) = A.length := x₁l
  wram_exec [y₁d, y₁na, y₁pb]
  refine ⟨by unfold time; rw [x₁l']; omega, ?_, ?_, ?_, fun c hc => ?_, ?_, ?_⟩
  · wram_simp; rw [k₁ res (by decide)]; subst hx₁; wram_simp [hf]
  · wram_simp
    refine ⟨by simp; omega, by rw [Function.update_of_ne (by omega), hc0]; simp,
      by rw [Function.update_of_ne (by omega), hc1], fun j => ?_⟩
    have hj : (j : ℕ) < A.length + 1 := by simpa using j.2
    by_cases hjA : (j : ℕ) < A.length
    · have hget : (A ++ [v]).get j = A.get ⟨j, hjA⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hjA]
      rw [hget, Function.update_of_ne (by omega), hcA j hjA]
      exact RatVec.vecAt_mono ((hAV ⟨j, hjA⟩).mono_mem fun c hc => by
        rw [Function.update_of_ne (by omega), hlow c hc]) (by omega)
    · have hjv : (j : ℕ) = A.length := by omega
      have hget : (A ++ [v]).get j = v := by simp [List.get_eq_getElem, hjv]
      rw [hget, hjv, Function.update_self]
      exact RatVec.vecAt_mono (hv.mono_mem fun c hc => by
        rw [Function.update_of_ne (by omega), hlow c hc]) (by omega)
  · wram_simp; omega
  · wram_simp; exact hlow c hc
  · wram_simp; rw [k₁ pa (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [y₁pb, hPV]

/-- **Appending a vector on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r) {k : ℕ}
    {A : List (Fin k → ℚ)} {v : Fin k → ℚ} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hA : VecListAt w x.mem (x.regs (g pa)) A.get f)
    (hv : VecAt w x.mem (x.regs (g pb)) v f) (hfit : Fits w (f + alloc A.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time A.length) ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (A ++ [v]).get (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc A.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hA hv hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end VSnocW

/-! #### Appending an index: `ISnocW` -/

namespace ISnocW

/-- Bank register `ArrayCopy.src`. -/
abbrev aSrc : Fin 16 := 0
/-- Bank register `ArrayCopy.dst`. -/
abbrev aDst : Fin 16 := 1
/-- Bank register `ArrayCopy.len`. -/
abbrev aLen : Fin 16 := 2
/-- The address of the input array (preserved). -/
abbrev pa : Fin 16 := 7
/-- The appended entry (preserved). -/
abbrev pb : Fin 16 := 8
/-- The frontier. -/
abbrev frontier : Fin 16 := 9
/-- The result: the address of the new array, the initial frontier. -/
abbrev res : Fin 16 := 10
/-- The length of the input array. -/
abbrev na : Fin 16 := 11
/-- The length of the vectors. -/
abbrev kk : Fin 16 := 13
/-- Scratch. -/
abbrev s : Fin 16 := 14
/-- Scratch. -/
abbrev t : Fin 16 := 15

/-- **The index array `is ++ [j]`** at the frontier: the length `|is| + 1`, a copy of the indices
(`ArrayCopy`), and the index `j` in `pb`. Same register layout as `ConcatW`. -/
def program : Code .standard 16 := ram[
  t ← #1; res ← frontier; na ← *pa; s ← na + t; *res ← s;
  aSrc ← pa + t; aDst ← res + t; aLen ← na;
  ⟪ArrayCopy.program.rename (natBank (by norm_num))⟫;
  s ← aDst + na; *s ← pb; s ← s + t; frontier ← s ]

/-- The instruction bound. -/
def time (na : ℕ) : ℕ := 7 * na + 25

/-- The cells allocated. -/
def alloc (na : ℕ) : ℕ := na + 2

/-- **Appending an index on the word RAM.** For indices of `Z` in `X` at `pa` (`IdxArrAt`) and an
index `j < |X|` with `X[j] = z` in `pb`, the program writes the indices of `Z ++ [z]` at `f`. -/
theorem exec {w : ℕ} (x : Data 16) {n : ℕ} {X Z : List (Vec n)} {z : Vec n} {f j : ℕ}
    (hf : x.regs frontier = f) (hA : IdxArrAt x.mem (x.regs pa) X Z f) (hj : x.regs pb = j)
    (hjX : j < X.length) (hz : X[j] = z) (hfit : Fits w (f + alloc Z.length)) :
    ∃ y, ExecWithin w program x y (time Z.length) ∧ y.regs res = f ∧
      IdxArrAt y.mem f X (Z ++ [z]) (y.regs frontier) ∧
      y.regs frontier = f + alloc Z.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pa = x.regs pa ∧ y.regs pb = x.regs pb := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hPA] at hA
  have hA' := hA
  obtain ⟨hAf, hAn, hAV⟩ := hA'
  have hal : alloc Z.length = Z.length + 2 := rfl
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hpa1 : Fits w (PA + 1) := hfit.of_le (by omega)
  have hna1 : Fits w (Z.length + 1) := hfit.of_le (by omega)
  have hf1a : Fits w (f + 1 + Z.length) := hfit.of_le (by omega)
  have hf1a1 : Fits w (f + 1 + Z.length + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hPA, hAn]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨m₁f, m₁lo, x₁s, x₁d, x₁l⟩ : x₁.mem f = Z.length + 1 ∧
      (∀ c, c ≠ f → x₁.mem c = x.mem c) ∧
      x₁.regs aSrc = PA + 1 ∧ x₁.regs aDst = f + 1 ∧ x₁.regs aLen = Z.length := by
    subst hx₁
    exact ⟨by wram_simp, fun c h₁ => by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  wram_call (ArrayCopy.exec (x₁.comap (natBank (k := 7) (n := 16) (by norm_num))) h1
    (by show Fits w (x₁.regs aSrc + x₁.regs aLen); rw [x₁s, x₁l]; exact hfit.of_le (by omega))
    (by show Fits w (x₁.regs aDst + x₁.regs aLen); rw [x₁d, x₁l]; exact hf1a)
    (by show x₁.regs aSrc + x₁.regs aLen ≤ x₁.regs aDst; rw [x₁s, x₁l, x₁d]; omega))
    renamed (natBank_injective _) with y₁ ⟨⟨hm₁, hs₁, hd₁, hl₁⟩, hout₁⟩
  have hm₁' : y₁.mem = ArrayCopy.copyPrefix x₁.mem (PA + 1) (f + 1) Z.length := by
    rw [hm₁]; show ArrayCopy.copyPrefix x₁.mem (x₁.regs aSrc) (x₁.regs aDst) (x₁.regs aLen) = _
    rw [x₁s, x₁d, x₁l]
  have k₁ : ∀ r : Fin 16, 7 ≤ r.val → y₁.regs r = x₁.regs r :=
    fun r hr => hout₁ r (natBank_ne _ hr)
  have y₁d : y₁.regs aDst = f + 1 := hd₁.trans x₁d
  have y₁pb : y₁.regs pb = j := by rw [k₁ pb (by decide)]; subst hx₁; wram_simp [hj]
  have y₁na : y₁.regs na = Z.length := by rw [k₁ na (by decide)]; subst hx₁; wram_simp [hPA, hAn]
  have y₁t : y₁.regs t = 1 := by rw [k₁ t (by decide)]; subst hx₁; wram_simp
  have hlow : ∀ c < f, y₁.mem c = x.mem c := by
    intro c hc
    rw [hm₁', ArrayCopy.copyPrefix_outside (by omega), m₁lo c (by omega)]
  have hcA : ∀ i < Z.length, y₁.mem (f + 1 + i) = x.mem (PA + 1 + i) := by
    intro i hi
    rw [hm₁', ArrayCopy.copyPrefix_read hi, m₁lo _ (by omega)]
  have hc0 : y₁.mem f = Z.length + 1 := by
    rw [hm₁', ArrayCopy.copyPrefix_outside (by omega), m₁f]
  have x₁l' : x₁.regs (natBank (k := 7) (n := 16) (by norm_num) ArrayCopy.len) = Z.length := x₁l
  wram_exec [y₁d, y₁na, y₁pb, y₁t]
  refine ⟨by unfold time; rw [x₁l']; omega, ?_, ?_, ?_, fun c hc => ?_, ?_, ?_⟩
  · wram_simp; rw [k₁ res (by decide)]; subst hx₁; wram_simp [hf]
  · wram_simp
    refine ⟨by simp; omega, by rw [Function.update_of_ne (by omega), hc0]; simp, fun i hi => ?_⟩
    have hi' : i < Z.length + 1 := by simpa using hi
    by_cases hiZ : i < Z.length
    · rw [Function.update_of_ne (by omega), hcA i hiZ]
      obtain ⟨hlt, heq⟩ := hAV i hiZ
      exact ⟨hlt, by rw [heq, List.getElem_append_left hiZ]⟩
    · have hiv : i = Z.length := by omega
      subst hiv
      rw [Function.update_self]
      exact ⟨hjX, by rw [hz, List.getElem_append_right (by omega)]; simp⟩
  · wram_simp; omega
  · wram_simp; exact hlow c hc
  · wram_simp; rw [k₁ pa (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [y₁pb, hj]

/-- **Appending an index on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r) {n : ℕ}
    {X Z : List (Vec n)} {z : Vec n} {f j : ℕ} (hf : x.regs (g frontier) = f)
    (hA : IdxArrAt x.mem (x.regs (g pa)) X Z f) (hj : x.regs (g pb) = j)
    (hjX : j < X.length) (hz : X[j] = z) (hfit : Fits w (f + alloc Z.length)) :
    ∃ y, ExecWithin w (program.rename g) x y (time Z.length) ∧ y.regs (g res) = f ∧
      IdxArrAt y.mem f X (Z ++ [z]) (y.regs (g frontier)) ∧
      y.regs (g frontier) = f + alloc Z.length ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs (g pa) = x.regs (g pa) ∧
      y.regs (g pb) = x.regs (g pb) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hA hj hjX hz hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end ISnocW

/-! #### Indices of a sublist: `IdxOfW` -/

namespace IdxOfW

/-- The address of the sublist `Z` (`VecListAt`; preserved). -/
abbrev pz : Fin 16 := 0
/-- The address of the list `X` (`VecListAt`; preserved). -/
abbrev px : Fin 16 := 1
/-- The frontier. -/
abbrev frontier : Fin 16 := 2
/-- The result: the address of the index array, the initial frontier. -/
abbrev res : Fin 16 := 3
/-- Constant one. -/
abbrev one : Fin 16 := 4
/-- `|Z|`. -/
abbrev nz : Fin 16 := 5
/-- `|X|`. -/
abbrev nx : Fin 16 := 6
/-- The index into `Z`. -/
abbrev k : Fin 16 := 7
/-- The index into `X`. -/
abbrev j : Fin 16 := 8
/-- The pointer of `Z[k]`. -/
abbrev v : Fin 16 := 9
/-- The first index of `X` with the pointer `v` (`|X|` if none). -/
abbrev found : Fin 16 := 10
/-- Scratch. -/
abbrev s : Fin 16 := 11
/-- `pz + 2`. -/
abbrev bz : Fin 16 := 12
/-- `px + 2`. -/
abbrev bx : Fin 16 := 13
/-- Scratch (no-op target). -/
abbrev t : Fin 16 := 14
/-- Constant two. -/
abbrev two : Fin 16 := 15

/-- One step of the search: record `j` if the pointer of `X[j]` is `v` and nothing was found. -/
def inner : Code .standard 16 := ram[
  s ← bx + j; s ← *s;
  if s = v then [ if found = nx then [ found ← j ] else [ t ← t ] ] else [ t ← t ];
  j ← j + one ]

/-- The index of `Z[k]`: the first `j` with the same pointer, written at `res + 1 + k`. -/
def outer : Code .standard 16 := ram[
  s ← bz + k; v ← *s; j ← #0; found ← nx;
  while j < nx do [ ⟪inner⟫ ];
  s ← res + one; s ← s + k; *s ← found; k ← k + one ]

/-- **The indices of `Z` in `X`** at the frontier: the length `|Z|`, then for each `Z[k]` the first
index of `X` holding the same pointer. -/
def program : Code .standard 16 := ram[
  one ← #1; two ← #2; res ← frontier; nz ← *pz; nx ← *px; *res ← nz;
  bz ← pz + two; bx ← px + two; k ← #0;
  while k < nz do [ ⟪outer⟫ ];
  s ← res + one; s ← s + nz; frontier ← s ]

/-- The instruction bound. -/
def time (nz nx : ℕ) : ℕ := nz * (10 * nx + 14) + 20

/-- The cells allocated. -/
def alloc (nz : ℕ) : ℕ := nz + 1

/-- **One step of the search.** -/
theorem inner_exec {w : ℕ} (y : Data 16) {BX V NX J : ℕ} (hbx : y.regs bx = BX)
    (hv : y.regs v = V) (hnx : y.regs nx = NX) (hj : y.regs j = J) (hone : y.regs one = 1)
    (hfit : Fits w (BX + J)) (hfitJ : Fits w (J + 1)) :
    ∃ z, ExecWithin w inner y z 8 ∧ z.mem = y.mem ∧ z.regs j = J + 1 ∧
      z.regs found = (if y.mem (BX + J) = V ∧ y.regs found = NX then J else y.regs found) ∧
      ∀ r : Fin 16, r ≠ s → r ≠ found → r ≠ j → r ≠ t → z.regs r = y.regs r := by
  unfold inner
  by_cases hp : y.mem (BX + J) = V
  · by_cases hF : y.regs found = NX
    · wram_exec [hbx, hj, hp, hv, hF, hnx, hone]
      refine ⟨rfl, by wram_simp, by wram_simp; simp [hp, hF], fun r a₁ a₂ a₃ a₄ => by wram_simp⟩
    · wram_exec [hbx, hj, hp, hv, hF, hnx, hone]
      refine ⟨rfl, by wram_simp, by wram_simp; simp [hF], fun r a₁ a₂ a₃ a₄ => by wram_simp⟩
  · wram_exec [hbx, hj, hp, hv, hnx, hone]
    refine ⟨rfl, by wram_simp, by wram_simp; simp [hp], fun r a₁ a₂ a₃ a₄ => by wram_simp⟩

/-- The invariant of the search after the indices `j' < J`: either the first match `found < J`,
or no match yet and `found = NX`. -/
def SearchInv (m : ℕ → ℕ) (BX V NX J F : ℕ) : Prop :=
  (F < J ∧ m (BX + F) = V ∧ ∀ j' < F, m (BX + j') ≠ V) ∨ (F = NX ∧ ∀ j' < J, m (BX + j') ≠ V)

/-- The invariant is preserved by one step. -/
theorem searchInv_step {m : ℕ → ℕ} {BX V NX J F : ℕ} (hJ : J < NX) (h : SearchInv m BX V NX J F) :
    SearchInv m BX V NX (J + 1) (if m (BX + J) = V ∧ F = NX then J else F) := by
  rcases h with ⟨hF, hm, hlt⟩ | ⟨hF, hne⟩
  · have hc : ¬(m (BX + J) = V ∧ F = NX) := fun hc => by omega
    rw [ite_eq_right hc]
    exact Or.inl ⟨by omega, hm, hlt⟩
  · by_cases hp : m (BX + J) = V
    · rw [ite_eq_left ⟨hp, hF⟩]
      exact Or.inl ⟨by omega, hp, hne⟩
    · have hc : ¬(m (BX + J) = V ∧ F = NX) := fun hc => hp hc.1
      rw [ite_eq_right hc]
      refine Or.inr ⟨hF, fun j' hj' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | h'
      · exact hne j' h'
      · rw [h']; exact hp

/-- The invariant of the outer loop after `K` indices, from the state `x₁` after the header. -/
def Inv {n : ℕ} (x₁ : Data 16) (X Z : List (Vec n)) (PZ PX f : ℕ) (K : ℕ) (y : Data 16) : Prop :=
  y.regs pz = PZ ∧ y.regs px = PX ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs nz = Z.length ∧
    y.regs nx = X.length ∧ y.regs bz = PZ + 2 ∧ y.regs bx = PX + 2 ∧ y.regs frontier = f ∧
    (∀ c, ¬(f + 1 ≤ c ∧ c < f + 1 + K) → y.mem c = x₁.mem c) ∧
    ∀ k' < K, ∃ j' : ℕ, y.mem (f + 1 + k') = j' ∧ ∃ hj : j' < X.length,
      ∃ hk : k' < Z.length, X[j'] = Z[k']

/-- **One index.** -/
theorem outer_exec {w n : ℕ} (x₁ : Data 16) {X Z : List (Vec n)} {PZ PX f : ℕ}
    (hX : VecListAt w x₁.mem PX X.get f) (hZ : VecListAt w x₁.mem PZ Z.get f)
    (hprov : ∀ k' (hk : k' < Z.length), ∃ j' : ℕ, ∃ _ : j' < X.length,
      x₁.mem (PZ + 2 + k') = x₁.mem (PX + 2 + j') ∧ Z[k'] = X[j'])
    (hfit : Fits w (f + 1 + Z.length + X.length + 2)) (y : Data 16)
    (hy : Inv x₁ X Z PZ PX f (y.regs k) y) (hK : y.regs k < Z.length) :
    ∃ z, ExecWithin w outer y z (10 * X.length + 12) ∧ Inv x₁ X Z PZ PX f (y.regs k + 1) z ∧
      z.regs k = y.regs k + 1 := by
  obtain ⟨K, hKe⟩ : ∃ K, y.regs k = K := ⟨_, rfl⟩
  rw [hKe] at hy hK ⊢
  obtain ⟨ypz, ypx, yres, yone, ynz, ynx, ybz, ybx, yfr, ymem, ycells⟩ := hy
  have hZ' := hZ
  obtain ⟨hZf, -, -, hZV⟩ := hZ'
  have hX' := hX
  obtain ⟨hXf, -, -, hXV⟩ := hX'
  have hfK : f + 1 + K < f + 1 + Z.length := by omega
  -- reads below `f` see the initial memory
  have hrd : ∀ c < f, y.mem c = x₁.mem c := fun c hc => ymem c (by omega)
  obtain ⟨V, hV⟩ : ∃ p, y.mem (PZ + 2 + K) = p := ⟨_, rfl⟩
  have fz : Fits w (PZ + 2 + K) := hfit.of_le (by omega)
  have fK1 : Fits w (K + 1) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ff1K : Fits w (f + 1 + K) := hfit.of_le (by omega)
  unfold outer
  wram_exec [ybz, hKe, hV, ynx]
  refine WP.name fun y₀ hy₀ => ?_
  -- the search loop
  let P : ℕ → Data 16 → Prop := fun J z =>
    z.mem = y.mem ∧ z.regs bx = PX + 2 ∧ z.regs v = V ∧ z.regs nx = X.length ∧ z.regs one = 1 ∧
      SearchInv y.mem (PX + 2) V X.length J (z.regs found) ∧
      ∀ r : Fin 16, r ≠ s → r ≠ found → r ≠ j → r ≠ t → r ≠ v → z.regs r = y.regs r
  have hy₀j : y₀.regs j = 0 := by subst hy₀; wram_simp
  have hP₀ : P (y₀.regs j) y₀ := by
    rw [hy₀j]
    subst hy₀
    refine ⟨rfl, by wram_simp [ybx], by wram_simp, by wram_simp [ynx], by wram_simp [yone], ?_,
      fun r a₁ a₂ a₃ a₄ a₅ => by wram_simp⟩
    right
    exact ⟨by wram_simp [ynx], fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
  obtain ⟨y₁, hrun, ⟨em₁, -, -, -, -, hS, k₁⟩, -⟩ := ExecWithin.loop_count (index := j)
    (limit := nx) (N := X.length) (body := inner) P (fun z hz => hz.2.2.2.1)
    (fun z hz hzJ => by
      obtain ⟨hzm, hzbx, hzv, hznx, hzone, hzS, hzk⟩ := hz
      obtain ⟨z', hz', hm', hj', hf', hk'⟩ := inner_exec (w := w) z hzbx hzv hznx rfl hzone
        (hfit.of_le (by omega)) (hfit.of_le (by omega))
      refine ⟨z', hz', ⟨by rw [hm', hzm], by rw [hk' bx (by decide) (by decide) (by decide)
        (by decide), hzbx], by rw [hk' v (by decide) (by decide) (by decide) (by decide), hzv],
        by rw [hk' nx (by decide) (by decide) (by decide) (by decide), hznx],
        by rw [hk' one (by decide) (by decide) (by decide) (by decide), hzone], ?_,
        fun r a₁ a₂ a₃ a₄ a₅ => by rw [hk' r a₁ a₂ a₃ a₄, hzk r a₁ a₂ a₃ a₄ a₅]⟩, hj'⟩
      rw [hf', hzm]
      exact searchInv_step hzJ hzS)
    (by rw [hy₀j]; exact Nat.zero_le _) hP₀
  rw [hy₀j, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  -- the first match exists and gives the index
  obtain ⟨j₀, hj₀, hpj₀, hZj₀⟩ := hprov K hK
  have hF : y₁.regs found < X.length ∧ y.mem (PX + 2 + y₁.regs found) = V := by
    rcases hS with ⟨hlt, hm, -⟩ | ⟨-, hne⟩
    · exact ⟨hlt, hm⟩
    · exfalso
      refine hne j₀ hj₀ ?_
      rw [hrd _ (by omega), ← hpj₀, ← hrd _ (by omega), hV]
  obtain ⟨hFlt, hFm⟩ := hF
  have hXZ : X[y₁.regs found] = Z[K] := by
    have h₁ := hXV ⟨y₁.regs found, hFlt⟩
    have h₂ := hXV ⟨j₀, hj₀⟩
    simp only [List.get_eq_getElem] at h₁ h₂
    rw [← hrd _ (by omega), hFm, ← hV, hrd _ (by omega), hpj₀] at h₁
    rw [hZj₀]
    exact vecAt_unique' h₁ h₂
  have y₁res : y₁.regs res = f := by
    rw [k₁ res (by decide) (by decide) (by decide) (by decide) (by decide), yres]
  have y₁one : y₁.regs one = 1 := by
    rw [k₁ one (by decide) (by decide) (by decide) (by decide) (by decide), yone]
  have y₁k : y₁.regs k = K := by
    rw [k₁ k (by decide) (by decide) (by decide) (by decide) (by decide), hKe]
  have hk' : ∀ r : Fin 16, r ≠ s → r ≠ found → r ≠ j → r ≠ t → r ≠ v → y₁.regs r = y.regs r :=
    fun r a₁ a₂ a₃ a₄ a₅ => k₁ r a₁ a₂ a₃ a₄ a₅
  wram_exec [y₁res, y₁one, y₁k]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, fun k' hk'' => ?_⟩, by wram_simp⟩
  · wram_simp; rw [hk' pz (by decide) (by decide) (by decide) (by decide) (by decide), ypz]
  · wram_simp; rw [hk' px (by decide) (by decide) (by decide) (by decide) (by decide), ypx]
  · wram_simp; exact y₁res
  · wram_simp; exact y₁one
  · wram_simp; rw [hk' nz (by decide) (by decide) (by decide) (by decide) (by decide), ynz]
  · wram_simp; rw [hk' nx (by decide) (by decide) (by decide) (by decide) (by decide), ynx]
  · wram_simp; rw [hk' bz (by decide) (by decide) (by decide) (by decide) (by decide), ybz]
  · wram_simp; rw [hk' bx (by decide) (by decide) (by decide) (by decide) (by decide), ybx]
  · wram_simp; rw [hk' frontier (by decide) (by decide) (by decide) (by decide) (by decide), yfr]
  · wram_simp
    rw [em₁, ymem c (by omega)]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk'' with h' | h'
    · obtain ⟨j', hj', hrest⟩ := ycells k' h'
      refine ⟨j', ?_, hrest⟩
      wram_simp
      rw [em₁, hj']
    · subst h'
      exact ⟨y₁.regs found, by wram_simp, hFlt, hK, hXZ⟩

/-- **The indices of a sublist on the word RAM.** For lists `Z`, `X` at `pz`, `px` (`VecListAt`)
below the frontier `f` such that every pointer of `Z` is a pointer of `X` holding the same vector
(as for the outputs of `EligibleW`), the program writes at `f` the array of the indices of `Z` in
`X` (`IdxArrAt`): for each `Z[k]`, an index `j` with `X[j] = Z[k]`. -/
theorem exec {w : ℕ} (x : Data 16) {n : ℕ} {X Z : List (Vec n)} {f : ℕ}
    (hf : x.regs frontier = f) (hX : VecListAt w x.mem (x.regs px) X.get f)
    (hZ : VecListAt w x.mem (x.regs pz) Z.get f)
    (hprov : ∀ k' (hk : k' < Z.length), ∃ j' : ℕ, ∃ _ : j' < X.length,
      x.mem (x.regs pz + 2 + k') = x.mem (x.regs px + 2 + j') ∧ Z[k'] = X[j'])
    (hfit : Fits w (f + 1 + Z.length + X.length + 2)) :
    ∃ y, ExecWithin w program x y (time Z.length X.length) ∧ y.regs res = f ∧
      IdxArrAt y.mem f X Z (y.regs frontier) ∧ y.regs frontier = f + alloc Z.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs pz = x.regs pz ∧ y.regs px = x.regs px := by
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  rw [hPZ] at hZ hprov
  rw [hPX] at hX hprov
  have hZ' := hZ
  obtain ⟨hZf, hZn, -, -⟩ := hZ'
  have hX' := hX
  obtain ⟨hXf, hXn, -, -⟩ := hX'
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by omega)
  have fz2 : Fits w (PZ + 2) := hfit.of_le (by omega)
  have fx2 : Fits w (PX + 2) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ff1z : Fits w (f + 1 + Z.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hf, hPZ, hPX, hZn, hXn]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨m₁f, m₁lo⟩ : x₁.mem f = Z.length ∧ ∀ c, c ≠ f → x₁.mem c = x.mem c := by
    subst hx₁
    exact ⟨by wram_simp, fun c hc => by wram_simp⟩
  have hX₁ : VecListAt w x₁.mem PX X.get f := hX.mono_mem fun c hc => m₁lo c (by omega)
  have hZ₁ : VecListAt w x₁.mem PZ Z.get f := hZ.mono_mem fun c hc => m₁lo c (by omega)
  have hprov₁ : ∀ k' (hk : k' < Z.length), ∃ j' : ℕ, ∃ _ : j' < X.length,
      x₁.mem (PZ + 2 + k') = x₁.mem (PX + 2 + j') ∧ Z[k'] = X[j'] := by
    intro k' hk
    obtain ⟨j', hj', h₁, h₂⟩ := hprov k' hk
    exact ⟨j', hj', by rw [m₁lo _ (by omega), m₁lo _ (by omega), h₁], h₂⟩
  have hx₁k : x₁.regs k = 0 := by subst hx₁; wram_simp
  have hI₀ : Inv x₁ X Z PZ PX f (x₁.regs k) x₁ := by
    rw [hx₁k]
    subst hx₁
    refine ⟨by wram_simp [hPZ], by wram_simp [hPX], by wram_simp [hf], by wram_simp,
      by wram_simp [hPZ, hZn], by wram_simp [hPX, hXn], by wram_simp [hPZ], by wram_simp [hPX],
      by wram_simp [hf], fun c hc => rfl, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
  obtain ⟨y, hrun, ⟨ypz, ypx, yres, yone, ynz, -, -, -, yfr, ymem, ycells⟩, -⟩ :=
    ExecWithin.loop_count (index := k) (limit := nz) (N := Z.length) (body := outer)
      (Inv x₁ X Z PZ PX f) (fun y hy => hy.2.2.2.2.1)
      (fun y hy hyK => outer_exec x₁ hX₁ hZ₁ hprov₁ hfit y hy hyK) (by rw [hx₁k]; omega) hI₀
  rw [hx₁k, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  wram_exec [yres, ynz, yone]
  refine ⟨by unfold time; nlinarith, by wram_simp; exact yres, ?_, by wram_simp; unfold alloc; omega,
    fun c hc => ?_, by wram_simp; rw [ypz, hPZ], by wram_simp; rw [ypx, hPX]⟩
  · wram_simp
    refine ⟨by omega, by rw [ymem f (by omega), m₁f], fun k' hk' => ?_⟩
    obtain ⟨j', hj', hlt, hk₂, he⟩ := ycells k' hk'
    rw [hj']
    exact ⟨hlt, he⟩
  · wram_simp
    rw [ymem c (by omega), m₁lo c (by omega)]

/-- **The indices of a sublist on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 16 → Fin r) (hg : g.Injective) (x : Data r) {n : ℕ}
    {X Z : List (Vec n)} {f : ℕ} (hf : x.regs (g frontier) = f)
    (hX : VecListAt w x.mem (x.regs (g px)) X.get f)
    (hZ : VecListAt w x.mem (x.regs (g pz)) Z.get f)
    (hprov : ∀ k' (hk : k' < Z.length), ∃ j' : ℕ, ∃ _ : j' < X.length,
      x.mem (x.regs (g pz) + 2 + k') = x.mem (x.regs (g px) + 2 + j') ∧ Z[k'] = X[j'])
    (hfit : Fits w (f + 1 + Z.length + X.length + 2)) :
    ∃ y, ExecWithin w (program.rename g) x y (time Z.length X.length) ∧ y.regs (g res) = f ∧
      IdxArrAt y.mem f X Z (y.regs (g frontier)) ∧ y.regs (g frontier) = f + alloc Z.length ∧
      (∀ c < f, y.mem c = x.mem c) ∧ y.regs (g pz) = x.regs (g pz) ∧
      y.regs (g px) = x.regs (g px) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec (x.comap g) hf hX hZ hprov hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end IdxOfW

/-! ### The greedy pivots of Eq. (15): `GreedyW` -/

section GreedyF

variable {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 s : ℚ}

/-- The greedy chain stops when `d ≤ 2 dim T`. -/
theorem greedyAuxF_stop {d fuel : ℕ} {zs : List (Vec n)}
    (h : d ≤ 2 * rankF (starsOfF G X rho2 s zs)) : greedyAuxF G X rho2 s d (fuel + 1) zs = zs := by
  rw [greedyAuxF, ite_eq_left h]

/-- The greedy chain stops when there is no eligible pivot. -/
theorem greedyAuxF_none {d fuel : ℕ} {zs : List (Vec n)}
    (h : ¬d ≤ 2 * rankF (starsOfF G X rho2 s zs))
    (hm : firstMaxF (greedyGainF G X rho2 s zs) (eligibleF G X rho2 s) = none) :
    greedyAuxF G X rho2 s d (fuel + 1) zs = zs := by
  rw [greedyAuxF, ite_eq_right h]
  simp only [hm]

/-- The greedy chain takes the first maximizer when it enlarges `T`. -/
theorem greedyAuxF_some {d fuel : ℕ} {zs : List (Vec n)} {z : Vec n}
    (h : ¬d ≤ 2 * rankF (starsOfF G X rho2 s zs))
    (hm : firstMaxF (greedyGainF G X rho2 s zs) (eligibleF G X rho2 s) = some z)
    (hg : rankF (starsOfF G X rho2 s zs) < greedyGainF G X rho2 s zs z) :
    greedyAuxF G X rho2 s d (fuel + 1) zs = greedyAuxF G X rho2 s d fuel (zs ++ [z]) := by
  rw [greedyAuxF, ite_eq_right h]
  simp only [hm, hg, ite_true]

/-- The greedy chain stops when the first maximizer does not enlarge `T`. -/
theorem greedyAuxF_reject {d fuel : ℕ} {zs : List (Vec n)} {z : Vec n}
    (h : ¬d ≤ 2 * rankF (starsOfF G X rho2 s zs))
    (hm : firstMaxF (greedyGainF G X rho2 s zs) (eligibleF G X rho2 s) = some z)
    (hg : ¬rankF (starsOfF G X rho2 s zs) < greedyGainF G X rho2 s zs z) :
    greedyAuxF G X rho2 s d (fuel + 1) zs = zs := by
  rw [greedyAuxF, ite_eq_right h]
  simp only [hm, hg, ite_false]

/-- **The first maximizer from a one-pass search**: if `Z[b]` maximizes `f` over `Z` and every
earlier element is strictly smaller, then `firstMaxF f Z = some Z[b]`. -/
theorem firstMaxF_eq_of_best {α : Type*} {f : α → ℕ} {Z : List α} {b : ℕ} (hb : b < Z.length)
    (hmax : ∀ j (hj : j < Z.length), f Z[j] ≤ f Z[b])
    (hfirst : ∀ j (hj : j < Z.length), j < b → f Z[j] < f Z[b]) : firstMaxF f Z = some Z[b] := by
  have hne : Z ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨⟨y, hy, hfy⟩, hle⟩ := listMaxF_spec f hne
  have hM : listMaxF f Z = f Z[b] := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
    have h₁ := hmax i hi
    have h₂ := hle Z[b] (List.getElem_mem hb)
    omega
  unfold firstMaxF
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp [hM], b, hb, rfl, fun j hj => ?_⟩
  have := hfirst j (by omega) hj
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- A star has at most `|X| + 1` points. -/
theorem length_starF_le (z : Vec n) : (starF G X rho2 s z).length ≤ X.length + 1 := by
  unfold starF neighborsF
  simp only [List.length_cons]
  have := List.length_filter_le (fun x => decide (x ≠ z ∧ s ≤ corrF G rho2 z x)) X
  omega

/-- The concatenated stars of `k` pivots have at most `k (|X| + 1)` points. -/
theorem length_starsOfF_le (zs : List (Vec n)) :
    (starsOfF G X rho2 s zs).length ≤ zs.length * (X.length + 1) := by
  unfold starsOfF
  rw [List.length_flatMap]
  have hs := List.sum_le_length_nsmul (zs.map fun z => (starF G X rho2 s z).length) (X.length + 1)
    fun y hy => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
      exact length_starF_le z
  rwa [List.length_map, smul_eq_mul] at hs

/-- The points of the star of a point of `X` lie in `X`. -/
theorem mem_of_mem_starF {z x : Vec n} (hz : z ∈ X) (hx : x ∈ starF G X rho2 s z) : x ∈ X := by
  unfold starF at hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hz
  · exact List.mem_of_mem_filter hx

/-- The points of the concatenated stars of pivots in `X` lie in `X`. -/
theorem mem_of_mem_starsOfF {zs : List (Vec n)} (hzs : ∀ z ∈ zs, z ∈ X) {x : Vec n}
    (hx : x ∈ starsOfF G X rho2 s zs) : x ∈ X := by
  unfold starsOfF at hx
  obtain ⟨z, hz, hx⟩ := List.mem_flatMap.1 hx
  exact mem_of_mem_starF (hzs z hz) hx

/-- `rankF L ≤ |L|`. -/
theorem rankF_le_length (L : List (Vec n)) : rankF L ≤ L.length := by
  have h := DichotomyW.length_pivotRows_le L
  have e : rankF L = (DichotomyW.elimState L).pivotRows.length := DichotomyW.length_basisF L
  omega

end GreedyF

namespace GreedyW

/-- Bank register `FilterW.pv` (`StarW`). -/
abbrev sPv : Fin 208 := 87
/-- Bank register `FilterW.pt` (`StarW`). -/
abbrev sPt : Fin 208 := 88
/-- Bank register `FilterW.pa` (`StarW`). -/
abbrev sPa : Fin 208 := 89
/-- Bank register `FilterW.piv` (`StarW`). -/
abbrev sPiv : Fin 208 := 90
/-- Bank register `FilterW.beta` (`StarW`). -/
abbrev sBeta : Fin 208 := 92
/-- Bank register `FilterW.frontier` (`StarW`). -/
abbrev sFrontier : Fin 208 := 93
/-- Bank register `FilterW.res` (`StarW`). -/
abbrev sRes : Fin 208 := 94
/-- Bank register `ConcatW.pa` (also `VSnocW.pa`, `ISnocW.pa`). -/
abbrev cPa : Fin 208 := 7
/-- Bank register `ConcatW.pb` (also `VSnocW.pb`, `ISnocW.pb`). -/
abbrev cPb : Fin 208 := 8
/-- Bank register `ConcatW.frontier` (also `VSnocW`, `ISnocW`). -/
abbrev cFrontier : Fin 208 := 9
/-- Bank register `ConcatW.res` (also `VSnocW`, `ISnocW`). -/
abbrev cRes : Fin 208 := 10
/-- Bank register `RankW.pl`. -/
abbrev rPl : Fin 208 := 170
/-- Bank register `RankW.beta`. -/
abbrev rBeta : Fin 208 := 171
/-- Bank register `RankW.half`. -/
abbrev rHalf : Fin 208 := 172
/-- Bank register `RankW.frontier`. -/
abbrev rFrontier : Fin 208 := 173
/-- Bank register `RankW.rk`. -/
abbrev rRk : Fin 208 := 174
/-- The point list `X` (`VecListAt`; preserved). -/
abbrev pv : Fin 208 := 180
/-- The correlation table of `X` (preserved). -/
abbrev pt : Fin 208 := 181
/-- The threshold `s` (preserved). -/
abbrev ps : Fin 208 := 182
/-- The eligible pivots `Z` (`VecListAt`; preserved). -/
abbrev pz : Fin 208 := 183
/-- The indices of `Z` in `X` (`IdxArrAt`; preserved). -/
abbrev pzi : Fin 208 := 184
/-- The radix (preserved). -/
abbrev beta : Fin 208 := 185
/-- `w / 2` (preserved). -/
abbrev half : Fin 208 := 186
/-- The frontier. -/
abbrev frontier : Fin 208 := 187
/-- The pivots chosen so far (`VecListAt`). -/
abbrev zs : Fin 208 := 188
/-- The indices of the pivots chosen so far (`IdxArrAt`). -/
abbrev zsi : Fin 208 := 189
/-- The concatenated stars `T` of the pivots chosen so far (`VecListAt`). -/
abbrev sS : Fin 208 := 190
/-- `rankF T`. -/
abbrev r : Fin 208 := 191
/-- `d = rankF X`. -/
abbrev d : Fin 208 := 192
/-- The round counter. -/
abbrev it : Fin 208 := 193
/-- The number `d + 1` of rounds. -/
abbrev lim : Fin 208 := 194
/-- `1` while the chain goes on. -/
abbrev go : Fin 208 := 195
/-- The candidate index. -/
abbrev k : Fin 208 := 196
/-- `|Z|`. -/
abbrev nz : Fin 208 := 197
/-- The best gain so far. -/
abbrev bestV : Fin 208 := 198
/-- The index of the first best candidate. -/
abbrev bestK : Fin 208 := 199
/-- The address of `T ++ starF z` for the best candidate `z`. -/
abbrev bestL : Fin 208 := 200
/-- The gain of the current candidate. -/
abbrev g : Fin 208 := 201
/-- The address of `T ++ starF z` for the current candidate `z`. -/
abbrev cur : Fin 208 := 202
/-- Scratch. -/
abbrev t : Fin 208 := 203
/-- Scratch. -/
abbrev u : Fin 208 := 204
/-- Constant one. -/
abbrev one : Fin 208 := 205
/-- Constant zero. -/
abbrev zero : Fin 208 := 206
/-- Constant two. -/
abbrev two : Fin 208 := 207

/-- **One candidate** `z = Z[k]` (index `Zi[k]` in `X`): its star (`StarW`), `T ++ starF z`
(`ConcatW`), its gain `rankF (T ++ starF z)` (`RankW`), and the update of the first best candidate
(at `k = 0`, or on a strictly larger gain). -/
def cand : Code .standard 208 := ram[
  t ← pzi + one; t ← t + k; t ← *t;
  sPv ← pv; sPt ← pt; sPa ← ps; sPiv ← t; sBeta ← beta; sFrontier ← frontier;
  ⟪ShellW.StarW.program.rename (natBank (by norm_num))⟫;
  u ← sRes; frontier ← sFrontier;
  cPa ← sS; cPb ← u; cFrontier ← frontier;
  ⟪ConcatW.program.rename (natBank (by norm_num))⟫;
  cur ← cRes; frontier ← cFrontier;
  rPl ← cur; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RankW.program.rename (natBank (by norm_num))⟫;
  g ← rRk; frontier ← rFrontier;
  if k = zero then [ bestV ← g; bestK ← k; bestL ← cur ] else [
    if bestV < g then [ bestV ← g; bestK ← k; bestL ← cur ] else [ t ← t ] ];
  k ← k + one ]

/-- The bound `(A + 1) (A + 2)` on the lengths of the lists `T ++ starF z`. -/
abbrev lenB (A : ℕ) : ℕ := (A + 1) * (A + 2)

/-- The instruction bound of one candidate. -/
def candTime (n A β L : ℕ) : ℕ :=
  ShellW.StarW.time n A β L + (7 * lenB A + 40) + RankW.time n (lenB A) β + 40

/-- The cells allocated by one candidate. -/
def candAlloc (n A β L : ℕ) : ℕ :=
  ShellW.StarW.alloc A β L + (lenB A + 2) + RankW.alloc n (lenB A) β

/-- **The state of the search** after the candidates `Z[j]`, `j < K`, for the pivots `zs`: nothing
for `K = 0`; otherwise the first best candidate `Z[bK]` (`bK < K`), its gain `bV` (the maximum of
the gains so far, strictly larger than the gains before `bK`), and the list `T ++ starF Z[bK]` at
`bL`. -/
def BestInv (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n)) (rho2 s : ℚ)
    (zs Z : List (Vec n)) (w : ℕ) (m : ℕ → ℕ) (K bV bK bL F : ℕ) : Prop :=
  K = 0 ∨ ∃ hb : bK < Z.length, bK < K ∧ bV = greedyGainF G X rho2 s zs Z[bK] ∧
    (∀ j (hj : j < Z.length), j < K → greedyGainF G X rho2 s zs Z[j] ≤ bV) ∧
    (∀ j (hj : j < Z.length), j < bK → greedyGainF G X rho2 s zs Z[j] < bV) ∧
    VecListAt w m bL (starsOfF G X rho2 s zs ++ starF G X rho2 s Z[bK]).get F

/-- The search state stays valid when memory below the bound is unchanged and the bound grows. -/
theorem BestInv.mono {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 s : ℚ}
    {zs Z : List (Vec n)} {w : ℕ} {m m' : ℕ → ℕ} {K bV bK bL F F' : ℕ}
    (h : BestInv G X rho2 s zs Z w m K bV bK bL F) (hm : ∀ a < F, m' a = m a) (hF : F ≤ F') :
    BestInv G X rho2 s zs Z w m' K bV bK bL F' := by
  rcases h with h | ⟨hb, h₁, h₂, h₃, h₄, h₅⟩
  · exact Or.inl h
  · exact Or.inr ⟨hb, h₁, h₂, h₃, h₄, Proj.vecListAt_mono (h₅.mono_mem hm) hF⟩

/-- `|T ++ starF z| ≤ lenB |X|` for at most `|X| + 1` pivots. -/
theorem length_append_starF_le {G : Matrix (Fin n) (Fin n) ℚ} {X : List (Vec n)} {rho2 s : ℚ}
    {zs : List (Vec n)} (hzs : zs.length ≤ X.length + 1) (z : Vec n) :
    (starsOfF G X rho2 s zs).length + (starF G X rho2 s z).length ≤ lenB X.length := by
  have h₁ := length_starsOfF_le (G := G) (X := X) (rho2 := rho2) (s := s) zs
  have h₂ := length_starF_le (G := G) (X := X) (rho2 := rho2) (s := s) z
  have h₃ : zs.length * (X.length + 1) ≤ (X.length + 1) * (X.length + 1) :=
    Nat.mul_le_mul_right _ hzs
  unfold lenB
  nlinarith

/-- A register from `180` on is not a bank register. -/
theorem ne_bank {q b : Fin 208} (hq : 180 ≤ q.val) (hb : b.val < 180) : q ≠ b := fun e => by
  rw [e] at hq; omega

set_option maxHeartbeats 1600000 in
/-- **One candidate on the word RAM.** -/
theorem cand_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 208) {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Vec n)} {rho2 s : ℚ} {zs Z : List (Vec n)} {F β L K : ℕ}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0) (hk : y.regs k = K) (hK : K < Z.length)
    (hpv : VecListAt w y.mem (y.regs pv) X.get F)
    (hpt : RatTableAt w y.mem (y.regs pt) (ShellW.corrTable G X rho2) F)
    (hps : RatAt w y.mem (y.regs ps) s F) (hpzi : IdxArrAt y.mem (y.regs pzi) X Z F)
    (hS : VecListAt w y.mem (y.regs sS) (starsOfF G X rho2 s zs).get F)
    (hzsX : ∀ z ∈ zs, z ∈ X) (hzsl : zs.length ≤ X.length + 1)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hsd : ratDigits w s ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (corrF G rho2 z x') ≤ L)
    (hbest : BestInv G X rho2 s zs Z w y.mem K (y.regs bestV) (y.regs bestK) (y.regs bestL) F)
    (hfit : Fits w (F + candAlloc n X.length β L)) :
    ∃ z, ExecWithin w cand y z (candTime n X.length β L) ∧ z.regs k = K + 1 ∧
      BestInv G X rho2 s zs Z w z.mem (K + 1) (z.regs bestV) (z.regs bestK) (z.regs bestL)
        (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + candAlloc n X.length β L ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 208, 180 ≤ q.val → q ≠ t → q ≠ u → q ≠ cur → q ≠ g → q ≠ frontier →
        q ≠ bestV → q ≠ bestK → q ≠ bestL → q ≠ k → z.regs q = y.regs q := by
  have hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ β :=
    fun v hv i => (DichotomyW.ratDigits_le_ratBits hw _).trans (hXb v hv i)
  obtain ⟨PZI, hPZI⟩ : ∃ p, y.regs pzi = p := ⟨_, rfl⟩
  rw [hPZI] at hpzi
  have hpzi' := hpzi
  obtain ⟨hzif, -, hziV⟩ := hpzi'
  obtain ⟨hI, hXI⟩ := hziV K hK
  generalize hIe : y.mem (PZI + 1 + K) = I at hI hXI
  have hca : candAlloc n X.length β L = ShellW.StarW.alloc X.length β L + (lenB X.length + 2) +
      RankW.alloc n (lenB X.length) β := rfl
  have hsa : X.length + 3 ≤ ShellW.StarW.alloc X.length β L := by
    unfold ShellW.StarW.alloc ShellW.FilterW.alloc; omega
  have fz1 : Fits w (PZI + 1) := hfit.of_le (by omega)
  have fz1K : Fits w (PZI + 1 + K) := hfit.of_le (by omega)
  unfold cand
  wram_exec [hPZI, hone, hk, hIe]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, k₁⟩ : x₁.mem = y.mem ∧ ∀ q : Fin 208, 180 ≤ q.val → q ≠ t → x₁.regs q = y.regs q := by
    subst hx₁
    refine ⟨rfl, fun q hq h₁ => ?_⟩
    have n₁ : q ≠ sPv := ne_bank hq (by decide)
    have n₂ : q ≠ sPt := ne_bank hq (by decide)
    have n₃ : q ≠ sPa := ne_bank hq (by decide)
    have n₄ : q ≠ sPiv := ne_bank hq (by decide)
    have n₅ : q ≠ sBeta := ne_bank hq (by decide)
    have n₆ : q ≠ sFrontier := ne_bank hq (by decide)
    wram_simp
  -- 1. the star of `Z[K] = X[I]`
  wram_call (ShellW.StarW.exec hw (x₁.comap (natBank (k := 104) (n := 208) (by norm_num)))
    (G := G) (X := X) (rho2 := rho2) (s := s) (i := I) (f := F) (ℓ := β) (L := L) hI
    (by show x₁.regs sBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs sFrontier = F; subst hx₁; wram_simp [hF])
    (by show x₁.regs sPiv = I; subst hx₁; wram_simp)
    (by show VecListAt w x₁.mem (x₁.regs sPv) X.get F; rw [em₁]; subst hx₁; wram_simp; exact hpv)
    (by show RatTableAt w x₁.mem (x₁.regs sPt) _ F; rw [em₁]; subst hx₁; wram_simp; exact hpt)
    (by show RatAt w x₁.mem (x₁.regs sPa) s F; rw [em₁]; subst hx₁; wram_simp; exact hps)
    hXd hsd (hTd _ (List.getElem_mem hI)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, -, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs sRes = F := hres₁
  have hfr₁' : y₁.regs sFrontier = F + X.length + 3 := hfr₁
  have k₂ : ∀ q : Fin 208, 180 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (by omega))
  replace hV₁ : VecListAt w y₁.mem F (starF G X rho2 s Z[K]).get (F + X.length + 3) := by
    rw [← hXI, ← hfr₁']; exact hV₁
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁sS : y₁.regs sS = y.regs sS := by rw [k₂ sS (by decide), k₁ sS (by decide) (by decide)]
  wram_exec [hres₁', hfr₁', y₁sS]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, x₂pa, x₂pb, x₂fr, k₃⟩ : x₂.mem = y₁.mem ∧ x₂.regs cPa = y.regs sS ∧
      x₂.regs cPb = F ∧ x₂.regs cFrontier = F + X.length + 3 ∧
      ∀ q : Fin 208, 180 ≤ q.val → q ≠ u → q ≠ frontier → x₂.regs q = y₁.regs q := by
    subst hx₂
    refine ⟨rfl, by wram_simp [y₁sS], by wram_simp, by wram_simp, fun q hq h₁ h₂ => ?_⟩
    have n₁ : q ≠ cPa := ne_bank hq (by decide)
    have n₂ : q ≠ cPb := ne_bank hq (by decide)
    have n₃ : q ≠ cFrontier := ne_bank hq (by decide)
    wram_simp
  -- 2. `T ++ starF z`
  have hlen := length_append_starF_le (G := G) (X := X) (rho2 := rho2) (s := s) hzsl Z[K]
  wram_call (ConcatW.exec (x₂.comap (natBank (k := 16) (n := 208) (by norm_num)))
    (A := starsOfF G X rho2 s zs) (B := starF G X rho2 s Z[K]) (f := F + X.length + 3)
    (by show x₂.regs cFrontier = _; exact x₂fr)
    (by show VecListAt w x₂.mem (x₂.regs cPa) _ _; rw [x₂pa, em₂]
        exact Proj.vecListAt_mono (hS.mono_mem hm₁) (by omega))
    (by show VecListAt w x₂.mem (x₂.regs cPb) _ _; rw [x₂pb, em₂]; exact hV₁)
    (hfit.of_le (by unfold ConcatW.alloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs cRes = F + X.length + 3 := hres₂
  have hfr₂' : y₂.regs cFrontier = F + X.length + 3 +
      ConcatW.alloc (starsOfF G X rho2 s zs).length (starF G X rho2 s Z[K]).length := hfr₂
  have k₄ : ∀ q : Fin 208, 180 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (by omega))
  replace hV₂ : VecListAt w y₂.mem (F + X.length + 3)
      (starsOfF G X rho2 s zs ++ starF G X rho2 s Z[K]).get (F + X.length + 3 +
        ConcatW.alloc (starsOfF G X rho2 s zs).length (starF G X rho2 s Z[K]).length) := by
    rw [← hfr₂']; exact hV₂
  have hm₂ : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hmem₂ a (by omega), em₂, hm₁ a ha]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₄ beta (by decide), k₃ beta (by decide) (by decide) (by decide),
      k₂ beta (by decide), k₁ beta (by decide) (by decide), hbeta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [k₄ half (by decide), k₃ half (by decide) (by decide) (by decide),
      k₂ half (by decide), k₁ half (by decide) (by decide), hhalf]
  wram_exec [hres₂', hfr₂', y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  obtain ⟨em₃, x₃pl, x₃beta, x₃half, x₃fr, x₃cur, k₅⟩ : x₃.mem = y₂.mem ∧
      x₃.regs rPl = F + X.length + 3 ∧ x₃.regs rBeta = radix w ∧ x₃.regs rHalf = w / 2 ∧
      x₃.regs rFrontier = F + X.length + 3 +
        ConcatW.alloc (starsOfF G X rho2 s zs).length (starF G X rho2 s Z[K]).length ∧
      x₃.regs cur = F + X.length + 3 ∧
      ∀ q : Fin 208, 180 ≤ q.val → q ≠ cur → q ≠ frontier → x₃.regs q = y₂.regs q := by
    subst hx₃
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun q hq h₁ h₂ => ?_⟩
    have n₁ : q ≠ rPl := ne_bank hq (by decide)
    have n₂ : q ≠ rBeta := ne_bank hq (by decide)
    have n₃ : q ≠ rHalf := ne_bank hq (by decide)
    have n₄ : q ≠ rFrontier := ne_bank hq (by decide)
    wram_simp
  -- 3. the gain `rankF (T ++ starF z)`
  have hbits : ∀ v ∈ starsOfF G X rho2 s zs ++ starF G X rho2 s Z[K], ∀ i, ratBits (v i) ≤ β := by
    intro v hv i
    rcases List.mem_append.1 hv with hv | hv
    · exact hXb v (mem_of_mem_starsOfF hzsX hv) i
    · rw [← hXI] at hv
      exact hXb v (mem_of_mem_starF (List.getElem_mem hI) hv) i
  wram_call (RankW.exec hw (x₃.comap (natBank (k := 180) (n := 208) (by norm_num)))
    (L := starsOfF G X rho2 s zs ++ starF G X rho2 s Z[K]) (N := lenB X.length) (β := β)
    (by show x₃.regs rBeta = radix w; exact x₃beta)
    (by show x₃.regs rHalf = w / 2; exact x₃half)
    (by show x₃.regs rFrontier = _; exact x₃fr)
    (by show VecListAt w x₃.mem (x₃.regs rPl) _ _; rw [x₃pl, em₃]; exact hV₂)
    (by rw [List.length_append]; exact hlen) hbits
    (hfit.of_le (by unfold ConcatW.alloc; omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hrk₃, hF0₃, hF1₃, hmem₃, -⟩, hout₃⟩
  have hrk₃' : y₃.regs rRk = greedyGainF G X rho2 s zs Z[K] := hrk₃
  have hF0₃' : F + X.length + 3 + ConcatW.alloc (starsOfF G X rho2 s zs).length
      (starF G X rho2 s Z[K]).length ≤ y₃.regs rFrontier := hF0₃
  have hF1₃' : y₃.regs rFrontier ≤ F + X.length + 3 + ConcatW.alloc (starsOfF G X rho2 s zs).length
      (starF G X rho2 s Z[K]).length + RankW.alloc n (lenB X.length) β := hF1₃
  have k₆ : ∀ q : Fin 208, 180 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (by omega))
  have hm₃ : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by rw [hmem₃ a (by omega), em₃, hm₂ a ha]
  -- registers after the three calls
  have kk : ∀ q : Fin 208, 180 ≤ q.val → q ≠ t → q ≠ u → q ≠ cur → q ≠ frontier →
      y₃.regs q = y.regs q := fun q hq a₁ a₂ a₃ a₄ => by
    rw [k₆ q hq, k₅ q hq a₃ a₄, k₄ q hq, k₃ q hq a₂ a₄, k₂ q hq, k₁ q hq a₁]
  have y₃k : y₃.regs k = K := by
    rw [kk k (by decide) (by decide) (by decide) (by decide) (by decide), hk]
  have y₃zero : y₃.regs zero = 0 := by
    rw [kk zero (by decide) (by decide) (by decide) (by decide) (by decide), hzero]
  have y₃one : y₃.regs one = 1 := by
    rw [kk one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have y₃cur : y₃.regs cur = F + X.length + 3 := by rw [k₆ cur (by decide), x₃cur]
  have y₃bV : y₃.regs bestV = y.regs bestV :=
    kk bestV (by decide) (by decide) (by decide) (by decide) (by decide)
  have y₃bK : y₃.regs bestK = y.regs bestK :=
    kk bestK (by decide) (by decide) (by decide) (by decide) (by decide)
  have y₃bL : y₃.regs bestL = y.regs bestL :=
    kk bestL (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcal : ConcatW.alloc (starsOfF G X rho2 s zs).length (starF G X rho2 s Z[K]).length ≤
      lenB X.length + 2 := by unfold ConcatW.alloc; omega
  have hlenC : ConcatW.time (starsOfF G X rho2 s zs).length (starF G X rho2 s Z[K]).length ≤
      7 * lenB X.length + 40 := by unfold ConcatW.time; omega
  have hct : candTime n X.length β L = ShellW.StarW.time n X.length β L + (7 * lenB X.length + 40) +
      RankW.time n (lenB X.length) β + 40 := rfl
  have hk1 : Fits w (K + 1) := hfit.of_le (by omega)
  -- the list `T ++ starF Z[K]` at its final bound
  have hV₂' : ∀ F', y₃.regs rFrontier ≤ F' → VecListAt w y₃.mem (F + X.length + 3)
      (starsOfF G X rho2 s zs ++ starF G X rho2 s Z[K]).get F' := fun F' hF' =>
    Proj.vecListAt_mono (hV₂.mono_mem fun a ha => by rw [hmem₃ a ha, em₃]) (by omega)
  have hbest₃ : ∀ F', y₃.regs rFrontier ≤ F' →
      BestInv G X rho2 s zs Z w y₃.mem K (y.regs bestV) (y.regs bestK) (y.regs bestL) F' :=
    fun F' hF' => hbest.mono (fun a ha => hm₃ a ha) (by omega)
  by_cases hK0 : K = 0
  · -- the first candidate is the first best one
    subst hK0
    wram_exec [hrk₃', y₃k, y₃zero, y₃cur, y₃one]
    refine ⟨by wram_simp, ?_, by wram_simp; omega, by wram_simp; rw [hca]; omega,
      fun a ha => by wram_simp; exact hm₃ a ha, fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ => ?_⟩
    · wram_simp
      refine Or.inr ⟨hK, by omega, rfl, fun j hj hj' => ?_, fun j hj hj' => absurd hj' (by omega),
        hV₂' _ le_rfl⟩
      have : j = 0 := by omega
      subst this; exact le_rfl
    · wram_simp
      exact kk q hq a₁ a₂ a₃ a₅
  · obtain ⟨hb, hbK, hbV, hmax, hfirst, hbL⟩ : ∃ hb : y.regs bestK < Z.length,
        y.regs bestK < K ∧ y.regs bestV = greedyGainF G X rho2 s zs Z[y.regs bestK] ∧
        (∀ j (hj : j < Z.length), j < K → greedyGainF G X rho2 s zs Z[j] ≤ y.regs bestV) ∧
        (∀ j (hj : j < Z.length), j < y.regs bestK → greedyGainF G X rho2 s zs Z[j] < y.regs bestV) ∧
        VecListAt w y.mem (y.regs bestL)
          (starsOfF G X rho2 s zs ++ starF G X rho2 s Z[y.regs bestK]).get F := by
      rcases hbest with h | h
      · exact absurd h hK0
      · exact h
    by_cases hlt : y.regs bestV < greedyGainF G X rho2 s zs Z[K]
    · -- a strictly larger gain: the new first best candidate
      wram_exec [hrk₃', y₃k, y₃zero, y₃cur, y₃one, hK0, y₃bV, hlt]
      refine ⟨by wram_simp, ?_, by wram_simp; omega, by wram_simp; rw [hca]; omega,
        fun a ha => by wram_simp; exact hm₃ a ha, fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ => ?_⟩
      · wram_simp
        refine Or.inr ⟨hK, by omega, rfl, fun j hj hj' => ?_, fun j hj hj' => ?_, hV₂' _ le_rfl⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | h'
          · exact (hmax j hj h').trans hlt.le
          · subst h'; exact le_rfl
        · exact lt_of_le_of_lt (hmax j hj hj') hlt
      · wram_simp
        exact kk q hq a₁ a₂ a₃ a₅
    · -- no improvement
      wram_exec [hrk₃', y₃k, y₃zero, y₃cur, y₃one, hK0, y₃bV, hlt]
      refine ⟨by wram_simp, ?_, by wram_simp; omega, by wram_simp; rw [hca]; omega,
        fun a ha => by wram_simp; exact hm₃ a ha, fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ => ?_⟩
      · wram_simp
        rw [y₃bV, y₃bK, y₃bL]
        refine Or.inr ⟨hb, by omega, hbV, fun j hj hj' => ?_, hfirst,
          Proj.vecListAt_mono (hbL.mono_mem fun a ha => hm₃ a ha) (by omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | h'
        · exact hmax j hj h'
        · subst h'; omega
      · wram_simp
        exact kk q hq a₁ a₂ a₃ a₅

/-- **The search** over all candidates (the first best candidate and its gain). -/
def search : Code .standard 208 := ram[
  k ← #0; bestV ← zero; bestK ← zero; bestL ← zero; while k < nz do [ ⟪cand⟫ ] ]

/-- **The search on the word RAM.** -/
theorem search_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 208) {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Vec n)} {rho2 s : ℚ} {zs Z : List (Vec n)} {F β L : ℕ}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0) (hnz : y.regs nz = Z.length)
    (hpv : VecListAt w y.mem (y.regs pv) X.get F)
    (hpt : RatTableAt w y.mem (y.regs pt) (ShellW.corrTable G X rho2) F)
    (hps : RatAt w y.mem (y.regs ps) s F) (hpzi : IdxArrAt y.mem (y.regs pzi) X Z F)
    (hS : VecListAt w y.mem (y.regs sS) (starsOfF G X rho2 s zs).get F)
    (hzsX : ∀ z ∈ zs, z ∈ X) (hzsl : zs.length ≤ X.length + 1)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hsd : ratDigits w s ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (corrF G rho2 z x') ≤ L)
    (hfit : Fits w (F + Z.length * candAlloc n X.length β L)) :
    ∃ z, ExecWithin w search y z (Z.length * (candTime n X.length β L + 2) + 6) ∧
      BestInv G X rho2 s zs Z w z.mem Z.length (z.regs bestV) (z.regs bestK) (z.regs bestL)
        (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + Z.length * candAlloc n X.length β L ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 208, 180 ≤ q.val → q ≠ t → q ≠ u → q ≠ cur → q ≠ g → q ≠ frontier →
        q ≠ bestV → q ≠ bestK → q ≠ bestL → q ≠ k → z.regs q = y.regs q := by
  unfold search
  wram_exec [hzero]
  refine WP.name fun y₀ hy₀ => ?_
  obtain ⟨em₀, y₀k, k₀⟩ : y₀.mem = y.mem ∧ y₀.regs k = 0 ∧
      ∀ q : Fin 208, q ≠ k → q ≠ bestV → q ≠ bestK → q ≠ bestL → y₀.regs q = y.regs q := by
    subst hy₀
    exact ⟨rfl, by wram_simp, fun q a₁ a₂ a₃ a₄ => by wram_simp⟩
  let P : ℕ → Data 208 → Prop := fun K z =>
    (∀ q : Fin 208, 180 ≤ q.val → q ≠ t → q ≠ u → q ≠ cur → q ≠ g → q ≠ frontier →
        q ≠ bestV → q ≠ bestK → q ≠ bestL → q ≠ k → z.regs q = y.regs q) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + K * candAlloc n X.length β L ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      BestInv G X rho2 s zs Z w z.mem K (z.regs bestV) (z.regs bestK) (z.regs bestL)
        (z.regs frontier)
  have hP₀ : P (y₀.regs k) y₀ := by
    rw [y₀k]
    refine ⟨fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ => k₀ q a₉ a₆ a₇ a₈, ?_, ?_,
      fun a ha => by rw [em₀], Or.inl rfl⟩
    · rw [k₀ frontier (by decide) (by decide) (by decide) (by decide), hF]
    · rw [k₀ frontier (by decide) (by decide) (by decide) (by decide), hF]; omega
  obtain ⟨y₁, hrun, ⟨k₁, hF0₁, hF1₁, hm₁, hb₁⟩, -⟩ := ExecWithin.loop_count (index := k)
    (limit := nz) (N := Z.length) (body := cand) P
    (fun z hz => by
      rw [hz.1 nz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hnz])
    (fun z hz hzK => by
      obtain ⟨kz, hF0, hF1, hm, hb⟩ := hz
      have e : ∀ q : Fin 208, q ∈ [beta, half, one, zero, pv, pt, ps, pzi, sS] →
          z.regs q = y.regs q := by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact kz _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
      have hmF : ∀ a < F, z.mem a = y.mem a := hm
      have hK1 : (z.regs k + 1) * candAlloc n X.length β L ≤ Z.length * candAlloc n X.length β L :=
        Nat.mul_le_mul_right _ hzK
      obtain ⟨z', hz', hk', hb', hF0', hF1', hm', kz'⟩ := cand_exec hw z (G := G) (X := X)
        (rho2 := rho2) (s := s) (zs := zs) (Z := Z) (F := z.regs frontier) (β := β) (L := L)
        (K := z.regs k)
        (by rw [e beta (by simp), hbeta]) (by rw [e half (by simp), hhalf]) rfl
        (by rw [e one (by simp), hone]) (by rw [e zero (by simp), hzero]) rfl hzK
        (by rw [e pv (by simp)]; exact Proj.vecListAt_mono (hpv.mono_mem hmF) hF0)
        (by rw [e pt (by simp)]; exact (hpt.mono_mem hmF).mono hF0)
        (by rw [e ps (by simp)]; exact (hps.mono_mem hmF).mono hF0)
        (by rw [e pzi (by simp)]; exact (hpzi.mono_mem hmF).mono hF0)
        (by rw [e sS (by simp)]; exact Proj.vecListAt_mono (hS.mono_mem hmF) hF0)
        hzsX hzsl hXb hsd hTd hb
        (hfit.of_le (by rw [Nat.add_mul, Nat.one_mul] at hK1; omega))
      refine ⟨z', hz', ⟨fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ => by
          rw [kz' q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉, kz q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉],
        by omega, by rw [Nat.add_mul, Nat.one_mul]; omega,
        fun a ha => by rw [hm' a (by omega), hm a ha], hb'⟩, hk'⟩)
    (by rw [y₀k]; exact Nat.zero_le _) hP₀
  rw [y₀k, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ⟨by omega, hb₁, hF0₁, hF1₁, hm₁, k₁⟩

/-- **Taking the first best candidate**: the pivots `zs ++ [Z[bK]]` (`VSnocW`), their indices
(`ISnocW`), the stars `T ++ starF Z[bK]` (at `bestL`) and their rank `bestV`. -/
def append : Code .standard 208 := ram[
  t ← pz + two; t ← t + bestK; t ← *t;
  cPa ← zs; cPb ← t; cFrontier ← frontier;
  ⟪VSnocW.program.rename (natBank (by norm_num))⟫;
  zs ← cRes; frontier ← cFrontier;
  t ← pzi + one; t ← t + bestK; t ← *t;
  cPa ← zsi; cPb ← t; cFrontier ← frontier;
  ⟪ISnocW.program.rename (natBank (by norm_num))⟫;
  zsi ← cRes; frontier ← cFrontier;
  sS ← bestL; r ← bestV ]

/-- The instruction bound of `append` for `k` pivots so far. -/
def appendTime (k : ℕ) : ℕ := VSnocW.time k + ISnocW.time k + 30

/-- The cells allocated by `append` for `k` pivots so far. -/
def appendAlloc (k : ℕ) : ℕ := VSnocW.alloc k + ISnocW.alloc k

set_option maxHeartbeats 800000 in
/-- **Taking the first best candidate on the word RAM.** -/
theorem append_exec {w : ℕ} (y : Data 208) {X : List (Vec n)}
    {zsL Z : List (Vec n)} {F bK : ℕ} (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (htwo : y.regs two = 2) (hbK : y.regs bestK = bK)
    (hb : bK < Z.length)
    (hpz : VecListAt w y.mem (y.regs pz) Z.get F) (hpzi : IdxArrAt y.mem (y.regs pzi) X Z F)
    (hzs : VecListAt w y.mem (y.regs zs) zsL.get F) (hzsi : IdxArrAt y.mem (y.regs zsi) X zsL F)
    (hfit : Fits w (F + appendAlloc zsL.length)) :
    ∃ z, ExecWithin w append y z (appendTime zsL.length) ∧
      VecListAt w z.mem (z.regs zs) (zsL ++ [Z[bK]]).get (z.regs frontier) ∧
      IdxArrAt z.mem (z.regs zsi) X (zsL ++ [Z[bK]]) (z.regs frontier) ∧
      z.regs sS = y.regs bestL ∧ z.regs r = y.regs bestV ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + appendAlloc zsL.length ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 208, 180 ≤ q.val → q ≠ t → q ≠ zs → q ≠ zsi → q ≠ frontier → q ≠ sS → q ≠ r →
        z.regs q = y.regs q := by
  obtain ⟨PZ, hPZ⟩ : ∃ p, y.regs pz = p := ⟨_, rfl⟩
  obtain ⟨PZI, hPZI⟩ : ∃ p, y.regs pzi = p := ⟨_, rfl⟩
  rw [hPZ] at hpz
  rw [hPZI] at hpzi
  have hpz' := hpz
  obtain ⟨hpzf, -, -, hZV⟩ := hpz'
  have hpzi' := hpzi
  obtain ⟨hzif, -, hziV⟩ := hpzi'
  obtain ⟨hJ, hXJ⟩ := hziV bK hb
  generalize hJe : y.mem (PZI + 1 + bK) = J at hJ hXJ
  have haa : appendAlloc zsL.length = VSnocW.alloc zsL.length + ISnocW.alloc zsL.length := rfl
  have hva : VSnocW.alloc zsL.length = zsL.length + 3 := rfl
  have hia : ISnocW.alloc (zsL ++ [Z[bK]]).length = zsL.length + 3 := by
    simp [ISnocW.alloc]
  have hia' : ISnocW.alloc zsL.length = zsL.length + 2 := rfl
  have fz2 : Fits w (PZ + 2) := hfit.of_le (by omega)
  have fz2k : Fits w (PZ + 2 + bK) := hfit.of_le (by omega)
  have fzi1 : Fits w (PZI + 1) := hfit.of_le (by omega)
  have fzi1k : Fits w (PZI + 1 + bK) := hfit.of_le (by omega)
  unfold append
  wram_exec [hPZ, htwo, hbK]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁pa, x₁pb, x₁fr, k₁⟩ : x₁.mem = y.mem ∧ x₁.regs cPa = y.regs zs ∧
      x₁.regs cPb = y.mem (PZ + 2 + bK) ∧ x₁.regs cFrontier = F ∧
      ∀ q : Fin 208, 180 ≤ q.val → q ≠ t → x₁.regs q = y.regs q := by
    subst hx₁
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp [hF], fun q hq h₁ => ?_⟩
    have n₁ : q ≠ cPa := ne_bank hq (by decide)
    have n₂ : q ≠ cPb := ne_bank hq (by decide)
    have n₃ : q ≠ cFrontier := ne_bank hq (by decide)
    wram_simp
  have hZb : VecAt w y.mem (y.mem (PZ + 2 + bK)) Z[bK] F := by
    have h := hZV ⟨bK, hb⟩
    simpa using h
  wram_call (VSnocW.exec (x₁.comap (natBank (k := 16) (n := 208) (by norm_num)))
    (A := zsL) (v := Z[bK]) (f := F) (by show x₁.regs cFrontier = F; exact x₁fr)
    (by show VecListAt w x₁.mem (x₁.regs cPa) _ _; rw [x₁pa, em₁]; exact hzs)
    (by show VecAt w x₁.mem (x₁.regs cPb) _ _; rw [x₁pb, em₁]; exact hZb)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs cRes = F := hres₁
  have hfr₁' : y₁.regs cFrontier = F + VSnocW.alloc zsL.length := hfr₁
  replace hV₁ : VecListAt w y₁.mem F (zsL ++ [Z[bK]]).get (F + VSnocW.alloc zsL.length) := by
    rw [← hfr₁']; exact hV₁
  have k₂ : ∀ q : Fin 208, 180 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (by omega))
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁pzi : y₁.regs pzi = PZI := by rw [k₂ pzi (by decide), k₁ pzi (by decide) (by decide), hPZI]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide), k₁ one (by decide) (by decide), hone]
  have y₁bK : y₁.regs bestK = bK := by rw [k₂ bestK (by decide), k₁ bestK (by decide) (by decide), hbK]
  have hJ₁ : y₁.mem (PZI + 1 + bK) = J := by rw [hm₁ _ (by omega), hJe]
  wram_exec [hres₁', hfr₁', y₁pzi, y₁one, y₁bK, hJ₁]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, x₂pa, x₂pb, x₂fr, x₂zs, k₃⟩ : x₂.mem = y₁.mem ∧ x₂.regs cPa = y.regs zsi ∧
      x₂.regs cPb = J ∧ x₂.regs cFrontier = F + VSnocW.alloc zsL.length ∧ x₂.regs zs = F ∧
      ∀ q : Fin 208, 180 ≤ q.val → q ≠ t → q ≠ zs → q ≠ frontier → x₂.regs q = y₁.regs q := by
    subst hx₂
    refine ⟨rfl, ?_, by wram_simp, by wram_simp, by wram_simp, fun q hq h₁ h₂ h₃ => ?_⟩
    · wram_simp; rw [k₂ zsi (by decide), k₁ zsi (by decide) (by decide)]
    · have n₁ : q ≠ cPa := ne_bank hq (by decide)
      have n₂ : q ≠ cPb := ne_bank hq (by decide)
      have n₃ : q ≠ cFrontier := ne_bank hq (by decide)
      wram_simp
  wram_call (ISnocW.exec (x₂.comap (natBank (k := 16) (n := 208) (by norm_num)))
    (X := X) (Z := zsL) (z := Z[bK]) (f := F + VSnocW.alloc zsL.length) (j := J)
    (by show x₂.regs cFrontier = _; exact x₂fr)
    (by show IdxArrAt x₂.mem (x₂.regs cPa) X zsL _; rw [x₂pa, em₂]
        exact (hzsi.mono_mem hm₁).mono (by omega))
    (by show x₂.regs cPb = J; exact x₂pb) hJ hXJ
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hI₂, hfr₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs cRes = F + VSnocW.alloc zsL.length := hres₂
  have hfr₂' : y₂.regs cFrontier = F + VSnocW.alloc zsL.length + ISnocW.alloc zsL.length := hfr₂
  replace hI₂ : IdxArrAt y₂.mem (F + VSnocW.alloc zsL.length) X (zsL ++ [Z[bK]])
      (F + VSnocW.alloc zsL.length + ISnocW.alloc zsL.length) := by
    rw [← hfr₂']; exact hI₂
  have k₄ : ∀ q : Fin 208, 180 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (by omega))
  have kk : ∀ q : Fin 208, 180 ≤ q.val → q ≠ t → q ≠ zs → q ≠ frontier → y₂.regs q = y.regs q :=
    fun q hq a₁ a₂ a₃ => by rw [k₄ q hq, k₃ q hq a₁ a₂ a₃, k₂ q hq, k₁ q hq a₁]
  have y₂zs : y₂.regs zs = F := by rw [k₄ zs (by decide), x₂zs]
  wram_exec [hres₂', hfr₂']
  refine ⟨by unfold appendTime; omega, ?_, ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, fun q hq a₁ a₂ a₃ a₄ a₅ a₆ => ?_⟩
  · wram_simp; rw [y₂zs]
    exact Proj.vecListAt_mono (hV₁.mono_mem fun a ha => by rw [hmem₂ a ha, em₂]) (by omega)
  · wram_simp; exact hI₂
  · wram_simp; rw [kk bestL (by decide) (by decide) (by decide) (by decide)]
  · wram_simp; rw [kk bestV (by decide) (by decide) (by decide) (by decide)]
  · wram_simp; rw [hmem₂ a (by omega), em₂, hm₁ a ha]
  · wram_simp; exact kk q hq a₁ a₂ a₄

/-- **The decision after the search**: stop if there is no candidate or if the first best one does
not enlarge `T`; otherwise take it (`append`). -/
def pick : Code .standard 208 := ram[
  if nz = zero then [ go ← zero ] else [ if r < bestV then [ ⟪append⟫ ] else [ go ← zero ] ] ]

/-- **One round of the greedy chain**: stop if `d ≤ 2 rankF T`; otherwise search and decide. -/
def round : Code .standard 208 := ram[
  t ← r + r;
  if t < d then [ ⟪search⟫; ⟪pick⟫ ] else [ go ← zero ] ]

/-- The instruction bound of a round, for `A = |X|`. -/
def roundTime (n A β L : ℕ) : ℕ := A * (candTime n A β L + 2) + appendTime A + 40

/-- The cells allocated by a round, for `A = |X|`. -/
def roundAlloc (n A β L : ℕ) : ℕ := A * candAlloc n A β L + appendAlloc A

set_option maxHeartbeats 1600000 in
/-- **One round on the word RAM**, refining one step of `greedyAuxF` with fuel `fuel + 1` from
the pivots `zsL`: the result is either `go = 1` with `greedyAuxF … (fuel + 1) zsL =
greedyAuxF … fuel zsL'` (the chain goes on with `zsL'`) or `go = 0` with
`greedyAuxF … (fuel + 1) zsL = zsL'` (the chain stops at `zsL'`). -/
theorem round_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 208) {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Vec n)} {rho2 s : ℚ} {zsL : List (Vec n)} {F β L D fuel : ℕ}
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0) (htwo : y.regs two = 2)
    (hnz : y.regs nz = (eligibleF G X rho2 s).length) (hd : y.regs d = D) (hgo : y.regs go = 1)
    (hpv : VecListAt w y.mem (y.regs pv) X.get F)
    (hpt : RatTableAt w y.mem (y.regs pt) (ShellW.corrTable G X rho2) F)
    (hps : RatAt w y.mem (y.regs ps) s F)
    (hpz : VecListAt w y.mem (y.regs pz) (eligibleF G X rho2 s).get F)
    (hpzi : IdxArrAt y.mem (y.regs pzi) X (eligibleF G X rho2 s) F)
    (hzs : VecListAt w y.mem (y.regs zs) zsL.get F) (hzsi : IdxArrAt y.mem (y.regs zsi) X zsL F)
    (hS : VecListAt w y.mem (y.regs sS) (starsOfF G X rho2 s zsL).get F)
    (hr : y.regs r = rankF (starsOfF G X rho2 s zsL))
    (hzsZ : ∀ z ∈ zsL, z ∈ eligibleF G X rho2 s) (hzsl : zsL.length ≤ X.length)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hsd : ratDigits w s ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (corrF G rho2 z x') ≤ L)
    (hfit : Fits w (F + roundAlloc n X.length β L)) :
    ∃ z, ExecWithin w round y z (roundTime n X.length β L) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + roundAlloc n X.length β L ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      (∀ q : Fin 208, 180 ≤ q.val → q ≠ t → q ≠ u → q ≠ cur → q ≠ g → q ≠ frontier →
        q ≠ bestV → q ≠ bestK → q ≠ bestL → q ≠ k → q ≠ zs → q ≠ zsi → q ≠ sS → q ≠ r →
        q ≠ go → z.regs q = y.regs q) ∧
      ∃ zsL' : List (Vec n), (∀ z ∈ zsL', z ∈ eligibleF G X rho2 s) ∧
        zsL'.length ≤ zsL.length + 1 ∧
        VecListAt w z.mem (z.regs zs) zsL'.get (z.regs frontier) ∧
        IdxArrAt z.mem (z.regs zsi) X zsL' (z.regs frontier) ∧
        VecListAt w z.mem (z.regs sS) (starsOfF G X rho2 s zsL').get (z.regs frontier) ∧
        z.regs r = rankF (starsOfF G X rho2 s zsL') ∧
        ((z.regs go = 1 ∧ greedyAuxF G X rho2 s D (fuel + 1) zsL =
            greedyAuxF G X rho2 s D fuel zsL') ∨
          (z.regs go = 0 ∧ greedyAuxF G X rho2 s D (fuel + 1) zsL = zsL')) := by
  set Z := eligibleF G X rho2 s with hZdef
  have hZX : ∀ z ∈ Z, z ∈ X := fun z hz => List.mem_of_mem_filter hz
  have hZl : Z.length ≤ X.length := List.length_filter_le _ _
  have hzsX : ∀ z ∈ zsL, z ∈ X := fun z hz => hZX z (hzsZ z hz)
  have hra : roundAlloc n X.length β L = X.length * candAlloc n X.length β L +
      appendAlloc X.length := rfl
  have hrt : roundTime n X.length β L = X.length * (candTime n X.length β L + 2) +
      appendTime X.length + 40 := rfl
  have hZa : Z.length * candAlloc n X.length β L ≤ X.length * candAlloc n X.length β L :=
    Nat.mul_le_mul_right _ hZl
  have hZt : Z.length * (candTime n X.length β L + 2) ≤
      X.length * (candTime n X.length β L + 2) := Nat.mul_le_mul_right _ hZl
  have hapA : appendAlloc zsL.length ≤ appendAlloc X.length := by
    unfold appendAlloc VSnocW.alloc ISnocW.alloc; omega
  have hapT : appendTime zsL.length ≤ appendTime X.length := by
    unfold appendTime VSnocW.time ISnocW.time; omega
  have fr2 : Fits w (y.regs r + y.regs r) := by
    have h₁ : rankF (starsOfF G X rho2 s zsL) ≤ (starsOfF G X rho2 s zsL).length :=
      rankF_le_length _
    have h₂ := length_starsOfF_le (G := G) (X := X) (rho2 := rho2) (s := s) zsL
    have h₃ : zsL.length * (X.length + 1) ≤ X.length * (X.length + 1) :=
      Nat.mul_le_mul_right _ hzsl
    have h₄ : X.length * (X.length + 1) + X.length * (X.length + 1) ≤
        X.length * candAlloc n X.length β L := by
      have : 2 * (X.length + 1) ≤ candAlloc n X.length β L := by
        unfold candAlloc lenB; nlinarith
      nlinarith
    exact hfit.of_le (by omega)
  unfold round
  by_cases hstop : D ≤ 2 * rankF (starsOfF G X rho2 s zsL)
  · -- the chain stops
    have hnt : ¬(y.regs r + y.regs r < D) := by rw [hr]; omega
    wram_exec [hnt, hd, hzero]
    refine ⟨by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp,
      fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ => by wram_simp,
      zsL, hzsZ, by omega, by wram_simp; rw [hF]; exact hzs, by wram_simp; rw [hF]; exact hzsi,
      by wram_simp; rw [hF]; exact hS, by wram_simp; exact hr,
      Or.inr ⟨by wram_simp, greedyAuxF_stop hstop⟩⟩
  · -- the search
    have hgo' : y.regs r + y.regs r < D := by rw [hr]; omega
    wram_exec [hgo', hd]
    refine WP.name fun x₁ hx₁ => ?_
    obtain ⟨em₁, k₁⟩ : x₁.mem = y.mem ∧ ∀ q : Fin 208, q ≠ t → x₁.regs q = y.regs q := by
      subst hx₁
      exact ⟨rfl, fun q h₁ => by wram_simp⟩
    have e₁ : ∀ q : Fin 208, q ∈ [beta, half, frontier, one, zero, two, nz, pv, pt, ps, pz, pzi,
        zs, zsi, sS, r, d, go] → x₁.regs q = y.regs q := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> exact k₁ _ (by decide)
    wram_call (search_exec hw x₁ (G := G) (X := X) (rho2 := rho2) (s := s) (zs := zsL) (Z := Z)
      (F := F) (β := β) (L := L) (by rw [e₁ beta (by simp), hbeta])
      (by rw [e₁ half (by simp), hhalf]) (by rw [e₁ frontier (by simp), hF])
      (by rw [e₁ one (by simp), hone]) (by rw [e₁ zero (by simp), hzero])
      (by rw [e₁ nz (by simp), hnz])
      (by rw [e₁ pv (by simp), em₁]; exact hpv) (by rw [e₁ pt (by simp), em₁]; exact hpt)
      (by rw [e₁ ps (by simp), em₁]; exact hps) (by rw [e₁ pzi (by simp), em₁]; exact hpzi)
      (by rw [e₁ sS (by simp), em₁]; exact hS) hzsX (by omega) hXb hsd hTd
      (hfit.of_le (by omega)))
      with y₁ ⟨hb₁, hF0₁, hF1₁, hm₁, k₂⟩
    have kk : ∀ q : Fin 208, 180 ≤ q.val → q ≠ t → q ≠ u → q ≠ cur → q ≠ g → q ≠ frontier →
        q ≠ bestV → q ≠ bestK → q ≠ bestL → q ≠ k → y₁.regs q = y.regs q :=
      fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ => by rw [k₂ q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉, k₁ q a₁]
    have y₁nz : y₁.regs nz = Z.length := by
      rw [kk nz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hnz]
    have y₁zero : y₁.regs zero = 0 := by
      rw [kk zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hzero]
    have y₁r : y₁.regs r = rankF (starsOfF G X rho2 s zsL) := by
      rw [kk r (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), hr]
    have hm₁' : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hm₁ a ha, em₁]
    have hrest : ∀ q : Fin 208, q ∈ [zs, zsi, sS, go, one, two, pz, pzi] → y₁.regs q = y.regs q := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact kk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
    by_cases hZ0 : Z.length = 0
    · -- no candidate
      have hZn : Z = [] := List.eq_nil_of_length_eq_zero hZ0
      have hfm : firstMaxF (greedyGainF G X rho2 s zsL) Z = none := by rw [hZn]; rfl
      unfold pick
      wram_exec [y₁nz, hZ0, y₁zero]
      refine ⟨by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact hm₁' a ha,
        fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ => by
          wram_simp; exact kk q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉,
        zsL, hzsZ, by omega, ?_, ?_, ?_, by wram_simp; exact y₁r,
        Or.inr ⟨by wram_simp, greedyAuxF_none hstop hfm⟩⟩
      · wram_simp; rw [hrest zs (by simp)]
        exact Proj.vecListAt_mono (hzs.mono_mem hm₁') hF0₁
      · wram_simp; rw [hrest zsi (by simp)]
        exact (hzsi.mono_mem hm₁').mono hF0₁
      · wram_simp; rw [hrest sS (by simp)]
        exact Proj.vecListAt_mono (hS.mono_mem hm₁') hF0₁
    · obtain ⟨hb, hbK, hbV, hmax, hfirst, hbL⟩ : ∃ hb : y₁.regs bestK < Z.length,
          y₁.regs bestK < Z.length ∧
          y₁.regs bestV = greedyGainF G X rho2 s zsL Z[y₁.regs bestK] ∧
          (∀ j (hj : j < Z.length), j < Z.length →
            greedyGainF G X rho2 s zsL Z[j] ≤ y₁.regs bestV) ∧
          (∀ j (hj : j < Z.length), j < y₁.regs bestK →
            greedyGainF G X rho2 s zsL Z[j] < y₁.regs bestV) ∧
          VecListAt w y₁.mem (y₁.regs bestL)
            (starsOfF G X rho2 s zsL ++ starF G X rho2 s Z[y₁.regs bestK]).get
            (y₁.regs frontier) := by
        rcases hb₁ with h | h
        · exact absurd h hZ0
        · exact h
      have hfm : firstMaxF (greedyGainF G X rho2 s zsL) Z = some Z[y₁.regs bestK] :=
        firstMaxF_eq_of_best hb (fun j hj => by rw [← hbV]; exact hmax j hj hj)
          (fun j hj hj' => by rw [← hbV]; exact hfirst j hj hj')
      have hZ0' : y₁.regs nz ≠ y₁.regs zero := by rw [y₁nz, y₁zero]; exact hZ0
      by_cases hlt : rankF (starsOfF G X rho2 s zsL) < greedyGainF G X rho2 s zsL Z[y₁.regs bestK]
      · -- the first best candidate enlarges `T`
        have hlt' : y₁.regs r < y₁.regs bestV := by rw [y₁r, hbV]; exact hlt
        unfold pick
        wram_exec [hZ0', hlt']
        wram_call (append_exec y₁ (X := X) (zsL := zsL) (Z := Z) (F := y₁.regs frontier)
          (bK := y₁.regs bestK) rfl (by rw [hrest one (by simp), hone])
          (by rw [hrest two (by simp), htwo]) rfl hb
          (by rw [hrest pz (by simp)]; exact Proj.vecListAt_mono (hpz.mono_mem hm₁') hF0₁)
          (by rw [hrest pzi (by simp)]; exact (hpzi.mono_mem hm₁').mono hF0₁)
          (by rw [hrest zs (by simp)]; exact Proj.vecListAt_mono (hzs.mono_mem hm₁') hF0₁)
          (by rw [hrest zsi (by simp)]; exact (hzsi.mono_mem hm₁').mono hF0₁)
          (hfit.of_le (by omega)))
          with y₂ ⟨hzs₂, hzsi₂, hsS₂, hr₂, hF0₂, hF1₂, hm₂, k₄⟩
        have hsplit := starsOfF_append_singleton (G := G) (X := X) (rho2 := rho2) (s := s) zsL
          Z[y₁.regs bestK]
        refine ⟨by omega, by omega, by omega, fun a ha => by rw [hm₂ a (by omega), hm₁' a ha],
          fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ => by
            rw [k₄ q hq a₁ a₁₀ a₁₁ a₅ a₁₂ a₁₃]; exact kk q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉,
          zsL ++ [Z[y₁.regs bestK]], fun z hz => ?_, by simp, hzs₂, hzsi₂, ?_, ?_,
          Or.inl ⟨?_, greedyAuxF_some hstop hfm hlt⟩⟩
        · rcases List.mem_append.1 hz with hz | hz
          · exact hzsZ z hz
          · rw [List.mem_singleton.1 hz]; exact List.getElem_mem hb
        · rw [hsS₂, hsplit]
          exact Proj.vecListAt_mono (hbL.mono_mem fun a ha => hm₂ a ha) hF0₂
        · rw [hr₂, hsplit, hbV]; rfl
        · rw [k₄ go (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hrest go (by simp), hgo]
      · -- it does not
        have hlt' : ¬(y₁.regs r < y₁.regs bestV) := by rw [y₁r, hbV]; exact hlt
        unfold pick
        wram_exec [hZ0', hlt']
        refine ⟨by wram_simp; omega, by wram_simp; omega,
          fun a ha => by wram_simp; exact hm₁' a ha,
          fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ => by
            wram_simp; exact kk q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉,
          zsL, hzsZ, by omega, ?_, ?_, ?_, by wram_simp; exact y₁r,
          Or.inr ⟨by wram_simp [y₁zero], greedyAuxF_reject hstop hfm hlt⟩⟩
        · wram_simp; rw [hrest zs (by simp)]
          exact Proj.vecListAt_mono (hzs.mono_mem hm₁') hF0₁
        · wram_simp; rw [hrest zsi (by simp)]
          exact (hzsi.mono_mem hm₁').mono hF0₁
        · wram_simp; rw [hrest sS (by simp)]
          exact Proj.vecListAt_mono (hS.mono_mem hm₁') hF0₁

/-- **One round of the counting loop**: a round of the chain while it goes on. -/
def step : Code .standard 208 := ram[
  if go = one then [ ⟪round⟫ ] else [ t ← t ];
  it ← it + one ]

/-- **The invariant of the counting loop** after `I` rounds, for the initial state `x`, the memory
`m₁` after the setup (valid below `F₁`) and `D = rankF X`: the input registers, constants and
bounds; and the pivots `zsL` so far (at most `I` of them, eligible) with their indices, stars and
rank, such that either the chain goes on (`go = 1`) and the greedy pivots are
`greedyAuxF … (D + 1 - I) zsL`, or it has stopped (`go = 0`) at `zsL`. -/
def OInv (x : Data 208) (m₁ : ℕ → ℕ) (G : Matrix (Fin n) (Fin n) ℚ) (X : List (Vec n))
    (rho2 : ℚ) (w D F₁ RA : ℕ) (I : ℕ) (y : Data 208) : Prop :=
  (∀ q : Fin 208, q ∈ [pv, pt, ps, pz, pzi, beta, half] → y.regs q = x.regs q) ∧
    y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs two = 2 ∧ y.regs d = D ∧ y.regs lim = D + 1 ∧
    y.regs nz = (eligibleF G X rho2 (thresholdF G X rho2)).length ∧
    F₁ ≤ y.regs frontier ∧ y.regs frontier ≤ F₁ + I * RA ∧ (∀ a < F₁, y.mem a = m₁ a) ∧
    ∃ zsL : List (Vec n), (∀ z ∈ zsL, z ∈ eligibleF G X rho2 (thresholdF G X rho2)) ∧
      zsL.length ≤ I ∧
      VecListAt w y.mem (y.regs zs) zsL.get (y.regs frontier) ∧
      IdxArrAt y.mem (y.regs zsi) X zsL (y.regs frontier) ∧
      VecListAt w y.mem (y.regs sS) (starsOfF G X rho2 (thresholdF G X rho2) zsL).get
        (y.regs frontier) ∧
      y.regs r = rankF (starsOfF G X rho2 (thresholdF G X rho2) zsL) ∧
      ((y.regs go = 1 ∧ greedyPivotsF G X rho2 =
          greedyAuxF G X rho2 (thresholdF G X rho2) D (D + 1 - I) zsL) ∨
        (y.regs go = 0 ∧ greedyPivotsF G X rho2 = zsL))

set_option maxHeartbeats 1600000 in
/-- **One round of the counting loop on the word RAM.** -/
theorem step_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 208) (m₁ : ℕ → ℕ) {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Vec n)} {rho2 : ℚ} {F₁ β L : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hpv : VecListAt w m₁ (x.regs pv) X.get F₁)
    (hpt : RatTableAt w m₁ (x.regs pt) (ShellW.corrTable G X rho2) F₁)
    (hps : RatAt w m₁ (x.regs ps) (thresholdF G X rho2) F₁)
    (hpz : VecListAt w m₁ (x.regs pz) (eligibleF G X rho2 (thresholdF G X rho2)).get F₁)
    (hpzi : IdxArrAt m₁ (x.regs pzi) X (eligibleF G X rho2 (thresholdF G X rho2)) F₁)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hsd : ratDigits w (thresholdF G X rho2) ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (corrF G rho2 z x') ≤ L)
    (hfit : Fits w (F₁ + (rankF X + 1) * roundAlloc n X.length β L)) (y : Data 208)
    (hy : OInv x m₁ G X rho2 w (rankF X) F₁ (roundAlloc n X.length β L) (y.regs it) y)
    (hI : y.regs it < rankF X + 1) :
    ∃ z, ExecWithin w step y z (roundTime n X.length β L + 4) ∧
      OInv x m₁ G X rho2 w (rankF X) F₁ (roundAlloc n X.length β L) (y.regs it + 1) z ∧
      z.regs it = y.regs it + 1 := by
  obtain ⟨I, hIe⟩ : ∃ i, y.regs it = i := ⟨_, rfl⟩
  rw [hIe] at hy hI ⊢
  obtain ⟨kin, yone, yzero, ytwo, yd, ylim, ynz, hF0, hF1, hm, zsL, hzsZ, hzsl, hzs, hzsi, hS, hr,
    hgo⟩ := hy
  have hDX : rankF X ≤ X.length := rankF_le_length X
  have hRA : (I + 1) * roundAlloc n X.length β L ≤ (rankF X + 1) * roundAlloc n X.length β L :=
    Nat.mul_le_mul_right _ hI
  have hRA1 : 1 ≤ roundAlloc n X.length β L := by
    unfold roundAlloc appendAlloc VSnocW.alloc ISnocW.alloc; omega
  have hDA : rankF X + 1 ≤ (rankF X + 1) * roundAlloc n X.length β L :=
    Nat.le_mul_of_pos_right _ hRA1
  have hI1 : Fits w (I + 1) := hfit.of_le (by omega)
  have e : ∀ q : Fin 208, q ∈ [pv, pt, ps, pz, pzi, beta, half] → y.regs q = x.regs q := kin
  have hmF : ∀ a < F₁, y.mem a = m₁ a := hm
  unfold step
  by_cases hg1 : y.regs go = 1
  · have hgo1 : greedyPivotsF G X rho2 =
        greedyAuxF G X rho2 (thresholdF G X rho2) (rankF X) (rankF X - I + 1) zsL := by
      rcases hgo with ⟨-, h⟩ | ⟨h0, -⟩
      · rw [h, show rankF X + 1 - I = rankF X - I + 1 by omega]
      · rw [h0] at hg1; exact absurd hg1 (by decide)
    wram_exec [hg1, yone]
    refine WP.name fun y₀ hy₀ => ?_
    have hy₀e : y₀ = y := hy₀
    subst hy₀e
    wram_call (round_exec hw y₀ (G := G) (X := X) (rho2 := rho2) (s := thresholdF G X rho2)
      (zsL := zsL) (F := y₀.regs frontier) (β := β) (L := L) (D := rankF X) (fuel := rankF X - I)
      (by rw [e beta (by simp), hbeta]) (by rw [e half (by simp), hhalf]) rfl yone yzero ytwo ynz
      yd hg1
      (by rw [e pv (by simp)]; exact Proj.vecListAt_mono (hpv.mono_mem hmF) hF0)
      (by rw [e pt (by simp)]; exact (hpt.mono_mem hmF).mono hF0)
      (by rw [e ps (by simp)]; exact (hps.mono_mem hmF).mono hF0)
      (by rw [e pz (by simp)]; exact Proj.vecListAt_mono (hpz.mono_mem hmF) hF0)
      (by rw [e pzi (by simp)]; exact (hpzi.mono_mem hmF).mono hF0)
      hzs hzsi hS hr hzsZ (by omega) hXb hsd hTd
      (hfit.of_le (by rw [Nat.add_mul, Nat.one_mul] at hRA; omega)))
      with y₁ ⟨hF0₁, hF1₁, hm₁, k₁, zsL', hzsZ', hzsl', hzs', hzsi', hS', hr', hgo'⟩
    have kk : ∀ q : Fin 208, q ∈ [pv, pt, ps, pz, pzi, beta, half, one, zero, two, d, lim, nz] →
        y₁.regs q = y₀.regs q := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact k₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
    have y₁it : y₁.regs it = I := by
      rw [k₁ it (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), hIe]
    have y₁one : y₁.regs one = 1 := by rw [kk one (by simp), yone]
    wram_exec [y₁it, y₁one]
    refine ⟨⟨fun q hq => ?_, by wram_simp; rw [kk one (by simp), yone],
      by wram_simp; rw [kk zero (by simp), yzero], by wram_simp; rw [kk two (by simp), ytwo],
      by wram_simp; rw [kk d (by simp), yd], by wram_simp; rw [kk lim (by simp), ylim],
      by wram_simp; rw [kk nz (by simp), ynz], by wram_simp; omega,
      by wram_simp; rw [Nat.add_mul, Nat.one_mul]; omega,
      fun a ha => by wram_simp; rw [hm₁ a (by omega), hmF a ha],
      zsL', hzsZ', by omega, by wram_simp; exact hzs', by wram_simp; exact hzsi',
      by wram_simp; exact hS', by wram_simp; exact hr', ?_⟩, by wram_simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (wram_simp; rw [kk _ (by simp)]; exact e _ (by simp))
    · rcases hgo' with ⟨h1, he⟩ | ⟨h0, he⟩
      · left
        refine ⟨by wram_simp; exact h1, ?_⟩
        rw [hgo1, he, show rankF X + 1 - (I + 1) = rankF X - I by omega]
      · right
        exact ⟨by wram_simp; exact h0, by rw [hgo1, he]⟩
  · have hg0 : y.regs go = 0 := by
      rcases hgo with ⟨h1, -⟩ | ⟨h0, -⟩
      · exact absurd h1 hg1
      · exact h0
    have hgo0 : greedyPivotsF G X rho2 = zsL := by
      rcases hgo with ⟨h1, -⟩ | ⟨-, h⟩
      · exact absurd h1 hg1
      · exact h
    have hne : y.regs go ≠ y.regs one := by rw [hg0, yone]; decide
    wram_exec [hne, hIe, yone]
    refine ⟨⟨fun q hq => ?_, by wram_simp; exact yone, by wram_simp; exact yzero,
      by wram_simp; exact ytwo, by wram_simp; exact yd, by wram_simp; exact ylim,
      by wram_simp; exact ynz, by wram_simp; omega,
      by wram_simp; rw [Nat.add_mul, Nat.one_mul]; omega, fun a ha => by wram_simp; exact hmF a ha,
      zsL, hzsZ, by omega, by wram_simp; exact hzs, by wram_simp; exact hzsi,
      by wram_simp; exact hS, by wram_simp; exact hr, Or.inr ⟨by wram_simp; exact hg0, hgo0⟩⟩,
      by wram_simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (wram_simp; exact e _ (by simp))

/-- **The greedy pivots of Eq. (15)** (`greedyPivotsF G X rho2`): `d = rankF X` (`RankW`), the
empty pivots and stars, then `d + 1` rounds of the chain (`step`). -/
def program : Code .standard 208 := ram[
  one ← #1; zero ← #0; two ← #2;
  rPl ← pv; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RankW.program.rename (natBank (by norm_num))⟫;
  d ← rRk; frontier ← rFrontier;
  t ← pv + one; t ← *t;
  *frontier ← zero; u ← frontier + one; *u ← t; u ← u + one; *u ← zero;
  zs ← frontier; sS ← frontier; zsi ← frontier + two; frontier ← u + one;
  r ← zero; nz ← *pz; lim ← d + one; go ← one; it ← #0;
  while it < lim do [ ⟪step⟫ ] ]

/-- The instruction bound of `GreedyW`, for dimension `n`, `A = |X|` points, entries of at most
`β` bits and correlations and threshold of at most `L` digits. -/
def time (n A β L : ℕ) : ℕ :=
  RankW.time n (lenB A) β + 40 + (A + 1) * (roundTime n A β L + 6) + 2

/-- The cells allocated by `GreedyW`. -/
def alloc (n A β L : ℕ) : ℕ := RankW.alloc n (lenB A) β + 3 + (A + 1) * roundAlloc n A β L

set_option maxHeartbeats 1600000 in
/-- **The greedy pivots on the word RAM.** For `X` at `pv` (`VecListAt`), its correlation table
at `pt`, the threshold `s = thresholdF G X ρ` at `ps`, the eligible pivots `Z = eligibleF G X ρ s`
at `pz` and their indices in `X` at `pzi`, below the frontier `f`, entries of `X` of at most `β`
bits, correlations and threshold of at most `L` digits, the program leaves the greedy pivots
`greedyPivotsF G X ρ` (Eq. (15)) at `zs` (`VecListAt`, sharing the vectors of `X`), their indices
at `zsi`, their concatenated stars `starsOfF G X ρ s zs` at `sS` and the rank of these in `r`,
within `time n |X| β L` instructions and `alloc n |X| β L` cells. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 208) {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Vec n)} {rho2 : ℚ} {f β L : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpv : VecListAt w x.mem (x.regs pv) X.get f)
    (hpt : RatTableAt w x.mem (x.regs pt) (ShellW.corrTable G X rho2) f)
    (hps : RatAt w x.mem (x.regs ps) (thresholdF G X rho2) f)
    (hpz : VecListAt w x.mem (x.regs pz) (eligibleF G X rho2 (thresholdF G X rho2)).get f)
    (hpzi : IdxArrAt x.mem (x.regs pzi) X (eligibleF G X rho2 (thresholdF G X rho2)) f)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hsd : ratDigits w (thresholdF G X rho2) ≤ L)
    (hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (corrF G rho2 z x') ≤ L)
    (hfit : Fits w (f + alloc n X.length β L)) :
    ∃ y, ExecWithin w program x y (time n X.length β L) ∧
      VecListAt w y.mem (y.regs zs) (greedyPivotsF G X rho2).get (y.regs frontier) ∧
      IdxArrAt y.mem (y.regs zsi) X (greedyPivotsF G X rho2) (y.regs frontier) ∧
      VecListAt w y.mem (y.regs sS)
        (starsOfF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2)).get (y.regs frontier) ∧
      y.regs r = rankF (starsOfF G X rho2 (thresholdF G X rho2) (greedyPivotsF G X rho2)) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n X.length β L ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 208, q ∈ [pv, pt, ps, pz, pzi, beta, half] → y.regs q = x.regs q := by
  obtain ⟨PV, hPV⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.regs pz = p := ⟨_, rfl⟩
  have hpv' := hpv
  rw [hPV] at hpv'
  obtain ⟨hpvf, -, hpvn, -⟩ := hpv'
  have hpz' := hpz
  rw [hPZ] at hpz'
  obtain ⟨hpzf, hpzn, -, -⟩ := hpz'
  have hal : alloc n X.length β L = RankW.alloc n (lenB X.length) β + 3 +
      (X.length + 1) * roundAlloc n X.length β L := rfl
  have hXN : X.length ≤ lenB X.length := by unfold lenB; nlinarith
  have hDX : rankF X ≤ X.length := rankF_le_length X
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hp1 : Fits w (PV + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hbeta, hhalf, hf, hPV]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁pl, x₁beta, x₁half, x₁fr, k₁⟩ : x₁.mem = x.mem ∧ x₁.regs rPl = PV ∧
      x₁.regs rBeta = radix w ∧ x₁.regs rHalf = w / 2 ∧ x₁.regs rFrontier = f ∧
      ∀ q : Fin 208, 180 ≤ q.val → q ≠ one → q ≠ zero → q ≠ two → x₁.regs q = x.regs q := by
    subst hx₁
    refine ⟨rfl, by wram_simp [hPV], by wram_simp [hbeta], by wram_simp [hhalf],
      by wram_simp [hf], fun q hq a₁ a₂ a₃ => ?_⟩
    have n₁ : q ≠ rPl := ne_bank hq (by decide)
    have n₂ : q ≠ rBeta := ne_bank hq (by decide)
    have n₃ : q ≠ rHalf := ne_bank hq (by decide)
    have n₄ : q ≠ rFrontier := ne_bank hq (by decide)
    wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  -- 1. `d = rankF X`
  wram_call (RankW.exec hw (x₁.comap (natBank (k := 180) (n := 208) (by norm_num)))
    (L := X) (N := lenB X.length) (β := β)
    (by show x₁.regs rBeta = radix w; exact x₁beta) (by show x₁.regs rHalf = w / 2; exact x₁half)
    (by show x₁.regs rFrontier = f; exact x₁fr)
    (by show VecListAt w x₁.mem (x₁.regs rPl) _ _; rw [x₁pl, em₁, ← hPV]; exact hpv)
    hXN hXb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hrk₁, hF0₁, hF1₁, hmem₁, -⟩, hout₁⟩
  have hrk₁' : y₁.regs rRk = rankF X := hrk₁
  obtain ⟨F₀, hF₀⟩ : ∃ F, y₁.regs rFrontier = F := ⟨_, rfl⟩
  have hF0₁' : f ≤ F₀ := by rw [← hF₀]; exact hF0₁
  have hF1₁' : F₀ ≤ f + RankW.alloc n (lenB X.length) β := by rw [← hF₀]; exact hF1₁
  have k₂ : ∀ q : Fin 208, 180 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (by omega))
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have kx : ∀ q : Fin 208, q ∈ [pv, pt, ps, pz, pzi, beta, half] → y₁.regs q = x.regs q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [k₂ _ (by decide), k₁ _ (by decide) (by decide) (by decide) (by decide)]
  have y₁pv : y₁.regs pv = PV := by rw [kx pv (by simp), hPV]
  have y₁pz : y₁.regs pz = PZ := by rw [kx pz (by simp), hPZ]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide), x₁one]
  have y₁zero : y₁.regs zero = 0 := by rw [k₂ zero (by decide), x₁zero]
  have y₁two : y₁.regs two = 2 := by rw [k₂ two (by decide), x₁two]
  have hPVn : y₁.mem (PV + 1) = n := by rw [hm₁ _ (by omega), hpvn]
  have hPZn : y₁.mem PZ = (eligibleF G X rho2 (thresholdF G X rho2)).length := by
    rw [hm₁ _ (by omega), hpzn]
  have fF1 : Fits w (F₀ + 1) := hfit.of_le (by omega)
  have fF2 : Fits w (F₀ + 2) := hfit.of_le (by omega)
  have fF3 : Fits w (F₀ + 2 + 1) := hfit.of_le (by omega)
  have fD1 : Fits w (rankF X + 1) := hfit.of_le (by omega)
  -- 2. the empty pivots and stars, the constants of the loop
  wram_exec [hrk₁', hF₀, y₁pv, y₁one, hPVn, y₁zero, y₁two, y₁pz, hPZn]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨m₂0, m₂1, m₂2, m₂lo, x₂zs, x₂sS, x₂zsi, x₂fr, x₂r, x₂nz, x₂lim, x₂go, x₂it, x₂d,
      x₂one, x₂zero, x₂two, k₃⟩ :
      x₂.mem F₀ = 0 ∧ x₂.mem (F₀ + 1) = n ∧ x₂.mem (F₀ + 2) = 0 ∧
      (∀ a < F₀, x₂.mem a = y₁.mem a) ∧ x₂.regs zs = F₀ ∧ x₂.regs sS = F₀ ∧
      x₂.regs zsi = F₀ + 2 ∧ x₂.regs frontier = F₀ + 2 + 1 ∧ x₂.regs r = 0 ∧
      x₂.regs nz = (eligibleF G X rho2 (thresholdF G X rho2)).length ∧
      x₂.regs lim = rankF X + 1 ∧ x₂.regs go = 1 ∧ x₂.regs it = 0 ∧ x₂.regs d = rankF X ∧
      x₂.regs one = 1 ∧ x₂.regs zero = 0 ∧ x₂.regs two = 2 ∧
      ∀ q : Fin 208, q ∈ [pv, pt, ps, pz, pzi, beta, half] → x₂.regs q = y₁.regs q := by
    subst hx₂
    refine ⟨by wram_simp, by wram_simp, by wram_simp, fun a ha => by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [y₁one],
      by wram_simp [y₁zero], by wram_simp [y₁two], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp
  have hmx : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by rw [m₂lo a (by omega), hm₁ a ha]
  have kx₂ : ∀ q : Fin 208, q ∈ [pv, pt, ps, pz, pzi, beta, half] → x₂.regs q = x.regs q :=
    fun q hq => by rw [k₃ q hq, kx q hq]
  -- 3. the counting loop
  set RA := roundAlloc n X.length β L with hRA
  set F₁ := F₀ + 2 + 1 with hF₁
  have hm₁f : ∀ a < f, x₂.mem a = x.mem a := hmx
  have hinp : VecListAt w x₂.mem (x.regs pv) X.get F₁ ∧
      RatTableAt w x₂.mem (x.regs pt) (ShellW.corrTable G X rho2) F₁ ∧
      RatAt w x₂.mem (x.regs ps) (thresholdF G X rho2) F₁ ∧
      VecListAt w x₂.mem (x.regs pz) (eligibleF G X rho2 (thresholdF G X rho2)).get F₁ ∧
      IdxArrAt x₂.mem (x.regs pzi) X (eligibleF G X rho2 (thresholdF G X rho2)) F₁ :=
    ⟨Proj.vecListAt_mono (hpv.mono_mem hmx) (by omega), (hpt.mono_mem hmx).mono (by omega),
      (hps.mono_mem hmx).mono (by omega), Proj.vecListAt_mono (hpz.mono_mem hmx) (by omega),
      (hpzi.mono_mem hmx).mono (by omega)⟩
  obtain ⟨iv, it', is', iz, izi⟩ := hinp
  have hstar0 : starsOfF G X rho2 (thresholdF G X rho2) ([] : List (Vec n)) = [] := rfl
  have hrank0 : rankF ([] : List (Vec n)) = 0 := by
    have := rankF_le_length ([] : List (Vec n)); simpa using this
  have hI₀ : OInv x x₂.mem G X rho2 w (rankF X) F₁ RA (x₂.regs it) x₂ := by
    rw [x₂it]
    refine ⟨kx₂, x₂one, x₂zero, x₂two, x₂d, x₂lim, x₂nz, by rw [x₂fr], by rw [x₂fr]; omega,
      fun a ha => rfl, [], fun z hz => absurd hz List.not_mem_nil, le_rfl, ?_, ?_, ?_, ?_,
      Or.inl ⟨x₂go, rfl⟩⟩
    · rw [x₂zs, x₂fr]
      exact ⟨by simp; omega, by rw [m₂0]; rfl, m₂1, fun j => absurd j.2 (by simp)⟩
    · rw [x₂zsi, x₂fr]
      exact ⟨by simp; omega, by rw [m₂2]; rfl, fun k hk => absurd hk (by simp)⟩
    · rw [x₂sS, x₂fr, hstar0]
      exact ⟨by simp; omega, by rw [m₂0]; rfl, m₂1, fun j => absurd j.2 (by simp)⟩
    · rw [x₂r, hstar0, hrank0]
  have hfitL : Fits w (F₁ + (rankF X + 1) * RA) := hfit.of_le (by
    have : (rankF X + 1) * RA ≤ (X.length + 1) * RA := Nat.mul_le_mul_right _ (by omega)
    omega)
  obtain ⟨y₃, hrun, hI₃, -⟩ := ExecWithin.loop_count (index := it) (limit := lim)
    (N := rankF X + 1) (body := step) (OInv x x₂.mem G X rho2 w (rankF X) F₁ RA)
    (fun z hz => hz.2.2.2.2.2.1)
    (fun z hz hzI => step_exec hw x x₂.mem (F₁ := F₁) (β := β) (L := L) hbeta hhalf iv it' is'
      iz izi hXb hsd hTd hfitL z hz hzI)
    (by rw [x₂it]; omega) hI₀
  rw [x₂it, Nat.sub_zero] at hrun
  obtain ⟨kin, -, -, -, -, -, -, hF0₃, hF1₃, hm₃, zsL, -, -, hzs₃, hzsi₃, hS₃, hr₃, hgo₃⟩ := hI₃
  have hzsL : greedyPivotsF G X rho2 = zsL := by
    rcases hgo₃ with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, Nat.sub_self]; rfl
    · exact h
  rw [← hzsL] at hzs₃ hzsi₃ hS₃ hr₃
  refine WP.of_execWithin hrun ⟨by
      have : (rankF X + 1) * (roundTime n X.length β L + 4 + 2) ≤
          (X.length + 1) * (roundTime n X.length β L + 6) := Nat.mul_le_mul (by omega) le_rfl
      unfold time; omega,
    hzs₃, hzsi₃, hS₃, hr₃, by omega, by
      have : (rankF X + 1) * RA ≤ (X.length + 1) * RA := Nat.mul_le_mul_right _ (by omega)
      omega,
    fun a ha => by rw [hm₃ a (by omega), hmx a ha], kin⟩

end GreedyW

/-! ### The data of one shell: `SideW` -/

namespace SideW

/-- Bank register `CorrTableW.pg`. -/
abbrev kPg : Fin 240 := 125
/-- Bank register `CorrTableW.pv`. -/
abbrev kPv : Fin 240 := 126
/-- Bank register `CorrTableW.pr`. -/
abbrev kPr : Fin 240 := 127
/-- Bank register `CorrTableW.beta`. -/
abbrev kBeta : Fin 240 := 128
/-- Bank register `CorrTableW.half`. -/
abbrev kHalf : Fin 240 := 129
/-- Bank register `CorrTableW.frontier`. -/
abbrev kFrontier : Fin 240 := 130
/-- Bank register `CorrTableW.res`. -/
abbrev kRes : Fin 240 := 131
/-- Bank register `ThresholdW.pv` (also `EligibleW.pv`). -/
abbrev hPv : Fin 240 := 104
/-- Bank register `ThresholdW.pt` (also `EligibleW.pt`). -/
abbrev hPt : Fin 240 := 105
/-- Bank register `ThresholdW.beta`. -/
abbrev hBeta : Fin 240 := 106
/-- Bank register `ThresholdW.frontier`. -/
abbrev hFrontier : Fin 240 := 107
/-- Bank register `ThresholdW.res`. -/
abbrev hRes : Fin 240 := 108
/-- Bank register `EligibleW.ps`. -/
abbrev ePs : Fin 240 := 106
/-- Bank register `EligibleW.beta`. -/
abbrev eBeta : Fin 240 := 107
/-- Bank register `EligibleW.frontier`. -/
abbrev eFrontier : Fin 240 := 108
/-- Bank register `EligibleW.res`. -/
abbrev eRes : Fin 240 := 109
/-- Bank register `IdxOfW.pz`. -/
abbrev iPz : Fin 240 := 0
/-- Bank register `IdxOfW.px`. -/
abbrev iPx : Fin 240 := 1
/-- Bank register `IdxOfW.frontier`. -/
abbrev iFrontier : Fin 240 := 2
/-- Bank register `IdxOfW.res`. -/
abbrev iRes : Fin 240 := 3
/-- The Gram matrix (`MatAt`; preserved). -/
abbrev wg : Fin 240 := 208
/-- The point list (`VecListAt`; preserved). -/
abbrev wx : Fin 240 := 209
/-- The squared radius (`RatAt`; preserved). -/
abbrev wr : Fin 240 := 210
/-- The radix (preserved). -/
abbrev beta : Fin 240 := 211
/-- `w / 2` (preserved). -/
abbrev half : Fin 240 := 212
/-- The frontier. -/
abbrev frontier : Fin 240 := 213
/-- Output: the correlation table. -/
abbrev wt : Fin 240 := 214
/-- Output: the threshold. -/
abbrev ws : Fin 240 := 215
/-- Output: the eligible pivots. -/
abbrev wz : Fin 240 := 216
/-- Output: the indices of the eligible pivots. -/
abbrev wzi : Fin 240 := 217

/-- **The data of one shell** `X` (Gram matrix `G`, squared radius `ρ`): the correlation table
(`CorrTableW`), the threshold `s = thresholdF G X ρ` (`ThresholdW`), the eligible pivots
`eligibleF G X ρ s` (`EligibleW`) and their indices in `X` (`IdxOfW`). -/
def program : Code .standard 240 := ram[
  kPg ← wg; kPv ← wx; kPr ← wr; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪ShellW.CorrTableW.program.rename (natBank (by norm_num))⟫;
  wt ← kRes; frontier ← kFrontier;
  hPv ← wx; hPt ← wt; hBeta ← beta; hFrontier ← frontier;
  ⟪ShellW.ThresholdW.program.rename (natBank (by norm_num))⟫;
  ws ← hRes; frontier ← hFrontier;
  hPv ← wx; hPt ← wt; ePs ← ws; eBeta ← beta; eFrontier ← frontier;
  ⟪ShellW.EligibleW.program.rename (natBank (by norm_num))⟫;
  wz ← eRes; frontier ← eFrontier;
  iPz ← wz; iPx ← wx; iFrontier ← frontier;
  ⟪IdxOfW.program.rename (natBank (by norm_num))⟫;
  wzi ← iRes; frontier ← iFrontier ]

/-- The digit bound of the correlations and the threshold, for entries of at most `β` bits. -/
abbrev cL (n β : ℕ) : ℕ := ShellW.corrDigits n β

/-- The instruction bound, for dimension `n`, `A` points and entries of at most `β` bits. -/
def time (n A β : ℕ) : ℕ :=
  ShellW.CorrTableW.time n A β β + ShellW.ThresholdW.time n A β (cL n β) +
    ShellW.EligibleW.time n A β (cL n β) + IdxOfW.time A A + 40

/-- The cells allocated. -/
def alloc (n A β : ℕ) : ℕ :=
  ShellW.CorrTableW.alloc n A β β + ShellW.ThresholdW.alloc A β (cL n β) +
    ShellW.EligibleW.alloc A β (cL n β) + (2 * A + 5)

/-- A register from `208` on is not a bank register. -/
theorem ne_bank' {q b : Fin 240} (hq : 208 ≤ q.val) (hb : b.val < 208) : q ≠ b := fun e => by
  rw [e] at hq; omega

set_option maxHeartbeats 1600000 in
/-- **The data of one shell on the word RAM.** For `G` at `wg` (`MatAt`), `X` at `wx`
(`VecListAt`) and `ρ` at `wr` (`RatAt`) below the frontier `f`, entries of at most `β` bits, the
program leaves at `wt`, `ws`, `wz`, `wzi` the correlation table `corrTable G X ρ`, the threshold
`thresholdF G X ρ`, the eligible pivots `eligibleF G X ρ (thresholdF G X ρ)` (sharing the vectors
of `X`) and their indices in `X`, within `time n |X| β` instructions and `alloc n |X| β` cells. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 240) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {X : List (Vec n)} {rho2 : ℚ} {f β : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs wg) G f) (hpv : VecListAt w x.mem (x.regs wx) X.get f)
    (hpr : RatAt w x.mem (x.regs wr) rho2 f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β)
    (hrb : ratBits rho2 ≤ β) (hfit : Fits w (f + alloc n X.length β)) :
    ∃ y, ExecWithin w program x y (time n X.length β) ∧
      RatTableAt w y.mem (y.regs wt) (ShellW.corrTable G X rho2) (y.regs frontier) ∧
      RatAt w y.mem (y.regs ws) (thresholdF G X rho2) (y.regs frontier) ∧
      VecListAt w y.mem (y.regs wz) (eligibleF G X rho2 (thresholdF G X rho2)).get
        (y.regs frontier) ∧
      IdxArrAt y.mem (y.regs wzi) X (eligibleF G X rho2 (thresholdF G X rho2)) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n X.length β ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      ∀ q : Fin 240, 208 ≤ q.val → q ≠ wt → q ≠ ws → q ≠ wz → q ≠ wzi → q ≠ frontier →
        y.regs q = x.regs q := by
  have hGd : ∀ i j, ratDigits w (G i j) ≤ β :=
    fun i j => (DichotomyW.ratDigits_le_ratBits hw _).trans (hGb i j)
  have hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ β :=
    fun v hv i => (DichotomyW.ratDigits_le_ratBits hw _).trans (hXb v hv i)
  have hrd : ratDigits w rho2 ≤ β := (DichotomyW.ratDigits_le_ratBits hw _).trans hrb
  have hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (corrF G rho2 z x') ≤ cL n β :=
    ShellW.corrDigits_le hw hGb hGd hXb hXd hrb hrd
  have hsd : ratDigits w (thresholdF G X rho2) ≤ cL n β :=
    (ShellW.sizes_thresholdF hw hGb hGd hXb hXd hrb hrd).2
  have hal : alloc n X.length β = ShellW.CorrTableW.alloc n X.length β β +
      ShellW.ThresholdW.alloc X.length β (cL n β) + ShellW.EligibleW.alloc X.length β (cL n β) +
      (2 * X.length + 5) := rfl
  have h6 : 6 ≤ ShellW.ThresholdW.alloc X.length β (cL n β) := by
    unfold ShellW.ThresholdW.alloc; omega
  have hel : X.length + 2 ≤ ShellW.EligibleW.alloc X.length β (cL n β) := by
    unfold ShellW.EligibleW.alloc; omega
  have hZl : (eligibleF G X rho2 (thresholdF G X rho2)).length ≤ X.length :=
    List.length_filter_le _ _
  unfold program
  wram_exec [hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, k₁⟩ : x₁.mem = x.mem ∧ ∀ q : Fin 240, 208 ≤ q.val → x₁.regs q = x.regs q := by
    subst hx₁
    refine ⟨rfl, fun q hq => ?_⟩
    have n₁ : q ≠ kPg := ne_bank' hq (by decide)
    have n₂ : q ≠ kPv := ne_bank' hq (by decide)
    have n₃ : q ≠ kPr := ne_bank' hq (by decide)
    have n₄ : q ≠ kBeta := ne_bank' hq (by decide)
    have n₅ : q ≠ kHalf := ne_bank' hq (by decide)
    have n₆ : q ≠ kFrontier := ne_bank' hq (by decide)
    wram_simp
  -- 1. the correlation table
  wram_call (ShellW.CorrTableW.exec hw (x₁.comap (natBank (k := 140) (n := 240) (by norm_num)))
    (G := G) (X := X) (rho2 := rho2) (f := f) (β := β) (ℓ := β)
    (by show x₁.regs kBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs kHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs kFrontier = f; subst hx₁; wram_simp [hf])
    (by show MatAt w x₁.mem (x₁.regs kPg) G f; rw [em₁]; subst hx₁; wram_simp; exact hpg)
    (by show VecListAt w x₁.mem (x₁.regs kPv) X.get f; rw [em₁]; subst hx₁; wram_simp; exact hpv)
    (by show RatAt w x₁.mem (x₁.regs kPr) rho2 f; rw [em₁]; subst hx₁; wram_simp; exact hpr)
    hGb hGd hXb hXd hrb hrd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hT₁, hF1₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs kRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs kFrontier = F := ⟨_, rfl⟩
  replace hT₁ : RatTableAt w y₁.mem f (ShellW.corrTable G X rho2) F₁ := by rw [← hF₁]; exact hT₁
  have hF1₁' : F₁ ≤ f + ShellW.CorrTableW.alloc n X.length β β := by rw [← hF₁]; exact hF1₁
  have hF0₁ : f + 2 ≤ F₁ := by have := hT₁.2.1; omega
  have k₂ : ∀ q : Fin 240, 208 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (by omega))
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁wx : y₁.regs wx = x.regs wx := by rw [k₂ wx (by decide), k₁ wx (by decide)]
  have y₁beta : y₁.regs beta = radix w := by rw [k₂ beta (by decide), k₁ beta (by decide), hbeta]
  have hpv₁ : VecListAt w y₁.mem (x.regs wx) X.get F₁ :=
    Proj.vecListAt_mono (hpv.mono_mem hm₁) (by omega)
  wram_exec [hres₁', hF₁, y₁wx, y₁beta]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, x₂pv, x₂pt, x₂beta, x₂fr, x₂wt, k₃⟩ : x₂.mem = y₁.mem ∧ x₂.regs hPv = x.regs wx ∧
      x₂.regs hPt = f ∧ x₂.regs hBeta = radix w ∧ x₂.regs hFrontier = F₁ ∧ x₂.regs wt = f ∧
      ∀ q : Fin 240, 208 ≤ q.val → q ≠ wt → q ≠ frontier → x₂.regs q = y₁.regs q := by
    subst hx₂
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun q hq a₁ a₂ => ?_⟩
    have n₁ : q ≠ hPv := ne_bank' hq (by decide)
    have n₂ : q ≠ hPt := ne_bank' hq (by decide)
    have n₃ : q ≠ hBeta := ne_bank' hq (by decide)
    have n₄ : q ≠ hFrontier := ne_bank' hq (by decide)
    wram_simp
  -- 2. the threshold
  wram_call (ShellW.ThresholdW.exec hw (x₂.comap (natBank (k := 122) (n := 240) (by norm_num)))
    (G := G) (X := X) (rho2 := rho2) (f := F₁) (ℓ := β) (L := cL n β)
    (by show x₂.regs hBeta = radix w; exact x₂beta) (by show x₂.regs hFrontier = F₁; exact x₂fr)
    (by show VecListAt w x₂.mem (x₂.regs hPv) X.get F₁; rw [x₂pv, em₂]; exact hpv₁)
    (by show RatTableAt w x₂.mem (x₂.regs hPt) _ F₁; rw [x₂pt, em₂]; exact hT₁)
    hXd hTd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hS₂, hF1₂, hmem₂, -⟩, hout₂⟩
  have hres₂' : y₂.regs hRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs hFrontier = F := ⟨_, rfl⟩
  replace hS₂ : RatAt w y₂.mem F₁ (thresholdF G X rho2) F₂ := by rw [← hF₂]; exact hS₂
  have hF1₂' : F₂ ≤ F₁ + 6 := by rw [← hF₂]; exact hF1₂
  have hF0₂ : F₁ + 1 < F₂ := hS₂.1
  have k₄ : ∀ q : Fin 240, 208 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (by omega))
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have y₂wx : y₂.regs wx = x.regs wx := by
    rw [k₄ wx (by decide), k₃ wx (by decide) (by decide) (by decide), y₁wx]
  have y₂wt : y₂.regs wt = f := by rw [k₄ wt (by decide), x₂wt]
  have y₂beta : y₂.regs beta = radix w := by
    rw [k₄ beta (by decide), k₃ beta (by decide) (by decide) (by decide), y₁beta]
  wram_exec [hres₂', hF₂, y₂wx, y₂wt, y₂beta]
  refine WP.name fun x₃ hx₃ => ?_
  obtain ⟨em₃, x₃pv, x₃pt, x₃ps, x₃beta, x₃fr, x₃ws, k₅⟩ : x₃.mem = y₂.mem ∧
      x₃.regs hPv = x.regs wx ∧ x₃.regs hPt = f ∧ x₃.regs ePs = F₁ ∧ x₃.regs eBeta = radix w ∧
      x₃.regs eFrontier = F₂ ∧ x₃.regs ws = F₁ ∧
      ∀ q : Fin 240, 208 ≤ q.val → q ≠ ws → q ≠ frontier → x₃.regs q = y₂.regs q := by
    subst hx₃
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, fun q hq a₁ a₂ => ?_⟩
    have n₁ : q ≠ hPv := ne_bank' hq (by decide)
    have n₂ : q ≠ hPt := ne_bank' hq (by decide)
    have n₃ : q ≠ ePs := ne_bank' hq (by decide)
    have n₄ : q ≠ eBeta := ne_bank' hq (by decide)
    have n₅ : q ≠ eFrontier := ne_bank' hq (by decide)
    wram_simp
  -- 3. the eligible pivots
  wram_call (ShellW.EligibleW.exec hw (x₃.comap (natBank (k := 118) (n := 240) (by norm_num)))
    (G := G) (X := X) (rho2 := rho2) (s' := thresholdF G X rho2) (f := F₂) (ℓ := β) (L := cL n β)
    (by show x₃.regs eBeta = radix w; exact x₃beta) (by show x₃.regs eFrontier = F₂; exact x₃fr)
    (by show VecListAt w x₃.mem (x₃.regs hPv) X.get F₂; rw [x₃pv, em₃]
        exact Proj.vecListAt_mono (hpv₁.mono_mem hm₂) (by omega))
    (by show RatTableAt w x₃.mem (x₃.regs hPt) _ F₂; rw [x₃pt, em₃]
        exact (hT₁.mono_mem hm₂).mono (by omega))
    (by show RatAt w x₃.mem (x₃.regs ePs) _ F₂; rw [x₃ps, em₃]; exact hS₂)
    hXd hsd hTd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hZ₃, hprov₃, hF₃, hmem₃, -⟩, hout₃⟩
  have hres₃' : y₃.regs eRes = F₂ := hres₃
  have hF₃' : y₃.regs eFrontier = F₂ + X.length + 2 := hF₃
  replace hZ₃ : VecListAt w y₃.mem F₂ (eligibleF G X rho2 (thresholdF G X rho2)).get
      (F₂ + X.length + 2) := by rw [← hF₃']; exact hZ₃
  have k₆ : ∀ q : Fin 240, 208 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (by omega))
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have y₃wx : y₃.regs wx = x.regs wx := by
    rw [k₆ wx (by decide), k₅ wx (by decide) (by decide) (by decide), y₂wx]
  wram_exec [hres₃', hF₃', y₃wx]
  refine WP.name fun x₄ hx₄ => ?_
  obtain ⟨em₄, x₄pz, x₄px, x₄fr, x₄wz, k₇⟩ : x₄.mem = y₃.mem ∧ x₄.regs iPz = F₂ ∧
      x₄.regs iPx = x.regs wx ∧ x₄.regs iFrontier = F₂ + X.length + 2 ∧ x₄.regs wz = F₂ ∧
      ∀ q : Fin 240, 208 ≤ q.val → q ≠ wz → q ≠ frontier → x₄.regs q = y₃.regs q := by
    subst hx₄
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun q hq a₁ a₂ => ?_⟩
    have n₁ : q ≠ iPz := ne_bank' hq (by decide)
    have n₂ : q ≠ iPx := ne_bank' hq (by decide)
    have n₃ : q ≠ iFrontier := ne_bank' hq (by decide)
    wram_simp
  -- 4. the indices of the eligible pivots
  have hpv₃ : VecListAt w y₃.mem (x.regs wx) X.get (F₂ + X.length + 2) :=
    Proj.vecListAt_mono ((hpv₁.mono_mem hm₂).mono_mem fun a ha => hm₃ a (by omega)) (by omega)
  have hpvx : ∀ j < X.length, y₃.mem (x.regs wx + 2 + j) = x.mem (x.regs wx + 2 + j) := by
    have hb := hpv.1
    intro j hj
    rw [hm₃ _ (by omega), hm₂ _ (by omega), hm₁ _ (by omega)]
  wram_call (IdxOfW.exec (x₄.comap (natBank (k := 16) (n := 240) (by norm_num)))
    (X := X) (Z := eligibleF G X rho2 (thresholdF G X rho2)) (f := F₂ + X.length + 2)
    (by show x₄.regs iFrontier = _; exact x₄fr)
    (by show VecListAt w x₄.mem (x₄.regs iPx) X.get _; rw [x₄px, em₄]; exact hpv₃)
    (by show VecListAt w x₄.mem (x₄.regs iPz) _ _; rw [x₄pz, em₄]; exact hZ₃)
    (by
      show ∀ k' (hk : k' < _), ∃ j' : ℕ, ∃ _ : j' < X.length,
        x₄.mem (x₄.regs iPz + 2 + k') = x₄.mem (x₄.regs iPx + 2 + j') ∧ _
      intro k' hk
      obtain ⟨j', hj', h₁, h₂⟩ := hprov₃ k' hk
      refine ⟨j', hj', ?_, h₂⟩
      rw [x₄pz, x₄px, em₄, hpvx j' hj']
      rw [show y₃.mem (F₂ + 2 + k') = (x₃.comap (natBank (k := 118) (n := 240) (by norm_num))).mem
          ((x₃.comap (natBank (k := 118) (n := 240) (by norm_num))).regs ShellW.EligibleW.pv + 2 + j')
        from h₁]
      show x₃.mem (x₃.regs hPv + 2 + j') = _
      rw [x₃pv, em₃, hm₂ _ (by have := hpv.1; omega), hm₁ _ (by have := hpv.1; omega)])
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hI₄, hF₄, hmem₄, -⟩, hout₄⟩
  have hres₄' : y₄.regs iRes = F₂ + X.length + 2 := hres₄
  have hF₄' : y₄.regs iFrontier = F₂ + X.length + 2 +
      IdxOfW.alloc (eligibleF G X rho2 (thresholdF G X rho2)).length := hF₄
  replace hI₄ : IdxArrAt y₄.mem (F₂ + X.length + 2) X (eligibleF G X rho2 (thresholdF G X rho2))
      (F₂ + X.length + 2 + IdxOfW.alloc (eligibleF G X rho2 (thresholdF G X rho2)).length) := by
    rw [← hF₄']; exact hI₄
  have k₈ : ∀ q : Fin 240, 208 ≤ q.val → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q (natBank_ne _ (by omega))
  have hm₄ : ∀ a < F₂ + X.length + 2, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  have y₄wz : y₄.regs wz = F₂ := by rw [k₈ wz (by decide), x₄wz]
  have y₄ws : y₄.regs ws = F₁ := by
    rw [k₈ ws (by decide), k₇ ws (by decide) (by decide) (by decide), k₆ ws (by decide), x₃ws]
  have y₄wt : y₄.regs wt = f := by
    rw [k₈ wt (by decide), k₇ wt (by decide) (by decide) (by decide), k₆ wt (by decide),
      k₅ wt (by decide) (by decide) (by decide), y₂wt]
  have kk : ∀ q : Fin 240, 208 ≤ q.val → q ≠ wt → q ≠ ws → q ≠ wz → q ≠ wzi → q ≠ frontier →
      y₄.regs q = x.regs q := fun q hq a₁ a₂ a₃ a₄ a₅ => by
    rw [k₈ q hq, k₇ q hq a₃ a₅, k₆ q hq, k₅ q hq a₂ a₅, k₄ q hq, k₃ q hq a₁ a₅, k₂ q hq, k₁ q hq]
  have hIl : IdxOfW.alloc (eligibleF G X rho2 (thresholdF G X rho2)).length ≤ X.length + 1 := by
    unfold IdxOfW.alloc; omega
  have hIt : IdxOfW.time (eligibleF G X rho2 (thresholdF G X rho2)).length X.length ≤
      IdxOfW.time X.length X.length := by unfold IdxOfW.time; nlinarith
  have hFF : F₂ + X.length + 2 ≤ f + ShellW.CorrTableW.alloc n X.length β β +
      ShellW.ThresholdW.alloc X.length β (cL n β) + ShellW.EligibleW.alloc X.length β (cL n β) := by
    omega
  wram_exec [hres₄', hF₄']
  refine ⟨by unfold time; omega, ?_, ?_, ?_, ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => ?_, fun q hq a₁ a₂ a₃ a₄ a₅ => by wram_simp; exact kk q hq a₁ a₂ a₃ a₄ a₅⟩
  · wram_simp; rw [y₄wt]
    exact (((hT₁.mono_mem hm₂).mono_mem fun a ha => hm₃ a (by omega)).mono_mem
      fun a ha => hm₄ a (by omega)).mono (by omega)
  · wram_simp; rw [y₄ws]
    exact ((hS₂.mono_mem hm₃).mono_mem fun a ha => hm₄ a (by omega)).mono (by omega)
  · wram_simp; rw [y₄wz]
    exact Proj.vecListAt_mono (hZ₃.mono_mem fun a ha => hm₄ a ha) (by omega)
  · wram_simp; exact hI₄
  · wram_simp
    rw [hm₄ a (by omega), hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]

end SideW

/-! ### The frame of a Step 5 call: `FrameW` -/

/-- The height of the data of a Step 5 call: the Gram matrices, the shells and the squared radii. -/
def dataHt (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (a : Machine.Step5Args n n') : ℕ :=
  max (max (htMat G) (htMat G'))
    (max (max (htPts a.2.1) (htPts a.2.2.1)) (max (ht a.2.2.2.1) (ht a.2.2.2.2)))

/-- The bit bound `2 · dataHt` of the entries of the data of a Step 5 call. -/
abbrev fβ (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (a : Machine.Step5Args n n') : ℕ := 2 * dataHt G G' a

namespace FrameW

/-- Bank register `SideW.wg`. -/
abbrev sWg : Fin 267 := 208
/-- Bank register `SideW.wx`. -/
abbrev sWx : Fin 267 := 209
/-- Bank register `SideW.wr`. -/
abbrev sWr : Fin 267 := 210
/-- Bank register `SideW.beta`. -/
abbrev sBeta : Fin 267 := 211
/-- Bank register `SideW.half`. -/
abbrev sHalf : Fin 267 := 212
/-- Bank register `SideW.frontier`. -/
abbrev sFrontier : Fin 267 := 213
/-- Bank register `SideW.wt`. -/
abbrev sWt : Fin 267 := 214
/-- Bank register `SideW.ws`. -/
abbrev sWs : Fin 267 := 215
/-- Bank register `SideW.wz`. -/
abbrev sWz : Fin 267 := 216
/-- Bank register `SideW.wzi`. -/
abbrev sWzi : Fin 267 := 217
/-- Bank register `GreedyW.pv`. -/
abbrev gPv : Fin 267 := 180
/-- Bank register `GreedyW.pt`. -/
abbrev gPt : Fin 267 := 181
/-- Bank register `GreedyW.ps`. -/
abbrev gPs : Fin 267 := 182
/-- Bank register `GreedyW.pz`. -/
abbrev gPz : Fin 267 := 183
/-- Bank register `GreedyW.pzi`. -/
abbrev gPzi : Fin 267 := 184
/-- Bank register `GreedyW.beta`. -/
abbrev gBeta : Fin 267 := 185
/-- Bank register `GreedyW.half`. -/
abbrev gHalf : Fin 267 := 186
/-- Bank register `GreedyW.frontier`. -/
abbrev gFrontier : Fin 267 := 187
/-- Bank register `GreedyW.zs`. -/
abbrev gZs : Fin 267 := 188
/-- Bank register `GreedyW.zsi`. -/
abbrev gZsi : Fin 267 := 189
/-- Bank register `GreedyW.r`. -/
abbrev gR : Fin 267 := 191
/-- The arguments `(D, X, X', ρ, ρ')` (`ShellCoW.Step5ArgAt`; preserved). -/
abbrev pa : Fin 267 := 240
/-- The environment (preserved). -/
abbrev env : Fin 267 := 241
/-- The radix (preserved). -/
abbrev beta : Fin 267 := 242
/-- `w / 2` (preserved). -/
abbrev half : Fin 267 := 243
/-- The frontier. -/
abbrev frontier : Fin 267 := 244
/-- Output: the frame record. -/
abbrev pfr : Fin 267 := 245
/-- `D`. -/
abbrev dd : Fin 267 := 246
/-- `X`. -/
abbrev px1 : Fin 267 := 247
/-- `X'`. -/
abbrev px2 : Fin 267 := 248
/-- `ρ`. -/
abbrev pr1 : Fin 267 := 249
/-- `ρ'`. -/
abbrev pr2 : Fin 267 := 250
/-- `G`. -/
abbrev pg1 : Fin 267 := 251
/-- `G'`. -/
abbrev pg2 : Fin 267 := 252
/-- The correlation table of `X`. -/
abbrev pt1 : Fin 267 := 253
/-- The threshold of `X`. -/
abbrev ps1 : Fin 267 := 254
/-- The eligible pivots of `X`. -/
abbrev pz1 : Fin 267 := 255
/-- Their indices. -/
abbrev pzi1 : Fin 267 := 256
/-- The correlation table of `X'`. -/
abbrev pt2 : Fin 267 := 257
/-- The threshold of `X'`. -/
abbrev ps2 : Fin 267 := 258
/-- The eligible target pivots `Z'`. -/
abbrev pz2 : Fin 267 := 259
/-- Their indices. -/
abbrev pzi2 : Fin 267 := 260
/-- The greedy pivots. -/
abbrev pzs : Fin 267 := 261
/-- Their indices. -/
abbrev pzsi : Fin 267 := 262
/-- The rank of their stars. -/
abbrev rr : Fin 267 := 263
/-- Scratch. -/
abbrev tb : Fin 267 := 264
/-- Constant one. -/
abbrev one : Fin 267 := 265

/-- **The frame record** at the frontier: `[D, →X, →X', →ρ, →ρ', →zs, →T, →T', →s, →s', →Z',
→zsI, →Z'I, rank]`. -/
def record : Code .standard 267 := ram[
  pfr ← frontier; tb ← frontier; *tb ← dd; tb ← tb + one; *tb ← px1; tb ← tb + one; *tb ← px2;
  tb ← tb + one; *tb ← pr1; tb ← tb + one; *tb ← pr2; tb ← tb + one; *tb ← pzs;
  tb ← tb + one; *tb ← pt1; tb ← tb + one; *tb ← pt2; tb ← tb + one; *tb ← ps1;
  tb ← tb + one; *tb ← ps2; tb ← tb + one; *tb ← pz2; tb ← tb + one; *tb ← pzsi;
  tb ← tb + one; *tb ← pzi2; tb ← tb + one; *tb ← rr; frontier ← tb + one ]

/-- The fourteen cells written by `record` at `F`, from the registers of `x`. -/
def RecCells (m : ℕ → ℕ) (F : ℕ) (x : Data 267) : Prop :=
  m F = x.regs dd ∧ m (F + 1) = x.regs px1 ∧ m (F + 2) = x.regs px2 ∧ m (F + 3) = x.regs pr1 ∧
    m (F + 4) = x.regs pr2 ∧ m (F + 5) = x.regs pzs ∧ m (F + 6) = x.regs pt1 ∧
    m (F + 7) = x.regs pt2 ∧ m (F + 8) = x.regs ps1 ∧ m (F + 9) = x.regs ps2 ∧
    m (F + 10) = x.regs pz2 ∧ m (F + 11) = x.regs pzsi ∧ m (F + 12) = x.regs pzi2 ∧
    m (F + 13) = x.regs rr

/-- `record` writes its fourteen cells at the frontier `F`, within `40` instructions. -/
theorem record_exec {w : ℕ} (x : Data 267) {F : ℕ} (hF : x.regs frontier = F)
    (h1 : x.regs one = 1) (hfit : Fits w (F + 14)) :
    ∃ y, ExecWithin w record x y 40 ∧ y.regs pfr = F ∧ y.regs frontier = F + 14 ∧
      RecCells y.mem F x ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 267, q ≠ pfr → q ≠ tb → q ≠ frontier → y.regs q = x.regs q := by
  have hfs : ∀ i, i ≤ 14 → Fits w (F + i) := fun i hi => hfit.of_le (by omega)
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
  unfold record
  wram_exec [hF, h1]
  refine ⟨by wram_simp, by wram_simp,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun a ha => by wram_simp, fun q a₁ a₂ a₃ => by wram_simp⟩ <;> wram_simp

/-- **The program**: the arguments and the environment; the data of `X` and of `X'` (`SideW`);
the greedy pivots (`GreedyW`); the frame record. -/
def program : Code .standard 267 := ram[
  one ← #1;
  dd ← *pa; tb ← pa + one; px1 ← *tb; tb ← tb + one; px2 ← *tb; tb ← tb + one; pr1 ← *tb;
  tb ← tb + one; pr2 ← *tb; pg1 ← *env; tb ← env + one; pg2 ← *tb;
  sWg ← pg1; sWx ← px1; sWr ← pr1; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪SideW.program.rename (natBank (by norm_num))⟫;
  pt1 ← sWt; ps1 ← sWs; pz1 ← sWz; pzi1 ← sWzi; frontier ← sFrontier;
  sWg ← pg2; sWx ← px2; sWr ← pr2; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪SideW.program.rename (natBank (by norm_num))⟫;
  pt2 ← sWt; ps2 ← sWs; pz2 ← sWz; pzi2 ← sWzi; frontier ← sFrontier;
  gPv ← px1; gPt ← pt1; gPs ← ps1; gPz ← pz1; gPzi ← pzi1; gBeta ← beta; gHalf ← half;
  gFrontier ← frontier;
  ⟪GreedyW.program.rename (natBank (by norm_num))⟫;
  pzs ← gZs; pzsi ← gZsi; rr ← gR; frontier ← gFrontier;
  ⟪record⟫ ]

/-- **The bound (instructions and cells) of the frame** of a Step 5 call on `a`, at the bit bound
`fβ G G' a` of its data. -/
def time (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (a : Machine.Step5Args n n') : ℕ :=
  SideW.time n a.2.1.length (fβ G G' a) + SideW.alloc n a.2.1.length (fβ G G' a) +
    SideW.time n' a.2.2.1.length (fβ G G' a) + SideW.alloc n' a.2.2.1.length (fβ G G' a) +
    GreedyW.time n a.2.1.length (fβ G G' a) (SideW.cL n (fβ G G' a)) +
    GreedyW.alloc n a.2.1.length (fβ G G' a) (SideW.cL n (fβ G G' a)) + 100

/-- A register from `240` on is not a bank register. -/
theorem ne_bank'' {q b : Fin 267} (hq : 240 ≤ q.val) (hb : b.val < 240) : q ≠ b := fun e => by
  rw [e] at hq; omega

set_option maxHeartbeats 3200000 in
/-- **The frame on the word RAM.** From the arguments `a = (D, X, X', ρ, ρ')` at `pa`
(`ShellCoW.Step5ArgAt`) and the environment `G`, `G'` at `env`, below the frontier `f`, the program
writes the frame `step5CoFrameOf G a` (`FrameAt`: the greedy pivots of Eq. (15) and the data of both
shells) at the address in `pfr`, within `time G G' a` instructions and cells; `pa`, `env`, `beta`
and `half` are preserved. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 267) {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {f : ℕ} {a : Machine.Step5Args n n'}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (harg : ShellCoW.Step5ArgAt w x.mem (x.regs pa) a f) (hfit : Fits w (f + time G G' a)) :
    ∃ y, ExecWithin w program x y (time G G' a) ∧
      FrameAt G G' w y.mem (y.regs pfr) (step5CoFrameOf G a) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + time G G' a ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs pa = x.regs pa ∧ y.regs env = x.regs env ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  obtain ⟨D, X, X', ρ, ρ'⟩ := a
  set β := fβ G G' (D, X, X', ρ, ρ') with hβ
  -- sizes of the data
  have hH : ∀ q : ℚ, ht q ≤ dataHt G G' (D, X, X', ρ, ρ') → ratBits q ≤ β := fun q hq => by
    have := GramRealizeW.ratBits_le_two_mul_ht q
    show ratBits q ≤ 2 * dataHt G G' (D, X, X', ρ, ρ'); omega
  have hGb : ∀ i j, ratBits (G i j) ≤ β := fun i j =>
    hH _ ((htMat_le_iff.1 le_rfl i j).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hG'b : ∀ i j, ratBits (G' i j) ≤ β := fun i j =>
    hH _ ((htMat_le_iff.1 le_rfl i j).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β := fun v hv i =>
    hH _ ((htPts_le_iff.1 le_rfl v hv i).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
  have hX'b : ∀ v ∈ X', ∀ i, ratBits (v i) ≤ β := fun v hv i =>
    hH _ ((htPts_le_iff.1 le_rfl v hv i).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
  have hrb : ratBits ρ ≤ β :=
    hH _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hr'b : ratBits ρ' ≤ β :=
    hH _ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hGd : ∀ i j, ratDigits w (G i j) ≤ β :=
    fun i j => (DichotomyW.ratDigits_le_ratBits hw _).trans (hGb i j)
  have hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ β :=
    fun v hv i => (DichotomyW.ratDigits_le_ratBits hw _).trans (hXb v hv i)
  have hrd : ratDigits w ρ ≤ β := (DichotomyW.ratDigits_le_ratBits hw _).trans hrb
  have hTd : ∀ z ∈ X, ∀ x' ∈ X, ratDigits w (corrF G ρ z x') ≤ SideW.cL n β :=
    ShellW.corrDigits_le hw hGb hGd hXb hXd hrb hrd
  have hsd : ratDigits w (thresholdF G X ρ) ≤ SideW.cL n β :=
    (ShellW.sizes_thresholdF hw hGb hGd hXb hXd hrb hrd).2
  -- the inputs
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPA] at harg
  rw [hE] at henv
  obtain ⟨hPAf, hD, hX, hX', hρ, hρ'⟩ := harg
  obtain ⟨hEf, hG, hG', -, -⟩ := henv
  have hT : time G G' (D, X, X', ρ, ρ') = SideW.time n X.length β + SideW.alloc n X.length β +
      SideW.time n' X'.length β + SideW.alloc n' X'.length β +
      GreedyW.time n X.length β (SideW.cL n β) + GreedyW.alloc n X.length β (SideW.cL n β) + 100 :=
    rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have fp1 : Fits w (PA + 1) := hfit.of_le (by omega)
  have fp2 : Fits w (PA + 1 + 1) := hfit.of_le (by omega)
  have fp3 : Fits w (PA + 1 + 1 + 1) := hfit.of_le (by omega)
  have fp4 : Fits w (PA + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  have fe1 : Fits w (E + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPA, hE, hD, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨em₁, x₁g, x₁x, x₁r, x₁beta, x₁half, x₁fr, k₁⟩ : x₁.mem = x.mem ∧
      x₁.regs sWg = x.mem E ∧ x₁.regs sWx = x.mem (PA + 1) ∧ x₁.regs sWr = x.mem (PA + 1 + 1 + 1) ∧
      x₁.regs sBeta = radix w ∧ x₁.regs sHalf = w / 2 ∧ x₁.regs sFrontier = f ∧
      (x₁.regs dd = D ∧ x₁.regs px1 = x.mem (PA + 1) ∧ x₁.regs px2 = x.mem (PA + 1 + 1) ∧
        x₁.regs pr1 = x.mem (PA + 1 + 1 + 1) ∧ x₁.regs pr2 = x.mem (PA + 1 + 1 + 1 + 1) ∧
        x₁.regs pg1 = x.mem E ∧ x₁.regs pg2 = x.mem (E + 1) ∧ x₁.regs one = 1 ∧
        x₁.regs pa = PA ∧ x₁.regs env = E ∧ x₁.regs beta = radix w ∧ x₁.regs half = w / 2 ∧
        x₁.regs frontier = f) := by
    subst hx₁
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [hPA], by wram_simp [hE],
      by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp [hf]⟩
  obtain ⟨x₁dd, x₁px1, x₁px2, x₁pr1, x₁pr2, x₁pg1, x₁pg2, x₁one, x₁pa, x₁env, x₁beta', x₁half',
    x₁fr'⟩ := k₁
  -- 1. the data of `X`
  wram_call (SideW.exec hw (x₁.comap (natBank (k := 240) (n := 267) (by norm_num)))
    (G := G) (X := X) (rho2 := ρ) (f := f) (β := β) x₁beta x₁half x₁fr
    (by show MatAt w x₁.mem (x₁.regs sWg) G f; rw [x₁g, em₁]; exact hG)
    (by show VecListAt w x₁.mem (x₁.regs sWx) X.get f; rw [x₁x, em₁]; exact hX)
    (by show RatAt w x₁.mem (x₁.regs sWr) ρ f; rw [x₁r, em₁]; exact hρ)
    hGb hXb hrb (hfit.of_le (by rw [hT]; omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hT₁, hS₁, hZ₁, hI₁, hF0₁, hF1₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs sFrontier = F := ⟨_, rfl⟩
  obtain ⟨PT1, hPT1⟩ : ∃ p, y₁.regs sWt = p := ⟨_, rfl⟩
  obtain ⟨PS1, hPS1⟩ : ∃ p, y₁.regs sWs = p := ⟨_, rfl⟩
  obtain ⟨PZ1, hPZ1⟩ : ∃ p, y₁.regs sWz = p := ⟨_, rfl⟩
  obtain ⟨PI1, hPI1⟩ : ∃ p, y₁.regs sWzi = p := ⟨_, rfl⟩
  replace hT₁ : RatTableAt w y₁.mem PT1 (ShellW.corrTable G X ρ) F₁ := by
    rw [← hPT1, ← hF₁]; exact hT₁
  replace hS₁ : RatAt w y₁.mem PS1 (thresholdF G X ρ) F₁ := by rw [← hPS1, ← hF₁]; exact hS₁
  replace hZ₁ : VecListAt w y₁.mem PZ1 (eligibleF G X ρ (thresholdF G X ρ)).get F₁ := by
    rw [← hPZ1, ← hF₁]; exact hZ₁
  replace hI₁ : IdxArrAt y₁.mem PI1 X (eligibleF G X ρ (thresholdF G X ρ)) F₁ := by
    rw [← hPI1, ← hF₁]; exact hI₁
  have hF0₁' : f ≤ F₁ := by rw [← hF₁]; exact hF0₁
  have hF1₁' : F₁ ≤ f + SideW.alloc n X.length β := by rw [← hF₁]; exact hF1₁
  have k₂ : ∀ q : Fin 267, 240 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (by omega))
  have hm₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  wram_exec [hPT1, hPS1, hPZ1, hPI1, hF₁, k₂ pg2 (by decide), x₁pg2, k₂ px2 (by decide), x₁px2,
    k₂ pr2 (by decide), x₁pr2, k₂ beta (by decide), x₁beta', k₂ half (by decide), x₁half']
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨em₂, x₂g, x₂x, x₂r, x₂beta, x₂half, x₂fr, k₃⟩ : x₂.mem = y₁.mem ∧
      x₂.regs sWg = x.mem (E + 1) ∧ x₂.regs sWx = x.mem (PA + 1 + 1) ∧
      x₂.regs sWr = x.mem (PA + 1 + 1 + 1 + 1) ∧ x₂.regs sBeta = radix w ∧
      x₂.regs sHalf = w / 2 ∧ x₂.regs sFrontier = F₁ ∧
      (x₂.regs pt1 = PT1 ∧ x₂.regs ps1 = PS1 ∧ x₂.regs pz1 = PZ1 ∧ x₂.regs pzi1 = PI1 ∧
        x₂.regs frontier = F₁ ∧
        ∀ q : Fin 267, 240 ≤ q.val → q ≠ pt1 → q ≠ ps1 → q ≠ pz1 → q ≠ pzi1 → q ≠ frontier →
          x₂.regs q = x₁.regs q) := by
    subst hx₂
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun q hq a₁ a₂ a₃ a₄ a₅ => ?_⟩
    have n₁ : q ≠ sWg := ne_bank'' hq (by decide)
    have n₂ : q ≠ sWx := ne_bank'' hq (by decide)
    have n₃ : q ≠ sWr := ne_bank'' hq (by decide)
    have n₄ : q ≠ sBeta := ne_bank'' hq (by decide)
    have n₅ : q ≠ sHalf := ne_bank'' hq (by decide)
    have n₆ : q ≠ sFrontier := ne_bank'' hq (by decide)
    wram_simp
    exact k₂ q hq
  obtain ⟨x₂pt1, x₂ps1, x₂pz1, x₂pzi1, x₂fr', k₃⟩ := k₃
  -- 2. the data of `X'`
  have hm₁' : ∀ c < f, x₂.mem c = x.mem c := fun c hc => by rw [em₂, hm₁ c hc]
  wram_call (SideW.exec hw (x₂.comap (natBank (k := 240) (n := 267) (by norm_num)))
    (G := G') (X := X') (rho2 := ρ') (f := F₁) (β := β) x₂beta x₂half x₂fr
    (by show MatAt w x₂.mem (x₂.regs sWg) G' F₁; rw [x₂g]
        exact RatVec.matAt_mono (hG'.mono_mem hm₁') hF0₁')
    (by show VecListAt w x₂.mem (x₂.regs sWx) X'.get F₁; rw [x₂x]
        exact Proj.vecListAt_mono (hX'.mono_mem hm₁') hF0₁')
    (by show RatAt w x₂.mem (x₂.regs sWr) ρ' F₁; rw [x₂r]; exact (hρ'.mono_mem hm₁').mono hF0₁')
    hG'b hX'b hr'b (hfit.of_le (by rw [hT]; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hT₂, hS₂, hZ₂, hI₂, hF0₂, hF1₂, hmem₂, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs sFrontier = F := ⟨_, rfl⟩
  obtain ⟨PT2, hPT2⟩ : ∃ p, y₂.regs sWt = p := ⟨_, rfl⟩
  obtain ⟨PS2, hPS2⟩ : ∃ p, y₂.regs sWs = p := ⟨_, rfl⟩
  obtain ⟨PZ2, hPZ2⟩ : ∃ p, y₂.regs sWz = p := ⟨_, rfl⟩
  obtain ⟨PI2, hPI2⟩ : ∃ p, y₂.regs sWzi = p := ⟨_, rfl⟩
  replace hT₂ : RatTableAt w y₂.mem PT2 (ShellW.corrTable G' X' ρ') F₂ := by
    rw [← hPT2, ← hF₂]; exact hT₂
  replace hS₂ : RatAt w y₂.mem PS2 (thresholdF G' X' ρ') F₂ := by rw [← hPS2, ← hF₂]; exact hS₂
  replace hZ₂ : VecListAt w y₂.mem PZ2 (eligibleF G' X' ρ' (thresholdF G' X' ρ')).get F₂ := by
    rw [← hPZ2, ← hF₂]; exact hZ₂
  replace hI₂ : IdxArrAt y₂.mem PI2 X' (eligibleF G' X' ρ' (thresholdF G' X' ρ')) F₂ := by
    rw [← hPI2, ← hF₂]; exact hI₂
  have hF0₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hF0₂
  have hF1₂' : F₂ ≤ F₁ + SideW.alloc n' X'.length β := by rw [← hF₂]; exact hF1₂
  have k₄ : ∀ q : Fin 267, 240 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (by omega))
  have hm₂ : ∀ c < F₁, y₂.mem c = y₁.mem c := fun c hc => by rw [hmem₂ c hc, em₂]
  have r₂ : ∀ q : Fin 267, 240 ≤ q.val → q ≠ pt1 → q ≠ ps1 → q ≠ pz1 → q ≠ pzi1 →
      q ≠ frontier → y₂.regs q = x₁.regs q := fun q hq a₁ a₂ a₃ a₄ a₅ => by
    rw [k₄ q hq, k₃ q hq a₁ a₂ a₃ a₄ a₅]
  wram_exec [hPT2, hPS2, hPZ2, hPI2, hF₂, r₂ px1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), x₁px1, k₄ pt1 (by decide), x₂pt1, k₄ ps1 (by decide), x₂ps1,
    k₄ pz1 (by decide), x₂pz1, k₄ pzi1 (by decide), x₂pzi1,
    r₂ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁beta',
    r₂ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁half']
  refine WP.name fun x₃ hx₃ => ?_
  obtain ⟨em₃, x₃v, x₃t, x₃s, x₃z, x₃zi, x₃beta, x₃half, x₃fr, k₅⟩ : x₃.mem = y₂.mem ∧
      x₃.regs gPv = x.mem (PA + 1) ∧ x₃.regs gPt = PT1 ∧ x₃.regs gPs = PS1 ∧
      x₃.regs gPz = PZ1 ∧ x₃.regs gPzi = PI1 ∧ x₃.regs gBeta = radix w ∧
      x₃.regs gHalf = w / 2 ∧ x₃.regs gFrontier = F₂ ∧
      (x₃.regs pt2 = PT2 ∧ x₃.regs ps2 = PS2 ∧ x₃.regs pz2 = PZ2 ∧ x₃.regs pzi2 = PI2 ∧
        x₃.regs frontier = F₂ ∧
        ∀ q : Fin 267, 240 ≤ q.val → q ≠ pt2 → q ≠ ps2 → q ≠ pz2 → q ≠ pzi2 → q ≠ frontier →
          x₃.regs q = y₂.regs q) := by
    subst hx₃
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, fun q hq a₁ a₂ a₃ a₄ a₅ => ?_⟩
    have n₁ : q ≠ gPv := ne_bank'' hq (by decide)
    have n₂ : q ≠ gPt := ne_bank'' hq (by decide)
    have n₃ : q ≠ gPs := ne_bank'' hq (by decide)
    have n₄ : q ≠ gPz := ne_bank'' hq (by decide)
    have n₅ : q ≠ gPzi := ne_bank'' hq (by decide)
    have n₆ : q ≠ gBeta := ne_bank'' hq (by decide)
    have n₇ : q ≠ gHalf := ne_bank'' hq (by decide)
    have n₈ : q ≠ gFrontier := ne_bank'' hq (by decide)
    wram_simp
  obtain ⟨x₃pt2, x₃ps2, x₃pz2, x₃pzi2, x₃fr', k₅⟩ := k₅
  -- 3. the greedy pivots
  have hm₂' : ∀ c < F₁, x₃.mem c = y₁.mem c := fun c hc => by rw [em₃, hm₂ c hc]
  have hmx₃ : ∀ c < f, x₃.mem c = x.mem c := fun c hc => by
    rw [hm₂' c (by omega), hm₁ c hc]
  wram_call (GreedyW.exec hw (x₃.comap (natBank (k := 208) (n := 267) (by norm_num)))
    (G := G) (X := X) (rho2 := ρ) (f := F₂) (β := β) (L := SideW.cL n β) x₃beta x₃half x₃fr
    (by show VecListAt w x₃.mem (x₃.regs gPv) X.get F₂; rw [x₃v]
        exact Proj.vecListAt_mono (hX.mono_mem hmx₃) (by omega))
    (by show RatTableAt w x₃.mem (x₃.regs gPt) _ F₂; rw [x₃t]
        exact (hT₁.mono_mem hm₂').mono hF0₂')
    (by show RatAt w x₃.mem (x₃.regs gPs) _ F₂; rw [x₃s]; exact (hS₁.mono_mem hm₂').mono hF0₂')
    (by show VecListAt w x₃.mem (x₃.regs gPz) _ F₂; rw [x₃z]
        exact Proj.vecListAt_mono (hZ₁.mono_mem hm₂') hF0₂')
    (by show IdxArrAt x₃.mem (x₃.regs gPzi) X _ F₂; rw [x₃zi]; exact (hI₁.mono_mem hm₂').mono hF0₂')
    hXb hsd hTd (hfit.of_le (by rw [hT]; omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hzs₃, hzsi₃, -, hr₃, hF0₃, hF1₃, hmem₃, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs gFrontier = F := ⟨_, rfl⟩
  obtain ⟨PZS, hPZS⟩ : ∃ p, y₃.regs gZs = p := ⟨_, rfl⟩
  obtain ⟨PZSI, hPZSI⟩ : ∃ p, y₃.regs gZsi = p := ⟨_, rfl⟩
  replace hzs₃ : VecListAt w y₃.mem PZS (greedyPivotsF G X ρ).get F₃ := by
    rw [← hPZS, ← hF₃]; exact hzs₃
  replace hzsi₃ : IdxArrAt y₃.mem PZSI X (greedyPivotsF G X ρ) F₃ := by
    rw [← hPZSI, ← hF₃]; exact hzsi₃
  have hr₃' : y₃.regs gR = rankF (starsOfF G X ρ (thresholdF G X ρ) (greedyPivotsF G X ρ)) := hr₃
  have hF0₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hF0₃
  have hF1₃' : F₃ ≤ F₂ + GreedyW.alloc n X.length β (SideW.cL n β) := by rw [← hF₃]; exact hF1₃
  have k₆ : ∀ q : Fin 267, 240 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (by omega))
  have hm₃ : ∀ c < F₂, y₃.mem c = y₂.mem c := fun c hc => by rw [hmem₃ c hc, em₃]
  wram_exec [hPZS, hPZSI, hr₃', hF₃]
  refine WP.name fun x₄ hx₄ => ?_
  obtain ⟨em₄, x₄fr, x₄one, x₄regs⟩ : x₄.mem = y₃.mem ∧ x₄.regs frontier = F₃ ∧
      x₄.regs one = 1 ∧
      (x₄.regs dd = D ∧ x₄.regs px1 = x.mem (PA + 1) ∧ x₄.regs px2 = x.mem (PA + 1 + 1) ∧
        x₄.regs pr1 = x.mem (PA + 1 + 1 + 1) ∧ x₄.regs pr2 = x.mem (PA + 1 + 1 + 1 + 1) ∧
        x₄.regs pzs = PZS ∧ x₄.regs pt1 = PT1 ∧ x₄.regs pt2 = PT2 ∧ x₄.regs ps1 = PS1 ∧
        x₄.regs ps2 = PS2 ∧ x₄.regs pz2 = PZ2 ∧ x₄.regs pzsi = PZSI ∧ x₄.regs pzi2 = PI2 ∧
        x₄.regs rr = rankF (starsOfF G X ρ (thresholdF G X ρ) (greedyPivotsF G X ρ)) ∧
        x₄.regs pa = PA ∧ x₄.regs env = E ∧ x₄.regs beta = radix w ∧ x₄.regs half = w / 2) := by
    have e₁ : ∀ q : Fin 267, 240 ≤ q.val → q ≠ pt2 → q ≠ ps2 → q ≠ pz2 → q ≠ pzi2 →
        q ≠ frontier → q ≠ pt1 → q ≠ ps1 → q ≠ pz1 → q ≠ pzi1 → y₃.regs q = x₁.regs q :=
      fun q hq a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ => by
        rw [k₆ q hq, k₅ q hq a₁ a₂ a₃ a₄ a₅, r₂ q hq a₆ a₇ a₈ a₉ a₅]
    subst hx₄
    refine ⟨rfl, by wram_simp, ?_, ?_, ?_, ?_, ?_, ?_, by wram_simp, ?_, ?_, ?_, ?_, ?_,
      by wram_simp, ?_, by wram_simp, ?_, ?_, ?_, ?_⟩
    · wram_simp; rw [e₁ one (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), x₁one]
    · wram_simp; rw [e₁ dd (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), x₁dd]
    · wram_simp; rw [e₁ px1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), x₁px1]
    · wram_simp; rw [e₁ px2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), x₁px2]
    · wram_simp; rw [e₁ pr1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), x₁pr1]
    · wram_simp; rw [e₁ pr2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), x₁pr2]
    · wram_simp; rw [k₆ pt1 (by decide), k₅ pt1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₄ pt1 (by decide), x₂pt1]
    · wram_simp; rw [k₆ pt2 (by decide), x₃pt2]
    · wram_simp; rw [k₆ ps1 (by decide), k₅ ps1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₄ ps1 (by decide), x₂ps1]
    · wram_simp; rw [k₆ ps2 (by decide), x₃ps2]
    · wram_simp; rw [k₆ pz2 (by decide), x₃pz2]
    · wram_simp; rw [k₆ pzi2 (by decide), x₃pzi2]
    · wram_simp; rw [e₁ pa (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), x₁pa]
    · wram_simp; rw [e₁ env (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), x₁env]
    · wram_simp; rw [e₁ beta (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), x₁beta']
    · wram_simp; rw [e₁ half (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), x₁half']
  obtain ⟨y₄dd, y₄px1, y₄px2, y₄pr1, y₄pr2, y₄pzs, y₄pt1, y₄pt2, y₄ps1, y₄ps2, y₄pz2, y₄pzsi,
    y₄pzi2, y₄rr, y₄pa, y₄env, y₄beta, y₄half⟩ := x₄regs
  -- 4. the record
  wram_call (record_exec x₄ (F := F₃) x₄fr x₄one (hfit.of_le (by rw [hT]; omega)))
    with y ⟨hpfr, hfrY, hcells, hmemY, hregsY⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hcells
  rw [y₄dd] at c0; rw [y₄px1] at c1; rw [y₄px2] at c2; rw [y₄pr1] at c3; rw [y₄pr2] at c4
  rw [y₄pzs] at c5; rw [y₄pt1] at c6; rw [y₄pt2] at c7; rw [y₄ps1] at c8; rw [y₄ps2] at c9
  rw [y₄pz2] at c10; rw [y₄pzsi] at c11; rw [y₄pzi2] at c12; rw [y₄rr] at c13
  have hmY₃ : ∀ c < F₃, y.mem c = y₃.mem c := fun c hc => by rw [hmemY c hc, em₄]
  have hmY₂ : ∀ c < F₂, y.mem c = y₂.mem c := fun c hc => by rw [hmY₃ c (by omega), hm₃ c hc]
  have hmY₁ : ∀ c < F₁, y.mem c = y₁.mem c := fun c hc => by rw [hmY₂ c (by omega), hm₂ c hc]
  have hmY₀ : ∀ c < f, y.mem c = x.mem c := fun c hc => by rw [hmY₁ c (by omega), hm₁ c hc]
  refine ⟨by rw [hT]; omega, ?_, by omega, by rw [hT]; omega, hmY₀, ?_, ?_, ?_, ?_⟩
  · rw [hpfr, hfrY]
    refine ⟨by omega, rfl, c0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c13⟩
    · rw [c1]; exact Proj.vecListAt_mono (hX.mono_mem hmY₀) (by omega)
    · rw [c2]; exact Proj.vecListAt_mono (hX'.mono_mem hmY₀) (by omega)
    · rw [c3]; exact (hρ.mono_mem hmY₀).mono (by omega)
    · rw [c4]; exact (hρ'.mono_mem hmY₀).mono (by omega)
    · rw [c5]; exact Proj.vecListAt_mono (hzs₃.mono_mem hmY₃) (by omega)
    · rw [c6]; exact (hT₁.mono_mem hmY₁).mono (by omega)
    · rw [c7]; exact (hT₂.mono_mem hmY₂).mono (by omega)
    · rw [c8]; exact (hS₁.mono_mem hmY₁).mono (by omega)
    · rw [c9]; exact (hS₂.mono_mem hmY₂).mono (by omega)
    · rw [c10]; exact Proj.vecListAt_mono (hZ₂.mono_mem hmY₂) (by omega)
    · rw [c11]; exact (hzsi₃.mono_mem hmY₃).mono (by omega)
    · rw [c12]; exact (hI₂.mono_mem hmY₂).mono (by omega)
  · rw [hregsY pa (by decide) (by decide) (by decide), y₄pa, hPA]
  · rw [hregsY env (by decide) (by decide) (by decide), y₄env, hE]
  · rw [hregsY beta (by decide) (by decide) (by decide), y₄beta, hbeta]
  · rw [hregsY half (by decide) (by decide) (by decide), y₄half, hhalf]

end FrameW

/-! ### The level comparisons as a parameter, and the preparation from `FrameW` -/

/-- **Word-RAM code for the level comparisons of Step 5** (the rest of `step5CoStart` after the
frame: the triples `step5CoTriples G G' fr` of `step5LevelTriplesF`, i.e. the level tests, the
tests of `R_D` and the centered levels, with their shell requests `step5CoShellReq`), as a contract:
from a frame `fr` (`FrameAt`, at `pfr`) and the environment, it writes the chain of the level
comparisons (`TripChainAt`, address in `ptr`), within `time w fr` instructions; `env`, `beta` and
`half` are preserved. -/
structure TriplesCode (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the frame. -/
  pfr : Fin r
  /-- A pointer to the environment (preserved). -/
  env : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: the address of the chain of level comparisons. -/
  ptr : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pfr, env, beta, half, frontier, ptr].Nodup
  /-- The instruction bound. -/
  time : ℕ → Step5CoFrame n n' → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {f : ℕ} {fr : Step5CoFrame n n'}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    LatticeCoW.EnvAt G G' w x.mem (x.regs env) f → FrameAt G G' w x.mem (x.regs pfr) fr f →
    Fits w (f + time w fr) →
    CitedRun w code x frontier [env, beta, half] f (time w fr) fun y =>
      TripChainAt G G' fr w y.mem (y.regs ptr) (step5CoTriples G G' fr) (y.regs frontier)

namespace TriplesCode

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- `TriplesCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename (TC : TriplesCode G G') {r' : ℕ} {g : Fin TC.r → Fin r'} (hg : g.Injective)
    {w : ℕ} (x : Data r') {f : ℕ} {fr : Step5CoFrame n n'} (hw : 2 ≤ w)
    (hbeta : x.regs (g TC.beta) = radix w) (hhalf : x.regs (g TC.half) = w / 2)
    (hf : x.regs (g TC.frontier) = f) (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs (g TC.env)) f)
    (hfr : FrameAt G G' w x.mem (x.regs (g TC.pfr)) fr f) (hfit : Fits w (f + TC.time w fr)) :
    CitedRunIn g w TC.code x TC.frontier [TC.env, TC.beta, TC.half] f (TC.time w fr) fun y =>
      TripChainAt G G' fr w y.mem (y.regs TC.ptr) (step5CoTriples G G' fr) (y.regs TC.frontier) :=
  (TC.exec (x.comap g) hw hbeta hhalf hf henv hfr hfit).rename hg

end TriplesCode

namespace PrepW

/-- Input: the arguments. -/
abbrev pa {z : ℕ} : Fin (z + 8) := ⟨z, by omega⟩
/-- The environment (preserved). -/
abbrev env {z : ℕ} : Fin (z + 8) := ⟨z + 1, by omega⟩
/-- The radix (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 8) := ⟨z + 2, by omega⟩
/-- `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 8) := ⟨z + 3, by omega⟩
/-- The frontier. -/
abbrev frontier {z : ℕ} : Fin (z + 8) := ⟨z + 4, by omega⟩
/-- Output: the frame. -/
abbrev pfr {z : ℕ} : Fin (z + 8) := ⟨z + 5, by omega⟩
/-- Output: the chain of level comparisons. -/
abbrev ptr {z : ℕ} : Fin (z + 8) := ⟨z + 6, by omega⟩

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- The bank of the called programs (`FrameW` and the level comparisons). -/
def zone (TC : TriplesCode G G') : ℕ := 267 + TC.r

/-- The bank of `FrameW`. -/
def bF (TC : TriplesCode G G') : Fin 267 → Fin (zone TC + 8) := Fin.castLE (by unfold zone; omega)

/-- The bank of the level comparisons. -/
def bT (TC : TriplesCode G G') : Fin TC.r → Fin (zone TC + 8) := Fin.castLE (by unfold zone; omega)

/-- A bank register is not a register of the preparation. -/
theorem castLE_ne {k N : ℕ} {h : k ≤ N + 8} (hk : k ≤ N) (i : Fin k) {q : Fin (N + 8)}
    (hq : N ≤ (q : ℕ)) : Fin.castLE h i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [Fin.val_castLE] at h₁
  have := i.2
  omega

/-- **The preparation of Step 5**: the frame (`FrameW`), then the level comparisons (`TC`). -/
def program (TC : TriplesCode G G') : Code .standard (zone TC + 8) :=
  .seq (.op (.copy (bF TC FrameW.pa) pa)) <|
  .seq (.op (.copy (bF TC FrameW.env) env)) <|
  .seq (.op (.copy (bF TC FrameW.beta) beta)) <|
  .seq (.op (.copy (bF TC FrameW.half) half)) <|
  .seq (.op (.copy (bF TC FrameW.frontier) frontier)) <|
  .seq (FrameW.program.rename (bF TC)) <|
  .seq (.op (.copy pfr (bF TC FrameW.pfr))) <|
  .seq (.op (.copy frontier (bF TC FrameW.frontier))) <|
  .seq (.op (.copy (bT TC TC.pfr) pfr)) <|
  .seq (.op (.copy (bT TC TC.env) env)) <|
  .seq (.op (.copy (bT TC TC.beta) beta)) <|
  .seq (.op (.copy (bT TC TC.half) half)) <|
  .seq (.op (.copy (bT TC TC.frontier) frontier)) <|
  .seq (TC.code.rename (bT TC)) <|
  .seq (.op (.copy ptr (bT TC TC.ptr))) <|
  .op (.copy frontier (bT TC TC.frontier))

/-- **The bound of the preparation**: the frame (`FrameW.time`, instructions and cells) and the
level comparisons. -/
def time (TC : TriplesCode G G') (w : ℕ) (a : Machine.Step5Args n n') : ℕ :=
  FrameW.time G G' a + TC.time w (step5CoFrameOf G a) + 20

set_option maxHeartbeats 1600000 in
/-- **The preparation on the word RAM**, in the form of `PrepCode.exec`. -/
theorem exec (TC : TriplesCode G G') {w : ℕ} (x : Data (zone TC + 8)) {f : ℕ}
    {a : Machine.Step5Args n n'} (hw : 2 ≤ w) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (henv : LatticeCoW.EnvAt G G' w x.mem (x.regs env) f)
    (harg : ShellCoW.Step5ArgAt w x.mem (x.regs pa) a f) (hfit : Fits w (f + time TC w a)) :
    CitedRun w (program TC) x frontier [env, beta, half] f (time TC w a) fun y =>
      FrameAt G G' w y.mem (y.regs pfr) (step5CoFrameOf G a) (y.regs frontier) ∧
        TripChainAt G G' (step5CoFrameOf G a) w y.mem (y.regs ptr)
          (step5CoTriples G G' (step5CoFrameOf G a)) (y.regs frontier) := by
  have oF : ∀ (i : Fin 267) {q : Fin (zone TC + 8)}, zone TC ≤ (q : ℕ) → bF TC i ≠ q :=
    fun i q hq => castLE_ne (by unfold zone; omega) i hq
  have oT : ∀ (i : Fin TC.r) {q : Fin (zone TC + 8)}, zone TC ≤ (q : ℕ) → bT TC i ≠ q :=
    fun i q hq => castLE_ne (by unfold zone; omega) i hq
  have o₁ : ∀ i, bF TC i ≠ pa := fun i => oF i (by simp)
  have o₂ : ∀ i, bF TC i ≠ env := fun i => oF i (by simp)
  have o₃ : ∀ i, bF TC i ≠ beta := fun i => oF i (by simp)
  have o₄ : ∀ i, bF TC i ≠ half := fun i => oF i (by simp)
  have o₅ : ∀ i, bF TC i ≠ frontier := fun i => oF i (by simp)
  have o₆ : ∀ i, bF TC i ≠ pfr := fun i => oF i (by simp)
  have o₇ : ∀ i, bF TC i ≠ ptr := fun i => oF i (by simp)
  have p₁ : ∀ i, bT TC i ≠ pa := fun i => oT i (by simp)
  have p₂ : ∀ i, bT TC i ≠ env := fun i => oT i (by simp)
  have p₃ : ∀ i, bT TC i ≠ beta := fun i => oT i (by simp)
  have p₄ : ∀ i, bT TC i ≠ half := fun i => oT i (by simp)
  have p₅ : ∀ i, bT TC i ≠ frontier := fun i => oT i (by simp)
  have p₆ : ∀ i, bT TC i ≠ pfr := fun i => oT i (by simp)
  have p₇ : ∀ i, bT TC i ≠ ptr := fun i => oT i (by simp)
  have hinjF : (bF TC).Injective := Fin.castLE_injective _
  have hinjT : (bT TC).Injective := Fin.castLE_injective _
  have hTC := TC.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hTC
  obtain ⟨⟨r₁, r₂, r₃, r₄, r₅⟩, ⟨r₆, r₇, r₈, r₉⟩, ⟨r₁₀, r₁₁, r₁₂⟩, ⟨r₁₃, r₁₄⟩, r₁₅⟩ := hTC
  have hT : time TC w a = FrameW.time G G' a + TC.time w (step5CoFrameOf G a) + 20 := rfl
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ p, x.regs env = p := ⟨_, rfl⟩
  rw [hPA] at harg
  rw [hE] at henv
  show ∃ y, _
  unfold program
  wram_exec [hPA, hE, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have g₁ : ∀ q : Fin (zone TC + 8), zone TC ≤ (q : ℕ) → x₁.regs q = x.regs q := by
    intro q hq
    have m₁ := oF FrameW.pa hq
    have m₂ := oF FrameW.env hq
    have m₃ := oF FrameW.beta hq
    have m₄ := oF FrameW.half hq
    have m₅ := oF FrameW.frontier hq
    subst hx₁; wram_simp
  wram_call (FrameW.exec hw (x₁.comap (bF TC)) (G := G) (G' := G') (f := f) (a := a)
    (by show x₁.regs (bF TC FrameW.beta) = _; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs (bF TC FrameW.half) = _; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs (bF TC FrameW.frontier) = _; subst hx₁; wram_simp [hf])
    (by show LatticeCoW.EnvAt G G' w x₁.mem (x₁.regs (bF TC FrameW.env)) f
        rw [em₁]; subst hx₁; wram_simp; exact henv)
    (by show ShellCoW.Step5ArgAt w x₁.mem (x₁.regs (bF TC FrameW.pa)) a f
        rw [em₁]; subst hx₁; wram_simp; exact harg)
    (hfit.of_le (by rw [hT]; omega)))
    renamed hinjF with y₁ ⟨⟨hfr₁, hF0₁, hF1₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bF TC FrameW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨PF₁, hPF₁⟩ : ∃ p, y₁.regs (bF TC FrameW.pfr) = p := ⟨_, rfl⟩
  replace hfr₁ : FrameAt G G' w y₁.mem PF₁ (step5CoFrameOf G a) F₁ := by
    rw [← hPF₁, ← hF₁]; exact hfr₁
  have hF0₁' : f ≤ F₁ := by rw [← hF₁]; exact hF0₁
  have hF1₁' : F₁ ≤ f + FrameW.time G G' a := by rw [← hF₁]; exact hF1₁
  have hfr₂ : ∀ q : Fin (zone TC + 8), zone TC ≤ (q : ℕ) → y₁.regs q = x.regs q :=
    fun q hq => (hout₁ q fun j => oF j hq).trans (g₁ q hq)
  have y₁env : y₁.regs env = E := by rw [hfr₂ env (by simp), hE]
  have y₁beta : y₁.regs beta = radix w := by rw [hfr₂ beta (by simp), hbeta]
  have y₁half : y₁.regs half = w / 2 := by rw [hfr₂ half (by simp), hhalf]
  have hm₁ : ∀ c < f, y₁.mem c = x.mem c := fun c hc => by rw [hmem₁ c hc, em₁]
  wram_exec [hPF₁, hF₁, y₁env, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have g₂ : ∀ q : Fin (zone TC + 8), zone TC ≤ (q : ℕ) → q ≠ pfr → q ≠ frontier →
      x₂.regs q = y₁.regs q := by
    intro q hq a₁ a₂
    have m₁ := oT TC.pfr hq
    have m₂ := oT TC.env hq
    have m₃ := oT TC.beta hq
    have m₄ := oT TC.half hq
    have m₅ := oT TC.frontier hq
    subst hx₂; wram_simp
  have x₂pfr : x₂.regs pfr = PF₁ := by subst hx₂; wram_simp
  wram_call (TC.exec_rename hinjT x₂ (fr := step5CoFrameOf G a) (f := F₁) hw
    (by subst hx₂; wram_simp) (by subst hx₂; wram_simp) (by subst hx₂; wram_simp)
    (by rw [em₂]; subst hx₂; wram_simp
        exact (henv.mono_mem hm₁).mono hF0₁')
    (by rw [em₂]; subst hx₂; wram_simp; exact hfr₁)
    (hfit.of_le (by rw [hT]; omega)))
    with y₂ ⟨hY₂, hF0₂, hF1₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (bT TC TC.frontier) = F := ⟨_, rfl⟩
  obtain ⟨PT₂, hPT₂⟩ : ∃ p, y₂.regs (bT TC TC.ptr) = p := ⟨_, rfl⟩
  rw [hPT₂, hF₂] at hY₂
  rw [hF₂] at hF0₂ hF1₂
  have hfr₃ : ∀ q : Fin (zone TC + 8), zone TC ≤ (q : ℕ) → q ≠ pfr → q ≠ frontier →
      y₂.regs q = y₁.regs q :=
    fun q hq a₁ a₂ => (hout₂ q fun j => oT j hq).trans (g₂ q hq a₁ a₂)
  have y₂pfr : y₂.regs pfr = PF₁ := by rw [hout₂ pfr fun j => oT j (by simp), x₂pfr]
  wram_exec [hPT₂, hF₂]
  refine ⟨⟨?_, ?_⟩, by wram_simp; omega, by wram_simp; rw [hT]; omega,
    fun c hc => by wram_simp; rw [hmem₂ c (by omega), em₂, hm₁ c hc], ?_⟩
  · wram_simp; rw [y₂pfr]
    exact (hfr₁.mono_mem fun c hc => by rw [hmem₂ c hc, em₂]).mono hF0₂
  · wram_simp; exact hY₂
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · wram_simp; rw [hfr₃ env (by simp) (by simp) (by simp), y₁env, hE]
    · wram_simp; rw [hfr₃ beta (by simp) (by simp) (by simp), y₁beta, hbeta]
    · wram_simp; rw [hfr₃ half (by simp) (by simp) (by simp), y₁half, hhalf]

/-- **The preparation code of Step 5** (`PrepCode`) from a code `TC` for the level comparisons:
the frame (`FrameW`: both shells' data and the greedy pivots of Eq. (15)), then `TC`. -/
def prepCodeOf (TC : TriplesCode G G') : PrepCode G G' where
  r := zone TC + 8
  code := program TC
  pa := pa
  env := env
  beta := beta
  half := half
  frontier := frontier
  pfr := pfr
  ptr := ptr
  roles_nodup := by simp
  time := time TC
  exec := exec TC

end PrepW

/-! ### The transition code of Step 5 with the frame at Level W -/

section Final

variable {R : CoRep n n'} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}
  {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- **The transition code of Step 5** (`step5Co PF MO HO G G'`), for shared representations `R`
meeting `Compat`, from a code `TC` for the level comparisons and a code `T` for the tuple phase:
the start computes the frame on the word RAM (`FrameW`), the level phase is `levelResume`. -/
def transitionCode (hR : Compat R G G') (TC : TriplesCode G G')
    (T : TupleCode R PF MO HO G G') : TransitionCode R (step5Co PF MO HO G G') :=
  transitionCodeOf hR (PrepW.prepCodeOf TC) T

/-- **The start bound of `transitionCode`**: the frame, the level comparisons, and the first
request or the entry into the tuple phase. -/
theorem transitionCode_startTime (hR : Compat R G G') (TC : TriplesCode G G')
    (T : TupleCode R PF MO HO G G') (w : ℕ) (a : Machine.Step5Args n n') :
    (transitionCode hR TC T).startTime w a =
      FrameW.time G G' a + TC.time w (step5CoFrameOf G a) + 20 +
        startTail T w (step5CoFrameOf G a) (step5CoTriples G G' (step5CoFrameOf G a)) + 30 :=
  rfl

/-- The resume bound of `transitionCode`. -/
theorem transitionCode_resumeTime (hR : Compat R G G') (TC : TriplesCode G G')
    (T : TupleCode R PF MO HO G G') (w : ℕ) (s : Step5CoState n n') (a : Ans n n') :
    (transitionCode hR TC T).resumeTime w s a = resumeTime T w s a :=
  rfl

/-- Step 5 for the shared representations `LatticeCoW.coRep G G'`. -/
def coRepTransitionCode (TC : TriplesCode G G')
    (T : TupleCode (LatticeCoW.coRep G G') PF MO HO G G') :
    TransitionCode (LatticeCoW.coRep G G') (step5Co PF MO HO G G') :=
  transitionCode (compat_coRep G G') TC T

end Final

/-! ### Level-F facts for the level comparisons (toward a `TriplesCode`) -/

section TriplesF

variable {G : Matrix (Fin n) (Fin n) ℚ} {G' : Matrix (Fin n') (Fin n') ℚ}

/-- A level value is attained: the level `F_{z,a}` of a level value `a` of `z` is nonempty (so the
centered level has a first point, read by `headRho2F`). -/
theorem levelF_ne_nil_of_mem_levelValuesF {X : List (Vec n)} {rho2 s a : ℚ} {z : Vec n}
    (ha : a ∈ levelValuesF G X rho2 s z) : levelF G X rho2 a z ≠ [] := by
  unfold levelValuesF at ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 ha)
  unfold neighborsF at hx
  obtain ⟨hxX, hxp⟩ := List.mem_filter.1 hx
  have hxz : x ≠ z := (of_decide_eq_true hxp).1
  intro h
  have hmem : x ∈ levelF G X rho2 (corrF G rho2 z x) z :=
    List.mem_filter.2 ⟨hxX, decide_eq_true ⟨hxz, rfl⟩⟩
  rw [h] at hmem
  exact List.not_mem_nil hmem

/-- **Under the level test, the center-norm test of `step5LevelTriplesF` is the test of `R_D`**
(`BaseCosetsW.rDTest`, evaluated by `BaseCosetsW.RDPreW`): the level test gives equal sizes at every
level value of `z`. -/
theorem rDTest_iff_of_levelTestF {X : List (Vec n)} {X' : List (Vec n')} {rho2 rho2' s s' a : ℚ}
    {z : Vec n} {z' : Vec n'} (ht : levelTestF G G' X X' rho2 rho2' s s' z z' = true)
    (ha : a ∈ levelValuesF G X rho2 s z) :
    BaseCosetsW.rDTest G G' (levelF G X rho2 a z) (levelF G' X' rho2' a z') = true ↔
      form G (centerF G (levelF G X rho2 a z)) (centerF G (levelF G X rho2 a z)) =
        form G' (centerF G' (levelF G' X' rho2' a z')) (centerF G' (levelF G' X' rho2' a z')) := by
  have hlen : (levelF G X rho2 a z).length = (levelF G' X' rho2' a z').length := by
    unfold levelTestF at ht
    exact of_decide_eq_true (List.all_eq_true.1 ht a (List.mem_append_left _ ha))
  simp [BaseCosetsW.rDTest, hlen]

end TriplesF

end Step5CoW

end SingleExponentialLIP.WordRAM
