import ShortestVectorLIP.WordRAM.SW19.CoApi
import ShortestVectorLIP.WordRAM.SW19.KeysW1
import ShortestVectorLIP.WordRAM.Machine.GDriver

/-!
# [SW19] on the word RAM: the coroutine interface, Level W (M9, W-API)

The one coroutine `sumCo cs` of `WordRAM/SW19/CoApi.lean` runs on the generic word-RAM driver
`GMachineDriver` of `WordRAM/Machine/GDriver.lean`, which needs a `GTransitionCode` for it: memory
representations of requests, answers and states, and two programs (`startCode`, `resumeCode`) with
exact contracts. This file fixes the representations and the contract of the transitions of one
procedure (`ProcTrans`), so that the procedures can be implemented separately (W3: CL_Point,
CL_Diag, CL_Int; W4: CL_Hyper; W5: CL_Set; W6: CL_Object, the dispatcher and the driver instance).
It proves no numbered statement of [SW19] or of the paper.

## Requests, answers, environment (`coRep : GCoRep Req Ans`)

* `CoReqAt w m p r f`: the record `[r.rank, reqN r, x, →Δρ]` of four cells: the procedure, the
  ground-set parameter (`n` for CL_Diag, whose ground set is `Fin (n + n)`), the instance field
  `CoReqField` (the vertex itself; pointers to the focus `A` (`VSetAt`), to `Θτ` (`LCosetAt`), to a
  CL_Hyper or CL_Set instance (`HyperInstAt`, `SetInstAt`) or to an object (`HFObjAt`)), and a
  pointer to the allowed labelings (`LCosetAt`). The record of `withD r c` is the record of `r`
  with its last cell replaced (`CoReqAt.withD`).
* `CoAnsAt w m p a f`: the coset node of `a.2` (`LCosetAt`): an answer is an atom of an object;
  its degree `a.1` is the first cell of the representative (`CoAnsAt.deg`), so `Ans.get` is a
  comparison (`AnsGetW`, `WordRAM/SW19/CoApiGet.lean`). The default answer `sw19Ans₀` is the coset
  node of `(1, [])` over `Fin 0`.
* `coEnvRep`: the environment is trivial (every transition reads only its inputs).

## The transitions of one procedure (`ProcTrans i c`)

Register file `Fin (7 + rk)` with the fixed roles `coPa 0` (request or state), `coPb 1` (answer),
`coEnv 2`, `coBeta 3` (`radix w`), `coHalf 4` (`w / 2`), `coFr 5` (frontier), `coRes 6` (outcome
record). The contracts are those of `GTransitionCode` (`CitedRun` with the registers `env`, `beta`,
`half` kept, memory below the initial frontier unchanged, the final frontier within the time),
restricted to the requests of rank `i`; the outcome is a record `GYieldAt coRep StateAt`.

**Frame conventions.** A state record (frame) is written at the frontier by the transition that
suspends and never changes; its first cell holds the procedure `i` (`state_tag`), its second cell
the kind of the state (procedure-specific); it may point to any data below the frontier (requests,
answers, earlier frames). Data accumulated over several resumptions are chains of cells written at
the frontier, never arrays copied on every append; long lists computed once (branch lists) are
stored once and indexed. Nothing is ever written below the current frontier.

**The one state representation** (`sumStateRep`): a state `⟨i, s⟩` of `sumCo cs` is stored as the
state `s` of procedure `i`; the dispatcher of stage W6 reads the first cell of a request or a state
to choose the procedure (`CoReqAt.tag`, `state_tag`), and the outcomes of the procedures are
outcomes of the one coroutine (`gYieldAt_coMapSt`).

**Costs.** `startTime w r`, `resumeTime w s a` are functions of the request, state and answer;
stage W6 adds a constant per transition for the dispatch, and stage W7 bounds the executed
transitions uniformly (`GMachineDriver.time_init_nodes_le_of_exec`) from the closed forms of the
procedures and the size bounds of stage F8.

## The branch loop (`BranchFrameAt`, `ObjBuilder`)

The state `BranchSt` of the loop of the transitive cases (CL_Diag, CL_Hyper) is the eight-cell
record `[tg, kd, →r, →bs, i, →μ, →chain, |chain|]`: the procedure and kind, the request, the branch
list (`LCosetListAt`), the index, the least key `μ` so far (`WordListAt`, a serialization), and the
answers whose key is `μ`, most recent first (`MatchChainAt`, `[→Λ, →next]` cells), with their number.
`ObjBuilder i`: the code that writes the relabeled object `(emb x, Δρ)^π` of a request of rank `i`
(whose serialization `SerW` gives the key `brKey`).
-/

namespace ShortestVectorLIP.WordRAM.SW19W

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm Algorithm.SW19

/-! ### Requests in memory -/

section Requests

/-- The ground-set parameter written in a request: `n` for CL_Diag (ground set `Fin (n + n)`), `N`
otherwise. -/
def reqN : Req → ℕ
  | .point N _ _ => N
  | .diag n _ _ => n
  | .int N _ _ => N
  | .hyper N _ _ => N
  | .set N _ _ => N
  | .obj N _ _ => N

/-- **The instance field** of a request (the third cell `q` of its record): the vertex `v` itself;
pointers to the focus `A` (`VSetAt`), to `Θτ` (`LCosetAt`), to an instance of CL_Hyper
(`HyperInstAt`) or of CL_Set (`SetInstAt`), or to an object (`HFObjAt`). -/
def CoReqField (w : ℕ) (m : ℕ → ℕ) (q : ℕ) : Req → ℕ → Prop
  | .point _ v _, _ => q = (v : ℕ)
  | .diag _ A _, f => VSetAt w m q A f
  | .int _ T _, f => LCosetAt w m q T f
  | .hyper _ x _, f => HyperInstAt w m q x f
  | .set _ x _, f => SetInstAt w m q x f
  | .obj _ X _, f => HFObjAt w m q X f

/-- **A request** at `p`: the record `[r.rank, reqN r, x, →Δρ]` (`CoReqField` for `x`, `LCosetAt`
for the allowed labelings), all below `f`. -/
def CoReqAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (r : Req) (f : ℕ) : Prop :=
  p + 3 < f ∧ m p = r.rank ∧ m (p + 1) = reqN r ∧ CoReqField w m (m (p + 2)) r f ∧
    LCosetAt w m (m (p + 3)) (reqD r) f

variable {w : ℕ} {m m' : ℕ → ℕ}

private theorem coHFObjAt_mono {N p f f' : ℕ} {X : HFObj N} (h : HFObjAt w m p X f)
    (hf : f ≤ f') : HFObjAt w m p X f' := by
  induction h with
  | vertex v hp htag hv => exact .vertex v (by omega) htag hv
  | coset ρ S hp htag hρ hS => exact .coset ρ S (by omega) htag (hρ.mono hf) (hS.mono hf)
  | tuple l hp htag hlen _ ih => exact .tuple l (by omega) htag hlen fun i hi => ih i hi hf
  | set l hp htag hlen _ ih => exact .set l (by omega) htag hlen fun i hi => ih i hi hf

/-- **Frame.** An instance field below `f` stays valid when memory below `f` is unchanged. -/
theorem CoReqField.mono_mem {q f : ℕ} {r : Req} (h : CoReqField w m q r f)
    (hm : ∀ a < f, m' a = m a) : CoReqField w m' q r f := by
  cases r with
  | point N v D => exact h
  | diag n A D => exact VSetAt.mono_mem (w := w) h hm
  | int N T D => exact LCosetAt.mono_mem h hm
  | hyper N x D => exact HyperInstAt.mono_mem h hm
  | set N x D => exact SetInstAt.mono_mem h hm
  | obj N X D => exact HFObjAt.mono_mem h hm

/-- Raising the bound keeps an instance field valid. -/
theorem CoReqField.mono {q f f' : ℕ} {r : Req} (h : CoReqField w m q r f) (hf : f ≤ f') :
    CoReqField w m q r f' := by
  cases r with
  | point N v D => exact h
  | diag n A D => exact VSetAt.mono (w := w) h hf
  | int N T D => exact LCosetAt.mono h hf
  | hyper N x D => exact HyperInstAt.mono h hf
  | set N x D => exact SetInstAt.mono h hf
  | obj N X D => exact coHFObjAt_mono h hf

variable {p f : ℕ} {r : Req}

/-- The record lies below `f`. -/
theorem CoReqAt.lt (h : CoReqAt w m p r f) : p + 3 < f :=
  h.1

/-- **The first cell is the procedure.** -/
theorem CoReqAt.tag (h : CoReqAt w m p r f) : m p = r.rank :=
  h.2.1

/-- The second cell is the ground-set parameter. -/
theorem CoReqAt.size (h : CoReqAt w m p r f) : m (p + 1) = reqN r :=
  h.2.2.1

/-- The third cell is the instance field. -/
theorem CoReqAt.field (h : CoReqAt w m p r f) : CoReqField w m (m (p + 2)) r f :=
  h.2.2.2.1

/-- The fourth cell points to the allowed labelings. -/
theorem CoReqAt.coset (h : CoReqAt w m p r f) : LCosetAt w m (m (p + 3)) (reqD r) f :=
  h.2.2.2.2

/-- **Frame.** A request below `f` stays valid when memory below `f` is unchanged. -/
theorem CoReqAt.mono_mem (h : CoReqAt w m p r f) (hm : ∀ a < f, m' a = m a) :
    CoReqAt w m' p r f := by
  obtain ⟨hp, h0, h1, h2, h3⟩ := h
  refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1], ?_, ?_⟩
  · rw [hm (p + 2) (by omega)]
    exact h2.mono_mem hm
  · rw [hm (p + 3) hp]
    exact h3.mono_mem hm

/-- Raising the bound keeps a request valid. -/
theorem CoReqAt.mono (h : CoReqAt w m p r f) {f' : ℕ} (hf : f ≤ f') : CoReqAt w m p r f' :=
  ⟨by have := h.1; omega, h.2.1, h.2.2.1, h.2.2.2.1.mono hf, h.2.2.2.2.mono hf⟩

/-- **The record of `withD r c`** is the record of `r` with its last cell pointing to `c`. -/
theorem CoReqAt.withD {q : ℕ} (h : CoReqAt w m q r f) {c : LCoset r.deg} (hp : p + 3 < f)
    (h0 : m p = m q) (h1 : m (p + 1) = m (q + 1)) (h2 : m (p + 2) = m (q + 2))
    (hc : LCosetAt w m (m (p + 3)) c f) : CoReqAt w m p (withD r c) f := by
  obtain ⟨-, hq0, hq1, hq2, -⟩ := h
  refine ⟨hp, by rw [h0, hq0, rank_withD], ?_, ?_, ?_⟩
  · rw [h1, hq1]
    cases r <;> rfl
  · rw [h2]
    cases r <;> exact hq2
  · cases r <;> exact hc

/-- Requests as a memory representation. -/
def coReqRep : MemRep Req :=
  ⟨CoReqAt, fun h hm => h.mono_mem hm, fun h hf => h.mono hf⟩

end Requests

/-! ### Answers and the environment -/

section Answers

/-- **An answer** `a = ⟨M, C⟩` at `p`: the coset node of `C` (`LCosetAt`), whose representative
records the degree `M`. -/
def CoAnsAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (a : Ans) (f : ℕ) : Prop :=
  LCosetAt w m p a.2 f

variable {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} {a : Ans}

/-- The degree of a stored answer is the first cell of its representative. -/
theorem CoAnsAt.deg (h : CoAnsAt w m p a f) : m (m (p + 1)) = a.1 :=
  h.2.2.1.2.1

/-- Answers as a memory representation. -/
def coAnsRep : MemRep Ans :=
  ⟨CoAnsAt, fun h hm => LCosetAt.mono_mem h hm, fun h hf => LCosetAt.mono h hf⟩

/-- The trivial environment. -/
def coEnvRep : MemRep Unit :=
  ⟨fun _ _ _ _ _ => True, fun h _ => h, fun h _ => h⟩

/-- **The representations of the recursion of [SW19]**: requests, answers, no environment. -/
def coRep : GCoRep Req Ans :=
  ⟨coReqRep, coAnsRep, coEnvRep⟩

end Answers

/-! ### The transitions of one procedure -/

section Trans

/-- Role: the request (start) or the state (resume). -/
abbrev coPa {M : ℕ} : Fin (7 + M) := ⟨0, by omega⟩
/-- Role: the answer (resume). -/
abbrev coPb {M : ℕ} : Fin (7 + M) := ⟨1, by omega⟩
/-- Role: the environment (kept). -/
abbrev coEnv {M : ℕ} : Fin (7 + M) := ⟨2, by omega⟩
/-- Role: `radix w` (kept). -/
abbrev coBeta {M : ℕ} : Fin (7 + M) := ⟨3, by omega⟩
/-- Role: `w / 2` (kept). -/
abbrev coHalf {M : ℕ} : Fin (7 + M) := ⟨4, by omega⟩
/-- Role: the frontier. -/
abbrev coFr {M : ℕ} : Fin (7 + M) := ⟨5, by omega⟩
/-- Role: the outcome record. -/
abbrev coRes {M : ℕ} : Fin (7 + M) := ⟨6, by omega⟩

/-- **The word-RAM transitions of procedure `i`** with coroutine `c`: the representation of its
states (a record whose first cell is `i`), two programs on the register file `Fin (7 + rk)` with
the fixed roles `coPa`, …, `coRes`, their instruction bounds, and their contracts in the shape of
`GTransitionCode` (`CitedRun`, keeping `env`, `beta`, `half`), the start contract restricted to the
requests of rank `i`. -/
structure ProcTrans (i : ℕ) (c : GStepCo Req Req Ans) where
  /-- The representation of the states. -/
  StateAt : MemRep c.σ
  /-- The first cell of a state record holds the procedure. -/
  state_tag : ∀ {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {s : c.σ} {f : ℕ}, StateAt.At w m p s f →
    p < f ∧ m p = i
  /-- The registers beyond the seven roles. -/
  rk : ℕ
  /-- The code of `c.start`. -/
  startCode : Code .standard (7 + rk)
  /-- The code of `c.resume`. -/
  resumeCode : Code .standard (7 + rk)
  /-- The instruction bound of `startCode`. -/
  startTime : ℕ → Req → ℕ
  /-- The instruction bound of `resumeCode`. -/
  resumeTime : ℕ → c.σ → Ans → ℕ
  /-- The contract of `startCode`, on the requests of rank `i`. -/
  exec_start : ∀ {w : ℕ} (x : Data (7 + rk)) {f : ℕ} {q : Req}, q.rank = i → 2 ≤ w →
    x.regs coBeta = radix w → x.regs coHalf = w / 2 → x.regs coFr = f →
    CoReqAt w x.mem (x.regs coPa) q f → Fits w (f + startTime w q) →
    CitedRun w startCode x coFr [coEnv, coBeta, coHalf] f (startTime w q)
      fun y => GYieldAt coRep StateAt w y.mem (y.regs coRes) (c.start q) (y.regs coFr)
  /-- The contract of `resumeCode`. -/
  exec_resume : ∀ {w : ℕ} (x : Data (7 + rk)) {f : ℕ} {s : c.σ} {a : Ans}, 2 ≤ w →
    x.regs coBeta = radix w → x.regs coHalf = w / 2 → x.regs coFr = f →
    StateAt.At w x.mem (x.regs coPa) s f → CoAnsAt w x.mem (x.regs coPb) a f →
    Fits w (f + resumeTime w s a) →
    CitedRun w resumeCode x coFr [coEnv, coBeta, coHalf] f (resumeTime w s a)
      fun y => GYieldAt coRep StateAt w y.mem (y.regs coRes) (c.resume s a) (y.regs coFr)

/-- **The states of the one coroutine**: `⟨i, s⟩` is stored as the state `s` of procedure `i`. -/
def sumStateRep {cs : ℕ → GStepCo Req Req Ans} (S : ∀ i, MemRep (cs i).σ) :
    MemRep (sumCo cs).σ where
  At w m p s f := (S s.1).At w m p s.2 f
  mono_mem h hm := (S _).mono_mem h hm
  mono h hf := (S _).mono h hf

/-- **Relabeled outcomes**: an outcome record stays valid when its state is relabeled along a map
of state representations. -/
theorem gYieldAt_coMapSt {Q A σ σ' : Type} {R : GCoRep Q A} {S : MemRep σ} {S' : MemRep σ'}
    {g : σ → σ'} (hS : ∀ {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {s : σ} {f : ℕ}, S.At w m p s f →
      S'.At w m p (g s) f)
    {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} {y : GYield σ Q A} (h : GYieldAt R S w m p y f) :
    GYieldAt R S' w m p (coMapSt g y) f := by
  cases y with
  | call r s => exact ⟨h.1, h.2.1, h.2.2.1, hS h.2.2.2⟩
  | done a => exact h

/-- **The outcomes of a procedure are outcomes of the one coroutine.** -/
theorem gYieldAt_sumCo {cs : ℕ → GStepCo Req Req Ans} {S : ∀ i, MemRep (cs i).σ} (i : ℕ)
    {w : ℕ} {m : ℕ → ℕ} {p f : ℕ} {y : GYield (cs i).σ Req Ans}
    (h : GYieldAt coRep (S i) w m p y f) :
    GYieldAt coRep (sumStateRep S) w m p (coMapSt (Sigma.mk i) y) f :=
  gYieldAt_coMapSt (g := Sigma.mk i) (S' := sumStateRep S) (fun hs => hs) h

end Trans

/-! ### The branch loop -/

section BranchFrame

/-- **A chain of answers** at `q`, most recent first: two-cell nodes `[→Λ, →next]` (the coset node
`LCosetAt`), all below `f`. -/
def MatchChainAt (w : ℕ) (m : ℕ → ℕ) {M : ℕ} : ℕ → List (LCoset M) → ℕ → Prop
  | _, [], _ => True
  | q, Λ :: rest, f => q + 1 < f ∧ LCosetAt w m (m q) Λ f ∧ MatchChainAt w m (m (q + 1)) rest f

variable {w : ℕ} {m m' : ℕ → ℕ} {M : ℕ}

/-- **Frame.** A chain below `f` stays valid when memory below `f` is unchanged. -/
theorem MatchChainAt.mono_mem {q f : ℕ} {l : List (LCoset M)} (h : MatchChainAt w m q l f)
    (hm : ∀ a < f, m' a = m a) : MatchChainAt w m' q l f := by
  induction l generalizing q with
  | nil => trivial
  | cons Λ rest ih =>
    obtain ⟨hq, hΛ, hr⟩ := h
    refine ⟨hq, ?_, ?_⟩
    · rw [hm q (by omega)]
      exact hΛ.mono_mem hm
    · rw [hm (q + 1) hq]
      exact ih hr

/-- Raising the bound keeps a chain valid. -/
theorem MatchChainAt.mono {q f f' : ℕ} {l : List (LCoset M)} (h : MatchChainAt w m q l f)
    (hf : f ≤ f') : MatchChainAt w m q l f' := by
  induction l generalizing q with
  | nil => trivial
  | cons Λ rest ih => exact ⟨by have := h.1; omega, h.2.1.mono hf, ih h.2.2⟩

/-- **A state of the branch loop** at `p` (`O` the oracle of the keys, `tg` the procedure, `kd`
the kind of the state): the record `[tg, kd, →r, →bs, i, →μ, →chain, |chain|]` with the request
(`CoReqAt`), the branches (`LCosetListAt`), the index `i < |bs|`, the least key `μ` of the answers
so far (when there is one; `WordListAt`), and the answers of least key, most recent first
(`MatchChainAt` of `minSel (brKey O r) accRev`), with their number. -/
def BranchFrameAt (O : MembershipOracle) (tg kd : ℕ) (w : ℕ) (m : ℕ → ℕ) (p : ℕ)
    (st : BranchSt) (f : ℕ) : Prop :=
  p + 7 < f ∧ m p = tg ∧ m (p + 1) = kd ∧ CoReqAt w m (m (p + 2)) st.r f ∧
    LCosetListAt w m (m (p + 3)) st.bs f ∧ m (p + 4) = st.i ∧ st.i < st.bs.length ∧
    (st.accRev ≠ [] → ∃ μ, WordListAt w m (m (p + 5)) μ f ∧
      (∀ a ∈ st.accRev, μ ≤ brKey O st.r a) ∧ ∃ a ∈ st.accRev, brKey O st.r a = μ) ∧
    MatchChainAt w m (m (p + 6)) (minSel (brKey O st.r) st.accRev) f ∧
    m (p + 7) = (minSel (brKey O st.r) st.accRev).length

variable {O : MembershipOracle} {tg kd : ℕ}

/-- **Frame.** A state of the branch loop below `f` stays valid when memory below `f` is
unchanged. -/
theorem BranchFrameAt.mono_mem {p f : ℕ} {st : BranchSt} (h : BranchFrameAt O tg kd w m p st f)
    (hm : ∀ a < f, m' a = m a) : BranchFrameAt O tg kd w m' p st f := by
  obtain ⟨hp, h0, h1, hr, hbs, hi, hilt, hμ, hch, hcnt⟩ := h
  refine ⟨hp, by rw [hm p (by omega), h0], by rw [hm (p + 1) (by omega), h1], ?_, ?_,
    by rw [hm (p + 4) (by omega), hi], hilt, fun hne => ?_, ?_, by rw [hm (p + 7) hp, hcnt]⟩
  · rw [hm (p + 2) (by omega)]
    exact hr.mono_mem hm
  · rw [hm (p + 3) (by omega)]
    exact hbs.mono_mem hm
  · obtain ⟨μ, hμw, hle, hex⟩ := hμ hne
    refine ⟨μ, ?_, hle, hex⟩
    rw [hm (p + 5) (by omega)]
    exact hμw.mono_mem hm
  · rw [hm (p + 6) (by omega)]
    exact hch.mono_mem hm

/-- Raising the bound keeps a state of the branch loop valid. -/
theorem BranchFrameAt.mono {p f f' : ℕ} {st : BranchSt} (h : BranchFrameAt O tg kd w m p st f)
    (hf : f ≤ f') : BranchFrameAt O tg kd w m p st f' := by
  obtain ⟨hp, h0, h1, hr, hbs, hi, hilt, hμ, hch, hcnt⟩ := h
  refine ⟨by omega, h0, h1, hr.mono hf, hbs.mono hf, hi, hilt, fun hne => ?_, hch.mono hf, hcnt⟩
  obtain ⟨μ, hμw, hle, hex⟩ := hμ hne
  exact ⟨μ, hμw.mono hf, hle, hex⟩

/-- The states of the branch loop as a memory representation. -/
def branchRep (O : MembershipOracle) (tg kd : ℕ) : MemRep BranchSt :=
  ⟨BranchFrameAt O tg kd, fun h hm => h.mono_mem hm, fun h hf => h.mono hf⟩

end BranchFrame

/-! ### The relabeled object of a request -/

section Builder

/-- Builder role: the request (kept). -/
abbrev obQ {M : ℕ} : Fin (4 + M) := ⟨0, by omega⟩
/-- Builder role: the relabeling permutation `π` (kept). -/
abbrev obPerm {M : ℕ} : Fin (4 + M) := ⟨1, by omega⟩
/-- Builder role: the frontier. -/
abbrev obFr {M : ℕ} : Fin (4 + M) := ⟨2, by omega⟩
/-- Builder role: the address of the relabeled object. -/
abbrev obRes {M : ℕ} : Fin (4 + M) := ⟨3, by omega⟩

/-- **Word-RAM code for the relabeled object** `(emb x, Δρ)^π = relabelObj π (reqObj r)` of the
requests `r` of rank `i` (the canonical forms compared by the branch loop): from the request at
`obQ` (`CoReqAt`) and a permutation `π` of the ground set at `obPerm` (`PermAt`), the object
(`HFObjAt`) at `obRes`, written above the initial frontier, within `time r` instructions and
`alloc r` cells. -/
structure ObjBuilder (i : ℕ) where
  /-- The registers beyond the four roles. -/
  rk : ℕ
  /-- The program. -/
  code : Code .standard (4 + rk)
  /-- The instruction bound. -/
  time : Req → ℕ
  /-- The cells used above the frontier. -/
  alloc : Req → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data (4 + rk)) {f : ℕ} {r : Req} {π : Equiv.Perm (Fin r.deg)},
    2 ≤ w → r.rank = i → x.regs obFr = f → CoReqAt w x.mem (x.regs obQ) r f →
    PermAt w x.mem (x.regs obPerm) π f → Fits w (f + alloc r) →
    ∃ y, ExecWithin w code x y (time r) ∧
      HFObjAt w y.mem (y.regs obRes) (CanonTransporter.relabelObj π (reqObj r)) (y.regs obFr) ∧
      f ≤ y.regs obFr ∧ y.regs obFr ≤ f + alloc r ∧ (∀ c < f, y.mem c = x.mem c) ∧
      y.regs obQ = x.regs obQ ∧ y.regs obPerm = x.regs obPerm

end Builder

end ShortestVectorLIP.WordRAM.SW19W
