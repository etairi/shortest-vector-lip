import SingleExponentialLIP.WordRAM.Machine.AssemblyDriver
import SingleExponentialLIP.WordRAM.Machine.Step4Co

/-!
# Lemma 18 on the word RAM: the contract of Lemma 16, the representations, the phases

`Algorithm/AssemblyCo.lean` presents one node of the first-order assembly of indexed point sets
(Lemma 18 of *Lattice Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors*,
§5.2, on the first-order instances `AsmTab` of `Algorithm/AssemblyTab.lean`) as a coroutine
`asmCo BS PF MO HO G G'`, and `WordRAM/Machine/AssemblyDriver.lean` runs any word-RAM transition
code of it on the generic stack driver (`exec_asmCo`). This file and its continuations
`AsmCoW2.lean`, … implement those transitions. This file holds the interfaces; no numbered
statement of the paper is proved here.

## The contract of Lemma 16 (`BalancedSplitCode BS`)

In the shape of the cited contracts of `WordRAM/OracleContracts.lean`: from pointers to a Gram
matrix `Q` (`MatAt`) and to generators `S` (`GLListAt`), the program writes the output
`BS.run Q S` as the record `[→H, →R, →S]` (`BSOutAt`: two `GLListAt` lists and a `VecListAt`
list) within `time w Q S` instructions, an arbitrary function of the inputs. The contract is total
(no validity is assumed): it is meant for the guarded balanced split `guardedBS`, which returns
`([], [], [])` off its guard. The program is a field, independent of the instance.

## Representations

* `FrameAt HO` (`AsmCoFrame`): the eight-cell record
  `[→node, →R, →R⁻¹, →B₁, →B₂, →gens₁, →gens₂, →S]` with the node (`AsmTabAt`), Lemma 16's
  transversal `R` and the inverses of its elements (`GLListAt`, used by the relabeling `t⁻¹ Z`),
  the child bases `B₁`, `B₂` (`VecListAt`), the restricted generators (`GLListAt`) and the integral
  basis `S = spanBasis HO X` of the points of the node (`VecListAt`; the target of the rebase of
  the merge, Lemma 17).
* `PairDataAt G` (the label pairs of a relabeled node `T'`): the six-cell record
  `[→π₁Y, →π₁Z, →Y₁, →Y₂, →Z₁, →Z₂]` with the new labels `π₁Y = (T'.Y.map π₁).dedup`,
  `π₁Z = (T'.Z.map π₁).dedup` (`labsY`, `labsZ`; the label pairs `asmCoPairs` are their pairs in
  order) and the projections `Y₁ = T'.Y.map π₁`, `Y₂ = T'.Y.map π₂`, `Z₁`, `Z₂` (the slices of the
  first calls are key filters of these), `π₁ = projF G B₁`, `π₂ = projF G B₂`.
* `TblAt` (`AsmCoTable`, most recent row first): a chain of two-cell nodes `[→row, →next]`, rows in
  the format `Step4CoW.PairEntryAt` (keys `Vec n × Vec n`); `CandsAt` (the second-call answers, most
  recent first): a chain of nodes `[→answer, →next]`, answers `OptCosetAt`.
* `StateAt HO G` (`AsmCoState`): `first fr ts T' cands tbl q rest` is
  `[0, →fr, k, →T', →pd, →cands, |cands|, →tbl, |tbl|, i, j]` with `ts = R.drop k`, the relabeled
  node (`AsmTabAt`), its pair data, the chains, and indices `i < |π₁Y|`, `j < |π₁Z|` such that
  `q :: rest` is the suffix of the label pairs from the index `i |π₁Z| + j`; `second fr ts cands` is
  `[1, →fr, k, →cands, |cands|]`.
* `coRep G G'`: requests `Step4CoW.asmTabRep`, answers `LatticeCoW.ansRep` (`OptCosetAt`), the
  environment `LatticeCoW.envRep G G'` (`[→G, →G']`, both positive definite).

## The phases (`Phases BS PF MO HO`)

The transitions of `asmCo` (in `AsmCoW2.lean`, …) run their control flow (the tests of
`asmTabStep`, the transversal loop `asmCoNext`, the table loop `asmCoAdvance`, the records of
states and outcomes) on the word RAM and call seven routines, each given by a contract in the shape
of `Step4CoW.AssemblyCode` (total, exact, an instance-free program as a field, an arbitrary time
function of the inputs, only `beta` and `half` preserved, outputs below the final frontier):

* `PtsCode`: the points `T.pts` of an instance (`VecListAt`) and the counts `|T.pts.dedup|`,
  `|T.pts'.dedup|` (the tests of `asmTabStep` and of the first calls, `asmCoTest`);
* `LeafCode PF MO HO`: the leaf `asmTabLeaf PF MO HO G G' T` (`w ≤ 1`: glue for `1` and each
  generator, Lemma 5, and merge, Lemma 17);
* `FrameCode BS HO`: the frame `asmCoFrameOf BS HO G T` (Lemma 16 through `BalancedSplitCode`, the
  child bases by `sectionBasis` and `projBasis`, the restricted generators by `relGL`);
* `NodeCode HO`: the relabeled node `fr.node.relabel t` for the transversal element `t` at the index
  `k`, and its pair data;
* `FirstCode HO`: the first call `asmCoFirstReq G fr T' (π₁Y[i], π₁Z[j])` (slices, translations);
* `SecondCode HO`: the second call `asmCoSecondReq G fr T' tbl.reverse` on the completed table
  (tabulated pieces, the table as pair cosets);
* `MergeCode MO`: the merge `CosetF.merge MO ((cands.filterMap id).filterMap (·.rebaseList S))` of
  the second-call answers (`asmMerge` with `S = spanBasis HO X`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

/-! ### Lemma 16: the contract -/

section BalancedSplit

/-- **The output of Lemma 16** `out = (H, R, S)` at `p`: the record `[→H, →R, →S]` with the
generators of `H` and the transversal `R` (`GLListAt`) and the basis of the invariant subspace `S`
(`VecListAt`), all below `f`. -/
def BSOutAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {k : ℕ}
    (out : List (GL (Fin k) ℤ) × List (GL (Fin k) ℤ) × List (Vec k)) (f : ℕ) : Prop :=
  p + 2 < f ∧ GLListAt w m (m p) out.1 f ∧ GLListAt w m (m (p + 1)) out.2.1 f ∧
    VecListAt w m (m (p + 2)) out.2.2.get f

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

/-- **Frame.** An output of Lemma 16 below `f` stays valid when memory below `f` is unchanged. -/
theorem BSOutAt.mono_mem {p k : ℕ}
    {out : List (GL (Fin k) ℤ) × List (GL (Fin k) ℤ) × List (Vec k)} (h : BSOutAt w m p out f)
    (hm : ∀ a < f, m' a = m a) : BSOutAt w m' p out f := by
  obtain ⟨hp, h₁, h₂, h₃⟩ := h
  refine ⟨hp, ?_, ?_, ?_⟩
  · rw [hm p (by omega)]; exact h₁.mono_mem hm
  · rw [hm (p + 1) (by omega)]; exact h₂.mono_mem hm
  · rw [hm (p + 2) (by omega)]; exact h₃.mono_mem hm

/-- Raising the bound keeps an output of Lemma 16 valid. -/
theorem BSOutAt.mono {p k f' : ℕ}
    {out : List (GL (Fin k) ℤ) × List (GL (Fin k) ℤ) × List (Vec k)} (h : BSOutAt w m p out f)
    (hf : f ≤ f') : BSOutAt w m p out f' :=
  ⟨by have := h.1; omega, h.2.1.mono hf, h.2.2.1.mono hf, Proj.vecListAt_mono h.2.2.2 hf⟩

end BalancedSplit

/-- **Lemma 16 on the word RAM** (the balanced split `BS`, used as `guardedBS` in the final
theorem), as a contract in the shape of the cited contracts of `WordRAM/OracleContracts.lean`:
from pointers to a Gram matrix `Q` (`MatAt`) and to generators `S` (`GLListAt`), both below the
frontier `f`, the program writes `BS.run Q S` as `BSOutAt` and puts its address in `res`, within
`time w Q S` instructions; the input pointers, `beta` and `half` are preserved. The contract covers
every input (no validity is assumed; `guardedBS` answers `([], [], [])` off its guard), the time is
an arbitrary function of the inputs, and the output may share data below `f`. The program `code`
is independent of the instance. -/
structure BalancedSplitCode (BS : BalancedSplit) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the Gram matrix `Q` (`MatAt`). -/
  pq : Fin r
  /-- Input: a pointer to the generators `S` (`GLListAt`). -/
  ps : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the output record (`BSOutAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pq, ps, beta, half, frontier, res].Nodup
  /-- The instruction bound. -/
  time : ℕ → {k : ℕ} → Matrix (Fin k) (Fin k) ℚ → List (GL (Fin k) ℤ) → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {k f : ℕ} {Q : Matrix (Fin k) (Fin k) ℚ}
    {S : List (GL (Fin k) ℤ)}, 2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 →
    x.regs frontier = f → MatAt w x.mem (x.regs pq) Q f → GLListAt w x.mem (x.regs ps) S f →
    Fits w (f + time w Q S) →
    CitedRun w code x frontier [pq, ps, beta, half] f (time w Q S)
      fun y => BSOutAt w y.mem (y.regs res) (BS.run Q S) (y.regs frontier)

namespace BalancedSplitCode

variable {BS : BalancedSplit}

/-- The register roles of a code of Lemma 16 are distinct. -/
theorem roles_ne (C : BalancedSplitCode BS) :
    C.pq ≠ C.ps ∧ C.pq ≠ C.beta ∧ C.pq ≠ C.half ∧ C.pq ≠ C.frontier ∧ C.pq ≠ C.res ∧
    C.ps ≠ C.beta ∧ C.ps ≠ C.half ∧ C.ps ≠ C.frontier ∧ C.ps ≠ C.res ∧ C.beta ≠ C.half ∧
    C.beta ≠ C.frontier ∧ C.beta ≠ C.res ∧ C.half ≠ C.frontier ∧ C.half ≠ C.res ∧
    C.frontier ≠ C.res := by
  have h := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- `BalancedSplitCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename (C : BalancedSplitCode BS) {r' : ℕ} {g : Fin C.r → Fin r'}
    (hg : g.Injective) {w : ℕ} (x : Data r') {k f : ℕ} {Q : Matrix (Fin k) (Fin k) ℚ}
    {S : List (GL (Fin k) ℤ)} (hw : 2 ≤ w) (hbeta : x.regs (g C.beta) = radix w)
    (hhalf : x.regs (g C.half) = w / 2) (hf : x.regs (g C.frontier) = f)
    (hQ : MatAt w x.mem (x.regs (g C.pq)) Q f) (hS : GLListAt w x.mem (x.regs (g C.ps)) S f)
    (hfit : Fits w (f + C.time w Q S)) :
    CitedRunIn g w C.code x C.frontier [C.pq, C.ps, C.beta, C.half] f (C.time w Q S)
      fun y => BSOutAt w y.mem (y.regs C.res) (BS.run Q S) (y.regs C.frontier) :=
  (C.exec (x.comap g) hw hbeta hhalf hf hQ hS hfit).rename hg

end BalancedSplitCode

namespace AsmCoW

variable {n n' : ℕ}

/-! ### Representations -/

section Rep

/-- The new source labels `π₁ Y` of the relabeled node `T'` (`π₁ = projF G B₁`). -/
abbrev labsY (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n') (T' : AsmTab n n') :
    List (Vec n) :=
  (T'.Y.map (projF G fr.B₁)).dedup

/-- The new target labels `π₁ Z` of the relabeled node `T'`. -/
abbrev labsZ (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n') (T' : AsmTab n n') :
    List (Vec n) :=
  (T'.Z.map (projF G fr.B₁)).dedup

/-- The label pairs of the first calls are the pairs of the new labels, in order. -/
theorem asmCoPairs_eq (G : Matrix (Fin n) (Fin n) ℚ) (fr : AsmCoFrame n n') (T' : AsmTab n n') :
    asmCoPairs G fr T' = Step4CoW.pairsOf (labsY G fr T') (labsZ G fr T') :=
  rfl

/-- **The frame of a split node** at `p`: the eight cells
`[→node, →R, →R⁻¹, →B₁, →B₂, →gens₁, →gens₂, →S]` with the node (`AsmTabAt`), the transversal and
the inverses of its elements (`GLListAt`), the child bases (`VecListAt`), the restricted
generators (`GLListAt`) and `S = spanBasis HO X` for the points `X` of the node (`VecListAt`), all
below `f`. -/
def FrameAt (HO : HermiteOracle) (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (fr : AsmCoFrame n n') (f : ℕ) :
    Prop :=
  p + 7 < f ∧ Step4CoW.AsmTabAt w m (m p) fr.node f ∧ GLListAt w m (m (p + 1)) fr.R f ∧
    GLListAt w m (m (p + 2)) (fr.R.map (·⁻¹)) f ∧ VecListAt w m (m (p + 3)) fr.B₁.get f ∧
    VecListAt w m (m (p + 4)) fr.B₂.get f ∧ GLListAt w m (m (p + 5)) fr.gens₁ f ∧
    GLListAt w m (m (p + 6)) fr.gens₂ f ∧
    VecListAt w m (m (p + 7)) (spanBasis HO fr.node.pts).get f

/-- **The label pairs of a relabeled node** `T'` at `p`: the six cells
`[→π₁Y, →π₁Z, →Y₁, →Y₂, →Z₁, →Z₂]` with the new labels (`labsY`, `labsZ`) and the projections
`T'.Y.map π₁`, `T'.Y.map π₂`, `T'.Z.map π₁`, `T'.Z.map π₂` (`π₁ = projF G B₁`, `π₂ = projF G B₂`),
all `VecListAt` below `f`. -/
def PairDataAt (G : Matrix (Fin n) (Fin n) ℚ) (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (fr : AsmCoFrame n n')
    (T' : AsmTab n n') (f : ℕ) : Prop :=
  p + 5 < f ∧ VecListAt w m (m p) (labsY G fr T').get f ∧
    VecListAt w m (m (p + 1)) (labsZ G fr T').get f ∧
    VecListAt w m (m (p + 2)) (T'.Y.map (projF G fr.B₁)).get f ∧
    VecListAt w m (m (p + 3)) (T'.Y.map (projF G fr.B₂)).get f ∧
    VecListAt w m (m (p + 4)) (T'.Z.map (projF G fr.B₁)).get f ∧
    VecListAt w m (m (p + 5)) (T'.Z.map (projF G fr.B₂)).get f

/-- **The rows stored so far** (most recent first) as a chain at `p`: for `e :: es`, the node
`[→e, →rest]` at `p` with the row `e` (`Step4CoW.PairEntryAt`); the empty table is any address (the
number of rows is kept separately). -/
def TblAt (w : ℕ) (m : ℕ → ℕ) : ℕ → AsmCoTable n n' → ℕ → Prop
  | _, [], _ => True
  | p, e :: es, f => p + 1 < f ∧ Step4CoW.PairEntryAt w m (m p) e f ∧ TblAt w m (m (p + 1)) es f

/-- **The second-call answers so far** (most recent first) as a chain at `p`: for `c :: cs`, the
node `[→c, →rest]` at `p` with the answer `c` (`OptCosetAt`); the empty list is any address. -/
def CandsAt (w : ℕ) (m : ℕ → ℕ) : ℕ → List (Option (CosetF n n')) → ℕ → Prop
  | _, [], _ => True
  | p, c :: cs, f => p + 1 < f ∧ OptCosetAt w m (m p) c f ∧ CandsAt w m (m (p + 1)) cs f

/-- **A suspended node of the assembly** at `p`: `first fr ts T' cands tbl q rest` is the record
`[0, →fr, k, →T', →pd, →cands, |cands|, →tbl, |tbl|, i, j]` with the frame, `ts = R.drop k`, the
relabeled node (`AsmTabAt`) and its pair data (`PairDataAt`), the answers and the rows (chains), and
indices `i < |π₁Y|`, `j < |π₁Z|` such that `q :: rest` is the suffix of the label pairs from the
index `i |π₁Z| + j`; `second fr ts cands` is `[1, →fr, k, →cands, |cands|]` with `ts = R.drop k`.
All below `f`. -/
def StateAt (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) (w : ℕ) (m : ℕ → ℕ) (p : ℕ) :
    AsmCoState n n' → ℕ → Prop
  | .first fr ts T' cands tbl q rest, f => p + 10 < f ∧ m p = 0 ∧
      FrameAt HO w m (m (p + 1)) fr f ∧ ts = fr.R.drop (m (p + 2)) ∧
      Step4CoW.AsmTabAt w m (m (p + 3)) T' f ∧ PairDataAt G w m (m (p + 4)) fr T' f ∧
      CandsAt w m (m (p + 5)) cands f ∧ m (p + 6) = cands.length ∧
      TblAt w m (m (p + 7)) tbl f ∧ m (p + 8) = tbl.length ∧
      m (p + 9) < (labsY G fr T').length ∧ m (p + 10) < (labsZ G fr T').length ∧
      q :: rest = (asmCoPairs G fr T').drop (m (p + 9) * (labsZ G fr T').length + m (p + 10))
  | .second fr ts cands, f => p + 4 < f ∧ m p = 1 ∧ FrameAt HO w m (m (p + 1)) fr f ∧
      ts = fr.R.drop (m (p + 2)) ∧ CandsAt w m (m (p + 3)) cands f ∧ m (p + 4) = cands.length

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

/-- **Frame.** A frame record below `f` stays valid when memory below `f` is unchanged. -/
theorem FrameAt.mono_mem {HO : HermiteOracle} {p : ℕ} {fr : AsmCoFrame n n'}
    (h : FrameAt HO w m p fr f) (hm : ∀ a < f, m' a = m a) : FrameAt HO w m' p fr f := by
  obtain ⟨hp, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm p (by omega)]; exact h₀.mono_mem hm
  · rw [hm (p + 1) (by omega)]; exact h₁.mono_mem hm
  · rw [hm (p + 2) (by omega)]; exact h₂.mono_mem hm
  · rw [hm (p + 3) (by omega)]; exact h₃.mono_mem hm
  · rw [hm (p + 4) (by omega)]; exact h₄.mono_mem hm
  · rw [hm (p + 5) (by omega)]; exact h₅.mono_mem hm
  · rw [hm (p + 6) (by omega)]; exact h₆.mono_mem hm
  · rw [hm (p + 7) (by omega)]; exact h₇.mono_mem hm

/-- Raising the bound keeps a frame record valid. -/
theorem FrameAt.mono {HO : HermiteOracle} {p f' : ℕ} {fr : AsmCoFrame n n'}
    (h : FrameAt HO w m p fr f) (hf : f ≤ f') : FrameAt HO w m p fr f' := by
  obtain ⟨hp, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  exact ⟨by omega, h₀.mono hf, h₁.mono hf, h₂.mono hf, Proj.vecListAt_mono h₃ hf,
    Proj.vecListAt_mono h₄ hf, h₅.mono hf, h₆.mono hf, Proj.vecListAt_mono h₇ hf⟩

/-- **Frame.** Pair data below `f` stay valid when memory below `f` is unchanged. -/
theorem PairDataAt.mono_mem {G : Matrix (Fin n) (Fin n) ℚ} {p : ℕ} {fr : AsmCoFrame n n'}
    {T' : AsmTab n n'} (h : PairDataAt G w m p fr T' f) (hm : ∀ a < f, m' a = m a) :
    PairDataAt G w m' p fr T' f := by
  obtain ⟨hp, h₀, h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm p (by omega)]; exact h₀.mono_mem hm
  · rw [hm (p + 1) (by omega)]; exact h₁.mono_mem hm
  · rw [hm (p + 2) (by omega)]; exact h₂.mono_mem hm
  · rw [hm (p + 3) (by omega)]; exact h₃.mono_mem hm
  · rw [hm (p + 4) (by omega)]; exact h₄.mono_mem hm
  · rw [hm (p + 5) (by omega)]; exact h₅.mono_mem hm

/-- Raising the bound keeps pair data valid. -/
theorem PairDataAt.mono {G : Matrix (Fin n) (Fin n) ℚ} {p f' : ℕ} {fr : AsmCoFrame n n'}
    {T' : AsmTab n n'} (h : PairDataAt G w m p fr T' f) (hf : f ≤ f') :
    PairDataAt G w m p fr T' f' := by
  obtain ⟨hp, h₀, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨by omega, Proj.vecListAt_mono h₀ hf, Proj.vecListAt_mono h₁ hf,
    Proj.vecListAt_mono h₂ hf, Proj.vecListAt_mono h₃ hf, Proj.vecListAt_mono h₄ hf,
    Proj.vecListAt_mono h₅ hf⟩

/-- **Frame.** A chain of rows below `f` stays valid when memory below `f` is unchanged. -/
theorem TblAt.mono_mem (hm : ∀ a < f, m' a = m a) :
    ∀ {p : ℕ} {tbl : AsmCoTable n n'}, TblAt w m p tbl f → TblAt w m' p tbl f
  | _, [], h => h
  | p, _ :: _, h => by
    obtain ⟨hp, he, hes⟩ := h
    refine ⟨hp, ?_, ?_⟩
    · rw [hm p (by omega)]; exact he.mono_mem hm
    · rw [hm (p + 1) hp]; exact TblAt.mono_mem hm hes

/-- Raising the bound keeps a chain of rows valid. -/
theorem TblAt.mono {f' : ℕ} (hf : f ≤ f') :
    ∀ {p : ℕ} {tbl : AsmCoTable n n'}, TblAt w m p tbl f → TblAt w m p tbl f'
  | _, [], h => h
  | _, _ :: _, h => ⟨by have := h.1; omega, h.2.1.mono hf, TblAt.mono hf h.2.2⟩

/-- **Frame.** A chain of answers below `f` stays valid when memory below `f` is unchanged. -/
theorem CandsAt.mono_mem (hm : ∀ a < f, m' a = m a) :
    ∀ {p : ℕ} {cs : List (Option (CosetF n n'))}, CandsAt w m p cs f → CandsAt w m' p cs f
  | _, [], h => h
  | p, _ :: _, h => by
    obtain ⟨hp, hc, hcs⟩ := h
    refine ⟨hp, ?_, ?_⟩
    · rw [hm p (by omega)]; exact hc.mono_mem hm
    · rw [hm (p + 1) hp]; exact CandsAt.mono_mem hm hcs

/-- Raising the bound keeps a chain of answers valid. -/
theorem CandsAt.mono {f' : ℕ} (hf : f ≤ f') :
    ∀ {p : ℕ} {cs : List (Option (CosetF n n'))}, CandsAt w m p cs f → CandsAt w m p cs f'
  | _, [], h => h
  | _, _ :: _, h => ⟨by have := h.1; omega, h.2.1.mono hf, CandsAt.mono hf h.2.2⟩

/-- **Frame.** A suspended node below `f` stays valid when memory below `f` is unchanged. -/
theorem StateAt.mono_mem {HO : HermiteOracle} {G : Matrix (Fin n) (Fin n) ℚ} {p : ℕ}
    {st : AsmCoState n n'} (h : StateAt HO G w m p st f) (hm : ∀ a < f, m' a = m a) :
    StateAt HO G w m' p st f := by
  cases st with
  | first fr ts T' cands tbl q rest =>
    obtain ⟨hp, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := h
    have e : ∀ c, c ≤ 10 → m' (p + c) = m (p + c) := fun c hc => hm _ (by omega)
    refine ⟨hp, by rw [hm p (by omega), h₀], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e 1 (by omega)]; exact h₁.mono_mem hm
    · rw [e 2 (by omega)]; exact h₂
    · rw [e 3 (by omega)]; exact h₃.mono_mem hm
    · rw [e 4 (by omega)]; exact h₄.mono_mem hm
    · rw [e 5 (by omega)]; exact CandsAt.mono_mem hm h₅
    · rw [e 6 (by omega)]; exact h₆
    · rw [e 7 (by omega)]; exact TblAt.mono_mem hm h₇
    · rw [e 8 (by omega)]; exact h₈
    · rw [e 9 (by omega)]; exact h₉
    · rw [e 10 (by omega)]; exact h₁₀
    · rw [e 9 (by omega), e 10 (by omega)]; exact h₁₁
  | second fr ts cands =>
    obtain ⟨hp, h₀, h₁, h₂, h₃, h₄⟩ := h
    have e : ∀ c, c ≤ 4 → m' (p + c) = m (p + c) := fun c hc => hm _ (by omega)
    refine ⟨hp, by rw [hm p (by omega), h₀], ?_, ?_, ?_, ?_⟩
    · rw [e 1 (by omega)]; exact h₁.mono_mem hm
    · rw [e 2 (by omega)]; exact h₂
    · rw [e 3 (by omega)]; exact CandsAt.mono_mem hm h₃
    · rw [e 4 (by omega)]; exact h₄

/-- Raising the bound keeps a suspended node valid. -/
theorem StateAt.mono {HO : HermiteOracle} {G : Matrix (Fin n) (Fin n) ℚ} {p f' : ℕ}
    {st : AsmCoState n n'} (h : StateAt HO G w m p st f) (hf : f ≤ f') :
    StateAt HO G w m p st f' := by
  cases st with
  | first fr ts T' cands tbl q rest =>
    obtain ⟨hp, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := h
    exact ⟨by omega, h₀, h₁.mono hf, h₂, h₃.mono hf, h₄.mono hf, CandsAt.mono hf h₅, h₆,
      TblAt.mono hf h₇, h₈, h₉, h₁₀, h₁₁⟩
  | second fr ts cands =>
    obtain ⟨hp, h₀, h₁, h₂, h₃, h₄⟩ := h
    exact ⟨by omega, h₀, h₁.mono hf, h₂, CandsAt.mono hf h₃, h₄⟩

/-- The suspended nodes of the assembly as a `MemRep`. -/
def stateRep (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ) : MemRep (AsmCoState n n') :=
  ⟨StateAt HO G, StateAt.mono_mem, StateAt.mono⟩

/-- **The representations of the assembly machine**: requests are first-order instances
(`Step4CoW.asmTabRep`), answers optional cosets (`LatticeCoW.ansRep`), and the environment holds the
positive definite Gram matrices `G`, `G'` (`LatticeCoW.envRep`). -/
def coRep (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    GCoRep (AsmTab n n') (Option (CosetF n n')) :=
  ⟨Step4CoW.asmTabRep, LatticeCoW.ansRep, LatticeCoW.envRep G G'⟩

end Rep

/-! ### The phases -/

section Phases

/-- **The points of an instance**: from a pointer `pt` to `T` (`AsmTabAt`), the program writes the
points `T.pts` (`VecListAt`, address in `res`) and leaves `|T.pts.dedup|` in `cnt` and
`|T.pts'.dedup|` in `cnt'`, within `time w T` instructions (total; arbitrary time; `beta`, `half`
preserved; the output may share data below the initial frontier). -/
structure PtsCode where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the instance. -/
  pt : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the points (`VecListAt`). -/
  res : Fin r
  /-- Output: the number of distinct source points. -/
  cnt : Fin r
  /-- Output: the number of distinct target points. -/
  cnt' : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pt, beta, half, frontier, res, cnt, cnt'].Nodup
  /-- The instruction bound. -/
  time : ℕ → {n n' : ℕ} → AsmTab n n' → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {n n' f : ℕ} {T : AsmTab n n'}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f →
    Step4CoW.AsmTabAt w x.mem (x.regs pt) T f → Fits w (f + time w T) →
    CitedRun w code x frontier [beta, half] f (time w T) fun y =>
      VecListAt w y.mem (y.regs res) T.pts.get (y.regs frontier) ∧
        y.regs cnt = T.pts.dedup.length ∧ y.regs cnt' = T.pts'.dedup.length

/-- **The leaf** (`w ≤ 1`): from pointers to `G`, `G'` (`MatAt`, positive definite), to the instance
`T` (`AsmTabAt`) and to its points `T.pts` (`VecListAt`), the program writes
`asmTabLeaf PF MO HO G G' T` (`OptCosetAt`, address in `res`) within `time w G G' T` instructions
(total; arbitrary time; `beta`, `half` preserved). -/
structure LeafCode (PF : PointFilter) (MO : MembershipOracle) (HO : HermiteOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to `G`. -/
  pg : Fin r
  /-- Input: a pointer to `G'`. -/
  pg' : Fin r
  /-- Input: a pointer to the instance. -/
  pt : Fin r
  /-- Input: a pointer to the points of the instance. -/
  pp : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the answer (`OptCosetAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pg, pg', pt, pp, beta, half, frontier, res].Nodup
  /-- The instruction bound. -/
  time : ℕ → {n n' : ℕ} → Matrix (Fin n) (Fin n) ℚ → Matrix (Fin n') (Fin n') ℚ → AsmTab n n' → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {n n' f : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {T : AsmTab n n'}, 2 ≤ w → x.regs beta = radix w →
    x.regs half = w / 2 → x.regs frontier = f → G.PosDef → G'.PosDef →
    MatAt w x.mem (x.regs pg) G f → MatAt w x.mem (x.regs pg') G' f →
    Step4CoW.AsmTabAt w x.mem (x.regs pt) T f → VecListAt w x.mem (x.regs pp) T.pts.get f →
    Fits w (f + time w G G' T) →
    CitedRun w code x frontier [beta, half] f (time w G G' T) fun y =>
      OptCosetAt w y.mem (y.regs res) (asmTabLeaf PF MO HO G G' T) (y.regs frontier)

/-- **The frame of a split node**: from pointers to `G` (`MatAt`, positive definite), to the
instance `T` (`AsmTabAt`) and to its points (`VecListAt`), the program writes the frame
`asmCoFrameOf BS HO G T` (`FrameAt HO`, address in `res`) within `time w G T` instructions (total;
arbitrary time; `beta`, `half` preserved). -/
structure FrameCode (BS : BalancedSplit) (HO : HermiteOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to `G`. -/
  pg : Fin r
  /-- Input: a pointer to the instance. -/
  pt : Fin r
  /-- Input: a pointer to the points of the instance. -/
  pp : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the frame (`FrameAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pg, pt, pp, beta, half, frontier, res].Nodup
  /-- The instruction bound. -/
  time : ℕ → {n n' : ℕ} → Matrix (Fin n) (Fin n) ℚ → AsmTab n n' → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {n n' f : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {T : AsmTab n n'},
    2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f → G.PosDef →
    MatAt w x.mem (x.regs pg) G f → Step4CoW.AsmTabAt w x.mem (x.regs pt) T f →
    VecListAt w x.mem (x.regs pp) T.pts.get f → Fits w (f + time w G T) →
    CitedRun w code x frontier [beta, half] f (time w G T) fun y =>
      FrameAt HO w y.mem (y.regs res) (asmCoFrameOf BS HO G T) (y.regs frontier)

/-- **The relabeled node**: from pointers to `G` (`MatAt`, positive definite) and to a frame `fr`
(`FrameAt HO`) and an index `k` with `fr.R.drop k = t :: ts`, the program writes the relabeled node
`fr.node.relabel t` (`AsmTabAt`, address in `res`) and its pair data (`PairDataAt`, address in
`res'`) within `time w G fr t` instructions (total; arbitrary time; `beta`, `half` preserved). -/
structure NodeCode (HO : HermiteOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to `G`. -/
  pg : Fin r
  /-- Input: a pointer to the frame. -/
  pfr : Fin r
  /-- Input: the index of the transversal element. -/
  pk : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the relabeled node (`AsmTabAt`). -/
  res : Fin r
  /-- Output: a pointer to its pair data (`PairDataAt`). -/
  res' : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pg, pfr, pk, beta, half, frontier, res, res'].Nodup
  /-- The instruction bound. -/
  time : ℕ → {n n' : ℕ} → Matrix (Fin n) (Fin n) ℚ → (fr : AsmCoFrame n n') →
    GL (Fin fr.node.w) ℤ → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {n n' f k : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {fr : AsmCoFrame n n'} {t : GL (Fin fr.node.w) ℤ} {ts : List (GL (Fin fr.node.w) ℤ)},
    2 ≤ w → x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f → G.PosDef →
    MatAt w x.mem (x.regs pg) G f → FrameAt HO w x.mem (x.regs pfr) fr f → x.regs pk = k →
    fr.R.drop k = t :: ts → Fits w (f + time w G fr t) →
    CitedRun w code x frontier [beta, half] f (time w G fr t) fun y =>
      Step4CoW.AsmTabAt w y.mem (y.regs res) (fr.node.relabel t) (y.regs frontier) ∧
        PairDataAt G w y.mem (y.regs res') fr (fr.node.relabel t) (y.regs frontier)

/-- **The first call** at a label pair: from pointers to `G` (`MatAt`, positive definite), to a
frame `fr` (`FrameAt HO`), to a relabeled node `T'` (`AsmTabAt`) and its pair data (`PairDataAt`),
and indices `i < |π₁Y|`, `j < |π₁Z|` in registers, the program writes the first call
`asmCoFirstReq G fr T' (π₁Y[i], π₁Z[j])` (`AsmTabAt`, address in `res`) within `time w G fr T' q`
instructions (total; arbitrary time; `beta`, `half` preserved). -/
structure FirstCode (HO : HermiteOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to `G`. -/
  pg : Fin r
  /-- Input: a pointer to the frame. -/
  pfr : Fin r
  /-- Input: a pointer to the relabeled node. -/
  pt : Fin r
  /-- Input: a pointer to its pair data. -/
  pd : Fin r
  /-- Input: the index of the source label. -/
  pi : Fin r
  /-- Input: the index of the target label. -/
  pj : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the first call (`AsmTabAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pg, pfr, pt, pd, pi, pj, beta, half, frontier, res].Nodup
  /-- The instruction bound. -/
  time : ℕ → {n n' : ℕ} → Matrix (Fin n) (Fin n) ℚ → AsmCoFrame n n' → AsmTab n n' →
    Vec n × Vec n → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {n n' f i j : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {fr : AsmCoFrame n n'} {T' : AsmTab n n'} {q : Vec n × Vec n}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f → G.PosDef →
    MatAt w x.mem (x.regs pg) G f → FrameAt HO w x.mem (x.regs pfr) fr f →
    Step4CoW.AsmTabAt w x.mem (x.regs pt) T' f → PairDataAt G w x.mem (x.regs pd) fr T' f →
    x.regs pi = i → x.regs pj = j → ∀ (hi : i < (labsY G fr T').length)
    (hj : j < (labsZ G fr T').length), q = ((labsY G fr T')[i], (labsZ G fr T')[j]) →
    Fits w (f + time w G fr T' q) →
    CitedRun w code x frontier [beta, half] f (time w G fr T' q) fun y =>
      Step4CoW.AsmTabAt w y.mem (y.regs res) (asmCoFirstReq G fr T' q) (y.regs frontier)

/-- **The second call** on the completed table: from pointers to `G` (`MatAt`, positive definite),
to a frame `fr` (`FrameAt HO`), to a relabeled node `T'` (`AsmTabAt`) and its pair data
(`PairDataAt`), to the rows `tbl` (most recent first, `TblAt`), their number and the target
dimension `n'`, the program writes the second call `asmCoSecondReq G fr T' tbl.reverse`
(`AsmTabAt`, address in `res`) within `time w G fr T' tbl.reverse` instructions (total; arbitrary
time; `beta`, `half` preserved). The input `pn'` is needed: the target pieces of the second call
are lists of vectors of dimension `n'`, whose `VecListAt` stores `n'` even when they are empty,
while the other inputs need not mention `n'` (for `T'.P' = .src []`, `T'.C = .src []` and no rows). -/
structure SecondCode (HO : HermiteOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to `G`. -/
  pg : Fin r
  /-- Input: a pointer to the frame. -/
  pfr : Fin r
  /-- Input: a pointer to the relabeled node. -/
  pt : Fin r
  /-- Input: a pointer to its pair data. -/
  pd : Fin r
  /-- Input: a pointer to the chain of rows. -/
  ptb : Fin r
  /-- Input: the number of rows. -/
  pn : Fin r
  /-- Input: the target dimension `n'`. -/
  pn' : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the second call (`AsmTabAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pg, pfr, pt, pd, ptb, pn, pn', beta, half, frontier, res].Nodup
  /-- The instruction bound (at the table in order). -/
  time : ℕ → {n n' : ℕ} → Matrix (Fin n) (Fin n) ℚ → AsmCoFrame n n' → AsmTab n n' →
    AsmCoTable n n' → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {n n' f : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {fr : AsmCoFrame n n'} {T' : AsmTab n n'} {tbl : AsmCoTable n n'}, 2 ≤ w →
    x.regs beta = radix w → x.regs half = w / 2 → x.regs frontier = f → G.PosDef →
    MatAt w x.mem (x.regs pg) G f → FrameAt HO w x.mem (x.regs pfr) fr f →
    Step4CoW.AsmTabAt w x.mem (x.regs pt) T' f → PairDataAt G w x.mem (x.regs pd) fr T' f →
    TblAt w x.mem (x.regs ptb) tbl f → x.regs pn = tbl.length → x.regs pn' = n' →
    Fits w (f + time w G fr T' tbl.reverse) →
    CitedRun w code x frontier [beta, half] f (time w G fr T' tbl.reverse) fun y =>
      Step4CoW.AsmTabAt w y.mem (y.regs res) (asmCoSecondReq G fr T' tbl.reverse)
        (y.regs frontier)

/-- **The merge** (Lemma 17 after the rebase): from a pointer to a basis `S` (`VecListAt`), to the
answers `cands` (most recent first, `CandsAt`) and their number, the program writes
`CosetF.merge MO ((cands.reverse.filterMap id).filterMap fun D => D.rebaseList S)` (`OptCosetAt`,
address in `res`; this is `asmMerge MO HO X cands.reverse` for `S = spanBasis HO X`) within
`time w S cands.reverse` instructions (total; arbitrary time; `beta`, `half` preserved). -/
structure MergeCode (MO : MembershipOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the basis `S`. -/
  ps : Fin r
  /-- Input: a pointer to the chain of answers. -/
  pc : Fin r
  /-- Input: the number of answers. -/
  pn : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the merged coset (`OptCosetAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [ps, pc, pn, beta, half, frontier, res].Nodup
  /-- The instruction bound (at the answers in order). -/
  time : ℕ → {n n' : ℕ} → List (Vec n) → List (Option (CosetF n n')) → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {n n' f : ℕ} {S : List (Vec n)}
    {cands : List (Option (CosetF n n'))}, 2 ≤ w → x.regs beta = radix w →
    x.regs half = w / 2 → x.regs frontier = f → VecListAt w x.mem (x.regs ps) S.get f →
    CandsAt w x.mem (x.regs pc) cands f → x.regs pn = cands.length →
    Fits w (f + time w S cands.reverse) →
    CitedRun w code x frontier [beta, half] f (time w S cands.reverse) fun y =>
      OptCosetAt w y.mem (y.regs res)
        (CosetF.merge MO ((cands.reverse.filterMap id).filterMap fun D => D.rebaseList S))
        (y.regs frontier)

/-- **The phases of the assembly on the word RAM**: the seven routines called by the transitions
of `asmCo BS PF MO HO G G'`. -/
structure Phases (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle)
    (HO : HermiteOracle) where
  /-- The points of an instance and the counts of its tests. -/
  pts : PtsCode
  /-- The leaf. -/
  leaf : LeafCode PF MO HO
  /-- The frame of a split node. -/
  frame : FrameCode BS HO
  /-- The relabeled node and its pair data. -/
  node : NodeCode HO
  /-- The first call at a label pair. -/
  first : FirstCode HO
  /-- The second call on the completed table. -/
  second : SecondCode HO
  /-- The merge of the second-call answers. -/
  merge : MergeCode MO

/-- The merge of a phase is `asmMerge` for the integral basis of the points. -/
theorem asmMerge_eq (MO : MembershipOracle) (HO : HermiteOracle) (X : List (Vec n))
    (cands : List (Option (CosetF n n'))) :
    asmMerge MO HO X cands =
      CosetF.merge MO ((cands.filterMap id).filterMap fun D => D.rebaseList (spanBasis HO X)) :=
  rfl

end Phases

end AsmCoW

end SingleExponentialLIP.WordRAM
