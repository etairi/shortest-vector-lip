import SingleExponentialLIP.WordRAM.Machine.ShellCo
import SingleExponentialLIP.Algorithm.AssemblyTab

/-!
# Step 4 of `Shell_D` on the word RAM: representations, the assembly contract, building blocks

`Algorithm/Step4Co.lean` presents Step 4 of the finite comparison `Shell_D(X, X')` of *Lattice
Isomorphism in Single-Exponential Time via the Geometry of Shortest Vectors* (§3.3, "One lattice
call and its fibers", with Lemma 18 and Corollary 2) as a coroutine `step4Co BS PF MO HO G G'` with
first-order states, and `Algorithm/AssemblyTab.lean` restates its last phase (Lemma 18,
`assemblyF`) on a first-order instance `AsmTab` (`assemblyTabF`, `step4Tab`,
`step4CoFinish_eq_assemblyTabF`). This file and its continuations `Step4Co2.lean`, …,
`Step4Co5.lean` implement the transitions of `step4Co` on the word RAM (Level W) as a
`TransitionCode` (`transitionCode`, in `Step4Co5.lean`) for the explicit-stack driver of
`WordRAM/Machine/Driver.lean`. This file holds the representations, the contract of the assembly
and the building blocks; no numbered statement of the paper is proved here.

## Representations

* `PieceAt`, `PieceTabAt` (a table `List (Vec k × List (Vec l))`: length, then pointers to
  two-cell records `[→key, →piece]`), `PairEntryAt`, `PairTabAt` (a table
  `List ((Vec k × Vec l) × Option (CosetF n n'))`: length, then pointers to three-cell records
  `[→y, →z, →C]`), `AsmTgtTabAt`, `AsmPairTabAt` (tag `0` for `src`, `1` for `tgt` with
  `[1, d, →s, →r, →t]`), `AsmKeyAt`, `AsmKeysAt` (tag `0` for `shift a`, `1` for `act d basis g`
  with `[1, d, →basis, →g]`), and **`AsmTabAt`**: the ten-cell record
  `[w, →basis, →gens, →Y, →Z, →P, →P', →C, →keysY, →keysZ]` of a first-order instance `AsmTab`.
* `FrameAt HO G G'` (`Step4CoFrame`): the six-cell record `[D, →Y, →Y', →P, →P', →S]` with the
  labels `Y = labelsF G Eb X`, `Y'`, the piece tables `P = pieceTab G Eb X` (each label with its
  fiber), `P'`, and the integral basis `S = spanBasis HO X` (the target of the final rebase).
* `TblAt` (`Step4CoTable`, most recent row first): a chain of two-cell nodes `[→row, →next]`
  (`DichotomyW.ChainAt`, `chainAt_of_tblAt`), rows in the `PairEntryAt` format.
* `StateAt HO G G'` (`stateRep`): `label fr` is `[0, →fr]`; `fiber fr C tbl q rest` is
  `[1, →fr, →C, →tbl, |tbl|, i, j, →o, →o']` with `q :: rest` the suffix of the label pairs from the
  index `i |Y'| + j` (`q = (Y[i], Y'[j])`) and the centers `o`, `o'` of the two fibers of `q`.

## The contract of the assembly

**`AssemblyCode BS PF MO HO`**: a program computing `assemblyTabF BS PF MO HO fuel G G' T` from
pointers to `G`, `G'` (`MatAt`, positive definite), the instance `T` (`AsmTabAt`) and the fuel in
a register, writing the answer as `OptCosetAt`, within an arbitrary time function of the inputs;
only `beta` and `half` are preserved (the shape `CitedRun`). Its program is a field, independent
of the instance.

## Building blocks

* Level F: `dedupUpTo` (`dedupUpTo_length`: the labels of `List.dedup`, in a forward pass),
  `keyFilter` (`fiberF_eq_keyFilter`: the fibers from the list of projections), the label pairs by
  index (`pairsOf`, `drop_pairsOf`), nonempty fibers (`fiberF_ne_nil`), the squared radius read off
  a nonempty centered fiber (`headRho2F_centeredF`), the relabeling `step4BwdF` by a linear solve
  (`step4BwdF_eq`).
* Level W: `ProjFListW` (the projections `projF G W` of a list of points), `KeyFilterW` (the fiber
  of one key, and whether the key occurs later), `SideW` (the labels `labelsF` and the piece table
  `pieceTab` of one side, exactly), `BwdW` (the relabeled target labels `Z = Y'.map (step4BwdF C)`,
  by `RatSolveW` and `LinComb`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra

namespace Step4CoW

open Algorithm

variable {n n' : ℕ}

/-! ### First-order tables of the assembly -/

section AsmRep

/-- **A piece** `(y, P)` at `e`: pointers to the key `y` (`VecAt`) and to the list `P`
(`VecListAt`) in the cells `e`, `e + 1`, all below `f`. -/
def PieceAt (w : ℕ) (m : ℕ → ℕ) (e : ℕ) {k l : ℕ} (pc : Vec k × List (Vec l)) (f : ℕ) : Prop :=
  e + 1 < f ∧ VecAt w m (m e) pc.1 f ∧ VecListAt w m (m (e + 1)) pc.2.get f

/-- **A piece table** `t` at `q`: the cell `q` holds the length and the cell `q + 1 + i` a pointer
to the piece `t[i]` (`PieceAt`), all below `f`. -/
def PieceTabAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {k l : ℕ} (t : List (Vec k × List (Vec l))) (f : ℕ) :
    Prop :=
  q + t.length < f ∧ m q = t.length ∧
    ∀ (i : ℕ) (hi : i < t.length), PieceAt w m (m (q + 1 + i)) t[i] f

/-- **A row** `((y, z), C)` of a pair table at `e`: pointers to `y`, `z` (`VecAt`) and to the
optional coset `C` (`OptCosetAt`) in the cells `e`, `e + 1`, `e + 2`, all below `f`. -/
def PairEntryAt (w : ℕ) (m : ℕ → ℕ) (e : ℕ) {k l : ℕ}
    (en : (Vec k × Vec l) × Option (CosetF n n')) (f : ℕ) : Prop :=
  e + 2 < f ∧ VecAt w m (m e) en.1.1 f ∧ VecAt w m (m (e + 1)) en.1.2 f ∧
    OptCosetAt w m (m (e + 2)) en.2 f

/-- **A pair table** `t` at `q`: the cell `q` holds the length and the cell `q + 1 + i` a pointer
to the row `t[i]` (`PairEntryAt`), all below `f`. -/
def PairTabAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) {k l : ℕ}
    (t : List ((Vec k × Vec l) × Option (CosetF n n'))) (f : ℕ) : Prop :=
  q + t.length < f ∧ m q = t.length ∧
    ∀ (i : ℕ) (hi : i < t.length), PairEntryAt w m (m (q + 1 + i)) t[i] f

/-- **The target pieces** (`AsmTgtTab`) at `q`: `src t` is `[0, →t]`; `tgt d s r t` is
`[1, d, →s, →r, →t]` with the bases `s`, `r` (`VecListAt`); the tables are `PieceTabAt`. -/
def AsmTgtTabAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) : AsmTgtTab n n' → ℕ → Prop
  | .src t, f => q + 1 < f ∧ m q = 0 ∧ PieceTabAt w m (m (q + 1)) t f
  | .tgt d s r t, f => q + 4 < f ∧ m q = 1 ∧ m (q + 1) = d ∧ VecListAt w m (m (q + 2)) s f ∧
      VecListAt w m (m (q + 3)) r f ∧ PieceTabAt w m (m (q + 4)) t f

/-- **The pair cosets** (`AsmPairTab`) at `q`: `src t` is `[0, →t]`; `tgt d s r t` is
`[1, d, →s, →r, →t]` with the bases `s`, `r` (`VecListAt`); the tables are `PairTabAt`. -/
def AsmPairTabAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) : AsmPairTab n n' → ℕ → Prop
  | .src t, f => q + 1 < f ∧ m q = 0 ∧ PairTabAt w m (m (q + 1)) t f
  | .tgt d s r t, f => q + 4 < f ∧ m q = 1 ∧ m (q + 1) = d ∧ VecListAt w m (m (q + 2)) s f ∧
      VecListAt w m (m (q + 3)) r f ∧ PairTabAt w m (m (q + 4)) t f

/-- **A pending map of labels** (`AsmKey`) at `q`: `shift a` is `[0, →a]` (`VecAt`);
`act d basis g` is `[1, d, →basis, →g]` with the basis (`VecListAt`) and the matrix of `g`
(`IntMatTableAt`). -/
def AsmKeyAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) : AsmKey n → ℕ → Prop
  | .shift a, f => q + 1 < f ∧ m q = 0 ∧ VecAt w m (m (q + 1)) a f
  | .act d basis g, f => q + 3 < f ∧ m q = 1 ∧ m (q + 1) = d ∧ VecListAt w m (m (q + 2)) basis f ∧
      IntMatTableAt w m (m (q + 3)) g.1 f

/-- **A list of pending maps** at `q`: the length, then pointers to the maps (`AsmKeyAt`). -/
def AsmKeysAt (w : ℕ) (m : ℕ → ℕ) (q : ℕ) (ks : List (AsmKey n)) (f : ℕ) : Prop :=
  q + ks.length < f ∧ m q = ks.length ∧
    ∀ (i : ℕ) (hi : i < ks.length), AsmKeyAt w m (m (q + 1 + i)) ks[i] f

/-- **A first-order instance of Lemma 18** (`AsmTab`) at `p`: the ten cells
`[w, →basis, →gens, →Y, →Z, →P, →P', →C, →keysY, →keysZ]`: the label dimension, the label basis
(`VecListAt`), the generators (`GLListAt`), the labels (`VecListAt`), the source pieces
(`PieceTabAt`), the target pieces (`AsmTgtTabAt`), the pair cosets (`AsmPairTabAt`) and the
pending maps (`AsmKeysAt`), all below `f`. -/
def AsmTabAt (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (T : AsmTab n n') (f : ℕ) : Prop :=
  p + 9 < f ∧ m p = T.w ∧ VecListAt w m (m (p + 1)) T.basis f ∧ GLListAt w m (m (p + 2)) T.gens f ∧
    VecListAt w m (m (p + 3)) T.Y.get f ∧ VecListAt w m (m (p + 4)) T.Z.get f ∧
    PieceTabAt w m (m (p + 5)) T.P f ∧ AsmTgtTabAt w m (m (p + 6)) T.P' f ∧
    AsmPairTabAt w m (m (p + 7)) T.C f ∧ AsmKeysAt w m (m (p + 8)) T.keysY f ∧
    AsmKeysAt w m (m (p + 9)) T.keysZ f

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

/-- **Frame.** A piece below `f` stays valid when memory below `f` is unchanged. -/
theorem PieceAt.mono_mem {e k l : ℕ} {pc : Vec k × List (Vec l)} (h : PieceAt w m e pc f)
    (hm : ∀ a < f, m' a = m a) : PieceAt w m' e pc f := by
  obtain ⟨he, h₁, h₂⟩ := h
  refine ⟨he, ?_, ?_⟩
  · rw [hm e (by omega)]; exact h₁.mono_mem hm
  · rw [hm (e + 1) he]; exact h₂.mono_mem hm

/-- Raising the bound keeps a piece valid. -/
theorem PieceAt.mono {e k l f' : ℕ} {pc : Vec k × List (Vec l)} (h : PieceAt w m e pc f)
    (hf : f ≤ f') : PieceAt w m e pc f' :=
  ⟨by have := h.1; omega, RatVec.vecAt_mono h.2.1 hf, Proj.vecListAt_mono h.2.2 hf⟩

/-- **Frame.** A piece table below `f` stays valid when memory below `f` is unchanged. -/
theorem PieceTabAt.mono_mem {q k l : ℕ} {t : List (Vec k × List (Vec l))}
    (h : PieceTabAt w m q t f) (hm : ∀ a < f, m' a = m a) : PieceTabAt w m' q t f := by
  obtain ⟨hq, hl, ht⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hl], fun i hi => ?_⟩
  rw [hm (q + 1 + i) (by omega)]
  exact (ht i hi).mono_mem hm

/-- Raising the bound keeps a piece table valid. -/
theorem PieceTabAt.mono {q k l f' : ℕ} {t : List (Vec k × List (Vec l))}
    (h : PieceTabAt w m q t f) (hf : f ≤ f') : PieceTabAt w m q t f' :=
  ⟨by have := h.1; omega, h.2.1, fun i hi => (h.2.2 i hi).mono hf⟩

/-- **Frame.** A row below `f` stays valid when memory below `f` is unchanged. -/
theorem PairEntryAt.mono_mem {e k l : ℕ} {en : (Vec k × Vec l) × Option (CosetF n n')}
    (h : PairEntryAt w m e en f) (hm : ∀ a < f, m' a = m a) : PairEntryAt w m' e en f := by
  obtain ⟨he, h₁, h₂, h₃⟩ := h
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [hm e (by omega)]; exact h₁.mono_mem hm
  · rw [hm (e + 1) (by omega)]; exact h₂.mono_mem hm
  · rw [hm (e + 2) he]; exact OptCosetAt.mono_mem h₃ hm

/-- Raising the bound keeps a row valid. -/
theorem PairEntryAt.mono {e k l f' : ℕ} {en : (Vec k × Vec l) × Option (CosetF n n')}
    (h : PairEntryAt w m e en f) (hf : f ≤ f') : PairEntryAt w m e en f' :=
  ⟨by have := h.1; omega, RatVec.vecAt_mono h.2.1 hf, RatVec.vecAt_mono h.2.2.1 hf,
    OptCosetAt.mono h.2.2.2 hf⟩

/-- **Frame.** A pair table below `f` stays valid when memory below `f` is unchanged. -/
theorem PairTabAt.mono_mem {q k l : ℕ} {t : List ((Vec k × Vec l) × Option (CosetF n n'))}
    (h : PairTabAt w m q t f) (hm : ∀ a < f, m' a = m a) : PairTabAt w m' q t f := by
  obtain ⟨hq, hl, ht⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hl], fun i hi => ?_⟩
  rw [hm (q + 1 + i) (by omega)]
  exact (ht i hi).mono_mem hm

/-- Raising the bound keeps a pair table valid. -/
theorem PairTabAt.mono {q k l f' : ℕ} {t : List ((Vec k × Vec l) × Option (CosetF n n'))}
    (h : PairTabAt w m q t f) (hf : f ≤ f') : PairTabAt w m q t f' :=
  ⟨by have := h.1; omega, h.2.1, fun i hi => (h.2.2 i hi).mono hf⟩

/-- **Frame.** Target pieces below `f` stay valid when memory below `f` is unchanged. -/
theorem AsmTgtTabAt.mono_mem {q : ℕ} {t : AsmTgtTab n n'} (h : AsmTgtTabAt w m q t f)
    (hm : ∀ a < f, m' a = m a) : AsmTgtTabAt w m' q t f := by
  cases t with
  | src t =>
    obtain ⟨hq, h₀, h₁⟩ := h
    exact ⟨hq, by rw [hm q (by omega), h₀], by rw [hm (q + 1) hq]; exact h₁.mono_mem hm⟩
  | tgt d s r t =>
    obtain ⟨hq, h₀, h₁, h₂, h₃, h₄⟩ := h
    refine ⟨hq, by rw [hm q (by omega), h₀], by rw [hm (q + 1) (by omega), h₁], ?_, ?_, ?_⟩
    · rw [hm (q + 2) (by omega)]; exact h₂.mono_mem hm
    · rw [hm (q + 3) (by omega)]; exact h₃.mono_mem hm
    · rw [hm (q + 4) hq]; exact h₄.mono_mem hm

/-- Raising the bound keeps target pieces valid. -/
theorem AsmTgtTabAt.mono {q f' : ℕ} {t : AsmTgtTab n n'} (h : AsmTgtTabAt w m q t f)
    (hf : f ≤ f') : AsmTgtTabAt w m q t f' := by
  cases t with
  | src t => exact ⟨by have := h.1; omega, h.2.1, h.2.2.mono hf⟩
  | tgt d s r t =>
    exact ⟨by have := h.1; omega, h.2.1, h.2.2.1, Proj.vecListAt_mono h.2.2.2.1 hf,
      Proj.vecListAt_mono h.2.2.2.2.1 hf, h.2.2.2.2.2.mono hf⟩

/-- **Frame.** Pair cosets below `f` stay valid when memory below `f` is unchanged. -/
theorem AsmPairTabAt.mono_mem {q : ℕ} {t : AsmPairTab n n'} (h : AsmPairTabAt w m q t f)
    (hm : ∀ a < f, m' a = m a) : AsmPairTabAt w m' q t f := by
  cases t with
  | src t =>
    obtain ⟨hq, h₀, h₁⟩ := h
    exact ⟨hq, by rw [hm q (by omega), h₀], by rw [hm (q + 1) hq]; exact h₁.mono_mem hm⟩
  | tgt d s r t =>
    obtain ⟨hq, h₀, h₁, h₂, h₃, h₄⟩ := h
    refine ⟨hq, by rw [hm q (by omega), h₀], by rw [hm (q + 1) (by omega), h₁], ?_, ?_, ?_⟩
    · rw [hm (q + 2) (by omega)]; exact h₂.mono_mem hm
    · rw [hm (q + 3) (by omega)]; exact h₃.mono_mem hm
    · rw [hm (q + 4) hq]; exact h₄.mono_mem hm

/-- Raising the bound keeps pair cosets valid. -/
theorem AsmPairTabAt.mono {q f' : ℕ} {t : AsmPairTab n n'} (h : AsmPairTabAt w m q t f)
    (hf : f ≤ f') : AsmPairTabAt w m q t f' := by
  cases t with
  | src t => exact ⟨by have := h.1; omega, h.2.1, h.2.2.mono hf⟩
  | tgt d s r t =>
    exact ⟨by have := h.1; omega, h.2.1, h.2.2.1, Proj.vecListAt_mono h.2.2.2.1 hf,
      Proj.vecListAt_mono h.2.2.2.2.1 hf, h.2.2.2.2.2.mono hf⟩

/-- **Frame.** A pending map below `f` stays valid when memory below `f` is unchanged. -/
theorem AsmKeyAt.mono_mem {q : ℕ} {k : AsmKey n} (h : AsmKeyAt w m q k f)
    (hm : ∀ a < f, m' a = m a) : AsmKeyAt w m' q k f := by
  cases k with
  | shift a =>
    obtain ⟨hq, h₀, h₁⟩ := h
    exact ⟨hq, by rw [hm q (by omega), h₀], by rw [hm (q + 1) hq]; exact h₁.mono_mem hm⟩
  | act d basis g =>
    obtain ⟨hq, h₀, h₁, h₂, h₃⟩ := h
    refine ⟨hq, by rw [hm q (by omega), h₀], by rw [hm (q + 1) (by omega), h₁], ?_, ?_⟩
    · rw [hm (q + 2) (by omega)]; exact h₂.mono_mem hm
    · rw [hm (q + 3) hq]; exact h₃.mono_mem hm

/-- Raising the bound keeps a pending map valid. -/
theorem AsmKeyAt.mono {q f' : ℕ} {k : AsmKey n} (h : AsmKeyAt w m q k f) (hf : f ≤ f') :
    AsmKeyAt w m q k f' := by
  cases k with
  | shift a => exact ⟨by have := h.1; omega, h.2.1, RatVec.vecAt_mono h.2.2 hf⟩
  | act d basis g =>
    exact ⟨by have := h.1; omega, h.2.1, h.2.2.1, Proj.vecListAt_mono h.2.2.2.1 hf,
      h.2.2.2.2.mono hf⟩

/-- **Frame.** A list of pending maps below `f` stays valid when memory below `f` is
unchanged. -/
theorem AsmKeysAt.mono_mem {q : ℕ} {ks : List (AsmKey n)} (h : AsmKeysAt w m q ks f)
    (hm : ∀ a < f, m' a = m a) : AsmKeysAt w m' q ks f := by
  obtain ⟨hq, hl, hk⟩ := h
  refine ⟨hq, by rw [hm q (by omega), hl], fun i hi => ?_⟩
  rw [hm (q + 1 + i) (by omega)]
  exact (hk i hi).mono_mem hm

/-- Raising the bound keeps a list of pending maps valid. -/
theorem AsmKeysAt.mono {q f' : ℕ} {ks : List (AsmKey n)} (h : AsmKeysAt w m q ks f)
    (hf : f ≤ f') : AsmKeysAt w m q ks f' :=
  ⟨by have := h.1; omega, h.2.1, fun i hi => (h.2.2 i hi).mono hf⟩

/-- **Frame.** A first-order instance below `f` stays valid when memory below `f` is
unchanged. -/
theorem AsmTabAt.mono_mem {p : ℕ} {T : AsmTab n n'} (h : AsmTabAt w m p T f)
    (hm : ∀ a < f, m' a = m a) : AsmTabAt w m' p T f := by
  obtain ⟨hp, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  refine ⟨hp, by rw [hm p (by omega), h₀], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm (p + 1) (by omega)]; exact h₁.mono_mem hm
  · rw [hm (p + 2) (by omega)]; exact h₂.mono_mem hm
  · rw [hm (p + 3) (by omega)]; exact h₃.mono_mem hm
  · rw [hm (p + 4) (by omega)]; exact h₄.mono_mem hm
  · rw [hm (p + 5) (by omega)]; exact h₅.mono_mem hm
  · rw [hm (p + 6) (by omega)]; exact h₆.mono_mem hm
  · rw [hm (p + 7) (by omega)]; exact h₇.mono_mem hm
  · rw [hm (p + 8) (by omega)]; exact h₈.mono_mem hm
  · rw [hm (p + 9) hp]; exact h₉.mono_mem hm

/-- Raising the bound keeps a first-order instance valid. -/
theorem AsmTabAt.mono {p f' : ℕ} {T : AsmTab n n'} (h : AsmTabAt w m p T f) (hf : f ≤ f') :
    AsmTabAt w m p T f' := by
  obtain ⟨hp, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  exact ⟨by omega, h₀, Proj.vecListAt_mono h₁ hf, h₂.mono hf, Proj.vecListAt_mono h₃ hf,
    Proj.vecListAt_mono h₄ hf, h₅.mono hf, h₆.mono hf, h₇.mono hf, h₈.mono hf, h₉.mono hf⟩

end AsmRep

/-- First-order instances of Lemma 18 as a `MemRep`. -/
def asmTabRep : MemRep (AsmTab n n') :=
  ⟨AsmTabAt, AsmTabAt.mono_mem, AsmTabAt.mono⟩

/-! ### The contract of the assembly (Lemma 18) -/

/-- **Word-RAM code for the first-order assembly** `assemblyTabF BS PF MO HO fuel G G' T`
(Lemma 18 on a first-order instance, `Algorithm/AssemblyTab.lean`; to be implemented with its own
explicit stack), as a parameter with a contract in the shape of the cited contracts of
`WordRAM/OracleContracts.lean`: from pointers to the Gram matrices `G`, `G'` (`MatAt`, positive
definite), to the instance `T` (`AsmTabAt`) and the fuel in `pk`, all below the frontier `f`, it
writes the answer `assemblyTabF BS PF MO HO fuel G G' T` (`OptCosetAt`) and puts its address in
`res`, within `time w G G' fuel T` instructions; `beta` and `half` are preserved. The contract
covers every instance (no validity of `T` is assumed), the time may depend arbitrarily on the
inputs, and the answer may share data below `f`. The program `code` is independent of the
instance. -/
structure AssemblyCode (BS : BalancedSplit) (PF : PointFilter) (MO : MembershipOracle)
    (HO : HermiteOracle) where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to `G`. -/
  pg : Fin r
  /-- Input: a pointer to `G'`. -/
  pg' : Fin r
  /-- Input: a pointer to the instance `T`. -/
  pt : Fin r
  /-- Input: the fuel. -/
  pk : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the answer (`OptCosetAt`). -/
  res : Fin r
  /-- The register roles are distinct. -/
  roles_nodup : [pg, pg', pt, pk, beta, half, frontier, res].Nodup
  /-- The instruction bound. -/
  time : ℕ → {n n' : ℕ} → Matrix (Fin n) (Fin n) ℚ → Matrix (Fin n') (Fin n') ℚ → ℕ →
    AsmTab n n' → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data r) {n n' f fuel : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {T : AsmTab n n'}, 2 ≤ w → x.regs beta = radix w →
    x.regs half = w / 2 → x.regs frontier = f → G.PosDef → G'.PosDef →
    MatAt w x.mem (x.regs pg) G f → MatAt w x.mem (x.regs pg') G' f →
    AsmTabAt w x.mem (x.regs pt) T f → x.regs pk = fuel → Fits w (f + time w G G' fuel T) →
    CitedRun w code x frontier [beta, half] f (time w G G' fuel T)
      fun y => OptCosetAt w y.mem (y.regs res) (assemblyTabF BS PF MO HO fuel G G' T)
        (y.regs frontier)

namespace AssemblyCode

variable {BS : BalancedSplit} {PF : PointFilter} {MO : MembershipOracle} {HO : HermiteOracle}

/-- The register roles of an assembly code are distinct. -/
theorem roles_ne (A : AssemblyCode BS PF MO HO) :
    A.pg ≠ A.pg' ∧ A.pg ≠ A.pt ∧ A.pg ≠ A.pk ∧ A.pg ≠ A.beta ∧ A.pg ≠ A.half ∧
    A.pg ≠ A.frontier ∧ A.pg ≠ A.res ∧ A.pg' ≠ A.pt ∧ A.pg' ≠ A.pk ∧ A.pg' ≠ A.beta ∧
    A.pg' ≠ A.half ∧ A.pg' ≠ A.frontier ∧ A.pg' ≠ A.res ∧ A.pt ≠ A.pk ∧ A.pt ≠ A.beta ∧
    A.pt ≠ A.half ∧ A.pt ≠ A.frontier ∧ A.pt ≠ A.res ∧ A.pk ≠ A.beta ∧ A.pk ≠ A.half ∧
    A.pk ≠ A.frontier ∧ A.pk ≠ A.res ∧ A.beta ≠ A.half ∧ A.beta ≠ A.frontier ∧
    A.beta ≠ A.res ∧ A.half ≠ A.frontier ∧ A.half ≠ A.res ∧ A.frontier ≠ A.res := by
  have h := A.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

/-- `AssemblyCode.exec` for the program run on the registers chosen by an injective `g`. -/
theorem exec_rename (A : AssemblyCode BS PF MO HO) {r' : ℕ} {g : Fin A.r → Fin r'}
    (hg : g.Injective) {w : ℕ} (x : Data r') {f fuel : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {T : AsmTab n n'} (hw : 2 ≤ w)
    (hbeta : x.regs (g A.beta) = radix w) (hhalf : x.regs (g A.half) = w / 2)
    (hf : x.regs (g A.frontier) = f) (hG : G.PosDef) (hG' : G'.PosDef)
    (hpg : MatAt w x.mem (x.regs (g A.pg)) G f) (hpg' : MatAt w x.mem (x.regs (g A.pg')) G' f)
    (hpt : AsmTabAt w x.mem (x.regs (g A.pt)) T f) (hpk : x.regs (g A.pk) = fuel)
    (hfit : Fits w (f + A.time w G G' fuel T)) :
    CitedRunIn g w A.code x A.frontier [A.beta, A.half] f (A.time w G G' fuel T)
      fun y => OptCosetAt w y.mem (y.regs A.res) (assemblyTabF BS PF MO HO fuel G G' T)
        (y.regs A.frontier) :=
  (A.exec (x.comap g) hw hbeta hhalf hf hG hG' hpg hpg' hpt hpk hfit).rename hg

end AssemblyCode

/-! ### What Step 4 needs of the shared representations -/

/-- **What Step 4 needs of the shared representations** `R`: the environment holds `G` and `G'`
(`LatticeCoW.EnvAt`); answers are optional cosets (`OptCosetAt`), read and written; and the
requests it issues, written in the request format of `LatticeCoW` (`[0, →B, →B']` with independent
bases for the label lattice request, `[1, D, →Y, →ρ, →Y', →ρ']` for a fiber comparison), are
requests. `LatticeCoW.coRep G G'` meets it (`compat_coRep`). -/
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

/-- The shared representations `LatticeCoW.coRep G G'` meet the requirements of Step 4. -/
theorem compat_coRep (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ) :
    Compat (LatticeCoW.coRep G G') G G' where
  env h := h
  ans h := h
  ans_mk h := h
  req h := h

/-! ### Level F: labels, fibers and label pairs in the order of the word RAM -/

section LevelF

/-- The entries `L[i]`, `i < k`, that do not occur later in `L`, in order: a forward pass of
`List.dedup` (`dedupUpTo_length`). -/
def dedupUpTo {α : Type*} [DecidableEq α] (L : List α) : ℕ → List α
  | 0 => []
  | k + 1 => dedupUpTo L k ++
      (match L[k]? with
        | some a => if a ∈ L.drop (k + 1) then [] else [a]
        | none => [])

/-- One more index of `dedupUpTo`. -/
theorem dedupUpTo_succ {α : Type*} [DecidableEq α] (L : List α) {k : ℕ} (hk : k < L.length) :
    dedupUpTo L (k + 1) = dedupUpTo L k ++ (if L[k] ∈ L.drop (k + 1) then [] else [L[k]]) := by
  rw [dedupUpTo, List.getElem?_eq_getElem hk]

private theorem dedupUpTo_cons {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    ∀ k, k ≤ l.length →
      dedupUpTo (a :: l) (k + 1) = (if a ∈ l then [] else [a]) ++ dedupUpTo l k
  | 0, _ => by
    simp [dedupUpTo]
  | k + 1, hk => by
    rw [dedupUpTo, dedupUpTo_cons a l k (by omega), dedupUpTo, List.append_assoc]
    rfl

/-- **The forward pass computes `List.dedup`.** -/
theorem dedupUpTo_length {α : Type*} [DecidableEq α] : ∀ L : List α, dedupUpTo L L.length = L.dedup
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, dedupUpTo_cons a l l.length le_rfl, dedupUpTo_length l]
    by_cases ha : a ∈ l
    · rw [ite_eq_left ha, List.dedup_cons_of_mem ha, List.nil_append]
    · rw [ite_eq_right ha, List.dedup_cons_of_notMem ha, List.singleton_append]

/-- `dedupUpTo` has at most `k` entries. -/
theorem length_dedupUpTo_le {α : Type*} [DecidableEq α] (L : List α) :
    ∀ k, (dedupUpTo L k).length ≤ k
  | 0 => le_rfl
  | k + 1 => by
    rw [dedupUpTo, List.length_append]
    have := length_dedupUpTo_le L k
    split
    · split_ifs <;> simp <;> omega
    · simp; omega

/-- Membership in a suffix by indices. -/
theorem mem_drop_iff_getElem {α : Type*} {L : List α} {a : α} {k : ℕ} :
    a ∈ L.drop (k + 1) ↔ ∃ j, ∃ hj : j < L.length, k < j ∧ L[j] = a := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.length_drop] at hi
    exact ⟨k + 1 + i, by omega, by omega, by rw [List.getElem_drop]⟩
  · rintro ⟨j, hj, hkj, rfl⟩
    refine ⟨j - (k + 1), by rw [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    congr 1
    omega

/-- The entries of `X` whose key (the entry of `K` at the same index) is `v`, in order. -/
def keyFilter {α β : Type*} [DecidableEq β] (X : List α) (K : List β) (v : β) : List α :=
  ((X.zip K).filter fun p => decide (p.2 = v)).map Prod.fst

/-- One more index of `keyFilter` on prefixes. -/
theorem keyFilter_take_succ {α β : Type*} [DecidableEq β] {X : List α} {K : List β} (v : β)
    {j : ℕ} (hj : j < X.length) (hjK : j < K.length) :
    keyFilter (X.take (j + 1)) (K.take (j + 1)) v =
      keyFilter (X.take j) (K.take j) v ++ (if K[j] = v then [X[j]] else []) := by
  unfold keyFilter
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hjK, Option.toList_some, Option.toList_some,
    List.zip_append (by rw [List.length_take, List.length_take]; omega), List.filter_append,
    List.map_append]
  congr 1
  by_cases h : K[j] = v
  · simp [h]
  · simp [h]

/-- The empty prefix. -/
theorem keyFilter_take_zero {α β : Type*} [DecidableEq β] (X : List α) (K : List β) (v : β) :
    keyFilter (X.take 0) (K.take 0) v = [] := by
  simp [keyFilter]

/-- `keyFilter` with the keys of a map is a filter. -/
theorem keyFilter_map {α β : Type*} [DecidableEq β] (X : List α) (g : α → β) (v : β) :
    keyFilter X (X.map g) v = X.filter fun x => decide (g x = v) := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    unfold keyFilter at ih ⊢
    rw [List.map_cons, List.zip_cons_cons, List.filter_cons, List.filter_cons]
    by_cases h : g x = v
    · simp only [h, decide_true, ite_true, List.map_cons, ih]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, ih]

/-- **The fibers from the projections**: `F_y` is the `keyFilter` of `X` by the list of the
projections `π_E x`. -/
theorem fiberF_eq_keyFilter (G : Matrix (Fin n) (Fin n) ℚ) (Eb X : List (Vec n)) (y : Vec n) :
    fiberF G Eb X y = keyFilter X (X.map (projF G Eb)) y := by
  rw [keyFilter_map]
  rfl

/-- **The labels are a dedup of the projections**. -/
theorem labelsF_eq_dedupUpTo (G : Matrix (Fin n) (Fin n) ℚ) (Eb X : List (Vec n)) :
    labelsF G Eb X = dedupUpTo (X.map (projF G Eb)) X.length := by
  rw [labelsF, ← dedupUpTo_length, List.length_map]

/-- **A fiber over a label is nonempty.** -/
theorem fiberF_ne_nil {G : Matrix (Fin n) (Fin n) ℚ} {Eb X : List (Vec n)} {y : Vec n}
    (hy : y ∈ labelsF G Eb X) : fiberF G Eb X y ≠ [] := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hy)
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true rfl⟩)

/-- The piece table of one side: each label with its fiber (the source pieces of `step4Tab`). -/
abbrev pieceTab (G : Matrix (Fin n) (Fin n) ℚ) (Eb X : List (Vec n)) :
    List (Vec n × List (Vec n)) :=
  (labelsF G Eb X).map fun y => (y, fiberF G Eb X y)

/-- The pairs `(y, y')` of two lists in the order of `step4TableF`. -/
abbrev pairsOf {α β : Type*} (Y : List α) (Y' : List β) : List (α × β) :=
  Y.flatMap fun y => Y'.map fun y' => (y, y')

/-- The number of pairs. -/
theorem length_pairsOf {α β : Type*} (Y : List α) (Y' : List β) :
    (pairsOf Y Y').length = Y.length * Y'.length := by
  induction Y with
  | nil => simp
  | cons y Y ih =>
    simp only [pairsOf, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons] at ih ⊢
    rw [ih]
    ring

/-- **The pair of index `i |Y'| + j`** is `(Y[i], Y'[j])`. -/
theorem getElem_pairsOf {α β : Type*} (Y : List α) (Y' : List β) :
    ∀ {i j : ℕ} (hi : i < Y.length) (hj : j < Y'.length),
      ∃ h : i * Y'.length + j < (pairsOf Y Y').length,
        (pairsOf Y Y')[i * Y'.length + j] = (Y[i], Y'[j]) := by
  induction Y with
  | nil => intro i j hi; exact absurd hi (Nat.not_lt_zero _)
  | cons y Y ih =>
    intro i j hi hj
    have hlen : (pairsOf (y :: Y) Y').length = Y'.length + (pairsOf Y Y').length := by
      simp [pairsOf, List.flatMap_cons, List.length_append, List.length_map]
    rcases i with _ | i
    · refine ⟨by rw [hlen]; omega, ?_⟩
      simp only [Nat.zero_mul, Nat.zero_add, pairsOf, List.flatMap_cons]
      rw [List.getElem_append_left (by rw [List.length_map]; exact hj), List.getElem_map]
      rfl
    · obtain ⟨h₁, h₂⟩ := ih (i := i) (j := j) (by simp at hi; omega) hj
      have e : (i + 1) * Y'.length + j = Y'.length + (i * Y'.length + j) := by ring
      refine ⟨by rw [hlen, e]; omega, ?_⟩
      have hl : (Y'.map fun y' => (y, y')).length ≤ (i + 1) * Y'.length + j := by
        rw [List.length_map, e]; omega
      simp only [pairsOf, List.flatMap_cons] at h₂ ⊢
      rw [List.getElem_append_right hl]
      simp only [List.length_map, List.getElem_cons_succ]
      have e' : (i + 1) * Y'.length + j - Y'.length = i * Y'.length + j := by rw [e]; omega
      simp only [e']
      exact h₂

/-- **The suffix of the pairs at the index `i |Y'| + j`** starts with `(Y[i], Y'[j])`. -/
theorem drop_pairsOf {α β : Type*} (Y : List α) (Y' : List β) {i j : ℕ} (hi : i < Y.length)
    (hj : j < Y'.length) :
    (pairsOf Y Y').drop (i * Y'.length + j) =
      (Y[i], Y'[j]) :: (pairsOf Y Y').drop (i * Y'.length + j + 1) := by
  obtain ⟨h₁, h₂⟩ := getElem_pairsOf Y Y' hi hj
  rw [List.drop_eq_getElem_cons h₁, h₂]

/-- **No pair is left** from an index at least `|Y| · |Y'|`. -/
theorem drop_pairsOf_eq_nil {α β : Type*} (Y : List α) (Y' : List β) {k : ℕ}
    (hk : Y.length * Y'.length ≤ k) : (pairsOf Y Y').drop k = [] := by
  rw [List.drop_eq_nil_iff, length_pairsOf]
  exact hk

/-- The label pairs of a frame are `pairsOf` of its labels. -/
theorem step4CoPairs_eq (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') :
    step4CoPairs G G' fr = pairsOf (labelsF G fr.Eb fr.X) (labelsF G' fr.Eb' fr.X') :=
  rfl

/-- **The tests of `R_D` at a pair** are `rDTest` of its two fibers. -/
theorem step4CoTest_eq_rDTest (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)
    (fr : Step4CoFrame n n') (p : Vec n × Vec n') :
    step4CoTest G G' fr p =
      BaseCosetsW.rDTest G G' (fiberF G fr.Eb fr.X p.1) (fiberF G' fr.Eb' fr.X' p.2) :=
  rfl

/-- **The squared radius read off a nonempty centered fiber** is the form at its first point. -/
theorem headRho2F_centeredF {G : Matrix (Fin n) (Fin n) ℚ} {F : List (Vec n)} (hF : F ≠ []) :
    ∃ h : 0 < (centeredF G F).length,
      headRho2F G (centeredF G F) = form G (centeredF G F)[0] (centeredF G F)[0] := by
  obtain ⟨x, F, rfl⟩ := List.exists_cons_of_ne_nil hF
  refine ⟨by simp [centeredF], ?_⟩
  simp [headRho2F, centeredF]

end LevelF

/-! ### The frame, the table and the states -/

section States

/-- **The frame of a Step 4 call** at `p`: the block `D` in the cell `p` and pointers to the
labels `Y = labelsF G Eb X`, `Y'` (`VecListAt`), the piece tables `pieceTab G Eb X`,
`pieceTab G' Eb' X'` (`PieceTabAt`) and the integral basis `spanBasis HO X` (`VecListAt`) in the
cells `p + 1, …, p + 5`, all below `f`. -/
def FrameAt (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (m : ℕ → ℕ) (p : ℕ) (fr : Step4CoFrame n n')
    (f : ℕ) : Prop :=
  p + 5 < f ∧ m p = fr.D ∧ VecListAt w m (m (p + 1)) (labelsF G fr.Eb fr.X).get f ∧
    VecListAt w m (m (p + 2)) (labelsF G' fr.Eb' fr.X').get f ∧
    PieceTabAt w m (m (p + 3)) (pieceTab G fr.Eb fr.X) f ∧
    PieceTabAt w m (m (p + 4)) (pieceTab G' fr.Eb' fr.X') f ∧
    VecListAt w m (m (p + 5)) (spanBasis HO fr.X).get f

/-- **The rows stored so far** (most recent first) as a chain at `p`: for `e :: es`, the node
`[→e, →rest]` at `p` with the row `e` (`PairEntryAt`); the empty table is any address (the number
of rows is kept separately, as for `DichotomyW.ChainAt`). -/
def TblAt (w : ℕ) (m : ℕ → ℕ) : ℕ → Step4CoTable n n' → ℕ → Prop
  | _, [], _ => True
  | p, e :: es, f => p + 1 < f ∧ PairEntryAt w m (m p) e f ∧ TblAt w m (m (p + 1)) es f

/-- **A suspended Step 4** at `p`: `label fr` is `[0, →fr]`; `fiber fr C tbl q rest` is
`[1, →fr, →C, →tbl, |tbl|, i, j, →o, →o']` with the frame, the label coset `C` (`CosetAt`), the rows
(`TblAt`), indices `i < |Y|`, `j < |Y'|` such that `q :: rest` is the suffix of the label pairs
from the index `i |Y'| + j`, and the centers `o`, `o'` of the fibers of `q` (`VecAt`). All below
`f`. -/
def StateAt (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) (w : ℕ) (m : ℕ → ℕ) (p : ℕ) :
    Step4CoState n n' → ℕ → Prop
  | .label fr, f => p + 1 < f ∧ m p = 0 ∧ FrameAt HO G G' w m (m (p + 1)) fr f
  | .fiber fr C tbl q rest, f => p + 8 < f ∧ m p = 1 ∧ FrameAt HO G G' w m (m (p + 1)) fr f ∧
      CosetAt w m (m (p + 2)) C f ∧ TblAt w m (m (p + 3)) tbl f ∧ m (p + 4) = tbl.length ∧
      m (p + 5) < (labelsF G fr.Eb fr.X).length ∧ m (p + 6) < (labelsF G' fr.Eb' fr.X').length ∧
      q :: rest = (step4CoPairs G G' fr).drop
        (m (p + 5) * (labelsF G' fr.Eb' fr.X').length + m (p + 6)) ∧
      VecAt w m (m (p + 7)) (centerF G (fiberF G fr.Eb fr.X q.1)) f ∧
      VecAt w m (m (p + 8)) (centerF G' (fiberF G' fr.Eb' fr.X' q.2)) f

variable {w : ℕ} {m m' : ℕ → ℕ} {f : ℕ}

/-- **Frame.** A frame record below `f` stays valid when memory below `f` is unchanged. -/
theorem FrameAt.mono_mem {HO : HermiteOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {p : ℕ} {fr : Step4CoFrame n n'}
    (h : FrameAt HO G G' w m p fr f) (hm : ∀ a < f, m' a = m a) : FrameAt HO G G' w m' p fr f := by
  obtain ⟨hp, h₀, h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨hp, by rw [hm p (by omega), h₀], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm (p + 1) (by omega)]; exact h₁.mono_mem hm
  · rw [hm (p + 2) (by omega)]; exact h₂.mono_mem hm
  · rw [hm (p + 3) (by omega)]; exact h₃.mono_mem hm
  · rw [hm (p + 4) (by omega)]; exact h₄.mono_mem hm
  · rw [hm (p + 5) hp]; exact h₅.mono_mem hm

/-- Raising the bound keeps a frame record valid. -/
theorem FrameAt.mono {HO : HermiteOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {p f' : ℕ} {fr : Step4CoFrame n n'}
    (h : FrameAt HO G G' w m p fr f) (hf : f ≤ f') : FrameAt HO G G' w m p fr f' := by
  obtain ⟨hp, h₀, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨by omega, h₀, Proj.vecListAt_mono h₁ hf, Proj.vecListAt_mono h₂ hf, h₃.mono hf,
    h₄.mono hf, Proj.vecListAt_mono h₅ hf⟩

/-- **Frame.** A table chain below `f` stays valid when memory below `f` is unchanged. -/
theorem TblAt.mono_mem (hm : ∀ a < f, m' a = m a) :
    ∀ {p : ℕ} {tbl : Step4CoTable n n'}, TblAt w m p tbl f → TblAt w m' p tbl f
  | _, [], h => h
  | p, _ :: _, h => by
    obtain ⟨hp, he, hes⟩ := h
    refine ⟨hp, by rw [hm p (by omega)]; exact he.mono_mem hm, ?_⟩
    rw [hm (p + 1) hp]
    exact TblAt.mono_mem hm hes

/-- Raising the bound keeps a table chain valid. -/
theorem TblAt.mono {f' : ℕ} (hf : f ≤ f') :
    ∀ {p : ℕ} {tbl : Step4CoTable n n'}, TblAt w m p tbl f → TblAt w m p tbl f'
  | _, [], h => h
  | _, _ :: _, h => ⟨by have := h.1; omega, h.2.1.mono hf, TblAt.mono hf h.2.2⟩

/-- **Frame.** A suspended Step 4 below `f` stays valid when memory below `f` is unchanged. -/
theorem StateAt.mono_mem {HO : HermiteOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {p : ℕ} {s : Step4CoState n n'}
    (h : StateAt HO G G' w m p s f) (hm : ∀ a < f, m' a = m a) : StateAt HO G G' w m' p s f := by
  cases s with
  | label fr =>
    obtain ⟨hp, h₀, h₁⟩ := h
    exact ⟨hp, by rw [hm p (by omega), h₀], by rw [hm (p + 1) hp]; exact h₁.mono_mem hm⟩
  | fiber fr C tbl q rest =>
    obtain ⟨hp, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
    have e₅ := hm (p + 5) (by omega)
    have e₆ := hm (p + 6) (by omega)
    refine ⟨hp, by rw [hm p (by omega), h₀], ?_, ?_, ?_, by rw [hm (p + 4) (by omega), h₄],
      by rw [e₅]; exact h₅, by rw [e₆]; exact h₆, by rw [e₅, e₆]; exact h₇, ?_, ?_⟩
    · rw [hm (p + 1) (by omega)]; exact h₁.mono_mem hm
    · rw [hm (p + 2) (by omega)]; exact h₂.mono_mem hm
    · rw [hm (p + 3) (by omega)]; exact TblAt.mono_mem hm h₃
    · rw [hm (p + 7) (by omega)]; exact h₈.mono_mem hm
    · rw [hm (p + 8) hp]; exact h₉.mono_mem hm

/-- Raising the bound keeps a suspended Step 4 valid. -/
theorem StateAt.mono {HO : HermiteOracle} {G : Matrix (Fin n) (Fin n) ℚ}
    {G' : Matrix (Fin n') (Fin n') ℚ} {p f' : ℕ} {s : Step4CoState n n'}
    (h : StateAt HO G G' w m p s f) (hf : f ≤ f') : StateAt HO G G' w m p s f' := by
  cases s with
  | label fr => exact ⟨by have := h.1; omega, h.2.1, h.2.2.mono hf⟩
  | fiber fr C tbl q rest =>
    obtain ⟨hp, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
    exact ⟨by omega, h₀, h₁.mono hf, h₂.mono hf, TblAt.mono hf h₃, h₄, h₅, h₆, h₇,
      RatVec.vecAt_mono h₈ hf, RatVec.vecAt_mono h₉ hf⟩

/-- The row pointers of a table chain, oldest first: `tblPtr m p tbl e` points to the row
`tbl.reverse[e]` (`pairEntryAt_tblPtr`). -/
def tblPtr {α : Type*} (m : ℕ → ℕ) : ℕ → List α → ℕ → ℕ
  | _, [], _ => 0
  | p, _ :: es, e => if e = es.length then m p else tblPtr m (m (p + 1)) es e

/-- A chain depends only on its values below its length. -/
theorem chainAt_congr {F : ℕ} {v v' : ℕ → ℕ} :
    ∀ {k h : ℕ}, DichotomyW.ChainAt m k h v F → (∀ e < k, v e = v' e) →
      DichotomyW.ChainAt m k h v' F
  | 0, _, _, _ => trivial
  | k + 1, _, hc, hv =>
    ⟨hc.1, by rw [hc.2.1, hv k (by omega)], chainAt_congr hc.2.2 fun e he => hv e (by omega)⟩

/-- **A table chain is a chain** (`DichotomyW.ChainAt`) of its row pointers. -/
theorem chainAt_of_tblAt :
    ∀ {p : ℕ} {tbl : Step4CoTable n n'}, TblAt w m p tbl f →
      DichotomyW.ChainAt m tbl.length p (tblPtr m p tbl) f
  | _, [], _ => trivial
  | p, e :: es, h => by
    obtain ⟨hp, -, hes⟩ := h
    refine ⟨hp, by rw [tblPtr, ite_eq_left rfl], ?_⟩
    refine chainAt_congr (chainAt_of_tblAt hes) fun e' he' => ?_
    rw [tblPtr, ite_eq_right (Nat.ne_of_lt he')]

/-- **The row pointers of a table chain** point to the rows of the reversed table. -/
theorem pairEntryAt_tblPtr :
    ∀ {p : ℕ} {tbl : Step4CoTable n n'}, TblAt w m p tbl f →
      ∀ (e : ℕ) (he : e < tbl.reverse.length), PairEntryAt w m (tblPtr m p tbl e) tbl.reverse[e] f
  | _, [], _, e, he => absurd he (by simp)
  | p, x :: es, h, e, he => by
    obtain ⟨hp, hx, hes⟩ := h
    rw [List.length_reverse, List.length_cons] at he
    by_cases hee : e = es.length
    · subst hee
      have hr : (x :: es).reverse[es.length]'(by simp) = x := by
        rw [List.getElem_reverse]
        simp
      rw [hr, tblPtr, ite_eq_left rfl]
      exact hx
    · have hlt : e < es.length := by omega
      have hr : (x :: es).reverse[e]'(by simp; omega) = es.reverse[e]'(by simp; omega) := by
        simp only [List.reverse_cons]
        rw [List.getElem_append_left (by simp; omega)]
      rw [hr, tblPtr, ite_eq_right hee]
      exact pairEntryAt_tblPtr hes e (by simp; omega)

end States

/-- The arguments `(D, X, X', W, W')` of Step 4 (`ShellCoW.Step4ArgAt`) as a `MemRep`. -/
def argRep : MemRep (Machine.Step4Args n n') :=
  ⟨ShellCoW.Step4ArgAt, ShellCoW.Step4ArgAt.mono_mem, ShellCoW.Step4ArgAt.mono⟩

/-- The suspended states of Step 4 as a `MemRep`. -/
def stateRep (HO : HermiteOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (G' : Matrix (Fin n') (Fin n') ℚ) : MemRep (Step4CoState n n') :=
  ⟨StateAt HO G G', StateAt.mono_mem, StateAt.mono⟩


/-! ### The projections of a list: `ProjFListW` -/

namespace ProjFListW

open SectionsW RatVec

/-- The Gram matrix of `ProjW` (bank register `ProjW.pg`). -/
abbrev pPg : Fin 170 := 127
/-- The list of vectors of `ProjW` (bank register `ProjW.pv`). -/
abbrev pPv : Fin 170 := 128
/-- The vector of `ProjW` (bank register `ProjW.px`). -/
abbrev pPx : Fin 170 := 129
/-- The radix of `ProjW` (bank register `ProjW.beta`). -/
abbrev pBeta : Fin 170 := 130
/-- The half width of `ProjW` (bank register `ProjW.half`). -/
abbrev pHalf : Fin 170 := 131
/-- The frontier of `ProjW` (bank register `ProjW.frontier`). -/
abbrev pFrontier : Fin 170 := 132
/-- The result of `ProjW` (bank register `ProjW.res`). -/
abbrev pRes : Fin 170 := 133
/-- Address of the Gram matrix `G` (preserved). -/
abbrev pg : Fin 170 := 155
/-- Address of the list `B` (preserved). -/
abbrev pb : Fin 170 := 156
/-- Address of the list `W` (preserved). -/
abbrev pw : Fin 170 := 157
/-- The radix (preserved). -/
abbrev beta : Fin 170 := 158
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 170 := 159
/-- The frontier. -/
abbrev frontier : Fin 170 := 160
/-- The result: the address of the list of projections, the initial frontier. -/
abbrev res : Fin 170 := 161
/-- Constant one. -/
abbrev one : Fin 170 := 162
/-- Constant two. -/
abbrev two : Fin 170 := 163
/-- The number `k` of vectors of `B`. -/
abbrev cnt : Fin 170 := 164
/-- The dimension `n`. -/
abbrev dim : Fin 170 := 165
/-- The index `i` of the vector projected. -/
abbrev idx : Fin 170 := 166
/-- Scratch. -/
abbrev t : Fin 170 := 167
/-- Scratch. -/
abbrev s : Fin 170 := 168

/-- The vector `i`: the projection `projF G W B[i]` (`ProjW`), whose address goes into the
cell `f + 2 + i` of the list. -/
def body : Code .standard 170 := ram[
  t ← pb + two; t ← t + idx; t ← *t;
  pPg ← pg; pPv ← pw; pPx ← t; pBeta ← beta; pHalf ← half; pFrontier ← frontier;
  ⟪ProjW.program.rename (natBank (by norm_num))⟫;
  t ← pRes; s ← res + two; s ← s + idx; *s ← t; frontier ← pFrontier; idx ← idx + one ]

/-- **The projections `π_W B[i]`** (`projF`): the header `k, n` and `k` pointer cells of the list at the
frontier `f`, then `body` for `i = 0, …, k - 1`. -/
def program : Code .standard 170 := ram[
  one ← #1; two ← #2; cnt ← *pb; dim ← *pg;
  res ← frontier; *res ← cnt; t ← res + one; *t ← dim;
  t ← res + two; frontier ← t + cnt; idx ← #0;
  while idx < cnt do [ ⟪body⟫ ] ]

/-- The instruction bound, for dimension `n`, `k` vectors in `B`, `r` vectors in `W` and entries of
at most `β` bits and `ℓ` digits. -/
def time (n k r β ℓ : ℕ) : ℕ := k * (ProjW.time n r β ℓ + 17) + 13

/-- The cells allocated at the frontier: the list and `k` projections. -/
def alloc (n k r β ℓ : ℕ) : ℕ := k + 2 + k * ProjW.alloc n r β ℓ

/-- The invariant of the loop after `e` vectors, for the initial data `x`, the initial frontier `f`
and the cells `A` allocated by a projection. -/
def Inv (w : ℕ) (x : Data 170) {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (B W : List (Vec n))
    (f A e : ℕ) (y : Data 170) : Prop :=
  y.regs pg = x.regs pg ∧ y.regs pb = x.regs pb ∧ y.regs pw = x.regs pw ∧
    y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ y.regs cnt = B.length ∧
    f + 2 + B.length ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + B.length + e * A ∧
    y.mem f = B.length ∧ y.mem (f + 1) = n ∧
    (∀ (e' : ℕ) (he' : e' < B.length), e' < e →
      HNFOut.VecAbove w y.mem (y.mem (f + 2 + e')) (projF G W (B.get ⟨e', he'⟩))
        (f + 2 + B.length) (y.regs frontier)) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- **One vector.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 170) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)} {f β ℓ : ℕ}
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpb : VecListAt w x.mem (x.regs pb) B.get f)
    (hpw : VecListAt w x.mem (x.regs pw) W.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hBb : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ β) (hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hWb : ∀ v ∈ W, ∀ i, ratBits (v i) ≤ β) (hWd : ∀ v ∈ W, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n B.length W.length β ℓ)) (y : Data 170)
    (hy : Inv w x G B W f (ProjW.alloc n W.length β ℓ) (y.regs idx) y)
    (hlt : y.regs idx < B.length) :
    ∃ z, ExecWithin w body y z (ProjW.time n W.length β ℓ + 15) ∧
      Inv w x G B W f (ProjW.alloc n W.length β ℓ) (y.regs idx + 1) z ∧
      z.regs idx = y.regs idx + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs idx = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨g_pg, g_pb, g_pw, g_beta, g_half, g_res, g_one, g_two, g_cnt, hF0, hF, hk0, hk1, hent,
    hmem⟩ := hy
  obtain ⟨F, hFr⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFr] at hF0 hF hent
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨pW, hpW⟩ : ∃ p, x.regs pw = p := ⟨_, rfl⟩
  rw [hpG] at hpg g_pg
  rw [hpB] at hpb g_pb
  rw [hpW] at hpw g_pw
  have hal : alloc n B.length W.length β ℓ =
      B.length + 2 + B.length * ProjW.alloc n W.length β ℓ := rfl
  have heA : (e + 1) * ProjW.alloc n W.length β ℓ ≤
      B.length * ProjW.alloc n W.length β ℓ := Nat.mul_le_mul_right _ hlt
  have hsA : (e + 1) * ProjW.alloc n W.length β ℓ =
      e * ProjW.alloc n W.length β ℓ + ProjW.alloc n W.length β ℓ := Nat.succ_mul _ _
  have hpbk : pB + 1 + B.length < f := hpb.1
  -- the operands
  have hG' : MatAt w y.mem pG G F := matAt_mono (hpg.mono_mem hmem) (by omega)
  have hW' : VecListAt w y.mem pW W.get F := Proj.vecListAt_mono (hpw.mono_mem hmem) (by omega)
  have hBe : VecAt w y.mem (y.mem (pB + 2 + e)) (B.get ⟨e, hlt⟩) F :=
    vecAt_mono ((hpb.mono_mem hmem).2.2.2 ⟨e, hlt⟩) (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have hfp2 : Fits w (pB + 2) := hfit.of_le (by omega)
  have hfpe : Fits w (pB + 2 + e) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_pb, g_two, he, g_pg, g_pw, g_beta, g_half, hFr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have g₁ : ∀ r' : Fin 170, 155 ≤ r'.val → r' ≠ t → x₁.regs r' = y.regs r' := by
    intro r' hr' h₁
    have n₁ : r' ≠ pPg := fin_ne_of_lt hr' (by decide)
    have n₂ : r' ≠ pPv := fin_ne_of_lt hr' (by decide)
    have n₃ : r' ≠ pPx := fin_ne_of_lt hr' (by decide)
    have n₄ : r' ≠ pBeta := fin_ne_of_lt hr' (by decide)
    have n₅ : r' ≠ pHalf := fin_ne_of_lt hr' (by decide)
    have n₆ : r' ≠ pFrontier := fin_ne_of_lt hr' (by decide)
    subst hx₁; wram_simp
  wram_call (ProjW.exec hw (x₁.comap (natBank (k := 143) (n := 170) (by norm_num)))
    (G := G) (V := W) (u := B.get ⟨e, hlt⟩) (f := F) (β := β) (ℓ := ℓ)
    (by show x₁.regs pBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs pHalf = w / 2; subst hx₁; wram_simp)
    (by show x₁.regs pFrontier = F; subst hx₁; wram_simp)
    (by show MatAt w x₁.mem (x₁.regs pPg) G F
        rw [show x₁.regs pPg = pG by subst hx₁; wram_simp, em₁]; exact hG')
    (by show VecListAt w x₁.mem (x₁.regs pPv) W.get F
        rw [show x₁.regs pPv = pW by subst hx₁; wram_simp, em₁]; exact hW')
    (by show VecAt w x₁.mem (x₁.regs pPx) (B.get ⟨e, hlt⟩) F
        rw [show x₁.regs pPx = y.mem (pB + 2 + e) by subst hx₁; wram_simp, em₁]; exact hBe)
    hGb hGd hWb hWd (hBb _ (List.get_mem B _)) (hBd _ (List.get_mem B _))
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁
      ⟨⟨hres₁, hP₁, habove₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs pRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs pFrontier = F' := ⟨_, rfl⟩
  have hP₁' : VecAt w y₁.mem F (projF G W (B.get ⟨e, hlt⟩)) F₁ := hF₁ ▸ hP₁
  have hhi₁' : F₁ ≤ F + ProjW.alloc n W.length β ℓ := hF₁ ▸ hhi₁
  have hlo₁ : F + n < F₁ := hP₁'.1
  have hab : HNFOut.VecAbove w y₁.mem F (projF G W (B.get ⟨e, hlt⟩)) (f + 2 + B.length) F₁ :=
    vecAbove_of_out (by omega) hP₁' habove₁
  have k₂ : ∀ r' : Fin 170, 155 ≤ r'.val → r' ≠ t → y₁.regs r' = y.regs r' :=
    fun r' hr' h₁ => by rw [hout₁ r' (natBank_ne _ (le_trans (by norm_num) hr')), g₁ r' hr' h₁]
  have y₁res : y₁.regs res = f := by rw [k₂ res (by decide) (by decide), g_res]
  have y₁two : y₁.regs two = 2 := by rw [k₂ two (by decide) (by decide), g_two]
  have y₁idx : y₁.regs idx = e := by rw [k₂ idx (by decide) (by decide), he]
  have y₁one : y₁.regs one = 1 := by rw [k₂ one (by decide) (by decide), g_one]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hff : Fits w (f + 2 + e) := hfit.of_le (by omega)
  have hfe : Fits w (e + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  wram_exec [hres₁', y₁res, y₁two, y₁idx, hF₁, y₁one]
  unfold Inv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e' he' hlt' => ?_,
    fun a ha => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₂ pg (by decide) (by decide), g_pg, hpG]
  · wram_simp; rw [k₂ pb (by decide) (by decide), g_pb, hpB]
  · wram_simp; rw [k₂ pw (by decide) (by decide), g_pw, hpW]
  · wram_simp; rw [k₂ beta (by decide) (by decide), g_beta]
  · wram_simp; rw [k₂ half (by decide) (by decide), g_half]
  · wram_simp; exact y₁res
  · wram_simp; exact y₁one
  · wram_simp; exact y₁two
  · wram_simp; rw [k₂ cnt (by decide) (by decide), g_cnt]
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₁ f (by omega), hk0]
  · wram_simp; rw [hm₁ (f + 1) (by omega), hk1]
  · by_cases hee : e' = e
    · subst hee
      wram_simp
      exact hab.update_of_lt (by omega)
    · have he'' : e' < e := by omega
      have h₄ := hent e' he' he''
      have r₀ : y₁.mem (f + 2 + e') = y.mem (f + 2 + e') := hm₁ _ (by omega)
      wram_simp [r₀]
      exact ((h₄.mono_mem fun a ha => hm₁ a ha).mono (by omega)).update_of_lt (by omega)
  · wram_simp
    rw [hm₁ a (by omega), hmem a ha]

/-- **The projections of a list of vectors.** For `w ≥ 2`, a Gram matrix `G` at `pg` (`MatAt`)
and lists `B`, `W` of vectors of length `n` at `pb`, `pw` (`VecListAt`), all below the frontier
`f`, the radix in `beta`, `w / 2` in `half`, entries of at most `β` bits and `ℓ` digits, and the
largest address `f + alloc n k r β ℓ` fitting a word (`k = |B|`, `r = |W|`), the program writes
at `f` the list of the `k` vectors `projF G W B[i]` (`VecListAt`), leaves `f` in `res`, within
`time n k r β ℓ` instructions. Memory below `f`, the radix, `half`, `pg`, `pb` and `pw` are
unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 170) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)} {f β ℓ : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpb : VecListAt w x.mem (x.regs pb) B.get f)
    (hpw : VecListAt w x.mem (x.regs pw) W.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hBb : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ β) (hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hWb : ∀ v ∈ W, ∀ i, ratBits (v i) ≤ β) (hWd : ∀ v ∈ W, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n B.length W.length β ℓ)) :
    ∃ y, ExecWithin w program x y (time n B.length W.length β ℓ) ∧ y.regs res = f ∧
      VecListAt w y.mem f (fun i : Fin B.length => projF G W (B.get i)) (y.regs frontier) ∧
      y.regs frontier ≤ f + alloc n B.length W.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pg = x.regs pg ∧
      y.regs pb = x.regs pb ∧ y.regs pw = x.regs pw := by
  obtain ⟨pB, hpB⟩ : ∃ p, x.regs pb = p := ⟨_, rfl⟩
  obtain ⟨pG, hpG⟩ : ∃ p, x.regs pg = p := ⟨_, rfl⟩
  have hpb' := hpb
  rw [hpB] at hpb'
  have hpbn := hpb'.1
  have hbn := hpb'.2.1
  have hpg' := hpg
  rw [hpG] at hpg'
  have hgn := hpg'.2.1
  have hal : alloc n B.length W.length β ℓ =
      B.length + 2 + B.length * ProjW.alloc n W.length β ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
  have hf2k : Fits w (f + 2 + B.length) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpB, hbn, hpG, hgn, hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀i : x₀.regs idx = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x G B W f (ProjW.alloc n W.length β ℓ) (x₀.regs idx) x₀ := by
    rw [hx₀i]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hbeta], by subst hx₀; wram_simp [hhalf],
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp; omega,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      fun e' _ he' => absurd he' (Nat.not_lt_zero _), fun a ha => by subst hx₀; wram_simp⟩
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := idx) (limit := cnt)
    (N := B.length) (body := body) (Inv w x G B W f (ProjW.alloc n W.length β ℓ))
    (fun y hy => hy.2.2.2.2.2.2.2.2.1)
    (body_exec hw x hpg hpb hpw hGb hGd hBb hBd hWb hWd hfit) (by omega) hx₀P
  rw [hx₀i, Nat.sub_zero] at hrun
  obtain ⟨g_pg, g_pb, g_pw, g_beta, g_half, g_res, -, -, -, hF0, hF, hyk0, hyk1, hent,
    hmem⟩ := hPy
  have hT : B.length * (ProjW.time n W.length β ℓ + 15 + 2) + 2 + 11 =
      time n B.length W.length β ℓ := by unfold time; ring
  refine WP.of_execWithin hrun ⟨by omega, g_res, ⟨by omega, hyk0, hyk1, fun j => ?_⟩, by omega,
    hmem, g_beta, g_half, g_pg, g_pb, g_pw⟩
  exact (hent j j.2 j.2).vecAt

/-- **The projections of a list of vectors, on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 170 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {B W : List (Vec n)} {f β ℓ : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f)
    (hpg : MatAt w x.mem (x.regs (g pg)) G f) (hpb : VecListAt w x.mem (x.regs (g pb)) B.get f)
    (hpw : VecListAt w x.mem (x.regs (g pw)) W.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hBb : ∀ v ∈ B, ∀ i, ratBits (v i) ≤ β) (hBd : ∀ v ∈ B, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hWb : ∀ v ∈ W, ∀ i, ratBits (v i) ≤ β) (hWd : ∀ v ∈ W, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hfit : Fits w (f + alloc n B.length W.length β ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n B.length W.length β ℓ) ∧
      y.regs (g res) = f ∧
      VecListAt w y.mem f (fun i : Fin B.length => projF G W (B.get i))
        (y.regs (g frontier)) ∧
      y.regs (g frontier) ≤ f + alloc n B.length W.length β ℓ ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pg) = x.regs (g pg) ∧
      y.regs (g pb) = x.regs (g pb) ∧ y.regs (g pw) = x.regs (g pw) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg
      (exec hw (x.comap g) hbeta hhalf hf hpg hpb hpw hGb hGd hBb hBd hWb hWd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- **The projections as a list**: `exec` with the output read as `B.map (projF G W)`. -/
theorem vecListAt_map {w : ℕ} {mem : ℕ → ℕ} {p f n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {B W : List (Vec n)}
    (h : VecListAt w mem p (fun i : Fin B.length => projF G W (B.get i)) f) :
    VecListAt w mem p (B.map (projF G W)).get f :=
  vecListAt_get_of (List.length_map _) (fun i hi hR => by
    rw [List.getElem_map, List.get_eq_getElem]) h

end ProjFListW

/-! ### The fiber of a label: `KeyFilterW` -/

/-- **The membership in a suffix of a prefix**, one index more. -/
theorem mem_drop_take_succ {α : Type*} {K : List α} {v : α} (i : ℕ) {j : ℕ}
    (hj : j < K.length) :
    v ∈ (K.take (j + 1)).drop (i + 1) ↔ v ∈ (K.take j).drop (i + 1) ∨ (i < j ∧ K[j] = v) := by
  rw [mem_drop_iff_getElem, mem_drop_iff_getElem]
  constructor
  · rintro ⟨j', hj', hij', he⟩
    rw [List.getElem_take] at he
    rw [List.length_take] at hj'
    by_cases hjj : j' = j
    · subst hjj
      exact Or.inr ⟨hij', he⟩
    · exact Or.inl ⟨j', by rw [List.length_take]; omega, hij', by rw [List.getElem_take]; exact he⟩
  · rintro (⟨j', hj', hij', he⟩ | ⟨hij, he⟩)
    · rw [List.getElem_take] at he
      rw [List.length_take] at hj'
      exact ⟨j', by rw [List.length_take]; omega, hij', by rw [List.getElem_take]; exact he⟩
    · exact ⟨j, by rw [List.length_take]; omega, hij, by rw [List.getElem_take]; exact he⟩

namespace KeyFilterW

open RatVec ShellW

/-- The first operand of `VecEqW` (bank register `VecEqW.pa`). -/
abbrev ePa : Fin 102 := 77
/-- The second operand of `VecEqW` (bank register `VecEqW.pb`). -/
abbrev ePb : Fin 102 := 78
/-- The radix of `VecEqW` (bank register `VecEqW.beta`). -/
abbrev eBeta : Fin 102 := 79
/-- The frontier of `VecEqW` (bank register `VecEqW.frontier`). -/
abbrev eFrontier : Fin 102 := 80
/-- The flag of `VecEqW` (bank register `VecEqW.flag`). -/
abbrev eFlag : Fin 102 := 81
/-- Address of the list `X` (preserved). -/
abbrev px : Fin 102 := 87
/-- Address of the keys `K` (preserved). -/
abbrev pk : Fin 102 := 88
/-- The index `i` of the key `K[i]` (preserved). -/
abbrev ii : Fin 102 := 89
/-- The radix (preserved). -/
abbrev beta : Fin 102 := 90
/-- The frontier. -/
abbrev frontier : Fin 102 := 91
/-- The result: the address of the output, the initial frontier. -/
abbrev res : Fin 102 := 92
/-- Constant one. -/
abbrev one : Fin 102 := 93
/-- Constant two. -/
abbrev two : Fin 102 := 94
/-- The number of points. -/
abbrev len : Fin 102 := 95
/-- The loop index. -/
abbrev jj : Fin 102 := 96
/-- The number of points kept so far. -/
abbrev cnt : Fin 102 := 97
/-- The pointer to the key `K[i]`. -/
abbrev vp : Fin 102 := 98
/-- Output: `1` if the key `K[i]` occurs later in `K`. -/
abbrev dup : Fin 102 := 99
/-- Scratch. -/
abbrev t : Fin 102 := 100
/-- Scratch. -/
abbrev s : Fin 102 := 101

/-- One round, for the point `X[j]`: if `K[j] = K[i]` (`VecEqW`), append the pointer of `X[j]`,
and set `dup` if moreover `i < j`. -/
def body : Code .standard 102 := ram[
  t ← pk + two; t ← t + jj; t ← *t; ePa ← t; ePb ← vp; eBeta ← beta; eFrontier ← frontier;
  ⟪VecEqW.program.rename (natBank (by norm_num))⟫;
  t ← eFlag;
  if t = one then [
    s ← px + two; s ← s + jj; s ← *s; t ← res + two; t ← t + cnt; *t ← s; cnt ← cnt + one;
    if ii < jj then [ dup ← one ] else [ t ← t ] ]
  else [ t ← t ];
  jj ← jj + one ]

/-- **The fiber of the key `K[i]`**: the header of the result at the frontier `f` (the count is
written last) with `|X|` pointer cells reserved after it, and `body` for every point. -/
def program : Code .standard 102 := ram[
  one ← #1; two ← #2; len ← *px; res ← frontier;
  t ← px + one; t ← *t; s ← res + one; *s ← t;
  t ← len + two; frontier ← frontier + t;
  t ← pk + two; t ← t + ii; vp ← *t;
  cnt ← #0; dup ← #0; jj ← #0;
  while jj < len do [ ⟪body⟫ ];
  *res ← cnt ]

/-- The instruction bound of one round. -/
def bodyTime (n ℓ : ℕ) : ℕ := VecEqW.time n ℓ + 24

/-- The instruction bound, for dimension `n`, `k` points and entries of the keys of at most `ℓ`
digits. -/
def time (n k ℓ : ℕ) : ℕ := k * (bodyTime n ℓ + 2) + 25

/-- The cells used at the frontier: the result and the scratch of the comparisons. -/
def alloc (k ℓ : ℕ) : ℕ := k + 2 + VecEqW.alloc ℓ

/-- The invariant of the loop after `j` rounds, for the key `v = K[i]`: the registers, the count
and the pointer cells of `keyFilter (X.take j) (K.take j) v` (copies of pointers of `X`), the flag
of an occurrence of `v` in `K` between `i` and `j`, and the memory below `f`. -/
def Inv (w : ℕ) (x : Data 102) {n : ℕ} (X K : List (Vec n)) (v : Vec n) (i f pX pK j : ℕ)
    (y : Data 102) : Prop :=
  y.regs px = pX ∧ y.regs pk = pK ∧ y.regs ii = i ∧ y.regs beta = radix w ∧
    y.regs frontier = f + X.length + 2 ∧ y.regs res = f ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs len = X.length ∧ y.regs vp = x.mem (pK + 2 + i) ∧
    y.regs cnt = (keyFilter (X.take j) (K.take j) v).length ∧
    y.regs dup = (if v ∈ (K.take j).drop (i + 1) then 1 else 0) ∧ y.mem (f + 1) = n ∧
    (∀ c' (hc : c' < (keyFilter (X.take j) (K.take j) v).length),
      ∃ j' : ℕ, ∃ hj' : j' < X.length, y.mem (f + 2 + c') = x.mem (pX + 2 + j') ∧
        (keyFilter (X.take j) (K.take j) v)[c'] = X[j']) ∧
    (∀ a < f, y.mem a = x.mem a)

/-- A round that keeps nothing preserves the invariant. -/
theorem inv_skip {w : ℕ} {x : Data 102} {n : ℕ} {X K : List (Vec n)} {v : Vec n}
    {i f pX pK j : ℕ} (hj : j < X.length) (hjK : j < K.length) {y y' : Data 102}
    (hy : Inv w x X K v i f pX pK j y) (hne : K[j] ≠ v)
    (hregs : ∀ r : Fin 102, 87 ≤ r.val → r ≠ t → r ≠ s → r ≠ jj → y'.regs r = y.regs r)
    (hmem : ∀ a < f + X.length + 2, y'.mem a = y.mem a) :
    Inv w x X K v i f pX pK (j + 1) y' := by
  obtain ⟨g_px, g_pk, g_ii, g_beta, g_fr, g_res, g_one, g_two, g_len, g_vp, g_cnt, g_dup, g_n,
    g_slots, g_mem⟩ := hy
  have hL : keyFilter (X.take (j + 1)) (K.take (j + 1)) v = keyFilter (X.take j) (K.take j) v := by
    rw [keyFilter_take_succ v hj hjK, ite_eq_right hne, List.append_nil]
  have hD : (v ∈ (K.take (j + 1)).drop (i + 1)) ↔ v ∈ (K.take j).drop (i + 1) := by
    rw [mem_drop_take_succ i hjK]
    exact ⟨fun h => h.resolve_right fun h' => hne h'.2, Or.inl⟩
  rw [Inv, hL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c' hc => ?_, fun a ha => ?_⟩
  · rw [hregs px (by decide) (by decide) (by decide) (by decide), g_px]
  · rw [hregs pk (by decide) (by decide) (by decide) (by decide), g_pk]
  · rw [hregs ii (by decide) (by decide) (by decide) (by decide), g_ii]
  · rw [hregs beta (by decide) (by decide) (by decide) (by decide), g_beta]
  · rw [hregs frontier (by decide) (by decide) (by decide) (by decide), g_fr]
  · rw [hregs res (by decide) (by decide) (by decide) (by decide), g_res]
  · rw [hregs one (by decide) (by decide) (by decide) (by decide), g_one]
  · rw [hregs two (by decide) (by decide) (by decide) (by decide), g_two]
  · rw [hregs len (by decide) (by decide) (by decide) (by decide), g_len]
  · rw [hregs vp (by decide) (by decide) (by decide) (by decide), g_vp]
  · rw [hregs cnt (by decide) (by decide) (by decide) (by decide), g_cnt]
  · rw [hregs dup (by decide) (by decide) (by decide) (by decide), g_dup]
    by_cases h : v ∈ (K.take j).drop (i + 1)
    · rw [ite_eq_left h, ite_eq_left (hD.2 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hD.1 h'))]
  · rw [hmem (f + 1) (by omega), g_n]
  · have hcX : c' < X.length := by
      have h₁ : (keyFilter (X.take j) (K.take j) v).length ≤ (X.take j).length := by
        unfold keyFilter
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; omega)
      have := List.length_take_le j X
      omega
    obtain ⟨j', hj', h₁, h₂⟩ := g_slots c' hc
    exact ⟨j', hj', by rw [hmem (f + 2 + c') (by omega), h₁], h₂⟩
  · rw [hmem a (by omega), g_mem a ha]

/-- A round that keeps `X[j]` preserves the invariant. -/
theorem inv_keep {w : ℕ} {x : Data 102} {n : ℕ} {X K : List (Vec n)} {v : Vec n}
    {i f pX pK j : ℕ} (hj : j < X.length) (hjK : j < K.length) {y y' : Data 102}
    (hy : Inv w x X K v i f pX pK j y) (heq : K[j] = v)
    (hregs : ∀ r : Fin 102, 87 ≤ r.val → r ≠ t → r ≠ s → r ≠ jj → r ≠ cnt → r ≠ dup →
      y'.regs r = y.regs r)
    (hcnt : y'.regs cnt = y.regs cnt + 1)
    (hdup : y'.regs dup = if i < j then 1 else y.regs dup)
    (hslot : y'.mem (f + 2 + y.regs cnt) = x.mem (pX + 2 + j))
    (hmem : ∀ a < f + X.length + 2, a ≠ f + 2 + y.regs cnt → y'.mem a = y.mem a) :
    Inv w x X K v i f pX pK (j + 1) y' := by
  obtain ⟨g_px, g_pk, g_ii, g_beta, g_fr, g_res, g_one, g_two, g_len, g_vp, g_cnt, g_dup, g_n,
    g_slots, g_mem⟩ := hy
  have hL : keyFilter (X.take (j + 1)) (K.take (j + 1)) v =
      keyFilter (X.take j) (K.take j) v ++ [X[j]] := by
    rw [keyFilter_take_succ v hj hjK, ite_eq_left heq]
  have hlen : (keyFilter (X.take j) (K.take j) v).length < X.length := by
    have h₁ : (keyFilter (X.take (j + 1)) (K.take (j + 1)) v).length ≤ (X.take (j + 1)).length := by
      unfold keyFilter
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; omega)
    rw [hL, List.length_append, List.length_singleton] at h₁
    have h₂ := List.length_take_le (j + 1) X
    omega
  rw [Inv, hL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c' hc => ?_, fun a ha => ?_⟩
  · rw [hregs px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_px]
  · rw [hregs pk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_pk]
  · rw [hregs ii (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_ii]
  · rw [hregs beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g_beta]
  · rw [hregs frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g_fr]
  · rw [hregs res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_res]
  · rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  · rw [hregs two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_two]
  · rw [hregs len (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_len]
  · rw [hregs vp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g_vp]
  · rw [hcnt, g_cnt, List.length_append, List.length_singleton]
  · rw [hdup]
    have hD := mem_drop_take_succ (v := v) i hjK
    by_cases hij : i < j
    · rw [ite_eq_left hij, ite_eq_left (hD.2 (Or.inr ⟨hij, heq⟩))]
    · rw [ite_eq_right hij, g_dup]
      by_cases h : v ∈ (K.take j).drop (i + 1)
      · rw [ite_eq_left h, ite_eq_left (hD.2 (Or.inl h))]
      · rw [ite_eq_right h, ite_eq_right (fun h' => (hD.1 h').elim h fun h'' => hij h''.1)]
  · rw [hmem (f + 1) (by omega) (by omega), g_n]
  · rw [List.length_append, List.length_singleton] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc' | hc'
    · obtain ⟨j', hj', h₁, h₂⟩ := g_slots c' hc'
      refine ⟨j', hj', by rw [hmem (f + 2 + c') (by omega) (by omega), h₁], ?_⟩
      rw [List.getElem_append_left hc', h₂]
    · subst hc'
      refine ⟨j, hj, by rw [← g_cnt, hslot], ?_⟩
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
  · rw [hmem a (by omega) (by omega), g_mem a ha]

/-- **One round** of the fiber. -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 102) {n : ℕ} {X K : List (Vec n)}
    {v : Vec n} {i f pX pK ℓ : ℕ} (hlen : K.length = X.length) (hi : i < K.length)
    (hv : K[i] = v) (hpx : VecListAt w x.mem pX X.get f) (hpk : VecListAt w x.mem pK K.get f)
    (hKd : ∀ u ∈ K, ∀ k, ratDigits w (u k) ≤ ℓ)
    (hfit : Fits w (f + alloc X.length ℓ)) (y : Data 102)
    (hy : Inv w x X K v i f pX pK (y.regs jj) y) (hlt : y.regs jj < X.length) :
    ∃ y', ExecWithin w body y y' (bodyTime n ℓ) ∧
      Inv w x X K v i f pX pK (y.regs jj + 1) y' ∧ y'.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  have hy' := hy
  obtain ⟨g_px, g_pk, g_ii, g_beta, g_fr, g_res, g_one, g_two, g_len, g_vp, g_cnt, g_dup, g_n,
    g_slots, g_mem⟩ := hy'
  have hjK : j < K.length := by omega
  have hpxf : pX + 1 + X.length < f := hpx.1
  have hpkf : pK + 1 + K.length < f := hpk.1
  have hal : alloc X.length ℓ = X.length + 2 + VecEqW.alloc ℓ := rfl
  have hbt : bodyTime n ℓ = VecEqW.time n ℓ + 24 := rfl
  have hcntA : y.regs cnt < X.length := by
    rw [g_cnt]
    have h₁ : (keyFilter (X.take j) (K.take j) v).length ≤ (X.take j).length := by
      unfold keyFilter
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; omega)
    have := List.length_take_le j X
    have : (X.take j).length = j := by rw [List.length_take]; omega
    omega
  -- the operands
  have hKj : VecAt w y.mem (y.mem (pK + 2 + j)) K[j] (f + X.length + 2) :=
    vecAt_mono ((hpk.mono_mem g_mem).2.2.2 ⟨j, hjK⟩) (by omega)
  have hV : VecAt w y.mem (x.mem (pK + 2 + i)) v (f + X.length + 2) := by
    have h := vecAt_mono ((hpk.mono_mem g_mem).2.2.2 ⟨i, hi⟩) (show f ≤ f + X.length + 2 by omega)
    rw [g_mem _ (by omega)] at h
    rw [← hv]
    exact h
  have hvK : v ∈ K := hv ▸ List.getElem_mem hi
  have h1 : Fits w 1 := fits_one (by omega)
  have hfpj : Fits w (pK + 2 + j) := hfit.of_le (by omega)
  have hfj1 : Fits w (j + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_pk, g_two, hj, g_vp, g_beta, g_fr]
  refine WP.name fun x₁ hx₁ => ?_
  -- 1. the test `K[j] = v`
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have e₁ : x₁.regs ePa = y.mem (pK + 2 + j) := by subst hx₁; wram_simp
  have e₂ : x₁.regs ePb = x.mem (pK + 2 + i) := by subst hx₁; wram_simp
  have e₃ : x₁.regs eBeta = radix w := by subst hx₁; wram_simp
  have e₄ : x₁.regs eFrontier = f + X.length + 2 := by subst hx₁; wram_simp
  have g₁ : ∀ r : Fin 102, 87 ≤ r.val → r ≠ t → x₁.regs r = y.regs r := by
    intro r hr h₁
    have n₁ : r ≠ ePa := fin_ne_of_lt hr (by decide)
    have n₂ : r ≠ ePb := fin_ne_of_lt hr (by decide)
    have n₃ : r ≠ eBeta := fin_ne_of_lt hr (by decide)
    have n₄ : r ≠ eFrontier := fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  wram_call (VecEqW.exec hw (x₁.comap (natBank (k := 87) (n := 102) (by norm_num)))
    (u := K[j]) (v := v) (f := f + X.length + 2) (ℓ := ℓ) e₃ e₄
    (by show VecAt w x₁.mem (x₁.regs ePa) _ _; rw [e₁, em₁]; exact hKj)
    (by show VecAt w x₁.mem (x₁.regs ePb) _ _; rw [e₂, em₁]; exact hV)
    (hKd _ (List.getElem_mem hjK)) (hKd _ hvK) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hflag₁, -, hmem₁, -, -, -⟩, hout₁⟩
  have hflag : y₁.regs eFlag = if K[j] = v then 1 else 0 := hflag₁
  have k₁ : ∀ r : Fin 102, 87 ≤ r.val → r ≠ t → y₁.regs r = y.regs r :=
    fun r hr h₁ => by rw [hout₁ r (natBank_ne _ hr), g₁ r hr h₁]
  have hm₁ : ∀ a < f + X.length + 2, y₁.mem a = y.mem a := fun a ha => by
    rw [hmem₁ a ha, em₁]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
  have y₁jj : y₁.regs jj = j := by rw [k₁ jj (by decide) (by decide), hj]
  by_cases heq : K[j] = v
  · -- `K[j] = v`: append `X[j]`
    have hflag' : y₁.regs eFlag = 1 := by rw [hflag, ite_eq_left heq]
    have y₁px : y₁.regs px = pX := by rw [k₁ px (by decide) (by decide), g_px]
    have y₁res : y₁.regs res = f := by rw [k₁ res (by decide) (by decide), g_res]
    have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide) (by decide), g_two]
    have y₁cnt : y₁.regs cnt = y.regs cnt := k₁ cnt (by decide) (by decide)
    have y₁ii : y₁.regs ii = i := by rw [k₁ ii (by decide) (by decide), g_ii]
    have hf2 : Fits w (f + 2) := hfit.of_le (by omega)
    have hf2c : Fits w (f + 2 + y.regs cnt) := hfit.of_le (by omega)
    have hc1 : Fits w (y.regs cnt + 1) := hfit.of_le (by omega)
    have hpj2 : Fits w (pX + 2) := hfit.of_le (by omega)
    have hpj : Fits w (pX + 2 + j) := hfit.of_le (by omega)
    have hxj : y₁.mem (pX + 2 + j) = x.mem (pX + 2 + j) := by
      rw [hm₁ _ (by omega), g_mem _ (by omega)]
    by_cases hij : i < j
    · wram_exec [hflag', y₁one, y₁px, y₁two, y₁jj, y₁res, y₁cnt, hxj, y₁ii, hij]
      refine ⟨inv_keep hlt hjK hy heq (fun r hr h₃ h₄ h₅ h₆ h₇ => ?_) ?_ ?_ ?_
        (fun a ha hne => ?_), by wram_simp⟩
      · wram_simp; exact k₁ r hr h₃
      · wram_simp
      · wram_simp; rw [ite_eq_left hij]
      · wram_simp
      · wram_simp; exact hm₁ a ha
    · have hij' : ¬ (i < j) := hij
      wram_exec [hflag', y₁one, y₁px, y₁two, y₁jj, y₁res, y₁cnt, hxj, y₁ii, hij']
      refine ⟨inv_keep hlt hjK hy heq (fun r hr h₃ h₄ h₅ h₆ h₇ => ?_) ?_ ?_ ?_
        (fun a ha hne => ?_), by wram_simp⟩
      · wram_simp; exact k₁ r hr h₃
      · wram_simp
      · wram_simp; rw [ite_eq_right hij, k₁ dup (by decide) (by decide)]
      · wram_simp
      · wram_simp; exact hm₁ a ha
  · -- `K[j] ≠ v`: skipped
    have hflag' : y₁.regs eFlag ≠ 1 := by rw [hflag, ite_eq_right heq]; norm_num
    wram_exec [hflag', y₁one, y₁jj]
    refine ⟨inv_skip hlt hjK hy heq (fun r hr h₁ h₂ h₃ => ?_) (fun a ha => ?_), by wram_simp⟩
    · wram_simp; exact k₁ r hr h₁
    · wram_simp; exact hm₁ a ha

/-- **The fiber of a key.** For `w ≥ 2`, lists `X` and `K` of the same length at `px`, `pk`
(`VecListAt`), an index `i < |K|` in `ii`, below the frontier `f`, keys of at most `ℓ` digits and
`f + alloc |X| ℓ` fitting a word, the program writes the list `keyFilter X K K[i]` at `f`
(`VecListAt`, sharing the vectors of `X`), with the frontier at `f + |X| + 2`, and sets `dup` to
`1` exactly when `K[i]` occurs in `K.drop (i + 1)`, within `time n |X| ℓ` instructions. Memory
below `f` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 102) {n : ℕ} {X K : List (Vec n)} {i f ℓ : ℕ}
    (hlen : K.length = X.length) (hi : i < K.length)
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = f) (hii : x.regs ii = i)
    (hpx : VecListAt w x.mem (x.regs px) X.get f) (hpk : VecListAt w x.mem (x.regs pk) K.get f)
    (hKd : ∀ u ∈ K, ∀ k, ratDigits w (u k) ≤ ℓ) (hfit : Fits w (f + alloc X.length ℓ)) :
    ∃ y, ExecWithin w program x y (time n X.length ℓ) ∧ y.regs res = f ∧
      VecListAt w y.mem f (keyFilter X K K[i]).get (y.regs frontier) ∧
      y.regs dup = (if K[i] ∈ K.drop (i + 1) then 1 else 0) ∧
      y.regs frontier = f + X.length + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs px = x.regs px ∧ y.regs pk = x.regs pk ∧
      y.regs ii = i := by
  obtain ⟨pX, hpX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  obtain ⟨pK, hpK⟩ : ∃ p, x.regs pk = p := ⟨_, rfl⟩
  rw [hpX] at hpx
  rw [hpK] at hpk
  have hpx' := hpx
  obtain ⟨hpxf, hA, hn, -⟩ := hpx'
  have hpkf : pK + 1 + K.length < f := hpk.1
  have hal : alloc X.length ℓ = X.length + 2 + VecEqW.alloc ℓ := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf1 : Fits w (f + 1) := hfit.of_le (by omega)
  have hfA : Fits w (f + (X.length + 2)) := hfit.of_le (by omega)
  have hA2 : Fits w (X.length + 2) := hfit.of_le (by omega)
  have hp1 : Fits w (pX + 1) := hfit.of_le (by omega)
  have hk2 : Fits w (pK + 2) := hfit.of_le (by omega)
  have hk2i : Fits w (pK + 2 + i) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpX, hA, hn, hf, hii, hpK]
  refine WP.name fun x₀ hx₀ => ?_
  have hx₀j : x₀.regs jj = 0 := by subst hx₀; wram_simp
  have hx₀P : Inv w x X K K[i] i f pX pK (x₀.regs jj) x₀ := by
    rw [hx₀j]
    unfold Inv
    refine ⟨by subst hx₀; wram_simp [hpX], by subst hx₀; wram_simp [hpK],
      by subst hx₀; wram_simp [hii], by subst hx₀; wram_simp [hbeta],
      by subst hx₀; wram_simp; omega, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp,
      by subst hx₀; wram_simp; simp [keyFilter], by subst hx₀; wram_simp; simp,
      by subst hx₀; wram_simp, fun c' hc => ?_, fun a ha => by subst hx₀; wram_simp⟩
    simp [keyFilter] at hc
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := jj) (limit := len)
    (N := X.length) (body := body) (Inv w x X K K[i] i f pX pK)
    (fun y hy => hy.2.2.2.2.2.2.2.2.1)
    (body_exec hw x hlen hi rfl hpx hpk hKd hfit) (by omega) hx₀P
  rw [hx₀j, Nat.sub_zero] at hrun
  obtain ⟨g_px, g_pk, g_ii, g_beta, g_fr, g_res, -, -, -, -, g_cnt, g_dup, g_n,
    g_slots, g_mem⟩ := hPy
  have hKt : K.take X.length = K := by rw [← hlen, List.take_length]
  rw [List.take_length, hKt] at g_cnt g_slots
  rw [hKt] at g_dup
  have hlenF : (keyFilter X K K[i]).length ≤ X.length := by
    unfold keyFilter
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; omega)
  refine WP.of_execWithin hrun ?_
  have hff : Fits w f := hfit.of_le (by omega)
  wram_exec [g_res, g_cnt]
  refine ⟨by unfold time; omega, by wram_simp [g_res], ?_, by wram_simp [g_dup],
    by wram_simp [g_fr], fun a ha => ?_, by wram_simp [g_beta], by wram_simp [g_px, hpX],
    by wram_simp [g_pk, hpK], by wram_simp [g_ii]⟩
  · wram_simp [g_fr]
    refine ⟨by omega, ?_, ?_, fun c' => ?_⟩
    · rw [Function.update_self]
    · rw [Function.update_of_ne (by omega), g_n]
    · have hc := c'.2
      obtain ⟨j', hj', h₁, h₂⟩ := g_slots c' hc
      rw [Function.update_of_ne (by omega), h₁]
      have hV : VecAt w x.mem (x.mem (pX + 2 + j')) X[j'] f := hpx.2.2.2 ⟨j', hj'⟩
      have e : (keyFilter X K K[i]).get c' = X[j'] := h₂
      rw [e]
      exact vecAt_mono (hV.mono_mem fun a ha => by
        rw [Function.update_of_ne (by omega), g_mem a ha]) (by omega)
  · wram_simp
    exact g_mem a ha

/-- **The fiber of a key on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 102 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {n : ℕ} {X K : List (Vec n)} {i f ℓ : ℕ}
    (hlen : K.length = X.length) (hi : i < K.length)
    (hbeta : x.regs (g beta) = radix w) (hf : x.regs (g frontier) = f) (hii : x.regs (g ii) = i)
    (hpx : VecListAt w x.mem (x.regs (g px)) X.get f)
    (hpk : VecListAt w x.mem (x.regs (g pk)) K.get f)
    (hKd : ∀ u ∈ K, ∀ k, ratDigits w (u k) ≤ ℓ) (hfit : Fits w (f + alloc X.length ℓ)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n X.length ℓ) ∧ y.regs (g res) = f ∧
      VecListAt w y.mem f (keyFilter X K K[i]).get (y.regs (g frontier)) ∧
      y.regs (g dup) = (if K[i] ∈ K.drop (i + 1) then 1 else 0) ∧
      y.regs (g frontier) = f + X.length + 2 ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g px) = x.regs (g px) ∧
      y.regs (g pk) = x.regs (g pk) ∧ y.regs (g ii) = i ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hlen hi hbeta hf hii hpx hpk hKd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

end KeyFilterW

/-! ### The labels and the pieces of one side: `SideW` -/

namespace SideW

open RatVec ShellW

/-- Bank register `ProjFListW.pg`. -/
abbrev lPg : Fin 194 := 155
/-- Bank register `ProjFListW.pb` (the list projected). -/
abbrev lPb : Fin 194 := 156
/-- Bank register `ProjFListW.pw` (the basis). -/
abbrev lPw : Fin 194 := 157
/-- Bank register `ProjFListW.beta`. -/
abbrev lBeta : Fin 194 := 158
/-- Bank register `ProjFListW.half`. -/
abbrev lHalf : Fin 194 := 159
/-- Bank register `ProjFListW.frontier`. -/
abbrev lFrontier : Fin 194 := 160
/-- Bank register `ProjFListW.res`. -/
abbrev lRes : Fin 194 := 161
/-- Bank register `KeyFilterW.px`. -/
abbrev kPx : Fin 194 := 87
/-- Bank register `KeyFilterW.pk`. -/
abbrev kPk : Fin 194 := 88
/-- Bank register `KeyFilterW.ii`. -/
abbrev kIi : Fin 194 := 89
/-- Bank register `KeyFilterW.beta`. -/
abbrev kBeta : Fin 194 := 90
/-- Bank register `KeyFilterW.frontier`. -/
abbrev kFrontier : Fin 194 := 91
/-- Bank register `KeyFilterW.res`. -/
abbrev kRes : Fin 194 := 92
/-- Bank register `KeyFilterW.dup`. -/
abbrev kDup : Fin 194 := 99
/-- Bank register `ChainToArray.hd`. -/
abbrev cHd : Fin 194 := 0
/-- Bank register `ChainToArray.cnt`. -/
abbrev cCnt : Fin 194 := 1
/-- Bank register `ChainToArray.frontier`. -/
abbrev cFrontier : Fin 194 := 2
/-- Address of the Gram matrix `G` (preserved). -/
abbrev pg : Fin 194 := 170
/-- Address of the basis `Eb` of the small side (preserved). -/
abbrev pe : Fin 194 := 171
/-- Address of the configuration `X` (preserved). -/
abbrev px : Fin 194 := 172
/-- The radix (preserved). -/
abbrev beta : Fin 194 := 173
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 194 := 174
/-- The frontier. -/
abbrev frontier : Fin 194 := 175
/-- Output: the address of the labels. -/
abbrev resY : Fin 194 := 176
/-- Output: the address of the piece table. -/
abbrev resP : Fin 194 := 177
/-- Constant one. -/
abbrev one : Fin 194 := 178
/-- Constant two. -/
abbrev two : Fin 194 := 179
/-- Constant zero. -/
abbrev zero : Fin 194 := 180
/-- The address of the projections `K = X.map (projF G Eb)`. -/
abbrev pk : Fin 194 := 181
/-- The number of points. -/
abbrev len : Fin 194 := 182
/-- The loop index. -/
abbrev ii : Fin 194 := 183
/-- The number of labels so far. -/
abbrev cnt : Fin 194 := 184
/-- The chain of the labels. -/
abbrev hY : Fin 194 := 185
/-- The chain of the pieces. -/
abbrev hP : Fin 194 := 186
/-- The frontier before a fiber. -/
abbrev sav : Fin 194 := 187
/-- The address of a fiber. -/
abbrev pc : Fin 194 := 188
/-- The address of a piece record. -/
abbrev ep : Fin 194 := 189
/-- Scratch. -/
abbrev t : Fin 194 := 190
/-- Scratch. -/
abbrev s : Fin 194 := 191
/-- Scratch. -/
abbrev u : Fin 194 := 192
/-- The dimension `n`. -/
abbrev dim : Fin 194 := 193

/-- The bank of `ProjFListW`. -/
abbrev bL : Fin 170 → Fin 194 := natBank (by norm_num)
/-- The bank of `KeyFilterW`. -/
abbrev bK : Fin 102 → Fin 194 := natBank (by norm_num)
/-- The bank of `ChainToArray`. -/
abbrev bC : Fin 10 → Fin 194 := natBank (by norm_num)

/-- One index `i`: the fiber of `K[i]` and the flag of a later occurrence (`KeyFilterW`); a last
occurrence becomes a label: the piece record `[→K[i], →fiber]` and a node on each chain; otherwise
the frontier is reset. -/
def body : Code .standard 194 := ram[
  sav ← frontier;
  kPx ← px; kPk ← pk; kIi ← ii; kBeta ← beta; kFrontier ← frontier;
  ⟪KeyFilterW.program.rename bK⟫;
  t ← kDup;
  if t = zero then [
    pc ← kRes; frontier ← kFrontier;
    s ← pk + two; s ← s + ii; s ← *s;
    ep ← frontier; *ep ← s; t ← ep + one; *t ← pc;
    t ← t + one; *t ← s; u ← t + one; *u ← hY; hY ← t;
    t ← u + one; *t ← ep; u ← t + one; *u ← hP; hP ← t;
    frontier ← u + one; cnt ← cnt + one ]
  else [ frontier ← sav ];
  ii ← ii + one ]

/-- The arrays of the labels `[cnt, n, …]` and of the pieces `[cnt, …]` from the chains
(`ChainToArray`). -/
def back : Code .standard 194 := ram[
  resY ← frontier; *resY ← cnt; t ← resY + one; *t ← dim; frontier ← t + one;
  cHd ← hY; cCnt ← cnt; cFrontier ← frontier;
  ⟪DichotomyW.ChainToArray.program.rename bC⟫;
  frontier ← cFrontier;
  resP ← frontier; *resP ← cnt; frontier ← resP + one;
  cHd ← hP; cCnt ← cnt; cFrontier ← frontier;
  ⟪DichotomyW.ChainToArray.program.rename bC⟫;
  frontier ← cFrontier ]

/-- **The labels and the pieces of one side**: the projections (`ProjFListW`), `body` for every
index, then the arrays of the labels and of the pieces (`back`). -/
def program : Code .standard 194 := ram[
  one ← #1; two ← #2; zero ← #0;
  lPg ← pg; lPb ← px; lPw ← pe; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪ProjFListW.program.rename bL⟫;
  pk ← lRes; frontier ← lFrontier;
  len ← *px; t ← px + one; dim ← *t;
  cnt ← #0; hY ← #0; hP ← #0; ii ← #0;
  while ii < len do [ ⟪body⟫ ];
  ⟪back⟫ ]

/-- The instruction bound of one index. -/
def bodyTime (n k ℓ' : ℕ) : ℕ := KeyFilterW.time n k ℓ' + 40

/-- The instruction bound, for dimension `n`, `k` points, `r` basis vectors, entries of the
data of at most `β` bits and `ℓ` digits and entries of the projections of at most `ℓ'` digits. -/
def time (n k r β ℓ ℓ' : ℕ) : ℕ :=
  ProjFListW.time n k r β ℓ + k * (bodyTime n k ℓ' + 2) + 2 * DichotomyW.ChainToArray.time k + 60

/-- The cells allocated at the frontier. -/
def alloc (n k r β ℓ ℓ' : ℕ) : ℕ :=
  ProjFListW.alloc n k r β ℓ + k * (k + 8) + KeyFilterW.alloc k ℓ' + 2 * k + 10

/-- The invariant of the loop after `i` indices, for the projections `K` at `pK`, the memory `m₀`
and frontier `F₀` after `ProjFListW`, and the cells `A` of one index: the registers, the frontier,
the number of labels `|dedupUpTo K i|`, and two chains of that length whose values point to the
labels (`VecAt`) and to the pieces `(y, keyFilter X K y)` (`PieceAt`), valid below the frontier. -/
def Inv (w : ℕ) (x : Data 194) {n : ℕ} (X K : List (Vec n)) (F₀ pK A : ℕ) (m₀ : ℕ → ℕ) (i : ℕ)
    (y : Data 194) : Prop :=
  y.regs pg = x.regs pg ∧ y.regs pe = x.regs pe ∧ y.regs px = x.regs px ∧
    y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧
    y.regs zero = 0 ∧ y.regs pk = pK ∧ y.regs len = X.length ∧ y.regs dim = n ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + i * A ∧
    y.regs cnt = (dedupUpTo K i).length ∧ (∀ a < F₀, y.mem a = m₀ a) ∧
    ∃ vY vP : ℕ → ℕ,
      DichotomyW.ChainAt y.mem (dedupUpTo K i).length (y.regs hY) vY (y.regs frontier) ∧
      DichotomyW.ChainAt y.mem (dedupUpTo K i).length (y.regs hP) vP (y.regs frontier) ∧
      ∀ (e : ℕ) (he : e < (dedupUpTo K i).length),
        VecAt w y.mem (vY e) (dedupUpTo K i)[e] (y.regs frontier) ∧
        PieceAt w y.mem (vP e) ((dedupUpTo K i)[e], keyFilter X K (dedupUpTo K i)[e])
          (y.regs frontier)

/-- An index with a later occurrence of its key keeps the invariant (no new label). -/
theorem inv_dup {w : ℕ} {x : Data 194} {n : ℕ} {X K : List (Vec n)} {F₀ pK : ℕ}
    {m₀ : ℕ → ℕ} {i F : ℕ} (hiK : i < K.length) {y y' : Data 194}
    (hy : Inv w x X K F₀ pK (X.length + 8) m₀ i y) (hF : y.regs frontier = F)
    (hd : K[i] ∈ K.drop (i + 1))
    (hregs : ∀ q : Fin 194, 170 ≤ q.val → q ≠ sav → q ≠ t → q ≠ frontier → q ≠ ii →
      y'.regs q = y.regs q)
    (hfr : y'.regs frontier = F) (hmem : ∀ a < F, y'.mem a = y.mem a) :
    Inv w x X K F₀ pK (X.length + 8) m₀ (i + 1) y' := by
  obtain ⟨g_pg, g_pe, g_px, g_beta, g_half, g_one, g_two, g_zero, g_pk, g_len, g_dim, hF₀, hFi,
    g_cnt, g_mem, vY, vP, hcY, hcP, hent⟩ := hy
  rw [hF] at hF₀ hFi hcY hcP hent
  have hD : dedupUpTo K (i + 1) = dedupUpTo K i := by
    rw [dedupUpTo_succ K hiK, ite_eq_left hd, List.append_nil]
  have r : ∀ q : Fin 194, 170 ≤ q.val → q ≠ sav → q ≠ t → q ≠ frontier → q ≠ ii →
      y'.regs q = y.regs q := hregs
  rw [Inv, hD, hfr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF₀, ?_, ?_, fun a ha => ?_, vY, vP,
    ?_, ?_, fun e he => ?_⟩
  · rw [r pg (by decide) (by decide) (by decide) (by decide) (by decide), g_pg]
  · rw [r pe (by decide) (by decide) (by decide) (by decide) (by decide), g_pe]
  · rw [r px (by decide) (by decide) (by decide) (by decide) (by decide), g_px]
  · rw [r beta (by decide) (by decide) (by decide) (by decide) (by decide), g_beta]
  · rw [r half (by decide) (by decide) (by decide) (by decide) (by decide), g_half]
  · rw [r one (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  · rw [r two (by decide) (by decide) (by decide) (by decide) (by decide), g_two]
  · rw [r zero (by decide) (by decide) (by decide) (by decide) (by decide), g_zero]
  · rw [r pk (by decide) (by decide) (by decide) (by decide) (by decide), g_pk]
  · rw [r len (by decide) (by decide) (by decide) (by decide) (by decide), g_len]
  · rw [r dim (by decide) (by decide) (by decide) (by decide) (by decide), g_dim]
  · rw [Nat.succ_mul]; omega
  · rw [r cnt (by decide) (by decide) (by decide) (by decide) (by decide), g_cnt]
  · rw [hmem a (by omega), g_mem a ha]
  · rw [r hY (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hcY.mono_mem hmem
  · rw [r hP (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hcP.mono_mem hmem
  · exact ⟨(hent e he).1.mono_mem hmem, (hent e he).2.mono_mem hmem⟩

/-- An index at the last occurrence of its key adds the label and its piece. -/
theorem inv_new {w : ℕ} {x : Data 194} {n : ℕ} {X K : List (Vec n)} {F₀ pK : ℕ}
    {m₀ : ℕ → ℕ} {i F : ℕ} (hiK : i < K.length) {y y' : Data 194} {m₁ : ℕ → ℕ}
    (hy : Inv w x X K F₀ pK (X.length + 8) m₀ i y) (hF : y.regs frontier = F)
    (hnd : K[i] ∉ K.drop (i + 1)) (hpk : VecListAt w m₀ pK K.get F₀)
    (hm₁ : ∀ a < F, m₁ a = y.mem a)
    (hV₁ : VecListAt w m₁ F (keyFilter X K K[i]).get (F + X.length + 2))
    (hregs : ∀ q : Fin 194, 170 ≤ q.val → q ≠ sav → q ≠ pc → q ≠ s → q ≠ ep → q ≠ t → q ≠ u →
      q ≠ hY → q ≠ hP → q ≠ frontier → q ≠ cnt → q ≠ ii → y'.regs q = y.regs q)
    (hfr : y'.regs frontier = F + X.length + 8) (hhY : y'.regs hY = F + X.length + 4)
    (hhP : y'.regs hP = F + X.length + 6) (hcnt : y'.regs cnt = y.regs cnt + 1)
    (c₀ : y'.mem (F + X.length + 2) = m₀ (pK + 2 + i)) (c₁ : y'.mem (F + X.length + 3) = F)
    (c₂ : y'.mem (F + X.length + 4) = m₀ (pK + 2 + i))
    (c₃ : y'.mem (F + X.length + 5) = y.regs hY)
    (c₄ : y'.mem (F + X.length + 6) = F + X.length + 2)
    (c₅ : y'.mem (F + X.length + 7) = y.regs hP)
    (hmem : ∀ a < F + X.length + 2, y'.mem a = m₁ a) :
    Inv w x X K F₀ pK (X.length + 8) m₀ (i + 1) y' := by
  obtain ⟨g_pg, g_pe, g_px, g_beta, g_half, g_one, g_two, g_zero, g_pk, g_len, g_dim, hF₀, hFi,
    g_cnt, g_mem, vY, vP, hcY, hcP, hent⟩ := hy
  rw [hF] at hF₀ hFi hcY hcP hent
  have hD : dedupUpTo K (i + 1) = dedupUpTo K i ++ [K[i]] := by
    rw [dedupUpTo_succ K hiK, ite_eq_right hnd]
  have hDl : (dedupUpTo K (i + 1)).length = (dedupUpTo K i).length + 1 := by
    rw [hD, List.length_append, List.length_singleton]
  have hpkf : pK + 1 + K.length < F₀ := hpk.1
  have hmF : ∀ a < F, y'.mem a = y.mem a := fun a ha => by
    rw [hmem a (by omega), hm₁ a ha]
  have hm0 : ∀ a < F₀, y'.mem a = m₀ a := fun a ha => by rw [hmF a (by omega), g_mem a ha]
  have hKi : VecAt w y'.mem (m₀ (pK + 2 + i)) K[i] (F + X.length + 8) :=
    vecAt_mono ((hpk.2.2.2 ⟨i, hiK⟩).mono_mem hm0) (by omega)
  have r := hregs
  rw [Inv, hfr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, hm0,
    Function.update vY (dedupUpTo K i).length (m₀ (pK + 2 + i)),
    Function.update vP (dedupUpTo K i).length (F + X.length + 2), ?_, ?_, fun e he => ?_⟩
  · rw [r pg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), g_pg]
  · rw [r pe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), g_pe]
  · rw [r px (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), g_px]
  · rw [r beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), g_beta]
  · rw [r half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), g_half]
  · rw [r one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), g_one]
  · rw [r two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), g_two]
  · rw [r zero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), g_zero]
  · rw [r pk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), g_pk]
  · rw [r len (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), g_len]
  · rw [r dim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), g_dim]
  · rw [Nat.succ_mul]; omega
  · rw [hcnt, g_cnt, hDl]
  · rw [hDl, hhY]
    exact DichotomyW.ChainAt.push hcY (by omega) hmF c₂ c₃ (by omega)
  · rw [hDl, hhP]
    exact DichotomyW.ChainAt.push hcP (by omega) hmF c₄ c₅ (by omega)
  · rw [hDl] at he
    rcases Nat.lt_succ_iff_lt_or_eq.1 he with he' | he'
    · have hg : (dedupUpTo K (i + 1))[e] = (dedupUpTo K i)[e] := by
        simp only [hD]
        rw [List.getElem_append_left he']
      rw [hg, Function.update_of_ne (Nat.ne_of_lt he'), Function.update_of_ne (Nat.ne_of_lt he')]
      exact ⟨vecAt_mono ((hent e he').1.mono_mem hmF) (by omega),
        ((hent e he').2.mono_mem hmF).mono (by omega)⟩
    · subst he'
      have hg : (dedupUpTo K (i + 1))[(dedupUpTo K i).length] = K[i] := by
        simp only [hD]
        rw [List.getElem_append_right (le_refl _)]
        simp
      rw [hg, Function.update_self, Function.update_self]
      refine ⟨hKi, by omega, by rw [c₀]; exact hKi, ?_⟩
      rw [show F + X.length + 2 + 1 = F + X.length + 3 by omega, c₁]
      exact Proj.vecListAt_mono (hV₁.mono_mem hmem) (by omega)

/-- **One index.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 194) {n : ℕ} {X K : List (Vec n)}
    {F₀ pK ℓ' Fend : ℕ} {m₀ : ℕ → ℕ} (hlen : K.length = X.length)
    (hpx : VecListAt w m₀ (x.regs px) X.get F₀) (hpk : VecListAt w m₀ pK K.get F₀)
    (hKd : ∀ u ∈ K, ∀ k, ratDigits w (u k) ≤ ℓ')
    (hFend : F₀ + X.length * (X.length + 8) + KeyFilterW.alloc X.length ℓ' ≤ Fend)
    (hfit : Fits w Fend) (y : Data 194)
    (hy : Inv w x X K F₀ pK (X.length + 8) m₀ (y.regs ii) y) (hlt : y.regs ii < X.length) :
    ∃ y', ExecWithin w body y y' (bodyTime n X.length ℓ') ∧
      Inv w x X K F₀ pK (X.length + 8) m₀ (y.regs ii + 1) y' ∧ y'.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  have hy' := hy
  obtain ⟨g_pg, g_pe, g_px, g_beta, g_half, g_one, g_two, g_zero, g_pk, g_len, g_dim, hF₀, hFi,
    g_cnt, g_mem, vY, vP, hcY, hcP, hent⟩ := hy'
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF₀ hFi
  have hiK : i < K.length := by omega
  have hiA : i * (X.length + 8) + (X.length + 8) ≤ X.length * (X.length + 8) := by
    have := Nat.mul_le_mul_right (X.length + 8) (show i + 1 ≤ X.length by omega)
    rw [Nat.succ_mul] at this; omega
  have hkal : KeyFilterW.alloc X.length ℓ' = X.length + 2 + VecEqW.alloc ℓ' := rfl
  have hbt : bodyTime n X.length ℓ' = KeyFilterW.time n X.length ℓ' + 40 := rfl
  -- the operands, valid below `F`
  have hmF : ∀ a < F₀, y.mem a = m₀ a := g_mem
  have hX : VecListAt w y.mem (x.regs px) X.get F :=
    Proj.vecListAt_mono (hpx.mono_mem hmF) hF₀
  have hK : VecListAt w y.mem pK K.get F := Proj.vecListAt_mono (hpk.mono_mem hmF) hF₀
  have hpkf : pK + 1 + K.length < F₀ := hpk.1
  unfold body
  wram_exec [hF, g_px, g_pk, hi, g_beta]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bK KeyFilterW.px) = x.regs px := by subst hx₁; wram_simp [g_px]
  have a₂ : x₁.regs (bK KeyFilterW.pk) = pK := by subst hx₁; wram_simp [g_pk]
  have a₃ : x₁.regs (bK KeyFilterW.ii) = i := by subst hx₁; wram_simp [hi]
  have a₄ : x₁.regs (bK KeyFilterW.beta) = radix w := by subst hx₁; wram_simp [g_beta]
  have a₅ : x₁.regs (bK KeyFilterW.frontier) = F := by subst hx₁; wram_simp [hF]
  have g₁ : ∀ q : Fin 194, 170 ≤ q.val → q ≠ sav → x₁.regs q = y.regs q := by
    intro q hq h₁
    have n₁ : q ≠ kPx := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ kPk := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ kIi := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ kBeta := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ kFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have x₁sav : x₁.regs sav = F := by subst hx₁; wram_simp [hF]
  wram_call (KeyFilterW.exec hw (x₁.comap bK) (X := X) (K := K) (i := i) (f := F) (ℓ := ℓ')
    hlen hiK a₄ a₅ a₃
    (by show VecListAt w x₁.mem (x₁.regs (bK KeyFilterW.px)) _ _; rw [a₁, em₁]; exact hX)
    (by show VecListAt w x₁.mem (x₁.regs (bK KeyFilterW.pk)) _ _; rw [a₂, em₁]; exact hK)
    hKd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hV₁, hdup₁, hfr₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hres₁' : y₁.regs kRes = F := hres₁
  have hfr₁' : y₁.regs kFrontier = F + X.length + 2 := hfr₁
  have hdup₁' : y₁.regs kDup = if K[i] ∈ K.drop (i + 1) then 1 else 0 := hdup₁
  have hV₁' : VecListAt w y₁.mem F (keyFilter X K K[i]).get (F + X.length + 2) := by
    rw [← hfr₁']; exact hV₁
  have k₁ : ∀ q : Fin 194, 170 ≤ q.val → q ≠ sav → y₁.regs q = y.regs q :=
    fun q hq h₁ => by rw [hout₁ q (natBank_ne _ (le_trans (by norm_num) hq)), g₁ q hq h₁]
  have y₁sav : y₁.regs sav = F := by
    rw [hout₁ sav (natBank_ne _ (by decide)), x₁sav]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide) (by decide), g_zero]
  have y₁ii : y₁.regs ii = i := by rw [k₁ ii (by decide) (by decide), hi]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
  by_cases hd : K[i] ∈ K.drop (i + 1)
  · -- a later occurrence: no new label, the frontier is reset
    have hd' : y₁.regs kDup ≠ 0 := by rw [hdup₁', ite_eq_left hd]; norm_num
    have hfi : Fits w (i + 1) := hfit.of_le (by omega)
    wram_exec [hd', y₁zero, y₁sav, y₁ii, y₁one]
    refine ⟨inv_dup hiK hy hF hd (fun q hq h₁ h₂ h₃ h₄ => ?_) ?_ (fun a ha => ?_), by wram_simp⟩
    · wram_simp; exact k₁ q hq h₁
    · wram_simp
    · wram_simp; exact hm₁ a ha
  · -- the last occurrence: a new label
    have hd' : y₁.regs kDup = 0 := by rw [hdup₁', ite_eq_right hd]
    have y₁pk : y₁.regs pk = pK := by rw [k₁ pk (by decide) (by decide), g_pk]
    have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide) (by decide), g_two]
    have y₁cnt : y₁.regs cnt = y.regs cnt := k₁ cnt (by decide) (by decide)
    have y₁hY : y₁.regs hY = y.regs hY := k₁ hY (by decide) (by decide)
    have y₁hP : y₁.regs hP = y.regs hP := k₁ hP (by decide) (by decide)
    have hcnt : y.regs cnt < X.length := by
      rw [g_cnt]
      have := length_dedupUpTo_le K i
      omega
    have hxk : y₁.mem (pK + 2 + i) = m₀ (pK + 2 + i) := by
      rw [hm₁ _ (by omega), g_mem _ (by omega)]
    have hf₁ : Fits w (F + X.length + 8) := hfit.of_le (by omega)
    have hf₂ : Fits w (pK + 2 + i) := hfit.of_le (by omega)
    have hf₃ : Fits w (pK + 2) := hfit.of_le (by omega)
    have hf₄ : Fits w (y.regs cnt + 1) := hfit.of_le (by omega)
    have hfi : Fits w (i + 1) := hfit.of_le (by omega)
    have hf₅ : ∀ c, c ≤ 8 → Fits w (F + X.length + c) := fun c hc => hfit.of_le (by omega)
    have f2 := hf₅ 2 (by omega)
    have f3 := hf₅ 3 (by omega)
    have f4 := hf₅ 4 (by omega)
    have f5 := hf₅ 5 (by omega)
    have f6 := hf₅ 6 (by omega)
    have f7 := hf₅ 7 (by omega)
    wram_exec [hd', y₁zero, hres₁', hfr₁', y₁pk, y₁two, y₁ii, hxk, y₁one, y₁hY, y₁hP, y₁cnt]
    refine ⟨inv_new hiK hy hF hd hpk hm₁ hV₁' (fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => ?_)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun a ha => ?_), by wram_simp⟩
    all_goals wram_simp
    exact k₁ q hq h₁

/-- The labels as a list: an array of the values of a chain is the list of the labels. -/
theorem vecListAt_of_chain {w : ℕ} {m : ℕ → ℕ} {q F : ℕ} {n : ℕ} {L : List (Vec n)}
    {v : ℕ → ℕ} (hq : q + 1 + L.length < F) (h₀ : m q = L.length) (h₁ : m (q + 1) = n)
    (hv : ∀ e < L.length, m (q + 2 + e) = v e)
    (hent : ∀ (e : ℕ) (he : e < L.length), VecAt w m (v e) L[e] F) : VecListAt w m q L.get F :=
  ⟨hq, h₀, h₁, fun j => by rw [hv j j.2, List.get_eq_getElem]; exact hent j j.2⟩

/-- The pieces as a table: an array of the values of a chain is the table of the pieces. -/
theorem pieceTabAt_of_chain {w : ℕ} {m : ℕ → ℕ} {q F : ℕ} {n : ℕ}
    {L : List (Vec n × List (Vec n))} {v : ℕ → ℕ} (hq : q + L.length < F) (h₀ : m q = L.length)
    (hv : ∀ e < L.length, m (q + 1 + e) = v e)
    (hent : ∀ (e : ℕ) (he : e < L.length), PieceAt w m (v e) L[e] F) : PieceTabAt w m q L F :=
  ⟨hq, h₀, fun e he => by rw [hv e he]; exact hent e he⟩

set_option maxHeartbeats 2000000 in
/-- **The arrays from the chains.** With chains of `L` labels (at `hY`) and pieces (at `hP`)
below the frontier `F`, `back` writes the labels `Ys` (`VecListAt`, header `[L, n]`) at `resY` and
the pieces `Ps` (`PieceTabAt`, header `[L]`) at `resP`, leaving the frontier at `F + 2 L + 3`. -/
theorem back_exec {w : ℕ} (x : Data 194) {n L F : ℕ} {Ys : List (Vec n)}
    {Ps : List (Vec n × List (Vec n))} {vY vP : ℕ → ℕ} (hYl : Ys.length = L)
    (hPl : Ps.length = L) (hF : x.regs frontier = F) (hcnt : x.regs cnt = L)
    (hdim : x.regs dim = n) (hone : x.regs one = 1)
    (hcY : DichotomyW.ChainAt x.mem L (x.regs hY) vY F)
    (hcP : DichotomyW.ChainAt x.mem L (x.regs hP) vP F)
    (hYe : ∀ (e : ℕ) (he : e < Ys.length), VecAt w x.mem (vY e) Ys[e] F)
    (hPe : ∀ (e : ℕ) (he : e < Ps.length), PieceAt w x.mem (vP e) Ps[e] F)
    (hfit : Fits w (F + 2 * L + 4)) :
    ∃ y, ExecWithin w back x y (2 * DichotomyW.ChainToArray.time L + 30) ∧
      VecListAt w y.mem (y.regs resY) Ys.get (y.regs frontier) ∧
      PieceTabAt w y.mem (y.regs resP) Ps (y.regs frontier) ∧
      y.regs frontier = F + 2 * L + 3 ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 194, 10 ≤ q.val → q ≠ resY → q ≠ resP → q ≠ t → q ≠ frontier →
        y.regs q = x.regs q := by
  have f1 : Fits w (F + 1) := hfit.of_le (by omega)
  have f2 : Fits w (F + 1 + 1) := hfit.of_le (by omega)
  have f3 : Fits w (F + 2 + L) := hfit.of_le (by omega)
  have f4 : Fits w (F + 2 + L + 1) := hfit.of_le (by omega)
  unfold back
  wram_exec [hF, hcnt, hdim, hone]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ a < F, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have c₀ : x₁.mem F = L := by subst hx₁; wram_simp
  have c₁ : x₁.mem (F + 1) = n := by subst hx₁; wram_simp
  have r₁ : ∀ q : Fin 194, 10 ≤ q.val → q ≠ resY → q ≠ t → q ≠ frontier →
      x₁.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ cHd := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ cCnt := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ cFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have a₁ : x₁.regs (bC DichotomyW.ChainToArray.hd) = x.regs hY := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bC DichotomyW.ChainToArray.cnt) = L := by subst hx₁; wram_simp [hcnt]
  have a₃ : x₁.regs (bC DichotomyW.ChainToArray.frontier) = F + 2 := by
    subst hx₁; wram_simp [hF]
  wram_call (DichotomyW.ChainToArray.exec (x₁.comap bC) (v := vY) (h := x.regs hY) (N := L)
    (f := F + 2) a₁ a₂ a₃
    ((hcY.mono_mem fun a ha => em₁ a ha).mono (by omega)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨-, hfr₁, hval₁, hmem₁⟩, hout₁⟩
  have hfr₁' : y₁.regs cFrontier = F + 2 + L := hfr₁
  have k₁ : ∀ q : Fin 194, 10 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have y₁cnt : y₁.regs cnt = L := by
    rw [k₁ cnt (by decide), r₁ cnt (by decide) (by decide) (by decide) (by decide), hcnt]
  have y₁one : y₁.regs one = 1 := by
    rw [k₁ one (by decide), r₁ one (by decide) (by decide) (by decide) (by decide), hone]
  have y₁hP : y₁.regs hP = x.regs hP := by
    rw [k₁ hP (by decide), r₁ hP (by decide) (by decide) (by decide) (by decide)]
  have hm₁ : ∀ a < F + 2, y₁.mem a = x₁.mem a := hmem₁
  wram_exec [hfr₁', y₁cnt, y₁one, y₁hP]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : ∀ a < F + 2 + L, x₂.mem a = y₁.mem a := fun a ha => by subst hx₂; wram_simp
  have c₂ : x₂.mem (F + 2 + L) = L := by subst hx₂; wram_simp
  have r₂ : ∀ q : Fin 194, 10 ≤ q.val → q ≠ resP → q ≠ frontier → x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂
    have n₁ : q ≠ cHd := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ cCnt := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ cFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have hmx₂ : ∀ a < F, x₂.mem a = x.mem a := fun a ha => by
    rw [em₂ a (by omega), hm₁ a (by omega), em₁ a ha]
  have b₁ : x₂.regs (bC DichotomyW.ChainToArray.hd) = x.regs hP := by
    subst hx₂; wram_simp [y₁hP]
  have b₂ : x₂.regs (bC DichotomyW.ChainToArray.cnt) = L := by subst hx₂; wram_simp [y₁cnt]
  have b₃ : x₂.regs (bC DichotomyW.ChainToArray.frontier) = F + 2 + L + 1 := by
    subst hx₂; wram_simp [hfr₁']
  wram_call (DichotomyW.ChainToArray.exec (x₂.comap bC) (v := vP) (h := x.regs hP) (N := L)
    (f := F + 2 + L + 1) b₁ b₂ b₃
    ((hcP.mono_mem fun a ha => hmx₂ a ha).mono (by omega)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨-, hfr₂, hval₂, hmem₂⟩, hout₂⟩
  have hfr₂' : y₂.regs cFrontier = F + 2 + L + 1 + L := hfr₂
  have k₂ : ∀ q : Fin 194, 10 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have hm₂ : ∀ a < F + 2 + L + 1, y₂.mem a = x₂.mem a := hmem₂
  have hmF : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by
    rw [hm₂ a (by omega), hmx₂ a ha]
  have y₂resY : y₂.regs resY = F := by
    rw [k₂ resY (by decide), r₂ resY (by decide) (by decide) (by decide), k₁ resY (by decide)]
    subst hx₁; wram_simp [hF]
  have y₂resP : y₂.regs resP = F + 2 + L := by
    rw [k₂ resP (by decide)]; subst hx₂; wram_simp [hfr₁']
  have d₀ : y₂.mem F = Ys.length := by
    rw [hm₂ F (by omega), em₂ F (by omega), hm₁ F (by omega), c₀, hYl]
  have d₁ : y₂.mem (F + 1) = n := by
    rw [hm₂ (F + 1) (by omega), em₂ (F + 1) (by omega), hm₁ (F + 1) (by omega), c₁]
  have d₂ : ∀ e < Ys.length, y₂.mem (F + 2 + e) = vY e := fun e he => by
    rw [hm₂ _ (by omega), em₂ _ (by omega), hval₁ e (by omega)]
  have d₃ : y₂.mem (F + 2 + L) = Ps.length := by rw [hm₂ _ (by omega), c₂, hPl]
  have d₄ : ∀ e < Ps.length, y₂.mem (F + 2 + L + 1 + e) = vP e := fun e he =>
    hval₂ e (by omega)
  have hYv : VecListAt w y₂.mem F Ys.get (F + 2 + L + 1 + L) :=
    vecListAt_of_chain (by omega) d₀ d₁ d₂ fun e he =>
      RatVec.vecAt_mono ((hYe e he).mono_mem fun a ha => hmF a ha) (by omega)
  have hPv : PieceTabAt w y₂.mem (F + 2 + L) Ps (F + 2 + L + 1 + L) :=
    pieceTabAt_of_chain (by omega) d₃ d₄ fun e he =>
      ((hPe e he).mono_mem fun a ha => hmF a ha).mono (by omega)
  wram_exec [hfr₂']
  refine ⟨?_, ?_, by wram_simp; omega, fun a ha => by wram_simp; exact hmF a ha, ?_⟩
  · wram_simp
    rw [y₂resY]
    exact hYv
  · wram_simp
    rw [y₂resP]
    exact hPv
  · intro q hq h₁ h₂ h₃ h₄
    wram_simp
    rw [k₂ q hq, r₂ q hq h₂ h₄, k₁ q hq, r₁ q hq h₁ h₃ h₄]

set_option maxHeartbeats 4000000 in
/-- **The labels and the pieces of one side.** For `w ≥ 2`, a Gram matrix `G` at `pg` (`MatAt`),
a basis `Eb` at `pe` and a configuration `X` at `px` (`VecListAt`), all below the frontier `f`,
the radix in `beta`, `w / 2` in `half`, entries of `G`, `Eb`, `X` of at most `β` bits and `ℓ`
digits, entries of the projections `X.map (projF G Eb)` of at most `ℓ'` digits, and
`f + alloc n |X| |Eb| β ℓ ℓ'` fitting a word, the program leaves in `resY` the address of the
labels `labelsF G Eb X` (`VecListAt`) and in `resP` that of the piece table `pieceTab G Eb X`
(`PieceTabAt`, each label with its fiber), within `time n |X| |Eb| β ℓ ℓ'` instructions. Memory
below `f` and the registers `pg`, `pe`, `px`, `beta`, `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 194) {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}
    {Eb X : List (Vec n)} {f β ℓ ℓ' : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hpg : MatAt w x.mem (x.regs pg) G f) (hpe : VecListAt w x.mem (x.regs pe) Eb.get f)
    (hpx : VecListAt w x.mem (x.regs px) X.get f)
    (hGb : ∀ i j, ratBits (G i j) ≤ β) (hGd : ∀ i j, ratDigits w (G i j) ≤ ℓ)
    (hEb : ∀ v ∈ Eb, ∀ i, ratBits (v i) ≤ β) (hEd : ∀ v ∈ Eb, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hXb : ∀ v ∈ X, ∀ i, ratBits (v i) ≤ β) (hXd : ∀ v ∈ X, ∀ i, ratDigits w (v i) ≤ ℓ)
    (hKd : ∀ v ∈ X.map (projF G Eb), ∀ k, ratDigits w (v k) ≤ ℓ')
    (hfit : Fits w (f + alloc n X.length Eb.length β ℓ ℓ')) :
    ∃ y, ExecWithin w program x y (time n X.length Eb.length β ℓ ℓ') ∧
      VecListAt w y.mem (y.regs resY) (labelsF G Eb X).get (y.regs frontier) ∧
      PieceTabAt w y.mem (y.regs resP) (pieceTab G Eb X) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n X.length Eb.length β ℓ ℓ' ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pg = x.regs pg ∧ y.regs pe = x.regs pe ∧
      y.regs px = x.regs px ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  set K := X.map (projF G Eb) with hKdef
  have hKl : K.length = X.length := List.length_map _
  obtain ⟨pX, hpX⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  have hpx' := hpx
  rw [hpX] at hpx'
  obtain ⟨hpxf, hXl, hXn, -⟩ := hpx'
  have hal : alloc n X.length Eb.length β ℓ ℓ' = ProjFListW.alloc n X.length Eb.length β ℓ +
      X.length * (X.length + 8) + KeyFilterW.alloc X.length ℓ' + 2 * X.length + 10 := rfl
  have htm : time n X.length Eb.length β ℓ ℓ' = ProjFListW.time n X.length Eb.length β ℓ +
      X.length * (bodyTime n X.length ℓ' + 2) + 2 * DichotomyW.ChainToArray.time X.length + 60 :=
    rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfp1 : Fits w (pX + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bL ProjFListW.pg) = x.regs pg := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bL ProjFListW.pb) = x.regs px := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bL ProjFListW.pw) = x.regs pe := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bL ProjFListW.beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have a₅ : x₁.regs (bL ProjFListW.half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have a₆ : x₁.regs (bL ProjFListW.frontier) = f := by subst hx₁; wram_simp [hf]
  have g₁ : ∀ q : Fin 194, 170 ≤ q.val → q ≠ one → q ≠ two → q ≠ zero →
      x₁.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ lPg := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ lPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ lPw := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ lBeta := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ lHalf := fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ lFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  wram_call (ProjFListW.exec hw (x₁.comap bL) (G := G) (B := X) (W := Eb) (f := f) (β := β)
    (ℓ := ℓ) a₄ a₅ a₆
    (by show MatAt w x₁.mem (x₁.regs (bL ProjFListW.pg)) G f; rw [a₁, em₁]; exact hpg)
    (by show VecListAt w x₁.mem (x₁.regs (bL ProjFListW.pb)) X.get f; rw [a₂, em₁]; exact hpx)
    (by show VecListAt w x₁.mem (x₁.regs (bL ProjFListW.pw)) Eb.get f; rw [a₃, em₁]; exact hpe)
    hGb hGd hXb hXd hEb hEd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hK₁, hfr₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₀, hF₀⟩ : ∃ F, y₁.regs lFrontier = F := ⟨_, rfl⟩
  have hres₁' : y₁.regs lRes = f := hres₁
  have hK₁' : VecListAt w y₁.mem f K.get F₀ := by
    have h := ProjFListW.vecListAt_map (B := X) (W := Eb) (G := G) hK₁
    rw [show y₁.regs (bL ProjFListW.frontier) = F₀ from hF₀] at h
    exact h
  have hfr₁' : F₀ ≤ f + ProjFListW.alloc n X.length Eb.length β ℓ := hF₀ ▸ hfr₁
  have hF₀f : f + 1 + K.length < F₀ := hK₁'.1
  have k₁ : ∀ q : Fin 194, 170 ≤ q.val → q ≠ one → q ≠ two → q ≠ zero → y₁.regs q = x.regs q :=
    fun q hq h₁ h₂ h₃ => by rw [hout₁ q (natBank_ne _ hq), g₁ q hq h₁ h₂ h₃]
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁one : y₁.regs one = 1 := by rw [hout₁ one (natBank_ne _ (by decide)), x₁one]
  have y₁two : y₁.regs two = 2 := by rw [hout₁ two (natBank_ne _ (by decide)), x₁two]
  have y₁zero : y₁.regs zero = 0 := by rw [hout₁ zero (natBank_ne _ (by decide)), x₁zero]
  have y₁px : y₁.regs px = pX := by
    rw [k₁ px (by decide) (by decide) (by decide) (by decide), hpX]
  have hXl₁ : y₁.mem pX = X.length := by rw [hm₁ _ (by omega), hXl]
  have hXn₁ : y₁.mem (pX + 1) = n := by rw [hm₁ _ (by omega), hXn]
  wram_exec [hres₁', hF₀, y₁px, hXl₁, y₁one, hXn₁]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hx₂i : x₂.regs ii = 0 := by subst hx₂; wram_simp
  have hX₀ : VecListAt w y₁.mem (x.regs px) X.get F₀ :=
    Proj.vecListAt_mono (hpx.mono_mem hm₁) (by omega)
  have hInv₀ : Inv w x X K F₀ f (X.length + 8) y₁.mem (x₂.regs ii) x₂ := by
    rw [hx₂i]
    have r : ∀ q : Fin 194, 170 ≤ q.val → q ≠ pk → q ≠ frontier → q ≠ len → q ≠ t → q ≠ dim →
        q ≠ cnt → q ≠ hY → q ≠ hP → q ≠ ii → x₂.regs q = y₁.regs q := by
      intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉; subst hx₂; wram_simp
    have v₁ : x₂.regs pk = f := by subst hx₂; wram_simp [hres₁']
    have v₂ : x₂.regs frontier = F₀ := by subst hx₂; wram_simp [hF₀]
    have v₃ : x₂.regs len = X.length := by subst hx₂; wram_simp [y₁px, hXl₁]
    have v₄ : x₂.regs dim = n := by subst hx₂; wram_simp [y₁px, y₁one, hXn₁]
    have v₅ : x₂.regs cnt = 0 := by subst hx₂; wram_simp
    have r' : ∀ q : Fin 194, q ∈ [pg, pe, px, beta, half, one, two, zero] →
        x₂.regs q = y₁.regs q := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact r _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, v₁, v₃, v₄, by rw [v₂], by rw [v₂]; omega,
      by rw [v₅]; rfl, fun a ha => by rw [em₂], fun _ => 0, fun _ => 0, trivial, trivial,
      fun e he => absurd he (by simp [dedupUpTo])⟩
    · rw [r' pg (by simp), k₁ pg (by decide) (by decide) (by decide) (by decide)]
    · rw [r' pe (by simp), k₁ pe (by decide) (by decide) (by decide) (by decide)]
    · rw [r' px (by simp), k₁ px (by decide) (by decide) (by decide) (by decide)]
    · rw [r' beta (by simp), k₁ beta (by decide) (by decide) (by decide) (by decide), hbeta]
    · rw [r' half (by simp), k₁ half (by decide) (by decide) (by decide) (by decide), hhalf]
    · rw [r' one (by simp), y₁one]
    · rw [r' two (by simp), y₁two]
    · rw [r' zero (by simp), y₁zero]
  have hFend : F₀ + X.length * (X.length + 8) + KeyFilterW.alloc X.length ℓ' ≤
      f + alloc n X.length Eb.length β ℓ ℓ' := by rw [hal]; omega
  have hKd' : ∀ u ∈ K, ∀ k, ratDigits w (u k) ≤ ℓ' := hKd
  obtain ⟨y₂, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := len)
    (N := X.length) (body := body) (Inv w x X K F₀ f (X.length + 8) y₁.mem)
    (fun y hy => hy.2.2.2.2.2.2.2.2.2.1)
    (body_exec hw x (n := n) (X := X) (K := K) (F₀ := F₀) (pK := f) (ℓ' := ℓ')
      (Fend := f + alloc n X.length Eb.length β ℓ ℓ') (m₀ := y₁.mem) hKl hX₀ hK₁' hKd' hFend
      hfit) (by omega) hInv₀
  rw [hx₂i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pg, g_pe, g_px, g_beta, g_half, g_one, g_two, g_zero, -, -, g_dim, hlo₂, hhi₂,
    g_cnt, g_mem₂, vY, vP, hcY, hcP, hent⟩ := hPy
  have hDL : dedupUpTo K X.length = labelsF G Eb X := by
    rw [labelsF_eq_dedupUpTo]
  rw [hDL] at g_cnt hcY hcP hent
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hlo₂ hhi₂ hcY hcP hent
  have hLl : (labelsF G Eb X).length ≤ X.length := by
    rw [← hDL]; exact length_dedupUpTo_le K X.length
  have hf₆ : Fits w (F₂ + 2 * (labelsF G Eb X).length + 4) :=
    hfit.of_le (by rw [hal]; omega)
  have hlP : (pieceTab G Eb X).length = (labelsF G Eb X).length := List.length_map _
  have hPe : ∀ (e : ℕ) (he : e < (pieceTab G Eb X).length),
      PieceAt w y₂.mem (vP e) (pieceTab G Eb X)[e] F₂ := by
    intro e he
    have he' : e < (labelsF G Eb X).length := hlP ▸ he
    have h := (hent e he').2
    rw [List.getElem_map]
    rw [← fiberF_eq_keyFilter] at h
    exact h
  wram_call (back_exec y₂ (Ys := labelsF G Eb X) (Ps := pieceTab G Eb X) rfl hlP hF₂ g_cnt g_dim
    g_one hcY hcP (fun e he => (hent e he).1) hPe hf₆) with y₃ ⟨hY₃, hP₃, hfr₃, hmem₃, hr₃⟩
  have hct : DichotomyW.ChainToArray.time (labelsF G Eb X).length ≤
      DichotomyW.ChainToArray.time X.length := by
    unfold DichotomyW.ChainToArray.time; omega
  have hmx : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hmem₃ a (by omega), g_mem₂ a (by omega), hm₁ a ha]
  refine ⟨by rw [htm]; omega, hY₃, hP₃, by omega, by rw [hfr₃, hal]; omega, hmx, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [hr₃ pg (by decide) (by decide) (by decide) (by decide) (by decide), g_pg]
  · rw [hr₃ pe (by decide) (by decide) (by decide) (by decide) (by decide), g_pe]
  · rw [hr₃ px (by decide) (by decide) (by decide) (by decide) (by decide), g_px]
  · rw [hr₃ beta (by decide) (by decide) (by decide) (by decide) (by decide), g_beta]
  · rw [hr₃ half (by decide) (by decide) (by decide) (by decide) (by decide), g_half]

end SideW

/-! ### The relabeled target labels: `BwdW` -/

/-- **`γ⁻¹ y'` from the coordinate system**: `step4BwdF C y'` is the combination of the basis
`C.src` with the solution of `coordSys C.rep y'`, or `0` without a solution. -/
theorem step4BwdF_eq (C : CosetF n n') (y' : Vec n') :
    step4BwdF C y' = match (ratSolve (coordSys C.rep y')).solution with
      | some s => ∑ i : Fin C.d, s.getD i 0 • C.src i
      | none => 0 := by
  unfold step4BwdF linApplyF
  rw [coordsIn_eq_map_solution]
  cases (ratSolve (coordSys C.rep y')).solution <;> rfl

namespace BwdW

open RatVec

/-- Bank register `RatSolveW.pa`. -/
abbrev sPa : Fin 142 := 111
/-- Bank register `RatSolveW.pb`. -/
abbrev sPb : Fin 142 := 112
/-- Bank register `RatSolveW.beta`. -/
abbrev sBeta : Fin 142 := 113
/-- Bank register `RatSolveW.half`. -/
abbrev sHalf : Fin 142 := 114
/-- Bank register `RatSolveW.frontier`. -/
abbrev sFrontier : Fin 142 := 115
/-- Bank register `RatSolveW.res`. -/
abbrev sRes : Fin 142 := 116
/-- Bank register `RatSolveW.flag`. -/
abbrev sFlag : Fin 142 := 117
/-- Bank register `LinComb.pv`. -/
abbrev lPv : Fin 142 := 90
/-- Bank register `LinComb.pc`. -/
abbrev lPc : Fin 142 := 91
/-- Bank register `LinComb.beta`. -/
abbrev lBeta : Fin 142 := 92
/-- Bank register `LinComb.half`. -/
abbrev lHalf : Fin 142 := 93
/-- Bank register `LinComb.frontier`. -/
abbrev lFrontier : Fin 142 := 94
/-- Bank register `LinComb.res`. -/
abbrev lRes : Fin 142 := 95
/-- Bank register `ZeroVecW.len`. -/
abbrev zLen : Fin 142 := 0
/-- Bank register `ZeroVecW.frontier`. -/
abbrev zFrontier : Fin 142 := 1
/-- Bank register `ZeroVecW.res`. -/
abbrev zRes : Fin 142 := 2
/-- Bank register `ColTableW.pv`. -/
abbrev tPv : Fin 142 := 0
/-- Bank register `ColTableW.frontier`. -/
abbrev tFrontier : Fin 142 := 1
/-- Bank register `ColTableW.res`. -/
abbrev tRes : Fin 142 := 2
/-- Bank register `ChainToArray.hd`. -/
abbrev aHd : Fin 142 := 0
/-- Bank register `ChainToArray.cnt`. -/
abbrev aCnt : Fin 142 := 1
/-- Bank register `ChainToArray.frontier`. -/
abbrev aFrontier : Fin 142 := 2
/-- Address of the coset `C` (preserved). -/
abbrev pc : Fin 142 := 124
/-- Address of the list `L` of target labels (preserved). -/
abbrev pl : Fin 142 := 125
/-- The radix (preserved). -/
abbrev beta : Fin 142 := 126
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 142 := 127
/-- The frontier. -/
abbrev frontier : Fin 142 := 128
/-- Output: the address of the list `L.map (step4BwdF C)`. -/
abbrev res : Fin 142 := 129
/-- Constant one. -/
abbrev one : Fin 142 := 130
/-- Constant two. -/
abbrev two : Fin 142 := 131
/-- The number of labels. -/
abbrev len : Fin 142 := 132
/-- The loop index. -/
abbrev ii : Fin 142 := 133
/-- The chain of the results. -/
abbrev hd : Fin 142 := 134
/-- The column table of `C.rep`. -/
abbrev tT : Fin 142 := 135
/-- The address of `C.src`. -/
abbrev psrc : Fin 142 := 136
/-- The dimension `n`. -/
abbrev dim : Fin 142 := 137
/-- Scratch. -/
abbrev t : Fin 142 := 138
/-- Scratch. -/
abbrev s : Fin 142 := 139
/-- The address of the current result. -/
abbrev u : Fin 142 := 140
/-- The flag of the solver. -/
abbrev fl : Fin 142 := 141

/-- The bank of `RatSolveW`. -/
abbrev bS : Fin 124 → Fin 142 := natBank (by norm_num)
/-- The bank of `LinComb`. -/
abbrev bL : Fin 106 → Fin 142 := natBank (by norm_num)
/-- The bank of `ZeroVecW` and `ChainToArray`. -/
abbrev bZ : Fin 10 → Fin 142 := natBank (by norm_num)
/-- The bank of `ColTableW`. -/
abbrev bT : Fin 16 → Fin 142 := natBank (by norm_num)

/-- One label `y' = L[i]`: the system `coordSys C.rep y'` (`RatSolveW`), then the combination of
`C.src` with its solution (`LinComb`) or the zero vector (`ZeroVecW`), pushed on the chain. -/
def body : Code .standard 142 := ram[
  t ← pl + two; t ← t + ii; t ← *t;
  sPa ← tT; sPb ← t; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪RatSolveW.program.rename bS⟫;
  frontier ← sFrontier; fl ← sFlag;
  if fl = one then [
    s ← sRes; lPv ← psrc; lPc ← s; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
    ⟪LinComb.program.rename bL⟫;
    u ← lRes; frontier ← lFrontier ]
  else [
    zLen ← dim; zFrontier ← frontier;
    ⟪ZeroVecW.program.rename bZ⟫;
    u ← zRes; frontier ← zFrontier ];
  t ← frontier; *t ← u; s ← t + one; *s ← hd; hd ← t; frontier ← s + one;
  ii ← ii + one ]

/-- **The relabeled target labels** `L.map (step4BwdF C)`: the column table of `C.rep`
(`ColTableW`), `body` for every label, and the list `[|L|, n, …]` from the chain
(`ChainToArray`). -/
def program : Code .standard 142 := ram[
  one ← #1; two ← #2;
  t ← pc + one; psrc ← *t; t ← pc + two; t ← *t;
  tPv ← t; tFrontier ← frontier;
  ⟪ColTableW.program.rename bT⟫;
  tT ← tRes; frontier ← tFrontier;
  t ← psrc + one; dim ← *t;
  len ← *pl; hd ← #0; ii ← #0;
  while ii < len do [ ⟪body⟫ ];
  res ← frontier; *res ← len; t ← res + one; *t ← dim; frontier ← t + one;
  aHd ← hd; aCnt ← len; aFrontier ← frontier;
  ⟪DichotomyW.ChainToArray.program.rename bZ⟫;
  frontier ← aFrontier ]

/-- The instruction bound of one label, for dimensions `n`, `n'`, rank `d`, input entries with
numerators and denominators at most `2 ^ b` and basis entries of at most `β ≥ 2 relK n' d b` bits. -/
def stepTime (n n' d b β : ℕ) : ℕ :=
  RatSolveW.time n' d b (relK n' d b) + LinComb.time n d β β + ZeroVecW.time n + 40

/-- The cells allocated by one label. -/
def stepAlloc (n n' d b β : ℕ) : ℕ :=
  RatSolveW.alloc n' d b (relK n' d b) + LinComb.alloc n d β β + ZeroVecW.alloc n + 2

/-- The instruction bound, for `k` labels. -/
def time (n n' d b β k : ℕ) : ℕ :=
  ColTableW.time n' d + k * (stepTime n n' d b β + 2) + DichotomyW.ChainToArray.time k + 40

/-- The cells allocated, for `k` labels. -/
def alloc (n n' d b β k : ℕ) : ℕ := ColTableW.alloc n' d + k * stepAlloc n n' d b β + k + 4

/-- The invariant of the loop after `i` labels, for the memory `m₀` and frontier `F₀` after the
column table `T` and the cells `A` of one label: the registers, the frontier, and a chain of `i`
nodes whose values point to `step4BwdF C L[e]`, `e < i`. -/
def Inv (w : ℕ) (x : Data 142) {n n' : ℕ} (C : CosetF n n') (L : List (Vec n'))
    (F₀ T pS A : ℕ) (m₀ : ℕ → ℕ) (i : ℕ) (y : Data 142) : Prop :=
  y.regs pc = x.regs pc ∧ y.regs pl = x.regs pl ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs len = L.length ∧
    y.regs tT = T ∧ y.regs psrc = pS ∧ y.regs dim = n ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + i * A ∧ (∀ a < F₀, y.mem a = m₀ a) ∧
    ∃ v : ℕ → ℕ, DichotomyW.ChainAt y.mem i (y.regs hd) v (y.regs frontier) ∧
      ∀ (e : ℕ) (he : e < L.length), e < i →
        VecAt w y.mem (v e) (step4BwdF C L[e]) (y.regs frontier)

/-- A label pushes its result on the chain. -/
theorem inv_push {w : ℕ} {x : Data 142} {C : CosetF n n'} {L : List (Vec n')} {F₀ T pS A : ℕ}
    {m₀ : ℕ → ℕ} {i F F₁ U : ℕ} (hi : i < L.length) {y y' : Data 142} {m₁ : ℕ → ℕ}
    (hy : Inv w x C L F₀ T pS A m₀ i y) (hF : y.regs frontier = F) (hFF : F ≤ F₁)
    (hFA : F₁ + 2 ≤ F + A)
    (hm₁ : ∀ a < F, m₁ a = y.mem a) (hU : VecAt w m₁ U (step4BwdF C L[i]) F₁)
    (hregs : ∀ q : Fin 142, 124 ≤ q.val → q ≠ frontier → q ≠ fl → q ≠ t → q ≠ s → q ≠ u →
      q ≠ hd → q ≠ ii → y'.regs q = y.regs q)
    (hfr : y'.regs frontier = F₁ + 2) (hhd : y'.regs hd = F₁)
    (c₀ : y'.mem F₁ = U) (c₁ : y'.mem (F₁ + 1) = y.regs hd)
    (hmem : ∀ a < F₁, y'.mem a = m₁ a) :
    Inv w x C L F₀ T pS A m₀ (i + 1) y' := by
  obtain ⟨g_pc, g_pl, g_beta, g_half, g_one, g_two, g_len, g_tT, g_ps, g_dim, hF₀, hFi, g_mem,
    v, hcv, hent⟩ := hy
  rw [hF] at hF₀ hFi hcv hent
  have hmF : ∀ a < F, y'.mem a = y.mem a := fun a ha => by
    rw [hmem a (by omega), hm₁ a ha]
  have r := hregs
  rw [Inv, hfr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by rw [Nat.succ_mul]; omega,
    fun a ha => by rw [hmF a (by omega), g_mem a ha], Function.update v i U, ?_,
    fun e he hei => ?_⟩
  · rw [r pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_pc]
  · rw [r pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_pl]
  · rw [r beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_beta]
  · rw [r half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_half]
  · rw [r one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_one]
  · rw [r two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_two]
  · rw [r len (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_len]
  · rw [r tT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_tT]
  · rw [r psrc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_ps]
  · rw [r dim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g_dim]
  · rw [hhd]
    exact DichotomyW.ChainAt.push hcv hFF hmF c₀ c₁ (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hei with he' | he'
    · rw [Function.update_of_ne (Nat.ne_of_lt he')]
      exact RatVec.vecAt_mono ((hent e he he').mono_mem hmF) (by omega)
    · subst he'
      rw [Function.update_self]
      exact RatVec.vecAt_mono (hU.mono_mem hmem) (by omega)

set_option maxHeartbeats 2000000 in
/-- **One label.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 142) {C : CosetF n n'} {L : List (Vec n')}
    {F₀ T b β Fend : ℕ} {m₀ : ℕ → ℕ}
    (hsrc : VecListAt w m₀ (m₀ (x.regs pc + 1)) C.src F₀) (hL : VecListAt w m₀ (x.regs pl) L.get F₀)
    (hT : RatTableAt w m₀ T (cosetColTable C.rep) F₀)
    (hBb : ∀ k l, (C.rep k l).num.natAbs ≤ 2 ^ b ∧ (C.rep k l).den ≤ 2 ^ b)
    (hYb : ∀ y ∈ L, ∀ l, (y l).num.natAbs ≤ 2 ^ b ∧ (y l).den ≤ 2 ^ b)
    (hSb : ∀ k l, ratBits (C.src k l) ≤ β) (hSd : ∀ k l, ratDigits w (C.src k l) ≤ β)
    (hβ : 2 * relK n' C.d b ≤ β)
    (hFend : F₀ + L.length * stepAlloc n n' C.d b β ≤ Fend) (hfit : Fits w Fend)
    (y : Data 142)
    (hy : Inv w x C L F₀ T (m₀ (x.regs pc + 1)) (stepAlloc n n' C.d b β) m₀ (y.regs ii) y)
    (hlt : y.regs ii < L.length) :
    ∃ y', ExecWithin w body y y' (stepTime n n' C.d b β) ∧
      Inv w x C L F₀ T (m₀ (x.regs pc + 1)) (stepAlloc n n' C.d b β) m₀ (y.regs ii + 1) y' ∧
      y'.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  have hy' := hy
  obtain ⟨g_pc, g_pl, g_beta, g_half, g_one, g_two, g_len, g_tT, g_ps, g_dim, hF₀, hFi, g_mem,
    v, hcv, hent⟩ := hy'
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF₀ hFi
  have hst : stepTime n n' C.d b β = RatSolveW.time n' C.d b (relK n' C.d b) +
      LinComb.time n C.d β β + ZeroVecW.time n + 40 := rfl
  have hsa : stepAlloc n n' C.d b β = RatSolveW.alloc n' C.d b (relK n' C.d b) +
      LinComb.alloc n C.d β β + ZeroVecW.alloc n + 2 := rfl
  have hiA : i * stepAlloc n n' C.d b β + stepAlloc n n' C.d b β ≤
      L.length * stepAlloc n n' C.d b β := by
    have := Nat.mul_le_mul_right (stepAlloc n n' C.d b β) (show i + 1 ≤ L.length by omega)
    rw [Nat.succ_mul] at this; exact this
  obtain ⟨pL, hpL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hpL] at hL g_pl
  have hLf : pL + 1 + L.length < F₀ := hL.1
  -- the operands below `F`
  have hmF : ∀ a < F₀, y.mem a = m₀ a := g_mem
  have hTF : RatTableAt w y.mem T (cosetColTable C.rep) F := (hT.mono_mem hmF).mono hF₀
  have hLi : VecAt w y.mem (m₀ (pL + 2 + i)) L[i] F :=
    RatVec.vecAt_mono ((hL.2.2.2 ⟨i, hlt⟩).mono_mem hmF) hF₀
  have hSF : VecListAt w y.mem (m₀ (x.regs pc + 1)) C.src F :=
    Proj.vecListAt_mono (hsrc.mono_mem hmF) hF₀
  have hyL : y.mem (pL + 2 + i) = m₀ (pL + 2 + i) := hmF _ (by omega)
  have f1 : Fits w (pL + 2) := hfit.of_le (by omega)
  have f2 : Fits w (pL + 2 + i) := hfit.of_le (by omega)
  unfold body
  wram_exec [g_pl, g_two, hi, hyL, g_tT, g_beta, g_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bS RatSolveW.pa) = T := by subst hx₁; wram_simp [g_tT]
  have a₂ : x₁.regs (bS RatSolveW.pb) = m₀ (pL + 2 + i) := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bS RatSolveW.beta) = radix w := by subst hx₁; wram_simp [g_beta]
  have a₄ : x₁.regs (bS RatSolveW.half) = w / 2 := by subst hx₁; wram_simp [g_half]
  have a₅ : x₁.regs (bS RatSolveW.frontier) = F := by subst hx₁; wram_simp [hF]
  have g₁ : ∀ q : Fin 142, 124 ≤ q.val → q ≠ t → x₁.regs q = y.regs q := by
    intro q hq h₁
    have n₁ : q ≠ sPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ sPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ sBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ sHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ sFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  wram_call (ratSolveW_coords_exec hw (x₁.comap bS) (B := C.rep) (y := L[i]) (b := b) (f := F)
    a₃ a₄ a₅ (by show RatTableAt w x₁.mem (x₁.regs (bS RatSolveW.pa)) _ _; rw [a₁, em₁]; exact hTF)
    (by show VecAt w x₁.mem (x₁.regs (bS RatSolveW.pb)) _ _; rw [a₂, em₁]; exact hLi)
    hBb (hYb _ (List.getElem_mem hlt)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hfl₁, hsol₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs sFrontier = F' := ⟨_, rfl⟩
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + RatSolveW.alloc n' C.d b (relK n' C.d b) := hF₁ ▸ hhi₁
  have hfl₁' : y₁.regs sFlag =
      if (ratSolve (coordSys C.rep L[i])).solution.isSome then 1 else 0 := hfl₁
  have k₁ : ∀ q : Fin 142, 124 ≤ q.val → q ≠ t → y₁.regs q = y.regs q :=
    fun q hq h₁ => by rw [hout₁ q (natBank_ne _ hq), g₁ q hq h₁]
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide) (by decide), g_one]
  have y₁ps : y₁.regs psrc = m₀ (x.regs pc + 1) := by
    rw [k₁ psrc (by decide) (by decide), g_ps]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide) (by decide), g_beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide) (by decide), g_half]
  have y₁dim : y₁.regs dim = n := by rw [k₁ dim (by decide) (by decide), g_dim]
  have y₁hd : y₁.regs hd = y.regs hd := k₁ hd (by decide) (by decide)
  have y₁ii : y₁.regs ii = i := by rw [k₁ ii (by decide) (by decide), hi]
  have hcv₁ : DichotomyW.ChainAt y₁.mem i (y.regs hd) v F := by
    rw [hF] at hcv; exact hcv.mono_mem hm₁
  rcases hsl : (ratSolve (coordSys C.rep L[i])).solution with _ | sl
  · -- no solution: the zero vector
    have hfl : y₁.regs sFlag ≠ 1 := by rw [hfl₁', hsl]; simp
    have hz : step4BwdF C L[i] = 0 := by rw [step4BwdF_eq, hsl]
    wram_exec [hF₁, hfl, y₁one, y₁dim]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have b₁ : x₂.regs (bZ ZeroVecW.len) = n := by subst hx₂; wram_simp [y₁dim]
    have b₂ : x₂.regs (bZ ZeroVecW.frontier) = F₁ := by subst hx₂; wram_simp [hF₁]
    have g₂ : ∀ q : Fin 142, 124 ≤ q.val → q ≠ frontier → q ≠ fl → x₂.regs q = y₁.regs q := by
      intro q hq h₁ h₂
      have n₁ : q ≠ zLen := fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ zFrontier := fin_ne_of_lt hq (by decide)
      subst hx₂; wram_simp
    wram_call (ZeroVecW.exec hw (x₂.comap bZ) (k := n) (f := F₁) b₁ b₂
      (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hZ₂, hfr₂, hmem₂, -⟩, hout₂⟩
    have hres₂' : y₂.regs zRes = F₁ := hres₂
    have hfr₂' : y₂.regs zFrontier = F₁ + ZeroVecW.alloc n := hfr₂
    have hZ₂' : VecAt w y₂.mem F₁ (step4BwdF C L[i]) (F₁ + ZeroVecW.alloc n) := by
      rw [hz, ← hfr₂']; exact hZ₂
    have k₂ : ∀ q : Fin 142, 124 ≤ q.val → q ≠ frontier → q ≠ fl → y₂.regs q = y₁.regs q :=
      fun q hq h₁ h₂ => by rw [hout₂ q (natBank_ne _ (le_trans (by norm_num) hq)), g₂ q hq h₁ h₂]
    have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
    have y₂one : y₂.regs one = 1 := by rw [k₂ one (by decide) (by decide) (by decide), y₁one]
    have y₂hd : y₂.regs hd = y.regs hd := by rw [k₂ hd (by decide) (by decide) (by decide), y₁hd]
    have y₂ii : y₂.regs ii = i := by rw [k₂ ii (by decide) (by decide) (by decide), y₁ii]
    have fz : ∀ c, c ≤ 2 → Fits w (F₁ + ZeroVecW.alloc n + c) := fun c hc =>
      hfit.of_le (by omega)
    have fz1 := fz 1 (by omega)
    have fz2 := fz 2 (by omega)
    have fi : Fits w (i + 1) := hfit.of_le (by omega)
    wram_exec [hres₂', hfr₂', y₂one, y₂hd, y₂ii]
    refine ⟨inv_push hlt hy hF (F₁ := F₁ + ZeroVecW.alloc n) (U := F₁) (m₁ := y₂.mem)
      (by omega) (by rw [hsa]; omega) (fun a ha => by rw [hm₂ a (by omega), hm₁ a ha]) hZ₂'
      (fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_) ?_ ?_ ?_ ?_ (fun a ha => ?_), by wram_simp⟩
    all_goals wram_simp
    rw [k₂ q hq h₁ h₂, k₁ q hq h₃]
  · -- a solution `sl`: the combination of the basis
    have hfl : y₁.regs sFlag = 1 := by rw [hfl₁', hsl]; simp
    obtain ⟨hres₁, hV₁⟩ := hsol₁ sl hsl
    obtain ⟨R, hR⟩ : ∃ r, y₁.regs sRes = r := ⟨_, rfl⟩
    have hV₁' : VecAt w y₁.mem R (fun k : Fin C.d => sl.getD k 0) F₁ := by
      rw [← hR, ← hF₁]; exact hV₁
    have hcb : ∀ j : Fin C.d, ratBits (sl.getD j 0) ≤ β := fun j =>
      (CosetOps.ratBits_sol_le hBb (hYb _ (List.getElem_mem hlt)) hsl j).trans hβ
    have hcd : ∀ j : Fin C.d, ratDigits w (sl.getD j 0) ≤ β := fun j =>
      (DichotomyW.ratDigits_le_ratBits hw _).trans (hcb j)
    have hcomb : step4BwdF C L[i] = ∑ j : Fin C.d, sl.getD j 0 • C.src j := by
      rw [step4BwdF_eq, hsl]
    wram_exec [hF₁, hfl, y₁one, hR, y₁ps, y₁beta, y₁half]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have b₁ : x₂.regs (bL LinComb.pv) = m₀ (x.regs pc + 1) := by subst hx₂; wram_simp [y₁ps]
    have b₂ : x₂.regs (bL LinComb.pc) = R := by subst hx₂; wram_simp [hR]
    have b₃ : x₂.regs (bL LinComb.beta) = radix w := by subst hx₂; wram_simp [y₁beta]
    have b₄ : x₂.regs (bL LinComb.half) = w / 2 := by subst hx₂; wram_simp [y₁half]
    have b₅ : x₂.regs (bL LinComb.frontier) = F₁ := by subst hx₂; wram_simp [hF₁]
    have g₂ : ∀ q : Fin 142, 124 ≤ q.val → q ≠ frontier → q ≠ fl → q ≠ s →
        x₂.regs q = y₁.regs q := by
      intro q hq h₁ h₂ h₃
      have n₁ : q ≠ lPv := fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ lPc := fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ lBeta := fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ lHalf := fin_ne_of_lt hq (by decide)
      have n₅ : q ≠ lFrontier := fin_ne_of_lt hq (by decide)
      subst hx₂; wram_simp
    have hSF₁ : VecListAt w x₂.mem (m₀ (x.regs pc + 1)) C.src F₁ := by
      rw [em₂]; exact Proj.vecListAt_mono (hSF.mono_mem hm₁) hlo₁'
    wram_call (LinComb.exec hw (x₂.comap bL) (V := C.src) (c := fun k : Fin C.d => sl.getD k 0)
      (f := F₁) (β := β) (ℓ := β) b₃ b₄ b₅
      (by show VecListAt w x₂.mem (x₂.regs (bL LinComb.pv)) _ _; rw [b₁]; exact hSF₁)
      (by show VecAt w x₂.mem (x₂.regs (bL LinComb.pc)) _ _; rw [b₂, em₂]; exact hV₁')
      hSb hSd hcb hcd (hfit.of_le (by omega)))
      renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hV₂, -, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
    obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs lFrontier = F' := ⟨_, rfl⟩
    have hres₂' : y₂.regs lRes = F₁ := hres₂
    have hV₂' : VecAt w y₂.mem F₁ (step4BwdF C L[i]) F₂ := by
      rw [hcomb, ← hF₂]; exact hV₂
    have hhi₂' : F₂ ≤ F₁ + LinComb.alloc n C.d β β := hF₂ ▸ hhi₂
    have hlo₂ : F₁ < F₂ := by have := hV₂'.1; omega
    have k₂ : ∀ q : Fin 142, 124 ≤ q.val → q ≠ frontier → q ≠ fl → q ≠ s →
        y₂.regs q = y₁.regs q :=
      fun q hq h₁ h₂ h₃ => by
        rw [hout₂ q (natBank_ne _ (le_trans (by norm_num) hq)), g₂ q hq h₁ h₂ h₃]
    have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
    have y₂one : y₂.regs one = 1 := by
      rw [k₂ one (by decide) (by decide) (by decide) (by decide), y₁one]
    have y₂hd : y₂.regs hd = y.regs hd := by
      rw [k₂ hd (by decide) (by decide) (by decide) (by decide), y₁hd]
    have y₂ii : y₂.regs ii = i := by
      rw [k₂ ii (by decide) (by decide) (by decide) (by decide), y₁ii]
    have fz1 : Fits w (F₂ + 1) := hfit.of_le (by omega)
    have fz2 : Fits w (F₂ + 1 + 1) := hfit.of_le (by omega)
    have fi : Fits w (i + 1) := hfit.of_le (by omega)
    wram_exec [hres₂', hF₂, y₂one, y₂hd, y₂ii]
    refine ⟨inv_push hlt hy hF (F₁ := F₂) (U := F₁) (m₁ := y₂.mem)
      (by omega) (by rw [hsa]; omega) (fun a ha => by rw [hm₂ a (by omega), hm₁ a ha]) hV₂'
      (fun q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_) ?_ ?_ ?_ ?_ (fun a ha => ?_), by wram_simp⟩
    all_goals wram_simp
    rw [k₂ q hq h₁ h₂ h₄, k₁ q hq h₃]

set_option maxHeartbeats 4000000 in
/-- **The relabeled target labels.** For `w ≥ 2`, a compact coset `C` at `pc` (`CosetAt`) and a
list `L` of target vectors at `pl` (`VecListAt`), below the frontier `f`, the radix in `beta`,
`w / 2` in `half`, numerators and denominators of the entries of `C.rep` and of `L` at most
`2 ^ b`, entries of `C.src` of at most `β ≥ 2 relK n' C.d b` bits and digits, and
`f + alloc n n' C.d b β |L|` fitting a word, the program leaves in `res` the address of the list
`L.map (step4BwdF C)` (`VecListAt`; the images `γ⁻¹ y'` of Step 4), within
`time n n' C.d b β |L|` instructions. Memory below `f` and the registers `pc`, `pl`, `beta`,
`half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 142) {C : CosetF n n'} {L : List (Vec n')}
    {f b β : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hC : CosetAt w x.mem (x.regs pc) C f)
    (hL : VecListAt w x.mem (x.regs pl) L.get f)
    (hBb : ∀ k l, (C.rep k l).num.natAbs ≤ 2 ^ b ∧ (C.rep k l).den ≤ 2 ^ b)
    (hYb : ∀ y ∈ L, ∀ l, (y l).num.natAbs ≤ 2 ^ b ∧ (y l).den ≤ 2 ^ b)
    (hSb : ∀ k l, ratBits (C.src k l) ≤ β) (hSd : ∀ k l, ratDigits w (C.src k l) ≤ β)
    (hβ : 2 * relK n' C.d b ≤ β) (hfit : Fits w (f + alloc n n' C.d b β L.length)) :
    ∃ y, ExecWithin w program x y (time n n' C.d b β L.length) ∧
      VecListAt w y.mem (y.regs res) (L.map (step4BwdF C)).get (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n n' C.d b β L.length ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pc = x.regs pc ∧ y.regs pl = x.regs pl ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨pC, hpC⟩ : ∃ p, x.regs pc = p := ⟨_, rfl⟩
  obtain ⟨pL, hpL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  have hC' := hC
  rw [hpC] at hC'
  obtain ⟨hpCf, -, hsrc, hrep, -⟩ := hC'
  have hL' := hL
  rw [hpL] at hL'
  obtain ⟨hpLf, hLl, -, -⟩ := hL'
  obtain ⟨hsf, -, hsn, -⟩ := hsrc
  have hal : alloc n n' C.d b β L.length = ColTableW.alloc n' C.d +
      L.length * stepAlloc n n' C.d b β + L.length + 4 := rfl
  have htm : time n n' C.d b β L.length = ColTableW.time n' C.d +
      L.length * (stepTime n n' C.d b β + 2) + DichotomyW.ChainToArray.time L.length + 40 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have fp1 : Fits w (pC + 1) := hfit.of_le (by omega)
  have fp2 : Fits w (pC + 2) := hfit.of_le (by omega)
  have fs1 : Fits w (x.mem (pC + 1) + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hpC, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bT ColTableW.pv) = x.mem (pC + 2) := by subst hx₁; wram_simp [hpC]
  have a₂ : x₁.regs (bT ColTableW.frontier) = f := by subst hx₁; wram_simp [hf]
  have g₁ : ∀ q : Fin 142, 124 ≤ q.val → q ≠ one → q ≠ two → q ≠ t → q ≠ psrc →
      x₁.regs q = x.regs q := by
    intro q hq h₁ h₂ h₃ h₄
    have n₁ : q ≠ tPv := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ tFrontier := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have x₁ps : x₁.regs psrc = x.mem (pC + 1) := by subst hx₁; wram_simp [hpC]
  wram_call (ColTableW.exec (x₁.comap bT) (B := C.rep) (f := f) a₂
    (by show VecListAt w x₁.mem (x₁.regs (bT ColTableW.pv)) _ _; rw [a₁, em₁]; exact hrep)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hT₁, hfr₁, hmem₁, -⟩, hout₁⟩
  have hres₁' : y₁.regs tRes = f := hres₁
  have hfr₁' : y₁.regs tFrontier = f + ColTableW.alloc n' C.d := hfr₁
  have hT₁' : RatTableAt w y₁.mem f (cosetColTable C.rep) (f + ColTableW.alloc n' C.d) := by
    rw [← hfr₁']; exact hT₁
  have k₁ : ∀ q : Fin 142, 124 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁ps : y₁.regs psrc = x.mem (pC + 1) := by rw [k₁ psrc (by decide), x₁ps]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  have y₁pl : y₁.regs pl = pL := by
    rw [k₁ pl (by decide), g₁ pl (by decide) (by decide) (by decide) (by decide) (by decide), hpL]
  have hsn₁ : y₁.mem (x.mem (pC + 1) + 1) = n := by rw [hm₁ _ (by omega), hsn]
  have hLl₁ : y₁.mem pL = L.length := by rw [hm₁ _ (by omega), hLl]
  wram_exec [hres₁', hfr₁', y₁ps, y₁one, hsn₁, y₁pl, hLl₁]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hx₂i : x₂.regs ii = 0 := by subst hx₂; wram_simp
  have hInv₀ : Inv w x C L (f + ColTableW.alloc n' C.d) f (y₁.mem (x.regs pc + 1))
      (stepAlloc n n' C.d b β) y₁.mem (x₂.regs ii) x₂ := by
    rw [hx₂i]
    have r : ∀ q : Fin 142, 124 ≤ q.val → q ≠ tT → q ≠ frontier → q ≠ t → q ≠ dim → q ≠ len →
        q ≠ hd → q ≠ ii → x₂.regs q = y₁.regs q := by
      intro q hq h₁ h₂ h₃ h₄ h₅ h₆ h₇; subst hx₂; wram_simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => by rw [em₂], fun _ => 0,
      trivial, fun e he he' => absurd he' (Nat.not_lt_zero _)⟩
    · rw [r pc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₁ pc (by decide), g₁ pc (by decide) (by decide) (by decide)
        (by decide) (by decide)]
    · rw [r pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), y₁pl, hpL]
    · rw [r beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₁ beta (by decide), g₁ beta (by decide) (by decide) (by decide)
        (by decide) (by decide), hbeta]
    · rw [r half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₁ half (by decide), g₁ half (by decide) (by decide) (by decide)
        (by decide) (by decide), hhalf]
    · rw [r one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), y₁one]
    · rw [r two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), k₁ two (by decide), x₁two]
    · subst hx₂; wram_simp [y₁pl, hLl₁]
    · subst hx₂; wram_simp [hres₁']
    · rw [r psrc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), y₁ps, hpC, hm₁ _ (by omega)]
    · subst hx₂; wram_simp [y₁ps, y₁one, hsn₁]
    · subst hx₂; wram_simp [hfr₁']; omega
    · subst hx₂; wram_simp [hfr₁']; omega
  have hsrc₁ : VecListAt w y₁.mem (y₁.mem (x.regs pc + 1)) C.src
      (f + ColTableW.alloc n' C.d) := by
    rw [hm₁ _ (by rw [hpC]; omega)]
    exact Proj.vecListAt_mono (hC.2.2.1.mono_mem hm₁) (by omega)
  have hL₁ : VecListAt w y₁.mem (x.regs pl) L.get (f + ColTableW.alloc n' C.d) :=
    Proj.vecListAt_mono (hL.mono_mem hm₁) (by omega)
  have hFend : f + ColTableW.alloc n' C.d + L.length * stepAlloc n n' C.d b β ≤
      f + alloc n n' C.d b β L.length := by rw [hal]; omega
  obtain ⟨y₂, hrun, hPy, -⟩ := ExecWithin.loop_count (index := ii) (limit := len)
    (N := L.length) (body := body)
    (Inv w x C L (f + ColTableW.alloc n' C.d) f (y₁.mem (x.regs pc + 1))
      (stepAlloc n n' C.d b β) y₁.mem)
    (fun y hy => hy.2.2.2.2.2.2.1)
    (body_exec hw x (C := C) (L := L) (F₀ := f + ColTableW.alloc n' C.d) (T := f) (b := b)
      (β := β) (Fend := f + alloc n n' C.d b β L.length) (m₀ := y₁.mem) hsrc₁ hL₁ hT₁' hBb hYb
      hSb hSd hβ hFend hfit) (by omega) hInv₀
  rw [hx₂i, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨g_pc, g_pl, g_beta, g_half, g_one, -, g_len, -, -, g_dim, hlo₂, hhi₂, g_mem₂, v, hcv,
    hent⟩ := hPy
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs frontier = F := ⟨_, rfl⟩
  rw [hF₂] at hlo₂ hhi₂ hcv hent
  have f₃ : Fits w (F₂ + 1) := hfit.of_le (by rw [hal]; omega)
  have f₄ : Fits w (F₂ + 1 + 1) := hfit.of_le (by rw [hal]; omega)
  wram_exec [hF₂, g_len, g_one, g_dim]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : ∀ a < F₂, x₃.mem a = y₂.mem a := fun a ha => by subst hx₃; wram_simp
  have c₀ : x₃.mem F₂ = L.length := by subst hx₃; wram_simp
  have c₁ : x₃.mem (F₂ + 1) = n := by subst hx₃; wram_simp
  have r₃ : ∀ q : Fin 142, 124 ≤ q.val → q ≠ res → q ≠ t → q ≠ frontier →
      x₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ aHd := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ aCnt := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ aFrontier := fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
  have b₁ : x₃.regs (bZ DichotomyW.ChainToArray.hd) = y₂.regs hd := by subst hx₃; wram_simp
  have b₂ : x₃.regs (bZ DichotomyW.ChainToArray.cnt) = L.length := by
    subst hx₃; wram_simp [g_len]
  have b₃ : x₃.regs (bZ DichotomyW.ChainToArray.frontier) = F₂ + 2 := by
    subst hx₃; wram_simp [hF₂]
  wram_call (DichotomyW.ChainToArray.exec (x₃.comap bZ) (v := v) (h := y₂.regs hd)
    (N := L.length) (f := F₂ + 2) b₁ b₂ b₃
    ((hcv.mono_mem fun a ha => em₃ a ha).mono (by omega)) (hfit.of_le (by rw [hal]; omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨-, hfr₃, hval₃, hmem₃⟩, hout₃⟩
  have hfr₃' : y₃.regs aFrontier = F₂ + 2 + L.length := hfr₃
  have k₃ : ∀ q : Fin 142, 124 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₃ : ∀ a < F₂ + 2, y₃.mem a = x₃.mem a := hmem₃
  have hmx : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hm₃ a (by omega), em₃ a (by omega), g_mem₂ a (by omega), hm₁ a ha]
  have y₃res : y₃.regs res = F₂ := by rw [k₃ res (by decide)]; subst hx₃; wram_simp [hF₂]
  have hlm : (L.map (step4BwdF C)).length = L.length := List.length_map _
  have hV : VecListAt w y₃.mem F₂ (L.map (step4BwdF C)).get (F₂ + 2 + L.length) := by
    refine ⟨by rw [hlm]; omega, by rw [hm₃ F₂ (by omega), c₀, hlm],
      by rw [hm₃ (F₂ + 1) (by omega), c₁], fun j => ?_⟩
    have hj : (j : ℕ) < L.length := hlm ▸ j.2
    rw [hval₃ j hj, List.get_eq_getElem, List.getElem_map]
    exact RatVec.vecAt_mono ((hent j hj hj).mono_mem fun a ha => by
      rw [hm₃ a (by omega), em₃ a ha]) (by omega)
  have hct : DichotomyW.ChainToArray.time L.length = DichotomyW.ChainToArray.time L.length := rfl
  wram_exec [hfr₃']
  refine ⟨?_, by wram_simp; omega, by wram_simp; rw [hal]; omega, fun a ha => by
    wram_simp; exact hmx a ha, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [y₃res]; exact hV
  · wram_simp; rw [k₃ pc (by decide), r₃ pc (by decide) (by decide) (by decide) (by decide), g_pc]
  · wram_simp; rw [k₃ pl (by decide), r₃ pl (by decide) (by decide) (by decide) (by decide), g_pl]
  · wram_simp
    rw [k₃ beta (by decide), r₃ beta (by decide) (by decide) (by decide) (by decide), g_beta]
  · wram_simp
    rw [k₃ half (by decide), r₃ half (by decide) (by decide) (by decide) (by decide), g_half]

end BwdW

end Step4CoW

end SingleExponentialLIP.WordRAM
