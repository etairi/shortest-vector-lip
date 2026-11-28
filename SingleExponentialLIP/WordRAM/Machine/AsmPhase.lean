import SingleExponentialLIP.WordRAM.Machine.AsmCoW8
import SingleExponentialLIP.WordRAM.Shell.Glue

/-!
# Lemma 18 on the word RAM: generic list combinators for the phases

The seven phases of the assembly (`AsmCoW.Phases`, Lemma 18 of *Lattice Isomorphism in
Single-Exponential Time via the Geometry of Shortest Vectors*, §5.2) apply routines elementwise to
lists stored as arrays of pointers (the labels, the generators, the transversal, the answers). This
file provides the generic tools for this; no numbered statement of the paper is proved here.

* **`ArrAt R o`**: a list as an array of pointers after `o` header cells (the cell `p` holds the
  length, the cell `p + o + i` a pointer to the `i`-th entry in the representation `R`). The
  representations of the project are instances: `VecListAt` (`o = 2` with the dimension in the
  second cell, `vecListAt_iff`), `GLListAt`, `CosetListAt`, `OptCosetListAt`,
  `DichotomyW.VecListListAt`, `Step4CoW.PieceTabAt`, `Step4CoW.PairTabAt`, `Step4CoW.AsmKeysAt`
  (`o = 1`).
* **`ElemCode D RE RA RB F`**: the contract of an element routine with the code data `D`
  (`ElemData`: registers and program, independent of the instance): from an environment `e` (`RE`)
  and an element `a` (`RA`), it sets the flag `ok` to `1` iff `F e a` is defined, and then leaves
  `F e a` (`RB`) at `res`; in the shape `CitedRun` with an arbitrary time.
* **`MapW`** (`MapW.exec`): `l.filterMap (F e)` from `l` (`ArrAt RA oi`) as `ArrAt RB oo`, the
  extra header cell (for `oo = 2`) holding the value of the register `dimv`; the results are
  collected on a chain (append-only, so the outputs of cited routines below the frontier are never
  overwritten) and laid out by `DichotomyW.ChainToArray`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

/-! ### Lists as arrays of pointers -/

section ArrRep

variable {α β : Type*}

/-- **A list as an array of pointers** at `p`, after `o` header cells: the cell `p` holds the
length and the cell `p + o + i` a pointer to `l[i]` (`R.At`), all below `f`. -/
def ArrAt (R : MemRep α) (o w : ℕ) (m : ℕ → ℕ) (p : ℕ) (l : List α) (f : ℕ) : Prop :=
  p < f ∧ p + o + l.length ≤ f ∧ m p = l.length ∧
    ∀ (i : ℕ) (hi : i < l.length), R.At w m (m (p + o + i)) l[i] f

variable {R : MemRep α} {o w : ℕ} {m m' : ℕ → ℕ} {p f : ℕ} {l : List α}

/-- **Frame.** An array below `f` stays valid when memory below `f` is unchanged. -/
theorem ArrAt.mono_mem (h : ArrAt R o w m p l f) (hm : ∀ a < f, m' a = m a) :
    ArrAt R o w m' p l f := by
  obtain ⟨hp, hq, hlen, hl⟩ := h
  refine ⟨hp, hq, by rw [hm p hp, hlen], fun i hi => ?_⟩
  rw [hm (p + o + i) (by omega)]
  exact R.mono_mem (hl i hi) hm

/-- Raising the bound keeps an array valid. -/
theorem ArrAt.mono {f' : ℕ} (h : ArrAt R o w m p l f) (hf : f ≤ f') : ArrAt R o w m p l f' :=
  ⟨by have := h.1; omega, by have := h.2.1; omega, h.2.2.1, fun i hi => R.mono (h.2.2.2 i hi) hf⟩

/-- Arrays of a representation as a representation of lists. -/
def arrRep (R : MemRep α) (o : ℕ) : MemRep (List α) :=
  ⟨ArrAt R o, fun h hm => h.mono_mem hm, fun h hf => h.mono hf⟩

end ArrRep

/-! ### Representations of the data -/

section Reps

variable {α β : Type*}

/-- Vectors (`VecAt`). -/
def vecRep (k : ℕ) : MemRep (Vec k) :=
  ⟨fun w m p v f => VecAt w m p v f, fun h hm => h.mono_mem hm,
    fun h hf => RatVec.vecAt_mono h hf⟩

/-- Lists of vectors (`VecListAt`). -/
def vecListRep (k : ℕ) : MemRep (List (Vec k)) :=
  ⟨fun w m p L f => VecListAt w m p L.get f, fun h hm => h.mono_mem hm,
    fun h hf => Proj.vecListAt_mono h hf⟩

/-- Integer matrices of `GL_d(ℤ)` (`IntMatTableAt` of the matrix). -/
def glRep (d : ℕ) : MemRep (GL (Fin d) ℤ) :=
  ⟨fun w m p g f => IntMatTableAt w m p g.1 f, fun h hm => h.mono_mem hm, fun h hf => h.mono hf⟩

/-- Lists of matrices of `GL_d(ℤ)` (`GLListAt`). -/
def glListRep (d : ℕ) : MemRep (List (GL (Fin d) ℤ)) :=
  ⟨fun w m p l f => GLListAt w m p l f, fun h hm => h.mono_mem hm, fun h hf => h.mono hf⟩

/-- Compact cosets (`CosetAt`). -/
def cosetRep (n n' : ℕ) : MemRep (CosetF n n') :=
  ⟨fun w m p C f => CosetAt w m p C f, fun h hm => h.mono_mem hm, fun h hf => h.mono hf⟩

/-- Optional compact cosets (`OptCosetAt`). -/
def optCosetRep (n n' : ℕ) : MemRep (Option (CosetF n n')) :=
  ⟨fun w m p C f => OptCosetAt w m p C f, fun h hm => OptCosetAt.mono_mem h hm,
    fun h hf => OptCosetAt.mono h hf⟩

/-- Rational square matrices (`MatAt`). -/
def matRep (k : ℕ) : MemRep (Matrix (Fin k) (Fin k) ℚ) :=
  ⟨fun w m p A f => MatAt w m p A f, fun h hm => h.mono_mem hm,
    fun h hf => RatVec.matAt_mono h hf⟩

/-- No data. -/
def unitRep : MemRep Unit :=
  ⟨fun _ _ _ _ _ => True, fun h _ => h, fun h _ => h⟩

/-- **A pair** `(a, b)` as the two-cell record `[→a, →b]`. -/
def pairRep (RA : MemRep α) (RB : MemRep β) : MemRep (α × β) :=
  ⟨fun w m p ab f => p + 1 < f ∧ RA.At w m (m p) ab.1 f ∧ RB.At w m (m (p + 1)) ab.2 f,
    fun h hm => ⟨h.1, by rw [hm _ (by have := h.1; omega)]; exact RA.mono_mem h.2.1 hm,
      by rw [hm _ h.1]; exact RB.mono_mem h.2.2 hm⟩,
    fun h hf => ⟨by have := h.1; omega, RA.mono h.2.1 hf, RB.mono h.2.2 hf⟩⟩

/-- **A pair with a number** `(a, k)` as the two-cell record `[→a, k]`. -/
def withNatRep (RA : MemRep α) : MemRep (α × ℕ) :=
  ⟨fun w m p ak f => p + 1 < f ∧ RA.At w m (m p) ak.1 f ∧ m (p + 1) = ak.2,
    fun h hm => ⟨h.1, by rw [hm _ (by have := h.1; omega)]; exact RA.mono_mem h.2.1 hm,
      by rw [hm _ h.1]; exact h.2.2⟩,
    fun h hf => ⟨by have := h.1; omega, RA.mono h.2.1 hf, h.2.2⟩⟩

end Reps

/-! ### The representations of the project as arrays -/

section Bridges

variable {w : ℕ} {m : ℕ → ℕ} {p f : ℕ}

/-- **A list of vectors** (`VecListAt`) is an array after two header cells, the second holding
the dimension. -/
theorem vecListAt_iff {k : ℕ} {L : List (Vec k)} :
    VecListAt w m p L.get f ↔ ArrAt (vecRep k) 2 w m p L f ∧ m (p + 1) = k := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by omega, by omega, h2, fun i hi => h4 ⟨i, hi⟩⟩, h3⟩
  · rintro ⟨⟨h0, h1, h2, h4⟩, h3⟩
    exact ⟨by omega, h2, h3, fun j => h4 j.1 j.2⟩

/-- A list of vectors is an array after two header cells. -/
theorem arrAt_of_vecListAt {k : ℕ} {L : List (Vec k)} (h : VecListAt w m p L.get f) :
    ArrAt (vecRep k) 2 w m p L f :=
  (vecListAt_iff.1 h).1

/-- **A list of matrices** (`GLListAt`) is an array after one header cell. -/
theorem glListAt_iff {d : ℕ} {l : List (GL (Fin d) ℤ)} :
    GLListAt w m p l f ↔ ArrAt (glRep d) 1 w m p l f := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h1, h2, fun i hi => h3 i hi⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h1, h2, fun i hi => h3 i hi⟩

/-- **A list of cosets** (`CosetListAt`) is an array after one header cell. -/
theorem cosetListAt_iff {n n' : ℕ} {l : List (CosetF n n')} :
    CosetListAt w m p l f ↔ ArrAt (cosetRep n n') 1 w m p l f := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h1, h2, fun i hi => h3 i hi⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h1, h2, fun i hi => h3 i hi⟩

/-- **A list of optional cosets** (`OptCosetListAt`) is an array after one header cell. -/
theorem optCosetListAt_iff {n n' : ℕ} {l : List (Option (CosetF n n'))} :
    GlueW.OptCosetListAt w m p l f ↔ ArrAt (optCosetRep n n') 1 w m p l f := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h1, h2, fun i hi => h3 i hi⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h1, h2, fun i hi => h3 i hi⟩

/-- **A list of lists of vectors** (`DichotomyW.VecListListAt`) is an array after one header
cell. -/
theorem vecListListAt_iff {k : ℕ} {Us : List (List (Vec k))} :
    DichotomyW.VecListListAt w m p Us f ↔ ArrAt (vecListRep k) 1 w m p Us f := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, h2, fun i hi => h3 i hi⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by omega, h2, fun i hi => h3 i hi⟩

/-- Pieces `(y, P)` (`Step4CoW.PieceAt`). -/
def pieceRep (k l : ℕ) : MemRep (Vec k × List (Vec l)) :=
  ⟨fun w m p pc f => Step4CoW.PieceAt w m p pc f, fun h hm => h.mono_mem hm,
    fun h hf => h.mono hf⟩

/-- **A piece table** (`Step4CoW.PieceTabAt`) is an array after one header cell. -/
theorem pieceTabAt_iff {k l : ℕ} {t : List (Vec k × List (Vec l))} :
    Step4CoW.PieceTabAt w m p t f ↔ ArrAt (pieceRep k l) 1 w m p t f := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, h2, fun i hi => h3 i hi⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by omega, h2, fun i hi => h3 i hi⟩

/-- Rows `((y, z), C)` of pair tables (`Step4CoW.PairEntryAt`). -/
def pairEntryRep (n n' k l : ℕ) : MemRep ((Vec k × Vec l) × Option (CosetF n n')) :=
  ⟨fun w m p e f => Step4CoW.PairEntryAt w m p e f, fun h hm => h.mono_mem hm,
    fun h hf => h.mono hf⟩

/-- **A pair table** (`Step4CoW.PairTabAt`) is an array after one header cell. -/
theorem pairTabAt_iff {n n' k l : ℕ} {t : List ((Vec k × Vec l) × Option (CosetF n n'))} :
    Step4CoW.PairTabAt w m p t f ↔ ArrAt (pairEntryRep n n' k l) 1 w m p t f := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, h2, fun i hi => h3 i hi⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by omega, h2, fun i hi => h3 i hi⟩

/-- Pending maps of labels (`Step4CoW.AsmKeyAt`). -/
def asmKeyRep (n : ℕ) : MemRep (AsmKey n) :=
  ⟨fun w m p k f => Step4CoW.AsmKeyAt w m p k f, fun h hm => h.mono_mem hm,
    fun h hf => h.mono hf⟩

/-- **A list of pending maps** (`Step4CoW.AsmKeysAt`) is an array after one header cell. -/
theorem asmKeysAt_iff {n : ℕ} {ks : List (AsmKey n)} :
    Step4CoW.AsmKeysAt w m p ks f ↔ ArrAt (asmKeyRep n) 1 w m p ks f := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, h2, fun i hi => h3 i hi⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by omega, h2, fun i hi => h3 i hi⟩

end Bridges

/-! ### Element routines -/

/-- **The code data of an element routine**: its registers and its program (no instance data). -/
structure ElemData where
  /-- The number of registers. -/
  r : ℕ
  /-- The program. -/
  code : Code .standard r
  /-- Input: a pointer to the environment (preserved). -/
  pe : Fin r
  /-- Input: a pointer to the element (preserved). -/
  pin : Fin r
  /-- Holds `radix w` (preserved). -/
  beta : Fin r
  /-- Holds `w / 2` (preserved). -/
  half : Fin r
  /-- The first free address. -/
  frontier : Fin r
  /-- Output: a pointer to the result. -/
  res : Fin r
  /-- Output: `1` if there is a result, else `0`. -/
  ok : Fin r

/-- **The contract of an element routine** with the code data `D`: from an environment `e`
(`RE`, pointer in `pe`) and an element `a` (`RA`, pointer in `pin`), both below the frontier `f`,
the program sets `ok` to `1` if `F e a` is defined and to `0` otherwise, and then leaves `F e a`
(`RB`) at `res`, within `time w e a` instructions, in the shape `CitedRun` (`pe`, `pin`, `beta`,
`half` preserved; the result may share data below `f`). Total; the time is arbitrary. -/
structure ElemCode (D : ElemData) {E α β : Type*} (RE : MemRep E) (RA : MemRep α) (RB : MemRep β)
    (F : E → α → Option β) where
  /-- The register roles are distinct. -/
  roles_nodup : [D.pe, D.pin, D.beta, D.half, D.frontier, D.res, D.ok].Nodup
  /-- The instruction bound. -/
  time : ℕ → E → α → ℕ
  /-- The contract. -/
  exec : ∀ {w : ℕ} (x : Data D.r) {e : E} {a : α} {f : ℕ}, 2 ≤ w → x.regs D.beta = radix w →
    x.regs D.half = w / 2 → x.regs D.frontier = f → RE.At w x.mem (x.regs D.pe) e f →
    RA.At w x.mem (x.regs D.pin) a f → Fits w (f + time w e a) →
    CitedRun w D.code x D.frontier [D.pe, D.pin, D.beta, D.half] f (time w e a) fun y =>
      y.regs D.ok = (if (F e a).isSome then 1 else 0) ∧
        ∀ b, F e a = some b → RB.At w y.mem (y.regs D.res) b (y.regs D.frontier)

namespace ElemCode

variable {D : ElemData} {E α β : Type*} {RE : MemRep E} {RA : MemRep α} {RB : MemRep β}
  {F : E → α → Option β}

/-- The register roles of an element routine are distinct. -/
theorem roles_ne (C : ElemCode D RE RA RB F) :
    D.pe ≠ D.pin ∧ D.pe ≠ D.beta ∧ D.pe ≠ D.half ∧ D.pe ≠ D.frontier ∧ D.pe ≠ D.res ∧
    D.pe ≠ D.ok ∧ D.pin ≠ D.beta ∧ D.pin ≠ D.half ∧ D.pin ≠ D.frontier ∧ D.pin ≠ D.res ∧
    D.pin ≠ D.ok ∧ D.beta ≠ D.half ∧ D.beta ≠ D.frontier ∧ D.beta ≠ D.res ∧ D.beta ≠ D.ok ∧
    D.half ≠ D.frontier ∧ D.half ≠ D.res ∧ D.half ≠ D.ok ∧ D.frontier ≠ D.res ∧
    D.frontier ≠ D.ok ∧ D.res ≠ D.ok := by
  have h := C.roles_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  tauto

end ElemCode

end AsmPhaseW

end SingleExponentialLIP.WordRAM
