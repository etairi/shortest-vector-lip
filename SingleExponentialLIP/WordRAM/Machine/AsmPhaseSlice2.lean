import SingleExponentialLIP.WordRAM.Machine.AsmPhaseSlice
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseGet6
import SingleExponentialLIP.WordRAM.Machine.AsmPhase7
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseConcat

/-!
# Lemma 18 on the word RAM: the pieces of a second call

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2); no numbered statement of the paper is proved here.
The second call `T'.secondCall B₁ gens₁ π₁ π₂ tbl` has the pieces `(a, asmSlicePts π₁ π₂ Y P a)`
for its labels `a`, with `asmSlicePts π₁ π₂ Y P a = (asmSlice π₁ π₂ Y a).flatMap fun c => P (a + c)`
and `asmSlice π₁ π₂ Y a = Step4CoW.keyFilter (Y.map π₂) (Y.map π₁) a` (`asmSlice_eq_keyFilter`).

* `sliceEnvRep n n' k X K T`: the environment `[→X, →K, →T, k]` of the slices (two lists of
  vectors of equal lengths, an instance and a number); its last two cells are the environment
  `[→T, k]` of the getters (`tabDimRep n n' k`).
* `SliceW.pieces_flatten`: the points computed are `(keyFilter X K a).flatMap fun c => get T (a + c)`.
* **`SliceW DG`** (`SliceW.exec`, `sliceCode CG X K T`): for a getter `CG` (an element routine of
  `fun T y => some (get T y)` with pieces of dimension `k`, e.g. `getPCode n n' n` or
  `getPpCode n n' n'`) and a key `a`, the piece `(a, (keyFilter X K a).flatMap fun c => get T (a + c))`
  (`pieceRep n k`): the slice (`KeySliceW`), its translate by `a` (`MapW` with `addCode`), the
  pieces (`MapW` with `CG`), their concatenation (`ConcatW`, with the dimension `k`) and the record
  `[→a, →pts]`. The called programs lie below `zone DG`, the own registers above.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

variable {n n' : ℕ}

/-- **The environment of the slices** `[→X, →K, →T, k]` at `p`: the lists `X`, `K` of equal
lengths (`VecListAt`), the instance `T` (`AsmTabAt`) and the number `k`, all below `f`. -/
def sliceEnvRep (n n' k : ℕ) (X K : List (Vec n)) (T : AsmTab n n') : MemRep Unit :=
  ⟨fun w m p _ f => p + 3 < f ∧ X.length = K.length ∧ VecListAt w m (m p) X.get f ∧
      VecListAt w m (m (p + 1)) K.get f ∧ Step4CoW.AsmTabAt w m (m (p + 2)) T f ∧ m (p + 3) = k,
    fun h hm => ⟨h.1, h.2.1, by rw [hm _ (by have := h.1; omega)]; exact h.2.2.1.mono_mem hm,
      by rw [hm _ (by have := h.1; omega)]; exact h.2.2.2.1.mono_mem hm,
      by rw [hm _ (by have := h.1; omega)]; exact h.2.2.2.2.1.mono_mem hm,
      by rw [hm _ h.1]; exact h.2.2.2.2.2⟩,
    fun h hf => ⟨by have := h.1; omega, h.2.1, Proj.vecListAt_mono h.2.2.1 hf,
      Proj.vecListAt_mono h.2.2.2.1 hf, h.2.2.2.2.1.mono hf, h.2.2.2.2.2⟩⟩

namespace SliceW

/-- The bank zone: the called programs use the registers below it. -/
def zone (DG : ElemData) : ℕ := DG.r + 200

/-- Input: the environment `[→X, →K, →T, k]` (preserved). -/
abbrev pe {z : ℕ} : Fin (z + 40) := ⟨z, by omega⟩
/-- Input: the key `a` (preserved). -/
abbrev pin {z : ℕ} : Fin (z + 40) := ⟨z + 1, by omega⟩
/-- Holds `radix w` (preserved). -/
abbrev beta {z : ℕ} : Fin (z + 40) := ⟨z + 2, by omega⟩
/-- Holds `w / 2` (preserved). -/
abbrev half {z : ℕ} : Fin (z + 40) := ⟨z + 3, by omega⟩
/-- The first free address. -/
abbrev frontier {z : ℕ} : Fin (z + 40) := ⟨z + 4, by omega⟩
/-- Output: the piece. -/
abbrev res {z : ℕ} : Fin (z + 40) := ⟨z + 5, by omega⟩
/-- Output: always `1`. -/
abbrev ok {z : ℕ} : Fin (z + 40) := ⟨z + 6, by omega⟩
/-- Constant one. -/
abbrev one {z : ℕ} : Fin (z + 40) := ⟨z + 7, by omega⟩
/-- Constant two. -/
abbrev two {z : ℕ} : Fin (z + 40) := ⟨z + 8, by omega⟩
/-- Constant three. -/
abbrev three {z : ℕ} : Fin (z + 40) := ⟨z + 9, by omega⟩
/-- Scratch. -/
abbrev t {z : ℕ} : Fin (z + 40) := ⟨z + 10, by omega⟩
/-- The list `X`. -/
abbrev px {z : ℕ} : Fin (z + 40) := ⟨z + 11, by omega⟩
/-- The list `K`. -/
abbrev pk {z : ℕ} : Fin (z + 40) := ⟨z + 12, by omega⟩
/-- The environment `[→T, k]` of the getter. -/
abbrev ptd {z : ℕ} : Fin (z + 40) := ⟨z + 13, by omega⟩
/-- The number `k`. -/
abbrev dv {z : ℕ} : Fin (z + 40) := ⟨z + 14, by omega⟩
/-- The slice. -/
abbrev sl {z : ℕ} : Fin (z + 40) := ⟨z + 15, by omega⟩
/-- The translated slice. -/
abbrev ad {z : ℕ} : Fin (z + 40) := ⟨z + 16, by omega⟩
/-- The pieces. -/
abbrev pcs {z : ℕ} : Fin (z + 40) := ⟨z + 17, by omega⟩
/-- The points. -/
abbrev pts {z : ℕ} : Fin (z + 40) := ⟨z + 18, by omega⟩

/-- The bank of `KeySliceW`. -/
def bK (DG : ElemData) : Fin 150 → Fin (zone DG + 40) := Fin.castLE (by unfold zone; omega)
/-- The bank of `MapW` with `addCode`. -/
def bA (DG : ElemData) : Fin (AddElem.data.r + 34) → Fin (zone DG + 40) :=
  Fin.castLE (by unfold zone; show 140 + 34 ≤ DG.r + 200 + 40; omega)
/-- The bank of `MapW` with the getter. -/
def bM (DG : ElemData) : Fin (DG.r + 34) → Fin (zone DG + 40) :=
  Fin.castLE (by unfold zone; omega)
/-- The bank of `ConcatW`. -/
def bC (DG : ElemData) : Fin 30 → Fin (zone DG + 40) := Fin.castLE (by unfold zone; omega)

/-- A bank register lies below `zone`. -/
theorem castLE_ne {k z : ℕ} (h : k ≤ z) {h' : k ≤ z + 40} (i : Fin k) {q : Fin (z + 40)}
    (hq : z ≤ (q : ℕ)) : Fin.castLE h' i ≠ q := fun e => by
  have h₁ := congrArg Fin.val e
  simp only [Fin.val_castLE] at h₁
  have := i.2
  omega

/-- **The piece of a key**: the slice (`KeySliceW`), its translate (`MapW` with `addCode`), the
pieces (`MapW` with the getter), their concatenation (`ConcatW`) and the record `[→a, →pts]`. -/
def program (DG : ElemData) : Code .standard (zone DG + 40) :=
  .seq (ram[ one ← #1; two ← #2; three ← #3; px ← *pe; t ← pe + one; pk ← *t; ptd ← pe + two;
    t ← pe + three; dv ← *t ]) <|
  .seq (.op (.copy (bK DG KeySliceW.px) px)) <|
  .seq (.op (.copy (bK DG KeySliceW.pk) pk)) <|
  .seq (.op (.copy (bK DG KeySliceW.pv) pin)) <|
  .seq (.op (.copy (bK DG KeySliceW.beta) beta)) <|
  .seq (.op (.copy (bK DG KeySliceW.half) half)) <|
  .seq (.op (.copy (bK DG KeySliceW.frontier) frontier)) <|
  .seq (KeySliceW.program.rename (bK DG)) <|
  .seq (.op (.copy sl (bK DG KeySliceW.res))) <|
  .seq (.op (.copy frontier (bK DG KeySliceW.frontier))) <|
  .seq (.op (.copy (bA DG MapW.pa) sl)) <|
  .seq (.op (.copy (bA DG MapW.pe) pin)) <|
  .seq (.op (.copy (bA DG MapW.beta) beta)) <|
  .seq (.op (.copy (bA DG MapW.half) half)) <|
  .seq (.op (.copy (bA DG MapW.frontier) frontier)) <|
  .seq ((MapW.program AddElem.data 2 1).rename (bA DG)) <|
  .seq (.op (.copy ad (bA DG MapW.res))) <|
  .seq (.op (.copy frontier (bA DG MapW.frontier))) <|
  .seq (.op (.copy (bM DG MapW.pa) ad)) <|
  .seq (.op (.copy (bM DG MapW.pe) ptd)) <|
  .seq (.op (.copy (bM DG MapW.beta) beta)) <|
  .seq (.op (.copy (bM DG MapW.half) half)) <|
  .seq (.op (.copy (bM DG MapW.frontier) frontier)) <|
  .seq ((MapW.program DG 1 1).rename (bM DG)) <|
  .seq (.op (.copy pcs (bM DG MapW.res))) <|
  .seq (.op (.copy frontier (bM DG MapW.frontier))) <|
  .seq (.op (.copy (bC DG ConcatW.pa) pcs)) <|
  .seq (.op (.copy (bC DG ConcatW.dimv) dv)) <|
  .seq (.op (.copy (bC DG ConcatW.frontier) frontier)) <|
  .seq ((ConcatW.program 2).rename (bC DG)) <|
  .seq (.op (.copy pts (bC DG ConcatW.res))) <|
  .seq (.op (.copy frontier (bC DG ConcatW.frontier))) <|
  ram[ res ← frontier; *res ← pin; t ← res + one; *t ← pts; frontier ← res + two; ok ← one ]

/-- The code data. -/
def data (DG : ElemData) : ElemData :=
  ⟨zone DG + 40, program DG, pe, pin, beta, half, frontier, res, ok⟩

/-- The translated slice, as computed. -/
def trans (X K : List (Vec n)) (a : Vec n) : List (Vec n) :=
  (Step4CoW.keyFilter X K a).filterMap fun c => some (a + c)

/-- The pieces of the translated slice, as computed. -/
def pieces {k : ℕ} (get : AsmTab n n' → Vec n → List (Vec k)) (X K : List (Vec n))
    (T : AsmTab n n') (a : Vec n) : List (List (Vec k)) :=
  (trans X K a).filterMap fun y => some (get T y)

/-- **The points computed** are the translated pieces of the slice. -/
theorem pieces_flatten {k : ℕ} (get : AsmTab n n' → Vec n → List (Vec k)) (X K : List (Vec n))
    (T : AsmTab n n') (a : Vec n) :
    (pieces get X K T a).flatten = (Step4CoW.keyFilter X K a).flatMap fun c => get T (a + c) := by
  unfold pieces trans
  simp [List.flatMap]

/-- **The instruction bound** of the piece of a key (also a bound on the cells). -/
def time {DG : ElemData} {k : ℕ} {get : AsmTab n n' → Vec n → List (Vec k)}
    (CG : ElemCode DG (tabDimRep n n' k) (vecRep n) (pieceOutRep k k) (fun T y => some (get T y)))
    (w : ℕ) (X K : List (Vec n)) (T : AsmTab n n') (a : Vec n) : ℕ :=
  KeySliceW.time w X K a + MapW.time (addCode n) w a (Step4CoW.keyFilter X K a) +
    MapW.time CG w T (trans X K a) +
    ConcatW.time (pieces get X K T a).length (pieces get X K T a).flatten.length + 80

/-- **The piece record** `[→a, →pts]`, cell by cell. -/
theorem pieceAt_of {w k : ℕ} {m mx : ℕ → ℕ} {a : Vec n} {L : List (Vec k)}
    {P F PI PT F₀ P' F' : ℕ} (ha : VecAt w mx PI a F₀) (hL : VecListAt w mx PT L.get F₀)
    (hm : ∀ b < F₀, m b = mx b) (hF₀ : F₀ ≤ P) (hPF : P + 1 < F) (c0 : m P = PI)
    (c1 : m (P + 1) = PT) (hP' : P' = P) (hF' : F' = F) : (pieceRep n k).At w m P' (a, L) F' := by
  subst hP' hF'
  exact ⟨hPF, by rw [c0]; exact RatVec.vecAt_mono (ha.mono_mem hm) (by omega),
    by rw [c1]; exact Proj.vecListAt_mono (hL.mono_mem hm) (by omega)⟩

set_option maxHeartbeats 16000000 in
/-- **The piece of a key on the word RAM.** For `w ≥ 2`, a getter `CG` (contract `ElemCode`), the
environment `[→X, →K, →T, k]` at `pe` (`sliceEnvRep`) and a key `a` at `pin` (`VecAt`), below the
frontier `f`, with `f + time CG w X K T a` fitting a word, the program sets `ok` to `1` and leaves
at `res` the piece `(a, (keyFilter X K a).flatMap fun c => get T (a + c))` (`pieceRep n k`), within
`time CG w X K T a` instructions; in the shape `CitedRun` (`pe`, `pin`, `beta`, `half`
preserved). -/
theorem exec {DG : ElemData} {k : ℕ} {get : AsmTab n n' → Vec n → List (Vec k)}
    (CG : ElemCode DG (tabDimRep n n' k) (vecRep n) (pieceOutRep k k) (fun T y => some (get T y)))
    {w : ℕ} (hw : 2 ≤ w) (x : Data (zone DG + 40)) {X K : List (Vec n)} {T : AsmTab n n'}
    {a : Vec n} {f : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (he : (sliceEnvRep n n' k X K T).At w x.mem (x.regs pe) () f)
    (ha : VecAt w x.mem (x.regs pin) a f) (hfit : Fits w (f + time CG w X K T a)) :
    CitedRun w (program DG) x frontier [pe, pin, beta, half] f (time CG w X K T a) fun y =>
      y.regs ok =
          (if (some (a, (Step4CoW.keyFilter X K a).flatMap fun c => get T (a + c))).isSome
            then 1 else 0) ∧
        ∀ b, some (a, (Step4CoW.keyFilter X K a).flatMap fun c => get T (a + c)) = some b →
          (pieceRep n k).At w y.mem (y.regs res) b (y.regs frontier) := by
  have hKi : (bK DG).Injective := Fin.castLE_injective _
  have hAi : (bA DG).Injective := Fin.castLE_injective _
  have hMi : (bM DG).Injective := Fin.castLE_injective _
  have hCi : (bC DG).Injective := Fin.castLE_injective _
  have zK : 150 ≤ zone DG := by unfold zone; omega
  have zA : AddElem.data.r + 34 ≤ zone DG := by unfold zone; show 140 + 34 ≤ DG.r + 200; omega
  have zM : DG.r + 34 ≤ zone DG := by unfold zone; omega
  have zC : 30 ≤ zone DG := by unfold zone; omega
  have oK : ∀ (i : Fin 150) {q : Fin (zone DG + 40)}, zone DG ≤ (q : ℕ) → bK DG i ≠ q :=
    fun i _ hq => castLE_ne zK i hq
  have oA : ∀ (i : Fin (AddElem.data.r + 34)) {q : Fin (zone DG + 40)}, zone DG ≤ (q : ℕ) →
      bA DG i ≠ q := fun i _ hq => castLE_ne zA i hq
  have oM : ∀ (i : Fin (DG.r + 34)) {q : Fin (zone DG + 40)}, zone DG ≤ (q : ℕ) →
      bM DG i ≠ q := fun i _ hq => castLE_ne zM i hq
  have oC : ∀ (i : Fin 30) {q : Fin (zone DG + 40)}, zone DG ≤ (q : ℕ) → bC DG i ≠ q :=
    fun i _ hq => castLE_ne zC i hq
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  obtain ⟨PI, hPI⟩ : ∃ p, x.regs pin = p := ⟨_, rfl⟩
  rw [hPE] at he
  rw [hPI] at ha
  obtain ⟨he3, hXK, hX, hK, hT, hdv⟩ := he
  obtain ⟨PX, hPX⟩ : ∃ p, x.mem PE = p := ⟨_, rfl⟩
  obtain ⟨PK, hPK⟩ : ∃ p, x.mem (PE + 1) = p := ⟨_, rfl⟩
  rw [hPX] at hX
  rw [hPK] at hK
  have htm : time CG w X K T a = KeySliceW.time w X K a +
      MapW.time (addCode n) w a (Step4CoW.keyFilter X K a) + MapW.time CG w T (trans X K a) +
      ConcatW.time (pieces get X K T a).length (pieces get X K T a).flatten.length + 80 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have fp1 : Fits w (PE + 1) := hfit.of_le (by omega)
  have fp2 : Fits w (PE + 2) := hfit.of_le (by omega)
  have fp3 : Fits w (PE + 3) := hfit.of_le (by omega)
  -- 1. the slice
  unfold CitedRun program
  wram_exec [hPE, hPX, hPK, hdv, hPI, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bK DG KeySliceW.px) = PX := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bK DG KeySliceW.pk) = PK := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bK DG KeySliceW.pv) = PI := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bK DG KeySliceW.beta) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bK DG KeySliceW.half) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bK DG KeySliceW.frontier) = f := by subst hx₁; wram_simp
  have x₁pe : x₁.regs pe = PE := by subst hx₁; wram_simp [hPE]
  have x₁pin : x₁.regs pin = PI := by subst hx₁; wram_simp [hPI]
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have x₁ptd : x₁.regs ptd = PE + 2 := by subst hx₁; wram_simp [hPE]
  have x₁dv : x₁.regs dv = k := by subst hx₁; wram_simp [hPE, hdv]
  have hX₁ : VecListAt w (x₁.comap (bK DG)).mem ((x₁.comap (bK DG)).regs KeySliceW.px) X.get f := by
    show VecListAt w x₁.mem (x₁.regs (bK DG KeySliceW.px)) X.get f
    rw [a₁, em₁]; exact hX
  have hK₁ : VecListAt w (x₁.comap (bK DG)).mem ((x₁.comap (bK DG)).regs KeySliceW.pk) K.get f := by
    show VecListAt w x₁.mem (x₁.regs (bK DG KeySliceW.pk)) K.get f
    rw [a₂, em₁]; exact hK
  have hv₁ : VecAt w (x₁.comap (bK DG)).mem ((x₁.comap (bK DG)).regs KeySliceW.pv) a f := by
    show VecAt w x₁.mem (x₁.regs (bK DG KeySliceW.pv)) a f
    rw [a₃, em₁]; exact ha
  wram_call ((KeySliceW.exec hw (x₁.comap (bK DG)) hXK a₄ a₅ a₆ hX₁ hK₁ hv₁
    (hfit.of_le (by omega))).rename hKi) with y₁ ⟨hS₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs (bK DG KeySliceW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨SL, hSL⟩ : ∃ p, y₁.regs (bK DG KeySliceW.res) = p := ⟨_, rfl⟩
  have hS₁' : VecListAt w y₁.mem SL (Step4CoW.keyFilter X K a).get F₁ := by
    rw [← hSL, ← hF₁]; exact hS₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + KeySliceW.time w X K a := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin (zone DG + 40), zone DG ≤ (q : ℕ) → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q fun j => oK j hq
  have hm₁ : ∀ b < f, y₁.mem b = x.mem b := fun b hb => by rw [hmem₁ b hb, em₁]
  have y₁pe : y₁.regs pe = PE := by rw [k₁ pe (by simp), x₁pe]
  have y₁pin : y₁.regs pin = PI := by rw [k₁ pin (by simp), x₁pin]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by simp), x₁beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by simp), x₁half]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by simp), x₁one]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by simp), x₁two]
  have y₁ptd : y₁.regs ptd = PE + 2 := by rw [k₁ ptd (by simp), x₁ptd]
  have y₁dv : y₁.regs dv = k := by rw [k₁ dv (by simp), x₁dv]
  -- 2. the translate by `a`
  wram_exec [hSL, hF₁, y₁pin, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (bA DG MapW.pa) = SL := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bA DG MapW.pe) = PI := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bA DG MapW.beta) = radix w := by subst hx₂; wram_simp
  have b₄ : x₂.regs (bA DG MapW.half) = w / 2 := by subst hx₂; wram_simp
  have b₅ : x₂.regs (bA DG MapW.frontier) = F₁ := by subst hx₂; wram_simp
  have x₂pe : x₂.regs pe = PE := by subst hx₂; wram_simp [y₁pe]
  have x₂pin : x₂.regs pin = PI := by subst hx₂; wram_simp [y₁pin]
  have x₂beta : x₂.regs beta = radix w := by subst hx₂; wram_simp [y₁beta]
  have x₂half : x₂.regs half = w / 2 := by subst hx₂; wram_simp [y₁half]
  have x₂one : x₂.regs one = 1 := by subst hx₂; wram_simp [y₁one]
  have x₂two : x₂.regs two = 2 := by subst hx₂; wram_simp [y₁two]
  have x₂ptd : x₂.regs ptd = PE + 2 := by subst hx₂; wram_simp [y₁ptd]
  have x₂dv : x₂.regs dv = k := by subst hx₂; wram_simp [y₁dv]
  have hE₂ : (vecRep n).At w (x₂.comap (bA DG)).mem ((x₂.comap (bA DG)).regs MapW.pe) a F₁ := by
    show VecAt w x₂.mem (x₂.regs (bA DG MapW.pe)) a F₁
    rw [b₂, em₂]
    exact RatVec.vecAt_mono (ha.mono_mem hm₁) hlo₁'
  have hL₂ : ArrAt (vecRep n) 2 w (x₂.comap (bA DG)).mem ((x₂.comap (bA DG)).regs MapW.pa)
      (Step4CoW.keyFilter X K a) F₁ := by
    show ArrAt (vecRep n) 2 w x₂.mem (x₂.regs (bA DG MapW.pa)) _ F₁
    rw [b₁, em₂]; exact arrAt_of_vecListAt hS₁'
  wram_call ((MapW.exec (addCode n) 2 1 le_rfl le_rfl (by omega) hw (x₂.comap (bA DG)) (e := a)
    (l := Step4CoW.keyFilter X K a) (f := F₁) b₃ b₄ b₅ hE₂ hL₂
    (hfit.of_le (by omega))).rename hAi) with y₂ ⟨⟨hT₂, -⟩, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs (bA DG MapW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨AD, hAD⟩ : ∃ p, y₂.regs (bA DG MapW.res) = p := ⟨_, rfl⟩
  have hT₂' : ArrAt (vecRep n) 1 w y₂.mem AD (trans X K a) F₂ := by
    rw [← hAD, ← hF₂]; exact hT₂
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + MapW.time (addCode n) w a (Step4CoW.keyFilter X K a) := by
    rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin (zone DG + 40), zone DG ≤ (q : ℕ) → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q fun j => oA j hq
  have hm₂ : ∀ b < F₁, y₂.mem b = y₁.mem b := fun b hb => by rw [hmem₂ b hb, em₂]
  have hmx₂ : ∀ b < f, y₂.mem b = x.mem b := fun b hb => by rw [hm₂ b (by omega), hm₁ b hb]
  have y₂pe : y₂.regs pe = PE := by rw [k₂ pe (by simp), x₂pe]
  have y₂pin : y₂.regs pin = PI := by rw [k₂ pin (by simp), x₂pin]
  have y₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by simp), x₂beta]
  have y₂half : y₂.regs half = w / 2 := by rw [k₂ half (by simp), x₂half]
  have y₂one : y₂.regs one = 1 := by rw [k₂ one (by simp), x₂one]
  have y₂two : y₂.regs two = 2 := by rw [k₂ two (by simp), x₂two]
  have y₂ptd : y₂.regs ptd = PE + 2 := by rw [k₂ ptd (by simp), x₂ptd]
  have y₂dv : y₂.regs dv = k := by rw [k₂ dv (by simp), x₂dv]
  -- 3. the pieces
  wram_exec [hAD, hF₂, y₂ptd, y₂beta, y₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₁ : x₃.regs (bM DG MapW.pa) = AD := by subst hx₃; wram_simp
  have c₂ : x₃.regs (bM DG MapW.pe) = PE + 2 := by subst hx₃; wram_simp
  have c₃ : x₃.regs (bM DG MapW.beta) = radix w := by subst hx₃; wram_simp
  have c₄ : x₃.regs (bM DG MapW.half) = w / 2 := by subst hx₃; wram_simp
  have c₅ : x₃.regs (bM DG MapW.frontier) = F₂ := by subst hx₃; wram_simp
  have x₃pe : x₃.regs pe = PE := by subst hx₃; wram_simp [y₂pe]
  have x₃pin : x₃.regs pin = PI := by subst hx₃; wram_simp [y₂pin]
  have x₃beta : x₃.regs beta = radix w := by subst hx₃; wram_simp [y₂beta]
  have x₃half : x₃.regs half = w / 2 := by subst hx₃; wram_simp [y₂half]
  have x₃one : x₃.regs one = 1 := by subst hx₃; wram_simp [y₂one]
  have x₃two : x₃.regs two = 2 := by subst hx₃; wram_simp [y₂two]
  have x₃dv : x₃.regs dv = k := by subst hx₃; wram_simp [y₂dv]
  have hE₃ : (tabDimRep n n' k).At w (x₃.comap (bM DG)).mem ((x₃.comap (bM DG)).regs MapW.pe) T
      F₂ := by
    show (tabDimRep n n' k).At w x₃.mem (x₃.regs (bM DG MapW.pe)) T F₂
    rw [c₂, em₃]
    have e₂ : y₂.mem (PE + 2) = x.mem (PE + 2) := hmx₂ _ (by omega)
    have e₃ : y₂.mem (PE + 2 + 1) = k := by rw [hmx₂ _ (by omega)]; exact hdv
    exact (show PE + 2 + 1 < F₂ ∧ Step4CoW.AsmTabAt w y₂.mem (y₂.mem (PE + 2)) T F₂ ∧
        y₂.mem (PE + 2 + 1) = k from
      ⟨by omega, by rw [e₂]; exact (hT.mono_mem hmx₂).mono (by omega), e₃⟩)
  have hL₃ : ArrAt (vecRep n) 1 w (x₃.comap (bM DG)).mem ((x₃.comap (bM DG)).regs MapW.pa)
      (trans X K a) F₂ := by
    show ArrAt (vecRep n) 1 w x₃.mem (x₃.regs (bM DG MapW.pa)) _ F₂
    rw [c₁, em₃]; exact hT₂'
  wram_call ((MapW.exec CG 1 1 (by omega) le_rfl (by omega) hw (x₃.comap (bM DG)) (e := T)
    (l := trans X K a) (f := F₂) c₃ c₄ c₅ hE₃ hL₃ (hfit.of_le (by omega))).rename hMi)
    with y₃ ⟨⟨hP₃, -⟩, hlo₃, hhi₃, hmem₃, -, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs (bM DG MapW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ p, y₃.regs (bM DG MapW.res) = p := ⟨_, rfl⟩
  have hP₃' : ArrAt (pieceOutRep k k) 1 w y₃.mem PC (pieces get X K T a) F₃ := by
    rw [← hPC, ← hF₃]; exact hP₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + MapW.time CG w T (trans X K a) := by rw [← hF₃]; exact hhi₃
  have k₃ : ∀ q : Fin (zone DG + 40), zone DG ≤ (q : ℕ) → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q fun j => oM j hq
  have hm₃ : ∀ b < F₂, y₃.mem b = y₂.mem b := fun b hb => by rw [hmem₃ b hb, em₃]
  have hmx₃ : ∀ b < f, y₃.mem b = x.mem b := fun b hb => by rw [hm₃ b (by omega), hmx₂ b hb]
  have y₃pe : y₃.regs pe = PE := by rw [k₃ pe (by simp), x₃pe]
  have y₃pin : y₃.regs pin = PI := by rw [k₃ pin (by simp), x₃pin]
  have y₃beta : y₃.regs beta = radix w := by rw [k₃ beta (by simp), x₃beta]
  have y₃half : y₃.regs half = w / 2 := by rw [k₃ half (by simp), x₃half]
  have y₃one : y₃.regs one = 1 := by rw [k₃ one (by simp), x₃one]
  have y₃two : y₃.regs two = 2 := by rw [k₃ two (by simp), x₃two]
  have y₃dv : y₃.regs dv = k := by rw [k₃ dv (by simp), x₃dv]
  -- 4. the concatenation
  wram_exec [hPC, hF₃, y₃dv]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have d₁ : x₄.regs (bC DG ConcatW.pa) = PC := by subst hx₄; wram_simp
  have d₂ : x₄.regs (bC DG ConcatW.dimv) = k := by subst hx₄; wram_simp
  have d₃ : x₄.regs (bC DG ConcatW.frontier) = F₃ := by subst hx₄; wram_simp
  have x₄pe : x₄.regs pe = PE := by subst hx₄; wram_simp [y₃pe]
  have x₄pin : x₄.regs pin = PI := by subst hx₄; wram_simp [y₃pin]
  have x₄beta : x₄.regs beta = radix w := by subst hx₄; wram_simp [y₃beta]
  have x₄half : x₄.regs half = w / 2 := by subst hx₄; wram_simp [y₃half]
  have x₄one : x₄.regs one = 1 := by subst hx₄; wram_simp [y₃one]
  have x₄two : x₄.regs two = 2 := by subst hx₄; wram_simp [y₃two]
  have hL₄ : ArrAt (arrRep (vecRep k) 2) 1 w (x₄.comap (bC DG)).mem
      ((x₄.comap (bC DG)).regs ConcatW.pa) (pieces get X K T a) F₃ := by
    show ArrAt (arrRep (vecRep k) 2) 1 w x₄.mem (x₄.regs (bC DG ConcatW.pa)) _ F₃
    rw [d₁, em₄]; exact arrAt_pieces_of hP₃'
  wram_call ((ConcatW.exec hw (x₄.comap (bC DG)) 2 (by omega) le_rfl
    (ls := pieces get X K T a) (f := F₃) d₃ hL₄ (hfit.of_le (by omega))).rename hCi)
    with y₄ ⟨⟨hQ₄, hdim₄⟩, hlo₄, hhi₄, hmem₄, -, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs (bC DG ConcatW.frontier) = F := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ p, y₄.regs (bC DG ConcatW.res) = p := ⟨_, rfl⟩
  have hQ₄' : ArrAt (vecRep k) 2 w y₄.mem PT (pieces get X K T a).flatten F₄ := by
    rw [← hPT, ← hF₄]; exact hQ₄
  have hdim₄' : y₄.mem (PT + 1) = k := by
    have e := hdim₄ trivial
    rw [← hPT]
    exact e.trans d₂
  have hlo₄' : F₃ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F₃ + ConcatW.time (pieces get X K T a).length
      (pieces get X K T a).flatten.length := by rw [← hF₄]; exact hhi₄
  have k₄ : ∀ q : Fin (zone DG + 40), zone DG ≤ (q : ℕ) → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q fun j => oC j hq
  have hm₄ : ∀ b < F₃, y₄.mem b = y₃.mem b := fun b hb => by rw [hmem₄ b hb, em₄]
  have hmx₄ : ∀ b < f, y₄.mem b = x.mem b := fun b hb => by rw [hm₄ b (by omega), hmx₃ b hb]
  have y₄pe : y₄.regs pe = PE := by rw [k₄ pe (by simp), x₄pe]
  have y₄pin : y₄.regs pin = PI := by rw [k₄ pin (by simp), x₄pin]
  have y₄beta : y₄.regs beta = radix w := by rw [k₄ beta (by simp), x₄beta]
  have y₄half : y₄.regs half = w / 2 := by rw [k₄ half (by simp), x₄half]
  have y₄one : y₄.regs one = 1 := by rw [k₄ one (by simp), x₄one]
  have y₄two : y₄.regs two = 2 := by rw [k₄ two (by simp), x₄two]
  have hV : VecListAt w y₄.mem PT (pieces get X K T a).flatten.get F₄ :=
    vecListAt_iff.2 ⟨hQ₄', hdim₄'⟩
  have ha₄ : VecAt w y₄.mem PI a F₄ := RatVec.vecAt_mono (ha.mono_mem hmx₄) (by omega)
  have f₅ : Fits w (F₄ + 1) := hfit.of_le (by omega)
  have f₆ : Fits w (F₄ + 2) := hfit.of_le (by omega)
  -- 5. the piece record
  wram_exec [hPT, hF₄, y₄pin, y₄one, y₄two]
  refine ⟨⟨by wram_simp; simp, fun b hb => ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun b hb => by wram_simp; exact hmx₄ b hb, fun q hq => ?_⟩
  · have hb' := Option.some.inj hb
    subst hb'
    rw [← pieces_flatten]
    refine pieceAt_of (P := F₄) (F := F₄ + 2) ha₄ hV (fun b hb => ?_) le_rfl (by omega) ?_ ?_
      ?_ ?_
    · wram_simp
    · wram_simp
    · wram_simp
    · wram_simp
    · wram_simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · wram_simp; rw [y₄pe, hPE]
    · wram_simp; rw [y₄pin, hPI]
    · wram_simp; rw [y₄beta, hbeta]
    · wram_simp; rw [y₄half, hhalf]

end SliceW

/-- **The piece of a key as an element routine** (contract `ElemCode`): for a getter `CG`, the
environment `[→X, →K, →T, k]` and a key `a`, the piece
`(a, (Step4CoW.keyFilter X K a).flatMap fun c => get T (a + c))`. -/
def sliceCode {DG : ElemData} {k : ℕ} {get : AsmTab n n' → Vec n → List (Vec k)}
    (CG : ElemCode DG (tabDimRep n n' k) (vecRep n) (pieceOutRep k k) (fun T y => some (get T y)))
    (X K : List (Vec n)) (T : AsmTab n n') :
    ElemCode (SliceW.data DG) (sliceEnvRep n n' k X K T) (vecRep n) (pieceRep n k)
      (fun _ a => some (a, (Step4CoW.keyFilter X K a).flatMap fun c => get T (a + c))) where
  roles_nodup := by simp [SliceW.data, Fin.ext_iff]
  time := fun w _ a => SliceW.time CG w X K T a
  exec := fun {_} x {_} {_} {_} hw hbeta hhalf hf he ha hfit =>
    SliceW.exec CG hw x hbeta hhalf hf he ha hfit

end AsmPhaseW

end SingleExponentialLIP.WordRAM
