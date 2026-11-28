import SingleExponentialLIP.WordRAM.Machine.AsmPhase2
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseGet2
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseGet3

/-!
# Lemma 18 on the word RAM: the source pieces of a first-order instance

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2, on the first-order instances of
`Algorithm/AssemblyTab.lean`); no numbered statement of the paper is proved here.

* `pieceOutRep k dv`: a piece as an array after two header cells (`ArrAt (vecRep k) 2`) whose
  second cell holds the dimension `k` when `dv = k` (`pieceOutRep_iff`: for `dv = k`, a
  `VecListAt`); `arrAt_pieces_of`: an array of such pieces is an array for `ConcatW`.
* `tabDimRep n n' dv`: the environment record `[→T, dv]` of an instance and a number.
* **`GetPW`** (`getPCode n n' dv : ElemCode getPData (tabDimRep n n' dv) (vecRep n)
  (pieceOutRep n dv) fun T y => some (T.getP y)`): the source piece `T.getP y =
  asmPieceGet T.P (asmKeys T.keysY y)` (`AsmKeysW`, then `PieceGetW` with `dimv = dv`), as an
  element routine of `MapW`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

variable {n n' : ℕ}

/-! ### Representations -/

section Reps

/-- **A piece** as an array after two header cells, the second holding the dimension `k` when
`dv = k`. -/
def pieceOutRep (k dv : ℕ) : MemRep (List (Vec k)) :=
  ⟨fun w m p L f => ArrAt (vecRep k) 2 w m p L f ∧ (dv = k → m (p + 1) = k),
    fun h hm => ⟨h.1.mono_mem hm, fun hk => by
      rw [hm _ (by have := h.1.1; have := h.1.2.1; omega)]; exact h.2 hk⟩,
    fun h hf => ⟨h.1.mono hf, h.2⟩⟩

/-- For `dv = k`, a piece is a list of vectors (`VecListAt`). -/
theorem pieceOutRep_iff {w : ℕ} {m : ℕ → ℕ} {p f k : ℕ} {L : List (Vec k)} :
    (pieceOutRep k k).At w m p L f ↔ VecListAt w m p L.get f := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact vecListAt_iff.2 ⟨h₁, h₂ rfl⟩
  · intro h
    exact ⟨(vecListAt_iff.1 h).1, fun _ => (vecListAt_iff.1 h).2⟩

/-- An array of pieces is an array of arrays (the input of `ConcatW`). -/
theorem arrAt_pieces_of {w : ℕ} {m : ℕ → ℕ} {p f k dv : ℕ} {ls : List (List (Vec k))}
    (h : ArrAt (pieceOutRep k dv) 1 w m p ls f) : ArrAt (arrRep (vecRep k) 2) 1 w m p ls f :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi => (h.2.2.2 i hi).1⟩

/-- An array of pieces of the right dimension is a list of lists of vectors. -/
theorem vecListListAt_of_pieces {w : ℕ} {m : ℕ → ℕ} {p f k : ℕ} {ls : List (List (Vec k))}
    (h : ArrAt (pieceOutRep k k) 1 w m p ls f) : DichotomyW.VecListListAt w m p ls f :=
  vecListListAt_iff.2 ⟨h.1, h.2.1, h.2.2.1, fun i hi => pieceOutRep_iff.1 (h.2.2.2 i hi)⟩

/-- **An instance with a number** `(T, dv)` as the two-cell record `[→T, dv]`. -/
def tabDimRep (n n' dv : ℕ) : MemRep (AsmTab n n') :=
  ⟨fun w m p T f => p + 1 < f ∧ Step4CoW.AsmTabAt w m (m p) T f ∧ m (p + 1) = dv,
    fun h hm => ⟨h.1, by rw [hm _ (by have := h.1; omega)]; exact h.2.1.mono_mem hm,
      by rw [hm _ h.1]; exact h.2.2⟩,
    fun h hf => ⟨by have := h.1; omega, h.2.1.mono hf, h.2.2⟩⟩

end Reps

/-! ### The source pieces -/

namespace GetPW

/-- Input: the environment `[→T, dv]` (preserved). -/
abbrev pe : Fin 230 := 190
/-- Input: the label (preserved). -/
abbrev pin : Fin 230 := 191
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 230 := 192
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 230 := 193
/-- The first free address. -/
abbrev frontier : Fin 230 := 194
/-- Output: the piece. -/
abbrev res : Fin 230 := 195
/-- Output: always `1`. -/
abbrev ok : Fin 230 := 196
/-- Constant one. -/
abbrev one : Fin 230 := 197
/-- Scratch. -/
abbrev t : Fin 230 := 198
/-- The instance. -/
abbrev pT : Fin 230 := 199
/-- The dimension written into an empty piece. -/
abbrev dv : Fin 230 := 200
/-- The mapped label. -/
abbrev kk : Fin 230 := 201

/-- Bank register `AsmKeysW.pk`. -/
abbrev kPk : Fin 230 := 160
/-- Bank register `AsmKeysW.pz`. -/
abbrev kPz : Fin 230 := 161
/-- Bank register `AsmKeysW.beta`. -/
abbrev kBeta : Fin 230 := 162
/-- Bank register `AsmKeysW.half`. -/
abbrev kHalf : Fin 230 := 163
/-- Bank register `AsmKeysW.frontier`. -/
abbrev kFrontier : Fin 230 := 164
/-- Bank register `AsmKeysW.res`. -/
abbrev kRes : Fin 230 := 165
/-- Bank register `PieceGetW.pt`. -/
abbrev gPt : Fin 230 := 87
/-- Bank register `PieceGetW.py`. -/
abbrev gPy : Fin 230 := 88
/-- Bank register `PieceGetW.dimv`. -/
abbrev gDimv : Fin 230 := 89
/-- Bank register `PieceGetW.beta`. -/
abbrev gBeta : Fin 230 := 90
/-- Bank register `PieceGetW.frontier`. -/
abbrev gFrontier : Fin 230 := 91
/-- Bank register `PieceGetW.res`. -/
abbrev gRes : Fin 230 := 92

/-- The bank of `AsmKeysW`. -/
abbrev bK : Fin 190 → Fin 230 := natBank (by norm_num)
/-- The bank of `PieceGetW`. -/
abbrev bG : Fin 110 → Fin 230 := natBank (by norm_num)

/-- **The source piece**: the pending maps of the source labels (`AsmKeysW`), then the lookup in
the source pieces (`PieceGetW`). -/
def program : Code .standard 230 := ram[
  one ← #1; ok ← one; pT ← *pe; t ← pe + one; dv ← *t;
  t ← #8; t ← pT + t; t ← *t;
  kPk ← t; kPz ← pin; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪AsmKeysW.program.rename bK⟫;
  kk ← kRes; frontier ← kFrontier;
  t ← #5; t ← pT + t; t ← *t;
  gPt ← t; gPy ← kk; gDimv ← dv; gBeta ← beta; gFrontier ← frontier;
  ⟪PieceGetW.program.rename bG⟫;
  res ← gRes; frontier ← gFrontier ]

/-- **The instruction bound** (also a bound on the cells). -/
def time (w : ℕ) (T : AsmTab n n') (y : Vec n) : ℕ :=
  AsmKeysW.time T.keysY y + PieceGetW.time w T.P (asmKeys T.keysY y) + 40

set_option maxHeartbeats 8000000 in
/-- **The source piece on the word RAM.** For `w ≥ 2`, the environment `[→T, dv]` at `pe` and a
label `y` at `pin` (`VecAt`), below the frontier `f`, with `f + time w T y` fitting a word, the
program sets `ok = 1` and leaves the piece `T.getP y` at `res` (`pieceOutRep n dv`), within
`time w T y` instructions; in the shape `CitedRun` (`pe`, `pin`, `beta`, `half` preserved). -/
theorem exec {w : ℕ} (x : Data 230) {T : AsmTab n n'} {y : Vec n} {f d₀ : ℕ} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (he : (tabDimRep n n' d₀).At w x.mem (x.regs pe) T f)
    (hy : (vecRep n).At w x.mem (x.regs pin) y f) (hfit : Fits w (f + time w T y)) :
    CitedRun w program x frontier [pe, pin, beta, half] f (time w T y) fun z =>
      z.regs ok = (if (some (T.getP y)).isSome then 1 else 0) ∧
        ∀ b, some (T.getP y) = some b → (pieceOutRep n d₀).At w z.mem (z.regs res) b
          (z.regs frontier) := by
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  obtain ⟨PI, hPI⟩ : ∃ p, x.regs pin = p := ⟨_, rfl⟩
  rw [hPE] at he
  rw [hPI] at hy
  obtain ⟨he0, hT, hdv⟩ := he
  obtain ⟨PT, hPT⟩ : ∃ p, x.mem PE = p := ⟨_, rfl⟩
  rw [hPT] at hT
  obtain ⟨hT9, -, -, -, -, -, hTP, -, -, hTkY, -⟩ := hT
  obtain ⟨PKY, hPKY⟩ : ∃ p, x.mem (PT + 8) = p := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ p, x.mem (PT + 5) = p := ⟨_, rfl⟩
  rw [hPKY] at hTkY
  rw [hPP] at hTP
  have htm : time w T y =
      AsmKeysW.time T.keysY y + PieceGetW.time w T.P (asmKeys T.keysY y) + 40 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have fe1 : Fits w (PE + 1) := hfit.of_le (by omega)
  have i8 : Fits w 8 := hfit.of_le (by omega)
  have i5 : Fits w 5 := hfit.of_le (by omega)
  have fT8 : Fits w (PT + 8) := hfit.of_le (by omega)
  have fT5 : Fits w (PT + 5) := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hPE, hPT, hdv, hPKY, hPI, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bK AsmKeysW.pk) = PKY := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bK AsmKeysW.pz) = PI := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bK AsmKeysW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bK AsmKeysW.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bK AsmKeysW.frontier) = f := by subst hx₁; wram_simp
  have x₁pT : x₁.regs pT = PT := by subst hx₁; wram_simp
  have x₁dv : x₁.regs dv = d₀ := by subst hx₁; wram_simp
  have x₁pe : x₁.regs pe = PE := by subst hx₁; wram_simp [hPE]
  have x₁pin : x₁.regs pin = PI := by subst hx₁; wram_simp [hPI]
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have x₁ok : x₁.regs ok = 1 := by subst hx₁; wram_simp
  have hkA : Step4CoW.AsmKeysAt w (x₁.comap bK).mem ((x₁.comap bK).regs AsmKeysW.pk) T.keysY
      f := by
    show Step4CoW.AsmKeysAt w x₁.mem (x₁.regs (bK AsmKeysW.pk)) T.keysY f
    rw [a₁, em₁]; exact hTkY
  have hzA : VecAt w (x₁.comap bK).mem ((x₁.comap bK).regs AsmKeysW.pz) y f := by
    show VecAt w x₁.mem (x₁.regs (bK AsmKeysW.pz)) y f
    rw [a₂, em₁]; exact hy
  wram_call ((AsmKeysW.exec hw (x₁.comap bK) (ks := T.keysY) (z := y) (f := f) a₃ a₄ a₅ hkA hzA
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₁ ⟨hK₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs kFrontier = F := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ p, y₁.regs kRes = p := ⟨_, rfl⟩
  have hK₁' : VecAt w y₁.mem K (asmKeys T.keysY y) F₁ := by rw [← hK, ← hF₁]; exact hK₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + AsmKeysW.time T.keysY y := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 230, 190 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁pT : y₁.regs pT = PT := by rw [k₁ pT (by decide), x₁pT]
  have y₁dv : y₁.regs dv = d₀ := by rw [k₁ dv (by decide), x₁dv]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), x₁beta]
  have hyP : y₁.mem (PT + 5) = PP := by rw [hm₁ _ (by omega), hPP]
  wram_exec [hK, hF₁, y₁pT, hyP, y₁dv, y₁beta]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (bG PieceGetW.pt) = PP := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bG PieceGetW.py) = K := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bG PieceGetW.dimv) = d₀ := by subst hx₂; wram_simp
  have b₄ : x₂.regs (bG PieceGetW.beta) = radix w := by subst hx₂; wram_simp
  have b₅ : x₂.regs (bG PieceGetW.frontier) = F₁ := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 230, 190 ≤ q.val → q ≠ kk → q ≠ frontier → q ≠ t →
      x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ : q ≠ gPt := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ gPy := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ gDimv := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ gBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ gFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have hPG : Step4CoW.PieceTabAt w (x₂.comap bG).mem ((x₂.comap bG).regs PieceGetW.pt) T.P
      F₁ := by
    show Step4CoW.PieceTabAt w x₂.mem (x₂.regs (bG PieceGetW.pt)) T.P F₁
    rw [b₁, em₂]; exact (hTP.mono_mem hm₁).mono hlo₁'
  have hYG : VecAt w (x₂.comap bG).mem ((x₂.comap bG).regs PieceGetW.py) (asmKeys T.keysY y)
      F₁ := by
    show VecAt w x₂.mem (x₂.regs (bG PieceGetW.py)) _ F₁
    rw [b₂, em₂]; exact hK₁'
  wram_call ((PieceGetW.exec hw (x₂.comap bG) (tb := T.P) (y := asmKeys T.keysY y) (f := F₁)
    b₄ b₅ hPG hYG (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₂ ⟨⟨hA₂, hd₂⟩, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs gFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs gRes = p := ⟨_, rfl⟩
  have hA₂' : ArrAt (vecRep n) 2 w y₂.mem R₂ (T.getP y) F₂ := by
    rw [← hR₂, ← hF₂]; exact hA₂
  have hd₂' : d₀ = n → y₂.mem (R₂ + 1) = n := by
    intro h
    have h₁ : y₂.mem (y₂.regs gRes + 1) = n := hd₂ (by
        show x₂.regs (bG PieceGetW.dimv) = _
        rw [b₃, h])
    rw [← hR₂]; exact h₁
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + PieceGetW.time w T.P (asmKeys T.keysY y) := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin 230, 190 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have hmx : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), hm₁ a ha]
  have kq : ∀ q : Fin 230, 190 ≤ q.val → q ≠ kk → q ≠ frontier → q ≠ t →
      y₂.regs q = x₁.regs q := fun q hq h₁ h₂ h₃ => by rw [k₂ q hq, g₂ q hq h₁ h₂ h₃, k₁ q hq]
  wram_exec [hR₂, hF₂]
  refine ⟨⟨?_, fun b hb => ?_⟩, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmx a ha, fun q hq => ?_⟩
  · wram_simp
    rw [kq ok (by decide) (by decide) (by decide) (by decide), x₁ok]
    rfl
  · rw [Option.some.injEq] at hb
    subst hb
    wram_simp
    exact ⟨hA₂', hd₂'⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · wram_simp; rw [kq pe (by decide) (by decide) (by decide) (by decide), x₁pe, hPE]
    · wram_simp; rw [kq pin (by decide) (by decide) (by decide) (by decide), x₁pin, hPI]
    · wram_simp; rw [kq beta (by decide) (by decide) (by decide) (by decide), x₁beta, hbeta]
    · wram_simp; rw [kq half (by decide) (by decide) (by decide) (by decide), x₁half, hhalf]

end GetPW

/-- The code data of the source pieces. -/
def getPData : ElemData :=
  ⟨230, GetPW.program, GetPW.pe, GetPW.pin, GetPW.beta, GetPW.half, GetPW.frontier, GetPW.res,
    GetPW.ok⟩

/-- **The source pieces as an element routine** of `MapW`: `T.getP y` in the environment
`[→T, dv]`. -/
def getPCode (n n' dv : ℕ) :
    ElemCode getPData (tabDimRep n n' dv) (vecRep n) (pieceOutRep n dv)
      (fun T y => some (T.getP y)) where
  roles_nodup := by decide
  time := fun w T y => GetPW.time w T y
  exec := fun {_} x {_} {_} {_} hw hbeta hhalf hf he ha hfit =>
    GetPW.exec x hw hbeta hhalf hf he ha hfit

end AsmPhaseW

end SingleExponentialLIP.WordRAM
