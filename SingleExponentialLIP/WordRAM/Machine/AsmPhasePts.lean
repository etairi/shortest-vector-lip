import SingleExponentialLIP.WordRAM.Machine.AsmPhaseConcat
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseGet6

/-!
# Lemma 18 on the word RAM: the points of a first-order instance

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2, on the first-order instances of
`Algorithm/AssemblyTab.lean`); no numbered statement of the paper is proved here.

**`ptsCode : AsmCoW.PtsCode`** (`PtsW`): from a pointer to an instance `T` (`AsmTabAt`), the
points `T.pts = ⨆_{y ∈ Y} P_y` (`VecListAt`, in `res`) and the counts `|T.pts.dedup|` (`cnt`) and
`|T.pts'.dedup|` (`cnt'`). The environment `[→T, n]` is written first, with the dimension `n` read
from the header of the basis; then the source pieces of the labels (`MapW` with `getPCode`), their
concatenation with `n` in the header (`ConcatW`) and its distinct entries (`DedupW`); then the
target pieces (`MapW` with `getPpCode`) and their concatenation; if it is not empty, the dimension
`n'` is read from its first vector, and the concatenation is formed again with `n'` in the header
for the distinct entries (`DedupW`); otherwise the count is `0`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

namespace PtsW

/-- Input: the instance. -/
abbrev pt : Fin 300 := 264
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 300 := 265
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 300 := 266
/-- The first free address. -/
abbrev frontier : Fin 300 := 267
/-- Output: the points. -/
abbrev res : Fin 300 := 268
/-- Output: the number of distinct source points. -/
abbrev cnt : Fin 300 := 269
/-- Output: the number of distinct target points. -/
abbrev cntP : Fin 300 := 270
/-- Constant one. -/
abbrev one : Fin 300 := 271
/-- Constant two. -/
abbrev two : Fin 300 := 272
/-- Constant zero. -/
abbrev zero : Fin 300 := 273
/-- Scratch. -/
abbrev t : Fin 300 := 274
/-- The environment `[→T, n]`. -/
abbrev pe : Fin 300 := 275
/-- The dimension `n`. -/
abbrev dn : Fin 300 := 276
/-- The pieces. -/
abbrev pc : Fin 300 := 277
/-- The concatenation of the target pieces. -/
abbrev qq : Fin 300 := 278
/-- The dimension `n'`. -/
abbrev dd : Fin 300 := 279
/-- The number of target points. -/
abbrev len : Fin 300 := 280

/-- Bank register `MapW.pa`. -/
abbrev mPa : Fin 300 := 240
/-- Bank register `MapW.pe`. -/
abbrev mPe : Fin 300 := 241
/-- Bank register `MapW.beta`. -/
abbrev mBeta : Fin 300 := 242
/-- Bank register `MapW.half`. -/
abbrev mHalf : Fin 300 := 243
/-- Bank register `MapW.frontier`. -/
abbrev mFrontier : Fin 300 := 244
/-- Bank register `MapW.res`. -/
abbrev mRes : Fin 300 := 245
/-- Bank register `MapW.dimv`. -/
abbrev mDimv : Fin 300 := 246
/-- Bank register `ConcatW.pa`. -/
abbrev cPa : Fin 300 := 10
/-- Bank register `ConcatW.frontier`. -/
abbrev cFrontier : Fin 300 := 11
/-- Bank register `ConcatW.res`. -/
abbrev cRes : Fin 300 := 12
/-- Bank register `ConcatW.dimv`. -/
abbrev cDimv : Fin 300 := 13
/-- Bank register `DedupW.pl`. -/
abbrev dPl : Fin 300 := 102
/-- Bank register `DedupW.beta`. -/
abbrev dBeta : Fin 300 := 103
/-- Bank register `DedupW.frontier`. -/
abbrev dFrontier : Fin 300 := 104
/-- Bank register `DedupW.res`. -/
abbrev dRes : Fin 300 := 105

/-- The bank of `MapW` with `getPCode`. -/
abbrev bM : Fin (getPData.r + 34) → Fin 300 := natBank (by decide)
/-- The bank of `MapW` with `getPpCode`. -/
abbrev bM' : Fin (getPpData.r + 34) → Fin 300 := natBank (by decide)
/-- The bank of `ConcatW`. -/
abbrev bC : Fin 30 → Fin 300 := natBank (by norm_num)
/-- The bank of `DedupW`. -/
abbrev bD : Fin 120 → Fin 300 := natBank (by norm_num)

/-- **The points and their counts**: the environment `[→T, n]`; the source pieces, their
concatenation and its distinct entries; the target pieces, their concatenation, and, if it is not
empty, the concatenation with the dimension of its first vector and its distinct entries. -/
def program : Code .standard 300 := ram[
  one ← #1; two ← #2; zero ← #0;
  t ← pt + one; t ← *t; t ← t + one; dn ← *t;
  pe ← frontier; *pe ← pt; t ← pe + one; *t ← dn; frontier ← pe + two;
  t ← #3; t ← pt + t; t ← *t;
  mPa ← t; mPe ← pe; mBeta ← beta; mHalf ← half; mFrontier ← frontier; mDimv ← zero;
  ⟪(MapW.program getPData 2 1).rename bM⟫;
  pc ← mRes; frontier ← mFrontier;
  cPa ← pc; cFrontier ← frontier; cDimv ← dn;
  ⟪(ConcatW.program 2).rename bC⟫;
  res ← cRes; frontier ← cFrontier;
  dPl ← res; dBeta ← beta; dFrontier ← frontier;
  ⟪DedupW.program.rename bD⟫;
  t ← dRes; cnt ← *t; frontier ← dFrontier;
  t ← #4; t ← pt + t; t ← *t;
  mPa ← t; mPe ← pe; mBeta ← beta; mHalf ← half; mFrontier ← frontier; mDimv ← zero;
  ⟪(MapW.program getPpData 2 1).rename bM'⟫;
  pc ← mRes; frontier ← mFrontier;
  cPa ← pc; cFrontier ← frontier; cDimv ← zero;
  ⟪(ConcatW.program 2).rename bC⟫;
  qq ← cRes; frontier ← cFrontier; len ← *qq;
  if len = zero then [ cntP ← zero ]
  else [
    t ← qq + two; t ← *t; dd ← *t;
    cPa ← pc; cFrontier ← frontier; cDimv ← dd;
    ⟪(ConcatW.program 2).rename bC⟫;
    qq ← cRes; frontier ← cFrontier;
    dPl ← qq; dBeta ← beta; dFrontier ← frontier;
    ⟪DedupW.program.rename bD⟫;
    t ← dRes; cntP ← *t; frontier ← dFrontier ] ]

/-- **The instruction bound** (also a bound on the cells). -/
def time (w : ℕ) {n n' : ℕ} (T : AsmTab n n') : ℕ :=
  MapW.time (getPCode n n' n) w T T.Y +
    ConcatW.time (T.Y.map T.getP).length (T.Y.map T.getP).flatten.length +
    DedupW.time n T.pts.length (listDigits w T.pts) + MapW.time (getPpCode n n' n) w T T.Z +
    2 * ConcatW.time (T.Z.map T.getP').length (T.Z.map T.getP').flatten.length +
    DedupW.time n' T.pts'.length (listDigits w T.pts') + 100

/-- The results of a total element routine. -/
theorem filterMap_some {α β : Type*} (g : α → β) (l : List α) :
    l.filterMap (fun a => some (g a)) = l.map g :=
  congrFun List.filterMap_eq_map' l

set_option maxHeartbeats 40000000 in
/-- **The points on the word RAM.** For `w ≥ 2` and an instance `T` at `pt` (`AsmTabAt`) below
the frontier `f`, with `f + time w T` fitting a word, the program leaves the points `T.pts` at
`res` (`VecListAt`), `|T.pts.dedup|` in `cnt` and `|T.pts'.dedup|` in `cntP`, within `time w T`
instructions; in the shape `CitedRun` (`beta`, `half` preserved). -/
theorem exec {w : ℕ} (x : Data 300) {n n' f : ℕ} {T : AsmTab n n'} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hT : Step4CoW.AsmTabAt w x.mem (x.regs pt) T f) (hfit : Fits w (f + time w T)) :
    CitedRun w program x frontier [beta, half] f (time w T) fun y =>
      VecListAt w y.mem (y.regs res) T.pts.get (y.regs frontier) ∧
        y.regs cnt = T.pts.dedup.length ∧ y.regs cntP = T.pts'.dedup.length := by
  obtain ⟨PT, hPT⟩ : ∃ p, x.regs pt = p := ⟨_, rfl⟩
  rw [hPT] at hT
  have hT' := hT
  obtain ⟨hT9, -, hTb, -, hTY, hTZ, -, -, -, -, -⟩ := hT'
  obtain ⟨PB, hPB⟩ : ∃ p, x.mem (PT + 1) = p := ⟨_, rfl⟩
  obtain ⟨PY, hPY⟩ : ∃ p, x.mem (PT + 3) = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.mem (PT + 4) = p := ⟨_, rfl⟩
  rw [hPB] at hTb
  rw [hPY] at hTY
  rw [hPZ] at hTZ
  have hdn : x.mem (PB + 1) = n := hTb.2.2.1
  have hPB1 : PB + 1 < f := by have := hTb.1; omega
  have htm : time w T = MapW.time (getPCode n n' n) w T T.Y +
      ConcatW.time (T.Y.map T.getP).length (T.Y.map T.getP).flatten.length +
      DedupW.time n T.pts.length (listDigits w T.pts) + MapW.time (getPpCode n n' n) w T T.Z +
      2 * ConcatW.time (T.Z.map T.getP').length (T.Z.map T.getP').flatten.length +
      DedupW.time n' T.pts'.length (listDigits w T.pts') + 100 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := h1.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have h4 : Fits w 4 := hfit.of_le (by omega)
  have fT1 : Fits w (PT + 1) := hfit.of_le (by omega)
  have fT3 : Fits w (PT + 3) := hfit.of_le (by omega)
  have fT4 : Fits w (PT + 4) := hfit.of_le (by omega)
  have fB1 : Fits w (PB + 1) := hfit.of_le (by omega)
  have ff1 : Fits w (f + 1) := hfit.of_le (by omega)
  have ff2 : Fits w (f + 2) := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hPT, hPB, hdn, hf, hPY, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ a < f, x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have x₁m0 : x₁.mem f = PT := by subst hx₁; wram_simp
  have x₁m1 : x₁.mem (f + 1) = n := by subst hx₁; wram_simp
  have a₁ : x₁.regs mPa = PY := by subst hx₁; wram_simp
  have a₂ : x₁.regs mPe = f := by subst hx₁; wram_simp
  have a₃ : x₁.regs mBeta = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs mHalf = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs mFrontier = f + 2 := by subst hx₁; wram_simp
  have x₁pe : x₁.regs pe = f := by subst hx₁; wram_simp
  have x₁dn : x₁.regs dn = n := by subst hx₁; wram_simp
  have x₁pt : x₁.regs pt = PT := by subst hx₁; wram_simp [hPT]
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have hE₁ : (tabDimRep n n' n).At w x₁.mem f T (f + 2) := by
    refine ⟨by omega, ?_, x₁m1⟩
    rw [x₁m0]
    exact (hT.mono_mem em₁).mono (by omega)
  have hY₁ : ArrAt (vecRep n) 2 w x₁.mem PY T.Y (f + 2) :=
    ((arrAt_of_vecListAt hTY).mono_mem em₁).mono (by omega)
  wram_call ((MapW.exec (getPCode n n' n) 2 1 le_rfl le_rfl (by omega) hw (x₁.comap bM)
    (e := T) (l := T.Y) (f := f + 2) (by exact a₃) (by exact a₄) (by exact a₅)
    (by show (tabDimRep n n' n).At w x₁.mem (x₁.regs mPe) T (f + 2); rw [a₂]; exact hE₁)
    (by show ArrAt (vecRep n) 2 w x₁.mem (x₁.regs mPa) T.Y (f + 2); rw [a₁]; exact hY₁)
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₁ ⟨⟨hA₁, -⟩, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs mFrontier = F := ⟨_, rfl⟩
  obtain ⟨PC₁, hPC₁⟩ : ∃ p, y₁.regs mRes = p := ⟨_, rfl⟩
  have hfmY : T.Y.filterMap (fun y => some (T.getP y)) = T.Y.map T.getP := filterMap_some _ _
  have hA₁' : ArrAt (pieceOutRep n n) 1 w y₁.mem PC₁ (T.Y.map T.getP) F₁ := by
    rw [← hfmY, ← hPC₁, ← hF₁]; exact hA₁
  have hlo₁' : f + 2 ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + 2 + MapW.time (getPCode n n' n) w T T.Y := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 300, 264 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ (le_trans (by decide) hq))
  have hm₁ : ∀ a < f + 2, y₁.mem a = x₁.mem a := hmem₁
  have y₁dn : y₁.regs dn = n := by rw [k₁ dn (by decide), x₁dn]
  wram_exec [hPC₁, hF₁, y₁dn]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs cPa = PC₁ := by subst hx₂; wram_simp
  have b₂ : x₂.regs cFrontier = F₁ := by subst hx₂; wram_simp
  have b₃ : x₂.regs cDimv = n := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 300, 264 ≤ q.val → q ≠ pc → q ≠ frontier → x₂.regs q = y₁.regs q := by
    intro q' hq h₁ h₂
    have n₁ : q' ≠ cPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q' ≠ cFrontier := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q' ≠ cDimv := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have hL₂ : ArrAt (arrRep (vecRep n) 2) 1 w (x₂.comap bC).mem ((x₂.comap bC).regs ConcatW.pa)
      (T.Y.map T.getP) F₁ := by
    show ArrAt (arrRep (vecRep n) 2) 1 w x₂.mem (x₂.regs cPa) (T.Y.map T.getP) F₁
    rw [b₁, em₂]; exact arrAt_pieces_of hA₁'
  wram_call ((ConcatW.exec hw (x₂.comap bC) 2 (by omega) le_rfl (ls := T.Y.map T.getP) (f := F₁)
    (by exact b₂) hL₂ (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₂ ⟨⟨hC₂, hd₂⟩, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs cFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs cRes = p := ⟨_, rfl⟩
  have hpts : (T.Y.map T.getP).flatten = T.pts := rfl
  have hV₂ : VecListAt w y₂.mem R₂ T.pts.get F₂ := by
    refine vecListAt_iff.2 ⟨?_, ?_⟩
    · rw [← hpts, ← hR₂, ← hF₂]; exact hC₂
    · have h₁ : y₂.mem (y₂.regs cRes + 1) = x₂.regs cDimv := hd₂ trivial
      rw [← hR₂, h₁, b₃]
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + ConcatW.time (T.Y.map T.getP).length
      (T.Y.map T.getP).flatten.length := by
    rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin 300, 264 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₂ : ∀ a < F₁, y₂.mem a = x₂.mem a := hmem₂
  have hmx₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hm₂ a (by omega), em₂, hm₁ a (by omega), em₁ a ha]
  have hmE₂ : ∀ a < f + 2, y₂.mem a = x₁.mem a := fun a ha => by
    rw [hm₂ a (by omega), em₂, hm₁ a ha]
  have r₂ : ∀ q : Fin 300, 264 ≤ q.val → q ≠ pc → q ≠ frontier → y₂.regs q = x₁.regs q :=
    fun q hq h₁ h₂ => by rw [k₂ q hq, g₂ q hq h₁ h₂, k₁ q hq]
  have y₂beta : y₂.regs beta = radix w := by
    rw [r₂ beta (by decide) (by decide) (by decide), x₁beta]
  wram_exec [hR₂, hF₂, y₂beta]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have c₁ : x₃.regs dPl = R₂ := by subst hx₃; wram_simp
  have c₂ : x₃.regs dBeta = radix w := by subst hx₃; wram_simp
  have c₃ : x₃.regs dFrontier = F₂ := by subst hx₃; wram_simp
  have x₃res : x₃.regs res = R₂ := by subst hx₃; wram_simp
  have g₃ : ∀ q : Fin 300, 264 ≤ q.val → q ≠ res → q ≠ frontier → x₃.regs q = y₂.regs q := by
    intro q' hq h₁ h₂
    have n₁ : q' ≠ dPl := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q' ≠ dBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q' ≠ dFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
  wram_call ((DedupW.exec hw (x₃.comap bD) (L := T.pts) (f := F₂) (by exact c₂) (by exact c₃)
    (by show VecListAt w x₃.mem (x₃.regs dPl) T.pts.get F₂; rw [c₁, em₃]; exact hV₂)
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₃ ⟨hD₃, hlo₃, hhi₃, hmem₃, -, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs dFrontier = F := ⟨_, rfl⟩
  obtain ⟨R₃, hR₃⟩ : ∃ p, y₃.regs dRes = p := ⟨_, rfl⟩
  have hD₃' : VecListAt w y₃.mem R₃ T.pts.dedup.get F₃ := by rw [← hR₃, ← hF₃]; exact hD₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + DedupW.time n T.pts.length (listDigits w T.pts) := by
    rw [← hF₃]; exact hhi₃
  have k₃ : ∀ q : Fin 300, 264 ≤ q.val → y₃.regs q = x₃.regs q :=
    fun q hq => hout₃ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₃ : ∀ a < F₂, y₃.mem a = x₃.mem a := hmem₃
  have hcnt₃ : y₃.mem R₃ = T.pts.dedup.length := hD₃'.2.1
  have r₃ : ∀ q : Fin 300, 264 ≤ q.val → q ≠ res → q ≠ frontier → q ≠ pc →
      y₃.regs q = x₁.regs q := fun q hq h₁ h₂ h₃ => by
    rw [k₃ q hq, g₃ q hq h₁ h₂, r₂ q hq h₃ h₂]
  have y₃pt : y₃.regs pt = PT := by
    rw [r₃ pt (by decide) (by decide) (by decide) (by decide), x₁pt]
  have y₃pe : y₃.regs pe = f := by
    rw [r₃ pe (by decide) (by decide) (by decide) (by decide), x₁pe]
  have y₃beta : y₃.regs beta = radix w := by
    rw [r₃ beta (by decide) (by decide) (by decide) (by decide), x₁beta]
  have y₃half : y₃.regs half = w / 2 := by
    rw [r₃ half (by decide) (by decide) (by decide) (by decide), x₁half]
  have y₃zero : y₃.regs zero = 0 := by
    rw [r₃ zero (by decide) (by decide) (by decide) (by decide), x₁zero]
  have y₃res : y₃.regs res = R₂ := by rw [k₃ res (by decide), x₃res]
  have hmz₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hm₃ a ha, em₃]
  have hmx₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
    rw [hmz₃ a (by omega), hmx₂ a ha]
  have hyPZ : y₃.mem (PT + 4) = PZ := by rw [hmx₃ _ (by omega), hPZ]
  wram_exec [hR₃, hcnt₃, hF₃, y₃pt, hyPZ, y₃pe, y₃beta, y₃half, y₃zero]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have d₁ : x₄.regs mPa = PZ := by subst hx₄; wram_simp
  have d₂ : x₄.regs mPe = f := by subst hx₄; wram_simp
  have d₃ : x₄.regs mBeta = radix w := by subst hx₄; wram_simp
  have d₄ : x₄.regs mHalf = w / 2 := by subst hx₄; wram_simp
  have d₅ : x₄.regs mFrontier = F₃ := by subst hx₄; wram_simp
  have x₄cnt : x₄.regs cnt = T.pts.dedup.length := by subst hx₄; wram_simp
  have g₄ : ∀ q : Fin 300, 264 ≤ q.val → q ≠ t → q ≠ cnt → q ≠ frontier →
      x₄.regs q = y₃.regs q := by
    intro q' hq h₁ h₂ h₃
    have n₁ : q' ≠ mPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q' ≠ mPe := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q' ≠ mBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q' ≠ mHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q' ≠ mFrontier := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q' ≠ mDimv := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₄; wram_simp
  have hE₄ : (tabDimRep n n' n).At w x₄.mem f T F₃ := by
    refine (tabDimRep n n' n).mono ((tabDimRep n n' n).mono_mem hE₁ fun a ha => ?_) (by omega)
    rw [em₄, hmz₃ a (by omega), hmE₂ a ha]
  have hZ₄ : ArrAt (vecRep n) 2 w x₄.mem PZ T.Z F₃ := by
    rw [em₄]
    exact ((arrAt_of_vecListAt hTZ).mono_mem hmx₃).mono (by omega)
  wram_call ((MapW.exec (getPpCode n n' n) 2 1 le_rfl le_rfl (by omega) hw (x₄.comap bM')
    (e := T) (l := T.Z) (f := F₃) (by exact d₃) (by exact d₄) (by exact d₅)
    (by show (tabDimRep n n' n).At w x₄.mem (x₄.regs mPe) T F₃; rw [d₂]; exact hE₄)
    (by show ArrAt (vecRep n) 2 w x₄.mem (x₄.regs mPa) T.Z F₃; rw [d₁]; exact hZ₄)
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₄ ⟨⟨hA₄, -⟩, hlo₄, hhi₄, hmem₄, -, hout₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs mFrontier = F := ⟨_, rfl⟩
  obtain ⟨PC₄, hPC₄⟩ : ∃ p, y₄.regs mRes = p := ⟨_, rfl⟩
  have hfmZ : T.Z.filterMap (fun z => some (T.getP' z)) = T.Z.map T.getP' :=
    filterMap_some _ _
  have hA₄' : ArrAt (pieceOutRep n' n) 1 w y₄.mem PC₄ (T.Z.map T.getP') F₄ := by
    rw [← hfmZ, ← hPC₄, ← hF₄]; exact hA₄
  have hlo₄' : F₃ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F₃ + MapW.time (getPpCode n n' n) w T T.Z := by rw [← hF₄]; exact hhi₄
  have k₄ : ∀ q : Fin 300, 264 ≤ q.val → y₄.regs q = x₄.regs q :=
    fun q hq => hout₄ q (natBank_ne _ (le_trans (by decide) hq))
  have hm₄ : ∀ a < F₃, y₄.mem a = x₄.mem a := hmem₄
  have hmz₄ : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by
    rw [hm₄ a (by omega), em₄, hmz₃ a ha]
  have r₄ : ∀ q : Fin 300, 264 ≤ q.val → q ≠ t → q ≠ cnt → q ≠ frontier →
      y₄.regs q = y₃.regs q := fun q hq h₁ h₂ h₃ => by rw [k₄ q hq, g₄ q hq h₁ h₂ h₃]
  have y₄zero : y₄.regs zero = 0 := by
    rw [r₄ zero (by decide) (by decide) (by decide) (by decide), y₃zero]
  wram_exec [hPC₄, hF₄, y₄zero]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have e₁ : x₅.regs cPa = PC₄ := by subst hx₅; wram_simp
  have e₂ : x₅.regs cFrontier = F₄ := by subst hx₅; wram_simp
  have x₅pc : x₅.regs pc = PC₄ := by subst hx₅; wram_simp
  have g₅ : ∀ q : Fin 300, 264 ≤ q.val → q ≠ pc → q ≠ frontier → x₅.regs q = y₄.regs q := by
    intro q' hq h₁ h₂
    have n₁ : q' ≠ cPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q' ≠ cFrontier := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q' ≠ cDimv := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₅; wram_simp
  have hL₅ : ArrAt (arrRep (vecRep n') 2) 1 w (x₅.comap bC).mem ((x₅.comap bC).regs ConcatW.pa)
      (T.Z.map T.getP') F₄ := by
    show ArrAt (arrRep (vecRep n') 2) 1 w x₅.mem (x₅.regs cPa) (T.Z.map T.getP') F₄
    rw [e₁, em₅]; exact arrAt_pieces_of hA₄'
  wram_call ((ConcatW.exec hw (x₅.comap bC) 2 (by omega) le_rfl (ls := T.Z.map T.getP')
    (f := F₄) (by exact e₂) hL₅ (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₅ ⟨⟨hC₅, -⟩, hlo₅, hhi₅, hmem₅, -, hout₅⟩
  obtain ⟨F₅, hF₅⟩ : ∃ F, y₅.regs cFrontier = F := ⟨_, rfl⟩
  obtain ⟨Q₅, hQ₅⟩ : ∃ p, y₅.regs cRes = p := ⟨_, rfl⟩
  have hpts' : (T.Z.map T.getP').flatten = T.pts' := rfl
  have hC₅' : ArrAt (vecRep n') 2 w y₅.mem Q₅ T.pts' F₅ := by
    rw [← hpts', ← hQ₅, ← hF₅]; exact hC₅
  have hlo₅' : F₄ ≤ F₅ := by rw [← hF₅]; exact hlo₅
  have hhi₅' : F₅ ≤ F₄ + ConcatW.time (T.Z.map T.getP').length
      (T.Z.map T.getP').flatten.length := by
    rw [← hF₅]; exact hhi₅
  have k₅ : ∀ q : Fin 300, 264 ≤ q.val → y₅.regs q = x₅.regs q :=
    fun q hq => hout₅ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₅ : ∀ a < F₄, y₅.mem a = x₅.mem a := hmem₅
  have hmz₅ : ∀ a < F₂, y₅.mem a = y₂.mem a := fun a ha => by
    rw [hm₅ a (by omega), em₅, hmz₄ a ha]
  have hlen₅ : y₅.mem Q₅ = T.pts'.length := hC₅'.2.2.1
  have r₅ : ∀ q : Fin 300, 264 ≤ q.val → q ≠ t → q ≠ cnt → q ≠ frontier → q ≠ pc →
      y₅.regs q = y₃.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [k₅ q hq, g₅ q hq h₄ h₃, r₄ q hq h₁ h₂ h₃]
  have y₅zero : y₅.regs zero = 0 := by
    rw [r₅ zero (by decide) (by decide) (by decide) (by decide) (by decide), y₃zero]
  have y₅two : y₅.regs two = 2 := by
    rw [r₅ two (by decide) (by decide) (by decide) (by decide) (by decide),
      r₃ two (by decide) (by decide) (by decide) (by decide), x₁two]
  have y₅beta : y₅.regs beta = radix w := by
    rw [r₅ beta (by decide) (by decide) (by decide) (by decide) (by decide), y₃beta]
  have y₅half : y₅.regs half = w / 2 := by
    rw [r₅ half (by decide) (by decide) (by decide) (by decide) (by decide), y₃half]
  have y₅res : y₅.regs res = R₂ := by
    rw [r₅ res (by decide) (by decide) (by decide) (by decide) (by decide), y₃res]
  have y₅pc : y₅.regs pc = PC₄ := by rw [k₅ pc (by decide), x₅pc]
  have y₅cnt : y₅.regs cnt = T.pts.dedup.length := by
    rw [k₅ cnt (by decide), g₅ cnt (by decide) (by decide) (by decide), k₄ cnt (by decide),
      x₄cnt]
  have hmx₅ : ∀ a < f, y₅.mem a = x.mem a := fun a ha => by
    rw [hmz₅ a (by omega), hmx₂ a ha]
  by_cases hE : T.pts'.length = 0
  · -- no target points
    have hl0 : y₅.mem Q₅ = 0 := by rw [hlen₅, hE]
    have hnil : T.pts' = [] := List.eq_nil_of_length_eq_zero hE
    wram_exec [hQ₅, hF₅, hl0, y₅zero]
    refine ⟨⟨?_, ?_, ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact hmx₅ a ha, fun q hq => ?_⟩
    · wram_simp
      rw [y₅res]
      exact Proj.vecListAt_mono (hV₂.mono_mem hmz₅) (by omega)
    · wram_simp; exact y₅cnt
    · wram_simp; simp [hnil]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · wram_simp; rw [y₅beta, hbeta]
      · wram_simp; rw [y₅half, hhalf]
  · -- the dimension of the first target point, the concatenation again, its distinct entries
    have hne : 0 < T.pts'.length := Nat.pos_of_ne_zero hE
    obtain ⟨V0, hV0⟩ : ∃ p, y₅.mem (Q₅ + 2) = p := ⟨_, rfl⟩
    have hv0 : (vecRep n').At w y₅.mem (y₅.mem (Q₅ + 2 + 0)) T.pts'[0] F₅ := hC₅'.2.2.2 0 hne
    rw [Nat.add_zero, hV0] at hv0
    have hv0' : VecAt w y₅.mem V0 T.pts'[0] F₅ := hv0
    have hdim : y₅.mem V0 = n' := hv0'.2.1
    have fq2 : Fits w (Q₅ + 2) := hfit.of_le (by have := hC₅'.2.1; omega)
    wram_exec [hQ₅, hF₅, hlen₅, y₅zero, hE, y₅two, hV0, hdim, y₅pc]
    refine WP.name fun x₆ hx₆ => ?_
    have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
    have f₁ : x₆.regs cPa = PC₄ := by subst hx₆; wram_simp
    have f₂ : x₆.regs cFrontier = F₅ := by subst hx₆; wram_simp
    have f₃ : x₆.regs cDimv = n' := by subst hx₆; wram_simp
    have g₆ : ∀ q : Fin 300, 264 ≤ q.val → q ≠ qq → q ≠ frontier → q ≠ len → q ≠ t → q ≠ dd →
        x₆.regs q = y₅.regs q := by
      intro q' hq h₁ h₂ h₃ h₄ h₅
      have n₁ : q' ≠ cPa := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q' ≠ cFrontier := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q' ≠ cDimv := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₆; wram_simp
    have hL₆ : ArrAt (arrRep (vecRep n') 2) 1 w (x₆.comap bC).mem
        ((x₆.comap bC).regs ConcatW.pa) (T.Z.map T.getP') F₅ := by
      show ArrAt (arrRep (vecRep n') 2) 1 w x₆.mem (x₆.regs cPa) (T.Z.map T.getP') F₅
      rw [f₁, em₆]
      exact arrAt_pieces_of ((hA₄'.mono_mem fun a ha => by rw [hm₅ a ha, em₅]).mono hlo₅')
    wram_call ((ConcatW.exec hw (x₆.comap bC) 2 (by omega) le_rfl (ls := T.Z.map T.getP')
      (f := F₅) (by exact f₂) hL₆ (hfit.of_le (by omega))).rename (natBank_injective _))
      with y₆ ⟨⟨hC₆, hd₆⟩, hlo₆, hhi₆, hmem₆, -, hout₆⟩
    obtain ⟨F₆, hF₆⟩ : ∃ F, y₆.regs cFrontier = F := ⟨_, rfl⟩
    obtain ⟨Q₆, hQ₆⟩ : ∃ p, y₆.regs cRes = p := ⟨_, rfl⟩
    have hV₆ : VecListAt w y₆.mem Q₆ T.pts'.get F₆ := by
      refine vecListAt_iff.2 ⟨?_, ?_⟩
      · rw [← hpts', ← hQ₆, ← hF₆]; exact hC₆
      · have h₁ : y₆.mem (y₆.regs cRes + 1) = x₆.regs cDimv := hd₆ trivial
        rw [← hQ₆, h₁, f₃]
    have hlo₆' : F₅ ≤ F₆ := by rw [← hF₆]; exact hlo₆
    have hhi₆' : F₆ ≤ F₅ + ConcatW.time (T.Z.map T.getP').length
        (T.Z.map T.getP').flatten.length := by
      rw [← hF₆]; exact hhi₆
    have k₆ : ∀ q : Fin 300, 264 ≤ q.val → y₆.regs q = x₆.regs q :=
      fun q hq => hout₆ q (natBank_ne _ (le_trans (by norm_num) hq))
    have hm₆ : ∀ a < F₅, y₆.mem a = x₆.mem a := hmem₆
    have hmz₆ : ∀ a < F₂, y₆.mem a = y₂.mem a := fun a ha => by
      rw [hm₆ a (by omega), em₆, hmz₅ a ha]
    have r₆ : ∀ q : Fin 300, 264 ≤ q.val → q ≠ qq → q ≠ frontier → q ≠ len → q ≠ t → q ≠ dd →
        y₆.regs q = y₅.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
      rw [k₆ q hq, g₆ q hq h₁ h₂ h₃ h₄ h₅]
    have y₆beta : y₆.regs beta = radix w := by
      rw [r₆ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        y₅beta]
    wram_exec [hQ₆, hF₆, y₆beta]
    refine WP.name fun x₇ hx₇ => ?_
    have em₇ : x₇.mem = y₆.mem := by subst hx₇; rfl
    have i₁ : x₇.regs dPl = Q₆ := by subst hx₇; wram_simp
    have i₂ : x₇.regs dBeta = radix w := by subst hx₇; wram_simp
    have i₃ : x₇.regs dFrontier = F₆ := by subst hx₇; wram_simp
    have g₇ : ∀ q : Fin 300, 264 ≤ q.val → q ≠ qq → q ≠ frontier → x₇.regs q = y₆.regs q := by
      intro q' hq h₁ h₂
      have n₁ : q' ≠ dPl := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q' ≠ dBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q' ≠ dFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₇; wram_simp
    wram_call ((DedupW.exec hw (x₇.comap bD) (L := T.pts') (f := F₆) (by exact i₂)
      (by exact i₃)
      (by show VecListAt w x₇.mem (x₇.regs dPl) T.pts'.get F₆; rw [i₁, em₇]; exact hV₆)
      (hfit.of_le (by omega))).rename (natBank_injective _))
      with y₇ ⟨hD₇, hlo₇, hhi₇, hmem₇, -, hout₇⟩
    obtain ⟨F₇, hF₇⟩ : ∃ F, y₇.regs dFrontier = F := ⟨_, rfl⟩
    obtain ⟨R₇, hR₇⟩ : ∃ p, y₇.regs dRes = p := ⟨_, rfl⟩
    have hD₇' : VecListAt w y₇.mem R₇ T.pts'.dedup.get F₇ := by rw [← hR₇, ← hF₇]; exact hD₇
    have hlo₇' : F₆ ≤ F₇ := by rw [← hF₇]; exact hlo₇
    have hhi₇' : F₇ ≤ F₆ + DedupW.time n' T.pts'.length (listDigits w T.pts') := by
      rw [← hF₇]; exact hhi₇
    have k₇ : ∀ q : Fin 300, 264 ≤ q.val → y₇.regs q = x₇.regs q :=
      fun q hq => hout₇ q (natBank_ne _ (le_trans (by norm_num) hq))
    have hm₇ : ∀ a < F₆, y₇.mem a = x₇.mem a := hmem₇
    have hmz₇ : ∀ a < F₂, y₇.mem a = y₂.mem a := fun a ha => by
      rw [hm₇ a (by omega), em₇, hmz₆ a ha]
    have hmx : ∀ a < f, y₇.mem a = x.mem a := fun a ha => by
      rw [hmz₇ a (by omega), hmx₂ a ha]
    have hcnt₇ : y₇.mem R₇ = T.pts'.dedup.length := hD₇'.2.1
    have r₇ : ∀ q : Fin 300, 264 ≤ q.val → q ≠ qq → q ≠ frontier → q ≠ len → q ≠ t → q ≠ dd →
        y₇.regs q = y₅.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
      rw [k₇ q hq, g₇ q hq h₁ h₂, r₆ q hq h₁ h₂ h₃ h₄ h₅]
    have y₇res : y₇.regs res = R₂ := by
      rw [r₇ res (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₅res]
    have y₇cnt : y₇.regs cnt = T.pts.dedup.length := by
      rw [r₇ cnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₅cnt]
    have y₇beta : y₇.regs beta = radix w := by
      rw [r₇ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        y₅beta]
    have y₇half : y₇.regs half = w / 2 := by
      rw [r₇ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        y₅half]
    wram_exec [hR₇, hcnt₇, hF₇]
    refine ⟨⟨?_, ?_, ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact hmx a ha, fun q hq => ?_⟩
    · wram_simp
      rw [y₇res]
      exact Proj.vecListAt_mono (hV₂.mono_mem hmz₇) (by omega)
    · wram_simp; exact y₇cnt
    · wram_simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · wram_simp; rw [y₇beta, hbeta]
      · wram_simp; rw [y₇half, hhalf]

end PtsW

/-- **The points of a first-order instance on the word RAM** (`AsmCoW.PtsCode`): `PtsW`. -/
def ptsCode : AsmCoW.PtsCode where
  r := 300
  code := PtsW.program
  pt := PtsW.pt
  beta := PtsW.beta
  half := PtsW.half
  frontier := PtsW.frontier
  res := PtsW.res
  cnt := PtsW.cnt
  cnt' := PtsW.cntP
  roles_nodup := by decide
  time := fun w {_} {_} T => PtsW.time w T
  exec := fun {_} x {_} {_} {_} {_} hw hbeta hhalf hf hT hfit =>
    PtsW.exec x hw hbeta hhalf hf hT hfit

/-- The program of `ptsCode`. -/
theorem ptsCode_code : ptsCode.code = PtsW.program :=
  rfl

end AsmPhaseW

end SingleExponentialLIP.WordRAM
