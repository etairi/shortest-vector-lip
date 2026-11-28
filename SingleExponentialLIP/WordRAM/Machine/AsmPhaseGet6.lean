import SingleExponentialLIP.WordRAM.Machine.AsmPhaseGet5

/-!
# Lemma 18 on the word RAM: the target pieces of a first-order instance

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2, on the first-order instances of
`Algorithm/AssemblyTab.lean`); no numbered statement of the paper is proved here.

**`GetPpW`** (`getPpCode n n' dv : ElemCode getPpData (tabDimRep n n' dv) (vecRep n)
(pieceOutRep n' dv) fun T z => some (T.getP' z)`): the target piece
`T.getP' z = T.P'.get (asmKeys T.keysZ z)`: the pending maps of the target labels (`AsmKeysW`), then
for `P' = src t` the lookup in `t` (`PieceGetW`), for `P' = tgt d s r t` the linear map
`(linApplyF s r ·).getD 0` (`LinApplyW`) and the lookup in `t`.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

variable {n n' : ℕ}

namespace GetPpW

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
/-- The target tables. -/
abbrev q : Fin 230 := 202
/-- Their tag. -/
abbrev tg : Fin 230 := 203
/-- Constant zero. -/
abbrev zero : Fin 230 := 204
/-- Constant two. -/
abbrev two : Fin 230 := 205
/-- Constant three. -/
abbrev three : Fin 230 := 206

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
/-- Bank register `LinApplyW.ps`. -/
abbrev lPs : Fin 230 := 142
/-- Bank register `LinApplyW.pr`. -/
abbrev lPr : Fin 230 := 143
/-- Bank register `LinApplyW.pz`. -/
abbrev lPz : Fin 230 := 144
/-- Bank register `LinApplyW.beta`. -/
abbrev lBeta : Fin 230 := 145
/-- Bank register `LinApplyW.half`. -/
abbrev lHalf : Fin 230 := 146
/-- Bank register `LinApplyW.frontier`. -/
abbrev lFrontier : Fin 230 := 147
/-- Bank register `LinApplyW.res`. -/
abbrev lRes : Fin 230 := 148

/-- The bank of `AsmKeysW`. -/
abbrev bK : Fin 190 → Fin 230 := natBank (by norm_num)
/-- The bank of `PieceGetW`. -/
abbrev bG : Fin 110 → Fin 230 := natBank (by norm_num)
/-- The bank of `LinApplyW`. -/
abbrev bL : Fin 160 → Fin 230 := natBank (by norm_num)

/-- **The target piece**: the pending maps of the target labels (`AsmKeysW`), then the lookup in the
target tables, through the linear map for `tgt` (`LinApplyW`, `PieceGetW`). -/
def program : Code .standard 230 := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3; ok ← one; pT ← *pe; t ← pe + one; dv ← *t;
  t ← #9; t ← pT + t; t ← *t;
  kPk ← t; kPz ← pin; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪AsmKeysW.program.rename bK⟫;
  kk ← kRes; frontier ← kFrontier;
  t ← #6; t ← pT + t; q ← *t; tg ← *q;
  if tg = zero then [
    t ← q + one; t ← *t;
    gPt ← t; gPy ← kk; gDimv ← dv; gBeta ← beta; gFrontier ← frontier;
    ⟪PieceGetW.program.rename bG⟫;
    res ← gRes; frontier ← gFrontier ]
  else [
    t ← q + two; t ← *t; lPs ← t; t ← q + three; t ← *t; lPr ← t; lPz ← kk;
    lBeta ← beta; lHalf ← half; lFrontier ← frontier;
    ⟪LinApplyW.program.rename bL⟫;
    kk ← lRes; frontier ← lFrontier;
    t ← #4; t ← q + t; t ← *t;
    gPt ← t; gPy ← kk; gDimv ← dv; gBeta ← beta; gFrontier ← frontier;
    ⟪PieceGetW.program.rename bG⟫;
    res ← gRes; frontier ← gFrontier ] ]

/-- The instruction bound of reading the target tables at a mapped label. -/
def tgtTime (w : ℕ) : AsmTgtTab n n' → Vec n → ℕ
  | .src tb, k => PieceGetW.time w tb k
  | .tgt _ s r tb, k => LinApplyW.time s r k + PieceGetW.time w tb ((linApplyF s r k).getD 0)

/-- **The instruction bound** (also a bound on the cells). -/
def time (w : ℕ) (T : AsmTab n n') (z : Vec n) : ℕ :=
  AsmKeysW.time T.keysZ z + tgtTime w T.P' (asmKeys T.keysZ z) + 60

set_option maxHeartbeats 16000000 in
/-- **The target piece on the word RAM.** For `w ≥ 2`, the environment `[→T, dv]` at `pe` and a
label `z` at `pin` (`VecAt`), below the frontier `f`, with `f + time w T z` fitting a word, the
program sets `ok = 1` and leaves the piece `T.getP' z` at `res` (`pieceOutRep n' dv`), within
`time w T z` instructions; in the shape `CitedRun` (`pe`, `pin`, `beta`, `half` preserved). -/
theorem exec {w : ℕ} (x : Data 230) {T : AsmTab n n'} {z : Vec n} {f d₀ : ℕ} (hw : 2 ≤ w)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (he : (tabDimRep n n' d₀).At w x.mem (x.regs pe) T f)
    (hz : (vecRep n).At w x.mem (x.regs pin) z f) (hfit : Fits w (f + time w T z)) :
    CitedRun w program x frontier [pe, pin, beta, half] f (time w T z) fun u =>
      u.regs ok = (if (some (T.getP' z)).isSome then 1 else 0) ∧
        ∀ b, some (T.getP' z) = some b → (pieceOutRep n' d₀).At w u.mem (u.regs res) b
          (u.regs frontier) := by
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  obtain ⟨PI, hPI⟩ : ∃ p, x.regs pin = p := ⟨_, rfl⟩
  rw [hPE] at he
  rw [hPI] at hz
  obtain ⟨he0, hT, hdv⟩ := he
  obtain ⟨PT, hPT⟩ : ∃ p, x.mem PE = p := ⟨_, rfl⟩
  rw [hPT] at hT
  obtain ⟨hT9, -, -, -, -, -, -, hTP', -, -, hTkZ⟩ := hT
  obtain ⟨PKZ, hPKZ⟩ : ∃ p, x.mem (PT + 9) = p := ⟨_, rfl⟩
  obtain ⟨PQ, hPQ⟩ : ∃ p, x.mem (PT + 6) = p := ⟨_, rfl⟩
  rw [hPKZ] at hTkZ
  rw [hPQ] at hTP'
  have htm : time w T z = AsmKeysW.time T.keysZ z + tgtTime w T.P' (asmKeys T.keysZ z) + 60 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := h1.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have h4 : Fits w 4 := hfit.of_le (by omega)
  have h6 : Fits w 6 := hfit.of_le (by omega)
  have h9 : Fits w 9 := hfit.of_le (by omega)
  have fe1 : Fits w (PE + 1) := hfit.of_le (by omega)
  have fT9 : Fits w (PT + 9) := hfit.of_le (by omega)
  have fT6 : Fits w (PT + 6) := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hPE, hPT, hdv, hPKZ, hPI, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bK AsmKeysW.pk) = PKZ := by subst hx₁; wram_simp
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
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have x₁three : x₁.regs three = 3 := by subst hx₁; wram_simp
  have hkA : Step4CoW.AsmKeysAt w (x₁.comap bK).mem ((x₁.comap bK).regs AsmKeysW.pk) T.keysZ
      f := by
    show Step4CoW.AsmKeysAt w x₁.mem (x₁.regs (bK AsmKeysW.pk)) T.keysZ f
    rw [a₁, em₁]; exact hTkZ
  have hzA : VecAt w (x₁.comap bK).mem ((x₁.comap bK).regs AsmKeysW.pz) z f := by
    show VecAt w x₁.mem (x₁.regs (bK AsmKeysW.pz)) z f
    rw [a₂, em₁]; exact hz
  wram_call ((AsmKeysW.exec hw (x₁.comap bK) (ks := T.keysZ) (z := z) (f := f) a₃ a₄ a₅ hkA hzA
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₁ ⟨hK₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs kFrontier = F := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ p, y₁.regs kRes = p := ⟨_, rfl⟩
  have hK₁' : VecAt w y₁.mem K (asmKeys T.keysZ z) F₁ := by rw [← hK, ← hF₁]; exact hK₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + AsmKeysW.time T.keysZ z := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 230, 190 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁pT : y₁.regs pT = PT := by rw [k₁ pT (by decide), x₁pT]
  have y₁dv : y₁.regs dv = d₀ := by rw [k₁ dv (by decide), x₁dv]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), x₁beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide), x₁half]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  have y₁zero : y₁.regs zero = 0 := by rw [k₁ zero (by decide), x₁zero]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide), x₁two]
  have y₁three : y₁.regs three = 3 := by rw [k₁ three (by decide), x₁three]
  have hyQ : y₁.mem (PT + 6) = PQ := by rw [hm₁ _ (by omega), hPQ]
  rcases hP' : T.P' with tb | ⟨d, sv, rv, tb⟩
  · -- the target pieces keyed by source coordinates
    rw [hP'] at hTP'
    obtain ⟨hq1, hq0, hqt⟩ := hTP'
    have hget : T.getP' z = asmPieceGet tb (asmKeys T.keysZ z) := by
      rw [AsmTab.getP', hP']; rfl
    have htt : tgtTime w T.P' (asmKeys T.keysZ z) = PieceGetW.time w tb (asmKeys T.keysZ z) := by
      rw [hP']; rfl
    obtain ⟨PTB, hPTB⟩ : ∃ p, x.mem (PQ + 1) = p := ⟨_, rfl⟩
    rw [hPTB] at hqt
    have hyq0 : y₁.mem PQ = 0 := by rw [hm₁ _ (by omega), hq0]
    have hyTB : y₁.mem (PQ + 1) = PTB := by rw [hm₁ _ (by omega), hPTB]
    have fq1 : Fits w (PQ + 1) := hfit.of_le (by omega)
    wram_exec [hK, hF₁, y₁pT, hyQ, hyq0, y₁zero, y₁one, hyTB, y₁dv, y₁beta]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have b₁ : x₂.regs (bG PieceGetW.pt) = PTB := by subst hx₂; wram_simp
    have b₂ : x₂.regs (bG PieceGetW.py) = K := by subst hx₂; wram_simp
    have b₃ : x₂.regs (bG PieceGetW.dimv) = d₀ := by subst hx₂; wram_simp
    have b₄ : x₂.regs (bG PieceGetW.beta) = radix w := by subst hx₂; wram_simp
    have b₅ : x₂.regs (bG PieceGetW.frontier) = F₁ := by subst hx₂; wram_simp
    have g₂ : ∀ q : Fin 230, 190 ≤ q.val → q ≠ kk → q ≠ frontier → q ≠ t → q ≠ GetPpW.q →
        q ≠ tg → x₂.regs q = y₁.regs q := by
      intro q' hq h₁ h₂ h₃ h₄ h₅
      have n₁ : q' ≠ gPt := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q' ≠ gPy := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q' ≠ gDimv := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q' ≠ gBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q' ≠ gFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₂; wram_simp
    have hPG : Step4CoW.PieceTabAt w (x₂.comap bG).mem ((x₂.comap bG).regs PieceGetW.pt) tb
        F₁ := by
      show Step4CoW.PieceTabAt w x₂.mem (x₂.regs (bG PieceGetW.pt)) tb F₁
      rw [b₁, em₂]; exact (hqt.mono_mem hm₁).mono hlo₁'
    have hYG : VecAt w (x₂.comap bG).mem ((x₂.comap bG).regs PieceGetW.py) (asmKeys T.keysZ z)
        F₁ := by
      show VecAt w x₂.mem (x₂.regs (bG PieceGetW.py)) _ F₁
      rw [b₂, em₂]; exact hK₁'
    wram_call ((PieceGetW.exec hw (x₂.comap bG) (tb := tb) (y := asmKeys T.keysZ z) (f := F₁)
      b₄ b₅ hPG hYG (hfit.of_le (by omega))).rename (natBank_injective _))
      with y₂ ⟨⟨hA₂, hd₂⟩, hlo₂, hhi₂, hmem₂, -, hout₂⟩
    obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs gFrontier = F := ⟨_, rfl⟩
    obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs gRes = p := ⟨_, rfl⟩
    have hA₂' : ArrAt (vecRep n') 2 w y₂.mem R₂ (T.getP' z) F₂ := by
      rw [hget, ← hR₂, ← hF₂]; exact hA₂
    have hd₂' : d₀ = n' → y₂.mem (R₂ + 1) = n' := by
      intro h
      have h₁ : y₂.mem (y₂.regs gRes + 1) = n' := hd₂ (by
        show x₂.regs (bG PieceGetW.dimv) = _
        rw [b₃, h])
      rw [← hR₂]; exact h₁
    have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
    have hhi₂' : F₂ ≤ F₁ + PieceGetW.time w tb (asmKeys T.keysZ z) := by rw [← hF₂]; exact hhi₂
    have k₂ : ∀ q : Fin 230, 190 ≤ q.val → y₂.regs q = x₂.regs q :=
      fun q hq => hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
    have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
    have hmx : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), hm₁ a ha]
    have kq : ∀ q : Fin 230, 190 ≤ q.val → q ≠ kk → q ≠ frontier → q ≠ t → q ≠ GetPpW.q →
        q ≠ tg → y₂.regs q = x₁.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
      rw [k₂ q hq, g₂ q hq h₁ h₂ h₃ h₄ h₅, k₁ q hq]
    wram_exec [hR₂, hF₂]
    refine ⟨⟨?_, fun b hb => ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact hmx a ha, fun q hq => ?_⟩
    · wram_simp
      rw [kq ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁ok]
      rfl
    · rw [Option.some.injEq] at hb
      subst hb
      wram_simp
      exact ⟨hA₂', hd₂'⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp
        rw [kq pe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁pe,
          hPE]
      · wram_simp
        rw [kq pin (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁pin,
          hPI]
      · wram_simp
        rw [kq beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          x₁beta, hbeta]
      · wram_simp
        rw [kq half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          x₁half, hhalf]
  · -- the target pieces keyed by target coordinates, read through the linear map
    rw [hP'] at hTP'
    obtain ⟨hq4, hq1, hqd, hqs, hqr, hqt⟩ := hTP'
    have hget : T.getP' z = asmPieceGet tb ((linApplyF sv rv (asmKeys T.keysZ z)).getD 0) := by
      rw [AsmTab.getP', hP']; rfl
    have htt : tgtTime w T.P' (asmKeys T.keysZ z) = LinApplyW.time sv rv (asmKeys T.keysZ z) +
        PieceGetW.time w tb ((linApplyF sv rv (asmKeys T.keysZ z)).getD 0) := by
      rw [hP']; rfl
    obtain ⟨PS, hPS⟩ : ∃ p, x.mem (PQ + 2) = p := ⟨_, rfl⟩
    obtain ⟨PR, hPR⟩ : ∃ p, x.mem (PQ + 3) = p := ⟨_, rfl⟩
    obtain ⟨PTB, hPTB⟩ : ∃ p, x.mem (PQ + 4) = p := ⟨_, rfl⟩
    rw [hPS] at hqs
    rw [hPR] at hqr
    rw [hPTB] at hqt
    have hyq1 : y₁.mem PQ = 1 := by rw [hm₁ _ (by omega), hq1]
    have hyS : y₁.mem (PQ + 2) = PS := by rw [hm₁ _ (by omega), hPS]
    have hyR : y₁.mem (PQ + 3) = PR := by rw [hm₁ _ (by omega), hPR]
    have h10 : (1 : ℕ) ≠ 0 := by omega
    have fq2 : Fits w (PQ + 2) := hfit.of_le (by omega)
    have fq3 : Fits w (PQ + 3) := hfit.of_le (by omega)
    have fq4 : Fits w (PQ + 4) := hfit.of_le (by omega)
    wram_exec [hK, hF₁, y₁pT, hyQ, hyq1, y₁zero, y₁two, y₁three, hyS, hyR, y₁beta, y₁half]
    refine WP.name fun x₂ hx₂ => ?_
    have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
    have b₁ : x₂.regs (bL LinApplyW.ps) = PS := by subst hx₂; wram_simp
    have b₂ : x₂.regs (bL LinApplyW.pr) = PR := by subst hx₂; wram_simp
    have b₃ : x₂.regs (bL LinApplyW.pz) = K := by subst hx₂; wram_simp
    have b₄ : x₂.regs (bL LinApplyW.beta) = radix w := by subst hx₂; wram_simp
    have b₅ : x₂.regs (bL LinApplyW.half) = w / 2 := by subst hx₂; wram_simp
    have b₆ : x₂.regs (bL LinApplyW.frontier) = F₁ := by subst hx₂; wram_simp
    have g₂ : ∀ q : Fin 230, 190 ≤ q.val → q ≠ kk → q ≠ frontier → q ≠ t → q ≠ GetPpW.q →
        q ≠ tg → x₂.regs q = y₁.regs q := by
      intro q' hq h₁ h₂ h₃ h₄ h₅
      have n₁ : q' ≠ lPs := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q' ≠ lPr := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q' ≠ lPz := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q' ≠ lBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q' ≠ lHalf := RatVec.fin_ne_of_lt hq (by decide)
      have n₆ : q' ≠ lFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₂; wram_simp
    have x₂q : x₂.regs GetPpW.q = PQ := by subst hx₂; wram_simp
    have hsL : VecListAt w (x₂.comap bL).mem ((x₂.comap bL).regs LinApplyW.ps) sv F₁ := by
      show VecListAt w x₂.mem (x₂.regs (bL LinApplyW.ps)) sv F₁
      rw [b₁, em₂]; exact Proj.vecListAt_mono (hqs.mono_mem hm₁) hlo₁'
    have hrL : VecListAt w (x₂.comap bL).mem ((x₂.comap bL).regs LinApplyW.pr) rv F₁ := by
      show VecListAt w x₂.mem (x₂.regs (bL LinApplyW.pr)) rv F₁
      rw [b₂, em₂]; exact Proj.vecListAt_mono (hqr.mono_mem hm₁) hlo₁'
    have hzL : VecAt w (x₂.comap bL).mem ((x₂.comap bL).regs LinApplyW.pz) (asmKeys T.keysZ z)
        F₁ := by
      show VecAt w x₂.mem (x₂.regs (bL LinApplyW.pz)) _ F₁
      rw [b₃, em₂]; exact hK₁'
    wram_call ((LinApplyW.exec hw (x₂.comap bL) (s := sv) (r := rv) (z := asmKeys T.keysZ z)
      (f := F₁) b₄ b₅ b₆ hsL hrL hzL (hfit.of_le (by omega))).rename (natBank_injective _))
      with y₂ ⟨hV₂, hlo₂, hhi₂, hmem₂, -, hout₂⟩
    obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs lFrontier = F := ⟨_, rfl⟩
    obtain ⟨K₂, hK₂⟩ : ∃ p, y₂.regs lRes = p := ⟨_, rfl⟩
    have hV₂' : VecAt w y₂.mem K₂ ((linApplyF sv rv (asmKeys T.keysZ z)).getD 0) F₂ := by
      rw [← hK₂, ← hF₂]; exact hV₂
    have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
    have hhi₂' : F₂ ≤ F₁ + LinApplyW.time sv rv (asmKeys T.keysZ z) := by
      rw [← hF₂]; exact hhi₂
    have k₂ : ∀ q : Fin 230, 190 ≤ q.val → y₂.regs q = x₂.regs q :=
      fun q hq => hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
    have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
    have y₂q : y₂.regs GetPpW.q = PQ := by rw [k₂ _ (by decide), x₂q]
    have y₂dv : y₂.regs dv = d₀ := by
      rw [k₂ dv (by decide), g₂ dv (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), y₁dv]
    have y₂beta : y₂.regs beta = radix w := by
      rw [k₂ beta (by decide), g₂ beta (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), y₁beta]
    have hyTB : y₂.mem (PQ + 4) = PTB := by rw [hm₂ _ (by omega), hm₁ _ (by omega), hPTB]
    wram_exec [hK₂, hF₂, y₂q, hyTB, y₂dv, y₂beta]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have c₁ : x₃.regs (bG PieceGetW.pt) = PTB := by subst hx₃; wram_simp
    have c₂ : x₃.regs (bG PieceGetW.py) = K₂ := by subst hx₃; wram_simp
    have c₃ : x₃.regs (bG PieceGetW.dimv) = d₀ := by subst hx₃; wram_simp
    have c₄ : x₃.regs (bG PieceGetW.beta) = radix w := by subst hx₃; wram_simp
    have c₅ : x₃.regs (bG PieceGetW.frontier) = F₂ := by subst hx₃; wram_simp
    have g₃ : ∀ q : Fin 230, 190 ≤ q.val → q ≠ kk → q ≠ frontier → q ≠ t →
        x₃.regs q = y₂.regs q := by
      intro q' hq h₁ h₂ h₃
      have n₁ : q' ≠ gPt := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q' ≠ gPy := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q' ≠ gDimv := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q' ≠ gBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q' ≠ gFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₃; wram_simp
    have hPG : Step4CoW.PieceTabAt w (x₃.comap bG).mem ((x₃.comap bG).regs PieceGetW.pt) tb
        F₂ := by
      show Step4CoW.PieceTabAt w x₃.mem (x₃.regs (bG PieceGetW.pt)) tb F₂
      rw [c₁, em₃]
      exact (hqt.mono_mem fun a ha => by rw [hm₂ a (by omega), hm₁ a ha]).mono (by omega)
    have hYG : VecAt w (x₃.comap bG).mem ((x₃.comap bG).regs PieceGetW.py)
        ((linApplyF sv rv (asmKeys T.keysZ z)).getD 0) F₂ := by
      show VecAt w x₃.mem (x₃.regs (bG PieceGetW.py)) _ F₂
      rw [c₂, em₃]; exact hV₂'
    wram_call ((PieceGetW.exec hw (x₃.comap bG) (tb := tb)
      (y := (linApplyF sv rv (asmKeys T.keysZ z)).getD 0) (f := F₂) c₄ c₅ hPG hYG
      (hfit.of_le (by omega))).rename (natBank_injective _))
      with y₃ ⟨⟨hA₃, hd₃⟩, hlo₃, hhi₃, hmem₃, -, hout₃⟩
    obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs gFrontier = F := ⟨_, rfl⟩
    obtain ⟨R₃, hR₃⟩ : ∃ p, y₃.regs gRes = p := ⟨_, rfl⟩
    have hA₃' : ArrAt (vecRep n') 2 w y₃.mem R₃ (T.getP' z) F₃ := by
      rw [hget, ← hR₃, ← hF₃]; exact hA₃
    have hd₃' : d₀ = n' → y₃.mem (R₃ + 1) = n' := by
      intro h
      have h₁ : y₃.mem (y₃.regs gRes + 1) = n' := hd₃ (by
        show x₃.regs (bG PieceGetW.dimv) = _
        rw [c₃, h])
      rw [← hR₃]; exact h₁
    have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
    have hhi₃' : F₃ ≤ F₂ + PieceGetW.time w tb ((linApplyF sv rv (asmKeys T.keysZ z)).getD 0) := by
      rw [← hF₃]; exact hhi₃
    have k₃ : ∀ q : Fin 230, 190 ≤ q.val → y₃.regs q = x₃.regs q :=
      fun q hq => hout₃ q (natBank_ne _ (le_trans (by norm_num) hq))
    have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
    have hmx : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
      rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
    have kq : ∀ q : Fin 230, 190 ≤ q.val → q ≠ kk → q ≠ frontier → q ≠ t → q ≠ GetPpW.q →
        q ≠ tg → y₃.regs q = x₁.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
      rw [k₃ q hq, g₃ q hq h₁ h₂ h₃, k₂ q hq, g₂ q hq h₁ h₂ h₃ h₄ h₅, k₁ q hq]
    wram_exec [hR₃, hF₃]
    refine ⟨⟨?_, fun b hb => ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact hmx a ha, fun q hq => ?_⟩
    · wram_simp
      rw [kq ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁ok]
      rfl
    · rw [Option.some.injEq] at hb
      subst hb
      wram_simp
      exact ⟨hA₃', hd₃'⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp
        rw [kq pe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁pe,
          hPE]
      · wram_simp
        rw [kq pin (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x₁pin,
          hPI]
      · wram_simp
        rw [kq beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          x₁beta, hbeta]
      · wram_simp
        rw [kq half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          x₁half, hhalf]

end GetPpW

/-- The code data of the target pieces. -/
def getPpData : ElemData :=
  ⟨230, GetPpW.program, GetPpW.pe, GetPpW.pin, GetPpW.beta, GetPpW.half, GetPpW.frontier,
    GetPpW.res, GetPpW.ok⟩

/-- **The target pieces as an element routine** of `MapW`: `T.getP' z` in the environment
`[→T, dv]`. -/
def getPpCode (n n' dv : ℕ) :
    ElemCode getPpData (tabDimRep n n' dv) (vecRep n) (pieceOutRep n' dv)
      (fun T z => some (T.getP' z)) where
  roles_nodup := by decide
  time := fun w T z => GetPpW.time w T z
  exec := fun {_} x {_} {_} {_} hw hbeta hhalf hf he ha hfit =>
    GetPpW.exec x hw hbeta hhalf hf he ha hfit

end AsmPhaseW

end SingleExponentialLIP.WordRAM
