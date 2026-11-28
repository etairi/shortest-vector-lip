import SingleExponentialLIP.WordRAM.Machine.AsmPhaseGet4
import SingleExponentialLIP.WordRAM.Machine.AsmPhaseGet5

/-!
# Lemma 18 on the word RAM: the pair cosets of a first-order instance

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2, on the first-order instances of
`Algorithm/AssemblyTab.lean`); no numbered statement of the paper is proved here.

**`GetCW`** (`getCCode n n' dv : ElemCode getCData (tabDimRep n n' dv) (pairRep (vecRep n)
(vecRep n)) (optCosetRep n n') fun T yz => some (T.getC yz.1 yz.2)`): the pair coset
`T.getC y z = T.C.get (asmKeys T.keysY y) (asmKeys T.keysZ z)`: the pending maps of both labels
(`AsmKeysW`), then for `C = src t` the lookup `asmLookup t` (`PairGetW`), for `C = tgt d s r t` the
linear map `(linApplyF s r ·).getD 0` of the second label (`LinApplyW`) and the lookup
`step4LookupF t` (`PairGetW`).
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

variable {n n' : ℕ}

namespace GetCW

/-- Input: the environment `[→T, dv]` (preserved). -/
abbrev pe : Fin 230 := 190
/-- Input: the pair of labels `[→y, →z]` (preserved). -/
abbrev pin : Fin 230 := 191
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 230 := 192
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 230 := 193
/-- The first free address. -/
abbrev frontier : Fin 230 := 194
/-- Output: the optional coset. -/
abbrev res : Fin 230 := 195
/-- Output: always `1`. -/
abbrev ok : Fin 230 := 196
/-- Constant one. -/
abbrev one : Fin 230 := 197
/-- Scratch. -/
abbrev t : Fin 230 := 198
/-- The instance. -/
abbrev pT : Fin 230 := 199
/-- The mapped first label. -/
abbrev ky : Fin 230 := 200
/-- The mapped second label. -/
abbrev kz : Fin 230 := 201
/-- The pair cosets. -/
abbrev pc : Fin 230 := 202
/-- Their tag. -/
abbrev tg : Fin 230 := 203
/-- Constant zero. -/
abbrev zero : Fin 230 := 204
/-- Constant two. -/
abbrev two : Fin 230 := 205
/-- Constant three. -/
abbrev three : Fin 230 := 206
/-- The first label. -/
abbrev py : Fin 230 := 207
/-- The second label. -/
abbrev pz : Fin 230 := 208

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
/-- Bank register `PairGetW.pt`. -/
abbrev gPt : Fin 230 := 87
/-- Bank register `PairGetW.py`. -/
abbrev gPy : Fin 230 := 88
/-- Bank register `PairGetW.pz`. -/
abbrev gPz : Fin 230 := 89
/-- Bank register `PairGetW.beta`. -/
abbrev gBeta : Fin 230 := 90
/-- Bank register `PairGetW.frontier`. -/
abbrev gFrontier : Fin 230 := 91
/-- Bank register `PairGetW.res`. -/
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
/-- The bank of `PairGetW`. -/
abbrev bG : Fin 115 → Fin 230 := natBank (by norm_num)
/-- The bank of `LinApplyW`. -/
abbrev bL : Fin 160 → Fin 230 := natBank (by norm_num)

/-- **The pair coset**: the pending maps of both labels (`AsmKeysW`), then the lookup in the pair
cosets, through the linear map of the second label for `tgt` (`LinApplyW`, `PairGetW`). -/
def program : Code .standard 230 := ram[
  one ← #1; zero ← #0; two ← #2; three ← #3; ok ← one; pT ← *pe;
  py ← *pin; t ← pin + one; pz ← *t;
  t ← #8; t ← pT + t; t ← *t;
  kPk ← t; kPz ← py; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪AsmKeysW.program.rename bK⟫;
  ky ← kRes; frontier ← kFrontier;
  t ← #9; t ← pT + t; t ← *t;
  kPk ← t; kPz ← pz; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪AsmKeysW.program.rename bK⟫;
  kz ← kRes; frontier ← kFrontier;
  t ← #7; t ← pT + t; pc ← *t; tg ← *pc;
  if tg = zero then [
    t ← pc + one; t ← *t;
    gPt ← t; gPy ← ky; gPz ← kz; gBeta ← beta; gFrontier ← frontier;
    ⟪PairGetW.program.rename bG⟫;
    res ← gRes; frontier ← gFrontier ]
  else [
    t ← pc + two; t ← *t; lPs ← t; t ← pc + three; t ← *t; lPr ← t; lPz ← kz;
    lBeta ← beta; lHalf ← half; lFrontier ← frontier;
    ⟪LinApplyW.program.rename bL⟫;
    kz ← lRes; frontier ← lFrontier;
    t ← #4; t ← pc + t; t ← *t;
    gPt ← t; gPy ← ky; gPz ← kz; gBeta ← beta; gFrontier ← frontier;
    ⟪PairGetW.program.rename bG⟫;
    res ← gRes; frontier ← gFrontier ] ]

/-- The instruction bound of reading the pair cosets at mapped labels. -/
def pairTime (w : ℕ) : AsmPairTab n n' → Vec n → Vec n → ℕ
  | .src tb, a, b => PairGetW.time w tb a b
  | .tgt _ s r tb, a, b => LinApplyW.time s r b + PairGetW.time w tb a ((linApplyF s r b).getD 0)

/-- **The instruction bound** (also a bound on the cells). -/
def time (w : ℕ) (T : AsmTab n n') (yz : Vec n × Vec n) : ℕ :=
  AsmKeysW.time T.keysY yz.1 + AsmKeysW.time T.keysZ yz.2 +
    pairTime w T.C (asmKeys T.keysY yz.1) (asmKeys T.keysZ yz.2) + 80

set_option maxHeartbeats 16000000 in
/-- **The pair coset on the word RAM.** For `w ≥ 2`, the environment `[→T, dv]` at `pe` and a pair
of labels `(y, z)` at `pin` (`pairRep`), below the frontier `f`, with `f + time w T (y, z)`
fitting a word, the program sets `ok = 1` and leaves the optional coset `T.getC y z` at `res`
(`OptCosetAt`), within `time w T (y, z)` instructions; in the shape `CitedRun` (`pe`, `pin`,
`beta`, `half` preserved). -/
theorem exec {w : ℕ} (x : Data 230) {T : AsmTab n n'} {yz : Vec n × Vec n} {f d₀ : ℕ}
    (hw : 2 ≤ w) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (he : (tabDimRep n n' d₀).At w x.mem (x.regs pe) T f)
    (hyz : (pairRep (vecRep n) (vecRep n)).At w x.mem (x.regs pin) yz f)
    (hfit : Fits w (f + time w T yz)) :
    CitedRun w program x frontier [pe, pin, beta, half] f (time w T yz) fun u =>
      u.regs ok = (if (some (T.getC yz.1 yz.2)).isSome then 1 else 0) ∧
        ∀ b, some (T.getC yz.1 yz.2) = some b → (optCosetRep n n').At w u.mem (u.regs res) b
          (u.regs frontier) := by
  obtain ⟨y, z⟩ := yz
  obtain ⟨PE, hPE⟩ : ∃ p, x.regs pe = p := ⟨_, rfl⟩
  obtain ⟨PI, hPI⟩ : ∃ p, x.regs pin = p := ⟨_, rfl⟩
  rw [hPE] at he
  rw [hPI] at hyz
  obtain ⟨he0, hT, -⟩ := he
  obtain ⟨hi1, hyv, hzv⟩ := hyz
  obtain ⟨PT, hPT⟩ : ∃ p, x.mem PE = p := ⟨_, rfl⟩
  obtain ⟨PY, hPY⟩ : ∃ p, x.mem PI = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.mem (PI + 1) = p := ⟨_, rfl⟩
  rw [hPT] at hT
  have hy' : VecAt w x.mem PY y f := by rw [← hPY]; exact hyv
  have hz' : VecAt w x.mem PZ z f := by rw [← hPZ]; exact hzv
  obtain ⟨hT9, -, -, -, -, -, -, -, hTC, hTkY, hTkZ⟩ := hT
  obtain ⟨PKY, hPKY⟩ : ∃ p, x.mem (PT + 8) = p := ⟨_, rfl⟩
  obtain ⟨PKZ, hPKZ⟩ : ∃ p, x.mem (PT + 9) = p := ⟨_, rfl⟩
  obtain ⟨PQ, hPQ⟩ : ∃ p, x.mem (PT + 7) = p := ⟨_, rfl⟩
  rw [hPKY] at hTkY
  rw [hPKZ] at hTkZ
  rw [hPQ] at hTC
  have htm : time w T (y, z) = AsmKeysW.time T.keysY y + AsmKeysW.time T.keysZ z +
      pairTime w T.C (asmKeys T.keysY y) (asmKeys T.keysZ z) + 80 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h0 : Fits w 0 := h1.of_le (by omega)
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have h4 : Fits w 4 := hfit.of_le (by omega)
  have h7 : Fits w 7 := hfit.of_le (by omega)
  have h8 : Fits w 8 := hfit.of_le (by omega)
  have h9 : Fits w 9 := hfit.of_le (by omega)
  have fi1 : Fits w (PI + 1) := hfit.of_le (by omega)
  have fT7 : Fits w (PT + 7) := hfit.of_le (by omega)
  have fT8 : Fits w (PT + 8) := hfit.of_le (by omega)
  have fT9 : Fits w (PT + 9) := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hPE, hPT, hPI, hPY, hPZ, hPKY, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bK AsmKeysW.pk) = PKY := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bK AsmKeysW.pz) = PY := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bK AsmKeysW.beta) = radix w := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bK AsmKeysW.half) = w / 2 := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bK AsmKeysW.frontier) = f := by subst hx₁; wram_simp
  have x₁pT : x₁.regs pT = PT := by subst hx₁; wram_simp
  have x₁pz : x₁.regs pz = PZ := by subst hx₁; wram_simp
  have x₁pe : x₁.regs pe = PE := by subst hx₁; wram_simp [hPE]
  have x₁pin : x₁.regs pin = PI := by subst hx₁; wram_simp [hPI]
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have x₁ok : x₁.regs ok = 1 := by subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁zero : x₁.regs zero = 0 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have x₁three : x₁.regs three = 3 := by subst hx₁; wram_simp
  have hkA : Step4CoW.AsmKeysAt w (x₁.comap bK).mem ((x₁.comap bK).regs AsmKeysW.pk) T.keysY
      f := by
    show Step4CoW.AsmKeysAt w x₁.mem (x₁.regs (bK AsmKeysW.pk)) T.keysY f
    rw [a₁, em₁]; exact hTkY
  have hzA : VecAt w (x₁.comap bK).mem ((x₁.comap bK).regs AsmKeysW.pz) y f := by
    show VecAt w x₁.mem (x₁.regs (bK AsmKeysW.pz)) y f
    rw [a₂, em₁]; exact hy'
  wram_call ((AsmKeysW.exec hw (x₁.comap bK) (ks := T.keysY) (z := y) (f := f) a₃ a₄ a₅ hkA hzA
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₁ ⟨hK₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs kFrontier = F := ⟨_, rfl⟩
  obtain ⟨KY, hKY⟩ : ∃ p, y₁.regs kRes = p := ⟨_, rfl⟩
  have hK₁' : VecAt w y₁.mem KY (asmKeys T.keysY y) F₁ := by rw [← hKY, ← hF₁]; exact hK₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + AsmKeysW.time T.keysY y := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 230, 190 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁pT : y₁.regs pT = PT := by rw [k₁ pT (by decide), x₁pT]
  have y₁pz : y₁.regs pz = PZ := by rw [k₁ pz (by decide), x₁pz]
  have y₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide), x₁beta]
  have y₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide), x₁half]
  have hyKZ : y₁.mem (PT + 9) = PKZ := by rw [hm₁ _ (by omega), hPKZ]
  wram_exec [hKY, hF₁, y₁pT, hyKZ, y₁pz, y₁beta, y₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have b₁ : x₂.regs (bK AsmKeysW.pk) = PKZ := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bK AsmKeysW.pz) = PZ := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bK AsmKeysW.beta) = radix w := by subst hx₂; wram_simp
  have b₄ : x₂.regs (bK AsmKeysW.half) = w / 2 := by subst hx₂; wram_simp
  have b₅ : x₂.regs (bK AsmKeysW.frontier) = F₁ := by subst hx₂; wram_simp
  have x₂ky : x₂.regs ky = KY := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 230, 190 ≤ q.val → q ≠ ky → q ≠ frontier → q ≠ t →
      x₂.regs q = y₁.regs q := by
    intro q' hq h₁ h₂ h₃
    have n₁ : q' ≠ kPk := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q' ≠ kPz := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q' ≠ kBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q' ≠ kHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q' ≠ kFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have hkB : Step4CoW.AsmKeysAt w (x₂.comap bK).mem ((x₂.comap bK).regs AsmKeysW.pk) T.keysZ
      F₁ := by
    show Step4CoW.AsmKeysAt w x₂.mem (x₂.regs (bK AsmKeysW.pk)) T.keysZ F₁
    rw [b₁, em₂]; exact (hTkZ.mono_mem hm₁).mono hlo₁'
  have hzB : VecAt w (x₂.comap bK).mem ((x₂.comap bK).regs AsmKeysW.pz) z F₁ := by
    show VecAt w x₂.mem (x₂.regs (bK AsmKeysW.pz)) z F₁
    rw [b₂, em₂]; exact RatVec.vecAt_mono (hz'.mono_mem hm₁) hlo₁'
  wram_call ((AsmKeysW.exec hw (x₂.comap bK) (ks := T.keysZ) (z := z) (f := F₁) b₃ b₄ b₅ hkB hzB
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₂ ⟨hK₂, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs kFrontier = F := ⟨_, rfl⟩
  obtain ⟨KZ, hKZ⟩ : ∃ p, y₂.regs kRes = p := ⟨_, rfl⟩
  have hK₂' : VecAt w y₂.mem KZ (asmKeys T.keysZ z) F₂ := by rw [← hKZ, ← hF₂]; exact hK₂
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + AsmKeysW.time T.keysZ z := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin 230, 190 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ hq)
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have hmx₂ : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), hm₁ a ha]
  have hKY₂ : VecAt w y₂.mem KY (asmKeys T.keysY y) F₂ :=
    RatVec.vecAt_mono (hK₁'.mono_mem hm₂) hlo₂'
  have r₂ : ∀ q : Fin 230, 190 ≤ q.val → q ≠ ky → q ≠ frontier → q ≠ t →
      y₂.regs q = x₁.regs q := fun q hq h₁ h₂ h₃ => by
    rw [k₂ q hq, g₂ q hq h₁ h₂ h₃, k₁ q hq]
  have y₂pT : y₂.regs pT = PT := by
    rw [r₂ pT (by decide) (by decide) (by decide) (by decide), x₁pT]
  have y₂ky : y₂.regs ky = KY := by rw [k₂ ky (by decide), x₂ky]
  have y₂beta : y₂.regs beta = radix w := by
    rw [r₂ beta (by decide) (by decide) (by decide) (by decide), x₁beta]
  have y₂half : y₂.regs half = w / 2 := by
    rw [r₂ half (by decide) (by decide) (by decide) (by decide), x₁half]
  have y₂one : y₂.regs one = 1 := by
    rw [r₂ one (by decide) (by decide) (by decide) (by decide), x₁one]
  have y₂zero : y₂.regs zero = 0 := by
    rw [r₂ zero (by decide) (by decide) (by decide) (by decide), x₁zero]
  have y₂two : y₂.regs two = 2 := by
    rw [r₂ two (by decide) (by decide) (by decide) (by decide), x₁two]
  have y₂three : y₂.regs three = 3 := by
    rw [r₂ three (by decide) (by decide) (by decide) (by decide), x₁three]
  have hyQ : y₂.mem (PT + 7) = PQ := by rw [hmx₂ _ (by omega), hPQ]
  rcases hC : T.C with tb | ⟨d, sv, rv, tb⟩
  · -- the pair cosets keyed by pairs of source-coordinate labels
    rw [hC] at hTC
    obtain ⟨hq1, hq0, hqt⟩ := hTC
    have hget : T.getC y z = asmLookup tb (asmKeys T.keysY y) (asmKeys T.keysZ z) := by
      rw [AsmTab.getC, hC]; rfl
    have htt : pairTime w T.C (asmKeys T.keysY y) (asmKeys T.keysZ z) =
        PairGetW.time w tb (asmKeys T.keysY y) (asmKeys T.keysZ z) := by
      rw [hC]; rfl
    obtain ⟨PTB, hPTB⟩ : ∃ p, x.mem (PQ + 1) = p := ⟨_, rfl⟩
    rw [hPTB] at hqt
    have hyq0 : y₂.mem PQ = 0 := by rw [hmx₂ _ (by omega), hq0]
    have hyTB : y₂.mem (PQ + 1) = PTB := by rw [hmx₂ _ (by omega), hPTB]
    have fq1 : Fits w (PQ + 1) := hfit.of_le (by omega)
    wram_exec [hKZ, hF₂, y₂pT, hyQ, hyq0, y₂zero, y₂one, hyTB, y₂ky, y₂beta]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have c₁ : x₃.regs (bG PairGetW.pt) = PTB := by subst hx₃; wram_simp
    have c₂ : x₃.regs (bG PairGetW.py) = KY := by subst hx₃; wram_simp
    have c₃ : x₃.regs (bG PairGetW.pz) = KZ := by subst hx₃; wram_simp
    have c₄ : x₃.regs (bG PairGetW.beta) = radix w := by subst hx₃; wram_simp
    have c₅ : x₃.regs (bG PairGetW.frontier) = F₂ := by subst hx₃; wram_simp
    have g₃ : ∀ q : Fin 230, 190 ≤ q.val → q ≠ kz → q ≠ frontier → q ≠ t → q ≠ pc →
        q ≠ tg → x₃.regs q = y₂.regs q := by
      intro q' hq h₁ h₂ h₃ h₄ h₅
      have n₁ : q' ≠ gPt := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q' ≠ gPy := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q' ≠ gPz := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q' ≠ gBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q' ≠ gFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₃; wram_simp
    have hPG : Step4CoW.PairTabAt w (x₃.comap bG).mem ((x₃.comap bG).regs PairGetW.pt) tb
        F₂ := by
      show Step4CoW.PairTabAt w x₃.mem (x₃.regs (bG PairGetW.pt)) tb F₂
      rw [c₁, em₃]; exact (hqt.mono_mem hmx₂).mono (by omega)
    have hYG : VecAt w (x₃.comap bG).mem ((x₃.comap bG).regs PairGetW.py) (asmKeys T.keysY y)
        F₂ := by
      show VecAt w x₃.mem (x₃.regs (bG PairGetW.py)) _ F₂
      rw [c₂, em₃]; exact hKY₂
    have hZG : VecAt w (x₃.comap bG).mem ((x₃.comap bG).regs PairGetW.pz) (asmKeys T.keysZ z)
        F₂ := by
      show VecAt w x₃.mem (x₃.regs (bG PairGetW.pz)) _ F₂
      rw [c₃, em₃]; exact hK₂'
    wram_call ((PairGetW.exec hw (x₃.comap bG) (tb := tb) (y := asmKeys T.keysY y)
      (z := asmKeys T.keysZ z) (f := F₂) c₄ c₅ hPG hYG hZG
      (hfit.of_le (by omega))).rename (natBank_injective _))
      with y₃ ⟨hO₃, hlo₃, hhi₃, hmem₃, -, hout₃⟩
    obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs gFrontier = F := ⟨_, rfl⟩
    obtain ⟨R₃, hR₃⟩ : ∃ p, y₃.regs gRes = p := ⟨_, rfl⟩
    have hO₃' : OptCosetAt w y₃.mem R₃ (T.getC y z) F₃ := by
      rw [hget, asmLookup_eq_pairFirst, ← hR₃, ← hF₃]; exact hO₃
    have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
    have hhi₃' : F₃ ≤ F₂ + PairGetW.time w tb (asmKeys T.keysY y) (asmKeys T.keysZ z) := by
      rw [← hF₃]; exact hhi₃
    have k₃ : ∀ q : Fin 230, 190 ≤ q.val → y₃.regs q = x₃.regs q :=
      fun q hq => hout₃ q (natBank_ne _ (le_trans (by norm_num) hq))
    have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
    have hmx : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
      rw [hm₃ a (by omega), hmx₂ a ha]
    have kq : ∀ q : Fin 230, 190 ≤ q.val → q ≠ ky → q ≠ kz → q ≠ frontier → q ≠ t → q ≠ pc →
        q ≠ tg → y₃.regs q = x₁.regs q := fun q hq h₀ h₁ h₂ h₃ h₄ h₅ => by
      rw [k₃ q hq, g₃ q hq h₁ h₂ h₃ h₄ h₅, r₂ q hq h₀ h₂ h₃]
    wram_exec [hR₃, hF₃]
    refine ⟨⟨?_, fun b hb => ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact hmx a ha, fun q hq => ?_⟩
    · wram_simp
      rw [kq ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), x₁ok]
      rfl
    · rw [Option.some.injEq] at hb
      subst hb
      wram_simp
      exact hO₃'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp
        rw [kq pe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), x₁pe, hPE]
      · wram_simp
        rw [kq pin (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), x₁pin, hPI]
      · wram_simp
        rw [kq beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), x₁beta, hbeta]
      · wram_simp
        rw [kq half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), x₁half, hhalf]
  · -- the pair cosets keyed by a source and a target label, read through the linear map
    rw [hC] at hTC
    obtain ⟨hq4, hq1, hqd, hqs, hqr, hqt⟩ := hTC
    have hget : T.getC y z =
        step4LookupF tb (asmKeys T.keysY y) ((linApplyF sv rv (asmKeys T.keysZ z)).getD 0) := by
      rw [AsmTab.getC, hC]; rfl
    have htt : pairTime w T.C (asmKeys T.keysY y) (asmKeys T.keysZ z) =
        LinApplyW.time sv rv (asmKeys T.keysZ z) + PairGetW.time w tb (asmKeys T.keysY y)
          ((linApplyF sv rv (asmKeys T.keysZ z)).getD 0) := by
      rw [hC]; rfl
    obtain ⟨PS, hPS⟩ : ∃ p, x.mem (PQ + 2) = p := ⟨_, rfl⟩
    obtain ⟨PR, hPR⟩ : ∃ p, x.mem (PQ + 3) = p := ⟨_, rfl⟩
    obtain ⟨PTB, hPTB⟩ : ∃ p, x.mem (PQ + 4) = p := ⟨_, rfl⟩
    rw [hPS] at hqs
    rw [hPR] at hqr
    rw [hPTB] at hqt
    have hyq1 : y₂.mem PQ = 1 := by rw [hmx₂ _ (by omega), hq1]
    have hyS : y₂.mem (PQ + 2) = PS := by rw [hmx₂ _ (by omega), hPS]
    have hyR : y₂.mem (PQ + 3) = PR := by rw [hmx₂ _ (by omega), hPR]
    have h10 : (1 : ℕ) ≠ 0 := by omega
    have fq2 : Fits w (PQ + 2) := hfit.of_le (by omega)
    have fq3 : Fits w (PQ + 3) := hfit.of_le (by omega)
    have fq4 : Fits w (PQ + 4) := hfit.of_le (by omega)
    wram_exec [hKZ, hF₂, y₂pT, hyQ, hyq1, y₂zero, y₂two, y₂three, hyS, hyR, y₂beta, y₂half]
    refine WP.name fun x₃ hx₃ => ?_
    have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
    have c₁ : x₃.regs (bL LinApplyW.ps) = PS := by subst hx₃; wram_simp
    have c₂ : x₃.regs (bL LinApplyW.pr) = PR := by subst hx₃; wram_simp
    have c₃ : x₃.regs (bL LinApplyW.pz) = KZ := by subst hx₃; wram_simp
    have c₄ : x₃.regs (bL LinApplyW.beta) = radix w := by subst hx₃; wram_simp
    have c₅ : x₃.regs (bL LinApplyW.half) = w / 2 := by subst hx₃; wram_simp
    have c₆ : x₃.regs (bL LinApplyW.frontier) = F₂ := by subst hx₃; wram_simp
    have g₃ : ∀ q : Fin 230, 190 ≤ q.val → q ≠ kz → q ≠ frontier → q ≠ t → q ≠ pc →
        q ≠ tg → x₃.regs q = y₂.regs q := by
      intro q' hq h₁ h₂ h₃ h₄ h₅
      have n₁ : q' ≠ lPs := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q' ≠ lPr := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q' ≠ lPz := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q' ≠ lBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q' ≠ lHalf := RatVec.fin_ne_of_lt hq (by decide)
      have n₆ : q' ≠ lFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₃; wram_simp
    have x₃pc : x₃.regs pc = PQ := by subst hx₃; wram_simp
    have hsL : VecListAt w (x₃.comap bL).mem ((x₃.comap bL).regs LinApplyW.ps) sv F₂ := by
      show VecListAt w x₃.mem (x₃.regs (bL LinApplyW.ps)) sv F₂
      rw [c₁, em₃]; exact Proj.vecListAt_mono (hqs.mono_mem hmx₂) (by omega)
    have hrL : VecListAt w (x₃.comap bL).mem ((x₃.comap bL).regs LinApplyW.pr) rv F₂ := by
      show VecListAt w x₃.mem (x₃.regs (bL LinApplyW.pr)) rv F₂
      rw [c₂, em₃]; exact Proj.vecListAt_mono (hqr.mono_mem hmx₂) (by omega)
    have hzL : VecAt w (x₃.comap bL).mem ((x₃.comap bL).regs LinApplyW.pz) (asmKeys T.keysZ z)
        F₂ := by
      show VecAt w x₃.mem (x₃.regs (bL LinApplyW.pz)) _ F₂
      rw [c₃, em₃]; exact hK₂'
    wram_call ((LinApplyW.exec hw (x₃.comap bL) (s := sv) (r := rv) (z := asmKeys T.keysZ z)
      (f := F₂) c₄ c₅ c₆ hsL hrL hzL (hfit.of_le (by omega))).rename (natBank_injective _))
      with y₃ ⟨hV₃, hlo₃, hhi₃, hmem₃, -, hout₃⟩
    obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs lFrontier = F := ⟨_, rfl⟩
    obtain ⟨K₃, hK₃⟩ : ∃ p, y₃.regs lRes = p := ⟨_, rfl⟩
    have hV₃' : VecAt w y₃.mem K₃ ((linApplyF sv rv (asmKeys T.keysZ z)).getD 0) F₃ := by
      rw [← hK₃, ← hF₃]; exact hV₃
    have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
    have hhi₃' : F₃ ≤ F₂ + LinApplyW.time sv rv (asmKeys T.keysZ z) := by
      rw [← hF₃]; exact hhi₃
    have k₃ : ∀ q : Fin 230, 190 ≤ q.val → y₃.regs q = x₃.regs q :=
      fun q hq => hout₃ q (natBank_ne _ (le_trans (by norm_num) hq))
    have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
    have hmx₃ : ∀ a < f, y₃.mem a = x.mem a := fun a ha => by
      rw [hm₃ a (by omega), hmx₂ a ha]
    have hKY₃ : VecAt w y₃.mem KY (asmKeys T.keysY y) F₃ :=
      RatVec.vecAt_mono (hKY₂.mono_mem hm₃) hlo₃'
    have y₃pc : y₃.regs pc = PQ := by rw [k₃ _ (by decide), x₃pc]
    have y₃ky : y₃.regs ky = KY := by
      rw [k₃ ky (by decide), g₃ ky (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), y₂ky]
    have y₃beta : y₃.regs beta = radix w := by
      rw [k₃ beta (by decide), g₃ beta (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), y₂beta]
    have hyTB : y₃.mem (PQ + 4) = PTB := by rw [hmx₃ _ (by omega), hPTB]
    wram_exec [hK₃, hF₃, y₃pc, hyTB, y₃ky, y₃beta]
    refine WP.name fun x₄ hx₄ => ?_
    have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
    have d₁ : x₄.regs (bG PairGetW.pt) = PTB := by subst hx₄; wram_simp
    have d₂ : x₄.regs (bG PairGetW.py) = KY := by subst hx₄; wram_simp
    have d₃ : x₄.regs (bG PairGetW.pz) = K₃ := by subst hx₄; wram_simp
    have d₄ : x₄.regs (bG PairGetW.beta) = radix w := by subst hx₄; wram_simp
    have d₅ : x₄.regs (bG PairGetW.frontier) = F₃ := by subst hx₄; wram_simp
    have g₄ : ∀ q : Fin 230, 190 ≤ q.val → q ≠ kz → q ≠ frontier → q ≠ t →
        x₄.regs q = y₃.regs q := by
      intro q' hq h₁ h₂ h₃
      have n₁ : q' ≠ gPt := RatVec.fin_ne_of_lt hq (by decide)
      have n₂ : q' ≠ gPy := RatVec.fin_ne_of_lt hq (by decide)
      have n₃ : q' ≠ gPz := RatVec.fin_ne_of_lt hq (by decide)
      have n₄ : q' ≠ gBeta := RatVec.fin_ne_of_lt hq (by decide)
      have n₅ : q' ≠ gFrontier := RatVec.fin_ne_of_lt hq (by decide)
      subst hx₄; wram_simp
    have hPG : Step4CoW.PairTabAt w (x₄.comap bG).mem ((x₄.comap bG).regs PairGetW.pt) tb
        F₃ := by
      show Step4CoW.PairTabAt w x₄.mem (x₄.regs (bG PairGetW.pt)) tb F₃
      rw [d₁, em₄]; exact (hqt.mono_mem hmx₃).mono (by omega)
    have hYG : VecAt w (x₄.comap bG).mem ((x₄.comap bG).regs PairGetW.py) (asmKeys T.keysY y)
        F₃ := by
      show VecAt w x₄.mem (x₄.regs (bG PairGetW.py)) _ F₃
      rw [d₂, em₄]; exact hKY₃
    have hZG : VecAt w (x₄.comap bG).mem ((x₄.comap bG).regs PairGetW.pz)
        ((linApplyF sv rv (asmKeys T.keysZ z)).getD 0) F₃ := by
      show VecAt w x₄.mem (x₄.regs (bG PairGetW.pz)) _ F₃
      rw [d₃, em₄]; exact hV₃'
    wram_call ((PairGetW.exec hw (x₄.comap bG) (tb := tb) (y := asmKeys T.keysY y)
      (z := (linApplyF sv rv (asmKeys T.keysZ z)).getD 0) (f := F₃) d₄ d₅ hPG hYG hZG
      (hfit.of_le (by omega))).rename (natBank_injective _))
      with y₄ ⟨hO₄, hlo₄, hhi₄, hmem₄, -, hout₄⟩
    obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs gFrontier = F := ⟨_, rfl⟩
    obtain ⟨R₄, hR₄⟩ : ∃ p, y₄.regs gRes = p := ⟨_, rfl⟩
    have hO₄' : OptCosetAt w y₄.mem R₄ (T.getC y z) F₄ := by
      rw [hget, step4LookupF_eq_pairFirst, ← hR₄, ← hF₄]; exact hO₄
    have hlo₄' : F₃ ≤ F₄ := by rw [← hF₄]; exact hlo₄
    have hhi₄' : F₄ ≤ F₃ + PairGetW.time w tb (asmKeys T.keysY y)
        ((linApplyF sv rv (asmKeys T.keysZ z)).getD 0) := by
      rw [← hF₄]; exact hhi₄
    have k₄ : ∀ q : Fin 230, 190 ≤ q.val → y₄.regs q = x₄.regs q :=
      fun q hq => hout₄ q (natBank_ne _ (le_trans (by norm_num) hq))
    have hm₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
    have hmx : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by
      rw [hm₄ a (by omega), hmx₃ a ha]
    have kq : ∀ q : Fin 230, 190 ≤ q.val → q ≠ ky → q ≠ kz → q ≠ frontier → q ≠ t → q ≠ pc →
        q ≠ tg → y₄.regs q = x₁.regs q := fun q hq h₀ h₁ h₂ h₃ h₄ h₅ => by
      rw [k₄ q hq, g₄ q hq h₁ h₂ h₃, k₃ q hq, g₃ q hq h₁ h₂ h₃ h₄ h₅, r₂ q hq h₀ h₂ h₃]
    wram_exec [hR₄, hF₄]
    refine ⟨⟨?_, fun b hb => ?_⟩, by wram_simp; omega, by wram_simp; omega,
      fun a ha => by wram_simp; exact hmx a ha, fun q hq => ?_⟩
    · wram_simp
      rw [kq ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), x₁ok]
      rfl
    · rw [Option.some.injEq] at hb
      subst hb
      wram_simp
      exact hO₄'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · wram_simp
        rw [kq pe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), x₁pe, hPE]
      · wram_simp
        rw [kq pin (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), x₁pin, hPI]
      · wram_simp
        rw [kq beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), x₁beta, hbeta]
      · wram_simp
        rw [kq half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), x₁half, hhalf]

end GetCW

/-- The code data of the pair cosets. -/
def getCData : ElemData :=
  ⟨230, GetCW.program, GetCW.pe, GetCW.pin, GetCW.beta, GetCW.half, GetCW.frontier, GetCW.res,
    GetCW.ok⟩

/-- **The pair cosets as an element routine** of `MapW`: `T.getC y z` in the environment
`[→T, dv]`, for an element `(y, z)` given as the record `[→y, →z]` (`pairRep`). -/
def getCCode (n n' dv : ℕ) :
    ElemCode getCData (tabDimRep n n' dv) (pairRep (vecRep n) (vecRep n)) (optCosetRep n n')
      (fun T yz => some (T.getC yz.1 yz.2)) where
  roles_nodup := by decide
  time := fun w T yz => GetCW.time w T yz
  exec := fun {_} x {_} {_} {_} hw hbeta hhalf hf he ha hfit =>
    GetCW.exec x hw hbeta hhalf hf he ha hfit

end AsmPhaseW

end SingleExponentialLIP.WordRAM
