import ShortestVectorLIP.WordRAM.IQS.RegularizeW3

/-!
# [IQS18] on the word RAM, VIII (continued): the blocks of a minor

The case of a minor `(I, J)` in a round of the window loop: `RegularizeW.blocksPart_exec` computes the blocks of `J`
and of `I` (`BlocksW` twice); `RegularizeW.some_exec` then deletes the first partial block column, or else the first
partial block row, or writes the window `iqsWindowOf I J`, the three cases of `iqsWindowRound` after a minor. It proves
no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace RegularizeW

/-- The registers `≥ 384` written by `blocksPart`. -/
def blocksRegs : List (Fin 448) := [t, pI, pJ, fJ, bJ, lJ, nJ, fI, aI, lI, nI, rgFrontier]

set_option maxHeartbeats 16000000 in
/-- **The blocks of a minor.** For the minor `(I, J)` at `pSm` (`OptIdxPairAt`) below the frontier `F`, `blocksPart`
computes, for `J` (blocks of `n`) and for `I` (blocks of `m`), the flag of a partial block and the first one (`fJ`,
`bJ`; `fI`, `aI`), the list of the blocks met (`lJ`, `lI`) and its length (`nJ`, `nI`). -/
theorem blocksPart_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 448) {m n d r F PS : ℕ}
    {I : Fin (r * d) → Fin m × Fin d} {J : Fin (r * d) → Fin n × Fin d}
    (hf : y.regs rgFrontier = F) (hps : y.regs pSm = PS) (hS : OptIdxPairAt y.mem PS (some (I, J)) F)
    (hmm : y.regs mm = m) (hnn : y.regs nn = n) (hd : y.regs rgD = d) (hrd : y.regs rd = r * d)
    (hone : y.regs one = 1) (hfit : Fits w (F + BlocksW.alloc n d + BlocksW.alloc m d)) :
    ∃ z, ExecWithin w blocksPart y z (BlocksW.time (r * d) n d + BlocksW.time (r * d) m d + 24) ∧
      ((∃ b, (List.finRange n).find? (iqsPartial J) = some b ∧ z.regs fJ = 1 ∧ z.regs bJ = b) ∨
        ((List.finRange n).find? (iqsPartial J) = none ∧ z.regs fJ = 0)) ∧
      ((∃ a, (List.finRange m).find? (iqsPartial I) = some a ∧ z.regs fI = 1 ∧ z.regs aI = a) ∨
        ((List.finRange m).find? (iqsPartial I) = none ∧ z.regs fI = 0)) ∧
      WordsAt z.mem (z.regs lJ) ((iqsBlocks J).map Fin.val) (z.regs rgFrontier) ∧
      WordsAt z.mem (z.regs lI) ((iqsBlocks I).map Fin.val) (z.regs rgFrontier) ∧
      z.regs nJ = (iqsBlocks J).length ∧ z.regs nI = (iqsBlocks I).length ∧
      z.regs rgFrontier = F + BlocksW.alloc n d + BlocksW.alloc m d ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 448, 384 ≤ q.val → q ∉ blocksRegs → z.regs q = y.regs q := by
  obtain ⟨hS₀, -, hSI, hSJ⟩ : PS + 2 < F ∧ y.mem PS = 1 ∧ FIdxAt y.mem (y.mem (PS + 1)) I F ∧
      FIdxAt y.mem (y.mem (PS + 2)) J F := hS
  obtain ⟨PI, hPI⟩ : ∃ v, y.mem (PS + 1) = v := ⟨_, rfl⟩
  obtain ⟨PJ, hPJ⟩ : ∃ v, y.mem (PS + 1 + 1) = v := ⟨_, rfl⟩
  rw [hPI] at hSI
  rw [show PS + 2 = PS + 1 + 1 by omega, hPJ] at hSJ
  have hfS₁ : Fits w (PS + 1) := hfit.of_le (by omega)
  have hfS₂ : Fits w (PS + 1 + 1) := hfit.of_le (by omega)
  unfold blocksPart
  wram_exec [hps, hone, hPI, hPJ, hf, hrd, hnn, hd]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have k₁ : ∀ q : Fin 448, 384 ≤ q.val → q ≠ t → q ≠ pI → q ≠ pJ → y₁.regs q = y.regs q := by
    intro q hq h₁ h₂ h₃
    have n₁ := ne_bank (c := kFr) hq (by decide)
    have n₂ := ne_bank (c := kPa) hq (by decide)
    have n₃ := ne_bank (c := kNs) hq (by decide)
    have n₄ := ne_bank (c := kNk) hq (by decide)
    have n₅ := ne_bank (c := kNd) hq (by decide)
    subst hy₁; wram_simp
  have y₁I : y₁.regs pI = PI := by subst hy₁; wram_simp [hPI]
  wram_call (BlocksW.exec_rename (natBank (k := 20) (n := 448) (by norm_num)) (natBank_injective _) hw y₁
    (s := r * d) (k := n) (d := d) (f := F) (PA := PJ) (I := J)
    (by subst hy₁; wram_simp [hf]) (by subst hy₁; wram_simp [hPJ]) (by subst hy₁; wram_simp [hrd])
    (by subst hy₁; wram_simp [hnn]) (by subst hy₁; wram_simp [hd]) (by rw [em₁]; exact hSJ)
    (hfit.of_le (by omega)))
    with y₂ ⟨hJc₂, hW₂, hlen₂, -, hF₂, hm₂, -, -, -, -, hout₂⟩
  have k₂ : ∀ q : Fin 448, 20 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  obtain ⟨LJ, hLJ⟩ : ∃ v, y₂.regs (natBank (k := 20) (n := 448) (by norm_num) BlocksW.list) = v := ⟨_, rfl⟩
  obtain ⟨FJ, hFJ⟩ : ∃ v, y₂.regs (natBank (k := 20) (n := 448) (by norm_num) BlocksW.found) = v := ⟨_, rfl⟩
  obtain ⟨BJ, hBJ⟩ : ∃ v, y₂.regs (natBank (k := 20) (n := 448) (by norm_num) BlocksW.idx) = v := ⟨_, rfl⟩
  rw [hLJ, hF₂] at hW₂
  rw [hFJ, hBJ] at hJc₂
  have r₂F : y₂.regs kFr = F + BlocksW.alloc n d := hF₂
  have r₂L : y₂.regs kList = LJ := hLJ
  have r₂f : y₂.regs kFound = FJ := hFJ
  have r₂i : y₂.regs kIdx = BJ := hBJ
  have r₂n : y₂.regs kLen = (iqsBlocks J).length := hlen₂
  have y₂I : y₂.regs pI = PI := by rw [k₂ pI (by decide), y₁I]
  have y₂rd : y₂.regs rd = r * d := by
    rw [k₂ rd (by decide), k₁ rd (by decide) (by decide) (by decide) (by decide), hrd]
  have y₂m : y₂.regs mm = m := by
    rw [k₂ mm (by decide), k₁ mm (by decide) (by decide) (by decide) (by decide), hmm]
  have y₂d : y₂.regs rgD = d := by
    rw [k₂ rgD (by decide), k₁ rgD (by decide) (by decide) (by decide) (by decide), hd]
  wram_exec [r₂F, r₂L, r₂f, r₂i, r₂n, y₂I, y₂rd, y₂m, y₂d]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have k₃ : ∀ q : Fin 448, 384 ≤ q.val → q ≠ fJ → q ≠ bJ → q ≠ lJ → q ≠ nJ → q ≠ rgFrontier →
      y₃.regs q = y₂.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅
    have n₁ := ne_bank (c := kFr) hq (by decide)
    have n₂ := ne_bank (c := kPa) hq (by decide)
    have n₃ := ne_bank (c := kNs) hq (by decide)
    have n₄ := ne_bank (c := kNk) hq (by decide)
    have n₅ := ne_bank (c := kNd) hq (by decide)
    subst hy₃; wram_simp
  have y₃fJ : y₃.regs fJ = FJ := by subst hy₃; wram_simp [r₂f]
  have y₃bJ : y₃.regs bJ = BJ := by subst hy₃; wram_simp [r₂i]
  have y₃lJ : y₃.regs lJ = LJ := by subst hy₃; wram_simp [r₂L]
  have y₃nJ : y₃.regs nJ = (iqsBlocks J).length := by subst hy₃; wram_simp [r₂n]
  have hSI₃ : FIdxAt y₃.mem PI I (F + BlocksW.alloc n d) := by
    rw [em₃]
    exact (hSI.mono_mem fun c hc => by rw [hm₂ c hc, em₁]).mono (by omega)
  wram_call (BlocksW.exec_rename (natBank (k := 20) (n := 448) (by norm_num)) (natBank_injective _) hw y₃
    (s := r * d) (k := m) (d := d) (f := F + BlocksW.alloc n d) (PA := PI) (I := I)
    (by subst hy₃; wram_simp [r₂F]) (by subst hy₃; wram_simp [y₂I]) (by subst hy₃; wram_simp [y₂rd])
    (by subst hy₃; wram_simp [y₂m]) (by subst hy₃; wram_simp [y₂d]) hSI₃ (hfit.of_le (by omega)))
    with y₄ ⟨hIc₄, hW₄, hlen₄, -, hF₄, hm₄, -, -, -, -, hout₄⟩
  have k₄ : ∀ q : Fin 448, 20 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq => hout₄ q (natBank_ne _ hq)
  obtain ⟨LI, hLI⟩ : ∃ v, y₄.regs (natBank (k := 20) (n := 448) (by norm_num) BlocksW.list) = v := ⟨_, rfl⟩
  obtain ⟨FI, hFI⟩ : ∃ v, y₄.regs (natBank (k := 20) (n := 448) (by norm_num) BlocksW.found) = v := ⟨_, rfl⟩
  obtain ⟨AI, hAI⟩ : ∃ v, y₄.regs (natBank (k := 20) (n := 448) (by norm_num) BlocksW.idx) = v := ⟨_, rfl⟩
  rw [hLI, hF₄] at hW₄
  rw [hFI, hAI] at hIc₄
  have r₄F : y₄.regs kFr = F + BlocksW.alloc n d + BlocksW.alloc m d := hF₄
  have r₄L : y₄.regs kList = LI := hLI
  have r₄f : y₄.regs kFound = FI := hFI
  have r₄i : y₄.regs kIdx = AI := hAI
  have r₄n : y₄.regs kLen = (iqsBlocks I).length := hlen₄
  have y₄fJ : y₄.regs fJ = FJ := by rw [k₄ fJ (by decide), y₃fJ]
  have y₄bJ : y₄.regs bJ = BJ := by rw [k₄ bJ (by decide), y₃bJ]
  have y₄lJ : y₄.regs lJ = LJ := by rw [k₄ lJ (by decide), y₃lJ]
  have y₄nJ : y₄.regs nJ = (iqsBlocks J).length := by rw [k₄ nJ (by decide), y₃nJ]
  have hWJ₄ : WordsAt y₄.mem LJ ((iqsBlocks J).map Fin.val) (F + BlocksW.alloc n d + BlocksW.alloc m d) :=
    (hW₂.mono_mem fun c hc => by rw [hm₄ c hc, em₃]).mono (by omega)
  wram_exec [r₄F, r₄L, r₄f, r₄i, r₄n]
  have kz : ∀ q : Fin 448, 384 ≤ q.val → q ∉ blocksRegs → y₄.regs q = y.regs q := by
    intro q hq hn
    simp only [blocksRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂⟩ := hn
    rw [k₄ q (by omega), k₃ q hq n₄ n₅ n₆ n₇ n₁₂, k₂ q (by omega), k₁ q hq n₁ n₂ n₃]
  refine ⟨?_, ?_, by wram_simp [y₄lJ]; exact hWJ₄, by wram_simp; exact hW₄, by wram_simp [y₄nJ], by wram_simp, by wram_simp,
    fun a ha => ?_, fun q hq hn => ?_⟩
  · rcases hJc₂ with ⟨b, hb, h₁, h₂⟩ | ⟨hb, h₀⟩
    · exact Or.inl ⟨b, hb, by wram_simp [y₄fJ, h₁], by wram_simp [y₄bJ, h₂]⟩
    · exact Or.inr ⟨hb, by wram_simp [y₄fJ, h₀]⟩
  · rcases hIc₄ with ⟨a, ha, h₁, h₂⟩ | ⟨ha, h₀⟩
    · exact Or.inl ⟨a, ha, by wram_simp [h₁], by wram_simp [h₂]⟩
    · exact Or.inr ⟨ha, by wram_simp [h₀]⟩
  · wram_simp
    rw [hm₄ a (by omega), em₃, hm₂ a ha, em₁]
  · have hn' := hn
    simp only [blocksRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂⟩ := hn'
    wram_simp
    exact kz q hq hn

/-! ### The three cases after a minor -/

/-- The cost (instructions) of `someCode`. -/
def someTime (m n d r : ℕ) : ℕ := 2 * BlocksW.time (r * d) (m + n) d + MaskUpdW.time (m + n) + 50

/-- The cells allocated by `someCode`. -/
def someAlloc (m n d : ℕ) : ℕ := 2 * BlocksW.alloc (m + n) d + (m + n) + 3

/-- The registers `≥ 384` written by `someCode`. -/
def someRegs : List (Fin 448) :=
  [t, pI, pJ, fJ, bJ, lJ, nJ, fI, aI, lI, nI, rgFrontier, qw, pC, pR, pXc, cnt, rgRes, rgWin, done]

set_option maxHeartbeats 16000000 in
/-- **A minor `(I, J)`.** With the masks `aR`, `aC` at `pR`, `pC`, `someCode` either deletes the first partial block
column `b` of `J` (the mask `Function.update aC b false`), or else the first partial block row `a` of `I`, with the
coefficients of the next round at `pXc` and one more round; or else, with no partial block, it stops with the
coefficients at `pXn` and the window `iqsWindowOf I J`. -/
theorem some_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 448) {m n d r F j L PS AR AC : ℕ}
    {I : Fin (r * d) → Fin m × Fin d} {J : Fin (r * d) → Fin n × Fin d} {aR : Fin m → Bool} {aC : Fin n → Bool}
    (hf : y.regs rgFrontier = F) (hps : y.regs pSm = PS) (hS : OptIdxPairAt y.mem PS (some (I, J)) F)
    (hpr : y.regs pR = AR) (hpc : y.regs pC = AC) (hR : MaskAt y.mem AR aR F) (hC : MaskAt y.mem AC aC F)
    (hmm : y.regs mm = m) (hnn : y.regs nn = n) (hd : y.regs rgD = d) (hr : y.regs rgR = r)
    (hrd : y.regs rd = r * d) (hone : y.regs one = 1) (hthree : y.regs three = 3) (hlim : y.regs lim = L)
    (hcnt : y.regs cnt = j) (hfit : Fits w (F + someAlloc m n d)) (hfj : Fits w (j + 1)) :
    ∃ z, ExecWithin w someCode y z (someTime m n d r) ∧
      ((∃ b, (List.finRange n).find? (iqsPartial J) = some b ∧
          MaskAt z.mem (z.regs pC) (Function.update aC b false) (z.regs rgFrontier) ∧ z.regs pR = AR ∧
          z.regs pXc = y.regs pXn ∧ z.regs cnt = j + 1 ∧ z.regs done = y.regs done) ∨
        ((List.finRange n).find? (iqsPartial J) = none ∧ ∃ a, (List.finRange m).find? (iqsPartial I) = some a ∧
          MaskAt z.mem (z.regs pR) (Function.update aR a false) (z.regs rgFrontier) ∧ z.regs pC = AC ∧
          z.regs pXc = y.regs pXn ∧ z.regs cnt = j + 1 ∧ z.regs done = y.regs done) ∨
        ((List.finRange n).find? (iqsPartial J) = none ∧ (List.finRange m).find? (iqsPartial I) = none ∧
          z.regs rgRes = y.regs pXn ∧
          OptWindowAt z.mem (z.regs rgWin) (iqsWindowOf I J : Option ((Fin r → Fin m) × (Fin r → Fin n)))
            (z.regs rgFrontier) ∧ z.regs done = 1 ∧ z.regs cnt = L)) ∧
      F ≤ z.regs rgFrontier ∧ z.regs rgFrontier ≤ F + someAlloc m n d ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 448, 384 ≤ q.val → q ∉ someRegs → z.regs q = y.regs q := by
  have hAJ := BlocksW.alloc_mono (show n ≤ m + n by omega) (le_refl d)
  have hAI := BlocksW.alloc_mono (show m ≤ m + n by omega) (le_refl d)
  have hTJ := BlocksW.time_mono (le_refl (r * d)) (show n ≤ m + n by omega) (le_refl d)
  have hTI := BlocksW.time_mono (le_refl (r * d)) (show m ≤ m + n by omega) (le_refl d)
  have hUn : MaskUpdW.time n ≤ MaskUpdW.time (m + n) := by unfold MaskUpdW.time; omega
  have hUm : MaskUpdW.time m ≤ MaskUpdW.time (m + n) := by unfold MaskUpdW.time; omega
  unfold someAlloc at hfit ⊢
  unfold someTime
  obtain ⟨y₁, hrun₁, hJc, hIc, hWJ, hWI, hnJ, hnI, hF₁, hm₁, hk₁⟩ :=
    blocksPart_exec hw y hf hps hS hmm hnn hd hrd hone (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁def⟩ : ∃ v, F + BlocksW.alloc n d + BlocksW.alloc m d = v := ⟨_, rfl⟩
  rw [hF₁def] at hF₁
  rw [hF₁] at hWJ hWI
  have hFF₁ : F ≤ F₁ := by omega
  have hF₁F : F₁ ≤ F + 2 * BlocksW.alloc (m + n) d := by omega
  have y₁pr : y₁.regs pR = AR := by rw [hk₁ pR (by decide) (by decide), hpr]
  have y₁pc : y₁.regs pC = AC := by rw [hk₁ pC (by decide) (by decide), hpc]
  have y₁m : y₁.regs mm = m := by rw [hk₁ mm (by decide) (by decide), hmm]
  have y₁n : y₁.regs nn = n := by rw [hk₁ nn (by decide) (by decide), hnn]
  have y₁r : y₁.regs rgR = r := by rw [hk₁ rgR (by decide) (by decide), hr]
  have y₁o : y₁.regs one = 1 := by rw [hk₁ one (by decide) (by decide), hone]
  have y₁3 : y₁.regs three = 3 := by rw [hk₁ three (by decide) (by decide), hthree]
  have y₁L : y₁.regs lim = L := by rw [hk₁ lim (by decide) (by decide), hlim]
  have y₁c : y₁.regs cnt = j := by rw [hk₁ cnt (by decide) (by decide), hcnt]
  have y₁x : y₁.regs pXn = y.regs pXn := hk₁ pXn (by decide) (by decide)
  have y₁dn : y₁.regs done = y.regs done := hk₁ done (by decide) (by decide)
  have hR₁ : MaskAt y₁.mem AR aR F₁ := (hR.mono_mem hm₁).mono hFF₁
  have hC₁ : MaskAt y₁.mem AC aC F₁ := (hC.mono_mem hm₁).mono hFF₁
  have hreg : ∀ q : Fin 448, 384 ≤ q.val → q ∉ someRegs → q ∉ blocksRegs := by
    intro q _ hn hb
    simp only [someRegs, blocksRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn hb
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, -⟩ := hn
    rcases hb with h | h | h | h | h | h | h | h | h | h | h | h <;> contradiction
  unfold someCode
  refine WP.exists_execWithin ?_
  refine WP.seq (WP.of_execWithin hrun₁ ?_)
  rcases hJc with ⟨b, hb, hfJ, hbJ⟩ | ⟨hb, hfJ⟩
  · -- delete the block column `b`
    wram_exec [hfJ, y₁o]
    refine WP.name fun y₂ hy₂ => ?_
    have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
    have k₂ : ∀ q, y₂.regs q = y₁.regs q := by intro q; subst hy₂; rfl
    wram_call (updC_exec hw y₂ (n := n) (F := F₁) (AC := AC) (j := j) (aC := aC) (b := b)
      (by rw [k₂]; exact hF₁) (by rw [k₂]; exact y₁pc) (by rw [k₂]; exact y₁n) (by rw [k₂]; exact hbJ)
      (by rw [k₂]; exact y₁c) (by rw [k₂]; exact y₁o) (by rw [em₂]; exact hC₁) (hfit.of_le (by omega)) hfj)
      with z ⟨hCz, hFz, hxz, hcz, hmz, hkz⟩
    refine ⟨by omega, Or.inl ⟨b, hb, hCz, ?_, ?_, hcz, ?_⟩, by omega, by omega, fun a ha => ?_, fun q hq hn => ?_⟩
    · rw [hkz pR (by decide) (by decide) (by decide) (by decide) (by decide), k₂, y₁pr]
    · rw [hxz, k₂, y₁x]
    · rw [hkz done (by decide) (by decide) (by decide) (by decide) (by decide), k₂, y₁dn]
    · rw [hmz a (by omega), em₂, hm₁ a ha]
    · have hn' := hn
      simp only [someRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, n₁₂, -, n₁₄, -, n₁₆, n₁₇, -⟩ := hn'
      rw [hkz q hq n₁₄ n₁₂ n₁₆ n₁₇, k₂, hk₁ q hq (hreg q hq hn)]
  · rcases hIc with ⟨a, ha, hfI, haI⟩ | ⟨ha, hfI⟩
    · -- delete the block row `a`
      wram_exec [hfJ, hfI, y₁o]
      refine WP.name fun y₂ hy₂ => ?_
      have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
      have k₂ : ∀ q, y₂.regs q = y₁.regs q := by intro q; subst hy₂; rfl
      wram_call (updR_exec hw y₂ (m := m) (F := F₁) (AR := AR) (j := j) (aR := aR) (a := a)
        (by rw [k₂]; exact hF₁) (by rw [k₂]; exact y₁pr) (by rw [k₂]; exact y₁m) (by rw [k₂]; exact haI)
        (by rw [k₂]; exact y₁c) (by rw [k₂]; exact y₁o) (by rw [em₂]; exact hR₁) (hfit.of_le (by omega)) hfj)
        with z ⟨hRz, hFz, hxz, hcz, hmz, hkz⟩
      refine ⟨by omega, Or.inr (Or.inl ⟨hb, a, ha, hRz, ?_, ?_, hcz, ?_⟩), by omega, by omega, fun c hc => ?_,
        fun q hq hn => ?_⟩
      · rw [hkz pC (by decide) (by decide) (by decide) (by decide) (by decide), k₂, y₁pc]
      · rw [hxz, k₂, y₁x]
      · rw [hkz done (by decide) (by decide) (by decide) (by decide) (by decide), k₂, y₁dn]
      · rw [hmz c (by omega), em₂, hm₁ c hc]
      · have hn' := hn
        simp only [someRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, n₁₂, -, -, n₁₅, n₁₆, n₁₇, -⟩ := hn'
        rw [hkz q hq n₁₅ n₁₂ n₁₆ n₁₇, k₂, hk₁ q hq (hreg q hq hn)]
    · -- the window
      wram_exec [hfJ, hfI, y₁o]
      refine WP.name fun y₂ hy₂ => ?_
      have em₂ : y₂.mem = y₁.mem := by subst hy₂; rfl
      have k₂ : ∀ q, y₂.regs q = y₁.regs q := by intro q; subst hy₂; rfl
      obtain ⟨LI, hLI⟩ : ∃ v, y₁.regs lI = v := ⟨_, rfl⟩
      obtain ⟨LJ, hLJ⟩ : ∃ v, y₁.regs lJ = v := ⟨_, rfl⟩
      rw [hLI] at hWI
      rw [hLJ] at hWJ
      wram_call (winCode_exec y₂ (r := r) (F := F₁) (L := L) (LI := LI) (LJ := LJ)
        (by rw [k₂]; exact hF₁) (by rw [k₂]; exact y₁3) (by rw [k₂]; exact y₁o) (by rw [k₂]; exact y₁L)
        (by rw [k₂]; exact y₁r) (by rw [k₂]; exact hLI) (by rw [k₂]; exact hLJ) (hfit.of_le (by omega)))
        with z ⟨hFz, hresz, hwinz, hcase, hmz, hdz, hcz, hkz⟩
      have hmz' : ∀ c < F₁, z.mem c = y₁.mem c := fun c hc => by
        rw [hmz c (fun h => by omega), em₂]
      refine ⟨by omega, Or.inr (Or.inr ⟨hb, ha, by rw [hresz, k₂, y₁x], ?_, hdz, hcz⟩), by omega, by omega,
        fun c hc => ?_, fun q hq hn => ?_⟩
      · rw [hwinz, hFz]
        rw [k₂, k₂, hnI, hnJ] at hcase
        rcases hcase with ⟨hlI, hlJ, h1, h2, h3⟩ | ⟨hne, h0⟩
        · obtain ⟨I', J', hIJ, hI', hJ'⟩ := iqsWindowOf_eq_of_length (r := r) I J ⟨hlI, hlJ⟩
          rw [hIJ]
          refine ⟨by omega, h1, ?_, ?_⟩
          · show WordsAt z.mem (z.mem (F₁ + 1)) (List.ofFn fun c => (I' c : ℕ)) (F₁ + 3)
            rw [h2, hI']
            exact (hWI.mono_mem hmz').mono (by omega)
          · show WordsAt z.mem (z.mem (F₁ + 2)) (List.ofFn fun c => (J' c : ℕ)) (F₁ + 3)
            rw [h3, hJ']
            exact (hWJ.mono_mem hmz').mono (by omega)
        · rw [iqsWindowOf_eq_none I J hne]
          exact ⟨by omega, h0⟩
      · rw [hmz c (fun h => by omega), em₂, hm₁ c hc]
      · have hn' := hn
        simp only [someRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
        obtain ⟨n₁, -, -, -, -, -, -, -, -, -, -, n₁₂, n₁₃, -, -, -, n₁₇, n₁₈, n₁₉, n₂₀⟩ := hn'
        rw [hkz q n₁₃ n₁₂ n₁ n₁₈ n₁₉ n₂₀ n₁₇, k₂, hk₁ q hq (hreg q hq hn)]

end RegularizeW

end ShortestVectorLIP.WordRAM.IqsW
