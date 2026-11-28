import SingleExponentialLIP.WordRAM.Machine.AsmPhase5
import SingleExponentialLIP.WordRAM.Machine.AsmPhase6

/-!
# Lemma 18 on the word RAM: the relabeled node

Part of the phases of the assembly (Lemma 18 of *Lattice Isomorphism in Single-Exponential Time
via the Geometry of Shortest Vectors*, §5.2, on the first-order instances of
`Algorithm/AssemblyTab.lean`); no numbered statement of the paper is proved here.

**`RelabelW`** (`RelabelW.exec`): from a frame `fr` (`AsmCoW.FrameAt`) and an index `k` with
`fr.R.drop k = t :: ts`, the relabeled node `fr.node.relabel t` (`Step4CoW.AsmTabAt`): the target
labels `t⁻¹ Z` (`ActListW` with the inverse `t⁻¹` stored in the frame), the pending map
`[1, w, →basis, →t]` pushed on `keysZ` (`ConsW`), and the ten-cell record, sharing the other
fields with the node.
-/

namespace SingleExponentialLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Algorithm

namespace AsmPhaseW

/-- The transversal element at the index `k`. -/
theorem getElem_of_drop_eq_cons {γ : Type*} {l : List γ} {k : ℕ} {t : γ} {ts : List γ}
    (h : l.drop k = t :: ts) : ∃ hk : k < l.length, l[k] = t := by
  have hk : k < l.length := by
    by_contra hk
    rw [List.drop_eq_nil_of_le (by omega)] at h
    exact List.cons_ne_nil t ts h.symm
  refine ⟨hk, ?_⟩
  have h₁ : (l.drop k)[0]'(by rw [h]; simp) = t := by simp only [h, List.getElem_cons_zero]
  rw [List.getElem_drop] at h₁
  simpa using h₁

namespace RelabelW

open Step4CoW

/-- Input: the frame (preserved). -/
abbrev pfr : Fin 200 := 160
/-- Input: the index of the transversal element (preserved). -/
abbrev pk : Fin 200 := 161
/-- Holds `radix w` (preserved). -/
abbrev beta : Fin 200 := 162
/-- Holds `w / 2` (preserved). -/
abbrev half : Fin 200 := 163
/-- The first free address. -/
abbrev frontier : Fin 200 := 164
/-- Output: the relabeled node. -/
abbrev res : Fin 200 := 165
/-- Constant one. -/
abbrev one : Fin 200 := 166
/-- Constant two. -/
abbrev two : Fin 200 := 167
/-- Scratch. -/
abbrev t : Fin 200 := 168
/-- Scratch. -/
abbrev s : Fin 200 := 169
/-- The node. -/
abbrev pT : Fin 200 := 170
/-- The transversal. -/
abbrev pR : Fin 200 := 171
/-- The inverses of the transversal. -/
abbrev pRi : Fin 200 := 172
/-- The label basis. -/
abbrev pbas : Fin 200 := 173
/-- The target labels. -/
abbrev pZ : Fin 200 := 174
/-- The pending maps of the target labels. -/
abbrev pkZ : Fin 200 := 175
/-- The matrix of `t`. -/
abbrev pt : Fin 200 := 176
/-- The matrix of `t⁻¹`. -/
abbrev pti : Fin 200 := 177
/-- The relabeled target labels. -/
abbrev zz : Fin 200 := 178
/-- The new pending map. -/
abbrev key : Fin 200 := 179
/-- The new pending maps of the target labels. -/
abbrev kz : Fin 200 := 180
/-- The record of the relabeled node. -/
abbrev tr : Fin 200 := 181

/-- Bank register `ActListW.pb`. -/
abbrev aPb : Fin 200 := 142
/-- Bank register `ActListW.pg`. -/
abbrev aPg : Fin 200 := 143
/-- Bank register `ActListW.pl`. -/
abbrev aPl : Fin 200 := 144
/-- Bank register `ActListW.beta`. -/
abbrev aBeta : Fin 200 := 145
/-- Bank register `ActListW.half`. -/
abbrev aHalf : Fin 200 := 146
/-- Bank register `ActListW.frontier`. -/
abbrev aFrontier : Fin 200 := 147
/-- Bank register `ActListW.res`. -/
abbrev aRes : Fin 200 := 148
/-- Bank register `ConsW.pl`. -/
abbrev cPl : Fin 200 := 0
/-- Bank register `ConsW.pq`. -/
abbrev cPq : Fin 200 := 1
/-- Bank register `ConsW.frontier`. -/
abbrev cFrontier : Fin 200 := 2
/-- Bank register `ConsW.res`. -/
abbrev cRes : Fin 200 := 3

/-- The bank of `ActListW`. -/
abbrev bA : Fin 160 → Fin 200 := natBank (by norm_num)
/-- The bank of `ConsW`. -/
abbrev bC : Fin 12 → Fin 200 := natBank (by norm_num)

/-- **The relabeled node**: the pointers of the frame and of the node, the labels `t⁻¹ Z`
(`ActListW`), the pending map `[1, w, →basis, →t]` and the new pending maps (`ConsW`), and the
record of the relabeled node. -/
def program : Code .standard 200 := ram[
  one ← #1; two ← #2;
  pT ← *pfr; t ← pfr + one; pR ← *t; t ← pfr + two; pRi ← *t;
  t ← pT + one; pbas ← *t; t ← #4; t ← pT + t; pZ ← *t; t ← #9; t ← pT + t; pkZ ← *t;
  t ← pR + one; t ← t + pk; pt ← *t; t ← pRi + one; t ← t + pk; pti ← *t;
  aPb ← pbas; aPg ← pti; aPl ← pZ; aBeta ← beta; aHalf ← half; aFrontier ← frontier;
  ⟪ActListW.program.rename bA⟫;
  zz ← aRes; frontier ← aFrontier;
  key ← frontier; *key ← one; t ← key + one; s ← *pT; *t ← s; t ← key + two; *t ← pbas;
  t ← #3; t ← key + t; *t ← pt; t ← #4; frontier ← key + t;
  cPl ← pkZ; cPq ← key; cFrontier ← frontier;
  ⟪ConsW.program.rename bC⟫;
  kz ← cRes; frontier ← cFrontier;
  tr ← frontier;
  s ← *pT; *tr ← s;
  t ← tr + one; *t ← pbas;
  t ← tr + two; s ← pT + two; s ← *s; *t ← s;
  t ← #3; t ← tr + t; s ← #3; s ← pT + s; s ← *s; *t ← s;
  t ← #4; t ← tr + t; *t ← zz;
  t ← #5; t ← tr + t; s ← #5; s ← pT + s; s ← *s; *t ← s;
  t ← #6; t ← tr + t; s ← #6; s ← pT + s; s ← *s; *t ← s;
  t ← #7; t ← tr + t; s ← #7; s ← pT + s; s ← *s; *t ← s;
  t ← #8; t ← tr + t; s ← #8; s ← pT + s; s ← *s; *t ← s;
  t ← #9; t ← tr + t; *t ← kz;
  t ← #10; frontier ← tr + t;
  res ← tr ]

variable {n n' : ℕ}

/-- **The instruction bound** (also a bound on the cells). -/
def time (fr : AsmCoFrame n n') (t : GL (Fin fr.node.w) ℤ) : ℕ :=
  ActListW.time fr.node.basis t⁻¹ fr.node.Z + ConsW.time fr.node.keysZ.length + 120

/-- **The record of the relabeled node**, cell by cell: the cells of the node except the target
labels (`ZZ`) and their pending maps (`KZ`). -/
theorem relabel_at {w : ℕ} {m mx : ℕ → ℕ} {fr : AsmCoFrame n n'} {t₀ : GL (Fin fr.node.w) ℤ}
    {PT F₀ R F R' F' ZZ KZ : ℕ} (hT : AsmTabAt w mx PT fr.node F₀)
    (hm : ∀ a < F₀, m a = mx a) (hF₀ : F₀ ≤ F) (hRF : R + 9 < F)
    (c0 : m R = mx PT) (c1 : m (R + 1) = mx (PT + 1)) (c2 : m (R + 2) = mx (PT + 2))
    (c3 : m (R + 3) = mx (PT + 3)) (c4 : m (R + 4) = ZZ) (c5 : m (R + 5) = mx (PT + 5))
    (c6 : m (R + 6) = mx (PT + 6)) (c7 : m (R + 7) = mx (PT + 7))
    (c8 : m (R + 8) = mx (PT + 8)) (c9 : m (R + 9) = KZ)
    (hZ : VecListAt w m ZZ (fr.node.Z.map (actF fr.node.basis t₀⁻¹)).get F)
    (hK : AsmKeysAt w m KZ (AsmKey.act fr.node.w fr.node.basis t₀ :: fr.node.keysZ) F)
    (hR' : R' = R) (hF' : F' = F) :
    AsmTabAt w m R' (fr.node.relabel t₀) F' := by
  subst hR' hF'
  obtain ⟨hT9, hTw, hTb, hTg, hTY, -, hTP, hTP', hTC, hTkY, -⟩ := hT
  refine ⟨hRF, by rw [c0]; exact hTw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c1]; exact Proj.vecListAt_mono (hTb.mono_mem hm) hF₀
  · rw [c2]; exact (hTg.mono_mem hm).mono hF₀
  · rw [c3]; exact Proj.vecListAt_mono (hTY.mono_mem hm) hF₀
  · rw [c4]; exact hZ
  · rw [c5]; exact (hTP.mono_mem hm).mono hF₀
  · rw [c6]; exact (hTP'.mono_mem hm).mono hF₀
  · rw [c7]; exact (hTC.mono_mem hm).mono hF₀
  · rw [c8]; exact (hTkY.mono_mem hm).mono hF₀
  · rw [c9]; exact hK

set_option maxHeartbeats 8000000 in
/-- **The relabeled node on the word RAM.** For `w ≥ 2`, a frame `fr` at `pfr` (`FrameAt`) below
the frontier `f` and `k` in `pk` with `fr.R.drop k = t :: ts`, with `f + time fr t` fitting a word,
the program leaves at `res` the relabeled node `fr.node.relabel t` (`AsmTabAt`), within
`time fr t` instructions; in the shape `CitedRun` (`pfr`, `pk`, `beta`, `half` preserved). -/
theorem exec {HO : HermiteOracle} {w : ℕ} (hw : 2 ≤ w) (x : Data 200) {fr : AsmCoFrame n n'}
    {k : ℕ} {t₀ : GL (Fin fr.node.w) ℤ} {ts : List (GL (Fin fr.node.w) ℤ)} {f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hfr : AsmCoW.FrameAt HO w x.mem (x.regs pfr) fr f) (hk : x.regs pk = k)
    (hR : fr.R.drop k = t₀ :: ts) (hfit : Fits w (f + time fr t₀)) :
    CitedRun w program x frontier [pfr, pk, beta, half] f (time fr t₀) fun y =>
      AsmTabAt w y.mem (y.regs res) (fr.node.relabel t₀) (y.regs frontier) := by
  obtain ⟨hkR, hRk⟩ := getElem_of_drop_eq_cons hR
  obtain ⟨PF, hPF⟩ : ∃ p, x.regs pfr = p := ⟨_, rfl⟩
  rw [hPF] at hfr
  obtain ⟨hp7, hT, hRl, hRil, -, -, -, -, -⟩ := hfr
  obtain ⟨PT, hPT⟩ : ∃ p, x.mem PF = p := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ : ∃ p, x.mem (PF + 1) = p := ⟨_, rfl⟩
  obtain ⟨PRi, hPRi⟩ : ∃ p, x.mem (PF + 2) = p := ⟨_, rfl⟩
  rw [hPT] at hT
  rw [hPR] at hRl
  rw [hPRi] at hRil
  obtain ⟨hT9, hTw, hTb, hTg, hTY, hTZ, hTP, hTP', hTC, hTkY, hTkZ⟩ := hT
  obtain ⟨PB, hPB⟩ : ∃ p, x.mem (PT + 1) = p := ⟨_, rfl⟩
  obtain ⟨PZ, hPZ⟩ : ∃ p, x.mem (PT + 4) = p := ⟨_, rfl⟩
  obtain ⟨PKZ, hPKZ⟩ : ∃ p, x.mem (PT + 9) = p := ⟨_, rfl⟩
  rw [hPB] at hTb
  rw [hPZ] at hTZ
  rw [hPKZ] at hTkZ
  have hRf : PR + 1 + fr.R.length ≤ f := hRl.1
  have hRif : PRi + 1 + (fr.R.map (·⁻¹)).length ≤ f := hRil.1
  rw [List.length_map] at hRif
  obtain ⟨Pt, hPt⟩ : ∃ p, x.mem (PR + 1 + k) = p := ⟨_, rfl⟩
  obtain ⟨Pti, hPti⟩ : ∃ p, x.mem (PRi + 1 + k) = p := ⟨_, rfl⟩
  have hRk1 : IntMatTableAt w x.mem Pt t₀.1 f := by
    rw [← hPt, ← hRk]; exact hRl.2.2 k hkR
  have hRik1 : IntMatTableAt w x.mem Pti t₀⁻¹.1 f := by
    have h := hRil.2.2 k (by rw [List.length_map]; exact hkR)
    rw [← hPti]
    simpa only [List.getElem_map, hRk] using h
  have htm : time fr t₀ =
      ActListW.time fr.node.basis t₀⁻¹ fr.node.Z + ConsW.time fr.node.keysZ.length + 120 := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h10 : Fits w 10 := hfit.of_le (by omega)
  have fA : Fits w (PF + 1) := hfit.of_le (by omega)
  have fB : Fits w (PF + 2) := hfit.of_le (by omega)
  have fC : Fits w (PT + 1) := hfit.of_le (by omega)
  have fD : Fits w (PT + 4) := hfit.of_le (by omega)
  have fE : Fits w (PT + 9) := hfit.of_le (by omega)
  have fF : Fits w (PR + 1) := hfit.of_le (by omega)
  have fG : Fits w (PR + 1 + k) := hfit.of_le (by omega)
  have fH : Fits w (PRi + 1) := hfit.of_le (by omega)
  have fI : Fits w (PRi + 1 + k) := hfit.of_le (by omega)
  unfold CitedRun program
  wram_exec [hPF, hPT, hPR, hPRi, hPB, hPZ, hPKZ, hk, hPt, hPti, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have a₁ : x₁.regs (bA ActListW.pb) = PB := by subst hx₁; wram_simp
  have a₂ : x₁.regs (bA ActListW.pg) = Pti := by subst hx₁; wram_simp
  have a₃ : x₁.regs (bA ActListW.pl) = PZ := by subst hx₁; wram_simp
  have a₄ : x₁.regs (bA ActListW.beta) = radix w := by subst hx₁; wram_simp
  have a₅ : x₁.regs (bA ActListW.half) = w / 2 := by subst hx₁; wram_simp
  have a₆ : x₁.regs (bA ActListW.frontier) = f := by subst hx₁; wram_simp
  have x₁one : x₁.regs one = 1 := by subst hx₁; wram_simp
  have x₁two : x₁.regs two = 2 := by subst hx₁; wram_simp
  have x₁pT : x₁.regs pT = PT := by subst hx₁; wram_simp
  have x₁pbas : x₁.regs pbas = PB := by subst hx₁; wram_simp
  have x₁pkZ : x₁.regs pkZ = PKZ := by subst hx₁; wram_simp
  have x₁pt : x₁.regs pt = Pt := by subst hx₁; wram_simp
  have x₁pfr : x₁.regs pfr = PF := by subst hx₁; wram_simp [hPF]
  have x₁pk : x₁.regs pk = k := by subst hx₁; wram_simp [hk]
  have x₁beta : x₁.regs beta = radix w := by subst hx₁; wram_simp [hbeta]
  have x₁half : x₁.regs half = w / 2 := by subst hx₁; wram_simp [hhalf]
  have hbA : VecListAt w (x₁.comap bA).mem ((x₁.comap bA).regs ActListW.pb) fr.node.basis f := by
    show VecListAt w x₁.mem (x₁.regs (bA ActListW.pb)) fr.node.basis f
    rw [a₁, em₁]; exact hTb
  have hgA : IntMatTableAt w (x₁.comap bA).mem ((x₁.comap bA).regs ActListW.pg) t₀⁻¹.1 f := by
    show IntMatTableAt w x₁.mem (x₁.regs (bA ActListW.pg)) t₀⁻¹.1 f
    rw [a₂, em₁]; exact hRik1
  have hLA : VecListAt w (x₁.comap bA).mem ((x₁.comap bA).regs ActListW.pl) fr.node.Z.get f := by
    show VecListAt w x₁.mem (x₁.regs (bA ActListW.pl)) fr.node.Z.get f
    rw [a₃, em₁]; exact hTZ
  wram_call ((ActListW.exec hw (x₁.comap bA) (basis := fr.node.basis) (g := t₀⁻¹)
    (L := fr.node.Z) (f := f) a₄ a₅ a₆ hbA hgA hLA (hfit.of_le (by omega))).rename
    (natBank_injective _)) with y₁ ⟨hV₁, hlo₁, hhi₁, hmem₁, -, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs aFrontier = F := ⟨_, rfl⟩
  obtain ⟨ZZ, hZZ⟩ : ∃ p, y₁.regs aRes = p := ⟨_, rfl⟩
  have hV₁' : VecListAt w y₁.mem ZZ (fr.node.Z.map (actF fr.node.basis t₀⁻¹)).get F₁ := by
    rw [← hZZ, ← hF₁]; exact hV₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + ActListW.time fr.node.basis t₀⁻¹ fr.node.Z := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 200, 160 ≤ q.val → y₁.regs q = x₁.regs q :=
    fun q hq => hout₁ q (natBank_ne _ hq)
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have y₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), x₁one]
  have y₁two : y₁.regs two = 2 := by rw [k₁ two (by decide), x₁two]
  have y₁pT : y₁.regs pT = PT := by rw [k₁ pT (by decide), x₁pT]
  have y₁pbas : y₁.regs pbas = PB := by rw [k₁ pbas (by decide), x₁pbas]
  have y₁pkZ : y₁.regs pkZ = PKZ := by rw [k₁ pkZ (by decide), x₁pkZ]
  have y₁pt : y₁.regs pt = Pt := by rw [k₁ pt (by decide), x₁pt]
  have y₁w : y₁.mem PT = fr.node.w := by rw [hm₁ PT (by omega), hTw]
  have fK1 : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have fK2 : Fits w (F₁ + 2) := hfit.of_le (by omega)
  have fK3 : Fits w (F₁ + 3) := hfit.of_le (by omega)
  have fK4 : Fits w (F₁ + 4) := hfit.of_le (by omega)
  have hw0 : Fits w fr.node.w := hfit.of_le (by have := hTb.1; omega)
  wram_exec [hZZ, hF₁, y₁one, y₁two, y₁pT, y₁w, y₁pbas, y₁pt, y₁pkZ]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : ∀ a < F₁, x₂.mem a = y₁.mem a := fun a ha => by subst hx₂; wram_simp
  have hkey : AsmKeyAt w x₂.mem F₁ (AsmKey.act fr.node.w fr.node.basis t₀) (F₁ + 4) := by
    refine ⟨by omega, by subst hx₂; wram_simp, by subst hx₂; wram_simp, ?_, ?_⟩
    · have e : x₂.mem (F₁ + 2) = PB := by subst hx₂; wram_simp
      rw [e]
      exact Proj.vecListAt_mono (hTb.mono_mem fun a ha => by
        rw [em₂ a (by omega), hm₁ a ha]) (by omega)
    · have e : x₂.mem (F₁ + 3) = Pt := by subst hx₂; wram_simp
      rw [e]
      exact (hRk1.mono_mem fun a ha => by rw [em₂ a (by omega), hm₁ a ha]).mono (by omega)
  have hkz : ArrAt (asmKeyRep n) 1 w x₂.mem PKZ fr.node.keysZ (F₁ + 4) :=
    ((asmKeysAt_iff.1 hTkZ).mono_mem fun a ha => by rw [em₂ a (by omega), hm₁ a ha]).mono
      (by omega)
  have b₁ : x₂.regs (bC ConsW.pl) = PKZ := by subst hx₂; wram_simp
  have b₂ : x₂.regs (bC ConsW.pq) = F₁ := by subst hx₂; wram_simp
  have b₃ : x₂.regs (bC ConsW.frontier) = F₁ + 4 := by subst hx₂; wram_simp
  have g₂ : ∀ q : Fin 200, 160 ≤ q.val → q ≠ zz → q ≠ frontier → q ≠ key → q ≠ t → q ≠ s →
      x₂.regs q = y₁.regs q := by
    intro q hq h₁ h₂ h₃ h₄ h₅
    have n₁ : q ≠ cPl := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ cPq := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ cFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have hlC : ArrAt (asmKeyRep n) 1 w (x₂.comap bC).mem ((x₂.comap bC).regs ConsW.pl)
      fr.node.keysZ (F₁ + 4) := by
    show ArrAt (asmKeyRep n) 1 w x₂.mem (x₂.regs (bC ConsW.pl)) fr.node.keysZ (F₁ + 4)
    rw [b₁]; exact hkz
  have hqC : (asmKeyRep n).At w (x₂.comap bC).mem ((x₂.comap bC).regs ConsW.pq)
      (AsmKey.act fr.node.w fr.node.basis t₀) (F₁ + 4) := by
    have e : (x₂.comap bC).regs ConsW.pq = F₁ := b₂
    rw [e]; exact hkey
  wram_call ((ConsW.exec hw (x₂.comap bC) (R := asmKeyRep n) (l := fr.node.keysZ)
    (a := AsmKey.act fr.node.w fr.node.basis t₀) (f := F₁ + 4) b₃ hlC hqC
    (hfit.of_le (by omega))).rename (natBank_injective _))
    with y₂ ⟨⟨hK₂, hres₂⟩, hlo₂, hhi₂, hmem₂, -, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs cFrontier = F := ⟨_, rfl⟩
  have hres₂' : y₂.regs cRes = F₁ + 4 := hres₂
  have hK₂' : ArrAt (asmKeyRep n) 1 w y₂.mem (F₁ + 4)
      (AsmKey.act fr.node.w fr.node.basis t₀ :: fr.node.keysZ) F₂ := by
    rw [← hres₂', ← hF₂]; exact hK₂
  have hlo₂' : F₁ + 4 ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + 4 + ConsW.time fr.node.keysZ.length := by rw [← hF₂]; exact hhi₂
  have k₂ : ∀ q : Fin 200, 160 ≤ q.val → y₂.regs q = x₂.regs q :=
    fun q hq => hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hm₂ : ∀ a < F₁ + 4, y₂.mem a = x₂.mem a := hmem₂
  have hm₂x : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by
    rw [hm₂ a (by omega), em₂ a (by omega), hm₁ a ha]
  have kq : ∀ q : Fin 200, 160 ≤ q.val → q ≠ zz → q ≠ frontier → q ≠ key → q ≠ t → q ≠ s →
      y₂.regs q = y₁.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by rw [k₂ q hq, g₂ q hq h₁ h₂ h₃ h₄ h₅]
  have y₂pT : y₂.regs pT = PT := by
    rw [kq pT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₁pT]
  have y₂pbas : y₂.regs pbas = PB := by
    rw [kq pbas (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₁pbas]
  have y₂one : y₂.regs one = 1 := by
    rw [kq one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₁one]
  have y₂two : y₂.regs two = 2 := by
    rw [kq two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), y₁two]
  have y₂zz : y₂.regs zz = ZZ := by rw [k₂ zz (by decide)]; subst hx₂; wram_simp
  have r0 : y₂.mem PT = fr.node.w := by rw [hm₂x PT (by omega), hTw]
  have r2 : y₂.mem (PT + 2) = x.mem (PT + 2) := hm₂x _ (by omega)
  have r3 : y₂.mem (PT + 3) = x.mem (PT + 3) := hm₂x _ (by omega)
  have r5 : y₂.mem (PT + 5) = x.mem (PT + 5) := hm₂x _ (by omega)
  have r6 : y₂.mem (PT + 6) = x.mem (PT + 6) := hm₂x _ (by omega)
  have r7 : y₂.mem (PT + 7) = x.mem (PT + 7) := hm₂x _ (by omega)
  have r8 : y₂.mem (PT + 8) = x.mem (PT + 8) := hm₂x _ (by omega)
  have fp : ∀ c, c ≤ 9 → Fits w (PT + c) := fun c hc => hfit.of_le (by omega)
  have fq : ∀ c, c ≤ 10 → Fits w (F₂ + c) := fun c hc => hfit.of_le (by omega)
  have f2 := fp 2 (by omega)
  have f3 := fp 3 (by omega)
  have f5 := fp 5 (by omega)
  have f6 := fp 6 (by omega)
  have f7 := fp 7 (by omega)
  have f8 := fp 8 (by omega)
  have g1 := fq 1 (by omega)
  have g2 := fq 2 (by omega)
  have g3 := fq 3 (by omega)
  have g4 := fq 4 (by omega)
  have g5 := fq 5 (by omega)
  have g6 := fq 6 (by omega)
  have g7 := fq 7 (by omega)
  have g8 := fq 8 (by omega)
  have g9 := fq 9 (by omega)
  have g10 := fq 10 (by omega)
  have h3 : Fits w 3 := h10.of_le (by omega)
  have h4 : Fits w 4 := h10.of_le (by omega)
  have h5 : Fits w 5 := h10.of_le (by omega)
  have h6 : Fits w 6 := h10.of_le (by omega)
  have h7 : Fits w 7 := h10.of_le (by omega)
  have h8 : Fits w 8 := h10.of_le (by omega)
  have h9 : Fits w 9 := h10.of_le (by omega)
  wram_exec [hres₂', hF₂, y₂pT, r0, y₂pbas, y₂one, y₂two, r2, r3, r5, r6, r7, r8, y₂zz]
  have hmF : ∀ m' : ℕ → ℕ, (∀ a < F₂, m' a = y₂.mem a) → ∀ a < f, m' a = x.mem a :=
    fun m' h a ha => by rw [h a (by omega), hm₂x a ha]
  refine ⟨?_, by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact hm₂x a ha,
    fun q hq => ?_⟩
  · have hT' : AsmTabAt w x.mem PT fr.node f :=
      ⟨hT9, hTw, by rw [hPB]; exact hTb, hTg, hTY, by rw [hPZ]; exact hTZ, hTP, hTP', hTC, hTkY,
        by rw [hPKZ]; exact hTkZ⟩
    refine relabel_at (R := F₂) (F := F₂ + 10) (ZZ := ZZ) (KZ := F₁ + 4) hT' ?_ (by omega)
      (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a ha; wram_simp; exact hm₂x a ha
    all_goals (try (wram_simp [hTw, hPB]; done))
    · exact Proj.vecListAt_mono (hV₁'.mono_mem fun a ha => by
        wram_simp; rw [hm₂ a (by omega), em₂ a ha]) (by omega)
    · exact asmKeysAt_iff.2 ((hK₂'.mono_mem fun a ha => by wram_simp).mono (by omega))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · wram_simp
      rw [kq pfr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        k₁ pfr (by decide), x₁pfr, hPF]
    · wram_simp
      rw [kq pk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        k₁ pk (by decide), x₁pk, hk]
    · wram_simp
      rw [kq beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        k₁ beta (by decide), x₁beta, hbeta]
    · wram_simp
      rw [kq half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        k₁ half (by decide), x₁half, hhalf]

end RelabelW

end AsmPhaseW

end SingleExponentialLIP.WordRAM
