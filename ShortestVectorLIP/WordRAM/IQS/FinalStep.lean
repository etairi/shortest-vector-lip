import ShortestVectorLIP.WordRAM.IQS.TopSpecs
import ShortestVectorLIP.WordRAM.IQS.DataPad
import ShortestVectorLIP.WordRAM.IQS.BlowupCost
import ShortestVectorLIP.WordRAM.IQS.BlowupSlice
import ShortestVectorLIP.WordRAM.IQS.FormsFInc
import ShortestVectorLIP.WordRAM.IQS.FinderW
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsGapFinal

/-!
# [IQS18] on the word RAM: the last step of the shrunk-subspace oracle

When the main loop of [IQS18] Thm. 1.5 ends with the state `⟨d + 1, X⟩` (`ncCertificate F RU (squarePad A)`), the oracle
`Algorithm.iqsShrunkRun` runs one more rank increment, on the family `castQ A` and the matrix `A₀ = Σᵢ (castQ A)ᵢ ⊗ Xᵢ`,
keeps its certificate list (`Algorithm.iqsCertGens`, empty if the increment does not end with a certificate) and slices
every vector of it at `0` (`sliceMap 0`); the projector onto the span of the slices is the output. This module computes
the list of slices on the word RAM. It proves no numbered lemma of the paper.

## The program

`FinalStepW.program I` (448 registers; the roles in the top 16 registers), for a code `I : IncRankSpec` of the rank
increment:

* `front I`: the cast family `castQ A` (`PadFamW.castProgram`, bank `0, …, 28`), the blow-up matrix
  `blowupMatrix (castQ A) X` (`BlowupMatW`, bank `0, …, 119`), and the rank increment with `d' = 1` and the empty list of
  scalars (`k = 0`) through `I` (bank `0, …, 383`). The certificate list does not depend on `d'` and the scalars
  (`iqsCertGens_eq_certGensOf_any`), so this is `iqsCertGens`.
* `back`: the dispatch on the tag of the result (`dispatch`: the list of the certificate, or an empty list written at the
  frontier), then the slices (`SliceW`, bank `0, …, 17`).

## Costs

`frontTime I p m n d β`, `backTime n N` and their sum `time I s`, with all dimensions bounded by the size
`s = intMatFamilySize A` of the input and `β = iqsRoundBits s` (S5.9a's `iqsFinal_incRank_trace` gives the trace bound of
the rank increment at `β`, Track A's `iqsNcCertificate_bits` the bits of `X`). The allocation is `alloc I s`.

## Main results

* `FinalStepW.dispatch_exec`, `front_exec`, `back_exec`;
* `FinalStepW.exec`: the program writes
  `(iqsCertGens MaxMinorFinder.bareiss A X).map (sliceMap 0)` (`FVecListAt`) within `time I s` instructions.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace FinalStepW

/-! ### Registers -/

/-- Input: the integer family `A` (`IntMatFamilyAt`). -/
abbrev pa : Fin 448 := 432
/-- Input: the coefficients `X` (`RatFamAt`). -/
abbrev px : Fin 448 := 433
/-- Input: the blow-up size `d + 1`. -/
abbrev dd : Fin 448 := 434
/-- The radix. -/
abbrev beta : Fin 448 := 435
/-- `w / 2`. -/
abbrev half : Fin 448 := 436
/-- The frontier. -/
abbrev frontier : Fin 448 := 437
/-- Output: the list of slices (`FVecListAt`). -/
abbrev res : Fin 448 := 438
/-- The cast family. -/
abbrev pc : Fin 448 := 439
/-- The blow-up matrix. -/
abbrev pz : Fin 448 := 440
/-- The result of the rank increment. -/
abbrev pr : Fin 448 := 441
/-- The certificate list. -/
abbrev pg : Fin 448 := 442
/-- `n`. -/
abbrev nn : Fin 448 := 443
/-- `n (d + 1)`. -/
abbrev kc : Fin 448 := 444
/-- The tag. -/
abbrev tg : Fin 448 := 445
/-- The constant `1`. -/
abbrev one : Fin 448 := 446
/-- Scratch. -/
abbrev t : Fin 448 := 447
/-- `PadFamW.pa`. -/
abbrev cPa : Fin 448 := 0
/-- `PadFamW.frontier`. -/
abbrev cFr : Fin 448 := 3
/-- `PadFamW.res`. -/
abbrev cRes : Fin 448 := 4
/-- `BlowupMatW.pB`. -/
abbrev bPb : Fin 448 := 90
/-- `BlowupMatW.pX`. -/
abbrev bPx : Fin 448 := 91
/-- `BlowupMatW.beta`. -/
abbrev bBeta : Fin 448 := 92
/-- `BlowupMatW.half`. -/
abbrev bHalf : Fin 448 := 93
/-- `BlowupMatW.frontier`. -/
abbrev bFr : Fin 448 := 94
/-- `BlowupMatW.res`. -/
abbrev bRes : Fin 448 := 95
/-- `irPb`. -/
abbrev iPb : Fin 448 := 368
/-- `irD`. -/
abbrev iD : Fin 448 := 369
/-- `irPa`. -/
abbrev iPa : Fin 448 := 370
/-- `irDp`. -/
abbrev iDp : Fin 448 := 371
/-- `irK`. -/
abbrev iK : Fin 448 := 372
/-- `irBeta`. -/
abbrev iBeta : Fin 448 := 373
/-- `irHalf`. -/
abbrev iHalf : Fin 448 := 374
/-- `irFrontier`. -/
abbrev iFr : Fin 448 := 375
/-- `irRes`. -/
abbrev iRes : Fin 448 := 376
/-- `SliceW.pL`. -/
abbrev sPl : Fin 448 := 0
/-- `SliceW.nn`. -/
abbrev sNn : Fin 448 := 1
/-- `SliceW.dd`. -/
abbrev sDd : Fin 448 := 2
/-- `SliceW.frontier`. -/
abbrev sFr : Fin 448 := 3
/-- `SliceW.res`. -/
abbrev sRes : Fin 448 := 4

/-- The bank of `PadFamW`. -/
theorem h29 : 29 ≤ 448 := by norm_num
/-- The bank of `BlowupMatW`. -/
theorem h120 : 120 ≤ 448 := by norm_num
/-- The bank of `IncRankSpec`. -/
theorem h384 : 384 ≤ 448 := by norm_num
/-- The bank of `SliceW`. -/
theorem h18 : 18 ≤ 448 := by norm_num

/-! ### The program -/

/-- The cast family, the blow-up matrix and the rank increment (`d' = 1`, no scalars). -/
def front (I : IncRankSpec) : Code .standard 448 := ram[
  one ← #1;
  cPa ← pa; cFr ← frontier;
  ⟪PadFamW.castProgram.rename (natBank h29)⟫;
  pc ← cRes; frontier ← cFr;
  bPb ← pc; bPx ← px; bBeta ← beta; bHalf ← half; bFr ← frontier;
  ⟪BlowupMatW.program.rename (natBank h120)⟫;
  pz ← bRes; frontier ← bFr;
  iPb ← pc; iD ← dd; iPa ← pz; iDp ← #1; iK ← #0; iBeta ← beta; iHalf ← half; iFr ← frontier;
  ⟪I.program.rename (natBank h384)⟫;
  pr ← iRes; frontier ← iFr ]

/-- The dispatch on the tag of the result of the rank increment: the list of a certificate, or the empty list (header
`0, n (d + 1)`) at the frontier. -/
def dispatch : Code .standard 448 := ram[
  tg ← *pr; t ← #0;
  if tg = t then [ t ← pr + one; pg ← *t ]
  else [ pg ← frontier; *pg ← t; t ← pg + one; *t ← kc; frontier ← t + one ] ]

/-- `n` from the header of the input, the dispatch, and the slices. -/
def back : Code .standard 448 := ram[
  t ← pa + one; t ← t + one; nn ← *t; kc ← nn * dd;
  ⟪dispatch⟫;
  sPl ← pg; sNn ← nn; sDd ← dd; sFr ← frontier;
  ⟪SliceW.program.rename (natBank h18)⟫;
  res ← sRes; frontier ← sFr ]

/-- **The last step of the oracle** for the code `I` of the rank increment. -/
def program (I : IncRankSpec) : Code .standard 448 := ram[ ⟪front I⟫; ⟪back⟫ ]

/-! ### Costs -/

/-- The instruction bound of `front`. -/
def frontTime (I : IncRankSpec) (p m n d β : ℕ) : ℕ :=
  PadFamW.time p m n + BlowupMatW.time p m n (d + 1) β β + I.time p m n (d + 1) 1 0 β + 40

/-- The cells allocated by `front`. -/
def frontAlloc (I : IncRankSpec) (p m n d β : ℕ) : ℕ :=
  PadFamW.alloc p m n + BlowupMatW.alloc p m n (d + 1) β β + I.time p m n (d + 1) 1 0 β

/-- The instruction bound of `back`, for `N` vectors in the certificate list. -/
def backTime (n N : ℕ) : ℕ := SliceW.time N n + 30

/-- The cells allocated by `back` (the product `n (d + 1)` is computed in a register). -/
def backAlloc (n d N : ℕ) : ℕ := n * (d + 1) + 2 + SliceW.alloc N n

/-- **The instruction bound** of the last step, for an input of size `s` (`β = iqsRoundBits s`). -/
def time (I : IncRankSpec) (s : ℕ) : ℕ :=
  frontTime I s s s s (iqsRoundBits s) + backTime s (s * (s + 1))

/-- **The cells allocated** by the last step, for an input of size `s`. -/
def alloc (I : IncRankSpec) (s : ℕ) : ℕ :=
  frontAlloc I s s s s (iqsRoundBits s) + backAlloc s s (s * (s + 1))

/-- `frontTime` is monotone. -/
theorem frontTime_mono (I : IncRankSpec) {p p' m m' n n' d D β β' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n')
    (hd : d ≤ D) (hβ : β ≤ β') : frontTime I p m n d β ≤ frontTime I p' m' n' D β' := by
  unfold frontTime
  have h₁ := PadFamW.time_mono hp hm hn
  have h₂ := BlowupMatW.time_mono hp hm hn (by omega : d + 1 ≤ D + 1) hβ hβ
  have h₃ := I.time_mono hp hm hn (by omega : d + 1 ≤ D + 1) (le_refl 1) (le_refl 0) hβ
  omega

/-- `frontAlloc` is monotone. -/
theorem frontAlloc_mono (I : IncRankSpec) {p p' m m' n n' d D β β' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n')
    (hd : d ≤ D) (hβ : β ≤ β') : frontAlloc I p m n d β ≤ frontAlloc I p' m' n' D β' := by
  unfold frontAlloc
  have h₁ := PadFamW.alloc_mono hp hm hn
  have h₂ := BlowupMatW.alloc_mono hp hm hn (by omega : d + 1 ≤ D + 1) hβ hβ
  have h₃ := I.time_mono hp hm hn (by omega : d + 1 ≤ D + 1) (le_refl 1) (le_refl 0) hβ
  omega

/-- `backTime` is monotone. -/
theorem backTime_mono {n n' N N' : ℕ} (hn : n ≤ n') (hN : N ≤ N') : backTime n N ≤ backTime n' N' := by
  unfold backTime
  have := SliceW.time_mono hN hn
  omega

/-- `backAlloc` is monotone. -/
theorem backAlloc_mono {n n' d d' N N' : ℕ} (hn : n ≤ n') (hd : d ≤ d') (hN : N ≤ N') :
    backAlloc n d N ≤ backAlloc n' d' N' := by
  unfold backAlloc
  have h₁ := SliceW.alloc_mono hN hn
  have h₂ : n * (d + 1) ≤ n' * (d' + 1) := Nat.mul_le_mul hn (by omega)
  omega

/-- `iqsRoundBits` is monotone. -/
theorem roundBits_mono {s s' : ℕ} (h : s ≤ s') : iqsRoundBits s ≤ iqsRoundBits s' := by
  unfold iqsRoundBits
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 13)

/-- `time` is monotone. -/
theorem time_mono (I : IncRankSpec) {s s' : ℕ} (h : s ≤ s') : time I s ≤ time I s' := by
  unfold time
  have h₁ := frontTime_mono I h h h h (roundBits_mono h)
  have h₂ := backTime_mono h (Nat.mul_le_mul h (by omega : s + 1 ≤ s' + 1))
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono (I : IncRankSpec) {s s' : ℕ} (h : s ≤ s') : alloc I s ≤ alloc I s' := by
  unfold alloc
  have h₁ := frontAlloc_mono I h h h h (roundBits_mono h)
  have h₂ := backAlloc_mono h h (Nat.mul_le_mul h (by omega : s + 1 ≤ s' + 1))
  omega

/-! ### The dispatch -/

/-- The empty list of vectors over `β` at `p = F`: the header `0, card β`. -/
theorem fVecListAt_nil {w : ℕ} {mem : ℕ → ℕ} {β : Type} [FinEnum β] {p F f : ℕ} (hp : p = F) (h0 : mem F = 0)
    (hk : mem (F + 1) = FinEnum.card β) (hf : F + 1 < f) : FVecListAt w mem p ([] : List (β → ℚ)) f := by
  subst hp
  exact ⟨by simpa using hf, h0, hk, fun j => j.elim0⟩

/-- **The dispatch.** For a result `r` of the rank increment at `pr` (`IncResAt`), the frontier `F`, `1` in `one` and
`card β` in `kc`, the program leaves in `pg` a list `certGensOf r` (`FVecListAt`): the list of the certificate, or an
empty list written at `F` (two cells). -/
theorem dispatch_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 448) {α β : Type} [Fintype α] [Fintype β] [FinEnum α]
    [FinEnum β] {d' : ℕ} {r : IncrementResult ℚ α β d'} {F : ℕ} (hf : x.regs frontier = F)
    (hone : x.regs one = 1) (hkc : x.regs kc = FinEnum.card β) (hr : IncResAt w x.mem (x.regs pr) r F)
    (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w dispatch x y 10 ∧ FVecListAt w y.mem (y.regs pg) (certGensOf r) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + 2 ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 448, j ≠ tg → j ≠ t → j ≠ pg → j ≠ frontier → y.regs j = x.regs j := by
  obtain ⟨Q, hQ⟩ : ∃ q, x.regs pr = q := ⟨_, rfl⟩
  rw [hQ] at hr
  have h1 : Fits w 1 := fits_one (by omega)
  have hF1 : Fits w (F + 1) := hfit.of_le (by omega)
  cases r with
  | certificate gens =>
    obtain ⟨hQF, h0, hL⟩ := hr
    have hQ1 : Fits w (Q + 1) := hfit.of_le (by omega)
    unfold dispatch
    wram_exec [hQ, h0, hone]
    exact ⟨by wram_simp [hQ, hf]; exact hL, by wram_simp [hf]; omega, by wram_simp [hf]; omega,
      fun a ha => by wram_simp, fun j b₁ b₂ b₃ b₄ => by wram_simp⟩
  | increment B =>
    obtain ⟨hQF, h1', -⟩ := hr
    unfold dispatch
    wram_exec [hQ, h1', hone, hf, hkc]
    exact ⟨fVecListAt_nil (F := F) (by wram_simp [hf]) (by wram_simp [hf]) (by wram_simp [hf, hkc])
        (by wram_simp [hf]; omega),
      by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun a ha => by wram_simp,
      fun j b₁ b₂ b₃ b₄ => by wram_simp⟩
  | failure =>
    obtain ⟨hQF, h2⟩ := hr
    unfold dispatch
    wram_exec [hQ, h2, hone, hf, hkc]
    exact ⟨fVecListAt_nil (F := F) (by wram_simp [hf]) (by wram_simp [hf]) (by wram_simp [hf, hkc])
        (by wram_simp [hf]; omega),
      by wram_simp [hf]; omega, by wram_simp [hf]; omega, fun a ha => by wram_simp,
      fun j b₁ b₂ b₃ b₄ => by wram_simp⟩

/-! ### The cast family, the blow-up matrix and the rank increment -/

set_option maxHeartbeats 1000000 in
/-- **The first half**: for the integer family `A` at `pa` (`IntMatFamilyAt`), the coefficients `X` at `px`
(`RatFamAt`), `d + 1` in `dd` and the trace bound of the rank increment at `β` (`IncRankTraceLE`, with `d' = 1`, `k = 0`),
the program writes the result of `incrementRank MaxMinorFinder.bareiss (blowupMatrix (castQ A) X)
(blowup (castQ A) (d + 1)) 1 []` (`IncResAt`) and leaves its address in `pr`. -/
theorem front_exec (I : IncRankSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 448) {p m n d f β : ℕ}
    {A : Fin p → Matrix (Fin m) (Fin n) ℤ} {X : Fin p → Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hd : x.regs dd = d + 1) (hA : IntMatFamilyAt w x.mem (x.regs pa) A f)
    (hX : RatFamAt w x.mem (x.regs px) X f)
    (hT : IncRankTraceLE (castQ A) (blowupMatrix (castQ A) X) 1 0 β)
    (hXb : ∀ i a b, ratBits (X i a b) ≤ β)
    (hfit : Fits w (f + frontAlloc I p m n d β)) :
    ∃ y, ExecWithin w (front I) x y (frontTime I p m n d β) ∧
      IncResAt w y.mem (y.regs pr)
        (incrementRank MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) (d + 1)) 1
          ((List.range 0).map (Nat.cast : ℕ → ℚ))) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + frontAlloc I p m n d β ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs one = 1 ∧ y.regs pa = x.regs pa ∧ y.regs px = x.regs px ∧ y.regs dd = d + 1 ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 := by
  obtain ⟨P, hP⟩ : ∃ q, x.regs pa = q := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ q, x.regs px = q := ⟨_, rfl⟩
  rw [hP] at hA ⊢
  rw [hPX] at hX ⊢
  unfold frontAlloc at hfit ⊢
  unfold frontTime
  have hBb : ∀ i a b, ratBits (castQ A i a b) ≤ β := hT.1
  have hBd : ∀ i a b, ratDigits w (castQ A i a b) ≤ β := fun i a b =>
    (iqs_ratDigits_le_ratBits hw _).trans (hBb i a b)
  have hXd : ∀ i a b, ratDigits w (X i a b) ≤ β := fun i a b => (iqs_ratDigits_le_ratBits hw _).trans (hXb i a b)
  have h1 : Fits w 1 := fits_one (by omega)
  unfold front
  -- the cast family
  wram_exec [hP, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (PadFamW.castExec hw (x₁.comap (natBank (k := 29) (n := 448) h29)) (P := P) (f := f) (A := A)
    (by show x₁.regs cFr = f; subst hx₁; wram_simp [hf])
    (by show x₁.regs cPa = P; subst hx₁; wram_simp [hP])
    (by show IntMatFamilyAt w x₁.mem P A f; rw [em₁]; exact hA)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hc₁, hlo₁, hhi₁, hmem₁, -⟩, hout₁⟩
  obtain ⟨Q₁, hQ₁⟩ : ∃ q, y₁.regs cRes = q := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs cFr = F := ⟨_, rfl⟩
  have hc₁' : RatFamAt w y₁.mem Q₁ (castQ A) F₁ := by rw [← hQ₁, ← hF₁]; exact hc₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + PadFamW.alloc p m n := by rw [← hF₁]; exact hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 448, 29 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
  have k₁ : y₁.regs pa = P ∧ y₁.regs px = PX ∧ y₁.regs dd = d + 1 ∧ y₁.regs beta = radix w ∧
      y₁.regs half = w / 2 ∧ y₁.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;>
      wram_simp [hP, hPX, hd, hbeta, hhalf]
  obtain ⟨k₁a, k₁x, k₁d, k₁β, k₁h, k₁o⟩ := k₁
  have hX₁ : RatFamAt w y₁.mem PX X F₁ := (hX.mono_mem fun a ha => hm₁ a ha).mono hlo₁'
  -- the blow-up matrix
  wram_exec [hQ₁, hF₁, k₁x, k₁β, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (BlowupMatW.exec hw (x₂.comap (natBank (k := 120) (n := 448) h120)) (B := castQ A) (X := X) (f := F₁)
    (β := β) (ℓ := β)
    (by show x₂.regs bBeta = radix w; subst hx₂; wram_simp [k₁β])
    (by show x₂.regs bHalf = w / 2; subst hx₂; wram_simp [k₁h])
    (by show x₂.regs bFr = F₁; subst hx₂; wram_simp [hF₁])
    (by show RatFamAt w x₂.mem (x₂.regs bPb) (castQ A) F₁; rw [em₂]; subst hx₂; wram_simp [hQ₁]; exact hc₁')
    (by show RatFamAt w x₂.mem (x₂.regs bPx) X F₁; rw [em₂]; subst hx₂; wram_simp [k₁x]; exact hX₁)
    hBb hBd hXb hXd (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hz₂, -, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ q, y₂.regs bRes = q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs bFr = F := ⟨_, rfl⟩
  have hz₂' : FMatAt w y₂.mem Q₂ (blowupMatrix (castQ A) X) F₂ := by rw [← hQ₂, ← hF₂]; exact hz₂
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + BlowupMatW.alloc p m n (d + 1) β β := by rw [← hF₂]; exact hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 448, 120 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ (by omega))
  have k₂ : y₂.regs pa = P ∧ y₂.regs px = PX ∧ y₂.regs dd = d + 1 ∧ y₂.regs beta = radix w ∧
      y₂.regs half = w / 2 ∧ y₂.regs one = 1 ∧ y₂.regs pc = Q₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)] <;> subst hx₂ <;>
      wram_simp [k₁a, k₁x, k₁d, k₁β, k₁h, k₁o, hQ₁]
  obtain ⟨k₂a, k₂x, k₂d, k₂β, k₂h, k₂o, k₂c⟩ := k₂
  have hc₂ : RatFamAt w y₂.mem Q₁ (castQ A) F₂ := (hc₁'.mono_mem fun a ha => hm₂ a ha).mono hlo₂'
  -- the rank increment
  wram_exec [hQ₂, hF₂, k₂c, k₂d, k₂β, k₂h]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (I.exec_rename (natBank h384) (natBank_injective _) hw x₃ (p := p) (m := m) (n := n) (d := d + 1)
    (d' := 1) (k := 0) (β := β) (F := F₂) (PB := Q₁) (PA := Q₂) (B := castQ A) (A₀ := blowupMatrix (castQ A) X)
    (by subst hx₃; wram_simp [k₂β]) (by subst hx₃; wram_simp [k₂h]) (by subst hx₃; wram_simp [hF₂])
    (by subst hx₃; wram_simp [k₂c]) (by subst hx₃; wram_simp [k₂d]) (by subst hx₃; wram_simp [hQ₂])
    (by subst hx₃; wram_simp) (by subst hx₃; wram_simp)
    (by rw [em₃]; exact hc₂) (by rw [em₃]; exact hz₂') hT (hfit.of_le (by omega)))
    with y₃ ⟨hr₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -, -, -, hout₃⟩
  obtain ⟨Q₃, hQ₃⟩ : ∃ q, y₃.regs (natBank h384 irRes) = q := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs (natBank h384 irFrontier) = F := ⟨_, rfl⟩
  have hr₃' : IncResAt w y₃.mem Q₃
      (incrementRank MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) (d + 1)) 1
        ((List.range 0).map (Nat.cast : ℕ → ℚ))) F₃ := by rw [← hQ₃, ← hF₃]; exact hr₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + I.time p m n (d + 1) 1 0 β := by rw [← hF₃]; exact hhi₃
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 448, 384 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq => hout₃ q fun i => natBank_ne _ hq i
  have hQ₃' : y₃.regs iRes = Q₃ := hQ₃
  have hF₃' : y₃.regs iFr = F₃ := hF₃
  have k₃ : y₃.regs pa = P ∧ y₃.regs px = PX ∧ y₃.regs dd = d + 1 ∧ y₃.regs beta = radix w ∧
      y₃.regs half = w / 2 ∧ y₃.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₃ _ (by decide)] <;> subst hx₃ <;>
      wram_simp [k₂a, k₂x, k₂d, k₂β, k₂h, k₂o]
  obtain ⟨k₃a, k₃x, k₃d, k₃β, k₃h, k₃o⟩ := k₃
  wram_exec [hQ₃', hF₃']
  exact ⟨by wram_simp [hQ₃', hF₃']; exact hr₃', by wram_simp [hF₃']; omega, by wram_simp [hF₃']; omega,
    fun a ha => by wram_simp; rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha],
    by wram_simp [k₃o], by wram_simp [k₃a], by wram_simp [k₃x], by wram_simp [k₃d], by wram_simp [k₃β],
    by wram_simp [k₃h]⟩

/-! ### The dispatch and the slices -/

set_option maxHeartbeats 1000000 in
/-- **The second half**: for a result `r` of the rank increment at `pr` (`IncResAt`), the integer family at `pa` with
`n` in its header and `d + 1` in `dd`, the program writes the slices `(certGensOf r).map (sliceMap 0)` (`FVecListAt`)
and leaves their address in `res`. -/
theorem back_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 448) {m n d F P : ℕ}
    {r : IncrementResult ℚ (Fin m × Fin (d + 1)) (Fin n × Fin (d + 1)) 1}
    (hf : x.regs frontier = F) (hone : x.regs one = 1) (hd : x.regs dd = d + 1) (hpa : x.regs pa = P)
    (hPF : P + 2 < F) (hn : x.mem (P + 2) = n) (hr : IncResAt w x.mem (x.regs pr) r F)
    (hfit : Fits w (F + backAlloc n d (certGensOf r).length)) :
    ∃ y, ExecWithin w back x y (backTime n (certGensOf r).length) ∧
      FVecListAt w y.mem (y.regs res) ((certGensOf r).map (sliceMap (K := ℚ) (n := Fin n) (0 : Fin (d + 1))))
        (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + backAlloc n d (certGensOf r).length ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs pa = P ∧ y.regs px = x.regs px ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  obtain ⟨PX, hPX⟩ : ∃ q, x.regs px = q := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ q, x.regs beta = q := ⟨_, rfl⟩
  obtain ⟨H₀, hH₀⟩ : ∃ q, x.regs half = q := ⟨_, rfl⟩
  rw [hPX, hB₀, hH₀]
  obtain ⟨N, hN⟩ : ∃ v, (certGensOf r).length = v := ⟨_, rfl⟩
  rw [hN] at hfit ⊢
  have hcn : FinEnum.card (Fin n) = n := finEnum_card_fin n
  have hcard : FinEnum.card (Fin n × Fin (d + 1)) = n * (d + 1) := finEnum_card_fin_prod n (d + 1)
  have e₁ : backTime n N = SliceW.time N (FinEnum.card (Fin n)) + 30 := by rw [hcn]; rfl
  have e₂ : backAlloc n d N = n * (d + 1) + 2 + SliceW.alloc N (FinEnum.card (Fin n)) := by rw [hcn]; rfl
  rw [e₁, e₂]
  rw [e₂] at hfit
  have h1 : Fits w 1 := fits_one (by omega)
  have hP1 : Fits w (P + 1) := hfit.of_le (by omega)
  have hP2 : Fits w (P + 2) := hfit.of_le (by omega)
  have hk : Fits w (n * (d + 1)) := hfit.of_le (by omega)
  unfold back
  wram_exec [hpa, hone, hn, hd]
  wram_call (dispatch_exec hw _ (r := r) (F := F) (by wram_simp [hf]) (by wram_simp [hone])
    (by wram_simp [hpa, hn, hd, hone]; exact hcard.symm) (by wram_simp; exact hr) (hfit.of_le (by omega)))
    with y₁ ⟨hL₁, hlo₁, hhi₁, hmem₁, hregs₁⟩
  obtain ⟨PG, hPG⟩ : ∃ q, y₁.regs pg = q := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ q, y₁.regs frontier = q := ⟨_, rfl⟩
  rw [hPG, hF₁] at hL₁
  rw [hF₁] at hlo₁ hhi₁
  have k₁ : y₁.regs nn = n ∧ y₁.regs dd = d + 1 ∧ y₁.regs pa = P ∧ y₁.regs px = PX ∧ y₁.regs beta = B₀ ∧
      y₁.regs half = H₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [hregs₁ _ (by decide) (by decide) (by decide) (by decide)] <;> wram_simp [hpa, hn, hd, hone, hPX, hB₀, hH₀]
  obtain ⟨k₁n, k₁d, k₁a, k₁x, k₁β, k₁h⟩ := k₁
  wram_exec [hPG, hF₁, k₁n, k₁d]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (SliceW.exec hw (x₂.comap (natBank (k := 18) (n := 448) h18)) (α := Fin n) (d := d) (PL := PG) (f := F₁)
    (L := certGensOf r)
    (by show x₂.regs sFr = F₁; subst hx₂; wram_simp [hF₁])
    (by show x₂.regs sPl = PG; subst hx₂; wram_simp [hPG])
    (by show x₂.regs sNn = FinEnum.card (Fin n); subst hx₂; wram_simp [k₁n]; exact hcn.symm)
    (by show x₂.regs sDd = d + 1; subst hx₂; wram_simp [k₁d])
    (by show FVecListAt w x₂.mem PG (certGensOf r) F₁; rw [em₂]; exact hL₁)
    (hfit.of_le (by rw [hN]; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hS₂, -, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ q, y₂.regs sRes = q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ q, y₂.regs sFr = q := ⟨_, rfl⟩
  have hS₂' : FVecListAt w y₂.mem Q₂ ((certGensOf r).map (sliceMap (K := ℚ) (n := Fin n) (0 : Fin (d + 1)))) F₂ := by
    rw [← hQ₂, ← hF₂]; exact hS₂
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + SliceW.alloc N (FinEnum.card (Fin n)) := by rw [← hF₂, ← hN]; exact hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 448, 18 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ (by omega))
  have k₂ : y₂.regs pa = P ∧ y₂.regs px = PX ∧ y₂.regs beta = B₀ ∧ y₂.regs half = H₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)] <;> subst hx₂ <;> wram_simp [k₁a, k₁x, k₁β, k₁h]
  obtain ⟨k₂a, k₂x, k₂β, k₂h⟩ := k₂
  have hQ₂' : y₂.regs sRes = Q₂ := hQ₂
  have hF₂' : y₂.regs sFr = F₂ := hF₂
  wram_exec [hQ₂', hF₂']
  exact ⟨by rw [hN]; omega, by wram_simp [hQ₂', hF₂']; exact hS₂', by wram_simp [hF₂']; omega,
    by wram_simp [hF₂']; omega,
    fun a ha => by wram_simp; rw [hm₂ a (by omega), hmem₁ a ha]; rfl, by wram_simp [k₂a], by wram_simp [k₂x],
    by wram_simp [k₂β], by wram_simp [k₂h]⟩

/-! ### The last step -/

set_option maxHeartbeats 1000000 in
/-- **The last step of the oracle on the word RAM.** For an integer family `A` at `pa` (`IntMatFamilyAt`) of size
`s = intMatFamilySize A` and the output `⟨d + 1, X⟩` of the main loop on `squarePad A` (`X` at `px`, `RatFamAt`;
`d + 1` in `dd`), the program writes the slices `(iqsCertGens MaxMinorFinder.bareiss A X).map (sliceMap 0)` of the
certificate list of the last rank increment (`FVecListAt`) and leaves their address in `res`, within `time I s`
instructions; the frontier stays in `[f, f + alloc I s]`. Memory below `f`, `pa`, `px`, the radix and `half` are
unchanged. -/
theorem exec (I : IncRankSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 448) {p m n d f : ℕ} {RU : RoundUpOpt ℚ}
    {A : Fin p → Matrix (Fin m) (Fin n) ℤ} {X : Fin p → Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hd : x.regs dd = d + 1) (hA : IntMatFamilyAt w x.mem (x.regs pa) A f)
    (hX : RatFamAt w x.mem (x.regs px) X f)
    (h : ncCertificate MaxMinorFinder.bareiss RU (squarePad A) = some ⟨d + 1, X⟩)
    (hfit : Fits w (f + alloc I (intMatFamilySize A))) :
    ∃ y, ExecWithin w (program I) x y (time I (intMatFamilySize A)) ∧
      FVecListAt w y.mem (y.regs res)
        ((Algorithm.iqsCertGens MaxMinorFinder.bareiss A X).map (sliceMap (K := ℚ) (n := Fin n) (0 : Fin (d + 1))))
        (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc I (intMatFamilySize A) ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs pa = x.regs pa ∧ y.regs px = x.regs px ∧ y.regs beta = radix w ∧ y.regs half = w / 2 := by
  have hI : MainLoopInv (squarePad A) (d + 1) X := mainLoopInv_of_ncCertificate_eq_some _ _ A h
  have hXb : ∀ i a b, ratBits (X i a b) ≤ iqsRoundBits (intMatFamilySize A) :=
    (iqsNcCertificate_bits MaxMinorFinder.bareiss RU A h).2.2
  have hT : IncRankTraceLE (castQ A) (blowupMatrix (castQ A) X) 1 0 (iqsRoundBits (intMatFamilySize A)) :=
    iqsFinal_incRank_trace A hI
  obtain ⟨-, hdle, -⟩ := iqsFinal_params A hI
  have hs := add_le_intMatFamilySize A
  have hcg := iqsCertGens_eq_certGensOf_any MaxMinorFinder.bareiss A X 1 ((List.range 0).map (Nat.cast : ℕ → ℚ))
  have hlen := length_iqsCertGens_le MaxMinorFinder.bareiss A X
  rw [hcg] at hlen
  rw [hcg]
  obtain ⟨s, hsd⟩ : ∃ v, intMatFamilySize A = v := ⟨_, rfl⟩
  rw [hsd] at hfit hs hXb hT ⊢
  have hA' := hA
  obtain ⟨hPf, -, -, hmn, -⟩ := hA'
  have hN : (certGensOf (incrementRank MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) (d + 1)) 1
      ((List.range 0).map (Nat.cast : ℕ → ℚ)))).length ≤ s * (s + 1) := by
    refine hlen.trans ?_
    calc m * (d + 1) + n * (d + 1) = (m + n) * (d + 1) := by ring
      _ ≤ s * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hft := frontTime_mono I (p := p) (m := m) (n := n) (d := d) (p' := s) (m' := s) (n' := s) (D := s) (β := iqsRoundBits s) (β' := iqsRoundBits s)
    (by omega) (by omega) (by omega) (by omega) le_rfl
  have hfa := frontAlloc_mono I (p := p) (m := m) (n := n) (d := d) (p' := s) (m' := s) (n' := s) (D := s) (β := iqsRoundBits s) (β' := iqsRoundBits s)
    (by omega) (by omega) (by omega) (by omega) le_rfl
  have hbt := backTime_mono (n := n) (n' := s) (by omega) hN
  have hba := backAlloc_mono (n := n) (d := d) (n' := s) (d' := s) (by omega) (by omega) hN
  unfold time
  unfold alloc at hfit ⊢
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (front_exec I hw x hbeta hhalf hf hd hA hX hT hXb (hfit.of_le (by omega)))
    with y₁ ⟨hr₁, hlo₁, hhi₁, hmem₁, ho₁, ha₁, hx₁, hd₁, hb₁, hh₁⟩
  wram_call (back_exec hw y₁ (F := y₁.regs frontier) (P := x.regs pa) rfl ho₁ hd₁ ha₁ (by omega)
    (by rw [hmem₁ _ (by omega)]; exact hmn) hr₁ (hfit.of_le (by omega)))
    with y₂ ⟨hS₂, hlo₂, hhi₂, hmem₂, ha₂, hx₂, hb₂, hh₂⟩
  exact ⟨by omega, hS₂, by omega, by omega, fun a ha => by rw [hmem₂ a (by omega), hmem₁ a ha], ha₂,
    by rw [hx₂, hx₁], by rw [hb₂, hb₁], by rw [hh₂, hh₁]⟩

end FinalStepW

end ShortestVectorLIP.WordRAM.IqsW
