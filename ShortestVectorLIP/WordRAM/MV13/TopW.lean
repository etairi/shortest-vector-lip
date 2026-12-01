import ShortestVectorLIP.WordRAM.MV13.MainW
import ShortestVectorLIP.WordRAM.MV13.IndepW

/-!
# [MV13] on the word RAM, XV: the oracle `mv13Run`

The program computing `MV13.mv13Run B` ([MV13, Algorithm 3] behind the test of linear
independence) on an integer table of `B`: it reads `k` and `m` from the header, runs the test
`linIndepTest B` (`IndepW`), and then

* writes the table of the empty list (`OutW` with `V = []`) when the rows are dependent or
  `k = 0` (`mv13Run B = []`, resp. `voronoiLevels (lllInt B) 0 = []`);
* runs `VoronoiCell` (`MainW`) otherwise.

It proves no numbered lemma of the paper.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open ShortestVectorLIP.MV13
open ShortestVectorLIP.LLL (lllInt maxNormSq)

variable {m : ℕ}

namespace TopW

/-! ### Registers -/

/-- `IndepW.pa` in the bank. -/
abbrev iPa : Fin 400 := 150
/-- `IndepW.beta` in the bank. -/
abbrev iBeta : Fin 400 := 151
/-- `IndepW.half` in the bank. -/
abbrev iHalf : Fin 400 := 152
/-- `IndepW.frontier` in the bank. -/
abbrev iFrontier : Fin 400 := 153
/-- `IndepW.flag` in the bank. -/
abbrev iFlag : Fin 400 := 154
/-- `MainW.pa` in the bank. -/
abbrev mPa : Fin 400 := 330
/-- `MainW.beta` in the bank. -/
abbrev mBeta : Fin 400 := 331
/-- `MainW.half` in the bank. -/
abbrev mHalf : Fin 400 := 332
/-- `MainW.frontier` in the bank. -/
abbrev mFrontier : Fin 400 := 333
/-- `MainW.res` in the bank. -/
abbrev mRes : Fin 400 := 334
/-- `MainW.kk` in the bank. -/
abbrev mKk : Fin 400 := 335
/-- `MainW.mm` in the bank. -/
abbrev mMm : Fin 400 := 336
/-- `OutW.pl` in the bank. -/
abbrev oPl : Fin 400 := 30
/-- `OutW.nl` in the bank. -/
abbrev oNl : Fin 400 := 31
/-- `OutW.len` in the bank. -/
abbrev oLen : Fin 400 := 32
/-- `OutW.frontier` in the bank. -/
abbrev oFrontier : Fin 400 := 33
/-- `OutW.res` in the bank. -/
abbrev oRes : Fin 400 := 34
/-- Input: the basis table (preserved). -/
abbrev pa : Fin 400 := 380
/-- The radix (preserved). -/
abbrev beta : Fin 400 := 381
/-- `w / 2` (preserved). -/
abbrev half : Fin 400 := 382
/-- The frontier. -/
abbrev frontier : Fin 400 := 383
/-- Output: the table of the relevant vectors. -/
abbrev res : Fin 400 := 384
/-- The number `k` of rows. -/
abbrev kk : Fin 400 := 385
/-- The number `m` of columns. -/
abbrev mm : Fin 400 := 386
/-- The result of the test of linear independence. -/
abbrev flag : Fin 400 := 387
/-- Scratch address. -/
abbrev t : Fin 400 := 388
/-- Constant one. -/
abbrev one : Fin 400 := 389
/-- Constant zero. -/
abbrev zero : Fin 400 := 390

/-- A register of the program (`≥ 380`) is not in the bank. -/
theorem bank_ne {q : Fin 400} (hq : 380 ≤ q.val) :
    q ≠ iPa ∧ q ≠ iBeta ∧ q ≠ iHalf ∧ q ≠ iFrontier ∧ q ≠ mPa ∧ q ≠ mBeta ∧ q ≠ mHalf ∧
      q ≠ mFrontier ∧ q ≠ mKk ∧ q ≠ mMm ∧ q ≠ oPl ∧ q ≠ oNl ∧ q ≠ oLen ∧ q ≠ oFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-! ### The program -/

/-- The table of the empty list. -/
def empty : Code .standard 400 := ram[
  oPl ← frontier; oNl ← zero; oLen ← mm; oFrontier ← frontier;
  ⟪OutW.program.rename (natBank (by norm_num))⟫;
  frontier ← oFrontier; res ← oRes ]

/-- **The oracle `mv13Run`** on the word RAM. -/
def program (S : CvppSpec) (VS : VFilterSpec) : Code .standard 400 := ram[
  one ← #1; zero ← #0;
  kk ← *pa; t ← pa + one; mm ← *t;
  iPa ← pa; iBeta ← beta; iHalf ← half; iFrontier ← frontier;
  ⟪IndepW.program.rename (natBank (by norm_num))⟫;
  frontier ← iFrontier; flag ← iFlag;
  if flag = zero then [ ⟪empty⟫ ] else [
    if kk = zero then [ ⟪empty⟫ ] else [
      mPa ← pa; mBeta ← beta; mHalf ← half; mFrontier ← frontier; mKk ← kk; mMm ← mm;
      ⟪(MainW.program S VS).rename (natBank (by norm_num))⟫;
      frontier ← mFrontier; res ← mRes ] ] ]

/-- An upper bound of `MainW.time` for `L' ≤ L''` and `|V_k| ≤ NV''`. -/
def mainTime (S : CvppSpec) (VS : VFilterSpec) (k m L L'' K NV'' : ℕ) : ℕ :=
  LLLIntW.time k m L + LLLIntW.time k m L'' + ConstsW.time m + V1W.time m K +
    LevelsW.time S VS m k K + OutW.time NV'' m + 100

/-- An upper bound of `MainW.alloc` for `L' ≤ L''` and `|V_k| ≤ NV''`. -/
def mainAlloc (S : CvppSpec) (VS : VFilterSpec) (k m L L'' K NV'' : ℕ) : ℕ :=
  LLLIntW.alloc k m L + LLLIntW.alloc k m L'' + (k + 3 * (k * (k - 1)) * L'') + (m + 10) +
    V1W.alloc m K + LevelsW.alloc S VS m k K + OutW.time NV'' m

/-- `OutW.time` is monotone in the length of the list. -/
theorem outW_time_mono {n n' m : ℕ} (h : n ≤ n') : OutW.time n m ≤ OutW.time n' m := by
  unfold OutW.time
  have := Nat.mul_le_mul_right (7 * m + 16) h
  omega

/-- `MainW.time` is at most `mainTime`. -/
theorem mainTime_le (S : CvppSpec) (VS : VFilterSpec) {k m L L' L'' K NV NV'' : ℕ}
    (hL : L' ≤ L'') (hNV : NV ≤ NV'') :
    MainW.time S VS k m L L' K NV ≤ mainTime S VS k m L L'' K NV'' := by
  have h1 : MainW.setupTime k m L' ≤ LLLIntW.time k m L' := by
    unfold MainW.setupTime LLLIntW.time; omega
  have h2 : LLLIntW.time k m L' ≤ LLLIntW.time k m L'' :=
    LLLIntW.timeGen_mono (n := k) (m := m) (p := k - 1) le_rfl le_rfl hL le_rfl
  have h3 := outW_time_mono (m := m) hNV
  unfold MainW.time mainTime
  omega

/-- `MainW.alloc` is at most `mainAlloc`. -/
theorem mainAlloc_le (S : CvppSpec) (VS : VFilterSpec) {k m L L' L'' K NV NV'' : ℕ}
    (hL : L' ≤ L'') (hNV : NV ≤ NV'') :
    MainW.alloc S VS k m L L' K NV ≤ mainAlloc S VS k m L L'' K NV'' := by
  have h1 : MainW.setupAlloc k m L' ≤ LLLIntW.alloc k m L' := by
    unfold MainW.setupAlloc LLLIntW.alloc; omega
  have h2 : LLLIntW.alloc k m L' ≤ LLLIntW.alloc k m L'' :=
    LLLIntW.allocGen_mono (n := k) (m := m) (p := k - 1) le_rfl le_rfl hL le_rfl
  have h3 := outW_time_mono (m := m) hNV
  have h4 : 3 * (k * (k - 1)) * L' ≤ 3 * (k * (k - 1)) * L'' := Nat.mul_le_mul_left _ hL
  unfold MainW.alloc mainAlloc
  omega

/-- **The instruction bound**, for `k` rows, `m` columns, `s = intMatSize B`, the bit length `L`
of `B`, bounds `L''` on the bit length of `lllInt B` and `NV''` on `|V_k|`, and the bit bound `K`.
-/
def time (S : CvppSpec) (VS : VFilterSpec) (k m s L L'' K NV'' : ℕ) : ℕ :=
  IndepW.time s + OutW.time 0 m + mainTime S VS k m L L'' K NV'' + 40

/-- **The cells allocated.** -/
def alloc (S : CvppSpec) (VS : VFilterSpec) (k m s L L'' K NV'' : ℕ) : ℕ :=
  IndepW.time s + OutW.time 0 m + mainAlloc S VS k m L L'' K NV''

/-- **`empty` on the word RAM**: the table of the empty list of vectors of length `m`. -/
theorem empty_exec {w : ℕ} (y : Data 400) {F : ℕ} (hf : y.regs frontier = F)
    (hzero : y.regs zero = 0) (hmm : y.regs mm = m) (hfit : Fits w (F + OutW.time 0 m)) :
    ∃ y', ExecWithin w empty y y' (OutW.time 0 m + 6) ∧
      IntVecListAt w y'.mem (y'.regs res) ([] : List (Fin m → ℤ)) (y'.regs frontier) ∧
      F ≤ y'.regs frontier ∧ y'.regs frontier ≤ F + OutW.time 0 m ∧
      (∀ a < F, y'.mem a = y.mem a) ∧
      ∀ q : Fin 400, 380 ≤ q.val → q ≠ frontier → q ≠ res → y'.regs q = y.regs q := by
  unfold empty
  wram_exec [hf, hzero, hmm]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (OutW.exec_rename (natBank (k := 40) (n := 400) (by norm_num)) (natBank_injective _)
    y₁ (m := m) (F := F) (P := F) (V := ([] : List (Fin m → ℤ)))
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp; rfl)
    (by subst hy₁; wram_simp) (VNListAt.nil le_rfl) hfit)
    with y₂ ⟨hres₂, hF₂lo, hF₂hi, hm₂, -, -, -, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs oFrontier = F' := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ : ∃ p, y₂.regs oRes = p := ⟨_, rfl⟩
  have hres₂' : IntVecListAt w y₂.mem PR ([] : List (Fin m → ℤ)) F₂ := by
    have h : IntVecListAt w y₂.mem (y₂.regs oRes) ([] : List (Fin m → ℤ)) (y₂.regs oFrontier) :=
      hres₂
    rw [hPR, hF₂e] at h; exact h
  replace hF₂lo : F ≤ F₂ := hF₂e ▸ hF₂lo
  replace hF₂hi : F₂ ≤ F + OutW.time 0 m := hF₂e ▸ hF₂hi
  have hl0 : ([] : List (Fin m → ℤ)).length = 0 := rfl
  rw [hl0] at *
  wram_exec [hF₂e, hPR]
  refine ⟨by wram_simp; exact hres₂', by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hm₂ a ha, em₁], fun q hq h₁ h₂ => ?_⟩
  wram_simp
  rw [hout₂ q (natBank_ne _ (by omega))]; subst hy₁
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄⟩ := bank_ne hq
  wram_simp

set_option maxHeartbeats 4000000 in
/-- **The oracle `mv13Run` on the word RAM.** For an integer table of `B` (`k` rows, `m` columns)
at `pa` below the frontier `F`, with the codes `S`, `VS` and a bit bound `K` with
`2 Qbd k N < 2 ^ K` (`N = maxNormSq B`), the program leaves in `res` an integer table of
`mv13Run B`, within `time` instructions and `alloc` cells. Memory below `F` and the registers `pa`,
`beta`, `half` are unchanged. -/
theorem exec (S : CvppSpec) (VS : VFilterSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 400)
    {F K k L'' NV'' : ℕ} {B : Matrix (Fin k) (Fin m) ℤ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpa : IntMatTableAt w x.mem (x.regs pa) B F) (hK : 2 * Qbd k (maxNormSq B) < 2 ^ K)
    (hL'' : LinearIndependent ℤ B → Nat.log 2 (maxNormSq (lllInt B)) + 1 ≤ L'')
    (hNV'' : LinearIndependent ℤ B → (voronoiLevels (lllInt B) k).length ≤ NV'')
    (hfit : Fits w (F + alloc S VS k m (intMatSize B) (Nat.log 2 (maxNormSq B) + 1) L'' K NV'')) :
    ∃ y, ExecWithin w (program S VS) x y (time S VS k m (intMatSize B)
        (Nat.log 2 (maxNormSq B) + 1) L'' K NV'') ∧
      IntVecListAt w y.mem (y.regs res) (mv13Run B) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + alloc S VS k m (intMatSize B) (Nat.log 2 (maxNormSq B) + 1) L'' K NV'' ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      y.regs pa = x.regs pa ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half := by
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs pa = p := ⟨_, rfl⟩
  rw [hPA] at hpa
  have hdims : x.mem PA = k ∧ x.mem (PA + 1) = m ∧ PA + 2 ≤ F := by
    obtain ⟨T, ⟨-, hsz, hr, hc, -⟩, hk', hm', -⟩ := hpa
    exact ⟨hr.trans hk', hc.trans hm', by omega⟩
  obtain ⟨hmk, hmm, hPA2⟩ := hdims
  have hal : alloc S VS k m (intMatSize B) (Nat.log 2 (maxNormSq B) + 1) L'' K NV'' =
      IndepW.time (intMatSize B) + OutW.time 0 m +
        mainAlloc S VS k m (Nat.log 2 (maxNormSq B) + 1) L'' K NV'' := rfl
  have h1 : Fits w 1 := fits_one (by omega)
  have hfPA : Fits w (PA + 1) := hfit.of_le (by omega)
  unfold program
  wram_exec [hPA, hmk, hmm, hbeta, hhalf, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  -- the test of linear independence
  wram_call (IndepW.exec_rename (natBank (k := 160) (n := 400) (by norm_num))
    (natBank_injective _) hw y₁ (F := F) (B := B) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp; exact hpa)
    (hfit.of_le (by omega)))
    with y₂ ⟨hflag₂, hF₂lo, hF₂hi, hm₂, -, -, -, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs iFrontier = F' := ⟨_, rfl⟩
  replace hflag₂ : y₂.regs iFlag = if linIndepTest B then 1 else 0 := hflag₂
  replace hF₂lo : F ≤ F₂ := hF₂e ▸ hF₂lo
  replace hF₂hi : F₂ ≤ F + IndepW.time (intMatSize B) := hF₂e ▸ hF₂hi
  have hm₂' : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have k₂ : ∀ q : Fin 400, 380 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (by omega))
  have k₂' : ∀ q : Fin 400, 380 ≤ q.val → q ≠ one → q ≠ zero → q ≠ kk → q ≠ t → q ≠ mm →
      y₂.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
    rw [k₂ q hq]; subst hy₁
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄⟩ := bank_ne hq
    wram_simp
  have k₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by decide)]; subst hy₁; wram_simp
  have k₂kk : y₂.regs kk = k := by rw [k₂ kk (by decide)]; subst hy₁; wram_simp
  have k₂mm : y₂.regs mm = m := by rw [k₂ mm (by decide)]; subst hy₁; wram_simp
  have hpaF₂ : IntMatTableAt w y₂.mem PA B F₂ := (hpa.mono_mem hm₂').mono hF₂lo
  -- the frame of the branches
  have hfin : ∀ y : Data 400, (∀ q : Fin 400, 380 ≤ q.val → q ≠ frontier → q ≠ res →
      q ≠ flag → y.regs q = y₂.regs q) →
      y.regs pa = x.regs pa ∧ y.regs beta = x.regs beta ∧ y.regs half = x.regs half :=
    fun y hy => ⟨by rw [hy pa (by decide) (by decide) (by decide) (by decide),
      k₂' pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
      by rw [hy beta (by decide) (by decide) (by decide) (by decide),
        k₂' beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
      by rw [hy half (by decide) (by decide) (by decide) (by decide),
        k₂' half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
  by_cases hli : linIndepTest B = true
  · replace hflag₂ : y₂.regs iFlag = 1 := by rw [hflag₂]; simp [hli]
    have hB : LinearIndependent ℤ B := (linIndepTest_iff B).mp hli
    have hrun : mv13Run B = voronoiLevels (lllInt B) k := by
      simp [mv13Run, hli, voronoiCellZ]
    rw [hrun]
    by_cases hk0 : k = 0
    · -- `k = 0`: the empty list
      subst hk0
      have hnil : voronoiLevels (lllInt B) 0 = [] := rfl
      rw [hnil]
      wram_exec [hF₂e, hflag₂, k₂zero, k₂kk]
      refine WP.name fun y₃ hy₃ => ?_
      refine WP.of_spec (empty_exec y₃ (F := F₂) (m := m) (by subst hy₃; wram_simp [hF₂e])
        (by subst hy₃; wram_simp [k₂zero]) (by subst hy₃; wram_simp [k₂mm])
        (hfit.of_le (by omega))) ?_
      intro y₄ ⟨hres₄, hF₄lo, hF₄hi, hm₄, hr₄⟩
      have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
      refine ⟨by unfold time; omega, hres₄, by omega, by rw [hal]; omega,
        fun a ha => by rw [hm₄ a (by omega), em₃, hm₂' a ha],
        hfin y₄ (fun q hq h₁ h₂ h₃ => by rw [hr₄ q hq h₁ h₂]; subst hy₃; wram_simp)⟩
    · -- `k ≥ 1`: `VoronoiCell`
      have hk : 1 ≤ k := by omega
      have hmt := mainTime_le S VS (k := k) (m := m) (L := Nat.log 2 (maxNormSq B) + 1) (K := K)
        (hL'' hB) (hNV'' hB)
      have hma := mainAlloc_le S VS (k := k) (m := m) (L := Nat.log 2 (maxNormSq B) + 1) (K := K)
        (hL'' hB) (hNV'' hB)
      wram_exec [hF₂e, hflag₂, k₂zero, k₂kk, hk0, k₂mm,
        k₂' pa (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPA,
        k₂' beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hbeta,
        k₂' half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
      refine WP.name fun y₃ hy₃ => ?_
      have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
      wram_call (MainW.exec_rename S VS (natBank (k := 360) (n := 400) (by norm_num))
        (natBank_injective _) hw y₃ (F := F₂) (K := K) (k := k) (B := B) hB hk
        (by subst hy₃; wram_simp) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
        (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
        (by subst hy₃; wram_simp; exact hpaF₂) hK (hfit.of_le (by omega)))
        with y₄ ⟨hres₄, hF₄lo, hF₄hi, hm₄, -, hout₄⟩
      obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs mFrontier = F' := ⟨_, rfl⟩
      obtain ⟨PR, hPR⟩ : ∃ p, y₄.regs mRes = p := ⟨_, rfl⟩
      have hres₄' : IntVecListAt w y₄.mem PR (voronoiLevels (lllInt B) k) F₄ := by
        have h : IntVecListAt w y₄.mem (y₄.regs mRes) (voronoiLevels (lllInt B) k)
            (y₄.regs mFrontier) := hres₄
        rw [hPR, hF₄e] at h; exact h
      replace hF₄lo : F₂ ≤ F₄ := hF₄e ▸ hF₄lo
      replace hF₄hi : F₄ ≤ F₂ + MainW.alloc S VS k m (Nat.log 2 (maxNormSq B) + 1)
          (Nat.log 2 (maxNormSq (lllInt B)) + 1) K (voronoiLevels (lllInt B) k).length :=
        hF₄e ▸ hF₄hi
      wram_exec [hF₄e, hPR]
      refine ⟨by unfold time; omega, by wram_simp; exact hres₄', by wram_simp; omega,
        by wram_simp; rw [hal]; omega,
        fun a ha => by wram_simp; rw [hm₄ a (by omega), em₃, hm₂' a ha],
        hfin _ (fun q hq h₁ h₂ h₃ => ?_)⟩
      wram_simp
      rw [hout₄ q (natBank_ne _ (by omega))]; subst hy₃
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄⟩ := bank_ne hq
      wram_simp
  · -- linearly dependent rows: the empty list
    replace hflag₂ : y₂.regs iFlag = 0 := by rw [hflag₂]; simp [hli]
    have hrun : mv13Run B = [] := by simp [mv13Run, hli]
    rw [hrun]
    wram_exec [hF₂e, hflag₂, k₂zero]
    refine WP.name fun y₃ hy₃ => ?_
    refine WP.of_spec (empty_exec y₃ (F := F₂) (m := m) (by subst hy₃; wram_simp [hF₂e])
      (by subst hy₃; wram_simp [k₂zero]) (by subst hy₃; wram_simp [k₂mm])
      (hfit.of_le (by omega))) ?_
    intro y₄ ⟨hres₄, hF₄lo, hF₄hi, hm₄, hr₄⟩
    have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
    refine ⟨by unfold time; omega, hres₄, by omega, by rw [hal]; omega,
      fun a ha => by rw [hm₄ a (by omega), em₃, hm₂' a ha],
      hfin y₄ (fun q hq h₁ h₂ h₃ => by rw [hr₄ q hq h₁ h₂]; subst hy₃; wram_simp)⟩

end TopW

end ShortestVectorLIP.WordRAM.MV13W
