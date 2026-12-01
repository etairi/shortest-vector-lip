import ShortestVectorLIP.WordRAM.IQS.EvDecSem
import ShortestVectorLIP.WordRAM.IQS.CycField
import ShortestVectorLIP.WordRAM.IQS.Specs

/-!
# [IQS18] on the word RAM: the evaluation at a grid point, the steps

Stage S5.3 of milestone M8, the word-RAM implementation of the oracle `Algorithm.iqsShrunkSubspaceOracle`, which
replaces the cited result [FSG23] behind Lemma 7 of the paper. The program `EvW` (`IQS/EvMain.lean`) computes the
matrix `iqsEvMat mode B d Y c a b` of the rank tests of [IQS17] Algorithm 1 in the registers of `EvSpec`. This module
gives its steps on `256` registers, each with its contract. It proves no numbered lemma of the paper.

* `stepField`: `φ(d)` and the table of the powers of `ζ_d` (`CycFieldW`);
* `stepRat src dst`: the word in `src` as a rational (`RatOfWordW`), its address into `dst`;
* `stepPow`: the vectors `(a^k)_{k<d}` and `(a^k b)_{k<d}` (`PowW`);
* `stepDBP`: the rational `d a^{d−1} b` (`RatMul`);
* `stepDZ src`: two cells with the address in `src` and the address of `0`;
* `stepK`: the header `p, m, n` of `B` and the values of the codes (`KTabW`);
* `stepTab mode`: the context of the decoder and the flat matrix of the sums (`TabW`);
* `stepReg`: the flat block regular representation (`RegRepW`).

## Registers

The steps call their programs in banks of low registers (`0 … 199`); the step registers are `200 … 239`, the roles of
`EvSpec` are `240 … 250`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace RatVec

namespace EvW

/-! ### Registers -/

/-- `d` of `CycFieldW` (bank register `CycFieldW.dd`). -/
abbrev fDd : Fin 256 := 112
/-- The radix of `CycFieldW`. -/
abbrev fBeta : Fin 256 := 113
/-- The half width of `CycFieldW`. -/
abbrev fHalf : Fin 256 := 114
/-- The frontier of `CycFieldW`. -/
abbrev fFr : Fin 256 := 115
/-- The table of `CycFieldW`. -/
abbrev fRes : Fin 256 := 116
/-- `φ(d)` of `CycFieldW`. -/
abbrev fPhi : Fin 256 := 117
/-- The word of `RatOfWordW`. -/
abbrev wVv : Fin 256 := 20
/-- The radix of `RatOfWordW`. -/
abbrev wBeta : Fin 256 := 21
/-- The frontier of `RatOfWordW`. -/
abbrev wFr : Fin 256 := 22
/-- The result of `RatOfWordW`. -/
abbrev wRes : Fin 256 := 23
/-- The vector `(a^k)_k` of `PowW`. -/
abbrev pRpw : Fin 256 := 84
/-- The rational `a` of `PowW`. -/
abbrev pPa : Fin 256 := 96
/-- The rational `b` of `PowW`. -/
abbrev pPb : Fin 256 := 97
/-- `d` of `PowW`. -/
abbrev pDd : Fin 256 := 98
/-- The radix of `PowW`. -/
abbrev pBeta : Fin 256 := 99
/-- The half width of `PowW`. -/
abbrev pHalf : Fin 256 := 100
/-- The frontier of `PowW`. -/
abbrev pFr : Fin 256 := 101
/-- The first factor of `RatMul`. -/
abbrev mPa : Fin 256 := 57
/-- The second factor of `RatMul`. -/
abbrev mPb : Fin 256 := 58
/-- The radix of `RatMul`. -/
abbrev mBeta : Fin 256 := 59
/-- The half width of `RatMul`. -/
abbrev mHalf : Fin 256 := 60
/-- The frontier of `RatMul`. -/
abbrev mFr : Fin 256 := 61
/-- The result of `RatMul`. -/
abbrev mRes : Fin 256 := 62
/-- The result of `KTabW`. -/
abbrev kRes : Fin 256 := 31
/-- The number of words of `KTabW`. -/
abbrev kQq : Fin 256 := 32
/-- The words of `KTabW`. -/
abbrev kPw : Fin 256 := 33
/-- The radix of `KTabW`. -/
abbrev kBeta : Fin 256 := 34
/-- The frontier of `KTabW`. -/
abbrev kFr : Fin 256 := 35
/-- `N` of `SumProdW`. -/
abbrev sNn : Fin 256 := 108
/-- `k` of `SumProdW`. -/
abbrev sKk : Fin 256 := 109
/-- The radix of `SumProdW`. -/
abbrev sBeta : Fin 256 := 116
/-- The half width of `SumProdW`. -/
abbrev sHalf : Fin 256 := 117
/-- The frontier of `SumProdW` and `TabW`. -/
abbrev sFr : Fin 256 := 118
/-- `M` of `TabW`. -/
abbrev tMM : Fin 256 := 121
/-- `R` of `TabW`. -/
abbrev tRR : Fin 256 := 122
/-- `C` of `TabW`. -/
abbrev tCC : Fin 256 := 123
/-- `φ(d)` of `TabW`. -/
abbrev tPh : Fin 256 := 124
/-- The matrix of `TabW`. -/
abbrev tBase : Fin 256 := 125
/-- Context `d`. -/
abbrev xD : Fin 256 := 130
/-- Context `n`. -/
abbrev xN : Fin 256 := 131
/-- Context `n d`. -/
abbrev xND : Fin 256 := 132
/-- Context `d²`. -/
abbrev xDD : Fin 256 := 133
/-- Context `d − 1`. -/
abbrev xDm1 : Fin 256 := 134
/-- Context `d + 1`. -/
abbrev xDp1 : Fin 256 := 135
/-- Context: the family `B`. -/
abbrev xPB : Fin 256 := 136
/-- Context: the family `Y`. -/
abbrev xPY : Fin 256 := 137
/-- Context: the code words. -/
abbrev xPC : Fin 256 := 138
/-- Context: the powers of `a`. -/
abbrev xPW : Fin 256 := 139
/-- Context: the values of the codes. -/
abbrev xK : Fin 256 := 140
/-- Context: the two cells. -/
abbrev xDZ : Fin 256 := 141
/-- Context: the rational `1`. -/
abbrev xONE : Fin 256 := 142
/-- Context: the table. -/
abbrev xT : Fin 256 := 143
/-- The table of `RegRepW`. -/
abbrev rPt : Fin 256 := 144
/-- The matrix of `RegRepW`. -/
abbrev rPe : Fin 256 := 145
/-- The radix of `RegRepW`. -/
abbrev rBeta : Fin 256 := 146
/-- The half width of `RegRepW`. -/
abbrev rHalf : Fin 256 := 147
/-- The frontier of `RegRepW`. -/
abbrev rFr : Fin 256 := 148
/-- The result of `RegRepW`. -/
abbrev rRes : Fin 256 := 149
/-- The table of the powers of `ζ_d`. -/
abbrev sT : Fin 256 := 200
/-- `φ(d)`. -/
abbrev sPhi : Fin 256 := 201
/-- The rational `0`. -/
abbrev sZero : Fin 256 := 202
/-- The rational `1`. -/
abbrev sOne : Fin 256 := 203
/-- The rational `a`. -/
abbrev sA : Fin 256 := 204
/-- The rational `b`. -/
abbrev sB : Fin 256 := 205
/-- The rational `d`. -/
abbrev sD : Fin 256 := 206
/-- The powers of `a`. -/
abbrev sPW : Fin 256 := 207
/-- The rational `d a^{d−1} b`. -/
abbrev sDBP : Fin 256 := 208
/-- The two cells. -/
abbrev sDZ : Fin 256 := 209
/-- The values of the codes. -/
abbrev sK : Fin 256 := 210
/-- `p`. -/
abbrev sP : Fin 256 := 211
/-- `m`. -/
abbrev sM : Fin 256 := 212
/-- `n`. -/
abbrev sN : Fin 256 := 213
/-- The flat matrix. -/
abbrev sE : Fin 256 := 214
/-- Scratch. -/
abbrev ta : Fin 256 := 215
/-- The number `N` of terms. -/
abbrev sNum : Fin 256 := 216
/-- Constant one. -/
abbrev kone : Fin 256 := 217
/-- Constant zero. -/
abbrev kzero : Fin 256 := 218

/-- The bank of `CycFieldW`. -/
theorem h128 : 128 ≤ 256 := by norm_num
/-- The bank of `RatOfWordW`. -/
theorem h24 : 24 ≤ 256 := by norm_num
/-- The bank of `PowW`. -/
theorem h112 : 112 ≤ 256 := by norm_num
/-- The bank of `RatMul`. -/
theorem h77 : 77 ≤ 256 := by norm_num
/-- The bank of `KTabW`. -/
theorem h40 : 40 ≤ 256 := by norm_num
/-- The bank of `TabW`. -/
theorem h200 : 200 ≤ 256 := by norm_num
/-- The bank of `RegRepW`. -/
theorem h160 : 160 ≤ 256 := by norm_num

/-! ### The field -/

/-- **`φ(d)` and the table of the powers of `ζ_d`.** -/
def stepField : Code .standard 256 := ram[
  fDd ← evD; fBeta ← evBeta; fHalf ← evHalf; fFr ← evFrontier;
  ⟪CycFieldW.program.rename (natBank h128)⟫;
  sT ← fRes; sPhi ← fPhi; evFrontier ← fFr ]

/-- **The field step.** -/
theorem stepField_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 256) {d F : ℕ} (hd : 0 < d)
    (hD : x.regs evD = d) (hbeta : x.regs evBeta = radix w) (hhalf : x.regs evHalf = w / 2)
    (hF : x.regs evFrontier = F) (hfit : Fits w (F + CycFieldW.time d)) :
    ∃ y, ExecWithin w stepField x y (CycFieldW.time d + 7) ∧
      F ≤ y.regs sT ∧ ZTabAt w y.mem (y.regs sT) d (y.regs evFrontier) ∧ y.regs sPhi = d.totient ∧
      F ≤ y.regs evFrontier ∧ y.regs evFrontier ≤ F + CycFieldW.time d ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 256, 200 ≤ q.val → q ≠ sT → q ≠ sPhi → q ≠ evFrontier → y.regs q = x.regs q := by
  unfold stepField
  wram_exec [hD, hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have g_d : x₁.regs fDd = d := by subst hx₁; wram_simp [hD]
  have g_b : x₁.regs fBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_h : x₁.regs fHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have g_f : x₁.regs fFr = F := by subst hx₁; wram_simp [hF]
  have g_keep : ∀ q : Fin 256, 128 ≤ q.val → x₁.regs q = x.regs q := fun q hq => by
    have n₁ : q ≠ fDd := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ fBeta := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ fHalf := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ fFr := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (CycFieldW.exec hw (x₁.comap (natBank h128)) hd g_b g_h g_f g_d hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hlo₁, hT₁, hphi₁, hflo₁, hfhi₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨T, hT⟩ : ∃ T, y₁.regs fRes = T := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs fFr = F' := ⟨_, rfl⟩
  have hphi₁' : y₁.regs fPhi = d.totient := hphi₁
  have hT₁' : ZTabAt w y₁.mem T d F₁ := by rw [← hT, ← hF₁]; exact hT₁
  have hlo₁' : F ≤ T := by rw [← hT]; exact hlo₁
  have hflo₁' : F ≤ F₁ := by rw [← hF₁]; exact hflo₁
  have hfhi₁' : F₁ ≤ F + CycFieldW.time d := by rw [← hF₁]; exact hfhi₁
  wram_exec [hT, hphi₁', hF₁]
  refine ⟨by wram_simp; exact hlo₁', by wram_simp; exact hT₁', by wram_simp, by wram_simp; exact hflo₁',
    by wram_simp; exact hfhi₁', fun a ha => by wram_simp; rw [hmem₁ a ha, hm₁], fun q h₁ h₂ h₃ h₄ => ?_⟩
  wram_simp
  rw [hout₁ q (natBank_ne _ (by omega)), g_keep q (by omega)]

/-! ### A word as a rational -/

/-- **The word in `src` as a rational**, its address into `dst`. -/
def stepRat (src dst : Fin 256) : Code .standard 256 := ram[
  wVv ← src; wBeta ← evBeta; wFr ← evFrontier;
  ⟪RatOfWordW.program.rename (natBank h24)⟫;
  dst ← wRes; evFrontier ← wFr ]

/-- **The rational step.** -/
theorem stepRat_exec {w : ℕ} (hw : 2 ≤ w) (src dst : Fin 256) (hsrc : 24 ≤ src.val) (hdst : 200 ≤ dst.val)
    (hdF : dst ≠ evFrontier) (x : Data 256) {v l F : ℕ} (hv : x.regs src = v) (hvf : Fits w v) (hvl : v ≤ 2 ^ l)
    (hbeta : x.regs evBeta = radix w) (hF : x.regs evFrontier = F) (hfit : Fits w (F + RatOfWordW.alloc l)) :
    ∃ y, ExecWithin w (stepRat src dst) x y (RatOfWordW.time l + 6) ∧
      y.regs dst = F ∧ RatAt w y.mem F (v : ℚ) (y.regs evFrontier) ∧
      F + 2 ≤ y.mem F ∧ F + 2 ≤ y.mem (F + 1) ∧ F + 2 ≤ y.regs evFrontier ∧
      y.regs evFrontier ≤ F + RatOfWordW.alloc l ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 256, 200 ≤ q.val → q ≠ dst → q ≠ evFrontier → y.regs q = x.regs q := by
  have nv : src ≠ wVv := fin_ne_of_lt hsrc (by decide)
  have nb : src ≠ wBeta := fin_ne_of_lt hsrc (by decide)
  have nd₁ : dst ≠ wVv := fin_ne_of_lt (by omega) (by decide)
  have nd₂ : dst ≠ wBeta := fin_ne_of_lt (by omega) (by decide)
  have nd₃ : dst ≠ wFr := fin_ne_of_lt (by omega) (by decide)
  have nd₄ : dst ≠ wRes := fin_ne_of_lt (by omega) (by decide)
  unfold stepRat
  wram_exec [hv, hbeta, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have g_v : x₁.regs wVv = v := by subst hx₁; wram_simp [hv]
  have g_b : x₁.regs wBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_f : x₁.regs wFr = F := by subst hx₁; wram_simp [hF]
  have g_keep : ∀ q : Fin 256, 24 ≤ q.val → x₁.regs q = x.regs q := fun q hq => by
    have n₁ : q ≠ wVv := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ wBeta := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ wFr := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (RatOfWordW.exec hw (x₁.comap (natBank h24)) g_b g_f g_v hvf hvl hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hR₁, hp₁, hq₁, hlo₁, hhi₁, hmem₁, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs wFr = F' := ⟨_, rfl⟩
  have hres₁' : y₁.regs wRes = F := hres₁
  have hR₁' : RatAt w y₁.mem F (v : ℚ) F₁ := by rw [← hF₁]; exact hR₁
  have hlo₁' : F + 2 ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + RatOfWordW.alloc l := by rw [← hF₁]; exact hhi₁
  wram_exec [hres₁', hF₁]
  refine ⟨by wram_simp, by wram_simp; exact hR₁', by wram_simp; exact hp₁, by wram_simp; exact hq₁,
    by wram_simp; exact hlo₁', by wram_simp; exact hhi₁', fun a ha => by wram_simp; rw [hmem₁ a ha, hm₁],
    fun q h₁ h₂ h₃ => ?_⟩
  wram_simp
  rw [hout₁ q (natBank_ne _ (by omega)), g_keep q (by omega)]

/-! ### The powers of `a` and `d a^{d−1} b` -/

/-- **The vectors `(a^k)_{k<d}` and `(a^k b)_{k<d}`.** -/
def stepPow : Code .standard 256 := ram[
  pPa ← sA; pPb ← sB; pDd ← evD; pBeta ← evBeta; pHalf ← evHalf; pFr ← evFrontier;
  ⟪PowW.program.rename (natBank h112)⟫; sPW ← pRpw; evFrontier ← pFr ]

/-- **The powers step.** -/
theorem stepPow_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 256) {a b l d F A' B' : ℕ} (hA : x.regs sA = A')
    (hB : x.regs sB = B') (hRA : RatAt w x.mem A' (a : ℚ) F) (hRB : RatAt w x.mem B' (b : ℚ) F)
    (ha : a ≤ 2 ^ l) (hb : b ≤ 2 ^ l) (hD : x.regs evD = d) (hbeta : x.regs evBeta = radix w)
    (hhalf : x.regs evHalf = w / 2) (hF : x.regs evFrontier = F) (hfit : Fits w (F + PowW.alloc d l)) :
    ∃ y, ExecWithin w stepPow x y (PowW.time d l + 8) ∧ y.regs sPW = F ∧
      VecAt w y.mem F (fun k : Fin d => (a : ℚ) ^ (k : ℕ)) (y.regs evFrontier) ∧
      VecAt w y.mem (F + d + 1) (fun k : Fin d => (a : ℚ) ^ (k : ℕ) * b) (y.regs evFrontier) ∧
      F ≤ y.regs evFrontier ∧ y.regs evFrontier ≤ F + PowW.alloc d l ∧ (∀ a' < F, y.mem a' = x.mem a') ∧
      ∀ q : Fin 256, 200 ≤ q.val → q ≠ sPW → q ≠ evFrontier → y.regs q = x.regs q := by
  unfold stepPow
  wram_exec [hA, hB, hD, hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have g_a : x₁.regs pPa = A' := by subst hx₁; wram_simp [hA]
  have g_b : x₁.regs pPb = B' := by subst hx₁; wram_simp [hB]
  have g_d : x₁.regs pDd = d := by subst hx₁; wram_simp [hD]
  have g_be : x₁.regs pBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_h : x₁.regs pHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have g_f : x₁.regs pFr = F := by subst hx₁; wram_simp [hF]
  have g_keep : ∀ q : Fin 256, 112 ≤ q.val → x₁.regs q = x.regs q := fun q hq => by
    have n₁ : q ≠ pPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ pPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ pDd := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ pBeta := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ pHalf := fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ pFr := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (PowW.exec hw (x₁.comap (natBank h112)) (a := a) (b := b) (l := l) g_be g_h g_f g_d
      (by show RatAt w x₁.mem (x₁.regs pPa) _ F; rw [g_a, hm₁]; exact hRA)
      (by show RatAt w x₁.mem (x₁.regs pPb) _ F; rw [g_b, hm₁]; exact hRB) ha hb hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hrpw₁, -, hV₁, hW₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs pFr = F' := ⟨_, rfl⟩
  have hrpw₁' : y₁.regs pRpw = F := hrpw₁
  have hV₁' : VecAt w y₁.mem F (fun k : Fin d => (a : ℚ) ^ (k : ℕ)) F₁ := by rw [← hF₁]; exact hV₁
  have hW₁' : VecAt w y₁.mem (F + d + 1) (fun k : Fin d => (a : ℚ) ^ (k : ℕ) * b) F₁ := by rw [← hF₁]; exact hW₁
  have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + PowW.alloc d l := by rw [← hF₁]; exact hhi₁
  wram_exec [hrpw₁', hF₁]
  refine ⟨by wram_simp, by wram_simp; exact hV₁', by wram_simp; exact hW₁', by wram_simp; exact hlo₁',
    by wram_simp; exact hhi₁', fun a' ha' => by wram_simp; rw [hmem₁ a' ha', hm₁], fun q h₁ h₂ h₃ => ?_⟩
  wram_simp
  rw [hout₁ q (natBank_ne _ (by omega)), g_keep q (by omega)]

/-- The bits of the operands of the product `d · a^{d−1} b`. -/
def dbpBits (d l : ℕ) : ℕ := d + 2 + powBits d l

/-- **The rational `d a^{d−1} b`.** -/
def stepDBP : Code .standard 256 := ram[
  ta ← sPW + evD; ta ← ta + evD; ta ← ta + kone; ta ← *ta;
  mPa ← sD; mPb ← ta; mBeta ← evBeta; mHalf ← evHalf; mFr ← evFrontier;
  ⟪RatMul.program.rename (natBank h77)⟫; sDBP ← mRes; evFrontier ← mFr ]

/-- **The step of `d a^{d−1} b`.** -/
theorem stepDBP_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 256) {a b l d F PW D' : ℕ} (hd : 0 < d)
    (hPW : x.regs sPW = PW) (hD' : x.regs sD = D') (hRD : RatAt w x.mem D' (d : ℚ) F)
    (hBP : VecAt w x.mem (PW + d + 1) (fun k : Fin d => (a : ℚ) ^ (k : ℕ) * b) F)
    (ha : a ≤ 2 ^ l) (hb : b ≤ 2 ^ l) (hD : x.regs evD = d) (hone : x.regs kone = 1)
    (hbeta : x.regs evBeta = radix w) (hhalf : x.regs evHalf = w / 2) (hF : x.regs evFrontier = F)
    (hfit : Fits w (F + RatMul.alloc (dbpBits d l) (dbpBits d l))) :
    ∃ y, ExecWithin w stepDBP x y (RatMul.time (dbpBits d l) (dbpBits d l) + 13) ∧ y.regs sDBP = F ∧
      RatAt w y.mem F ((d : ℚ) * ((a : ℚ) ^ (d - 1) * b)) (y.regs evFrontier) ∧
      F ≤ y.regs evFrontier ∧ y.regs evFrontier ≤ F + RatMul.alloc (dbpBits d l) (dbpBits d l) ∧
      (∀ a' < F, y.mem a' = x.mem a') ∧
      ∀ q : Fin 256, 200 ≤ q.val → q ≠ sDBP → q ≠ ta → q ≠ evFrontier → y.regs q = x.regs q := by
  have hcell : PW + d + d + 1 = PW + d + 1 + 1 + (d - 1) := by omega
  have hB₁ : RatAt w x.mem (x.mem (PW + d + d + 1)) ((a : ℚ) ^ (d - 1) * b) F := by
    rw [hcell]; exact hBP.2.2 ⟨d - 1, by omega⟩
  have hf₁ : Fits w (PW + d) := hfit.of_le (by have := hBP.1; omega)
  have hf₂ : Fits w (PW + d + d) := hfit.of_le (by have := hBP.1; omega)
  have hf₃ : Fits w (PW + d + d + 1) := hfit.of_le (by have := hBP.1; omega)
  have hsz : ratBits (d : ℚ) + ratBits ((a : ℚ) ^ (d - 1) * b) ≤ dbpBits d l := by
    have h₁ := ratBits_natCast_le (show d ≤ 2 ^ d from (Nat.lt_two_pow_self).le)
    have h₂ := (ratBits_natCast_pow_le ha hb (show d - 1 < d by omega)).2
    unfold dbpBits; omega
  unfold stepDBP
  wram_exec [hPW, hD, hone, hD', hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have g_a : x₁.regs mPa = D' := by subst hx₁; wram_simp [hD']
  have g_b : x₁.regs mPb = x.mem (PW + d + d + 1) := by subst hx₁; wram_simp [hPW, hD, hone]
  have g_be : x₁.regs mBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_h : x₁.regs mHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have g_f : x₁.regs mFr = F := by subst hx₁; wram_simp [hF]
  have g_keep : ∀ q : Fin 256, 77 ≤ q.val → q ≠ ta → x₁.regs q = x.regs q := fun q hq h₀ => by
    have n₁ : q ≠ mPa := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPb := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mFr := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (RatMul.exec hw (x₁.comap (natBank h77)) (q₁ := (d : ℚ)) (q₂ := (a : ℚ) ^ (d - 1) * b) (f := F)
      g_be g_h g_f (by show RatAt w x₁.mem (x₁.regs mPa) _ F; rw [g_a, hm₁]; exact hRD)
      (by show RatAt w x₁.mem (x₁.regs mPb) _ F; rw [g_b, hm₁]; exact hB₁)
      (hfit.of_le (by have := SumProdW.ratMul_alloc_le hw hsz; omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hR₁, -, -, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs mFr = F' := ⟨_, rfl⟩
  have hres₁' : y₁.regs mRes = F := hres₁
  have hR₁' : RatAt w y₁.mem F ((d : ℚ) * ((a : ℚ) ^ (d - 1) * b)) F₁ := by rw [← hF₁]; exact hR₁
  have hhi₁'' : y₁.regs mFr ≤ F + RatMul.alloc (ratBits (d : ℚ) + ratBits ((a : ℚ) ^ (d - 1) * b))
      (ratDigits w (d : ℚ) + ratDigits w ((a : ℚ) ^ (d - 1) * b)) := hhi₁
  have hhi₁' : F₁ ≤ F + RatMul.alloc (dbpBits d l) (dbpBits d l) := by
    have := SumProdW.ratMul_alloc_le hw hsz; rw [hF₁] at hhi₁''; omega
  have hlo₁ : F ≤ F₁ := by have := hR₁'.1; omega
  have hT := SumProdW.ratMul_time_le hw hsz
  wram_exec [hres₁', hF₁]
  refine ⟨by wram_simp, by wram_simp; exact hR₁', by wram_simp; exact hlo₁, by wram_simp; exact hhi₁',
    fun a' ha' => by wram_simp; rw [hmem₁ a' ha', hm₁], fun q h₁ h₂ h₃ h₄ => ?_⟩
  wram_simp
  rw [hout₁ q (natBank_ne _ (by omega)), g_keep q (by omega) h₃]

/-! ### The two cells and the values of the codes -/

/-- **Two cells**: the address in `src` and the address of `0`. -/
def stepDZ (src : Fin 256) : Code .standard 256 := ram[
  sDZ ← evFrontier; *sDZ ← src; ta ← sDZ + kone; *ta ← sZero; ta ← ta + kone; evFrontier ← ta ]

/-- **The step of the two cells.** -/
theorem stepDZ_exec {w : ℕ} (src : Fin 256) (_hsrc : 200 ≤ src.val) (hs₁ : src ≠ sDZ) (_hs₂ : src ≠ ta)
    (_hs₃ : src ≠ evFrontier) (x : Data 256) {F : ℕ} (hF : x.regs evFrontier = F) (hone : x.regs kone = 1)
    (hfit : Fits w (F + 2)) :
    ∃ y, ExecWithin w (stepDZ src) x y 6 ∧ y.regs sDZ = F ∧ y.mem F = x.regs src ∧
      y.mem (F + 1) = x.regs sZero ∧ y.regs evFrontier = F + 2 ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 256, 200 ≤ q.val → q ≠ sDZ → q ≠ ta → q ≠ evFrontier → y.regs q = x.regs q := by
  have hf₁ : Fits w (F + 1) := hfit.of_le (by omega)
  unfold stepDZ
  wram_exec [hF, hone]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun a ha => by wram_simp, fun q _ h₂ h₃ h₄ => ?_⟩
  wram_simp

/-- **The header of `B` and the values of the codes.** -/
def stepK : Code .standard 256 := ram[
  sP ← *evPb; ta ← evPb + kone; sM ← *ta; ta ← ta + kone; sN ← *ta;
  ta ← evD * evD; ta ← sP * ta;
  kQq ← ta; kPw ← evPc; kBeta ← evBeta; kFr ← evFrontier;
  ⟪KTabW.program.rename (natBank h40)⟫; sK ← kRes; evFrontier ← kFr ]

/-- **The step of the values of the codes.** -/
theorem stepK_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 256) {p m n d l F PB PC : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {c : Fin (p * (d * d)) → IqsCode (p * (d * d))}
    (hPB : x.regs evPb = PB) (hPC : x.regs evPc = PC) (hBf : RatFamAt w x.mem PB B F)
    (hC : CodeVecAt x.mem PC c F) (hc : IqsCodesOK (2 ^ l + 1) c) (hL : Fits w (2 ^ l + 1))
    (hD : x.regs evD = d) (hone : x.regs kone = 1) (hbeta : x.regs evBeta = radix w)
    (hF : x.regs evFrontier = F) (hdd : Fits w (d * d)) (hfit : Fits w (F + KTabW.alloc (p * (d * d)) l)) :
    ∃ y, ExecWithin w stepK x y (KTabW.time (p * (d * d)) l + 14) ∧ y.regs sK = F ∧
      VecAt w y.mem F (fun j : Fin (p * (d * d)) => ((x.mem (PC + j) - 1 : ℕ) : ℚ)) (y.regs evFrontier) ∧
      y.regs sP = p ∧ y.regs sM = m ∧ y.regs sN = n ∧
      F ≤ y.regs evFrontier ∧ y.regs evFrontier ≤ F + KTabW.alloc (p * (d * d)) l ∧
      (∀ a' < F, y.mem a' = x.mem a') ∧
      ∀ q : Fin 256, 200 ≤ q.val → q ≠ sK → q ≠ sP → q ≠ sM → q ≠ sN → q ≠ ta → q ≠ evFrontier →
        y.regs q = x.regs q := by
  obtain ⟨hPBf, hp, hm, hn, -⟩ := hBf
  have hf₁ : Fits w (PB + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (PB + 1 + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (p * (d * d)) := hfit.of_le (by have := hC.1; omega)
  have hpb2 : x.mem (PB + 1 + 1) = n := by rw [show PB + 1 + 1 = PB + 2 by omega]; exact hn
  unfold stepK
  wram_exec [hPB, hPC, hp, hm, hpb2, hone, hD, hbeta, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have g_q : x₁.regs kQq = p * (d * d) := by subst hx₁; wram_simp [hPB, hp, hD]
  have g_p : x₁.regs kPw = PC := by subst hx₁; wram_simp [hPC]
  have g_b : x₁.regs kBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_f : x₁.regs kFr = F := by subst hx₁; wram_simp [hF]
  have g_P : x₁.regs sP = p := by subst hx₁; wram_simp [hPB, hp]
  have g_M : x₁.regs sM = m := by subst hx₁; wram_simp [hPB, hm, hone]
  have g_N : x₁.regs sN = n := by subst hx₁; wram_simp [hPB, hpb2, hone]
  have g_keep : ∀ q : Fin 256, 200 ≤ q.val → q ≠ sP → q ≠ sM → q ≠ sN → q ≠ ta → x₁.regs q = x.regs q :=
    fun q hq h₁ h₂ h₃ h₄ => by
      have n₁ : q ≠ kQq := fin_ne_of_lt hq (by decide)
      have n₂ : q ≠ kPw := fin_ne_of_lt hq (by decide)
      have n₃ : q ≠ kBeta := fin_ne_of_lt hq (by decide)
      have n₄ : q ≠ kFr := fin_ne_of_lt hq (by decide)
      subst hx₁; wram_simp
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have hwords : ∀ j < p * (d * d), x₁.mem (PC + j) ≤ 2 ^ l + 1 := fun j hj => by
    rw [hm₁]
    rcases hC.2 ⟨j, hj⟩ with ⟨-, hw₀⟩ | ⟨k, hck, hwk⟩
    · rw [hw₀]; exact Nat.zero_le _
    · rcases hc ⟨j, hj⟩ with h | ⟨k', hk', hck'⟩
      · rw [hck] at h; exact absurd h (by simp)
      · rw [hck] at hck'
        have : (k : ℚ) = k' := Sum.inr_injective hck'
        have hkk : k = k' := by exact_mod_cast this
        rw [hwk, hkk]; exact Nat.succ_le_of_lt hk'
  wram_call (KTabW.exec hw (x₁.comap (natBank h40)) (v := fun j => x₁.mem (PC + j)) (l := l) g_b g_f g_q g_p
      (by have := hC.1; omega) (fun j _ => rfl) hwords hL hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hK₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs kFr = F' := ⟨_, rfl⟩
  have hres₁' : y₁.regs kRes = F := hres₁
  have hK₁' : VecAt w y₁.mem F (fun j : Fin (p * (d * d)) => ((x.mem (PC + j) - 1 : ℕ) : ℚ)) F₁ := by
    rw [← hF₁, ← hm₁]; exact hK₁
  have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + KTabW.alloc (p * (d * d)) l := by rw [← hF₁]; exact hhi₁
  have k₁ : ∀ q : Fin 256, 40 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ hq)
  have y₁P : y₁.regs sP = p := by rw [k₁ sP (by decide), g_P]
  have y₁M : y₁.regs sM = m := by rw [k₁ sM (by decide), g_M]
  have y₁N : y₁.regs sN = n := by rw [k₁ sN (by decide), g_N]
  wram_exec [hres₁', hF₁]
  refine ⟨by wram_simp, by wram_simp; exact hK₁', by wram_simp; exact y₁P, by wram_simp; exact y₁M,
    by wram_simp; exact y₁N, by wram_simp; exact hlo₁', by wram_simp; exact hhi₁',
    fun a' ha' => by wram_simp; rw [hmem₁ a' ha', hm₁], fun q h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_⟩
  wram_simp
  rw [k₁ q (by omega), g_keep q h₁ h₃ h₄ h₅ h₆]

/-! ### The number of terms -/

/-- **The number `N` of terms**: `p d d` for line 5, `p d` for line 8. -/
def stepNum : Bool → Code .standard 256
  | false => ram[ ta ← sP * evD; ta ← ta * evD; sNum ← ta ]
  | true => ram[ ta ← sP * evD; sNum ← ta ]

/-- The number of terms. -/
def numTerms (mode : Bool) (p d : ℕ) : ℕ := if mode then p * d else p * d * d

/-- **The step of the number of terms.** -/
theorem stepNum_exec {w : ℕ} (mode : Bool) (x : Data 256) {p d : ℕ} (hP : x.regs sP = p) (hD : x.regs evD = d)
    (hfit : Fits w (p * d * d)) (hfit' : Fits w (p * d)) :
    ∃ y, ExecWithin w (stepNum mode) x y 3 ∧ y.mem = x.mem ∧ y.regs sNum = numTerms mode p d ∧
      ∀ q : Fin 256, q ≠ ta → q ≠ sNum → y.regs q = x.regs q := by
  cases mode
  · unfold stepNum
    wram_exec [hP, hD]
    exact ⟨rfl, by wram_simp; simp [numTerms], fun q h₁ h₂ => by wram_simp⟩
  · unfold stepNum
    wram_exec [hP, hD]
    exact ⟨rfl, by wram_simp; simp [numTerms], fun q h₁ h₂ => by wram_simp⟩

/-! ### The flat matrix of the sums -/

/-- **The context of the decoder and the flat matrix of the sums** (`TabW` with the decoder `dec`). -/
def stepTab (dec : Code .standard 200) : Code .standard 256 := ram[
  xD ← evD; xN ← sN; ta ← sN * evD; xND ← ta; ta ← evD * evD; xDD ← ta; ta ← evD - kone; xDm1 ← ta;
  ta ← evD + kone; xDp1 ← ta; xPB ← evPb; xPY ← evPy; xPC ← evPc; xPW ← sPW; xK ← sK; xDZ ← sDZ;
  xONE ← sOne; xT ← sT; sNn ← sNum;
  sKk ← sPhi; tPh ← sPhi; ta ← sM * evD; tRR ← ta; tCC ← xND; ta ← tRR * tCC; tMM ← ta;
  sBeta ← evBeta; sHalf ← evHalf; sFr ← evFrontier;
  ⟪(TabW.program dec).rename (natBank h200)⟫; sE ← tBase; evFrontier ← sFr ]

set_option maxHeartbeats 4000000 in
/-- **The step of the flat matrix.** The contract of the decoder is given for every context with the values of the
step. -/
theorem stepTab_exec {w : ℕ} (hw : 2 ≤ w) (dec : Code .standard 200) (x : Data 256)
    {m n d N F PB PY PC PW K DZ ONE T Td βf βz : ℕ} {U P₁ P₂ P₃ P₄ : ℕ → ℕ → ℕ}
    {Zv : Fin (m * d * (n * d)) → Fin N → CycVec d} {F₁ F₂ F₃ F₄ : Fin (m * d * (n * d)) → Fin N → ℚ}
    (hdec : ∀ r₀ : Fin 200 → ℕ, r₀ EvDec.cD = d → r₀ EvDec.cN = n → r₀ EvDec.cND = n * d → r₀ EvDec.cDD = d * d → r₀ EvDec.cDm1 = d - 1 → r₀ EvDec.cDp1 = d + 1 → r₀ EvDec.cPB = PB → r₀ EvDec.cPY = PY → r₀ EvDec.cPC = PC → r₀ EvDec.cPW = PW → r₀ EvDec.cK = K → r₀ EvDec.cDZ = DZ → r₀ EvDec.cONE = ONE → r₀ EvDec.cT = T →
      SumProdW.DecOK dec w F Td (m * d * (n * d)) N x.mem r₀ U P₁ P₂ P₃ P₄)
    (hD : x.regs evD = d) (hN : x.regs sN = n) (hM : x.regs sM = m) (hNum : x.regs sNum = N)
    (hPhi : x.regs sPhi = d.totient) (hPB : x.regs evPb = PB) (hPY : x.regs evPy = PY) (hPC : x.regs evPc = PC)
    (hPW : x.regs sPW = PW) (hK : x.regs sK = K) (hDZ : x.regs sDZ = DZ) (hONE : x.regs sOne = ONE)
    (hT : x.regs sT = T) (hone : x.regs kone = 1) (hbeta : x.regs evBeta = radix w)
    (hhalf : x.regs evHalf = w / 2) (hF : x.regs evFrontier = F)
    (hU : ∀ (e : Fin (m * d * (n * d))) (t : Fin N), VecAt w x.mem (U e t) (Zv e t) F)
    (hP₁ : ∀ (e : Fin (m * d * (n * d))) (t : Fin N), RatAt w x.mem (P₁ e t) (F₁ e t) F)
    (hP₂ : ∀ (e : Fin (m * d * (n * d))) (t : Fin N), RatAt w x.mem (P₂ e t) (F₂ e t) F)
    (hP₃ : ∀ (e : Fin (m * d * (n * d))) (t : Fin N), RatAt w x.mem (P₃ e t) (F₃ e t) F)
    (hP₄ : ∀ (e : Fin (m * d * (n * d))) (t : Fin N), RatAt w x.mem (P₄ e t) (F₄ e t) F)
    (hZb : ∀ e t i, ratBits (Zv e t i) ≤ βz)
    (hFb : ∀ e t, ratBits (F₁ e t) ≤ βf ∧ ratBits (F₂ e t) ≤ βf ∧ ratBits (F₃ e t) ≤ βf ∧ ratBits (F₄ e t) ≤ βf)
    (hf₁ : Fits w (m * d * (n * d))) (hf₂ : Fits w (n * d)) (hf₃ : Fits w (m * d)) (hf₄ : Fits w (d * d))
    (hf₅ : Fits w (d + 1))
    (hfit : Fits w (F + TabW.alloc (m * d) (n * d) N d βf βz)) :
    ∃ y, ExecWithin w (stepTab dec) x y (TabW.time (m * d) (n * d) N d βf βz Td + 32) ∧ y.regs sE = F ∧
      CycMatAt w y.mem F (TabW.tabMat fun e => ∑ t, (F₁ e t * F₂ e t * F₃ e t * F₄ e t) • Zv e t)
        (y.regs evFrontier) ∧
      F ≤ y.regs evFrontier ∧ y.regs evFrontier ≤ F + TabW.alloc (m * d) (n * d) N d βf βz ∧
      (∀ a' < F, y.mem a' = x.mem a') ∧
      ∀ q : Fin 256, 200 ≤ q.val → q ≠ sE → q ≠ ta → q ≠ evFrontier → y.regs q = x.regs q := by
  unfold stepTab
  wram_exec [hD, hN, hM, hNum, hPhi, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone, hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have g_xD : x₁.regs xD = d := by subst hx₁; wram_simp [hD, hN, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone]
  have g_xN : x₁.regs xN = n := by subst hx₁; wram_simp [hD, hN, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone]
  have g_xND : x₁.regs xND = n * d := by subst hx₁; wram_simp [hD, hN, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone]
  have g_xDD : x₁.regs xDD = d * d := by subst hx₁; wram_simp [hD, hN, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone]
  have g_xDm1 : x₁.regs xDm1 = d - 1 := by subst hx₁; wram_simp [hD, hN, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone]
  have g_xDp1 : x₁.regs xDp1 = d + 1 := by subst hx₁; wram_simp [hD, hN, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone]
  have g_xPB : x₁.regs xPB = PB := by subst hx₁; wram_simp [hD, hN, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone]
  have g_xPY : x₁.regs xPY = PY := by subst hx₁; wram_simp [hD, hN, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone]
  have g_xPC : x₁.regs xPC = PC := by subst hx₁; wram_simp [hD, hN, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone]
  have g_xPW : x₁.regs xPW = PW := by subst hx₁; wram_simp [hD, hN, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone]
  have g_xK : x₁.regs xK = K := by subst hx₁; wram_simp [hD, hN, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone]
  have g_xDZ : x₁.regs xDZ = DZ := by subst hx₁; wram_simp [hD, hN, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone]
  have g_xONE : x₁.regs xONE = ONE := by subst hx₁; wram_simp [hD, hN, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone]
  have g_xT : x₁.regs xT = T := by subst hx₁; wram_simp [hD, hN, hPB, hPY, hPC, hPW, hK, hDZ, hONE, hT, hone]
  have g_nn : x₁.regs sNn = N := by subst hx₁; wram_simp [hNum]
  have g_kk : x₁.regs sKk = d.totient := by subst hx₁; wram_simp [hPhi]
  have g_ph : x₁.regs tPh = d.totient := by subst hx₁; wram_simp [hPhi]
  have g_RR : x₁.regs tRR = m * d := by subst hx₁; wram_simp [hM, hD]
  have g_CC : x₁.regs tCC = n * d := by subst hx₁; wram_simp [hN, hD]
  have g_MM : x₁.regs tMM = m * d * (n * d) := by subst hx₁; wram_simp [hM, hN, hD]
  have g_beta : x₁.regs sBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_half : x₁.regs sHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have g_fr : x₁.regs sFr = F := by subst hx₁; wram_simp [hF]
  have g_keep : ∀ q : Fin 256, 200 ≤ q.val → q ≠ ta → x₁.regs q = x.regs q := fun q hq h₁ => by
    have n₁ : q ≠ xD := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ xN := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ xND := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ xDD := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ xDm1 := fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ xDp1 := fin_ne_of_lt hq (by decide)
    have n₇ : q ≠ xPB := fin_ne_of_lt hq (by decide)
    have n₈ : q ≠ xPY := fin_ne_of_lt hq (by decide)
    have n₉ : q ≠ xPC := fin_ne_of_lt hq (by decide)
    have n₁₀ : q ≠ xPW := fin_ne_of_lt hq (by decide)
    have n₁₁ : q ≠ xK := fin_ne_of_lt hq (by decide)
    have n₁₂ : q ≠ xDZ := fin_ne_of_lt hq (by decide)
    have n₁₃ : q ≠ xONE := fin_ne_of_lt hq (by decide)
    have n₁₄ : q ≠ xT := fin_ne_of_lt hq (by decide)
    have n₁₅ : q ≠ sNn := fin_ne_of_lt hq (by decide)
    have n₁₆ : q ≠ sKk := fin_ne_of_lt hq (by decide)
    have n₁₇ : q ≠ tPh := fin_ne_of_lt hq (by decide)
    have n₁₈ : q ≠ tRR := fin_ne_of_lt hq (by decide)
    have n₁₉ : q ≠ tCC := fin_ne_of_lt hq (by decide)
    have n₂₀ : q ≠ tMM := fin_ne_of_lt hq (by decide)
    have n₂₁ : q ≠ sBeta := fin_ne_of_lt hq (by decide)
    have n₂₂ : q ≠ sHalf := fin_ne_of_lt hq (by decide)
    have n₂₃ : q ≠ sFr := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have hdec' := hdec (fun q => x₁.regs (natBank h200 q)) g_xD g_xN g_xND g_xDD g_xDm1 g_xDp1 g_xPB g_xPY g_xPC g_xPW g_xK g_xDZ g_xONE g_xT
  wram_call (TabW.exec hw dec (x₁.comap (natBank h200)) (f₀ := F) (m₀ := x.mem) hdec' g_beta g_half g_fr g_nn
      g_kk g_MM g_RR g_CC g_ph (fun q _ _ => rfl) (fun a _ => by simp only [Data.comap_mem, hm₁]) le_rfl hU hP₁ hP₂
      hP₃ hP₄ hZb hFb hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hbase₁, hE₁, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨Fz, hF₁⟩ : ∃ F', y₁.regs sFr = F' := ⟨_, rfl⟩
  have hbase₁' : y₁.regs tBase = F := hbase₁
  have hE₁' : CycMatAt w y₁.mem F (TabW.tabMat fun e => ∑ t, (F₁ e t * F₂ e t * F₃ e t * F₄ e t) • Zv e t) Fz := by
    rw [← hF₁]; exact hE₁
  have hlo₁' : F ≤ Fz := by rw [← hF₁]; exact hlo₁
  have hhi₁' : Fz ≤ F + TabW.alloc (m * d) (n * d) N d βf βz := by rw [← hF₁]; exact hhi₁
  wram_exec [hbase₁', hF₁]
  refine ⟨by wram_simp, by wram_simp; exact hE₁', by wram_simp; exact hlo₁', by wram_simp; exact hhi₁',
    fun a' ha' => by wram_simp; rw [hmem₁ a' ha', hm₁], fun q h₁ h₂ h₃ h₄ => ?_⟩
  wram_simp
  rw [hout₁ q (natBank_ne _ (by omega)), g_keep q h₁ h₃]

/-! ### The block regular representation -/

/-- **The flat block regular representation** (`RegRepW`), its address into `evRes`, and `φ(d)` into `evPhi`. -/
def stepReg : Code .standard 256 := ram[
  rPt ← sT; rPe ← sE; rBeta ← evBeta; rHalf ← evHalf; rFr ← evFrontier;
  ⟪RegRepW.program.rename (natBank h160)⟫; evRes ← rRes; evFrontier ← rFr; evPhi ← sPhi ]

/-- **The step of the block regular representation.** -/
theorem stepReg_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 256) {d R C F T P β : ℕ}
    {E : Matrix (Fin R) (Fin C) (CycVec d)} (hd : 0 < d) (hT : x.regs sT = T) (hP : x.regs sE = P)
    (hZ : ZTabAt w x.mem T d F) (hE : CycMatAt w x.mem P E F) (hEb : ∀ r c i, ratBits (E r c i) ≤ β)
    (hbeta : x.regs evBeta = radix w) (hhalf : x.regs evHalf = w / 2) (hF : x.regs evFrontier = F)
    (hfit : Fits w (F + RegRepW.alloc R C d β)) :
    ∃ y, ExecWithin w stepReg x y (RegRepW.time R C d β + 9) ∧ y.regs evRes = F ∧
      MatAt w y.mem F (flatRegRep E) (y.regs evFrontier) ∧ y.regs evPhi = x.regs sPhi ∧
      F ≤ y.regs evFrontier ∧ y.regs evFrontier ≤ F + RegRepW.alloc R C d β ∧ (∀ a' < F, y.mem a' = x.mem a') ∧
      ∀ q : Fin 256, 200 ≤ q.val → q ≠ evRes → q ≠ evFrontier → q ≠ evPhi → y.regs q = x.regs q := by
  unfold stepReg
  wram_exec [hT, hP, hbeta, hhalf, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have g_t : x₁.regs rPt = T := by subst hx₁; wram_simp [hT]
  have g_e : x₁.regs rPe = P := by subst hx₁; wram_simp [hP]
  have g_b : x₁.regs rBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have g_h : x₁.regs rHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have g_f : x₁.regs rFr = F := by subst hx₁; wram_simp [hF]
  have g_keep : ∀ q : Fin 256, 160 ≤ q.val → x₁.regs q = x.regs q := fun q hq => by
    have n₁ : q ≠ rPt := fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ rPe := fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ rBeta := fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ rHalf := fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ rFr := fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (RegRepW.exec hw (x₁.comap (natBank h160)) hd g_b g_h g_f g_t (by simp only [Data.comap_mem, hm₁]; exact hZ)
      g_e (by simp only [Data.comap_mem, hm₁]; exact hE) hEb hfit)
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hM₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs rFr = F' := ⟨_, rfl⟩
  have hres₁' : y₁.regs rRes = F := hres₁
  have hM₁' : MatAt w y₁.mem F (flatRegRep E) F₁ := by rw [← hF₁]; exact hM₁
  have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + RegRepW.alloc R C d β := by rw [← hF₁]; exact hhi₁
  have y₁phi : y₁.regs sPhi = x.regs sPhi := by rw [hout₁ sPhi (natBank_ne _ (by decide)), g_keep sPhi (by decide)]
  wram_exec [hres₁', hF₁, y₁phi]
  refine ⟨by wram_simp, by wram_simp; exact hM₁', by wram_simp, by wram_simp; exact hlo₁', by wram_simp; exact hhi₁',
    fun a' ha' => by wram_simp; rw [hmem₁ a' ha', hm₁], fun q h₁ h₂ h₃ h₄ => ?_⟩
  wram_simp
  rw [hout₁ q (natBank_ne _ (by omega)), g_keep q (by omega)]

end EvW

end ShortestVectorLIP.WordRAM.IqsW
