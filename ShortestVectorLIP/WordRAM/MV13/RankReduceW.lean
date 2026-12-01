import ShortestVectorLIP.WordRAM.MV13.Specs
import ShortestVectorLIP.WordRAM.MV13.RRIterF
import ShortestVectorLIP.WordRAM.MV13.IntOpsW
import ShortestVectorLIP.WordRAM.MV13.MapW
import CslibFrontier.Computability.WordRAM.GhostLoop

/-!
# [MV13] on the word RAM, VIII: `RankReduce`

`RankReduce` ([MV13, Algorithm 2]) on the doubled basis `2B_n` at a lattice point
`t = ∑ cᵢ bᵢ`, in the integer form `MV13W.rrLoopI` (`MV13W.rankReduceZ_two_smul_eq`), with the
oracle `CVPP(·, 2V_{n−1})` given by a code `S : CvppSpec`. The loop runs as a `while` loop
(`MV13W.rrLoopI_iter`): each iteration chooses the next layer `i` (`choose`: `|2hi + c| ≤
|2lo + c|` as `(2hi + c)² ≤ (2lo + c)²`), tests `(2i + c)² D < d ‖x‖²` (`test`), and if the test
holds calls the oracle once on `t + 2i bₙ` and keeps the shorter vector (`step`); otherwise it
stops. It proves no numbered lemma of the paper.

## Registers

`260` registers: the bank `0, …, 199` (the integer routines, `LLLDotW`, `AxpyW` and the oracle
`S.program`), the inputs `pt` (the target `t`), `pbn` (the vector `bₙ`, the oracle targets being
`t + 2i bₙ`), `pc`/`cw` (the integer and the word `c ∈ {0, 1}`), `pD`, `pd` (the Gram determinants
`D = d_n`, `d = d_{n−1}`), `pw`/`nw` (the list `W` of the oracle and its length), `pz`, `pzv`,
`p1`, `pm1` (the integers `0`, `1`, `−1` and the zero vector), `len`, `pow2` (`2 ^ r`), `beta`,
`half`, and the state `lo`, `hi`, `px`, `pxx` (the vector `x` and `x ⬝ᵥ x`) and `flag`.
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM

variable {m : ℕ}

namespace RankReduceW

/-! ### Registers -/

/-- `IntNeg.pa` in the bank. -/
abbrev nPa : Fin 260 := 11
/-- `IntCmp.pa` in the bank. -/
abbrev cPa : Fin 260 := 12
/-- `IntCmp.pb` in the bank. -/
abbrev cPb : Fin 260 := 13
/-- `IntCmp.ord` in the bank. -/
abbrev cOrd : Fin 260 := 14
/-- `IntNeg.beta` in the bank. -/
abbrev nBeta : Fin 260 := 12
/-- `IntNeg.frontier` in the bank. -/
abbrev nFrontier : Fin 260 := 13
/-- `IntNeg.res` in the bank. -/
abbrev nRes : Fin 260 := 14
/-- `IntAdd.pa` in the bank. -/
abbrev aPa : Fin 260 := 16
/-- `IntAdd.pb` in the bank. -/
abbrev aPb : Fin 260 := 17
/-- `IntAdd.beta` in the bank. -/
abbrev aBeta : Fin 260 := 18
/-- `IntAdd.frontier` in the bank. -/
abbrev aFrontier : Fin 260 := 19
/-- `IntAdd.res` in the bank. -/
abbrev aRes : Fin 260 := 20
/-- `IntMul.pa` in the bank. -/
abbrev mPa : Fin 260 := 25
/-- `IntMul.pb` in the bank. -/
abbrev mPb : Fin 260 := 26
/-- `IntMul.beta` in the bank. -/
abbrev mBeta : Fin 260 := 27
/-- `IntMul.frontier` in the bank. -/
abbrev mFrontier : Fin 260 := 28
/-- `IntMul.res` in the bank. -/
abbrev mRes : Fin 260 := 29
/-- `LLLDotW.beta` in the bank. -/
abbrev dBeta : Fin 260 := 57
/-- `LLLDotW.frontier` in the bank. -/
abbrev dFrontier : Fin 260 := 59
/-- `LLLDotW.res` in the bank. -/
abbrev dRes : Fin 260 := 60
/-- `LLLDotW.pa` in the bank. -/
abbrev dPa : Fin 260 := 64
/-- `LLLDotW.pb` in the bank. -/
abbrev dPb : Fin 260 := 65
/-- `LLLDotW.len` in the bank. -/
abbrev dLen : Fin 260 := 66
/-- `LLLDotW.acc` in the bank. -/
abbrev dAcc : Fin 260 := 67
/-- `AxpyW.pu` in the bank. -/
abbrev xPu : Fin 260 := 80
/-- `AxpyW.pv` in the bank. -/
abbrev xPv : Fin 260 := 81
/-- `AxpyW.pr` in the bank. -/
abbrev xPr : Fin 260 := 82
/-- `AxpyW.len` in the bank. -/
abbrev xLen : Fin 260 := 83
/-- `AxpyW.beta` in the bank. -/
abbrev xBeta : Fin 260 := 84
/-- `AxpyW.frontier` in the bank. -/
abbrev xFrontier : Fin 260 := 85
/-- `AxpyW.res` in the bank. -/
abbrev xRes : Fin 260 := 86
/-- `cvPw` of the oracle in the bank. -/
abbrev kPw : Fin 260 := 180
/-- `cvNw` of the oracle in the bank. -/
abbrev kNw : Fin 260 := 181
/-- `cvPt` of the oracle in the bank. -/
abbrev kPt : Fin 260 := 182
/-- `cvPz` of the oracle in the bank. -/
abbrev kPz : Fin 260 := 183
/-- `cvPzv` of the oracle in the bank. -/
abbrev kPzv : Fin 260 := 184
/-- `cvLen` of the oracle in the bank. -/
abbrev kLen : Fin 260 := 185
/-- `cvPow` of the oracle in the bank. -/
abbrev kPow : Fin 260 := 186
/-- `cvBeta` of the oracle in the bank. -/
abbrev kBeta : Fin 260 := 187
/-- `cvHalf` of the oracle in the bank. -/
abbrev kHalf : Fin 260 := 188
/-- `cvFrontier` of the oracle in the bank. -/
abbrev kFrontier : Fin 260 := 189
/-- `cvRes` of the oracle in the bank. -/
abbrev kRes : Fin 260 := 190
/-- Input: the target `t` (preserved). -/
abbrev pt : Fin 260 := 200
/-- Input: the vector `bₙ` (preserved). -/
abbrev pbn : Fin 260 := 201
/-- Input: the integer `c` (preserved). -/
abbrev pc : Fin 260 := 202
/-- Input: the word `c` (preserved). -/
abbrev cw : Fin 260 := 203
/-- Input: the integer `D` (preserved). -/
abbrev pD : Fin 260 := 204
/-- Input: the integer `d` (preserved). -/
abbrev pd : Fin 260 := 205
/-- Input: the list `W` (preserved). -/
abbrev pw : Fin 260 := 206
/-- Input: `|W|` (preserved). -/
abbrev nw : Fin 260 := 207
/-- Input: the integer `0` (preserved). -/
abbrev pz : Fin 260 := 208
/-- Input: the zero vector (preserved). -/
abbrev pzv : Fin 260 := 209
/-- Input: the integer `1` (preserved). -/
abbrev p1 : Fin 260 := 210
/-- Input: the integer `−1` (preserved). -/
abbrev pm1 : Fin 260 := 211
/-- Input: the length `m` (preserved). -/
abbrev len : Fin 260 := 212
/-- Input: `2 ^ r` (preserved). -/
abbrev pow2 : Fin 260 := 213
/-- The radix (preserved). -/
abbrev beta : Fin 260 := 214
/-- `w / 2` (preserved). -/
abbrev half : Fin 260 := 215
/-- The frontier. -/
abbrev frontier : Fin 260 := 216
/-- Output: the vector `rrLoopI …`. -/
abbrev res : Fin 260 := 217
/-- State: the integer `lo`. -/
abbrev lo : Fin 260 := 218
/-- State: the integer `hi`. -/
abbrev hi : Fin 260 := 219
/-- State: the vector `x`. -/
abbrev px : Fin 260 := 220
/-- State: the integer `x ⬝ᵥ x`. -/
abbrev pxx : Fin 260 := 221
/-- `1` once the test has failed. -/
abbrev flag : Fin 260 := 222
/-- The integer `2 hi + c`. -/
abbrev u : Fin 260 := 223
/-- The integer `2 lo + c`. -/
abbrev v : Fin 260 := 224
/-- The chosen layer `i`. -/
abbrev pi : Fin 260 := 225
/-- The integer `2 i + c`. -/
abbrev e : Fin 260 := 226
/-- `1` if `i = hi`. -/
abbrev isHi : Fin 260 := 227
/-- Scratch integer. -/
abbrev t1 : Fin 260 := 228
/-- Scratch integer. -/
abbrev t2 : Fin 260 := 229
/-- A comparison result. -/
abbrev ord : Fin 260 := 230
/-- The oracle target `t + 2i bₙ`. -/
abbrev ps : Fin 260 := 231
/-- The oracle answer `y`. -/
abbrev py : Fin 260 := 232
/-- The integer `y ⬝ᵥ y`. -/
abbrev pyy : Fin 260 := 233
/-- Constant one. -/
abbrev one : Fin 260 := 234
/-- Constant zero. -/
abbrev zero : Fin 260 := 235
/-- Constant two. -/
abbrev two : Fin 260 := 236

/-- A register of the program (`≥ 200`) is not in the bank. -/
theorem bank_ne {q : Fin 260} (hq : 200 ≤ q.val) :
    q ≠ nPa ∧ q ≠ cPa ∧ q ≠ cPb ∧ q ≠ cOrd ∧ q ≠ aPa ∧ q ≠ aPb ∧ q ≠ aBeta ∧ q ≠ aFrontier ∧
      q ≠ aRes ∧ q ≠ mPa ∧ q ≠ mPb ∧ q ≠ mBeta ∧ q ≠ mFrontier ∧ q ≠ mRes ∧ q ≠ dBeta ∧
      q ≠ dFrontier ∧ q ≠ dRes ∧ q ≠ dPa ∧ q ≠ dPb ∧ q ≠ dLen ∧ q ≠ dAcc ∧ q ≠ xPu ∧
      q ≠ xPv ∧ q ≠ xPr ∧ q ≠ xLen ∧ q ≠ xBeta ∧ q ≠ xFrontier ∧ q ≠ xRes ∧ q ≠ kPw ∧
      q ≠ kNw ∧ q ≠ kPt ∧ q ≠ kPz ∧ q ≠ kPzv ∧ q ≠ kLen ∧ q ≠ kPow ∧ q ≠ kBeta ∧ q ≠ kHalf ∧
      q ≠ kFrontier ∧ q ≠ kRes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-! ### The program -/

/-- The constants and the pointers of the initial state: `lo = −c`, `hi = 1 − c`, `x = t`. -/
def initHead : Code .standard 260 := ram[
  one ← #1; zero ← #0; two ← #2; flag ← #0;
  if cw = zero then [ lo ← pz; hi ← p1 ] else [ lo ← pm1; hi ← pz ];
  px ← pt ]

/-- `x ⬝ᵥ x` for the initial `x = t` (`LLLDotW`). -/
def initTail : Code .standard 260 := ram[
  dPa ← pt; dPb ← pt; dLen ← len; dAcc ← pz; dBeta ← beta; dFrontier ← frontier;
  ⟪LLLDotW.program.rename (natBank (by norm_num))⟫;
  frontier ← dFrontier; pxx ← dRes ]

/-- The initial state: `lo = −c`, `hi = 1 − c`, `x = t` and `x ⬝ᵥ x`. -/
def init : Code .standard 260 := ram[ ⟪initHead⟫; ⟪initTail⟫ ]

/-- The next layer: `u = 2 hi + c`, `v = 2 lo + c`, and `i = hi` iff `u² ≤ v²`. -/
def choose : Code .standard 260 := ram[
  aPa ← hi; aPb ← hi; aBeta ← beta; aFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
  frontier ← aFrontier; t1 ← aRes;
  aPa ← t1; aPb ← pc; aBeta ← beta; aFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
  frontier ← aFrontier; u ← aRes;
  aPa ← lo; aPb ← lo; aBeta ← beta; aFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
  frontier ← aFrontier; t1 ← aRes;
  aPa ← t1; aPb ← pc; aBeta ← beta; aFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
  frontier ← aFrontier; v ← aRes;
  mPa ← u; mPb ← u; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  frontier ← mFrontier; t1 ← mRes;
  mPa ← v; mPb ← v; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  frontier ← mFrontier; t2 ← mRes;
  cPa ← t1; cPb ← t2;
  ⟪IntCmp.program.rename (natBank (by norm_num))⟫;
  ord ← cOrd;
  if ord < two then [ pi ← hi; e ← u; isHi ← one ] else [ pi ← lo; e ← v; isHi ← zero ] ]

/-- The test `(2i + c)² D < d (x ⬝ᵥ x)`: `ord = 0` iff it holds. -/
def test : Code .standard 260 := ram[
  mPa ← e; mPb ← e; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  frontier ← mFrontier; t1 ← mRes;
  mPa ← t1; mPb ← pD; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  frontier ← mFrontier; t1 ← mRes;
  mPa ← pd; mPb ← pxx; mBeta ← beta; mFrontier ← frontier;
  ⟪IntMul.program.rename (natBank (by norm_num))⟫;
  frontier ← mFrontier; t2 ← mRes;
  cPa ← t1; cPb ← t2;
  ⟪IntCmp.program.rename (natBank (by norm_num))⟫;
  ord ← cOrd ]

/-- The oracle call: `s = t + 2i bₙ` (`IntAdd`, `IntNeg`, `AxpyW`), `y = S(s)`, `y ⬝ᵥ y`. -/
def call (S : CvppSpec) : Code .standard 260 := ram[
  aPa ← pi; aPb ← pi; aBeta ← beta; aFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
  frontier ← aFrontier; t1 ← aRes;
  nPa ← t1; nBeta ← beta; nFrontier ← frontier;
  ⟪IntNeg.program.rename (natBank (by norm_num))⟫;
  frontier ← nFrontier; t1 ← nRes;
  xPu ← pt; xPv ← pbn; xPr ← t1; xLen ← len; xBeta ← beta; xFrontier ← frontier;
  ⟪AxpyW.program.rename (natBank (by norm_num))⟫;
  frontier ← xFrontier; ps ← xRes;
  kPw ← pw; kNw ← nw; kPt ← ps; kPz ← pz; kPzv ← pzv; kLen ← len; kPow ← pow2; kBeta ← beta;
  kHalf ← half; kFrontier ← frontier;
  ⟪S.program.rename (natBank (by norm_num))⟫;
  frontier ← kFrontier; py ← kRes;
  dPa ← py; dPb ← py; dLen ← len; dAcc ← pz; dBeta ← beta; dFrontier ← frontier;
  ⟪LLLDotW.program.rename (natBank (by norm_num))⟫;
  frontier ← dFrontier; pyy ← dRes ]

/-- Move the pointer `hi` up (if `isHi = 1`) or `lo` down. -/
def moveHi : Code .standard 260 := ram[
  if isHi = one then [
    aPa ← hi; aPb ← p1; aBeta ← beta; aFrontier ← frontier;
    ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
    frontier ← aFrontier; hi ← aRes ] else [
    aPa ← lo; aPb ← pm1; aBeta ← beta; aFrontier ← frontier;
    ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
    frontier ← aFrontier; lo ← aRes ] ]

/-- The update: keep the shorter vector, then move the pointer `hi` up or `lo` down. -/
def update : Code .standard 260 := ram[
  cPa ← pyy; cPb ← pxx;
  ⟪IntCmp.program.rename (natBank (by norm_num))⟫;
  ord ← cOrd;
  if ord = zero then [ px ← py; pxx ← pyy ] else [ t1 ← t1 ];
  ⟪moveHi⟫ ]

/-- One iteration. -/
def body (S : CvppSpec) : Code .standard 260 := ram[
  ⟪choose⟫; ⟪test⟫; if ord = zero then [ ⟪call S⟫; ⟪update⟫ ] else [ flag ← one ] ]

/-- **`RankReduce`** on the doubled basis at a lattice point. -/
def program (S : CvppSpec) : Code .standard 260 := ram[
  ⟪init⟫; while flag = zero do [ ⟪body S⟫ ]; res ← px ]

/-! ### `choose` -/

/-- The registers written by `choose` (besides the bank). -/
def chooseRegs : List (Fin 260) := [frontier, t1, u, v, t2, ord, pi, e, isHi]

/-- The instruction bound of `choose`, for `|lo|, |hi|, |c| < 2 ^ K`. -/
def chooseTime (K : ℕ) : ℕ :=
  4 * IntAdd.time (K + 2) (K + 2) + 2 * IntMul.time (K + 2) (K + 2) +
    IntCmp.time (2 * K + 4) (2 * K + 4) + 60

/-- The cells allocated by `choose`. -/
def chooseAlloc (K : ℕ) : ℕ := 4 * IntAdd.alloc (K + 2) (K + 2) + 2 * IntMul.alloc (K + 2) (K + 2)

/-- `IntAdd.time` is monotone (diagonal form). -/
theorem intAdd_time_le {a b K : ℕ} (ha : a ≤ K) (hb : b ≤ K) :
    IntAdd.time a b ≤ IntAdd.time K K := by
  unfold IntAdd.time; omega

/-- `IntAdd.alloc` is monotone (diagonal form). -/
theorem intAdd_alloc_le {a b K : ℕ} (ha : a ≤ K) (hb : b ≤ K) :
    IntAdd.alloc a b ≤ IntAdd.alloc K K := by
  unfold IntAdd.alloc; omega

/-- `IntMul.time` is monotone (diagonal form). -/
theorem intMul_time_le {a b K : ℕ} (ha : a ≤ K) (hb : b ≤ K) :
    IntMul.time a b ≤ IntMul.time K K := by
  unfold IntMul.time
  have : a * b ≤ K * K := Nat.mul_le_mul ha hb
  have e1 : 13 * a * b = 13 * (a * b) := by ring
  have e2 : 13 * K * K = 13 * (K * K) := by ring
  omega

/-- `IntMul.alloc` is monotone (diagonal form). -/
theorem intMul_alloc_le {a b K : ℕ} (ha : a ≤ K) (hb : b ≤ K) :
    IntMul.alloc a b ≤ IntMul.alloc K K := by
  unfold IntMul.alloc; omega

/-- `IntCmp.time` is monotone (diagonal form). -/
theorem intCmp_time_le {a b K : ℕ} (ha : a ≤ K) (hb : b ≤ K) :
    IntCmp.time a b ≤ IntCmp.time K K := by
  unfold IntCmp.time; omega

/-- `IntNeg.time` is monotone. -/
theorem intNeg_time_le {a K : ℕ} (ha : a ≤ K) : IntNeg.time a ≤ IntNeg.time K := by
  unfold IntNeg.time; omega

/-- `IntNeg.alloc` is monotone. -/
theorem intNeg_alloc_le {a K : ℕ} (ha : a ≤ K) : IntNeg.alloc a ≤ IntNeg.alloc K := by
  unfold IntNeg.alloc; omega

/-- `|2 h + c| ≤ |2 l + c|` iff `(2 h + c)² ≤ (2 l + c)²`. -/
theorem abs_le_abs_iff_sq_le (a b : ℤ) : |a| ≤ |b| ↔ a * a ≤ b * b := by
  rw [← abs_mul_abs_self a, ← abs_mul_abs_self b]
  constructor
  · intro h; exact mul_le_mul h h (abs_nonneg _) (abs_nonneg _)
  · intro h
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul'' hlt hlt (abs_nonneg _) (abs_nonneg _)
    linarith

/-- **`choose` on the word RAM.** -/
theorem choose_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 260) {F K : ℕ} {c lo₀ hi₀ : ℤ}
    {Pc Plo Phi : ℕ}
    (hbeta : y.regs beta = radix w) (hf : y.regs frontier = F)
    (hpc : y.regs pc = Pc) (hlo : y.regs lo = Plo) (hhi : y.regs hi = Phi)
    (htwo : y.regs two = 2) (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (hc : IntAt w y.mem Pc c F) (hloA : IntAt w y.mem Plo lo₀ F)
    (hhiA : IntAt w y.mem Phi hi₀ F)
    (hcK : c.natAbs < 2 ^ K) (hloK : lo₀.natAbs < 2 ^ K) (hhiK : hi₀.natAbs < 2 ^ K)
    (hfit : Fits w (F + chooseAlloc K)) :
    ∃ y', ExecWithin w choose y y' (chooseTime K) ∧
      IntAt w y'.mem (y'.regs pi) (rrChooseI c lo₀ hi₀) (y'.regs frontier) ∧
      IntAt w y'.mem (y'.regs e) (2 * rrChooseI c lo₀ hi₀ + c) (y'.regs frontier) ∧
      y'.regs isHi = (if |2 * hi₀ + c| ≤ |2 * lo₀ + c| then 1 else 0) ∧
      F ≤ y'.regs frontier ∧ y'.regs frontier ≤ F + chooseAlloc K ∧
      (∀ a < F, y'.mem a = y.mem a) ∧
      ∀ q : Fin 260, 200 ≤ q.val → q ∉ chooseRegs → y'.regs q = y.regs q := by
  -- digit bounds
  have dh : digitLen w hi₀.natAbs ≤ K := digitLen_le_of_lt_pow hw hhiK
  have dl : digitLen w lo₀.natAbs ≤ K := digitLen_le_of_lt_pow hw hloK
  have dc : digitLen w c.natAbs ≤ K := digitLen_le_of_lt_pow hw hcK
  have h2h : (hi₀ + hi₀).natAbs < 2 ^ (K + 1) := by
    have := Int.natAbs_add_le hi₀ hi₀; rw [pow_succ]; omega
  have h2l : (lo₀ + lo₀).natAbs < 2 ^ (K + 1) := by
    have := Int.natAbs_add_le lo₀ lo₀; rw [pow_succ]; omega
  have hcK1 : c.natAbs < 2 ^ (K + 1) := by
    have : 2 ^ K < 2 ^ (K + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega); omega
  have huK : (hi₀ + hi₀ + c).natAbs < 2 ^ (K + 2) := by
    have := Int.natAbs_add_le (hi₀ + hi₀) c; rw [pow_succ]; omega
  have hvK : (lo₀ + lo₀ + c).natAbs < 2 ^ (K + 2) := by
    have := Int.natAbs_add_le (lo₀ + lo₀) c; rw [pow_succ]; omega
  have d2h : digitLen w (hi₀ + hi₀).natAbs ≤ K + 2 :=
    (digitLen_le_of_lt_pow hw h2h).trans (by omega)
  have d2l : digitLen w (lo₀ + lo₀).natAbs ≤ K + 2 :=
    (digitLen_le_of_lt_pow hw h2l).trans (by omega)
  have du : digitLen w (hi₀ + hi₀ + c).natAbs ≤ K + 2 := digitLen_le_of_lt_pow hw huK
  have dv : digitLen w (lo₀ + lo₀ + c).natAbs ≤ K + 2 := digitLen_le_of_lt_pow hw hvK
  have duu : digitLen w ((hi₀ + hi₀ + c) * (hi₀ + hi₀ + c)).natAbs ≤ 2 * K + 4 :=
    (digitLen_mul_le' hw huK huK).trans (by omega)
  have dvv : digitLen w ((lo₀ + lo₀ + c) * (lo₀ + lo₀ + c)).natAbs ≤ 2 * K + 4 :=
    (digitLen_mul_le' hw hvK hvK).trans (by omega)
  have ta1 := intAdd_time_le (K := K + 2) (show digitLen w hi₀.natAbs ≤ K + 2 by omega)
    (show digitLen w hi₀.natAbs ≤ K + 2 by omega)
  have ta2 := intAdd_time_le (K := K + 2) d2h (show digitLen w c.natAbs ≤ K + 2 by omega)
  have ta3 := intAdd_time_le (K := K + 2) (show digitLen w lo₀.natAbs ≤ K + 2 by omega)
    (show digitLen w lo₀.natAbs ≤ K + 2 by omega)
  have ta4 := intAdd_time_le (K := K + 2) d2l (show digitLen w c.natAbs ≤ K + 2 by omega)
  have tm1 := intMul_time_le du du
  have tm2 := intMul_time_le dv dv
  have tc := intCmp_time_le duu dvv
  have aa1 := intAdd_alloc_le (K := K + 2) (show digitLen w hi₀.natAbs ≤ K + 2 by omega)
    (show digitLen w hi₀.natAbs ≤ K + 2 by omega)
  have aa2 := intAdd_alloc_le (K := K + 2) d2h (show digitLen w c.natAbs ≤ K + 2 by omega)
  have aa3 := intAdd_alloc_le (K := K + 2) (show digitLen w lo₀.natAbs ≤ K + 2 by omega)
    (show digitLen w lo₀.natAbs ≤ K + 2 by omega)
  have aa4 := intAdd_alloc_le (K := K + 2) d2l (show digitLen w c.natAbs ≤ K + 2 by omega)
  have am1 := intMul_alloc_le du du
  have am2 := intMul_alloc_le dv dv
  have hal : chooseAlloc K = 4 * IntAdd.alloc (K + 2) (K + 2) + 2 * IntMul.alloc (K + 2) (K + 2) :=
    rfl
  have h2hu : hi₀ + hi₀ + c = 2 * hi₀ + c := by ring
  have h2lv : lo₀ + lo₀ + c = 2 * lo₀ + c := by ring
  unfold choose
  wram_exec [hhi, hbeta, hf]
  refine WP.name fun y₁ hy₁ => ?_
  -- `2 hi`
  wram_call (intAdd_call (r := 260) (by norm_num) hw y₁ (z₁ := hi₀) (z₂ := hi₀) (F := F)
    (P₁ := Phi) (P₂ := Phi) (by subst hy₁; wram_simp [hbeta]) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; exact hhiA) (by subst hy₁; exact hhiA) (hfit.of_le (by omega)))
    with y₂ ⟨hr₂, hA₂, hF₂, hm₂, hg₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs aFrontier = F' := ⟨_, rfl⟩
  replace hr₂ : y₂.regs aRes = F := hr₂
  replace hA₂ : IntAt w y₂.mem F (hi₀ + hi₀) F₂ := hF₂e ▸ hA₂
  replace hF₂ : F₂ ≤ F + IntAdd.alloc (digitLen w hi₀.natAbs) (digitLen w hi₀.natAbs) := hF₂e ▸ hF₂
  have hFF₂ : F < F₂ := hA₂.lt
  have k₂ : ∀ q : Fin 260, 30 ≤ q.val → y₂.regs q = y.regs q := fun q hq => by
    rw [hg₂ q hq]; subst hy₁
    have hq1 : q ≠ aPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq2 : q ≠ aPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq3 : q ≠ aBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq4 : q ≠ aFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
    wram_simp
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hm₂' : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  wram_exec [hF₂e, hr₂, k₂ pc (by decide), hpc, k₂ beta (by decide), hbeta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  -- `u = 2 hi + c`
  wram_call (intAdd_call (r := 260) (by norm_num) hw y₃ (z₁ := hi₀ + hi₀) (z₂ := c) (F := F₂)
    (P₁ := F) (P₂ := Pc) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by rw [em₃]; exact hA₂)
    (by rw [em₃]; exact (hc.mono_mem hm₂').mono hFF₂.le) (hfit.of_le (by omega)))
    with y₄ ⟨hr₄, hA₄, hF₄, hm₄, hg₄⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs aFrontier = F' := ⟨_, rfl⟩
  replace hr₄ : y₄.regs aRes = F₂ := hr₄
  replace hA₄ : IntAt w y₄.mem F₂ (hi₀ + hi₀ + c) F₄ := hF₄e ▸ hA₄
  replace hF₄ : F₄ ≤ F₂ + IntAdd.alloc (digitLen w (hi₀ + hi₀).natAbs) (digitLen w c.natAbs) :=
    hF₄e ▸ hF₄
  have hF₂F₄ : F₂ < F₄ := hA₄.lt
  have hm₄' : ∀ a < F, y₄.mem a = y.mem a := fun a ha => by
    rw [hm₄ a (by omega), em₃, hm₂' a ha]
  have k₄ : ∀ q : Fin 260, 30 ≤ q.val → q ≠ frontier → q ≠ t1 → y₄.regs q = y.regs q :=
    fun q hq h₁ h₂ => by
      rw [hg₄ q hq]; subst hy₃
      have hq1 : q ≠ aPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq2 : q ≠ aPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq3 : q ≠ aBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq4 : q ≠ aFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
      wram_simp; exact k₂ q hq
  wram_exec [hF₄e, hr₄, k₄ lo (by decide) (by decide) (by decide), hlo,
    k₄ beta (by decide) (by decide) (by decide), hbeta]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  -- `2 lo`
  wram_call (intAdd_call (r := 260) (by norm_num) hw y₅ (z₁ := lo₀) (z₂ := lo₀) (F := F₄)
    (P₁ := Plo) (P₂ := Plo) (by subst hy₅; wram_simp) (by subst hy₅; wram_simp)
    (by subst hy₅; wram_simp) (by subst hy₅; wram_simp)
    (by rw [em₅]; exact (hloA.mono_mem hm₄').mono (by omega))
    (by rw [em₅]; exact (hloA.mono_mem hm₄').mono (by omega)) (hfit.of_le (by omega)))
    with y₆ ⟨hr₆, hA₆, hF₆, hm₆, hg₆⟩
  obtain ⟨F₆, hF₆e⟩ : ∃ F', y₆.regs aFrontier = F' := ⟨_, rfl⟩
  replace hr₆ : y₆.regs aRes = F₄ := hr₆
  replace hA₆ : IntAt w y₆.mem F₄ (lo₀ + lo₀) F₆ := hF₆e ▸ hA₆
  replace hF₆ : F₆ ≤ F₄ + IntAdd.alloc (digitLen w lo₀.natAbs) (digitLen w lo₀.natAbs) :=
    hF₆e ▸ hF₆
  have hF₄F₆ : F₄ < F₆ := hA₆.lt
  have hm₆' : ∀ a < F₄, y₆.mem a = y₄.mem a := fun a ha => by rw [hm₆ a ha, em₅]
  have k₆ : ∀ q : Fin 260, 30 ≤ q.val → q ≠ frontier → q ≠ t1 → q ≠ u →
      y₆.regs q = y.regs q := fun q hq h₁ h₂ h₃ => by
    rw [hg₆ q hq]; subst hy₅
    have hq1 : q ≠ aPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq2 : q ≠ aPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq3 : q ≠ aBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq4 : q ≠ aFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
    wram_simp; exact k₄ q hq h₁ h₂
  have k₆u : y₆.regs u = F₂ := by
    rw [hg₆ u (by decide)]; subst hy₅; wram_simp
  wram_exec [hF₆e, hr₆, k₆ pc (by decide) (by decide) (by decide) (by decide), hpc,
    k₆ beta (by decide) (by decide) (by decide) (by decide), hbeta]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  -- `v = 2 lo + c`
  wram_call (intAdd_call (r := 260) (by norm_num) hw y₇ (z₁ := lo₀ + lo₀) (z₂ := c) (F := F₆)
    (P₁ := F₄) (P₂ := Pc) (by subst hy₇; wram_simp) (by subst hy₇; wram_simp)
    (by subst hy₇; wram_simp) (by subst hy₇; wram_simp)
    (by rw [em₇]; exact hA₆)
    (by
      rw [em₇]
      exact (hc.mono_mem fun a ha => by rw [hm₆' a (by omega), hm₄' a ha]).mono (by omega))
    (hfit.of_le (by omega)))
    with y₈ ⟨hr₈, hA₈, hF₈, hm₈, hg₈⟩
  obtain ⟨F₈, hF₈e⟩ : ∃ F', y₈.regs aFrontier = F' := ⟨_, rfl⟩
  replace hr₈ : y₈.regs aRes = F₆ := hr₈
  replace hA₈ : IntAt w y₈.mem F₆ (lo₀ + lo₀ + c) F₈ := hF₈e ▸ hA₈
  replace hF₈ : F₈ ≤ F₆ + IntAdd.alloc (digitLen w (lo₀ + lo₀).natAbs) (digitLen w c.natAbs) :=
    hF₈e ▸ hF₈
  have hF₆F₈ : F₆ < F₈ := hA₈.lt
  have hm₈' : ∀ a < F₆, y₈.mem a = y₆.mem a := fun a ha => by rw [hm₈ a ha, em₇]
  have k₈ : ∀ q : Fin 260, 30 ≤ q.val → q ≠ frontier → q ≠ t1 → q ≠ u →
      y₈.regs q = y.regs q := fun q hq h₁ h₂ h₃ => by
    rw [hg₈ q hq]; subst hy₇
    have hq1 : q ≠ aPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq2 : q ≠ aPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq3 : q ≠ aBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq4 : q ≠ aFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
    wram_simp; exact k₆ q hq h₁ h₂ h₃
  have k₈u : y₈.regs u = F₂ := by rw [hg₈ u (by decide)]; subst hy₇; wram_simp [k₆u]
  wram_exec [hF₈e, hr₈, k₈u, k₈ beta (by decide) (by decide) (by decide) (by decide), hbeta]
  refine WP.name fun y₉ hy₉ => ?_
  have em₉ : y₉.mem = y₈.mem := by subst hy₉; rfl
  have hu₉ : IntAt w y₉.mem F₂ (hi₀ + hi₀ + c) F₈ := by
    rw [em₉]
    exact (hA₄.mono_mem fun a ha => by rw [hm₈' a (by omega), hm₆' a (by omega)]).mono
      (by omega)
  -- `u²`
  wram_call (intMul_call (r := 260) (by norm_num) hw y₉ (z₁ := hi₀ + hi₀ + c)
    (z₂ := hi₀ + hi₀ + c) (F := F₈) (P₁ := F₂) (P₂ := F₂) (by subst hy₉; wram_simp)
    (by subst hy₉; wram_simp) (by subst hy₉; wram_simp) (by subst hy₉; wram_simp)
    hu₉ hu₉ (hfit.of_le (by omega)))
    with y₁₀ ⟨hr₁₀, hA₁₀, hF₁₀, hm₁₀, hg₁₀⟩
  obtain ⟨F₁₀, hF₁₀e⟩ : ∃ F', y₁₀.regs mFrontier = F' := ⟨_, rfl⟩
  replace hr₁₀ : y₁₀.regs mRes = F₈ := hr₁₀
  replace hA₁₀ : IntAt w y₁₀.mem F₈ ((hi₀ + hi₀ + c) * (hi₀ + hi₀ + c)) F₁₀ := hF₁₀e ▸ hA₁₀
  replace hF₁₀ : F₁₀ ≤ F₈ + IntMul.alloc (digitLen w (hi₀ + hi₀ + c).natAbs)
      (digitLen w (hi₀ + hi₀ + c).natAbs) := hF₁₀e ▸ hF₁₀
  have hF₈F₁₀ : F₈ < F₁₀ := hA₁₀.lt
  have hm₁₀' : ∀ a < F₈, y₁₀.mem a = y₈.mem a := fun a ha => by rw [hm₁₀ a ha, em₉]
  have k₁₀ : ∀ q : Fin 260, 36 ≤ q.val → q ≠ frontier → q ≠ t1 → q ≠ u → q ≠ v →
      y₁₀.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [hg₁₀ q hq]; subst hy₉
    have hq1 : q ≠ mPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq2 : q ≠ mPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq3 : q ≠ mBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq4 : q ≠ mFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
    wram_simp; exact k₈ q (by omega) h₁ h₂ h₃
  have k₁₀u : y₁₀.regs u = F₂ := by rw [hg₁₀ u (by decide)]; subst hy₉; wram_simp [k₈u]
  have k₁₀v : y₁₀.regs v = F₆ := by rw [hg₁₀ v (by decide)]; subst hy₉; wram_simp
  wram_exec [hF₁₀e, hr₁₀, k₁₀v, k₁₀ beta (by decide) (by decide) (by decide) (by decide)
    (by decide), hbeta]
  refine WP.name fun y₁₁ hy₁₁ => ?_
  have em₁₁ : y₁₁.mem = y₁₀.mem := by subst hy₁₁; rfl
  have hv₁₁ : IntAt w y₁₁.mem F₆ (lo₀ + lo₀ + c) F₁₀ := by
    rw [em₁₁]; exact (hA₈.mono_mem hm₁₀').mono (by omega)
  -- `v²`
  wram_call (intMul_call (r := 260) (by norm_num) hw y₁₁ (z₁ := lo₀ + lo₀ + c)
    (z₂ := lo₀ + lo₀ + c) (F := F₁₀) (P₁ := F₆) (P₂ := F₆) (by subst hy₁₁; wram_simp)
    (by subst hy₁₁; wram_simp) (by subst hy₁₁; wram_simp) (by subst hy₁₁; wram_simp)
    hv₁₁ hv₁₁ (hfit.of_le (by omega)))
    with y₁₂ ⟨hr₁₂, hA₁₂, hF₁₂, hm₁₂, hg₁₂⟩
  obtain ⟨F₁₂, hF₁₂e⟩ : ∃ F', y₁₂.regs mFrontier = F' := ⟨_, rfl⟩
  replace hr₁₂ : y₁₂.regs mRes = F₁₀ := hr₁₂
  replace hA₁₂ : IntAt w y₁₂.mem F₁₀ ((lo₀ + lo₀ + c) * (lo₀ + lo₀ + c)) F₁₂ := hF₁₂e ▸ hA₁₂
  replace hF₁₂ : F₁₂ ≤ F₁₀ + IntMul.alloc (digitLen w (lo₀ + lo₀ + c).natAbs)
      (digitLen w (lo₀ + lo₀ + c).natAbs) := hF₁₂e ▸ hF₁₂
  have hF₁₀F₁₂ : F₁₀ < F₁₂ := hA₁₂.lt
  have hm₁₂' : ∀ a < F₁₀, y₁₂.mem a = y₁₀.mem a := fun a ha => by rw [hm₁₂ a ha, em₁₁]
  have k₁₂ : ∀ q : Fin 260, 36 ≤ q.val → q ≠ frontier → q ≠ t1 → q ≠ u → q ≠ v → q ≠ t2 →
      y₁₂.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
    rw [hg₁₂ q hq]; subst hy₁₁
    have hq1 : q ≠ mPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq2 : q ≠ mPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq3 : q ≠ mBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq4 : q ≠ mFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
    wram_simp; exact k₁₀ q hq h₁ h₂ h₃ h₄
  have k₁₂u : y₁₂.regs u = F₂ := by rw [hg₁₂ u (by decide)]; subst hy₁₁; wram_simp [k₁₀u]
  have k₁₂v : y₁₂.regs v = F₆ := by rw [hg₁₂ v (by decide)]; subst hy₁₁; wram_simp [k₁₀v]
  have k₁₂t1 : y₁₂.regs t1 = F₈ := by rw [hg₁₂ t1 (by decide)]; subst hy₁₁; wram_simp
  wram_exec [hF₁₂e, hr₁₂, k₁₂t1]
  refine WP.name fun y₁₃ hy₁₃ => ?_
  have em₁₃ : y₁₃.mem = y₁₂.mem := by subst hy₁₃; rfl
  -- the comparison `u² ≤ v²`
  wram_call (intCmp_call (r := 260) (by norm_num) hw y₁₃
    (z₁ := (hi₀ + hi₀ + c) * (hi₀ + hi₀ + c)) (z₂ := (lo₀ + lo₀ + c) * (lo₀ + lo₀ + c))
    (F := F₁₂) (P₁ := F₈) (P₂ := F₁₀) (by subst hy₁₃; wram_simp) (by subst hy₁₃; wram_simp)
    (by rw [em₁₃]; exact (hA₁₀.mono_mem fun a ha => by
      rw [hm₁₂' a (by omega)]).mono (by omega))
    (by rw [em₁₃]; exact hA₁₂) (hfit.of_le (by omega)))
    with y₁₄ ⟨hord₁₄, hm₁₄, hg₁₄⟩
  have k₁₄ : ∀ q : Fin 260, 18 ≤ q.val → q ≠ frontier → q ≠ t2 → y₁₄.regs q = y₁₂.regs q :=
    fun q hq h₁ h₂ => by
      rw [hg₁₄ q hq]; subst hy₁₃
      have hq1 : q ≠ cPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq2 : q ≠ cPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
      wram_simp
  replace hord₁₄ : y₁₄.regs cOrd = _ := hord₁₄
  have hmF : ∀ a < F, y₁₄.mem a = y.mem a := fun a ha => by
    rw [hm₁₄, em₁₃, hm₁₂' a (by omega), hm₁₀' a (by omega), hm₈' a (by omega),
      hm₆' a (by omega), hm₄' a ha]
  have hmem14 : y₁₄.mem = y₁₂.mem := by rw [hm₁₄, em₁₃]
  have hFF₁₂ : F₁₂ ≤ F + chooseAlloc K := by omega
  have hrr : ∀ q : Fin 260, 200 ≤ q.val → q ∉ chooseRegs → y₁₄.regs q = y.regs q := by
    intro q hq hn
    simp only [chooseRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉⟩ := hn
    rw [k₁₄ q (by omega) n₁ n₅, k₁₂ q (by omega) n₁ n₂ n₃ n₄ n₅]
  have k₁₄two : y₁₄.regs two = 2 := by rw [hrr two (by decide) (by decide), htwo]
  have k₁₄hi : y₁₄.regs hi = Phi := by rw [hrr hi (by decide) (by decide), hhi]
  have k₁₄lo : y₁₄.regs lo = Plo := by rw [hrr lo (by decide) (by decide), hlo]
  have k₁₄u : y₁₄.regs u = F₂ := by rw [k₁₄ u (by decide) (by decide) (by decide), k₁₂u]
  have k₁₄v : y₁₄.regs v = F₆ := by rw [k₁₄ v (by decide) (by decide) (by decide), k₁₂v]
  have k₁₄one : y₁₄.regs one = 1 := by rw [hrr one (by decide) (by decide), hone]
  have k₁₄zero : y₁₄.regs zero = 0 := by rw [hrr zero (by decide) (by decide), hzero]
  have k₁₄f : y₁₄.regs frontier = F₁₂ := by rw [hg₁₄ frontier (by decide)]; subst hy₁₃; wram_simp
  -- the data at the end
  have hhiE : IntAt w y₁₄.mem Phi hi₀ F₁₂ := by
    rw [hmem14]
    exact (hhiA.mono_mem fun a ha => by
      rw [hm₁₂' a (by omega), hm₁₀' a (by omega), hm₈' a (by omega), hm₆' a (by omega),
        hm₄' a ha]).mono (by omega)
  have hloE : IntAt w y₁₄.mem Plo lo₀ F₁₂ := by
    rw [hmem14]
    exact (hloA.mono_mem fun a ha => by
      rw [hm₁₂' a (by omega), hm₁₀' a (by omega), hm₈' a (by omega), hm₆' a (by omega),
        hm₄' a ha]).mono (by omega)
  have huE : IntAt w y₁₄.mem F₂ (2 * hi₀ + c) F₁₂ := by
    rw [hmem14, ← h2hu]
    exact (hA₄.mono_mem fun a ha => by
      rw [hm₁₂' a (by omega), hm₁₀' a (by omega), hm₈' a (by omega), hm₆' a (by omega)]).mono
      (by omega)
  have hvE : IntAt w y₁₄.mem F₆ (2 * lo₀ + c) F₁₂ := by
    rw [hmem14, ← h2lv]
    exact (hA₈.mono_mem fun a ha => by
      rw [hm₁₂' a (by omega), hm₁₀' a (by omega)]).mono (by omega)
  have htime : IntAdd.time (digitLen w hi₀.natAbs) (digitLen w hi₀.natAbs) +
      IntAdd.time (digitLen w (hi₀ + hi₀).natAbs) (digitLen w c.natAbs) +
      IntAdd.time (digitLen w lo₀.natAbs) (digitLen w lo₀.natAbs) +
      IntAdd.time (digitLen w (lo₀ + lo₀).natAbs) (digitLen w c.natAbs) +
      IntMul.time (digitLen w (hi₀ + hi₀ + c).natAbs) (digitLen w (hi₀ + hi₀ + c).natAbs) +
      IntMul.time (digitLen w (lo₀ + lo₀ + c).natAbs) (digitLen w (lo₀ + lo₀ + c).natAbs) +
      IntCmp.time (digitLen w ((hi₀ + hi₀ + c) * (hi₀ + hi₀ + c)).natAbs)
        (digitLen w ((lo₀ + lo₀ + c) * (lo₀ + lo₀ + c)).natAbs) + 60 ≤ chooseTime K := by
    unfold chooseTime; omega
  by_cases hcmp : (2 * hi₀ + c) * (2 * hi₀ + c) ≤ (2 * lo₀ + c) * (2 * lo₀ + c)
  · have hordlt : y₁₄.regs cOrd < 2 := by
      rw [hord₁₄, h2hu, h2lv]
      split_ifs <;> omega
    have hch : rrChooseI c lo₀ hi₀ = hi₀ := by
      unfold rrChooseI; rw [ite_eq_left ((abs_le_abs_iff_sq_le _ _).mpr hcmp)]
    have hab : |2 * hi₀ + c| ≤ |2 * lo₀ + c| := (abs_le_abs_iff_sq_le _ _).mpr hcmp
    wram_exec [hordlt, k₁₄two, k₁₄hi, k₁₄u, k₁₄one]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [k₁₄f, hch]; exact hhiE
    · wram_simp [k₁₄f, hch]; exact huE
    · wram_simp; rw [ite_eq_left hab]
    · wram_simp [k₁₄f]; omega
    · wram_simp [k₁₄f]; omega
    · intro a ha; wram_simp; exact hmF a ha
    · intro q hq hn
      have hn' := hn
      simp only [chooseRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉⟩ := hn'
      wram_simp; exact hrr q hq hn
  · have hordlt : ¬ y₁₄.regs cOrd < 2 := by
      rw [hord₁₄, h2hu, h2lv]
      push Not at hcmp
      split_ifs <;> omega
    have hab : ¬ |2 * hi₀ + c| ≤ |2 * lo₀ + c| := fun h => hcmp ((abs_le_abs_iff_sq_le _ _).mp h)
    have hch : rrChooseI c lo₀ hi₀ = lo₀ := by unfold rrChooseI; rw [ite_eq_right hab]
    wram_exec [hordlt, k₁₄two, k₁₄lo, k₁₄v, k₁₄zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [k₁₄f, hch]; exact hloE
    · wram_simp [k₁₄f, hch]; exact hvE
    · wram_simp; rw [ite_eq_right hab]
    · wram_simp [k₁₄f]; omega
    · wram_simp [k₁₄f]; omega
    · intro a ha; wram_simp; exact hmF a ha
    · intro q hq hn
      have hn' := hn
      simp only [chooseRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉⟩ := hn'
      wram_simp; exact hrr q hq hn

/-! ### `test` -/

/-- The registers written by `test` (besides the bank). -/
def testRegs : List (Fin 260) := [frontier, t1, t2, ord]

/-- The instruction bound of `test`, for `|2i + c| < 2 ^ (K + 2)` and `|D|, |d|, |X| < 2 ^ K`. -/
def testTime (K : ℕ) : ℕ :=
  IntMul.time (K + 2) (K + 2) + IntMul.time (2 * K + 4) K + IntMul.time K K +
    IntCmp.time (3 * K + 4) (2 * K) + 40

/-- The cells allocated by `test`. -/
def testAlloc (K : ℕ) : ℕ :=
  IntMul.alloc (K + 2) (K + 2) + IntMul.alloc (2 * K + 4) K + IntMul.alloc K K

/-- **`test` on the word RAM**: `ord = 0` iff `e² D < d X`. -/
theorem test_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 260) {F K : ℕ} {e₀ D d X : ℤ}
    {Pe PD Pd PX : ℕ}
    (hbeta : y.regs beta = radix w) (hf : y.regs frontier = F)
    (he : y.regs e = Pe) (hpD : y.regs pD = PD) (hpd : y.regs pd = Pd) (hpxx : y.regs pxx = PX)
    (heA : IntAt w y.mem Pe e₀ F) (hDA : IntAt w y.mem PD D F) (hdA : IntAt w y.mem Pd d F)
    (hXA : IntAt w y.mem PX X F)
    (heK : e₀.natAbs < 2 ^ (K + 2)) (hDK : D.natAbs < 2 ^ K) (hdK : d.natAbs < 2 ^ K)
    (hXK : X.natAbs < 2 ^ K) (hfit : Fits w (F + testAlloc K)) :
    ∃ y', ExecWithin w test y y' (testTime K) ∧
      (y'.regs ord = 0 ↔ e₀ * e₀ * D < d * X) ∧
      F ≤ y'.regs frontier ∧ y'.regs frontier ≤ F + testAlloc K ∧
      (∀ a < F, y'.mem a = y.mem a) ∧
      ∀ q : Fin 260, 200 ≤ q.val → q ∉ testRegs → y'.regs q = y.regs q := by
  have de : digitLen w e₀.natAbs ≤ K + 2 := digitLen_le_of_lt_pow hw heK
  have dD : digitLen w D.natAbs ≤ K := digitLen_le_of_lt_pow hw hDK
  have dd : digitLen w d.natAbs ≤ K := digitLen_le_of_lt_pow hw hdK
  have dX : digitLen w X.natAbs ≤ K := digitLen_le_of_lt_pow hw hXK
  have hee : (e₀ * e₀).natAbs < 2 ^ (2 * K + 4) := by
    rw [Int.natAbs_mul, show 2 * K + 4 = (K + 2) + (K + 2) by ring, pow_add]
    exact Nat.mul_lt_mul'' heK heK
  have dee : digitLen w (e₀ * e₀).natAbs ≤ 2 * K + 4 := digitLen_le_of_lt_pow hw hee
  have deeD : digitLen w (e₀ * e₀ * D).natAbs ≤ 3 * K + 4 :=
    (digitLen_mul_le' hw hee hDK).trans (by omega)
  have ddX : digitLen w (d * X).natAbs ≤ 2 * K := (digitLen_mul_le' hw hdK hXK).trans (by omega)
  have tm1 := intMul_time_le de de
  have tm2 : IntMul.time (digitLen w (e₀ * e₀).natAbs) (digitLen w D.natAbs) ≤
      IntMul.time (2 * K + 4) K := by
    unfold IntMul.time
    have : digitLen w (e₀ * e₀).natAbs * digitLen w D.natAbs ≤ (2 * K + 4) * K :=
      Nat.mul_le_mul dee dD
    have e1 : 13 * digitLen w (e₀ * e₀).natAbs * digitLen w D.natAbs =
        13 * (digitLen w (e₀ * e₀).natAbs * digitLen w D.natAbs) := by ring
    have e2 : 13 * (2 * K + 4) * K = 13 * ((2 * K + 4) * K) := by ring
    omega
  have tm3 := intMul_time_le dd dX
  have tc : IntCmp.time (digitLen w (e₀ * e₀ * D).natAbs) (digitLen w (d * X).natAbs) ≤
      IntCmp.time (3 * K + 4) (2 * K) := by unfold IntCmp.time; omega
  have am1 := intMul_alloc_le de de
  have am2 : IntMul.alloc (digitLen w (e₀ * e₀).natAbs) (digitLen w D.natAbs) ≤
      IntMul.alloc (2 * K + 4) K := by unfold IntMul.alloc; omega
  have am3 := intMul_alloc_le dd dX
  have hal : testAlloc K = IntMul.alloc (K + 2) (K + 2) + IntMul.alloc (2 * K + 4) K +
      IntMul.alloc K K := rfl
  unfold test
  wram_exec [he, hbeta, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  -- `e²`
  wram_call (intMul_call (r := 260) (by norm_num) hw y₁ (z₁ := e₀) (z₂ := e₀) (F := F)
    (P₁ := Pe) (P₂ := Pe) (by subst hy₁; wram_simp [hbeta]) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by rw [em₁]; exact heA) (by rw [em₁]; exact heA) (hfit.of_le (by omega)))
    with y₂ ⟨hr₂, hA₂, hF₂, hm₂, hg₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  replace hr₂ : y₂.regs mRes = F := hr₂
  replace hA₂ : IntAt w y₂.mem F (e₀ * e₀) F₂ := hF₂e ▸ hA₂
  replace hF₂ : F₂ ≤ F + IntMul.alloc (digitLen w e₀.natAbs) (digitLen w e₀.natAbs) := hF₂e ▸ hF₂
  have hFF₂ : F < F₂ := hA₂.lt
  have hm₂' : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have k₂ : ∀ q : Fin 260, 36 ≤ q.val → y₂.regs q = y.regs q := fun q hq => by
    rw [hg₂ q hq]; subst hy₁
    have hq1 : q ≠ mPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq2 : q ≠ mPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq3 : q ≠ mBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq4 : q ≠ mFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
    wram_simp
  wram_exec [hF₂e, hr₂, k₂ pD (by decide), hpD, k₂ beta (by decide), hbeta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  -- `e² D`
  wram_call (intMul_call (r := 260) (by norm_num) hw y₃ (z₁ := e₀ * e₀) (z₂ := D) (F := F₂)
    (P₁ := F) (P₂ := PD) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by rw [em₃]; exact hA₂) (by rw [em₃]; exact (hDA.mono_mem hm₂').mono hFF₂.le)
    (hfit.of_le (by omega)))
    with y₄ ⟨hr₄, hA₄, hF₄, hm₄, hg₄⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs mFrontier = F' := ⟨_, rfl⟩
  replace hr₄ : y₄.regs mRes = F₂ := hr₄
  replace hA₄ : IntAt w y₄.mem F₂ (e₀ * e₀ * D) F₄ := hF₄e ▸ hA₄
  replace hF₄ : F₄ ≤ F₂ + IntMul.alloc (digitLen w (e₀ * e₀).natAbs) (digitLen w D.natAbs) :=
    hF₄e ▸ hF₄
  have hF₂F₄ : F₂ < F₄ := hA₄.lt
  have hm₄' : ∀ a < F, y₄.mem a = y.mem a := fun a ha => by
    rw [hm₄ a (by omega), em₃, hm₂' a ha]
  have k₄ : ∀ q : Fin 260, 36 ≤ q.val → q ≠ frontier → q ≠ t1 → y₄.regs q = y.regs q :=
    fun q hq h₁ h₂ => by
      rw [hg₄ q hq]; subst hy₃
      have hq1 : q ≠ mPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq2 : q ≠ mPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq3 : q ≠ mBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq4 : q ≠ mFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
      wram_simp; exact k₂ q hq
  wram_exec [hF₄e, hr₄, k₄ pd (by decide) (by decide) (by decide), hpd,
    k₄ pxx (by decide) (by decide) (by decide), hpxx, k₄ beta (by decide) (by decide) (by decide),
    hbeta]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  -- `d X`
  wram_call (intMul_call (r := 260) (by norm_num) hw y₅ (z₁ := d) (z₂ := X) (F := F₄)
    (P₁ := Pd) (P₂ := PX) (by subst hy₅; wram_simp) (by subst hy₅; wram_simp)
    (by subst hy₅; wram_simp) (by subst hy₅; wram_simp)
    (by rw [em₅]; exact (hdA.mono_mem hm₄').mono (by omega))
    (by rw [em₅]; exact (hXA.mono_mem hm₄').mono (by omega)) (hfit.of_le (by omega)))
    with y₆ ⟨hr₆, hA₆, hF₆, hm₆, hg₆⟩
  obtain ⟨F₆, hF₆e⟩ : ∃ F', y₆.regs mFrontier = F' := ⟨_, rfl⟩
  replace hr₆ : y₆.regs mRes = F₄ := hr₆
  replace hA₆ : IntAt w y₆.mem F₄ (d * X) F₆ := hF₆e ▸ hA₆
  replace hF₆ : F₆ ≤ F₄ + IntMul.alloc (digitLen w d.natAbs) (digitLen w X.natAbs) := hF₆e ▸ hF₆
  have hF₄F₆ : F₄ < F₆ := hA₆.lt
  have hm₆' : ∀ a < F₄, y₆.mem a = y₄.mem a := fun a ha => by rw [hm₆ a ha, em₅]
  have k₆ : ∀ q : Fin 260, 36 ≤ q.val → q ≠ frontier → q ≠ t1 → q ≠ t2 →
      y₆.regs q = y.regs q := fun q hq h₁ h₂ h₃ => by
    rw [hg₆ q hq]; subst hy₅
    have hq1 : q ≠ mPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq2 : q ≠ mPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq3 : q ≠ mBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq4 : q ≠ mFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
    wram_simp; exact k₄ q hq h₁ h₂
  have k₆t1 : y₆.regs t1 = F₂ := by rw [hg₆ t1 (by decide)]; subst hy₅; wram_simp
  wram_exec [hF₆e, hr₆, k₆t1]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  wram_call (intCmp_call (r := 260) (by norm_num) hw y₇ (z₁ := e₀ * e₀ * D) (z₂ := d * X)
    (F := F₆) (P₁ := F₂) (P₂ := F₄) (by subst hy₇; wram_simp) (by subst hy₇; wram_simp)
    (by rw [em₇]; exact (hA₄.mono_mem hm₆').mono (by omega)) (by rw [em₇]; exact hA₆)
    (hfit.of_le (by omega)))
    with y₈ ⟨hord₈, hm₈, hg₈⟩
  replace hord₈ : y₈.regs cOrd = _ := hord₈
  have k₈ : ∀ q : Fin 260, 18 ≤ q.val → q ≠ frontier → q ≠ t2 → y₈.regs q = y₆.regs q :=
    fun q hq h₁ h₂ => by
      rw [hg₈ q hq]; subst hy₇
      have hq1 : q ≠ cPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq2 : q ≠ cPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
      wram_simp
  have k₈f : y₈.regs frontier = F₆ := by rw [hg₈ frontier (by decide)]; subst hy₇; wram_simp
  have hmF : ∀ a < F, y₈.mem a = y.mem a := fun a ha => by
    rw [hm₈, em₇, hm₆' a (by omega), hm₄' a ha]
  wram_exec
  refine ⟨by unfold testTime; omega, ?_, ?_, ?_, fun a ha => ?_, fun q hq hn => ?_⟩
  · wram_simp
    rw [hord₈]
    constructor
    · intro h; split_ifs at h with h₁ h₂; exact h₁
    · intro h; rw [ite_eq_left h]
  · wram_simp [k₈f]; omega
  · wram_simp [k₈f]; omega
  · wram_simp; exact hmF a ha
  · have hn' := hn
    simp only [testRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, n₄⟩ := hn'
    wram_simp
    rw [k₈ q (by omega) n₁ n₃, k₆ q (by omega) n₁ n₂ n₃]

/-! ### `call` -/

/-- The registers written by `call` (besides the bank). -/
def callRegs : List (Fin 260) := [frontier, t1, ps, py, pyy]

/-- The instruction bound of `call`, for `|i| < 2 ^ K` and squared norms below `2 ^ K`. -/
def callTime (S : CvppSpec) (m N P K : ℕ) : ℕ :=
  IntAdd.time K K + IntNeg.time (K + 1) + AxpyW.time m (K + 1) + S.time m N P K +
    LLLVec.time m (K + 2) + 60

/-- The cells allocated by `call`. -/
def callAlloc (S : CvppSpec) (m N P K : ℕ) : ℕ :=
  IntAdd.alloc K K + IntNeg.alloc (K + 1) + AxpyW.alloc m (K + 1) + S.time m N P K +
    LLLVec.alloc m (K + 2)

/-- The oracle target `t + i (2 bₙ)` as computed: `t − (−2i) bₙ`. -/
theorem axpyVec_target (t bn : Fin m → ℤ) (i : ℤ) :
    axpyVec t (-(i + i)) bn = t + i • ((2 : ℤ) • bn) := by
  funext c; simp [axpyVec]; ring

/-- **`call` on the word RAM**: the oracle target `s = t + i (2 bₙ)`, the answer
`y = cvppZ r W s` and `y ⬝ᵥ y`. -/
theorem call_exec (S : CvppSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 260) {F K r : ℕ} {i₀ : ℤ}
    {B : Fin r → Fin m → ℤ} {W : List (Fin m → ℤ)} {t bn : Fin m → ℤ}
    {Pi Pt Pbn Pw Pz Pzv : ℕ}
    (hB : LinearIndependent ℤ B)
    (hW : ∀ v, v ∈ W ↔ MV13.toE v ∈ MV13.relevantSet (MV13.latOf (MV13.rowsE B)))
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpi : x.regs pi = Pi) (hpt : x.regs pt = Pt) (hpbn : x.regs pbn = Pbn)
    (hpw : x.regs pw = Pw) (hnw : x.regs nw = W.length) (hpz : x.regs pz = Pz)
    (hpzv : x.regs pzv = Pzv) (hlen : x.regs len = m) (hpow : x.regs pow2 = 2 ^ r)
    (hiA : IntAt w x.mem Pi i₀ F) (htA : PVecAt w x.mem Pt t F) (hbnA : PVecAt w x.mem Pbn bn F)
    (hWA : VNListAt w x.mem Pw W F) (hzA : IntAt w x.mem Pz 0 F)
    (hzvA : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F)
    (hiK : i₀.natAbs < 2 ^ K) (htK : t ⬝ᵥ t < 2 ^ K) (hbnK : bn ⬝ᵥ bn < 2 ^ K)
    (hsK : (t + i₀ • ((2 : ℤ) • bn)) ⬝ᵥ (t + i₀ • ((2 : ℤ) • bn)) < 2 ^ K)
    (hWK : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ K)
    (hfit : Fits w (F + callAlloc S m W.length (2 ^ r) K)) :
    ∃ y, ExecWithin w (call S) x y (callTime S m W.length (2 ^ r) K) ∧
      PVecAt w y.mem (y.regs py) (MV13.cvppZ r W (t + i₀ • ((2 : ℤ) • bn))) (y.regs frontier) ∧
      IntAt w y.mem (y.regs pyy) (MV13.cvppZ r W (t + i₀ • ((2 : ℤ) • bn)) ⬝ᵥ
        MV13.cvppZ r W (t + i₀ • ((2 : ℤ) • bn))) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + callAlloc S m W.length (2 ^ r) K ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 260, 200 ≤ q.val → q ∉ callRegs → y.regs q = x.regs q := by
  set sv := t + i₀ • ((2 : ℤ) • bn) with hsv
  set yv := MV13.cvppZ r W sv with hyv
  -- the answer is at most as long as the target (Theorem 4.2)
  have hyy : yv ⬝ᵥ yv ≤ sv ⬝ᵥ sv := by
    have h := (MV13.theorem_4_2 hB hW sv).2.2.2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [MV13.norm_sq_toE, MV13.norm_sq_toE] at h2
    exact_mod_cast h2
  -- digit bounds
  have di : digitLen w i₀.natAbs ≤ K := digitLen_le_of_lt_pow hw hiK
  have h2i : (i₀ + i₀).natAbs < 2 ^ (K + 1) := by
    have := Int.natAbs_add_le i₀ i₀; rw [pow_succ]; omega
  have d2i : digitLen w (i₀ + i₀).natAbs ≤ K + 1 := digitLen_le_of_lt_pow hw h2i
  have hK1 : (2 : ℕ) ^ K < 2 ^ (K + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have htc : ∀ c, (t c).natAbs < 2 ^ (K + 1) := fun c => by
    have h1 := natAbs_entry_le t c
    have : ((t c).natAbs : ℤ) < 2 ^ (K + 1) := by
      have : ((2 : ℕ) ^ (K + 1) : ℤ) = 2 ^ (K + 1) := by push_cast; ring
      have h3 : (2 : ℤ) ^ K < 2 ^ (K + 1) := by exact_mod_cast hK1
      linarith
    exact_mod_cast this
  have hbc : ∀ c, (bn c).natAbs < 2 ^ (K + 1) := fun c => by
    have h1 := natAbs_entry_le bn c
    have : ((bn c).natAbs : ℤ) < 2 ^ (K + 1) := by
      have h3 : (2 : ℤ) ^ K < 2 ^ (K + 1) := by exact_mod_cast hK1
      linarith
    exact_mod_cast this
  have hnegK : (-(i₀ + i₀)).natAbs < 2 ^ (K + 1) := by rw [Int.natAbs_neg]; exact h2i
  have hyX : yv ⬝ᵥ yv ≤ ((2 ^ K : ℕ) : ℤ) := by push_cast; linarith
  have hXK : 2 * 2 ^ K < 2 ^ (K + 2) := by
    rw [show K + 2 = K + 1 + 1 by ring, pow_succ, pow_succ]; have := Nat.one_le_two_pow (n := K)
    omega
  have ta := intAdd_time_le di di
  have tn := intNeg_time_le d2i
  have aa := intAdd_alloc_le di di
  have an := intNeg_alloc_le d2i
  have hal : callAlloc S m W.length (2 ^ r) K = IntAdd.alloc K K + IntNeg.alloc (K + 1) +
      AxpyW.alloc m (K + 1) + S.time m W.length (2 ^ r) K + LLLVec.alloc m (K + 2) := rfl
  have htm : callTime S m W.length (2 ^ r) K = IntAdd.time K K + IntNeg.time (K + 1) +
      AxpyW.time m (K + 1) + S.time m W.length (2 ^ r) K + LLLVec.time m (K + 2) + 60 := rfl
  unfold call
  wram_exec [hpi, hbeta, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  -- `2i`
  wram_call (intAdd_call (r := 260) (by norm_num) hw y₁ (z₁ := i₀) (z₂ := i₀) (F := F)
    (P₁ := Pi) (P₂ := Pi) (by subst hy₁; wram_simp [hbeta]) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by rw [em₁]; exact hiA) (by rw [em₁]; exact hiA) (hfit.of_le (by omega)))
    with y₂ ⟨hr₂, hA₂, hF₂, hm₂, hg₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs aFrontier = F' := ⟨_, rfl⟩
  replace hr₂ : y₂.regs aRes = F := hr₂
  replace hA₂ : IntAt w y₂.mem F (i₀ + i₀) F₂ := hF₂e ▸ hA₂
  replace hF₂ : F₂ ≤ F + IntAdd.alloc (digitLen w i₀.natAbs) (digitLen w i₀.natAbs) := hF₂e ▸ hF₂
  have hFF₂ : F < F₂ := hA₂.lt
  have hm₂' : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have k₂ : ∀ q : Fin 260, 30 ≤ q.val → y₂.regs q = x.regs q := fun q hq => by
    rw [hg₂ q hq]; subst hy₁
    have hq1 : q ≠ aPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq2 : q ≠ aPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq3 : q ≠ aBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq4 : q ≠ aFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
    wram_simp
  wram_exec [hF₂e, hr₂, k₂ beta (by decide), hbeta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  -- `−2i`
  wram_call (intNeg_call (r := 260) (by norm_num) hw y₃ (z := i₀ + i₀) (F := F₂) (P := F)
    (by subst hy₃; wram_simp) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by rw [em₃]; exact hA₂) (hfit.of_le (by omega)))
    with y₄ ⟨hr₄, hA₄, hF₄, hm₄, hg₄⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs nFrontier = F' := ⟨_, rfl⟩
  replace hr₄ : y₄.regs nRes = F₂ := hr₄
  replace hA₄ : IntAt w y₄.mem F₂ (-(i₀ + i₀)) F₄ := hF₄e ▸ hA₄
  replace hF₄ : F₄ ≤ F₂ + IntNeg.alloc (digitLen w (i₀ + i₀).natAbs) := hF₄e ▸ hF₄
  have hF₂F₄ : F₂ < F₄ := hA₄.lt
  have hm₄' : ∀ a < F, y₄.mem a = x.mem a := fun a ha => by
    rw [hm₄ a (by omega), em₃, hm₂' a ha]
  have k₄ : ∀ q : Fin 260, 30 ≤ q.val → q ≠ frontier → q ≠ t1 → y₄.regs q = x.regs q :=
    fun q hq h₁ h₂ => by
      rw [hg₄ q (by omega)]; subst hy₃
      have hq1 : q ≠ nPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq2 : q ≠ nBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq3 : q ≠ nFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
      wram_simp; exact k₂ q hq
  wram_exec [hF₄e, hr₄, k₄ pt (by decide) (by decide) (by decide), hpt,
    k₄ pbn (by decide) (by decide) (by decide), hpbn, k₄ len (by decide) (by decide) (by decide),
    hlen, k₄ beta (by decide) (by decide) (by decide), hbeta]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  -- `s = t + 2i bₙ`
  wram_call (AxpyW.exec_rename (natBank (k := 96) (n := 260) (by norm_num))
    (natBank_injective _) hw y₅ (Pu := Pt) (Pv := Pbn) (Pr := F₂) (F := F₄) (K := K + 1)
    (u := t) (v := bn) (r := -(i₀ + i₀))
    (by subst hy₅; wram_simp) (by subst hy₅; wram_simp) (by subst hy₅; wram_simp)
    (by subst hy₅; wram_simp) (by subst hy₅; wram_simp) (by subst hy₅; wram_simp)
    (by rw [em₅]; exact (htA.mono_mem hm₄').mono (by omega))
    (by rw [em₅]; exact (hbnA.mono_mem hm₄').mono (by omega))
    (by rw [em₅]; exact hA₄) htc hbc hnegK (hfit.of_le (by omega)))
    with y₆ ⟨hres₆, hT₆, hF₆, hF₆', hm₆, -, -, -, -, -, hout₆⟩
  obtain ⟨F₆, hF₆e⟩ : ∃ F', y₆.regs xFrontier = F' := ⟨_, rfl⟩
  replace hres₆ : y₆.regs xRes = F₄ := hres₆
  replace hT₆ : PVecAt w y₆.mem F₄ sv F₆ := by
    have h := hF₆e ▸ hT₆
    rw [hsv, ← axpyVec_target]
    exact h
  replace hF₆ : F₄ + m ≤ F₆ := hF₆e ▸ hF₆
  replace hF₆' : F₆ ≤ F₄ + AxpyW.alloc m (K + 1) := hF₆e ▸ hF₆'
  have hm₆' : ∀ a < F, y₆.mem a = x.mem a := fun a ha => by
    rw [hm₆ a (by omega), em₅, hm₄' a ha]
  have k₆ : ∀ q : Fin 260, 96 ≤ q.val → q ≠ frontier → q ≠ t1 → y₆.regs q = x.regs q :=
    fun q hq h₁ h₂ => by
      rw [hout₆ q (natBank_ne _ hq)]; subst hy₅
      have hq1 : q ≠ xPu := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq2 : q ≠ xPv := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq3 : q ≠ xPr := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq4 : q ≠ xLen := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq5 : q ≠ xBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq6 : q ≠ xFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
      wram_simp; exact k₄ q (by omega) h₁ h₂
  wram_exec [hF₆e, hres₆, k₆ pw (by decide) (by decide) (by decide), hpw,
    k₆ nw (by decide) (by decide) (by decide), hnw, k₆ pz (by decide) (by decide) (by decide), hpz,
    k₆ pzv (by decide) (by decide) (by decide), hpzv, k₆ len (by decide) (by decide) (by decide),
    hlen, k₆ pow2 (by decide) (by decide) (by decide), hpow,
    k₆ beta (by decide) (by decide) (by decide), hbeta, k₆ half (by decide) (by decide) (by decide),
    hhalf]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  -- `y = CVPP(s)`
  wram_call (S.exec_rename (natBank (k := 200) (n := 260) (by norm_num)) (natBank_injective _)
    hw y₇ (F := F₆) (b := K) (Pw := Pw) (Pt := F₄) (Pz := Pz) (Pzv := Pzv) (B := B) (W := W)
    (t := sv) hB hW
    (by subst hy₇; wram_simp) (by subst hy₇; wram_simp) (by subst hy₇; wram_simp)
    (by subst hy₇; wram_simp) (by subst hy₇; wram_simp) (by subst hy₇; wram_simp)
    (by subst hy₇; wram_simp) (by subst hy₇; wram_simp) (by subst hy₇; wram_simp)
    (by subst hy₇; wram_simp)
    (by rw [em₇]; exact (hWA.mono_mem hm₆').mono (by omega))
    (by rw [em₇]; exact hT₆)
    (by rw [em₇]; exact (hzA.mono_mem hm₆').mono (by omega))
    (by rw [em₇]; exact (hzvA.mono_mem hm₆').mono (by omega)) hsK hWK
    (hfit.of_le (by omega)))
    with y₈ ⟨hY₈, hF₈, hF₈', hm₈, -, -, -, -, -, -, -, -, -, hout₈⟩
  obtain ⟨F₈, hF₈e⟩ : ∃ F', y₈.regs kFrontier = F' := ⟨_, rfl⟩
  obtain ⟨Y₈, hY₈e⟩ : ∃ p, y₈.regs kRes = p := ⟨_, rfl⟩
  replace hY₈ : PVecAt w y₈.mem Y₈ yv F₈ := hF₈e ▸ hY₈e ▸ hY₈
  replace hF₈ : F₆ ≤ F₈ := hF₈e ▸ hF₈
  replace hF₈' : F₈ ≤ F₆ + S.time m W.length (2 ^ r) K := hF₈e ▸ hF₈'
  have hm₈' : ∀ a < F, y₈.mem a = x.mem a := fun a ha => by
    rw [hm₈ a (by omega), em₇, hm₆' a ha]
  have k₈ : ∀ q : Fin 260, 200 ≤ q.val → q ≠ frontier → q ≠ t1 → q ≠ ps →
      y₈.regs q = x.regs q := fun q hq h₁ h₂ h₃ => by
    rw [hout₈ q (natBank_ne _ hq)]; subst hy₇
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈, c₁₉,
      c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂, c₃₃, c₃₄, c₃₅, c₃₆, c₃₇,
      c₃₈, c₃₉⟩ := bank_ne hq
    wram_simp; exact k₆ q (by omega) h₁ h₂
  wram_exec [hF₈e, hY₈e, k₈ len (by decide) (by decide) (by decide) (by decide), hlen,
    k₈ pz (by decide) (by decide) (by decide) (by decide), hpz,
    k₈ beta (by decide) (by decide) (by decide) (by decide), hbeta]
  refine WP.name fun y₉ hy₉ => ?_
  have em₉ : y₉.mem = y₈.mem := by subst hy₉; rfl
  -- `y ⬝ᵥ y`
  wram_call (dot_exec (natBank (k := 80) (n := 260) (by norm_num)) (natBank_injective _) hw y₉
    (P1 := Y₈) (P2 := Y₈) (Pz := Pz) (F := F₈) (X := 2 ^ K) (K := K + 2) (u := yv) (v := yv)
    (by subst hy₉; wram_simp) (by subst hy₉; wram_simp) (by subst hy₉; wram_simp)
    (by subst hy₉; wram_simp) (by subst hy₉; wram_simp) (by subst hy₉; wram_simp)
    (by rw [em₉]; exact hY₈) (by rw [em₉]; exact hY₈)
    (by rw [em₉]; exact (hzA.mono_mem hm₈').mono (by omega)) hyX hyX hXK
    (hfit.of_le (by omega)))
    with y₁₀ ⟨hN₁₀, hm₁₀, hF₁₀, hF₁₀', hout₁₀⟩
  obtain ⟨F₁₀, hF₁₀e⟩ : ∃ F', y₁₀.regs dFrontier = F' := ⟨_, rfl⟩
  obtain ⟨Q₁₀, hQ₁₀⟩ : ∃ p, y₁₀.regs dRes = p := ⟨_, rfl⟩
  replace hN₁₀ : IntAt w y₁₀.mem Q₁₀ (yv ⬝ᵥ yv) F₁₀ := hF₁₀e ▸ hQ₁₀ ▸ hN₁₀
  replace hF₁₀ : F₈ ≤ F₁₀ := hF₁₀e ▸ hF₁₀
  replace hF₁₀' : F₁₀ ≤ F₈ + LLLVec.alloc m (K + 2) := hF₁₀e ▸ hF₁₀'
  have hm₁₀' : ∀ a < F₈, y₁₀.mem a = y₈.mem a := fun a ha => by rw [hm₁₀ a ha, em₉]
  have k₁₀ : ∀ q : Fin 260, 200 ≤ q.val → q ≠ frontier → q ≠ t1 → q ≠ ps → q ≠ py →
      y₁₀.regs q = x.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [hout₁₀ q (natBank_ne _ (by omega))]; subst hy₉
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈, c₁₉,
      c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂, c₃₃, c₃₄, c₃₅, c₃₆, c₃₇,
      c₃₈, c₃₉⟩ := bank_ne hq
    wram_simp; exact k₈ q hq h₁ h₂ h₃
  have k₁₀py : y₁₀.regs py = Y₈ := by
    rw [hout₁₀ py (natBank_ne _ (by decide))]; subst hy₉; wram_simp
  wram_exec [hF₁₀e, hQ₁₀]
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, fun q hq hn => ?_⟩
  · wram_simp [k₁₀py]
    exact (hY₈.mono_mem hm₁₀').mono hF₁₀
  · wram_simp; exact hN₁₀
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp; rw [hm₁₀' a (by omega), hm₈' a ha]
  · have hn' := hn
    simp only [callRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hn'
    wram_simp
    exact k₁₀ q hq n₁ n₂ n₃ n₄

/-! ### `update` -/

/-- A nonnegative integer below `2 ^ K` has absolute value below `2 ^ K`. -/
theorem natAbs_lt_of_nonneg_lt {z : ℤ} {K : ℕ} (h0 : 0 ≤ z) (h : z < 2 ^ K) : z.natAbs < 2 ^ K := by
  have : ((z.natAbs : ℕ) : ℤ) < ((2 ^ K : ℕ) : ℤ) := by
    rw [Int.natAbs_of_nonneg h0]; push_cast; exact h
  exact_mod_cast this

/-- The registers written by `moveHi` (besides the bank). -/
def moveRegs : List (Fin 260) := [frontier, hi, lo]

/-- **`moveHi` on the word RAM.** -/
theorem moveHi_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 260) {F K : ℕ} {lo₀ hi₀ : ℤ}
    {Plo Phi P1 Pm1 b : ℕ}
    (hbeta : x₀.regs beta = radix w) (hf : x₀.regs frontier = F)
    (hlo : x₀.regs lo = Plo) (hhi : x₀.regs hi = Phi)
    (hp1 : x₀.regs p1 = P1) (hpm1 : x₀.regs pm1 = Pm1) (hisHi : x₀.regs isHi = b)
    (hb : b = 0 ∨ b = 1) (hone : x₀.regs one = 1)
    (hloA : IntAt w x₀.mem Plo lo₀ F) (hhiA : IntAt w x₀.mem Phi hi₀ F)
    (h1A : IntAt w x₀.mem P1 1 F) (hm1A : IntAt w x₀.mem Pm1 (-1) F)
    (hloK : lo₀.natAbs < 2 ^ K) (hhiK : hi₀.natAbs < 2 ^ K) (hK : 1 ≤ K)
    (hfit : Fits w (F + IntAdd.alloc K K)) :
    ∃ y, ExecWithin w moveHi x₀ y (IntAdd.time K K + 10) ∧
      IntAt w y.mem (y.regs lo) (if b = 1 then lo₀ else lo₀ - 1) (y.regs frontier) ∧
      IntAt w y.mem (y.regs hi) (if b = 1 then hi₀ + 1 else hi₀) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + IntAdd.alloc K K ∧
      (∀ a < F, y.mem a = x₀.mem a) ∧
      ∀ q : Fin 260, 200 ≤ q.val → q ∉ moveRegs → y.regs q = x₀.regs q := by
  have dlo : digitLen w lo₀.natAbs ≤ K := digitLen_le_of_lt_pow hw hloK
  have dhi : digitLen w hi₀.natAbs ≤ K := digitLen_le_of_lt_pow hw hhiK
  have h1K : (1 : ℤ).natAbs < 2 ^ K := by
    show 1 < 2 ^ K; exact Nat.one_lt_two_pow (by omega)
  have d1 : digitLen w (1 : ℤ).natAbs ≤ K := digitLen_le_of_lt_pow hw h1K
  have dm1 : digitLen w (-1 : ℤ).natAbs ≤ K := by simpa using d1
  have ta1 := intAdd_time_le dhi d1
  have ta2 := intAdd_time_le dlo dm1
  have aa1 := intAdd_alloc_le dhi d1
  have aa2 := intAdd_alloc_le dlo dm1
  have hFlo := hloA.lt
  rcases hb with rfl | rfl
  · -- `lo ← lo − 1`
    unfold moveHi
    wram_exec [hisHi, hone, hlo, hpm1, hbeta, hf]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = x₀.mem := by subst hy₁; rfl
    wram_call (intAdd_call (r := 260) (by norm_num) hw y₁ (z₁ := lo₀) (z₂ := -1) (F := F)
      (P₁ := Plo) (P₂ := Pm1) (by subst hy₁; wram_simp [hbeta]) (by subst hy₁; wram_simp)
      (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
      (by rw [em₁]; exact hloA) (by rw [em₁]; exact hm1A) (hfit.of_le (by omega)))
      with y₂ ⟨hr₂, hA₂, hF₂, hm₂, hg₂⟩
    obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs aFrontier = F' := ⟨_, rfl⟩
    replace hr₂ : y₂.regs aRes = F := hr₂
    replace hA₂ : IntAt w y₂.mem F (lo₀ + -1) F₂ := hF₂e ▸ hA₂
    replace hF₂ : F₂ ≤ F + IntAdd.alloc (digitLen w lo₀.natAbs) (digitLen w (-1 : ℤ).natAbs) :=
      hF₂e ▸ hF₂
    have hFF₂ : F < F₂ := hA₂.lt
    have hm₂' : ∀ a < F, y₂.mem a = x₀.mem a := fun a ha => by rw [hm₂ a ha, em₁]
    have k₂ : ∀ q : Fin 260, 30 ≤ q.val → y₂.regs q = x₀.regs q := fun q hq => by
      rw [hg₂ q hq]; subst hy₁
      have hq1 : q ≠ aPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq2 : q ≠ aPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq3 : q ≠ aBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq4 : q ≠ aFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
      wram_simp
    wram_exec [hF₂e, hr₂]
    refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, fun q hq hn => ?_⟩
    · wram_simp
      have : lo₀ + -1 = lo₀ - 1 := by ring
      rw [this] at hA₂; exact hA₂
    · wram_simp [k₂ hi (by decide), hhi]
      exact (hhiA.mono_mem hm₂').mono hFF₂.le
    · wram_simp; omega
    · wram_simp; omega
    · wram_simp; exact hm₂' a ha
    · have hn' := hn
      simp only [moveRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨n₁, n₂, n₃⟩ := hn'
      wram_simp; exact k₂ q (by omega)
  · -- `hi ← hi + 1`
    unfold moveHi
    wram_exec [hisHi, hone, hhi, hp1, hbeta, hf]
    refine WP.name fun y₁ hy₁ => ?_
    have em₁ : y₁.mem = x₀.mem := by subst hy₁; rfl
    wram_call (intAdd_call (r := 260) (by norm_num) hw y₁ (z₁ := hi₀) (z₂ := 1) (F := F)
      (P₁ := Phi) (P₂ := P1) (by subst hy₁; wram_simp [hbeta]) (by subst hy₁; wram_simp)
      (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
      (by rw [em₁]; exact hhiA) (by rw [em₁]; exact h1A) (hfit.of_le (by omega)))
      with y₂ ⟨hr₂, hA₂, hF₂, hm₂, hg₂⟩
    obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs aFrontier = F' := ⟨_, rfl⟩
    replace hr₂ : y₂.regs aRes = F := hr₂
    replace hA₂ : IntAt w y₂.mem F (hi₀ + 1) F₂ := hF₂e ▸ hA₂
    replace hF₂ : F₂ ≤ F + IntAdd.alloc (digitLen w hi₀.natAbs) (digitLen w (1 : ℤ).natAbs) :=
      hF₂e ▸ hF₂
    have hFF₂ : F < F₂ := hA₂.lt
    have hm₂' : ∀ a < F, y₂.mem a = x₀.mem a := fun a ha => by rw [hm₂ a ha, em₁]
    have k₂ : ∀ q : Fin 260, 30 ≤ q.val → y₂.regs q = x₀.regs q := fun q hq => by
      rw [hg₂ q hq]; subst hy₁
      have hq1 : q ≠ aPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq2 : q ≠ aPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq3 : q ≠ aBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq4 : q ≠ aFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
      wram_simp
    wram_exec [hF₂e, hr₂]
    refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, fun q hq hn => ?_⟩
    · wram_simp [k₂ lo (by decide), hlo]
      exact (hloA.mono_mem hm₂').mono hFF₂.le
    · wram_simp; exact hA₂
    · wram_simp; omega
    · wram_simp; omega
    · wram_simp; exact hm₂' a ha
    · have hn' := hn
      simp only [moveRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨n₁, n₂, n₃⟩ := hn'
      wram_simp; exact k₂ q (by omega)

/-- The registers written by `update` (besides the bank). -/
def updateRegs : List (Fin 260) := [ord, px, pxx, t1, frontier, hi, lo]

/-- The instruction bound of `update`. -/
def updateTime (K : ℕ) : ℕ := IntCmp.time K K + IntAdd.time K K + 30

/-- **`update` on the word RAM**: keep the shorter of `x` and `y`, then move `hi` up (if
`isHi = 1`) or `lo` down. -/
theorem update_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 260) {F K : ℕ} {lo₀ hi₀ : ℤ}
    {xv yv : Fin m → ℤ} {Plo Phi Px Pxx Py Pyy P1 Pm1 b : ℕ}
    (hbeta : x₀.regs beta = radix w) (hf : x₀.regs frontier = F)
    (hlo : x₀.regs lo = Plo) (hhi : x₀.regs hi = Phi) (hpx : x₀.regs px = Px)
    (hpxx : x₀.regs pxx = Pxx) (hpy : x₀.regs py = Py) (hpyy : x₀.regs pyy = Pyy)
    (hp1 : x₀.regs p1 = P1) (hpm1 : x₀.regs pm1 = Pm1) (hisHi : x₀.regs isHi = b)
    (hb : b = 0 ∨ b = 1) (hzero : x₀.regs zero = 0) (hone : x₀.regs one = 1)
    (hloA : IntAt w x₀.mem Plo lo₀ F) (hhiA : IntAt w x₀.mem Phi hi₀ F)
    (hxA : PVecAt w x₀.mem Px xv F) (hxxA : IntAt w x₀.mem Pxx (xv ⬝ᵥ xv) F)
    (hyA : PVecAt w x₀.mem Py yv F) (hyyA : IntAt w x₀.mem Pyy (yv ⬝ᵥ yv) F)
    (h1A : IntAt w x₀.mem P1 1 F) (hm1A : IntAt w x₀.mem Pm1 (-1) F)
    (hloK : lo₀.natAbs < 2 ^ K) (hhiK : hi₀.natAbs < 2 ^ K) (hxK : xv ⬝ᵥ xv < 2 ^ K)
    (hyK : yv ⬝ᵥ yv < 2 ^ K) (hK : 1 ≤ K)
    (hfit : Fits w (F + IntAdd.alloc K K)) :
    ∃ y, ExecWithin w update x₀ y (updateTime K) ∧
      IntAt w y.mem (y.regs lo) (if b = 1 then lo₀ else lo₀ - 1) (y.regs frontier) ∧
      IntAt w y.mem (y.regs hi) (if b = 1 then hi₀ + 1 else hi₀) (y.regs frontier) ∧
      PVecAt w y.mem (y.regs px) (if yv ⬝ᵥ yv < xv ⬝ᵥ xv then yv else xv) (y.regs frontier) ∧
      IntAt w y.mem (y.regs pxx) ((if yv ⬝ᵥ yv < xv ⬝ᵥ xv then yv else xv) ⬝ᵥ
        (if yv ⬝ᵥ yv < xv ⬝ᵥ xv then yv else xv)) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + IntAdd.alloc K K ∧
      (∀ a < F, y.mem a = x₀.mem a) ∧
      ∀ q : Fin 260, 200 ≤ q.val → q ∉ updateRegs → y.regs q = x₀.regs q := by
  have dxx : digitLen w (xv ⬝ᵥ xv).natAbs ≤ K :=
    digitLen_le_of_lt_pow hw (natAbs_lt_of_nonneg_lt (dot_self_nonneg' xv) hxK)
  have dyy : digitLen w (yv ⬝ᵥ yv).natAbs ≤ K :=
    digitLen_le_of_lt_pow hw (natAbs_lt_of_nonneg_lt (dot_self_nonneg' yv) hyK)
  have tc := intCmp_time_le dyy dxx
  unfold update
  wram_exec [hpyy, hpxx]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x₀.mem := by subst hy₁; rfl
  wram_call (intCmp_call (r := 260) (by norm_num) hw y₁ (z₁ := yv ⬝ᵥ yv) (z₂ := xv ⬝ᵥ xv)
    (F := F) (P₁ := Pyy) (P₂ := Pxx) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by rw [em₁]; exact hyyA) (by rw [em₁]; exact hxxA) (hfit.of_le (by omega)))
    with y₂ ⟨hord₂, hm₂, hg₂⟩
  replace hord₂ : y₂.regs cOrd = _ := hord₂
  have k₂ : ∀ q : Fin 260, 18 ≤ q.val → y₂.regs q = x₀.regs q := fun q hq => by
    rw [hg₂ q hq]; subst hy₁
    have hq1 : q ≠ cPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
    have hq2 : q ≠ cPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
    wram_simp
  have em₂ : y₂.mem = x₀.mem := by rw [hm₂, em₁]
  have hxF := hxA.1
  by_cases hlt : yv ⬝ᵥ yv < xv ⬝ᵥ xv
  · have h0 : y₂.regs cOrd = 0 := by rw [hord₂, ite_eq_left hlt]
    wram_exec [h0, k₂ zero (by decide), hzero, k₂ py (by decide), hpy, k₂ pyy (by decide), hpyy]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = x₀.mem := by subst hy₃; exact em₂
    wram_call (moveHi_exec hw y₃ (F := F) (K := K) (lo₀ := lo₀) (hi₀ := hi₀) (Plo := Plo)
      (Phi := Phi) (P1 := P1) (Pm1 := Pm1) (b := b)
      (by subst hy₃; wram_simp [k₂ beta (by decide), hbeta])
      (by subst hy₃; wram_simp [k₂ frontier (by decide), hf])
      (by subst hy₃; wram_simp [k₂ lo (by decide), hlo])
      (by subst hy₃; wram_simp [k₂ hi (by decide), hhi])
      (by subst hy₃; wram_simp [k₂ p1 (by decide), hp1])
      (by subst hy₃; wram_simp [k₂ pm1 (by decide), hpm1])
      (by subst hy₃; wram_simp [k₂ isHi (by decide), hisHi]) hb
      (by subst hy₃; wram_simp [k₂ one (by decide), hone])
      (by rw [em₃]; exact hloA) (by rw [em₃]; exact hhiA) (by rw [em₃]; exact h1A)
      (by rw [em₃]; exact hm1A) hloK hhiK hK hfit)
      with y₄ ⟨hlo₄, hhi₄, hF₄, hF₄', hm₄, hg₄⟩
    have hpx₄ : y₄.regs px = Py := by
      rw [hg₄ px (by decide) (by decide)]; subst hy₃; wram_simp [k₂ py (by decide), hpy]
    have hpxx₄ : y₄.regs pxx = Pyy := by
      rw [hg₄ pxx (by decide) (by decide)]; subst hy₃; wram_simp [k₂ pyy (by decide), hpyy]
    have hm₄' : ∀ a < F, y₄.mem a = x₀.mem a := fun a ha => by rw [hm₄ a ha, em₃]
    refine ⟨by unfold updateTime; omega, hlo₄, hhi₄, ?_, ?_, hF₄, hF₄', hm₄', fun q hq hn => ?_⟩
    · rw [hpx₄, ite_eq_left hlt]; exact (hyA.mono_mem hm₄').mono hF₄
    · rw [hpxx₄, ite_eq_left hlt]; exact (hyyA.mono_mem hm₄').mono hF₄
    · have hn' := hn
      simp only [updateRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := hn'
      rw [hg₄ q hq (by simp [moveRegs]; exact ⟨n₅, n₆, n₇⟩)]
      subst hy₃; wram_simp; exact k₂ q (by omega)
  · have h0 : y₂.regs cOrd ≠ 0 := by
      rw [hord₂, ite_eq_right hlt]; split_ifs <;> omega
    wram_exec [h0, k₂ zero (by decide), hzero]
    refine WP.name fun y₃ hy₃ => ?_
    have em₃ : y₃.mem = x₀.mem := by subst hy₃; exact em₂
    wram_call (moveHi_exec hw y₃ (F := F) (K := K) (lo₀ := lo₀) (hi₀ := hi₀) (Plo := Plo)
      (Phi := Phi) (P1 := P1) (Pm1 := Pm1) (b := b)
      (by subst hy₃; wram_simp [k₂ beta (by decide), hbeta])
      (by subst hy₃; wram_simp [k₂ frontier (by decide), hf])
      (by subst hy₃; wram_simp [k₂ lo (by decide), hlo])
      (by subst hy₃; wram_simp [k₂ hi (by decide), hhi])
      (by subst hy₃; wram_simp [k₂ p1 (by decide), hp1])
      (by subst hy₃; wram_simp [k₂ pm1 (by decide), hpm1])
      (by subst hy₃; wram_simp [k₂ isHi (by decide), hisHi]) hb
      (by subst hy₃; wram_simp [k₂ one (by decide), hone])
      (by rw [em₃]; exact hloA) (by rw [em₃]; exact hhiA) (by rw [em₃]; exact h1A)
      (by rw [em₃]; exact hm1A) hloK hhiK hK hfit)
      with y₄ ⟨hlo₄, hhi₄, hF₄, hF₄', hm₄, hg₄⟩
    have hpx₄ : y₄.regs px = Px := by
      rw [hg₄ px (by decide) (by decide)]; subst hy₃; wram_simp [k₂ px (by decide), hpx]
    have hpxx₄ : y₄.regs pxx = Pxx := by
      rw [hg₄ pxx (by decide) (by decide)]; subst hy₃; wram_simp [k₂ pxx (by decide), hpxx]
    have hm₄' : ∀ a < F, y₄.mem a = x₀.mem a := fun a ha => by rw [hm₄ a ha, em₃]
    refine ⟨by unfold updateTime; omega, hlo₄, hhi₄, ?_, ?_, hF₄, hF₄', hm₄', fun q hq hn => ?_⟩
    · rw [hpx₄, ite_eq_right hlt]; exact (hxA.mono_mem hm₄').mono hF₄
    · rw [hpxx₄, ite_eq_right hlt]; exact (hxxA.mono_mem hm₄').mono hF₄
    · have hn' := hn
      simp only [updateRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := hn'
      rw [hg₄ q hq (by simp [moveRegs]; exact ⟨n₅, n₆, n₇⟩)]
      subst hy₃; wram_simp; exact k₂ q (by omega)

/-! ### The loop -/

/-- The registers written by the loop (besides the bank). -/
def loopRegs : List (Fin 260) :=
  [frontier, t1, u, v, t2, ord, pi, e, isHi, ps, py, pyy, px, pxx, hi, lo, flag]

/-- The state `(lo, hi, x)` in the registers `lo`, `hi`, `px`, `pxx`, below `F`. -/
def StRep (w : ℕ) (y : Data 260) (st : ℤ × ℤ × (Fin m → ℤ)) (F : ℕ) : Prop :=
  IntAt w y.mem (y.regs lo) st.1 F ∧ IntAt w y.mem (y.regs hi) st.2.1 F ∧
    PVecAt w y.mem (y.regs px) st.2.2 F ∧ IntAt w y.mem (y.regs pxx) (st.2.2 ⬝ᵥ st.2.2) F

/-- **Frame** for the representation of the loop state. -/
theorem StRep.mono_mem {w : ℕ} {y y' : Data 260} {st : ℤ × ℤ × (Fin m → ℤ)} {F F' : ℕ}
    (h : StRep w y st F) (hr : ∀ q ∈ [lo, hi, px, pxx], y'.regs q = y.regs q)
    (hm : ∀ a < F, y'.mem a = y.mem a) (hF : F ≤ F') : StRep w y' st F' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  obtain ⟨r₁, r₂, r₃, r₄⟩ := hr
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  exact ⟨by rw [r₁]; exact (h₁.mono_mem hm).mono hF, by rw [r₂]; exact (h₂.mono_mem hm).mono hF,
    by rw [r₃]; exact (h₃.mono_mem hm).mono hF, by rw [r₄]; exact (h₄.mono_mem hm).mono hF⟩

/-- The instruction bound of one iteration. -/
def bodyTime (S : CvppSpec) (m N P K : ℕ) : ℕ :=
  chooseTime K + testTime K + callTime S m N P K + updateTime K + 20

/-- The cells allocated by one iteration. -/
def bodyAlloc (S : CvppSpec) (m N P K : ℕ) : ℕ :=
  chooseAlloc K + testAlloc K + callAlloc S m N P K + IntAdd.alloc K K

/-- The registers of `choose` are loop registers. -/
theorem chooseRegs_sub {q : Fin 260} (h : q ∉ loopRegs) : q ∉ chooseRegs := by
  intro hq; apply h; simp only [chooseRegs, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false]; tauto

/-- The registers of `test` are loop registers. -/
theorem testRegs_sub {q : Fin 260} (h : q ∉ loopRegs) : q ∉ testRegs := by
  intro hq; apply h; simp only [testRegs, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false]; tauto

/-- The registers of `call` are loop registers. -/
theorem callRegs_sub {q : Fin 260} (h : q ∉ loopRegs) : q ∉ callRegs := by
  intro hq; apply h; simp only [callRegs, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false]; tauto

/-- The registers of `update` are loop registers. -/
theorem updateRegs_sub {q : Fin 260} (h : q ∉ loopRegs) : q ∉ updateRegs := by
  intro hq; apply h; simp only [updateRegs, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false]; tauto

/-- **One iteration of the loop**, from the state `rrIter j`, `j ≤ L`: if `j < L` the test holds
and the state becomes `rrIter (j + 1)`; if `j = L` the test fails, `flag` becomes `1`, and `x` is
the output of `RankReduce`. -/
theorem body_exec (S : CvppSpec) {w : ℕ} (hw : 2 ≤ w) (y : Data 260) {F K r L Fu j : ℕ}
    {B : Fin r → Fin m → ℤ} {W : List (Fin m → ℤ)} {t bn : Fin m → ℤ} {c D d : ℤ}
    {Pt Pbn Pc PD Pd Pw Pz Pzv P1 Pm1 : ℕ}
    (hB : LinearIndependent ℤ B)
    (hW : ∀ v, v ∈ W ↔ MV13.toE v ∈ MV13.relevantSet (MV13.latOf (MV13.rowsE B)))
    (hc : c = 0 ∨ c = 1)
    (hL : (rrTargetsI (MV13.cvppZ r W) t ((2 : ℤ) • bn) c D d Fu (-c) (1 - c) t).length = L)
    (hLF : L < Fu) (hj : j ≤ L)
    (hbeta : y.regs beta = radix w) (hhalf : y.regs half = w / 2) (hf : y.regs frontier = F)
    (hpt : y.regs pt = Pt) (hpbn : y.regs pbn = Pbn) (hpc : y.regs pc = Pc) (hpD : y.regs pD = PD)
    (hpd : y.regs pd = Pd) (hpw : y.regs pw = Pw) (hnw : y.regs nw = W.length)
    (hpz : y.regs pz = Pz) (hpzv : y.regs pzv = Pzv) (hp1 : y.regs p1 = P1)
    (hpm1 : y.regs pm1 = Pm1) (hlen : y.regs len = m) (hpow : y.regs pow2 = 2 ^ r)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0) (htwo : y.regs two = 2)
    (hcA : IntAt w y.mem Pc c F) (hDA : IntAt w y.mem PD D F) (hdA : IntAt w y.mem Pd d F)
    (htA : PVecAt w y.mem Pt t F) (hbnA : PVecAt w y.mem Pbn bn F)
    (hWA : VNListAt w y.mem Pw W F) (hzA : IntAt w y.mem Pz 0 F)
    (hzvA : PVecAt w y.mem Pzv (0 : Fin m → ℤ) F) (h1A : IntAt w y.mem P1 1 F)
    (hm1A : IntAt w y.mem Pm1 (-1) F)
    (hst : StRep w y (rrIter (MV13.cvppZ r W) t ((2 : ℤ) • bn) c (-c, 1 - c, t) j) F)
    (hLK : L + 2 < 2 ^ K) (hDK : D.natAbs < 2 ^ K) (hdK : d.natAbs < 2 ^ K)
    (htK : t ⬝ᵥ t < 2 ^ K) (hbnK : bn ⬝ᵥ bn < 2 ^ K)
    (hsK : ∀ s ∈ rrTargetsI (MV13.cvppZ r W) t ((2 : ℤ) • bn) c D d Fu (-c) (1 - c) t,
      s ⬝ᵥ s < 2 ^ K)
    (hWK : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ K) (hK : 1 ≤ K)
    (hfit : Fits w (F + bodyAlloc S m W.length (2 ^ r) K)) :
    ∃ y', ExecWithin w (body S) y y' (bodyTime S m W.length (2 ^ r) K) ∧
      F ≤ y'.regs frontier ∧ y'.regs frontier ≤ F + bodyAlloc S m W.length (2 ^ r) K ∧
      (∀ a < F, y'.mem a = y.mem a) ∧
      (∀ q : Fin 260, 200 ≤ q.val → q ∉ loopRegs → y'.regs q = y.regs q) ∧
      ((j < L ∧ y'.regs flag = y.regs flag ∧
        StRep w y' (rrIter (MV13.cvppZ r W) t ((2 : ℤ) • bn) c (-c, 1 - c, t) (j + 1))
          (y'.regs frontier)) ∨
       (j = L ∧ y'.regs flag = 1 ∧
        PVecAt w y'.mem (y'.regs px)
          (rrLoopI (MV13.cvppZ r W) t ((2 : ℤ) • bn) c D d Fu (-c) (1 - c) t)
          (y'.regs frontier))) := by
  set cvp := MV13.cvppZ r W with hcvp
  set st := rrIter cvp t ((2 : ℤ) • bn) c (-c, 1 - c, t) j with hst_def
  obtain ⟨hlohi, hloB, hhiB, hxB⟩ := rrIter_bounds (cvp := cvp) (t := t) (bn := (2 : ℤ) • bn)
    (c := c) (-c, 1 - c, t) (by simp) j
  rw [← hst_def] at hlohi hloB hhiB hxB
  simp only at hloB hhiB hxB
  have hc1 : |(-c : ℤ)| ≤ 1 := by rcases hc with rfl | rfl <;> norm_num
  have hc2 : |(1 - c : ℤ)| ≤ 1 := by rcases hc with rfl | rfl <;> norm_num
  have hLKz : ((L + 2 : ℕ) : ℤ) < 2 ^ K := by exact_mod_cast hLK
  have hloK : st.1.natAbs < 2 ^ K := by
    have : (st.1.natAbs : ℤ) < 2 ^ K := by
      rw [Int.natCast_natAbs]; push_cast at hLKz
      have : (j : ℤ) ≤ L := by exact_mod_cast hj
      linarith
    exact_mod_cast this
  have hhiK : st.2.1.natAbs < 2 ^ K := by
    have : (st.2.1.natAbs : ℤ) < 2 ^ K := by
      rw [Int.natCast_natAbs]; push_cast at hLKz
      have : (j : ℤ) ≤ L := by exact_mod_cast hj
      linarith
    exact_mod_cast this
  have hcK : c.natAbs < 2 ^ K := by
    have : c.natAbs ≤ 1 := by rcases hc with rfl | rfl <;> norm_num
    have : 1 < 2 ^ K := Nat.one_lt_two_pow (by omega)
    omega
  have hxK : st.2.2 ⬝ᵥ st.2.2 < 2 ^ K := lt_of_le_of_lt hxB htK
  have hXK : (st.2.2 ⬝ᵥ st.2.2).natAbs < 2 ^ K :=
    natAbs_lt_of_nonneg_lt (dot_self_nonneg' _) hxK
  have hiK : (rrChooseI c st.1 st.2.1).natAbs < 2 ^ K := by
    unfold rrChooseI; split_ifs <;> assumption
  have heK : (2 * rrChooseI c st.1 st.2.1 + c).natAbs < 2 ^ (K + 2) := by
    have h1 := Int.natAbs_add_le (2 * rrChooseI c st.1 st.2.1) c
    have h2 : (2 * rrChooseI c st.1 st.2.1).natAbs = 2 * (rrChooseI c st.1 st.2.1).natAbs := by
      rw [Int.natAbs_mul]; rfl
    rw [pow_succ, pow_succ]; omega
  obtain ⟨hloA, hhiA, hxA, hxxA⟩ := hst
  have hal : bodyAlloc S m W.length (2 ^ r) K = chooseAlloc K + testAlloc K +
      callAlloc S m W.length (2 ^ r) K + IntAdd.alloc K K := rfl
  unfold body
  refine WP.exists_execWithin (WP.seq ?_)
  -- `choose`
  wram_call (choose_exec hw y (F := F) (K := K) (c := c) (lo₀ := st.1) (hi₀ := st.2.1)
    (Pc := Pc) (Plo := y.regs lo) (Phi := y.regs hi) hbeta hf hpc rfl rfl htwo hone hzero
    hcA hloA hhiA hcK hloK hhiK
    (hfit.of_le (by omega)))
    with y₁ ⟨hpi₁, he₁, hisHi₁, hF₁, hF₁', hm₁, hr₁⟩
  obtain ⟨F₁, hF₁e⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁e] at hpi₁ he₁ hF₁ hF₁'
  have k₁ : ∀ q : Fin 260, 200 ≤ q.val → q ∉ chooseRegs → y₁.regs q = y.regs q := hr₁
  have k₁β : y₁.regs beta = radix w := by rw [k₁ beta (by decide) (by decide), hbeta]
  have k₁D : y₁.regs pD = PD := by rw [k₁ pD (by decide) (by decide), hpD]
  have k₁d : y₁.regs pd = Pd := by rw [k₁ pd (by decide) (by decide), hpd]
  have k₁xx : y₁.regs pxx = y.regs pxx := k₁ pxx (by decide) (by decide)
  have hm₁' : ∀ a < F, y₁.mem a = y.mem a := hm₁
  refine WP.seq ?_
  -- `test`
  wram_call (test_exec hw y₁ (F := F₁) (K := K) (e₀ := 2 * rrChooseI c st.1 st.2.1 + c) (D := D)
    (d := d) (X := st.2.2 ⬝ᵥ st.2.2) (Pe := y₁.regs e) (PD := PD) (Pd := Pd)
    (PX := y₁.regs pxx) k₁β hF₁e rfl k₁D k₁d rfl he₁ ((hDA.mono_mem hm₁').mono hF₁)
    ((hdA.mono_mem hm₁').mono hF₁) (by rw [k₁xx]; exact (hxxA.mono_mem hm₁').mono hF₁)
    heK hDK hdK hXK (hfit.of_le (by omega)))
    with y₂ ⟨hord₂, hF₂, hF₂', hm₂, hr₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₂e] at hF₂ hF₂'
  have k₂ : ∀ q : Fin 260, 200 ≤ q.val → q ∉ loopRegs → y₂.regs q = y.regs q := fun q hq hn => by
    rw [hr₂ q hq (testRegs_sub hn), k₁ q hq (chooseRegs_sub hn)]
  have hm₂' : ∀ a < F, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a (by omega), hm₁' a ha]
  have k₂zero : y₂.regs zero = 0 := by rw [k₂ zero (by decide) (by decide), hzero]
  have htesteq : rrTest c D d st.1 st.2.1 st.2.2 ↔
      (2 * rrChooseI c st.1 st.2.1 + c) * (2 * rrChooseI c st.1 st.2.1 + c) * D <
        d * (st.2.2 ⬝ᵥ st.2.2) := by
    unfold rrTest; rw [sq]
  by_cases htest : rrTest c D d st.1 st.2.1 st.2.2
  · -- the test holds: `j < L`, one oracle call
    have hjL : j < L := by
      by_contra hjL
      have hjL' : j = L := by omega
      have := (rrTest_iter_last (cvp := cvp) (t := t) (bn := (2 : ℤ) • bn) (c := c) (D := D)
        (d := d) (s₀ := (-c, 1 - c, t)) hL hLF).1
      rw [← hjL', ← hst_def] at this
      exact this htest
    have hord0 : y₂.regs ord = 0 := hord₂.mpr (htesteq.mp htest)
    obtain ⟨-, hmem⟩ := rrTest_iter_of_lt (cvp := cvp) (t := t) (bn := (2 : ℤ) • bn) (c := c)
      (D := D) (d := d) (s₀ := (-c, 1 - c, t)) hL hLF hjL
    rw [← hst_def] at hmem
    set i₀ := rrChooseI c st.1 st.2.1 with hi₀
    have hsv : (t + i₀ • ((2 : ℤ) • bn)) ⬝ᵥ (t + i₀ • ((2 : ℤ) • bn)) < 2 ^ K := hsK _ hmem
    set yv := cvp (t + i₀ • ((2 : ℤ) • bn)) with hyv
    have hyy : yv ⬝ᵥ yv < 2 ^ K := by
      have h := (MV13.theorem_4_2 hB hW (t + i₀ • ((2 : ℤ) • bn))).2.2.2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [MV13.norm_sq_toE, MV13.norm_sq_toE] at h2
      have : yv ⬝ᵥ yv ≤ (t + i₀ • ((2 : ℤ) • bn)) ⬝ᵥ (t + i₀ • ((2 : ℤ) • bn)) := by
        exact_mod_cast h2
      linarith
    have k₂pi : y₂.regs pi = y₁.regs pi := hr₂ pi (by decide) (by decide)
    have k₂isHi : y₂.regs isHi = y₁.regs isHi := hr₂ isHi (by decide) (by decide)
    have hmid : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => hm₂ a ha
    wram_exec [hord0, k₂zero]
    wram_call (call_exec S hw y₂ (F := F₂) (K := K) (r := r) (i₀ := i₀) (B := B) (W := W)
      (t := t) (bn := bn) (Pi := y₂.regs pi) (Pt := Pt) (Pbn := Pbn) (Pw := Pw) (Pz := Pz)
      (Pzv := Pzv) hB hW
      (by rw [k₂ beta (by decide) (by decide), hbeta])
      (by rw [k₂ half (by decide) (by decide), hhalf]) hF₂e rfl
      (by rw [k₂ pt (by decide) (by decide), hpt]) (by rw [k₂ pbn (by decide) (by decide), hpbn])
      (by rw [k₂ pw (by decide) (by decide), hpw]) (by rw [k₂ nw (by decide) (by decide), hnw])
      (by rw [k₂ pz (by decide) (by decide), hpz]) (by rw [k₂ pzv (by decide) (by decide), hpzv])
      (by rw [k₂ len (by decide) (by decide), hlen])
      (by rw [k₂ pow2 (by decide) (by decide), hpow])
      (by rw [k₂pi]; exact (hpi₁.mono_mem hmid).mono hF₂)
      ((htA.mono_mem hm₂').mono (by omega)) ((hbnA.mono_mem hm₂').mono (by omega))
      ((hWA.mono_mem hm₂').mono (by omega)) ((hzA.mono_mem hm₂').mono (by omega))
      ((hzvA.mono_mem hm₂').mono (by omega)) hiK htK hbnK hsv hWK (hfit.of_le (by omega)))
      with y₃ ⟨hY₃, hYY₃, hF₃, hF₃', hm₃, hr₃⟩
    obtain ⟨F₃, hF₃e⟩ : ∃ F', y₃.regs frontier = F' := ⟨_, rfl⟩
    rw [hF₃e] at hY₃ hYY₃ hF₃ hF₃'
    have hm₃' : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by rw [hm₃ a (by omega), hm₂' a ha]
    have k₃ : ∀ q : Fin 260, 200 ≤ q.val → q ∉ loopRegs → y₃.regs q = y.regs q :=
      fun q hq hn => by rw [hr₃ q hq (callRegs_sub hn), k₂ q hq hn]
    have k₃st : ∀ q ∈ [lo, hi, px, pxx], y₃.regs q = y.regs q := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        rw [hr₃ _ (by decide) (by decide), hr₂ _ (by decide) (by decide),
          k₁ _ (by decide) (by decide)]
    have hb₃ : y₃.regs isHi = (if |2 * st.2.1 + c| ≤ |2 * st.1 + c| then 1 else 0) := by
      rw [hr₃ isHi (by decide) (by decide), k₂isHi, hisHi₁]
    have hst₃ : StRep w y₃ st F₃ := StRep.mono_mem ⟨hloA, hhiA, hxA, hxxA⟩ k₃st hm₃' (by omega)
    obtain ⟨hlo₃, hhi₃, hx₃, hxx₃⟩ := hst₃
    wram_call (update_exec hw y₃ (F := F₃) (K := K) (lo₀ := st.1) (hi₀ := st.2.1) (xv := st.2.2)
      (yv := yv) (Plo := y₃.regs lo) (Phi := y₃.regs hi) (Px := y₃.regs px) (Pxx := y₃.regs pxx)
      (Py := y₃.regs py) (Pyy := y₃.regs pyy) (P1 := P1) (Pm1 := Pm1)
      (b := if |2 * st.2.1 + c| ≤ |2 * st.1 + c| then 1 else 0)
      (by rw [k₃ beta (by decide) (by decide), hbeta]) hF₃e rfl rfl rfl rfl rfl rfl
      (by rw [k₃ p1 (by decide) (by decide), hp1]) (by rw [k₃ pm1 (by decide) (by decide), hpm1])
      hb₃ (by split_ifs <;> simp) (by rw [k₃ zero (by decide) (by decide), hzero])
      (by rw [k₃ one (by decide) (by decide), hone]) hlo₃ hhi₃ hx₃ hxx₃ hY₃ hYY₃
      ((h1A.mono_mem hm₃').mono (by omega)) ((hm1A.mono_mem hm₃').mono (by omega))
      hloK hhiK hxK hyy hK (hfit.of_le (by omega)))
      with y₄ ⟨hlo₄, hhi₄, hx₄, hxx₄, hF₄, hF₄', hm₄, hr₄⟩
    have hm₄' : ∀ a < F, y₄.mem a = y.mem a := fun a ha => by rw [hm₄ a (by omega), hm₃' a ha]
    -- the new state is `rrNext` of the old one
    have hnext : rrIter cvp t ((2 : ℤ) • bn) c (-c, 1 - c, t) (j + 1) =
        ((if (if |2 * st.2.1 + c| ≤ |2 * st.1 + c| then 1 else 0) = 1 then st.1 else st.1 - 1),
          (if (if |2 * st.2.1 + c| ≤ |2 * st.1 + c| then 1 else 0) = 1 then st.2.1 + 1
            else st.2.1),
          (if yv ⬝ᵥ yv < st.2.2 ⬝ᵥ st.2.2 then yv else st.2.2)) := by
      show rrNext cvp t ((2 : ℤ) • bn) c st.1 st.2.1 st.2.2 = _
      unfold rrNext
      rw [← hi₀, hyv]
      by_cases hab : |2 * st.2.1 + c| ≤ |2 * st.1 + c|
      · have hc' : i₀ = st.2.1 := by rw [hi₀]; unfold rrChooseI; rw [ite_eq_left hab]
        simp only [hab, ite_true, hc']
      · have hc' : i₀ = st.1 := by rw [hi₀]; unfold rrChooseI; rw [ite_eq_right hab]
        have hne : st.1 ≠ st.2.1 := ne_of_lt hlohi
        have h01 : ((0 : ℕ) = 1) = False := eq_false (by decide)
        simp only [hab, ite_false, hc', hne, h01]
    refine ⟨by unfold bodyTime; omega, by omega, by omega, hm₄', fun q hq hn => ?_,
      Or.inl ⟨hjL, ?_, ?_⟩⟩
    · rw [hr₄ q hq (updateRegs_sub hn), k₃ q hq hn]
    · rw [hr₄ flag (by decide) (by decide), hr₃ flag (by decide) (by decide),
        hr₂ flag (by decide) (by decide), k₁ flag (by decide) (by decide)]
    · rw [hnext]
      exact ⟨hlo₄, hhi₄, hx₄, hxx₄⟩
  · -- the test fails: `j = L`, stop
    have hjL : j = L := by
      by_contra hjL
      have hlt : j < L := by omega
      have := (rrTest_iter_of_lt (cvp := cvp) (t := t) (bn := (2 : ℤ) • bn) (c := c) (D := D)
        (d := d) (s₀ := (-c, 1 - c, t)) hL hLF hlt).1
      rw [← hst_def] at this
      exact htest this
    have hord0 : y₂.regs ord ≠ 0 := fun h => htest (htesteq.mpr (hord₂.mp h))
    have hR : rrLoopI cvp t ((2 : ℤ) • bn) c D d Fu (-c) (1 - c) t = st.2.2 := by
      have := (rrTest_iter_last (cvp := cvp) (t := t) (bn := (2 : ℤ) • bn) (c := c) (D := D)
        (d := d) (s₀ := (-c, 1 - c, t)) hL hLF).2
      rw [this, ← hjL]
    wram_exec [hord0, k₂zero, k₂ one (by decide) (by decide), hone]
    refine ⟨?_, ?_, ?_, fun a ha => ?_, fun q hq hn => ?_, Or.inr ⟨hjL, ?_, ?_⟩⟩
    · unfold bodyTime; omega
    · wram_simp [hF₂e]; omega
    · wram_simp [hF₂e]; omega
    · wram_simp; exact hm₂' a ha
    · have hn' := hn
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      wram_simp; exact k₂ q hq hn
    · wram_simp
    · wram_simp [hF₂e]
      rw [hr₂ px (by decide) (by decide), k₁ px (by decide) (by decide), hR]
      exact (hxA.mono_mem hm₂').mono (by omega)

/-! ### The initial state -/

/-- The registers written by `init` (besides the bank). -/
def initRegs : List (Fin 260) := [one, zero, two, flag, lo, hi, px, pxx, frontier]

/-- **The head of `init`**: the constants and the pointers `lo`, `hi`, `px`. -/
theorem initHead_exec {w : ℕ} (x : Data 260) {c : ℤ} {Pt Pz P1 Pm1 : ℕ}
    (hpt : x.regs pt = Pt) (hcw : x.regs cw = c.toNat) (hc : c = 0 ∨ c = 1)
    (hpz : x.regs pz = Pz) (hp1 : x.regs p1 = P1) (hpm1 : x.regs pm1 = Pm1) (h2 : Fits w 2) :
    ∃ y, ExecWithin w initHead x y 10 ∧ y.mem = x.mem ∧
      y.regs lo = (if c = 0 then Pz else Pm1) ∧ y.regs hi = (if c = 0 then P1 else Pz) ∧
      y.regs px = Pt ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs two = 2 ∧ y.regs flag = 0 ∧
      ∀ q : Fin 260, q ≠ one → q ≠ zero → q ≠ two → q ≠ flag → q ≠ lo → q ≠ hi → q ≠ px →
        y.regs q = x.regs q := by
  have h1 : Fits w 1 := h2.of_le (by omega)
  unfold initHead
  rcases hc with rfl | rfl
  · have hcw0 : x.regs cw = 0 := by rw [hcw]; rfl
    wram_exec [hcw0, hpz, hp1, hpt]
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, ?_⟩
    intro q a b c' d e f g
    wram_simp
  · have hcw1 : x.regs cw = 1 := by rw [hcw]; rfl
    wram_exec [hcw1, hpm1, hpz, hpt]
    refine ⟨rfl, by wram_simp; simp, by wram_simp; simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, ?_⟩
    intro q a b c' d e f g
    wram_simp

/-- **The tail of `init`**: `t ⬝ᵥ t`. -/
theorem initTail_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 260) {F K : ℕ} {t : Fin m → ℤ}
    {Pt Pz : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hpt : x.regs pt = Pt)
    (hpz : x.regs pz = Pz) (hlen : x.regs len = m)
    (htA : PVecAt w x.mem Pt t F) (hzA : IntAt w x.mem Pz 0 F) (htK : t ⬝ᵥ t < 2 ^ K)
    (hfit : Fits w (F + LLLVec.alloc m (K + 2))) :
    ∃ y, ExecWithin w initTail x y (LLLVec.time m (K + 2) + 10) ∧
      IntAt w y.mem (y.regs pxx) (t ⬝ᵥ t) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + LLLVec.alloc m (K + 2) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 260, 200 ≤ q.val → q ≠ frontier → q ≠ pxx → y.regs q = x.regs q := by
  have htX : t ⬝ᵥ t ≤ ((2 ^ K : ℕ) : ℤ) := by push_cast; linarith
  have hXK : 2 * 2 ^ K < 2 ^ (K + 2) := by
    rw [show K + 2 = K + 1 + 1 by ring, pow_succ, pow_succ]; have := Nat.one_le_two_pow (n := K)
    omega
  unfold initTail
  wram_exec [hpt, hlen, hpz, hbeta, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (dot_exec (natBank (k := 80) (n := 260) (by norm_num)) (natBank_injective _) hw y₁
    (P1 := Pt) (P2 := Pt) (Pz := Pz) (F := F) (X := 2 ^ K) (K := K + 2) (u := t) (v := t)
    (by subst hy₁; wram_simp [hbeta]) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by rw [em₁]; exact htA) (by rw [em₁]; exact htA) (by rw [em₁]; exact hzA) htX htX hXK hfit)
    with y₂ ⟨hN₂, hm₂, hF₂, hF₂', hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs dFrontier = F' := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ p, y₂.regs dRes = p := ⟨_, rfl⟩
  replace hN₂ : IntAt w y₂.mem Q₂ (t ⬝ᵥ t) F₂ := hF₂e ▸ hQ₂ ▸ hN₂
  replace hF₂ : F ≤ F₂ := hF₂e ▸ hF₂
  replace hF₂' : F₂ ≤ F + LLLVec.alloc m (K + 2) := hF₂e ▸ hF₂'
  wram_exec [hF₂e, hQ₂]
  refine ⟨?_, ?_, ?_, fun a ha => ?_, fun q hq h₁ h₂ => ?_⟩
  · wram_simp; exact hN₂
  · wram_simp; exact hF₂
  · wram_simp; exact hF₂'
  · wram_simp; rw [hm₂ a ha, em₁]
  · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈, c₁₉,
      c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂, c₃₃, c₃₄, c₃₅, c₃₆, c₃₇,
      c₃₈, c₃₉⟩ := bank_ne hq
    wram_simp
    rw [hout₂ q (natBank_ne _ (by omega))]; subst hy₁; wram_simp

/-- **The initial state on the word RAM**: `lo = −c`, `hi = 1 − c`, `x = t` with `t ⬝ᵥ t`. -/
theorem init_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 260) {F K : ℕ} {c : ℤ} {t : Fin m → ℤ}
    {Pt Pz P1 Pm1 : ℕ}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hpt : x.regs pt = Pt)
    (hcw : x.regs cw = c.toNat) (hc : c = 0 ∨ c = 1) (hpz : x.regs pz = Pz)
    (hp1 : x.regs p1 = P1) (hpm1 : x.regs pm1 = Pm1) (hlen : x.regs len = m)
    (htA : PVecAt w x.mem Pt t F) (hzA : IntAt w x.mem Pz 0 F) (h1A : IntAt w x.mem P1 1 F)
    (hm1A : IntAt w x.mem Pm1 (-1) F) (htK : t ⬝ᵥ t < 2 ^ K)
    (hfit : Fits w (F + LLLVec.alloc m (K + 2))) :
    ∃ y, ExecWithin w init x y (LLLVec.time m (K + 2) + 20) ∧
      y.regs one = 1 ∧ y.regs zero = 0 ∧ y.regs two = 2 ∧ y.regs flag = 0 ∧
      StRep w y (-c, 1 - c, t) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + LLLVec.alloc m (K + 2) ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 260, 200 ≤ q.val → q ∉ initRegs → y.regs q = x.regs q := by
  have h2 : Fits w 2 := (fits_self w).of_le hw
  unfold init
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (initHead_exec x hpt hcw hc hpz hp1 hpm1 h2)
    with y₁ ⟨em₁, k₁lo, k₁hi, k₁px, k₁one, k₁zero, k₁two, k₁flag, k₁r⟩
  have k₁i : ∀ q : Fin 260, 200 ≤ q.val → q ∉ initRegs → y₁.regs q = x.regs q := by
    intro q hq hn
    simp only [initRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉⟩ := hn
    exact k₁r q n₁ n₂ n₃ n₄ n₅ n₆ n₇
  have k₁f : y₁.regs frontier = F := by
    rw [k₁r frontier (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hf]
  wram_call (initTail_exec hw y₁ (F := F) (K := K) (t := t) (Pt := Pt) (Pz := Pz)
    (by rw [k₁i beta (by decide) (by decide), hbeta]) k₁f
    (by rw [k₁i pt (by decide) (by decide), hpt]) (by rw [k₁i pz (by decide) (by decide), hpz])
    (by rw [k₁i len (by decide) (by decide), hlen]) (by rw [em₁]; exact htA)
    (by rw [em₁]; exact hzA) htK hfit)
    with y₂ ⟨hxx₂, hF₂, hF₂', hm₂, hr₂⟩
  have hm₂' : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have k₂ : ∀ q : Fin 260, 200 ≤ q.val → q ≠ frontier → q ≠ pxx → y₂.regs q = y₁.regs q := hr₂
  have hloA : IntAt w x.mem (if c = 0 then Pz else Pm1) (-c) F := by
    rcases hc with rfl | rfl <;> simpa
  have hhiA : IntAt w x.mem (if c = 0 then P1 else Pz) (1 - c) F := by
    rcases hc with rfl | rfl <;> simpa
  refine ⟨by omega, by rw [k₂ one (by decide) (by decide) (by decide), k₁one],
    by rw [k₂ zero (by decide) (by decide) (by decide), k₁zero],
    by rw [k₂ two (by decide) (by decide) (by decide), k₁two],
    by rw [k₂ flag (by decide) (by decide) (by decide), k₁flag], ⟨?_, ?_, ?_, hxx₂⟩, hF₂, hF₂',
    hm₂', fun q hq hn => ?_⟩
  · rw [k₂ lo (by decide) (by decide) (by decide), k₁lo]
    exact (hloA.mono_mem hm₂').mono hF₂
  · rw [k₂ hi (by decide) (by decide) (by decide), k₁hi]
    exact (hhiA.mono_mem hm₂').mono hF₂
  · rw [k₂ px (by decide) (by decide) (by decide), k₁px]
    exact (htA.mono_mem hm₂').mono hF₂
  · have hn' := hn
    simp only [initRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉⟩ := hn'
    rw [k₂ q hq n₉ n₈, k₁i q hq hn]

/-! ### The program -/

/-- The registers written by the program (besides the bank). -/
def allRegs : List (Fin 260) :=
  [res, one, zero, two, flag, lo, hi, px, pxx, frontier, t1, u, v, t2, ord, pi, e, isHi, ps, py,
    pyy]

/-- The instruction bound of `RankReduce`, for `L` oracle calls. -/
def time (S : CvppSpec) (m N P K L : ℕ) : ℕ :=
  LLLVec.time m (K + 2) + 20 + ((L + 1) * (bodyTime S m N P K + 2) + 2) + 1

/-- The cells allocated by `RankReduce`. -/
def alloc (S : CvppSpec) (m N P K L : ℕ) : ℕ :=
  LLLVec.alloc m (K + 2) + (L + 1) * bodyAlloc S m N P K

/-- The invariant of the loop after `j` iterations. -/
def LoopInv (w : ℕ) (y₁ : Data 260) (F₁ E L : ℕ) (cvp : (Fin m → ℤ) → (Fin m → ℤ))
    (t bn : Fin m → ℤ) (c : ℤ) (R : Fin m → ℤ) (j : ℕ) (y : Data 260) : Prop :=
  (∀ q : Fin 260, 200 ≤ q.val → q ∉ loopRegs → y.regs q = y₁.regs q) ∧
    F₁ ≤ y.regs frontier ∧ y.regs frontier ≤ F₁ + j * E ∧ (∀ a < F₁, y.mem a = y₁.mem a) ∧
    ((y.regs flag = 0 ∧ j ≤ L ∧ StRep w y (rrIter cvp t bn c (-c, 1 - c, t) j) (y.regs frontier)) ∨
      (y.regs flag = 1 ∧ j = L + 1 ∧ PVecAt w y.mem (y.regs px) R (y.regs frontier)))

/-- **`RankReduce` on the word RAM** (on the doubled basis at a lattice point, in the integer form
`rrLoopI`). With the oracle `S` for the relevant vectors `W` of a lattice of rank `r`, `c ∈ {0, 1}`,
a run with fuel `Fu` making `L < Fu` oracle calls (`rrTargetsI`), and all the integers below
`2 ^ K` (`L + 2`, `|D|`, `|d|`, the squared norms of `t`, `bₙ`, the targets and the vectors of
`W`), the program leaves in `res` the vector `rrLoopI (cvppZ r W) t (2 bₙ) c D d Fu (−c) (1 − c) t`,
within `time S m |W| 2^r K L` instructions and `alloc S m |W| 2^r K L` cells. Memory below the
frontier `F` and the registers outside `allRegs` are unchanged. -/
theorem exec (S : CvppSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 260) {F K r L Fu : ℕ}
    {B : Fin r → Fin m → ℤ} {W : List (Fin m → ℤ)} {t bn : Fin m → ℤ} {c D d : ℤ}
    {Pt Pbn Pc PD Pd Pw Pz Pzv P1 Pm1 : ℕ}
    (hB : LinearIndependent ℤ B)
    (hW : ∀ v, v ∈ W ↔ MV13.toE v ∈ MV13.relevantSet (MV13.latOf (MV13.rowsE B)))
    (hc : c = 0 ∨ c = 1)
    (hL : (rrTargetsI (MV13.cvppZ r W) t ((2 : ℤ) • bn) c D d Fu (-c) (1 - c) t).length = L)
    (hLF : L < Fu)
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpt : x.regs pt = Pt) (hpbn : x.regs pbn = Pbn) (hpc : x.regs pc = Pc)
    (hcw : x.regs cw = c.toNat) (hpD : x.regs pD = PD) (hpd : x.regs pd = Pd)
    (hpw : x.regs pw = Pw) (hnw : x.regs nw = W.length) (hpz : x.regs pz = Pz)
    (hpzv : x.regs pzv = Pzv) (hp1 : x.regs p1 = P1) (hpm1 : x.regs pm1 = Pm1)
    (hlen : x.regs len = m) (hpow : x.regs pow2 = 2 ^ r)
    (hcA : IntAt w x.mem Pc c F) (hDA : IntAt w x.mem PD D F) (hdA : IntAt w x.mem Pd d F)
    (htA : PVecAt w x.mem Pt t F) (hbnA : PVecAt w x.mem Pbn bn F)
    (hWA : VNListAt w x.mem Pw W F) (hzA : IntAt w x.mem Pz 0 F)
    (hzvA : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F) (h1A : IntAt w x.mem P1 1 F)
    (hm1A : IntAt w x.mem Pm1 (-1) F)
    (hLK : L + 2 < 2 ^ K) (hDK : D.natAbs < 2 ^ K) (hdK : d.natAbs < 2 ^ K)
    (htK : t ⬝ᵥ t < 2 ^ K) (hbnK : bn ⬝ᵥ bn < 2 ^ K)
    (hsK : ∀ s ∈ rrTargetsI (MV13.cvppZ r W) t ((2 : ℤ) • bn) c D d Fu (-c) (1 - c) t,
      s ⬝ᵥ s < 2 ^ K)
    (hWK : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ K) (hK : 1 ≤ K)
    (hfit : Fits w (F + alloc S m W.length (2 ^ r) K L)) :
    ∃ y, ExecWithin w (program S) x y (time S m W.length (2 ^ r) K L) ∧
      PVecAt w y.mem (y.regs res)
        (rrLoopI (MV13.cvppZ r W) t ((2 : ℤ) • bn) c D d Fu (-c) (1 - c) t) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc S m W.length (2 ^ r) K L ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 260, 200 ≤ q.val → q ∉ allRegs → y.regs q = x.regs q := by
  set cvp := MV13.cvppZ r W with hcvp
  set R := rrLoopI cvp t ((2 : ℤ) • bn) c D d Fu (-c) (1 - c) t with hR
  set E := bodyAlloc S m W.length (2 ^ r) K with hE
  have hal : alloc S m W.length (2 ^ r) K L = LLLVec.alloc m (K + 2) + (L + 1) * E := rfl
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (init_exec hw x (F := F) (K := K) (c := c) (t := t) (Pt := Pt) (Pz := Pz) (P1 := P1)
    (Pm1 := Pm1) hbeta hf hpt hcw hc hpz hp1 hpm1 hlen htA hzA h1A hm1A htK
    (hfit.of_le (by omega)))
    with y₁ ⟨k₁one, k₁zero, k₁two, k₁flag, hst₁, hF₁, hF₁', hm₁, hr₁⟩
  obtain ⟨F₁, hF₁e⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁e] at hst₁ hF₁ hF₁'
  have k₁ : ∀ q : Fin 260, 200 ≤ q.val → q ∉ initRegs → y₁.regs q = x.regs q := hr₁
  have hloop := ExecWithin.loop_invariant_state (w := w) (T := bodyTime S m W.length (2 ^ r) K)
    (cond := .eq flag zero) (body := body S)
    (LoopInv w y₁ F₁ E L cvp t ((2 : ℤ) • bn) c R) (fun j => L + 1 - j)
    (fun j y hI hcond => by
      obtain ⟨hfr, hFy, hFy', hmy, hst⟩ := hI
      have hy0 : y.regs zero = 0 := by rw [hfr zero (by decide) (by decide), k₁zero]
      have hflag0 : y.regs flag = 0 := by
        have := Cond.holds_eq.mp hcond; rw [hy0] at this; exact this
      rcases hst with ⟨-, hjL, hstj⟩ | ⟨h1, -, -⟩
      swap
      · omega
      have kx : ∀ q : Fin 260, 200 ≤ q.val → q ∉ loopRegs → q ∉ initRegs →
          y.regs q = x.regs q := fun q hq h₁ h₂ => by rw [hfr q hq h₁, k₁ q hq h₂]
      have hmx : ∀ a < F, y.mem a = x.mem a := fun a ha => by
        rw [hmy a (by omega), hm₁ a ha]
      obtain ⟨Fy, hFye⟩ : ∃ F', y.regs frontier = F' := ⟨_, rfl⟩
      rw [hFye] at hFy hFy' hstj
      obtain ⟨y', hy', hF', hF'', hm', hr', hres⟩ := body_exec S hw y (F := Fy) (K := K) (r := r)
        (L := L) (Fu := Fu) (j := j) (B := B) (W := W) (t := t) (bn := bn) (c := c) (D := D)
        (d := d) (Pt := Pt) (Pbn := Pbn) (Pc := Pc) (PD := PD) (Pd := Pd) (Pw := Pw) (Pz := Pz)
        (Pzv := Pzv) (P1 := P1) (Pm1 := Pm1) hB hW hc hL hLF hjL
        (by rw [kx beta (by decide) (by decide) (by decide), hbeta])
        (by rw [kx half (by decide) (by decide) (by decide), hhalf]) hFye
        (by rw [kx pt (by decide) (by decide) (by decide), hpt])
        (by rw [kx pbn (by decide) (by decide) (by decide), hpbn])
        (by rw [kx pc (by decide) (by decide) (by decide), hpc])
        (by rw [kx pD (by decide) (by decide) (by decide), hpD])
        (by rw [kx pd (by decide) (by decide) (by decide), hpd])
        (by rw [kx pw (by decide) (by decide) (by decide), hpw])
        (by rw [kx nw (by decide) (by decide) (by decide), hnw])
        (by rw [kx pz (by decide) (by decide) (by decide), hpz])
        (by rw [kx pzv (by decide) (by decide) (by decide), hpzv])
        (by rw [kx p1 (by decide) (by decide) (by decide), hp1])
        (by rw [kx pm1 (by decide) (by decide) (by decide), hpm1])
        (by rw [kx len (by decide) (by decide) (by decide), hlen])
        (by rw [kx pow2 (by decide) (by decide) (by decide), hpow])
        (by rw [hfr one (by decide) (by decide), k₁one]) hy0
        (by rw [hfr two (by decide) (by decide), k₁two])
        ((hcA.mono_mem hmx).mono (by omega)) ((hDA.mono_mem hmx).mono (by omega))
        ((hdA.mono_mem hmx).mono (by omega)) ((htA.mono_mem hmx).mono (by omega))
        ((hbnA.mono_mem hmx).mono (by omega)) ((hWA.mono_mem hmx).mono (by omega))
        ((hzA.mono_mem hmx).mono (by omega)) ((hzvA.mono_mem hmx).mono (by omega))
        ((h1A.mono_mem hmx).mono (by omega)) ((hm1A.mono_mem hmx).mono (by omega)) hstj
        hLK hDK hdK htK hbnK hsK hWK hK (hfit.of_le (by
          have : j * E + E ≤ (L + 1) * E := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          omega))
      have hfr' : ∀ q : Fin 260, 200 ≤ q.val → q ∉ loopRegs → y'.regs q = y₁.regs q :=
        fun q hq hn => by rw [hr' q hq hn, hfr q hq hn]
      have hmy' : ∀ a < F₁, y'.mem a = y₁.mem a := fun a ha => by
        rw [hm' a (by omega), hmy a ha]
      have hsucc : (j + 1) * E = j * E + E := by ring
      refine ⟨j + 1, y', hy', ⟨hfr', by omega, by omega, hmy', ?_⟩, by omega⟩
      rcases hres with ⟨hjL', hflag', hst'⟩ | ⟨hjL', hflag', hpx'⟩
      · exact Or.inl ⟨by rw [hflag', hflag0], by omega, hst'⟩
      · exact Or.inr ⟨hflag', by omega, hpx'⟩)
    (s := 0) (x := y₁)
    ⟨fun q _ _ => rfl, hF₁e.ge, by rw [hF₁e]; omega, fun a _ => rfl,
      Or.inl ⟨k₁flag, Nat.zero_le _, by rw [hF₁e]; exact hst₁⟩⟩
  obtain ⟨jf, y₂, hy₂, hI₂, hc₂⟩ := hloop
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  obtain ⟨hfr₂, hF₂, hF₂', hm₂, hst₂⟩ := hI₂
  have hy0 : y₂.regs zero = 0 := by rw [hfr₂ zero (by decide) (by decide), k₁zero]
  have hflag : y₂.regs flag ≠ 0 := by
    intro h; apply hc₂; rw [Cond.holds_eq, h, hy0]
  rcases hst₂ with ⟨h0, -, -⟩ | ⟨-, hjf, hpx₂⟩
  · exact absurd h0 hflag
  rw [hjf] at hF₂'
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₂e] at hF₂ hF₂' hpx₂
  wram_exec
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_, fun q hq hn => ?_⟩
  · unfold time; simp only [Nat.sub_zero] at *; omega
  · wram_simp [hF₂e]; exact hpx₂
  · wram_simp [hF₂e]; omega
  · wram_simp [hF₂e]; omega
  · wram_simp; rw [hm₂ a (by omega), hm₁ a ha]
  · have hn' := hn
    simp only [allRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉,
      n₂₀, n₂₁⟩ := hn'
    wram_simp
    rw [hfr₂ q hq (by simp [loopRegs]; tauto), k₁ q hq (by simp [initRegs]; tauto)]

/-- `RankReduceW.exec` on renamed registers. -/
theorem exec_rename (S : CvppSpec) {r' w : ℕ} (g : Fin 260 → Fin r') (hg : g.Injective)
    (hw : 2 ≤ w) (x : Data r') {F K r L Fu : ℕ}
    {B : Fin r → Fin m → ℤ} {W : List (Fin m → ℤ)} {t bn : Fin m → ℤ} {c D d : ℤ}
    {Pt Pbn Pc PD Pd Pw Pz Pzv P1 Pm1 : ℕ}
    (hB : LinearIndependent ℤ B)
    (hW : ∀ v, v ∈ W ↔ MV13.toE v ∈ MV13.relevantSet (MV13.latOf (MV13.rowsE B)))
    (hc : c = 0 ∨ c = 1)
    (hL : (rrTargetsI (MV13.cvppZ r W) t ((2 : ℤ) • bn) c D d Fu (-c) (1 - c) t).length = L)
    (hLF : L < Fu)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = F)
    (hpt : x.regs (g pt) = Pt) (hpbn : x.regs (g pbn) = Pbn) (hpc : x.regs (g pc) = Pc)
    (hcw : x.regs (g cw) = c.toNat) (hpD : x.regs (g pD) = PD) (hpd : x.regs (g pd) = Pd)
    (hpw : x.regs (g pw) = Pw) (hnw : x.regs (g nw) = W.length) (hpz : x.regs (g pz) = Pz)
    (hpzv : x.regs (g pzv) = Pzv) (hp1 : x.regs (g p1) = P1) (hpm1 : x.regs (g pm1) = Pm1)
    (hlen : x.regs (g len) = m) (hpow : x.regs (g pow2) = 2 ^ r)
    (hcA : IntAt w x.mem Pc c F) (hDA : IntAt w x.mem PD D F) (hdA : IntAt w x.mem Pd d F)
    (htA : PVecAt w x.mem Pt t F) (hbnA : PVecAt w x.mem Pbn bn F)
    (hWA : VNListAt w x.mem Pw W F) (hzA : IntAt w x.mem Pz 0 F)
    (hzvA : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F) (h1A : IntAt w x.mem P1 1 F)
    (hm1A : IntAt w x.mem Pm1 (-1) F)
    (hLK : L + 2 < 2 ^ K) (hDK : D.natAbs < 2 ^ K) (hdK : d.natAbs < 2 ^ K)
    (htK : t ⬝ᵥ t < 2 ^ K) (hbnK : bn ⬝ᵥ bn < 2 ^ K)
    (hsK : ∀ s ∈ rrTargetsI (MV13.cvppZ r W) t ((2 : ℤ) • bn) c D d Fu (-c) (1 - c) t,
      s ⬝ᵥ s < 2 ^ K)
    (hWK : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ K) (hK : 1 ≤ K)
    (hfit : Fits w (F + alloc S m W.length (2 ^ r) K L)) :
    ∃ y, ExecWithin w ((program S).rename g) x y (time S m W.length (2 ^ r) K L) ∧
      PVecAt w y.mem (y.regs (g res))
        (rrLoopI (MV13.cvppZ r W) t ((2 : ℤ) • bn) c D d Fu (-c) (1 - c) t)
        (y.regs (g frontier)) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + alloc S m W.length (2 ^ r) K L ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      (∀ q : Fin 260, 200 ≤ q.val → q ∉ allRegs → y.regs (g q) = x.regs (g q)) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec S hw (x.comap g) hB hW hc hL hLF hbeta hhalf hf hpt hpbn hpc
      hcw hpD hpd hpw hnw hpz hpzv hp1 hpm1 hlen hpow hcA hDA hdA htA hbnA hWA hzA hzvA h1A hm1A
      hLK hDK hdK htK hbnK hsK hWK hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, hframe⟩

end RankReduceW

end ShortestVectorLIP.WordRAM.MV13W
