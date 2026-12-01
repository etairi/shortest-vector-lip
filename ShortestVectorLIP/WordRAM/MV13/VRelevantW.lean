import ShortestVectorLIP.WordRAM.MV13.RankReduceW
import ShortestVectorLIP.WordRAM.MV13.VRelevantF

/-!
# [MV13] on the word RAM, X: `VRelevant`

`VRelevant` ([MV13, Algorithm 2], with `RankReduce` called on the doubled basis, the repair of
`MV13.vRelevantZ`) at level `n = j + 2` of `VoronoiCell` on the reduced basis `B' = lllInt B₀`,
with the oracle `CVPP(·, 2V_{n−1})` given by a code `S : CvppSpec`, followed by the negations: the
program leaves the list `U ++ (−U)` of records, `U = vRelevantZ B'_n V_{n−1}`, which is the input
of `VFilter`. It proves no numbered lemma of the paper.

* `pre`: the integer `−2`, the doubled list `W = 2V` (`MapAxpyW`), `2ⁿ`, the address of `bₙ`.
* the loop over `idx < 2ⁿ`: the target `t = tsum (rowsOf B') idx n` (`TargetW`), the bit
  `c = idx / 2^{n−1}`, `RankReduce` (`RankReduceW`, exact by `MV13W.rrFacts`), the record of its
  output (`NormRecW`), appended to the output list (`AppendW`);
* `post`: the negated list (`MapAxpyW` with `r = 1`) and the concatenation (`ConcatW`).
-/

namespace ShortestVectorLIP.WordRAM.MV13W

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM
open ShortestVectorLIP.MV13
open ShortestVectorLIP.LLL (toK gsDet lllInt maxNormSq)

variable {m : ℕ}

/-- `RankReduceW.time` is monotone in the number of calls. -/
theorem RankReduceW.time_mono_L (S : CvppSpec) {m N P K L L' : ℕ} (h : L ≤ L') :
    RankReduceW.time S m N P K L ≤ RankReduceW.time S m N P K L' := by
  unfold RankReduceW.time
  have := Nat.mul_le_mul_right (RankReduceW.bodyTime S m N P K + 2) (show L + 1 ≤ L' + 1 by omega)
  omega

/-- `RankReduceW.alloc` is monotone in the number of calls. -/
theorem RankReduceW.alloc_mono_L (S : CvppSpec) {m N P K L L' : ℕ} (h : L ≤ L') :
    RankReduceW.alloc S m N P K L ≤ RankReduceW.alloc S m N P K L' := by
  unfold RankReduceW.alloc
  have := Nat.mul_le_mul_right (RankReduceW.bodyAlloc S m N P K) (show L + 1 ≤ L' + 1 by omega)
  omega

namespace VRelevantW

open RankReduceW (intAdd_time_le intAdd_alloc_le intMul_time_le intMul_alloc_le intCmp_time_le
  natAbs_lt_of_nonneg_lt)

/-! ### Registers -/

/-- `IntAdd.pa` in the bank. -/
abbrev iPa : Fin 300 := 16
/-- `IntAdd.pb` in the bank. -/
abbrev iPb : Fin 300 := 17
/-- `IntAdd.beta` in the bank. -/
abbrev iBeta : Fin 300 := 18
/-- `IntAdd.frontier` in the bank. -/
abbrev iFrontier : Fin 300 := 19
/-- `IntAdd.res` in the bank. -/
abbrev iRes : Fin 300 := 20
/-- `AppendW.pl` in the bank. -/
abbrev aPl : Fin 300 := 7
/-- `AppendW.n` in the bank. -/
abbrev aN : Fin 300 := 8
/-- `AppendW.val` in the bank. -/
abbrev aVal : Fin 300 := 9
/-- `AppendW.frontier` in the bank. -/
abbrev aFrontier : Fin 300 := 10
/-- `AppendW.res` in the bank. -/
abbrev aRes : Fin 300 := 11
/-- `ConcatW.pa` in the bank. -/
abbrev cPa : Fin 300 := 7
/-- `ConcatW.na` in the bank. -/
abbrev cNa : Fin 300 := 8
/-- `ConcatW.pb` in the bank. -/
abbrev cPb : Fin 300 := 9
/-- `ConcatW.nb` in the bank. -/
abbrev cNb : Fin 300 := 10
/-- `ConcatW.frontier` in the bank. -/
abbrev cFrontier : Fin 300 := 11
/-- `ConcatW.res` in the bank. -/
abbrev cRes : Fin 300 := 12
/-- `NormRecW.pv` in the bank. -/
abbrev nPv : Fin 300 := 80
/-- `NormRecW.pz` in the bank. -/
abbrev nPz : Fin 300 := 81
/-- `NormRecW.len` in the bank. -/
abbrev nLen : Fin 300 := 82
/-- `NormRecW.beta` in the bank. -/
abbrev nBeta : Fin 300 := 83
/-- `NormRecW.frontier` in the bank. -/
abbrev nFrontier : Fin 300 := 84
/-- `NormRecW.res` in the bank. -/
abbrev nRes : Fin 300 := 85
/-- `TargetW.pb` in the bank. -/
abbrev tPb : Fin 300 := 96
/-- `TargetW.nr` in the bank. -/
abbrev tNr : Fin 300 := 97
/-- `TargetW.idx` in the bank. -/
abbrev tIdx : Fin 300 := 98
/-- `TargetW.pzv` in the bank. -/
abbrev tPzv : Fin 300 := 99
/-- `TargetW.pm1` in the bank. -/
abbrev tPm1 : Fin 300 := 100
/-- `TargetW.len` in the bank. -/
abbrev tLen : Fin 300 := 101
/-- `TargetW.beta` in the bank. -/
abbrev tBeta : Fin 300 := 102
/-- `TargetW.frontier` in the bank. -/
abbrev tFrontier : Fin 300 := 103
/-- `TargetW.res` in the bank. -/
abbrev tRes : Fin 300 := 104
/-- `MapAxpyW.pl` in the bank. -/
abbrev mPl : Fin 300 := 96
/-- `MapAxpyW.nn` in the bank. -/
abbrev mNn : Fin 300 := 97
/-- `MapAxpyW.pzv` in the bank. -/
abbrev mPzv : Fin 300 := 98
/-- `MapAxpyW.pr` in the bank. -/
abbrev mPr : Fin 300 := 99
/-- `MapAxpyW.pz` in the bank. -/
abbrev mPz : Fin 300 := 100
/-- `MapAxpyW.len` in the bank. -/
abbrev mLen : Fin 300 := 101
/-- `MapAxpyW.beta` in the bank. -/
abbrev mBeta : Fin 300 := 102
/-- `MapAxpyW.frontier` in the bank. -/
abbrev mFrontier : Fin 300 := 103
/-- `MapAxpyW.out` in the bank. -/
abbrev mOut : Fin 300 := 104
/-- `RankReduceW.pt` in the bank. -/
abbrev rPt : Fin 300 := 200
/-- `RankReduceW.pbn` in the bank. -/
abbrev rPbn : Fin 300 := 201
/-- `RankReduceW.pc` in the bank. -/
abbrev rPc : Fin 300 := 202
/-- `RankReduceW.cw` in the bank. -/
abbrev rCw : Fin 300 := 203
/-- `RankReduceW.pD` in the bank. -/
abbrev rPD : Fin 300 := 204
/-- `RankReduceW.pd` in the bank. -/
abbrev rPd : Fin 300 := 205
/-- `RankReduceW.pw` in the bank. -/
abbrev rPw : Fin 300 := 206
/-- `RankReduceW.nw` in the bank. -/
abbrev rNw : Fin 300 := 207
/-- `RankReduceW.pz` in the bank. -/
abbrev rPz : Fin 300 := 208
/-- `RankReduceW.pzv` in the bank. -/
abbrev rPzv : Fin 300 := 209
/-- `RankReduceW.p1` in the bank. -/
abbrev rP1 : Fin 300 := 210
/-- `RankReduceW.pm1` in the bank. -/
abbrev rPm1 : Fin 300 := 211
/-- `RankReduceW.len` in the bank. -/
abbrev rLen : Fin 300 := 212
/-- `RankReduceW.pow2` in the bank. -/
abbrev rPow : Fin 300 := 213
/-- `RankReduceW.beta` in the bank. -/
abbrev rBeta : Fin 300 := 214
/-- `RankReduceW.half` in the bank. -/
abbrev rHalf : Fin 300 := 215
/-- `RankReduceW.frontier` in the bank. -/
abbrev rFrontier : Fin 300 := 216
/-- `RankReduceW.res` in the bank. -/
abbrev rRes : Fin 300 := 217
/-- Input: the address of row `0` of the reduced basis (preserved). -/
abbrev pb : Fin 300 := 260
/-- Input: the level `n` (preserved). -/
abbrev nn : Fin 300 := 261
/-- Input: the list `V_{n−1}` (preserved). -/
abbrev pv : Fin 300 := 262
/-- Input: `|V_{n−1}|` (preserved). -/
abbrev nv : Fin 300 := 263
/-- Input: the integer `D = d_n` (preserved). -/
abbrev pD : Fin 300 := 264
/-- Input: the integer `d = d_{n−1}` (preserved). -/
abbrev pd : Fin 300 := 265
/-- Input: the integer `0` (preserved). -/
abbrev pz : Fin 300 := 266
/-- Input: the zero vector (preserved). -/
abbrev pzv : Fin 300 := 267
/-- Input: the integer `1` (preserved). -/
abbrev p1 : Fin 300 := 268
/-- Input: the integer `−1` (preserved). -/
abbrev pm1 : Fin 300 := 269
/-- Input: `m` (preserved). -/
abbrev len : Fin 300 := 270
/-- Input: `2^{n−1}` (preserved). -/
abbrev pow2 : Fin 300 := 271
/-- The radix (preserved). -/
abbrev beta : Fin 300 := 272
/-- `w / 2` (preserved). -/
abbrev half : Fin 300 := 273
/-- The frontier. -/
abbrev frontier : Fin 300 := 274
/-- Output: the list `U ++ (−U)`. -/
abbrev res : Fin 300 := 275
/-- Output: its length `2^{n+1}`. -/
abbrev nres : Fin 300 := 276
/-- The doubled list `W = 2V`. -/
abbrev pw : Fin 300 := 277
/-- The integer `−2`. -/
abbrev pm2 : Fin 300 := 278
/-- The index. -/
abbrev idx : Fin 300 := 279
/-- `2ⁿ`. -/
abbrev cnt : Fin 300 := 280
/-- The list `U` built so far. -/
abbrev out : Fin 300 := 281
/-- The target. -/
abbrev t : Fin 300 := 282
/-- The word `c`. -/
abbrev cw : Fin 300 := 283
/-- The integer `c`. -/
abbrev pc : Fin 300 := 284
/-- The address of `bₙ`. -/
abbrev pbn : Fin 300 := 285
/-- The output of `RankReduce`. -/
abbrev px : Fin 300 := 286
/-- Its record. -/
abbrev rec : Fin 300 := 287
/-- The negated list. -/
abbrev negs : Fin 300 := 288
/-- `n − 1`. -/
abbrev nm1 : Fin 300 := 289
/-- Constant one. -/
abbrev one : Fin 300 := 290
/-- Constant zero. -/
abbrev zero : Fin 300 := 291

/-! ### The program -/

/-- `−2`, `W = 2V`, `2ⁿ`, the address of `bₙ`, the empty output list. -/
def pre : Code .standard 300 := ram[
  one ← #1; zero ← #0;
  iPa ← pm1; iPb ← pm1; iBeta ← beta; iFrontier ← frontier;
  ⟪IntAdd.program.rename (natBank (by norm_num))⟫;
  frontier ← iFrontier; pm2 ← iRes;
  mPl ← pv; mNn ← nv; mPzv ← pzv; mPr ← pm2; mPz ← pz; mLen ← len; mBeta ← beta;
  mFrontier ← frontier;
  ⟪MapAxpyW.program.rename (natBank (by norm_num))⟫;
  frontier ← mFrontier; pw ← mOut;
  cnt ← pow2 + pow2; nm1 ← nn - one; pbn ← nm1 * len; pbn ← pb + pbn;
  out ← frontier; idx ← #0 ]

/-- The bit `c = idx / 2^{n−1}`, as a word and as an integer (`0` or `1`). -/
def selc : Code .standard 300 := ram[
  cw ← idx / pow2;
  if cw = zero then [ pc ← pz ] else [ pc ← p1 ] ]

/-- One target: `TargetW`, the bit `c`, `RankReduceW`, the record, appended to `out`. -/
def body (S : CvppSpec) : Code .standard 300 := ram[
  tPb ← pb; tNr ← nn; tIdx ← idx; tPzv ← pzv; tPm1 ← pm1; tLen ← len; tBeta ← beta;
  tFrontier ← frontier;
  ⟪TargetW.program.rename (natBank (by norm_num))⟫;
  frontier ← tFrontier; t ← tRes;
  ⟪selc⟫;
  rPt ← t; rPbn ← pbn; rPc ← pc; rCw ← cw; rPD ← pD; rPd ← pd; rPw ← pw; rNw ← nv; rPz ← pz;
  rPzv ← pzv; rP1 ← p1; rPm1 ← pm1; rLen ← len; rPow ← pow2; rBeta ← beta; rHalf ← half;
  rFrontier ← frontier;
  ⟪(RankReduceW.program S).rename (natBank (by norm_num))⟫;
  frontier ← rFrontier; px ← rRes;
  nPv ← px; nPz ← pz; nLen ← len; nBeta ← beta; nFrontier ← frontier;
  ⟪NormRecW.program.rename (natBank (by norm_num))⟫;
  frontier ← nFrontier; rec ← nRes;
  aPl ← out; aN ← idx; aVal ← rec; aFrontier ← frontier;
  ⟪AppendW.program.rename (natBank (by norm_num))⟫;
  frontier ← aFrontier; out ← aRes;
  idx ← idx + one ]

/-- The negated list and the concatenation. -/
def post : Code .standard 300 := ram[
  mPl ← out; mNn ← cnt; mPzv ← pzv; mPr ← p1; mPz ← pz; mLen ← len; mBeta ← beta;
  mFrontier ← frontier;
  ⟪MapAxpyW.program.rename (natBank (by norm_num))⟫;
  frontier ← mFrontier; negs ← mOut;
  cPa ← out; cNa ← cnt; cPb ← negs; cNb ← cnt; cFrontier ← frontier;
  ⟪ConcatW.program.rename (natBank (by norm_num))⟫;
  frontier ← cFrontier; res ← cRes; nres ← cnt + cnt ]

/-- **`VRelevant`** with the negations. -/
def program (S : CvppSpec) : Code .standard 300 := ram[
  ⟪pre⟫; while idx < cnt do [ ⟪body S⟫ ]; ⟪post⟫ ]

/-- A register of the program (`≥ 260`) is not in the bank. -/
theorem bank_ne {q : Fin 300} (hq : 260 ≤ q.val) :
    q ≠ iPa ∧ q ≠ iPb ∧ q ≠ iBeta ∧ q ≠ iFrontier ∧ q ≠ aPl ∧ q ≠ aN ∧ q ≠ aVal ∧
      q ≠ aFrontier ∧ q ≠ cPa ∧ q ≠ cNa ∧ q ≠ cPb ∧ q ≠ cNb ∧ q ≠ cFrontier ∧ q ≠ nPv ∧
      q ≠ nPz ∧ q ≠ nLen ∧ q ≠ nBeta ∧ q ≠ nFrontier ∧ q ≠ tPb ∧ q ≠ tNr ∧ q ≠ tIdx ∧
      q ≠ tPzv ∧ q ≠ tPm1 ∧ q ≠ tLen ∧ q ≠ tBeta ∧ q ≠ tFrontier ∧ q ≠ mPl ∧ q ≠ mNn ∧
      q ≠ mPzv ∧ q ≠ mPr ∧ q ≠ mPz ∧ q ≠ mLen ∧ q ≠ mBeta ∧ q ≠ mFrontier ∧ q ≠ rPt ∧
      q ≠ rPbn ∧ q ≠ rPc ∧ q ≠ rCw ∧ q ≠ rPD ∧ q ≠ rPd ∧ q ≠ rPw ∧ q ≠ rNw ∧ q ≠ rPz ∧
      q ≠ rPzv ∧ q ≠ rP1 ∧ q ≠ rPm1 ∧ q ≠ rLen ∧ q ≠ rPow ∧ q ≠ rBeta ∧ q ≠ rHalf ∧
      q ≠ rFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-! ### `pre` -/

/-- The registers written by `pre` (besides the bank). -/
def preRegs : List (Fin 300) := [one, zero, frontier, pm2, pw, cnt, nm1, pbn, out, idx]

/-- The instruction bound of `pre`. -/
def preTime (m NV K : ℕ) : ℕ := IntAdd.time K K + MapAxpyW.time m NV K K + 40

/-- The cells allocated by `pre`. -/
def preAlloc (m NV K : ℕ) : ℕ := IntAdd.alloc K K + MapAxpyW.alloc m NV K K

/-- **`pre` on the word RAM.** -/
theorem pre_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 300) {F K n Pb Pv Pz Pzv Pm1 X' : ℕ}
    {V : List (Fin m → ℤ)}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hpb : x.regs pb = Pb)
    (hnn : x.regs nn = n) (hn : 1 ≤ n) (hpv : x.regs pv = Pv) (hnv : x.regs nv = V.length)
    (hpz : x.regs pz = Pz) (hpzv : x.regs pzv = Pzv) (hpm1 : x.regs pm1 = Pm1)
    (hlen : x.regs len = m) (hpow : x.regs pow2 = 2 ^ (n - 1))
    (hVA : VNListAt w x.mem Pv V F) (hzA : IntAt w x.mem Pz 0 F)
    (hzvA : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F) (hm1A : IntAt w x.mem Pm1 (-1) F)
    (hbn : Pb + (n - 1) * m ≤ F)
    (hvK : ∀ v ∈ V, ∀ c, (v c).natAbs < 2 ^ K)
    (hX' : ∀ v ∈ V, axpyVec 0 (-2) v ⬝ᵥ axpyVec 0 (-2) v ≤ (X' : ℤ)) (hK' : 2 * X' < 2 ^ K)
    (hK : 2 ≤ K) (hfit : Fits w (F + preAlloc m V.length K + 2 ^ n)) :
    ∃ y, ExecWithin w pre x y (preTime m V.length K) ∧
      IntAt w y.mem (y.regs pm2) (-2) (y.regs frontier) ∧
      VNListAt w y.mem (y.regs pw) (V.map ((2 : ℤ) • ·)) (y.regs frontier) ∧
      y.regs cnt = 2 ^ n ∧ y.regs pbn = Pb + (n - 1) * m ∧ y.regs out = y.regs frontier ∧
      y.regs idx = 0 ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + preAlloc m V.length K ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 300, 260 ≤ q.val → q ∉ preRegs → y.regs q = x.regs q := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hK1 : (-1 : ℤ).natAbs < 2 ^ K := by
    show 1 < 2 ^ K; exact Nat.one_lt_two_pow (by omega)
  have dm1 : digitLen w (-1 : ℤ).natAbs ≤ K := digitLen_le_of_lt_pow hw hK1
  have ta := intAdd_time_le dm1 dm1
  have aa := intAdd_alloc_le dm1 dm1
  have hK2 : (-2 : ℤ).natAbs < 2 ^ K := by
    show 2 < 2 ^ K
    calc 2 < 4 := by norm_num
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hal : preAlloc m V.length K = IntAdd.alloc K K + MapAxpyW.alloc m V.length K K := rfl
  have hp2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  unfold pre
  wram_exec [hpm1, hbeta, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (intAdd_call (r := 300) (by norm_num) hw y₁ (z₁ := -1) (z₂ := -1) (F := F)
    (P₁ := Pm1) (P₂ := Pm1) (by subst hy₁; wram_simp [hbeta]) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by rw [em₁]; exact hm1A) (by rw [em₁]; exact hm1A) (hfit.of_le (by omega)))
    with y₂ ⟨hr₂, hA₂, hF₂, hm₂, hg₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs iFrontier = F' := ⟨_, rfl⟩
  replace hr₂ : y₂.regs iRes = F := hr₂
  replace hA₂ : IntAt w y₂.mem F (-1 + -1) F₂ := hF₂e ▸ hA₂
  replace hF₂ : F₂ ≤ F + IntAdd.alloc (digitLen w (-1 : ℤ).natAbs) (digitLen w (-1 : ℤ).natAbs) :=
    hF₂e ▸ hF₂
  have hFF₂ : F < F₂ := hA₂.lt
  have hm₂' : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have k₂ : ∀ q : Fin 300, 30 ≤ q.val → q ≠ one → q ≠ zero → y₂.regs q = x.regs q :=
    fun q hq h₁ h₂ => by
      rw [hg₂ q hq]; subst hy₁
      have hq1 : q ≠ iPa := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq2 : q ≠ iPb := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq3 : q ≠ iBeta := by intro h; rw [h] at hq; exact absurd hq (by decide)
      have hq4 : q ≠ iFrontier := by intro h; rw [h] at hq; exact absurd hq (by decide)
      wram_simp
  have e2 : (-1 + -1 : ℤ) = -2 := by norm_num
  rw [e2] at hA₂
  wram_exec [hF₂e, hr₂, k₂ pv (by decide) (by decide) (by decide), hpv,
    k₂ nv (by decide) (by decide) (by decide), hnv, k₂ pzv (by decide) (by decide) (by decide),
    hpzv, k₂ pz (by decide) (by decide) (by decide), hpz,
    k₂ len (by decide) (by decide) (by decide), hlen,
    k₂ beta (by decide) (by decide) (by decide), hbeta]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (MapAxpyW.exec_rename (natBank (k := 112) (n := 300) (by norm_num))
    (natBank_injective _) hw y₃ (F := F₂) (K := K) (K' := K) (X' := X') (Pzv := Pzv) (Pr := F)
    (Pz := Pz) (L := Pv) (vs := V) (z := 0) (r := -2)
    (by subst hy₃; wram_simp) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by subst hy₃; wram_simp) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by rw [em₃]; exact (hVA.mono_mem hm₂').mono hFF₂.le)
    (by rw [em₃]; exact (hzvA.mono_mem hm₂').mono hFF₂.le) (by rw [em₃]; exact hA₂)
    (by rw [em₃]; exact (hzA.mono_mem hm₂').mono hFF₂.le)
    (fun c => by rw [Pi.zero_apply, Int.natAbs_zero]; exact Nat.two_pow_pos K) hvK hK2 hX' hK'
    (hfit.of_le (by omega)))
    with y₄ ⟨hW₄, hF₄, hF₄', hm₄, -, -, -, -, -, -, -, hout₄⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs mFrontier = F' := ⟨_, rfl⟩
  obtain ⟨Pw', hPw'⟩ : ∃ p, y₄.regs mOut = p := ⟨_, rfl⟩
  replace hW₄ : VNListAt w y₄.mem Pw' (V.map (axpyVec 0 (-2))) F₄ := hF₄e ▸ hPw' ▸ hW₄
  replace hF₄ : F₂ ≤ F₄ := hF₄e ▸ hF₄
  replace hF₄' : F₄ ≤ F₂ + MapAxpyW.alloc m V.length K K := hF₄e ▸ hF₄'
  rw [map_axpy_zero_two] at hW₄
  have hm₄' : ∀ a < F, y₄.mem a = x.mem a := fun a ha => by
    rw [hm₄ a (by omega), em₃, hm₂' a ha]
  have k₄ : ∀ q : Fin 300, 260 ≤ q.val → q ≠ frontier → q ≠ pm2 → q ≠ one → q ≠ zero →
      y₄.regs q = x.regs q :=
    fun q hq h₁ h₂ h₃ h₄ => by
      rw [hout₄ q (natBank_ne _ (by omega))]; subst hy₃
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
        c₁₉, c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂, c₃₃, c₃₄, c₃₅, c₃₆,
        c₃₇, c₃₈, c₃₉, c₄₀, c₄₁, c₄₂, c₄₃, c₄₄, c₄₅, c₄₆, c₄₇, c₄₈, c₄₉, c₅₀, c₅₁⟩ := bank_ne hq
      wram_simp; exact k₂ q (by omega) h₃ h₄
  have k₄pm2 : y₄.regs pm2 = F := by
    rw [hout₄ pm2 (natBank_ne _ (by decide))]; subst hy₃; wram_simp
  have k₄one : y₄.regs one = 1 := by
    rw [hout₄ one (natBank_ne _ (by decide))]; subst hy₃; wram_simp
    rw [hg₂ one (by decide)]; subst hy₁; wram_simp
  have k₄zero : y₄.regs zero = 0 := by
    rw [hout₄ zero (natBank_ne _ (by decide))]; subst hy₃; wram_simp
    rw [hg₂ zero (by decide)]; subst hy₁; wram_simp
  have hfp : Fits w (2 ^ (n - 1) + 2 ^ (n - 1)) := hfit.of_le (by
    have : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
      rw [← two_mul, ← pow_succ']; congr 1; omega
    omega)
  have hfn : Fits w (n - 1) := hfit.of_le (by
    have : n - 1 < 2 ^ n := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num)
      (by omega))
    omega)
  have hfnm : Fits w ((n - 1) * m) := hfit.of_le (by omega)
  have hfpb : Fits w (Pb + (n - 1) * m) := hfit.of_le (by omega)
  wram_exec [hF₄e, hPw', k₄ pow2 (by decide) (by decide) (by decide) (by decide) (by decide), hpow,
    k₄ nn (by decide) (by decide) (by decide) (by decide) (by decide), hnn, k₄one,
    k₄ len (by decide) (by decide) (by decide) (by decide) (by decide), hlen,
    k₄ pb (by decide) (by decide) (by decide) (by decide) (by decide), hpb]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq hn' => ?_⟩
  · unfold preTime; omega
  · wram_simp [k₄pm2]; exact (hA₂.mono_mem fun a ha => by rw [hm₄ a ha, em₃]).mono (by omega)
  · wram_simp; exact hW₄
  · wram_simp
    rw [← two_mul, ← pow_succ']; congr 1; omega
  · wram_simp
  · wram_simp
  · wram_simp
  · wram_simp [k₄one]
  · wram_simp [k₄zero]
  · wram_simp; omega
  · wram_simp; omega
  · intro a ha; wram_simp; exact hm₄' a ha
  · have hn'' := hn'
    simp only [preRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn''
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀⟩ := hn''
    wram_simp; exact k₄ q hq n₃ n₄ n₁ n₂

/-! ### The loop -/

/-- **`selc` on the word RAM.** -/
theorem selc_exec {w : ℕ} (y : Data 300) {i P2 Pz P1 : ℕ} (hidx : y.regs idx = i)
    (hpow : y.regs pow2 = P2) (hzero : y.regs zero = 0) (hpz : y.regs pz = Pz)
    (hp1 : y.regs p1 = P1) (hfi : Fits w i) :
    ∃ y', ExecWithin w selc y y' 4 ∧ y'.mem = y.mem ∧ y'.regs cw = i / P2 ∧
      y'.regs pc = (if i / P2 = 0 then Pz else P1) ∧
      ∀ q : Fin 300, q ≠ cw → q ≠ pc → y'.regs q = y.regs q := by
  have hfd : Fits w (i / P2) := hfi.of_le (Nat.div_le_self _ _)
  unfold selc
  by_cases h0 : i / P2 = 0
  · wram_exec [hidx, hpow, h0, hzero, hpz]
    refine ⟨rfl, by wram_simp; exact h0.symm, by wram_simp [h0], fun q h₁ h₂ => by wram_simp⟩
  · have hne : i / P2 ≠ 0 := h0
    wram_exec [hidx, hpow, hne, hzero, hp1]
    refine ⟨rfl, by wram_simp, by wram_simp [ite_eq_right h0], fun q h₁ h₂ => by wram_simp⟩

/-- The output of `RankReduce` on the `idx`-th target of level `j + 2`. -/
def rrOut {k : ℕ} (B₀ : Fin k → Fin m → ℤ) (j idx : ℕ) : Fin m → ℤ :=
  rankReduceZ (fun i => (2 : ℤ) • prefixZ (lllInt B₀) (j + 2) i)
    (cvppZ (j + 1) ((voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·)))
    (∑ i : Fin (j + 2), bitZ idx (i : ℕ) • prefixZ (lllInt B₀) (j + 2) i)

/-- `vRelevantZ` lists the outputs `rrOut` of the `2^{j+2}` targets. -/
theorem vRelevantZ_eq_rrOut {k : ℕ} (B₀ : Fin k → Fin m → ℤ) (j : ℕ) :
    vRelevantZ (prefixZ (lllInt B₀) (j + 2)) (voronoiLevels (lllInt B₀) (j + 1)) =
      (List.range (2 ^ (j + 2))).map (rrOut B₀ j) := by
  rw [vRelevantZ_eq]; rfl

/-- The registers written by the body (besides the bank). -/
def bodyRegs : List (Fin 300) := [frontier, out, idx, t, cw, pc, px, rec]

/-- The instruction bound of one target. -/
def bodyTime (S : CvppSpec) (m j NV K : ℕ) : ℕ :=
  TargetW.time (j + 2) m K + RankReduceW.time S m NV (2 ^ (j + 1)) K (2 ^ (j + 2)) +
    NormRecW.time m K + AppendW.time (2 ^ (j + 2)) + 80

/-- The cells allocated for one target. -/
def bodyAlloc (S : CvppSpec) (m j NV K : ℕ) : ℕ :=
  TargetW.alloc (j + 2) m K + RankReduceW.alloc S m NV (2 ^ (j + 1)) K (2 ^ (j + 2)) +
    NormRecW.alloc m K + 2 ^ (j + 2) + 1

/-- The invariant after `i` targets. -/
def Inv (w : ℕ) (y₀ : Data 300) (F₀ E : ℕ) {k : ℕ} (B₀ : Fin k → Fin m → ℤ) (j i : ℕ)
    (y : Data 300) : Prop :=
  (∀ q : Fin 300, 260 ≤ q.val → q ∉ bodyRegs → y.regs q = y₀.regs q) ∧ y.regs idx = i ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + i * E ∧ (∀ a < F₀, y.mem a = y₀.mem a) ∧
    VNListAt w y.mem (y.regs out) ((List.range i).map (rrOut B₀ j)) (y.regs frontier)

/-- `⌊√(2^{n+1})⌋ + 1 ≤ 2^{n+1}`. -/
theorem sqrt_add_one_le (n : ℕ) : Nat.sqrt (2 ^ (n + 1)) + 1 ≤ 2 ^ (n + 1) := by
  have h : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
  have := Nat.sqrt_lt_self h
  omega

set_option maxHeartbeats 4000000 in
/-- **One target** of the loop. -/
theorem body_step (S : CvppSpec) {w : ℕ} (hw : 2 ≤ w) (y₀ : Data 300) {F₀ K k j : ℕ}
    {B₀ : Fin k → Fin m → ℤ} (hB₀ : LinearIndependent ℤ B₀) (hj : j + 2 ≤ k)
    {Pb Pw PD Pd Pz Pzv P1 Pm1 : ℕ} {dI DI : ℤ}
    (hd : (dI : ℚ) = gsDet (toK (prefixZ (lllInt B₀) (j + 2)) : Fin (j + 2) → Fin m → ℚ) (j + 1))
    (hD : (DI : ℚ) = gsDet (toK (prefixZ (lllInt B₀) (j + 2)) : Fin (j + 2) → Fin m → ℚ)
      (j + 2))
    (hbeta : y₀.regs beta = radix w) (hhalf : y₀.regs half = w / 2) (hpb : y₀.regs pb = Pb)
    (hnn : y₀.regs nn = j + 2)
    (hnv : y₀.regs nv = ((voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·)).length)
    (hpD : y₀.regs pD = PD) (hpd : y₀.regs pd = Pd) (hpz : y₀.regs pz = Pz)
    (hpzv : y₀.regs pzv = Pzv) (hp1 : y₀.regs p1 = P1) (hpm1 : y₀.regs pm1 = Pm1)
    (hlen : y₀.regs len = m) (hpow : y₀.regs pow2 = 2 ^ (j + 1)) (hpw : y₀.regs pw = Pw)
    (hpbn : y₀.regs pbn = Pb + (j + 1) * m)
    (hone : y₀.regs one = 1) (hzero : y₀.regs zero = 0)
    (hrows : ∀ i < j + 2, PVecAt w y₀.mem (Pb + i * m) (rowsOf (lllInt B₀) i) F₀)
    (hWA : VNListAt w y₀.mem Pw ((voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·)) F₀)
    (hDA : IntAt w y₀.mem PD DI F₀) (hdA : IntAt w y₀.mem Pd dI F₀)
    (hzA : IntAt w y₀.mem Pz 0 F₀) (hzvA : PVecAt w y₀.mem Pzv (0 : Fin m → ℤ) F₀)
    (h1A : IntAt w y₀.mem P1 1 F₀) (hm1A : IntAt w y₀.mem Pm1 (-1) F₀)
    (hK : 2 * Qbd k (maxNormSq B₀) < 2 ^ K)
    (hfit : Fits w (F₀ + 2 ^ (j + 2) * bodyAlloc S m j
      ((voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·)).length K)) (y : Data 300)
    (hy : Inv w y₀ F₀ (bodyAlloc S m j
      ((voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·)).length K) B₀ j (y.regs idx) y)
    (hlt : y.regs idx < 2 ^ (j + 2)) :
    ∃ y', ExecWithin w (body S) y y' (bodyTime S m j
        ((voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·)).length K) ∧
      Inv w y₀ F₀ (bodyAlloc S m j
        ((voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·)).length K) B₀ j
        (y.regs idx + 1) y' ∧
      y'.regs idx = y.regs idx + 1 := by
  set W := (voronoiLevels (lllInt B₀) (j + 1)).map ((2 : ℤ) • ·) with hWdef
  set E := bodyAlloc S m j W.length K with hE
  have hN1 : 1 ≤ maxNormSq B₀ := ShortestVectorLIP.LLL.one_le_maxNormSq B₀
  obtain ⟨i, hi⟩ : ∃ i, y.regs idx = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hfr, hidx, hFy₀, hFy₁, hmy, hout⟩ := hy
  obtain ⟨Fy, hFye⟩ : ∃ F', y.regs frontier = F' := ⟨_, rfl⟩
  obtain ⟨Po, hPo⟩ : ∃ p, y.regs out = p := ⟨_, rfl⟩
  rw [hFye] at hFy₀ hFy₁ hout
  rw [hPo] at hout
  have hiE : (i + 1) * E ≤ 2 ^ (j + 2) * E := Nat.mul_le_mul_right _ hlt
  have hsE : (i + 1) * E = i * E + E := by ring
  have hEdef : E = TargetW.alloc (j + 2) m K +
      RankReduceW.alloc S m W.length (2 ^ (j + 1)) K (2 ^ (j + 2)) + NormRecW.alloc m K +
      2 ^ (j + 2) + 1 := rfl
  -- the registers of `y`
  have ky : ∀ q : Fin 300, 260 ≤ q.val → q ∉ bodyRegs → y.regs q = y₀.regs q := hfr
  have kβ : y.regs beta = radix w := by rw [ky beta (by decide) (by decide), hbeta]
  have kh : y.regs half = w / 2 := by rw [ky half (by decide) (by decide), hhalf]
  have kpb : y.regs pb = Pb := by rw [ky pb (by decide) (by decide), hpb]
  have knn : y.regs nn = j + 2 := by rw [ky nn (by decide) (by decide), hnn]
  have kpzv : y.regs pzv = Pzv := by rw [ky pzv (by decide) (by decide), hpzv]
  have kpm1 : y.regs pm1 = Pm1 := by rw [ky pm1 (by decide) (by decide), hpm1]
  have klen : y.regs len = m := by rw [ky len (by decide) (by decide), hlen]
  have kpow : y.regs pow2 = 2 ^ (j + 1) := by rw [ky pow2 (by decide) (by decide), hpow]
  have kpz : y.regs pz = Pz := by rw [ky pz (by decide) (by decide), hpz]
  have kp1 : y.regs p1 = P1 := by rw [ky p1 (by decide) (by decide), hp1]
  have kzero : y.regs zero = 0 := by rw [ky zero (by decide) (by decide), hzero]
  have kone : y.regs one = 1 := by rw [ky one (by decide) (by decide), hone]
  -- the bounds
  have hQK : ∀ X : ℕ, X ≤ Qbd k (maxNormSq B₀) → X < 2 ^ K := fun X hX => by omega
  have hEQ : Ebd k (maxNormSq B₀) ≤ Qbd k (maxNormSq B₀) := Ebd_le_Qbd hN1
  have hKpos : 3 ≤ K := by
    have h := pow_le_Qbd (k := k) hN1
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    by_contra hK3
    push Not at hK3
    have : 2 ^ K ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- the facts of the target
  obtain ⟨hRR, hLt, hLle, hsK, htt, hxx, hB2, hW2⟩ := rrFacts hB₀ hj hlt hd hD
  rw [← hWdef] at hRR hLt hLle hsK hxx hW2
  set B' := lllInt B₀ with hB'
  set t₀ := tsum (rowsOf B') i (j + 2) with ht₀
  set c₀ := bitZ i (j + 1) with hc₀
  set bn := rowsOf B' (j + 1) with hbn
  set Fu := rrFuel (fun l => (2 : ℤ) • prefixZ B' (j + 2) l) with hFu
  set L := (rrTargetsI (cvppZ (j + 1) W) t₀ ((2 : ℤ) • bn) c₀ DI dI Fu (-c₀) (1 - c₀) t₀).length
    with hL
  -- the bounds
  have hQz : ∀ X : ℤ, X ≤ (Qbd k (maxNormSq B₀) : ℤ) → X < 2 ^ K := fun X hX => by
    have : ((Qbd k (maxNormSq B₀) : ℕ) : ℤ) < ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast hQK _ le_rfl
    push_cast at this; linarith
  have hL2 : L + 2 ≤ Qbd k (maxNormSq B₀) := by
    have h1 : Nat.sqrt (2 ^ (j + 2)) + 1 ≤ 2 ^ (j + 2) := sqrt_add_one_le (j + 1)
    have h2 : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hj
    have h3 := pow_le_Qbd (k := k) hN1
    omega
  have hLK : L + 2 < 2 ^ K := hQK _ hL2
  obtain ⟨hDpos, hDle⟩ := gsDet_prefix_le hB₀ hj hD
  have hd' : (dI : ℚ) = gsDet (toK (prefixZ B' (j + 1)) : Fin (j + 1) → Fin m → ℚ) (j + 1) := by
    rw [hd, gsDet_prefixZ B' hj (by omega), gsDet_prefixZ B' (by omega) le_rfl]
  obtain ⟨hdpos, hdle⟩ := gsDet_prefix_le hB₀ (show j + 1 ≤ k by omega) hd'
  have hpowQ : ∀ e ≤ k + 1, ((Ebd k (maxNormSq B₀) : ℤ)) ^ e ≤ (Qbd k (maxNormSq B₀) : ℤ) := by
    intro e he
    have h1 : Ebd k (maxNormSq B₀) ^ e ≤ Qbd k (maxNormSq B₀) := pow_Ebd_le_Qbd hN1 he
    exact_mod_cast h1
  have hDK : DI.natAbs < 2 ^ K := by
    have h2 : (DI.natAbs : ℤ) < 2 ^ K := by
      rw [Int.natCast_natAbs, abs_of_pos hDpos]
      exact hQz _ (hDle.trans (hpowQ _ (by omega)))
    exact_mod_cast h2
  have hdK : dI.natAbs < 2 ^ K := by
    have h2 : (dI.natAbs : ℤ) < 2 ^ K := by
      rw [Int.natCast_natAbs, abs_of_pos hdpos]
      exact hQz _ (hdle.trans (hpowQ _ (by omega)))
    exact_mod_cast h2
  have hmulQ : ∀ a : ℕ, a ≤ (k + 4) ^ 2 * 2 ^ (k + 4) →
      (a : ℤ) * (Ebd k (maxNormSq B₀) : ℤ) ≤ (Qbd k (maxNormSq B₀) : ℤ) := by
    intro a ha
    have h1 : a * Ebd k (maxNormSq B₀) ≤ Qbd k (maxNormSq B₀) := mul_Ebd_le_Qbd hN1 ha
    exact_mod_cast h1
  have hk4 : (k + 4) ^ 2 = (k + 4) * (k + 4) := sq _
  have hk4' : (k + 4) ^ 2 ≤ (k + 4) ^ 2 * 2 ^ (k + 4) := Nat.le_mul_of_pos_right _ (by positivity)
  have hsq : (j + 2) * (j + 2) ≤ (k + 4) ^ 2 * 2 ^ (k + 4) := by
    have h1 : (j + 2) * (j + 2) ≤ (k + 4) * (k + 4) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have htQ : t₀ ⬝ᵥ t₀ ≤ (Qbd k (maxNormSq B₀) : ℤ) := by
    have h2 := hmulQ _ hsq
    push_cast at h2
    linarith
  have htK : t₀ ⬝ᵥ t₀ < 2 ^ K := hQz _ htQ
  have hEQz : (Ebd k (maxNormSq B₀) : ℤ) ≤ (Qbd k (maxNormSq B₀) : ℤ) := by exact_mod_cast hEQ
  have hbnK : bn ⬝ᵥ bn < 2 ^ K := hQz _ ((rowsOf_dot_le hB₀ (j + 1)).trans hEQz)
  have hsK' : ∀ s ∈ rrTargetsI (cvppZ (j + 1) W) t₀ ((2 : ℤ) • bn) c₀ DI dI Fu (-c₀) (1 - c₀) t₀,
      s ⬝ᵥ s < 2 ^ K := by
    intro s hs
    have h1 := hsK s hs
    have ha : 2 * ((j + 2) * (j + 2)) + 2 ^ (j + 4) ≤ (k + 4) ^ 2 * 2 ^ (k + 4) := by
      have h2 : 2 ^ (j + 4) ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : (j + 2) * (j + 2) ≤ (k + 4) * (k + 4) := Nat.mul_le_mul (by omega) (by omega)
      have h6 : 16 ≤ 2 ^ (k + 4) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h7 : 4 * 4 ≤ (k + 4) * (k + 4) := Nat.mul_le_mul (by omega) (by omega)
      have h8 : 16 * (k + 4) ^ 2 ≤ (k + 4) ^ 2 * 2 ^ (k + 4) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h6
      have h9 : 16 * 2 ^ (k + 4) ≤ (k + 4) ^ 2 * 2 ^ (k + 4) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have h9 := hmulQ _ ha
    push_cast at h9
    exact hQz _ (by linarith)
  have hWK : ∀ v ∈ W, v ⬝ᵥ v < 2 ^ K := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have h1 := voronoiLevels_dot_le hB₀ (show j + 1 ≤ k by omega) hu
    have e : ((2 : ℤ) • u) ⬝ᵥ ((2 : ℤ) • u) = 4 * (u ⬝ᵥ u) := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    have ha : 4 * k ≤ (k + 4) ^ 2 * 2 ^ (k + 4) := by
      have h2 : 4 * (k + 4) ≤ (k + 4) * (k + 4) := Nat.mul_le_mul_right _ (by omega)
      omega
    have h9 := hmulQ _ ha
    have hE' : (k : ℤ) * (2 ^ (k - 1) * (maxNormSq B₀ : ℤ)) =
        (k : ℤ) * (Ebd k (maxNormSq B₀) : ℤ) := by unfold Ebd; push_cast; ring
    rw [hE'] at h1
    push_cast at h9
    exact hQz _ (by linarith)
  have hxQ : rrOut B₀ j i ⬝ᵥ rrOut B₀ j i ≤ (Qbd k (maxNormSq B₀) : ℤ) := by
    have h2 := hmulQ _ hsq
    push_cast at h2
    unfold rrOut
    linarith
  have hrK : ∀ l < j + 2, ∀ c, (rowsOf B' l c).natAbs < 2 ^ K := fun l _ c => by
    have h1 := natAbs_entry_le (rowsOf B' l) c
    have h2 := rowsOf_dot_le hB₀ l
    have h3 : ((rowsOf B' l c).natAbs : ℤ) < 2 ^ K := hQz _ (by linarith)
    exact_mod_cast h3
  have htsK : ∀ l ≤ j + 2, ∀ c, (tsum (rowsOf B') i l c).natAbs < 2 ^ K := fun l hl c => by
    have h1 := tsum_entry_le hB₀ i l c
    have ha : l ≤ (k + 4) ^ 2 * 2 ^ (k + 4) := by
      have h2 : k + 4 ≤ (k + 4) * (k + 4) := Nat.le_mul_self _
      omega
    have h9 := hmulQ _ ha
    have h3 : ((tsum (rowsOf B') i l c).natAbs : ℤ) < 2 ^ K := hQz _ (by linarith)
    exact_mod_cast h3
  have hfi : Fits w i := hfit.of_le (by
    have : 1 ≤ E := by rw [hEdef]; omega
    have : 2 ^ (j + 2) ≤ 2 ^ (j + 2) * E := Nat.le_mul_of_pos_right _ (by omega)
    omega)
  have hfn : Fits w (j + 2) := hfit.of_le (by
    have h1 : j + 2 < 2 ^ (j + 2) := Nat.lt_two_pow_self
    have : 1 ≤ E := by rw [hEdef]; omega
    have : 2 ^ (j + 2) ≤ 2 ^ (j + 2) * E := Nat.le_mul_of_pos_right _ (by omega)
    omega)
  have hmF : ∀ a < F₀, y.mem a = y₀.mem a := hmy
  have hctop : c₀ = ((i / 2 ^ (j + 1) : ℕ) : ℤ) := bitZ_top hlt
  have kpD : y.regs pD = PD := by rw [ky pD (by decide) (by decide), hpD]
  have kpd : y.regs pd = Pd := by rw [ky pd (by decide) (by decide), hpd]
  have kpw : y.regs pw = Pw := by rw [ky pw (by decide) (by decide), hpw]
  have knv : y.regs nv = W.length := by rw [ky nv (by decide) (by decide), hnv]
  have kpbn : y.regs pbn = Pb + (j + 1) * m := by rw [ky pbn (by decide) (by decide), hpbn]
  have hRAl : RankReduceW.alloc S m W.length (2 ^ (j + 1)) K L ≤
      RankReduceW.alloc S m W.length (2 ^ (j + 1)) K (2 ^ (j + 2)) :=
    RankReduceW.alloc_mono_L S (by
      have h : Nat.sqrt (2 ^ (j + 2)) + 1 ≤ 2 ^ (j + 2) := sqrt_add_one_le (j + 1); omega)
  have hRTm : RankReduceW.time S m W.length (2 ^ (j + 1)) K L ≤
      RankReduceW.time S m W.length (2 ^ (j + 1)) K (2 ^ (j + 2)) :=
    RankReduceW.time_mono_L S (by
      have h : Nat.sqrt (2 ^ (j + 2)) + 1 ≤ 2 ^ (j + 2) := sqrt_add_one_le (j + 1); omega)
  have hATm : AppendW.time i ≤ AppendW.time (2 ^ (j + 2)) := by unfold AppendW.time; omega
  unfold body
  wram_exec [kpb, knn, hidx, kpzv, kpm1, klen, kβ, hFye]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  -- the target
  wram_call (TargetW.exec_rename (natBank (k := 112) (n := 300) (by norm_num))
    (natBank_injective _) hw y₁ (F := Fy) (n := j + 2) (I := i) (K := K) (P := Pb) (Pzv := Pzv)
    (Pm := Pm1) (rows := rowsOf B')
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (fun l hl => by rw [em₁]; exact ((hrows l hl).mono_mem hmF).mono hFy₀)
    (by rw [em₁]; exact (hzvA.mono_mem hmF).mono hFy₀)
    (by rw [em₁]; exact (hm1A.mono_mem hmF).mono hFy₀) hfi hfn htsK hrK (by omega)
    (hfit.of_le (by omega)))
    with y₂ ⟨hT₂, hF₂, hF₂', hm₂, -, -, -, -, -, -, -, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs tFrontier = F' := ⟨_, rfl⟩
  obtain ⟨Pt₂, hPt₂⟩ : ∃ p, y₂.regs tRes = p := ⟨_, rfl⟩
  replace hT₂ : PVecAt w y₂.mem Pt₂ t₀ F₂ := hF₂e ▸ hPt₂ ▸ hT₂
  replace hF₂ : Fy ≤ F₂ := hF₂e ▸ hF₂
  replace hF₂' : F₂ ≤ Fy + TargetW.alloc (j + 2) m K := hF₂e ▸ hF₂'
  have hm₂' : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have k₂ : ∀ q : Fin 300, 260 ≤ q.val → y₂.regs q = y.regs q := fun q hq => by
    rw [hout₂ q (natBank_ne _ (by omega))]; subst hy₁
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
      c₁₉, c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂, c₃₃, c₃₄, c₃₅, c₃₆,
      c₃₇, c₃₈, c₃₉, c₄₀, c₄₁, c₄₂, c₄₃, c₄₄, c₄₅, c₄₆, c₄₇, c₄₈, c₄₉, c₅₀, c₅₁⟩ := bank_ne hq
    wram_simp
  wram_exec [hF₂e, hPt₂]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have k₃ : ∀ q : Fin 300, 260 ≤ q.val → q ≠ frontier → q ≠ t → y₃.regs q = y.regs q :=
    fun q hq h₁ h₂ => by subst hy₃; wram_simp; exact k₂ q hq
  -- the bit `c`
  wram_call (selc_exec y₃ (i := i) (P2 := 2 ^ (j + 1)) (Pz := Pz) (P1 := P1)
    (by rw [k₃ idx (by decide) (by decide) (by decide), hidx])
    (by rw [k₃ pow2 (by decide) (by decide) (by decide), kpow])
    (by rw [k₃ zero (by decide) (by decide) (by decide), kzero])
    (by rw [k₃ pz (by decide) (by decide) (by decide), kpz])
    (by rw [k₃ p1 (by decide) (by decide) (by decide), kp1]) hfi)
    with y₄ ⟨em₄, hcw₄, hpc₄, hr₄⟩
  have k₄ : ∀ q : Fin 300, 260 ≤ q.val → q ≠ frontier → q ≠ t → q ≠ cw → q ≠ pc →
      y₄.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ => by rw [hr₄ q h₃ h₄, k₃ q hq h₁ h₂]
  have k₄t : y₄.regs t = Pt₂ := by rw [hr₄ t (by decide) (by decide)]; subst hy₃; wram_simp
  have k₄f : y₄.regs frontier = F₂ := by
    rw [hr₄ frontier (by decide) (by decide)]; subst hy₃; wram_simp
  have hcA : IntAt w y₄.mem (if i / 2 ^ (j + 1) = 0 then Pz else P1) c₀ F₂ := by
    rw [em₄, em₃, hctop]
    have hz₂ : IntAt w y₂.mem Pz 0 F₂ := ((hzA.mono_mem fun a ha => by
      rw [hm₂' a (by omega), hmF a ha]).mono (by omega))
    have h1₂ : IntAt w y₂.mem P1 1 F₂ := ((h1A.mono_mem fun a ha => by
      rw [hm₂' a (by omega), hmF a ha]).mono (by omega))
    by_cases h0 : i / 2 ^ (j + 1) = 0
    · rw [ite_eq_left h0, h0]; exact hz₂
    · have h1 : i / 2 ^ (j + 1) = 1 := by
        have : i / 2 ^ (j + 1) < 2 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at hlt; omega
        omega
      rw [ite_eq_right h0, h1]; exact h1₂
  have hmv : ∀ a < F₀, y₄.mem a = y₀.mem a := fun a ha => by
    rw [em₄, em₃, hm₂' a (by omega), hmF a ha]
  wram_exec [k₄t, k₄ pbn (by decide) (by decide) (by decide) (by decide) (by decide), kpbn, hpc₄,
    hcw₄, k₄ pD (by decide) (by decide) (by decide) (by decide) (by decide), kpD,
    k₄ pd (by decide) (by decide) (by decide) (by decide) (by decide), kpd,
    k₄ pw (by decide) (by decide) (by decide) (by decide) (by decide), kpw,
    k₄ nv (by decide) (by decide) (by decide) (by decide) (by decide), knv,
    k₄ pz (by decide) (by decide) (by decide) (by decide) (by decide), kpz,
    k₄ pzv (by decide) (by decide) (by decide) (by decide) (by decide), kpzv,
    k₄ p1 (by decide) (by decide) (by decide) (by decide) (by decide), kp1,
    k₄ pm1 (by decide) (by decide) (by decide) (by decide) (by decide), kpm1,
    k₄ len (by decide) (by decide) (by decide) (by decide) (by decide), klen,
    k₄ pow2 (by decide) (by decide) (by decide) (by decide) (by decide), kpow,
    k₄ beta (by decide) (by decide) (by decide) (by decide) (by decide), kβ,
    k₄ half (by decide) (by decide) (by decide) (by decide) (by decide), kh, k₄f]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hcwv : i / 2 ^ (j + 1) = c₀.toNat := by rw [hctop]; rfl
  -- `RankReduce`
  wram_call (RankReduceW.exec_rename S (natBank (k := 260) (n := 300) (by norm_num))
    (natBank_injective _) hw y₅ (F := F₂) (K := K) (r := j + 1) (L := L) (Fu := Fu)
    (B := (fun l => (2 : ℤ) • prefixZ B' (j + 2) l) ∘ Fin.castSucc) (W := W) (t := t₀) (bn := bn)
    (c := c₀) (D := DI) (d := dI) (Pt := Pt₂) (Pbn := Pb + (j + 1) * m)
    (Pc := if i / 2 ^ (j + 1) = 0 then Pz else P1) (PD := PD) (Pd := Pd) (Pw := Pw) (Pz := Pz)
    (Pzv := Pzv) (P1 := P1) (Pm1 := Pm1) hB2 hW2 (bitZ_zero_or_one i (j + 1)) rfl hLt
    (by subst hy₅; wram_simp) (by subst hy₅; wram_simp) (by subst hy₅; wram_simp)
    (by subst hy₅; wram_simp) (by subst hy₅; wram_simp) (by subst hy₅; wram_simp)
    (by subst hy₅; wram_simp [hcwv]) (by subst hy₅; wram_simp) (by subst hy₅; wram_simp)
    (by subst hy₅; wram_simp) (by subst hy₅; wram_simp) (by subst hy₅; wram_simp)
    (by subst hy₅; wram_simp) (by subst hy₅; wram_simp) (by subst hy₅; wram_simp)
    (by subst hy₅; wram_simp) (by subst hy₅; wram_simp)
    (by rw [em₅]; exact hcA)
    (by rw [em₅]; exact (hDA.mono_mem hmv).mono (by omega))
    (by rw [em₅]; exact (hdA.mono_mem hmv).mono (by omega))
    (by rw [em₅, em₄, em₃]; exact hT₂)
    (by rw [em₅]; exact ((hrows (j + 1) (by omega)).mono_mem hmv).mono (by omega))
    (by rw [em₅]; exact (hWA.mono_mem hmv).mono (by omega))
    (by rw [em₅]; exact (hzA.mono_mem hmv).mono (by omega))
    (by rw [em₅]; exact (hzvA.mono_mem hmv).mono (by omega))
    (by rw [em₅]; exact (h1A.mono_mem hmv).mono (by omega))
    (by rw [em₅]; exact (hm1A.mono_mem hmv).mono (by omega))
    hLK hDK hdK htK hbnK hsK' hWK (by omega) (hfit.of_le (by omega)))
    with y₆ ⟨hX₆, hF₆, hF₆', hm₆, hrr₆, hout₆⟩
  obtain ⟨F₆, hF₆e⟩ : ∃ F', y₆.regs rFrontier = F' := ⟨_, rfl⟩
  obtain ⟨X₆, hX₆e⟩ : ∃ p, y₆.regs rRes = p := ⟨_, rfl⟩
  have hRReq : rrLoopI (cvppZ (j + 1) W) t₀ ((2 : ℤ) • bn) c₀ DI dI Fu (-c₀) (1 - c₀) t₀ =
      rrOut B₀ j i := hRR.symm
  replace hX₆ : PVecAt w y₆.mem X₆ (rrOut B₀ j i) F₆ := by
    rw [← hRReq]; exact hF₆e ▸ hX₆e ▸ hX₆
  replace hF₆ : F₂ ≤ F₆ := hF₆e ▸ hF₆
  replace hF₆' : F₆ ≤ F₂ + RankReduceW.alloc S m W.length (2 ^ (j + 1)) K L := hF₆e ▸ hF₆'
  have hm₆' : ∀ a < F₂, y₆.mem a = y₄.mem a := fun a ha => by rw [hm₆ a ha, em₅]
  have k₆ : ∀ q : Fin 300, 260 ≤ q.val → q ≠ frontier → q ≠ t → q ≠ cw → q ≠ pc →
      y₆.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ => by
    rw [hout₆ q (natBank_ne _ (by omega))]; subst hy₅
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
      c₁₉, c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂, c₃₃, c₃₄, c₃₅, c₃₆,
      c₃₇, c₃₈, c₃₉, c₄₀, c₄₁, c₄₂, c₄₃, c₄₄, c₄₅, c₄₆, c₄₇, c₄₈, c₄₉, c₅₀, c₅₁⟩ := bank_ne hq
    wram_simp; exact k₄ q hq h₁ h₂ h₃ h₄
  wram_exec [hF₆e, hX₆e, k₆ pz (by decide) (by decide) (by decide) (by decide) (by decide), kpz,
    k₆ len (by decide) (by decide) (by decide) (by decide) (by decide), klen,
    k₆ beta (by decide) (by decide) (by decide) (by decide) (by decide), kβ]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  have hmv' : ∀ a < F₀, y₇.mem a = y₀.mem a := fun a ha => by
    rw [em₇, hm₆' a (by omega), hmv a ha]
  -- the record
  wram_call (NormRecW.exec_rename (natBank (k := 96) (n := 300) (by norm_num))
    (natBank_injective _) hw y₇ (Pv := X₆) (Pz := Pz) (F := F₆) (X := Qbd k (maxNormSq B₀))
    (K := K) (v := rrOut B₀ j i)
    (by subst hy₇; wram_simp) (by subst hy₇; wram_simp) (by subst hy₇; wram_simp)
    (by subst hy₇; wram_simp) (by subst hy₇; wram_simp)
    (by rw [em₇]; exact hX₆) ((hzA.mono_mem hmv').mono (by omega)) hxQ hK
    (hfit.of_le (by omega)))
    with y₈ ⟨hR₈, hrec₈, hF₈e, hF₈', hm₈, -, -, -, -, hout₈⟩
  obtain ⟨R₈, hR₈e⟩ : ∃ r, y₈.regs nRes = r := ⟨_, rfl⟩
  obtain ⟨F₈, hF₈⟩ : ∃ f, y₈.regs nFrontier = f := ⟨_, rfl⟩
  replace hR₈ : F₆ ≤ R₈ := hR₈e ▸ hR₈
  replace hrec₈ : VNAt w y₈.mem R₈ (rrOut B₀ j i) F₈ := hF₈ ▸ hR₈e ▸ hrec₈
  replace hF₈e : F₈ = R₈ + 2 := hF₈ ▸ hR₈e ▸ hF₈e
  replace hF₈' : F₈ ≤ F₆ + NormRecW.alloc m K := hF₈ ▸ hF₈'
  have hm₈' : ∀ a < F₆, y₈.mem a = y₆.mem a := fun a ha => by rw [hm₈ a ha, em₇]
  have k₈ : ∀ q : Fin 300, 260 ≤ q.val → q ≠ frontier → q ≠ t → q ≠ cw → q ≠ pc → q ≠ px →
      y₈.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ => by
    rw [hout₈ q (natBank_ne _ (by omega))]; subst hy₇
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
      c₁₉, c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂, c₃₃, c₃₄, c₃₅, c₃₆,
      c₃₇, c₃₈, c₃₉, c₄₀, c₄₁, c₄₂, c₄₃, c₄₄, c₄₅, c₄₆, c₄₇, c₄₈, c₄₉, c₅₀, c₅₁⟩ := bank_ne hq
    wram_simp; exact k₆ q hq h₁ h₂ h₃ h₄
  have k₈out : y₈.regs out = Po := by
    rw [k₈ out (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPo]
  have k₈idx : y₈.regs idx = i := by
    rw [k₈ idx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hidx]
  have k₈one : y₈.regs one = 1 := by
    rw [k₈ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), kone]
  wram_exec [hF₈, hR₈e, k₈out, k₈idx]
  refine WP.name fun y₉ hy₉ => ?_
  have em₉ : y₉.mem = y₈.mem := by subst hy₉; rfl
  have hlen_i : ((List.range i).map (rrOut B₀ j)).length = i := by simp
  have hold : VNListAt w y₈.mem Po ((List.range i).map (rrOut B₀ j)) F₈ :=
    (hout.mono_mem fun a ha => by
      rw [hm₈' a (by omega), hm₆' a (by omega), em₄, em₃, hm₂' a ha]).mono (by omega)
  -- the append
  wram_call (AppendW.exec_rename (natBank (k := 16) (n := 300) (by norm_num))
    (natBank_injective _) y₉ (w := w) (L := Po) (N := i) (V := R₈) (F := F₈)
    (by subst hy₉; wram_simp) (by subst hy₉; wram_simp) (by subst hy₉; wram_simp)
    (by subst hy₉; wram_simp) (by have := hold.1; rw [hlen_i] at this; omega)
    (hfit.of_le (by omega)))
    with y₁₀ ⟨hres₁₀, hc₁₀, hl₁₀, hF₁₀, hm₁₀, -, -, -, hout₁₀⟩
  have k₁₀ : ∀ q : Fin 300, 260 ≤ q.val → q ≠ frontier → q ≠ t → q ≠ cw → q ≠ pc → q ≠ px →
      q ≠ rec → y₁₀.regs q = y.regs q := fun q hq h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [hout₁₀ q (natBank_ne _ (by omega))]; subst hy₉
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
      c₁₉, c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂, c₃₃, c₃₄, c₃₅, c₃₆,
      c₃₇, c₃₈, c₃₉, c₄₀, c₄₁, c₄₂, c₄₃, c₄₄, c₄₅, c₄₆, c₄₇, c₄₈, c₄₉, c₅₀, c₅₁⟩ := bank_ne hq
    wram_simp; exact k₈ q hq h₁ h₂ h₃ h₄ h₅
  have hF10v : y₁₀.regs aFrontier = F₈ + i + 1 := hF₁₀
  have hR10v : y₁₀.regs aRes = F₈ := hres₁₀
  have k₁₀idx : y₁₀.regs idx = i := by
    rw [k₁₀ idx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hidx]
  have k₁₀one : y₁₀.regs one = 1 := by
    rw [k₁₀ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), kone]
  have hfi1 : Fits w (i + 1) := hfit.of_le (by
    have : 1 ≤ E := by rw [hEdef]; omega
    have : 2 ^ (j + 2) ≤ 2 ^ (j + 2) * E := Nat.le_mul_of_pos_right _ (by omega)
    omega)
  wram_exec [hF10v, hR10v, k₁₀idx, k₁₀one]
  refine ⟨by unfold bodyTime; omega, ⟨fun q hq hn => ?_, ?_, ?_, ?_, fun a ha => ?_, ?_⟩,
    by wram_simp⟩
  · have hn' := hn
    simp only [bodyRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := hn'
    wram_simp
    rw [k₁₀ q hq n₁ n₄ n₅ n₆ n₇ n₈, ky q hq hn]
  · wram_simp
  · wram_simp; omega
  · wram_simp; omega
  · wram_simp
    rw [hm₁₀ a (by omega), em₉, hm₈' a (by omega), hm₆' a (by omega), em₄, em₃,
      hm₂' a (by omega), hmF a ha]
  · wram_simp
    rw [List.range_succ, List.map_append, List.map_singleton]
    have h := VNListAt.append (mem' := y₁₀.mem) (F := F₈) hold hrec₈
      (fun i' hi' => by rw [hc₁₀ i' (by rw [hlen_i] at hi'; exact hi'), em₉])
      (by rw [hlen_i, hl₁₀]) (fun a ha => by rw [hm₁₀ a ha, em₉])
    rw [hlen_i] at h
    exact h

/-! ### `post` -/

/-- The registers written by `post` (besides the bank). -/
def postRegs : List (Fin 300) := [frontier, negs, res, nres]

/-- The instruction bound of `post`. -/
def postTime (m N K : ℕ) : ℕ := MapAxpyW.time m N K K + ConcatW.time N N + 40

/-- The cells allocated by `post`. -/
def postAlloc (m N K : ℕ) : ℕ := MapAxpyW.alloc m N K K + 2 * N

/-- **`post` on the word RAM**: the negated list and the concatenation `U ++ (−U)`. -/
theorem post_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 300) {F K Po Pz Pzv P1 X' : ℕ}
    {U : List (Fin m → ℤ)}
    (hbeta : x.regs beta = radix w) (hf : x.regs frontier = F) (hout : x.regs out = Po)
    (hcnt : x.regs cnt = U.length) (hpz : x.regs pz = Pz) (hpzv : x.regs pzv = Pzv)
    (hp1 : x.regs p1 = P1) (hlen : x.regs len = m)
    (hUA : VNListAt w x.mem Po U F) (hzA : IntAt w x.mem Pz 0 F)
    (hzvA : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F) (h1A : IntAt w x.mem P1 1 F)
    (hUK : ∀ u ∈ U, ∀ c, (u c).natAbs < 2 ^ K)
    (hX' : ∀ u ∈ U, u ⬝ᵥ u ≤ (X' : ℤ)) (hK' : 2 * X' < 2 ^ K) (hK : 1 ≤ K)
    (hfit : Fits w (F + postAlloc m U.length K + 1)) :
    ∃ y, ExecWithin w post x y (postTime m U.length K) ∧
      VNListAt w y.mem (y.regs res) (U ++ U.map Neg.neg) (y.regs frontier) ∧
      y.regs nres = U.length + U.length ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + postAlloc m U.length K ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 300, 260 ≤ q.val → q ∉ postRegs → y.regs q = x.regs q := by
  have h1K : (1 : ℤ).natAbs < 2 ^ K := by show 1 < 2 ^ K; exact Nat.one_lt_two_pow (by omega)
  have hal : postAlloc m U.length K = MapAxpyW.alloc m U.length K K + 2 * U.length := rfl
  unfold post
  wram_exec [hout, hcnt, hpzv, hp1, hpz, hlen, hbeta, hf]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (MapAxpyW.exec_rename (natBank (k := 112) (n := 300) (by norm_num))
    (natBank_injective _) hw y₁ (F := F) (K := K) (K' := K) (X' := X') (Pzv := Pzv) (Pr := P1)
    (Pz := Pz) (L := Po) (vs := U) (z := 0) (r := 1)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by rw [em₁]; exact hUA) (by rw [em₁]; exact hzvA) (by rw [em₁]; exact h1A)
    (by rw [em₁]; exact hzA)
    (fun c => by rw [Pi.zero_apply, Int.natAbs_zero]; exact Nat.two_pow_pos K) hUK h1K
    (fun u hu => by
      have e : axpyVec 0 1 u = -u := by funext c; simp [axpyVec]
      rw [e, neg_dotProduct_neg]; exact hX' u hu) hK' (hfit.of_le (by omega)))
    with y₂ ⟨hN₂, hF₂, hF₂', hm₂, -, -, -, -, -, -, -, hout₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  obtain ⟨Pn, hPn⟩ : ∃ p, y₂.regs mOut = p := ⟨_, rfl⟩
  replace hN₂ : VNListAt w y₂.mem Pn (U.map (axpyVec 0 1)) F₂ := hF₂e ▸ hPn ▸ hN₂
  rw [map_axpy_zero_neg] at hN₂
  replace hF₂ : F ≤ F₂ := hF₂e ▸ hF₂
  replace hF₂' : F₂ ≤ F + MapAxpyW.alloc m U.length K K := hF₂e ▸ hF₂'
  have hm₂' : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have k₂ : ∀ q : Fin 300, 260 ≤ q.val → y₂.regs q = x.regs q := fun q hq => by
    rw [hout₂ q (natBank_ne _ (by omega))]; subst hy₁
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
      c₁₉, c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂, c₃₃, c₃₄, c₃₅, c₃₆,
      c₃₇, c₃₈, c₃₉, c₄₀, c₄₁, c₄₂, c₄₃, c₄₄, c₄₅, c₄₆, c₄₇, c₄₈, c₄₉, c₅₀, c₅₁⟩ := bank_ne hq
    wram_simp
  wram_exec [hF₂e, hPn, k₂ out (by decide), hout, k₂ cnt (by decide), hcnt]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hlenN : (U.map Neg.neg).length = U.length := List.length_map _
  wram_call (ConcatW.exec_rename (natBank (k := 16) (n := 300) (by norm_num))
    (natBank_injective _) y₃ (w := w) (A := Po) (B := Pn) (NA := U.length) (NB := U.length)
    (F := F₂) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp) (by subst hy₃; wram_simp)
    (by subst hy₃; wram_simp) (by subst hy₃; wram_simp) (by have := hUA.1; omega)
    (by have := hN₂.1; rw [hlenN] at this; omega) (hfit.of_le (by omega)))
    with y₄ ⟨hres₄, hca₄, hcb₄, hF₄, hm₄, -, -, -, -, hout₄⟩
  have hR4 : y₄.regs cRes = F₂ := hres₄
  have hF4 : y₄.regs cFrontier = F₂ + U.length + U.length := hF₄
  have k₄ : ∀ q : Fin 300, 260 ≤ q.val → q ≠ frontier → q ≠ negs → y₄.regs q = x.regs q :=
    fun q hq h₁ h₂ => by
      rw [hout₄ q (natBank_ne _ (by omega))]; subst hy₃
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇, c₁₈,
        c₁₉, c₂₀, c₂₁, c₂₂, c₂₃, c₂₄, c₂₅, c₂₆, c₂₇, c₂₈, c₂₉, c₃₀, c₃₁, c₃₂, c₃₃, c₃₄, c₃₅, c₃₆,
        c₃₇, c₃₈, c₃₉, c₄₀, c₄₁, c₄₂, c₄₃, c₄₄, c₄₅, c₄₆, c₄₇, c₄₈, c₄₉, c₅₀, c₅₁⟩ := bank_ne hq
      wram_simp; exact k₂ q hq
  have hfcc : Fits w (U.length + U.length) := hfit.of_le (by omega)
  wram_exec [hF4, hR4, k₄ cnt (by decide) (by decide) (by decide), hcnt]
  refine ⟨by unfold postTime; omega, ?_, by wram_simp, by wram_simp; omega,
    by wram_simp; omega, fun a ha => ?_, fun q hq hn => ?_⟩
  · wram_simp
    have h := VNListAt.concat (mem' := y₄.mem) (F := F₂)
      ((hUA.mono_mem hm₂').mono hF₂) hN₂
      (fun i hi => by rw [hca₄ i hi, em₃])
      (fun i hi => by rw [hcb₄ i (by rw [hlenN] at hi; exact hi), em₃])
      (fun a ha => by rw [hm₄ a ha, em₃])
    rw [hlenN] at h
    exact h
  · wram_simp; rw [hm₄ a (by omega), em₃, hm₂' a ha]
  · have hn' := hn
    simp only [postRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, n₄⟩ := hn'
    wram_simp; exact k₄ q hq n₁ n₂

/-! ### The program -/

/-- The registers written by the program (besides the bank). -/
def allRegs : List (Fin 300) :=
  [one, zero, frontier, pm2, pw, cnt, nm1, pbn, out, idx, t, cw, pc, px, rec, negs, res, nres]

/-- The instruction bound of `VRelevant` at level `j + 2`, for `|V_{j+1}| = NV`. -/
def time (S : CvppSpec) (m j NV K : ℕ) : ℕ :=
  preTime m NV K + (2 ^ (j + 2) * (bodyTime S m j NV K + 2) + 2) + postTime m (2 ^ (j + 2)) K

/-- The cells allocated by `VRelevant` at level `j + 2`. -/
def alloc (S : CvppSpec) (m j NV K : ℕ) : ℕ :=
  preAlloc m NV K + 2 ^ (j + 2) * bodyAlloc S m j NV K + postAlloc m (2 ^ (j + 2)) K +
    2 ^ (j + 2) + 1

/-- The squared norms of the vectors of a level are below the global bound. -/
theorem voronoiLevels_le_Qbd {k : ℕ} {B₀ : Fin k → Fin m → ℤ} (hB₀ : LinearIndependent ℤ B₀)
    {j : ℕ} (hj : j ≤ k) {v : Fin m → ℤ} (hv : v ∈ voronoiLevels (lllInt B₀) j) :
    4 * (v ⬝ᵥ v) ≤ (Qbd k (maxNormSq B₀) : ℤ) := by
  have hN1 : 1 ≤ maxNormSq B₀ := ShortestVectorLIP.LLL.one_le_maxNormSq B₀
  have h1 := voronoiLevels_dot_le hB₀ hj hv
  have ha : 4 * k ≤ (k + 4) ^ 2 * 2 ^ (k + 4) := by
    have h2 : 4 * (k + 4) ≤ (k + 4) * (k + 4) := Nat.mul_le_mul_right _ (by omega)
    have hk4 : (k + 4) ^ 2 = (k + 4) * (k + 4) := sq _
    have hk4' : (k + 4) ^ 2 ≤ (k + 4) ^ 2 * 2 ^ (k + 4) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have h8 : (4 * k * Ebd k (maxNormSq B₀) : ℕ) ≤ Qbd k (maxNormSq B₀) := mul_Ebd_le_Qbd hN1 ha
  have h9 : ((4 * k * Ebd k (maxNormSq B₀) : ℕ) : ℤ) ≤ (Qbd k (maxNormSq B₀) : ℤ) := by
    exact_mod_cast h8
  have hE' : (k : ℤ) * (2 ^ (k - 1) * (maxNormSq B₀ : ℤ)) =
      (k : ℤ) * (Ebd k (maxNormSq B₀) : ℤ) := by unfold Ebd; push_cast; ring
  rw [hE'] at h1
  push_cast at h9
  linarith

/-- An entry is below `2 ^ K` when the squared norm is at most `X` and `2 X < 2 ^ K`. -/
theorem entry_lt_of_dot_le {v : Fin m → ℤ} {X K : ℕ} (h : v ⬝ᵥ v ≤ (X : ℤ)) (hK : 2 * X < 2 ^ K)
    (c : Fin m) : (v c).natAbs < 2 ^ K := by
  have h1 := natAbs_entry_le v c
  have h3 : ((2 * X : ℕ) : ℤ) < ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast hK
  have h4 : ((2 * X : ℕ) : ℤ) = 2 * (X : ℤ) := by push_cast; ring
  have h5 : (0 : ℤ) ≤ (X : ℤ) := by positivity
  have : ((v c).natAbs : ℤ) < ((2 ^ K : ℕ) : ℤ) := by linarith
  exact_mod_cast this

set_option maxHeartbeats 4000000 in
/-- **`VRelevant` with the negations on the word RAM.** At level `j + 2 ≤ k` of `VoronoiCell` on
the reduced basis `B' = lllInt B₀` of linearly independent rows `B₀`: with the rows of `B'` at
`Pb + i m` (`PVecAt`), the list `V = voronoiLevels B' (j + 1)` (`VNListAt`), the Gram determinants
`d = d_{j+1}`, `D = d_{j+2}` of the prefix `B'_{j+2}` (`IntAt`), the constants, `2^{j+1}` in
`pow2`, the oracle `S` and the global bound `2 Qbd k N₀ < 2 ^ K`, the program leaves in `res` a
list of records of `U ++ (−U)`, `U = vRelevantZ B'_{j+2} V`, and its length in `nres`, within
`time S m j |V| K` instructions and `alloc S m j |V| K` cells. Memory below the frontier and the
registers outside `allRegs` are unchanged. -/
theorem exec (S : CvppSpec) {w : ℕ} (hw : 2 ≤ w) (x : Data 300) {F K k j : ℕ}
    {B₀ : Fin k → Fin m → ℤ} (hB₀ : LinearIndependent ℤ B₀) (hj : j + 2 ≤ k)
    {Pb Pv PD Pd Pz Pzv P1 Pm1 : ℕ} {dI DI : ℤ}
    (hd : (dI : ℚ) = gsDet (toK (prefixZ (lllInt B₀) (j + 2)) : Fin (j + 2) → Fin m → ℚ) (j + 1))
    (hD : (DI : ℚ) = gsDet (toK (prefixZ (lllInt B₀) (j + 2)) : Fin (j + 2) → Fin m → ℚ)
      (j + 2))
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = F)
    (hpb : x.regs pb = Pb) (hnn : x.regs nn = j + 2) (hpv : x.regs pv = Pv)
    (hnv : x.regs nv = (voronoiLevels (lllInt B₀) (j + 1)).length) (hpD : x.regs pD = PD)
    (hpd : x.regs pd = Pd) (hpz : x.regs pz = Pz) (hpzv : x.regs pzv = Pzv)
    (hp1 : x.regs p1 = P1) (hpm1 : x.regs pm1 = Pm1) (hlen : x.regs len = m)
    (hpow : x.regs pow2 = 2 ^ (j + 1))
    (hrows : ∀ i < j + 2, PVecAt w x.mem (Pb + i * m) (rowsOf (lllInt B₀) i) F)
    (hVA : VNListAt w x.mem Pv (voronoiLevels (lllInt B₀) (j + 1)) F)
    (hDA : IntAt w x.mem PD DI F) (hdA : IntAt w x.mem Pd dI F) (hzA : IntAt w x.mem Pz 0 F)
    (hzvA : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F) (h1A : IntAt w x.mem P1 1 F)
    (hm1A : IntAt w x.mem Pm1 (-1) F)
    (hK : 2 * Qbd k (maxNormSq B₀) < 2 ^ K)
    (hfit : Fits w (F + alloc S m j (voronoiLevels (lllInt B₀) (j + 1)).length K)) :
    ∃ y, ExecWithin w (program S) x y
        (time S m j (voronoiLevels (lllInt B₀) (j + 1)).length K) ∧
      VNListAt w y.mem (y.regs res)
        (vRelevantZ (prefixZ (lllInt B₀) (j + 2)) (voronoiLevels (lllInt B₀) (j + 1)) ++
          (vRelevantZ (prefixZ (lllInt B₀) (j + 2)) (voronoiLevels (lllInt B₀) (j + 1))).map
            Neg.neg) (y.regs frontier) ∧
      y.regs nres = 2 ^ (j + 2) + 2 ^ (j + 2) ∧
      F ≤ y.regs frontier ∧
      y.regs frontier ≤ F + alloc S m j (voronoiLevels (lllInt B₀) (j + 1)).length K ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      ∀ q : Fin 300, 260 ≤ q.val → q ∉ allRegs → y.regs q = x.regs q := by
  set V := voronoiLevels (lllInt B₀) (j + 1) with hVdef
  have hN1 : 1 ≤ maxNormSq B₀ := ShortestVectorLIP.LLL.one_le_maxNormSq B₀
  have hKpos : 3 ≤ K := by
    have h := pow_le_Qbd (k := k) hN1
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    by_contra hK3
    push Not at hK3
    have : 2 ^ K ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hal : alloc S m j V.length K = preAlloc m V.length K +
      2 ^ (j + 2) * bodyAlloc S m j V.length K + postAlloc m (2 ^ (j + 2)) K +
      2 ^ (j + 2) + 1 := rfl
  have hVQ : ∀ v ∈ V, 4 * (v ⬝ᵥ v) ≤ (Qbd k (maxNormSq B₀) : ℤ) := fun v hv =>
    voronoiLevels_le_Qbd hB₀ (by omega) hv
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  -- `pre`
  wram_call (pre_exec hw x (F := F) (K := K) (n := j + 2) (Pb := Pb) (Pv := Pv) (Pz := Pz)
    (Pzv := Pzv) (Pm1 := Pm1) (X' := Qbd k (maxNormSq B₀)) (V := V) hbeta hf hpb hnn (by omega)
    hpv hnv hpz hpzv hpm1 hlen (by rw [hpow, show j + 2 - 1 = j + 1 by omega]) hVA hzA hzvA hm1A
    (by
      have := (hrows (j + 1) (by omega)).1
      rw [show j + 2 - 1 = j + 1 by omega]
      omega)
    (fun v hv c => entry_lt_of_dot_le (X := Qbd k (maxNormSq B₀)) (by
      have h1 := hVQ v hv; have h2 := dot_self_nonneg' v; linarith) hK c)
    (fun v hv => by
      have e : axpyVec 0 (-2) v ⬝ᵥ axpyVec 0 (-2) v = 4 * (v ⬝ᵥ v) := by
        simp only [axpyVec, dotProduct, Pi.zero_apply]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_; ring
      rw [e]; exact hVQ v hv) hK (by omega) (hfit.of_le (by omega)))
    with y₁ ⟨hm2₁, hW₁, hcnt₁, hpbn₁, hout₁, hidx₁, hone₁, hzero₁, hF₁, hF₁', hm₁, hr₁⟩
  obtain ⟨F₁, hF₁e⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁e] at hm2₁ hW₁ hF₁ hF₁' hout₁
  have k₁ : ∀ q : Fin 300, 260 ≤ q.val → q ∉ preRegs → y₁.regs q = x.regs q := hr₁
  have hm₁' : ∀ a < F, y₁.mem a = x.mem a := hm₁
  obtain ⟨Pw, hPw⟩ : ∃ p, y₁.regs pw = p := ⟨_, rfl⟩
  rw [hPw] at hW₁
  have hW₁' : VNListAt w y₁.mem Pw (V.map ((2 : ℤ) • ·)) F₁ := hW₁
  have hlenW : (V.map ((2 : ℤ) • ·)).length = V.length := List.length_map _
  -- the loop
  have hbody := fun (y : Data 300) hy hlt => body_step S hw y₁ (F₀ := F₁) (K := K) (k := k)
    (j := j) (B₀ := B₀) hB₀ hj (Pb := Pb) (Pw := Pw) (PD := PD) (Pd := Pd) (Pz := Pz)
    (Pzv := Pzv) (P1 := P1) (Pm1 := Pm1) (dI := dI) (DI := DI) hd hD
    (by rw [k₁ beta (by decide) (by decide), hbeta])
    (by rw [k₁ half (by decide) (by decide), hhalf])
    (by rw [k₁ pb (by decide) (by decide), hpb]) (by rw [k₁ nn (by decide) (by decide), hnn])
    (by rw [k₁ nv (by decide) (by decide), hnv, hlenW])
    (by rw [k₁ pD (by decide) (by decide), hpD]) (by rw [k₁ pd (by decide) (by decide), hpd])
    (by rw [k₁ pz (by decide) (by decide), hpz]) (by rw [k₁ pzv (by decide) (by decide), hpzv])
    (by rw [k₁ p1 (by decide) (by decide), hp1]) (by rw [k₁ pm1 (by decide) (by decide), hpm1])
    (by rw [k₁ len (by decide) (by decide), hlen])
    (by rw [k₁ pow2 (by decide) (by decide), hpow]) hPw hpbn₁ hone₁ hzero₁
    (fun i hi => ((hrows i hi).mono_mem hm₁').mono hF₁) hW₁'
    ((hDA.mono_mem hm₁').mono hF₁) ((hdA.mono_mem hm₁').mono hF₁)
    ((hzA.mono_mem hm₁').mono hF₁) ((hzvA.mono_mem hm₁').mono hF₁)
    ((h1A.mono_mem hm₁').mono hF₁) ((hm1A.mono_mem hm₁').mono hF₁) hK
    (hfit.of_le (by rw [hlenW]; omega)) y hy hlt
  rw [hlenW] at hbody
  obtain ⟨y₂, hy₂, hI₂, -⟩ := ExecWithin.loop_count (index := idx) (limit := cnt)
    (N := 2 ^ (j + 2)) (T := bodyTime S m j V.length K) (body := body S)
    (Inv w y₁ F₁ (bodyAlloc S m j V.length K) B₀ j)
    (fun y hy => by rw [hy.1 cnt (by decide) (by decide), hcnt₁])
    (fun y hy hlt => hbody y hy hlt) (by rw [hidx₁]; omega)
    (by
      rw [hidx₁]
      refine ⟨fun q _ _ => rfl, hidx₁, by rw [hF₁e], by rw [hF₁e]; omega, fun a _ => rfl, ?_⟩
      rw [hout₁, hF₁e]
      exact VNListAt.nil le_rfl)
  rw [hidx₁, Nat.sub_zero] at hy₂
  refine WP.seq (WP.of_execWithin hy₂ ?_)
  obtain ⟨hfr₂, -, hF₂, hF₂', hm₂, hU₂⟩ := hI₂
  rw [← vRelevantZ_eq_rrOut] at hU₂
  set U := vRelevantZ (prefixZ (lllInt B₀) (j + 2)) V with hUdef
  have hlenU : U.length = 2 ^ (j + 2) := by rw [hUdef]; exact length_vRelevantZ _ _
  have k₂ : ∀ q : Fin 300, 260 ≤ q.val → q ∉ bodyRegs → q ∉ preRegs →
      y₂.regs q = x.regs q := fun q hq h₁ h₂ => by rw [hfr₂ q hq h₁, k₁ q hq h₂]
  have hm₂' : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), hm₁' a ha]
  -- the bounds of `U`
  have hUQ : ∀ u ∈ U, u ⬝ᵥ u ≤ (Qbd k (maxNormSq B₀) : ℤ) := by
    intro u hu
    rw [hUdef, vRelevantZ_eq_rrOut] at hu
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
    have hi' : i < 2 ^ (j + 2) := List.mem_range.mp hi
    obtain ⟨-, -, -, -, -, hxx, -, -⟩ := rrFacts hB₀ hj hi' hd hD
    have hsq : (j + 2) * (j + 2) ≤ (k + 4) ^ 2 * 2 ^ (k + 4) := by
      have h1 : (j + 2) * (j + 2) ≤ (k + 4) * (k + 4) := Nat.mul_le_mul (by omega) (by omega)
      have hk4 : (k + 4) ^ 2 = (k + 4) * (k + 4) := sq _
      have hk4' : (k + 4) ^ 2 ≤ (k + 4) ^ 2 * 2 ^ (k + 4) :=
        Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have h8 : ((j + 2) * (j + 2) * Ebd k (maxNormSq B₀) : ℕ) ≤ Qbd k (maxNormSq B₀) :=
      mul_Ebd_le_Qbd hN1 hsq
    have h9 : (((j + 2) * (j + 2) * Ebd k (maxNormSq B₀) : ℕ) : ℤ) ≤ (Qbd k (maxNormSq B₀) : ℤ) :=
      by exact_mod_cast h8
    push_cast at h9
    unfold rrOut
    linarith
  -- `post`
  wram_call (post_exec hw y₂ (F := y₂.regs frontier) (K := K) (Po := y₂.regs out) (Pz := Pz)
    (Pzv := Pzv) (P1 := P1) (X' := Qbd k (maxNormSq B₀)) (U := U)
    (by rw [k₂ beta (by decide) (by decide) (by decide), hbeta]) rfl rfl
    (by rw [hfr₂ cnt (by decide) (by decide), hcnt₁, hlenU])
    (by rw [k₂ pz (by decide) (by decide) (by decide), hpz])
    (by rw [k₂ pzv (by decide) (by decide) (by decide), hpzv])
    (by rw [k₂ p1 (by decide) (by decide) (by decide), hp1])
    (by rw [k₂ len (by decide) (by decide) (by decide), hlen])
    hU₂ ((hzA.mono_mem hm₂').mono (by omega)) ((hzvA.mono_mem hm₂').mono (by omega))
    ((h1A.mono_mem hm₂').mono (by omega))
    (fun u hu c => entry_lt_of_dot_le (hUQ u hu) hK c) hUQ hK (by omega)
    (hfit.of_le (by rw [hlenU]; omega)))
    with y₃ ⟨hres₃, hnres₃, hF₃, hF₃', hm₃, hr₃⟩
  refine ⟨by unfold time; rw [hlenU] at *; omega, hres₃, by rw [hnres₃, hlenU], by omega,
    by rw [hlenU] at hF₃'; omega, fun a ha => by rw [hm₃ a (by omega), hm₂' a ha],
    fun q hq hn => ?_⟩
  have hn' := hn
  simp only [allRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈⟩ := hn'
  rw [hr₃ q hq (by simp [postRegs]; tauto), k₂ q hq (by simp [bodyRegs]; tauto)
    (by simp [preRegs]; tauto)]

/-- `VRelevantW.exec` on renamed registers. -/
theorem exec_rename (S : CvppSpec) {r' w : ℕ} (g : Fin 300 → Fin r') (hg : g.Injective)
    (hw : 2 ≤ w) (x : Data r') {F K k j : ℕ}
    {B₀ : Fin k → Fin m → ℤ} (hB₀ : LinearIndependent ℤ B₀) (hj : j + 2 ≤ k)
    {Pb Pv PD Pd Pz Pzv P1 Pm1 : ℕ} {dI DI : ℤ}
    (hd : (dI : ℚ) = gsDet (toK (prefixZ (lllInt B₀) (j + 2)) : Fin (j + 2) → Fin m → ℚ) (j + 1))
    (hD : (DI : ℚ) = gsDet (toK (prefixZ (lllInt B₀) (j + 2)) : Fin (j + 2) → Fin m → ℚ)
      (j + 2))
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = F) (hpb : x.regs (g pb) = Pb) (hnn : x.regs (g nn) = j + 2)
    (hpv : x.regs (g pv) = Pv)
    (hnv : x.regs (g nv) = (voronoiLevels (lllInt B₀) (j + 1)).length) (hpD : x.regs (g pD) = PD)
    (hpd : x.regs (g pd) = Pd) (hpz : x.regs (g pz) = Pz) (hpzv : x.regs (g pzv) = Pzv)
    (hp1 : x.regs (g p1) = P1) (hpm1 : x.regs (g pm1) = Pm1) (hlen : x.regs (g len) = m)
    (hpow : x.regs (g pow2) = 2 ^ (j + 1))
    (hrows : ∀ i < j + 2, PVecAt w x.mem (Pb + i * m) (rowsOf (lllInt B₀) i) F)
    (hVA : VNListAt w x.mem Pv (voronoiLevels (lllInt B₀) (j + 1)) F)
    (hDA : IntAt w x.mem PD DI F) (hdA : IntAt w x.mem Pd dI F) (hzA : IntAt w x.mem Pz 0 F)
    (hzvA : PVecAt w x.mem Pzv (0 : Fin m → ℤ) F) (h1A : IntAt w x.mem P1 1 F)
    (hm1A : IntAt w x.mem Pm1 (-1) F)
    (hK : 2 * Qbd k (maxNormSq B₀) < 2 ^ K)
    (hfit : Fits w (F + alloc S m j (voronoiLevels (lllInt B₀) (j + 1)).length K)) :
    ∃ y, ExecWithin w ((program S).rename g) x y
        (time S m j (voronoiLevels (lllInt B₀) (j + 1)).length K) ∧
      VNListAt w y.mem (y.regs (g res))
        (vRelevantZ (prefixZ (lllInt B₀) (j + 2)) (voronoiLevels (lllInt B₀) (j + 1)) ++
          (vRelevantZ (prefixZ (lllInt B₀) (j + 2)) (voronoiLevels (lllInt B₀) (j + 1))).map
            Neg.neg) (y.regs (g frontier)) ∧
      y.regs (g nres) = 2 ^ (j + 2) + 2 ^ (j + 2) ∧
      F ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ F + alloc S m j (voronoiLevels (lllInt B₀) (j + 1)).length K ∧
      (∀ a < F, y.mem a = x.mem a) ∧
      (∀ q : Fin 300, 260 ≤ q.val → q ∉ allRegs → y.regs (g q) = x.regs (g q)) ∧
      ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec S hw (x.comap g) hB₀ hj hd hD hbeta hhalf hf hpb hnn hpv hnv
      hpD hpd hpz hpzv hp1 hpm1 hlen hpow hrows hVA hDA hdA hzA hzvA h1A hm1A hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, hframe⟩

end VRelevantW

end ShortestVectorLIP.WordRAM.MV13W
