import ShortestVectorLIP.WordRAM.IQS.RoundUpRankWParts

/-!
# [IQS18] on the word RAM, XII: `RoundUpRank`

The constructive regularity step `roundUpRank` ([IQS17] Algorithm 1, `ShrunkSubspace.roundUpRank`) on the word RAM, for
any codes `S₁ : TestSpec false` and `S₂ : TestSpec true` of its two rank tests: **`RoundUpRankW.spec S₁ S₂ :
RoundUpRankSpec`**. It proves no numbered lemma of the paper.

The program follows `roundUpRank_eq_forms` (`FormsFReg.lean`): for `d = 0` the output is the input family; otherwise,
with `q = p d²`, `r₁ = (r − 1) d + 1` and `K = (r₁ + 1) + (r d + 1)`,

* the table of the words `1, …, K` of the candidate codes at the frontier `F` (`AffFillW`), the rationals `0, …, K − 1`
  in slots of `9` cells after it (`RatSlotsW`), and the zero code vector `V₁` of `q` cells (`AffFillW`);
* line 5: data reduction on `V₁` with the test `S₁` (threshold `r₁`, candidates `inr 0, …, inr r₁`), from the frontier
  `V₁ + q` (`DataReduceW.codeCore_exec`); then the family `Y = iqsCodeFam c₁` of the values of the codes (`CodeFamW`)
  and the zero code vector `V₂` after it;
* line 8: data reduction on `V₂` with the test `S₂` on `Y` (threshold `r d`, candidates `inr 0, …, inr (r d)`); then
  the output family `iqsCodeFam c₂`.

The coefficients `Y` of line 8 are natural numbers at most `r₁`, so `S₂` runs with the bit bound `l₂ = size r₁`.

## Cost

`time S₁ S₂ p m n d r h` is the sum of the parts, the cells allocated (`10 K + 2 q + 2 famAlloc p d d + 9`), one
more run of each test (the scratch of the tests lies above the vectors) and the word bound `fitW d r` of the tests; the
closed form is `RoundUpRankW.time_le`.

## The word size of the tests

The contract `TestSpec` assumes `Fits w (2 ^ (l + size (2 d r' + 1 + r')) + 1)` for a test with bit bound `l` and
threshold `r'`. For line 5 (`l = 0`, `r' = r₁`) this is at most `2 (2 d r₁ + 1 + r₁) + 1`, and for line 8
(`l = l₂ = size r₁`, `r' = r d`) at most `4 r₁ (2 d · r d + 1 + r d) + 1`, by `2 ^ size N ≤ 2 N` for `N > 0`
(`two_pow_size_le_two_mul`). The term `fitW d r` of `time` bounds both (`fit1_le`, `fit2_le`), so both hypotheses follow
from `Fits w (F + time …)`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace RoundUpRankW

open SelMatW (famAlloc famTime famAlloc_mono famTime_mono)

/-! ### Registers -/

/-- `AffFillW` bank: the base. -/
abbrev bfA : Fin 384 := 0
/-- `AffFillW` bank: the count. -/
abbrev bfK : Fin 384 := 1
/-- `AffFillW` bank: the first word. -/
abbrev bfV : Fin 384 := 2
/-- `AffFillW` bank: the step. -/
abbrev bfS : Fin 384 := 3
/-- `RatSlotsW` bank: the base. -/
abbrev bsA : Fin 384 := 10
/-- `RatSlotsW` bank: the count. -/
abbrev bsK : Fin 384 := 11
/-- `RatSlotsW` bank: the radix. -/
abbrev bsBeta : Fin 384 := 12
/-- `CodeFamW` bank: the frontier. -/
abbrev bcFr : Fin 384 := 0
/-- `CodeFamW` bank: the family. -/
abbrev bcRes : Fin 384 := 1
/-- `CodeFamW` bank: the rows `d`. -/
abbrev bcNr : Fin 384 := 4
/-- `CodeFamW` bank: the columns `d`. -/
abbrev bcNc : Fin 384 := 5
/-- `CodeFamW` bank: the length `p`. -/
abbrev bcNp : Fin 384 := 15
/-- `CodeFamW` bank: the code vector. -/
abbrev bcV : Fin 384 := 23
/-- `CodeFamW` bank: the slots. -/
abbrev bcA : Fin 384 := 25
/-- Core bank: the vector. -/
abbrev bdV : Fin 384 := 320
/-- Core bank: its length. -/
abbrev bdQ : Fin 384 := 321
/-- Core bank: the table of the candidate words. -/
abbrev bdT : Fin 384 := 322
/-- Core bank: the number of candidates. -/
abbrev bdN : Fin 384 := 323
/-- Core bank: the frontier of the tests. -/
abbrev bdFr : Fin 384 := 324
/-- Test bank: the family `B`. -/
abbrev btPb : Fin 384 := 304
/-- Test bank: `d`. -/
abbrev btD : Fin 384 := 305
/-- Test bank: the threshold. -/
abbrev btR : Fin 384 := 306
/-- Test bank: the coefficients. -/
abbrev btPy : Fin 384 := 307
/-- Test bank: the code vector. -/
abbrev btPc : Fin 384 := 308
/-- Test bank: the radix. -/
abbrev btBeta : Fin 384 := 309
/-- Test bank: half the word size. -/
abbrev btHalf : Fin 384 := 310
/-- Constant zero. -/
abbrev uZero : Fin 384 := 352
/-- Constant one. -/
abbrev uOne : Fin 384 := 353
/-- `p`. -/
abbrev uP : Fin 384 := 354
/-- `q = p d²`. -/
abbrev uQ : Fin 384 := 355
/-- `r₁ = (r − 1) d + 1`. -/
abbrev uR1 : Fin 384 := 356
/-- `r₁ + 1`. -/
abbrev uN1 : Fin 384 := 357
/-- `r d`. -/
abbrev uR2 : Fin 384 := 358
/-- `r d + 1`. -/
abbrev uN2 : Fin 384 := 359
/-- `K = (r₁ + 1) + (r d + 1)`. -/
abbrev uNs : Fin 384 := 360
/-- The table of the candidate words. -/
abbrev uT : Fin 384 := 361
/-- The slots. -/
abbrev uA : Fin 384 := 362
/-- The code vector of line 5. -/
abbrev uV1 : Fin 384 := 363
/-- The frontier of the tests of line 5. -/
abbrev uFr1 : Fin 384 := 364
/-- The coefficients `Y` of line 8. -/
abbrev uY : Fin 384 := 365
/-- The code vector of line 8. -/
abbrev uV2 : Fin 384 := 366
/-- The frontier of the tests of line 8. -/
abbrev uFr2 : Fin 384 := 367
/-- Constant nine. -/
abbrev uNine : Fin 384 := 376
/-- Scratch. -/
abbrev uTmp : Fin 384 := 377

/-- The bank of `AffFillW`. -/
theorem h8 : 8 ≤ 384 := by norm_num
/-- The bank of `RatSlotsW`. -/
theorem h24 : 24 ≤ 384 := by norm_num
/-- The bank of `CodeFamW`. -/
theorem h40 : 40 ≤ 384 := by norm_num
/-- The bank of the core. -/
theorem h352 : 352 ≤ 384 := by norm_num

/-! ### Sizes -/

/-- The threshold of line 5: `r₁ = (r − 1) d + 1`. -/
def r1 (d r : ℕ) : ℕ := (r - 1) * d + 1

/-- The number of table words and slots: `K = (r₁ + 1) + (r d + 1)`. -/
def nS (d r : ℕ) : ℕ := r1 d r + 1 + (r * d + 1)

/-- The bit bound of the coefficients of line 8: `size r₁`. -/
def l2 (d r : ℕ) : ℕ := Nat.size (r1 d r)

/-- The cost of a test of line 5. -/
def T1 (S₁ : TestSpec false) (p m n d r h : ℕ) : ℕ := S₁.time p m n d (r1 d r) h 0

/-- The cost of a test of line 8. -/
def T2 (S₂ : TestSpec true) (p m n d r h : ℕ) : ℕ := S₂.time p m n d (r * d) h (l2 d r)

theorem r1_mono {d d' r r' : ℕ} (hd : d ≤ d') (hr : r ≤ r') : r1 d r ≤ r1 d' r' := by
  unfold r1
  have := Nat.mul_le_mul (Nat.sub_le_sub_right hr 1) hd
  omega

theorem nS_mono {d d' r r' : ℕ} (hd : d ≤ d') (hr : r ≤ r') : nS d r ≤ nS d' r' := by
  unfold nS
  have := r1_mono hd hr
  have := Nat.mul_le_mul hr hd
  omega

theorem l2_mono {d d' r r' : ℕ} (hd : d ≤ d') (hr : r ≤ r') : l2 d r ≤ l2 d' r' :=
  Nat.size_le_size (r1_mono hd hr)

/-- The coefficients of line 8 are at most `r₁ < 2 ^ l₂`. -/
theorem r1_lt_two_pow_l2 (d r : ℕ) : r1 d r < 2 ^ l2 d r := Nat.lt_size_self _

/-- `2 ^ size N ≤ 2 N` for `N > 0`. -/
theorem two_pow_size_le_two_mul {N : ℕ} (hN : 0 < N) : 2 ^ Nat.size N ≤ 2 * N := by
  have hs : 0 < Nat.size N := Nat.size_pos.2 hN
  have h1 : 2 ^ (Nat.size N - 1) ≤ N := Nat.lt_size.1 (by omega)
  calc 2 ^ Nat.size N = 2 * 2 ^ (Nat.size N - 1) := by
        rw [← pow_succ']
        congr 1
        omega
    _ ≤ 2 * N := Nat.mul_le_mul_left 2 h1

/-- **The word bound of the rank tests**: it bounds the word sizes `2 ^ size (2 d r₁ + 1 + r₁) + 1` of the tests of
line 5 (bit bound `0`, threshold `r₁`) and `2 ^ (size r₁ + size (2 d · r d + 1 + r d)) + 1` of the tests of line 8
(bit bound `l₂ = size r₁`, threshold `r d`) (`fit1_le`, `fit2_le`). -/
def fitW (d r : ℕ) : ℕ := 4 * r1 d r * (r * d * (2 * d) + 1 + r * d) + 2 * (r1 d r * (2 * d) + 1 + r1 d r) + 2

/-- `fitW` is monotone. -/
theorem fitW_mono {d d' r r' : ℕ} (hd : d ≤ d') (hr : r ≤ r') : fitW d r ≤ fitW d' r' := by
  unfold fitW
  have h1 := r1_mono hd hr
  have h2 : r * d ≤ r' * d' := Nat.mul_le_mul hr hd
  have h3 : r * d * (2 * d) ≤ r' * d' * (2 * d') := Nat.mul_le_mul h2 (Nat.mul_le_mul_left 2 hd)
  have h4 : r1 d r * (2 * d) ≤ r1 d' r' * (2 * d') := Nat.mul_le_mul h1 (Nat.mul_le_mul_left 2 hd)
  have h5 : 4 * r1 d r * (r * d * (2 * d) + 1 + r * d) ≤ 4 * r1 d' r' * (r' * d' * (2 * d') + 1 + r' * d') :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) (by omega)
  omega

/-- The word size of the tests of line 5 is at most `fitW d r`. -/
theorem fit1_le (d r : ℕ) : 2 ^ (0 + Nat.size (r1 d r * (2 * d) + 1 + r1 d r)) + 1 ≤ fitW d r := by
  have h := two_pow_size_le_two_mul (N := r1 d r * (2 * d) + 1 + r1 d r) (by omega)
  rw [Nat.zero_add]
  unfold fitW
  omega

/-- The word size of the tests of line 8 is at most `fitW d r`. -/
theorem fit2_le (d r : ℕ) : 2 ^ (l2 d r + Nat.size (r * d * (2 * d) + 1 + r * d)) + 1 ≤ fitW d r := by
  have h1 := two_pow_size_le_two_mul (N := r1 d r) (by unfold r1; omega)
  have h2 := two_pow_size_le_two_mul (N := r * d * (2 * d) + 1 + r * d) (by omega)
  have h3 : 2 ^ (l2 d r + Nat.size (r * d * (2 * d) + 1 + r * d)) ≤
      4 * r1 d r * (r * d * (2 * d) + 1 + r * d) := by
    calc 2 ^ (l2 d r + Nat.size (r * d * (2 * d) + 1 + r * d))
        = 2 ^ Nat.size (r1 d r) * 2 ^ Nat.size (r * d * (2 * d) + 1 + r * d) := by rw [l2, pow_add]
      _ ≤ (2 * r1 d r) * (2 * (r * d * (2 * d) + 1 + r * d)) := Nat.mul_le_mul h1 h2
      _ = 4 * r1 d r * (r * d * (2 * d) + 1 + r * d) := by ring
  unfold fitW
  omega

/-! ### The program -/

/-- The sizes: `p` (from the header of `B`), `q`, `r₁`, `r₁ + 1`, `r d`, `r d + 1`, `K`, and the frontier. -/
def setupCode : Code .standard 384 := ram[
  uP ← *ruPb; uQ ← ruD * ruD; uQ ← uP * uQ;
  uR1 ← ruR - uOne; uR1 ← uR1 * ruD; uR1 ← uR1 + uOne; uN1 ← uR1 + uOne;
  uR2 ← ruR * ruD; uN2 ← uR2 + uOne; uNs ← uN1 + uN2; uT ← ruFrontier ]

/-- The table of the candidate words, the slots of the rationals and the zero code vector of line 5. -/
def phaseA : Code .standard 384 := ram[
  bfA ← uT; bfK ← uNs; bfV ← uOne; bfS ← uOne;
  ⟪AffFillW.program.rename (natBank h8)⟫;
  uA ← uT + uNs; bsA ← uA; bsK ← uNs; bsBeta ← ruBeta;
  ⟪RatSlotsW.program.rename (natBank h24)⟫;
  uNine ← #9; uTmp ← uNine * uNs; uV1 ← uA + uTmp;
  bfA ← uV1; bfK ← uQ; bfV ← uZero; bfS ← uZero;
  ⟪AffFillW.program.rename (natBank h8)⟫;
  uFr1 ← uV1 + uQ ]

/-- Line 5, the coefficients `Y` of line 8 and the zero code vector of line 8. -/
def phaseB (S₁ : TestSpec false) : Code .standard 384 := ram[
  bdV ← uV1; bdQ ← uQ; bdT ← uT; bdN ← uN1; bdFr ← uFr1;
  btPb ← ruPb; btD ← ruD; btR ← uR1; btPy ← ruPx; btPc ← uV1; btBeta ← ruBeta; btHalf ← ruHalf;
  ⟪(DataReduceW.core S₁.program).rename (natBank h352)⟫;
  bcFr ← uFr1; bcNp ← uP; bcNr ← ruD; bcNc ← ruD; bcV ← uV1; bcA ← uA;
  ⟪CodeFamW.program.rename (natBank h40)⟫;
  uY ← bcRes; uV2 ← bcFr;
  bfA ← uV2; bfK ← uQ; bfV ← uZero; bfS ← uZero;
  ⟪AffFillW.program.rename (natBank h8)⟫;
  uFr2 ← uV2 + uQ ]

/-- Line 8 and the output family. -/
def phaseC (S₂ : TestSpec true) : Code .standard 384 := ram[
  bdV ← uV2; bdQ ← uQ; bdT ← uT; bdN ← uN2; bdFr ← uFr2;
  btPb ← ruPb; btD ← ruD; btR ← uR2; btPy ← uY; btPc ← uV2; btBeta ← ruBeta; btHalf ← ruHalf;
  ⟪(DataReduceW.core S₂.program).rename (natBank h352)⟫;
  bcFr ← uFr2; bcNp ← uP; bcNr ← ruD; bcNc ← ruD; bcV ← uV2; bcA ← uA;
  ⟪CodeFamW.program.rename (natBank h40)⟫;
  ruRes ← bcRes; ruFrontier ← bcFr ]

/-- **`RoundUpRank` on the word RAM**, for the codes `S₁`, `S₂` of the two rank tests. -/
def program (S₁ : TestSpec false) (S₂ : TestSpec true) : Code .standard 384 := ram[
  uZero ← #0; uOne ← #1;
  if ruD = uZero then [ ruRes ← ruPx ] else [ ⟪setupCode⟫; ⟪phaseA⟫; ⟪phaseB S₁⟫; ⟪phaseC S₂⟫ ] ]

/-! ### The setup -/

/-- The registers written by the setup. -/
def setupRegs : List (Fin 384) := [uP, uQ, uR1, uN1, uR2, uN2, uNs, uT]

set_option maxHeartbeats 1000000 in
/-- **The setup.** -/
theorem setup_exec {w : ℕ} (x : Data 384) {p d r F PB T : ℕ} (hd : 0 < d) (hpb : x.regs ruPb = PB)
    (hdr : x.regs ruD = d) (hrr : x.regs ruR = r) (hf : x.regs ruFrontier = F) (hone : x.regs uOne = 1)
    (hp : x.mem PB = p) (hT : d * d + p * (d * d) + nS d r ≤ T) (hfit : Fits w (F + T)) :
    ∃ y, ExecWithin w setupCode x y 11 ∧ y.regs uP = p ∧ y.regs uQ = p * (d * d) ∧ y.regs uR1 = r1 d r ∧
      y.regs uN1 = r1 d r + 1 ∧ y.regs uR2 = r * d ∧ y.regs uN2 = r * d + 1 ∧ y.regs uNs = nS d r ∧
      y.regs uT = F ∧ y.mem = x.mem ∧ ∀ j : Fin 384, j ∉ setupRegs → y.regs j = x.regs j := by
  have hpq : p ≤ p * (d * d) := Nat.le_mul_of_pos_right p (Nat.mul_pos hd hd)
  have hr1 : (r - 1) * d + 1 = r1 d r := rfl
  have hrd : r ≤ r * d := Nat.le_mul_of_pos_right r hd
  have hns : r1 d r + 1 + (r * d + 1) = nS d r := rfl
  have hr1le : (r - 1) * d ≤ r * d := Nat.mul_le_mul_right d (Nat.sub_le r 1)
  have hf₁ : Fits w p := hfit.of_le (by omega)
  have hf₂ : Fits w (d * d) := hfit.of_le (by omega)
  have hf₃ : Fits w (p * (d * d)) := hfit.of_le (by omega)
  have hf₄ : Fits w (r - 1) := hfit.of_le (by unfold nS r1 at hT; omega)
  have hf₅ : Fits w ((r - 1) * d) := hfit.of_le (by unfold nS r1 at hT; omega)
  have hf₆ : Fits w ((r - 1) * d + 1) := hfit.of_le (by unfold nS r1 at hT; omega)
  have hf₇ : Fits w ((r - 1) * d + 1 + 1) := hfit.of_le (by unfold nS r1 at hT; omega)
  have hf₈ : Fits w (r * d) := hfit.of_le (by unfold nS r1 at hT; omega)
  have hf₉ : Fits w (r * d + 1) := hfit.of_le (by unfold nS r1 at hT; omega)
  have hf₁₀ : Fits w ((r - 1) * d + 1 + 1 + (r * d + 1)) := hfit.of_le (by unfold nS r1 at hT; omega)
  have hfF : Fits w F := hfit.of_le (by omega)
  unfold setupCode
  wram_exec [hpb, hp, hdr, hrr, hone, hf]
  refine ⟨by wram_simp, by wram_simp, by wram_simp; rfl, by wram_simp; rfl, by wram_simp, by wram_simp,
    by wram_simp; rfl, by wram_simp, by wram_simp, fun j hj => ?_⟩
  simp only [setupRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := hj
  wram_simp

/-! ### The table, the slots and the first code vector -/

/-- The registers written by `phaseA` (besides the banks below `352`). -/
def regsA : List (Fin 384) := [uA, uNine, uTmp, uV1, uFr1]

set_option maxHeartbeats 4000000 in
/-- **The table of the candidate words, the slots of the rationals and the zero code vector of line 5**, from the
frontier `F`: the words `1, …, K` at `F`, the rationals `0, …, K − 1` at `A = F + K` (stride `9`), and `q` zeros at
`V₁ = A + 9 K`. -/
theorem phaseA_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 384) {F K q : ℕ} (hT : x.regs uT = F) (hNs : x.regs uNs = K)
    (hOne : x.regs uOne = 1) (hZero : x.regs uZero = 0) (hQ : x.regs uQ = q) (hB : x.regs ruBeta = radix w)
    (hfit : Fits w (F + 10 * K + 9 + q)) :
    ∃ y, ExecWithin w phaseA x y (AffFillW.time K + RatSlotsW.time K + AffFillW.time q + 16) ∧
      y.regs uA = F + K ∧ y.regs uV1 = F + K + 9 * K ∧ y.regs uFr1 = F + K + 9 * K + q ∧
      (∀ k < K, y.mem (F + k) = k + 1) ∧
      (∀ v < K, RatAt w y.mem (F + K + 9 * v) (v : ℚ) (F + K + 9 * K)) ∧
      (∀ j < q, y.mem (F + K + 9 * K + j) = 0) ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 384, 352 ≤ j.val → j ∉ regsA → y.regs j = x.regs j := by
  have h9 : Fits w 9 := hfit.of_le (by omega)
  have hfFK : Fits w (F + K) := hfit.of_le (by omega)
  have hf9K : Fits w (9 * K) := hfit.of_le (by omega)
  have hfV : Fits w (F + K + 9 * K) := hfit.of_le (by omega)
  have hfFr : Fits w (F + K + 9 * K + q) := hfit.of_le (by omega)
  unfold phaseA
  wram_exec [hT, hNs, hOne]
  refine WP.name fun x₁ hx₁ => ?_
  have a₁ : x₁.regs bfA = F := by subst hx₁; wram_simp [hT]
  have a₂ : x₁.regs bfK = K := by subst hx₁; wram_simp [hNs]
  have a₃ : x₁.regs bfV = 1 := by subst hx₁; wram_simp [hOne]
  have a₄ : x₁.regs bfS = 1 := by subst hx₁; wram_simp [hOne]
  have k₁ : ∀ j : Fin 384, 8 ≤ j.val → x₁.regs j = x.regs j := fun j hj => by
    have n₁ : j ≠ bfA := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ bfK := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ bfV := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ bfS := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (AffFillW.exec hw (x₁.comap (natBank h8)) (A := F) (K := K) (a := 1) (b := 1) a₁ a₂ a₃ a₄
    (hfit.of_le (by omega))) renamed (natBank_injective _) with y₁ ⟨⟨htab₁, hrest₁⟩, hout₁⟩
  have k₁' : ∀ j : Fin 384, 8 ≤ j.val → y₁.regs j = x.regs j := fun j hj => by
    rw [hout₁ j (natBank_ne _ hj), k₁ j hj]
  have y₁T : y₁.regs uT = F := by rw [k₁' uT (by decide), hT]
  have y₁Ns : y₁.regs uNs = K := by rw [k₁' uNs (by decide), hNs]
  have y₁B : y₁.regs ruBeta = radix w := by rw [k₁' ruBeta (by decide), hB]
  wram_exec [y₁T, y₁Ns, y₁B]
  refine WP.name fun x₂ hx₂ => ?_
  have b₁ : x₂.regs bsA = F + K := by subst hx₂; wram_simp [y₁T, y₁Ns]
  have b₂ : x₂.regs bsK = K := by subst hx₂; wram_simp [y₁Ns]
  have b₃ : x₂.regs bsBeta = radix w := by subst hx₂; wram_simp [y₁B]
  have x₂A : x₂.regs uA = F + K := by subst hx₂; wram_simp [y₁T, y₁Ns]
  have k₂ : ∀ j : Fin 384, 24 ≤ j.val → j ≠ uA → x₂.regs j = y₁.regs j := fun j hj hja => by
    have n₁ : j ≠ bsA := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ bsK := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ bsBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₂; wram_simp
  have hm₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (RatSlotsW.exec hw (x₂.comap (natBank h24)) (A := F + K) (K := K) b₁ b₂ b₃
    (hfit.of_le (by omega))) renamed (natBank_injective _) with y₂ ⟨⟨hslots₂, hlow₂⟩, hout₂⟩
  have k₂' : ∀ j : Fin 384, 24 ≤ j.val → j ≠ uA → y₂.regs j = x.regs j := fun j hj hja => by
    rw [hout₂ j (natBank_ne _ hj), k₂ j hj hja, k₁' j (by omega)]
  have y₂A : y₂.regs uA = F + K := by rw [hout₂ uA (natBank_ne _ (by decide)), x₂A]
  have y₂Ns : y₂.regs uNs = K := by rw [k₂' uNs (by decide) (by decide), hNs]
  have y₂Q : y₂.regs uQ = q := by rw [k₂' uQ (by decide) (by decide), hQ]
  have y₂Z : y₂.regs uZero = 0 := by rw [k₂' uZero (by decide) (by decide), hZero]
  wram_exec [y₂A, y₂Ns, y₂Q, y₂Z]
  refine WP.name fun x₃ hx₃ => ?_
  have c₁ : x₃.regs bfA = F + K + 9 * K := by subst hx₃; wram_simp [y₂A, y₂Ns]
  have c₂ : x₃.regs bfK = q := by subst hx₃; wram_simp [y₂Q]
  have c₃ : x₃.regs bfV = 0 := by subst hx₃; wram_simp [y₂Z]
  have c₄ : x₃.regs bfS = 0 := by subst hx₃; wram_simp [y₂Z]
  have x₃V : x₃.regs uV1 = F + K + 9 * K := by subst hx₃; wram_simp [y₂A, y₂Ns]
  have x₃Q : x₃.regs uQ = q := by subst hx₃; wram_simp [y₂Q]
  have x₃A : x₃.regs uA = F + K := by subst hx₃; wram_simp [y₂A]
  have k₃ : ∀ j : Fin 384, 8 ≤ j.val → j ≠ uNine → j ≠ uTmp → j ≠ uV1 → x₃.regs j = y₂.regs j :=
    fun j hj n₅ n₆ n₇ => by
      have n₁ : j ≠ bfA := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₂ : j ≠ bfK := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₃ : j ≠ bfV := fun e => by rw [e] at hj; exact absurd hj (by decide)
      have n₄ : j ≠ bfS := fun e => by rw [e] at hj; exact absurd hj (by decide)
      subst hx₃; wram_simp
  have hm₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (AffFillW.exec hw (x₃.comap (natBank h8)) (A := F + K + 9 * K) (K := q) (a := 0) (b := 0) c₁ c₂ c₃ c₄
    (hfit.of_le (by omega))) renamed (natBank_injective _) with y₃ ⟨⟨hz₃, hrest₃⟩, hout₃⟩
  have y₃V : y₃.regs uV1 = F + K + 9 * K := by rw [hout₃ uV1 (natBank_ne _ (by decide)), x₃V]
  have y₃Q : y₃.regs uQ = q := by rw [hout₃ uQ (natBank_ne _ (by decide)), x₃Q]
  have y₃A : y₃.regs uA = F + K := by rw [hout₃ uA (natBank_ne _ (by decide)), x₃A]
  have hrest : ∀ c, ¬(F + K + 9 * K ≤ c ∧ c < F + K + 9 * K + q) → y₃.mem c = y₂.mem c := fun c hc => by
    rw [← hm₃]; exact hrest₃ c hc
  have hlow : ∀ c < F + K, y₂.mem c = y₁.mem c := fun c hc => by rw [← hm₂]; exact hlow₂ c hc
  wram_exec [y₃V, y₃Q]
  refine ⟨by wram_simp [y₃A], by wram_simp [y₃V], by wram_simp, fun k hk => ?_, fun v hv => ?_, fun j hj => ?_,
    fun a ha => ?_, fun j hj hn => ?_⟩
  · wram_simp
    rw [hrest _ (by omega), hlow _ (by omega)]
    exact (htab₁ k hk).trans (by ring)
  · wram_simp
    exact RatAt.mono_mem (hslots₂ v hv) fun c hc => hrest c (by omega)
  · wram_simp
    exact (hz₃ j hj).trans (by ring)
  · wram_simp
    rw [hrest _ (by omega), hlow _ (by omega), ← hm₁]
    exact hrest₁ a (by omega)
  · have hn' := hn
    simp only [regsA, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hn'
    wram_simp
    rw [hout₃ j (natBank_ne _ (by omega)), k₃ j (by omega) n₂ n₃ n₄, k₂' j (by omega) n₁]

/-! ### Line 5 -/

/-- The registers written by `phaseB` (besides the banks below `352`). -/
def regsB : List (Fin 384) := [uY, uV2, uFr2]

set_option maxHeartbeats 8000000 in
/-- **Line 5, the coefficients of line 8 and the zero code vector of line 8**: data reduction on the zero code vector
`V₁` with the test `S₁` (threshold `r₁`), from the frontier `Fr₁ = V₁ + q`; then the family `Y = iqsCodeFam c₁` at
`Fr₁` and `q` zeros at the frontier `V₂` after it. -/
theorem phaseB_exec (S₁ : TestSpec false) {w : ℕ} (hw : 2 ≤ w) (x : Data 384)
    {p m n d r h F PB PX K A V₁ Fr₁ : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hd : 0 < d)
    (hpb : x.regs ruPb = PB) (hdr : x.regs ruD = d) (hpx : x.regs ruPx = PX) (hbeta : x.regs ruBeta = radix w)
    (hhalf : x.regs ruHalf = w / 2) (hP : x.regs uP = p) (hQ : x.regs uQ = p * (d * d)) (hT : x.regs uT = F)
    (hR1 : x.regs uR1 = r1 d r) (hN1 : x.regs uN1 = r1 d r + 1) (hA : x.regs uA = A) (hV1 : x.regs uV1 = V₁)
    (hFr1 : x.regs uFr1 = Fr₁) (hZero : x.regs uZero = 0)
    (hK1 : r1 d r + 1 ≤ K) (hFA : F + K ≤ A) (hAV : A + 9 * K = V₁) (hVF : V₁ + p * (d * d) = Fr₁)
    (htab : ∀ k < K, x.mem (F + k) = k + 1) (hslots : ∀ v < K, RatAt w x.mem (A + 9 * v) (v : ℚ) V₁)
    (hzero : ∀ j < p * (d * d), x.mem (V₁ + j) = 0)
    (hB : RatFamAt w x.mem PB B F) (hX : RatFamAt w x.mem PX X F) (hBs : IqsFracBound B h)
    (hXs : IqsFracBound X h) (hL : Fits w (2 ^ (0 + Nat.size (r1 d r * (2 * d) + 1 + r1 d r)) + 1))
    (hfit : Fits w (Fr₁ + T1 S₁ p m n d r h + famAlloc p d d + p * (d * d))) :
    ∃ y, ExecWithin w (phaseB S₁) x y (DataReduceW.time (p * (d * d)) (r1 d r + 1) (T1 S₁ p m n d r h) +
        CodeFamW.time p d + AffFillW.time (p * (d * d)) + 25) ∧
      Fr₁ ≤ y.regs uV2 ∧ y.regs uV2 ≤ Fr₁ + famAlloc p d d ∧ y.regs uFr2 = y.regs uV2 + p * (d * d) ∧
      RatFamAt w y.mem (y.regs uY) (iqsCodeFam (dataReduce (iqsTestAt false B d (r1 d r) X)
        (iqsRatCodes (p * (d * d)) (r1 d r + 1)) Sum.inl)) (y.regs uV2) ∧
      (∀ j < p * (d * d), y.mem (y.regs uV2 + j) = 0) ∧ (∀ a < V₁, y.mem a = x.mem a) ∧
      ∀ j : Fin 384, 352 ≤ j.val → j ∉ regsB → y.regs j = x.regs j := by
  have hFV : F ≤ V₁ := by omega
  unfold phaseB
  wram_exec [hV1, hQ, hT, hN1, hFr1, hpb, hdr, hR1, hpx, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs bdV = V₁ := by subst hx₁; wram_simp [hV1]
  have e₂ : x₁.regs bdQ = p * (d * d) := by subst hx₁; wram_simp [hQ]
  have e₃ : x₁.regs bdT = F := by subst hx₁; wram_simp [hT]
  have e₄ : x₁.regs bdN = r1 d r + 1 := by subst hx₁; wram_simp [hN1]
  have e₅ : x₁.regs bdFr = Fr₁ := by subst hx₁; wram_simp [hFr1]
  have e₆ : x₁.regs btBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₇ : x₁.regs btHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₈ : x₁.regs btPb = PB := by subst hx₁; wram_simp [hpb]
  have e₉ : x₁.regs btD = d := by subst hx₁; wram_simp [hdr]
  have e₁₀ : x₁.regs btR = r1 d r := by subst hx₁; wram_simp [hR1]
  have e₁₁ : x₁.regs btPy = PX := by subst hx₁; wram_simp [hpx]
  have e₁₂ : x₁.regs btPc = V₁ := by subst hx₁; wram_simp [hV1]
  have k₁ : ∀ j : Fin 384, 352 ≤ j.val → x₁.regs j = x.regs j := fun j hj => by
    have n₁ : j ≠ bdV := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ bdQ := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ bdT := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ bdN := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ bdFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ btPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₇ : j ≠ btD := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₈ : j ≠ btR := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₉ : j ≠ btPy := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₁₀ : j ≠ btPc := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₁₁ : j ≠ btBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₁₂ : j ≠ btHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (DataReduceW.codeCore_exec S₁ hw (x₁.comap (natBank h352)) (p := p) (m := m) (n := n) (d := d)
    (r := r1 d r) (h := h) (l := 0) (PB := PB) (PY := PX) (V := V₁) (T := F) (Fr := Fr₁) (B := B) (Y := X) hd
    e₁ e₂ e₃ e₄ e₅ (by omega) (by omega) hL (hfit.of_le (by unfold T1; omega))
    (fun j hj => by show x₁.mem (V₁ + j) = 0; rw [hm₁]; exact hzero j hj)
    (fun k hk => by show x₁.mem (F + k) = k + 1; rw [hm₁]; exact htab k (by omega))
    e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂
    (by show RatFamAt w x₁.mem PB B V₁; rw [hm₁]; exact hB.mono hFV)
    (by show RatFamAt w x₁.mem PX X V₁; rw [hm₁]; exact hX.mono hFV) hBs hXs)
    renamed (natBank_injective _) with y₁ ⟨⟨hcode₁, hmem₁, -, -⟩, hout₁⟩
  have hm₁' : ∀ b < V₁, y₁.mem b = x.mem b := fun b hb => by
    rw [show y₁.mem b = x₁.mem b from hmem₁ b (by omega) (by omega), hm₁]
  have k₁' : ∀ j : Fin 384, 352 ≤ j.val → y₁.regs j = x.regs j := fun j hj => by
    rw [hout₁ j (natBank_ne _ hj), k₁ j hj]
  have y₁Fr1 : y₁.regs uFr1 = Fr₁ := by rw [k₁' uFr1 (by decide), hFr1]
  have y₁P : y₁.regs uP = p := by rw [k₁' uP (by decide), hP]
  have y₁D : y₁.regs ruD = d := by rw [k₁' ruD (by decide), hdr]
  have y₁V1 : y₁.regs uV1 = V₁ := by rw [k₁' uV1 (by decide), hV1]
  have y₁A : y₁.regs uA = A := by rw [k₁' uA (by decide), hA]
  wram_exec [y₁Fr1, y₁P, y₁D, y₁V1, y₁A]
  refine WP.name fun x₂ hx₂ => ?_
  have f₁ : x₂.regs bcFr = Fr₁ := by subst hx₂; wram_simp [y₁Fr1]
  have f₂ : x₂.regs bcNp = p := by subst hx₂; wram_simp [y₁P]
  have f₃ : x₂.regs bcNr = d := by subst hx₂; wram_simp [y₁D]
  have f₄ : x₂.regs bcNc = d := by subst hx₂; wram_simp [y₁D]
  have f₅ : x₂.regs bcV = V₁ := by subst hx₂; wram_simp [y₁V1]
  have f₆ : x₂.regs bcA = A := by subst hx₂; wram_simp [y₁A]
  have k₂ : ∀ j : Fin 384, 352 ≤ j.val → x₂.regs j = y₁.regs j := fun j hj => by
    have n₁ : j ≠ bcFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ bcNp := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ bcNr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ bcNc := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ bcV := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ bcA := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₂; wram_simp
  have hm₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hok₁ : IqsCodesOK (r1 d r + 1) (dataReduce (iqsTestAt false B d (r1 d r) X)
      (iqsRatCodes (p * (d * d)) (r1 d r + 1)) Sum.inl) := iqsCodesOK_dataReduce _
  have hcode : CodeVecAt x₂.mem V₁ (dataReduce (iqsTestAt false B d (r1 d r) X)
      (iqsRatCodes (p * (d * d)) (r1 d r + 1)) Sum.inl) Fr₁ := by rw [hm₂]; exact hcode₁
  have hslots₂ : ∀ v < K, RatAt w x₂.mem (A + 9 * v) (v : ℚ) Fr₁ := fun v hv => by
    rw [hm₂]; exact (RatAt.mono_mem (hslots v hv) fun b hb => hm₁' b hb).mono (by omega)
  wram_call (CodeFamW.exec (x₂.comap (natBank h40)) (F := Fr₁) (p := p) (d := d) (V := V₁) (A := A) (K := K)
    (N := r1 d r + 1) f₁ f₂ f₃ f₄ f₅ f₆ hcode hok₁ hK1 (by omega) hslots₂ (by omega)
    (hfit.of_le (by omega))) renamed (natBank_injective _) with y₂ ⟨⟨hfam₂, hlo₂, hhi₂, hmem₂⟩, hout₂⟩
  obtain ⟨PY, hPY⟩ : ∃ v, y₂.regs bcRes = v := ⟨_, rfl⟩
  obtain ⟨V₂, hV₂⟩ : ∃ v, y₂.regs bcFr = v := ⟨_, rfl⟩
  have hfam : RatFamAt w y₂.mem PY (iqsCodeFam (dataReduce (iqsTestAt false B d (r1 d r) X)
      (iqsRatCodes (p * (d * d)) (r1 d r + 1)) Sum.inl)) V₂ := by rw [← hPY, ← hV₂]; exact hfam₂
  have hlo : Fr₁ ≤ V₂ := by rw [← hV₂]; exact hlo₂
  have hhi : V₂ ≤ Fr₁ + famAlloc p d d := by rw [← hV₂]; exact hhi₂
  have hm₂' : ∀ a < Fr₁, y₂.mem a = y₁.mem a := fun a ha => by rw [← hm₂]; exact hmem₂ a ha
  have k₂' : ∀ j : Fin 384, 352 ≤ j.val → y₂.regs j = x.regs j := fun j hj => by
    rw [hout₂ j (natBank_ne _ (by omega)), k₂ j hj, k₁' j hj]
  have y₂Q : y₂.regs uQ = p * (d * d) := by rw [k₂' uQ (by decide), hQ]
  have y₂Z : y₂.regs uZero = 0 := by rw [k₂' uZero (by decide), hZero]
  have hfV₂ : Fits w V₂ := hfit.of_le (by omega)
  have hfV₂q : Fits w (V₂ + p * (d * d)) := hfit.of_le (by omega)
  wram_exec [hPY, hV₂, y₂Q, y₂Z]
  refine WP.name fun x₃ hx₃ => ?_
  have g₁ : x₃.regs bfA = V₂ := by subst hx₃; wram_simp [hV₂]
  have g₂ : x₃.regs bfK = p * (d * d) := by subst hx₃; wram_simp [y₂Q]
  have g₃ : x₃.regs bfV = 0 := by subst hx₃; wram_simp [y₂Z]
  have g₄ : x₃.regs bfS = 0 := by subst hx₃; wram_simp [y₂Z]
  have x₃Y : x₃.regs uY = PY := by subst hx₃; wram_simp [hPY]
  have x₃V2 : x₃.regs uV2 = V₂ := by subst hx₃; wram_simp [hV₂]
  have x₃Q : x₃.regs uQ = p * (d * d) := by subst hx₃; wram_simp [y₂Q]
  have k₃ : ∀ j : Fin 384, 8 ≤ j.val → j ≠ uY → j ≠ uV2 → x₃.regs j = y₂.regs j := fun j hj n₅ n₆ => by
    have n₁ : j ≠ bfA := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ bfK := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ bfV := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ bfS := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₃; wram_simp
  have hm₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (AffFillW.exec hw (x₃.comap (natBank h8)) (A := V₂) (K := p * (d * d)) (a := 0) (b := 0) g₁ g₂ g₃ g₄
    (hfit.of_le (by omega))) renamed (natBank_injective _) with y₃ ⟨⟨hz₃, hrest₃⟩, hout₃⟩
  have y₃Y : y₃.regs uY = PY := by rw [hout₃ uY (natBank_ne _ (by decide)), x₃Y]
  have y₃V2 : y₃.regs uV2 = V₂ := by rw [hout₃ uV2 (natBank_ne _ (by decide)), x₃V2]
  have y₃Q : y₃.regs uQ = p * (d * d) := by rw [hout₃ uQ (natBank_ne _ (by decide)), x₃Q]
  have hrest : ∀ c, ¬(V₂ ≤ c ∧ c < V₂ + p * (d * d)) → y₃.mem c = y₂.mem c := fun c hc => by
    rw [← hm₃]; exact hrest₃ c hc
  wram_exec [y₃V2, y₃Q]
  refine ⟨by unfold T1; omega, by wram_simp [y₃V2]; exact hlo, by wram_simp [y₃V2]; exact hhi,
    by wram_simp [y₃V2], ?_, fun j hj => ?_, fun a ha => ?_, fun j hj hn => ?_⟩
  · wram_simp [y₃Y, y₃V2]
    exact hfam.mono_mem fun c hc => hrest c (by omega)
  · wram_simp [y₃V2]
    exact (hz₃ j hj).trans (by ring)
  · wram_simp
    rw [hrest a (by omega), hm₂' a (by omega), hm₁' a ha]
  · have hn' := hn
    simp only [regsB, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃⟩ := hn'
    wram_simp
    rw [hout₃ j (natBank_ne _ (by omega)), k₃ j (by omega) n₁ n₂, k₂' j hj]

/-! ### Line 8 -/

set_option maxHeartbeats 8000000 in
/-- **Line 8 and the output family**: data reduction on the zero code vector `V₂` with the test `S₂` on the
coefficients `Y` (threshold `r d`), from the frontier `Fr₂ = V₂ + q`; then the family `iqsCodeFam c₂` at `Fr₂`. -/
theorem phaseC_exec (S₂ : TestSpec true) {w : ℕ} (hw : 2 ≤ w) (x : Data 384)
    {p m n d r h F PB PY K A V₁ V₂ Fr₂ : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {Y : Fin p → Matrix (Fin d) (Fin d) ℚ} (hd : 0 < d)
    (hpb : x.regs ruPb = PB) (hdr : x.regs ruD = d) (hbeta : x.regs ruBeta = radix w)
    (hhalf : x.regs ruHalf = w / 2) (hP : x.regs uP = p) (hQ : x.regs uQ = p * (d * d)) (hT : x.regs uT = F)
    (hR2 : x.regs uR2 = r * d) (hN2 : x.regs uN2 = r * d + 1) (hA : x.regs uA = A) (hY : x.regs uY = PY)
    (hV2 : x.regs uV2 = V₂) (hFr2 : x.regs uFr2 = Fr₂)
    (hK2 : r * d + 1 ≤ K) (hFA : F + K ≤ A) (hAV : A + 9 * K = V₁) (hV12 : V₁ ≤ V₂)
    (hVF : V₂ + p * (d * d) = Fr₂)
    (htab : ∀ k < K, x.mem (F + k) = k + 1) (hslots : ∀ v < K, RatAt w x.mem (A + 9 * v) (v : ℚ) V₁)
    (hzero : ∀ j < p * (d * d), x.mem (V₂ + j) = 0)
    (hB : RatFamAt w x.mem PB B F) (hYf : RatFamAt w x.mem PY Y V₂) (hBs : IqsFracBound B h)
    (hYs : IqsNatBound Y (l2 d r)) (hL : Fits w (2 ^ (l2 d r + Nat.size (r * d * (2 * d) + 1 + r * d)) + 1))
    (hfit : Fits w (Fr₂ + T2 S₂ p m n d r h + famAlloc p d d)) :
    ∃ y, ExecWithin w (phaseC S₂) x y (DataReduceW.time (p * (d * d)) (r * d + 1) (T2 S₂ p m n d r h) +
        CodeFamW.time p d + 20) ∧
      RatFamAt w y.mem (y.regs ruRes) (iqsCodeFam (dataReduce (iqsTestAt true B d (r * d) Y)
        (iqsRatCodes (p * (d * d)) (r * d + 1)) Sum.inl)) (y.regs ruFrontier) ∧
      Fr₂ ≤ y.regs ruFrontier ∧ y.regs ruFrontier ≤ Fr₂ + famAlloc p d d ∧ (∀ a < V₂, y.mem a = x.mem a) ∧
      ∀ j : Fin 384, 352 ≤ j.val → j ≠ ruRes → j ≠ ruFrontier → y.regs j = x.regs j := by
  have hFV : F ≤ V₂ := by omega
  unfold phaseC
  wram_exec [hV2, hQ, hT, hN2, hFr2, hpb, hdr, hR2, hY, hbeta, hhalf]
  refine WP.name fun x₁ hx₁ => ?_
  have e₁ : x₁.regs bdV = V₂ := by subst hx₁; wram_simp [hV2]
  have e₂ : x₁.regs bdQ = p * (d * d) := by subst hx₁; wram_simp [hQ]
  have e₃ : x₁.regs bdT = F := by subst hx₁; wram_simp [hT]
  have e₄ : x₁.regs bdN = r * d + 1 := by subst hx₁; wram_simp [hN2]
  have e₅ : x₁.regs bdFr = Fr₂ := by subst hx₁; wram_simp [hFr2]
  have e₆ : x₁.regs btBeta = radix w := by subst hx₁; wram_simp [hbeta]
  have e₇ : x₁.regs btHalf = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₈ : x₁.regs btPb = PB := by subst hx₁; wram_simp [hpb]
  have e₉ : x₁.regs btD = d := by subst hx₁; wram_simp [hdr]
  have e₁₀ : x₁.regs btR = r * d := by subst hx₁; wram_simp [hR2]
  have e₁₁ : x₁.regs btPy = PY := by subst hx₁; wram_simp [hY]
  have e₁₂ : x₁.regs btPc = V₂ := by subst hx₁; wram_simp [hV2]
  have k₁ : ∀ j : Fin 384, 352 ≤ j.val → x₁.regs j = x.regs j := fun j hj => by
    have n₁ : j ≠ bdV := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ bdQ := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ bdT := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ bdN := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ bdFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ btPb := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₇ : j ≠ btD := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₈ : j ≠ btR := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₉ : j ≠ btPy := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₁₀ : j ≠ btPc := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₁₁ : j ≠ btBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₁₂ : j ≠ btHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (DataReduceW.codeCore_exec S₂ hw (x₁.comap (natBank h352)) (p := p) (m := m) (n := n) (d := d)
    (r := r * d) (h := h) (l := l2 d r) (PB := PB) (PY := PY) (V := V₂) (T := F) (Fr := Fr₂) (B := B) (Y := Y) hd
    e₁ e₂ e₃ e₄ e₅ (by omega) (by omega) hL (hfit.of_le (by unfold T2; omega))
    (fun j hj => by show x₁.mem (V₂ + j) = 0; rw [hm₁]; exact hzero j hj)
    (fun k hk => by show x₁.mem (F + k) = k + 1; rw [hm₁]; exact htab k (by omega))
    e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂
    (by show RatFamAt w x₁.mem PB B V₂; rw [hm₁]; exact hB.mono hFV)
    (by show RatFamAt w x₁.mem PY Y V₂; rw [hm₁]; exact hYf) hBs hYs)
    renamed (natBank_injective _) with y₁ ⟨⟨hcode₁, hmem₁, -, -⟩, hout₁⟩
  have hm₁' : ∀ b < V₂, y₁.mem b = x.mem b := fun b hb => by
    rw [show y₁.mem b = x₁.mem b from hmem₁ b (by omega) (by omega), hm₁]
  have k₁' : ∀ j : Fin 384, 352 ≤ j.val → y₁.regs j = x.regs j := fun j hj => by
    rw [hout₁ j (natBank_ne _ hj), k₁ j hj]
  have y₁Fr2 : y₁.regs uFr2 = Fr₂ := by rw [k₁' uFr2 (by decide), hFr2]
  have y₁P : y₁.regs uP = p := by rw [k₁' uP (by decide), hP]
  have y₁D : y₁.regs ruD = d := by rw [k₁' ruD (by decide), hdr]
  have y₁V2 : y₁.regs uV2 = V₂ := by rw [k₁' uV2 (by decide), hV2]
  have y₁A : y₁.regs uA = A := by rw [k₁' uA (by decide), hA]
  wram_exec [y₁Fr2, y₁P, y₁D, y₁V2, y₁A]
  refine WP.name fun x₂ hx₂ => ?_
  have f₁ : x₂.regs bcFr = Fr₂ := by subst hx₂; wram_simp [y₁Fr2]
  have f₂ : x₂.regs bcNp = p := by subst hx₂; wram_simp [y₁P]
  have f₃ : x₂.regs bcNr = d := by subst hx₂; wram_simp [y₁D]
  have f₄ : x₂.regs bcNc = d := by subst hx₂; wram_simp [y₁D]
  have f₅ : x₂.regs bcV = V₂ := by subst hx₂; wram_simp [y₁V2]
  have f₆ : x₂.regs bcA = A := by subst hx₂; wram_simp [y₁A]
  have k₂ : ∀ j : Fin 384, 352 ≤ j.val → x₂.regs j = y₁.regs j := fun j hj => by
    have n₁ : j ≠ bcFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ bcNp := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ bcNr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ bcNc := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ bcV := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ bcA := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₂; wram_simp
  have hm₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hok₂ : IqsCodesOK (r * d + 1) (dataReduce (iqsTestAt true B d (r * d) Y)
      (iqsRatCodes (p * (d * d)) (r * d + 1)) Sum.inl) := iqsCodesOK_dataReduce _
  have hcode : CodeVecAt x₂.mem V₂ (dataReduce (iqsTestAt true B d (r * d) Y)
      (iqsRatCodes (p * (d * d)) (r * d + 1)) Sum.inl) Fr₂ := by rw [hm₂]; exact hcode₁
  have hslots₂ : ∀ v < K, RatAt w x₂.mem (A + 9 * v) (v : ℚ) Fr₂ := fun v hv => by
    rw [hm₂]; exact (RatAt.mono_mem (hslots v hv) fun b hb => hm₁' b (by omega)).mono (by omega)
  wram_call (CodeFamW.exec (x₂.comap (natBank h40)) (F := Fr₂) (p := p) (d := d) (V := V₂) (A := A) (K := K)
    (N := r * d + 1) f₁ f₂ f₃ f₄ f₅ f₆ hcode hok₂ hK2 (by omega) hslots₂ (by omega)
    (hfit.of_le (by omega))) renamed (natBank_injective _) with y₂ ⟨⟨hfam₂, hlo₂, hhi₂, hmem₂⟩, hout₂⟩
  obtain ⟨PR, hPR⟩ : ∃ v, y₂.regs bcRes = v := ⟨_, rfl⟩
  obtain ⟨Ff, hFf⟩ : ∃ v, y₂.regs bcFr = v := ⟨_, rfl⟩
  have hfam : RatFamAt w y₂.mem PR (iqsCodeFam (dataReduce (iqsTestAt true B d (r * d) Y)
      (iqsRatCodes (p * (d * d)) (r * d + 1)) Sum.inl)) Ff := by rw [← hPR, ← hFf]; exact hfam₂
  have hlo : Fr₂ ≤ Ff := by rw [← hFf]; exact hlo₂
  have hhi : Ff ≤ Fr₂ + famAlloc p d d := by rw [← hFf]; exact hhi₂
  have hm₂' : ∀ a < Fr₂, y₂.mem a = y₁.mem a := fun a ha => by rw [← hm₂]; exact hmem₂ a ha
  have k₂' : ∀ j : Fin 384, 352 ≤ j.val → y₂.regs j = x.regs j := fun j hj => by
    rw [hout₂ j (natBank_ne _ (by omega)), k₂ j hj, k₁' j hj]
  wram_exec [hPR, hFf]
  refine ⟨by unfold T2; omega, by wram_simp; exact hfam, by wram_simp; exact hlo, by wram_simp; exact hhi, fun a ha => ?_,
    fun j hj n₁ n₂ => ?_⟩
  · wram_simp
    rw [hm₂' a (by omega), hm₁' a ha]
  · wram_simp
    exact k₂' j hj

/-! ### The cost -/

/-- The table, the slots and the first code vector. -/
def timeA (p d r : ℕ) : ℕ := AffFillW.time (nS d r) + RatSlotsW.time (nS d r) + AffFillW.time (p * (d * d)) + 16

/-- Line 5, the coefficients of line 8 and the second code vector. -/
def timeB (S₁ : TestSpec false) (p m n d r h : ℕ) : ℕ :=
  DataReduceW.time (p * (d * d)) (r1 d r + 1) (T1 S₁ p m n d r h) + CodeFamW.time p d + AffFillW.time (p * (d * d)) + 25

/-- Line 8 and the output. -/
def timeC (S₂ : TestSpec true) (p m n d r h : ℕ) : ℕ :=
  DataReduceW.time (p * (d * d)) (r * d + 1) (T2 S₂ p m n d r h) + CodeFamW.time p d + 20

/-- The cells allocated (an upper bound), and nine more for the constant of the slots. -/
def memB (p d r : ℕ) : ℕ := 10 * nS d r + 9 + 2 * (p * (d * d)) + 2 * famAlloc p d d

/-- **The instruction bound of `RoundUpRankW`**: the parts, the cells allocated, one more run of each test (the
scratch of the tests lies above the vectors) and the word bound `fitW d r` of the tests (so that their word-size
hypotheses follow from `Fits w (F + time …)`). -/
def time (S₁ : TestSpec false) (S₂ : TestSpec true) (p m n d r h : ℕ) : ℕ :=
  timeA p d r + timeB S₁ p m n d r h + timeC S₂ p m n d r h + memB p d r + T1 S₁ p m n d r h +
    T2 S₂ p m n d r h + fitW d r + 20

/-- `d² ≤ famAlloc p d d`. -/
theorem dd_le_famAlloc (p d : ℕ) : d * d ≤ famAlloc p d d := by
  unfold famAlloc
  have : d * d + 2 ≤ (p + 1) * (d * d + 2) := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-! ### The program -/

set_option maxHeartbeats 8000000 in
/-- **`RoundUpRank` on the word RAM** (the contract of `RoundUpRankSpec`). For the families `B` and `X` below the
frontier `F`, with entries of height at most `h` (`IqsFracBound`), the program writes the family
`roundUpRank MaxMinorFinder.bareiss B d r X` (`RatFamAt`) within `time S₁ S₂ p m n d r h` instructions and cells;
memory below `F` and the input registers are unchanged. -/
theorem exec (S₁ : TestSpec false) (S₂ : TestSpec true) {w : ℕ} (hw : 2 ≤ w) (x : Data 384)
    {p m n d r h F PB PX : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hbeta : x.regs ruBeta = radix w) (hhalf : x.regs ruHalf = w / 2) (hf : x.regs ruFrontier = F)
    (hpb : x.regs ruPb = PB) (hdr : x.regs ruD = d) (hrr : x.regs ruR = r) (hpx : x.regs ruPx = PX)
    (hB : RatFamAt w x.mem PB B F) (hX : RatFamAt w x.mem PX X F) (hBs : IqsFracBound B h)
    (hXs : IqsFracBound X h) (hfit : Fits w (F + time S₁ S₂ p m n d r h)) :
    ∃ y, ExecWithin w (program S₁ S₂) x y (time S₁ S₂ p m n d r h) ∧
      RatFamAt w y.mem (y.regs ruRes) (roundUpRank MaxMinorFinder.bareiss B d r X) (y.regs ruFrontier) ∧
      F ≤ y.regs ruFrontier ∧ y.regs ruFrontier ≤ F + time S₁ S₂ p m n d r h ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs ruBeta = radix w ∧ y.regs ruHalf = w / 2 ∧
      y.regs ruPb = PB ∧ y.regs ruD = d ∧ y.regs ruR = r ∧ y.regs ruPx = PX := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hT20 : 20 ≤ time S₁ S₂ p m n d r h := by unfold time; omega
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [roundUpRank_zero]
    unfold program
    wram_exec [hdr, hpx]
    refine ⟨by wram_simp [hpx, hf]; exact hX, by wram_simp [hf]; exact le_rfl, by wram_simp [hf]; omega,
      fun a _ => by wram_simp, by wram_simp [hbeta], by wram_simp [hhalf], by wram_simp [hpb], by wram_simp [hdr],
      by wram_simp [hrr], by wram_simp [hpx]⟩
  · have hd0 : d ≠ 0 := hd.ne'
    have hpPB : x.mem PB = p := hB.2.1
    have hdd := dd_le_famAlloc p d
    have hTt : time S₁ S₂ p m n d r h = timeA p d r + timeB S₁ p m n d r h + timeC S₂ p m n d r h +
        (10 * nS d r + 9 + 2 * (p * (d * d)) + 2 * famAlloc p d d) + T1 S₁ p m n d r h + T2 S₂ p m n d r h +
        fitW d r + 20 :=
      rfl
    unfold program
    wram_exec [hdr, hd0]
    refine WP.name fun x₁ hx₁ => ?_
    have k₁ : ∀ j : Fin 384, j ≠ uZero → j ≠ uOne → x₁.regs j = x.regs j := fun j n₁ n₂ => by
      subst hx₁; wram_simp
    have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
    wram_call (setup_exec x₁ (p := p) (d := d) (r := r) (F := F) (PB := PB) (T := time S₁ S₂ p m n d r h) hd
      (by rw [k₁ ruPb (by decide) (by decide), hpb]) (by rw [k₁ ruD (by decide) (by decide), hdr])
      (by rw [k₁ ruR (by decide) (by decide), hrr]) (by rw [k₁ ruFrontier (by decide) (by decide), hf])
      (by subst hx₁; wram_simp) (by rw [hm₁, hpPB]) (by rw [hTt]; omega) hfit)
      with x₂ ⟨hP₂, hQ₂, hR1₂, hN1₂, hR2₂, hN2₂, hNs₂, hT₂, hm₂, hk₂⟩
    have k₂ : ∀ j : Fin 384, j ∉ setupRegs → j ≠ uZero → j ≠ uOne → x₂.regs j = x.regs j := fun j hj n₁ n₂ => by
      rw [hk₂ j hj, k₁ j n₁ n₂]
    have x₂One : x₂.regs uOne = 1 := by rw [hk₂ uOne (by decide)]; subst hx₁; wram_simp
    have x₂Zero : x₂.regs uZero = 0 := by rw [hk₂ uZero (by decide)]; subst hx₁; wram_simp
    have x₂B : x₂.regs ruBeta = radix w := by rw [k₂ ruBeta (by decide) (by decide) (by decide), hbeta]
    refine WP.seq ?_
    wram_call (phaseA_exec hw x₂ (F := F) (K := nS d r) (q := p * (d * d)) hT₂ hNs₂ x₂One x₂Zero hQ₂ x₂B
      (hfit.of_le (by rw [hTt]; omega)))
      with x₃ ⟨hA₃, hV1₃, hFr1₃, htab₃, hslots₃, hzero₃, hlow₃, hk₃⟩
    have k₃ : ∀ j : Fin 384, 352 ≤ j.val → j ∉ regsA → j ∉ setupRegs → j ≠ uZero → j ≠ uOne →
        x₃.regs j = x.regs j := fun j hj hA hS n₁ n₂ => by rw [hk₃ j hj hA, k₂ j hS n₁ n₂]
    have k₃' : ∀ j : Fin 384, 352 ≤ j.val → j ∉ regsA → x₃.regs j = x₂.regs j := fun j hj hA => hk₃ j hj hA
    have hm₃ : ∀ a < F, x₃.mem a = x.mem a := fun a ha => by rw [hlow₃ a ha, hm₂, hm₁]
    -- line 5
    refine WP.seq ?_
    wram_call (phaseB_exec S₁ hw x₃ (p := p) (m := m) (n := n) (d := d) (r := r) (h := h) (F := F) (PB := PB)
      (PX := PX) (K := nS d r) (A := F + nS d r) (V₁ := F + nS d r + 9 * nS d r)
      (Fr₁ := F + nS d r + 9 * nS d r + p * (d * d)) (B := B) (X := X) hd
      (by rw [k₃ ruPb (by decide) (by decide) (by decide) (by decide) (by decide), hpb])
      (by rw [k₃ ruD (by decide) (by decide) (by decide) (by decide) (by decide), hdr])
      (by rw [k₃ ruPx (by decide) (by decide) (by decide) (by decide) (by decide), hpx])
      (by rw [k₃ ruBeta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta])
      (by rw [k₃ ruHalf (by decide) (by decide) (by decide) (by decide) (by decide), hhalf])
      (by rw [k₃' uP (by decide) (by decide), hP₂]) (by rw [k₃' uQ (by decide) (by decide), hQ₂])
      (by rw [k₃' uT (by decide) (by decide), hT₂]) (by rw [k₃' uR1 (by decide) (by decide), hR1₂])
      (by rw [k₃' uN1 (by decide) (by decide), hN1₂]) hA₃ hV1₃ hFr1₃
      (by rw [k₃' uZero (by decide) (by decide), x₂Zero])
      (by unfold nS; omega) le_rfl rfl rfl htab₃ hslots₃ hzero₃
      (hB.mono_mem fun a ha => hm₃ a ha) (hX.mono_mem fun a ha => hm₃ a ha) hBs hXs
      (hfit.of_le (by have := fit1_le d r; rw [hTt]; omega)) (hfit.of_le (by rw [hTt]; omega)))
      with x₄ ⟨hlo₄, hhi₄, hFr2₄, hfam₄, hzero₄, hlow₄, hk₄⟩
    have k₄ : ∀ j : Fin 384, 352 ≤ j.val → j ∉ regsB → x₄.regs j = x₃.regs j := hk₄
    -- the coefficients of line 8
    have hok₁ : IqsCodesOK (r1 d r + 1) (dataReduce (iqsTestAt false B d (r1 d r) X)
        (iqsRatCodes (p * (d * d)) (r1 d r + 1)) Sum.inl) := iqsCodesOK_dataReduce _
    have hYs : IqsNatBound (iqsCodeFam (dataReduce (iqsTestAt false B d (r1 d r) X)
        (iqsRatCodes (p * (d * d)) (r1 d r + 1)) Sum.inl)) (l2 d r) := fun i a b => by
      obtain ⟨k, hk, e⟩ := iqsCodeVal_of_iqsCodesOK hok₁ ((iqsIdx p d).symm (i, (a, b)))
      refine ⟨k, ?_, e⟩
      have := r1_lt_two_pow_l2 d r
      rcases hk with hk | hk <;> omega
    -- line 8
    wram_call (phaseC_exec S₂ hw x₄ (p := p) (m := m) (n := n) (d := d) (r := r) (h := h) (F := F) (PB := PB)
      (PY := x₄.regs uY) (K := nS d r) (A := F + nS d r) (V₁ := F + nS d r + 9 * nS d r) (V₂ := x₄.regs uV2)
      (Fr₂ := x₄.regs uFr2) (B := B) hd
      (by rw [k₄ ruPb (by decide) (by decide), k₃ ruPb (by decide) (by decide) (by decide) (by decide) (by decide),
        hpb])
      (by rw [k₄ ruD (by decide) (by decide), k₃ ruD (by decide) (by decide) (by decide) (by decide) (by decide),
        hdr])
      (by rw [k₄ ruBeta (by decide) (by decide),
        k₃ ruBeta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta])
      (by rw [k₄ ruHalf (by decide) (by decide),
        k₃ ruHalf (by decide) (by decide) (by decide) (by decide) (by decide), hhalf])
      (by rw [k₄ uP (by decide) (by decide), k₃' uP (by decide) (by decide), hP₂])
      (by rw [k₄ uQ (by decide) (by decide), k₃' uQ (by decide) (by decide), hQ₂])
      (by rw [k₄ uT (by decide) (by decide), k₃' uT (by decide) (by decide), hT₂])
      (by rw [k₄ uR2 (by decide) (by decide), k₃' uR2 (by decide) (by decide), hR2₂])
      (by rw [k₄ uN2 (by decide) (by decide), k₃' uN2 (by decide) (by decide), hN2₂])
      (by rw [k₄ uA (by decide) (by decide), hA₃]) rfl rfl rfl
      (by unfold nS; omega) le_rfl rfl (by omega) (by rw [hFr2₄])
      (fun k hk => by rw [hlow₄ _ (by omega)]; exact htab₃ k hk)
      (fun v hv => RatAt.mono_mem (hslots₃ v hv) fun a ha => hlow₄ a ha) hzero₄
      ((hB.mono_mem fun a ha => by rw [hlow₄ a (by omega), hm₃ a ha]))
      hfam₄ hBs hYs (hfit.of_le (by have := fit2_le d r; rw [hTt]; omega))
      (hfit.of_le (by rw [hTt, hFr2₄]; omega)))
      with x₅ ⟨hfam₅, hlo₅, hhi₅, hlow₅, hk₅⟩
    have k₅ : ∀ j : Fin 384, 352 ≤ j.val → j ≠ ruRes → j ≠ ruFrontier → x₅.regs j = x₄.regs j := hk₅
    rw [roundUpRank_eq_forms B hd0 r X]
    refine ⟨by rw [hTt]; unfold timeA timeB timeC; omega, hfam₅, by omega, by rw [hTt]; omega, fun a ha => ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlow₅ a (by omega), hlow₄ a (by omega), hm₃ a ha]
    · rw [k₅ ruBeta (by decide) (by decide) (by decide), k₄ ruBeta (by decide) (by decide),
        k₃ ruBeta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
    · rw [k₅ ruHalf (by decide) (by decide) (by decide), k₄ ruHalf (by decide) (by decide),
        k₃ ruHalf (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
    · rw [k₅ ruPb (by decide) (by decide) (by decide), k₄ ruPb (by decide) (by decide),
        k₃ ruPb (by decide) (by decide) (by decide) (by decide) (by decide), hpb]
    · rw [k₅ ruD (by decide) (by decide) (by decide), k₄ ruD (by decide) (by decide),
        k₃ ruD (by decide) (by decide) (by decide) (by decide) (by decide), hdr]
    · rw [k₅ ruR (by decide) (by decide) (by decide), k₄ ruR (by decide) (by decide),
        k₃ ruR (by decide) (by decide) (by decide) (by decide) (by decide), hrr]
    · rw [k₅ ruPx (by decide) (by decide) (by decide), k₄ ruPx (by decide) (by decide),
        k₃ ruPx (by decide) (by decide) (by decide) (by decide) (by decide), hpx]

end RoundUpRankW

end ShortestVectorLIP.WordRAM.IqsW
