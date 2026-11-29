import ShortestVectorLIP.WordRAM.Lattice.HNFModW1

/-!
# The Hermite normal form modulo the determinant on the word RAM, II: steps and Euclid's loop

The second part of the word-RAM implementation of `Algorithm.hnfModOracle` (the cited oracle
[KB79] of Lemma 1 of the paper). Both kinds of steps of `Algorithm/HNFMod.lean` are column
operations `Algorithm.hnfModColOp d r q v w` whose multiplier is a quotient of the row-`r` entries:
Euclid's step `Algorithm.hnfModEuclidStep` takes `q = ⌊v_r / w_r⌋`, and the reduction step
`Algorithm.hnfModRedStep` of phase 2 takes `q = ⌈v_r / w_r⌉ = −⌊−v_r / w_r⌋`. This file implements
the step with both multipliers (`hnfModStepQuot`, chosen by a flag), and Euclid's loop
`Algorithm.hnfModEuclid` as a while loop. It proves no numbered lemma of the paper.

## Programs

* `HNFModStepW.program` (78 registers; `HNFModColOpW` in the bank `0, …, 61`, `IntDiv` and `IntNeg`
  in the bank `0, …, 44`): the quotient (`quotFloor`: `IntDiv`; `quotCeil`: `IntNeg`, `IntDiv`,
  `IntNeg`), then the column operation.
* `HNFModEuclidW.program` (92 registers; `HNFModStepW` in the bank `0, …, 77`): while the row-`i`
  entry of the second column is nonzero (its digit count, read from its block, is positive), the
  pair `(u, x)` becomes `(x, Algorithm.hnfModEuclidStep d i u x)`. A counter register counts the
  iterations; it is the measure of the loop.

## Euclid's loop as a while loop

`Algorithm.hnfModEuclid d i u x` runs `hnfModFuel d = 2 ⌊log₂ d⌋ + 2` iterations of
`Algorithm.hnfModEuclidIter`, each skipped once the row-`i` entry of the second column is `0`. The
while loop stops at the first such iterate: for reduced columns with positive row-`i` entry, the
fuel suffices (`Algorithm.hnfModEuclid_snd_get_self`), so the loop runs at most `hnfModFuel d`
iterations, and its final pair is `Algorithm.hnfModEuclid d i u x` because the iterates are
stationary from then on (`Algorithm.hnfModEuclidIter_iterate_stable`). Every iterate consists of
reduced columns (`Algorithm.hnfModEuclidIter_iterate_red`), so its entries and quotients are at
most `d` in absolute value.

## Costs

For `K = ⌊log₂ d⌋ + 1`: a quotient costs at most `quotTime K = 300 (K + 1)²` instructions and
`quotAlloc K = 14 (K + 1)²` cells; a step at most `HNFModStepW.time k K = quotTime K +
HNFModColOpW.time k K + 30` instructions and `HNFModStepW.alloc k K = quotAlloc K +
HNFModColOpW.alloc k K` cells; Euclid's loop at most `HNFModEuclidW.time k K =
2 K (HNFModStepW.time k K + 20) + 10` instructions and `HNFModEuclidW.alloc k K =
2 K HNFModStepW.alloc k K` cells, since `hnfModFuel d = 2 K`.

## Main results

* `HNFModStepW.exec`, `HNFModStepW.exec_rename`: one step, `hnfModColOp d r (hnfModStepQuot flag
  v_r w_r) v w`.
* `HNFModEuclidW.exec`, `HNFModEuclidW.exec_rename`: Euclid's loop, `Algorithm.hnfModEuclid`.
* `hnfModEuclidStep_eq_colOp`, `hnfModRedStep_eq_colOp`: both steps as steps of `HNFModStepW`.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword

variable {k : ℕ}

/-! ### The multiplier of a step -/

/-- The multiplier of a step: `⌊a / b⌋` for the flag `0` (Euclid's step), and
`⌈a / b⌉ = −⌊−a / b⌋` otherwise (the reduction step of phase 2). -/
def hnfModStepQuot (flag : ℕ) (a b : ℤ) : ℤ := if flag = 0 then a / b else -((-a) / b)

/-- The multiplier is in `[0, d]` for `0 ≤ a ≤ d` and `b > 0`. -/
theorem hnfModStepQuot_mem {flag : ℕ} {a b : ℤ} {d : ℕ} (ha : 0 ≤ a) (had : a ≤ d)
    (hb : 0 < b) : 0 ≤ hnfModStepQuot flag a b ∧ hnfModStepQuot flag a b ≤ d := by
  unfold hnfModStepQuot
  split_ifs
  · exact Algorithm.hnfModEuclid_quot_mem ha had hb
  · have := Algorithm.hnfModRed_quot_mem ha hb
    exact ⟨this.1, this.2.trans had⟩

/-- Euclid's step is the step with the flag `0`. -/
theorem hnfModEuclidStep_eq_colOp (d : ℕ) (i : Fin k) (u x : Vector ℤ k) :
    Algorithm.hnfModEuclidStep d i u x =
      Algorithm.hnfModColOp d i (hnfModStepQuot 0 u[i] x[i]) u x := by
  rw [Algorithm.hnfModEuclidStep, hnfModStepQuot, ite_eq_left rfl]

/-- The reduction step is the step with the flag `1`. -/
theorem hnfModRedStep_eq_colOp (d : ℕ) (r : Fin k) (v w : Vector ℤ k) :
    Algorithm.hnfModRedStep d r v w =
      Algorithm.hnfModColOp d r (hnfModStepQuot 1 v[r] w[r]) v w := by
  rw [Algorithm.hnfModRedStep, hnfModStepQuot, ite_eq_right (by omega)]

/-! ### One step on the word RAM -/

namespace HNFModStepW

/-- The dividend of `IntDiv` (bank register `IntDiv.pa`). -/
abbrev dPa : Fin 78 := 27
/-- The divisor of `IntDiv` (bank register `IntDiv.pb`). -/
abbrev dPb : Fin 78 := 28
/-- The radix of `IntDiv` (bank register `IntDiv.beta`). -/
abbrev dBeta : Fin 78 := 29
/-- The half width of `IntDiv` (bank register `IntDiv.half`). -/
abbrev dHalf : Fin 78 := 30
/-- The frontier of `IntDiv` (bank register `IntDiv.frontier`). -/
abbrev dFrontier : Fin 78 := 31
/-- The quotient of `IntDiv` (bank register `IntDiv.resq`). -/
abbrev dResq : Fin 78 := 32
/-- The operand of `IntNeg` (bank register `IntNeg.pa`). -/
abbrev nPa : Fin 78 := 11
/-- The radix of `IntNeg` (bank register `IntNeg.beta`). -/
abbrev nBeta : Fin 78 := 12
/-- The frontier of `IntNeg` (bank register `IntNeg.frontier`). -/
abbrev nFrontier : Fin 78 := 13
/-- The result of `IntNeg` (bank register `IntNeg.res`). -/
abbrev nRes : Fin 78 := 14
/-- The column `v` of `HNFModColOpW` (bank register `HNFModColOpW.pv`). -/
abbrev cPv : Fin 78 := 45
/-- The column `w` of `HNFModColOpW` (bank register `HNFModColOpW.pw`). -/
abbrev cPw : Fin 78 := 46
/-- The multiplier of `HNFModColOpW` (bank register `HNFModColOpW.pq`). -/
abbrev cPq : Fin 78 := 47
/-- The modulus of `HNFModColOpW` (bank register `HNFModColOpW.pd`). -/
abbrev cPd : Fin 78 := 48
/-- The row of `HNFModColOpW` (bank register `HNFModColOpW.rr`). -/
abbrev cRr : Fin 78 := 49
/-- The number of rows of `HNFModColOpW` (bank register `HNFModColOpW.kk`). -/
abbrev cKk : Fin 78 := 50
/-- The radix of `HNFModColOpW` (bank register `HNFModColOpW.beta`). -/
abbrev cBeta : Fin 78 := 51
/-- The half width of `HNFModColOpW` (bank register `HNFModColOpW.half`). -/
abbrev cHalf : Fin 78 := 52
/-- The frontier of `HNFModColOpW` (bank register `HNFModColOpW.frontier`). -/
abbrev cFrontier : Fin 78 := 53
/-- The new column of `HNFModColOpW` (bank register `HNFModColOpW.res`). -/
abbrev cRes : Fin 78 := 54
/-- Input: the column `v` (preserved). -/
abbrev pv : Fin 78 := 62
/-- Input: the column `w` (preserved). -/
abbrev pw : Fin 78 := 63
/-- Input: the modulus `d` (preserved). -/
abbrev pd : Fin 78 := 64
/-- Input: the row `r` (preserved). -/
abbrev rr : Fin 78 := 65
/-- Input: the number `k` of rows (preserved). -/
abbrev kk : Fin 78 := 66
/-- Input: the flag, `0` for `⌊v_r / w_r⌋` and otherwise `⌈v_r / w_r⌉` (preserved). -/
abbrev flag : Fin 78 := 67
/-- The radix (preserved). -/
abbrev beta : Fin 78 := 68
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 78 := 69
/-- The frontier. -/
abbrev frontier : Fin 78 := 70
/-- Output: the address of the new column. -/
abbrev res : Fin 78 := 71
/-- Constant zero. -/
abbrev zero : Fin 78 := 72
/-- Address scratch. -/
abbrev addr : Fin 78 := 73
/-- The pointer to `v_r`. -/
abbrev pvr : Fin 78 := 74
/-- The pointer to `w_r`. -/
abbrev pwr : Fin 78 := 75
/-- The pointer to the multiplier. -/
abbrev pqq : Fin 78 := 76
/-- Scratch. -/
abbrev tmp : Fin 78 := 77

/-- The multiplier `⌊v_r / w_r⌋` (`IntDiv`). -/
def quotFloor : Code .standard 78 := ram[
  dPa ← pvr; dPb ← pwr; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪IntDiv.program.rename (natBank (by norm_num))⟫;
  pqq ← dResq; frontier ← dFrontier ]

/-- The multiplier `⌈v_r / w_r⌉ = −⌊−v_r / w_r⌋` (`IntNeg`, `IntDiv`, `IntNeg`). -/
def quotCeil : Code .standard 78 := ram[
  nPa ← pvr; nBeta ← beta; nFrontier ← frontier;
  ⟪IntNeg.program.rename (natBank (by norm_num))⟫;
  tmp ← nRes; frontier ← nFrontier;
  dPa ← tmp; dPb ← pwr; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪IntDiv.program.rename (natBank (by norm_num))⟫;
  tmp ← dResq; frontier ← dFrontier;
  nPa ← tmp; nBeta ← beta; nFrontier ← frontier;
  ⟪IntNeg.program.rename (natBank (by norm_num))⟫;
  pqq ← nRes; frontier ← nFrontier ]

/-- The multiplier chosen by the flag. -/
def quot : Code .standard 78 := ram[ if flag = zero then [ ⟪quotFloor⟫ ] else [ ⟪quotCeil⟫ ] ]

/-- **One step**: the multiplier `hnfModStepQuot flag v_r w_r`, then the column operation
`Algorithm.hnfModColOp d r q v w` (`HNFModColOpW`). -/
def program : Code .standard 78 := ram[
  zero ← #0; addr ← pv + rr; pvr ← *addr; addr ← pw + rr; pwr ← *addr;
  ⟪quot⟫;
  cPv ← pv; cPw ← pw; cPq ← pqq; cPd ← pd; cRr ← rr; cKk ← kk; cBeta ← beta; cHalf ← half;
  cFrontier ← frontier;
  ⟪HNFModColOpW.program.rename (natBank (by norm_num))⟫;
  res ← cRes; frontier ← cFrontier ]

/-! #### Costs -/

/-- The instruction bound of the multiplier, for entries of bit length at most `K`. -/
def quotTime (K : ℕ) : ℕ := 300 * (K + 1) ^ 2

/-- The cells allocated by the multiplier. -/
def quotAlloc (K : ℕ) : ℕ := 14 * (K + 1) ^ 2

/-- The instruction bound of a step on `k` rows. -/
def time (k K : ℕ) : ℕ := quotTime K + HNFModColOpW.time k K + 30

/-- The cells allocated by a step. -/
def alloc (k K : ℕ) : ℕ := quotAlloc K + HNFModColOpW.alloc k K

/-- The calls of the multiplier fit `quotTime`. -/
theorem quot_time_le {K nb la lb l₁ l₂ : ℕ} (hnb : nb ≤ K) (hla : la ≤ K) (hlb : lb ≤ K)
    (h₁ : l₁ ≤ K) (h₂ : l₂ ≤ K) :
    IntNeg.time l₁ + IntDiv.time nb la lb + IntNeg.time l₂ + 20 ≤ quotTime K := by
  unfold IntNeg.time IntDiv.time quotTime
  have e₁ : nb * (70 * (la + lb) + 160) ≤ K * (140 * K + 160) := Nat.mul_le_mul hnb (by omega)
  have e₂ : K * (140 * K + 160) = 140 * (K * K) + 160 * K := by ring
  have e₃ : 300 * (K + 1) ^ 2 = 300 * (K * K) + 600 * K + 300 := by ring
  omega

/-- The calls of the multiplier fit `quotAlloc`. -/
theorem quot_alloc_le {K nb la lb l₁ l₂ : ℕ} (hnb : nb ≤ K) (hla : la ≤ K) (hlb : lb ≤ K)
    (h₁ : l₁ ≤ K) (h₂ : l₂ ≤ K) :
    IntNeg.alloc l₁ + IntDiv.alloc nb la lb + IntNeg.alloc l₂ ≤ quotAlloc K := by
  unfold IntNeg.alloc IntDiv.alloc quotAlloc
  have e₁ : nb * (la + 2 * lb + 6) ≤ K * (3 * K + 6) := Nat.mul_le_mul hnb (by omega)
  have e₂ : K * (3 * K + 6) = 3 * (K * K) + 6 * K := by ring
  have e₃ : 14 * (K + 1) ^ 2 = 14 * (K * K) + 28 * K + 14 := by ring
  omega

/-- A register at or above the bank is none of the bank registers set by the program. -/
theorem bank_ne {q : Fin 78} (hq : 62 ≤ q.val) :
    q ≠ dPa ∧ q ≠ dPb ∧ q ≠ dBeta ∧ q ≠ dHalf ∧ q ≠ dFrontier ∧ q ≠ nPa ∧ q ≠ nBeta ∧
      q ≠ nFrontier ∧ q ≠ cPv ∧ q ≠ cPw ∧ q ≠ cPq ∧ q ≠ cPd ∧ q ≠ cRr ∧ q ≠ cKk ∧ q ≠ cBeta ∧
      q ≠ cHalf ∧ q ≠ cFrontier := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rw [h] at hq; exact absurd hq (by decide))

/-! #### The multiplier -/

/-- **The multiplier `⌊a / b⌋`.** -/
private theorem quotFloor_exec {w : ℕ} (hw : 2 ≤ w) {d K F : ℕ} (hK : Nat.log 2 d + 1 = K)
    {a b : ℤ} (y : Data 78) (hybeta : y.regs beta = radix w) (hyhalf : y.regs half = w / 2)
    (hyF : y.regs frontier = F) (ha : IntAt w y.mem (y.regs pvr) a F)
    (hb : IntAt w y.mem (y.regs pwr) b F) (hb0 : b ≠ 0) (haD : a.natAbs ≤ d)
    (hbD : b.natAbs ≤ d) (hfit : Fits w (F + quotAlloc K)) :
    ∃ z, ExecWithin w quotFloor y z (quotTime K) ∧
      IntAt w z.mem (z.regs pqq) (a / b) (z.regs frontier) ∧ F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + quotAlloc K ∧ (∀ a' < F, z.mem a' = y.mem a') ∧
      ∀ q : Fin 78, 62 ≤ q.val → q ≠ pqq → q ≠ tmp → q ≠ frontier → z.regs q = y.regs q := by
  have hnb : Nat.log 2 a.natAbs + 1 ≤ K := by
    rw [← hK]; exact Nat.succ_le_succ (Nat.log_mono_right haD)
  have hla : digitLen w a.natAbs ≤ K := hK ▸ digitLen_natAbs_le hw haD
  have hlb : digitLen w b.natAbs ≤ K := hK ▸ digitLen_natAbs_le hw hbD
  have hT := quot_time_le (l₁ := 0) (l₂ := 0) hnb hla hlb (Nat.zero_le _) (Nat.zero_le _)
  have hA := quot_alloc_le (l₁ := 0) (l₂ := 0) hnb hla hlb (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨Pa, hPa⟩ : ∃ p, y.regs pvr = p := ⟨_, rfl⟩
  obtain ⟨Pb, hPb⟩ : ∃ p, y.regs pwr = p := ⟨_, rfl⟩
  rw [hPa] at ha
  rw [hPb] at hb
  unfold quotFloor
  wram_exec [hPa, hPb, hybeta, hyhalf, hyF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (IntDiv.exec hw (y₁.comap (natBank (k := 45) (n := 78) (by norm_num)))
    (z := a) (d := b) (f := F)
    (by show y₁.regs dBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs dHalf = w / 2; subst hy₁; wram_simp [hyhalf])
    (by show y₁.regs dFrontier = F; subst hy₁; wram_simp [hyF])
    (by show IntAt w y₁.mem (y₁.regs dPa) a F; rw [em₁]; subst hy₁; wram_simp [hPa]; exact ha)
    (by show IntAt w y₁.mem (y₁.regs dPb) b F; rw [em₁]; subst hy₁; wram_simp [hPb]; exact hb)
    hb0 (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hr₂, hR₂, hQ₂, hF₂, hm₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨Q₂, hQ₂e⟩ : ∃ p, y₂.regs dResq = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs dFrontier = F' := ⟨_, rfl⟩
  have hFQ : F < Q₂ := by
    have h₁ : F ≤ y₂.regs (natBank (k := 45) (n := 78) (by norm_num) IntDiv.resr) := hr₂
    have h₂ : y₂.regs (natBank (k := 45) (n := 78) (by norm_num) IntDiv.resr) <
        y₂.regs dResq := hR₂.lt
    omega
  replace hQ₂ : IntAt w y₂.mem Q₂ (a / b) F₂ := hQ₂e ▸ hF₂e ▸ hQ₂
  replace hF₂ : F₂ ≤ F + IntDiv.alloc (Nat.log 2 a.natAbs + 1) (digitLen w a.natAbs)
      (digitLen w b.natAbs) := hF₂e ▸ hF₂
  have hQF : Q₂ < F₂ := hQ₂.lt
  have g₂ : ∀ q : Fin 78, 62 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  wram_exec [hQ₂e, hF₂e]
  refine ⟨by wram_simp; exact hQ₂, by wram_simp; omega, by wram_simp; omega,
    fun a' ha' => by wram_simp; rw [hm₂ a' ha', em₁], fun q hq b₁ b₂ b₃ => ?_⟩
  obtain ⟨c₁, c₂, c₃, c₄, c₅, -⟩ := bank_ne hq
  wram_simp
  rw [g₂ q hq]
  subst hy₁
  wram_simp

/-- **The multiplier `⌈a / b⌉ = −⌊−a / b⌋`.** -/
private theorem quotCeil_exec {w : ℕ} (hw : 2 ≤ w) {d K F : ℕ} (hK : Nat.log 2 d + 1 = K)
    {a b : ℤ} (y : Data 78) (hybeta : y.regs beta = radix w) (hyhalf : y.regs half = w / 2)
    (hyF : y.regs frontier = F) (ha : IntAt w y.mem (y.regs pvr) a F)
    (hb : IntAt w y.mem (y.regs pwr) b F) (hb0 : b ≠ 0) (haD : a.natAbs ≤ d)
    (hbD : b.natAbs ≤ d) (hfit : Fits w (F + quotAlloc K)) :
    ∃ z, ExecWithin w quotCeil y z (quotTime K) ∧
      IntAt w z.mem (z.regs pqq) (-((-a) / b)) (z.regs frontier) ∧ F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + quotAlloc K ∧ (∀ a' < F, z.mem a' = y.mem a') ∧
      ∀ q : Fin 78, 62 ≤ q.val → q ≠ pqq → q ≠ tmp → q ≠ frontier → z.regs q = y.regs q := by
  have haD' : (-a).natAbs ≤ d := by rw [Int.natAbs_neg]; exact haD
  have hqD : ((-a) / b).natAbs ≤ d := (Int.natAbs_ediv_le_natAbs _ _).trans haD'
  have hnb : Nat.log 2 (-a).natAbs + 1 ≤ K := by
    rw [← hK]; exact Nat.succ_le_succ (Nat.log_mono_right haD')
  have hla : digitLen w a.natAbs ≤ K := hK ▸ digitLen_natAbs_le hw haD
  have hla' : digitLen w (-a).natAbs ≤ K := hK ▸ digitLen_natAbs_le hw haD'
  have hlb : digitLen w b.natAbs ≤ K := hK ▸ digitLen_natAbs_le hw hbD
  have hlq : digitLen w ((-a) / b).natAbs ≤ K := hK ▸ digitLen_natAbs_le hw hqD
  have hT := quot_time_le hnb hla' hlb hla hlq
  have hA := quot_alloc_le hnb hla' hlb hla hlq
  obtain ⟨Pa, hPa⟩ : ∃ p, y.regs pvr = p := ⟨_, rfl⟩
  obtain ⟨Pb, hPb⟩ : ∃ p, y.regs pwr = p := ⟨_, rfl⟩
  rw [hPa] at ha
  rw [hPb] at hb
  unfold quotCeil
  wram_exec [hPa, hybeta, hyF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  wram_call (IntNeg.exec hw (y₁.comap (natBank (k := 20) (n := 78) (by norm_num)))
    (z := a) (f := F)
    (by show y₁.regs nBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs nFrontier = F; subst hy₁; wram_simp [hyF])
    (by show IntAt w y₁.mem (y₁.regs nPa) a F; rw [em₁]; subst hy₁; wram_simp [hPa]; exact ha)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hint₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs nFrontier = F' := ⟨_, rfl⟩
  replace hres₂ : y₂.regs nRes = F := hres₂
  replace hint₂ : IntAt w y₂.mem F (-a) F₂ := hF₂ ▸ hint₂
  replace hhi₂ : F₂ ≤ F + IntNeg.alloc (digitLen w a.natAbs) := hF₂ ▸ hhi₂
  have hm₂ : ∀ a' < F, y₂.mem a' = y.mem a' := fun a' ha' => by rw [hmem₂ a' ha', em₁]
  have g₂ : ∀ q : Fin 78, 62 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hFF₂ : F < F₂ := hint₂.lt
  have k₂pwr : y₂.regs pwr = Pb := by rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hPb]
  have k₂beta : y₂.regs beta = radix w := by rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hybeta]
  have k₂half : y₂.regs half = w / 2 := by rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hyhalf]
  have hb₂ : IntAt w y₂.mem Pb b F₂ := (hb.mono_mem fun a' ha' => hm₂ a' ha').mono hFF₂.le
  wram_exec [hres₂, hF₂, k₂pwr, k₂beta, k₂half]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (IntDiv.exec hw (y₃.comap (natBank (k := 45) (n := 78) (by norm_num)))
    (z := -a) (d := b) (f := F₂)
    (by show y₃.regs dBeta = radix w; subst hy₃; wram_simp [k₂beta])
    (by show y₃.regs dHalf = w / 2; subst hy₃; wram_simp [k₂half])
    (by show y₃.regs dFrontier = F₂; subst hy₃; wram_simp)
    (by show IntAt w y₃.mem (y₃.regs dPa) (-a) F₂; rw [em₃]; subst hy₃; wram_simp
        exact hint₂)
    (by show IntAt w y₃.mem (y₃.regs dPb) b F₂; rw [em₃]; subst hy₃; wram_simp [k₂pwr]
        exact hb₂)
    hb0 (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hr₄, hR₄, hQ₄, hF₄, hm₄, -, -, -, -⟩, hout₄⟩
  obtain ⟨Q₄, hQ₄e⟩ : ∃ p, y₄.regs dResq = p := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs dFrontier = F' := ⟨_, rfl⟩
  have hFQ : F₂ < Q₄ := by
    have h₁ : F₂ ≤ y₄.regs (natBank (k := 45) (n := 78) (by norm_num) IntDiv.resr) := hr₄
    have h₂ : y₄.regs (natBank (k := 45) (n := 78) (by norm_num) IntDiv.resr) <
        y₄.regs dResq := hR₄.lt
    omega
  replace hQ₄ : IntAt w y₄.mem Q₄ ((-a) / b) F₄ := hQ₄e ▸ hF₄e ▸ hQ₄
  replace hF₄ : F₄ ≤ F₂ + IntDiv.alloc (Nat.log 2 (-a).natAbs + 1) (digitLen w (-a).natAbs)
      (digitLen w b.natAbs) := hF₄e ▸ hF₄
  have hQF : Q₄ < F₄ := hQ₄.lt
  have hm₄' : ∀ a' < F₂, y₄.mem a' = y₂.mem a' := fun a' ha' => by rw [hm₄ a' ha', em₃]
  have g₄ : ∀ q : Fin 78, 62 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ (le_trans (by norm_num) hq))
  have k₄beta : y₄.regs beta = radix w := by
    rw [g₄ _ (by decide)]; subst hy₃; wram_simp [k₂beta]
  wram_exec [hQ₄e, hF₄e, k₄beta]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  wram_call (IntNeg.exec hw (y₅.comap (natBank (k := 20) (n := 78) (by norm_num)))
    (z := (-a) / b) (f := F₄)
    (by show y₅.regs nBeta = radix w; subst hy₅; wram_simp [k₄beta])
    (by show y₅.regs nFrontier = F₄; subst hy₅; wram_simp)
    (by show IntAt w y₅.mem (y₅.regs nPa) _ F₄; rw [em₅]; subst hy₅; wram_simp; exact hQ₄)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hres₆, hint₆, hhi₆, hmem₆, -, -⟩, hout₆⟩
  obtain ⟨F₆, hF₆⟩ : ∃ F', y₆.regs nFrontier = F' := ⟨_, rfl⟩
  replace hres₆ : y₆.regs nRes = F₄ := hres₆
  replace hint₆ : IntAt w y₆.mem F₄ (-((-a) / b)) F₆ := hF₆ ▸ hint₆
  replace hhi₆ : F₆ ≤ F₄ + IntNeg.alloc (digitLen w ((-a) / b).natAbs) := hF₆ ▸ hhi₆
  have hm₆' : ∀ a' < F₄, y₆.mem a' = y₄.mem a' := fun a' ha' => by rw [hmem₆ a' ha', em₅]
  have g₆ : ∀ q : Fin 78, 62 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq =>
    hout₆ q (natBank_ne _ (le_trans (by norm_num) hq))
  have hF₄F₆ : F₄ < F₆ := hint₆.lt
  wram_exec [hres₆, hF₆]
  refine ⟨by wram_simp; exact hint₆, by wram_simp; omega, by wram_simp; omega,
    fun a' ha' => ?_, fun q hq b₁ b₂ b₃ => ?_⟩
  · wram_simp
    rw [hm₆' a' (by omega), hm₄' a' (by omega), hm₂ a' ha']
  · obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, -⟩ := bank_ne hq
    wram_simp
    rw [g₆ q hq]
    subst hy₅
    wram_simp
    rw [g₄ q hq]
    subst hy₃
    wram_simp
    rw [g₂ q hq]
    subst hy₁
    wram_simp

/-- **The multiplier chosen by the flag**: the integer `hnfModStepQuot flag a b` at `pqq`. -/
private theorem quot_exec {w : ℕ} (hw : 2 ≤ w) {d K F flg : ℕ} (hK : Nat.log 2 d + 1 = K)
    {a b : ℤ} (y : Data 78) (hyfl : y.regs flag = flg) (hyz : y.regs zero = 0)
    (hybeta : y.regs beta = radix w) (hyhalf : y.regs half = w / 2)
    (hyF : y.regs frontier = F) (ha : IntAt w y.mem (y.regs pvr) a F)
    (hb : IntAt w y.mem (y.regs pwr) b F) (hb0 : b ≠ 0) (haD : a.natAbs ≤ d)
    (hbD : b.natAbs ≤ d) (hfit : Fits w (F + quotAlloc K)) :
    ∃ z, ExecWithin w quot y z (quotTime K + 2) ∧
      IntAt w z.mem (z.regs pqq) (hnfModStepQuot flg a b) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧ z.regs frontier ≤ F + quotAlloc K ∧
      (∀ a' < F, z.mem a' = y.mem a') ∧
      ∀ q : Fin 78, 62 ≤ q.val → q ≠ pqq → q ≠ tmp → q ≠ frontier → z.regs q = y.regs q := by
  unfold quot
  by_cases h : flg = 0
  · obtain ⟨z, hz, h₁, h₂, h₃, h₄, h₅⟩ :=
      quotFloor_exec hw hK y hybeta hyhalf hyF ha hb hb0 haD hbD hfit
    refine ⟨z, (hz.branch_pos (by rw [Cond.holds_eq, hyfl, hyz, h])).mono (by omega), ?_, h₂,
      h₃, h₄, h₅⟩
    rw [hnfModStepQuot, ite_eq_left h]
    exact h₁
  · obtain ⟨z, hz, h₁, h₂, h₃, h₄, h₅⟩ :=
      quotCeil_exec hw hK y hybeta hyhalf hyF ha hb hb0 haD hbD hfit
    refine ⟨z, hz.branch_neg (by rw [Cond.holds_eq, hyfl, hyz]; exact h), ?_, h₂, h₃, h₄, h₅⟩
    rw [hnfModStepQuot, ite_eq_right h]
    exact h₁

/-! #### The step -/

/-- **One step on the word RAM.** For columns `v` at `pv` and `w` at `pw` and the modulus `d > 0`
at `pd`, below the frontier `f`, with entries at most `d` in absolute value, a row `r` in `rr` with
`0 ≤ v_r` and `0 < w_r`, and a flag in `flag`, the program writes the column
`Algorithm.hnfModColOp d r (hnfModStepQuot flag v_r w_r) v w` at an address in `res`, within
`time k K` instructions and `alloc k K` cells, `K = ⌊log₂ d⌋ + 1`. Memory below `f` and the input
registers are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 78) {d f flg : ℕ} {r : Fin k} {v u : Vector ℤ k}
    (hd0 : 0 < d) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hk : x.regs kk = k) (hr : x.regs rr = r)
    (hfl : x.regs flag = flg) (hv : HnfModColAt w x.mem (x.regs pv) v f)
    (hu : HnfModColAt w x.mem (x.regs pw) u f) (hdd : IntAt w x.mem (x.regs pd) (d : ℤ) f)
    (hvD : ∀ (s : ℕ) (hs : s < k), v[s].natAbs ≤ d)
    (huD : ∀ (s : ℕ) (hs : s < k), u[s].natAbs ≤ d) (hvr : 0 ≤ v[r]) (hur : 0 < u[r])
    (hfit : Fits w (f + alloc k (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w program x y (time k (Nat.log 2 d + 1)) ∧
      HnfModColAt w y.mem (y.regs res)
        (Algorithm.hnfModColOp d r (hnfModStepQuot flg v[r] u[r]) v u) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc k (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs kk = k ∧ y.regs rr = r ∧ y.regs flag = flg ∧ y.regs pv = x.regs pv ∧
      y.regs pw = x.regs pw ∧ y.regs pd = x.regs pd := by
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 d + 1 = K := ⟨_, rfl⟩
  rw [hK] at hfit ⊢
  unfold alloc at hfit ⊢
  unfold time
  obtain ⟨Pv, hPv⟩ : ∃ p, x.regs pv = p := ⟨_, rfl⟩
  obtain ⟨Pw, hPw⟩ : ∃ p, x.regs pw = p := ⟨_, rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ p, x.regs pd = p := ⟨_, rfl⟩
  rw [hPv] at hv ⊢
  rw [hPw] at hu ⊢
  rw [hPd] at hdd ⊢
  have hrk := r.isLt
  have hvr' : v[r] = v[(r : ℕ)] := Fin.getElem_fin v r hrk
  have hur' : u[r] = u[(r : ℕ)] := Fin.getElem_fin u r hrk
  have hvrD : v[r].natAbs ≤ d := by rw [hvr']; exact hvD r hrk
  have hurD : u[r].natAbs ≤ d := by rw [hur']; exact huD r hrk
  have hvri : IntAt w x.mem (x.mem (Pv + r)) v[r] f := by rw [hvr']; exact hv.2 r hrk
  have huri : IntAt w x.mem (x.mem (Pw + r)) u[r] f := by rw [hur']; exact hu.2 r hrk
  have hPvr : Pv + r < f := by have := hv.1; omega
  have hPwr : Pw + r < f := by have := hu.1; omega
  have hfv : Fits w (Pv + r) := hfit.of_le (by omega)
  have hfw : Fits w (Pw + r) := hfit.of_le (by omega)
  have hvrd : v[r] ≤ (d : ℤ) := by
    have h1 : ((v[r].natAbs : ℕ) : ℤ) = v[r] := Int.natAbs_of_nonneg hvr
    have h2 : ((v[r].natAbs : ℕ) : ℤ) ≤ (d : ℤ) := by exact_mod_cast hvrD
    omega
  have hq := hnfModStepQuot_mem (flag := flg) hvr hvrd hur
  have hqD : (hnfModStepQuot flg v[r] u[r]).natAbs ≤ d := by
    have h1 : (((hnfModStepQuot flg v[r] u[r]).natAbs : ℕ) : ℤ) = hnfModStepQuot flg v[r] u[r] :=
      Int.natAbs_of_nonneg hq.1
    have h2 : (((hnfModStepQuot flg v[r] u[r]).natAbs : ℕ) : ℤ) ≤ (d : ℤ) := by omega
    exact_mod_cast h2
  unfold program
  wram_exec [hPv, hr, hPw]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (quot_exec hw hK (F := f) (flg := flg) (a := v[r]) (b := u[r]) y₁
    (by subst hy₁; wram_simp [hfl])
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp [hbeta]) (by subst hy₁; wram_simp [hhalf])
    (by subst hy₁; wram_simp [hf])
    (by rw [em₁]; subst hy₁; wram_simp; exact hvri)
    (by rw [em₁]; subst hy₁; wram_simp; exact huri) hur.ne' hvrD hurD (hfit.of_le (by omega)))
    with y₂ ⟨hq₂, hF₂, hF₂', hm₂, hr₂⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ p, y₂.regs pqq = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hQ₂, hF₂e] at hq₂
  rw [hF₂e] at hF₂ hF₂'
  have hm₂' : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have k₂ : ∀ q : Fin 78, 62 ≤ q.val → q ≠ pqq → q ≠ tmp → q ≠ frontier → q ≠ zero →
      q ≠ addr → q ≠ pvr → q ≠ pwr → y₂.regs q = x.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇
    rw [hr₂ q hq b₁ b₂ b₃]
    subst hy₁
    wram_simp
  have k₂pv : y₂.regs pv = Pv := by
    rw [k₂ pv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hPv]
  have k₂pw : y₂.regs pw = Pw := by
    rw [k₂ pw (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hPw]
  have k₂pd : y₂.regs pd = Pd := by
    rw [k₂ pd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hPd]
  have k₂rr : y₂.regs rr = r := by
    rw [k₂ rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hr]
  have k₂kk : y₂.regs kk = k := by
    rw [k₂ kk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hk]
  have k₂beta : y₂.regs beta = radix w := by
    rw [k₂ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hbeta]
  have k₂half : y₂.regs half = w / 2 := by
    rw [k₂ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hhalf]
  have k₂fl : y₂.regs flag = flg := by
    rw [k₂ flag (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hfl]
  wram_exec [k₂pv, k₂pw, hQ₂, k₂pd, k₂rr, k₂kk, k₂beta, k₂half, hF₂e]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have hF₂f : f ≤ F₂ := hF₂
  have hcop := HNFModColOpW.exec hw (y₃.comap (natBank (k := 62) (n := 78) (by norm_num)))
    (d := d) (f := F₂) (r := r) (qv := hnfModStepQuot flg v[r] u[r]) (v := v) (u := u) hd0
    (by show y₃.regs cBeta = radix w; subst hy₃; wram_simp [k₂beta])
    (by show y₃.regs cHalf = w / 2; subst hy₃; wram_simp [k₂half])
    (by show y₃.regs cFrontier = F₂; subst hy₃; wram_simp)
    (by show y₃.regs cKk = k; subst hy₃; wram_simp [k₂kk])
    (by show y₃.regs cRr = r; subst hy₃; wram_simp [k₂rr])
    (by show HnfModColAt w y₃.mem (y₃.regs cPv) v F₂; rw [em₃]; subst hy₃; wram_simp [k₂pv]
        exact (hv.mono_mem hm₂').mono hF₂f)
    (by show HnfModColAt w y₃.mem (y₃.regs cPw) u F₂; rw [em₃]; subst hy₃; wram_simp [k₂pw]
        exact (hu.mono_mem hm₂').mono hF₂f)
    (by show IntAt w y₃.mem (y₃.regs cPq) _ F₂; rw [em₃]; subst hy₃; wram_simp; exact hq₂)
    (by show IntAt w y₃.mem (y₃.regs cPd) _ F₂; rw [em₃]; subst hy₃; wram_simp [k₂pd]
        exact (hdd.mono_mem hm₂').mono hF₂f)
    hvD huD hqD (by rw [hK]; exact hfit.of_le (by omega))
  rw [hK] at hcop
  wram_call hcop renamed (natBank_injective _) with y₄
      ⟨⟨hres₄, hcol₄, hF₄, hF₄', hm₄, -, -, -, -, -, -, -, -⟩, hout₄⟩
  obtain ⟨R₄, hR₄⟩ : ∃ p, y₄.regs cRes = p := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄e⟩ : ∃ F', y₄.regs cFrontier = F' := ⟨_, rfl⟩
  replace hcol₄ : HnfModColAt w y₄.mem R₄
      (Algorithm.hnfModColOp d r (hnfModStepQuot flg v[r] u[r]) v u) F₄ := by
    have h : HnfModColAt w y₄.mem (y₄.regs cRes)
        (Algorithm.hnfModColOp d r (hnfModStepQuot flg v[r] u[r]) v u) (y₄.regs cFrontier) := by
      rw [show y₄.regs cRes = F₂ from hres₄]
      exact hcol₄
    rw [hR₄, hF₄e] at h
    exact h
  replace hF₄ : F₂ ≤ F₄ := hF₄e ▸ hF₄
  replace hF₄' : F₄ ≤ F₂ + HNFModColOpW.alloc k K := hF₄e ▸ hF₄'
  have hm₄' : ∀ a < F₂, y₄.mem a = y₂.mem a := fun a ha => by rw [hm₄ a ha, em₃]
  have g₄ : ∀ q : Fin 78, 62 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have hthru : ∀ q : Fin 78, 62 ≤ q.val → q ≠ pqq → q ≠ tmp → q ≠ frontier → q ≠ zero →
      q ≠ addr → q ≠ pvr → q ≠ pwr → y₄.regs q = x.regs q := by
    intro q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, c₁₅, c₁₆, c₁₇⟩ :=
      bank_ne hq
    rw [g₄ q hq]
    subst hy₃
    wram_simp
    exact k₂ q hq b₁ b₂ b₃ b₄ b₅ b₆ b₇
  wram_exec [hR₄, hF₄e]
  refine ⟨by wram_simp; exact hcol₄, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hm₄' a (by omega), hm₂' a ha]
  all_goals wram_simp
  all_goals rw [hthru _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  exacts [hbeta, hhalf, hk, hr, hfl, hPv, hPw, hPd]

/-- `HNFModStepW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 78 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {d f flg : ℕ} {r : Fin k} {v u : Vector ℤ k} (hd0 : 0 < d)
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hk : x.regs (g kk) = k) (hr : x.regs (g rr) = r)
    (hfl : x.regs (g flag) = flg) (hv : HnfModColAt w x.mem (x.regs (g pv)) v f)
    (hu : HnfModColAt w x.mem (x.regs (g pw)) u f)
    (hdd : IntAt w x.mem (x.regs (g pd)) (d : ℤ) f)
    (hvD : ∀ (s : ℕ) (hs : s < k), v[s].natAbs ≤ d)
    (huD : ∀ (s : ℕ) (hs : s < k), u[s].natAbs ≤ d) (hvr : 0 ≤ v[r]) (hur : 0 < u[r])
    (hfit : Fits w (f + alloc k (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time k (Nat.log 2 d + 1)) ∧
      HnfModColAt w y.mem (y.regs (g res))
        (Algorithm.hnfModColOp d r (hnfModStepQuot flg v[r] u[r]) v u) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc k (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g kk) = k ∧ y.regs (g rr) = r ∧ y.regs (g flag) = flg ∧
      y.regs (g pv) = x.regs (g pv) ∧ y.regs (g pw) = x.regs (g pw) ∧
      y.regs (g pd) = x.regs (g pd) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hd0 hbeta hhalf hf hk hr hfl hv hu hdd hvD
      huD hvr hur hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

end HNFModStepW

/-! ### Euclid's loop on the word RAM -/

namespace HNFModEuclidW

/-- The column `v` of `HNFModStepW` (bank register `HNFModStepW.pv`). -/
abbrev sPv : Fin 92 := 62
/-- The column `w` of `HNFModStepW` (bank register `HNFModStepW.pw`). -/
abbrev sPw : Fin 92 := 63
/-- The modulus of `HNFModStepW` (bank register `HNFModStepW.pd`). -/
abbrev sPd : Fin 92 := 64
/-- The row of `HNFModStepW` (bank register `HNFModStepW.rr`). -/
abbrev sRr : Fin 92 := 65
/-- The number of rows of `HNFModStepW` (bank register `HNFModStepW.kk`). -/
abbrev sKk : Fin 92 := 66
/-- The flag of `HNFModStepW` (bank register `HNFModStepW.flag`). -/
abbrev sFlag : Fin 92 := 67
/-- The radix of `HNFModStepW` (bank register `HNFModStepW.beta`). -/
abbrev sBeta : Fin 92 := 68
/-- The half width of `HNFModStepW` (bank register `HNFModStepW.half`). -/
abbrev sHalf : Fin 92 := 69
/-- The frontier of `HNFModStepW` (bank register `HNFModStepW.frontier`). -/
abbrev sFrontier : Fin 92 := 70
/-- The new column of `HNFModStepW` (bank register `HNFModStepW.res`). -/
abbrev sRes : Fin 92 := 71
/-- Input and output: the first column `u`. -/
abbrev pu : Fin 92 := 78
/-- Input and output: the second column `x`. -/
abbrev px : Fin 92 := 79
/-- Input: the row `i` (preserved). -/
abbrev ii : Fin 92 := 80
/-- Input: the number `k` of rows (preserved). -/
abbrev kk : Fin 92 := 81
/-- Input: the modulus `d` (preserved). -/
abbrev pd : Fin 92 := 82
/-- The radix (preserved). -/
abbrev beta : Fin 92 := 83
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 92 := 84
/-- The frontier. -/
abbrev frontier : Fin 92 := 85
/-- Constant zero, also the flag of Euclid's step. -/
abbrev zero : Fin 92 := 86
/-- Constant one. -/
abbrev one : Fin 92 := 87
/-- The number of iterations so far. -/
abbrev cnt : Fin 92 := 88
/-- The digit count of the row-`i` entry of the second column. -/
abbrev len : Fin 92 := 89
/-- Address scratch. -/
abbrev addr : Fin 92 := 90
/-- Scratch. -/
abbrev tmp : Fin 92 := 91

/-- One iteration: Euclid's step (`HNFModStepW` with the flag `0`) on `(u, x)`, the new pair
`(x, step)`, and the digit count of its new row-`i` entry. -/
def body : Code .standard 92 := ram[
  sPv ← pu; sPw ← px; sPd ← pd; sRr ← ii; sKk ← kk; sFlag ← zero; sBeta ← beta; sHalf ← half;
  sFrontier ← frontier;
  ⟪HNFModStepW.program.rename (natBank (by norm_num))⟫;
  pu ← px; px ← sRes; frontier ← sFrontier; cnt ← cnt + one;
  addr ← px + ii; tmp ← *addr; tmp ← tmp + one; len ← *tmp ]

/-- The loop, while the row-`i` entry of the second column is nonzero. -/
def loop : Code .standard 92 := .loop (.lt zero len) body

/-- **Euclid's loop** `Algorithm.hnfModEuclid d i u x` on the columns in `pu` and `px`. -/
def program : Code .standard 92 := ram[
  zero ← #0; one ← #1; cnt ← #0;
  addr ← px + ii; tmp ← *addr; tmp ← tmp + one; len ← *tmp;
  ⟪loop⟫ ]

/-- The instruction bound of Euclid's loop on `k` rows, for `K = ⌊log₂ d⌋ + 1`. -/
def time (k K : ℕ) : ℕ := 2 * K * (HNFModStepW.time k K + 20) + 10

/-- The cells allocated by Euclid's loop. -/
def alloc (k K : ℕ) : ℕ := 2 * K * HNFModStepW.alloc k K

/-- The fuel of Euclid's loop is `2 K`. -/
theorem hnfModFuel_eq {d K : ℕ} (hK : Nat.log 2 d + 1 = K) : Algorithm.hnfModFuel d = 2 * K := by
  rw [Algorithm.hnfModFuel, ← hK]
  ring

/-- The registers written by the loop. -/
def loopRegs : List (Fin 92) := [pu, px, frontier, cnt, len, addr, tmp]

/-- The registers at or above the bank, other than those of `loopRegs`, are those of `x₀`. -/
def Frozen (x₀ y : Data 92) : Prop :=
  ∀ q : Fin 92, 78 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q

/-- The invariant of Euclid's loop: after `t ≤ hnfModFuel d` iterations, the registers `pu` and
`px` point to the columns of the `t`-th iterate, and `len` holds the digit count of its row-`i`
entry. -/
def LoopInv (w d : ℕ) (i : Fin k) (u v : Vector ℤ k) (f E : ℕ) (M₀ : ℕ → ℕ) (x₀ : Data 92)
    (y : Data 92) : Prop :=
  ∃ t, t ≤ Algorithm.hnfModFuel d ∧ y.regs cnt = t ∧
    HnfModColAt w y.mem (y.regs pu) ((Algorithm.hnfModEuclidIter d i)^[t] (u, v)).1
      (y.regs frontier) ∧
    HnfModColAt w y.mem (y.regs px) ((Algorithm.hnfModEuclidIter d i)^[t] (u, v)).2
      (y.regs frontier) ∧
    y.regs len = digitLen w (((Algorithm.hnfModEuclidIter d i)^[t] (u, v)).2[i]).natAbs ∧
    f ≤ y.regs frontier ∧ y.regs frontier ≤ f + t * E ∧ (∀ a < f, y.mem a = M₀ a) ∧
    Frozen x₀ y

/-- The digit count of an entry, read from its block. -/
theorem len_eq {w : ℕ} {m : ℕ → ℕ} {p : ℕ} {z : ℤ} {f : ℕ} (h : IntAt w m p z f) :
    m (p + 1) = digitLen w z.natAbs :=
  h.2.1.1

/-- **One iteration of Euclid's loop.** -/
private theorem body_step {w : ℕ} (hw : 2 ≤ w) {d f K : ℕ} (hK : Nat.log 2 d + 1 = K)
    {i : Fin k} {u v : Vector ℤ k} {M₀ : ℕ → ℕ} {x₀ : Data 92} (hd0 : 0 < d)
    (hu : Algorithm.HnfModRed d i u) (hv : Algorithm.HnfModRed d i v) (hpos : 0 < u[i])
    (hx₀ii : x₀.regs ii = i) (hx₀kk : x₀.regs kk = k) (hx₀zero : x₀.regs zero = 0)
    (hx₀one : x₀.regs one = 1) (hx₀beta : x₀.regs beta = radix w)
    (hx₀half : x₀.regs half = w / 2) (hdd : IntAt w M₀ (x₀.regs pd) (d : ℤ) f)
    (hfit : Fits w (f + 2 * K * HNFModStepW.alloc k K)) (y : Data 92)
    (hy : LoopInv w d i u v f (HNFModStepW.alloc k K) M₀ x₀ y)
    (hc : (Cond.lt zero len).Holds y) :
    ∃ z, ExecWithin w body y z (HNFModStepW.time k K + 17) ∧
      LoopInv w d i u v f (HNFModStepW.alloc k K) M₀ x₀ z ∧
      Algorithm.hnfModFuel d - z.regs cnt < Algorithm.hnfModFuel d - y.regs cnt := by
  obtain ⟨t, ht, hcnt, hpu, hpx, hlen, hfF, hFf, hM, hfz⟩ := hy
  set st := (Algorithm.hnfModEuclidIter d i)^[t] (u, v) with hst
  have hfuel := hnfModFuel_eq hK
  have hzero : y.regs zero = 0 := (hfz zero (by decide) (by decide)).trans hx₀zero
  have hxi : st.2[i] ≠ 0 := by
    intro h0
    rw [Cond.holds_lt, hzero, hlen, h0, Int.natAbs_zero, digitLen_zero] at hc
    exact absurd hc (lt_irrefl 0)
  have htf : t < Algorithm.hnfModFuel d := by
    rcases lt_or_eq_of_le ht with h | h
    · exact h
    · exfalso
      apply hxi
      have hE := Algorithm.hnfModEuclid_snd_get_self (d := d) (i := i) (u := u) (x := v)
        hpos.le hv.get_self.1 hv.get_self.2
      rw [Algorithm.hnfModEuclid, ← h] at hE
      exact hE
  obtain ⟨hr₁, hr₂, hp₁⟩ := Algorithm.hnfModEuclidIter_iterate_red hd0 hu hv hpos t
  rw [← hst] at hr₁ hr₂ hp₁
  have hx₂ : 0 < st.2[i] := lt_of_le_of_ne hr₂.get_self.1 (Ne.symm hxi)
  have hD₁ : ∀ (s : ℕ) (hs : s < k), st.1[s].natAbs ≤ d := fun s hs =>
    hnfMod_natAbs_le_of_abs_le (by simpa using hr₁.abs_le ⟨s, hs⟩)
  have hD₂ : ∀ (s : ℕ) (hs : s < k), st.2[s].natAbs ≤ d := fun s hs =>
    hnfMod_natAbs_le_of_abs_le (by simpa using hr₂.abs_le ⟨s, hs⟩)
  obtain ⟨Fy, hFy⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFy] at hpu hpx hfF hFf
  obtain ⟨Pu, hPu⟩ : ∃ p, y.regs pu = p := ⟨_, rfl⟩
  obtain ⟨Px, hPx⟩ : ∃ p, y.regs px = p := ⟨_, rfl⟩
  rw [hPu] at hpu
  rw [hPx] at hpx
  have hyii : y.regs ii = i := (hfz ii (by decide) (by decide)).trans hx₀ii
  have hykk : y.regs kk = k := (hfz kk (by decide) (by decide)).trans hx₀kk
  have hyone : y.regs one = 1 := (hfz one (by decide) (by decide)).trans hx₀one
  have hybeta : y.regs beta = radix w := (hfz beta (by decide) (by decide)).trans hx₀beta
  have hyhalf : y.regs half = w / 2 := (hfz half (by decide) (by decide)).trans hx₀half
  have hypd : y.regs pd = x₀.regs pd := hfz pd (by decide) (by decide)
  have hE1 : 0 < HNFModStepW.alloc k K := by
    unfold HNFModStepW.alloc HNFModStepW.quotAlloc; positivity
  have hnext : (t + 1) * HNFModStepW.alloc k K ≤ 2 * K * HNFModStepW.alloc k K := by
    rw [← hfuel]; exact Nat.mul_le_mul_right _ htf
  have hstepE : (t + 1) * HNFModStepW.alloc k K = t * HNFModStepW.alloc k K +
      HNFModStepW.alloc k K := by ring
  have hfuelE : 2 * K ≤ 2 * K * HNFModStepW.alloc k K := Nat.le_mul_of_pos_right _ hE1
  have hft : Fits w (t + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hPu, hPx, hypd, hyii, hykk, hzero, hybeta, hyhalf, hFy]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hstep := HNFModStepW.exec hw (y₁.comap (natBank (k := 78) (n := 92) (by norm_num)))
    (d := d) (f := Fy) (flg := 0) (r := i) (v := st.1) (u := st.2) hd0
    (by show y₁.regs sBeta = radix w; subst hy₁; wram_simp [hybeta])
    (by show y₁.regs sHalf = w / 2; subst hy₁; wram_simp [hyhalf])
    (by show y₁.regs sFrontier = Fy; subst hy₁; wram_simp [hFy])
    (by show y₁.regs sKk = k; subst hy₁; wram_simp [hykk])
    (by show y₁.regs sRr = i; subst hy₁; wram_simp [hyii])
    (by show y₁.regs sFlag = 0; subst hy₁; wram_simp [hzero])
    (by show HnfModColAt w y₁.mem (y₁.regs sPv) st.1 Fy; rw [em₁]; subst hy₁; wram_simp
        exact hpu)
    (by show HnfModColAt w y₁.mem (y₁.regs sPw) st.2 Fy; rw [em₁]; subst hy₁; wram_simp
        exact hpx)
    (by show IntAt w y₁.mem (y₁.regs sPd) (d : ℤ) Fy; rw [em₁]; subst hy₁; wram_simp [hypd]
        exact (hdd.mono_mem hM).mono hfF)
    hD₁ hD₂ hp₁.le hx₂ (by rw [hK]; exact hfit.of_le (by omega))
  rw [hK] at hstep
  wram_call hstep renamed (natBank_injective _) with y₂
    ⟨⟨hcol₂, hF₂, hF₂', hm₂, -, -, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨R₂, hR₂⟩ : ∃ p, y₂.regs sRes = p := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs sFrontier = F' := ⟨_, rfl⟩
  have hnew : Algorithm.hnfModColOp d i (hnfModStepQuot 0 st.1[i] st.2[i]) st.1 st.2 =
      Algorithm.hnfModEuclidStep d i st.1 st.2 := (hnfModEuclidStep_eq_colOp d i st.1 st.2).symm
  replace hcol₂ : HnfModColAt w y₂.mem R₂ (Algorithm.hnfModEuclidStep d i st.1 st.2) F₂ := by
    rw [← hnew, ← hR₂, ← hF₂e]; exact hcol₂
  replace hF₂ : Fy ≤ F₂ := hF₂e ▸ hF₂
  replace hF₂' : F₂ ≤ Fy + HNFModStepW.alloc k K := hF₂e ▸ hF₂'
  have hm₂' : ∀ a < Fy, y₂.mem a = y.mem a := fun a ha => by rw [hm₂ a ha, em₁]
  have g₂ : ∀ q : Fin 92, 78 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : ∀ q : Fin 92, 78 ≤ q.val → y₂.regs q = y.regs q := by
    intro q hq
    have c₁ : q ≠ sPv := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₂ : q ≠ sPw := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₃ : q ≠ sPd := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₄ : q ≠ sRr := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₅ : q ≠ sKk := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₆ : q ≠ sFlag := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₇ : q ≠ sBeta := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₈ : q ≠ sHalf := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have c₉ : q ≠ sFrontier := fun h => by rw [h] at hq; exact absurd hq (by decide)
    rw [g₂ q hq]
    subst hy₁
    wram_simp
  have k₂px : y₂.regs px = Px := by rw [k₂ px (by decide), hPx]
  have k₂ii : y₂.regs ii = i := by rw [k₂ ii (by decide), hyii]
  have k₂cnt : y₂.regs cnt = t := by rw [k₂ cnt (by decide), hcnt]
  have k₂one : y₂.regs one = 1 := by rw [k₂ one (by decide), hyone]
  -- the row-`i` entry of the new column
  have hik := i.isLt
  have hcell := hcol₂.2 i hik
  obtain ⟨Pn, hPn⟩ : ∃ p, y₂.mem (R₂ + i) = p := ⟨_, rfl⟩
  rw [hPn] at hcell
  have hlenn := len_eq hcell
  have hfR : Fits w (R₂ + i) := hfit.of_le (by have := hcol₂.1; omega)
  have hfP : Fits w (Pn + 1) := hfit.of_le (by have := hcell.lt; omega)
  have hiter : Algorithm.hnfModEuclidIter d i st = (st.2, Algorithm.hnfModEuclidStep d i st.1 st.2) := by
    rw [Algorithm.hnfModEuclidIter, ite_eq_right hxi]
  have hsucc : (Algorithm.hnfModEuclidIter d i)^[t + 1] (u, v) =
      (st.2, Algorithm.hnfModEuclidStep d i st.1 st.2) := by
    rw [Function.iterate_succ_apply', ← hst, hiter]
  wram_exec [k₂px, hR₂, hF₂e, k₂cnt, k₂one, k₂ii, hPn, hlenn]
  refine ⟨⟨t + 1, by omega, by wram_simp, ?_, ?_, ?_, by wram_simp; omega,
    by wram_simp; omega, fun a ha => by wram_simp; rw [hm₂' a (by omega), hM a ha],
    fun q hq hS => ?_⟩, by wram_simp; omega⟩
  · wram_simp
    rw [hsucc]
    exact (hpx.mono_mem hm₂').mono hF₂
  · wram_simp
    rw [hsucc]
    exact hcol₂
  · wram_simp
    simp only [hsucc, Fin.getElem_fin]
  · have hS' := hS
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS'
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hS'
    wram_simp
    rw [k₂ q hq, hfz q hq hS]

/-- **Euclid's loop on the word RAM.** For columns `u` at `pu` and `x` at `px`, reduced at level
`i` (`Algorithm.HnfModRed`) with `0 < u_i`, and the modulus `d > 0` at `pd`, all below the
frontier `f`, the program leaves in `pu` and `px` the columns of `Algorithm.hnfModEuclid d i u x`,
within `time k K` instructions and `alloc k K` cells, `K = ⌊log₂ d⌋ + 1`. Memory below `f` and the
input registers `ii`, `kk`, `pd`, `beta`, `half` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 92) {d f : ℕ} {i : Fin k} {u v : Vector ℤ k}
    (hd0 : 0 < d) (hu : Algorithm.HnfModRed d i u) (hv : Algorithm.HnfModRed d i v)
    (hpos : 0 < u[i]) (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hf : x.regs frontier = f) (hk : x.regs kk = k) (hi : x.regs ii = i)
    (hpu : HnfModColAt w x.mem (x.regs pu) u f) (hpx : HnfModColAt w x.mem (x.regs px) v f)
    (hdd : IntAt w x.mem (x.regs pd) (d : ℤ) f)
    (hfit : Fits w (f + alloc k (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w program x y (time k (Nat.log 2 d + 1)) ∧
      HnfModColAt w y.mem (y.regs pu) (Algorithm.hnfModEuclid d i u v).1 (y.regs frontier) ∧
      HnfModColAt w y.mem (y.regs px) (Algorithm.hnfModEuclid d i u v).2 (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc k (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs kk = k ∧ y.regs ii = i ∧ y.regs pd = x.regs pd := by
  obtain ⟨K, hK⟩ : ∃ K, Nat.log 2 d + 1 = K := ⟨_, rfl⟩
  rw [hK] at hfit ⊢
  unfold alloc at hfit ⊢
  unfold time
  have hfuel := hnfModFuel_eq hK
  have hE1 : 0 < HNFModStepW.alloc k K := by
    unfold HNFModStepW.alloc HNFModStepW.quotAlloc; positivity
  have hik := i.isLt
  obtain ⟨Px, hPx⟩ : ∃ p, x.regs px = p := ⟨_, rfl⟩
  rw [hPx] at hpx
  have hcell := hpx.2 i hik
  obtain ⟨Pn, hPn⟩ : ∃ p, x.mem (Px + i) = p := ⟨_, rfl⟩
  rw [hPn] at hcell
  have hlenn := len_eq hcell
  have h1 : Fits w 1 := fits_one (by omega)
  have hfR : Fits w (Px + i) := hfit.of_le (by have := hpx.1; omega)
  have hfP : Fits w (Pn + 1) := hfit.of_le (by have := hcell.lt; omega)
  unfold program
  wram_exec [hPx, hi, hPn, hlenn]
  refine WP.name fun x₀ hx₀ => ?_
  have em₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have e : x₀.regs zero = 0 ∧ x₀.regs one = 1 ∧ x₀.regs ii = i ∧ x₀.regs kk = k ∧
      x₀.regs beta = radix w ∧ x₀.regs half = w / 2 ∧ x₀.regs pd = x.regs pd ∧
      x₀.regs frontier = f ∧ x₀.regs cnt = 0 ∧ x₀.regs pu = x.regs pu ∧ x₀.regs px = Px ∧
      x₀.regs len = digitLen w v[(i : ℕ)].natAbs := by
    subst hx₀
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      wram_simp [hi, hk, hbeta, hhalf, hf, hPx, hPn, hlenn]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂⟩ := e
  have hI : LoopInv w d i u v f (HNFModStepW.alloc k K) x.mem x₀ x₀ := by
    refine ⟨0, Nat.zero_le _, e₉, ?_, ?_, ?_, by rw [e₈], by rw [e₈]; omega,
      fun a _ => by rw [em₀], fun _ _ _ => rfl⟩
    · rw [e₈, e₁₀, em₀]; exact hpu
    · rw [e₈, e₁₁, em₀]; exact hpx
    · rw [e₁₂]
      simp only [Function.iterate_zero, id_eq, Fin.getElem_fin]
  obtain ⟨y, hy, hyI, hyc⟩ := ExecWithin.loop_invariant (cond := .lt zero len) (body := body)
    (T := HNFModStepW.time k K + 17)
    (LoopInv w d i u v f (HNFModStepW.alloc k K) x.mem x₀)
    (fun y => Algorithm.hnfModFuel d - y.regs cnt)
    (fun y hy hc => body_step hw hK hd0 hu hv hpos e₃ e₄ e₁ e₂ e₅ e₆ (by rw [e₇]; exact hdd)
      hfit y hy hc) hI
  rw [e₉, Nat.sub_zero, hfuel] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨t, ht, -, hypu, hypx, hylen, hyf, hyF, hyM, hyfz⟩ := hyI
  have hzero : y.regs zero = 0 := (hyfz zero (by decide) (by decide)).trans e₁
  have hx0 : ((Algorithm.hnfModEuclidIter d i)^[t] (u, v)).2[i] = 0 := by
    rw [Cond.holds_lt, hzero, hylen, Nat.pos_iff_ne_zero, not_not,
      digitLen_eq_zero_iff hw, Int.natAbs_eq_zero] at hyc
    exact hyc
  have hstab : Algorithm.hnfModEuclid d i u v = (Algorithm.hnfModEuclidIter d i)^[t] (u, v) :=
    Algorithm.hnfModEuclidIter_iterate_stable hx0 ht
  have htK : t * HNFModStepW.alloc k K ≤ 2 * K * HNFModStepW.alloc k K := by
    rw [← hfuel]; exact Nat.mul_le_mul_right _ ht
  have hT : 2 * K * (HNFModStepW.time k K + 17 + 2) ≤ 2 * K * (HNFModStepW.time k K + 20) :=
    Nat.mul_le_mul_left _ (by omega)
  refine ⟨by omega, by rw [hstab]; exact hypu, by rw [hstab]; exact hypx, hyf, by omega, hyM,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hyfz beta (by decide) (by decide), e₅]
  · rw [hyfz half (by decide) (by decide), e₆]
  · rw [hyfz kk (by decide) (by decide), e₄]
  · rw [hyfz ii (by decide) (by decide), e₃]
  · rw [hyfz pd (by decide) (by decide), e₇]

/-- `HNFModEuclidW.exec` on renamed registers. -/
theorem exec_rename {r' w : ℕ} (g : Fin 92 → Fin r') (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r') {d f : ℕ} {i : Fin k} {u v : Vector ℤ k} (hd0 : 0 < d)
    (hu : Algorithm.HnfModRed d i u) (hv : Algorithm.HnfModRed d i v) (hpos : 0 < u[i])
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hk : x.regs (g kk) = k) (hi : x.regs (g ii) = i)
    (hpu : HnfModColAt w x.mem (x.regs (g pu)) u f)
    (hpx : HnfModColAt w x.mem (x.regs (g px)) v f)
    (hdd : IntAt w x.mem (x.regs (g pd)) (d : ℤ) f)
    (hfit : Fits w (f + alloc k (Nat.log 2 d + 1))) :
    ∃ y, ExecWithin w (program.rename g) x y (time k (Nat.log 2 d + 1)) ∧
      HnfModColAt w y.mem (y.regs (g pu)) (Algorithm.hnfModEuclid d i u v).1
        (y.regs (g frontier)) ∧
      HnfModColAt w y.mem (y.regs (g px)) (Algorithm.hnfModEuclid d i u v).2
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc k (Nat.log 2 d + 1) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g kk) = k ∧ y.regs (g ii) = i ∧ y.regs (g pd) = x.regs (g pd) ∧
      ∀ j, (∀ i', g i' ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hd0 hu hv hpos hbeta hhalf hf hk hi hpu hpx
      hdd hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end HNFModEuclidW

end ShortestVectorLIP.WordRAM
