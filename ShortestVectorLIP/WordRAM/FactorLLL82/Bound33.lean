import ShortestVectorLIP.WordRAM.FactorLLL82.NatPow2
import ShortestVectorLIP.Factoring.Algorithm

/-!
# The bound of algorithm (3.3) on the word RAM

Algorithm (3.3) of Lenstra–Lenstra–Lovász [LLL82] chooses the least `k` with
`p^{kl} > 2^{(n−1)n/2} (2(n−1) choose n−1)^{n/2} |f|^{2n−1}`; at Level F the square of the
right-hand side, for `F = |f|²`, is `Factoring.bound33 n F = 2^{(n−1)n} C(2(n−1), n−1)^n F^{2n−1}`.
This file computes it exactly on the word RAM. No numbered statement of the paper is proved here.

## The program

`Bound33W.program` (`54` registers; `NatOfWord`, `NatMul`, `NatPowW` and `ChooseW` run in the
bank `0, …, 38`): the block of the word `2` (`NatOfWord`), the power `2^{(n−1)n}` (`NatPowW`), the
coefficient `C = C(2(n−1), n−1)` (`ChooseW`) and its power `C^n` (`NatPowW`), the power
`F^{2n−1}` (`NatPowW`), and the two products (`NatMul`). Every block is fresh at the frontier.

## Costs

`2^{(n−1)n}` has at most `n² + 1` digits, `C < 2^{2n+1}` (`ChooseW.choose_lt`), so `C^n` has at
most `(2n + 1) n + 1` digits, and `F^{2n−1}` at most `2 n K_F + 1` for `F < 2^{K_F}`. The costs
`Bound33W.time n K_F` and `Bound33W.alloc n K_F` are the sums of the costs of the calls, bounded
monotonically (`NatPowW.time_mono`, `ChooseW.time_mono`, …) by costs in `n` and `K_F`, plus
constants; they are polynomial (`Bound33W.time_le_poly`, `Bound33W.alloc_le_poly`).

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

namespace Bound33W

/-! ### The program -/

/-- The word of `NatOfWord` (bank register `NatOfWord.vv`). -/
abbrev owV : Fin 54 := 0
/-- The radix of `NatOfWord` (bank register `NatOfWord.beta`). -/
abbrev owBeta : Fin 54 := 1
/-- The frontier of `NatOfWord` (bank register `NatOfWord.frontier`). -/
abbrev owFrontier : Fin 54 := 2
/-- The new block of `NatOfWord` (bank register `NatOfWord.res`). -/
abbrev owRes : Fin 54 := 3
/-- The first factor of `NatMul` (bank register `NatMul.pa`). -/
abbrev mPa : Fin 54 := 0
/-- The second factor of `NatMul` (bank register `NatMul.pb`). -/
abbrev mPb : Fin 54 := 1
/-- The radix of `NatMul` (bank register `NatMul.beta`). -/
abbrev mBeta : Fin 54 := 2
/-- The frontier of `NatMul` (bank register `NatMul.frontier`). -/
abbrev mFrontier : Fin 54 := 3
/-- The product of `NatMul` (bank register `NatMul.res`). -/
abbrev mRes : Fin 54 := 4
/-- Input: `n` (preserved). -/
abbrev nn : Fin 54 := 39
/-- Input: the address of the block of `F` (preserved). -/
abbrev pf : Fin 54 := 40
/-- The radix (preserved). -/
abbrev beta : Fin 54 := 41
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 54 := 42
/-- The frontier. -/
abbrev frontier : Fin 54 := 43
/-- Output: the address of the block of `bound33 n F`. -/
abbrev res : Fin 54 := 44
/-- Constant one. -/
abbrev one : Fin 54 := 45
/-- The address of the block of `2`. -/
abbrev ptwo : Fin 54 := 46
/-- `n − 1`. -/
abbrev tt : Fin 54 := 47
/-- The exponent or argument of the next call. -/
abbrev ex : Fin 54 := 48
/-- The address of `2^{(n−1)n}`. -/
abbrev p1 : Fin 54 := 49
/-- The address of `C(2(n−1), n−1)`. -/
abbrev pc : Fin 54 := 50
/-- The address of `C(2(n−1), n−1)^n`. -/
abbrev p2 : Fin 54 := 51
/-- The address of `F^{2n−1}`. -/
abbrev p3 : Fin 54 := 52
/-- The address of `2^{(n−1)n} C(2(n−1), n−1)^n`. -/
abbrev px : Fin 54 := 53

/-- The bank of `NatPowW`. -/
theorem h33 : 33 ≤ 54 := by norm_num
/-- The bank of `ChooseW`. -/
theorem h39 : 39 ≤ 54 := by norm_num

/-- A register outside the bank of `NatPowW`. -/
theorem nb33 (j : Fin 54) (hj : 39 ≤ j.val := by decide) : ∀ i, natBank h33 i ≠ j :=
  fun i => natBank_ne h33 (by omega) i
/-- A register outside the bank of `ChooseW`. -/
theorem nb39 (j : Fin 54) (hj : 39 ≤ j.val := by decide) : ∀ i, natBank h39 i ≠ j :=
  fun i => natBank_ne h39 (by omega) i

/-- A register at or above `39` is not one of the bank registers below `39`. -/
theorem ne_low {q i : Fin 54} (hq : 39 ≤ q.val) (hi : i.val < 39) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- **The bound `bound33 n F`**: `2^{(n−1)n}`, `C(2(n−1), n−1)^n`, `F^{2n−1}` and their product. -/
def program : Code .standard 54 := ram[
  one ← #1; owV ← #2; owBeta ← beta; owFrontier ← frontier;
  ⟪NatOfWord.program.rename (natBank (by norm_num))⟫;
  ptwo ← owRes; frontier ← owFrontier; tt ← nn - one; ex ← tt * nn;
  ⟪NatPowW.call h33 ptwo ex beta frontier p1⟫;
  ex ← tt + tt;
  ⟪ChooseW.call h39 ex tt beta half frontier pc⟫;
  ⟪NatPowW.call h33 pc nn beta frontier p2⟫;
  ex ← nn + nn; ex ← ex - one;
  ⟪NatPowW.call h33 pf ex beta frontier p3⟫;
  mPa ← p1; mPb ← p2; mBeta ← beta; mFrontier ← frontier;
  ⟪NatMul.program.rename (natBank (by norm_num))⟫;
  px ← mRes; frontier ← mFrontier;
  mPa ← px; mPb ← p3; mBeta ← beta; mFrontier ← frontier;
  ⟪NatMul.program.rename (natBank (by norm_num))⟫;
  res ← mRes; frontier ← mFrontier ]

/-- The digit bound `2 n² + n + 1` of `2^{(n−1)n}` and of `C(2(n−1), n−1)^n`. -/
def digits1 (n : ℕ) : ℕ := 2 * n * n + n + 1

/-- The digit bound `2 n K_F + 1` of `F^{2n−1}`. -/
def digits3 (n KF : ℕ) : ℕ := 2 * n * KF + 1

/-- The instruction bound, for `F < 2 ^ KF`. -/
def time (n KF : ℕ) : ℕ :=
  NatPowW.time (n * n) 2 + ChooseW.time (2 * n) n + NatPowW.time n (2 * n + 1) +
    NatPowW.time (2 * n) KF + NatMul.time (digits1 n) (digits1 n) +
    NatMul.time (2 * digits1 n) (digits3 n KF) + 100

/-- The cells allocated, for `F < 2 ^ KF` (the summand `n * n + 2 * n` bounds the words
written). -/
def alloc (n KF : ℕ) : ℕ :=
  n * n + 2 * n + 6 + NatPowW.alloc (n * n) 2 + ChooseW.alloc (2 * n) n +
    NatPowW.alloc n (2 * n + 1) + NatPowW.alloc (2 * n) KF +
    NatMul.alloc (digits1 n) (digits1 n) + NatMul.alloc (2 * digits1 n) (digits3 n KF)

/-! ### Correctness -/

/-- **The bound of (3.3) on the word RAM.** For `n` in `nn`, the block of `F < 2 ^ KF` at `pf`
below the frontier `f`, the radix in `beta` and the half width in `half`, the program writes
`bound33 n F` as a fresh block at or above `f`, leaves its address in `res` and advances the
frontier to at most `f + alloc n KF`, within `time n KF` instructions. Memory below `f`, the radix,
the half width, `nn` and `pf` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 54) {n F f KF : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hnn : x.regs nn = n) (hF : NatAt w x.mem (x.regs pf) F f) (hKF : F < 2 ^ KF)
    (hfit : Fits w (f + alloc n KF)) :
    ∃ y, ExecWithin w program x y (time n KF) ∧
      f ≤ y.regs res ∧ NatAt w y.mem (y.regs res) (bound33 n F) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc n KF ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs nn = n ∧ y.regs pf = x.regs pf := by
  obtain ⟨PF, hPF⟩ : ∃ p, x.regs pf = p := ⟨_, rfl⟩
  rw [hPF] at hF ⊢
  have hPFf : PF < f := hF.lt
  have hval : bound33 n F =
      2 ^ ((n - 1) * n) * (n - 1 + (n - 1)).choose (n - 1) ^ n * F ^ (n + n - 1) := by
    simp only [bound33, two_mul]
  -- the words written fit
  have hnn1 : (n - 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.sub_le n 1)
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hfE : Fits w ((n - 1) * n) := hfit.of_le (by unfold alloc; omega)
  have hfn1 : Fits w (n - 1) := hfit.of_le (by unfold alloc; omega)
  have hfnn : Fits w (n - 1 + (n - 1)) := hfit.of_le (by unfold alloc; omega)
  have hf2n : Fits w (n + n) := hfit.of_le (by unfold alloc; omega)
  have hf2n1 : Fits w (n + n - 1) := hfit.of_le (by unfold alloc; omega)
  -- the costs of the calls, bounded
  have hT1 := NatPowW.time_mono (K := 2) hnn1 le_rfl
  have hA1 := NatPowW.alloc_mono (K := 2) hnn1 le_rfl
  have hT2 := ChooseW.time_mono (show n - 1 + (n - 1) ≤ 2 * n by omega) (Nat.sub_le n 1)
  have hA2 := ChooseW.alloc_mono (show n - 1 + (n - 1) ≤ 2 * n by omega) (Nat.sub_le n 1)
  have hT4 := NatPowW.time_mono (K := KF) (show n + n - 1 ≤ 2 * n by omega) le_rfl
  have hA4 := NatPowW.alloc_mono (K := KF) (show n + n - 1 ≤ 2 * n by omega) le_rfl
  -- sizes
  have hC : (n - 1 + (n - 1)).choose (n - 1) < 2 ^ (2 * n + 1) :=
    lt_of_lt_of_le (ChooseW.choose_lt _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hd1 : digitLen w (2 ^ ((n - 1) * n)) ≤ digits1 n := by
    have := NatPowW.digitLen_le_of_lt hw
      (Nat.pow_lt_pow_right (show 1 < 2 by norm_num) (Nat.lt_succ_self ((n - 1) * n)))
    unfold digits1
    have : n * n ≤ 2 * n * n := by rw [Nat.mul_assoc]; omega
    omega
  have hd2 : digitLen w ((n - 1 + (n - 1)).choose (n - 1) ^ n) ≤ digits1 n := by
    have := NatPowW.digitLen_le_of_lt hw (NatPowW.pow_lt hC n)
    unfold digits1
    have : (2 * n + 1) * n = 2 * n * n + n := by ring
    omega
  have hd3 : digitLen w (F ^ (n + n - 1)) ≤ digits3 n KF := by
    have := NatPowW.digitLen_le_of_lt hw (NatPowW.pow_lt hKF (n + n - 1))
    have : KF * (n + n - 1) ≤ 2 * n * KF := by
      rw [Nat.mul_comm (2 * n)]
      exact Nat.mul_le_mul_left KF (by omega)
    unfold digits3
    omega
  have hdX : digitLen w (2 ^ ((n - 1) * n) * (n - 1 + (n - 1)).choose (n - 1) ^ n) ≤
      2 * digits1 n := by
    have := NatMul.digitLen_mul_le hw (2 ^ ((n - 1) * n)) ((n - 1 + (n - 1)).choose (n - 1) ^ n)
    omega
  have hT5 := NatPowW.natMul_time_mono hd1 hd2
  have hT6 := NatPowW.natMul_time_mono hdX hd3
  have hA5 : NatMul.alloc (digitLen w (2 ^ ((n - 1) * n)))
      (digitLen w ((n - 1 + (n - 1)).choose (n - 1) ^ n)) ≤
        NatMul.alloc (digits1 n) (digits1 n) := by
    unfold NatMul.alloc; omega
  have hA6 : NatMul.alloc
      (digitLen w (2 ^ ((n - 1) * n) * (n - 1 + (n - 1)).choose (n - 1) ^ n))
      (digitLen w (F ^ (n + n - 1))) ≤ NatMul.alloc (2 * digits1 n) (digits3 n KF) := by
    unfold NatMul.alloc; omega
  have hTo : NatOfWord.time (digitLen w 2) ≤ 31 := by
    have := digitLen_le_three hw h2; unfold NatOfWord.time; omega
  have hAo : NatOfWord.alloc (digitLen w 2) ≤ 4 := by
    have := digitLen_le_three hw h2; unfold NatOfWord.alloc; omega
  unfold program time
  wram_exec [hbeta, hf]
  -- the block of `2`
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have ev₁ : (x₁.comap (natBank (k := 10) (n := 54) (by norm_num))).regs NatOfWord.vv = 2 := by
    show x₁.regs owV = 2
    subst hx₁
    wram_simp
  have hcall := NatOfWord.exec hw (x₁.comap (natBank (k := 10) (n := 54) (by norm_num)))
    (f := f)
    (by show x₁.regs owBeta = radix w; subst hx₁; wram_simp)
    (by show x₁.regs owFrontier = f; subst hx₁; wram_simp)
    (by rw [ev₁]; exact h2) (by rw [ev₁]; exact hfit.of_le (by unfold alloc; omega))
  rw [ev₁] at hcall
  wram_call hcall renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hH₁, hlo₁, hhi₁, hmem₁, -, -⟩,
    hout₁⟩
  replace hres₁ : y₁.regs owRes = f := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs owFrontier = F' := ⟨_, rfl⟩
  replace hlo₁ : blockEnd w f 2 ≤ F₁ := hF₁ ▸ hlo₁
  replace hhi₁ : F₁ ≤ f + NatOfWord.alloc (digitLen w 2) := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have hff₁ : f < F₁ := by have := hlo₁; unfold blockEnd at this; omega
  have k₁ (q : Fin 54) (hq : 39 ≤ q.val := by decide) (b : q ≠ one := by decide) :
      y₁.regs q = x.regs q := by
    have c₁ : q ≠ owV := ne_low hq (by decide)
    have c₂ : q ≠ owBeta := ne_low hq (by decide)
    have c₃ : q ≠ owFrontier := ne_low hq (by decide)
    rw [hout₁ q (natBank_ne _ (by omega))]
    subst hx₁
    wram_simp
  have hone₁ : y₁.regs one = 1 := by
    rw [hout₁ one (natBank_ne _ (by decide))]; subst hx₁; wram_simp
  wram_exec [hres₁, hF₁, k₁ nn, hnn, hone₁]
  -- `2 ^ ((n - 1) n)`
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (NatPowW.call_exec h33 (nb33 ex) (nb33 beta) (nb33 frontier) (nb33 p1) (by decide)
    hw x₂ (A := 2) (f := F₁) (e := (n - 1) * n) (K := 2)
    (by subst hx₂; wram_simp [k₁ beta, hbeta]) (by subst hx₂; wram_simp)
    (by rw [em₂]; subst hx₂; wram_simp; exact ⟨hH₁, hlo₁⟩) (by subst hx₂; wram_simp)
    (by norm_num) (hfit.of_le (by unfold alloc; omega)))
    with y₂ ⟨hlo₂, hP₂, hflo₂, hhi₂, hm₂, hr₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₂] at hP₂ hflo₂ hhi₂
  obtain ⟨P1, hP1⟩ : ∃ p, y₂.regs p1 = p := ⟨_, rfl⟩
  rw [hP1] at hlo₂ hP₂
  have k₂ (q : Fin 54) (hq : 39 ≤ q.val := by decide) (b₁ : q ≠ p1 := by decide)
      (b₂ : q ≠ frontier := by decide) : y₂.regs q = x₂.regs q := hr₂ q (nb33 q hq) b₁ b₂
  have hP1F₂ := hP₂.lt
  have htt₂ : y₂.regs tt = n - 1 := by rw [k₂ tt]; subst hx₂; wram_simp
  have hbeta₂ : y₂.regs beta = radix w := by rw [k₂ beta]; subst hx₂; wram_simp [k₁ beta, hbeta]
  have hhalf₂ : y₂.regs half = w / 2 := by rw [k₂ half]; subst hx₂; wram_simp [k₁ half, hhalf]
  have hnn₂ : y₂.regs nn = n := by rw [k₂ nn]; subst hx₂; wram_simp [k₁ nn, hnn]
  have hpf₂ : y₂.regs pf = PF := by rw [k₂ pf]; subst hx₂; wram_simp [k₁ pf, hPF]
  have hone₂ : y₂.regs one = 1 := by rw [k₂ one]; subst hx₂; wram_simp [hone₁]
  wram_exec [htt₂]
  -- `C(2(n − 1), n − 1)`
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (ChooseW.call_exec h39 (nb39 tt) (nb39 beta) (nb39 half) (nb39 frontier) (nb39 pc)
    (by decide) hw x₃ (N := n - 1 + (n - 1)) (K := n - 1) (f := F₂)
    (by subst hx₃; wram_simp [hbeta₂]) (by subst hx₃; wram_simp [hhalf₂])
    (by subst hx₃; wram_simp [hF₂]) (by subst hx₃; wram_simp)
    (by subst hx₃; wram_simp [htt₂]) (hfit.of_le (by unfold alloc; omega)))
    with y₃ ⟨hlo₃, hC₃, hflo₃, hhi₃, hm₃, hr₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₃] at hC₃ hflo₃ hhi₃
  have k₃ (q : Fin 54) (hq : 39 ≤ q.val := by decide) (b₁ : q ≠ pc := by decide)
      (b₂ : q ≠ frontier := by decide) : y₃.regs q = x₃.regs q := hr₃ q (nb39 q hq) b₁ b₂
  -- `C(2(n − 1), n − 1) ^ n`
  wram_exec
  wram_call (NatPowW.call_exec h33 (nb33 nn) (nb33 beta) (nb33 frontier) (nb33 p2) (by decide)
    hw y₃ (A := (n - 1 + (n - 1)).choose (n - 1)) (f := F₃) (e := n) (K := 2 * n + 1)
    (by rw [k₃ beta]; subst hx₃; wram_simp [hbeta₂]) hF₃ hC₃
    (by rw [k₃ nn]; subst hx₃; wram_simp [hnn₂]) hC (hfit.of_le (by unfold alloc; omega)))
    with y₄ ⟨hlo₄, hP₄, hflo₄, hhi₄, hm₄, hr₄⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₄] at hP₄ hflo₄ hhi₄
  obtain ⟨P2, hP2⟩ : ∃ p, y₄.regs p2 = p := ⟨_, rfl⟩
  rw [hP2] at hlo₄ hP₄
  have k₄ (q : Fin 54) (hq : 39 ≤ q.val := by decide) (b₁ : q ≠ p2 := by decide)
      (b₂ : q ≠ frontier := by decide) (b₃ : q ≠ pc := by decide) (b₄ : q ≠ ex := by decide) :
      y₄.regs q = y₂.regs q := by
    rw [hr₄ q (nb33 q hq) b₁ b₂, k₃ q hq b₃ b₂]
    subst hx₃
    wram_simp
  have hnn₄ : y₄.regs nn = n := by rw [k₄ nn, hnn₂]
  have hone₄ : y₄.regs one = 1 := by rw [k₄ one, hone₂]
  wram_exec [hnn₄, hone₄]
  -- `F ^ (2 n − 1)`
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  have hFy : NatAt w x₅.mem PF F F₄ := by
    rw [em₅]
    refine (hF.mono_mem fun a ha => ?_).mono (by omega)
    rw [hm₄ a (by omega), hm₃ a (by omega), em₃, hm₂ a (by omega), em₂, hm₁ a ha]
  wram_call (NatPowW.call_exec h33 (nb33 ex) (nb33 beta) (nb33 frontier) (nb33 p3) (by decide)
    hw x₅ (A := F) (f := F₄) (e := n + n - 1) (K := KF)
    (by subst hx₅; wram_simp [k₄ beta, hbeta₂]) (by subst hx₅; wram_simp [hF₄])
    (by subst hx₅; wram_simp [k₄ pf, hpf₂]; exact hFy) (by subst hx₅; wram_simp) hKF
    (hfit.of_le (by unfold alloc; omega)))
    with y₅ ⟨hlo₅, hP₅, hflo₅, hhi₅, hm₅, hr₅⟩
  obtain ⟨F₅, hF₅⟩ : ∃ F', y₅.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₅] at hP₅ hflo₅ hhi₅
  obtain ⟨P3, hP3⟩ : ∃ p, y₅.regs p3 = p := ⟨_, rfl⟩
  rw [hP3] at hlo₅ hP₅
  have k₅ (q : Fin 54) (hq : 39 ≤ q.val := by decide) (b₁ : q ≠ p3 := by decide)
      (b₂ : q ≠ frontier := by decide) (b₃ : q ≠ ex := by decide) : y₅.regs q = y₄.regs q := by
    rw [hr₅ q (nb33 q hq) b₁ b₂]
    subst hx₅
    wram_simp
  have hp1₅ : y₅.regs p1 = P1 := by rw [k₅ p1, k₄ p1, hP1]
  have hp2₅ : y₅.regs p2 = P2 := by rw [k₅ p2, hP2]
  have hP1y : NatAt w y₅.mem P1 (2 ^ ((n - 1) * n)) F₅ := by
    refine (hP₂.mono_mem fun a ha => ?_).mono (by omega)
    rw [hm₅ a (by omega), em₅, hm₄ a (by omega), hm₃ a (by omega), em₃]
  have hP2y : NatAt w y₅.mem P2 ((n - 1 + (n - 1)).choose (n - 1) ^ n) F₅ := by
    refine (hP₄.mono_mem fun a ha => ?_).mono (by omega)
    rw [hm₅ a (by omega), em₅]
  have hbeta₅ : y₅.regs beta = radix w := by rw [k₅ beta, k₄ beta, hbeta₂]
  wram_exec [hp1₅, hp2₅, hbeta₅, hF₅]
  -- the first product
  refine WP.name fun x₆ hx₆ => ?_
  have em₆ : x₆.mem = y₅.mem := by subst hx₆; rfl
  wram_call (NatMul.exec hw (x₆.comap (natBank (k := 25) (n := 54) (by norm_num)))
    (A := 2 ^ ((n - 1) * n)) (B := (n - 1 + (n - 1)).choose (n - 1) ^ n) (f := F₅)
    (by show x₆.regs mBeta = radix w; subst hx₆; wram_simp)
    (by show x₆.regs mFrontier = F₅; subst hx₆; wram_simp)
    (by show Holds w x₆.mem (x₆.regs mPa) _; rw [em₆]; subst hx₆; wram_simp; exact hP1y.1)
    (by show blockEnd w (x₆.regs mPa) _ ≤ F₅; subst hx₆; wram_simp; exact hP1y.2)
    (by show Holds w x₆.mem (x₆.regs mPb) _; rw [em₆]; subst hx₆; wram_simp; exact hP2y.1)
    (by show blockEnd w (x₆.regs mPb) _ ≤ F₅; subst hx₆; wram_simp; exact hP2y.2)
    (hfit.of_le (by unfold alloc; omega)))
    renamed (natBank_injective _) with y₆ ⟨⟨hres₆, hH₆, hlo₆, hhi₆, hmem₆, -, -, -⟩, hout₆⟩
  replace hres₆ : y₆.regs mRes = F₅ := hres₆
  obtain ⟨F₆, hF₆⟩ : ∃ F', y₆.regs mFrontier = F' := ⟨_, rfl⟩
  replace hH₆ : Holds w y₆.mem F₅ (2 ^ ((n - 1) * n) * (n - 1 + (n - 1)).choose (n - 1) ^ n) :=
    hH₆
  replace hlo₆ : blockEnd w F₅ (2 ^ ((n - 1) * n) * (n - 1 + (n - 1)).choose (n - 1) ^ n) ≤ F₆ :=
    hF₆ ▸ hlo₆
  replace hhi₆ : F₆ ≤ F₅ + NatMul.alloc (digitLen w (2 ^ ((n - 1) * n)))
      (digitLen w ((n - 1 + (n - 1)).choose (n - 1) ^ n)) := hF₆ ▸ hhi₆
  have hm₆ : ∀ a < F₅, y₆.mem a = y₅.mem a := fun a ha => by rw [hmem₆ a ha, em₆]
  have hF₅₆ : F₅ < F₆ := by have := hlo₆; unfold blockEnd at this; omega
  have k₆ (q : Fin 54) (hq : 39 ≤ q.val := by decide) : y₆.regs q = y₅.regs q := by
    have c₁ : q ≠ mPa := ne_low hq (by decide)
    have c₂ : q ≠ mPb := ne_low hq (by decide)
    have c₃ : q ≠ mBeta := ne_low hq (by decide)
    have c₄ : q ≠ mFrontier := ne_low hq (by decide)
    rw [hout₆ q (natBank_ne _ (by omega))]
    subst hx₆
    wram_simp
  have hP3y : NatAt w y₆.mem P3 (F ^ (n + n - 1)) F₆ := by
    refine (hP₅.mono_mem fun a ha => ?_).mono (by omega)
    rw [hm₆ a (by omega)]
  wram_exec [hres₆, hF₆, k₆ p3, hP3, k₆ beta, hbeta₅]
  -- the second product
  refine WP.name fun x₇ hx₇ => ?_
  have em₇ : x₇.mem = y₆.mem := by subst hx₇; rfl
  wram_call (NatMul.exec hw (x₇.comap (natBank (k := 25) (n := 54) (by norm_num)))
    (A := 2 ^ ((n - 1) * n) * (n - 1 + (n - 1)).choose (n - 1) ^ n) (B := F ^ (n + n - 1))
    (f := F₆)
    (by show x₇.regs mBeta = radix w; subst hx₇; wram_simp)
    (by show x₇.regs mFrontier = F₆; subst hx₇; wram_simp)
    (by show Holds w x₇.mem (x₇.regs mPa) _; rw [em₇]; subst hx₇; wram_simp; exact hH₆)
    (by show blockEnd w (x₇.regs mPa) _ ≤ F₆; subst hx₇; wram_simp; exact hlo₆)
    (by show Holds w x₇.mem (x₇.regs mPb) _; rw [em₇]; subst hx₇; wram_simp; exact hP3y.1)
    (by show blockEnd w (x₇.regs mPb) _ ≤ F₆; subst hx₇; wram_simp; exact hP3y.2)
    (hfit.of_le (by unfold alloc; omega)))
    renamed (natBank_injective _) with y₇ ⟨⟨hres₇, hH₇, hlo₇, hhi₇, hmem₇, -, -, -⟩, hout₇⟩
  replace hres₇ : y₇.regs mRes = F₆ := hres₇
  obtain ⟨F₇, hF₇⟩ : ∃ F', y₇.regs mFrontier = F' := ⟨_, rfl⟩
  replace hH₇ : Holds w y₇.mem F₆ (bound33 n F) := by rw [hval]; exact hH₇
  replace hlo₇ : blockEnd w F₆ (bound33 n F) ≤ F₇ := by rw [hval, ← hF₇]; exact hlo₇
  replace hhi₇ : F₇ ≤ F₆ + NatMul.alloc
      (digitLen w (2 ^ ((n - 1) * n) * (n - 1 + (n - 1)).choose (n - 1) ^ n))
      (digitLen w (F ^ (n + n - 1))) := hF₇ ▸ hhi₇
  have hm₇ : ∀ a < F₆, y₇.mem a = y₆.mem a := fun a ha => by rw [hmem₇ a ha, em₇]
  have k₇ (q : Fin 54) (hq : 39 ≤ q.val := by decide) (b₁ : q ≠ px := by decide)
      (b₂ : q ≠ frontier := by decide) : y₇.regs q = y₆.regs q := by
    have c₁ : q ≠ mPa := ne_low hq (by decide)
    have c₂ : q ≠ mPb := ne_low hq (by decide)
    have c₃ : q ≠ mBeta := ne_low hq (by decide)
    have c₄ : q ≠ mFrontier := ne_low hq (by decide)
    rw [hout₇ q (natBank_ne _ (by omega))]
    subst hx₇
    wram_simp
  have hF₆₇ : F₆ < F₇ := by have := hlo₇; unfold blockEnd at this; omega
  -- registers through the whole run
  have kall (q : Fin 54) (hq : 39 ≤ q.val := by decide) (b₁ : q ≠ px := by decide)
      (b₂ : q ≠ p3 := by decide) (b₃ : q ≠ frontier := by decide) (b₄ : q ≠ ex := by decide)
      (b₅ : q ≠ p2 := by decide) (b₆ : q ≠ pc := by decide) (b₇ : q ≠ p1 := by decide) :
      y₇.regs q = y₂.regs q := by
    rw [k₇ q hq b₁ b₃, k₆ q hq, k₅ q hq b₂ b₃ b₄, k₄ q hq b₅ b₃ b₆ b₄]
  wram_exec [hres₇, hF₇]
  refine ⟨by wram_simp; omega, by wram_simp; exact ⟨hH₇, hlo₇⟩, by wram_simp; omega,
    by wram_simp; unfold alloc; omega, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    rw [hm₇ a (by omega), hm₆ a (by omega), hm₅ a (by omega), em₅, hm₄ a (by omega),
      hm₃ a (by omega), em₃, hm₂ a (by omega), em₂, hm₁ a ha]
  · wram_simp
    rw [kall beta, hbeta₂]
  · wram_simp
    rw [kall half, hhalf₂]
  · wram_simp
    rw [kall nn, hnn₂]
  · wram_simp
    rw [kall pf, hpf₂]

/-- `Bound33W.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 54 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {n F f KF : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hnn : x.regs (g nn) = n)
    (hF : NatAt w x.mem (x.regs (g pf)) F f) (hKF : F < 2 ^ KF)
    (hfit : Fits w (f + alloc n KF)) :
    ∃ y, ExecWithin w (program.rename g) x y (time n KF) ∧
      f ≤ y.regs (g res) ∧ NatAt w y.mem (y.regs (g res)) (bound33 n F) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc n KF ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g nn) = n ∧
      y.regs (g pf) = x.regs (g pf) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hnn hF hKF hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- Call `Bound33W.program` in the bank `0, …, 53` of a file of `m ≥ 54` registers: copy the
arguments from `rnn, rpf, rbeta, rhalf, rfr`, run, copy the address of the bound to `rres` and the
new frontier to `rfr`. -/
def call {m : ℕ} (h : 54 ≤ m) (rnn rpf rbeta rhalf rfr rres : Fin m) : Code .standard m :=
  let g := natBank h
  let bnn := g nn; let bpf := g pf; let bbeta := g beta; let bhalf := g half
  let bfr := g frontier; let bres := g res
  ram[ bnn ← rnn; bpf ← rpf; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr; ⟪program.rename g⟫;
    rres ← bres; rfr ← bfr ]

/-- **Calling the bound of (3.3).** `Bound33W.exec` through `call`, for caller registers outside
the bank: the block of `bound33 n F` at the address in `rres` (at least the frontier `f`) and the
new frontier in `rfr`; every register outside the bank other than `rres` and `rfr` is
unchanged. -/
theorem call_exec {m w : ℕ} (h : 54 ≤ m) {rnn rpf rbeta rhalf rfr rres : Fin m}
    (hrpf : ∀ i, natBank h i ≠ rpf) (hrbeta : ∀ i, natBank h i ≠ rbeta)
    (hrhalf : ∀ i, natBank h i ≠ rhalf) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data m)
    {n F f KF : ℕ} (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2)
    (hfr : x.regs rfr = f) (hnn : x.regs rnn = n) (hF : NatAt w x.mem (x.regs rpf) F f)
    (hKF : F < 2 ^ KF) (hfit : Fits w (f + alloc n KF)) :
    ∃ y, ExecWithin w (call h rnn rpf rbeta rhalf rfr rres) x y (time n KF + 7) ∧
      f ≤ y.regs rres ∧ NatAt w y.mem (y.regs rres) (bound33 n F) (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc n KF ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₃ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hfr]
  have e₄ : x₁.regs (natBank h nn) = n := by subst hx₁; wram_simp [hnn]
  have e₅ : x₁.regs (natBank h pf) = x.regs rpf := by subst hx₁; wram_simp
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (Bound33W.exec hw (x₁.comap (natBank h)) (n := n) (F := F) (f := f) (KF := KF) e₁ e₂
    e₃ e₄ (by show NatAt w x₁.mem (x₁.regs (natBank h pf)) F f; rw [em₁, e₅]; exact hF) hKF hfit)
    renamed (natBank_injective h) with y ⟨⟨hlo, hnat, hflo, hhi, hmem, -, -, -, -⟩, hout⟩
  wram_exec
  refine ⟨by wram_simp; exact hlo, ?_, ?_, ?_, fun q hq => ?_, fun j hj h1 h2 => ?_⟩
  · wram_simp
    exact hnat
  · wram_simp
    exact hflo
  · wram_simp
    exact hhi
  · wram_simp
    rw [hmem q hq, em₁]
  · wram_simp
    rw [hout j hj, ex j hj]

/-! ### Costs -/

/-- `Bound33W.time` is monotone. -/
theorem time_mono {n n' KF KF' : ℕ} (hn : n ≤ n') (hK : KF ≤ KF') :
    time n KF ≤ time n' KF' := by
  unfold time
  have hnn : n * n ≤ n' * n' := Nat.mul_le_mul hn hn
  have hd1 : digits1 n ≤ digits1 n' := by
    unfold digits1
    have := Nat.mul_le_mul (show 2 * n ≤ 2 * n' by omega) hn
    omega
  have hd3 : digits3 n KF ≤ digits3 n' KF' := by
    unfold digits3
    have := Nat.mul_le_mul (show 2 * n ≤ 2 * n' by omega) hK
    omega
  have h₁ := NatPowW.time_mono (K := 2) hnn le_rfl
  have h₂ := ChooseW.time_mono (show 2 * n ≤ 2 * n' by omega) hn
  have h₃ := NatPowW.time_mono hn (show 2 * n + 1 ≤ 2 * n' + 1 by omega)
  have h₄ := NatPowW.time_mono (show 2 * n ≤ 2 * n' by omega) hK
  have h₅ := NatPowW.natMul_time_mono hd1 hd1
  have h₆ := NatPowW.natMul_time_mono (show 2 * digits1 n ≤ 2 * digits1 n' by omega) hd3
  omega

/-- `Bound33W.alloc` is monotone. -/
theorem alloc_mono {n n' KF KF' : ℕ} (hn : n ≤ n') (hK : KF ≤ KF') :
    alloc n KF ≤ alloc n' KF' := by
  unfold alloc
  have hnn : n * n ≤ n' * n' := Nat.mul_le_mul hn hn
  have hd1 : digits1 n ≤ digits1 n' := by
    unfold digits1
    have := Nat.mul_le_mul (show 2 * n ≤ 2 * n' by omega) hn
    omega
  have hd3 : digits3 n KF ≤ digits3 n' KF' := by
    unfold digits3
    have := Nat.mul_le_mul (show 2 * n ≤ 2 * n' by omega) hK
    omega
  have h₁ := NatPowW.alloc_mono (K := 2) hnn le_rfl
  have h₂ := ChooseW.alloc_mono (show 2 * n ≤ 2 * n' by omega) hn
  have h₃ := NatPowW.alloc_mono hn (show 2 * n + 1 ≤ 2 * n' + 1 by omega)
  have h₄ := NatPowW.alloc_mono (show 2 * n ≤ 2 * n' by omega) hK
  have h₅ : NatMul.alloc (digits1 n) (digits1 n) ≤ NatMul.alloc (digits1 n') (digits1 n') := by
    unfold NatMul.alloc; omega
  have h₆ : NatMul.alloc (2 * digits1 n) (digits3 n KF) ≤
      NatMul.alloc (2 * digits1 n') (digits3 n' KF') := by
    unfold NatMul.alloc; omega
  omega

set_option maxHeartbeats 4000000 in
/-- **The instruction bound is polynomial**: `time n K_F ≤ 1000 (P + 1)^4` for `n, K_F ≤ P`. -/
theorem time_le_poly {n KF P : ℕ} (hn : n ≤ P) (hK : KF ≤ P) :
    time n KF ≤ 1000 * (P + 1) ^ 4 := by
  have h₁ := time_mono hn hK
  have h₂ : time P P ≤ 1000 * (P + 1) ^ 4 := by
    unfold time digits1 digits3 NatPowW.time NatPowW.stepTime ChooseW.time ChooseW.stepTime
      ChooseW.mulTime ChooseW.divTime NatMul.time NatDivMod.time
    ring_nf
    omega
  omega

set_option maxHeartbeats 4000000 in
/-- **The memory bound is polynomial**: `alloc n K_F ≤ 100 (P + 1)^4` for `n, K_F ≤ P`. -/
theorem alloc_le_poly {n KF P : ℕ} (hn : n ≤ P) (hK : KF ≤ P) :
    alloc n KF ≤ 100 * (P + 1) ^ 4 := by
  have h₁ := alloc_mono hn hK
  have h₂ : alloc P P ≤ 100 * (P + 1) ^ 4 := by
    unfold alloc digits1 digits3 NatPowW.alloc NatPowW.stepAlloc ChooseW.alloc ChooseW.stepAlloc
      ChooseW.mulAlloc ChooseW.divAlloc NatMul.alloc NatDivMod.alloc
    ring_nf
    omega
  omega

end Bound33W

end ShortestVectorLIP.WordRAM
