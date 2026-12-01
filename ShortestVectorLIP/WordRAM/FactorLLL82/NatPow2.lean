import ShortestVectorLIP.WordRAM.FactorLLL82.NatPow

/-!
# Binomial coefficients on the word RAM

The bound of algorithm (3.3) of Lenstra–Lenstra–Lovász [LLL82] (`Factoring.bound33`) contains the
binomial coefficient `C(2(n − 1), n − 1)`. This file computes `Nat.choose N K` exactly, for all
words `N` and `K`, on the word RAM. No numbered statement of the paper is proved here.

## The program

`ChooseW.program` (`39` registers; `NatOfWord`, `NatMul` and `NatDivMod` run in the bank
`0, …, 26`): starting from the block `[1, 1]` of `C(N, 0) = 1` at the frontier, it runs the
recurrence `C(N, i + 1) = C(N, i) (N − i) / (i + 1)` for `i = 0, …, K − 1`
(`Nat.choose_succ_right_eq`, exact also for `i ≥ N`, where `N − i` is the truncated difference
`0`): the word `N − i` as a block (`NatOfWord`), the product (`NatMul`), the word `i + 1` as a
block and the quotient (`NatDivMod`). Every block is fresh at the frontier.

## Costs

`C(N, i) ≤ 2 ^ N` (`Nat.choose_le_two_pow`), so `C(N, i)` has at most `N + 1` digits and the
product `C(N, i) (N − i) < 2 ^ (2 N)` at most `2 N` digits and `2 N + 1` bits; a word has at most
`3` digits. One step costs at most `ChooseW.stepTime N = mulTime N + divTime N + 1` instructions
and `ChooseW.stepAlloc N = mulAlloc N + divAlloc N` cells; the coefficient costs at most
`ChooseW.time N K = K (stepTime N + 2) + 9` instructions and
`ChooseW.alloc N K = N + K + 2 + K · stepAlloc N` cells (the summands `N`, `K` make the words
`N − i`, `i + 1` fit). Both are polynomial in `N` and `K` (`ChooseW.time_le_poly`,
`ChooseW.alloc_le_poly`).

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.Factoring

namespace ChooseW

/-! ### Level-F facts -/

/-- **One step of the recurrence**: `C(N, i) (N − i) / (i + 1) = C(N, i + 1)`, also for `i ≥ N`. -/
theorem choose_step (N i : ℕ) : N.choose i * (N - i) / (i + 1) = N.choose (i + 1) := by
  rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos i)]

/-- `C(N, i) < 2 ^ (N + 1)`. -/
theorem choose_lt (N i : ℕ) : N.choose i < 2 ^ (N + 1) := by
  have := Nat.choose_le_two_pow N i
  have := Nat.two_pow_pos N
  rw [pow_succ]
  omega

/-- The product of a step is below `2 ^ (2 N)`. -/
theorem prod_lt (N i : ℕ) : N.choose i * (N - i) < 2 ^ (2 * N) := by
  have h₁ : N.choose i * (N - i) ≤ 2 ^ N * (N - i) :=
    Nat.mul_le_mul_right _ (Nat.choose_le_two_pow N i)
  have h₂ : 2 ^ N * (N - i) < 2 ^ N * 2 ^ N :=
    (Nat.mul_lt_mul_left (Nat.two_pow_pos N)).2
      (lt_of_le_of_lt (Nat.sub_le N i) N.lt_two_pow_self)
  rw [two_mul, pow_add]
  omega

/-- A number below `2 ^ M` has at most `M + 1` bits: `⌊log₂ P⌋ + 1 ≤ M + 1`. -/
theorem log_le_of_lt {P M : ℕ} (h : P < 2 ^ M) : Nat.log 2 P ≤ M := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp
  · exact (Nat.log_lt_of_lt_pow hP.ne' h).le

/-! ### The program -/

/-- The word of `NatOfWord` (bank register `NatOfWord.vv`). -/
abbrev owV : Fin 39 := 0
/-- The radix of `NatOfWord` (bank register `NatOfWord.beta`). -/
abbrev owBeta : Fin 39 := 1
/-- The frontier of `NatOfWord` (bank register `NatOfWord.frontier`). -/
abbrev owFrontier : Fin 39 := 2
/-- The new block of `NatOfWord` (bank register `NatOfWord.res`). -/
abbrev owRes : Fin 39 := 3
/-- The first factor of `NatMul` (bank register `NatMul.pa`). -/
abbrev mPa : Fin 39 := 0
/-- The second factor of `NatMul` (bank register `NatMul.pb`). -/
abbrev mPb : Fin 39 := 1
/-- The radix of `NatMul` (bank register `NatMul.beta`). -/
abbrev mBeta : Fin 39 := 2
/-- The frontier of `NatMul` (bank register `NatMul.frontier`). -/
abbrev mFrontier : Fin 39 := 3
/-- The product of `NatMul` (bank register `NatMul.res`). -/
abbrev mRes : Fin 39 := 4
/-- The dividend of `NatDivMod` (bank register `NatDivMod.pa`). -/
abbrev dmPa : Fin 39 := 16
/-- The divisor of `NatDivMod` (bank register `NatDivMod.pb`). -/
abbrev dmPb : Fin 39 := 17
/-- The radix of `NatDivMod` (bank register `NatDivMod.beta`). -/
abbrev dmBeta : Fin 39 := 18
/-- The half width of `NatDivMod` (bank register `NatDivMod.half`). -/
abbrev dmHalf : Fin 39 := 19
/-- The frontier of `NatDivMod` (bank register `NatDivMod.frontier`). -/
abbrev dmFrontier : Fin 39 := 20
/-- The quotient of `NatDivMod` (bank register `NatDivMod.resq`). -/
abbrev dmResq : Fin 39 := 21
/-- The remainder of `NatDivMod` (bank register `NatDivMod.resr`). -/
abbrev dmResr : Fin 39 := 22
/-- Input: `N` (preserved). -/
abbrev nn : Fin 39 := 27
/-- Input: `K` (preserved). -/
abbrev kk : Fin 39 := 28
/-- The radix (preserved). -/
abbrev beta : Fin 39 := 29
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 39 := 30
/-- The frontier. -/
abbrev frontier : Fin 39 := 31
/-- Output: the address of the block of `C(N, K)` (of `C(N, i)` during the loop). -/
abbrev res : Fin 39 := 32
/-- Constant one. -/
abbrev one : Fin 39 := 33
/-- The loop index `i`. -/
abbrev ii : Fin 39 := 34
/-- Address scratch. -/
abbrev addr : Fin 39 := 35
/-- The address of the product `C(N, i) (N − i)`. -/
abbrev pp : Fin 39 := 36

/-- A register at or above `27` is not one of the bank registers below `27`. -/
theorem ne_low {q i : Fin 39} (hq : 27 ≤ q.val) (hi : i.val < 27) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- The product `C(N, i) (N − i)`: the word `N − i` as a block (`NatOfWord`), then `NatMul`. -/
def mulPart : Code .standard 39 := ram[
  owV ← nn - ii; owBeta ← beta; owFrontier ← frontier;
  ⟪NatOfWord.program.rename (natBank (by norm_num))⟫;
  mPb ← owRes; mFrontier ← owFrontier; mPa ← res; mBeta ← beta;
  ⟪NatMul.program.rename (natBank (by norm_num))⟫;
  pp ← mRes; frontier ← mFrontier ]

/-- The quotient by `i + 1`: the word `i + 1` as a block (`NatOfWord`), then `NatDivMod`. -/
def divPart : Code .standard 39 := ram[
  owV ← ii + one; owBeta ← beta; owFrontier ← frontier;
  ⟪NatOfWord.program.rename (natBank (by norm_num))⟫;
  dmPb ← owRes; dmFrontier ← owFrontier; dmPa ← pp; dmBeta ← beta; dmHalf ← half;
  ⟪NatDivMod.program.rename (natBank (by norm_num))⟫;
  res ← dmResq; frontier ← dmFrontier ]

/-- One step of the recurrence. -/
def body : Code .standard 39 := ram[ ⟪mulPart⟫; ⟪divPart⟫; ii ← ii + one ]

/-- **The binomial coefficient `C(N, K)`**: the block of `1` at the frontier, then `K` steps. -/
def program : Code .standard 39 := ram[
  one ← #1; res ← frontier; *res ← one; addr ← res + one; *addr ← one; frontier ← addr + one;
  ii ← #0;
  while ii < kk do [ ⟪body⟫ ] ]

/-- The instruction bound of the product of a step. -/
def mulTime (N : ℕ) : ℕ := NatMul.time (N + 1) 3 + 40

/-- The cells allocated by the product of a step. -/
def mulAlloc (N : ℕ) : ℕ := N + 9

/-- The instruction bound of the quotient of a step. -/
def divTime (N : ℕ) : ℕ := NatDivMod.time (2 * N + 1) (2 * N) 3 + 41

/-- The cells allocated by the quotient of a step. -/
def divAlloc (N : ℕ) : ℕ := NatDivMod.alloc (2 * N + 1) (2 * N) 3 + 4

/-- The instruction bound of one step. -/
def stepTime (N : ℕ) : ℕ := mulTime N + divTime N + 1

/-- The cells allocated by one step. -/
def stepAlloc (N : ℕ) : ℕ := mulAlloc N + divAlloc N

/-- The instruction bound of `C(N, K)`. -/
def time (N K : ℕ) : ℕ := K * (stepTime N + 2) + 9

/-- The cells allocated by `C(N, K)` (the summands `N` and `K` bound the words written). -/
def alloc (N K : ℕ) : ℕ := N + K + 2 + K * stepAlloc N

/-- **The product of a step.** For the block of `C(N, i)` at the address in `res` below the
frontier `F`, `mulPart` writes the block of `C(N, i) (N − i)` at or above `F` and leaves its
address in `pp`, within `mulTime N` instructions and `mulAlloc N` cells. Memory below `F` and the
registers `≥ 27` other than `pp` and `frontier` are unchanged. -/
theorem mulPart_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 39) {N i F R : ℕ}
    (hnn : x.regs nn = N) (hii : x.regs ii = i) (hbeta : x.regs beta = radix w)
    (hfr : x.regs frontier = F) (hres : x.regs res = R) (hC : NatAt w x.mem R (N.choose i) F)
    (hN : Fits w N) (hfit : Fits w (F + mulAlloc N)) :
    ∃ y, ExecWithin w mulPart x y (mulTime N) ∧
      F ≤ y.regs pp ∧ NatAt w y.mem (y.regs pp) (N.choose i * (N - i)) (y.regs frontier) ∧
      y.regs frontier ≤ F + mulAlloc N ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 39, 27 ≤ j.val → j ≠ pp → j ≠ frontier → y.regs j = x.regs j := by
  have hNi : Fits w (N - i) := hN.of_le (Nat.sub_le N i)
  have hlt : digitLen w (N - i) ≤ 3 := digitLen_le_three hw hNi
  have hlC : digitLen w (N.choose i) ≤ N + 1 := NatPowW.digitLen_le_of_lt hw (choose_lt N i)
  have hTo : NatOfWord.time (digitLen w (N - i)) ≤ 31 := by unfold NatOfWord.time; omega
  have hAo : NatOfWord.alloc (digitLen w (N - i)) ≤ 4 := by unfold NatOfWord.alloc; omega
  have hTm : NatMul.time (digitLen w (N.choose i)) (digitLen w (N - i)) ≤ NatMul.time (N + 1) 3 :=
    NatPowW.natMul_time_mono hlC hlt
  have hAm : NatMul.alloc (digitLen w (N.choose i)) (digitLen w (N - i)) ≤ N + 5 := by
    unfold NatMul.alloc; omega
  unfold mulPart mulTime
  wram_exec [hnn, hii, hbeta, hfr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have ev₁ : (x₁.comap (natBank (k := 10) (n := 39) (by norm_num))).regs NatOfWord.vv = N - i := by
    show x₁.regs owV = N - i
    subst hx₁
    wram_simp [hnn, hii]
  have hcall := NatOfWord.exec hw (x₁.comap (natBank (k := 10) (n := 39) (by norm_num)))
    (f := F)
    (by show x₁.regs owBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs owFrontier = F; subst hx₁; wram_simp [hfr])
    (by rw [ev₁]; exact hNi) (by rw [ev₁]; exact hfit.of_le (by unfold mulAlloc; omega))
  rw [ev₁] at hcall
  wram_call hcall renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hH₁, hlo₁, hhi₁, hmem₁, -, -⟩,
    hout₁⟩
  replace hres₁ : y₁.regs owRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs owFrontier = F' := ⟨_, rfl⟩
  replace hlo₁ : blockEnd w F (N - i) ≤ F₁ := hF₁ ▸ hlo₁
  replace hhi₁ : F₁ ≤ F + NatOfWord.alloc (digitLen w (N - i)) := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 39, 10 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have hFF₁ : F < F₁ := by have := hlo₁; unfold blockEnd at this; omega
  have k₁ (q : Fin 39) (hq : 27 ≤ q.val := by decide) : y₁.regs q = x.regs q := by
    have c₁ : q ≠ owV := ne_low hq (by decide)
    have c₂ : q ≠ owBeta := ne_low hq (by decide)
    have c₃ : q ≠ owFrontier := ne_low hq (by decide)
    rw [g₁ q (by omega)]
    subst hx₁
    wram_simp
  have hCy : NatAt w y₁.mem R (N.choose i) F₁ := (hC.mono_mem hm₁).mono (by omega)
  have hRF : R < F := hC.lt
  wram_exec [hres₁, hF₁, k₁ res, k₁ beta, hres, hbeta]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (NatMul.exec hw (x₂.comap (natBank (k := 25) (n := 39) (by norm_num)))
    (A := N.choose i) (B := N - i) (f := F₁)
    (by show x₂.regs mBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs mFrontier = F₁; subst hx₂; wram_simp)
    (by show Holds w x₂.mem (x₂.regs mPa) _; rw [em₂]; subst hx₂; wram_simp; exact hCy.1)
    (by show blockEnd w (x₂.regs mPa) _ ≤ F₁; subst hx₂; wram_simp; exact hCy.2)
    (by show Holds w x₂.mem (x₂.regs mPb) _; rw [em₂]; subst hx₂; wram_simp; exact hH₁)
    (by show blockEnd w (x₂.regs mPb) _ ≤ F₁; subst hx₂; wram_simp; exact hlo₁)
    (hfit.of_le (by unfold mulAlloc; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hH₂, hlo₂, hhi₂, hmem₂, -, -, -⟩, hout₂⟩
  replace hres₂ : y₂.regs mRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  replace hH₂ : Holds w y₂.mem F₁ (N.choose i * (N - i)) := hH₂
  replace hlo₂ : blockEnd w F₁ (N.choose i * (N - i)) ≤ F₂ := hF₂ ▸ hlo₂
  replace hhi₂ : F₂ ≤ F₁ + NatMul.alloc (digitLen w (N.choose i)) (digitLen w (N - i)) :=
    hF₂ ▸ hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 39, 25 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ (q : Fin 39) (hq : 27 ≤ q.val := by decide) : y₂.regs q = x.regs q := by
    have c₁ : q ≠ mPa := ne_low hq (by decide)
    have c₂ : q ≠ mPb := ne_low hq (by decide)
    have c₃ : q ≠ mBeta := ne_low hq (by decide)
    have c₄ : q ≠ mFrontier := ne_low hq (by decide)
    rw [g₂ q (by omega)]
    subst hx₂
    wram_simp
    exact k₁ q hq
  wram_exec [hres₂, hF₂]
  refine ⟨by wram_simp; omega, by wram_simp; exact ⟨hH₂, hlo₂⟩,
    by wram_simp; unfold mulAlloc; omega, fun a ha => ?_, fun j hj b₁ b₂ => ?_⟩
  · wram_simp
    rw [hm₂ a (by omega), hm₁ a ha]
  · wram_simp
    exact k₂ j hj

/-- **The quotient of a step.** For the block of `P < 2 ^ (2 N)` at the address in `pp` below the
frontier `F` and `i` in `ii`, `divPart` writes the block of `P / (i + 1)` at or above `F` and leaves
its address in `res`, within `divTime N` instructions and `divAlloc N` cells. Memory below `F` and
the registers `≥ 27` other than `res` and `frontier` are unchanged. -/
theorem divPart_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 39) {N i F P PP : ℕ}
    (hii : x.regs ii = i) (hone : x.regs one = 1) (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F) (hpp : x.regs pp = PP)
    (hP : NatAt w x.mem PP P F) (hPb : P < 2 ^ (2 * N)) (hi : Fits w (i + 1))
    (hfit : Fits w (F + divAlloc N)) :
    ∃ y, ExecWithin w divPart x y (divTime N) ∧
      F ≤ y.regs res ∧ NatAt w y.mem (y.regs res) (P / (i + 1)) (y.regs frontier) ∧
      y.regs frontier ≤ F + divAlloc N ∧ (∀ a < F, y.mem a = x.mem a) ∧
      ∀ j : Fin 39, 27 ≤ j.val → j ≠ res → j ≠ frontier → y.regs j = x.regs j := by
  have hld : digitLen w (i + 1) ≤ 3 := digitLen_le_three hw hi
  have hlP : digitLen w P ≤ 2 * N := NatPowW.digitLen_le_of_lt hw hPb
  have hbP : Nat.log 2 P + 1 ≤ 2 * N + 1 := by have := log_le_of_lt hPb; omega
  have hTo : NatOfWord.time (digitLen w (i + 1)) ≤ 31 := by unfold NatOfWord.time; omega
  have hAo : NatOfWord.alloc (digitLen w (i + 1)) ≤ 4 := by unfold NatOfWord.alloc; omega
  have hTd : NatDivMod.time (Nat.log 2 P + 1) (digitLen w P) (digitLen w (i + 1)) ≤
      NatDivMod.time (2 * N + 1) (2 * N) 3 := by
    unfold NatDivMod.time
    have := Nat.mul_le_mul hbP (show 70 * (digitLen w P + digitLen w (i + 1)) + 160 ≤
      70 * (2 * N + 3) + 160 by omega)
    omega
  have hAd : NatDivMod.alloc (Nat.log 2 P + 1) (digitLen w P) (digitLen w (i + 1)) ≤
      NatDivMod.alloc (2 * N + 1) (2 * N) 3 := by
    unfold NatDivMod.alloc
    have := Nat.mul_le_mul hbP (show digitLen w P + 2 * digitLen w (i + 1) + 6 ≤
      2 * N + 2 * 3 + 6 by omega)
    omega
  unfold divPart divTime
  wram_exec [hii, hone, hbeta, hfr]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have ev₁ : (x₁.comap (natBank (k := 10) (n := 39) (by norm_num))).regs NatOfWord.vv = i + 1 := by
    show x₁.regs owV = i + 1
    subst hx₁
    wram_simp [hii, hone]
  have hcall := NatOfWord.exec hw (x₁.comap (natBank (k := 10) (n := 39) (by norm_num)))
    (f := F)
    (by show x₁.regs owBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs owFrontier = F; subst hx₁; wram_simp [hfr])
    (by rw [ev₁]; exact hi) (by rw [ev₁]; exact hfit.of_le (by unfold divAlloc; omega))
  rw [ev₁] at hcall
  wram_call hcall renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hH₁, hlo₁, hhi₁, hmem₁, -, -⟩,
    hout₁⟩
  replace hres₁ : y₁.regs owRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs owFrontier = F' := ⟨_, rfl⟩
  replace hlo₁ : blockEnd w F (i + 1) ≤ F₁ := hF₁ ▸ hlo₁
  replace hhi₁ : F₁ ≤ F + NatOfWord.alloc (digitLen w (i + 1)) := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 39, 10 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq =>
    hout₁ q (natBank_ne _ hq)
  have hFF₁ : F < F₁ := by have := hlo₁; unfold blockEnd at this; omega
  have k₁ (q : Fin 39) (hq : 27 ≤ q.val := by decide) : y₁.regs q = x.regs q := by
    have c₁ : q ≠ owV := ne_low hq (by decide)
    have c₂ : q ≠ owBeta := ne_low hq (by decide)
    have c₃ : q ≠ owFrontier := ne_low hq (by decide)
    rw [g₁ q (by omega)]
    subst hx₁
    wram_simp
  have hPy : NatAt w y₁.mem PP P F₁ := (hP.mono_mem hm₁).mono (by omega)
  wram_exec [hres₁, hF₁, k₁ pp, k₁ beta, k₁ half, hpp, hbeta, hhalf]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (NatDivMod.exec hw (x₂.comap (natBank (k := 27) (n := 39) (by norm_num)))
    (A := P) (B := i + 1) (f := F₁)
    (by show x₂.regs dmBeta = radix w; subst hx₂; wram_simp)
    (by show x₂.regs dmHalf = w / 2; subst hx₂; wram_simp)
    (by show x₂.regs dmFrontier = F₁; subst hx₂; wram_simp)
    (by show Holds w x₂.mem (x₂.regs dmPa) _; rw [em₂]; subst hx₂; wram_simp; exact hPy.1)
    (by show blockEnd w (x₂.regs dmPa) _ ≤ F₁; subst hx₂; wram_simp; exact hPy.2)
    (by show Holds w x₂.mem (x₂.regs dmPb) _; rw [em₂]; subst hx₂; wram_simp; exact hH₁)
    (by show blockEnd w (x₂.regs dmPb) _ ≤ F₁; subst hx₂; wram_simp; exact hlo₁)
    (Nat.succ_pos i)
    (hfit.of_le (by unfold divAlloc; omega)))
    renamed (natBank_injective _) with y₂
    ⟨⟨hrlo₂, -, hrq₂, hH₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  replace hrlo₂ : F₁ ≤ y₂.regs dmResr := hrlo₂
  replace hrq₂ : blockEnd w (y₂.regs dmResr) (P % (i + 1)) ≤ y₂.regs dmResq := hrq₂
  replace hH₂ : Holds w y₂.mem (y₂.regs dmResq) (P / (i + 1)) := hH₂
  replace hlo₂ : blockEnd w (y₂.regs dmResq) (P / (i + 1)) ≤ y₂.regs dmFrontier := hlo₂
  replace hhi₂ : y₂.regs dmFrontier ≤
      F₁ + NatDivMod.alloc (Nat.log 2 P + 1) (digitLen w P) (digitLen w (i + 1)) := hhi₂
  obtain ⟨Q, hQ⟩ : ∃ Q, y₂.regs dmResq = Q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs dmFrontier = F' := ⟨_, rfl⟩
  rw [hQ] at hrq₂ hH₂ hlo₂
  rw [hF₂] at hlo₂ hhi₂
  have hQlo : F₁ < Q := by
    unfold blockEnd at hrq₂
    omega
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 39, 27 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ (q : Fin 39) (hq : 27 ≤ q.val := by decide) : y₂.regs q = x.regs q := by
    have c₁ : q ≠ dmPb := ne_low hq (by decide)
    have c₂ : q ≠ dmFrontier := ne_low hq (by decide)
    have c₃ : q ≠ dmPa := ne_low hq (by decide)
    have c₄ : q ≠ dmBeta := ne_low hq (by decide)
    have c₅ : q ≠ dmHalf := ne_low hq (by decide)
    rw [g₂ q hq]
    subst hx₂
    wram_simp
    exact k₁ q hq
  wram_exec [hQ, hF₂]
  refine ⟨by wram_simp; omega, by wram_simp; exact ⟨hH₂, hlo₂⟩,
    by wram_simp; unfold divAlloc; omega, fun a ha => ?_, fun j hj b₁ b₂ => ?_⟩
  · wram_simp
    rw [hm₂ a (by omega), hm₁ a ha]
  · wram_simp
    exact k₂ j hj

/-- The loop invariant after `n` steps. -/
def Inv (w N K f E : ℕ) (M₀ : ℕ → ℕ) (n : ℕ) (y : Data 39) : Prop :=
  y.regs nn = N ∧ y.regs kk = K ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
    y.regs one = 1 ∧ f ≤ y.regs res ∧ NatAt w y.mem (y.regs res) (N.choose n) (y.regs frontier) ∧
    f + 2 ≤ y.regs frontier ∧ y.regs frontier ≤ f + 2 + n * E ∧ (∀ a < f, y.mem a = M₀ a)

/-- **One step** keeps the invariant. -/
theorem body_step {w : ℕ} (hw : 2 ≤ w) {N K f : ℕ} {M₀ : ℕ → ℕ}
    (hfit : Fits w (f + alloc N K)) (y : Data 39)
    (hy : Inv w N K f (stepAlloc N) M₀ (y.regs ii) y) (hn : y.regs ii < K) :
    ∃ z, ExecWithin w body y z (stepTime N) ∧
      Inv w N K f (stepAlloc N) M₀ (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨hnn, hkk, hbeta, hhalf, hone, hres, hnat, hF₀, hFn, hM⟩ := hy
  obtain ⟨n, hnv⟩ : ∃ n, y.regs ii = n := ⟨_, rfl⟩
  rw [hnv] at hn hnat hFn ⊢
  obtain ⟨F, hFe⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hFe] at hnat hF₀ hFn
  obtain ⟨R, hRe⟩ : ∃ R, y.regs res = R := ⟨_, rfl⟩
  rw [hRe] at hres hnat
  obtain ⟨E, hE⟩ : ∃ E, stepAlloc N = E := ⟨_, rfl⟩
  rw [hE] at hFn ⊢
  unfold alloc at hfit
  rw [hE] at hfit
  have hEv : E = mulAlloc N + divAlloc N := by rw [← hE]; rfl
  have hnext : (n + 1) * E ≤ K * E := Nat.mul_le_mul_right E hn
  have hstep : (n + 1) * E = n * E + E := by ring
  have hfN : Fits w N := hfit.of_le (by omega)
  have hfn : Fits w (n + 1) := hfit.of_le (by omega)
  unfold body stepTime
  wram_exec
  wram_call (mulPart_exec hw y (N := N) (i := n) (F := F) (R := R) hnn hnv hbeta hFe hRe hnat hfN
    (hfit.of_le (by omega))) with y₁ ⟨hpp₁, hP₁, hF₁, hm₁, hr₁⟩
  obtain ⟨F₁, hF₁e⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁e] at hP₁ hF₁
  obtain ⟨PP, hPP⟩ : ∃ p, y₁.regs pp = p := ⟨_, rfl⟩
  rw [hPP] at hpp₁ hP₁
  have hPF₁ := hP₁.lt
  wram_exec
  wram_call (divPart_exec hw y₁ (N := N) (i := n) (F := F₁) (P := N.choose n * (N - n)) (PP := PP)
    (by rw [hr₁ ii (by decide) (by decide) (by decide), hnv])
    (by rw [hr₁ one (by decide) (by decide) (by decide), hone])
    (by rw [hr₁ beta (by decide) (by decide) (by decide), hbeta])
    (by rw [hr₁ half (by decide) (by decide) (by decide), hhalf])
    hF₁e hPP hP₁ (prod_lt N n) hfn (hfit.of_le (by omega))) with y₂ ⟨hres₂, hQ₂, hF₂, hm₂, hr₂⟩
  obtain ⟨F₂, hF₂e⟩ : ∃ F', y₂.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₂e] at hQ₂ hF₂
  have hreg (q : Fin 39) (hq : 27 ≤ q.val := by decide) (b₁ : q ≠ pp := by decide)
      (b₂ : q ≠ frontier := by decide) (b₃ : q ≠ res := by decide) : y₂.regs q = y.regs q := by
    rw [hr₂ q hq b₃ b₂, hr₁ q hq b₁ b₂]
  have k₂ii : y₂.regs ii = n := by rw [hreg ii, hnv]
  have k₂one : y₂.regs one = 1 := by rw [hreg one, hone]
  have hQF₂ := hQ₂.lt
  wram_exec [k₂ii, k₂one]
  refine ⟨?_, by wram_simp⟩
  unfold Inv
  wram_simp [hreg nn, hreg kk, hreg beta, hreg half, hreg one, hnn, hkk, hbeta, hhalf, hone,
    hF₂e]
  refine ⟨by omega, by rw [← choose_step]; exact hQ₂, by omega, by omega, fun a ha => ?_⟩
  rw [hm₂ a (by omega), hm₁ a (by omega)]
  exact hM a ha

/-- **The binomial coefficient on the word RAM.** For words `N` in `nn` and `K` in `kk`, the
radix in `beta` and the half width in `half`, the program writes `C(N, K)` as a fresh block at or
above the frontier `f`, leaves its address in `res` and advances the frontier to at most
`f + alloc N K`, within `time N K` instructions. Memory below `f`, the radix, the half width, `nn`
and `kk` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 39) {N K f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hnn : x.regs nn = N) (hkk : x.regs kk = K) (hfit : Fits w (f + alloc N K)) :
    ∃ y, ExecWithin w program x y (time N K) ∧
      f ≤ y.regs res ∧ NatAt w y.mem (y.regs res) (N.choose K) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc N K ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs nn = N ∧ y.regs kk = K := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hf1 : Fits w (f + 1) := hfit.of_le (by unfold alloc; omega)
  have hf2 : Fits w (f + 2) := hfit.of_le (by unfold alloc; omega)
  unfold program
  wram_exec [hf]
  refine WP.name fun x₀ hx₀ => ?_
  have hi₀ : x₀.regs ii = 0 := by subst hx₀; wram_simp
  have hI : Inv w N K f (stepAlloc N) x.mem (x₀.regs ii) x₀ := by
    rw [hi₀]
    subst hx₀
    unfold Inv
    wram_simp [hnn, hkk, hbeta, hhalf, hf]
    simp only [Data.write_mem, Data.set_mem]
    refine ⟨le_rfl, by rw [Nat.choose_zero_right]; exact NatPowW.natAt_one hw (by simp) (by simp),
      le_rfl, by omega, fun a ha => ?_⟩
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  obtain ⟨y, hy, hyI, -⟩ := ExecWithin.loop_count (index := ii) (limit := kk)
    (N := K) (T := stepTime N) (body := body)
    (fun n y => Inv w N K f (stepAlloc N) x.mem n y)
    (fun y hy => hy.2.1)
    (fun y hy hn => body_step hw hfit y hy hn) (by omega) hI
  rw [hi₀, Nat.sub_zero] at hy
  refine WP.of_execWithin hy ?_
  obtain ⟨hnn', hkk', hbeta', hhalf', -, hres', hnat', hF₀', hFn', hM'⟩ := hyI
  refine ⟨by unfold time; omega, hres', hnat', by omega, by unfold alloc; omega, hM', hbeta',
    hhalf', hnn', hkk'⟩

/-- `ChooseW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 39 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {N K f : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hnn : x.regs (g nn) = N) (hkk : x.regs (g kk) = K)
    (hfit : Fits w (f + alloc N K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time N K) ∧
      f ≤ y.regs (g res) ∧ NatAt w y.mem (y.regs (g res)) (N.choose K) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc N K ∧
      (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g nn) = N ∧
      y.regs (g kk) = K ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hnn hkk hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hframe⟩

/-- Call `ChooseW.program` in the bank `0, …, 38` of a file of `n ≥ 39` registers: copy the
arguments from `rnn, rkk, rbeta, rhalf, rfr`, run, copy the address of `C(N, K)` to `rres` and the
new frontier to `rfr`. -/
def call {n : ℕ} (h : 39 ≤ n) (rnn rkk rbeta rhalf rfr rres : Fin n) : Code .standard n :=
  let g := natBank h
  let bnn := g nn; let bkk := g kk; let bbeta := g beta; let bhalf := g half
  let bfr := g frontier; let bres := g res
  ram[ bnn ← rnn; bkk ← rkk; bbeta ← rbeta; bhalf ← rhalf; bfr ← rfr; ⟪program.rename g⟫;
    rres ← bres; rfr ← bfr ]

/-- **Calling the binomial coefficient.** `ChooseW.exec` through `call`, for caller registers
outside the bank: the block of `C(N, K)` at the address in `rres` (at least the frontier `f`) and
the new frontier in `rfr`; every register outside the bank other than `rres` and `rfr` is
unchanged. -/
theorem call_exec {n w : ℕ} (h : 39 ≤ n) {rnn rkk rbeta rhalf rfr rres : Fin n}
    (hrkk : ∀ i, natBank h i ≠ rkk) (hrbeta : ∀ i, natBank h i ≠ rbeta)
    (hrhalf : ∀ i, natBank h i ≠ rhalf) (hrfr : ∀ i, natBank h i ≠ rfr)
    (hrres : ∀ i, natBank h i ≠ rres) (hrf : rres ≠ rfr) (hw : 2 ≤ w) (x : Data n)
    {N K f : ℕ} (hbeta : x.regs rbeta = radix w) (hhalf : x.regs rhalf = w / 2)
    (hfr : x.regs rfr = f) (hnn : x.regs rnn = N) (hkk : x.regs rkk = K)
    (hfit : Fits w (f + alloc N K)) :
    ∃ y, ExecWithin w (call h rnn rkk rbeta rhalf rfr rres) x y (time N K + 7) ∧
      f ≤ y.regs rres ∧ NatAt w y.mem (y.regs rres) (N.choose K) (y.regs rfr) ∧
      f ≤ y.regs rfr ∧ y.regs rfr ≤ f + alloc N K ∧ (∀ a < f, y.mem a = x.mem a) ∧
      ∀ j, (∀ i, natBank h i ≠ j) → j ≠ rres → j ≠ rfr → y.regs j = x.regs j := by
  unfold call
  dsimp only
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have e₁ : x₁.regs (natBank h beta) = radix w := by subst hx₁; wram_simp [hbeta]
  have e₂ : x₁.regs (natBank h half) = w / 2 := by subst hx₁; wram_simp [hhalf]
  have e₃ : x₁.regs (natBank h frontier) = f := by subst hx₁; wram_simp [hfr]
  have e₄ : x₁.regs (natBank h nn) = N := by subst hx₁; wram_simp [hnn]
  have e₅ : x₁.regs (natBank h kk) = K := by subst hx₁; wram_simp [hkk]
  have ex : ∀ j, (∀ i, natBank h i ≠ j) → x₁.regs j = x.regs j := by
    intro j hj; subst hx₁; wram_simp
  wram_call (ChooseW.exec hw (x₁.comap (natBank h)) (N := N) (K := K) (f := f) e₁ e₂ e₃ e₄ e₅
    hfit)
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

/-- `ChooseW.stepTime` is monotone. -/
theorem stepTime_mono {N N' : ℕ} (hN : N ≤ N') : stepTime N ≤ stepTime N' := by
  unfold stepTime mulTime divTime NatDivMod.time
  have h₁ := NatPowW.natMul_time_mono (show N + 1 ≤ N' + 1 by omega) (le_refl 3)
  have h₂ := Nat.mul_le_mul (show 2 * N + 1 ≤ 2 * N' + 1 by omega)
    (show 70 * (2 * N + 3) + 160 ≤ 70 * (2 * N' + 3) + 160 by omega)
  omega

/-- `ChooseW.stepAlloc` is monotone. -/
theorem stepAlloc_mono {N N' : ℕ} (hN : N ≤ N') : stepAlloc N ≤ stepAlloc N' := by
  unfold stepAlloc mulAlloc divAlloc NatDivMod.alloc
  have h₂ := Nat.mul_le_mul (show 2 * N + 1 ≤ 2 * N' + 1 by omega)
    (show 2 * N + 2 * 3 + 6 ≤ 2 * N' + 2 * 3 + 6 by omega)
  omega

/-- `ChooseW.time` is monotone. -/
theorem time_mono {N N' K K' : ℕ} (hN : N ≤ N') (hK : K ≤ K') : time N K ≤ time N' K' := by
  unfold time
  have := Nat.mul_le_mul hK (show stepTime N + 2 ≤ stepTime N' + 2 by
    have := stepTime_mono hN; omega)
  omega

/-- `ChooseW.alloc` is monotone. -/
theorem alloc_mono {N N' K K' : ℕ} (hN : N ≤ N') (hK : K ≤ K') : alloc N K ≤ alloc N' K' := by
  unfold alloc
  have := Nat.mul_le_mul hK (stepAlloc_mono hN)
  omega

/-- **The instruction bound is polynomial**: `time N K ≤ 1000 (P + 1)^3` for `N, K ≤ P`. -/
theorem time_le_poly {N K P : ℕ} (hN : N ≤ P) (hK : K ≤ P) : time N K ≤ 1000 * (P + 1) ^ 3 := by
  have h₁ := time_mono hN hK
  have h₂ : time P P ≤ 1000 * (P + 1) ^ 3 := by
    unfold time stepTime mulTime divTime NatMul.time NatDivMod.time
    ring_nf
    omega
  omega

/-- **The memory bound is polynomial**: `alloc N K ≤ 100 (P + 1)^3` for `N, K ≤ P`. -/
theorem alloc_le_poly {N K P : ℕ} (hN : N ≤ P) (hK : K ≤ P) : alloc N K ≤ 100 * (P + 1) ^ 3 := by
  have h₁ := alloc_mono hN hK
  have h₂ : alloc P P ≤ 100 * (P + 1) ^ 3 := by
    unfold alloc stepAlloc mulAlloc divAlloc NatDivMod.alloc
    ring_nf
    omega
  omega

end ChooseW

end ShortestVectorLIP.WordRAM
