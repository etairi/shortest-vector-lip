import ShortestVectorLIP.WordRAM.IQS.AdjW
import ShortestVectorLIP.WordRAM.IQS.KerListW

/-!
# [IQS18] on the word RAM: the data of `A₀` in the rank increment

The rank increment `incrementRank MaxMinorFinder.bareiss A₀ …` ([IQS18] Thm. 5.1; [IQS17] Algorithm 2) reads, through
the derived operations of the Bareiss finder (`pre`, `inRange`, `kerList`), the final Bareiss state of `A₀`, the
determinant `δ` of its maximal minor `S`, the adjugate `adj S` and the kernel list. Level F recomputes them in every
call; the word-RAM program computes them once per `incrementRank` (plan §4.3) and stores them in the record
`A0DataAt` (`Data.lean`): four pointers. This module is that program, `A0DataW` (166 registers). It proves no numbered
lemma of the paper.

## The program

`FinderW` (bank `0, …, 119`), `DeltaW` (bank `0, …, 76`), `AdjW` (bank `0, …, 154`) and `KerListW` (bank `0, …, 127`) in
turn, then the record of the four results at the frontier.

## Costs

For `m = card α`, `n = card β` and entries of `A₀` of height at most `2 ^ b`, the kernel list is run with the bit bound
`kerBits m n b = AdjW.mulBits m n b + 2 b + 2` on the entries of `A₀`, `δ` and `adj S` (`ratBits_le_of_ratHeightLE`,
`ratBits_bareiss_delta_le`, `AdjW.ratBits_adjugate_bareissMinor_le`), and

* `time m n b = FinderW.time m n b + DeltaW.time m n b + AdjW.time m n b + KerListW.time m n (kerBits m n b) + 60`;
* `alloc m n b = FinderW.alloc m n b + DeltaW.alloc m n b + AdjW.alloc m n b + KerListW.alloc m n (kerBits m n b) + 4`.

Closed forms (`time_le`, `alloc_le`): `time m n b ≤ 6 · 10¹⁰ (m + 1) (n + 1)¹¹ (b + 1)³` (the kernel list dominates) and
`alloc m n b ≤ 2 · 10⁷ (m + 1) (n + 1)⁹ (b + 1)²`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace A0DataW

/-! ### Registers and program -/

/-- `FinderW.pm` in its bank. -/
abbrev fPm : Fin 166 := 111
/-- `FinderW.beta` in its bank. -/
abbrev fBeta : Fin 166 := 112
/-- `FinderW.half` in its bank. -/
abbrev fHalf : Fin 166 := 113
/-- `FinderW.frontier` in its bank. -/
abbrev fFrontier : Fin 166 := 114
/-- `FinderW.res` in its bank. -/
abbrev fRes : Fin 166 := 115
/-- `DeltaW.pm` in its bank. -/
abbrev dPm : Fin 166 := 57
/-- `DeltaW.pst` in its bank. -/
abbrev dPst : Fin 166 := 58
/-- `DeltaW.beta` in its bank. -/
abbrev dBeta : Fin 166 := 59
/-- `DeltaW.half` in its bank. -/
abbrev dHalf : Fin 166 := 60
/-- `DeltaW.frontier` in its bank. -/
abbrev dFrontier : Fin 166 := 61
/-- `DeltaW.res` in its bank. -/
abbrev dRes : Fin 166 := 62
/-- `AdjW.pm` in its bank. -/
abbrev aPm : Fin 166 := 124
/-- `AdjW.pst` in its bank. -/
abbrev aPst : Fin 166 := 125
/-- `AdjW.pdelta` in its bank. -/
abbrev aPd : Fin 166 := 126
/-- `AdjW.beta` in its bank. -/
abbrev aBeta : Fin 166 := 127
/-- `AdjW.half` in its bank. -/
abbrev aHalf : Fin 166 := 128
/-- `AdjW.frontier` in its bank. -/
abbrev aFrontier : Fin 166 := 129
/-- `AdjW.res` in its bank. -/
abbrev aRes : Fin 166 := 130
/-- `KerListW.pm` in its bank. -/
abbrev kPm : Fin 166 := 103
/-- `KerListW.pst` in its bank. -/
abbrev kPst : Fin 166 := 104
/-- `KerListW.pdelta` in its bank. -/
abbrev kPd : Fin 166 := 105
/-- `KerListW.padj` in its bank. -/
abbrev kPa : Fin 166 := 106
/-- `KerListW.beta` in its bank. -/
abbrev kBeta : Fin 166 := 107
/-- `KerListW.half` in its bank. -/
abbrev kHalf : Fin 166 := 108
/-- `KerListW.frontier` in its bank. -/
abbrev kFrontier : Fin 166 := 109
/-- `KerListW.res` in its bank. -/
abbrev kRes : Fin 166 := 110
/-- Input: the address of the matrix `A₀` (`FMatAt`; preserved). -/
abbrev pm : Fin 166 := 155
/-- The radix (preserved). -/
abbrev beta : Fin 166 := 156
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 166 := 157
/-- The frontier. -/
abbrev frontier : Fin 166 := 158
/-- Output: the address of the record (`A0DataAt`). -/
abbrev res : Fin 166 := 159
/-- The address of the final Bareiss state. -/
abbrev qst : Fin 166 := 160
/-- The address of `δ`. -/
abbrev qd : Fin 166 := 161
/-- The address of `adj S`. -/
abbrev qa : Fin 166 := 162
/-- The address of the kernel list. -/
abbrev qk : Fin 166 := 163
/-- Address scratch. -/
abbrev addr : Fin 166 := 164
/-- Constant one. -/
abbrev one : Fin 166 := 165

/-- **The data of `A₀`**: the Bareiss state, `δ`, `adj S` and the kernel list, then their record. -/
def program : Code .standard 166 := ram[
  one ← #1;
  fPm ← pm; fBeta ← beta; fHalf ← half; fFrontier ← frontier;
  ⟪FinderW.program.rename (natBank (by norm_num))⟫;
  qst ← fRes; frontier ← fFrontier;
  dPm ← pm; dPst ← qst; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪DeltaW.program.rename (natBank (by norm_num))⟫;
  qd ← dRes; frontier ← dFrontier;
  aPm ← pm; aPst ← qst; aPd ← qd; aBeta ← beta; aHalf ← half; aFrontier ← frontier;
  ⟪AdjW.program.rename (natBank (by norm_num))⟫;
  qa ← aRes; frontier ← aFrontier;
  kPm ← pm; kPst ← qst; kPd ← qd; kPa ← qa; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪KerListW.program.rename (natBank (by norm_num))⟫;
  qk ← kRes; frontier ← kFrontier;
  res ← frontier; *res ← qst; addr ← res + one; *addr ← qd; addr ← addr + one; *addr ← qa;
  addr ← addr + one; *addr ← qk; frontier ← addr + one ]

/-! ### Costs -/

/-- The bit bound of the inputs of the kernel list: the entries of `A₀`, `δ` and `adj S`. -/
def kerBits (m n b : ℕ) : ℕ := AdjW.mulBits m n b + 2 * b + 2

/-- The instruction bound. -/
def time (m n b : ℕ) : ℕ :=
  FinderW.time m n b + DeltaW.time m n b + AdjW.time m n b + KerListW.time m n (kerBits m n b) + 60

/-- The cells allocated at the frontier. -/
def alloc (m n b : ℕ) : ℕ :=
  FinderW.alloc m n b + DeltaW.alloc m n b + AdjW.alloc m n b + KerListW.alloc m n (kerBits m n b) + 4

/-- `kerBits` is monotone. -/
theorem kerBits_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    kerBits m n b ≤ kerBits m' n' b' := by
  unfold kerBits
  have := AdjW.mulBits_mono hm hn hb
  omega

/-- `time` is monotone. -/
theorem time_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') : time m n b ≤ time m' n' b' := by
  unfold time
  have h₁ := FinderW.time_mono hm hn hb
  have h₂ := DeltaW.time_mono hm hn hb
  have h₃ := AdjW.time_mono hm hn hb
  have h₄ := KerListW.time_mono hm hn (kerBits_mono hm hn hb)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    alloc m n b ≤ alloc m' n' b' := by
  unfold alloc
  have h₁ := FinderW.alloc_mono hm hn hb
  have h₂ := DeltaW.alloc_mono hm hn hb
  have h₃ := AdjW.alloc_mono hm hn hb
  have h₄ := KerListW.alloc_mono hm hn (kerBits_mono hm hn hb)
  omega

/-- `kerBits m n b + 1 ≤ 67 (n + 1)² (b + 1)`. -/
theorem kerBits_succ_le (m n b : ℕ) : kerBits m n b + 1 ≤ 67 * (n + 1) ^ 2 * (b + 1) := by
  unfold kerBits
  have h₁ := AdjW.mulBits_succ_le m n b
  have h₂ : b + 1 ≤ (n + 1) ^ 2 * (b + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have e : 67 * (n + 1) ^ 2 * (b + 1) = 65 * (n + 1) ^ 2 * (b + 1) + 2 * ((n + 1) ^ 2 * (b + 1)) := by ring
  omega

/-- **Closed form of `time`.** `A0DataW.time m n b ≤ 6 · 10¹⁰ (m + 1) (n + 1)¹¹ (b + 1)³`. -/
theorem time_le (m n b : ℕ) : time m n b ≤ 60000000000 * (m + 1) * (n + 1) ^ 11 * (b + 1) ^ 3 := by
  unfold time
  have h₁ := FinderW.time_le m n b
  have h₂ := DeltaW.time_le m n b
  have h₃ := AdjW.time_le m n b
  have h₄ := KerListW.time_le m n (kerBits m n b)
  have hK := kerBits_succ_le m n b
  have hK3 : (kerBits m n b + 1) ^ 3 ≤ 300763 * ((n + 1) ^ 6 * (b + 1) ^ 3) := by
    calc (kerBits m n b + 1) ^ 3 ≤ (67 * (n + 1) ^ 2 * (b + 1)) ^ 3 := Nat.pow_le_pow_left hK 3
      _ = 300763 * ((n + 1) ^ 6 * (b + 1) ^ 3) := by ring
  obtain ⟨X, hX⟩ : ∃ X, (m + 1) * (n + 1) ^ 11 * (b + 1) ^ 3 = X := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hm1 : 1 ≤ m + 1 := by omega
  have hn1 : 1 ≤ n + 1 := by omega
  have hb1 : 1 ≤ b + 1 := by omega
  have k₁ : 36000 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 ≤ 36000 * X := by
    rw [← hX]
    calc 36000 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 = 36000 * ((m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2) := by ring
      _ ≤ 36000 * ((m + 1) * (n + 1) ^ 11 * (b + 1) ^ 3) := by gcongr <;> omega
  have k₂ : 82000 * (n + 1) ^ 4 * (b + 1) ^ 2 ≤ 82000 * X := by
    rw [← hX]
    calc 82000 * (n + 1) ^ 4 * (b + 1) ^ 2 = 82000 * (1 * (n + 1) ^ 4 * (b + 1) ^ 2) := by ring
      _ ≤ 82000 * ((m + 1) * (n + 1) ^ 11 * (b + 1) ^ 3) := by gcongr <;> omega
  have k₃ : 10000000 * (n + 1) ^ 8 * (b + 1) ^ 2 ≤ 10000000 * X := by
    rw [← hX]
    calc 10000000 * (n + 1) ^ 8 * (b + 1) ^ 2 = 10000000 * (1 * (n + 1) ^ 8 * (b + 1) ^ 2) := by ring
      _ ≤ 10000000 * ((m + 1) * (n + 1) ^ 11 * (b + 1) ^ 3) := by gcongr <;> omega
  have k₄ : 171000 * (n + 1) ^ 5 * (kerBits m n b + 1) ^ 3 ≤ 51430473000 * X := by
    rw [← hX]
    calc 171000 * (n + 1) ^ 5 * (kerBits m n b + 1) ^ 3
        ≤ 171000 * (n + 1) ^ 5 * (300763 * ((n + 1) ^ 6 * (b + 1) ^ 3)) := Nat.mul_le_mul_left _ hK3
      _ = 51430473000 * (1 * (n + 1) ^ 11 * (b + 1) ^ 3) := by ring
      _ ≤ 51430473000 * ((m + 1) * (n + 1) ^ 11 * (b + 1) ^ 3) := by gcongr
  have e : 60000000000 * (m + 1) * (n + 1) ^ 11 * (b + 1) ^ 3 = 60000000000 * X := by rw [← hX]; ring
  rw [e]
  omega

/-- **Closed form of `alloc`.** `A0DataW.alloc m n b ≤ 2 · 10⁷ (m + 1) (n + 1)⁹ (b + 1)²`. -/
theorem alloc_le (m n b : ℕ) : alloc m n b ≤ 20000000 * (m + 1) * (n + 1) ^ 9 * (b + 1) ^ 2 := by
  unfold alloc
  have h₁ := FinderW.alloc_le m n b
  have h₂ := DeltaW.alloc_le m n b
  have h₃ := AdjW.alloc_le m n b
  have h₄ := KerListW.alloc_le m n (kerBits m n b)
  have hK := kerBits_succ_le m n b
  have hK2 : (kerBits m n b + 1) ^ 2 ≤ 4489 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by
    calc (kerBits m n b + 1) ^ 2 ≤ (67 * (n + 1) ^ 2 * (b + 1)) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 4489 * ((n + 1) ^ 4 * (b + 1) ^ 2) := by ring
  obtain ⟨X, hX⟩ : ∃ X, (m + 1) * (n + 1) ^ 9 * (b + 1) ^ 2 = X := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hn1 : 1 ≤ n + 1 := by omega
  have k₁ : 1300 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 ≤ 1300 * X := by
    rw [← hX]
    calc 1300 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 = 1300 * ((m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2) := by ring
      _ ≤ 1300 * ((m + 1) * (n + 1) ^ 9 * (b + 1) ^ 2) := by gcongr; omega
  have k₂ : 1700 * (n + 1) ^ 4 * (b + 1) ^ 2 ≤ 1700 * X := by
    rw [← hX]
    calc 1700 * (n + 1) ^ 4 * (b + 1) ^ 2 = 1700 * (1 * (n + 1) ^ 4 * (b + 1) ^ 2) := by ring
      _ ≤ 1700 * ((m + 1) * (n + 1) ^ 9 * (b + 1) ^ 2) := by gcongr <;> omega
  have k₃ : 210000 * (n + 1) ^ 8 * (b + 1) ^ 2 ≤ 210000 * X := by
    rw [← hX]
    calc 210000 * (n + 1) ^ 8 * (b + 1) ^ 2 = 210000 * (1 * (n + 1) ^ 8 * (b + 1) ^ 2) := by ring
      _ ≤ 210000 * ((m + 1) * (n + 1) ^ 9 * (b + 1) ^ 2) := by gcongr <;> omega
  have k₄ : 4013 * (n + 1) ^ 5 * (kerBits m n b + 1) ^ 2 ≤ 18014357 * X := by
    rw [← hX]
    calc 4013 * (n + 1) ^ 5 * (kerBits m n b + 1) ^ 2
        ≤ 4013 * (n + 1) ^ 5 * (4489 * ((n + 1) ^ 4 * (b + 1) ^ 2)) := Nat.mul_le_mul_left _ hK2
      _ = 18014357 * (1 * (n + 1) ^ 9 * (b + 1) ^ 2) := by ring
      _ ≤ 18014357 * ((m + 1) * (n + 1) ^ 9 * (b + 1) ^ 2) := by gcongr; omega
  have e : 20000000 * (m + 1) * (n + 1) ^ 9 * (b + 1) ^ 2 = 20000000 * X := by rw [← hX]; ring
  rw [e]
  omega

/-! ### The program -/

set_option maxHeartbeats 1000000 in
/-- **The data of `A₀` on the word RAM.** For `w ≥ 2`, a matrix `A₀ : Matrix α β ℚ` at `pm` (`FMatAt`) below the
frontier `f`, with entries of height at most `2 ^ b`, the radix in `beta` and `w / 2` in `half`, and the largest
address `f + alloc m n b` fitting a word (`m = card α`, `n = card β`), the program writes the record `A0DataAt` of `A₀`
(the final Bareiss state, `δ = bareiss.delta A₀`, the adjugate of the Bareiss minor and `bareiss.kerList A₀`) at the
address in `res`, at or above `f`, within `time m n b` instructions; all new cells lie in `[f, f + alloc m n b)`. Memory
below `f`, the radix, `half` and `pm` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 166) {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]
    [DecidableEq α] [DecidableEq β] {M : Matrix α β ℚ} {b f : ℕ} (hbeta : x.regs beta = radix w)
    (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f) (hM : FMatAt w x.mem (x.regs pm) M f)
    (hb : ∀ i j, RatHeightLE b (M i j)) (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) b)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) b) ∧
      A0DataAt w y.mem (y.regs res) M (y.regs frontier) ∧ f ≤ y.regs res ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + alloc (FinEnum.card α) (FinEnum.card β) b ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pm = x.regs pm := by
  obtain ⟨pM, hpM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  rw [hpM] at hM ⊢
  unfold alloc at hfit ⊢
  unfold time
  -- the bit bounds of the kernel list
  have hMb : ∀ i j, ratBits (M i j) ≤ kerBits (FinEnum.card α) (FinEnum.card β) b := fun i j => by
    have := ratBits_le_of_ratHeightLE (hb i j); unfold kerBits; omega
  have hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ kerBits (FinEnum.card α) (FinEnum.card β) b := by
    have h₁ := ratBits_bareiss_delta_le M hb
    have h₂ : deltaMakeBits (FinEnum.card α) (FinEnum.card β) b ≤ AdjW.mulBits (FinEnum.card α) (FinEnum.card β) b := by
      unfold AdjW.mulBits; omega
    unfold kerBits; omega
  have hadjb : ∀ a c, ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows
      (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ kerBits (FinEnum.card α) (FinEnum.card β) b :=
    fun a c => by
    have : ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate
        a c) ≤ AdjW.mulBits (FinEnum.card α) (FinEnum.card β) b := AdjW.ratBits_adjugate_bareissMinor_le M hb a c
    unfold kerBits; omega
  have h1 : Fits w 1 := hfit.of_le (by omega)
  unfold program
  -- the finder
  wram_exec [hpM, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (FinderW.exec hw (x₁.comap (natBank (k := 120) (n := 166) (by norm_num))) (M := M) (b := b) (f := f)
    (by show x₁.regs fBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs fHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs fFrontier = f; subst hx₁; wram_simp [hf])
    (by show FMatAt w x₁.mem (x₁.regs fPm) M f; rw [em₁]; subst hx₁; wram_simp [hpM]; exact hM)
    hb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hst₁, -, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨Q₁, hQ₁⟩ : ∃ q, y₁.regs fRes = q := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F, y₁.regs fFrontier = F := ⟨_, rfl⟩
  have hst₁' : BareissStateAt w y₁.mem Q₁ (MaxMinorFinder.bareissState M) F₁ := by
    rw [← hQ₁, ← hF₁]; exact hst₁
  have hlo₁' : f ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ f + FinderW.alloc (FinEnum.card α) (FinEnum.card β) b := by rw [← hF₁]; exact hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have g₁ : ∀ q : Fin 166, 120 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ (by omega))
  have k₁ : y₁.regs pm = pM ∧ y₁.regs beta = radix w ∧ y₁.regs half = w / 2 ∧ y₁.regs one = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [g₁ _ (by decide)] <;> subst hx₁ <;> wram_simp [hpM, hbeta, hhalf]
  obtain ⟨k₁m, k₁β, k₁h, k₁o⟩ := k₁
  have hM₁ : FMatAt w y₁.mem pM M F₁ := (hM.mono_mem fun a ha => hm₁ a ha).mono hlo₁'
  -- the determinant
  wram_exec [hQ₁, hF₁, k₁m, k₁β, k₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (DeltaW.exec hw (x₂.comap (natBank (k := 77) (n := 166) (by norm_num))) (M := M) (b := b) (f := F₁)
    (by show x₂.regs dBeta = radix w; subst hx₂; wram_simp [k₁β])
    (by show x₂.regs dHalf = w / 2; subst hx₂; wram_simp [k₁h])
    (by show x₂.regs dFrontier = F₁; subst hx₂; wram_simp [hF₁])
    (by show FMatAt w x₂.mem (x₂.regs dPm) M F₁; rw [em₂]; subst hx₂; wram_simp [k₁m]; exact hM₁)
    (by show BareissStateAt w x₂.mem (x₂.regs dPst) _ F₁; rw [em₂]; subst hx₂; wram_simp [hQ₁]; exact hst₁')
    hb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hδ₂, hres₂, hlo₂, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ q, y₂.regs dRes = q := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F, y₂.regs dFrontier = F := ⟨_, rfl⟩
  have hδ₂' : RatAt w y₂.mem Q₂ (MaxMinorFinder.bareiss.delta M) F₂ := by rw [← hQ₂, ← hF₂]; exact hδ₂
  have hres₂' : F₁ ≤ Q₂ := by rw [← hQ₂]; exact hres₂
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + DeltaW.alloc (FinEnum.card α) (FinEnum.card β) b := by rw [← hF₂]; exact hhi₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have g₂ : ∀ q : Fin 166, 77 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ (by omega))
  have k₂ : y₂.regs pm = pM ∧ y₂.regs beta = radix w ∧ y₂.regs half = w / 2 ∧ y₂.regs one = 1 ∧
      y₂.regs qst = Q₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₂ _ (by decide)] <;> subst hx₂ <;> wram_simp [k₁m, k₁β, k₁h, k₁o, hQ₁]
  obtain ⟨k₂m, k₂β, k₂h, k₂o, k₂s⟩ := k₂
  have hM₂ : FMatAt w y₂.mem pM M F₂ := (hM₁.mono_mem fun a ha => hm₂ a ha).mono hlo₂'
  have hst₂ : BareissStateAt w y₂.mem Q₁ (MaxMinorFinder.bareissState M) F₂ :=
    (hst₁'.mono_mem fun a ha => hm₂ a ha).mono hlo₂'
  -- the adjugate
  wram_exec [hQ₂, hF₂, k₂m, k₂β, k₂h, k₂s]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (AdjW.exec hw (x₃.comap (natBank (k := 155) (n := 166) (by norm_num))) (M := M) (b := b) (f := F₂)
    (by show x₃.regs aBeta = radix w; subst hx₃; wram_simp [k₂β])
    (by show x₃.regs aHalf = w / 2; subst hx₃; wram_simp [k₂h])
    (by show x₃.regs aFrontier = F₂; subst hx₃; wram_simp [hF₂])
    (by show FMatAt w x₃.mem (x₃.regs aPm) M F₂; rw [em₃]; subst hx₃; wram_simp [k₂m]; exact hM₂)
    (by show BareissStateAt w x₃.mem (x₃.regs aPst) _ F₂; rw [em₃]; subst hx₃; wram_simp [k₂s]; exact hst₂)
    (by show RatAt w x₃.mem (x₃.regs aPd) _ F₂; rw [em₃]; subst hx₃; wram_simp [hQ₂]; exact hδ₂')
    hb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hadj₃, -, hlo₃, hhi₃, hmem₃, -, -, -, -, -⟩, hout₃⟩
  obtain ⟨Q₃, hQ₃⟩ : ∃ q, y₃.regs aRes = q := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F, y₃.regs aFrontier = F := ⟨_, rfl⟩
  have hadj₃' : MatAt w y₃.mem Q₃ (M.submatrix (MaxMinorFinder.bareissMinor M).rows
      (MaxMinorFinder.bareissMinor M).cols).adjugate F₃ := by rw [← hQ₃, ← hF₃]; exact hadj₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + AdjW.alloc (FinEnum.card α) (FinEnum.card β) b := by rw [← hF₃]; exact hhi₃
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have g₃ : ∀ q : Fin 166, 155 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq => hout₃ q (natBank_ne _ (by omega))
  have k₃ : y₃.regs pm = pM ∧ y₃.regs beta = radix w ∧ y₃.regs half = w / 2 ∧ y₃.regs one = 1 ∧
      y₃.regs qst = Q₁ ∧ y₃.regs qd = Q₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₃ _ (by decide)] <;> subst hx₃ <;>
      wram_simp [k₂m, k₂β, k₂h, k₂o, k₂s, hQ₂]
  obtain ⟨k₃m, k₃β, k₃h, k₃o, k₃s, k₃d⟩ := k₃
  have hM₃ : FMatAt w y₃.mem pM M F₃ := (hM₂.mono_mem fun a ha => hm₃ a ha).mono hlo₃'
  have hst₃ : BareissStateAt w y₃.mem Q₁ (MaxMinorFinder.bareissState M) F₃ :=
    (hst₂.mono_mem fun a ha => hm₃ a ha).mono hlo₃'
  have hδ₃ : RatAt w y₃.mem Q₂ (MaxMinorFinder.bareiss.delta M) F₃ :=
    (hδ₂'.mono_mem fun a ha => hm₃ a ha).mono hlo₃'
  -- the kernel list
  wram_exec [hQ₃, hF₃, k₃m, k₃β, k₃h, k₃s, k₃d]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  wram_call (KerListW.exec hw (x₄.comap (natBank (k := 128) (n := 166) (by norm_num))) (M := M) (K := kerBits (FinEnum.card α) (FinEnum.card β) b) (f := F₃)
    (by show x₄.regs kBeta = radix w; subst hx₄; wram_simp [k₃β])
    (by show x₄.regs kHalf = w / 2; subst hx₄; wram_simp [k₃h])
    (by show x₄.regs kFrontier = F₃; subst hx₄; wram_simp [hF₃])
    (by show FMatAt w x₄.mem (x₄.regs kPm) M F₃; rw [em₄]; subst hx₄; wram_simp [k₃m]; exact hM₃)
    (by show BareissStateAt w x₄.mem (x₄.regs kPst) _ F₃; rw [em₄]; subst hx₄; wram_simp [k₃s]; exact hst₃)
    (by show RatAt w x₄.mem (x₄.regs kPd) _ F₃; rw [em₄]; subst hx₄; wram_simp [k₃d]; exact hδ₃)
    (by show MatAt w x₄.mem (x₄.regs kPa) _ F₃; rw [em₄]; subst hx₄; wram_simp [hQ₃]; exact hadj₃')
    hMb hδb hadjb (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hker₄, hlo₄, hhi₄, hmem₄, -, -, -, -, -, -⟩, hout₄⟩
  obtain ⟨Q₄, hQ₄⟩ : ∃ q, y₄.regs kRes = q := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F, y₄.regs kFrontier = F := ⟨_, rfl⟩
  have hker₄' : FVecListAt w y₄.mem Q₄ (MaxMinorFinder.bareiss.kerList M) F₄ := by rw [← hQ₄, ← hF₄]; exact hker₄
  have hlo₄' : F₃ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F₃ + KerListW.alloc (FinEnum.card α) (FinEnum.card β)
      (kerBits (FinEnum.card α) (FinEnum.card β) b) := by rw [← hF₄]; exact hhi₄
  have hm₄ : ∀ a < F₃, y₄.mem a = y₃.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  have g₄ : ∀ q : Fin 166, 128 ≤ q.val → y₄.regs q = x₄.regs q := fun q hq => hout₄ q (natBank_ne _ (by omega))
  have k₄ : y₄.regs pm = pM ∧ y₄.regs beta = radix w ∧ y₄.regs half = w / 2 ∧ y₄.regs one = 1 ∧
      y₄.regs qst = Q₁ ∧ y₄.regs qd = Q₂ ∧ y₄.regs qa = Q₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g₄ _ (by decide)] <;> subst hx₄ <;>
      wram_simp [k₃m, k₃β, k₃h, k₃o, k₃s, k₃d, hQ₃]
  obtain ⟨k₄m, k₄β, k₄h, k₄o, k₄s, k₄d, k₄a⟩ := k₄
  have hst₄ : BareissStateAt w y₄.mem Q₁ (MaxMinorFinder.bareissState M) F₄ :=
    (hst₃.mono_mem fun a ha => hm₄ a ha).mono hlo₄'
  have hδ₄ : RatAt w y₄.mem Q₂ (MaxMinorFinder.bareiss.delta M) F₄ := (hδ₃.mono_mem fun a ha => hm₄ a ha).mono hlo₄'
  have hadj₄ : MatAt w y₄.mem Q₃ (M.submatrix (MaxMinorFinder.bareissMinor M).rows
      (MaxMinorFinder.bareissMinor M).cols).adjugate F₄ := RatVec.matAt_mono (hadj₃'.mono_mem fun a ha => hm₄ a ha) hlo₄'
  have hmem : ∀ a < f, y₄.mem a = x.mem a := fun a ha => by
    rw [hm₄ a (by omega), hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
  have hf₁ : Fits w (F₄ + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (F₄ + 1 + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (F₄ + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (F₄ + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  -- the record
  wram_exec [hQ₄, hF₄, k₄o, k₄s, k₄d, k₄a]
  refine ⟨⟨by wram_simp; omega, ?_, ?_, ?_, ?_⟩, by wram_simp; omega, by wram_simp; omega,
    by wram_simp; omega, fun a ha => by wram_simp; exact hmem a ha, by wram_simp [k₄β], by wram_simp [k₄h],
    by wram_simp [k₄m]⟩
  · wram_simp
    exact (hst₄.mono_mem fun a ha => by simp only [Function.update_apply]; split_ifs <;> omega).mono (by omega)
  · wram_simp
    exact (hδ₄.mono_mem fun a ha => by simp only [Function.update_apply]; split_ifs <;> omega).mono (by omega)
  · wram_simp
    exact RatVec.matAt_mono (hadj₄.mono_mem fun a ha => by simp only [Function.update_apply]; split_ifs <;> omega)
      (by omega)
  · wram_simp
    exact (hker₄'.mono_mem fun a ha => by simp only [Function.update_apply]; split_ifs <;> omega).mono (by omega)

/-- **The data of `A₀` on renamed registers.** `A0DataW.exec` for the program run on the registers chosen by an
injective `g`; the registers outside the image of `g` are unchanged. -/
theorem exec_rename {r w : ℕ} (g : Fin 166 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] [DecidableEq α] [DecidableEq β]
    {M : Matrix α β ℚ} {b f : ℕ} (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hf : x.regs (g frontier) = f) (hM : FMatAt w x.mem (x.regs (g pm)) M f)
    (hb : ∀ i j, RatHeightLE b (M i j)) (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (FinEnum.card α) (FinEnum.card β) b) ∧
      A0DataAt w y.mem (y.regs (g res)) M (y.regs (g frontier)) ∧ f ≤ y.regs (g res) ∧ f ≤ y.regs (g frontier) ∧
      y.regs (g frontier) ≤ f + alloc (FinEnum.card α) (FinEnum.card β) b ∧ (∀ a < f, y.mem a = x.mem a) ∧
      y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧ y.regs (g pm) = x.regs (g pm) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hM hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hframe⟩

end A0DataW

end ShortestVectorLIP.WordRAM.IqsW
