import ShortestVectorLIP.WordRAM.IQS.DataReduceCode
import ShortestVectorLIP.WordRAM.IQS.BlowupSel

/-!
# [IQS18] on the word RAM, XI: the parts of `RoundUpRank`

The routines of `RoundUpRankW` (`RoundUpRankW.lean`) besides data reduction. It proves no numbered lemma of the paper.

* `AffFillW`: the words `a, a + b, …, a + (K − 1) b` in the cells `A, …, A + K − 1` (the zero code vector, `a = b = 0`, and
  the table of the words `1, 2, …` of the candidate codes, `a = b = 1`).
* `RatSlotsW`: the rationals `0, 1, …, K − 1` in slots of `9` cells (`RatAt`), the rational `k` at `A + 9 k`: the
  pointers, the denominator block `[1, 1]`, the sign cell and the block of `k` (`NatOfWord`, at most `3` digits for a
  word).
* `CodeFamW`: the family `iqsCodeFam c` of the values of a code vector (`RatFamAt`), by the selection program
  `SelMatW.famCore` of `BlowupSel.lean` with the selector `CodeFamW.sel`: the entry `(g, i, j)` is the slot of the
  value of the code `c (g d² + i d + j)`, read from the code vector (`0` for `inl`, `k + 1` for `inr k`).

## Costs

`AffFillW.time K = 6 K + 5`, `RatSlotsW.time K = 48 K + 7`, `CodeFamW.time p d = famTime p d d 9 + 4`; the slots take `9 K`
cells and the family at most `famAlloc p d d`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### Affine fill -/

namespace AffFillW

/-- Input: the base `A` (preserved). -/
abbrev fA : Fin 8 := 0
/-- Input: the number `K` of cells (preserved). -/
abbrev fK : Fin 8 := 1
/-- Input: the first word `a`; the running word. -/
abbrev fV : Fin 8 := 2
/-- Input: the step `b` (preserved). -/
abbrev fS : Fin 8 := 3
/-- Constant one. -/
abbrev fOne : Fin 8 := 4
/-- The counter. -/
abbrev fI : Fin 8 := 5
/-- The address of the next cell. -/
abbrev fP : Fin 8 := 6

/-- One cell. -/
def body : Code .standard 8 := ram[ *fP ← fV; fV ← fV + fS; fP ← fP + fOne; fI ← fI + fOne ]

/-- **The affine fill**: `a + k b` into the cell `A + k`, for `k < K`. -/
def program : Code .standard 8 := ram[
  fOne ← #1; fI ← #0; fP ← fA;
  while fI < fK do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (K : ℕ) : ℕ := 6 * K + 5

/-- `time` is monotone. -/
theorem time_mono {K K' : ℕ} (h : K ≤ K') : time K ≤ time K' := by unfold time; omega

/-- The invariant after `i` cells, from the data `x₀` at the start of the loop. -/
def P (x₀ : Data 8) (A K a b i : ℕ) (y : Data 8) : Prop :=
  y.regs fK = K ∧ y.regs fS = b ∧ y.regs fOne = 1 ∧ y.regs fP = A + i ∧ y.regs fV = a + b * i ∧
    (∀ k < i, y.mem (A + k) = a + b * k) ∧ ∀ c, ¬(A ≤ c ∧ c < A + i) → y.mem c = x₀.mem c

/-- **One cell.** -/
theorem body_exec {w : ℕ} (x₀ : Data 8) {A K a b : ℕ} (hfit : Fits w (A + K + (a + b * K))) (y : Data 8)
    (hy : P x₀ A K a b (y.regs fI) y) (hlt : y.regs fI < K) :
    ∃ z, ExecWithin w body y z 4 ∧ P x₀ A K a b (y.regs fI + 1) z ∧ z.regs fI = y.regs fI + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs fI = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hK, hS, hO, hP, hV, hcells, hrest⟩ := hy
  have hb : b * (i + 1) ≤ b * K := Nat.mul_le_mul_left b hlt
  have hbi : b * (i + 1) = b * i + b := by ring
  have hf₁ : Fits w (a + b * i + b) := hfit.of_le (by omega)
  have hf₂ : Fits w (A + i + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (i + 1) := hfit.of_le (by omega)
  unfold body
  wram_exec [hK, hS, hO, hP, hV, hi]
  refine ⟨⟨by wram_simp [hK], by wram_simp [hS], by wram_simp [hO], by wram_simp; omega,
    by wram_simp; rw [hbi]; omega, fun k hk => ?_, fun c hc => ?_⟩, by wram_simp⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · have n : A + k ≠ A + i := by omega
      wram_simp
      exact hcells k hk'
    · wram_simp
  · have n : c ≠ A + i := by omega
    wram_simp
    exact hrest c (by omega)

/-- **The affine fill.** For `w ≥ 2`, the base `A`, the count `K`, the first word `a` and the step `b` in `fA`, `fK`,
`fV`, `fS`, the program writes `a + k b` into the cell `A + k` for every `k < K` and no other cell, within `time K`
instructions. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 8) {A K a b : ℕ} (hA : x.regs fA = A) (hK : x.regs fK = K)
    (hV : x.regs fV = a) (hS : x.regs fS = b) (hfit : Fits w (A + K + (a + b * K))) :
    ∃ y, ExecWithin w program x y (time K) ∧ (∀ k < K, y.mem (A + k) = a + b * k) ∧
      ∀ c, ¬(A ≤ c ∧ c < A + K) → y.mem c = x.mem c := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hfA : Fits w A := hfit.of_le (by omega)
  unfold program
  wram_exec [hA]
  refine WP.name fun x₀ hx₀ => ?_
  have hm₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have x₀I : x₀.regs fI = 0 := by subst hx₀; wram_simp
  have hP₀ : P x₀ A K a b 0 x₀ := by
    refine ⟨by subst hx₀; wram_simp [hK], by subst hx₀; wram_simp [hS], by subst hx₀; wram_simp,
      by subst hx₀; wram_simp [hA], by subst hx₀; wram_simp [hV]; omega, fun k hk => absurd hk (by omega),
      fun c _ => rfl⟩
  have hP₀' : P x₀ A K a b (x₀.regs fI) x₀ := by rw [x₀I]; exact hP₀
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := fI) (limit := fK) (N := K) (T := 4)
    (body := body) (P x₀ A K a b) (fun y hy => hy.1) (fun y hy hlt => body_exec x₀ hfit y hy hlt)
    (by rw [x₀I]; omega) hP₀'
  rw [x₀I, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨-, -, -, -, -, hcells, hrest⟩ := hPy
  refine ⟨by unfold time; omega, hcells, fun c hc => by rw [hrest c hc, hm₀]⟩

end AffFillW

/-! ### Slots of rationals -/

namespace RatSlotsW

/-- The word of `NatOfWord` (bank register `NatOfWord.vv`). -/
abbrev nVv : Fin 24 := 0
/-- The radix of `NatOfWord` (bank register `NatOfWord.beta`). -/
abbrev nBeta : Fin 24 := 1
/-- The frontier of `NatOfWord` (bank register `NatOfWord.frontier`). -/
abbrev nFrontier : Fin 24 := 2
/-- Input: the base `A` of the slots (preserved). -/
abbrev sA : Fin 24 := 10
/-- Input: the number `K` of slots (preserved). -/
abbrev sK : Fin 24 := 11
/-- Input: the radix (preserved). -/
abbrev sBeta : Fin 24 := 12
/-- Constant one. -/
abbrev sOne : Fin 24 := 13
/-- Constant zero. -/
abbrev sZero : Fin 24 := 14
/-- Constant nine, the stride. -/
abbrev sNine : Fin 24 := 15
/-- The counter `k`. -/
abbrev sI : Fin 24 := 16
/-- The slot `A + 9 k`. -/
abbrev sP : Fin 24 := 17
/-- Scratch. -/
abbrev sT : Fin 24 := 18
/-- Scratch. -/
abbrev sU : Fin 24 := 19

/-- The bank of `NatOfWord`. -/
theorem h10 : 10 ≤ 24 := by norm_num

/-- **One slot** `s`: the denominator pointer `s + 2` in `s + 1`, the block `[1, 1]` at `s + 2`, the numerator pointer
`s + 4` in `s`, the sign cell `0` at `s + 4` and the block of the counter at `s + 5`. -/
def body : Code .standard 24 := ram[
  sT ← sP + sOne; sU ← sT + sOne; *sT ← sU;
  *sU ← sOne; sU ← sU + sOne; *sU ← sOne;
  sU ← sU + sOne; *sP ← sU; *sU ← sZero; sU ← sU + sOne;
  nVv ← sI; nBeta ← sBeta; nFrontier ← sU;
  ⟪NatOfWord.program.rename (natBank h10)⟫;
  sP ← sP + sNine; sI ← sI + sOne ]

/-- **The slots** of the rationals `0, …, K − 1`. -/
def program : Code .standard 24 := ram[
  sOne ← #1; sZero ← #0; sNine ← #9; sI ← #0; sP ← sA;
  while sI < sK do [ ⟪body⟫ ] ]

/-- The instruction bound. -/
def time (K : ℕ) : ℕ := 48 * K + 7

/-- `time` is monotone. -/
theorem time_mono {K K' : ℕ} (h : K ≤ K') : time K ≤ time K' := by unfold time; omega

/-- **A rational slot**: the cells `s, …, s + 4` and the block of `v` at `s + 5` ending by `s + 9` hold the rational
`v`. -/
theorem ratAt_slot {w : ℕ} (hw : 2 ≤ w) {mem : ℕ → ℕ} {s v : ℕ} (h0 : mem s = s + 4) (h1 : mem (s + 1) = s + 2)
    (h2 : mem (s + 2) = 1) (h3 : mem (s + 3) = 1) (h4 : mem (s + 4) = 0) (hH : Holds w mem (s + 5) v)
    (hE : blockEnd w (s + 5) v ≤ s + 9) : RatAt w mem s (v : ℚ) (s + 9) := by
  refine ⟨by omega, ?_, ?_⟩
  · rw [h0, Rat.num_natCast]
    refine ⟨by rw [h4]; simp, ?_⟩
    rw [Int.natAbs_natCast, show s + 4 + 1 = s + 5 by omega]
    exact ⟨hH, hE⟩
  · rw [h1, Rat.den_natCast]
    refine ⟨NatAddBit.holds_one hw h2 (by rw [show s + 2 + 1 = s + 3 by omega, h3]), ?_⟩
    unfold blockEnd
    rw [NatAddBit.digitLen_one hw]
    omega

/-- The invariant after `i` slots, from the data `x₀` at the start of the loop. -/
def P (w : ℕ) (x₀ : Data 24) (A K i : ℕ) (y : Data 24) : Prop :=
  y.regs sK = K ∧ y.regs sBeta = radix w ∧ y.regs sOne = 1 ∧ y.regs sZero = 0 ∧ y.regs sNine = 9 ∧
    y.regs sP = A + 9 * i ∧ (∀ c < A, y.mem c = x₀.mem c) ∧ ∀ k < i, RatAt w y.mem (A + 9 * k) (k : ℚ) (A + 9 * i)

set_option maxHeartbeats 1000000 in
/-- **One slot.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 24) {A K : ℕ} (hfit : Fits w (A + 9 * K)) (y : Data 24)
    (hy : P w x₀ A K (y.regs sI) y) (hlt : y.regs sI < K) :
    ∃ z, ExecWithin w body y z 46 ∧ P w x₀ A K (y.regs sI + 1) z ∧ z.regs sI = y.regs sI + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs sI = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hK, hB, hO, hZ, hN, hP, hlow, hslots⟩ := hy
  obtain ⟨s, hs⟩ : ∃ s, A + 9 * i = s := ⟨_, rfl⟩
  rw [hs] at hP hslots
  have hs9 : s + 9 ≤ A + 9 * K := by omega
  have hfs : ∀ k ≤ 9, Fits w (s + k) := fun k hk => hfit.of_le (by omega)
  have hf₁ := hfs 1 (by omega)
  have hf₂ := hfs 2 (by omega)
  have hf₃ := hfs 3 (by omega)
  have hf₄ := hfs 4 (by omega)
  have hf₅ := hfs 5 (by omega)
  have hf₉ := hfs 9 (by omega)
  have hfi : Fits w i := hfit.of_le (by omega)
  have hfi₁ : Fits w (i + 1) := hfit.of_le (by omega)
  have hlen : digitLen w i ≤ 3 := digitLen_le_three hw hfi
  unfold body
  wram_exec [hP, hO, hZ, hB, hi]
  refine WP.name fun y₁ hy₁ => ?_
  have c₀ : y₁.mem s = s + 4 := by subst hy₁; wram_simp
  have c₁ : y₁.mem (s + 1) = s + 2 := by subst hy₁; wram_simp
  have c₂ : y₁.mem (s + 2) = 1 := by subst hy₁; wram_simp
  have c₃ : y₁.mem (s + 3) = 1 := by subst hy₁; wram_simp
  have c₄ : y₁.mem (s + 4) = 0 := by subst hy₁; wram_simp
  have hlow₁ : ∀ c < s, y₁.mem c = y.mem c := fun c hc => by
    have n₀ : c ≠ s := by omega
    have n₁ : c ≠ s + 1 := by omega
    have n₂ : c ≠ s + 2 := by omega
    have n₃ : c ≠ s + 3 := by omega
    have n₄ : c ≠ s + 4 := by omega
    subst hy₁; wram_simp
  have g_v : y₁.regs nVv = i := by subst hy₁; wram_simp [hi]
  have g_b : y₁.regs nBeta = radix w := by subst hy₁; wram_simp [hB]
  have g_f : y₁.regs nFrontier = s + 5 := by subst hy₁; wram_simp [hP]
  have hnat : NatOfWord.alloc (digitLen w i) ≤ 4 := by unfold NatOfWord.alloc; omega
  wram_call (NatOfWord.exec hw (y₁.comap (natBank h10)) (f := s + 5) g_b g_f
    (by show Fits w (y₁.regs nVv); rw [g_v]; exact hfi)
    (by show Fits w (s + 5 + NatOfWord.alloc (digitLen w (y₁.regs nVv))); rw [g_v]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨-, hH₂, hbe₂, hhi₂, hmem₂, -, -⟩, hout₂⟩
  have hH₂' : Holds w y₂.mem (s + 5) (y₁.regs nVv) := hH₂
  rw [g_v] at hH₂'
  have hbe₂' : blockEnd w (s + 5) (y₁.regs nVv) ≤ y₂.regs nFrontier := hbe₂
  rw [g_v] at hbe₂'
  have hhi₂' : y₂.regs nFrontier ≤ s + 5 + NatOfWord.alloc (digitLen w (y₁.regs nVv)) := hhi₂
  rw [g_v] at hhi₂'
  have hNT : NatOfWord.time (digitLen w (y₁.regs (natBank h10 NatOfWord.vv))) ≤ 31 := by
    show NatOfWord.time (digitLen w (y₁.regs nVv)) ≤ _
    rw [g_v]
    unfold NatOfWord.time
    omega
  have hm₂ : ∀ c < s + 5, y₂.mem c = y₁.mem c := hmem₂
  have k₂ : ∀ q : Fin 24, 10 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  have y₂P : y₂.regs sP = s := by rw [k₂ sP (by decide)]; subst hy₁; wram_simp [hP]
  have y₂N : y₂.regs sNine = 9 := by rw [k₂ sNine (by decide)]; subst hy₁; wram_simp [hN]
  have y₂I : y₂.regs sI = i := by rw [k₂ sI (by decide)]; subst hy₁; wram_simp [hi]
  have y₂O : y₂.regs sOne = 1 := by rw [k₂ sOne (by decide)]; subst hy₁; wram_simp [hO]
  have hnew : RatAt w y₂.mem s (i : ℚ) (s + 9) :=
    ratAt_slot hw (by rw [hm₂ s (by omega), c₀]) (by rw [hm₂ (s + 1) (by omega), c₁])
      (by rw [hm₂ (s + 2) (by omega), c₂]) (by rw [hm₂ (s + 3) (by omega), c₃])
      (by rw [hm₂ (s + 4) (by omega), c₄]) hH₂' (by omega)
  wram_exec [y₂P, y₂N, y₂I, y₂O]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, by wram_simp; omega, fun c hc => ?_, fun k hk => ?_⟩, by wram_simp⟩
  · wram_simp; rw [k₂ sK (by decide)]; subst hy₁; wram_simp [hK]
  · wram_simp; rw [k₂ sBeta (by decide)]; subst hy₁; wram_simp [hB]
  · wram_simp; exact y₂O
  · wram_simp; rw [k₂ sZero (by decide)]; subst hy₁; wram_simp [hZ]
  · wram_simp; exact y₂N
  · wram_simp
    rw [hm₂ c (by omega), hlow₁ c (by omega), hlow c hc]
  · wram_simp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · refine RatAt.mono (RatAt.mono_mem (hslots k hk') fun c hc => ?_) (by omega)
      rw [hm₂ c (by omega), hlow₁ c hc]
    · rw [show A + 9 * k = s by omega, show A + 9 * (k + 1) = s + 9 by omega]
      exact hnew

/-- **The slots of the rationals `0, …, K − 1`.** For `w ≥ 2`, the base `A`, the count `K` and the radix in `sA`,
`sK`, `sBeta`, and `A + 9 (K + 1)` fitting a word, the program writes the rational `k` at `A + 9 k` (`RatAt`, below
`A + 9 K`) for every `k < K`, within `time K` instructions. Memory below `A` is unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 24) {A K : ℕ} (hA : x.regs sA = A) (hK : x.regs sK = K)
    (hB : x.regs sBeta = radix w) (hfit' : Fits w (A + 9 * (K + 1))) :
    ∃ y, ExecWithin w program x y (time K) ∧ (∀ k < K, RatAt w y.mem (A + 9 * k) (k : ℚ) (A + 9 * K)) ∧
      ∀ c < A, y.mem c = x.mem c := by
  have hfit : Fits w (A + 9 * K) := hfit'.of_le (by omega)
  have h1 : Fits w 1 := fits_one (by omega)
  have h9 : Fits w 9 := hfit'.of_le (by omega)
  have hfA : Fits w A := hfit.of_le (by omega)
  unfold program
  wram_exec [hA]
  refine WP.name fun x₀ hx₀ => ?_
  have hm₀ : x₀.mem = x.mem := by subst hx₀; rfl
  have x₀I : x₀.regs sI = 0 := by subst hx₀; wram_simp
  have hP₀ : P w x₀ A K 0 x₀ := by
    refine ⟨by subst hx₀; wram_simp [hK], by subst hx₀; wram_simp [hB], by subst hx₀; wram_simp,
      by subst hx₀; wram_simp, by subst hx₀; wram_simp, by subst hx₀; wram_simp [hA], fun c _ => rfl,
      fun k hk => absurd hk (by omega)⟩
  have hP₀' : P w x₀ A K (x₀.regs sI) x₀ := by rw [x₀I]; exact hP₀
  obtain ⟨y, hrun, hPy, -⟩ := ExecWithin.loop_count (index := sI) (limit := sK) (N := K) (T := 46)
    (body := body) (P w x₀ A K) (fun y hy => hy.1) (fun y hy hlt => body_exec hw x₀ hfit y hy hlt)
    (by rw [x₀I]; omega) hP₀'
  rw [x₀I, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨-, -, -, -, -, -, hlow, hslots⟩ := hPy
  exact ⟨by unfold time; omega, hslots, fun c hc => by rw [hlow c hc, hm₀]⟩

end RatSlotsW

/-! ### The family of the values of a code vector -/

namespace CodeFamW

open SelMatW

/-- Selector input: the code vector. -/
abbrev cV : Fin 40 := 23
/-- Selector input: `d²`. -/
abbrev cDD : Fin 40 := 24
/-- Selector input: the slots of the rationals. -/
abbrev cA : Fin 40 := 25
/-- Selector input: the stride `9` of the slots. -/
abbrev cS : Fin 40 := 26
/-- Selector scratch. -/
abbrev s0 : Fin 40 := 32
/-- Selector scratch. -/
abbrev s1 : Fin 40 := 33

/-- **The selector**: the entry `(g, i, j)` points to the slot `A + 9 (w − 1)` of the word `w` of the code
`c (g d² + i d + j)` (the slot `0` for `w = 0`). -/
def sel : Code .standard 40 := ram[
  s0 ← gi * cDD; s1 ← ii * nc; s0 ← s0 + s1; s0 ← s0 + jj; s0 ← cV + s0;
  s1 ← *s0; s1 ← s1 - one; s1 ← s1 * cS; ptr ← cA + s1 ]

/-- **The family of the values of a code vector.** -/
def program : Code .standard 40 := ram[
  one ← #1; two ← #2; cS ← #9; cDD ← nr * nc; ⟪famCore sel⟫ ]

/-- The instruction bound. -/
def time (p d : ℕ) : ℕ := famTime p d d 9 + 4

/-- `time` is monotone. -/
theorem time_mono {p p' d d' : ℕ} (hp : p ≤ p') (hd : d ≤ d') : time p d ≤ time p' d' := by
  unfold time
  have := famTime_mono hp hd hd (le_refl 9)
  omega

set_option maxHeartbeats 1000000 in
/-- **The contract of the selector**: for the code vector `c` at `V` (entries below `N ≤ K`) and the slots of the
rationals `0, …, K − 1` at `A`, all below `f`, the selector points every entry `(g, i, j)` to a rational with value
`iqsCodeFam c g i j`. -/
theorem sel_spec {w : ℕ} (x : Data 40) {M₀ : ℕ → ℕ} {f p d V A K N : ℕ}
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} (hnc : x.regs nc = d) (hone : x.regs one = 1)
    (hV : x.regs cV = V) (hDD : x.regs cDD = d * d) (hA : x.regs cA = A) (hS : x.regs cS = 9)
    (hc : CodeVecAt M₀ V c f) (hok : IqsCodesOK N c) (hN : N ≤ K) (hK : 0 < K)
    (hslot : ∀ v < K, RatAt w M₀ (A + 9 * v) (v : ℚ) f) (hAf : A + 9 * K ≤ f) (hfit : Fits w f) :
    FamSelSpec w sel x M₀ f p d d 9 (iqsCodeFam c) := by
  intro g x₀ hg hx₀ y i j hi hj hii hjj hy hmem
  have r_gi : y.regs gi = g := by rw [hy gi (by decide) (by decide), hg]
  have r_nc : y.regs nc = d := by rw [hy nc (by decide) (by decide), hx₀ nc (by decide) (by decide), hnc]
  have r_one : y.regs one = 1 := by rw [hy one (by decide) (by decide), hx₀ one (by decide) (by decide), hone]
  have r_V : y.regs cV = V := by rw [hy cV (by decide) (by decide), hx₀ cV (by decide) (by decide), hV]
  have r_DD : y.regs cDD = d * d := by rw [hy cDD (by decide) (by decide), hx₀ cDD (by decide) (by decide), hDD]
  have r_A : y.regs cA = A := by rw [hy cA (by decide) (by decide), hx₀ cA (by decide) (by decide), hA]
  have r_S : y.regs cS = 9 := by rw [hy cS (by decide) (by decide), hx₀ cS (by decide) (by decide), hS]
  obtain ⟨t, ht⟩ : ∃ t : Fin (p * (d * d)), (iqsIdx p d).symm (g, (⟨i, hi⟩, ⟨j, hj⟩)) = t := ⟨_, rfl⟩
  have htv : (t : ℕ) = g * (d * d) + (i * d + j) := by rw [← ht, iqsIdx_symm_val]
  have htq := t.isLt
  have hVq := hc.1
  have hval : iqsCodeFam c g ⟨i, hi⟩ ⟨j, hj⟩ = iqsCodeVal (c t) := by rw [← ht]; rfl
  obtain ⟨W, hW⟩ : ∃ W, M₀ (V + t) = W := ⟨_, rfl⟩
  have hyW : y.mem (V + (↑g * (d * d) + i * d + j)) = W := by
    rw [hmem _ (by omega), ← hW]
    congr 1
    omega
  -- the word and the slot
  have hslotW : W - 1 < K ∧ RatAt w M₀ (A + (W - 1) * 9) (iqsCodeVal (c t)) f := by
    rcases hc.2 t with ⟨e, hz⟩ | ⟨k, e, hk⟩
    · rw [hW] at hz
      rw [e, hz]
      refine ⟨by omega, ?_⟩
      have := hslot 0 hK
      simpa [iqsCodeVal] using this
    · rw [hW] at hk
      have hkN : k < N := by
        rcases hok t with h' | ⟨k', hk', e'⟩
        · rw [e] at h'; exact absurd h' (by simp)
        · rw [e] at e'
          have : (k : ℚ) = k' := Sum.inr_injective e'
          have : k = k' := by exact_mod_cast this
          omega
      rw [e, hk, show k + 1 - 1 = k by omega]
      refine ⟨by omega, ?_⟩
      rw [show A + k * 9 = A + 9 * k by ring]
      exact hslot k (by omega)
  have hfW : Fits w (W - 1) := hfit.of_le (by omega)
  have hfW9 : Fits w ((W - 1) * 9) := hfit.of_le (by omega)
  have hfAW : Fits w (A + (W - 1) * 9) := hfit.of_le (by omega)
  have hgi : ↑g * (d * d) ≤ (t : ℕ) := by omega
  have hid : i * d ≤ (t : ℕ) := by omega
  have hf₁ : Fits w (↑g * (d * d)) := hfit.of_le (by omega)
  have hf₂ : Fits w (i * d) := hfit.of_le (by omega)
  have hf₃ : Fits w (↑g * (d * d) + i * d) := hfit.of_le (by omega)
  have hf₄ : Fits w (↑g * (d * d) + i * d + j) := hfit.of_le (by omega)
  have hf₅ : Fits w (V + (↑g * (d * d) + i * d + j)) := hfit.of_le (by omega)
  unfold sel
  wram_exec [r_gi, r_DD, hii, r_nc, hjj, r_V, hyW, r_one, r_S, r_A]
  refine ⟨by wram_simp, fun q hq hqp => ?_, ?_⟩
  · have n₀ : q ≠ s0 := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₁ : q ≠ s1 := fun e => by rw [e] at hq; exact absurd hq (by decide)
    wram_simp
  · wram_simp
    rw [hval]
    exact hslotW.2

/-- **The family of the values of a code vector.** For `w ≥ 2`, the frontier `F`, `p` in `np`, `d` in `nr` and `nc`,
the code vector `c` at `V` in `cV` (entries below `N ≤ K`, `0 < K`), the slots of the rationals `0, …, K − 1` at `A` in
`cA`, all below `F`, the program writes the family `iqsCodeFam c` (`RatFamAt`) at the frontier, within `time p d`
instructions and `famAlloc p d d` cells. Memory below `F` is unchanged. -/
theorem exec {w : ℕ} (x : Data 40) {F p d V A K N : ℕ} {c : Fin (p * (d * d)) → IqsCode (p * (d * d))}
    (hF : x.regs frontier = F) (hp : x.regs np = p) (hK : x.regs nr = d) (hL : x.regs nc = d)
    (hV : x.regs cV = V) (hA : x.regs cA = A) (hc : CodeVecAt x.mem V c F) (hok : IqsCodesOK N c) (hN : N ≤ K)
    (hK0 : 0 < K) (hslot : ∀ v < K, RatAt w x.mem (A + 9 * v) (v : ℚ) F) (hAF : A + 9 * K ≤ F)
    (hfit : Fits w (F + famAlloc p d d)) :
    ∃ y, ExecWithin w program x y (time p d) ∧ RatFamAt w y.mem (y.regs res) (iqsCodeFam c) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + famAlloc p d d ∧ (∀ a < F, y.mem a = x.mem a) := by
  have hfF : Fits w F := hfit.of_le (by omega)
  have h9 : Fits w 9 := hfF.of_le (by omega)
  have hdd : d * d ≤ famAlloc p d d := by unfold famAlloc; nlinarith
  have hfdd : Fits w (d * d) := hfit.of_le (by omega)
  have h1 : Fits w 1 := hfit.of_le (by omega)
  have h2 : Fits w 2 := hfit.of_le (by unfold famAlloc; omega)
  unfold program
  wram_exec [hK, hL]
  refine WP.name fun x₁ hx₁ => ?_
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ q : Fin 40, q ≠ one → q ≠ two → q ≠ cS → q ≠ cDD → x₁.regs q = x.regs q :=
    fun q n₁ n₂ n₃ n₄ => by subst hx₁; wram_simp
  wram_call (famCore_exec sel x₁ (M₀ := x.mem) (f := F) (F := F) (p := p) (K := d) (L := d) (T := 9)
    (val := iqsCodeFam c) (by rw [k₁ frontier (by decide) (by decide) (by decide) (by decide), hF]) le_rfl
    (by rw [k₁ np (by decide) (by decide) (by decide) (by decide), hp])
    (by rw [k₁ nr (by decide) (by decide) (by decide) (by decide), hK])
    (by rw [k₁ nc (by decide) (by decide) (by decide) (by decide), hL])
    (by subst hx₁; wram_simp) (by subst hx₁; wram_simp) (fun a _ => by rw [hm₁])
    (sel_spec x₁ (by rw [k₁ nc (by decide) (by decide) (by decide) (by decide), hL]) (by subst hx₁; wram_simp)
      (by rw [k₁ cV (by decide) (by decide) (by decide) (by decide), hV]) (by subst hx₁; wram_simp [hK, hL])
      (by rw [k₁ cA (by decide) (by decide) (by decide) (by decide), hA]) (by subst hx₁; wram_simp)
      hc hok hN hK0 hslot hAF hfF) hfit)
    with y ⟨hfam, hlo, hhi, hmem, -⟩
  exact ⟨by unfold time; omega, hfam, hlo, hhi, fun a ha => by rw [hmem a ha, hm₁]⟩

end CodeFamW

end ShortestVectorLIP.WordRAM.IqsW
