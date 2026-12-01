import ShortestVectorLIP.WordRAM.IQS.PreInRange

/-!
# [IQS18] on the word RAM: the span test through the Bareiss minor

The exit test of the Wong phase and the backward selection of the rank increment of [IQS18] Thm. 5.1 ([IQS17]
Algorithm 2) ask whether a list of vectors lies in the image of a matrix `A₀`:
`MaxMinorFinder.bareiss.spanInRange A₀ L = L.all (inRange A₀)` (`ShrunkSubspace/IQS/LinAlgF.lean`). This module runs it on
the word RAM by one range test (`InRangeW`, `WordRAM/IQS/PreInRange.lean`) per vector, without early exit. It proves no
numbered lemma of the paper.

## The program (`SpanInRangeW`, 152 registers)

For `j < |L|`: `InRangeW` on the `j`-th vector of the list (`FVecListAt L`); the flag drops to `0` at the first vector
outside the image.

## Costs

`time m n l K = l (InRangeW.time m n K + 19) + 7` and `alloc m n l K = l InRangeW.alloc m n K` for a list of `l`
vectors, `m = card α`, `n = card β` and inputs (`M`, `δ`, `adj S`, the vectors) of at most `K` bits; closed forms
`time m n l K ≤ 5200019 (l + 1) (m + 1) (n + 1)⁶ (K + 1)³` and `alloc m n l K ≤ 26200 l (m + 1) (n + 1)⁵ (K + 1)²`.

## Main results

* `SpanInRangeW.exec`, `SpanInRangeW.exec_rename`: the flag `(MaxMinorFinder.bareiss.spanInRange M L).toNat`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

namespace SpanInRangeW

variable {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] [DecidableEq α] [DecidableEq β]

/-! ### Registers and program -/

/-- `InRangeW` input `pm` (bank register). -/
abbrev irPm : Fin 152 := 122
/-- `InRangeW` input `pst` (bank register). -/
abbrev irPst : Fin 152 := 123
/-- `InRangeW` input `pdelta` (bank register). -/
abbrev irPdelta : Fin 152 := 124
/-- `InRangeW` input `padj` (bank register). -/
abbrev irPadj : Fin 152 := 125
/-- `InRangeW` input `pw` (bank register). -/
abbrev irPw : Fin 152 := 126
/-- `InRangeW` radix (bank register). -/
abbrev irBeta : Fin 152 := 127
/-- `InRangeW` half width (bank register). -/
abbrev irHalf : Fin 152 := 128
/-- `InRangeW` frontier (bank register). -/
abbrev irFrontier : Fin 152 := 129
/-- `InRangeW` flag (bank register). -/
abbrev irFlag : Fin 152 := 130
/-- Input: the matrix `M` (`FMatAt`; preserved). -/
abbrev pm : Fin 152 := 138
/-- Input: the final Bareiss state of `M` (`BareissStateAt`; preserved). -/
abbrev pst : Fin 152 := 139
/-- Input: `δ = bareiss.delta M` (`RatAt`; preserved). -/
abbrev pdelta : Fin 152 := 140
/-- Input: `adj S` (`MatAt`; preserved). -/
abbrev padj : Fin 152 := 141
/-- Input: the list `L` (`FVecListAt`; preserved). -/
abbrev pl : Fin 152 := 142
/-- The radix (preserved). -/
abbrev beta : Fin 152 := 143
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 152 := 144
/-- The frontier. -/
abbrev frontier : Fin 152 := 145
/-- Output: `1` if every vector of `L` lies in `im M`, `0` otherwise. -/
abbrev flag : Fin 152 := 146
/-- The number of vectors of `L`. -/
abbrev nl : Fin 152 := 147
/-- The loop index `j`. -/
abbrev jj : Fin 152 := 148
/-- Constant one. -/
abbrev one : Fin 152 := 149
/-- Constant two. -/
abbrev two : Fin 152 := 150
/-- Scratch. -/
abbrev t : Fin 152 := 151

/-- One vector: the range test of the `j`-th vector of `L` (`InRangeW`); the flag drops to `0` if it fails. -/
def body : Code .standard 152 := ram[
  t ← pl + two; t ← t + jj; t ← *t;
  irPm ← pm; irPst ← pst; irPdelta ← pdelta; irPadj ← padj; irPw ← t; irBeta ← beta; irHalf ← half;
  irFrontier ← frontier;
  ⟪InRangeW.program.rename (natBank (by norm_num))⟫;
  frontier ← irFrontier; t ← irFlag;
  if t = one then [ t ← one ] else [ flag ← #0 ];
  jj ← jj + one ]

/-- **The span test on the word RAM**: the flag `1`, then `body` for `j = 0, …, |L| - 1`. -/
def program : Code .standard 152 := ram[
  one ← #1; two ← #2; nl ← *pl; flag ← #1; jj ← #0;
  while jj < nl do [ ⟪body⟫ ] ]

/-! ### Costs -/

/-- The instruction bound, for a list of `l` vectors, an `m × n` matrix and inputs of at most `K` bits. -/
def time (m n l K : ℕ) : ℕ := l * (InRangeW.time m n K + 19) + 7

/-- The cells allocated at the frontier. -/
def alloc (m n l K : ℕ) : ℕ := l * InRangeW.alloc m n K

/-- `time` is monotone. -/
theorem time_mono {m m' n n' l l' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hl : l ≤ l') (hK : K ≤ K') :
    time m n l K ≤ time m' n' l' K' := by
  unfold time
  have := InRangeW.time_mono hm hn hK
  have := Nat.mul_le_mul hl (show InRangeW.time m n K + 19 ≤ InRangeW.time m' n' K' + 19 by omega)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' n n' l l' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hl : l ≤ l') (hK : K ≤ K') :
    alloc m n l K ≤ alloc m' n' l' K' := by
  unfold alloc
  exact Nat.mul_le_mul hl (InRangeW.alloc_mono hm hn hK)

/-- **Closed form of `time`.** `SpanInRangeW.time m n l K ≤ 5200019 (l + 1) (m + 1) (n + 1)⁶ (K + 1)³`. -/
theorem time_le (m n l K : ℕ) : time m n l K ≤ 5200019 * (l + 1) * (m + 1) * (n + 1) ^ 6 * (K + 1) ^ 3 := by
  unfold time
  have h := InRangeW.time_le m n K
  obtain ⟨Z, hZ⟩ : ∃ Z, (m + 1) * (n + 1) ^ 6 * (K + 1) ^ 3 = Z := ⟨_, rfl⟩
  have e₁ : 5200000 * (m + 1) * (n + 1) ^ 6 * (K + 1) ^ 3 = 5200000 * Z := by rw [← hZ]; ring
  rw [e₁] at h
  have hZ1 : 1 ≤ Z := by rw [← hZ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have h₂ : l * (InRangeW.time m n K + 19) ≤ l * (5200019 * Z) := Nat.mul_le_mul_left _ (by omega)
  have e₂ : 5200019 * (l + 1) * (m + 1) * (n + 1) ^ 6 * (K + 1) ^ 3 = l * (5200019 * Z) + 5200019 * Z := by
    rw [← hZ]; ring
  rw [e₂]
  omega

/-- **Closed form of `alloc`.** `SpanInRangeW.alloc m n l K ≤ 26200 l (m + 1) (n + 1)⁵ (K + 1)²`. -/
theorem alloc_le (m n l K : ℕ) : alloc m n l K ≤ 26200 * l * (m + 1) * (n + 1) ^ 5 * (K + 1) ^ 2 := by
  unfold alloc
  have h := Nat.mul_le_mul_left l (InRangeW.alloc_le m n K)
  calc _ ≤ _ := h
    _ = _ := by ring

/-! ### One vector -/

/-- The invariant of the loop after `j` vectors, from the data `x₀` at its start (frontier `F₀`): the registers other
than the flag, the frontier, the index and the scratch, the flag (`1` iff the first `j` vectors lie in `im M`), the
frontier, and the memory below `F₀`. -/
def SInv (x₀ : Data 152) (M : Matrix α β ℚ) (L : List (α → ℚ)) (F₀ A : ℕ) (j : ℕ) (y : Data 152) : Prop :=
  (∀ r : Fin 152, 138 ≤ r.val → r ≠ flag → r ≠ frontier → r ≠ jj → r ≠ t → y.regs r = x₀.regs r) ∧
    y.regs flag = (if ∀ j' : Fin L.length, (j' : ℕ) < j → MaxMinorFinder.bareiss.inRange M (L.get j') = true
      then 1 else 0) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + j * A ∧ (∀ a < F₀, y.mem a = x₀.mem a)

set_option maxHeartbeats 1000000 in
/-- **One vector.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 152) {M : Matrix α β ℚ} {L : List (α → ℚ)}
    {K F₀ PM PS PD PA PL : ℕ}
    (r_pm : x₀.regs pm = PM) (r_pst : x₀.regs pst = PS) (r_pd : x₀.regs pdelta = PD) (r_pa : x₀.regs padj = PA)
    (r_pl : x₀.regs pl = PL) (r_one : x₀.regs one = 1) (r_two : x₀.regs two = 2) (r_beta : x₀.regs beta = radix w)
    (r_half : x₀.regs half = w / 2)
    (hM : FMatAt w x₀.mem PM M F₀) (hst : BareissStateAt w x₀.mem PS (MaxMinorFinder.bareissState M) F₀)
    (hδ : RatAt w x₀.mem PD (MaxMinorFinder.bareiss.delta M) F₀)
    (hadj : MatAt w x₀.mem PA
      (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate F₀)
    (hL : FVecListAt w x₀.mem PL L F₀) (hMb : ∀ i j, ratBits (M i j) ≤ K)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hadjb : ∀ a c,
      ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ K)
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ K)
    (hfit : Fits w (F₀ + L.length * InRangeW.alloc (FinEnum.card α) (FinEnum.card β) K)) (y : Data 152)
    (hy : SInv x₀ M L F₀ (InRangeW.alloc (FinEnum.card α) (FinEnum.card β) K) (y.regs jj) y)
    (hlt : y.regs jj < L.length) :
    ∃ z, ExecWithin w body y z (InRangeW.time (FinEnum.card α) (FinEnum.card β) K + 17) ∧
      SInv x₀ M L F₀ (InRangeW.alloc (FinEnum.card α) (FinEnum.card β) K) (y.regs jj + 1) z ∧
      z.regs jj = y.regs jj + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jj = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hflag, hF0, hF1, hmem⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF0 hF1
  set A := InRangeW.alloc (FinEnum.card α) (FinEnum.card β) K with hA
  have hAt : F + A ≤ F₀ + L.length * A := by
    have : (j + 1) * A ≤ L.length * A := Nat.mul_le_mul_right A hlt
    rw [Nat.succ_mul] at this
    omega
  have g : ∀ r : Fin 152, 138 ≤ r.val → r ≠ flag → r ≠ frontier → r ≠ jj → r ≠ t → y.regs r = x₀.regs r := hregs
  have s_pm : y.regs pm = PM := by rw [g pm (by decide) (by decide) (by decide) (by decide) (by decide), r_pm]
  have s_pst : y.regs pst = PS := by rw [g pst (by decide) (by decide) (by decide) (by decide) (by decide), r_pst]
  have s_pd : y.regs pdelta = PD := by rw [g pdelta (by decide) (by decide) (by decide) (by decide) (by decide), r_pd]
  have s_pa : y.regs padj = PA := by rw [g padj (by decide) (by decide) (by decide) (by decide) (by decide), r_pa]
  have s_pl : y.regs pl = PL := by rw [g pl (by decide) (by decide) (by decide) (by decide) (by decide), r_pl]
  have s_one : y.regs one = 1 := by rw [g one (by decide) (by decide) (by decide) (by decide) (by decide), r_one]
  have s_two : y.regs two = 2 := by rw [g two (by decide) (by decide) (by decide) (by decide) (by decide), r_two]
  have s_beta : y.regs beta = radix w := by
    rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide), r_beta]
  have s_half : y.regs half = w / 2 := by
    rw [g half (by decide) (by decide) (by decide) (by decide) (by decide), r_half]
  have hPL : PL + 1 + L.length < F₀ := hL.1
  have hcell : y.mem (PL + 2 + j) = x₀.mem (PL + 2 + j) := hmem _ (by omega)
  have hv : FVecAt w y.mem (y.mem (PL + 2 + j)) (L.get ⟨j, hlt⟩) F := by
    rw [hcell]
    exact ((hL.2.2.2 ⟨j, hlt⟩).mono_mem hmem).mono hF0
  have hf₁ : Fits w (PL + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (PL + 2 + j) := hfit.of_le (by omega)
  unfold body
  wram_exec [s_pl, s_two, hj, s_pm, s_pst, s_pd, s_pa, s_beta, s_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (InRangeW.exec hw (x₁.comap (natBank (k := 138) (n := 152) (by norm_num))) (M := M)
    (u := L.get ⟨j, hlt⟩) (K := K) (f := F)
    (by show x₁.regs irBeta = radix w; subst hx₁; wram_simp [s_beta])
    (by show x₁.regs irHalf = w / 2; subst hx₁; wram_simp [s_half])
    (by show x₁.regs irFrontier = F; subst hx₁; wram_simp [hF])
    (by show FMatAt w x₁.mem (x₁.regs irPm) M F; rw [em₁]; subst hx₁; wram_simp [s_pm]
        exact (hM.mono_mem hmem).mono hF0)
    (by show BareissStateAt w x₁.mem (x₁.regs irPst) _ F; rw [em₁]; subst hx₁; wram_simp [s_pst]
        exact (hst.mono_mem hmem).mono hF0)
    (by show RatAt w x₁.mem (x₁.regs irPdelta) _ F; rw [em₁]; subst hx₁; wram_simp [s_pd]
        exact (hδ.mono_mem hmem).mono hF0)
    (by show MatAt w x₁.mem (x₁.regs irPadj) _ F; rw [em₁]; subst hx₁; wram_simp [s_pa]
        exact RatVec.matAt_mono (hadj.mono_mem hmem) hF0)
    (by show FVecAt w x₁.mem (x₁.regs irPw) _ F; rw [em₁]; subst hx₁; wram_simp; exact hv)
    hMb hδb hadjb (fun i => hLb _ (List.get_mem _ _) i) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hfl₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs irFrontier = F' := ⟨_, rfl⟩
  have hfl₁' : y₁.regs irFlag = (MaxMinorFinder.bareiss.inRange M (L.get ⟨j, hlt⟩)).toNat := hfl₁
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + A := hF₁ ▸ hhi₁
  have k₁ : ∀ r : Fin 152, 138 ≤ r.val → y₁.regs r = x₁.regs r := fun r hr => hout₁ r (natBank_ne _ hr)
  have t_one : y₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hx₁; wram_simp [s_one]
  have t_jj : y₁.regs jj = j := by rw [k₁ jj (by decide)]; subst hx₁; wram_simp [hj]
  have t_flag : y₁.regs flag = y.regs flag := by rw [k₁ flag (by decide)]; subst hx₁; wram_simp
  have kr : ∀ r : Fin 152, 138 ≤ r.val → r ≠ t → y₁.regs r = y.regs r := fun r hr n₁ => by
    rw [k₁ r hr]
    have m₁ : r ≠ irPm := RatVec.fin_ne_of_lt hr (by decide)
    have m₂ : r ≠ irPst := RatVec.fin_ne_of_lt hr (by decide)
    have m₃ : r ≠ irPdelta := RatVec.fin_ne_of_lt hr (by decide)
    have m₄ : r ≠ irPadj := RatVec.fin_ne_of_lt hr (by decide)
    have m₅ : r ≠ irPw := RatVec.fin_ne_of_lt hr (by decide)
    have m₆ : r ≠ irBeta := RatVec.fin_ne_of_lt hr (by decide)
    have m₇ : r ≠ irHalf := RatVec.fin_ne_of_lt hr (by decide)
    have m₈ : r ≠ irFrontier := RatVec.fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  have hmy : ∀ a < F₀, y₁.mem a = x₀.mem a := fun a ha => by rw [hmem₁ a (by omega), em₁, hmem a ha]
  have hstep : (if ∀ j' : Fin L.length, (j' : ℕ) < j + 1 → MaxMinorFinder.bareiss.inRange M (L.get j') = true
      then 1 else 0) = if MaxMinorFinder.bareiss.inRange M (L.get ⟨j, hlt⟩) = true
        then (if ∀ j' : Fin L.length, (j' : ℕ) < j → MaxMinorFinder.bareiss.inRange M (L.get j') = true
          then 1 else 0) else 0 :=
    InRangeW.flag_step (fun j' => MaxMinorFinder.bareiss.inRange M (L.get j')) (fun _ => true) hlt
  by_cases hin : MaxMinorFinder.bareiss.inRange M (L.get ⟨j, hlt⟩) = true
  · have ho : y₁.regs irFlag = 1 := by rw [hfl₁', hin]; rfl
    rw [ite_eq_left hin] at hstep
    wram_exec [hF₁, ho, t_one, t_jj]
    refine ⟨⟨fun r hr n₁ n₂ n₃ n₄ => ?_, ?_, by wram_simp; omega, ?_,
      fun a ha => by wram_simp; exact hmy a ha⟩, by wram_simp⟩
    · wram_simp
      rw [kr r hr n₄]
      exact g r hr n₁ n₂ n₃ n₄
    · wram_simp
      rw [t_flag, hflag, hstep]
    · wram_simp
      have : (j + 1) * A = j * A + A := Nat.succ_mul j A
      omega
  · have ho : y₁.regs irFlag ≠ 1 := by
      rw [hfl₁']
      cases e : MaxMinorFinder.bareiss.inRange M (L.get ⟨j, hlt⟩)
      · decide
      · exact absurd e hin
    rw [ite_eq_right hin] at hstep
    wram_exec [hF₁, ho, t_one, t_jj]
    refine ⟨⟨fun r hr n₁ n₂ n₃ n₄ => ?_, ?_, by wram_simp; omega, ?_,
      fun a ha => by wram_simp; exact hmy a ha⟩, by wram_simp⟩
    · wram_simp
      rw [kr r hr n₄]
      exact g r hr n₁ n₂ n₃ n₄
    · wram_simp
      rw [hstep]
    · wram_simp
      have : (j + 1) * A = j * A + A := Nat.succ_mul j A
      omega

/-! ### The program -/

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
/-- The flag of the span test, as a `Bool.toNat`. -/
theorem toNat_spanInRange [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (M : Matrix α β ℚ)
    (L : List (α → ℚ)) : (MaxMinorFinder.bareiss.spanInRange M L).toNat =
      if ∀ j : Fin L.length, MaxMinorFinder.bareiss.inRange M (L.get j) = true then 1 else 0 := by
  have hiff : MaxMinorFinder.bareiss.spanInRange M L = true ↔
      ∀ j : Fin L.length, MaxMinorFinder.bareiss.inRange M (L.get j) = true := by
    rw [MaxMinorFinder.spanInRange, List.all_eq_true]
    constructor
    · exact fun h j => h _ (List.get_mem _ _)
    · intro h v hv
      obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hv
      exact h j
  by_cases h : ∀ j : Fin L.length, MaxMinorFinder.bareiss.inRange M (L.get j) = true
  · rw [ite_eq_left h, hiff.2 h]; rfl
  · rw [ite_eq_right h]
    have : MaxMinorFinder.bareiss.spanInRange M L = false := by
      cases e : MaxMinorFinder.bareiss.spanInRange M L
      · rfl
      · exact absurd (hiff.1 e) h
    rw [this]; rfl

/-- **The span test on the word RAM.** For `w ≥ 2`, a matrix `M : Matrix α β ℚ` at `pm` (`FMatAt`), its final Bareiss
state at `pst` (`BareissStateAt`), `δ = bareiss.delta M` at `pdelta` (`RatAt`), the adjugate `adj S` of the maximal minor
at `padj` (`MatAt`) and a list `L` of vectors `α → ℚ` at `pl` (`FVecListAt`), all below the frontier `f`, every entry of
`M`, `δ`, `adj S` and the vectors of at most `K` bits, the radix in `beta`, `w / 2` in `half`, and the largest address
`f + alloc m n |L| K` fitting a word, the program leaves in `flag` the value
`(MaxMinorFinder.bareiss.spanInRange M L).toNat` (`1` iff every vector of `L` lies in `im M`), within
`time m n |L| K` instructions; all new cells lie in `[f, f + alloc m n |L| K)`. Memory below `f`, the radix, `half` and
the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 152) {M : Matrix α β ℚ} {L : List (α → ℚ)} {K f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : FMatAt w x.mem (x.regs pm) M f)
    (hst : BareissStateAt w x.mem (x.regs pst) (MaxMinorFinder.bareissState M) f)
    (hδ : RatAt w x.mem (x.regs pdelta) (MaxMinorFinder.bareiss.delta M) f)
    (hadj : MatAt w x.mem (x.regs padj)
      (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate f)
    (hL : FVecListAt w x.mem (x.regs pl) L f) (hMb : ∀ i j, ratBits (M i j) ≤ K)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hadjb : ∀ a c,
      ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ K)
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ K)
    (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) L.length K)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) L.length K) ∧
      y.regs flag = (MaxMinorFinder.bareiss.spanInRange M L).toNat ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (FinEnum.card α) (FinEnum.card β) L.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pm = x.regs pm ∧ y.regs pst = x.regs pst ∧ y.regs pdelta = x.regs pdelta ∧
      y.regs padj = x.regs padj ∧ y.regs pl = x.regs pl := by
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hPL] at hL ⊢
  have hlen : x.mem PL = L.length := hL.length_eq
  have hal : alloc (FinEnum.card α) (FinEnum.card β) L.length K =
      L.length * InRangeW.alloc (FinEnum.card α) (FinEnum.card β) K := rfl
  rw [hal] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  unfold program
  wram_exec [hPL, hlen]
  refine WP.name fun x₀ hx₀ => ?_
  have e_mem : x₀.mem = x.mem := by subst hx₀; rfl
  have e_jj : x₀.regs jj = 0 := by subst hx₀; wram_simp
  have e_flag : x₀.regs flag = 1 := by subst hx₀; wram_simp
  have e_nl : x₀.regs nl = L.length := by subst hx₀; wram_simp [hPL, hlen]
  have e_one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have e_two : x₀.regs two = 2 := by subst hx₀; wram_simp
  have e_r : ∀ r : Fin 152, r ≠ one → r ≠ two → r ≠ nl → r ≠ flag → r ≠ jj → x₀.regs r = x.regs r := by
    intro r h₁ h₂ h₃ h₄ h₅; subst hx₀; wram_simp
  have hI₀ : SInv x₀ M L f (InRangeW.alloc (FinEnum.card α) (FinEnum.card β) K) (x₀.regs jj) x₀ := by
    rw [e_jj]
    refine ⟨fun _ _ _ _ _ _ => rfl, ?_, by rw [e_r frontier (by decide) (by decide) (by decide) (by decide)
      (by decide), hf], by rw [e_r frontier (by decide) (by decide) (by decide) (by decide) (by decide), hf]; omega,
      fun _ _ => rfl⟩
    rw [e_flag, ite_eq_left (fun j' hj' => absurd hj' (Nat.not_lt_zero _))]
  obtain ⟨y, hrun, ⟨hregs, hflag, hF0, hF1, hmem⟩, -⟩ := ExecWithin.loop_count (index := jj) (limit := nl)
    (N := L.length) (T := InRangeW.time (FinEnum.card α) (FinEnum.card β) K + 17) (body := body)
    (SInv x₀ M L f (InRangeW.alloc (FinEnum.card α) (FinEnum.card β) K))
    (fun z hz => by rw [hz.1 nl (by decide) (by decide) (by decide) (by decide) (by decide), e_nl])
    (body_exec hw x₀ (e_r pm (by decide) (by decide) (by decide) (by decide) (by decide))
      (e_r pst (by decide) (by decide) (by decide) (by decide) (by decide))
      (e_r pdelta (by decide) (by decide) (by decide) (by decide) (by decide))
      (e_r padj (by decide) (by decide) (by decide) (by decide) (by decide))
      (by rw [e_r pl (by decide) (by decide) (by decide) (by decide) (by decide), hPL]) e_one e_two
      (by rw [e_r beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta])
      (by rw [e_r half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf])
      (by rw [e_mem]; exact hM) (by rw [e_mem]; exact hst) (by rw [e_mem]; exact hδ) (by rw [e_mem]; exact hadj)
      (by rw [e_mem]; exact hL) hMb hδb hadjb hLb hfit)
    (by omega) hI₀
  rw [e_jj, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have g : ∀ r : Fin 152, 138 ≤ r.val → r ≠ flag → r ≠ frontier → r ≠ jj → r ≠ t → y.regs r = x₀.regs r := hregs
  have eT : L.length * (InRangeW.time (FinEnum.card α) (FinEnum.card β) K + 17 + 2) =
      L.length * (InRangeW.time (FinEnum.card α) (FinEnum.card β) K + 19) := rfl
  refine ⟨by unfold time; omega, ?_, by omega, by omega, fun a ha => by rw [hmem a ha, e_mem], ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hflag, toNat_spanInRange]
    congr 1
    apply propext
    exact ⟨fun H j => H j j.2, fun H j _ => H j⟩
  · rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide),
      e_r beta (by decide) (by decide) (by decide) (by decide) (by decide), hbeta]
  · rw [g half (by decide) (by decide) (by decide) (by decide) (by decide),
      e_r half (by decide) (by decide) (by decide) (by decide) (by decide), hhalf]
  · rw [g pm (by decide) (by decide) (by decide) (by decide) (by decide),
      e_r pm (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [g pst (by decide) (by decide) (by decide) (by decide) (by decide),
      e_r pst (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [g pdelta (by decide) (by decide) (by decide) (by decide) (by decide),
      e_r pdelta (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [g padj (by decide) (by decide) (by decide) (by decide) (by decide),
      e_r padj (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [g pl (by decide) (by decide) (by decide) (by decide) (by decide),
      e_r pl (by decide) (by decide) (by decide) (by decide) (by decide), hPL]

/-- **The span test on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 152 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {M : Matrix α β ℚ} {L : List (α → ℚ)} {K f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hM : FMatAt w x.mem (x.regs (g pm)) M f)
    (hst : BareissStateAt w x.mem (x.regs (g pst)) (MaxMinorFinder.bareissState M) f)
    (hδ : RatAt w x.mem (x.regs (g pdelta)) (MaxMinorFinder.bareiss.delta M) f)
    (hadj : MatAt w x.mem (x.regs (g padj))
      (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate f)
    (hL : FVecListAt w x.mem (x.regs (g pl)) L f) (hMb : ∀ i j, ratBits (M i j) ≤ K)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hadjb : ∀ a c,
      ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ K)
    (hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ K)
    (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) L.length K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (FinEnum.card α) (FinEnum.card β) L.length K) ∧
      y.regs (g flag) = (MaxMinorFinder.bareiss.spanInRange M L).toNat ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc (FinEnum.card α) (FinEnum.card β) L.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pm) = x.regs (g pm) ∧ y.regs (g pst) = x.regs (g pst) ∧ y.regs (g pdelta) = x.regs (g pdelta) ∧
      y.regs (g padj) = x.regs (g padj) ∧ y.regs (g pl) = x.regs (g pl) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hM hst hδ hadj hL hMb hδb hadjb hLb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end SpanInRangeW

end ShortestVectorLIP.WordRAM.IqsW
