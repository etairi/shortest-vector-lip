import ShortestVectorLIP.WordRAM.IQS.GridTestBounds

/-!
# [IQS18] on the word RAM, VII: the grid test

The rank tests of [IQS17] Algorithm 1 (lines 5 and 8; Prop. 4.8, §4.4.1), `iqsTestAt mode B d r Y c`, on the word RAM:
an implementation of the contract `TestSpec mode` (`Specs.lean`) from one of `EvSpec mode`. It proves no numbered lemma
of the paper.

By `iqsTestAt_eq_any` the test is a loop over the indices `t < N²` of the grid, `N = iqsGridSide mode d r`: at the point
`(t mod N, t / N)` the evaluation (`EvSpec mode`, in the bank `0, …, 255`) writes the rational matrix
`iqsEvMat mode B d Y c a b` and `φ(d)`, and `IsoRankW` (`clearDenoms` and Bareiss–Jordan elimination over all columns,
in the bank `0, …, 127`) its rank, which is the rank of the Bareiss finder (`rk_eq_ratRank`); the loop stops at the first
point where the rank is at least `r φ(d)` (the counter jumps to `N²`). Every iteration starts from the same frontier, so
the scratch of the calls is reused.

* `GridTestW.program mode E`: the program (`320` registers); `GridTestW.time E`: its cost, the grid size times one
  iteration (`iterTime`: the evaluation at the bit size `gtBits d r l`, and `IsoRankW` at the height `gtExp`, both at
  monotone upper bounds of their arguments).
* **`GridTestW.exec`**: the contract of `TestSpec mode`, and **`GridTestW.testSpec E : TestSpec mode`**.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace GridTestW

/-! ### Registers -/

/-- The evaluation's input `B` (bank register `evPb`). -/
abbrev bPb : Fin 320 := 240
/-- The evaluation's input `d` (bank register `evD`). -/
abbrev bD : Fin 320 := 241
/-- The evaluation's input `Y` (bank register `evPy`). -/
abbrev bPy : Fin 320 := 242
/-- The evaluation's input `c` (bank register `evPc`). -/
abbrev bPc : Fin 320 := 243
/-- The evaluation's input `a` (bank register `evA`). -/
abbrev bA : Fin 320 := 244
/-- The evaluation's input `b` (bank register `evB`). -/
abbrev bB : Fin 320 := 245
/-- The evaluation's radix (bank register `evBeta`). -/
abbrev bBeta : Fin 320 := 246
/-- The evaluation's half width (bank register `evHalf`). -/
abbrev bHalf : Fin 320 := 247
/-- The evaluation's frontier (bank register `evFrontier`). -/
abbrev bFr : Fin 320 := 248
/-- The evaluation's output matrix (bank register `evRes`). -/
abbrev bRes : Fin 320 := 249
/-- The evaluation's output `φ(d)` (bank register `evPhi`). -/
abbrev bPhi : Fin 320 := 250
/-- The table of `IsoRankW` (bank register `IsoRankW.pm`). -/
abbrev kPm : Fin 320 := 120
/-- The radix of `IsoRankW` (bank register `IsoRankW.beta`). -/
abbrev kBeta : Fin 320 := 121
/-- The half width of `IsoRankW` (bank register `IsoRankW.half`). -/
abbrev kHalf : Fin 320 := 122
/-- The frontier of `IsoRankW` (bank register `IsoRankW.frontier`). -/
abbrev kFr : Fin 320 := 123
/-- The rank of `IsoRankW` (bank register `IsoRankW.rk`). -/
abbrev kRk : Fin 320 := 124
/-- The side `N` of the grid. -/
abbrev gN : Fin 320 := 256
/-- `N²`. -/
abbrev gNN : Fin 320 := 257
/-- The index `t` of the grid point. -/
abbrev gT : Fin 320 := 258
/-- The tested matrix. -/
abbrev gPm : Fin 320 := 259
/-- `φ(d)`. -/
abbrev gPhi : Fin 320 := 260
/-- The rank of the tested matrix. -/
abbrev gRk : Fin 320 := 261
/-- The threshold `r φ(d)`. -/
abbrev gThr : Fin 320 := 262
/-- Constant one. -/
abbrev gOne : Fin 320 := 263
/-- The frontier after the evaluation. -/
abbrev gF1 : Fin 320 := 265

/-! ### The program -/

/-- The side of the grid: `2 d r + 1` for line 5, `d r + 1` for line 8. -/
def sideCode : Bool → Code .standard 320
  | false => ram[ gN ← tsR * tsD; gN ← gN + gN; gN ← gN + gOne ]
  | true => ram[ gN ← tsR * tsD; gN ← gN + gOne ]

/-- **One grid point** `t`: the evaluation at `(t mod N, t / N)`, the rank of the matrix, and the comparison with
`r φ(d)`; on success the flag is set and the counter jumps to `N²`. -/
def body (E : Code .standard 256) : Code .standard 320 := ram[
  bA ← gT % gN; bB ← gT / gN;
  bPb ← tsPb; bD ← tsD; bPy ← tsPy; bPc ← tsPc; bBeta ← tsBeta; bHalf ← tsHalf; bFr ← tsFrontier;
  ⟪E.rename (natBank (by norm_num))⟫;
  gPm ← bRes; gPhi ← bPhi; gF1 ← bFr;
  kPm ← gPm; kBeta ← tsBeta; kHalf ← tsHalf; kFr ← gF1;
  ⟪IsoRankW.program.rename (natBank (by norm_num))⟫;
  gRk ← kRk; gThr ← tsR * gPhi;
  if gRk < gThr then [ gT ← gT + gOne ] else [ tsFlag ← gOne; gT ← gNN ] ]

/-- **The grid test** of `TestSpec mode`, for the code `E` of `EvSpec mode`. -/
def program (mode : Bool) (E : Code .standard 256) : Code .standard 320 := ram[
  gOne ← #1; ⟪sideCode mode⟫; gNN ← gN * gN; gT ← #0; tsFlag ← #0;
  while gT < gNN do [ ⟪body E⟫ ] ]

/-! ### Costs -/

/-- The instruction bound of one grid point: the evaluation at the bit size `gtBits d r l` and `IsoRankW` (instructions
and cells) at the height `gtExp`, on at most `m d²` rows and `n d²` columns. -/
def iterTime {mode : Bool} (E : EvSpec mode) (p m n d r h l : ℕ) : ℕ :=
  E.time p m n d h (gtBits d r l) + isoRankCost (m * d * d) (n * d * d) (gtExp p d h (gtBits d r l)) + 30

/-- The instruction bound of the grid test: at most `(2 d r + 1)²` grid points. -/
def time {mode : Bool} (E : EvSpec mode) (p m n d r h l : ℕ) : ℕ :=
  (r * (2 * d) + 1) * (r * (2 * d) + 1) * (iterTime E p m n d r h l + 2) + 20

/-- `iterTime` is monotone. -/
theorem iterTime_mono {mode : Bool} (E : EvSpec mode) {p m n d r h l p' m' n' d' r' h' l' : ℕ} (hp : p ≤ p')
    (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hr : r ≤ r') (hh : h ≤ h') (hl : l ≤ l') :
    iterTime E p m n d r h l ≤ iterTime E p' m' n' d' r' h' l' := by
  unfold iterTime
  have hb := gtBits_mono hd hr hl
  have h1 := E.time_mono hp hm hn hd hh hb
  have h2 := isoRankCost_mono (Nat.mul_le_mul (Nat.mul_le_mul hm hd) hd) (Nat.mul_le_mul (Nat.mul_le_mul hn hd) hd)
    (gtExp_mono hp hd hh hb)
  omega

/-- `time` is monotone. -/
theorem time_mono {mode : Bool} (E : EvSpec mode) {p m n d r h l p' m' n' d' r' h' l' : ℕ} (hp : p ≤ p')
    (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hr : r ≤ r') (hh : h ≤ h') (hl : l ≤ l') :
    time E p m n d r h l ≤ time E p' m' n' d' r' h' l' := by
  unfold time
  have h1 := iterTime_mono E hp hm hn hd hr hh hl
  have h2 : r * (2 * d) + 1 ≤ r' * (2 * d') + 1 := by
    have := Nat.mul_le_mul hr (Nat.mul_le_mul_left 2 hd)
    omega
  have h3 := Nat.mul_le_mul h2 h2
  have := Nat.mul_le_mul h3 (Nat.add_le_add_right h1 2)
  omega

/-! ### The loop -/

/-- The test at the grid point of index `t`. -/
def tst (mode : Bool) {p m n d : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (r : ℕ)
    (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) (t : ℕ) : Bool :=
  decide (r * d.totient ≤ MaxMinorFinder.bareiss.rk
    (iqsEvMat mode B d Y c (t % iqsGridSide mode d r) (t / iqsGridSide mode d r)))

/-- The side of the grid is at most `2 d r + 1`. -/
theorem iqsGridSide_le (mode : Bool) (d r : ℕ) : iqsGridSide mode d r ≤ r * (2 * d) + 1 := by
  cases mode with
  | false => exact le_refl _
  | true =>
    show r * d + 1 ≤ r * (2 * d) + 1
    have := Nat.mul_le_mul_left r (show d ≤ 2 * d by omega)
    omega

/-- The side of the grid is positive. -/
theorem iqsGridSide_pos (mode : Bool) (d r : ℕ) : 0 < iqsGridSide mode d r := by
  cases mode <;> simp [iqsGridSide]

/-- The size hypothesis of the coefficients can be weakened in `l`. -/
theorem iqsCoeffBound_mono_l {mode : Bool} {p d : ℕ} {Y : Fin p → Matrix (Fin d) (Fin d) ℚ} {h l l' : ℕ}
    (hY : IqsCoeffBound mode Y h l) (hl : l ≤ l') : IqsCoeffBound mode Y h l' := by
  cases mode with
  | false => exact hY
  | true => exact IqsNatBound.mono hY hl

/-- The registers written by the loop (besides the banks). -/
def loopRegs : List (Fin 320) := [gPm, gPhi, gF1, gRk, gThr, gT, tsFlag]

/-- **The loop invariant**: the registers `≥ 256` outside `loopRegs` and the memory below `F` are those of `x₀`, the
counter is at most `N²`, and either the flag is `0` and the test fails at every index below the counter, or the flag is
`1`, the counter is `N²` and the test holds at some index below `N²`. -/
def Inv (x₀ : Data 320) (F NN : ℕ) (tf : ℕ → Bool) (y : Data 320) : Prop :=
  (∀ q : Fin 320, 256 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q) ∧ (∀ a < F, y.mem a = x₀.mem a) ∧
    y.regs gT ≤ NN ∧
    ((y.regs tsFlag = 0 ∧ ∀ t < y.regs gT, tf t = false) ∨
      (y.regs tsFlag = 1 ∧ y.regs gT = NN ∧ ∃ t < NN, tf t = true))

set_option maxHeartbeats 4000000 in
/-- **One grid point.** -/
theorem body_exec {mode : Bool} (E : EvSpec mode) {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 320)
    {p m n d r h l F PB PY PC : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {Y : Fin p → Matrix (Fin d) (Fin d) ℚ} {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} (hd : 0 < d)
    (hbeta : x₀.regs tsBeta = radix w) (hhalf : x₀.regs tsHalf = w / 2) (hf : x₀.regs tsFrontier = F)
    (hpb : x₀.regs tsPb = PB) (hdr : x₀.regs tsD = d) (hrr : x₀.regs tsR = r) (hpy : x₀.regs tsPy = PY)
    (hpc : x₀.regs tsPc = PC) (hN : x₀.regs gN = iqsGridSide mode d r)
    (hNN : x₀.regs gNN = iqsGridSide mode d r * iqsGridSide mode d r) (hone : x₀.regs gOne = 1)
    (hB : RatFamAt w x₀.mem PB B F) (hY : RatFamAt w x₀.mem PY Y F) (hc : CodeVecAt x₀.mem PC c F)
    (hBs : IqsFracBound B h) (hYs : IqsCoeffBound mode Y h l) (hcs : IqsCodesOK (r + 1) c)
    (hL : Fits w (2 ^ gtBits d r l + 1)) (hfit : Fits w (F + time E p m n d r h l)) (y : Data 320)
    (hy : Inv x₀ F (iqsGridSide mode d r * iqsGridSide mode d r) (tst mode B r Y c) y)
    (hlt : (Cond.lt gT gNN).Holds y) :
    ∃ z, ExecWithin w (body E.program) y z (iterTime E p m n d r h l) ∧
      Inv x₀ F (iqsGridSide mode d r * iqsGridSide mode d r) (tst mode B r Y c) z ∧
      iqsGridSide mode d r * iqsGridSide mode d r - z.regs gT <
        iqsGridSide mode d r * iqsGridSide mode d r - y.regs gT := by
  set N := iqsGridSide mode d r with hNdef
  obtain ⟨hregs, hmem, hTle, hflag⟩ := hy
  have ky : ∀ q : Fin 320, 256 ≤ q.val → q ∉ loopRegs → y.regs q = x₀.regs q := hregs
  have yNN : y.regs gNN = N * N := by rw [ky gNN (by decide) (by decide), hNN]
  rw [Cond.holds_lt, yNN] at hlt
  obtain ⟨t, ht⟩ : ∃ t, y.regs gT = t := ⟨_, rfl⟩
  rw [ht] at hlt hTle hflag
  have hflag0 : y.regs tsFlag = 0 ∧ ∀ t' < t, tst mode B r Y c t' = false := by
    rcases hflag with h0 | ⟨-, h1, -⟩
    · exact h0
    · omega
  have yβ : y.regs tsBeta = radix w := by rw [ky tsBeta (by decide) (by decide), hbeta]
  have yh : y.regs tsHalf = w / 2 := by rw [ky tsHalf (by decide) (by decide), hhalf]
  have yF : y.regs tsFrontier = F := by rw [ky tsFrontier (by decide) (by decide), hf]
  have ypb : y.regs tsPb = PB := by rw [ky tsPb (by decide) (by decide), hpb]
  have yd : y.regs tsD = d := by rw [ky tsD (by decide) (by decide), hdr]
  have yr : y.regs tsR = r := by rw [ky tsR (by decide) (by decide), hrr]
  have ypy : y.regs tsPy = PY := by rw [ky tsPy (by decide) (by decide), hpy]
  have ypc : y.regs tsPc = PC := by rw [ky tsPc (by decide) (by decide), hpc]
  have yN : y.regs gN = N := by rw [ky gN (by decide) (by decide), hN]
  have yone : y.regs gOne = 1 := by rw [ky gOne (by decide) (by decide), hone]
  -- sizes
  obtain ⟨hca, hcb⟩ := iqsGrid_coords_lt hlt
  obtain ⟨hNl, hrl⟩ := le_two_pow_gtBits mode d r l
  have hN2 : N ≤ r * (2 * d) + 1 := iqsGridSide_le mode d r
  have hNN2 : N * N ≤ (r * (2 * d) + 1) * (r * (2 * d) + 1) := Nat.mul_le_mul hN2 hN2
  have hTpos : (r * (2 * d) + 1) * (r * (2 * d) + 1) ≤
      (r * (2 * d) + 1) * (r * (2 * d) + 1) * (iterTime E p m n d r h l + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hIt : iterTime E p m n d r h l ≤ (r * (2 * d) + 1) * (r * (2 * d) + 1) * (iterTime E p m n d r h l + 2) := by
    have h1 : 1 ≤ (r * (2 * d) + 1) * (r * (2 * d) + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc iterTime E p m n d r h l ≤ iterTime E p m n d r h l + 2 := by omega
      _ = 1 * (iterTime E p m n d r h l + 2) := (Nat.one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  have hTime : time E p m n d r h l = (r * (2 * d) + 1) * (r * (2 * d) + 1) * (iterTime E p m n d r h l + 2) + 20 :=
    rfl
  have hfa : Fits w (t % N) := hfit.of_le (by have := Nat.mod_le t N; omega)
  have hfb : Fits w (t / N) := hfit.of_le (by have := Nat.div_le_self t N; omega)
  have hEi : E.time p m n d h (gtBits d r l) ≤ iterTime E p m n d r h l := by unfold iterTime; omega
  have hfE : Fits w (F + E.time p m n d h (gtBits d r l)) := hfit.of_le (by omega)
  unfold body
  wram_exec [ht, yN, ypb, yd, ypy, ypc, yβ, yh, yF]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = y.mem := by subst hy₁; rfl
  have hmem₁ : ∀ a < F, y₁.mem a = x₀.mem a := fun a ha => by rw [em₁, hmem a ha]
  have k₁ : ∀ q : Fin 320, 256 ≤ q.val → y₁.regs q = y.regs q := by
    intro q hq
    have n₁ : q ≠ bA := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₂ : q ≠ bB := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₃ : q ≠ bPb := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₄ : q ≠ bD := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₅ : q ≠ bPy := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₆ : q ≠ bPc := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₇ : q ≠ bBeta := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₈ : q ≠ bHalf := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₉ : q ≠ bFr := fun e => by rw [e] at hq; exact absurd hq (by decide)
    subst hy₁; wram_simp
  wram_call (E.exec_rename (natBank (k := 256) (n := 320) (by norm_num)) (natBank_injective _) hw y₁
    (p := p) (m := m) (n := n) (d := d) (h := h) (l := gtBits d r l) (F := F) (PB := PB) (PY := PY) (PC := PC)
    (a := t % N) (b := t / N) (B := B) (Y := Y) (c := c) hd
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (by subst hy₁; wram_simp) (by subst hy₁; wram_simp) (by subst hy₁; wram_simp)
    (hB.mono_mem hmem₁) (hY.mono_mem hmem₁) (hc.mono_mem hmem₁) hBs (iqsCoeffBound_mono_l hYs (le_gtBits d r l))
    (hcs.mono (by omega)) (by omega) (by omega) hL hfE)
    with y₂ ⟨hM₂, hphi₂, hF₂a, hF₂b, hm₂, -, -, -, -, -, -, -, -, hout₂⟩
  have k₂ : ∀ q : Fin 320, 256 ≤ q.val → y₂.regs q = y.regs q := fun q hq => by
    rw [hout₂ q (natBank_ne _ hq), k₁ q hq]
  obtain ⟨PM, hPM⟩ : ∃ v, y₂.regs bRes = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₂.regs bFr = v := ⟨_, rfl⟩
  set Mev := iqsEvMat mode B d Y c (t % N) (t / N) with hMev
  have hM₂' : FMatAt w y₂.mem PM Mev F₁ := by rw [← hPM, ← hF₁]; exact hM₂
  have hphi₂' : y₂.regs bPhi = d.totient := hphi₂
  have hF₁a : F ≤ F₁ := by rw [← hF₁]; exact hF₂a
  have hF₁b : F₁ ≤ F + E.time p m n d h (gtBits d r l) := by rw [← hF₁]; exact hF₂b
  have y₂β : y₂.regs tsBeta = radix w := by rw [k₂ tsBeta (by decide), yβ]
  have y₂h : y₂.regs tsHalf = w / 2 := by rw [k₂ tsHalf (by decide), yh]
  wram_exec [hPM, hphi₂', hF₁, y₂β, y₂h]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  have k₃ : ∀ q : Fin 320, 256 ≤ q.val → q ≠ gPm → q ≠ gPhi → q ≠ gF1 → y₃.regs q = y₂.regs q := by
    intro q hq n₁ n₂ n₃
    have n₄ : q ≠ kPm := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₅ : q ≠ kBeta := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₆ : q ≠ kHalf := fun e => by rw [e] at hq; exact absurd hq (by decide)
    have n₇ : q ≠ kFr := fun e => by rw [e] at hq; exact absurd hq (by decide)
    subst hy₃; wram_simp
  -- the rank of the tested matrix
  have hcardR : FinEnum.card ((Fin m × Fin d) × Fin d.totient) ≤ m * d * d := by
    rw [finEnum_card_prod, finEnum_card_fin_prod, finEnum_card_fin]
    exact Nat.mul_le_mul_left _ (Nat.totient_le d)
  have hcardC : FinEnum.card ((Fin n × Fin d) × Fin d.totient) ≤ n * d * d := by
    rw [finEnum_card_prod, finEnum_card_fin_prod, finEnum_card_fin]
    exact Nat.mul_le_mul_left _ (Nat.totient_le d)
  have hbM : ∀ i < (MaxMinorFinder.bareissTable Mev).numRows, ∀ j < (MaxMinorFinder.bareissTable Mev).numCols,
      ((MaxMinorFinder.bareissTable Mev).entry i j).num.natAbs ≤ 2 ^ gtExp p d h (gtBits d r l) ∧
        ((MaxMinorFinder.bareissTable Mev).entry i j).den ≤ 2 ^ gtExp p d h (gtBits d r l) := by
    intro i hi j hj
    rw [MaxMinorFinder.bareissTable_entry Mev hi hj]
    exact ratHeightLE_iqsEvMat mode hd hBs (iqsCoeffBound_mono_l hYs (le_gtBits d r l)) (hcs.mono (by omega))
      (by omega) (by omega) _ _
  have hiso : IsoRankW.time (MaxMinorFinder.bareissTable Mev).numRows (MaxMinorFinder.bareissTable Mev).numCols
        (gtExp p d h (gtBits d r l)) +
      IsoRankW.alloc (MaxMinorFinder.bareissTable Mev).numRows (MaxMinorFinder.bareissTable Mev).numCols
        (gtExp p d h (gtBits d r l)) ≤ isoRankCost (m * d * d) (n * d * d) (gtExp p d h (gtBits d r l)) :=
    isoRankCost_mono hcardR hcardC le_rfl
  have hIi : isoRankCost (m * d * d) (n * d * d) (gtExp p d h (gtBits d r l)) + E.time p m n d h (gtBits d r l) + 30 =
      iterTime E p m n d r h l := by unfold iterTime; ring
  have hfK : Fits w (F₁ + IsoRankW.alloc (MaxMinorFinder.bareissTable Mev).numRows
      (MaxMinorFinder.bareissTable Mev).numCols (gtExp p d h (gtBits d r l))) := hfit.of_le (by omega)
  wram_call (IsoRankW.exec_rename (natBank (k := 128) (n := 320) (by norm_num)) (natBank_injective _) hw y₃
    (M := MaxMinorFinder.bareissTable Mev) (b := gtExp p d h (gtBits d r l)) (f := F₁)
    (by subst hy₃; wram_simp [y₂β]) (by subst hy₃; wram_simp [y₂h]) (by subst hy₃; wram_simp [hF₁])
    (by
      have e : y₃.regs kPm = PM := by subst hy₃; wram_simp [hPM]
      show RatTableAt w y₃.mem (y₃.regs kPm) _ _
      rw [e, em₃]; exact (FMatAt.iff_ratTableAt Mev).1 hM₂')
    hbM hfK)
    with y₄ ⟨hrk₄, hF₄a, hF₄b, hm₄, -, -, -, hout₄⟩
  have k₄ : ∀ q : Fin 320, 128 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq => hout₄ q (natBank_ne _ hq)
  have hrk₄' : y₄.regs kRk = MaxMinorFinder.bareiss.rk Mev := by rw [rk_eq_ratRank]; exact hrk₄
  have y₄phi : y₄.regs gPhi = d.totient := by rw [k₄ gPhi (by decide)]; subst hy₃; wram_simp [hphi₂']
  have y₄r : y₄.regs tsR = r := by
    rw [k₄ tsR (by decide), k₃ tsR (by decide) (by decide) (by decide) (by decide), k₂ tsR (by decide), yr]
  have y₄T : y₄.regs gT = t := by
    rw [k₄ gT (by decide), k₃ gT (by decide) (by decide) (by decide) (by decide), k₂ gT (by decide), ht]
  have y₄NN : y₄.regs gNN = N * N := by
    rw [k₄ gNN (by decide), k₃ gNN (by decide) (by decide) (by decide) (by decide), k₂ gNN (by decide), yNN]
  have y₄one : y₄.regs gOne = 1 := by
    rw [k₄ gOne (by decide), k₃ gOne (by decide) (by decide) (by decide) (by decide), k₂ gOne (by decide), yone]
  have hthr : r * d.totient ≤ r * (2 * d) + 1 := by
    have := Nat.mul_le_mul_left r ((Nat.totient_le d).trans (show d ≤ 2 * d by omega))
    omega
  have hsq : r * (2 * d) + 1 ≤ (r * (2 * d) + 1) * (r * (2 * d) + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hfthr : Fits w (r * d.totient) := hfit.of_le (by omega)
  have hft1 : Fits w (t + 1) := hfit.of_le (by omega)
  have hm₄' : ∀ a < F, y₄.mem a = x₀.mem a := fun a ha => by
    rw [hm₄ a (by omega), em₃, hm₂ a ha, hmem₁ a ha]
  have kz : ∀ q : Fin 320, 256 ≤ q.val → q ∉ loopRegs → y₄.regs q = x₀.regs q := by
    intro q hq hn
    have hn' := hn
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨n₁, n₂, n₃, -, -, -, -⟩ := hn'
    rw [k₄ q (by omega), k₃ q hq n₁ n₂ n₃, k₂ q hq]
    exact ky q hq hn
  by_cases hsucc : MaxMinorFinder.bareiss.rk Mev < r * d.totient
  · -- the test fails at `t`
    have htst : tst mode B r Y c t = false := by
      rw [tst, decide_eq_false_iff_not]
      exact Nat.not_le.2 hsucc
    wram_exec [hrk₄', y₄phi, y₄r, hsucc, y₄T, y₄one]
    refine ⟨⟨fun q hq hn => ?_, fun a ha => by wram_simp; exact hm₄' a ha, by wram_simp; omega,
      Or.inl ⟨?_, fun t' ht' => ?_⟩⟩, by wram_simp; omega⟩
    · have hn' := hn
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨-, -, -, n₄, n₅, n₆, -⟩ := hn'
      wram_simp
      exact kz q hq hn
    · wram_simp
      rw [k₄ tsFlag (by decide), k₃ tsFlag (by decide) (by decide) (by decide) (by decide), k₂ tsFlag (by decide)]
      exact hflag0.1
    · wram_simp at ht'
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h' | rfl
      · exact hflag0.2 t' h'
      · exact htst
  · -- the test holds at `t`
    have htst : tst mode B r Y c t = true := by
      rw [tst, decide_eq_true_iff]
      exact Nat.not_lt.1 hsucc
    wram_exec [hrk₄', y₄phi, y₄r, hsucc, y₄NN, y₄one]
    refine ⟨⟨fun q hq hn => ?_, fun a ha => by wram_simp; exact hm₄' a ha, by wram_simp; omega,
      Or.inr ⟨by wram_simp, by wram_simp, t, hlt, htst⟩⟩, by wram_simp; omega⟩
    have hn' := hn
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    obtain ⟨-, -, -, n₄, n₅, n₆, n₇⟩ := hn'
    wram_simp
    exact kz q hq hn

/-! ### The program -/

/-- **The side of the grid**: `sideCode mode` leaves `iqsGridSide mode d r` in `gN`, writing only `gN`. -/
theorem side_exec (mode : Bool) {w : ℕ} (x : Data 320) {d r : ℕ} (hdr : x.regs tsD = d) (hrr : x.regs tsR = r)
    (hone : x.regs gOne = 1) (hfit : Fits w (r * (2 * d) + 1)) :
    ∃ y, ExecWithin w (sideCode mode) x y 3 ∧ y.regs gN = iqsGridSide mode d r ∧ y.mem = x.mem ∧
      ∀ q : Fin 320, q ≠ gN → y.regs q = x.regs q := by
  have hrd : r * d ≤ r * (2 * d) := Nat.mul_le_mul_left r (by omega)
  have hf1 : Fits w (r * d) := hfit.of_le (by omega)
  have hf2 : Fits w (r * d + r * d) := hfit.of_le (by have : r * (2 * d) = r * d + r * d := by ring
                                                      omega)
  have hf3 : Fits w (r * d + r * d + 1) := hfit.of_le (by have : r * (2 * d) = r * d + r * d := by ring
                                                          omega)
  have hf4 : Fits w (r * d + 1) := hfit.of_le (by omega)
  cases mode with
  | false =>
    unfold sideCode
    wram_exec [hdr, hrr, hone]
    refine ⟨by wram_simp; simp only [iqsGridSide, Bool.false_eq_true, ite_false]; ring, by wram_simp,
      fun q hq => by wram_simp⟩
  | true =>
    unfold sideCode
    wram_exec [hdr, hrr, hone]
    refine ⟨by wram_simp; simp only [iqsGridSide, ite_true], by wram_simp, fun q hq => by wram_simp⟩

/-- The registers written by the setup of the program. -/
def setupRegs : List (Fin 320) := [gOne, gN, gNN, gT, tsFlag]

set_option maxHeartbeats 4000000 in
/-- **The grid test on the word RAM** (the contract of `TestSpec mode`). For `d > 0`, the family `B`, the coefficients
`Y` and the code vector `c` below the frontier `F`, with the size hypotheses of `TestSpec` (including the word size
`2 ^ gtBits d r l + 1` of the evaluations), the program leaves in `tsFlag` the flag of the rank test
`iqsTestAt mode B d r Y c`, within `time E p m n d r h l` instructions; the frontier, the memory below `F` and the input
registers are unchanged. -/
theorem exec {mode : Bool} (E : EvSpec mode) {w : ℕ} (hw : 2 ≤ w) (x : Data 320) {p m n d r h l F PB PY PC : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {Y : Fin p → Matrix (Fin d) (Fin d) ℚ}
    {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} (hd : 0 < d)
    (hbeta : x.regs tsBeta = radix w) (hhalf : x.regs tsHalf = w / 2) (hf : x.regs tsFrontier = F)
    (hpb : x.regs tsPb = PB) (hdr : x.regs tsD = d) (hrr : x.regs tsR = r) (hpy : x.regs tsPy = PY)
    (hpc : x.regs tsPc = PC)
    (hB : RatFamAt w x.mem PB B F) (hY : RatFamAt w x.mem PY Y F) (hc : CodeVecAt x.mem PC c F)
    (hBs : IqsFracBound B h) (hYs : IqsCoeffBound mode Y h l) (hcs : IqsCodesOK (r + 1) c)
    (hL : Fits w (2 ^ (l + Nat.size (r * (2 * d) + 1 + r)) + 1)) (hfit : Fits w (F + time E p m n d r h l)) :
    ∃ y, ExecWithin w (program mode E.program) x y (time E p m n d r h l) ∧
      y.regs tsFlag = (iqsTestAt mode B d r Y c).toNat ∧
      F ≤ y.regs tsFrontier ∧ y.regs tsFrontier ≤ F + time E p m n d r h l ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs tsBeta = radix w ∧ y.regs tsHalf = w / 2 ∧
      y.regs tsPb = PB ∧ y.regs tsD = d ∧ y.regs tsR = r ∧ y.regs tsPy = PY ∧ y.regs tsPc = PC := by
  have hN2 : iqsGridSide mode d r ≤ r * (2 * d) + 1 := iqsGridSide_le mode d r
  have hNN2 : iqsGridSide mode d r * iqsGridSide mode d r ≤ (r * (2 * d) + 1) * (r * (2 * d) + 1) :=
    Nat.mul_le_mul hN2 hN2
  have hsq : r * (2 * d) + 1 ≤ (r * (2 * d) + 1) * (r * (2 * d) + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hTime : time E p m n d r h l =
      (r * (2 * d) + 1) * (r * (2 * d) + 1) * (iterTime E p m n d r h l + 2) + 20 := rfl
  have hXle : (r * (2 * d) + 1) * (r * (2 * d) + 1) ≤
      (r * (2 * d) + 1) * (r * (2 * d) + 1) * (iterTime E p m n d r h l + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hloop : iqsGridSide mode d r * iqsGridSide mode d r * (iterTime E p m n d r h l + 2) ≤
      (r * (2 * d) + 1) * (r * (2 * d) + 1) * (iterTime E p m n d r h l + 2) := Nat.mul_le_mul_right _ hNN2
  have h1 : Fits w 1 := fits_one (by omega)
  have hfN : Fits w (r * (2 * d) + 1) := hfit.of_le (by omega)
  have hfNN : Fits w (iqsGridSide mode d r * iqsGridSide mode d r) := hfit.of_le (by omega)
  unfold program
  wram_exec
  refine WP.name fun x₁ hx₁ => ?_
  wram_call (side_exec mode x₁ (d := d) (r := r) (by subst hx₁; wram_simp [hdr]) (by subst hx₁; wram_simp [hrr])
    (by subst hx₁; wram_simp) hfN) with x₂ ⟨hN₂, hm₂, hk₂⟩
  wram_exec [hN₂]
  refine WP.name fun x₀ hx₀ => ?_
  have k₀ : ∀ q : Fin 320, q ∉ setupRegs → x₀.regs q = x.regs q := by
    intro q hq
    simp only [setupRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hq
    subst hx₀; wram_simp; rw [hk₂ q n₂]; subst hx₁; wram_simp
  have em₀ : x₀.mem = x.mem := by subst hx₀; show x₂.mem = x.mem; rw [hm₂]; subst hx₁; rfl
  have x₀β : x₀.regs tsBeta = radix w := by rw [k₀ tsBeta (by decide), hbeta]
  have x₀h : x₀.regs tsHalf = w / 2 := by rw [k₀ tsHalf (by decide), hhalf]
  have x₀F : x₀.regs tsFrontier = F := by rw [k₀ tsFrontier (by decide), hf]
  have x₀pb : x₀.regs tsPb = PB := by rw [k₀ tsPb (by decide), hpb]
  have x₀d : x₀.regs tsD = d := by rw [k₀ tsD (by decide), hdr]
  have x₀r : x₀.regs tsR = r := by rw [k₀ tsR (by decide), hrr]
  have x₀py : x₀.regs tsPy = PY := by rw [k₀ tsPy (by decide), hpy]
  have x₀pc : x₀.regs tsPc = PC := by rw [k₀ tsPc (by decide), hpc]
  have x₀N : x₀.regs gN = iqsGridSide mode d r := by subst hx₀; wram_simp [hN₂]
  have x₀NN : x₀.regs gNN = iqsGridSide mode d r * iqsGridSide mode d r := by subst hx₀; wram_simp [hN₂]
  have x₀one : x₀.regs gOne = 1 := by subst hx₀; wram_simp; rw [hk₂ gOne (by decide)]; subst hx₁; wram_simp
  have x₀T : x₀.regs gT = 0 := by subst hx₀; wram_simp
  have x₀fl : x₀.regs tsFlag = 0 := by subst hx₀; wram_simp
  obtain ⟨y, hrun, hIy, hstop⟩ := ExecWithin.loop_invariant (cond := .lt gT gNN) (body := body E.program)
    (Inv x₀ F (iqsGridSide mode d r * iqsGridSide mode d r) (tst mode B r Y c)) (fun y' => iqsGridSide mode d r * iqsGridSide mode d r - y'.regs gT)
    (fun y' hy' hc' => body_exec E hw x₀ hd x₀β x₀h x₀F x₀pb x₀d x₀r x₀py x₀pc x₀N x₀NN x₀one
      (by rw [em₀]; exact hB) (by rw [em₀]; exact hY) (by rw [em₀]; exact hc) hBs hYs hcs hL hfit y' hy'
      hc')
    ⟨fun _ _ _ => rfl, fun _ _ => rfl, by rw [x₀T]; omega, Or.inl ⟨x₀fl, fun t ht => by rw [x₀T] at ht; omega⟩⟩
  rw [x₀T, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨hry, hmy, hTy, hfl⟩ := hIy
  have yNN : y.regs gNN = iqsGridSide mode d r * iqsGridSide mode d r := by rw [hry gNN (by decide) (by decide), x₀NN]
  rw [Cond.holds_lt, yNN] at hstop
  have hTN : y.regs gT = iqsGridSide mode d r * iqsGridSide mode d r := by omega
  have hany : iqsTestAt mode B d r Y c = (List.range (iqsGridSide mode d r * iqsGridSide mode d r)).any (tst mode B r Y c) := iqsTestAt_eq_any mode B d r Y c
  have hflag : y.regs tsFlag = (iqsTestAt mode B d r Y c).toNat := by
    rw [hany]
    rcases hfl with ⟨h0, hall⟩ | ⟨h1', -, t, ht, htt⟩
    · rw [h0]
      have : (List.range (iqsGridSide mode d r * iqsGridSide mode d r)).any (tst mode B r Y c) = false :=
        List.any_eq_false.2 fun t ht => by
          rw [hall t (by rw [hTN]; exact List.mem_range.1 ht)]; exact Bool.false_ne_true
      rw [this]; rfl
    · rw [h1']
      have : (List.range (iqsGridSide mode d r * iqsGridSide mode d r)).any (tst mode B r Y c) = true :=
        List.any_eq_true.2 ⟨t, List.mem_range.2 ht, htt⟩
      rw [this]; rfl
  have ky : ∀ q : Fin 320, 256 ≤ q.val → q ∉ loopRegs → q ∉ setupRegs → y.regs q = x.regs q :=
    fun q hq hn hs => by rw [hry q hq hn, k₀ q hs]
  refine ⟨by omega, hflag, by rw [ky tsFrontier (by decide) (by decide) (by decide), hf],
    by rw [ky tsFrontier (by decide) (by decide) (by decide), hf]; omega,
    fun a ha => by rw [hmy a ha, em₀],
    by rw [ky tsBeta (by decide) (by decide) (by decide), hbeta],
    by rw [ky tsHalf (by decide) (by decide) (by decide), hhalf],
    by rw [ky tsPb (by decide) (by decide) (by decide), hpb],
    by rw [ky tsD (by decide) (by decide) (by decide), hdr],
    by rw [ky tsR (by decide) (by decide) (by decide), hrr],
    by rw [ky tsPy (by decide) (by decide) (by decide), hpy],
    by rw [ky tsPc (by decide) (by decide) (by decide), hpc]⟩

end GridTestW

end ShortestVectorLIP.WordRAM.IqsW
