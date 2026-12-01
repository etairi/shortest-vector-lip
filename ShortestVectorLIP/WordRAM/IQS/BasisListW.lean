import ShortestVectorLIP.WordRAM.IQS.PreCols

/-!
# [IQS18] on the word RAM: bases of spans by the Bareiss finder

The Wong sequence of the rank increment of [IQS18] Thm. 5.1 ([IQS17] Algorithm 2) and the output of the shrunk-subspace
oracle keep spanning lists small by `MaxMinorFinder.bareiss.basisList L` (`ShrunkSubspace/IQS/LinAlgF.lean`): the vectors
of `L` at the pivot columns `J` of the Bareiss finder on the matrix `colMatrix L` whose columns are the vectors of `L`.
This module computes it on the word RAM. It proves no numbered lemma of the paper.

## The program (`BasisListW`, 138 registers)

1. the table of `colMatrix L` over `α × Fin |L|` at the frontier (`FMatAt`): entry `(i, k)` is the pointer of entry `i`
   of the `k`-th vector of `L` (a transposed gather; one loop over the `card α · |L|` cells, with `i = e / |L|`,
   `k = e % |L|`);
2. `FinderW` on it (`WordRAM/IQS/FinderW.lean`);
3. the output list: the number `r` of pivots, the length `card α`, and the pointers of the vectors `L[J t]` (`GatherW`
   with stride `1` on the pointer cells of the input list). The vectors themselves are not copied.

## Costs

For `m = card α`, a list of `l` vectors and entries of height at most `2 ^ b` (`RatHeightLE b`):
`time m l b = 13 m l + FinderW.time m l b + GatherW.time l + 36` and
`alloc m l b = m l + FinderW.alloc m l b + GatherW.alloc l + 3`, with closed forms
`time m l b ≤ 36060 (m + 1) (l + 1)⁶ (b + 1)²` and `alloc m l b ≤ 1306 (m + 1) (l + 1)⁶ (b + 1)²`.

## Main results

* `BasisListW.exec`, `BasisListW.exec_rename`: `FVecListAt (MaxMinorFinder.bareiss.basisList L)`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

namespace BasisListW

/-! ### Registers and program -/

/-- `FinderW` input `pm` (bank register). -/
abbrev fPm : Fin 138 := 111
/-- `FinderW` radix (bank register). -/
abbrev fBeta : Fin 138 := 112
/-- `FinderW` half width (bank register). -/
abbrev fHalf : Fin 138 := 113
/-- `FinderW` frontier (bank register). -/
abbrev fFrontier : Fin 138 := 114
/-- `FinderW` result (bank register). -/
abbrev fRes : Fin 138 := 115
/-- `GatherW` input `src` (bank register). -/
abbrev gSrc : Fin 138 := 0
/-- `GatherW` input `pidx` (bank register). -/
abbrev gPidx : Fin 138 := 1
/-- `GatherW` input `stride` (bank register). -/
abbrev gStride : Fin 138 := 2
/-- `GatherW` input `len` (bank register). -/
abbrev gLen : Fin 138 := 3
/-- `GatherW` input `hdr` (bank register). -/
abbrev gHdr : Fin 138 := 4
/-- `GatherW` frontier (bank register). -/
abbrev gFrontier : Fin 138 := 5
/-- `GatherW` result (bank register). -/
abbrev gRes : Fin 138 := 6
/-- Input: the list `L` (`FVecListAt`; preserved). -/
abbrev pl : Fin 138 := 120
/-- The radix (preserved). -/
abbrev beta : Fin 138 := 121
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 138 := 122
/-- The frontier. -/
abbrev frontier : Fin 138 := 123
/-- Output: the address of `basisList L` (`FVecListAt`). -/
abbrev res : Fin 138 := 124
/-- The number `|L|` of vectors. -/
abbrev cnt : Fin 138 := 125
/-- Their length `card α`. -/
abbrev dim : Fin 138 := 126
/-- The address of the table of `colMatrix L`. -/
abbrev tab : Fin 138 := 127
/-- The number `card α · |L|` of cells. -/
abbrev rc : Fin 138 := 128
/-- The address of the pointer cells of the table. -/
abbrev mb : Fin 138 := 129
/-- The cell index `e`. -/
abbrev ix : Fin 138 := 130
/-- The row `e / |L|`. -/
abbrev ii : Fin 138 := 131
/-- The column `e % |L|`. -/
abbrev jj : Fin 138 := 132
/-- The address of the final Bareiss state. -/
abbrev pst : Fin 138 := 133
/-- Constant one. -/
abbrev one : Fin 138 := 134
/-- Constant two. -/
abbrev two : Fin 138 := 135
/-- Scratch. -/
abbrev t : Fin 138 := 136
/-- Scratch. -/
abbrev s : Fin 138 := 137

/-- One cell `e` of the table: the pointer of entry `e / |L|` of vector `e % |L|`. -/
def cell : Code .standard 138 := ram[
  ii ← ix / cnt; jj ← ix % cnt; t ← pl + two; t ← t + jj; t ← *t; t ← t + one; t ← t + ii; t ← *t;
  s ← mb + ix; *s ← t; ix ← ix + one ]

/-- The table of `colMatrix L` at the frontier: its header and its `card α · |L|` cells. -/
def tableA : Code .standard 138 := ram[
  one ← #1; two ← #2; cnt ← *pl; dim ← pl + one; dim ← *dim;
  tab ← frontier; *tab ← dim; t ← tab + one; *t ← cnt; rc ← dim * cnt; mb ← tab + two; frontier ← mb + rc;
  ix ← #0;
  while ix < rc do [ ⟪cell⟫ ] ]

/-- The finder on the table, and the output list: its header and the pointers of the vectors at the pivot columns. -/
def partB : Code .standard 138 := ram[
  fPm ← tab; fBeta ← beta; fHalf ← half; fFrontier ← frontier;
  ⟪FinderW.program.rename (natBank (by norm_num))⟫;
  pst ← fRes; frontier ← fFrontier;
  t ← #4; t ← pst + t; t ← *t;
  res ← frontier; s ← pst + two; s ← *s; *res ← s;
  gSrc ← pl + one; gPidx ← t; gStride ← one; gLen ← s; gHdr ← dim; gFrontier ← res + one;
  ⟪GatherW.program.rename (natBank (by norm_num))⟫;
  frontier ← gFrontier ]

/-- **The basis of a span on the word RAM**: `tableA`, then `partB`. -/
def program : Code .standard 138 := .seq tableA partB

/-! ### Costs -/

/-- The instruction bound, for `l` vectors of length `m` with entries of height at most `2 ^ b`. -/
def time (m l b : ℕ) : ℕ := 13 * (m * l) + FinderW.time m l b + GatherW.time l + 36

/-- The cells allocated at the frontier. -/
def alloc (m l b : ℕ) : ℕ := m * l + FinderW.alloc m l b + GatherW.alloc l + 3

/-- `time` is monotone. -/
theorem time_mono {m m' l l' b b' : ℕ} (hm : m ≤ m') (hl : l ≤ l') (hb : b ≤ b') : time m l b ≤ time m' l' b' := by
  unfold time
  have := FinderW.time_mono hm hl hb
  have := GatherW.time_mono hl
  have := Nat.mul_le_mul hm hl
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' l l' b b' : ℕ} (hm : m ≤ m') (hl : l ≤ l') (hb : b ≤ b') :
    alloc m l b ≤ alloc m' l' b' := by
  unfold alloc
  have := FinderW.alloc_mono hm hl hb
  have := GatherW.alloc_mono hl
  have := Nat.mul_le_mul hm hl
  omega

/-- **Closed form of `time`.** `BasisListW.time m l b ≤ 36060 (m + 1) (l + 1)⁶ (b + 1)²`. -/
theorem time_le (m l b : ℕ) : time m l b ≤ 36060 * (m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2 := by
  unfold time GatherW.time
  have h := FinderW.time_le m l b
  have h₃ : 1 ≤ (b + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h₁ : m * l ≤ (m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2 := by
    have h₂ : l ≤ (l + 1) ^ 6 := (Nat.le_succ l).trans (Nat.le_self_pow (by norm_num) _)
    calc m * l ≤ (m + 1) * (l + 1) ^ 6 := Nat.mul_le_mul (by omega) h₂
      _ = (m + 1) * (l + 1) ^ 6 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₃
  have h₄ : l + 1 ≤ (m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2 := by
    have h₂ : l + 1 ≤ (l + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    calc l + 1 = 1 * (l + 1) * 1 := by ring
      _ ≤ (m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) h₂) h₃
  rw [show 36060 * (m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2 = 36060 * ((m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2) by ring]
  rw [show 36000 * (m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2 = 36000 * ((m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2) by ring] at h
  omega

/-- **Closed form of `alloc`.** `BasisListW.alloc m l b ≤ 1306 (m + 1) (l + 1)⁶ (b + 1)²`. -/
theorem alloc_le (m l b : ℕ) : alloc m l b ≤ 1306 * (m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2 := by
  unfold alloc GatherW.alloc
  have h := FinderW.alloc_le m l b
  have h₃ : 1 ≤ (b + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h₁ : m * l ≤ (m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2 := by
    have h₂ : l ≤ (l + 1) ^ 6 := (Nat.le_succ l).trans (Nat.le_self_pow (by norm_num) _)
    calc m * l ≤ (m + 1) * (l + 1) ^ 6 := Nat.mul_le_mul (by omega) h₂
      _ = (m + 1) * (l + 1) ^ 6 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₃
  have h₄ : l + 1 ≤ (m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2 := by
    have h₂ : l + 1 ≤ (l + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    calc l + 1 = 1 * (l + 1) * 1 := by ring
      _ ≤ (m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) h₂) h₃
  rw [show 1306 * (m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2 = 1306 * ((m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2) by ring]
  rw [show 1300 * (m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2 = 1300 * ((m + 1) * (l + 1) ^ 6 * (b + 1) ^ 2) by ring] at h
  omega

/-! ### The table of `colMatrix L` -/

/-- The invariant of the loop over the cells after `e` cells, from the data `y₀` at its start: the registers other
than the scratch, the cells `MB + e'` (`e' < e`) holding `val e'`, and the other cells. -/
def CellInv (y₀ : Data 138) (MB : ℕ) (val : ℕ → ℕ) (e : ℕ) (y : Data 138) : Prop :=
  (∀ q : Fin 138, q ≠ ii → q ≠ jj → q ≠ t → q ≠ s → q ≠ ix → y.regs q = y₀.regs q) ∧
    (∀ e' < e, y.mem (MB + e') = val e') ∧ (∀ a, ¬(MB ≤ a ∧ a < MB + e) → y.mem a = y₀.mem a)

/-- **One cell.** -/
theorem cell_exec {w : ℕ} (y₀ : Data 138) {PL MB l m RC : ℕ} (hpl : y₀.regs pl = PL) (hmb : y₀.regs mb = MB)
    (hcnt : y₀.regs cnt = l) (hone : y₀.regs one = 1) (htwo : y₀.regs two = 2) (hRC : RC = m * l)
    (hread₁ : ∀ e < RC, PL + 2 + e % l < MB)
    (hread₂ : ∀ e < RC, y₀.mem (PL + 2 + e % l) + 1 + e / l < MB)
    (hfit : Fits w (MB + RC)) (y : Data 138)
    (hy : CellInv y₀ MB (fun e => y₀.mem (y₀.mem (PL + 2 + e % l) + 1 + e / l)) (y.regs ix) y)
    (hlt : y.regs ix < RC) :
    ∃ z, ExecWithin w cell y z 11 ∧
      CellInv y₀ MB (fun e => y₀.mem (y₀.mem (PL + 2 + e % l) + 1 + e / l)) (y.regs ix + 1) z ∧
      z.regs ix = y.regs ix + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ix = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hpre, hrest⟩ := hy
  have r_pl : y.regs pl = PL := by rw [hregs pl (by decide) (by decide) (by decide) (by decide) (by decide), hpl]
  have r_mb : y.regs mb = MB := by rw [hregs mb (by decide) (by decide) (by decide) (by decide) (by decide), hmb]
  have r_cnt : y.regs cnt = l := by
    rw [hregs cnt (by decide) (by decide) (by decide) (by decide) (by decide), hcnt]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide) (by decide) (by decide) (by decide) (by decide), hone]
  have r_two : y.regs two = 2 := by rw [hregs two (by decide) (by decide) (by decide) (by decide) (by decide), htwo]
  have h₁ := hread₁ e hlt
  have h₂ := hread₂ e hlt
  have c₁ : y.mem (PL + 2 + e % l) = y₀.mem (PL + 2 + e % l) := hrest _ (by omega)
  have c₂ : y.mem (y₀.mem (PL + 2 + e % l) + 1 + e / l) = y₀.mem (y₀.mem (PL + 2 + e % l) + 1 + e / l) :=
    hrest _ (by omega)
  have hdiv : e / l ≤ e := Nat.div_le_self e l
  have hmod : e % l ≤ e := Nat.mod_le e l
  have hf₁ : Fits w (e / l) := hfit.of_le (by omega)
  have hf₂ : Fits w (e % l) := hfit.of_le (by omega)
  have hf₃ : Fits w (PL + 2) := hfit.of_le (by omega)
  have hf₄ : Fits w (PL + 2 + e % l) := hfit.of_le (by omega)
  have hf₆ : Fits w (y₀.mem (PL + 2 + e % l) + 1 + e / l) := hfit.of_le (Nat.le_add_right_of_le h₂.le)
  have hf₅ : Fits w (y₀.mem (PL + 2 + e % l) + 1) := hf₆.of_le (Nat.le_add_right _ _)
  have hf₇ : Fits w (MB + e) := hfit.of_le (by omega)
  have hf₈ : Fits w (e + 1) := hfit.of_le (by omega)
  obtain ⟨hc', hr'⟩ := prefix_write_step (e := fun e => y₀.mem (y₀.mem (PL + 2 + e % l) + 1 + e / l)) hpre hrest rfl
  unfold cell
  wram_exec [he, r_cnt, r_pl, r_two, c₁, r_one, c₂, r_mb]
  refine ⟨⟨fun q h₁ h₂ h₃ h₄ h₅ => ?_, hc', hr'⟩, by wram_simp⟩
  wram_simp
  exact hregs q h₁ h₂ h₃ h₄ h₅

variable {α : Type} [Fintype α] [FinEnum α]

omit [Fintype α] in
/-- The table of `colMatrix L` as a `Fin`-indexed matrix: `colTab L i k = L[k] (e⁻¹ i)`. -/
theorem fmatAt_colMatrix_iff {w : ℕ} {mem : ℕ → ℕ} {T F : ℕ} (L : List (α → ℚ)) :
    FMatAt w mem T (MaxMinorFinder.colMatrix L) F ↔
      MatAt w mem T (fun (i : Fin (FinEnum.card α)) (k : Fin L.length) => L.get k (FinEnum.equiv.symm i)) F := by
  unfold FMatAt
  refine matAt_congr_dims rfl (finEnum_card_fin L.length) fun i j => ?_
  rw [Matrix.submatrix_apply, finEnum_equiv_symm_fin]
  rfl

set_option maxHeartbeats 400000 in
omit [Fintype α] in
/-- **The table of `colMatrix L`.** -/
theorem tableA_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 138) {L : List (α → ℚ)} {f : ℕ} (hf : x.regs frontier = f)
    (hL : FVecListAt w x.mem (x.regs pl) L f) (hfit : Fits w (f + 2 + FinEnum.card α * L.length)) :
    ∃ y, ExecWithin w tableA x y (13 * (FinEnum.card α * L.length) + 15) ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs cnt = L.length ∧ y.regs dim = FinEnum.card α ∧ y.regs tab = f ∧
      y.regs frontier = f + 2 + FinEnum.card α * L.length ∧
      FMatAt w y.mem f (MaxMinorFinder.colMatrix L) (f + 2 + FinEnum.card α * L.length) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pl = x.regs pl ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  obtain ⟨PL, hPL⟩ : ∃ p, x.regs pl = p := ⟨_, rfl⟩
  rw [hPL] at hL ⊢
  have hcnt : x.mem PL = L.length := hL.length_eq
  have hdim : x.mem (PL + 1) = (FinEnum.card α) := hL.2.2.1
  have hPLf : PL + 1 + L.length < f := hL.1
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (PL + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w ((FinEnum.card α) * L.length) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 2 + (FinEnum.card α) * L.length) := hfit
  unfold tableA
  wram_exec [hPL, hcnt, hdim, hf]
  refine WP.name fun y₀ hy₀ => ?_
  have y₀ix : y₀.regs ix = 0 := by subst hy₀; wram_simp
  have y₀pl : y₀.regs pl = PL := by subst hy₀; wram_simp [hPL]
  have y₀mb : y₀.regs mb = f + 2 := by subst hy₀; wram_simp [hf]
  have y₀cnt : y₀.regs cnt = L.length := by subst hy₀; wram_simp [hPL, hcnt]
  have y₀one : y₀.regs one = 1 := by subst hy₀; wram_simp
  have y₀two : y₀.regs two = 2 := by subst hy₀; wram_simp
  have y₀rc : y₀.regs rc = (FinEnum.card α) * L.length := by subst hy₀; wram_simp [hPL, hcnt, hdim]
  have y₀m : ∀ a, a ≠ f → a ≠ f + 1 → y₀.mem a = x.mem a := by intro a h₁ h₂; subst hy₀; wram_simp
  have y₀f : y₀.mem f = (FinEnum.card α) := by subst hy₀; wram_simp [hf, hPL, hdim]
  have y₀f1 : y₀.mem (f + 1) = L.length := by subst hy₀; wram_simp [hf, hPL, hcnt]
  have hvec : ∀ k < L.length, x.mem (PL + 2 + k) + (FinEnum.card α) < f := fun k hk => by
    have := (hL.2.2.2 ⟨k, hk⟩).1
    simpa using this
  have hlpos : ∀ e < (FinEnum.card α) * L.length, 0 < L.length := fun e he =>
    Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at he; exact Nat.not_lt_zero _ he
  have hread₁ : ∀ e < (FinEnum.card α) * L.length, PL + 2 + e % L.length < f + 2 := fun e he => by
    have := Nat.mod_lt e (hlpos e he); omega
  have hread₂ : ∀ e < (FinEnum.card α) * L.length, y₀.mem (PL + 2 + e % L.length) + 1 + e / L.length < f + 2 := fun e he => by
    have hl0 := hlpos e he
    have hk := Nat.mod_lt e hl0
    have hi : e / L.length < (FinEnum.card α) := (Nat.div_lt_iff_lt_mul hl0).2 he
    rw [y₀m _ (by omega) (by omega)]
    have := hvec (e % L.length) hk
    omega
  obtain ⟨y, hrun, ⟨hregs, hpre, hrest⟩, -⟩ := ExecWithin.loop_count (index := ix) (limit := rc) (N := (FinEnum.card α) * L.length)
    (T := 11) (body := cell) (CellInv y₀ (f + 2) (fun e => y₀.mem (y₀.mem (PL + 2 + e % L.length) + 1 + e / L.length)))
    (fun z hz => by rw [hz.1 rc (by decide) (by decide) (by decide) (by decide) (by decide), y₀rc])
    (cell_exec y₀ y₀pl y₀mb y₀cnt y₀one y₀two rfl hread₁ hread₂ hf₅) (by omega)
    ⟨fun _ _ _ _ _ _ => rfl, fun e' he' => by rw [y₀ix] at he'; omega, fun _ _ => rfl⟩
  rw [y₀ix, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  have hmy : ∀ a < f, y.mem a = x.mem a := fun a ha => by rw [hrest a (by omega), y₀m a (by omega) (by omega)]
  have gr : ∀ q : Fin 138, q ≠ ii → q ≠ jj → q ≠ t → q ≠ s → q ≠ ix → y.regs q = y₀.regs q := hregs
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmy, ?_, ?_, ?_⟩
  · rw [gr one (by decide) (by decide) (by decide) (by decide) (by decide), y₀one]
  · rw [gr two (by decide) (by decide) (by decide) (by decide) (by decide), y₀two]
  · rw [gr cnt (by decide) (by decide) (by decide) (by decide) (by decide), y₀cnt]
  · rw [gr dim (by decide) (by decide) (by decide) (by decide) (by decide)]; subst hy₀; wram_simp [hPL, hdim]
  · rw [gr tab (by decide) (by decide) (by decide) (by decide) (by decide)]; subst hy₀; wram_simp [hf]
  · rw [gr frontier (by decide) (by decide) (by decide) (by decide) (by decide)]; subst hy₀
    wram_simp [hf, hPL, hcnt, hdim]
  · rw [fmatAt_colMatrix_iff]
    refine ⟨by omega, by rw [hrest f (by omega), y₀f], by rw [hrest (f + 1) (by omega), y₀f1], fun i k => ?_⟩
    have hk := k.2
    have hi := i.2
    have hidx : (i : ℕ) * L.length + k < (FinEnum.card α) * L.length := by
      have := Nat.mul_le_mul_right L.length (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at this
      omega
    have hl0 : 0 < L.length := by omega
    have hdm : ((i : ℕ) * L.length + k) / L.length = i ∧ ((i : ℕ) * L.length + k) % L.length = k :=
      ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hl0, Nat.div_eq_of_lt hk, Nat.zero_add],
        by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]⟩
    have hV := hvec k hk
    have e₁ : y₀.mem (PL + 2 + k) = x.mem (PL + 2 + k) := y₀m _ (by omega) (by omega)
    have e₂ : y₀.mem (x.mem (PL + 2 + k) + 1 + i) = x.mem (x.mem (PL + 2 + k) + 1 + i) :=
      y₀m _ (by omega) (by omega)
    rw [hpre _ hidx]
    simp only
    rw [hdm.1, hdm.2, e₁, e₂]
    have hv := (hL.2.2.2 k).2.2 i
    exact (hv.mono_mem hmy).mono (by omega)
  · rw [gr pl (by decide) (by decide) (by decide) (by decide) (by decide), y₀pl]
  · rw [gr beta (by decide) (by decide) (by decide) (by decide) (by decide)]; subst hy₀; wram_simp
  · rw [gr half (by decide) (by decide) (by decide) (by decide) (by decide)]; subst hy₀; wram_simp

/-! ### The finder and the output list -/

omit [Fintype α] in
/-- The vectors of the basis list: `(basisList L)[t] = L[J t]`, with `J t` the `t`-th pivot column of the Bareiss
finder on `colMatrix L`. -/
theorem basisList_get [Fintype α] (L : List (α → ℚ)) (t : Fin (MaxMinorFinder.bareiss.basisList L).length) :
    (MaxMinorFinder.bareiss.basisList L).get t =
      L.get ((MaxMinorFinder.bareissMinor (MaxMinorFinder.colMatrix L)).cols (Fin.cast (List.length_ofFn) t)) := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [MaxMinorFinder.basisList, List.getElem_ofFn]
  rfl

omit [Fintype α] in
/-- The length of the basis list is the number of pivots. -/
theorem basisList_length [Fintype α] (L : List (α → ℚ)) :
    (MaxMinorFinder.bareiss.basisList L).length =
      (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotRows.length := by
  simp only [MaxMinorFinder.basisList, List.length_ofFn]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The finder and the output list.** -/
theorem partB_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 138) {L : List (α → ℚ)} {b PL T F : ℕ}
    (r_tab : y.regs tab = T) (r_pl : y.regs pl = PL) (r_dim : y.regs dim = FinEnum.card α) (r_one : y.regs one = 1)
    (r_two : y.regs two = 2) (r_beta : y.regs beta = radix w) (r_half : y.regs half = w / 2)
    (hF : y.regs frontier = F) (hT : FMatAt w y.mem T (MaxMinorFinder.colMatrix L) F)
    (hL : FVecListAt w y.mem PL L F) (hb : ∀ v ∈ L, ∀ i, RatHeightLE b (v i))
    (hfit : Fits w (F + FinderW.alloc (FinEnum.card α) L.length b + 1 + GatherW.alloc L.length)) :
    ∃ z, ExecWithin w partB y z (FinderW.time (FinEnum.card α) L.length b + GatherW.time L.length + 21) ∧
      FVecListAt w z.mem (z.regs res) (MaxMinorFinder.bareiss.basisList L) (z.regs frontier) ∧
      F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + FinderW.alloc (FinEnum.card α) L.length b + 1 + GatherW.alloc L.length ∧
      (∀ a < F, z.mem a = y.mem a) ∧
      ∀ q : Fin 138, 120 ≤ q.val → q ≠ res → q ≠ frontier → q ≠ pst → q ≠ t → q ≠ s → z.regs q = y.regs q := by
  have hcard : FinEnum.card (Fin L.length) = L.length := finEnum_card_fin L.length
  have hinv := MaxMinorFinder.bareissState_inv (MaxMinorFinder.colMatrix L)
  have hrl : (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotRows.length ≤ L.length := by
    have := (bareissInv_pivotRows_length_le hinv).trans (min_le_right _ _)
    rw [show (clearDenoms (MaxMinorFinder.bareissTable (MaxMinorFinder.colMatrix L))).numCols =
      FinEnum.card (Fin L.length) from rfl, hcard] at this
    exact this
  have hGa := GatherW.alloc_mono hrl
  have hGt := GatherW.time_mono hrl
  have hPL : PL + 1 + L.length < F := hL.1
  unfold partB
  wram_exec [r_tab, r_beta, r_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (FinderW.exec hw (x₁.comap (natBank (k := 120) (n := 138) (by norm_num)))
    (M := MaxMinorFinder.colMatrix L) (b := b) (f := F)
    (by show x₁.regs fBeta = radix w; subst hx₁; wram_simp [r_beta])
    (by show x₁.regs fHalf = w / 2; subst hx₁; wram_simp [r_half])
    (by show x₁.regs fFrontier = F; subst hx₁; wram_simp [hF])
    (by show FMatAt w x₁.mem (x₁.regs fPm) _ F; rw [em₁]; subst hx₁; wram_simp [r_tab]; exact hT)
    (fun i k => hb _ (List.get_mem _ _) i) (by rw [hcard]; exact hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hst₁, -, hlo₁, hhi₁, hmem₁, -, -, -⟩, hout₁⟩
  obtain ⟨Q, hQ⟩ : ∃ q, y₁.regs fRes = q := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs fFrontier = F' := ⟨_, rfl⟩
  have hst₁' : BareissStateAt w y₁.mem Q (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)) F₁ :=
    hQ ▸ hF₁ ▸ hst₁
  have hlo₁' : F ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ F + FinderW.alloc (FinEnum.card α) L.length b := by
    have := hF₁ ▸ hhi₁; rw [hcard] at this; exact this
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have k₁ : ∀ q : Fin 138, 120 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ hq)
  have s₁pl : y₁.regs pl = PL := by rw [k₁ pl (by decide)]; subst hx₁; wram_simp [r_pl]
  have s₁one : y₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hx₁; wram_simp [r_one]
  have s₁two : y₁.regs two = 2 := by rw [k₁ two (by decide)]; subst hx₁; wram_simp [r_two]
  have s₁dim : y₁.regs dim = FinEnum.card α := by rw [k₁ dim (by decide)]; subst hx₁; wram_simp [r_dim]
  obtain ⟨hq6, -, -, hk, hlen, -, hcols, -⟩ := hst₁'
  have h4 : Fits w 4 := hfit.of_le (by omega)
  have hfq : Fits w (Q + 4) := hfit.of_le (by omega)
  have hfq2 : Fits w (Q + 2) := hfit.of_le (by omega)
  have hfpl : Fits w (PL + 1) := hfit.of_le (by omega)
  have hfF : Fits w (F₁ + 1) := hfit.of_le (by omega)
  wram_exec [hQ, hF₁, hk, s₁pl, s₁one, s₁two, s₁dim]
  refine WP.name fun x₂ hx₂ => ?_
  have c₀ : x₂.mem F₁ = (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotRows.length := by
    subst hx₂; wram_simp
  have cm : ∀ a < F₁, x₂.mem a = y₁.mem a := fun a ha => by subst hx₂; wram_simp
  have hcols₂ : WordsAt x₂.mem (y₁.mem (Q + 4)) (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotCols
      (F₁ + 1) := (hcols.mono_mem cm).mono (by omega)
  have hcollt : ∀ l < (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotRows.length,
      (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotCols.getD l 0 < L.length := by
    intro l hl
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hl)]
    have := hinv.col_dim _ (List.getElem_mem (by rw [hlen]; exact hl))
    rw [show (clearDenoms (MaxMinorFinder.bareissTable (MaxMinorFinder.colMatrix L))).numCols =
      FinEnum.card (Fin L.length) from rfl, hcard] at this
    exact this
  wram_call (GatherW.exec hw (x₂.comap (natBank (k := 12) (n := 138) (by norm_num)))
    (idx := (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotCols) (S := PL + 1) (St := 1)
    (n := (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotRows.length) (H := FinEnum.card α)
    (f := F₁ + 1)
    (by show x₂.regs gFrontier = F₁ + 1; subst hx₂; wram_simp [hF₁])
    (by show x₂.regs gSrc = PL + 1; subst hx₂; wram_simp [s₁pl, s₁one])
    (by show x₂.regs gStride = 1; subst hx₂; wram_simp [s₁one])
    (by show x₂.regs gLen = _; subst hx₂; wram_simp [hQ, hk])
    (by show x₂.regs gHdr = FinEnum.card α; subst hx₂; wram_simp [s₁dim])
    (by show WordsAt x₂.mem (x₂.regs gPidx) _ (F₁ + 1)
        rw [show x₂.regs gPidx = y₁.mem (Q + 4) by subst hx₂; wram_simp [hQ]]; exact hcols₂)
    (by rw [hlen]) (fun l hl => by have := hcollt l hl; omega) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hhdr₂, hcells₂, hfr₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs gFrontier = F' := ⟨_, rfl⟩
  have hF₂e : F₂ = F₁ + 1 + GatherW.alloc (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotRows.length :=
    by rw [← hF₂]; exact hfr₂
  have hm₂ : ∀ a < F₁ + 1, y₂.mem a = x₂.mem a := fun a ha => hmem₂ a ha
  have k₂ : ∀ q : Fin 138, 12 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  have hGa' : GatherW.alloc (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotRows.length =
      (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotRows.length + 1 := rfl
  -- the output list
  have hout : FVecListAt w y₂.mem F₁ (MaxMinorFinder.bareiss.basisList L) F₂ := by
    have hbl := basisList_length L
    refine ⟨by rw [hbl]; omega, by rw [hm₂ _ (by omega), c₀, hbl], hhdr₂, fun t => ?_⟩
    have ht : (t : ℕ) < (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotRows.length :=
      lt_of_lt_of_eq t.2 hbl
    have hc := hcells₂ t ht
    rw [show F₁ + 1 + 1 + (t : ℕ) = F₁ + 2 + t by omega] at hc
    rw [hc]
    have hcl := hcollt t ht
    have hJ : ((MaxMinorFinder.bareissMinor (MaxMinorFinder.colMatrix L)).cols (Fin.cast List.length_ofFn t) : ℕ) =
        (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotCols.getD t 0 := by
      have e := MaxMinorFinder.val_equiv_bareissMinor_cols (MaxMinorFinder.colMatrix L) (Fin.cast List.length_ofFn t)
      rw [finEnum_equiv_fin_val] at e
      rw [e, List.getD_eq_getElem]
      rfl
    have hv := hL.2.2.2 ⟨_, hcl⟩
    rw [show PL + 1 + (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotCols.getD t 0 * 1 + 1 =
      PL + 2 + (MaxMinorFinder.bareissState (MaxMinorFinder.colMatrix L)).pivotCols.getD t 0 by ring,
      cm _ (by omega), hm₁ _ (by omega)]
    show VecAt w y₂.mem _ ((MaxMinorFinder.bareiss.basisList L).get t ∘ FinEnum.equiv.symm) _
    rw [basisList_get]
    have hJ' : (MaxMinorFinder.bareissMinor (MaxMinorFinder.colMatrix L)).cols (Fin.cast List.length_ofFn t) =
        ⟨_, hcl⟩ := Fin.ext hJ
    rw [hJ']
    exact RatVec.vecAt_mono (hv.mono_mem fun a ha => by rw [hm₂ a (by omega), cm a (by omega), hm₁ a (by omega)])
      (by omega)
  have t₂res : y₂.regs res = F₁ := by rw [k₂ res (by decide)]; subst hx₂; wram_simp [hF₁]
  wram_exec [hF₂]
  refine ⟨by rw [hcard]; omega, by wram_simp [t₂res]; exact hout, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    fun q hq n₁ n₂ n₃ n₄ n₅ => ?_⟩
  · wram_simp
    rw [hm₂ a (by omega), cm a (by omega), hm₁ a ha]
  · wram_simp
    rw [k₂ q (by omega)]
    have m₁ : q ≠ gSrc := RatVec.fin_ne_of_lt (show 120 ≤ q.val from hq) (by decide)
    have m₂ : q ≠ gPidx := RatVec.fin_ne_of_lt (show 120 ≤ q.val from hq) (by decide)
    have m₃ : q ≠ gStride := RatVec.fin_ne_of_lt (show 120 ≤ q.val from hq) (by decide)
    have m₄ : q ≠ gLen := RatVec.fin_ne_of_lt (show 120 ≤ q.val from hq) (by decide)
    have m₅ : q ≠ gHdr := RatVec.fin_ne_of_lt (show 120 ≤ q.val from hq) (by decide)
    have m₆ : q ≠ gFrontier := RatVec.fin_ne_of_lt (show 120 ≤ q.val from hq) (by decide)
    subst hx₂; wram_simp
    rw [k₁ q hq]
    have m₇ : q ≠ fPm := RatVec.fin_ne_of_lt (show 120 ≤ q.val from hq) (by decide)
    have m₈ : q ≠ fBeta := RatVec.fin_ne_of_lt (show 120 ≤ q.val from hq) (by decide)
    have m₉ : q ≠ fHalf := RatVec.fin_ne_of_lt (show 120 ≤ q.val from hq) (by decide)
    have m₁₀ : q ≠ fFrontier := RatVec.fin_ne_of_lt (show 120 ≤ q.val from hq) (by decide)
    subst hx₁; wram_simp

/-! ### The program -/

/-- **The basis of a span on the word RAM.** For `w ≥ 2`, a list `L` of vectors `α → ℚ` at `pl` (`FVecListAt`) below
the frontier `f`, every entry of height at most `2 ^ b` (`RatHeightLE b`), the radix in `beta`, `w / 2` in `half`, and
the largest address `f + alloc m |L| b` fitting a word (`m = card α`), the program writes the list
`MaxMinorFinder.bareiss.basisList L` (`FVecListAt`; its vectors are those of `L`, shared) and leaves its address in
`res`, within `time m |L| b` instructions; all new cells lie in `[f, f + alloc m |L| b)`. Memory below `f`, the radix,
`half` and `pl` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 138) {L : List (α → ℚ)} {b f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hL : FVecListAt w x.mem (x.regs pl) L f) (hb : ∀ v ∈ L, ∀ i, RatHeightLE b (v i))
    (hfit : Fits w (f + alloc (FinEnum.card α) L.length b)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) L.length b) ∧
      FVecListAt w y.mem (y.regs res) (MaxMinorFinder.bareiss.basisList L) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (FinEnum.card α) L.length b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pl = x.regs pl := by
  have hal : alloc (FinEnum.card α) L.length b = FinEnum.card α * L.length + FinderW.alloc (FinEnum.card α) L.length b +
      GatherW.alloc L.length + 3 := rfl
  rw [hal] at hfit ⊢
  obtain ⟨y₁, h₁, s_one, s_two, s_cnt, s_dim, s_tab, s_fr, s_T, s_mem, s_pl, s_beta, s_half⟩ :=
    tableA_exec hw x hf hL (hfit.of_le (by omega))
  have hL₁ : FVecListAt w y₁.mem (x.regs pl) L (f + 2 + FinEnum.card α * L.length) :=
    (hL.mono_mem s_mem).mono (by omega)
  obtain ⟨y₂, h₂, hout, hlo, hhi, hmem, k₂⟩ := partB_exec hw y₁ s_tab s_pl s_dim s_one s_two
    (by rw [s_beta, hbeta]) (by rw [s_half, hhalf]) s_fr s_T hL₁ hb (hfit.of_le (by omega))
  refine ⟨y₂, ExecWithin.mono (ExecWithin.seq h₁ h₂) (by unfold time; omega), hout, by omega, by omega,
    fun a ha => by rw [hmem a (by omega), s_mem a ha], ?_, ?_, ?_⟩
  · rw [k₂ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_beta, hbeta]
  · rw [k₂ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_half, hhalf]
  · rw [k₂ pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_pl]

/-- **The basis of a span on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 138 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {L : List (α → ℚ)} {b f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hL : FVecListAt w x.mem (x.regs (g pl)) L f) (hb : ∀ v ∈ L, ∀ i, RatHeightLE b (v i))
    (hfit : Fits w (f + alloc (FinEnum.card α) L.length b)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (FinEnum.card α) L.length b) ∧
      FVecListAt w y.mem (y.regs (g res)) (MaxMinorFinder.bareiss.basisList L) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc (FinEnum.card α) L.length b ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pl) = x.regs (g pl) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hL hb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

end BasisListW

end ShortestVectorLIP.WordRAM.IqsW
