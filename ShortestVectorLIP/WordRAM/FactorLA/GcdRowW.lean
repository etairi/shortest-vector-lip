import ShortestVectorLIP.WordRAM.FactorLA.GcdTableW
import ShortestVectorLIP.WordRAM.FactorLA.SylvesterW
import ShortestVectorLIP.Factoring.Calls

/-!
# The gcd row of integer lists on the word RAM

The gcds of the factoring algorithm (3.5) of Lenstra–Lenstra–Lovász [LLL82, §3] are computed at
Level F by fraction-free elimination (`Factoring/Gcd.lean`): `Factoring.gcdRow bs` runs
cslib-frontier's Bareiss–Jordan elimination `bareissElim` on the integer matrix `gcdTable bs` and
reads, in its final table, the row of the last pivot, in ascending order of degrees
(`gcdRow_spec`: a gcd over `ℚ`); `gcdPrim bs` is its primitive part, trimmed. This file computes
`gcdRow bs` exactly on the word RAM. Composing it with the primitive part and the trimming
(`gcdPrim = trim ∘ primPartZ ∘ gcdRow`) is left to the users of these programs. No numbered statement
of the paper is proved here.

## The program

`GcdRowW.program` (132 registers; `GcdDegW`, `GcdTableW` and `BareissElimColsW` run in the banks
`0, …, 21`, `0, …, 28` and `0, …, 110`): for a list of integer lists `bs` (`IntListListAt`), it
computes `m = gcdDeg bs` (`GcdDegW`), builds `gcdTable bs` at the frontier (`GcdTableW`), runs the
elimination on all its `2m` columns (`BareissElimColsW`, so the final state is
`bareissElim (gcdTable bs)`), and then (`extract`) reads the number `k` of pivots and the last pivot
row `p = pivotRows[k − 1]` (`0` if `k = 0`) in the state record (`select`), the dimensions of the
final table (`shape`), and copies the pointers of row `p`, from the last column down to the first,
into a fresh integer list (`IntListAt`) at the frontier; it is empty if `p` is not a row (no rows at
all). The entries are shared with the final table.

## Costs

For `t` lists of length at most `L`, the degree bound is `m = gcdDeg bs ≤ L + 1`, the table has
`t m ≤ t (L + 1)` rows and `2m ≤ 2 (L + 1)` columns. For entries of the table of absolute value at
most `B` and any `K ≥ ⌊log₂ (stageEntryBound R C B)⌋ + 1` (the bound `bareissBits` of
`Factoring/Calls.lean` for the calls of (3.5)), the program takes at most
`time t L K = GcdDegW.time t L + GcdTableW.time t (L + 1) +
BareissElimColsW.time (t (L + 1)) (2 (L + 1)) (2 (L + 1)) K + extractTime (2 (L + 1)) + 30`
instructions (`extractTime C = 8 C + 34`) and
`alloc t L K = GcdTableW.alloc t (L + 1) + BareissElimColsW.alloc (t (L + 1)) (2 (L + 1))
(2 (L + 1)) K + 2 (L + 1) + 1` cells. Both are monotone in `K`, so that the entry and digit bounds of
the calls (`bareissEntryBound`, `bareissBits`, `Factoring.CallBound`) plug in.

## References

* [LLL82] A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534.
-/

namespace ShortestVectorLIP.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.Factoring

namespace GcdRowW

/-! ### Level-F facts -/

/-- The row of the last pivot of a state of the elimination, reversed. -/
def lastRow (S : BareissState) : List ℤ :=
  (S.table.rows.getD (S.pivotRows.getD (S.pivotRows.length - 1) 0) []).reverse

/-- `gcdRow` is the last row of the elimination of the gcd matrix over all its columns. -/
theorem gcdRow_eq (bs : List (List ℤ)) :
    gcdRow bs = lastRow (bareissElimCols (gcdTable bs) (gcdTable bs).numCols) := rfl

/-- `gcdDeg bs ≤ L + 1` for lists of length at most `L`. -/
theorem gcdDeg_le {bs : List (List ℤ)} {L : ℕ} (hL : ∀ b ∈ bs, b.length ≤ L) :
    gcdDeg bs ≤ L + 1 := by
  have h := GcdDegW.degPrefix_le (B := L + 1) (by omega)
    (fun b hb => (GcdDegW.deg_le_length b).trans ((hL b hb).trans (by omega))) bs.length
  rwa [GcdDegW.degPrefix_length] at h

/-! ### The program -/

/-- The list of lists of `GcdDegW` (bank register `GcdDegW.pbs`). -/
abbrev gPbs : Fin 132 := 13
/-- The frontier of `GcdDegW` (bank register `GcdDegW.frontier`). -/
abbrev gFrontier : Fin 132 := 14
/-- The result of `GcdDegW` (bank register `GcdDegW.mres`). -/
abbrev gMres : Fin 132 := 15
/-- The list of lists of `GcdTableW` (bank register `GcdTableW.pbs`). -/
abbrev cPbs : Fin 132 := 10
/-- The degree bound of `GcdTableW` (bank register `GcdTableW.mm`). -/
abbrev cMm : Fin 132 := 11
/-- The frontier of `GcdTableW` (bank register `GcdTableW.frontier`). -/
abbrev cFrontier : Fin 132 := 12
/-- The table of `GcdTableW` (bank register `GcdTableW.res`). -/
abbrev cRes : Fin 132 := 13
/-- The table of `BareissElimColsW` (bank register `BareissElimColsW.ptab`). -/
abbrev bPtab : Fin 132 := 95
/-- The column limit of `BareissElimColsW` (bank register `BareissElimColsW.lim`). -/
abbrev bLim : Fin 132 := 96
/-- The radix of `BareissElimColsW` (bank register `BareissElimColsW.beta`). -/
abbrev bBeta : Fin 132 := 97
/-- The half width of `BareissElimColsW` (bank register `BareissElimColsW.half`). -/
abbrev bHalf : Fin 132 := 98
/-- The frontier of `BareissElimColsW` (bank register `BareissElimColsW.frontier`). -/
abbrev bFrontier : Fin 132 := 99
/-- The final state of `BareissElimColsW` (bank register `BareissElimColsW.res`). -/
abbrev bRes : Fin 132 := 100
/-- Input: the list of lists `bs` (preserved). -/
abbrev pbs : Fin 132 := 111
/-- The radix (preserved). -/
abbrev beta : Fin 132 := 112
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 132 := 113
/-- The frontier. -/
abbrev frontier : Fin 132 := 114
/-- Output: the address of the list `gcdRow bs`. -/
abbrev res : Fin 132 := 115
/-- The degree bound `m = gcdDeg bs`. -/
abbrev mreg : Fin 132 := 116
/-- The address of the final state. -/
abbrev st : Fin 132 := 117
/-- The number of pivots. -/
abbrev kk : Fin 132 := 118
/-- The row of the last pivot. -/
abbrev pr : Fin 132 := 119
/-- The address of the final table. -/
abbrev tab2 : Fin 132 := 120
/-- The number of rows of the final table. -/
abbrev nr2 : Fin 132 := 121
/-- The number of columns of the final table. -/
abbrev nc2 : Fin 132 := 122
/-- Constant one. -/
abbrev one : Fin 132 := 123
/-- Constant zero. -/
abbrev zero : Fin 132 := 124
/-- Scratch. -/
abbrev tmp : Fin 132 := 125
/-- The length of the result. -/
abbrev len : Fin 132 := 126
/-- The loop index. -/
abbrev aa : Fin 132 := 127
/-- The address of the pointer cell of the last entry of the row. -/
abbrev src : Fin 132 := 128
/-- The address of the gcd matrix. -/
abbrev tab : Fin 132 := 129
/-- The number of columns `2m`. -/
abbrev lim : Fin 132 := 130
/-- Address scratch. -/
abbrev addr : Fin 132 := 131

/-- A register at or above `111` is not one of the bank registers below `111`. -/
theorem ne_low {q i : Fin 132} (hq : 111 ≤ q.val) (hi : i.val < 111) : q ≠ i := by
  intro h
  rw [h] at hq
  omega

/-- The row of the last pivot: `pivotRows[k − 1]`, or `0` if there is no pivot. -/
def select : Code .standard 132 := ram[
  tmp ← st + one; tmp ← tmp + one; kk ← *tmp;
  if zero < kk then [ tmp ← tmp + one; tmp ← *tmp; aa ← kk - one; tmp ← tmp + aa; pr ← *tmp ]
  else [ pr ← zero ] ]

/-- The final table, its dimensions, the length of the result (the number of columns if `p` is a
row, `0` otherwise) and the address of the pointer cell of the last entry of row `p`. -/
def shape : Code .standard 132 := ram[
  tab2 ← *st; nr2 ← *tab2; tmp ← tab2 + one; nc2 ← *tmp; res ← frontier;
  if pr < nr2 then [ len ← nc2; tmp ← pr * nc2; src ← tab2 + tmp; src ← src + one;
    src ← src + nc2 ]
  else [ len ← zero; src ← zero ] ]

/-- One entry of the result: the pointer of the entry `len − 1 − a` of row `p`. -/
def copyBody : Code .standard 132 := ram[
  tmp ← src - aa; tmp ← *tmp; addr ← res + aa; addr ← addr + one; *addr ← tmp; aa ← aa + one ]

/-- **The last pivot row, reversed**, as an integer list at the frontier. -/
def extract : Code .standard 132 := ram[
  ⟪select⟫; ⟪shape⟫; *res ← len; aa ← #0;
  while aa < len do [ ⟪copyBody⟫ ];
  tmp ← res + len; frontier ← tmp + one ]

/-- **The gcd row** `gcdRow bs`: `gcdDeg bs`, the gcd matrix, the elimination, and the row of the
last pivot. -/
def program : Code .standard 132 := ram[
  one ← #1; zero ← #0;
  gPbs ← pbs; gFrontier ← frontier;
  ⟪GcdDegW.program.rename (natBank (by norm_num))⟫;
  mreg ← gMres;
  cPbs ← pbs; cMm ← mreg; cFrontier ← frontier;
  ⟪GcdTableW.program.rename (natBank (by norm_num))⟫;
  tab ← cRes; frontier ← cFrontier; lim ← mreg + mreg;
  bPtab ← tab; bLim ← lim; bBeta ← beta; bHalf ← half; bFrontier ← frontier;
  ⟪BareissElimColsW.program.rename (natBank (by norm_num))⟫;
  st ← bRes; frontier ← bFrontier;
  ⟪extract⟫ ]

/-- **The row of the last pivot.** -/
theorem select_exec {w : ℕ} (y : Data 132) {S : BareissState} {Q F : ℕ}
    (hst : BareissStateAt w y.mem Q S F) (hQ : y.regs st = Q) (hone : y.regs one = 1)
    (hzero : y.regs zero = 0) (hfit : Fits w F) :
    ∃ z, ExecWithin w select y z 12 ∧
      z.regs pr = S.pivotRows.getD (S.pivotRows.length - 1) 0 ∧ z.mem = y.mem ∧
      ∀ q : Fin 132, q ≠ tmp → q ≠ kk → q ≠ aa → q ≠ pr → z.regs q = y.regs q := by
  obtain ⟨hQF, -, -, hk, -, hrows, -, -⟩ := hst
  obtain ⟨R, hR⟩ : ∃ R, y.mem (Q + 3) = R := ⟨_, rfl⟩
  rw [hR] at hrows
  obtain ⟨hRF, hRv⟩ := hrows
  have hk' : y.mem (Q + 1 + 1) = S.pivotRows.length := by
    rw [show Q + 1 + 1 = Q + 2 by omega]; exact hk
  have hR' : y.mem (Q + 1 + 1 + 1) = R := by rw [show Q + 1 + 1 + 1 = Q + 3 by omega]; exact hR
  have hfQ : Fits w (Q + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold select
  by_cases hk0 : 0 < S.pivotRows.length
  · have hfR : Fits w (R + (S.pivotRows.length - 1)) := hfit.of_le (by omega)
    have hfk : Fits w (S.pivotRows.length - 1) := hfit.of_le (by omega)
    have hread : y.mem (R + (S.pivotRows.length - 1)) = S.pivotRows.getD
        (S.pivotRows.length - 1) 0 := hRv _ (by omega)
    wram_exec [hQ, hone, hk', hzero, hR', hread]
    exact ⟨rfl, rfl, fun q b₁ b₂ b₃ b₄ => by wram_simp⟩
  · have hnil : S.pivotRows = [] := List.eq_nil_of_length_eq_zero (by omega)
    wram_exec [hQ, hone, hk', hzero]
    refine ⟨?_, rfl, fun q b₁ b₂ b₃ b₄ => by wram_simp⟩
    wram_simp [hzero]
    rw [hnil]
    rfl

/-- **The dimensions, the length and the source address.** -/
theorem shape_exec {w : ℕ} (y : Data 132) {T : IntTable} {Q Tb F p : ℕ}
    (hT : IntTableAt w y.mem Tb T F) (hQ : y.regs st = Q) (hTb : y.mem Q = Tb)
    (hp : y.regs pr = p) (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (hfit : Fits w F) :
    ∃ z, ExecWithin w shape y z 16 ∧ z.regs tab2 = Tb ∧ z.regs nr2 = T.numRows ∧
      z.regs nc2 = T.numCols ∧ z.regs res = y.regs frontier ∧
      z.regs len = (if p < T.numRows then T.numCols else 0) ∧
      z.regs src = (if p < T.numRows then Tb + 1 + p * T.numCols + T.numCols else 0) ∧
      z.mem = y.mem ∧ ∀ q : Fin 132, q ≠ tab2 → q ≠ nr2 → q ≠ tmp → q ≠ nc2 → q ≠ res →
        q ≠ len → q ≠ src → z.regs q = y.regs q := by
  obtain ⟨-, hsize, hr, hc, -⟩ := hT
  have hfT : Fits w (Tb + 1) := hfit.of_le (by omega)
  have hr' : y.mem Tb = T.numRows := hr
  have hc' : y.mem (Tb + 1) = T.numCols := hc
  unfold shape
  by_cases hpr : p < T.numRows
  · have hpc : p * T.numCols + T.numCols ≤ T.numRows * T.numCols := by
      have := Nat.mul_le_mul_right T.numCols (show p + 1 ≤ T.numRows by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    have hf₁ : Fits w (p * T.numCols) := hfit.of_le (by omega)
    have hf₂ : Fits w (Tb + p * T.numCols) := hfit.of_le (by omega)
    have hf₃ : Fits w (Tb + p * T.numCols + 1) := hfit.of_le (by omega)
    have hf₄ : Fits w (Tb + p * T.numCols + 1 + T.numCols) := hfit.of_le (by omega)
    wram_exec [hQ, hTb, hr', hone, hc', hp]
    refine ⟨rfl, rfl, rfl, rfl, by wram_simp; rw [ite_eq_left hpr],
      by wram_simp; rw [ite_eq_left hpr]; omega, rfl,
      fun q b₁ b₂ b₃ b₄ b₅ b₆ b₇ => by wram_simp⟩
  · wram_exec [hQ, hTb, hr', hone, hc', hp, hzero]
    refine ⟨rfl, rfl, rfl, rfl, by wram_simp; rw [ite_eq_right hpr],
      by wram_simp; rw [ite_eq_right hpr], rfl,
      fun q b₁ b₂ b₃ b₄ b₅ b₆ b₇ => by wram_simp⟩

/-- The invariant of the copy loop after `a` entries: the pointer cells `F + 1 + a'` of the result
hold the entries `a'` of the reversed row, as integers of the memory `M₀` below `F`. -/
def CopyInv (w : ℕ) (row : List ℤ) (F S₀ P β h : ℕ) (M₀ : ℕ → ℕ) (a : ℕ) (y : Data 132) :
    Prop :=
  y.regs src = S₀ ∧ y.regs res = F ∧ y.regs len = row.length ∧ y.regs one = 1 ∧
    y.regs pbs = P ∧ y.regs beta = β ∧ y.regs half = h ∧ (∀ x < F, y.mem x = M₀ x) ∧
    y.mem F = row.length ∧
    ∀ a' < a, IntAt w M₀ (y.mem (F + 1 + a')) (row.reverse.getD a' 0) F

/-- **One entry** of the copy keeps the invariant. -/
theorem copy_step {w : ℕ} {row : List ℤ} {F S₀ P β h : ℕ} {M₀ : ℕ → ℕ}
    (hsrc : ∀ a' < row.length, S₀ - a' < F ∧
      IntAt w M₀ (M₀ (S₀ - a')) (row.reverse.getD a' 0) F)
    (hfit : Fits w (F + row.length + 1)) (y : Data 132)
    (hy : CopyInv w row F S₀ P β h M₀ (y.regs aa) y) (ha : y.regs aa < row.length) :
    ∃ z, ExecWithin w copyBody y z 6 ∧ CopyInv w row F S₀ P β h M₀ (y.regs aa + 1) z ∧
      z.regs aa = y.regs aa + 1 := by
  obtain ⟨hsrc', hres, hlen, hone, hP, hβ, hh, hM, hF, hdone⟩ := hy
  obtain ⟨a, hav⟩ : ∃ a, y.regs aa = a := ⟨_, rfl⟩
  rw [hav] at ha hdone ⊢
  obtain ⟨hlt, hint⟩ := hsrc a ha
  have hread : y.mem (S₀ - a) = M₀ (S₀ - a) := hM _ hlt
  have hVF : M₀ (S₀ - a) < F := hint.lt
  have hf₁ : Fits w (S₀ - a) := hfit.of_le (by omega)
  have hf₂ : Fits w (M₀ (S₀ - a)) := hfit.of_le (by omega)
  have hf₃ : Fits w (F + a + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (a + 1) := hfit.of_le (by omega)
  unfold copyBody
  wram_exec [hsrc', hav, hread, hres, hone]
  refine ⟨?_, by wram_simp⟩
  refine ⟨by wram_simp [hsrc'], by wram_simp [hres], by wram_simp [hlen], by wram_simp [hone],
    by wram_simp [hP], by wram_simp [hβ], by wram_simp [hh], fun x hx => ?_, ?_,
    fun a' ha' => ?_⟩
  · wram_simp
    exact hM x hx
  · wram_simp
    exact hF
  · wram_simp
    simp only [Data.write_mem]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha' with ha' | rfl
    · rw [Function.update_of_ne (by omega)]
      exact hdone a' ha'
    · rw [show F + 1 + a' = F + a' + 1 by omega, Function.update_self]
      exact hint

/-- The instruction bound of `extract` for `C` columns. -/
def extractTime (C : ℕ) : ℕ := 8 * C + 34

/-- **The last pivot row, reversed, as a fresh integer list.** For a state `S` of the elimination
at `Q` (in `st`) below the frontier `F`, the program writes `lastRow S` (`IntListAt`) at `F`, whose
entries are shared with the final table, and sets the frontier to `F + 1 + |lastRow S|`. -/
theorem extract_exec {w : ℕ} (y : Data 132) {S : BareissState} {Q F P β h : ℕ}
    (hst : BareissStateAt w y.mem Q S F) (hQ : y.regs st = Q) (hfr : y.regs frontier = F)
    (hone : y.regs one = 1) (hzero : y.regs zero = 0)
    (hP : y.regs pbs = P) (hβ : y.regs beta = β) (hh : y.regs half = h)
    (hfit : Fits w (F + S.table.numCols + 1)) :
    ∃ z, ExecWithin w extract y z (extractTime S.table.numCols) ∧
      z.regs res = F ∧ IntListAt w z.mem F (lastRow S) (z.regs frontier) ∧
      z.regs frontier = F + 1 + (lastRow S).length ∧ (lastRow S).length ≤ S.table.numCols ∧
      (∀ a < F, z.mem a = y.mem a) ∧ z.regs pbs = P ∧ z.regs beta = β ∧ z.regs half = h := by
  have hFfit : Fits w F := hfit.of_le (by omega)
  have hT := hst.2.1
  obtain ⟨Tb, hTb⟩ : ∃ Tb, y.mem Q = Tb := ⟨_, rfl⟩
  rw [hTb] at hT
  obtain ⟨⟨hrl, hrw⟩, hsize, -, -, hent⟩ := hT
  set p := S.pivotRows.getD (S.pivotRows.length - 1) 0 with hpdef
  set row := S.table.rows.getD p [] with hrowdef
  set nc := S.table.numCols with hncdef
  set nr := S.table.numRows with hnrdef
  have hrowlen : row.length = if p < nr then nc else 0 := by
    split_ifs with hp
    · rw [hrowdef, List.getD_eq_getElem _ _ (by omega)]
      exact hrw _ (List.getElem_mem _)
    · rw [hrowdef, List.getD_eq_default _ _ (by omega)]
      rfl
  have hlast : lastRow S = row.reverse := rfl
  unfold extract
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (select_exec y hst hQ hone hzero hFfit) with z₁ ⟨hpr₁, hmem₁, hreg₁⟩
  have k₁ : z₁.regs st = Q ∧ z₁.regs one = 1 ∧ z₁.regs zero = 0 ∧ z₁.regs frontier = F ∧
      z₁.regs pbs = P ∧ z₁.regs beta = β ∧ z₁.regs half = h := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hreg₁ _ (by decide) (by decide) (by decide) (by decide)];
        first | exact hQ | exact hone | exact hzero | exact hfr | exact hP | exact hβ | exact hh)
  obtain ⟨k₁st, k₁one, k₁zero, k₁fr, k₁P, k₁β, k₁h⟩ := k₁
  have hT₁ : IntTableAt w z₁.mem Tb S.table F := by
    rw [hmem₁]
    exact ⟨⟨hrl, hrw⟩, hsize, by rw [← hTb]; exact hst.2.1.2.2.1,
      by rw [← hTb]; exact hst.2.1.2.2.2.1, hent⟩
  refine WP.seq ?_
  wram_call (shape_exec z₁ hT₁ k₁st (by rw [hmem₁]; exact hTb) hpr₁ k₁one k₁zero hFfit)
    with z₂ ⟨htab₂, hnr₂, hnc₂, hres₂, hlen₂, hsrc₂, hmem₂, hreg₂⟩
  rw [k₁fr] at hres₂
  have k₂ : z₂.regs one = 1 ∧ z₂.regs pbs = P ∧ z₂.regs beta = β ∧ z₂.regs half = h := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [hreg₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; first | exact k₁one | exact k₁P | exact k₁β | exact k₁h)
  obtain ⟨k₂one, k₂P, k₂β, k₂h⟩ := k₂
  rw [← hrowlen] at hlen₂
  have hlenF : row.length ≤ nc := by rw [hrowlen]; split_ifs <;> omega
  have hfl : Fits w row.length := hfit.of_le (by omega)
  wram_exec [hres₂, hlen₂]
  refine WP.name fun z₃ hz₃ => ?_
  -- the source cells
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, (if p < nr then Tb + 1 + p * nc + nc else 0) = S₀ := ⟨_, rfl⟩
  rw [hS₀] at hsrc₂
  have hM₀ : ∀ x < F, z₃.mem x = y.mem x := fun x hx => by
    subst hz₃
    wram_simp
    rw [hmem₂, hmem₁]
  have hsrc : ∀ a' < row.length, S₀ - a' < F ∧
      IntAt w y.mem (y.mem (S₀ - a')) (row.reverse.getD a' 0) F := by
    intro a' ha'
    have hp : p < nr := by
      by_contra hp
      rw [hrowlen, ite_eq_right hp] at ha'
      omega
    have hrl' : row.length = nc := by rw [hrowlen, ite_eq_left hp]
    rw [ite_eq_left hp] at hS₀
    have hpc : p * nc + nc ≤ nr * nc := by
      have := Nat.mul_le_mul_right nc (show p + 1 ≤ nr by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    have e : S₀ - a' = Tb + 2 + (p * nc + (nc - 1 - a')) := by omega
    refine ⟨by omega, ?_⟩
    rw [e, List.getD_reverse a' ha', hrl']
    have h1 := hent p hp (nc - 1 - a') (by omega)
    have h2 : S.table.entry p (nc - 1 - a') = row.getD (nc - 1 - a') 0 := rfl
    rw [h2] at h1
    exact h1
  have hI : CopyInv w row F S₀ P β h y.mem (z₃.regs aa) z₃ := by
    have ha₀ : z₃.regs aa = 0 := by subst hz₃; wram_simp
    rw [ha₀]
    refine ⟨by subst hz₃; wram_simp [hsrc₂], by subst hz₃; wram_simp [hres₂],
      by subst hz₃; wram_simp [hlen₂], by subst hz₃; wram_simp [k₂one],
      by subst hz₃; wram_simp [k₂P], by subst hz₃; wram_simp [k₂β],
      by subst hz₃; wram_simp [k₂h], hM₀, by subst hz₃; wram_simp [hres₂, hlen₂],
      fun a' ha' => absurd ha' (Nat.not_lt_zero _)⟩
  have ha₀ : z₃.regs aa = 0 := by subst hz₃; wram_simp
  obtain ⟨z₄, hz₄, hI₄, -⟩ := ExecWithin.loop_count (index := aa) (limit := len)
    (N := row.length) (T := 6) (body := copyBody)
    (fun a z => CopyInv w row F S₀ P β h y.mem a z) (fun z hz => hz.2.2.1)
    (fun z hz ha => copy_step hsrc (hfit.of_le (by omega)) z hz ha) (by omega) hI
  rw [ha₀, Nat.sub_zero] at hz₄
  refine WP.of_execWithin hz₄ ?_
  obtain ⟨-, hres₄, hlen₄, hone₄, hP₄, hβ₄, hh₄, hM₄, hF₄, hdone₄⟩ := hI₄
  have hfF : Fits w (F + row.length) := hfit.of_le (by omega)
  have hfF' : Fits w (F + row.length + 1) := hfit.of_le (by omega)
  wram_exec [hres₄, hlen₄, hone₄]
  have hlr : (lastRow S).length = row.length := by rw [hlast, List.length_reverse]
  refine ⟨by unfold extractTime; omega, by wram_simp [hres₄], ?_, ?_, by rw [hlr]; exact hlenF,
    fun a ha => by wram_simp; exact hM₄ a ha, by wram_simp [hP₄], by wram_simp [hβ₄],
    by wram_simp [hh₄]⟩
  swap
  · wram_simp
    rw [hlr]
    omega
  wram_simp
  rw [hlast]
  refine ⟨by rw [List.length_reverse]; omega, by rw [List.length_reverse]; exact hF₄,
    fun i hi => ?_⟩
  rw [List.length_reverse] at hi
  rw [← List.getD_eq_getElem _ 0 (by rw [List.length_reverse]; exact hi)]
  exact ((hdone₄ i hi).mono_mem fun x hx => hM₄ x hx).mono (by omega)

/-- The instruction bound for `t` lists of length at most `L` and the digit bound `K` of the
elimination. -/
def time (t L K : ℕ) : ℕ :=
  GcdDegW.time t L + GcdTableW.time t (L + 1) +
    BareissElimColsW.time (t * (L + 1)) (2 * (L + 1)) (2 * (L + 1)) K +
    extractTime (2 * (L + 1)) + 30

/-- The cells allocated for `t` lists of length at most `L` and the digit bound `K` of the
elimination. -/
def alloc (t L K : ℕ) : ℕ :=
  GcdTableW.alloc t (L + 1) +
    BareissElimColsW.alloc (t * (L + 1)) (2 * (L + 1)) (2 * (L + 1)) K + 2 * (L + 1) + 1

/-- **The gcd row on the word RAM.** For a list of integer lists `bs` (`IntListListAt`) at `pbs`
below the frontier `F`, all of length at most `L`, with the radix in `beta` and the half width in
`half`, entries of the gcd matrix of absolute value at most `B`, and a digit bound `K` with
`⌊log₂ (stageEntryBound R C B)⌋ + 1 ≤ K` for the dimensions `R × C` of `gcdTable bs` (the forms of
`Factoring.CallBound` for the elimination), the program leaves in `res` the address of the list
`gcdRow bs` (`IntListAt`, entries shared with the final table of the elimination), within
`time |bs| L K` instructions; the frontier stays in `[F, F + alloc |bs| L K]`. Memory below `F`, the
radix, the half width and `pbs` are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 132) {bs : List (List ℤ)} {F L B K : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hfr : x.regs frontier = F)
    (hbs : IntListListAt w x.mem (x.regs pbs) bs F) (hL : ∀ b ∈ bs, b.length ≤ L)
    (hB : ∀ (i : Fin (gcdTable bs).numRows) (j : Fin (gcdTable bs).numCols),
      |(gcdTable bs).toMatrix i j| ≤ (B : ℤ))
    (hK : Nat.log 2 (stageEntryBound (gcdTable bs).numRows (gcdTable bs).numCols B) + 1 ≤ K)
    (hfit : Fits w (F + alloc bs.length L K)) :
    ∃ y, ExecWithin w program x y (time bs.length L K) ∧
      IntListAt w y.mem (y.regs res) (gcdRow bs) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc bs.length L K ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pbs = x.regs pbs := by
  obtain ⟨P, hP⟩ : ∃ P, x.regs pbs = P := ⟨_, rfl⟩
  rw [hP] at hbs ⊢
  have hm1 : 1 ≤ gcdDeg bs := one_le_gcdDeg bs
  have hmL : gcdDeg bs ≤ L + 1 := gcdDeg_le hL
  have hTr : (gcdTable bs).numRows = bs.length * gcdDeg bs := rfl
  have hTc : (gcdTable bs).numCols = 2 * gcdDeg bs := rfl
  obtain ⟨Ka, hKa⟩ : ∃ Ka, Nat.log 2 (stageEntryBound (gcdTable bs).numRows
      (gcdTable bs).numCols B) + 1 = Ka := ⟨_, rfl⟩
  rw [hKa] at hK
  have hRle : (gcdTable bs).numRows ≤ bs.length * (L + 1) := by
    rw [hTr]; exact Nat.mul_le_mul_left _ hmL
  have hCle : (gcdTable bs).numCols ≤ 2 * (L + 1) := by rw [hTc]; omega
  have hTb := ResAbsW.bareissTime_mono hRle hCle hCle hK
  have hAb := ResAbsW.bareissAlloc_mono hRle hCle hCle hK
  have hTt : GcdTableW.time bs.length (gcdDeg bs) ≤ GcdTableW.time bs.length (L + 1) := by
    unfold GcdTableW.time
    gcongr
  have hAt : GcdTableW.alloc bs.length (gcdDeg bs) ≤ GcdTableW.alloc bs.length (L + 1) := by
    unfold GcdTableW.alloc
    gcongr
  have hinv := bareissElimCols_inv (gcdTable_wellFormed bs) (colLimit := (gcdTable bs).numCols)
    le_rfl
  have hdims := hinv.dims
  have hTe : extractTime (bareissElimCols (gcdTable bs) (gcdTable bs).numCols).table.numCols ≤
      extractTime (2 * (L + 1)) := by
    unfold extractTime
    rw [hdims.2]
    omega
  unfold alloc at hfit ⊢
  unfold time
  have h1 : Fits w 1 := fits_one (by omega)
  have hf2m : Fits w (gcdDeg bs + gcdDeg bs) := hfit.of_le (by
    unfold GcdTableW.alloc at hAt
    have : gcdDeg bs + gcdDeg bs ≤ 2 * (L + 1) := by omega
    omega)
  unfold program
  wram_exec [hP, hfr]
  refine WP.name fun y₁ hy₁ => ?_
  have em₁ : y₁.mem = x.mem := by subst hy₁; rfl
  wram_call (GcdDegW.exec hw (y₁.comap (natBank (k := 22) (n := 132) (by norm_num)))
    (bs := bs) (F := F) (L := L)
    (by show y₁.regs gFrontier = F; subst hy₁; wram_simp [hfr])
    (by show IntListListAt w y₁.mem (y₁.regs gPbs) bs F; rw [em₁]; subst hy₁; wram_simp [hP]
        exact hbs)
    hL (hfit.of_le (by unfold GcdTableW.alloc at hAt; omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hm₂, hmem₂, -, -⟩, hout₂⟩
  replace hm₂ : y₂.regs gMres = gcdDeg bs := hm₂
  have g₂ : ∀ q : Fin 132, 22 ≤ q.val → y₂.regs q = y₁.regs q := fun q hq =>
    hout₂ q (natBank_ne _ hq)
  have k₂ : y₂.regs pbs = P ∧ y₂.regs frontier = F ∧ y₂.regs beta = radix w ∧
      y₂.regs half = w / 2 ∧ y₂.regs one = 1 ∧ y₂.regs zero = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g₂ _ (by decide)]; subst hy₁; wram_simp [hP, hfr, hbeta, hhalf])
  obtain ⟨k₂pbs, k₂fr, k₂beta, k₂half, k₂one, k₂zero⟩ := k₂
  have hm₂' : ∀ a < F, y₂.mem a = x.mem a := fun a ha => by rw [hmem₂ a ha, em₁]
  wram_exec [hm₂, k₂pbs, k₂fr]
  refine WP.name fun y₃ hy₃ => ?_
  have em₃ : y₃.mem = y₂.mem := by subst hy₃; rfl
  wram_call (GcdTableW.exec (y₃.comap (natBank (k := 29) (n := 132) (by norm_num)))
    (bs := bs) (F := F)
    (by show y₃.regs cFrontier = F; subst hy₃; wram_simp [k₂fr])
    (by show IntListListAt w y₃.mem (y₃.regs cPbs) bs F; rw [em₃]; subst hy₃; wram_simp [k₂pbs]
        exact hbs.mono_mem hm₂')
    (by show y₃.regs cMm = gcdDeg bs; subst hy₃; wram_simp [hm₂])
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, htab₄, hfr₄, hmem₄, -, -⟩, hout₄⟩
  replace hres₄ : y₄.regs cRes = F + 2 := hres₄
  replace hfr₄ : y₄.regs cFrontier = F + GcdTableW.alloc bs.length (gcdDeg bs) := hfr₄
  replace htab₄ : IntTableAt w y₄.mem (F + 2) (gcdTable bs)
      (F + GcdTableW.alloc bs.length (gcdDeg bs)) := by
    rw [← hfr₄]
    exact htab₄
  have g₄ : ∀ q : Fin 132, 29 ≤ q.val → y₄.regs q = y₃.regs q := fun q hq =>
    hout₄ q (natBank_ne _ hq)
  have k₄ : y₄.regs mreg = gcdDeg bs ∧ y₄.regs beta = radix w ∧ y₄.regs half = w / 2 ∧
      y₄.regs pbs = P ∧ y₄.regs one = 1 ∧ y₄.regs zero = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g₄ _ (by decide)]; subst hy₃; wram_simp [hm₂, k₂beta, k₂half, k₂pbs, k₂one, k₂zero])
  obtain ⟨k₄m, k₄beta, k₄half, k₄pbs, k₄one, k₄zero⟩ := k₄
  have hm₄ : ∀ a < F, y₄.mem a = x.mem a := fun a ha => by rw [hmem₄ a ha, em₃, hm₂' a ha]
  wram_exec [hres₄, hfr₄, k₄m, k₄beta, k₄half]
  refine WP.name fun y₅ hy₅ => ?_
  have em₅ : y₅.mem = y₄.mem := by subst hy₅; rfl
  have hcall := BareissElimColsW.exec hw (y₅.comap (natBank (k := 111) (n := 132) (by norm_num)))
    (T := gcdTable bs) (colLimit := (gcdTable bs).numCols) (B := B)
    (f := F + GcdTableW.alloc bs.length (gcdDeg bs)) le_rfl hB
    (by show y₅.regs bBeta = radix w; subst hy₅; wram_simp [k₄beta])
    (by show y₅.regs bHalf = w / 2; subst hy₅; wram_simp [k₄half])
    (by show y₅.regs bFrontier = F + GcdTableW.alloc bs.length (gcdDeg bs); subst hy₅
        wram_simp [hfr₄])
    (by show y₅.regs bLim = (gcdTable bs).numCols; subst hy₅; wram_simp [k₄m]; rw [hTc]; omega)
    (by show IntTableAt w y₅.mem (y₅.regs bPtab) (gcdTable bs) _; rw [em₅]; subst hy₅
        wram_simp [hres₄]; exact htab₄)
    (by rw [hKa]; exact hfit.of_le (by omega))
  rw [hKa] at hcall
  wram_call hcall renamed (natBank_injective _) with y₆
    ⟨⟨hst₆, hF₆lo, hF₆hi, hmem₆, -, -, -, -⟩, hout₆⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, y₆.regs bRes = Q := ⟨_, rfl⟩
  obtain ⟨F₆, hF₆⟩ : ∃ F₆, y₆.regs bFrontier = F₆ := ⟨_, rfl⟩
  replace hst₆ : BareissStateAt w y₆.mem Q
      (bareissElimCols (gcdTable bs) (gcdTable bs).numCols) F₆ := by
    rw [← hQ, ← hF₆]
    exact hst₆
  replace hF₆lo : F + GcdTableW.alloc bs.length (gcdDeg bs) ≤ F₆ := hF₆ ▸ hF₆lo
  replace hF₆hi : F₆ ≤ F + GcdTableW.alloc bs.length (gcdDeg bs) +
      BareissElimColsW.alloc (gcdTable bs).numRows (gcdTable bs).numCols (gcdTable bs).numCols
        Ka := hF₆ ▸ hF₆hi
  have g₆ : ∀ q : Fin 132, 111 ≤ q.val → y₆.regs q = y₅.regs q := fun q hq =>
    hout₆ q (natBank_ne _ hq)
  have k₆ : y₆.regs one = 1 ∧ y₆.regs zero = 0 ∧ y₆.regs pbs = P ∧ y₆.regs beta = radix w ∧
      y₆.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [g₆ _ (by decide)]; subst hy₅; wram_simp [k₄one, k₄zero, k₄pbs, k₄beta, k₄half])
  obtain ⟨k₆one, k₆zero, k₆pbs, k₆beta, k₆half⟩ := k₆
  have hm₆ : ∀ a < F, y₆.mem a = x.mem a := fun a ha => by
    rw [hmem₆ a (by omega), em₅, hm₄ a ha]
  wram_exec [hQ, hF₆]
  refine WP.name fun y₇ hy₇ => ?_
  have em₇ : y₇.mem = y₆.mem := by subst hy₇; rfl
  have e₇ : y₇.regs st = Q ∧ y₇.regs frontier = F₆ ∧ y₇.regs one = 1 ∧ y₇.regs zero = 0 ∧
      y₇.regs pbs = P ∧ y₇.regs beta = radix w ∧ y₇.regs half = w / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (subst hy₇; wram_simp [hQ, hF₆, k₆one, k₆zero, k₆pbs, k₆beta, k₆half])
  have hcall₇ := extract_exec y₇ (by rw [em₇]; exact hst₆) e₇.1 e₇.2.1 e₇.2.2.1 e₇.2.2.2.1
    e₇.2.2.2.2.1 e₇.2.2.2.2.2.1 e₇.2.2.2.2.2.2 (hfit.of_le (by rw [hdims.2]; omega))
  wram_call hcall₇ with y₈ ⟨hres₈, hlist₈, hfr₈, hlen₈, hmem₈, hpbs₈, hbeta₈, hhalf₈⟩
  rw [hdims.2] at hlen₈
  refine ⟨by omega, by rw [hres₈, gcdRow_eq]; exact hlist₈, by omega, by omega,
    fun a ha => by rw [hmem₈ a (by omega), em₇, hm₆ a ha], hbeta₈, hhalf₈, hpbs₈⟩

/-- **The gcd row for a recorded call of (3.5).** The bounds `Factoring.CallBound` of an
elimination of a gcd matrix (`LLLCall.bareiss (gcdTable bs)`, `Factoring/Sizes.lean`) give the entry
bound `bareissEntryBound n λ` and the digit bound `bareissBits n λ` that `exec` needs. -/
theorem exec_of_callBound {w : ℕ} (hw : 2 ≤ w) (x : Data 132) {bs : List (List ℤ)}
    {F L n lam L' : ℕ} (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2)
    (hfr : x.regs frontier = F) (hbs : IntListListAt w x.mem (x.regs pbs) bs F)
    (hL : ∀ b ∈ bs, b.length ≤ L) (hcb : CallBound n lam L' (LLLCall.bareiss (gcdTable bs)))
    (hfit : Fits w (F + alloc bs.length L (bareissBits n lam))) :
    ∃ y, ExecWithin w program x y (time bs.length L (bareissBits n lam)) ∧
      IntListAt w y.mem (y.regs res) (gcdRow bs) (y.regs frontier) ∧
      F ≤ y.regs frontier ∧ y.regs frontier ≤ F + alloc bs.length L (bareissBits n lam) ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pbs = x.regs pbs :=
  exec hw x hbeta hhalf hfr hbs hL hcb.2.2.2.1 hcb.2.2.2.2.1 hfit

/-- `GcdRowW.exec` on renamed registers. -/
theorem exec_rename {r w : ℕ} (g : Fin 132 → Fin r) (hg : g.Injective) (hw : 2 ≤ w)
    (x : Data r) {bs : List (List ℤ)} {F L B K : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2)
    (hfr : x.regs (g frontier) = F) (hbs : IntListListAt w x.mem (x.regs (g pbs)) bs F)
    (hL : ∀ b ∈ bs, b.length ≤ L)
    (hB : ∀ (i : Fin (gcdTable bs).numRows) (j : Fin (gcdTable bs).numCols),
      |(gcdTable bs).toMatrix i j| ≤ (B : ℤ))
    (hK : Nat.log 2 (stageEntryBound (gcdTable bs).numRows (gcdTable bs).numCols B) + 1 ≤ K)
    (hfit : Fits w (F + alloc bs.length L K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time bs.length L K) ∧
      IntListAt w y.mem (y.regs (g res)) (gcdRow bs) (y.regs (g frontier)) ∧
      F ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ F + alloc bs.length L K ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pbs) = x.regs (g pbs) ∧ ∀ j, (∀ i, g i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hfr hbs hL hB hK hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hframe⟩

/-- `GcdRowW.time` is monotone. -/
theorem time_mono {t t' L L' K K' : ℕ} (ht : t ≤ t') (hL : L ≤ L') (hK : K ≤ K') :
    time t L K ≤ time t' L' K' := by
  unfold time GcdDegW.time GcdDegW.stepTime TrimZ.time GcdTableW.time extractTime
  have h1 := ResAbsW.bareissTime_mono (Nat.mul_le_mul ht (show L + 1 ≤ L' + 1 by omega))
    (show 2 * (L + 1) ≤ 2 * (L' + 1) by omega) (show 2 * (L + 1) ≤ 2 * (L' + 1) by omega) hK
  have h2 : t * (14 * L + 20 + 9 + 2) ≤ t' * (14 * L' + 20 + 9 + 2) :=
    Nat.mul_le_mul ht (by omega)
  have h3 : t * (L + 1) * (48 * (L + 1) + 12) ≤ t' * (L' + 1) * (48 * (L' + 1) + 12) :=
    Nat.mul_le_mul (Nat.mul_le_mul ht (by omega)) (by omega)
  omega

/-- `GcdRowW.alloc` is monotone. -/
theorem alloc_mono {t t' L L' K K' : ℕ} (ht : t ≤ t') (hL : L ≤ L') (hK : K ≤ K') :
    alloc t L K ≤ alloc t' L' K' := by
  unfold alloc GcdTableW.alloc
  have h1 := ResAbsW.bareissAlloc_mono (Nat.mul_le_mul ht (show L + 1 ≤ L' + 1 by omega))
    (show 2 * (L + 1) ≤ 2 * (L' + 1) by omega) (show 2 * (L + 1) ≤ 2 * (L' + 1) by omega) hK
  have h3 : t * (L + 1) * (2 * (L + 1)) ≤ t' * (L' + 1) * (2 * (L' + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul ht (by omega)) (by omega)
  omega

end GcdRowW

end ShortestVectorLIP.WordRAM
