import ShortestVectorLIP.WordRAM.IQS.DeltaW

/-!
# [IQS18] on the word RAM: the adjugate of the Bareiss minor, I (code, costs, simple loops)

The derived operations of the Bareiss finder (`IQS/LinAlgF.lean`) read the pseudo-inverse `M♯ = E_J adj(S) π_I` of
the nonsingular maximal minor `S = M[I, J]`, which Level F computes by the Leibniz formula. By the canonical-value lemma
CV3 (`adjugate_apply_eq_det_mul_ratSolve_minorTable`, `CanonLinAlg.lean`), column `k` of `adj S` is `δ = det S` times
the solution of `S x = e_k` returned by cslib-frontier's `ratSolve`. This module and `AdjW.lean` compute `adj S`
(the `MatAt` of the `A0DataAt` layout) that way on the word RAM: `AdjW` (155 registers). This module holds the
registers, the code, the costs and the loops without subroutine calls; `AdjW.lean` holds the solves and `exec`. No
numbered lemma of the paper is proved.

## The program

1. `init`, `subLoop` (`SubTableW`): the rational table `iqsMinorTable S` (`r × r`, `RatTableAt`) by pointer copies:
   entry `(a, c)` points to the rational of entry `(pivotRows[a], pivotCols[c])` of the table of `M`.
2. `consts`: the rationals `0` and `1`, and `r` cells `colTab` for the addresses of the columns.
3. `colLoop`, for every `k < r`: the unit vector `e_k` (`unitLoop`, pointers to `0` and `1`), `RatSolveW` on
   `(iqsMinorTable S, e_k)` (bank `0, …, 123`), a fresh column array, `δ x_j` for every `j < r` (`scaleLoop`, `RatMul`
   in the bank `0, …, 76`) into the column array, and its address into `colTab[k]`.
4. `gatherInit`, `gatherLoop`: the matrix `adj S` (`MatAt`), entry `(j, k)` pointing to `colTab[k][j]`.

Every write goes to a cell allocated after the last subroutine call whose output is still read (the solution of
`RatSolveW` may share data with older cells), or below all the data that are still read.

## Costs

For `m = card α`, `n = card β`, entries of height at most `2 ^ b`, `K = bareissBits n (n + 1) b` (the bit length of the
solutions, `ratSolve_entry_bounds`) and `X = deltaMakeBits m n b + 2 K` (the bits of `δ` and of a solution entry):

* `colTime m n b = 7 n + RatSolveW.time n n b K + n (RatMul.time X X + 15) + 22`;
* `time m n b = 26 n² + n (colTime m n b + 2) + 70`;
* `colAlloc m n b = RatSolveW.alloc n n b K + n RatMul.alloc X X + 2 n + 1`;
* `alloc m n b = 2 n² + n + 15 + n colAlloc m n b`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### Level-F facts -/

section Facts

variable {α β : Type} [FinEnum α] [FinEnum β]

/-- The entries of the Bareiss minor are entries of the table of `M`. -/
theorem bareissMinor_entry_eq (M : Matrix α β ℚ) (a c : Fin (MaxMinorFinder.bareissMinor M).size) :
    M ((MaxMinorFinder.bareissMinor M).rows a) ((MaxMinorFinder.bareissMinor M).cols c) =
      (MaxMinorFinder.bareissTable M).entry (MaxMinorFinder.bareissState M).pivotRows[a.val]
        ((MaxMinorFinder.bareissState M).pivotCols[c.val]'((MaxMinorFinder.bareissState_inv M).len_eq ▸ c.isLt)) :=
  (MaxMinorFinder.bareissTable_entry M (bareiss_pivotRow_lt M a.isLt)
    ((MaxMinorFinder.bareissState_inv M).col_dim _ (List.getElem_mem _))).symm

/-- A pivot column is a column of the table. -/
theorem bareiss_pivotCol_lt (M : Matrix α β ℚ) {c : ℕ} (hc : c < (MaxMinorFinder.bareissState M).pivotCols.length) :
    (MaxMinorFinder.bareissState M).pivotCols[c] < FinEnum.card β :=
  (MaxMinorFinder.bareissState_inv M).col_dim _ (List.getElem_mem _)

/-- The number of pivot columns is the number of pivots. -/
theorem bareiss_pivotCols_length (M : Matrix α β ℚ) :
    (MaxMinorFinder.bareissState M).pivotCols.length = (MaxMinorFinder.bareissState M).pivotRows.length :=
  (MaxMinorFinder.bareissState_inv M).len_eq.symm

end Facts

/-- The rational `1` in five cells at `p`: pointers to the integer `1` (sign `0` at `p + 2`, block of `1` at `p + 3`)
and to the block of `1` at `p + 3`. -/
theorem iqs_ratAt_one {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p f : ℕ} (h₀ : m p = p + 2)
    (h₁ : m (p + 1) = p + 3) (h₂ : m (p + 2) = 0) (h₃ : m (p + 3) = 1) (h₄ : m (p + 4) = 1)
    (hf : p + 5 ≤ f) : RatAt w m p 1 f := by
  have hb : Holds w m (p + 3) 1 :=
    NatAddBit.holds_one hw h₃ (by rw [show p + 3 + 1 = p + 4 by omega]; exact h₄)
  have he : blockEnd w (p + 3) 1 ≤ f := by
    unfold blockEnd
    rw [NatAddBit.digitLen_one hw]
    omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [h₀, Rat.num_one]
    refine ⟨by rw [h₂]; rfl, ?_⟩
    rw [show (1 : ℤ).natAbs = 1 from rfl, show p + 2 + 1 = p + 3 by omega]
    exact ⟨hb, he⟩
  · rw [h₁, Rat.den_one]
    exact ⟨hb, he⟩

namespace AdjW

/-! ### Registers and program -/

/-- The matrix of `RatSolveW` (bank register `RatSolveW.pa`). -/
abbrev rsPa : Fin 155 := 111
/-- The right-hand side of `RatSolveW` (bank register `RatSolveW.pb`). -/
abbrev rsPb : Fin 155 := 112
/-- The radix of `RatSolveW` (bank register `RatSolveW.beta`). -/
abbrev rsBeta : Fin 155 := 113
/-- The half width of `RatSolveW` (bank register `RatSolveW.half`). -/
abbrev rsHalf : Fin 155 := 114
/-- The frontier of `RatSolveW` (bank register `RatSolveW.frontier`). -/
abbrev rsFrontier : Fin 155 := 115
/-- The solution of `RatSolveW` (bank register `RatSolveW.res`). -/
abbrev rsRes : Fin 155 := 116
/-- The first factor of `RatMul` (bank register `RatArith.pa`). -/
abbrev mlPa : Fin 155 := 57
/-- The second factor of `RatMul` (bank register `RatArith.pb`). -/
abbrev mlPb : Fin 155 := 58
/-- The radix of `RatMul` (bank register `RatArith.beta`). -/
abbrev mlBeta : Fin 155 := 59
/-- The half width of `RatMul` (bank register `RatArith.half`). -/
abbrev mlHalf : Fin 155 := 60
/-- The frontier of `RatMul` (bank register `RatArith.frontier`). -/
abbrev mlFrontier : Fin 155 := 61
/-- The product of `RatMul` (bank register `RatArith.res`). -/
abbrev mlRes : Fin 155 := 62
/-- Input: the address of the matrix `M` (`FMatAt`; preserved). -/
abbrev pm : Fin 155 := 124
/-- Input: the address of the final state `bareissState M` (`BareissStateAt`; preserved). -/
abbrev pst : Fin 155 := 125
/-- Input: the address of `δ` (`RatAt`; preserved). -/
abbrev pdelta : Fin 155 := 126
/-- The radix (preserved). -/
abbrev beta : Fin 155 := 127
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 155 := 128
/-- The frontier. -/
abbrev frontier : Fin 155 := 129
/-- Output: the address of `adj S` (`MatAt`). -/
abbrev res : Fin 155 := 130
/-- Constant one. -/
abbrev one : Fin 155 := 131
/-- Constant two. -/
abbrev two : Fin 155 := 132
/-- Constant zero. -/
abbrev zero : Fin 155 := 133
/-- The number `r` of pivots. -/
abbrev kk : Fin 155 := 134
/-- The number `n` of columns of `M`. -/
abbrev nc : Fin 155 := 135
/-- The address of the word array of the pivot rows. -/
abbrev prow : Fin 155 := 136
/-- The address of the word array of the pivot columns. -/
abbrev pcol : Fin 155 := 137
/-- The address `pm + 2` of the entry pointers of `M`. -/
abbrev src : Fin 155 := 138
/-- `r²`. -/
abbrev rsq : Fin 155 := 139
/-- The address of the table of `S`. -/
abbrev stab : Fin 155 := 140
/-- The address of the rational `0`. -/
abbrev zp : Fin 155 := 141
/-- The address of the rational `1`. -/
abbrev op : Fin 155 := 142
/-- The address of the table of the column arrays. -/
abbrev ctab : Fin 155 := 143
/-- The column index `k`. -/
abbrev kc : Fin 155 := 144
/-- The row index `j`. -/
abbrev jr : Fin 155 := 145
/-- The address of the unit vector `e_k`. -/
abbrev ev : Fin 155 := 146
/-- The address of a pointer array being written. -/
abbrev cell : Fin 155 := 147
/-- The address of the solution of `S x = e_k`. -/
abbrev xs : Fin 155 := 148
/-- The address of the column array of column `k`. -/
abbrev ca : Fin 155 := 149
/-- Address scratch. -/
abbrev addr : Fin 155 := 150
/-- Scratch. -/
abbrev tmp : Fin 155 := 151
/-- The entry index `e` of an `r × r` table. -/
abbrev ix : Fin 155 := 152
/-- Row scratch. -/
abbrev ra : Fin 155 := 153
/-- Column scratch. -/
abbrev cb : Fin 155 := 154

/-- Read `r`, the pivot arrays and `n`, and write the header of the table of `S` at the frontier. -/
def init : Code .standard 155 := ram[
  one ← #1; two ← #2; zero ← #0;
  addr ← pst + two; kk ← *addr; addr ← addr + one; prow ← *addr; addr ← addr + one; pcol ← *addr;
  addr ← pm + one; nc ← *addr; src ← pm + two; rsq ← kk * kk;
  stab ← frontier; *stab ← kk; addr ← stab + one; *addr ← kk; cell ← stab + two; frontier ← cell + rsq;
  ix ← #0 ]

/-- Entry `e` of the table of `S`: the pointer of entry `(pivotRows[e / r], pivotCols[e % r])` of `M`. -/
def subBody : Code .standard 155 := ram[
  ra ← ix / kk; cb ← ix % kk;
  addr ← prow + ra; ra ← *addr; addr ← pcol + cb; cb ← *addr;
  ra ← ra * nc; ra ← ra + cb; addr ← src + ra; ra ← *addr;
  addr ← cell + ix; *addr ← ra; ix ← ix + one ]

/-- The loop over the entries of the table of `S`. -/
def subLoop : Code .standard 155 := .loop (.lt ix rsq) subBody

/-- The rationals `0` at `zp` (`[zp + 2, zp + 4, 0, 0, 1, 1]`) and `1` at `op = zp + 6`
(`[op + 2, op + 3, 0, 1, 1]`), then `r` cells for the column table. -/
def consts : Code .standard 155 := ram[
  zp ← frontier; tmp ← zp + two; *zp ← tmp; ra ← tmp + two; tmp ← zp + one; *tmp ← ra;
  tmp ← zp + two; *tmp ← zero; tmp ← tmp + one; *tmp ← zero; tmp ← tmp + one; *tmp ← one;
  tmp ← tmp + one; *tmp ← one;
  op ← tmp + one; tmp ← op + two; *op ← tmp; tmp ← tmp + one; ra ← op + one; *ra ← tmp;
  tmp ← op + two; *tmp ← zero; tmp ← tmp + one; *tmp ← one; tmp ← tmp + one; *tmp ← one;
  frontier ← tmp + one;
  ctab ← frontier; frontier ← ctab + kk; kc ← #0 ]

/-- Entry `j` of the unit vector `e_k`: the pointer to `1` if `j = k`, to `0` otherwise. -/
def unitBody : Code .standard 155 := ram[
  addr ← cell + jr;
  if jr = kc then [ *addr ← op ] else [ *addr ← zp ];
  jr ← jr + one ]

/-- The loop over the entries of `e_k`. -/
def unitLoop : Code .standard 155 := .loop (.lt jr kk) unitBody

/-- Entry `j` of column `k`: `δ x_j` (`RatMul`), into the column array. -/
def scaleBody : Code .standard 155 := ram[
  addr ← xs + one; addr ← addr + jr; tmp ← *addr;
  mlPa ← pdelta; mlPb ← tmp; mlBeta ← beta; mlHalf ← half; mlFrontier ← frontier;
  ⟪RatMul.program.rename (natBank (by norm_num))⟫;
  tmp ← mlRes; frontier ← mlFrontier;
  addr ← ca + jr; *addr ← tmp; jr ← jr + one ]

/-- The loop over the entries of column `k`. -/
def scaleLoop : Code .standard 155 := .loop (.lt jr kk) scaleBody

/-- Column `k` of `adj S`: `e_k`, the solution of `S x = e_k` (`RatSolveW`), a fresh column array, `δ x`, and the
address of the column array into `colTab[k]`. -/
def colBody : Code .standard 155 := ram[
  ev ← frontier; *ev ← kk; cell ← ev + one; frontier ← cell + kk;
  jr ← #0; ⟪unitLoop⟫;
  rsPa ← stab; rsPb ← ev; rsBeta ← beta; rsHalf ← half; rsFrontier ← frontier;
  ⟪RatSolveW.program.rename (natBank (by norm_num))⟫;
  xs ← rsRes; frontier ← rsFrontier;
  ca ← frontier; frontier ← ca + kk;
  jr ← #0; ⟪scaleLoop⟫;
  addr ← ctab + kc; *addr ← ca; kc ← kc + one ]

/-- The loop over the columns. -/
def colLoop : Code .standard 155 := .loop (.lt kc kk) colBody

/-- The header of `adj S` at the frontier. -/
def gatherInit : Code .standard 155 := ram[
  res ← frontier; *res ← kk; addr ← res + one; *addr ← kk; cell ← res + two; frontier ← cell + rsq;
  ix ← #0 ]

/-- Entry `e = j r + k` of `adj S`: the pointer `colTab[k][j]`. -/
def gatherBody : Code .standard 155 := ram[
  ra ← ix / kk; cb ← ix % kk;
  addr ← ctab + cb; tmp ← *addr; addr ← tmp + ra; tmp ← *addr;
  addr ← cell + ix; *addr ← tmp; ix ← ix + one ]

/-- The loop over the entries of `adj S`. -/
def gatherLoop : Code .standard 155 := .loop (.lt ix rsq) gatherBody

/-- The table of `S` and the constants. -/
def head : Code .standard 155 := ram[ ⟪init⟫; ⟪subLoop⟫; ⟪consts⟫ ]

/-- The gathering of the columns into `adj S`. -/
def tail : Code .standard 155 := ram[ ⟪gatherInit⟫; ⟪gatherLoop⟫ ]

/-- **The adjugate of the Bareiss minor** (CV3): the table of `S`, the columns `δ S⁻¹ e_k`, and their gathering into a
matrix. -/
def program : Code .standard 155 := ram[ ⟪head⟫; ⟪colLoop⟫; ⟪tail⟫ ]

/-! ### Costs -/

/-- The bit length bound `bareissBits n (n + 1) b` of the entries of the solutions. -/
def solveBits (n b : ℕ) : ℕ := bareissBits n (n + 1) b

/-- The bound on `ratBits δ + ratBits x_j` (and on the digit counts). -/
def mulBits (m n b : ℕ) : ℕ := deltaMakeBits m n b + 2 * solveBits n b

/-- The instruction bound of one column. -/
def colTime (m n b : ℕ) : ℕ :=
  7 * n + RatSolveW.time n n b (solveBits n b) + n * (RatMul.time (mulBits m n b) (mulBits m n b) + 15) + 22

/-- The instruction bound. -/
def time (m n b : ℕ) : ℕ := 26 * (n * n) + n * (colTime m n b + 2) + 70

/-- The cells allocated by one column. -/
def colAlloc (m n b : ℕ) : ℕ :=
  RatSolveW.alloc n n b (solveBits n b) + n * RatMul.alloc (mulBits m n b) (mulBits m n b) + 2 * n + 1

/-- The cells allocated at the frontier. -/
def alloc (m n b : ℕ) : ℕ := 2 * (n * n) + n + 15 + n * colAlloc m n b

/-- `RatSolveW.time` is monotone. -/
theorem ratSolveTime_mono {m m' n n' b b' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') (hK : K ≤ K') :
    RatSolveW.time m n b K ≤ RatSolveW.time m' n' b' K' := by
  unfold RatSolveW.time AugmentW.time ClearDenomsW.time ClearDenomsW.prodTime ClearDenomsW.entryTime
    ClearDenomsW.size BareissElimColsW.time BareissStepW.time BareissEntry.time RatSolveTail.time
    RatSolveTail.colTime RatSolveTail.pivotTime RatMake.time
  gcongr

/-- `RatSolveW.alloc` is monotone. -/
theorem ratSolveAlloc_mono {m m' n n' b b' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') (hK : K ≤ K') :
    RatSolveW.alloc m n b K ≤ RatSolveW.alloc m' n' b' K' := by
  unfold RatSolveW.alloc AugmentW.alloc ClearDenomsW.alloc ClearDenomsW.rowAlloc ClearDenomsW.prodAlloc
    ClearDenomsW.entryAlloc ClearDenomsW.size BareissElimColsW.alloc BareissStepW.alloc BareissEntry.alloc
    RatSolveTail.alloc RatSolveTail.colAlloc RatMake.alloc
  gcongr

/-- `RatMul.time` is monotone. -/
theorem ratMulTime_mono {a a' c c' : ℕ} (ha : a ≤ a') (hc : c ≤ c') : RatMul.time a c ≤ RatMul.time a' c' := by
  unfold RatMul.time; gcongr

/-- `RatMul.alloc` is monotone. -/
theorem ratMulAlloc_mono {a a' c c' : ℕ} (ha : a ≤ a') (hc : c ≤ c') :
    RatMul.alloc a c ≤ RatMul.alloc a' c' := by
  unfold RatMul.alloc; gcongr

/-- `solveBits` is monotone. -/
theorem solveBits_mono {n n' b b' : ℕ} (hn : n ≤ n') (hb : b ≤ b') : solveBits n b ≤ solveBits n' b' :=
  FinderW.bits_mono hn (by omega) hb

/-- `mulBits` is monotone. -/
theorem mulBits_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    mulBits m n b ≤ mulBits m' n' b' := by
  unfold mulBits
  have := DeltaW.makeBits_mono hm hn hb
  have := solveBits_mono hn hb
  omega

/-- `colTime` is monotone. -/
theorem colTime_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    colTime m n b ≤ colTime m' n' b' := by
  unfold colTime
  have h₁ := ratSolveTime_mono hn hn hb (solveBits_mono hn hb)
  have h₂ := ratMulTime_mono (mulBits_mono hm hn hb) (mulBits_mono hm hn hb)
  have h₃ : n * (RatMul.time (mulBits m n b) (mulBits m n b) + 15) ≤
      n' * (RatMul.time (mulBits m' n' b') (mulBits m' n' b') + 15) := Nat.mul_le_mul hn (by omega)
  omega

/-- `time` is monotone. -/
theorem time_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    time m n b ≤ time m' n' b' := by
  unfold time
  have h₁ := colTime_mono hm hn hb
  have h₂ : n * n ≤ n' * n' := Nat.mul_le_mul hn hn
  have h₃ : n * (colTime m n b + 2) ≤ n' * (colTime m' n' b' + 2) := Nat.mul_le_mul hn (by omega)
  omega

/-- `colAlloc` is monotone. -/
theorem colAlloc_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    colAlloc m n b ≤ colAlloc m' n' b' := by
  unfold colAlloc
  have h₁ := ratSolveAlloc_mono hn hn hb (solveBits_mono hn hb)
  have h₂ := ratMulAlloc_mono (mulBits_mono hm hn hb) (mulBits_mono hm hn hb)
  have h₃ : n * RatMul.alloc (mulBits m n b) (mulBits m n b) ≤ n' * RatMul.alloc (mulBits m' n' b') (mulBits m' n' b') :=
    Nat.mul_le_mul hn h₂
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    alloc m n b ≤ alloc m' n' b' := by
  unfold alloc
  have h₁ := colAlloc_mono hm hn hb
  have h₂ : n * n ≤ n' * n' := Nat.mul_le_mul hn hn
  have h₃ : n * colAlloc m n b ≤ n' * colAlloc m' n' b' := Nat.mul_le_mul hn h₁
  omega

/-! ### The table of `S` -/

/-- The registers written by `subBody` (and by `gatherBody`, with `tmp`). -/
def subRegs : List (Fin 155) := [ra, cb, addr, ix, tmp]

/-- The invariant of the loop over the entries of the table of `S` after `e` rounds, from the data `y₀` at its start:
the cell `C + e'` holds the pointer of entry `(rows[e' / r], cols[e' % r])` of the table of `M` at `pM`, for the word
arrays of rows at `P` and of columns at `Q`. -/
def SubInv (y₀ : Data 155) (C pM n r P Q : ℕ) (e : ℕ) (y : Data 155) : Prop :=
  (∀ q : Fin 155, q ∉ subRegs → y.regs q = y₀.regs q) ∧ (∀ a < C, y.mem a = y₀.mem a) ∧
    ∀ e' < e, y.mem (C + e') = y₀.mem (pM + 2 + (y₀.mem (P + e' / r) * n + y₀.mem (Q + e' % r)))

/-- **One entry of the table of `S`.** -/
theorem sub_step {w : ℕ} (y₀ : Data 155) {C pM m n r P Q : ℕ} (hkk : y₀.regs kk = r) (hnc : y₀.regs nc = n)
    (hprow : y₀.regs prow = P) (hpcol : y₀.regs pcol = Q) (hsrc : y₀.regs src = pM + 2)
    (hcell : y₀.regs cell = C) (hone : y₀.regs one = 1) (hP : P + r ≤ C) (hQ : Q + r ≤ C)
    (hpM : pM + 2 + m * n ≤ C) (hrow : ∀ a < r, y₀.mem (P + a) < m) (hcol : ∀ c < r, y₀.mem (Q + c) < n)
    (hfit : Fits w (C + r * r)) (y : Data 155) (hy : SubInv y₀ C pM n r P Q (y.regs ix) y)
    (hlt : y.regs ix < r * r) :
    ∃ z, ExecWithin w subBody y z 13 ∧ SubInv y₀ C pM n r P Q (y.regs ix + 1) z ∧
      z.regs ix = y.regs ix + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ix = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hmem, hcells⟩ := hy
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0, Nat.mul_zero] at hlt; omega
    · exact h0
  have hdiv : e / r < r := (Nat.div_lt_iff_lt_mul hrpos).2 hlt
  have hmod : e % r < r := Nat.mod_lt e hrpos
  have r_kk : y.regs kk = r := by rw [hregs kk (by decide), hkk]
  have r_nc : y.regs nc = n := by rw [hregs nc (by decide), hnc]
  have r_prow : y.regs prow = P := by rw [hregs prow (by decide), hprow]
  have r_pcol : y.regs pcol = Q := by rw [hregs pcol (by decide), hpcol]
  have r_src : y.regs src = pM + 2 := by rw [hregs src (by decide), hsrc]
  have r_cell : y.regs cell = C := by rw [hregs cell (by decide), hcell]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide), hone]
  obtain ⟨i, hi⟩ : ∃ i, y₀.mem (P + e / r) = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, y₀.mem (Q + e % r) = j := ⟨_, rfl⟩
  have him : i < m := hi ▸ hrow _ hdiv
  have hjn : j < n := hj ▸ hcol _ hmod
  have hidx : i * n + j < m * n := idx_lt him hjn
  have hrd₁ : y.mem (P + e / r) = i := by rw [hmem _ (by omega), hi]
  have hrd₂ : y.mem (Q + e % r) = j := by rw [hmem _ (by omega), hj]
  obtain ⟨v, hv⟩ : ∃ v, y₀.mem (pM + 2 + (i * n + j)) = v := ⟨_, rfl⟩
  have hrd₃ : y.mem (pM + 2 + (i * n + j)) = v := by rw [hmem _ (by omega), hv]
  have hdle : e / r ≤ e := Nat.div_le_self e r
  have hmle : e % r ≤ e := Nat.mod_le e r
  have hin : i * n ≤ m * n := Nat.mul_le_mul_right _ him.le
  have hf₁ : Fits w (e / r) := hfit.of_le (by omega)
  have hf₂ : Fits w (e % r) := hfit.of_le (by omega)
  have hf₃ : Fits w (P + e / r) := hfit.of_le (by omega)
  have hf₄ : Fits w (Q + e % r) := hfit.of_le (by omega)
  have hf₅ : Fits w (i * n) := hfit.of_le (by omega)
  have hf₆ : Fits w (i * n + j) := hfit.of_le (by omega)
  have hf₇ : Fits w (pM + 2 + (i * n + j)) := hfit.of_le (by omega)
  have hf₈ : Fits w (C + e) := hfit.of_le (by omega)
  have hf₉ : Fits w (e + 1) := hfit.of_le (by omega)
  have hregs' : ∀ q : Fin 155, q ∉ subRegs → q ≠ ra ∧ q ≠ cb ∧ q ≠ addr ∧ q ≠ ix ∧ q ≠ tmp := by
    intro q hq
    simp only [subRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact hq
  unfold subBody
  wram_exec [he, r_kk, r_nc, r_prow, r_pcol, r_src, r_cell, r_one, hrd₁, hrd₂, hrd₃]
  refine ⟨⟨fun q hq => ?_, fun a ha => ?_, fun e' he' => ?_⟩, by wram_simp⟩
  · obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hregs' q hq
    wram_simp
    exact hregs q hq
  · wram_simp
    exact hmem a ha
  · rcases Nat.lt_succ_iff_lt_or_eq.mp he' with he'' | rfl
    · wram_simp
      exact hcells e' he''
    · wram_simp
      rw [hi, hj, hv]

/-! ### The unit vectors -/

/-- The registers written by `unitBody`. -/
def unitRegs : List (Fin 155) := [addr, jr]

/-- The invariant of the loop over the entries of `e_k` after `j` rounds: the cell `C + j'` holds `O` if `j' = k` and
`Z` otherwise. -/
def UnitInv (y₀ : Data 155) (C k O Z : ℕ) (j : ℕ) (y : Data 155) : Prop :=
  (∀ q : Fin 155, q ∉ unitRegs → y.regs q = y₀.regs q) ∧ (∀ a < C, y.mem a = y₀.mem a) ∧
    ∀ j' < j, y.mem (C + j') = if j' = k then O else Z

/-- **One entry of `e_k`.** -/
theorem unit_step {w : ℕ} (y₀ : Data 155) {C k O Z r : ℕ} (hcell : y₀.regs cell = C) (hkc : y₀.regs kc = k)
    (hop : y₀.regs op = O) (hzp : y₀.regs zp = Z) (hone : y₀.regs one = 1) (hfit : Fits w (C + r))
    (y : Data 155) (hy : UnitInv y₀ C k O Z (y.regs jr) y) (hlt : y.regs jr < r) :
    ∃ z, ExecWithin w unitBody y z 5 ∧ UnitInv y₀ C k O Z (y.regs jr + 1) z ∧ z.regs jr = y.regs jr + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs jr = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hmem, hcells⟩ := hy
  have r_cell : y.regs cell = C := by rw [hregs cell (by decide), hcell]
  have r_kc : y.regs kc = k := by rw [hregs kc (by decide), hkc]
  have r_op : y.regs op = O := by rw [hregs op (by decide), hop]
  have r_zp : y.regs zp = Z := by rw [hregs zp (by decide), hzp]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide), hone]
  have hf₁ : Fits w (C + j) := hfit.of_le (by omega)
  have hf₂ : Fits w (j + 1) := hfit.of_le (by omega)
  have hregs' : ∀ q : Fin 155, q ∉ unitRegs → q ≠ addr ∧ q ≠ jr := by
    intro q hq
    simp only [unitRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact hq
  unfold unitBody
  by_cases hd : j = k
  · subst hd
    wram_exec [hj, r_cell, r_kc, r_op, r_zp, r_one]
    refine ⟨⟨fun q hq => ?_, fun a ha => ?_, fun j' hj' => ?_⟩, by wram_simp⟩
    · obtain ⟨n₁, n₂⟩ := hregs' q hq
      wram_simp
      exact hregs q hq
    · wram_simp
      exact hmem a ha
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj'' | rfl
      · wram_simp
        exact hcells j' hj''
      · wram_simp
  · wram_exec [hj, r_cell, r_kc, r_op, r_zp, r_one, hd]
    refine ⟨⟨fun q hq => ?_, fun a ha => ?_, fun j' hj' => ?_⟩, by wram_simp⟩
    · obtain ⟨n₁, n₂⟩ := hregs' q hq
      wram_simp
      exact hregs q hq
    · wram_simp
      exact hmem a ha
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj'' | rfl
      · wram_simp
        exact hcells j' hj''
      · wram_simp
        rw [ite_eq_right hd]

/-! ### The gathering -/

/-- The invariant of the loop over the entries of `adj S` after `e` rounds: the cell `C + e'` holds `T[e' % r][e' / r]`
for the column table at `T`. -/
def GatherInv (y₀ : Data 155) (C T r : ℕ) (e : ℕ) (y : Data 155) : Prop :=
  (∀ q : Fin 155, q ∉ subRegs → y.regs q = y₀.regs q) ∧ (∀ a < C, y.mem a = y₀.mem a) ∧
    ∀ e' < e, y.mem (C + e') = y₀.mem (y₀.mem (T + e' % r) + e' / r)

/-- **One entry of `adj S`.** -/
theorem gather_step {w : ℕ} (y₀ : Data 155) {C T r : ℕ} (hkk : y₀.regs kk = r) (hctab : y₀.regs ctab = T)
    (hcell : y₀.regs cell = C) (hone : y₀.regs one = 1) (hT : T + r ≤ C)
    (hcol : ∀ c < r, y₀.mem (T + c) + r ≤ C) (hfit : Fits w (C + r * r)) (y : Data 155)
    (hy : GatherInv y₀ C T r (y.regs ix) y) (hlt : y.regs ix < r * r) :
    ∃ z, ExecWithin w gatherBody y z 9 ∧ GatherInv y₀ C T r (y.regs ix + 1) z ∧
      z.regs ix = y.regs ix + 1 := by
  obtain ⟨e, he⟩ : ∃ e, y.regs ix = e := ⟨_, rfl⟩
  rw [he] at hy hlt ⊢
  obtain ⟨hregs, hmem, hcells⟩ := hy
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0, Nat.mul_zero] at hlt; omega
    · exact h0
  have hdiv : e / r < r := (Nat.div_lt_iff_lt_mul hrpos).2 hlt
  have hmod : e % r < r := Nat.mod_lt e hrpos
  have r_kk : y.regs kk = r := by rw [hregs kk (by decide), hkk]
  have r_ctab : y.regs ctab = T := by rw [hregs ctab (by decide), hctab]
  have r_cell : y.regs cell = C := by rw [hregs cell (by decide), hcell]
  have r_one : y.regs one = 1 := by rw [hregs one (by decide), hone]
  obtain ⟨A, hA⟩ : ∃ A, y₀.mem (T + e % r) = A := ⟨_, rfl⟩
  have hAC : A + r ≤ C := hA ▸ hcol _ hmod
  obtain ⟨v, hv⟩ : ∃ v, y₀.mem (A + e / r) = v := ⟨_, rfl⟩
  have hrd₁ : y.mem (T + e % r) = A := by rw [hmem _ (by omega), hA]
  have hrd₂ : y.mem (A + e / r) = v := by rw [hmem _ (by omega), hv]
  have hdle : e / r ≤ e := Nat.div_le_self e r
  have hmle : e % r ≤ e := Nat.mod_le e r
  have hf₁ : Fits w (e / r) := hfit.of_le (by omega)
  have hf₂ : Fits w (e % r) := hfit.of_le (by omega)
  have hf₃ : Fits w (T + e % r) := hfit.of_le (by omega)
  have hf₄ : Fits w (A + e / r) := hfit.of_le (by omega)
  have hf₅ : Fits w (C + e) := hfit.of_le (by omega)
  have hf₆ : Fits w (e + 1) := hfit.of_le (by omega)
  have hregs' : ∀ q : Fin 155, q ∉ subRegs → q ≠ ra ∧ q ≠ cb ∧ q ≠ addr ∧ q ≠ ix ∧ q ≠ tmp := by
    intro q hq
    simp only [subRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact hq
  unfold gatherBody
  wram_exec [he, r_kk, r_ctab, r_cell, r_one, hrd₁, hrd₂]
  refine ⟨⟨fun q hq => ?_, fun a ha => ?_, fun e' he' => ?_⟩, by wram_simp⟩
  · obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hregs' q hq
    wram_simp
    exact hregs q hq
  · wram_simp
    exact hmem a ha
  · rcases Nat.lt_succ_iff_lt_or_eq.mp he' with he'' | rfl
    · wram_simp
      exact hcells e' he''
    · wram_simp
      rw [hA, hv]

end AdjW

end ShortestVectorLIP.WordRAM.IqsW
