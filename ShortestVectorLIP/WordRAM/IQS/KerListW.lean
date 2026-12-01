import ShortestVectorLIP.WordRAM.IQS.PreCols
import ShortestVectorLIP.WordRAM.LinAlg.Proj

/-!
# [IQS18] on the word RAM: the kernel list of the Bareiss finder

The rank increment of [IQS18] Thm. 5.1 ([IQS17] Algorithm 2) spans the kernel of a matrix `A₀` by the list
`MaxMinorFinder.bareiss.kerList A₀` (`ShrunkSubspace/IQS/LinAlgF.lean`): the columns of `δ 1 − M♯ M` for the maximal minor
`S = M[I, J]` of the Bareiss finder, `δ = det S` and `M♯ = E_J adj(S) π_I` ([IKQS15] p. 9). By CV4
(`kerList_eq`, `WordRAM/IQS/CanonLinAlg.lean`) the `j`-th vector is `δ eⱼ − E_J (adj S M[I, j])`, which this module
computes on the word RAM from the final Bareiss state, `δ` and `adj S` (the data `A0DataAt` of the rank increment). It
proves no numbered lemma of the paper.

## The program (`KerListW`, 128 registers)

The setup reads `n = card β` from the header of `M`, the number `r` of pivots and the pivot arrays from the state,
writes the rational `0` (`RatVec.ratAt_zero`), the column positions of the pivot columns (`ColPosW`) and the header of
the result list. Then for every column `t < n`, in the enumeration order of `β`:

1. `UnitW`: the vector `δ eₜ` (the pointers of `δ` and `0`);
2. `GatherW`: the column `u = M[I, t]` (the pointers of `M` in the pivot rows, column `t`; stride `n`);
3. `MatVec`: `v = adj S *ᵥ u`;
4. `PlaceW`: `E_J v`;
5. `VecSubW`: `δ eₜ − E_J v`, whose address goes into the slot `t` of the list.

Zero vectors (at the pivot columns) are kept, so the list has `card β` vectors, as `kerList`.

## Costs

For `n = card β` and every input number (`M`, `δ`, `adj S`) of at most `K` bits, the entries of `v` have at most
`4 K n + 3` bits (`RatVec.sizes_dotPrefix`), so every entry of the two vectors of step 5 has at most
`bits2 n K = 4 (K + 1) (n + 1)` bits and digits. One column costs `bodyTime n K` instructions and `bodyAlloc n K` cells,
and the program `time m n K = n (bodyTime n K + 2) + ColPosW.time n n + 60` instructions and
`alloc m n K = 2 n + 8 + n bodyAlloc n K` cells.

## Main results

* `KerListW.exec`, `KerListW.exec_rename`: the kernel list `MaxMinorFinder.bareiss.kerList M` (`FVecListAt`).
* `KerListW.kerList_get_comp`: the vectors of the list in the form computed by the program.
* `KerListW.vecAt_update_below`: a vector whose cells all lie above an address survives a write there.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

/-! ### Sizes of matrix-vector products -/

/-- **Sizes of a matrix-vector product**: if the entries of `A` and `u` have at most `K` bits, the entries of `A u`
have at most `4 K c + 3` bits and `(4 K + 1) c + 2` digits, for `c` columns. -/
theorem iqs_sizes_mulVec {w : ℕ} (hw : 2 ≤ w) {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℚ) (u : Fin c → ℚ) {K : ℕ}
    (hA : ∀ i j, ratBits (A i j) ≤ K) (hu : ∀ j, ratBits (u j) ≤ K) (i : Fin r) :
    ratBits ((A *ᵥ u) i) ≤ 4 * K * c + 3 ∧ ratDigits w ((A *ᵥ u) i) ≤ (4 * K + 1) * c + 2 := by
  have e : (A *ᵥ u) i = RatVec.dotPrefix (A i) u c := by
    rw [RatVec.dotPrefix_full]; rfl
  rw [e]
  exact RatVec.sizes_dotPrefix hw le_rfl (hA i) (fun j => (iqs_ratDigits_le_ratBits hw _).trans (hA i j))
    hu (fun j => (iqs_ratDigits_le_ratBits hw _).trans (hu j))

/-! ### Vectors above an address -/

/-- A vector at `p` whose cells all lie at or above `p`: the length cell and the pointer cells, and every entry at or
above `p + k + 1` with its two pointers above it (the output convention of `VecSubW`, `MatVec`, `LinComb`). -/
def VecAbove (w : ℕ) (m : ℕ → ℕ) (p : ℕ) {k : ℕ} (v : Fin k → ℚ) (F : ℕ) : Prop :=
  VecAt w m p v F ∧ ∀ i : Fin k, p + k + 1 ≤ m (p + 1 + i) ∧ m (p + 1 + i) + 2 ≤ m (m (p + 1 + i)) ∧
    m (p + 1 + i) + 2 ≤ m (m (p + 1 + i) + 1)

/-- **A vector above `a` survives a write at `a`.** -/
theorem VecAbove.update_below {w : ℕ} {m : ℕ → ℕ} {p k F a val : ℕ} {v : Fin k → ℚ} (h : VecAbove w m p v F)
    (ha : a < p) : VecAbove w (Function.update m a val) p v F := by
  obtain ⟨hv, habove⟩ := h
  have e₁ : ∀ i : Fin k, Function.update m a val (p + 1 + i) = m (p + 1 + i) := fun i =>
    Function.update_of_ne (by omega) _ _
  refine ⟨⟨hv.1, by rw [Function.update_of_ne (by omega)]; exact hv.2.1, fun i => ?_⟩, fun i => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := habove i
    rw [e₁ i]
    exact RatVec.ratAt_update_of_lt (hv.2.2 i) (by omega) (by omega) (by omega)
  · obtain ⟨h₁, h₂, h₃⟩ := habove i
    rw [e₁ i, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ⟨h₁, h₂, h₃⟩

/-- **Frame**: a vector above stays valid when memory below its bound is unchanged. -/
theorem VecAbove.mono_mem {w : ℕ} {m m' : ℕ → ℕ} {p k F : ℕ} {v : Fin k → ℚ} (h : VecAbove w m p v F)
    (hm : ∀ a < F, m' a = m a) : VecAbove w m' p v F := by
  obtain ⟨hv, habove⟩ := h
  refine ⟨hv.mono_mem hm, fun i => ?_⟩
  have hi := i.2
  have hp : p + 1 + i < F := by have := hv.1; omega
  have hr := (hv.2.2 i).1
  rw [hm _ hp, hm _ (by omega), hm _ hr]
  exact habove i

/-- Raising the bound keeps a vector above valid. -/
theorem VecAbove.mono {w : ℕ} {m : ℕ → ℕ} {p k F F' : ℕ} {v : Fin k → ℚ} (h : VecAbove w m p v F) (hF : F ≤ F') :
    VecAbove w m p v F' :=
  ⟨RatVec.vecAt_mono h.1 hF, h.2⟩

/-- An entry of a matrix over enumerated types: the pointer cell of `(e a, e b)` (`FMatAt`). -/
theorem fmatAt_entry {w : ℕ} {m : ℕ → ℕ} {α β : Type} [FinEnum α] [FinEnum β] {M : Matrix α β ℚ} {p F : ℕ}
    (h : FMatAt w m p M F) (a : α) (b : β) :
    RatAt w m (m (p + 2 + ((FinEnum.equiv a : ℕ) * FinEnum.card β + FinEnum.equiv b))) (M a b) F := by
  have := h.2.2.2 (FinEnum.equiv a) (FinEnum.equiv b)
  simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using this

/-- The rational `0` has `2` bits. -/
theorem iqs_ratBits_zero : ratBits 0 = 2 := by
  simp [ratBits]

/-- **Sizes of `E_J v`**: its entries are entries of `v` or `0`. -/
theorem placeFn_sizes {w : ℕ} (hw : 2 ≤ w) {r : ℕ} (cols : List ℕ) (v : Fin r → ℚ) {B D : ℕ} (hB : 2 ≤ B)
    (hD : 2 ≤ D) (hvb : ∀ k, ratBits (v k) ≤ B) (hvd : ∀ k, ratDigits w (v k) ≤ D) (i : ℕ) :
    ratBits (placeFn cols v i) ≤ B ∧ ratDigits w (placeFn cols v i) ≤ D := by
  have h0 : ratBits (0 : ℚ) ≤ B ∧ ratDigits w (0 : ℚ) ≤ D :=
    ⟨by rw [iqs_ratBits_zero]; exact hB, (iqs_ratDigits_le_ratBits hw 0).trans (by rw [iqs_ratBits_zero]; exact hD)⟩
  unfold placeFn RatVec.vget
  split_ifs with h₁ h₂
  · exact ⟨hvb _, hvd _⟩
  · exact h0
  · exact h0

namespace KerListW

variable {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] [DecidableEq α] [DecidableEq β]

/-! ### The vectors of the list -/

/-- The column `M[I, e⁻¹ t]` of `M` in the pivot rows. -/
def colU (M : Matrix α β ℚ) (t : Fin (FinEnum.card β)) : Fin (MaxMinorFinder.bareissMinor M).size → ℚ :=
  fun l => M ((MaxMinorFinder.bareissMinor M).rows l) (FinEnum.equiv.symm t)

/-- The adjugate of the maximal minor of the Bareiss finder (the `adj S` of `A0DataAt`). -/
abbrev adjS (M : Matrix α β ℚ) :
    Matrix (Fin (MaxMinorFinder.bareissMinor M).size) (Fin (MaxMinorFinder.bareissMinor M).size) ℚ :=
  (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate

/-- The vector of column `t`, as the program computes it: `δ eₜ − E_J (adj S M[I, t])`. -/
def kerVec (M : Matrix α β ℚ) (t : Fin (FinEnum.card β)) : Fin (FinEnum.card β) → ℚ :=
  (fun i : Fin (FinEnum.card β) => if (i : ℕ) = t then MaxMinorFinder.bareiss.delta M else 0) -
    fun i : Fin (FinEnum.card β) => placeFn (MaxMinorFinder.bareissState M).pivotCols (adjS M *ᵥ colU M t) i

/-- **The vectors of the kernel list** (CV4, `kerList_eq`): through the enumeration of `β`, the `t`-th vector of
`kerList M` is `kerVec M t`. -/
theorem kerList_get_comp (M : Matrix α β ℚ) (t : Fin (FinEnum.card β))
    (ht : (t : ℕ) < (MaxMinorFinder.bareiss.kerList M).length) :
    (MaxMinorFinder.bareiss.kerList M).get ⟨t, ht⟩ ∘ FinEnum.equiv.symm = kerVec M t := by
  funext i
  have hl : (t : ℕ) < (FinEnum.toList β).length := by rw [finEnum_length_toList]; exact t.2
  have hget : (MaxMinorFinder.bareiss.kerList M).get ⟨t, ht⟩ =
      MaxMinorFinder.bareiss.delta M • Pi.single (FinEnum.equiv.symm t) 1 -
        iqsPlace (MaxMinorFinder.bareissMinor M).cols (adjS M *ᵥ colU M t) := by
    simp only [List.get_eq_getElem]
    rw [List.getElem_of_eq (kerList_eq MaxMinorFinder.bareiss M), List.getElem_map, finEnum_getElem_toList]
    rfl
  rw [Function.comp_apply, hget, kerVec, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, iqsPlace_bareiss_apply,
    Pi.single_apply, smul_eq_mul]
  congr 1
  by_cases hit : (i : ℕ) = t
  · rw [ite_eq_left hit, ite_eq_left (by rw [EmbeddingLike.apply_eq_iff_eq]; exact Fin.ext hit), mul_one]
  · rw [ite_eq_right hit, ite_eq_right (by
      rw [EmbeddingLike.apply_eq_iff_eq]; exact fun h => hit (congrArg Fin.val h)), mul_zero]

/-! ### Registers and program -/

/-- `ColPosW` input `pcol` (bank register). -/
abbrev cpPcol : Fin 128 := 0
/-- `ColPosW` input `rr` (bank register). -/
abbrev cpRr : Fin 128 := 1
/-- `ColPosW` input `nn` (bank register). -/
abbrev cpNn : Fin 128 := 2
/-- `ColPosW` frontier (bank register). -/
abbrev cpFrontier : Fin 128 := 3
/-- `ColPosW` result (bank register). -/
abbrev cpRes : Fin 128 := 4
/-- `UnitW` input `pa` (bank register). -/
abbrev uPa : Fin 128 := 0
/-- `UnitW` input `pz` (bank register). -/
abbrev uPz : Fin 128 := 1
/-- `UnitW` input `tt` (bank register). -/
abbrev uTt : Fin 128 := 2
/-- `UnitW` input `nn` (bank register). -/
abbrev uNn : Fin 128 := 3
/-- `UnitW` frontier (bank register). -/
abbrev uFrontier : Fin 128 := 4
/-- `UnitW` result (bank register). -/
abbrev uRes : Fin 128 := 5
/-- `GatherW` input `src` (bank register). -/
abbrev gSrc : Fin 128 := 0
/-- `GatherW` input `pidx` (bank register). -/
abbrev gPidx : Fin 128 := 1
/-- `GatherW` input `stride` (bank register). -/
abbrev gStride : Fin 128 := 2
/-- `GatherW` input `len` (bank register). -/
abbrev gLen : Fin 128 := 3
/-- `GatherW` input `hdr` (bank register). -/
abbrev gHdr : Fin 128 := 4
/-- `GatherW` frontier (bank register). -/
abbrev gFrontier : Fin 128 := 5
/-- `GatherW` result (bank register). -/
abbrev gRes : Fin 128 := 6
/-- `MatVec` input `pm` (bank register). -/
abbrev mPm : Fin 128 := 90
/-- `MatVec` input `px` (bank register). -/
abbrev mPx : Fin 128 := 91
/-- `MatVec` radix (bank register). -/
abbrev mBeta : Fin 128 := 92
/-- `MatVec` half width (bank register). -/
abbrev mHalf : Fin 128 := 93
/-- `MatVec` frontier (bank register). -/
abbrev mFrontier : Fin 128 := 94
/-- `MatVec` result (bank register). -/
abbrev mRes : Fin 128 := 95
/-- `PlaceW` input `pcp` (bank register). -/
abbrev plPcp : Fin 128 := 0
/-- `PlaceW` input `src` (bank register). -/
abbrev plSrc : Fin 128 := 1
/-- `PlaceW` input `pz` (bank register). -/
abbrev plPz : Fin 128 := 2
/-- `PlaceW` input `nn` (bank register). -/
abbrev plNn : Fin 128 := 3
/-- `PlaceW` frontier (bank register). -/
abbrev plFrontier : Fin 128 := 4
/-- `PlaceW` result (bank register). -/
abbrev plRes : Fin 128 := 5
/-- `VecSubW` input `pa` (bank register). -/
abbrev sPa : Fin 128 := 77
/-- `VecSubW` input `pb` (bank register). -/
abbrev sPb : Fin 128 := 78
/-- `VecSubW` radix (bank register). -/
abbrev sBeta : Fin 128 := 79
/-- `VecSubW` half width (bank register). -/
abbrev sHalf : Fin 128 := 80
/-- `VecSubW` frontier (bank register). -/
abbrev sFrontier : Fin 128 := 81
/-- `VecSubW` result (bank register). -/
abbrev sRes : Fin 128 := 82
/-- Input: the matrix `M` (`FMatAt`; preserved). -/
abbrev pm : Fin 128 := 103
/-- Input: the final Bareiss state of `M` (`BareissStateAt`; preserved). -/
abbrev pst : Fin 128 := 104
/-- Input: `δ = bareiss.delta M` (`RatAt`; preserved). -/
abbrev pdelta : Fin 128 := 105
/-- Input: `adj S` (`MatAt`; preserved). -/
abbrev padj : Fin 128 := 106
/-- The radix (preserved). -/
abbrev beta : Fin 128 := 107
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 128 := 108
/-- The frontier. -/
abbrev frontier : Fin 128 := 109
/-- Output: the address of the list `kerList M` (`FVecListAt`). -/
abbrev res : Fin 128 := 110
/-- The number `n = card β` of columns. -/
abbrev nn : Fin 128 := 111
/-- The number `r` of pivots. -/
abbrev rr : Fin 128 := 112
/-- The address of the pivot rows. -/
abbrev prow : Fin 128 := 113
/-- The address of the pivot columns. -/
abbrev pcol : Fin 128 := 114
/-- The address of the rational `0`. -/
abbrev pz : Fin 128 := 115
/-- The address of the column positions. -/
abbrev pcp : Fin 128 := 116
/-- The address of the result list. -/
abbrev lst : Fin 128 := 117
/-- The column `t`. -/
abbrev tt : Fin 128 := 118
/-- The vector `δ eₜ`. -/
abbrev pa : Fin 128 := 119
/-- The column `M[I, t]`. -/
abbrev pu : Fin 128 := 120
/-- The vector `adj S M[I, t]`. -/
abbrev pv : Fin 128 := 121
/-- The vector `E_J (adj S M[I, t])`. -/
abbrev pb : Fin 128 := 122
/-- The vector of column `t`. -/
abbrev pzv : Fin 128 := 123
/-- Constant one. -/
abbrev one : Fin 128 := 124
/-- Constant two. -/
abbrev two : Fin 128 := 125
/-- Scratch. -/
abbrev t : Fin 128 := 126
/-- Scratch. -/
abbrev s : Fin 128 := 127

/-- The setup: `n`, `r` and the pivot arrays, the rational `0` (six cells at the frontier `f`), the column positions
(`ColPosW`, at `f + 6`) and the header of the result list (at `f + 6 + n`). -/
def setup : Code .standard 128 := ram[
  one ← #1; two ← #2;
  nn ← pm + one; nn ← *nn;
  rr ← pst + two; rr ← *rr;
  t ← #3; prow ← pst + t; prow ← *prow;
  t ← #4; pcol ← pst + t; pcol ← *pcol;
  pz ← frontier; t ← pz + two; *pz ← t; s ← #0; *t ← s; t ← t + one; *t ← s;
  t ← t + one; s ← pz + one; *s ← t; *t ← one; t ← t + one; *t ← one;
  t ← t + one; frontier ← t;
  cpPcol ← pcol; cpRr ← rr; cpNn ← nn; cpFrontier ← frontier;
  ⟪ColPosW.program.rename (natBank (by norm_num))⟫;
  pcp ← cpRes; frontier ← cpFrontier;
  lst ← frontier; *lst ← nn; t ← lst + one; *t ← nn; t ← nn + two; frontier ← lst + t ]

/-- The first half of column `t`: `δ eₜ` (`UnitW`), `M[I, t]` (`GatherW`) and `adj S M[I, t]` (`MatVec`). -/
def bodyA : Code .standard 128 := ram[
  uPa ← pdelta; uPz ← pz; uTt ← tt; uNn ← nn; uFrontier ← frontier;
  ⟪UnitW.program.rename (natBank (by norm_num))⟫;
  pa ← uRes; frontier ← uFrontier;
  gSrc ← pm + one; gSrc ← gSrc + tt; gPidx ← prow; gStride ← nn; gLen ← rr; gHdr ← rr; gFrontier ← frontier;
  ⟪GatherW.program.rename (natBank (by norm_num))⟫;
  pu ← gRes; frontier ← gFrontier;
  mPm ← padj; mPx ← pu; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪MatVec.program.rename (natBank (by norm_num))⟫;
  pv ← mRes; frontier ← mFrontier ]

/-- The second half of column `t`: `E_J (adj S M[I, t])` (`PlaceW`), the difference with `δ eₜ` (`VecSubW`), and its
address in the slot `t` of the list. -/
def bodyB : Code .standard 128 := ram[
  plPcp ← pcp; plSrc ← pv; plPz ← pz; plNn ← nn; plFrontier ← frontier;
  ⟪PlaceW.program.rename (natBank (by norm_num))⟫;
  pb ← plRes; frontier ← plFrontier;
  sPa ← pa; sPb ← pb; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
  ⟪VecSubW.program.rename (natBank (by norm_num))⟫;
  pzv ← sRes; frontier ← sFrontier;
  t ← lst + two; t ← t + tt; *t ← pzv; tt ← tt + one ]

/-- One column `t`: `bodyA`, then `bodyB`. -/
def body : Code .standard 128 := .seq bodyA bodyB

/-- **The kernel list on the word RAM**: the setup, then `body` for the columns `t = 0, …, n - 1`. -/
def program : Code .standard 128 := ram[ ⟪setup⟫; tt ← #0; while tt < nn do [ ⟪body⟫ ]; res ← lst ]

/-! ### Costs -/

/-- The bit and digit bound `4 (K + 1) (n + 1)` of the entries of the two vectors subtracted in one column. -/
def bits2 (n K : ℕ) : ℕ := 4 * (K + 1) * (n + 1)

/-- The instruction bound of the first half of a column. -/
def timeA (n K : ℕ) : ℕ := UnitW.time n + GatherW.time n + MatVec.time n n K K + 23

/-- The instruction bound of the second half of a column. -/
def timeB (n K : ℕ) : ℕ := PlaceW.time n + VecSubW.time n (bits2 n K) (bits2 n K) + 18

/-- The instruction bound of one column. -/
def bodyTime (n K : ℕ) : ℕ := timeA n K + timeB n K

/-- The cells allocated by one column. -/
def bodyAlloc (n K : ℕ) : ℕ :=
  UnitW.alloc n + GatherW.alloc n + MatVec.alloc n n K K + PlaceW.alloc n + VecSubW.alloc n (bits2 n K) (bits2 n K)

/-- The instruction bound, for an `m × n` matrix and inputs of at most `K` bits. -/
def time (_m n K : ℕ) : ℕ := n * (bodyTime n K + 2) + ColPosW.time n n + 43

/-- The cells allocated at the frontier. -/
def alloc (_m n K : ℕ) : ℕ := 2 * n + 8 + n * bodyAlloc n K

/-- `MatVec.time` is monotone. -/
theorem matVec_time_mono {k k' l l' b b' d d' : ℕ} (hk : k ≤ k') (hl : l ≤ l') (hb : b ≤ b') (hd : d ≤ d') :
    MatVec.time k l b d ≤ MatVec.time k' l' b' d' := by
  unfold MatVec.time RatDot.coreTime RatDot.bodyTime RatMul.time RatAdd.time
  gcongr

/-- `MatVec.alloc` is monotone. -/
theorem matVec_alloc_mono {k k' l l' b b' d d' : ℕ} (hk : k ≤ k') (hl : l ≤ l') (hb : b ≤ b') (hd : d ≤ d') :
    MatVec.alloc k l b d ≤ MatVec.alloc k' l' b' d' := by
  unfold MatVec.alloc RatDot.alloc RatDot.bodyAlloc RatMul.alloc RatAdd.alloc
  gcongr

/-- `VecSubW.time` is monotone. -/
theorem vecSub_time_mono {n n' b b' d d' : ℕ} (hn : n ≤ n') (hb : b ≤ b') (hd : d ≤ d') :
    VecSubW.time n b d ≤ VecSubW.time n' b' d' := by
  unfold VecSubW.time RatSub.time
  gcongr

/-- `VecSubW.alloc` is monotone. -/
theorem vecSub_alloc_mono {n n' b b' d d' : ℕ} (hn : n ≤ n') (hb : b ≤ b') (hd : d ≤ d') :
    VecSubW.alloc n b d ≤ VecSubW.alloc n' b' d' := by
  unfold VecSubW.alloc RatSub.alloc
  gcongr

/-- `bits2 n K` bounds `K`, `2` and the sizes `4 K s + 3`, `(4 K + 1) s + 2` of a dot product of length `s ≤ n`. -/
theorem bits2_facts {K n s : ℕ} (hs : s ≤ n) :
    K ≤ bits2 n K ∧ 2 ≤ bits2 n K ∧ 4 * K * s + 3 ≤ bits2 n K ∧ (4 * K + 1) * s + 2 ≤ bits2 n K := by
  unfold bits2
  have h₁ := Nat.mul_le_mul_left (4 * K) hs
  have h₂ := Nat.mul_le_mul_left (4 * K + 1) hs
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- `bits2` is monotone. -/
theorem bits2_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') : bits2 n K ≤ bits2 n' K' := by
  unfold bits2; gcongr

/-- `bodyTime` is monotone. -/
theorem bodyTime_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') : bodyTime n K ≤ bodyTime n' K' := by
  unfold bodyTime timeA timeB
  have := UnitW.time_mono hn
  have := GatherW.time_mono hn
  have := matVec_time_mono hn hn hK hK
  have := PlaceW.time_mono hn
  have := vecSub_time_mono hn (bits2_mono hn hK) (bits2_mono hn hK)
  omega

/-- `bodyAlloc` is monotone. -/
theorem bodyAlloc_mono {n n' K K' : ℕ} (hn : n ≤ n') (hK : K ≤ K') : bodyAlloc n K ≤ bodyAlloc n' K' := by
  unfold bodyAlloc
  have := UnitW.alloc_mono hn
  have := GatherW.alloc_mono hn
  have := matVec_alloc_mono hn hn hK hK
  have := PlaceW.alloc_mono hn
  have := vecSub_alloc_mono hn (bits2_mono hn hK) (bits2_mono hn hK)
  omega

/-- `time` is monotone. -/
theorem time_mono {m m' n n' K K' : ℕ} (_hm : m ≤ m') (hn : n ≤ n') (hK : K ≤ K') :
    time m n K ≤ time m' n' K' := by
  unfold time
  have h₁ : n * (bodyTime n K + 2) ≤ n' * (bodyTime n' K' + 2) :=
    Nat.mul_le_mul hn (by have := bodyTime_mono hn hK; omega)
  have h₂ := ColPosW.time_mono hn hn
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' n n' K K' : ℕ} (_hm : m ≤ m') (hn : n ≤ n') (hK : K ≤ K') :
    alloc m n K ≤ alloc m' n' K' := by
  unfold alloc
  have h₁ : n * bodyAlloc n K ≤ n' * bodyAlloc n' K' := Nat.mul_le_mul hn (bodyAlloc_mono hn hK)
  omega

/-! ### Closed forms -/

/-- The cost of the difference: `VecSubW.time n (bits2 n K) (bits2 n K) ≤ 130000 (n + 1)³ (K + 1)²`. -/
theorem vecSub_time_le (n K : ℕ) :
    VecSubW.time n (bits2 n K) (bits2 n K) ≤ 130000 * (n + 1) ^ 3 * (K + 1) ^ 2 := by
  unfold VecSubW.time RatSub.time
  obtain ⟨B, hB⟩ : ∃ B, bits2 n K = B := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, (n + 1) ^ 2 * (K + 1) ^ 2 = X := ⟨_, rfl⟩
  have hBX : B * B = 16 * X := by rw [← hB, ← hX]; unfold bits2; ring
  have hB4 : 4 ≤ B := by rw [← hB]; unfold bits2; nlinarith
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [hB]
  have h1 : 2 * B * (1600 * (2 * B) + 1800) + 13 * (2 * B) * (2 * B) + 300 * (2 * B) + 1000 ≤ 121040 * X := by
    nlinarith
  have h2 : n * (2 * B * (1600 * (2 * B) + 1800) + 13 * (2 * B) * (2 * B) + 300 * (2 * B) + 1000 + 18) + 10 ≤
      121068 * ((n + 1) * X) := by
    have h3 : n * (2 * B * (1600 * (2 * B) + 1800) + 13 * (2 * B) * (2 * B) + 300 * (2 * B) + 1000 + 18) ≤
        n * (121040 * X + 18) := Nat.mul_le_mul_left _ (Nat.add_le_add_right h1 18)
    have h4 : 1 ≤ (n + 1) * X := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  calc _ ≤ 121068 * ((n + 1) * X) := h2
    _ ≤ 130000 * ((n + 1) * X) := by gcongr; omega
    _ = 130000 * (n + 1) ^ 3 * (K + 1) ^ 2 := by rw [← hX]; ring

/-- The cells of the difference: `VecSubW.alloc n (bits2 n K) (bits2 n K) ≤ 3000 (n + 1)³ (K + 1)²`. -/
theorem vecSub_alloc_le (n K : ℕ) :
    VecSubW.alloc n (bits2 n K) (bits2 n K) ≤ 3000 * (n + 1) ^ 3 * (K + 1) ^ 2 := by
  unfold VecSubW.alloc RatSub.alloc
  obtain ⟨B, hB⟩ : ∃ B, bits2 n K = B := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, (n + 1) ^ 2 * (K + 1) ^ 2 = X := ⟨_, rfl⟩
  have hBX : B * B = 16 * X := by rw [← hB, ← hX]; unfold bits2; ring
  have hB4 : 4 ≤ B := by rw [← hB]; unfold bits2; nlinarith
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [hB]
  have h1 : 2 * B * (32 * (2 * B) + 48) + 12 * (2 * B) + 40 ≤ 2700 * X := by nlinarith
  have h2 : n + 1 + n * (2 * B * (32 * (2 * B) + 48) + 12 * (2 * B) + 40) ≤ 2701 * ((n + 1) * X) := by
    have h3 : n * (2 * B * (32 * (2 * B) + 48) + 12 * (2 * B) + 40) ≤ n * (2700 * X) :=
      Nat.mul_le_mul_left _ h1
    have h4 : n + 1 ≤ (n + 1) * X := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  calc _ ≤ 2701 * ((n + 1) * X) := h2
    _ ≤ 3000 * ((n + 1) * X) := by gcongr; omega
    _ = 3000 * (n + 1) ^ 3 * (K + 1) ^ 2 := by rw [← hX]; ring

/-- The cost of one column: `bodyTime n K ≤ 170200 (n + 1)⁴ (K + 1)³`. -/
theorem bodyTime_le (n K : ℕ) : bodyTime n K ≤ 170200 * (n + 1) ^ 4 * (K + 1) ^ 3 := by
  unfold bodyTime timeA timeB UnitW.time GatherW.time PlaceW.time
  have h1 := MatVec.time_le n n K K
  have h2 := vecSub_time_le n K
  have e1 : 40000 * (n + 1) * (n + 1) ^ 3 * (K + 1) * (K + 1) ^ 2 = 40000 * ((n + 1) ^ 4 * (K + 1) ^ 3) := by ring
  have e2 : 130000 * (n + 1) ^ 3 * (K + 1) ^ 2 ≤ 130000 * ((n + 1) ^ 4 * (K + 1) ^ 3) := by
    have : (n + 1) ^ 3 * (K + 1) ^ 2 ≤ (n + 1) ^ 4 * (K + 1) ^ 3 := by gcongr <;> omega
    nlinarith
  have e3 : n + 1 ≤ (n + 1) ^ 4 * (K + 1) ^ 3 := by
    have h₁ : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    have h₂ : 1 ≤ (K + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  rw [e1] at h1
  nlinarith

/-- The cells of one column: `bodyAlloc n K ≤ 4003 (n + 1)⁴ (K + 1)²`. -/
theorem bodyAlloc_le (n K : ℕ) : bodyAlloc n K ≤ 4003 * (n + 1) ^ 4 * (K + 1) ^ 2 := by
  unfold bodyAlloc UnitW.alloc GatherW.alloc PlaceW.alloc
  have h1 := MatVec.alloc_le n n K K
  have h2 := vecSub_alloc_le n K
  have e1 : 1000 * (n + 1) * (n + 1) ^ 3 * (K + 1) * (K + 1) = 1000 * ((n + 1) ^ 4 * (K + 1) ^ 2) := by ring
  have e2 : 3000 * (n + 1) ^ 3 * (K + 1) ^ 2 ≤ 3000 * ((n + 1) ^ 4 * (K + 1) ^ 2) := by
    have : (n + 1) ^ 3 * (K + 1) ^ 2 ≤ (n + 1) ^ 4 * (K + 1) ^ 2 := by
      gcongr
      omega
    nlinarith
  have e3 : n + 1 ≤ (n + 1) ^ 4 * (K + 1) ^ 2 := by
    have h₁ : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    have h₂ : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  rw [e1] at h1
  nlinarith

/-- **Closed form of `time`.** `KerListW.time m n K ≤ 171000 (n + 1)⁵ (K + 1)³`. -/
theorem time_le (m n K : ℕ) : time m n K ≤ 171000 * (n + 1) ^ 5 * (K + 1) ^ 3 := by
  unfold time ColPosW.time
  have h1 := bodyTime_le n K
  obtain ⟨Y, hY⟩ : ∃ Y, (n + 1) ^ 4 * (K + 1) ^ 3 = Y := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by rw [← hY]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have e1 : 170200 * (n + 1) ^ 4 * (K + 1) ^ 3 = 170200 * Y := by rw [← hY]; ring
  rw [e1] at h1
  have h2 : n * (bodyTime n K + 2) ≤ (n + 1) * (170200 * Y + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : 1 ≤ (n + 1) * Y := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h4 : n + 1 ≤ (n + 1) * Y := Nat.le_mul_of_pos_right _ (by omega)
  have e2 : 171000 * (n + 1) ^ 5 * (K + 1) ^ 3 = 171000 * ((n + 1) * Y) := by rw [← hY]; ring
  rw [e2]
  nlinarith

/-- **Closed form of `alloc`.** `KerListW.alloc m n K ≤ 4013 (n + 1)⁵ (K + 1)²`. -/
theorem alloc_le (m n K : ℕ) : alloc m n K ≤ 4013 * (n + 1) ^ 5 * (K + 1) ^ 2 := by
  unfold alloc
  have h1 := bodyAlloc_le n K
  obtain ⟨Y, hY⟩ : ∃ Y, (n + 1) ^ 4 * (K + 1) ^ 2 = Y := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by rw [← hY]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have e1 : 4003 * (n + 1) ^ 4 * (K + 1) ^ 2 = 4003 * Y := by rw [← hY]; ring
  rw [e1] at h1
  have h2 : n * bodyAlloc n K ≤ (n + 1) * (4003 * Y) := Nat.mul_le_mul (by omega) h1
  have h4 : n + 1 ≤ (n + 1) * Y := Nat.le_mul_of_pos_right _ (by omega)
  have e2 : 4013 * (n + 1) ^ 5 * (K + 1) ^ 2 = 4013 * ((n + 1) * Y) := by rw [← hY]; ring
  rw [e2]
  nlinarith

/-! ### The setup -/

section Exec

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
/-- **The setup.** -/
theorem setup_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 128) {M : Matrix α β ℚ} {f : ℕ} (hf : x.regs frontier = f)
    (hM : FMatAt w x.mem (x.regs pm) M f)
    (hst : BareissStateAt w x.mem (x.regs pst) (MaxMinorFinder.bareissState M) f)
    (hfit : Fits w (f + 2 * FinEnum.card β + 8)) :
    ∃ y, ExecWithin w setup x y (ColPosW.time (FinEnum.card β) (MaxMinorFinder.bareissState M).pivotRows.length + 39) ∧
      y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs nn = FinEnum.card β ∧
      y.regs rr = (MaxMinorFinder.bareissState M).pivotRows.length ∧ y.regs prow = x.mem (x.regs pst + 3) ∧
      y.regs pz = f ∧ y.regs pcp = f + 6 ∧ y.regs lst = f + 6 + FinEnum.card β ∧
      y.regs frontier = f + 2 * FinEnum.card β + 8 ∧ RatAt w y.mem f 0 (f + 6) ∧
      WordsAt y.mem (f + 6) ((List.range (FinEnum.card β)).map (iqsColPos (MaxMinorFinder.bareissState M).pivotCols))
        (f + 6 + FinEnum.card β) ∧
      y.mem (f + 6 + FinEnum.card β) = FinEnum.card β ∧ y.mem (f + 6 + FinEnum.card β + 1) = FinEnum.card β ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs pm = x.regs pm ∧ y.regs pst = x.regs pst ∧
      y.regs pdelta = x.regs pdelta ∧ y.regs padj = x.regs padj ∧ y.regs beta = x.regs beta ∧
      y.regs half = x.regs half := by
  obtain ⟨PM, hPM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  rw [hPM] at hM ⊢
  rw [hPS] at hst ⊢
  set n := FinEnum.card β with hn
  have hinv := MaxMinorFinder.bareissState_inv M
  obtain ⟨hq6, -, -, hk, hlen, hrows, hcols, -⟩ := hst
  have hMn : x.mem (PM + 1) = n := hM.2.2.1
  have hPM1 : PM + 1 < f := by have := hM.1; omega
  have hcollt : ∀ c ∈ (MaxMinorFinder.bareissState M).pivotCols, c < n := fun c hc => hinv.col_dim c hc
  have hnd : (MaxMinorFinder.bareissState M).pivotCols.Nodup :=
    hinv.col_strict.imp (fun h => Nat.ne_of_lt h)
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have h3 : Fits w 3 := hfit.of_le (by omega)
  have h4 : Fits w 4 := hfit.of_le (by omega)
  have hfPM : Fits w (PM + 1) := hfit.of_le (by omega)
  have hfPS2 : Fits w (PS + 2) := hfit.of_le (by omega)
  have hfPS3 : Fits w (PS + 3) := hfit.of_le (by omega)
  have hfPS4 : Fits w (PS + 4) := hfit.of_le (by omega)
  have hf₂ : Fits w (f + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (f + 2 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (f + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₁ : Fits w (f + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (f + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  have hf₆ : Fits w (f + 2 + 1 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold setup
  wram_exec [hPM, hPS, hMn, hk, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : ∀ a, a < f → x₁.mem a = x.mem a := fun a ha => by subst hx₁; wram_simp
  have z₀ : x₁.mem f = f + 2 := by subst hx₁; wram_simp
  have z₁ : x₁.mem (f + 1) = f + 4 := by subst hx₁; wram_simp
  have z₂ : x₁.mem (f + 2) = 0 := by subst hx₁; wram_simp
  have z₃ : x₁.mem (f + 3) = 0 := by subst hx₁; wram_simp
  have z₄ : x₁.mem (f + 4) = 1 := by subst hx₁; wram_simp
  have z₅ : x₁.mem (f + 5) = 1 := by subst hx₁; wram_simp
  have e₁ : x₁.regs cpPcol = x.mem (PS + 4) := by subst hx₁; wram_simp
  have e₂ : x₁.regs cpRr = (MaxMinorFinder.bareissState M).pivotRows.length := by subst hx₁; wram_simp
  have e₃ : x₁.regs cpNn = n := by subst hx₁; wram_simp
  have e₄ : x₁.regs cpFrontier = f + 6 := by subst hx₁; wram_simp
  have hcols₁ : WordsAt x₁.mem (x₁.regs cpPcol) (MaxMinorFinder.bareissState M).pivotCols (f + 6) := by
    rw [e₁]
    exact (hcols.mono_mem fun a ha => em₁ a ha).mono (by omega)
  wram_call (ColPosW.exec hw (x₁.comap (natBank (k := 12) (n := 128) (by norm_num)))
    (cols := (MaxMinorFinder.bareissState M).pivotCols) (n := n) (f := f + 6) e₄ hcols₁
    (by show x₁.regs cpRr = _; rw [e₂, hlen]) e₃ hnd hcollt (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hcp₁, hfr₁, hmem₁, -, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs cpRes = f + 6 := hres₁
  have hF₁ : y₁.regs cpFrontier = f + 6 + n := hfr₁
  have g₁ : ∀ q : Fin 128, 12 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ hq)
  have k₁nn : y₁.regs nn = n := by rw [g₁ nn (by decide)]; subst hx₁; wram_simp [hMn]
  have k₁two : y₁.regs two = 2 := by rw [g₁ two (by decide)]; subst hx₁; wram_simp
  have k₁one : y₁.regs one = 1 := by rw [g₁ one (by decide)]; subst hx₁; wram_simp
  have hfL : Fits w (f + 6 + n + 1) := hfit.of_le (by omega)
  have hfL2 : Fits w (n + 2) := hfit.of_le (by omega)
  have hfL3 : Fits w (f + 6 + n + (n + 2)) := hfit.of_le (by omega)
  wram_exec [hr₁, hF₁, k₁nn, k₁two, k₁one]
  have hm₂ : ∀ a < f + 6, y₁.mem a = x₁.mem a := fun a ha => hmem₁ a ha
  refine ⟨by unfold ColPosW.time; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp [k₁one]
  · wram_simp [k₁two]
  · wram_simp [k₁nn]
  · wram_simp; rw [g₁ rr (by decide)]; subst hx₁; wram_simp [hk]
  · wram_simp; rw [g₁ prow (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [g₁ pz (by decide)]; subst hx₁; wram_simp [hf]
  · wram_simp [hr₁]
  · wram_simp [hF₁]
  · wram_simp [hF₁, k₁nn]; omega
  · wram_simp
    have hz₁ : RatAt w x₁.mem f 0 (f + 6) := RatVec.ratAt_zero hw z₀ z₁ z₂ z₃ z₄ z₅ le_rfl
    refine hz₁.mono_mem fun a ha => ?_
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm₂ a ha]
  · wram_simp
    rw [hfr₁] at hcp₁
    refine hcp₁.mono_mem fun a ha => ?_
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · wram_simp
  · wram_simp
  · intro a ha
    have h₁ : a ≠ f + 6 + n := by omega
    have h₂ : a ≠ f + 6 + n + 1 := by omega
    wram_simp
    rw [hm₂ a (by omega), em₁ a ha]
  · wram_simp; rw [g₁ pm (by decide)]; subst hx₁; wram_simp [hPM]
  · wram_simp; rw [g₁ pst (by decide)]; subst hx₁; wram_simp [hPS]
  · wram_simp; rw [g₁ pdelta (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [g₁ padj (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [g₁ beta (by decide)]; subst hx₁; wram_simp
  · wram_simp; rw [g₁ half (by decide)]; subst hx₁; wram_simp

/-! ### One column -/

/-- The invariant of the loop over the columns after `t` columns, for the memory `mem₀` after the setup (the frontier
was `f` before it): the registers, the frontier, the memory below the slots of the list (`L + 2`, `L = f + 6 + n`), and
for every column `t' < t` the slot `L + 2 + t'` pointing to the vector `kerVec M t'` above the setup. -/
def LInv (w : ℕ) (M : Matrix α β ℚ) (PM PS PD PA PR f A : ℕ) (mem₀ : ℕ → ℕ) (t : ℕ) (y : Data 128) : Prop :=
  y.regs pm = PM ∧ y.regs pst = PS ∧ y.regs pdelta = PD ∧ y.regs padj = PA ∧ y.regs beta = radix w ∧
    y.regs half = w / 2 ∧ y.regs nn = FinEnum.card β ∧ y.regs rr = (MaxMinorFinder.bareissState M).pivotRows.length ∧
    y.regs prow = PR ∧ y.regs pz = f ∧ y.regs pcp = f + 6 ∧ y.regs lst = f + 6 + FinEnum.card β ∧ y.regs one = 1 ∧
    y.regs two = 2 ∧ f + 2 * FinEnum.card β + 8 ≤ y.regs frontier ∧
    y.regs frontier ≤ f + 2 * FinEnum.card β + 8 + t * A ∧
    (∀ a < f + 6 + FinEnum.card β + 2, y.mem a = mem₀ a) ∧
    ∀ t' : Fin (FinEnum.card β), (t' : ℕ) < t →
      VecAbove w y.mem (y.mem (f + 6 + FinEnum.card β + 2 + t')) (kerVec M t') (y.regs frontier) ∧
        f + 2 * FinEnum.card β + 8 ≤ y.mem (f + 6 + FinEnum.card β + 2 + t')

/-- The state after the first half of column `c`, from the data `y` at the start of the column with frontier `F`: the
registers other than `pa`, `pu`, `pv` and the frontier, the vector `δ e_c` at `F` (its address in `pa`), the vector
`adj S M[I, c]` (its address in `pv`), the frontier, and the memory below `F`. -/
def MidInv (w : ℕ) (M : Matrix α β ℚ) (K : ℕ) (c : Fin (FinEnum.card β)) (F : ℕ) (y z : Data 128) : Prop :=
  (∀ q : Fin 128, 103 ≤ q.val → q ≠ pa → q ≠ pu → q ≠ pv → q ≠ frontier → z.regs q = y.regs q) ∧
    z.regs pa = F ∧ z.regs pv = F + (FinEnum.card β + 1) + ((MaxMinorFinder.bareissMinor M).size + 1) ∧
    F + (FinEnum.card β + 1) + ((MaxMinorFinder.bareissMinor M).size + 1) < z.regs frontier ∧
    z.regs frontier ≤ F + (FinEnum.card β + 1) + ((MaxMinorFinder.bareissMinor M).size + 1) +
      MatVec.alloc (MaxMinorFinder.bareissMinor M).size (MaxMinorFinder.bareissMinor M).size K K ∧
    (∀ a < F, z.mem a = y.mem a) ∧
    VecAt w z.mem F (fun i : Fin (FinEnum.card β) => if (i : ℕ) = c then MaxMinorFinder.bareiss.delta M else 0)
      (F + (FinEnum.card β + 1)) ∧
    VecAt w z.mem (F + (FinEnum.card β + 1) + ((MaxMinorFinder.bareissMinor M).size + 1)) (adjS M *ᵥ colU M c)
      (z.regs frontier)

omit [DecidableEq α] [DecidableEq β] in
set_option maxHeartbeats 1000000 in
/-- **The first half of a column**: `δ e_c`, `M[I, c]` and `adj S M[I, c]`. -/
theorem bodyA_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 128) {M : Matrix α β ℚ} {K PM PD PA PR f F c : ℕ}
    (hlt : c < FinEnum.card β) (r_pm : y.regs pm = PM) (r_pd : y.regs pdelta = PD) (r_pa : y.regs padj = PA)
    (r_beta : y.regs beta = radix w) (r_half : y.regs half = w / 2) (r_nn : y.regs nn = FinEnum.card β)
    (r_rr : y.regs rr = (MaxMinorFinder.bareissState M).pivotRows.length) (r_prow : y.regs prow = PR)
    (r_pz : y.regs pz = f) (r_one : y.regs one = 1) (ht : y.regs tt = c) (hF : y.regs frontier = F)
    (hM : FMatAt w y.mem PM M F) (hδ : RatAt w y.mem PD (MaxMinorFinder.bareiss.delta M) F)
    (hz : RatAt w y.mem f 0 F) (hadj : MatAt w y.mem PA (adjS M) F)
    (hrw : WordsAt y.mem PR (MaxMinorFinder.bareissState M).pivotRows F)
    (hMb : ∀ i j, ratBits (M i j) ≤ K) (hadjb : ∀ a c, ratBits (adjS M a c) ≤ K)
    (hfit : Fits w (F + bodyAlloc (FinEnum.card β) K)) :
    ∃ z, ExecWithin w bodyA y z (timeA (FinEnum.card β) K) ∧ MidInv w M K ⟨c, hlt⟩ F y z := by
  set n := FinEnum.card β with hn
  set r := (MaxMinorFinder.bareissState M).pivotRows.length with hr
  have hinv := MaxMinorFinder.bareissState_inv M
  have hrn : r ≤ n := (bareissInv_pivotRows_length_le hinv).trans (min_le_right _ _)
  have hsz : (MaxMinorFinder.bareissMinor M).size = r := rfl
  have hAdef : bodyAlloc n K = UnitW.alloc n + GatherW.alloc n + MatVec.alloc n n K K + PlaceW.alloc n +
      VecSubW.alloc n (bits2 n K) (bits2 n K) := rfl
  have hMVa : MatVec.alloc (MaxMinorFinder.bareissMinor M).size (MaxMinorFinder.bareissMinor M).size K K ≤
      MatVec.alloc n n K K := matVec_alloc_mono hrn hrn le_rfl le_rfl
  have hMVt : MatVec.time (MaxMinorFinder.bareissMinor M).size (MaxMinorFinder.bareissMinor M).size K K ≤
      MatVec.time n n K K := matVec_time_mono hrn hrn le_rfl le_rfl
  have hGa : GatherW.alloc r ≤ GatherW.alloc n := GatherW.alloc_mono hrn
  have hGt : GatherW.time r ≤ GatherW.time n := GatherW.time_mono hrn
  have hUa : UnitW.alloc n = n + 1 := rfl
  have hGa' : GatherW.alloc r = r + 1 := rfl
  have hPM : PM + 1 + FinEnum.card α * n < F := hM.1
  have h1 : Fits w 1 := fits_one (by omega)
  unfold bodyA
  -- 1. the vector `δ e_c`
  wram_exec [r_pd, r_pz, ht, r_nn, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (UnitW.exec hw (x₁.comap (natBank (k := 10) (n := 128) (by norm_num)))
    (a := MaxMinorFinder.bareiss.delta M) (T := c) (n := n) (f := F)
    (by show x₁.regs uFrontier = F; subst hx₁; wram_simp [hF])
    (by show x₁.regs uTt = c; subst hx₁; wram_simp [ht])
    (by show x₁.regs uNn = n; subst hx₁; wram_simp [r_nn])
    (by show RatAt w x₁.mem (x₁.regs uPa) _ F; rw [em₁]; subst hx₁; wram_simp [r_pd]; exact hδ)
    (by show RatAt w x₁.mem (x₁.regs uPz) 0 F; rw [em₁]; subst hx₁; wram_simp [r_pz]; exact hz)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hvec₁, hfr₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs uRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs uFrontier = F' := ⟨_, rfl⟩
  have hF₁e : F₁ = F + (n + 1) := by rw [← hF₁]; exact hfr₁
  have hvec₁' : VecAt w y₁.mem F (fun i : Fin n => if (i : ℕ) = c then MaxMinorFinder.bareiss.delta M else 0) F₁ :=
    hF₁ ▸ hvec₁
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have k₁ : ∀ q : Fin 128, 103 ≤ q.val → y₁.regs q = y.regs q := fun q hq => by
    rw [hout₁ q (natBank_ne _ (by omega))]
    have n₁ : q ≠ uPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ uPz := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ uTt := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ uNn := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ uFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have s₁pm : y₁.regs pm = PM := by rw [k₁ pm (by decide), r_pm]
  have s₁one : y₁.regs one = 1 := by rw [k₁ one (by decide), r_one]
  have s₁tt : y₁.regs tt = c := by rw [k₁ tt (by decide), ht]
  have s₁prow : y₁.regs prow = PR := by rw [k₁ prow (by decide), r_prow]
  have s₁nn : y₁.regs nn = n := by rw [k₁ nn (by decide), r_nn]
  have s₁rr : y₁.regs rr = r := by rw [k₁ rr (by decide), r_rr]
  -- 2. the column `M[I, c]`
  have hfs₁ : Fits w (PM + 1) := hfit.of_le (by omega)
  have hfs₂ : Fits w (PM + 1 + c) := hfit.of_le (by omega)
  wram_exec [hr₁, hF₁, s₁pm, s₁one, s₁tt, s₁prow, s₁nn, s₁rr]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hrw₁ : WordsAt y₁.mem PR (MaxMinorFinder.bareissState M).pivotRows F₁ :=
    (hrw.mono_mem hm₁).mono (by omega)
  have hrowlt : ∀ l < r, (MaxMinorFinder.bareissState M).pivotRows.getD l 0 < FinEnum.card α := fun l hl => by
    rw [List.getD_eq_getElem _ _ hl]
    exact hinv.row_lt _ (List.getElem_mem _)
  have haddrf : ∀ l < r, PM + 1 + c + (MaxMinorFinder.bareissState M).pivotRows.getD l 0 * n + 1 < F := by
    intro l hl
    have h₁ := hrowlt l hl
    have h₂ : ((MaxMinorFinder.bareissState M).pivotRows.getD l 0 + 1) * n ≤ FinEnum.card α * n :=
      Nat.mul_le_mul_right n h₁
    rw [Nat.succ_mul] at h₂
    omega
  have haddr : ∀ l < r, PM + 1 + c + (MaxMinorFinder.bareissState M).pivotRows.getD l 0 * n + 1 < F₁ :=
    fun l hl => by have := haddrf l hl; omega
  wram_call (GatherW.exec hw (x₂.comap (natBank (k := 12) (n := 128) (by norm_num)))
    (idx := (MaxMinorFinder.bareissState M).pivotRows) (S := PM + 1 + c) (St := n) (n := r) (H := r) (f := F₁)
    (by show x₂.regs gFrontier = F₁; subst hx₂; wram_simp [hF₁])
    (by show x₂.regs gSrc = PM + 1 + c; subst hx₂; wram_simp [s₁pm, s₁one, s₁tt])
    (by show x₂.regs gStride = n; subst hx₂; wram_simp [s₁nn])
    (by show x₂.regs gLen = r; subst hx₂; wram_simp [s₁rr])
    (by show x₂.regs gHdr = r; subst hx₂; wram_simp [s₁rr])
    (by show WordsAt x₂.mem (x₂.regs gPidx) _ F₁; rw [em₂]; subst hx₂; wram_simp [s₁prow]; exact hrw₁)
    le_rfl haddr (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hhdr₂, hcells₂, hfr₂, hmem₂, -, -, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs gRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs gFrontier = F' := ⟨_, rfl⟩
  have hF₂e : F₂ = F₁ + (r + 1) := by rw [← hF₂]; exact hfr₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have k₂ : ∀ q : Fin 128, 103 ≤ q.val → q ≠ pa → q ≠ frontier → y₂.regs q = y.regs q := fun q hq n₇ n₈ => by
    rw [hout₂ q (natBank_ne _ (by omega))]
    have n₁ : q ≠ gSrc := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ gPidx := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ gStride := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ gLen := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ gHdr := RatVec.fin_ne_of_lt hq (by decide)
    have n₆ : q ≠ gFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
    exact k₁ q hq
  have p₂pa : y₂.regs pa = F := by
    rw [hout₂ pa (natBank_ne _ (by decide))]; subst hx₂; wram_simp [hr₁]
  -- the column as a vector
  have hcol : VecAt w y₂.mem F₁ (colU M ⟨c, hlt⟩) F₂ := by
    refine ⟨by omega, hhdr₂, fun l => ?_⟩
    have hl := l.2
    have hrl : (FinEnum.equiv ((MaxMinorFinder.bareissMinor M).rows l) : ℕ) =
        (MaxMinorFinder.bareissState M).pivotRows.getD l 0 := by
      rw [MaxMinorFinder.val_equiv_bareissMinor_rows, List.getD_eq_getElem]
    have he := fmatAt_entry hM ((MaxMinorFinder.bareissMinor M).rows l) (FinEnum.equiv.symm ⟨c, hlt⟩)
    rw [hrl, Equiv.apply_symm_apply] at he
    have ha := haddrf l hl
    rw [hcells₂ l hl, em₂, hm₁ _ (by omega),
      show PM + 1 + c + (MaxMinorFinder.bareissState M).pivotRows.getD l 0 * n + 1 =
        PM + 2 + ((MaxMinorFinder.bareissState M).pivotRows.getD l 0 * n + c) by ring]
    exact ((he.mono_mem fun a ha' => by rw [hm₂ a (by omega), hm₁ a (by omega)]).mono (by omega))
  have s₂padj : y₂.regs padj = PA := by rw [k₂ padj (by decide) (by decide) (by decide), r_pa]
  have s₂beta : y₂.regs beta = radix w := by rw [k₂ beta (by decide) (by decide) (by decide), r_beta]
  have s₂half : y₂.regs half = w / 2 := by rw [k₂ half (by decide) (by decide) (by decide), r_half]
  have hadj₂ : MatAt w y₂.mem PA (adjS M) F₂ :=
    RatVec.matAt_mono (hadj.mono_mem fun a ha => by rw [hm₂ a (by omega), hm₁ a ha]) (by omega)
  -- 3. `v = adj S *ᵥ M[I, c]`
  wram_exec [hr₂, hF₂, s₂padj, s₂beta, s₂half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (MatVec.exec hw (x₃.comap (natBank (k := 103) (n := 128) (by norm_num)))
    (M := adjS M) (v := colU M ⟨c, hlt⟩) (f := F₂) (β := K) (ℓ := K)
    (by show x₃.regs mBeta = radix w; subst hx₃; wram_simp [s₂beta])
    (by show x₃.regs mHalf = w / 2; subst hx₃; wram_simp [s₂half])
    (by show x₃.regs mFrontier = F₂; subst hx₃; wram_simp [hF₂])
    (by show MatAt w x₃.mem (x₃.regs mPm) _ F₂; rw [em₃]; subst hx₃; wram_simp [s₂padj]; exact hadj₂)
    (by show VecAt w x₃.mem (x₃.regs mPx) _ F₂; rw [em₃]; subst hx₃; wram_simp [hr₂]; exact hcol)
    hadjb (fun i j => (iqs_ratDigits_le_ratBits hw _).trans (hadjb i j))
    (fun j => hMb _ _) (fun j => (iqs_ratDigits_le_ratBits hw _).trans (hMb _ _))
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hres₃, hvec₃, -, hhi₃, hmem₃, -, -, -, -⟩, hout₃⟩
  have hr₃ : y₃.regs mRes = F₂ := hres₃
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs mFrontier = F' := ⟨_, rfl⟩
  have hvec₃' : VecAt w y₃.mem F₂ (adjS M *ᵥ colU M ⟨c, hlt⟩) F₃ := hF₃ ▸ hvec₃
  have hhi₃' : F₃ ≤ F₂ + MatVec.alloc (MaxMinorFinder.bareissMinor M).size (MaxMinorFinder.bareissMinor M).size K K :=
    hF₃ ▸ hhi₃
  have hlo₃ : F₂ < F₃ := by have := hvec₃'.1; omega
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have k₃ : ∀ q : Fin 128, 103 ≤ q.val → q ≠ pa → q ≠ pu → q ≠ frontier → y₃.regs q = y.regs q :=
      fun q hq n₈ n₆ n₇ => by
    rw [hout₃ q (natBank_ne _ hq)]
    have n₁ : q ≠ mPm := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ mPx := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ mBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ mHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ mFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
    exact k₂ q hq n₈ n₇
  have p₃pa : y₃.regs pa = F := by
    rw [hout₃ pa (natBank_ne _ (by decide))]; subst hx₃; wram_simp [p₂pa]
  have hm₃₁ : ∀ a < F₁, y₃.mem a = y₁.mem a := fun a ha => by rw [hm₃ a (by omega), hm₂ a ha]
  have hua : VecAt w y₃.mem F (fun i : Fin n => if (i : ℕ) = c then MaxMinorFinder.bareiss.delta M else 0) F₁ :=
    hvec₁'.mono_mem hm₃₁
  have hm₃y : ∀ a < F, y₃.mem a = y.mem a := fun a ha => by
    rw [hm₃ a (by omega), hm₂ a (by omega), hm₁ a ha]
  wram_exec [hr₃, hF₃]
  refine ⟨by unfold timeA; rw [← hn]; omega, fun q hq n₁ n₂ n₃ n₄ => ?_, by wram_simp [p₃pa], by wram_simp; omega,
    by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact hm₃y a ha, ?_, ?_⟩
  · wram_simp
    exact k₃ q hq n₁ n₂ n₄
  · wram_simp
    rw [hF₁e] at hua
    exact hua
  · wram_simp
    rw [hF₂e, hF₁e] at hvec₃'
    exact hvec₃'

/-- The state after a column `c` (the second half), from the data `y` at its start (frontier `F`): the registers other
than the scratch, the counter `c + 1`, the frontier, and the memory: a memory `m₅` that agrees with `y` below `F`, with
the vector `kerVec M c` above `F₄ ≥ F`, and the slot `c` pointing to it. -/
def EndInv (w : ℕ) (M : Matrix α β ℚ) (K f : ℕ) (c : Fin (FinEnum.card β)) (F : ℕ) (y z : Data 128) : Prop :=
  (∀ q : Fin 128, 103 ≤ q.val → q ≠ pa → q ≠ pu → q ≠ pv → q ≠ pb → q ≠ pzv → q ≠ frontier → q ≠ t → q ≠ tt →
    z.regs q = y.regs q) ∧ z.regs tt = c + 1 ∧ F < z.regs frontier ∧
    z.regs frontier ≤ F + bodyAlloc (FinEnum.card β) K ∧
    ∃ m₅ : ℕ → ℕ, ∃ F₄, (∀ a < F, m₅ a = y.mem a) ∧ F ≤ F₄ ∧
      z.mem = Function.update m₅ (f + 6 + FinEnum.card β + 2 + c) F₄ ∧
      VecAbove w m₅ F₄ (kerVec M c) (z.regs frontier)

omit [DecidableEq α] [DecidableEq β] in
set_option maxHeartbeats 1000000 in
/-- **The second half of a column**: `E_J v`, the difference, and the slot. -/
theorem bodyB_exec {w : ℕ} (hw : 2 ≤ w) (y z : Data 128) {M : Matrix α β ℚ} {K f F : ℕ}
    (c : Fin (FinEnum.card β)) (hmid : MidInv w M K c F y z)
    (r_beta : y.regs beta = radix w) (r_half : y.regs half = w / 2) (r_nn : y.regs nn = FinEnum.card β)
    (r_pz : y.regs pz = f) (r_pcp : y.regs pcp = f + 6) (r_lst : y.regs lst = f + 6 + FinEnum.card β)
    (r_one : y.regs one = 1) (r_two : y.regs two = 2) (ht : y.regs tt = c)
    (hF₀ : f + 2 * FinEnum.card β + 8 ≤ F) (hz : RatAt w y.mem f 0 F)
    (hcp : WordsAt y.mem (f + 6)
      ((List.range (FinEnum.card β)).map (iqsColPos (MaxMinorFinder.bareissState M).pivotCols)) F)
    (hMb : ∀ i j, ratBits (M i j) ≤ K) (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hadjb : ∀ a c, ratBits (adjS M a c) ≤ K) (hfit : Fits w (F + bodyAlloc (FinEnum.card β) K)) :
    ∃ z', ExecWithin w bodyB z z' (timeB (FinEnum.card β) K) ∧ EndInv w M K f c F y z' := by
  obtain ⟨k₀, p₀pa, p₀pv, hlo₀, hhi₀, hm₀, hua₀, hvec₀⟩ := hmid
  set K₂ := bits2 (FinEnum.card β) K with hK₂def
  have hinv := MaxMinorFinder.bareissState_inv M
  have hrn : (MaxMinorFinder.bareissMinor M).size ≤ (FinEnum.card β) :=
    (bareissInv_pivotRows_length_le hinv).trans (min_le_right _ _)
  have hlen : (MaxMinorFinder.bareissState M).pivotCols.length = (MaxMinorFinder.bareissMinor M).size :=
    hinv.len_eq.symm
  have hAdef : bodyAlloc (FinEnum.card β) K = UnitW.alloc (FinEnum.card β) + GatherW.alloc (FinEnum.card β) + MatVec.alloc (FinEnum.card β) (FinEnum.card β) K K + PlaceW.alloc (FinEnum.card β) +
      VecSubW.alloc (FinEnum.card β) K₂ K₂ := rfl
  have hMVa : MatVec.alloc (MaxMinorFinder.bareissMinor M).size (MaxMinorFinder.bareissMinor M).size K K ≤
      MatVec.alloc (FinEnum.card β) (FinEnum.card β) K K := matVec_alloc_mono hrn hrn le_rfl le_rfl
  have hGa : GatherW.alloc (MaxMinorFinder.bareissMinor M).size ≤ GatherW.alloc (FinEnum.card β) := GatherW.alloc_mono hrn
  have hGa' : GatherW.alloc (MaxMinorFinder.bareissMinor M).size = (MaxMinorFinder.bareissMinor M).size + 1 := rfl
  have hUa : UnitW.alloc (FinEnum.card β) = (FinEnum.card β) + 1 := rfl
  have hPa : PlaceW.alloc (FinEnum.card β) = (FinEnum.card β) + 1 := rfl
  obtain ⟨F₂, hF₂d⟩ : ∃ F', F + ((FinEnum.card β) + 1) + ((MaxMinorFinder.bareissMinor M).size + 1) = F' := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', z.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₂d, hF₃] at hlo₀ hhi₀
  rw [hF₂d] at p₀pv hvec₀
  rw [hF₃] at hvec₀
  have s₀pcp : z.regs pcp = f + 6 := by rw [k₀ pcp (by decide) (by decide) (by decide) (by decide) (by decide), r_pcp]
  have s₀pz : z.regs pz = f := by rw [k₀ pz (by decide) (by decide) (by decide) (by decide) (by decide), r_pz]
  have s₀nn : z.regs nn = (FinEnum.card β) := by rw [k₀ nn (by decide) (by decide) (by decide) (by decide) (by decide), r_nn]
  have hcp₃ : WordsAt z.mem (f + 6) ((List.range (FinEnum.card β)).map (iqsColPos (MaxMinorFinder.bareissState M).pivotCols)) F₃ :=
    (hcp.mono_mem hm₀).mono (by omega)
  have hz₃ : RatAt w z.mem f 0 F₃ := (hz.mono_mem hm₀).mono (by omega)
  -- 4. `E_J v`
  unfold bodyB
  wram_exec [p₀pv, hF₃, s₀pcp, s₀pz, s₀nn]
  refine WP.name fun x₄ hx₄ => ?_
  have em₄ : x₄.mem = z.mem := by subst hx₄; rfl
  wram_call (PlaceW.exec hw (x₄.comap (natBank (k := 12) (n := 128) (by norm_num)))
    (cols := (MaxMinorFinder.bareissState M).pivotCols) (r := (MaxMinorFinder.bareissMinor M).size) (n := FinEnum.card β)
    (f := F₃) (v := adjS M *ᵥ colU M c)
    (by show x₄.regs plFrontier = F₃; subst hx₄; wram_simp [hF₃])
    (by show x₄.regs plNn = (FinEnum.card β); subst hx₄; wram_simp [s₀nn])
    (by show WordsAt x₄.mem (x₄.regs plPcp) _ F₃; rw [em₄]; subst hx₄; wram_simp [s₀pcp]; exact hcp₃)
    (by show VecAt w x₄.mem (x₄.regs plSrc) _ F₃; rw [em₄]; subst hx₄; wram_simp [p₀pv]; exact hvec₀)
    hlen
    (by show RatAt w x₄.mem (x₄.regs plPz) 0 F₃; rw [em₄]; subst hx₄; wram_simp [s₀pz]; exact hz₃)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₄ ⟨⟨hres₄, hvec₄, hfr₄, hmem₄, -, -, -, -⟩, hout₄⟩
  have hr₄ : y₄.regs plRes = F₃ := hres₄
  obtain ⟨F₄, hF₄⟩ : ∃ F', y₄.regs plFrontier = F' := ⟨_, rfl⟩
  have hF₄e : F₄ = F₃ + ((FinEnum.card β) + 1) := by rw [← hF₄]; exact hfr₄
  have hvec₄' : VecAt w y₄.mem F₃
      (fun i : Fin (FinEnum.card β) => placeFn (MaxMinorFinder.bareissState M).pivotCols (adjS M *ᵥ colU M c) i) F₄ :=
    hF₄ ▸ hvec₄
  have hm₄ : ∀ a < F₃, y₄.mem a = z.mem a := fun a ha => by rw [hmem₄ a ha, em₄]
  have k₄ : ∀ q : Fin 128, 103 ≤ q.val → q ≠ pa → q ≠ pu → q ≠ pv → q ≠ frontier → y₄.regs q = y.regs q :=
      fun q hq n₈ n₆ n₉ n₇ => by
    rw [hout₄ q (natBank_ne _ (by omega))]
    have n₁ : q ≠ plPcp := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ plSrc := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ plPz := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ plNn := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ plFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₄; wram_simp
    exact k₀ q hq n₈ n₆ n₉ n₇
  have p₄pa : y₄.regs pa = F := by
    rw [hout₄ pa (natBank_ne _ (by decide))]; subst hx₄; wram_simp [p₀pa]
  have s₄beta : y₄.regs beta = radix w := by
    rw [k₄ beta (by decide) (by decide) (by decide) (by decide) (by decide), r_beta]
  have s₄half : y₄.regs half = w / 2 := by
    rw [k₄ half (by decide) (by decide) (by decide) (by decide) (by decide), r_half]
  have hua : VecAt w y₄.mem F (fun i : Fin (FinEnum.card β) => if (i : ℕ) = c then MaxMinorFinder.bareiss.delta M else 0) F₄ :=
    RatVec.vecAt_mono (hua₀.mono_mem fun a ha => hm₄ a (by omega)) (by omega)
  -- sizes of the two vectors
  have hK₂ : K ≤ K₂ ∧ 2 ≤ K₂ ∧ 4 * K * (MaxMinorFinder.bareissMinor M).size + 3 ≤ K₂ ∧
      (4 * K + 1) * (MaxMinorFinder.bareissMinor M).size + 2 ≤ K₂ := bits2_facts hrn
  have hvsz := iqs_sizes_mulVec hw (adjS M) (colU M c) hadjb (fun l => hMb _ _)
  have hub : ∀ i : Fin (FinEnum.card β), ratBits (if (i : ℕ) = c then MaxMinorFinder.bareiss.delta M else 0) ≤ K₂ ∧
      ratDigits w (if (i : ℕ) = c then MaxMinorFinder.bareiss.delta M else 0) ≤ K₂ := by
    intro i
    split_ifs
    · exact ⟨hδb.trans hK₂.1, (iqs_ratDigits_le_ratBits hw _).trans (hδb.trans hK₂.1)⟩
    · exact ⟨by rw [iqs_ratBits_zero]; exact hK₂.2.1,
        (iqs_ratDigits_le_ratBits hw _).trans (by rw [iqs_ratBits_zero]; exact hK₂.2.1)⟩
  have hvb : ∀ i : Fin (FinEnum.card β),
      ratBits (placeFn (MaxMinorFinder.bareissState M).pivotCols (adjS M *ᵥ colU M c) i) ≤ K₂ ∧
      ratDigits w (placeFn (MaxMinorFinder.bareissState M).pivotCols (adjS M *ᵥ colU M c) i) ≤ K₂ :=
    fun i => placeFn_sizes hw _ _ hK₂.2.1 hK₂.2.1 (fun k => (hvsz k).1.trans hK₂.2.2.1)
      (fun k => (hvsz k).2.trans hK₂.2.2.2) i
  -- 5. the difference
  wram_exec [hr₄, hF₄, p₄pa, s₄beta, s₄half]
  refine WP.name fun x₅ hx₅ => ?_
  have em₅ : x₅.mem = y₄.mem := by subst hx₅; rfl
  wram_call (VecSubW.exec hw (x₅.comap (natBank (k := 89) (n := 128) (by norm_num)))
    (u := fun i : Fin (FinEnum.card β) => if (i : ℕ) = c then MaxMinorFinder.bareiss.delta M else 0)
    (v := fun i : Fin (FinEnum.card β) => placeFn (MaxMinorFinder.bareissState M).pivotCols (adjS M *ᵥ colU M c) i)
    (f := F₄) (β := K₂) (ℓ := K₂)
    (by show x₅.regs sBeta = radix w; subst hx₅; wram_simp [s₄beta])
    (by show x₅.regs sHalf = w / 2; subst hx₅; wram_simp [s₄half])
    (by show x₅.regs sFrontier = F₄; subst hx₅; wram_simp [hF₄])
    (by show VecAt w x₅.mem (x₅.regs sPa) _ F₄; rw [em₅]; subst hx₅; wram_simp [p₄pa]; exact hua)
    (by show VecAt w x₅.mem (x₅.regs sPb) _ F₄; rw [em₅]; subst hx₅; wram_simp [hr₄]; exact hvec₄')
    (fun i => (hub i).1) (fun i => (hub i).2) (fun i => (hvb i).1) (fun i => (hvb i).2)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₅ ⟨⟨hres₅, hvec₅, habove₅, hhi₅, hmem₅, -, -, -, -⟩, hout₅⟩
  have hr₅ : y₅.regs sRes = F₄ := hres₅
  obtain ⟨F₅, hF₅⟩ : ∃ F', y₅.regs sFrontier = F' := ⟨_, rfl⟩
  have hnew : VecAbove w y₅.mem F₄ (kerVec M c) F₅ := ⟨hF₅ ▸ hvec₅, habove₅⟩
  have hhi₅' : F₅ ≤ F₄ + VecSubW.alloc (FinEnum.card β) K₂ K₂ := hF₅ ▸ hhi₅
  have hlo₅ : F₄ < F₅ := by have := hnew.1.1; omega
  have hm₅ : ∀ a < F₄, y₅.mem a = y₄.mem a := fun a ha => by rw [hmem₅ a ha, em₅]
  have hm₅y : ∀ a < F, y₅.mem a = y.mem a := fun a ha => by
    rw [hm₅ a (by omega), hm₄ a (by omega), hm₀ a ha]
  have k₅ : ∀ q : Fin 128, 103 ≤ q.val → q ≠ pa → q ≠ pu → q ≠ pv → q ≠ pb → q ≠ frontier →
      y₅.regs q = y.regs q := fun q hq n₈ n₆ n₉ n₁₀ n₇ => by
    rw [hout₅ q (natBank_ne _ (by omega))]
    have n₁ : q ≠ sPa := RatVec.fin_ne_of_lt hq (by decide)
    have n₂ : q ≠ sPb := RatVec.fin_ne_of_lt hq (by decide)
    have n₃ : q ≠ sBeta := RatVec.fin_ne_of_lt hq (by decide)
    have n₄ : q ≠ sHalf := RatVec.fin_ne_of_lt hq (by decide)
    have n₅ : q ≠ sFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₅; wram_simp
    exact k₄ q hq n₈ n₆ n₉ n₇
  have s₅lst : y₅.regs lst = f + 6 + (FinEnum.card β) := by
    rw [k₅ lst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_lst]
  have s₅two : y₅.regs two = 2 := by
    rw [k₅ two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_two]
  have s₅one : y₅.regs one = 1 := by
    rw [k₅ one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_one]
  have s₅tt : y₅.regs tt = c := by
    rw [k₅ tt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ht]
  have hc := c.2
  have hfa : Fits w (f + 6 + (FinEnum.card β) + 2) := hfit.of_le (by omega)
  have hfb : Fits w (f + 6 + (FinEnum.card β) + 2 + c) := hfit.of_le (by omega)
  have hfc : Fits w (c + 1) := hfit.of_le (by omega)
  wram_exec [hr₅, hF₅, s₅lst, s₅two, s₅tt, s₅one]
  refine ⟨by unfold timeB; rw [← hK₂def]; omega, fun q hq n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ => ?_, by wram_simp,
    by wram_simp; omega, by wram_simp; omega, y₅.mem, F₄, hm₅y, by omega, by wram_simp, by wram_simp; exact hnew⟩
  wram_simp
  exact k₅ q hq n₁ n₂ n₃ n₄ n₆

omit [DecidableEq α] [DecidableEq β] in
/-- **One column.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) {M : Matrix α β ℚ} {K PM PS PD PA PR f : ℕ} {mem₀ : ℕ → ℕ}
    (hM₀ : FMatAt w mem₀ PM M f) (hst₀ : BareissStateAt w mem₀ PS (MaxMinorFinder.bareissState M) f)
    (hPR : mem₀ (PS + 3) = PR) (hδ₀ : RatAt w mem₀ PD (MaxMinorFinder.bareiss.delta M) f)
    (hadj₀ : MatAt w mem₀ PA (adjS M) f) (hz₀ : RatAt w mem₀ f 0 (f + 6))
    (hcp₀ : WordsAt mem₀ (f + 6)
      ((List.range (FinEnum.card β)).map (iqsColPos (MaxMinorFinder.bareissState M).pivotCols))
      (f + 6 + FinEnum.card β))
    (hMb : ∀ i j, ratBits (M i j) ≤ K) (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hadjb : ∀ a c, ratBits (adjS M a c) ≤ K)
    (hfit : Fits w (f + 2 * FinEnum.card β + 8 + FinEnum.card β * bodyAlloc (FinEnum.card β) K)) (y : Data 128)
    (hy : LInv w M PM PS PD PA PR f (bodyAlloc (FinEnum.card β) K) mem₀ (y.regs tt) y)
    (hlt : y.regs tt < FinEnum.card β) :
    ∃ z, ExecWithin w body y z (bodyTime (FinEnum.card β) K) ∧
      LInv w M PM PS PD PA PR f (bodyAlloc (FinEnum.card β) K) mem₀ (y.regs tt + 1) z ∧
      z.regs tt = y.regs tt + 1 := by
  obtain ⟨c, ht⟩ : ∃ c, y.regs tt = c := ⟨_, rfl⟩
  rw [ht] at hy hlt ⊢
  obtain ⟨r_pm, r_pst, r_pd, r_pa, r_beta, r_half, r_nn, r_rr, r_prow, r_pz, r_pcp, r_lst, r_one, r_two, hF0, hF1,
    hmem, hslots⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF0 hF1 hslots
  obtain ⟨-, -, -, -, -, hrows, -, -⟩ := hst₀
  rw [hPR] at hrows
  have hAt : F + bodyAlloc (FinEnum.card β) K ≤
      f + 2 * FinEnum.card β + 8 + FinEnum.card β * bodyAlloc (FinEnum.card β) K := by
    have : (c + 1) * bodyAlloc (FinEnum.card β) K ≤ FinEnum.card β * bodyAlloc (FinEnum.card β) K :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul] at this
    omega
  have hmf : ∀ a < f, y.mem a = mem₀ a := fun a ha => hmem a (by omega)
  have hδ : RatAt w y.mem PD (MaxMinorFinder.bareiss.delta M) F := (hδ₀.mono_mem hmf).mono (by omega)
  have hz : RatAt w y.mem f 0 F := (hz₀.mono_mem fun a ha => hmem a (by omega)).mono (by omega)
  have hM : FMatAt w y.mem PM M F := (hM₀.mono_mem hmf).mono (by omega)
  have hadj : MatAt w y.mem PA (adjS M) F := RatVec.matAt_mono (hadj₀.mono_mem hmf) (by omega)
  have hcp : WordsAt y.mem (f + 6)
      ((List.range (FinEnum.card β)).map (iqsColPos (MaxMinorFinder.bareissState M).pivotCols)) F :=
    (hcp₀.mono_mem fun a ha => hmem a (by omega)).mono (by omega)
  have hrw : WordsAt y.mem PR (MaxMinorFinder.bareissState M).pivotRows F := (hrows.mono_mem hmf).mono (by omega)
  obtain ⟨z, hA, hmid⟩ := bodyA_exec hw y hlt r_pm r_pd r_pa r_beta r_half r_nn r_rr r_prow r_pz r_one ht hF
    hM hδ hz hadj hrw hMb hadjb (hfit.of_le hAt)
  obtain ⟨z', hB, hregs, htt, hfr₁, hfr₂, m₅, F₄, hm₅, hF₄, hzm, hnew⟩ := bodyB_exec hw y z ⟨c, hlt⟩ hmid
    r_beta r_half r_nn r_pz r_pcp r_lst r_one r_two ht hF0 hz hcp hMb hδb hadjb (hfit.of_le hAt)
  have kz : ∀ q : Fin 128, 103 ≤ q.val → q ≠ pa → q ≠ pu → q ≠ pv → q ≠ pb → q ≠ pzv → q ≠ frontier → q ≠ t →
      q ≠ tt → z'.regs q = y.regs q := hregs
  replace hzm : z'.mem = Function.update m₅ (f + 6 + FinEnum.card β + 2 + c) F₄ := hzm
  replace htt : z'.regs tt = c + 1 := htt
  refine ⟨z', ExecWithin.seq hA hB, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩,
    htt⟩
  · rw [kz pm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_pm]
  · rw [kz pst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_pst]
  · rw [kz pdelta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_pd]
  · rw [kz padj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_pa]
  · rw [kz beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_beta]
  · rw [kz half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_half]
  · rw [kz nn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_nn]
  · rw [kz rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_rr]
  · rw [kz prow (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_prow]
  · rw [kz pz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_pz]
  · rw [kz pcp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_pcp]
  · rw [kz lst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_lst]
  · rw [kz one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_one]
  · rw [kz two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r_two]
  · have : (c + 1) * bodyAlloc (FinEnum.card β) K = c * bodyAlloc (FinEnum.card β) K + bodyAlloc (FinEnum.card β) K :=
      Nat.succ_mul _ _
    omega
  · intro a ha
    rw [hzm, Function.update_of_ne (by omega), hm₅ a (by omega), hmem a ha]
  · intro t' ht'
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht'' | ht''
    · obtain ⟨hv', hb'⟩ := hslots t' ht''
      have hc : z'.mem (f + 6 + FinEnum.card β + 2 + t') = y.mem (f + 6 + FinEnum.card β + 2 + t') := by
        rw [hzm, Function.update_of_ne (by omega), hm₅ _ (by omega)]
      have hp : f + 6 + FinEnum.card β + 2 + c < y.mem (f + 6 + FinEnum.card β + 2 + t') := by omega
      rw [hc, hzm]
      exact ⟨VecAbove.update_below ((hv'.mono_mem hm₅).mono (by omega)) hp, hb'⟩
    · have he : t' = ⟨c, hlt⟩ := Fin.ext ht''
      subst he
      have hc : z'.mem (f + 6 + FinEnum.card β + 2 + c) = F₄ := by rw [hzm, Function.update_self]
      rw [hc, hzm]
      exact ⟨VecAbove.update_below hnew (by omega), by omega⟩

/-- The length of the kernel list is `card β`. -/
theorem kerList_length (M : Matrix α β ℚ) : (MaxMinorFinder.bareiss.kerList M).length = FinEnum.card β := by
  rw [MaxMinorFinder.kerList, List.length_map, finEnum_length_toList]

/-! ### The program -/

set_option maxHeartbeats 1000000 in
/-- **The kernel list of the Bareiss finder on the word RAM.** For `w ≥ 2`, a matrix `M : Matrix α β ℚ` at `pm`
(`FMatAt`), the final state of the Bareiss finder on `M` at `pst` (`BareissStateAt`), `δ = bareiss.delta M` at `pdelta`
(`RatAt`) and the adjugate `adj S` of the maximal minor `S = M[I, J]` at `padj` (`MatAt`), all below the frontier `f`,
every entry of `M`, `δ` and `adj S` of at most `K` bits, the radix in `beta`, `w / 2` in `half`, and the largest address
`f + alloc m n K` fitting a word (`m = card α`, `n = card β`), the program writes the list
`MaxMinorFinder.bareiss.kerList M` (`FVecListAt`: `card β` vectors of length `card β`, zero vectors included) and leaves
its address in `res`, within `time m n K` instructions; all new cells lie in `[f, f + alloc m n K)`. Memory below `f`,
the radix, `half` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 128) {M : Matrix α β ℚ} {K f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : FMatAt w x.mem (x.regs pm) M f)
    (hst : BareissStateAt w x.mem (x.regs pst) (MaxMinorFinder.bareissState M) f)
    (hδ : RatAt w x.mem (x.regs pdelta) (MaxMinorFinder.bareiss.delta M) f)
    (hadj : MatAt w x.mem (x.regs padj)
      (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate f)
    (hMb : ∀ i j, ratBits (M i j) ≤ K) (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hadjb : ∀ a c,
      ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ K)
    (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) K)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) K) ∧
      FVecListAt w y.mem (y.regs res) (MaxMinorFinder.bareiss.kerList M) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (FinEnum.card α) (FinEnum.card β) K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pm = x.regs pm ∧ y.regs pst = x.regs pst ∧ y.regs pdelta = x.regs pdelta ∧
      y.regs padj = x.regs padj := by
  obtain ⟨PM, hPM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ p, x.regs pdelta = p := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs padj = p := ⟨_, rfl⟩
  rw [hPM] at hM ⊢
  rw [hPS] at hst ⊢
  rw [hPD] at hδ ⊢
  rw [hPA] at hadj ⊢
  have hinv := MaxMinorFinder.bareissState_inv M
  have hrn : (MaxMinorFinder.bareissState M).pivotRows.length ≤ FinEnum.card β :=
    (bareissInv_pivotRows_length_le hinv).trans (min_le_right _ _)
  have hal : alloc (FinEnum.card α) (FinEnum.card β) K =
      2 * FinEnum.card β + 8 + FinEnum.card β * bodyAlloc (FinEnum.card β) K := rfl
  rw [hal] at hfit ⊢
  unfold program
  refine WP.exists_execWithin (WP.seq ?_)
  wram_call (setup_exec hw x (M := M) hf (by rw [hPM]; exact hM) (by rw [hPS]; exact hst) (hfit.of_le (by omega)))
    with x₁ ⟨s_one, s_two, s_nn, s_rr, s_prow, s_pz, s_pcp, s_lst, s_fr, s_z, s_cp, s_L0, s_L1, s_mem, s_pm, s_pst,
      s_pd, s_pa, s_beta, s_half⟩
  wram_exec
  refine WP.name fun x₂ hx₂ => ?_
  have e_mem : x₂.mem = x₁.mem := by subst hx₂; rfl
  have e_tt : x₂.regs tt = 0 := by subst hx₂; wram_simp
  have e_r : ∀ q : Fin 128, q ≠ tt → x₂.regs q = x₁.regs q := fun q hq => by subst hx₂; wram_simp
  -- the static data in the memory after the setup
  have hmf : ∀ a < f, x₂.mem a = x.mem a := fun a ha => by rw [e_mem, s_mem a ha]
  have hM₀ : FMatAt w x₂.mem PM M f := hM.mono_mem hmf
  have hst₀ : BareissStateAt w x₂.mem PS (MaxMinorFinder.bareissState M) f := hst.mono_mem hmf
  have hPR : x₂.mem (PS + 3) = x.mem (PS + 3) := hmf _ (by have := hst.1; omega)
  have hδ₀ : RatAt w x₂.mem PD (MaxMinorFinder.bareiss.delta M) f := hδ.mono_mem hmf
  have hadj₀ : MatAt w x₂.mem PA (adjS M) f := hadj.mono_mem hmf
  have hz₀ : RatAt w x₂.mem f 0 (f + 6) := by rw [e_mem]; exact s_z
  have hcp₀ : WordsAt x₂.mem (f + 6)
      ((List.range (FinEnum.card β)).map (iqsColPos (MaxMinorFinder.bareissState M).pivotCols))
      (f + 6 + FinEnum.card β) := by rw [e_mem]; exact s_cp
  have hI₀ : LInv w M PM PS PD PA (x.mem (PS + 3)) f (bodyAlloc (FinEnum.card β) K) x₂.mem (x₂.regs tt) x₂ := by
    rw [e_tt]
    refine ⟨by rw [e_r pm (by decide), s_pm, hPM], by rw [e_r pst (by decide), s_pst, hPS],
      by rw [e_r pdelta (by decide), s_pd, hPD], by rw [e_r padj (by decide), s_pa, hPA],
      by rw [e_r beta (by decide), s_beta, hbeta], by rw [e_r half (by decide), s_half, hhalf],
      by rw [e_r nn (by decide), s_nn], by rw [e_r rr (by decide), s_rr], by rw [e_r prow (by decide), s_prow, hPS],
      by rw [e_r pz (by decide), s_pz], by rw [e_r pcp (by decide), s_pcp], by rw [e_r lst (by decide), s_lst],
      by rw [e_r one (by decide), s_one], by rw [e_r two (by decide), s_two],
      by rw [e_r frontier (by decide), s_fr], by rw [e_r frontier (by decide), s_fr]; omega,
      fun a _ => rfl, fun t' ht' => absurd ht' (Nat.not_lt_zero _)⟩
  obtain ⟨y, hrun, hyI, -⟩ := ExecWithin.loop_count (index := tt) (limit := nn) (N := FinEnum.card β)
    (T := bodyTime (FinEnum.card β) K) (body := body)
    (LInv w M PM PS PD PA (x.mem (PS + 3)) f (bodyAlloc (FinEnum.card β) K) x₂.mem)
    (fun z hz => hz.2.2.2.2.2.2.1)
    (body_exec hw hM₀ hst₀ hPR hδ₀ hadj₀ hz₀ hcp₀ hMb hδb hadjb (hfit.of_le (by omega))) (by omega) hI₀
  rw [e_tt, Nat.sub_zero] at hrun
  refine WP.of_execWithin hrun ?_
  obtain ⟨y_pm, y_pst, y_pd, y_pa, y_beta, y_half, -, -, -, -, -, y_lst, -, -, hF0, hF1, ymem, yslots⟩ := hyI
  have hct := ColPosW.time_mono (n := FinEnum.card β) le_rfl hrn
  have hfin : FVecListAt w y.mem (f + 6 + FinEnum.card β) (MaxMinorFinder.bareiss.kerList M) (y.regs frontier) := by
    have hlen := kerList_length M
    refine ⟨by omega, ?_, ?_, fun j => ?_⟩
    · rw [ymem _ (by omega), e_mem, s_L0, hlen]
    · rw [ymem _ (by omega), e_mem, s_L1]
    · have hj : (j : ℕ) < FinEnum.card β := by have := j.2; omega
      obtain ⟨hv, -⟩ := yslots ⟨j, hj⟩ hj
      have e : (MaxMinorFinder.bareiss.kerList M).get j ∘ FinEnum.equiv.symm = kerVec M ⟨j, hj⟩ :=
        kerList_get_comp M ⟨j, hj⟩ j.2
      show VecAt w y.mem _ ((MaxMinorFinder.bareiss.kerList M).get j ∘ FinEnum.equiv.symm) _
      rw [e]
      exact hv.1
  wram_exec [y_lst]
  refine ⟨by unfold time; omega, by wram_simp; exact hfin, by wram_simp; omega, by wram_simp; omega, fun a ha => ?_,
    by wram_simp [y_beta], by wram_simp [y_half], by wram_simp [y_pm], by wram_simp [y_pst], by wram_simp [y_pd],
    by wram_simp [y_pa]⟩
  wram_simp
  rw [ymem a (by omega), e_mem, s_mem a ha]

/-- **The kernel list on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 128 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {M : Matrix α β ℚ} {K f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hM : FMatAt w x.mem (x.regs (g pm)) M f)
    (hst : BareissStateAt w x.mem (x.regs (g pst)) (MaxMinorFinder.bareissState M) f)
    (hδ : RatAt w x.mem (x.regs (g pdelta)) (MaxMinorFinder.bareiss.delta M) f)
    (hadj : MatAt w x.mem (x.regs (g padj))
      (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate f)
    (hMb : ∀ i j, ratBits (M i j) ≤ K) (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hadjb : ∀ a c,
      ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ K)
    (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (FinEnum.card α) (FinEnum.card β) K) ∧
      FVecListAt w y.mem (y.regs (g res)) (MaxMinorFinder.bareiss.kerList M) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc (FinEnum.card α) (FinEnum.card β) K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pm) = x.regs (g pm) ∧ y.regs (g pst) = x.regs (g pst) ∧ y.regs (g pdelta) = x.regs (g pdelta) ∧
      y.regs (g padj) = x.regs (g padj) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hM hst hδ hadj hMb hδb hadjb hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end Exec

end KerListW

end ShortestVectorLIP.WordRAM.IqsW
