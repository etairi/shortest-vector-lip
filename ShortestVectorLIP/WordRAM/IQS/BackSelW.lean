import ShortestVectorLIP.WordRAM.IQS.PathMapW
import ShortestVectorLIP.WordRAM.IQS.PreSpan
import ShortestVectorLIP.WordRAM.IQS.BlowupPencil

/-!
# [IQS18] on the word RAM: the backward selection of the rank increment, I

Line 9 of [IQS17] Algorithm 2 (`backwardSelect` in `ShrunkSubspace/IQS/RankIncrement.lean`) chooses, backwards from
the exit index `ℓ` of the second Wong sequence, members `C_ℓ, …, C₁` of the blow-up family `A = blowup B d`: at level
`i` (from `ℓ - 1` down to `0`), with the suffix `cs` chosen so far, the first member `y` (in the enumeration of the
indices `Fin p × Fin d × Fin d`) with `pathMap (y :: cs) W_i ⊄ im A₀`, tested on the spanning list
`pathMapGens (y :: cs) (wongGens i)`. This module and `BackSelW2.lean` run it on the word RAM (`BackSelW`, 202
registers). This module holds the registers, the program, the costs, the Level-F form of one level (`candTest`,
`backwardSelect_succ_of_found`, `backwardSelect_succ_of_none`) and one candidate (`ibody_exec`). It proves no numbered
lemma of the paper.

## The program

The members of the Wong sequence come in a chain of lists (`ChainOf`, `WongWChain.lean`), newest first: the record at
the input address holds `wongGens (ℓ - 1)`. The result `cs` is written into a buffer of `ℓ + 1` cells at the frontier
`Q` (the cell `Q` holds `ℓ`, the member `t` the cell `Q + 1 + t`, the format `CsListAt` of `BlowupPencil.lean`), from
position `ℓ - 1` down to `0`. At level `i`, the candidate `t < card ι` is written into the cell `Q + 1 + i`, so that the
word array at `Q + 1 + i` of length `ℓ - i` holds `y :: cs`; `PathMapW` (bank `0, …, 174`) builds the list
`pathMapGens (y :: cs) (wongGens i)` and `SpanInRangeW` (bank `0, …, 151`) tests it. The first success stays in the cell;
if no candidate succeeds, the result is `none`. Writing into the buffer is safe: every structure read later lies below
it.

## Costs

For `B` of `p` matrices `m × n`, `ℓ` levels and every input number of at most `K` bits, one candidate costs at most
`iTime m n d ℓ K = PathMapW.time m n d (m d) ℓ K + SpanInRangeW.time (m d) (n d) (m d + ℓ n d) K + 40` instructions and
`iAlloc m n d ℓ K` cells, one level `oTime p m n d ℓ K = p d² (iTime m n d ℓ K + 2) + 30` instructions, and the program
`time p m n d ℓ K = ℓ (oTime p m n d ℓ K + 2) + 40` instructions and
`alloc p m n d ℓ K = ℓ p d² iAlloc m n d ℓ K + ℓ + 1 + p d² + d²` cells, with the closed forms
`time ≤ 55700000 (p + 1)(m + 1)²(n + 1)⁷(d + 1)¹¹(ℓ + 1)³(K + 1)³` and
`alloc ≤ 240100 (p + 1)(m + 1)²(n + 1)⁶(d + 1)¹⁰(ℓ + 1)³(K + 1)²`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

/-! ### Searches over an enumerated type by index -/

section Find

variable {ι : Type} [FinEnum ι]

/-- A search over an enumerated type that succeeds first at the index `t₀`. -/
theorem backSel_find?_toList_some (q : ι → Bool) {t₀ : ℕ} (h₀ : t₀ < FinEnum.card ι)
    (ht : q (FinEnum.equiv.symm ⟨t₀, h₀⟩) = true)
    (hbefore : ∀ (t' : ℕ) (h' : t' < t₀), q (FinEnum.equiv.symm ⟨t', by omega⟩) = false) :
    (FinEnum.toList ι).find? q = some (FinEnum.equiv.symm ⟨t₀, h₀⟩) := by
  rw [finEnum_find?_toList]
  have hf : (List.finRange (FinEnum.card ι)).find? (fun t => q (FinEnum.equiv.symm t)) = some ⟨t₀, h₀⟩ := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨ht, t₀, by simpa using h₀, by simp, fun j hj => ?_⟩
    have := hbefore j hj
    simp [List.getElem_finRange, this]
  rw [hf]
  rfl

/-- A search over an enumerated type that fails at every index. -/
theorem backSel_find?_toList_none (q : ι → Bool)
    (hall : ∀ (t' : ℕ) (h' : t' < FinEnum.card ι), q (FinEnum.equiv.symm ⟨t', h'⟩) = false) :
    (FinEnum.toList ι).find? q = none := by
  rw [finEnum_find?_toList]
  have hf : (List.finRange (FinEnum.card ι)).find? (fun t => q (FinEnum.equiv.symm t)) = none := by
    rw [List.find?_eq_none]
    intro x _
    have := hall x.1 x.2
    simp [this]
  rw [hf]
  rfl

end Find

/-! ### One level of the backward selection -/

section Level

variable {p m n d : ℕ}

/-- The number of members of a blow-up family: `card (Fin p × Fin d × Fin d) = p d²`. -/
theorem backSel_card_members : FinEnum.card (Fin p × Fin d × Fin d) = p * (d * d) := by
  rw [finEnum_card_prod, finEnum_card_fin, finEnum_card_fin_prod]

/-- **The test of a candidate** at level `i` with the suffix `cs`: the member `y = e⁻¹ t` is chosen iff the list
`pathMapGens (y :: cs) (wongGens i)` does not lie in `im A₀`; `false` for `t ≥ card ι`. -/
def candTest (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ) (i : ℕ)
    (cs : List (Fin p × Fin d × Fin d)) (t : ℕ) : Bool :=
  if h : t < FinEnum.card (Fin p × Fin d × Fin d) then
    !MaxMinorFinder.bareiss.spanInRange A₀ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d)
      (FinEnum.equiv.symm ⟨t, h⟩ :: cs) (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i))
  else false

/-- The test of a candidate in range. -/
theorem candTest_of_lt (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ)
    (i : ℕ) (cs : List (Fin p × Fin d × Fin d)) {t : ℕ} (h : t < FinEnum.card (Fin p × Fin d × Fin d)) :
    candTest B A₀ i cs t = !MaxMinorFinder.bareiss.spanInRange A₀ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d)
      (FinEnum.equiv.symm ⟨t, h⟩ :: cs) (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i)) := by
  rw [candTest, dite_eq_left h]

/-- **A level with a success**: if the candidate `t₀` is the first to succeed, level `i + 1` prepends `e⁻¹ t₀`. -/
theorem backwardSelect_succ_of_found (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ) (i : ℕ) (cs : List (Fin p × Fin d × Fin d)) {t₀ : ℕ}
    (h₀ : t₀ < FinEnum.card (Fin p × Fin d × Fin d)) (ht : candTest B A₀ i cs t₀ = true)
    (hbefore : ∀ t' < t₀, candTest B A₀ i cs t' = false) :
    backwardSelect MaxMinorFinder.bareiss A₀ (blowup B d) (i + 1) cs =
      backwardSelect MaxMinorFinder.bareiss A₀ (blowup B d) i (FinEnum.equiv.symm ⟨t₀, h₀⟩ :: cs) := by
  have hf : (FinEnum.toList (Fin p × Fin d × Fin d)).find?
      (fun y => !MaxMinorFinder.bareiss.spanInRange A₀ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) (y :: cs)
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i))) = some (FinEnum.equiv.symm ⟨t₀, h₀⟩) := by
    refine backSel_find?_toList_some _ h₀ ?_ fun t' h' => ?_
    · rw [← candTest_of_lt B A₀ i cs h₀]; exact ht
    · rw [← candTest_of_lt B A₀ i cs (by omega)]; exact hbefore t' h'
  rw [backwardSelect, hf]

/-- **A level without success**: if no candidate succeeds, the selection fails. -/
theorem backwardSelect_succ_of_none (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ) (i : ℕ) (cs : List (Fin p × Fin d × Fin d))
    (hall : ∀ t' < FinEnum.card (Fin p × Fin d × Fin d), candTest B A₀ i cs t' = false) :
    backwardSelect MaxMinorFinder.bareiss A₀ (blowup B d) (i + 1) cs = none := by
  have hf : (FinEnum.toList (Fin p × Fin d × Fin d)).find?
      (fun y => !MaxMinorFinder.bareiss.spanInRange A₀ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) (y :: cs)
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i))) = none := by
    refine backSel_find?_toList_none _ fun t' h' => ?_
    rw [← candTest_of_lt B A₀ i cs h']; exact hall t' h'
  rw [backwardSelect, hf]

end Level

namespace BackSelW

/-! ### Registers and program -/

/-- `PathMapW.pb` in its bank. -/
abbrev aPb : Fin 202 := 160
/-- `PathMapW.dd` in its bank. -/
abbrev aDd : Fin 202 := 161
/-- `PathMapW.pq` in its bank. -/
abbrev aPq : Fin 202 := 162
/-- `PathMapW.pl` in its bank. -/
abbrev aPl : Fin 202 := 163
/-- `PathMapW.pcs` in its bank. -/
abbrev aPcs : Fin 202 := 164
/-- `PathMapW.ncs` in its bank. -/
abbrev aNcs : Fin 202 := 165
/-- `PathMapW.beta` in its bank. -/
abbrev aBeta : Fin 202 := 166
/-- `PathMapW.half` in its bank. -/
abbrev aHalf : Fin 202 := 167
/-- `PathMapW.frontier` in its bank. -/
abbrev aFrontier : Fin 202 := 168
/-- `PathMapW.res` in its bank. -/
abbrev aRes : Fin 202 := 169
/-- `SpanInRangeW.pm` in its bank. -/
abbrev sPm : Fin 202 := 138
/-- `SpanInRangeW.pst` in its bank. -/
abbrev sPst : Fin 202 := 139
/-- `SpanInRangeW.pdelta` in its bank. -/
abbrev sPd : Fin 202 := 140
/-- `SpanInRangeW.padj` in its bank. -/
abbrev sPadj : Fin 202 := 141
/-- `SpanInRangeW.pl` in its bank. -/
abbrev sPl : Fin 202 := 142
/-- `SpanInRangeW.beta` in its bank. -/
abbrev sBeta : Fin 202 := 143
/-- `SpanInRangeW.half` in its bank. -/
abbrev sHalf : Fin 202 := 144
/-- `SpanInRangeW.frontier` in its bank. -/
abbrev sFrontier : Fin 202 := 145
/-- `SpanInRangeW.flag` in its bank. -/
abbrev sFlag : Fin 202 := 146
/-- Input: the family `B` (`RatFamAt`; preserved). -/
abbrev pb : Fin 202 := 175
/-- Input: the blow-up size `d` (preserved). -/
abbrev dd : Fin 202 := 176
/-- Input: the matrix `A₀` (`FMatAt`; preserved). -/
abbrev pa : Fin 202 := 177
/-- Input: the record `A0DataAt` of `A₀` (preserved). -/
abbrev pq : Fin 202 := 178
/-- Input: the chain of the lists `wongGens (ℓ - 1), …, wongGens 0` (preserved). -/
abbrev pt : Fin 202 := 179
/-- Input: the exit index `ℓ` (preserved). -/
abbrev ell : Fin 202 := 180
/-- The radix (preserved). -/
abbrev beta : Fin 202 := 181
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 202 := 182
/-- The frontier. -/
abbrev frontier : Fin 202 := 183
/-- Output: the address of the list `cs` (`CsListAt`, if the flag is `1`). -/
abbrev res : Fin 202 := 184
/-- Output: `1` if the selection succeeds, `0` otherwise. -/
abbrev flag : Fin 202 := 185
/-- Constant one. -/
abbrev one : Fin 202 := 186
/-- Constant zero. -/
abbrev zero : Fin 202 := 187
/-- The number `e` of levels done. -/
abbrev ee : Fin 202 := 188
/-- The record of the chain holding the list of the current level. -/
abbrev cur : Fin 202 := 189
/-- The address of the list `wongGens i` of the current level. -/
abbrev tl : Fin 202 := 190
/-- The buffer cell `Q + 1 + i` of the current level. -/
abbrev pos : Fin 202 := 191
/-- The length `ℓ - i` of the tested member array. -/
abbrev nc : Fin 202 := 192
/-- The candidate `t`. -/
abbrev cand : Fin 202 := 193
/-- `1` once a candidate of the current level succeeded. -/
abbrev fnd : Fin 202 := 194
/-- The number `p d²` of members. -/
abbrev ncard : Fin 202 := 195
/-- The address `Q` of the buffer. -/
abbrev q0 : Fin 202 := 196
/-- The address of the final Bareiss state of `A₀`. -/
abbrev cst : Fin 202 := 197
/-- The address of `δ`. -/
abbrev cdl : Fin 202 := 198
/-- The address of `adj S`. -/
abbrev cad : Fin 202 := 199
/-- Scratch. -/
abbrev t : Fin 202 := 200
/-- Scratch. -/
abbrev s : Fin 202 := 201

/-- One candidate: if none succeeded yet, the candidate into the buffer cell, the list
`pathMapGens (y :: cs) (wongGens i)` (`PathMapW`) and its test (`SpanInRangeW`); then the next candidate. -/
def ibody : Code .standard 202 := ram[
  if fnd = zero then [
    *pos ← cand;
    aPb ← pb; aDd ← dd; aPq ← pq; aPl ← tl; aPcs ← pos; aNcs ← nc; aBeta ← beta; aHalf ← half;
    aFrontier ← frontier;
    ⟪PathMapW.program.rename (natBank (by norm_num))⟫;
    t ← aRes; frontier ← aFrontier;
    sPm ← pa; sPst ← cst; sPd ← cdl; sPadj ← cad; sPl ← t; sBeta ← beta; sHalf ← half; sFrontier ← frontier;
    ⟪SpanInRangeW.program.rename (natBank (by norm_num))⟫;
    frontier ← sFrontier; t ← sFlag;
    if t = zero then [ fnd ← one ] else [ t ← t ] ]
  else [ t ← t ];
  cand ← cand + one ]

/-- One level `i = ℓ - 1 - e`: if the selection has not failed, the buffer cell `Q + 1 + i`, the list `wongGens i`
from the chain, the candidates, and the next record of the chain. -/
def obody : Code .standard 202 := ram[
  if flag = one then [
    t ← ell - ee; t ← t - one; pos ← q0 + one; pos ← pos + t; nc ← ell - t;
    tl ← *cur; fnd ← #0; cand ← #0;
    while cand < ncard do [ ⟪ibody⟫ ];
    if fnd = zero then [ flag ← zero ] else [ t ← t ];
    t ← cur + one; cur ← *t ]
  else [ t ← t ];
  ee ← ee + one ]

/-- **The backward selection on the word RAM**: the data of `A₀`, the number of members, the buffer, then `obody` for
`e = 0, …, ℓ - 1`. -/
def program : Code .standard 202 := ram[
  one ← #1; zero ← #0;
  cst ← *pq; t ← pq + one; cdl ← *t; t ← t + one; cad ← *t;
  t ← *pb; ncard ← dd * dd; ncard ← t * ncard;
  q0 ← frontier; *q0 ← ell; t ← q0 + one; frontier ← t + ell;
  cur ← pt; flag ← #1; ee ← #0;
  while ee < ell do [ ⟪obody⟫ ];
  res ← q0 ]

/-! ### Costs -/

/-- The instruction bound of one candidate. -/
def iTime (m n d ℓ K : ℕ) : ℕ :=
  PathMapW.time m n d (m * d) ℓ K + SpanInRangeW.time (m * d) (n * d) (m * d + ℓ * (n * d)) K + 40

/-- The cells allocated by one candidate. -/
def iAlloc (m n d ℓ K : ℕ) : ℕ :=
  PathMapW.alloc m n d (m * d) ℓ K + SpanInRangeW.alloc (m * d) (n * d) (m * d + ℓ * (n * d)) K

/-- The instruction bound of one level. -/
def oTime (p m n d ℓ K : ℕ) : ℕ := p * (d * d) * (iTime m n d ℓ K + 2) + 30

/-- The cells allocated by one level. -/
def oAlloc (p m n d ℓ K : ℕ) : ℕ := p * (d * d) * iAlloc m n d ℓ K

/-- The instruction bound. -/
def time (p m n d ℓ K : ℕ) : ℕ := ℓ * (oTime p m n d ℓ K + 2) + 40

/-- The cells allocated at the frontier. -/
def alloc (p m n d ℓ K : ℕ) : ℕ := ℓ * oAlloc p m n d ℓ K + ℓ + 1 + p * (d * d) + d * d

/-- `iTime` is monotone. -/
theorem iTime_mono {m m' n n' d d' ℓ ℓ' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hℓ : ℓ ≤ ℓ')
    (hK : K ≤ K') : iTime m n d ℓ K ≤ iTime m' n' d' ℓ' K' := by
  unfold iTime
  have hmd := Nat.mul_le_mul hm hd
  have hnd := Nat.mul_le_mul hn hd
  have h₁ := PathMapW.time_mono hm hn hd hmd hℓ hK
  have h₂ := SpanInRangeW.time_mono hmd hnd (Nat.add_le_add hmd (Nat.mul_le_mul hℓ hnd)) hK
  omega

/-- `iAlloc` is monotone. -/
theorem iAlloc_mono {m m' n n' d d' ℓ ℓ' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hℓ : ℓ ≤ ℓ')
    (hK : K ≤ K') : iAlloc m n d ℓ K ≤ iAlloc m' n' d' ℓ' K' := by
  unfold iAlloc
  have hmd := Nat.mul_le_mul hm hd
  have hnd := Nat.mul_le_mul hn hd
  have h₁ := PathMapW.alloc_mono hm hn hd hmd hℓ hK
  have h₂ := SpanInRangeW.alloc_mono hmd hnd (Nat.add_le_add hmd (Nat.mul_le_mul hℓ hnd)) hK
  omega

/-- `time` is monotone. -/
theorem time_mono {p p' m m' n n' d d' ℓ ℓ' K K' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d')
    (hℓ : ℓ ≤ ℓ') (hK : K ≤ K') : time p m n d ℓ K ≤ time p' m' n' d' ℓ' K' := by
  unfold time oTime
  have h₁ := iTime_mono hm hn hd hℓ hK
  have h₂ : p * (d * d) ≤ p' * (d' * d') := Nat.mul_le_mul hp (Nat.mul_le_mul hd hd)
  have h₃ := Nat.mul_le_mul h₂ (Nat.add_le_add_right h₁ 2)
  have h₄ := Nat.mul_le_mul hℓ (Nat.add_le_add_right (Nat.add_le_add_right h₃ 30) 2)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {p p' m m' n n' d d' ℓ ℓ' K K' : ℕ} (hp : p ≤ p') (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d')
    (hℓ : ℓ ≤ ℓ') (hK : K ≤ K') : alloc p m n d ℓ K ≤ alloc p' m' n' d' ℓ' K' := by
  unfold alloc oAlloc
  have h₁ := iAlloc_mono hm hn hd hℓ hK
  have hdd : d * d ≤ d' * d' := Nat.mul_le_mul hd hd
  have h₂ : p * (d * d) ≤ p' * (d' * d') := Nat.mul_le_mul hp hdd
  have h₃ := Nat.mul_le_mul hℓ (Nat.mul_le_mul h₂ h₁)
  omega

/-! ### Closed forms -/

/-- `x y + 1 ≤ (x + 1)(y + 1)`. -/
private theorem bs_mul_add_one_le (x y : ℕ) : x * y + 1 ≤ (x + 1) * (y + 1) := by
  have e : (x + 1) * (y + 1) = x * y + x + y + 1 := by ring
  omega

/-- `x + y + 1 ≤ (x + 1)(y + 1)`. -/
private theorem bs_add_add_one_le (x y : ℕ) : x + y + 1 ≤ (x + 1) * (y + 1) := by
  have e : (x + 1) * (y + 1) = x * y + x + y + 1 := by ring
  omega

/-- The length bound of the tested lists: `m d + ℓ n d + 1 ≤ (m + 1)(n + 1)(d + 1)²(ℓ + 1)`. -/
theorem lenBound_le (m n d ℓ : ℕ) :
    m * d + ℓ * (n * d) + 1 ≤ (m + 1) * (n + 1) * (d + 1) ^ 2 * (ℓ + 1) := by
  have h₁ := bs_add_add_one_le (m * d) (ℓ * (n * d))
  have h₂ := bs_mul_add_one_le m d
  have h₃ := bs_mul_add_one_le ℓ (n * d)
  have h₄ := bs_mul_add_one_le n d
  calc m * d + ℓ * (n * d) + 1 ≤ (m * d + 1) * (ℓ * (n * d) + 1) := h₁
    _ ≤ ((m + 1) * (d + 1)) * ((ℓ + 1) * (n * d + 1)) := Nat.mul_le_mul h₂ h₃
    _ ≤ ((m + 1) * (d + 1)) * ((ℓ + 1) * ((n + 1) * (d + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₄)
    _ = (m + 1) * (n + 1) * (d + 1) ^ 2 * (ℓ + 1) := by ring

/-- **Closed form of one candidate.** -/
theorem iTime_le (m n d ℓ K : ℕ) :
    iTime m n d ℓ K ≤ 55500000 * ((m + 1) ^ 2 * (n + 1) ^ 7 * (d + 1) ^ 9 * (ℓ + 1) ^ 2 * (K + 1) ^ 3) := by
  have h₁ := PathMapW.time_le m n d (m * d) ℓ K
  have h₂ := SpanInRangeW.time_le (m * d) (n * d) (m * d + ℓ * (n * d)) K
  have hl := lenBound_le m n d ℓ
  have hmd := bs_mul_add_one_le m d
  have hnd := bs_mul_add_one_le n d
  obtain ⟨Lb, hLb⟩ : ∃ v, m * d + ℓ * (n * d) + 1 = v := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ v, m * d + 1 = v := ⟨_, rfl⟩
  obtain ⟨Pn, hPn⟩ : ∃ v, n * d + 1 = v := ⟨_, rfl⟩
  obtain ⟨Mf, hMf⟩ : ∃ v, m + 1 = v := ⟨_, rfl⟩
  obtain ⟨Nf, hNf⟩ : ∃ v, n + 1 = v := ⟨_, rfl⟩
  obtain ⟨Df, hDf⟩ : ∃ v, d + 1 = v := ⟨_, rfl⟩
  obtain ⟨Lf, hLf⟩ : ∃ v, ℓ + 1 = v := ⟨_, rfl⟩
  obtain ⟨Rf, hRf⟩ : ∃ v, K + 1 = v := ⟨_, rfl⟩
  rw [hPm, hLf, hMf, hNf, hDf, hRf] at h₁
  rw [hLb, hPm, hPn, hRf] at h₂
  rw [hLb, hMf, hNf, hDf, hLf] at hl
  rw [hPm, hMf, hDf] at hmd
  rw [hPn, hNf, hDf] at hnd
  have hM1 : 1 ≤ Mf := by omega
  have hN1 : 1 ≤ Nf := by omega
  have hD1 : 1 ≤ Df := by omega
  have hL1 : 1 ≤ Lf := by omega
  have hR1 : 1 ≤ Rf := by omega
  rw [hMf, hNf, hDf, hLf, hRf]
  obtain ⟨X, hX⟩ : ∃ v, Mf ^ 2 * Nf ^ 7 * Df ^ 9 * Lf ^ 2 * Rf ^ 3 = v := ⟨_, rfl⟩
  have hT₁ : PathMapW.time m n d (m * d) ℓ K ≤ 50200000 * X := by
    calc PathMapW.time m n d (m * d) ℓ K ≤ 50200000 * Pm * Lf ^ 2 * Mf * Nf ^ 5 * Df ^ 5 * Rf ^ 3 := h₁
      _ ≤ 50200000 * (Mf * Df) * Lf ^ 2 * Mf * Nf ^ 5 * Df ^ 5 * Rf ^ 3 := by gcongr
      _ = 50200000 * (Mf ^ 2 * Nf ^ 5 * Df ^ 6 * Lf ^ 2 * Rf ^ 3) := by ring
      _ ≤ 50200000 * X := by
        rw [← hX]
        have hn57 : Nf ^ 5 ≤ Nf ^ 7 := Nat.pow_le_pow_right hN1 (by norm_num)
        have hd69 : Df ^ 6 ≤ Df ^ 9 := Nat.pow_le_pow_right hD1 (by norm_num)
        gcongr
  have hT₂ : SpanInRangeW.time (m * d) (n * d) (m * d + ℓ * (n * d)) K ≤ 5200019 * X := by
    have hPn6 : Pn ^ 6 ≤ Nf ^ 6 * Df ^ 6 := by
      calc Pn ^ 6 ≤ (Nf * Df) ^ 6 := Nat.pow_le_pow_left hnd 6
        _ = Nf ^ 6 * Df ^ 6 := by ring
    calc SpanInRangeW.time (m * d) (n * d) (m * d + ℓ * (n * d)) K ≤ 5200019 * Lb * Pm * Pn ^ 6 * Rf ^ 3 := h₂
      _ ≤ 5200019 * (Mf * Nf * Df ^ 2 * Lf) * (Mf * Df) * (Nf ^ 6 * Df ^ 6) * Rf ^ 3 := by gcongr
      _ = 5200019 * (Mf ^ 2 * Nf ^ 7 * Df ^ 9 * Lf * Rf ^ 3) := by ring
      _ ≤ 5200019 * X := by
        rw [← hX]
        have hl12 : Lf ≤ Lf ^ 2 := Nat.le_self_pow (by norm_num) Lf
        gcongr
  have hX1 : 1 ≤ X := by
    rw [← hX]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ hM1)
      (Nat.one_le_pow _ _ hN1)) (Nat.one_le_pow _ _ hD1)) (Nat.one_le_pow _ _ hL1)) (Nat.one_le_pow _ _ hR1)
  unfold iTime
  omega

/-- **Closed form of `time`.** `BackSelW.time p m n d ℓ K ≤ 55700000 (p + 1)(m + 1)²(n + 1)⁷(d + 1)¹¹(ℓ + 1)³(K + 1)³`. -/
theorem time_le (p m n d ℓ K : ℕ) : time p m n d ℓ K ≤
    55700000 * (p + 1) * (m + 1) ^ 2 * (n + 1) ^ 7 * (d + 1) ^ 11 * (ℓ + 1) ^ 3 * (K + 1) ^ 3 := by
  have h := iTime_le m n d ℓ K
  have hdd : d * d ≤ (d + 1) ^ 2 := by
    calc d * d ≤ (d + 1) * (d + 1) := Nat.mul_le_mul (Nat.le_succ d) (Nat.le_succ d)
      _ = (d + 1) ^ 2 := (sq (d + 1)).symm
  have hpd : p * (d * d) ≤ (p + 1) * (d + 1) ^ 2 := Nat.mul_le_mul (Nat.le_succ p) hdd
  obtain ⟨Pf, hPf⟩ : ∃ v, p + 1 = v := ⟨_, rfl⟩
  obtain ⟨Mf, hMf⟩ : ∃ v, m + 1 = v := ⟨_, rfl⟩
  obtain ⟨Nf, hNf⟩ : ∃ v, n + 1 = v := ⟨_, rfl⟩
  obtain ⟨Df, hDf⟩ : ∃ v, d + 1 = v := ⟨_, rfl⟩
  obtain ⟨Lf, hLf⟩ : ∃ v, ℓ + 1 = v := ⟨_, rfl⟩
  obtain ⟨Rf, hRf⟩ : ∃ v, K + 1 = v := ⟨_, rfl⟩
  rw [hMf, hNf, hDf, hLf, hRf] at h
  rw [hPf, hDf] at hpd
  rw [hPf, hMf, hNf, hDf, hLf, hRf]
  have hP1 : 1 ≤ Pf := by omega
  have hM1 : 1 ≤ Mf := by omega
  have hN1 : 1 ≤ Nf := by omega
  have hD1 : 1 ≤ Df := by omega
  have hL1 : 1 ≤ Lf := by omega
  have hR1 : 1 ≤ Rf := by omega
  obtain ⟨X, hX⟩ : ∃ v, Mf ^ 2 * Nf ^ 7 * Df ^ 9 * Lf ^ 2 * Rf ^ 3 = v := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ v, Pf * Df ^ 2 = v := ⟨_, rfl⟩
  rw [hX] at h
  rw [hY] at hpd
  have hX1 : 1 ≤ X := by
    rw [← hX]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ hM1)
      (Nat.one_le_pow _ _ hN1)) (Nat.one_le_pow _ _ hD1)) (Nat.one_le_pow _ _ hL1)) (Nat.one_le_pow _ _ hR1)
  have hY1 : 1 ≤ Y := by rw [← hY]; exact Nat.mul_le_mul hP1 (Nat.one_le_pow _ _ hD1)
  have e₁ : 55700000 * Pf * Mf ^ 2 * Nf ^ 7 * Df ^ 11 * Lf ^ 3 * Rf ^ 3 = 55700000 * (Lf * (Y * X)) := by
    rw [← hX, ← hY]; ring
  rw [e₁]
  unfold time oTime
  have h₂ : p * (d * d) * (iTime m n d ℓ K + 2) ≤ Y * (55500002 * X) := Nat.mul_le_mul hpd (by omega)
  have hYX : 1 ≤ Y * X := Nat.mul_le_mul hY1 hX1
  have e₂ : Y * (55500002 * X) = 55500002 * (Y * X) := by ring
  have h₃ : ℓ * (p * (d * d) * (iTime m n d ℓ K + 2) + 30 + 2) ≤ ℓ * (55500034 * (Y * X)) :=
    Nat.mul_le_mul_left _ (by omega)
  have e₃ : ℓ * (55500034 * (Y * X)) = 55500034 * (ℓ * (Y * X)) := by ring
  have e₄ : 55700000 * (Lf * (Y * X)) = 55700000 * (ℓ * (Y * X)) + 55700000 * (Y * X) := by
    rw [← hLf]; ring
  omega

/-- **Closed form of one candidate's allocation.** -/
theorem iAlloc_le (m n d ℓ K : ℕ) :
    iAlloc m n d ℓ K ≤ 240000 * ((m + 1) ^ 2 * (n + 1) ^ 6 * (d + 1) ^ 8 * (ℓ + 1) ^ 2 * (K + 1) ^ 2) := by
  have h₁ := PathMapW.alloc_le m n d (m * d) ℓ K
  have h₂ := SpanInRangeW.alloc_le (m * d) (n * d) (m * d + ℓ * (n * d)) K
  have hl := lenBound_le m n d ℓ
  have hmd := bs_mul_add_one_le m d
  have hnd := bs_mul_add_one_le n d
  obtain ⟨Lb, hLb⟩ : ∃ v, m * d + ℓ * (n * d) = v := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ v, m * d + 1 = v := ⟨_, rfl⟩
  obtain ⟨Pn, hPn⟩ : ∃ v, n * d + 1 = v := ⟨_, rfl⟩
  obtain ⟨Mf, hMf⟩ : ∃ v, m + 1 = v := ⟨_, rfl⟩
  obtain ⟨Nf, hNf⟩ : ∃ v, n + 1 = v := ⟨_, rfl⟩
  obtain ⟨Df, hDf⟩ : ∃ v, d + 1 = v := ⟨_, rfl⟩
  obtain ⟨Lf, hLf⟩ : ∃ v, ℓ + 1 = v := ⟨_, rfl⟩
  obtain ⟨Rf, hRf⟩ : ∃ v, K + 1 = v := ⟨_, rfl⟩
  rw [hPm, hLf, hMf, hNf, hDf, hRf] at h₁
  rw [hLb, hPm, hPn, hRf] at h₂
  rw [hLb, hMf, hNf, hDf, hLf] at hl
  rw [hPm, hMf, hDf] at hmd
  rw [hPn, hNf, hDf] at hnd
  have hM1 : 1 ≤ Mf := by omega
  have hN1 : 1 ≤ Nf := by omega
  have hD1 : 1 ≤ Df := by omega
  have hL1 : 1 ≤ Lf := by omega
  have hR1 : 1 ≤ Rf := by omega
  rw [hMf, hNf, hDf, hLf, hRf]
  obtain ⟨X, hX⟩ : ∃ v, Mf ^ 2 * Nf ^ 6 * Df ^ 8 * Lf ^ 2 * Rf ^ 2 = v := ⟨_, rfl⟩
  have hA₁ : PathMapW.alloc m n d (m * d) ℓ K ≤ 212200 * X := by
    calc PathMapW.alloc m n d (m * d) ℓ K ≤ 212200 * Pm * Lf ^ 2 * Mf * Nf ^ 5 * Df ^ 5 * Rf ^ 2 := h₁
      _ ≤ 212200 * (Mf * Df) * Lf ^ 2 * Mf * Nf ^ 5 * Df ^ 5 * Rf ^ 2 := by gcongr
      _ = 212200 * (Mf ^ 2 * Nf ^ 5 * Df ^ 6 * Lf ^ 2 * Rf ^ 2) := by ring
      _ ≤ 212200 * X := by
        rw [← hX]
        have hn56 : Nf ^ 5 ≤ Nf ^ 6 := Nat.pow_le_pow_right hN1 (by norm_num)
        have hd68 : Df ^ 6 ≤ Df ^ 8 := Nat.pow_le_pow_right hD1 (by norm_num)
        gcongr
  have hA₂ : SpanInRangeW.alloc (m * d) (n * d) Lb K ≤ 26200 * X := by
    have hPn5 : Pn ^ 5 ≤ Nf ^ 5 * Df ^ 5 := by
      calc Pn ^ 5 ≤ (Nf * Df) ^ 5 := Nat.pow_le_pow_left hnd 5
        _ = Nf ^ 5 * Df ^ 5 := by ring
    have hl' : Lb ≤ Mf * Nf * Df ^ 2 * Lf := by omega
    calc SpanInRangeW.alloc (m * d) (n * d) Lb K ≤ 26200 * Lb * Pm * Pn ^ 5 * Rf ^ 2 := h₂
      _ ≤ 26200 * (Mf * Nf * Df ^ 2 * Lf) * (Mf * Df) * (Nf ^ 5 * Df ^ 5) * Rf ^ 2 := by gcongr
      _ = 26200 * (Mf ^ 2 * Nf ^ 6 * Df ^ 8 * Lf * Rf ^ 2) := by ring
      _ ≤ 26200 * X := by
        rw [← hX]
        have hl12 : Lf ≤ Lf ^ 2 := Nat.le_self_pow (by norm_num) Lf
        gcongr
  unfold iAlloc
  rw [hLb]
  omega

/-- **Closed form of `alloc`.** `BackSelW.alloc p m n d ℓ K ≤ 240100 (p + 1)(m + 1)²(n + 1)⁶(d + 1)¹⁰(ℓ + 1)³(K + 1)²`. -/
theorem alloc_le (p m n d ℓ K : ℕ) : alloc p m n d ℓ K ≤
    240100 * (p + 1) * (m + 1) ^ 2 * (n + 1) ^ 6 * (d + 1) ^ 10 * (ℓ + 1) ^ 3 * (K + 1) ^ 2 := by
  have h := iAlloc_le m n d ℓ K
  have hdd : d * d ≤ (d + 1) ^ 2 := by
    calc d * d ≤ (d + 1) * (d + 1) := Nat.mul_le_mul (Nat.le_succ d) (Nat.le_succ d)
      _ = (d + 1) ^ 2 := (sq (d + 1)).symm
  have hpd : p * (d * d) ≤ (p + 1) * (d + 1) ^ 2 := Nat.mul_le_mul (Nat.le_succ p) hdd
  obtain ⟨Pf, hPf⟩ : ∃ v, p + 1 = v := ⟨_, rfl⟩
  obtain ⟨Mf, hMf⟩ : ∃ v, m + 1 = v := ⟨_, rfl⟩
  obtain ⟨Nf, hNf⟩ : ∃ v, n + 1 = v := ⟨_, rfl⟩
  obtain ⟨Df, hDf⟩ : ∃ v, d + 1 = v := ⟨_, rfl⟩
  obtain ⟨Lf, hLf⟩ : ∃ v, ℓ + 1 = v := ⟨_, rfl⟩
  obtain ⟨Rf, hRf⟩ : ∃ v, K + 1 = v := ⟨_, rfl⟩
  rw [hMf, hNf, hDf, hLf, hRf] at h
  rw [hPf, hDf] at hpd
  rw [hDf] at hdd
  rw [hPf, hMf, hNf, hDf, hLf, hRf]
  have hP1 : 1 ≤ Pf := by omega
  have hM1 : 1 ≤ Mf := by omega
  have hN1 : 1 ≤ Nf := by omega
  have hD1 : 1 ≤ Df := by omega
  have hL1 : 1 ≤ Lf := by omega
  have hR1 : 1 ≤ Rf := by omega
  obtain ⟨X, hX⟩ : ∃ v, Mf ^ 2 * Nf ^ 6 * Df ^ 8 * Lf ^ 2 * Rf ^ 2 = v := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ v, Pf * Df ^ 2 = v := ⟨_, rfl⟩
  have hdY : Df ^ 2 ≤ Y := by rw [← hY]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hpY : p ≤ Y := by
    rw [← hY]
    calc p ≤ Pf := by omega
      _ = Pf * 1 := (mul_one _).symm
      _ ≤ Pf * Df ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hD1)
  rw [hX] at h
  rw [hY] at hpd
  have hX1 : 1 ≤ X := by
    rw [← hX]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ hM1)
      (Nat.one_le_pow _ _ hN1)) (Nat.one_le_pow _ _ hD1)) (Nat.one_le_pow _ _ hL1)) (Nat.one_le_pow _ _ hR1)
  have hY1 : 1 ≤ Y := by rw [← hY]; exact Nat.mul_le_mul hP1 (Nat.one_le_pow _ _ hD1)
  have hYX : Y ≤ Y * X := Nat.le_mul_of_pos_right Y (by omega)
  have e₁ : 240100 * Pf * Mf ^ 2 * Nf ^ 6 * Df ^ 10 * Lf ^ 3 * Rf ^ 2 = 240100 * (Lf * (Y * X)) := by
    rw [← hX, ← hY]; ring
  rw [e₁]
  unfold alloc oAlloc
  have h₂ : p * (d * d) * iAlloc m n d ℓ K ≤ Y * (240000 * X) := Nat.mul_le_mul hpd h
  have e₂ : Y * (240000 * X) = 240000 * (Y * X) := by ring
  have h₃ : ℓ * (p * (d * d) * iAlloc m n d ℓ K) ≤ ℓ * (240000 * (Y * X)) := Nat.mul_le_mul_left _ (by omega)
  have e₃ : ℓ * (240000 * (Y * X)) = 240000 * (ℓ * (Y * X)) := by ring
  have hlYX : ℓ ≤ ℓ * (Y * X) := Nat.le_mul_of_pos_right ℓ (Nat.mul_pos (by omega) (by omega))
  have e₄ : 240100 * (Lf * (Y * X)) = 240100 * (ℓ * (Y * X)) + 240100 * (Y * X) := by rw [← hLf]; ring
  omega

/-! ### One candidate -/

variable {p m n d : ℕ}

/-- The invariant of the loop over the candidates of a level after `j` candidates, from the data `z₀` at its start
(frontier `F₀`, buffer cell `P` of the level): the registers at or above `175` other than the frontier, the flag of the
level, the candidate and the scratch, the frontier, the memory below `F₀` other than the cell `P`, and the result of the
candidates `t < j`: none succeeded (flag `0`), or the first success `t₀` is in the cell `P` (flag `1`). -/
def IInv (z₀ : Data 202) (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ) (i : ℕ) (cs : List (Fin p × Fin d × Fin d)) (P F₀ Ai : ℕ)
    (j : ℕ) (y : Data 202) : Prop :=
  (∀ q : Fin 202, 175 ≤ q.val → q ≠ frontier → q ≠ fnd → q ≠ cand → q ≠ t → y.regs q = z₀.regs q) ∧
  F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + j * Ai ∧ (∀ a < F₀, a ≠ P → y.mem a = z₀.mem a) ∧
  ((y.regs fnd = 0 ∧ ∀ t' < j, candTest B A₀ i cs t' = false) ∨
    (y.regs fnd = 1 ∧ ∃ t₀ < j, candTest B A₀ i cs t₀ = true ∧ (∀ t' < t₀, candTest B A₀ i cs t' = false) ∧
      y.mem P = t₀))

set_option maxHeartbeats 4000000 in
/-- **One candidate.** -/
theorem ibody_exec {w : ℕ} (hw : 2 ≤ w) (z₀ : Data 202) {ℓ K f F₀ PB PA PQ P TL ST DL AD i : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    {cs : List (Fin p × Fin d × Fin d)}
    (r_pb : z₀.regs pb = PB) (r_dd : z₀.regs dd = d) (r_pa : z₀.regs pa = PA) (r_pq : z₀.regs pq = PQ)
    (r_beta : z₀.regs beta = radix w) (r_half : z₀.regs half = w / 2) (r_one : z₀.regs one = 1)
    (r_zero : z₀.regs zero = 0) (r_pos : z₀.regs pos = P) (r_tl : z₀.regs tl = TL)
    (r_nc : z₀.regs nc = cs.length + 1) (r_cst : z₀.regs cst = ST) (r_cdl : z₀.regs cdl = DL)
    (r_cad : z₀.regs cad = AD)
    (hB : RatFamAt w z₀.mem PB B f) (hA : FMatAt w z₀.mem PA A₀ f) (hQ : A0DataAt w z₀.mem PQ A₀ f)
    (hST : BareissStateAt w z₀.mem ST (MaxMinorFinder.bareissState A₀) f)
    (hDL : RatAt w z₀.mem DL (MaxMinorFinder.bareiss.delta A₀) f)
    (hAD : MatAt w z₀.mem AD (A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate f)
    (hTL : FVecListAt w z₀.mem TL (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i) f)
    (hfP : f ≤ P) (hcsm : ∀ (t' : ℕ) (ht : t' < cs.length), z₀.mem (P + 1 + t') = FinEnum.equiv cs[t'])
    (hPF : P + 1 + cs.length ≤ F₀) (hiℓ : i + cs.length + 1 = ℓ)
    (hAb : ∀ a b, ratBits (A₀ a b) ≤ K) (hBb : ∀ g a b, ratBits (B g a b) ≤ K)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hPb : ∀ (i' : ℕ) (cs' : List (Fin p × Fin d × Fin d)), i' + cs'.length ≤ ℓ →
      ∀ v ∈ pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs'
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i'), ∀ j, ratBits (v j) ≤ K)
    (hUb : ∀ (i' : ℕ) (cs' : List (Fin p × Fin d × Fin d)), i' + cs'.length ≤ ℓ →
      ∀ v ∈ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs'
        (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i')).map (MaxMinorFinder.bareiss.pre A₀) ++
        MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (v j) ≤ K)
    (hfit : Fits w (F₀ + p * (d * d) * iAlloc m n d ℓ K + p * (d * d))) (y : Data 202)
    (hy : IInv z₀ B A₀ i cs P F₀ (iAlloc m n d ℓ K) (y.regs cand) y)
    (hlt : y.regs cand < p * (d * d)) :
    ∃ z, ExecWithin w ibody y z (iTime m n d ℓ K) ∧
      IInv z₀ B A₀ i cs P F₀ (iAlloc m n d ℓ K) (y.regs cand + 1) z ∧ z.regs cand = y.regs cand + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, y.regs cand = j := ⟨_, rfl⟩
  rw [hj] at hy hlt ⊢
  obtain ⟨hregs, hF0, hF1, hmem, hres⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF0 hF1
  set A := iAlloc m n d ℓ K with hAdef
  have hAsum : PathMapW.alloc m n d (m * d) ℓ K + SpanInRangeW.alloc (m * d) (n * d) (m * d + ℓ * (n * d)) K = A :=
    rfl
  have hAt : F + A ≤ F₀ + p * (d * d) * A := by
    have : (j + 1) * A ≤ p * (d * d) * A := Nat.mul_le_mul_right A hlt
    rw [Nat.succ_mul] at this; omega
  have g : ∀ q : Fin 202, 175 ≤ q.val → q ≠ frontier → q ≠ fnd → q ≠ cand → q ≠ t → y.regs q = z₀.regs q := hregs
  have s_pb : y.regs pb = PB := by rw [g pb (by decide) (by decide) (by decide) (by decide) (by decide), r_pb]
  have s_dd : y.regs dd = d := by rw [g dd (by decide) (by decide) (by decide) (by decide) (by decide), r_dd]
  have s_pa : y.regs pa = PA := by rw [g pa (by decide) (by decide) (by decide) (by decide) (by decide), r_pa]
  have s_pq : y.regs pq = PQ := by rw [g pq (by decide) (by decide) (by decide) (by decide) (by decide), r_pq]
  have s_beta : y.regs beta = radix w := by
    rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide), r_beta]
  have s_half : y.regs half = w / 2 := by
    rw [g half (by decide) (by decide) (by decide) (by decide) (by decide), r_half]
  have s_one : y.regs one = 1 := by rw [g one (by decide) (by decide) (by decide) (by decide) (by decide), r_one]
  have s_zero : y.regs zero = 0 := by
    rw [g zero (by decide) (by decide) (by decide) (by decide) (by decide), r_zero]
  have s_pos : y.regs pos = P := by rw [g pos (by decide) (by decide) (by decide) (by decide) (by decide), r_pos]
  have s_tl : y.regs tl = TL := by rw [g tl (by decide) (by decide) (by decide) (by decide) (by decide), r_tl]
  have s_nc : y.regs nc = cs.length + 1 := by
    rw [g nc (by decide) (by decide) (by decide) (by decide) (by decide), r_nc]
  have s_cst : y.regs cst = ST := by rw [g cst (by decide) (by decide) (by decide) (by decide) (by decide), r_cst]
  have s_cdl : y.regs cdl = DL := by rw [g cdl (by decide) (by decide) (by decide) (by decide) (by decide), r_cdl]
  have s_cad : y.regs cad = AD := by rw [g cad (by decide) (by decide) (by decide) (by decide) (by decide), r_cad]
  have hj1 : Fits w (j + 1) := hfit.of_le (by omega)
  have hmf : ∀ a < f, y.mem a = z₀.mem a := fun a ha => hmem a (by omega) (by omega)
  rcases hres with ⟨hfl, hnone⟩ | ⟨hfl, t₀, ht₀, hok, hbef, hP⟩
  swap
  · -- a candidate succeeded earlier: only the counter advances
    unfold ibody
    wram_exec [hfl, s_zero, s_one, hj]
    refine ⟨by unfold iTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp; omega, ?_,
      fun a ha hne => by wram_simp; exact hmem a ha hne, Or.inr ⟨by wram_simp; exact hfl, t₀, by omega, hok, hbef,
      by wram_simp; exact hP⟩⟩, by wram_simp⟩
    · wram_simp
      exact g q h₁ h₂ h₃ h₄ h₅
    · wram_simp
      have : j * A ≤ (j + 1) * A := Nat.mul_le_mul_right A (by omega)
      omega
  -- no success yet: test the candidate `j`
  have hcard := backSel_card_members (p := p) (d := d)
  have hjc : j < FinEnum.card (Fin p × Fin d × Fin d) := by rw [hcard]; exact hlt
  set y₁ := FinEnum.equiv.symm (⟨j, hjc⟩ : Fin (FinEnum.card (Fin p × Fin d × Fin d))) with hy₁
  set cs' := y₁ :: cs with hcs'
  have hcs'len : cs'.length = cs.length + 1 := rfl
  set W := wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i with hW
  set L' := pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs' W with hL'
  have hcm : FinEnum.card (Fin m × Fin d) = m * d := finEnum_card_fin_prod m d
  have hcn : FinEnum.card (Fin n × Fin d) = n * d := finEnum_card_fin_prod n d
  have hWlen : W.length ≤ m * d := by
    have := length_wongGens_le MaxMinorFinder.bareiss A₀ (blowup B d) i
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    exact this
  have hL'len : L'.length ≤ m * d + ℓ * (n * d) := by
    rw [hL', length_pathMapGens, hcs'len, hcn]
    have := Nat.mul_le_mul_right (n * d) (show cs.length + 1 ≤ ℓ by omega)
    omega
  have hT₁ : PathMapW.time m n d W.length cs'.length K ≤ PathMapW.time m n d (m * d) ℓ K :=
    PathMapW.time_mono le_rfl le_rfl le_rfl hWlen (by rw [hcs'len]; omega) le_rfl
  have hA₁ : PathMapW.alloc m n d W.length cs'.length K ≤ PathMapW.alloc m n d (m * d) ℓ K :=
    PathMapW.alloc_mono le_rfl le_rfl le_rfl hWlen (by rw [hcs'len]; omega) le_rfl
  have hT₂ : SpanInRangeW.time (FinEnum.card (Fin m × Fin d)) (FinEnum.card (Fin n × Fin d)) L'.length K ≤
      SpanInRangeW.time (m * d) (n * d) (m * d + ℓ * (n * d)) K := by
    rw [hcm, hcn]; exact SpanInRangeW.time_mono le_rfl le_rfl hL'len le_rfl
  have hA₂ : SpanInRangeW.alloc (FinEnum.card (Fin m × Fin d)) (FinEnum.card (Fin n × Fin d)) L'.length K ≤
      SpanInRangeW.alloc (m * d) (n * d) (m * d + ℓ * (n * d)) K := by
    rw [hcm, hcn]; exact SpanInRangeW.alloc_mono le_rfl le_rfl hL'len le_rfl
  -- the inputs, below `f`
  have hB_f : RatFamAt w y.mem PB B f := hB.mono_mem hmf
  have hA_f : FMatAt w y.mem PA A₀ f := hA.mono_mem hmf
  have hQ_f : A0DataAt w y.mem PQ A₀ f := hQ.mono_mem hmf
  have hTL_f : FVecListAt w y.mem TL W f := hTL.mono_mem hmf
  have hcsy : ∀ (t' : ℕ) (ht : t' < cs.length), y.mem (P + 1 + t') = FinEnum.equiv cs[t'] := fun t' ht => by
    rw [hmem _ (by omega) (by omega), hcsm t' ht]
  -- the candidate into the buffer cell, then the path map
  unfold ibody
  wram_exec [hfl, s_zero, s_pos, hj, s_pb, s_dd, s_pq, s_tl, s_nc, s_beta, s_half, hF]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = Function.update y.mem P j := by subst hx₂; rfl
  have hmw : ∀ a, a ≠ P → x₂.mem a = y.mem a := fun a ha => by rw [em₂, Function.update_of_ne ha]
  wram_call (PathMapW.exec hw (x₂.comap (natBank (k := 175) (n := 202) (by norm_num))) (K := K) (f := F) (B := B)
    (A₀ := A₀) (cs := cs') (L := W)
    (by show x₂.regs aBeta = radix w; subst hx₂; wram_simp [s_beta])
    (by show x₂.regs aHalf = w / 2; subst hx₂; wram_simp [s_half])
    (by show x₂.regs aFrontier = F; subst hx₂; wram_simp [hF])
    (by show x₂.regs aDd = d; subst hx₂; wram_simp [s_dd])
    (by show RatFamAt w x₂.mem (x₂.regs aPb) B F
        rw [show x₂.regs aPb = PB by subst hx₂; wram_simp [s_pb]]
        exact (hB_f.mono_mem fun a ha => hmw a (by omega)).mono (by omega))
    (by show A0DataAt w x₂.mem (x₂.regs aPq) A₀ F
        rw [show x₂.regs aPq = PQ by subst hx₂; wram_simp [s_pq]]
        exact (hQ_f.mono_mem fun a ha => hmw a (by omega)).mono (by omega))
    (by show FVecListAt w x₂.mem (x₂.regs aPl) W F
        rw [show x₂.regs aPl = TL by subst hx₂; wram_simp [s_tl]]
        exact (hTL_f.mono_mem fun a ha => hmw a (by omega)).mono (by omega))
    (by show x₂.regs aNcs = cs'.length; rw [hcs'len]; subst hx₂; wram_simp [s_nc])
    (fun t' ht' => by
      show x₂.mem (x₂.regs aPcs + t') = _
      rw [show x₂.regs aPcs = P by subst hx₂; wram_simp [s_pos]]
      rcases t' with _ | t''
      · rw [Nat.add_zero, em₂, Function.update_self]
        show j = ((FinEnum.equiv y₁ : Fin _) : ℕ)
        rw [hy₁, Equiv.apply_symm_apply]
      · rw [hmw (P + (t'' + 1)) (by omega), show P + (t'' + 1) = P + 1 + t'' by omega]
        exact hcsy t'' (by rw [hcs'len] at ht'; omega))
    (by show x₂.regs aPcs + cs'.length ≤ F
        rw [show x₂.regs aPcs = P by subst hx₂; wram_simp [s_pos], hcs'len]; omega)
    hBb hδb hadjb
    (fun s hs v hv => hPb i (cs'.take s) (by rw [List.length_take]; omega) v hv)
    (fun s hs v hv => hUb i (cs'.take s) (by rw [List.length_take]; omega) v hv)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hL₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs aFrontier = F' := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ q, y₂.regs aRes = q := ⟨_, rfl⟩
  have hL₂' : FVecListAt w y₂.mem Q₂ L' F₂ := by rw [← hF₂, ← hQ₂]; exact hL₂
  have hlo₂' : F ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F + PathMapW.alloc m n d (m * d) ℓ K := by
    have : F₂ ≤ F + PathMapW.alloc m n d W.length cs'.length K := by rw [← hF₂]; exact hhi₂
    omega
  have hm₂ : ∀ a < F, y₂.mem a = x₂.mem a := fun a ha => hmem₂ a ha
  have k₂ : ∀ q : Fin 202, 175 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  have kr₂ : ∀ q : Fin 202, 175 ≤ q.val → y₂.regs q = y.regs q := fun q hq => by
    rw [k₂ q hq]
    have m₁ : q ≠ aPb := RatVec.fin_ne_of_lt hq (by decide)
    have m₂ : q ≠ aDd := RatVec.fin_ne_of_lt hq (by decide)
    have m₃ : q ≠ aPq := RatVec.fin_ne_of_lt hq (by decide)
    have m₄ : q ≠ aPl := RatVec.fin_ne_of_lt hq (by decide)
    have m₅ : q ≠ aPcs := RatVec.fin_ne_of_lt hq (by decide)
    have m₆ : q ≠ aNcs := RatVec.fin_ne_of_lt hq (by decide)
    have m₇ : q ≠ aBeta := RatVec.fin_ne_of_lt hq (by decide)
    have m₈ : q ≠ aHalf := RatVec.fin_ne_of_lt hq (by decide)
    have m₉ : q ≠ aFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have t_pa : y₂.regs pa = PA := by rw [kr₂ pa (by decide), s_pa]
  have t_cst : y₂.regs cst = ST := by rw [kr₂ cst (by decide), s_cst]
  have t_cdl : y₂.regs cdl = DL := by rw [kr₂ cdl (by decide), s_cdl]
  have t_cad : y₂.regs cad = AD := by rw [kr₂ cad (by decide), s_cad]
  have t_beta : y₂.regs beta = radix w := by rw [kr₂ beta (by decide), s_beta]
  have t_half : y₂.regs half = w / 2 := by rw [kr₂ half (by decide), s_half]
  have hm₂y : ∀ a < F, a ≠ P → y₂.mem a = y.mem a := fun a ha hne => by rw [hm₂ a ha, hmw a hne]
  have hm₂f : ∀ a < f, y₂.mem a = y.mem a := fun a ha => hm₂y a (by omega) (by omega)
  -- the test
  wram_exec [hQ₂, hF₂, t_pa, t_cst, t_cdl, t_cad, t_beta, t_half]
  refine WP.name fun x₃ hx₃ => ?_
  have em₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  wram_call (SpanInRangeW.exec hw (x₃.comap (natBank (k := 152) (n := 202) (by norm_num))) (M := A₀) (L := L')
    (K := K) (f := F₂)
    (by show x₃.regs sBeta = radix w; subst hx₃; wram_simp [t_beta])
    (by show x₃.regs sHalf = w / 2; subst hx₃; wram_simp [t_half])
    (by show x₃.regs sFrontier = F₂; subst hx₃; wram_simp [hF₂])
    (by show FMatAt w x₃.mem (x₃.regs sPm) A₀ F₂; rw [em₃]; subst hx₃; wram_simp [t_pa]
        exact (hA_f.mono_mem hm₂f).mono (by omega))
    (by show BareissStateAt w x₃.mem (x₃.regs sPst) _ F₂; rw [em₃]; subst hx₃; wram_simp [t_cst]
        exact ((hST.mono_mem hmf).mono_mem hm₂f).mono (by omega))
    (by show RatAt w x₃.mem (x₃.regs sPd) _ F₂; rw [em₃]; subst hx₃; wram_simp [t_cdl]
        exact ((hDL.mono_mem hmf).mono_mem hm₂f).mono (by omega))
    (by show MatAt w x₃.mem (x₃.regs sPadj) _ F₂; rw [em₃]; subst hx₃; wram_simp [t_cad]
        exact RatVec.matAt_mono ((hAD.mono_mem hmf).mono_mem hm₂f) (by omega))
    (by show FVecListAt w x₃.mem (x₃.regs sPl) L' F₂; rw [em₃]; subst hx₃; wram_simp [hQ₂]; exact hL₂')
    hAb hδb hadjb (hPb i cs' (by rw [hcs'len]; omega)) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₃ ⟨⟨hfl₃, hlo₃, hhi₃, hmem₃, -, -, -, -, -, -, -⟩, hout₃⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F', y₃.regs sFrontier = F' := ⟨_, rfl⟩
  have hfl₃' : y₃.regs sFlag = (MaxMinorFinder.bareiss.spanInRange A₀ L').toNat := hfl₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + SpanInRangeW.alloc (m * d) (n * d) (m * d + ℓ * (n * d)) K := by
    have : F₃ ≤ F₂ + SpanInRangeW.alloc (FinEnum.card (Fin m × Fin d)) (FinEnum.card (Fin n × Fin d)) L'.length K := by
      rw [← hF₃]; exact hhi₃
    omega
  have hm₃ : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, em₃]
  have k₃ : ∀ q : Fin 202, 175 ≤ q.val → y₃.regs q = x₃.regs q := fun q hq => hout₃ q (natBank_ne _ (by omega))
  have kr₃ : ∀ q : Fin 202, 175 ≤ q.val → q ≠ t → q ≠ frontier → y₃.regs q = y₂.regs q := fun q hq n₁ n₂ => by
    rw [k₃ q hq]
    have m₁ : q ≠ sPm := RatVec.fin_ne_of_lt hq (by decide)
    have m₂ : q ≠ sPst := RatVec.fin_ne_of_lt hq (by decide)
    have m₃ : q ≠ sPd := RatVec.fin_ne_of_lt hq (by decide)
    have m₄ : q ≠ sPadj := RatVec.fin_ne_of_lt hq (by decide)
    have m₅ : q ≠ sPl := RatVec.fin_ne_of_lt hq (by decide)
    have m₆ : q ≠ sBeta := RatVec.fin_ne_of_lt hq (by decide)
    have m₇ : q ≠ sHalf := RatVec.fin_ne_of_lt hq (by decide)
    have m₈ : q ≠ sFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₃; wram_simp
  have v_zero : y₃.regs zero = 0 := by
    rw [kr₃ zero (by decide) (by decide) (by decide), kr₂ zero (by decide), s_zero]
  have v_one : y₃.regs one = 1 := by rw [kr₃ one (by decide) (by decide) (by decide), kr₂ one (by decide), s_one]
  have v_cand : y₃.regs cand = j := by rw [kr₃ cand (by decide) (by decide) (by decide), kr₂ cand (by decide), hj]
  have v_fnd : y₃.regs fnd = 0 := by rw [kr₃ fnd (by decide) (by decide) (by decide), kr₂ fnd (by decide), hfl]
  have v_regs : ∀ q : Fin 202, 175 ≤ q.val → q ≠ frontier → q ≠ fnd → q ≠ cand → q ≠ t → y₃.regs q = z₀.regs q :=
    fun q hq h₁ h₂ h₃ h₄ => by rw [kr₃ q hq h₄ h₁, kr₂ q hq]; exact g q hq h₁ h₂ h₃ h₄
  have hmy : ∀ a < F₀, a ≠ P → y₃.mem a = z₀.mem a := fun a ha hne => by
    rw [hm₃ a (by omega), hm₂y a (by omega) hne, hmem a ha hne]
  have hy₃P : y₃.mem P = j := by
    rw [hm₃ P (by omega), hm₂ P (by omega), em₂, Function.update_self]
  have hFA : F₃ ≤ F₀ + (j + 1) * A := by rw [Nat.succ_mul]; omega
  have hct : candTest B A₀ i cs j = !MaxMinorFinder.bareiss.spanInRange A₀ L' := candTest_of_lt B A₀ i cs hjc
  cases hsp : MaxMinorFinder.bareiss.spanInRange A₀ L' with
  | false =>
    -- the candidate succeeds
    have hfl0 : y₃.regs sFlag = y₃.regs zero := by rw [hfl₃', hsp, v_zero]; rfl
    have hok : candTest B A₀ i cs j = true := by rw [hct, hsp]; rfl
    wram_exec [hF₃, hfl0, v_one, v_cand]
    refine ⟨by unfold iTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha hne => by wram_simp; exact hmy a ha hne,
      Or.inr ⟨by wram_simp, j, by omega, hok, hnone, by wram_simp; exact hy₃P⟩⟩, by wram_simp⟩
    wram_simp
    exact v_regs q h₁ h₂ h₃ h₄ h₅
  | true =>
    -- the candidate fails
    have hfl1 : y₃.regs sFlag ≠ y₃.regs zero := by rw [hfl₃', hsp, v_zero]; decide
    have hko : candTest B A₀ i cs j = false := by rw [hct, hsp]; rfl
    wram_exec [hF₃, hfl1, v_one, v_cand]
    refine ⟨by unfold iTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ => ?_, by wram_simp; omega, by wram_simp; omega,
      fun a ha hne => by wram_simp; exact hmy a ha hne,
      Or.inl ⟨by wram_simp; exact v_fnd, fun t' ht' => ?_⟩⟩, by wram_simp⟩
    · wram_simp
      exact v_regs q h₁ h₂ h₃ h₄ h₅
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h | h
      · exact hnone t' h
      · rw [h]; exact hko

end BackSelW

end ShortestVectorLIP.WordRAM.IqsW
