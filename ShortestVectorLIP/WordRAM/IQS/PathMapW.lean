import ShortestVectorLIP.WordRAM.IQS.WongWPre
import ShortestVectorLIP.WordRAM.IQS.WongWMap
import ShortestVectorLIP.WordRAM.IQS.FormsFInc

/-!
# [IQS18] on the word RAM: the path maps of the backward selection

The backward selection of the rank increment ([IQS17] Algorithm 2, line 9; `backwardSelect` in
`ShrunkSubspace/IQS/RankIncrement.lean`) tests lists `pathMapGens cs L` spanning
`pathMap cs (span L) = C_last A₀⁻¹ ⋯ C_first A₀⁻¹ (span L)` for members `C = A z` of the blow-up family `A = blowup B d`.
One step maps a list `L'` to `(L'.map (pre A₀) ++ kerList A₀).map (A z *ᵥ ·)` (`pathMapW_take_succ`). This module
computes `pathMapGens cs L` on the word RAM. It proves no numbered lemma of the paper.

## The program (`PathMapW`, 175 registers)

The members `cs` are given by their index words `FinEnum.equiv z` in a word array without header (address `pcs`, length
`ncs`); the backward selection passes a suffix of its buffer. For `s < |cs|`: `PreKerW` (`WongWPre.lean`, bank
`0, …, 159`) on the current list, then `MapMulW` (`WongWMap.lean`, bank `0, …, 146`) on the member array of length one
at `pcs + s`. The address of the current list is kept in a register.

## Costs

For `B` of `m × n` matrices, `|L| = l`, `|cs| = c` and every input number (`B`, `δ`, `adj S`, the vectors of the
intermediate lists) of at most `K` bits, the intermediate lists have at most `l + c n d` vectors
(`length_pathMapGens`), and

* `iterTime m n d l c K = PreKerW.time (m d) (n d) (l + c n d) K + MapMulW.time m n d 1 (l + c n d) K + 25`,
  `time m n d l c K = c (iterTime m n d l c K + 2) + 6`;
* `iterAlloc m n d l c K = PreKerW.alloc (m d) (n d) (l + c n d) K + MapMulW.alloc m n d 1 (l + c n d) K`,
  `alloc m n d l c K = c iterAlloc m n d l c K + c + 1`;

with the closed forms `time ≤ 50200000 (l + 1)(c + 1)²(m + 1)(n + 1)⁵(d + 1)⁵(K + 1)³` and
`alloc ≤ 212200 (l + 1)(c + 1)²(m + 1)(n + 1)⁵(d + 1)⁵(K + 1)²`.

## Main results

* `pathMapW_take_succ`: one step of a path map.
* `PathMapW.exec`, `PathMapW.exec_rename`, `time_mono`, `alloc_mono`, `time_le`, `alloc_le`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

/-- **One step of a path map**: `pathMapGens (cs.take (s + 1)) L` is the list of the products by `A cs[s]` of the
preimages of the vectors of `pathMapGens (cs.take s) L` and of the kernel vectors. -/
theorem pathMapW_take_succ (F : MaxMinorFinder ℚ) {ι m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n]
    [DecidableEq m] [DecidableEq n] (A₀ : Matrix m n ℚ) (A : ι → Matrix m n ℚ) (cs : List ι) (L : List (m → ℚ))
    {s : ℕ} (hs : s < cs.length) :
    pathMapGens F A₀ A (cs.take (s + 1)) L =
      ((pathMapGens F A₀ A (cs.take s) L).map (F.pre A₀) ++ F.kerList A₀).map fun v => A cs[s] *ᵥ v := by
  rw [List.take_add_one, List.getElem?_eq_getElem hs, Option.toList_some, pathMapGens_append]
  rfl

namespace PathMapW

/-! ### Registers and program -/

/-- `PreKerW.pq` in its bank. -/
abbrev kPq : Fin 175 := 140
/-- `PreKerW.pl` in its bank. -/
abbrev kPl : Fin 175 := 141
/-- `PreKerW.beta` in its bank. -/
abbrev kBeta : Fin 175 := 142
/-- `PreKerW.half` in its bank. -/
abbrev kHalf : Fin 175 := 143
/-- `PreKerW.frontier` in its bank. -/
abbrev kFrontier : Fin 175 := 144
/-- `PreKerW.res` in its bank. -/
abbrev kRes : Fin 175 := 145
/-- `MapMulW.pb` in its bank. -/
abbrev mPb : Fin 175 := 128
/-- `MapMulW.dd` in its bank. -/
abbrev mDd : Fin 175 := 129
/-- `MapMulW.pu` in its bank. -/
abbrev mPu : Fin 175 := 130
/-- `MapMulW.pz` in its bank. -/
abbrev mPz : Fin 175 := 131
/-- `MapMulW.nz` in its bank. -/
abbrev mNz : Fin 175 := 132
/-- `MapMulW.beta` in its bank. -/
abbrev mBeta : Fin 175 := 133
/-- `MapMulW.half` in its bank. -/
abbrev mHalf : Fin 175 := 134
/-- `MapMulW.frontier` in its bank. -/
abbrev mFrontier : Fin 175 := 135
/-- `MapMulW.res` in its bank. -/
abbrev mRes : Fin 175 := 136
/-- Input: the family `B` (`RatFamAt`; preserved). -/
abbrev pb : Fin 175 := 160
/-- Input: the blow-up size `d` (preserved). -/
abbrev dd : Fin 175 := 161
/-- Input: the record `A0DataAt` of `A₀` (preserved). -/
abbrev pq : Fin 175 := 162
/-- Input: the list `L` (`FVecListAt`; preserved). -/
abbrev pl : Fin 175 := 163
/-- Input: the address of the word array of the members `cs` (preserved). -/
abbrev pcs : Fin 175 := 164
/-- Input: the number `|cs|` of members (preserved). -/
abbrev ncs : Fin 175 := 165
/-- The radix (preserved). -/
abbrev beta : Fin 175 := 166
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 175 := 167
/-- The frontier. -/
abbrev frontier : Fin 175 := 168
/-- Output: the address of the list `pathMapGens cs L` (`FVecListAt`). -/
abbrev res : Fin 175 := 169
/-- Constant one. -/
abbrev one : Fin 175 := 170
/-- The step index `s`. -/
abbrev ss : Fin 175 := 171
/-- The address of the current list `pathMapGens (cs.take s) L`. -/
abbrev cl : Fin 175 := 172
/-- The address of the preimages and kernel vectors of the current list. -/
abbrev u : Fin 175 := 173
/-- Scratch. -/
abbrev t : Fin 175 := 174

/-- One step: the preimages and kernel vectors of the current list (`PreKerW`), then their products by the member
`cs[s]` (`MapMulW` on the member array of length one at `pcs + s`). -/
def body : Code .standard 175 := ram[
  kPq ← pq; kPl ← cl; kBeta ← beta; kHalf ← half; kFrontier ← frontier;
  ⟪PreKerW.program.rename (natBank (by norm_num))⟫;
  u ← kRes; frontier ← kFrontier; t ← pcs + ss;
  mPb ← pb; mDd ← dd; mPu ← u; mPz ← t; mNz ← one; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪MapMulW.program.rename (natBank (by norm_num))⟫;
  cl ← mRes; frontier ← mFrontier; ss ← ss + one ]

/-- **The path map on the word RAM**: `body` for `s = 0, …, |cs| − 1`, from the list `L`. -/
def program : Code .standard 175 := ram[
  one ← #1; cl ← pl; ss ← #0;
  while ss < ncs do [ ⟪body⟫ ];
  res ← cl ]

/-! ### Costs -/

/-- The bound `l + c n d` on the number of vectors of the intermediate lists. -/
def lmax (n d l c : ℕ) : ℕ := l + c * (n * d)

/-- The instruction bound of one step. -/
def iterTime (m n d l c K : ℕ) : ℕ :=
  PreKerW.time (m * d) (n * d) (lmax n d l c) K + MapMulW.time m n d 1 (lmax n d l c) K + 25

/-- The cells allocated by one step. -/
def iterAlloc (m n d l c K : ℕ) : ℕ :=
  PreKerW.alloc (m * d) (n * d) (lmax n d l c) K + MapMulW.alloc m n d 1 (lmax n d l c) K

/-- The instruction bound, for `m × n` matrices, `l` vectors, `c` members and inputs of at most `K` bits. -/
def time (m n d l c K : ℕ) : ℕ := c * (iterTime m n d l c K + 2) + 6

/-- The cells allocated at the frontier. -/
def alloc (m n d l c K : ℕ) : ℕ := c * iterAlloc m n d l c K + c + 1

/-- `lmax` is monotone. -/
theorem lmax_mono {n n' d d' l l' c c' : ℕ} (hn : n ≤ n') (hd : d ≤ d') (hl : l ≤ l') (hc : c ≤ c') :
    lmax n d l c ≤ lmax n' d' l' c' := by
  unfold lmax
  have := Nat.mul_le_mul hc (Nat.mul_le_mul hn hd)
  omega

/-- `iterTime` is monotone. -/
theorem iterTime_mono {m m' n n' d d' l l' c c' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hl : l ≤ l')
    (hc : c ≤ c') (hK : K ≤ K') : iterTime m n d l c K ≤ iterTime m' n' d' l' c' K' := by
  unfold iterTime
  have h₀ := lmax_mono hn hd hl hc
  have h₁ := PreKerW.time_mono (Nat.mul_le_mul hm hd) (Nat.mul_le_mul hn hd) h₀ hK
  have h₂ := MapMulW.time_mono hm hn hd (le_refl 1) h₀ hK
  omega

/-- `iterAlloc` is monotone. -/
theorem iterAlloc_mono {m m' n n' d d' l l' c c' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hl : l ≤ l')
    (hc : c ≤ c') (hK : K ≤ K') : iterAlloc m n d l c K ≤ iterAlloc m' n' d' l' c' K' := by
  unfold iterAlloc
  have h₀ := lmax_mono hn hd hl hc
  have h₁ := PreKerW.alloc_mono (Nat.mul_le_mul hm hd) (Nat.mul_le_mul hn hd) h₀ hK
  have h₂ := MapMulW.alloc_mono hm hn hd (le_refl 1) h₀ hK
  omega

/-- `time` is monotone. -/
theorem time_mono {m m' n n' d d' l l' c c' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hl : l ≤ l')
    (hc : c ≤ c') (hK : K ≤ K') : time m n d l c K ≤ time m' n' d' l' c' K' := by
  unfold time
  have := Nat.mul_le_mul hc (Nat.add_le_add_right (iterTime_mono hm hn hd hl hc hK) 2)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' n n' d d' l l' c c' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hd : d ≤ d') (hl : l ≤ l')
    (hc : c ≤ c') (hK : K ≤ K') : alloc m n d l c K ≤ alloc m' n' d' l' c' K' := by
  unfold alloc
  have := Nat.mul_le_mul hc (iterAlloc_mono hm hn hd hl hc hK)
  omega

/-! ### Closed forms -/

/-- `x + y + 1 ≤ (x + 1)(y + 1)`. -/
private theorem add_add_one_le (x y : ℕ) : x + y + 1 ≤ (x + 1) * (y + 1) := by
  have e : (x + 1) * (y + 1) = x * y + x + y + 1 := by ring
  omega

/-- `x y + 1 ≤ (x + 1)(y + 1)`. -/
private theorem mul_add_one_le' (x y : ℕ) : x * y + 1 ≤ (x + 1) * (y + 1) := by
  have e : (x + 1) * (y + 1) = x * y + x + y + 1 := by ring
  omega

/-- `l + c n d + 1 ≤ (l + 1)(c + 1)(n + 1)(d + 1)`. -/
theorem lmax_add_one_le (n d l c : ℕ) : lmax n d l c + 1 ≤ (l + 1) * (c + 1) * (n + 1) * (d + 1) := by
  unfold lmax
  have h₁ := add_add_one_le l (c * (n * d))
  have h₂ := mul_add_one_le' c (n * d)
  have h₃ := mul_add_one_le' n d
  calc l + c * (n * d) + 1 ≤ (l + 1) * (c * (n * d) + 1) := h₁
    _ ≤ (l + 1) * ((c + 1) * (n * d + 1)) := Nat.mul_le_mul_left _ h₂
    _ ≤ (l + 1) * ((c + 1) * ((n + 1) * (d + 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₃)
    _ = (l + 1) * (c + 1) * (n + 1) * (d + 1) := by ring

/-- **Closed form of one step.** -/
theorem iterTime_le (m n d l c K : ℕ) : iterTime m n d l c K ≤
    50100000 * ((l + 1) * (c + 1) * (m + 1) * (n + 1) ^ 5 * (d + 1) ^ 5 * (K + 1) ^ 3) := by
  have hL := lmax_add_one_le n d l c
  have h₁ := PreKerW.time_le (m * d) (n * d) (lmax n d l c) K
  have h₂ := MapMulW.time_le m n d 1 (lmax n d l c) K
  have hnd := mul_add_one_le' n d
  obtain ⟨Lm, hLm⟩ : ∃ v, lmax n d l c + 1 = v := ⟨_, rfl⟩
  obtain ⟨Lf, hLf⟩ : ∃ v, l + 1 = v := ⟨_, rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ v, c + 1 = v := ⟨_, rfl⟩
  obtain ⟨Mf, hMf⟩ : ∃ v, m + 1 = v := ⟨_, rfl⟩
  obtain ⟨Nf, hNf⟩ : ∃ v, n + 1 = v := ⟨_, rfl⟩
  obtain ⟨Df, hDf⟩ : ∃ v, d + 1 = v := ⟨_, rfl⟩
  obtain ⟨Rf, hRf⟩ : ∃ v, K + 1 = v := ⟨_, rfl⟩
  obtain ⟨Pf, hPf⟩ : ∃ v, n * d + 1 = v := ⟨_, rfl⟩
  rw [hLm, hPf, hRf] at h₁
  rw [hLm, hMf, hNf, hDf, hRf] at h₂
  rw [hLm, hLf, hCf, hNf, hDf] at hL
  rw [hPf, hNf, hDf] at hnd
  have hM1 : 1 ≤ Mf := by omega
  have hN1 : 1 ≤ Nf := by omega
  have hD1 : 1 ≤ Df := by omega
  have hC1 : 1 ≤ Cf := by omega
  have hL1 : 1 ≤ Lf := by omega
  have hR1 : 1 ≤ Rf := by omega
  rw [hLf, hCf, hMf, hNf, hDf, hRf]
  obtain ⟨X, hX⟩ : ∃ v, Lf * Cf * Mf * Nf ^ 5 * Df ^ 5 * Rf ^ 3 = v := ⟨_, rfl⟩
  have hP4 : Pf ^ 4 ≤ Nf ^ 4 * Df ^ 4 := by
    calc Pf ^ 4 ≤ (Nf * Df) ^ 4 := Nat.pow_le_pow_left hnd 4
      _ = Nf ^ 4 * Df ^ 4 := by ring
  have hT₁ : PreKerW.time (m * d) (n * d) (lmax n d l c) K ≤ 50000100 * X := by
    calc PreKerW.time (m * d) (n * d) (lmax n d l c) K ≤ 50000100 * Lm * Pf ^ 4 * Rf ^ 3 := h₁
      _ ≤ 50000100 * (Lf * Cf * Nf * Df) * (Nf ^ 4 * Df ^ 4) * Rf ^ 3 := by gcongr
      _ = 50000100 * (Lf * Cf * 1 * Nf ^ 5 * Df ^ 5 * Rf ^ 3) := by ring
      _ ≤ 50000100 * X := by rw [← hX]; gcongr
  have hT₂ : MapMulW.time m n d 1 (lmax n d l c) K ≤ 80280 * X := by
    calc MapMulW.time m n d 1 (lmax n d l c) K ≤ 40140 * (1 + 1) * Lm * Mf * Nf ^ 3 * Df * Rf ^ 3 := h₂
      _ ≤ 40140 * (1 + 1) * (Lf * Cf * Nf * Df) * Mf * Nf ^ 3 * Df * Rf ^ 3 := by gcongr
      _ = 80280 * (Lf * Cf * Mf * Nf ^ 4 * Df ^ 2 * Rf ^ 3) := by ring
      _ ≤ 80280 * X := by
        rw [← hX]
        have hn45 : Nf ^ 4 ≤ Nf ^ 5 := Nat.pow_le_pow_right hN1 (by norm_num)
        have hd25 : Df ^ 2 ≤ Df ^ 5 := Nat.pow_le_pow_right hD1 (by norm_num)
        gcongr
  have hX1 : 1 ≤ X := by
    rw [← hX]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hL1 hC1) hM1)
      (Nat.one_le_pow _ _ hN1)) (Nat.one_le_pow _ _ hD1)) (Nat.one_le_pow _ _ hR1)
  unfold iterTime
  omega

/-- **Closed form of `time`.** `PathMapW.time m n d l c K ≤ 50200000 (l + 1)(c + 1)²(m + 1)(n + 1)⁵(d + 1)⁵(K + 1)³`. -/
theorem time_le (m n d l c K : ℕ) :
    time m n d l c K ≤ 50200000 * (l + 1) * (c + 1) ^ 2 * (m + 1) * (n + 1) ^ 5 * (d + 1) ^ 5 * (K + 1) ^ 3 := by
  have h := iterTime_le m n d l c K
  obtain ⟨X, hX⟩ : ∃ v, (l + 1) * (c + 1) * (m + 1) * (n + 1) ^ 5 * (d + 1) ^ 5 * (K + 1) ^ 3 = v := ⟨_, rfl⟩
  rw [hX] at h
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have e₁ : 50200000 * (l + 1) * (c + 1) ^ 2 * (m + 1) * (n + 1) ^ 5 * (d + 1) ^ 5 * (K + 1) ^ 3 =
      50200000 * ((c + 1) * X) := by rw [← hX]; ring
  rw [e₁]
  unfold time
  have h₂ : c * (iterTime m n d l c K + 2) ≤ c * (50100002 * X) := Nat.mul_le_mul_left _ (by omega)
  have e₂ : c * (50100002 * X) = 50100002 * (c * X) := by ring
  have e₃ : 50200000 * ((c + 1) * X) = 50200000 * (c * X) + 50200000 * X := by ring
  omega

/-- **Closed form of one step's allocation.** -/
theorem iterAlloc_le (m n d l c K : ℕ) : iterAlloc m n d l c K ≤
    212100 * ((l + 1) * (c + 1) * (m + 1) * (n + 1) ^ 5 * (d + 1) ^ 5 * (K + 1) ^ 2) := by
  have hL := lmax_add_one_le n d l c
  have h₁ := PreKerW.alloc_le (m * d) (n * d) (lmax n d l c) K
  have h₂ := MapMulW.alloc_le m n d 1 (lmax n d l c) K
  have hnd := mul_add_one_le' n d
  obtain ⟨Lm, hLm⟩ : ∃ v, lmax n d l c + 1 = v := ⟨_, rfl⟩
  obtain ⟨Lf, hLf⟩ : ∃ v, l + 1 = v := ⟨_, rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ v, c + 1 = v := ⟨_, rfl⟩
  obtain ⟨Mf, hMf⟩ : ∃ v, m + 1 = v := ⟨_, rfl⟩
  obtain ⟨Nf, hNf⟩ : ∃ v, n + 1 = v := ⟨_, rfl⟩
  obtain ⟨Df, hDf⟩ : ∃ v, d + 1 = v := ⟨_, rfl⟩
  obtain ⟨Rf, hRf⟩ : ∃ v, K + 1 = v := ⟨_, rfl⟩
  obtain ⟨Pf, hPf⟩ : ∃ v, n * d + 1 = v := ⟨_, rfl⟩
  rw [hLm, hPf, hRf] at h₁
  rw [hLm, hMf, hNf, hDf, hRf] at h₂
  rw [hLm, hLf, hCf, hNf, hDf] at hL
  rw [hPf, hNf, hDf] at hnd
  have hM1 : 1 ≤ Mf := by omega
  have hN1 : 1 ≤ Nf := by omega
  have hD1 : 1 ≤ Df := by omega
  have hC1 : 1 ≤ Cf := by omega
  have hL1 : 1 ≤ Lf := by omega
  have hR1 : 1 ≤ Rf := by omega
  rw [hLf, hCf, hMf, hNf, hDf, hRf]
  obtain ⟨X, hX⟩ : ∃ v, Lf * Cf * Mf * Nf ^ 5 * Df ^ 5 * Rf ^ 2 = v := ⟨_, rfl⟩
  have hP4 : Pf ^ 4 ≤ Nf ^ 4 * Df ^ 4 := by
    calc Pf ^ 4 ≤ (Nf * Df) ^ 4 := Nat.pow_le_pow_left hnd 4
      _ = Nf ^ 4 * Df ^ 4 := by ring
  have hA₁ : PreKerW.alloc (m * d) (n * d) (lmax n d l c) K ≤ 210005 * X := by
    calc PreKerW.alloc (m * d) (n * d) (lmax n d l c) K ≤ 210005 * Lm * Pf ^ 4 * Rf ^ 2 := h₁
      _ ≤ 210005 * (Lf * Cf * Nf * Df) * (Nf ^ 4 * Df ^ 4) * Rf ^ 2 := by gcongr
      _ = 210005 * (Lf * Cf * 1 * Nf ^ 5 * Df ^ 5 * Rf ^ 2) := by ring
      _ ≤ 210005 * X := by rw [← hX]; gcongr
  have hA₂ : MapMulW.alloc m n d 1 (lmax n d l c) K ≤ 2040 * X := by
    calc MapMulW.alloc m n d 1 (lmax n d l c) K ≤ 1020 * (1 + 1) * Lm * Mf * Nf ^ 3 * Df ^ 2 * Rf ^ 2 := h₂
      _ ≤ 1020 * (1 + 1) * (Lf * Cf * Nf * Df) * Mf * Nf ^ 3 * Df ^ 2 * Rf ^ 2 := by gcongr
      _ = 2040 * (Lf * Cf * Mf * Nf ^ 4 * Df ^ 3 * Rf ^ 2) := by ring
      _ ≤ 2040 * X := by
        rw [← hX]
        have hn45 : Nf ^ 4 ≤ Nf ^ 5 := Nat.pow_le_pow_right hN1 (by norm_num)
        have hd35 : Df ^ 3 ≤ Df ^ 5 := Nat.pow_le_pow_right hD1 (by norm_num)
        gcongr
  unfold iterAlloc
  omega

/-- **Closed form of `alloc`.** `PathMapW.alloc m n d l c K ≤ 212200 (l + 1)(c + 1)²(m + 1)(n + 1)⁵(d + 1)⁵(K + 1)²`. -/
theorem alloc_le (m n d l c K : ℕ) :
    alloc m n d l c K ≤ 212200 * (l + 1) * (c + 1) ^ 2 * (m + 1) * (n + 1) ^ 5 * (d + 1) ^ 5 * (K + 1) ^ 2 := by
  have h := iterAlloc_le m n d l c K
  obtain ⟨X, hX⟩ : ∃ v, (l + 1) * (c + 1) * (m + 1) * (n + 1) ^ 5 * (d + 1) ^ 5 * (K + 1) ^ 2 = v := ⟨_, rfl⟩
  rw [hX] at h
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hcX : c ≤ c * X := Nat.le_mul_of_pos_right c (by omega)
  have e₁ : 212200 * (l + 1) * (c + 1) ^ 2 * (m + 1) * (n + 1) ^ 5 * (d + 1) ^ 5 * (K + 1) ^ 2 =
      212200 * ((c + 1) * X) := by rw [← hX]; ring
  rw [e₁]
  unfold alloc
  have h₂ : c * iterAlloc m n d l c K ≤ c * (212100 * X) := Nat.mul_le_mul_left _ h
  have e₂ : c * (212100 * X) = 212100 * (c * X) := by ring
  have e₃ : 212200 * ((c + 1) * X) = 212200 * (c * X) + 212200 * X := by ring
  omega

/-! ### The loop -/

variable {p m n d : ℕ}

/-- The invariant of the loop after `s` steps, from the data `y₀` at its start (frontier `f`): the registers at or
above `160` other than the frontier, the step index, the list registers and the scratch, the frontier, the memory below
`f`, and the list `pathMapGens (cs.take s) L` at the address in `cl`. -/
def Inv (w : ℕ) (y₀ : Data 175) (B : Fin p → Matrix (Fin m) (Fin n) ℚ) (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ)
    (cs : List (Fin p × Fin d × Fin d)) (L : List (Fin m × Fin d → ℚ)) (f A : ℕ) (s : ℕ) (y : Data 175) : Prop :=
  (∀ q : Fin 175, 160 ≤ q.val → q ≠ frontier → q ≠ ss → q ≠ cl → q ≠ u → q ≠ t → y.regs q = y₀.regs q) ∧
  f ≤ y.regs frontier ∧ y.regs frontier ≤ f + s * A ∧ (∀ a < f, y.mem a = y₀.mem a) ∧
  FVecListAt w y.mem (y.regs cl) (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) (cs.take s) L) (y.regs frontier)

set_option maxHeartbeats 4000000 in
/-- **One step.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (y₀ : Data 175) {K f PB PQ PCS : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    {cs : List (Fin p × Fin d × Fin d)} {L : List (Fin m × Fin d → ℚ)}
    (r_pb : y₀.regs pb = PB) (r_dd : y₀.regs dd = d) (r_pq : y₀.regs pq = PQ) (r_pcs : y₀.regs pcs = PCS)
    (r_beta : y₀.regs beta = radix w) (r_half : y₀.regs half = w / 2) (r_one : y₀.regs one = 1)
    (hB : RatFamAt w y₀.mem PB B f) (hQ : A0DataAt w y₀.mem PQ A₀ f)
    (hcs : ∀ (t : ℕ) (ht : t < cs.length), y₀.mem (PCS + t) = FinEnum.equiv cs[t]) (hcsf : PCS + cs.length ≤ f)
    (hBb : ∀ i a b, ratBits (B i a b) ≤ K) (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hLb : ∀ s < cs.length, ∀ v ∈ pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) (cs.take s) L, ∀ j,
      ratBits (v j) ≤ K)
    (hUb : ∀ s < cs.length, ∀ v ∈ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) (cs.take s) L).map
      (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (v j) ≤ K)
    (hfit : Fits w (f + cs.length * iterAlloc m n d L.length cs.length K + cs.length)) (y : Data 175)
    (hy : Inv w y₀ B A₀ cs L f (iterAlloc m n d L.length cs.length K) (y.regs ss) y)
    (hlt : y.regs ss < cs.length) :
    ∃ z, ExecWithin w body y z (iterTime m n d L.length cs.length K) ∧
      Inv w y₀ B A₀ cs L f (iterAlloc m n d L.length cs.length K) (y.regs ss + 1) z ∧
      z.regs ss = y.regs ss + 1 := by
  obtain ⟨s, hs⟩ : ∃ s, y.regs ss = s := ⟨_, rfl⟩
  rw [hs] at hy hlt ⊢
  obtain ⟨hregs, hF0, hF1, hmem, hcl⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF0 hF1 hcl
  obtain ⟨CL, hCL⟩ : ∃ c, y.regs cl = c := ⟨_, rfl⟩
  rw [hCL] at hcl
  set A := iterAlloc m n d L.length cs.length K with hAdef
  have hAsum : PreKerW.alloc (m * d) (n * d) (lmax n d L.length cs.length) K +
      MapMulW.alloc m n d 1 (lmax n d L.length cs.length) K = A := rfl
  have hAt : F + A ≤ f + cs.length * A := by
    have : (s + 1) * A ≤ cs.length * A := Nat.mul_le_mul_right A hlt
    rw [Nat.succ_mul] at this; omega
  have g : ∀ q : Fin 175, 160 ≤ q.val → q ≠ frontier → q ≠ ss → q ≠ cl → q ≠ u → q ≠ t →
      y.regs q = y₀.regs q := hregs
  have s_pb : y.regs pb = PB := by
    rw [g pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_pb]
  have s_dd : y.regs dd = d := by
    rw [g dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_dd]
  have s_pq : y.regs pq = PQ := by
    rw [g pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_pq]
  have s_pcs : y.regs pcs = PCS := by
    rw [g pcs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_pcs]
  have s_beta : y.regs beta = radix w := by
    rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_beta]
  have s_half : y.regs half = w / 2 := by
    rw [g half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_half]
  have s_one : y.regs one = 1 := by
    rw [g one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_one]
  -- the lists and their lengths
  set Ls := pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) (cs.take s) L with hLs
  set Us := Ls.map (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀ with hUs
  have hcn : FinEnum.card (Fin n × Fin d) = n * d := finEnum_card_fin_prod n d
  have hcm : FinEnum.card (Fin m × Fin d) = m * d := finEnum_card_fin_prod m d
  have hlenL : Ls.length = L.length + s * (n * d) := by
    rw [hLs, length_pathMapGens, List.length_take, Nat.min_eq_left hlt.le, hcn]
  have hlenU : Us.length = L.length + s * (n * d) + n * d := by
    rw [hUs, List.length_append, List.length_map, hlenL, bareiss_kerList_length, hcn]
  have hlL : Ls.length ≤ lmax n d L.length cs.length := by
    rw [hlenL]; unfold lmax
    have := Nat.mul_le_mul_right (n * d) hlt.le
    omega
  have hlU : Us.length ≤ lmax n d L.length cs.length := by
    rw [hlenU]; unfold lmax
    have := Nat.mul_le_mul_right (n * d) (show s + 1 ≤ cs.length by omega)
    rw [Nat.succ_mul] at this
    omega
  have hT₁ : PreKerW.time (FinEnum.card (Fin m × Fin d)) (FinEnum.card (Fin n × Fin d)) Ls.length K ≤
      PreKerW.time (m * d) (n * d) (lmax n d L.length cs.length) K := by
    rw [hcm, hcn]; exact PreKerW.time_mono le_rfl le_rfl hlL le_rfl
  have hA₁ : PreKerW.alloc (FinEnum.card (Fin m × Fin d)) (FinEnum.card (Fin n × Fin d)) Ls.length K ≤
      PreKerW.alloc (m * d) (n * d) (lmax n d L.length cs.length) K := by
    rw [hcm, hcn]; exact PreKerW.alloc_mono le_rfl le_rfl hlL le_rfl
  have hT₂ : MapMulW.time m n d [cs[s]].length Us.length K ≤ MapMulW.time m n d 1 (lmax n d L.length cs.length) K :=
    MapMulW.time_mono le_rfl le_rfl le_rfl (by simp) hlU le_rfl
  have hA₂ : MapMulW.alloc m n d [cs[s]].length Us.length K ≤
      MapMulW.alloc m n d 1 (lmax n d L.length cs.length) K :=
    MapMulW.alloc_mono le_rfl le_rfl le_rfl (by simp) hlU le_rfl
  have hQ₀ : A0DataAt w y.mem PQ A₀ F := (hQ.mono_mem hmem).mono hF0
  have hB₀ : RatFamAt w y.mem PB B F := (hB.mono_mem hmem).mono hF0
  have hcsF : PCS + s < F := by omega
  have hcell : y.mem (PCS + s) = FinEnum.equiv cs[s] := by rw [hmem _ (by omega), hcs s hlt]
  have hf₁ : Fits w (PCS + s) := hfit.of_le (by omega)
  have hf₂ : Fits w (s + 1) := hfit.of_le (by omega)
  -- the preimages and kernel vectors
  unfold body
  wram_exec [s_pq, hCL, s_beta, s_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (PreKerW.exec hw (x₁.comap (natBank (k := 160) (n := 175) (by norm_num))) (M := A₀) (L := Ls) (K := K)
    (f := F)
    (by show x₁.regs kBeta = radix w; subst hx₁; wram_simp [s_beta])
    (by show x₁.regs kHalf = w / 2; subst hx₁; wram_simp [s_half])
    (by show x₁.regs kFrontier = F; subst hx₁; wram_simp [hF])
    (by show A0DataAt w x₁.mem (x₁.regs kPq) A₀ F; rw [em₁]; subst hx₁; wram_simp [s_pq]; exact hQ₀)
    (by show FVecListAt w x₁.mem (x₁.regs kPl) Ls F; rw [em₁]; subst hx₁; wram_simp [hCL]; exact hcl)
    hδb hadjb (hLb s hlt) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hU₁, hlo₁, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs kFrontier = F' := ⟨_, rfl⟩
  obtain ⟨U₁, hU₁e⟩ : ∃ q, y₁.regs kRes = q := ⟨_, rfl⟩
  have hU₁' : FVecListAt w y₁.mem U₁ Us F₁ := by rw [← hF₁, ← hU₁e]; exact hU₁
  have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + PreKerW.alloc (m * d) (n * d) (lmax n d L.length cs.length) K := by
    have : F₁ ≤ F + PreKerW.alloc (FinEnum.card (Fin m × Fin d)) (FinEnum.card (Fin n × Fin d)) Ls.length K := by
      rw [← hF₁]; exact hhi₁
    omega
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have k₁ : ∀ q : Fin 175, 160 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ hq)
  have kr₁ : ∀ q : Fin 175, 160 ≤ q.val → y₁.regs q = y.regs q := fun q hq => by
    rw [k₁ q hq]
    have m₁ : q ≠ kPq := RatVec.fin_ne_of_lt hq (by decide)
    have m₂ : q ≠ kPl := RatVec.fin_ne_of_lt hq (by decide)
    have m₃ : q ≠ kBeta := RatVec.fin_ne_of_lt hq (by decide)
    have m₄ : q ≠ kHalf := RatVec.fin_ne_of_lt hq (by decide)
    have m₅ : q ≠ kFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₁; wram_simp
  have t_pb : y₁.regs pb = PB := by rw [kr₁ pb (by decide), s_pb]
  have t_dd : y₁.regs dd = d := by rw [kr₁ dd (by decide), s_dd]
  have t_pcs : y₁.regs pcs = PCS := by rw [kr₁ pcs (by decide), s_pcs]
  have t_ss : y₁.regs ss = s := by rw [kr₁ ss (by decide), hs]
  have t_one : y₁.regs one = 1 := by rw [kr₁ one (by decide), s_one]
  have t_beta : y₁.regs beta = radix w := by rw [kr₁ beta (by decide), s_beta]
  have t_half : y₁.regs half = w / 2 := by rw [kr₁ half (by decide), s_half]
  have hB₁ : RatFamAt w y₁.mem PB B F₁ := (hB₀.mono_mem hm₁).mono hlo₁'
  have hcell₁ : y₁.mem (PCS + s) = FinEnum.equiv cs[s] := by rw [hm₁ _ hcsF, hcell]
  -- the products by `cs[s]`
  wram_exec [hU₁e, hF₁, t_pcs, t_ss, t_pb, t_dd, t_one, t_beta, t_half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hpz : x₂.regs mPz = PCS + s := by subst hx₂; wram_simp [t_pcs, t_ss]
  wram_call (MapMulW.exec hw (x₂.comap (natBank (k := 147) (n := 175) (by norm_num))) (B := B) (zs := [cs[s]])
    (U := Us) (K := K) (f := F₁)
    (by show x₂.regs mBeta = radix w; subst hx₂; wram_simp [t_beta])
    (by show x₂.regs mHalf = w / 2; subst hx₂; wram_simp [t_half])
    (by show x₂.regs mFrontier = F₁; subst hx₂; wram_simp [hF₁])
    (by show x₂.regs mDd = d; subst hx₂; wram_simp [t_dd])
    (by show RatFamAt w x₂.mem (x₂.regs mPb) B F₁; rw [em₂]; subst hx₂; wram_simp [t_pb]; exact hB₁)
    (by show FVecListAt w x₂.mem (x₂.regs mPu) Us F₁; rw [em₂]; subst hx₂; wram_simp [hU₁e]; exact hU₁')
    (by show x₂.regs mNz = [cs[s]].length; subst hx₂; wram_simp [t_one]; rfl)
    (fun t ht => by
      have ht' : t < 1 := ht
      have ht0 : t = 0 := by omega
      subst ht0
      show x₂.mem (x₂.regs mPz + 0) = _
      rw [em₂, hpz, Nat.add_zero, hcell₁]
      rfl)
    (by show x₂.regs mPz + [cs[s]].length ≤ F₁; rw [hpz, List.length_singleton]; omega)
    hBb (hUb s hlt) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hL₂, hlo₂, hhi₂, hmem₂, -, -, -, -, -, -, -⟩, hout₂⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  have hnext : ([cs[s]].flatMap fun z => Us.map fun v => blowup B d z *ᵥ v) =
      pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) (cs.take (s + 1)) L := by
    rw [List.flatMap_singleton, pathMapW_take_succ _ _ _ _ _ hlt]
  have hL₂' : FVecListAt w y₂.mem (y₂.regs mRes)
      (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) (cs.take (s + 1)) L) F₂ := by
    rw [← hF₂, ← hnext]; exact hL₂
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + MapMulW.alloc m n d 1 (lmax n d L.length cs.length) K := by
    have : F₂ ≤ F₁ + MapMulW.alloc m n d [cs[s]].length Us.length K := by rw [← hF₂]; exact hhi₂
    omega
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have k₂ : ∀ q : Fin 175, 147 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  have kr₂ : ∀ q : Fin 175, 160 ≤ q.val → q ≠ u → q ≠ t → q ≠ frontier → y₂.regs q = y₁.regs q :=
    fun q hq n₁ n₂ n₃ => by
    rw [k₂ q (by omega)]
    have m₁ : q ≠ mPb := RatVec.fin_ne_of_lt hq (by decide)
    have m₂ : q ≠ mDd := RatVec.fin_ne_of_lt hq (by decide)
    have m₃ : q ≠ mPu := RatVec.fin_ne_of_lt hq (by decide)
    have m₄ : q ≠ mPz := RatVec.fin_ne_of_lt hq (by decide)
    have m₅ : q ≠ mNz := RatVec.fin_ne_of_lt hq (by decide)
    have m₆ : q ≠ mBeta := RatVec.fin_ne_of_lt hq (by decide)
    have m₇ : q ≠ mHalf := RatVec.fin_ne_of_lt hq (by decide)
    have m₈ : q ≠ mFrontier := RatVec.fin_ne_of_lt hq (by decide)
    subst hx₂; wram_simp
  have v_ss : y₂.regs ss = s := by rw [kr₂ ss (by decide) (by decide) (by decide) (by decide), t_ss]
  have v_one : y₂.regs one = 1 := by rw [kr₂ one (by decide) (by decide) (by decide) (by decide), t_one]
  have hmy : ∀ a < f, y₂.mem a = y₀.mem a := fun a ha => by
    rw [hm₂ a (by omega), hm₁ a (by omega), hmem a ha]
  wram_exec [hF₂, v_ss, v_one]
  refine ⟨by unfold iterTime; omega, ⟨fun q h₁ h₂ h₃ h₄ h₅ h₆ => ?_, by wram_simp; omega, ?_,
    fun a ha => by wram_simp; exact hmy a ha, ?_⟩, by wram_simp⟩
  · wram_simp
    rw [kr₂ q h₁ h₅ h₆ h₂, kr₁ q h₁]
    exact g q h₁ h₂ h₃ h₄ h₅ h₆
  · wram_simp
    rw [Nat.succ_mul]
    omega
  · wram_simp
    exact hL₂'

/-! ### The program -/

set_option maxHeartbeats 1000000 in
/-- **The path map on the word RAM.** For `w ≥ 2`, a family `B` of `p` rational `m × n` matrices at `pb`
(`RatFamAt`), `d` in `dd`, the record `A0DataAt` of `A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ` at `pq`, a list
`L` of vectors at `pl` (`FVecListAt`), and a word array at `pcs` of the index words `FinEnum.equiv cs[t]` of a list
`cs` of members of `blowup B d`, all below the frontier `f`, `|cs|` in `ncs`, every entry of `B`, `δ`, `adj S`, of the
intermediate lists `pathMapGens (cs.take s) L` and of their preimage lists (`s < |cs|`) of at most `K` bits, the radix
in `beta`, `w / 2` in `half`, and the largest address `f + alloc m n d |L| |cs| K` fitting a word, the program writes
`pathMapGens bareiss A₀ (blowup B d) cs L` (`FVecListAt`) and leaves its address in `res`, within
`time m n d |L| |cs| K` instructions; all new cells lie in `[f, f + alloc m n d |L| |cs| K)`. Memory below `f`, the
radix, `half` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 175) {K f : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ} {cs : List (Fin p × Fin d × Fin d)}
    {L : List (Fin m × Fin d → ℚ)}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hdd : x.regs dd = d) (hB : RatFamAt w x.mem (x.regs pb) B f) (hQ : A0DataAt w x.mem (x.regs pq) A₀ f)
    (hL : FVecListAt w x.mem (x.regs pl) L f) (hncs : x.regs ncs = cs.length)
    (hcs : ∀ (t : ℕ) (ht : t < cs.length), x.mem (x.regs pcs + t) = FinEnum.equiv cs[t])
    (hcsf : x.regs pcs + cs.length ≤ f)
    (hBb : ∀ i a b, ratBits (B i a b) ≤ K) (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hLb : ∀ s < cs.length, ∀ v ∈ pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) (cs.take s) L, ∀ j,
      ratBits (v j) ≤ K)
    (hUb : ∀ s < cs.length, ∀ v ∈ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) (cs.take s) L).map
      (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (v j) ≤ K)
    (hfit : Fits w (f + alloc m n d L.length cs.length K)) :
    ∃ y, ExecWithin w program x y (time m n d L.length cs.length K) ∧
      FVecListAt w y.mem (y.regs res) (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs L) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc m n d L.length cs.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pb = x.regs pb ∧
      y.regs dd = d ∧ y.regs pq = x.regs pq ∧ y.regs pl = x.regs pl ∧ y.regs pcs = x.regs pcs ∧
      y.regs ncs = cs.length := by
  obtain ⟨PB, hPB⟩ : ∃ q, x.regs pb = q := ⟨_, rfl⟩
  obtain ⟨PQ, hPQ⟩ : ∃ q, x.regs pq = q := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ q, x.regs pl = q := ⟨_, rfl⟩
  obtain ⟨PCS, hPCS⟩ : ∃ q, x.regs pcs = q := ⟨_, rfl⟩
  rw [hPB] at hB ⊢
  rw [hPQ] at hQ ⊢
  rw [hPL] at hL ⊢
  rw [hPCS] at hcs hcsf ⊢
  have hal : alloc m n d L.length cs.length K = cs.length * iterAlloc m n d L.length cs.length K + cs.length + 1 :=
    rfl
  rw [hal] at hfit ⊢
  have h1 : Fits w 1 := fits_one (by omega)
  unfold program
  wram_exec [hPL]
  refine WP.name fun x₀ hx₀ => ?_
  have e_mem : x₀.mem = x.mem := by subst hx₀; rfl
  have e_ss : x₀.regs ss = 0 := by subst hx₀; wram_simp
  have e_cl : x₀.regs cl = PL := by subst hx₀; wram_simp [hPL]
  have e_one : x₀.regs one = 1 := by subst hx₀; wram_simp
  have e_r : ∀ q : Fin 175, q ≠ one → q ≠ cl → q ≠ ss → x₀.regs q = x.regs q := by
    intro q h₁ h₂ h₃; subst hx₀; wram_simp
  have e_pb : x₀.regs pb = PB := by rw [e_r pb (by decide) (by decide) (by decide), hPB]
  have e_dd : x₀.regs dd = d := by rw [e_r dd (by decide) (by decide) (by decide), hdd]
  have e_pq : x₀.regs pq = PQ := by rw [e_r pq (by decide) (by decide) (by decide), hPQ]
  have e_pl : x₀.regs pl = PL := by rw [e_r pl (by decide) (by decide) (by decide), hPL]
  have e_pcs : x₀.regs pcs = PCS := by rw [e_r pcs (by decide) (by decide) (by decide), hPCS]
  have e_ncs : x₀.regs ncs = cs.length := by rw [e_r ncs (by decide) (by decide) (by decide), hncs]
  have e_beta : x₀.regs beta = radix w := by rw [e_r beta (by decide) (by decide) (by decide), hbeta]
  have e_half : x₀.regs half = w / 2 := by rw [e_r half (by decide) (by decide) (by decide), hhalf]
  have e_fr : x₀.regs frontier = f := by rw [e_r frontier (by decide) (by decide) (by decide), hf]
  have hI₀ : Inv w x₀ B A₀ cs L f (iterAlloc m n d L.length cs.length K) (x₀.regs ss) x₀ := by
    rw [e_ss]
    refine ⟨fun _ _ _ _ _ _ _ => rfl, by rw [e_fr], by rw [e_fr]; omega, fun _ _ => rfl, ?_⟩
    rw [e_cl, e_fr, e_mem, List.take_zero]
    exact hL
  obtain ⟨y, hrun, ⟨hregs, hF0, hF1, hmem, hcl⟩, -⟩ := ExecWithin.loop_count (index := ss) (limit := ncs)
    (N := cs.length) (T := iterTime m n d L.length cs.length K) (body := body)
    (Inv w x₀ B A₀ cs L f (iterAlloc m n d L.length cs.length K))
    (fun z hz => by rw [hz.1 ncs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_ncs])
    (body_exec hw x₀ e_pb e_dd e_pq e_pcs e_beta e_half e_one (by rw [e_mem]; exact hB) (by rw [e_mem]; exact hQ)
      (by rw [e_mem]; exact hcs) hcsf hBb hδb hadjb hLb hUb (hfit.of_le (by omega)))
    (by omega) hI₀
  rw [e_ss, Nat.sub_zero] at hrun
  rw [List.take_length] at hcl
  have g : ∀ q : Fin 175, 160 ≤ q.val → q ≠ frontier → q ≠ ss → q ≠ cl → q ≠ u → q ≠ t →
      y.regs q = x₀.regs q := hregs
  refine WP.of_execWithin hrun ?_
  wram_exec []
  refine ⟨by unfold time; omega, ?_, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hmem a ha, e_mem], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp
    exact hcl
  · wram_simp
    rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_beta]
  · wram_simp
    rw [g half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_half]
  · wram_simp
    rw [g pb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_pb]
  · wram_simp
    rw [g dd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_dd]
  · wram_simp
    rw [g pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_pq]
  · wram_simp
    rw [g pl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_pl]
  · wram_simp
    rw [g pcs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_pcs]
  · wram_simp
    rw [g ncs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e_ncs]

/-- **The path map on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 175 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r) {K f : ℕ}
    {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ}
    {cs : List (Fin p × Fin d × Fin d)} {L : List (Fin m × Fin d → ℚ)}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hdd : x.regs (g dd) = d) (hB : RatFamAt w x.mem (x.regs (g pb)) B f)
    (hQ : A0DataAt w x.mem (x.regs (g pq)) A₀ f) (hL : FVecListAt w x.mem (x.regs (g pl)) L f)
    (hncs : x.regs (g ncs) = cs.length)
    (hcs : ∀ (t : ℕ) (ht : t < cs.length), x.mem (x.regs (g pcs) + t) = FinEnum.equiv cs[t])
    (hcsf : x.regs (g pcs) + cs.length ≤ f)
    (hBb : ∀ i a b, ratBits (B i a b) ≤ K) (hδb : ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ K)
    (hadjb : ∀ a c, ratBits ((A₀.submatrix (MaxMinorFinder.bareissMinor A₀).rows
      (MaxMinorFinder.bareissMinor A₀).cols).adjugate a c) ≤ K)
    (hLb : ∀ s < cs.length, ∀ v ∈ pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) (cs.take s) L, ∀ j,
      ratBits (v j) ≤ K)
    (hUb : ∀ s < cs.length, ∀ v ∈ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) (cs.take s) L).map
      (MaxMinorFinder.bareiss.pre A₀) ++ MaxMinorFinder.bareiss.kerList A₀, ∀ j, ratBits (v j) ≤ K)
    (hfit : Fits w (f + alloc m n d L.length cs.length K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time m n d L.length cs.length K) ∧
      FVecListAt w y.mem (y.regs (g res)) (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs L)
        (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc m n d L.length cs.length K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pb) = x.regs (g pb) ∧ y.regs (g dd) = d ∧ y.regs (g pq) = x.regs (g pq) ∧
      y.regs (g pl) = x.regs (g pl) ∧ y.regs (g pcs) = x.regs (g pcs) ∧ y.regs (g ncs) = cs.length ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hdd hB hQ hL hncs hcs hcsf hBb hδb hadjb hLb hUb
      hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hframe⟩

end PathMapW

end ShortestVectorLIP.WordRAM.IqsW
