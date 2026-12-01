import ShortestVectorLIP.WordRAM.IQS.PrePinv

/-!
# [IQS18] on the word RAM: the range test through the Bareiss minor

The Wong phase of the rank increment of [IQS18] Thm. 5.1 ([IQS17] Algorithm 2) tests membership in the image of a
matrix `A₀` by `MaxMinorFinder.bareiss.inRange A₀ w = decide (A₀ (A₀♯ w) = δ w)` (`ShrunkSubspace/IQS/LinAlgF.lean`).
This module runs the literal Level-F test on the word RAM, from `A₀`, its final Bareiss state, `δ` and `adj S`. It
proves no numbered lemma of the paper.

## The program (`InRangeW`, 140 registers)

1. `PinvW` (`WordRAM/IQS/PrePinv.lean`): `p = M♯ w` (`FVecAt`, CV4);
2. `MatVec` on the table of `M`: `q = M p` through the enumerations (`Matrix.submatrix_mulVec_equiv`);
3. for `i < card α`: `δ w_i` (`RatMul`) and the comparison of `q_i` with it (`RatCmp`); the flag drops to `0` at the
   first difference (no early exit).

The flag is `1` exactly when `M (M♯ w) = δ w`, i.e. `(MaxMinorFinder.bareiss.inRange M w).toNat`.

## Costs

For `m = card α`, `n = card β` and entries of `M`, `δ`, `adj S` and `w` of at most `K` bits, the entries of `p` have at
most `B = bits2 n K` bits (`PinvW.pinv_mulVec_sizes`) and those of `q` at most `C = bits2 n B` digits
(`iqs_sizes_mulVec`), so
`time m n K = PinvW.time m n K + MatVec.time m n B B + m (RatMul.time (2 K) (2 K) + RatCmp.time (C + 2 K) + 24) + 21`
and `alloc m n K = PinvW.alloc m n K + MatVec.alloc m n B B + m RatMul.alloc (2 K) (2 K) + RatCmp.alloc (C + 2 K)`
(the last term: the scratch of the comparisons, which they release), with closed forms
`time m n K ≤ 5200000 (m + 1) (n + 1)⁶ (K + 1)³` and `alloc m n K ≤ 26200 (m + 1) (n + 1)⁵ (K + 1)²`.

## Main results

* `InRangeW.exec`, `InRangeW.exec_rename`: the flag `(MaxMinorFinder.bareiss.inRange M w).toNat`.
* `InRangeW.inRange_iff_comp`, `InRangeW.toNat_inRange`: the test through the enumeration of `α`.
* `InRangeW.time_mono`, `InRangeW.alloc_mono`, `InRangeW.time_le`, `InRangeW.alloc_le`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

namespace InRangeW

open KerListW (adjS bits2 bits2_facts matVec_time_mono matVec_alloc_mono)

variable {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] [DecidableEq α] [DecidableEq β]

/-! ### The value -/

/-- The vector `M (M♯ w)` through the enumeration of `α`. -/
def qVec (M : Matrix α β ℚ) (u : α → ℚ) : Fin (FinEnum.card α) → ℚ :=
  (M *ᵥ (MaxMinorFinder.bareiss.pinv M *ᵥ u)) ∘ FinEnum.equiv.symm

/-- The vector `δ w` through the enumeration of `α`. -/
def sVec (M : Matrix α β ℚ) (u : α → ℚ) : Fin (FinEnum.card α) → ℚ :=
  fun i => MaxMinorFinder.bareiss.delta M * u (FinEnum.equiv.symm i)

/-- **The range test through the enumeration**: `inRange M w` holds iff `M (M♯ w)` and `δ w` agree at every index. -/
theorem inRange_iff_comp (M : Matrix α β ℚ) (u : α → ℚ) :
    MaxMinorFinder.bareiss.inRange M u = true ↔ ∀ i, qVec M u i = sVec M u i := by
  rw [MaxMinorFinder.inRange, decide_eq_true_iff]
  constructor
  · intro h i
    simp only [qVec, sVec, Function.comp_apply, h, Pi.smul_apply, smul_eq_mul]
  · intro h
    funext a
    have := h (FinEnum.equiv a)
    simpa only [qVec, sVec, Function.comp_apply, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] using this

/-- `M (M♯ w)` through the enumerations is the product of the table of `M` with `(M♯ w) ∘ e⁻¹`. -/
theorem qVec_eq (M : Matrix α β ℚ) (u : α → ℚ) :
    qVec M u = M.submatrix FinEnum.equiv.symm FinEnum.equiv.symm *ᵥ
      ((MaxMinorFinder.bareiss.pinv M *ᵥ u) ∘ FinEnum.equiv.symm) := by
  rw [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id]
  rfl

/-- **The flag after one more comparison.** -/
theorem flag_step {γ : Type*} [DecidableEq γ] {m : ℕ} (q s : Fin m → γ) {i : ℕ} (hi : i < m) :
    (if ∀ i' : Fin m, (i' : ℕ) < i + 1 → q i' = s i' then 1 else 0) =
      if q ⟨i, hi⟩ = s ⟨i, hi⟩ then (if ∀ i' : Fin m, (i' : ℕ) < i → q i' = s i' then 1 else 0) else 0 := by
  by_cases h : q ⟨i, hi⟩ = s ⟨i, hi⟩
  · rw [ite_eq_left h]
    congr 1
    apply propext
    constructor
    · exact fun H i' hi' => H i' (by omega)
    · intro H i' hi'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h' | h'
      · exact H i' h'
      · have : i' = ⟨i, hi⟩ := Fin.ext h'
        rw [this]; exact h
  · rw [ite_eq_right h, ite_eq_right]
    exact fun H => h (H ⟨i, hi⟩ (by simp))

/-! ### Registers and program -/

/-- `PinvW` input `pst` (bank register). -/
abbrev piPst : Fin 138 := 103
/-- `PinvW` input `padj` (bank register). -/
abbrev piPadj : Fin 138 := 104
/-- `PinvW` input `pw` (bank register). -/
abbrev piPw : Fin 138 := 105
/-- `PinvW` radix (bank register). -/
abbrev piBeta : Fin 138 := 106
/-- `PinvW` half width (bank register). -/
abbrev piHalf : Fin 138 := 107
/-- `PinvW` frontier (bank register). -/
abbrev piFrontier : Fin 138 := 108
/-- `PinvW` result (bank register). -/
abbrev piRes : Fin 138 := 109
/-- `MatVec` input `pm` (bank register). -/
abbrev mPm : Fin 138 := 90
/-- `MatVec` input `px` (bank register). -/
abbrev mPx : Fin 138 := 91
/-- `MatVec` radix (bank register). -/
abbrev mBeta : Fin 138 := 92
/-- `MatVec` half width (bank register). -/
abbrev mHalf : Fin 138 := 93
/-- `MatVec` frontier (bank register). -/
abbrev mFrontier : Fin 138 := 94
/-- `MatVec` result (bank register). -/
abbrev mRes : Fin 138 := 95
/-- `RatMul` and `RatCmp` first operand (bank register). -/
abbrev rPa : Fin 138 := 57
/-- `RatMul` and `RatCmp` second operand (bank register). -/
abbrev rPb : Fin 138 := 58
/-- `RatMul` and `RatCmp` radix (bank register). -/
abbrev rBeta : Fin 138 := 59
/-- `RatMul` half width (bank register). -/
abbrev rHalf : Fin 138 := 60
/-- `RatMul` and `RatCmp` frontier (bank register). -/
abbrev rFrontier : Fin 138 := 61
/-- `RatMul` result (bank register). -/
abbrev rRes : Fin 138 := 62
/-- `RatCmp` result (bank register). -/
abbrev rOrd : Fin 138 := 64
/-- Input: the matrix `M` (`FMatAt`; preserved). -/
abbrev pm : Fin 138 := 122
/-- Input: the final Bareiss state of `M` (`BareissStateAt`; preserved). -/
abbrev pst : Fin 138 := 123
/-- Input: `δ = bareiss.delta M` (`RatAt`; preserved). -/
abbrev pdelta : Fin 138 := 124
/-- Input: `adj S` (`MatAt`; preserved). -/
abbrev padj : Fin 138 := 125
/-- Input: the vector `w` (`FVecAt`; preserved). -/
abbrev pw : Fin 138 := 126
/-- The radix (preserved). -/
abbrev beta : Fin 138 := 127
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 138 := 128
/-- The frontier. -/
abbrev frontier : Fin 138 := 129
/-- Output: `1` if `w ∈ im M`, `0` otherwise. -/
abbrev flag : Fin 138 := 130
/-- The vector `M♯ w`. -/
abbrev pp : Fin 138 := 131
/-- The vector `M (M♯ w)`. -/
abbrev pq : Fin 138 := 132
/-- The number `m = card α` of rows. -/
abbrev mm : Fin 138 := 133
/-- The loop index `i`. -/
abbrev ii : Fin 138 := 134
/-- Constant one. -/
abbrev one : Fin 138 := 135
/-- The rational `δ w_i`. -/
abbrev ps : Fin 138 := 136
/-- Scratch. -/
abbrev t : Fin 138 := 137

/-- `M♯ w` (`PinvW`), `M (M♯ w)` (`MatVec`), and the start of the comparisons. -/
def front : Code .standard 138 := ram[
  piPst ← pst; piPadj ← padj; piPw ← pw; piBeta ← beta; piHalf ← half; piFrontier ← frontier;
  ⟪PinvW.program.rename (natBank (by norm_num))⟫;
  pp ← piRes; frontier ← piFrontier;
  mPm ← pm; mPx ← pp; mBeta ← beta; mHalf ← half; mFrontier ← frontier;
  ⟪MatVec.program.rename (natBank (by norm_num))⟫;
  pq ← mRes; frontier ← mFrontier;
  one ← #1; mm ← *pm; flag ← #1; ii ← #0 ]

/-- One comparison: `δ w_i` (`RatMul`), compared with `q_i` (`RatCmp`); the flag drops to `0` on a difference. -/
def body : Code .standard 138 := ram[
  t ← pw + one; t ← t + ii; t ← *t;
  rPa ← pdelta; rPb ← t; rBeta ← beta; rHalf ← half; rFrontier ← frontier;
  ⟪RatMul.program.rename (natBank (by norm_num))⟫;
  ps ← rRes; frontier ← rFrontier;
  t ← pq + one; t ← t + ii; t ← *t;
  rPa ← t; rPb ← ps; rBeta ← beta; rFrontier ← frontier;
  ⟪RatCmp.program.rename (natBank (by norm_num))⟫;
  t ← rOrd;
  if t = one then [ t ← one ] else [ flag ← #0 ];
  ii ← ii + one ]

/-- **The range test on the word RAM**: `front`, then `body` for `i = 0, …, card α - 1`. -/
def program : Code .standard 138 := .seq front (.loop (.lt ii mm) body)

/-! ### Costs -/

/-- The bit bound `bits2 n K` of the entries of `M♯ w`. -/
abbrev bitsB (n K : ℕ) : ℕ := bits2 n K

/-- The digit bound `bits2 n (bits2 n K)` of the entries of `M (M♯ w)`. -/
abbrev bitsC (n K : ℕ) : ℕ := bits2 n (bits2 n K)

/-- The instruction bound of one comparison. -/
def bodyTime (n K : ℕ) : ℕ := RatMul.time (2 * K) (2 * K) + RatCmp.time (bitsC n K + 2 * K) + 22

/-- The instruction bound, for an `m × n` matrix and inputs of at most `K` bits. -/
def time (m n K : ℕ) : ℕ :=
  PinvW.time m n K + MatVec.time m n (bitsB n K) (bitsB n K) + m * (bodyTime n K + 2) + 21

/-- The cells allocated at the frontier, and the scratch of the comparisons. -/
def alloc (m n K : ℕ) : ℕ :=
  PinvW.alloc m n K + MatVec.alloc m n (bitsB n K) (bitsB n K) + m * RatMul.alloc (2 * K) (2 * K) +
    RatCmp.alloc (bitsC n K + 2 * K)

/-- `time` is monotone. -/
theorem time_mono {m m' n n' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hK : K ≤ K') :
    time m n K ≤ time m' n' K' := by
  unfold time bodyTime bitsB
  have hB := KerListW.bits2_mono hn hK
  have hC := KerListW.bits2_mono hn hB
  have h₁ := PinvW.time_mono hm hn hK
  have h₂ := matVec_time_mono hm hn hB hB
  have h₃ := RatVec.ratMul_time_mono (show 2 * K ≤ 2 * K' by omega) (show 2 * K ≤ 2 * K' by omega)
  have h₄ : RatCmp.time (bitsC n K + 2 * K) ≤ RatCmp.time (bitsC n' K' + 2 * K') := by
    unfold RatCmp.time
    have : bitsC n K + 2 * K ≤ bitsC n' K' + 2 * K' := by unfold bitsC; omega
    gcongr
  have h₅ : m * (RatMul.time (2 * K) (2 * K) + RatCmp.time (bitsC n K + 2 * K) + 22 + 2) ≤
      m' * (RatMul.time (2 * K') (2 * K') + RatCmp.time (bitsC n' K' + 2 * K') + 22 + 2) :=
    Nat.mul_le_mul hm (by omega)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' n n' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hK : K ≤ K') :
    alloc m n K ≤ alloc m' n' K' := by
  unfold alloc bitsB
  have hB := KerListW.bits2_mono hn hK
  have hC := KerListW.bits2_mono hn hB
  have h₁ := PinvW.alloc_mono hm hn hK
  have h₂ := matVec_alloc_mono hm hn hB hB
  have h₃ := RatVec.ratMul_alloc_mono (show 2 * K ≤ 2 * K' by omega) (show 2 * K ≤ 2 * K' by omega)
  have h₄ : RatCmp.alloc (bitsC n K + 2 * K) ≤ RatCmp.alloc (bitsC n' K' + 2 * K') := by
    unfold RatCmp.alloc bitsC; omega
  have h₅ := Nat.mul_le_mul hm h₃
  omega

/-! ### Closed forms -/

/-- `bitsB n K + 1 ≤ 5 (n + 1) (K + 1)`. -/
theorem bitsB_succ_le (n K : ℕ) : bitsB n K + 1 ≤ 5 * ((n + 1) * (K + 1)) := by
  unfold bitsB bits2; nlinarith

/-- `bitsC n K + 2 K + 1 ≤ 23 (n + 1)² (K + 1)`. -/
theorem bitsC_succ_le (n K : ℕ) : bitsC n K + 2 * K + 1 ≤ 23 * ((n + 1) ^ 2 * (K + 1)) := by
  have h := bitsB_succ_le n K
  unfold bitsC bits2
  unfold bitsB bits2 at h
  have h₂ : 4 * (4 * (K + 1) * (n + 1) + 1) * (n + 1) ≤ 4 * (5 * ((n + 1) * (K + 1))) * (n + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
  have h₃ : K + 1 ≤ (n + 1) ^ 2 * (K + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  nlinarith

/-- The cost of one comparison: `bodyTime n K ≤ 109200 (n + 1)⁴ (K + 1)²`. -/
theorem bodyTime_le (n K : ℕ) : bodyTime n K ≤ 109200 * (n + 1) ^ 4 * (K + 1) ^ 2 := by
  unfold bodyTime RatMul.time RatCmp.time
  have hc := bitsC_succ_le n K
  obtain ⟨L, hL⟩ : ∃ L, bitsC n K + 2 * K = L := ⟨_, rfl⟩
  rw [hL] at hc ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, (n + 1) ^ 2 * (K + 1) = Y := ⟨_, rfl⟩
  rw [hY] at hc
  have hY1 : K + 1 ≤ Y := by rw [← hY]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h₁ : 13 * L * L + 40 * L + 200 ≤ 200 * ((L + 1) * (L + 1)) := by nlinarith
  have h₂ : (L + 1) * (L + 1) ≤ 529 * (Y * Y) := by nlinarith
  have h₃ : 2 * K * (400 * (2 * K) + 500) + 13 * (2 * K) * (2 * K) + 120 * (2 * K) + 450 ≤ 3342 * (Y * Y) := by
    nlinarith
  have e : Y * Y = (n + 1) ^ 4 * (K + 1) ^ 2 := by rw [← hY]; ring
  rw [e] at h₂ h₃
  have hX : 1 ≤ (n + 1) ^ 4 * (K + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith

/-- A monomial comparison: `(n + 1)⁴ (K + 1)² ≤ (n + 1)⁶ (K + 1)³`. -/
theorem mono_aux₁ (n K : ℕ) : (n + 1) ^ 4 * (K + 1) ^ 2 ≤ (n + 1) ^ 6 * (K + 1) ^ 3 := by
  gcongr <;> omega

/-- A monomial comparison: `c ≤ (m + 1) c`. -/
theorem mono_aux₂ (m c : ℕ) : c ≤ (m + 1) * c := Nat.le_mul_of_pos_left _ (by omega)

/-- **Closed form of `time`.** `InRangeW.time m n K ≤ 5200000 (m + 1) (n + 1)⁶ (K + 1)³`. -/
theorem time_le (m n K : ℕ) : time m n K ≤ 5200000 * (m + 1) * (n + 1) ^ 6 * (K + 1) ^ 3 := by
  unfold time
  obtain ⟨X, hX⟩ : ∃ X, (n + 1) ^ 6 * (K + 1) ^ 3 = X := ⟨_, rfl⟩
  have hb := bitsB_succ_le n K
  have h1 : PinvW.time m n K ≤ 40100 * ((m + 1) * X) := by
    have h := PinvW.time_le m n K
    have e : 40100 * (n + 1) ^ 4 * (K + 1) ^ 3 = 40100 * ((n + 1) ^ 4 * (K + 1) ^ 3) := by ring
    have h₂ : (n + 1) ^ 4 * (K + 1) ^ 3 ≤ X := by
      rw [← hX]; gcongr; omega
    have h₃ := mono_aux₂ m X
    rw [e] at h
    calc _ ≤ 40100 * ((n + 1) ^ 4 * (K + 1) ^ 3) := h
      _ ≤ 40100 * X := Nat.mul_le_mul_left _ h₂
      _ ≤ _ := Nat.mul_le_mul_left _ h₃
  have h2 : MatVec.time m n (bitsB n K) (bitsB n K) ≤ 5000000 * ((m + 1) * X) := by
    have h := MatVec.time_le m n (bitsB n K) (bitsB n K)
    have hb3 : (bitsB n K + 1) * (bitsB n K + 1) ^ 2 ≤
        (5 * ((n + 1) * (K + 1))) * (5 * ((n + 1) * (K + 1))) ^ 2 :=
      Nat.mul_le_mul hb (Nat.pow_le_pow_left hb 2)
    have e₁ : 40000 * (m + 1) * (n + 1) ^ 3 * (bitsB n K + 1) * (bitsB n K + 1) ^ 2 =
        40000 * ((m + 1) * (n + 1) ^ 3) * ((bitsB n K + 1) * (bitsB n K + 1) ^ 2) := by ring
    have e₂ : 40000 * ((m + 1) * (n + 1) ^ 3) * ((5 * ((n + 1) * (K + 1))) * (5 * ((n + 1) * (K + 1))) ^ 2) =
        5000000 * ((m + 1) * X) := by rw [← hX]; ring
    rw [e₁] at h
    calc _ ≤ _ := h
      _ ≤ 40000 * ((m + 1) * (n + 1) ^ 3) * ((5 * ((n + 1) * (K + 1))) * (5 * ((n + 1) * (K + 1))) ^ 2) :=
        Nat.mul_le_mul_left _ hb3
      _ = _ := e₂
  have h3 : m * (bodyTime n K + 2) ≤ 109202 * ((m + 1) * X) := by
    have h := bodyTime_le n K
    have e : 109200 * (n + 1) ^ 4 * (K + 1) ^ 2 = 109200 * ((n + 1) ^ 4 * (K + 1) ^ 2) := by ring
    rw [e] at h
    have h₄ := mono_aux₁ n K
    rw [hX] at h₄
    have h₅ : 1 ≤ (n + 1) ^ 4 * (K + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h₆ : bodyTime n K + 2 ≤ 109202 * X := by
      have : 109200 * ((n + 1) ^ 4 * (K + 1) ^ 2) ≤ 109200 * X := Nat.mul_le_mul_left _ h₄
      omega
    calc _ ≤ (m + 1) * (109202 * X) := Nat.mul_le_mul (by omega) h₆
      _ = _ := by ring
  have hX1 : 1 ≤ (m + 1) * X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : 5200000 * (m + 1) * (n + 1) ^ 6 * (K + 1) ^ 3 = 5200000 * ((m + 1) * X) := by rw [← hX]; ring
  rw [e]
  omega

/-- **Closed form of `alloc`.** `InRangeW.alloc m n K ≤ 26200 (m + 1) (n + 1)⁵ (K + 1)²`. -/
theorem alloc_le (m n K : ℕ) : alloc m n K ≤ 26200 * (m + 1) * (n + 1) ^ 5 * (K + 1) ^ 2 := by
  unfold alloc
  obtain ⟨X, hX⟩ : ∃ X, (n + 1) ^ 5 * (K + 1) ^ 2 = X := ⟨_, rfl⟩
  have hb := bitsB_succ_le n K
  have hc := bitsC_succ_le n K
  have h1 : PinvW.alloc m n K ≤ 1010 * ((m + 1) * X) := by
    have h := PinvW.alloc_le m n K
    have e : 1010 * (n + 1) ^ 4 * (K + 1) ^ 2 = 1010 * ((n + 1) ^ 4 * (K + 1) ^ 2) := by ring
    have h₂ : (n + 1) ^ 4 * (K + 1) ^ 2 ≤ X := by
      rw [← hX]; gcongr; omega
    have h₃ := mono_aux₂ m X
    rw [e] at h
    calc _ ≤ 1010 * ((n + 1) ^ 4 * (K + 1) ^ 2) := h
      _ ≤ 1010 * X := Nat.mul_le_mul_left _ h₂
      _ ≤ _ := Nat.mul_le_mul_left _ h₃
  have h2 : MatVec.alloc m n (bitsB n K) (bitsB n K) ≤ 25000 * ((m + 1) * X) := by
    have h := MatVec.alloc_le m n (bitsB n K) (bitsB n K)
    have hb2 : (bitsB n K + 1) * (bitsB n K + 1) ≤ (5 * ((n + 1) * (K + 1))) * (5 * ((n + 1) * (K + 1))) :=
      Nat.mul_le_mul hb hb
    have e₁ : 1000 * (m + 1) * (n + 1) ^ 3 * (bitsB n K + 1) * (bitsB n K + 1) =
        1000 * ((m + 1) * (n + 1) ^ 3) * ((bitsB n K + 1) * (bitsB n K + 1)) := by ring
    have e₂ : 1000 * ((m + 1) * (n + 1) ^ 3) * ((5 * ((n + 1) * (K + 1))) * (5 * ((n + 1) * (K + 1)))) =
        25000 * ((m + 1) * X) := by rw [← hX]; ring
    rw [e₁] at h
    calc _ ≤ _ := h
      _ ≤ 1000 * ((m + 1) * (n + 1) ^ 3) * ((5 * ((n + 1) * (K + 1))) * (5 * ((n + 1) * (K + 1)))) :=
        Nat.mul_le_mul_left _ hb2
      _ = _ := e₂
  have h3 : m * RatMul.alloc (2 * K) (2 * K) ≤ 99 * ((m + 1) * X) := by
    have h₄ : RatMul.alloc (2 * K) (2 * K) ≤ 99 * (K + 1) ^ 2 := by unfold RatMul.alloc; nlinarith
    have h₅ : (K + 1) ^ 2 ≤ X := by
      rw [← hX]
      calc (K + 1) ^ 2 = 1 * (K + 1) ^ 2 := by ring
        _ ≤ (n + 1) ^ 5 * (K + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
    calc _ ≤ (m + 1) * (99 * X) := Nat.mul_le_mul (by omega) (h₄.trans (Nat.mul_le_mul_left _ h₅))
      _ = _ := by ring
  have h4 : RatCmp.alloc (bitsC n K + 2 * K) ≤ 52 * ((m + 1) * X) := by
    unfold RatCmp.alloc
    have h₆ : (n + 1) ^ 2 * (K + 1) ≤ X := by
      rw [← hX]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_self_pow (by norm_num) _)
    have h₇ := mono_aux₂ m X
    have h₉ : 1 ≤ (n + 1) ^ 2 * (K + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have e : 26200 * (m + 1) * (n + 1) ^ 5 * (K + 1) ^ 2 = 26200 * ((m + 1) * X) := by rw [← hX]; ring
  rw [e]
  omega

/-! ### `M♯ w` and `M (M♯ w)` -/

set_option maxHeartbeats 1000000 in
/-- **`M♯ w` and `M (M♯ w)`.** -/
theorem front_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 138) {M : Matrix α β ℚ} {u : α → ℚ} {K f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : FMatAt w x.mem (x.regs pm) M f)
    (hst : BareissStateAt w x.mem (x.regs pst) (MaxMinorFinder.bareissState M) f)
    (hadj : MatAt w x.mem (x.regs padj) (adjS M) f) (hu : FVecAt w x.mem (x.regs pw) u f)
    (hMb : ∀ i j, ratBits (M i j) ≤ K) (hadjb : ∀ a c, ratBits (adjS M a c) ≤ K) (hub : ∀ i, ratBits (u i) ≤ K)
    (hfit : Fits w (f + PinvW.alloc (FinEnum.card α) (FinEnum.card β) K +
      MatVec.alloc (FinEnum.card α) (FinEnum.card β) (bitsB (FinEnum.card β) K) (bitsB (FinEnum.card β) K))) :
    ∃ y, ExecWithin w front x y (PinvW.time (FinEnum.card α) (FinEnum.card β) K +
        MatVec.time (FinEnum.card α) (FinEnum.card β) (bitsB (FinEnum.card β) K) (bitsB (FinEnum.card β) K) + 19) ∧
      VecAt w y.mem (y.regs pq) (qVec M u) (y.regs frontier) ∧ f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + PinvW.alloc (FinEnum.card α) (FinEnum.card β) K +
        MatVec.alloc (FinEnum.card α) (FinEnum.card β) (bitsB (FinEnum.card β) K) (bitsB (FinEnum.card β) K) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs one = 1 ∧ y.regs mm = FinEnum.card α ∧ y.regs flag = 1 ∧
      y.regs ii = 0 ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧ y.regs pm = x.regs pm ∧
      y.regs pst = x.regs pst ∧ y.regs pdelta = x.regs pdelta ∧ y.regs padj = x.regs padj ∧
      y.regs pw = x.regs pw := by
  obtain ⟨PM, hPM⟩ : ∃ p, x.regs pm = p := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs padj = p := ⟨_, rfl⟩
  obtain ⟨PW, hPW⟩ : ∃ p, x.regs pw = p := ⟨_, rfl⟩
  rw [hPM] at hM ⊢
  rw [hPS] at hst ⊢
  rw [hPA] at hadj ⊢
  rw [hPW] at hu ⊢
  have hK₂ := bits2_facts (K := K) (Nat.zero_le (FinEnum.card β))
  have hmm : x.mem PM = FinEnum.card α := hM.2.1
  have hPMf : PM < f := by have := hM.1; omega
  unfold front
  -- 1. `M♯ w`
  wram_exec [hPS, hPA, hPW, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (PinvW.exec hw (x₁.comap (natBank (k := 122) (n := 138) (by norm_num))) (M := M) (u := u) (K := K)
    (f := f)
    (by show x₁.regs piBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs piHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs piFrontier = f; subst hx₁; wram_simp [hf])
    (by show BareissStateAt w x₁.mem (x₁.regs piPst) _ f; rw [em₁]; subst hx₁; wram_simp [hPS]; exact hst)
    (by show MatAt w x₁.mem (x₁.regs piPadj) _ f; rw [em₁]; subst hx₁; wram_simp [hPA]; exact hadj)
    (by show FVecAt w x₁.mem (x₁.regs piPw) u f; rw [em₁]; subst hx₁; wram_simp [hPW]; exact hu)
    hadjb hub (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hvec₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨PP, hPP⟩ : ∃ p, y₁.regs piRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs piFrontier = F' := ⟨_, rfl⟩
  have hvec₁' : FVecAt w y₁.mem PP (MaxMinorFinder.bareiss.pinv M *ᵥ u) F₁ := hPP ▸ hF₁ ▸ hvec₁
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + PinvW.alloc (FinEnum.card α) (FinEnum.card β) K := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have k₁ : ∀ q : Fin 138, 122 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ hq)
  have s₁pm : y₁.regs pm = PM := by rw [k₁ pm (by decide)]; subst hx₁; wram_simp [hPM]
  have s₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have s₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  have hM₁ : FMatAt w y₁.mem PM M F₁ := (hM.mono_mem hm₁).mono hlo₁'
  -- 2. `M (M♯ w)`
  wram_exec [hPP, hF₁, s₁pm, s₁beta, s₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have hpb := PinvW.pinv_mulVec_sizes hw M u hadjb hub
  wram_call (MatVec.exec hw (x₂.comap (natBank (k := 103) (n := 138) (by norm_num)))
    (M := M.submatrix FinEnum.equiv.symm FinEnum.equiv.symm)
    (v := (MaxMinorFinder.bareiss.pinv M *ᵥ u) ∘ FinEnum.equiv.symm) (f := F₁)
    (β := bitsB (FinEnum.card β) K) (ℓ := bitsB (FinEnum.card β) K)
    (by show x₂.regs mBeta = radix w; subst hx₂; wram_simp [s₁beta])
    (by show x₂.regs mHalf = w / 2; subst hx₂; wram_simp [s₁half])
    (by show x₂.regs mFrontier = F₁; subst hx₂; wram_simp [hF₁])
    (by show MatAt w x₂.mem (x₂.regs mPm) _ F₁; rw [em₂]; subst hx₂; wram_simp [s₁pm]; exact hM₁)
    (by show VecAt w x₂.mem (x₂.regs mPx) _ F₁; rw [em₂]; subst hx₂; wram_simp [hPP]; exact hvec₁')
    (fun i j => (hMb _ _).trans hK₂.1)
    (fun i j => (iqs_ratDigits_le_ratBits hw _).trans ((hMb _ _).trans hK₂.1))
    (fun j => (hpb _).1) (fun j => (hpb _).2) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hvec₂, -, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs mRes = F₁ := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs mFrontier = F' := ⟨_, rfl⟩
  have hvec₂' : VecAt w y₂.mem F₁ (qVec M u) F₂ := by rw [qVec_eq]; exact hF₂ ▸ hvec₂
  have hhi₂' : F₂ ≤ F₁ + MatVec.alloc (FinEnum.card α) (FinEnum.card β) (bitsB (FinEnum.card β) K)
      (bitsB (FinEnum.card β) K) := hF₂ ▸ hhi₂
  have hlo₂ : F₁ < F₂ := by have := hvec₂'.1; omega
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have k₂ : ∀ q : Fin 138, 103 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  have hmm₂ : y₂.mem PM = FinEnum.card α := by rw [hm₂ _ (by omega), hm₁ _ hPMf, hmm]
  have h1 : Fits w 1 := fits_one (by omega)
  have s₂pm : y₂.regs pm = PM := by rw [k₂ pm (by decide)]; subst hx₂; wram_simp [s₁pm]
  wram_exec [hr₂, hF₂, s₂pm, hmm₂]
  refine ⟨by wram_simp; exact hvec₂', by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; rw [hm₂ a (by omega), hm₁ a ha], by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [k₂ beta (by decide)]; subst hx₂; wram_simp [s₁beta]
  · wram_simp; rw [k₂ half (by decide)]; subst hx₂; wram_simp [s₁half]
  · wram_simp; rw [k₂ pm (by decide)]; subst hx₂; wram_simp [s₁pm]
  · wram_simp; rw [k₂ pst (by decide)]; subst hx₂; wram_simp; rw [k₁ pst (by decide)]; subst hx₁; wram_simp [hPS]
  · wram_simp; rw [k₂ pdelta (by decide)]; subst hx₂; wram_simp; rw [k₁ pdelta (by decide)]; subst hx₁
    wram_simp
  · wram_simp; rw [k₂ padj (by decide)]; subst hx₂; wram_simp; rw [k₁ padj (by decide)]; subst hx₁; wram_simp [hPA]
  · wram_simp; rw [k₂ pw (by decide)]; subst hx₂; wram_simp; rw [k₁ pw (by decide)]; subst hx₁; wram_simp [hPW]

/-! ### The comparisons -/

/-- The invariant of the loop of comparisons after `i` rounds, from the data `x₀` after `front` (frontier `F₀`): the
registers other than the flag, the frontier, the index and the scratch, the flag (`1` iff `M (M♯ w)` and `δ w` agree
below `i`), the frontier, and the memory below `F₀`. -/
def CInv (x₀ : Data 138) (M : Matrix α β ℚ) (u : α → ℚ) (F₀ A : ℕ) (i : ℕ) (y : Data 138) : Prop :=
  (∀ r : Fin 138, 122 ≤ r.val → r ≠ flag → r ≠ frontier → r ≠ ii → r ≠ ps → r ≠ t → y.regs r = x₀.regs r) ∧
    y.regs flag = (if ∀ i' : Fin (FinEnum.card α), (i' : ℕ) < i → qVec M u i' = sVec M u i' then 1 else 0) ∧
    F₀ ≤ y.regs frontier ∧ y.regs frontier ≤ F₀ + i * A ∧ (∀ a < F₀, y.mem a = x₀.mem a)

set_option maxHeartbeats 1000000 in
/-- **One comparison.** -/
theorem body_exec {w : ℕ} (hw : 2 ≤ w) (x₀ : Data 138) {M : Matrix α β ℚ} {u : α → ℚ} {K F₀ PD PW PQ : ℕ}
    (r_pd : x₀.regs pdelta = PD) (r_pw : x₀.regs pw = PW) (r_pq : x₀.regs pq = PQ) (r_one : x₀.regs one = 1)
    (r_beta : x₀.regs beta = radix w) (r_half : x₀.regs half = w / 2)
    (hδ : RatAt w x₀.mem PD (MaxMinorFinder.bareiss.delta M) F₀) (hu : FVecAt w x₀.mem PW u F₀)
    (hq : VecAt w x₀.mem PQ (qVec M u) F₀) (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hub : ∀ i, ratBits (u i) ≤ K) (hqd : ∀ i, ratDigits w (qVec M u i) ≤ bitsC (FinEnum.card β) K)
    (hfit : Fits w (F₀ + FinEnum.card α * RatMul.alloc (2 * K) (2 * K) +
      RatCmp.alloc (bitsC (FinEnum.card β) K + 2 * K))) (y : Data 138)
    (hy : CInv x₀ M u F₀ (RatMul.alloc (2 * K) (2 * K)) (y.regs ii) y) (hlt : y.regs ii < FinEnum.card α) :
    ∃ z, ExecWithin w body y z (bodyTime (FinEnum.card β) K) ∧
      CInv x₀ M u F₀ (RatMul.alloc (2 * K) (2 * K)) (y.regs ii + 1) z ∧ z.regs ii = y.regs ii + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y.regs ii = i := ⟨_, rfl⟩
  rw [hi] at hy hlt ⊢
  obtain ⟨hregs, hflag, hF0, hF1, hmem⟩ := hy
  obtain ⟨F, hF⟩ : ∃ F, y.regs frontier = F := ⟨_, rfl⟩
  rw [hF] at hF0 hF1
  set A := RatMul.alloc (2 * K) (2 * K) with hA
  have hAt : F + A ≤ F₀ + FinEnum.card α * A := by
    have : (i + 1) * A ≤ FinEnum.card α * A := Nat.mul_le_mul_right A hlt
    rw [Nat.succ_mul] at this
    omega
  have g : ∀ r : Fin 138, 122 ≤ r.val → r ≠ flag → r ≠ frontier → r ≠ ii → r ≠ ps → r ≠ t →
      y.regs r = x₀.regs r := hregs
  have s_pd : y.regs pdelta = PD := by
    rw [g pdelta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_pd]
  have s_pw : y.regs pw = PW := by
    rw [g pw (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_pw]
  have s_pq : y.regs pq = PQ := by
    rw [g pq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_pq]
  have s_one : y.regs one = 1 := by
    rw [g one (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_one]
  have s_beta : y.regs beta = radix w := by
    rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_beta]
  have s_half : y.regs half = w / 2 := by
    rw [g half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r_half]
  have hPW : PW + FinEnum.card α < F₀ := hu.1
  have hPQ : PQ + FinEnum.card α < F₀ := hq.1
  have c₁ : y.mem (PW + 1 + i) = x₀.mem (PW + 1 + i) := hmem _ (by omega)
  have hui : RatAt w y.mem (y.mem (PW + 1 + i)) (u (FinEnum.equiv.symm ⟨i, hlt⟩)) F := by
    rw [c₁]
    exact ((hu.2.2 ⟨i, hlt⟩).mono_mem hmem).mono hF0
  have hδy : RatAt w y.mem PD (MaxMinorFinder.bareiss.delta M) F := (hδ.mono_mem hmem).mono hF0
  have hud : ratDigits w (u (FinEnum.equiv.symm ⟨i, hlt⟩)) ≤ K := (iqs_ratDigits_le_ratBits hw _).trans (hub _)
  have hδd : ratDigits w (MaxMinorFinder.bareiss.delta M) ≤ K := (iqs_ratDigits_le_ratBits hw _).trans hδb
  have hMt : RatMul.time (ratBits (MaxMinorFinder.bareiss.delta M) + ratBits (u (FinEnum.equiv.symm ⟨i, hlt⟩)))
      (ratDigits w (MaxMinorFinder.bareiss.delta M) + ratDigits w (u (FinEnum.equiv.symm ⟨i, hlt⟩))) ≤
      RatMul.time (2 * K) (2 * K) := RatVec.ratMul_time_mono (by have := hub (FinEnum.equiv.symm ⟨i, hlt⟩); omega)
        (by omega)
  have hMa : RatMul.alloc (ratBits (MaxMinorFinder.bareiss.delta M) + ratBits (u (FinEnum.equiv.symm ⟨i, hlt⟩)))
      (ratDigits w (MaxMinorFinder.bareiss.delta M) + ratDigits w (u (FinEnum.equiv.symm ⟨i, hlt⟩))) ≤ A :=
    RatVec.ratMul_alloc_mono (by have := hub (FinEnum.equiv.symm ⟨i, hlt⟩); omega) (by omega)
  have hsd : ratDigits w (sVec M u ⟨i, hlt⟩) ≤ 2 * K := by
    have := (sizes_rat_mul hw (MaxMinorFinder.bareiss.delta M) (u (FinEnum.equiv.symm ⟨i, hlt⟩))).2
    unfold sVec; omega
  have hCt : RatCmp.time (ratDigits w (qVec M u ⟨i, hlt⟩) + ratDigits w (sVec M u ⟨i, hlt⟩)) ≤
      RatCmp.time (bitsC (FinEnum.card β) K + 2 * K) := by
    unfold RatCmp.time
    have := hqd ⟨i, hlt⟩
    have h' : ratDigits w (qVec M u ⟨i, hlt⟩) + ratDigits w (sVec M u ⟨i, hlt⟩) ≤
        bitsC (FinEnum.card β) K + 2 * K := by omega
    gcongr
  have hCa : RatCmp.alloc (ratDigits w (qVec M u ⟨i, hlt⟩) + ratDigits w (sVec M u ⟨i, hlt⟩)) ≤
      RatCmp.alloc (bitsC (FinEnum.card β) K + 2 * K) := by
    unfold RatCmp.alloc
    have := hqd ⟨i, hlt⟩
    omega
  have hf₁ : Fits w (PW + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (PW + 1 + i) := hfit.of_le (by omega)
  unfold body
  wram_exec [s_pw, s_one, hi, s_pd, s_beta, s_half, hF]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = y.mem := by subst hx₁; rfl
  wram_call (RatMul.exec hw (x₁.comap (natBank (k := 77) (n := 138) (by norm_num)))
    (q₁ := MaxMinorFinder.bareiss.delta M) (q₂ := u (FinEnum.equiv.symm ⟨i, hlt⟩)) (f := F)
    (by show x₁.regs rBeta = radix w; subst hx₁; wram_simp [s_beta])
    (by show x₁.regs rHalf = w / 2; subst hx₁; wram_simp [s_half])
    (by show x₁.regs rFrontier = F; subst hx₁; wram_simp [hF])
    (by show RatAt w x₁.mem (x₁.regs rPa) _ F; rw [em₁]; subst hx₁; wram_simp [s_pd]; exact hδy)
    (by show RatAt w x₁.mem (x₁.regs rPb) _ F; rw [em₁]; subst hx₁; wram_simp; exact hui)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hres₁, hrat₁, -, -, hhi₁, hmem₁, -, -, -, -⟩, hout₁⟩
  have hr₁ : y₁.regs rRes = F := hres₁
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs rFrontier = F' := ⟨_, rfl⟩
  have hrat₁' : RatAt w y₁.mem F (sVec M u ⟨i, hlt⟩) F₁ := hF₁ ▸ hrat₁
  have hhi₁' : F₁ ≤ F + A := by have := hF₁ ▸ hhi₁; omega
  have hlo₁ : F < F₁ := by have := hrat₁'.1; omega
  have hm₁ : ∀ a < F, y₁.mem a = y.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have k₁ : ∀ r : Fin 138, 77 ≤ r.val → y₁.regs r = x₁.regs r := fun r hr => hout₁ r (natBank_ne _ hr)
  have t₁pq : y₁.regs pq = PQ := by rw [k₁ pq (by decide)]; subst hx₁; wram_simp [s_pq]
  have t₁one : y₁.regs one = 1 := by rw [k₁ one (by decide)]; subst hx₁; wram_simp [s_one]
  have t₁ii : y₁.regs ii = i := by rw [k₁ ii (by decide)]; subst hx₁; wram_simp [hi]
  have t₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide)]; subst hx₁; wram_simp [s_beta]
  have c₂ : y₁.mem (PQ + 1 + i) = x₀.mem (PQ + 1 + i) := by rw [hm₁ _ (by omega), hmem _ (by omega)]
  have hqi : RatAt w y₁.mem (y₁.mem (PQ + 1 + i)) (qVec M u ⟨i, hlt⟩) F₁ := by
    rw [c₂]
    exact ((hq.2.2 ⟨i, hlt⟩).mono_mem fun a ha => by rw [hm₁ a (by omega), hmem a ha]).mono (by omega)
  have hf₃ : Fits w (PQ + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (PQ + 1 + i) := hfit.of_le (by omega)
  wram_exec [hr₁, hF₁, t₁pq, t₁one, t₁ii, t₁beta]
  refine WP.name fun x₂ hx₂ => ?_
  have em₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  wram_call (RatCmp.exec hw (x₂.comap (natBank (k := 77) (n := 138) (by norm_num)))
    (q₁ := qVec M u ⟨i, hlt⟩) (q₂ := sVec M u ⟨i, hlt⟩) (f := F₁)
    (by show x₂.regs rBeta = radix w; subst hx₂; wram_simp [t₁beta])
    (by show x₂.regs rFrontier = F₁; subst hx₂; wram_simp [hF₁])
    (by show RatAt w x₂.mem (x₂.regs rPa) _ F₁; rw [em₂]; subst hx₂; wram_simp; exact hqi)
    (by show RatAt w x₂.mem (x₂.regs rPb) _ F₁; rw [em₂]; subst hx₂; wram_simp [hr₁]; exact hrat₁')
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hord₂, hfr₂, hmem₂, -, -, -⟩, hout₂⟩
  have hord₂' : y₂.regs rOrd = if qVec M u ⟨i, hlt⟩ < sVec M u ⟨i, hlt⟩ then 0 else
      if qVec M u ⟨i, hlt⟩ = sVec M u ⟨i, hlt⟩ then 1 else 2 := hord₂
  have hfr₂' : y₂.regs rFrontier = F₁ := hfr₂
  have hm₂ : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, em₂]
  have k₂ : ∀ r : Fin 138, 77 ≤ r.val → y₂.regs r = x₂.regs r := fun r hr => hout₂ r (natBank_ne _ hr)
  have t₂one : y₂.regs one = 1 := by rw [k₂ one (by decide)]; subst hx₂; wram_simp [t₁one]
  have t₂ii : y₂.regs ii = i := by rw [k₂ ii (by decide)]; subst hx₂; wram_simp [t₁ii]
  have t₂fr : y₂.regs frontier = F₁ := by rw [k₂ frontier (by decide)]; subst hx₂; wram_simp [hF₁]
  have t₂flag : y₂.regs flag = y.regs flag := by
    rw [k₂ flag (by decide)]; subst hx₂; wram_simp; rw [k₁ flag (by decide)]; subst hx₁; wram_simp
  have kr : ∀ r : Fin 138, 122 ≤ r.val → r ≠ frontier → r ≠ ps → r ≠ t → y₂.regs r = y.regs r :=
      fun r hr n₁ n₂ n₃ => by
    rw [k₂ r (by omega)]
    have m₁ : r ≠ rPa := RatVec.fin_ne_of_lt hr (by decide)
    have m₂ : r ≠ rPb := RatVec.fin_ne_of_lt hr (by decide)
    have m₃ : r ≠ rBeta := RatVec.fin_ne_of_lt hr (by decide)
    have m₄ : r ≠ rFrontier := RatVec.fin_ne_of_lt hr (by decide)
    subst hx₂; wram_simp
    rw [k₁ r (by omega)]
    have m₅ : r ≠ rHalf := RatVec.fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp
  have hmy : ∀ a < F₀, y₂.mem a = x₀.mem a := fun a ha => by
    rw [hm₂ a (by omega), hm₁ a (by omega), hmem a ha]
  have hflag' := flag_step (qVec M u) (sVec M u) hlt
  by_cases heq : qVec M u ⟨i, hlt⟩ = sVec M u ⟨i, hlt⟩
  · have ho : y₂.regs rOrd = 1 := by rw [hord₂', ite_eq_right (by rw [heq]; exact lt_irrefl _), ite_eq_left heq]
    rw [ite_eq_left heq] at hflag'
    wram_exec [ho, t₂one, t₂ii, t₂fr]
    refine ⟨by unfold bodyTime; omega, ⟨fun r hr n₁ n₂ n₃ n₄ n₅ => ?_, ?_, by wram_simp; omega, ?_,
      fun a ha => by wram_simp; exact hmy a ha⟩, by wram_simp⟩
    · wram_simp
      rw [kr r hr n₂ n₄ n₅]
      exact g r hr n₁ n₂ n₃ n₄ n₅
    · wram_simp
      rw [t₂flag, hflag, hflag']
    · wram_simp
      have : (i + 1) * A = i * A + A := Nat.succ_mul i A
      omega
  · have ho : y₂.regs rOrd ≠ 1 := by
      rw [hord₂']
      split_ifs <;> simp_all
    rw [ite_eq_right heq] at hflag'
    wram_exec [ho, t₂one, t₂ii, t₂fr]
    refine ⟨by unfold bodyTime; omega, ⟨fun r hr n₁ n₂ n₃ n₄ n₅ => ?_, ?_, by wram_simp; omega, ?_,
      fun a ha => by wram_simp; exact hmy a ha⟩, by wram_simp⟩
    · wram_simp
      rw [kr r hr n₂ n₄ n₅]
      exact g r hr n₁ n₂ n₃ n₄ n₅
    · wram_simp
      rw [hflag']
    · wram_simp
      have : (i + 1) * A = i * A + A := Nat.succ_mul i A
      omega

/-! ### The program -/

/-- The flag of the range test, as a `Bool.toNat`. -/
theorem toNat_inRange (M : Matrix α β ℚ) (u : α → ℚ) :
    (MaxMinorFinder.bareiss.inRange M u).toNat = if ∀ i, qVec M u i = sVec M u i then 1 else 0 := by
  by_cases h : ∀ i, qVec M u i = sVec M u i
  · rw [ite_eq_left h, (inRange_iff_comp M u).2 h]; rfl
  · rw [ite_eq_right h]
    have : MaxMinorFinder.bareiss.inRange M u = false := by
      cases e : MaxMinorFinder.bareiss.inRange M u
      · rfl
      · exact absurd ((inRange_iff_comp M u).1 e) h
    rw [this]; rfl

set_option maxHeartbeats 400000 in
/-- **The range test on the word RAM.** For `w ≥ 2`, a matrix `M : Matrix α β ℚ` at `pm` (`FMatAt`), its final
Bareiss state at `pst` (`BareissStateAt`), `δ = bareiss.delta M` at `pdelta` (`RatAt`), the adjugate `adj S` of the
maximal minor at `padj` (`MatAt`) and a vector `w : α → ℚ` at `pw` (`FVecAt`), all below the frontier `f`, every entry
of `M`, `δ`, `adj S` and `w` of at most `K` bits, the radix in `beta`, `w / 2` in `half`, and the largest address
`f + alloc m n K` fitting a word (`m = card α`, `n = card β`), the program leaves in `flag` the value
`(MaxMinorFinder.bareiss.inRange M w).toNat` (`1` iff `w ∈ im M`), within `time m n K` instructions; all new cells lie
in `[f, f + alloc m n K)`. Memory below `f`, the radix, `half` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 138) {M : Matrix α β ℚ} {u : α → ℚ} {K f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hM : FMatAt w x.mem (x.regs pm) M f)
    (hst : BareissStateAt w x.mem (x.regs pst) (MaxMinorFinder.bareissState M) f)
    (hδ : RatAt w x.mem (x.regs pdelta) (MaxMinorFinder.bareiss.delta M) f)
    (hadj : MatAt w x.mem (x.regs padj)
      (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate f)
    (hu : FVecAt w x.mem (x.regs pw) u f) (hMb : ∀ i j, ratBits (M i j) ≤ K)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hadjb : ∀ a c,
      ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ K)
    (hub : ∀ i, ratBits (u i) ≤ K) (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) K)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) K) ∧
      y.regs flag = (MaxMinorFinder.bareiss.inRange M u).toNat ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (FinEnum.card α) (FinEnum.card β) K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pm = x.regs pm ∧ y.regs pst = x.regs pst ∧ y.regs pdelta = x.regs pdelta ∧
      y.regs padj = x.regs padj ∧ y.regs pw = x.regs pw := by
  have hal : alloc (FinEnum.card α) (FinEnum.card β) K = PinvW.alloc (FinEnum.card α) (FinEnum.card β) K +
      MatVec.alloc (FinEnum.card α) (FinEnum.card β) (bitsB (FinEnum.card β) K) (bitsB (FinEnum.card β) K) +
      FinEnum.card α * RatMul.alloc (2 * K) (2 * K) + RatCmp.alloc (bitsC (FinEnum.card β) K + 2 * K) := rfl
  rw [hal] at hfit ⊢
  obtain ⟨y₁, h₁, hq₁, hlo₁, hhi₁, hm₁, s_one, s_mm, s_flag, s_ii, s_beta, s_half, s_pm, s_pst, s_pd, s_pa, s_pw⟩ :=
    front_exec hw x hbeta hhalf hf hM hst hadj hu hMb hadjb hub (hfit.of_le (by omega))
  obtain ⟨F₀, hF₀⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₀] at hq₁ hlo₁ hhi₁
  obtain ⟨PQ, hPQ⟩ : ∃ p, y₁.regs pq = p := ⟨_, rfl⟩
  rw [hPQ] at hq₁
  -- the digits of `M (M♯ w)`
  have hB := bits2_facts (K := K) (Nat.zero_le (FinEnum.card β))
  have hpb := PinvW.pinv_mulVec_sizes hw M u hadjb hub
  have hqd : ∀ i, ratDigits w (qVec M u i) ≤ bitsC (FinEnum.card β) K := by
    intro i
    have hC := bits2_facts (K := bits2 (FinEnum.card β) K) (le_refl (FinEnum.card β))
    have h := iqs_sizes_mulVec hw (M.submatrix FinEnum.equiv.symm FinEnum.equiv.symm)
      ((MaxMinorFinder.bareiss.pinv M *ᵥ u) ∘ FinEnum.equiv.symm) (K := bits2 (FinEnum.card β) K)
      (fun i j => (hMb _ _).trans hB.1) (fun j => (hpb _).1) i
    rw [← qVec_eq] at h
    exact h.2.trans hC.2.2.2
  have hI₀ : CInv y₁ M u F₀ (RatMul.alloc (2 * K) (2 * K)) (y₁.regs ii) y₁ := by
    rw [s_ii]
    refine ⟨fun _ _ _ _ _ _ _ => rfl, ?_, by omega, by omega, fun _ _ => rfl⟩
    rw [s_flag, ite_eq_left (fun i' hi' => absurd hi' (Nat.not_lt_zero _))]
  obtain ⟨y, hrun, ⟨hregs, hflag, hF0, hF1, hmem⟩, -⟩ := ExecWithin.loop_count (index := ii) (limit := mm)
    (N := FinEnum.card α) (T := bodyTime (FinEnum.card β) K) (body := body)
    (CInv y₁ M u F₀ (RatMul.alloc (2 * K) (2 * K)))
    (fun z hz => by rw [hz.1 mm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_mm])
    (body_exec hw y₁ s_pd s_pw hPQ s_one s_beta s_half ((hδ.mono_mem hm₁).mono hlo₁) ((hu.mono_mem hm₁).mono hlo₁) hq₁
      hδb hub hqd (hfit.of_le (by omega)))
    (by omega) hI₀
  rw [s_ii, Nat.sub_zero] at hrun
  have g : ∀ r : Fin 138, 122 ≤ r.val → r ≠ flag → r ≠ frontier → r ≠ ii → r ≠ ps → r ≠ t →
      y.regs r = y₁.regs r := hregs
  refine ⟨y, ExecWithin.mono (ExecWithin.seq h₁ hrun) (by unfold time; omega), ?_, by omega, ?_,
    fun a ha => by rw [hmem a (by omega), hm₁ a ha], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hflag, toNat_inRange]
    congr 1
    apply propext
    exact ⟨fun H i => H i i.2, fun H i _ => H i⟩
  · have : FinEnum.card α * RatMul.alloc (2 * K) (2 * K) ≤ FinEnum.card α * RatMul.alloc (2 * K) (2 * K) := le_rfl
    omega
  · rw [g beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_beta]
  · rw [g half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_half]
  · rw [g pm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_pm]
  · rw [g pst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_pst]
  · rw [g pdelta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_pd]
  · rw [g padj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_pa]
  · rw [g pw (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_pw]

/-- **The range test on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 138 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {M : Matrix α β ℚ} {u : α → ℚ} {K f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hM : FMatAt w x.mem (x.regs (g pm)) M f)
    (hst : BareissStateAt w x.mem (x.regs (g pst)) (MaxMinorFinder.bareissState M) f)
    (hδ : RatAt w x.mem (x.regs (g pdelta)) (MaxMinorFinder.bareiss.delta M) f)
    (hadj : MatAt w x.mem (x.regs (g padj))
      (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate f)
    (hu : FVecAt w x.mem (x.regs (g pw)) u f) (hMb : ∀ i j, ratBits (M i j) ≤ K)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hadjb : ∀ a c,
      ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ K)
    (hub : ∀ i, ratBits (u i) ≤ K) (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (FinEnum.card α) (FinEnum.card β) K) ∧
      y.regs (g flag) = (MaxMinorFinder.bareiss.inRange M u).toNat ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc (FinEnum.card α) (FinEnum.card β) K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pm) = x.regs (g pm) ∧ y.regs (g pst) = x.regs (g pst) ∧ y.regs (g pdelta) = x.regs (g pdelta) ∧
      y.regs (g padj) = x.regs (g padj) ∧ y.regs (g pw) = x.regs (g pw) ∧
      ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hM hst hδ hadj hu hMb hδb hadjb hub hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hframe⟩

end InRangeW

end ShortestVectorLIP.WordRAM.IqsW
