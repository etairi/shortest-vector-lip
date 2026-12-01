import ShortestVectorLIP.WordRAM.IQS.PrePinv

/-!
# [IQS18] on the word RAM: preimages through the Bareiss minor

The rank increment of [IQS18] Thm. 5.1 ([IQS17] Algorithm 2) maps the vectors of the Wong sequence back through a
matrix `A₀` by `MaxMinorFinder.bareiss.pre A₀ w = δ⁻¹ • (M♯ w)` (`ShrunkSubspace/IQS/LinAlgF.lean`), a preimage of every
`w ∈ im A₀`. This module computes it on the word RAM from the final Bareiss state, `δ` and `adj S` (CV4, `pre_eq`). It
proves no numbered lemma of the paper.

## The program (`PreW`, 140 registers)

1. `PinvW` (`WordRAM/IQS/PrePinv.lean`): `M♯ w`;
2. the rational `1` (five cells at the frontier) and `1 / δ = δ⁻¹` (`RatDiv`; `δ ≠ 0`);
3. the coefficient vector `[δ⁻¹]` and the list `[M♯ w]` (five cells), and `LinComb` on them: `δ⁻¹ • M♯ w`.

## Costs

For `n = card β` and entries of `δ`, `adj S` and `w` of at most `K` bits:
`time m n K = PinvW.time m n K + RatDiv.time (K + 2) (K + 2) + LinComb.time n 1 (bits2 n K) (bits2 n K) + 52` and
`alloc m n K = PinvW.alloc m n K + RatDiv.alloc (K + 2) (K + 2) + LinComb.alloc n 1 (bits2 n K) (bits2 n K) + 10`, with
closed forms `time m n K ≤ 5·10⁷ (n + 1)⁴ (K + 1)³` and `alloc m n K ≤ 210000 (n + 1)⁴ (K + 1)²`.

## Main results

* `PreW.exec`, `PreW.exec_rename`: `FVecAt (MaxMinorFinder.bareiss.pre M w)`.
* `PreW.ratBits_inv`: `ratBits q⁻¹ = ratBits q` for `q ≠ 0`; `PreW.ratAt_one`: the five cells of the rational `1`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.LinearAlgebra ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace
open scoped Matrix

namespace PreW

open KerListW (adjS bits2 bits2_facts)

/-- The bits of an inverse: `ratBits q⁻¹ = ratBits q` for `q ≠ 0` (numerator and denominator swap). -/
theorem ratBits_inv {q : ℚ} (hq : q ≠ 0) : ratBits q⁻¹ = ratBits q := by
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  unfold ratBits
  rw [Rat.num_inv, Rat.den_inv, ite_eq_right hn, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hn, one_mul,
    Int.natAbs_natCast]
  omega

/-- **The rational `1`.** The five cells `[p + 2, p + 3, 0, 1, 1]` at `p` store `1` (the layout of
`GramRealizeW.ratAt_one`). -/
theorem ratAt_one {w : ℕ} (hw : 2 ≤ w) {m : ℕ → ℕ} {p f : ℕ} (h₀ : m p = p + 2) (h₁ : m (p + 1) = p + 3)
    (h₂ : m (p + 2) = 0) (h₃ : m (p + 3) = 1) (h₄ : m (p + 4) = 1) (hf : p + 5 ≤ f) : RatAt w m p 1 f := by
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


variable {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] [DecidableEq α] [DecidableEq β]

/-! ### Registers and program -/

/-- `PinvW` input `pst` (bank register). -/
abbrev piPst : Fin 140 := 103
/-- `PinvW` input `padj` (bank register). -/
abbrev piPadj : Fin 140 := 104
/-- `PinvW` input `pw` (bank register). -/
abbrev piPw : Fin 140 := 105
/-- `PinvW` radix (bank register). -/
abbrev piBeta : Fin 140 := 106
/-- `PinvW` half width (bank register). -/
abbrev piHalf : Fin 140 := 107
/-- `PinvW` frontier (bank register). -/
abbrev piFrontier : Fin 140 := 108
/-- `PinvW` result (bank register). -/
abbrev piRes : Fin 140 := 109
/-- `RatDiv` first operand (bank register). -/
abbrev dPa : Fin 140 := 57
/-- `RatDiv` second operand (bank register). -/
abbrev dPb : Fin 140 := 58
/-- `RatDiv` radix (bank register). -/
abbrev dBeta : Fin 140 := 59
/-- `RatDiv` half width (bank register). -/
abbrev dHalf : Fin 140 := 60
/-- `RatDiv` frontier (bank register). -/
abbrev dFrontier : Fin 140 := 61
/-- `RatDiv` result (bank register). -/
abbrev dRes : Fin 140 := 62
/-- `LinComb` list of vectors (bank register). -/
abbrev lPv : Fin 140 := 90
/-- `LinComb` coefficients (bank register). -/
abbrev lPc : Fin 140 := 91
/-- `LinComb` radix (bank register). -/
abbrev lBeta : Fin 140 := 92
/-- `LinComb` half width (bank register). -/
abbrev lHalf : Fin 140 := 93
/-- `LinComb` frontier (bank register). -/
abbrev lFrontier : Fin 140 := 94
/-- `LinComb` result (bank register). -/
abbrev lRes : Fin 140 := 95
/-- Input: the final Bareiss state of `M` (`BareissStateAt`; preserved). -/
abbrev pst : Fin 140 := 122
/-- Input: `δ = bareiss.delta M` (`RatAt`; preserved). -/
abbrev pdelta : Fin 140 := 123
/-- Input: `adj S` (`MatAt`; preserved). -/
abbrev padj : Fin 140 := 124
/-- Input: the vector `w` (`FVecAt`; preserved). -/
abbrev pw : Fin 140 := 125
/-- The radix (preserved). -/
abbrev beta : Fin 140 := 126
/-- The half width `w / 2` (preserved). -/
abbrev half : Fin 140 := 127
/-- The frontier. -/
abbrev frontier : Fin 140 := 128
/-- Output: the address of `pre M w` (`FVecAt`). -/
abbrev res : Fin 140 := 129
/-- The vector `M♯ w`. -/
abbrev pb : Fin 140 := 130
/-- The rational `1`. -/
abbrev pone : Fin 140 := 131
/-- The rational `δ⁻¹`. -/
abbrev pinv : Fin 140 := 132
/-- The coefficient vector `[δ⁻¹]`. -/
abbrev pc : Fin 140 := 133
/-- The list `[M♯ w]`. -/
abbrev plst : Fin 140 := 134
/-- Constant one. -/
abbrev one : Fin 140 := 135
/-- Constant two. -/
abbrev two : Fin 140 := 136
/-- The length `n` of `M♯ w`. -/
abbrev nn : Fin 140 := 137
/-- Scratch. -/
abbrev t : Fin 140 := 138
/-- Scratch. -/
abbrev s : Fin 140 := 139

/-- `M♯ w` (`PinvW`), the rational `1` (five cells at the frontier) and `1 / δ` (`RatDiv`). -/
def front : Code .standard 140 := ram[
  piPst ← pst; piPadj ← padj; piPw ← pw; piBeta ← beta; piHalf ← half; piFrontier ← frontier;
  ⟪PinvW.program.rename (natBank (by norm_num))⟫;
  pb ← piRes; frontier ← piFrontier;
  one ← #1; two ← #2;
  pone ← frontier; t ← pone + two; *pone ← t; t ← t + one; s ← pone + one; *s ← t;
  t ← pone + two; s ← #0; *t ← s; t ← t + one; *t ← one; t ← t + one; *t ← one;
  t ← t + one; frontier ← t;
  dPa ← pone; dPb ← pdelta; dBeta ← beta; dHalf ← half; dFrontier ← frontier;
  ⟪RatDiv.program.rename (natBank (by norm_num))⟫;
  pinv ← dRes; frontier ← dFrontier ]

/-- The vector `[δ⁻¹]` and the list `[M♯ w]` at the frontier, and `LinComb` on them. -/
def back : Code .standard 140 := ram[
  nn ← *pb;
  pc ← frontier; *pc ← one; t ← pc + one; *t ← pinv;
  plst ← pc + two; *plst ← one; t ← plst + one; *t ← nn; t ← t + one; *t ← pb; t ← t + one; frontier ← t;
  lPv ← plst; lPc ← pc; lBeta ← beta; lHalf ← half; lFrontier ← frontier;
  ⟪LinComb.program.rename (natBank (by norm_num))⟫;
  res ← lRes; frontier ← lFrontier ]

/-- **The preimage `pre M w = δ⁻¹ • M♯ w` on the word RAM**: `front`, then `back`. -/
def program : Code .standard 140 := .seq front back

/-! ### Costs -/

/-- The instruction bound, for an `m × n` matrix and inputs of at most `K` bits. -/
def time (m n K : ℕ) : ℕ :=
  PinvW.time m n K + RatDiv.time (K + 2) (K + 2) + LinComb.time n 1 (bits2 n K) (bits2 n K) + 52

/-- The cells allocated at the frontier. -/
def alloc (m n K : ℕ) : ℕ :=
  PinvW.alloc m n K + RatDiv.alloc (K + 2) (K + 2) + LinComb.alloc n 1 (bits2 n K) (bits2 n K) + 10

/-- `RatDiv.time` is monotone. -/
theorem ratDiv_time_mono' {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : RatDiv.time a b ≤ RatDiv.time a' b' := by
  unfold RatDiv.time; gcongr

/-- `RatDiv.alloc` is monotone. -/
theorem ratDiv_alloc_mono' {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : RatDiv.alloc a b ≤ RatDiv.alloc a' b' := by
  unfold RatDiv.alloc; gcongr

/-- `LinComb.time` is monotone. -/
theorem linComb_time_mono {k k' n n' b b' d d' : ℕ} (hk : k ≤ k') (hn : n ≤ n') (hb : b ≤ b') (hd : d ≤ d') :
    LinComb.time k n b d ≤ LinComb.time k' n' b' d' := by
  unfold LinComb.time LinComb.bodyTime RatDot.time RatDot.coreTime RatDot.bodyTime RatMul.time RatAdd.time
  gcongr

/-- `LinComb.alloc` is monotone. -/
theorem linComb_alloc_mono {k k' n n' b b' d d' : ℕ} (hk : k ≤ k') (hn : n ≤ n') (hb : b ≤ b') (hd : d ≤ d') :
    LinComb.alloc k n b d ≤ LinComb.alloc k' n' b' d' := by
  unfold LinComb.alloc LinComb.bodyAlloc RatDot.alloc RatDot.bodyAlloc RatMul.alloc RatAdd.alloc
  gcongr

/-- `time` is monotone. -/
theorem time_mono {m m' n n' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hK : K ≤ K') :
    time m n K ≤ time m' n' K' := by
  unfold time
  have := PinvW.time_mono hm hn hK
  have := ratDiv_time_mono' (show K + 2 ≤ K' + 2 by omega) (show K + 2 ≤ K' + 2 by omega)
  have := linComb_time_mono hn (le_refl 1) (KerListW.bits2_mono hn hK) (KerListW.bits2_mono hn hK)
  omega

/-- `alloc` is monotone. -/
theorem alloc_mono {m m' n n' K K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hK : K ≤ K') :
    alloc m n K ≤ alloc m' n' K' := by
  unfold alloc
  have := PinvW.alloc_mono hm hn hK
  have := ratDiv_alloc_mono' (show K + 2 ≤ K' + 2 by omega) (show K + 2 ≤ K' + 2 by omega)
  have := linComb_alloc_mono hn (le_refl 1) (KerListW.bits2_mono hn hK) (KerListW.bits2_mono hn hK)
  omega

/-! ### Closed forms -/

/-- `bits2 n K + 1 ≤ 5 (n + 1) (K + 1)`. -/
theorem bits2_succ_le (n K : ℕ) : bits2 n K + 1 ≤ 5 * ((n + 1) * (K + 1)) := by
  unfold bits2; nlinarith

/-- **Closed form of `time`.** `PreW.time m n K ≤ 5·10⁷ (n + 1)⁴ (K + 1)³`. -/
theorem time_le (m n K : ℕ) : time m n K ≤ 50000000 * (n + 1) ^ 4 * (K + 1) ^ 3 := by
  unfold time
  have h1 := PinvW.time_le m n K
  have h2 := LinComb.time_le n 1 (bits2 n K) (bits2 n K)
  have hb := bits2_succ_le n K
  obtain ⟨X, hX⟩ : ∃ X, (n + 1) * (K + 1) = X := ⟨_, rfl⟩
  rw [hX] at hb
  have h3 : (bits2 n K + 1) * (bits2 n K + 1) ^ 2 ≤ (5 * X) * (5 * X) ^ 2 :=
    Nat.mul_le_mul hb (Nat.pow_le_pow_left hb 2)
  have e1 : 41000 * (n + 1) * (1 + 1) ^ 3 * (bits2 n K + 1) * (bits2 n K + 1) ^ 2 =
      328000 * (n + 1) * ((bits2 n K + 1) * (bits2 n K + 1) ^ 2) := by ring
  have e2 : 328000 * (n + 1) * ((5 * X) * (5 * X) ^ 2) = 41000000 * ((n + 1) ^ 4 * (K + 1) ^ 3) := by
    rw [← hX]; ring
  have h4 : LinComb.time n 1 (bits2 n K) (bits2 n K) ≤ 41000000 * ((n + 1) ^ 4 * (K + 1) ^ 3) := by
    rw [e1] at h2
    calc _ ≤ 328000 * (n + 1) * ((bits2 n K + 1) * (bits2 n K + 1) ^ 2) := h2
      _ ≤ 328000 * (n + 1) * ((5 * X) * (5 * X) ^ 2) := Nat.mul_le_mul_left _ h3
      _ = _ := e2
  have h5 : RatDiv.time (K + 2) (K + 2) ≤ 3362 * ((n + 1) ^ 4 * (K + 1) ^ 3) := by
    unfold RatDiv.time
    have hK : (K + 1) ^ 2 ≤ (n + 1) ^ 4 * (K + 1) ^ 3 := by
      have : (K + 1) ^ 2 ≤ (K + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      have h₂ : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    nlinarith
  have e3 : 40100 * (n + 1) ^ 4 * (K + 1) ^ 3 = 40100 * ((n + 1) ^ 4 * (K + 1) ^ 3) := by ring
  have hY : 1 ≤ (n + 1) ^ 4 * (K + 1) ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [e3] at h1
  calc _ ≤ 40100 * ((n + 1) ^ 4 * (K + 1) ^ 3) + 3362 * ((n + 1) ^ 4 * (K + 1) ^ 3) +
        41000000 * ((n + 1) ^ 4 * (K + 1) ^ 3) + 52 := by omega
    _ ≤ 50000000 * ((n + 1) ^ 4 * (K + 1) ^ 3) := by omega
    _ = _ := by ring

/-- **Closed form of `alloc`.** `PreW.alloc m n K ≤ 210000 (n + 1)⁴ (K + 1)²`. -/
theorem alloc_le (m n K : ℕ) : alloc m n K ≤ 210000 * (n + 1) ^ 4 * (K + 1) ^ 2 := by
  unfold alloc
  have h1 := PinvW.alloc_le m n K
  have h2 := LinComb.alloc_le n 1 (bits2 n K) (bits2 n K)
  have hb := bits2_succ_le n K
  obtain ⟨X, hX⟩ : ∃ X, (n + 1) * (K + 1) = X := ⟨_, rfl⟩
  rw [hX] at hb
  have h3 : (bits2 n K + 1) * (bits2 n K + 1) ≤ (5 * X) * (5 * X) := Nat.mul_le_mul hb hb
  have e1 : 1000 * (n + 1) * (1 + 1) ^ 3 * (bits2 n K + 1) * (bits2 n K + 1) =
      8000 * (n + 1) * ((bits2 n K + 1) * (bits2 n K + 1)) := by ring
  have e2 : 8000 * (n + 1) * ((5 * X) * (5 * X)) = 200000 * ((n + 1) ^ 3 * (K + 1) ^ 2) := by
    rw [← hX]; ring
  have h4 : LinComb.alloc n 1 (bits2 n K) (bits2 n K) ≤ 200000 * ((n + 1) ^ 4 * (K + 1) ^ 2) := by
    rw [e1] at h2
    have h₅ : (n + 1) ^ 3 * (K + 1) ^ 2 ≤ (n + 1) ^ 4 * (K + 1) ^ 2 := by
      gcongr
      omega
    calc _ ≤ 8000 * (n + 1) * ((bits2 n K + 1) * (bits2 n K + 1)) := h2
      _ ≤ 8000 * (n + 1) * ((5 * X) * (5 * X)) := Nat.mul_le_mul_left _ h3
      _ = 200000 * ((n + 1) ^ 3 * (K + 1) ^ 2) := e2
      _ ≤ _ := Nat.mul_le_mul_left _ h₅
  have h5 : RatDiv.alloc (K + 2) (K + 2) ≤ 106 * ((n + 1) ^ 4 * (K + 1) ^ 2) := by
    unfold RatDiv.alloc
    have h₂ : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hK : (K + 1) ^ 2 ≤ (n + 1) ^ 4 * (K + 1) ^ 2 := by nlinarith
    nlinarith
  have e3 : 1010 * (n + 1) ^ 4 * (K + 1) ^ 2 = 1010 * ((n + 1) ^ 4 * (K + 1) ^ 2) := by ring
  have hY : 1 ≤ (n + 1) ^ 4 * (K + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [e3] at h1
  calc _ ≤ 1010 * ((n + 1) ^ 4 * (K + 1) ^ 2) + 106 * ((n + 1) ^ 4 * (K + 1) ^ 2) +
        200000 * ((n + 1) ^ 4 * (K + 1) ^ 2) + 10 := by omega
    _ ≤ 210000 * ((n + 1) ^ 4 * (K + 1) ^ 2) := by omega
    _ = _ := by ring

/-! ### `M♯ w` and `δ⁻¹` -/

set_option maxHeartbeats 1000000 in
/-- **`M♯ w` and `1 / δ`.** -/
theorem front_exec {w : ℕ} (hw : 2 ≤ w) (x : Data 140) {M : Matrix α β ℚ} {u : α → ℚ} {K f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hst : BareissStateAt w x.mem (x.regs pst) (MaxMinorFinder.bareissState M) f)
    (hδ : RatAt w x.mem (x.regs pdelta) (MaxMinorFinder.bareiss.delta M) f)
    (hadj : MatAt w x.mem (x.regs padj) (adjS M) f) (hu : FVecAt w x.mem (x.regs pw) u f)
    (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K) (hadjb : ∀ a c, ratBits (adjS M a c) ≤ K)
    (hub : ∀ i, ratBits (u i) ≤ K)
    (hfit : Fits w (f + PinvW.alloc (FinEnum.card α) (FinEnum.card β) K + 5 + RatDiv.alloc (K + 2) (K + 2))) :
    ∃ y, ExecWithin w front x y (PinvW.time (FinEnum.card α) (FinEnum.card β) K + RatDiv.time (K + 2) (K + 2) + 32) ∧
      FVecAt w y.mem (y.regs pb) (MaxMinorFinder.bareiss.pinv M *ᵥ u) (y.regs frontier) ∧
      RatAt w y.mem (y.regs pinv) (1 / MaxMinorFinder.bareiss.delta M) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧
      y.regs frontier ≤ f + PinvW.alloc (FinEnum.card α) (FinEnum.card β) K + 5 + RatDiv.alloc (K + 2) (K + 2) ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs beta = radix w ∧
      y.regs half = w / 2 ∧ y.regs pst = x.regs pst ∧ y.regs pdelta = x.regs pdelta ∧ y.regs padj = x.regs padj ∧
      y.regs pw = x.regs pw := by
  obtain ⟨PS, hPS⟩ : ∃ p, x.regs pst = p := ⟨_, rfl⟩
  obtain ⟨PD, hPD⟩ : ∃ p, x.regs pdelta = p := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ p, x.regs padj = p := ⟨_, rfl⟩
  obtain ⟨PW, hPW⟩ : ∃ p, x.regs pw = p := ⟨_, rfl⟩
  rw [hPS] at hst ⊢
  rw [hPD] at hδ ⊢
  rw [hPA] at hadj ⊢
  rw [hPW] at hu ⊢
  have hδ0 : MaxMinorFinder.bareiss.delta M ≠ 0 := MaxMinorFinder.delta_ne_zero _ M
  have hb1 : ratBits (1 : ℚ) = 2 := by simp [ratBits]
  have hd1 : ratDigits w (1 : ℚ) = 2 := by simp [ratDigits, NatAddBit.digitLen_one hw]
  have hδd : ratDigits w (MaxMinorFinder.bareiss.delta M) ≤ K := (iqs_ratDigits_le_ratBits hw _).trans hδb
  have hDt : RatDiv.time (ratBits 1 + ratBits (MaxMinorFinder.bareiss.delta M))
      (ratDigits w 1 + ratDigits w (MaxMinorFinder.bareiss.delta M)) ≤ RatDiv.time (K + 2) (K + 2) := by
    rw [hb1, hd1]; exact ratDiv_time_mono' (by omega) (by omega)
  have hDa : RatDiv.alloc (ratBits 1 + ratBits (MaxMinorFinder.bareiss.delta M))
      (ratDigits w 1 + ratDigits w (MaxMinorFinder.bareiss.delta M)) ≤ RatDiv.alloc (K + 2) (K + 2) := by
    rw [hb1, hd1]; exact ratDiv_alloc_mono' (by omega) (by omega)
  unfold front
  -- 1. `M♯ w`
  wram_exec [hPS, hPA, hPW, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have em₁ : x₁.mem = x.mem := by subst hx₁; rfl
  wram_call (PinvW.exec hw (x₁.comap (natBank (k := 122) (n := 140) (by norm_num))) (M := M) (u := u) (K := K)
    (f := f)
    (by show x₁.regs piBeta = radix w; subst hx₁; wram_simp [hbeta])
    (by show x₁.regs piHalf = w / 2; subst hx₁; wram_simp [hhalf])
    (by show x₁.regs piFrontier = f; subst hx₁; wram_simp [hf])
    (by show BareissStateAt w x₁.mem (x₁.regs piPst) _ f; rw [em₁]; subst hx₁; wram_simp [hPS]; exact hst)
    (by show MatAt w x₁.mem (x₁.regs piPadj) _ f; rw [em₁]; subst hx₁; wram_simp [hPA]; exact hadj)
    (by show FVecAt w x₁.mem (x₁.regs piPw) u f; rw [em₁]; subst hx₁; wram_simp [hPW]; exact hu)
    hadjb hub (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₁ ⟨⟨hvec₁, hlo₁, hhi₁, hmem₁, -, -, -, -, -⟩, hout₁⟩
  obtain ⟨PB, hPB⟩ : ∃ p, y₁.regs piRes = p := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs piFrontier = F' := ⟨_, rfl⟩
  have hvec₁' : FVecAt w y₁.mem PB (MaxMinorFinder.bareiss.pinv M *ᵥ u) F₁ := hPB ▸ hF₁ ▸ hvec₁
  have hlo₁' : f ≤ F₁ := hF₁ ▸ hlo₁
  have hhi₁' : F₁ ≤ f + PinvW.alloc (FinEnum.card α) (FinEnum.card β) K := hF₁ ▸ hhi₁
  have hm₁ : ∀ a < f, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, em₁]
  have k₁ : ∀ q : Fin 140, 122 ≤ q.val → y₁.regs q = x₁.regs q := fun q hq => hout₁ q (natBank_ne _ hq)
  have s₁pd : y₁.regs pdelta = PD := by rw [k₁ pdelta (by decide)]; subst hx₁; wram_simp [hPD]
  have s₁beta : y₁.regs beta = radix w := by rw [k₁ beta (by decide)]; subst hx₁; wram_simp [hbeta]
  have s₁half : y₁.regs half = w / 2 := by rw [k₁ half (by decide)]; subst hx₁; wram_simp [hhalf]
  -- 2. the rational `1` and `1 / δ`
  have h1 : Fits w 1 := fits_one (by omega)
  have h2 : Fits w 2 := (fits_self w).of_le hw
  have hf₁ : Fits w (F₁ + 2) := hfit.of_le (by omega)
  have hf₂ : Fits w (F₁ + 2 + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (F₁ + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (F₁ + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (F₁ + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  wram_exec [hPB, hF₁, s₁pd, s₁beta, s₁half]
  refine WP.name fun x₂ hx₂ => ?_
  have c₀ : x₂.mem F₁ = F₁ + 2 := by subst hx₂; wram_simp
  have c₁ : x₂.mem (F₁ + 1) = F₁ + 3 := by subst hx₂; wram_simp
  have c₂ : x₂.mem (F₁ + 2) = 0 := by subst hx₂; wram_simp
  have c₃ : x₂.mem (F₁ + 3) = 1 := by subst hx₂; wram_simp
  have c₄ : x₂.mem (F₁ + 4) = 1 := by subst hx₂; wram_simp
  have cm : ∀ a < F₁, x₂.mem a = y₁.mem a := fun a ha => by subst hx₂; wram_simp
  have hone : RatAt w x₂.mem F₁ 1 (F₁ + 5) := ratAt_one hw c₀ c₁ c₂ c₃ c₄ le_rfl
  have hδ₂ : RatAt w x₂.mem PD (MaxMinorFinder.bareiss.delta M) (F₁ + 5) :=
    (hδ.mono_mem fun a ha => by rw [cm a (by omega), hm₁ a ha]).mono (by omega)
  wram_call (RatDiv.exec hw (x₂.comap (natBank (k := 77) (n := 140) (by norm_num)))
    (q₁ := 1) (q₂ := MaxMinorFinder.bareiss.delta M) (f := F₁ + 5) hδ0
    (by show x₂.regs dBeta = radix w; subst hx₂; wram_simp [s₁beta])
    (by show x₂.regs dHalf = w / 2; subst hx₂; wram_simp [s₁half])
    (by show x₂.regs dFrontier = F₁ + 5; subst hx₂; wram_simp [hF₁])
    (by show RatAt w x₂.mem (x₂.regs dPa) 1 (F₁ + 5)
        rw [show x₂.regs dPa = F₁ by subst hx₂; wram_simp [hF₁]]; exact hone)
    (by show RatAt w x₂.mem (x₂.regs dPb) _ (F₁ + 5)
        rw [show x₂.regs dPb = PD by subst hx₂; wram_simp [s₁pd]]; exact hδ₂)
    (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hrat₂, -, -, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs dRes = F₁ + 5 := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs dFrontier = F' := ⟨_, rfl⟩
  have hrat₂' : RatAt w y₂.mem (F₁ + 5) (1 / MaxMinorFinder.bareiss.delta M) F₂ := hF₂ ▸ hrat₂
  have hhi₂' : F₂ ≤ F₁ + 5 + RatDiv.alloc (ratBits 1 + ratBits (MaxMinorFinder.bareiss.delta M))
      (ratDigits w 1 + ratDigits w (MaxMinorFinder.bareiss.delta M)) := hF₂ ▸ hhi₂
  have hlo₂ : F₁ + 5 < F₂ := by have := hrat₂'.1; omega
  have hm₂ : ∀ a < F₁ + 5, y₂.mem a = x₂.mem a := fun a ha => hmem₂ a ha
  have k₂ : ∀ q : Fin 140, 77 ≤ q.val → y₂.regs q = x₂.regs q := fun q hq => hout₂ q (natBank_ne _ hq)
  have hpb₂ : FVecAt w y₂.mem PB (MaxMinorFinder.bareiss.pinv M *ᵥ u) F₂ :=
    ((hvec₁'.mono_mem fun a ha => by rw [hm₂ a (by omega), cm a ha]).mono (by omega))
  have hmy : ∀ a < f, y₂.mem a = x.mem a := fun a ha => by rw [hm₂ a (by omega), cm a (by omega), hm₁ a ha]
  wram_exec [hr₂, hF₂]
  refine ⟨by wram_simp; rw [k₂ pb (by decide)]; subst hx₂; wram_simp; exact hpb₂, by wram_simp; exact hrat₂',
    by wram_simp; omega, by wram_simp; omega, fun a ha => by wram_simp; exact hmy a ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · wram_simp; rw [k₂ one (by decide)]; subst hx₂; wram_simp
  · wram_simp; rw [k₂ two (by decide)]; subst hx₂; wram_simp
  · wram_simp; rw [k₂ beta (by decide)]; subst hx₂; wram_simp [s₁beta]
  · wram_simp; rw [k₂ half (by decide)]; subst hx₂; wram_simp [s₁half]
  · wram_simp; rw [k₂ pst (by decide)]; subst hx₂; wram_simp; rw [k₁ pst (by decide)]; subst hx₁; wram_simp [hPS]
  · wram_simp; rw [k₂ pdelta (by decide)]; subst hx₂; wram_simp [s₁pd]
  · wram_simp; rw [k₂ padj (by decide)]; subst hx₂; wram_simp; rw [k₁ padj (by decide)]; subst hx₁; wram_simp [hPA]
  · wram_simp; rw [k₂ pw (by decide)]; subst hx₂; wram_simp; rw [k₁ pw (by decide)]; subst hx₁; wram_simp [hPW]

/-! ### The scaling -/

omit [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] [DecidableEq α] [DecidableEq β] in
set_option maxHeartbeats 1000000 in
/-- **The scaling `q • b`** by `LinComb` on the list `[b]` and the coefficients `[q]`. -/
theorem back_exec {w : ℕ} (hw : 2 ≤ w) (y : Data 140) {n : ℕ} {b : Fin n → ℚ} {q : ℚ} {PB PI F B : ℕ}
    (r_pb : y.regs pb = PB) (r_pinv : y.regs pinv = PI) (r_one : y.regs one = 1) (r_two : y.regs two = 2)
    (r_beta : y.regs beta = radix w) (r_half : y.regs half = w / 2) (hF : y.regs frontier = F)
    (hb : VecAt w y.mem PB b F) (hq : RatAt w y.mem PI q F)
    (hbb : ∀ i, ratBits (b i) ≤ B) (hbd : ∀ i, ratDigits w (b i) ≤ B) (hqb : ratBits q ≤ B)
    (hqd : ratDigits w q ≤ B) (hfit : Fits w (F + 5 + LinComb.alloc n 1 B B)) :
    ∃ z, ExecWithin w back y z (LinComb.time n 1 B B + 20) ∧
      VecAt w z.mem (z.regs res) (q • b) (z.regs frontier) ∧ F ≤ z.regs frontier ∧
      z.regs frontier ≤ F + 5 + LinComb.alloc n 1 B B ∧ (∀ a < F, z.mem a = y.mem a) ∧
      ∀ r : Fin 140, 122 ≤ r.val → r ≠ res → r ≠ frontier → r ≠ nn → r ≠ pc → r ≠ plst → r ≠ t →
        z.regs r = y.regs r := by
  have hlen : y.mem PB = n := hb.2.1
  have hPBF : PB < F := by have := hb.1; omega
  have hf₁ : Fits w (F + 1) := hfit.of_le (by omega)
  have hf₂ : Fits w (F + 2) := hfit.of_le (by omega)
  have hf₃ : Fits w (F + 2 + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (F + 2 + 1 + 1) := hfit.of_le (by omega)
  have hf₅ : Fits w (F + 2 + 1 + 1 + 1) := hfit.of_le (by omega)
  unfold back
  wram_exec [r_pb, hlen, hF, r_one, r_pinv, r_two, r_beta, r_half]
  refine WP.name fun x₁ hx₁ => ?_
  have c₀ : x₁.mem F = 1 := by subst hx₁; wram_simp
  have c₁ : x₁.mem (F + 1) = PI := by subst hx₁; wram_simp
  have c₂ : x₁.mem (F + 2) = 1 := by subst hx₁; wram_simp
  have c₃ : x₁.mem (F + 2 + 1) = n := by subst hx₁; wram_simp
  have c₄ : x₁.mem (F + 2 + 2) = PB := by subst hx₁; wram_simp
  have cm : ∀ a < F, x₁.mem a = y.mem a := fun a ha => by subst hx₁; wram_simp
  have hc : VecAt w x₁.mem F (fun _ : Fin 1 => q) (F + 5) := by
    refine ⟨by omega, c₀, fun i => ?_⟩
    have hi : (i : ℕ) = 0 := by omega
    rw [hi, Nat.add_zero, c₁]
    exact (hq.mono_mem cm).mono (by omega)
  have hV : VecListAt w x₁.mem (F + 2) (fun _ : Fin 1 => b) (F + 5) := by
    refine ⟨by omega, c₂, c₃, fun j => ?_⟩
    have hj : (j : ℕ) = 0 := by omega
    rw [hj, Nat.add_zero, c₄]
    exact RatVec.vecAt_mono (hb.mono_mem cm) (by omega)
  wram_call (LinComb.exec hw (x₁.comap (natBank (k := 106) (n := 140) (by norm_num)))
    (k := n) (n := 1) (V := fun _ : Fin 1 => b) (c := fun _ : Fin 1 => q) (f := F + 5) (β := B) (ℓ := B)
    (by show x₁.regs lBeta = radix w; subst hx₁; wram_simp [r_beta])
    (by show x₁.regs lHalf = w / 2; subst hx₁; wram_simp [r_half])
    (by show x₁.regs lFrontier = F + 5; subst hx₁; wram_simp)
    (by show VecListAt w x₁.mem (x₁.regs lPv) _ (F + 5)
        rw [show x₁.regs lPv = F + 2 by subst hx₁; wram_simp [hF]]; exact hV)
    (by show VecAt w x₁.mem (x₁.regs lPc) _ (F + 5)
        rw [show x₁.regs lPc = F by subst hx₁; wram_simp [hF]]; exact hc)
    (fun _ i => hbb i) (fun _ i => hbd i) (fun _ => hqb) (fun _ => hqd) (hfit.of_le (by omega)))
    renamed (natBank_injective _) with y₂ ⟨⟨hres₂, hvec₂, -, hhi₂, hmem₂, -, -, -, -⟩, hout₂⟩
  have hr₂ : y₂.regs lRes = F + 5 := hres₂
  obtain ⟨F₂, hF₂⟩ : ∃ F', y₂.regs lFrontier = F' := ⟨_, rfl⟩
  have hsum : (∑ j : Fin 1, (fun _ : Fin 1 => q) j • (fun _ : Fin 1 => b) j) = q • b := by
    rw [Fin.sum_univ_one]
  have hvec₂' : VecAt w y₂.mem (F + 5) (q • b) F₂ := by rw [← hsum]; exact hF₂ ▸ hvec₂
  have hhi₂' : F₂ ≤ F + 5 + LinComb.alloc n 1 B B := hF₂ ▸ hhi₂
  have k₂ : ∀ r : Fin 140, 122 ≤ r.val → y₂.regs r = x₁.regs r := fun r hr => hout₂ r (natBank_ne _ (by omega))
  wram_exec [hr₂, hF₂]
  refine ⟨by wram_simp; exact hvec₂', by wram_simp; have := hvec₂'.1; omega, by wram_simp; omega, fun a ha => ?_,
    fun r hr n₁ n₂ n₃ n₄ n₅ n₆ => ?_⟩
  · wram_simp
    rw [hmem₂ a (by omega), cm a ha]
  · wram_simp
    rw [k₂ r hr]
    have m₁ : r ≠ lPv := RatVec.fin_ne_of_lt hr (by decide)
    have m₂ : r ≠ lPc := RatVec.fin_ne_of_lt hr (by decide)
    have m₃ : r ≠ lBeta := RatVec.fin_ne_of_lt hr (by decide)
    have m₄ : r ≠ lHalf := RatVec.fin_ne_of_lt hr (by decide)
    have m₅ : r ≠ lFrontier := RatVec.fin_ne_of_lt hr (by decide)
    subst hx₁; wram_simp

/-! ### The program -/

set_option maxHeartbeats 400000 in
/-- **The preimage `pre M w` on the word RAM.** For `w ≥ 2`, the final state of the Bareiss finder on
`M : Matrix α β ℚ` at `pst` (`BareissStateAt`), `δ = bareiss.delta M` at `pdelta` (`RatAt`), the adjugate `adj S` of
the maximal minor at `padj` (`MatAt`) and a vector `w : α → ℚ` at `pw` (`FVecAt`), all below the frontier `f`, every
entry of `δ`, `adj S` and `w` of at most `K` bits, the radix in `beta`, `w / 2` in `half`, and the largest address
`f + alloc m n K` fitting a word (`m = card α`, `n = card β`), the program writes `MaxMinorFinder.bareiss.pre M w`
(`FVecAt`) and leaves its address in `res`, within `time m n K` instructions; all new cells lie in
`[f, f + alloc m n K)`. Memory below `f`, the radix, `half` and the inputs are unchanged. -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 140) {M : Matrix α β ℚ} {u : α → ℚ} {K f : ℕ}
    (hbeta : x.regs beta = radix w) (hhalf : x.regs half = w / 2) (hf : x.regs frontier = f)
    (hst : BareissStateAt w x.mem (x.regs pst) (MaxMinorFinder.bareissState M) f)
    (hδ : RatAt w x.mem (x.regs pdelta) (MaxMinorFinder.bareiss.delta M) f)
    (hadj : MatAt w x.mem (x.regs padj)
      (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate f)
    (hu : FVecAt w x.mem (x.regs pw) u f) (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hadjb : ∀ a c,
      ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ K)
    (hub : ∀ i, ratBits (u i) ≤ K) (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) K)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) K) ∧
      FVecAt w y.mem (y.regs res) (MaxMinorFinder.bareiss.pre M u) (y.regs frontier) ∧
      f ≤ y.regs frontier ∧ y.regs frontier ≤ f + alloc (FinEnum.card α) (FinEnum.card β) K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs beta = radix w ∧ y.regs half = w / 2 ∧
      y.regs pst = x.regs pst ∧ y.regs pdelta = x.regs pdelta ∧ y.regs padj = x.regs padj ∧
      y.regs pw = x.regs pw := by
  have hal : alloc (FinEnum.card α) (FinEnum.card β) K = PinvW.alloc (FinEnum.card α) (FinEnum.card β) K +
      RatDiv.alloc (K + 2) (K + 2) + LinComb.alloc (FinEnum.card β) 1 (bits2 (FinEnum.card β) K)
        (bits2 (FinEnum.card β) K) + 10 := rfl
  rw [hal] at hfit ⊢
  obtain ⟨y₁, h₁, hpb₁, hpi₁, hlo₁, hhi₁, hm₁, s_one, s_two, s_beta, s_half, s_pst, s_pd, s_pa, s_pw⟩ :=
    front_exec hw x hbeta hhalf hf hst hδ hadj hu hδb hadjb hub (hfit.of_le (by omega))
  obtain ⟨F₁, hF₁⟩ : ∃ F', y₁.regs frontier = F' := ⟨_, rfl⟩
  rw [hF₁] at hpb₁ hpi₁ hlo₁ hhi₁
  have hK₂ := bits2_facts (K := K) (Nat.zero_le (FinEnum.card β))
  have hδ0 : MaxMinorFinder.bareiss.delta M ≠ 0 := MaxMinorFinder.delta_ne_zero _ M
  have hqb : ratBits (1 / MaxMinorFinder.bareiss.delta M) ≤ bits2 (FinEnum.card β) K := by
    rw [one_div, ratBits_inv hδ0]; exact hδb.trans hK₂.1
  obtain ⟨y₂, h₂, hvec₂, hlo₂, hhi₂, hm₂, k₂⟩ := back_exec hw y₁
    (b := (MaxMinorFinder.bareiss.pinv M *ᵥ u) ∘ FinEnum.equiv.symm) (q := 1 / MaxMinorFinder.bareiss.delta M)
    (B := bits2 (FinEnum.card β) K) rfl rfl s_one s_two s_beta s_half hF₁ hpb₁ hpi₁
    (fun i => (PinvW.pinv_mulVec_sizes hw M u hadjb hub _).1)
    (fun i => (PinvW.pinv_mulVec_sizes hw M u hadjb hub _).2) hqb
    ((iqs_ratDigits_le_ratBits hw _).trans hqb) (hfit.of_le (by omega))
  refine ⟨y₂, ExecWithin.mono (ExecWithin.seq h₁ h₂) (by unfold time; omega), ?_, by omega, by omega,
    fun a ha => by rw [hm₂ a (by omega), hm₁ a ha], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (1 / MaxMinorFinder.bareiss.delta M) • ((MaxMinorFinder.bareiss.pinv M *ᵥ u) ∘ FinEnum.equiv.symm) =
        MaxMinorFinder.bareiss.pre M u ∘ FinEnum.equiv.symm := by
      funext i
      simp only [Pi.smul_apply, Function.comp_apply, MaxMinorFinder.pre, one_div]
    show VecAt w y₂.mem (y₂.regs res) (MaxMinorFinder.bareiss.pre M u ∘ FinEnum.equiv.symm) _
    rw [← e]
    exact hvec₂
  · rw [k₂ beta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_beta]
  · rw [k₂ half (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_half]
  · rw [k₂ pst (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_pst]
  · rw [k₂ pdelta (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_pd]
  · rw [k₂ padj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_pa]
  · rw [k₂ pw (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s_pw]

/-- **The preimage on renamed registers.** -/
theorem exec_rename {r w : ℕ} (g : Fin 140 → Fin r) (hg : g.Injective) (hw : 2 ≤ w) (x : Data r)
    {M : Matrix α β ℚ} {u : α → ℚ} {K f : ℕ}
    (hbeta : x.regs (g beta) = radix w) (hhalf : x.regs (g half) = w / 2) (hf : x.regs (g frontier) = f)
    (hst : BareissStateAt w x.mem (x.regs (g pst)) (MaxMinorFinder.bareissState M) f)
    (hδ : RatAt w x.mem (x.regs (g pdelta)) (MaxMinorFinder.bareiss.delta M) f)
    (hadj : MatAt w x.mem (x.regs (g padj))
      (M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate f)
    (hu : FVecAt w x.mem (x.regs (g pw)) u f) (hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ K)
    (hadjb : ∀ a c,
      ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ K)
    (hub : ∀ i, ratBits (u i) ≤ K) (hfit : Fits w (f + alloc (FinEnum.card α) (FinEnum.card β) K)) :
    ∃ y, ExecWithin w (program.rename g) x y (time (FinEnum.card α) (FinEnum.card β) K) ∧
      FVecAt w y.mem (y.regs (g res)) (MaxMinorFinder.bareiss.pre M u) (y.regs (g frontier)) ∧
      f ≤ y.regs (g frontier) ∧ y.regs (g frontier) ≤ f + alloc (FinEnum.card α) (FinEnum.card β) K ∧
      (∀ a < f, y.mem a = x.mem a) ∧ y.regs (g beta) = radix w ∧ y.regs (g half) = w / 2 ∧
      y.regs (g pst) = x.regs (g pst) ∧ y.regs (g pdelta) = x.regs (g pdelta) ∧ y.regs (g padj) = x.regs (g padj) ∧
      y.regs (g pw) = x.regs (g pw) ∧ ∀ j, (∀ k, g k ≠ j) → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩, hframe⟩ :=
    ExecWithin.rename_post hg (exec hw (x.comap g) hbeta hhalf hf hst hδ hadj hu hδb hadjb hub hfit)
  exact ⟨y, hy, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hframe⟩

end PreW

end ShortestVectorLIP.WordRAM.IqsW
