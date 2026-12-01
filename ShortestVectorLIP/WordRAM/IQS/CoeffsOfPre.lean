import ShortestVectorLIP.WordRAM.IQS.CoeffsOf
import ShortestVectorLIP.WordRAM.IQS.A0DataW
import ShortestVectorLIP.WordRAM.IQS.PreW

/-!
# [IQS18] on the word RAM, XXI: the preimage through the Bareiss minor

An implementation `PreImplW.spec : PreSpec` of the contract of the preimage (`CoeffsOf.lean`) from the finder kernel:
`FinderW` (the final Bareiss state), `DeltaW` (`δ`), `AdjW` (the adjugate of the Bareiss minor) and `PreW`
(`δ⁻¹ M♯ u`), in a program of `192` registers. The sizes of `δ` and of the adjugate follow from the height `b` of the
entries of `M` (`ratBits_bareiss_delta_le`, `AdjW.ratBits_adjugate_bareissMinor_le`; the bound `A0DataW.kerBits m n b`),
so `PreW` runs with the bit bound `K + kerBits m n b`. It proves no numbered lemma of the paper.

## Cost

`time m n b K` is the sum of the four instruction bounds and cell bounds plus `40`; its closed form is
`time m n b K ≤ 2 · 10¹³ (m + 1) (n + 1)¹⁰ (b + 1)³ (K + 1)³` (`time_le`).
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace PreImplW

/-- `FinderW` bank: the matrix. -/
abbrev fwPm : Fin 192 := 111
/-- `FinderW` bank: the radix. -/
abbrev fwBeta : Fin 192 := 112
/-- `FinderW` bank: `w / 2`. -/
abbrev fwHalf : Fin 192 := 113
/-- `FinderW` bank: the frontier. -/
abbrev fwFr : Fin 192 := 114
/-- `FinderW` bank: the state. -/
abbrev fwRes : Fin 192 := 115
/-- `DeltaW` bank: the matrix. -/
abbrev dPm : Fin 192 := 57
/-- `DeltaW` bank: the state. -/
abbrev dPst : Fin 192 := 58
/-- `DeltaW` bank: the radix. -/
abbrev dBeta : Fin 192 := 59
/-- `DeltaW` bank: `w / 2`. -/
abbrev dHalf : Fin 192 := 60
/-- `DeltaW` bank: the frontier. -/
abbrev dFr : Fin 192 := 61
/-- `DeltaW` bank: `δ`. -/
abbrev dRes : Fin 192 := 62
/-- `AdjW` bank: the matrix. -/
abbrev aPm : Fin 192 := 124
/-- `AdjW` bank: the state. -/
abbrev aPst : Fin 192 := 125
/-- `AdjW` bank: `δ`. -/
abbrev aPd : Fin 192 := 126
/-- `AdjW` bank: the radix. -/
abbrev aBeta : Fin 192 := 127
/-- `AdjW` bank: `w / 2`. -/
abbrev aHalf : Fin 192 := 128
/-- `AdjW` bank: the frontier. -/
abbrev aFr : Fin 192 := 129
/-- `AdjW` bank: the adjugate. -/
abbrev aRes : Fin 192 := 130
/-- `PreW` bank: the state. -/
abbrev pPst : Fin 192 := 122
/-- `PreW` bank: `δ`. -/
abbrev pPd : Fin 192 := 123
/-- `PreW` bank: the adjugate. -/
abbrev pPa : Fin 192 := 124
/-- `PreW` bank: the vector. -/
abbrev pPw : Fin 192 := 125
/-- `PreW` bank: the radix. -/
abbrev pBeta : Fin 192 := 126
/-- `PreW` bank: `w / 2`. -/
abbrev pHalf : Fin 192 := 127
/-- `PreW` bank: the frontier. -/
abbrev pFr : Fin 192 := 128
/-- `PreW` bank: the preimage. -/
abbrev pRes : Fin 192 := 129
/-- The final Bareiss state. -/
abbrev uSt : Fin 192 := 160
/-- `δ`. -/
abbrev uDl : Fin 192 := 161
/-- The adjugate. -/
abbrev uAd : Fin 192 := 162
/-- The frontier. -/
abbrev uF : Fin 192 := 163

/-- The bank of `DeltaW`. -/
theorem h77 : 77 ≤ 192 := by norm_num
/-- The bank of `FinderW`. -/
theorem h120 : 120 ≤ 192 := by norm_num
/-- The bank of `PreW`. -/
theorem h140 : 140 ≤ 192 := by norm_num
/-- The bank of `AdjW`. -/
theorem h155 : 155 ≤ 192 := by norm_num

/-- **The preimage through the Bareiss minor**: the finder, `δ`, the adjugate and `PreW`. -/
def program : Code .standard 192 := ram[
  fwPm ← prPm; fwBeta ← prBeta; fwHalf ← prHalf; fwFr ← prFrontier;
  ⟪FinderW.program.rename (natBank h120)⟫;
  uSt ← fwRes; uF ← fwFr;
  dPm ← prPm; dPst ← uSt; dBeta ← prBeta; dHalf ← prHalf; dFr ← uF;
  ⟪DeltaW.program.rename (natBank h77)⟫;
  uDl ← dRes; uF ← dFr;
  aPm ← prPm; aPst ← uSt; aPd ← uDl; aBeta ← prBeta; aHalf ← prHalf; aFr ← uF;
  ⟪AdjW.program.rename (natBank h155)⟫;
  uAd ← aRes; uF ← aFr;
  pPst ← uSt; pPd ← uDl; pPa ← uAd; pPw ← prPu; pBeta ← prBeta; pHalf ← prHalf; pFr ← uF;
  ⟪PreW.program.rename (natBank h140)⟫;
  prRes ← pRes; prFrontier ← pFr ]

/-- The bit bound of `PreW`: `K` (the vector) plus the bound `kerBits m n b` of `δ` and the adjugate. -/
def preBits (m n b K : ℕ) : ℕ := K + A0DataW.kerBits m n b

/-- **The instruction bound** (also the cell bound). -/
def time (m n b K : ℕ) : ℕ :=
  FinderW.time m n b + FinderW.alloc m n b + DeltaW.time m n b + DeltaW.alloc m n b + AdjW.time m n b +
    AdjW.alloc m n b + PreW.time m n (preBits m n b K) + PreW.alloc m n (preBits m n b K) + 40

/-- `time` is monotone. -/
theorem time_mono {m n b K m' n' b' K' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') (hK : K ≤ K') :
    time m n b K ≤ time m' n' b' K' := by
  have hpb : preBits m n b K ≤ preBits m' n' b' K' := by
    unfold preBits; have := A0DataW.kerBits_mono hm hn hb; omega
  unfold time
  have := FinderW.time_mono hm hn hb
  have := FinderW.alloc_mono hm hn hb
  have := DeltaW.time_mono hm hn hb
  have := DeltaW.alloc_mono hm hn hb
  have := AdjW.time_mono hm hn hb
  have := AdjW.alloc_mono hm hn hb
  have := PreW.time_mono hm hn hpb
  have := PreW.alloc_mono hm hn hpb
  omega

/-- **The closed form**: `time m n b K ≤ 2 · 10¹³ (m + 1) (n + 1)¹⁰ (b + 1)³ (K + 1)³`. -/
theorem time_le (m n b K : ℕ) :
    time m n b K ≤ 20000000000000 * (m + 1) ^ 1 * (n + 1) ^ 10 * (b + 1) ^ 3 * (K + 1) ^ 3 := by
  obtain ⟨M, hM⟩ : ∃ M, m + 1 = M := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, n + 1 = N := ⟨_, rfl⟩
  obtain ⟨Bb, hBb⟩ : ∃ Bb, b + 1 = Bb := ⟨_, rfl⟩
  obtain ⟨Kk, hKk⟩ : ∃ Kk, K + 1 = Kk := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ N := by omega
  have hB1 : 1 ≤ Bb := by omega
  have hK1 : 1 ≤ Kk := by omega
  have hK3 : 1 ≤ Kk ^ 3 := Nat.one_le_pow _ _ hK1
  -- the bit bound of `PreW`
  have hker := A0DataW.kerBits_succ_le m n b
  rw [hN, hBb] at hker
  have hpb : preBits m n b K + 1 ≤ 67 * N ^ 2 * Bb * Kk := by
    unfold preBits
    have h1 : 67 * N ^ 2 * Bb ≤ 67 * N ^ 2 * Bb * Kk := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : K * 1 ≤ K * (67 * N ^ 2 * Bb) := Nat.mul_le_mul_left _ (by
      have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
      nlinarith)
    have h3 : 67 * N ^ 2 * Bb * Kk = 67 * N ^ 2 * Bb * K + 67 * N ^ 2 * Bb := by rw [← hKk]; ring
    nlinarith
  obtain ⟨Z, hZ⟩ : ∃ Z, M * N ^ 10 * Bb ^ 3 * Kk ^ 3 = Z := ⟨_, rfl⟩
  have hNp : ∀ k ≤ 10, N ^ k ≤ N ^ 10 := fun k hk => Nat.pow_le_pow_right hN1 hk
  have hBp : ∀ k ≤ 3, Bb ^ k ≤ Bb ^ 3 := fun k hk => Nat.pow_le_pow_right hB1 hk
  have hKp : ∀ k ≤ 3, Kk ^ k ≤ Kk ^ 3 := fun k hk => Nat.pow_le_pow_right hK1 hk
  have hMZ : ∀ c a e f, a ≤ N ^ 10 → e ≤ Bb ^ 3 → f ≤ Kk ^ 3 → c * M * a * e * f ≤ c * Z := by
    intro c a e f ha he hf
    rw [← hZ]
    calc c * M * a * e * f = c * (M * a * e * f) := by ring
      _ ≤ c * (M * N ^ 10 * Bb ^ 3 * Kk ^ 3) := Nat.mul_le_mul_left _ (by gcongr)
  have hMZ' : ∀ c a e f, a ≤ N ^ 10 → e ≤ Bb ^ 3 → f ≤ Kk ^ 3 → c * a * e * f ≤ c * Z := by
    intro c a e f ha he hf
    have := hMZ c a e f ha he hf
    have hM' : c * a * e * f ≤ c * M * a * e * f := by
      have : c * a * e * f * 1 ≤ c * a * e * f * M := Nat.mul_le_mul_left _ hM1
      calc c * a * e * f = c * a * e * f * 1 := (Nat.mul_one _).symm
        _ ≤ c * a * e * f * M := this
        _ = c * M * a * e * f := by ring
    omega
  have t1 : FinderW.time m n b ≤ 36000 * Z := by
    have := FinderW.time_le m n b
    rw [hM, hN, hBb] at this
    have := hMZ 36000 (N ^ 6) (Bb ^ 2) 1 (hNp 6 (by norm_num)) (hBp 2 (by norm_num)) hK3
    simp only [Nat.mul_one] at this
    omega
  have t2 : FinderW.alloc m n b ≤ 1300 * Z := by
    have := FinderW.alloc_le m n b
    rw [hM, hN, hBb] at this
    have := hMZ 1300 (N ^ 6) (Bb ^ 2) 1 (hNp 6 (by norm_num)) (hBp 2 (by norm_num)) hK3
    simp only [Nat.mul_one] at this
    omega
  have t3 : DeltaW.time m n b ≤ 82000 * Z := by
    have := DeltaW.time_le m n b
    rw [hN, hBb] at this
    have := hMZ' 82000 (N ^ 4) (Bb ^ 2) 1 (hNp 4 (by norm_num)) (hBp 2 (by norm_num)) hK3
    simp only [Nat.mul_one] at this
    omega
  have t4 : DeltaW.alloc m n b ≤ 1700 * Z := by
    have := DeltaW.alloc_le m n b
    rw [hN, hBb] at this
    have := hMZ' 1700 (N ^ 4) (Bb ^ 2) 1 (hNp 4 (by norm_num)) (hBp 2 (by norm_num)) hK3
    simp only [Nat.mul_one] at this
    omega
  have t5 : AdjW.time m n b ≤ 10000000 * Z := by
    have := AdjW.time_le m n b
    rw [hN, hBb] at this
    have := hMZ' 10000000 (N ^ 8) (Bb ^ 2) 1 (hNp 8 (by norm_num)) (hBp 2 (by norm_num)) hK3
    simp only [Nat.mul_one] at this
    omega
  have t6 : AdjW.alloc m n b ≤ 210000 * Z := by
    have := AdjW.alloc_le m n b
    rw [hN, hBb] at this
    have := hMZ' 210000 (N ^ 8) (Bb ^ 2) 1 (hNp 8 (by norm_num)) (hBp 2 (by norm_num)) hK3
    simp only [Nat.mul_one] at this
    omega
  have hP3 : (preBits m n b K + 1) ^ 3 ≤ 67 ^ 3 * N ^ 6 * Bb ^ 3 * Kk ^ 3 := by
    calc (preBits m n b K + 1) ^ 3 ≤ (67 * N ^ 2 * Bb * Kk) ^ 3 := Nat.pow_le_pow_left hpb 3
      _ = 67 ^ 3 * N ^ 6 * Bb ^ 3 * Kk ^ 3 := by ring
  have hP2 : (preBits m n b K + 1) ^ 2 ≤ 67 ^ 2 * N ^ 4 * Bb ^ 2 * Kk ^ 2 := by
    calc (preBits m n b K + 1) ^ 2 ≤ (67 * N ^ 2 * Bb * Kk) ^ 2 := Nat.pow_le_pow_left hpb 2
      _ = 67 ^ 2 * N ^ 4 * Bb ^ 2 * Kk ^ 2 := by ring
  have t7 : PreW.time m n (preBits m n b K) ≤ 50000000 * 67 ^ 3 * Z := by
    have h := PreW.time_le m n (preBits m n b K)
    rw [hN] at h
    have e : 50000000 * N ^ 4 * (preBits m n b K + 1) ^ 3 ≤ 50000000 * N ^ 4 * (67 ^ 3 * N ^ 6 * Bb ^ 3 * Kk ^ 3) :=
      Nat.mul_le_mul_left _ hP3
    have e2 : 50000000 * N ^ 4 * (67 ^ 3 * N ^ 6 * Bb ^ 3 * Kk ^ 3) = 50000000 * 67 ^ 3 * N ^ 10 * Bb ^ 3 * Kk ^ 3 := by
      ring
    have := hMZ' (50000000 * 67 ^ 3) (N ^ 10) (Bb ^ 3) (Kk ^ 3) le_rfl le_rfl le_rfl
    omega
  have t8 : PreW.alloc m n (preBits m n b K) ≤ 210000 * 67 ^ 2 * Z := by
    have h := PreW.alloc_le m n (preBits m n b K)
    rw [hN] at h
    have e : 210000 * N ^ 4 * (preBits m n b K + 1) ^ 2 ≤ 210000 * N ^ 4 * (67 ^ 2 * N ^ 4 * Bb ^ 2 * Kk ^ 2) :=
      Nat.mul_le_mul_left _ hP2
    have e2 : 210000 * N ^ 4 * (67 ^ 2 * N ^ 4 * Bb ^ 2 * Kk ^ 2) = 210000 * 67 ^ 2 * N ^ 8 * Bb ^ 2 * Kk ^ 2 := by
      ring
    have := hMZ' (210000 * 67 ^ 2) (N ^ 8) (Bb ^ 2) (Kk ^ 2) (hNp 8 (by norm_num)) (hBp 2 (by norm_num))
      (hKp 2 (by norm_num))
    omega
  have hZ1 : 1 ≤ Z := by
    rw [← hZ]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos (by omega) _))
      (pow_pos (by omega) _)) (pow_pos (by omega) _)
  have hfin : 20000000000000 * (m + 1) ^ 1 * (n + 1) ^ 10 * (b + 1) ^ 3 * (K + 1) ^ 3 = 20000000000000 * Z := by
    rw [hM, hN, hBb, hKk, ← hZ]; ring
  unfold time
  rw [hfin]
  norm_num at t7 t8
  omega

set_option maxHeartbeats 16000000 in
/-- **The preimage on the word RAM** (the contract of `PreSpec`). -/
theorem exec {w : ℕ} (hw : 2 ≤ w) (x : Data 192) {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β]
    [DecidableEq α] [DecidableEq β] {M : Matrix α β ℚ} {u : α → ℚ} {b K F PM PU : ℕ}
    (hbeta : x.regs prBeta = radix w) (hhalf : x.regs prHalf = w / 2) (hf : x.regs prFrontier = F)
    (hpm : x.regs prPm = PM) (hpu : x.regs prPu = PU) (hM : FMatAt w x.mem PM M F) (hu : FVecAt w x.mem PU u F)
    (hb : ∀ i j, RatHeightLE b (M i j)) (hub : ∀ i, ratBits (u i) ≤ K)
    (hfit : Fits w (F + time (FinEnum.card α) (FinEnum.card β) b K)) :
    ∃ y, ExecWithin w program x y (time (FinEnum.card α) (FinEnum.card β) b K) ∧
      FVecAt w y.mem (y.regs prRes) (MaxMinorFinder.bareiss.pre M u) (y.regs prFrontier) ∧
      F ≤ y.regs prFrontier ∧ y.regs prFrontier ≤ F + time (FinEnum.card α) (FinEnum.card β) b K ∧
      (∀ a < F, y.mem a = x.mem a) ∧ y.regs prBeta = radix w ∧ y.regs prHalf = w / 2 ∧
      y.regs prPm = PM ∧ y.regs prPu = PU := by
  obtain ⟨m, hm⟩ : ∃ m, FinEnum.card α = m := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, FinEnum.card β = n := ⟨_, rfl⟩
  rw [hm, hn] at hfit ⊢
  have hT : time m n b K = FinderW.time m n b + FinderW.alloc m n b + DeltaW.time m n b + DeltaW.alloc m n b +
      AdjW.time m n b + AdjW.alloc m n b + PreW.time m n (preBits m n b K) + PreW.alloc m n (preBits m n b K) + 40 :=
    rfl
  -- the sizes of `δ` and of the adjugate
  have hδb : ratBits (MaxMinorFinder.bareiss.delta M) ≤ preBits m n b K := by
    have h₁ := ratBits_bareiss_delta_le M hb
    rw [hm, hn] at h₁
    have h₂ : deltaMakeBits m n b ≤ AdjW.mulBits m n b := by unfold AdjW.mulBits; omega
    unfold preBits A0DataW.kerBits; omega
  have hadjb : ∀ a c, ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows
      (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ preBits m n b K := fun a c => by
    have h₁ : ratBits ((M.submatrix (MaxMinorFinder.bareissMinor M).rows
        (MaxMinorFinder.bareissMinor M).cols).adjugate a c) ≤ AdjW.mulBits (FinEnum.card α) (FinEnum.card β) b :=
      AdjW.ratBits_adjugate_bareissMinor_le M hb a c
    rw [hm, hn] at h₁
    unfold preBits A0DataW.kerBits; omega
  have hubK : ∀ i, ratBits (u i) ≤ preBits m n b K := fun i => (hub i).trans (by unfold preBits; omega)
  unfold program
  wram_exec [hpm, hbeta, hhalf, hf]
  refine WP.name fun x₁ hx₁ => ?_
  have hm₁ : x₁.mem = x.mem := by subst hx₁; rfl
  have k₁ : ∀ j : Fin 192, 120 ≤ j.val → x₁.regs j = x.regs j := fun j hj => by
    have n₁ : j ≠ fwPm := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₂ : j ≠ fwBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₃ : j ≠ fwHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ fwFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₁; wram_simp
  have hM₁ : FMatAt w x₁.mem PM M F := by rw [hm₁]; exact hM
  wram_call (FinderW.exec_rename (natBank h120) (natBank_injective _) hw x₁ (M := M) (b := b) (f := F)
    (by subst hx₁; wram_simp [hbeta]) (by subst hx₁; wram_simp [hhalf]) (by subst hx₁; wram_simp [hf])
    (by
      have e : x₁.regs (natBank h120 FinderW.pm) = PM := by subst hx₁; wram_simp [hpm]
      rw [e]; exact hM₁)
    hb (by rw [hm, hn]; exact hfit.of_le (by omega)))
    with y₁ ⟨hst₁, -, hlo₁, hhi₁, hmem₁, -, -, -, hout₁⟩
  rw [hm, hn] at hhi₁
  obtain ⟨PS, hPS⟩ : ∃ v, y₁.regs (natBank h120 FinderW.res) = v := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, y₁.regs (natBank h120 FinderW.frontier) = v := ⟨_, rfl⟩
  have hst : BareissStateAt w y₁.mem PS (MaxMinorFinder.bareissState M) F₁ := by rw [← hPS, ← hF₁]; exact hst₁
  have hlo₁' : F ≤ F₁ := by rw [← hF₁]; exact hlo₁
  have hhi₁' : F₁ ≤ F + FinderW.alloc m n b := by rw [← hF₁]; exact hhi₁
  have hm₁' : ∀ a < F, y₁.mem a = x.mem a := fun a ha => by rw [hmem₁ a ha, hm₁]
  have k₁' : ∀ j : Fin 192, 120 ≤ j.val → y₁.regs j = x.regs j := fun j hj => by
    rw [hout₁ j fun i => natBank_ne _ hj i, k₁ j hj]
  have hPS' : y₁.regs fwRes = PS := hPS
  have hF₁' : y₁.regs fwFr = F₁ := hF₁
  have y₁pm : y₁.regs prPm = PM := by rw [k₁' prPm (by decide), hpm]
  have y₁β : y₁.regs prBeta = radix w := by rw [k₁' prBeta (by decide), hbeta]
  have y₁h : y₁.regs prHalf = w / 2 := by rw [k₁' prHalf (by decide), hhalf]
  wram_exec [hPS', hF₁', y₁pm, y₁β, y₁h]
  refine WP.name fun x₂ hx₂ => ?_
  have hm₂ : x₂.mem = y₁.mem := by subst hx₂; rfl
  have k₂ : ∀ j : Fin 192, 120 ≤ j.val → j ≠ uSt → j ≠ uF → x₂.regs j = y₁.regs j := fun j hj n₁ n₂ => by
    have n₃ : j ≠ dPm := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ dPst := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ dBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ dHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₇ : j ≠ dFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₂; wram_simp
  have x₂St : x₂.regs uSt = PS := by subst hx₂; wram_simp [hPS']
  have hM₂ : FMatAt w x₂.mem PM M F₁ := by rw [hm₂]; exact (hM.mono_mem fun a ha => hm₁' a ha).mono hlo₁'
  have hst₂ : BareissStateAt w x₂.mem PS (MaxMinorFinder.bareissState M) F₁ := by rw [hm₂]; exact hst
  wram_call (DeltaW.exec_rename (natBank h77) (natBank_injective _) hw x₂ (M := M) (b := b) (f := F₁)
    (by subst hx₂; wram_simp [y₁β]) (by subst hx₂; wram_simp [y₁h]) (by subst hx₂; wram_simp [hF₁'])
    (by
      have e : x₂.regs (natBank h77 DeltaW.pm) = PM := by subst hx₂; wram_simp [y₁pm]
      rw [e]; exact hM₂)
    (by
      have e : x₂.regs (natBank h77 DeltaW.pst) = PS := by subst hx₂; wram_simp [hPS']
      rw [e]; exact hst₂)
    hb (by rw [hm, hn]; exact hfit.of_le (by omega)))
    with y₂ ⟨hδ₂, -, hlo₂, hhi₂, hmem₂, -, -, -, -, hout₂⟩
  rw [hm, hn] at hhi₂
  obtain ⟨PD, hPD⟩ : ∃ v, y₂.regs (natBank h77 DeltaW.res) = v := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ v, y₂.regs (natBank h77 DeltaW.frontier) = v := ⟨_, rfl⟩
  have hδ : RatAt w y₂.mem PD (MaxMinorFinder.bareiss.delta M) F₂ := by rw [← hPD, ← hF₂]; exact hδ₂
  have hlo₂' : F₁ ≤ F₂ := by rw [← hF₂]; exact hlo₂
  have hhi₂' : F₂ ≤ F₁ + DeltaW.alloc m n b := by rw [← hF₂]; exact hhi₂
  have hm₂' : ∀ a < F₁, y₂.mem a = y₁.mem a := fun a ha => by rw [hmem₂ a ha, hm₂]
  have k₂' : ∀ j : Fin 192, 120 ≤ j.val → j ≠ uSt → j ≠ uF → y₂.regs j = y₁.regs j := fun j hj n₁ n₂ => by
    rw [hout₂ j fun i => natBank_ne _ (by omega) i, k₂ j hj n₁ n₂]
  have hPD' : y₂.regs dRes = PD := hPD
  have hF₂' : y₂.regs dFr = F₂ := hF₂
  have y₂St : y₂.regs uSt = PS := by rw [hout₂ uSt fun i => natBank_ne _ (by decide) i, x₂St]
  have y₂pm : y₂.regs prPm = PM := by rw [k₂' prPm (by decide) (by decide) (by decide), y₁pm]
  have y₂β : y₂.regs prBeta = radix w := by rw [k₂' prBeta (by decide) (by decide) (by decide), y₁β]
  have y₂h : y₂.regs prHalf = w / 2 := by rw [k₂' prHalf (by decide) (by decide) (by decide), y₁h]
  wram_exec [hPD', hF₂', y₂pm, y₂St, y₂β, y₂h]
  refine WP.name fun x₃ hx₃ => ?_
  have hm₃ : x₃.mem = y₂.mem := by subst hx₃; rfl
  have k₃ : ∀ j : Fin 192, 155 ≤ j.val → j ≠ uDl → j ≠ uF → x₃.regs j = y₂.regs j := fun j hj n₁ n₂ => by
    have n₃ : j ≠ aPm := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ aPst := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ aPd := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ aBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₇ : j ≠ aHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₈ : j ≠ aFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₃; wram_simp
  have x₃St : x₃.regs uSt = PS := by subst hx₃; wram_simp [y₂St]
  have x₃Dl : x₃.regs uDl = PD := by subst hx₃; wram_simp [hPD']
  have hM₃ : FMatAt w x₃.mem PM M F₂ := by
    rw [hm₃]; exact (hM.mono_mem fun a ha => by rw [hm₂' a (by omega), hm₁' a ha]).mono (by omega)
  have hst₃ : BareissStateAt w x₃.mem PS (MaxMinorFinder.bareissState M) F₂ := by
    rw [hm₃]; exact (hst.mono_mem fun a ha => hm₂' a ha).mono hlo₂'
  have hδ₃ : RatAt w x₃.mem PD (MaxMinorFinder.bareiss.delta M) F₂ := by rw [hm₃]; exact hδ
  wram_call (AdjW.exec_rename (natBank h155) (natBank_injective _) hw x₃ (M := M) (b := b) (f := F₂)
    (by subst hx₃; wram_simp [y₂β]) (by subst hx₃; wram_simp [y₂h]) (by subst hx₃; wram_simp [hF₂'])
    (by
      have e : x₃.regs (natBank h155 AdjW.pm) = PM := by subst hx₃; wram_simp [y₂pm]
      rw [e]; exact hM₃)
    (by
      have e : x₃.regs (natBank h155 AdjW.pst) = PS := by subst hx₃; wram_simp [y₂St]
      rw [e]; exact hst₃)
    (by
      have e : x₃.regs (natBank h155 AdjW.pdelta) = PD := by subst hx₃; wram_simp [hPD']
      rw [e]; exact hδ₃)
    hb (by rw [hm, hn]; exact hfit.of_le (by omega)))
    with y₃ ⟨hadj₃, -, hlo₃, hhi₃, hmem₃, -, -, -, -, -, hout₃⟩
  rw [hm, hn] at hhi₃
  obtain ⟨PA, hPA⟩ : ∃ v, y₃.regs (natBank h155 AdjW.res) = v := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ v, y₃.regs (natBank h155 AdjW.frontier) = v := ⟨_, rfl⟩
  have hadj : MatAt w y₃.mem PA (M.submatrix (MaxMinorFinder.bareissMinor M).rows
      (MaxMinorFinder.bareissMinor M).cols).adjugate F₃ := by rw [← hPA, ← hF₃]; exact hadj₃
  have hlo₃' : F₂ ≤ F₃ := by rw [← hF₃]; exact hlo₃
  have hhi₃' : F₃ ≤ F₂ + AdjW.alloc m n b := by rw [← hF₃]; exact hhi₃
  have hm₃' : ∀ a < F₂, y₃.mem a = y₂.mem a := fun a ha => by rw [hmem₃ a ha, hm₃]
  have k₃' : ∀ j : Fin 192, 155 ≤ j.val → j ≠ uDl → j ≠ uF → y₃.regs j = y₂.regs j := fun j hj n₁ n₂ => by
    rw [hout₃ j fun i => natBank_ne _ hj i, k₃ j hj n₁ n₂]
  have hPA' : y₃.regs aRes = PA := hPA
  have hF₃' : y₃.regs aFr = F₃ := hF₃
  have y₃St : y₃.regs uSt = PS := by rw [hout₃ uSt fun i => natBank_ne _ (by decide) i, x₃St]
  have y₃Dl : y₃.regs uDl = PD := by rw [hout₃ uDl fun i => natBank_ne _ (by decide) i, x₃Dl]
  have y₃pu : y₃.regs prPu = PU := by
    rw [k₃' prPu (by decide) (by decide) (by decide), k₂' prPu (by decide) (by decide) (by decide),
      k₁' prPu (by decide), hpu]
  have y₃β : y₃.regs prBeta = radix w := by rw [k₃' prBeta (by decide) (by decide) (by decide), y₂β]
  have y₃h : y₃.regs prHalf = w / 2 := by rw [k₃' prHalf (by decide) (by decide) (by decide), y₂h]
  wram_exec [hPA', hF₃', y₃St, y₃Dl, y₃pu, y₃β, y₃h]
  refine WP.name fun x₄ hx₄ => ?_
  have hm₄ : x₄.mem = y₃.mem := by subst hx₄; rfl
  have k₄ : ∀ j : Fin 192, 140 ≤ j.val → j ≠ uAd → j ≠ uF → x₄.regs j = y₃.regs j := fun j hj n₁ n₂ => by
    have n₃ : j ≠ pPst := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₄ : j ≠ pPd := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₅ : j ≠ pPa := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₆ : j ≠ pPw := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₇ : j ≠ pBeta := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₈ : j ≠ pHalf := fun e => by rw [e] at hj; exact absurd hj (by decide)
    have n₉ : j ≠ pFr := fun e => by rw [e] at hj; exact absurd hj (by decide)
    subst hx₄; wram_simp
  have hst₄ : BareissStateAt w x₄.mem PS (MaxMinorFinder.bareissState M) F₃ := by
    rw [hm₄]; exact (hst.mono_mem fun a ha => by rw [hm₃' a (by omega), hm₂' a ha]).mono (by omega)
  have hδ₄ : RatAt w x₄.mem PD (MaxMinorFinder.bareiss.delta M) F₃ := by
    rw [hm₄]; exact (hδ.mono_mem fun a ha => hm₃' a ha).mono hlo₃'
  have hadj₄ : MatAt w x₄.mem PA (M.submatrix (MaxMinorFinder.bareissMinor M).rows
      (MaxMinorFinder.bareissMinor M).cols).adjugate F₃ := by rw [hm₄]; exact hadj
  have hu₄ : FVecAt w x₄.mem PU u F₃ := by
    rw [hm₄]
    exact (hu.mono_mem fun a ha => by rw [hm₃' a (by omega), hm₂' a (by omega), hm₁' a ha]).mono (by omega)
  wram_call (PreW.exec_rename (natBank h140) (natBank_injective _) hw x₄ (M := M) (u := u) (K := preBits m n b K)
    (f := F₃) (by subst hx₄; wram_simp [y₃β]) (by subst hx₄; wram_simp [y₃h]) (by subst hx₄; wram_simp [hF₃'])
    (by
      have e : x₄.regs (natBank h140 PreW.pst) = PS := by subst hx₄; wram_simp [y₃St]
      rw [e]; exact hst₄)
    (by
      have e : x₄.regs (natBank h140 PreW.pdelta) = PD := by subst hx₄; wram_simp [y₃Dl]
      rw [e]; exact hδ₄)
    (by
      have e : x₄.regs (natBank h140 PreW.padj) = PA := by subst hx₄; wram_simp [hPA']
      rw [e]; exact hadj₄)
    (by
      have e : x₄.regs (natBank h140 PreW.pw) = PU := by subst hx₄; wram_simp [y₃pu]
      rw [e]; exact hu₄)
    hδb hadjb hubK (by rw [hm, hn]; exact hfit.of_le (by omega)))
    with y₄ ⟨hpre₄, hlo₄, hhi₄, hmem₄, -, -, -, -, -, -, hout₄⟩
  rw [hm, hn] at hhi₄
  obtain ⟨PR, hPR⟩ : ∃ v, y₄.regs (natBank h140 PreW.res) = v := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ v, y₄.regs (natBank h140 PreW.frontier) = v := ⟨_, rfl⟩
  have hpre : FVecAt w y₄.mem PR (MaxMinorFinder.bareiss.pre M u) F₄ := by rw [← hPR, ← hF₄]; exact hpre₄
  have hlo₄' : F₃ ≤ F₄ := by rw [← hF₄]; exact hlo₄
  have hhi₄' : F₄ ≤ F₃ + PreW.alloc m n (preBits m n b K) := by rw [← hF₄]; exact hhi₄
  have k₄' : ∀ j : Fin 192, 140 ≤ j.val → j ≠ uAd → j ≠ uF → y₄.regs j = y₃.regs j := fun j hj n₁ n₂ => by
    rw [hout₄ j fun i => natBank_ne _ hj i, k₄ j hj n₁ n₂]
  have hPR' : y₄.regs pRes = PR := hPR
  have hF₄' : y₄.regs pFr = F₄ := hF₄
  have kr : ∀ j : Fin 192, 176 ≤ j.val → y₄.regs j = x.regs j := fun j hj => by
    rw [k₄' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)),
      k₃' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)),
      k₂' j (by omega) (fun e => by rw [e] at hj; exact absurd hj (by decide))
        (fun e => by rw [e] at hj; exact absurd hj (by decide)), k₁' j (by omega)]
  have hmem : ∀ a < F, y₄.mem a = x.mem a := fun a ha => by
    rw [hmem₄ a (by omega), hm₄, hm₃' a (by omega), hm₂' a (by omega), hm₁' a ha]
  have e₁ : FinderW.time (FinEnum.card α) (FinEnum.card β) b = FinderW.time m n b := by rw [hm, hn]
  have e₂ : DeltaW.time (FinEnum.card α) (FinEnum.card β) b = DeltaW.time m n b := by rw [hm, hn]
  have e₃ : AdjW.time (FinEnum.card α) (FinEnum.card β) b = AdjW.time m n b := by rw [hm, hn]
  have e₄ : PreW.time (FinEnum.card α) (FinEnum.card β) (preBits m n b K) = PreW.time m n (preBits m n b K) := by
    rw [hm, hn]
  wram_exec [hPR', hF₄']
  refine ⟨by wram_simp; exact hpre, by wram_simp; omega, by wram_simp; omega,
    fun a ha => by wram_simp; exact hmem a ha, ?_, ?_, ?_, ?_⟩
  · wram_simp; rw [kr prBeta (by decide), hbeta]
  · wram_simp; rw [kr prHalf (by decide), hhalf]
  · wram_simp; rw [kr prPm (by decide), hpm]
  · wram_simp; rw [kr prPu (by decide), hpu]

/-- **The implementation of `PreSpec`** by the finder kernel. -/
def spec : PreSpec where
  program := program
  time := time
  time_mono := time_mono
  C := 20000000000000
  eM := 1
  eN := 10
  eB := 3
  eK := 3
  time_le := time_le
  exec := by
    intro w hw x α β _ _ _ _ _ _ M u b K F PM PU hbeta hhalf hf hpm hpu hM hu hb hub hfit
    exact exec hw x hbeta hhalf hf hpm hpu hM hu hb hub hfit

end PreImplW

end ShortestVectorLIP.WordRAM.IqsW
