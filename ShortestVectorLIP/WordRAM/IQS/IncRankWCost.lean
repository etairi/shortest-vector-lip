import ShortestVectorLIP.WordRAM.IQS.IncRankW2
import ShortestVectorLIP.WordRAM.IQS.ExitSearchWCost

/-!
# [IQS18] on the word RAM: the rank increment, III (the closed form and the contract)

The closed form of the bound of the rank increment `IncRankW` (`IncRankW2.lean`) and the instance `IncRankW.incRankSpec` of
the contract `IncRankSpec` (`WordRAM/IQS/Specs.lean`) for `incrementRank MaxMinorFinder.bareiss A₀ (blowup B d) d' S`,
`S = {0, …, k − 1}` ([IQS18] Thm. 5.1, first part; [IQS17] Algorithm 2, lines 1–25). It proves no numbered lemma of the
paper.

## The closed form

The bit bound `K = kb m n d β` of every number satisfies `K + 1 ≤ 24 (n d + 1)² (β + 1)` (`kb_succ_le`), and

`time p m n d d' k β ≤ 4·10¹² (p + 1)⁴ (m + n + 1)¹⁵ (d + 1)²² (d' + 1)⁷ (k + 1)⁴ (β + 1)³` (`time_le`).

The exponents of `p` and `d` come from the exit search (`ExitSearchW.time_le`): its rounds compute bases of spanning lists
of `p d² (l + n d)` vectors with the Bareiss finder on `m d` rows (bounded for wide matrices,
`iqs_basisListW_time_le_wide`), a term quadratic in `K`; the exponent of `m + n` from the range tests of the exit search
and of the backward selection; the exponent `3` of `β` from the cubic bounds of the preimage and range tests. The
backward selection is bounded with `ℓ ≤ d'` (it runs only then), which moves its factor `(ℓ + 1)³` into `d'`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM Cslib.WordRAM.Multiword ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

namespace IncRankW

/-- **The bit bound is linear in `β`**: `kb m n d β + 1 ≤ 24 (n d + 1)² (β + 1)`. -/
theorem kb_succ_le (m n d β : ℕ) : kb m n d β + 1 ≤ 24 * ((n * d + 1) ^ 2 * (β + 1)) := by
  unfold kb A0DataW.kerBits AdjW.mulBits deltaMakeBits AdjW.solveBits bareissBits
  obtain ⟨N, hN⟩ : ∃ v, n * d = v := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ v, m * d = v := ⟨_, rfl⟩
  rw [hN, ha]
  have h₂ : min N (N + 1) = N := min_eq_left (by omega)
  rw [h₂]
  have h₁ : min a N ≤ N := min_le_right _ _
  obtain ⟨c, hc⟩ : ∃ v, min a N = v := ⟨_, rfl⟩
  rw [hc] at h₁ ⊢
  have h₃ : (c + 1) * (c + (N + 1) * β + 3) ≤ (N + 1) * (N + (N + 1) * β + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨X, hX⟩ : ∃ v, (N + 1) ^ 2 * (β + 1) = v := ⟨_, rfl⟩
  have g₁ : N + (N + 1) * β + 3 ≤ 3 * ((N + 1) * (β + 1)) := by nlinarith [Nat.zero_le (N * β)]
  have g₂ : N + (N + 1 + 1) * β + 3 ≤ 3 * ((N + 1) * (β + 1)) := by nlinarith [Nat.zero_le (N * β)]
  have e₃ : (N + 1) * (N + (N + 1) * β + 3) ≤ 3 * X := by
    calc (N + 1) * (N + (N + 1) * β + 3) ≤ (N + 1) * (3 * ((N + 1) * (β + 1))) := Nat.mul_le_mul_left _ g₁
      _ = 3 * X := by rw [← hX]; ring
  have e₂ : (N + 1) * (N + (N + 1 + 1) * β + 3) ≤ 3 * X := by
    calc (N + 1) * (N + (N + 1 + 1) * β + 3) ≤ (N + 1) * (3 * ((N + 1) * (β + 1))) := Nat.mul_le_mul_left _ g₂
      _ = 3 * X := by rw [← hX]; ring
  have e₁ : N * (N * β) ≤ X := by
    calc N * (N * β) ≤ (N + 1) * ((N + 1) * (β + 1)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = X := by rw [← hX]; ring
  have hβX : β + 1 ≤ X := by
    calc β + 1 = 1 * (β + 1) := by ring
      _ ≤ (N + 1) ^ 2 * (β + 1) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
      _ = X := hX
  rw [hX]
  omega

set_option maxHeartbeats 4000000 in
/-- **Closed form of the bound of the rank increment**:
`time p m n d d' k β ≤ 4·10¹² (p + 1)⁴ (m + n + 1)¹⁵ (d + 1)²² (d' + 1)⁷ (k + 1)⁴ (β + 1)³`. -/
theorem time_le (p m n d d' k β : ℕ) : time p m n d d' k β ≤
    4000000000000 * (p + 1) ^ 4 * (m + n + 1) ^ 15 * (d + 1) ^ 22 * (d' + 1) ^ 7 * (k + 1) ^ 4 * (β + 1) ^ 3 := by
  have a₁ := A0DataW.time_le (m * d) (n * d) β
  have a₂ := ExitSearchW.time_le p m n d (kb m n d β)
  have a₃ := PreKerW.time_le (m * d) (n * d) (m * d) (kb m n d β)
  have a₄ := BackSelW.time_le p m n d d' (kb m n d β)
  have a₅ := PathPencilW.time_le m n d d'
  have a₆ := FinderW.time_le (m * d * d') (n * d * d') (kb m n d β)
  have a₇ := FindLambdaW.time_le (m * d) (n * d) d' k (kb m n d β)
  have c₁ := A0DataW.alloc_le (m * d) (n * d) β
  have c₂ := ExitSearchW.alloc_le p m n d (kb m n d β)
  have c₃ := PreKerW.alloc_le (m * d) (n * d) (m * d) (kb m n d β)
  have c₄ := BackSelW.alloc_le p m n d d' (kb m n d β)
  have c₅ := PathPencilW.alloc_le m n d d'
  have c₆ := FinderW.alloc_le (m * d * d') (n * d * d') (kb m n d β)
  have c₇ := FindLambdaW.alloc_le (m * d) (n * d) d' k (kb m n d β)
  have hK := kb_succ_le m n d β
  have f₁ : m * d + 1 ≤ (m + n + 1) * (d + 1) := by have := iqs_mnd_succ_le m n d; omega
  have f₂ : n * d + 1 ≤ (m + n + 1) * (d + 1) := by have := iqs_mnd_succ_le m n d; omega
  have f₃ : m * d * d' + 1 ≤ (m + n + 1) * (d + 1) * (d' + 1) :=
    (iqs_mul_succ_le (m * d) d').trans (Nat.mul_le_mul_right _ f₁)
  have f₄ : n * d * d' + 1 ≤ (m + n + 1) * (d + 1) * (d' + 1) :=
    (iqs_mul_succ_le (n * d) d').trans (Nat.mul_le_mul_right _ f₂)
  have f₅ : m + 1 ≤ m + n + 1 := by omega
  have f₆ : n + 1 ≤ m + n + 1 := by omega
  obtain ⟨P, hP⟩ : ∃ v, p + 1 = v := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ v, m + n + 1 = v := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ v, d + 1 = v := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ v, d' + 1 = v := ⟨_, rfl⟩
  obtain ⟨Kk, hKk⟩ : ∃ v, k + 1 = v := ⟨_, rfl⟩
  obtain ⟨Bt, hBt⟩ : ∃ v, β + 1 = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, kb m n d β + 1 = v := ⟨_, rfl⟩
  simp only [hP, hM, hD, hE, hKk, hBt, hQ] at a₁ a₂ a₃ a₄ a₅ a₆ a₇ c₁ c₂ c₃ c₄ c₅ c₆ c₇ hK f₁ f₂ f₃ f₄ f₅ f₆
  have hP1 : 1 ≤ P := by omega
  have hM1 : 1 ≤ M := by omega
  have hD1 : 1 ≤ D := by omega
  have hE1 : 1 ≤ E := by omega
  have hKk1 : 1 ≤ Kk := by omega
  have hBt1 : 1 ≤ Bt := by omega
  -- the bit bound
  have hQ1 : Q ≤ 24 * (M ^ 2 * D ^ 2 * Bt) := by
    calc Q ≤ 24 * ((n * d + 1) ^ 2 * Bt) := by omega
      _ ≤ 24 * ((M * D) ^ 2 * Bt) := by gcongr
      _ = 24 * (M ^ 2 * D ^ 2 * Bt) := by ring
  have hQ2 : Q ^ 2 ≤ 576 * (M ^ 4 * D ^ 4 * Bt ^ 2) := by
    calc Q ^ 2 ≤ (24 * (M ^ 2 * D ^ 2 * Bt)) ^ 2 := by gcongr
      _ = 576 * (M ^ 4 * D ^ 4 * Bt ^ 2) := by ring
  have hQ3 : Q ^ 3 ≤ 13824 * (M ^ 6 * D ^ 6 * Bt ^ 3) := by
    calc Q ^ 3 ≤ (24 * (M ^ 2 * D ^ 2 * Bt)) ^ 3 := by gcongr
      _ = 13824 * (M ^ 6 * D ^ 6 * Bt ^ 3) := by ring
  obtain ⟨T, hT⟩ : ∃ v, P ^ 4 * M ^ 15 * D ^ 22 * E ^ 7 * Kk ^ 4 * Bt ^ 3 = v := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [← hT]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  -- the instruction bounds
  have b₁ : 60000000000 * (m * d + 1) * (n * d + 1) ^ 11 * Bt ^ 3 ≤ 60000000000 * T := by
    calc 60000000000 * (m * d + 1) * (n * d + 1) ^ 11 * Bt ^ 3 ≤
          60000000000 * (M * D) * (M * D) ^ 11 * Bt ^ 3 := by gcongr
      _ = 60000000000 * (P ^ 0 * M ^ 12 * D ^ 12 * E ^ 0 * Kk ^ 0 * Bt ^ 3) := by ring
      _ ≤ 60000000000 * T := by rw [← hT]; gcongr <;> omega
  have b₂ : 52800 * (P ^ 4 * M ^ 10 * D ^ 18 * Q ^ 2) ≤ 30412800 * T := by
    calc 52800 * (P ^ 4 * M ^ 10 * D ^ 18 * Q ^ 2) ≤
          52800 * (P ^ 4 * M ^ 10 * D ^ 18 * (576 * (M ^ 4 * D ^ 4 * Bt ^ 2))) := by gcongr
      _ = 30412800 * (P ^ 4 * M ^ 14 * D ^ 22 * E ^ 0 * Kk ^ 0 * Bt ^ 2) := by ring
      _ ≤ 30412800 * T := by rw [← hT]; gcongr <;> omega
  have b₂' : 110600200 * (P * M ^ 9 * D ^ 9 * Q ^ 3) ≤ 1528937164800 * T := by
    calc 110600200 * (P * M ^ 9 * D ^ 9 * Q ^ 3) ≤
          110600200 * (P * M ^ 9 * D ^ 9 * (13824 * (M ^ 6 * D ^ 6 * Bt ^ 3))) := by gcongr
      _ = 1528937164800 * (P ^ 1 * M ^ 15 * D ^ 15 * E ^ 0 * Kk ^ 0 * Bt ^ 3) := by ring
      _ ≤ 1528937164800 * T := by rw [← hT]; gcongr <;> omega
  have b₃ : 50000100 * (m * d + 1) * (n * d + 1) ^ 4 * Q ^ 3 ≤ 691201382400 * T := by
    calc 50000100 * (m * d + 1) * (n * d + 1) ^ 4 * Q ^ 3 ≤
          50000100 * (M * D) * (M * D) ^ 4 * (13824 * (M ^ 6 * D ^ 6 * Bt ^ 3)) := by gcongr
      _ = 691201382400 * (P ^ 0 * M ^ 11 * D ^ 11 * E ^ 0 * Kk ^ 0 * Bt ^ 3) := by ring
      _ ≤ 691201382400 * T := by rw [← hT]; gcongr <;> omega
  have b₄ : 55700000 * P * (m + 1) ^ 2 * (n + 1) ^ 7 * D ^ 11 * E ^ 3 * Q ^ 3 ≤ 769996800000 * T := by
    calc 55700000 * P * (m + 1) ^ 2 * (n + 1) ^ 7 * D ^ 11 * E ^ 3 * Q ^ 3 ≤
          55700000 * P * M ^ 2 * M ^ 7 * D ^ 11 * E ^ 3 * (13824 * (M ^ 6 * D ^ 6 * Bt ^ 3)) := by gcongr
      _ = 769996800000 * (P ^ 1 * M ^ 15 * D ^ 17 * E ^ 3 * Kk ^ 0 * Bt ^ 3) := by ring
      _ ≤ 769996800000 * T := by rw [← hT]; gcongr <;> omega
  have b₅ : 74 * ((m + 1) * (n + 1) * D ^ 4 * E ^ 2) ≤ 74 * T := by
    calc 74 * ((m + 1) * (n + 1) * D ^ 4 * E ^ 2) ≤ 74 * (M * M * D ^ 4 * E ^ 2) := by gcongr
      _ = 74 * (P ^ 0 * M ^ 2 * D ^ 4 * E ^ 2 * Kk ^ 0 * Bt ^ 0) := by ring
      _ ≤ 74 * T := by rw [← hT]; gcongr <;> omega
  have b₆ : 36000 * (m * d * d' + 1) * (n * d * d' + 1) ^ 6 * Q ^ 2 ≤ 20736000 * T := by
    calc 36000 * (m * d * d' + 1) * (n * d * d' + 1) ^ 6 * Q ^ 2 ≤
          36000 * (M * D * E) * (M * D * E) ^ 6 * (576 * (M ^ 4 * D ^ 4 * Bt ^ 2)) := by gcongr
      _ = 20736000 * (P ^ 0 * M ^ 11 * D ^ 11 * E ^ 7 * Kk ^ 0 * Bt ^ 2) := by ring
      _ ≤ 20736000 * T := by rw [← hT]; gcongr <;> omega
  have b₇ : 270000 * (m * d + 1) * (n * d + 1) ^ 6 * E ^ 7 * Kk ^ 4 * Q ^ 3 ≤ 3732480000 * T := by
    calc 270000 * (m * d + 1) * (n * d + 1) ^ 6 * E ^ 7 * Kk ^ 4 * Q ^ 3 ≤
          270000 * (M * D) * (M * D) ^ 6 * E ^ 7 * Kk ^ 4 * (13824 * (M ^ 6 * D ^ 6 * Bt ^ 3)) := by gcongr
      _ = 3732480000 * (P ^ 0 * M ^ 13 * D ^ 13 * E ^ 7 * Kk ^ 4 * Bt ^ 3) := by ring
      _ ≤ 3732480000 * T := by rw [← hT]; gcongr <;> omega
  -- the allocation bounds
  have d₁ : 20000000 * (m * d + 1) * (n * d + 1) ^ 9 * Bt ^ 2 ≤ 20000000 * T := by
    calc 20000000 * (m * d + 1) * (n * d + 1) ^ 9 * Bt ^ 2 ≤ 20000000 * (M * D) * (M * D) ^ 9 * Bt ^ 2 := by gcongr
      _ = 20000000 * (P ^ 0 * M ^ 10 * D ^ 10 * E ^ 0 * Kk ^ 0 * Bt ^ 2) := by ring
      _ ≤ 20000000 * T := by rw [← hT]; gcongr <;> omega
  have d₂ : 476700 * (P ^ 4 * M ^ 10 * D ^ 18 * Q ^ 2) ≤ 274579200 * T := by
    calc 476700 * (P ^ 4 * M ^ 10 * D ^ 18 * Q ^ 2) ≤
          476700 * (P ^ 4 * M ^ 10 * D ^ 18 * (576 * (M ^ 4 * D ^ 4 * Bt ^ 2))) := by gcongr
      _ = 274579200 * (P ^ 4 * M ^ 14 * D ^ 22 * E ^ 0 * Kk ^ 0 * Bt ^ 2) := by ring
      _ ≤ 274579200 * T := by rw [← hT]; gcongr <;> omega
  have d₃ : 210005 * (m * d + 1) * (n * d + 1) ^ 4 * Q ^ 2 ≤ 120962880 * T := by
    calc 210005 * (m * d + 1) * (n * d + 1) ^ 4 * Q ^ 2 ≤
          210005 * (M * D) * (M * D) ^ 4 * (576 * (M ^ 4 * D ^ 4 * Bt ^ 2)) := by gcongr
      _ = 120962880 * (P ^ 0 * M ^ 9 * D ^ 9 * E ^ 0 * Kk ^ 0 * Bt ^ 2) := by ring
      _ ≤ 120962880 * T := by rw [← hT]; gcongr <;> omega
  have d₄ : 240100 * P * (m + 1) ^ 2 * (n + 1) ^ 6 * D ^ 10 * E ^ 3 * Q ^ 2 ≤ 138297600 * T := by
    calc 240100 * P * (m + 1) ^ 2 * (n + 1) ^ 6 * D ^ 10 * E ^ 3 * Q ^ 2 ≤
          240100 * P * M ^ 2 * M ^ 6 * D ^ 10 * E ^ 3 * (576 * (M ^ 4 * D ^ 4 * Bt ^ 2)) := by gcongr
      _ = 138297600 * (P ^ 1 * M ^ 12 * D ^ 14 * E ^ 3 * Kk ^ 0 * Bt ^ 2) := by ring
      _ ≤ 138297600 * T := by rw [← hT]; gcongr <;> omega
  have d₅ : 14 * ((m + 1) * (n + 1) * D ^ 4 * E ^ 2) ≤ 14 * T := by
    calc 14 * ((m + 1) * (n + 1) * D ^ 4 * E ^ 2) ≤ 14 * (M * M * D ^ 4 * E ^ 2) := by gcongr
      _ = 14 * (P ^ 0 * M ^ 2 * D ^ 4 * E ^ 2 * Kk ^ 0 * Bt ^ 0) := by ring
      _ ≤ 14 * T := by rw [← hT]; gcongr <;> omega
  have d₆ : 1300 * (m * d * d' + 1) * (n * d * d' + 1) ^ 6 * Q ^ 2 ≤ 748800 * T := by
    calc 1300 * (m * d * d' + 1) * (n * d * d' + 1) ^ 6 * Q ^ 2 ≤
          1300 * (M * D * E) * (M * D * E) ^ 6 * (576 * (M ^ 4 * D ^ 4 * Bt ^ 2)) := by gcongr
      _ = 748800 * (P ^ 0 * M ^ 11 * D ^ 11 * E ^ 7 * Kk ^ 0 * Bt ^ 2) := by ring
      _ ≤ 748800 * T := by rw [← hT]; gcongr <;> omega
  have d₇ : 4400 * (m * d + 1) * (n * d + 1) ^ 6 * E ^ 7 * Kk ^ 3 * Q ^ 2 ≤ 2534400 * T := by
    calc 4400 * (m * d + 1) * (n * d + 1) ^ 6 * E ^ 7 * Kk ^ 3 * Q ^ 2 ≤
          4400 * (M * D) * (M * D) ^ 6 * E ^ 7 * Kk ^ 3 * (576 * (M ^ 4 * D ^ 4 * Bt ^ 2)) := by gcongr
      _ = 2534400 * (P ^ 0 * M ^ 11 * D ^ 11 * E ^ 7 * Kk ^ 3 * Bt ^ 2) := by ring
      _ ≤ 2534400 * T := by rw [← hT]; gcongr <;> omega
  have eT : 4000000000000 * P ^ 4 * M ^ 15 * D ^ 22 * E ^ 7 * Kk ^ 4 * Bt ^ 3 = 4000000000000 * T := by
    rw [← hT]; ring
  unfold time instr allocB pathTime pathAlloc
  rw [hP, hM, hD, hE, hKk, hBt, eT]
  omega

/-! ### The contract -/

/-- **The rank increment on the word RAM implements its contract** `IncRankSpec` ([IQS18] Thm. 5.1, first part;
[IQS17] Algorithm 2, lines 1–25): the program `IncRankW.program`, the bound `IncRankW.time`, and the closed form
`4·10¹² (p + 1)⁴ (m + n + 1)¹⁵ (d + 1)²² (d' + 1)⁷ (k + 1)⁴ (β + 1)³`. -/
def incRankSpec : IncRankSpec where
  program := program
  time := time
  time_mono := fun hp hm hn hd hd' hk hβ => time_mono hp hm hn hd hd' hk hβ
  C := 4000000000000
  eP := 4
  eMN := 15
  eD := 22
  eDp := 7
  eK := 4
  eB := 3
  time_le := time_le
  exec := fun hw x => exec hw x

/-- The program of the contract is `IncRankW.program`. -/
theorem incRankSpec_program : incRankSpec.program = program := rfl

end IncRankW

end ShortestVectorLIP.WordRAM.IqsW
