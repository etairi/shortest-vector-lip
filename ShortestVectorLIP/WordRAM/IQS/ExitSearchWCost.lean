import ShortestVectorLIP.WordRAM.IQS.ExitSearchW

/-!
# [IQS18] on the word RAM: closed forms of the Wong phase of the rank increment

Closed forms, with one exponent per parameter, of the costs of one step of the second Wong sequence (`WongStepW`,
`WongWStep.lean`) and of the exit search (`ExitSearchW`, `ExitSearchW.lean`) of the rank increment ([IQS18] Thm. 5.1;
[IQS17] Algorithm 2, lines 1–6). The step is used on members `wongGens k` of at most `m d` vectors (`length_wongGens_le`),
so its closed form assumes `l ≤ m d`. It proves no numbered lemma of the paper.

* `iqs_finderW_time_le_wide`, `iqs_finderW_alloc_le_wide`, `iqs_basisListW_time_le_wide`,
  `iqs_basisListW_alloc_le_wide`: for matrices with few rows and many columns (the spanning lists of the Wong
  sequence: `m d` rows, `p d² (l + n d)` columns) the Bareiss finder costs `O((m + 1)⁵ (n + 1)⁴ (b + 1)²)`, from the bit
  bound `bareissBits m n b + 1 ≤ 6 (m + 1)² (n + 1) (b + 1)` (`iqs_bareissBits_succ_le_wide`);
* `WongStepW.time_le_of_le`: for `l ≤ m d`,
  `time p m n d l K ≤ 26400 (p+1)⁴ (m+n+1)⁹ (d+1)¹⁷ (K+1)² + 50100000 (p+1) (m+n+1)⁵ (d+1)⁵ (K+1)³`;
* `WongStepW.alloc_le_of_le`: for `l ≤ m d`, `alloc p m n d l K ≤ 212100 (p+1)⁴ (m+n+1)⁹ (d+1)¹⁷ (K+1)²`;
* `ExitSearchW.time_le`:
  `time p m n d K ≤ 52800 (p+1)⁴ (m+n+1)¹⁰ (d+1)¹⁸ (K+1)² + 110600200 (p+1) (m+n+1)⁹ (d+1)⁹ (K+1)³`;
* `ExitSearchW.alloc_le`: `alloc p m n d K ≤ 476700 (p+1)⁴ (m+n+1)¹⁰ (d+1)¹⁸ (K+1)²`.

The terms in `(K + 1)²` and `(K + 1)³` are kept apart: the dominant one in `p` and `d` (the basis of the next spanning
list, `BasisListW`) is quadratic in `K`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open Cslib.WordRAM ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace

/-! ### Elementary bounds -/

/-- `a b + 1 ≤ (a + 1)(b + 1)`. -/
theorem iqs_mul_succ_le (a b : ℕ) : a * b + 1 ≤ (a + 1) * (b + 1) := by nlinarith

/-- `m d + n d + 1 ≤ (m + n + 1)(d + 1)`. -/
theorem iqs_mnd_succ_le (m n d : ℕ) : m * d + n * d + 1 ≤ (m + n + 1) * (d + 1) := by nlinarith

/-- `p d² + 1 ≤ (p + 1)(d + 1)²`. -/
theorem iqs_pdd_succ_le (p d : ℕ) : p * (d * d) + 1 ≤ (p + 1) * (d + 1) ^ 2 := by nlinarith

/-! ### The Bareiss finder on wide matrices -/

/-- The bit bound of the Bareiss elimination, linear in the number of columns: `bareissBits m n b + 1 ≤
6 (m + 1)² (n + 1) (b + 1)`. -/
theorem iqs_bareissBits_succ_le_wide (m n b : ℕ) :
    bareissBits m n b + 1 ≤ 6 * ((m + 1) ^ 2 * (n + 1) * (b + 1)) := by
  unfold bareissBits
  have h₁ : min m n ≤ m := min_le_left _ _
  obtain ⟨c, hc⟩ : ∃ v, min m n = v := ⟨_, rfl⟩
  rw [hc] at h₁ ⊢
  obtain ⟨W, hW⟩ : ∃ v, (m + 1) ^ 2 * (n + 1) * (b + 1) = v := ⟨_, rfl⟩
  have g : c + (n + 1) * b + 3 ≤ 3 * ((m + 1) * (n + 1) * (b + 1)) := by
    nlinarith [Nat.zero_le (n * b), Nat.zero_le (m * n), Nat.zero_le (m * b), Nat.zero_le (m * n * b)]
  have g₂ : (c + 1) * (c + (n + 1) * b + 3) ≤ 3 * W := by
    calc (c + 1) * (c + (n + 1) * b + 3) ≤ (m + 1) * (3 * ((m + 1) * (n + 1) * (b + 1))) :=
          Nat.mul_le_mul (by omega) g
      _ = 3 * W := by rw [← hW]; ring
  have hW1 : 1 ≤ W := by rw [← hW]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [hW]
  omega

set_option maxHeartbeats 1000000 in
/-- **The Bareiss finder on a wide matrix**: `FinderW.time m n b ≤ 26300 (m + 1)⁵ (n + 1)⁴ (b + 1)²`. -/
theorem iqs_finderW_time_le_wide (m n b : ℕ) :
    FinderW.time m n b ≤ 26300 * ((m + 1) ^ 5 * (n + 1) ^ 4 * (b + 1) ^ 2) := by
  have hc := FinderW.clearTime_le m n b
  have hK := iqs_bareissBits_succ_le_wide m n b
  unfold FinderW.time BareissElimColsW.time BareissStepW.time BareissEntry.time
  obtain ⟨K, hKd⟩ : ∃ v, bareissBits m n b = v := ⟨_, rfl⟩
  rw [hKd] at hK ⊢
  obtain ⟨A, hA⟩ : ∃ v, m + 1 = v := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ v, n + 1 = v := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ v, b + 1 = v := ⟨_, rfl⟩
  rw [hA, hB, hC] at hc hK ⊢
  have hA1 : 1 ≤ A := by omega
  have hB1 : 1 ≤ B := by omega
  have hC1 : 1 ≤ C := by omega
  obtain ⟨W, hW⟩ : ∃ v, A ^ 4 * B ^ 2 * C ^ 2 = v := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by rw [← hW]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨Y, hY⟩ : ∃ v, A ^ 5 * B ^ 3 * C ^ 2 = v := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ v, A ^ 5 * B ^ 4 * C ^ 2 = v := ⟨_, rfl⟩
  have hK2 : (K + 1) ^ 2 ≤ 36 * W := by
    calc (K + 1) ^ 2 ≤ (6 * (A ^ 2 * B * C)) ^ 2 := by gcongr
      _ = 36 * W := by rw [← hW]; ring
  have t₁ : m * n * (700 * (K + 1) ^ 2 + 22) ≤ 25222 * Y := by
    calc m * n * (700 * (K + 1) ^ 2 + 22) ≤ A * B * (700 * (36 * W) + 22 * W) := by gcongr <;> omega
      _ = 25222 * Y := by rw [← hY, ← hW]; ring
  have hAY : A ≤ Y := by
    calc A = A ^ 1 * B ^ 0 * C ^ 0 := by ring
      _ ≤ A ^ 5 * B ^ 3 * C ^ 2 := by gcongr <;> omega
      _ = Y := hY
  have t₂ : n * (m * n * (700 * (K + 1) ^ 2 + 22) + 50 * m + 100 + 10) ≤ 25382 * X := by
    calc n * (m * n * (700 * (K + 1) ^ 2 + 22) + 50 * m + 100 + 10) ≤ B * (25382 * Y) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 25382 * X := by rw [← hX, ← hY]; ring
  have hYX : Y ≤ X := by rw [← hX, ← hY]; gcongr; omega
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have t₃ : 837 * A * B ^ 3 * C ^ 2 ≤ 837 * X := by
    calc 837 * A * B ^ 3 * C ^ 2 = 837 * (A ^ 1 * B ^ 3 * C ^ 2) := by ring
      _ ≤ 837 * (A ^ 5 * B ^ 4 * C ^ 2) := by gcongr <;> omega
      _ = 837 * X := by rw [hX]
  rw [hX]
  omega

set_option maxHeartbeats 1000000 in
/-- **The Bareiss finder on a wide matrix, cells**: `FinderW.alloc m n b ≤ 970 (m + 1)⁵ (n + 1)⁴ (b + 1)²`. -/
theorem iqs_finderW_alloc_le_wide (m n b : ℕ) :
    FinderW.alloc m n b ≤ 970 * ((m + 1) ^ 5 * (n + 1) ^ 4 * (b + 1) ^ 2) := by
  have hc := FinderW.clearAlloc_le m n b
  have hK := iqs_bareissBits_succ_le_wide m n b
  unfold FinderW.alloc BareissElimColsW.alloc BareissStepW.alloc BareissEntry.alloc
  obtain ⟨K, hKd⟩ : ∃ v, bareissBits m n b = v := ⟨_, rfl⟩
  rw [hKd] at hK ⊢
  obtain ⟨A, hA⟩ : ∃ v, m + 1 = v := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ v, n + 1 = v := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ v, b + 1 = v := ⟨_, rfl⟩
  rw [hA, hB, hC] at hc hK ⊢
  have hA1 : 1 ≤ A := by omega
  have hB1 : 1 ≤ B := by omega
  have hC1 : 1 ≤ C := by omega
  obtain ⟨W, hW⟩ : ∃ v, A ^ 4 * B ^ 2 * C ^ 2 = v := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by rw [← hW]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨Y, hY⟩ : ∃ v, A ^ 5 * B ^ 3 * C ^ 2 = v := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ v, A ^ 5 * B ^ 4 * C ^ 2 = v := ⟨_, rfl⟩
  have hK2 : (K + 1) ^ 2 ≤ 36 * W := by
    calc (K + 1) ^ 2 ≤ (6 * (A ^ 2 * B * C)) ^ 2 := by gcongr
      _ = 36 * W := by rw [← hW]; ring
  have t₁ : m * n * (25 * (K + 1) ^ 2 + 1) ≤ 901 * Y := by
    calc m * n * (25 * (K + 1) ^ 2 + 1) ≤ A * B * (25 * (36 * W) + 1 * W) := by gcongr <;> omega
      _ = 901 * Y := by rw [← hY, ← hW]; ring
  have hAY : A ≤ Y := by
    calc A = A ^ 1 * B ^ 0 * C ^ 0 := by ring
      _ ≤ A ^ 5 * B ^ 3 * C ^ 2 := by gcongr <;> omega
      _ = Y := hY
  have t₂ : n * (m * n * (25 * (K + 1) ^ 2 + 1) + 3 * m + 10) ≤ 914 * X := by
    calc n * (m * n * (25 * (K + 1) ^ 2 + 1) + 3 * m + 10) ≤ B * (914 * Y) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 914 * X := by rw [← hX, ← hY]; ring
  have hYX : Y ≤ X := by rw [← hX, ← hY]; gcongr; omega
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have t₃ : 38 * A * B ^ 3 * C ^ 2 ≤ 38 * X := by
    calc 38 * A * B ^ 3 * C ^ 2 = 38 * (A ^ 1 * B ^ 3 * C ^ 2) := by ring
      _ ≤ 38 * (A ^ 5 * B ^ 4 * C ^ 2) := by gcongr <;> omega
      _ = 38 * X := by rw [hX]
  rw [hX]
  omega

/-- **Bases of wide spanning lists**: `BasisListW.time m l b ≤ 26400 (m + 1)⁵ (l + 1)⁴ (b + 1)²`. -/
theorem iqs_basisListW_time_le_wide (m l b : ℕ) :
    BasisListW.time m l b ≤ 26400 * ((m + 1) ^ 5 * (l + 1) ^ 4 * (b + 1) ^ 2) := by
  have h := iqs_finderW_time_le_wide m l b
  obtain ⟨X, hX⟩ : ∃ v, (m + 1) ^ 5 * (l + 1) ^ 4 * (b + 1) ^ 2 = v := ⟨_, rfl⟩
  rw [hX] at h
  have hml : m * l ≤ X := by
    calc m * l ≤ (m + 1) * (l + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (m + 1) ^ 1 * (l + 1) ^ 1 * (b + 1) ^ 0 := by ring
      _ ≤ (m + 1) ^ 5 * (l + 1) ^ 4 * (b + 1) ^ 2 := by gcongr <;> omega
      _ = X := hX
  have hl : l + 1 ≤ X := by
    calc l + 1 = (m + 1) ^ 0 * (l + 1) ^ 1 * (b + 1) ^ 0 := by ring
      _ ≤ (m + 1) ^ 5 * (l + 1) ^ 4 * (b + 1) ^ 2 := by gcongr <;> omega
      _ = X := hX
  unfold BasisListW.time GatherW.time
  rw [hX]
  omega

/-- **Bases of wide spanning lists, cells**: `BasisListW.alloc m l b ≤ 980 (m + 1)⁵ (l + 1)⁴ (b + 1)²`. -/
theorem iqs_basisListW_alloc_le_wide (m l b : ℕ) :
    BasisListW.alloc m l b ≤ 980 * ((m + 1) ^ 5 * (l + 1) ^ 4 * (b + 1) ^ 2) := by
  have h := iqs_finderW_alloc_le_wide m l b
  obtain ⟨X, hX⟩ : ∃ v, (m + 1) ^ 5 * (l + 1) ^ 4 * (b + 1) ^ 2 = v := ⟨_, rfl⟩
  rw [hX] at h
  have hml : m * l ≤ X := by
    calc m * l ≤ (m + 1) * (l + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (m + 1) ^ 1 * (l + 1) ^ 1 * (b + 1) ^ 0 := by ring
      _ ≤ (m + 1) ^ 5 * (l + 1) ^ 4 * (b + 1) ^ 2 := by gcongr <;> omega
      _ = X := hX
  have hl : l + 1 ≤ X := by
    calc l + 1 = (m + 1) ^ 0 * (l + 1) ^ 1 * (b + 1) ^ 0 := by ring
      _ ≤ (m + 1) ^ 5 * (l + 1) ^ 4 * (b + 1) ^ 2 := by gcongr <;> omega
      _ = X := hX
  unfold BasisListW.alloc GatherW.alloc
  rw [hX]
  omega

namespace WongStepW

set_option maxHeartbeats 1000000 in
/-- **Closed form of `time`** on lists of at most `m d` vectors:
`time p m n d l K ≤ 26400 (p+1)⁴ (m+n+1)⁹ (d+1)¹⁷ (K+1)² + 50100000 (p+1) (m+n+1)⁵ (d+1)⁵ (K+1)³`. -/
theorem time_le_of_le {p m n d l K : ℕ} (hl : l ≤ m * d) :
    time p m n d l K ≤ 26400 * ((p + 1) ^ 4 * (m + n + 1) ^ 9 * (d + 1) ^ 17 * (K + 1) ^ 2) +
      50100000 * ((p + 1) * (m + n + 1) ^ 5 * (d + 1) ^ 5 * (K + 1) ^ 3) := by
  have h₁ := PreKerW.time_le (m * d) (n * d) l K
  have h₂ := MapMulW.time_le m n d (p * (d * d)) (l + n * d) K
  have h₃ := iqs_basisListW_time_le_wide (m * d) (p * (d * d) * (l + n * d)) K
  have f₁ : l + 1 ≤ (m + n + 1) * (d + 1) := by have := iqs_mnd_succ_le m n d; omega
  have f₂ : n * d + 1 ≤ (m + n + 1) * (d + 1) := by have := iqs_mnd_succ_le m n d; omega
  have f₃ : m * d + 1 ≤ (m + n + 1) * (d + 1) := by have := iqs_mnd_succ_le m n d; omega
  have f₄ : l + n * d + 1 ≤ (m + n + 1) * (d + 1) := by have := iqs_mnd_succ_le m n d; omega
  have f₅ := iqs_pdd_succ_le p d
  have f₆ : p * (d * d) * (l + n * d) + 1 ≤ (p + 1) * (d + 1) ^ 2 * ((m + n + 1) * (d + 1)) :=
    (iqs_mul_succ_le _ _).trans (Nat.mul_le_mul f₅ f₄)
  obtain ⟨P, hP⟩ : ∃ v, p + 1 = v := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ v, m + n + 1 = v := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ v, d + 1 = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, K + 1 = v := ⟨_, rfl⟩
  rw [hM, hD] at f₁ f₂ f₃ f₄
  rw [hP, hD] at f₅
  rw [hP, hD, hM] at f₆
  rw [hQ] at h₁ h₂ h₃
  have hP1 : 1 ≤ P := by omega
  have hM1 : 1 ≤ M := by omega
  have hD1 : 1 ≤ D := by omega
  have hQ1 : 1 ≤ Q := by omega
  have hm1 : m + 1 ≤ M := by omega
  have hn1 : n + 1 ≤ M := by omega
  rw [hD] at h₂
  obtain ⟨X, hX⟩ : ∃ v, P ^ 4 * M ^ 9 * D ^ 17 * Q ^ 2 = v := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ v, P * M ^ 5 * D ^ 5 * Q ^ 3 = v := ⟨_, rfl⟩
  have hZ1 : 1 ≤ Z := by rw [← hZ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have b₁ : 50000100 * (l + 1) * (n * d + 1) ^ 4 * Q ^ 3 ≤ 50000100 * Z := by
    calc 50000100 * (l + 1) * (n * d + 1) ^ 4 * Q ^ 3 ≤ 50000100 * (M * D) * (M * D) ^ 4 * Q ^ 3 := by gcongr
      _ = 50000100 * (P ^ 0 * M ^ 5 * D ^ 5 * Q ^ 3) := by ring
      _ ≤ 50000100 * (P ^ 1 * M ^ 5 * D ^ 5 * Q ^ 3) := by gcongr; omega
      _ = 50000100 * Z := by rw [← hZ]; ring
  have b₂ : 40140 * (p * (d * d) + 1) * (l + n * d + 1) * (m + 1) * (n + 1) ^ 3 * D * Q ^ 3 ≤ 40140 * Z := by
    calc 40140 * (p * (d * d) + 1) * (l + n * d + 1) * (m + 1) * (n + 1) ^ 3 * D * Q ^ 3 ≤
          40140 * (P * D ^ 2) * (M * D) * M * M ^ 3 * D * Q ^ 3 := by gcongr
      _ = 40140 * (P ^ 1 * M ^ 5 * D ^ 4 * Q ^ 3) := by ring
      _ ≤ 40140 * (P ^ 1 * M ^ 5 * D ^ 5 * Q ^ 3) := by gcongr; omega
      _ = 40140 * Z := by rw [← hZ]; ring
  have b₃ : 26400 * ((m * d + 1) ^ 5 * (p * (d * d) * (l + n * d) + 1) ^ 4 * Q ^ 2) ≤ 26400 * X := by
    calc 26400 * ((m * d + 1) ^ 5 * (p * (d * d) * (l + n * d) + 1) ^ 4 * Q ^ 2) ≤
          26400 * ((M * D) ^ 5 * (P * D ^ 2 * (M * D)) ^ 4 * Q ^ 2) := by gcongr
      _ = 26400 * X := by rw [← hX]; ring
  have b₄ : p * (d * d) + 1 ≤ Z := by
    calc p * (d * d) + 1 ≤ P * D ^ 2 := f₅
      _ = P ^ 1 * M ^ 0 * D ^ 2 * Q ^ 0 := by ring
      _ ≤ P ^ 1 * M ^ 5 * D ^ 5 * Q ^ 3 := by gcongr <;> omega
      _ = Z := by rw [← hZ]; ring
  rw [hP, hM, hD, hQ, hX, show P * M ^ 5 * D ^ 5 * Q ^ 3 = Z from hZ]
  unfold time
  omega

set_option maxHeartbeats 1000000 in
/-- **Closed form of `alloc`** on lists of at most `m d` vectors:
`alloc p m n d l K ≤ 212100 (p+1)⁴ (m+n+1)⁹ (d+1)¹⁷ (K+1)²`. -/
theorem alloc_le_of_le {p m n d l K : ℕ} (hl : l ≤ m * d) :
    alloc p m n d l K ≤ 212100 * ((p + 1) ^ 4 * (m + n + 1) ^ 9 * (d + 1) ^ 17 * (K + 1) ^ 2) := by
  have h₁ := PreKerW.alloc_le (m * d) (n * d) l K
  have h₂ := MapMulW.alloc_le m n d (p * (d * d)) (l + n * d) K
  have h₃ := iqs_basisListW_alloc_le_wide (m * d) (p * (d * d) * (l + n * d)) K
  have f₁ : l + 1 ≤ (m + n + 1) * (d + 1) := by have := iqs_mnd_succ_le m n d; omega
  have f₂ : n * d + 1 ≤ (m + n + 1) * (d + 1) := by have := iqs_mnd_succ_le m n d; omega
  have f₃ : m * d + 1 ≤ (m + n + 1) * (d + 1) := by have := iqs_mnd_succ_le m n d; omega
  have f₄ : l + n * d + 1 ≤ (m + n + 1) * (d + 1) := by have := iqs_mnd_succ_le m n d; omega
  have f₅ := iqs_pdd_succ_le p d
  have f₆ : p * (d * d) * (l + n * d) + 1 ≤ (p + 1) * (d + 1) ^ 2 * ((m + n + 1) * (d + 1)) :=
    (iqs_mul_succ_le _ _).trans (Nat.mul_le_mul f₅ f₄)
  have f₇ : d * d + 1 ≤ (d + 1) ^ 2 := by nlinarith
  obtain ⟨P, hP⟩ : ∃ v, p + 1 = v := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ v, m + n + 1 = v := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ v, d + 1 = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, K + 1 = v := ⟨_, rfl⟩
  rw [hM, hD] at f₁ f₂ f₃ f₄
  rw [hP, hD] at f₅
  rw [hP, hD, hM] at f₆
  rw [hD] at f₇
  rw [hQ] at h₁ h₂ h₃
  have hP1 : 1 ≤ P := by omega
  have hM1 : 1 ≤ M := by omega
  have hD1 : 1 ≤ D := by omega
  have hQ1 : 1 ≤ Q := by omega
  have hm1 : m + 1 ≤ M := by omega
  have hn1 : n + 1 ≤ M := by omega
  rw [hD] at h₂
  obtain ⟨X, hX⟩ : ∃ v, P ^ 4 * M ^ 9 * D ^ 17 * Q ^ 2 = v := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have b₁ : 210005 * (l + 1) * (n * d + 1) ^ 4 * Q ^ 2 ≤ 210005 * X := by
    calc 210005 * (l + 1) * (n * d + 1) ^ 4 * Q ^ 2 ≤ 210005 * (M * D) * (M * D) ^ 4 * Q ^ 2 := by gcongr
      _ = 210005 * (P ^ 0 * M ^ 5 * D ^ 5 * Q ^ 2) := by ring
      _ ≤ 210005 * (P ^ 4 * M ^ 9 * D ^ 17 * Q ^ 2) := by gcongr <;> omega
      _ = 210005 * X := by rw [hX]
  have b₂ : 1020 * (p * (d * d) + 1) * (l + n * d + 1) * (m + 1) * (n + 1) ^ 3 * D ^ 2 * Q ^ 2 ≤ 1020 * X := by
    calc 1020 * (p * (d * d) + 1) * (l + n * d + 1) * (m + 1) * (n + 1) ^ 3 * D ^ 2 * Q ^ 2 ≤
          1020 * (P * D ^ 2) * (M * D) * M * M ^ 3 * D ^ 2 * Q ^ 2 := by gcongr
      _ = 1020 * (P ^ 1 * M ^ 5 * D ^ 5 * Q ^ 2) := by ring
      _ ≤ 1020 * (P ^ 4 * M ^ 9 * D ^ 17 * Q ^ 2) := by gcongr <;> omega
      _ = 1020 * X := by rw [hX]
  have b₃ : 980 * ((m * d + 1) ^ 5 * (p * (d * d) * (l + n * d) + 1) ^ 4 * Q ^ 2) ≤ 980 * X := by
    calc 980 * ((m * d + 1) ^ 5 * (p * (d * d) * (l + n * d) + 1) ^ 4 * Q ^ 2) ≤
          980 * ((M * D) ^ 5 * (P * D ^ 2 * (M * D)) ^ 4 * Q ^ 2) := by gcongr
      _ = 980 * X := by rw [← hX]; ring
  have b₄ : p * (d * d) + 1 ≤ X := by
    calc p * (d * d) + 1 ≤ P * D ^ 2 := f₅
      _ = P ^ 1 * M ^ 0 * D ^ 2 * Q ^ 0 := by ring
      _ ≤ P ^ 4 * M ^ 9 * D ^ 17 * Q ^ 2 := by gcongr <;> omega
      _ = X := hX
  have b₅ : d * d + 1 ≤ X := by
    calc d * d + 1 ≤ D ^ 2 := f₇
      _ = P ^ 0 * M ^ 0 * D ^ 2 * Q ^ 0 := by ring
      _ ≤ P ^ 4 * M ^ 9 * D ^ 17 * Q ^ 2 := by gcongr <;> omega
      _ = X := hX
  rw [hP, hM, hD, hQ, hX]
  unfold alloc
  omega

end WongStepW

namespace ExitSearchW

set_option maxHeartbeats 1000000 in
/-- **Closed form of `time`**:
`time p m n d K ≤ 52800 (p+1)⁴ (m+n+1)¹⁰ (d+1)¹⁸ (K+1)² + 110600200 (p+1) (m+n+1)⁹ (d+1)⁹ (K+1)³`. -/
theorem time_le (p m n d K : ℕ) :
    time p m n d K ≤ 52800 * ((p + 1) ^ 4 * (m + n + 1) ^ 10 * (d + 1) ^ 18 * (K + 1) ^ 2) +
      110600200 * ((p + 1) * (m + n + 1) ^ 9 * (d + 1) ^ 9 * (K + 1) ^ 3) := by
  have h₁ := SpanInRangeW.time_le (m * d) (n * d) (m * d) K
  have h₂ := WongStepW.time_le_of_le (p := p) (n := n) (K := K) (le_refl (m * d))
  have f₁ : m * d + 1 ≤ (m + n + 1) * (d + 1) := by have := iqs_mnd_succ_le m n d; omega
  have f₂ : n * d + 1 ≤ (m + n + 1) * (d + 1) := by have := iqs_mnd_succ_le m n d; omega
  obtain ⟨P, hP⟩ : ∃ v, p + 1 = v := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ v, m + n + 1 = v := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ v, d + 1 = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, K + 1 = v := ⟨_, rfl⟩
  rw [hM, hD] at f₁ f₂
  rw [hQ] at h₁
  rw [hP, hM, hD, hQ] at h₂
  have hP1 : 1 ≤ P := by omega
  have hM1 : 1 ≤ M := by omega
  have hD1 : 1 ≤ D := by omega
  have hQ1 : 1 ≤ Q := by omega
  obtain ⟨Y₁, hY₁⟩ : ∃ v, P ^ 4 * M ^ 9 * D ^ 17 * Q ^ 2 = v := ⟨_, rfl⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ v, P * M ^ 8 * D ^ 8 * Q ^ 3 = v := ⟨_, rfl⟩
  have hY₂1 : 1 ≤ Y₂ := by rw [← hY₂]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have b₁ : 5200019 * (m * d + 1) * (m * d + 1) * (n * d + 1) ^ 6 * Q ^ 3 ≤ 5200019 * Y₂ := by
    calc 5200019 * (m * d + 1) * (m * d + 1) * (n * d + 1) ^ 6 * Q ^ 3 ≤
          5200019 * (M * D) * (M * D) * (M * D) ^ 6 * Q ^ 3 := by gcongr
      _ = 5200019 * (P ^ 0 * M ^ 8 * D ^ 8 * Q ^ 3) := by ring
      _ ≤ 5200019 * (P ^ 1 * M ^ 8 * D ^ 8 * Q ^ 3) := by gcongr; omega
      _ = 5200019 * Y₂ := by rw [← hY₂]; ring
  have b₂ : 50100000 * (P * M ^ 5 * D ^ 5 * Q ^ 3) ≤ 50100000 * Y₂ := by
    calc 50100000 * (P * M ^ 5 * D ^ 5 * Q ^ 3) ≤ 50100000 * (P * M ^ 8 * D ^ 8 * Q ^ 3) := by
          gcongr <;> omega
      _ = 50100000 * Y₂ := by rw [hY₂]
  rw [hY₁] at h₂
  have hr : roundTime p m n d K + 2 ≤ 26400 * Y₁ + 55300061 * Y₂ := by unfold roundTime; omega
  have hmd2 : m * d + 2 ≤ 2 * (M * D) := by
    have : 1 ≤ M * D := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hprod : (m * d + 2) * (roundTime p m n d K + 2) ≤ 2 * (M * D) * (26400 * Y₁ + 55300061 * Y₂) :=
    Nat.mul_le_mul hmd2 hr
  have e₁ : 52800 * (P ^ 4 * M ^ 10 * D ^ 18 * Q ^ 2) = 52800 * (M * D * Y₁) := by rw [← hY₁]; ring
  have e₂ : 110600200 * (P * M ^ 9 * D ^ 9 * Q ^ 3) = 110600200 * (M * D * Y₂) := by rw [← hY₂]; ring
  have e₃ : 2 * (M * D) * (26400 * Y₁ + 55300061 * Y₂) = 52800 * (M * D * Y₁) + 110600122 * (M * D * Y₂) := by
    ring
  have hMDY : 1 ≤ M * D * Y₂ := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold time
  rw [hP, hM, hD, hQ, e₁, e₂]
  omega

set_option maxHeartbeats 1000000 in
/-- **Closed form of `alloc`**: `alloc p m n d K ≤ 476700 (p+1)⁴ (m+n+1)¹⁰ (d+1)¹⁸ (K+1)²`. -/
theorem alloc_le (p m n d K : ℕ) :
    alloc p m n d K ≤ 476700 * ((p + 1) ^ 4 * (m + n + 1) ^ 10 * (d + 1) ^ 18 * (K + 1) ^ 2) := by
  have h₁ := SpanInRangeW.alloc_le (m * d) (n * d) (m * d) K
  have h₂ := WongStepW.alloc_le_of_le (p := p) (n := n) (K := K) (le_refl (m * d))
  have f₁ : m * d + 1 ≤ (m + n + 1) * (d + 1) := by have := iqs_mnd_succ_le m n d; omega
  have f₂ : n * d + 1 ≤ (m + n + 1) * (d + 1) := by have := iqs_mnd_succ_le m n d; omega
  obtain ⟨P, hP⟩ : ∃ v, p + 1 = v := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ v, m + n + 1 = v := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ v, d + 1 = v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, K + 1 = v := ⟨_, rfl⟩
  rw [hM, hD] at f₁ f₂
  rw [hQ] at h₁
  rw [hP, hM, hD, hQ] at h₂
  have hP1 : 1 ≤ P := by omega
  have hM1 : 1 ≤ M := by omega
  have hD1 : 1 ≤ D := by omega
  have hQ1 : 1 ≤ Q := by omega
  obtain ⟨Z, hZ⟩ : ∃ v, P ^ 4 * M ^ 9 * D ^ 17 * Q ^ 2 = v := ⟨_, rfl⟩
  have hZ1 : 1 ≤ Z := by rw [← hZ]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have b₁ : 26200 * (m * d) * (m * d + 1) * (n * d + 1) ^ 5 * Q ^ 2 ≤ 26200 * Z := by
    calc 26200 * (m * d) * (m * d + 1) * (n * d + 1) ^ 5 * Q ^ 2 ≤
          26200 * (M * D) * (M * D) * (M * D) ^ 5 * Q ^ 2 := by gcongr <;> omega
      _ = 26200 * (P ^ 0 * M ^ 7 * D ^ 7 * Q ^ 2) := by ring
      _ ≤ 26200 * (P ^ 4 * M ^ 9 * D ^ 17 * Q ^ 2) := by gcongr <;> omega
      _ = 26200 * Z := by rw [hZ]
  rw [hZ] at h₂
  have hr : roundAlloc p m n d K ≤ 238302 * Z := by unfold roundAlloc; omega
  have hmd2 : m * d + 2 ≤ 2 * (M * D) := by
    have : 1 ≤ M * D := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hprod : (m * d + 2) * roundAlloc p m n d K ≤ 2 * (M * D) * (238302 * Z) := Nat.mul_le_mul hmd2 hr
  have e : 476700 * (P ^ 4 * M ^ 10 * D ^ 18 * Q ^ 2) = 476700 * (M * D * Z) := by rw [← hZ]; ring
  have hMDZ : 1 ≤ M * D * Z := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e₂ : 2 * (M * D) * (238302 * Z) = 476604 * (M * D * Z) := by ring
  unfold alloc
  rw [hP, hM, hD, hQ, e]
  omega

end ExitSearchW

end ShortestVectorLIP.WordRAM.IqsW
