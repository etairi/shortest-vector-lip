import ShortestVectorLIP.WordRAM.IQS.Specs
import ShortestVectorLIP.WordRAM.Linear.IsotypicKer
import ShortestVectorLIP.WordRAM.CostMono2.Linear

/-!
# [IQS18] on the word RAM, VI: sizes for the rank tests

The grid test (`GridTest.lean`) implements the contract `TestSpec mode` of the rank tests of [IQS17] Algorithm 1 by a
loop over the grid that calls the evaluation (`EvSpec mode`) and the rank of a rational table (`IsoRankW`, the Bareiss
finder's `clearDenoms` and `bareissElimCols` over all columns). This module provides the Level-F sizes it needs. It
proves no numbered lemma of the paper.

* `gtBits d r l`: the bit size passed to the evaluation; the grid coordinates, the values of the codes (at most `r`) and,
  for line 8, the coefficients are at most `2 ^ gtBits d r l` (`iqsGridSide_le_gtBits`, `le_two_pow_gtBits`).
* `gtExp p d h l`: the height of the entries of the tested matrices: **`ratHeightLE_iqsEvMat`** (both lines; from Track
  B's `isFracLE_iqsEv1`, `isFracLE_iqsEv2` and `isFracLE_blockRegRep`, for an arbitrary rank threshold, unlike
  `ratHeightLE_of_mem_roundUpRankCalls` which is specific to the grids of `roundUpRank`).
* `rk_eq_ratRank`: the rank of the Bareiss finder is `ratRank` of its table, the value computed by `IsoRankW`.
* `isoRankCost m n b`: instructions plus cells of `IsoRankW`; its closed form `isoRankCost_le`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open ShortestVectorLIP.WordRAM ShortestVectorLIP.ShrunkSubspace Cslib.LinearAlgebra

/-! ### Bit sizes of the grid test -/

/-- The bit size passed to the evaluation by the grid test of rank threshold `r`: `l` plus the bit length of
`2 d r + 1 + r`, which bounds the grid side, the coordinates of the grid points and the values of the codes. -/
def gtBits (d r l : ℕ) : ℕ := l + Nat.size (r * (2 * d) + 1 + r)

/-- The height of the entries of the tested matrices: `7 d² + 12 d + 2 l d + l + 2 h + size p + 1`. -/
def gtExp (p d h l : ℕ) : ℕ := 7 * d ^ 2 + 12 * d + 2 * l * d + l + 2 * h + Nat.size p + 1

/-- `gtBits` is monotone. -/
theorem gtBits_mono {d d' r r' l l' : ℕ} (hd : d ≤ d') (hr : r ≤ r') (hl : l ≤ l') : gtBits d r l ≤ gtBits d' r' l' := by
  unfold gtBits
  have : Nat.size (r * (2 * d) + 1 + r) ≤ Nat.size (r' * (2 * d') + 1 + r') :=
    Nat.size_le_size (by have := Nat.mul_le_mul hr (Nat.mul_le_mul_left 2 hd); omega)
  omega

/-- `gtExp` is monotone. -/
theorem gtExp_mono {p p' d d' h h' l l' : ℕ} (hp : p ≤ p') (hd : d ≤ d') (hh : h ≤ h') (hl : l ≤ l') :
    gtExp p d h l ≤ gtExp p' d' h' l' := by
  unfold gtExp
  have h1 : d ^ 2 ≤ d' ^ 2 := Nat.pow_le_pow_left hd 2
  have h2 : l * d ≤ l' * d' := Nat.mul_le_mul hl hd
  have h3 : Nat.size p ≤ Nat.size p' := Nat.size_le_size hp
  nlinarith

/-- `l ≤ gtBits d r l`. -/
theorem le_gtBits (d r l : ℕ) : l ≤ gtBits d r l := by unfold gtBits; omega

/-- The grid side and the rank threshold are below `2 ^ gtBits d r l`. -/
theorem le_two_pow_gtBits (mode : Bool) (d r l : ℕ) :
    iqsGridSide mode d r ≤ 2 ^ gtBits d r l ∧ r + 1 ≤ 2 ^ gtBits d r l := by
  have h1 : r * (2 * d) + 1 + r < 2 ^ Nat.size (r * (2 * d) + 1 + r) := Nat.lt_size_self _
  have h2 : 2 ^ Nat.size (r * (2 * d) + 1 + r) ≤ 2 ^ gtBits d r l :=
    Nat.pow_le_pow_right (by norm_num) (by unfold gtBits; omega)
  have h3 : iqsGridSide mode d r ≤ r * (2 * d) + 1 := by
    cases mode with
    | false => exact le_refl _
    | true =>
      show r * d + 1 ≤ r * (2 * d) + 1
      have := Nat.mul_le_mul_left r (show d ≤ 2 * d by omega)
      omega
  omega

/-- The coordinates `(t mod N, t / N)` of an index `t < N²` of the grid are below `N`. -/
theorem iqsGrid_coords_lt {N t : ℕ} (ht : t < N * N) : t % N < N ∧ t / N < N := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.zero_mul] at ht; omega
    · exact h
  exact ⟨Nat.mod_lt _ hN, (Nat.div_lt_iff_lt_mul hN).2 ht⟩

/-! ### The height of the tested matrices -/

section Height

/-- The numerator bound of line 5 is at most `2 ^ gtExp`. -/
theorem iqsEv1Bound_le_gtExp {p d h l eY NY NB : ℕ} (hNY : NY ≤ 2 ^ h) (heY : eY ≤ 2 ^ h) (hNB : NB ≤ 2 ^ h) :
    cycMulFactor d * (iqsEv1Bound p d (2 ^ l) eY NY (2 ^ l) NB * cycZetaBound d) ≤ 2 ^ gtExp p d h l := by
  have hK := cycMulFactor_le d
  have hZ := cycZetaBound_le d
  have hp : p ≤ 2 ^ Nat.size p := (Nat.lt_size_self p).le
  have hd : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have hdd : d * d ≤ 2 ^ (2 * d) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul hd hd
  have hgd : (2 ^ l) ^ d = 2 ^ (l * d) := by rw [← pow_mul]
  have hsum : NY * cycZetaBound d + 2 ^ l * eY ≤ 2 ^ (h + (d ^ 2 + d) + l + 1) := by
    have e1 : NY * cycZetaBound d ≤ 2 ^ (h + (d ^ 2 + d)) := by rw [pow_add]; exact Nat.mul_le_mul hNY hZ
    have e2 : 2 ^ l * eY ≤ 2 ^ (l + h) := by rw [pow_add]; exact Nat.mul_le_mul_left _ heY
    have e3 : 2 ^ (h + (d ^ 2 + d)) ≤ 2 ^ (h + (d ^ 2 + d) + l) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e4 : 2 ^ (l + h) ≤ 2 ^ (h + (d ^ 2 + d) + l) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega
  unfold iqsEv1Bound iqsVal1Bound
  rw [hgd]
  calc cycMulFactor d * (p * (d * d) * (cycMulFactor d * (d * 2 ^ (l * d) * (NY * cycZetaBound d + 2 ^ l * eY) *
        (NB * (2 ^ (l * d) * cycZetaBound d)))) * cycZetaBound d)
      ≤ 2 ^ (2 * d ^ 2 + 3 * d) * (2 ^ Nat.size p * 2 ^ (2 * d) * (2 ^ (2 * d ^ 2 + 3 * d) * (2 ^ d *
        2 ^ (l * d) * 2 ^ (h + (d ^ 2 + d) + l + 1) * (2 ^ h * (2 ^ (l * d) * 2 ^ (d ^ 2 + d))))) *
        2 ^ (d ^ 2 + d)) := by gcongr
    _ = 2 ^ gtExp p d h l := by
      simp only [← pow_add]
      congr 1
      unfold gtExp
      ring

/-- The numerator bound of line 8 is at most `2 ^ gtExp`. -/
theorem iqsEv2Bound_le_gtExp {p d h l NB : ℕ} (hNB : NB ≤ 2 ^ h) :
    cycMulFactor d * (iqsEv2Bound p d (2 ^ l) (2 ^ l) (2 ^ l) NB * cycZetaBound d) ≤ 2 ^ gtExp p d h l := by
  have hK := cycMulFactor_le d
  have hZ := cycZetaBound_le d
  have hp : p ≤ 2 ^ Nat.size p := (Nat.lt_size_self p).le
  have hd : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have hdd : d * d ≤ 2 ^ (2 * d) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul hd hd
  have hgd : (2 ^ l) ^ d = 2 ^ (l * d) := by rw [← pow_mul]
  have hsum : d * d * (2 ^ l * (2 ^ (l * d) * cycZetaBound d)) + 2 ^ l ≤
      2 ^ (2 * d + l + l * d + (d ^ 2 + d) + 1) := by
    have e1 : d * d * (2 ^ l * (2 ^ (l * d) * cycZetaBound d)) ≤ 2 ^ (2 * d + l + l * d + (d ^ 2 + d)) := by
      rw [pow_add, pow_add, pow_add]
      calc d * d * (2 ^ l * (2 ^ (l * d) * cycZetaBound d)) ≤ 2 ^ (2 * d) * (2 ^ l * (2 ^ (l * d) * 2 ^ (d ^ 2 + d))) :=
            by gcongr
        _ = 2 ^ (2 * d) * 2 ^ l * 2 ^ (l * d) * 2 ^ (d ^ 2 + d) := by ring
    have e2 : 2 ^ l ≤ 2 ^ (2 * d + l + l * d + (d ^ 2 + d)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega
  unfold iqsEv2Bound
  rw [hgd]
  calc cycMulFactor d * (p * (d * d) * (NB * (d * d * (2 ^ l * (2 ^ (l * d) * cycZetaBound d)) + 2 ^ l)) *
        cycZetaBound d)
      ≤ 2 ^ (2 * d ^ 2 + 3 * d) * (2 ^ Nat.size p * 2 ^ (2 * d) * (2 ^ h *
        2 ^ (2 * d + l + l * d + (d ^ 2 + d) + 1)) * 2 ^ (d ^ 2 + d)) := by gcongr
    _ ≤ 2 ^ gtExp p d h l := by
      simp only [← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      unfold gtExp
      nlinarith [Nat.zero_le (l * d), Nat.zero_le h, Nat.zero_le d]

/-- `2 h ≤ gtExp p d h l`: the common denominators of the tested matrices are below `2 ^ gtExp`. -/
theorem two_mul_le_gtExp (p d h l : ℕ) : 2 * h ≤ gtExp p d h l := by unfold gtExp; omega

/-- **The heights of the matrices tested by the rank tests**: for `d > 0`, a family `B` and (line 5) coefficients `Y` of
common-denominator size `h`, or (line 8) coefficients `Y` that are natural numbers at most `2 ^ l`, codes with values at
most `2 ^ l` and a grid point with coordinates at most `2 ^ l`, every entry of `iqsEvMat mode B d Y c a b` has height at
most `2 ^ gtExp p d h l`. -/
theorem ratHeightLE_iqsEvMat (mode : Bool) {p m n d h l : ℕ} (hd : 0 < d) {B : Fin p → Matrix (Fin m) (Fin n) ℚ}
    {Y : Fin p → Matrix (Fin d) (Fin d) ℚ} {c : Fin (p * (d * d)) → IqsCode (p * (d * d))} {a b : ℕ}
    (hB : IqsFracBound B h) (hY : IqsCoeffBound mode Y h l) (hc : IqsCodesOK (2 ^ l + 1) c) (ha : a ≤ 2 ^ l)
    (hb : b ≤ 2 ^ l) (u : (Fin m × Fin d) × Fin d.totient) (v : (Fin n × Fin d) × Fin d.totient) :
    RatHeightLE (gtExp p d h l) (iqsEvMat mode B d Y c a b u v) := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨eB, NB, heB, heB', hNB, hBf⟩ := hB
  have hg : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hc' : ∀ j s, c j = .inr s → ∃ t : ℕ, t ≤ 2 ^ l ∧ s = t := by
    intro j s hs
    rcases hc j with h | ⟨k, hk, e⟩
    · rw [h] at hs; cases hs
    · rw [e] at hs
      exact ⟨k, by omega, (Sum.inr.inj hs).symm⟩
  have hpt : ∀ i, ∃ k : ℕ, k ≤ 2 ^ l ∧ iqsPt d a b i = cycOfRat (k : ℚ) := by
    intro i
    fin_cases i
    · exact ⟨a, ha, rfl⟩
    · exact ⟨b, hb, rfl⟩
  have hE : 2 ^ h ≤ 2 ^ gtExp p d h l := Nat.pow_le_pow_right (by norm_num) (by unfold gtExp; omega)
  cases mode with
  | false =>
    obtain ⟨eY, NY, heY, heY', hNY, hYf⟩ := hY
    have h1 := isFracLE_blockRegRep (fun x y t => isFracLE_iqsEv1 B Y hBf hYf hg hc' hpt x y t) u v
    refine h1.ratHeightLE (Nat.mul_pos heY heB) (iqsEv1Bound_le_gtExp hNY heY' hNB) ?_
    calc eY * eB ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul heY' heB'
      _ = 2 ^ (2 * h) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ gtExp p d h l := Nat.pow_le_pow_right (by norm_num) (two_mul_le_gtExp p d h l)
  | true =>
    have hv : ∀ i q, ∃ t : ℕ, t ≤ 2 ^ l ∧ iqsFamCoeff Y i q = t := fun i q => hY i q.1 q.2
    have h1 := isFracLE_blockRegRep (fun x y t => isFracLE_iqsEv2 B (iqsFamCoeff Y) hBf hv hg hc' hpt x y t) u v
    exact h1.ratHeightLE heB (iqsEv2Bound_le_gtExp hNB) (heB'.trans hE)

end Height

/-! ### The rank of the Bareiss finder -/

/-- **The rank of the Bareiss finder is `ratRank` of its table** (the number of pivots of the elimination of the cleared
table), the value computed by `IsoRankW`. -/
theorem rk_eq_ratRank {α β : Type} [Fintype α] [Fintype β] [FinEnum α] [FinEnum β] (M : Matrix α β ℚ) :
    MaxMinorFinder.bareiss.rk M = ratRank (MaxMinorFinder.bareissTable M) :=
  MaxMinorFinder.bareissMinor_size M

/-! ### The cost of `IsoRankW` -/

/-- Instructions plus cells of `IsoRankW` on an `m × n` table with heights at most `2 ^ b`. -/
def isoRankCost (m n b : ℕ) : ℕ := IsoRankW.time m n b + IsoRankW.alloc m n b

/-- `isoRankCost` is monotone. -/
theorem isoRankCost_mono {m m' n n' b b' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (hb : b ≤ b') :
    isoRankCost m n b ≤ isoRankCost m' n' b' := by
  unfold isoRankCost
  have h1 := IsoRankW.time_mono hm hn hb
  have h2 := IsoRankW.alloc_mono hm hn hb
  omega

/-- The bit-length parameter of the elimination is at most `7 (n + 1)² (b + 1) - 1`. -/
theorem elimK_succ_le (m n b : ℕ) : IsoKer.elimK m n b + 1 ≤ 7 * (n + 1) ^ 2 * (b + 1) := by
  have h1 := log_bareissEntryBound_add_one_le m n b
  have h2 : IsoKer.elimK m n b = Nat.log 2 (bareissEntryBound m n b) + 1 := rfl
  have h3 : bareissBits m n b ≤ (n + 1) * (n + (n + 1) * b + 3) + 2 := by
    unfold bareissBits
    have hmin : min m n ≤ n := min_le_right m n
    have := Nat.mul_le_mul (show min m n + 1 ≤ n + 1 by omega)
      (show min m n + (n + 1) * b + 3 ≤ n + (n + 1) * b + 3 by omega)
    omega
  have h4 : (n + 1) * (n + (n + 1) * b + 3) + 2 + 1 ≤ 7 * (n + 1) ^ 2 * (b + 1) := by nlinarith
  omega

/-- **The closed form of `IsoRankW`**: instructions plus cells at most `2 ^ 17 (m + 1)(n + 1)⁶ (b + 1)²`. -/
theorem isoRankCost_le (m n b : ℕ) : isoRankCost m n b ≤ 2 ^ 17 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 := by
  have hK := elimK_succ_le m n b
  set K := IsoKer.elimK m n b with hKdef
  set M := m + 1 with hM
  set N := n + 1 with hN
  set C := b + 1 with hC
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ N := by omega
  have hC1 : 1 ≤ C := by omega
  have hL : ClearDenomsW.size n b + 2 ≤ 3 * N * C := by
    unfold ClearDenomsW.size
    nlinarith
  have hK2 : (K + 1) ^ 2 ≤ 49 * N ^ 4 * C ^ 2 := by
    calc (K + 1) ^ 2 ≤ (7 * N ^ 2 * C) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 49 * N ^ 4 * C ^ 2 := by ring
  have hL2 : (ClearDenomsW.size n b + 1) ^ 2 ≤ 9 * N ^ 2 * C ^ 2 := by
    calc (ClearDenomsW.size n b + 1) ^ 2 ≤ (3 * N * C) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 9 * N ^ 2 * C ^ 2 := by ring
  have hL3 : (ClearDenomsW.size n b + 2) ^ 2 ≤ 9 * N ^ 2 * C ^ 2 := by
    calc (ClearDenomsW.size n b + 2) ^ 2 ≤ (3 * N * C) ^ 2 := Nat.pow_le_pow_left hL 2
      _ = 9 * N ^ 2 * C ^ 2 := by ring
  have hmM : m ≤ M := by omega
  have hnN : n ≤ N := by omega
  set Z := M * (N ^ 3 * C ^ 2) with hZ
  set Y := M * (N ^ 6 * C ^ 2) with hY
  have hZ1 : M ≤ Z := Nat.le_mul_of_pos_right _ (by positivity)
  have hZY : Z ≤ Y := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN1 (by norm_num)))
  -- the four costs
  have t1 : ClearDenomsW.time m n b ≤ 2100 * Z := by
    unfold ClearDenomsW.time ClearDenomsW.prodTime ClearDenomsW.entryTime
    have e : 40 * (ClearDenomsW.size n b + 1) ^ 2 + 160 * (ClearDenomsW.size n b + 1) ^ 2 + 4 ≤
        2000 * N ^ 2 * C ^ 2 + 4 := by nlinarith
    calc m * (n * (40 * (ClearDenomsW.size n b + 1) ^ 2 + 160 * (ClearDenomsW.size n b + 1) ^ 2 + 4) + 17) + 16
        ≤ M * (N * (2000 * N ^ 2 * C ^ 2 + 4) + 17) + 16 := by gcongr
      _ = 2000 * Z + 4 * (M * N) + 17 * M + 16 := by rw [hZ]; ring
      _ ≤ 2100 * Z := by
        have h1 : M * N ≤ Z := by
          rw [hZ]
          refine Nat.mul_le_mul_left _ ?_
          calc N = N * 1 := (Nat.mul_one N).symm
            _ ≤ N ^ 3 * C ^ 2 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) N) (Nat.one_le_pow _ _ hC1)
        omega
  have a1 : ClearDenomsW.alloc m n b ≤ 100 * Z := by
    unfold ClearDenomsW.alloc ClearDenomsW.rowAlloc ClearDenomsW.prodAlloc ClearDenomsW.entryAlloc
    have e : 2 * ClearDenomsW.size n b + 1 + 3 * (ClearDenomsW.size n b + 2) ^ 2 ≤ 40 * N ^ 2 * C ^ 2 := by
      nlinarith
    calc m * n + 2 + m * (n * (2 * ClearDenomsW.size n b + 1 + 3 * (ClearDenomsW.size n b + 2) ^ 2) + 2)
        ≤ M * N + 2 + M * (N * (40 * N ^ 2 * C ^ 2) + 2) := by gcongr
      _ = 40 * Z + M * N + 2 * M + 2 := by rw [hZ]; ring
      _ ≤ 100 * Z := by
        have h1 : M * N ≤ Z := by
          rw [hZ]
          refine Nat.mul_le_mul_left _ ?_
          calc N = N * 1 := (Nat.mul_one N).symm
            _ ≤ N ^ 3 * C ^ 2 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) N) (Nat.one_le_pow _ _ hC1)
        omega
  have t2 : BareissElimColsW.time m n n K ≤ 40000 * Y := by
    unfold BareissElimColsW.time BareissStepW.time BareissEntry.time
    have e : 700 * (K + 1) ^ 2 + 22 ≤ 34300 * N ^ 4 * C ^ 2 + 22 := by nlinarith
    calc n * (m * n * (700 * (K + 1) ^ 2 + 22) + 50 * m + 100 + 10) + 4 * m + 40
        ≤ N * (M * N * (34300 * N ^ 4 * C ^ 2 + 22) + 50 * M + 100 + 10) + 4 * M + 40 := by gcongr
      _ = 34300 * Y + 22 * (M * N ^ 2) + 50 * (M * N) + 110 * N + 4 * M + 40 := by rw [hY]; ring
      _ ≤ 40000 * Y := by
        have hMN2 : M * N ^ 2 ≤ Y := Nat.mul_le_mul_left _ (calc N ^ 2 = N ^ 2 * 1 := (Nat.mul_one _).symm
          _ ≤ N ^ 6 * C ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_right hN1 (by norm_num)) (Nat.one_le_pow _ _ hC1))
        have hMN : M * N ≤ M * N ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) N)
        have hN' : N ≤ M * N := Nat.le_mul_of_pos_left _ (by omega)
        omega
  have a2 : BareissElimColsW.alloc m n n K ≤ 1500 * Y := by
    unfold BareissElimColsW.alloc BareissStepW.alloc BareissEntry.alloc
    have e : 25 * (K + 1) ^ 2 + 1 ≤ 1225 * N ^ 4 * C ^ 2 + 1 := by nlinarith
    calc n * (m * n * (25 * (K + 1) ^ 2 + 1) + 3 * m + 10) + m + 9
        ≤ N * (M * N * (1225 * N ^ 4 * C ^ 2 + 1) + 3 * M + 10) + M + 9 := by gcongr
      _ = 1225 * Y + M * N ^ 2 + 3 * (M * N) + 10 * N + M + 9 := by rw [hY]; ring
      _ ≤ 1500 * Y := by
        have hMN2 : M * N ^ 2 ≤ Y := Nat.mul_le_mul_left _ (calc N ^ 2 = N ^ 2 * 1 := (Nat.mul_one _).symm
          _ ≤ N ^ 6 * C ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_right hN1 (by norm_num)) (Nat.one_le_pow _ _ hC1))
        have hMN : M * N ≤ M * N ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) N)
        have hN' : N ≤ M * N := Nat.le_mul_of_pos_left _ (by omega)
        omega
  have hfin : 2 ^ 17 * (m + 1) * (n + 1) ^ 6 * (b + 1) ^ 2 = 131072 * Y := by rw [hY]; ring
  unfold isoRankCost IsoRankW.time IsoRankW.alloc IsoElimW.time IsoElimW.alloc
  rw [← hKdef, hfin]
  omega

end ShortestVectorLIP.WordRAM.IqsW
