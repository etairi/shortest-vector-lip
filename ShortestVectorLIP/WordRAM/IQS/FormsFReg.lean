import ShortestVectorLIP.WordRAM.IQS.Layout
import ShortestVectorLIP.ShrunkSubspace.IQS.RoundUpBounds

/-!
# [IQS18] on the word RAM, II: the regularity lemma in the form of the programs

The word-RAM implementation of the shrunk-subspace oracle `Algorithm.iqsShrunkSubspaceOracle` computes the Level-F
functions of `ShrunkSubspace/IQS/` exactly, but not literally: the Level-F functions are written for proofs. This
module restates the functions of the constructive regularity lemma ([IQS17] Algorithm 1, `roundUpRank`; [IQS18]
Lemma 4.1, `iqsRegularize`) in the form the programs execute, and proves that the outputs coincide. No Level-F
definition is changed. It proves no numbered lemma of the paper.

* **The two rank tests of `RoundUpRank`** as one function: `iqsTestAt mode` is `iqsTest1` (line 5, `mode = false`) or
  `iqsTest2` (line 8, `mode = true`) with the Bareiss finder, on coefficients stored as a family of matrices
  (`iqsFamCoeff`, `iqsCoeffFam`). `iqsTestAt_eq_any`: the test is a loop over the indices `t < N²` of the grid, the
  point of index `t` being `(t mod N, t / N)` (`iqsPt`), that stops at the first point where the rank of the rational
  matrix `iqsEvMat mode B d Y c a b` (the block regular representation of the specialized matrix, the matrix passed
  to the finder) is at least `r φ(d)`; `N = iqsGridSide mode d r`.
* **Data reduction as a loop** (`dataReduce_eq_drLoop`, `dataReduceStep_range_map`): the outer loop over the
  coordinates `0, …, q − 1` (`drLoop`), the inner loop over the candidates `g 0, g 1, …, g (N − 1)` with an early exit
  (`drScan`), for the candidate lists `(List.range N).map g` of all three uses (`iqsRatCodes`, the natural numbers of
  `reduceCoeffs`).
* **Codes** (`IqsCodesOK`): on the trace of data reduction from `Sum.inl` with the candidates `iqsRatCodes q N` every
  entry of a code vector is `inl j` at position `j` or `inr k` with a natural number `k < N`
  (`iqsCodesOK_of_mem_dataReduceTrace`, `iqsCodesOK_dataReduce`), so a code vector is an array of words.
* **`RoundUpRank` in the form of the program** (`roundUpRank_eq_forms`): line 5 as data reduction with the test
  `iqsTestAt false`, the coefficients carried to line 8 as the family `iqsCodeFam` of the values of the codes, and
  line 8 as data reduction with the test `iqsTestAt true`.
-/

namespace ShortestVectorLIP.WordRAM.IqsW

open ShortestVectorLIP.ShrunkSubspace

/-! ### The rank tests of `RoundUpRank` -/

section Tests

/-- The point `(a, b)` of a grid of `ℚ(ζ_d)²`: `(Y, X) = (a, b)` for natural numbers `a`, `b`. -/
def iqsPt (d a b : ℕ) : Fin 2 → CycVec d := ![cycOfRat (a : ℚ), cycOfRat (b : ℚ)]

/-- The coefficients of line 8 as a family of matrices: `v i (j, k)` is the entry `(j, k)` of the matrix `i`. -/
def iqsCoeffFam {p d : ℕ} (v : Fin p → Fin d × Fin d → ℚ) : Fin p → Matrix (Fin d) (Fin d) ℚ :=
  fun i => Matrix.of fun j k => v i (j, k)

/-- A family of matrices as coefficients of line 8. -/
def iqsFamCoeff {p d : ℕ} (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) : Fin p → Fin d × Fin d → ℚ :=
  fun i q => Y i q.1 q.2

/-- Reading a family of coefficients back. -/
@[simp] theorem iqsFamCoeff_iqsCoeffFam {p d : ℕ} (v : Fin p → Fin d × Fin d → ℚ) :
    iqsFamCoeff (iqsCoeffFam v) = v := rfl

/-- The matrix of the code vector `c` at the grid point `(a, b)`: line 5 (`mode = false`, `Y` the input coefficients,
`iqsEv1`) or line 8 (`mode = true`, `Y` the coefficients from line 5, `iqsEv2`). -/
def iqsEvAt (mode : Bool) {m n : Type} {p : ℕ} (B : Fin p → Matrix m n ℚ) (d : ℕ)
    (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) (a b : ℕ) :
    Matrix (m × Fin d) (n × Fin d) (CycVec d) :=
  if mode then iqsEv2 B d (iqsFamCoeff Y) c (iqsPt d a b) else iqsEv1 B d Y c (iqsPt d a b)

/-- **The rational matrix passed to the finder** by the rank test at the grid point `(a, b)`: the block regular
representation of `iqsEvAt mode B d Y c a b` ([IQS17] §4.4.1). -/
def iqsEvMat (mode : Bool) {m n : Type} {p : ℕ} (B : Fin p → Matrix m n ℚ) (d : ℕ)
    (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) (a b : ℕ) :
    Matrix ((m × Fin d) × Fin d.totient) ((n × Fin d) × Fin d.totient) ℚ :=
  blockRegRep (iqsEvAt mode B d Y c a b)

/-- The side `N` of the grid `{0, …, N − 1}²` of a rank test: `2 d r + 1` for line 5, `d r + 1` for line 8. -/
def iqsGridSide (mode : Bool) (d r : ℕ) : ℕ := if mode then r * d + 1 else r * (2 * d) + 1

/-- **The rank tests of `RoundUpRank`** with the Bareiss finder, on a family `Y` of coefficient matrices: the test of
line 5 (`iqsTest1`, `mode = false`) or of line 8 (`iqsTest2` on `iqsFamCoeff Y`, `mode = true`). -/
def iqsTestAt (mode : Bool) {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] {p : ℕ}
    (B : Fin p → Matrix m n ℚ) (d r : ℕ) (Y : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) : Bool :=
  if mode then iqsTest2 MaxMinorFinder.bareiss B d r (iqsFamCoeff Y) c else iqsTest1 MaxMinorFinder.bareiss B d r Y c

variable {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] {p : ℕ}

/-- `iqsTestAt false` is the test of line 5. -/
theorem iqsTestAt_false (B : Fin p → Matrix m n ℚ) (d r : ℕ) (Y : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    iqsTestAt false B d r Y = iqsTest1 MaxMinorFinder.bareiss B d r Y := rfl

/-- `iqsTestAt true` is the test of line 8. -/
theorem iqsTestAt_true (B : Fin p → Matrix m n ℚ) (d r : ℕ) (v : Fin p → Fin d × Fin d → ℚ) :
    iqsTestAt true B d r (iqsCoeffFam v) = iqsTest2 MaxMinorFinder.bareiss B d r v := rfl

/-- The points of the grid `iqsGrid d N` in dimension `2` are the points `(a, b)`, `a, b < N`. -/
theorem mem_gridPoints_iqsGrid_two {d N : ℕ} {pt : Fin 2 → CycVec d} :
    pt ∈ gridPoints (iqsGrid d N) 2 ↔ ∃ a < N, ∃ b < N, pt = iqsPt d a b := by
  rw [mem_gridPoints]
  constructor
  · intro h
    obtain ⟨a, ha, ea⟩ := List.mem_map.1 (h 0)
    obtain ⟨b, hb, eb⟩ := List.mem_map.1 (h 1)
    refine ⟨a, List.mem_range.1 ha, b, List.mem_range.1 hb, ?_⟩
    funext i
    fin_cases i
    · exact ea.symm
    · exact eb.symm
  · rintro ⟨a, ha, b, hb, rfl⟩ i
    fin_cases i
    · exact List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩
    · exact List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩

/-- **The grid test as a loop over the indices of the grid**: `gridTest` on `{0, …, N − 1}²` is the disjunction over
`t < N²` of the test at the point `(t mod N, t / N)`. -/
theorem gridTest_iqsGrid_eq_any {β : Type*} {d N : ℕ} (ev : (Fin 2 → CycVec d) → β) (tst : β → Bool) :
    gridTest ev tst (iqsGrid d N) = (List.range (N * N)).any fun t => tst (ev (iqsPt d (t % N) (t / N))) := by
  rw [Bool.eq_iff_iff, gridTest, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨pt, hpt, ht⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_gridPoints_iqsGrid_two.1 hpt
    have hN : 0 < N := by omega
    have e1 : (a + b * N) % N = a := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    have e2 : (a + b * N) / N = b := by rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt ha, zero_add]
    refine ⟨a + b * N, List.mem_range.2 ?_, by rw [e1, e2]; exact ht⟩
    calc a + b * N < N + b * N := Nat.add_lt_add_right ha _
      _ = (b + 1) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right _ hb
  · rintro ⟨t, ht, htst⟩
    have ht' := List.mem_range.1 ht
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h, Nat.zero_mul] at ht'
        exact absurd ht' (Nat.not_lt_zero _)
      · exact h
    exact ⟨iqsPt d (t % N) (t / N), mem_gridPoints_iqsGrid_two.2
      ⟨_, Nat.mod_lt _ hN, _, (Nat.div_lt_iff_lt_mul hN).2 ht', rfl⟩, htst⟩

/-- The rank test reads the rank of the block regular representation (the tabulations `iqsTab` are identities). -/
theorem iqsRankTest_eq {d : ℕ} {m' n' : Type} [Fintype m'] [Fintype n'] [FinEnum m'] [FinEnum n']
    (F : MaxMinorFinder ℚ) (s : ℕ) (b : Matrix m' n' (CycVec d)) :
    iqsRankTest F s b = decide (s * d.totient ≤ F.rk (blockRegRep b)) := by
  rw [iqsRankTest, iqsTab_eq, iqsTab_eq]

/-- **The rank tests of `RoundUpRank` as loops over the grid**: the test holds iff for some index `t < N²` of the grid
(`N = iqsGridSide mode d r`) the rational matrix `iqsEvMat mode B d Y c (t mod N) (t / N)` has rank at least
`r φ(d)` (the rank of the Bareiss finder). -/
theorem iqsTestAt_eq_any (mode : Bool) (B : Fin p → Matrix m n ℚ) (d r : ℕ) (Y : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) :
    iqsTestAt mode B d r Y c = (List.range (iqsGridSide mode d r * iqsGridSide mode d r)).any fun t =>
      decide (r * d.totient ≤ MaxMinorFinder.bareiss.rk
        (iqsEvMat mode B d Y c (t % iqsGridSide mode d r) (t / iqsGridSide mode d r))) := by
  cases mode with
  | false =>
    simp only [iqsTestAt, iqsTest1, iqsGridSide, Bool.false_eq_true, ite_false, iqsEvMat, iqsEvAt,
      gridTest_iqsGrid_eq_any, iqsRankTest_eq]
  | true =>
    simp only [iqsTestAt, iqsTest2, iqsGridSide, ite_true, iqsEvMat, iqsEvAt, gridTest_iqsGrid_eq_any,
      iqsRankTest_eq]

end Tests

/-! ### Data reduction as a loop -/

section DataReduction

variable {α : Type*} {q : ℕ}

/-- The inner loop of data reduction at the coordinate `i`: try the candidates `g k, g (k + 1), …` (`f` of them) in
this order; the first that passes the test replaces the coordinate `i` of `c`; if none does, `c` is returned. -/
def drScan (test : (Fin q → α) → Bool) (g : ℕ → α) (c : Fin q → α) (i : Fin q) : ℕ → ℕ → (Fin q → α)
  | 0, _ => c
  | f + 1, k => if test (Function.update c i (g k)) then Function.update c i (g k) else drScan test g c i f (k + 1)

/-- One step of data reduction on the candidates `g k, …, g (k + f − 1)` is the inner loop. -/
theorem dataReduceStep_range'_map (test : (Fin q → α) → Bool) (g : ℕ → α) (c : Fin q → α) (i : Fin q) :
    ∀ f k : ℕ, dataReduceStep test ((List.range' k f).map g) c i = drScan test g c i f k
  | 0, k => by
    simp only [List.range'_zero, List.map_nil, dataReduceStep, List.find?_nil, drScan]
  | f + 1, k => by
    rw [List.range'_succ, List.map_cons, drScan, ← dataReduceStep_range'_map test g c i f (k + 1)]
    unfold dataReduceStep
    rw [List.find?_cons]
    cases test (Function.update c i (g k)) <;> rfl

/-- **One step of data reduction on the candidates `g 0, …, g (N − 1)`** is the inner loop `drScan`. -/
theorem dataReduceStep_range_map (test : (Fin q → α) → Bool) (g : ℕ → α) (c : Fin q → α) (i : Fin q) (N : ℕ) :
    dataReduceStep test ((List.range N).map g) c i = drScan test g c i N 0 := by
  rw [List.range_eq_range']
  exact dataReduceStep_range'_map test g c i N 0

/-- The outer loop of data reduction: the coordinates `j, j + 1, …` (`f` of them, those below `q`) in this order. -/
def drLoop (test : (Fin q → α) → Bool) (S : List α) : ℕ → ℕ → (Fin q → α) → (Fin q → α)
  | 0, _, c => c
  | f + 1, j, c => if h : j < q then drLoop test S f (j + 1) (dataReduceStep test S c ⟨j, h⟩) else c

/-- The fold of data reduction over the coordinates from `j` on is the outer loop. -/
theorem foldl_drop_finRange_eq_drLoop (test : (Fin q → α) → Bool) (S : List α) :
    ∀ (f j : ℕ) (c : Fin q → α), j + f = q →
      ((List.finRange q).drop j).foldl (dataReduceStep test S) c = drLoop test S f j c
  | 0, j, c, h => by
    rw [Nat.add_zero] at h
    subst h
    rw [show (List.finRange j).drop j = [] by
      rw [List.drop_eq_nil_iff, List.length_finRange]]
    rfl
  | f + 1, j, c, h => by
    have hj : j < q := by omega
    have hl : j < (List.finRange q).length := by rw [List.length_finRange]; exact hj
    rw [List.drop_eq_getElem_cons hl, List.foldl_cons, drLoop, dite_eq_left hj,
      foldl_drop_finRange_eq_drLoop test S f (j + 1) _ (by omega)]
    congr 2
    exact Fin.ext (by simp)

/-- **Data reduction is the outer loop over the coordinates `0, …, q − 1`.** -/
theorem dataReduce_eq_drLoop (test : (Fin q → α) → Bool) (S : List α) (a : Fin q → α) :
    dataReduce test S a = drLoop test S q 0 a := by
  rw [dataReduce, ← foldl_drop_finRange_eq_drLoop test S q 0 a (Nat.zero_add q), List.drop_zero]

end DataReduction

/-! ### Codes -/

section Codes

variable {q : ℕ}

/-- **The code vectors of data reduction** from `Sum.inl` with the candidates `iqsRatCodes q N`: every entry is
`inl j` at position `j`, or `inr k` for a natural number `k < N` (so a code vector is an array of words). -/
def IqsCodesOK (N : ℕ) (c : Fin q → IqsCode q) : Prop :=
  ∀ j, c j = .inl j ∨ ∃ k : ℕ, k < N ∧ c j = .inr (k : ℚ)

/-- The start `Sum.inl` of data reduction. -/
theorem iqsCodesOK_inl (N : ℕ) : IqsCodesOK N (Sum.inl : Fin q → IqsCode q) := fun _ => Or.inl rfl

/-- Setting an entry to a candidate keeps a code vector valid. -/
theorem IqsCodesOK.update {N : ℕ} {c : Fin q → IqsCode q} (h : IqsCodesOK N c) {k : ℕ} (hk : k < N) (i : Fin q) :
    IqsCodesOK N (Function.update c i (.inr (k : ℚ))) := by
  intro j
  rcases eq_or_ne j i with rfl | hji
  · rw [Function.update_self]
    exact Or.inr ⟨k, hk, rfl⟩
  · rw [Function.update_of_ne hji]
    exact h j

/-- A larger bound keeps a code vector valid. -/
theorem IqsCodesOK.mono {N N' : ℕ} {c : Fin q → IqsCode q} (h : IqsCodesOK N c) (hN : N ≤ N') : IqsCodesOK N' c := by
  intro j
  rcases h j with h | ⟨k, hk, e⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, by omega, e⟩

/-- The candidates `iqsRatCodes q N` are the codes `inr k`, `k < N`. -/
theorem mem_iqsRatCodes {N : ℕ} {s : IqsCode q} : s ∈ iqsRatCodes q N ↔ ∃ k : ℕ, k < N ∧ s = .inr (k : ℚ) := by
  simp only [iqsRatCodes, List.mem_map, List.mem_range]
  exact ⟨fun ⟨k, hk, e⟩ => ⟨k, hk, e.symm⟩, fun ⟨k, hk, e⟩ => ⟨k, hk, e.symm⟩⟩

/-- **Every vector tested by data reduction** from `Sum.inl` with the candidates `iqsRatCodes q N` is a valid code
vector. -/
theorem iqsCodesOK_of_mem_dataReduceTrace {N : ℕ} {test : (Fin q → IqsCode q) → Bool} {c : Fin q → IqsCode q}
    (hc : c ∈ dataReduceTrace test (iqsRatCodes q N) Sum.inl) : IqsCodesOK N c := by
  intro j
  rcases mem_dataReduceTrace hc j with h | h
  · exact Or.inr (mem_iqsRatCodes.1 h)
  · exact Or.inl h

/-- **The output of data reduction** from `Sum.inl` with the candidates `iqsRatCodes q N` is a valid code vector. -/
theorem iqsCodesOK_dataReduce {N : ℕ} (test : (Fin q → IqsCode q) → Bool) :
    IqsCodesOK N (dataReduce test (iqsRatCodes q N) Sum.inl) := by
  intro j
  rcases roundUp_dataReduce_mem_or_eq test (iqsRatCodes q N) Sum.inl j with h | h
  · exact Or.inr (mem_iqsRatCodes.1 h)
  · exact Or.inl h

/-- The value of a valid code is a natural number below `N` (`0` for an input code). -/
theorem iqsCodeVal_of_iqsCodesOK {N : ℕ} {c : Fin q → IqsCode q} (h : IqsCodesOK N c) (j : Fin q) :
    ∃ k : ℕ, (k < N ∨ k = 0) ∧ iqsCodeVal (c j) = k := by
  rcases h j with e | ⟨k, hk, e⟩
  · exact ⟨0, Or.inr rfl, by rw [e]; rfl⟩
  · exact ⟨k, Or.inl hk, by rw [e]; rfl⟩

/-- The candidates `iqsRatCodes q N` are `(List.range N).map g` for `g k = inr k`. -/
theorem iqsRatCodes_eq_map (q N : ℕ) :
    iqsRatCodes q N = (List.range N).map fun k : ℕ => (.inr (k : ℚ) : IqsCode q) := rfl

end Codes

/-! ### `RoundUpRank` in the form of the program -/

section RoundUpRank

variable {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] {p : ℕ}

/-- The family of the values of a code vector: the matrix `i` has the entry `iqsCodeVal (c (i d² + j d + k))` at
`(j, k)` (`iqsIdx`). -/
def iqsCodeFam {d : ℕ} (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) : Fin p → Matrix (Fin d) (Fin d) ℚ :=
  fun i => Matrix.of fun j k => iqsCodeVal (c ((iqsIdx p d).symm (i, (j, k))))

/-- The coefficients of line 5 carried to line 8 are the family of the values of the codes of line 5. -/
theorem iqsCoeffFam_iqsCoeffs1 (F : MaxMinorFinder ℚ) (B : Fin p → Matrix m n ℚ) (d r₁ : ℕ)
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    iqsCoeffFam (iqsCoeffs1 F B d r₁ X) = iqsCodeFam (iqsRound1 F B d r₁ X) := rfl

/-- **`RoundUpRank` in the form of the program** (for `d ≠ 0`): line 5 is data reduction from `Sum.inl` with the test
`iqsTestAt false` on the candidates `inr 0, …, inr r₁` (`r₁ = (r − 1) d + 1`); the values of its codes form the family
`Y` of line 8; line 8 is data reduction with the test `iqsTestAt true` on `Y` and the candidates `inr 0, …, inr (r d)`;
the output is the family of the values of its codes. -/
theorem roundUpRank_eq_forms (B : Fin p → Matrix m n ℚ) {d : ℕ} (hd : d ≠ 0) (r : ℕ)
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    roundUpRank MaxMinorFinder.bareiss B d r X =
      iqsCodeFam (dataReduce (iqsTestAt true B d (r * d)
        (iqsCodeFam (dataReduce (iqsTestAt false B d ((r - 1) * d + 1) X)
          (iqsRatCodes (p * (d * d)) ((r - 1) * d + 1 + 1)) Sum.inl)))
        (iqsRatCodes (p * (d * d)) (r * d + 1)) Sum.inl) := by
  rw [roundUpRank, dite_eq_right hd]
  rfl

/-- `RoundUpRank` for `d = 0` returns its input. -/
theorem roundUpRank_zero (B : Fin p → Matrix m n ℚ) (r : ℕ) (X : Fin p → Matrix (Fin 0) (Fin 0) ℚ) :
    roundUpRank MaxMinorFinder.bareiss B 0 r X = X := by
  rw [roundUpRank, dite_eq_left rfl]

end RoundUpRank

end ShortestVectorLIP.WordRAM.IqsW
