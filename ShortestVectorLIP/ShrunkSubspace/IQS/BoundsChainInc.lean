import Mathlib
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsChain
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsBaseLoop

/-!
# Bit-length bounds for the increment of the IQS algorithm (stage S3.9b, part 2)

After the Wong phase (`BoundsChain`), the rank-increment step of [IQS18] Thm. 5.1 ([IQS17] Algorithm 2, lines 13–25;
`RankIncrement.incrementFromPath`) forms the matrix `C' = Σ_t C_t ⊗ E_{next(t), t}` of the chosen family members
(`pathPencil`), compares `rk C'` with `d' rk A₀`, and otherwise searches `λ` in a list `S` of scalars with
`rk (A₀ ⊗ I + λ C') > d' rk A₀` (`findLambda`). In the main loop `S = natScalars N = [0, 1, …, N + 1]`. The increment is
then converted to coefficients by `coeffsOf` (`roundCoeffs`). This file bounds every number of these steps for integer
data: no denominators appear before `coeffsOf`.

## Main results

For `A₀` and the family integer with entries at most `β`:

* `pathPencil_apply`, `isIntLE_pathPencil`: every entry of `C'` is an entry of a family member or `0`;
  `isIntLE_kronecker_one`: the same for `A₀ ⊗ I`.
* `exists_eq_natCast_of_mem_natScalars`: the scalars of `natScalars N` are natural numbers at most `N + 1`; with
  `mem_of_findLambda_eq_some`, `λ ≤ N + 1`. Every matrix tested by `findLambda` is `A₀ ⊗ I + c C'` with `c ∈ S`
  (`findLambda_eq_find?` and part 1's `findTested`), an integer matrix with entries at most `(N + 2) β`
  (`isIntLE_pencil`).
* `isIntLE_of_incrementFromPath_eq_increment`, `isIntLE_of_incrementRank_eq_increment`: **the increment `A''` is an
  integer matrix with entries at most `(N + 2) β`**.
* `hasCommonDen_roundCoeffs_of_increment`: hence (part 1's `hasCommonDen_roundCoeffs_of_isIntLE`) the coefficients `X₁`
  of the increment have bounds `2 ^ (c + size (N + 2) + (n D)² + minorExp (p D²) c)` and `2 ^ minorExp (p D²) c` for
  entries at most `2 ^ c`, `D = d (r + 1)`.
* Bareiss data: `bareissBitsLE_of_isIntLE` (an integer matrix with entries at most `γ`: bit length
  `bareissBits |m| |n| (size γ)`), applied to every matrix given to the finder in these steps: `A₀`
  (`bareissBitsLE_A₀`), `C'` (`bareissBitsLE_pathPencil`), the tested pencils (`bareissBitsLE_pencil`) and the
  coefficient matrix of `coeffsOf` (`bareissBitsLE_blowupCoeffMatrix`).
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Cslib.LinearAlgebra
open scoped Kronecker

/-! ### Integer arithmetic -/

section IntArith

/-- `0` is an integer of absolute value at most `β`. -/
theorem isIntLE_zero (β : ℕ) : IsIntLE β 0 := ⟨0, by rw [Int.cast_zero], by rw [abs_zero]; positivity⟩

/-- `1` is an integer of absolute value at most `1`. -/
theorem isIntLE_one : IsIntLE 1 (1 : ℚ) := ⟨1, by rw [Int.cast_one], by simp⟩

/-- Sums of integers: `IsIntLE (β + γ) (x + y)`. -/
theorem IsIntLE.add {β γ : ℕ} {x y : ℚ} (hx : IsIntLE β x) (hy : IsIntLE γ y) : IsIntLE (β + γ) (x + y) := by
  obtain ⟨z, rfl, hz⟩ := hx
  obtain ⟨w, rfl, hw⟩ := hy
  refine ⟨z + w, by push_cast; ring, ?_⟩
  calc |z + w| ≤ |z| + |w| := abs_add_le z w
    _ ≤ (β : ℤ) + γ := add_le_add hz hw
    _ = ((β + γ : ℕ) : ℤ) := by push_cast; ring

/-- Products of integers: `IsIntLE (β γ) (x y)`. -/
theorem IsIntLE.mul {β γ : ℕ} {x y : ℚ} (hx : IsIntLE β x) (hy : IsIntLE γ y) : IsIntLE (β * γ) (x * y) := by
  obtain ⟨z, rfl, hz⟩ := hx
  obtain ⟨w, rfl, hw⟩ := hy
  refine ⟨z * w, by push_cast; ring, ?_⟩
  rw [abs_mul]
  calc |z| * |w| ≤ (β : ℤ) * γ := mul_le_mul hz hw (abs_nonneg _) (by positivity)
    _ = ((β * γ : ℕ) : ℤ) := by push_cast; ring

/-- An integer of absolute value at most `β` is at most `2 ^ size β` in absolute value. -/
theorem IsIntLE.two_pow_size {β : ℕ} {x : ℚ} (hx : IsIntLE β x) : IsIntLE (2 ^ Nat.size β) x :=
  hx.mono (Nat.lt_size_self β).le

/-- An integer matrix with entries at most `X` is row-scaled integral with bounds `X, 1`. -/
theorem isRowScaledInt_of_isIntLE {m n : Type*} {M : Matrix m n ℚ} {X : ℕ} (hM : ∀ i j, IsIntLE X (M i j)) :
    IsRowScaledInt M X 1 :=
  isRowScaledInt_of_int hM

/-- The entries of a matrix unit `E_{ij}` are `0` or `1`. -/
theorem isIntLE_single {d : ℕ} (i j b b' : Fin d) : IsIntLE 1 (Matrix.single i j (1 : ℚ) b b') := by
  rw [Matrix.single_apply]
  split_ifs
  · exact isIntLE_one
  · exact isIntLE_zero 1

/-- The entries of an identity matrix are `0` or `1`. -/
theorem isIntLE_one_apply {d : ℕ} (b b' : Fin d) : IsIntLE 1 ((1 : Matrix (Fin d) (Fin d) ℚ) b b') := by
  rw [Matrix.one_apply]
  split_ifs
  · exact isIntLE_one
  · exact isIntLE_zero 1

/-- The members `Aᵢ ⊗ E_{jk}` of a blow-up family of an integer family with entries at most `β` are integer matrices
with entries at most `β`. -/
theorem isIntLE_blowup {ι m n : Type*} {A : ι → Matrix m n ℚ} {β : ℕ} (hA : ∀ k i j, IsIntLE β (A k i j)) (d : ℕ)
    (x : ι × Fin d × Fin d) (a : m × Fin d) (b : n × Fin d) : IsIntLE β (blowup A d x a b) := by
  have h := (hA x.1 a.1 b.1).mul (isIntLE_single x.2.1 x.2.2 a.2 b.2)
  rw [mul_one] at h
  exact h

/-- The coefficient matrix of `coeffsOf` of an integer family with entries at most `β` is an integer matrix with
entries at most `β`. -/
theorem isIntLE_blowupCoeffMatrix {p m n : ℕ} {B : Fin p → Matrix (Fin m) (Fin n) ℚ} {β : ℕ}
    (hB : ∀ i a a', IsIntLE β (B i a a')) (D : ℕ) (ab : (Fin m × Fin D) × (Fin n × Fin D))
    (x : Fin p × Fin D × Fin D) : IsIntLE β (blowupCoeffMatrix B D ab x) := by
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩⟩ := ab
  rw [blowupCoeffMatrix_apply]
  have h := (hB x.1 a a').mul (isIntLE_single x.2.1 x.2.2 b b')
  rwa [mul_one] at h

end IntArith

/-! ### The pencil `A₀ ⊗ I + λ C'` -/

section Pencil

variable {ι m n : Type}

/-- The entries of `C' = Σ_t C_t ⊗ E_{next(t), t}`: `C'((a, b), (a', b')) = C_{b'}(a, a')` if `next(b') = b`, and
`0` otherwise. -/
theorem pathPencil_apply {K : Type} [Field K] (A : ι → Matrix m n K) (cs : List ι) (d' : ℕ) (a : m) (b : Fin d')
    (a' : n) (b' : Fin d') :
    pathPencil A cs d' (a, b) (a', b') = if nextIdx b' = b then (cs.map A).getD b'.val 0 a a' else 0 := by
  rw [pathPencil, Matrix.sum_apply, Finset.sum_eq_single b']
  · rw [Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases h : nextIdx b' = b
    · simp [h]
    · simp [h]
  · intro t _ ht
    rw [Matrix.kroneckerMap_apply, Matrix.single_apply]
    simp [ht]
  · intro h
    exact absurd (Finset.mem_univ b') h

/-- The matrices `C_t = (cs.map A).getD t 0` of the path are family members or `0`. -/
theorem isIntLE_getD_map {A : ι → Matrix m n ℚ} {β : ℕ} (hA : ∀ k i j, IsIntLE β (A k i j)) (cs : List ι) (t : ℕ)
    (a : m) (a' : n) : IsIntLE β ((cs.map A).getD t 0 a a') := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (cs.map A)[t]? with
  | none =>
    rw [Option.getD_none, Matrix.zero_apply]
    exact isIntLE_zero β
  | some B =>
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    rw [Option.getD_some]
    exact hA i a a'

/-- **The entries of `C'`**: for an integer family with entries at most `β`, `C' = pathPencil A cs d'` is an integer
matrix with entries at most `β`. -/
theorem isIntLE_pathPencil {A : ι → Matrix m n ℚ} {β : ℕ} (hA : ∀ k i j, IsIntLE β (A k i j)) (cs : List ι)
    (d' : ℕ) (x : m × Fin d') (y : n × Fin d') : IsIntLE β (pathPencil A cs d' x y) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  rw [pathPencil_apply]
  split_ifs
  · exact isIntLE_getD_map hA cs _ a a'
  · exact isIntLE_zero β

/-- The entries of `A₀ ⊗ I_{d'}` are entries of `A₀` or `0`. -/
theorem isIntLE_kronecker_one {A₀ : Matrix m n ℚ} {β : ℕ} (hA₀ : ∀ i j, IsIntLE β (A₀ i j)) (d' : ℕ)
    (x : m × Fin d') (y : n × Fin d') : IsIntLE β ((A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ)) x y) := by
  have h := (hA₀ x.1 y.1).mul (isIntLE_one_apply x.2 y.2)
  rw [mul_one] at h
  exact h

/-- **The scalars of the search for `λ`**: every element of `natScalars N` is a natural number at most `N + 1`. -/
theorem exists_eq_natCast_of_mem_natScalars {N : ℕ} {c : ℚ} (hc : c ∈ natScalars N) : ∃ t : ℕ, t ≤ N + 1 ∧ c = t := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  exact ⟨t, Nat.lt_succ_iff.mp (List.mem_range.mp ht), rfl⟩

/-- `findLambda` is a `List.find?`: the scalars `c` on which it evaluates `rk (A + c • C)` are those of
`findTested (fun c => decide (r < rk (A + c • C))) S` (part 1), elements of `S`, at most `|S|` of them. -/
theorem findLambda_eq_find? {K : Type*} [Field K] {m' n' : Type*} (rk : Matrix m' n' K → ℕ) (A C : Matrix m' n' K)
    (r : ℕ) (S : List K) : findLambda rk A C r S = S.find? fun c => decide (r < rk (A + c • C)) := rfl

/-- The scalar `λ` returned by `findLambda` belongs to the search list. -/
theorem mem_of_findLambda_eq_some {K : Type*} [Field K] {m' n' : Type*} {rk : Matrix m' n' K → ℕ}
    {A C : Matrix m' n' K} {r : ℕ} {S : List K} {c : K} (h : findLambda rk A C r S = some c) : c ∈ S :=
  List.mem_of_find?_eq_some h

/-- **The tested pencils**: for `A₀` and the family integer with entries at most `β` and `c ∈ natScalars N`,
`A₀ ⊗ I + c C'` is an integer matrix with entries at most `(N + 2) β`. -/
theorem isIntLE_pencil {A₀ : Matrix m n ℚ} {A : ι → Matrix m n ℚ} {β : ℕ} (hA₀ : ∀ i j, IsIntLE β (A₀ i j))
    (hA : ∀ k i j, IsIntLE β (A k i j)) (cs : List ι) (d' : ℕ) {N : ℕ} {c : ℚ} (hc : c ∈ natScalars N)
    (x : m × Fin d') (y : n × Fin d') :
    IsIntLE ((N + 2) * β) ((A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • pathPencil A cs d') x y) := by
  obtain ⟨t, ht, rfl⟩ := exists_eq_natCast_of_mem_natScalars hc
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine ((isIntLE_kronecker_one hA₀ d' x y).add ((isIntLE_natCast ht).mul
    (isIntLE_pathPencil hA cs d' x y))).mono (le_of_eq (by ring))

variable (F : MaxMinorFinder ℚ) [Fintype m] [Fintype n] [FinEnum m] [FinEnum n]

/-- **The increment of lines 19–25**: for `A₀` and the family integer with entries at most `β`, every output of
`incrementFromPath` with `S = natScalars N` is an integer matrix with entries at most `(N + 2) β` (either `C'` or
`A₀ ⊗ I + λ C'` with `λ ≤ N + 1`). -/
theorem isIntLE_of_incrementFromPath_eq_increment {A₀ : Matrix m n ℚ} {A : ι → Matrix m n ℚ} {β : ℕ}
    (hA₀ : ∀ i j, IsIntLE β (A₀ i j)) (hA : ∀ k i j, IsIntLE β (A k i j)) {cs : List ι} {d' N : ℕ}
    {A'' : Matrix (m × Fin d') (n × Fin d') ℚ} (h : incrementFromPath F A₀ A cs d' (natScalars N) = .increment A'')
    (x : m × Fin d') (y : n × Fin d') : IsIntLE ((N + 2) * β) (A'' x y) := by
  unfold incrementFromPath at h
  split_ifs at h with h1
  · cases h
    exact (isIntLE_pathPencil hA cs d' x y).mono (Nat.le_mul_of_pos_left β (by omega))
  · split at h
    · rename_i c hc
      cases h
      exact isIntLE_pencil hA₀ hA cs d' (mem_of_findLambda_eq_some hc) x y
    · cases h

/-- **The increment of the rank-increment step** ([IQS18] Thm. 5.1 before rounding): for `A₀` and the family integer
with entries at most `β`, if `incrementRank A₀ A d' (natScalars N)` returns `A''`, then `A''` is an integer matrix with
entries at most `(N + 2) β`. -/
theorem isIntLE_of_incrementRank_eq_increment [DecidableEq m] [DecidableEq n] [FinEnum ι] {A₀ : Matrix m n ℚ}
    {A : ι → Matrix m n ℚ} {β : ℕ} (hA₀ : ∀ i j, IsIntLE β (A₀ i j)) (hA : ∀ k i j, IsIntLE β (A k i j))
    {d' N : ℕ} {A'' : Matrix (m × Fin d') (n × Fin d') ℚ}
    (h : incrementRank F A₀ A d' (natScalars N) = .increment A'') (x : m × Fin d') (y : n × Fin d') :
    IsIntLE ((N + 2) * β) (A'' x y) := by
  unfold incrementRank at h
  split at h
  · cases h
  · unfold incrementFromExit at h
    split_ifs at h
    · split at h
      · exact isIntLE_of_incrementFromPath_eq_increment F hA₀ hA h x y
      · cases h

end Pencil

/-! ### The numbers stored by the Bareiss finder in the increment -/

section IncrementBareiss

/-- **The Bareiss finder on an integer matrix** with entries at most `γ`: every number it stores has bit length at most
`bareissBits |m| |n| (size γ)`. -/
theorem bareissBitsLE_of_isIntLE {m n : Type} [FinEnum m] [FinEnum n] (M : Matrix m n ℚ) {γ : ℕ}
    (hM : ∀ i j, IsIntLE γ (M i j)) : BareissBitsLE M (bareissBits (FinEnum.card m) (FinEnum.card n) (Nat.size γ)) :=
  bareissBitsLE_of_ratHeightLE M fun i j => (hM i j).ratHeightLE

/-- The enumeration of `α × Fin d` has `|α| d` elements. -/
theorem finEnum_card_prod_fin (α : Type) [FinEnum α] [Fintype α] (d : ℕ) :
    FinEnum.card (α × Fin d) = Fintype.card α * d := by
  rw [FinEnum.card_eq_fintypeCard, Fintype.card_prod, Fintype.card_fin]

variable {ι m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n]

/-- **The rank test of `A₀`**: for `A₀` integer with entries at most `β`, every number stored by the Bareiss finder on
`A₀` has bit length at most `bareissBits |m| |n| (size β)`. -/
theorem bareissBitsLE_A₀ {A₀ : Matrix m n ℚ} {β : ℕ} (hA₀ : ∀ i j, IsIntLE β (A₀ i j)) :
    BareissBitsLE A₀ (bareissBits (Fintype.card m) (Fintype.card n) (Nat.size β)) := by
  have h := bareissBitsLE_of_isIntLE A₀ hA₀
  rwa [FinEnum.card_eq_fintypeCard, FinEnum.card_eq_fintypeCard] at h

/-- **The rank test of `C'`** (line 21): for the family integer with entries at most `β`, every number stored by the
Bareiss finder on `C'` has bit length at most `bareissBits (|m| d') (|n| d') (size β)`. -/
theorem bareissBitsLE_pathPencil {A : ι → Matrix m n ℚ} {β : ℕ} (hA : ∀ k i j, IsIntLE β (A k i j)) (cs : List ι)
    (d' : ℕ) :
    BareissBitsLE (pathPencil A cs d') (bareissBits (Fintype.card m * d') (Fintype.card n * d') (Nat.size β)) := by
  have h := bareissBitsLE_of_isIntLE _ (isIntLE_pathPencil hA cs d')
  rwa [finEnum_card_prod_fin, finEnum_card_prod_fin] at h

/-- **The rank tests of the search for `λ`** (line 24): for `A₀` and the family integer with entries at most `β`, and
every `c ∈ natScalars N` (in particular every tested scalar), every number stored by the Bareiss finder on
`A₀ ⊗ I + c C'` has bit length at most `bareissBits (|m| d') (|n| d') (size ((N + 2) β))`. -/
theorem bareissBitsLE_pencil {A₀ : Matrix m n ℚ} {A : ι → Matrix m n ℚ} {β : ℕ} (hA₀ : ∀ i j, IsIntLE β (A₀ i j))
    (hA : ∀ k i j, IsIntLE β (A k i j)) (cs : List ι) (d' : ℕ) {N : ℕ} {c : ℚ} (hc : c ∈ natScalars N) :
    BareissBitsLE (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • pathPencil A cs d')
      (bareissBits (Fintype.card m * d') (Fintype.card n * d') (Nat.size ((N + 2) * β))) := by
  have h := bareissBitsLE_of_isIntLE _ (isIntLE_pencil hA₀ hA cs d' hc)
  rwa [finEnum_card_prod_fin, finEnum_card_prod_fin] at h

/-- **The rank test of `coeffsOf`**: for an integer family with entries at most `β`, every number stored by the Bareiss
finder on the coefficient matrix `(Bᵢ ⊗ E_{jk})` of `ℬ^{D}` has bit length at most
`bareissBits (m D (n D)) (p D²) (size β)`. -/
theorem bareissBitsLE_blowupCoeffMatrix {p m' n' : ℕ} {B : Fin p → Matrix (Fin m') (Fin n') ℚ} {β : ℕ}
    (hB : ∀ i a a', IsIntLE β (B i a a')) (D : ℕ) :
    BareissBitsLE (blowupCoeffMatrix B D) (bareissBits (m' * D * (n' * D)) (p * (D * D)) (Nat.size β)) := by
  have h := bareissBitsLE_of_isIntLE _ (isIntLE_blowupCoeffMatrix hB D)
  have e1 : FinEnum.card ((Fin m' × Fin D) × (Fin n' × Fin D)) = m' * D * (n' * D) := by
    rw [FinEnum.card_eq_fintypeCard]
    simp only [Fintype.card_prod, Fintype.card_fin]
  have e2 : FinEnum.card (Fin p × Fin D × Fin D) = p * (D * D) := by
    rw [FinEnum.card_eq_fintypeCard]
    simp only [Fintype.card_prod, Fintype.card_fin]
  rwa [e1, e2] at h

end IncrementBareiss

/-! ### The coefficients of the increment -/

section RoundCoeffs

/-- **The coefficients `X₁` of the increment** (step 2 of a round): for an integer family `B` and an integer matrix
`A₀ = Σᵢ Bᵢ ⊗ Xᵢ` with entries at most `2 ^ c`, if the rank increment on `A₀` in `ℬ^{d}` with `d' = r + 1` and
`S = natScalars N` returns `A''`, the coefficients `roundCoeffs B d r A''` of `A''` in `ℬ^{d(r+1)}` have an integer
numerator vector bounded by `2 ^ (size (N + 2) + c + (n D)² + minorExp (p D²) c)` over a common denominator at most
`2 ^ minorExp (p D²) c`, `D = d (r + 1)`. -/
theorem hasCommonDen_roundCoeffs_of_increment (F : MaxMinorFinder ℚ) {p n : ℕ} (B : Fin p → Matrix (Fin n) (Fin n) ℚ)
    {d r : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ} {c N : ℕ} (hB : ∀ i a a', IsIntLE (2 ^ c) (B i a a'))
    (hA₀ : ∀ x y, IsIntLE (2 ^ c) (blowupMatrix B X x y))
    {A'' : Matrix ((Fin n × Fin d) × Fin (r + 1)) ((Fin n × Fin d) × Fin (r + 1)) ℚ}
    (h : incrementRank F (blowupMatrix B X) (blowup B d) (r + 1) (natScalars N) = .increment A'') :
    HasCommonDen (fun x : Fin p × Fin (d * (r + 1)) × Fin (d * (r + 1)) => roundCoeffs F B d r A'' x.1 x.2.1 x.2.2)
      (2 ^ (Nat.size (N + 2) + c + (n * (d * (r + 1)) * (n * (d * (r + 1))) +
        minorExp (p * (d * (r + 1) * (d * (r + 1)))) c)))
      (2 ^ minorExp (p * (d * (r + 1) * (d * (r + 1)))) c) := by
  refine hasCommonDen_roundCoeffs_of_isIntLE F B d r A'' hB fun x y => ?_
  refine (isIntLE_of_incrementRank_eq_increment F hA₀ (isIntLE_blowup hB d) h x y).mono ?_
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_size_self (N + 2)).le

end RoundCoeffs

end ShortestVectorLIP.ShrunkSubspace
