import Mathlib
import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsBase
import ShortestVectorLIP.ShrunkSubspace.IQS.RankIncrement

/-!
# Bit-length bounds for the Wong chains of the IQS algorithm (stage S3.9b, part 2)

The rank-increment step of [IQS18] Thm. 5.1 ([IQS17] Algorithm 2, lines 1–9; `RankIncrement`) computes spanning lists of
the second Wong sequence `W_k` of `(A₀, 𝒜)` ([IKQS15] proof of Lemma 10): `W_{k+1}` is spanned by the vectors `Aᵢ v`,
where `v` runs over the preimages `pre A₀ w = δ⁻¹ A₀♯ w` of the spanning vectors `w` of `W_k` and over the kernel vectors
of `A₀` (`wongGens`, each list reduced to a basis by `basisList`); the backward selection of line 9 forms the lists
`pathMapGens cs L` in the same way, and lines 7–8 return the certificate list. Every vector is obtained from earlier
ones by a preimage under the fixed matrix `A₀` and a product with a family member, so entrywise height bounds would
multiply at every step. We bound them through common denominators (`HasCommonDen`, `BoundsBase`): a preimage adds
amounts independent of its argument to the exponents of the numerator and denominator bounds
(`MaxMinorFinder.hasCommonDen_pre_pow`), and so does a product with an integer matrix (`hasCommonDen_mulVec_pow`).
Hence **the exponents grow linearly along the chains**.

Throughout, `A₀ : Matrix m n ℚ` and the family `A : ι → Matrix m n ℚ` are integer matrices with entries at most `2 ^ c`
(row-scaled integral with bounds `2 ^ c, 1`), `μ = minorExp |n| c = |n| (|n| + c + 3)` and
`W = wongStepExp |m| |n| c = |m| + |n| + 2 c + μ`.

## Main results

* `hasCommonDen_of_mem_preKer`, `hasCommonDen_wongStep`: the vectors `pre A₀ w` and the kernel vectors have exponents
  `a + |m| + c + μ` and `e + μ` if the vectors `w` have exponents `a` and `e`; one step `Aᵢ v` adds `W` and `μ`.
* `hasCommonDen_of_mem_wongGens`: every vector of `wongGens k` has bounds `2 ^ (k W)` and `2 ^ (k μ)`;
  `hasCommonDen_of_mem_wongSpanList`: the same with `k + 1` for the list `wongSpanList k` whose basis is
  `wongGens (k + 1)` (`wongGens_succ_eq`).
* `hasCommonDen_of_mem_pathMapGens`: `pathMapGens cs L` adds `|cs| W` and `|cs| μ` to the exponents of `L`; the lists
  `pathMapGens cs (wongGens i)` tested by the backward selection have exponents `(i + |cs|) W` and `(i + |cs|) μ`
  (`hasCommonDen_of_mem_pathMapGens_wongGens`); in `backwardSelect ℓ []`, `i + |cs| = ℓ ≤ rk A₀ + 1`.
* `hasCommonDen_of_incrementRank_eq_certificate`: the certificate list has exponents `(|n| + 2) W` and `(|n| + 2) μ`.
* The membership test `inRange A₀ w` forms `A₀♯ w`, `A₀ (A₀♯ w)` and `δ w` (`hasCommonDen_pinv_mulVec_pow`,
  `hasCommonDen_mulVec_pinv_mulVec_pow`, `num_den_delta_smul_le_pow`); `δ` and the entries of `A₀♯` are integers
  bounded by `2 ^ μ` (`num_den_delta_le_int`, `num_den_pinv_le_int`).
* The basis selections run the finder on `colMatrix L` (`basisList`): its entries have height at most
  `2 ^ max a e` (`ratHeightLE_colMatrix`), and `wongSpanList k` has at most `|ι| (|m| + |n|)` vectors
  (`length_wongSpanList_le`). `BareissBitsLE M β` says that every number stored by the Bareiss finder on `M` has bit
  length at most `β` (`bareissBitsLE_of_ratHeightLE`, from part 1's `bareissElimCols_size_le`); for the basis
  selections of the Wong sequence, `bareissBitsLE_colMatrix_wongSpanList`.
* Uniform form for the whole Wong phase of `incrementRank` (`k ≤ rk A₀ + 1 ≤ |n| + 1`): numerator exponent
  `wongPhaseExp |m| |n| c = (|n| + 2) W` and denominator exponent `(|n| + 2) μ` (`hasCommonDen_wongGens_le_phase`,
  `hasCommonDen_pathMapGens_le_phase`, `hasCommonDen_preKer_le_phase`, `hasCommonDen_inRange_le_phase`), polynomial in
  `|m|`, `|n|` and `c`.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Cslib.LinearAlgebra

/-! ### Exponents and products with integer matrices -/

/-- The amount `|m| + |n| + 2 c + minorExp |n| c` by which one step of a Wong chain raises the exponent of the numerator
bound, for integer matrices on `m × n` with entries at most `2 ^ c`. -/
def wongStepExp (m n c : ℕ) : ℕ := m + n + 2 * c + minorExp n c

/-- The step exponent dominates the denominator step `minorExp n c`. -/
theorem minorExp_le_wongStepExp (m n c : ℕ) : minorExp n c ≤ wongStepExp m n c := by
  unfold wongStepExp
  omega

/-- The numerator exponent `(n + 2) · wongStepExp m n c` of every vector formed by the Wong phase of the rank increment
(`k ≤ rk A₀ + 1 ≤ n + 1` steps, plus one for the certificate list and the membership tests). -/
def wongPhaseExp (m n c : ℕ) : ℕ := (n + 2) * wongStepExp m n c

/-- **Products with an integer matrix, power-of-two bounds**: if `M` is an integer matrix with entries at most `2 ^ c`
and `v` has bounds `2 ^ a, 2 ^ e`, then `M v` has bounds `2 ^ (a + |n| + c), 2 ^ e`. -/
theorem hasCommonDen_mulVec_pow {m n : Type*} [Fintype n] {M : Matrix m n ℚ} {c : ℕ}
    (hM : IsRowScaledInt M (2 ^ c) 1) {v : n → ℚ} {a e : ℕ} (hv : HasCommonDen v (2 ^ a) (2 ^ e)) :
    HasCommonDen (M *ᵥ v) (2 ^ (a + Fintype.card n + c)) (2 ^ e) := by
  refine (hasCommonDen_mulVec hM hv).mono ?_ le_rfl
  calc Fintype.card n * (2 ^ c * 2 ^ a) ≤ 2 ^ Fintype.card n * (2 ^ c * 2 ^ a) :=
        Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (a + Fintype.card n + c) := by rw [← pow_add, ← pow_add]; ring_nf

/-! ### The steps of the Wong chains -/

section WongChains

variable (F : MaxMinorFinder ℚ) {ι m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] [DecidableEq m]
  [DecidableEq n] (A₀ : Matrix m n ℚ) (A : ι → Matrix m n ℚ) {c : ℕ}

/-- **Preimages and kernel vectors** (the vectors `v` of a Wong step): if `A₀` is an integer matrix with entries at
most `2 ^ c` and the vectors of `L` have bounds `2 ^ a, 2 ^ e`, every vector of `L.map (pre A₀) ++ kerList A₀` has
bounds `2 ^ (a + |m| + c + μ), 2 ^ (e + μ)`, `μ = minorExp |n| c`. -/
theorem hasCommonDen_of_mem_preKer (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1) {L : List (m → ℚ)} {a e : ℕ}
    (hL : ∀ w ∈ L, HasCommonDen w (2 ^ a) (2 ^ e)) {u : n → ℚ} (hu : u ∈ L.map (F.pre A₀) ++ F.kerList A₀) :
    HasCommonDen u (2 ^ (a + Fintype.card m + c + minorExp (Fintype.card n) c))
      (2 ^ (e + minorExp (Fintype.card n) c)) := by
  have hA₀' : IsRowScaledInt A₀ (2 ^ c) (2 ^ 0) := by rwa [pow_zero]
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact (F.hasCommonDen_pre_pow A₀ hA₀' (hL w hw)).mono (Nat.pow_le_pow_right (by norm_num) (by omega)) le_rfl
  · exact (F.hasCommonDen_of_mem_kerList_pow A₀ hA₀' hu).mono (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_le_pow_right (by norm_num) (by rw [mul_zero]; exact Nat.zero_le _))

/-- **One step of a Wong chain**: if `A₀` and the family are integer matrices with entries at most `2 ^ c` and the
vectors of `L` have bounds `2 ^ a, 2 ^ e`, then for every `u ∈ L.map (pre A₀) ++ kerList A₀` the vector `Aᵢ u` has
bounds `2 ^ (a + W), 2 ^ (e + μ)`, `W = wongStepExp |m| |n| c`, `μ = minorExp |n| c`. -/
theorem hasCommonDen_wongStep (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1) (hA : ∀ i, IsRowScaledInt (A i) (2 ^ c) 1)
    {L : List (m → ℚ)} {a e : ℕ} (hL : ∀ w ∈ L, HasCommonDen w (2 ^ a) (2 ^ e)) (i : ι) {u : n → ℚ}
    (hu : u ∈ L.map (F.pre A₀) ++ F.kerList A₀) :
    HasCommonDen (A i *ᵥ u) (2 ^ (a + wongStepExp (Fintype.card m) (Fintype.card n) c))
      (2 ^ (e + minorExp (Fintype.card n) c)) := by
  refine (hasCommonDen_mulVec_pow (hA i) (hasCommonDen_of_mem_preKer F A₀ hA₀ hL hu)).mono
    (Nat.pow_le_pow_right (by norm_num) ?_) le_rfl
  unfold wongStepExp
  omega

variable [FinEnum ι]

/-- The spanning list of `W_{k+1}` before its reduction to a basis ([IQS17] Algorithm 2, line 5):
`wongGens (k + 1) = basisList (wongSpanList k)`. -/
def wongSpanList (k : ℕ) : List (m → ℚ) :=
  (FinEnum.toList ι).flatMap fun i => ((wongGens F A₀ A k).map (F.pre A₀) ++ F.kerList A₀).map fun v => A i *ᵥ v

/-- `wongGens (k + 1)` is the basis selected from `wongSpanList k`. -/
theorem wongGens_succ_eq (k : ℕ) : wongGens F A₀ A (k + 1) = F.basisList (wongSpanList F A₀ A k) := rfl

/-- **The Wong sequence** (stage S3.9b): if `A₀` and the family are integer matrices with entries at most `2 ^ c`, every
vector of `wongGens k` (a basis of `W_k`) has an integer numerator vector bounded by `2 ^ (k W)` over a common
denominator at most `2 ^ (k μ)`, `W = wongStepExp |m| |n| c`, `μ = minorExp |n| c`: the exponents are linear in `k`. -/
theorem hasCommonDen_of_mem_wongGens (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1) (hA : ∀ i, IsRowScaledInt (A i) (2 ^ c) 1) :
    ∀ (k : ℕ) {v : m → ℚ}, v ∈ wongGens F A₀ A k →
      HasCommonDen v (2 ^ (k * wongStepExp (Fintype.card m) (Fintype.card n) c))
        (2 ^ (k * minorExp (Fintype.card n) c))
  | 0, v, hv => by
    rw [wongGens] at hv
    exact absurd hv List.not_mem_nil
  | k + 1, v, hv => by
    rw [wongGens_succ_eq] at hv
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp (F.mem_of_mem_basisList hv)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
    have h := hasCommonDen_wongStep F A₀ A hA₀ hA (fun w hw => hasCommonDen_of_mem_wongGens hA₀ hA k hw) i hu
    rwa [add_one_mul, add_one_mul]

/-- The vectors of `wongSpanList k`, whose basis is `wongGens (k + 1)`, have bounds `2 ^ ((k + 1) W)` and
`2 ^ ((k + 1) μ)`. -/
theorem hasCommonDen_of_mem_wongSpanList (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1)
    (hA : ∀ i, IsRowScaledInt (A i) (2 ^ c) 1) (k : ℕ) {v : m → ℚ} (hv : v ∈ wongSpanList F A₀ A k) :
    HasCommonDen v (2 ^ ((k + 1) * wongStepExp (Fintype.card m) (Fintype.card n) c))
      (2 ^ ((k + 1) * minorExp (Fintype.card n) c)) := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
  have h := hasCommonDen_wongStep F A₀ A hA₀ hA (fun w hw => hasCommonDen_of_mem_wongGens F A₀ A hA₀ hA k hw) i hu
  rwa [add_one_mul, add_one_mul]

/-- The intermediate vectors of the step from `wongGens k` to `wongSpanList k` (preimages of the vectors of
`wongGens k` and kernel vectors of `A₀`) have bounds `2 ^ (k W + |m| + c + μ)` and `2 ^ ((k + 1) μ)`. -/
theorem hasCommonDen_of_mem_preKer_wongGens (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1)
    (hA : ∀ i, IsRowScaledInt (A i) (2 ^ c) 1) (k : ℕ) {u : n → ℚ}
    (hu : u ∈ (wongGens F A₀ A k).map (F.pre A₀) ++ F.kerList A₀) :
    HasCommonDen u (2 ^ (k * wongStepExp (Fintype.card m) (Fintype.card n) c + Fintype.card m + c +
      minorExp (Fintype.card n) c)) (2 ^ ((k + 1) * minorExp (Fintype.card n) c)) := by
  have h := hasCommonDen_of_mem_preKer F A₀ hA₀ (fun w hw => hasCommonDen_of_mem_wongGens F A₀ A hA₀ hA k hw) hu
  rwa [add_one_mul]

omit [Fintype n] [FinEnum m] [FinEnum n] [DecidableEq m] [DecidableEq n] in
/-- The length of `FinEnum.toList`. -/
theorem length_finEnum_toList (α : Type) [FinEnum α] : (FinEnum.toList α).length = FinEnum.card α := by
  rw [FinEnum.toList, List.length_map, List.length_finRange]

omit [FinEnum ι] in
/-- `kerList A₀` has `|n|` vectors. -/
theorem length_kerList : (F.kerList A₀).length = FinEnum.card n := by
  rw [MaxMinorFinder.kerList, List.length_map, length_finEnum_toList]

/-- `wongGens k` has at most `|m|` vectors (a basis of a subspace of `ℚ^m`). -/
theorem length_wongGens_le (k : ℕ) : (wongGens F A₀ A k).length ≤ Fintype.card m := by
  cases k with
  | zero => simp [wongGens]
  | succ k =>
    rw [wongGens_succ_eq]
    exact F.length_basisList_le _

/-- `wongSpanList k` has at most `|ι| (|m| + |n|)` vectors: these are the columns of the matrix on which the basis
selection runs the finder. -/
theorem length_wongSpanList_le (k : ℕ) :
    (wongSpanList F A₀ A k).length ≤ FinEnum.card ι * (Fintype.card m + FinEnum.card n) := by
  rw [wongSpanList, List.length_flatMap]
  have h : ∀ x ∈ (FinEnum.toList ι).map fun i =>
      (((wongGens F A₀ A k).map (F.pre A₀) ++ F.kerList A₀).map fun v => A i *ᵥ v).length,
      x ≤ Fintype.card m + FinEnum.card n := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    rw [List.length_map, List.length_append, List.length_map, length_kerList]
    exact Nat.add_le_add_right (length_wongGens_le F A₀ A k) _
  have h2 := List.sum_le_length_nsmul _ _ h
  rw [List.length_map, length_finEnum_toList, smul_eq_mul] at h2
  exact h2

omit [FinEnum ι] in
/-- **The paths of the backward selection** ([IQS17] Algorithm 2, line 9): if `A₀` and the family are integer matrices
with entries at most `2 ^ c` and the vectors of `L` have bounds `2 ^ a, 2 ^ e`, the vectors of `pathMapGens cs L` have
bounds `2 ^ (a + |cs| W)` and `2 ^ (e + |cs| μ)`. The intermediate lists of `pathMapGens cs L` are the lists
`pathMapGens cs₁ L` for the prefixes `cs₁` of `cs` (`pathMapGens (cs₁ ++ cs₂) L = pathMapGens cs₂ (pathMapGens cs₁ L)`),
so they satisfy the same bounds. -/
theorem hasCommonDen_of_mem_pathMapGens (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1)
    (hA : ∀ i, IsRowScaledInt (A i) (2 ^ c) 1) :
    ∀ (cs : List ι) (L : List (m → ℚ)) {a e : ℕ}, (∀ w ∈ L, HasCommonDen w (2 ^ a) (2 ^ e)) →
      ∀ v ∈ pathMapGens F A₀ A cs L,
        HasCommonDen v (2 ^ (a + cs.length * wongStepExp (Fintype.card m) (Fintype.card n) c))
          (2 ^ (e + cs.length * minorExp (Fintype.card n) c))
  | [], L, a, e, hL, v, hv => by
    rw [pathMapGens] at hv
    simpa only [List.length_nil, zero_mul, add_zero] using hL v hv
  | c' :: cs, L, a, e, hL, v, hv => by
    rw [pathMapGens] at hv
    have hstep : ∀ w ∈ (L.map (F.pre A₀) ++ F.kerList A₀).map fun u => A c' *ᵥ u,
        HasCommonDen w (2 ^ (a + wongStepExp (Fintype.card m) (Fintype.card n) c))
          (2 ^ (e + minorExp (Fintype.card n) c)) := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      exact hasCommonDen_wongStep F A₀ A hA₀ hA hL c' hu
    have h := hasCommonDen_of_mem_pathMapGens hA₀ hA cs _ hstep v hv
    rw [List.length_cons]
    exact h.mono (Nat.pow_le_pow_right (by norm_num) (le_of_eq (by ring)))
      (Nat.pow_le_pow_right (by norm_num) (le_of_eq (by ring)))

omit [FinEnum ι] in
/-- `pathMapGens (cs₁ ++ cs₂) L = pathMapGens cs₂ (pathMapGens cs₁ L)`: the intermediate lists. -/
theorem pathMapGens_append : ∀ (cs₁ cs₂ : List ι) (L : List (m → ℚ)),
    pathMapGens F A₀ A (cs₁ ++ cs₂) L = pathMapGens F A₀ A cs₂ (pathMapGens F A₀ A cs₁ L)
  | [], _, _ => rfl
  | c' :: cs₁, cs₂, L => by
    rw [List.cons_append, pathMapGens, pathMapGens, pathMapGens_append cs₁ cs₂]

omit [FinEnum ι] in
/-- `pathMapGens cs L` has `|L| + |cs| |n|` vectors. -/
theorem length_pathMapGens : ∀ (cs : List ι) (L : List (m → ℚ)),
    (pathMapGens F A₀ A cs L).length = L.length + cs.length * FinEnum.card n
  | [], L => by rw [pathMapGens, List.length_nil, zero_mul, add_zero]
  | c' :: cs, L => by
    rw [pathMapGens, length_pathMapGens cs, List.length_map, List.length_append, List.length_map, length_kerList,
      List.length_cons]
    ring

/-- **The lists tested by the backward selection**: the vectors of `pathMapGens cs (wongGens i)` have bounds
`2 ^ ((i + |cs|) W)` and `2 ^ ((i + |cs|) μ)`. In `backwardSelect ℓ []` every tested list is
`pathMapGens (y :: cs) (wongGens i)` with `i + |y :: cs| = ℓ`, and `ℓ ≤ rk A₀ + 1` (the range of the exit search). -/
theorem hasCommonDen_of_mem_pathMapGens_wongGens (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1)
    (hA : ∀ i, IsRowScaledInt (A i) (2 ^ c) 1) (cs : List ι) (i : ℕ) {v : m → ℚ}
    (hv : v ∈ pathMapGens F A₀ A cs (wongGens F A₀ A i)) :
    HasCommonDen v (2 ^ ((i + cs.length) * wongStepExp (Fintype.card m) (Fintype.card n) c))
      (2 ^ ((i + cs.length) * minorExp (Fintype.card n) c)) := by
  have h := hasCommonDen_of_mem_pathMapGens F A₀ A hA₀ hA cs (wongGens F A₀ A i)
    (fun w hw => hasCommonDen_of_mem_wongGens F A₀ A hA₀ hA i hw) v hv
  rwa [add_mul, add_mul]

/-- **The certificate list** ([IQS17] Algorithm 2, lines 7–8): the vectors of
`(wongGens (rk A₀ + 1)).map (pre A₀) ++ kerList A₀` have bounds `2 ^ ((|n| + 2) W)` and `2 ^ ((|n| + 2) μ)`. -/
theorem hasCommonDen_of_mem_certificateGens (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1)
    (hA : ∀ i, IsRowScaledInt (A i) (2 ^ c) 1) {v : n → ℚ}
    (hv : v ∈ (wongGens F A₀ A (F.rk A₀ + 1)).map (F.pre A₀) ++ F.kerList A₀) :
    HasCommonDen v (2 ^ wongPhaseExp (Fintype.card m) (Fintype.card n) c)
      (2 ^ ((Fintype.card n + 2) * minorExp (Fintype.card n) c)) := by
  have hrk : F.rk A₀ ≤ Fintype.card n := F.size_find_le_card_width A₀
  refine (hasCommonDen_of_mem_preKer_wongGens F A₀ A hA₀ hA _ hv).mono (Nat.pow_le_pow_right (by norm_num) ?_)
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
  have h1 := Nat.mul_le_mul_right (wongStepExp (Fintype.card m) (Fintype.card n) c) (by omega :
    F.rk A₀ + 1 ≤ Fintype.card n + 1)
  unfold wongPhaseExp
  unfold wongStepExp at h1 ⊢
  nlinarith

/-- **The output of the certificate branch** of `incrementRank`: every vector of the returned list has bounds
`2 ^ ((|n| + 2) W)` and `2 ^ ((|n| + 2) μ)`. -/
theorem hasCommonDen_of_incrementRank_eq_certificate (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1)
    (hA : ∀ i, IsRowScaledInt (A i) (2 ^ c) 1) {d' : ℕ} {S : List ℚ} {gens : List (n → ℚ)}
    (h : incrementRank F A₀ A d' S = .certificate gens) {v : n → ℚ} (hv : v ∈ gens) :
    HasCommonDen v (2 ^ wongPhaseExp (Fintype.card m) (Fintype.card n) c)
      (2 ^ ((Fintype.card n + 2) * minorExp (Fintype.card n) c)) := by
  unfold incrementRank at h
  split at h
  · cases h
    exact hasCommonDen_of_mem_certificateGens F A₀ A hA₀ hA hv
  · exact absurd h (incrementFromExit_ne_certificate F A₀ A _ d' S gens)

end WongChains

/-! ### The numbers of the membership test and of the derived operations -/

section MembershipTest

variable (F : MaxMinorFinder ℚ) {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] [DecidableEq m]
  [DecidableEq n] (A₀ : Matrix m n ℚ) {c : ℕ}

omit [DecidableEq m] [DecidableEq n] in
/-- For an integer matrix `A₀` with entries at most `2 ^ c`, `δ` is an integer with `|δ| ≤ 2 ^ μ`. -/
theorem num_den_delta_le_int (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1) :
    (F.delta A₀).num.natAbs ≤ 2 ^ minorExp (Fintype.card n) c ∧ (F.delta A₀).den ≤ 1 := by
  have hA₀' : IsRowScaledInt A₀ (2 ^ c) (2 ^ 0) := by rwa [pow_zero]
  obtain ⟨h1, h2⟩ := F.num_den_delta_le_pow A₀ hA₀'
  rw [mul_zero, pow_zero] at h2
  exact ⟨h1, h2⟩

/-- For an integer matrix `A₀` with entries at most `2 ^ c`, the pseudo-inverse `A₀♯` is an integer matrix with entries
at most `2 ^ μ`. -/
theorem num_den_pinv_le_int (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1) (j : n) (i : m) :
    (F.pinv A₀ j i).num.natAbs ≤ 2 ^ minorExp (Fintype.card n) c ∧ (F.pinv A₀ j i).den ≤ 1 := by
  have hA₀' : IsRowScaledInt A₀ (2 ^ c) (2 ^ 0) := by rwa [pow_zero]
  obtain ⟨h1, h2⟩ := F.num_den_pinv_le_pow A₀ hA₀' j i
  rw [add_zero] at h1
  rw [mul_zero, pow_zero] at h2
  exact ⟨h1, h2⟩

/-- **The vector `A₀♯ w` of the membership test**, power-of-two bounds: for an integer matrix `A₀` with entries at most
`2 ^ c` and `w` with bounds `2 ^ a, 2 ^ e`, `A₀♯ w` has bounds `2 ^ (a + |m| + μ), 2 ^ e`. -/
theorem hasCommonDen_pinv_mulVec_pow (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1) {w : m → ℚ} {a e : ℕ}
    (hw : HasCommonDen w (2 ^ a) (2 ^ e)) :
    HasCommonDen (F.pinv A₀ *ᵥ w) (2 ^ (a + Fintype.card m + minorExp (Fintype.card n) c)) (2 ^ e) := by
  refine (F.hasCommonDen_pinv_mulVec A₀ hA₀ hw).mono ?_ (by rw [one_pow, one_mul])
  have h1 : Fintype.card m ≤ 2 ^ Fintype.card m := Nat.lt_two_pow_self.le
  have h2 := minorPinvBound_le_two_pow (R := Fintype.card n) (X := 2 ^ c) (c := c) (F.size_find_le_card_width A₀)
    le_rfl
  calc Fintype.card m * (minorPinvBound (F.find A₀).size (2 ^ c) * 1 * 2 ^ a)
      ≤ 2 ^ Fintype.card m * (2 ^ minorExp (Fintype.card n) c * 1 * 2 ^ a) := by gcongr
    _ = 2 ^ (a + Fintype.card m + minorExp (Fintype.card n) c) := by
        rw [mul_one, ← pow_add, ← pow_add]
        ring_nf

/-- **The vector `A₀ (A₀♯ w)` of the membership test**: it has bounds `2 ^ (a + |m| + μ + |n| + c), 2 ^ e`. -/
theorem hasCommonDen_mulVec_pinv_mulVec_pow (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1) {w : m → ℚ} {a e : ℕ}
    (hw : HasCommonDen w (2 ^ a) (2 ^ e)) :
    HasCommonDen (A₀ *ᵥ (F.pinv A₀ *ᵥ w))
      (2 ^ (a + Fintype.card m + minorExp (Fintype.card n) c + Fintype.card n + c)) (2 ^ e) :=
  hasCommonDen_mulVec_pow hA₀ (hasCommonDen_pinv_mulVec_pow F A₀ hA₀ hw)

omit [DecidableEq m] [DecidableEq n] in
/-- **The vector `δ w` of the membership test**: its entries have numerators at most `2 ^ (μ + a)` and denominators at
most `2 ^ e`. -/
theorem num_den_delta_smul_le_pow (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1) {w : m → ℚ} {a e : ℕ}
    (hw : HasCommonDen w (2 ^ a) (2 ^ e)) (i : m) :
    ((F.delta A₀ • w) i).num.natAbs ≤ 2 ^ (minorExp (Fintype.card n) c + a) ∧ ((F.delta A₀ • w) i).den ≤ 2 ^ e := by
  obtain ⟨h1, h2⟩ := F.num_den_delta_smul_le A₀ hA₀ hw i
  refine ⟨h1.trans ?_, h2.trans (by rw [one_pow, one_mul])⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (minorDetBound_le_two_pow (F.size_find_le_card_width A₀) le_rfl)

end MembershipTest

/-! ### The basis selections and the numbers stored by the Bareiss finder -/

section BasisSelection

/-- The entries of `colMatrix L` (the matrix whose columns are the vectors of `L`, on which `basisList` runs the
finder) have height at most `2 ^ max a e` if the vectors of `L` have bounds `2 ^ a, 2 ^ e`. -/
theorem ratHeightLE_colMatrix {m : Type} {L : List (m → ℚ)} {a e : ℕ}
    (hL : ∀ v ∈ L, HasCommonDen v (2 ^ a) (2 ^ e)) (i : m) (t : Fin L.length) :
    RatHeightLE (max a e) (MaxMinorFinder.colMatrix L i t) :=
  (hL _ (List.get_mem L t)).ratHeightLE i

/-- **Every number stored by the Bareiss finder on `M` has bit length at most `β`**: the entries and the pivot
determinant of every intermediate state of the elimination (`bareissElimCols` after `k ≤ |n|` columns; the final state
`bareissState M` is `k = |n|`), the entries of the cleared integer table, the row multipliers, and the numerators
`e_pc e_ij − e_ic e_pj` of the exact divisions of every step (bit length at most `2 β + 2`). -/
def BareissBitsLE {m n : Type} [FinEnum m] [FinEnum n] (M : Matrix m n ℚ) (β : ℕ) : Prop :=
  ∀ k ≤ FinEnum.card n,
    (∀ (i : Fin (FinEnum.card m)) (j : Fin (FinEnum.card n)),
      ((bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).table.entry i j).natAbs.size ≤ β) ∧
    (bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).pivotDet.natAbs.size ≤ β ∧
    (∀ (i : Fin (FinEnum.card m)) (j : Fin (FinEnum.card n)),
      ((clearDenoms (MaxMinorFinder.bareissTable M)).toMatrix i j).natAbs.size ≤ β) ∧
    (∀ i : Fin (FinEnum.card m), (rowMultiplier (MaxMinorFinder.bareissTable M) i).size ≤ β) ∧
    ∀ (p i : Fin (FinEnum.card m)) (c j : Fin (FinEnum.card n)),
      ((bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).table.entry p c *
          (bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).table.entry i j -
        (bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).table.entry i c *
          (bareissElimCols (clearDenoms (MaxMinorFinder.bareissTable M)) k).table.entry p j).natAbs.size ≤
        2 * β + 2

variable {m n : Type} [FinEnum m] [FinEnum n]

/-- A bit-length bound for the Bareiss finder can be weakened. -/
theorem BareissBitsLE.mono {M : Matrix m n ℚ} {β β' : ℕ} (h : BareissBitsLE M β) (hβ : β ≤ β') :
    BareissBitsLE M β' := by
  intro k hk
  obtain ⟨h1, h2, h3, h4, h5⟩ := h k hk
  exact ⟨fun i j => (h1 i j).trans hβ, h2.trans hβ, fun i j => (h3 i j).trans hβ, fun i => (h4 i).trans hβ,
    fun p i c j => (h5 p i c j).trans (by omega)⟩

/-- **The Bareiss finder on a matrix with entries of height at most `2 ^ b`** stores only numbers of bit length at most
`bareissBits |m| |n| b` (part 1: `bareissElimCols_size_le`, `bareissElimCols_numerator_size_le`). -/
theorem bareissBitsLE_of_ratHeightLE (M : Matrix m n ℚ) {b : ℕ} (hM : ∀ i j, RatHeightLE b (M i j)) :
    BareissBitsLE M (bareissBits (FinEnum.card m) (FinEnum.card n) b) := fun _ hk =>
  ⟨(bareissElimCols_size_le M hM hk).1, (bareissElimCols_size_le M hM hk).2.1, (bareissElimCols_size_le M hM hk).2.2.1,
    (bareissElimCols_size_le M hM hk).2.2.2, bareissElimCols_numerator_size_le M hM hk⟩

/-- `bareissBits k l b` is monotone in `l` and `b`. -/
theorem bareissBits_mono {k l l' b b' : ℕ} (hl : l ≤ l') (hb : b ≤ b') : bareissBits k l b ≤ bareissBits k l' b' := by
  unfold bareissBits
  have h1 : min k l ≤ min k l' := min_le_min_left k hl
  gcongr

end BasisSelection

section WongBareiss

variable (F : MaxMinorFinder ℚ) {ι m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] [DecidableEq m]
  [DecidableEq n] [FinEnum ι] (A₀ : Matrix m n ℚ) (A : ι → Matrix m n ℚ) {c : ℕ}

/-- **The basis selections of the Wong sequence on the Bareiss finder**: every number stored by the Bareiss finder on
`colMatrix (wongSpanList k)` (computing `wongGens (k + 1)`) has bit length at most
`bareissBits |m| (|ι| (|m| + |n|)) ((k + 1) W)`. -/
theorem bareissBitsLE_colMatrix_wongSpanList (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1)
    (hA : ∀ i, IsRowScaledInt (A i) (2 ^ c) 1) (k : ℕ) :
    BareissBitsLE (MaxMinorFinder.colMatrix (wongSpanList F A₀ A k))
      (bareissBits (FinEnum.card m) (FinEnum.card ι * (Fintype.card m + FinEnum.card n))
        ((k + 1) * wongStepExp (Fintype.card m) (Fintype.card n) c)) := by
  have hL := fun v (hv : v ∈ wongSpanList F A₀ A k) => hasCommonDen_of_mem_wongSpanList F A₀ A hA₀ hA k hv
  refine (bareissBitsLE_of_ratHeightLE _ (ratHeightLE_colMatrix hL)).mono (bareissBits_mono ?_ ?_)
  · rw [FinEnum.card_fin]
    exact length_wongSpanList_le F A₀ A k
  · exact max_le le_rfl (Nat.mul_le_mul_left _ (minorExp_le_wongStepExp _ _ _))

/-! #### Uniform exponents for the Wong phase of `incrementRank` -/

/-- The vectors of `wongGens k` with `k ≤ rk A₀ + 1` (the range of the exit search, of the backward selection and of the
certificate) have bounds `2 ^ wongPhaseExp |m| |n| c` and `2 ^ ((|n| + 2) μ)`. -/
theorem hasCommonDen_wongGens_le_phase (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1)
    (hA : ∀ i, IsRowScaledInt (A i) (2 ^ c) 1) {k : ℕ} (hk : k ≤ F.rk A₀ + 1) {v : m → ℚ}
    (hv : v ∈ wongGens F A₀ A k) :
    HasCommonDen v (2 ^ wongPhaseExp (Fintype.card m) (Fintype.card n) c)
      (2 ^ ((Fintype.card n + 2) * minorExp (Fintype.card n) c)) := by
  have hrk : F.rk A₀ ≤ Fintype.card n := F.size_find_le_card_width A₀
  exact (hasCommonDen_of_mem_wongGens F A₀ A hA₀ hA k hv).mono
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

/-- The vectors of the lists `pathMapGens cs (wongGens i)` with `i + |cs| ≤ rk A₀ + 1` (those tested by the backward
selection, and their intermediate lists) have bounds `2 ^ wongPhaseExp |m| |n| c` and `2 ^ ((|n| + 2) μ)`. -/
theorem hasCommonDen_pathMapGens_le_phase (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1)
    (hA : ∀ i, IsRowScaledInt (A i) (2 ^ c) 1) {cs : List ι} {i : ℕ} (hk : i + cs.length ≤ F.rk A₀ + 1) {v : m → ℚ}
    (hv : v ∈ pathMapGens F A₀ A cs (wongGens F A₀ A i)) :
    HasCommonDen v (2 ^ wongPhaseExp (Fintype.card m) (Fintype.card n) c)
      (2 ^ ((Fintype.card n + 2) * minorExp (Fintype.card n) c)) := by
  have hrk : F.rk A₀ ≤ Fintype.card n := F.size_find_le_card_width A₀
  exact (hasCommonDen_of_mem_pathMapGens_wongGens F A₀ A hA₀ hA cs i hv).mono
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

omit [FinEnum ι] in
/-- **The intermediate vectors of the Wong phase**: if the vectors of `L` have bounds `2 ^ a, 2 ^ e` with
`a ≤ (|n| + 1) W` and `e ≤ (|n| + 1) μ` (by `hasCommonDen_of_mem_wongGens` and
`hasCommonDen_of_mem_pathMapGens_wongGens`, every list of the Wong phase), the preimages of its vectors, the kernel
vectors and their images `Aᵢ v` have bounds `2 ^ wongPhaseExp |m| |n| c` and `2 ^ ((|n| + 2) μ)`. -/
theorem hasCommonDen_preKer_le_phase (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1)
    (hA : ∀ i, IsRowScaledInt (A i) (2 ^ c) 1) {L : List (m → ℚ)} {a e : ℕ}
    (hL : ∀ w ∈ L, HasCommonDen w (2 ^ a) (2 ^ e))
    (ha : a ≤ (Fintype.card n + 1) * wongStepExp (Fintype.card m) (Fintype.card n) c)
    (he : e ≤ (Fintype.card n + 1) * minorExp (Fintype.card n) c) {u : n → ℚ}
    (hu : u ∈ L.map (F.pre A₀) ++ F.kerList A₀) :
    HasCommonDen u (2 ^ wongPhaseExp (Fintype.card m) (Fintype.card n) c)
        (2 ^ ((Fintype.card n + 2) * minorExp (Fintype.card n) c)) ∧
      ∀ i, HasCommonDen (A i *ᵥ u) (2 ^ wongPhaseExp (Fintype.card m) (Fintype.card n) c)
        (2 ^ ((Fintype.card n + 2) * minorExp (Fintype.card n) c)) := by
  have hden : e + minorExp (Fintype.card n) c ≤ (Fintype.card n + 2) * minorExp (Fintype.card n) c := by nlinarith
  refine ⟨(hasCommonDen_of_mem_preKer F A₀ hA₀ hL hu).mono (Nat.pow_le_pow_right (by norm_num) ?_)
    (Nat.pow_le_pow_right (by norm_num) hden), fun i => (hasCommonDen_wongStep F A₀ A hA₀ hA hL i hu).mono
    (Nat.pow_le_pow_right (by norm_num) ?_) (Nat.pow_le_pow_right (by norm_num) hden)⟩
  · unfold wongPhaseExp
    unfold wongStepExp at ha ⊢
    nlinarith
  · unfold wongPhaseExp
    nlinarith

omit [FinEnum ι] in
/-- **The membership tests of the Wong phase** (`inRange A₀ w` on the vectors `w` of the lists of the Wong phase, with
exponents `a ≤ (|n| + 1) W` and `e ≤ (|n| + 1) μ`): the vectors `A₀♯ w` and `A₀ (A₀♯ w)` have bounds
`2 ^ wongPhaseExp |m| |n| c, 2 ^ e`, and the entries of `δ w` have numerators at most `2 ^ wongPhaseExp |m| |n| c` and
denominators at most `2 ^ e`. -/
theorem hasCommonDen_inRange_le_phase (hA₀ : IsRowScaledInt A₀ (2 ^ c) 1) {w : m → ℚ} {a e : ℕ}
    (hw : HasCommonDen w (2 ^ a) (2 ^ e))
    (ha : a ≤ (Fintype.card n + 1) * wongStepExp (Fintype.card m) (Fintype.card n) c) :
    HasCommonDen (F.pinv A₀ *ᵥ w) (2 ^ wongPhaseExp (Fintype.card m) (Fintype.card n) c) (2 ^ e) ∧
      HasCommonDen (A₀ *ᵥ (F.pinv A₀ *ᵥ w)) (2 ^ wongPhaseExp (Fintype.card m) (Fintype.card n) c) (2 ^ e) ∧
      ∀ i, ((F.delta A₀ • w) i).num.natAbs ≤ 2 ^ wongPhaseExp (Fintype.card m) (Fintype.card n) c ∧
        ((F.delta A₀ • w) i).den ≤ 2 ^ e := by
  have hW : a + Fintype.card m + minorExp (Fintype.card n) c + Fintype.card n + c ≤
      wongPhaseExp (Fintype.card m) (Fintype.card n) c := by
    unfold wongPhaseExp
    unfold wongStepExp at ha ⊢
    nlinarith
  refine ⟨(hasCommonDen_pinv_mulVec_pow F A₀ hA₀ hw).mono (Nat.pow_le_pow_right (by norm_num) (by omega)) le_rfl,
    (hasCommonDen_mulVec_pinv_mulVec_pow F A₀ hA₀ hw).mono (Nat.pow_le_pow_right (by norm_num) hW) le_rfl,
    fun i => ?_⟩
  obtain ⟨h1, h2⟩ := num_den_delta_smul_le_pow F A₀ hA₀ hw i
  exact ⟨h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega)), h2⟩

end WongBareiss

end ShortestVectorLIP.ShrunkSubspace
