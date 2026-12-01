import ShortestVectorLIP.ShrunkSubspace.IQS.CyclicData
import ShortestVectorLIP.ShrunkSubspace.IQS.DivisionRank
import ShortestVectorLIP.ShrunkSubspace.IQS.DataReduction
import ShortestVectorLIP.ShrunkSubspace.IQS.LinAlgF
import ShortestVectorLIP.ShrunkSubspace.Transfer

/-!
# Rounding up the rank in a blow-up: [IQS17] Lemmas 5.4 and 5.7, Algorithm 1 (RoundUpRank), over `ℚ`

[IQS17] Lemma 5.7 (= the rank part of [IQS18] Lemma 4.1 in characteristic `0`): *for `ℬ ≤ M(n, F)` and `𝒜 = ℬ^{d}`,
given a matrix `A ∈ 𝒜` with `rk A > (r − 1)d`, a deterministic algorithm returns `Ã ∈ 𝒜` of rank `≥ rd`.* Its proof
is [IQS17] Lemma 5.4 with the division algebra of Lemma 4.5, expanded as Algorithm 1:

> 1. `F' ← F[ζ]`, `ζ` a primitive `d`-th root of unity; 2. `X₁, Y` two formal variables; 3. `Γ` a `F'(X₁, Y)`-basis of
> `M(d, F'(X₁, Y))` whose `F'(X₁, Y^d)`-span is a central division algebra; 4. expand `A = Σ λ_{ij} Bᵢ ⊗ Cⱼ`,
> `λ_{ij} ∈ F'(X₁, Y)`; 5. compute `A' = Σ μ_{ij} Bᵢ ⊗ Cⱼ`, `μ_{ij} ∈ S`, with `rk A' ≥ rk A`; 6.–7. expand
> `A' = Σ ν_{ijk} Bᵢ ⊗ E_{jk}`, `ν_{ijk} ∈ F'(X₁, Y)`; 8. compute `A'' = Σ ξ_{ijk} Bᵢ ⊗ E_{jk}`, `ξ_{ijk} ∈ S`, with
> `rk A'' = rk A'`; 9. return `A''`.

(Algorithm 1 writes `n` for `r` in its input and output lines; Lemma 5.7 has `r`.) Lines 5 and 8 are data reduction
([IQS17] Lemma 5.3, `dataReduce`), whose rank tests over `F'(X₁, Y)` are decided by specialization on a grid
([IQS17] Prop. 4.8, `gridTest`), and the ranks over `F' = ℚ(ζ_d)` of the specializations are computed over `ℚ` through
the regular representation (`rank_blockRegRep`, [IQS17] §4.4.1) with a maximal-minor finder `F`. Between the two
reductions, [IQS17] Claim 5.5 (`iqs_le_rank_of_claim55`) rounds the rank up from `> (r − 1)d` to `≥ rd`.

Spaces may be rectangular (`m × n`, any enumerated index types), as needed by the window procedure of [IQS18] Lemma 4.1.

## Main definitions and results

* `iqsRankTest`, `iqsRankTest_iff`: deciding `s ≤ rank` over `ℚ(ζ_d)` by a rank over `ℚ`.
* Line 5: `iqsRound1`, with the test `iqsTest1` (`iqsTest1_iff`); `iqsRound1_spec`, and `iqsRound1_rank` (Claim 5.5).
* Line 8: `iqsRound2`, with the test `iqsTest2` (`iqsTest2_iff`); `iqsRound2_spec`.
* `roundUpRank F B d r X`: the coefficients of `A''`; **`roundUpRank_spec`** ([IQS17] Lemma 5.7):
  `(r − 1) d < rk (Σᵢ Bᵢ ⊗ Xᵢ) → r d ≤ rk (Σᵢ Bᵢ ⊗ (roundUpRank F B d r X)ᵢ)`. The output coefficients lie in
  `{0, 1, …, r d}`.

All definitions are computable (given `F`); `F(X₁, Y) = RatFunc (RatFunc ℚ(ζ_d))` only appears in the proofs.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module
open scoped Kronecker

/-! ### Codes of coefficients, the index equivalence, the candidate sets -/

/-- Codes of the coefficients in data reduction: `inl j` stands for the `j`-th input coefficient, `inr s` for the
rational number `s`. -/
abbrev IqsCode (q : ℕ) : Type := Fin q ⊕ ℚ

/-- The rational value of a code (`0` for the input codes). -/
def iqsCodeVal {q : ℕ} : IqsCode q → ℚ
  | .inl _ => 0
  | .inr s => s

/-- The index equivalence `Fin (p d²) ≃ Fin p × (Fin d × Fin d)`. -/
def iqsIdx (p d : ℕ) : Fin (p * (d * d)) ≃ Fin p × (Fin d × Fin d) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

/-- The candidate set `S = {0, 1, …, N − 1}` of data reduction, as codes. -/
def iqsRatCodes (q N : ℕ) : List (IqsCode q) := (List.range N).map fun k : ℕ => .inr (k : ℚ)

/-- The grid `{0, 1, …, N − 1} ⊆ ℚ(ζ_d)` of the specializations ([IQS17] Prop. 4.8). -/
def iqsGrid (d N : ℕ) : List (CycVec d) := (List.range N).map fun k : ℕ => cycOfRat (k : ℚ)

/-- A candidate code is the code of its rational value. -/
theorem iqsCodeVal_of_mem_ratCodes {q N : ℕ} {c : IqsCode q} (hc : c ∈ iqsRatCodes q N) : c = .inr (iqsCodeVal c) := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
  rfl

/-- The candidate set has `N` distinct values in any field of characteristic zero. -/
theorem card_iqsRatCodes {K : Type*} [Field K] [CharZero K] [DecidableEq K] {q N : ℕ} (interp : IqsCode q → K)
    (hinterp : ∀ s : ℚ, interp (.inr s) = (s : K)) : ((iqsRatCodes q N).map interp).toFinset.card = N := by
  have hnd : ((iqsRatCodes q N).map interp).Nodup := by
    rw [iqsRatCodes, List.map_map]
    refine (List.nodup_range).map ?_
    intro a b h
    simp only [Function.comp_apply, hinterp] at h
    exact_mod_cast h
  rw [List.toFinset_card_of_nodup hnd]
  simp [iqsRatCodes]

/-- The grid has `N` distinct points of `ℚ(ζ_d)`. -/
theorem card_iqsGrid (d : ℕ) [NeZero d] [DecidableEq (CycField d)] (N : ℕ) :
    ((iqsGrid d N).map toCyc).toFinset.card = N := by
  have hnd : ((iqsGrid d N).map toCyc).Nodup := by
    rw [iqsGrid, List.map_map]
    refine (List.nodup_range).map ?_
    intro a b h
    simp only [Function.comp_apply, toCyc_cycOfRat, eq_ratCast, Rat.cast_natCast] at h
    exact_mod_cast h
  rw [List.toFinset_card_of_nodup hnd]
  simp [iqsGrid]

/-- Every coordinate of the output of `dataReduce` is a candidate or the input coordinate. -/
theorem roundUp_dataReduce_mem_or_eq {α : Type*} {q : ℕ} (test : (Fin q → α) → Bool) (S : List α) (a : Fin q → α)
    (j : Fin q) : dataReduce test S a j ∈ S ∨ dataReduce test S a j = a j := by
  have key : ∀ (l : List (Fin q)) (c : Fin q → α), (∀ j, c j ∈ S ∨ c j = a j) →
      ∀ j, l.foldl (dataReduceStep test S) c j ∈ S ∨ l.foldl (dataReduceStep test S) c j = a j := by
    intro l
    induction l with
    | nil => exact fun c hc => hc
    | cons i l ih =>
      intro c hc
      rw [List.foldl_cons]
      refine ih _ fun j => ?_
      unfold dataReduceStep
      cases hs : List.find? (fun s => test (Function.update c i s)) S with
      | some s =>
        simp only
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self]
          exact Or.inl (List.mem_of_find?_eq_some hs)
        · rw [Function.update_of_ne hji]
          exact hc j
      | none =>
        simp only
        exact hc j
  exact key _ a (fun j => Or.inr rfl) j

/-- The codes produced from `Sum.inl` by data reduction with the candidates `{0, …, N − 1}` have values in
`{0, …, N − 1}` (the input codes have value `0`). -/
theorem iqsCodeVal_dataReduce_lt {q N : ℕ} (test : (Fin q → IqsCode q) → Bool) (x : Fin q) :
    ∃ t : ℕ, (t < N ∨ t = 0) ∧ iqsCodeVal (dataReduce test (iqsRatCodes q N) Sum.inl x) = t := by
  rcases roundUp_dataReduce_mem_or_eq test (iqsRatCodes q N) Sum.inl x with h | h
  · obtain ⟨k, hk, hkx⟩ := List.mem_map.1 h
    refine ⟨k, Or.inl (List.mem_range.1 hk), ?_⟩
    rw [← hkx]
    rfl
  · exact ⟨0, Or.inr rfl, by rw [h]; rfl⟩

/-! ### Ranks over `ℚ(ζ_d)` through `ℚ` -/

/-- Tabulation of a matrix: the same matrix, with its entries computed once (an evaluation device; `iqsTab_eq`). -/
def iqsTab {α β γ : Type} [FinEnum α] [FinEnum β] (M : Matrix α β γ) : Matrix α β γ :=
  let tbl : Array (Array γ) := Array.ofFn fun i : Fin (FinEnum.card α) =>
    Array.ofFn fun j : Fin (FinEnum.card β) => M (FinEnum.equiv.symm i) (FinEnum.equiv.symm j)
  Matrix.of fun a b => (tbl[(FinEnum.equiv a : Fin (FinEnum.card α)).1]'(by simp [tbl]))[
    (FinEnum.equiv b : Fin (FinEnum.card β)).1]'(by simp [tbl])

/-- Tabulation does not change the matrix. -/
theorem iqsTab_eq {α β γ : Type} [FinEnum α] [FinEnum β] (M : Matrix α β γ) : iqsTab M = M := by
  ext a b
  simp [iqsTab, Array.getElem_ofFn]

section RankTest

variable (F : MaxMinorFinder ℚ) {d : ℕ} {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n]

/-- Decide `s ≤ rank_{ℚ(ζ_d)} b` from the rank over `ℚ` of the regular representation ([IQS17] §4.4.1). The
matrices are tabulated first (`iqsTab`), so that their entries are computed once. -/
def iqsRankTest (s : ℕ) (b : Matrix m n (CycVec d)) : Bool :=
  decide (s * d.totient ≤ F.rk (iqsTab (blockRegRep (iqsTab b))))

/-- The rank test decides `s ≤ rank` over `ℚ(ζ_d)`. -/
theorem iqsRankTest_iff [NeZero d] (s : ℕ) (b : Matrix m n (CycVec d)) :
    iqsRankTest F s b = true ↔ s ≤ (b.map toCyc).rank := by
  rw [iqsRankTest, decide_eq_true_iff, iqsTab_eq, iqsTab_eq, F.rk_eq, rank_blockRegRep, mul_comm s]
  exact Nat.mul_le_mul_left_iff (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d)))

end RankTest

/-! ### Specialization of the product structure -/

section Kron

variable {d : ℕ} {m n : Type}

/-- `A ⊗ G` for a rational matrix `A` and a matrix `G` over `ℚ(ζ_d)`, computably. -/
def iqsKronAt (A : Matrix m n ℚ) (G : Matrix (Fin d) (Fin d) (CycVec d)) : Matrix (m × Fin d) (n × Fin d) (CycVec d) :=
  Matrix.of fun x y => A x.1 y.1 • G x.2 y.2

/-- The entries of `v · (A ⊗ G)`, read in `ℚ(ζ_d)`. -/
theorem toCyc_iqsKronAt_mul [NeZero d] (v : CycVec d) (A : Matrix m n ℚ) (G : Matrix (Fin d) (Fin d) (CycVec d))
    (x : m × Fin d) (y : n × Fin d) :
    toCyc (cycMul v (iqsKronAt A G x y)) = toCyc v * ((A x.1 y.1 : CycField d) * toCyc (G x.2 y.2)) := by
  rw [toCyc_cycMul, iqsKronAt, Matrix.of_apply, toCyc_smul, Rat.smul_def]

/-- `toCyc` commutes with finite sums of matrices. -/
theorem map_toCyc_sum [NeZero d] {ι : Type*} (s : Finset ι) (f : ι → Matrix m n (CycVec d)) :
    (∑ i ∈ s, f i).map toCyc = ∑ i ∈ s, (f i).map toCyc := by
  ext x y
  simp only [Matrix.map_apply, Matrix.sum_apply, toCyc_sum]

end Kron

/-! ### Generic facts over a field -/

/-- Multiplying by a nonzero scalar does not change the rank (over any field). -/
theorem iqs_rank_smul_of_ne_zero {L : Type*} [Field L] {m n : Type*} [Fintype n] (M : Matrix m n L) {c : L}
    (hc : c ≠ 0) : (c • M).rank = M.rank := by
  classical
  have e : c • M = M * (c • (1 : Matrix n n L)) := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [e, Matrix.rank_mul_eq_left_of_isUnit_det]
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact (pow_ne_zero _ hc).isUnit

/-! ### Line 5: data reduction in the basis `{Bᵢ ⊗ C : C ∈ Γ}` over `F'(X, Y)`, generic part

Over any field `F'` of characteristic `0` with a primitive `d`-th root of unity `ζ`. -/

section Step1Generic

variable {F' : Type*} [Field F'] [CharZero F'] {d : ℕ} [NeZero d] {ζ : F'} (hζ : IsPrimitiveRoot ζ d)
  {m n : Type*} {p : ℕ} (B : Fin p → Matrix m n ℚ)

/-- The scalar `d X Y^{d−1}` that clears the denominators of the coordinates in `Γ`. -/
noncomputable def iqsD0 (F' : Type*) [Field F'] (d : ℕ) : RatFunc (RatFunc F') :=
  (d : RatFunc (RatFunc F')) * algebraMap (RatFunc F') (RatFunc (RatFunc F')) RatFunc.X * RatFunc.X ^ (d - 1)

/-- `d X Y^{d−1} ≠ 0`. -/
theorem iqsD0_ne_zero : iqsD0 F' d ≠ 0 := by
  unfold iqsD0
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ RatFunc.X_ne_zero)
  · exact_mod_cast NeZero.ne d
  · exact (_root_.map_ne_zero _).2 RatFunc.X_ne_zero

omit [NeZero d] in
/-- The two embeddings of `ℚ` into `F'(X, Y)` agree. -/
theorem iqs_algebraMap_rat_comp (q : ℚ) :
    algebraMap F' (RatFunc (RatFunc F')) (algebraMap ℚ F' q) = algebraMap ℚ (RatFunc (RatFunc F')) q := by
  rw [eq_ratCast, eq_ratCast, map_ratCast]

/-- The family `Bᵢ ⊗ Γ_{p'}` over `F'(X, Y)`. -/
noncomputable def iqsFam1 (j : Fin (p * (d * d))) : Matrix (m × Fin d) (n × Fin d) (RatFunc (RatFunc F')) :=
  (B (iqsIdx p d j).1).map (algebraMap ℚ (RatFunc (RatFunc F'))) ⊗ₖ iqsGammaMat hζ (iqsIdx p d j).2

/-- The interpretation of the codes of line 5: `inl j` is the input coefficient `λ_j`, the coordinate of `Xᵢ` at
`Γ_{p'}` (`(i, p') = iqsIdx j`); `inr s` is the rational number `s`. -/
noncomputable def iqsInterp1 (ζ : F') (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    IqsCode (p * (d * d)) → RatFunc (RatFunc F')
  | .inl j => iqsGammaCoord ζ ((X (iqsIdx p d j).1).map (algebraMap ℚ (RatFunc (RatFunc F')))) (iqsIdx p d j).2
  | .inr s => (s : RatFunc (RatFunc F'))

/-- The family `Bᵢ ⊗ Γ_{p'}` over `F'[Y, X]`. -/
noncomputable def iqsFam1Mv (ζ : F') (B : Fin p → Matrix m n ℚ) (j : Fin (p * (d * d))) :
    Matrix (m × Fin d) (n × Fin d) (MvPolynomial (Fin 2) F') :=
  (B (iqsIdx p d j).1).map (fun q : ℚ => MvPolynomial.C (q : F')) ⊗ₖ iqsGammaMv ζ d (iqsIdx p d j).2

/-- The codes of line 5 times `d X Y^{d−1}`, as polynomials in `F'[Y, X]`. -/
noncomputable def iqsPoly1 (ζ : F') (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    IqsCode (p * (d * d)) → MvPolynomial (Fin 2) F'
  | .inl j => iqsCoordNumMv ζ ((X (iqsIdx p d j).1).map (algebraMap ℚ F')) (iqsIdx p d j).2
  | .inr s => MvPolynomial.C ((d : F') * (s : F')) * MvPolynomial.X 1 * MvPolynomial.X 0 ^ (d - 1)

/-- The cleared polynomial matrix of a code vector of line 5. -/
noncomputable def iqsP1 (ζ : F') (B : Fin p → Matrix m n ℚ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) : Matrix (m × Fin d) (n × Fin d) (MvPolynomial (Fin 2) F') :=
  ∑ j, iqsPoly1 ζ X (c j) • iqsFam1Mv ζ B j

include hζ in
/-- The polynomial of a code of line 5 evaluates to `d X Y^{d−1}` times its interpretation. -/
theorem iqsMvEval_iqsPoly1 (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (c : IqsCode (p * (d * d))) :
    iqsMvEval F' (iqsPoly1 ζ X c) = iqsD0 F' d * iqsInterp1 ζ X c := by
  cases c with
  | inl j =>
    have hfun : (⇑(algebraMap F' (RatFunc (RatFunc F'))) ∘ ⇑(algebraMap ℚ F')) =
        ⇑(algebraMap ℚ (RatFunc (RatFunc F'))) := funext fun q => iqs_algebraMap_rat_comp q
    rw [iqsPoly1, iqsMvEval_iqsCoordNumMv hζ, iqsInterp1, Matrix.map_map, hfun, iqsD0]
  | inr s =>
    rw [iqsPoly1, iqsInterp1, map_mul, map_mul, map_pow, iqsMvEval_C, iqsMvEval_X0, iqsMvEval_X1, iqsD0, map_mul,
      map_natCast, map_ratCast]
    ring

/-- The family of line 5 over `F'[Y, X]` evaluates to the family over `F'(X, Y)`. -/
theorem iqsFam1Mv_map (j : Fin (p * (d * d))) : (iqsFam1Mv ζ B j).map (iqsMvEval F') = iqsFam1 hζ B j := by
  ext x y
  have hG := congrFun (congrFun (iqsGammaMv_map hζ (iqsIdx p d j).2) x.2) y.2
  rw [Matrix.map_apply] at hG
  simp only [iqsFam1Mv, iqsFam1, Matrix.map_apply, Matrix.kroneckerMap_apply, map_mul, iqsMvEval_C, hG]
  rw [map_ratCast, eq_ratCast]

/-- The polynomial matrix of a code vector of line 5 evaluates to `d X Y^{d−1}` times its matrix over `F'(X, Y)`. -/
theorem iqsP1_map [Fintype m] [Fintype n] (X : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) :
    (iqsP1 ζ B X c).map (iqsMvEval F') = iqsD0 F' d • ∑ j, iqsInterp1 ζ X (c j) • iqsFam1 hζ B j := by
  ext x y
  simp only [iqsP1, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hF := congrFun (congrFun (iqsFam1Mv_map hζ B j) x) y
  rw [Matrix.map_apply] at hF
  rw [iqsMvEval_iqsPoly1 hζ, hF]
  ring

/-- The polynomials of the codes of line 5 have total degree at most `d`. -/
theorem totalDegree_iqsPoly1_le (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (c : IqsCode (p * (d * d))) :
    (iqsPoly1 ζ X c).totalDegree ≤ d := by
  cases c with
  | inl j => exact totalDegree_iqsCoordNumMv_le _ _
  | inr s =>
    rw [iqsPoly1]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow]
    have := NeZero.ne d
    omega

omit [CharZero F'] [NeZero d] in
/-- The entries of the family of line 5 over `F'[Y, X]` have total degree at most `d`. -/
theorem totalDegree_iqsFam1Mv_le (j : Fin (p * (d * d))) (x : m × Fin d) (y : n × Fin d) :
    (iqsFam1Mv ζ B j x y).totalDegree ≤ d := by
  rw [iqsFam1Mv, Matrix.kroneckerMap_apply, Matrix.map_apply]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_iqsGammaMv_le _ _ _

/-- The entries of the polynomial matrix of line 5 have total degree at most `2 d`. -/
theorem totalDegree_iqsP1_le [Fintype m] [Fintype n] (X : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) (x : m × Fin d) (y : n × Fin d) :
    (iqsP1 ζ B X c x y).totalDegree ≤ 2 * d := by
  rw [iqsP1, Matrix.sum_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_iqsPoly1_le (ζ := ζ) X (c j)
  have h2 := totalDegree_iqsFam1Mv_le (ζ := ζ) B j x y
  omega

/-- The input of line 5 is `A` itself: `Σ λ_j (Bᵢ ⊗ Γ_{p'}) = Σᵢ Bᵢ ⊗ Xᵢ` (line 4 of Algorithm 1). -/
theorem iqsInput1 (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    ∑ j, iqsInterp1 ζ X (.inl j) • iqsFam1 hζ B j = (blowupMatrix B X).map (algebraMap ℚ (RatFunc (RatFunc F'))) := by
  rw [blowupMatrix_map, blowupMatrix]
  rw [← (iqsIdx p d).symm.sum_comp]
  simp only [iqsInterp1, iqsFam1, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kronecker_eq_sum_iqsGammaCoord hζ]

/-- The specification of a rank test of line 5: it decides `r₁ ≤ rk (Σ_j interp(c_j) (Bᵢ ⊗ Γ_{p'}))` over `F'(X, Y)`. -/
def IqsTestSpec1 [Fintype m] [Fintype n] (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (r₁ : ℕ)
    (test : (Fin (p * (d * d)) → IqsCode (p * (d * d))) → Bool) : Prop :=
  ∀ c, test c = true ↔ r₁ ≤ (∑ j, iqsInterp1 ζ X (c j) • iqsFam1 hζ B j).rank

/-- **Line 5 of Algorithm 1** ([IQS17] Lemma 5.3 over `F'(X, Y)`), for any correct rank test: the coefficients in the
basis `{Bᵢ ⊗ C}` are replaced by rationals in `{0, …, r₁}` without the rank dropping below `r₁`. -/
theorem iqsRound1_spec_generic [Fintype m] [Fintype n] (X : Fin p → Matrix (Fin d) (Fin d) ℚ) {r₁ : ℕ}
    {test : (Fin (p * (d * d)) → IqsCode (p * (d * d))) → Bool} (htest : IqsTestSpec1 hζ B X r₁ test)
    (h : r₁ ≤ (blowupMatrix B X).rank) :
    (∀ j, dataReduce test (iqsRatCodes (p * (d * d)) (r₁ + 1)) Sum.inl j ∈ iqsRatCodes (p * (d * d)) (r₁ + 1)) ∧
      r₁ ≤ (∑ j, iqsInterp1 ζ X (dataReduce test (iqsRatCodes (p * (d * d)) (r₁ + 1)) Sum.inl j) •
        iqsFam1 hζ B j).rank := by
  classical
  refine dataReduce_spec test (iqsRatCodes (p * (d * d)) (r₁ + 1)) Sum.inl (iqsInterp1 ζ X)
    (iqsFam1 hζ B) (fun c _ => htest c) ?_ ?_
  · rw [card_iqsRatCodes (iqsInterp1 ζ X) (fun s => rfl)]
    omega
  · rw [iqsInput1 hζ, rank_map_eq_of_injective _ (algebraMap ℚ (RatFunc (RatFunc F')))]
    exact h

/-- The matrix after line 5 in the form of [IQS17] Claim 5.5: rational coefficients `μ` in the basis `{Bᵢ ⊗ Γ_{p'}}`. -/
theorem iqs_sum_interp1_ratCodes [Fintype m] [Fintype n] (X : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (μ : Fin (p * (d * d)) → IqsCode (p * (d * d))) {N : ℕ} (hμ : ∀ j, μ j ∈ iqsRatCodes (p * (d * d)) N) :
    ∑ j, iqsInterp1 ζ X (μ j) • iqsFam1 hζ B j =
      ∑ i, ∑ p', ((iqsCodeVal (μ ((iqsIdx p d).symm (i, p'))) : ℚ) : RatFunc (RatFunc F')) •
        ((B i).map (algebraMap ℚ (RatFunc (RatFunc F'))) ⊗ₖ iqsGammaMat hζ p') := by
  rw [← (iqsIdx p d).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p' _ => ?_
  rw [iqsCodeVal_of_mem_ratCodes (hμ _), iqsInterp1, iqsFam1, Equiv.apply_symm_apply]
  rfl

/-- **[IQS17] Claim 5.5, the rounding of Lemma 5.4**: after line 5 the rank is at least `r d`. -/
theorem iqsClaim55_round1 [Fintype m] [Fintype n] (X : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (μ : Fin (p * (d * d)) → IqsCode (p * (d * d))) {N : ℕ} (hμ : ∀ j, μ j ∈ iqsRatCodes (p * (d * d)) N) {r : ℕ}
    (hr : (r - 1) * d < (∑ j, iqsInterp1 ζ X (μ j) • iqsFam1 hζ B j).rank) :
    r * d ≤ (∑ i, ∑ p', ((iqsCodeVal (μ ((iqsIdx p d).symm (i, p'))) : ℚ) : RatFunc (RatFunc F')) •
        ((B i).map (algebraMap ℚ (RatFunc (RatFunc F'))) ⊗ₖ iqsGammaMat hζ p')).rank := by
  rw [iqs_sum_interp1_ratCodes hζ B X μ hμ] at hr
  refine iqs_le_rank_of_claim55 hζ _ (fun i a b => ?_) _ (fun i p' => iqsKZ_ratCast_mem _) hr
  rw [Matrix.map_apply, eq_ratCast]
  exact iqsKZ_ratCast_mem _

end Step1Generic

/-! ### Line 8: data reduction in the standard basis `{Bᵢ ⊗ E_{jk}}`, generic part -/

section Step2Generic

variable {F' : Type*} [Field F'] [CharZero F'] {d : ℕ} [NeZero d] {ζ : F'} (hζ : IsPrimitiveRoot ζ d)
  {m n : Type*} {p : ℕ} (B : Fin p → Matrix m n ℚ)

/-- `Nᵢ = Σ_{p'} v_{i p'} Γ_{p'}`: the `ℬ ⊗ D'`-coefficients of the matrix after line 5. -/
noncomputable def iqsN (v : Fin p → Fin d × Fin d → ℚ) (i : Fin p) : Matrix (Fin d) (Fin d) (RatFunc (RatFunc F')) :=
  ∑ p', ((v i p' : ℚ) : RatFunc (RatFunc F')) • iqsGammaMat hζ p'

/-- The interpretation of the codes of line 8: `inl x` is the coefficient `ν_x = (Nᵢ)_{jk}` (`(i, j, k) = iqsIdx x`);
`inr s` is the rational number `s`. -/
noncomputable def iqsInterp2 (v : Fin p → Fin d × Fin d → ℚ) : IqsCode (p * (d * d)) → RatFunc (RatFunc F')
  | .inl x => iqsN hζ v (iqsIdx p d x).1 (iqsIdx p d x).2.1 (iqsIdx p d x).2.2
  | .inr s => (s : RatFunc (RatFunc F'))

/-- The family `Bᵢ ⊗ E_{jk}` of line 8, over `ℚ`. -/
def iqsFam2 (B : Fin p → Matrix m n ℚ) (x : Fin (p * (d * d))) : Matrix (m × Fin d) (n × Fin d) ℚ :=
  blowup B d (iqsIdx p d x)

/-- The codes of line 8 as polynomials in `F'[Y, X]`. -/
noncomputable def iqsPoly2 (ζ : F') (v : Fin p → Fin d × Fin d → ℚ) : IqsCode (p * (d * d)) → MvPolynomial (Fin 2) F'
  | .inl x => ∑ p', MvPolynomial.C ((v (iqsIdx p d x).1 p' : ℚ) : F') *
      iqsGammaMv ζ d p' (iqsIdx p d x).2.1 (iqsIdx p d x).2.2
  | .inr s => MvPolynomial.C (s : F')

/-- The polynomial matrix of a code vector of line 8. -/
noncomputable def iqsP2 (ζ : F') (B : Fin p → Matrix m n ℚ) (v : Fin p → Fin d × Fin d → ℚ)
    (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) : Matrix (m × Fin d) (n × Fin d) (MvPolynomial (Fin 2) F') :=
  ∑ x, iqsPoly2 ζ v (c x) • (iqsFam2 B x).map (fun q : ℚ => MvPolynomial.C (q : F'))

omit [CharZero F'] in
include hζ in
/-- The polynomial of a code of line 8 evaluates to its interpretation. -/
theorem iqsMvEval_iqsPoly2 (v : Fin p → Fin d × Fin d → ℚ) (c : IqsCode (p * (d * d))) :
    iqsMvEval F' (iqsPoly2 ζ v c) = iqsInterp2 hζ v c := by
  cases c with
  | inl x =>
    rw [iqsPoly2, iqsInterp2, iqsN, map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p' _ => ?_
    have hG := congrFun (congrFun (iqsGammaMv_map hζ p') (iqsIdx p d x).2.1) (iqsIdx p d x).2.2
    rw [Matrix.map_apply] at hG
    rw [map_mul, iqsMvEval_C, hG, map_ratCast, Matrix.smul_apply, smul_eq_mul]
  | inr s => rw [iqsPoly2, iqsInterp2, iqsMvEval_C, map_ratCast]

/-- The polynomial matrix of a code vector of line 8 evaluates to its matrix over `F'(X, Y)`. -/
theorem iqsP2_map [Fintype m] [Fintype n] (v : Fin p → Fin d × Fin d → ℚ)
    (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) :
    (iqsP2 ζ B v c).map (iqsMvEval F') =
      ∑ x, iqsInterp2 hζ v (c x) • (iqsFam2 B x).map (algebraMap ℚ (RatFunc (RatFunc F'))) := by
  ext a b
  simp only [iqsP2, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    iqsMvEval_iqsPoly2 hζ, iqsMvEval_C]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_ratCast, eq_ratCast]

omit [CharZero F'] [NeZero d] in
/-- The polynomials of the codes of line 8 have total degree at most `d`. -/
theorem totalDegree_iqsPoly2_le (v : Fin p → Fin d × Fin d → ℚ) (c : IqsCode (p * (d * d))) :
    (iqsPoly2 ζ v c).totalDegree ≤ d := by
  cases c with
  | inl x =>
    rw [iqsPoly2]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro p' _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact totalDegree_iqsGammaMv_le _ _ _
  | inr s =>
    rw [iqsPoly2, MvPolynomial.totalDegree_C]
    exact Nat.zero_le _

omit [CharZero F'] [NeZero d] in
/-- The entries of the polynomial matrix of line 8 have total degree at most `d`. -/
theorem totalDegree_iqsP2_le [Fintype m] [Fintype n] (v : Fin p → Fin d × Fin d → ℚ)
    (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) (a : m × Fin d) (b : n × Fin d) :
    (iqsP2 ζ B v c a b).totalDegree ≤ d := by
  rw [iqsP2, Matrix.sum_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro x _
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact totalDegree_iqsPoly2_le (ζ := ζ) v (c x)

/-- The input of line 8 is the matrix after line 5: `Σ_x ν_x (Bᵢ ⊗ E_{jk}) = Σᵢ Σ_{p'} v_{i p'} (Bᵢ ⊗ Γ_{p'})`
(line 7 of Algorithm 1). -/
theorem iqsInput2 [Fintype m] [Fintype n] (v : Fin p → Fin d × Fin d → ℚ) :
    ∑ x, iqsInterp2 hζ v (.inl x) • (iqsFam2 B x).map (algebraMap ℚ (RatFunc (RatFunc F'))) =
      ∑ i, ∑ p', ((v i p' : ℚ) : RatFunc (RatFunc F')) •
        ((B i).map (algebraMap ℚ (RatFunc (RatFunc F'))) ⊗ₖ iqsGammaMat hζ p') := by
  have hfam : ∀ x, (iqsFam2 B x).map (algebraMap ℚ (RatFunc (RatFunc F'))) =
      blowup (fun i => (B i).map (algebraMap ℚ (RatFunc (RatFunc F')))) d (iqsIdx p d x) := fun x =>
    congrFun (blowup_map B d) (iqsIdx p d x)
  simp only [hfam]
  rw [← (iqsIdx p d).symm.sum_comp]
  simp only [iqsInterp2, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← kronecker_eq_sum_smul_blowup, iqsN]
  ext x y
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ => ?_
  ring

/-- The specification of a rank test of line 8. -/
def IqsTestSpec2 [Fintype m] [Fintype n] (v : Fin p → Fin d × Fin d → ℚ) (r₂ : ℕ)
    (test : (Fin (p * (d * d)) → IqsCode (p * (d * d))) → Bool) : Prop :=
  ∀ c, test c = true ↔
    r₂ ≤ (∑ x, iqsInterp2 hζ v (c x) • (iqsFam2 B x).map (algebraMap ℚ (RatFunc (RatFunc F')))).rank

/-- **Line 8 of Algorithm 1** ([IQS17] Lemma 5.3 for a family defined over `F = ℚ`), for any correct rank test: the
coefficients `ν` in the standard basis are replaced by rationals in `{0, …, r₂}` keeping the rank `≥ r₂`, now over
`ℚ`. -/
theorem iqsRound2_spec_generic [Fintype m] [Fintype n] (v : Fin p → Fin d × Fin d → ℚ) {r₂ : ℕ}
    {test : (Fin (p * (d * d)) → IqsCode (p * (d * d))) → Bool} (htest : IqsTestSpec2 hζ B v r₂ test)
    (h : r₂ ≤ (∑ i, ∑ p', ((v i p' : ℚ) : RatFunc (RatFunc F')) •
        ((B i).map (algebraMap ℚ (RatFunc (RatFunc F'))) ⊗ₖ iqsGammaMat hζ p')).rank) :
    (∀ x, dataReduce test (iqsRatCodes (p * (d * d)) (r₂ + 1)) Sum.inl x ∈ iqsRatCodes (p * (d * d)) (r₂ + 1)) ∧
      r₂ ≤ (∑ x, iqsCodeVal (dataReduce test (iqsRatCodes (p * (d * d)) (r₂ + 1)) Sum.inl x) •
        iqsFam2 (d := d) B x).rank := by
  classical
  refine dataReduce_spec_of_map (algebraMap ℚ (RatFunc (RatFunc F'))) test (iqsRatCodes (p * (d * d)) (r₂ + 1))
    Sum.inl (iqsInterp2 hζ v) iqsCodeVal (fun s hs => ?_) (iqsFam2 B) (fun c _ => htest c) ?_ ?_
  · rw [iqsCodeVal_of_mem_ratCodes hs, iqsInterp2, iqsCodeVal, eq_ratCast]
  · rw [card_iqsRatCodes (iqsInterp2 hζ v) (fun s => rfl)]
    omega
  · rw [iqsInput2 hζ B v]
    exact h

end Step2Generic

/-! ### The algorithm over `F' = ℚ(ζ_d)`: computable rank tests and RoundUpRank -/

section Concrete

variable (F : MaxMinorFinder ℚ) {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] {p : ℕ}
  (B : Fin p → Matrix m n ℚ) (d : ℕ) [NeZero d]

omit [NeZero d] in
/-- A grid point read in `ℚ(ζ_d)` is the vector `![y₀, x₀]`. -/
theorem iqs_comp_fin_two (pt : Fin 2 → CycVec d) : (toCyc ∘ pt) = ![toCyc (pt 0), toCyc (pt 1)] := by
  funext i
  fin_cases i <;> rfl

/-- The value at a grid point of a code of line 5, cleared by `d X Y^{d−1}`, computably. -/
def iqsVal1 (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (c : IqsCode (p * (d * d))) (pt : Fin 2 → CycVec d) : CycVec d :=
  match c with
  | .inl j => iqsCoordNumAt ((X (iqsIdx p d j).1).map cycOfRat) (pt 0) (pt 1) (iqsIdx p d j).2
  | .inr s => cycMul (cycOfRat ((d : ℚ) * s)) (cycMul (cycPow (pt 0) (d - 1)) (pt 1))

/-- The cleared matrix of a code vector of line 5 at a grid point, computably. -/
def iqsEv1 (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (c : Fin (p * (d * d)) → IqsCode (p * (d * d)))
    (pt : Fin 2 → CycVec d) : Matrix (m × Fin d) (n × Fin d) (CycVec d) :=
  ∑ j, (iqsKronAt (B (iqsIdx p d j).1) (iqsGammaAt (pt 0) (pt 1) (iqsIdx p d j).2)).map
    (cycMul (iqsVal1 d X (c j) pt))

/-- The computable value of a code of line 5 at a grid point is the evaluation of its polynomial. -/
theorem toCyc_iqsVal1 (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (c : IqsCode (p * (d * d))) (pt : Fin 2 → CycVec d) :
    toCyc (iqsVal1 d X c pt) = MvPolynomial.eval (toCyc ∘ pt) (iqsPoly1 (cycZeta d) X c) := by
  cases c with
  | inl j =>
    have hfun : (toCyc ∘ cycOfRat : ℚ → CycField d) = algebraMap ℚ (CycField d) :=
      funext fun q => toCyc_cycOfRat q
    rw [iqsVal1, iqsPoly1, toCyc_iqsCoordNumAt, Matrix.map_map, hfun, iqs_comp_fin_two]
  | inr s =>
    rw [iqsVal1, iqsPoly1, toCyc_cycMul, toCyc_cycMul, toCyc_cycPow, toCyc_cycOfRat]
    simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply, map_natCast,
      eq_ratCast]
    ring

omit [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] in
/-- The computable matrix of line 5 at a grid point is the specialization of its polynomial matrix. -/
theorem iqsEv1_map (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (c : Fin (p * (d * d)) → IqsCode (p * (d * d)))
    (pt : Fin 2 → CycVec d) :
    (iqsEv1 B d X c pt).map toCyc = (iqsP1 (cycZeta d) B X c).map (MvPolynomial.eval (toCyc ∘ pt)) := by
  rw [iqsEv1, map_toCyc_sum]
  ext x y
  simp only [iqsP1, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hG := congrFun (congrFun (iqsGammaAt_map (pt 0) (pt 1) (iqsIdx p d j).2) x.2) y.2
  rw [Matrix.map_apply, Matrix.map_apply] at hG
  rw [toCyc_iqsKronAt_mul, toCyc_iqsVal1, iqsFam1Mv, Matrix.kroneckerMap_apply, Matrix.map_apply, map_mul, map_mul,
    MvPolynomial.eval_C, hG, ← iqs_comp_fin_two]

/-- **The rank test of line 5**: does the code vector `c` give a matrix of rank at least `r₁` over `F'(X, Y)`?
Decided on the grid `{0, …, 2 d r₁}²` of specializations ([IQS17] Prop. 4.8), with ranks over `ℚ(ζ_d)` computed over
`ℚ` ([IQS17] §4.4.1). -/
def iqsTest1 (r₁ : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) : Bool :=
  gridTest (iqsEv1 B d X c) (iqsRankTest F r₁) (iqsGrid d (r₁ * (2 * d) + 1))

/-- **The rank test of line 5 is correct** ([IQS17] Prop. 4.8, with ranks over `ℚ(ζ_d)` through `ℚ`). -/
theorem iqsTest1_spec (r₁ : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) :
    IqsTestSpec1 (isPrimitiveRoot_cycZeta d) B X r₁ (iqsTest1 F B d r₁ X) := by
  intro c
  classical
  have h := gridTest_eq_true_iff_of_interp (iqsP1 (cycZeta d) B X c) (D := 2 * d) (totalDegree_iqsP1_le B X c)
    (φ := (iqsMvEval (CycField d)).toRingHom) iqsMvEval_injective (iqsEv1 B d X c) (iqsRankTest F r₁)
    (iqsGrid d (r₁ * (2 * d) + 1)) toCyc (fun b => b.map toCyc) (fun pt _ => iqsEv1_map B d X c pt)
    (fun b => iqsRankTest_iff F r₁ b) (by rw [card_iqsGrid]; omega)
  rw [iqsTest1, h]
  have hmap : (iqsP1 (cycZeta d) B X c).map (iqsMvEval (CycField d)).toRingHom =
      iqsD0 (CycField d) d • ∑ j, iqsInterp1 (cycZeta d) X (c j) • iqsFam1 (isPrimitiveRoot_cycZeta d) B j :=
    iqsP1_map (isPrimitiveRoot_cycZeta d) B X c
  rw [hmap, iqs_rank_smul_of_ne_zero _ iqsD0_ne_zero]

/-- The value at a grid point of a code of line 8, computably. -/
def iqsVal2 (v : Fin p → Fin d × Fin d → ℚ) (c : IqsCode (p * (d * d))) (pt : Fin 2 → CycVec d) : CycVec d :=
  match c with
  | .inl x => ∑ p', cycMul (cycOfRat (v (iqsIdx p d x).1 p'))
      (iqsGammaAt (pt 0) (pt 1) p' (iqsIdx p d x).2.1 (iqsIdx p d x).2.2)
  | .inr s => cycOfRat s

/-- The matrix of a code vector of line 8 at a grid point, computably. -/
def iqsEv2 (v : Fin p → Fin d × Fin d → ℚ) (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) (pt : Fin 2 → CycVec d) :
    Matrix (m × Fin d) (n × Fin d) (CycVec d) :=
  ∑ x, ((iqsFam2 (d := d) B x).map cycOfRat).map (cycMul (iqsVal2 d v (c x) pt))

/-- The computable value of a code of line 8 at a grid point is the evaluation of its polynomial. -/
theorem toCyc_iqsVal2 (v : Fin p → Fin d × Fin d → ℚ) (c : IqsCode (p * (d * d))) (pt : Fin 2 → CycVec d) :
    toCyc (iqsVal2 d v c pt) = MvPolynomial.eval (toCyc ∘ pt) (iqsPoly2 (cycZeta d) v c) := by
  cases c with
  | inl x =>
    rw [iqsVal2, iqsPoly2, toCyc_sum, map_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    have hG := congrFun (congrFun (iqsGammaAt_map (pt 0) (pt 1) p') (iqsIdx p d x).2.1) (iqsIdx p d x).2.2
    rw [Matrix.map_apply, Matrix.map_apply] at hG
    rw [toCyc_cycMul, toCyc_cycOfRat, hG, map_mul, MvPolynomial.eval_C, ← iqs_comp_fin_two, eq_ratCast]
  | inr s => rw [iqsVal2, iqsPoly2, toCyc_cycOfRat, MvPolynomial.eval_C, eq_ratCast]

omit [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] in
/-- The computable matrix of line 8 at a grid point is the specialization of its polynomial matrix. -/
theorem iqsEv2_map (v : Fin p → Fin d × Fin d → ℚ) (c : Fin (p * (d * d)) → IqsCode (p * (d * d)))
    (pt : Fin 2 → CycVec d) :
    (iqsEv2 B d v c pt).map toCyc = (iqsP2 (cycZeta d) B v c).map (MvPolynomial.eval (toCyc ∘ pt)) := by
  rw [iqsEv2, map_toCyc_sum]
  ext a b
  simp only [iqsP2, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [toCyc_cycMul, toCyc_iqsVal2, toCyc_cycOfRat, map_mul, MvPolynomial.eval_C, eq_ratCast]

/-- **The rank test of line 8**, on the grid `{0, …, d r₂}²`. -/
def iqsTest2 (r₂ : ℕ) (v : Fin p → Fin d × Fin d → ℚ) (c : Fin (p * (d * d)) → IqsCode (p * (d * d))) : Bool :=
  gridTest (iqsEv2 B d v c) (iqsRankTest F r₂) (iqsGrid d (r₂ * d + 1))

/-- **The rank test of line 8 is correct** ([IQS17] Prop. 4.8, with ranks over `ℚ(ζ_d)` through `ℚ`). -/
theorem iqsTest2_spec (r₂ : ℕ) (v : Fin p → Fin d × Fin d → ℚ) :
    IqsTestSpec2 (isPrimitiveRoot_cycZeta d) B v r₂ (iqsTest2 F B d r₂ v) := by
  intro c
  classical
  have h := gridTest_eq_true_iff_of_interp (iqsP2 (cycZeta d) B v c) (D := d) (totalDegree_iqsP2_le B v c)
    (φ := (iqsMvEval (CycField d)).toRingHom) iqsMvEval_injective (iqsEv2 B d v c) (iqsRankTest F r₂)
    (iqsGrid d (r₂ * d + 1)) toCyc (fun b => b.map toCyc) (fun pt _ => iqsEv2_map B d v c pt)
    (fun b => iqsRankTest_iff F r₂ b) (by rw [card_iqsGrid]; omega)
  have hmap : (iqsP2 (cycZeta d) B v c).map (iqsMvEval (CycField d)).toRingHom = _ :=
    iqsP2_map (isPrimitiveRoot_cycZeta d) B v c
  rw [iqsTest2, h, hmap]

/-- Line 5 of Algorithm 1: the codes of `A' = Σ μ_{ij} Bᵢ ⊗ Cⱼ`. -/
def iqsRound1 (r₁ : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) : Fin (p * (d * d)) → IqsCode (p * (d * d)) :=
  dataReduce (iqsTest1 F B d r₁ X) (iqsRatCodes (p * (d * d)) (r₁ + 1)) Sum.inl

/-- The rational coefficients `μ_{i p'}` of `A'` in the basis `{Bᵢ ⊗ Γ_{p'}}`. -/
def iqsCoeffs1 (r₁ : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) : Fin p → Fin d × Fin d → ℚ :=
  let μ := iqsRound1 F B d r₁ X
  fun i p' => iqsCodeVal (μ ((iqsIdx p d).symm (i, p')))

/-- Line 8 of Algorithm 1: the codes of `A'' = Σ ξ_{ijk} Bᵢ ⊗ E_{jk}`. -/
def iqsRound2 (r₂ : ℕ) (v : Fin p → Fin d × Fin d → ℚ) : Fin (p * (d * d)) → IqsCode (p * (d * d)) :=
  dataReduce (iqsTest2 F B d r₂ v) (iqsRatCodes (p * (d * d)) (r₂ + 1)) Sum.inl

/-- **Algorithm 1 (RoundUpRank)** for `d ≥ 1`: the coefficients `ξ` of `A'' = Σᵢ Bᵢ ⊗ ξᵢ`. -/
def iqsRoundUp (r : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) : Fin p → Matrix (Fin d) (Fin d) ℚ :=
  let v := iqsCoeffs1 F B d ((r - 1) * d + 1) X
  let ξ := iqsRound2 F B d (r * d) v
  fun i => Matrix.of fun j k => iqsCodeVal (ξ ((iqsIdx p d).symm (i, (j, k))))

omit [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] [NeZero d] in
/-- `Σᵢ Bᵢ ⊗ Xᵢ = Σ_x X_x (Bᵢ ⊗ E_{jk})` in the indexing of `iqsIdx`. -/
theorem blowupMatrix_eq_sum_iqsFam2 (X : Fin p → Matrix (Fin d) (Fin d) ℚ) [Fintype m] :
    blowupMatrix B X = ∑ x, X (iqsIdx p d x).1 (iqsIdx p d x).2.1 (iqsIdx p d x).2.2 • iqsFam2 (d := d) B x := by
  rw [blowupMatrix, ← (iqsIdx p d).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, kronecker_eq_sum_smul_blowup]
  simp only [iqsFam2, Equiv.apply_symm_apply]

/-- **[IQS17] Lemma 5.7** (regularity of blow-ups, constructive) for `d ≥ 1`. -/
theorem iqsRoundUp_spec (r : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (h : (r - 1) * d < (blowupMatrix B X).rank) :
    r * d ≤ (blowupMatrix B (iqsRoundUp F B d r X)).rank := by
  have hζ := isPrimitiveRoot_cycZeta d
  obtain ⟨hμ, h1⟩ := iqsRound1_spec_generic hζ B X (iqsTest1_spec F B d ((r - 1) * d + 1) X) (by omega)
  have h2 := iqsClaim55_round1 hζ B X _ hμ (r := r) (by omega)
  obtain ⟨-, h3⟩ := iqsRound2_spec_generic hζ B (iqsCoeffs1 F B d ((r - 1) * d + 1) X)
    (iqsTest2_spec F B d (r * d) (iqsCoeffs1 F B d ((r - 1) * d + 1) X)) h2
  rw [blowupMatrix_eq_sum_iqsFam2]
  convert h3 using 4 with x
  simp only [iqsRoundUp, Matrix.of_apply, Prod.mk.eta, Equiv.symm_apply_apply, iqsRound2]

end Concrete

/-- **Algorithm 1 (RoundUpRank)**, total: for `d = 0` there is nothing to do. -/
def roundUpRank (F : MaxMinorFinder ℚ) {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] {p : ℕ}
    (B : Fin p → Matrix m n ℚ) (d r : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) : Fin p → Matrix (Fin d) (Fin d) ℚ :=
  if hd : d = 0 then X else
    haveI : NeZero d := ⟨hd⟩
    iqsRoundUp F B d r X

/-- **Size of the output** (for the bit bounds of stage S3.9): the coefficients returned by `roundUpRank` are integers
in `{0, 1, …, r d}`. -/
theorem roundUpRank_entry (F : MaxMinorFinder ℚ) {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n]
    {p : ℕ} (B : Fin p → Matrix m n ℚ) (d r : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ) (i : Fin p) (j k : Fin d) :
    ∃ t : ℕ, t ≤ r * d ∧ roundUpRank F B d r X i j k = t := by
  have hd : d ≠ 0 := fun h => by subst h; exact j.elim0
  have : NeZero d := ⟨hd⟩
  rw [roundUpRank, dite_eq_right hd]
  obtain ⟨t, ht, heq⟩ := iqsCodeVal_dataReduce_lt (N := r * d + 1)
    (iqsTest2 F B d (r * d) (iqsCoeffs1 F B d ((r - 1) * d + 1) X)) ((iqsIdx p d).symm (i, (j, k)))
  refine ⟨t, by omega, ?_⟩
  simp only [iqsRoundUp, iqsRound2, Matrix.of_apply]
  exact heq

/-- **[IQS17] Lemma 5.7** (regularity of blow-ups, constructive; the rank part of [IQS18] Lemma 4.1), over `ℚ`, for
rectangular spaces: if `A = Σᵢ Bᵢ ⊗ Xᵢ ∈ ℬ^{d}` has rank `> (r − 1) d`, then `Ã = Σᵢ Bᵢ ⊗ X̃ᵢ ∈ ℬ^{d}` with
`X̃ = roundUpRank F B d r X` has rank `≥ r d`. -/
theorem roundUpRank_spec (F : MaxMinorFinder ℚ) {m n : Type} [Fintype m] [Fintype n] [FinEnum m] [FinEnum n] {p : ℕ}
    (B : Fin p → Matrix m n ℚ) (d r : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (h : (r - 1) * d < (blowupMatrix B X).rank) : r * d ≤ (blowupMatrix B (roundUpRank F B d r X)).rank := by
  by_cases hd : d = 0
  · subst hd
    have h0 := Matrix.rank_le_card_width (blowupMatrix B X)
    simp only [Fintype.card_prod, Fintype.card_fin, mul_zero] at h0
    omega
  · have : NeZero d := ⟨hd⟩
    rw [roundUpRank, dite_eq_right hd]
    exact iqsRoundUp_spec F B d r X h

end ShortestVectorLIP.ShrunkSubspace
