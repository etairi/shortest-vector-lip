import ShortestVectorLIP.ShrunkSubspace.IQS.RankIncrement
import ShortestVectorLIP.ShrunkSubspace.IQS.RegularitySpec
import ShortestVectorLIP.ShrunkSubspace.IQS.ZeroPad
import ShortestVectorLIP.ShrunkSubspace.IQS.DataReduction
import ShortestVectorLIP.ShrunkSubspace.FromCertificate

/-!
# The main loop of [IQS18] Thm. 1.5, against an abstract regularity lemma (stage S3.8)

[IQS18] Thm. 1.5 constructs, for a matrix space `ℬ = ⟨B₁, …, B_p⟩`, a matrix of maximal rank in a blow-up `ℬ^{d}`
with `d ≤ r + 1`, certified by the second Wong sequence. Its proof (p. 15) iterates:

1. the rank increment [IQS18] Thm. 5.1 (`RankIncrement.incrementRank`), which returns the Wong certificate or a matrix
   of `ℬ^{d(r+1)}` of rank `> (r + 1) rk A`;
2. the constructive regularity lemma [IQS18] Lemma 4.1, which rounds the rank up and returns a nonsingular
   `(r + 1) × (r + 1)` window. It is an interface (`RoundUpOpt`, in `RegularitySpec`), to be supplied by stage S3.7;
3. the blow-up reduction [IQS18] Lemma 5.2 on the window space, repeated until the blow-up size is at most `r + 2`
   (`reduceBlowup`);
4. data reduction [IQS18] Lemma 2.1 of the blow-up coefficients into `{0, …, N}` (`reduceCoeffs`).

Blow-up matrices are kept as coefficient families `X` with `A = Σᵢ Bᵢ ⊗ Xᵢ` (`blowupMatrix`); the output of step 1 is
converted back with `coeffsOf`. The loop runs on square spaces `ℬ ≤ M(n, K)`, as in [IQS18] Thm. 1.5; a rectangular
integer family is first padded with zeros (`squarePad`, [IQS18] p. 13), and the certificate is transferred back
(`ZeroPad`).

**Invariant and the repair of slip S-2** (`M8-S0.md` §6). [IQS18] keeps "`rk A = r d` exactly, `d ≤ r + 1`", which can
fail after step 3 (the lifted matrix may have rank `> (r + 1)(r + 2)`). We keep instead `0 < d ≤ ⌊rk A / d⌋ + 1`; with
`r := ⌊rk A / d⌋` every step of the round goes through (`exit_index_mul_le` bounds the Wong path by `r + 1` for any
rank),
and the scaled rank `⌊rk A / d⌋ ≤ n` grows by at least one per round (`mainRound_spec`). So no second rounding is
needed, and the loop ends with a certificate after at most `n` increments (`mainLoop_spec`).

Main results: `ncCertificate_spec` (the certificate with `0 < d ≤ n + 1`) and `ncCertificate_castQ`, which gives exactly
the hypotheses of `exists_den_of_certificate` and `isSmallestShrunk_complex_of_certificate` (`0 < d ≤ n + m + 1`).
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module
open scoped Kronecker

/-! ### Rank of restrictions -/

section RankRestrict

variable {K : Type*} [Field K]

/-- Deleting rows: if every row index is in the range of `f` or of `f₂`, then `rk M ≤ rk M[f, :] + |α₂|`. -/
theorem rank_le_rank_submatrix_rows_add {α β α₁ α₂ : Type*} [Fintype α] [Fintype β] [Fintype α₁] [Fintype α₂]
    (M : Matrix α β K) (f : α₁ → α) (f₂ : α₂ → α) (hcover : ∀ a, (∃ x, f x = a) ∨ ∃ y, f₂ y = a) :
    M.rank ≤ (M.submatrix f id).rank + Fintype.card α₂ := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  have h : Submodule.span K (Set.range M.row) ≤ Submodule.span K (Set.range (M.submatrix f id).row) ⊔
      Submodule.span K (Set.range fun y => M.row (f₂ y)) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rcases hcover a with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨y, rfl⟩)
  calc finrank K (Submodule.span K (Set.range M.row))
      ≤ finrank K ↥(Submodule.span K (Set.range (M.submatrix f id).row) ⊔
          Submodule.span K (Set.range fun y => M.row (f₂ y))) := Submodule.finrank_mono h
    _ ≤ finrank K (Submodule.span K (Set.range (M.submatrix f id).row)) +
          finrank K (Submodule.span K (Set.range fun y => M.row (f₂ y))) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ _ := Nat.add_le_add_left (finrank_range_le_card _) _

/-- Deleting columns: if every column index is in the range of `g` or of `g₂`, then `rk M ≤ rk M[:, g] + |β₂|`. -/
theorem rank_le_rank_submatrix_cols_add {α β β₁ β₂ : Type*} [Fintype α] [Fintype β] [Fintype β₁] [Fintype β₂]
    (M : Matrix α β K) (g : β₁ → β) (g₂ : β₂ → β) (hcover : ∀ b, (∃ x, g x = b) ∨ ∃ y, g₂ y = b) :
    M.rank ≤ (M.submatrix id g).rank + Fintype.card β₂ := by
  have h := rank_le_rank_submatrix_rows_add Mᵀ g g₂ hcover
  rwa [Matrix.rank_transpose, show Mᵀ.submatrix g id = (M.submatrix id g)ᵀ from rfl, Matrix.rank_transpose] at h

/-- **[IQS18] proof of Lemma 5.2**: deleting the last block row and column of a matrix on `κ × Fin (D₀ + 1)` lowers the
rank by at most `|κ| + |λ|` ("`A` is obtained from `A''` by adding `n` rows and then `n` columns"). -/
theorem rank_le_rank_restrict_add {κ μ : Type*} [Fintype κ] [Fintype μ] {D₀ : ℕ}
    (M : Matrix (κ × Fin (D₀ + 1)) (μ × Fin (D₀ + 1)) K) :
    M.rank ≤ (M.submatrix (Prod.map id Fin.castSucc) (Prod.map id Fin.castSucc)).rank + Fintype.card κ +
      Fintype.card μ := by
  have coverκ : ∀ x : κ × Fin (D₀ + 1), (∃ y, Prod.map id Fin.castSucc y = x) ∨ ∃ z : κ, (z, Fin.last D₀) = x := by
    rintro ⟨a, j⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · exact Or.inl ⟨(a, j'), rfl⟩
    · exact Or.inr ⟨a, rfl⟩
  have coverμ : ∀ x : μ × Fin (D₀ + 1), (∃ y, Prod.map id Fin.castSucc y = x) ∨ ∃ z : μ, (z, Fin.last D₀) = x := by
    rintro ⟨a, j⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · exact Or.inl ⟨(a, j'), rfl⟩
    · exact Or.inr ⟨a, rfl⟩
  have h1 := rank_le_rank_submatrix_rows_add M (Prod.map id Fin.castSucc) (fun z : κ => (z, Fin.last D₀)) coverκ
  have h2 := rank_le_rank_submatrix_cols_add (M.submatrix (Prod.map id Fin.castSucc) id) (Prod.map id Fin.castSucc)
    (fun z : μ => (z, Fin.last D₀)) coverμ
  rw [Matrix.submatrix_submatrix] at h2
  have e : (id ∘ Prod.map (id : μ → μ) (Fin.castSucc : Fin D₀ → Fin (D₀ + 1))) = Prod.map id Fin.castSucc := rfl
  have e' : (Prod.map (id : κ → κ) (Fin.castSucc : Fin D₀ → Fin (D₀ + 1)) ∘ id) = Prod.map id Fin.castSucc := rfl
  rw [e, e'] at h2
  omega

end RankRestrict

/-! ### Coefficients of blow-up matrices -/

section Coefficients

variable {K : Type} [Field K] {p m n : ℕ}

/-- `Σᵢ Bᵢ ⊗ Xᵢ = Σ_{i,j,k} Xᵢ(j, k) (Bᵢ ⊗ E_{jk})`. -/
theorem blowupMatrix_eq_sum_smul_blowup (B : Fin p → Matrix (Fin m) (Fin n) K) {D : ℕ}
    (X : Fin p → Matrix (Fin D) (Fin D) K) :
    blowupMatrix B X = ∑ x : Fin p × Fin D × Fin D, X x.1 x.2.1 x.2.2 • blowup B D x := by
  rw [blowupMatrix, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kronecker_eq_sum_smul_blowup, Fintype.sum_prod_type]

/-- The matrix whose columns are the flattened members `Bᵢ ⊗ E_{jk}` of the blow-up family. -/
def blowupCoeffMatrix (B : Fin p → Matrix (Fin m) (Fin n) K) (D : ℕ) :
    Matrix ((Fin m × Fin D) × (Fin n × Fin D)) (Fin p × Fin D × Fin D) K :=
  Matrix.of fun ab x => blowup B D x ab.1 ab.2

/-- Coefficients of a matrix of the blow-up `ℬ^{D}`, by solving the linear system with the columns
`Bᵢ ⊗ E_{jk}` (one preimage through the maximal minor of `F`). -/
def coeffsOf [DecidableEq K] (F : MaxMinorFinder K) (B : Fin p → Matrix (Fin m) (Fin n) K) (D : ℕ)
    (M : Matrix (Fin m × Fin D) (Fin n × Fin D) K) : Fin p → Matrix (Fin D) (Fin D) K :=
  fun i => Matrix.of fun j k => F.pre (blowupCoeffMatrix B D) (fun ab => M ab.1 ab.2) (i, j, k)

/-- `coeffsOf` recovers the coefficients of every matrix of the blow-up: `Σᵢ Bᵢ ⊗ (coeffsOf M)ᵢ = M`. -/
theorem blowupMatrix_coeffsOf [DecidableEq K] (F : MaxMinorFinder K) (B : Fin p → Matrix (Fin m) (Fin n) K)
    (D : ℕ) {M : Matrix (Fin m × Fin D) (Fin n × Fin D) K}
    (hM : M ∈ Submodule.span K (Set.range (blowup B D))) : blowupMatrix B (coeffsOf F B D M) = M := by
  set vec : Matrix (Fin m × Fin D) (Fin n × Fin D) K → ((Fin m × Fin D) × (Fin n × Fin D) → K) :=
    fun M ab => M ab.1 ab.2 with hvec
  have hinj : Function.Injective vec := fun M N h => by
    ext a b
    exact congrFun h (a, b)
  have hmul : ∀ c : Fin p × Fin D × Fin D → K, blowupCoeffMatrix B D *ᵥ c = vec (∑ x, c x • blowup B D x) := by
    intro c
    funext ab
    simp only [blowupCoeffMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, hvec, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hM
  have hrange : vec M ∈ LinearMap.range (blowupCoeffMatrix B D).mulVecLin :=
    ⟨c, by rw [Matrix.mulVecLin_apply, hmul, hc]⟩
  have hpre := F.mulVec_pre hrange
  rw [hmul] at hpre
  rw [blowupMatrix_eq_sum_smul_blowup]
  exact hinj hpre

end Coefficients

/-! ### The blow-up reduction ([IQS18] Lemma 5.2, iterated) -/

section Reduction

variable {K : Type} [Field K] (RU : RoundUpOpt K) {p : ℕ}

/-- **[IQS18] Lemma 5.2, iterated** (proof of Thm. 1.5: "we use it repeatedly to get a matrix in the
`(r + 2)`-blow-up"). On the `k × k` window space `W`, while the blow-up size `D` exceeds `k + 1`, restrict the
nonsingular `Σᵢ Wᵢ ⊗ Xᵢ` to `W^{D−1}` (rank `> (D − 1)(k − 1)`) and round up with [IQS18] Lemma 4.1 to full rank. -/
def reduceBlowup {k : ℕ} (W : Fin p → Matrix (Fin k) (Fin k) K) :
    ℕ → (D : ℕ) → (Fin p → Matrix (Fin D) (Fin D) K) → Σ D', (Fin p → Matrix (Fin D') (Fin D') K)
  | 0, D, X => ⟨D, X⟩
  | _ + 1, 0, X => ⟨0, X⟩
  | fuel + 1, D₀ + 1, X =>
    if k + 1 < D₀ + 1 then
      reduceBlowup W fuel D₀ (RU.run W D₀ k fun i => (X i).submatrix Fin.castSucc Fin.castSucc).1
    else ⟨D₀ + 1, X⟩

/-- **Correctness of the blow-up reduction**: starting from a nonsingular `Σᵢ Wᵢ ⊗ Xᵢ` in `W^{D}` (rank `k D`), the
output stays nonsingular, its size is positive and at most `D`, and at most `k + 1` if the fuel is at least `D`. -/
theorem reduceBlowup_spec {k : ℕ} (hk : 0 < k) (W : Fin p → Matrix (Fin k) (Fin k) K) :
    ∀ (fuel D : ℕ) (X : Fin p → Matrix (Fin D) (Fin D) K), 0 < D → (blowupMatrix W X).rank = k * D →
      0 < (reduceBlowup RU W fuel D X).1 ∧ (reduceBlowup RU W fuel D X).1 ≤ D ∧
      (blowupMatrix W (reduceBlowup RU W fuel D X).2).rank = k * (reduceBlowup RU W fuel D X).1 ∧
      (D ≤ fuel → (reduceBlowup RU W fuel D X).1 ≤ k + 1)
  | 0, D, X, hD, hX => ⟨hD, le_rfl, hX, fun h => by omega⟩
  | _ + 1, 0, _, hD, _ => absurd hD (lt_irrefl 0)
  | fuel + 1, D₀ + 1, X, hD, hX => by
    by_cases hlt : k + 1 < D₀ + 1
    · have heq : reduceBlowup RU W (fuel + 1) (D₀ + 1) X =
          reduceBlowup RU W fuel D₀ (RU.run W D₀ k fun i => (X i).submatrix Fin.castSucc Fin.castSucc).1 := by
        rw [reduceBlowup]
        exact ite_eq_left hlt
      rw [heq]
      have hrest : (k - 1) * D₀ < (blowupMatrix W fun i => (X i).submatrix Fin.castSucc Fin.castSucc).rank := by
        have h1 := rank_le_rank_restrict_add (blowupMatrix W X)
        rw [blowupMatrix_submatrix, show (fun i => (W i).submatrix id id) = W from
          funext fun i => Matrix.submatrix_id_id (W i)] at h1
        simp only [Fintype.card_fin, hX] at h1
        rw [Nat.sub_one_mul]
        have : k * (D₀ + 1) = k * D₀ + k := by ring
        have hkD : D₀ ≤ k * D₀ := Nat.le_mul_of_pos_left D₀ hk
        omega
      have hres := RU.le_rank W D₀ k _ hrest
      have hup := Matrix.rank_le_card_height
        (blowupMatrix W (RU.run W D₀ k fun i => (X i).submatrix Fin.castSucc Fin.castSucc).1)
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hup
      obtain ⟨h1, h2, h3, h4⟩ := reduceBlowup_spec hk W fuel D₀ _ (by omega) (le_antisymm hup hres)
      exact ⟨h1, by omega, h3, fun h => h4 (by omega)⟩
    · have heq : reduceBlowup RU W (fuel + 1) (D₀ + 1) X = ⟨D₀ + 1, X⟩ := by
        rw [reduceBlowup]
        exact ite_eq_right hlt
      rw [heq]
      exact ⟨hD, le_rfl, hX, fun _ => (by omega : D₀ + 1 ≤ k + 1)⟩

end Reduction

/-! ### Data reduction of blow-up coefficients ([IQS18] Lemma 2.1) -/

section CoeffReduction

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {p m n : ℕ}

/-- The flattening `Fin p × Fin D × Fin D ≃ Fin (p (D D))` of blow-up coefficient indices. -/
def blowupFlatIdx (p D : ℕ) : Fin p × Fin D × Fin D ≃ Fin (p * (D * D)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

omit [DecidableEq K] [CharZero K] in
/-- Unflattened coefficients. -/
def unflatCoeffs {D : ℕ} (c : Fin (p * (D * D)) → K) : Fin p → Matrix (Fin D) (Fin D) K :=
  fun i => Matrix.of fun j k => c (blowupFlatIdx p D (i, j, k))

omit [DecidableEq K] [CharZero K] in
/-- Flattened coefficients. -/
def flatCoeffs {D : ℕ} (X : Fin p → Matrix (Fin D) (Fin D) K) : Fin (p * (D * D)) → K :=
  fun t => X ((blowupFlatIdx p D).symm t).1 ((blowupFlatIdx p D).symm t).2.1 ((blowupFlatIdx p D).symm t).2.2

omit [Field K] [DecidableEq K] [CharZero K] in
theorem unflatCoeffs_flatCoeffs {D : ℕ} (X : Fin p → Matrix (Fin D) (Fin D) K) : unflatCoeffs (flatCoeffs X) = X := by
  funext i
  ext j k
  simp [unflatCoeffs, flatCoeffs]

omit [DecidableEq K] [CharZero K] in
theorem sum_smul_blowup_flatIdx (B : Fin p → Matrix (Fin m) (Fin n) K) {D : ℕ} (c : Fin (p * (D * D)) → K) :
    ∑ t, c t • blowup B D ((blowupFlatIdx p D).symm t) = blowupMatrix B (unflatCoeffs c) := by
  rw [blowupMatrix_eq_sum_smul_blowup, ← (blowupFlatIdx p D).sum_comp]
  simp [unflatCoeffs]

/-- **[IQS18] Lemma 2.1 on blow-up coefficients** (proof of Thm. 1.5: "apply the size reduction procedure in Lemma 2.1
to arrange that the entries of `T_i` fall into the prescribed subset"): the coefficients of `Σᵢ Bᵢ ⊗ Xᵢ` are replaced
one at a time by natural numbers `≤ N` (the first that keeps the rank `≥ N`, tested through `F`). -/
def reduceCoeffs (F : MaxMinorFinder K) (B : Fin p → Matrix (Fin m) (Fin n) K) {D : ℕ} (N : ℕ)
    (X : Fin p → Matrix (Fin D) (Fin D) K) : Fin p → Matrix (Fin D) (Fin D) K :=
  unflatCoeffs (dataReduce (fun c => decide (N ≤ F.rk (blowupMatrix B (unflatCoeffs c))))
    ((List.range (N + 1)).map (Nat.cast : ℕ → K)) (flatCoeffs X))

/-- Correctness of the coefficient reduction: the rank stays `≥ N` and every coefficient is a natural number `≤ N`. -/
theorem reduceCoeffs_spec (F : MaxMinorFinder K) (B : Fin p → Matrix (Fin m) (Fin n) K) {D N : ℕ}
    (X : Fin p → Matrix (Fin D) (Fin D) K) (hX : N ≤ (blowupMatrix B X).rank) :
    N ≤ (blowupMatrix B (reduceCoeffs F B N X)).rank ∧
      ∀ i j k, ∃ t : ℕ, t ≤ N ∧ reduceCoeffs F B N X i j k = t := by
  have hS : N < (((List.range (N + 1)).map (Nat.cast : ℕ → K)).map id).toFinset.card := by
    rw [List.map_id, List.toFinset_card_of_nodup (List.Nodup.map Nat.cast_injective List.nodup_range),
      List.length_map, List.length_range]
    omega
  obtain ⟨hmem, hrk⟩ := dataReduce_spec (fun c => decide (N ≤ F.rk (blowupMatrix B (unflatCoeffs c))))
    ((List.range (N + 1)).map (Nat.cast : ℕ → K)) (flatCoeffs X) id
    (fun t => blowup B D ((blowupFlatIdx p D).symm t)) (r := N)
    (fun c _ => by simp only [id, sum_smul_blowup_flatIdx, decide_eq_true_eq, F.rk_eq]) hS
    (by simpa only [id, sum_smul_blowup_flatIdx, unflatCoeffs_flatCoeffs] using hX)
  refine ⟨by simpa only [id, sum_smul_blowup_flatIdx, reduceCoeffs] using hrk, fun i j k => ?_⟩
  obtain ⟨t, ht, he⟩ := List.mem_map.mp (hmem (blowupFlatIdx p D (i, j, k)))
  exact ⟨t, Nat.lt_succ_iff.mp (List.mem_range.mp ht), he.symm⟩

end CoeffReduction

/-! ### One round and the main loop ([IQS18] proof of Thm. 1.5) -/

section Loop

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (F : MaxMinorFinder K) (RU : RoundUpOpt K) {p n : ℕ}

omit [DecidableEq K] in
/-- The scalars `0, 1, …, N + 1`. -/
def natScalars (N : ℕ) : List K := (List.range (N + 2)).map Nat.cast

theorem card_natScalars (N : ℕ) : (natScalars (K := K) N).toFinset.card = N + 2 := by
  rw [natScalars, List.toFinset_card_of_nodup (List.Nodup.map Nat.cast_injective List.nodup_range),
    List.length_map, List.length_range]

omit [CharZero K] in
/-- Step 2 of a round: the coefficients of the increment in `ℬ^{d(r+1)}` (via `(ℬ^{d})^{r+1} ≅ ℬ^{d(r+1)}`). -/
def roundCoeffs (B : Fin p → Matrix (Fin n) (Fin n) K) (d r : ℕ)
    (A'' : Matrix ((Fin n × Fin d) × Fin (r + 1)) ((Fin n × Fin d) × Fin (r + 1)) K) :
    Fin p → Matrix (Fin (d * (r + 1))) (Fin (d * (r + 1))) K :=
  coeffsOf F B (d * (r + 1)) (Matrix.reindex (blowupAssoc (Fin n) d (r + 1)) (blowupAssoc (Fin n) d (r + 1)) A'')

/-- Steps 3–5 of a round: round up with an `(r + 1) × (r + 1)` window ([IQS18] Lemma 4.1), reduce the blow-up size on
the window space ([IQS18] Lemma 5.2, iterated) and reduce the coefficients ([IQS18] Lemma 2.1). -/
def roundFinish (B : Fin p → Matrix (Fin n) (Fin n) K) {D : ℕ} (r : ℕ) (X₁ : Fin p → Matrix (Fin D) (Fin D) K) :
    Σ D', (Fin p → Matrix (Fin D') (Fin D') K) :=
  match (RU.run B D (r + 1) X₁).2 with
  | some IJ =>
    ⟨(reduceBlowup RU (fun i => (B i).submatrix IJ.1 IJ.2) D D (RU.run B D (r + 1) X₁).1).1,
      reduceCoeffs F B ((r + 1) * (reduceBlowup RU (fun i => (B i).submatrix IJ.1 IJ.2) D D
        (RU.run B D (r + 1) X₁).1).1)
        (reduceBlowup RU (fun i => (B i).submatrix IJ.1 IJ.2) D D (RU.run B D (r + 1) X₁).1).2⟩
  | none => ⟨D, X₁⟩

omit [DecidableEq K] [CharZero K] in
/-- `roundFinish` once the regularity step has returned the window `(I, J)`. -/
theorem roundFinish_eq_of_window (B : Fin p → Matrix (Fin n) (Fin n) K) {D : ℕ} (r : ℕ)
    (X₁ : Fin p → Matrix (Fin D) (Fin D) K) {I J : Fin (r + 1) → Fin n}
    (hIJ : (RU.run B D (r + 1) X₁).2 = some (I, J)) :
    roundFinish F RU B r X₁ =
      ⟨(reduceBlowup RU (fun i => (B i).submatrix I J) D D (RU.run B D (r + 1) X₁).1).1,
        reduceCoeffs F B ((r + 1) * (reduceBlowup RU (fun i => (B i).submatrix I J) D D (RU.run B D (r + 1) X₁).1).1)
          (reduceBlowup RU (fun i => (B i).submatrix I J) D D (RU.run B D (r + 1) X₁).1).2⟩ := by
  unfold roundFinish
  rw [hIJ]

/-- Correctness of steps 3–5: from rank `> r D` in `ℬ^{D}`, the new blow-up size `D'` satisfies `0 < D' ≤ r + 2` and the
new matrix of `ℬ^{D'}` has rank at least `(r + 1) D'`. -/
theorem roundFinish_spec (B : Fin p → Matrix (Fin n) (Fin n) K) {D : ℕ} (hD : 0 < D) (r : ℕ)
    (X₁ : Fin p → Matrix (Fin D) (Fin D) K) (h : r * D < (blowupMatrix B X₁).rank) :
    0 < (roundFinish F RU B r X₁).1 ∧ (roundFinish F RU B r X₁).1 ≤ r + 2 ∧
      (r + 1) * (roundFinish F RU B r X₁).1 ≤ (blowupMatrix B (roundFinish F RU B r X₁).2).rank := by
  obtain ⟨I, J, hIJ, hw⟩ := RU.rank_window B D (r + 1) X₁ (by simpa using h)
  rw [roundFinish_eq_of_window F RU B r X₁ hIJ]
  obtain ⟨h1, -, h3, h4⟩ := reduceBlowup_spec RU (Nat.succ_pos r) (fun i => (B i).submatrix I J) D D _ hD hw
  have hlift : (r + 1) * (reduceBlowup RU (fun i => (B i).submatrix I J) D D (RU.run B D (r + 1) X₁).1).1 ≤
      (blowupMatrix B (reduceBlowup RU (fun i => (B i).submatrix I J) D D (RU.run B D (r + 1) X₁).1).2).rank := by
    rw [← h3, ← RoundUpOpt.window_eq]
    exact Matrix.rank_submatrix_le _ _ _
  exact ⟨h1, h4 le_rfl, (reduceCoeffs_spec F B _ hlift).1⟩

/-- The result of one round. -/
inductive RoundResult (K : Type) (p : ℕ) where
  /-- The current matrix carries the Wong certificate. -/
  | done
  /-- The next state: blow-up size and coefficients. -/
  | next (d : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) K)
  /-- Not reached under the invariant. -/
  | fail

/-- **One round of [IQS18] Thm. 1.5** on `A = Σᵢ Bᵢ ⊗ Xᵢ ∈ ℬ^{d}`, with `r = ⌊rk A / d⌋`: the rank increment
([IQS18] Thm. 5.1 with `d' = r + 1`) returns the certificate, or an increment that is rounded up and reduced. -/
def mainRound (B : Fin p → Matrix (Fin n) (Fin n) K) (d : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) K) : RoundResult K p :=
  match incrementRank F (blowupMatrix B X) (blowup B d) (F.rk (blowupMatrix B X) / d + 1)
      (natScalars ((F.rk (blowupMatrix B X) / d + 1) * F.rk (blowupMatrix B X))) with
  | .certificate _ => .done
  | .failure => .fail
  | .increment A'' =>
    .next (roundFinish F RU B (F.rk (blowupMatrix B X) / d) (roundCoeffs F B d (F.rk (blowupMatrix B X) / d) A'')).1
      (roundFinish F RU B (F.rk (blowupMatrix B X) / d) (roundCoeffs F B d (F.rk (blowupMatrix B X) / d) A'')).2

/-- **Correctness of a round** under the invariant `0 < d ≤ ⌊rk A / d⌋ + 1`: it does not fail; `done` means the Wong
certificate; `next d' X'` keeps the invariant and raises the scaled rank `⌊rk / d⌋` by at least one. -/
theorem mainRound_spec (B : Fin p → Matrix (Fin n) (Fin n) K) {d : ℕ} (X : Fin p → Matrix (Fin d) (Fin d) K)
    (hd : 0 < d) (hinv : d ≤ (blowupMatrix B X).rank / d + 1) :
    mainRound F RU B d X ≠ .fail ∧
    (mainRound F RU B d X = .done → IsWongCertificate (blowupMatrix B X) (blowup B d)) ∧
    ∀ d' X', mainRound F RU B d X = .next d' X' →
      0 < d' ∧ d' ≤ (blowupMatrix B X').rank / d' + 1 ∧
        (blowupMatrix B X).rank / d + 1 ≤ (blowupMatrix B X').rank / d' := by
  have hrk0 := F.rk_eq (blowupMatrix B X)
  unfold mainRound
  set R := F.rk (blowupMatrix B X) with hRdef
  rw [← hrk0] at hinv ⊢
  have hrd : R / d * d ≤ R := Nat.div_mul_le_self R d
  have hne := incrementRank_ne_failure F (blowupMatrix B X) (blowup B d) (d' := R / d + 1)
    (S := natScalars ((R / d + 1) * R)) (by rw [card_natScalars, ← hrk0]; omega)
    (fun ℓ hW hℓ => by
      have h1 := exit_index_mul_le (fun j => dvd_finrank_wong_blowup B (blowupMatrix B X) j) hW hℓ
      rw [← hrk0] at h1
      have h2 : ℓ - 1 ≤ R / d := (Nat.le_div_iff_mul_le hd).mpr h1
      omega)
  split
  · rename_i gens hg
    refine ⟨?_, fun _ => (incrementRank_certificate F _ _ hg).1, ?_⟩
    · intro h
      cases h
    · intro _ _ h
      cases h
  · rename_i hf
    exact absurd hf hne
  · rename_i A'' hA
    refine ⟨?_, ?_, fun d' X' h => ?_⟩
    · intro h
      cases h
    · intro h
      cases h
    cases h
    obtain ⟨hmem, hrk⟩ := incrementRank_increment F _ _ (blowupMatrix_mem_span B X) hA
    rw [← hrk0] at hrk
    have hmem' := (mem_span_blowup_blowup_iff B d (R / d + 1) A'').1 hmem
    have hX₁ := blowupMatrix_coeffsOf F B (d * (R / d + 1)) hmem'
    have hrank : R / d * (d * (R / d + 1)) < (blowupMatrix B (roundCoeffs F B d (R / d) A'')).rank := by
      rw [roundCoeffs, hX₁, Matrix.rank_reindex]
      calc R / d * (d * (R / d + 1)) = (R / d + 1) * (R / d * d) := by ring
        _ ≤ (R / d + 1) * R := Nat.mul_le_mul_left _ hrd
        _ < A''.rank := hrk
    obtain ⟨h1, h2, h3⟩ := roundFinish_spec F RU B (Nat.mul_pos hd (Nat.succ_pos _)) (R / d) _ hrank
    have h4 : R / d + 1 ≤ (blowupMatrix B (roundFinish F RU B (R / d) (roundCoeffs F B d (R / d) A'')).2).rank /
        (roundFinish F RU B (R / d) (roundCoeffs F B d (R / d) A'')).1 := (Nat.le_div_iff_mul_le h1).mpr (by linarith)
    have h5 : (roundFinish F RU B (R / d) (roundCoeffs F B d (R / d) A'')).1 ≤
        (blowupMatrix B (roundFinish F RU B (R / d) (roundCoeffs F B d (R / d) A'')).2).rank /
          (roundFinish F RU B (R / d) (roundCoeffs F B d (R / d) A'')).1 + 1 := by omega
    exact ⟨h1, h5, h4⟩

/-- The main loop: at most `fuel` rounds. -/
def mainLoop (B : Fin p → Matrix (Fin n) (Fin n) K) :
    ℕ → (d : ℕ) → (Fin p → Matrix (Fin d) (Fin d) K) → Option (Σ d, (Fin p → Matrix (Fin d) (Fin d) K))
  | 0, _, _ => none
  | fuel + 1, d, X =>
    match mainRound F RU B d X with
    | .done => some ⟨d, X⟩
    | .next d' X' => mainLoop B fuel d' X'
    | .fail => none

/-- **Termination and correctness of the main loop**: under the invariant, if `fuel + ⌊rk / d⌋ > n` the loop returns a
blow-up size `d` with `0 < d ≤ n + 1` and coefficients carrying the Wong certificate. Since `⌊rk / d⌋ ≤ n` grows by at
least one per round, at most `n` rounds return an increment. -/
theorem mainLoop_spec (B : Fin p → Matrix (Fin n) (Fin n) K) :
    ∀ (fuel d : ℕ) (X : Fin p → Matrix (Fin d) (Fin d) K), 0 < d → d ≤ (blowupMatrix B X).rank / d + 1 →
      n < fuel + (blowupMatrix B X).rank / d →
      ∃ d' X', mainLoop F RU B fuel d X = some ⟨d', X'⟩ ∧ 0 < d' ∧ d' ≤ n + 1 ∧
        IsWongCertificate (blowupMatrix B X') (blowup B d')
  | 0, d, X, hd, _, hfuel => by
    have h1 := Matrix.rank_le_card_width (blowupMatrix B X)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    have h2 : (blowupMatrix B X).rank / d ≤ n := Nat.div_le_of_le_mul (by linarith)
    omega
  | fuel + 1, d, X, hd, hinv, hfuel => by
    obtain ⟨hnf, hdone, hnext⟩ := mainRound_spec F RU B X hd hinv
    have h1 := Matrix.rank_le_card_width (blowupMatrix B X)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    have h2 : (blowupMatrix B X).rank / d ≤ n := Nat.div_le_of_le_mul (by linarith)
    cases h : mainRound F RU B d X with
    | done => exact ⟨d, X, by simp [mainLoop, h], hd, by omega, hdone h⟩
    | next d' X' =>
      obtain ⟨h3, h4, h5⟩ := hnext d' X' h
      obtain ⟨d'', X'', h6, h7⟩ := mainLoop_spec B fuel d' X' h3 h4 (by omega)
      exact ⟨d'', X'', by simp [mainLoop, h, h6], h7⟩
    | fail => exact absurd h hnf

/-- **[IQS18] Thm. 1.5** (deterministic construction of a certified maximum-rank matrix in a blow-up, from an abstract
regularity lemma): start from `0 ∈ ℬ = ℬ^{1}` and run at most `n + 1` rounds. -/
def ncCertificate (B : Fin p → Matrix (Fin n) (Fin n) K) : Option (Σ d, (Fin p → Matrix (Fin d) (Fin d) K)) :=
  mainLoop F RU B (n + 1) 1 0

/-- **Correctness of [IQS18] Thm. 1.5**: for every square family `B`, the main loop returns `d` with `0 < d ≤ n + 1` and
coefficients `X` such that `Σᵢ Bᵢ ⊗ Xᵢ` carries the Wong certificate in `ℬ^{d}`. By `RankIncrement` and `Wong`, this
matrix
has maximal rank and `(Σᵢ Bᵢ ⊗ Xᵢ)⁻¹ W∞` is the smallest shrunk subspace of `ℬ^{d}`, whose slice is that of `ℬ`. -/
theorem ncCertificate_spec (B : Fin p → Matrix (Fin n) (Fin n) K) :
    ∃ d X, ncCertificate F RU B = some ⟨d, X⟩ ∧ 0 < d ∧ d ≤ n + 1 ∧
      IsWongCertificate (blowupMatrix B X) (blowup B d) :=
  mainLoop_spec F RU B (n + 1) 1 0 Nat.one_pos (by rw [Nat.div_one]; omega) (by omega)

end Loop

/-! ### Rectangular integer families: the certificate for S2 -/

section Reindex

variable {K : Type*} [Field K] {ι m n m' n' : Type*}

/-- The blow-up of a reindexed family is the reindexed blow-up. -/
theorem blowup_reindex (e : m ≃ m') (f : n ≃ n') (A : ι → Matrix m n K) (d : ℕ) (x : ι × Fin d × Fin d) :
    blowup (fun i => Matrix.reindex e f (A i)) d x =
      Matrix.reindex (e.prodCongr (Equiv.refl (Fin d))) (f.prodCongr (Equiv.refl (Fin d))) (blowup A d x) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [blowup, Matrix.reindex_apply, Matrix.kroneckerMap_apply]

/-- The blow-up matrix of a reindexed family is the reindexed blow-up matrix. -/
theorem blowupMatrix_reindex [Fintype ι] (e : m ≃ m') (f : n ≃ n') (A : ι → Matrix m n K) {d : ℕ}
    (X : ι → Matrix (Fin d) (Fin d) K) :
    blowupMatrix (fun i => Matrix.reindex e f (A i)) X =
      Matrix.reindex (e.prodCongr (Equiv.refl (Fin d))) (f.prodCongr (Equiv.refl (Fin d))) (blowupMatrix A X) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [blowupMatrix, Matrix.reindex_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply]

/-- Blow-up certificates are invariant under reindexing the family. -/
theorem isWongCertificate_blowup_reindex_iff [Fintype ι] [Fintype n] [Fintype n'] (e : m ≃ m') (f : n ≃ n')
    (A : ι → Matrix m n K) {d : ℕ} (X : ι → Matrix (Fin d) (Fin d) K) :
    IsWongCertificate (blowupMatrix (fun i => Matrix.reindex e f (A i)) X)
        (blowup (fun i => Matrix.reindex e f (A i)) d) ↔
      IsWongCertificate (blowupMatrix A X) (blowup A d) := by
  rw [blowupMatrix_reindex, show blowup (fun i => Matrix.reindex e f (A i)) d = fun x =>
      Matrix.reindex (e.prodCongr (Equiv.refl (Fin d))) (f.prodCongr (Equiv.refl (Fin d))) (blowup A d x) from
    funext (blowup_reindex e f A d)]
  exact isWongCertificate_reindex_iff _ _

end Reindex

section Rectangular

variable {p m n : ℕ}

/-- The square family on which the main loop runs for a rectangular integer family `A` of `m × n` matrices: zero padding
to `(m ⊕ n) × (n ⊕ m)` ([IQS18] p. 13) and reindexing to `Fin (m + n)`. -/
def squarePad (A : Fin p → Matrix (Fin m) (Fin n) ℤ) : Fin p → Matrix (Fin (m + n)) (Fin (m + n)) ℚ :=
  fun g => Matrix.reindex finSumFinEquiv (finSumFinEquiv.trans (finCongr (Nat.add_comm n m)))
    (padMatrix (Fin n) (Fin m) (castQ A g))

/-- **The certificate for S2** ([IQS18] Thm. 1.5 for a rectangular integer family, after zero padding): for every
integer
family `A` of `m × n` matrices, the main loop on `squarePad A` returns `d` and rational `X` with `0 < d ≤ n + m + 1` and
the Wong certificate for `Σᵢ Aᵢ ⊗ Xᵢ` in the blow-up of `A` itself. These are the hypotheses of
`exists_den_of_certificate` and `isSmallestShrunk_complex_of_certificate`. -/
theorem ncCertificate_castQ (F : MaxMinorFinder ℚ) (RU : RoundUpOpt ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) :
    ∃ d X, ncCertificate F RU (squarePad A) = some ⟨d, X⟩ ∧ 0 < d ∧ d ≤ n + m + 1 ∧
      IsWongCertificate (blowupMatrix (castQ A) X) (blowup (castQ A) d) := by
  obtain ⟨d, X, h1, h2, h3, h4⟩ := ncCertificate_spec F RU (squarePad A)
  refine ⟨d, X, h1, h2, by omega, ?_⟩
  have h5 := (isWongCertificate_blowup_reindex_iff _ _ (fun g => padMatrix (Fin n) (Fin m) (castQ A g)) X).1 h4
  exact (isWongCertificate_blowup_padMatrix_iff (castQ A) X).1 h5

end Rectangular

end ShortestVectorLIP.ShrunkSubspace
