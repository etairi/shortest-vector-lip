import ShortestVectorLIP.Algorithm.Oracles
import ShortestVectorLIP.WordRAM.OracleContracts
import ShortestVectorLIP.ShrunkSubspace.IQS.MainLoop
import ShortestVectorLIP.ShrunkSubspace.IQS.BareissFinder
import ShortestVectorLIP.ShrunkSubspace.IQS.Regularity

/-!
# The [FSG23] shrunk-subspace oracle from [IQS18] Thm. 1.5

The cited algorithm of Lemma 7 ([FSG23, Thms. 3.14–3.15], RoundSubspaces) enters the formalization as the oracle
structure `Algorithm.ShrunkSubspaceOracle` (`Algorithm/Oracles.lean`): for integer `m × n` matrices `A₁, …, A_p`, a
rational `n × n` matrix whose columns span, over `ℂ`, the smallest subspace `U` maximizing `dim U − dim A(U)`, which is
symmetric and idempotent (the orthogonal projector onto `U`) and whose entries have a common denominator
`e^{O(n⁵ log(Mn))}` ([FSG23, Thm. 3.14]). This module implements it with the deterministic construction of [IQS18]
Thm. 1.5 (`ShrunkSubspace.ncCertificate`), which is parametric in the constructive regularity lemma [IQS18] Lemma 4.1
(`ShrunkSubspace.RoundUp`). Once a `RoundUpOpt ℚ` is supplied, `ShrunkSubspaceOracle` is therefore no longer a hypothesis
of Level F.

## The function

`iqsShrunkRun RU A`, with the Bareiss maximal-minor finder `F = MaxMinorFinder.bareiss`:

1. the main loop of [IQS18] Thm. 1.5 on the zero-padded square family, `ncCertificate F RU (squarePad A)`, returns a
   blow-up size `d > 0` and rational coefficients `X` such that `A₀ = Σᵢ Aᵢ ⊗ Xᵢ` carries the Wong certificate
   `W∞ ⊆ im A₀` in the blow-up `𝒜^{d}` (`ncCertificate_castQ`);
2. the rank-increment step `incrementRank F A₀ 𝒜^{d}` ([IQS17] Algorithm 2, lines 1–8) then takes its certificate
   branch (`exists_incrementRank_eq_certificate_iff`), whose list spans `A₀⁻¹ W∞` (`incrementRank_certificate`);
3. the slices `w ↦ w(·, 0)` of these vectors span the smallest shrunk subspace `U₀` of the family over `ℚ` ([FSG23]
   Lemmas 6.3, 6.5 and 6.6: `slice_comap_wongLimit_blowupMatrix_eq_map_sliceMap`,
   `isSmallestShrunk_slice_of_certificate`);
4. the columns of a nonsingular maximal minor of the matrix with these columns form a basis `B` of `U₀`
   (`iqsBasisMatrix`, the vectors of `F.basisList`);
5. the output is the orthogonal projector `B (BᵀB)⁻¹ Bᵀ` onto `U₀`, computed as `det(BᵀB)⁻¹ · B adj(BᵀB) Bᵀ`
   (`iqsProjMatrix`, equal to `ShrunkSubspace.projMatrix`, whose matrix inverse is not computable).

The branches in which step 1 or step 2 fails are unreachable; they output `0` and `[]`.

## Main results

* `iqsShrunkSubspaceOracleOf RU : ShrunkSubspaceOracle`: `spec` (over `ℂ`) from
  `isSmallestShrunk_complex_of_certificate`, `symm` and `idem` from `projMatrix_transpose` and `projMatrix_mul_self`,
  and `den` with `c = 86` from `exists_den_of_certificate` ([FSG23] Thm. 3.14).
* `iqsShrunkSubspaceOracleOf_run_size`: the output-size bound of the word-RAM contract
  `WordRAM.ShrunkSubspaceCode.run_size` with `c = 8`:
  `ratMatSize (run A) ≤ citedPolyBound 8 (intMatFamilySize A) = (8 (s + 1))⁸`, `s = intMatFamilySize A`. The entries
  of a symmetric idempotent rational matrix lie in `[−1, 1]` (`iqs_abs_apply_le_one`), so numerators are bounded by
  denominators, which divide the bound `D ≤ 2^E` of `den` at `M = 2ˢ` (every entry of `A` is below `2ˢ`), with
  `E = 86 (n + m + 1)⁵ (⌊log₂ ((2ˢ + 1)(n + m + 1))⌋ + 1) ≤ 172 (s + 1)⁶`. Hence every entry has at most `2 (E + 1)`
  bits, and `ratMatSize (run A) ≤ 2n + n² · 2 (E + 1) ≤ 348 (s + 1)⁸`.

## References

* [FSG23] C. Franks, T. Soma, M. X. Goemans, *Shrunk subspaces via operator Sinkhorn iteration*, 34th SODA (2023),
  1655–1668 (theorem numbers of the full version).
* [IQS17] G. Ivanyos, Y. Qiao, K. V. Subrahmanyam, *Non-commutative Edmonds' problem and matrix semi-invariants*,
  arXiv:1508.00690v2.
* [IQS18] G. Ivanyos, Y. Qiao, K. V. Subrahmanyam, *Constructive non-commutative rank computation is in deterministic
  polynomial time*, arXiv:1512.03531v6.
-/

namespace ShortestVectorLIP.Algorithm

open Matrix ShortestVectorLIP.WordRAM
open ShortestVectorLIP.ShrunkSubspace hiding IsSmallestShrunk shrinkage matImage

/-! ### Linear independence of the columns of a nonsingular minor -/

/-- **The columns of a nonsingular minor are linearly independent**: if `M[I, J]` is nonsingular, the columns `J` of
`M` are linearly independent (a vanishing combination of them vanishes on the rows `I`). -/
theorem iqs_linearIndependent_col_submatrix {K : Type*} [Field K] {m n : Type*} [Fintype n] {r : ℕ}
    (M : Matrix m n K) (I : Fin r → m) (J : Fin r → n) (hS : (M.submatrix I J).det ≠ 0) :
    LinearIndependent K (M.submatrix id J).col := by
  rw [← Matrix.mulVec_injective_iff]
  intro c c' h
  have h' : M.submatrix id J *ᵥ (c - c') = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  have h'' : M.submatrix I J *ᵥ (c - c') = 0 := funext fun l => congrFun h' (I l)
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hS h'')

/-! ### A basis of the span of a list -/

section Basis

variable {K : Type} [Field K] (F : MaxMinorFinder K) {n : ℕ}

/-- **A basis of the span of a list of vectors**: the columns of the matrix with columns `L` at the columns of the
nonsingular maximal minor found by `F` (the vectors of `F.basisList L`). -/
def iqsBasisMatrix (L : List (Fin n → K)) : Matrix (Fin n) (Fin (F.find (MaxMinorFinder.colMatrix L)).size) K :=
  (MaxMinorFinder.colMatrix L).submatrix id (F.find (MaxMinorFinder.colMatrix L)).cols

/-- The columns of `iqsBasisMatrix F L` are linearly independent. -/
theorem linearIndependent_iqsBasisMatrix (L : List (Fin n → K)) : LinearIndependent K (iqsBasisMatrix F L).col :=
  iqs_linearIndependent_col_submatrix _ _ _ (F.spec _).1

/-- The columns of `iqsBasisMatrix F L` span the span of `L`. -/
theorem span_iqsBasisMatrix (L : List (Fin n → K)) :
    Submodule.span K (Set.range (iqsBasisMatrix F L).col) = Submodule.span K {v | v ∈ L} := by
  rw [← Matrix.range_mulVecLin, iqsBasisMatrix, range_submatrix_cols_eq _ _ _ (F.spec _).1 (F.spec _).2,
    Matrix.range_mulVecLin]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_range, List.mem_iff_get]
  rfl

end Basis

/-! ### A computable orthogonal projector -/

section Projector

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- **The orthogonal projector onto the column space of `B`, computably**: `det(BᵀB)⁻¹ · B adj(BᵀB) Bᵀ`. -/
def iqsProjMatrix (B : Matrix n k ℚ) : Matrix n n ℚ :=
  (Bᵀ * B).det⁻¹ • (B * (Bᵀ * B).adjugate * Bᵀ)

/-- `iqsProjMatrix B` is `projMatrix B = B (BᵀB)⁻¹ Bᵀ` (`M⁻¹ = det(M)⁻¹ adj(M)` over a field). -/
theorem iqsProjMatrix_eq_projMatrix (B : Matrix n k ℚ) : iqsProjMatrix B = projMatrix B := by
  rw [iqsProjMatrix, projMatrix, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_mul]

end Projector

/-! ### The oracle function -/

section Oracle

variable {p m n : ℕ}

/-- The certificate branch of the rank-increment step ([IQS17] Algorithm 2, lines 1–8) on `A₀ = Σᵢ Aᵢ ⊗ Xᵢ` in the
blow-up `𝒜^{d}`: its spanning list of `A₀⁻¹ W∞`, or `[]` if the certificate fails (unreachable). -/
def iqsCertGens (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) : List (Fin n × Fin d → ℚ) :=
  match incrementRank F (blowupMatrix (castQ A) X) (blowup (castQ A) d) 1 [] with
  | .certificate gens => gens
  | _ => []

/-- The output on a certificate `X` in blow-up size `d + 1`: the orthogonal projector onto the span of the slices
`w(·, 0)` of the spanning vectors of `A₀⁻¹ W∞`. -/
def iqsProjOfCert (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    (X : Fin p → Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  iqsProjMatrix (iqsBasisMatrix F ((iqsCertGens F A X).map (sliceMap (K := ℚ) (n := Fin n) (0 : Fin (d + 1)))))

/-- **The function of the [IQS18]-based shrunk-subspace oracle**: the certificate of [IQS18] Thm. 1.5 on the
zero-padded family (`ncCertificate`, with the Bareiss finder), then `iqsProjOfCert`; `0` in the unreachable branches. -/
def iqsShrunkRun (RU : RoundUpOpt ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  match ncCertificate MaxMinorFinder.bareiss RU (squarePad A) with
  | some ⟨_ + 1, X⟩ => iqsProjOfCert MaxMinorFinder.bareiss A X
  | _ => 0

/-- `iqsCertGens` on a certificate branch returns its list. -/
theorem iqsCertGens_eq (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) {gens : List (Fin n × Fin d → ℚ)}
    (h : incrementRank F (blowupMatrix (castQ A) X) (blowup (castQ A) d) 1 [] = .certificate gens) :
    iqsCertGens F A X = gens := by
  unfold iqsCertGens
  rw [h]

/-- **Correctness on a certificate.** If `Σᵢ Aᵢ ⊗ Xᵢ` carries the Wong certificate in the blow-up of size `d + 1`,
then `iqsProjOfCert F A X` is symmetric and idempotent, and its columns span the smallest shrunk subspace of the
family over `ℚ`. -/
theorem iqsProjOfCert_spec (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    (X : Fin p → Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ)
    (hc : IsWongCertificate (blowupMatrix (castQ A) X) (blowup (castQ A) (d + 1))) :
    (iqsProjOfCert F A X)ᵀ = iqsProjOfCert F A X ∧
      iqsProjOfCert F A X * iqsProjOfCert F A X = iqsProjOfCert F A X ∧
      ShrunkSubspace.IsSmallestShrunk (castQ A)
        (Submodule.span ℚ (Set.range fun j => fun i => iqsProjOfCert F A X i j)) := by
  obtain ⟨gens, hg⟩ := (exists_incrementRank_eq_certificate_iff F (blowupMatrix (castQ A) X)
    (blowup (castQ A) (d + 1)) (d' := 1) (S := [])).2 hc
  have hspan := (incrementRank_certificate F _ _ hg).2
  set L := (iqsCertGens F A X).map (sliceMap (K := ℚ) (n := Fin n) (0 : Fin (d + 1))) with hL
  have hP : iqsProjOfCert F A X = projMatrix (iqsBasisMatrix F L) := iqsProjMatrix_eq_projMatrix _
  have hLspan : Submodule.span ℚ {v | v ∈ L} =
      slice ((wongLimit (blowupMatrix (castQ A) X) (blowup (castQ A) (d + 1))).comap
        (blowupMatrix (castQ A) X).mulVecLin) := by
    rw [hL, iqsCertGens_eq F A X hg, listSpan_map, hspan]
    exact (slice_comap_wongLimit_blowupMatrix_eq_map_sliceMap hc 0).symm
  refine ⟨by rw [hP]; exact projMatrix_transpose _, by rw [hP]; exact projMatrix_mul_self _, ?_⟩
  have e : Submodule.span ℚ (Set.range fun j => fun i => iqsProjOfCert F A X i j) =
      slice ((wongLimit (blowupMatrix (castQ A) X) (blowup (castQ A) (d + 1))).comap
        (blowupMatrix (castQ A) X).mulVecLin) := by
    rw [hP]
    change Submodule.span ℚ (Set.range (projMatrix (iqsBasisMatrix F L)).col) = _
    rw [span_cols_projMatrix (linearIndependent_iqsBasisMatrix F L), span_iqsBasisMatrix, hLspan]
  rw [e]
  exact isSmallestShrunk_slice_of_certificate (Nat.succ_pos d) X hc

/-- **The oracle function on a certificate**: `iqsShrunkRun RU A` is `iqsProjOfCert` on the certificate `X` of
[IQS18] Thm. 1.5, in a blow-up of size `d + 1 ≤ n + m + 1`. -/
theorem iqsShrunkRun_eq (RU : RoundUpOpt ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) :
    ∃ (d : ℕ) (X : Fin p → Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ), d + 1 ≤ n + m + 1 ∧
      IsWongCertificate (blowupMatrix (castQ A) X) (blowup (castQ A) (d + 1)) ∧
      iqsShrunkRun RU A = iqsProjOfCert MaxMinorFinder.bareiss A X := by
  obtain ⟨d, X, h1, h2, h3, h4⟩ := ncCertificate_castQ MaxMinorFinder.bareiss RU A
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h2.ne'
  refine ⟨d, X, h3, h4, ?_⟩
  unfold iqsShrunkRun
  rw [h1]

/-- The output is symmetric. -/
theorem iqsShrunkRun_transpose (RU : RoundUpOpt ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) :
    (iqsShrunkRun RU A)ᵀ = iqsShrunkRun RU A := by
  obtain ⟨d, X, -, hc, he⟩ := iqsShrunkRun_eq RU A
  rw [he]
  exact (iqsProjOfCert_spec _ A X hc).1

/-- The output is idempotent. -/
theorem iqsShrunkRun_mul_self (RU : RoundUpOpt ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) :
    iqsShrunkRun RU A * iqsShrunkRun RU A = iqsShrunkRun RU A := by
  obtain ⟨d, X, -, hc, he⟩ := iqsShrunkRun_eq RU A
  rw [he]
  exact (iqsProjOfCert_spec _ A X hc).2.1

/-- **`spec` over `ℂ`**: the columns of the output span the smallest shrunk subspace of the family over `ℂ`
([FSG23] Lemmas 6.3 and 6.6, transferred to `ℂ`: `isSmallestShrunk_complex_of_certificate`). -/
theorem iqsShrunkRun_spec (RU : RoundUpOpt ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) :
    Algorithm.IsSmallestShrunk (fun i => (A i).map (Int.cast : ℤ → ℂ))
      (Submodule.span ℂ (Set.range fun j => fun i => ((iqsShrunkRun RU A i j : ℚ) : ℂ))) := by
  obtain ⟨d, X, -, hc, he⟩ := iqsShrunkRun_eq RU A
  rw [he]
  exact isSmallestShrunk_complex_of_certificate A (Nat.succ_pos d) X hc _ (iqsProjOfCert_spec _ A X hc).2.2

/-- **`den`** ([FSG23] Thm. 3.14, with `c = 86`): for entries of `A` bounded by `M`, the entries of the output have a
common denominator `D ≤ 2 ^ (86 (n + m + 1)⁵ (⌊log₂ ((M + 1)(n + m + 1))⌋ + 1))` (`exists_den_of_certificate`). -/
theorem iqsShrunkRun_den (RU : RoundUpOpt ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) (M : ℕ)
    (hM : ∀ g i j, |A g i j| ≤ M) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (86 * (n + m + 1) ^ 5 * (Nat.log 2 ((M + 1) * (n + m + 1)) + 1)) ∧
      ∀ i j, (iqsShrunkRun RU A i j).den ∣ D := by
  obtain ⟨d, X, hdS, hc, he⟩ := iqsShrunkRun_eq RU A
  obtain ⟨hs, hi, hP⟩ := iqsProjOfCert_spec MaxMinorFinder.bareiss A X hc
  rw [he]
  exact exists_den_of_certificate A hM (Nat.succ_pos d) hdS X hc _ hs hi hP

end Oracle

/-- **The [IQS18]-based shrunk-subspace oracle** ([FSG23, Thms. 3.14–3.15] implemented by [IQS18] Thm. 1.5, for a
given constructive regularity lemma `RU`, [IQS18] Lemma 4.1): the orthogonal projector onto the smallest shrunk
subspace, with the denominator bound of [FSG23, Thm. 3.14] for `c = 86`. -/
def iqsShrunkSubspaceOracleOf (RU : RoundUpOpt ℚ) : ShrunkSubspaceOracle where
  run A := iqsShrunkRun RU A
  spec A := iqsShrunkRun_spec RU A
  symm A := iqsShrunkRun_transpose RU A
  idem A := iqsShrunkRun_mul_self RU A
  c := 86
  den A M hM := iqsShrunkRun_den RU A M hM

/-- The function of `iqsShrunkSubspaceOracleOf RU` is `iqsShrunkRun RU`. -/
theorem iqsShrunkSubspaceOracleOf_run (RU : RoundUpOpt ℚ) {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ) :
    (iqsShrunkSubspaceOracleOf RU).run A = iqsShrunkRun RU A := rfl

/-- The constant of the denominator bound of `iqsShrunkSubspaceOracleOf RU` is `86`. -/
theorem iqsShrunkSubspaceOracleOf_c (RU : RoundUpOpt ℚ) : (iqsShrunkSubspaceOracleOf RU).c = 86 := rfl

/-! ### The output size -/

/-- **Entries of an orthogonal projector.** A symmetric idempotent rational matrix has entries of absolute value at
most `1`: `Pᵢᵢ = Σₖ Pᵢₖ² ≥ Pᵢᵢ²` and `Pᵢⱼ² ≤ Pᵢᵢ`. -/
theorem iqs_abs_apply_le_one {N : ℕ} {P : Matrix (Fin N) (Fin N) ℚ} (hs : Pᵀ = P) (hi : P * P = P)
    (i j : Fin N) : |P i j| ≤ 1 := by
  have hsym : ∀ a b, P b a = P a b := fun a b => by
    have := congrFun (congrFun hs a) b
    simpa [Matrix.transpose_apply] using this
  have hdiag : P i i = ∑ k, P i k ^ 2 := by
    have := congrFun (congrFun hi i) i
    rw [Matrix.mul_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [hsym k i, sq]
  have hle : P i j ^ 2 ≤ P i i := by
    rw [hdiag]
    exact Finset.single_le_sum (f := fun k => P i k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have hii : P i i ^ 2 ≤ P i i := by
    have := Finset.single_le_sum (f := fun k => P i k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← hdiag] at this
    exact this
  have h1 : P i i ≤ 1 := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have h2 : P i j ^ 2 ≤ 1 := hle.trans h1
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (P i j - 1), sq_nonneg (P i j + 1)]

/-- A rational of absolute value at most `1` has `|num| ≤ den`. -/
theorem iqs_natAbs_num_le_den {q : ℚ} (h : |q| ≤ 1) : q.num.natAbs ≤ q.den := by
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have h1 : ((q.num.natAbs : ℤ) : ℚ) = |q| * q.den := by
    rw [Int.natCast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, abs_of_pos hd]
  have h2 : ((q.num.natAbs : ℤ) : ℚ) ≤ (q.den : ℚ) := by
    rw [h1]
    nlinarith [abs_nonneg q]
  exact_mod_cast h2

/-- A rational with `|q| ≤ 1` and denominator at most `2^E` has at most `2 (E + 1)` bits. -/
theorem iqs_ratBits_le {q : ℚ} {E : ℕ} (h : |q| ≤ 1) (hd : q.den ≤ 2 ^ E) : ratBits q ≤ 2 * (E + 1) := by
  have hn : q.num.natAbs ≤ 2 ^ E := (iqs_natAbs_num_le_den h).trans hd
  have l1 : Nat.log 2 q.num.natAbs ≤ E := (Nat.log_mono_right hn).trans (Nat.log_pow (by norm_num) E).le
  have l2 : Nat.log 2 q.den ≤ E := (Nat.log_mono_right hd).trans (Nat.log_pow (by norm_num) E).le
  unfold ratBits
  omega

/-- The size of an `N × N` rational matrix with entries in `[−1, 1]` and denominators at most `2^E`. -/
theorem iqs_ratMatSize_le {N E : ℕ} {P : Matrix (Fin N) (Fin N) ℚ} (h : ∀ i j, |P i j| ≤ 1)
    (hd : ∀ i j, (P i j).den ≤ 2 ^ E) : ratMatSize P ≤ N + N + N * (N * (2 * (E + 1))) := by
  unfold ratMatSize
  have : ∑ i, ∑ j, ratBits (P i j) ≤ ∑ _i : Fin N, ∑ _j : Fin N, 2 * (E + 1) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => iqs_ratBits_le (h i j) (hd i j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-- Every entry of an integer family is at most `2^s` in absolute value, `s = intMatFamilySize A`. -/
theorem iqs_abs_le_two_pow_intMatFamilySize {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ) (g : Fin p)
    (i : Fin m) (j : Fin n) : |A g i j| ≤ ((2 ^ intMatFamilySize A : ℕ) : ℤ) := by
  have h1 : intBitSize (A g i j) ≤ intMatFamilySize A := by
    have a1 : intBitSize (A g i j) ≤ ∑ j', intBitSize (A g i j') :=
      Finset.single_le_sum (f := fun j' => intBitSize (A g i j')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have a2 : ∑ j', intBitSize (A g i j') ≤ ∑ i', ∑ j', intBitSize (A g i' j') :=
      Finset.single_le_sum (f := fun i' => ∑ j', intBitSize (A g i' j')) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have a3 : ∑ i', ∑ j', intBitSize (A g i' j') ≤ ∑ g', ∑ i', ∑ j', intBitSize (A g' i' j') :=
      Finset.single_le_sum (f := fun g' => ∑ i', ∑ j', intBitSize (A g' i' j')) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ g)
    unfold intMatFamilySize
    omega
  have h2 : (A g i j).natAbs < 2 ^ intBitSize (A g i j) := Nat.lt_pow_succ_log_self one_lt_two _
  have h3 : (A g i j).natAbs ≤ 2 ^ intMatFamilySize A := h2.le.trans (Nat.pow_le_pow_right (by norm_num) h1)
  rw [← Int.natCast_natAbs]
  exact_mod_cast h3

/-- The arithmetic of the size bound: with `n + m + 1 ≤ s + 1` and
`E = 86 (n + m + 1)⁵ (⌊log₂ ((2ˢ + 1)(n + m + 1))⌋ + 1)`, `2n + n² · 2 (E + 1) ≤ (8 (s + 1))⁸`. -/
theorem iqs_size_arith {n m s : ℕ} (hn : n + m + 1 ≤ s + 1) :
    n + n + n * (n * (2 * (86 * (n + m + 1) ^ 5 * (Nat.log 2 ((2 ^ s + 1) * (n + m + 1)) + 1) + 1))) ≤
      (8 * (s + 1)) ^ 8 := by
  have hlog : Nat.log 2 ((2 ^ s + 1) * (n + m + 1)) + 1 ≤ 2 * (s + 1) := by
    have h1 : 2 ^ s + 1 ≤ 2 ^ (s + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := s)
      omega
    have h2 : n + m + 1 ≤ 2 ^ s := by
      have : s < 2 ^ s := Nat.lt_two_pow_self
      omega
    have h3 : (2 ^ s + 1) * (n + m + 1) ≤ 2 ^ (2 * s + 1) := by
      calc (2 ^ s + 1) * (n + m + 1) ≤ 2 ^ (s + 1) * 2 ^ s := Nat.mul_le_mul h1 h2
        _ = 2 ^ (2 * s + 1) := by rw [← pow_add]; ring_nf
    have h4 := (Nat.log_mono_right (b := 2) h3).trans (Nat.log_pow (by norm_num) (2 * s + 1)).le
    omega
  set E := 86 * (n + m + 1) ^ 5 * (Nat.log 2 ((2 ^ s + 1) * (n + m + 1)) + 1) with hEdef
  have hE : E ≤ 172 * (s + 1) ^ 6 := by
    calc E ≤ 86 * (s + 1) ^ 5 * (2 * (s + 1)) := by
          rw [hEdef]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 86 (Nat.pow_le_pow_left hn 5)) hlog
      _ = 172 * (s + 1) ^ 6 := by ring
  have h6 : 1 ≤ (s + 1) ^ 6 := Nat.one_le_pow _ _ (Nat.succ_pos s)
  have hE2 : 2 * (E + 1) ≤ 346 * (s + 1) ^ 6 := by omega
  have hnt : n ≤ s + 1 := by omega
  have hmain : n * (n * (2 * (E + 1))) ≤ (s + 1) * ((s + 1) * (346 * (s + 1) ^ 6)) :=
    Nat.mul_le_mul hnt (Nat.mul_le_mul hnt hE2)
  have h8 : (s + 1) * ((s + 1) * (346 * (s + 1) ^ 6)) = 346 * (s + 1) ^ 8 := by ring
  have hst : s + 1 ≤ (s + 1) ^ 8 := Nat.le_self_pow (by norm_num) (s + 1)
  have h88 : (8 * (s + 1)) ^ 8 = 16777216 * (s + 1) ^ 8 := by ring
  omega

/-- **The output-size bound of the [IQS18]-based oracle** (`WordRAM.ShrunkSubspaceCode.run_size` with `c = 8`): for
every integer family `A`, `ratMatSize (run A) ≤ (8 (intMatFamilySize A + 1))⁸`. -/
theorem iqsShrunkSubspaceOracleOf_run_size (RU : RoundUpOpt ℚ) {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ) :
    ratMatSize ((iqsShrunkSubspaceOracleOf RU).run A) ≤ citedPolyBound 8 (intMatFamilySize A) := by
  rw [iqsShrunkSubspaceOracleOf_run, citedPolyBound]
  obtain ⟨D, hD0, hDle, hdvd⟩ := iqsShrunkRun_den RU A (2 ^ intMatFamilySize A)
    (iqs_abs_le_two_pow_intMatFamilySize A)
  have hden : ∀ i j, (iqsShrunkRun RU A i j).den ≤
      2 ^ (86 * (n + m + 1) ^ 5 * (Nat.log 2 ((2 ^ intMatFamilySize A + 1) * (n + m + 1)) + 1)) :=
    fun i j => (Nat.le_of_dvd hD0 (hdvd i j)).trans hDle
  have habs : ∀ i j, |iqsShrunkRun RU A i j| ≤ 1 :=
    iqs_abs_apply_le_one (iqsShrunkRun_transpose RU A) (iqsShrunkRun_mul_self RU A)
  have hn : n + m + 1 ≤ intMatFamilySize A + 1 := by
    unfold intMatFamilySize
    omega
  exact (iqs_ratMatSize_le habs hden).trans (iqs_size_arith hn)

/-- **The concrete Level-F shrunk-subspace oracle**: `iqsShrunkSubspaceOracleOf` with the constructive regularity lemma
`iqsRoundUpOpt MaxMinorFinder.bareiss` ([IQS18] Lemma 4.1, `IQS/Regularity.lean`). -/
def iqsShrunkSubspaceOracle : ShrunkSubspaceOracle :=
  iqsShrunkSubspaceOracleOf (iqsRoundUpOpt MaxMinorFinder.bareiss)

theorem iqsShrunkSubspaceOracle_c : iqsShrunkSubspaceOracle.c = 86 := rfl

/-- The output size bound of the concrete oracle, in the form of `ShrunkSubspaceCode.run_size`. -/
theorem iqsShrunkSubspaceOracle_run_size {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℤ) :
    ratMatSize (iqsShrunkSubspaceOracle.run A) ≤ citedPolyBound 8 (intMatFamilySize A) :=
  iqsShrunkSubspaceOracleOf_run_size _ A

end ShortestVectorLIP.Algorithm
