import ShortestVectorLIP.ShrunkSubspace.IQS.BoundsGapLinAlg
import ShortestVectorLIP.Algorithm.ShrunkIQS

/-!
# Bit-length bounds for the final step of the IQS oracle (stage S5.9a, part 2)

The [IQS18]-based shrunk-subspace oracle `Algorithm.iqsShrunkRun` ends with a step that the S3.9 bounds do not cover
(plan §7.3, item 1): on the certificate `X` returned by the main loop on `squarePad A`, it runs the rank increment on
the **rectangular** family `castQ A` (`Algorithm.iqsCertGens`: `incrementRank F (Σᵢ Aᵢ ⊗ Xᵢ) 𝒜^{d} 1 []`), takes the
slices `w ↦ w(·, 0)` of the certificate list, selects a basis of their span (`F.basisList`, the columns of
`Algorithm.iqsBasisMatrix`) and outputs the orthogonal projector onto it, which the word-RAM code computes with `ProjW`
(plan CV5). This file bounds every number of this step polynomially in `s = intMatFamilySize A`.

The Wong phase of the rank increment is bounded once and for all, for any integer matrix `A₀` and integer family `𝒜`
with entries at most `2 ^ iqsEntryExp s` on index types of size at most `(s + 1)²` (`iqsWongPhase_bits`,
`iqsWongPhase_path_bits`, `iqsWongPhase_bareiss_bits`); this covers both the rounds of the main loop (Track A's
`iqsRound_wong_bits` is the special case `A₀ = Σᵢ (squarePad A)ᵢ ⊗ Xᵢ`) and the final step. Beyond Track A's list it
bounds the **partial sums** of the matrix-vector products of the Wong phase (`M♯ w`, `A₀ (M♯ w)`, `𝒜_z u` and the
product `M♯ A₀` of the kernel vectors), over any set of indices, by `BoundsGapLinAlg`'s
`ratHeightLE_sum_mul_of_hasCommonDen`.

## Main results

With `s = intMatFamilySize A`, a state `(d, X)` satisfying the round invariant `MainLoopInv (squarePad A) d X` (the
output of `ncCertificate` does: `mainLoopInv_of_ncCertificate_eq_some`), `A₀ = Σᵢ (castQ A)ᵢ ⊗ Xᵢ` and the family
`𝒜^{d} = blowup (castQ A) d`, every number below has bit size at most `iqsRoundBits s = 256 (s + 1)¹³`:

* `iqsFinal_params`, `iqsFinal_entry_bits`: the entries of `castQ A`, `X`, `A₀` and the members of `𝒜^{d}`;
* `iqsFinal_wong_bits`: the whole Wong phase on `(A₀, 𝒜^{d})` (the lists `pathMapGens cs (wongGens i)`, the numbers of
  the membership tests, the preimages and kernel vectors and their images, `wongSpanList`, `δ`, `A₀♯`, the certificate
  list) and the partial sums of its matrix-vector products;
* `iqsFinal_bareiss_bits`: every number stored by the Bareiss finder on `A₀`, on `colMatrix (wongSpanList k)` and on
  the path matrix `C' = pathPencil 𝒜^{d} cs 1` (the only matrices of the exit branch, since the search list is `[]`),
  and the entries of `C'`;
* `iqsFinal_minorData_bits`: the row multipliers of `A₀` are `1`, and the minor `S` of `A₀`, `adj S` and `S⁻¹`;
* `iqsFinal_slice_bits`: the certificate list `Algorithm.iqsCertGens`, its slices, every number stored by the Bareiss
  finder on their `colMatrix`, the basis vectors `F.basisList L` (at most `n` of them) and the entries of
  `Algorithm.iqsBasisMatrix`, and the entries of the identity Gram matrix and of the unit vectors `e_j`: these are all
  the inputs of `ProjW(1, V, e_j)` (its hypotheses `hGb`, `hVb`, `hub` with `β = iqsRoundBits s`; its internal numbers
  are bounded in terms of `β` by `Proj.sizes_form`, `Proj.sizes_projCoeffs` and `Proj.sizes_projF`).

`iqsRound_wong_partial_bits` states the new partial-sum bounds for the rounds of the main loop.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Cslib.LinearAlgebra WordRAM
open scoped Kronecker

/-! ### Polynomial arithmetic -/

section Poly

/-- **The exponents of the Wong phase** for dimensions at most `(s + 1)²` and entry exponent at most `4 (s + 1)`:
`wongPhaseExp M N c ≤ 54 (s + 1)⁶` and `(N + 2) minorExp N c ≤ 54 (s + 1)⁶`. -/
theorem wongPhaseExp_le_of_card {M N c s : ℕ} (hM : M ≤ (s + 1) ^ 2) (hN : N ≤ (s + 1) ^ 2)
    (hc : c ≤ 4 * (s + 1)) : wongPhaseExp M N c ≤ 54 * (s + 1) ^ 6 ∧ (N + 2) * minorExp N c ≤ 54 * (s + 1) ^ 6 := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have h1 : wongPhaseExp M N c ≤ wongPhaseExp ((s + 1) ^ 2) ((s + 1) ^ 2) c := by
    unfold wongPhaseExp
    exact Nat.mul_le_mul (by omega) (wongStepExp_mono hM hN le_rfl)
  have h2 := wongPhaseExp_le_poly hS (M := (s + 1) ^ 2) le_rfl hc
  have h3 : (N + 2) * minorExp N c ≤ wongPhaseExp M N c := by
    unfold wongPhaseExp
    exact Nat.mul_le_mul_left _ (minorExp_le_wongStepExp M N c)
  exact ⟨h1.trans h2, h3.trans (h1.trans h2)⟩

/-- The step exponent of the Wong phase for dimensions at most `(s + 1)²`: `wongStepExp M N c ≤ 18 (s + 1)⁴`. -/
theorem wongStepExp_le_of_card {M N c s : ℕ} (hM : M ≤ (s + 1) ^ 2) (hN : N ≤ (s + 1) ^ 2) (hc : c ≤ 4 * (s + 1)) :
    wongStepExp M N c ≤ 18 * (s + 1) ^ 4 :=
  (wongStepExp_mono hM hN le_rfl).trans (wongStepExp_le_poly (Nat.succ_pos s) le_rfl hc)

/-- `a + M + μ + N + c ≤ wongPhaseExp M N c` for `a ≤ (N + 1) wongStepExp M N c`, `μ = minorExp N c`. -/
theorem add_le_wongPhaseExp {M N c a : ℕ} (ha : a ≤ (N + 1) * wongStepExp M N c) :
    a + M + minorExp N c + N + c ≤ wongPhaseExp M N c := by
  unfold wongPhaseExp
  unfold wongStepExp at ha ⊢
  nlinarith

private theorem gapFin_poly_colMatrix_le {S : ℕ} (hS : 1 ≤ S) :
    (S ^ 2 + 1) * (S ^ 2 + (2 * S ^ 5 + 1) * (36 * S ^ 6) + 3) + 2 ≤ 256 * S ^ 13 := by
  have h11 : S ^ 11 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h8 : S ^ 8 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h6 : S ^ 6 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h4 : S ^ 4 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h2 : S ^ 2 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h0 : 1 ≤ S ^ 13 := Nat.one_le_pow _ _ (by omega)
  calc (S ^ 2 + 1) * (S ^ 2 + (2 * S ^ 5 + 1) * (36 * S ^ 6) + 3) + 2
      = 72 * S ^ 13 + 72 * S ^ 11 + 36 * S ^ 8 + 36 * S ^ 6 + S ^ 4 + 4 * S ^ 2 + 5 := by ring
    _ ≤ 256 * S ^ 13 := by linarith

private theorem gapFin_poly_cube_le {S : ℕ} (hS : 1 ≤ S) :
    (S ^ 3 + 1) * (S ^ 3 + (S ^ 3 + 1) * (8 * S ^ 3) + 3) + 2 ≤ 256 * S ^ 13 := by
  have h9 : S ^ 9 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h6 : S ^ 6 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h3 : S ^ 3 ≤ S ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h0 : 1 ≤ S ^ 13 := Nat.one_le_pow _ _ (by omega)
  calc (S ^ 3 + 1) * (S ^ 3 + (S ^ 3 + 1) * (8 * S ^ 3) + 3) + 2
      = 8 * S ^ 9 + 17 * S ^ 6 + 12 * S ^ 3 + 5 := by ring
    _ ≤ 256 * S ^ 13 := by linarith

private theorem gapFin_poly_slice_le (s : ℕ) :
    (s + 1) * (s + ((s + 1) ^ 2 + 1) * (54 * (s + 1) ^ 6) + 3) + 2 ≤ 256 * (s + 1) ^ 13 := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have h8 : (s + 1) ^ 8 ≤ (s + 1) ^ 12 := Nat.pow_le_pow_right hS (by norm_num)
  have h6 : (s + 1) ^ 6 ≤ (s + 1) ^ 12 := Nat.pow_le_pow_right hS (by norm_num)
  have h1 : s + 1 ≤ (s + 1) ^ 12 := Nat.le_self_pow (by norm_num) _
  have h0 : 1 ≤ (s + 1) ^ 12 := Nat.one_le_pow _ _ hS
  have h13 : 1 ≤ (s + 1) ^ 13 := Nat.one_le_pow _ _ hS
  have e : ((s + 1) ^ 2 + 1) * (54 * (s + 1) ^ 6) = 54 * (s + 1) ^ 8 + 54 * (s + 1) ^ 6 := by ring
  have hin : s + ((s + 1) ^ 2 + 1) * (54 * (s + 1) ^ 6) + 3 ≤ 112 * (s + 1) ^ 12 := by
    rw [e]
    omega
  calc (s + 1) * (s + ((s + 1) ^ 2 + 1) * (54 * (s + 1) ^ 6) + 3) + 2 ≤ (s + 1) * (112 * (s + 1) ^ 12) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hin) _
    _ = 112 * (s + 1) ^ 13 + 2 := by ring
    _ ≤ 256 * (s + 1) ^ 13 := by omega

end Poly

/-! ### The Wong phase for an integer matrix and an integer family -/

section WongGeneric

/-- Common-denominator bounds are kept by reindexing. -/
theorem HasCommonDen.comp {ι κ : Type*} {v : ι → ℚ} {N E : ℕ} (hv : HasCommonDen v N E) (f : κ → ι) :
    HasCommonDen (fun k => v (f k)) N E := by
  obtain ⟨u, e, he, heE, hu, hvu⟩ := hv
  exact ⟨fun k => u (f k), e, he, heE, fun k => hu (f k), fun k => hvu (f k)⟩

variable (F : MaxMinorFinder ℚ) {ι m' n' : Type} [Fintype m'] [Fintype n'] [FinEnum m'] [FinEnum n'] [DecidableEq m']
  [DecidableEq n'] [FinEnum ι] (A₀ : Matrix m' n' ℚ) (𝒜 : ι → Matrix m' n' ℚ)

/-- **The Wong phase of the rank increment for integer data** (stage S5.9a; Track A's `iqsRound_wong_bits` for any
`A₀`): if `A₀` and the family `𝒜` are integer matrices with entries at most `2 ^ iqsEntryExp s` on index types of size at
most `(s + 1)²`, then for every finder `F` the following numbers have bit size at most `iqsRoundBits s`:

1. the vectors `w` of the lists `pathMapGens cs (wongGens i)` with `i + |cs| ≤ rk A₀ + 1`, the vectors `A₀♯ w`,
   `A₀ (A₀♯ w)` and `δ w` of the membership tests on them, and **every partial sum** `Σ_{i ∈ t} A₀♯ j i · w i` and
   `Σ_{j ∈ t} A₀ i j (A₀♯ w) j` of these products;
2. the preimages of these vectors and the kernel vectors of `A₀`, their products `𝒜_z u` with the family members, and
   every partial sum `Σ_{j ∈ t} 𝒜_z i j u j`;
3. the vectors of `wongSpanList k`, `k ≤ rk A₀`;
4. `δ`, the entries of `A₀♯`, and every partial sum `Σ_{i ∈ t} A₀♯ j i A₀ i j'` of the product `A₀♯ A₀` of the kernel
   vectors (`minorKernel = δ 1 − A₀♯ A₀`);
5. the vectors of every certificate list returned by `incrementRank`. -/
theorem iqsWongPhase_bits {s : ℕ} (hA₀ : ∀ x y, IsIntLE (2 ^ iqsEntryExp s) (A₀ x y))
    (h𝒜 : ∀ z x y, IsIntLE (2 ^ iqsEntryExp s) (𝒜 z x y)) (hm : Fintype.card m' ≤ (s + 1) ^ 2)
    (hn : Fintype.card n' ≤ (s + 1) ^ 2) :
    (∀ (i : ℕ) (cs : List ι), i + cs.length ≤ F.rk A₀ + 1 →
      ∀ w ∈ pathMapGens F A₀ 𝒜 cs (wongGens F A₀ 𝒜 i),
      (∀ j, ratBits (w j) ≤ iqsRoundBits s) ∧
      (∀ j, ratBits ((F.pinv A₀ *ᵥ w) j) ≤ iqsRoundBits s) ∧
      (∀ j, ratBits ((A₀ *ᵥ (F.pinv A₀ *ᵥ w)) j) ≤ iqsRoundBits s) ∧
      (∀ j, ratBits ((F.delta A₀ • w) j) ≤ iqsRoundBits s) ∧
      (∀ (t : Finset m') j, ratBits (∑ i ∈ t, F.pinv A₀ j i * w i) ≤ iqsRoundBits s) ∧
      ∀ (t : Finset n') i, ratBits (∑ j ∈ t, A₀ i j * (F.pinv A₀ *ᵥ w) j) ≤ iqsRoundBits s) ∧
    (∀ (i : ℕ) (cs : List ι), i + cs.length ≤ F.rk A₀ + 1 →
      ∀ u ∈ (pathMapGens F A₀ 𝒜 cs (wongGens F A₀ 𝒜 i)).map (F.pre A₀) ++ F.kerList A₀,
      (∀ j, ratBits (u j) ≤ iqsRoundBits s) ∧ (∀ z j, ratBits ((𝒜 z *ᵥ u) j) ≤ iqsRoundBits s) ∧
      ∀ z (t : Finset n') i, ratBits (∑ j ∈ t, 𝒜 z i j * u j) ≤ iqsRoundBits s) ∧
    (∀ k ≤ F.rk A₀, ∀ v ∈ wongSpanList F A₀ 𝒜 k, ∀ j, ratBits (v j) ≤ iqsRoundBits s) ∧
    ratBits (F.delta A₀) ≤ iqsRoundBits s ∧
    (∀ j i, ratBits (F.pinv A₀ j i) ≤ iqsRoundBits s) ∧
    (∀ (t : Finset m') j j', ratBits (∑ i ∈ t, F.pinv A₀ j i * A₀ i j') ≤ iqsRoundBits s) ∧
    ∀ (d' : ℕ) (S : List ℚ) (gens : List (n' → ℚ)), incrementRank F A₀ 𝒜 d' S = .certificate gens →
      ∀ v ∈ gens, ∀ j, ratBits (v j) ≤ iqsRoundBits s := by
  have hA₀' := isRowScaledInt_of_isIntLE hA₀
  have h𝒜' : ∀ z, IsRowScaledInt (𝒜 z) (2 ^ iqsEntryExp s) 1 := fun z => isRowScaledInt_of_isIntLE (h𝒜 z)
  have hrk : F.rk A₀ ≤ Fintype.card n' := F.size_find_le_card_width _
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  obtain ⟨hP1, hP2⟩ := wongPhaseExp_le_of_card hm hn (c := iqsEntryExp s) le_rfl
  have h613 : 54 * (s + 1) ^ 6 ≤ 127 * (s + 1) ^ 13 := by
    have := Nat.pow_le_pow_right hS (show 6 ≤ 13 by norm_num)
    omega
  replace hP1 := hP1.trans h613
  replace hP2 := hP2.trans h613
  -- the exponents of the lists of the Wong phase
  have hlist : ∀ (i : ℕ) (cs : List ι), i + cs.length ≤ F.rk A₀ + 1 →
      (i + cs.length) * wongStepExp (Fintype.card m') (Fintype.card n') (iqsEntryExp s) ≤
        (Fintype.card n' + 1) * wongStepExp (Fintype.card m') (Fintype.card n') (iqsEntryExp s) ∧
      (i + cs.length) * minorExp (Fintype.card n') (iqsEntryExp s) ≤
        (Fintype.card n' + 1) * minorExp (Fintype.card n') (iqsEntryExp s) := fun i cs hk =>
    ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩
  have hden : (Fintype.card n' + 1) * minorExp (Fintype.card n') (iqsEntryExp s) ≤ 127 * (s + 1) ^ 13 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hP2
  -- the integer pseudo-inverse
  have hpinv : ∀ j i, IsIntLE (2 ^ minorExp (Fintype.card n') (iqsEntryExp s)) (F.pinv A₀ j i) :=
    fun j i => isIntLE_of_num_den_le_one (num_den_pinv_le_int F A₀ hA₀' j i)
  have hphase : ∀ {a : ℕ}, a ≤ (Fintype.card n' + 1) *
      wongStepExp (Fintype.card m') (Fintype.card n') (iqsEntryExp s) →
      a + Fintype.card m' + minorExp (Fintype.card n') (iqsEntryExp s) + Fintype.card n' + iqsEntryExp s ≤
        wongPhaseExp (Fintype.card m') (Fintype.card n') (iqsEntryExp s) := fun ha => add_le_wongPhaseExp ha
  refine ⟨fun i cs hk w hw => ?_, fun i cs hk u hu => ?_, fun k hk v hv j => ?_, ?_, fun j i => ?_,
    fun t j j' => ?_, fun d' S gens h v hv j => ?_⟩
  · have hw' := hasCommonDen_of_mem_pathMapGens_wongGens F _ _ hA₀' h𝒜' cs i hw
    obtain ⟨h1, h2, h3⟩ := hasCommonDen_inRange_le_phase F _ hA₀' hw' (hlist i cs hk).1
    have he := (hlist i cs hk).2.trans hden
    have ha := hphase (hlist i cs hk).1
    refine ⟨fun j => ratBits_le_iqsRoundBits_of_hasCommonDen
        (hasCommonDen_pathMapGens_le_phase F _ _ hA₀' h𝒜' hk hw) hP1 hP2 j,
      fun j => ratBits_le_iqsRoundBits_of_hasCommonDen h1 hP1 he j,
      fun j => ratBits_le_iqsRoundBits_of_hasCommonDen h2 hP1 he j, fun j => ?_, fun t j => ?_, fun t j => ?_⟩
    · obtain ⟨h4, h5⟩ := h3 j
      exact ratBits_le_iqsRoundBits_of_ratHeightLE
        ⟨h4.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)),
          h5.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))⟩ (max_le hP1 he)
    · refine ratBits_le_iqsRoundBits_of_ratHeightLE (ratHeightLE_sum_mul_of_hasCommonDen (hpinv j) hw' t)
        (max_le ?_ he)
      exact le_trans (by omega) (ha.trans hP1)
    · have hg := hasCommonDen_pinv_mulVec_pow F A₀ hA₀' hw'
      refine ratBits_le_iqsRoundBits_of_ratHeightLE (ratHeightLE_sum_mul_of_hasCommonDen (hA₀ j) hg t)
        (max_le ?_ he)
      exact le_trans (by omega) (ha.trans hP1)
  · have hL : ∀ w ∈ pathMapGens F A₀ 𝒜 cs (wongGens F A₀ 𝒜 i),
        HasCommonDen w (2 ^ ((i + cs.length) * wongStepExp (Fintype.card m') (Fintype.card n') (iqsEntryExp s)))
          (2 ^ ((i + cs.length) * minorExp (Fintype.card n') (iqsEntryExp s))) :=
      fun w hw => hasCommonDen_of_mem_pathMapGens_wongGens F _ _ hA₀' h𝒜' cs i hw
    obtain ⟨h1, h2⟩ := hasCommonDen_preKer_le_phase F _ _ hA₀' h𝒜' hL (hlist i cs hk).1 (hlist i cs hk).2 hu
    refine ⟨fun j => ratBits_le_iqsRoundBits_of_hasCommonDen h1 hP1 hP2 j,
      fun z j => ratBits_le_iqsRoundBits_of_hasCommonDen (h2 z) hP1 hP2 j, fun z t j => ?_⟩
    have hu' := hasCommonDen_of_mem_preKer F A₀ hA₀' hL hu
    refine ratBits_le_iqsRoundBits_of_ratHeightLE (ratHeightLE_sum_mul_of_hasCommonDen (h𝒜 z j) hu' t)
      (max_le ?_ ?_)
    · have ha := hphase (hlist i cs hk).1
      have e : (i + cs.length) * wongStepExp (Fintype.card m') (Fintype.card n') (iqsEntryExp s) +
          Fintype.card m' + iqsEntryExp s + minorExp (Fintype.card n') (iqsEntryExp s) + Fintype.card n' +
            iqsEntryExp s ≤ wongPhaseExp (Fintype.card m') (Fintype.card n') (iqsEntryExp s) := by
        have h5 := (hlist i cs hk).1
        unfold wongPhaseExp
        unfold wongStepExp at h5 ⊢
        nlinarith
      exact e.trans hP1
    · have e : (i + cs.length) * minorExp (Fintype.card n') (iqsEntryExp s) +
          minorExp (Fintype.card n') (iqsEntryExp s) ≤
            (Fintype.card n' + 2) * minorExp (Fintype.card n') (iqsEntryExp s) := by
        have h5 := (hlist i cs hk).2
        nlinarith
      exact e.trans hP2
  · have h := hasCommonDen_of_mem_wongSpanList F _ _ hA₀' h𝒜' k hv
    refine ratBits_le_iqsRoundBits_of_hasCommonDen h (le_trans (Nat.mul_le_mul_right _ ?_) hP1)
      (le_trans (Nat.mul_le_mul_right _ (by omega)) hP2) j
    omega
  · have h := num_den_delta_le_int F _ hA₀'
    exact ratBits_le_iqsRoundBits_of_ratHeightLE (ratHeightLE_of_num_den_le_one h)
      ((Nat.le_mul_of_pos_left _ (by omega)).trans hP2)
  · have h := num_den_pinv_le_int F _ hA₀' j i
    exact ratBits_le_iqsRoundBits_of_ratHeightLE (ratHeightLE_of_num_den_le_one h)
      ((Nat.le_mul_of_pos_left _ (by omega)).trans hP2)
  · have hg : HasCommonDen (fun i => A₀ i j') (2 ^ iqsEntryExp s) (2 ^ 0) := by
      rw [pow_zero]
      exact hasCommonDen_of_isIntLE fun i => hA₀ i j'
    refine ratBits_le_iqsRoundBits_of_ratHeightLE (ratHeightLE_sum_mul_of_hasCommonDen (hpinv j) hg t)
      (max_le ?_ (Nat.zero_le _))
    have hc : iqsEntryExp s ≤ (Fintype.card n' + 1) *
        wongStepExp (Fintype.card m') (Fintype.card n') (iqsEntryExp s) := by
      unfold wongStepExp
      nlinarith
    exact le_trans (by omega) ((hphase hc).trans hP1)
  · exact ratBits_le_iqsRoundBits_of_hasCommonDen
      (hasCommonDen_of_incrementRank_eq_certificate F _ _ hA₀' h𝒜' h hv) hP1 hP2 j

omit [Fintype m'] [Fintype n'] [FinEnum m'] [FinEnum n'] [DecidableEq m'] [DecidableEq n'] [FinEnum ι] in
/-- **The path matrix and the pencils of the rank increment for integer data**: if `A₀` and `𝒜` are integer matrices
with entries at most `2 ^ iqsEntryExp s` and `N ≤ (s + 1)³`, the entries of `C' = pathPencil 𝒜 cs d'` and of the
pencils `A₀ ⊗ I + c C'`, `c ∈ natScalars N`, have bit size at most `iqsRoundBits s`. -/
theorem iqsWongPhase_path_bits {s : ℕ} (hA₀ : ∀ x y, IsIntLE (2 ^ iqsEntryExp s) (A₀ x y))
    (h𝒜 : ∀ z x y, IsIntLE (2 ^ iqsEntryExp s) (𝒜 z x y)) {N : ℕ} (hN : N ≤ (s + 1) ^ 3) (d' : ℕ) :
    (∀ (cs : List ι) x y, ratBits (pathPencil 𝒜 cs d' x y) ≤ iqsRoundBits s) ∧
    ∀ (cs : List ι) (c : ℚ), c ∈ natScalars N → ∀ x y,
      ratBits ((A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • pathPencil 𝒜 cs d') x y) ≤ iqsRoundBits s := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have h3 : (s + 1) ^ 3 ≤ (s + 1) ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
  have h1 : s + 1 ≤ (s + 1) ^ 13 := Nat.le_self_pow (by norm_num) _
  have hsize : Nat.size ((N + 2) * 2 ^ iqsEntryExp s) ≤ (s + 1) ^ 3 + 4 * (s + 1) + 3 := by
    have e1 := Nat.size_mul_le (N + 2) (2 ^ iqsEntryExp s)
    have e2 := Nat.size_le_self (N + 2)
    have e3 : iqsEntryExp s = 4 * (s + 1) := rfl
    rw [Nat.size_pow] at e1
    omega
  have hsize' : Nat.size ((N + 2) * 2 ^ iqsEntryExp s) ≤ 127 * (s + 1) ^ 13 := by linarith
  refine ⟨fun cs x y => ?_, fun cs c hc x y => ?_⟩
  · refine ratBits_le_iqsRoundBits_of_isIntLE ((isIntLE_pathPencil h𝒜 cs d' x y).mono ?_) hsize'
    exact Nat.le_mul_of_pos_left _ (by omega)
  · exact ratBits_le_iqsRoundBits_of_isIntLE (isIntLE_pencil hA₀ h𝒜 cs d' hc x y) hsize'

/-- **The Bareiss finder in the rank increment for integer data**: if `A₀` and `𝒜` are integer matrices with entries
at most `2 ^ iqsEntryExp s` on index types of size at most `(s + 1)²`, the family has at most `(s + 1)³` members,
`d' ≤ s + 1` and `N ≤ (s + 1)³`, then every number stored by the Bareiss finder on `A₀`, on `colMatrix (wongSpanList k)`
for `k ≤ rk A₀`, on `C' = pathPencil 𝒜 cs d'` and on the pencils `A₀ ⊗ I + c C'`, `c ∈ natScalars N`, has bit length at
most `iqsRoundBits s`. -/
theorem iqsWongPhase_bareiss_bits {s : ℕ} (hA₀ : ∀ x y, IsIntLE (2 ^ iqsEntryExp s) (A₀ x y))
    (h𝒜 : ∀ z x y, IsIntLE (2 ^ iqsEntryExp s) (𝒜 z x y)) (hm : Fintype.card m' ≤ (s + 1) ^ 2)
    (hn : Fintype.card n' ≤ (s + 1) ^ 2) (hι : FinEnum.card ι ≤ (s + 1) ^ 3) {d' N : ℕ} (hd' : d' ≤ s + 1)
    (hN : N ≤ (s + 1) ^ 3) :
    BareissBitsLE A₀ (iqsRoundBits s) ∧
    (∀ k ≤ F.rk A₀, BareissBitsLE (MaxMinorFinder.colMatrix (wongSpanList F A₀ 𝒜 k)) (iqsRoundBits s)) ∧
    (∀ cs : List ι, BareissBitsLE (pathPencil 𝒜 cs d') (iqsRoundBits s)) ∧
    ∀ (cs : List ι) (c : ℚ), c ∈ natScalars N →
      BareissBitsLE (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • pathPencil 𝒜 cs d') (iqsRoundBits s) := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have hrk : F.rk A₀ ≤ Fintype.card n' := F.size_find_le_card_width _
  have h2s : (s + 1) ^ 2 ≤ (s + 1) ^ 3 := Nat.pow_le_pow_right hS (by norm_num)
  have h1s : s + 1 ≤ (s + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hsizeN : Nat.size ((N + 2) * 2 ^ iqsEntryExp s) ≤ 8 * (s + 1) ^ 3 := by
    have e1 := Nat.size_mul_le (N + 2) (2 ^ iqsEntryExp s)
    have e2 := Nat.size_le_self (N + 2)
    have e3 : iqsEntryExp s = 4 * (s + 1) := rfl
    rw [Nat.size_pow] at e1
    linarith
  have hsize0 : Nat.size (2 ^ iqsEntryExp s) ≤ 8 * (s + 1) ^ 3 := by
    rw [Nat.size_pow]
    unfold iqsEntryExp
    linarith
  have hcube : ∀ {k l : ℕ} {b : ℕ}, k ≤ (s + 1) ^ 3 → l ≤ (s + 1) ^ 3 → b ≤ 8 * (s + 1) ^ 3 →
      bareissBits k l b ≤ iqsRoundBits s := fun hk hl hb =>
    (bareissBits_le ((min_le_left _ _).trans hk) hl hb).trans (gapFin_poly_cube_le hS)
  have hmd : Fintype.card m' * d' ≤ (s + 1) ^ 3 := by
    calc Fintype.card m' * d' ≤ (s + 1) ^ 2 * (s + 1) := Nat.mul_le_mul hm hd'
      _ = (s + 1) ^ 3 := by ring
  have hnd : Fintype.card n' * d' ≤ (s + 1) ^ 3 := by
    calc Fintype.card n' * d' ≤ (s + 1) ^ 2 * (s + 1) := Nat.mul_le_mul hn hd'
      _ = (s + 1) ^ 3 := by ring
  refine ⟨(bareissBitsLE_A₀ hA₀).mono (hcube (hm.trans h2s) (hn.trans h2s) hsize0), fun k hk => ?_,
    fun cs => (bareissBitsLE_pathPencil h𝒜 cs d').mono (hcube hmd hnd hsize0),
    fun cs c hc => (bareissBitsLE_pencil hA₀ h𝒜 cs d' hc).mono (hcube hmd hnd hsizeN)⟩
  refine (bareissBitsLE_colMatrix_wongSpanList F _ _ (isRowScaledInt_of_isIntLE hA₀)
    (fun z => isRowScaledInt_of_isIntLE (h𝒜 z)) k).mono ?_
  rw [FinEnum.card_eq_fintypeCard, FinEnum.card_eq_fintypeCard (α := n')]
  have hW := wongStepExp_le_of_card hm hn (c := iqsEntryExp s) le_rfl
  have hb : (k + 1) * wongStepExp (Fintype.card m') (Fintype.card n') (iqsEntryExp s) ≤ 36 * (s + 1) ^ 6 := by
    have h1 : 1 ≤ (s + 1) ^ 2 := Nat.one_le_pow _ _ hS
    calc (k + 1) * wongStepExp (Fintype.card m') (Fintype.card n') (iqsEntryExp s)
        ≤ (2 * (s + 1) ^ 2) * (18 * (s + 1) ^ 4) := Nat.mul_le_mul (by omega) hW
      _ = 36 * (s + 1) ^ 6 := by ring
  have hl : FinEnum.card ι * (Fintype.card m' + Fintype.card n') ≤ 2 * (s + 1) ^ 5 := by
    calc FinEnum.card ι * (Fintype.card m' + Fintype.card n') ≤ (s + 1) ^ 3 * ((s + 1) ^ 2 + (s + 1) ^ 2) :=
          Nat.mul_le_mul hι (Nat.add_le_add hm hn)
      _ = 2 * (s + 1) ^ 5 := by ring
  exact (bareissBits_le ((min_le_left _ _).trans hm) hl hb).trans (gapFin_poly_colMatrix_le hS)

end WongGeneric

/-! ### The rounds of the main loop: partial sums -/

section RoundPartial

variable {p m n : ℕ}

/-- **The partial sums of the Wong phase of a round** (stage S5.9a): for a state `(d, X)` of the main loop on
`squarePad A` satisfying the round invariant, `A₀ = Σᵢ (squarePad A)ᵢ ⊗ Xᵢ` and any finder `F`, every partial sum (over
any set `t` of indices, so in any order of accumulation) of the matrix-vector products formed by the Wong phase has bit
size at most `iqsRoundBits s`: `Σ_{i ∈ t} A₀♯ j i · w i` and `Σ_{j ∈ t} A₀ i j (A₀♯ w) j` for the vectors `w` of the
lists `pathMapGens cs (wongGens i)`, `i + |cs| ≤ rk A₀ + 1`; `Σ_{j ∈ t} 𝒜_z i j u j` for their preimages and the kernel
vectors `u`; and `Σ_{i ∈ t} A₀♯ j i A₀ i j'`. The full products are Track A's `iqsRound_wong_bits`. -/
theorem iqsRound_wong_partial_bits (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) :
    (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)), i + cs.length ≤ F.rk (blowupMatrix (squarePad A) X) + 1 →
      ∀ w ∈ pathMapGens F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) cs
        (wongGens F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) i),
      (∀ (t : Finset (Fin (m + n) × Fin d)) j,
        ratBits (∑ i ∈ t, F.pinv (blowupMatrix (squarePad A) X) j i * w i) ≤ iqsRoundBits (intMatFamilySize A)) ∧
      ∀ (t : Finset (Fin (m + n) × Fin d)) i,
        ratBits (∑ j ∈ t, blowupMatrix (squarePad A) X i j * (F.pinv (blowupMatrix (squarePad A) X) *ᵥ w) j) ≤
          iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)), i + cs.length ≤ F.rk (blowupMatrix (squarePad A) X) + 1 →
      ∀ u ∈ (pathMapGens F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) cs
          (wongGens F (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) i)).map
            (F.pre (blowupMatrix (squarePad A) X)) ++ F.kerList (blowupMatrix (squarePad A) X),
      ∀ z (t : Finset (Fin (m + n) × Fin d)) i,
        ratBits (∑ j ∈ t, blowup (squarePad A) d z i j * u j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    ∀ (t : Finset (Fin (m + n) × Fin d)) j j',
      ratBits (∑ i ∈ t, F.pinv (blowupMatrix (squarePad A) X) j i * blowupMatrix (squarePad A) X i j') ≤
        iqsRoundBits (intMatFamilySize A) := by
  obtain ⟨-, -, hMs, -, -⟩ := round_params_le F A hI
  obtain ⟨-, hA₀, h𝒜⟩ := isIntLE_round A hI
  have hM : Fintype.card (Fin (m + n) × Fin d) ≤ (intMatFamilySize A + 1) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hMs
  obtain ⟨h1, h2, -, -, -, h6, -⟩ := iqsWongPhase_bits F _ _ hA₀ h𝒜 hM hM
  exact ⟨fun i cs hk w hw => ⟨(h1 i cs hk w hw).2.2.2.2.1, (h1 i cs hk w hw).2.2.2.2.2⟩,
    fun i cs hk u hu => (h2 i cs hk u hu).2.2, h6⟩

end RoundPartial

/-! ### The final step on `castQ A` -/

section Final

variable {p m n : ℕ}

/-- The output of `ncCertificate` on `squarePad A` satisfies the round invariant (Track A's `iqsNcCertificate_bits`). -/
theorem mainLoopInv_of_ncCertificate_eq_some (F : MaxMinorFinder ℚ) (RU : RoundUpOpt ℚ)
    (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (h : ncCertificate F RU (squarePad A) = some ⟨d, X⟩) : MainLoopInv (squarePad A) d X :=
  (iqsNcCertificate_bits F RU A h).1

/-- **The parameters of the final step**: for a state `(d, X)` satisfying the round invariant on `squarePad A`,
`0 < d ≤ m + n + 1`; the entries of `castQ A`, of `A₀ = Σᵢ (castQ A)ᵢ ⊗ Xᵢ` and of the members of `𝒜^{d}` are integers
at most `2 ^ iqsEntryExp s`; `|Fin m × Fin d|, |Fin n × Fin d| ≤ (s + 1)²` and `|Fin p × Fin d × Fin d| ≤ (s + 1)³`,
`s = intMatFamilySize A`. -/
theorem iqsFinal_params (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hI : MainLoopInv (squarePad A) d X) :
    0 < d ∧ d ≤ m + n + 1 ∧
    (∀ g a a', IsIntLE (2 ^ iqsEntryExp (intMatFamilySize A)) (castQ A g a a')) ∧
    (∀ x y, IsIntLE (2 ^ iqsEntryExp (intMatFamilySize A)) (blowupMatrix (castQ A) X x y)) ∧
    (∀ z x y, IsIntLE (2 ^ iqsEntryExp (intMatFamilySize A)) (blowup (castQ A) d z x y)) ∧
    Fintype.card (Fin m × Fin d) ≤ (intMatFamilySize A + 1) ^ 2 ∧
    Fintype.card (Fin n × Fin d) ≤ (intMatFamilySize A + 1) ^ 2 ∧
    FinEnum.card (Fin p × Fin d × Fin d) ≤ (intMatFamilySize A + 1) ^ 3 := by
  obtain ⟨hd, hdn⟩ := pos_and_le_of_mainLoopInv hI
  have hs := add_le_intMatFamilySize A
  set s := intMatFamilySize A with hsdef
  have hcast0 : ∀ g a a', IsIntLE (2 ^ s) (castQ A g a a') := fun g a a' =>
    ⟨A g a a', by rw [castQ, Matrix.map_apply], abs_le_two_pow_intMatFamilySize A g a a'⟩
  have hle : s ≤ iqsEntryExp s := by
    unfold iqsEntryExp
    omega
  have hX : ∀ i j k, IsIntLE ((m + n + 1) * (m + n + 2)) (X i j k) := fun i j k => by
    obtain ⟨t, ht, he⟩ := hI.2.2 i j k
    rw [he]
    exact isIntLE_natCast ht
  refine ⟨hd, hdn, fun g a a' => (hcast0 g a a').mono (Nat.pow_le_pow_right (by norm_num) hle), fun x y => ?_,
    fun z x y => (isIntLE_blowup hcast0 d z x y).mono (Nat.pow_le_pow_right (by norm_num) hle), ?_, ?_, ?_⟩
  · refine (isIntLE_blowupMatrix (castQ A) X hcast0 hX x y).mono ?_
    have h1 := (Nat.lt_size_self (p * ((m + n + 1) * (m + n + 2)))).le
    have h2 := size_mul_succ_mul_le p (m + n)
    calc p * (2 ^ s * ((m + n + 1) * (m + n + 2))) = 2 ^ s * (p * ((m + n + 1) * (m + n + 2))) := by ring
      _ ≤ 2 ^ s * 2 ^ Nat.size (p * ((m + n + 1) * (m + n + 2))) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (s + Nat.size (p * ((m + n + 1) * (m + n + 2)))) := (pow_add _ _ _).symm
      _ ≤ 2 ^ iqsEntryExp s := Nat.pow_le_pow_right (by norm_num) (by unfold iqsEntryExp; omega)
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc m * d ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (s + 1) ^ 2 := (pow_two _).symm
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc n * d ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (s + 1) ^ 2 := (pow_two _).symm
  · rw [FinEnum.card_eq_fintypeCard]
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc p * (d * d) ≤ (s + 1) * ((s + 1) * (s + 1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = (s + 1) ^ 3 := by ring

/-- **The data of the final step**: for a state `(d, X)` satisfying the round invariant on `squarePad A`, the entries of
`castQ A`, the coefficients `X`, the entries of `A₀ = Σᵢ (castQ A)ᵢ ⊗ Xᵢ` and of the members of `𝒜^{d}` have bit size at
most `iqsRoundBits s`, `s = intMatFamilySize A`. -/
theorem iqsFinal_entry_bits (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hI : MainLoopInv (squarePad A) d X) :
    (∀ g a a', ratBits (castQ A g a a') ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ i j k, ratBits (X i j k) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ x y, ratBits (blowupMatrix (castQ A) X x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    ∀ z x y, ratBits (blowup (castQ A) d z x y) ≤ iqsRoundBits (intMatFamilySize A) := by
  obtain ⟨-, -, hB, hA₀, h𝒜, -, -, -⟩ := iqsFinal_params A hI
  have hs := add_le_intMatFamilySize A
  have hS : 1 ≤ intMatFamilySize A + 1 := Nat.succ_pos _
  have h1 : intMatFamilySize A + 1 ≤ (intMatFamilySize A + 1) ^ 13 := Nat.le_self_pow (by norm_num) _
  have hsize : Nat.size (2 ^ iqsEntryExp (intMatFamilySize A)) ≤ 127 * (intMatFamilySize A + 1) ^ 13 := by
    rw [Nat.size_pow]
    unfold iqsEntryExp
    linarith
  exact ⟨fun g a a' => ratBits_le_iqsRoundBits_of_isIntLE (hB g a a') hsize, (iqsRound_entry_bits A hI).2.1,
    fun x y => ratBits_le_iqsRoundBits_of_isIntLE (hA₀ x y) hsize,
    fun z x y => ratBits_le_iqsRoundBits_of_isIntLE (h𝒜 z x y) hsize⟩

/-- **The Wong phase of the final step** (plan §7.3, item 1): for a state `(d, X)` satisfying the round invariant on
`squarePad A` (e.g. the output of `ncCertificate`), `A₀ = Σᵢ (castQ A)ᵢ ⊗ Xᵢ`, the family `𝒜^{d} = blowup (castQ A) d` and
any finder `F`, every number of `iqsWongPhase_bits` (the whole Wong phase of `incrementRank F A₀ 𝒜^{d} 1 []`, with the
partial sums of its matrix-vector products and the certificate list) has bit size at most `iqsRoundBits s`. -/
theorem iqsFinal_wong_bits (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) :
    (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)), i + cs.length ≤ F.rk (blowupMatrix (castQ A) X) + 1 →
      ∀ w ∈ pathMapGens F (blowupMatrix (castQ A) X) (blowup (castQ A) d) cs
        (wongGens F (blowupMatrix (castQ A) X) (blowup (castQ A) d) i),
      (∀ j, ratBits (w j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
      (∀ j, ratBits ((F.pinv (blowupMatrix (castQ A) X) *ᵥ w) j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
      (∀ j, ratBits ((blowupMatrix (castQ A) X *ᵥ (F.pinv (blowupMatrix (castQ A) X) *ᵥ w)) j) ≤
        iqsRoundBits (intMatFamilySize A)) ∧
      (∀ j, ratBits ((F.delta (blowupMatrix (castQ A) X) • w) j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
      (∀ (t : Finset (Fin m × Fin d)) j,
        ratBits (∑ i ∈ t, F.pinv (blowupMatrix (castQ A) X) j i * w i) ≤ iqsRoundBits (intMatFamilySize A)) ∧
      ∀ (t : Finset (Fin n × Fin d)) i,
        ratBits (∑ j ∈ t, blowupMatrix (castQ A) X i j * (F.pinv (blowupMatrix (castQ A) X) *ᵥ w) j) ≤
          iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)), i + cs.length ≤ F.rk (blowupMatrix (castQ A) X) + 1 →
      ∀ u ∈ (pathMapGens F (blowupMatrix (castQ A) X) (blowup (castQ A) d) cs
          (wongGens F (blowupMatrix (castQ A) X) (blowup (castQ A) d) i)).map
            (F.pre (blowupMatrix (castQ A) X)) ++ F.kerList (blowupMatrix (castQ A) X),
      (∀ j, ratBits (u j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
      (∀ z j, ratBits ((blowup (castQ A) d z *ᵥ u) j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
      ∀ z (t : Finset (Fin n × Fin d)) i,
        ratBits (∑ j ∈ t, blowup (castQ A) d z i j * u j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ k ≤ F.rk (blowupMatrix (castQ A) X),
      ∀ v ∈ wongSpanList F (blowupMatrix (castQ A) X) (blowup (castQ A) d) k,
      ∀ j, ratBits (v j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    ratBits (F.delta (blowupMatrix (castQ A) X)) ≤ iqsRoundBits (intMatFamilySize A) ∧
    (∀ j i, ratBits (F.pinv (blowupMatrix (castQ A) X) j i) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (t : Finset (Fin m × Fin d)) j j',
      ratBits (∑ i ∈ t, F.pinv (blowupMatrix (castQ A) X) j i * blowupMatrix (castQ A) X i j') ≤
        iqsRoundBits (intMatFamilySize A)) ∧
    ∀ (d' : ℕ) (S : List ℚ) (gens : List (Fin n × Fin d → ℚ)),
      incrementRank F (blowupMatrix (castQ A) X) (blowup (castQ A) d) d' S = .certificate gens →
      ∀ v ∈ gens, ∀ j, ratBits (v j) ≤ iqsRoundBits (intMatFamilySize A) := by
  obtain ⟨-, -, -, hA₀, h𝒜, hm, hn, -⟩ := iqsFinal_params A hI
  exact iqsWongPhase_bits F _ _ hA₀ h𝒜 hm hn

/-- **The Bareiss finder in the final step** (plan §7.3, item 1): for a state `(d, X)` satisfying the round invariant on
`squarePad A`, `A₀ = Σᵢ (castQ A)ᵢ ⊗ Xᵢ` and any finder `F` (the Wong lists are those computed with `F`), every number
stored by the Bareiss finder on `A₀`, on `colMatrix (wongSpanList k)` for `k ≤ rk A₀` and on the path matrix
`C' = pathPencil 𝒜^{d} cs 1` (`incrementRank F A₀ 𝒜^{d} 1 []` searches no pencil: its list of scalars is empty) has bit
length at most `iqsRoundBits s`, and so has every entry of `C'`. -/
theorem iqsFinal_bareiss_bits (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) :
    BareissBitsLE (blowupMatrix (castQ A) X) (iqsRoundBits (intMatFamilySize A)) ∧
    (∀ k ≤ F.rk (blowupMatrix (castQ A) X),
      BareissBitsLE (MaxMinorFinder.colMatrix (wongSpanList F (blowupMatrix (castQ A) X) (blowup (castQ A) d) k))
        (iqsRoundBits (intMatFamilySize A))) ∧
    (∀ cs : List (Fin p × Fin d × Fin d),
      BareissBitsLE (pathPencil (blowup (castQ A) d) cs 1) (iqsRoundBits (intMatFamilySize A))) ∧
    ∀ (cs : List (Fin p × Fin d × Fin d)) x y,
      ratBits (pathPencil (blowup (castQ A) d) cs 1 x y) ≤ iqsRoundBits (intMatFamilySize A) := by
  obtain ⟨-, -, -, hA₀, h𝒜, hm, hn, hι⟩ := iqsFinal_params A hI
  obtain ⟨h1, h2, h3, -⟩ := iqsWongPhase_bareiss_bits F _ _ hA₀ h𝒜 hm hn hι (d' := 1) (N := 0)
    (Nat.le_add_left 1 _) (Nat.zero_le _)
  exact ⟨h1, h2, h3, (iqsWongPhase_path_bits _ _ hA₀ h𝒜 (N := 0) (Nat.zero_le _) 1).1⟩

/-- **The minor data of the final step** (plan §7.3, item 2): for `A₀ = Σᵢ (castQ A)ᵢ ⊗ Xᵢ` on a state satisfying the
round invariant and any finder `F`, every row multiplier of `clearDenoms` is `1`, the entries of the maximal minor
`S = A₀[I, J]` have height at most `2 ^ iqsEntryExp s`, and the entries of `adj(S)` and of `S⁻¹` have bit size at most
`iqsRoundBits s`. -/
theorem iqsFinal_minorData_bits (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) :
    (∀ i, rowMultiplier (MaxMinorFinder.bareissTable (blowupMatrix (castQ A) X)) i = 1) ∧
    (∀ a b, RatHeightLE (iqsEntryExp (intMatFamilySize A))
      ((blowupMatrix (castQ A) X).submatrix (F.find (blowupMatrix (castQ A) X)).rows
        (F.find (blowupMatrix (castQ A) X)).cols a b)) ∧
    (∀ a b, ratBits (((blowupMatrix (castQ A) X).submatrix (F.find (blowupMatrix (castQ A) X)).rows
      (F.find (blowupMatrix (castQ A) X)).cols).adjugate a b) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    ∀ a b, ratBits (((blowupMatrix (castQ A) X).submatrix (F.find (blowupMatrix (castQ A) X)).rows
      (F.find (blowupMatrix (castQ A) X)).cols)⁻¹ a b) ≤ iqsRoundBits (intMatFamilySize A) := by
  obtain ⟨-, -, -, hA₀, -, -, hn, -⟩ := iqsFinal_params A hI
  obtain ⟨g1, g2, -, g4, g5⟩ := MaxMinorFinder.minorData_bits_of_isIntLE F _ hA₀
  set s := intMatFamilySize A with hsdef
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have hμ := minorExp_le_poly hS (k := 2) (by norm_num) hn (c := iqsEntryExp s) le_rfl
  have hb : 2 * minorExp (Fintype.card (Fin n × Fin d)) (iqsEntryExp s) + 2 ≤ iqsRoundBits s := by
    have h2 : (s + 1) ^ (2 * 2) ≤ (s + 1) ^ 13 := Nat.pow_le_pow_right hS (by norm_num)
    have h3 : 1 ≤ (s + 1) ^ 13 := Nat.one_le_pow _ _ hS
    unfold iqsRoundBits
    linarith
  exact ⟨g1, fun a b => (g2 a b).ratHeightLE_two_pow,
    fun a b => (ratBits_le_of_ratHeightLE (g4 a b).ratHeightLE_two_pow).trans hb,
    fun a b => (ratBits_le_of_ratHeightLE (g5 a b)).trans hb⟩

/-- A vector of `Algorithm.iqsCertGens` is a vector of the certificate list of `incrementRank` on `castQ A`. -/
theorem exists_mem_of_mem_iqsCertGens (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) {v : Fin n × Fin d → ℚ} (hv : v ∈ Algorithm.iqsCertGens F A X) :
    ∃ gens, incrementRank F (blowupMatrix (castQ A) X) (blowup (castQ A) d) 1 [] = .certificate gens ∧ v ∈ gens := by
  unfold Algorithm.iqsCertGens at hv
  split at hv
  · next gens h => exact ⟨gens, h, hv⟩
  · exact absurd hv List.not_mem_nil

/-- `Algorithm.iqsCertGens` has at most `m d + n d` vectors: those of `wongGens (rk A₀ + 1)` mapped by `pre`, at most
`m d`, and the `n d` kernel vectors. -/
theorem length_iqsCertGens_le (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    (X : Fin p → Matrix (Fin d) (Fin d) ℚ) : (Algorithm.iqsCertGens F A X).length ≤ m * d + n * d := by
  unfold Algorithm.iqsCertGens
  split
  · next gens h =>
    unfold incrementRank at h
    split at h
    · cases h
      rw [List.length_append, List.length_map, length_kerList]
      have h1 := length_wongGens_le F (blowupMatrix (castQ A) X) (blowup (castQ A) d)
        (F.rk (blowupMatrix (castQ A) X) + 1)
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
      rw [FinEnum.card_eq_fintypeCard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega
    · exact absurd h (incrementFromExit_ne_certificate F _ _ _ 1 [] gens)
  · exact Nat.zero_le _

/-- **The certificate list, its slices, their basis and the inputs of `ProjW`** (plan §7.3, item 1): for a state
`(d + 1, X)` satisfying the round invariant on `squarePad A` (the output of `ncCertificate` in the branch of
`Algorithm.iqsShrunkRun` that runs `Algorithm.iqsProjOfCert`) and any finder `F`, with `L` the slices `w(·, 0)` of the
vectors `w` of `Algorithm.iqsCertGens F A X`:
* the entries of the vectors of `Algorithm.iqsCertGens F A X` and of `L` have bit size at most `iqsRoundBits s`;
* every number stored by the Bareiss finder on `colMatrix L` (the basis selection) has bit length at most
  `iqsRoundBits s`;
* the basis `V = F.basisList L` has at most `n` vectors, and the entries of its vectors and of
  `Algorithm.iqsBasisMatrix F L` have bit size at most `iqsRoundBits s`;
* the entries of the identity matrix and of the unit vectors `e_j` have bit size at most `iqsRoundBits s`.
So `β = iqsRoundBits s` satisfies the size hypotheses `hGb`, `hVb`, `hub` of `ProjW.exec` for every call
`ProjW(1, V, e_j)` of the word-RAM projector (plan CV5). -/
theorem iqsFinal_slice_bits (F : MaxMinorFinder ℚ) (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ} (hI : MainLoopInv (squarePad A) (d + 1) X) :
    (∀ w ∈ Algorithm.iqsCertGens F A X, ∀ j, ratBits (w j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ v ∈ (Algorithm.iqsCertGens F A X).map (sliceMap (K := ℚ) (n := Fin n) (0 : Fin (d + 1))),
      ∀ i, ratBits (v i) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    BareissBitsLE (MaxMinorFinder.colMatrix ((Algorithm.iqsCertGens F A X).map
      (sliceMap (K := ℚ) (n := Fin n) (0 : Fin (d + 1))))) (iqsRoundBits (intMatFamilySize A)) ∧
    (∀ v ∈ F.basisList ((Algorithm.iqsCertGens F A X).map (sliceMap (K := ℚ) (n := Fin n) (0 : Fin (d + 1)))),
      ∀ i, ratBits (v i) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (F.basisList ((Algorithm.iqsCertGens F A X).map
      (sliceMap (K := ℚ) (n := Fin n) (0 : Fin (d + 1))))).length ≤ n ∧
    (∀ i j, ratBits (Algorithm.iqsBasisMatrix F ((Algorithm.iqsCertGens F A X).map
      (sliceMap (K := ℚ) (n := Fin n) (0 : Fin (d + 1)))) i j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ i j, ratBits ((1 : Matrix (Fin n) (Fin n) ℚ) i j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    ∀ j i, ratBits ((Pi.single j (1 : ℚ) : Fin n → ℚ) i) ≤ iqsRoundBits (intMatFamilySize A) := by
  obtain ⟨-, hdn, -, hA₀, h𝒜, hm, hn, -⟩ := iqsFinal_params A hI
  have hs := add_le_intMatFamilySize A
  set s := intMatFamilySize A with hsdef
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have hA₀' := isRowScaledInt_of_isIntLE hA₀
  have h𝒜' : ∀ z, IsRowScaledInt (blowup (castQ A) (d + 1) z) (2 ^ iqsEntryExp s) 1 :=
    fun z => isRowScaledInt_of_isIntLE (h𝒜 z)
  obtain ⟨hP1, hP2⟩ := wongPhaseExp_le_of_card hm hn (c := iqsEntryExp s) le_rfl
  have h613 : 54 * (s + 1) ^ 6 ≤ 127 * (s + 1) ^ 13 := by
    have := Nat.pow_le_pow_right hS (show 6 ≤ 13 by norm_num)
    omega
  set a := wongPhaseExp (Fintype.card (Fin m × Fin (d + 1))) (Fintype.card (Fin n × Fin (d + 1))) (iqsEntryExp s)
    with ha
  set e := (Fintype.card (Fin n × Fin (d + 1)) + 2) * minorExp (Fintype.card (Fin n × Fin (d + 1))) (iqsEntryExp s)
    with he
  -- the certificate list and its slices
  have hW : ∀ w ∈ Algorithm.iqsCertGens F A X, HasCommonDen w (2 ^ a) (2 ^ e) := fun w hw => by
    obtain ⟨gens, hg, hw'⟩ := exists_mem_of_mem_iqsCertGens F A X hw
    exact hasCommonDen_of_incrementRank_eq_certificate F _ _ hA₀' h𝒜' hg hw'
  set L := (Algorithm.iqsCertGens F A X).map (sliceMap (K := ℚ) (n := Fin n) (0 : Fin (d + 1))) with hL
  have hLc : ∀ v ∈ L, HasCommonDen v (2 ^ a) (2 ^ e) := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    exact (hW w hw).comp fun i => (i, (0 : Fin (d + 1)))
  have hLb : ∀ v ∈ L, ∀ i, ratBits (v i) ≤ iqsRoundBits s := fun v hv i =>
    ratBits_le_iqsRoundBits_of_hasCommonDen (hLc v hv) (hP1.trans h613) (hP2.trans h613) i
  -- the length of `L`
  have hlen : L.length ≤ s * (s + 1) := by
    rw [hL, List.length_map]
    refine (length_iqsCertGens_le F A X).trans ?_
    calc m * (d + 1) + n * (d + 1) = (m + n) * (d + 1) := by ring
      _ ≤ s * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
  -- the basis selection
  have hBar : BareissBitsLE (MaxMinorFinder.colMatrix L) (iqsRoundBits s) := by
    refine (bareissBitsLE_of_ratHeightLE _ (ratHeightLE_colMatrix hLc)).mono ?_
    rw [FinEnum.card_fin, FinEnum.card_fin]
    have hK : min n L.length ≤ s := (min_le_left _ _).trans (by omega)
    have hl : L.length ≤ (s + 1) ^ 2 := hlen.trans (by nlinarith)
    have hb : max a e ≤ 54 * (s + 1) ^ 6 := max_le hP1 hP2
    refine (bareissBits_le hK hl hb).trans ?_
    unfold iqsRoundBits
    exact gapFin_poly_slice_le s
  have hunit : ∀ {x : ℚ}, IsIntLE 1 x → ratBits x ≤ iqsRoundBits s := fun {x} hx => by
    have h1 : IsIntLE (2 ^ 0) x := by rwa [pow_zero]
    have h2 := ratBits_le_of_ratHeightLE h1.ratHeightLE_two_pow
    have h3 : 1 ≤ (s + 1) ^ 13 := Nat.one_le_pow _ _ hS
    unfold iqsRoundBits
    omega
  refine ⟨fun w hw j => ratBits_le_iqsRoundBits_of_hasCommonDen (hW w hw) (hP1.trans h613) (hP2.trans h613) j,
    hLb, hBar, fun v hv i => hLb v (F.mem_of_mem_basisList hv) i, ?_, fun i j => ?_, fun i j => ?_, fun j i => ?_⟩
  · refine (F.length_basisList_le L).trans ?_
    rw [Fintype.card_fin]
  · exact hLb _ (List.get_mem L _) i
  · exact hunit (isIntLE_one_apply i j)
  · refine hunit ?_
    by_cases h : i = j
    · subst h
      exact ⟨1, by rw [Pi.single_eq_same, Int.cast_one], by norm_num⟩
    · exact ⟨0, by rw [Pi.single_eq_of_ne h, Int.cast_zero], by norm_num⟩

end Final

/-! ### The trace bound of the rank increment -/

section Trace

variable {p m n : ℕ}

/-- **The trace bound of the rank increment for integer data**, in the conjunct form of the word-RAM contract
`IqsW.IncRankTraceLE B A₀ d' k β` (`WordRAM/IQS/Specs.lean`) with `β = iqsRoundBits s`: for an integer family `B` and an
integer matrix `A₀` with entries at most `2 ^ iqsEntryExp s`, `m d, n d ≤ (s + 1)²`, `p d² ≤ (s + 1)³`, `d' ≤ s + 1`
and `k ≤ (s + 1)³ + 2`, every number that `incrementRank MaxMinorFinder.bareiss A₀ (blowup B d) d' S`,
`S = {0, …, k − 1}`, reads or computes, and every number that the Bareiss finder stores on the matrices it passes to
it, has bit size at most `iqsRoundBits s`. -/
theorem iqsIncRank_trace_bits {d : ℕ} (B : Fin p → Matrix (Fin m) (Fin n) ℚ)
    (A₀ : Matrix (Fin m × Fin d) (Fin n × Fin d) ℚ) {s d' k : ℕ}
    (hB : ∀ i x y, IsIntLE (2 ^ iqsEntryExp s) (B i x y)) (hA₀ : ∀ x y, IsIntLE (2 ^ iqsEntryExp s) (A₀ x y))
    (hm : m * d ≤ (s + 1) ^ 2) (hn : n * d ≤ (s + 1) ^ 2) (hp : p * (d * d) ≤ (s + 1) ^ 3) (hd' : d' ≤ s + 1)
    (hk : k ≤ (s + 1) ^ 3 + 2) :
    (∀ i x y, ratBits (B i x y) ≤ iqsRoundBits s) ∧ (∀ x y, ratBits (A₀ x y) ≤ iqsRoundBits s) ∧
    (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)), i + cs.length ≤ MaxMinorFinder.bareiss.rk A₀ + 1 →
      ∀ w ∈ pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs
          (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i),
        (∀ j, ratBits (w j) ≤ iqsRoundBits s) ∧
        (∀ j, ratBits ((MaxMinorFinder.bareiss.pinv A₀ *ᵥ w) j) ≤ iqsRoundBits s) ∧
        (∀ j, ratBits ((A₀ *ᵥ (MaxMinorFinder.bareiss.pinv A₀ *ᵥ w)) j) ≤ iqsRoundBits s) ∧
        ∀ j, ratBits ((MaxMinorFinder.bareiss.delta A₀ • w) j) ≤ iqsRoundBits s) ∧
    (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)), i + cs.length ≤ MaxMinorFinder.bareiss.rk A₀ + 1 →
      ∀ u ∈ (pathMapGens MaxMinorFinder.bareiss A₀ (blowup B d) cs
          (wongGens MaxMinorFinder.bareiss A₀ (blowup B d) i)).map (MaxMinorFinder.bareiss.pre A₀) ++
          MaxMinorFinder.bareiss.kerList A₀,
        (∀ j, ratBits (u j) ≤ iqsRoundBits s) ∧ ∀ z j, ratBits ((blowup B d z *ᵥ u) j) ≤ iqsRoundBits s) ∧
    (∀ k' ≤ MaxMinorFinder.bareiss.rk A₀, ∀ v ∈ wongSpanList MaxMinorFinder.bareiss A₀ (blowup B d) k',
      ∀ j, ratBits (v j) ≤ iqsRoundBits s) ∧
    ratBits (MaxMinorFinder.bareiss.delta A₀) ≤ iqsRoundBits s ∧
    (∀ j i, ratBits (MaxMinorFinder.bareiss.pinv A₀ j i) ≤ iqsRoundBits s) ∧
    (∀ (cs : List (Fin p × Fin d × Fin d)) x y, ratBits (pathPencil (blowup B d) cs d' x y) ≤ iqsRoundBits s) ∧
    (∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℚ), c ∈ (List.range k).map (Nat.cast : ℕ → ℚ) → ∀ x y,
      ratBits ((A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • pathPencil (blowup B d) cs d') x y) ≤
        iqsRoundBits s) ∧
    BareissBitsLE A₀ (iqsRoundBits s) ∧
    (∀ k' ≤ MaxMinorFinder.bareiss.rk A₀,
      BareissBitsLE (MaxMinorFinder.colMatrix (wongSpanList MaxMinorFinder.bareiss A₀ (blowup B d) k'))
        (iqsRoundBits s)) ∧
    (∀ cs : List (Fin p × Fin d × Fin d), BareissBitsLE (pathPencil (blowup B d) cs d') (iqsRoundBits s)) ∧
    ∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℚ), c ∈ (List.range k).map (Nat.cast : ℕ → ℚ) →
      BareissBitsLE (A₀ ⊗ₖ (1 : Matrix (Fin d') (Fin d') ℚ) + c • pathPencil (blowup B d) cs d') (iqsRoundBits s) := by
  have hS : 1 ≤ s + 1 := Nat.succ_pos s
  have h𝒜 := isIntLE_blowup hB d
  have hm' : Fintype.card (Fin m × Fin d) ≤ (s + 1) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hm
  have hn' : Fintype.card (Fin n × Fin d) ≤ (s + 1) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hn
  have hp' : FinEnum.card (Fin p × Fin d × Fin d) ≤ (s + 1) ^ 3 := by
    rw [FinEnum.card_eq_fintypeCard]
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact hp
  have hsize : Nat.size (2 ^ iqsEntryExp s) ≤ 127 * (s + 1) ^ 13 := by
    have h1 : s + 1 ≤ (s + 1) ^ 13 := Nat.le_self_pow (by norm_num) _
    rw [Nat.size_pow]
    unfold iqsEntryExp
    linarith
  have hscal : ∀ {c : ℚ}, c ∈ (List.range k).map (Nat.cast : ℕ → ℚ) → c ∈ natScalars (K := ℚ) ((s + 1) ^ 3) := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
    have ht' := List.mem_range.1 ht
    exact List.mem_map.2 ⟨t, List.mem_range.2 (by omega), rfl⟩
  obtain ⟨w1, w2, w3, w4, w5, -, w7⟩ := iqsWongPhase_bits MaxMinorFinder.bareiss A₀ (blowup B d) hA₀ h𝒜 hm' hn'
  obtain ⟨q1, q2⟩ := iqsWongPhase_path_bits A₀ (blowup B d) hA₀ h𝒜 (N := (s + 1) ^ 3) le_rfl d'
  obtain ⟨b1, b2, b3, b4⟩ := iqsWongPhase_bareiss_bits MaxMinorFinder.bareiss A₀ (blowup B d) hA₀ h𝒜 hm' hn' hp'
    (N := (s + 1) ^ 3) hd' le_rfl
  exact ⟨fun i x y => ratBits_le_iqsRoundBits_of_isIntLE (hB i x y) hsize,
    fun x y => ratBits_le_iqsRoundBits_of_isIntLE (hA₀ x y) hsize,
    fun i cs hk w hw => ⟨(w1 i cs hk w hw).1, (w1 i cs hk w hw).2.1, (w1 i cs hk w hw).2.2.1,
      (w1 i cs hk w hw).2.2.2.1⟩,
    fun i cs hk u hu => ⟨(w2 i cs hk u hu).1, (w2 i cs hk u hu).2.1⟩, w3, w4, w5, q1,
    fun cs c hc => q2 cs c (hscal hc), b1, b2, b3, fun cs c hc => b4 cs c (hscal hc)⟩

/-- **The trace bound of the final rank increment** (plan §7.3, item 1): for a state `(d, X)` satisfying the round
invariant on `squarePad A` (e.g. the output of `ncCertificate`), the call `incrementRank MaxMinorFinder.bareiss A₀ 𝒜^{d} 1 []`
of `Algorithm.iqsCertGens`, `A₀ = Σᵢ (castQ A)ᵢ ⊗ Xᵢ`, satisfies the trace bound of `iqsIncRank_trace_bits` with
`B = castQ A`, `d' = 1`, `k = 0` (`[] = (List.range 0).map Nat.cast`) and `β = iqsRoundBits s`: the hypothesis
`IqsW.IncRankTraceLE (castQ A) A₀ 1 0 (iqsRoundBits s)` of the word-RAM contract `IncRankSpec`. -/
theorem iqsFinal_incRank_trace (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hI : MainLoopInv (squarePad A) d X) :
    (∀ i x y, ratBits (castQ A i x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ x y, ratBits (blowupMatrix (castQ A) X x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)),
      i + cs.length ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (castQ A) X) + 1 →
      ∀ w ∈ pathMapGens MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) d) cs
          (wongGens MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) d) i),
        (∀ j, ratBits (w j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
        (∀ j, ratBits ((MaxMinorFinder.bareiss.pinv (blowupMatrix (castQ A) X) *ᵥ w) j) ≤
          iqsRoundBits (intMatFamilySize A)) ∧
        (∀ j, ratBits ((blowupMatrix (castQ A) X *ᵥ (MaxMinorFinder.bareiss.pinv (blowupMatrix (castQ A) X) *ᵥ w)) j) ≤
          iqsRoundBits (intMatFamilySize A)) ∧
        ∀ j, ratBits ((MaxMinorFinder.bareiss.delta (blowupMatrix (castQ A) X) • w) j) ≤
          iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)),
      i + cs.length ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (castQ A) X) + 1 →
      ∀ u ∈ (pathMapGens MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) d) cs
          (wongGens MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) d) i)).map
            (MaxMinorFinder.bareiss.pre (blowupMatrix (castQ A) X)) ++
          MaxMinorFinder.bareiss.kerList (blowupMatrix (castQ A) X),
        (∀ j, ratBits (u j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
        ∀ z j, ratBits ((blowup (castQ A) d z *ᵥ u) j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ k' ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (castQ A) X),
      ∀ v ∈ wongSpanList MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) d) k',
      ∀ j, ratBits (v j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    ratBits (MaxMinorFinder.bareiss.delta (blowupMatrix (castQ A) X)) ≤ iqsRoundBits (intMatFamilySize A) ∧
    (∀ j i, ratBits (MaxMinorFinder.bareiss.pinv (blowupMatrix (castQ A) X) j i) ≤
      iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (cs : List (Fin p × Fin d × Fin d)) x y,
      ratBits (pathPencil (blowup (castQ A) d) cs 1 x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℚ), c ∈ (List.range 0).map (Nat.cast : ℕ → ℚ) → ∀ x y,
      ratBits ((blowupMatrix (castQ A) X ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℚ) +
        c • pathPencil (blowup (castQ A) d) cs 1) x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    BareissBitsLE (blowupMatrix (castQ A) X) (iqsRoundBits (intMatFamilySize A)) ∧
    (∀ k' ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (castQ A) X),
      BareissBitsLE (MaxMinorFinder.colMatrix
        (wongSpanList MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) d) k'))
        (iqsRoundBits (intMatFamilySize A))) ∧
    (∀ cs : List (Fin p × Fin d × Fin d),
      BareissBitsLE (pathPencil (blowup (castQ A) d) cs 1) (iqsRoundBits (intMatFamilySize A))) ∧
    ∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℚ), c ∈ (List.range 0).map (Nat.cast : ℕ → ℚ) →
      BareissBitsLE (blowupMatrix (castQ A) X ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℚ) +
        c • pathPencil (blowup (castQ A) d) cs 1) (iqsRoundBits (intMatFamilySize A)) := by
  obtain ⟨-, -, hB, hA₀, -, hm, hn, hp⟩ := iqsFinal_params A hI
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hm hn
  rw [FinEnum.card_eq_fintypeCard] at hp
  simp only [Fintype.card_prod, Fintype.card_fin] at hp
  exact iqsIncRank_trace_bits (castQ A) _ hB hA₀ hm hn hp (Nat.le_add_left 1 _) (Nat.zero_le _)

/-- **The trace bound of the rank increment of a round** (Track A's `iqsRound_wong_bits`, `iqsRound_increment_bits`
and `iqsRound_bareiss_bits` in the conjunct form of `IqsW.IncRankTraceLE`): for a state `(d, X)` of the main loop on
`squarePad A` satisfying the round invariant, `A₀ = Σᵢ (squarePad A)ᵢ ⊗ Xᵢ`, `r d ≤ rk A₀` and `N ≤ (r + 1) rk A₀`, the
call `incrementRank MaxMinorFinder.bareiss A₀ ℬ^{d} (r + 1) (natScalars N)` satisfies the trace bound of
`iqsIncRank_trace_bits` with `B = squarePad A`, `d' = r + 1`, `k = N + 2` (`natScalars N = (List.range (N + 2)).map
Nat.cast`) and `β = iqsRoundBits s`. -/
theorem iqsRound_incRank_trace (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (hI : MainLoopInv (squarePad A) d X) {r N : ℕ}
    (hr : r * d ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X))
    (hN : N ≤ (r + 1) * MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X)) :
    (∀ i x y, ratBits (squarePad A i x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ x y, ratBits (blowupMatrix (squarePad A) X x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)),
      i + cs.length ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X) + 1 →
      ∀ w ∈ pathMapGens MaxMinorFinder.bareiss (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) cs
          (wongGens MaxMinorFinder.bareiss (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) i),
        (∀ j, ratBits (w j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
        (∀ j, ratBits ((MaxMinorFinder.bareiss.pinv (blowupMatrix (squarePad A) X) *ᵥ w) j) ≤
          iqsRoundBits (intMatFamilySize A)) ∧
        (∀ j, ratBits ((blowupMatrix (squarePad A) X *ᵥ
          (MaxMinorFinder.bareiss.pinv (blowupMatrix (squarePad A) X) *ᵥ w)) j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
        ∀ j, ratBits ((MaxMinorFinder.bareiss.delta (blowupMatrix (squarePad A) X) • w) j) ≤
          iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)),
      i + cs.length ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X) + 1 →
      ∀ u ∈ (pathMapGens MaxMinorFinder.bareiss (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) cs
          (wongGens MaxMinorFinder.bareiss (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) i)).map
            (MaxMinorFinder.bareiss.pre (blowupMatrix (squarePad A) X)) ++
          MaxMinorFinder.bareiss.kerList (blowupMatrix (squarePad A) X),
        (∀ j, ratBits (u j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
        ∀ z j, ratBits ((blowup (squarePad A) d z *ᵥ u) j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ k' ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X),
      ∀ v ∈ wongSpanList MaxMinorFinder.bareiss (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) k',
      ∀ j, ratBits (v j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    ratBits (MaxMinorFinder.bareiss.delta (blowupMatrix (squarePad A) X)) ≤ iqsRoundBits (intMatFamilySize A) ∧
    (∀ j i, ratBits (MaxMinorFinder.bareiss.pinv (blowupMatrix (squarePad A) X) j i) ≤
      iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (cs : List (Fin p × Fin d × Fin d)) x y,
      ratBits (pathPencil (blowup (squarePad A) d) cs (r + 1) x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℚ), c ∈ (List.range (N + 2)).map (Nat.cast : ℕ → ℚ) → ∀ x y,
      ratBits ((blowupMatrix (squarePad A) X ⊗ₖ (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) +
        c • pathPencil (blowup (squarePad A) d) cs (r + 1)) x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    BareissBitsLE (blowupMatrix (squarePad A) X) (iqsRoundBits (intMatFamilySize A)) ∧
    (∀ k' ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X),
      BareissBitsLE (MaxMinorFinder.colMatrix
        (wongSpanList MaxMinorFinder.bareiss (blowupMatrix (squarePad A) X) (blowup (squarePad A) d) k'))
        (iqsRoundBits (intMatFamilySize A))) ∧
    (∀ cs : List (Fin p × Fin d × Fin d),
      BareissBitsLE (pathPencil (blowup (squarePad A) d) cs (r + 1)) (iqsRoundBits (intMatFamilySize A))) ∧
    ∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℚ), c ∈ (List.range (N + 2)).map (Nat.cast : ℕ → ℚ) →
      BareissBitsLE (blowupMatrix (squarePad A) X ⊗ₖ (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) +
        c • pathPencil (blowup (squarePad A) d) cs (r + 1)) (iqsRoundBits (intMatFamilySize A)) := by
  obtain ⟨hd, -, hMs, hrk, hpd⟩ := round_params_le MaxMinorFinder.bareiss A hI
  obtain ⟨hB, hA₀, -⟩ := isIntLE_round A hI
  have hs := add_le_intMatFamilySize A
  have hr' : r ≤ m + n := Nat.le_of_mul_le_mul_right (hr.trans hrk) hd
  have hN3 : N ≤ (intMatFamilySize A + 1) ^ 3 := by
    calc N ≤ (r + 1) * MaxMinorFinder.bareiss.rk (blowupMatrix (squarePad A) X) := hN
      _ ≤ (intMatFamilySize A + 1) * (intMatFamilySize A + 1) ^ 2 := Nat.mul_le_mul (by omega) (hrk.trans hMs)
      _ = (intMatFamilySize A + 1) ^ 3 := by ring
  exact iqsIncRank_trace_bits (squarePad A) _ hB hA₀ hMs hMs hpd (by omega) (by omega)

/-- **The trace bound of the final rank increment for the certificate of `ncCertificate`**: `iqsFinal_incRank_trace`
for the output `⟨d, X⟩` of `ncCertificate F RU (squarePad A)` (in `Algorithm.iqsShrunkRun`, `F = MaxMinorFinder.bareiss`
and `d = d₀ + 1`), i.e. `IqsW.IncRankTraceLE (castQ A) (Σᵢ (castQ A)ᵢ ⊗ Xᵢ) 1 0 (iqsRoundBits s)`, including the Bareiss
data of `pathPencil 𝒜^{d} cs 1` for every `cs` (an unreachable branch, bounded all the same). -/
theorem iqsFinal_incRank_trace_of_ncCertificate (F : MaxMinorFinder ℚ) (RU : RoundUpOpt ℚ)
    (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ} {X : Fin p → Matrix (Fin d) (Fin d) ℚ}
    (h : ncCertificate F RU (squarePad A) = some ⟨d, X⟩) :
    (∀ i x y, ratBits (castQ A i x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ x y, ratBits (blowupMatrix (castQ A) X x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)),
      i + cs.length ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (castQ A) X) + 1 →
      ∀ w ∈ pathMapGens MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) d) cs
          (wongGens MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) d) i),
        (∀ j, ratBits (w j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
        (∀ j, ratBits ((MaxMinorFinder.bareiss.pinv (blowupMatrix (castQ A) X) *ᵥ w) j) ≤
          iqsRoundBits (intMatFamilySize A)) ∧
        (∀ j, ratBits ((blowupMatrix (castQ A) X *ᵥ (MaxMinorFinder.bareiss.pinv (blowupMatrix (castQ A) X) *ᵥ w)) j) ≤
          iqsRoundBits (intMatFamilySize A)) ∧
        ∀ j, ratBits ((MaxMinorFinder.bareiss.delta (blowupMatrix (castQ A) X) • w) j) ≤
          iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (i : ℕ) (cs : List (Fin p × Fin d × Fin d)),
      i + cs.length ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (castQ A) X) + 1 →
      ∀ u ∈ (pathMapGens MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) d) cs
          (wongGens MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) d) i)).map
            (MaxMinorFinder.bareiss.pre (blowupMatrix (castQ A) X)) ++
          MaxMinorFinder.bareiss.kerList (blowupMatrix (castQ A) X),
        (∀ j, ratBits (u j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
        ∀ z j, ratBits ((blowup (castQ A) d z *ᵥ u) j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ k' ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (castQ A) X),
      ∀ v ∈ wongSpanList MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) d) k',
      ∀ j, ratBits (v j) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    ratBits (MaxMinorFinder.bareiss.delta (blowupMatrix (castQ A) X)) ≤ iqsRoundBits (intMatFamilySize A) ∧
    (∀ j i, ratBits (MaxMinorFinder.bareiss.pinv (blowupMatrix (castQ A) X) j i) ≤
      iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (cs : List (Fin p × Fin d × Fin d)) x y,
      ratBits (pathPencil (blowup (castQ A) d) cs 1 x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℚ), c ∈ (List.range 0).map (Nat.cast : ℕ → ℚ) → ∀ x y,
      ratBits ((blowupMatrix (castQ A) X ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℚ) +
        c • pathPencil (blowup (castQ A) d) cs 1) x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    BareissBitsLE (blowupMatrix (castQ A) X) (iqsRoundBits (intMatFamilySize A)) ∧
    (∀ k' ≤ MaxMinorFinder.bareiss.rk (blowupMatrix (castQ A) X),
      BareissBitsLE (MaxMinorFinder.colMatrix
        (wongSpanList MaxMinorFinder.bareiss (blowupMatrix (castQ A) X) (blowup (castQ A) d) k'))
        (iqsRoundBits (intMatFamilySize A))) ∧
    (∀ cs : List (Fin p × Fin d × Fin d),
      BareissBitsLE (pathPencil (blowup (castQ A) d) cs 1) (iqsRoundBits (intMatFamilySize A))) ∧
    ∀ (cs : List (Fin p × Fin d × Fin d)) (c : ℚ), c ∈ (List.range 0).map (Nat.cast : ℕ → ℚ) →
      BareissBitsLE (blowupMatrix (castQ A) X ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℚ) +
        c • pathPencil (blowup (castQ A) d) cs 1) (iqsRoundBits (intMatFamilySize A)) :=
  iqsFinal_incRank_trace A (mainLoopInv_of_ncCertificate_eq_some F RU A h)

/-- **The entry conjuncts of the trace bound in a round** (Track A's `isIntLE_round` in the form of the first two
conjuncts of `IqsW.IncRankTraceLE B A₀ d' k β`): for a state `(d, X)` of the main loop on `squarePad A` satisfying the
round invariant, the entries of `B = squarePad A` and of `A₀ = Σᵢ (squarePad A)ᵢ ⊗ Xᵢ` (integers at most
`2 ^ iqsEntryExp s`) have bit size at most `iqsRoundBits s`. The whole trace bound of a round is
`iqsRound_incRank_trace`. -/
theorem iqsRound_trace_entry_bits (A : Fin p → Matrix (Fin m) (Fin n) ℤ) {d : ℕ}
    {X : Fin p → Matrix (Fin d) (Fin d) ℚ} (hI : MainLoopInv (squarePad A) d X) :
    (∀ i x y, ratBits (squarePad A i x y) ≤ iqsRoundBits (intMatFamilySize A)) ∧
    (∀ x y, ratBits (blowupMatrix (squarePad A) X x y) ≤ iqsRoundBits (intMatFamilySize A)) := by
  obtain ⟨hB, hA₀, -⟩ := isIntLE_round A hI
  have hS : 1 ≤ intMatFamilySize A + 1 := Nat.succ_pos _
  have h1 : intMatFamilySize A + 1 ≤ (intMatFamilySize A + 1) ^ 13 := Nat.le_self_pow (by norm_num) _
  have hsize : Nat.size (2 ^ iqsEntryExp (intMatFamilySize A)) ≤ 127 * (intMatFamilySize A + 1) ^ 13 := by
    rw [Nat.size_pow]
    unfold iqsEntryExp
    linarith
  exact ⟨fun i x y => ratBits_le_iqsRoundBits_of_isIntLE (hB i x y) hsize,
    fun x y => ratBits_le_iqsRoundBits_of_isIntLE (hA₀ x y) hsize⟩

end Trace

end ShortestVectorLIP.ShrunkSubspace
