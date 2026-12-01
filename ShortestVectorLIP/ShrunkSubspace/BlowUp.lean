import ShortestVectorLIP.ShrunkSubspace.Wong

/-!
# Blow-ups and the smallest shrunk subspace

The `d`-th blow-up of a matrix space `𝒜 = ⟨A₁, …, A_p⟩` is `𝒜^{d} = 𝒜 ⊗ M(d) = ⟨Aᵢ ⊗ E_{jk}⟩` ([FSG23] §6.2;
[IQS17] §2.1, §5.1). This file shows how the smallest shrunk subspace of `𝒜` is read off from that of `𝒜^{d}`, which
justifies steps 3–4 of [FSG23] Algorithm 5. Vectors of the blown-up space are functions on `n × Fin d`, so `U ⊗ K^d`
is `tensorUp U d` and the slice `W₀ = {u | u ⊗ eₖ ∈ W for all k}` is `slice W`.

* `finrank_tensorUp`, `matImage_blowup_tensorUp`, `shrinkage_blowup_tensorUp`: `dim (U ⊗ K^d) = d · dim U`,
  `𝒜^{d}(U ⊗ K^d) = 𝒜(U) ⊗ K^d`, so shrinkages multiply by `d`.
* `eq_tensorUp_slice` ([FSG23] Lemma 6.5; [IQS17] remark after Prop. 5.1): a subspace invariant under `I ⊗ M(d)` is
  `W₀ ⊗ K^d`. Images under `𝒜^{d}` are invariant (`matImage_blowup_eq_tensorUp_slice`).
* `exists_shrinkage_blowup_le` ([IQS17] Prop. 5.2; [FSG23] proof of Lemma 6.6): every shrinkage of `𝒜^{d}` is at most
  `d` times a shrinkage of `𝒜`.
* `isSmallestShrunk_blowup_tensorUp`, `IsSmallestShrunk.eq_tensorUp_slice`, `IsSmallestShrunk.of_blowup` ([FSG23]
  Lemma 6.6): `U ⊗ K^d` is the smallest shrunk subspace of `𝒜^{d}` iff `U` is that of `𝒜`.
* `blowupMatrix_mem_span`, `exists_wong_blowupMatrix_eq_tensorUp`, `dvd_finrank_wong_blowupMatrix`: `Σᵢ Aᵢ ⊗ Xᵢ ∈ 𝒜^{d}`,
  and the members of its Wong sequence are of the form `U ⊗ K^d`.
* `isSmallestShrunk_slice_of_certificate` ([FSG23] §6.2, Algorithm 5 steps 3–4): if `A = Σᵢ Aᵢ ⊗ Xᵢ` has the Wong
  certificate in `𝒜^{d}`, the slice of `A⁻¹ W∞` is the smallest shrunk subspace of `𝒜`.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module
open scoped Kronecker

section Slices

variable {K : Type*} [Field K] {n : Type*} {d : ℕ}

/-- The slices of `u ⊗ e_j`: `(u ⊗ e_j)(·, k) = u` if `k = j` and `0` otherwise. -/
theorem sliceMap_tensorWith (j k : Fin d) (u : n → K) :
    sliceMap k (tensorWith j u) = if k = j then u else 0 := by
  funext i
  by_cases h : k = j
  · subst h
    simp [sliceMap, tensorWith]
  · simp [sliceMap, tensorWith, h]

/-- `(u ⊗ e_k)(·, k) = u`. -/
@[simp] theorem sliceMap_tensorWith_self (k : Fin d) (u : n → K) : sliceMap k (tensorWith k u) = u := by
  funext i
  simp [sliceMap, tensorWith]

/-- A vector of the blown-up space is the sum of its slices: `w = Σₖ w(·, k) ⊗ eₖ`. -/
theorem sum_tensorWith_sliceMap (w : n × Fin d → K) : ∑ k, tensorWith k (sliceMap k w) = w := by
  funext x
  simp [Finset.sum_apply, sliceMap, tensorWith]

/-- `u ⊗ e_j ∈ U ⊗ K^d` for `u ∈ U`. -/
theorem tensorWith_mem_tensorUp {U : Submodule K (n → K)} (j : Fin d) {u : n → K} (hu : u ∈ U) :
    tensorWith j u ∈ tensorUp U d := by
  rw [mem_tensorUp]
  intro k
  change sliceMap k (tensorWith j u) ∈ U
  rw [sliceMap_tensorWith]
  split_ifs
  · exact hu
  · exact zero_mem U

/-- The slices of a vector of `U ⊗ K^d` lie in `U`. -/
theorem sliceMap_mem_of_mem_tensorUp {U : Submodule K (n → K)} {w : n × Fin d → K} (hw : w ∈ tensorUp U d)
    (k : Fin d) : sliceMap k w ∈ U :=
  mem_tensorUp.1 hw k

/-- `U ↦ U ⊗ K^d` is monotone. -/
theorem tensorUp_mono {U V : Submodule K (n → K)} (h : U ≤ V) : tensorUp U d ≤ tensorUp V d :=
  iInf_mono fun _ => Submodule.comap_mono h

/-- `W ↦ W₀` is monotone. -/
theorem slice_mono {W W' : Submodule K (n × Fin d → K)} (h : W ≤ W') : slice W ≤ slice W' :=
  iInf_mono fun _ => Submodule.comap_mono h

/-- `0 ⊗ K^d = 0`. -/
theorem tensorUp_bot (d : ℕ) : tensorUp (⊥ : Submodule K (n → K)) d = ⊥ := by
  refine eq_bot_iff.2 fun w hw => (Submodule.mem_bot K).2 ?_
  funext x
  exact congrFun ((Submodule.mem_bot K).1 (sliceMap_mem_of_mem_tensorUp hw x.2)) x.1

/-- `U ⊗ K^0` is the whole (zero) space. -/
theorem tensorUp_zero (U : Submodule K (n → K)) : tensorUp U 0 = ⊤ := by
  simp [tensorUp]

/-- `(U ⊗ K^d)₀ = U` for `d > 0`. -/
theorem slice_tensorUp {U : Submodule K (n → K)} (hd : 0 < d) : slice (tensorUp U d) = U := by
  ext u
  rw [mem_slice]
  refine ⟨fun h => ?_, fun hu k => tensorWith_mem_tensorUp k hu⟩
  have h1 := sliceMap_mem_of_mem_tensorUp (h ⟨0, hd⟩) ⟨0, hd⟩
  rwa [sliceMap_tensorWith_self] at h1

/-- Each slice map sends `U ⊗ K^d` onto `U`. -/
theorem map_sliceMap_tensorUp {U : Submodule K (n → K)} (k : Fin d) : (tensorUp U d).map (sliceMap k) = U := by
  apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    exact sliceMap_mem_of_mem_tensorUp hw k
  · intro u hu
    exact ⟨tensorWith k u, tensorWith_mem_tensorUp k hu, sliceMap_tensorWith_self k u⟩

/-- `U ⊗ K^d` is invariant under `I ⊗ E_{jk}`, the map `w ↦ w(·, k) ⊗ e_j`. -/
theorem tensorWith_sliceMap_mem_tensorUp {U : Submodule K (n → K)} (j k : Fin d) {w : n × Fin d → K}
    (hw : w ∈ tensorUp U d) : tensorWith j (sliceMap k w) ∈ tensorUp U d :=
  tensorWith_mem_tensorUp j (sliceMap_mem_of_mem_tensorUp hw k)

/-- `W₀ ⊗ K^d ⊆ W` for every subspace `W` of the blown-up space ([FSG23] proof of Lemma 6.5). -/
theorem tensorUp_slice_le (W : Submodule K (n × Fin d → K)) : tensorUp (slice W) d ≤ W := by
  intro w hw
  rw [← sum_tensorWith_sliceMap w]
  exact Submodule.sum_mem _ fun k _ => mem_slice.1 (sliceMap_mem_of_mem_tensorUp hw k) k

/-- `U ⊗ K^d ⊆ W` iff `U ⊆ W₀`. -/
theorem tensorUp_le_iff_le_slice {U : Submodule K (n → K)} {W : Submodule K (n × Fin d → K)} :
    tensorUp U d ≤ W ↔ U ≤ slice W :=
  ⟨fun h _ hu => mem_slice.2 fun k => h (tensorWith_mem_tensorUp k hu),
    fun h => (tensorUp_mono h).trans (tensorUp_slice_le W)⟩

/-- [FSG23] Lemma 6.5 ([IQS17] remark after Prop. 5.1): a subspace `W` of the blown-up space invariant under
`I ⊗ M(d)` (equivalently, under every `I ⊗ E_{jk} : w ↦ w(·, k) ⊗ e_j`) is `W₀ ⊗ K^d`. -/
theorem eq_tensorUp_slice {W : Submodule K (n × Fin d → K)}
    (hW : ∀ j k : Fin d, ∀ w ∈ W, tensorWith j (sliceMap k w) ∈ W) : W = tensorUp (slice W) d := by
  refine le_antisymm (fun w hw => ?_) (tensorUp_slice_le W)
  rw [mem_tensorUp]
  intro k
  rw [mem_slice]
  intro j
  exact hW j k w hw

/-- `U ⊗ K^d ≅ U^d`, via the slices. -/
def tensorUpEquivPi (U : Submodule K (n → K)) (d : ℕ) : tensorUp U d ≃ₗ[K] (Fin d → U) where
  toFun w k := ⟨sliceMap k w, sliceMap_mem_of_mem_tensorUp w.2 k⟩
  invFun f := ⟨fun x => (f x.2 : n → K) x.1, mem_tensorUp.2 fun k => (f k).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `dim (U ⊗ K^d) = d · dim U`. -/
theorem finrank_tensorUp [Fintype n] (U : Submodule K (n → K)) (d : ℕ) :
    finrank K (tensorUp U d) = d * finrank K U := by
  rw [(tensorUpEquivPi U d).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

end Slices

section BlowUpImage

variable {K : Type*} [Field K] {ι m n : Type*} [Fintype n] {d : ℕ}

/-- `(Aᵢ ⊗ E_{jk}) w = (Aᵢ w(·, k)) ⊗ e_j`. -/
theorem blowup_mulVec (A : ι → Matrix m n K) (x : ι × Fin d × Fin d) (w : n × Fin d → K) :
    blowup A d x *ᵥ w = tensorWith x.2.1 (A x.1 *ᵥ sliceMap x.2.2 w) := by
  obtain ⟨i, j, k⟩ := x
  funext ⟨a, b⟩
  simp only [blowup, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.single_apply,
    tensorWith, sliceMap, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type]
  by_cases hb : b = j
  · subst hb
    simp
  · simp [hb, Ne.symm hb]

/-- `(Aᵢ s(·, k)) ⊗ e_j ∈ 𝒜^{d}(S)` for `s ∈ S`. -/
theorem tensorWith_mulVec_mem_matImage_blowup (A : ι → Matrix m n K) {S : Submodule K (n × Fin d → K)} (i : ι)
    (j k : Fin d) {s : n × Fin d → K} (hs : s ∈ S) : tensorWith j (A i *ᵥ sliceMap k s) ∈ matImage (blowup A d) S := by
  have h := mulVec_mem_matImage (blowup A d) (i, j, k) hs
  rw [blowup_mulVec] at h
  exact h

/-- `𝒜^{d}(U ⊗ K^d) = 𝒜(U) ⊗ K^d` ([FSG23] proof of Lemma 6.6). -/
theorem matImage_blowup_tensorUp (A : ι → Matrix m n K) (U : Submodule K (n → K)) (d : ℕ) :
    matImage (blowup A d) (tensorUp U d) = tensorUp (matImage A U) d := by
  apply le_antisymm
  · refine iSup_le fun x => ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [Matrix.mulVecLin_apply, blowup_mulVec]
    exact tensorWith_mem_tensorUp _ (mulVec_mem_matImage A x.1 (sliceMap_mem_of_mem_tensorUp hw x.2.2))
  · intro w hw
    rw [← sum_tensorWith_sliceMap w]
    refine Submodule.sum_mem _ fun k _ => ?_
    have key : matImage A U ≤ (matImage (blowup A d) (tensorUp U d)).comap (tensorWith k) := by
      refine iSup_le fun i => ?_
      rintro _ ⟨u, hu, rfl⟩
      have h := tensorWith_mulVec_mem_matImage_blowup A i k k (tensorWith_mem_tensorUp (d := d) k hu)
      rw [sliceMap_tensorWith_self] at h
      exact h
    exact key (sliceMap_mem_of_mem_tensorUp hw k)

/-- Images under the blow-up are invariant under `I ⊗ E_{jk}` ([FSG23] proof of Lemma 6.6: `(I ⊗ M(d)) ℬ = ℬ`). -/
theorem tensorWith_sliceMap_mem_matImage_blowup (A : ι → Matrix m n K) (S : Submodule K (n × Fin d → K))
    (j k : Fin d) {w : m × Fin d → K} (hw : w ∈ matImage (blowup A d) S) :
    tensorWith j (sliceMap k w) ∈ matImage (blowup A d) S := by
  have key : matImage (blowup A d) S ≤ (matImage (blowup A d) S).comap (tensorWith j ∘ₗ sliceMap k) := by
    refine iSup_le fun x => ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [Submodule.mem_comap, LinearMap.comp_apply, Matrix.mulVecLin_apply, blowup_mulVec, sliceMap_tensorWith]
    split_ifs
    · exact tensorWith_mulVec_mem_matImage_blowup A x.1 j x.2.2 hs
    · rw [map_zero]
      exact zero_mem _
  exact key hw

/-- [FSG23] Lemma 6.5 applied to images under the blow-up: `𝒜^{d}(S) = W₀ ⊗ K^d` for `W = 𝒜^{d}(S)`. -/
theorem matImage_blowup_eq_tensorUp_slice (A : ι → Matrix m n K) (S : Submodule K (n × Fin d → K)) :
    matImage (blowup A d) S = tensorUp (slice (matImage (blowup A d) S)) d :=
  eq_tensorUp_slice fun j k _ hw => tensorWith_sliceMap_mem_matImage_blowup A S j k hw

omit [Fintype n] in
/-- `S ⊆ U' ⊗ K^d` where `U'` is the span of all slices of `S`; the subspace `U' ⊗ K^d` is `(I ⊗ M(d)) S` of
[FSG23] proof of Lemma 6.6. -/
theorem le_tensorUp_iSup_map_sliceMap (S : Submodule K (n × Fin d → K)) :
    S ≤ tensorUp (⨆ k, S.map (sliceMap k)) d := by
  intro s hs
  rw [mem_tensorUp]
  intro k
  exact le_iSup (fun k => S.map (sliceMap k)) k (Submodule.mem_map_of_mem hs)

/-- `𝒜^{d}((I ⊗ M(d)) S) = 𝒜^{d}(S)` ([FSG23] proof of Lemma 6.6). -/
theorem matImage_blowup_tensorUp_iSup_map_sliceMap (A : ι → Matrix m n K) (S : Submodule K (n × Fin d → K)) :
    matImage (blowup A d) (tensorUp (⨆ k, S.map (sliceMap k)) d) = matImage (blowup A d) S := by
  refine le_antisymm ?_ (matImage_mono (le_tensorUp_iSup_map_sliceMap S))
  rw [matImage_blowup_tensorUp]
  conv_rhs => rw [matImage_blowup_eq_tensorUp_slice A S]
  apply tensorUp_mono
  refine iSup_le fun i => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun k => ?_
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  rw [mem_slice]
  intro j
  exact tensorWith_mulVec_mem_matImage_blowup A i j k hs

end BlowUpImage

section Shrinkage

variable {K : Type*} [Field K] {ι m n : Type*} [Fintype m] [Fintype n] {d : ℕ}

/-- `U ⊗ K^d` has `d` times the shrinkage of `U`. -/
theorem shrinkage_blowup_tensorUp (A : ι → Matrix m n K) (U : Submodule K (n → K)) (d : ℕ) :
    shrinkage (blowup A d) (tensorUp U d) = d * shrinkage A U := by
  rw [shrinkage, shrinkage, matImage_blowup_tensorUp, finrank_tensorUp, finrank_tensorUp]
  push_cast
  ring

omit [Fintype m] in
/-- Enlarging `S` to `(I ⊗ M(d)) S` does not decrease the shrinkage ([FSG23] proof of Lemma 6.6). -/
theorem shrinkage_blowup_le_tensorUp_iSup_map_sliceMap (A : ι → Matrix m n K)
    (S : Submodule K (n × Fin d → K)) :
    shrinkage (blowup A d) S ≤ shrinkage (blowup A d) (tensorUp (⨆ k, S.map (sliceMap k)) d) := by
  rw [shrinkage, shrinkage, matImage_blowup_tensorUp_iSup_map_sliceMap]
  have h := Submodule.finrank_mono (le_tensorUp_iSup_map_sliceMap S)
  omega

/-- [IQS17] Prop. 5.2 (via [FSG23] proof of Lemma 6.6): every shrinkage of the blow-up `𝒜^{d}` is at most `d` times a
shrinkage of `𝒜`. -/
theorem exists_shrinkage_blowup_le (A : ι → Matrix m n K) (S : Submodule K (n × Fin d → K)) :
    ∃ U, shrinkage (blowup A d) S ≤ d * shrinkage A U :=
  ⟨_, (shrinkage_blowup_le_tensorUp_iSup_map_sliceMap A S).trans_eq (shrinkage_blowup_tensorUp A _ d)⟩

omit [Fintype m] in
/-- [FSG23] Lemma 6.6, first part: a subspace of maximal shrinkage for `𝒜^{d}` is `S₀ ⊗ K^d`. -/
theorem eq_tensorUp_slice_of_forall_shrinkage_le (A : ι → Matrix m n K) {S : Submodule K (n × Fin d → K)}
    (h : ∀ S', shrinkage (blowup A d) S' ≤ shrinkage (blowup A d) S) : S = tensorUp (slice S) d := by
  have hle := le_tensorUp_iSup_map_sliceMap S
  have h1 := h (tensorUp (⨆ k, S.map (sliceMap k)) d)
  rw [shrinkage, shrinkage, matImage_blowup_tensorUp_iSup_map_sliceMap] at h1
  have hS : S = tensorUp (⨆ k, S.map (sliceMap k)) d := Submodule.eq_of_le_of_finrank_le hle (by omega)
  obtain ⟨V, rfl⟩ : ∃ V, S = tensorUp V d := ⟨_, hS⟩
  exact eq_tensorUp_slice fun j k _ hw => tensorWith_sliceMap_mem_tensorUp j k hw

/-- [FSG23] Lemma 6.6 (converse direction): if `U` is the smallest shrunk subspace of `𝒜`, then `U ⊗ K^d` is the
smallest shrunk subspace of `𝒜^{d}`. -/
theorem isSmallestShrunk_blowup_tensorUp {A : ι → Matrix m n K} {U : Submodule K (n → K)}
    (hU : IsSmallestShrunk A U) : IsSmallestShrunk (blowup A d) (tensorUp U d) := by
  have hmax : ∀ S, shrinkage (blowup A d) S ≤ shrinkage (blowup A d) (tensorUp U d) := by
    intro S
    obtain ⟨V, hV⟩ := exists_shrinkage_blowup_le A S
    rw [shrinkage_blowup_tensorUp]
    exact hV.trans (mul_le_mul_of_nonneg_left (hU.1 V) (Int.natCast_nonneg d))
  refine ⟨hmax, fun S hS => ?_⟩
  have hS' : ∀ S', shrinkage (blowup A d) S' ≤ shrinkage (blowup A d) S := by
    intro S'
    rw [hS]
    exact hmax S'
  have hSeq := eq_tensorUp_slice_of_forall_shrinkage_le A hS'
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [hSeq, tensorUp_zero (slice S)]
    exact le_top
  · rw [hSeq]
    apply tensorUp_mono
    apply hU.2
    have e1 := shrinkage_blowup_tensorUp A (slice S) d
    rw [← hSeq, hS, shrinkage_blowup_tensorUp] at e1
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact (mul_left_cancel₀ hd' e1).symm

omit [Fintype m] in
/-- [FSG23] Lemma 6.6: the smallest shrunk subspace `S` of `𝒜^{d}` is `S₀ ⊗ K^d`. -/
theorem IsSmallestShrunk.eq_tensorUp_slice {A : ι → Matrix m n K} {S : Submodule K (n × Fin d → K)}
    (h : IsSmallestShrunk (blowup A d) S) : S = tensorUp (slice S) d :=
  eq_tensorUp_slice_of_forall_shrinkage_le A h.1

/-- [FSG23] Lemma 6.6: if `S` is the smallest shrunk subspace of `𝒜^{d}` (`d > 0`), its slice `S₀` is the smallest
shrunk subspace of `𝒜`. -/
theorem IsSmallestShrunk.of_blowup {A : ι → Matrix m n K} {S : Submodule K (n × Fin d → K)} (hd : 0 < d)
    (h : IsSmallestShrunk (blowup A d) S) : IsSmallestShrunk A (slice S) := by
  have e1 : shrinkage (blowup A d) S = d * shrinkage A (slice S) := by
    conv_lhs => rw [h.eq_tensorUp_slice]
    exact shrinkage_blowup_tensorUp A (slice S) d
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  refine ⟨fun U' => ?_, fun U' hU' => ?_⟩
  · have h2 := h.1 (tensorUp U' d)
    rw [shrinkage_blowup_tensorUp, e1] at h2
    exact le_of_mul_le_mul_left h2 hd'
  · have h2 : shrinkage (blowup A d) (tensorUp U' d) = shrinkage (blowup A d) S := by
      rw [shrinkage_blowup_tensorUp, e1, hU']
    calc slice S ≤ slice (tensorUp U' d) := slice_mono (h.2 _ h2)
      _ = U' := slice_tensorUp hd

/-- For `d > 0`, `U` is the smallest shrunk subspace of `𝒜` iff `U ⊗ K^d` is that of `𝒜^{d}` ([FSG23] Lemma 6.6). -/
theorem isSmallestShrunk_blowup_tensorUp_iff {A : ι → Matrix m n K} {U : Submodule K (n → K)} (hd : 0 < d) :
    IsSmallestShrunk (blowup A d) (tensorUp U d) ↔ IsSmallestShrunk A U := by
  refine ⟨fun h => ?_, isSmallestShrunk_blowup_tensorUp⟩
  have h1 := h.of_blowup hd
  rwa [slice_tensorUp hd] at h1

end Shrinkage

section BlowupMatrix

variable {K : Type*} [Field K] {ι m n : Type*} [Fintype n] {d : ℕ}

omit [Fintype n] in
/-- `Aᵢ ⊗ Y = Σ_{j,k} Y_{jk} (Aᵢ ⊗ E_{jk})`. -/
theorem kronecker_eq_sum_smul_blowup (A : ι → Matrix m n K) (i : ι) (Y : Matrix (Fin d) (Fin d) K) :
    A i ⊗ₖ Y = ∑ j : Fin d, ∑ k : Fin d, Y j k • blowup A d (i, j, k) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [blowup, Matrix.sum_apply, Matrix.single_apply, ite_and]
  ring

omit [Fintype n] in
/-- The blow-up matrix `Σᵢ Aᵢ ⊗ Xᵢ` lies in the blow-up `𝒜^{d}` ([FSG23] Algorithm 5, step 2). -/
theorem blowupMatrix_mem_span [Fintype ι] (A : ι → Matrix m n K) (X : ι → Matrix (Fin d) (Fin d) K) :
    blowupMatrix A X ∈ Submodule.span K (Set.range (blowup A d)) := by
  rw [blowupMatrix]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [kronecker_eq_sum_smul_blowup]
  exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j, k), rfl⟩)

/-- Every member of a second Wong sequence with respect to the blow-up `𝒜^{d}` is of the form `U ⊗ K^d`. -/
theorem exists_wong_blowup_eq_tensorUp (A : ι → Matrix m n K) (A₀ : Matrix (m × Fin d) (n × Fin d) K) (k : ℕ) :
    ∃ U, wong A₀ (blowup A d) k = tensorUp U d := by
  cases k with
  | zero => exact ⟨⊥, by rw [wong_zero, tensorUp_bot]⟩
  | succ k => exact ⟨_, by rw [wong_succ]; exact matImage_blowup_eq_tensorUp_slice A _⟩

/-- The members `W_k`, `k > 0`, of the second Wong sequence of `(Σᵢ Aᵢ ⊗ Xᵢ, 𝒜^{d})` are of the form `U ⊗ K^d`
(the statement holds for `k = 0` too, see `exists_wong_blowup_eq_tensorUp`). -/
theorem exists_wong_blowupMatrix_eq_tensorUp [Fintype ι] (A : ι → Matrix m n K)
    (X : ι → Matrix (Fin d) (Fin d) K) (k : ℕ) (hk : 0 < k) :
    ∃ U, wong (blowupMatrix A X) (blowup A d) k = tensorUp U d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  exact exists_wong_blowup_eq_tensorUp A _ (j + 1)

/-- `d` divides the dimension of every member of a second Wong sequence with respect to `𝒜^{d}`. -/
theorem dvd_finrank_wong_blowup [Fintype m] (A : ι → Matrix m n K) (A₀ : Matrix (m × Fin d) (n × Fin d) K)
    (k : ℕ) : d ∣ finrank K (wong A₀ (blowup A d) k) := by
  obtain ⟨U, hU⟩ := exists_wong_blowup_eq_tensorUp A A₀ k
  rw [hU, finrank_tensorUp]
  exact dvd_mul_right d _

/-- `d` divides the dimension of every member of the second Wong sequence of `(Σᵢ Aᵢ ⊗ Xᵢ, 𝒜^{d})`. -/
theorem dvd_finrank_wong_blowupMatrix [Fintype m] [Fintype ι] (A : ι → Matrix m n K)
    (X : ι → Matrix (Fin d) (Fin d) K) (k : ℕ) : d ∣ finrank K (wong (blowupMatrix A X) (blowup A d) k) :=
  dvd_finrank_wong_blowup A _ k

/-- `d` divides the dimension of the limit of a second Wong sequence with respect to `𝒜^{d}`. -/
theorem dvd_finrank_wongLimit_blowup [Fintype m] (A : ι → Matrix m n K) (A₀ : Matrix (m × Fin d) (n × Fin d) K) :
    d ∣ finrank K (wongLimit A₀ (blowup A d)) := by
  rw [wongLimit_eq_wong (le_refl (Fintype.card (m × Fin d)))]
  exact dvd_finrank_wong_blowup A A₀ _

end BlowupMatrix

section Pipeline

variable {K : Type*} [Field K] {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] {d : ℕ}

/-- If `Σᵢ Aᵢ ⊗ Xᵢ` has the Wong certificate in `𝒜^{d}`, then `A⁻¹ W∞` is the smallest shrunk subspace of `𝒜^{d}`
([FSG23] §6.2, by Lemma 6.3). -/
theorem isSmallestShrunk_comap_wongLimit_blowupMatrix {A : ι → Matrix m n K}
    {X : ι → Matrix (Fin d) (Fin d) K} (hc : IsWongCertificate (blowupMatrix A X) (blowup A d)) :
    IsSmallestShrunk (blowup A d)
      ((wongLimit (blowupMatrix A X) (blowup A d)).comap (blowupMatrix A X).mulVecLin) :=
  isSmallestShrunk_comap_wongLimit (blowupMatrix_mem_span A X) hc

/-- [FSG23] §6.2, Algorithm 5 steps 3–4 (Lemmas 6.3 and 6.6): if `Σᵢ Aᵢ ⊗ Xᵢ` has the Wong certificate in `𝒜^{d}`,
`d > 0`, then the slice `U₀*` of `U* = (Σᵢ Aᵢ ⊗ Xᵢ)⁻¹ W∞` is the smallest shrunk subspace of `𝒜`. -/
theorem isSmallestShrunk_slice_of_certificate {A : ι → Matrix m n K} (hd : 0 < d)
    (X : ι → Matrix (Fin d) (Fin d) K) (hc : IsWongCertificate (blowupMatrix A X) (blowup A d)) :
    IsSmallestShrunk A (slice ((wongLimit (blowupMatrix A X) (blowup A d)).comap (blowupMatrix A X).mulVecLin)) :=
  (isSmallestShrunk_comap_wongLimit_blowupMatrix hc).of_blowup hd

/-- Under the Wong certificate, `U* = (Σᵢ Aᵢ ⊗ Xᵢ)⁻¹ W∞` is `U₀* ⊗ K^d` ([FSG23] Lemma 6.6). -/
theorem comap_wongLimit_blowupMatrix_eq_tensorUp_slice {A : ι → Matrix m n K}
    {X : ι → Matrix (Fin d) (Fin d) K} (hc : IsWongCertificate (blowupMatrix A X) (blowup A d)) :
    (wongLimit (blowupMatrix A X) (blowup A d)).comap (blowupMatrix A X).mulVecLin =
      tensorUp (slice ((wongLimit (blowupMatrix A X) (blowup A d)).comap (blowupMatrix A X).mulVecLin)) d :=
  (isSmallestShrunk_comap_wongLimit_blowupMatrix hc).eq_tensorUp_slice

/-- Under the Wong certificate, the slice `U₀*` of `U* = (Σᵢ Aᵢ ⊗ Xᵢ)⁻¹ W∞` is the image of `U*` under any slice
map `w ↦ w(·, k)` (e.g. `k = 0`), so a spanning set of `U₀*` is obtained from one of `U*`. -/
theorem slice_comap_wongLimit_blowupMatrix_eq_map_sliceMap {A : ι → Matrix m n K}
    {X : ι → Matrix (Fin d) (Fin d) K} (hc : IsWongCertificate (blowupMatrix A X) (blowup A d)) (k : Fin d) :
    slice ((wongLimit (blowupMatrix A X) (blowup A d)).comap (blowupMatrix A X).mulVecLin) =
      ((wongLimit (blowupMatrix A X) (blowup A d)).comap (blowupMatrix A X).mulVecLin).map (sliceMap k) := by
  conv_rhs => rw [comap_wongLimit_blowupMatrix_eq_tensorUp_slice hc]
  rw [map_sliceMap_tensorUp]

end Pipeline

end ShortestVectorLIP.ShrunkSubspace
