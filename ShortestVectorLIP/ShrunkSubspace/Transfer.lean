import ShortestVectorLIP.ShrunkSubspace.BlowUp

/-!
# Smallest shrunk subspaces over an extension field

For a field extension `L / K`, a `K`-subspace `U ⊆ Kⁿ` extends to the `L`-subspace `U ⊗_K L ⊆ Lⁿ` spanned by `U`
(`extendField L U`). This file shows that the constructions of `ShrunkSubspace` commute with this extension, following
the remark of [IKQS15] p. 7 that the members of the Wong sequences over an extension field are spanned by those over
the base field. In particular the smallest shrunk subspace of `𝒜 ⊗_K L` is the extension of the one of `𝒜` whenever
the latter is certified by a Wong sequence, so it can be computed over `ℚ` and used over `ℂ`.

* `finrank_extendField`, `extendField_le_extendField_iff`, `extendField_sup`, `extendField_inf`, `extendField_iSup`,
  `extendField_iInf`: `U ↦ U ⊗_K L` preserves dimension and is a lattice embedding (by a dimension count with a
  complement, no tensor products needed).
* `extendField_map`, `extendField_comap`, `extendField_range`, `extendField_ker`, `extendField_matImage`: images and
  preimages under matrices with entries in `K` commute with the extension (the preimage case by a dimension count).
* `extendField_wong`, `extendField_wongLimit`, `isWongCertificate_map`, `map_mem_span` ([IKQS15] p. 7).
* `isSmallestShrunk_extendField`: if `A₀ ∈ 𝒜` has the Wong certificate, `(A₀⁻¹ W∞) ⊗_K L` is the smallest shrunk
  subspace of `𝒜 ⊗_K L` ([FSG23] Lemma 6.3 over `L`).
* `extendField_tensorUp`, `extendField_slice`, `blowup_map`, `blowupMatrix_map`,
  `isSmallestShrunk_extendField_slice_of_certificate`: the same for the blow-up pipeline of [FSG23] §6.2.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module

section ExtendField

variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L] {n : Type*}

/-- The extension `U ⊗_K L ⊆ Lⁿ` of a subspace `U ⊆ Kⁿ`: the `L`-span of the image of `U` under the coordinatewise
embedding `Kⁿ → Lⁿ`. -/
def extendField (U : Submodule K (n → K)) : Submodule L (n → L) :=
  Submodule.span L ((fun v i => algebraMap K L (v i)) '' (U : Set (n → K)))

variable {L}

/-- The image of a vector of `span_K S` lies in the `L`-span of the image of `S`. -/
private theorem map_mem_span_image_of_mem_span {S : Set (n → K)} {v : n → K} (hv : v ∈ Submodule.span K S) :
    (fun i => algebraMap K L (v i)) ∈ Submodule.span L ((fun v i => algebraMap K L (v i)) '' S) := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero =>
    have h : (fun i => algebraMap K L ((0 : n → K) i)) = 0 := by
      funext i
      simp
    rw [h]
    exact zero_mem _
  | add x y _ _ hx hy =>
    have h : (fun i => algebraMap K L ((x + y) i)) =
        (fun i => algebraMap K L (x i)) + fun i => algebraMap K L (y i) := by
      funext i
      simp
    rw [h]
    exact add_mem hx hy
  | smul c x _ hx =>
    have h : (fun i => algebraMap K L ((c • x) i)) = algebraMap K L c • fun i => algebraMap K L (x i) := by
      funext i
      simp
    rw [h]
    exact Submodule.smul_mem _ _ hx

/-- The extension of a span is the span of the image: `(span_K S) ⊗_K L = span_L S`. -/
theorem extendField_span (S : Set (n → K)) :
    extendField L (Submodule.span K S) = Submodule.span L ((fun v i => algebraMap K L (v i)) '' S) := by
  apply le_antisymm
  · rw [extendField, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact map_mem_span_image_of_mem_span hv
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

/-- [IKQS15] p. 7: the `L`-span of the columns of a matrix over `K` is the extension of their `K`-span. -/
theorem span_range_map_eq_extendField {k : Type*} (P : Matrix n k K) :
    Submodule.span L (Set.range fun j => fun i => algebraMap K L (P i j)) =
      extendField L (Submodule.span K (Set.range fun j => fun i => P i j)) := by
  rw [extendField_span, ← Set.range_comp]
  rfl

/-- `U ↦ U ⊗_K L` is monotone. -/
theorem extendField_mono {U V : Submodule K (n → K)} (h : U ≤ V) : extendField L U ≤ extendField L V :=
  Submodule.span_mono (Set.image_mono h)

/-- `0 ⊗_K L = 0`. -/
theorem extendField_bot : extendField L (⊥ : Submodule K (n → K)) = ⊥ := by
  have h := extendField_span (L := L) (∅ : Set (n → K))
  rwa [Submodule.span_empty, Set.image_empty, Submodule.span_empty] at h

/-- `(U + V) ⊗_K L = U ⊗_K L + V ⊗_K L`. -/
theorem extendField_sup (U V : Submodule K (n → K)) :
    extendField L (U ⊔ V) = extendField L U ⊔ extendField L V := by
  have h : U ⊔ V = Submodule.span K ((U : Set (n → K)) ∪ V) := by
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  rw [h, extendField_span, Set.image_union, Submodule.span_union]
  rfl

/-- `(Σᵢ Uᵢ) ⊗_K L = Σᵢ Uᵢ ⊗_K L`. -/
theorem extendField_iSup {ι : Sort*} (U : ι → Submodule K (n → K)) :
    extendField L (⨆ i, U i) = ⨆ i, extendField L (U i) := by
  rw [Submodule.iSup_eq_span, extendField_span, Set.image_iUnion, Submodule.span_iUnion]
  rfl

/-- Images commute with the extension, for any `K`-linear map `f` and `L`-linear map `f'` with `f' ∘ ι = ι ∘ f`
(`ι` the coordinatewise embedding). -/
theorem extendField_map_of_comp_eq {m : Type*} {f : (n → K) →ₗ[K] (m → K)} {f' : (n → L) →ₗ[L] (m → L)}
    (hf : ∀ v, f' (fun i => algebraMap K L (v i)) = fun i => algebraMap K L (f v i)) (U : Submodule K (n → K)) :
    extendField L (U.map f) = (extendField L U).map f' := by
  rw [extendField, extendField, Submodule.map_span, Submodule.map_coe, ← Set.image_comp, ← Set.image_comp]
  congr 1
  exact Set.image_congr fun v _ => (hf v).symm

/-- The dimension of the extension of a span of `card κ` vectors is at most `card κ`. -/
theorem finrank_extendField_span_range_le {κ : Type*} [Fintype κ] (v : κ → n → K) :
    finrank L (extendField L (Submodule.span K (Set.range v))) ≤ Fintype.card κ := by
  rw [extendField_span, ← Set.range_comp]
  exact finrank_range_le_card _

/-- The extension of a matrix family lies in the span of the extended family ([IKQS15] p. 7). -/
theorem map_mem_span {ι m : Type*} {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) :
    A₀.map (algebraMap K L) ∈ Submodule.span L (Set.range fun i => (A i).map (algebraMap K L)) := by
  induction hA₀ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨i, rfl⟩ := hB
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero =>
    have h : (0 : Matrix m n K).map (algebraMap K L) = 0 := by
      ext i j
      simp
    rw [h]
    exact zero_mem _
  | add B C _ _ hB hC =>
    have h : (B + C).map (algebraMap K L) = B.map (algebraMap K L) + C.map (algebraMap K L) := by
      ext i j
      simp
    rw [h]
    exact add_mem hB hC
  | smul c B _ hB =>
    have h : (c • B).map (algebraMap K L) = algebraMap K L c • B.map (algebraMap K L) := by
      ext i j
      simp
    rw [h]
    exact Submodule.smul_mem _ _ hB

/-- The extension of `u ⊗ e_k` is `(u ⊗_K L) ⊗ e_k`. -/
theorem tensorWith_extend {d : ℕ} (k : Fin d) (u : n → K) :
    tensorWith k (fun i => algebraMap K L (u i)) = fun x => algebraMap K L (tensorWith k u x) := by
  funext x
  by_cases h : x.2 = k <;> simp [tensorWith, h]

/-- The slices of an extended vector are the extended slices. -/
theorem sliceMap_extend {d : ℕ} (k : Fin d) (w : n × Fin d → K) :
    sliceMap k (fun x => algebraMap K L (w x)) = fun i => algebraMap K L (sliceMap k w i) :=
  rfl

/-- The slice maps commute with the extension. -/
theorem extendField_map_sliceMap {d : ℕ} (W : Submodule K (n × Fin d → K)) (k : Fin d) :
    extendField L (W.map (sliceMap k)) = (extendField L W).map (sliceMap k) :=
  extendField_map_of_comp_eq (sliceMap_extend k) W

/-- `(Aᵢ ⊗ E_{jk})` mapped to `L` is the blow-up of the mapped family. -/
theorem blowup_map {ι m : Type*} (A : ι → Matrix m n K) (d : ℕ) :
    (fun x => (blowup A d x).map (algebraMap K L)) = blowup (fun i => (A i).map (algebraMap K L)) d := by
  funext x
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [blowup, Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, map_mul]
  split_ifs <;> simp

/-- `Σᵢ Aᵢ ⊗ Xᵢ` mapped to `L` is the blow-up matrix of the mapped data. -/
theorem blowupMatrix_map {ι m : Type*} [Fintype ι] (A : ι → Matrix m n K) {d : ℕ}
    (X : ι → Matrix (Fin d) (Fin d) K) :
    (blowupMatrix A X).map (algebraMap K L) =
      blowupMatrix (fun i => (A i).map (algebraMap K L)) (fun i => (X i).map (algebraMap K L)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [blowupMatrix, Matrix.sum_apply]

section Finite

variable [Fintype n]

/-- `Kⁿ ⊗_K L = Lⁿ`. -/
theorem extendField_top : extendField L (⊤ : Submodule K (n → K)) = ⊤ := by
  classical
  have h : (fun v i => algebraMap K L (v i)) ∘ (Pi.basisFun K n) = Pi.basisFun L n := by
    funext j i
    simp only [Function.comp_apply, Pi.basisFun_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [← (Pi.basisFun K n).span_eq, extendField_span, ← Set.range_comp, h, (Pi.basisFun L n).span_eq]

/-- `dim_L (U ⊗_K L) ≤ dim_K U`. -/
theorem finrank_extendField_le (U : Submodule K (n → K)) : finrank L (extendField L U) ≤ finrank K U := by
  let b := Module.finBasis K U
  have hU : Submodule.span K (Set.range ((U.subtype : U → n → K) ∘ b)) = U := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have h := finrank_extendField_span_range_le (L := L) ((U.subtype : U → n → K) ∘ b)
  rwa [hU, Fintype.card_fin] at h

variable (L) in
/-- `dim_L (U ⊗_K L) = dim_K U` (a dimension count with a complement `V` of `U`: `U ⊗ L + V ⊗ L = Lⁿ`). -/
theorem finrank_extendField (U : Submodule K (n → K)) : finrank L (extendField L U) = finrank K U := by
  obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
  have h1 := finrank_extendField_le (L := L) U
  have h2 := finrank_extendField_le (L := L) V
  have h3 := Submodule.finrank_add_eq_of_isCompl hUV
  have h4 : extendField L U ⊔ extendField L V = ⊤ := by
    rw [← extendField_sup, hUV.sup_eq_top, extendField_top]
  have h5 := Submodule.finrank_add_le_finrank_add_finrank (extendField L U) (extendField L V)
  rw [h4, finrank_top, Module.finrank_fintype_fun_eq_card] at h5
  rw [Module.finrank_fintype_fun_eq_card] at h3
  omega

/-- `U ⊗_K L ⊆ V ⊗_K L` iff `U ⊆ V`. -/
theorem extendField_le_extendField_iff {U V : Submodule K (n → K)} :
    extendField L U ≤ extendField L V ↔ U ≤ V := by
  refine ⟨fun h => ?_, extendField_mono⟩
  have h1 : extendField L (U ⊔ V) = extendField L V := by rw [extendField_sup, sup_eq_right.2 h]
  have h2 : finrank K V = finrank K ↥(U ⊔ V) := by
    rw [← finrank_extendField L (U ⊔ V), h1, finrank_extendField]
  exact sup_eq_right.1 (Submodule.eq_of_le_of_finrank_eq le_sup_right h2).symm

/-- `U ↦ U ⊗_K L` is injective. -/
theorem extendField_injective :
    Function.Injective (extendField L : Submodule K (n → K) → Submodule L (n → L)) :=
  fun _ _ h => le_antisymm (extendField_le_extendField_iff.1 h.le) (extendField_le_extendField_iff.1 h.ge)

/-- `(U ∩ V) ⊗_K L = U ⊗_K L ∩ V ⊗_K L`. -/
theorem extendField_inf (U V : Submodule K (n → K)) :
    extendField L (U ⊓ V) = extendField L U ⊓ extendField L V := by
  refine Submodule.eq_of_le_of_finrank_eq
    (le_inf (extendField_mono inf_le_left) (extendField_mono inf_le_right)) ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U V
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (extendField L U) (extendField L V)
  rw [← extendField_sup, finrank_extendField, finrank_extendField, finrank_extendField] at h2
  rw [finrank_extendField]
  omega

/-- `(⋂ᵢ Uᵢ) ⊗_K L = ⋂ᵢ Uᵢ ⊗_K L` for finitely many `Uᵢ`. -/
theorem extendField_iInf {κ : Type*} [Finite κ] (U : κ → Submodule K (n → K)) :
    extendField L (⨅ i, U i) = ⨅ i, extendField L (U i) := by
  classical
  cases nonempty_fintype κ
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  generalize (Finset.univ : Finset κ) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.inf_empty, extendField_top]
  | insert i s _ ih => rw [Finset.inf_insert, Finset.inf_insert, extendField_inf, ih]

/-- Ranges commute with the extension (for `f' ∘ ι = ι ∘ f`). -/
theorem extendField_range_of_comp_eq {m : Type*} {f : (n → K) →ₗ[K] (m → K)} {f' : (n → L) →ₗ[L] (m → L)}
    (hf : ∀ v, f' (fun i => algebraMap K L (v i)) = fun i => algebraMap K L (f v i)) :
    extendField L (LinearMap.range f) = LinearMap.range f' := by
  rw [LinearMap.range_eq_map, extendField_map_of_comp_eq hf, extendField_top, ← LinearMap.range_eq_map]

/-- Kernels commute with the extension (for `f' ∘ ι = ι ∘ f`; by rank–nullity). -/
theorem extendField_ker_of_comp_eq {m : Type*} [Fintype m] {f : (n → K) →ₗ[K] (m → K)}
    {f' : (n → L) →ₗ[L] (m → L)}
    (hf : ∀ v, f' (fun i => algebraMap K L (v i)) = fun i => algebraMap K L (f v i)) :
    extendField L (LinearMap.ker f) = LinearMap.ker f' := by
  have hle : extendField L (LinearMap.ker f) ≤ LinearMap.ker f' := by
    rw [LinearMap.le_ker_iff_map, ← extendField_map_of_comp_eq hf,
      (LinearMap.le_ker_iff_map (f := f)).1 le_rfl, extendField_bot]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker f'
  rw [← extendField_range_of_comp_eq hf, finrank_extendField, Module.finrank_fintype_fun_eq_card] at h2
  rw [Module.finrank_fintype_fun_eq_card] at h1
  rw [finrank_extendField]
  omega

/-- Preimages commute with the extension (for `f' ∘ ι = ι ∘ f`; by a dimension count). -/
theorem extendField_comap_of_comp_eq {m : Type*} [Fintype m] {f : (n → K) →ₗ[K] (m → K)}
    {f' : (n → L) →ₗ[L] (m → L)}
    (hf : ∀ v, f' (fun i => algebraMap K L (v i)) = fun i => algebraMap K L (f v i)) (W : Submodule K (m → K)) :
    extendField L (W.comap f) = (extendField L W).comap f' := by
  have hle : extendField L (W.comap f) ≤ (extendField L W).comap f' := by
    rw [← Submodule.map_le_iff_le_comap, ← extendField_map_of_comp_eq hf]
    exact extendField_mono (Submodule.map_comap_le f W)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_comap_eq_finrank_range_inf_add_finrank_ker f' (extendField L W), finrank_extendField,
    finrank_comap_eq_finrank_range_inf_add_finrank_ker f W, ← extendField_range_of_comp_eq hf,
    ← extendField_ker_of_comp_eq hf, ← extendField_inf, finrank_extendField, finrank_extendField]

/-- `(U ⊗ K^d) ⊗_K L = (U ⊗_K L) ⊗ L^d`. -/
theorem extendField_tensorUp (U : Submodule K (n → K)) (d : ℕ) :
    extendField L (tensorUp U d) = tensorUp (extendField L U) d := by
  rw [tensorUp, tensorUp, extendField_iInf]
  exact iInf_congr fun k => extendField_comap_of_comp_eq (sliceMap_extend k) U

/-- `W₀ ⊗_K L = (W ⊗_K L)₀`: slices commute with the extension. -/
theorem extendField_slice {d : ℕ} (W : Submodule K (n × Fin d → K)) :
    extendField L (slice W) = slice (extendField L W) := by
  rw [slice, slice, extendField_iInf]
  exact iInf_congr fun k => extendField_comap_of_comp_eq (tensorWith_extend k) W

variable {m : Type*}

/-- `(M v) ⊗ L = (M ⊗ L)(v ⊗ L)` for a matrix `M` over `K`. -/
theorem extendField_mulVecLin (M : Matrix m n K) (v : n → K) :
    (M.map (algebraMap K L)).mulVecLin (fun i => algebraMap K L (v i)) =
      fun i => algebraMap K L (M.mulVecLin v i) := by
  funext i
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, RingHom.map_mulVec]
  rfl

/-- `M(U) ⊗_K L = M(U ⊗_K L)` for a matrix `M` over `K`. -/
theorem extendField_map (M : Matrix m n K) (U : Submodule K (n → K)) :
    extendField L (U.map M.mulVecLin) = (extendField L U).map (M.map (algebraMap K L)).mulVecLin :=
  extendField_map_of_comp_eq (extendField_mulVecLin M) U

/-- `(im M) ⊗_K L = im M` for a matrix `M` over `K`. -/
theorem extendField_range (M : Matrix m n K) :
    extendField L (LinearMap.range M.mulVecLin) = LinearMap.range (M.map (algebraMap K L)).mulVecLin :=
  extendField_range_of_comp_eq (extendField_mulVecLin M)

/-- `(𝒜U) ⊗_K L = (𝒜 ⊗_K L)(U ⊗_K L)`. -/
theorem extendField_matImage {ι : Type*} (A : ι → Matrix m n K) (U : Submodule K (n → K)) :
    extendField L (matImage A U) = matImage (fun i => (A i).map (algebraMap K L)) (extendField L U) := by
  rw [matImage, extendField_iSup]
  exact iSup_congr fun i => extendField_map (A i) U

variable [Fintype m]

/-- `(ker M) ⊗_K L = ker M` for a matrix `M` over `K`. -/
theorem extendField_ker (M : Matrix m n K) :
    extendField L (LinearMap.ker M.mulVecLin) = LinearMap.ker (M.map (algebraMap K L)).mulVecLin :=
  extendField_ker_of_comp_eq (extendField_mulVecLin M)

/-- `(A₀⁻¹ W) ⊗_K L = A₀⁻¹ (W ⊗_K L)` for a matrix `A₀` over `K`. -/
theorem extendField_comap (A₀ : Matrix m n K) (W : Submodule K (m → K)) :
    extendField L (W.comap A₀.mulVecLin) = (extendField L W).comap (A₀.map (algebraMap K L)).mulVecLin :=
  extendField_comap_of_comp_eq (extendField_mulVecLin A₀) W

/-- [IKQS15] p. 7: the members of the second Wong sequence over `L` are spanned by those over `K`. -/
theorem extendField_wong {ι : Type*} (A₀ : Matrix m n K) (A : ι → Matrix m n K) (k : ℕ) :
    extendField L (wong A₀ A k) = wong (A₀.map (algebraMap K L)) (fun i => (A i).map (algebraMap K L)) k := by
  induction k with
  | zero => rw [wong_zero, wong_zero, extendField_bot]
  | succ k ih => rw [wong_succ, wong_succ, extendField_matImage, extendField_comap, ih]

/-- The limit of the second Wong sequence over `L` is the extension of the limit over `K`. -/
theorem extendField_wongLimit {ι : Type*} (A₀ : Matrix m n K) (A : ι → Matrix m n K) :
    extendField L (wongLimit A₀ A) = wongLimit (A₀.map (algebraMap K L)) (fun i => (A i).map (algebraMap K L)) := by
  rw [wongLimit, wongLimit, extendField_iSup]
  exact iSup_congr fun k => extendField_wong A₀ A k

/-- `(A₀⁻¹ W∞) ⊗_K L` is the subspace `A₀⁻¹ W∞` computed over `L`. -/
theorem extendField_comap_wongLimit {ι : Type*} (A₀ : Matrix m n K) (A : ι → Matrix m n K) :
    extendField L ((wongLimit A₀ A).comap A₀.mulVecLin) =
      (wongLimit (A₀.map (algebraMap K L)) (fun i => (A i).map (algebraMap K L))).comap
        (A₀.map (algebraMap K L)).mulVecLin := by
  rw [extendField_comap, extendField_wongLimit]

/-- The Wong certificate holds over `L` iff it holds over `K`. -/
theorem isWongCertificate_map {ι : Type*} (A₀ : Matrix m n K) (A : ι → Matrix m n K) :
    IsWongCertificate (A₀.map (algebraMap K L)) (fun i => (A i).map (algebraMap K L)) ↔ IsWongCertificate A₀ A := by
  rw [IsWongCertificate, IsWongCertificate, ← extendField_wongLimit A₀ A, ← extendField_range A₀,
    extendField_le_extendField_iff]

/-- [FSG23] Lemma 6.3 transferred to `L`: if `A₀ ∈ 𝒜` has the Wong certificate, then `(A₀⁻¹ W∞) ⊗_K L` is the
smallest shrunk subspace of `𝒜 ⊗_K L`. -/
theorem isSmallestShrunk_extendField {ι : Type*} {A₀ : Matrix m n K} {A : ι → Matrix m n K}
    (hA₀ : A₀ ∈ Submodule.span K (Set.range A)) (hc : IsWongCertificate A₀ A) :
    IsSmallestShrunk (fun i => (A i).map (algebraMap K L)) (extendField L ((wongLimit A₀ A).comap A₀.mulVecLin)) := by
  rw [extendField_comap_wongLimit]
  exact isSmallestShrunk_comap_wongLimit (map_mem_span hA₀) ((isWongCertificate_map A₀ A).2 hc)

/-- [FSG23] §6.2 transferred to `L`: if `Σᵢ Aᵢ ⊗ Xᵢ` (over `K`) has the Wong certificate in `𝒜^{d}`, `d > 0`, then the
extension of the `K`-slice `U₀*` of `U* = (Σᵢ Aᵢ ⊗ Xᵢ)⁻¹ W∞` is the smallest shrunk subspace of `𝒜 ⊗_K L`. -/
theorem isSmallestShrunk_extendField_slice_of_certificate {ι : Type*} [Fintype ι] {A : ι → Matrix m n K} {d : ℕ}
    (hd : 0 < d) (X : ι → Matrix (Fin d) (Fin d) K) (hc : IsWongCertificate (blowupMatrix A X) (blowup A d)) :
    IsSmallestShrunk (fun i => (A i).map (algebraMap K L))
      (extendField L (slice ((wongLimit (blowupMatrix A X) (blowup A d)).comap (blowupMatrix A X).mulVecLin))) := by
  have h := isSmallestShrunk_extendField (L := L) (blowupMatrix_mem_span A X) hc
  rw [blowup_map] at h
  rw [extendField_slice]
  exact h.of_blowup hd

end Finite

end ExtendField

end ShortestVectorLIP.ShrunkSubspace
