import Mathlib
import ShortestVectorLIP.ShrunkSubspace.SmallCertificate

/-!
# Entry bounds for the limit of the second Wong sequence ([FSG23] Lemma 6.4, [IKQS15] Lemma 10)

Let `A₀` and the family `A = (A_g)` be integer `m × n` matrices with entries at most `M₀` and `M` in absolute value,
and suppose the Wong certificate `W∞ ⊆ im A₀` holds over `ℚ` ([IKQS15] Lemma 9). This file shows that the preimage
`A₀⁻¹(W∞)` (the smallest shrunk subspace, [FSG23] Lemma 6.3) is spanned by integer vectors with entries at most
`(N (M₀ + 1) (M + 1)) ^ (7 N²)`, where `N = |m| + |n| + 1` (`exists_int_span_comap_wongLimit`).

The proof follows [FSG23] Lemma 6.4 and [IKQS15] Lemma 10, with an explicit integer pseudo-inverse in place of the
Gaussian elimination of [FSG23] App. A.2.

* **Pseudo-inverse.** Let `S = A₀[I, J]` be a nonsingular `r × r` minor, `r = rank A₀`
  (`exists_submatrix_det_ne_zero`), and `δ = det S`. The integer matrix `A♯ = E_J adj(S) π_I` (`minorPinv`) satisfies
  `A₀ A♯ A₀ = δ A₀` (`mul_minorPinv_mul_self`), by the rank factorization `A₀ = A₀[:, J] S⁻¹ A₀[I, :]`
  (`submatrix_mul_adjugate_mul_submatrix`). Hence `A₀ A♯ w = δ w` on `im A₀`
  (`mulVec_intCast_minorPinv_mulVec_of_mem_range`), and `ker A₀` is spanned by the columns
  `κ_j = δ e_j − E_J adj(S) A₀[I, j]` of the integer matrix `κ = δ 1 − A♯ A₀` (`minorKernel`,
  `ker_intCast_eq_span_minorKernel`). This is the pseudo-inverse of [IKQS15] p. 9, scaled by `δ`; no nonsingular or
  square pseudo-inverse is needed. Entry bounds: `abs_minorPinv_apply_le`, `abs_minorKernel_apply_le`.
* **Recursion.** For `W ⊆ im A₀`, `A₀⁻¹(W) = A♯(W) + ker A₀` (`comap_eq_map_minorPinv_sup_ker`). Under the
  certificate every `W_k` lies in `im A₀`, so `W_{k+1} = Σ_g (A_g A♯)(W_k) + 𝒜(ker A₀)`
  (`wong_succ_eq_of_le_range`), as in the proof of [IKQS15] Lemma 10.
* **Integer spanning sets.** Hence `W_k` is spanned by the integer vectors `(A_{g_t} A♯) ⋯ (A_{g_1} A♯) A_{g_0} κ_j`,
  `t < k`, with `κ_j` the columns of `δ 1 − A♯ A₀` (`wongIntGens`, `span_wongIntGens_eq_wong`). One family member is
  used per factor, so the entry bounds do not depend on the number of family members. The sequence stabilizes after
  `|m|` steps, and `A₀⁻¹(W∞)` is spanned by `A♯` of these vectors and the `κ_j`.

The constant `7`: with `L = N (M₀ + 1) (M + 1)`, the entries of `A♯` are at most `L^{N+2}` and those of `κ` at most
`L^{N+5}`. The vectors `A_{g_0} κ_j` have entries at most `L^{N+7}`, and each factor `A_g A♯` multiplies the entry bound
by at most `|m| |n| M L^{N+2} ≤ L^{N+5}`. With at most `|m| ≤ N` factors and a final `A♯`, the exponent is
`1 + (N + 2) + (N + 7) + N (N + 5) = N² + 7N + 10 ≤ 7N²` for `N ≥ 2` (the case `n = ∅` is vacuous).
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module

/-! ### The pseudo-inverse of a maximal nonsingular minor -/

section PseudoInverse

variable {m n : Type*}

/-- The pseudo-inverse `A♯ = E_J · adj(A[I, J]) · π_I` built from an `r × r` minor `A[I, J]` ([IKQS15] p. 9, [FSG23]
App. A.2): `π_I` selects the rows `I` and `E_J` places a vector indexed by `Fin r` on the columns `J`. Over `ℤ` it is an
integer matrix. If `A[I, J]` is a nonsingular maximal minor, then `A A♯ w = det(A[I, J]) w` on the range of `A`
(`mulVec_minorPinv_mulVec_of_mem_range`). -/
def minorPinv [DecidableEq m] [DecidableEq n] {R : Type*} [CommRing R] (A : Matrix m n R) {r : ℕ} (I : Fin r → m)
    (J : Fin r → n) : Matrix n m R :=
  (1 : Matrix n n R).submatrix id J * (A.submatrix I J).adjugate * (1 : Matrix m m R).submatrix I id

/-- The kernel matrix `κ = det(A[I, J]) 1 − A♯ A` of a minor `A[I, J]`, `A♯ = minorPinv A I J`. Its `j`-th column is
`det(A[I, J]) e_j − E_J adj(A[I, J]) A[I, j]`, and the columns indexed by `J` vanish (`minorKernel_col_eq_zero`). Over
`ℤ` it is an integer matrix; for a nonsingular maximal minor its columns span `ker A`
(`ker_mulVecLin_eq_span_minorKernel`, `ker_intCast_eq_span_minorKernel`). -/
def minorKernel [Fintype m] [DecidableEq m] [DecidableEq n] {R : Type*} [CommRing R] (A : Matrix m n R) {r : ℕ}
    (I : Fin r → m) (J : Fin r → n) : Matrix n n R :=
  (A.submatrix I J).det • (1 : Matrix n n R) - minorPinv A I J * A

private theorem mul_one_submatrix_id' [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] (A : Matrix m n R)
    {r : ℕ} (J : Fin r → n) : A * (1 : Matrix n n R).submatrix id J = A.submatrix id J := by
  ext i k
  simp [Matrix.mul_apply, Matrix.one_apply]

private theorem one_submatrix_id_mul' [Fintype m] [DecidableEq m] {R : Type*} [CommRing R] (A : Matrix m n R)
    {r : ℕ} (I : Fin r → m) : (1 : Matrix m m R).submatrix I id * A = A.submatrix I id := by
  ext k j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- `A A♯ A = A[:, J] adj(A[I, J]) A[I, :]`. -/
theorem mul_minorPinv_mul [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {R : Type*} [CommRing R]
    (A : Matrix m n R) {r : ℕ} (I : Fin r → m) (J : Fin r → n) :
    A * minorPinv A I J * A = A.submatrix id J * (A.submatrix I J).adjugate * A.submatrix I id := by
  rw [minorPinv, show A * ((1 : Matrix n n R).submatrix id J * (A.submatrix I J).adjugate *
      (1 : Matrix m m R).submatrix I id) * A = (A * (1 : Matrix n n R).submatrix id J) * (A.submatrix I J).adjugate *
      ((1 : Matrix m m R).submatrix I id * A) by simp only [Matrix.mul_assoc],
    mul_one_submatrix_id', one_submatrix_id_mul']

/-- The columns of the kernel matrix indexed by `J` vanish: `A♯ A[:, J] = det(A[I, J]) E_J`. -/
theorem minorKernel_col_eq_zero [Fintype m] [DecidableEq m] [DecidableEq n] {R : Type*} [CommRing R]
    (A : Matrix m n R) {r : ℕ} (I : Fin r → m) (J : Fin r → n) (k : Fin r) : (minorKernel A I J).col (J k) = 0 := by
  have h : minorPinv A I J * A.submatrix id J = (A.submatrix I J).det • (1 : Matrix n n R).submatrix id J := by
    rw [minorPinv, Matrix.mul_assoc, one_submatrix_id_mul',
      show (A.submatrix id J).submatrix I id = A.submatrix I J from rfl, Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.mul_smul, Matrix.mul_one]
  funext i
  have hi : (minorPinv A I J * A) i (J k) = (A.submatrix I J).det * (1 : Matrix n n R) i (J k) :=
    congrFun (congrFun h i) k
  rw [Matrix.col_apply, minorKernel, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hi, sub_self, Pi.zero_apply]

/-- The pseudo-inverse commutes with ring homomorphisms. -/
theorem minorPinv_map [DecidableEq m] [DecidableEq n] {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix m n R) {r : ℕ} (I : Fin r → m) (J : Fin r → n) :
    (minorPinv A I J).map f = minorPinv (A.map f) I J := by
  rw [minorPinv, minorPinv, Matrix.map_mul, Matrix.map_mul, ← Matrix.submatrix_map, ← Matrix.submatrix_map,
    Matrix.map_one f f.map_zero f.map_one, Matrix.map_one f f.map_zero f.map_one, ← RingHom.mapMatrix_apply,
    RingHom.map_adjugate, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]

/-- The integer pseudo-inverse, cast to `ℚ`, is the pseudo-inverse of the cast matrix. -/
theorem minorPinv_map_intCast [DecidableEq m] [DecidableEq n] (A : Matrix m n ℤ) {r : ℕ} (I : Fin r → m)
    (J : Fin r → n) : (minorPinv A I J).map (Int.cast : ℤ → ℚ) = minorPinv (A.map (Int.cast : ℤ → ℚ)) I J :=
  minorPinv_map (Int.castRingHom ℚ) A I J

/-- The kernel matrix commutes with ring homomorphisms. -/
theorem minorKernel_map [Fintype m] [DecidableEq m] [DecidableEq n] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix m n R) {r : ℕ} (I : Fin r → m) (J : Fin r → n) :
    (minorKernel A I J).map f = minorKernel (A.map f) I J := by
  have hδ : f (A.submatrix I J).det = ((A.map f).submatrix I J).det := f.map_det_submatrix A I J
  have hmul : (minorPinv A I J * A).map f = minorPinv (A.map f) I J * A.map f := by
    rw [Matrix.map_mul, minorPinv_map]
  rw [minorKernel, minorKernel, ← hδ, ← hmul]
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The integer kernel matrix, cast to `ℚ`, is the kernel matrix of the cast matrix. -/
theorem minorKernel_map_intCast [Fintype m] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℤ) {r : ℕ}
    (I : Fin r → m) (J : Fin r → n) :
    (minorKernel A I J).map (Int.cast : ℤ → ℚ) = minorKernel (A.map (Int.cast : ℤ → ℚ)) I J :=
  minorKernel_map (Int.castRingHom ℚ) A I J

variable {K : Type*} [Field K]

/-- **Rank factorization through a maximal minor.** If `A` has rank `r` and the `r × r` minor `S = A[I, J]` is
nonsingular, then `A[:, J] adj(S) A[I, :] = det(S) A`, that is `A = A[:, J] S⁻¹ A[I, :]`. -/
theorem submatrix_mul_adjugate_mul_submatrix [Fintype m] [Fintype n] (A : Matrix m n K) {r : ℕ} (I : Fin r → m)
    (J : Fin r → n) (hr : A.rank = r) (hS : (A.submatrix I J).det ≠ 0) :
    A.submatrix id J * (A.submatrix I J).adjugate * A.submatrix I id = (A.submatrix I J).det • A := by
  have hCinj : Function.Injective (A.submatrix id J).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    exact Matrix.eq_zero_of_mulVec_eq_zero hS (funext fun l => congrFun hc (I l))
  have hCrange : LinearMap.range (A.submatrix id J).mulVecLin = LinearMap.range A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
      exact Submodule.span_mono (Set.range_subset_iff.mpr fun k => ⟨J k, rfl⟩)
    · rw [LinearMap.finrank_range_of_inj hCinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← hr]
      rfl
  ext i j
  obtain ⟨c, hc⟩ : A.col j ∈ LinearMap.range (A.submatrix id J).mulVecLin := by
    rw [hCrange, Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hc' : ∀ i, ((A.submatrix id J) *ᵥ c) i = A i j := fun i => congrFun hc i
  have hR : (fun k => A (I k) j) = A.submatrix I J *ᵥ c := funext fun k => (hc' (I k)).symm
  calc (A.submatrix id J * (A.submatrix I J).adjugate * A.submatrix I id) i j
      = ((A.submatrix id J * (A.submatrix I J).adjugate) *ᵥ fun k => A (I k) j) i := rfl
    _ = ((A.submatrix id J * (A.submatrix I J).adjugate) *ᵥ (A.submatrix I J *ᵥ c)) i := by rw [hR]
    _ = ((A.submatrix id J * ((A.submatrix I J).adjugate * A.submatrix I J)) *ᵥ c) i := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = ((A.submatrix I J).det • ((A.submatrix id J) *ᵥ c)) i := by
        rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
    _ = ((A.submatrix I J).det • A) i j := by rw [Pi.smul_apply, hc', Matrix.smul_apply]

/-- **The pseudo-inverse identity** `A A♯ A = det(A[I, J]) A` for a nonsingular maximal minor `A[I, J]`. -/
theorem mul_minorPinv_mul_self [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n K) {r : ℕ}
    (I : Fin r → m) (J : Fin r → n) (hr : A.rank = r) (hS : (A.submatrix I J).det ≠ 0) :
    A * minorPinv A I J * A = (A.submatrix I J).det • A := by
  rw [mul_minorPinv_mul, submatrix_mul_adjugate_mul_submatrix A I J hr hS]

/-- `A A♯ w = det(A[I, J]) w` for `w` in the range of `A` ([IKQS15] p. 9: `A♯` inverts `A` on its range, up to the
scalar `det(A[I, J])`). -/
theorem mulVec_minorPinv_mulVec_of_mem_range [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) {r : ℕ} (I : Fin r → m) (J : Fin r → n) (hr : A.rank = r) (hS : (A.submatrix I J).det ≠ 0)
    {w : m → K} (hw : w ∈ LinearMap.range A.mulVecLin) :
    A *ᵥ (minorPinv A I J *ᵥ w) = (A.submatrix I J).det • w := by
  obtain ⟨v, rfl⟩ := hw
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_minorPinv_mul_self A I J hr hS,
    Matrix.smul_mulVec]

/-- The kernel of `A` is the range of the kernel matrix `det(A[I, J]) 1 − A♯ A`. -/
theorem ker_mulVecLin_eq_range_minorKernel [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) {r : ℕ} (I : Fin r → m) (J : Fin r → n) (hr : A.rank = r)
    (hS : (A.submatrix I J).det ≠ 0) :
    LinearMap.ker A.mulVecLin = LinearMap.range (minorKernel A I J).mulVecLin := by
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    refine ⟨((A.submatrix I J).det)⁻¹ • v, ?_⟩
    rw [Matrix.mulVecLin_apply, minorKernel, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, sub_zero, smul_smul, inv_mul_cancel₀ hS, one_smul]
  · rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, minorKernel, Matrix.mulVec_mulVec,
      Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, mul_minorPinv_mul_self A I J hr hS, sub_self,
      Matrix.zero_mulVec]

/-- The kernel of `A` is spanned by the columns `det(A[I, J]) e_j − E_J adj(A[I, J]) A[I, j]` of the kernel matrix. -/
theorem ker_mulVecLin_eq_span_minorKernel [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) {r : ℕ} (I : Fin r → m) (J : Fin r → n) (hr : A.rank = r)
    (hS : (A.submatrix I J).det ≠ 0) :
    LinearMap.ker A.mulVecLin = Submodule.span K (Set.range (minorKernel A I J).col) := by
  rw [ker_mulVecLin_eq_range_minorKernel A I J hr hS, Matrix.range_mulVecLin]

/-- **Preimages through the pseudo-inverse** ([IKQS15] proof of Lemma 10): for a subspace `W ⊆ im A`,
`A⁻¹(W) = A♯(W) + ker A`. -/
theorem comap_eq_map_minorPinv_sup_ker [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n K)
    {r : ℕ} (I : Fin r → m) (J : Fin r → n) (hr : A.rank = r) (hS : (A.submatrix I J).det ≠ 0)
    {W : Submodule K (m → K)} (hW : W ≤ LinearMap.range A.mulVecLin) :
    W.comap A.mulVecLin = W.map (minorPinv A I J).mulVecLin ⊔ LinearMap.ker A.mulVecLin := by
  apply le_antisymm
  · intro v hv
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply] at hv
    have hrange : A *ᵥ v ∈ LinearMap.range A.mulVecLin := hW hv
    rw [Submodule.mem_sup]
    refine ⟨((A.submatrix I J).det)⁻¹ • (minorPinv A I J *ᵥ (A *ᵥ v)), ?_,
      v - ((A.submatrix I J).det)⁻¹ • (minorPinv A I J *ᵥ (A *ᵥ v)), ?_, add_sub_cancel _ _⟩
    · rw [← Matrix.mulVec_smul]
      exact ⟨((A.submatrix I J).det)⁻¹ • (A *ᵥ v), W.smul_mem _ hv, rfl⟩
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_smul,
        mulVec_minorPinv_mulVec_of_mem_range A I J hr hS hrange, smul_smul, inv_mul_cancel₀ hS, one_smul, sub_self]
  · refine sup_le ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        mulVec_minorPinv_mulVec_of_mem_range A I J hr hS (hW hw)]
      exact W.smul_mem _ hw
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      rw [Submodule.mem_comap, hv]
      exact W.zero_mem

private theorem intCast_det_submatrix_ne_zero' (A₀ : Matrix m n ℤ) {r : ℕ} (I : Fin r → m)
    (J : Fin r → n) (hS : (A₀.submatrix I J).det ≠ 0) : ((A₀.map (Int.cast : ℤ → ℚ)).submatrix I J).det ≠ 0 := by
  have hδ : (((A₀.submatrix I J).det : ℤ) : ℚ) = ((A₀.map (Int.cast : ℤ → ℚ)).submatrix I J).det :=
    (Int.castRingHom ℚ).map_det_submatrix A₀ I J
  rw [← hδ]
  exact_mod_cast hS

/-- An integer matrix has a nonsingular integer minor whose size is its rank over `ℚ`, on injectively chosen rows and
columns. -/
theorem exists_intCast_submatrix_det_ne_zero [Fintype m] [Fintype n] (A₀ : Matrix m n ℤ) :
    ∃ (I : Fin (A₀.map (Int.cast : ℤ → ℚ)).rank ↪ m) (J : Fin (A₀.map (Int.cast : ℤ → ℚ)).rank ↪ n),
      (A₀.submatrix I J).det ≠ 0 := by
  obtain ⟨I, J, h⟩ := exists_submatrix_det_ne_zero (A₀.map (Int.cast : ℤ → ℚ))
  refine ⟨I, J, fun h0 => h ?_⟩
  have h1 := (Int.castRingHom ℚ).map_det_submatrix A₀ I J
  rw [h0, map_zero] at h1
  exact h1.symm

/-- **[IKQS15] p. 9, integer form.** Let `A₀` be an integer matrix with a nonsingular maximal minor `A₀[I, J]`
(`r = rank A₀`). The integer matrix `A♯ = minorPinv A₀ I J` satisfies `A₀ A♯ w = det(A₀[I, J]) w` for every rational
`w` in the range of `A₀`. -/
theorem mulVec_intCast_minorPinv_mulVec_of_mem_range [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A₀ : Matrix m n ℤ) {r : ℕ} (I : Fin r → m) (J : Fin r → n) (hr : (A₀.map (Int.cast : ℤ → ℚ)).rank = r)
    (hS : (A₀.submatrix I J).det ≠ 0) {w : m → ℚ}
    (hw : w ∈ LinearMap.range (A₀.map (Int.cast : ℤ → ℚ)).mulVecLin) :
    A₀.map (Int.cast : ℤ → ℚ) *ᵥ ((minorPinv A₀ I J).map (Int.cast : ℤ → ℚ) *ᵥ w) =
      (((A₀.submatrix I J).det : ℤ) : ℚ) • w := by
  have hδ : (((A₀.submatrix I J).det : ℤ) : ℚ) = ((A₀.map (Int.cast : ℤ → ℚ)).submatrix I J).det :=
    (Int.castRingHom ℚ).map_det_submatrix A₀ I J
  rw [minorPinv_map_intCast, hδ]
  exact mulVec_minorPinv_mulVec_of_mem_range _ I J hr (intCast_det_submatrix_ne_zero' A₀ I J hS) hw

/-- **The integer kernel vectors span the kernel.** Let `A₀` be an integer matrix with a nonsingular maximal minor
`A₀[I, J]` (`r = rank A₀`). The kernel of `A₀` over `ℚ` is spanned by the integer vectors
`det(A₀[I, J]) e_j − E_J adj(A₀[I, J]) A₀[I, j]`, the columns of `minorKernel A₀ I J`. -/
theorem ker_intCast_eq_span_minorKernel [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A₀ : Matrix m n ℤ) {r : ℕ} (I : Fin r → m) (J : Fin r → n) (hr : (A₀.map (Int.cast : ℤ → ℚ)).rank = r)
    (hS : (A₀.submatrix I J).det ≠ 0) :
    LinearMap.ker (A₀.map (Int.cast : ℤ → ℚ)).mulVecLin =
      Submodule.span ℚ (Set.range fun j => fun i => ((minorKernel A₀ I J i j : ℤ) : ℚ)) := by
  rw [ker_mulVecLin_eq_span_minorKernel _ I J hr (intCast_det_submatrix_ne_zero' A₀ I J hS),
    ← minorKernel_map_intCast]
  rfl

end PseudoInverse

/-! ### The second Wong sequence through the pseudo-inverse -/

section WongRecursion

variable {K : Type*} [Field K] {ι m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
private theorem matImage_sup_eq' (A : ι → Matrix m n K) (U U' : Submodule K (n → K)) :
    matImage A (U ⊔ U') = matImage A U ⊔ matImage A U' := by
  simp only [matImage, Submodule.map_sup, iSup_sup_eq]

omit [Fintype m] in
private theorem matImage_map_eq' {p : Type*} [Fintype p] (A : ι → Matrix m n K) (B : Matrix n p K)
    (U : Submodule K (p → K)) : matImage A (U.map B.mulVecLin) = ⨆ i, U.map (A i * B).mulVecLin := by
  simp only [matImage, ← Submodule.map_comp, Matrix.mulVecLin_mul]

omit [Fintype m] in
private theorem matImage_span_eq' (A : ι → Matrix m n K) (s : Set (n → K)) :
    matImage A (Submodule.span K s) = Submodule.span K (⋃ i, (A i).mulVecLin '' s) := by
  simp only [matImage, Submodule.map_span, Submodule.span_iUnion]

omit [Fintype m] in
private theorem wong_le_wong_succ' (A₀ : Matrix m n K) (A : ι → Matrix m n K) (k : ℕ) :
    wong A₀ A k ≤ wong A₀ A (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wong_succ, wong_succ A₀ A (k + 1)]
    exact iSup_mono fun i => Submodule.map_mono (Submodule.comap_mono ih)

omit [Fintype m] in
private theorem wong_add_eq_of_eq_succ' (A₀ : Matrix m n K) (A : ι → Matrix m n K) {j : ℕ}
    (hj : wong A₀ A j = wong A₀ A (j + 1)) (i : ℕ) : wong A₀ A (j + i) = wong A₀ A j := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← add_assoc, wong_succ, ih, ← wong_succ, ← hj]

private theorem exists_wong_eq_succ' (A₀ : Matrix m n K) (A : ι → Matrix m n K) :
    ∃ j ≤ Fintype.card m, wong A₀ A j = wong A₀ A (j + 1) := by
  by_contra hcon
  have key : ∀ k ≤ Fintype.card m + 1, k ≤ finrank K (wong A₀ A k) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hlt : wong A₀ A k < wong A₀ A (k + 1) :=
        lt_of_le_of_ne (wong_le_wong_succ' A₀ A k) fun h => hcon ⟨k, by omega, h⟩
      have h2 := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have h1 := key (Fintype.card m + 1) le_rfl
  have h2 : finrank K (wong A₀ A (Fintype.card m + 1)) ≤ Fintype.card m :=
    (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card K).le
  omega

/-- The second Wong sequence stabilizes after `|m|` steps: `W∞ = W_{|m|}` ([IKQS15] §3.1). -/
private theorem wongLimit_eq_wong_card' (A₀ : Matrix m n K) (A : ι → Matrix m n K) :
    wongLimit A₀ A = wong A₀ A (Fintype.card m) := by
  obtain ⟨j, hj, hjeq⟩ := exists_wong_eq_succ' A₀ A
  have hmono : Monotone (wong A₀ A) := monotone_nat_of_le_succ (wong_le_wong_succ' A₀ A)
  apply le_antisymm
  · refine iSup_le fun k => ?_
    rcases le_total k (Fintype.card m) with hk | hk
    · exact hmono hk
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (hj.trans hk)
      obtain ⟨i', hi'⟩ := Nat.exists_eq_add_of_le hj
      rw [wong_add_eq_of_eq_succ' A₀ A hjeq i, hi', wong_add_eq_of_eq_succ' A₀ A hjeq i']
  · exact le_iSup (wong A₀ A) _

/-- **The Wong recursion through the pseudo-inverse** ([IKQS15] proof of Lemma 10). If `W_k ⊆ im A₀`, then
`W_{k+1} = Σ_g (A_g A♯)(W_k) + 𝒜(ker A₀)`. -/
theorem wong_succ_eq_of_le_range [DecidableEq m] [DecidableEq n] (A₀ : Matrix m n K) (A : ι → Matrix m n K)
    {r : ℕ} (I : Fin r → m) (J : Fin r → n) (hr : A₀.rank = r) (hS : (A₀.submatrix I J).det ≠ 0) {k : ℕ}
    (hk : wong A₀ A k ≤ LinearMap.range A₀.mulVecLin) :
    wong A₀ A (k + 1) = (⨆ g, (wong A₀ A k).map (A g * minorPinv A₀ I J).mulVecLin) ⊔
      matImage A (LinearMap.ker A₀.mulVecLin) := by
  rw [wong_succ, comap_eq_map_minorPinv_sup_ker A₀ I J hr hS hk, matImage_sup_eq', matImage_map_eq']

end WongRecursion

/-! ### Integer spanning sets -/

section IntegerSpan

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]

/-- The integer vectors spanning the second Wong sequence ([FSG23] Lemma 6.4, [IKQS15] Lemma 10).
`wongIntGens A P κ k` consists of the vectors `(A_{g_t} P) ⋯ (A_{g_1} P) A_{g_0} κ_j` with `t < k`, where `κ_j` is the
`j`-th column of `κ`. With `P = A♯` and `κ = δ 1 − A♯ A₀`, they span `W_k` under the Wong certificate
(`span_wongIntGens_eq_wong`). -/
def wongIntGens (A : ι → Matrix m n ℤ) (P : Matrix n m ℤ) (κ : Matrix n n ℤ) : ℕ → Finset (m → ℤ)
  | 0 => ∅
  | k + 1 => (Finset.univ ×ˢ wongIntGens A P κ k).image (fun x => (A x.1 * P) *ᵥ x.2) ∪
      (Finset.univ : Finset (ι × n)).image (fun x => A x.1 *ᵥ κ.col x.2)

omit [Fintype ι] [Fintype m] in
private theorem intCast_mulVec_eq' {p : Type*} (M : Matrix p n ℤ) (v : n → ℤ) :
    (fun i => (((M *ᵥ v) i : ℤ) : ℚ)) = M.map (Int.cast : ℤ → ℚ) *ᵥ fun j => (v j : ℚ) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

omit [Fintype ι] [Fintype m] [Fintype n] in
private theorem intCast_map_mul' {p q o : Type*} [Fintype q] (L : Matrix p q ℤ) (M : Matrix q o ℤ) :
    (L * M).map (Int.cast : ℤ → ℚ) = L.map (Int.cast : ℤ → ℚ) * M.map (Int.cast : ℤ → ℚ) :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

/-- One step of the integer spanning sets: the span of `wongIntGens (k + 1)` is
`Σ_g (A_g P)(span (wongIntGens k)) + 𝒜(span of the columns of κ)`. -/
theorem span_wongIntGens_succ (A : ι → Matrix m n ℤ) (P : Matrix n m ℤ) (κ : Matrix n n ℤ) (k : ℕ) :
    Submodule.span ℚ ((fun v : m → ℤ => fun i => (v i : ℚ)) '' ↑(wongIntGens A P κ (k + 1))) =
      (⨆ g, (Submodule.span ℚ ((fun v : m → ℤ => fun i => (v i : ℚ)) '' ↑(wongIntGens A P κ k))).map
          ((A g).map (Int.cast : ℤ → ℚ) * P.map (Int.cast : ℤ → ℚ)).mulVecLin) ⊔
        matImage (fun g => (A g).map (Int.cast : ℤ → ℚ))
          (Submodule.span ℚ (Set.range (κ.map (Int.cast : ℤ → ℚ)).col)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    simp only [wongIntGens, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and, Prod.exists] at hv
    rcases hv with ⟨g, u, hu, rfl⟩ | ⟨g, j, rfl⟩
    · refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem g ⟨fun i => (u i : ℚ),
        Submodule.subset_span ⟨u, hu, rfl⟩, ?_⟩)
      rw [Matrix.mulVecLin_apply, ← intCast_map_mul']
      exact (intCast_mulVec_eq' _ _).symm
    · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem g ⟨(κ.map (Int.cast : ℤ → ℚ)).col j,
        Submodule.subset_span ⟨j, rfl⟩, ?_⟩)
      rw [Matrix.mulVecLin_apply]
      exact (intCast_mulVec_eq' _ _).symm
  · refine sup_le (iSup_le fun g => ?_) (iSup_le fun g => ?_)
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨u, hu, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Submodule.subset_span ⟨(A g * P) *ᵥ u, ?_, ?_⟩
      · simp only [wongIntGens, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
          Finset.mem_product, Finset.mem_univ, true_and]
        exact Or.inl ⟨(g, u), hu, rfl⟩
      · rw [Matrix.mulVecLin_apply, ← intCast_map_mul']
        exact intCast_mulVec_eq' _ _
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Submodule.subset_span ⟨A g *ᵥ κ.col j, ?_, ?_⟩
      · simp only [wongIntGens, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
          Finset.mem_product, Finset.mem_univ, true_and]
        exact Or.inr ⟨(g, j), rfl⟩
      · rw [Matrix.mulVecLin_apply]
        exact intCast_mulVec_eq' _ _

/-- **Integer spanning sets for the Wong sequence** ([FSG23] Lemma 6.4, [IKQS15] Lemma 10). Under the Wong certificate,
`W_k` is spanned by `wongIntGens A A♯ κ k`, where `A♯ = minorPinv A₀ I J` and `κ = minorKernel A₀ I J` for a
nonsingular maximal minor `A₀[I, J]`. -/
theorem span_wongIntGens_eq_wong [DecidableEq m] [DecidableEq n] (A₀ : Matrix m n ℤ) (A : ι → Matrix m n ℤ) {r : ℕ}
    (I : Fin r → m) (J : Fin r → n) (hr : (A₀.map (Int.cast : ℤ → ℚ)).rank = r)
    (hS : ((A₀.map (Int.cast : ℤ → ℚ)).submatrix I J).det ≠ 0)
    (hc : IsWongCertificate (A₀.map (Int.cast : ℤ → ℚ)) fun g => (A g).map (Int.cast : ℤ → ℚ)) (k : ℕ) :
    Submodule.span ℚ ((fun v : m → ℤ => fun i => (v i : ℚ)) ''
        ↑(wongIntGens A (minorPinv A₀ I J) (minorKernel A₀ I J) k)) =
      wong (A₀.map (Int.cast : ℤ → ℚ)) (fun g => (A g).map (Int.cast : ℤ → ℚ)) k := by
  induction k with
  | zero => simp [wongIntGens]
  | succ k ih =>
    rw [span_wongIntGens_succ, ih, minorPinv_map_intCast, minorKernel_map_intCast,
      ← ker_mulVecLin_eq_span_minorKernel _ I J hr hS,
      wong_succ_eq_of_le_range _ _ I J hr hS ((le_iSup (wong _ _) k).trans hc)]

end IntegerSpan

/-! ### Entry bounds -/

section Bounds

private theorem abs_mulVec_apply_le' {p q : Type*} [Fintype q] {M : Matrix p q ℤ} {v : q → ℤ} {a b : ℤ}
    (hM : ∀ i j, |M i j| ≤ a) (hv : ∀ j, |v j| ≤ b) (i : p) :
    |(M *ᵥ v) i| ≤ Fintype.card q * (a * b) := by
  calc |(M *ᵥ v) i| = |∑ j, M i j * v j| := rfl
    _ ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : q, a * b := by
        gcongr with j
        rw [abs_mul]
        exact mul_le_mul (hM i j) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hM i j))
    _ = Fintype.card q * (a * b) := by simp

private theorem abs_mul_apply_le' {p q o : Type*} [Fintype q] {M : Matrix p q ℤ} {N : Matrix q o ℤ} {a b : ℤ}
    (hM : ∀ i j, |M i j| ≤ a) (hN : ∀ i j, |N i j| ≤ b) (i : p) (k : o) :
    |(M * N) i k| ≤ Fintype.card q * (a * b) :=
  abs_mulVec_apply_le' (v := fun j => N j k) hM (fun j => hN j k) i

private theorem abs_det_le' {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} {x : ℤ} (hS : ∀ i j, |S i j| ≤ x) :
    |S.det| ≤ r.factorial * x ^ r := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := S) (x := x) (fun i j => by simpa using hS i j)
  simpa [Fintype.card_fin, nsmul_eq_mul] using h

private theorem abs_adjugate_le' {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} {x : ℤ} (hx : 1 ≤ x)
    (hS : ∀ i j, |S i j| ≤ x) (i j : Fin r) : |S.adjugate i j| ≤ r.factorial * x ^ r := by
  rw [Matrix.adjugate_apply]
  refine abs_det_le' fun a b => ?_
  by_cases ha : a = j
  · subst ha
    rw [Matrix.updateRow_self]
    by_cases hb : b = i
    · subst hb
      simpa using hx
    · rw [Pi.single_eq_of_ne hb, abs_zero]
      linarith
  · rw [Matrix.updateRow_ne ha]
    exact hS a b

private theorem factorial_mul_pow_le' {r N : ℕ} (hrN : r ≤ N) {x : ℤ} (hx : 0 ≤ x) :
    (r.factorial : ℤ) * x ^ r ≤ ((N : ℤ) * x) ^ r := by
  rw [mul_pow]
  gcongr
  exact_mod_cast (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left hrN r)

/-- **Entry bound for the integer pseudo-inverse** ([FSG23] App. A.2, crude form via `Matrix.det_le`): if
`|A i j| ≤ M₀`, then `|A♯ j i| ≤ r² · r! (M₀ + 1)ʳ`. -/
theorem abs_minorPinv_apply_le {m n : Type*} [DecidableEq m] [DecidableEq n] (A : Matrix m n ℤ) {r : ℕ}
    (I : Fin r → m) (J : Fin r → n) {M₀ : ℕ} (hA : ∀ i j, |A i j| ≤ M₀) (j : n) (i : m) :
    |minorPinv A I J j i| ≤ (r : ℤ) ^ 2 * (r.factorial * ((M₀ : ℤ) + 1) ^ r) := by
  have hSb : ∀ a b, |A.submatrix I J a b| ≤ (M₀ : ℤ) + 1 := fun a b => (hA _ _).trans (by linarith)
  have hEJ : ∀ a b, |((1 : Matrix n n ℤ).submatrix id J) a b| ≤ 1 := by
    intro a b
    rw [Matrix.submatrix_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hπ : ∀ a b, |((1 : Matrix m m ℤ).submatrix I id) a b| ≤ 1 := by
    intro a b
    rw [Matrix.submatrix_apply, Matrix.one_apply]
    split_ifs <;> simp
  have h1 : ∀ a b, |((1 : Matrix n n ℤ).submatrix id J * (A.submatrix I J).adjugate) a b| ≤
      r * (1 * (r.factorial * ((M₀ : ℤ) + 1) ^ r)) := fun a b => by
    simpa using abs_mul_apply_le' hEJ (abs_adjugate_le' (le_add_of_nonneg_left (Nat.cast_nonneg _)) hSb) a b
  calc |minorPinv A I J j i|
      ≤ (Fintype.card (Fin r) : ℤ) * (r * (1 * (r.factorial * ((M₀ : ℤ) + 1) ^ r)) * 1) :=
        abs_mul_apply_le' h1 hπ j i
    _ = (r : ℤ) ^ 2 * (r.factorial * ((M₀ : ℤ) + 1) ^ r) := by rw [Fintype.card_fin]; ring

/-- **Entry bound for the integer kernel vectors**: if `|A i j| ≤ M₀`, then the entries of the kernel matrix
`det(A[I, J]) 1 − A♯ A` are at most `r! (M₀ + 1)ʳ + |m| · r² · r! (M₀ + 1)ʳ · M₀`. -/
theorem abs_minorKernel_apply_le {m n : Type*} [Fintype m] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℤ)
    {r : ℕ} (I : Fin r → m) (J : Fin r → n) {M₀ : ℕ} (hA : ∀ i j, |A i j| ≤ M₀) (i j : n) :
    |minorKernel A I J i j| ≤ r.factorial * ((M₀ : ℤ) + 1) ^ r +
      Fintype.card m * ((r : ℤ) ^ 2 * (r.factorial * ((M₀ : ℤ) + 1) ^ r) * M₀) := by
  have hSb : ∀ a b, |A.submatrix I J a b| ≤ (M₀ : ℤ) + 1 := fun a b => (hA _ _).trans (by linarith)
  have hdet : |(A.submatrix I J).det| ≤ r.factorial * ((M₀ : ℤ) + 1) ^ r := abs_det_le' hSb
  have h1 : |(minorPinv A I J * A) i j| ≤
      Fintype.card m * ((r : ℤ) ^ 2 * (r.factorial * ((M₀ : ℤ) + 1) ^ r) * M₀) :=
    abs_mul_apply_le' (abs_minorPinv_apply_le A I J hA) hA i j
  have h2 : |((A.submatrix I J).det • (1 : Matrix n n ℤ)) i j| ≤ r.factorial * ((M₀ : ℤ) + 1) ^ r := by
    rw [Matrix.smul_apply, Matrix.one_apply]
    split_ifs
    · simpa using hdet
    · simp only [smul_zero, abs_zero]
      positivity
  calc |minorKernel A I J i j|
      = |((A.submatrix I J).det • (1 : Matrix n n ℤ)) i j - (minorPinv A I J * A) i j| := rfl
    _ ≤ _ := (abs_sub _ _).trans (add_le_add h2 h1)

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]

private theorem abs_le_of_mem_wongIntGens' {A : ι → Matrix m n ℤ} {P : Matrix n m ℤ} {κ : Matrix n n ℤ} {a p c : ℤ}
    (hA : ∀ g i j, |A g i j| ≤ a) (hP : ∀ i j, |P i j| ≤ p) (hκ : ∀ i j, |κ i j| ≤ c) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (k : ℕ) : ∀ v ∈ wongIntGens A P κ k, ∀ i,
      |v i| ≤ Fintype.card n * (a * c) * max 1 (Fintype.card m * (Fintype.card n * (a * p))) ^ k := by
  set c₁ := max 1 ((Fintype.card m : ℤ) * (Fintype.card n * (a * p))) with hc₁
  have hc₁1 : 1 ≤ c₁ := le_max_left _ _
  have hc₀ : 0 ≤ (Fintype.card n : ℤ) * (a * c) := by positivity
  induction k with
  | zero => intro v hv; simp [wongIntGens] at hv
  | succ k ih =>
    intro v hv i
    simp only [wongIntGens, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      true_and] at hv
    rcases hv with ⟨⟨g, u⟩, hu, rfl⟩ | ⟨⟨g, j⟩, rfl⟩
    · have hT : ∀ i i', |(A g * P) i i'| ≤ Fintype.card n * (a * p) := fun i i' => abs_mul_apply_le' (hA g) hP i i'
      have hpow : 0 ≤ c₁ ^ k := by positivity
      calc |((A g * P) *ᵥ u) i| ≤ Fintype.card m * (Fintype.card n * (a * p) * (Fintype.card n * (a * c) * c₁ ^ k)) :=
            abs_mulVec_apply_le' hT (ih u hu) i
        _ = (Fintype.card m * (Fintype.card n * (a * p))) * (Fintype.card n * (a * c) * c₁ ^ k) := by ring
        _ ≤ c₁ * (Fintype.card n * (a * c) * c₁ ^ k) := by
            gcongr
            exact le_max_right _ _
        _ = Fintype.card n * (a * c) * c₁ ^ (k + 1) := by ring
    · calc |(A g *ᵥ κ.col j) i| ≤ Fintype.card n * (a * c) := abs_mulVec_apply_le' (hA g) (fun j' => hκ j' j) i
        _ = Fintype.card n * (a * c) * 1 := (mul_one _).symm
        _ ≤ Fintype.card n * (a * c) * c₁ ^ (k + 1) := by
            gcongr
            exact one_le_pow₀ hc₁1

end Bounds

/-! ### The main theorem -/

section Main

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]

/-- **[FSG23] Lemma 6.4 / [IKQS15] Lemma 10, entry bounds.** Let `A₀` and the family `A` be integer `m × n` matrices
with entries at most `M₀` and `M` in absolute value, and suppose the Wong certificate `W∞ ⊆ im A₀` holds over `ℚ`.
Then the preimage `A₀⁻¹(W∞)` is spanned over `ℚ` by integer vectors with entries at most
`(N (M₀ + 1) (M + 1)) ^ (7 N²)`, where `N = |m| + |n| + 1`. The bound does not depend on the number of family
members. -/
theorem exists_int_span_comap_wongLimit (A₀ : Matrix m n ℤ) (A : ι → Matrix m n ℤ) {M₀ M : ℕ}
    (hA₀ : ∀ i j, |A₀ i j| ≤ M₀) (hA : ∀ g i j, |A g i j| ≤ M)
    (hc : IsWongCertificate (A₀.map (Int.cast : ℤ → ℚ)) fun g => (A g).map (Int.cast : ℤ → ℚ)) :
    ∃ s : Finset (n → ℤ),
      (∀ v ∈ s, ∀ j, |v j| ≤ (((Fintype.card m + Fintype.card n + 1) * (M₀ + 1) * (M + 1)) ^
          (7 * (Fintype.card m + Fintype.card n + 1) ^ 2) : ℕ)) ∧
      Submodule.span ℚ ((fun v : n → ℤ => fun j => (v j : ℚ)) '' (s : Set (n → ℤ))) =
        (wongLimit (A₀.map (Int.cast : ℤ → ℚ)) fun g => (A g).map (Int.cast : ℤ → ℚ)).comap
          (A₀.map (Int.cast : ℤ → ℚ)).mulVecLin := by
  classical
  obtain ⟨r, hr, I, J, hIJ⟩ : ∃ r, (A₀.map (Int.cast : ℤ → ℚ)).rank = r ∧
      ∃ (I : Fin r → m) (J : Fin r → n), ((A₀.map (Int.cast : ℤ → ℚ)).submatrix I J).det ≠ 0 := by
    obtain ⟨I, J, hIJ⟩ := exists_submatrix_det_ne_zero (A₀.map (Int.cast : ℤ → ℚ))
    exact ⟨_, rfl, I, J, hIJ⟩
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card m + Fintype.card n + 1 := ⟨_, rfl⟩
  rw [← hN]
  set P := minorPinv A₀ I J with hP
  set κ := minorKernel A₀ I J with hκ
  set E := wongIntGens A P κ (Fintype.card m) with hE
  refine ⟨E.image (P *ᵥ ·) ∪ Finset.univ.image κ.col, ?_, ?_⟩
  · -- the entry bounds
    rcases isEmpty_or_nonempty n with hn | hn
    · intro v _ j
      exact isEmptyElim j
    have hn1 : 1 ≤ Fintype.card n := Fintype.card_pos
    have hN2 : 2 ≤ N := by omega
    have hcmN : Fintype.card m ≤ N := by omega
    have hcnN : Fintype.card n ≤ N := by omega
    have hrN : r ≤ N := by
      have := Matrix.rank_le_card_width (A₀.map (Int.cast : ℤ → ℚ))
      omega
    obtain ⟨L, hLeq⟩ : ∃ L : ℤ, L = (N : ℤ) * ((M₀ : ℤ) + 1) * ((M : ℤ) + 1) := ⟨_, rfl⟩
    have htarget : (((N * (M₀ + 1) * (M + 1)) ^ (7 * N ^ 2) : ℕ) : ℤ) = L ^ (7 * N ^ 2) := by
      rw [hLeq]
      push_cast
      ring
    rw [htarget]
    have hM₀0 : (0 : ℤ) ≤ M₀ := Nat.cast_nonneg _
    have hM0 : (0 : ℤ) ≤ M := Nat.cast_nonneg _
    have hN2' : (2 : ℤ) ≤ N := by exact_mod_cast hN2
    have hNM₀ : (1 : ℤ) ≤ (N : ℤ) * ((M₀ : ℤ) + 1) := by nlinarith
    have hNM₀L : (N : ℤ) * ((M₀ : ℤ) + 1) ≤ L := by
      rw [hLeq]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    have hNL : (N : ℤ) ≤ L := (le_mul_of_one_le_right (by positivity) (by linarith)).trans hNM₀L
    have hL1 : 1 ≤ L := by linarith
    have hL2 : 2 ≤ L := by linarith
    have hL0 : 0 ≤ L := by linarith
    have hM₀L : (M₀ : ℤ) ≤ L := by
      have : (M₀ : ℤ) + 1 ≤ (N : ℤ) * ((M₀ : ℤ) + 1) := le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    have hML : (M : ℤ) ≤ L := by
      have : (M : ℤ) + 1 ≤ (N : ℤ) * ((M₀ : ℤ) + 1) * ((M : ℤ) + 1) :=
        le_mul_of_one_le_left (by positivity) hNM₀
      linarith
    have hcmL : (Fintype.card m : ℤ) ≤ L := by
      have : (Fintype.card m : ℤ) ≤ N := by exact_mod_cast hcmN
      linarith
    have hcnL : (Fintype.card n : ℤ) ≤ L := by
      have : (Fintype.card n : ℤ) ≤ N := by exact_mod_cast hcnN
      linarith
    have hrL : (r : ℤ) ≤ L := by
      have : (r : ℤ) ≤ N := by exact_mod_cast hrN
      linarith
    -- the pseudo-inverse and the kernel vectors
    have hX : (r.factorial : ℤ) * ((M₀ : ℤ) + 1) ^ r ≤ L ^ N :=
      calc (r.factorial : ℤ) * ((M₀ : ℤ) + 1) ^ r ≤ ((N : ℤ) * ((M₀ : ℤ) + 1)) ^ r :=
            factorial_mul_pow_le' hrN (by linarith)
        _ ≤ L ^ r := pow_le_pow_left₀ (by positivity) hNM₀L r
        _ ≤ L ^ N := pow_le_pow_right₀ hL1 hrN
    have hX0 : (0 : ℤ) ≤ (r.factorial : ℤ) * ((M₀ : ℤ) + 1) ^ r := by positivity
    have hr2 : (r : ℤ) ^ 2 * (r.factorial * ((M₀ : ℤ) + 1) ^ r) ≤ L ^ (N + 2) :=
      calc (r : ℤ) ^ 2 * (r.factorial * ((M₀ : ℤ) + 1) ^ r) ≤ L ^ 2 * L ^ N :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hrL 2) hX hX0 (by positivity)
        _ = L ^ (N + 2) := by ring
    have hPb : ∀ j i, |P j i| ≤ L ^ (N + 2) := fun j i =>
      (abs_minorPinv_apply_le A₀ I J hA₀ j i).trans hr2
    have hκb : ∀ i j, |κ i j| ≤ L ^ (N + 5) := by
      intro i j
      calc |κ i j| ≤ r.factorial * ((M₀ : ℤ) + 1) ^ r +
            Fintype.card m * ((r : ℤ) ^ 2 * (r.factorial * ((M₀ : ℤ) + 1) ^ r) * M₀) :=
            abs_minorKernel_apply_le A₀ I J hA₀ i j
        _ ≤ L ^ N + L * (L ^ (N + 2) * L) :=
            add_le_add hX (mul_le_mul hcmL (mul_le_mul hr2 hM₀L hM₀0 (pow_nonneg hL0 _)) (by positivity) hL0)
        _ ≤ L ^ (N + 4) + L * (L ^ (N + 2) * L) :=
            add_le_add (pow_le_pow_right₀ hL1 (by omega : N ≤ N + 4)) le_rfl
        _ = 2 * L ^ (N + 4) := by ring
        _ ≤ L * L ^ (N + 4) := mul_le_mul_of_nonneg_right hL2 (pow_nonneg hL0 _)
        _ = L ^ (N + 5) := by ring
    -- the final estimate
    have hexp : N ^ 2 + 7 * N + 10 ≤ 7 * N ^ 2 := by nlinarith
    intro v hv j
    rw [Finset.mem_union] at hv
    rcases hv with hv | hv
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      have hc₁L : max 1 ((Fintype.card m : ℤ) * (Fintype.card n * (M * L ^ (N + 2)))) ≤ L ^ (N + 5) := by
        refine max_le (one_le_pow₀ hL1) ?_
        calc (Fintype.card m : ℤ) * (Fintype.card n * (M * L ^ (N + 2))) ≤ L * (L * (L * L ^ (N + 2))) :=
              mul_le_mul hcmL (mul_le_mul hcnL (mul_le_mul_of_nonneg_right hML (pow_nonneg hL0 _))
                (mul_nonneg hM0 (pow_nonneg hL0 _)) hL0) (by positivity) hL0
          _ = L ^ (N + 5) := by ring
      have hu' : ∀ i, |u i| ≤ L ^ (N + 7) * (L ^ (N + 5)) ^ N := by
        intro i
        have h1 := abs_le_of_mem_wongIntGens' hA hPb hκb hM0 (pow_nonneg hL0 _) (Fintype.card m) u hu i
        have h2 : (max 1 ((Fintype.card m : ℤ) * (Fintype.card n * (M * L ^ (N + 2))))) ^ Fintype.card m ≤
            (L ^ (N + 5)) ^ N :=
          (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hc₁L _).trans
            (pow_le_pow_right₀ (one_le_pow₀ hL1) hcmN)
        calc |u i| ≤ Fintype.card n * (M * L ^ (N + 5)) *
              (max 1 ((Fintype.card m : ℤ) * (Fintype.card n * (M * L ^ (N + 2))))) ^ Fintype.card m := h1
          _ ≤ L * (L * L ^ (N + 5)) * (L ^ (N + 5)) ^ N :=
              mul_le_mul (mul_le_mul hcnL (mul_le_mul_of_nonneg_right hML (pow_nonneg hL0 _))
                (mul_nonneg hM0 (pow_nonneg hL0 _)) hL0) h2 (by positivity) (by positivity)
          _ = L ^ (N + 7) * (L ^ (N + 5)) ^ N := by ring
      calc |(P *ᵥ u) j| ≤ Fintype.card m * (L ^ (N + 2) * (L ^ (N + 7) * (L ^ (N + 5)) ^ N)) :=
            abs_mulVec_apply_le' hPb hu' j
        _ ≤ L * (L ^ (N + 2) * (L ^ (N + 7) * (L ^ (N + 5)) ^ N)) :=
            mul_le_mul_of_nonneg_right hcmL (by positivity)
        _ = L ^ (N ^ 2 + 7 * N + 10) := by ring
        _ ≤ L ^ (7 * N ^ 2) := pow_le_pow_right₀ hL1 hexp
    · obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp hv
      calc |κ.col j' j| = |κ j j'| := rfl
        _ ≤ L ^ (N + 5) := hκb j j'
        _ ≤ L ^ (7 * N ^ 2) := pow_le_pow_right₀ hL1 (by nlinarith)
  · -- the span
    have hW : wong (A₀.map (Int.cast : ℤ → ℚ)) (fun g => (A g).map (Int.cast : ℤ → ℚ)) (Fintype.card m) ≤
        LinearMap.range (A₀.map (Int.cast : ℤ → ℚ)).mulVecLin := (le_iSup (wong _ _) _).trans hc
    have hspan := span_wongIntGens_eq_wong A₀ A I J hr hIJ hc (Fintype.card m)
    rw [wongLimit_eq_wong_card', comap_eq_map_minorPinv_sup_ker _ I J hr hIJ hW, ← hspan,
      ker_mulVecLin_eq_span_minorKernel _ I J hr hIJ, ← minorKernel_map_intCast, ← minorPinv_map_intCast,
      Submodule.map_span,
      Finset.coe_union, Set.image_union, Submodule.span_union]
    congr 2
    · ext w
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨fun i => (u i : ℚ), ⟨u, hu, rfl⟩, ?_⟩
        rw [Matrix.mulVecLin_apply]
        exact (intCast_mulVec_eq' _ _).symm
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨P *ᵥ u, ⟨u, hu, rfl⟩, ?_⟩
        rw [Matrix.mulVecLin_apply]
        exact intCast_mulVec_eq' _ _
    · ext w
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨κ.col j, ⟨j, rfl⟩, rfl⟩

/-- **[FSG23] Lemma 6.4, natural-number form.** The spanning vectors of `exists_int_span_comap_wongLimit` have
`natAbs` at most `(N (M₀ + 1) (M + 1)) ^ (7 N²)`, `N = |m| + |n| + 1`. -/
theorem exists_int_span_comap_wongLimit_natAbs (A₀ : Matrix m n ℤ) (A : ι → Matrix m n ℤ) {M₀ M : ℕ}
    (hA₀ : ∀ i j, |A₀ i j| ≤ M₀) (hA : ∀ g i j, |A g i j| ≤ M)
    (hc : IsWongCertificate (A₀.map (Int.cast : ℤ → ℚ)) fun g => (A g).map (Int.cast : ℤ → ℚ)) :
    ∃ s : Finset (n → ℤ),
      (∀ v ∈ s, ∀ j, (v j).natAbs ≤ ((Fintype.card m + Fintype.card n + 1) * (M₀ + 1) * (M + 1)) ^
          (7 * (Fintype.card m + Fintype.card n + 1) ^ 2)) ∧
      Submodule.span ℚ ((fun v : n → ℤ => fun j => (v j : ℚ)) '' (s : Set (n → ℤ))) =
        (wongLimit (A₀.map (Int.cast : ℤ → ℚ)) fun g => (A g).map (Int.cast : ℤ → ℚ)).comap
          (A₀.map (Int.cast : ℤ → ℚ)).mulVecLin := by
  obtain ⟨s, hs, hspan⟩ := exists_int_span_comap_wongLimit A₀ A hA₀ hA hc
  refine ⟨s, fun v hv j => ?_, hspan⟩
  have h := hs v hv j
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- **[FSG23] Lemma 6.4, power-of-two form.** The spanning vectors of `exists_int_span_comap_wongLimit` have `natAbs`
at most `2 ^ (7 N² (⌊log₂ (N (M₀ + 1) (M + 1))⌋ + 1))`, `N = |m| + |n| + 1`. -/
theorem exists_int_span_comap_wongLimit_two_pow (A₀ : Matrix m n ℤ) (A : ι → Matrix m n ℤ) {M₀ M : ℕ}
    (hA₀ : ∀ i j, |A₀ i j| ≤ M₀) (hA : ∀ g i j, |A g i j| ≤ M)
    (hc : IsWongCertificate (A₀.map (Int.cast : ℤ → ℚ)) fun g => (A g).map (Int.cast : ℤ → ℚ)) :
    ∃ s : Finset (n → ℤ),
      (∀ v ∈ s, ∀ j, (v j).natAbs ≤ 2 ^ (7 * (Fintype.card m + Fintype.card n + 1) ^ 2 *
          (Nat.log 2 ((Fintype.card m + Fintype.card n + 1) * (M₀ + 1) * (M + 1)) + 1))) ∧
      Submodule.span ℚ ((fun v : n → ℤ => fun j => (v j : ℚ)) '' (s : Set (n → ℤ))) =
        (wongLimit (A₀.map (Int.cast : ℤ → ℚ)) fun g => (A g).map (Int.cast : ℤ → ℚ)).comap
          (A₀.map (Int.cast : ℤ → ℚ)).mulVecLin := by
  obtain ⟨s, hs, hspan⟩ := exists_int_span_comap_wongLimit_natAbs A₀ A hA₀ hA hc
  refine ⟨s, fun v hv j => (hs v hv j).trans ?_, hspan⟩
  set X := (Fintype.card m + Fintype.card n + 1) * (M₀ + 1) * (M + 1)
  have hX : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  calc X ^ (7 * (Fintype.card m + Fintype.card n + 1) ^ 2)
      ≤ (2 ^ (Nat.log 2 X + 1)) ^ (7 * (Fintype.card m + Fintype.card n + 1) ^ 2) := Nat.pow_le_pow_left hX.le _
    _ = 2 ^ (7 * (Fintype.card m + Fintype.card n + 1) ^ 2 * (Nat.log 2 X + 1)) := by rw [← pow_mul, mul_comm]

end Main

end ShortestVectorLIP.ShrunkSubspace
