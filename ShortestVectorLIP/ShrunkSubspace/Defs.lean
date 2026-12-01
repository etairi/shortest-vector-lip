import Mathlib

/-!
# Shrunk subspaces, second Wong sequences and blow-ups: definitions

Shared definitions for `ShortestVectorLIP/ShrunkSubspace/`. That directory formalizes the algebraic route to the
smallest shrunk subspace used in Lemma 7 of the paper ([FSG23] §6, [IKQS15] §§2–3, [IQS17] §5, [IQS18] §5).
Everything here is over an arbitrary field `K` and arbitrary finite index types.

* `matImage A U`: the image `𝒜(U) = Σᵢ Aᵢ(U)` under the matrix space `𝒜` spanned by a family `A` ([FSG23] (2.3)).
* `shrinkage A U`: the shrinkage `dim U − dim 𝒜(U)`.
* `IsSmallestShrunk A U`: `U` is the smallest subspace of maximal shrinkage.

Over `ℂ`, with `ι = Fin p`, `m = Fin m` and `n = Fin n`, these three unfold to `Algorithm.matImage`,
`Algorithm.shrinkage` and `Algorithm.IsSmallestShrunk` of `Algorithm/Oracles.lean`.

* `wong A₀ A k`: the second Wong sequence of `(A₀, 𝒜)`, `W₀ = 0` and `W_{k+1} = 𝒜(A₀⁻¹ W_k)` ([FSG23] Def. 6.1;
  [IKQS15] Def. 4).
* `wongLimit A₀ A = ⋃ₖ Wₖ`.
* `IsWongCertificate A₀ A`: the condition `W∞ ⊆ im A₀` of [IKQS15] Lemma 9.
* `blowup A d`: the family `(Aᵢ ⊗ E_{jk})` spanning the blow-up `𝒜^{d} = 𝒜 ⊗ M(d)` ([FSG23] §6.2; [IQS17] §2.1).
* `blowupMatrix A X = Σᵢ Aᵢ ⊗ Xᵢ`. Kronecker products are Mathlib's `⊗ₖ`, with the blow-up factor second, so a
  vector of the blown-up space is a function on `n × Fin d`.
* `tensorUp U d`: `U ⊗ K^d`, the vectors all of whose slices `w(·, k)` lie in `U`.
* `slice W`: `{u | u ⊗ e_k ∈ W for all k}`, the subspace `W₀` of [FSG23] Lemma 6.5.
-/

namespace ShortestVectorLIP.ShrunkSubspace

open Matrix Module
open scoped Kronecker

section Slices

variable {K : Type*} [Field K] {n : Type*} {d : ℕ}

/-- The `k`-th slice `w ↦ w(·, k)` of a vector of the blown-up space. -/
def sliceMap (k : Fin d) : (n × Fin d → K) →ₗ[K] (n → K) where
  toFun w i := w (i, k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The embedding `u ↦ u ⊗ e_k` into the blown-up space. -/
def tensorWith (k : Fin d) : (n → K) →ₗ[K] (n × Fin d → K) where
  toFun u x := if x.2 = k then u x.1 else 0
  map_add' u v := by
    funext x
    by_cases h : x.2 = k <;> simp [h]
  map_smul' c u := by
    funext x
    by_cases h : x.2 = k <;> simp [h]

/-- `U ⊗ K^d`: the vectors of the blown-up space all of whose slices lie in `U`. -/
def tensorUp (U : Submodule K (n → K)) (d : ℕ) : Submodule K (n × Fin d → K) :=
  ⨅ k : Fin d, U.comap (sliceMap k)

/-- The slice `W₀ = {u | u ⊗ e_k ∈ W for all k}` of a subspace of the blown-up space ([FSG23] Lemma 6.5). -/
def slice (W : Submodule K (n × Fin d → K)) : Submodule K (n → K) :=
  ⨅ k : Fin d, W.comap (tensorWith k)

theorem mem_tensorUp {U : Submodule K (n → K)} {w : n × Fin d → K} :
    w ∈ tensorUp U d ↔ ∀ k, (fun i => w (i, k)) ∈ U := by
  simp [tensorUp, Submodule.mem_iInf, sliceMap]

theorem mem_slice {W : Submodule K (n × Fin d → K)} {u : n → K} :
    u ∈ slice W ↔ ∀ k, tensorWith k u ∈ W := by
  simp [slice, Submodule.mem_iInf]

end Slices

variable {K : Type*} [Field K] {ι m n : Type*} [Fintype m] [Fintype n]

/-- The image `𝒜(U) = Σᵢ Aᵢ(U)` of a subspace under the matrix space spanned by a family ([FSG23] (2.3)). -/
def matImage (A : ι → Matrix m n K) (U : Submodule K (n → K)) : Submodule K (m → K) :=
  ⨆ i, U.map (A i).mulVecLin

/-- The shrinkage `dim U − dim 𝒜(U)`. -/
noncomputable def shrinkage (A : ι → Matrix m n K) (U : Submodule K (n → K)) : ℤ :=
  (finrank K U : ℤ) - finrank K (matImage A U)

/-- `U` is the smallest subspace of maximal shrinkage, the smallest shrunk subspace of [FSG23]. -/
def IsSmallestShrunk (A : ι → Matrix m n K) (U : Submodule K (n → K)) : Prop :=
  (∀ U', shrinkage A U' ≤ shrinkage A U) ∧ ∀ U', shrinkage A U' = shrinkage A U → U ≤ U'

/-- The second Wong sequence of `(A₀, 𝒜)`: `W₀ = 0` and `W_{k+1} = 𝒜(A₀⁻¹ W_k)` ([FSG23] Def. 6.1; [IKQS15]
Def. 4). -/
def wong (A₀ : Matrix m n K) (A : ι → Matrix m n K) : ℕ → Submodule K (m → K)
  | 0 => ⊥
  | k + 1 => matImage A ((wong A₀ A k).comap A₀.mulVecLin)

/-- The limit `W∞ = ⋃ₖ Wₖ` of the second Wong sequence. -/
def wongLimit (A₀ : Matrix m n K) (A : ι → Matrix m n K) : Submodule K (m → K) :=
  ⨆ k, wong A₀ A k

/-- The Wong certificate `W∞ ⊆ im A₀` ([IKQS15] Lemma 9). For `A₀` in the span of the family, it holds iff `A₀`
has rank `n − c` (`c` the maximal shrinkage), and then `A₀⁻¹ W∞` is the smallest shrunk subspace ([FSG23] Lemma 6.3). -/
def IsWongCertificate (A₀ : Matrix m n K) (A : ι → Matrix m n K) : Prop :=
  wongLimit A₀ A ≤ LinearMap.range A₀.mulVecLin

/-- The blow-up family `(Aᵢ ⊗ E_{jk})`, a spanning family of `𝒜^{d} = 𝒜 ⊗ M(d)` ([FSG23] §6.2). -/
def blowup (A : ι → Matrix m n K) (d : ℕ) : ι × Fin d × Fin d → Matrix (m × Fin d) (n × Fin d) K :=
  fun x => A x.1 ⊗ₖ Matrix.single x.2.1 x.2.2 (1 : K)

/-- The blow-up matrix `Σᵢ Aᵢ ⊗ Xᵢ ∈ 𝒜^{d}`. -/
def blowupMatrix [Fintype ι] (A : ι → Matrix m n K) {d : ℕ} (X : ι → Matrix (Fin d) (Fin d) K) :
    Matrix (m × Fin d) (n × Fin d) K :=
  ∑ i, A i ⊗ₖ X i

omit [Fintype m] in
@[simp] theorem wong_zero (A₀ : Matrix m n K) (A : ι → Matrix m n K) : wong A₀ A 0 = ⊥ := rfl

omit [Fintype m] in
theorem wong_succ (A₀ : Matrix m n K) (A : ι → Matrix m n K) (k : ℕ) :
    wong A₀ A (k + 1) = matImage A ((wong A₀ A k).comap A₀.mulVecLin) := rfl

end ShortestVectorLIP.ShrunkSubspace
