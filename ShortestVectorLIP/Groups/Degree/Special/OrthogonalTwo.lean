import ShortestVectorLIP.Groups.Degree.Special.TwoCubeSeven

/-!
# A `2³:7` in `Ω⁺₈(2)` and in `Ω⁻₈(2)` (M10 data plan §5, rows `O⁺₈(2)`, `²D₄(2)`)

Explicit matrices over `F₂` for the affine Frobenius lemma (toolkit T7) in the library's models
of `PΩ⁺₈(q)` and `PΩ⁻₈(q)`, `q` even (`CFSG.Open.StatedOmega` of `StatedQuadPlus 4` and
`StatedQuadMinus 4`, copied here as `omegaGroup (quadPlusForm 4 K)` and
`omegaGroup (quadMinusForm K b c)`).

**The configuration.** On the hyperbolic `6`-space with coordinates `x₀, x₁, x₂, y₀, y₁, y₂` and
quadratic form `∑ xᵢ yᵢ`, the unipotent radical of the stabilizer of the totally singular space
`⟨x⟩` contains the elementary abelian group `{(x, y) ↦ (x + S y, y)}`, `S` alternating `3 × 3`
(`2³`: generators `a 0, a 1, a 2` for `S = E₀₁ + E₁₀, E₀₂ + E₂₀, E₁₂ + E₂₁`), and the Levi factor
contains `h = diag(C, C^{-T})` with `C` the companion matrix of `t³ + t + 1` (a Singer cycle of
`GL₃(2)`, order `7`). Conjugation by `h` acts on the `2³` by `S ↦ C S Cᵀ` (matrix `singerT`), with
no nonzero fixed vector. All matrices act as the identity on the remaining two coordinates
(the fourth hyperbolic pair of `Ω⁺₈`, resp. the anisotropic plane of `Ω⁻₈`), so the same
configuration serves both groups, for every field of characteristic `2` and, for `Ω⁻₈`, every
anisotropic part `z₀² + b z₀ z₁ + c z₁²`.

**Membership in `Ω`** (the commutator subgroup of the isometry group): `h = ⁅φ, h⁆` with
`φ = diag(Fr, Fr^{-T})`, `Fr` the Frobenius `x ↦ x²` of `F₈` (so `φ h φ⁻¹ = h²`), and
`a 0 = ⁅h, a 1 * a 2⁆`, `a 1 = ⁅h, a 2⁆`, `a 2 = ⁅h, a 0 * a 1 * a 2⁆`. Isometries are certified
by `Aᵀ B A = B + (U − Uᵀ)` (`map_mulVec_dotProduct_of_gram`).

All relations are checked by `decide` on `8 × 8` matrices over `ZMod 2`; the matrices were found
and cross-checked with SageMath 10.9 (scratch scripts, not kept).

## Main results

* `degreeBound_seven_omegaPlus_four`: `DegreeBound (Ω⁺₈(K) ⧸ N) 7` for every field `K` of
  characteristic `2` and every normal subgroup `N` of scalar matrices.
* `degreeBound_seven_omegaMinus_four`: the same for `Ω⁻₈(K)` with any `b c : K`.

## References

* `docs/notes/M10-data-plan.md`, §5; `docs/notes/M10-phase0b.md`, item 1 and Table B (`O⁻₈(2)`:
  `N(17) = 17:4`, so PN `17:8` is not available; `2³:7` gives `7 ≥ 6`).
-/

namespace ShortestVectorLIP.Degree

open Module Matrix
open scoped commutatorElement

/-! ## `Ω⁺₈` -/

section Plus

/-- The quadratic form `∑ᵢ x_i y_i` on `K^(Fin n ⊕ Fin n)` (a copy of
`CFSG.Open.StatedQuadPlus n K`). -/
def quadPlusForm (n : ℕ) (K : Type*) [Field K] (v : Fin n ⊕ Fin n → K) : K :=
  ∑ i : Fin n, v (Sum.inl i) * v (Sum.inr i)

/-- The Gram matrix of `quadPlusForm` (upper triangular). -/
def gramPlus (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.of fun i j =>
    match i, j with
    | .inl a, .inr b => if a = b then 1 else 0
    | _, _ => 0

theorem quadPlusForm_eq {n : ℕ} {K : Type*} [Field K] (v : Fin n ⊕ Fin n → K) :
    quadPlusForm n K v = v ⬝ᵥ (gramPlus n K *ᵥ v) := by
  simp [quadPlusForm, gramPlus, dotProduct, mulVec, Fintype.sum_sum_type]

theorem gramPlus_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S) :
    (gramPlus n R).map σ = gramPlus n S := by
  ext (a | a) (b | b) <;> simp [gramPlus, apply_ite σ]

/-- The coordinates `(x₀, …, x₃, y₀, …, y₃)` of `Fin 4 ⊕ Fin 4` as `Fin 8`. -/
def idxPlusEight : Fin 4 ⊕ Fin 4 → Fin 8
  | .inl i => ⟨i.1, by omega⟩
  | .inr i => ⟨i.1 + 4, by omega⟩

/-- An `8 × 8` matrix over `F₂` in the coordinates of `Fin 4 ⊕ Fin 4`. -/
def plusEightMat (A : Matrix (Fin 8) (Fin 8) (ZMod 2)) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2) :=
  Matrix.of fun i j => A (idxPlusEight i) (idxPlusEight j)

/-- `a 0`: `x₀ ↦ x₀ + y₁`, `x₁ ↦ x₁ + y₀`. -/
def plusEightA0M : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2) := plusEightMat
  !![1, 0, 0, 0, 0, 1, 0, 0; 0, 1, 0, 0, 1, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- `a 1`: `x₀ ↦ x₀ + y₂`, `x₂ ↦ x₂ + y₀`. -/
def plusEightA1M : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2) := plusEightMat
  !![1, 0, 0, 0, 0, 0, 1, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- `a 2`: `x₁ ↦ x₁ + y₂`, `x₂ ↦ x₂ + y₁`. -/
def plusEightA2M : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2) := plusEightMat
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 1, 0; 0, 0, 1, 0, 0, 1, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- `h = diag(C, C^{-T})`. -/
def plusEightHM : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2) := plusEightMat
  !![0, 0, 1, 0, 0, 0, 0, 0; 1, 0, 1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0; 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- `h⁻¹`. -/
def plusEightHinvM : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2) := plusEightMat
  !![1, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 1, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- `φ = diag(Fr, Fr^{-T})`. -/
def plusEightPhiM : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2) := plusEightMat
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 1, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- `φ⁻¹`. -/
def plusEightPhiinvM : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2) := plusEightMat
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- The involution `a 0` in `GL₈(F₂)`. -/
def plusEightA0 : GL (Fin 4 ⊕ Fin 4) (ZMod 2) :=
  ⟨plusEightA0M, plusEightA0M, by decide, by decide⟩

/-- The involution `a 1` in `GL₈(F₂)`. -/
def plusEightA1 : GL (Fin 4 ⊕ Fin 4) (ZMod 2) :=
  ⟨plusEightA1M, plusEightA1M, by decide, by decide⟩

/-- The involution `a 2` in `GL₈(F₂)`. -/
def plusEightA2 : GL (Fin 4 ⊕ Fin 4) (ZMod 2) :=
  ⟨plusEightA2M, plusEightA2M, by decide, by decide⟩

/-- The three commuting involutions generating the `2³`. -/
def plusEightA : Fin 3 → GL (Fin 4 ⊕ Fin 4) (ZMod 2) := ![plusEightA0, plusEightA1, plusEightA2]

/-- The element `h` of order `7`. -/
def plusEightH : GL (Fin 4 ⊕ Fin 4) (ZMod 2) :=
  ⟨plusEightHM, plusEightHinvM, by decide, by decide⟩

/-- The element `φ` with `φ h φ⁻¹ = h²`. -/
def plusEightPhi : GL (Fin 4 ⊕ Fin 4) (ZMod 2) :=
  ⟨plusEightPhiM, plusEightPhiinvM, by decide, by decide⟩

theorem plusEightA_comm : ∀ i j, plusEightA i * plusEightA j = plusEightA j * plusEightA i := by
  decide

theorem plusEightA_sq : ∀ i, plusEightA i ^ 2 = 1 := by decide

theorem plusEightA_ind : ∀ (v : Fin 3 → ZMod 2) (c : ZMod 2),
    ((twoCubeProd plusEightA v : GL (Fin 4 ⊕ Fin 4) (ZMod 2)) :
      Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2)) = Matrix.scalar _ c → v = 0 := by
  decide

theorem plusEightH_conj : ∀ j, plusEightH * plusEightA j * plusEightH⁻¹ =
    twoCubeProd plusEightA (fun i => singerT i j) := by
  decide

theorem plusEightH_pow : plusEightH ^ 7 = 1 := by decide

theorem plusEightH_eq_commutator : plusEightH = ⁅plusEightPhi, plusEightH⁆ := by decide

theorem plusEightA_eq_commutator :
    plusEightA 0 = ⁅plusEightH, plusEightA 1 * plusEightA 2⁆ ∧
      plusEightA 1 = ⁅plusEightH, plusEightA 2⁆ ∧
        plusEightA 2 = ⁅plusEightH, plusEightA 0 * plusEightA 1 * plusEightA 2⁆ := by
  decide

theorem plusEightA0_gram : GramCert idxPlusEight (gramPlus 4 (ZMod 2)) plusEightA0M := by decide

theorem plusEightA1_gram : GramCert idxPlusEight (gramPlus 4 (ZMod 2)) plusEightA1M := by decide

theorem plusEightA2_gram : GramCert idxPlusEight (gramPlus 4 (ZMod 2)) plusEightA2M := by decide

theorem plusEightH_gram : GramCert idxPlusEight (gramPlus 4 (ZMod 2)) plusEightHM := by decide

theorem plusEightPhi_gram : GramCert idxPlusEight (gramPlus 4 (ZMod 2)) plusEightPhiM := by
  decide

variable {K : Type*} [Field K]

/-- A matrix over `F₂` with an isometry certificate preserves `quadPlusForm 4 K`. -/
theorem quadPlusForm_map_mulVec (σ : ZMod 2 →+* K) (A : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4)
    (ZMod 2)) (hA : ∃ U, Aᵀ * gramPlus 4 (ZMod 2) * A = gramPlus 4 (ZMod 2) + (U - Uᵀ))
    (v : Fin 4 ⊕ Fin 4 → K) : quadPlusForm 4 K (A.map σ *ᵥ v) = quadPlusForm 4 K v := by
  have h := map_mulVec_dotProduct_of_gram σ (gramPlus 4 (ZMod 2)) A hA v
  rw [gramPlus_map] at h
  rw [quadPlusForm_eq, quadPlusForm_eq, h]

theorem plusEight_mem_isometryGroup (σ : ZMod 2 →+* K) :
    (∀ i, GeneralLinearGroup.map σ (plusEightA i) ∈ isometryGroup (quadPlusForm 4 K)) ∧
      GeneralLinearGroup.map σ plusEightH ∈ isometryGroup (quadPlusForm 4 K) ∧
        GeneralLinearGroup.map σ plusEightPhi ∈ isometryGroup (quadPlusForm 4 K) := by
  have key : ∀ g : GL (Fin 4 ⊕ Fin 4) (ZMod 2),
      GramCert idxPlusEight (gramPlus 4 (ZMod 2)) (g : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4)
        (ZMod 2)) → GeneralLinearGroup.map σ g ∈ isometryGroup (quadPlusForm 4 K) :=
    fun g hg => map_mem_isometryGroup σ _ g (quadPlusForm_map_mulVec σ _ hg.exists)
  refine ⟨fun i => ?_, key plusEightH plusEightH_gram, key plusEightPhi plusEightPhi_gram⟩
  fin_cases i
  · exact key plusEightA0 plusEightA0_gram
  · exact key plusEightA1 plusEightA1_gram
  · exact key plusEightA2 plusEightA2_gram

theorem plusEight_mem_omegaGroup (σ : ZMod 2 →+* K) :
    (∀ i, GeneralLinearGroup.map σ (plusEightA i) ∈ omegaGroup (quadPlusForm 4 K)) ∧
      GeneralLinearGroup.map σ plusEightH ∈ omegaGroup (quadPlusForm 4 K) := by
  obtain ⟨ha, hh, hφ⟩ := plusEight_mem_isometryGroup (K := K) σ
  obtain ⟨h0, h1, h2⟩ := plusEightA_eq_commutator
  have hmul : ∀ x y : GL (Fin 4 ⊕ Fin 4) (ZMod 2),
      GeneralLinearGroup.map σ x ∈ isometryGroup (quadPlusForm 4 K) →
      GeneralLinearGroup.map σ y ∈ isometryGroup (quadPlusForm 4 K) →
      GeneralLinearGroup.map σ (x * y) ∈ isometryGroup (quadPlusForm 4 K) := fun x y hx hy => by
    rw [map_mul]
    exact Subgroup.mul_mem _ hx hy
  refine ⟨fun i => ?_, map_mem_omegaGroup_of_eq_commutator σ _ plusEightH_eq_commutator hφ hh⟩
  fin_cases i
  · exact map_mem_omegaGroup_of_eq_commutator σ _ h0 hh (hmul _ _ (ha 1) (ha 2))
  · exact map_mem_omegaGroup_of_eq_commutator σ _ h1 hh (ha 2)
  · exact map_mem_omegaGroup_of_eq_commutator σ _ h2 hh (hmul _ _ (hmul _ _ (ha 0) (ha 1)) (ha 2))

/-- **`2³:7` in `PΩ⁺₈(K)`, `K` of characteristic `2`**: every faithful irreducible complex
representation of every finite central extension of `Ω⁺₈(K) ⧸ N` (`N` a normal subgroup of
scalar matrices) has dimension at least `7`. -/
theorem degreeBound_seven_omegaPlus_four [CharP K 2]
    {N : Subgroup (GL (Fin 4 ⊕ Fin 4) K)} [N.Normal]
    (hN : ∀ x ∈ N, ∃ c : K, (x : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) K) = Matrix.scalar _ c) :
    DegreeBound (↥(omegaGroup (quadPlusForm 4 K)) ⧸
      N.subgroupOf (omegaGroup (quadPlusForm 4 K))) 7 :=
  degreeBound_seven_of_model (ZMod.castHom (dvd_refl 2) K) hN plusEightA plusEightH
    (plusEight_mem_omegaGroup _).1 (plusEight_mem_omegaGroup _).2 plusEightA_comm plusEightA_sq
    plusEightA_ind singerT plusEightH_conj singerT_fix plusEightH_pow

end Plus

/-! ## `Ω⁻₈` -/

section Minus

/-- The quadratic form `∑ᵢ x_i y_i + z₀² + b z₀ z₁ + c z₁²` on `K^(Fin 3 ⊕ Fin 3 ⊕ Fin 2)` (a copy
of `CFSG.Open.StatedQuadMinus 4 K b c`). -/
def quadMinusForm (K : Type*) [Field K] (b c : K) (v : Fin 3 ⊕ Fin 3 ⊕ Fin 2 → K) : K :=
  ∑ i : Fin 3, v (Sum.inl i) * v (Sum.inr (Sum.inl i)) + v (Sum.inr (Sum.inr 0)) ^ 2 +
    b * v (Sum.inr (Sum.inr 0)) * v (Sum.inr (Sum.inr 1)) + c * v (Sum.inr (Sum.inr 1)) ^ 2

/-- The Gram matrix of `∑ᵢ x_i y_i` on `Fin 3 ⊕ Fin 3 ⊕ γ` (zero on the `γ` coordinates). -/
def gramHypThree (γ : Type*) (R : Type*) [Zero R] [One R] :
    Matrix (Fin 3 ⊕ Fin 3 ⊕ γ) (Fin 3 ⊕ Fin 3 ⊕ γ) R :=
  Matrix.of fun i j =>
    match i, j with
    | .inl a, .inr (.inl b) => if a = b then 1 else 0
    | _, _ => 0

theorem dotProduct_gramHypThree {γ : Type*} [Fintype γ] {K : Type*} [Field K]
    (v : Fin 3 ⊕ Fin 3 ⊕ γ → K) :
    v ⬝ᵥ (gramHypThree γ K *ᵥ v) = ∑ i : Fin 3, v (Sum.inl i) * v (Sum.inr (Sum.inl i)) := by
  simp [gramHypThree, dotProduct, mulVec, Fintype.sum_sum_type]

theorem gramHypThree_map {γ : Type*} {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S) :
    (gramHypThree γ R).map σ = gramHypThree γ S := by
  ext (a | a | a) (b | b | b) <;> simp [gramHypThree, apply_ite σ]

theorem quadMinusForm_eq {K : Type*} [Field K] (b c : K) (v : Fin 3 ⊕ Fin 3 ⊕ Fin 2 → K) :
    quadMinusForm K b c v = v ⬝ᵥ (gramHypThree (Fin 2) K *ᵥ v) +
      (v (Sum.inr (Sum.inr 0)) ^ 2 + b * v (Sum.inr (Sum.inr 0)) * v (Sum.inr (Sum.inr 1)) +
        c * v (Sum.inr (Sum.inr 1)) ^ 2) := by
  rw [dotProduct_gramHypThree, quadMinusForm]
  ring

/-- If the rows of `A` at the `γ` coordinates are standard, `A` fixes those coordinates. -/
theorem map_mulVec_inr_inr {γ : Type*} [Fintype γ] [DecidableEq γ] {F K : Type*} [Field F]
    [Field K] (σ : F →+* K) (A : Matrix (Fin 3 ⊕ Fin 3 ⊕ γ) (Fin 3 ⊕ Fin 3 ⊕ γ) F)
    (hA : ∀ k j, A (Sum.inr (Sum.inr k)) j = if j = Sum.inr (Sum.inr k) then 1 else 0)
    (v : Fin 3 ⊕ Fin 3 ⊕ γ → K) (k : γ) :
    (A.map σ *ᵥ v) (Sum.inr (Sum.inr k)) = v (Sum.inr (Sum.inr k)) := by
  simp [mulVec, dotProduct, hA, apply_ite σ]

/-- The coordinates `(x₀, x₁, x₂, y₀, y₁, y₂, z₀, z₁)` of `Fin 3 ⊕ Fin 3 ⊕ Fin 2` as `Fin 8`. -/
def idxMinusEight : Fin 3 ⊕ Fin 3 ⊕ Fin 2 → Fin 8
  | .inl i => ⟨i.1, by omega⟩
  | .inr (.inl i) => ⟨i.1 + 3, by omega⟩
  | .inr (.inr k) => ⟨k.1 + 6, by omega⟩

/-- An `8 × 8` matrix over `F₂` in the coordinates of `Fin 3 ⊕ Fin 3 ⊕ Fin 2`. -/
def minusEightMat (A : Matrix (Fin 8) (Fin 8) (ZMod 2)) :
    Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2) :=
  Matrix.of fun i j => A (idxMinusEight i) (idxMinusEight j)

/-- `a 0`. -/
def minusEightA0M : Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2) :=
  minusEightMat
  !![1, 0, 0, 0, 1, 0, 0, 0; 0, 1, 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- `a 1`. -/
def minusEightA1M : Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2) :=
  minusEightMat
  !![1, 0, 0, 0, 0, 1, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 1, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- `a 2`. -/
def minusEightA2M : Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2) :=
  minusEightMat
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- `h = diag(C, C^{-T}, 1, 1)`. -/
def minusEightHM : Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2) :=
  minusEightMat
  !![0, 0, 1, 0, 0, 0, 0, 0; 1, 0, 1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 1, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- `h⁻¹`. -/
def minusEightHinvM : Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2) :=
  minusEightMat
  !![1, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 1, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- `φ = diag(Fr, Fr^{-T}, 1, 1)`. -/
def minusEightPhiM : Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2) :=
  minusEightMat
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 1, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 1, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- `φ⁻¹`. -/
def minusEightPhiinvM : Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2) :=
  minusEightMat
  !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

/-- The involution `a 0` in `GL₈(F₂)`. -/
def minusEightA0 : GL (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2) :=
  ⟨minusEightA0M, minusEightA0M, by decide, by decide⟩

/-- The involution `a 1` in `GL₈(F₂)`. -/
def minusEightA1 : GL (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2) :=
  ⟨minusEightA1M, minusEightA1M, by decide, by decide⟩

/-- The involution `a 2` in `GL₈(F₂)`. -/
def minusEightA2 : GL (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2) :=
  ⟨minusEightA2M, minusEightA2M, by decide, by decide⟩

/-- The three commuting involutions generating the `2³`. -/
def minusEightA : Fin 3 → GL (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2) :=
  ![minusEightA0, minusEightA1, minusEightA2]

/-- The element `h` of order `7`. -/
def minusEightH : GL (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2) :=
  ⟨minusEightHM, minusEightHinvM, by decide, by decide⟩

/-- The element `φ` with `φ h φ⁻¹ = h²`. -/
def minusEightPhi : GL (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2) :=
  ⟨minusEightPhiM, minusEightPhiinvM, by decide, by decide⟩

theorem minusEightA_comm :
    ∀ i j, minusEightA i * minusEightA j = minusEightA j * minusEightA i := by
  decide

theorem minusEightA_sq : ∀ i, minusEightA i ^ 2 = 1 := by decide

theorem minusEightA_ind : ∀ (v : Fin 3 → ZMod 2) (c : ZMod 2),
    ((twoCubeProd minusEightA v : GL (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2)) :
      Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2)) = Matrix.scalar _ c →
      v = 0 := by
  decide

theorem minusEightH_conj : ∀ j, minusEightH * minusEightA j * minusEightH⁻¹ =
    twoCubeProd minusEightA (fun i => singerT i j) := by
  decide

theorem minusEightH_pow : minusEightH ^ 7 = 1 := by decide

theorem minusEightH_eq_commutator : minusEightH = ⁅minusEightPhi, minusEightH⁆ := by decide

theorem minusEightA_eq_commutator :
    minusEightA 0 = ⁅minusEightH, minusEightA 1 * minusEightA 2⁆ ∧
      minusEightA 1 = ⁅minusEightH, minusEightA 2⁆ ∧
        minusEightA 2 = ⁅minusEightH, minusEightA 0 * minusEightA 1 * minusEightA 2⁆ := by
  decide

theorem minusEightA0_gram :
    GramCert idxMinusEight (gramHypThree (Fin 2) (ZMod 2)) minusEightA0M := by decide

theorem minusEightA1_gram :
    GramCert idxMinusEight (gramHypThree (Fin 2) (ZMod 2)) minusEightA1M := by decide

theorem minusEightA2_gram :
    GramCert idxMinusEight (gramHypThree (Fin 2) (ZMod 2)) minusEightA2M := by decide

theorem minusEightH_gram :
    GramCert idxMinusEight (gramHypThree (Fin 2) (ZMod 2)) minusEightHM := by decide

theorem minusEightPhi_gram :
    GramCert idxMinusEight (gramHypThree (Fin 2) (ZMod 2)) minusEightPhiM := by decide

/-- The rows of `A` at the anisotropic coordinates are standard. -/
abbrev FixesAniso (A : Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2)) : Prop :=
  ∀ k j, A (Sum.inr (Sum.inr k)) j = if j = Sum.inr (Sum.inr k) then 1 else 0

theorem minusEightA0_rows : FixesAniso minusEightA0M := by decide

theorem minusEightA1_rows : FixesAniso minusEightA1M := by decide

theorem minusEightA2_rows : FixesAniso minusEightA2M := by decide

theorem minusEightH_rows : FixesAniso minusEightHM := by decide

theorem minusEightPhi_rows : FixesAniso minusEightPhiM := by decide

variable {K : Type*} [Field K]

/-- A matrix over `F₂` with an isometry certificate on the hyperbolic part, fixing the
anisotropic coordinates, preserves `quadMinusForm K b c`. -/
theorem quadMinusForm_map_mulVec (σ : ZMod 2 →+* K) (b c : K)
    (A : Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2))
    (hA : ∃ U, Aᵀ * gramHypThree (Fin 2) (ZMod 2) * A = gramHypThree (Fin 2) (ZMod 2) + (U - Uᵀ))
    (hrows : ∀ k j, A (Sum.inr (Sum.inr k)) j = if j = Sum.inr (Sum.inr k) then 1 else 0)
    (v : Fin 3 ⊕ Fin 3 ⊕ Fin 2 → K) :
    quadMinusForm K b c (A.map σ *ᵥ v) = quadMinusForm K b c v := by
  have h := map_mulVec_dotProduct_of_gram σ (gramHypThree (Fin 2) (ZMod 2)) A hA v
  rw [gramHypThree_map] at h
  rw [quadMinusForm_eq, quadMinusForm_eq, h, map_mulVec_inr_inr σ A hrows,
    map_mulVec_inr_inr σ A hrows]

theorem minusEight_mem_isometryGroup (σ : ZMod 2 →+* K) (b c : K) :
    (∀ i, GeneralLinearGroup.map σ (minusEightA i) ∈ isometryGroup (quadMinusForm K b c)) ∧
      GeneralLinearGroup.map σ minusEightH ∈ isometryGroup (quadMinusForm K b c) ∧
        GeneralLinearGroup.map σ minusEightPhi ∈ isometryGroup (quadMinusForm K b c) := by
  have key : ∀ g : GL (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2),
      GramCert idxMinusEight (gramHypThree (Fin 2) (ZMod 2))
        (g : Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2)) →
      FixesAniso (g : Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2)) →
      GeneralLinearGroup.map σ g ∈ isometryGroup (quadMinusForm K b c) := fun g hg hr =>
    map_mem_isometryGroup σ _ g (quadMinusForm_map_mulVec σ b c _ hg.exists hr)
  refine ⟨fun i => ?_, key minusEightH minusEightH_gram minusEightH_rows,
    key minusEightPhi minusEightPhi_gram minusEightPhi_rows⟩
  fin_cases i
  · exact key minusEightA0 minusEightA0_gram minusEightA0_rows
  · exact key minusEightA1 minusEightA1_gram minusEightA1_rows
  · exact key minusEightA2 minusEightA2_gram minusEightA2_rows

theorem minusEight_mem_omegaGroup (σ : ZMod 2 →+* K) (b c : K) :
    (∀ i, GeneralLinearGroup.map σ (minusEightA i) ∈ omegaGroup (quadMinusForm K b c)) ∧
      GeneralLinearGroup.map σ minusEightH ∈ omegaGroup (quadMinusForm K b c) := by
  obtain ⟨ha, hh, hφ⟩ := minusEight_mem_isometryGroup σ b c
  obtain ⟨h0, h1, h2⟩ := minusEightA_eq_commutator
  have hmul : ∀ x y : GL (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (ZMod 2),
      GeneralLinearGroup.map σ x ∈ isometryGroup (quadMinusForm K b c) →
      GeneralLinearGroup.map σ y ∈ isometryGroup (quadMinusForm K b c) →
      GeneralLinearGroup.map σ (x * y) ∈ isometryGroup (quadMinusForm K b c) :=
    fun x y hx hy => by
      rw [map_mul]
      exact Subgroup.mul_mem _ hx hy
  refine ⟨fun i => ?_, map_mem_omegaGroup_of_eq_commutator σ _ minusEightH_eq_commutator hφ hh⟩
  fin_cases i
  · exact map_mem_omegaGroup_of_eq_commutator σ _ h0 hh (hmul _ _ (ha 1) (ha 2))
  · exact map_mem_omegaGroup_of_eq_commutator σ _ h1 hh (ha 2)
  · exact map_mem_omegaGroup_of_eq_commutator σ _ h2 hh (hmul _ _ (hmul _ _ (ha 0) (ha 1)) (ha 2))

/-- **`2³:7` in `PΩ⁻₈(K)`, `K` of characteristic `2`**: for every `b c : K`, every faithful
irreducible complex representation of every finite central extension of `Ω⁻₈(K) ⧸ N` (`N` a
normal subgroup of scalar matrices) has dimension at least `7`. -/
theorem degreeBound_seven_omegaMinus_four [CharP K 2] (b c : K)
    {N : Subgroup (GL (Fin 3 ⊕ Fin 3 ⊕ Fin 2) K)} [N.Normal]
    (hN : ∀ x ∈ N, ∃ c : K,
      (x : Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) K) = Matrix.scalar _ c) :
    DegreeBound (↥(omegaGroup (quadMinusForm K b c)) ⧸
      N.subgroupOf (omegaGroup (quadMinusForm K b c))) 7 :=
  degreeBound_seven_of_model (ZMod.castHom (dvd_refl 2) K) hN minusEightA minusEightH
    (minusEight_mem_omegaGroup _ b c).1 (minusEight_mem_omegaGroup _ b c).2 minusEightA_comm
    minusEightA_sq minusEightA_ind singerT minusEightH_conj singerT_fix minusEightH_pow

end Minus

end ShortestVectorLIP.Degree
