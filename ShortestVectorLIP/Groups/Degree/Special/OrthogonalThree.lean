import ShortestVectorLIP.Groups.Degree.Special.TwoCubeSeven

/-!
# A `2³:7` in `Ω₇(3)` (M10 data plan §5, row `O₇(3)`)

Explicit matrices over `F₃` for the affine Frobenius lemma (toolkit T7) in the library's model of
`Ω₇(q)`, `q` odd (`CFSG.Open.StatedOmega (StatedQuadOdd 3 K)`, copied here as
`omegaGroup (quadOddForm K)`, quadratic form `x₀y₀ + x₁y₁ + x₂y₂ + z²`).

**The configuration** (plan §5: `2³:7 ≤ A₈ ≤ S₉ ≤ O₇(3)`). The affine group `AGL₁(8)` permutes
`F₈ = F₂[t]/(t³ + t + 1)`; its translations by `1, t, t²` (`a 0, a 1, a 2`, three commuting
involutions generating a `2³`), the multiplication by `t` (`h`, order `7`) and the Frobenius
`x ↦ x²` (`φ`, with `φ h φ⁻¹ = h²`) act on the permutation module `F₃⁸`, preserving `∑ uᵢ²` and
the vector `(1, …, 1)`; on its orthogonal complement (`7`-dimensional, nondegenerate since
`8 ≠ 0` in `F₃`) the form is isometric to `x₀y₀ + x₁y₁ + x₂y₂ + z²`. The matrices below are the
restrictions in a basis realizing this isometry (found with SageMath 10.9, scratch script not
kept); `h` acts on the `2³` by the companion matrix of `t³ + t + 1` (`oddSevenT`), which has no
nonzero fixed vector. Membership in `Ω = ⁅O, O⁆`: `h = ⁅φ, h⁆`, `a 0 = ⁅h, a 1 * a 2⁆`,
`a 1 = ⁅h, a 0 * a 1 * a 2⁆`, `a 2 = ⁅h, a 0 * a 2⁆`.

All relations are checked by `decide` on `7 × 7` matrices over `ZMod 3`.

## Main results

* `degreeBound_seven_omegaOdd_three`: `DegreeBound (Ω₇(K) ⧸ N) 7` for every field `K` of
  characteristic `3` and every normal subgroup `N` of scalar matrices.

## References

* `docs/notes/M10-data-plan.md`, §5; `docs/notes/M10-phase0b.md`, Table B (`S₉ ≤ O₇(3)`,
  `2³:L₃(2) ≤ A₈`).
-/

namespace ShortestVectorLIP.Degree

open Module Matrix
open scoped commutatorElement

/-- The quadratic form `∑ᵢ x_i y_i + z²` on `K^(Fin 3 ⊕ Fin 3 ⊕ Unit)` (a copy of
`CFSG.Open.StatedQuadOdd 3 K`). -/
def quadOddForm (K : Type*) [Field K] (v : Fin 3 ⊕ Fin 3 ⊕ Unit → K) : K :=
  ∑ i, v (Sum.inl i) * v (Sum.inr (Sum.inl i)) + v (Sum.inr (Sum.inr ())) ^ 2

/-- The Gram matrix of `quadOddForm` (upper triangular). -/
def gramOddThree (R : Type*) [Zero R] [One R] :
    Matrix (Fin 3 ⊕ Fin 3 ⊕ Unit) (Fin 3 ⊕ Fin 3 ⊕ Unit) R :=
  Matrix.of fun i j =>
    match i, j with
    | .inl a, .inr (.inl b) => if a = b then 1 else 0
    | .inr (.inr _), .inr (.inr _) => 1
    | _, _ => 0

theorem quadOddForm_eq {K : Type*} [Field K] (v : Fin 3 ⊕ Fin 3 ⊕ Unit → K) :
    quadOddForm K v = v ⬝ᵥ (gramOddThree K *ᵥ v) := by
  simp [quadOddForm, gramOddThree, dotProduct, mulVec, Fintype.sum_sum_type, sq]

theorem gramOddThree_map {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S) :
    (gramOddThree R).map σ = gramOddThree S := by
  ext (a | a | a) (b | b | b) <;> simp [gramOddThree, apply_ite σ]

/-- The coordinates `(x₀, x₁, x₂, y₀, y₁, y₂, z)` of `Fin 3 ⊕ Fin 3 ⊕ Unit` as `Fin 7`. -/
def idxOddSeven : Fin 3 ⊕ Fin 3 ⊕ Unit → Fin 7
  | .inl i => ⟨i.1, by omega⟩
  | .inr (.inl i) => ⟨i.1 + 3, by omega⟩
  | .inr (.inr _) => 6

/-- A `7 × 7` matrix over `F₃` in the coordinates of `Fin 3 ⊕ Fin 3 ⊕ Unit`. -/
def oddSevenMat (A : Matrix (Fin 7) (Fin 7) (ZMod 3)) :
    Matrix (Fin 3 ⊕ Fin 3 ⊕ Unit) (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3) :=
  Matrix.of fun i j => A (idxOddSeven i) (idxOddSeven j)

/-- `a 0`: the translation by `1`. -/
def oddSevenA0M : Matrix (Fin 3 ⊕ Fin 3 ⊕ Unit) (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3) := oddSevenMat
  !![0, 0, 0, 1, 0, 2, 0; 0, 1, 0, 0, 2, 0, 1; 2, 0, 2, 2, 0, 1, 0; 2, 2, 1, 0, 0, 2, 1;
    2, 0, 2, 0, 1, 0, 0; 1, 2, 1, 0, 0, 2, 1; 2, 0, 2, 0, 2, 0, 2]

/-- `a 1`: the translation by `t`. -/
def oddSevenA1M : Matrix (Fin 3 ⊕ Fin 3 ⊕ Unit) (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3) := oddSevenMat
  !![2, 0, 2, 0, 2, 1, 1; 0, 0, 2, 2, 2, 0, 0; 2, 2, 0, 1, 0, 2, 1; 1, 0, 2, 2, 0, 2, 0;
    0, 0, 1, 0, 0, 2, 2; 2, 1, 0, 2, 2, 0, 0; 0, 1, 0, 2, 0, 2, 1]

/-- `a 2`: the translation by `t²`. -/
def oddSevenA2M : Matrix (Fin 3 ⊕ Fin 3 ⊕ Unit) (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3) := oddSevenMat
  !![1, 2, 0, 1, 1, 0, 0; 0, 0, 1, 1, 1, 0, 0; 0, 0, 2, 0, 0, 0, 0; 2, 1, 1, 1, 0, 0, 2;
    1, 0, 0, 2, 0, 0, 1; 1, 0, 1, 0, 1, 2, 2; 1, 2, 1, 0, 0, 0, 2]

/-- `h`: the multiplication by `t`. -/
def oddSevenHM : Matrix (Fin 3 ⊕ Fin 3 ⊕ Unit) (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3) := oddSevenMat
  !![0, 2, 2, 1, 0, 1, 2; 2, 2, 0, 2, 1, 1, 0; 2, 0, 0, 1, 0, 1, 2; 1, 2, 0, 0, 1, 1, 2;
    2, 2, 1, 0, 0, 0, 0; 2, 2, 1, 2, 2, 1, 0; 1, 2, 0, 1, 0, 1, 0]

/-- `h⁻¹`. -/
def oddSevenHinvM : Matrix (Fin 3 ⊕ Fin 3 ⊕ Unit) (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3) := oddSevenMat
  !![0, 0, 2, 1, 2, 1, 2; 1, 0, 2, 0, 1, 0, 0; 1, 0, 1, 1, 1, 1, 2; 1, 2, 2, 0, 2, 2, 2;
    2, 2, 2, 2, 2, 0, 1; 0, 1, 1, 2, 0, 0, 0; 1, 0, 0, 1, 0, 1, 0]

/-- `φ`: the Frobenius `x ↦ x²` of `F₈`. -/
def oddSevenPhiM : Matrix (Fin 3 ⊕ Fin 3 ⊕ Unit) (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3) := oddSevenMat
  !![0, 0, 1, 2, 0, 2, 2; 1, 1, 0, 1, 1, 0, 1; 0, 0, 1, 0, 2, 2, 2; 1, 2, 2, 0, 2, 2, 2;
    2, 2, 1, 0, 0, 0, 0; 1, 0, 1, 1, 1, 2, 0; 1, 1, 0, 0, 1, 1, 0]

/-- `φ⁻¹`. -/
def oddSevenPhiinvM : Matrix (Fin 3 ⊕ Fin 3 ⊕ Unit) (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3) :=
  oddSevenMat
  !![0, 0, 1, 2, 1, 0, 0; 2, 0, 1, 0, 1, 2, 2; 2, 0, 2, 2, 0, 2, 2; 1, 2, 1, 0, 1, 0, 2;
    2, 2, 0, 0, 1, 0, 2; 2, 1, 1, 1, 0, 1, 0; 1, 0, 0, 1, 2, 1, 0]

/-- The involution `a 0` in `GL₇(F₃)`. -/
def oddSevenA0 : GL (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3) :=
  ⟨oddSevenA0M, oddSevenA0M, by decide, by decide⟩

/-- The involution `a 1` in `GL₇(F₃)`. -/
def oddSevenA1 : GL (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3) :=
  ⟨oddSevenA1M, oddSevenA1M, by decide, by decide⟩

/-- The involution `a 2` in `GL₇(F₃)`. -/
def oddSevenA2 : GL (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3) :=
  ⟨oddSevenA2M, oddSevenA2M, by decide, by decide⟩

/-- The three commuting involutions generating the `2³`. -/
def oddSevenA : Fin 3 → GL (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3) :=
  ![oddSevenA0, oddSevenA1, oddSevenA2]

/-- The element `h` of order `7`. -/
def oddSevenH : GL (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3) :=
  ⟨oddSevenHM, oddSevenHinvM, by decide, by decide⟩

/-- The element `φ` with `φ h φ⁻¹ = h²`. -/
def oddSevenPhi : GL (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3) :=
  ⟨oddSevenPhiM, oddSevenPhiinvM, by decide, by decide⟩

/-- The action of `h` on the `2³` (columns: exponent vectors of `h (a j) h⁻¹`). -/
def oddSevenT : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 1; 1, 0, 1; 0, 1, 0]

theorem oddSevenT_fix : ∀ v : Fin 3 → ZMod 2, oddSevenT *ᵥ v = v → v = 0 := by decide

theorem oddSevenA_comm : ∀ i j, oddSevenA i * oddSevenA j = oddSevenA j * oddSevenA i := by
  decide

theorem oddSevenA_sq : ∀ i, oddSevenA i ^ 2 = 1 := by decide

theorem oddSevenA_ind : ∀ (v : Fin 3 → ZMod 2) (c : ZMod 3),
    ((twoCubeProd oddSevenA v : GL (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3)) :
      Matrix (Fin 3 ⊕ Fin 3 ⊕ Unit) (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3)) = Matrix.scalar _ c →
      v = 0 := by
  decide

theorem oddSevenH_conj : ∀ j, oddSevenH * oddSevenA j * oddSevenH⁻¹ =
    twoCubeProd oddSevenA (fun i => oddSevenT i j) := by
  decide

theorem oddSevenH_pow : oddSevenH ^ 7 = 1 := by decide

theorem oddSevenH_eq_commutator : oddSevenH = ⁅oddSevenPhi, oddSevenH⁆ := by decide

theorem oddSevenA_eq_commutator :
    oddSevenA 0 = ⁅oddSevenH, oddSevenA 1 * oddSevenA 2⁆ ∧
      oddSevenA 1 = ⁅oddSevenH, oddSevenA 0 * oddSevenA 1 * oddSevenA 2⁆ ∧
        oddSevenA 2 = ⁅oddSevenH, oddSevenA 0 * oddSevenA 2⁆ := by
  decide

theorem oddSevenA0_gram : GramCert idxOddSeven (gramOddThree (ZMod 3)) oddSevenA0M := by decide

theorem oddSevenA1_gram : GramCert idxOddSeven (gramOddThree (ZMod 3)) oddSevenA1M := by decide

theorem oddSevenA2_gram : GramCert idxOddSeven (gramOddThree (ZMod 3)) oddSevenA2M := by decide

theorem oddSevenH_gram : GramCert idxOddSeven (gramOddThree (ZMod 3)) oddSevenHM := by decide

theorem oddSevenPhi_gram : GramCert idxOddSeven (gramOddThree (ZMod 3)) oddSevenPhiM := by
  decide

variable {K : Type*} [Field K]

/-- A matrix over `F₃` with an isometry certificate preserves `quadOddForm K`. -/
theorem quadOddForm_map_mulVec (σ : ZMod 3 →+* K)
    (A : Matrix (Fin 3 ⊕ Fin 3 ⊕ Unit) (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3))
    (hA : ∃ U, Aᵀ * gramOddThree (ZMod 3) * A = gramOddThree (ZMod 3) + (U - Uᵀ))
    (v : Fin 3 ⊕ Fin 3 ⊕ Unit → K) : quadOddForm K (A.map σ *ᵥ v) = quadOddForm K v := by
  have h := map_mulVec_dotProduct_of_gram σ (gramOddThree (ZMod 3)) A hA v
  rw [gramOddThree_map] at h
  rw [quadOddForm_eq, quadOddForm_eq, h]

theorem oddSeven_mem_isometryGroup (σ : ZMod 3 →+* K) :
    (∀ i, GeneralLinearGroup.map σ (oddSevenA i) ∈ isometryGroup (quadOddForm K)) ∧
      GeneralLinearGroup.map σ oddSevenH ∈ isometryGroup (quadOddForm K) ∧
        GeneralLinearGroup.map σ oddSevenPhi ∈ isometryGroup (quadOddForm K) := by
  have key : ∀ g : GL (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3),
      GramCert idxOddSeven (gramOddThree (ZMod 3))
        (g : Matrix (Fin 3 ⊕ Fin 3 ⊕ Unit) (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3)) →
      GeneralLinearGroup.map σ g ∈ isometryGroup (quadOddForm K) :=
    fun g hg => map_mem_isometryGroup σ _ g (quadOddForm_map_mulVec σ _ hg.exists)
  refine ⟨fun i => ?_, key oddSevenH oddSevenH_gram, key oddSevenPhi oddSevenPhi_gram⟩
  fin_cases i
  · exact key oddSevenA0 oddSevenA0_gram
  · exact key oddSevenA1 oddSevenA1_gram
  · exact key oddSevenA2 oddSevenA2_gram

theorem oddSeven_mem_omegaGroup (σ : ZMod 3 →+* K) :
    (∀ i, GeneralLinearGroup.map σ (oddSevenA i) ∈ omegaGroup (quadOddForm K)) ∧
      GeneralLinearGroup.map σ oddSevenH ∈ omegaGroup (quadOddForm K) := by
  obtain ⟨ha, hh, hφ⟩ := oddSeven_mem_isometryGroup (K := K) σ
  obtain ⟨h0, h1, h2⟩ := oddSevenA_eq_commutator
  have hmul : ∀ x y : GL (Fin 3 ⊕ Fin 3 ⊕ Unit) (ZMod 3),
      GeneralLinearGroup.map σ x ∈ isometryGroup (quadOddForm K) →
      GeneralLinearGroup.map σ y ∈ isometryGroup (quadOddForm K) →
      GeneralLinearGroup.map σ (x * y) ∈ isometryGroup (quadOddForm K) := fun x y hx hy => by
    rw [map_mul]
    exact Subgroup.mul_mem _ hx hy
  refine ⟨fun i => ?_, map_mem_omegaGroup_of_eq_commutator σ _ oddSevenH_eq_commutator hφ hh⟩
  fin_cases i
  · exact map_mem_omegaGroup_of_eq_commutator σ _ h0 hh (hmul _ _ (ha 1) (ha 2))
  · exact map_mem_omegaGroup_of_eq_commutator σ _ h1 hh (hmul _ _ (hmul _ _ (ha 0) (ha 1)) (ha 2))
  · exact map_mem_omegaGroup_of_eq_commutator σ _ h2 hh (hmul _ _ (ha 0) (ha 2))

/-- **`2³:7` in `Ω₇(K)`, `K` of characteristic `3`**: every faithful irreducible complex
representation of every finite central extension of `Ω₇(K) ⧸ N` (`N` a normal subgroup of scalar
matrices) has dimension at least `7`. -/
theorem degreeBound_seven_omegaOdd_three [CharP K 3]
    {N : Subgroup (GL (Fin 3 ⊕ Fin 3 ⊕ Unit) K)} [N.Normal]
    (hN : ∀ x ∈ N, ∃ c : K,
      (x : Matrix (Fin 3 ⊕ Fin 3 ⊕ Unit) (Fin 3 ⊕ Fin 3 ⊕ Unit) K) = Matrix.scalar _ c) :
    DegreeBound (↥(omegaGroup (quadOddForm K)) ⧸ N.subgroupOf (omegaGroup (quadOddForm K))) 7 :=
  degreeBound_seven_of_model (ZMod.castHom (dvd_refl 3) K) hN oddSevenA oddSevenH
    (oddSeven_mem_omegaGroup _).1 (oddSeven_mem_omegaGroup _).2 oddSevenA_comm oddSevenA_sq
    oddSevenA_ind oddSevenT oddSevenH_conj oddSevenT_fix oddSevenH_pow

end ShortestVectorLIP.Degree
