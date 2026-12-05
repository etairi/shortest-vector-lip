import ShortestVectorLIP.Groups.Degree.Special.TwoCubeSeven

/-!
# A `2³:7` in `SU₆(2)` (M10 data plan §5, row `U₆(2)`)

Explicit matrices over `F₄` for the affine Frobenius lemma (toolkit T7) in the library's model of
`PSU₆(2)` (`CFSG.Open.StatedProj (StatedSU 6 2 K)`, `|K| = 4`; the unitary group of the identity
Gram matrix, `(A^{(2)})ᵀ A = 1`, copied here as `unitaryGroup 6 2 K`).

**The configuration** (plan §5: `2³:7 ≤ L₂(8) ≤ Sp₆(2) ≤ U₆(2)`). In `Sp₆(2)` (Gram matrix
`J = [[0, I], [I, 0]]`) take the `2³` of matrices `[[I, S], [0, I]]`, `S` alternating `3 × 3`, and
the Singer element `h = diag(C, C^{-T})`, `C` the companion matrix of `t³ + t + 1` (the same
configuration as for `Ω±₈(2)`, `OrthogonalTwo.lean`). With `P = [[I, ωI], [I, ω²I]]` over
`F₄ = F₂(ω)` one has `P̄ᵀ P = J`, so `A ↦ P A P⁻¹` maps `Sp₆(2)` into the unitary group of the
identity Gram matrix; the matrices below are the images (found with SageMath 10.9, scratch script
not kept). Membership in `SU₆`: the unitary condition is checked by `decide`, and the determinant
is `1` because `det ^ 2 = 1` (resp. `det ^ 7 = 1`) forces it in `F₄` (`F₄ˣ` has order `3`).

`F₄` is the computable field `FieldFour` (`0, 1, ω, ω²` as `0, 1, 2, 3`); the results hold for
every field `K` receiving a ring homomorphism `FieldFour →+* K`.

## Main results

* `le_finrank_seven_unitarySix`, `degreeBound_seven_unitarySix`: the bound `7` for every finite
  central extension of `unitaryGroup 6 2 K ⧸ N` (`N` a normal subgroup of scalar matrices).

## References

* `docs/notes/M10-data-plan.md`, §5; `docs/notes/M10-phase0b.md`, Table B (`S₆(2) ≤ U₆(2)`,
  `2³:7 ≤ L₂(8) ≤ S₆(2)`).
-/

namespace ShortestVectorLIP.Degree

open Module Matrix

/-! ## A computable field with four elements -/

/-- The field `F₄ = F₂(ω)`, `ω² = ω + 1`, with `a + b ω` represented by `a + 2 b` (so `0, 1, ω, ω²`
are `0, 1, 2, 3`). The operations use bitwise operations on `ℕ`, which the kernel evaluates
efficiently (as AxiomMath/CFSG's `CFSG.GH74.KGroups.GF4`). -/
structure FieldFour where
  /-- The representative in `Fin 4`. -/
  val : Fin 4

instance : DecidableEq FieldFour := fun a b =>
  if h : a.val = b.val then isTrue (by cases a; cases b; simp_all)
  else isFalse (fun e => h (e ▸ rfl))

namespace FieldFour

/-- The element with representative `n % 4`. -/
def ofNat' (n : ℕ) : FieldFour := ⟨⟨n % 4, Nat.mod_lt n (by norm_num)⟩⟩

/-- The representative as a natural number. -/
def toNat (a : FieldFour) : ℕ := a.val.val

/-- Product of representatives: carry-less multiplication, then `ω² = ω + 1`. -/
def mulNat (a b : ℕ) : ℕ :=
  let r := (if b &&& 1 = 1 then a else 0) ^^^ (if b &&& 2 = 2 then a <<< 1 else 0)
  if r &&& 4 = 4 then r ^^^ 7 else r

instance : Zero FieldFour := ⟨ofNat' 0⟩
instance : One FieldFour := ⟨ofNat' 1⟩
instance : Add FieldFour := ⟨fun a b => ofNat' (a.toNat ^^^ b.toNat)⟩
instance : Neg FieldFour := ⟨fun a => a⟩
instance : Mul FieldFour := ⟨fun a b => ofNat' (mulNat a.toNat b.toNat)⟩
/-- `a⁻¹ = a²` (`F₄ˣ` has order `3`; `0⁻¹ = 0`). -/
instance : Inv FieldFour := ⟨fun a => ofNat' (mulNat a.toNat a.toNat)⟩

instance : Fintype FieldFour :=
  Fintype.ofEquiv (Fin 4) ⟨FieldFour.mk, FieldFour.val, fun _ => rfl, fun _ => rfl⟩

instance : Field FieldFour :=
  Field.ofMinimalAxioms FieldFour (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem card : Fintype.card FieldFour = 4 := rfl

end FieldFour

/-- A `6 × 6` matrix over `F₄` from its table of representatives. -/
def fieldFourMat (A : Matrix (Fin 6) (Fin 6) (Fin 4)) : Matrix (Fin 6) (Fin 6) FieldFour :=
  A.map FieldFour.mk

/-- `a 0 = P [[I, E₀₁ + E₁₀], [0, I]] P⁻¹`. -/
def unitarySixA0M : Matrix (Fin 6) (Fin 6) FieldFour := fieldFourMat
  !![1, 1, 0, 0, 1, 0; 1, 1, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0; 0, 1, 0, 1, 1, 0; 1, 0, 0, 1, 1, 0;
    0, 0, 0, 0, 0, 1]

/-- `a 1 = P [[I, E₀₂ + E₂₀], [0, I]] P⁻¹`. -/
def unitarySixA1M : Matrix (Fin 6) (Fin 6) FieldFour := fieldFourMat
  !![1, 0, 1, 0, 0, 1; 0, 1, 0, 0, 0, 0; 1, 0, 1, 1, 0, 0; 0, 0, 1, 1, 0, 1; 0, 0, 0, 0, 1, 0;
    1, 0, 0, 1, 0, 1]

/-- `a 2 = P [[I, E₁₂ + E₂₁], [0, I]] P⁻¹`. -/
def unitarySixA2M : Matrix (Fin 6) (Fin 6) FieldFour := fieldFourMat
  !![1, 0, 0, 0, 0, 0; 0, 1, 1, 0, 0, 1; 0, 1, 1, 0, 1, 0; 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 1, 1;
    0, 1, 0, 0, 1, 1]

/-- `h = P diag(C, C^{-T}) P⁻¹`. -/
def unitarySixHM : Matrix (Fin 6) (Fin 6) FieldFour := fieldFourMat
  !![2, 0, 1, 2, 0, 0; 1, 0, 3, 0, 0, 2; 0, 1, 0, 0, 0, 0; 3, 0, 0, 3, 0, 1; 0, 0, 3, 1, 0, 2;
    0, 0, 0, 0, 1, 0]

/-- `h⁻¹`. -/
def unitarySixHinvM : Matrix (Fin 6) (Fin 6) FieldFour := fieldFourMat
  !![3, 1, 0, 2, 0, 0; 0, 0, 1, 0, 0, 0; 1, 2, 0, 0, 2, 0; 3, 0, 0, 2, 1, 0; 0, 0, 0, 0, 0, 1;
    0, 3, 0, 1, 3, 0]

/-- The involution `a 0` in `GL₆(F₄)`. -/
def unitarySixA0 : GL (Fin 6) FieldFour := ⟨unitarySixA0M, unitarySixA0M, by decide, by decide⟩

/-- The involution `a 1` in `GL₆(F₄)`. -/
def unitarySixA1 : GL (Fin 6) FieldFour := ⟨unitarySixA1M, unitarySixA1M, by decide, by decide⟩

/-- The involution `a 2` in `GL₆(F₄)`. -/
def unitarySixA2 : GL (Fin 6) FieldFour := ⟨unitarySixA2M, unitarySixA2M, by decide, by decide⟩

/-- The three commuting involutions generating the `2³`. -/
def unitarySixA : Fin 3 → GL (Fin 6) FieldFour := ![unitarySixA0, unitarySixA1, unitarySixA2]

/-- The element `h` of order `7`. -/
def unitarySixH : GL (Fin 6) FieldFour := ⟨unitarySixHM, unitarySixHinvM, by decide, by decide⟩

theorem unitarySixA_comm :
    ∀ i j, unitarySixA i * unitarySixA j = unitarySixA j * unitarySixA i := by
  decide

theorem unitarySixA_sq : ∀ i, unitarySixA i ^ 2 = 1 := by decide

theorem unitarySixA_ind : ∀ (v : Fin 3 → ZMod 2) (c : FieldFour),
    ((twoCubeProd unitarySixA v : GL (Fin 6) FieldFour) : Matrix (Fin 6) (Fin 6) FieldFour) =
      Matrix.scalar _ c → v = 0 := by
  decide

theorem unitarySixH_conj : ∀ j, unitarySixH * unitarySixA j * unitarySixH⁻¹ =
    twoCubeProd unitarySixA (fun i => singerT i j) := by
  decide

theorem unitarySixH_pow : unitarySixH ^ 7 = 1 := by decide

/-- The unitary condition `(A^{(2)})ᵀ A = 1` for the generators. -/
theorem unitarySix_unitary :
    (∀ i, (((unitarySixA i : GL (Fin 6) FieldFour) : Matrix (Fin 6) (Fin 6) FieldFour).map
      (· ^ 2))ᵀ * ((unitarySixA i : GL (Fin 6) FieldFour) : Matrix (Fin 6) (Fin 6) FieldFour) =
        1) ∧
      (((unitarySixH : GL (Fin 6) FieldFour) : Matrix (Fin 6) (Fin 6) FieldFour).map (· ^ 2))ᵀ *
        ((unitarySixH : GL (Fin 6) FieldFour) : Matrix (Fin 6) (Fin 6) FieldFour) = 1 := by
  decide

/-- A matrix `A` over `F₄` with `A ^ m = 1` and `m` prime to `3` has determinant `1`. -/
theorem det_eq_one_of_pow_eq_one_fieldFour {n : ℕ} (A : Matrix (Fin n) (Fin n) FieldFour)
    {m : ℕ} (hm : m = 2 ∨ m = 7) (hA : A ^ m = 1) : A.det = 1 := by
  have h := congrArg Matrix.det hA
  rw [Matrix.det_pow, Matrix.det_one] at h
  generalize A.det = x at h ⊢
  rcases hm with rfl | rfl
  · revert x
    decide
  · revert x
    decide

variable {K : Type*} [Field K]

/-- A unitary matrix of determinant `1` over `F`, mapped to `K`, lies in `unitaryGroup n q K`. -/
theorem map_mem_unitaryGroup {F : Type*} [Field F] (σ : F →+* K) {n : ℕ} (q : ℕ)
    (g : GL (Fin n) F) (hdet : (g : Matrix (Fin n) (Fin n) F).det = 1)
    (hu : ((g : Matrix (Fin n) (Fin n) F).map (· ^ q))ᵀ * (g : Matrix (Fin n) (Fin n) F) = 1) :
    GeneralLinearGroup.map σ g ∈ unitaryGroup n q K := by
  apply Subgroup.subset_closure
  refine ⟨?_, ?_⟩
  · change ((g : Matrix (Fin n) (Fin n) F).map σ).det = 1
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_one]
  · change (((g : Matrix (Fin n) (Fin n) F).map σ).map (· ^ q))ᵀ *
      (g : Matrix (Fin n) (Fin n) F).map σ = 1
    have h1 : ((g : Matrix (Fin n) (Fin n) F).map σ).map (· ^ q) =
        ((g : Matrix (Fin n) (Fin n) F).map (· ^ q)).map σ := by
      rw [Matrix.map_map, Matrix.map_map]
      congr 1
      funext x
      simp [map_pow]
    rw [h1, ← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      ← map_mul, hu, map_one]

theorem unitarySix_mem (σ : FieldFour →+* K) {m : ℕ} (hm : m = 2) :
    (∀ i, GeneralLinearGroup.map σ (unitarySixA i) ∈ unitaryGroup 6 m K) ∧
      GeneralLinearGroup.map σ unitarySixH ∈ unitaryGroup 6 m K := by
  subst hm
  obtain ⟨hua, huh⟩ := unitarySix_unitary
  refine ⟨fun i => map_mem_unitaryGroup σ 2 _ ?_ (hua i), map_mem_unitaryGroup σ 2 _ ?_ huh⟩
  · refine det_eq_one_of_pow_eq_one_fieldFour _ (Or.inl rfl) ?_
    rw [← Units.val_pow_eq_pow_val, unitarySixA_sq, Units.val_one]
  · refine det_eq_one_of_pow_eq_one_fieldFour _ (Or.inr rfl) ?_
    rw [← Units.val_pow_eq_pow_val, unitarySixH_pow, Units.val_one]

/-- **`2³:7` in `SU₆(2)`**: for every field `K` with a ring homomorphism `σ : F₄ →+* K` and every
normal subgroup `N` of scalar matrices, every faithful irreducible complex representation of
every finite central extension of `unitaryGroup 6 m K ⧸ N`, `m = 2`, has dimension at least
`7`. -/
theorem le_finrank_seven_unitarySix (σ : FieldFour →+* K) {m : ℕ} (hm : m = 2)
    {N : Subgroup (GL (Fin 6) K)} [N.Normal]
    (hN : ∀ x ∈ N, ∃ c : K, (x : Matrix (Fin 6) (Fin 6) K) = Matrix.scalar _ c)
    {L : Type*} [Group L] [Finite L] {π : L →* ↥(unitaryGroup 6 m K) ⧸
      N.subgroupOf (unitaryGroup 6 m K)}
    (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center L)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) (hirr : HM16.IsIrreducibleLin ρ.range) :
    7 ≤ finrank ℂ W :=
  le_finrank_seven_of_model σ hN unitarySixA unitarySixH (unitarySix_mem σ hm).1
    (unitarySix_mem σ hm).2 unitarySixA_comm unitarySixA_sq unitarySixA_ind singerT
    unitarySixH_conj singerT_fix unitarySixH_pow hπ hker ρ hρ hirr

/-- `DegreeBound (unitaryGroup 6 m K ⧸ N) 7`, `m = 2` (`le_finrank_seven_unitarySix`). -/
theorem degreeBound_seven_unitarySix (σ : FieldFour →+* K) {m : ℕ} (hm : m = 2)
    {N : Subgroup (GL (Fin 6) K)} [N.Normal]
    (hN : ∀ x ∈ N, ∃ c : K, (x : Matrix (Fin 6) (Fin 6) K) = Matrix.scalar _ c) :
    DegreeBound (↥(unitaryGroup 6 m K) ⧸ N.subgroupOf (unitaryGroup 6 m K)) 7 :=
  fun _ _ _ _ _ hπ hker _ _ _ _ ρ hρ hirr =>
    le_finrank_seven_unitarySix σ hm hN hπ hker ρ hρ hirr

end ShortestVectorLIP.Degree
