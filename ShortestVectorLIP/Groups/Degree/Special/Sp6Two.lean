import ShortestVectorLIP.Groups.Degree.Special.CoverTools

/-!
# `Sp₆(2)`: a PN certificate `7:6` (M10 data plan §5, row `Sp₆(2)`)

`R₆₀(Sp₆(2)) = 5` (`need_Sp6_2`, `Groups/Degree/Arith/Special.lean`); the family bound
`q^{2r−4} = 4` is too small. A Singer-type element of order `7` and an element acting on it by
`g ↦ g⁵` (`5` has order `6` modulo `7`) give `DegreeBound 6` for all covers
(`degreeBound_of_pn`).

The certificate is given by `6 × 6` matrices over `ZMod 2` in the basis `Fin 3 ⊕ Fin 3` of
AxiomMath/CFSG's model `StatedSp 3 K` (Gram matrix `fromBlocks 0 1 (-1) 0`):
`sp6G = diag(C, C^{-T})` with `C` the companion matrix of `x³ + x + 1` (a Levi element of the
Siegel parabolic), and `sp6H = fromBlocks 0 B₁ B₂ 0`; all relations are checked by `decide`.
They are transported along any ring homomorphism `σ : ZMod 2 →+* K` into any subgroup `H` of
`GL (Fin 3 ⊕ Fin 3) K` containing the isometries of the Gram matrix, and give
`DegreeBound (H ⧸ N.subgroupOf H) 6` for every `N` whose elements vanish at the entry
`(inl 1, inl 0)` (e.g. the scalars) (`degreeBound_sp6Two`).

## References

* `docs/notes/M10-data-plan.md`, §5; `docs/notes/M10-phase0b.md`, Table B (`7:6 ≤ L₂(8):3 ≤
  Sp₆(2)`, `e(7a) = 6`).
-/

namespace ShortestVectorLIP.Degree

open Matrix

/-- The companion matrix of `x³ + x + 1` over `ZMod 2` (order `7`). -/
def sp6C : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 1; 1, 0, 1; 0, 1, 0]

/-- `C^{-T}`. -/
def sp6C' : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 1; 1, 0, 0; 0, 1, 0]

/-- `C⁻¹`. -/
def sp6Ci : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 0, 1; 1, 0, 0]

/-- `(C^{-T})⁻¹ = Cᵀ`. -/
def sp6Ci' : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 0; 0, 0, 1; 1, 1, 0]

/-- The upper right block of the normalizing element. -/
def sp6B₁ : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 0, 1, 0; 0, 1, 1]

/-- The lower left block of the normalizing element. -/
def sp6B₂ : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 0, 1, 1; 0, 0, 1]

/-- The element of order `7`. -/
def sp6G : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2) := fromBlocks sp6C 0 0 sp6C'

/-- Its inverse. -/
def sp6Gi : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2) := fromBlocks sp6Ci 0 0 sp6Ci'

/-- The normalizing element (`sp6H * sp6G * sp6H⁻¹ = sp6G ^ 5`). -/
def sp6H : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2) := fromBlocks 0 sp6B₁ sp6B₂ 0

/-- Its inverse. -/
def sp6Hi : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2) :=
  fromBlocks 0 !![1, 0, 0; 0, 1, 1; 0, 0, 1] !![1, 0, 0; 0, 1, 0; 0, 1, 1] 0

/-- The Gram matrix of AxiomMath/CFSG's `StatedSp 3`. -/
def sp6J (R : Type*) [Ring R] : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R := fromBlocks 0 1 (-1) 0

theorem sp6G_mul_sp6Gi : sp6G * sp6Gi = 1 := by decide +kernel

theorem sp6Gi_mul_sp6G : sp6Gi * sp6G = 1 := by decide +kernel

theorem sp6H_mul_sp6Hi : sp6H * sp6Hi = 1 := by decide +kernel

theorem sp6Hi_mul_sp6H : sp6Hi * sp6H = 1 := by decide +kernel

theorem sp6G_gram : sp6Gᵀ * sp6J (ZMod 2) * sp6G = sp6J (ZMod 2) := by decide +kernel

theorem sp6H_gram : sp6Hᵀ * sp6J (ZMod 2) * sp6H = sp6J (ZMod 2) := by decide +kernel

theorem sp6G_pow_seven : sp6G ^ 7 = 1 := by decide +kernel

theorem sp6H_conj_sp6G : sp6H * sp6G * sp6Hi = sp6G ^ 5 := by decide +kernel

theorem sp6G_offDiag : sp6G (Sum.inl 1) (Sum.inl 0) = 1 := by decide +kernel

/-- `5` has order `6` modulo `7`. -/
theorem sp6_orderOf_five_zmod_seven : orderOf ((5 : ℕ) : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩

/-- The Gram matrix is preserved by ring homomorphisms. -/
theorem sp6J_map {R S : Type*} [Ring R] [Ring S] (σ : R →+* S) :
    (sp6J R).map σ = sp6J S := by
  rw [sp6J, sp6J, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero σ),
    Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.map_neg _ (map_neg σ),
    Matrix.map_one _ (map_zero σ) (map_one σ)]

/-- **`DegreeBound 6` for the projective symplectic group `Sp₆(K)/N`, `char K = 2`**: for a ring
homomorphism `σ : ZMod 2 →+* K` into a field, a subgroup `H ≤ GL (Fin 3 ⊕ Fin 3) K` containing
every isometry of `fromBlocks 0 1 (-1) 0`, and a normal subgroup `N` whose elements vanish at
the entry `(inl 1, inl 0)`, every faithful irreducible complex representation of every finite
perfect central extension of `H ⧸ N.subgroupOf H` has dimension at least `6`. -/
theorem degreeBound_sp6Two {K : Type*} [Field K] (σ : ZMod 2 →+* K)
    (H N : Subgroup (GL (Fin 3 ⊕ Fin 3) K)) [(N.subgroupOf H).Normal]
    (hH : ∀ A : GL (Fin 3 ⊕ Fin 3) K,
      (A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K)ᵀ * sp6J K *
        (A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K) = sp6J K → A ∈ H)
    (hN : ∀ z ∈ N, (z : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K) (Sum.inl 1) (Sum.inl 0) = 0) :
    DegreeBound (H ⧸ N.subgroupOf H) 6 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let g₀ : GL (Fin 3 ⊕ Fin 3) (ZMod 2) := ⟨sp6G, sp6Gi, sp6G_mul_sp6Gi, sp6Gi_mul_sp6G⟩
  let h₀ : GL (Fin 3 ⊕ Fin 3) (ZMod 2) := ⟨sp6H, sp6Hi, sp6H_mul_sp6Hi, sp6Hi_mul_sp6H⟩
  set φ := Matrix.GeneralLinearGroup.map (n := Fin 3 ⊕ Fin 3) σ
  have hval : ∀ a : GL (Fin 3 ⊕ Fin 3) (ZMod 2),
      ((φ a : GL (Fin 3 ⊕ Fin 3) K) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K) =
        (a : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2)).map σ := fun a => rfl
  have hgram : ∀ a : GL (Fin 3 ⊕ Fin 3) (ZMod 2),
      (a : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2))ᵀ * sp6J (ZMod 2) *
        (a : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2)) = sp6J (ZMod 2) → φ a ∈ H := by
    intro a ha
    apply hH
    rw [hval, ← sp6J_map σ, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ha]
  have hg7 : g₀ ^ 7 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact sp6G_pow_seven)
  have hk : h₀ * g₀ * h₀⁻¹ = g₀ ^ 5 := Units.ext (by
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
    exact sp6H_conj_sp6G)
  have h := degreeBound_quotient_of_pn H N (hgram g₀ sp6G_gram) (hgram h₀ sp6H_gram)
    (p := 7) (by rw [← map_pow, hg7, map_one])
    (not_mem_of_offDiag_ne_zero hN (by
      rw [hval]
      change σ (sp6G (Sum.inl 1) (Sum.inl 0)) ≠ 0
      rw [sp6G_offDiag, map_one]
      exact one_ne_zero))
    (k := 5) (by rw [← map_inv, ← map_mul, ← map_mul, hk, map_pow])
  rwa [sp6_orderOf_five_zmod_seven] at h

end ShortestVectorLIP.Degree
