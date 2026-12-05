import ShortestVectorLIP.Groups.Degree.Classical.Siegel

/-!
# The hyperbolic frame of the minus-type quadratic form (M10 data plan §4, row `²D_r`)

CFSG's model of `²D_r(q) = PΩ⁻_{2r}(q)` is the projective `Ω` of the quadratic form
`StatedQuadMinus r K b c` on `K ^ (Fin (r − 1) ⊕ (Fin (r − 1) ⊕ Fin 2))`,
`∑ᵢ v (inl i) v (inr (inl i)) + x ² + b x y + c y ²` with `x = v (inr (inr 0))`,
`y = v (inr (inr 1))`: the orthogonal sum of `r − 1` hyperbolic planes and the plane
`x ² + b x y + c y ²` (anisotropic when `s ² + b s + c` has no root in `K`, as in CFSG's model; the
Witt index is then `r − 1`). This file states that form without the classification
(`quadFormMinus n K b c`, rank
`n = r − 1` of the hyperbolic part; it is definitionally CFSG's form) and the hyperbolic frame
`(inl i, inr (inl i))`, `i < n`, of its hyperbolic part (`HyperbolicFrame.minus n`).

The Siegel transformations of that frame (`siegelX`, `siegelY` of
`Groups/Degree/Classical/Siegel.lean`) fix the two coordinates of the anisotropic plane and
preserve the hyperbolic part, so they are isometries of `quadFormMinus n K b c` for all `b, c`
(`siegelX_mem_isometrySubgroup_minus`, `siegelY_mem_isometrySubgroup_minus`); for `n ≥ 3` they
are commutators of such isometries, so they lie in `Ω = ⁅O, O⁆` (`siegelX_mem_omega_minus`,
`siegelY_mem_omega_minus`). Hence the type-`D` Heisenberg configuration of the long-root
subsystem `D_{r−1}` gives the bound of plan §4 row `²D_r`
(`minus_siegel_pow_le_finrank_of_cover`): for `n = m + 3`, `q = |K|`, `p = char K` and any
`φ : Ω →* X` that kills only scalar matrices, every faithful representation (over an
algebraically closed field of characteristic zero) of every central extension of `X` whose kernel
has order prime to `p` has dimension at least `q ^ (2 (m + 1)) = q ^ (2 r − 6)`. The anisotropy
of the plane is not used.

## References

* `docs/notes/M10-data-plan.md`, §4 (row `²D_r`: the `D_{r−1}` long-root subsystem, bound
  `q ^ (2 r − 6)`).
-/

namespace ShortestVectorLIP.Degree

open Matrix Module

namespace HyperbolicFrame

/-- The frame `(Sum.inl i, Sum.inr (Sum.inl i))` of `Fin n ⊕ (Fin n ⊕ Fin 2)` (the hyperbolic part
of the minus-type orthogonal model). -/
def minus (n : ℕ) : HyperbolicFrame (Fin n ⊕ (Fin n ⊕ Fin 2)) n :=
  ⟨Sum.inl, Sum.inr ∘ Sum.inl, Sum.inl_injective, Sum.inr_injective.comp Sum.inl_injective,
    fun _ _ => Sum.inl_ne_inr⟩

/-- The coordinates of the anisotropic plane are not first coordinates of the minus frame. -/
theorem minus_aniso_ne_e {n : ℕ} (a : Fin 2) (k : Fin n) :
    (Sum.inr (Sum.inr a) : Fin n ⊕ (Fin n ⊕ Fin 2)) ≠ (minus n).e k :=
  Sum.inr_ne_inl

/-- The coordinates of the anisotropic plane are not second coordinates of the minus frame. -/
theorem minus_aniso_ne_f {n : ℕ} (a : Fin 2) (k : Fin n) :
    (Sum.inr (Sum.inr a) : Fin n ⊕ (Fin n ⊕ Fin 2)) ≠ (minus n).f k := fun h =>
  Sum.inr_ne_inl (Sum.inr_injective h)

end HyperbolicFrame

section Minus

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The minus-type quadratic form
`∑ᵢ v (inl i) v (inr (inl i)) + x ² + b x y + c y ²`, `x = v (inr (inr 0))`,
`y = v (inr (inr 1))`, on `K ^ (Fin n ⊕ (Fin n ⊕ Fin 2))` (the form of CFSG's
`StatedQuadMinus (n + 1) K b c`). -/
def quadFormMinus (n : ℕ) (K : Type*) [CommRing K] (b c : K) (v : Fin n ⊕ (Fin n ⊕ Fin 2) → K) :
    K :=
  ∑ i : Fin n, v (Sum.inl i) * v (Sum.inr (Sum.inl i)) + v (Sum.inr (Sum.inr 0)) ^ 2 +
    b * v (Sum.inr (Sum.inr 0)) * v (Sum.inr (Sum.inr 1)) + c * v (Sum.inr (Sum.inr 1)) ^ 2

/-- The minus-type form is the hyperbolic form of its frame plus the anisotropic plane. -/
theorem quadFormMinus_eq_hypForm (b c : K) (v : Fin n ⊕ (Fin n ⊕ Fin 2) → K) :
    quadFormMinus n K b c v = hypForm (HyperbolicFrame.minus n) v + v (Sum.inr (Sum.inr 0)) ^ 2 +
      b * v (Sum.inr (Sum.inr 0)) * v (Sum.inr (Sum.inr 1)) + c * v (Sum.inr (Sum.inr 1)) ^ 2 :=
  rfl

/-- The Siegel transformations of `εᵢ − εⱼ` of the minus frame are isometries of the minus-type
form. -/
theorem siegelX_mem_isometrySubgroup_minus (b c : K) {i j : Fin n} (hij : i ≠ j) (t : K) :
    siegelX (HyperbolicFrame.minus n) hij t ∈ isometrySubgroup (quadFormMinus n K b c) := by
  refine Subgroup.subset_closure fun v => ?_
  have hx : ∀ a : Fin 2, (((siegelX (HyperbolicFrame.minus n) hij t :
      GL (Fin n ⊕ (Fin n ⊕ Fin 2)) K) : Matrix (Fin n ⊕ (Fin n ⊕ Fin 2))
        (Fin n ⊕ (Fin n ⊕ Fin 2)) K) *ᵥ v) (Sum.inr (Sum.inr a)) = v (Sum.inr (Sum.inr a)) :=
    fun a =>
    siegelX_mulVec_of_ne hij t v (HyperbolicFrame.minus_aniso_ne_e a)
      (HyperbolicFrame.minus_aniso_ne_f a)
  rw [quadFormMinus_eq_hypForm, quadFormMinus_eq_hypForm, hypForm_siegelX_mulVec, hx, hx]

/-- The Siegel transformations of `εᵢ + εⱼ` of the minus frame are isometries of the minus-type
form. -/
theorem siegelY_mem_isometrySubgroup_minus (b c : K) (i j : Fin n) (t : K) :
    siegelY (HyperbolicFrame.minus n) i j t ∈ isometrySubgroup (quadFormMinus n K b c) := by
  refine Subgroup.subset_closure fun v => ?_
  have hx : ∀ a : Fin 2, (((siegelY (HyperbolicFrame.minus n) i j t :
      GL (Fin n ⊕ (Fin n ⊕ Fin 2)) K) : Matrix (Fin n ⊕ (Fin n ⊕ Fin 2))
        (Fin n ⊕ (Fin n ⊕ Fin 2)) K) *ᵥ v) (Sum.inr (Sum.inr a)) = v (Sum.inr (Sum.inr a)) :=
    fun a =>
    siegelY_mulVec_of_ne i j t v (HyperbolicFrame.minus_aniso_ne_e a)
  rw [quadFormMinus_eq_hypForm, quadFormMinus_eq_hypForm, hypForm_siegelY_mulVec, hx, hx]

/-- **Every Siegel transformation `X_{ij}` of the minus frame lies in `Ω⁻ = ⁅O, O⁆`** (frame rank
`≥ 3`). -/
theorem siegelX_mem_omega_minus (b c : K) {m : ℕ} {i j : Fin (m + 3)} (hij : i ≠ j) (t : K) :
    siegelX (HyperbolicFrame.minus (m + 3)) hij t ∈
      ⁅isometrySubgroup (quadFormMinus (m + 3) K b c),
        isometrySubgroup (quadFormMinus (m + 3) K b c)⁆ :=
  siegelX_mem_commutator _ _ (fun _ _ h t => siegelX_mem_isometrySubgroup_minus b c h t) hij t

/-- **Every Siegel transformation `Y_{ij}` of the minus frame lies in `Ω⁻ = ⁅O, O⁆`** (frame rank
`≥ 3`). -/
theorem siegelY_mem_omega_minus (b c : K) {m : ℕ} (i j : Fin (m + 3)) (t : K) :
    siegelY (HyperbolicFrame.minus (m + 3)) i j t ∈
      ⁅isometrySubgroup (quadFormMinus (m + 3) K b c),
        isometrySubgroup (quadFormMinus (m + 3) K b c)⁆ :=
  siegelY_mem_commutator _ _ (fun _ _ h t => siegelX_mem_isometrySubgroup_minus b c h t)
    (fun i j t => siegelY_mem_isometrySubgroup_minus b c i j t) i j t

end Minus

section Bound

variable {K : Type*} [Field K] {K' W : Type*} [Field K'] [AddCommGroup W] [Module K' W]

/-- **The Heisenberg bound of type `D_{m+3}` inside the minus-type group** (plan §4 row `²D_r`,
`r = m + 4`): let `K` be a finite field of characteristic `p`, `b, c ∈ K` arbitrary, `Ω` the
commutator subgroup of the isometry group of `quadFormMinus (m + 3) K b c`, `φ : Ω →* X` a
homomorphism killing only scalar matrices, and `π : L →* X` a central extension of a finite group
whose kernel has order prime to `p`. Every faithful representation `W` of `L` over an
algebraically closed field of characteristic zero has `q ^ (2 (m + 1)) ≤ dim W`, `q = |K|`. -/
theorem minus_siegel_pow_le_finrank_of_cover [IsAlgClosed K'] [CharZero K']
    [FiniteDimensional K' W] [Finite K] {p : ℕ} [CharP K p] (m : ℕ) (b c : K) {X : Type*}
    [Group X]
    (φ : (⁅isometrySubgroup (quadFormMinus (m + 3) K b c),
      isometrySubgroup (quadFormMinus (m + 3) K b c)⁆ :
        Subgroup (GL (Fin (m + 3) ⊕ (Fin (m + 3) ⊕ Fin 2)) K)) →* X)
    (hφ : ∀ g, φ g = 1 → ∃ u : K, ((g : GL (Fin (m + 3) ⊕ (Fin (m + 3) ⊕ Fin 2)) K) :
      Matrix (Fin (m + 3) ⊕ (Fin (m + 3) ⊕ Fin 2)) (Fin (m + 3) ⊕ (Fin (m + 3) ⊕ Fin 2)) K) =
        Matrix.scalar _ u)
    {L : Type*} [Group L] [Finite L] {π : L →* X} (hπ : IsCoprimeCentralExt π p)
    (ρ : L →* (W ≃ₗ[K'] W)) (hρ : Function.Injective ρ) :
    Nat.card K ^ (2 * (m + 1)) ≤ finrank K' W :=
  siegel_pow_le_finrank_of_cover (HyperbolicFrame.minus (m + 3)) _
    (fun _ _ hij t => siegelX_mem_omega_minus b c hij t)
    (fun i j t => siegelY_mem_omega_minus b c i j t) φ hφ hπ ρ hρ

end Bound

end ShortestVectorLIP.Degree
