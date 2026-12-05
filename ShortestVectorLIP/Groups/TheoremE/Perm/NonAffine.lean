import ShortestVectorLIP.Groups.TheoremE.Interfaces

/-!
# Theorem E, (B): the primitive non-affine case (M10, work package C)

This file proves `permNonAffineCase_holds : PermNonAffineCase`, the last case of (B) in
`docs/notes/M10-study.md`, §5.2: "primitive otherwise: `F(H) = 1` …; the deleted permutation
module embeds `H ↪ GL_{t−1}(ℂ)`; (A) for `t − 1`".

For a finite set `X`, the **deleted permutation module** is `V = {v : X → ℂ | ∑ₓ v x = 0}`, the
kernel of the sum of the coordinates (`deletedSumTE`); it has dimension `|X| - 1`
(`finrank_ker_deletedSumTE`). A permutation `g` acts on it by `(g v)(x) = v (g⁻¹ x)`
(`deletedRepTE : Sym(X) →* GL(V)`), and this representation is faithful when `|X| ≥ 2`
(`deletedRepTE_injective`: the vector `δₓ - δ_y`, `y ≠ x`, is fixed by `g` only if `g x = x`).

So a permutation group `H ≤ Sym(X)` in the class has a faithful representation of dimension
`t - 1`, and (A) in dimension `t - 1` with bound `k` gives a nilpotent normal subgroup `N` of index
at most `k`. If `H` has no nontrivial abelian normal subgroup, then `N = 1`: the center of a
nontrivial nilpotent group is nontrivial, and the center of `N` is an abelian normal subgroup of
`H` (it is characteristic in `N`). Hence `|H| = [H : 1] ≤ k`.

## Main results

* `deletedSumTE`, `deletedActTE`, `deletedRepTE`: the deleted permutation module and the action.
* `finrank_ker_deletedSumTE`, `deletedRepTE_injective`.
* `permNonAffineCase_holds`: the interface `PermNonAffineCase`.
-/

namespace ShortestVectorLIP.TheoremE

/-! ## The deleted permutation module -/

section Deleted

variable (X : Type*) [Fintype X]

/-- The sum of the coordinates, `v ↦ ∑ₓ v x`, a linear form on `X → ℂ`. Its kernel is the
deleted permutation module. -/
def deletedSumTE : (X → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ x, v x
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.mul_sum]

variable {X}

theorem deletedSumTE_apply (v : X → ℂ) : deletedSumTE X v = ∑ x, v x :=
  rfl

/-- The sum of the coordinates is invariant under permuting them. -/
theorem deletedSumTE_comp (g : Equiv.Perm X) (v : X → ℂ) :
    deletedSumTE X (fun x => v (g x)) = deletedSumTE X v :=
  Equiv.sum_comp g v

/-- **The deleted permutation module has dimension `|X| - 1`** (for `X` nonempty): the sum of the
coordinates is a surjective linear form on the `|X|`-dimensional space `X → ℂ`. -/
theorem finrank_ker_deletedSumTE [Nonempty X] :
    Module.finrank ℂ (LinearMap.ker (deletedSumTE X)) = Fintype.card X - 1 := by
  classical
  have hsurj : Function.Surjective (deletedSumTE X) := by
    intro a
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨Pi.single x₀ a, ?_⟩
    simp [deletedSumTE_apply]
  have h := LinearMap.finrank_range_add_finrank_ker (deletedSumTE X)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h
  omega

/-- A permutation `g` acting on the deleted permutation module: `(g v)(x) = v (g⁻¹ x)`. -/
def deletedActTE (g : Equiv.Perm X) :
    LinearMap.ker (deletedSumTE X) ≃ₗ[ℂ] LinearMap.ker (deletedSumTE X) where
  toFun v := ⟨fun x => (v : X → ℂ) (g⁻¹ x), by
    rw [LinearMap.mem_ker, deletedSumTE_comp]
    exact LinearMap.mem_ker.mp v.2⟩
  invFun v := ⟨fun x => (v : X → ℂ) (g x), by
    rw [LinearMap.mem_ker, deletedSumTE_comp]
    exact LinearMap.mem_ker.mp v.2⟩
  map_add' v w := rfl
  map_smul' a v := rfl
  left_inv v := by
    ext x
    simp
  right_inv v := by
    ext x
    simp

theorem deletedActTE_apply (g : Equiv.Perm X) (v : LinearMap.ker (deletedSumTE X)) (x : X) :
    ((deletedActTE g v : LinearMap.ker (deletedSumTE X)) : X → ℂ) x = (v : X → ℂ) (g⁻¹ x) :=
  rfl

/-- **The deleted permutation representation** `Sym(X) →* GL(V)`. -/
def deletedRepTE :
    Equiv.Perm X →* (LinearMap.ker (deletedSumTE X) ≃ₗ[ℂ] LinearMap.ker (deletedSumTE X)) where
  toFun := deletedActTE
  map_one' := by
    ext v x
    simp [deletedActTE_apply]
  map_mul' g h := by
    ext v x
    simp [deletedActTE_apply, mul_inv_rev]

/-- **The deleted permutation representation is faithful** when `|X| ≥ 2`: if `g` fixes
`δₓ - δ_y` (`y ≠ x`), then evaluating at `g x` gives `g x = x`. -/
theorem deletedRepTE_injective [Nontrivial X] :
    Function.Injective (deletedRepTE (X := X)) := by
  classical
  rw [injective_iff_map_eq_one]
  intro g hg
  refine Equiv.ext fun x => ?_
  change g x = x
  obtain ⟨y, hyx⟩ := exists_ne x
  let v : LinearMap.ker (deletedSumTE X) := ⟨Pi.single x 1 - Pi.single y 1, by
    rw [LinearMap.mem_ker, deletedSumTE_apply]
    simp [Finset.sum_sub_distrib]⟩
  have hv : ∀ z, (v : X → ℂ) z = (if z = x then 1 else 0) - (if z = y then 1 else 0) := by
    intro z
    simp [v, Pi.single_apply]
  have h2 : (v : X → ℂ) x = (v : X → ℂ) (g x) := by
    have := congrArg (fun f : LinearMap.ker (deletedSumTE X) ≃ₗ[ℂ] LinearMap.ker (deletedSumTE X) =>
      ((f v : LinearMap.ker (deletedSumTE X)) : X → ℂ) (g x)) hg
    simpa [deletedRepTE, deletedActTE_apply] using this
  have hvx : (v : X → ℂ) x = 1 := by
    rw [hv]
    simp [hyx.symm]
  by_contra hgx
  rw [hvx, hv] at h2
  by_cases hgy : g x = y
  · subst hgy
    norm_num [hgx] at h2
  · simp [hgx, hgy] at h2

end Deleted

/-! ## The non-affine case -/

/-- **(B), primitive non-affine case** (`docs/notes/M10-study.md`, §5.2). If `H ≤ Sym(X)` in the
class, `|X| = t ≥ 2`, has no nontrivial abelian normal subgroup, then `|H| ≤ k`, given (A) in
dimension `t - 1` with bound `k`: the deleted permutation module is a faithful representation of
dimension `t - 1`, and the nilpotent normal subgroup of index at most `k` it yields is trivial,
since its center would be a nontrivial abelian normal subgroup of `H`. (Primitivity is not
used.) -/
theorem permNonAffineCase_holds : PermNonAffineCase := by
  intro P _ t k ht hA X _ hX H hH _ hab
  classical
  let : Fintype X := Fintype.ofFinite X
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hfr : Module.finrank ℂ (LinearMap.ker (deletedSumTE X)) = t - 1 := by
    rw [finrank_ker_deletedSumTE, Fintype.card_eq_nat_card, hX]
  obtain ⟨N, hNn, hNnil, hNk⟩ := hA H hH (LinearMap.ker (deletedSumTE X)) hfr
    (deletedRepTE.comp H.subtype) (deletedRepTE_injective.comp H.subtype_injective)
  have hN : N = ⊥ := by
    by_contra hne
    have := hNn
    have := hNnil
    have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hne
    apply Group.IsNilpotent.center_ne_bot N
    have h := hab ((Subgroup.center N).map N.subtype) inferInstance inferInstance
    rwa [Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective] at h
  rw [hN, Subgroup.index_bot] at hNk
  exact hNk

end ShortestVectorLIP.TheoremE
