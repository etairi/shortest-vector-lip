import ShortestVectorLIP.Groups.TheoremE.Interfaces
import ShortestVectorLIP.Groups.TheoremE.Linear.Basic
import ShortestVectorLIP.Groups.Fitting.Basic
import ShortestVectorLIP.Groups.Fitting.CompositionFactors

/-!
# Theorem E, (A): the reducible case (M10, work package B)

This file proves `linearReducibleCase_holds : LinearReducibleCase`, the reducible case of (A) in
`docs/notes/M10-study.md`, §5.2: "**Reducible**: `V = V₁ ⊕ V₂` (Maschke); `N = G ∩ (F(G₁) ×
F(G₂))` is nilpotent normal".

If a finite `G ≤ GL(V)` is reducible, Maschke's theorem (`isCompletelyReducibleLin_of_charZero`)
gives `V = V₁ ⊕ V₂` with nonzero `G`-invariant summands of dimensions `n₁ + n₂ = n`. The groups
`Gᵢ` induced on `Vᵢ` are quotients of `G` (so in the class) acting faithfully on `Vᵢ`, so (A)
below `n` bounds `[Gᵢ : F(Gᵢ)] ≤ b nᵢ`. An element acting trivially on `V₁` and `V₂` is trivial,
so `G` is a subdirect product of `G₁` and `G₂`, and `index_fittingSubgroup_le_mul`
(`Groups/Fitting/Basic.lean`) gives `[G : F(G)] ≤ b n₁ * b n₂`.

## Main results

* `eq_one_of_restrictHom_eq_one`: an element acting trivially on two complementary invariant
  subspaces is trivial.
* `index_fittingSubgroup_restrictGroup_le`: the induction hypothesis applied to the group induced
  on an invariant subspace of smaller dimension.
* `linearReducibleCase_holds`.
-/

namespace ShortestVectorLIP.TheoremE

open Module HM16

section Restrict

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {G : Subgroup (V ≃ₗ[F] V)}

/-- **Complementary invariant subspaces**: an element of `G` acting trivially on `W` and on a
complement `W'` (both `G`-invariant) is the identity. -/
theorem eq_one_of_restrictHom_eq_one {W W' : Submodule F V} (hW : IsInvariantLin G W)
    (hW' : IsInvariantLin G W') (hc : IsCompl W W') (g : G) (h1 : restrictHom G W hW g = 1)
    (h2 : restrictHom G W' hW' g = 1) : g = 1 := by
  rw [restrictHom_eq_one_iff] at h1 h2
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  have hv : v ∈ W ⊔ W' := by
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.mp hv
  change (g : V ≃ₗ[F] V) (w + w') = w + w'
  rw [map_add, h1 w hw, h2 w' hw']

/-- The group induced on an invariant subspace is finite when `G` is. -/
theorem finite_range_restrictHom [Finite G] {W : Submodule F V} (hW : IsInvariantLin G W) :
    Finite (restrictHom G W hW).range :=
  Finite.of_surjective _ (restrictHom G W hW).rangeRestrict_surjective

end Restrict

variable {P : ∀ (Q : Type) [Group Q], Prop}

/-- **The induction hypothesis on an invariant subspace**: if (A) holds in dimension
`k = dim W` with bound `b`, the group induced by `G` (in the class) on the invariant subspace `W`
has Fitting index at most `b k`. -/
theorem index_fittingSubgroup_restrictGroup_le (hP : IsIsoInvariant P) {V : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {G : Subgroup (V ≃ₗ[ℂ] V)} [Finite G]
    (hG : CompositionFactorsSatisfy G P) {W : Submodule ℂ V} (hW : IsInvariantLin G W) {k : ℕ}
    (hk : finrank ℂ W = k) {b : ℕ} (ih : FittingBound P k b) :
    (fittingSubgroup (restrictHom G W hW).range).index ≤ b := by
  have := finite_range_restrictHom hW
  exact index_fittingSubgroup_le_iff.mpr
    (ih _ (hG.of_surjective hP _ (restrictHom G W hW).rangeRestrict_surjective) W hk _
      (restrictHom G W hW).range.subtype_injective)

/-- **(A), reducible case** (`LinearReducibleCase`, `docs/notes/M10-study.md`, §5.2): a reducible
finite `G ≤ GL(V)` in the class, `dim V = n ≥ 2`, has a nilpotent normal subgroup of index at
most `b n₁ * b n₂` for some `n₁ + n₂ = n`, `nᵢ ≥ 1`, given (A) below `n` with bound `b`. -/
theorem linearReducibleCase_holds : LinearReducibleCase := by
  intro P hP n b hn ih V _ _ _ hV G _ hG hirr
  have hVnt : Nontrivial V := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
  obtain ⟨W, hW, hW0, hWt⟩ : ∃ W : Submodule ℂ V, IsInvariantLin G W ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
    by_contra h
    push Not at h
    exact hirr ⟨hVnt, fun W hW => (eq_or_ne W ⊥).imp_right (h W hW)⟩
  obtain ⟨W', hW', hc⟩ := isCompletelyReducibleLin_of_charZero G W hW
  have hsum : finrank ℂ W + finrank ℂ W' = n := hV ▸ Submodule.finrank_add_eq_of_isCompl hc
  have hW'0 : W' ≠ ⊥ := fun h => hWt (by rw [← sup_bot_eq W, ← h, hc.sup_eq_top])
  have h1 : 1 ≤ finrank ℂ W := Submodule.one_le_finrank_iff.mpr hW0
  have h2 : 1 ≤ finrank ℂ W' := Submodule.one_le_finrank_iff.mpr hW'0
  have key := index_fittingSubgroup_le_mul (restrictHom G W hW).rangeRestrict
    (restrictHom G W' hW').rangeRestrict (restrictHom G W hW).rangeRestrict_surjective
    (restrictHom G W' hW').rangeRestrict_surjective fun g hg1 hg2 =>
      eq_one_of_restrictHom_eq_one hW hW' hc g (congrArg Subtype.val hg1)
        (congrArg Subtype.val hg2)
  refine ⟨finrank ℂ W, finrank ℂ W', h1, h2, hsum, index_fittingSubgroup_le_iff.mp
    (key.trans (Nat.mul_le_mul ?_ ?_))⟩
  · exact index_fittingSubgroup_restrictGroup_le hP hG hW rfl (ih _ (by omega))
  · exact index_fittingSubgroup_restrictGroup_le hP hG hW' rfl (ih _ (by omega))

end ShortestVectorLIP.TheoremE
