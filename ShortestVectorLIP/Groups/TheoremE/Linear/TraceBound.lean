import Mathlib

/-!
# Theorem E: `[M : Z] ≤ (dim W)²` by a trace argument (M10, work package D)

The dimension bound of the primitive case with `F(G) > Z(G)` of statement (A) of Theorem E
(`docs/notes/M10-study.md`, §5.2: "`[M,M]` acts faithfully by scalars, so the `M`-orbit of a
weight of `A` on `W` has `q^m` elements: `dim W ≥ q^m`"). We use a trace argument instead of
weights; with `[M : Z] = q^{2m}` (`relIndex_eq_sq_of_maximal_commute`) it gives
`dim W ≥ q^m`.

Let `ρ : M →* End(W)` be a representation of a finite group on a nonzero finite-dimensional
complex space such that every nontrivial commutator `⁅x, y⁆` acts as a scalar `c ≠ 1`, and let
`Z` contain every element commuting with all of `M`. For `t ∉ Z` pick `w` with `⁅w, t⁆ ≠ 1`;
then `ρ(w) ρ(t) ρ(w)⁻¹ = c ρ(t)` with `c ≠ 1`, so `tr ρ(t) = 0`
(`trace_eq_zero_of_commutator_eq_smul`). Hence the operators `ρ(t)`, `t` running over
representatives of the cosets `M ⧸ Z`, are linearly independent (multiply a relation by
`ρ(s)⁻¹` and take traces), and `[M : Z] ≤ dim End(W) = (dim W)²`
(`natCard_quotient_le_finrank_sq`).

## References

* `docs/notes/M10-study.md`, §5.2 (primitive case, `F(G) > Z(G)`).
-/

namespace ShortestVectorLIP.TheoremE

open scoped commutatorElement

variable {M : Type*} [Group M] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- If `⁅w, t⁆` acts as a scalar `c ≠ 1`, then `tr ρ(t) = 0`: conjugation by `ρ(w)` multiplies
`ρ(t)` by `c` and preserves its trace. -/
theorem trace_eq_zero_of_commutator_eq_smul (ρ : M →* Module.End ℂ W) {w t : M} {c : ℂ}
    (hc : c ≠ 1) (hwt : ρ ⁅w, t⁆ = c • 1) : LinearMap.trace ℂ W (ρ t) = 0 := by
  have h1 : ρ w * ρ t * ρ w⁻¹ = c • ρ t := by
    rw [← map_mul, ← map_mul, show w * t * w⁻¹ = ⁅w, t⁆ * t by
      rw [commutatorElement_def]; group, map_mul, hwt, smul_mul_assoc, one_mul]
  have h2 : LinearMap.trace ℂ W (ρ w * ρ t * ρ w⁻¹) = LinearMap.trace ℂ W (ρ t) := by
    rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [h1, map_smul, smul_eq_mul] at h2
  have h3 : (c - 1) * LinearMap.trace ℂ W (ρ t) = 0 := by
    rw [sub_mul, h2, one_mul, sub_self]
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h) hc
  · exact h

/-- **`[M : Z] ≤ (dim W)²`.** Let `ρ : M →* End(W)` be a representation of a finite group on a
nonzero finite-dimensional complex space, such that every nontrivial commutator acts as a scalar
different from `1`, and let `Z ≤ M` contain every element commuting with all of `M`. Then the
number of cosets of `Z` is at most `(dim W)²`. -/
theorem natCard_quotient_le_finrank_sq [FiniteDimensional ℂ W] [Finite M] [Nontrivial W]
    (ρ : M →* Module.End ℂ W)
    (Z : Subgroup M) (hscal : ∀ x y : M, ⁅x, y⁆ ≠ 1 → ∃ c : ℂ, c ≠ 1 ∧ ρ ⁅x, y⁆ = c • 1)
    (hZ : ∀ t : M, (∀ w : M, w * t = t * w) → t ∈ Z) :
    Nat.card (M ⧸ Z) ≤ Module.finrank ℂ W ^ 2 := by
  classical
  have htr : ∀ t : M, t ∉ Z → LinearMap.trace ℂ W (ρ t) = 0 := by
    intro t ht
    obtain ⟨w, hw⟩ : ∃ w : M, w * t ≠ t * w := by
      by_contra h
      push Not at h
      exact ht (hZ t h)
    obtain ⟨c, hc, hwt⟩ := hscal w t (by rwa [Ne, commutatorElement_eq_one_iff_mul_comm])
    exact trace_eq_zero_of_commutator_eq_smul ρ hc hwt
  have : Fintype (M ⧸ Z) := Fintype.ofFinite _
  let v : M ⧸ Z → Module.End ℂ W := fun c => ρ (Quotient.out c)
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c₀
    have h1 := congrArg (fun f => LinearMap.trace ℂ W (ρ ((Quotient.out c₀)⁻¹) * f)) hg
    simp only [v, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, mul_zero,
      map_zero] at h1
    rw [Finset.sum_eq_single c₀] at h1
    · rw [← map_mul, inv_mul_cancel, map_one, LinearMap.trace_one] at h1
      exact (mul_eq_zero.mp h1).resolve_right
        (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
    · intro c _ hc
      rw [← map_mul, htr _ ?_, mul_zero]
      intro hmem
      apply hc
      rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c₀]
      exact (QuotientGroup.eq.mpr hmem).symm
    · intro h
      exact absurd (Finset.mem_univ c₀) h
  calc Nat.card (M ⧸ Z) = Fintype.card (M ⧸ Z) := Nat.card_eq_fintype_card
    _ ≤ Module.finrank ℂ (Module.End ℂ W) := hv.fintype_card_le_finrank
    _ = Module.finrank ℂ W ^ 2 := by rw [Module.finrank_linearMap, sq]

end ShortestVectorLIP.TheoremE
