import SingleExponentialLIP.Lattice.Restriction

/-!
# Projections of lattices away from lattice subspaces

Algorithm 1.1 and `Shell_D` create new lattices by projecting a lattice away from a subspace
spanned by lattice vectors: `π_{V⊥} K` with `V = ⟨X(K)⟩` (Algorithm 1.1, line 13), `π_{W⊥} J` in
Step 3, and `π_{U⊥} J` in Step 5. Such a projection is again a lattice: it is locally finite
(`locallyFinite_projAway`). For `y = π_{W⊥} x` with `x ∈ K` choose real coordinates of `π_W x`
in a basis `b` of `W` taken from `K`, and subtract their integer parts: the resulting `x' ∈ K`
has the same projection and `‖π_W x'‖ ≤ Σ ‖b_i‖`, so `y` is the projection of one of the finitely
many lattice points of norm at most `‖y‖ + Σ ‖b_i‖`.

## Main results

* `SingleExponentialLIP.LocallyFinite.mono`: subgroups of locally finite subgroups are
  locally finite.
* `SingleExponentialLIP.locallyFinite_projAway`: the projection away from the span of finitely
  many lattice vectors is locally finite.
* `SingleExponentialLIP.locallyFinite_shellQuotient`: `J = π_{V⊥} K` with `V = ⟨X(K)⟩` is a lattice.
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem LocallyFinite.mono {K L : AddSubgroup E} (hK : LocallyFinite K) (hLK : L ≤ K) :
    LocallyFinite L :=
  fun R => (hK R).subset fun _ hv => ⟨hLK hv.1, hv.2⟩

/-- Reduction modulo the integer span of a linearly independent family of lattice vectors: every
lattice point has a translate in the lattice whose `W`-component is small, where `W` is the span
of the family. -/
theorem exists_reduce {K : AddSubgroup E} {ι : Type*} [Fintype ι] (b : ι → E)
    (hbK : ∀ i, b i ∈ K) (hb : LinearIndependent ℝ b) {x : E} (hx : x ∈ K) :
    ∃ x' ∈ K, ∃ c : ι → ℤ, x' = x - ∑ i, (c i : ℝ) • b i ∧
      ‖(span ℝ (Set.range b)).starProjection x'‖ ≤ ∑ i, ‖b i‖ := by
  classical
  set W := span ℝ (Set.range b)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  -- the basis of `W` given by `b`
  let B : Module.Basis ι ℝ W := Module.Basis.span hb
  have hBb : ∀ i, (B i : E) = b i := fun i => congrArg Subtype.val (Module.Basis.span_apply hb i)
  set p : W := W.orthogonalProjectionOnto x
  set r := B.repr p
  refine ⟨x - ∑ i, ((⌊r i⌋ : ℤ) : ℝ) • b i, ?_, fun i => ⌊r i⌋, rfl, ?_⟩
  · refine K.sub_mem hx (K.sum_mem fun i _ => ?_)
    have : ((⌊r i⌋ : ℤ) : ℝ) • b i = (⌊r i⌋ : ℤ) • b i := by
      rw [Int.cast_smul_eq_zsmul]
    rw [this]
    exact K.zsmul_mem (hbK i) _
  · have hsum_mem : ∑ i, ((⌊r i⌋ : ℤ) : ℝ) • b i ∈ W :=
      W.sum_mem fun i _ => W.smul_mem _ (subset_span (Set.mem_range_self i))
    rw [map_sub, starProjection_eq_self_iff.2 hsum_mem]
    -- `π_W x = Σ r_i b_i`
    have hp : W.starProjection x = ∑ i, r i • b i := by
      rw [starProjection_apply]
      change ((p : W) : E) = _
      conv_lhs => rw [← B.sum_repr p]
      simp only [Submodule.coe_sum, Submodule.coe_smul, hBb]
      rfl
    rw [hp, ← Finset.sum_sub_distrib]
    calc ‖∑ i, (r i • b i - ((⌊r i⌋ : ℤ) : ℝ) • b i)‖
        ≤ ∑ i, ‖r i • b i - ((⌊r i⌋ : ℤ) : ℝ) • b i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖b i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, Int.self_sub_floor,
          abs_of_nonneg (Int.fract_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

/-- The projection of a locally finite subgroup away from the span of finitely many of its
elements is locally finite. -/
theorem locallyFinite_projAway {K : AddSubgroup E} (hK : LocallyFinite K) (S : Finset E)
    (hSK : ∀ x ∈ S, x ∈ K) : LocallyFinite (projAway (span ℝ (S : Set E)) K) := by
  classical
  obtain ⟨t, htS, hspan, hli⟩ := exists_linearIndependent ℝ (S : Set E)
  have htfin : t.Finite := S.finite_toSet.subset htS
  have : Fintype t := htfin.fintype
  let b : t → E := fun x => x
  have hbK : ∀ i, b i ∈ K := fun i => hSK _ (htS i.2)
  have hrange : Set.range b = t := Subtype.range_coe
  have hW : span ℝ (Set.range b) = span ℝ (S : Set E) := by rw [hrange, hspan]
  set M := ∑ i, ‖b i‖
  intro R
  have hfin := (hK (R + M)).image (span ℝ (S : Set E))ᗮ.starProjection
  refine hfin.subset ?_
  rintro y ⟨hy, hyR⟩
  obtain ⟨x, hxK, rfl⟩ := mem_projAway.1 hy
  obtain ⟨x', hx'K, c, hx', hsmall⟩ := exists_reduce b hbK hli hxK
  rw [hW] at hsmall
  have hcW : ∑ i, (c i : ℝ) • b i ∈ span ℝ (S : Set E) := by
    rw [← hW]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have hproj : (span ℝ (S : Set E))ᗮ.starProjection x' =
      (span ℝ (S : Set E))ᗮ.starProjection x := by
    rw [hx', map_sub, starProjection_orthogonal_apply_eq_zero hcW, sub_zero]
  refine ⟨x', ⟨hx'K, ?_⟩, hproj⟩
  have hdec := starProjection_add_starProjection_orthogonal (K := span ℝ (S : Set E)) x'
  calc ‖x'‖ = ‖(span ℝ (S : Set E)).starProjection x' +
        (span ℝ (S : Set E))ᗮ.starProjection x'‖ := by rw [hdec]
    _ ≤ ‖(span ℝ (S : Set E)).starProjection x'‖ +
        ‖(span ℝ (S : Set E))ᗮ.starProjection x'‖ := norm_add_le _ _
    _ ≤ M + R := by rw [hproj]; exact add_le_add hsmall hyR
    _ = R + M := add_comm _ _

/-- `J = π_{V⊥} K` with `V = ⟨X(K)⟩` is a lattice: it is locally finite. -/
theorem locallyFinite_shellQuotient {K : AddSubgroup E} (hK : LocallyFinite K) :
    LocallyFinite (shellQuotient K hK) :=
  locallyFinite_projAway hK (shortestShell K hK) fun _ hx => (mem_shortestShell.1 hx).1

end SingleExponentialLIP
