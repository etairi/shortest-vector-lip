import ShortestVectorLIP.Groups.HM16.LargeP.GL2

/-!
# Linear algebra in dimension two for [HM16, Theorem 3.1(1)] (M5, WS5)

Tools for the primitive case of [HM16, Theorem 3.1(1)] (review `docs/notes/M5-WS5-review.md`,
§A.1), which shows that a solvable `K ≤ GL(U)`, `dim U = 2`, in characteristic `p ≥ 5` with no
invariant line and no invariant pair of lines has order prime to `p`:

* `span_eq_top_of_linearIndependent_pair`: two independent vectors span a plane;
* `exists_eq_add_smul_of_commute`: in dimension two, an endomorphism commuting with a non-scalar
  `a` is `α + β a`;
* `exists_fixed_of_pow_ringChar_eq_one`: an element `w` with `w ^ p = 1` (`p` the characteristic)
  fixes a nonzero vector;
* `eq_one_of_isScalar_of_pow_ringChar_eq_one`: a scalar `w` with `w ^ p = 1` is `1`;
* `exists_eigenvector_of_commute_unipotent`: in dimension two, an endomorphism commuting with
  some `w ≠ 1`, `w ^ p = 1`, has an eigenvector.
-/

namespace ShortestVectorLIP.HM16

section GL2Lemmas

variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U]

/-- In dimension two, two linearly independent vectors span the space. -/
theorem span_eq_top_of_linearIndependent_pair (hU : Module.finrank F U = 2) {x y : U}
    (h : LinearIndependent F ![x, y]) : Submodule.span F {x, y} = ⊤ := by
  have : FiniteDimensional F U := Module.finite_of_finrank_pos (by omega)
  have hrank := finrank_span_eq_card h
  have hr : Set.range ![x, y] = {x, y} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  have h2 : Module.finrank F (Submodule.span F {x, y}) = Module.finrank F U := by
    rw [hU, ← hr]
    exact hrank
  exact Submodule.eq_top_of_finrank_eq h2

/-- **Centralizer of a non-scalar endomorphism in dimension two**: if `a` is not a scalar and `b`
commutes with `a`, then `b = α + β a`. -/
theorem exists_eq_add_smul_of_commute (hU : Module.finrank F U = 2) {a b : Module.End F U}
    (ha : ¬ ∃ c : F, a = c • 1) (hab : Commute a b) : ∃ α β : F, b = α • 1 + β • a := by
  obtain ⟨v, hv⟩ : ∃ v : U, LinearIndependent F ![v, a v] := by
    by_contra h
    push Not at h
    exact ha (LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent h)
  have htop := span_eq_top_of_linearIndependent_pair hU hv
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp (htop ▸ Submodule.mem_top : b v ∈ _)
  refine ⟨α, β, LinearMap.ext_on htop fun w hw => ?_⟩
  rcases hw with rfl | hw
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact hαβ.symm
  · rw [Set.mem_singleton_iff] at hw
    subst hw
    have hba : b (a v) = a (b v) := by
      have := congrArg (fun f : Module.End F U => f v) hab.eq.symm
      simpa only [mul_apply_eq_comp] using this
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
    rw [hba, ← hαβ, map_add, map_smul, map_smul]

/-- **Unipotent elements fix a nonzero vector**: if `w ^ p = 1` for the characteristic `p`, then
`w` fixes some `v ≠ 0`. -/
theorem exists_fixed_of_pow_ringChar_eq_one [Fact (ringChar F).Prime] [FiniteDimensional F U]
    [Nontrivial U] {w : U ≃ₗ[F] U} (hw : w ^ ringChar F = 1) : ∃ v : U, v ≠ 0 ∧ w v = v := by
  set p := ringChar F
  have : CharP F p := ringChar.charP F
  have hinjA : Function.Injective (algebraMap F (Module.End F U)) := by
    intro c d hcd
    obtain ⟨v, hv⟩ := exists_ne (0 : U)
    have := congrArg (fun f : Module.End F U => f v) hcd
    simp only [Module.algebraMap_end_apply] at this
    exact smul_left_injective F hv this
  have : CharP (Module.End F U) p := charP_of_injective_algebraMap hinjA p
  set N : Module.End F U := (w : Module.End F U) - 1 with hN
  have hw' : (w : Module.End F U) ^ p = 1 := by
    have := congrArg (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := F) (M := U)) hw
    rwa [map_pow, map_one] at this
  have hNp : N ^ p = 0 := by
    rw [hN, sub_pow_char_of_commute (p := p) (h := Commute.one_right _), hw', one_pow, sub_self]
  by_contra hall
  push Not at hall
  have hinj : Function.Injective N := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have hv' : N v = 0 := hv
    rw [hN, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hv'
    exact hall v hv0 hv'
  have hinjp : Function.Injective (N ^ p) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact hinj.iterate p
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  exact hv (hinjp (by rw [hNp, LinearMap.zero_apply, map_zero]))

/-- **A scalar unipotent element is trivial**: if `w` acts as a scalar and `w ^ p = 1` for the
characteristic `p`, then `w = 1`. -/
theorem eq_one_of_isScalar_of_pow_ringChar_eq_one [Fact (ringChar F).Prime] [Nontrivial U]
    {w : U ≃ₗ[F] U} (hs : ∃ c : F, ∀ v, w v = c • v) (hw : w ^ ringChar F = 1) : w = 1 := by
  obtain ⟨c, hc⟩ := hs
  set p := ringChar F
  have : CharP F p := ringChar.charP F
  have hpow : ∀ n : ℕ, ∀ v, (w ^ n) v = c ^ n • v := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [pow_succ, mul_apply_eq_comp, hc, map_smul, ih, smul_smul, pow_succ, mul_comm]
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  have hcp : c ^ p = 1 := by
    have h1 := hpow p v
    rw [hw, one_apply_eq_self] at h1
    have h2 : (c ^ p - 1) • v = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv)
  have hc1 : c = 1 := by
    have h0 : (c - 1) ^ p = 0 := by rw [sub_pow_char, hcp, one_pow, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp h0)
  refine LinearEquiv.ext fun x => ?_
  rw [hc, hc1, one_smul]
  rfl

/-- **Commuting with a nontrivial unipotent element** (dimension two): if `a` commutes with
`w ≠ 1` and `w ^ p = 1`, then `a` has an eigenvector. -/
theorem exists_eigenvector_of_commute_unipotent [Fact (ringChar F).Prime]
    (hU : Module.finrank F U = 2) {a : Module.End F U} {w : U ≃ₗ[F] U} (hw1 : w ≠ 1)
    (hw : w ^ ringChar F = 1) (haw : Commute a (w : Module.End F U)) :
    ∃ v : U, v ≠ 0 ∧ ∃ c : F, a v = c • v := by
  have : FiniteDimensional F U := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨v, hv0, hwv⟩ := exists_fixed_of_pow_ringChar_eq_one hw
  refine ⟨v, hv0, ?_⟩
  by_contra hne
  push Not at hne
  have hav : a v ∉ Submodule.span F {v} := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact hne c hc.symm
  have htop := span_pair_eq_top_of_finrank_two hU hv0 hav
  -- `w` fixes `v` and `a v`, hence everything
  have hwav : w (a v) = a v := by
    have := congrArg (fun f : Module.End F U => f v) haw.eq
    simp only [mul_apply_eq_comp, LinearEquiv.coe_coe] at this
    rw [← this, hwv]
  apply hw1
  refine LinearEquiv.ext fun x => ?_
  have hx : x ∈ Submodule.span F {v, a v} := htop ▸ Submodule.mem_top
  exact fixed_of_mem_span (fun u hu => by
    rcases hu with rfl | hu
    · exact hwv
    · rw [Set.mem_singleton_iff] at hu
      rw [hu]
      exact hwav) hx

end GL2Lemmas

end ShortestVectorLIP.HM16
