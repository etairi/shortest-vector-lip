import ShortestVectorLIP.Groups.HM16.LargeP.SpecialBase

/-!
# [HM16, Theorem 3.1(1)]: the case analysis in dimension two (M5, WS5)

Let `K ≤ GL(U)` with `dim U = 2`. [HM16, Theorem 3.1(1)(a)] asks for a basis `x, y` of `U` such
that every element of `K` fixing the line `⟨x⟩` fixes the line `⟨y⟩` (`HasGoodBasis K`). This
file proves it in the three cases of the proof:

* `K` fixes a line `⟨x₀⟩`: take any `x ∉ ⟨x₀⟩` and `y = x₀` (`hasGoodBasis_of_fixed_line`);
* `K` permutes a pair of independent lines `⟨a⟩, ⟨b⟩`: take `x = a`, `y = b`
  (`hasGoodBasis_of_fixesLinePair`);
* the characteristic does not divide `|K|`: the stabilizer of any line `⟨x⟩` has an invariant
  complement `⟨y⟩` by averaging a projection (Maschke; `hasGoodBasis_of_not_dvd`).

`hasGoodBasis_of_finrank_two` combines them. Its hypothesis `hprim` (a group with no invariant line
and no invariant pair of lines has order prime to the characteristic) replaces Hering's theorem;
for solvable groups in characteristic `≥ 5` it is proved separately
(`docs/notes/M5-WS5-review.md`, §A.1).
-/

namespace ShortestVectorLIP.HM16

section GL2

variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U] {K : Subgroup (U ≃ₗ[F] U)}

/-- `K` maps the pair of lines `{⟨a⟩, ⟨b⟩}` to itself. -/
def FixesLinePair (K : Subgroup (U ≃ₗ[F] U)) (a b : U) : Prop :=
  ∀ g ∈ K, ((∃ c : F, g a = c • a) ∧ (∃ c : F, g b = c • b)) ∨
    ((∃ c : F, g a = c • b) ∧ (∃ c : F, g b = c • a))

/-- A nonzero vector and a vector off its line are linearly independent. -/
theorem linearIndependent_pair_of_notMem_span {x y : U} (hx : x ≠ 0)
    (hy : y ∉ Submodule.span F {x}) : LinearIndependent F ![x, y] := by
  rw [linearIndependent_fin2]
  refine ⟨fun h0 => hy ?_, fun a ha => hy ?_⟩
  · have hy0 : y = 0 := h0
    rw [hy0]
    exact Submodule.zero_mem _
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at ha
    rw [Submodule.mem_span_singleton]
    by_cases ha0 : a = 0
    · rw [ha0, zero_smul] at ha
      exact absurd ha.symm hx
    · exact ⟨a⁻¹, by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩

/-- In dimension two, a nonzero vector and a vector off its line span the space. -/
theorem span_pair_eq_top_of_finrank_two (hU : Module.finrank F U = 2) {x y : U} (hx : x ≠ 0)
    (hy : y ∉ Submodule.span F {x}) : Submodule.span F {x, y} = ⊤ := by
  have : FiniteDimensional F U := Module.finite_of_finrank_pos (by omega)
  have hli := linearIndependent_pair_of_notMem_span hx hy
  have hrank := finrank_span_eq_card hli
  have hr : Set.range ![x, y] = {x, y} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  have h2 : Module.finrank F (Submodule.span F {x, y}) = Module.finrank F U := by
    rw [hU, ← hr]
    exact hrank
  exact Submodule.eq_top_of_finrank_eq h2

/-- In dimension two, a line is not the whole space. -/
theorem exists_notMem_span_singleton_of_finrank_two (hU : Module.finrank F U = 2) (x : U) :
    ∃ y : U, y ∉ Submodule.span F {x} := by
  have : FiniteDimensional F U := Module.finite_of_finrank_pos (by omega)
  by_contra hall
  push Not at hall
  have htop : Submodule.span F {x} = ⊤ := Submodule.eq_top_iff'.mpr hall
  by_cases hx : x = 0
  · rw [hx, Submodule.span_singleton_eq_bot.mpr rfl] at htop
    have h1 := congrArg (fun W : Submodule F U => Module.finrank F W) htop
    simp only [finrank_bot, finrank_top] at h1
    omega
  · have h1 : Module.finrank F (Submodule.span F {x}) = 1 := finrank_span_singleton hx
    rw [htop, finrank_top] at h1
    omega

/-- **Fixed line**: if `K` fixes the line `⟨x₀⟩`, then any `x ∉ ⟨x₀⟩` and `y = x₀` form a good
basis. -/
theorem hasGoodBasis_of_fixed_line (hU : Module.finrank F U = 2) {x₀ : U} (hx₀ : x₀ ≠ 0)
    (h : ∀ g ∈ K, ∃ c : F, g x₀ = c • x₀) : HasGoodBasis K := by
  obtain ⟨x, hx⟩ := exists_notMem_span_singleton_of_finrank_two hU x₀
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ Submodule.zero_mem _)
  refine ⟨x, x₀, ?_, hx0, fun g hg _ => h g hg⟩
  rw [Set.pair_comm]
  exact span_pair_eq_top_of_finrank_two hU hx₀ hx

/-- **Pair of lines**: if `K` maps `{⟨a⟩, ⟨b⟩}` to itself for independent `a, b`, then `a, b` is
a good basis. -/
theorem hasGoodBasis_of_fixesLinePair (hU : Module.finrank F U = 2) {a b : U}
    (hab : LinearIndependent F ![a, b]) (h : FixesLinePair K a b) : HasGoodBasis K := by
  have ha : a ≠ 0 := by
    have := hab.ne_zero 0
    simpa using this
  have hb : b ∉ Submodule.span F {a} := by
    intro hb
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb
    have := (LinearIndependent.pair_iff.mp hab) c (-1) (by rw [← hc]; simp)
    exact one_ne_zero (neg_eq_zero.mp this.2)
  refine ⟨a, b, span_pair_eq_top_of_finrank_two hU ha hb, ha, fun g hg ⟨c, hc⟩ => ?_⟩
  rcases h g hg with ⟨_, hgb⟩ | ⟨⟨d, hd⟩, _⟩
  · exact hgb
  · -- `g a ∈ ⟨a⟩ ∩ ⟨b⟩ = 0`, impossible
    exfalso
    have hda : d • b = c • a := hd.symm.trans hc
    have hd0 : d = 0 := by
      by_contra hd0
      exact hb (Submodule.mem_span_singleton.mpr
        ⟨d⁻¹ * c, by rw [mul_smul, ← hda, smul_smul, inv_mul_cancel₀ hd0, one_smul]⟩)
    rw [hd0, zero_smul] at hd
    exact ha (g.injective (hd.trans (map_zero g).symm))

/-- **Maschke for a line in dimension two**: if the characteristic does not divide `|K|`, then for
any `x ≠ 0` the stabilizer of `⟨x⟩` fixes a complementary line, so `K` has a good basis. -/
theorem hasGoodBasis_of_not_dvd [Finite F] (hU : Module.finrank F U = 2)
    (hK : ¬ ringChar F ∣ Nat.card K) : HasGoodBasis K := by
  classical
  have : FiniteDimensional F U := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : U)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F hx
  set L : Submodule F U := Submodule.span F {x} with hL
  set H : Subgroup (U ≃ₗ[F] U) := K ⊓ submoduleStabilizer L with hH
  have : Fintype H := Fintype.ofFinite H
  -- elements of `H` act on `x` by the scalar `f (h x)`
  have hHx : ∀ h : U ≃ₗ[F] U, h ∈ H → h x = f (h x) • x := by
    intro h hh
    have hmem : h x ∈ L := ((hh.2 x).mpr (Submodule.mem_span_singleton_self x))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rw [← hc, map_smul, hf, smul_eq_mul, mul_one]
  have hHx' : ∀ h : U ≃ₗ[F] U, h ∈ H → f (h x) * f (h.symm x) = 1 := by
    intro h hh
    have h1 : h x = f (h x) • x := hHx h hh
    generalize hc : f (h x) = c at h1 ⊢
    have hne : c ≠ 0 := specialBase_coeff_ne_zero hx h1
    have h2 : h.symm x = c⁻¹ • x := by
      apply h.injective
      rw [LinearEquiv.apply_symm_apply, map_smul, h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [h2, map_smul, hf, smul_eq_mul, mul_one, mul_inv_cancel₀ hne]
  have hcard : (Nat.card H : F) ≠ 0 := by
    rw [Ne, ringChar.spec]
    exact fun hdvd => hK (hdvd.trans (Subgroup.card_dvd_of_le inf_le_left))
  -- the averaged functional `φ`
  set φ : U →ₗ[F] F := (Nat.card H : F)⁻¹ •
    ∑ h : H, f ((h : U ≃ₗ[F] U) x) • (f ∘ₗ ((h : U ≃ₗ[F] U).symm : U →ₗ[F] U)) with hφ
  have hφ_apply : ∀ u, φ u = (Nat.card H : F)⁻¹ *
      ∑ h : H, f ((h : U ≃ₗ[F] U) x) * f ((h : U ≃ₗ[F] U).symm u) := by
    intro u
    rw [hφ, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    rfl
  have hφx : φ x = 1 := by
    rw [hφ_apply, Finset.sum_congr rfl fun (h : H) _ => hHx' h.1 h.2, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
      inv_mul_cancel₀ hcard]
  have hφg : ∀ g : H, ∀ u, φ ((g : U ≃ₗ[F] U) u) = f ((g : U ≃ₗ[F] U) x) * φ u := by
    intro g u
    rw [hφ_apply, hφ_apply, ← Equiv.sum_comp (Equiv.mulLeft g), Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.coe_mulLeft, Subgroup.coe_mul]
    have hsymm : ((g : U ≃ₗ[F] U) * (k : U ≃ₗ[F] U)).symm ((g : U ≃ₗ[F] U) u) =
        (k : U ≃ₗ[F] U).symm u := by
      apply ((g : U ≃ₗ[F] U) * (k : U ≃ₗ[F] U)).injective
      rw [LinearEquiv.apply_symm_apply]
      change (g : U ≃ₗ[F] U) u = (g : U ≃ₗ[F] U) ((k : U ≃ₗ[F] U) ((k : U ≃ₗ[F] U).symm u))
      rw [LinearEquiv.apply_symm_apply]
    obtain ⟨c, hkc, hfc⟩ : ∃ c, (k : U ≃ₗ[F] U) x = c • x ∧ f ((k : U ≃ₗ[F] U) x) = c :=
      ⟨_, hHx k k.2, rfl⟩
    rw [hsymm, show ((g : U ≃ₗ[F] U) * (k : U ≃ₗ[F] U)) x =
      (g : U ≃ₗ[F] U) ((k : U ≃ₗ[F] U) x) from rfl, hfc, hkc, map_smul, map_smul, smul_eq_mul]
    ring
  -- a vector `y` in the kernel of `φ`, off the line `⟨x⟩`
  obtain ⟨z, hz⟩ := exists_notMem_span_singleton_of_finrank_two hU x
  set y := z - φ z • x with hy
  have hφy : φ y = 0 := by rw [hy, map_sub, map_smul, hφx, smul_eq_mul, mul_one, sub_self]
  have hyL : y ∉ L := by
    intro hyL
    exact hz (by
      have : z = y + φ z • x := by rw [hy, sub_add_cancel]
      rw [this]
      exact Submodule.add_mem _ hyL (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)))
  have htop : Submodule.span F {x, y} = ⊤ := span_pair_eq_top_of_finrank_two hU hx hyL
  have hy0 : y ≠ 0 := fun h0 => hyL (h0 ▸ Submodule.zero_mem _)
  refine ⟨x, y, htop, hx, fun g hg ⟨c, hc⟩ => ?_⟩
  have hgL : ∀ w ∈ L, g w ∈ L := by
    intro w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, hc, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  have hgH : g ∈ H := ⟨hg, mem_submoduleStabilizer_of_forall_mem hgL⟩
  have hφgy : φ (g y) = 0 := by
    have := hφg ⟨g, hgH⟩ y
    rw [this, hφy, mul_zero]
  -- `g y` lies in `ker φ`, which is the line `⟨y⟩`
  have hmem : g y ∈ Submodule.span F {x, y} := htop ▸ Submodule.mem_top
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
  have ha : a = 0 := by
    have := congrArg φ hab
    rw [map_add, map_smul, map_smul, hφx, hφy, hφgy, smul_eq_mul, smul_eq_mul, mul_one,
      mul_zero, add_zero] at this
    exact this
  refine ⟨b, ?_⟩
  rw [← hab, ha, zero_smul, zero_add]

/-- **[HM16, Theorem 3.1(1)(a)]**, given the primitive case: if `K ≤ GL(U)`, `dim U = 2`, and
the absence of an invariant line and of an invariant pair of independent lines forces `|K|` to be
prime to the characteristic, then `K` has a good basis. -/
theorem hasGoodBasis_of_finrank_two [Finite F] (hU : Module.finrank F U = 2)
    (hprim : (∀ x : U, x ≠ 0 → ¬ ∀ g ∈ K, ∃ c : F, g x = c • x) →
      (∀ a b : U, LinearIndependent F ![a, b] → ¬ FixesLinePair K a b) →
        ¬ ringChar F ∣ Nat.card K) :
    HasGoodBasis K := by
  by_cases h1 : ∃ x : U, x ≠ 0 ∧ ∀ g ∈ K, ∃ c : F, g x = c • x
  · obtain ⟨x, hx, h⟩ := h1
    exact hasGoodBasis_of_fixed_line hU hx h
  by_cases h2 : ∃ a b : U, LinearIndependent F ![a, b] ∧ FixesLinePair K a b
  · obtain ⟨a, b, hab, h⟩ := h2
    exact hasGoodBasis_of_fixesLinePair hU hab h
  push Not at h1 h2
  refine hasGoodBasis_of_not_dvd hU (hprim (fun x hx h => ?_) h2)
  obtain ⟨g, hg, hne⟩ := h1 x hx
  obtain ⟨c, hc⟩ := h g hg
  exact hne c hc

end GL2

end ShortestVectorLIP.HM16
