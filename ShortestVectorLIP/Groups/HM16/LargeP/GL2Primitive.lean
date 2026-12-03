import ShortestVectorLIP.Groups.HM16.LargeP.GL2Lemmas

/-!
# [HM16, Theorem 3.1(1)] for solvable groups in characteristic `≥ 5` (M5, WS5)

Let `K ≤ GL(U)` be solvable, `dim U = 2`, over a finite field of characteristic `p ≥ 5`. If `K`
fixes no line and no pair of independent lines (the *primitive* case), then `p ∤ |K|`
(`not_dvd_card_of_finrank_two`). This replaces Hering's theorem in [HM16, Theorem 3.1(1)]
(`docs/notes/M5-WS5-review.md`, §A.1), and gives [HM16, Theorem 3.1(1)(a)] for solvable groups
(`hasGoodBasis_of_isSolvable`), hence [HM16, Corollaries 3.2(1) and 3.3] for solvable groups in
characteristic `≥ 5` (`exists_isSpecialBase_of_isSolvable`, `exists_isStrongBaseLin_of_isBaseLin`).

## Proof (derived-series form of review §A.1)

Suppose `p ∣ |K|` and let `u ∈ K` have order `p` (Cauchy). Let `D` be the last term of the derived
series of `K` that is not scalar; it is normal in `K` and all its commutators are scalars.

* **`D` abelian**, `a ∈ D` non-scalar. Every `g a g⁻¹ ∈ D` commutes with `a`, so it is `α + β a`
  with `β ≠ 0` (`exists_apply_eq_add_smul_of_commute`).
  * If `a` has an eigenvector, `K` permutes the eigenvectors of `a`: one eigenline is
    `K`-invariant, two eigenlines are permuted (`false_of_eigenvector_of_commute_conj`).
  * Otherwise `a² = β₂ a + α₂` with `β₂² + 4α₂ ≠ 0`, and `u a u⁻¹ ∈ {a, β₂ − a}`, so `u²`
    commutes with `a`; as `u² ≠ 1` is unipotent, `a` has an eigenvector
    (`false_of_noEigenvector`).
* **`D` nonabelian**, `x, y ∈ D` not commuting. Then `y x y⁻¹ = -x`, `x²`, `y²` are nonzero
  scalars (`sq_eq_smul_of_conj_eq_smul`), every `m ∈ D` conjugates `x` to `±x` and `y` to `±y`
  (`conj_eq_one_or_neg_one`), and the sign pair `(1, 1)` occurs only for scalars
  (`exists_scalar_of_commute_of_anticommute`). Among the four conjugates `u^k x u^{-k}`,
  `k ≤ 3`, two have the same sign pair, so `v = u^d` (`0 < d ≤ 3`) multiplies `x' = u^i x u^{-i}`
  by a scalar; then `v` is a scalar unipotent element (`eq_one_of_conj_eq_smul`), so `v = 1`,
  contradicting `0 < d < p` (`false_of_not_commute`).

## References

* [HM16] Z. Halasi, A. Maróti, *The minimal base size for a p-solvable linear group*,
  Proc. Amer. Math. Soc. 144 (2016), 3231–3242; arXiv:1310.5454v3.
-/

namespace ShortestVectorLIP.HM16

open Module

section GL2Primitive

variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U]

/-- In characteristic `≥ 5`, `2 ≠ 0`. -/
theorem two_ne_zero_of_five_le_ringChar (hp : 5 ≤ ringChar F) : (2 : F) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : F) = 0 := by rw [Nat.cast_ofNat]; exact h
  have := Nat.le_of_dvd (by norm_num) (ringChar.dvd h2)
  omega

/-- Commuting automorphisms give commuting endomorphisms. -/
theorem commute_toLinearMap_of_commute {a b : U ≃ₗ[F] U} (h : Commute a b) :
    Commute (a : Module.End F U) (b : Module.End F U) := by
  change (a : Module.End F U) * b = b * a
  rw [← LinearEquiv.coe_toLinearMap_mul, ← LinearEquiv.coe_toLinearMap_mul, h.eq]

/-- A non-scalar automorphism `a` moves some `v` off its line: `v, a v` are independent. -/
theorem exists_linearIndependent_apply_of_not_scalar {a : U ≃ₗ[F] U}
    (ha : ¬ ∃ c : F, ∀ w, a w = c • w) : ∃ v : U, LinearIndependent F ![v, a v] := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := (a : U →ₗ[F] U)) h
  exact ha ⟨c, fun w => by simpa using LinearMap.congr_fun hc w⟩

/-- **Centralizers in dimension two**, pointwise: an automorphism `b` commuting with a non-scalar
`a` is `α + β a`. -/
theorem exists_apply_eq_add_smul_of_commute (hU : finrank F U = 2) {a b : U ≃ₗ[F] U}
    (ha : ¬ ∃ c : F, ∀ w, a w = c • w) (hab : Commute b a) :
    ∃ α β : F, ∀ w, b w = α • w + β • a w := by
  have ha' : ¬ ∃ c : F, (a : Module.End F U) = c • 1 := by
    rintro ⟨c, hc⟩
    exact ha ⟨c, fun w => by simpa using LinearMap.congr_fun hc w⟩
  obtain ⟨α, β, h⟩ := exists_eq_add_smul_of_commute hU ha' (commute_toLinearMap_of_commute hab.symm)
  exact ⟨α, β, fun w => by simpa using LinearMap.congr_fun h w⟩

/-- If `g a g⁻¹` commutes with the non-scalar `a` (dimension two), `g` maps eigenvectors of `a`
to eigenvectors of `a`. -/
theorem exists_eigen_apply_of_commute_conj (hU : finrank F U = 2) {a g : U ≃ₗ[F] U}
    (ha : ¬ ∃ c : F, ∀ w, a w = c • w) (hg : Commute (g * a * g⁻¹) a) {w : U} {μ : F}
    (hw : a w = μ • w) : ∃ μ' : F, a (g w) = μ' • g w := by
  obtain ⟨α, β, h⟩ := exists_apply_eq_add_smul_of_commute hU ha hg
  have h' : ∀ z, g (a (g.symm z)) = α • z + β • a z := h
  have hβ : β ≠ 0 := by
    rintro rfl
    refine ha ⟨α, fun z => g.injective ?_⟩
    have := h' (g z)
    rwa [LinearEquiv.symm_apply_apply, zero_smul, add_zero, ← map_smul] at this
  have h1 := h' (g w)
  rw [LinearEquiv.symm_apply_apply, hw, map_smul] at h1
  have h2 : β • a (g w) = (μ - α) • g w := by rw [sub_smul, h1]; abel
  refine ⟨β⁻¹ * (μ - α), ?_⟩
  rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hβ, one_smul]

/-- **The abelian case with an eigenvector.** If every `g a g⁻¹` (`g ∈ K`) commutes with the
non-scalar `a` and `a` has an eigenvector, then `K` fixes a line or a pair of lines. -/
theorem false_of_eigenvector_of_commute_conj (hU : finrank F U = 2)
    {K : Subgroup (U ≃ₗ[F] U)} {a : U ≃ₗ[F] U} (ha : ¬ ∃ c : F, ∀ w, a w = c • w)
    (hK : ∀ g ∈ K, Commute (g * a * g⁻¹) a)
    (h1 : ∀ x : U, x ≠ 0 → ¬ ∀ g ∈ K, ∃ c : F, g x = c • x)
    (h2 : ∀ x y : U, LinearIndependent F ![x, y] → ¬ FixesLinePair K x y)
    {v₁ : U} (hv₁ : v₁ ≠ 0) {l₁ : F} (hav₁ : a v₁ = l₁ • v₁) : False := by
  have heig : ∀ g ∈ K, ∀ w : U, (∃ μ : F, a w = μ • w) → ∃ μ' : F, a (g w) = μ' • g w :=
    fun g hg w ⟨μ, hμ⟩ => exists_eigen_apply_of_commute_conj hU ha (hK g hg) hμ
  by_cases hall : ∀ w : U, w ≠ 0 → (∃ μ : F, a w = μ • w) → w ∈ Submodule.span F {v₁}
  · refine h1 v₁ hv₁ fun g hg => ?_
    have hgv : g v₁ ≠ 0 := by rwa [ne_eq, g.map_eq_zero_iff]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hall _ hgv (heig g hg v₁ ⟨l₁, hav₁⟩))
    exact ⟨c, hc.symm⟩
  push Not at hall
  obtain ⟨v₂, hv₂, ⟨l₂, hav₂⟩, hv₂s⟩ := hall
  have hli := linearIndependent_pair_of_notMem_span hv₁ hv₂s
  have htop := span_pair_eq_top_of_finrank_two hU hv₁ hv₂s
  have hl : l₁ ≠ l₂ := by
    intro hl
    refine ha ⟨l₁, fun w => ?_⟩
    obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp (htop ▸ Submodule.mem_top : w ∈ _)
    rw [map_add, map_smul, map_smul, hav₁, hav₂, ← hl]
    module
  -- every eigenvector lies on one of the two lines
  have hline : ∀ w : U, (∃ μ : F, a w = μ • w) →
      (∃ c : F, w = c • v₁) ∨ ∃ c : F, w = c • v₂ := by
    rintro w ⟨μ, hμ⟩
    obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp (htop ▸ Submodule.mem_top : w ∈ _)
    rw [map_add, map_smul, map_smul, hav₁, hav₂] at hμ
    have h0 : (c₁ * (l₁ - μ)) • v₁ + (c₂ * (l₂ - μ)) • v₂ = 0 := by
      linear_combination (norm := module) hμ
    obtain ⟨e₁, e₂⟩ := LinearIndependent.pair_iff.mp hli _ _ h0
    by_cases hc₁ : c₁ = 0
    · exact Or.inr ⟨c₂, by rw [hc₁, zero_smul, zero_add]⟩
    by_cases hc₂ : c₂ = 0
    · exact Or.inl ⟨c₁, by rw [hc₂, zero_smul, add_zero]⟩
    exfalso
    have m₁ := sub_eq_zero.mp ((mul_eq_zero.mp e₁).resolve_left hc₁)
    have m₂ := sub_eq_zero.mp ((mul_eq_zero.mp e₂).resolve_left hc₂)
    exact hl (m₁.trans m₂.symm)
  refine h2 v₁ v₂ hli fun g hg => ?_
  -- `g v₁`, `g v₂` lie on the two lines, and not on the same one
  have hbad : ∀ c d : F, ∀ z : U, g v₁ = c • z → g v₂ = d • z → False := by
    intro c d z hc hd
    have h0 : g (d • v₁ + (-c) • v₂) = 0 := by
      rw [map_add, map_smul, map_smul, hc, hd]
      module
    rw [g.map_eq_zero_iff] at h0
    have hc0 : c = 0 := neg_eq_zero.mp (LinearIndependent.pair_iff.mp hli _ _ h0).2
    rw [hc0, zero_smul, g.map_eq_zero_iff] at hc
    exact hv₁ hc
  rcases hline _ (heig g hg v₁ ⟨l₁, hav₁⟩) with ⟨c, hc⟩ | ⟨c, hc⟩ <;>
    rcases hline _ (heig g hg v₂ ⟨l₂, hav₂⟩) with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact (hbad c d v₁ hc hd).elim
  · exact Or.inl ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
  · exact Or.inr ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
  · exact (hbad c d v₂ hc hd).elim

/-- **The abelian case without eigenvectors.** If `a` is non-scalar without eigenvectors and
`u a u⁻¹` commutes with `a`, where `u ^ p = 1` and `u ^ 2 ≠ 1`, we get a contradiction:
`u a u⁻¹ ∈ {a, β₂ - a}`, so `u²` commutes with `a`. -/
theorem false_of_noEigenvector [Fact (ringChar F).Prime] (hU : finrank F U = 2)
    (h2F : (2 : F) ≠ 0) {a u : U ≃ₗ[F] U} (ha : ¬ ∃ c : F, ∀ w, a w = c • w)
    (hno : ∀ v : U, v ≠ 0 → ¬ ∃ c : F, a v = c • v) (hcomm : Commute (u * a * u⁻¹) a)
    (hu : u ^ ringChar F = 1) (hu2 : u ^ 2 ≠ 1) : False := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_apply_of_not_scalar ha
  have hv0 : v ≠ 0 := by simpa using hv.ne_zero 0
  obtain ⟨α₂, β₂, haa⟩ := exists_apply_eq_add_smul_of_commute hU ha
    ((Commute.refl a).mul_left (Commute.refl a))
  have haa' : ∀ w, a (a w) = α₂ • w + β₂ • a w := haa
  obtain ⟨α, β, hb⟩ := exists_apply_eq_add_smul_of_commute hU ha hcomm
  have hb' : ∀ w, u (a (u.symm w)) = α • w + β • a w := hb
  -- the discriminant of `a` is nonzero
  have hdisc : β₂ ^ 2 + 4 * α₂ ≠ 0 := by
    intro hd
    obtain ⟨c, rfl⟩ : ∃ c : F, β₂ = 2 * c := ⟨β₂ / 2, by field_simp⟩
    have hα : α₂ = -c ^ 2 := by
      have h4 : (4 : F) ≠ 0 := by
        have : (4 : F) = 2 * 2 := by norm_num
        rw [this]
        exact mul_ne_zero h2F h2F
      have : 4 * (α₂ + c ^ 2) = 0 := by linear_combination hd
      linear_combination (mul_eq_zero.mp this).resolve_left h4
    by_cases hN : a v - c • v = 0
    · exact hno v hv0 ⟨c, sub_eq_zero.mp hN⟩
    · refine hno _ hN ⟨c, ?_⟩
      rw [map_sub, map_smul, haa']
      linear_combination (norm := module) hα • v
  -- conjugating `a² = α₂ + β₂ a` by `u`
  have e1 : u (a (u.symm (u (a (u.symm v))))) = α₂ • v + β₂ • (α • v + β • a v) := by
    rw [LinearEquiv.symm_apply_apply, haa', map_add, map_smul, map_smul,
      LinearEquiv.apply_symm_apply, hb']
  have e2 : u (a (u.symm (u (a (u.symm v))))) =
      α • (α • v + β • a v) + β • (α • a v + β • (α₂ • v + β₂ • a v)) := by
    rw [hb' v, hb' (α • v + β • a v), map_add, map_smul, map_smul, haa']
  have h0 : (α * α + β * β * α₂ - α₂ - β₂ * α) • v +
      (α * β + β * α + β * β * β₂ - β₂ * β) • a v = 0 := by
    linear_combination (norm := module) e2.symm.trans e1
  obtain ⟨E1, E2⟩ := LinearIndependent.pair_iff.mp hv _ _ h0
  have hβ : β ≠ 0 := by
    rintro rfl
    refine ha ⟨α, fun w => ?_⟩
    have := hb' (u w)
    rw [LinearEquiv.symm_apply_apply, zero_smul, add_zero] at this
    rw [← u.symm_apply_apply (a w), this, map_smul, LinearEquiv.symm_apply_apply]
  have he : 2 * α + β * β₂ - β₂ = 0 := by
    have : β * (2 * α + β * β₂ - β₂) = 0 := by linear_combination E2
    exact (mul_eq_zero.mp this).resolve_left hβ
  have hβ1 : β ^ 2 = 1 := by
    have : (β ^ 2 - 1) * (β₂ ^ 2 + 4 * α₂) = 0 := by
      linear_combination 4 * E1 - (2 * α - β₂ - β * β₂) * he
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hdisc)
  have hα1 : α * (1 + β) = 0 := by
    have : 2 * (α * (1 + β)) = 0 := by linear_combination (1 + β) * he - β₂ * hβ1
    exact (mul_eq_zero.mp this).resolve_left h2F
  -- so `u²` commutes with `a`
  have hcomm2 : ∀ z, u (u (a (u.symm (u.symm z)))) = a z := by
    intro z
    rw [hb' (u.symm z), map_add, map_smul, map_smul, LinearEquiv.apply_symm_apply, hb' z]
    linear_combination (norm := module) hα1 • z + hβ1 • a z
  have hC : Commute a (u ^ 2) := by
    refine LinearEquiv.ext fun w => ?_
    change a ((u ^ 2) w) = (u ^ 2) (a w)
    have := hcomm2 (u (u w))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at this
    rw [pow_two]
    exact this.symm
  obtain ⟨v', hv', c, hc⟩ := exists_eigenvector_of_commute_unipotent hU hu2
    (by rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]) (commute_toLinearMap_of_commute hC)
  exact hno v' hv' ⟨c, hc⟩

/-- If `y x y⁻¹ = ζ x` with `ζ ≠ 1` and `x` non-scalar (dimension two), then `x²` is a nonzero
scalar and `ζ = -1`. -/
theorem sq_eq_smul_of_conj_eq_smul (hU : finrank F U = 2) {x y : U ≃ₗ[F] U}
    (hx : ¬ ∃ c : F, ∀ w, x w = c • w) {ζ : F} (hζ : ζ ≠ 1)
    (hyx : ∀ w, y (x (y.symm w)) = ζ • x w) :
    (∃ s : F, s ≠ 0 ∧ ∀ w, x (x w) = s • w) ∧ ζ = -1 := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_apply_of_not_scalar hx
  have hv0 : v ≠ 0 := by simpa using hv.ne_zero 0
  obtain ⟨α, β, hxx⟩ := exists_apply_eq_add_smul_of_commute hU hx
    ((Commute.refl x).mul_left (Commute.refl x))
  have hxx' : ∀ w, x (x w) = α • w + β • x w := hxx
  have hxy : ∀ w, x (y.symm w) = y.symm (ζ • x w) := fun w => by
    rw [← hyx w, LinearEquiv.symm_apply_apply]
  have e1 : y (x (x (y.symm v))) = ζ • ζ • (α • v + β • x v) := by
    rw [hxy v, hxy, LinearEquiv.apply_symm_apply, map_smul, hxx']
  have e2 : y (x (x (y.symm v))) = α • v + β • ζ • x v := by
    rw [hxx', map_add, map_smul, map_smul, LinearEquiv.apply_symm_apply, hyx]
  have h0 : (ζ * ζ * α - α) • v + (ζ * ζ * β - β * ζ) • x v = 0 := by
    linear_combination (norm := module) e1.symm.trans e2
  obtain ⟨E1, E2⟩ := LinearIndependent.pair_iff.mp hv _ _ h0
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    have := hyx v
    rw [zero_smul, y.map_eq_zero_iff, x.map_eq_zero_iff, y.symm.map_eq_zero_iff] at this
    exact hv0 this
  have hβ : β = 0 := by
    have : β * ζ * (ζ - 1) = 0 := by linear_combination E2
    rcases mul_eq_zero.mp this with h | h
    · exact (mul_eq_zero.mp h).resolve_right hζ0
    · exact absurd (sub_eq_zero.mp h) hζ
  have hα : α ≠ 0 := by
    rintro rfl
    have := hxx' v
    rw [hβ, zero_smul, zero_smul, add_zero, x.map_eq_zero_iff, x.map_eq_zero_iff] at this
    exact hv0 this
  refine ⟨⟨α, hα, fun w => by rw [hxx', hβ, zero_smul, add_zero]⟩, ?_⟩
  have : α * ((ζ - 1) * (ζ + 1)) = 0 := by linear_combination E1
  rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hα) with h | h
  · exact absurd (sub_eq_zero.mp h) hζ
  · exact eq_neg_of_add_eq_zero_left h

/-- If `x²` is a nonzero scalar and `m x m⁻¹ = ε x`, then `ε = ±1`. -/
theorem conj_eq_one_or_neg_one [Nontrivial U] {x m : U ≃ₗ[F] U} {s : F} (hs : s ≠ 0)
    (hxx : ∀ w, x (x w) = s • w) {ε : F} (hmx : ∀ w, m (x (m.symm w)) = ε • x w) :
    ε = 1 ∨ ε = -1 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : U)
  have hxm : ∀ z, x (m.symm z) = m.symm (ε • x z) := fun z => by
    rw [← hmx z, LinearEquiv.symm_apply_apply]
  have e1 : m (x (x (m.symm w))) = s • w := by
    rw [hxx, map_smul, LinearEquiv.apply_symm_apply]
  have e2 : m (x (x (m.symm w))) = ε • ε • (s • w) := by
    rw [hxm w, hxm, LinearEquiv.apply_symm_apply, map_smul, hxx]
  have h0 : ((ε * ε - 1) * s) • w = 0 := by
    linear_combination (norm := module) e2.symm.trans e1
  have := (mul_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw)).resolve_right hs
  exact mul_self_eq_one_iff.mp (sub_eq_zero.mp this)

/-- If `y x y⁻¹ = -x` with `x` non-scalar (dimension two, `2 ≠ 0`), an automorphism commuting
with `x` and `y` is a scalar. -/
theorem exists_scalar_of_commute_of_anticommute (hU : finrank F U = 2) (h2F : (2 : F) ≠ 0)
    {x y n : U ≃ₗ[F] U} (hx : ¬ ∃ c : F, ∀ w, x w = c • w)
    (hyx : ∀ w, y (x (y.symm w)) = -x w) (hnx : Commute n x)
    (hny : ∀ w, n (y w) = y (n w)) : ∃ c : F, ∀ w, n w = c • w := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_apply_of_not_scalar hx
  obtain ⟨α, β, hn⟩ := exists_apply_eq_add_smul_of_commute hU hx hnx
  have e1 : n v = α • v - β • x v := by
    have := hny (y.symm v)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [this, hn, map_add, map_smul, map_smul, LinearEquiv.apply_symm_apply, hyx, smul_neg,
      sub_eq_add_neg]
  have h0 : (0 : F) • v + (2 * β) • x v = 0 := by
    linear_combination (norm := module) (hn v).symm.trans e1
  have hβ : β = 0 := (mul_eq_zero.mp (LinearIndependent.pair_iff.mp hv _ _ h0).2).resolve_left h2F
  exact ⟨α, fun w => by rw [hn, hβ, zero_smul, add_zero]⟩

/-- **A unipotent element normalizing `⟨x⟩` is trivial**: if `x` is non-scalar with `x²` a
nonzero scalar, `v x v⁻¹ = c x` and `v ^ p = 1` (`p` the characteristic, odd), then `v = 1`. -/
theorem eq_one_of_conj_eq_smul [Fact (ringChar F).Prime] (hU : finrank F U = 2)
    (hp2 : ringChar F ≠ 2) {x v : U ≃ₗ[F] U} (hx : ¬ ∃ c : F, ∀ w, x w = c • w) {s : F}
    (hs : s ≠ 0) (hxx : ∀ w, x (x w) = s • w) {c : F} (hvx : ∀ w, v (x (v.symm w)) = c • x w)
    (hv : v ^ ringChar F = 1) : v = 1 := by
  set p := ringChar F with hp_def
  have hpp : p.Prime := Fact.out
  have : CharP F p := ringChar.charP F
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_linearIndependent_apply_of_not_scalar hx
  have hxv₀ : x v₀ ≠ 0 := by simpa using hv₀.ne_zero 1
  have hvx' : ∀ w, v (x w) = c • x (v w) := fun w => by
    have := hvx (v w)
    rwa [LinearEquiv.symm_apply_apply] at this
  have hpow : ∀ n : ℕ, ∀ w, (v ^ n) (x w) = c ^ n • x ((v ^ n) w) := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, map_smul, hvx', smul_smul,
        pow_succ]
  have hcp : c ^ p = 1 := by
    have h1 := hpow p v₀
    rw [hv, one_apply_eq_self, one_apply_eq_self] at h1
    have h2 : (c ^ p - 1) • x v₀ = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hxv₀)
  have hc1 : c = 1 := by
    have h0 : (c - 1) ^ p = 0 := by rw [sub_pow_char, hcp, one_pow, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff hpp.ne_zero |>.mp h0)
  have hcomm : Commute v x := by
    refine LinearEquiv.ext fun w => ?_
    change v (x w) = x (v w)
    rw [hvx', hc1, one_smul]
  obtain ⟨α, β, hvαβ⟩ := exists_apply_eq_add_smul_of_commute hU hx hcomm
  -- in `End U`: `v = α + β x`, `x² = s`, `v ^ p = 1`
  have hinjA : Function.Injective (algebraMap F (Module.End F U)) := by
    intro a b hab
    obtain ⟨w, hw⟩ := exists_ne (0 : U)
    have := LinearMap.congr_fun hab w
    simp only [Module.algebraMap_end_apply] at this
    exact smul_left_injective F hw this
  have : CharP (Module.End F U) p := charP_of_injective_algebraMap hinjA p
  set X : Module.End F U := (x : Module.End F U)
  have hV : (v : Module.End F U) = α • 1 + β • X :=
    LinearMap.ext fun w => by simpa [X] using hvαβ w
  have hX2 : X ^ 2 = s • 1 := LinearMap.ext fun w => by
    simp only [X, pow_two, mul_apply_eq_comp, LinearEquiv.coe_coe, LinearMap.smul_apply,
      one_apply_eq_self, hxx]
  have hVp : (v : Module.End F U) ^ p = 1 := by
    have := congrArg (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := F) (M := U)) hv
    rwa [map_pow, map_one] at this
  obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
  have hXp : X ^ p = s ^ k • X := by
    rw [hk, pow_succ, pow_mul, hX2, smul_pow, one_pow, smul_mul_assoc, one_mul]
  have hcomm' : Commute (α • (1 : Module.End F U)) (β • X) :=
    ((Commute.one_left X).smul_right β).smul_left α
  rw [hV, add_pow_char_of_commute (p := p) (h := hcomm'), smul_pow, smul_pow, one_pow, hXp,
    smul_smul] at hVp
  have h0 : (α ^ p - 1) • v₀ + (β ^ p * s ^ k) • x v₀ = 0 := by
    have := LinearMap.congr_fun hVp v₀
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, X,
      LinearEquiv.coe_coe] at this
    linear_combination (norm := module) this
  have hβ : β = 0 := by
    have := (LinearIndependent.pair_iff.mp hv₀ _ _ h0).2
    exact pow_eq_zero_iff hpp.ne_zero |>.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hs))
  exact eq_one_of_isScalar_of_pow_ringChar_eq_one
    ⟨α, fun w => by rw [hvαβ, hβ, zero_smul, add_zero]⟩ hv

/-- Conjugation by `m` is determined pointwise by a scalar commutator. -/
theorem conj_apply_eq_smul_of_commutator_mem {m z : U ≃ₗ[F] U}
    (h : m * z * m⁻¹ * z⁻¹ ∈ scalarSubgroup F U) :
    ∃ ε : F, ∀ w, m (z (m.symm w)) = ε • z w := by
  obtain ⟨ε, hε⟩ := h
  refine ⟨ε, fun w => ?_⟩
  have := hε (z w)
  simpa only [mul_apply_eq_comp, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply] using this

/-- **The nonabelian case.** Let `S` be a set of automorphisms of a plane, closed under
conjugation by `u` (of order `p ≥ 5`, the characteristic), with all commutators scalar. Then any
two elements of `S` commute. -/
theorem false_of_not_commute [Fact (ringChar F).Prime] (hU : finrank F U = 2)
    (hp5 : 5 ≤ ringChar F) {S : Set (U ≃ₗ[F] U)} {u : U ≃ₗ[F] U}
    (hSu : ∀ m ∈ S, u * m * u⁻¹ ∈ S)
    (hS : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ * m₂ * m₁⁻¹ * m₂⁻¹ ∈ scalarSubgroup F U)
    {x y : U ≃ₗ[F] U} (hx : x ∈ S) (hy : y ∈ S) (hxy : ¬ Commute x y)
    (hu : orderOf u = ringChar F) : False := by
  classical
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_five_le_ringChar hp5
  have hconj : ∀ m ∈ S, ∀ z ∈ S, ∃ ε : F, ∀ w, m (z (m.symm w)) = ε • z w :=
    fun m hm z hz => conj_apply_eq_smul_of_commutator_mem (hS m hm z hz)
  -- `y x y⁻¹ = ζ x` and `x y x⁻¹ = ζ' y` with `ζ, ζ' ≠ 1`
  have hne1 : ∀ a b : U ≃ₗ[F] U, ¬ Commute a b → ∀ ζ : F,
      (∀ w, b (a (b.symm w)) = ζ • a w) → ζ ≠ 1 := by
    rintro a b hab ζ hζ rfl
    refine hab (LinearEquiv.ext fun w => ?_)
    have := hζ (b w)
    rw [LinearEquiv.symm_apply_apply, one_smul] at this
    exact this.symm
  have hns : ∀ a b : U ≃ₗ[F] U, ¬ Commute a b → ¬ ∃ c : F, ∀ w, a w = c • w := by
    rintro a b hab ⟨c, hc⟩
    refine hab (LinearEquiv.ext fun w => ?_)
    change a (b w) = b (a w)
    rw [hc, hc, map_smul]
  obtain ⟨ζ, hζ⟩ := hconj y hy x hx
  obtain ⟨⟨s, hs, hxx⟩, hζm⟩ :=
    sq_eq_smul_of_conj_eq_smul hU (hns x y hxy) (hne1 x y hxy ζ hζ) hζ
  have hxy' : ¬ Commute y x := fun h => hxy h.symm
  obtain ⟨ζ', hζ'⟩ := hconj x hx y hy
  obtain ⟨⟨s', hs', hyy⟩, -⟩ :=
    sq_eq_smul_of_conj_eq_smul hU (hns y x hxy') (hne1 y x hxy' ζ' hζ') hζ'
  subst hζm
  have hyx : ∀ w, y (x (y.symm w)) = -x w := fun w => by rw [hζ, neg_one_smul]
  -- elements of `S` conjugate `x` to `±x` and `y` to `±y`
  have hsign : ∀ m ∈ S, ∀ z ∈ S, (∃ t : F, t ≠ 0 ∧ ∀ w, z (z w) = t • w) →
      (∀ w, m (z (m.symm w)) = z w) ∨ ∀ w, m (z (m.symm w)) = -z w := by
    rintro m hm z hz ⟨t, ht, hzz⟩
    obtain ⟨ε, hε⟩ := hconj m hm z hz
    rcases conj_eq_one_or_neg_one ht hzz hε with rfl | rfl
    · exact Or.inl fun w => by rw [hε, one_smul]
    · exact Or.inr fun w => by rw [hε, neg_one_smul]
  -- commuting with `x` and `y` forces a scalar
  have hscal : ∀ n : U ≃ₗ[F] U, (∀ w, n (x w) = x (n w)) → (∀ w, n (y w) = y (n w)) →
      ∃ c : F, ∀ w, n w = c • w := fun n h1 h2 =>
    exists_scalar_of_commute_of_anticommute hU h2F (hns x y hxy) hyx
      (LinearEquiv.ext fun w => h1 w) h2
  -- the conjugates `e k = u^k x u^{-k}`
  set e : ℕ → U ≃ₗ[F] U := fun k => u ^ k * x * (u ^ k)⁻¹ with he_def
  have he_apply : ∀ k w, e k w = (u ^ k) (x ((u ^ k).symm w)) := fun k w => rfl
  have heS : ∀ k, e k ∈ S := by
    intro k
    induction k with
    | zero => simpa [e] using hx
    | succ k ih =>
      have := hSu _ ih
      convert this using 1
      simp only [e, pow_succ']
      group
  have hee : ∀ k w, e k (e k w) = s • w := fun k w => by
    rw [he_apply, he_apply, LinearEquiv.symm_apply_apply, hxx, map_smul,
      LinearEquiv.apply_symm_apply]
  have hens : ∀ k, ¬ ∃ c : F, ∀ w, e k w = c • w := by
    rintro k ⟨c, hc⟩
    refine hns x y hxy ⟨c, fun w => ?_⟩
    have := hc ((u ^ k) w)
    rw [he_apply, LinearEquiv.symm_apply_apply, ← map_smul] at this
    exact (u ^ k).injective this
  let P1 : ℕ → Prop := fun k => ∀ w, e k (x ((e k).symm w)) = x w
  let P2 : ℕ → Prop := fun k => ∀ w, e k (y ((e k).symm w)) = y w
  have hcomm_of : ∀ k (z : U ≃ₗ[F] U), (∀ w, e k (z ((e k).symm w)) = z w) →
      ∀ w, e k (z w) = z (e k w) := fun k z h w => by
    have := h (e k w)
    rwa [LinearEquiv.symm_apply_apply] at this
  have hnot : ∀ k, ¬ (P1 k ∧ P2 k) := by
    rintro k ⟨h1, h2⟩
    exact hens k (hscal (e k) (hcomm_of k x h1) (hcomm_of k y h2))
  -- two conjugates with the same sign pair
  have key : ∀ i j : ℕ, i < j → j < ringChar F → (P1 i ↔ P1 j) → (P2 i ↔ P2 j) → False := by
    intro i j hij hjp h1 h2
    have hsame : ∀ z ∈ S, (∃ t : F, t ≠ 0 ∧ ∀ w, z (z w) = t • w) →
        ((∀ w, e i (z ((e i).symm w)) = z w) ↔ ∀ w, e j (z ((e j).symm w)) = z w) →
        ∀ w, e i (z ((e i).symm w)) = e j (z ((e j).symm w)) := by
      intro z hz hzz hiff w
      by_cases hzi : ∀ w, e i (z ((e i).symm w)) = z w
      · rw [hzi, hiff.mp hzi]
      · have hzj : ¬ ∀ w, e j (z ((e j).symm w)) = z w := fun h => hzi (hiff.mpr h)
        rw [(hsign _ (heS i) z hz hzz).resolve_left hzi,
          (hsign _ (heS j) z hz hzz).resolve_left hzj]
    have hsx := hsame x hx ⟨s, hs, hxx⟩ h1
    have hsy := hsame y hy ⟨s', hs', hyy⟩ h2
    -- `n = (e j)⁻¹ e i` commutes with `x` and `y`
    have hn : ∀ z : U ≃ₗ[F] U, (∀ w, e i (z ((e i).symm w)) = e j (z ((e j).symm w))) →
        ∀ w, (e j).symm (e i (z w)) = z ((e j).symm (e i w)) := by
      intro z hz w
      have := hz (e i w)
      rw [LinearEquiv.symm_apply_apply] at this
      rw [this, LinearEquiv.symm_apply_apply]
    obtain ⟨ν, hν⟩ := hscal ((e j).symm * e i) (hn x hsx) (hn y hsy)
    have hij' : ∀ w, e i w = ν • e j w := fun w => by
      have := hν w
      change (e j).symm (e i w) = ν • w at this
      rw [← map_smul, ← this, LinearEquiv.apply_symm_apply]
    have hν0 : ν ≠ 0 := by
      rintro rfl
      obtain ⟨w, hw⟩ := exists_ne (0 : U)
      have := hij' w
      rw [zero_smul, (e i).map_eq_zero_iff] at this
      exact hw this
    -- `v = u^(j - i)` multiplies `e i` by `ν⁻¹`
    obtain ⟨d, rfl⟩ : ∃ d, j = d + i := ⟨j - i, by omega⟩
    have hd0 : d ≠ 0 := by omega
    have hej : e (d + i) = u ^ d * e i * (u ^ d)⁻¹ := by
      simp only [e, pow_add]
      group
    have hvx : ∀ w, (u ^ d) (e i ((u ^ d).symm w)) = ν⁻¹ • e i w := fun w => by
      have h := congrArg (fun f : U ≃ₗ[F] U => f w) hej
      simp only [mul_apply_eq_comp, LinearEquiv.coe_inv] at h
      rw [← h, hij', smul_smul, inv_mul_cancel₀ hν0, one_smul]
    have hv1 : u ^ d = 1 :=
      eq_one_of_conj_eq_smul hU (by omega) (hens i) hs (hee i) hvx
        (by rw [← pow_mul, mul_comm, pow_mul, ← hu, pow_orderOf_eq_one, one_pow])
    exact pow_ne_one_of_lt_orderOf hd0 (by omega) hv1
  -- pigeonhole on the three possible sign pairs of `e 0, …, e 3`
  let f : Fin 4 → {b : Bool × Bool // b ≠ (true, true)} := fun k =>
    ⟨(decide (P1 k), decide (P2 k)), fun h => hnot k
      ⟨of_decide_eq_true (congrArg Prod.fst h), of_decide_eq_true (congrArg Prod.snd h)⟩⟩
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
  have hf' := congrArg Subtype.val hf
  simp only [f, Prod.mk.injEq, decide_eq_decide] at hf'
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h (by omega) hf'.1 hf'.2
  · exact key j i h (by omega) hf'.1.symm hf'.2.symm

/-- **[HM16, Theorem 3.1(1)], primitive case, for solvable groups** (review §A.1): a solvable
`K ≤ GL(U)`, `dim U = 2`, over a finite field of characteristic `p ≥ 5`, fixing no line and no
pair of independent lines, has order prime to `p`. -/
theorem not_dvd_card_of_finrank_two [Finite F] {K : Subgroup (U ≃ₗ[F] U)}
    (hU : finrank F U = 2) (hp : 5 ≤ ringChar F) (hK : Group.IsSolvable K)
    (h1 : ∀ x : U, x ≠ 0 → ¬ ∀ g ∈ K, ∃ c : F, g x = c • x)
    (h2 : ∀ a b : U, LinearIndependent F ![a, b] → ¬ FixesLinePair K a b) :
    ¬ ringChar F ∣ Nat.card K := by
  classical
  intro hdvd
  have : FiniteDimensional F U := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  have hprime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hprime⟩
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_five_le_ringChar hp
  obtain ⟨g₀, hg₀⟩ := exists_prime_orderOf_dvd_card' (ringChar F) hdvd
  have hu : orderOf (g₀ : U ≃ₗ[F] U) = ringChar F := by rw [Subgroup.orderOf_coe, hg₀]
  have huK : (g₀ : U ≃ₗ[F] U) ∈ K := g₀.2
  -- the last non-scalar term `D` of the derived series
  let P : ℕ → Prop := fun n =>
    ∀ m ∈ Subgroup.derivedSeries K n, ((m : K) : U ≃ₗ[F] U) ∈ scalarSubgroup F U
  have hPex : ∃ n, P n := by
    obtain ⟨n₀, hn₀⟩ := hK.solvable
    refine ⟨n₀, fun m hm => ?_⟩
    rw [hn₀, Subgroup.mem_bot] at hm
    rw [hm]
    exact (scalarSubgroup F U).one_mem
  have hN0 : Nat.find hPex ≠ 0 := by
    intro h0
    have hP0 : P 0 := h0 ▸ Nat.find_spec hPex
    obtain ⟨x, hx⟩ := exists_ne (0 : U)
    refine h1 x hx fun g hg => ?_
    obtain ⟨c, hc⟩ := hP0 ⟨g, hg⟩ (by rw [Subgroup.derivedSeries_zero]; trivial)
    exact ⟨c, hc x⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have hPj1 : P (j + 1) := by
    have := Nat.find_spec hPex
    rwa [hj] at this
  have hPj : ¬ P j := Nat.find_min hPex (by omega)
  let S : Set (U ≃ₗ[F] U) :=
    {m | ∃ m' ∈ Subgroup.derivedSeries K j, ((m' : K) : U ≃ₗ[F] U) = m}
  have hSK : ∀ g ∈ K, ∀ m ∈ S, g * m * g⁻¹ ∈ S := by
    rintro g hg _ ⟨m', hm', rfl⟩
    exact ⟨⟨g, hg⟩ * m' * ⟨g, hg⟩⁻¹,
      (Subgroup.derivedSeries_normal K j).conj_mem m' hm' ⟨g, hg⟩, rfl⟩
  have hSc : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ * m₂ * m₁⁻¹ * m₂⁻¹ ∈ scalarSubgroup F U := by
    rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩
    have hc := Subgroup.commutator_mem_commutator hm₁ hm₂
    rw [← Subgroup.derivedSeries_succ] at hc
    have := hPj1 _ hc
    simpa only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv] using this
  obtain ⟨a, haS, ha⟩ : ∃ a ∈ S, a ∉ scalarSubgroup F U := by
    simp only [P, not_forall] at hPj
    obtain ⟨m, hm, hns⟩ := hPj
    exact ⟨m, ⟨m, hm, rfl⟩, hns⟩
  by_cases hab : ∀ m₁ ∈ S, ∀ m₂ ∈ S, Commute m₁ m₂
  · -- `D` abelian
    have hcK : ∀ g ∈ K, Commute (g * a * g⁻¹) a := fun g hg => hab _ (hSK g hg a haS) a haS
    by_cases heig : ∃ v : U, v ≠ 0 ∧ ∃ c : F, a v = c • v
    · obtain ⟨v, hv, c, hc⟩ := heig
      exact false_of_eigenvector_of_commute_conj hU ha hcK h1 h2 hv hc
    · push Not at heig
      refine false_of_noEigenvector hU h2F ha (fun v hv ⟨c, hc⟩ => heig v hv c hc)
        (hcK _ huK) (by rw [← hu, pow_orderOf_eq_one]) ?_
      exact pow_ne_one_of_lt_orderOf two_ne_zero (by omega)
  · -- `D` nonabelian
    push Not at hab
    obtain ⟨x, hx, y, hy, hxy⟩ := hab
    exact false_of_not_commute hU hp (hSK _ huK) hSc hx hy hxy hu

/-- **[HM16, Theorem 3.1(1)(a)] for solvable groups in characteristic `≥ 5`**: a solvable
`K ≤ GL(U)`, `dim U = 2`, has a basis `x, y` such that every element of `K` fixing the line `⟨x⟩`
fixes the line `⟨y⟩`. -/
theorem hasGoodBasis_of_isSolvable [Finite F] {K : Subgroup (U ≃ₗ[F] U)}
    (hU : finrank F U = 2) (hp : 5 ≤ ringChar F) (hK : Group.IsSolvable K) : HasGoodBasis K :=
  hasGoodBasis_of_finrank_two hU fun h1 h2 => not_dvd_card_of_finrank_two hU hp hK h1 h2

end GL2Primitive

section SpecialBaseChar5

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {G : Subgroup (V ≃ₗ[F] V)}

/-- **[HM16, Corollary 3.2(1)] for solvable groups in characteristic `≥ 5`**: a solvable group
with a base of size two has a special base. -/
theorem exists_isSpecialBase_of_isSolvable [Nontrivial V] (hp : 5 ≤ ringChar F)
    (hG : Group.IsSolvable G) {v : Fin 2 → V} (hb : IsBaseLin G v) :
    ∃ x y : V, IsSpecialBase G x y :=
  exists_isSpecialBase (fun _ hW _ hK => hasGoodBasis_of_isSolvable hW hp hK) hG hb

/-- **[HM16, Corollaries 3.2(1) and 3.3] for solvable groups in characteristic `≥ 5`**: a
solvable group containing the scalars with a base of size two has a strong base of size two. -/
theorem exists_isStrongBaseLin_of_isBaseLin (hp : 5 ≤ ringChar F) (hG : Group.IsSolvable G)
    (hZ : scalarSubgroup F V ≤ G) {v : Fin 2 → V} (hb : IsBaseLin G v) :
    ∃ w : Fin 2 → V, IsStrongBaseLin G w := by
  by_cases hV : Nontrivial V
  · obtain ⟨x, y, hxy⟩ := exists_isSpecialBase_of_isSolvable hp hG hb
    exact ⟨_, hxy.isStrongBaseLin hZ⟩
  · rw [not_nontrivial_iff_subsingleton] at hV
    refine ⟨0, fun g _ _ => ⟨1, fun x => ?_⟩⟩
    exact Subsingleton.elim _ _

end SpecialBaseChar5

end ShortestVectorLIP.HM16
