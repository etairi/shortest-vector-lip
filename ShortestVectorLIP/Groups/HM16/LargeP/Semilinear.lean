import ShortestVectorLIP.Groups.HM16.LargeP.GL2Primitive

/-!
# [HM16, Theorem 6.1] for `q ≥ 5`: semilinear groups (M5, WS5)

Let `T ⊆ End_𝔽(V)` be a subalgebra that is a field (`IsField T`), and let `G ≤ GL_𝔽(V)` normalize
`T`, so that each `g ∈ G` induces the automorphism `σ_g : t ↦ g t g⁻¹` of `T`. Let `u₁ ≠ 0, u₂` be
a base, with the special property of [HM16, Corollary 3.2(1)(a)] over `T`, for the subgroup `H`
of `T`-linear elements of `G` (hypotheses `hbase`, `hspec`). Then for some `γ ∈ T` the vectors
`u₁, u₂ + γ u₁` form a base of `G` (`exists_isBaseLin_of_semilinear`).

## Proof (review `docs/notes/M5-WS5-review.md`, §A.5)

* `M = {g ∈ G | g u₁ = u₁, g u₂ ∈ u₂ + T u₁}` is a subgroup, and `M ∩ H = 1` (the special
  property; for `p ≠ 2`, [HM16]'s "`≤ 2`" is "`= 1`"). So `g ↦ σ_g` is injective on `M` and
  `|M| ≤ |Gal(T/𝔽)| ≤ [T : 𝔽] = f` (`AlgEquiv.card_le`).
* For `1 ≠ g ∈ M`, `K_g = {α ∈ T | g (u₂ + α u₁) = u₂ + α u₁}` is empty or a coset of the fixed
  field `E_g` of `σ_g ≠ 1`, and `|E_g|² ≤ |T|` (`(a, b) ↦ a + b θ` is injective on `E_g²` for
  `θ ∉ E_g`).
* Every `α` such that some `g ≠ 1` of `G` fixes `u₁` and `u₂ + α u₁` lies in some `K_g`,
  `1 ≠ g ∈ M`; there are fewer than `(f - 1) |T|^{1/2} < |T|` such `α`, as `(f - 1)² < 2^f`.

This replaces [HM16]'s count `Σ_{d ∣ f, d < f} q^d` (which needs the Galois correspondence) by
the union bound over `M`; the conclusion is the same.
-/

namespace ShortestVectorLIP.HM16

open Module

section Semilinear

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem coe_mul_coe_inv_eq_one (g : V ≃ₗ[F] V) :
    (g : Module.End F V) * ((g⁻¹ : V ≃ₗ[F] V) : Module.End F V) = 1 := by
  rw [← LinearEquiv.coe_toLinearMap_mul, mul_inv_cancel]
  rfl

theorem coe_inv_mul_coe_eq_one (g : V ≃ₗ[F] V) :
    ((g⁻¹ : V ≃ₗ[F] V) : Module.End F V) * (g : Module.End F V) = 1 := by
  rw [← LinearEquiv.coe_toLinearMap_mul, inv_mul_cancel]
  rfl

/-- A nonzero element of a subalgebra of `End V` that is a field is injective. -/
theorem eq_zero_of_isField_of_apply_eq_zero {T : Subalgebra F (Module.End F V)} (hT : IsField T)
    {t : T} (ht : t ≠ 0) {v : V} (hv : (t : Module.End F V) v = 0) : v = 0 := by
  obtain ⟨s, hs⟩ := hT.mul_inv_cancel ht
  have h1 : ((s * t : T) : Module.End F V) v = v := by rw [hT.mul_comm s t, hs]; rfl
  rw [Subalgebra.coe_mul, mul_apply_eq_comp, hv, map_zero] at h1
  exact h1.symm

/-- `m * m < 2 ^ (m + 1)`. -/
theorem mul_self_lt_two_pow_succ (m : ℕ) : m * m < 2 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h := Nat.lt_two_pow_self (n := m)
    rw [show 2 ^ (m + 1) = 2 ^ m * 2 by ring] at ih
    rw [show 2 ^ (m + 1 + 1) = 2 ^ m * 4 by ring]
    nlinarith

/-- Conjugation `t ↦ g t g⁻¹` on `End V`. -/
def conjEnd (g : V ≃ₗ[F] V) (t : Module.End F V) : Module.End F V :=
  (g : Module.End F V) * t * ((g⁻¹ : V ≃ₗ[F] V) : Module.End F V)

theorem conjEnd_apply (g : V ≃ₗ[F] V) (t : Module.End F V) (w : V) :
    conjEnd g t w = g (t (g.symm w)) := by
  simp only [conjEnd, mul_apply_eq_comp, LinearEquiv.coe_coe, LinearEquiv.coe_inv]

theorem conjEnd_apply_apply (g : V ≃ₗ[F] V) (t : Module.End F V) (v : V) :
    conjEnd g t (g v) = g (t v) := by
  rw [conjEnd_apply, LinearEquiv.symm_apply_apply]

theorem conjEnd_mul (g : V ≃ₗ[F] V) (s t : Module.End F V) :
    conjEnd g (s * t) = conjEnd g s * conjEnd g t :=
  LinearMap.ext fun w => by
    simp only [conjEnd_apply, mul_apply_eq_comp, LinearEquiv.symm_apply_apply]

theorem conjEnd_add (g : V ≃ₗ[F] V) (s t : Module.End F V) :
    conjEnd g (s + t) = conjEnd g s + conjEnd g t :=
  LinearMap.ext fun w => by simp only [conjEnd_apply, LinearMap.add_apply, map_add]

theorem conjEnd_smul_one (g : V ≃ₗ[F] V) (c : F) :
    conjEnd g (c • 1) = c • 1 :=
  LinearMap.ext fun w => by
    simp only [conjEnd_apply, LinearMap.smul_apply, one_apply_eq_self, map_smul,
      LinearEquiv.apply_symm_apply]

theorem conjEnd_injective (g : V ≃ₗ[F] V) : Function.Injective (conjEnd g) := by
  intro s t h
  refine LinearMap.ext fun w => g.injective ?_
  have := LinearMap.congr_fun h (g w)
  rwa [conjEnd_apply_apply, conjEnd_apply_apply] at this

/-- `g t g⁻¹ = t` iff `g` and `t` commute. -/
theorem conjEnd_eq_self_iff (g : V ≃ₗ[F] V) (t : Module.End F V) :
    conjEnd g t = t ↔ (g : Module.End F V) * t = t * g := by
  constructor
  · intro h
    refine LinearMap.ext fun w => ?_
    have := LinearMap.congr_fun h (g w)
    rw [conjEnd_apply_apply] at this
    simpa only [mul_apply_eq_comp, LinearEquiv.coe_coe] using this
  · intro h
    refine LinearMap.ext fun w => ?_
    have := LinearMap.congr_fun h (g.symm w)
    simp only [mul_apply_eq_comp, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    rw [conjEnd_apply, this]

/-- **[HM16, Theorem 6.1] for `p ≠ 2`, abstract form** (review §A.5): a group normalizing a field
`T ⊆ End V`, whose `T`-linear elements have the special base `u₁, u₂` over `T`, has the base
`u₁, u₂ + γ u₁` for some `γ ∈ T`. -/
theorem exists_isBaseLin_of_semilinear [Finite F] [FiniteDimensional F V]
    {G : Subgroup (V ≃ₗ[F] V)} (T : Subalgebra F (Module.End F V)) (hT : IsField T)
    (hGT : ∀ g ∈ G, ∀ t ∈ T, conjEnd g t ∈ T) {u₁ u₂ : V} (hu₁ : u₁ ≠ 0)
    (hbase : ∀ h ∈ G, (∀ t ∈ T, (h : Module.End F V) * t = t * h) → h u₁ = u₁ → h u₂ = u₂ →
      h = 1)
    (hspec : ∀ h ∈ G, (∀ t ∈ T, (h : Module.End F V) * t = t * h) → h u₁ = u₁ →
      ∀ δ ∈ T, h u₂ = u₂ + δ u₁ → ∃ t ∈ T, h u₂ = t u₂) :
    ∃ γ ∈ T, IsBaseLin G ![u₁, u₂ + γ u₁] := by
  classical
  let _ : Field T := hT.toField
  have : Fintype F := Fintype.ofFinite F
  have : Finite T := Module.finite_of_finite F
  have : Fintype T := Fintype.ofFinite T
  -- `T` acts freely on `u₁`
  have hfree : ∀ s t : T, (s : Module.End F V) u₁ = (t : Module.End F V) u₁ → s = t := by
    intro s t h
    by_contra hne
    refine hu₁ (eq_zero_of_isField_of_apply_eq_zero hT (sub_ne_zero.mpr hne) ?_)
    rw [Subalgebra.coe_sub, LinearMap.sub_apply, h, sub_self]
  -- conjugation `σ_g` on `T`
  let σT : ∀ g ∈ G, T → T := fun g hg t => ⟨conjEnd g t, hGT g hg t t.2⟩
  have hσT_coe : ∀ g (hg : g ∈ G) (t : T), ((σT g hg t : T) : Module.End F V) = conjEnd g t :=
    fun _ _ _ => rfl
  -- the group `M`
  let M : Subgroup (V ≃ₗ[F] V) :=
    { carrier := {g | g ∈ G ∧ g u₁ = u₁ ∧ ∃ δ : T, g u₂ = u₂ + (δ : Module.End F V) u₁}
      mul_mem' := by
        rintro g h ⟨hg, hg1, δg, hg2⟩ ⟨hh, hh1, δh, hh2⟩
        refine ⟨G.mul_mem hg hh, ?_, δg + σT g hg δh, ?_⟩
        · change g (h u₁) = u₁
          rw [hh1, hg1]
        · change g (h u₂) = _
          calc g (h u₂) = g u₂ + conjEnd g δh (g u₁) := by
                rw [hh2, map_add, conjEnd_apply_apply]
            _ = _ := by
                rw [hg2, hg1, Subalgebra.coe_add, LinearMap.add_apply, hσT_coe g hg δh,
                  add_assoc]
      one_mem' := ⟨G.one_mem, rfl, 0, by simp⟩
      inv_mem' := by
        rintro g ⟨hg, hg1, δ, hg2⟩
        have hgi1 : g⁻¹ u₁ = u₁ := by
          rw [LinearEquiv.coe_inv, ← hg1, LinearEquiv.symm_apply_apply, hg1]
        refine ⟨G.inv_mem hg, hgi1, -σT g⁻¹ (G.inv_mem hg) δ, ?_⟩
        have h1 := congrArg (g⁻¹ : V ≃ₗ[F] V) hg2
        rw [map_add, ← conjEnd_apply_apply g⁻¹, hgi1] at h1
        have h2 : (g⁻¹ : V ≃ₗ[F] V) (g u₂) = u₂ := by
          rw [LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply]
        rw [h2] at h1
        rw [Subalgebra.coe_neg, LinearMap.neg_apply, hσT_coe g⁻¹ (G.inv_mem hg) δ]
        linear_combination (norm := module) -h1 }
  -- `M ∩ H = 1`
  have hMH : ∀ k ∈ M, (∀ t ∈ T, (k : Module.End F V) * t = t * k) → k = 1 := by
    rintro k ⟨hk, hk1, δ, hk2⟩ hkT
    obtain ⟨t, ht, hkt⟩ := hspec k hk hkT hk1 δ δ.2 hk2
    set t' : T := ⟨t, ht⟩
    have e1 : t u₂ = u₂ + (δ : Module.End F V) u₁ := hkt.symm.trans hk2
    have hcomm : ∀ s ∈ T, ∀ v, k ((s : Module.End F V) v) = s (k v) := fun s hs v => by
      have := LinearMap.congr_fun (hkT s hs) v
      simpa only [mul_apply_eq_comp, LinearEquiv.coe_coe] using this
    have e2 : t (t u₂) = t u₂ + (δ : Module.End F V) u₁ := by
      have := congrArg k e1
      rwa [hcomm t ht, hkt, map_add, hcomm δ δ.2, hk1, hkt] at this
    have e2' : t (t u₂) = t u₂ + t ((δ : Module.End F V) u₁) := by
      conv_lhs => rw [e1]
      exact map_add t _ _
    have e3 : ((t' * δ : T) : Module.End F V) u₁ = (δ : Module.End F V) u₁ := by
      rw [Subalgebra.coe_mul, mul_apply_eq_comp]
      change t ((δ : Module.End F V) u₁) = _
      linear_combination (norm := module) e2 - e2'
    have hδ : δ = 0 := by
      have h0 : (t' - 1) * δ = 0 := by rw [sub_mul, one_mul, hfree _ _ e3, sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · have ht1 : t' = 1 := sub_eq_zero.mp h
        have : t = 1 := congrArg Subtype.val ht1
        rw [this, one_apply_eq_self] at e1
        refine hfree δ 0 ?_
        rw [Subalgebra.coe_zero, LinearMap.zero_apply]
        linear_combination (norm := module) -e1
      · exact h
    refine hbase k hk hkT hk1 ?_
    rw [hk2, hδ, Subalgebra.coe_zero, LinearMap.zero_apply, add_zero]
  -- `σ` is injective on `M`
  have hσinj : ∀ g ∈ M, ∀ h ∈ M, (∀ t ∈ T, conjEnd g t = conjEnd h t) → g = h := by
    intro g hg h hh hgh
    have hk := hMH (h⁻¹ * g) (M.mul_mem (M.inv_mem hh) hg) fun t ht => by
      refine LinearMap.ext fun w => ?_
      have e := LinearMap.congr_fun (hgh t ht) (g w)
      rw [conjEnd_apply_apply, conjEnd_apply] at e
      simp only [mul_apply_eq_comp, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap_mul,
        LinearEquiv.coe_inv]
      change h.symm (g (t w)) = t (h.symm (g w))
      rw [e, LinearEquiv.symm_apply_apply]
    rw [inv_mul_eq_one] at hk
    exact hk.symm
  -- `|M| ≤ [T : 𝔽]`
  have hcardM : Nat.card M ≤ finrank F T := by
    have hAlg : ∀ g ∈ G, ∃ e : T ≃ₐ[F] T, ∀ t : T, (e t : Module.End F V) = conjEnd g t := by
      intro g hg
      let φ : T →ₐ[F] T :=
        { toFun := σT g hg
          map_one' := Subtype.ext (by
            rw [hσT_coe g hg, Subalgebra.coe_one, ← one_smul F (1 : Module.End F V),
              conjEnd_smul_one])
          map_mul' := fun s t => Subtype.ext (by
            rw [hσT_coe g hg, Subalgebra.coe_mul, Subalgebra.coe_mul, conjEnd_mul, hσT_coe g hg,
              hσT_coe g hg])
          map_zero' := Subtype.ext (by
            rw [hσT_coe g hg, Subalgebra.coe_zero, ← zero_smul F (1 : Module.End F V),
              conjEnd_smul_one])
          map_add' := fun s t => Subtype.ext (by
            rw [hσT_coe g hg, Subalgebra.coe_add, Subalgebra.coe_add, conjEnd_add, hσT_coe g hg,
              hσT_coe g hg])
          commutes' := fun c => Subtype.ext (by
            rw [hσT_coe g hg, Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one,
              conjEnd_smul_one]) }
      have hinj : Function.Injective φ := fun s t hst =>
        Subtype.ext (conjEnd_injective g (congrArg Subtype.val hst))
      exact ⟨AlgEquiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj), fun t => rfl⟩
    choose! e he using hAlg
    have hinj : Function.Injective fun g : M => e g := by
      intro g h hgh
      refine Subtype.ext (hσinj g g.2 h h.2 fun t ht => ?_)
      have := congrArg (fun φ : T ≃ₐ[F] T => (φ ⟨t, ht⟩ : Module.End F V)) hgh
      simpa only [he _ g.2.1, he _ h.2.1] using this
    calc Nat.card M ≤ Nat.card (T ≃ₐ[F] T) := Nat.card_le_card_of_injective _ hinj
      _ = Fintype.card (T ≃ₐ[F] T) := Nat.card_eq_fintype_card
      _ ≤ finrank F T := AlgEquiv.card_le
  -- `|K_g|² ≤ |T|` for `1 ≠ g ∈ M`
  let K : (V ≃ₗ[F] V) → Finset T := fun g => Finset.univ.filter fun α : T =>
    g (u₂ + (α : Module.End F V) u₁) = u₂ + (α : Module.End F V) u₁
  have hKmem : ∀ g α, α ∈ K g ↔
      g (u₂ + (α : Module.End F V) u₁) = u₂ + (α : Module.End F V) u₁ := fun g α => by
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
  have hKcard : ∀ g ∈ M, g ≠ 1 → (K g).card * (K g).card ≤ Fintype.card T := by
    rintro g ⟨hg, hg1, δ, hg2⟩ hg1'
    have hKeq : ∀ α ∈ K g, δ + σT g hg α = α := by
      intro α hα
      rw [hKmem] at hα
      apply hfree
      rw [map_add, hg2, ← conjEnd_apply_apply g, hg1, add_assoc] at hα
      rw [Subalgebra.coe_add, LinearMap.add_apply, hσT_coe g hg α]
      exact add_left_cancel hα
    obtain ⟨θ, hθ⟩ : ∃ θ : T, σT g hg θ ≠ θ := by
      by_contra hall
      push Not at hall
      refine hg1' (hMH g ⟨hg, hg1, δ, hg2⟩ fun t ht => ?_)
      exact (conjEnd_eq_self_iff g t).mp (congrArg Subtype.val (hall ⟨t, ht⟩))
    let E : Finset T := Finset.univ.filter fun e => σT g hg e = e
    have hEmem : ∀ e, e ∈ E ↔ σT g hg e = e := fun e => by
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
    have hσadd : ∀ s t : T, σT g hg (s + t) = σT g hg s + σT g hg t := fun s t =>
      Subtype.ext (by
        rw [hσT_coe g hg, Subalgebra.coe_add, Subalgebra.coe_add, conjEnd_add, hσT_coe g hg,
          hσT_coe g hg])
    have hσmul : ∀ s t : T, σT g hg (s * t) = σT g hg s * σT g hg t := fun s t =>
      Subtype.ext (by
        rw [hσT_coe g hg, Subalgebra.coe_mul, Subalgebra.coe_mul, conjEnd_mul, hσT_coe g hg,
          hσT_coe g hg])
    have hσsub : ∀ s t : T, σT g hg (s - t) = σT g hg s - σT g hg t := fun s t => by
      have := hσadd (s - t) t
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
    have hσone : σT g hg 1 = 1 := Subtype.ext (by
      rw [hσT_coe g hg, Subalgebra.coe_one, ← one_smul F (1 : Module.End F V), conjEnd_smul_one])
    have hKE : (K g).card ≤ E.card := by
      rcases (K g).eq_empty_or_nonempty with h0 | ⟨α₀, hα₀⟩
      · rw [h0, Finset.card_empty]
        exact Nat.zero_le _
      refine Finset.card_le_card_of_injOn (fun α => α - α₀) (fun α hα => ?_)
        (fun α _ β _ h => sub_left_injective h)
      rw [Finset.mem_coe, hEmem, hσsub]
      linear_combination hKeq α hα - hKeq α₀ hα₀
    have hEE : E.card * E.card ≤ Fintype.card T := by
      rw [← Finset.card_product, ← Finset.card_univ]
      refine Finset.card_le_card_of_injOn (fun p : T × T => p.1 + p.2 * θ)
        (fun _ _ => Finset.mem_univ _) ?_
      rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
      rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe, hEmem,
        hEmem] at hab hab'
      simp only at h hab hab'
      by_cases hbb : b = b'
      · subst hbb
        rw [add_right_cancel h]
      · exfalso
        have hne : b - b' ≠ 0 := sub_ne_zero.mpr hbb
        have hθeq : θ = (a' - a) * (b - b')⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hne]
          linear_combination h
        have hfix : σT g hg (b - b') = b - b' := by rw [hσsub, hab.2, hab'.2]
        have hinv : σT g hg (b - b')⁻¹ = (b - b')⁻¹ := by
          have h1 : σT g hg (b - b') * σT g hg (b - b')⁻¹ = 1 := by
            rw [← hσmul, mul_inv_cancel₀ hne, hσone]
          rw [hfix] at h1
          exact (eq_inv_of_mul_eq_one_right h1)
        apply hθ
        rw [hθeq, hσmul, hσsub, hab.1, hab'.1, hinv]
    calc (K g).card * (K g).card ≤ E.card * E.card := Nat.mul_le_mul hKE hKE
      _ ≤ Fintype.card T := hEE
  -- the bad set and the count
  let B : Finset T := Finset.univ.filter fun γ : T => ∃ g ∈ G, g ≠ 1 ∧ g u₁ = u₁ ∧
    g (u₂ + (γ : Module.End F V) u₁) = u₂ + (γ : Module.End F V) u₁
  have hBmem : ∀ γ, γ ∈ B ↔ ∃ g ∈ G, g ≠ 1 ∧ g u₁ = u₁ ∧
      g (u₂ + (γ : Module.End F V) u₁) = u₂ + (γ : Module.End F V) u₁ := fun γ => by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
  have hMfin : (M : Set (V ≃ₗ[F] V)).Finite := Set.toFinite _
  let Mf : Finset (V ≃ₗ[F] V) := hMfin.toFinset
  have hBsub : B ⊆ (Mf.erase 1).biUnion K := by
    intro γ hγ
    obtain ⟨g, hg, hg1', hg1, hg2⟩ := (hBmem γ).mp hγ
    refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_erase.mpr ⟨hg1', ?_⟩, (hKmem g γ).mpr hg2⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨hg, hg1, γ - σT g hg γ, ?_⟩
    have := hg2
    rw [map_add, ← conjEnd_apply_apply g, hg1] at this
    rw [Subalgebra.coe_sub, LinearMap.sub_apply, hσT_coe g hg γ]
    linear_combination (norm := module) this
  set s := Nat.sqrt (Fintype.card T)
  have hKs : ∀ g ∈ Mf.erase 1, (K g).card ≤ s := by
    intro g hg
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hg
    exact Nat.le_sqrt.mpr (hKcard g hg.2 hg.1)
  have hcardB : B.card ≤ (finrank F T - 1) * s := by
    calc B.card ≤ ((Mf.erase 1).biUnion K).card := Finset.card_le_card hBsub
      _ ≤ ∑ g ∈ Mf.erase 1, (K g).card := Finset.card_biUnion_le
      _ ≤ (Mf.erase 1).card * s := Finset.sum_le_card_nsmul _ _ _ hKs
      _ ≤ (finrank F T - 1) * s := by
        refine Nat.mul_le_mul_right _ ?_
        have h1 : (1 : V ≃ₗ[F] V) ∈ Mf := by
          rw [Set.Finite.mem_toFinset]
          exact M.one_mem
        have h2 : Mf.card = Nat.card M := by
          rw [← Set.ncard_eq_toFinset_card _ hMfin]
          exact (Nat.card_coe_set_eq _).symm
        rw [Finset.card_erase_of_mem h1, h2]
        exact Nat.sub_le_sub_right hcardM 1
  -- `(f - 1) * s < |T|`
  have hcardT : Fintype.card T = Fintype.card F ^ finrank F T := Module.card_eq_pow_finrank
  have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hf : (finrank F T - 1) * (finrank F T - 1) < Fintype.card T := by
    rw [hcardT]
    rcases Nat.eq_zero_or_pos (finrank F T) with h0 | hpos
    · rw [h0]
      simp
    obtain ⟨m, hm⟩ : ∃ m, finrank F T = m + 1 := ⟨finrank F T - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    calc m * m < 2 ^ (m + 1) := mul_self_lt_two_pow_succ m
      _ ≤ Fintype.card F ^ (m + 1) := Nat.pow_le_pow_left hF2 _
  have hss : s * s ≤ Fintype.card T := Nat.sqrt_le _
  have hlt : B.card < Fintype.card T := by
    refine lt_of_le_of_lt hcardB ?_
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · rw [h0, mul_zero]
      exact Fintype.card_pos
    · have : (finrank F T - 1) * s * ((finrank F T - 1) * s) <
          Fintype.card T * Fintype.card T := by
        calc (finrank F T - 1) * s * ((finrank F T - 1) * s)
            = (finrank F T - 1) * (finrank F T - 1) * (s * s) := by ring
          _ < Fintype.card T * (s * s) := Nat.mul_lt_mul_of_pos_right hf (by positivity)
          _ ≤ Fintype.card T * Fintype.card T := Nat.mul_le_mul_left _ hss
      exact Nat.mul_self_lt_mul_self_iff.mp this
  obtain ⟨γ, -, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by rwa [Finset.card_univ] : B.card < (Finset.univ : Finset T).card)
  refine ⟨γ, γ.2, fun g hg hfix => ?_⟩
  by_contra hg1'
  exact hγ ((hBmem γ).mpr ⟨g, hg, hg1', hfix 0, hfix 1⟩)

end Semilinear

end ShortestVectorLIP.HM16
