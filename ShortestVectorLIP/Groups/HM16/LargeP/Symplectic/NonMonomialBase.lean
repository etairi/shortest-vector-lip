import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.NonMonomialBasis

/-!
# `r = 2`, `-1` a non-square: a base of size two for a non-monomial `N` (M5, WS5)

In the setting of `NonMonomialBasis.lean` (`N = S Z D₁ {1, i, j, ij}`, basis `b(a, 0) = ψ(a) w`,
`b(a, 1) = ψ(a) (i w)` with `ψ : 𝔽₂^m ≅ S`), the vectors

  `x = w`,  `y = i w + Σ_a nsqY(a) ψ(a) w`

form a base of the normalizer of `N` (`nm_base_eq_one`). This replaces [HP16, Theorem 5.14]
(whose source omits the proof of the structure theorem 5.13) by a direct argument:

1. `C_N(w) ⊆ Z D₁`-eigen: an element of `N` with eigenvector `w` is `z d` (`nm_eq_of_eigen`,
   since `q ∈ {i, j, ij}` has no eigenvector when `-1` is not a square);
2. `g` fixing `w` normalizes `D₁`, so it permutes the `D₁`-eigenspaces `ψ(a) span {w, i w}`
   through an automorphism `σ` of `𝔽₂^m` (`nm_exists_sigma`);
3. comparing coordinates of `g y = y`: `g (i w) = i w`, and `g (ψ(a) w) ∈ F ψ(σ a) w` whenever
   `nsqY(a) ≠ 0`;
4. since every translate of the support of `nsqY` meets the support (`nsqY_exists_pair`), each
   `g ψ(t) g⁻¹` is monomial (`ψ(σ t) z d`), so `g (ψ(t) v) = κ(t) ψ(σ t) v` on `span {w, i w}`;
5. `κ` satisfies `MonoFixData` and `nsqY(σ u) = κ(u) nsqY(u)`, so `σ = 1`, `κ = 1`
   (`nsqY_fix`), and `g = 1`.

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement
open Module

section Base

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The setting of the non-monomial base: `NMData`, `ψ : 𝔽₂^m ≅ S`, and the basis
`b = nmVec ψ i w`. -/
structure NMBasisData (N D₁ S : Subgroup (V ≃ₗ[F] V)) (i j : V ≃ₗ[F] V) (w : V) (m : ℕ)
    (ψ : (Fin m → ZMod 2) → V ≃ₗ[F] V) (b : Basis ((Fin m → ZMod 2) × Fin 2) F V) : Prop where
  hset : SympSetting (scalarSubgroup F V) N 2
  data : NMData N D₁ S i j w
  ψS : ∀ a, ψ a ∈ S
  ψadd : ∀ a b, ψ (a + b) = ψ a * ψ b
  ψinj : Function.Injective ψ
  hb : ∀ p, b p = nmVec ψ i w p

/-- The second base vector `y = i w + Σ_a nsqY(a) ψ(a) w`. -/
noncomputable def nmY {m : ℕ} (ψ : (Fin m → ZMod 2) → V ≃ₗ[F] V) (i : V ≃ₗ[F] V) (w : V) : V :=
  i w + ∑ a, nsqY F m a • ψ a w

variable {N D₁ S : Subgroup (V ≃ₗ[F] V)} {i j : V ≃ₗ[F] V} {w : V} {m : ℕ}
  {ψ : (Fin m → ZMod 2) → V ≃ₗ[F] V} {b : Basis ((Fin m → ZMod 2) × Fin 2) F V}

theorem nm_two_add (a : Fin m → ZMod 2) : a + a = 0 := by
  funext k
  exact (by decide : ∀ x : ZMod 2, x + x = 0) (a k)

theorem nm_psi_sq (h : NMBasisData N D₁ S i j w m ψ b) (a : Fin m → ZMod 2) :
    ψ a * ψ a = 1 := by
  rw [← h.ψadd, nm_two_add, nm_psi_zero h.ψadd]

theorem nm_psi_b (h : NMBasisData N D₁ S i j w m ψ b) (a u : Fin m → ZMod 2) (ℓ : Fin 2) :
    ψ a (b (u, ℓ)) = b (a + u, ℓ) := by
  rw [h.hb, h.hb]
  simp only [nmVec]
  rw [nm_psi_apply h.ψadd]

theorem nm_b00 (h : NMBasisData N D₁ S i j w m ψ b) : b (0, 0) = w := by
  rw [h.hb, nmVec_zero, nm_psi_zero h.ψadd]
  rfl

theorem nm_b01 (h : NMBasisData N D₁ S i j w m ψ b) : b (0, 1) = i w := by
  rw [h.hb, nmVec_one, nm_psi_zero h.ψadd]
  rfl

theorem nm_b_a0 (h : NMBasisData N D₁ S i j w m ψ b) (a : Fin m → ZMod 2) : b (a, 0) = ψ a w := by
  rw [h.hb, nmVec_zero]

theorem nm_repr_self (p p' : (Fin m → ZMod 2) × Fin 2) :
    b.repr (b p) p' = if p = p' then 1 else 0 := by
  rw [b.repr_self, Finsupp.single_apply]

theorem nm_b_ne_zero (p : (Fin m → ZMod 2) × Fin 2) : b p ≠ 0 := b.ne_zero p

/-- `d ∈ D₁` commutes with `q ∈ {1, i, j, ij}`. -/
theorem nm_D₁_q (h : NMBasisData N D₁ S i j w m ψ b) {d q : V ≃ₗ[F] V} (hdD : d ∈ D₁)
    (hq : q = 1 ∨ q = i ∨ q = j ∨ q = i * j) : d * q = q * d := by
  rcases hq with rfl | rfl | rfl | rfl
  · rw [one_mul, mul_one]
  · exact h.data.D₁_i d hdD
  · exact h.data.D₁_j d hdD
  · rw [← mul_assoc, h.data.D₁_i d hdD, mul_assoc, h.data.D₁_j d hdD, mul_assoc]

/-- `q ∈ {i, j, ij}` squares to `-1`. -/
theorem nm_q_sq (h : NMBasisData N D₁ S i j w m ψ b) {q : V ≃ₗ[F] V}
    (hq : q = i ∨ q = j ∨ q = i * j) (v : V) : q (q v) = -v := by
  rcases hq with rfl | rfl | rfl
  · exact h.data.i_sq v
  · exact h.data.j_sq v
  · change i (j (i (j v))) = -v
    rw [nmAnti_symm h.data.anti, h.data.j_sq]
    simp only [map_neg, neg_neg, h.data.i_sq]

/-- `q ∈ {i, j, ij}` has no eigenvector when `-1` is not a square. -/
theorem nm_q_no_eigen (h : NMBasisData N D₁ S i j w m ψ b) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1)
    {q : V ≃ₗ[F] V} (hq : q = i ∨ q = j ∨ q = i * j) {v : V} {μ : F} (hv : q v = μ • v) :
    v = 0 := by
  have h1 := nm_q_sq h hq v
  rw [hv, map_smul, hv, smul_smul] at h1
  have h2 : (μ * μ + 1) • v = 0 := by rw [add_smul, h1, one_smul, neg_add_cancel]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact absurd ⟨μ, by linear_combination h3⟩ hsq
  · exact h3

/-- `q w ∈ span {w, i w}`. -/
theorem nm_q_w (h : NMBasisData N D₁ S i j w m ψ b) {q : V ≃ₗ[F] V}
    (hq : q = 1 ∨ q = i ∨ q = j ∨ q = i * j) : ∃ x₀ x₁ : F, q w = x₀ • w + x₁ • i w := by
  obtain ⟨α, β, hjw⟩ := h.data.jw
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨1, 0, by simp⟩
  · exact ⟨0, 1, by simp⟩
  · exact ⟨α, β, hjw⟩
  · refine ⟨-β, α, ?_⟩
    change i (j w) = _
    rw [hjw, map_add, map_smul, map_smul, h.data.i_sq]
    module

/-- **The eigenvector lemma**: an element of `N` with eigenvector `w` is `z d` with `z ∈ Z`,
`d ∈ D₁`. -/
theorem nm_eq_of_eigen (h : NMBasisData N D₁ S i j w m ψ b) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1)
    (hψsurj : ∀ s ∈ S, ∃ a, ψ a = s) {n : V ≃ₗ[F] V} (hn : n ∈ N) {c : F}
    (hc : n w = c • w) : ∃ z ∈ scalarSubgroup F V, ∃ d ∈ D₁, n = z * d := by
  obtain ⟨s, hs, z, hz, d, hdD, q, hq, rfl⟩ := h.data.decomp n hn
  obtain ⟨t, rfl⟩ := hψsurj s hs
  obtain ⟨cz, hcz⟩ := hz
  obtain ⟨x₀, x₁, hqw⟩ := nm_q_w h hq
  have hdq := nm_D₁_q h hdD hq
  have hnw : (ψ t * z * d * q) w = cz • (x₀ • b (t, 0) + x₁ • b (t, 1)) := by
    change ψ t (z (d (q w))) = _
    have e : d (q w) = q w := by
      have := congrArg (fun g : V ≃ₗ[F] V => g w) hdq
      change d (q w) = q (d w) at this
      rw [this, h.data.fix d hdD]
    rw [e, hcz, map_smul, hqw, map_add, map_smul, map_smul, h.hb, h.hb, nmVec_zero, nmVec_one]
  have hw0 := h.data.w_ne
  -- `t = 0`
  have ht : t = 0 := by
    by_contra ht
    have e := congrArg (fun v => b.repr v (0, 0)) (hc.symm.trans hnw)
    simp only [map_smul, map_add, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul,
      nm_repr_self] at e
    rw [← nm_b00 h, nm_repr_self] at e
    simp only [Prod.mk.injEq, ht, false_and, ↓reduceIte, mul_zero, add_zero,
      mul_one] at e
    rw [e, zero_smul] at hc
    exact hw0 (LinearEquiv.injective _ (hc.trans (map_zero _).symm))
  subst ht
  rw [nm_psi_zero h.ψadd, one_mul] at hc ⊢
  have hcz0 : cz ≠ 0 := by
    rintro rfl
    have := hcz w
    rw [zero_smul] at this
    exact hw0 (z.injective (this.trans (map_zero _).symm))
  have hqw' : q w = (cz⁻¹ * c) • w := by
    have e : (z * d * q) w = z (q w) := by
      change z (d (q w)) = z (q w)
      have := congrArg (fun g : V ≃ₗ[F] V => g w) hdq
      change d (q w) = q (d w) at this
      rw [this, h.data.fix d hdD]
    rw [e, hcz] at hc
    rw [← smul_smul, ← hc, smul_smul, inv_mul_cancel₀ hcz0, one_smul]
  rcases hq with rfl | hq'
  · exact ⟨z, ⟨cz, hcz⟩, d, hdD, by rw [mul_one]⟩
  · exact absurd (nm_q_no_eigen h hsq hq' hqw') hw0

variable [Nontrivial V]

/-- Coordinates of `d v` for `d ∈ D₁`. -/
theorem nm_repr_D₁ (h : NMBasisData N D₁ S i j w m ψ b) {d : V ≃ₗ[F] V} (hdD : d ∈ D₁)
    (v : V) (p : (Fin m → ZMod 2) × Fin 2) :
    b.repr (d v) p = nmLam d (ψ p.1) * b.repr v p := by
  have key : (b.coord p).comp (d : V →ₗ[F] V) = nmLam d (ψ p.1) • b.coord p := by
    refine b.ext fun p' => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, Basis.coord_apply,
      Basis.coord_apply, h.hb p', nm_D₁_apply h.hset h.data h.ψS hdD p', ← h.hb p', map_smul,
      Finsupp.smul_apply, nm_repr_self]
    by_cases hpp : p' = p
    · rw [hpp]
    · simp [hpp]
  have := LinearMap.congr_fun key v
  simpa [Basis.coord_apply] using this

/-- A common eigenvector of `D₁` with a nonzero coordinate at `p` has the character of the
block `p.1`. -/
theorem nm_eigen_support (h : NMBasisData N D₁ S i j w m ψ b) {v : V} {μ : (V ≃ₗ[F] V) → F}
    (hv : ∀ d ∈ D₁, d v = μ d • v) {p : (Fin m → ZMod 2) × Fin 2} (hp : b.repr v p ≠ 0) :
    ∀ d ∈ D₁, nmLam d (ψ p.1) = μ d := by
  intro d hdD
  have e := nm_repr_D₁ h hdD v p
  rw [hv d hdD, map_smul, Finsupp.smul_apply, smul_eq_mul] at e
  exact (mul_right_cancel₀ hp e).symm

variable [Fintype F] [FiniteDimensional F V]

omit [Nontrivial V] in
/-- `g` fixing `w` and normalizing `N` normalizes `D₁`. -/
theorem nm_norm_D₁ (h : NMBasisData N D₁ S i j w m ψ b) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1)
    (hψsurj : ∀ s ∈ S, ∃ a, ψ a = s) {g : V ≃ₗ[F] V} (hg : ∀ x ∈ N, g * x * g⁻¹ ∈ N)
    (hgw : g w = w) {d : V ≃ₗ[F] V} (hdD : d ∈ D₁) :
    g * d * g⁻¹ ∈ D₁ ∧ g⁻¹ * d * g ∈ D₁ := by
  have hginv : g⁻¹ w = w := by
    change g.symm w = w
    rw [LinearEquiv.symm_apply_eq, hgw]
  have hfix : ∀ k : V ≃ₗ[F] V, k ∈ N → k w = w → k ∈ D₁ := by
    intro k hk hkw
    obtain ⟨z, ⟨cz, hcz⟩, d', hd', rfl⟩ := nm_eq_of_eigen h hsq hψsurj hk (c := 1)
      (by rw [hkw, one_smul])
    have e : (z * d') w = cz • w := by
      change z (d' w) = _
      rw [h.data.fix d' hd', hcz]
    rw [hkw] at e
    have hc1 : cz = 1 := by
      have := smul_left_injective F h.data.w_ne (e.symm.trans (one_smul F w).symm)
      exact this
    have hz1 : z = 1 := LinearEquiv.ext fun v => by rw [hcz, hc1, one_smul]; rfl
    rw [hz1, one_mul]
    exact hd'
  have hdN := h.data.D₁_le hdD
  refine ⟨hfix _ (hg d hdN) ?_, hfix _ (mono_inv_conj_mem hg hdN) ?_⟩
  · change g (d (g⁻¹ w)) = w
    rw [hginv, h.data.fix d hdD, hgw]
  · change g⁻¹ (d (g w)) = w
    rw [hgw, h.data.fix d hdD, hginv]

/-- **The permutation of the blocks** (review §B.5, step 3): `g` fixing `w` maps the block
`ψ(a) span {w, i w}` into the block of an automorphism `σ` of `𝔽₂^m`. -/
theorem nm_exists_sigma (h : NMBasisData N D₁ S i j w m ψ b) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1)
    (hψsurj : ∀ s ∈ S, ∃ a, ψ a = s) {g : V ≃ₗ[F] V} (hg : ∀ x ∈ N, g * x * g⁻¹ ∈ N)
    (hgw : g w = w) : ∃ σ : (Fin m → ZMod 2) ≃+ (Fin m → ZMod 2),
      ∀ a ℓ p, b.repr (g (b (a, ℓ))) p ≠ 0 → p.1 = σ a := by
  have hD := fun d (hdD : d ∈ D₁) => nm_norm_D₁ h hsq hψsurj hg hgw hdD
  have hmem : ∀ d ∈ D₁, ∀ a, ⁅d, ψ a⁆ ∈ scalarSubgroup F V := fun d hdD a =>
    h.hset.comm d (h.data.D₁_le hdD) _ (h.data.S_le (h.ψS a))
  have heig : ∀ a ℓ, ∀ d ∈ D₁, d (g (b (a, ℓ))) =
      nmLam (g⁻¹ * d * g) (ψ a) • g (b (a, ℓ)) := by
    intro a ℓ d hdD
    have e : d (g (b (a, ℓ))) = g ((g⁻¹ * d * g) (b (a, ℓ))) := by
      change d (g (b (a, ℓ))) = g (g.symm (d (g (b (a, ℓ)))))
      rw [LinearEquiv.apply_symm_apply]
    rw [e, h.hb, nm_D₁_apply h.hset h.data h.ψS (hD d hdD).2 (a, ℓ), map_smul]
  have hex : ∀ a, ∃ a', ∀ d ∈ D₁, nmLam d (ψ a') = nmLam (g⁻¹ * d * g) (ψ a) := by
    intro a
    have hne : b.repr (g (b (a, 0))) ≠ 0 := by
      intro h0
      exact nm_b_ne_zero (b := b) (a, 0)
        (g.injective ((b.repr.injective (h0.trans (map_zero _).symm)).trans (map_zero g).symm))
    obtain ⟨p, hp⟩ := Finsupp.ne_iff.mp hne
    exact ⟨p.1, nm_eigen_support h (heig a 0) hp⟩
  choose σ hσ using hex
  have hσu : ∀ a a', (∀ d ∈ D₁, nmLam d (ψ a') = nmLam (g⁻¹ * d * g) (ψ a)) → a' = σ a :=
    fun a a' ha' => nm_lam_injective h.hset h.data h.ψS h.ψadd h.ψinj fun d hdD => by
      rw [ha' d hdD, hσ a d hdD]
  have hadd : ∀ a a', σ (a + a') = σ a + σ a' := by
    intro a a'
    refine (hσu _ _ fun d hdD => ?_).symm
    have hd' := hD d hdD
    rw [h.ψadd, nmLam_mul (hmem d hdD _) (hmem d hdD _), hσ a d hdD, hσ a' d hdD, h.ψadd,
      nmLam_mul (hmem _ hd'.2 _) (hmem _ hd'.2 _)]
  have hinj : Function.Injective σ := by
    intro a a' he
    refine nm_lam_injective h.hset h.data h.ψS h.ψadd h.ψinj fun d' hd' => ?_
    have hd := (hD d' hd').1
    have e : g⁻¹ * (g * d' * g⁻¹) * g = d' := by group
    have h1 := hσ a _ hd
    have h2 := hσ a' _ hd
    rw [e] at h1 h2
    rw [← h1, ← h2, he]
  refine ⟨AddEquiv.mk' (Equiv.ofBijective σ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)
    hadd, fun a ℓ p hp => ?_⟩
  exact hσu a p.1 (nm_eigen_support h (heig a ℓ) hp)

/-- **Base of size two for a non-monomial `N`** (replacing [HP16, Theorem 5.14]): an element of
the normalizer of `N` fixing `w` and `y = nmY ψ i w` is the identity. -/
theorem nm_base_eq_one (hp : 5 ≤ ringChar F) (hsq : ¬ ∃ μ : F, μ ^ 2 = -1)
    (h : NMBasisData N D₁ S i j w m ψ b) (hψsurj : ∀ s ∈ S, ∃ a, ψ a = s) {g : V ≃ₗ[F] V}
    (hg : ∀ x ∈ N, g * x * g⁻¹ ∈ N) (hgw : g w = w) (hgy : g (nmY ψ i w) = nmY ψ i w) :
    g = 1 := by
  classical
  set Y := nsqY F m with hYdef
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast nsq_natCast_ne_zero hp hsq (n := 2) (by norm_num)
  have h3 : (3 : F) ≠ 0 := by exact_mod_cast nsq_natCast_ne_zero hp hsq (n := 3) (by norm_num)
  obtain ⟨σ, hblk⟩ := nm_exists_sigma h hsq hψsurj hg hgw
  have hσ0 : σ 0 = 0 := map_zero σ
  have hmem : ∀ d ∈ D₁, ∀ a, ⁅d, ψ a⁆ ∈ scalarSubgroup F V := fun d hdD a =>
    h.hset.comm d (h.data.D₁_le hdD) _ (h.data.S_le (h.ψS a))
  have hyb : nmY ψ i w = b (0, 1) + ∑ a, Y a • b (a, 0) := by
    simp only [nmY, nm_b01 h, nm_b_a0 h, hYdef]
  have hrepr_sum : ∀ (c : (Fin m → ZMod 2) → F) (f : (Fin m → ZMod 2) → V) p,
      b.repr (∑ a, c a • f a) p = ∑ a, c a * b.repr (f a) p := by
    intro c f p
    simp [map_sum, Finset.sum_apply']
  have hr1 : ∀ p, b.repr (b p) p = 1 := fun p => by rw [nm_repr_self, ite_eq_left rfl]
  have hr0 : ∀ p p', p ≠ p' → b.repr (b p) p' = 0 := fun p p' hpp => by
    rw [nm_repr_self, ite_eq_right hpp]
  have hcy0 : ∀ a, b.repr (nmY ψ i w) (a, 0) = Y a := by
    intro a
    rw [hyb, map_add, Finsupp.add_apply, hrepr_sum, hr0 _ _ (by simp), zero_add,
      Finset.sum_eq_single a]
    · rw [hr1, mul_one]
    · intro a' _ ha'
      rw [hr0 _ _ (by simp [ha']), mul_zero]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  have hcy1 : ∀ a, b.repr (nmY ψ i w) (a, 1) = if a = 0 then 1 else 0 := by
    intro a
    rw [hyb, map_add, Finsupp.add_apply, hrepr_sum, Finset.sum_eq_zero fun a' _ => by
      rw [hr0 _ _ (by simp), mul_zero], add_zero, nm_repr_self]
    by_cases ha : a = 0
    · subst ha
      simp
    · rw [ite_eq_right (by simp [Ne.symm ha]), ite_eq_right ha]
  have hcgy : ∀ p, b.repr (g (nmY ψ i w)) p =
      b.repr (g (b (0, 1))) p + ∑ a, Y a * b.repr (g (b (a, 0))) p := by
    intro p
    rw [hyb, map_add, map_sum, map_add, Finsupp.add_apply]
    simp only [map_smul]
    rw [hrepr_sum]
  have hsingle : ∀ a₀ ℓ', ∑ a, Y a * b.repr (g (b (a, 0))) (σ a₀, ℓ') =
      Y a₀ * b.repr (g (b (a₀, 0))) (σ a₀, ℓ') := by
    intro a₀ ℓ'
    refine Finset.sum_eq_single a₀ (fun a _ ha => ?_) (fun h' => absurd (Finset.mem_univ _) h')
    by_contra hne
    have := hblk a 0 (σ a₀, ℓ') (right_ne_zero_of_mul hne)
    exact ha (σ.injective this.symm)
  -- `g` fixes `i w`
  have hgiw : g (b (0, 1)) = b (0, 1) := by
    apply b.repr.injective
    ext p
    obtain ⟨a, ℓ'⟩ := p
    by_cases ha : a = 0
    · subst ha
      have e := hcgy (0, ℓ')
      have hs := hsingle 0 ℓ'
      rw [hσ0] at hs
      have hgb00 : g (b (0, 0)) = b (0, 0) := by rw [nm_b00 h, hgw]
      rw [hgy, hs, hgb00] at e
      rcases nm_fin2_cases ℓ' with rfl | rfl
      · rw [hcy0, hr1] at e
        rw [hr0 _ _ (by simp)]
        linear_combination -e
      · rw [hcy1, ite_eq_left rfl, hr0 _ _ (by simp)] at e
        rw [hr1]
        linear_combination -e
    · have h1 : b.repr (g (b (0, 1))) (a, ℓ') = 0 := by
        by_contra hne
        exact ha ((hblk 0 1 _ hne).trans hσ0)
      rw [h1, hr0 _ _ (by simp [Ne.symm ha])]
  -- the coordinates of `g (ψ(a) w)` in its block
  have hcoord0 : ∀ a, Y a * b.repr (g (b (a, 0))) (σ a, 0) = Y (σ a) := by
    intro a
    have e := hcgy (σ a, 0)
    rw [hgy, hcy0, hsingle, hgiw, hr0 _ _ (by simp), zero_add] at e
    exact e.symm
  have hcoord1 : ∀ a, Y a * b.repr (g (b (a, 0))) (σ a, 1) = 0 := by
    intro a
    have e := hcgy (σ a, 1)
    rw [hgy, hcy1, hsingle, hgiw, nm_repr_self] at e
    by_cases ha : σ a = 0
    · rw [ha, ite_eq_left rfl, ite_eq_left rfl] at e
      rw [ha]
      linear_combination -e
    · rw [ite_eq_right ha, ite_eq_right (by simp [Ne.symm ha])] at e
      linear_combination -e
  have hgb : ∀ a, Y a ≠ 0 → g (b (a, 0)) = (Y (σ a) / Y a) • b (σ a, 0) := by
    intro a ha
    apply b.repr.injective
    ext p
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    obtain ⟨a', ℓ'⟩ := p
    by_cases hp1 : a' = σ a
    · subst hp1
      rcases nm_fin2_cases ℓ' with rfl | rfl
      · rw [hr1, mul_one, eq_div_iff ha, mul_comm]
        exact hcoord0 a
      · rw [hr0 _ _ (by simp), mul_zero]
        exact (mul_eq_zero.mp (hcoord1 a)).resolve_left ha
    · have h1 : b.repr (g (b (a, 0))) (a', ℓ') = 0 := by
        by_contra hne
        exact hp1 (hblk a 0 _ hne)
      rw [h1, hr0 _ _ (by simp [Ne.symm hp1]), mul_zero]
  -- every `g ψ(t) g⁻¹` is monomial
  have hmono : ∀ t, ∃ C : F, ∃ d ∈ D₁, ∀ u ℓ,
      (g * ψ t * g⁻¹) (b (u, ℓ)) = (C * nmLam d (ψ u)) • b (σ t + u, ℓ) := by
    intro t
    obtain ⟨a, ha, hat⟩ := nsqY_exists_pair h2 h3 t
    have hat' : Y (t + a) ≠ 0 := by rw [add_comm]; exact hat
    set κa := Y (σ a) / Y a
    set κ' := Y (σ (t + a)) / Y (t + a)
    have hga : g (b (a, 0)) = κa • b (σ a, 0) := hgb a ha
    have hgat : g (b (t + a, 0)) = κ' • b (σ (t + a), 0) := hgb (t + a) hat'
    have hκa : κa ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hga
      exact nm_b_ne_zero (b := b) (a, 0) (g.injective (hga.trans (map_zero g).symm))
    have hginv : g⁻¹ (b (σ a, 0)) = κa⁻¹ • b (a, 0) := by
      change g.symm _ = _
      rw [LinearEquiv.symm_apply_eq, map_smul, hga, smul_smul, inv_mul_cancel₀ hκa, one_smul]
    have hn : (g * ψ t * g⁻¹) (b (σ a, 0)) = (κa⁻¹ * κ') • b (σ (t + a), 0) := by
      change g (ψ t (g⁻¹ (b (σ a, 0)))) = _
      rw [hginv, map_smul, nm_psi_b h, map_smul, hgat, smul_smul]
    set x := σ (t + a)
    set m' := ψ x * (g * ψ t * g⁻¹) * ψ (σ a)
    have hm'N : m' ∈ N := N.mul_mem (N.mul_mem (h.data.S_le (h.ψS x))
      (hg _ (h.data.S_le (h.ψS t)))) (h.data.S_le (h.ψS _))
    have hm'w : m' w = (κa⁻¹ * κ') • w := by
      change ψ x ((g * ψ t * g⁻¹) (ψ (σ a) w)) = _
      rw [← nm_b_a0 h, hn, map_smul, nm_psi_b h, nm_two_add, nm_b00 h]
    obtain ⟨z, ⟨cz, hcz⟩, d, hdD, hzd⟩ := nm_eq_of_eigen h hsq hψsurj hm'N hm'w
    refine ⟨cz * nmLam d (ψ (σ a)), d, hdD, fun u ℓ => ?_⟩
    have hn' : g * ψ t * g⁻¹ = ψ x * m' * ψ (σ a) := by
      have e1 := nm_psi_sq h x
      have e2 := nm_psi_sq h (σ a)
      calc g * ψ t * g⁻¹ = (ψ x * ψ x) * (g * ψ t * g⁻¹) * (ψ (σ a) * ψ (σ a)) := by
            rw [e1, e2, one_mul, mul_one]
        _ = ψ x * m' * ψ (σ a) := by simp only [m']; group
    rw [hn', hzd]
    change ψ x (z (d (ψ (σ a) (b (u, ℓ))))) = _
    rw [nm_psi_b h, h.hb (σ a + u, ℓ), nm_D₁_apply h.hset h.data h.ψS hdD, ← h.hb, map_smul,
      hcz, smul_smul, map_smul, nm_psi_b h, h.ψadd, nmLam_mul (hmem d hdD _) (hmem d hdD _)]
    have hx : x + (σ a + u) = σ t + u := by
      simp only [x, map_add]
      rw [add_assoc, ← add_assoc (σ a), nm_two_add, zero_add]
    rw [hx]
    congr 1
    ring
  have hfix0 : ∀ ℓ, g (b (0, ℓ)) = b (0, ℓ) := by
    intro ℓ
    rcases nm_fin2_cases ℓ with rfl | rfl
    · rw [nm_b00 h, hgw]
    · exact hgiw
  have hκex : ∀ t, ∃ C : F, (∀ ℓ, g (b (t, ℓ)) = C • b (σ t, ℓ)) ∧
      ∃ d ∈ D₁, ∀ u ℓ, (g * ψ t * g⁻¹) (b (u, ℓ)) = (C * nmLam d (ψ u)) • b (σ t + u, ℓ) := by
    intro t
    obtain ⟨C, d, hdD, hC⟩ := hmono t
    refine ⟨C, fun ℓ => ?_, d, hdD, hC⟩
    have e : g (b (t, ℓ)) = (g * ψ t * g⁻¹) (g (b (0, ℓ))) := by
      change g (b (t, ℓ)) = g (ψ t (g.symm (g (b (0, ℓ)))))
      rw [LinearEquiv.symm_apply_apply, nm_psi_b h, add_zero]
    rw [e, hfix0, hC, add_zero, nm_psi_zero h.ψadd, nmLam_of_comm (by rw [mul_one, one_mul]),
      mul_one]
  choose κ hκ hκd using hκex
  have hκ0 : ∀ t, κ t ≠ 0 := by
    intro t h0
    have := hκ t 0
    rw [h0, zero_smul] at this
    exact nm_b_ne_zero (b := b) (t, 0) (g.injective (this.trans (map_zero g).symm))
  have hκrel : ∀ t u, κ (t + u) = κ u * (κ t * nmLam (Classical.choose (hκd t)) (ψ (σ u))) := by
    intro t u
    obtain ⟨hdD, hC⟩ := Classical.choose_spec (hκd t)
    have e : g (b (t + u, 0)) = (g * ψ t * g⁻¹) (g (b (u, 0))) := by
      change g (b (t + u, 0)) = g (ψ t (g.symm (g (b (u, 0)))))
      rw [LinearEquiv.symm_apply_apply, nm_psi_b h]
    rw [hκ, hκ, map_smul, hC, smul_smul, ← map_add] at e
    exact smul_left_injective F (nm_b_ne_zero (b := b) _) e
  have hmfd : MonoFixData κ := by
    refine ⟨hκ0, ?_, fun t => ?_⟩
    · have := hκ 0 0
      rw [hfix0, hσ0] at this
      have e := smul_left_injective F (nm_b_ne_zero (b := b) (0, 0))
        ((one_smul F (b (0, 0))).trans this)
      exact e.symm
    · set d := Classical.choose (hκd t)
      have hdD := (Classical.choose_spec (hκd t)).1
      let ψ' : AddChar (Fin m → ZMod 2) F :=
        { toFun := fun u => nmLam d (ψ (σ u))
          map_zero_eq_one' := by
            rw [hσ0, nm_psi_zero h.ψadd]
            exact nmLam_of_comm (by rw [mul_one, one_mul])
          map_add_eq_mul' := fun u v => by
            rw [map_add, h.ψadd, nmLam_mul (hmem d hdD _) (hmem d hdD _)] }
      have hl0 : nmLam d (ψ (σ (-t))) ≠ 0 := by
        intro h0
        have := nmLam_sq (hmem d hdD (σ (-t))) (by rw [pow_two]; exact nm_psi_sq h _)
        rw [h0, mul_zero] at this
        exact zero_ne_one this
      refine ⟨κ t * nmLam d (ψ (σ (-t))), mul_ne_zero (hκ0 t) hl0, ψ', fun u => ?_⟩
      have e := hκrel t (u - t)
      rw [add_sub_cancel] at e
      change κ u = κ t * nmLam d (ψ (σ (-t))) * nmLam d (ψ (σ u)) * κ (u - t)
      rw [e, sub_eq_add_neg, map_add, h.ψadd, nmLam_mul (hmem d hdD _) (hmem d hdD _)]
      ring
  have hyeq : ∀ u, Y (σ u) = κ u * Y u := by
    intro u
    have e := hcgy (σ u, 0)
    rw [hgy, hcy0, hgiw, hsingle, hκ, map_smul, Finsupp.smul_apply, hr1, hr0 _ _ (by simp),
      smul_eq_mul, mul_one, zero_add] at e
    linear_combination e
  obtain ⟨hσid, hκ1⟩ := nsqY_fix hp hsq σ κ hmfd fun u => hyeq u
  refine LinearEquiv.ext fun v => ?_
  have hlin : (g : V →ₗ[F] V) = LinearMap.id := b.ext fun p => by
    obtain ⟨t, ℓ⟩ := p
    rw [LinearEquiv.coe_coe, hκ, hκ1, hσid, one_smul, LinearMap.id_apply]
  exact LinearMap.congr_fun hlin v

end Base

end ShortestVectorLIP.HM16
