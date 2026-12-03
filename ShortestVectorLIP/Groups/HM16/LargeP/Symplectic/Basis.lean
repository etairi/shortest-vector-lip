import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Theta
import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Monomial

/-!
# [HP16, Theorem 5.4]: the monomial basis of a group of symplectic type (M5, WS5)

Let `Z ≤ N ≤ GL(V)` be in the symplectic setting (`SympSetting`), with `V` irreducible for `N`,
`S₀ ≤ N` with `S₀ ∩ Z = 1` such that `A = S₀ Z` is self-centralizing in `N`, and a complement
`S` of `A` (`S ∩ A = 1`, `|S| |A| = |N|`). Then (this file):

* `A` has a common eigenvector `u₁` (`symp_exists_common_eigen`: `S₀` is abelian of exponent `r`
  and `F` contains the `r`-th roots of unity);
* the vectors `u_s = s u₁` (`s ∈ S`) are eigenvectors of `A` with pairwise distinct characters,
  hence linearly independent, and span an `N`-invariant subspace, hence form a basis of `V`;
* with `S ≅ 𝔽_r^k`, the basis conjugates `N` onto the monomial model `monoN F (Fin k → ZMod r)`
  (`exists_monoN_conj`): the diagonal part `A` realizes every character of `S`, by Dedekind's
  count and the pairing bound.

This is [HP16, Theorem 5.4] without the extraspecial group `R` (review §B.2).

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement
open Module Polynomial

section Eigen

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- An endomorphism with `f^r = 1` has an eigenvector if `F` contains a primitive `r`-th root of
unity. -/
theorem symp_exists_eigen {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [Nontrivial W] {f : Module.End F W} {r : ℕ} {ζ : F} (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r)
    (hf : f ^ r = 1) : ∃ μ : F, ∃ w : W, w ≠ 0 ∧ f w = μ • w := by
  have hdvd : minpoly F f ∣ X ^ r - C 1 :=
    minpoly.dvd F f (by simp [hf])
  have hsplit : Splits (minpoly F f) :=
    (X_pow_sub_one_splits hζ).of_dvd (X_pow_sub_C_ne_zero hr 1) hdvd
  have hdeg : degree (minpoly F f) ≠ 0 :=
    (minpoly.degree_pos (Algebra.IsIntegral.isIntegral f)).ne'
  obtain ⟨μ, hμ⟩ := hsplit.exists_eval_eq_zero hdeg
  obtain ⟨w, hw⟩ := (Module.End.hasEigenvalue_of_isRoot hμ).exists_hasEigenvector
  exact ⟨μ, w, hw.2, hw.apply_eq_smul⟩

theorem symp_coe_pow (t : V ≃ₗ[F] V) (n : ℕ) (v : V) : ((t : V →ₗ[F] V) ^ n) v = (t ^ n) v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change t (((t : V →ₗ[F] V) ^ n) v) = t ((t ^ n) v)
    rw [ih]

theorem symp_restrict_pow (f : V →ₗ[F] V) {W : Submodule F V} (h : ∀ w ∈ W, f w ∈ W) (n : ℕ)
    (w : W) : (((f.restrict h) ^ n) w : V) = (f ^ n) w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change (f.restrict h (((f.restrict h) ^ n) w) : V) = f ((f ^ n) w)
    rw [LinearMap.restrict_apply, ← ih]

/-- **A common eigenvector** of a commuting set `T` of linear maps with `t^r = 1`, when `F`
contains a primitive `r`-th root of unity. -/
theorem symp_exists_common_eigen [FiniteDimensional F V] [Nontrivial V] {T : Set (V ≃ₗ[F] V)}
    (hcomm : ∀ s ∈ T, ∀ t ∈ T, s * t = t * s) {r : ℕ} {ζ : F} (hζ : IsPrimitiveRoot ζ r)
    (hr : 0 < r) (hT : ∀ t ∈ T, t ^ r = 1) :
    ∃ u : V, u ≠ 0 ∧ ∀ t ∈ T, ∃ c : F, t u = c • u := by
  classical
  let P : ℕ → Prop := fun d => ∃ W : Submodule F V, W ≠ ⊥ ∧
    (∀ t ∈ T, ∀ w ∈ W, t w ∈ W) ∧ finrank F W = d
  have hP : ∃ d, P d := ⟨finrank F (⊤ : Submodule F V), ⊤, top_ne_bot, fun _ _ _ _ => trivial, rfl⟩
  obtain ⟨W, hW0, hWT, hWd⟩ := Nat.find_spec hP
  have hmin : ∀ W' : Submodule F V, W' ≠ ⊥ → (∀ t ∈ T, ∀ w ∈ W', t w ∈ W') →
      finrank F W ≤ finrank F W' := fun W' h1 h2 => by
    rw [hWd]
    exact Nat.find_min' hP ⟨W', h1, h2, rfl⟩
  -- every `t ∈ T` is a scalar on `W`
  have hscal : ∀ t ∈ T, ∃ c : F, ∀ w ∈ W, t w = c • w := by
    intro t ht
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW0
    let t' : Module.End F W := (t : V →ₗ[F] V).restrict (hWT t ht)
    have ht' : t' ^ r = 1 := by
      ext w
      rw [symp_restrict_pow, symp_coe_pow, hT t ht]
      rfl
    obtain ⟨μ, w₀, hw₀, hμ⟩ := symp_exists_eigen hζ hr ht'
    let W' : Submodule F V := W ⊓ LinearMap.ker ((t : V →ₗ[F] V) - μ • LinearMap.id)
    have hW'0 : W' ≠ ⊥ := by
      intro h
      apply hw₀
      have hmem : (w₀ : V) ∈ W' := by
        refine Submodule.mem_inf.mpr ⟨w₀.2, ?_⟩
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero]
        exact congrArg Subtype.val hμ
      rw [h, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    have hW'T : ∀ s ∈ T, ∀ w ∈ W', s w ∈ W' := by
      intro s hs w hw
      obtain ⟨hw1, hw2⟩ := Submodule.mem_inf.mp hw
      refine Submodule.mem_inf.mpr ⟨hWT s hs w hw1, ?_⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hw2 ⊢
      have := congrArg (fun g : V ≃ₗ[F] V => g w) (hcomm t ht s hs)
      change t (s w) = s (t w) at this
      change t (s w) = μ • s w
      rw [this]
      change t w = μ • w at hw2
      rw [hw2, map_smul]
    have hle : W' ≤ W := inf_le_left
    have heq : W' = W := Submodule.eq_of_le_of_finrank_le hle (hmin W' hW'0 hW'T)
    refine ⟨μ, fun w hw => ?_⟩
    have hw' : w ∈ W' := heq ▸ hw
    have := (Submodule.mem_inf.mp hw').2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at this
    exact this
  obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  refine ⟨u, hu0, fun t ht => ?_⟩
  obtain ⟨c, hc⟩ := hscal t ht
  exact ⟨c, hc u huW⟩

/-- Eigenvectors of a commuting family of endomorphisms with pairwise distinct characters are
linearly independent. -/
theorem symp_linearIndependent_of_char {ι κ : Type*} (f : κ → Module.End F V)
    (hf : ∀ i j, Commute (f i) (f j)) (χ : ι → κ → F) (hχ : Function.Injective χ) (v : ι → V)
    (hv0 : ∀ i, v i ≠ 0) (hv : ∀ i k, f k (v i) = χ i k • v i) : LinearIndependent F v := by
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hf j i) φ)
  refine (hind.comp hχ).linearIndependent _ (fun i => ?_) hv0
  simp only [Function.comp_apply, Submodule.mem_iInf]
  intro k
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hv, sub_self]

end Eigen

section Model

variable {F : Type*} [Field F]

/-- A linear map acting on the standard basis as an element of `monoN` does lie in `monoN`. -/
theorem monoN_form_of_apply_single {W : Type*} [AddCommGroup W] [Fintype W] [DecidableEq W]
    {g : (W → F) ≃ₗ[F] (W → F)} {c : F} {χ : AddChar W F} {a : W}
    (h : ∀ w, g (Pi.single w 1) = Pi.single (w + a) (c * χ (w + a))) :
    ∀ f v, g f v = c * χ v * f (v - a) := by
  intro f v
  have hf : f = ∑ w, f w • Pi.single w (1 : F) := by
    funext u
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single (v - a)]
  · rw [map_smul, h, sub_add_cancel, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    ring
  · intro w _ hw
    rw [map_smul, h, Pi.smul_apply, Pi.single_apply,
      ite_eq_right (fun h' => hw (by rw [h', add_sub_cancel_right])), smul_zero]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- A finite elementary abelian `r`-group is isomorphic to `𝔽_r^k`. -/
theorem symp_exists_addEquiv_pi {W : Type*} [AddCommGroup W] [Finite W] {r : ℕ} (hr : r.Prime)
    (hW : ∀ w : W, r • w = 0) : ∃ k : ℕ, Nonempty (W ≃+ (Fin k → ZMod r)) := by
  have hfact : Fact r.Prime := ⟨hr⟩
  let inst : Module (ZMod r) W := AddCommGroup.zmodModule hW
  have hfin : Module.Finite (ZMod r) W := Module.Finite.of_finite
  have hfree : Module.Free (ZMod r) W := Module.Free.of_divisionRing (ZMod r) W
  exact ⟨_, ⟨(@Module.finBasis (ZMod r) W _ _ inst hfree _ hfin).equivFun.toAddEquiv⟩⟩

end Model

section MonoBasis

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Nontrivial V]

omit [Fintype F] [FiniteDimensional F V] in
/-- The character of `A` on `u_s = s u₁`: `a (s u₁) = κ(s, a) χ₁(a) (s u₁)` with
`κ(s, a)` the scalar of `⁅s⁻¹, a⁆`. -/
theorem symp_apply_translate {N : Subgroup (V ≃ₗ[F] V)} {r : ℕ}
    (hset : SympSetting (scalarSubgroup F V) N r) {s a : V ≃ₗ[F] V} (hs : s ∈ N) (ha : a ∈ N)
    {u₁ : V} {c : F} (hu : a u₁ = c • u₁) :
    a (s u₁) = (scalarHom (⟨⁅s⁻¹, a⁆, hset.comm _ (N.inv_mem hs) a ha⟩ :
      scalarSubgroup F V) * c) • s u₁ := by
  have e : a * s = s * ⁅s⁻¹, a⁆ * a := by
    simp only [commutatorElement_def]
    group
  have := congrArg (fun g : V ≃ₗ[F] V => g u₁) e
  change a (s u₁) = s (⁅s⁻¹, a⁆ (a u₁)) at this
  rw [this, hu, map_smul, map_smul]
  have h2 := scalarHom_spec (⟨⁅s⁻¹, a⁆, hset.comm _ (N.inv_mem hs) a ha⟩ : scalarSubgroup F V) u₁
  change ⁅s⁻¹, a⁆ u₁ = _ at h2
  rw [h2, map_smul, smul_smul, mul_comm]

/-- **The monomial basis** ([HP16, Theorem 5.4(2)]): for a self-centralizing abelian
`Z ≤ A ≤ N` with a common eigenvector `u₁` and a complement `S` of `A` in `N`, the vectors
`s u₁` (`s ∈ S`) form a basis of `V`. -/
theorem symp_basis_of_lagrangian {N : Subgroup (V ≃ₗ[F] V)} {r : ℕ}
    (hset : SympSetting (scalarSubgroup F V) N r) (hirr : IsIrreducibleLin N)
    {A S : Subgroup (V ≃ₗ[F] V)} (hAN : A ≤ N)
    (hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hAself : ∀ x ∈ N, (∀ a ∈ A, a * x = x * a) → x ∈ A)
    {u₁ : V} (hu₁ : u₁ ≠ 0) (hAu : ∀ a ∈ A, ∃ c : F, a u₁ = c • u₁)
    (hSN : S ≤ N) (hSA : S ⊓ A = ⊥) (hcard : Nat.card S * Nat.card A = Nat.card N) :
    LinearIndependent F (fun s : S => (s : V ≃ₗ[F] V) u₁) ∧
      Submodule.span F (Set.range fun s : S => (s : V ≃ₗ[F] V) u₁) = ⊤ := by
  choose χ₁ hχ₁ using hAu
  have hχ₁0 : ∀ a (ha : a ∈ A), χ₁ a ha ≠ 0 := by
    intro a ha h0
    have := hχ₁ a ha
    rw [h0, zero_smul] at this
    exact hu₁ (a.injective (this.trans (map_zero a).symm))
  constructor
  · refine symp_linearIndependent_of_char (fun a : A => ((a : V ≃ₗ[F] V) : V →ₗ[F] V))
      (fun i j => LinearMap.ext fun v => congrArg (fun g : V ≃ₗ[F] V => g v)
        (hAab i i.2 j j.2))
      (fun (s : S) (a : A) => scalarHom (⟨⁅(s : V ≃ₗ[F] V)⁻¹, (a : V ≃ₗ[F] V)⁆,
        hset.comm _ (N.inv_mem (hSN s.2)) a (hAN a.2)⟩ : scalarSubgroup F V) * χ₁ a a.2)
      ?_ _ (fun s h0 => hu₁ ((s : V ≃ₗ[F] V).injective (h0.trans (map_zero _).symm)))
      (fun s a => symp_apply_translate hset (hSN s.2) (hAN a.2) (hχ₁ a a.2))
    intro s s' h
    have h1 : ∀ a : A, ⁅(s : V ≃ₗ[F] V)⁻¹, (a : V ≃ₗ[F] V)⁆ =
        ⁅(s' : V ≃ₗ[F] V)⁻¹, (a : V ≃ₗ[F] V)⁆ := by
      intro a
      have := congrFun h a
      have := mul_right_cancel₀ (hχ₁0 a a.2) this
      exact congrArg Subtype.val (scalarHom_injective this)
    have hmem : (s' : V ≃ₗ[F] V) * (s : V ≃ₗ[F] V)⁻¹ ∈ S ⊓ A := by
      refine ⟨S.mul_mem s'.2 (S.inv_mem s.2), hAself _ (N.mul_mem (hSN s'.2)
        (N.inv_mem (hSN s.2))) fun a ha => ?_⟩
      have e := h1 ⟨a, ha⟩
      simp only [commutatorElement_def] at e
      have e2 : (s : V ≃ₗ[F] V)⁻¹ * a * s = (s' : V ≃ₗ[F] V)⁻¹ * a * s' := by
        have := congrArg (· * a) e
        simpa using this
      calc a * ((s' : V ≃ₗ[F] V) * (s : V ≃ₗ[F] V)⁻¹)
          = s' * ((s' : V ≃ₗ[F] V)⁻¹ * a * s') * (s : V ≃ₗ[F] V)⁻¹ := by group
        _ = s' * ((s : V ≃ₗ[F] V)⁻¹ * a * s) * (s : V ≃ₗ[F] V)⁻¹ := by rw [e2]
        _ = (s' : V ≃ₗ[F] V) * (s : V ≃ₗ[F] V)⁻¹ * a := by group
    rw [hSA, Subgroup.mem_bot, mul_inv_eq_one] at hmem
    exact (Subtype.ext hmem).symm
  · set U := Submodule.span F (Set.range fun s : S => (s : V ≃ₗ[F] V) u₁)
    have hinv : IsInvariantLin N U := by
      intro g hg
      obtain ⟨s', hs', a', ha', rfl⟩ := symp_exists_mul_of_card hSN hAN hSA hcard hg
      have hle : U ≤ U.comap ((s' * a' : V ≃ₗ[F] V) : V →ₗ[F] V) := by
        rw [Submodule.span_le]
        rintro _ ⟨s, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe]
        change s' (a' ((s : V ≃ₗ[F] V) u₁)) ∈ U
        rw [symp_apply_translate hset (hSN s.2) (hAN ha') (hχ₁ a' ha'), map_smul]
        refine U.smul_mem _ (Submodule.subset_span ⟨⟨s' * s, S.mul_mem hs' s.2⟩, rfl⟩)
      exact fun v hv => hle hv
    rcases hirr.2 U hinv with h | h
    · exfalso
      have : u₁ ∈ U := Submodule.subset_span ⟨1, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact hu₁ this
    · exact h

/-- **[HP16, Theorem 5.4]: the monomial model.** For a self-centralizing abelian `Z ≤ A ≤ N`
with a common eigenvector `u₁` and a complement `S` of `A` in `N`, some linear isomorphism
`e : V ≃ (𝔽_r^k → F)` conjugates `N` onto `monoN F 𝔽_r^k`. -/
theorem exists_monoN_conj_of_lagrangian {N : Subgroup (V ≃ₗ[F] V)} {r : ℕ}
    (hset : SympSetting (scalarSubgroup F V) N r) (hirr : IsIrreducibleLin N)
    {A S : Subgroup (V ≃ₗ[F] V)} (hZA : scalarSubgroup F V ≤ A) (hAN : A ≤ N)
    (hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hAself : ∀ x ∈ N, (∀ a ∈ A, a * x = x * a) → x ∈ A)
    {u₁ : V} (hu₁ : u₁ ≠ 0) (hAu : ∀ a ∈ A, ∃ c : F, a u₁ = c • u₁)
    (hSN : S ≤ N) (hSA : S ⊓ A = ⊥) (hcard : Nat.card S * Nat.card A = Nat.card N) :
    ∃ k : ℕ, ∃ e : V ≃ₗ[F] ((Fin k → ZMod r) → F),
      ∀ g, g ∈ N ↔ conjEquiv e g ∈ monoN F (Fin k → ZMod r) := by
  classical
  have hr0 : NeZero r := ⟨hset.prime.ne_zero⟩
  obtain ⟨hli, hsp⟩ := symp_basis_of_lagrangian hset hirr hAN hAab hAself hu₁ hAu hSN hSA hcard
  have hSZ : S ⊓ scalarSubgroup F V = ⊥ := eq_bot_iff.mpr fun x hx => by
    rw [← hSA]
    exact ⟨hx.1, hZA hx.2⟩
  let _ : CommGroup S := { (inferInstance : Group S) with
    mul_comm := fun s t => Subtype.ext (hset.comm_of_inf_eq_bot hSN hSZ s.2 t.2) }
  obtain ⟨k, ⟨φ⟩⟩ := symp_exists_addEquiv_pi (W := Additive S) hset.prime (fun x => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact Subtype.ext (by
      rw [Subgroup.coe_pow]
      exact hset.pow_eq_one_of_inf_eq_bot hSN hSZ (Additive.toMul x).2))
  set W := Fin k → ZMod r
  let ψe : W ≃ S := φ.symm.toEquiv.trans Additive.toMul
  have hψmul : ∀ w w', ψe (w + w') = ψe w * ψe w' := fun w w' => by
    simp [ψe, map_add, toMul_add]
  have hψ0 : ψe 0 = 1 := by simp [ψe]
  have hcomm_S : ∀ s t : S, (s : V ≃ₗ[F] V) * t = t * s := fun s t =>
    hset.comm_of_inf_eq_bot hSN hSZ s.2 t.2
  let b : Basis S F V := Basis.mk hli hsp.ge
  let e : V ≃ₗ[F] (W → F) := b.equivFun.trans (LinearEquiv.funCongrLeft F F ψe)
  have he : ∀ w, e (((ψe w : S) : V ≃ₗ[F] V) u₁) = Pi.single w 1 := by
    intro w
    have hb : b (ψe w) = ((ψe w : S) : V ≃ₗ[F] V) u₁ := Basis.mk_apply _ _ _
    funext v
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply, ← hb,
      Basis.equivFun_self, LinearMap.funLeft_apply]
    simp only [Pi.single_apply, ψe.injective.eq_iff]
    exact if_congr eq_comm rfl rfl
  have hes : ∀ w, e.symm (Pi.single w 1) = ((ψe w : S) : V ≃ₗ[F] V) u₁ := fun w => by
    rw [← he, LinearEquiv.symm_apply_apply]
  -- the characters `χa a` of `W`
  have hκmem : ∀ (a : A) (w : W), ⁅((ψe w : S) : V ≃ₗ[F] V)⁻¹, (a : V ≃ₗ[F] V)⁆ ∈
      scalarSubgroup F V := fun a w => hset.comm _ (N.inv_mem (hSN (ψe w).2)) a (hAN a.2)
  let κ : A → W → F := fun a w => scalarHom (⟨_, hκmem a w⟩ : scalarSubgroup F V)
  let χa : A → AddChar W F := fun a =>
    { toFun := κ a
      map_zero_eq_one' := by
        simp only [κ]
        rw [← map_one (scalarHom (F := F) (V := V))]
        congr 1
        ext1
        simp [hψ0]
      map_add_eq_mul' := fun w w' => by
        simp only [κ]
        rw [← map_mul (scalarHom (F := F) (V := V))]
        congr 1
        ext1
        have h1 : ((ψe (w + w') : S) : V ≃ₗ[F] V)⁻¹ =
            ((ψe w : S) : V ≃ₗ[F] V)⁻¹ * ((ψe w' : S) : V ≃ₗ[F] V)⁻¹ := by
          rw [hψmul, Subgroup.coe_mul, mul_inv_rev]
          have := hcomm_S (ψe w)⁻¹ (ψe w')⁻¹
          simpa using this.symm
        simp only [Subgroup.coe_mul]
        rw [h1, symp_commutator_mul_left (hset.central _ (hκmem a w') _)]
        exact hset.central _ (hκmem a w) _ }
  have hχa : ∀ a w, χa a w = κ a w := fun _ _ => rfl
  -- the action of `s₀ a` in the new coordinates
  have hact : ∀ (a₀ : W) (a : A) (c₁ : F), (a : V ≃ₗ[F] V) u₁ = c₁ • u₁ → ∀ w,
      conjEquiv e (((ψe a₀ : S) : V ≃ₗ[F] V) * a) (Pi.single w 1) =
        Pi.single (w + a₀) (c₁ * χa a (-a₀) * χa a (w + a₀)) := by
    intro a₀ a c₁ hc₁ w
    rw [conjEquiv_apply, hes]
    change e (((ψe a₀ : S) : V ≃ₗ[F] V) ((a : V ≃ₗ[F] V) (((ψe w : S) : V ≃ₗ[F] V) u₁))) = _
    rw [symp_apply_translate hset (hSN (ψe w).2) (hAN a.2) hc₁, map_smul]
    have h2 : ((ψe a₀ : S) : V ≃ₗ[F] V) (((ψe w : S) : V ≃ₗ[F] V) u₁) =
        ((ψe (w + a₀) : S) : V ≃ₗ[F] V) u₁ := by
      rw [add_comm, hψmul]
      rfl
    rw [h2, map_smul, he, ← Pi.single_smul, smul_eq_mul, mul_one, mul_assoc,
      ← AddChar.map_add_eq_mul, neg_add_cancel_comm_assoc]
    rw [hχa, mul_comm]
  have hmono : ∀ (a₀ : W) (a : A) (c₁ : F), c₁ ≠ 0 → (a : V ≃ₗ[F] V) u₁ = c₁ • u₁ →
      conjEquiv e (((ψe a₀ : S) : V ≃ₗ[F] V) * a) ∈ monoN F W := by
    intro a₀ a c₁ hc₁0 hc₁
    refine ⟨c₁ * χa a (-a₀), mul_ne_zero hc₁0 (AddChar.val_isUnit _ _).ne_zero, χa a, a₀,
      monoN_form_of_apply_single fun w => ?_⟩
    rw [hact a₀ a c₁ hc₁ w]
  have hc0 : ∀ a ∈ A, ∀ c : F, a u₁ = c • u₁ → c ≠ 0 := by
    intro a _ c hc h0
    rw [h0, zero_smul] at hc
    exact hu₁ (a.injective (hc.trans (map_zero a).symm))
  -- every character of `W` is some `χa a`
  have hsurj : ∀ χ : AddChar W F, ∃ a : A, χa a = χ := by
    let Ψ : A → AddChar W F := χa
    have hfib : ∀ a a' : A, Ψ a = Ψ a' →
        ((a : V ≃ₗ[F] V)⁻¹ * a') ∈ A ⊓ Subgroup.centralizer (S : Set (V ≃ₗ[F] V)) := by
      intro a a' h
      refine ⟨A.mul_mem (A.inv_mem a.2) a'.2, Subgroup.mem_centralizer_iff.mpr ?_⟩
      intro t ht
      obtain ⟨w, hw⟩ := ψe.surjective ⟨t, ht⟩
      have h1 : κ a w = κ a' w := congrArg (fun χ : AddChar W F => χ w) h
      have e1 := congrArg Subtype.val (scalarHom_injective h1)
      simp only [hw] at e1
      simp only [commutatorElement_def, inv_inv] at e1
      have e2 : (a : V ≃ₗ[F] V) * t * (a : V ≃ₗ[F] V)⁻¹ =
          (a' : V ≃ₗ[F] V) * t * (a' : V ≃ₗ[F] V)⁻¹ := by
        calc (a : V ≃ₗ[F] V) * t * (a : V ≃ₗ[F] V)⁻¹
            = t * (t⁻¹ * a * t * (a : V ≃ₗ[F] V)⁻¹) := by group
          _ = t * (t⁻¹ * a' * t * (a' : V ≃ₗ[F] V)⁻¹) := by rw [e1]
          _ = (a' : V ≃ₗ[F] V) * t * (a' : V ≃ₗ[F] V)⁻¹ := by group
      calc t * ((a : V ≃ₗ[F] V)⁻¹ * a')
          = (a : V ≃ₗ[F] V)⁻¹ * ((a : V ≃ₗ[F] V) * t * (a : V ≃ₗ[F] V)⁻¹) * a' := by group
        _ = (a : V ≃ₗ[F] V)⁻¹ * ((a' : V ≃ₗ[F] V) * t * (a' : V ≃ₗ[F] V)⁻¹) * a' := by
            rw [e2]
        _ = (a : V ≃ₗ[F] V)⁻¹ * a' * t := by group
    have : Fintype A := Fintype.ofFinite _
    have : Finite (AddChar W F) :=
      Finite.of_injective (fun χ : AddChar W F => (χ : W → F)) DFunLike.coe_injective
    have : Fintype (AddChar W F) := Fintype.ofFinite _
    set KA := A ⊓ Subgroup.centralizer (S : Set (V ≃ₗ[F] V))
    have : Fintype KA := Fintype.ofFinite _
    have hA : Nat.card A ≤ Nat.card KA * (Finset.univ.image Ψ).card := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_le_mul_card_image (f := Ψ) Finset.univ (Fintype.card KA) ?_
      intro y hy
      obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp hy
      have hcard' : (Finset.univ.map (Function.Embedding.subtype (· ∈ KA))).card =
          Fintype.card KA := by
        rw [Finset.card_map, Finset.card_univ]
      rw [← hcard']
      refine Finset.card_le_card_of_injOn (fun a : A => (a₀ : V ≃ₗ[F] V)⁻¹ * a) ?_ ?_
      · intro a ha
        have ha' : Ψ a = Ψ a₀ := (Finset.mem_filter.mp ha).2
        exact Finset.mem_map.mpr ⟨⟨_, hfib a₀ a ha'.symm⟩, Finset.mem_univ _, rfl⟩
      · intro a _ a' _ h
        exact Subtype.ext (mul_left_cancel h)
    have hpair := pairing_card_le hset.central scalarHom_injective (A := S) (B := A)
      fun s hs a ha => hset.comm s (hSN hs) a (hAN ha)
    have hSCA : S ⊓ Subgroup.centralizer (A : Set (V ≃ₗ[F] V)) = ⊥ :=
      eq_bot_iff.mpr fun x hx => by
        rw [← hSA]
        exact ⟨hx.1, hAself x (hSN hx.1) fun a ha =>
          Subgroup.mem_centralizer_iff.mp hx.2 a ha⟩
    rw [hSCA, Subgroup.card_bot, mul_one] at hpair
    have hKpos : 0 < Nat.card KA := Nat.card_pos
    have hSim : Nat.card S ≤ (Finset.univ.image Ψ).card := by
      have := hpair.trans hA
      rw [mul_comm (Nat.card KA)] at this
      exact Nat.le_of_mul_le_mul_right this hKpos
    have hchar : Fintype.card (AddChar W F) ≤ Nat.card S := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr AddChar.toMonoidHomEquiv,
        ← Nat.card_congr ψe]
      exact (natCard_monoidHom_le _ F).trans (Nat.card_congr Multiplicative.ofAdd.symm).le
    have himage : Finset.univ.image Ψ = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (hchar.trans hSim))
    intro χ
    have hχ : χ ∈ Finset.univ.image Ψ := himage ▸ Finset.mem_univ χ
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hχ
    exact ⟨a, ha⟩
  refine ⟨k, e, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · obtain ⟨s₀, hs₀, a, ha, rfl⟩ := symp_exists_mul_of_card hSN hAN hSA hcard hg
    obtain ⟨c₁, hc₁⟩ := hAu a ha
    have hs₀' : ((ψe (ψe.symm ⟨s₀, hs₀⟩) : S) : V ≃ₗ[F] V) = s₀ := by
      rw [Equiv.apply_symm_apply]
    have := hmono (ψe.symm ⟨s₀, hs₀⟩) ⟨a, ha⟩ c₁ (hc0 a ha c₁ hc₁) hc₁
    rwa [hs₀'] at this
  · obtain ⟨c, hc, χ, a₀, hform⟩ := hg
    obtain ⟨a, rfl⟩ := hsurj χ
    obtain ⟨c₁, hc₁⟩ := hAu a a.2
    have hc₁0 := hc0 a a.2 c₁ hc₁
    have hd : c₁ * χa a (-a₀) ≠ 0 := mul_ne_zero hc₁0 (AddChar.val_isUnit _ _).ne_zero
    set z : V ≃ₗ[F] V := symp_smulEquiv (c / (c₁ * χa a (-a₀))) (div_ne_zero hc hd)
    have hz : z ∈ scalarSubgroup F V := symp_smulEquiv_mem _
    set g₀ := z * (((ψe a₀ : S) : V ≃ₗ[F] V) * a)
    have hg₀ : g₀ ∈ N := N.mul_mem (hset.le hz) (N.mul_mem (hSN (ψe a₀).2) (hAN a.2))
    have heq : conjEquiv e g₀ = conjEquiv e g := by
      refine LinearEquiv.ext fun f => funext fun v => ?_
      rw [hform, map_mul]
      change (conjEquiv e z) (conjEquiv e (((ψe a₀ : S) : V ≃ₗ[F] V) * a) f) v = _
      rw [conjEquiv_apply, symp_smulEquiv_apply, map_smul, LinearEquiv.apply_symm_apply,
        Pi.smul_apply, smul_eq_mul,
        monoN_form_of_apply_single (hact a₀ a c₁ hc₁) f v]
      have hχ0 : χa a (-a₀) ≠ 0 := (AddChar.val_isUnit _ _).ne_zero
      field_simp
    rw [← (conjEquiv e).injective heq]
    exact hg₀

end MonoBasis

end ShortestVectorLIP.HM16
