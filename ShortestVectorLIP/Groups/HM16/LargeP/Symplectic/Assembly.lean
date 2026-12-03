import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Interface
import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Structure
import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.OddR

/-!
# [HM16, §8]: assembly of the symplectic case (M5, WS5)

`SymplecticBaseTwo` (the interface of `Interface.lean`) from two remaining inputs, both about
`r = 2`:

* `MonoBaseTwoTwo`: the normalizer of the monomial model `monoN F 𝔽₂^k` (`k ≥ 2`) has a base of
  size two ([HP16, Theorems 5.8, 5.9(3), 5.12]);
* `SympCaseTwoNonsquare`: the case `r = 2` with `-1` not a square in `F` (`q ≡ 3 mod 4`), where
  `N` is monomial or of type `D₈^{k-1} ∘ Q₈` ([HP16, Theorems 5.13, 5.14]; review §B.1, §B.5).

The proof (`symplecticBaseTwo_of`): if `dim V ≤ 2`, any spanning pair is a base; otherwise
`N ≠ Z`, `N` is nonabelian and in the symplectic setting (`sympSetting_of_hyps`). For `r` odd or
`-1` a square, `N` is conjugate to the monomial model (`exists_monoN_conj_caseM`), whose
normalizer has a base of size two (`monoBaseTwo_oddR` for odd `r`, `MonoBaseTwoTwo` for
`r = 2`); the base is transported back (`exists_isBaseLin_of_monoN_conj`).

## References

* [HM16] Z. Halasi, A. Maróti, *The minimal base size for a p-solvable linear group*,
  Proc. Amer. Math. Soc. 144 (2016), 3231–3242; arXiv:1310.5454v3, §8.
* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

open Module

/-- **[HP16, Theorems 5.8, 5.9(3), 5.12]** (`r = 2`, monomial `N`): for every finite field of
characteristic at least `5` and `k ≥ 2`, the normalizer of `monoN F 𝔽₂^k` has a base of size
two. -/
def MonoBaseTwoTwo : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], 5 ≤ ringChar F → ∀ k : ℕ, 2 ≤ k →
    MonoBaseTwo F (Fin k → ZMod 2)

/-- **The case `r = 2`, `q ≡ 3 mod 4`** ([HP16, §5.2, Theorems 5.13, 5.14]): `-1` is not a
square in `F`, `N` is in the symplectic setting with `r = 2`, irreducible on `V` of dimension at
least `3`, and normalized by `G`; then `G` has a base of size two. -/
def SympCaseTwoNonsquare : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], 5 ≤ ringChar F → ¬ (∃ μ : F, μ ^ 2 = -1) →
    ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (G N : Subgroup (V ≃ₗ[F] V)), (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) →
      IsIrreducibleLin N → SympSetting (scalarSubgroup F V) N 2 → 3 ≤ finrank F V →
        ∃ v : Fin 2 → V, IsBaseLin G v

section Assembly

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A spanning family is a base. -/
theorem isBaseLin_of_span_eq_top {G : Subgroup (V ≃ₗ[F] V)} {k : ℕ} {v : Fin k → V}
    (hv : Submodule.span F (Set.range v) = ⊤) : IsBaseLin G v := by
  intro g _ hg
  have : (g : V →ₗ[F] V) = LinearMap.id := LinearMap.ext_on_range hv fun i => hg i
  exact LinearEquiv.ext fun x => congrArg (fun f : V →ₗ[F] V => f x) this

/-- In dimension at most `2` every group has a base of size two. -/
theorem exists_isBaseLin_of_finrank_le_two [FiniteDimensional F V] (G : Subgroup (V ≃ₗ[F] V))
    (h : finrank F V ≤ 2) : ∃ v : Fin 2 → V, IsBaseLin G v := by
  let b := Module.finBasis F V
  refine ⟨fun i => if hi : (i : ℕ) < finrank F V then b ⟨i, hi⟩ else 0,
    isBaseLin_of_span_eq_top (eq_top_iff.mpr ?_)⟩
  rw [← b.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine Submodule.subset_span ⟨⟨j, by omega⟩, ?_⟩
  simp only [Fin.is_lt, dite_true]

/-- **Transport of a base** along a conjugation of `N` onto `monoN F W`. -/
theorem exists_isBaseLin_of_monoN_conj {W : Type*} [AddCommGroup W]
    {G N : Subgroup (V ≃ₗ[F] V)} (hnorm : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N)
    (e : V ≃ₗ[F] (W → F)) (he : ∀ g, g ∈ N ↔ conjEquiv e g ∈ monoN F W)
    (hb : MonoBaseTwo F W) : ∃ v : Fin 2 → V, IsBaseLin G v := by
  obtain ⟨x, y, hxy⟩ := hb
  refine ⟨![e.symm x, e.symm y], fun g hg hfix => ?_⟩
  have hn : ∀ h ∈ monoN F W, conjEquiv e g * h * (conjEquiv e g)⁻¹ ∈ monoN F W := by
    intro h hh
    obtain ⟨n, rfl⟩ := (conjEquiv e).surjective h
    have hnN : n ∈ N := (he n).mpr hh
    rw [← map_inv, ← map_mul, ← map_mul]
    exact (he _).mp (hnorm g hg n hnN)
  have hx : conjEquiv e g x = x := by
    rw [conjEquiv_apply]
    have := hfix 0
    simp only [Matrix.cons_val_zero] at this
    rw [this, LinearEquiv.apply_symm_apply]
  have hy : conjEquiv e g y = y := by
    rw [conjEquiv_apply]
    have := hfix 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
    rw [this, LinearEquiv.apply_symm_apply]
  have h1 := hxy _ hn hx hy
  exact (conjEquiv e).injective (h1.trans (map_one _).symm)

/-- `|F| ≥ 7` when `char F ≥ 5` and `F` contains a primitive `r`-th root of unity for an odd
prime `r`. -/
theorem symp_seven_le_card [Fintype F] (h5 : 5 ≤ ringChar F) {r : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) {ζ : F} (hζ : IsPrimitiveRoot ζ r) : 7 ≤ Fintype.card F := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hr.ne_zero
  have hdvd : r ∣ Fintype.card F - 1 := hζ.dvd_of_pow_eq_one _
    (FiniteField.pow_card_sub_one_eq_one ζ hζ0)
  obtain ⟨n, hp, hq⟩ := FiniteField.card F (ringChar F)
  have hpq : ringChar F ∣ Fintype.card F := by
    rw [hq]
    exact dvd_pow_self _ n.ne_zero
  have hq5 : 5 ≤ Fintype.card F := le_trans h5 (Nat.le_of_dvd Fintype.card_pos hpq)
  by_contra hlt
  push Not at hlt
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    omega
  interval_cases h : Fintype.card F
  · have := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases r
    · norm_num at hdvd
    · exact absurd hr (by norm_num)
  · have := Nat.le_of_dvd (by norm_num) hpq
    interval_cases (ringChar F)
    · norm_num at hpq
    · exact absurd hp (by norm_num)

/-- If every linear map commutes with `N = Z`, then `dim V ≤ 1`. -/
theorem symp_finrank_le_one_of_scalar [FiniteDimensional F V]
    (hcomm : ∀ f : V →ₗ[F] V, ∃ c : F, ∀ v, f v = c • v) : finrank F V ≤ 1 := by
  by_contra h
  push Not at h
  let b := Module.finBasis F V
  let i₀ : Fin (finrank F V) := ⟨0, by omega⟩
  let i₁ : Fin (finrank F V) := ⟨1, h⟩
  obtain ⟨c, hc⟩ := hcomm (LinearMap.smulRight (b.coord i₀) (b i₁))
  have := congrArg (b.coord i₁) (hc (b i₀))
  simp only [LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_eq_same, one_smul, map_smul, smul_eq_mul] at this
  rw [Finsupp.single_eq_of_ne (by simp [i₀, i₁]), mul_zero] at this
  exact one_ne_zero this

end Assembly

/-- **[HM16, §8] for solvable groups, `q ≥ 5`**, from the two remaining `r = 2` inputs. -/
theorem symplecticBaseTwo_of (h2 : MonoBaseTwoTwo) (hns : SympCaseTwoNonsquare) :
    SymplecticBaseTwo := by
  intro F _ _ h5 V _ _ _ G N hG hNG hZN hnorm hmin hirr hcomm
  classical
  have : Nontrivial V := hirr.1
  rcases Nat.lt_or_ge (finrank F V) 3 with hd | hd
  · exact exists_isBaseLin_of_finrank_le_two G (by omega)
  have hne : N ≠ scalarSubgroup F V := by
    intro hN
    have := symp_finrank_le_one_of_scalar (V := V) fun f => hcomm f fun x hx v => by
      rw [hN] at hx
      obtain ⟨c, hc⟩ := hx
      rw [hc, map_smul, hc]
    omega
  obtain ⟨r, hset⟩ := sympSetting_of_hyps hG hNG hZN hnorm hmin hcomm hne
  have hnab : ∃ x ∈ N, ∃ y ∈ N, x * y ≠ y * x := by
    by_contra h
    push Not at h
    exact hne (le_antisymm (fun x hx => hset.center x hx fun y hy => h x hx y hy) hZN)
  have hr := hset.prime
  have hfact := Fact.mk hr
  by_cases hsq : r ≠ 2 ∨ ∃ μ : F, μ ^ 2 = -1
  · obtain ⟨k, e, he⟩ := exists_monoN_conj_caseM hset hnorm hmin hirr hnab hsq
    refine exists_isBaseLin_of_monoN_conj hnorm e he ?_
    have hdim : finrank F V = r ^ k := by
      have : NeZero r := ⟨hr.ne_zero⟩
      rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, symp_card_pi]
    by_cases hr2 : r = 2
    · subst hr2
      refine h2 F h5 k ?_
      by_contra hk
      push Not at hk
      interval_cases k <;> simp at hdim <;> omega
    · obtain ⟨ζ, hζ⟩ := symp_exists_primitiveRoot hset hnab
      have hk : 1 ≤ k := by
        by_contra hk
        push Not at hk
        interval_cases k
        simp at hdim
        omega
      exact monoBaseTwo_oddR hr2 hζ hk (symp_seven_le_card h5 hr hr2 hζ)
  · push Not at hsq
    obtain ⟨rfl, hμ⟩ := hsq
    exact hns F h5 (fun ⟨μ, h⟩ => hμ μ h) V G N hnorm hirr hset hd

end ShortestVectorLIP.HM16
