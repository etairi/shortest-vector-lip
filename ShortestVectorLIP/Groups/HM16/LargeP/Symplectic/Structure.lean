import ShortestVectorLIP.Groups.HM16.LargeP.Symplectic.Basis

/-!
# [HM16, §8]: the structure of a group of symplectic type (M5, WS5)

Assembles `Theta.lean`, `Setup.lean` and `Basis.lean`: in the setting of `SymplecticBaseTwo`
with `N ≠ Z`, when `r` is odd or `-1` is a square in `F`, some linear isomorphism
`e : V ≃ (𝔽_r^k → F)` conjugates `N` onto the monomial model `monoN F 𝔽_r^k`, and `F` contains
a primitive `r`-th root of unity (`exists_monoN_conj_caseM`). The remaining case `r = 2`,
`q ≡ 3 mod 4` (where `N` may be non-monomial, [HP16, Definition 5.2]) is treated separately.

## References

* [HP16] Z. Halasi, K. Podoski, *Every coprime linear group admits a base of size two*,
  Trans. Amer. Math. Soc. 368 (2016), 5857–5887; arXiv:1212.0199v2, §5.
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement

section CaseM

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

omit [Fintype F] [FiniteDimensional F V] in
/-- A noncentral commutator gives a primitive `r`-th root of unity in `F`. -/
theorem symp_exists_primitiveRoot [Nontrivial V] {N : Subgroup (V ≃ₗ[F] V)} {r : ℕ}
    (hset : SympSetting (scalarSubgroup F V) N r) (hnab : ∃ x ∈ N, ∃ y ∈ N, x * y ≠ y * x) :
    ∃ ζ : F, IsPrimitiveRoot ζ r := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnab
  have hc := hset.comm x hx y hy
  have hcr : ⁅x, y⁆ ^ r = 1 := by
    rw [← commutator_pow_left_eq (hset.central _ hc x) r, commutatorElement_def,
      ← hset.central _ (hset.pow x hx) y]
    group
  have hc1 : ⁅x, y⁆ ≠ 1 := fun h => hxy (commutatorElement_eq_one_iff_mul_comm.mp h)
  have := Fact.mk hset.prime
  refine ⟨scalarHom (⟨⁅x, y⁆, hc⟩ : scalarSubgroup F V), IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  refine orderOf_eq_prime ?_ ?_
  · rw [← map_pow]
    have : (⟨⁅x, y⁆, hc⟩ : scalarSubgroup F V) ^ r = 1 := Subtype.ext (by simpa using hcr)
    rw [this, map_one]
  · rw [← map_one (scalarHom (F := F) (V := V))]
    intro h
    exact hc1 (congrArg Subtype.val (scalarHom_injective h))

/-- **The monomial case** ([HP16, Theorems 5.4]; review §B.1–B.2): if `N ≠ Z` and `r` is odd
or `-1` is a square in `F`, then `N` is conjugate to the monomial model. -/
theorem exists_monoN_conj_caseM [Nontrivial V] {G N : Subgroup (V ≃ₗ[F] V)} {r : ℕ}
    (hset : SympSetting (scalarSubgroup F V) N r)
    (hnorm : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N)
    (hmin : ∀ M : Subgroup (V ≃ₗ[F] V), scalarSubgroup F V ≤ M → M ≤ N →
      (∀ g ∈ G, ∀ x ∈ M, g * x * g⁻¹ ∈ M) → M = scalarSubgroup F V ∨ M = N)
    (hirr : IsIrreducibleLin N) (hnab : ∃ x ∈ N, ∃ y ∈ N, x * y ≠ y * x)
    (hsq : r ≠ 2 ∨ ∃ μ : F, μ ^ 2 = -1) :
    ∃ k : ℕ, ∃ e : V ≃ₗ[F] ((Fin k → ZMod r) → F),
      ∀ g, g ∈ N ↔ conjEquiv e g ∈ monoN F (Fin k → ZMod r) := by
  set Z := scalarSubgroup F V with hZdef
  have hgood := exists_pow_eq_one_of_theta hset hnorm hmin hnab hsq
  obtain ⟨ζ, hζ⟩ := symp_exists_primitiveRoot hset hnab
  obtain ⟨S₀, ⟨hS₀N, hS₀Z⟩, hmax⟩ := symp_exists_card_max (fun T => T ≤ N ∧ T ⊓ Z = ⊥)
    ⟨bot_le, bot_inf_eq _⟩
  have hn : ∀ s ∈ S₀, ∀ z ∈ Z, s * z * s⁻¹ ∈ Z := fun s _ z hz => by
    rw [hset.central z hz s, mul_inv_cancel_right]
    exact hz
  set A := sympProd S₀ Z hn with hAdef
  have hZA : Z ≤ A := le_sympProd_right hn
  have hAN : A ≤ N := sympProd_le hS₀N hset.le
  have hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    rintro _ ⟨s, hs, z, hz, rfl⟩ _ ⟨t, ht, w, hw, rfl⟩
    have hst := hset.comm_of_inf_eq_bot hS₀N hS₀Z hs ht
    calc s * z * (t * w) = s * t * (z * w) := by
          rw [mul_assoc s, ← mul_assoc z, ← hset.central z hz t]; group
      _ = t * s * (w * z) := by rw [hst, hset.central z hz w]
      _ = t * w * (s * z) := by
          have h' : s * w = w * s := hset.central w hw s
          calc t * s * (w * z) = t * (s * w) * z := by group
            _ = t * (w * s) * z := by rw [h']
            _ = t * w * (s * z) := by group
  have hself : ∀ x ∈ N, (∀ a ∈ A, a * x = x * a) → x ∈ A := fun x hx hxa =>
    hset.mem_of_max hS₀N hS₀Z (fun T hT hTZ => hmax T ⟨hT, hTZ⟩) hn hx
      (fun s hs => hxa s (le_sympProd_left hn hs)) (hgood x hx)
  -- a common eigenvector of `A`
  obtain ⟨u₁, hu₁, hu⟩ := symp_exists_common_eigen (T := (S₀ : Set (V ≃ₗ[F] V)))
    (fun s hs t ht => hset.comm_of_inf_eq_bot hS₀N hS₀Z hs ht) hζ hset.prime.pos
    (fun t ht => hset.pow_eq_one_of_inf_eq_bot hS₀N hS₀Z ht)
  have hAu : ∀ a ∈ A, ∃ c : F, a u₁ = c • u₁ := by
    rintro _ ⟨s, hs, z, hz, rfl⟩
    obtain ⟨c, hc⟩ := hu s hs
    obtain ⟨d, hd⟩ := hz
    refine ⟨d * c, ?_⟩
    change s (z u₁) = _
    rw [hd, map_smul, hc, smul_smul]
  -- a complement of `A`
  obtain ⟨S, hSN, hSA, hcard⟩ := hset.exists_complement scalarHom_injective hZA hAN hself
    (fun S' _ _ x hx hxS hxA => by
      obtain ⟨z, hz, hzx⟩ := hgood x hx
      refine ⟨z * x, N.mul_mem (hset.le hz) hx, fun s hs => ?_, fun s hs a ha he => ?_, hzx⟩
      · rw [← mul_assoc, hset.central z hz s, mul_assoc, hxS s hs, mul_assoc]
      · apply hxA s hs (z⁻¹ * a) (A.mul_mem (hZA (Z.inv_mem hz)) ha)
        rw [← mul_assoc, hset.central z⁻¹ (Z.inv_mem hz) s, mul_assoc, ← he,
          inv_mul_cancel_left])
  exact exists_monoN_conj_of_lagrangian hset hirr hZA hAN hAab hself hu₁ hAu hSN hSA hcard

end CaseM

end ShortestVectorLIP.HM16
