import ShortestVectorLIP.Groups.Degree.Lifting
import ShortestVectorLIP.Groups.Degree.PrimeOrder
import ShortestVectorLIP.Groups.HM16.Defs
import ShortestVectorLIP.Groups.Fitting.Defs

/-!
# The predicate `DegreeBound` and its transport (M10 data plan, toolkit T8)

`DegreeBound X R` (`docs/notes/M10-data-plan.md`, §1.1): every faithful irreducible complex
representation of every perfect central extension of `X` has dimension at least `R`. (The plan
states it for all faithful representations; only irreducible ones are needed by (CF), and the
center lemma T4 uses irreducibility, so the predicate assumes it.)

## Main results

* `DegreeBound.mono`, `DegreeBound.of_mulEquiv`, `degreeBound_congr`: monotonicity and
  transport along `X ≃* X'` (covers of `X` are covers of `X'`).
* `DegreeBound.le_finrank_of_quasisimple`: the form used for (CF): a quasisimple `L` with
  `L ⧸ Z(L) ≃* X` and a faithful irreducible `ρ : L →* (W ≃ₗ[ℂ] W)` has `R ≤ dim W`;
  `DegreeBound.le_of_quasisimple_GL` for `ρ : L →* GL (Fin d) ℂ` with the irreducibility
  hypothesis of `TheoremE.CFInput`.
* `le_finrank_of_conj_eq_pow_of_cover`: a PN certificate in `X` (`g` of prime order `p`,
  `h * g * h⁻¹ = g ^ k`) bounds the degree of every faithful representation of every central
  extension of `X` whose kernel has order prime to `p` (toolkit T0 + T5).

## References

* `docs/notes/M10-data-plan.md`, §1.1, §2 (T8), §7 (assembly).
-/

namespace ShortestVectorLIP.Degree

open Module

/-- **`DegreeBound X R`**: every faithful irreducible complex representation of every finite
perfect central extension `π : L →* X` of `X` has dimension at least `R`. -/
def DegreeBound (X : Type*) [Group X] (R : ℕ) : Prop :=
  ∀ (L : Type) [Group L] [Finite L] [Group.IsPerfect L] (π : L →* X),
    Function.Surjective π → π.ker ≤ Subgroup.center L →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (ρ : L →* (W ≃ₗ[ℂ] W)), Function.Injective ρ → HM16.IsIrreducibleLin ρ.range →
      R ≤ finrank ℂ W

variable {X X' : Type*} [Group X] [Group X']

/-- `DegreeBound` is monotone in the bound. -/
theorem DegreeBound.mono {R R' : ℕ} (h : DegreeBound X R) (hR : R' ≤ R) : DegreeBound X R' :=
  fun L _ _ _ π hπ hker W _ _ _ ρ hρ hirr => hR.trans (h L π hπ hker W ρ hρ hirr)

/-- **Transport along an isomorphism** (toolkit T8): a central extension of `X'` composed with
`X' ≃* X` is a central extension of `X` with the same kernel. -/
theorem DegreeBound.of_mulEquiv {R : ℕ} (h : DegreeBound X R) (e : X ≃* X') :
    DegreeBound X' R := by
  intro L _ _ _ π hπ hker W _ _ _ ρ hρ hirr
  refine h L (e.symm.toMonoidHom.comp π) (e.symm.surjective.comp hπ) ?_ W ρ hρ hirr
  intro x hx
  apply hker
  rw [MonoidHom.mem_ker] at hx ⊢
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff] at hx
  exact hx

/-- `DegreeBound` depends only on the isomorphism type. -/
theorem degreeBound_congr {R : ℕ} (e : X ≃* X') : DegreeBound X R ↔ DegreeBound X' R :=
  ⟨fun h => h.of_mulEquiv e, fun h => h.of_mulEquiv e.symm⟩

/-- **The form used for (CF)**: if `L` is quasisimple and `L ⧸ Z(L) ≃* X`, every faithful
irreducible complex representation of `L` has dimension at least `R`. -/
theorem DegreeBound.le_finrank_of_quasisimple {R : ℕ} (h : DegreeBound X R) {L : Type}
    [Group L] [Finite L] (hL : IsQuasisimple L) (e : L ⧸ Subgroup.center L ≃* X) {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W))
    (hρ : Function.Injective ρ) (hirr : HM16.IsIrreducibleLin ρ.range) :
    R ≤ finrank ℂ W := by
  have : Group.IsPerfect L := hL.isPerfect
  refine h L (e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center L)))
    (e.surjective.comp (QuotientGroup.mk'_surjective _)) ?_ W ρ hρ hirr
  intro x hx
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
  exact hx

/-- **The form used for (CF), matrix version**: for `ρ : L →* GL (Fin d) ℂ` injective with
`HM16.mapGL ρ.range` irreducible (the hypotheses of `TheoremE.CFInput`), `R ≤ d`. -/
theorem DegreeBound.le_of_quasisimple_GL {R : ℕ} (h : DegreeBound X R) {L : Type} [Group L]
    [Finite L] (hL : IsQuasisimple L) (e : L ⧸ Subgroup.center L ≃* X) {d : ℕ}
    (ρ : L →* GL (Fin d) ℂ) (hρ : Function.Injective ρ)
    (hirr : HM16.IsIrreducibleLin (HM16.mapGL ρ.range)) : R ≤ d := by
  have key := h.le_finrank_of_quasisimple hL e ((HM16.glEquiv (Fin d) ℂ).toMonoidHom.comp ρ)
    ((HM16.glEquiv (Fin d) ℂ).injective.comp hρ) (by
      rw [MonoidHom.range_comp]
      exact hirr)
  rwa [Module.finrank_fin_fun] at key

/-- **A PN certificate in `X` bounds the covers of order prime to `p`** (toolkit T0 + T5): let
`π : L →* X` be a central extension of a finite group with kernel of order prime to `p`, `g ∈ X`
of prime order `p`, and `h * g * h⁻¹ = g ^ k` in `X`. Then every faithful representation of `L`
has dimension at least `orderOf (k : ZMod p)`. -/
theorem le_finrank_of_conj_eq_pow_of_cover {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] [IsAlgClosed K] [CharZero K] [FiniteDimensional K W] {L : Type*} [Group L]
    [Finite L] {π : L →* X} {p : ℕ} [hp : Fact p.Prime] (hπ : IsCoprimeCentralExt π p)
    (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) {g h : X} (hg : orderOf g = p)
    {k : ℕ} (hk : h * g * h⁻¹ = g ^ k) : orderOf (k : ZMod p) ≤ finrank K W := by
  have hgp : IsPElement p g := ⟨1, by rw [pow_one, ← hg, pow_orderOf_eq_one]⟩
  obtain ⟨h', rfl⟩ := hπ.surjective h
  refine le_finrank_of_conj_eq_pow_of_injective ρ hρ (g := pLift π p g) (h := h') (k := k)
    (by rw [orderOf_pLift hπ hgp, hg]) ?_
  rw [← pLift_conj hπ hgp h', hk, pLift_pow hπ hgp]

end ShortestVectorLIP.Degree
