import CFSG.GH74.Generic.GKFCover
import CFSG.RankThree.PerfectCover.HopfFormula
import CFSG.Blueprint.MultiplierDefs
import ShortestVectorLIP.Groups.Degree.Transport

/-!
# Covers and Schur multipliers (M10 data plan §3, work package D1)

The interface between the degree bounds `DegreeBound X R` (`Groups/Degree/Transport.lean`: every
faithful irreducible complex representation of every finite perfect central extension of `X`
has dimension at least `R`) and the Schur multipliers computed in AxiomMath/CFSG
(`docs/notes/M10-data-plan.md`, §3).

* The kernel of a finite perfect central extension `π : L →* X` has order dividing the order of
  the Schur multiplier `hopfMultiplier X` (`natCard_ker_dvd_hopfMultiplier`, from CFSG's
  `CFSG.GH74.Generic.card_ker_dvd_hopfMultiplier`); for a quasisimple `L` with `L ⧸ Z(L) ≃* X`,
  `|Z(L)|` divides it (`natCard_center_dvd_hopfMultiplier`, with this project's
  `IsQuasisimple`).
* So if the multiplier has order prime to `p`, every perfect central extension is a central
  extension of order prime to `p` (`isCoprimeCentralExt_of_coprime_hopfMultiplier`), and a bound
  for those gives `DegreeBound` (`degreeBound_of_coprime_hopfMultiplier`). This is how the root
  elements of a group of Lie type in characteristic `p` (which are `p`-elements, lifted by the
  toolkit's `pLift`) bound all covers with generic multiplier.
* **The generic part of the multiplier is prime to the characteristic**: `p` divides none of
  `p ^ f ∓ 1` and `(p ^ f) ^ n ∓ 1` (`n ≥ 1`), and every entry of CFSG's table of generic
  multiplier orders (`CFSG.Blueprint.Multiplier.genericOrders t n p f`, Griess's table) is prime
  to `p` (`coprime_genericOrders`; for the tag `POmegaOdd`, `Ω_{2n+1}(q)`, this needs `p ≠ 2`,
  which CFSG's models assume, characteristic two being `PSp`).

The orders themselves (`cl_lit_griess_schur_multipliers_all_native_models`, or
`CFSG.LieType.Steinberg.CentralExt.SLClosed.griess_psl` for `PSL_n(q)`) are stated for CFSG's
`CFSG.Open.griessHopfMultiplier`; `natCard_hopfMultiplier_eq_griess` converts
(`CFSG.RankThree.PerfectCover.hopfMultiplierEquivGriess`).

## References

* `docs/notes/M10-data-plan.md`, §3; `docs/notes/M10-libraries.md`, §2 (row "covers").
-/

namespace ShortestVectorLIP.Degree

open Module CFSG.RankThree.PerfectCover

/-- **The kernel of a finite perfect central extension divides the Schur multiplier**
(AxiomMath/CFSG, `CFSG.GH74.Generic.card_ker_dvd_hopfMultiplier`). -/
theorem natCard_ker_dvd_hopfMultiplier {L X : Type} [Group L] [Group X] [Finite L]
    [Group.IsPerfect L] (π : L →* X) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center L) : Nat.card π.ker ∣ Nat.card (hopfMultiplier X) :=
  CFSG.GH74.Generic.card_ker_dvd_hopfMultiplier inferInstance π hπ hker

/-- The kernel of a finite perfect central extension of `X` divides the Schur multiplier of any
group isomorphic to `X`. -/
theorem natCard_ker_dvd_hopfMultiplier_of_mulEquiv {L X Y : Type} [Group L] [Group X] [Group Y]
    [Finite L] [Group.IsPerfect L] (π : L →* X) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center L) (e : X ≃* Y) :
    Nat.card π.ker ∣ Nat.card (hopfMultiplier Y) := by
  have hk : (e.toMonoidHom.comp π).ker = π.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.map_eq_one_iff]
  have h := natCard_ker_dvd_hopfMultiplier (e.toMonoidHom.comp π) (e.surjective.comp hπ)
    (hk.symm ▸ hker)
  rwa [hk] at h

/-- **The center of a quasisimple group divides the Schur multiplier** of its central quotient
(`CFSG.GH74.Generic.card_center_dvd_hopfMultiplier`, for this project's `IsQuasisimple`). -/
theorem natCard_center_dvd_hopfMultiplier {L X : Type} [Group L] [Group X] [Finite L]
    (hL : IsQuasisimple L) (e : L ⧸ Subgroup.center L ≃* X) :
    Nat.card (Subgroup.center L) ∣ Nat.card (hopfMultiplier X) := by
  have : Group.IsPerfect L := hL.isPerfect
  have hk : (e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center L))).ker =
      Subgroup.center L := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have h := natCard_ker_dvd_hopfMultiplier (e.toMonoidHom.comp (QuotientGroup.mk' _))
    (e.surjective.comp (QuotientGroup.mk'_surjective _)) hk.le
  rwa [hk] at h

/-- The Hopf multiplier and Griess's form of it (CFSG's tables) have the same order
(`CFSG.RankThree.PerfectCover.hopfMultiplierEquivGriess`). -/
theorem natCard_hopfMultiplier_eq_griess (X : Type) [Group X] :
    Nat.card (hopfMultiplier X) = Nat.card (CFSG.Open.griessHopfMultiplier X) :=
  (Nat.card_congr (hopfMultiplierEquivGriess X).toEquiv).symm

/-- **Covers of a group with multiplier prime to `p`**: every finite perfect central extension of
`X` is a central extension of order prime to `p` (`IsCoprimeCentralExt`). -/
theorem isCoprimeCentralExt_of_coprime_hopfMultiplier {L X : Type} [Group L] [Group X]
    [Finite L] [Group.IsPerfect L] {p : ℕ} (hM : Nat.Coprime p (Nat.card (hopfMultiplier X)))
    (π : L →* X) (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center L) :
    IsCoprimeCentralExt π p :=
  ⟨hπ, hker, hM.coprime_dvd_right (natCard_ker_dvd_hopfMultiplier π hπ hker)⟩

/-- **`DegreeBound` from the central extensions of order prime to `p`** (plan §3): if the Schur
multiplier of `X` has order prime to `p` and every faithful complex representation of every
finite central extension of `X` of order prime to `p` has dimension at least `R`, then
`DegreeBound X R`. -/
theorem degreeBound_of_coprime_hopfMultiplier {X : Type} [Group X] {p R : ℕ}
    (hM : Nat.Coprime p (Nat.card (hopfMultiplier X)))
    (h : ∀ (L : Type) [Group L] [Finite L] (π : L →* X), IsCoprimeCentralExt π p →
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (ρ : L →* (W ≃ₗ[ℂ] W)), Function.Injective ρ → R ≤ finrank ℂ W) :
    DegreeBound X R :=
  fun L _ _ _ π hπ hker W _ _ _ ρ hρ _ =>
    h L π (isCoprimeCentralExt_of_coprime_hopfMultiplier hM π hπ hker) W ρ hρ

/-! ## The generic part of the multiplier is prime to the characteristic -/

section Arith

variable {p f : ℕ}

/-- `p` does not divide `p ^ f - 1` for `f ≥ 1`. -/
theorem coprime_pow_sub_one (hp : p.Prime) (hf : 0 < f) : Nat.Coprime p (p ^ f - 1) := by
  rw [hp.coprime_iff_not_dvd]
  intro h
  have hpf : p ∣ p ^ f := dvd_pow_self p hf.ne'
  have h1 : p ∣ p ^ f - (p ^ f - 1) := Nat.dvd_sub hpf h
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.pos)] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

/-- `p` does not divide `p ^ f + 1` for `f ≥ 1`. -/
theorem coprime_pow_add_one (hp : p.Prime) (hf : 0 < f) : Nat.Coprime p (p ^ f + 1) := by
  rw [hp.coprime_iff_not_dvd]
  intro h
  have hpf : p ∣ p ^ f := dvd_pow_self p hf.ne'
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right hpf).mp h))

/-- `p` does not divide `(p ^ f) ^ n - 1` for `f, n ≥ 1`. -/
theorem coprime_pow_pow_sub_one (hp : p.Prime) (hf : 0 < f) {n : ℕ} (hn : 0 < n) :
    Nat.Coprime p ((p ^ f) ^ n - 1) := by
  rw [← pow_mul]
  exact coprime_pow_sub_one hp (Nat.mul_pos hf hn)

/-- `p` does not divide `(p ^ f) ^ n + 1` for `f, n ≥ 1`. -/
theorem coprime_pow_pow_add_one (hp : p.Prime) (hf : 0 < f) {n : ℕ} (hn : 0 < n) :
    Nat.Coprime p ((p ^ f) ^ n + 1) := by
  rw [← pow_mul]
  exact coprime_pow_add_one hp (Nat.mul_pos hf hn)

/-- A divisor of a number prime to `p` is prime to `p`; in the form used for `gcd`s. -/
theorem coprime_gcd_right_of_coprime {a m : ℕ} (h : Nat.Coprime p m) :
    Nat.Coprime p (Nat.gcd a m) :=
  h.coprime_dvd_right (Nat.gcd_dvd_right a m)

/-- `p` is prime to `2` if it is an odd prime, and to every divisor of `4`. -/
theorem coprime_of_dvd_four (hp : p.Prime) (hp2 : p ≠ 2) {a : ℕ} (ha : a ∣ 4) :
    Nat.Coprime p a := by
  have h4 : Nat.Coprime p 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  exact h4.coprime_dvd_right ha

/-- **The generic multipliers are prime to the characteristic**: both entries of CFSG's table
`genericOrders t n p f` (Griess's generic Schur multiplier orders of the simple groups of Lie
type over `F_{p^f}`) are prime to `p`, for `f ≥ 1`; for `POmegaOdd` (`Ω_{2n+1}(q)`) this needs
`p ≠ 2`, and for `POmegaMinus` (`PΩ⁻_{2n}(q)`) it needs `n ≥ 1` (at `n = 0`, `p = 2` the entry
is `gcd(4, 2) = 2`). -/
theorem coprime_genericOrders (t : CFSG.Open.StatedLieTag) (n : ℕ) (hp : p.Prime) (hf : 0 < f)
    (ht : t = .POmegaOdd → p ≠ 2) (htm : t = .POmegaMinus → 0 < n) :
    Nat.Coprime p (CFSG.Blueprint.Multiplier.genericOrders t n p f).1 ∧
      Nat.Coprime p (CFSG.Blueprint.Multiplier.genericOrders t n p f).2 := by
  have h1 : Nat.Coprime p 1 := Nat.coprime_one_right p
  have hsub : ∀ a, Nat.Coprime p (Nat.gcd a (p ^ f - 1)) :=
    fun a => coprime_gcd_right_of_coprime (coprime_pow_sub_one hp hf)
  have hadd : ∀ a, Nat.Coprime p (Nat.gcd a (p ^ f + 1)) :=
    fun a => coprime_gcd_right_of_coprime (coprime_pow_add_one hp hf)
  cases t
  · exact ⟨hsub n, h1⟩
  · exact ⟨hadd n, h1⟩
  · exact ⟨hsub 2, h1⟩
  · have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (ht rfl)
    exact ⟨h2, h1⟩
  · simp only [CFSG.Blueprint.Multiplier.genericOrders]
    by_cases hq : Even (p ^ f)
    · simp only [hq, ↓reduceIte]
      exact ⟨h1, h1⟩
    · have hp2 : p ≠ 2 := by
        rintro rfl
        exact hq ((Nat.even_pow' hf.ne').mpr even_two)
      have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
      simp only [hq, ↓reduceIte]
      split_ifs
      · exact ⟨h2, h2⟩
      · exact ⟨coprime_of_dvd_four hp hp2 (Nat.gcd_dvd_left 4 _), h1⟩
  · exact ⟨coprime_gcd_right_of_coprime (coprime_pow_pow_add_one hp hf (htm rfl)), h1⟩
  all_goals first
    | exact ⟨h1, h1⟩
    | exact ⟨hsub 3, h1⟩
    | exact ⟨hadd 3, h1⟩
    | exact ⟨hsub 2, h1⟩

end Arith

end ShortestVectorLIP.Degree
