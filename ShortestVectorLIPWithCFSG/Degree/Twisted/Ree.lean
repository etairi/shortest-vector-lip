import CFSGCorollary.LieType.Twisted.ReeG2.TwoGenerated
import CFSGCorollary.LieType.Twisted.ReeG2.RootGroup
import CFSGCorollary.LieType.Twisted.ReeF4.TwoGenerated
import CFSGCorollary.LieType.Twisted.ReeF4.Actions
import CFSGCorollary.LieType.Twisted.ReeF4.Scalars
import CFSG.Adapters.TauCetiExceptional.ReeBridge
import CFSG.RankThree.PartOne.SEITZX.ReeSplit
import ShortestVectorLIPWithCFSG.Degree.Twisted.Multiplier
import ShortestVectorLIP.Groups.Degree.Twisted.Torus
import ShortestVectorLIP.Groups.Degree.Arith.Formulas

/-!
# Degree bounds for the Ree groups `²G₂(q)` and `²F₄(q)` (M10 data plan §4, rows `²G₂`, `²F₄`)

Configuration (R) of the plan for both families: an additive root group of `p`-elements on which
a torus element acts by a scalar of order `q − 1`.

* **`²G₂(q)`, `q = 3^(2a+1) ≥ 27`.** The model is CFSG's small Ree group `Γ` (the fixed points
  of the exceptional automorphism of `G₂(K)`, `CFSGCorollary.ReeG2.fixedGroup a`); TauCeti's
  catalog group is `[Γ, Γ] / Z([Γ, Γ])` (`CFSG.TauCetiBridge.reeG2Bridge`, `Γ` is perfect). The
  center `x(0, 0, c)` of the fixed unipotent group is additive
  (`CFSG.LieType.Ree.smallReeCoord_zero_mul`) of exponent `3`, and the torus element `h(s)`
  scales it by `s^θ`, `θ = 3^a` (`CFSGCorollary.ReeG2.torusElement_mul_unipotent_mul_inv`); as
  `s ↦ s^θ` is injective, this gives `q − 1 ≥ (q − 1)/2 = degRee q` (the plan's conservative
  value).
* **`²F₄(q)`, `q = 2^(2m+1) ≥ 8`.** The catalog group is CFSG's large Ree group `F4.reeGamma K m`
  (`CFSG.RankThree.PartOne.SEITZX.exists_reeGamma_model`). The root group `X_{-S₂}`,
  `c ↦ y c` (`CFSGCorollary.ReeF4.rootElemR`), is additive of exponent `2`, and the torus element
  `d₁ = g d g⁻¹` (`fixedTorusEltConj m u`) scales it by `u^(2−2θ)`, `θ = 2^m`, which has order
  `q − 1` for a generator `u` (`CFSGCorollary.ReeF4.orderOf_zpow_torusExponent`). This gives
  `q − 1 = degTwistedF4 q` for every `m ≥ 1`. For `²F₄(8)` (`m = 1`) the bound `7` is below the
  needed `R₆₀ = 15` (plan §5; `not_ordTwistedF4_eight_mul_le`), so that group needs the
  special-group package although its multiplier is trivial.

Both multipliers are trivial (`coprime_natCard_hopfMultiplier_reeG2`, `…_reeF4`).

## Main results

* `sub_one_le_finrank_reeG2_of_cover`, `degreeBound_reeG2_all`:
  `DegreeBound (CFSGIndex.lie ⟨reeG2 m, hv⟩).Group (degRee (3 ^ (2 * m + 1)))`.
* `sub_one_le_finrank_reeF4_of_cover`, `degreeBound_reeF4_all`:
  `DegreeBound (CFSGIndex.lie ⟨reeF4 m, hv⟩).Group (degTwistedF4 (2 ^ (2 * m + 1)))`.

## References

* `docs/notes/M10-data-plan.md`, §4 (rows `²G₂`, `²F₄`), §5 (row `²F₄(8)`).
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.Ree CFSG.LieType.Ree.ReeTag

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-! ## `²G₂(3^(2a+1))` -/

section ReeG2

open CFSGCorollary.ReeG2

variable (a : ℕ)

theorem reeG2_mem_commutator (ha : 1 ≤ a) {g : ModGL ReeTag.G2.tag (ReeField a)}
    (hg : g ∈ fixedGroup a) : g ∈ ⁅fixedGroup a, fixedGroup a⁆ := by
  rw [commutator_fixedGroup_eq_self ha]
  exact hg

/-- The center `c ↦ x(0, 0, c)` of the fixed unipotent group, in `[Γ, Γ]`. -/
noncomputable def reeG2Z (ha : 1 ≤ a) (c : ReeField a) : ↥⁅fixedGroup a, fixedGroup a⁆ :=
  ⟨unipotent a 0 0 c,
    reeG2_mem_commutator a ha (Subgroup.mem_inf.1 (unipotent_mem_fixedUnipotent a 0 0 c)).2⟩

/-- The torus element `h(s)`, in `[Γ, Γ]`. -/
noncomputable def reeG2H (ha : 1 ≤ a) (s : (ReeField a)ˣ) : ↥⁅fixedGroup a, fixedGroup a⁆ :=
  ⟨torusElement a s, reeG2_mem_commutator a ha (torusElement_mem_fixedGroup a s)⟩

theorem reeG2Z_add (ha : 1 ≤ a) (c d : ReeField a) :
    reeG2Z a ha (c + d) = reeG2Z a ha c * reeG2Z a ha d := by
  have h := smallReeCoord_zero_mul (a := a) (K := ReeField a) 0 c 0 d
  rw [add_zero] at h
  exact Subtype.ext h.symm

theorem reeG2Z_pow_three (ha : 1 ≤ a) (c : ReeField a) : reeG2Z a ha c ^ 3 = 1 := by
  exact Subtype.ext (smallReeCoord_zero_pow_three (a := a) (K := ReeField a) 0 c)

theorem reeG2Z_injective (ha : 1 ≤ a) : Function.Injective (reeG2Z a ha) := by
  intro c d h
  rw [Subtype.ext_iff] at h
  exact (smallReeCoordU_injective (card_reeField a) (Subtype.ext h)).2.2

/-- The torus element `h(s)` scales the center by `s^θ`, `θ = 3^a`. -/
theorem reeG2H_mul_reeG2Z_mul_inv (ha : 1 ≤ a) (s : (ReeField a)ˣ) (c : ReeField a) :
    reeG2H a ha s * reeG2Z a ha c * (reeG2H a ha s)⁻¹ =
      reeG2Z a ha ((s : ReeField a) ^ 3 ^ a * c) := by
  apply Subtype.ext
  change torusElement a s * unipotent a 0 0 c * (torusElement a s)⁻¹ = unipotent a 0 0 _
  rw [torusElement_mul_unipotent_mul_inv, mul_zero, mul_zero]

/-- **The degree bound for the central extensions of order prime to `3` of `[Γ, Γ] / Z([Γ, Γ])`**
(plan §4, row `²G₂`, configuration (R)): every faithful representation has dimension at least
`q − 1`, `q = 3^(2a+1)`. -/
theorem sub_one_le_finrank_reeG2_of_cover [IsAlgClosed K] [CharZero K] [FiniteDimensional K W]
    (ha : 1 ≤ a) {L : Type*} [Group L] [Finite L]
    {π : L →* CFSG.Blueprint.DerivedCentralQuotient (fixedGroup a)} (hπ : IsCoprimeCentralExt π 3)
    (ρ : L →* (W ≃ₗ[K] W)) (hρ : Function.Injective ρ) :
    3 ^ (2 * a + 1) - 1 ≤ finrank K W := by
  set D := ⁅fixedGroup a, fixedGroup a⁆
  let mk := QuotientGroup.mk' (Subgroup.center ↥D)
  have hinj : Function.Injective fun s : (ReeField a)ˣ => (s : ReeField a) ^ 3 ^ a := by
    intro s t h
    have h' : iterateFrobenius (ReeField a) 3 a s = iterateFrobenius (ReeField a) 3 a t := by
      rw [iterateFrobenius_def, iterateFrobenius_def]
      exact h
    exact Units.ext ((iterateFrobenius (ReeField a) 3 a).injective h')
  have hconj : ∀ (s : (ReeField a)ˣ) (c : ReeField a),
      (mk (reeG2H a ha s⁻¹))⁻¹ * mk (reeG2Z a ha c) * mk (reeG2H a ha s⁻¹) =
        mk (reeG2Z a ha ((s : ReeField a) ^ 3 ^ a * c)) := by
    intro s c
    have hinv : (reeG2H a ha s⁻¹)⁻¹ = reeG2H a ha s := by
      apply Subtype.ext
      change (torusElement a s⁻¹)⁻¹ = torusElement a s
      rw [torusElement_inv, inv_inv]
    have hinv' : reeG2H a ha s⁻¹ = (reeG2H a ha s)⁻¹ := by
      rw [← hinv, inv_inv]
    rw [← map_inv, ← map_mul, ← map_mul, hinv, hinv', reeG2H_mul_reeG2Z_mul_inv]
  have hne : mk (reeG2Z a ha 1) ≠ 1 := by
    intro h1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    refine not_mem_center_of_conj_ne (reeG2H_mul_reeG2Z_mul_inv a ha (-1) 1) ?_ h1
    intro h2
    have h3 := reeG2Z_injective a ha h2
    rw [Units.val_neg, Units.val_one, Odd.neg_pow (Odd.pow (by decide)), one_pow, mul_one] at h3
    have h4 : (2 : ReeField a) = 0 := by linear_combination -h3
    have h5 : (3 : ReeField a) = 0 := smallRee_three_eq_zero
    have : (1 : ReeField a) = 0 := by linear_combination h5 - h4
    exact one_ne_zero this
  have key := card_le_finrank_of_root_torus_of_cover hπ ρ hρ (fun c => mk (reeG2Z a ha c))
    (fun s => mk (reeG2H a ha s⁻¹)) (fun s => (s : ReeField a) ^ 3 ^ a)
    (fun c => ⟨1, by rw [pow_one, ← map_pow, reeG2Z_pow_three, map_one]⟩)
    (fun c d => by rw [reeG2Z_add, map_mul]) hinj (fun s => pow_ne_zero _ s.ne_zero) hconj hne
  rwa [Nat.card_units, card_reeField] at key

/-- Equal subgroups have isomorphic derived central quotients. -/
theorem nonempty_derivedCentralQuotient_congr {G : Type} [Group G] {H₁ H₂ : Subgroup G}
    (h : H₁ = H₂) : Nonempty (CFSG.Blueprint.DerivedCentralQuotient H₁ ≃*
      CFSG.Blueprint.DerivedCentralQuotient H₂) := by
  subst h
  exact ⟨MulEquiv.refl _⟩

/-- **`DegreeBound` for the small Ree groups `²G₂(3^(2m+1))`** (plan §4, row `²G₂`): every
faithful irreducible complex representation of every finite perfect central extension of the
catalog group has dimension at least `degRee q = (q − 1)/2` (in fact `q − 1`). -/
theorem degreeBound_reeG2_all (m : ℕ) (hv : (LieTypeIndex.reeG2 m).Valid) :
    DegreeBound (CFSGIndex.lie ⟨.reeG2 m, hv⟩).Group (degRee (3 ^ (2 * m + 1))) := by
  have hm : 1 ≤ m := by
    simpa using (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  have h : fixedGroup m = reeFixedGroup .G2 (ReeField m) reeG2Perm
      (fun i ↦ if i ∈ reeG2Long then 3 ^ m else 3 ^ (m + 1)) :=
    ReeTag.reeGamma_eq_reeFixedGroup (t := ReeTag.G2) (K := ReeField m) (a := m)
  have he : Nonempty (CFSG.Blueprint.DerivedCentralQuotient (fixedGroup m) ≃*
      (CFSGIndex.lie ⟨.reeG2 m, hv⟩).Group) := by
    obtain ⟨e₂⟩ := CFSG.TauCetiBridge.reeG2Bridge m hv (ReeField m) (card_reeField m)
    obtain ⟨e₁⟩ := nonempty_derivedCentralQuotient_congr h
    exact ⟨e₁.trans e₂⟩
  obtain ⟨e⟩ := he
  refine (degreeBound_of_coprime_hopfMultiplier_of_mulEquiv
    (coprime_natCard_hopfMultiplier_reeG2 m hv) e.symm
    fun _ _ _ _ hπ _ _ _ _ ρ hρ => sub_one_le_finrank_reeG2_of_cover m hm hπ ρ hρ).mono ?_
  exact Nat.div_le_self _ _

end ReeG2

/-! ## `²F₄(2^(2m+1))` -/

section ReeF4

open CFSGCorollary.ReeF4

variable {X : Type} [Field X] [Finite X] [CharP X F4.prime] {m : ℕ}

/-- The torus element `d₁ = g d g⁻¹` scales the root elements `y c` of `X_{-S₂}` by
`u^(2 − 2θ)`, `θ = 2^m`. -/
theorem fixedTorusEltConj_mul_rootElemR_mul_inv (hK : Nat.card X = 2 ^ (2 * m + 1)) (u : Xˣ)
    (c : X) :
    fixedTorusEltConj m u * rootElemR m c * (fixedTorusEltConj m u)⁻¹ =
      rootElemR m (((u ^ (2 - 2 * 2 ^ m : ℤ) : Xˣ) : X) * c) := by
  have hΓ := (Subgroup.mem_inf.1 (fixedTorusEltConj_mem_reeFixedTorus hK u)).2
  refine conj_rootElemR_of_conj_pinnedX hK hΓ _ ?_
    (fun c ↦ ⟨_, fixedTorusEltConj_conj_pinnedX u (isRoot_neg_single _ _) c⟩) c
  intro c
  rw [fixedTorusEltConj_conj_pinnedX u (isRoot_neg_single _ _),
    coxeterWeylElement_inv_smul_neg_alpha0, torusExponent_one_two_two_zero]

/-- **The degree bound for the central extensions of odd order of `²F₄(q)`** (plan §4, row
`²F₄`, configuration (R)): every faithful representation has dimension at least `q − 1`,
`q = 2^(2m+1)`. -/
theorem sub_one_le_finrank_reeF4_of_cover [IsAlgClosed K] [CharZero K] [FiniteDimensional K W]
    (hm : 1 ≤ m) (hK : Nat.card X = 2 ^ (2 * m + 1)) {L : Type*} [Group L] [Finite L]
    {π : L →* ↥(F4.reeGamma X m)} (hπ : IsCoprimeCentralExt π 2) (ρ : L →* (W ≃ₗ[K] W))
    (hρ : Function.Injective ρ) : 2 ^ (2 * m + 1) - 1 ≤ finrank K W := by
  have : CharP X 2 := inferInstanceAs (CharP X F4.prime)
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Xˣ)
  have hord : orderOf u = Nat.card X - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_units]
  have hκ : orderOf (u ^ (2 - 2 * 2 ^ m : ℤ)) = Nat.card X - 1 :=
    orderOf_zpow_torusExponent hm hK hord (by simp)
  have hR : rootSubgroupR X m ≤ F4.reeGamma X m := inf_le_right
  let z : X → ↥(F4.reeGamma X m) := fun c => ⟨rootElemR m c, hR (rootElemR_mem_rootSubgroupR hK c)⟩
  let g : ↥(F4.reeGamma X m) :=
    ⟨fixedTorusEltConj m u, (Subgroup.mem_inf.1 (fixedTorusEltConj_mem_reeFixedTorus hK u)).2⟩
  have hz : ∀ c d, z (c + d) = z c * z d := fun c d => Subtype.ext (rootElemR_add c d)
  have hzp : ∀ c, IsPElement 2 (z c) := fun c => ⟨1, by
    rw [pow_one, sq, ← hz, CharTwo.add_self_eq_zero]
    exact Subtype.ext rootElemR_zero⟩
  have hz₀ : z 1 ≠ 1 := fun h1 => one_ne_zero (rootElemR_injective
    ((congrArg Subtype.val h1).trans rootElemR_zero.symm))
  have key := orderOf_le_finrank_of_root_conj_of_cover hπ ρ hρ z hzp hz (g := g)
    (κ := u ^ (2 - 2 * 2 ^ m : ℤ))
    (fun c => Subtype.ext (fixedTorusEltConj_mul_rootElemR_mul_inv hK u c)) hz₀
  rwa [hκ, hK] at key

/-- **`DegreeBound` for the large Ree groups `²F₄(2^(2m+1))`** (plan §4, row `²F₄`), for every
`m ≥ 1`: the bound `degTwistedF4 q = q − 1`. (For `²F₄(8)` it is not enough for (CF), plan §5.) -/
theorem degreeBound_reeF4_all (m : ℕ) (hv : (LieTypeIndex.reeF4 m).Valid) :
    DegreeBound (CFSGIndex.lie ⟨.reeF4 m, hv⟩).Group (degTwistedF4 (2 ^ (2 * m + 1))) := by
  obtain ⟨X, _, _, _, hm, hX, ⟨e⟩⟩ := CFSG.RankThree.PartOne.SEITZX.exists_reeGamma_model
    (m := m) (K := (CFSGIndex.lie ⟨.reeF4 m, hv⟩).Group) ⟨hv, ⟨MulEquiv.refl _⟩⟩
  exact degreeBound_of_coprime_hopfMultiplier_of_mulEquiv
    (coprime_natCard_hopfMultiplier_reeF4 m hv) e
    fun _ _ _ _ hπ _ _ _ _ ρ hρ => sub_one_le_finrank_reeF4_of_cover hm hX hπ ρ hρ

end ReeF4

end ShortestVectorLIP.Degree
