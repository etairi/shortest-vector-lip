import CFSG.Milestones.CL_LIT_Griess_Schur_multipliers_Lie_type
import CFSG.LocalAnalysis.QuasithinUnique.SQTK.UnitaryTauCeti
import CFSG.RankThree.PartTwo.Census.Carrier.SpinTDOdd
import ShortestVectorLIPWithCFSG.Degree.Multiplier

/-!
# Schur multipliers of the twisted catalog groups (M10 data plan §3, work package D3)

The Schur multipliers of TauCeti's catalog groups of twisted Lie type, from Griess's table in
AxiomMath/CFSG (`CFSG.Milestones.cl_lit_griess_schur_multipliers_all_models`, stated for
CFSG's `CFSG.Models.LieModel`; the generic and exceptional orders are
`CFSG.Blueprint.Multiplier.genericOrders` and `exceptionalOrders`).

* `natCard_hopfMultiplier_of_lieModel`: the order of the multiplier of a model of Lie type is the
  product of the four table entries.
* `lieModel_lieIndex` (tags with `n = 0`: `²B₂`, `²G₂`, `²F₄`, `³D₄`, `²E₆`, …),
  `lieModel_twistedA` (`PSU_{r+1}(q)`, through
  `CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj`) and `lieModel_twistedD`
  (`PΩ⁻_{2r}(q)`, through
  `CFSG.RankThree.PartTwo.Census.Carrier.SpinD.exists_typeTwistedDGroupEquivStatedProj_of_valid`):
  the catalog groups are models.
* `coprime_natCard_hopfMultiplier_suzuki` (`m ≠ 1`, i.e. not `Sz(8)`),
  `…_reeG2`, `…_reeF4`, `…_trialityD4`, `…_twistedE6` (`q ≠ 2`), `…_twistedA` (not `U₄(2)`,
  `U₄(3)`, `U₆(2)`), `…_twistedD`: **the multiplier is prime to the characteristic** except for
  the five groups `Sz(8)` (`2²`), `²E₆(2)` (`2² × 3`), `U₄(2)` (`2`), `U₄(3)` (`4 × 3²`),
  `U₆(2)` (`2² × 3`), whose exceptional part is a `p`-group.
* `degreeBound_of_coprime_hopfMultiplier_of_mulEquiv`: `DegreeBound X R` from the bound for the
  central extensions of order prime to `p` of a group isomorphic to `X` (a root-data model).

## References

* `docs/notes/M10-data-plan.md`, §3, §4, §5; `docs/notes/CF-D1-handoff.md`.
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti CFSG.RankThree.PerfectCover CFSG.Blueprint.Multiplier

private theorem natCard_multiplicative_zmod (a : ℕ) : Nat.card (Multiplicative (ZMod a)) = a := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- **The order of the Schur multiplier of a model of Lie type** (Griess; AxiomMath/CFSG,
`CFSG.Milestones.cl_lit_griess_schur_multipliers_all_models`): the product of the generic and
exceptional orders of the table. -/
theorem natCard_hopfMultiplier_of_lieModel {X : Type} [Group X] {t : CFSG.Open.StatedLieTag}
    {n p f : ℕ} (h : CFSG.Models.LieModel X t n p f) :
    Nat.card (hopfMultiplier X) = (genericOrders t n p f).1 * (genericOrders t n p f).2 *
      ((exceptionalOrders t n p f).1 * (exceptionalOrders t n p f).2) := by
  obtain ⟨-, ⟨e⟩⟩ := CFSG.Milestones.cl_lit_griess_schur_multipliers_all_models X t n p f h
  rw [natCard_hopfMultiplier_eq_griess, Nat.card_congr e.toEquiv]
  simp only [Nat.card_prod, natCard_multiplicative_zmod]

/-- The multiplier of a model of Lie type is prime to `p` if the generic part is and the
exceptional part is trivial. -/
theorem coprime_natCard_hopfMultiplier_of_lieModel {X : Type} [Group X]
    {t : CFSG.Open.StatedLieTag} {n p f : ℕ} (h : CFSG.Models.LieModel X t n p f)
    (hg : Nat.Coprime p (genericOrders t n p f).1 ∧ Nat.Coprime p (genericOrders t n p f).2)
    (he : exceptionalOrders t n p f = (1, 1)) :
    Nat.Coprime p (Nat.card (hopfMultiplier X)) := by
  rw [natCard_hopfMultiplier_of_lieModel h, he, mul_one]
  exact (hg.1.mul_right hg.2).mul_right (Nat.coprime_one_right p)

/-- The catalog groups with `n = 0` in CFSG's tags are models of Lie type (as in
`CFSG.RankThree.PartTwo.Sec4.Census.lieModel_lie`). -/
theorem lieModel_lieIndex {t : CFSG.Open.StatedLieTag} {p f : ℕ}
    (h : CFSG.Open.StatedLieAdmissible t 0 p f) (d : ValidLieTypeIndex)
    (hd : CFSG.Models.NamesTag d.1 t p f) :
    CFSG.Models.LieModel (CFSGIndex.lie d).Group t 0 p f :=
  ⟨h, Or.inr ⟨rfl, d, hd, ⟨MulEquiv.refl _⟩⟩⟩

/-- `²A_r(q) = PSU_{r+1}(q)` is a model of type `PSU` (rank `r + 1`). -/
theorem lieModel_twistedA (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.twistedA r q).Valid) :
    CFSG.Models.LieModel (CFSGIndex.lie ⟨.twistedA r q, hv⟩).Group .PSU (r + 1) q.p
      q.exponent := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hr := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  simp only at hr
  have hadm : CFSG.Open.StatedLieAdmissible .PSU (r + 1) q.p q.exponent := by
    refine ⟨q.prime_p, q.exponent_pos, by omega, fun h => ?_⟩
    simp only [Prod.mk.injEq] at h
    have := hr.2 (by omega)
    rw [PrimePower.card_def] at this
    omega
  refine ⟨hadm, Or.inl ⟨hadm, ?_⟩⟩
  have e := CFSG.QuasithinUnique.SQTK.typeTwistedAGroupEquivStatedProj r q hv
  have hc : ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩ = q.p :=
    LieTypeIndex.characteristic_twistedA r q
  have hf : ValidLieTypeIndex.fieldExponent ⟨.twistedA r q, hv⟩ = q.exponent :=
    LieTypeIndex.fieldExponent_twistedA r q
  have hN : ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩ ^
      ValidLieTypeIndex.fieldExponent ⟨.twistedA r q, hv⟩ = q.p ^ q.exponent := by
    rw [hc, hf]
  have key : ∀ N, N = ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩ ^
      ValidLieTypeIndex.fieldExponent ⟨.twistedA r q, hv⟩ →
      Nonempty ((CFSGIndex.lie ⟨.twistedA r q, hv⟩).Group ≃* CFSG.Open.StatedProj
        (CFSG.Open.StatedSU (r + 1) N
          (GaloisField (ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩)
            (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA r q, hv⟩)))) := by
    rintro N rfl
    exact ⟨e⟩
  refine ⟨GaloisField (ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩)
    (2 * ValidLieTypeIndex.fieldExponent ⟨.twistedA r q, hv⟩), inferInstance, inferInstance,
    ?_, key _ hN.symm⟩
  rw [GaloisField.card _ _ (by rw [hf]; have := q.exponent_pos; omega), ← hN, ← pow_mul,
    mul_comm]

/-- `²D_r(q) = PΩ⁻_{2r}(q)` is a model of type `POmegaMinus` (rank `r`). -/
theorem lieModel_twistedD (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.twistedD r q).Valid) :
    CFSG.Models.LieModel (CFSGIndex.lie ⟨.twistedD r q, hv⟩).Group .POmegaMinus r q.p
      q.exponent := by
  have hr : 4 ≤ r := by
    simpa using (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  have hadm : CFSG.Open.StatedLieAdmissible .POmegaMinus r q.p q.exponent :=
    ⟨q.prime_p, q.exponent_pos, hr⟩
  refine ⟨hadm, Or.inl ⟨hadm, ?_⟩⟩
  have := CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField ⟨.twistedD r q, hv⟩
  obtain ⟨b, c, hirr, ⟨e⟩⟩ :=
    CFSG.RankThree.PartTwo.Census.Carrier.SpinD.exists_typeTwistedDGroupEquivStatedProj_of_valid
      r q hv
  refine ⟨_, inferInstance, inferInstance, ?_, b, c, hirr, ⟨e⟩⟩
  rw [ValidLieTypeIndex.card_fixedField]
  change (LieTypeIndex.twistedD r q).fieldOrder = _
  rw [LieTypeIndex.fieldOrder_twistedD, PrimePower.card_def]

/-! ## The multipliers are prime to the characteristic -/

/-- `²B₂(2^(2m+1)) = Sz(2^(2m+1))`, `m ≠ 1`: trivial multiplier (prime to `2`). -/
theorem coprime_natCard_hopfMultiplier_suzuki (m : ℕ) (hv : (LieTypeIndex.suzuki m).Valid)
    (h1 : m ≠ 1) :
    Nat.Coprime 2 (Nat.card (hopfMultiplier (CFSGIndex.lie ⟨.suzuki m, hv⟩).Group)) := by
  have hm : 1 ≤ m := by
    simpa using (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  refine coprime_natCard_hopfMultiplier_of_lieModel
    (lieModel_lieIndex (t := .twistedB2) (p := 2) (f := 2 * m + 1)
      ⟨Nat.prime_two, by omega, rfl, rfl, ⟨m, rfl⟩, by omega⟩ ⟨.suzuki m, hv⟩ ⟨rfl, rfl⟩)
    (coprime_genericOrders _ _ Nat.prime_two (by omega) (by simp) (by simp)) ?_
  unfold exceptionalOrders
  split <;> first | rfl | (exfalso; simp_all)

/-- `²G₂(3^(2m+1))`: trivial multiplier. -/
theorem coprime_natCard_hopfMultiplier_reeG2 (m : ℕ) (hv : (LieTypeIndex.reeG2 m).Valid) :
    Nat.Coprime 3 (Nat.card (hopfMultiplier (CFSGIndex.lie ⟨.reeG2 m, hv⟩).Group)) := by
  have hm : 1 ≤ m := by
    simpa using (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  refine coprime_natCard_hopfMultiplier_of_lieModel
    (lieModel_lieIndex (t := .twistedG2) (p := 3) (f := 2 * m + 1)
      ⟨Nat.prime_three, by omega, rfl, rfl, ⟨m, rfl⟩, by omega⟩ ⟨.reeG2 m, hv⟩ ⟨rfl, rfl⟩)
    (coprime_genericOrders _ _ Nat.prime_three (by omega) (by simp) (by simp)) ?_
  unfold exceptionalOrders
  split <;> first | rfl | (exfalso; simp_all)

/-- `²F₄(2^(2m+1))`: trivial multiplier. -/
theorem coprime_natCard_hopfMultiplier_reeF4 (m : ℕ) (hv : (LieTypeIndex.reeF4 m).Valid) :
    Nat.Coprime 2 (Nat.card (hopfMultiplier (CFSGIndex.lie ⟨.reeF4 m, hv⟩).Group)) := by
  have hm : 1 ≤ m := by
    simpa using (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  refine coprime_natCard_hopfMultiplier_of_lieModel
    (lieModel_lieIndex (t := .twistedF4) (p := 2) (f := 2 * m + 1)
      ⟨Nat.prime_two, by omega, rfl, rfl, ⟨m, rfl⟩, by omega⟩ ⟨.reeF4 m, hv⟩ ⟨rfl, rfl⟩)
    (coprime_genericOrders _ _ Nat.prime_two (by omega) (by simp) (by simp)) ?_
  unfold exceptionalOrders
  split <;> first | rfl | (exfalso; simp_all)

/-- `³D₄(q)`: trivial multiplier. -/
theorem coprime_natCard_hopfMultiplier_trialityD4 (q : PrimePower)
    (hv : (LieTypeIndex.trialityD4 q).Valid) :
    Nat.Coprime q.p
      (Nat.card (hopfMultiplier (CFSGIndex.lie ⟨.trialityD4 q, hv⟩).Group)) := by
  refine coprime_natCard_hopfMultiplier_of_lieModel
    (lieModel_lieIndex (t := .trialityD4) (p := q.p) (f := q.exponent)
      ⟨q.prime_p, q.exponent_pos, rfl⟩ ⟨.trialityD4 q, hv⟩ ⟨rfl, rfl⟩)
    (coprime_genericOrders _ _ q.prime_p q.exponent_pos (by simp) (by simp)) ?_
  unfold exceptionalOrders
  split <;> first | rfl | (exfalso; simp_all)

/-- `²E₆(q)`, `q ≠ 2`: the multiplier `gcd(3, q + 1)` is prime to `p`. -/
theorem coprime_natCard_hopfMultiplier_twistedE6 (q : PrimePower)
    (hv : (LieTypeIndex.twistedE6 q).Valid) (h2 : q.card ≠ 2) :
    Nat.Coprime q.p
      (Nat.card (hopfMultiplier (CFSGIndex.lie ⟨.twistedE6 q, hv⟩).Group)) := by
  refine coprime_natCard_hopfMultiplier_of_lieModel
    (lieModel_lieIndex (t := .twistedE6) (p := q.p) (f := q.exponent)
      ⟨q.prime_p, q.exponent_pos, rfl⟩ ⟨.twistedE6 q, hv⟩ ⟨rfl, rfl⟩)
    (coprime_genericOrders _ _ q.prime_p q.exponent_pos (by simp) (by simp)) ?_
  rw [PrimePower.card_def] at h2
  unfold exceptionalOrders
  split <;> first | rfl | (exfalso; simp_all)

/-- `²A_r(q) = PSU_{r+1}(q)` other than `U₄(2)`, `U₄(3)`, `U₆(2)`: the multiplier
`gcd(r + 1, q + 1)` is prime to `p`. -/
theorem coprime_natCard_hopfMultiplier_twistedA (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.twistedA r q).Valid) (h42 : ¬(r = 3 ∧ q.card = 2))
    (h43 : ¬(r = 3 ∧ q.card = 3)) (h62 : ¬(r = 5 ∧ q.card = 2)) :
    Nat.Coprime q.p
      (Nat.card (hopfMultiplier (CFSGIndex.lie ⟨.twistedA r q, hv⟩).Group)) := by
  refine coprime_natCard_hopfMultiplier_of_lieModel (lieModel_twistedA r q hv)
    (coprime_genericOrders _ _ q.prime_p q.exponent_pos (by simp) (by simp)) ?_
  have hpow : ∀ {a b : ℕ}, q.p = a → q.exponent = b → q.card = a ^ b := fun ha hb => by
    rw [PrimePower.card_def, ha, hb]
  unfold exceptionalOrders
  split <;> first | rfl | (exfalso; simp_all)

/-- `²D_r(q) = PΩ⁻_{2r}(q)`: the multiplier `gcd(4, q^r + 1)` is prime to `p`. -/
theorem coprime_natCard_hopfMultiplier_twistedD (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.twistedD r q).Valid) :
    Nat.Coprime q.p
      (Nat.card (hopfMultiplier (CFSGIndex.lie ⟨.twistedD r q, hv⟩).Group)) := by
  have hr : 4 ≤ r := by
    simpa using (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  refine coprime_natCard_hopfMultiplier_of_lieModel (lieModel_twistedD r q hv)
    (coprime_genericOrders _ _ q.prime_p q.exponent_pos (by simp) (fun _ => by omega)) ?_
  unfold exceptionalOrders
  split <;> first | rfl | (exfalso; simp_all)

/-! ## `DegreeBound` through a model -/

/-- A central extension of order prime to `p`, composed with an isomorphism. -/
theorem IsCoprimeCentralExt.comp_mulEquiv {L X Y : Type*} [Group L] [Group X] [Group Y]
    {π : L →* X} {p : ℕ} (hπ : IsCoprimeCentralExt π p) (e : X ≃* Y) :
    IsCoprimeCentralExt (e.toMonoidHom.comp π) p := by
  have hk : (e.toMonoidHom.comp π).ker = π.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.map_eq_one_iff]
  exact ⟨e.surjective.comp hπ.surjective, hk ▸ hπ.ker_le_center, hk ▸ hπ.coprime⟩

/-- **`DegreeBound` through a model**: if the multiplier of `X` is prime to `p` and `X ≃* Y`,
then a bound for the central extensions of `Y` of order prime to `p` gives `DegreeBound X R`. -/
theorem degreeBound_of_coprime_hopfMultiplier_of_mulEquiv {X Y : Type} [Group X] [Group Y]
    {p R : ℕ} (hM : Nat.Coprime p (Nat.card (hopfMultiplier X))) (e : X ≃* Y)
    (h : ∀ (L : Type) [Group L] [Finite L] (π : L →* Y), IsCoprimeCentralExt π p →
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (ρ : L →* (W ≃ₗ[ℂ] W)), Function.Injective ρ → R ≤ finrank ℂ W) :
    DegreeBound X R :=
  degreeBound_of_coprime_hopfMultiplier hM fun L _ _ π hπ W _ _ _ ρ hρ =>
    h L (e.toMonoidHom.comp π) (hπ.comp_mulEquiv e) W ρ hρ

end ShortestVectorLIP.Degree
