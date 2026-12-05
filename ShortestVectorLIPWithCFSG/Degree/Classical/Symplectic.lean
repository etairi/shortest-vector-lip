import CFSG.LieType.Universal.SymplecticExtras.Matrices
import CFSGCorollary.LieType.Chevalley.Symplectic
import CFSG.LieType.Steinberg.CentralExt.GriessClassical
import CFSG.LocalAnalysis.ComponentInitial.BasicFacts
import CFSG.LocalAnalysis.QuasithinUnique.SQTK.TypeCCarrier
import CFSG.LocalAnalysis.QuasithinUnique.SQTK.TypeB2Carrier
import CFSG.RankThree.PartTwo.Census.Carrier.SpinBBridge
import ShortestVectorLIPWithCFSG.Degree.Multiplier
import ShortestVectorLIP.Groups.Degree.Classical.Symplectic
import ShortestVectorLIP.Groups.Degree.Arith.Formulas

/-!
# Degree bounds for the symplectic catalog groups `C r q`, `B 2 q`, `B r 2^f` (M10 data plan §4)

Work package D2 (classical part), symplectic models. TauCeti's catalog groups
`C r q = PSp_{2r}(q)` (`q` odd), `B 2 q = PSp₄(q)` and `B r q` with `q = 2^f`
(`Ω_{2r+1}(2^f) ≅ Sp_{2r}(2^f)`) are isomorphic to CFSG's projective symplectic groups
`StatedProj (StatedSp r K)` over the field `K = ValidLieTypeIndex.fixedField d` with `q` elements
(`CFSG.QuasithinUnique.SQTK.typeCGroupEquivStatedProj`, `…typeB2GroupEquivStatedProj`,
`CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj`, the bridges used by
`CFSGCorollary.twoGenerated_B`, `twoGenerated_C`). The classification-free bounds of
`Groups/Degree/Classical/Symplectic.lean` and `Siegel.lean` apply to `StatedSp r K`, whose root
elements are CFSG's `elt r c` (`siegelX_eq_elt`, `spLong_eq_elt`, `spSum_eq_elt`; these are the
root elements of the Steinberg data `CFSGCorollary.Sp.exists_steinbergData`), and the quotient map
to `StatedProj` kills only scalars (`statedProj_mk_eq_one`). The Schur multiplier comes from
Griess's table (`CFSG.LieType.Steinberg.CentralExt.GriessClassical.psp_row`): it is
`gcd(2, q − 1)` except for `Sp₆(2)`, so it is prime to `p` and every perfect central extension is
covered by the toolkit's `p`-element lifting (`degreeBound_of_coprime_hopfMultiplier`).

## Main results

* `degreeBound_statedProj_sp_odd`: `DegreeBound PSp_{2(m+2)}(q) (q ^ (m + 1))`, `q` odd
  (configuration (H) of type `C`).
* `degreeBound_statedProj_sp_even`: `DegreeBound Sp_{2(m+3)}(2^f) (q ^ (2 (m + 1)))`, not
  `Sp₆(2)` (configuration (H) of type `D` on the short roots).
* `degreeBound_statedProj_sp_four_even`: `DegreeBound Sp₄(2^f) (3 f + 1)`, `f ≥ 2` (rank lemma).
* `exists_steinbergData_sp_eq_elt`: the root elements of `CFSGCorollary.Sp.exists_steinbergData`
  are CFSG's `elt r c`, i.e. the matrices `siegelX`, `spLong`, `spSum`.
* Catalog: `degreeBound_typeC`, `degreeBound_typeC_all` (`degC r q`), `degreeBound_typeB_two`
  (`degB 2 q p e`), `degreeBound_typeB_even` (`degB r q 2 e`, `r ≥ 3`, not `Sp₆(2)`).
* Covers of order prime to `p` for every index: `le_finrank_typeC_of_coprime_ker`,
  `le_finrank_typeB_even_of_coprime_ker`, and for `Sp₆(2)` (exceptional multiplier `2`, plan
  §5) `le_finrank_typeB_three_two_of_odd_ker`: the covers with odd kernel have degree `≥ 4`; the
  double cover is left to the special-group package.

## References

* `docs/notes/M10-data-plan.md`, §3, §4 (rows `C_r`, `B₂`, `Sp_{2r}(2^f)`), §5 (row `Sp₆(2)`).
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti CFSG.Open CFSG.RankThree.PerfectCover CFSG.Blueprint.Multiplier
open CFSG.LieType.Universal.Symplectic.SpExtras TauCeti.GLSymplecticFin

section Projective

/-- The quotient map onto CFSG's projective group `StatedProj H` kills only scalar matrices. -/
theorem statedProj_mk_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (H : Subgroup (GL ι K)) (g : H)
    (hg : QuotientGroup.mk' ((StatedScalars ι K).subgroupOf H) g = 1) :
    ∃ c : K, ((g : GL ι K) : Matrix ι ι K) = Matrix.scalar ι c := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hg
  obtain ⟨u, hu⟩ := hg
  exact ⟨u, by rw [← hu, Matrix.GeneralLinearGroup.coe_scalar]⟩

end Projective

section Multiplier

/-- `|ℤ/k| = k`, multiplicatively. -/
private theorem natCard_multiplicative_zmod (k : ℕ) : Nat.card (Multiplicative (ZMod k)) = k := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- **The order of the Schur multiplier from Griess's table**: if CFSG identifies Griess's form
of the multiplier of `X` with `generic t n p f × exceptional t n p f`, its order is the product of
the four table entries. -/
theorem natCard_hopfMultiplier_eq_orders {X : Type} [Group X] {t : StatedLieTag} {n p f : ℕ}
    (e : griessHopfMultiplier X ≃* generic t n p f × exceptional t n p f) :
    Nat.card (hopfMultiplier X) = (genericOrders t n p f).1 * (genericOrders t n p f).2 *
      ((exceptionalOrders t n p f).1 * (exceptionalOrders t n p f).2) := by
  rw [natCard_hopfMultiplier_eq_griess, Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_prod,
    Nat.card_prod]
  simp only [natCard_multiplicative_zmod]

/-- **A multiplier with trivial exceptional part is prime to the characteristic.** -/
theorem coprime_natCard_hopfMultiplier_of_griess {X : Type} [Group X] {t : StatedLieTag}
    {n p f : ℕ} (hp : p.Prime) (hf : 0 < f) (ht : t = .POmegaOdd → p ≠ 2)
    (htm : t = .POmegaMinus → 0 < n) (hexc : exceptionalOrders t n p f = (1, 1))
    (e : griessHopfMultiplier X ≃* generic t n p f × exceptional t n p f) :
    Nat.Coprime p (Nat.card (hopfMultiplier X)) := by
  rw [natCard_hopfMultiplier_eq_orders e, hexc]
  obtain ⟨h1, h2⟩ := coprime_genericOrders t n hp hf ht htm
  simpa using Nat.Coprime.mul_right h1 h2

/-- The exceptional part of the multiplier of `PSp_{2n}(p^f)` is trivial except for `Sp₆(2)`. -/
theorem exceptionalOrders_PSp {n p f : ℕ} (h : ¬(n = 3 ∧ p = 2 ∧ f = 1)) :
    exceptionalOrders .PSp n p f = (1, 1) := by
  unfold exceptionalOrders
  split <;> simp_all

/-- CFSG's projective symplectic group is a classical model of type `PSp`. -/
theorem statedClassicalModel_statedProj_sp {K : Type} [Field K] [Finite K] {n p f : ℕ}
    (hp : p.Prime) (hf : 0 < f) (hK : Nat.card K = p ^ f) (hn : 2 ≤ n)
    (h22 : ¬(n = 2 ∧ p ^ f = 2)) : StatedClassicalModel (StatedProj (StatedSp n K)) .PSp n p f :=
  ⟨⟨hp, hf, hn, fun h => h22 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩, K, inferInstance,
    inferInstance, hK, ⟨MulEquiv.refl _⟩⟩

/-- **The multiplier of `PSp_{2n}(q)`** is prime to `p` for every admissible `(n, q)` of Griess's
row other than `Sp₆(2)`. -/
theorem coprime_natCard_hopfMultiplier_statedProj_sp {K : Type} [Field K] [Finite K] {n p f : ℕ}
    (hp : p.Prime) (hf : 0 < f) (hK : Nat.card K = p ^ f) (hn : 2 ≤ n)
    (hq : 5 ≤ p ^ f ∨ p ^ f = 4 ∨ (p ^ f = 2 ∧ 4 ≤ n) ∨ (p ^ f = 3 ∧ 3 ≤ n)) :
    Nat.Coprime p (Nat.card (hopfMultiplier (StatedProj (StatedSp n K)))) := by
  have h22 : ¬(n = 2 ∧ p ^ f = 2) := by omega
  obtain ⟨-, ⟨e⟩⟩ := CFSG.LieType.Steinberg.CentralExt.GriessClassical.psp_row
    (statedClassicalModel_statedProj_sp hp hf hK hn h22) hq
  refine coprime_natCard_hopfMultiplier_of_griess hp hf (by simp) (by simp) ?_ e
  refine exceptionalOrders_PSp fun h => ?_
  obtain ⟨rfl, rfl, rfl⟩ := h
  omega

end Multiplier

section Sp

variable {K : Type} [Field K] {n : ℕ}

/-- The Siegel transformation of `εᵢ − εⱼ` is CFSG's symplectic root element of
`difference i j`. -/
theorem siegelX_eq_elt {i j : Fin n} (hij : i ≠ j) (t : K) :
    siegelX (HyperbolicFrame.plus n) hij t =
      ((elt (RootSubgroupIndex.difference i j hij) t : StatedSp n K) :
        GL (Fin n ⊕ Fin n) K) :=
  Units.ext (by rw [coe_siegelX, ← mat_apply, mat_elt]; rfl)

/-- The long root element of `2εᵢ` is CFSG's symplectic root element of `positiveLong i`. -/
theorem spLong_eq_elt (i : Fin n) (t : K) :
    spLong (HyperbolicFrame.plus n) i t =
      ((elt (RootSubgroupIndex.positiveLong i) t : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :=
  Units.ext (by rw [coe_spLong, ← mat_apply, mat_elt]; rfl)

/-- The short root element of `εᵢ + εⱼ` (`i < j`) is CFSG's root element of
`positiveSum i j`. -/
theorem spSum_eq_elt {i j : Fin n} (hij : i < j) (t : K) :
    spSum (HyperbolicFrame.plus n) i j t =
      ((elt (RootSubgroupIndex.positiveSum i j hij) t : StatedSp n K) :
        GL (Fin n ⊕ Fin n) K) :=
  Units.ext (by rw [coe_spSum, ← mat_apply, mat_elt]; rfl)

theorem siegelX_mem_statedSp {i j : Fin n} (hij : i ≠ j) (t : K) :
    siegelX (HyperbolicFrame.plus n) hij t ∈ StatedSp n K := by
  rw [siegelX_eq_elt]
  exact (elt _ t).2

theorem spLong_mem_statedSp (i : Fin n) (t : K) :
    spLong (HyperbolicFrame.plus n) i t ∈ StatedSp n K := by
  rw [spLong_eq_elt]
  exact (elt _ t).2

theorem spSum_mem_statedSp {i j : Fin n} (hij : i < j) (t : K) :
    spSum (HyperbolicFrame.plus n) i j t ∈ StatedSp n K := by
  rw [spSum_eq_elt hij]
  exact (elt _ t).2

/-- **The symplectic root elements used here are those of CFSGCorollary's Steinberg data** on
`StatedSp m K` (`CFSGCorollary.Sp.exists_steinbergData`, unit commutator constants when
`2 ≠ 0`): for every root `γ` (simple-root coordinates) and root-subgroup index `r` with
`stdVec r = toStd m γ`, the data's root element `x_γ(c)` is CFSG's `elt r c`, whose matrix is
`1 + c • E r`; by `siegelX_eq_elt`, `spLong_eq_elt`, `spSum_eq_elt` these are the matrices
`siegelX`, `spLong`, `spSum` of `Groups/Degree/Classical/`. -/
theorem exists_steinbergData_sp_eq_elt (m : ℕ) (hm : 2 ≤ m) (F : Type) [Field F] [Finite F] :
    ∃ data : CFSGCorollary.SteinbergData (CFSG.LieType.Universal.Symplectic.cartanC m)
        (CFSG.LieType.Universal.Symplectic.isFiniteType_cartanC m) F (StatedSp m F),
      ((2 : F) ≠ 0 → data.HasUnitCommutatorConstants) ∧
        ∀ (γ : Fin m → ℤ) (r : RootSubgroupIndex m),
          CFSG.LieType.Universal.Symplectic.stdVec r =
              CFSG.LieType.Universal.Symplectic.toStd m γ →
            ∀ c : F, data.rootElement γ c = elt r c := by
  obtain ⟨data, hx, hunit⟩ := CFSGCorollary.Sp.exists_steinbergData m hm F
  exact ⟨data, hunit, fun γ r hr c => by rw [hx]; exact CFSG.LieType.Steinberg.Sp.x_eq hr c⟩

/-- In characteristic two every Siegel transformation of `εᵢ + εⱼ` is symplectic. -/
theorem siegelY_mem_statedSp [CharP K 2] (i j : Fin n) (t : K) :
    siegelY (HyperbolicFrame.plus n) i j t ∈ StatedSp n K := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [siegelY_eq_spSum]
    exact spSum_mem_statedSp h t
  · rw [siegelY_self]
    exact Subgroup.one_mem _
  · rw [siegelY_swap, siegelY_eq_spSum]
    exact spSum_mem_statedSp h _

end Sp

section Model

variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
/-- `2 ≠ 0` in a field of odd characteristic `p`. -/
theorem two_ne_zero_of_charP {p : ℕ} [CharP K p] (hp : p.Prime) (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : K) = 0 := by rw [Nat.cast_ofNat]; exact h
  rw [CharP.cast_eq_zero_iff K p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')

/-- **The type-`C` bound on `PSp_{2(m+2)}(q)`** for central extensions of order prime to `p`
(`q` odd). -/
theorem le_finrank_statedProj_sp_odd_of_cover {p : ℕ} [CharP K p] (hp : p.Prime) (hp2 : p ≠ 2)
    (m : ℕ) {L : Type} [Group L] [Finite L] {π : L →* StatedProj (StatedSp (m + 2) K)}
    (hπ : IsCoprimeCentralExt π p) {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) :
    Nat.card K ^ (m + 1) ≤ finrank ℂ W :=
  sp_pow_le_finrank_of_cover (two_ne_zero_of_charP hp hp2) (HyperbolicFrame.plus (m + 2))
    (StatedSp (m + 2) K) (fun t => spLong_mem_statedSp 0 t)
    (fun _ hj t => siegelX_mem_statedSp hj t)
    (fun _ hj t => spSum_mem_statedSp (lt_of_le_of_ne (Fin.zero_le _) hj) t)
    (QuotientGroup.mk' _) (statedProj_mk_eq_one _) hπ ρ hρ

/-- **The type-`D` bound on `Sp_{2(m+3)}(2^f)`** for central extensions of odd order. -/
theorem le_finrank_statedProj_sp_even_of_cover [CharP K 2] (m : ℕ) {L : Type} [Group L]
    [Finite L] {π : L →* StatedProj (StatedSp (m + 3) K)} (hπ : IsCoprimeCentralExt π 2)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W))
    (hρ : Function.Injective ρ) : Nat.card K ^ (2 * (m + 1)) ≤ finrank ℂ W :=
  siegel_pow_le_finrank_of_cover (HyperbolicFrame.plus (m + 3)) (StatedSp (m + 3) K)
    (fun _ _ hij t => siegelX_mem_statedSp hij t) (fun i j t => siegelY_mem_statedSp i j t)
    (QuotientGroup.mk' _) (statedProj_mk_eq_one _) hπ ρ hρ

/-- `5 ≤ q` or `q = 3` for a power `q = p ^ f` of an odd prime. -/
theorem five_le_or_eq_three_of_odd_prime_pow {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : 0 < f) : 5 ≤ p ^ f ∨ p ^ f = 3 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  rcases Nat.lt_or_ge f 2 with h | h
  · obtain rfl : f = 1 := by omega
    rw [pow_one]
    rcases Nat.lt_or_ge p 5 with h5 | h5
    · interval_cases p
      · exact Or.inr rfl
      · exact absurd hp (by decide)
    · exact Or.inl h5
  · left
    calc 5 ≤ 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) h

/-- **`DegreeBound` for `PSp_{2(m+2)}(q)`, `q = p ^ f` odd** (plan §4 rows `C_r`, `B₂`):
bound `q ^ (m + 1)`, for `q ≥ 5` or `q = 3 ≤ rank`. -/
theorem degreeBound_statedProj_sp_odd {p f : ℕ} (hp : p.Prime) (hf : 0 < f) (hp2 : p ≠ 2)
    (hK : Nat.card K = p ^ f) (m : ℕ) (hq : 5 ≤ p ^ f ∨ (p ^ f = 3 ∧ 3 ≤ m + 2)) :
    DegreeBound (StatedProj (StatedSp (m + 2) K)) ((p ^ f) ^ (m + 1)) := by
  have : CharP K p :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic hp hf hK
  refine degreeBound_of_coprime_hopfMultiplier (p := p)
    (coprime_natCard_hopfMultiplier_statedProj_sp hp hf hK (by omega) (by omega)) ?_
  intro L _ _ π hπ W _ _ _ ρ hρ
  have h := le_finrank_statedProj_sp_odd_of_cover hp hp2 m hπ ρ hρ
  rwa [hK] at h

/-- **`DegreeBound` for `Sp_{2(m+3)}(2^f)`** (plan §4 row `Sp_{2r}(2^f)`): bound
`q ^ (2 (m + 1))`, for every `(m, f)` other than `Sp₆(2)`. -/
theorem degreeBound_statedProj_sp_even {f : ℕ} (hf : 0 < f) (hK : Nat.card K = 2 ^ f) (m : ℕ)
    (h32 : ¬(m = 0 ∧ f = 1)) :
    DegreeBound (StatedProj (StatedSp (m + 3) K)) ((2 ^ f) ^ (2 * (m + 1))) := by
  have : CharP K 2 := CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic
    Nat.prime_two hf hK
  have hq : 5 ≤ 2 ^ f ∨ 2 ^ f = 4 ∨ (2 ^ f = 2 ∧ 4 ≤ m + 3) ∨ (2 ^ f = 3 ∧ 3 ≤ m + 3) := by
    rcases Nat.lt_or_ge f 3 with h | h
    · interval_cases f
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
      · exact Or.inr (Or.inl rfl)
    · left
      calc 5 ≤ 2 ^ 3 := by norm_num
        _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) h
  have hM := coprime_natCard_hopfMultiplier_statedProj_sp (K := K) Nat.prime_two hf hK
    (by omega) hq
  refine degreeBound_of_coprime_hopfMultiplier (p := 2) ?_ ?_
  · refine (CFSG.LieType.Steinberg.CentralExt.GriessClassical.psp_row
      (statedClassicalModel_statedProj_sp Nat.prime_two hf hK (by omega) (by omega)) hq).2.elim
      fun e => coprime_natCard_hopfMultiplier_of_griess Nat.prime_two hf (by simp) (by simp)
        (exceptionalOrders_PSp fun h => h32 ⟨by omega, h.2.2⟩) e
  intro L _ _ π hπ W _ _ _ ρ hρ
  have h := le_finrank_statedProj_sp_even_of_cover m hπ ρ hρ
  rwa [hK] at h

/-- **`DegreeBound` for `Sp₄(2^f)`, `f ≥ 2`** (plan §4 row `B₂`, `q` even): bound `3 f + 1` from
the rank lemma on the Siegel radical `2 ^ (3 f)` (the multiplier is trivial). -/
theorem degreeBound_statedProj_sp_four_even {f : ℕ} (hf : 2 ≤ f) (hK : Nat.card K = 2 ^ f) :
    DegreeBound (StatedProj (StatedSp 2 K)) (3 * f + 1) := by
  have : CharP K 2 := CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic
    Nat.prime_two (by omega) hK
  have hq : 5 ≤ 2 ^ f ∨ 2 ^ f = 4 ∨ (2 ^ f = 2 ∧ 4 ≤ 2) ∨ (2 ^ f = 3 ∧ 3 ≤ 2) := by
    rcases Nat.lt_or_ge f 3 with h | h
    · obtain rfl : f = 2 := by omega
      exact Or.inr (Or.inl rfl)
    · left
      calc 5 ≤ 2 ^ 3 := by norm_num
        _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) h
  have hM := coprime_natCard_hopfMultiplier_statedProj_sp (K := K) Nat.prime_two (by omega) hK
    le_rfl hq
  intro L _ _ _ π hπ hker W _ _ _ ρ hρ _
  have h01 : (0 : Fin 2) < 1 := by decide
  exact sp_four_even_le_finrank_of_cover hK (by omega) (HyperbolicFrame.plus 2) (StatedSp 2 K)
    (fun t => spLong_mem_statedSp 0 t) (fun t => spLong_mem_statedSp 1 t)
    (fun t => spSum_mem_statedSp h01 t) (QuotientGroup.mk' _) (statedProj_mk_eq_one _)
    (isCoprimeCentralExt_of_coprime_hopfMultiplier hM π hπ hker) ρ hρ

end Model

section Catalog

/-- **The degree bound for `C_r(q) = PSp_{2r}(q)`** (`r ≥ 3`, `q` odd; plan §4 row `C_r`): for
every valid index, `DegreeBound (C r q) (degC r q) = q ^ (r − 1)`. -/
theorem degreeBound_typeC (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.C r q).Valid) :
    DegreeBound (ValidLieTypeIndex.Group ⟨LieTypeIndex.C r q, hv⟩) (degC r q.card) := by
  obtain ⟨hr, hp2⟩ := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  have : Finite ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.C r q, hv⟩) :=
    CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField _
  have hcard : Nat.card ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.C r q, hv⟩) =
      q.p ^ q.exponent := ValidLieTypeIndex.card_fixedField ⟨LieTypeIndex.C r q, hv⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  have hq : 5 ≤ q.p ^ q.exponent ∨ (q.p ^ q.exponent = 3 ∧ 3 ≤ m + 2) := by
    rcases five_le_or_eq_three_of_odd_prime_pow q.prime_p hp2 q.exponent_pos with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hr⟩
  have h := (degreeBound_statedProj_sp_odd q.prime_p q.exponent_pos hp2 hcard m hq).of_mulEquiv
    (CFSG.QuasithinUnique.SQTK.typeCGroupEquivStatedProj (m + 2) q hv).symm
  rwa [degC, PrimePower.card_def, show m + 2 - 1 = m + 1 by omega]

/-- **The degree bound for every type-`C` catalog entry**, on TauCeti's index group. -/
theorem degreeBound_typeC_all (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.C r q).Valid) :
    DegreeBound (CFSGIndex.lie ⟨LieTypeIndex.C r q, hv⟩).Group (degC r q.card) :=
  degreeBound_typeC r q hv

/-- The power `q = p ^ e ≠ 2` of `p = 2` has `e ≥ 2`. -/
theorem two_le_exponent_of_card_ne_two (q : PrimePower) (hp : q.p = 2) (hq : q.card ≠ 2) :
    2 ≤ q.exponent := by
  have he := q.exponent_pos
  by_contra h
  obtain h1 : q.exponent = 1 := by omega
  rw [PrimePower.card_def, hp, h1, pow_one] at hq
  exact hq rfl

/-- **The degree bound for `B₂(q) = PSp₄(q)`** (`q ≥ 4`; plan §4 row `B₂`): for every valid index,
`DegreeBound (B 2 q) (degB 2 q p e)`, i.e. `q` for `q` odd and `3 e + 1` for `q = 2 ^ e`. -/
theorem degreeBound_typeB_two (q : PrimePower) (hv : (LieTypeIndex.B 2 q).Valid) :
    DegreeBound (ValidLieTypeIndex.Group ⟨LieTypeIndex.B 2 q, hv⟩)
      (degB 2 q.card q.p q.exponent) := by
  have hvalid := (LieTypeIndex.valid_iff _).1 hv
  have hq2 : q.card ≠ 2 := fun h =>
    ((LieTypeIndex.inStandardRange_iff _).1 hvalid.1).2 ⟨rfl, h⟩
  have hq3 : q.card ≠ 3 := fun h =>
    hvalid.2 ((LieTypeIndex.isDuplicateRepresentative_iff _).2 ⟨rfl, h⟩)
  have : Finite ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B 2 q, hv⟩) :=
    CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField _
  have hcard : Nat.card ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B 2 q, hv⟩) =
      q.p ^ q.exponent := ValidLieTypeIndex.card_fixedField ⟨LieTypeIndex.B 2 q, hv⟩
  have e := CFSG.QuasithinUnique.SQTK.typeB2GroupEquivStatedProj q hv
  by_cases hp : q.p = 2
  · have hf := two_le_exponent_of_card_ne_two q hp hq2
    rw [hp] at hcard
    have h := (degreeBound_statedProj_sp_four_even hf hcard).of_mulEquiv e.symm
    simpa [degB, hp] using h
  · have hq : 5 ≤ q.p ^ q.exponent ∨ (q.p ^ q.exponent = 3 ∧ 3 ≤ 0 + 2) := by
      rcases five_le_or_eq_three_of_odd_prime_pow q.prime_p hp q.exponent_pos with h | h
      · exact Or.inl h
      · exact absurd (by rw [PrimePower.card_def, h]) hq3
    have h := (degreeBound_statedProj_sp_odd q.prime_p q.exponent_pos hp hcard 0 hq).of_mulEquiv
      e.symm
    simpa [degB, hp, PrimePower.card_def] using h

/-- **The degree bound for `B_r(2^f) ≅ Sp_{2r}(2^f)`, `r ≥ 3`** (plan §4 row `Sp_{2r}(2^f)`): for
every valid index other than `Sp₆(2)`, `DegreeBound (B r q) (degB r q 2 e) = q ^ (2 r − 4)`. -/
theorem degreeBound_typeB_even (r : ℕ) (q : PrimePower) (hv : (LieTypeIndex.B r q).Valid)
    (hp : q.p = 2) (hr : 3 ≤ r) (h32 : ¬(r = 3 ∧ q.card = 2)) :
    DegreeBound (ValidLieTypeIndex.Group ⟨LieTypeIndex.B r q, hv⟩)
      (degB r q.card q.p q.exponent) := by
  have : Finite ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B r q, hv⟩) :=
    CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField _
  have hcard : Nat.card ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B r q, hv⟩) =
      2 ^ q.exponent := by
    rw [← hp]
    exact ValidLieTypeIndex.card_fixedField ⟨LieTypeIndex.B r q, hv⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  have h32' : ¬(m = 0 ∧ q.exponent = 1) := fun h =>
    h32 ⟨by omega, by rw [PrimePower.card_def, hp, h.2, pow_one]⟩
  have h := (degreeBound_statedProj_sp_even q.exponent_pos hcard m h32').of_mulEquiv
    (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj (m + 3) q hv hp
      hr).symm
  rw [degB, ite_eq_right (by omega), PrimePower.card_def, hp, show 2 * (m + 3) - 4 = 2 * (m + 1) by
    omega]
  exact h

/-- **Type `C`, covers of order prime to `p`** (every valid index): `q ^ (r − 1) ≤ dim W`. -/
theorem le_finrank_typeC_of_coprime_ker (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.C r q).Valid) {L : Type} [Group L] [Finite L]
    (π : L →* ValidLieTypeIndex.Group ⟨LieTypeIndex.C r q, hv⟩) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center L) (hcop : Nat.Coprime q.p (Nat.card π.ker)) {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W))
    (hρ : Function.Injective ρ) : q.card ^ (r - 1) ≤ finrank ℂ W := by
  obtain ⟨hr, hp2⟩ := (LieTypeIndex.inStandardRange_iff _).1 ((LieTypeIndex.valid_iff _).1 hv).1
  have : Finite ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.C r q, hv⟩) :=
    CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField _
  have hcard : Nat.card ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.C r q, hv⟩) =
      q.p ^ q.exponent := ValidLieTypeIndex.card_fixedField ⟨LieTypeIndex.C r q, hv⟩
  have : CharP ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.C r q, hv⟩) q.p :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic q.prime_p
      q.exponent_pos hcard
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  have h := le_finrank_statedProj_sp_odd_of_cover q.prime_p hp2 m
    (IsCoprimeCentralExt.map_mulEquiv ⟨hπ, hker, hcop⟩
      (CFSG.QuasithinUnique.SQTK.typeCGroupEquivStatedProj (m + 2) q hv)) ρ hρ
  rw [hcard, ← PrimePower.card_def] at h
  rwa [show m + 2 - 1 = m + 1 by omega]

/-- **`B_r(2^f) ≅ Sp_{2r}(2^f)`, `r ≥ 3`, covers of odd order** (every valid index, including
`Sp₆(2)`): `q ^ (2 r − 4) ≤ dim W`. -/
theorem le_finrank_typeB_even_of_coprime_ker (r : ℕ) (q : PrimePower)
    (hv : (LieTypeIndex.B r q).Valid) (hp : q.p = 2) (hr : 3 ≤ r) {L : Type} [Group L]
    [Finite L] (π : L →* ValidLieTypeIndex.Group ⟨LieTypeIndex.B r q, hv⟩)
    (hπ : Function.Surjective π) (hker : π.ker ≤ Subgroup.center L)
    (hcop : Nat.Coprime q.p (Nat.card π.ker)) {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W)) (hρ : Function.Injective ρ) :
    q.card ^ (2 * r - 4) ≤ finrank ℂ W := by
  have : Finite ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B r q, hv⟩) :=
    CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField _
  have hcard : Nat.card ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B r q, hv⟩) =
      q.p ^ q.exponent := ValidLieTypeIndex.card_fixedField ⟨LieTypeIndex.B r q, hv⟩
  have : CharP ↥(ValidLieTypeIndex.fixedField ⟨LieTypeIndex.B r q, hv⟩) 2 := by
    rw [← hp]
    exact CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic q.prime_p
      q.exponent_pos hcard
  rw [hp] at hcop
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  have h := le_finrank_statedProj_sp_even_of_cover m
    (IsCoprimeCentralExt.map_mulEquiv ⟨hπ, hker, hcop⟩
      (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj (m + 3) q hv hp
        hr)) ρ hρ
  rw [hcard, ← PrimePower.card_def] at h
  rwa [show 2 * (m + 3) - 4 = 2 * (m + 1) by omega]

/-- **`Sp₆(2)`, covers of odd order** (plan §5 row `Sp₆(2)`; `B 3 q`, `q = 2`): every faithful
complex representation of a finite central extension of `Sp₆(2)` whose kernel has odd order has
dimension at least `4 = 2 ^ 2`. (The exceptional double cover, and the bound `5 = R₆₀`, are left
to the special-group package.) -/
theorem le_finrank_typeB_three_two_of_odd_ker (q : PrimePower)
    (hv : (LieTypeIndex.B 3 q).Valid) (hq : q.card = 2) {L : Type} [Group L] [Finite L]
    (π : L →* ValidLieTypeIndex.Group ⟨LieTypeIndex.B 3 q, hv⟩) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center L) (hodd : Odd (Nat.card π.ker)) {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : L →* (W ≃ₗ[ℂ] W))
    (hρ : Function.Injective ρ) : 4 ≤ finrank ℂ W := by
  have hp : q.p = 2 := by
    have hdvd : q.p ∣ 2 := by
      rw [← hq, PrimePower.card_def]
      exact dvd_pow_self _ q.exponent_pos.ne'
    exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).mp hdvd
  have h := le_finrank_typeB_even_of_coprime_ker 3 q hv hp le_rfl π hπ hker
    (by rw [hp, Nat.coprime_two_left]; exact hodd) ρ hρ
  rwa [hq] at h

end Catalog

end ShortestVectorLIP.Degree
