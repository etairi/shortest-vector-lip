import CFSGCorollary.LieType.Twisted.TrialityD4.TwoGenerated
import CFSGCorollary.LieType.Twisted.TrialityD4.RootGroups
import CFSG.Adapters.TauCetiExceptional.EvenAll
import CFSG.LieType.Steinberg.TwistedD4.Quasisimple
import ShortestVectorLIPWithCFSG.Degree.Twisted.Multiplier
import ShortestVectorLIP.Groups.Degree.Twisted.Torus
import ShortestVectorLIP.Groups.Degree.Arith.Formulas

/-!
# Degree bounds for the triality groups `³D₄(q)` (M10 data plan §4, row `³D₄`)

`DegreeBound` for TauCeti's catalog groups `trialityD4 q` with the bound `q³ − 1`
(`degTrialityD4 q`), configuration (R) of the plan. The model is CFSG's `twistedGroup σ` (the
fixed points of the triality twist `σ`, `σ c = c ^ q`, on the adjoint group of type `D₄` over
`K = GF(q³)`), which maps onto the catalog group with central kernel
(`CFSG.LieType.Steinberg.TwistedD4.twistedGroupEquivDerived` and
`CFSG.TauCetiBridge.Even.chevalleyBridgesAll.trialityD4`, as in
`CFSGCorollary.twoGenerated_trialityD4`).

The short root group `c ↦ xS c` of the root `d01` (`CFSG.LieType.Steinberg.CentralExt.
TrialityClosed.xS`, a root group over `K`) is additive of exponent `p`, and the torus element
`tor s t` scales it by `s⁻¹ t²` (`tor_conj_xS`, `chi_d01`). With `s = N(t) = t^(1 + q + q²)` the
scalar is `t^(-(q² + q − 1))`, and `q² + q − 1` is prime to `q³ − 1`
(`coprime_pow_three_sub_one_sq_add_sub_one`), so these scalars are pairwise distinct for
`t ∈ Kˣ`: toolkit T0 + T1 gives `q³ − 1` for all central extensions of order prime to `p`. The
Schur multiplier is trivial (`coprime_natCard_hopfMultiplier_trialityD4`).

## Main results

* `sub_one_le_finrank_trialityD4_of_cover`, `degreeBound_trialityD4_all`:
  `DegreeBound (CFSGIndex.lie ⟨trialityD4 q, hv⟩).Group (degTrialityD4 q.card)`.

## References

* `docs/notes/M10-data-plan.md`, §4 (row `³D₄`).
-/

namespace ShortestVectorLIP.Degree

open Module TauCeti
open CFSG.LieType.Steinberg.TwistedD4 (twistedGroup fixedUnits)
open CFSG.LieType.Steinberg.CentralExt.TrialityClosed (xS tor isRoot_d01 rho_d01 xS_add
  xS_eq_one tor_conj_xS chi_d01 normU normU_mem_fixedUnits normU_eq_pow)

/-- `q² + q − 1` is prime to `q³ − 1` (`q ≥ 2`): with `q = r + 1`, `q³ − 1 = r (r² + 3r + 3)` and
`q² + q − 1 = r² + 3r + 1 = r (r + 3) + 1`, which is odd. -/
theorem coprime_pow_three_sub_one_sq_add_sub_one {q : ℕ} (hq : 2 ≤ q) :
    Nat.Coprime (q ^ 3 - 1) (q ^ 2 + q - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have e1 : (r + 1) ^ 3 - 1 = r * (r ^ 2 + 3 * r + 3) := by
    have : (r + 1) ^ 3 = r * (r ^ 2 + 3 * r + 3) + 1 := by ring
    omega
  have e2 : (r + 1) ^ 2 + (r + 1) - 1 = r ^ 2 + 3 * r + 1 := by
    have : (r + 1) ^ 2 + (r + 1) = r ^ 2 + 3 * r + 1 + 1 := by ring
    omega
  rw [e1, e2]
  apply Nat.Coprime.mul_left
  · have : r ^ 2 + 3 * r + 1 = (r + 3) * r + 1 := by ring
    rw [this]
    simp
  · have h2 : (r ^ 2 + 3 * r + 1) + 2 = r ^ 2 + 3 * r + 3 := by ring
    rw [← h2]
    have hodd : ¬ 2 ∣ r ^ 2 + 3 * r + 1 := by
      intro h
      have : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
      have e : r ^ 2 + 3 * r + 1 = r * (r + 1) + (2 * r + 1) := by ring
      omega
    rw [add_comm, Nat.coprime_add_self_left]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd

/-- A group element whose image under an isomorphism is central is central. -/
theorem mem_center_of_mulEquiv_mem_center {G H : Type*} [Group G] [Group H] (f : G ≃* H)
    {g : G} (hg : f g ∈ Subgroup.center H) : g ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff] at hg ⊢
  intro x
  apply f.injective
  rw [map_mul, map_mul, hg]

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- **The degree bound for the central extensions of order prime to `p` of quotients of the
triality group** (plan §4, row `³D₄`, configuration (R)): let `F` be a finite field of
characteristic `p` with `q³` elements and `σ c = c ^ q`, `φ : twistedGroup σ →* X` a homomorphism
with central kernel, and `π : L →* X` a central extension whose kernel has order prime to `p`.
Every faithful representation of `L` has dimension at least `q³ − 1`. -/
theorem sub_one_le_finrank_trialityD4_of_cover [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K W] {F : Type} [Field F] [Finite F] {p q : ℕ} [CharP F p]
    {σ : F →+* F} (hq : 2 ≤ q) (hF : Nat.card F = q ^ 3) (hσq : ∀ c : F, σ c = c ^ q)
    {X : Type*} [Group X] (φ : twistedGroup σ →* X)
    (hφ : φ.ker ≤ Subgroup.center (twistedGroup σ)) {L : Type*} [Group L] [Finite L]
    {π : L →* X} (hπ : IsCoprimeCentralExt π p) (ρ : L →* (W ≃ₗ[K] W))
    (hρ : Function.Injective ρ) : q ^ 3 - 1 ≤ finrank K W := by
  have hσ : ∀ c : F, σ (σ (σ c)) = c :=
    CFSG.LieType.Steinberg.TwistedD4.sigma_three_of_card hF hσq
  set x : F → twistedGroup σ := xS hσ isRoot_d01 rho_d01 with hx
  have hx0 : x 0 = 1 := by
    have h := xS_add hσ isRoot_d01 rho_d01 (0 : F) 0
    rw [add_zero] at h
    exact left_eq_mul.mp h
  have hxn : ∀ (n : ℕ) (c : F), x c ^ n = x (n * c) := by
    intro n c
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul, hx0]
    | succ n ih => rw [pow_succ, ih, ← xS_add, Nat.cast_succ, add_one_mul]
  have hxinj : Function.Injective x := by
    intro a b h
    have h1 : x (a - b) = 1 := by
      have := xS_add hσ isRoot_d01 rho_d01 (a - b) b
      rw [sub_add_cancel, ← hx, h] at this
      exact right_eq_mul.mp this
    exact sub_eq_zero.mp (xS_eq_one hσ isRoot_d01 rho_d01 h1)
  -- the torus elements `tor (N t) t` and their scalars `N(t)⁻¹ t²`
  let s : Fˣ → fixedUnits σ := fun t => ⟨normU σ t, normU_mem_fixedUnits hσ t⟩
  let c : Fˣ → F := fun t => (((s t : Fˣ)⁻¹ * t ^ 2 : Fˣ) : F)
  have hconj : ∀ t a, tor hσ (s t) t * x a * (tor hσ (s t) t)⁻¹ = x (c t * a) := by
    intro t a
    rw [hx, tor_conj_xS, chi_d01]
  have hcpow : ∀ t : Fˣ, ((s t : Fˣ)⁻¹ * t ^ 2 : Fˣ) = (t ^ (q ^ 2 + q - 1))⁻¹ := by
    intro t
    have hs : (s t : Fˣ) = t ^ (1 + q + q ^ 2) := normU_eq_pow hσq t
    rw [hs, show 1 + q + q ^ 2 = (q ^ 2 + q - 1) + 2 by omega, pow_add, mul_inv_rev,
      mul_comm (t ^ 2)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have hcard : Nat.card Fˣ = q ^ 3 - 1 := by rw [Nat.card_units, hF]
  have hcinj : Function.Injective c := by
    intro t u h
    have h1 : ((s t : Fˣ)⁻¹ * t ^ 2 : Fˣ) = (s u : Fˣ)⁻¹ * u ^ 2 := Units.ext h
    rw [hcpow, hcpow, inv_inj] at h1
    have hcop : (Nat.card Fˣ).Coprime (q ^ 2 + q - 1) := by
      rw [hcard]
      exact coprime_pow_three_sub_one_sq_add_sub_one hq
    exact (powCoprime hcop).injective h1
  -- the root element `x 1` is not central
  have hq3 : 4 < q ^ 3 := by
    have : 2 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
    omega
  have : Nontrivial Fˣ := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t₁, ht₁⟩ := exists_ne (1 : Fˣ)
  have hc1 : c t₁ ≠ 1 := by
    intro h
    have h1 : c 1 = 1 := by simp [c, s, normU]
    exact ht₁ (hcinj (h.trans h1.symm))
  have hz₀ : φ (x 1) ≠ 1 := by
    intro h1
    refine not_mem_center_of_conj_ne (hconj t₁ 1) ?_ (hφ (MonoidHom.mem_ker.mpr h1))
    intro h2
    exact hc1 (by simpa using hxinj h2)
  have key := card_le_finrank_of_root_torus_of_cover hπ ρ hρ (fun a => φ (x a))
    (fun t => φ (tor hσ (s t) t)⁻¹) c
    (fun a => ⟨1, by rw [pow_one, ← map_pow, hxn, CharP.cast_eq_zero, zero_mul, hx0, map_one]⟩)
    (fun a b => by rw [hx, xS_add, map_mul]) hcinj
    (fun t => Units.ne_zero _)
    (fun t a => by rw [← map_inv φ, inv_inv, ← map_mul, ← map_mul, hconj]) hz₀
  rwa [hcard] at key

/-- **`DegreeBound` for the triality groups `³D₄(q)`** (plan §4, row `³D₄`): every faithful
irreducible complex representation of every finite perfect central extension of the catalog
group has dimension at least `degTrialityD4 q = q³ − 1`. -/
theorem degreeBound_trialityD4_all (q : PrimePower) (hv : (LieTypeIndex.trialityD4 q).Valid) :
    DegreeBound (CFSGIndex.lie ⟨.trialityD4 q, hv⟩).Group (degTrialityD4 q.card) := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hK : Nat.card (GaloisField q.p (3 * q.exponent)) = q.card ^ 3 := by
    rw [GaloisField.card _ _ (by have := q.exponent_pos; omega), PrimePower.card_def,
      ← pow_mul, mul_comm]
  set F := GaloisField q.p (3 * q.exponent)
  let σ : F →+* F := iterateFrobenius F q.p q.exponent
  have hσ (x : F) : σ x = x ^ q.card := by
    rw [PrimePower.card_def]
    exact iterateFrobenius_def q.p q.exponent x
  have hq2 : 2 ≤ q.card := by
    rw [PrimePower.card_def]
    calc 2 ≤ q.p := q.prime_p.two_le
      _ = q.p ^ 1 := (pow_one _).symm
      _ ≤ q.p ^ q.exponent := Nat.pow_le_pow_right q.prime_p.pos q.exponent_pos
  obtain ⟨e⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.trialityD4 q hv F hK σ hσ
  let f := CFSG.LieType.Steinberg.TwistedD4.twistedGroupEquivDerived σ hq2 hK hσ
  let φ := e.toMonoidHom.comp ((QuotientGroup.mk' (Subgroup.center _)).comp f.toMonoidHom)
  have hφ : φ.ker ≤ Subgroup.center (twistedGroup σ) := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hg
    exact mem_center_of_mulEquiv_mem_center f hg
  refine degreeBound_of_coprime_hopfMultiplier (coprime_natCard_hopfMultiplier_trialityD4 q hv)
    fun L _ _ π hπ W _ _ _ ρ hρ => ?_
  exact sub_one_le_finrank_trialityD4_of_cover hq2 hK hσ φ hφ hπ ρ hρ

end ShortestVectorLIP.Degree
