import ShortestVectorLIP.Groups.HM16.Structure.CommForm
import ShortestVectorLIP.Groups.HM16.Structure.Clifford
import ShortestVectorLIP.Groups.HM16.Interfaces

/-!
# The order of `C / B` (M5, workstream WS1)

[Ser96, Lemma 2.2(i)]: `C / B` embeds in `∏_{q ∣ e} Sp(2 v_q(e), q)` as a completely reducible
subgroup. In the abstract setting `SupData G A B C` with `|B / A| = e²`, the exponent of `B / A`
dividing `rad e`, `A` cyclic and `C_C(B / A) = B`:

* `SupData.natCard_Wq`: `|W q| = q ^ (2 v_q(e))` (`W q` is the Sylow `q`-subgroup of `B / A`);
* `SupData.isCompletelyReducibleLin_range_ρ`: the image of `G` in `GL(W q)` is completely
  reducible (the radical argument: for a `G`-invariant `U`, the preimage of `U ∩ U^⊥` is an abelian
  subgroup normalized by `G` and containing `A`, hence equal to `A`);
* `SupData.natCard_C_le`: `|C| ≤ (∏_{q ∣ e} N q) |B|` whenever `SolvableSpBound q (2 v_q(e)) (N q)`
  for each `q ∣ e` (the shape of `SeressData.CardCBound`).
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement

/-- `rad e = q · rad'`, with `rad'` coprime to `q`. -/
theorem prod_primeFactors_eq_mul_erase' {e q : ℕ} (hq : q ∈ e.primeFactors) :
    ∏ p ∈ e.primeFactors, p = q * ∏ p ∈ e.primeFactors.erase q, p :=
  (Finset.mul_prod_erase _ _ hq).symm

theorem coprime_prod_erase' {e q : ℕ} (hq : q ∈ e.primeFactors) :
    Nat.Coprime q (∏ p ∈ e.primeFactors.erase q, p) := by
  refine Nat.Coprime.prod_right fun p hp => ?_
  obtain ⟨hpq, hp⟩ := Finset.mem_erase.mp hp
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
    (Nat.prime_of_mem_primeFactors hp)).mpr (Ne.symm hpq)

namespace SupData

section General

variable {Γ : Type*} [Group Γ] {G A B C : Subgroup Γ} (D : SupData G A B C)
include D

/-- **`W q` is the Sylow `q`-subgroup**: `|W q| = q ^ (2 v_q(e))`. -/
theorem natCard_Wq [Finite B] {e : ℕ} (he : Nat.card (B ⧸ D.AB) = e ^ 2)
    (hrad : ∀ y : B ⧸ D.AB, y ^ (∏ p ∈ e.primeFactors, p) = 1) {q : ℕ}
    (hq : q ∈ e.primeFactors) : Nat.card (D.Wq q) = q ^ (2 * e.factorization q) := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqp⟩
  have hpg : IsPGroup q (D.Wq q) := fun y => ⟨1, Subtype.ext (by rw [pow_one]; exact y.2)⟩
  obtain ⟨S, hS⟩ := hpg.exists_le_sylow
  have hSW : (S : Subgroup (B ⧸ D.AB)) ≤ D.Wq q := by
    intro z hz
    obtain ⟨k, hk⟩ := S.isPGroup ⟨z, hz⟩
    have hzk : z ^ q ^ k = 1 := congrArg Subtype.val hk
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hqp).mp (orderOf_dvd_of_pow_eq_one hzk)
    have hdvd : orderOf z ∣ q * ∏ p ∈ e.primeFactors.erase q, p := by
      rw [← prod_primeFactors_eq_mul_erase' hq]
      exact orderOf_dvd_of_pow_eq_one (hrad z)
    rw [hj] at hdvd
    have hq1 : q ^ j ∣ q := by
      rcases j with _ | j
      · exact one_dvd q
      · have hcop : Nat.Coprime (q ^ (j + 1)) (∏ p ∈ e.primeFactors.erase q, p) :=
          Nat.Coprime.pow_left _ (coprime_prod_erase' hq)
        exact hcop.dvd_of_dvd_mul_right hdvd
    rw [mem_Wq, ← orderOf_dvd_iff_pow_eq_one, hj]
    exact hq1
  have hSeq : (S : Subgroup (B ⧸ D.AB)) = D.Wq q := le_antisymm hSW hS
  rw [← hSeq, Sylow.card_eq_multiplicity, he, Nat.factorization_pow]
  rfl

/-- `dim W q = 2 v_q(e)`. -/
theorem finrank_Wq [Finite B] {e : ℕ} (he : Nat.card (B ⧸ D.AB) = e ^ 2)
    (hrad : ∀ y : B ⧸ D.AB, y ^ (∏ p ∈ e.primeFactors, p) = 1) {q : ℕ}
    (hq : q ∈ e.primeFactors) [Fact q.Prime] :
    Module.finrank (ZMod q) (Additive (D.Wq q)) = 2 * e.factorization q := by
  have hfin : Module.Finite (ZMod q) (Additive (D.Wq q)) := Module.Finite.of_finite
  have h := Module.natCard_eq_pow_finrank (K := ZMod q) (V := Additive (D.Wq q))
  rw [Nat.card_zmod, show Nat.card (Additive (D.Wq q)) = Nat.card (D.Wq q) from rfl,
    D.natCard_Wq he hrad hq] at h
  exact (Nat.pow_right_injective (Nat.prime_of_mem_primeFactors hq).two_le h).symm

/-! ### Complete reducibility -/

variable {q : ℕ} [Fact q.Prime]

/-- **The radical argument** ([Ser96, Lemma 2.2(i)]): the image of `G` in `GL(W q)` is
completely reducible. -/
theorem isCompletelyReducibleLin_range_ρ [Finite B] (hμ : Nat.card (D.μq q) = q) :
    IsCompletelyReducibleLin (D.ρ q).range := by
  intro U hU
  set U' := (D.ω hμ).orthogonal U with hU'
  have hinvG : ∀ g : G, ∀ u ∈ U, D.ρ q g u ∈ U := fun g u hu => hU _ ⟨g, rfl⟩ u hu
  have hU'inv : IsInvariantLin (D.ρ q).range U' := by
    rintro _ ⟨g, rfl⟩ w hw
    rw [hU', LinearMap.BilinForm.mem_orthogonal_iff] at hw ⊢
    intro u hu
    have hu' : D.ρ q g⁻¹ u ∈ U := hinvG g⁻¹ u hu
    have := (D.ω_ρ_eq_zero_iff hμ g (D.ρ q g⁻¹ u) w).mpr (hw _ hu')
    have hcancel : D.ρ q g (D.ρ q g⁻¹ u) = u := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    rwa [hcancel] at this
  refine ⟨U', hU'inv, ?_⟩
  have hrefl := (D.ω_isAlt hμ).isRefl
  refine LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hrefl
    (LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal _ hrefl ?_)
  -- `U ∩ U^⊥ = 0`
  rw [Submodule.disjoint_def]
  intro u hu hu'
  -- the preimage `X` of `U ∩ U^⊥` in `B`
  let T : Subgroup (D.Wq q) := AddSubgroup.toSubgroup' (U ⊓ U').toAddSubgroup
  have hmemT : ∀ t : D.Wq q, t ∈ T ↔ Additive.ofMul t ∈ U ⊓ U' := fun t => Iff.rfl
  let X : Subgroup Γ := ((T.map (D.Wq q).subtype).comap (QuotientGroup.mk' D.AB)).map B.subtype
  have hmemX : ∀ x : Γ, x ∈ X ↔ ∃ hx : x ∈ B, ∃ t ∈ T,
      (t : B ⧸ D.AB) = QuotientGroup.mk ⟨x, hx⟩ := by
    intro x
    simp only [X, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply]
    constructor
    · rintro ⟨y, ⟨t, ht, hty⟩, rfl⟩
      exact ⟨y.2, t, ht, hty⟩
    · rintro ⟨hx, t, ht, hty⟩
      exact ⟨⟨x, hx⟩, ⟨t, ht, hty⟩, rfl⟩
  have hXA : X ≤ A := by
    refine D.A_max X (fun x hx => D.B_le_G ((hmemX x).mp hx).1) ?_ ?_ ?_
    · intro g hg x hx
      obtain ⟨hxB, t, ht, hty⟩ := (hmemX x).mp hx
      refine (hmemX _).mpr ⟨D.B_norm g hg x hxB, D.τW q ⟨g, hg⟩ t, ?_, ?_⟩
      · rw [hmemT] at ht ⊢
        exact ⟨hU _ ⟨⟨g, hg⟩, rfl⟩ _ ht.1, hU'inv _ ⟨⟨g, hg⟩, rfl⟩ _ ht.2⟩
      · change D.τ ⟨g, hg⟩ t = _
        rw [hty, τ_mk]
        rfl
    · intro x hx y hy
      obtain ⟨hxB, t, ht, hty⟩ := (hmemX x).mp hx
      obtain ⟨hyB, s, hs, hsy⟩ := (hmemX y).mp hy
      have h0 : D.ω hμ (Additive.ofMul t) (Additive.ofMul s) = 0 := by
        have h2 : Additive.ofMul s ∈ (D.ω hμ).orthogonal U := ((hmemT s).mp hs).2
        rw [LinearMap.BilinForm.mem_orthogonal_iff] at h2
        exact h2 _ ((hmemT t).mp ht).1
      rw [D.ω_eq_zero_iff] at h0
      change D.κ (t : B ⧸ D.AB) (s : B ⧸ D.AB) = 1 at h0
      rw [hty, hsy] at h0
      have := congrArg Subtype.val h0
      rw [κ_mk, OneMemClass.coe_one, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    · intro a ha
      refine (hmemX a).mpr ⟨D.A_le_B ha, 1, T.one_mem, ?_⟩
      rw [OneMemClass.coe_one, eq_comm, D.mk_eq_one_iff]
      exact ha
  -- conclude
  set t := Additive.toMul u
  have ht : t ∈ T := (hmemT t).mpr ⟨hu, hu'⟩
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (t : B ⧸ D.AB)
  have hxX : (x : Γ) ∈ X := (hmemX x).mpr ⟨x.2, t, ht, hx.symm⟩
  have h1 : (t : B ⧸ D.AB) = 1 := by
    rw [← hx]
    exact (D.mk_eq_one_iff x).mpr (hXA hxX)
  change Additive.ofMul t = Additive.ofMul 1
  exact congrArg _ (Subtype.ext h1)

/-- The image of `C` in `GL(W q)`. -/
noncomputable def ρC (q : ℕ) : C →* (Additive (D.Wq q) ≃ₗ[ZMod q] Additive (D.Wq q)) :=
  (D.ρ q).comp (Subgroup.inclusion D.C_le_G)

theorem ρC_range_le (q : ℕ) : (D.ρC q).range ≤ (D.ρ q).range := by
  rintro _ ⟨c, rfl⟩
  exact ⟨_, rfl⟩

theorem ρC_range_normalizes (q : ℕ) :
    ∀ h ∈ (D.ρ q).range, ∀ n ∈ (D.ρC q).range, h * n * h⁻¹ ∈ (D.ρC q).range := by
  rintro _ ⟨g, rfl⟩ _ ⟨c, rfl⟩
  refine ⟨⟨g * c * (g : Γ)⁻¹, D.C_norm g g.2 c c.2⟩, ?_⟩
  simp only [ρC, MonoidHom.coe_comp, Function.comp_apply]
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1


end General

/-! ### The bound on `|C / B|` -/

section Count

variable {Γ : Type} [Group Γ] {G A B C : Subgroup Γ} (D : SupData G A B C)
include D

/-- `μ_q(A)` has order `q` for every prime `q ∣ e`. -/
theorem natCard_μq_of_mem [Finite B] [IsCyclic A] {e : ℕ} (he : Nat.card (B ⧸ D.AB) = e ^ 2)
    {q : ℕ} (hq : q ∈ e.primeFactors) : Nat.card (D.μq q) = q := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  obtain ⟨a, ha, hord⟩ := D.exists_orderOf_eq_of_dvd hqp
    (by rw [he]; exact dvd_pow (Nat.dvd_of_mem_primeFactors hq) two_ne_zero)
  have : Finite A :=
    Finite.of_injective (Subgroup.inclusion D.A_le_B) (Subgroup.inclusion_injective _)
  exact D.natCard_μq hqp ha hord

theorem isSolvable_C : Group.IsSolvable C := by
  have := D.solvable
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective D.C_le_G)

/-- **One prime**: the image of `C` in `GL(W q)` has order at most `N q`. -/
theorem natCard_range_ρC_le [Finite B] [IsCyclic A] {e : ℕ} (he : Nat.card (B ⧸ D.AB) = e ^ 2)
    (hrad : ∀ y : B ⧸ D.AB, y ^ (∏ p ∈ e.primeFactors, p) = 1) {q : ℕ} (hq : q ∈ e.primeFactors)
    {Nq : ℕ} (hN : SolvableSpBound q (2 * e.factorization q) Nq) :
    Nat.card (D.ρC q).range ≤ Nq := by
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  have hμ := D.natCard_μq_of_mem he hq
  have hfin : FiniteDimensional (ZMod q) (Additive (D.Wq q)) := Module.Finite.of_finite
  have hsolv : Group.IsSolvable (D.ρC q).range := by
    have := D.isSolvable_C
    exact Group.isSolvable_of_surjective (D.ρC q).rangeRestrict_surjective
  refine hN (Additive (D.Wq q)) (D.finrank_Wq he hrad hq) (D.ω hμ) (D.ω_isAlt hμ)
    (D.ω_nondegenerate hμ (coprime_prod_erase' hq) ?_) (D.ρC q).range ?_ hsolv
    ((D.isCompletelyReducibleLin_range_ρ hμ).of_normalizes (D.ρC_range_le q)
      (D.ρC_range_normalizes q))
  · intro y
    rw [← prod_primeFactors_eq_mul_erase' hq]
    exact hrad y
  · rintro _ ⟨c, rfl⟩ u w
    exact D.ω_ρ_of_mem_C hμ (Subgroup.inclusion D.C_le_G c) c.2 u w

/-- An automorphism `τ_c` fixing every `W q`, `q ∣ e`, is trivial on `B / A`. -/
theorem τ_eq_of_fix [Finite B] {e : ℕ} (he : Nat.card (B ⧸ D.AB) = e ^ 2)
    (hrad : ∀ y : B ⧸ D.AB, y ^ (∏ p ∈ e.primeFactors, p) = 1) (g : G)
    (hfix : ∀ q ∈ e.primeFactors, ∀ y ∈ D.Wq q, D.τ g y = y) (y : B ⧸ D.AB) : D.τ g y = y := by
  classical
  set w := D.τ g y * y⁻¹ with hw
  have hwq : ∀ q ∈ e.primeFactors, w ^ (∏ p ∈ e.primeFactors.erase q, p) = 1 := by
    intro q hq
    set rq := ∏ p ∈ e.primeFactors.erase q, p
    have hmem : y ^ rq ∈ D.Wq q := by
      rw [mem_Wq, ← pow_mul, mul_comm, ← prod_primeFactors_eq_mul_erase' hq]
      exact hrad y
    rw [hw, mul_pow, ← map_pow, hfix q hq _ hmem, inv_pow, mul_inv_cancel]
  have he0 : e ≠ 0 := by
    rintro rfl
    have : 0 < Nat.card (B ⧸ D.AB) := Nat.card_pos
    rw [he] at this
    simp at this
  by_contra hne
  have hw1 : w ≠ 1 := by
    intro h
    apply hne
    rw [hw, mul_inv_eq_one] at h
    exact h
  have hord : orderOf w ≠ 1 := fun h => hw1 (orderOf_eq_one_iff.mp h)
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hord
  have hpr : p ∣ ∏ p ∈ e.primeFactors, p := hpdvd.trans (orderOf_dvd_of_pow_eq_one (hrad w))
  have hpe : p ∈ e.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpr.trans (Nat.prod_primeFactors_dvd e), he0⟩
  have hp' : p ∣ ∏ q ∈ e.primeFactors.erase p, q :=
    hpdvd.trans (orderOf_dvd_of_pow_eq_one (hwq p hpe))
  have := Nat.Coprime.eq_one_of_dvd (coprime_prod_erase' hpe) hp'
  exact hp.one_lt.ne' this

/-- **Faithfulness on the `W q`**: an element of `C` acting trivially on every `W q`, `q ∣ e`,
lies in `B`. -/
theorem mem_B_of_forall_ρC_eq_one [Finite B] {e : ℕ} (he : Nat.card (B ⧸ D.AB) = e ^ 2)
    (hrad : ∀ y : B ⧸ D.AB, y ^ (∏ p ∈ e.primeFactors, p) = 1)
    (hfaith : ∀ c ∈ C, (∀ x ∈ B, ⁅c, x⁆ ∈ A) → c ∈ B) (c : C)
    (hc : ∀ q ∈ e.primeFactors, D.ρC q c = 1) : (c : Γ) ∈ B := by
  have hfix : ∀ q ∈ e.primeFactors, ∀ y ∈ D.Wq q,
      D.τ (Subgroup.inclusion D.C_le_G c) y = y := by
    intro q hq y hy
    have h2 := congrArg (fun φ : Additive (D.Wq q) ≃ₗ[ZMod q] Additive (D.Wq q) =>
      D.pt (φ (Additive.ofMul ⟨y, hy⟩))) (hc q hq)
    exact h2
  refine hfaith c c.2 fun x hx => ?_
  have h3 := D.τ_eq_of_fix he hrad _ hfix (QuotientGroup.mk ⟨x, hx⟩)
  rw [τ_mk, QuotientGroup.eq] at h3
  simp only [AB, Subgroup.mem_subgroupOf, conjB, MonoidHom.coe_mk, OneHom.coe_mk,
    Subgroup.coe_inclusion] at h3
  have h4 := D.A_norm x (D.B_le_G hx) _ (A.inv_mem h3)
  have h5 : ⁅(c : Γ), x⁆ = x * ((c * x * (c : Γ)⁻¹)⁻¹ * x)⁻¹ * x⁻¹ := by
    rw [commutatorElement_def]
    group
  rw [h5]
  exact h4

/-- Elements of `B` act trivially on `B / A` (which is abelian). -/
theorem ρC_eq_one_of_mem_B (q : ℕ) (c : C) (hc : (c : Γ) ∈ B) : D.ρC q c = 1 := by
  refine LinearEquiv.ext fun u => ?_
  change Additive.ofMul _ = Additive.ofMul _
  congr 1
  apply Subtype.ext
  change D.τ (Subgroup.inclusion D.C_le_G c) (D.pt u) = D.pt u
  induction D.pt u using QuotientGroup.induction_on with | H x =>
  rw [τ_mk]
  have : D.conjB (Subgroup.inclusion D.C_le_G c) x = ⟨c, hc⟩ * x * (⟨c, hc⟩ : B)⁻¹ := rfl
  rw [this, QuotientGroup.mk_mul, QuotientGroup.mk_mul, mul_comm (QuotientGroup.mk _ : B ⧸ D.AB)]
  simp only [QuotientGroup.mk_inv, mul_inv_cancel_right]

/-- **[Ser96, Lemma 2.2(i)], order form**: `|C| ≤ (∏_{q ∣ e} N q) |B|` when, for each prime
`q ∣ e`, solvable completely reducible isometry groups of symplectic `𝔽_q`-spaces of dimension
`2 v_q(e)` have order at most `N q`. -/
theorem natCard_C_le [Finite B] [IsCyclic A] {e : ℕ} (he : Nat.card (B ⧸ D.AB) = e ^ 2)
    (hrad : ∀ y : B ⧸ D.AB, y ^ (∏ p ∈ e.primeFactors, p) = 1)
    (hfaith : ∀ c ∈ C, (∀ x ∈ B, ⁅c, x⁆ ∈ A) → c ∈ B)
    (N : ℕ → ℕ) (hN : ∀ q ∈ e.primeFactors, SolvableSpBound q (2 * e.factorization q) (N q)) :
    Nat.card C ≤ (∏ q ∈ e.primeFactors, N q) * Nat.card B := by
  classical
  let prodHom : C →* ((q : e.primeFactors) →
      (Additive (D.Wq (q : ℕ)) ≃ₗ[ZMod (q : ℕ)] Additive (D.Wq (q : ℕ)))) :=
    MonoidHom.pi fun q => D.ρC q
  -- the kernel lies in `B`
  have hker : prodHom.ker ≤ B.subgroupOf C := by
    intro c hc
    rw [MonoidHom.mem_ker] at hc
    rw [Subgroup.mem_subgroupOf]
    exact D.mem_B_of_forall_ρC_eq_one he hrad hfaith c fun q hq => congrFun hc ⟨q, hq⟩
  -- counting
  have hfinB : Finite (B.subgroupOf C) :=
    Finite.of_equiv _ (Subgroup.subgroupOfEquivOfLe D.B_le_C).toEquiv.symm
  have hcardB : Nat.card (B.subgroupOf C) = Nat.card B :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe D.B_le_C).toEquiv
  have h1 : Nat.card C = Nat.card prodHom.range * Nat.card prodHom.ker := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange prodHom).toEquiv,
      ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
  have h2 : Nat.card prodHom.ker ≤ Nat.card B := hcardB ▸ Subgroup.card_le_of_le hker
  have hfinR : ∀ q : e.primeFactors, Finite (D.ρC q).range := fun q => by
    have : Finite (Additive (D.Wq (q : ℕ)) ≃ₗ[ZMod (q : ℕ)] Additive (D.Wq (q : ℕ))) :=
      Finite.of_injective (fun φ => (φ : Additive (D.Wq (q : ℕ)) → Additive (D.Wq (q : ℕ))))
        DFunLike.coe_injective
    infer_instance
  have h3 : Nat.card prodHom.range ≤ ∏ q : e.primeFactors, Nat.card (D.ρC q).range := by
    rw [← Nat.card_pi]
    refine Nat.card_le_card_of_injective (fun φ q => ⟨φ.1 q, ?_⟩) ?_
    · obtain ⟨c, hc⟩ := φ.2
      exact ⟨c, by rw [← hc]; rfl⟩
    · intro φ ψ h
      exact Subtype.ext (funext fun q => congrArg Subtype.val (congrFun h q))
  have h4 : ∏ q : e.primeFactors, Nat.card (D.ρC q).range ≤ ∏ q ∈ e.primeFactors, N q := by
    rw [← Finset.prod_coe_sort e.primeFactors N]
    exact Finset.prod_le_prod fun q _ => D.natCard_range_ρC_le he hrad q.2 (hN q q.2)
  rw [h1]
  exact Nat.mul_le_mul (h3.trans h4) h2

/-- **`C / B ≅` its image in `GL(W q)` when `q` is the only prime dividing `e`.** -/
noncomputable def quotientEquivRangeρC [Finite B] {e q : ℕ} (he : Nat.card (B ⧸ D.AB) = e ^ 2)
    (hrad : ∀ y : B ⧸ D.AB, y ^ (∏ p ∈ e.primeFactors, p) = 1)
    (hfaith : ∀ c ∈ C, (∀ x ∈ B, ⁅c, x⁆ ∈ A) → c ∈ B) (hpf : e.primeFactors = {q})
    [(B.subgroupOf C).Normal] : C ⧸ B.subgroupOf C ≃* (D.ρC q).range :=
  (QuotientGroup.quotientMulEquivOfEq (by
    refine le_antisymm (fun c hc => ?_) (fun c hc => ?_)
    · exact D.ρC_eq_one_of_mem_B q c (Subgroup.mem_subgroupOf.mp hc)
    · rw [Subgroup.mem_subgroupOf]
      refine D.mem_B_of_forall_ρC_eq_one he hrad hfaith c fun p hp => ?_
      rw [hpf, Finset.mem_singleton] at hp
      subst hp
      exact hc)).trans
    (QuotientGroup.quotientKerEquivRange (D.ρC q))

/-- **The `e = 16` transfer** (for `PrimeOrdTransfer`): `C / B` is a solvable completely reducible
subgroup of `Sp(8, 2)`, so it inherits `Sp82Dichotomy`. -/
theorem sp82_transfer [Finite B] [IsCyclic A] (he : Nat.card (B ⧸ D.AB) = 16 ^ 2)
    (hrad : ∀ y : B ⧸ D.AB, y ^ (∏ p ∈ (16 : ℕ).primeFactors, p) = 1)
    (hfaith : ∀ c ∈ C, (∀ x ∈ B, ⁅c, x⁆ ∈ A) → c ∈ B) [(B.subgroupOf C).Normal]
    (hSp : Sp82Dichotomy) :
    Nat.card C ≤ 5184 * Nat.card B ∨
      Nat.card {g : C ⧸ B.subgroupOf C // (orderOf g).Prime} ≤ 1883 := by
  have hpf : (16 : ℕ).primeFactors = {2} := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
  have h2 : (2 : ℕ) ∈ (16 : ℕ).primeFactors := by rw [hpf]; exact Finset.mem_singleton_self 2
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  have hμ := D.natCard_μq_of_mem he h2
  have hfin : FiniteDimensional (ZMod 2) (Additive (D.Wq 2)) := Module.Finite.of_finite
  have hdim : Module.finrank (ZMod 2) (Additive (D.Wq 2)) = 8 := by
    rw [D.finrank_Wq he hrad h2, show (16 : ℕ) = 2 ^ 4 by norm_num,
      Nat.factorization_pow_self Nat.prime_two]
  have hsolv : Group.IsSolvable (D.ρC 2).range := by
    have := D.isSolvable_C
    exact Group.isSolvable_of_surjective (D.ρC 2).rangeRestrict_surjective
  have hdich := hSp (Additive (D.Wq 2)) hdim (D.ω hμ) (D.ω_isAlt hμ)
    (D.ω_nondegenerate hμ (coprime_prod_erase' h2) (by
      intro y
      rw [← prod_primeFactors_eq_mul_erase' h2]
      exact hrad y)) (D.ρC 2).range (by
      rintro _ ⟨c, rfl⟩ u w
      exact D.ω_ρ_of_mem_C hμ (Subgroup.inclusion D.C_le_G c) c.2 u w) hsolv
    ((D.isCompletelyReducibleLin_range_ρ hμ).of_normalizes (D.ρC_range_le 2)
      (D.ρC_range_normalizes 2))
  let φ := D.quotientEquivRangeρC he hrad hfaith hpf
  have hcardC : Nat.card C = Nat.card (D.ρC 2).range * Nat.card B := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (B.subgroupOf C),
      Nat.card_congr φ.toEquiv]
    congr 1
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe D.B_le_C).toEquiv
  rcases hdich with h | h
  · left
    rw [hcardC]
    exact Nat.mul_le_mul_right _ h
  · right
    refine le_of_eq_of_le (Nat.card_congr (φ.toEquiv.subtypeEquiv fun g => ?_)) h
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulEquiv.orderOf_eq]

end Count

end SupData

end ShortestVectorLIP.HM16
