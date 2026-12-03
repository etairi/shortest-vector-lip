import ShortestVectorLIP.Groups.HM16.Structure.MaxAbelian

/-!
# The commutator form on `B / A` (M5, workstream WS1)

[Ser96, Lemma 2.2(g)–(h)], [Sup76, Thm 19.2, Thm 20.5]: in the setting `SupData G A B C`, the
commutator `⁅x, z⁆ ∈ A` of lifts `x, z ∈ B` defines a pairing `κ` on `P = B / A`, biadditive
(multiplicative), alternating, and with trivial left kernel (`Z(B) = A`).

For a prime `q`, `W q = {y ∈ P | y ^ q = 1}` is an `𝔽_q`-space (`Additive (D.Wq q)`). When `A`
contains an element of order `q` and is cyclic, `μ_q(A) ≅ ℤ/q` and `κ` restricted to `W q` is an
alternating `𝔽_q`-bilinear form `D.ω q`, nondegenerate when the exponent of `P` is squarefree
(`D.ω_nondegenerate`).

`G` acts on `P` by conjugation (`D.τ`), hence `𝔽_q`-linearly on `W q` (`D.ρ q`); conjugation
multiplies commutators by `g · g⁻¹`, so elements of `C = C_G(A)` preserve `ω`
(`D.ω_ρ_of_mem_C`), and every `g ∈ G` preserves orthogonality (`D.ω_ρ_eq_zero_iff`).
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement

namespace SupData

variable {Γ : Type*} [Group Γ] {G A B C : Subgroup Γ} (D : SupData G A B C)
include D

/-! ### The pairing `κ` -/

/-- Commutators of lifts do not depend on the lifts. -/
theorem commutator_eq_of_mk_eq {x x' z z' : B}
    (hx : (QuotientGroup.mk x : B ⧸ D.AB) = QuotientGroup.mk x')
    (hz : (QuotientGroup.mk z : B ⧸ D.AB) = QuotientGroup.mk z') :
    ⁅(x : Γ), (z : Γ)⁆ = ⁅(x' : Γ), (z' : Γ)⁆ := by
  rw [QuotientGroup.eq] at hx hz
  simp only [AB, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hx hz
  set a := (x : Γ)⁻¹ * x' with ha
  set a' := (z : Γ)⁻¹ * z' with ha'
  have hxa : (x' : Γ) = x * a := by rw [ha]; group
  have hza : (z' : Γ) = z * a' := by rw [ha']; group
  have h1 : ⁅a, (z' : Γ)⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact (D.commute_of_mem_B z'.2 hx).symm
  have h2 : ⁅(x : Γ), a'⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact D.commute_of_mem_B x.2 hz
  rw [hxa, commutator_mul_left_eq, h1, mul_one, mul_inv_cancel, one_mul, hza,
    commutator_mul_right_eq, h2, mul_one, mul_inv_cancel_right]

/-- The commutator pairing on `B / A`, with values in `A`. -/
noncomputable def κ (y z : B ⧸ D.AB) : A :=
  ⟨⁅((Quotient.out y : B) : Γ), ((Quotient.out z : B) : Γ)⁆, D.B_comm _ (Quotient.out y).2 _
    (Quotient.out z).2⟩

theorem κ_mk (x z : B) :
    (D.κ (QuotientGroup.mk x) (QuotientGroup.mk z) : Γ) = ⁅(x : Γ), (z : Γ)⁆ :=
  D.commutator_eq_of_mk_eq (QuotientGroup.out_eq' _) (QuotientGroup.out_eq' _)

theorem κ_mul_left (y y' z : B ⧸ D.AB) : D.κ (y * y') z = D.κ y z * D.κ y' z := by
  induction y using QuotientGroup.induction_on with | H x =>
  induction y' using QuotientGroup.induction_on with | H x' =>
  induction z using QuotientGroup.induction_on with | H w =>
  apply Subtype.ext
  have hc : (x : Γ) * ⁅(x' : Γ), (w : Γ)⁆ * (x : Γ)⁻¹ = ⁅(x' : Γ), (w : Γ)⁆ := by
    rw [D.commute_of_mem_B x.2 (D.B_comm _ x'.2 _ w.2), mul_inv_cancel_right]
  rw [← QuotientGroup.mk_mul, Subgroup.coe_mul, κ_mk, κ_mk, κ_mk, Subgroup.coe_mul,
    commutator_mul_left_eq, hc]
  exact D.A_comm _ (D.B_comm _ x'.2 _ w.2) _ (D.B_comm _ x.2 _ w.2)

theorem κ_mul_right (y z z' : B ⧸ D.AB) : D.κ y (z * z') = D.κ y z * D.κ y z' := by
  induction y using QuotientGroup.induction_on with | H x =>
  induction z using QuotientGroup.induction_on with | H w =>
  induction z' using QuotientGroup.induction_on with | H w' =>
  apply Subtype.ext
  rw [← QuotientGroup.mk_mul, Subgroup.coe_mul, κ_mk, κ_mk, κ_mk, Subgroup.coe_mul,
    commutator_mul_right_eq, mul_assoc (⁅(x : Γ), (w : Γ)⁆) (w : Γ),
    D.commute_of_mem_B w.2 (D.B_comm _ x.2 _ w'.2), ← mul_assoc, mul_inv_cancel_right]

theorem κ_one_left (z : B ⧸ D.AB) : D.κ 1 z = 1 := by
  have := D.κ_mul_left 1 1 z
  rw [one_mul] at this
  exact (mul_eq_left.mp this.symm)

theorem κ_one_right (y : B ⧸ D.AB) : D.κ y 1 = 1 := by
  have := D.κ_mul_right y 1 1
  rw [one_mul] at this
  exact (mul_eq_left.mp this.symm)

theorem κ_pow_left (y z : B ⧸ D.AB) (n : ℕ) : D.κ (y ^ n) z = D.κ y z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, D.κ_one_left]
  | succ n ih => rw [pow_succ, D.κ_mul_left, ih, pow_succ]

theorem κ_pow_right (y z : B ⧸ D.AB) (n : ℕ) : D.κ y (z ^ n) = D.κ y z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, D.κ_one_right]
  | succ n ih => rw [pow_succ, D.κ_mul_right, ih, pow_succ]

theorem κ_self (y : B ⧸ D.AB) : D.κ y y = 1 := by
  induction y using QuotientGroup.induction_on with | H x =>
  apply Subtype.ext
  rw [κ_mk, OneMemClass.coe_one, commutatorElement_def, mul_inv_cancel_right, mul_inv_cancel]

theorem κ_swap (y z : B ⧸ D.AB) : D.κ z y = (D.κ y z)⁻¹ := by
  induction y using QuotientGroup.induction_on with | H x =>
  induction z using QuotientGroup.induction_on with | H w =>
  apply Subtype.ext
  rw [κ_mk, Subgroup.coe_inv, κ_mk, commutator_inv_eq]

/-- `κ` has trivial left kernel: `Z(B) = A`. -/
theorem eq_one_of_κ_eq_one {y : B ⧸ D.AB} (h : ∀ z, D.κ y z = 1) : y = 1 := by
  induction y using QuotientGroup.induction_on with | H x =>
  rw [D.mk_eq_one_iff]
  refine D.center_B x.2 fun w hw => ?_
  have := congrArg Subtype.val (h (QuotientGroup.mk ⟨w, hw⟩))
  rw [κ_mk, OneMemClass.coe_one, commutatorElement_eq_one_iff_mul_comm] at this
  exact this

/-! ### The spaces `W q` -/

/-- `W q = {y ∈ B / A | y ^ q = 1}`. -/
def Wq (q : ℕ) : Subgroup (B ⧸ D.AB) where
  carrier := {y | y ^ q = 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [mul_pow, ha, hb, one_mul]
  one_mem' := one_pow q
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [inv_pow, ha, inv_one]

theorem mem_Wq {q : ℕ} {y : B ⧸ D.AB} : y ∈ D.Wq q ↔ y ^ q = 1 := Iff.rfl

instance moduleWq (q : ℕ) : Module (ZMod q) (Additive (D.Wq q)) :=
  AddCommGroup.zmodModule fun u => by
    change Additive.ofMul (Additive.toMul u ^ q) = Additive.ofMul 1
    congr 1
    exact Subtype.ext (Additive.toMul u).2

/-- `μ_q(A) = {a ∈ A | a ^ q = 1}`. -/
def μq (q : ℕ) : Subgroup Γ where
  carrier := {a | a ∈ A ∧ a ^ q = 1}
  mul_mem' := fun {a b} ha hb => ⟨A.mul_mem ha.1 hb.1, by
    rw [(show Commute a b from D.A_comm a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨A.one_mem, one_pow q⟩
  inv_mem' := fun {a} ha => ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩

theorem κ_mem_μq {q : ℕ} {y : B ⧸ D.AB} (hy : y ∈ D.Wq q) (z : B ⧸ D.AB) :
    (D.κ y z : Γ) ∈ D.μq q :=
  ⟨(D.κ y z).2, by rw [← Subgroup.coe_pow, ← D.κ_pow_left, (D.mem_Wq).mp hy, D.κ_one_left,
    OneMemClass.coe_one]⟩

/-- `|μ_q(A)| = q` when `A` is cyclic and contains an element of order `q`. -/
theorem natCard_μq [IsCyclic A] [Finite A] {q : ℕ} (hq : q.Prime) {a : Γ} (ha : a ∈ A)
    (hord : orderOf a = q) : Nat.card (D.μq q) = q := by
  have hμA : D.μq q ≤ A := fun b hb => hb.1
  have hcyc : IsCyclic ((D.μq q).subgroupOf A) := Subgroup.isCyclic _
  have hcard : Nat.card ((D.μq q).subgroupOf A) = Nat.card (D.μq q) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hμA).toEquiv
  apply le_antisymm
  · rw [← hcard, ← IsCyclic.exponent_eq_card]
    refine Nat.le_of_dvd hq.pos (Monoid.exponent_dvd_of_forall_pow_eq_one fun b => ?_)
    apply Subtype.ext
    apply Subtype.ext
    exact b.2.2
  · have hfin : Finite (D.μq q) :=
      Finite.of_injective (Subgroup.inclusion hμA) (Subgroup.inclusion_injective hμA)
    have hle : Subgroup.zpowers a ≤ D.μq q :=
      Subgroup.zpowers_le.mpr ⟨ha, by rw [← hord, pow_orderOf_eq_one]⟩
    have := Subgroup.card_le_of_le hle
    rwa [Nat.card_zpowers, hord] at this

/-! ### The form `ω` -/

/-- The point of `B / A` underlying a vector of `W q`. -/
abbrev pt {q : ℕ} (u : Additive (D.Wq q)) : B ⧸ D.AB := (Additive.toMul u : D.Wq q)

variable {q : ℕ} [Fact q.Prime] (hμ : Nat.card (D.μq q) = q)

/-- `μ_q(A) ≅ ℤ / q`. -/
noncomputable def jq : D.μq q ≃* Multiplicative (ZMod q) :=
  mulEquivOfPrimeCardEq hμ (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card])

/-- The pairing on `W q` with values in `ZMod q`. -/
noncomputable def ωfun (u w : Additive (D.Wq q)) : ZMod q :=
  Multiplicative.toAdd (D.jq hμ ⟨D.κ (D.pt u) (D.pt w), D.κ_mem_μq (Additive.toMul u).2 _⟩)

theorem ωfun_add_left (u u' w : Additive (D.Wq q)) :
    D.ωfun hμ (u + u') w = D.ωfun hμ u w + D.ωfun hμ u' w := by
  simp only [ωfun]
  rw [← toAdd_mul, ← map_mul]
  congr 2
  apply Subtype.ext
  show (D.κ (D.pt (u + u')) (D.pt w) : Γ) =
    (D.κ (D.pt u) (D.pt w) : Γ) * (D.κ (D.pt u') (D.pt w) : Γ)
  rw [show D.pt (u + u') = D.pt u * D.pt u' from rfl, D.κ_mul_left, Subgroup.coe_mul]

theorem ωfun_add_right (u w w' : Additive (D.Wq q)) :
    D.ωfun hμ u (w + w') = D.ωfun hμ u w + D.ωfun hμ u w' := by
  simp only [ωfun]
  rw [← toAdd_mul, ← map_mul]
  congr 2
  apply Subtype.ext
  show (D.κ (D.pt u) (D.pt (w + w')) : Γ) =
    (D.κ (D.pt u) (D.pt w) : Γ) * (D.κ (D.pt u) (D.pt w') : Γ)
  rw [show D.pt (w + w') = D.pt w * D.pt w' from rfl, D.κ_mul_right, Subgroup.coe_mul]

/-- `ωfun` as an additive map in the left variable. -/
noncomputable def ωLeft (w : Additive (D.Wq q)) : Additive (D.Wq q) →+ ZMod q :=
  AddMonoidHom.mk' (fun u => D.ωfun hμ u w) fun u u' => D.ωfun_add_left hμ u u' w

/-- `ωfun` as an additive map in the right variable. -/
noncomputable def ωRight (u : Additive (D.Wq q)) : Additive (D.Wq q) →+ ZMod q :=
  AddMonoidHom.mk' (fun w => D.ωfun hμ u w) fun w w' => D.ωfun_add_right hμ u w w'

/-- **The commutator form** on `W q`. -/
noncomputable def ω : LinearMap.BilinForm (ZMod q) (Additive (D.Wq q)) :=
  LinearMap.mk₂ (ZMod q) (D.ωfun hμ) (D.ωfun_add_left hμ)
    (fun c u w => ZMod.map_smul (D.ωLeft hμ w) c u) (D.ωfun_add_right hμ)
    (fun c u w => ZMod.map_smul (D.ωRight hμ u) c w)

theorem ω_apply (u w : Additive (D.Wq q)) : D.ω hμ u w = D.ωfun hμ u w := rfl

theorem ω_eq_zero_iff (u w : Additive (D.Wq q)) :
    D.ω hμ u w = 0 ↔ D.κ (D.pt u) (D.pt w) = 1 := by
  rw [ω_apply, ωfun, ← toAdd_one, (Multiplicative.toAdd).injective.eq_iff, ← map_one (D.jq hμ),
    (D.jq hμ).injective.eq_iff]
  exact ⟨fun h => Subtype.ext (congrArg (fun x : D.μq q => (x : Γ)) h), fun h => Subtype.ext (by
    rw [OneMemClass.coe_one]; exact congrArg Subtype.val h)⟩

theorem ω_isAlt : (D.ω hμ).IsAlt := fun u => (D.ω_eq_zero_iff hμ u u).mpr (D.κ_self _)

/-- If the exponent of `B / A` divides `r = q r'` with `q ∤ r'`, then `ω` is nondegenerate. -/
theorem ω_nondegenerate {r' : ℕ} (hcop : Nat.Coprime q r')
    (hexp : ∀ y : B ⧸ D.AB, y ^ (q * r') = 1) : (D.ω hμ).Nondegenerate := by
  have hleft : ∀ u : Additive (D.Wq q), (∀ w, D.ω hμ u w = 0) → u = 0 := by
    intro u hu
    have hall : ∀ z : B ⧸ D.AB, D.κ (D.pt u) z = 1 := by
      intro z
      have hz' : z ^ r' ∈ D.Wq q := by
        rw [mem_Wq, ← pow_mul, mul_comm, hexp]
      have h1 : D.κ (D.pt u) z ^ r' = 1 := by
        rw [← D.κ_pow_right]
        exact (D.ω_eq_zero_iff hμ u (Additive.ofMul ⟨z ^ r', hz'⟩)).mp (hu _)
      have h2 : D.κ (D.pt u) z ^ q = 1 := by
        rw [← D.κ_pow_left, (Additive.toMul u).2, D.κ_one_left]
      have h3 : orderOf (D.κ (D.pt u) z) = 1 := Nat.dvd_one.mp
        (Nat.Coprime.gcd_eq_one hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2)
          (orderOf_dvd_of_pow_eq_one h1))
      exact orderOf_eq_one_iff.mp h3
    have := D.eq_one_of_κ_eq_one hall
    change Additive.ofMul (Additive.toMul u) = Additive.ofMul 1
    exact congrArg _ (Subtype.ext this)
  refine ⟨hleft, fun w hw => hleft w fun u => ?_⟩
  have := hw u
  rw [D.ω_eq_zero_iff] at this ⊢
  rw [D.κ_swap, this, inv_one]

/-! ### The action of `G` -/

/-- Conjugation by `g ∈ G` on `B`. -/
def conjB (g : G) : B →* B where
  toFun x := ⟨g * x * (g : Γ)⁻¹, D.B_norm g g.2 x x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_assoc])

/-- Conjugation by `g ∈ G` on `B / A`. -/
noncomputable def τ (g : G) : B ⧸ D.AB →* B ⧸ D.AB :=
  QuotientGroup.map D.AB D.AB (D.conjB g) fun a ha => by
    simp only [Subgroup.mem_comap, AB, Subgroup.mem_subgroupOf] at ha ⊢
    exact D.A_norm g g.2 a ha

theorem τ_mk (g : G) (x : B) :
    D.τ g (QuotientGroup.mk x) = QuotientGroup.mk (D.conjB g x) := rfl

theorem τ_mul (g h : G) (y : B ⧸ D.AB) : D.τ (g * h) y = D.τ g (D.τ h y) := by
  induction y using QuotientGroup.induction_on with | H x =>
  rw [τ_mk, τ_mk, τ_mk]
  congr 1
  exact Subtype.ext (by simp [conjB, mul_assoc])

theorem τ_one (y : B ⧸ D.AB) : D.τ 1 y = y := by
  induction y using QuotientGroup.induction_on with | H x =>
  rw [τ_mk]
  congr 1
  exact Subtype.ext (by simp [conjB])

theorem τ_mem_Wq (g : G) {q : ℕ} {y : B ⧸ D.AB} (hy : y ∈ D.Wq q) : D.τ g y ∈ D.Wq q := by
  rw [mem_Wq, ← map_pow, (D.mem_Wq).mp hy, map_one]

/-- Conjugation multiplies the pairing by `g · g⁻¹`. -/
theorem κ_τ (g : G) (y z : B ⧸ D.AB) :
    (D.κ (D.τ g y) (D.τ g z) : Γ) = g * D.κ y z * (g : Γ)⁻¹ := by
  induction y using QuotientGroup.induction_on with | H x =>
  induction z using QuotientGroup.induction_on with | H w =>
  rw [τ_mk, τ_mk, κ_mk, κ_mk]
  simp only [conjB, MonoidHom.coe_mk, OneHom.coe_mk, commutatorElement_def]
  group

/-- The action of `g ∈ G` on `W q`, as a group automorphism. -/
noncomputable def τW (q : ℕ) (g : G) : D.Wq q ≃* D.Wq q where
  toFun y := ⟨D.τ g y, D.τ_mem_Wq g y.2⟩
  invFun y := ⟨D.τ g⁻¹ y, D.τ_mem_Wq g⁻¹ y.2⟩
  left_inv y := Subtype.ext (show D.τ g⁻¹ (D.τ g y) = y by
    rw [← τ_mul, inv_mul_cancel, τ_one])
  right_inv y := Subtype.ext (show D.τ g (D.τ g⁻¹ y) = y by
    rw [← τ_mul, mul_inv_cancel, τ_one])
  map_mul' y y' := Subtype.ext (by simp)

/-- **The linear action of `G` on `W q`.** -/
noncomputable def ρ (q : ℕ) : G →* (Additive (D.Wq q) ≃ₗ[ZMod q] Additive (D.Wq q)) where
  toFun g := (MulEquiv.toAdditive (D.τW q g)).toLinearEquiv
    (ZMod.map_smul (MulEquiv.toAdditive (D.τW q g)))
  map_one' := by
    refine LinearEquiv.ext fun u => ?_
    change Additive.ofMul _ = u
    exact congrArg Additive.ofMul (Subtype.ext (D.τ_one _))
  map_mul' g h := by
    refine LinearEquiv.ext fun u => ?_
    change Additive.ofMul _ = Additive.ofMul _
    exact congrArg Additive.ofMul (Subtype.ext (D.τ_mul g h _))

theorem ρ_apply_coe (q : ℕ) (g : G) (u : Additive (D.Wq q)) :
    D.pt (D.ρ q g u) = D.τ g (D.pt u) := rfl

/-- `g ∈ G` preserves orthogonality for `ω`. -/
theorem ω_ρ_eq_zero_iff (g : G) (u w : Additive (D.Wq q)) :
    D.ω hμ (D.ρ q g u) (D.ρ q g w) = 0 ↔ D.ω hμ u w = 0 := by
  rw [D.ω_eq_zero_iff, D.ω_eq_zero_iff]
  constructor
  · intro h
    apply Subtype.ext
    have := congrArg Subtype.val h
    rw [ρ_apply_coe, ρ_apply_coe, κ_τ, OneMemClass.coe_one] at this
    rw [OneMemClass.coe_one]
    calc (D.κ (D.pt u) (D.pt w) : Γ)
        = (g : Γ)⁻¹ * (g * D.κ (D.pt u) (D.pt w) * (g : Γ)⁻¹) * g := by group
      _ = 1 := by rw [this]; group
  · intro h
    apply Subtype.ext
    rw [ρ_apply_coe, ρ_apply_coe, κ_τ, h, OneMemClass.coe_one]
    group

/-- Elements of `C = C_G(A)` preserve `ω`. -/
theorem ω_ρ_of_mem_C (g : G) (hg : (g : Γ) ∈ C) (u w : Additive (D.Wq q)) :
    D.ω hμ (D.ρ q g u) (D.ρ q g w) = D.ω hμ u w := by
  simp only [ω_apply, ωfun]
  congr 2
  apply Subtype.ext
  change (D.κ (D.τ g _) (D.τ g _) : Γ) = (D.κ _ _ : Γ)
  rw [κ_τ, D.commute_of_mem_C hg (D.κ _ _).2, mul_inv_cancel_right]

end SupData

end ShortestVectorLIP.HM16
