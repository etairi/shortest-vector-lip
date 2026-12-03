import ShortestVectorLIP.Groups.HM16.Structure.CardB

/-!
# Consequences of the `SeressData` fields (M5, workstream WS1)

Results that hold for **every** `D : SeressData p G` (`Groups/HM16/Interfaces.lean`), using only
its fields (with `A_max`) and the solvability of `G`:

* `SeressData.toSupData`: the hypotheses `SupData G A B C` of `Structure/MaxAbelian.lean`.
* `SeressData.isCyclic_A`, `SeressData.natCard_A`: `A ≅ K^×` is cyclic of order `p^a - 1`.
* `SeressData.natCard_quot`: `|B / A| = e²`.
* `SeressData.cardCBound_of`: `D.CardCBound` ([Ser96, Lemma 2.2(i)]).
* `SeressData.primeOrdTransfer_of`: `D.PrimeOrdTransfer` (the case `e = 16`).
* `natCard_fixedSpace_sq_le`: `|C_V(g)|² ≤ |C_V(⁅g, y⁆)| · |V|` ([GM87, Proposition 4(1)]).
* `SeressData.fixedPoints_of`: `D.FixedPoints` ([Ser96, Lemma 2.3]).
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement
open Module

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V]

/-- Cardinality of a subspace. -/
theorem natCard_submodule_eq (S : Submodule (ZMod p) V) : Nat.card S = p ^ finrank (ZMod p) S := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

/-- **[GM87, Proposition 4(1)]**: `C_V(g) ∩ y C_V(g) ⊆ C_V(g y g⁻¹ y⁻¹)`, hence
`|C_V(g)|² ≤ |C_V(g y g⁻¹ y⁻¹)| · |V|`. -/
theorem natCard_fixedSpace_sq_le (g y : V ≃ₗ[ZMod p] V) :
    Nat.card (fixedSpace g) ^ 2 ≤ Nat.card (fixedSpace (g * y * g⁻¹ * y⁻¹)) * Nat.card V := by
  set U := fixedSpace g
  set W := U.map (y : V →ₗ[ZMod p] V)
  have hinf : U ⊓ W ≤ fixedSpace (g * y * g⁻¹ * y⁻¹) := by
    rintro v ⟨hvU, hvW⟩
    obtain ⟨u, hu, rfl⟩ := hvW
    have hu0 : g u = u := mem_fixedSpace.mp hu
    have hvU : g (y u) = y u := mem_fixedSpace.mp hvU
    rw [mem_fixedSpace]
    have hu' : g⁻¹ u = u :=
      calc g⁻¹ u = g⁻¹ (g u) := by rw [hu0]
        _ = u := g.symm_apply_apply u
    change g (y (g⁻¹ (y⁻¹ (y u)))) = y u
    rw [show y⁻¹ (y u) = u from y.symm_apply_apply u, hu']
    exact hvU
  have hW : finrank (ZMod p) W = finrank (ZMod p) U := LinearEquiv.finrank_map_eq y U
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
  have h2 := Submodule.finrank_le (U ⊔ W)
  have h3 := Submodule.finrank_mono hinf
  have hp := (Fact.out : p.Prime)
  rw [natCard_submodule_eq U, natCard_submodule_eq, natCard_V_eq (p := p), ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hp.pos (by omega)

namespace SeressData

variable {G : Subgroup (V ≃ₗ[ZMod p] V)} (D : SeressData p G)

omit [FiniteDimensional (ZMod p) V] in
theorem mem_A' (g : V ≃ₗ[ZMod p] V) : g ∈ D.A ↔ endHom (ZMod p) V g ∈ D.K := D.mem_A g

omit [FiniteDimensional (ZMod p) V] in
/-- A nonzero element of `K` is (the endomorphism of) an element of `A`. -/
theorem exists_mem_A_of_mem_K {k : Module.End (ZMod p) V} (hk : k ∈ D.K) (hk0 : k ≠ 0) :
    ∃ a ∈ D.A, endHom (ZMod p) V a = k := by
  obtain ⟨k', hk'⟩ := D.isField.mul_inv_cancel (a := (⟨k, hk⟩ : D.K)) (fun h => hk0 (by
    simpa using congrArg Subtype.val h))
  have h1 : k * (k' : Module.End (ZMod p) V) = 1 := congrArg Subtype.val hk'
  have h2 : (k' : Module.End (ZMod p) V) * k = 1 := by
    rw [← h1]
    exact congrArg Subtype.val (D.isField.mul_comm k' ⟨k, hk⟩)
  exact ⟨LinearEquiv.ofLinearMap k k' h1 h2, (D.mem_A' _).mpr hk, rfl⟩

omit [FiniteDimensional (ZMod p) V] in
theorem A_comm : ∀ a ∈ D.A, ∀ a' ∈ D.A, a * a' = a' * a := fun a ha a' ha' =>
  endHom_injective (by
    rw [map_mul, map_mul]
    exact congrArg Subtype.val
      (D.isField.mul_comm ⟨_, (D.mem_A' a).mp ha⟩ ⟨_, (D.mem_A' a').mp ha'⟩))

omit [FiniteDimensional (ZMod p) V] in
/-- Elements commuting with `A` commute with `K`. -/
theorem commute_K {g : V ≃ₗ[ZMod p] V} (hg : ∀ a ∈ D.A, g * a = a * g) {k : Module.End (ZMod p) V}
    (hk : k ∈ D.K) : endHom (ZMod p) V g * k = k * endHom (ZMod p) V g := by
  by_cases hk0 : k = 0
  · rw [hk0, mul_zero, zero_mul]
  obtain ⟨a, ha, rfl⟩ := D.exists_mem_A_of_mem_K hk hk0
  rw [← map_mul, ← map_mul, hg a ha]

omit [FiniteDimensional (ZMod p) V] in
/-- The `SupData` of `D`. -/
theorem toSupData (hG : Group.IsSolvable G) : SupData G D.A D.B D.C where
  solvable := hG
  A_le_B := D.A_le_B
  B_le_C := D.B_le_C
  C_le_G := D.C_le_G
  A_norm := D.A_normal
  B_norm := D.B_normal
  A_comm := D.A_comm
  A_max := D.A_max
  C_eq := D.C_eq
  B_comm := fun x hx y hy => by rw [commutatorElement_def]; exact D.comm_mem_A x hx y hy

/-- `A → K^×`. -/
noncomputable def toUnits : D.A →* (D.K)ˣ where
  toFun a :=
    { val := ⟨endHom (ZMod p) V a, (D.mem_A' a).mp a.2⟩
      inv := ⟨endHom (ZMod p) V (a : V ≃ₗ[ZMod p] V)⁻¹, (D.mem_A' _).mp (D.A.inv_mem a.2)⟩
      val_inv := Subtype.ext (endHom_mul_inv _)
      inv_val := Subtype.ext (endHom_inv_mul _) }
  map_one' := Units.ext (Subtype.ext (map_one _))
  map_mul' _ _ := Units.ext (Subtype.ext (map_mul _ _ _))

omit [FiniteDimensional (ZMod p) V] in
theorem toUnits_injective : Function.Injective D.toUnits := fun _ _ h =>
  Subtype.ext (endHom_injective
    (congrArg (fun u : (D.K)ˣ => ((u : D.K) : Module.End (ZMod p) V)) h))

omit [FiniteDimensional (ZMod p) V] in
theorem toUnits_surjective : Function.Surjective D.toUnits := by
  intro u
  have : Nontrivial D.K := ⟨D.isField.exists_pair_ne⟩
  have hu0 : ((u : D.K) : Module.End (ZMod p) V) ≠ 0 := by
    intro h
    have : (u : D.K) = 0 := Subtype.ext h
    exact u.ne_zero this
  obtain ⟨a, ha, hau⟩ := D.exists_mem_A_of_mem_K (u : D.K).2 hu0
  exact ⟨⟨a, ha⟩, Units.ext (Subtype.ext hau)⟩

/-- `A` is cyclic. -/
theorem isCyclic_A : IsCyclic D.A := by
  let _ : Field D.K := D.isField.toField
  have : Finite (Module.End (ZMod p) V) := Module.finite_of_finite (ZMod p)
  exact isCyclic_of_injective D.toUnits D.toUnits_injective

omit [FiniteDimensional (ZMod p) V] in
/-- **[Ser96, Lemma 2.2(a)]**: `|A| = p^a - 1`. -/
theorem natCard_A : Nat.card D.A = p ^ D.a - 1 := by
  let _ : Field D.K := D.isField.toField
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨D.toUnits_injective, D.toUnits_surjective⟩),
    Nat.card_units, D.card_K]

theorem natCard_A_pos : 0 < Nat.card D.A := Nat.card_pos

/-- **`|B / A| = e²`** ([Ser96, Lemma 2.2(g)]). -/
theorem natCard_quot (hG : Group.IsSolvable G) :
    Nat.card (D.B ⧸ (D.toSupData hG).AB) = D.e ^ 2 := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (D.toSupData hG).AB
  have h2 : Nat.card (D.toSupData hG).AB = Nat.card D.A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe D.A_le_B).toEquiv
  rw [h2, D.card_B] at h1
  exact (Nat.eq_of_mul_eq_mul_right D.natCard_A_pos h1).symm

omit [FiniteDimensional (ZMod p) V] in
theorem pow_rad_quot (hG : Group.IsSolvable G) :
    ∀ y : D.B ⧸ (D.toSupData hG).AB, y ^ (∏ q ∈ D.e.primeFactors, q) = 1 := by
  intro y
  induction y using QuotientGroup.induction_on with
  | H x => exact ((D.toSupData hG).mk_pow_eq_one_iff x _).mpr (D.rad_pow_mem_A x x.2)

omit [FiniteDimensional (ZMod p) V] in
theorem faithful' : ∀ c ∈ D.C, (∀ x ∈ D.B, ⁅c, x⁆ ∈ D.A) → c ∈ D.B := fun c hc h =>
  D.faithful c hc fun x hx => by rw [← commutatorElement_def]; exact h x hx

/-- **`CardCBound`** for every `SeressData` of a solvable group. -/
theorem cardCBound_of (hG : Group.IsSolvable G) : D.CardCBound := fun N hN => by
  have := D.isCyclic_A
  exact (D.toSupData hG).natCard_C_le (D.natCard_quot hG) (D.pow_rad_quot hG) D.faithful' N hN

/-- **`PrimeOrdTransfer`** for every `SeressData` of a solvable group. -/
theorem primeOrdTransfer_of (hG : Group.IsSolvable G) : D.PrimeOrdTransfer := fun he hSp => by
  have := D.isCyclic_A
  have h1 := D.natCard_quot hG
  have h2 := D.pow_rad_quot hG
  rw [he] at h1 h2
  exact (D.toSupData hG).sp82_transfer h1 h2 D.faithful' hSp

/-- **[Ser96, Lemma 2.3]** (b)–(d) and `K`-invariance of fixed spaces in `C`, from the fields. -/
theorem fixedPoints_of : D.FixedPoints := by
  have hV : Nat.card V = p ^ finrank (ZMod p) V := natCard_V_eq
  -- fixed-point-free commutators
  have hfree : ∀ g y : V ≃ₗ[ZMod p] V, g * y * g⁻¹ * y⁻¹ ∈ D.A → g * y ≠ y * g →
      Nat.card (fixedSpace g) ^ 2 ≤ Nat.card V := by
    intro g y hc hne
    have h1 : g * y * g⁻¹ * y⁻¹ ≠ 1 := by
      intro h
      apply hne
      calc g * y = g * y * g⁻¹ * y⁻¹ * (y * g) := by group
        _ = y * g := by rw [h, one_mul]
    have h0 := D.fixedSpace_eq_bot_of_mem_A hc h1
    have := natCard_fixedSpace_sq_le g y
    have hbot : Nat.card (⊥ : Submodule (ZMod p) V) = 1 := by
      rw [natCard_submodule_eq, finrank_bot, pow_zero]
    rwa [h0, hbot, one_mul] at this
  have hb : ∀ g ∈ D.B, g ∉ D.A → Nat.card (fixedSpace g) ^ 2 ≤ Nat.card V := by
    intro g hgB hgA
    obtain ⟨y, hyB, hne⟩ : ∃ y ∈ D.B, g * y ≠ y * g := by
      by_contra h
      push Not at h
      exact hgA (D.center_B g hgB h)
    exact hfree g y (D.comm_mem_A g hgB y hyB) hne
  refine ⟨hb, ?_, ?_, ?_⟩
  · intro g hgC hgB
    obtain ⟨x, hxB, hx⟩ : ∃ x ∈ D.B, g * x * g⁻¹ * x⁻¹ ∉ D.A := by
      by_contra h
      push Not at h
      exact hgB (D.faithful g hgC h)
    have hcB : g * x * g⁻¹ * x⁻¹ ∈ D.B :=
      D.B.mul_mem (D.B_normal g (D.C_le_G hgC) x hxB) (D.B.inv_mem hxB)
    have h1 := hb _ hcB hx
    have h2 := natCard_fixedSpace_sq_le g x
    calc Nat.card (fixedSpace g) ^ 4 = (Nat.card (fixedSpace g) ^ 2) ^ 2 := by ring
      _ ≤ (Nat.card (fixedSpace (g * x * g⁻¹ * x⁻¹)) * Nat.card V) ^ 2 :=
          Nat.pow_le_pow_left h2 2
      _ = Nat.card (fixedSpace (g * x * g⁻¹ * x⁻¹)) ^ 2 * Nat.card V ^ 2 := by ring
      _ ≤ Nat.card V * Nat.card V ^ 2 := Nat.mul_le_mul_right _ h1
      _ = Nat.card V ^ 3 := by ring
  · intro g hgG hgC
    obtain ⟨a, haA, hne⟩ : ∃ a ∈ D.A, g * a ≠ a * g := by
      by_contra h
      push Not at h
      exact hgC ((D.C_eq g).mpr ⟨hgG, h⟩)
    have hc : g * a * g⁻¹ * a⁻¹ ∈ D.A := D.A.mul_mem (D.A_normal g hgG a haA) (D.A.inv_mem haA)
    exact hfree g a hc hne
  · intro g hgC
    let _ : Field D.K := D.isField.toField
    have hgK : ∀ k ∈ D.K, endHom (ZMod p) V g * k = k * endHom (ZMod p) V g :=
      fun k hk => D.commute_K ((D.C_eq g).mp hgC).2 hk
    let W : Submodule D.K V :=
      { carrier := fixedSpace g
        add_mem' := (fixedSpace g).add_mem
        zero_mem' := (fixedSpace g).zero_mem
        smul_mem' := fun k v hv => by
          rw [SetLike.mem_coe, mem_fixedSpace] at hv ⊢
          change g ((k : Module.End (ZMod p) V) v) = (k : Module.End (ZMod p) V) v
          have := LinearMap.congr_fun (hgK k k.2) v
          change g ((k : Module.End (ZMod p) V) v) = (k : Module.End (ZMod p) V) (g v) at this
          rw [this, hv] }
    have : Finite V := Module.finite_of_finite (ZMod p)
    have : Module.Finite D.K W := Module.Finite.of_finite
    refine ⟨finrank D.K W, ?_⟩
    have h := Module.natCard_eq_pow_finrank (K := D.K) (V := W)
    rw [D.card_K, ← pow_mul] at h
    exact h

end SeressData

end ShortestVectorLIP.HM16
