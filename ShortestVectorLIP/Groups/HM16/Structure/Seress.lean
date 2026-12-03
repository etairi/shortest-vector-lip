import ShortestVectorLIP.Groups.HM16.Structure.SeressGeneric

/-!
# WS1 targets: `MaxPrimitiveStructure` and `PrimeOrdTransferAll` (M5, workstream WS1)

[Ser96, Lemmas 2.2 and 2.3] for maximal solvable primitive groups over `𝔽_p`:

* `MaxPrimData.toSeressData`: the data `A ≤ B ≤ C`, `K` of `exists_maxPrimData` satisfy all
  fields of `SeressData` (with `e = dim_K V` and `|B / A| = e²` from `Structure/CardB.lean`);
* `maxPrimitiveStructure_holds : MaxPrimitiveStructure`;
* `primeOrdTransferAll_holds : PrimeOrdTransferAll` (for every `SeressData`, from its fields).
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement
open Module

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V] {G : Subgroup (V ≃ₗ[ZMod p] V)}

namespace MaxPrimData

variable (M : MaxPrimData G)

/-- `A → K`, `a ↦ a`. -/
noncomputable def toK : M.A →* M.K where
  toFun a := ⟨endHom (ZMod p) V a, (M.mem_A a).mp a.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

omit [FiniteDimensional (ZMod p) V] in
theorem toK_injective : Function.Injective M.toK := fun _ _ h =>
  Subtype.ext (endHom_injective (congrArg Subtype.val h))

/-- `A → K^×`. -/
noncomputable def toUnits : M.A →* (M.K)ˣ where
  toFun a :=
    { val := ⟨endHom (ZMod p) V a, (M.mem_A a).mp a.2⟩
      inv := ⟨endHom (ZMod p) V (a : V ≃ₗ[ZMod p] V)⁻¹, (M.mem_A _).mp (M.A.inv_mem a.2)⟩
      val_inv := Subtype.ext (endHom_mul_inv _)
      inv_val := Subtype.ext (endHom_inv_mul _) }
  map_one' := Units.ext (Subtype.ext (map_one _))
  map_mul' _ _ := Units.ext (Subtype.ext (map_mul _ _ _))

omit [FiniteDimensional (ZMod p) V] in
theorem toUnits_injective : Function.Injective M.toUnits := fun _ _ h =>
  Subtype.ext (endHom_injective
    (congrArg (fun u : (M.K)ˣ => ((u : M.K) : Module.End (ZMod p) V)) h))

theorem natCard_quot_pos (hG : IsMaxSolvablePrimitive G) : 0 < M.e := by
  have h := M.natCard_quot hG
  have : 0 < Nat.card (M.B ⧸ M.sup.AB) := Nat.card_pos
  rw [h] at this
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at this; simp at this

/-- **[Ser96, Lemma 2.2(f)]**: every prime `q ∣ e` divides `p^a - 1`. -/
theorem prime_dvd (hG : IsMaxSolvablePrimitive G) {q : ℕ} (hq : q.Prime) (hqe : q ∣ M.e) :
    q ∣ p ^ finrank (ZMod p) M.K - 1 := by
  let _ : Field M.K := M.isField.toField
  have : Finite (Module.End (ZMod p) V) := Module.finite_of_finite (ZMod p)
  obtain ⟨a, ha, hord⟩ := M.sup.exists_orderOf_eq_of_dvd hq
    (by rw [M.natCard_quot hG]; exact dvd_pow hqe two_ne_zero)
  have : Fact q.Prime := ⟨hq⟩
  have hu : orderOf (M.toUnits ⟨a, ha⟩) = q := by
    refine orderOf_eq_prime ?_ ?_
    · rw [← map_pow]
      have : (⟨a, ha⟩ : M.A) ^ q = 1 := Subtype.ext (by
        rw [Subgroup.coe_pow, ← hord, pow_orderOf_eq_one, OneMemClass.coe_one])
      rw [this, map_one]
    · intro h
      have : (⟨a, ha⟩ : M.A) = 1 := M.toUnits_injective (by rw [h, map_one])
      have ha1 : a = 1 := congrArg Subtype.val this
      rw [ha1, orderOf_one] at hord
      exact hq.one_lt.ne hord
  have := orderOf_dvd_natCard (M.toUnits ⟨a, ha⟩)
  rwa [hu, Nat.card_units, natCard_subalgebra_eq] at this

/-- The `SeressData` of a maximal solvable primitive group. -/
noncomputable def toSeressData (hG : IsMaxSolvablePrimitive G) : SeressData p G where
  K := M.K
  isField := M.isField
  a := finrank (ZMod p) M.K
  e := M.e
  card_K := natCard_subalgebra_eq M.K
  A := M.A
  B := M.B
  C := M.C
  mem_A := M.mem_A
  A_le_B := M.sup.A_le_B
  B_le_C := M.sup.B_le_C
  C_le_G := M.sup.C_le_G
  A_normal := M.sup.A_norm
  A_max := M.sup.A_max
  B_normal := M.sup.B_norm
  C_normal := M.sup.C_norm
  C_eq := M.sup.C_eq
  finrank_eq := M.finrank_V
  card_B := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup M.sup.AB
    have h2 : Nat.card M.sup.AB = Nat.card M.A :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe M.sup.A_le_B).toEquiv
    rw [h1, h2, M.natCard_quot hG]
  prime_dvd := fun _ hq hqe => M.prime_dvd hG hq hqe
  index_dvd := M.card_dvd
  comm_mem_A := fun x hx y hy => by rw [← commutatorElement_def]; exact M.sup.B_comm x hx y hy
  rad_pow_mem_A := by
    have he := M.natCard_quot_pos hG
    have hpow : ∀ x ∈ M.B, x ^ (M.e ^ 2) ∈ M.A := fun x hx => by
      rw [← M.sup.mk_pow_eq_one_iff ⟨x, hx⟩, ← M.natCard_quot hG]
      exact pow_card_eq_one'
    have := M.sup.pow_rad_mem_A (pow_pos he 2) hpow
    rwa [Nat.primeFactors_pow _ two_ne_zero] at this
  center_B := fun _ hx h => M.sup.center_B hx h
  faithful := fun g hg h => by
    let _ : Field M.K := M.isField.toField
    exact M.sup.mem_B_of_commutator_mem M.bmax M.toK M.toK_injective hg fun x hx => by
      rw [commutatorElement_def]; exact h x hx

end MaxPrimData

/-- **WS1 target** ([Ser96, Lemmas 2.2, 2.3]): every maximal solvable primitive subgroup of
`GL(V)` over `𝔽_p` carries `SeressData` with the order bound on `C / B` and the fixed-point
bounds. -/
theorem maxPrimitiveStructure_holds : MaxPrimitiveStructure := by
  intro p _ V _ _ _ G hG
  obtain ⟨M⟩ := exists_maxPrimData hG
  let D := M.toSeressData hG
  exact ⟨D, D.cardCBound_of hG.2.1, D.fixedPoints_of⟩

/-- **WS1 target**: `PrimeOrdTransfer` for every `SeressData` of a maximal solvable primitive
group. -/
theorem primeOrdTransferAll_holds : PrimeOrdTransferAll :=
  fun _ _ _ _ _ _ _ D hG => D.primeOrdTransfer_of hG.2.1

end ShortestVectorLIP.HM16
