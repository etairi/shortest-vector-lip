import ShortestVectorLIP.Groups.HM16.Structure.CommField
import ShortestVectorLIP.Groups.HM16.Structure.TwistedAlgebra

/-!
# The subgroups `A ≤ B ≤ C` of a maximal solvable primitive group (M5, workstream WS1)

[Ser96, Lemma 2.2] (a)–(c), after [Sup76, Lemma 19.1, Thm 19.1, §20.2]. Let `G ≤ GL(V)` over
`𝔽_p` be maximal solvable primitive.

* `IsMaxSolvablePrimitive.le_of_normalizes`: a solvable subgroup normalized by `G` lies in `G`.
* `exists_maxPrimData`: there are `A`, `B`, `C`, `K` with: `A` a maximal abelian subgroup of `G`
  normalized by `G`; `K = 𝔽_p[A]` a field with `A = K^×` (`mem_A`); `C = C_G(A)`; `B` maximal
  among `A ≤ X ≤ C` normalized by `G` with `⁅X, X⁆ ≤ A`.
* `MaxPrimData.card_dvd`: `|G| ∣ [K : 𝔽_p] |C|` (`G / C` embeds in `Gal(K / 𝔽_p)`).
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement
open Module

section General

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Conjugation by an element normalizing `X` preserves the span of `X`. -/
theorem conj_mem_adjoin_endSet {X : Subgroup (V ≃ₗ[F] V)} {g : V ≃ₗ[F] V}
    (hg : ∀ x ∈ X, g * x * g⁻¹ ∈ X) {z : Module.End F V}
    (hz : z ∈ Algebra.adjoin F (endSet X)) :
    endHom F V g * z * endHom F V g⁻¹ ∈ Algebra.adjoin F (endSet X) := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    change endHom F V g * endHom F V b * endHom F V g⁻¹ ∈ _
    rw [← map_mul, ← map_mul]
    exact Algebra.subset_adjoin ⟨_, hg b hb, rfl⟩
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, endHom_mul_inv]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) c
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    have : endHom F V g * (x * y) * endHom F V g⁻¹ =
        (endHom F V g * x * endHom F V g⁻¹) * (endHom F V g * y * endHom F V g⁻¹) := by
      simp only [mul_assoc]
      rw [← mul_assoc (endHom F V g⁻¹) (endHom F V g), endHom_inv_mul, one_mul]
    rw [this]
    exact Subalgebra.mul_mem _ hx hy

/-- An endomorphism commuting with every element of `X` commutes with the span of `X`. -/
theorem commute_of_mem_adjoin_endSet {X : Subgroup (V ≃ₗ[F] V)} {y : Module.End F V}
    (hy : ∀ x ∈ X, endHom F V x * y = y * endHom F V x) {z : Module.End F V}
    (hz : z ∈ Algebra.adjoin F (endSet X)) : z * y = y * z := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact hy b hb
  | algebraMap c => exact Algebra.commutes c y
  | add x z _ _ hx hz => rw [add_mul, mul_add, hx, hz]
  | mul x z _ _ hx hz => rw [mul_assoc, hz, ← mul_assoc, hx, mul_assoc]

/-- The span of an abelian subgroup is commutative. -/
theorem commute_adjoin_endSet {X : Subgroup (V ≃ₗ[F] V)} (hX : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x)
    {z w : Module.End F V} (hz : z ∈ Algebra.adjoin F (endSet X))
    (hw : w ∈ Algebra.adjoin F (endSet X)) : z * w = w * z := by
  refine commute_of_mem_adjoin_endSet (fun x hx => ?_) hz
  refine (commute_of_mem_adjoin_endSet (fun y hy => ?_) hw).symm
  rw [← map_mul, ← map_mul, hX y hy x hx]

end General

section MaxSolvable

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V] {G : Subgroup (V ≃ₗ[ZMod p] V)}

omit [FiniteDimensional (ZMod p) V] in
/-- **Maximality.** A solvable subgroup normalized by a maximal solvable group lies in it. -/
theorem IsMaxSolvablePrimitive.le_of_normalizes (hG : IsMaxSolvablePrimitive G)
    {X : Subgroup (V ≃ₗ[ZMod p] V)} (hX : Group.IsSolvable X)
    (hnorm : ∀ g ∈ G, ∀ x ∈ X, g * x * g⁻¹ ∈ X) : X ≤ G := by
  have h := hG.2.2 (G ⊔ X) le_sup_left (isSolvable_sup_of_normalizes hG.2.1 hX hnorm)
  rw [← h]
  exact le_sup_right

/-- The data `A ≤ B ≤ C ≤ G` and `K` of [Ser96, Lemma 2.2] for a maximal solvable primitive `G`. -/
structure MaxPrimData (G : Subgroup (V ≃ₗ[ZMod p] V)) where
  A : Subgroup (V ≃ₗ[ZMod p] V)
  B : Subgroup (V ≃ₗ[ZMod p] V)
  C : Subgroup (V ≃ₗ[ZMod p] V)
  sup : SupData G A B C
  bmax : BMax G A B C
  isField : IsField (Algebra.adjoin (ZMod p) (endSet A))
  mem_A : ∀ g, g ∈ A ↔ endHom (ZMod p) V g ∈ Algebra.adjoin (ZMod p) (endSet A)

/-- **Existence of the data** ([Sup76, Lemma 19.1, §20.2]). -/
theorem exists_maxPrimData (hG : IsMaxSolvablePrimitive G) : Nonempty (MaxPrimData G) := by
  classical
  set F := ZMod p
  have hprim := hG.1
  have hsolv := hG.2.1
  -- `A`: a maximal abelian subgroup of `G` normalized by `G`
  obtain ⟨A, ⟨hAG, hAnorm, hAcomm⟩, hAmax⟩ := (wellFounded_gt (α := Subgroup (V ≃ₗ[F] V))).has_min
    {X | X ≤ G ∧ (∀ g ∈ G, ∀ x ∈ X, g * x * g⁻¹ ∈ X) ∧ ∀ x ∈ X, ∀ y ∈ X, x * y = y * x}
    ⟨⊥, bot_le, fun g _ x hx => by rw [Subgroup.mem_bot] at hx ⊢; rw [hx]; group,
      fun x hx y hy => by rw [Subgroup.mem_bot] at hx hy; rw [hx, hy]⟩
  have hAmax' : ∀ X : Subgroup (V ≃ₗ[F] V), X ≤ G → (∀ g ∈ G, ∀ x ∈ X, g * x * g⁻¹ ∈ X) →
      (∀ x ∈ X, ∀ y ∈ X, x * y = y * x) → A ≤ X → X ≤ A := by
    intro X hXG hXn hXc hAX
    by_contra h
    exact hAmax X ⟨hXG, hXn, hXc⟩ (lt_of_le_of_ne hAX fun e => h (e ▸ le_rfl))
  -- `K = 𝔽_p[A]` is a field
  set K := Algebra.adjoin F (endSet A) with hK
  have hKfield : IsField K := isField_of_commute_of_normalizes hprim K
    (fun x hx y hy => commute_adjoin_endSet hAcomm hx hy)
    (fun g hg x hx => conj_mem_adjoin_endSet (hAnorm g hg) hx)
  -- `U = K^×` lies in `G` and equals `A`
  let U : Subgroup (V ≃ₗ[F] V) :=
    { carrier := {g | endHom F V g ∈ K}
      mul_mem' := fun {g h} hg hh => by
        simp only [Set.mem_ofPred_eq, map_mul] at hg hh ⊢
        exact K.mul_mem hg hh
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one]
        exact K.one_mem
      inv_mem' := fun {g} hg => by
        simp only [Set.mem_ofPred_eq] at hg ⊢
        have hne : (⟨endHom F V g, hg⟩ : K) ≠ 0 := by
          intro h0
          have := congrArg Subtype.val h0
          simp only [ZeroMemClass.coe_zero] at this
          have h1 := endHom_mul_inv g
          rw [this, zero_mul] at h1
          have : Nontrivial V := hprim.1.1
          exact zero_ne_one h1
        obtain ⟨k', hk'⟩ := hKfield.mul_inv_cancel hne
        have h1 : endHom F V g * (k' : Module.End F V) = 1 := congrArg Subtype.val hk'
        have : endHom F V g⁻¹ = k' :=
          calc endHom F V g⁻¹ = endHom F V g⁻¹ * (endHom F V g * k') := by rw [h1, mul_one]
            _ = k' := by rw [← mul_assoc, endHom_inv_mul, one_mul]
        rw [this]
        exact k'.2 }
  have hUab : ∀ x ∈ U, ∀ y ∈ U, x * y = y * x := fun x hx y hy =>
    endHom_injective (by rw [map_mul, map_mul]; exact commute_adjoin_endSet hAcomm hx hy)
  have hUnorm : ∀ g ∈ G, ∀ u ∈ U, g * u * g⁻¹ ∈ U := fun g hg u hu => by
    change endHom F V (g * u * g⁻¹) ∈ K
    rw [map_mul, map_mul]
    exact conj_mem_adjoin_endSet (hAnorm g hg) hu
  have hUG : U ≤ G := hG.le_of_normalizes
    (Group.isSolvable_of_comm fun x y => Subtype.ext (hUab x x.2 y y.2)) hUnorm
  have hAU : A ≤ U := fun a ha => Algebra.subset_adjoin ⟨a, ha, rfl⟩
  have hUA : U ≤ A := hAmax' U hUG hUnorm hUab hAU
  have hmemA : ∀ g, g ∈ A ↔ endHom F V g ∈ K := fun g => ⟨fun h => hAU h, fun h => hUA h⟩
  -- `C = C_G(A)`
  let C : Subgroup (V ≃ₗ[F] V) := G ⊓ Subgroup.centralizer (A : Set (V ≃ₗ[F] V))
  have hCeq : ∀ g, g ∈ C ↔ g ∈ G ∧ ∀ a ∈ A, g * a = a * g := fun g => by
    simp only [C, Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
    exact ⟨fun h => ⟨h.1, fun a ha => (h.2 a ha).symm⟩, fun h => ⟨h.1, fun a ha => (h.2 a ha).symm⟩⟩
  have hAC : A ≤ C := fun a ha => (hCeq a).mpr ⟨hAG ha, fun a' ha' => hAcomm a ha a' ha'⟩
  -- `B`: maximal with `A ≤ B ≤ C`, normalized by `G`, `⁅B, B⁆ ≤ A`
  obtain ⟨B, ⟨hAB, hBC, hBnorm, hBcomm⟩, hBmax⟩ :=
    (wellFounded_gt (α := Subgroup (V ≃ₗ[F] V))).has_min
    {X | A ≤ X ∧ X ≤ C ∧ (∀ g ∈ G, ∀ x ∈ X, g * x * g⁻¹ ∈ X) ∧ ∀ x ∈ X, ∀ y ∈ X, ⁅x, y⁆ ∈ A}
    ⟨A, le_rfl, hAC, hAnorm, fun x hx y hy => by
      rw [commutatorElement_def, hAcomm x hx y hy, mul_inv_cancel_right, mul_inv_cancel]
      exact A.one_mem⟩
  have hBmax' : BMax G A B C := by
    intro X hAX hXC hXn hXc hBX
    by_contra h
    exact hBmax X ⟨hAX, hXC, hXn, hXc⟩ (lt_of_le_of_ne hBX fun e => h (e ▸ le_rfl))
  exact ⟨{ A := A, B := B, C := C
           sup := { solvable := hsolv, A_le_B := hAB, B_le_C := hBC, C_le_G := inf_le_left
                    A_norm := hAnorm, B_norm := hBnorm, A_comm := hAcomm, A_max := hAmax'
                    C_eq := hCeq, B_comm := hBcomm }
           bmax := hBmax', isField := hKfield, mem_A := hmemA }⟩

namespace MaxPrimData

variable (M : MaxPrimData G)

/-- The field `K = 𝔽_p[A]`. -/
abbrev K : Subalgebra (ZMod p) (Module.End (ZMod p) V) := Algebra.adjoin (ZMod p) (endSet M.A)

/-- Conjugation by `g ∈ G` as an automorphism of `K`. -/
noncomputable def conjK (g : G) : M.K ≃ₐ[ZMod p] M.K where
  toFun x := ⟨endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V) * (x : Module.End (ZMod p) V) *
      endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V)⁻¹,
    conj_mem_adjoin_endSet (M.sup.A_norm g g.2) x.2⟩
  invFun x := ⟨endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V)⁻¹ * (x : Module.End (ZMod p) V) *
      endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V)⁻¹⁻¹,
    conj_mem_adjoin_endSet (M.sup.A_norm _ (G.inv_mem g.2)) x.2⟩
  left_inv x := Subtype.ext (by
    simp only [inv_inv, mul_assoc]
    rw [endHom_inv_mul, mul_one, ← mul_assoc, endHom_inv_mul, one_mul])
  right_inv x := Subtype.ext (by
    simp only [inv_inv, mul_assoc]
    rw [endHom_mul_inv, mul_one, ← mul_assoc, endHom_mul_inv, one_mul])
  map_mul' x y := Subtype.ext (by
    simp only [MulMemClass.coe_mul, mul_assoc]
    rw [← mul_assoc (endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V)⁻¹)
      (endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V)), endHom_inv_mul, one_mul])
  map_add' x y := Subtype.ext (by simp only [AddMemClass.coe_add, mul_add, add_mul])
  commutes' c := Subtype.ext (by
    simp only [Subalgebra.coe_algebraMap]
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, endHom_mul_inv])

/-- The Galois action `G → Aut(K)`. -/
noncomputable def galHom : G →* (M.K ≃ₐ[ZMod p] M.K) where
  toFun := M.conjK
  map_one' := AlgEquiv.ext fun x => Subtype.ext (by
    change endHom (ZMod p) V ((1 : G) : V ≃ₗ[ZMod p] V) * (x : Module.End (ZMod p) V) *
      endHom (ZMod p) V ((1 : G) : V ≃ₗ[ZMod p] V)⁻¹ = x
    rw [OneMemClass.coe_one, inv_one, map_one, one_mul, mul_one])
  map_mul' g h := AlgEquiv.ext fun x => Subtype.ext (by
    simp only [conjK, AlgEquiv.coe_mk, Equiv.coe_fn_mk, AlgEquiv.mul_apply, Subgroup.coe_mul,
      mul_inv_rev, map_mul, mul_assoc])

omit [FiniteDimensional (ZMod p) V] in
theorem galHom_ker : M.galHom.ker = M.C.subgroupOf G := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, M.sup.C_eq]
  constructor
  · intro h
    refine ⟨g.2, fun a ha => endHom_injective ?_⟩
    have h1 := congrArg (fun φ : M.K ≃ₐ[ZMod p] M.K => (φ ⟨_, Algebra.subset_adjoin ⟨a, ha, rfl⟩⟩
      : Module.End (ZMod p) V)) h
    simp only [galHom, MonoidHom.coe_mk, OneHom.coe_mk, conjK, AlgEquiv.coe_mk, Equiv.coe_fn_mk,
      AlgEquiv.one_apply] at h1
    change endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V) * endHom (ZMod p) V a *
      endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V)⁻¹ = endHom (ZMod p) V a at h1
    rw [map_mul, map_mul]
    calc endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V) * endHom (ZMod p) V a
        = endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V) * endHom (ZMod p) V a *
          endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V)⁻¹ * endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V) := by
          rw [mul_assoc _ (endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V)⁻¹), endHom_inv_mul, mul_one]
      _ = endHom (ZMod p) V a * endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V) := by rw [h1]
  · rintro ⟨-, hc⟩
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    simp only [galHom, MonoidHom.coe_mk, OneHom.coe_mk, conjK, AlgEquiv.coe_mk, Equiv.coe_fn_mk,
      AlgEquiv.one_apply]
    have := commute_of_mem_adjoin_endSet (y := endHom (ZMod p) V (g : V ≃ₗ[ZMod p] V))
      (fun a ha => by
      rw [← map_mul, ← map_mul, hc a ha]) x.2
    rw [← this, mul_assoc, endHom_mul_inv, mul_one]

/-- **[Ser96, Lemma 2.2(c)]**: `|G| ∣ [K : 𝔽_p] |C|`. -/
theorem card_dvd : Nat.card G ∣ Module.finrank (ZMod p) M.K * Nat.card M.C := by
  let _ : Field M.K := M.isField.toField
  have hfin : Finite (Module.End (ZMod p) V) := Module.finite_of_finite (ZMod p)
  have : Fintype M.K := Fintype.ofFinite _
  have hgal : Nat.card (M.K ≃ₐ[ZMod p] M.K) = Module.finrank (ZMod p) M.K :=
    IsGalois.card_aut_eq_finrank _ _
  have h1 : Nat.card G = Nat.card M.galHom.range * Nat.card M.galHom.ker := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange M.galHom).toEquiv,
      ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
  have h2 : Nat.card M.galHom.ker = Nat.card M.C := by
    rw [galHom_ker]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe M.sup.C_le_G).toEquiv
  rw [h1, h2, ← hgal]
  exact Nat.mul_dvd_mul_right (Subgroup.card_subgroup_dvd_card _) _

end MaxPrimData

end MaxSolvable

end ShortestVectorLIP.HM16
