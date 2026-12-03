import ShortestVectorLIP.Groups.HM16.Structure.InnerC

/-!
# `|B : A| = e²` (M5, workstream WS1)

[Ser96, Lemma 2.2(d),(g)], after [Sup76, Thm 20.1, Thm 20.3]. For `M : MaxPrimData G` let `e` be
defined by `|V| = |K|^e` (`e = dim_K V`). Then `|B / A| = e²`.

* `≤`: the span `R` of `B` consists of `K`-linear maps, so `|K|^{|B/A|} = |R| ≤ |V|^e = |K|^{e²}`.
* `≥` ([Sup76, Thm 20.1]): let `Σ = End_G V`, a field contained in `K` (maximality of `G` and of
  `A`). By density `End_Σ V ⊆ span(G)`, and `span(G) = ∑_{t ∈ G/C} t · span(C) ⊆ ∑_t t R`
  (`C ⊆ R`, `InnerC.lean`), so `|V|^m ≤ |R|^{|G:C|}` where `|V| = |Σ|^m`. Since `G/C` acts
  faithfully on `K` fixing `Σ`, `|Σ|^{|G:C|} ≤ |K|` (Artin). Comparing exponents of `p` gives
  `e² ≤ |B / A|`.

## Main results

* `MaxPrimData.e`, `MaxPrimData.natCard_V`, `MaxPrimData.finrank_V`.
* `MaxPrimData.centralizer_endSet_le_K`: `Σ ⊆ K`.
* `MaxPrimData.natCard_quot`: `|B / A| = e²`.
-/

namespace ShortestVectorLIP.HM16

open scoped commutatorElement
open Module

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V] {G : Subgroup (V ≃ₗ[ZMod p] V)}

/-- Cardinality of a subspace of `End V`. -/
theorem natCard_subalgebra_eq (S : Subalgebra (ZMod p) (Module.End (ZMod p) V)) :
    Nat.card S = p ^ finrank (ZMod p) S := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

theorem natCard_V_eq : Nat.card V = p ^ finrank (ZMod p) V := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

namespace MaxPrimData

variable (M : MaxPrimData G)

/-- `e = dim_K V`, defined by `|V| = |K|^e`. -/
noncomputable def e : ℕ := (exists_natCard_centralizer M.K M.isField).choose

theorem natCard_V : Nat.card V = Nat.card M.K ^ M.e :=
  (exists_natCard_centralizer M.K M.isField).choose_spec.1

theorem natCard_centralizer_K :
    Nat.card (Subalgebra.centralizer (ZMod p) (M.K : Set (Module.End (ZMod p) V))) =
      Nat.card V ^ M.e :=
  (exists_natCard_centralizer M.K M.isField).choose_spec.2

/-- **[Ser96, Lemma 2.2(d)]**: `dim V = a e`. -/
theorem finrank_V : finrank (ZMod p) V = finrank (ZMod p) M.K * M.e := by
  have h := M.natCard_V
  rw [natCard_V_eq (p := p), natCard_subalgebra_eq, ← pow_mul] at h
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le h

/-- **`Σ ⊆ K`**: the centralizer of `G` lies in `K` (maximality of `G` and `A`). -/
theorem centralizer_endSet_le_K (hG : IsMaxSolvablePrimitive G) :
    Subalgebra.centralizer (ZMod p) (endSet G) ≤ M.K := by
  classical
  set S := Subalgebra.centralizer (ZMod p) (endSet G)
  have hS : IsField S := isField_centralizer_endSet hG.1.1
  have hSc : ∀ s ∈ S, ∀ g ∈ G, endHom _ V g * s = s * endHom _ V g := fun s hs g hg =>
    (Subalgebra.mem_centralizer_iff _).mp hs _ ⟨g, hg, rfl⟩
  -- `U_Σ = Σ^×`
  let U : Subgroup (V ≃ₗ[ZMod p] V) :=
    { carrier := {g | endHom _ V g ∈ S}
      mul_mem' := fun {g h} hg hh => by
        simp only [Set.mem_ofPred_eq, map_mul] at hg hh ⊢
        exact S.mul_mem hg hh
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one]
        exact S.one_mem
      inv_mem' := fun {g} hg => by
        simp only [Set.mem_ofPred_eq] at hg ⊢
        have hne : (⟨endHom _ V g, hg⟩ : S) ≠ 0 := by
          intro h0
          have := congrArg Subtype.val h0
          simp only [ZeroMemClass.coe_zero] at this
          have h1 := endHom_mul_inv g
          rw [this, zero_mul] at h1
          have : Nontrivial V := hG.1.1.1
          exact zero_ne_one h1
        obtain ⟨k', hk'⟩ := hS.mul_inv_cancel hne
        have h1 : endHom _ V g * (k' : Module.End (ZMod p) V) = 1 := congrArg Subtype.val hk'
        have : endHom _ V g⁻¹ = k' :=
          calc endHom _ V g⁻¹ = endHom _ V g⁻¹ * (endHom _ V g * k') := by rw [h1, mul_one]
            _ = k' := by rw [← mul_assoc, endHom_inv_mul, one_mul]
        rw [this]
        exact k'.2 }
  have hUc : ∀ u ∈ U, ∀ g ∈ G, g * u = u * g := fun u hu g hg =>
    endHom_injective (by rw [map_mul, map_mul]; exact hSc _ hu g hg)
  have hUab : ∀ x ∈ U, ∀ y ∈ U, x * y = y * x := fun x hx y hy =>
    endHom_injective (by
      rw [map_mul, map_mul]
      exact congrArg Subtype.val (hS.mul_comm ⟨_, hx⟩ ⟨_, hy⟩))
  have hUnorm : ∀ g ∈ G, ∀ u ∈ U, g * u * g⁻¹ ∈ U := fun g hg u hu => by
    rw [hUc u hu g hg, mul_inv_cancel_right]
    exact hu
  have hUG : U ≤ G := hG.le_of_normalizes
    (Group.isSolvable_of_comm fun x y => Subtype.ext (hUab x x.2 y y.2)) hUnorm
  -- `U ⊔ A` is abelian and normalized by `G`, hence `U ≤ A`
  have hX : U ⊔ M.A ≤ M.A := by
    refine M.sup.A_max _ (sup_le hUG M.sup.A_le_G) (normalizes_sup hUnorm M.sup.A_norm) ?_
      le_sup_right
    intro x hx y hy
    have := commutator_mem_of_mem_sup (A := ⊥) (H₁ := U) (H₂ := M.A)
      (fun s _ a ha => by rw [Subgroup.mem_bot.mp ha, mul_one, one_mul]) (by
        rintro x (hx | hx) y (hy | hy)
        · rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]; exact hUab x hx y hy
        · rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
          exact (hUc x hx y (M.sup.A_le_G hy)).symm
        · rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
          exact hUc y hy x (M.sup.A_le_G hx)
        · rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
          exact M.sup.A_comm x hx y hy) x hx y hy
    rwa [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
  intro s hs
  by_cases hs0 : s = 0
  · rw [hs0]
    exact M.K.zero_mem
  obtain ⟨s', hs'⟩ := hS.mul_inv_cancel (a := (⟨s, hs⟩ : S)) (fun h => hs0 (by
    simpa using congrArg Subtype.val h))
  have h1 : s * (s' : Module.End (ZMod p) V) = 1 := congrArg Subtype.val hs'
  have h2 : (s' : Module.End (ZMod p) V) * s = 1 := by
    rw [← h1]
    exact congrArg Subtype.val (hS.mul_comm s' ⟨s, hs⟩)
  let g : V ≃ₗ[ZMod p] V := LinearEquiv.ofLinearMap s s' h1 h2
  have hg : g ∈ U := hs
  exact (M.mem_A g).mp (hX (Subgroup.mem_sup_left hg))

/-- **Artin** ([Sup76, Thm 20.1]): `|Σ| ^ |G : C| ≤ |K|`, since `G / C` acts faithfully on `K`
fixing `Σ ⊆ K` pointwise. -/
theorem natCard_centralizer_pow_index_le (hG : IsMaxSolvablePrimitive G) :
    Nat.card (Subalgebra.centralizer (ZMod p) (endSet G)) ^ (M.C.subgroupOf G).index ≤
      Nat.card M.K := by
  let _ : Field M.K := M.isField.toField
  have : Finite (Module.End (ZMod p) V) := Module.finite_of_finite (ZMod p)
  set H := M.galHom.range
  have hH : Nat.card H = (M.C.subgroupOf G).index := by
    rw [← M.galHom_ker, Subgroup.index_ker]
  set FH := IntermediateField.fixedField H
  have hfr : finrank FH M.K = Nat.card H := IntermediateField.finrank_fixedField_eq_card H
  have hKFH : Nat.card M.K = Nat.card FH ^ finrank FH M.K := Module.natCard_eq_pow_finrank
  have hle := M.centralizer_endSet_le_K hG
  have hinj : Nat.card (Subalgebra.centralizer (ZMod p) (endSet G)) ≤ Nat.card FH := by
    have : Finite FH := Subtype.finite
    refine Nat.card_le_card_of_injective (fun s => (⟨⟨s, hle s.2⟩, ?_⟩ : FH)) ?_
    · rw [IntermediateField.mem_fixedField_iff]
      rintro _ ⟨g, rfl⟩
      apply Subtype.ext
      change endHom _ V (g : V ≃ₗ[ZMod p] V) * (s : Module.End (ZMod p) V) *
        endHom _ V (g : V ≃ₗ[ZMod p] V)⁻¹ = s
      have hc : endHom _ V (g : V ≃ₗ[ZMod p] V) * (s : Module.End (ZMod p) V) =
          s * endHom _ V (g : V ≃ₗ[ZMod p] V) :=
        (Subalgebra.mem_centralizer_iff _).mp s.2 _ ⟨g, g.2, rfl⟩
      rw [hc, mul_assoc, endHom_mul_inv, mul_one]
    · intro s t h
      exact Subtype.ext (congrArg (fun x : FH => ((x : M.K) : Module.End (ZMod p) V)) h)
  rw [hKFH, hfr, hH]
  exact Nat.pow_le_pow_left hinj _

/-- **Density** ([Sup76, Thm 14.7, Lemma 20.1]): `|End_Σ V| ≤ |R| ^ |G : C|`. -/
theorem natCard_centralizer_centralizer_le (hG : IsMaxSolvablePrimitive G) :
    Nat.card (Subalgebra.centralizer (ZMod p)
        (Subalgebra.centralizer (ZMod p) (endSet G) : Set (Module.End (ZMod p) V))) ≤
      Nat.card (spanB M.B) ^ (M.C.subgroupOf G).index := by
  classical
  have : Finite (Module.End (ZMod p) V) := Module.finite_of_finite (ZMod p)
  set T := G ⧸ M.C.subgroupOf G
  have : Fintype T := Fintype.ofFinite T
  let Ψ : (T → spanB M.B) →ₗ[ZMod p] Module.End (ZMod p) V :=
    { toFun := fun r => ∑ t, endHom _ V ((Quotient.out t : G) : V ≃ₗ[ZMod p] V) *
        (r t : Module.End (ZMod p) V)
      map_add' := fun r r' => by
        simp only [Pi.add_apply, Subalgebra.coe_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c r => by
        simp only [Pi.smul_apply, Subalgebra.coe_smul, mul_smul_comm, RingHom.id_apply,
          Finset.smul_sum] }
  have hspan : Subalgebra.toSubmodule (Algebra.adjoin (ZMod p) (endSet G)) ≤ LinearMap.range Ψ := by
    rw [Algebra.adjoin_eq_span, endSet_eq, Submonoid.closure_eq, Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (M.C.subgroupOf G) (⟨g, hg⟩ : G)
    have hhC : ((h : G) : V ≃ₗ[ZMod p] V) ∈ M.C := Subgroup.mem_subgroupOf.mp h.2
    have hR := M.endHom_mem_spanB_of_mem_C hG (M.C.inv_mem hhC)
    refine ⟨Pi.single (QuotientGroup.mk ⟨g, hg⟩ : T) ⟨_, hR⟩, ?_⟩
    change ∑ t, _ = _
    refine (Fintype.sum_eq_single (QuotientGroup.mk ⟨g, hg⟩ : T) fun t ht => ?_).trans ?_
    · rw [Pi.single_eq_of_ne ht, ZeroMemClass.coe_zero, mul_zero]
    rw [Pi.single_eq_same]
    change endHom _ V (((QuotientGroup.mk ⟨g, hg⟩ : T).out : G) : V ≃ₗ[ZMod p] V) *
      endHom _ V ((h : G) : V ≃ₗ[ZMod p] V)⁻¹ = endHom _ V g
    rw [hh, ← map_mul]
    simp
  have hsub : ∀ f ∈ Subalgebra.centralizer (ZMod p)
      (Subalgebra.centralizer (ZMod p) (endSet G) : Set (Module.End (ZMod p) V)),
      f ∈ LinearMap.range Ψ := by
    intro f hf
    refine hspan (mem_adjoin_endSet_of_commute hG.1.1 fun y hy => ?_)
    exact ((Subalgebra.mem_centralizer_iff _).mp hf y hy).symm
  have h1 := Nat.card_le_card_of_injective
    (fun f : Subalgebra.centralizer (ZMod p)
      (Subalgebra.centralizer (ZMod p) (endSet G) : Set (Module.End (ZMod p) V)) =>
      (⟨f, hsub f f.2⟩ : LinearMap.range Ψ))
    (fun f g h => Subtype.ext (Subtype.mk.inj h))
  have h2 := Nat.card_le_card_of_surjective _ (LinearMap.surjective_rangeRestrict Ψ)
  rw [Nat.card_fun] at h2
  exact h1.trans h2

/-- **`|R| ≤ |V|^e`**: the span of `B` consists of `K`-linear maps. -/
theorem natCard_spanB_le : Nat.card (spanB M.B) ≤ Nat.card V ^ M.e := by
  have : Finite (Module.End (ZMod p) V) := Module.finite_of_finite (ZMod p)
  rw [← M.natCard_centralizer_K]
  exact Nat.card_le_card_of_injective (fun r => (⟨r, (Subalgebra.mem_centralizer_iff _).mpr
    fun k hk => (M.twist.commute_K_of_mem_spanB r.2 hk).symm⟩ :
      Subalgebra.centralizer (ZMod p) (M.K : Set (Module.End (ZMod p) V))))
    (fun r s h => Subtype.ext (Subtype.mk.inj h))

/-- **[Ser96, Lemma 2.2(g)]**: `|B / A| = e²`. -/
theorem natCard_quot (hG : IsMaxSolvablePrimitive G) :
    Nat.card (M.B ⧸ M.sup.AB) = M.e ^ 2 := by
  have : Nontrivial V := hG.1.1.1
  have hp := (Fact.out : p.Prime)
  set a := finrank (ZMod p) M.K
  set n := finrank (ZMod p) V
  set P := Nat.card (M.B ⧸ M.sup.AB)
  set idx := (M.C.subgroupOf G).index
  set Sg := Subalgebra.centralizer (ZMod p) (endSet G)
  set s := finrank (ZMod p) Sg
  obtain ⟨m, hVm, hCm⟩ := exists_natCard_centralizer Sg (isField_centralizer_endSet hG.1.1)
  have hR : Nat.card (spanB M.B) = p ^ (a * P) := by
    rw [M.twist.natCard_spanB, natCard_subalgebra_eq, ← pow_mul]
  have hn : n = a * M.e := M.finrank_V
  have hnm : n = s * m := by
    rw [natCard_V_eq (p := p), natCard_subalgebra_eq, ← pow_mul] at hVm
    exact Nat.pow_right_injective hp.two_le hVm
  have h1 : n * m ≤ a * P * idx := by
    have := M.natCard_centralizer_centralizer_le hG
    rw [hCm, hR, natCard_V_eq (p := p), ← pow_mul, ← pow_mul] at this
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp this
  have h2 : s * idx ≤ a := by
    have := M.natCard_centralizer_pow_index_le hG
    rw [natCard_subalgebra_eq, natCard_subalgebra_eq, ← pow_mul] at this
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp this
  have h3 : a * P ≤ a * (M.e * M.e) := by
    have := M.natCard_spanB_le
    rw [hR, natCard_V_eq (p := p), ← pow_mul, show finrank (ZMod p) V = a * M.e from hn] at this
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp this
    nlinarith
  have ha : 0 < a := by
    have hK : 1 < Nat.card M.K := by
      have : Nontrivial M.K := ⟨⟨0, 1, fun h => by
        have := congrArg Subtype.val h
        simp only [ZeroMemClass.coe_zero, OneMemClass.coe_one] at this
        exact zero_ne_one this⟩⟩
      have : Finite (Module.End (ZMod p) V) := Module.finite_of_finite (ZMod p)
      exact Finite.one_lt_card
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [natCard_subalgebra_eq, show finrank (ZMod p) M.K = 0 from h0, pow_zero] at hK
    exact lt_irrefl _ hK
  have h4 : a * (a * (M.e * M.e)) ≤ a * (a * P) := by
    have : n * n ≤ a * a * P := by
      calc n * n = s * (n * m) := by rw [hnm]; ring
        _ ≤ s * (a * P * idx) := Nat.mul_le_mul_left _ h1
        _ = (s * idx) * (a * P) := by ring
        _ ≤ a * (a * P) := Nat.mul_le_mul_right _ h2
        _ = a * a * P := by ring
    rw [hn] at this
    nlinarith
  have h5 := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h4 ha) ha
  have h6 := Nat.le_of_mul_le_mul_left h3 ha
  rw [sq]
  exact le_antisymm h6 h5

end MaxPrimData

end ShortestVectorLIP.HM16
