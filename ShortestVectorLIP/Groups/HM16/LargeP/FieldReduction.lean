import ShortestVectorLIP.Groups.HM16.LargeP.Semilinear
import ShortestVectorLIP.Groups.HM16.LargeP.Reducible

/-!
# [HM16, §6] for `q ≥ 5`: the field reduction (M5, WS5)

Let `G ≤ GL_𝔽(V)` be solvable and irreducible, and let `T ⊆ End_𝔽(V)` be a subalgebra which is a
field larger than `𝔽` and is normalized by `G` (for primitive `G`, the centre of the commutant of
a normal subgroup; review `docs/notes/M5-WS5-review.md`, §A.5). Then `V` is a `T`-space of smaller
dimension, and:

* the `T`-linear elements of `G` form a subgroup `H` (`commutingSubgroup`), normal in `G`, which
  as a group of `T`-linear maps (`commutingSubgroupT`) is solvable and completely reducible over
  `T` (**repair 2**: Clifford's argument over `T`, `isCompletelyReducibleLin_of_sSup_eq_top`);
* by (★) over `T` and [HM16, Corollary 3.2(1)] over `T`, `H` has a special base `u₁, u₂`;
* by [HM16, Theorem 6.1] (`exists_isBaseLin_of_semilinear`), `G` has a base of size two.

**Repair 1** of the review (replacing `G` by `G·T^×`) is not needed: [HM16, Corollary 3.2(1)] as
proved in `SpecialBase.lean` (`exists_isSpecialBase`) does not assume that the group contains
the scalars.

Main results: `isCompletelyReducibleLin_of_sSup_eq_top` (a sum of irreducible invariant
subspaces is completely reducible), `exists_isBaseLin_two_of_field`.
-/

namespace ShortestVectorLIP.HM16

open Module

section SumOfIrreducibles

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {H : Subgroup (V ≃ₗ[K] V)}

/-- **A sum of irreducible invariant subspaces is completely reducible**: if `V` is the sum of a
family of irreducible `H`-invariant subspaces, every invariant subspace has an invariant
complement. -/
theorem isCompletelyReducibleLin_of_sSup_eq_top (S : Set (Submodule K V))
    (hS : ∀ W ∈ S, IsIrreducibleSubspace H W) (htop : sSup S = ⊤) :
    IsCompletelyReducibleLin H := by
  intro U hU
  obtain ⟨U', ⟨hU'inv, hU'disj⟩, hmax⟩ :=
    (measure fun U' : Submodule K V => finrank K V - finrank K U').wf.has_min
      {U' | IsInvariantLin H U' ∧ U ⊓ U' = ⊥} ⟨⊥, isInvariantLin_bot H, inf_bot_eq U⟩
  refine ⟨U', hU'inv, disjoint_iff.mpr hU'disj, codisjoint_iff.mpr ?_⟩
  by_contra hne
  obtain ⟨W, hWS, hW⟩ : ∃ W ∈ S, ¬ W ≤ U ⊔ U' := by
    by_contra hall
    push Not at hall
    exact hne (eq_top_iff.mpr (htop ▸ sSup_le hall))
  have hWinf : W ⊓ (U ⊔ U') = ⊥ := by
    rcases (hS W hWS).2.2 _ ((hS W hWS).1.inf (hU.sup hU'inv)) inf_le_left with h | h
    · exact h
    · exact absurd (h ▸ inf_le_right) hW
  have hdisj : U ⊓ (U' ⊔ W) = ⊥ := by
    refine eq_bot_iff.mpr fun u hu => ?_
    obtain ⟨hu, hu'⟩ := Submodule.mem_inf.mp hu
    obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp hu'
    have hw0 : w = 0 := by
      have : w ∈ W ⊓ (U ⊔ U') := by
        refine ⟨hw, ?_⟩
        have : w = (a + w) - a := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right ha)
      rwa [hWinf, Submodule.mem_bot] at this
    rw [hw0, add_zero] at hu ⊢
    have : a ∈ U ⊓ U' := ⟨hu, ha⟩
    rwa [hU'disj] at this
  have hlt : U' < U' ⊔ W := by
    refine lt_of_le_of_ne le_sup_left fun h => hW ?_
    exact (le_sup_right.trans h.symm.le).trans le_sup_right
  refine hmax (U' ⊔ W) ⟨hU'inv.sup (hS W hWS).1, hdisj⟩ ?_
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_le (U' ⊔ W)
  change finrank K V - finrank K ↥(U' ⊔ W) < finrank K V - finrank K U'
  omega

end SumOfIrreducibles

section CommutingSubgroup

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (G : Subgroup (V ≃ₗ[F] V))
  (T : Subalgebra F (Module.End F V))

/-- The `T`-linear elements of `G` (the subgroup `H = G ∩ GL_T(V)` of [HM16, §6]). -/
def commutingSubgroup : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | g ∈ G ∧ ∀ t ∈ T, (g : Module.End F V) * t = t * g}
  mul_mem' := by
    rintro g h ⟨hg, hgT⟩ ⟨hh, hhT⟩
    refine ⟨G.mul_mem hg hh, fun t ht => ?_⟩
    rw [LinearEquiv.coe_toLinearMap_mul, mul_assoc, hhT t ht, ← mul_assoc, hgT t ht, mul_assoc]
  one_mem' := ⟨G.one_mem, fun t _ => LinearMap.ext fun _ => rfl⟩
  inv_mem' := by
    rintro g ⟨hg, hgT⟩
    refine ⟨G.inv_mem hg, fun t ht => LinearMap.ext fun v => ?_⟩
    have := LinearMap.congr_fun (hgT t ht) (g.symm v)
    simp only [mul_apply_eq_comp, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    simp only [mul_apply_eq_comp, LinearEquiv.coe_coe, LinearEquiv.coe_inv]
    rw [← this, LinearEquiv.symm_apply_apply]

variable {G T}

theorem mem_commutingSubgroup {g : V ≃ₗ[F] V} :
    g ∈ commutingSubgroup G T ↔ g ∈ G ∧ ∀ t ∈ T, (g : Module.End F V) * t = t * g :=
  Iff.rfl

/-- A `T`-linear automorphism, as a `T`-linear equivalence. -/
def toLinearEquivOfCommute (g : V ≃ₗ[F] V) (hg : ∀ t ∈ T, (g : Module.End F V) * t = t * g) :
    V ≃ₗ[T] V where
  toFun := g
  invFun := g.symm
  map_add' := g.map_add
  map_smul' t v := by
    have := LinearMap.congr_fun (hg t t.2) v
    simp only [mul_apply_eq_comp, LinearEquiv.coe_coe] at this
    exact this
  left_inv := g.symm_apply_apply
  right_inv := g.apply_symm_apply

/-- `H = G ∩ GL_T(V)` as a group of `T`-linear maps. -/
def commutingHom : commutingSubgroup G T →* (V ≃ₗ[T] V) where
  toFun g := toLinearEquivOfCommute (g : V ≃ₗ[F] V) g.2.2
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

theorem commutingHom_apply (g : commutingSubgroup G T) (v : V) :
    commutingHom g v = (g : V ≃ₗ[F] V) v :=
  rfl

variable (G T) in
/-- The image of `commutingHom`. -/
def commutingSubgroupT : Subgroup (V ≃ₗ[T] V) :=
  (commutingHom (G := G) (T := T)).range

theorem isSolvable_commutingSubgroupT (hG : Group.IsSolvable G) :
    Group.IsSolvable (commutingSubgroupT G T) := by
  have : Group.IsSolvable (commutingSubgroup G T) :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective
      (fun _ hg => hg.1 : commutingSubgroup G T ≤ G))
  exact Group.isSolvable_of_surjective (commutingHom (G := G) (T := T)).rangeRestrict_surjective

end CommutingSubgroup

section FieldStep

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {G : Subgroup (V ≃ₗ[F] V)}

omit [Finite F] in
/-- **Clifford's argument over `T`** (review §A.5, repair 2): if `G` is irreducible and normalizes
the field `T`, then `H = G ∩ GL_T(V)` is completely reducible over `T`. -/
theorem isCompletelyReducibleLin_commutingSubgroupT (hirr : IsIrreducibleLin G)
    (T : Subalgebra F (Module.End F V)) (hT : IsField T)
    (hGT : ∀ g ∈ G, ∀ t ∈ T, conjEnd g t ∈ T) :
    letI : Field T := hT.toField
    IsCompletelyReducibleLin (commutingSubgroupT G T) := by
  classical
  let _ : Field T := hT.toField
  have : IsScalarTower F T V := ⟨fun c t v => rfl⟩
  have : FiniteDimensional T V := Module.Finite.of_restrictScalars_finite F T V
  have : Nontrivial V := hirr.1
  set HT := commutingSubgroupT G T
  obtain ⟨W, hW, -⟩ := exists_isIrreducibleSubspace_le (G := HT) (isInvariantLin_top HT)
    (top_ne_bot (α := Submodule T V))
  -- `T` acts on `g W` (`g ∈ G`)
  have hconj : ∀ g ∈ G, ∀ t : T, ∀ v, (t : Module.End F V) (g v) =
      g (conjEnd g⁻¹ t v) := fun g hg t v => by
    rw [conjEnd_apply]
    change (t : Module.End F V) (g v) = g (g.symm ((t : Module.End F V) (g.symm.symm v)))
    rw [LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
  have hconjT : ∀ g ∈ G, ∀ t : T, conjEnd g⁻¹ t ∈ T := fun g hg t =>
    hGT g⁻¹ (G.inv_mem hg) t t.2
  let gW : ∀ g ∈ G, Submodule T V := fun g hg =>
    { carrier := (g : V → V) '' W
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, W.add_mem ha hb, map_add g a b⟩
      zero_mem' := ⟨0, W.zero_mem, map_zero g⟩
      smul_mem' := by
        rintro t _ ⟨a, ha, rfl⟩
        refine ⟨(⟨conjEnd g⁻¹ t, hconjT g hg t⟩ : T) • a, W.smul_mem _ ha, ?_⟩
        change g (conjEnd g⁻¹ t a) = (t : Module.End F V) (g a)
        rw [hconj g hg t a] }
  have hmem_gW : ∀ g (hg : g ∈ G) v, v ∈ gW g hg ↔ ∃ w ∈ W, g w = v := fun _ _ _ => Iff.rfl
  -- `H` is normal in `G`
  have hnormal : ∀ g ∈ G, ∀ h ∈ commutingSubgroup G T, g⁻¹ * h * g ∈ commutingSubgroup G T := by
    intro g hg h ⟨hh, hhT⟩
    refine ⟨G.mul_mem (G.mul_mem (G.inv_mem hg) hh) hg, fun t ht => ?_⟩
    have hct : conjEnd g t ∈ T := hGT g hg t ht
    refine LinearMap.ext fun v => ?_
    have e := LinearMap.congr_fun (hhT _ hct) (g v)
    simp only [mul_apply_eq_comp, LinearEquiv.coe_coe, conjEnd_apply_apply,
      LinearEquiv.coe_toLinearMap_mul, LinearEquiv.coe_inv] at e ⊢
    change g.symm (h (g (t v))) = t (g.symm (h (g v)))
    rw [e, conjEnd_apply, LinearEquiv.symm_apply_apply]
  -- each `g W` is an irreducible `H`-subspace over `T`
  have hirrgW : ∀ g (hg : g ∈ G), IsIrreducibleSubspace HT (gW g hg) := by
    intro g hg
    have hinvW : ∀ h ∈ commutingSubgroup G T, ∀ w ∈ W, h w ∈ W := fun h hh w hw =>
      hW.1 _ ⟨⟨h, hh⟩, rfl⟩ w hw
    refine ⟨?_, ?_, fun U hU hUle => ?_⟩
    · rintro _ ⟨h, rfl⟩ _ ⟨w, hw, rfl⟩
      refine ⟨(g⁻¹ * h * g : V ≃ₗ[F] V) w, hinvW _ (hnormal g hg h h.2) w hw, ?_⟩
      change g (g.symm ((h : V ≃ₗ[F] V) (g w))) = (h : V ≃ₗ[F] V) (g w)
      rw [LinearEquiv.apply_symm_apply]
    · intro h0
      apply hW.2.1
      refine eq_bot_iff.mpr fun w hw => ?_
      have : g w ∈ gW g hg := ⟨w, hw, rfl⟩
      rw [h0, Submodule.mem_bot] at this
      exact (Submodule.mem_bot T).mpr ((g.map_eq_zero_iff).mp this)
    · -- pull `U` back by `g`
      let U' : Submodule T V :=
        { carrier := {w | g w ∈ U}
          add_mem' := fun ha hb => by
            simp only [Set.mem_ofPred_eq, map_add] at *
            exact U.add_mem ha hb
          zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact U.zero_mem
          smul_mem' := by
            intro t w hw
            simp only [Set.mem_ofPred_eq] at *
            change g ((t : Module.End F V) w) ∈ U
            have := U.smul_mem (⟨conjEnd g t, hGT g hg t t.2⟩ : T) hw
            change (conjEnd g t) (g w) ∈ U at this
            rwa [conjEnd_apply_apply] at this }
      have hU'W : U' ≤ W := by
        intro w hw
        obtain ⟨w', hw', he⟩ := hUle hw
        rwa [← g.injective he]
      have hU'inv : IsInvariantLin HT U' := by
        rintro _ ⟨h, rfl⟩ w hw
        change g ((h : V ≃ₗ[F] V) w) ∈ U
        have hh' := hnormal g⁻¹ (G.inv_mem hg) h h.2
        rw [inv_inv] at hh'
        have := hU (commutingHom ⟨g * h * g⁻¹, hh'⟩) ⟨_, rfl⟩ (g w) hw
        rw [commutingHom_apply] at this
        change g ((h : V ≃ₗ[F] V) (g.symm (g w))) ∈ U at this
        rwa [LinearEquiv.symm_apply_apply] at this
      rcases hW.2.2 U' hU'inv hU'W with h0 | h1
      · refine Or.inl (eq_bot_iff.mpr fun v hv => ?_)
        obtain ⟨w, hw, rfl⟩ := hUle hv
        have : w ∈ U' := hv
        rw [h0, Submodule.mem_bot] at this
        rw [this, map_zero]
        exact Submodule.zero_mem _
      · refine Or.inr (le_antisymm hUle ?_)
        rintro _ ⟨w, hw, rfl⟩
        have : w ∈ U' := h1 ▸ hw
        exact this
  -- the `g W` span `V`
  set S : Set (Submodule T V) := {X | ∃ g, ∃ hg : g ∈ G, X = gW g hg}
  have htop : sSup S = ⊤ := by
    set X := sSup S
    have hXinv : IsInvariantLin G (X.restrictScalars F) := by
      intro g hg v hv
      change v ∈ X at hv
      change g v ∈ X
      have hXS : ∀ g' (hg' : g' ∈ G), gW g' hg' ≤ X := fun g' hg' => le_sSup ⟨g', hg', rfl⟩
      have hv' : v ∈ sSup S := hv
      rw [sSup_eq_iSup'] at hv'
      refine Submodule.iSup_induction _ (motive := fun v => g v ∈ X) hv' ?_ ?_ ?_
      · rintro ⟨_, g', hg', rfl⟩ v ⟨w, hw, rfl⟩
        exact hXS (g * g') (G.mul_mem hg hg') ⟨w, hw, rfl⟩
      · rw [map_zero]
        exact X.zero_mem
      · intro a b ha hb
        rw [map_add]
        exact X.add_mem ha hb
    have hX0 : X.restrictScalars F ≠ ⊥ := by
      intro h0
      apply hW.2.1
      refine eq_bot_iff.mpr fun w hw => ?_
      have hle : gW 1 G.one_mem ≤ X := le_sSup ⟨1, G.one_mem, rfl⟩
      have : w ∈ X := hle ⟨w, hw, rfl⟩
      have h' : w ∈ X.restrictScalars F := this
      rw [h0] at h'
      exact (Submodule.mem_bot T).mpr ((Submodule.mem_bot F).mp h')
    have := (hirr.2 _ hXinv).resolve_left hX0
    exact Submodule.restrictScalars_injective F T V
      (this.trans (Submodule.restrictScalars_top F T V).symm)
  refine isCompletelyReducibleLin_of_sSup_eq_top S ?_ htop
  rintro _ ⟨g, hg, rfl⟩
  exact hirrgW g hg

/-- **[HM16, §6] for `q ≥ 5`** (review §A.5): under (★) in smaller dimension, a solvable
irreducible group normalizing a field `T ⊆ End V` larger than `𝔽` has a base of size two. -/
theorem exists_isBaseLin_two_of_field (ih : BaseTwoBelow (finrank F V)) (hp : 5 ≤ ringChar F)
    (hG : Group.IsSolvable G) (hirr : IsIrreducibleLin G) (T : Subalgebra F (Module.End F V))
    (hT : IsField T) (hTF : ∃ t ∈ T, ∀ c : F, t ≠ c • 1)
    (hGT : ∀ g ∈ G, ∀ t ∈ T, conjEnd g t ∈ T) : ∃ v : Fin 2 → V, IsBaseLin G v := by
  classical
  let _ : Field T := hT.toField
  have : IsScalarTower F T V := ⟨fun c t v => rfl⟩
  have : FiniteDimensional T V := Module.Finite.of_restrictScalars_finite F T V
  have : Finite T := Module.finite_of_finite F
  have : Nontrivial V := hirr.1
  -- `[T : 𝔽] ≥ 2`, so `dim_T V < dim_𝔽 V`
  have hFT : 2 ≤ finrank F T := by
    by_contra hlt
    push Not at hlt
    have h1 : finrank F T = 1 := by
      have := Module.finrank_pos (R := F) (M := T)
      omega
    obtain ⟨t, ht, htF⟩ := hTF
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (1 : T) one_ne_zero).mp h1 ⟨t, ht⟩
    exact htF c (by
      have := congrArg Subtype.val hc
      rw [Subalgebra.coe_smul, Subalgebra.coe_one] at this
      exact this.symm)
  have hlt : finrank T V < finrank F V := by
    rw [← Module.finrank_mul_finrank F T V]
    have := Module.finrank_pos (R := T) (M := V)
    nlinarith
  -- `char T = char 𝔽`
  have hpT : 5 ≤ ringChar T := by
    have : CharP F (ringChar F) := ringChar.charP F
    have : CharP T (ringChar F) :=
      charP_of_injective_algebraMap (algebraMap F T).injective (ringChar F)
    rwa [ringChar.eq T (ringChar F)]
  set HT := commutingSubgroupT G T
  have hHs : Group.IsSolvable HT := isSolvable_commutingSubgroupT hG
  obtain ⟨b, hb⟩ := ih T hpT V hlt HT hHs
    (isCompletelyReducibleLin_commutingSubgroupT hirr T hT hGT)
  obtain ⟨u₁, u₂, hsb⟩ := exists_isSpecialBase_of_isSolvable hpT hHs hb
  obtain ⟨γ, -, hγ⟩ := exists_isBaseLin_of_semilinear (u₁ := u₁) (u₂ := u₂) T hT hGT hsb.2.1
    (fun h hh hhT h1 h2 => by
      have := hsb.1 (commutingHom ⟨h, hh, hhT⟩) ⟨_, rfl⟩ fun i => by
        fin_cases i
        · exact h1
        · exact h2
      exact LinearEquiv.ext fun v => LinearEquiv.congr_fun this v)
    (fun h hh hhT h1 δ hδ h2 => by
      obtain ⟨c, hc⟩ := hsb.2.2 (commutingHom ⟨h, hh, hhT⟩) ⟨_, rfl⟩ ⟨1, by
          rw [one_smul]
          exact h1⟩ (by
          change h u₂ ∈ _
          rw [h2]
          exact Submodule.add_mem _ (Submodule.subset_span (by simp))
            (Submodule.smul_mem _ (⟨δ, hδ⟩ : T) (Submodule.subset_span (by simp))))
      exact ⟨c, c.2, hc⟩)
  exact ⟨_, hγ⟩

end FieldStep

end ShortestVectorLIP.HM16
