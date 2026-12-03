import ShortestVectorLIP.Groups.HM16.LargeP.FieldReduction

/-!
# Clifford theory for a normal subgroup of a primitive group (M5, WS5)

For `N ◁ G ≤ GL_𝔽(V)` (`N` normalized by `G`), this file proves the facts of [HM16, §§6–7] about
`V` as an `𝔽 N`-module, in the language of invariant subspaces of `Defs.lean`:

* `isCompletelyReducibleLin_of_normal` (Clifford): if `G` is irreducible, `N` is completely
  reducible;
* `IsNIso N U W`: `U ≅ W` as `𝔽 N`-modules (realized by an `N`-equivariant endomorphism of `V`
  that maps `U` bijectively onto `W`); an equivalence relation (`IsNIso.symm` uses complete
  reducibility); Schur's lemma `isNIso_of_equivariant`; `exists_isNIso_of_le_sSup` (an
  irreducible subspace of a sum of irreducibles is isomorphic to one of them);
* `isNIso_of_isPrimitiveLin` (homogeneity, [HM16, §6]: "`V` is a homogeneous `𝔽_q N`-module"):
  if `G` is primitive, all irreducible `N`-subspaces are isomorphic; otherwise the isotypic
  components form a system of imprimitivity;
* `commutant N` (`End_{𝔽N}(V)`) and `commutantCentre N` (its centre `T`); for primitive `G` the
  centre is a field (`isField_commutantCentre`, review §A.5: "by primitivity `T` is a field") and
  is normalized by `G` (`conjEnd_mem_commutantCentre`).
-/

namespace ShortestVectorLIP.HM16

open Module

section Equivariant

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {N : Subgroup (V ≃ₗ[F] V)}

/-- `f` commutes with every element of `N`. -/
def IsEquivariantEnd (N : Subgroup (V ≃ₗ[F] V)) (f : Module.End F V) : Prop :=
  ∀ x ∈ N, ∀ v, f (x v) = x (f v)

theorem IsEquivariantEnd.mul {f g : Module.End F V} (hf : IsEquivariantEnd N f)
    (hg : IsEquivariantEnd N g) : IsEquivariantEnd N (f * g) := fun x hx v => by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hg x hx, hf x hx]

/-- The projection onto an invariant subspace along an invariant complement is equivariant. -/
theorem isEquivariantEnd_projection {U U' : Submodule F V} (hU : IsInvariantLin N U)
    (hU' : IsInvariantLin N U') (h : IsCompl U U') :
    IsEquivariantEnd N (U.projection U' h) := by
  intro x hx v
  have hv := Submodule.projection_add_projection_eq_self h v
  conv_lhs => rw [← hv]
  rw [map_add, map_add, Submodule.projection_apply_of_mem_left h
    (hU x hx _ (Submodule.projection_apply_mem h v)),
    (Submodule.projection_apply_eq_zero_iff h).mpr
      (hU' x hx _ (Submodule.projection_apply_mem h.symm v)), add_zero]

/-- `U ≅ W` as `𝔽 N`-modules, realized by an equivariant endomorphism of `V` mapping `U`
bijectively onto `W`. -/
def IsNIso (N : Subgroup (V ≃ₗ[F] V)) (U W : Submodule F V) : Prop :=
  ∃ f : Module.End F V, IsEquivariantEnd N f ∧ U.map f = W ∧ ∀ u ∈ U, f u = 0 → u = 0

theorem IsNIso.refl (U : Submodule F V) : IsNIso N U U :=
  ⟨1, fun _ _ _ => rfl, Submodule.map_id U, fun _ _ h => h⟩

theorem IsNIso.trans {U W X : Submodule F V} (h₁ : IsNIso N U W) (h₂ : IsNIso N W X) :
    IsNIso N U X := by
  obtain ⟨f, hf, hfU, hfi⟩ := h₁
  obtain ⟨g, hg, hgW, hgi⟩ := h₂
  refine ⟨g * f, hg.mul hf, ?_, fun u hu h0 => hfi u hu (hgi _ ?_ h0)⟩
  · rw [Module.End.mul_eq_comp, Submodule.map_comp, hfU, hgW]
  · rw [← hfU]
    exact Submodule.mem_map_of_mem hu

/-- An equivariant map with image in an invariant subspace and nonzero on an irreducible one. -/
theorem IsEquivariantEnd.isInvariantLin_ker {f : Module.End F V} (hf : IsEquivariantEnd N f) :
    IsInvariantLin N (LinearMap.ker f) := fun x hx v hv => by
  rw [LinearMap.mem_ker] at hv ⊢
  rw [hf x hx, hv, map_zero]

theorem IsEquivariantEnd.isInvariantLin_map {f : Module.End F V} (hf : IsEquivariantEnd N f)
    {U : Submodule F V} (hU : IsInvariantLin N U) : IsInvariantLin N (U.map f) := by
  rintro x hx _ ⟨u, hu, rfl⟩
  exact ⟨x u, hU x hx u hu, hf x hx u⟩

/-- **Schur's lemma**: an equivariant map from an irreducible `U` into an irreducible `W`,
nonzero on `U`, is an isomorphism `U ≅ W`. -/
theorem isNIso_of_equivariant {U W : Submodule F V} (hU : IsIrreducibleSubspace N U)
    (hW : IsIrreducibleSubspace N W) {f : Module.End F V} (hf : IsEquivariantEnd N f)
    (hfUW : ∀ u ∈ U, f u ∈ W) (hne : ∃ u ∈ U, f u ≠ 0) : IsNIso N U W := by
  obtain ⟨u₀, hu₀, hfu₀⟩ := hne
  refine ⟨f, hf, ?_, fun u hu h0 => ?_⟩
  · rcases hW.2.2 _ (hf.isInvariantLin_map hU.1) (Submodule.map_le_iff_le_comap.mpr hfUW)
      with h | h
    · exact absurd (by
        have : f u₀ ∈ U.map f := Submodule.mem_map_of_mem hu₀
        rwa [h, Submodule.mem_bot] at this) hfu₀
    · exact h
  · rcases hU.2.2 _ (hU.1.inf hf.isInvariantLin_ker) inf_le_left with h | h
    · have : u ∈ U ⊓ LinearMap.ker f := ⟨hu, h0⟩
      rwa [h, Submodule.mem_bot] at this
    · have : u₀ ∈ U ⊓ LinearMap.ker f := by rw [h]; exact hu₀
      exact absurd this.2 hfu₀

/-- **Symmetry of `≅`** (via a projection onto the target along an invariant complement). -/
theorem IsNIso.symm (hcr : IsCompletelyReducibleLin N) {U W : Submodule F V}
    (hU : IsInvariantLin N U) (hW : IsInvariantLin N W) (h : IsNIso N U W) : IsNIso N W U := by
  obtain ⟨f, hf, hfU, hfi⟩ := h
  obtain ⟨W', hW', hc⟩ := hcr W hW
  have hmaps : ∀ u ∈ U, f u ∈ W := fun u hu => hfU ▸ Submodule.mem_map_of_mem hu
  let fr : U →ₗ[F] W := f.restrict hmaps
  have hbij : Function.Bijective fr := by
    refine ⟨fun a b hab => Subtype.ext ?_, fun w => ?_⟩
    · have h1 : f ((a : V) - b) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hab)
      exact sub_eq_zero.mp (hfi _ (U.sub_mem a.2 b.2) h1)
    · obtain ⟨u, hu, hfu⟩ := (hfU ▸ w.2 : (w : V) ∈ U.map f)
      exact ⟨⟨u, hu⟩, Subtype.ext hfu⟩
  let φ : U ≃ₗ[F] W := LinearEquiv.ofBijective fr hbij
  have hφ : ∀ u : U, ((φ u : W) : V) = f u := fun _ => rfl
  let g : Module.End F V := U.subtype ∘ₗ (φ.symm : W →ₗ[F] U) ∘ₗ W.projectionOnto W' hc
  have hg_apply : ∀ v, f (g v) = W.projection W' hc v := by
    intro v
    change f ((φ.symm (W.projectionOnto W' hc v) : U) : V) = _
    rw [← hφ, LinearEquiv.apply_symm_apply]
    rfl
  have hgU : ∀ v, g v ∈ U := fun v => (φ.symm _).2
  have hfinj : ∀ a ∈ U, ∀ b ∈ U, f a = f b → a = b := fun a ha b hb hab =>
    sub_eq_zero.mp (hfi _ (U.sub_mem ha hb) (by rw [map_sub, hab, sub_self]))
  have hpe := isEquivariantEnd_projection hW hW' hc
  refine ⟨g, fun x hx v => ?_, ?_, fun w hw h0 => ?_⟩
  · refine hfinj _ (hgU _) _ (hU x hx _ (hgU v)) ?_
    rw [hg_apply, hf x hx, hg_apply, hpe x hx]
  · refine le_antisymm ?_ fun u hu => ⟨f u, hmaps u hu, ?_⟩
    · rintro _ ⟨w, -, rfl⟩
      exact hgU w
    · refine hfinj _ (hgU _) _ hu ?_
      rw [hg_apply, Submodule.projection_apply_of_mem_left hc (hmaps u hu)]
  · have := hg_apply w
    rw [h0, map_zero, Submodule.projection_apply_of_mem_left hc hw] at this
    exact this.symm

/-- **An irreducible subspace of a sum of irreducibles is isomorphic to one of them.** -/
theorem exists_isNIso_of_le_sSup (hcr : IsCompletelyReducibleLin N) {Y : Submodule F V}
    (hY : IsIrreducibleSubspace N Y) {S : Set (Submodule F V)}
    (hS : ∀ W ∈ S, IsIrreducibleSubspace N W) (hle : Y ≤ sSup S) : ∃ W ∈ S, IsNIso N W Y := by
  obtain ⟨Y', hY', hc⟩ := hcr Y hY.1
  set p := Y.projection Y' hc
  have hp := isEquivariantEnd_projection hY.1 hY' hc
  by_contra hall
  push Not at hall
  have hzero : ∀ W ∈ S, W ≤ LinearMap.ker p := by
    intro W hW w hw
    by_contra hne
    exact hall W hW (isNIso_of_equivariant (hS W hW) hY hp
      (fun u _ => Submodule.projection_apply_mem hc u) ⟨w, hw, hne⟩)
  apply hY.2.1
  refine eq_bot_iff.mpr fun y hy => ?_
  have h0 : p y = 0 := (sSup_le hzero) (hle hy)
  rw [Submodule.projection_apply_of_mem_left hc hy] at h0
  exact (Submodule.mem_bot F).mpr h0

/-- A supremum of invariant subspaces is invariant. -/
theorem isInvariantLin_sSup {S : Set (Submodule F V)} (hS : ∀ W ∈ S, IsInvariantLin N W) :
    IsInvariantLin N (sSup S) := by
  intro x hx v hv
  rw [sSup_eq_iSup'] at hv ⊢
  refine Submodule.iSup_induction _ (motive := fun v => x v ∈ ⨆ W : S, (W : Submodule F V)) hv
    (fun W v hv => Submodule.mem_iSup_of_mem W (hS W W.2 x hx v hv)) ?_ ?_
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

end Equivariant

section NormalSubgroup

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {G N : Subgroup (V ≃ₗ[F] V)}

/-- The image of an `N`-invariant subspace under an element normalizing `N` is `N`-invariant. -/
theorem isInvariantLin_map_of_normalizes {g : V ≃ₗ[F] V} (hg : ∀ x ∈ N, g⁻¹ * x * g ∈ N)
    {W : Submodule F V} (hW : IsInvariantLin N W) :
    IsInvariantLin N (W.map (g : Module.End F V)) := by
  rintro x hx _ ⟨w, hw, rfl⟩
  refine ⟨(g⁻¹ * x * g : V ≃ₗ[F] V) w, hW _ (hg x hx) w hw, ?_⟩
  change g (g.symm (x (g w))) = x (g w)
  rw [LinearEquiv.apply_symm_apply]

theorem map_map_inv (g : V ≃ₗ[F] V) (W : Submodule F V) :
    (W.map (g : Module.End F V)).map ((g⁻¹ : V ≃ₗ[F] V) : Module.End F V) = W := by
  rw [← Submodule.map_comp]
  convert Submodule.map_id W
  refine LinearMap.ext fun v => ?_
  change g.symm (g v) = v
  rw [LinearEquiv.symm_apply_apply]

/-- The image of an irreducible `N`-subspace under an element normalizing `N` is irreducible. -/
theorem IsIrreducibleSubspace.map_of_conj_mem {g : V ≃ₗ[F] V}
    (hg : ∀ x ∈ N, g⁻¹ * x * g ∈ N) (hg' : ∀ x ∈ N, g * x * g⁻¹ ∈ N) {W : Submodule F V}
    (hW : IsIrreducibleSubspace N W) : IsIrreducibleSubspace N (W.map (g : Module.End F V)) := by
  refine ⟨isInvariantLin_map_of_normalizes hg hW.1, fun h0 => hW.2.1 ?_, fun U hU hUle => ?_⟩
  · rw [← map_map_inv g W, h0, Submodule.map_bot]
  · have hg'' : ∀ x ∈ N, g⁻¹⁻¹ * x * g⁻¹ ∈ N := by
      intro x hx
      rw [inv_inv]
      exact hg' x hx
    have hU' := isInvariantLin_map_of_normalizes hg'' hU
    have hle : U.map ((g⁻¹ : V ≃ₗ[F] V) : Module.End F V) ≤ W := by
      rw [← map_map_inv g W]
      exact Submodule.map_mono hUle
    rcases hW.2.2 _ hU' hle with h | h
    · left
      rw [← map_map_inv g⁻¹ U, inv_inv, h, Submodule.map_bot]
    · right
      rw [← map_map_inv g⁻¹ U, inv_inv, h]

/-- An isomorphism `U ≅ W` is transported by an element normalizing `N`. -/
theorem IsNIso.map_of_normalizes {g : V ≃ₗ[F] V} (hg : ∀ x ∈ N, g⁻¹ * x * g ∈ N)
    {U W : Submodule F V} (h : IsNIso N U W) :
    IsNIso N (U.map (g : Module.End F V)) (W.map (g : Module.End F V)) := by
  obtain ⟨f, hf, hfU, hfi⟩ := h
  have hfg : ∀ u, conjEnd g f (g u) = g (f u) := fun u => conjEnd_apply_apply g f u
  refine ⟨conjEnd g f, fun x hx v => ?_, ?_, ?_⟩
  · have hf' := hf _ (hg x hx) (g.symm v)
    change f (g.symm (x (g (g.symm v)))) = g.symm (x (g (f (g.symm v)))) at hf'
    rw [LinearEquiv.apply_symm_apply] at hf'
    rw [conjEnd_apply, conjEnd_apply, hf', LinearEquiv.apply_symm_apply]
  · ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨f u, hfU ▸ Submodule.mem_map_of_mem hu, (hfg u).symm⟩
    · rintro ⟨w, hw, rfl⟩
      rw [← hfU] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      exact ⟨g u, ⟨u, hu, rfl⟩, hfg u⟩
  · rintro _ ⟨u, hu, rfl⟩ h0
    change conjEnd g f (g u) = 0 at h0
    rw [hfg, g.map_eq_zero_iff] at h0
    change g u = 0
    rw [hfi u hu h0, map_zero]

/-- **Clifford's theorem** (complete reducibility): a subgroup normalized by an irreducible group
is completely reducible. -/
theorem isCompletelyReducibleLin_of_normal [FiniteDimensional F V] (hirr : IsIrreducibleLin G)
    (hnorm : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) : IsCompletelyReducibleLin N := by
  have : Nontrivial V := hirr.1
  have hg : ∀ g ∈ G, ∀ x ∈ N, g⁻¹ * x * g ∈ N := fun g hg x hx => by
    have := hnorm g⁻¹ (G.inv_mem hg) x hx
    rwa [inv_inv] at this
  obtain ⟨W, hW, -⟩ := exists_isIrreducibleSubspace_le (G := N) (isInvariantLin_top N)
    (top_ne_bot (α := Submodule F V))
  set S : Set (Submodule F V) := {X | ∃ g ∈ G, X = W.map (g : Module.End F V)}
  refine isCompletelyReducibleLin_of_sSup_eq_top S ?_ ?_
  · rintro _ ⟨g, hgG, rfl⟩
    exact hW.map_of_conj_mem (hg g hgG) (hnorm g hgG)
  · have hXinv : IsInvariantLin G (sSup S) := by
      intro g hgG v hv
      have hv' := hv
      rw [sSup_eq_iSup'] at hv'
      refine Submodule.iSup_induction _ (motive := fun v => g v ∈ sSup S) hv' ?_ ?_ ?_
      · rintro ⟨_, g', hg', rfl⟩ v ⟨w, hw, rfl⟩
        have hle : W.map ((g * g' : V ≃ₗ[F] V) : Module.End F V) ≤ sSup S :=
          le_sSup ⟨g * g', G.mul_mem hgG hg', rfl⟩
        exact hle ⟨w, hw, rfl⟩
      · rw [map_zero]
        exact Submodule.zero_mem _
      · intro a b ha hb
        rw [map_add]
        exact Submodule.add_mem _ ha hb
    refine (hirr.2 _ hXinv).resolve_left fun h0 => hW.2.1 ?_
    have hle : W.map ((1 : V ≃ₗ[F] V) : Module.End F V) ≤ sSup S := le_sSup ⟨1, G.one_mem, rfl⟩
    rw [h0, le_bot_iff] at hle
    rw [← hle]
    exact (Submodule.map_id W).symm

end NormalSubgroup

section Homogeneous

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {G N : Subgroup (V ≃ₗ[F] V)}

theorem finite_submodule : Finite (Submodule F V) := by
  have : Finite V := Module.finite_of_finite F
  exact Finite.of_injective (fun p : Submodule F V => (p : Set V)) SetLike.coe_injective

/-- **Homogeneity** ([HM16, §6]): if `G` is primitive and normalizes `N`, any two irreducible
`N`-subspaces are isomorphic. Otherwise the isotypic components form a system of
imprimitivity. -/
theorem isNIso_of_isPrimitiveLin (hprim : IsPrimitiveLin G)
    (hnorm : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) {U U' : Submodule F V}
    (hU : IsIrreducibleSubspace N U) (hU' : IsIrreducibleSubspace N U') : IsNIso N U U' := by
  classical
  have hcr := isCompletelyReducibleLin_of_normal hprim.1 hnorm
  have hg : ∀ g ∈ G, ∀ x ∈ N, g⁻¹ * x * g ∈ N := fun g hg x hx => by
    have := hnorm g⁻¹ (G.inv_mem hg) x hx
    rwa [inv_inv] at this
  have hsymm : ∀ {A B : Submodule F V}, IsIrreducibleSubspace N A → IsIrreducibleSubspace N B →
      IsNIso N A B → IsNIso N B A := fun hA hB h => h.symm hcr hA.1 hB.1
  let cls : Submodule F V → Set (Submodule F V) :=
    fun A => {W | IsIrreducibleSubspace N W ∧ IsNIso N A W}
  let iso : Submodule F V → Submodule F V := fun A => sSup (cls A)
  have hiso_inv : ∀ A, IsInvariantLin N (iso A) := fun A =>
    isInvariantLin_sSup fun W hW =>
      (show IsIrreducibleSubspace N W ∧ IsNIso N A W from hW).1.1
  have hle_iso : ∀ A, IsIrreducibleSubspace N A → A ≤ iso A := fun A hA =>
    le_sSup ⟨hA, IsNIso.refl A⟩
  have hiso_eq : ∀ A B, IsIrreducibleSubspace N A → IsIrreducibleSubspace N B → IsNIso N A B →
      iso A = iso B := by
    intro A B hA hB hAB
    have : cls A = cls B := Set.ext fun W =>
      ⟨fun ⟨hW, h⟩ => ⟨hW, (hsymm hA hB hAB).trans h⟩, fun ⟨hW, h⟩ => ⟨hW, hAB.trans h⟩⟩
    change sSup (cls A) = sSup (cls B)
    rw [this]
  have hmem_iso : ∀ A Y, IsIrreducibleSubspace N Y → Y ≤ iso A → IsNIso N A Y := by
    intro A Y hY hle
    obtain ⟨W, ⟨-, hAW⟩, hWY⟩ := exists_isNIso_of_le_sSup (S := cls A) hcr hY
      (fun W hW => (show IsIrreducibleSubspace N W ∧ _ from hW).1) hle
    exact hAW.trans hWY
  by_contra hnot
  -- `G` permutes the isotypic components
  have hle_map : ∀ g ∈ G, ∀ A, (iso A).map (g : Module.End F V) ≤
      iso (A.map (g : Module.End F V)) := by
    intro g hgG A
    refine Submodule.map_le_iff_le_comap.mpr (sSup_le fun W hW => ?_)
    refine Submodule.map_le_iff_le_comap.mp (le_sSup ?_)
    exact ⟨hW.1.map_of_conj_mem (hg g hgG) (hnorm g hgG), hW.2.map_of_normalizes (hg g hgG)⟩
  have hmap : ∀ g ∈ G, ∀ A, (iso A).map (g : Module.End F V) =
      iso (A.map (g : Module.End F V)) := by
    intro g hgG A
    refine le_antisymm (hle_map g hgG A) ?_
    have h1 := hle_map g⁻¹ (G.inv_mem hgG) (A.map (g : Module.End F V))
    rw [map_map_inv] at h1
    have h3 := map_map_inv g⁻¹ (iso (A.map (g : Module.End F V)))
    rw [inv_inv] at h3
    calc iso (A.map (g : Module.End F V))
        = ((iso (A.map (g : Module.End F V))).map
            ((g⁻¹ : V ≃ₗ[F] V) : Module.End F V)).map (g : Module.End F V) := h3.symm
      _ ≤ (iso A).map (g : Module.End F V) := Submodule.map_mono h1
  -- the set of isotypic components and its enumeration
  let I : Set (Submodule F V) := {X | ∃ A, IsIrreducibleSubspace N A ∧ X = iso A}
  have : Finite (Submodule F V) := finite_submodule
  have : Finite I := Set.toFinite I |>.to_subtype
  let e := Finite.equivFin I
  let W : Fin (Nat.card I) → Submodule F V := fun i => (e.symm i : Submodule F V)
  have hWmem : ∀ i, ∃ A, IsIrreducibleSubspace N A ∧ W i = iso A := fun i => (e.symm i).2
  choose A hA hWA using hWmem
  have hWinj : ∀ i j, W i = W j → i = j := fun i j h =>
    e.symm.injective (Subtype.ext h)
  have hsys : IsImprimitivitySystem G W := by
    refine ⟨?_, fun i => ?_, ?_, ?_, fun g hgG i => ?_⟩
    · have hne : iso U ≠ iso U' := fun h =>
        hnot (hmem_iso U U' hU' (h ▸ hle_iso U' hU'))
      have : Nontrivial I := ⟨⟨⟨iso U, U, hU, rfl⟩, ⟨iso U', U', hU', rfl⟩,
        fun h => hne (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card_iff_nontrivial.mpr this
    · intro h0
      apply (hA i).2.1
      exact le_bot_iff.mp (h0 ▸ (hWA i) ▸ hle_iso (A i) (hA i))
    · rw [iSupIndep_def]
      intro i
      set S' : Set (Submodule F V) := {Y | IsIrreducibleSubspace N Y ∧ ¬ IsNIso N (A i) Y}
      have hle : (⨆ (j) (_ : j ≠ i), W j) ≤ sSup S' := by
        refine iSup₂_le fun j hj => ?_
        rw [hWA j]
        refine sSup_le fun Y ⟨hY, hAY⟩ => le_sSup ⟨hY, fun hiY => hj (hWinj j i ?_)⟩
        rw [hWA i, hWA j]
        exact (hiso_eq _ _ (hA i) (hA j) (hiY.trans (hsymm (hA j) hY hAY))).symm
      refine Disjoint.mono_right hle (disjoint_iff.mpr ?_)
      by_contra hX
      obtain ⟨Y, hY, hYle⟩ := exists_isIrreducibleSubspace_le
        ((hWA i ▸ hiso_inv (A i)).inf (isInvariantLin_sSup fun Y hY =>
          (show IsIrreducibleSubspace N Y ∧ _ from hY).1.1)) hX
      have h1 : IsNIso N (A i) Y := hmem_iso (A i) Y hY ((hWA i) ▸ (hYle.trans inf_le_left))
      obtain ⟨Y', ⟨hY', hnY'⟩, hY'Y⟩ :=
        exists_isNIso_of_le_sSup (S := S') hcr hY
          (fun W hW => (show IsIrreducibleSubspace N W ∧ _ from hW).1) (hYle.trans inf_le_right)
      exact hnY' (h1.trans (hsymm hY' hY hY'Y))
    · obtain ⟨k, D, hD, -, hsup⟩ := hcr.exists_decomposition
      refine eq_top_iff.mpr (hsup ▸ iSup_le fun j => ?_)
      have hmemI : iso (D j) ∈ I := ⟨D j, hD j, rfl⟩
      refine (hle_iso (D j) (hD j)).trans (le_iSup_of_le (e ⟨_, hmemI⟩) ?_)
      change iso (D j) ≤ (e.symm (e ⟨_, hmemI⟩) : Submodule F V)
      rw [Equiv.symm_apply_apply]
    · have hmemI : iso ((A i).map (g : Module.End F V)) ∈ I :=
        ⟨_, (hA i).map_of_conj_mem (hg g hgG) (hnorm g hgG), rfl⟩
      refine ⟨e ⟨_, hmemI⟩, ?_⟩
      change (W i).map _ = (e.symm (e ⟨_, hmemI⟩) : Submodule F V)
      rw [Equiv.symm_apply_apply, hWA i]
      exact hmap g hgG (A i)
  exact hprim.2 _ W hsys

/-- **A subspace invariant under `N` and under `End_{𝔽N}(V)` is `0` or `V`** (`G` primitive). -/
theorem eq_bot_or_eq_top_of_isEquivariantEnd (hprim : IsPrimitiveLin G)
    (hnorm : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) {K : Submodule F V} (hK : IsInvariantLin N K)
    (hKC : ∀ f, IsEquivariantEnd N f → ∀ v ∈ K, f v ∈ K) : K = ⊥ ∨ K = ⊤ := by
  by_cases h0 : K = ⊥
  · exact Or.inl h0
  right
  have hcr := isCompletelyReducibleLin_of_normal hprim.1 hnorm
  obtain ⟨Y, hY, hYK⟩ := exists_isIrreducibleSubspace_le hK h0
  obtain ⟨k, D, hD, -, hsup⟩ := hcr.exists_decomposition
  refine eq_top_iff.mpr (hsup ▸ iSup_le fun j => ?_)
  obtain ⟨f, hf, hfY, -⟩ := isNIso_of_isPrimitiveLin hprim hnorm hY (hD j)
  rw [← hfY]
  rintro _ ⟨y, hy, rfl⟩
  exact hKC f hf y (hYK hy)

end Homogeneous

section Commutant

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {N : Subgroup (V ≃ₗ[F] V)}

variable (N) in
/-- The commutant `End_{𝔽N}(V)`. -/
def commutant : Subalgebra F (Module.End F V) where
  carrier := {f | IsEquivariantEnd N f}
  mul_mem' := fun hf hg => IsEquivariantEnd.mul hf hg
  add_mem' := fun {f g} hf hg x hx v => by
    simp only [LinearMap.add_apply, map_add, hf x hx, hg x hx]
  algebraMap_mem' := fun c x hx v => by
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      map_smul]

variable (N) in
/-- The centre `T` of the commutant. -/
def commutantCentre : Subalgebra F (Module.End F V) where
  carrier := {t | IsEquivariantEnd N t ∧ ∀ f, IsEquivariantEnd N f → t * f = f * t}
  mul_mem' := fun {s t} hs ht => ⟨hs.1.mul ht.1, fun f hf => by
    rw [mul_assoc, ht.2 f hf, ← mul_assoc, hs.2 f hf, mul_assoc]⟩
  add_mem' := fun {s t} hs ht => ⟨fun x hx v => by
    simp only [LinearMap.add_apply, map_add, hs.1 x hx, ht.1 x hx], fun f hf => by
    rw [add_mul, mul_add, hs.2 f hf, ht.2 f hf]⟩
  algebraMap_mem' := fun c => ⟨fun x hx v => by
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      map_smul], fun f _ => by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]⟩

theorem mem_commutant {f : Module.End F V} : f ∈ commutant N ↔ IsEquivariantEnd N f :=
  Iff.rfl

theorem mem_commutantCentre {t : Module.End F V} :
    t ∈ commutantCentre N ↔ IsEquivariantEnd N t ∧ ∀ f, IsEquivariantEnd N f → t * f = f * t :=
  Iff.rfl

/-- **The centre of the commutant is a field** when `G` is primitive and normalizes `N` (review
§A.5). -/
theorem isField_commutantCentre [Finite F] [FiniteDimensional F V] {G : Subgroup (V ≃ₗ[F] V)}
    (hprim : IsPrimitiveLin G) (hnorm : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) :
    IsField (commutantCentre N) := by
  have : Nontrivial V := hprim.1.1
  refine ⟨⟨0, 1, fun h => ?_⟩, fun s t => Subtype.ext (t.2.2 s s.2.1).symm, fun {t} ht => ?_⟩
  · have h1 : ((0 : commutantCentre N) : Module.End F V) = 1 := congrArg Subtype.val h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have := LinearMap.congr_fun h1 v
    simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply, one_apply_eq_self] at this
    exact hv this.symm
  -- `ker t` is invariant under `N` and the commutant
  have hker : LinearMap.ker (t : Module.End F V) = ⊥ := by
    rcases eq_bot_or_eq_top_of_isEquivariantEnd hprim hnorm t.2.1.isInvariantLin_ker
      (fun f hf v hv => by
        rw [LinearMap.mem_ker] at hv ⊢
        have := LinearMap.congr_fun (t.2.2 f hf) v
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hv, map_zero] at this
        exact this) with h | h
    · exact h
    · exfalso
      apply ht
      refine Subtype.ext (LinearMap.ext fun v => ?_)
      have : v ∈ LinearMap.ker (t : Module.End F V) := h ▸ Submodule.mem_top
      exact this
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_ker_eq_bot _).mpr hker
  set s : Module.End F V := ↑u⁻¹
  have hts : (t : Module.End F V) * s = 1 := by rw [← hu]; exact u.mul_inv
  have hst : s * (t : Module.End F V) = 1 := by rw [← hu]; exact u.inv_mul
  have htinj : ∀ a b, (t : Module.End F V) a = (t : Module.End F V) b → a = b := fun a b h => by
    have := congrArg s h
    rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp, hst, one_apply_eq_self,
      one_apply_eq_self] at this
  have hts' : ∀ v, (t : Module.End F V) (s v) = v := fun v => by
    rw [← mul_apply_eq_comp, hts, one_apply_eq_self]
  have hsN : IsEquivariantEnd N s := fun x hx v => htinj _ _ (by
    rw [hts', t.2.1 x hx, hts'])
  refine ⟨⟨s, hsN, fun f hf => LinearMap.ext fun v => htinj _ _ ?_⟩, Subtype.ext hts⟩
  have e := LinearMap.congr_fun (t.2.2 f hf) (s v)
  simp only [mul_apply_eq_comp] at e ⊢
  rw [hts', e, hts']

/-- Conjugation by an element normalizing `N` preserves the commutant. -/
theorem conjEnd_mem_commutant {g : V ≃ₗ[F] V} (hg : ∀ x ∈ N, g⁻¹ * x * g ∈ N)
    {f : Module.End F V} (hf : IsEquivariantEnd N f) : IsEquivariantEnd N (conjEnd g f) := by
  intro x hx v
  have h1 := hf _ (hg x hx) (g.symm v)
  change f (g.symm (x (g (g.symm v)))) = g.symm (x (g (f (g.symm v)))) at h1
  rw [LinearEquiv.apply_symm_apply] at h1
  rw [conjEnd_apply, conjEnd_apply, h1, LinearEquiv.apply_symm_apply]

/-- **`G` normalizes the centre of the commutant** of a subgroup it normalizes. -/
theorem conjEnd_mem_commutantCentre {g : V ≃ₗ[F] V} (hg : ∀ x ∈ N, g⁻¹ * x * g ∈ N)
    (hg' : ∀ x ∈ N, g * x * g⁻¹ ∈ N) {t : Module.End F V} (ht : t ∈ commutantCentre N) :
    conjEnd g t ∈ commutantCentre N := by
  refine ⟨conjEnd_mem_commutant hg ht.1, fun f hf => LinearMap.ext fun w => ?_⟩
  have hg'' : ∀ x ∈ N, g⁻¹⁻¹ * x * g⁻¹ ∈ N := fun x hx => by rw [inv_inv]; exact hg' x hx
  have hf' := conjEnd_mem_commutant hg'' hf
  have e := LinearMap.congr_fun (ht.2 _ hf') (g.symm w)
  simp only [mul_apply_eq_comp, conjEnd_apply] at e ⊢
  change t (g.symm (f (g.symm.symm (g.symm w)))) = g.symm (f (g.symm.symm (t (g.symm w)))) at e
  simp only [LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply] at e
  rw [e, LinearEquiv.apply_symm_apply]

end Commutant

end ShortestVectorLIP.HM16
