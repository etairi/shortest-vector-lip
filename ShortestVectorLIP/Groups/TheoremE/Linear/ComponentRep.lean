import ShortestVectorLIP.Groups.TheoremE.Defs
import ShortestVectorLIP.Groups.TheoremE.Linear.Basic
import ShortestVectorLIP.Groups.TheoremE.Linear.ComponentTensor
import ShortestVectorLIP.Groups.Fitting.Components

/-!
# Theorem E, components case: the constituents of the components

The representation theory of the case "primitive, `F(G) = Z(G) < G`" of Theorem E
(`docs/notes/M10-study.md`, §5.2). Let `G ≤ GL(V)` be finite and primitive over an algebraically
closed field of characteristic zero, and let `L₁, …, L_t` be a component family of `M ◁ G`
(`Groups/Fitting/Components.lean`), so `E = ⁅M, M⁆ = L₁ ⋯ L_t`, a central product. The components
are subnormal, not normal, so Clifford's homogeneity does not apply to them directly; it is
derived from the homogeneity of `V|_E` (`isNIso_of_isPrimitiveLin_anyField`, helper te-lin-a,
`Groups/TheoremE/Linear/Basic.lean`).

## Linear groups (any field)

* `isIrreducibleSubspace_map_of_equivariant`, `finrank_eq_of_isNIso`.
* `isNIso_of_le_sup_centralizer`: **homogeneity passes to a commuting factor.** If `N ≤ E`,
  `E ≤ N ⊔ C(N)`, `N` is completely reducible and any two irreducible `E`-subspaces are
  `E`-isomorphic, then any two irreducible `N`-subspaces are `N`-isomorphic. (The isotypic
  components of `V|_N` are invariant under `N` and its centralizer, hence under `E`; each contains
  an irreducible `E`-subspace, and these are `E`-isomorphic.)
* `eq_one_of_isNIso` (an element of a completely reducible homogeneous `N` acting trivially on one
  irreducible `N`-subspace is `1`) and `exists_conj_restrictHom` (if `k` normalizes a homogeneous
  `N`, then `x ↦ k x k⁻¹` is realized on an irreducible `N`-subspace `W` by conjugation with an
  automorphism of `W`: `W^k ≅ W`).

## The components (§5.2)

For `G` finite primitive, `F` algebraically closed of characteristic zero:
* `exists_constituent_component`: each component `Lᵢ` has a faithful irreducible representation
  `ρᵢ` on an irreducible `Lᵢ`-subspace `Wᵢ ≤ V`, of dimension `dᵢ ≥ 2`, every irreducible
  `Lᵢ`-subspace of `V` has dimension `dᵢ`, and the automorphism of `Lᵢ` induced by any element of
  `N_G(Lᵢ)` lies in the stabilizer `repStabilizer ρᵢ` (this is where (CF) applies);
* `exists_constituent_normal`: a normal subgroup `N` of `G` (in the application `C_G(E)`) has a
  faithful representation on an irreducible `N`-subspace `Y`, and every irreducible
  `N`-subspace has dimension `dim Y`;
* `mul_prod_finrank_le`: `dim Y · ∏ dᵢ ≤ dim V` for `N = C_G(E)`
  (`mul_prod_le_finrank_of_commute`, `Groups/TheoremE/Linear/ComponentTensor.lean`).
-/

namespace ShortestVectorLIP.TheoremE.ComponentCase

open Module HM16 Subgroup

section Linear

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The image of an irreducible `N`-subspace under an `N`-equivariant map that is injective on it
is irreducible. -/
theorem isIrreducibleSubspace_map_of_equivariant {N : Subgroup (V ≃ₗ[F] V)} {T : Submodule F V}
    (hT : IsIrreducibleSubspace N T) {f : Module.End F V} (hf : IsEquivariantEnd N f)
    (hfi : ∀ u ∈ T, f u = 0 → u = 0) : IsIrreducibleSubspace N (T.map f) := by
  refine ⟨hf.isInvariantLin_map hT.1, fun h0 => hT.2.1 ?_, fun Y hY hYT => ?_⟩
  · rw [eq_bot_iff]
    intro u hu
    have : f u ∈ T.map f := Submodule.mem_map_of_mem hu
    rw [h0, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    exact hfi u hu this
  · have hY' : IsInvariantLin N (T ⊓ Y.comap f) := by
      refine hT.1.inf fun x hx v hv => ?_
      rw [Submodule.mem_comap] at hv ⊢
      rw [hf x hx]
      exact hY x hx _ hv
    rcases hT.2.2 _ hY' inf_le_left with h0 | h1
    · refine Or.inl (eq_bot_iff.2 fun y hy => ?_)
      obtain ⟨u, hu, rfl⟩ := hYT hy
      have : u ∈ T ⊓ Y.comap f := ⟨hu, hy⟩
      rw [h0, Submodule.mem_bot] at this
      rw [this, map_zero]
      exact Submodule.zero_mem _
    · refine Or.inr (le_antisymm hYT ?_)
      rintro _ ⟨u, hu, rfl⟩
      have : u ∈ T ⊓ Y.comap f := by
        rw [h1]
        exact hu
      exact this.2

/-- `N`-isomorphic subspaces have the same dimension. -/
theorem finrank_eq_of_isNIso [FiniteDimensional F V] {N : Subgroup (V ≃ₗ[F] V)}
    {U W : Submodule F V} (h : IsNIso N U W) : finrank F U = finrank F W := by
  obtain ⟨f, -, hfU, hfi⟩ := h
  have hinj : Function.Injective (f ∘ₗ U.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    rw [Submodule.mem_bot]
    exact Subtype.ext (hfi u u.2 hu)
  rw [← hfU, ← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp,
    Submodule.range_subtype]

variable [FiniteDimensional F V]

/-- **Homogeneity passes to a commuting factor.** Let `N ≤ E ≤ N ⊔ C(N)` (`C(N)` the
centralizer of `N`), with `N` completely reducible, and suppose any two irreducible
`E`-subspaces are `E`-isomorphic. Then any two irreducible `N`-subspaces are `N`-isomorphic.

The isotypic component of `S` (the sum of the irreducible `N`-subspaces isomorphic to `S`) is
invariant under `N` and under its centralizer, hence under `E`; so it contains an irreducible
`E`-subspace `W₁`, and similarly for `S'` and `W₂`. An `E`-isomorphism `W₁ → W₂` maps an
irreducible `N`-subspace `T ≤ W₁` (isomorphic to `S`) onto one in `W₂` (isomorphic to `S'`). -/
theorem isNIso_of_le_sup_centralizer {N E : Subgroup (V ≃ₗ[F] V)}
    (hcr : IsCompletelyReducibleLin N) (hNE : N ≤ E)
    (hE : E ≤ N ⊔ centralizer (N : Set (V ≃ₗ[F] V)))
    (hEhom : ∀ W W' : Submodule F V, IsIrreducibleSubspace E W → IsIrreducibleSubspace E W' →
      IsNIso E W W')
    {S S' : Submodule F V} (hS : IsIrreducibleSubspace N S) (hS' : IsIrreducibleSubspace N S') :
    IsNIso N S S' := by
  let cls : Submodule F V → Set (Submodule F V) :=
    fun A => {T | IsIrreducibleSubspace N T ∧ IsNIso N A T}
  have hcls_inv : ∀ A, IsInvariantLin E (sSup (cls A)) := by
    intro A
    have hN : IsInvariantLin N (sSup (cls A)) := isInvariantLin_sSup fun T hT => hT.1.1
    have hC : IsInvariantLin (centralizer (N : Set (V ≃ₗ[F] V))) (sSup (cls A)) := by
      intro y hy v hv
      have hcomm : ∀ x ∈ N, x * y = y * x := fun x hx => mem_centralizer_iff.1 hy x hx
      have hle : (sSup (cls A)).map ((y : V ≃ₗ[F] V) : Module.End F V) ≤ sSup (cls A) := by
        rw [Submodule.map_le_iff_le_comap]
        refine sSup_le fun T hT => ?_
        rw [← Submodule.map_le_iff_le_comap]
        refine le_sSup ⟨?_, ?_⟩
        · refine hT.1.map_of_conj_mem (fun x hx => ?_) (fun x hx => ?_)
          · rw [mul_assoc, hcomm x hx, ← mul_assoc, inv_mul_cancel, one_mul]
            exact hx
          · rw [← hcomm x hx, mul_assoc, mul_inv_cancel, mul_one]
            exact hx
        · refine hT.2.trans ⟨(y : Module.End F V),
            isEquivariantEnd_of_commute fun x hx => (hcomm x hx).symm, rfl,
            fun u _ h0 => ?_⟩
          exact (LinearEquiv.map_eq_zero_iff y).1 h0
      exact hle ⟨v, hv, rfl⟩
    rw [isInvariantLin_iff_le_submoduleStabilizer] at hN hC ⊢
    exact hE.trans (sup_le hN hC)
  have hne : ∀ A, IsIrreducibleSubspace N A → sSup (cls A) ≠ ⊥ := fun A hA h0 =>
    hA.2.1 (eq_bot_iff.2 ((le_sSup ⟨hA, IsNIso.refl A⟩ : A ≤ sSup (cls A)).trans h0.le))
  obtain ⟨W₁, hW₁, hW₁le⟩ := exists_isIrreducibleSubspace_le (hcls_inv S) (hne S hS)
  obtain ⟨W₂, hW₂, hW₂le⟩ := exists_isIrreducibleSubspace_le (hcls_inv S') (hne S' hS')
  obtain ⟨f, hf, hfW, hfi⟩ := hEhom W₁ W₂ hW₁ hW₂
  have hfN : IsEquivariantEnd N f := fun x hx => hf x (hNE hx)
  obtain ⟨T, hT, hTW⟩ := exists_isIrreducibleSubspace_le (hW₁.1.mono hNE) hW₁.2.1
  have hT' : IsIrreducibleSubspace N (T.map f) :=
    isIrreducibleSubspace_map_of_equivariant hT hfN fun u hu => hfi u (hTW hu)
  have hTT' : IsNIso N T (T.map f) := ⟨f, hfN, rfl, fun u hu => hfi u (hTW hu)⟩
  obtain ⟨T₀, hT₀, hT₀T⟩ :=
    exists_isNIso_of_le_sSup hcr hT (fun W (hW : W ∈ cls S) => hW.1) (hTW.trans hW₁le)
  have hT'W₂ : T.map f ≤ W₂ := by
    rw [← hfW]
    exact Submodule.map_mono hTW
  obtain ⟨T₁, hT₁, hT₁T'⟩ :=
    exists_isNIso_of_le_sSup hcr hT' (fun W (hW : W ∈ cls S') => hW.1) (hT'W₂.trans hW₂le)
  exact (hT₀.2.trans hT₀T).trans (hTT'.trans ((hT₁.2.trans hT₁T').symm hcr hS'.1 hT'.1))

/-- **Faithfulness on a constituent**: if `N` is completely reducible and any two irreducible
`N`-subspaces are `N`-isomorphic, an element of `N` acting trivially on one irreducible
`N`-subspace is the identity. -/
theorem eq_one_of_isNIso {N : Subgroup (V ≃ₗ[F] V)} (hcr : IsCompletelyReducibleLin N)
    (hhom : ∀ U U' : Submodule F V, IsIrreducibleSubspace N U → IsIrreducibleSubspace N U' →
      IsNIso N U U')
    {W : Submodule F V} (hW : IsIrreducibleSubspace N W) {x : V ≃ₗ[F] V} (hx : x ∈ N)
    (hxW : ∀ w ∈ W, x w = w) : x = 1 := by
  obtain ⟨k, D, hD, -, hsup⟩ := hcr.exists_decomposition
  refine LinearEquiv.ext fun v => ?_
  have hv : v ∈ ⨆ j, D j := hsup ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun v => x v = (1 : V ≃ₗ[F] V) v) hv
    (fun j d hd => ?_) (by rw [map_zero, map_zero]) fun a b ha hb => by
      rw [map_add, map_add, ha, hb]
  obtain ⟨f, hf, hfW, -⟩ := hhom W (D j) hW (hD j)
  rw [← hfW] at hd
  obtain ⟨w, hw, rfl⟩ := hd
  rw [← hf x hx w, hxW w hw]
  rfl

/-- **Conjugate constituents are isomorphic**: if any two irreducible `N`-subspaces are
`N`-isomorphic and `k` normalizes `N`, then on an irreducible `N`-subspace `W` the conjugate
action `x ↦ k x k⁻¹` is the action of `x` conjugated by an automorphism `T` of `W` (`W^k ≅ W`;
`T = k ∘ f` for an `N`-isomorphism `f : W → k⁻¹ W`). -/
theorem exists_conj_restrictHom {N : Subgroup (V ≃ₗ[F] V)}
    (hhom : ∀ U U' : Submodule F V, IsIrreducibleSubspace N U → IsIrreducibleSubspace N U' →
      IsNIso N U U')
    {W : Submodule F V} (hW : IsIrreducibleSubspace N W) {k : V ≃ₗ[F] V}
    (hk : ∀ x ∈ N, k * x * k⁻¹ ∈ N) (hk' : ∀ x ∈ N, k⁻¹ * x * k ∈ N) :
    ∃ T : W ≃ₗ[F] W, ∀ x y : N, (y : V ≃ₗ[F] V) = k * x * k⁻¹ →
      restrictHom N W hW.1 y = T * restrictHom N W hW.1 x * T⁻¹ := by
  have hW' : IsIrreducibleSubspace N (W.map ((k⁻¹ : V ≃ₗ[F] V) : Module.End F V)) :=
    hW.map_of_conj_mem (fun x hx => by rw [inv_inv]; exact hk x hx)
      (fun x hx => by rw [inv_inv]; exact hk' x hx)
  obtain ⟨f, hf, hfW, hfi⟩ := hhom W _ hW hW'
  have hmaps : ∀ w ∈ W, ((k : Module.End F V) ∘ₗ f) w ∈ W := by
    intro w hw
    have : f w ∈ W.map ((k⁻¹ : V ≃ₗ[F] V) : Module.End F V) := by
      rw [← hfW]
      exact Submodule.mem_map_of_mem hw
    obtain ⟨u, hu, hu'⟩ := this
    rw [LinearMap.comp_apply, ← hu']
    change k (k.symm u) ∈ W
    rw [LinearEquiv.apply_symm_apply]
    exact hu
  let ψ : W →ₗ[F] W := ((k : Module.End F V) ∘ₗ f).restrict hmaps
  have hψinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have h0 : k (f w) = 0 := congrArg Subtype.val hw
    rw [Submodule.mem_bot]
    exact Subtype.ext (hfi w w.2 ((LinearEquiv.map_eq_zero_iff k).1 h0))
  let T : W ≃ₗ[F] W :=
    LinearEquiv.ofBijective ψ ⟨hψinj, LinearMap.injective_iff_surjective.1 hψinj⟩
  refine ⟨T, fun x y hxy => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  refine LinearEquiv.ext fun w => Subtype.ext ?_
  change ((restrictHom N W hW.1 y (T w) : W) : V) =
    ((T (restrictHom N W hW.1 x w) : W) : V)
  rw [restrictHom_apply, hxy]
  change (k * (x : V ≃ₗ[F] V) * k⁻¹) (k (f w)) = k (f ((restrictHom N W hW.1 x w : W) : V))
  rw [restrictHom_apply, hf _ x.2]
  change k ((x : V ≃ₗ[F] V) (k.symm (k (f w)))) = k ((x : V ≃ₗ[F] V) (f w))
  rw [LinearEquiv.symm_apply_apply]

end Linear

section Components

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {G : Subgroup (V ≃ₗ[F] V)}

/-- A normal subgroup of `G`, as a linear group, is normalized by `G`. -/
theorem map_subtype_conj_mem {A : Subgroup G} (hA : A.Normal) :
    ∀ g ∈ G, ∀ x ∈ A.map G.subtype, g * x * g⁻¹ ∈ A.map G.subtype := by
  rintro g hg _ ⟨a, ha, rfl⟩
  exact ⟨⟨g, hg⟩ * a * ⟨g, hg⟩⁻¹, hA.conj_mem a ha ⟨g, hg⟩, rfl⟩

/-- `E = ⁅M, M⁆` lies in `Lᵢ ⊔ C(Lᵢ)` (as linear groups): the other components centralize
`Lᵢ`. -/
theorem map_commutator_le_sup_centralizer {Z M : Subgroup G} {t : ℕ}
    {L : Fin t → Subgroup G} (hL : IsComponentFamily Z M L) (i : Fin t) :
    (⁅M, M⁆ : Subgroup G).map G.subtype ≤
      (L i).map G.subtype ⊔ centralizer (((L i).map G.subtype : Subgroup (V ≃ₗ[F] V)) :
        Set (V ≃ₗ[F] V)) := by
  rw [← hL.iSup_eq, Subgroup.map_iSup]
  refine iSup_le fun j => ?_
  by_cases hji : j = i
  · subst hji
    exact le_sup_left
  · refine le_sup_of_le_right ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_centralizer_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg Subtype.val (hL.commute i j (Ne.symm hji) x hx y hy)

variable [FiniteDimensional F V]

/-- **Conjugation by the normalizer stabilizes the constituent.** If any two irreducible
`L`-subspaces of `V` are `L`-isomorphic, then for `g ∈ N_G(L)` the automorphism `x ↦ g x g⁻¹` of
`L` lies in the stabilizer `repStabilizer ρ` of the representation `ρ` of `L` on an irreducible
`L`-subspace `W` (`exists_conj_restrictHom`). -/
theorem normalizerMonoidHom_mem_repStabilizer {L : Subgroup G}
    (hhom : ∀ U U' : Submodule F V, IsIrreducibleSubspace (L.map G.subtype) U →
      IsIrreducibleSubspace (L.map G.subtype) U' → IsNIso (L.map G.subtype) U U')
    {W : Submodule F V} (hW : IsIrreducibleSubspace (L.map G.subtype) W)
    (g : normalizer (L : Set G)) :
    L.normalizerMonoidHom g ∈ repStabilizer
      ((restrictHom (L.map G.subtype) W hW.1).comp
        (L.equivMapOfInjective G.subtype G.subtype_injective).toMonoidHom) := by
  set k : V ≃ₗ[F] V := ((g : G) : V ≃ₗ[F] V) with hkdef
  have hk : ∀ x ∈ L.map G.subtype, k * x * k⁻¹ ∈ L.map G.subtype := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨(g : G) * a * (g : G)⁻¹, (mem_normalizer_iff.1 g.2 a).1 ha, rfl⟩
  have hk' : ∀ x ∈ L.map G.subtype, k⁻¹ * x * k ∈ L.map G.subtype := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨(g : G)⁻¹ * a * (g : G), (mem_normalizer_iff''.1 g.2 a).1 ha, rfl⟩
  obtain ⟨T, hT⟩ := exists_conj_restrictHom hhom hW hk hk'
  refine ⟨T, fun x => ?_⟩
  exact hT _ _ rfl

/-- **The constituent of a component** (§5.2: "`W|_{Lᵢ}` is homogeneous with faithful constituent
`Wᵢ` of dimension `dᵢ ≥ 2`"). For `G` primitive and a component `Lᵢ` of a component family of
`M ◁ G`: there is an irreducible `Lᵢ`-subspace `W ≤ V` on which `Lᵢ` acts faithfully and
irreducibly, `dim W ≥ 2`, every irreducible `Lᵢ`-subspace of `V` has dimension `dim W`, and the
automorphism of `Lᵢ` induced by any `g ∈ N_G(Lᵢ)` lies in the stabilizer of the representation
`ρ` on `W`. -/
theorem exists_constituent_component [CharZero F] [Finite G] (hprim : IsPrimitiveLin G)
    {Z M : Subgroup G} [M.Normal] {t : ℕ} {L : Fin t → Subgroup G}
    (hL : IsComponentFamily Z M L) (i : Fin t) :
    ∃ (W : Submodule F V) (ρ : L i →* (W ≃ₗ[F] W)), Function.Injective ρ ∧
      IsIrreducibleLin ρ.range ∧ 2 ≤ finrank F W ∧
      (∀ g : normalizer (L i : Set G), (L i).normalizerMonoidHom g ∈ repStabilizer ρ) ∧
      ∀ W' : Submodule F V, IsIrreducibleSubspace ((L i).map G.subtype) W' →
        finrank F W' = finrank F W := by
  have : Nontrivial V := hprim.1.1
  set N : Subgroup (V ≃ₗ[F] V) := (L i).map G.subtype with hNdef
  set E : Subgroup (V ≃ₗ[F] V) := (⁅M, M⁆ : Subgroup G).map G.subtype with hEdef
  let e : L i ≃* N := (L i).equivMapOfInjective G.subtype G.subtype_injective
  have : Finite N := Finite.of_equiv _ e.toEquiv
  have hcr : IsCompletelyReducibleLin N := isCompletelyReducibleLin_of_charZero N
  have hNE : N ≤ E := Subgroup.map_mono (hL.le_commutator i)
  have hEhom : ∀ W W' : Submodule F V, IsIrreducibleSubspace E W →
      IsIrreducibleSubspace E W' → IsNIso E W W' := fun W W' hW hW' =>
    isNIso_of_isPrimitiveLin_anyField hprim (map_subtype_conj_mem inferInstance) hW hW'
  have hhom : ∀ U U' : Submodule F V, IsIrreducibleSubspace N U →
      IsIrreducibleSubspace N U' → IsNIso N U U' := fun U U' hU hU' =>
    isNIso_of_le_sup_centralizer hcr hNE (map_commutator_le_sup_centralizer hL i) hEhom hU hU'
  obtain ⟨W, hW, -⟩ := exists_isIrreducibleSubspace_le (isInvariantLin_top N)
    (top_ne_bot (α := Submodule F V))
  let ρ : L i →* (W ≃ₗ[F] W) := (restrictHom N W hW.1).comp e.toMonoidHom
  have hρ : Function.Injective ρ := by
    refine (injective_iff_map_eq_one ρ).2 fun a ha => ?_
    have ha' : restrictHom N W hW.1 (e a) = 1 := ha
    rw [restrictHom_eq_one_iff] at ha'
    have h1 : e a = 1 := Subtype.ext (eq_one_of_isNIso hcr hhom hW (e a).2 ha')
    rwa [MulEquiv.map_eq_one_iff] at h1
  have hrange : ρ.range = restrictGroup N W hW.1 := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top_of_surjective _ e.surjective,
      ← MonoidHom.range_eq_map]
    rfl
  have hirr : IsIrreducibleLin ρ.range := by
    rw [hrange]
    exact hW.isIrreducibleLin_restrictGroup
  refine ⟨W, ρ, hρ, hirr, ?_, fun g => normalizerMonoidHom_mem_repStabilizer hhom hW g,
    fun W' hW' => finrank_eq_of_isNIso (hhom W' W hW' hW)⟩
  -- `dim W ≥ 2`: otherwise `ρ(Lᵢ)` is abelian, but `Lᵢ` is quasisimple
  by_contra h2
  obtain ⟨a, b, hab⟩ := (hL.isQuasisimple i).not_commute_quotient
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  apply hab
  have hcomm : a * b = b * a := hρ (by
    rw [map_mul, map_mul]
    exact mul_comm_of_finrank_le_one (by omega) _ _)
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hcomm]

/-- **The constituent of a normal subgroup** (§5.2, applied to `C_G(E)`). For `G` primitive and
`N ◁ G`: there is an irreducible `N`-subspace `Y ≤ V` on which `N` acts faithfully (te-lin-a's
`eq_one_of_isPrimitiveLin`), and every irreducible `N`-subspace of `V` has dimension `dim Y ≥ 1`
(homogeneity). -/
theorem exists_constituent_normal (hprim : IsPrimitiveLin G) {N : Subgroup G} (hN : N.Normal) :
    ∃ (Y : Submodule F V) (ρ : N →* (Y ≃ₗ[F] Y)), Function.Injective ρ ∧ 1 ≤ finrank F Y ∧
      ∀ W' : Submodule F V, IsIrreducibleSubspace (N.map G.subtype) W' →
        finrank F W' = finrank F Y := by
  have : Nontrivial V := hprim.1.1
  set N' : Subgroup (V ≃ₗ[F] V) := N.map G.subtype with hN'def
  have hnorm := map_subtype_conj_mem hN
  obtain ⟨Y, hY, -⟩ := exists_isIrreducibleSubspace_le (isInvariantLin_top N')
    (top_ne_bot (α := Submodule F V))
  let e : N ≃* N' := N.equivMapOfInjective G.subtype G.subtype_injective
  let ρ : N →* (Y ≃ₗ[F] Y) := (restrictHom N' Y hY.1).comp e.toMonoidHom
  have hρ : Function.Injective ρ := by
    refine (injective_iff_map_eq_one ρ).2 fun a ha => ?_
    have ha' : restrictHom N' Y hY.1 (e a) = 1 := ha
    rw [restrictHom_eq_one_iff] at ha'
    have h1 : e a = 1 := Subtype.ext (eq_one_of_isPrimitiveLin hprim hnorm hY (e a).2 ha')
    rwa [MulEquiv.map_eq_one_iff] at h1
  refine ⟨Y, ρ, hρ, ?_, fun W' hW' =>
    finrank_eq_of_isNIso (isNIso_of_isPrimitiveLin_anyField hprim hnorm hW' hY)⟩
  have : Nontrivial Y := Submodule.nontrivial_iff_ne_bot.mpr hY.2.1
  exact Module.finrank_pos

/-- **`e ∏ dᵢ ≤ n`** (§5.2: "`dim W ≥ ∏ dᵢ`", with `n = e · dim W`): the dimension `e` of the
irreducible constituents of `C_G(E)` times the product of the dimensions `dᵢ` of the irreducible
constituents of the components is at most `dim V`, since `C_G(E)` and the components commute
pairwise (`mul_prod_le_finrank_of_commute`). -/
theorem mul_prod_finrank_le [IsAlgClosed F] (hprim : IsPrimitiveLin G) {Z M : Subgroup G} {t : ℕ}
    {L : Fin t → Subgroup G} (hL : IsComponentFamily Z M L) (e : ℕ) (d : Fin t → ℕ)
    (he : ∀ W' : Submodule F V,
      IsIrreducibleSubspace ((centralizer ((⁅M, M⁆ : Subgroup G) : Set G)).map G.subtype) W' →
        finrank F W' = e)
    (hd : ∀ i (W' : Submodule F V), IsIrreducibleSubspace ((L i).map G.subtype) W' →
      finrank F W' = d i) :
    e * ∏ i, d i ≤ finrank F V := by
  have : Nontrivial V := hprim.1.1
  refine mul_prod_le_finrank_of_commute _ (fun i => (L i).map G.subtype) e d ?_ ?_ he hd
  · rintro i j hij _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact congrArg Subtype.val (hL.commute i j hij x hx y hy)
  · rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have := mem_centralizer_iff.1 hx y (hL.le_commutator i hy)
    exact congrArg Subtype.val this.symm

end Components

end ShortestVectorLIP.TheoremE.ComponentCase
