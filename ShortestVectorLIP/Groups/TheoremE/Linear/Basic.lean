import Mathlib
import ShortestVectorLIP.Groups.HM16.Structure.Clifford
import ShortestVectorLIP.Groups.HM16.LargeP.Clifford

/-!
# Theorem E: Maschke, Schur and Clifford for linear groups (M10, work package B)

Facts about linear groups `G ≤ GL(V)`, `V` a finite-dimensional vector space, used by the linear
cases of Theorem E (`docs/notes/M10-study.md`, §5.2: "Facts for primitive `G` (Clifford + Schur
over ℂ): (P1) abelian normal subgroups are scalar, so central; (P2) `Z(G)` is cyclic; …"). The
language is that of `Groups/HM16/Defs.lean` and `Groups/HM16/LargeP/Clifford.lean`
(`IsIrreducibleLin`, `IsPrimitiveLin`, `IsIrreducibleSubspace`, `IsEquivariantEnd`, `IsNIso`). A
subgroup `N` is *normalized* by `G` if `g * x * g⁻¹ ∈ N` for `g ∈ G`, `x ∈ N`. The statements
over `ℂ` are the instances `F = ℂ` (`IsAlgClosed ℂ`, `CharZero ℂ`) of the statements below.

## Main results

* Maschke: `isCompletelyReducibleLin_of_finite` (`|G|` invertible in `F`) and
  `isCompletelyReducibleLin_of_charZero`.
* Schur, over an algebraically closed field: `exists_smul_of_isIrreducibleSubspace` (an
  equivariant endomorphism preserving an irreducible subspace acts on it as a scalar),
  `exists_smul_of_isIrreducibleLin`; for abelian groups
  `exists_smul_of_isIrreducibleSubspace_of_commute` and
  `finrank_eq_one_of_isIrreducibleSubspace_of_commute`.
* Clifford: `iSup_map_eq_top_of_isIrreducibleLin` (`V` is the sum of the `G`-translates of any
  nonzero subspace, in particular of an irreducible `N`-subspace) and **homogeneity**
  `isNIso_of_isPrimitiveLin_anyField`: for primitive `G`, any two irreducible `N`-subspaces are
  `N`-isomorphic (`HM16.isNIso_of_isPrimitiveLin` without finiteness of the field: the isotypic
  components are finitely many because each is that of a summand of a fixed decomposition).
  Consequences: `eq_smul_of_isPrimitiveLin` (an element of `N` acting on one irreducible
  `N`-subspace as a scalar acts on `V` as that scalar) and `eq_one_of_isPrimitiveLin`.
* (P1) `mem_scalarSubgroup_of_isPrimitiveLin` (abelian subgroups normalized by a primitive group
  consist of scalars), `mem_scalarSubgroup_of_normal_of_isPrimitiveLin` and
  `le_center_of_isPrimitiveLin` (abelian normal subgroups of a primitive `G` are central),
  `exists_smul_of_mem_center_of_isPrimitiveLin` (central elements are scalars).
* (P2) `isCyclic_center_of_isPrimitiveLin`: the center of a finite primitive group is cyclic;
  `isCyclic_of_forall_exists_smul` (a finite group of scalars is cyclic).
-/

namespace ShortestVectorLIP.TheoremE

open Module HM16

/-! ## Maschke's theorem -/

section Maschke

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **Maschke's theorem**: a finite linear group whose order is invertible in `F` is completely
reducible (Mathlib's `IsSemisimpleRepresentation` instance for the tautological
representation). -/
theorem isCompletelyReducibleLin_of_finite (G : Subgroup (V ≃ₗ[F] V)) [Finite G]
    [NeZero (Nat.card G : F)] : IsCompletelyReducibleLin G := by
  intro W hW
  let ρ : Representation F G V :=
    { toFun := fun g => ((g : V ≃ₗ[F] V) : V →ₗ[F] V)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let W₀ : Subrepresentation ρ := ⟨W, fun g _ hv => hW _ g.2 _ hv⟩
  obtain ⟨W₁, hc⟩ := exists_isCompl W₀
  refine ⟨W₁.toSubmodule, fun g hg v hv => W₁.apply_mem_toSubmodule ⟨g, hg⟩ hv, ?_, ?_⟩
  · exact disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hc.inf_eq_bot)
  · exact codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hc.sup_eq_top)

/-- **Maschke's theorem in characteristic zero**: every finite linear group (for example over
`ℂ`) is completely reducible. -/
theorem isCompletelyReducibleLin_of_charZero [CharZero F] (G : Subgroup (V ≃ₗ[F] V)) [Finite G] :
    IsCompletelyReducibleLin G :=
  have : NeZero (Nat.card G : F) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  isCompletelyReducibleLin_of_finite G

end Maschke

/-! ## Schur's lemma -/

section Schur

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The whole space is an irreducible subspace of an irreducible group. -/
theorem isIrreducibleSubspace_top_of_isIrreducibleLin {N : Subgroup (V ≃ₗ[F] V)}
    (hN : IsIrreducibleLin N) : IsIrreducibleSubspace N ⊤ := by
  have : Nontrivial V := hN.1
  exact ⟨isInvariantLin_top N, top_ne_bot, fun U hU _ => hN.2 U hU⟩

/-- An element commuting with every element of `N` is an `N`-equivariant endomorphism. -/
theorem isEquivariantEnd_of_commute {N : Subgroup (V ≃ₗ[F] V)} {a : V ≃ₗ[F] V}
    (ha : ∀ x ∈ N, a * x = x * a) : IsEquivariantEnd N (a : Module.End F V) :=
  fun x hx v => LinearEquiv.congr_fun (ha x hx) v

/-- **Clifford: sums of translates.** If `G` is irreducible, the `G`-translates of a nonzero
subspace `Y` (in the application, an irreducible subspace for a subgroup normalized by `G`) span
`V` (`HM16.iSup_map_eq_of_isIrreducibleSubspace` for `X = V`). -/
theorem iSup_map_eq_top_of_isIrreducibleLin {G : Subgroup (V ≃ₗ[F] V)} (hG : IsIrreducibleLin G)
    {Y : Submodule F V} (hY : Y ≠ ⊥) :
    ⨆ g : G, Y.map ((g : V ≃ₗ[F] V) : V →ₗ[F] V) = ⊤ :=
  iSup_map_eq_of_isIrreducibleSubspace (isIrreducibleSubspace_top_of_isIrreducibleLin hG) hY
    le_top

variable [IsAlgClosed F] [FiniteDimensional F V]

/-- **Schur's lemma** over an algebraically closed field: an `N`-equivariant endomorphism `f`
mapping an irreducible `N`-subspace `U` into itself acts on `U` as a scalar. (An eigenspace of
`f` on `U` is an `N`-invariant nonzero subspace of `U`.) -/
theorem exists_smul_of_isIrreducibleSubspace {N : Subgroup (V ≃ₗ[F] V)} {U : Submodule F V}
    (hU : IsIrreducibleSubspace N U) {f : Module.End F V} (hf : IsEquivariantEnd N f)
    (hfU : ∀ u ∈ U, f u ∈ U) : ∃ c : F, ∀ u ∈ U, f u = c • u := by
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU.2.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.restrict hfU)
  obtain ⟨u₀, hu₀⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  have hu₀' : f u₀ = c • (u₀ : V) := congrArg Subtype.val hu₀.apply_eq_smul
  have hKinv : IsInvariantLin N (U ⊓ Module.End.eigenspace f c) := by
    intro x hx v hv
    rw [Submodule.mem_inf, Module.End.mem_eigenspace_iff] at hv ⊢
    refine ⟨hU.1 x hx v hv.1, ?_⟩
    rw [hf x hx, hv.2, map_smul]
  have hK0 : (u₀ : V) ∈ U ⊓ Module.End.eigenspace f c :=
    Submodule.mem_inf.mpr ⟨u₀.2, Module.End.mem_eigenspace_iff.mpr hu₀'⟩
  rcases hU.2.2 _ hKinv inf_le_left with h | h
  · exfalso
    rw [h, Submodule.mem_bot] at hK0
    exact hu₀.2 (Subtype.ext hK0)
  · intro u hu
    have hu' : u ∈ U ⊓ Module.End.eigenspace f c := by
      rw [h]
      exact hu
    exact Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp hu').2

/-- **Schur's lemma** over an algebraically closed field: an endomorphism commuting with an
irreducible group is a scalar. -/
theorem exists_smul_of_isIrreducibleLin {N : Subgroup (V ≃ₗ[F] V)} (hN : IsIrreducibleLin N)
    {f : Module.End F V} (hf : IsEquivariantEnd N f) : ∃ c : F, ∀ v, f v = c • v := by
  obtain ⟨c, hc⟩ := exists_smul_of_isIrreducibleSubspace
    (isIrreducibleSubspace_top_of_isIrreducibleLin hN) hf fun _ _ => Submodule.mem_top
  exact ⟨c, fun v => hc v Submodule.mem_top⟩

/-- **Abelian groups act on irreducible subspaces by scalars** (Schur's lemma). -/
theorem exists_smul_of_isIrreducibleSubspace_of_commute {A : Subgroup (V ≃ₗ[F] V)}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) {U : Submodule F V} (hU : IsIrreducibleSubspace A U)
    {a : V ≃ₗ[F] V} (ha : a ∈ A) : ∃ c : F, ∀ u ∈ U, a u = c • u :=
  exists_smul_of_isIrreducibleSubspace hU (f := (a : Module.End F V))
    (isEquivariantEnd_of_commute fun x hx => hA a ha x hx) fun u hu => hU.1 a ha u hu

/-- **Irreducible subspaces of abelian groups are lines** (algebraically closed field). -/
theorem finrank_eq_one_of_isIrreducibleSubspace_of_commute {A : Subgroup (V ≃ₗ[F] V)}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) {U : Submodule F V} (hU : IsIrreducibleSubspace A U) :
    finrank F U = 1 := by
  obtain ⟨u₀, hu₀U, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU.2.1
  have hinv : IsInvariantLin A (F ∙ u₀) := by
    intro a ha v hv
    obtain ⟨c, hc⟩ := exists_smul_of_isIrreducibleSubspace_of_commute hA hU ha
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, hc u₀ hu₀U, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨d * c, rfl⟩
  have hle : (F ∙ u₀) ≤ U := (Submodule.span_singleton_le_iff_mem _ _).mpr hu₀U
  rcases hU.2.2 _ hinv hle with h | h
  · have hmem := Submodule.mem_span_singleton_self (R := F) u₀
    rw [h, Submodule.mem_bot] at hmem
    exact absurd hmem hu₀
  · rw [← h, finrank_span_singleton hu₀]

end Schur

/-! ## Clifford's theorem: homogeneity for primitive groups -/

section Homogeneous

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {G N : Subgroup (V ≃ₗ[F] V)}

/-- **Homogeneity** (Clifford; [HM16, §6] over any field): if `G` is primitive and normalizes
`N`, any two irreducible `N`-subspaces are `N`-isomorphic. Otherwise the isotypic components form
a system of imprimitivity. This is `HM16.isNIso_of_isPrimitiveLin` without `[Finite F]`: the
isotypic components are those of the summands of one decomposition of `V` into irreducible
`N`-subspaces, so there are finitely many. -/
theorem isNIso_of_isPrimitiveLin_anyField (hprim : IsPrimitiveLin G)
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
  -- a decomposition of `V`; every isotypic component is that of one of its summands
  obtain ⟨k, D, hD, -, hsupD⟩ := hcr.exists_decomposition
  let I : Set (Submodule F V) := {X | ∃ A, IsIrreducibleSubspace N A ∧ X = iso A}
  have hIfin : I.Finite := by
    refine (Set.finite_range fun j => iso (D j)).subset ?_
    rintro _ ⟨A, hA, rfl⟩
    have hle : A ≤ sSup (Set.range D) := by
      rw [sSup_range, hsupD]
      exact le_top
    obtain ⟨_, ⟨j, rfl⟩, hDA⟩ :=
      exists_isNIso_of_le_sSup hcr hA (by rintro _ ⟨j, rfl⟩; exact hD j) hle
    exact ⟨j, hiso_eq _ _ (hD j) hA hDA⟩
  have : Finite I := hIfin.to_subtype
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
    · refine eq_top_iff.mpr (hsupD ▸ iSup_le fun j => ?_)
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

/-- **Scalars on one irreducible constituent are scalars on `V`**: if `G` is primitive and
normalizes `N`, and `x ∈ N` acts on an irreducible `N`-subspace `W` as the scalar `c`, then `x`
acts on `V` as `c` (every irreducible `N`-subspace is `N`-isomorphic to `W`, and `V` is a sum of
irreducible `N`-subspaces). -/
theorem eq_smul_of_isPrimitiveLin (hprim : IsPrimitiveLin G)
    (hnorm : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) {W : Submodule F V}
    (hW : IsIrreducibleSubspace N W) {x : V ≃ₗ[F] V} (hx : x ∈ N) {c : F}
    (hxW : ∀ w ∈ W, x w = c • w) (v : V) : x v = c • v := by
  have hcr := isCompletelyReducibleLin_of_normal hprim.1 hnorm
  obtain ⟨k, D, hD, -, hsup⟩ := hcr.exists_decomposition
  have hv : v ∈ ⨆ j, D j := hsup ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun v => x v = c • v) hv (fun j d hd => ?_)
    (by rw [map_zero, smul_zero]) fun a b ha hb => by rw [map_add, ha, hb, smul_add]
  obtain ⟨f, hf, hfW, -⟩ := isNIso_of_isPrimitiveLin_anyField hprim hnorm hW (hD j)
  rw [← hfW] at hd
  obtain ⟨w, hw, rfl⟩ := hd
  rw [← hf x hx w, hxW w hw, map_smul]

/-- **Faithfulness on a constituent**: if `G` is primitive and normalizes `N`, an element of `N`
acting trivially on one irreducible `N`-subspace is the identity. -/
theorem eq_one_of_isPrimitiveLin (hprim : IsPrimitiveLin G)
    (hnorm : ∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) {W : Submodule F V}
    (hW : IsIrreducibleSubspace N W) {x : V ≃ₗ[F] V} (hx : x ∈ N) (hxW : ∀ w ∈ W, x w = w) :
    x = 1 :=
  LinearEquiv.ext fun v => by
    rw [eq_smul_of_isPrimitiveLin hprim hnorm hW hx (c := 1) (fun w hw => by
      rw [hxW w hw, one_smul]) v, one_smul]
    rfl

end Homogeneous

/-! ## (P1), (P2): abelian normal subgroups and the center of a primitive group -/

section Scalars

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **(P1), linear form**: if `G` is primitive and normalizes an abelian subgroup `A` of
`GL(V)`, every element of `A` is a scalar (`F` algebraically closed). -/
theorem mem_scalarSubgroup_of_isPrimitiveLin [IsAlgClosed F] {G A : Subgroup (V ≃ₗ[F] V)}
    (hprim : IsPrimitiveLin G) (hnorm : ∀ g ∈ G, ∀ x ∈ A, g * x * g⁻¹ ∈ A)
    (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) {a : V ≃ₗ[F] V} (ha : a ∈ A) :
    a ∈ scalarSubgroup F V := by
  have : Nontrivial V := hprim.1.1
  obtain ⟨W, hW, -⟩ := exists_isIrreducibleSubspace_le (G := A) (isInvariantLin_top A)
    (top_ne_bot (α := Submodule F V))
  obtain ⟨c, hc⟩ := exists_smul_of_isIrreducibleSubspace_of_commute hA hW ha
  exact ⟨c, eq_smul_of_isPrimitiveLin hprim hnorm hW ha hc⟩

/-- **(P1)**: every element of an abelian normal subgroup of a primitive group `G` is a scalar
(`F` algebraically closed, for example `ℂ`). -/
theorem mem_scalarSubgroup_of_normal_of_isPrimitiveLin [IsAlgClosed F]
    {G : Subgroup (V ≃ₗ[F] V)} (hprim : IsPrimitiveLin G) (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] {a : G} (ha : a ∈ A) : (a : V ≃ₗ[F] V) ∈ scalarSubgroup F V := by
  refine mem_scalarSubgroup_of_isPrimitiveLin (A := A.map G.subtype) hprim ?_ ?_ ⟨a, ha, rfl⟩
  · rintro g hg _ ⟨x, hx, rfl⟩
    exact ⟨⟨g, hg⟩ * x * ⟨g, hg⟩⁻¹,
      (inferInstance : A.Normal).conj_mem x hx ⟨g, hg⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h := mul_comm' (⟨x, hx⟩ : A) ⟨y, hy⟩
    exact congrArg (fun z : A => ((z : G) : V ≃ₗ[F] V)) h

/-- **(P1), central form**: an abelian normal subgroup of a primitive group is central. -/
theorem le_center_of_isPrimitiveLin [IsAlgClosed F] {G : Subgroup (V ≃ₗ[F] V)}
    (hprim : IsPrimitiveLin G) (A : Subgroup G) [A.Normal] [IsMulCommutative A] :
    A ≤ Subgroup.center G := by
  intro a ha
  rw [Subgroup.mem_center_iff]
  intro g
  exact Subtype.ext (commute_of_mem_scalarSubgroup
    (mem_scalarSubgroup_of_normal_of_isPrimitiveLin hprim A ha) (g : V ≃ₗ[F] V)).eq

/-- **Central elements of a primitive group are scalars** ((P1) for `A = Z(G)`). -/
theorem exists_smul_of_mem_center_of_isPrimitiveLin [IsAlgClosed F] {G : Subgroup (V ≃ₗ[F] V)}
    (hprim : IsPrimitiveLin G) {z : G} (hz : z ∈ Subgroup.center G) :
    ∃ c : F, ∀ v, (z : V ≃ₗ[F] V) v = c • v :=
  mem_scalarSubgroup_of_normal_of_isPrimitiveLin hprim (Subgroup.center G) hz

omit [FiniteDimensional F V] in
/-- **A finite group of scalars is cyclic**: a finite group `H` acting faithfully on a nonzero
space by scalar transformations embeds into `Fˣ`. -/
theorem isCyclic_of_forall_exists_smul [Nontrivial V] {H : Type*} [Group H] [Finite H]
    (σ : H →* (V ≃ₗ[F] V)) (hσ : Function.Injective σ) (hs : ∀ h, ∃ c : F, ∀ v, σ h v = c • v) :
    IsCyclic H := by
  choose c hc using hs
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hinj : Function.Injective fun a : F => a • v₀ := smul_left_injective F hv₀
  let χ : H →* F :=
    { toFun := c
      map_one' := hinj (by
        show c 1 • v₀ = (1 : F) • v₀
        rw [← hc 1 v₀, map_one, one_smul]
        rfl)
      map_mul' := fun h h' => hinj (by
        show c (h * h') • v₀ = (c h * c h') • v₀
        rw [← hc (h * h') v₀, map_mul, mul_apply_eq_comp, hc h' v₀, map_smul, hc h v₀,
          smul_smul, mul_comm]) }
  refine isCyclic_of_injective_ringHom χ fun h h' hhh => hσ (LinearEquiv.ext fun v => ?_)
  change c h = c h' at hhh
  rw [hc, hc, hhh]

/-- **(P2)**: the center of a finite primitive linear group is cyclic (`F` algebraically closed,
for example `ℂ`): its elements are scalars (P1). -/
theorem isCyclic_center_of_isPrimitiveLin [IsAlgClosed F] {G : Subgroup (V ≃ₗ[F] V)} [Finite G]
    (hprim : IsPrimitiveLin G) : IsCyclic (Subgroup.center G) := by
  have : Nontrivial V := hprim.1.1
  exact isCyclic_of_forall_exists_smul (G.subtype.comp (Subgroup.center G).subtype)
    (G.subtype_injective.comp (Subgroup.center G).subtype_injective)
    fun z => exists_smul_of_mem_center_of_isPrimitiveLin hprim z.2

end Scalars

end ShortestVectorLIP.TheoremE
