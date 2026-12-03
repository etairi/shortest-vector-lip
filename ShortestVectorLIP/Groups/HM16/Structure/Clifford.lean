import ShortestVectorLIP.Groups.HM16.Defs

/-!
# Complete reducibility and normal subgroups (M5, workstream WS1)

The first part of Clifford's theorem ([MW93, Theorem 0.1]; [Sup76, §16]) in the language of
`Groups/HM16/Defs.lean`, for linear groups `G ≤ GL(V)` over an arbitrary field. A subgroup `N`
*normalized* by `H` means `h n h⁻¹ ∈ N` for `h ∈ H`, `n ∈ N`.

## Main results

* `isCompletelyReducibleLin_of_iSup_eq_top`: if `V` is a sum of irreducible `G`-subspaces, then
  `G` is completely reducible.
* `IsIrreducibleSubspace.map_of_normalizes`: the translate `h Y` of an irreducible `N`-subspace
  `Y` by an element `h` normalizing `N` is irreducible.
* `iSup_map_eq_of_isIrreducibleSubspace` (Clifford): an irreducible `H`-subspace `X` is the sum of
  the `H`-translates of any irreducible `N`-subspace `Y ≤ X`, when `N ≤ H` is normalized by `H`.
* `IsCompletelyReducibleLin.of_normalizes`: if `H` is completely reducible and `N ≤ H` is
  normalized by `H`, then `N` is completely reducible.
-/

namespace ShortestVectorLIP.HM16

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Invariance in terms of images. -/
theorem isInvariantLin_iff_map_le {G : Subgroup (V ≃ₗ[F] V)} {W : Submodule F V} :
    IsInvariantLin G W ↔ ∀ g ∈ G, W.map ((g : V ≃ₗ[F] V) : V →ₗ[F] V) ≤ W := by
  constructor
  · rintro hW g hg _ ⟨v, hv, rfl⟩
    exact hW g hg v hv
  · intro h g hg v hv
    exact h g hg ⟨v, hv, rfl⟩

/-- **Sums of irreducibles are completely reducible.** If `V` is the sum of a family of
irreducible `G`-subspaces, every invariant subspace has an invariant complement. -/
theorem isCompletelyReducibleLin_of_iSup_eq_top [FiniteDimensional F V] {G : Subgroup (V ≃ₗ[F] V)}
    {ι : Type*} (Y : ι → Submodule F V) (hY : ∀ i, IsIrreducibleSubspace G (Y i))
    (hsup : ⨆ i, Y i = ⊤) : IsCompletelyReducibleLin G := by
  intro U hU
  obtain ⟨U', ⟨hU', hdisj⟩, hmax⟩ :=
    (measure fun U' : Submodule F V => Module.finrank F V - Module.finrank F U').wf.has_min
      {U' | IsInvariantLin G U' ∧ U ⊓ U' = ⊥} ⟨⊥, isInvariantLin_bot G, inf_bot_eq U⟩
  refine ⟨U', hU', disjoint_iff.mpr hdisj, codisjoint_iff.mpr ?_⟩
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, ¬ Y i ≤ U ⊔ U' := by
    by_contra h
    exact hne (eq_top_iff.mpr (hsup ▸ iSup_le fun i => not_not.mp fun hi => h ⟨i, hi⟩))
  have hinf : Y i ⊓ (U ⊔ U') = ⊥ := by
    rcases (hY i).2.2 _ ((hY i).1.inf (hU.sup hU')) inf_le_left with h | h
    · exact h
    · exact absurd (h ▸ inf_le_right) hi
  have hdisj' : U ⊓ (U' ⊔ Y i) = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    obtain ⟨hxU, hx'⟩ := hx
    obtain ⟨u', hu', y, hy, rfl⟩ := Submodule.mem_sup.mp hx'
    have hy0 : y ∈ Y i ⊓ (U ⊔ U') := by
      refine ⟨hy, ?_⟩
      have hy' : y = (u' + y) - u' := by abel
      rw [hy']
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hxU) (Submodule.mem_sup_right hu')
    rw [hinf, Submodule.mem_bot] at hy0
    subst hy0
    rw [add_zero] at hxU ⊢
    have hu : u' ∈ U ⊓ U' := ⟨hxU, hu'⟩
    rwa [hdisj] at hu
  have hlt : U' < U' ⊔ Y i := by
    refine lt_of_le_of_ne le_sup_left fun h => (hY i).2.1 ?_
    have hle : Y i ≤ U ⊔ U' := (h ▸ le_sup_right : Y i ≤ U').trans le_sup_right
    rw [← inf_eq_left.mpr hle, hinf]
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_le (U' ⊔ Y i)
  exact hmax (U' ⊔ Y i) ⟨hU'.sup (hY i).1, hdisj'⟩ (by
    change Module.finrank F V - Module.finrank F ↥(U' ⊔ Y i) <
      Module.finrank F V - Module.finrank F U'
    omega)

/-- **Translates of irreducible subspaces.** If `h` normalizes `N` (in both directions), then
`h Y` is an irreducible `N`-subspace whenever `Y` is. -/
theorem IsIrreducibleSubspace.map_of_normalizes {N : Subgroup (V ≃ₗ[F] V)} {Y : Submodule F V}
    (hY : IsIrreducibleSubspace N Y) {h : V ≃ₗ[F] V} (hh : ∀ n ∈ N, h * n * h⁻¹ ∈ N)
    (hh' : ∀ n ∈ N, h⁻¹ * n * h ∈ N) :
    IsIrreducibleSubspace N (Y.map (h : V →ₗ[F] V)) := by
  refine ⟨?_, ?_, fun U hU hUY => ?_⟩
  · rintro n hn _ ⟨y, hy, rfl⟩
    refine ⟨(h⁻¹ * n * h) y, hY.1 _ (hh' n hn) y hy, ?_⟩
    change h (h.symm (n (h y))) = n (h y)
    rw [LinearEquiv.apply_symm_apply]
  · intro h0
    apply hY.2.1
    rw [eq_bot_iff]
    intro y hy
    have : h y ∈ Y.map (h : V →ₗ[F] V) := ⟨y, hy, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    exact (Submodule.mem_bot F).mpr (by simpa using this)
  · have hU' : IsInvariantLin N (U.map (h.symm : V →ₗ[F] V)) := by
      rintro n hn _ ⟨u, hu, rfl⟩
      refine ⟨(h * n * h⁻¹) u, hU _ (hh n hn) u hu, ?_⟩
      change h.symm (h (n (h.symm u))) = n (h.symm u)
      rw [LinearEquiv.symm_apply_apply]
    have hle : U.map (h.symm : V →ₗ[F] V) ≤ Y := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hUY hu
      change h.symm (h y) ∈ Y
      rwa [LinearEquiv.symm_apply_apply]
    have hback : (U.map (h.symm : V →ₗ[F] V)).map (h : V →ₗ[F] V) = U := by
      rw [← Submodule.map_comp]
      have : (h : V →ₗ[F] V).comp (h.symm : V →ₗ[F] V) = LinearMap.id := by
        ext v
        simp
      rw [this, Submodule.map_id]
    rcases hY.2.2 _ hU' hle with h0 | h1
    · left
      rw [← hback, h0, Submodule.map_bot]
    · right
      rw [← hback, h1]

/-- **Clifford's theorem, first part.** Let `X` be an irreducible `H`-subspace and `0 ≠ Y ≤ X`
(in the application, an irreducible subspace for a subgroup normalized by `H`). Then `X` is the
sum of the translates `h Y`, `h ∈ H`. -/
theorem iSup_map_eq_of_isIrreducibleSubspace {H : Subgroup (V ≃ₗ[F] V)}
    {X : Submodule F V} (hX : IsIrreducibleSubspace H X) {Y : Submodule F V}
    (hY : Y ≠ ⊥) (hYX : Y ≤ X) :
    ⨆ h : H, Y.map ((h : V ≃ₗ[F] V) : V →ₗ[F] V) = X := by
  set S := ⨆ h : H, Y.map ((h : V ≃ₗ[F] V) : V →ₗ[F] V) with hS
  have hSinv : IsInvariantLin H S := by
    rw [isInvariantLin_iff_map_le]
    intro g hg
    rw [hS, Submodule.map_iSup]
    refine iSup_le fun h => ?_
    rw [← Submodule.map_comp]
    have : ((g : V →ₗ[F] V).comp ((h : V ≃ₗ[F] V) : V →ₗ[F] V)) =
        (((⟨g * h, H.mul_mem hg h.2⟩ : H) : V ≃ₗ[F] V) : V →ₗ[F] V) := by
      ext v
      rfl
    rw [this]
    exact le_iSup (fun h : H => Y.map ((h : V ≃ₗ[F] V) : V →ₗ[F] V)) _
  have hSX : S ≤ X := by
    refine iSup_le fun h => ?_
    calc Y.map ((h : V ≃ₗ[F] V) : V →ₗ[F] V) ≤ X.map ((h : V ≃ₗ[F] V) : V →ₗ[F] V) :=
          Submodule.map_mono hYX
      _ = X := hX.1.map_eq h.2
  have hYS : Y ≤ S := by
    have : Y = Y.map (((1 : H) : V ≃ₗ[F] V) : V →ₗ[F] V) := by
      rw [show (((1 : H) : V ≃ₗ[F] V) : V →ₗ[F] V) = LinearMap.id from rfl, Submodule.map_id]
    rw [this]
    exact le_iSup (fun h : H => Y.map ((h : V ≃ₗ[F] V) : V →ₗ[F] V)) 1
  rcases hX.2.2 S hSinv hSX with h0 | h1
  · exact absurd (eq_bot_iff.mpr (h0 ▸ hYS)) hY
  · exact h1

/-- **Complete reducibility passes to normal subgroups** (Clifford): if `H` is completely
reducible and `N ≤ H` is normalized by `H`, then `N` is completely reducible. -/
theorem IsCompletelyReducibleLin.of_normalizes [FiniteDimensional F V]
    {H N : Subgroup (V ≃ₗ[F] V)} (hH : IsCompletelyReducibleLin H) (hNH : N ≤ H)
    (hnorm : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N) : IsCompletelyReducibleLin N := by
  obtain ⟨k, X, hX, -, hsup⟩ := hH.exists_decomposition
  have hY : ∀ i, ∃ Y, IsIrreducibleSubspace N Y ∧ Y ≤ X i := fun i =>
    exists_isIrreducibleSubspace_le ((hX i).1.mono hNH) (hX i).2.1
  choose Y hYirr hYX using hY
  refine isCompletelyReducibleLin_of_iSup_eq_top
    (fun ih : Fin k × H => (Y ih.1).map (((ih.2 : H) : V ≃ₗ[F] V) : V →ₗ[F] V))
    (fun ih => (hYirr ih.1).map_of_normalizes (hnorm _ ih.2.2) fun n hn => ?_) ?_
  · have := hnorm _ (H.inv_mem ih.2.2) n hn
    rwa [inv_inv] at this
  · rw [iSup_prod, ← hsup]
    refine iSup_congr fun i => ?_
    exact iSup_map_eq_of_isIrreducibleSubspace (hX i) (hYirr i).2.1 (hYX i)

end ShortestVectorLIP.HM16
