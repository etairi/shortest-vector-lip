import ShortestVectorLIP.Groups.HM16.Bounds.Blocks

/-!
# [HM16] for solvable groups: minimal systems of imprimitivity (M5, workstream WS2)

For an irreducible `G ≤ GL(V)`, the permutation group induced on the blocks of a system of
imprimitivity is transitive (`IsBlockFamily.isPretransitive_range`). If the system has the
least possible number of blocks, it is primitive (`isPreprimitive_of_minimal`): a nontrivial
block `B` of the induced permutation group would give the coarser system
`{⨁_{i ∈ s B} Wᵢ}` with fewer blocks. This is the choice made in [MW93, proof of Theorem 3.5,
Step 2] ("`G/N` faithfully and primitively permutes `U₁, …, U_m`").

## References

* [MW93] O. Manz and T. R. Wolf, *Representations of Solvable Groups*, LMS Lecture Note Series
  185, Cambridge University Press, 1993 (Theorem 3.5, Proposition 0.2).
-/

namespace ShortestVectorLIP.HM16

open Pointwise MulAction

section BlockPrimitive

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {G : Subgroup (V ≃ₗ[F] V)} {k : ℕ} {W : Fin k → Submodule F V}

/-- For an independent family, the spans of complementary sets of indices are disjoint. -/
theorem disjoint_biSup_compl_ws2 (hind : iSupIndep W) (A : Set (Fin k)) :
    Disjoint (⨆ i ∈ A, W i) (⨆ j ∈ Aᶜ, W j) := by
  classical
  have h := (iSupIndep_iff_supIndep.mp hind Finset.univ).disjoint_sup_sup
    (Finset.subset_univ A.toFinset) (Finset.subset_univ Aᶜ.toFinset)
    (Set.disjoint_toFinset.mpr disjoint_compl_right)
  simpa [Finset.sup_eq_iSup] using h

namespace IsBlockFamily

variable (hW : IsBlockFamily G W)
include hW

/-- The span of the blocks in a `G`-invariant set of indices is `G`-invariant. -/
theorem isInvariantLin_biSup {O : Set (Fin k)} (hO : ∀ g : G, ∀ j ∈ O, hW.blockPerm g j ∈ O) :
    IsInvariantLin G (⨆ j ∈ O, W j) := by
  intro h hh v hv
  have hle : (⨆ j ∈ O, W j) ≤ (⨆ j ∈ O, W j).comap ((h : V ≃ₗ[F] V) : V →ₗ[F] V) := by
    refine iSup₂_le fun j hj => Submodule.map_le_iff_le_comap.mp ?_
    have := hW.map_eq_blockPerm ⟨h, hh⟩ j
    rw [this]
    exact le_iSup₂_of_le (hW.blockPerm ⟨h, hh⟩ j) (hO ⟨h, hh⟩ j hj) le_rfl
  exact hle hv

/-- **The block action of an irreducible group is transitive.** -/
theorem isPretransitive_range (hG : IsIrreducibleLin G) :
    IsPretransitive hW.blockPerm.range (Fin k) := by
  refine ⟨fun i j => ?_⟩
  let O : Set (Fin k) := {j | ∃ g : G, hW.blockPerm g i = j}
  have hO : ∀ g : G, ∀ j ∈ O, hW.blockPerm g j ∈ O := by
    rintro g _ ⟨g', rfl⟩
    exact ⟨g * g', by rw [map_mul, Equiv.Perm.mul_apply]⟩
  have hiO : i ∈ O := ⟨1, by rw [map_one, Equiv.Perm.one_apply]⟩
  have htop : (⨆ j ∈ O, W j) = ⊤ := by
    refine (hG.2 _ (hW.isInvariantLin_biSup hO)).resolve_left fun h => hW.ne_bot i ?_
    exact eq_bot_iff.mpr ((le_iSup₂_of_le i hiO le_rfl).trans h.le)
  have hjO : j ∈ O := by
    by_contra hj
    apply hW.ne_bot j
    have hle : (⨆ j' ∈ O, W j') ≤ ⨆ (j' : Fin k) (_ : j' ≠ j), W j' :=
      iSup₂_le fun j' hj' => le_iSup₂_of_le j' (fun h => hj (h ▸ hj')) le_rfl
    rw [htop] at hle
    exact disjoint_top.mp ((iSupIndep_def.mp hW.indep j).mono_right hle)
  obtain ⟨g, hg⟩ := hjO
  exact ⟨⟨hW.blockPerm g, g, rfl⟩, hg⟩

end IsBlockFamily

/-- **A system of imprimitivity with the least number of blocks has a primitive block action**
([MW93, proof of Theorem 3.5, Step 2]). -/
theorem isPreprimitive_of_minimal (hS : IsImprimitivitySystem G W) (hG : IsIrreducibleLin G)
    (hmin : ∀ k' < k, ∀ W' : Fin k' → Submodule F V, ¬ IsImprimitivitySystem G W') :
    IsPreprimitive hS.isBlockFamily.blockPerm.range (Fin k) := by
  classical
  set hW := hS.isBlockFamily
  set R := hW.blockPerm.range
  have htr : IsPretransitive R (Fin k) := hW.isPretransitive_range hG
  refine ⟨fun {B} hB => ?_⟩
  by_contra hBt
  simp only [IsTrivialBlock, not_or] at hBt
  obtain ⟨hBns, hBne⟩ := hBt
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hBns
  obtain ⟨i₀, hi₀⟩ := (Set.ne_univ_iff_exists_notMem B).mp hBne
  -- the translates of `B`
  let T : Set (Set (Fin k)) := Set.range fun s : R => s • B
  have hmemT : ∀ i : Fin k, ∃ s : R, i ∈ s • B := fun i => by
    obtain ⟨s, hs⟩ := exists_smul_eq R a i
    exact ⟨s, hs ▸ Set.smul_mem_smul_set ha⟩
  have huniq : ∀ (s s' : R) (i : Fin k), i ∈ s • B → i ∈ s' • B → s • B = s' • B := by
    intro s s' i hs hs'
    by_contra hne
    exact Set.disjoint_left.mp (hB hne) hs hs'
  let e : Fin (Nat.card T) ≃ T := (Finite.equivFin T).symm
  let W' : Fin (Nat.card T) → Submodule F V := fun c => ⨆ i ∈ (e c : Set (Fin k)), W i
  have hene : ∀ c, ∃ i, i ∈ (e c : Set (Fin k)) := by
    intro c
    obtain ⟨s, hs⟩ := (e c).2
    exact ⟨s • a, hs ▸ Set.smul_mem_smul_set ha⟩
  have hsys : IsImprimitivitySystem G W' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- at least two translates
      have hnt : Nontrivial T := by
        obtain ⟨s, hs⟩ := hmemT i₀
        refine ⟨⟨⟨B, 1, one_smul R B⟩, ⟨s • B, s, rfl⟩, fun h => hi₀ ?_⟩⟩
        have h' : B = s • B := congrArg Subtype.val h
        rw [h']
        exact hs
      exact Finite.one_lt_card_iff_nontrivial.mpr hnt
    · intro c h
      obtain ⟨i, hi⟩ := hene c
      exact hW.ne_bot i (eq_bot_iff.mpr ((le_iSup₂_of_le i hi le_rfl).trans h.le))
    · rw [iSupIndep_def]
      intro c
      refine (disjoint_biSup_compl_ws2 hW.indep (e c : Set (Fin k))).mono_right ?_
      refine iSup₂_le fun c' hc' => iSup₂_le fun j hj => le_iSup₂_of_le j ?_ le_rfl
      intro hjc
      apply hc'
      obtain ⟨s, hs⟩ := (e c).2
      obtain ⟨s', hs'⟩ := (e c').2
      have hj' : j ∈ s' • B := by
        rw [show s' • B = (e c' : Set (Fin k)) from hs']; exact hj
      have hjc' : j ∈ s • B := by
        rw [show s • B = (e c : Set (Fin k)) from hs]; exact hjc
      exact e.injective (Subtype.ext (hs'.symm.trans ((huniq s' s j hj' hjc').trans hs)))
    · refine eq_top_iff.mpr (hW.sup_eq ▸ iSup_le fun i => ?_)
      obtain ⟨s, hs⟩ := hmemT i
      let c := e.symm ⟨s • B, s, rfl⟩
      have hc : (e c : Set (Fin k)) = s • B := by simp only [c, Equiv.apply_symm_apply]
      exact le_iSup_of_le c (le_iSup₂_of_le i (hc ▸ hs) le_rfl)
    · intro g hg c
      obtain ⟨s, hs⟩ := (e c).2
      let t : R := ⟨hW.blockPerm ⟨g, hg⟩, ⟨g, hg⟩, rfl⟩
      let c'' := e.symm ⟨(t * s) • B, t * s, rfl⟩
      refine ⟨c'', ?_⟩
      have hc'' : (e c'' : Set (Fin k)) = (t * s) • B := by
        simp only [c'', Equiv.apply_symm_apply]
      simp only [W', Submodule.map_iSup]
      rw [hc'', ← smul_smul, ← hs]
      rw [← Set.image_smul, iSup_image]
      refine iSup_congr fun i => iSup_congr fun _ => ?_
      exact hW.map_eq_blockPerm ⟨g, hg⟩ i
  -- fewer blocks: the map `i ↦ (the translate containing i)` is onto but not injective
  have hlt : Nat.card T < k := by
    let π : Fin k → T := fun i => ⟨(hmemT i).choose • B, _, rfl⟩
    have hπ : ∀ (i : Fin k) (s : R), i ∈ s • B → π i = ⟨s • B, s, rfl⟩ := fun i s hs =>
      Subtype.ext (huniq _ s i (hmemT i).choose_spec hs)
    have hsurj : Function.Surjective π := by
      rintro ⟨_, s, rfl⟩
      exact ⟨s • a, hπ _ s (Set.smul_mem_smul_set ha)⟩
    have hninj : ¬ Function.Injective π := fun hinj => hab (hinj
      ((hπ a 1 (by rw [one_smul]; exact ha)).trans (hπ b 1 (by rw [one_smul]; exact hb)).symm))
    by_contra hge
    push Not at hge
    have hk : Nat.card (Fin k) ≤ Nat.card T := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      exact hge
    exact hninj (hsurj.bijective_of_nat_card_le hk).1
  exact hmin _ hlt W' hsys

end BlockPrimitive

end ShortestVectorLIP.HM16
