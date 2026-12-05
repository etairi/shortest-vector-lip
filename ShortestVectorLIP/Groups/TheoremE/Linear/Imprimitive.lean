import ShortestVectorLIP.Groups.TheoremE.Interfaces
import ShortestVectorLIP.Groups.TheoremE.Linear.Multiplicity
import ShortestVectorLIP.Groups.TheoremE.Perm.Intransitive
import ShortestVectorLIP.Groups.HM16.LargeP.Imprimitive
import ShortestVectorLIP.Groups.Fitting.Basic
import ShortestVectorLIP.Groups.Fitting.CompositionFactors

/-!
# Theorem E, (A): the irreducible imprimitive case (M10, work package B)

This file proves `linearImprimitiveCase_holds : LinearImprimitiveCase`, the irreducible
imprimitive case of (A) in `docs/notes/M10-study.md`, §5.2: "**Irreducible imprimitive**: blocks
`V₁, …, V_t`; kernel `K`; `|G/K| ≤ β(t)^{t−1}` by (B) (`t ≤ n`); `[K : F(K)] ≤ ∏ [Kᵢ : F(Kᵢ)]`;
`F(K)` is characteristic in `K`, so `F(K) ≤ F(G)`".

Let `G ≤ GL(V)` be finite, irreducible and not primitive, with a system of imprimitivity
`V = W₀ ⊕ ⋯ ⊕ W_{t-1}`, `t ≥ 2` (`HM16.IsImprimitivitySystem`). `G` permutes the blocks
transitively (`HM16.IsImprimitivitySystem.exists_blockIdx_eq`), so they all have the same
dimension `a`, and `a * t = n`. With `K` the kernel of the action on the blocks:

* `G ⧸ K` acts faithfully on `t ≤ n` points, so `[G : K] ≤ c t` by (B) in degree `t`
  (`card_range_le_of_permBound`, `Groups/TheoremE/Perm/Intransitive.lean`);
* `K` (normal, so in the class) acts on each block; the induced groups `Kᵢ` are quotients of `K`
  acting faithfully on `Wᵢ`, of dimension `a < n`, so `[Kᵢ : F(Kᵢ)] ≤ b a` by (A); an element of
  `K` acting trivially on every block is trivial, so `[K : F(K)] ≤ ∏ [Kᵢ : F(Kᵢ)] ≤ b a ^ t`
  (`index_fittingSubgroup_le_prod_range`, `Groups/Fitting/Basic.lean`);
* `F(K) ≤ F(G)` (`map_subtype_fittingSubgroup_le`), so
  `[G : F(G)] ≤ [G : K] [K : F(K)] ≤ c t * b a ^ t`.

## Main results

* `restrictHomOf`: the action on an invariant subspace of a group acting through a homomorphism
  into `GL(V)`.
* `finrank_block_eq_of_isIrreducibleLin`: the blocks of a system of imprimitivity of an
  irreducible group have equal dimensions; `finrank_block_mul_card_eq`: `a * t = dim V`.
* `linearImprimitiveCase_holds`.
-/

namespace ShortestVectorLIP.TheoremE

open Module HM16

section RestrictOf

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The action on an invariant subspace `W` of a group `H` acting on `V` through
`σ : H →* GL(V)`. -/
noncomputable def restrictHomOf {H : Type*} [Group H] (σ : H →* (V ≃ₗ[F] V))
    (W : Submodule F V) (hW : ∀ h, ∀ v ∈ W, σ h v ∈ W) : H →* (W ≃ₗ[F] W) :=
  (restrictHom σ.range W (by
    rintro _ ⟨h, rfl⟩ v hv
    exact hW h v hv)).comp σ.rangeRestrict

@[simp]
theorem restrictHomOf_apply {H : Type*} [Group H] (σ : H →* (V ≃ₗ[F] V)) (W : Submodule F V)
    (hW : ∀ h, ∀ v ∈ W, σ h v ∈ W) (h : H) (w : W) :
    ((restrictHomOf σ W hW h w : W) : V) = σ h w :=
  rfl

end RestrictOf

section Blocks

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {G : Subgroup (V ≃ₗ[F] V)}
  {t : ℕ} {W : Fin t → Submodule F V}

/-- **The blocks of an irreducible group have equal dimensions**: `G` permutes them
transitively. -/
theorem finrank_block_eq_of_isIrreducibleLin (hW : IsImprimitivitySystem G W)
    (hirr : IsIrreducibleLin G) (i j : Fin t) : finrank F (W i) = finrank F (W j) := by
  obtain ⟨g, hg⟩ := hW.exists_blockIdx_eq hirr i j
  rw [← hg, ← hW.map_blockIdx g i]
  exact (LinearEquiv.finrank_map_eq (g : V ≃ₗ[F] V) (W i)).symm

/-- **`a * t = dim V`** for a system of imprimitivity of `t` blocks of dimension `a` of an
irreducible group. -/
theorem finrank_block_mul_card_eq [FiniteDimensional F V]
    (hW : IsImprimitivitySystem G W) (hirr : IsIrreducibleLin G) (i₀ : Fin t) :
    finrank F (W i₀) * t = finrank F V := by
  rw [finrank_eq_sum_of_iSupIndep hW.indep hW.sup_eq,
    Finset.sum_congr rfl fun i _ => finrank_block_eq_of_isIrreducibleLin hW hirr i i₀,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

end Blocks

/-- **(A), irreducible imprimitive case** (`LinearImprimitiveCase`, `docs/notes/M10-study.md`,
§5.2): an irreducible, imprimitive finite `G ≤ GL(V)` in the class, `dim V = n ≥ 2`, with a
system of imprimitivity of `t ≥ 2` blocks of dimension `a`, `a * t = n`, has a nilpotent normal
subgroup (its Fitting subgroup) of index at most `c t * b a ^ t`, given (A) below `n` with bound
`b` and (B) up to `n` with bound `c`. -/
theorem linearImprimitiveCase_holds : LinearImprimitiveCase := by
  intro P hP n b c hn ihA ihB V _ _ _ hV G _ hG hirr hprim
  obtain ⟨t, W, hW⟩ : ∃ (t : ℕ) (W : Fin t → Submodule ℂ V), IsImprimitivitySystem G W := by
    by_contra h
    push Not at h
    exact hprim ⟨hirr, h⟩
  have ht : 2 ≤ t := hW.two_le
  obtain ⟨i₀⟩ : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  set a := finrank ℂ (W i₀) with ha_def
  have hat : a * t = n := by
    rw [← hV]
    exact finrank_block_mul_card_eq hW hirr i₀
  have ha : 1 ≤ a := Submodule.one_le_finrank_iff.mpr (hW.ne_bot i₀)
  have htn : t ≤ n := by nlinarith
  have han : a < n := by nlinarith
  have hdim : ∀ i, finrank ℂ (W i) = a := fun i =>
    finrank_block_eq_of_isIrreducibleLin hW hirr i i₀
  -- `G ⧸ K` acts faithfully on the `t` blocks
  set π := hW.blockPerm with hπ
  have hK : π.ker.index ≤ c t := by
    rw [Subgroup.index_ker]
    exact card_range_le_of_permBound hP hG (ihB t htn)
      (Nat.card_eq_fintype_card.trans (Fintype.card_fin t)) π
  have hKfix : ∀ k ∈ π.ker, ∀ i, hW.blockIdx k i = i := by
    intro k hk i
    rw [← hW.blockPerm_apply, ← hπ, MonoidHom.mem_ker.mp hk]
    rfl
  -- `K` acts on each block
  let σ : π.ker →* (V ≃ₗ[ℂ] V) := G.subtype.comp π.ker.subtype
  have hσW : ∀ i, ∀ k, ∀ v ∈ W i, σ k v ∈ W i := by
    intro i k v hv
    have h := hW.apply_mem_blockIdx (k : G) hv
    rw [hKfix k k.2 i] at h
    exact h
  let ρ : ∀ i : Fin t, π.ker →* (W i ≃ₗ[ℂ] W i) := fun i => restrictHomOf σ (W i) (hσW i)
  have hinj : ∀ k : π.ker, (∀ i, ρ i k = 1) → k = 1 := by
    intro k hk
    refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun v => ?_))
    have hv : v ∈ ⨆ i, W i := hW.sup_eq ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun v => ((k : G) : V ≃ₗ[ℂ] V) v = v) hv
      (fun i w hw => ?_) (map_zero _) fun x y hx hy => by rw [map_add, hx, hy]
    exact congrArg (fun e : W i ≃ₗ[ℂ] W i => ((e ⟨w, hw⟩ : W i) : V)) (hk i)
  -- `[K : F(K)] ≤ b a ^ t`
  have hKcl : CompositionFactorsSatisfy π.ker P := hG.normal hP π.ker
  have hbound : ∀ i, (fittingSubgroup (ρ i).range).index ≤ b a := by
    intro i
    have : Finite (ρ i).range := Finite.of_surjective _ (ρ i).rangeRestrict_surjective
    exact index_fittingSubgroup_le_iff.mpr (ihA a han _
      (hKcl.of_surjective hP _ (ρ i).rangeRestrict_surjective) (W i) (hdim i) _
      (ρ i).range.subtype_injective)
  have hKF : (fittingSubgroup π.ker).index ≤ b a ^ t := by
    refine (index_fittingSubgroup_le_prod_range ρ hinj).trans ?_
    calc ∏ i, (fittingSubgroup (ρ i).range).index ≤ ∏ _i : Fin t, b a :=
          Finset.prod_le_prod fun i _ => hbound i
      _ = b a ^ t := by simp
  -- `F(K) ≤ F(G)`
  have hFG : (fittingSubgroup G).index ≤ c t * b a ^ t :=
    calc (fittingSubgroup G).index ≤ ((fittingSubgroup π.ker).map π.ker.subtype).index :=
          Subgroup.index_antitone (map_subtype_fittingSubgroup_le π.ker)
      _ = (fittingSubgroup π.ker).index * π.ker.index := Subgroup.index_map_subtype _
      _ ≤ b a ^ t * c t := Nat.mul_le_mul hKF hK
      _ = c t * b a ^ t := mul_comm _ _
  exact ⟨a, t, ha, ht, hat, index_fittingSubgroup_le_iff.mp hFG⟩

end ShortestVectorLIP.TheoremE
