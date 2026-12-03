import ShortestVectorLIP.Groups.HM16.LargeP.Reducible
import ShortestVectorLIP.Groups.HM16.Interfaces

/-!
# [HM16, §5] for `q ≥ 5`: imprimitive groups (M5, WS5)

Let `G ≤ GL(V)` be solvable and irreducible, with a system of imprimitivity
`V = W₀ ⊕ ⋯ ⊕ W_{k-1}`, `k ≥ 2` (review `docs/notes/M5-WS5-review.md`, §A.4). Then:

* `G` permutes the blocks (`IsImprimitivitySystem.blockPerm`), transitively
  (`IsImprimitivitySystem.exists_blockIdx_eq`), and the stabilizer `H₁` of `W₀` acts
  irreducibly on `W₀` (`IsImprimitivitySystem.isIrreducibleLin_restrict`).
* By (★) in dimension `dim W₀ < dim V` and [HM16, Corollary 3.2(1)], `K₁ = H₁|_{W₀}` has a
  special base `x₁, y₁`.
* [Ser96, Theorem 1.2] (`SeressDistinguishing5`, WS4) gives a colouring `c` of the blocks with
  five colours, `a_i ∈ 𝔽_q` (the colours embed as `0, …, 4`, as `q ≥ 5`), whose stabilizer in
  the image of `G` is trivial. This replaces [HP16, Theorem 2.3] (review, finding 4).
* With `g_i ∈ G`, `g_i W₀ = W_i`, the vectors `x = Σ g_i x₁`, `y = Σ (g_i y₁ + a_i g_i x₁)` form
  a base of `G` (`IsImprimitivitySystem.isBaseLin_sum`).

Main result: `exists_isBaseLin_two_of_imprimitive`.

## References

* [HM16] Z. Halasi, A. Maróti, arXiv:1310.5454v3, §5.
* [Ser96] Á. Seress, J. London Math. Soc. (2) 53 (1996), 243–255, Theorem 1.2.
-/

namespace ShortestVectorLIP.HM16

open Module

section Blocks

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {G : Subgroup (V ≃ₗ[F] V)}
  {k : ℕ} {W : Fin k → Submodule F V}

theorem IsImprimitivitySystem.injective (hW : IsImprimitivitySystem G W) :
    Function.Injective W :=
  hW.indep.injective hW.ne_bot

/-- The block index: `g W_i = W_{blockIdx g i}`. -/
noncomputable def IsImprimitivitySystem.blockIdx (hW : IsImprimitivitySystem G W) (g : G)
    (i : Fin k) : Fin k :=
  Classical.choose (hW.perm g g.2 i)

theorem IsImprimitivitySystem.map_blockIdx (hW : IsImprimitivitySystem G W) (g : G)
    (i : Fin k) : (W i).map ((g : V ≃ₗ[F] V) : V →ₗ[F] V) = W (hW.blockIdx g i) :=
  Classical.choose_spec (hW.perm g g.2 i)

theorem IsImprimitivitySystem.apply_mem_blockIdx (hW : IsImprimitivitySystem G W) (g : G)
    {i : Fin k} {v : V} (hv : v ∈ W i) : (g : V ≃ₗ[F] V) v ∈ W (hW.blockIdx g i) := by
  rw [← hW.map_blockIdx]
  exact Submodule.mem_map_of_mem hv

theorem IsImprimitivitySystem.blockIdx_injective (hW : IsImprimitivitySystem G W) (g : G) :
    Function.Injective (hW.blockIdx g) := by
  intro i j hij
  apply hW.injective
  apply Submodule.map_injective_of_injective (f := ((g : V ≃ₗ[F] V) : V →ₗ[F] V))
    (g : V ≃ₗ[F] V).injective
  rw [hW.map_blockIdx, hW.map_blockIdx, hij]

theorem IsImprimitivitySystem.blockIdx_mul (hW : IsImprimitivitySystem G W) (g h : G)
    (i : Fin k) : hW.blockIdx (g * h) i = hW.blockIdx g (hW.blockIdx h i) := by
  apply hW.injective
  rw [← hW.map_blockIdx, ← hW.map_blockIdx, ← hW.map_blockIdx, ← Submodule.map_comp]
  rfl

theorem IsImprimitivitySystem.blockIdx_one (hW : IsImprimitivitySystem G W) (i : Fin k) :
    hW.blockIdx 1 i = i := by
  apply hW.injective
  rw [← hW.map_blockIdx]
  exact Submodule.map_id _

theorem IsImprimitivitySystem.blockIdx_inv_blockIdx (hW : IsImprimitivitySystem G W) (g : G)
    (i : Fin k) : hW.blockIdx g⁻¹ (hW.blockIdx g i) = i := by
  rw [← hW.blockIdx_mul, inv_mul_cancel, hW.blockIdx_one]

/-- The permutation of the blocks induced by `G`. -/
noncomputable def IsImprimitivitySystem.blockPerm (hW : IsImprimitivitySystem G W) :
    G →* Equiv.Perm (Fin k) where
  toFun g := Equiv.ofBijective (hW.blockIdx g)
    (Finite.injective_iff_bijective.mp (hW.blockIdx_injective g))
  map_one' := Equiv.ext fun i => hW.blockIdx_one i
  map_mul' g h := Equiv.ext fun i => hW.blockIdx_mul g h i

theorem IsImprimitivitySystem.blockPerm_apply (hW : IsImprimitivitySystem G W) (g : G)
    (i : Fin k) : hW.blockPerm g i = hW.blockIdx g i :=
  rfl

/-- **Transitivity on the blocks**: an irreducible group permutes the blocks of a system of
imprimitivity transitively. -/
theorem IsImprimitivitySystem.exists_blockIdx_eq (hW : IsImprimitivitySystem G W)
    (hirr : IsIrreducibleLin G) (i₀ j : Fin k) : ∃ g : G, hW.blockIdx g i₀ = j := by
  by_contra hj
  push Not at hj
  set U : Submodule F V := ⨆ g : G, W (hW.blockIdx g i₀) with hU
  have hUinv : IsInvariantLin G U := by
    intro g hg v hv
    refine Submodule.iSup_induction _ (motive := fun v => g v ∈ U) hv (fun h v hv => ?_) ?_ ?_
    · have := hW.apply_mem_blockIdx ⟨g, hg⟩ hv
      rw [← hW.blockIdx_mul] at this
      exact Submodule.mem_iSup_of_mem _ this
    · rw [map_zero]
      exact U.zero_mem
    · intro v w hv hw
      rw [map_add]
      exact U.add_mem hv hw
  have hU0 : U ≠ ⊥ := by
    intro h
    apply hW.ne_bot i₀
    rw [eq_bot_iff, ← h]
    have := le_iSup (fun g : G => W (hW.blockIdx g i₀)) 1
    rwa [hW.blockIdx_one] at this
  have hUtop : U = ⊤ := (hirr.2 U hUinv).resolve_left hU0
  have hle : U ≤ ⨆ (i) (_ : i ≠ j), W i :=
    iSup_le fun g => le_iSup₂_of_le (hW.blockIdx g i₀) (hj g) le_rfl
  have htop : (⊤ : Submodule F V) ≤ ⨆ (i) (_ : i ≠ j), W i := by rw [← hUtop]; exact hle
  exact hW.ne_bot j ((hW.indep j).eq_bot_of_le (le_top.trans htop))

end Blocks

section BlockStab

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {G : Subgroup (V ≃ₗ[F] V)} {k : ℕ} {W : Fin k → Submodule F V}

omit [FiniteDimensional F V] in
theorem isInvariantLin_inf_submoduleStabilizer (U : Submodule F V) :
    IsInvariantLin (G ⊓ submoduleStabilizer U) U :=
  fun _ hg w hw => (hg.2 w).mpr hw

/-- An element of `G` fixing the block `W_{i₀}` lies in its stabilizer. -/
theorem IsImprimitivitySystem.mem_inf_of_blockIdx_eq (hW : IsImprimitivitySystem G W) {i₀ : Fin k}
    (g : G) (hg : hW.blockIdx g i₀ = i₀) :
    (g : V ≃ₗ[F] V) ∈ G ⊓ submoduleStabilizer (W i₀) := by
  refine ⟨g.2, mem_submoduleStabilizer_of_forall_mem fun w hw => ?_⟩
  have := hW.apply_mem_blockIdx g hw
  rwa [hg] at this

/-- **The block stabilizer acts irreducibly on its block** (`G` irreducible). -/
theorem IsImprimitivitySystem.isIrreducibleLin_restrict (hW : IsImprimitivitySystem G W)
    (hirr : IsIrreducibleLin G) (i₀ : Fin k) :
    IsIrreducibleLin (restrictGroup (G ⊓ submoduleStabilizer (W i₀)) (W i₀)
      (isInvariantLin_inf_submoduleStabilizer (W i₀))) := by
  set H₁ := G ⊓ submoduleStabilizer (W i₀)
  have hH₁ : IsInvariantLin H₁ (W i₀) := isInvariantLin_inf_submoduleStabilizer (W i₀)
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr (hW.ne_bot i₀), fun U' hU' => ?_⟩
  set U := U'.map (W i₀).subtype
  have hUinv : IsInvariantLin H₁ U := isInvariantLin_map_subtype hH₁ hU'
  have hUle : U ≤ W i₀ := Submodule.map_subtype_le _ _
  choose rep hrep using fun i => hW.exists_blockIdx_eq hirr i₀ i
  have hrepH : (rep i₀ : V ≃ₗ[F] V) ∈ H₁ := hW.mem_inf_of_blockIdx_eq _ (hrep i₀)
  have hrepW : ∀ i, ∀ v ∈ W i₀, (rep i : V ≃ₗ[F] V) v ∈ W i := fun i v hv => by
    have := hW.apply_mem_blockIdx (rep i) hv
    rwa [hrep i] at this
  set X : Submodule F V := ⨆ i, U.map ((rep i : V ≃ₗ[F] V) : V →ₗ[F] V) with hX
  have hXinv : IsInvariantLin G X := by
    intro g hg v hv
    refine Submodule.iSup_induction _ (motive := fun v => g v ∈ X) hv (fun i v hv => ?_) ?_ ?_
    · obtain ⟨u, hu, rfl⟩ := hv
      set j := hW.blockIdx ⟨g, hg⟩ i
      have hh : (((rep j)⁻¹ * ⟨g, hg⟩ * rep i : G) : V ≃ₗ[F] V) ∈ H₁ := by
        refine hW.mem_inf_of_blockIdx_eq _ ?_
        rw [hW.blockIdx_mul, hW.blockIdx_mul, hrep i]
        have := hW.blockIdx_inv_blockIdx (rep j) i₀
        rwa [hrep j] at this
      refine Submodule.mem_iSup_of_mem j ⟨_, hUinv _ hh u hu, ?_⟩
      change (rep j : V ≃ₗ[F] V) ((rep j : V ≃ₗ[F] V).symm (g ((rep i : V ≃ₗ[F] V) u))) = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    · rw [map_zero]
      exact X.zero_mem
    · intro v w hv hw
      rw [map_add]
      exact X.add_mem hv hw
  -- `X ∩ W_{i₀} ⊆ U` and `U ⊆ X`
  have hXW : ∀ v ∈ X, v ∈ W i₀ → v ∈ U := by
    intro v hvX hvW
    have hle : X ≤ U.map ((rep i₀ : V ≃ₗ[F] V) : V →ₗ[F] V) ⊔ ⨆ (i) (_ : i ≠ i₀), W i := by
      refine iSup_le fun i => ?_
      by_cases hi : i = i₀
      · rw [hi]
        exact le_sup_left
      · refine le_sup_of_le_right (le_iSup₂_of_le i hi ?_)
        rintro _ ⟨u, hu, rfl⟩
        exact hrepW i u (hUle hu)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hle hvX)
    obtain ⟨u, hu, rfl⟩ := ha
    have haW : (rep i₀ : V ≃ₗ[F] V) u ∈ W i₀ := hrepW i₀ u (hUle hu)
    have hbW : b ∈ W i₀ := by
      have := (W i₀).sub_mem hvW haW
      convert this using 1
      simp only [LinearEquiv.coe_coe, add_sub_cancel_left]
    rw [Submodule.disjoint_def.mp (hW.indep i₀) b hbW hb, add_zero]
    exact hUinv _ hrepH u hu
  have hUX : U ≤ X := by
    intro u hu
    refine Submodule.mem_iSup_of_mem i₀ ⟨_, hUinv _ (H₁.inv_mem hrepH) u hu, ?_⟩
    change (rep i₀ : V ≃ₗ[F] V) ((rep i₀ : V ≃ₗ[F] V).symm u) = u
    rw [LinearEquiv.apply_symm_apply]
  have hinj := Submodule.map_injective_of_injective (W i₀).injective_subtype
  rcases hirr.2 X hXinv with h0 | h1
  · refine Or.inl (hinj ?_)
    rw [Submodule.map_bot]
    exact le_bot_iff.mp (h0 ▸ hUX)
  · refine Or.inr (hinj ?_)
    rw [Submodule.map_subtype_top]
    exact le_antisymm hUle fun v hv => hXW v (h1 ▸ Submodule.mem_top) hv

omit [FiniteDimensional F V] in
/-- **The base of [HM16, §5]**: with representatives `g_i` (`g_i W_{i₀} = W_i`), a base `x₁, y₁`
of the block stabilizer on `W_{i₀}` with the special property, and block colours `a_i` fixed
only by the kernel of the block action, `Σ g_i x₁` and `Σ (g_i y₁ + a_i g_i x₁)` form a base. -/
theorem IsImprimitivitySystem.isBaseLin_sum (hW : IsImprimitivitySystem G W) {i₀ : Fin k}
    (rep : Fin k → G) (hrep : ∀ i, hW.blockIdx (rep i) i₀ = i) {x₁ y₁ : V} (hx₁ : x₁ ∈ W i₀)
    (hy₁ : y₁ ∈ W i₀)
    (hbase : ∀ h : G, hW.blockIdx h i₀ = i₀ → (h : V ≃ₗ[F] V) x₁ = x₁ →
      (h : V ≃ₗ[F] V) y₁ = y₁ → ∀ v ∈ W i₀, (h : V ≃ₗ[F] V) v = v)
    (hspec : ∀ h : G, hW.blockIdx h i₀ = i₀ → (h : V ≃ₗ[F] V) x₁ = x₁ → ∀ δ : F,
      (h : V ≃ₗ[F] V) y₁ = y₁ + δ • x₁ → δ = 0)
    (a : Fin k → F) (ha : ∀ g : G, (∀ i, a (hW.blockIdx g i) = a i) → ∀ i, hW.blockIdx g i = i) :
    IsBaseLin G ![∑ i, (rep i : V ≃ₗ[F] V) x₁,
      ∑ i, ((rep i : V ≃ₗ[F] V) y₁ + a i • (rep i : V ≃ₗ[F] V) x₁)] := by
  intro g hg hfix
  set g' : G := ⟨g, hg⟩
  set π := hW.blockPerm g'
  have hcomp : ∀ u u' : Fin k → V, (∀ i, u i ∈ W i) → (∀ i, u' i ∈ W i) →
      ∑ i, u i = ∑ i, u' i → ∀ i, u i = u' i := fun u u' hu hu' h i =>
    (iSupIndep_iff_finsetSum_eq_imp_eq W).mp hW.indep Finset.univ u u'
      (fun i _ => ⟨hu i, hu' i⟩) h i (Finset.mem_univ i)
  have hrepW : ∀ i, ∀ v ∈ W i₀, (rep i : V ≃ₗ[F] V) v ∈ W i := fun i v hv => by
    have := hW.apply_mem_blockIdx (rep i) hv
    rwa [hrep i] at this
  -- `g` maps the `i`-th summand to the `π i`-th summand
  have hshift : ∀ f : Fin k → V, (∀ i, f i ∈ W i) → g (∑ i, f i) = ∑ i, f i →
      ∀ i, g (f i) = f (π i) := by
    intro f hf hgf i
    have hmem : ∀ j, g (f (π.symm j)) ∈ W j := fun j => by
      have := hW.apply_mem_blockIdx g' (hf (π.symm j))
      rwa [← hW.blockPerm_apply, Equiv.apply_symm_apply] at this
    have hsum : ∑ j, g (f (π.symm j)) = ∑ j, f j := by
      rw [Equiv.sum_comp π.symm (fun i => g (f i)), ← map_sum, hgf]
    have := hcomp _ _ hmem hf hsum (π i)
    rwa [Equiv.symm_apply_apply] at this
  have hgx := hshift (fun i => (rep i : V ≃ₗ[F] V) x₁) (fun i => hrepW i x₁ hx₁) (hfix 0)
  have hgy := hshift (fun i => (rep i : V ≃ₗ[F] V) y₁ + a i • (rep i : V ≃ₗ[F] V) x₁)
    (fun i => (W i).add_mem (hrepW i y₁ hy₁) ((W i).smul_mem _ (hrepW i x₁ hx₁))) (hfix 1)
  -- `h_i = g_{π i}⁻¹ g g_i` stabilizes `W_{i₀}`
  set h : Fin k → G := fun i => (rep (π i))⁻¹ * g' * rep i
  have hh_apply : ∀ i v, (h i : V ≃ₗ[F] V) v =
      (rep (π i) : V ≃ₗ[F] V).symm (g ((rep i : V ≃ₗ[F] V) v)) := fun _ _ => rfl
  have hhi : ∀ i, hW.blockIdx (h i) i₀ = i₀ := by
    intro i
    change hW.blockIdx ((rep (π i))⁻¹ * g' * rep i) i₀ = i₀
    rw [hW.blockIdx_mul, hW.blockIdx_mul, hrep i, ← hW.blockPerm_apply]
    have := hW.blockIdx_inv_blockIdx (rep (π i)) i₀
    rwa [hrep (π i)] at this
  have hhx : ∀ i, (h i : V ≃ₗ[F] V) x₁ = x₁ := fun i => by
    rw [hh_apply, hgx i, LinearEquiv.symm_apply_apply]
  have hhy : ∀ i, (h i : V ≃ₗ[F] V) y₁ = y₁ + (a (π i) - a i) • x₁ := fun i => by
    have e := hgy i
    rw [map_add, map_smul, hgx i] at e
    rw [hh_apply]
    apply (rep (π i) : V ≃ₗ[F] V).injective
    rw [LinearEquiv.apply_symm_apply, map_add, map_smul, sub_smul]
    linear_combination (norm := module) e
  -- the colours are preserved, so `π = 1`
  have hπ : ∀ i, π i = i := ha g' fun i => sub_eq_zero.mp (hspec (h i) (hhi i) (hhx i) _ (hhy i))
  have hgW : ∀ i, ∀ w ∈ W i, g w = w := by
    intro i w hw
    have hδ : a (π i) - a i = 0 := by rw [hπ i, sub_self]
    have hfixW := hbase (h i) (hhi i) (hhx i) (by rw [hhy i, hδ, zero_smul, add_zero])
    have hw' : (rep i : V ≃ₗ[F] V).symm w ∈ W i₀ := by
      have := hW.apply_mem_blockIdx (rep i)⁻¹ hw
      have e := hW.blockIdx_inv_blockIdx (rep i) i₀
      rw [hrep i] at e
      rwa [e] at this
    have := hfixW _ hw'
    rw [hh_apply, LinearEquiv.apply_symm_apply] at this
    have h2 := congrArg (rep (π i) : V ≃ₗ[F] V) this
    rw [LinearEquiv.apply_symm_apply, hπ i, LinearEquiv.apply_symm_apply] at h2
    exact h2
  refine LinearEquiv.ext fun v => ?_
  have hv : v ∈ ⨆ i, W i := hW.sup_eq ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun v => g v = v) hv hgW (map_zero g) ?_
  intro v w hv hw
  rw [map_add, hv, hw]

end BlockStab

section ImprimitiveStep

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {G : Subgroup (V ≃ₗ[F] V)}

omit [Finite F] in
/-- The colours `0, …, 4` are distinct in characteristic `≥ 5`. -/
theorem natCast_fin_five_injective (hp : 5 ≤ ringChar F) :
    Function.Injective fun m : Fin 5 => ((m : ℕ) : F) := by
  intro m m' h
  have : CharP F (ringChar F) := ringChar.charP F
  have hmod := (CharP.natCast_eq_natCast F (ringChar F)).mp h
  exact Fin.ext (hmod.eq_of_lt_of_lt (by omega) (by omega))

/-- **[HM16, §5] for `q ≥ 5`** (review §A.4): under (★) in smaller dimension and
[Ser96, Theorem 1.2], a solvable irreducible group with a system of imprimitivity has a base of
size two. -/
theorem exists_isBaseLin_two_of_imprimitive (h5 : SeressDistinguishing5)
    (ih : BaseTwoBelow (finrank F V)) (hp : 5 ≤ ringChar F) (hG : Group.IsSolvable G)
    (hirr : IsIrreducibleLin G) {k : ℕ} {W : Fin k → Submodule F V}
    (hW : IsImprimitivitySystem G W) : ∃ v : Fin 2 → V, IsBaseLin G v := by
  classical
  have hk : 2 ≤ k := hW.two_le
  set i₀ : Fin k := ⟨0, by omega⟩
  set i₁ : Fin k := ⟨1, by omega⟩
  set H₁ := G ⊓ submoduleStabilizer (W i₀)
  have hH₁ : IsInvariantLin H₁ (W i₀) := isInvariantLin_inf_submoduleStabilizer (W i₀)
  set K₁ := restrictGroup H₁ (W i₀) hH₁
  have hK₁irr : IsIrreducibleLin K₁ := hW.isIrreducibleLin_restrict hirr i₀
  have hH₁s : Group.IsSolvable H₁ :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective inf_le_left)
  have hK₁s : Group.IsSolvable K₁ := isSolvable_restrictGroup hH₁
  have hne : W i₀ ≠ ⊤ := by
    intro htop
    have hd : Disjoint (W i₀) (W i₁) :=
      hW.indep.pairwiseDisjoint (fun h => by simp [i₀, i₁, Fin.ext_iff] at h)
    rw [htop, top_disjoint] at hd
    exact hW.ne_bot i₁ hd
  obtain ⟨b, hb⟩ := ih F hp (W i₀) (Submodule.finrank_lt hne) K₁ hK₁s
    hK₁irr.isCompletelyReducibleLin
  have : Nontrivial (W i₀) := Submodule.nontrivial_iff_ne_bot.mpr (hW.ne_bot i₀)
  obtain ⟨x₁, y₁, hxy⟩ := exists_isSpecialBase_of_isSolvable hp hK₁s hb
  -- the colouring of the blocks
  have hPs : Group.IsSolvable hW.blockPerm.range :=
    Group.isSolvable_of_surjective hW.blockPerm.rangeRestrict_surjective
  obtain ⟨c, hc⟩ := h5 (Fin k) hW.blockPerm.range hPs
  choose rep hrep using fun i => hW.exists_blockIdx_eq hirr i₀ i
  -- the restriction of an element stabilizing `W_{i₀}`
  have hres : ∀ h : G, hW.blockIdx h i₀ = i₀ → ∃ kh ∈ K₁, ∀ v : W i₀,
      ((kh v : W i₀) : V) = (h : V ≃ₗ[F] V) v := fun h hh =>
    ⟨restrictHom H₁ (W i₀) hH₁ ⟨h, hW.mem_inf_of_blockIdx_eq h hh⟩, ⟨_, rfl⟩,
      fun v => restrictHom_apply hH₁ _ v⟩
  refine ⟨_, hW.isBaseLin_sum rep hrep x₁.2 y₁.2 ?_ ?_ (fun i => ((c i : ℕ) : F)) ?_⟩
  · intro h hh hx hy v hv
    obtain ⟨kh, hkh, hkv⟩ := hres h hh
    have h1 : kh = 1 := hxy.1 kh hkh fun i => by
      fin_cases i
      · exact Subtype.ext ((hkv x₁).trans hx)
      · exact Subtype.ext ((hkv y₁).trans hy)
    have := hkv ⟨v, hv⟩
    rw [h1] at this
    exact this.symm
  · intro h hh hx δ hy
    obtain ⟨kh, hkh, hkv⟩ := hres h hh
    obtain ⟨l, hl⟩ := hxy.2.2 kh hkh ⟨1, Subtype.ext (by rw [hkv, hx, one_smul])⟩ (by
      have : kh y₁ = y₁ + δ • x₁ := Subtype.ext (by rw [hkv, hy]; rfl)
      rw [this]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    have hx0 : (x₁ : V) ≠ 0 := fun h0 => hxy.2.1 (Subtype.ext h0)
    have hly : (h : V ≃ₗ[F] V) y₁ = l • (y₁ : V) := by rw [← hkv, hl]; rfl
    have e1 : l • (y₁ : V) = y₁ + δ • x₁ := hly.symm.trans hy
    have e2 : l • (l • (y₁ : V)) = l • (y₁ : V) + δ • (x₁ : V) := by
      have := congrArg (h : V ≃ₗ[F] V) e1
      rwa [map_smul, map_add, map_smul, hly, hx] at this
    have e3 : ((l - 1) * (l - 1)) • (y₁ : V) = 0 := by
      linear_combination (norm := module) e2 - e1
    have e4 : δ • (x₁ : V) = (l - 1) • (y₁ : V) := by
      rw [sub_smul, one_smul, e1]
      abel
    rcases smul_eq_zero.mp e3 with h0 | h0
    · have hl1 : l - 1 = 0 := mul_self_eq_zero.mp h0
      rw [hl1, zero_smul] at e4
      exact (smul_eq_zero.mp e4).resolve_right hx0
    · rw [h0, smul_zero] at e4
      exact (smul_eq_zero.mp e4).resolve_right hx0
  · intro g hg i
    have h1 : hW.blockPerm g = 1 := by
      refine hc _ ⟨g, rfl⟩ fun j => ?_
      rw [Equiv.Perm.smul_def, hW.blockPerm_apply]
      exact natCast_fin_five_injective hp (hg j)
    rw [← hW.blockPerm_apply, h1]
    rfl

end ImprimitiveStep

end ShortestVectorLIP.HM16
