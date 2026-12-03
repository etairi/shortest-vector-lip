import ShortestVectorLIP.Groups.HM16.Bounds.BlockPrimitive

/-!
# [Ser96, Theorem 3.1]: imprimitive solvable linear groups (M5, workstream WS4)

This file proves `seressIrreducible_of : SeressPrimitive P → SeressDistinguishing5 →
SeressIrreducible P`: an irreducible solvable `G ≤ GL(V)` over `𝔽_p` with `P p` has a base of
size `3`. For primitive `G` this is [Ser96, Theorem 2.1] (`SeressPrimitive`). For imprimitive
`G` it is [Ser96, Theorem 3.1], argued directly on the blocks (no wreath product is built):

* Take a system of imprimitivity `V = W₀ ⊕ ⋯ ⊕ W_{k-1}` with the largest number of blocks
  ("non-refinable"). The group `L` induced on `W_{i₀}` by its stabilizer is irreducible
  (`IsBlockFamily.isIrreducibleLin_blockGroup`, WS2) and primitive: a system of imprimitivity
  of `L` would refine the system of `G` (`imp_refine`).
* `L` has five pairwise non-equivalent bases `β₀, …, β₄` of size `3` (`imp_exists_five_bases`):
  given by [Ser96, Theorem 2.1] if its minimal base size is `3`, and otherwise built from a base
  of size `1` or `2` as in [Ser96, proof of Theorem 3.1], cases `v(L) = 1` and `v(L) = 2`.
* The block permutation group `T` is solvable, so by [Ser96, Theorem 1.2]
  (`SeressDistinguishing5`) some colouring `c` of the blocks with `5` colours is preserved only
  by the identity of `T`.
* With `tᵢ ∈ G` mapping `W_{i₀}` onto `Wᵢ`, put `v_j = Σᵢ tᵢ (β_{c(i), j})`. An element fixing
  `v₀, v₁, v₂` permutes the blocks; comparing components (`imp_eq_of_sum_eq`), it maps the
  tuple `β_{c(i)}` (transported to `Wᵢ`) to `β_{c(σ i)}`, so `c ∘ σ = c` by non-equivalence,
  `σ = 1`, and then it fixes the base `β_{c(i)}` of every block, so it is the identity
  (`imp_isBaseLin`).

## References

* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255 (Theorems 1.1, 1.2, 2.1, 3.1).
-/

namespace ShortestVectorLIP.HM16

open Submodule MulAction IsBlockFamily

/-! ## Five pairwise non-equivalent bases of size three -/

section FiveBases

variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U] {L : Subgroup (U ≃ₗ[F] U)}

/-- Equivalent tuples have the same zero entries. -/
theorem imp_zero_iff_of_equiv {k : ℕ} {u w : Fin k → U} (h : AreEquivTuples L u w) (j : Fin k) :
    u j = 0 ↔ w j = 0 := by
  obtain ⟨ℓ, -, hℓ⟩ := h
  rw [← hℓ j, LinearEquiv.map_eq_zero_iff]

/-- If `(0, b)` is a base, some single nonzero vector is a base. -/
theorem imp_single_of_pair_zero [Nontrivial U] {b : U} (h : IsBaseLin L ![0, b]) :
    ∃ c : U, c ≠ 0 ∧ IsBaseLin L ![c] := by
  by_cases hb : b = 0
  · obtain ⟨u, hu⟩ := exists_ne (0 : U)
    refine ⟨u, hu, fun g hg _ => h g hg fun i => ?_⟩
    fin_cases i <;> simp [hb]
  · refine ⟨b, hb, fun g hg hfix => h g hg fun i => ?_⟩
    fin_cases i
    · simp
    · simpa using hfix 0

/-- **Five pairwise non-equivalent bases of size `3`** from the conclusion of [Ser96,
Theorem 2.1] ([Ser96, proof of Theorem 3.1]: the cases `v(L) = 1, 2, 3`). For `v(L) = 1` (a
nonzero `b` with trivial stabilizer) the triples `(b,b,0), (b,0,b), (b,0,0), (0,b,0), (0,0,b)`;
for `v(L) = 2` (a base `(b₁, b₂)`, neither entry a base alone) the triples `(b₁,b₂,b₂),
(b₁,b₂,b₁), (b₁,b₂,0), (b₁,0,b₂), (0,b₂,b₁)`. -/
theorem imp_exists_five_bases [Nontrivial U] (h : SeressConclusion L) :
    ∃ β : Fin 5 → Fin 3 → U, (∀ m, IsBaseLin L (β m)) ∧
      Pairwise fun m m' => ¬ AreEquivTuples L (β m) (β m') := by
  rcases h with ⟨v, hv⟩ | ⟨B, hB, hne⟩
  swap
  · exact ⟨B, hB, hne⟩
  by_cases h1 : ∃ b : U, b ≠ 0 ∧ IsBaseLin L ![b]
  · -- `v(L) = 1`
    obtain ⟨b, hb0, hb⟩ := h1
    refine ⟨![![b, b, 0], ![b, 0, b], ![b, 0, 0], ![0, b, 0], ![0, 0, b]], fun m => ?_, ?_⟩
    · fin_cases m
      · exact hb.of_forall_exists _ fun i => ⟨0, by fin_cases i; rfl⟩
      · exact hb.of_forall_exists _ fun i => ⟨0, by fin_cases i; rfl⟩
      · exact hb.of_forall_exists _ fun i => ⟨0, by fin_cases i; rfl⟩
      · exact hb.of_forall_exists _ fun i => ⟨1, by fin_cases i; rfl⟩
      · exact hb.of_forall_exists _ fun i => ⟨2, by fin_cases i; rfl⟩
    · intro m m' hmm' hequiv
      have h0 := imp_zero_iff_of_equiv hequiv 0
      have h1 := imp_zero_iff_of_equiv hequiv 1
      have h2 := imp_zero_iff_of_equiv hequiv 2
      clear hequiv hv hb
      fin_cases m <;> fin_cases m' <;> first
        | exact absurd rfl hmm'
        | simp [hb0] at h0 h1 h2
  · -- `v(L) = 2`
    push Not at h1
    set b₁ := v 0
    set b₂ := v 1
    have hv' : IsBaseLin L ![b₁, b₂] := hv.of_forall_exists _ fun i => ⟨i, by fin_cases i <;> rfl⟩
    have hb₁ : b₁ ≠ 0 := by
      intro h0
      obtain ⟨c, hc0, hc⟩ := imp_single_of_pair_zero (h0 ▸ hv' : IsBaseLin L ![0, b₂])
      exact h1 c hc0 hc
    have hb₂ : b₂ ≠ 0 := by
      intro h0
      have : IsBaseLin L ![0, b₁] :=
        hv'.of_forall_exists _ fun i => by fin_cases i; exacts [⟨1, rfl⟩, ⟨0, h0.symm⟩]
      obtain ⟨c, hc0, hc⟩ := imp_single_of_pair_zero this
      exact h1 c hc0 hc
    have hb₁₂ : b₁ ≠ b₂ := by
      intro he
      exact h1 b₁ hb₁ (hv'.of_forall_exists _ fun i => by fin_cases i; exacts [⟨0, rfl⟩, ⟨0, he⟩])
    refine ⟨![![b₁, b₂, b₂], ![b₁, b₂, b₁], ![b₁, b₂, 0], ![b₁, 0, b₂], ![0, b₂, b₁]],
      fun m => ?_, ?_⟩
    · fin_cases m
      · exact hv'.of_forall_exists _ fun i => by fin_cases i; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
      · exact hv'.of_forall_exists _ fun i => by fin_cases i; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
      · exact hv'.of_forall_exists _ fun i => by fin_cases i; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
      · exact hv'.of_forall_exists _ fun i => by fin_cases i; exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
      · exact hv'.of_forall_exists _ fun i => by fin_cases i; exacts [⟨2, rfl⟩, ⟨1, rfl⟩]
    · intro m m' hmm' hequiv
      obtain ⟨ℓ, hℓ, hmap⟩ := id hequiv
      have h0 := imp_zero_iff_of_equiv hequiv 0
      have h1' := imp_zero_iff_of_equiv hequiv 1
      have h2 := imp_zero_iff_of_equiv hequiv 2
      have hℓ1 : (ℓ b₁ = b₁ ∧ ℓ b₂ = b₂) → ℓ = 1 := fun ⟨e1, e2⟩ =>
        hv' ℓ hℓ fun i => by fin_cases i; exacts [e1, e2]
      have hm0 := hmap 0
      have hm1 := hmap 1
      have hm2 := hmap 2
      clear hequiv hmap hv hv'
      fin_cases m <;> fin_cases m' <;> first
        | exact absurd rfl hmm'
        | (simp [hb₁, hb₂] at h0 h1' h2; done)
        | (simp at hm0 hm1 hm2
           have := hℓ1 ⟨hm0, hm1⟩
           subst this
           simp at hm2
           first | exact hb₁₂ hm2.symm | exact hb₁₂ hm2)

end FiveBases

/-! ## Direct sums -/

section DirectSum

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **Uniqueness of components** in an independent family of subspaces. -/
theorem imp_eq_of_sum_eq {k : ℕ} {W : Fin k → Submodule F V} (hind : iSupIndep W)
    {x y : Fin k → V} (hx : ∀ i, x i ∈ W i) (hy : ∀ i, y i ∈ W i) (h : ∑ i, x i = ∑ i, y i) :
    x = y := by
  classical
  funext i
  set z : Fin k → V := fun j => x j - y j
  have hz : ∀ j, z j ∈ W j := fun j => (W j).sub_mem (hx j) (hy j)
  have hsum : ∑ j, z j = 0 := by simp only [z, Finset.sum_sub_distrib, h, sub_self]
  have hzi : z i = -∑ j ∈ Finset.univ.erase i, z j := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum]
  have hmem : z i ∈ W i ⊓ ⨆ (j : Fin k) (_ : j ≠ i), W j := by
    refine ⟨hz i, ?_⟩
    rw [hzi]
    refine neg_mem (sum_mem fun j hj => ?_)
    have hle : W j ≤ ⨆ (j' : Fin k) (_ : j' ≠ i), W j' :=
      le_iSup₂_of_le j (Finset.ne_of_mem_erase hj) le_rfl
    exact hle (hz j)
  rw [(iSupIndep_def.mp hind i).eq_bot, mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- Two linear maps agreeing on every summand of a spanning family agree. -/
theorem imp_eq_one_of_forall {k : ℕ} {W : Fin k → Submodule F V} (hsup : ⨆ i, W i = ⊤)
    {g : V ≃ₗ[F] V} (h : ∀ i, ∀ x ∈ W i, g x = x) : g = 1 := by
  refine LinearEquiv.ext fun x => ?_
  have hx : x ∈ ⨆ i, W i := by rw [hsup]; exact mem_top
  refine iSup_induction W (motive := fun x => g x = x) hx h (map_zero g) ?_
  intro a b ha hb
  rw [map_add, ha, hb]

end DirectSum

/-! ## Refining a system of imprimitivity -/

section Refine

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {G : Subgroup (V ≃ₗ[F] V)}
  {k : ℕ} {W : Fin k → Submodule F V}

/-- An injective linear map preserves disjointness. -/
theorem imp_disjoint_map {V' : Type*} [AddCommGroup V'] [Module F V'] {f : V' →ₗ[F] V}
    (hf : Function.Injective f) {p q : Submodule F V'} (h : Disjoint p q) :
    Disjoint (p.map f) (q.map f) := by
  rw [disjoint_def] at h ⊢
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  have : b = a := hf hab
  subst this
  rw [h b ha hb, map_zero]

/-- A transversal: elements `tᵢ ∈ G` mapping the block `W_{i₀}` onto `Wᵢ` (the block action of
an irreducible group is transitive, WS2). -/
theorem imp_exists_transversal (hS : IsImprimitivitySystem G W) (hG : IsIrreducibleLin G)
    (i₀ : Fin k) : ∃ t : Fin k → G, ∀ i, hS.isBlockFamily.blockPerm (t i) i₀ = i := by
  have htr := hS.isBlockFamily.isPretransitive_range hG
  have : ∀ i, ∃ g : G, hS.isBlockFamily.blockPerm g i₀ = i := fun i => by
    obtain ⟨⟨s, g, rfl⟩, hs⟩ := exists_smul_eq hS.isBlockFamily.blockPerm.range i₀ i
    exact ⟨g, hs⟩
  choose t ht using this
  exact ⟨t, ht⟩

/-- `map h (map ι Y) = map ι (map ℓ Y)` for the restriction `ℓ` of `h` to an invariant block. -/
theorem imp_map_restrict {G' : Subgroup (V ≃ₗ[F] V)} {B : Submodule F V} (hB : IsInvariantLin G' B)
    (h : G') (Y : Submodule F B) :
    (Y.map B.subtype).map ((h : V ≃ₗ[F] V) : V →ₗ[F] V) =
      ((Y.map ((restrictHom G' B hB h : B ≃ₗ[F] B) : B →ₗ[F] B)).map B.subtype) := by
  rw [← map_comp, ← map_comp]
  congr 1

/-- **Refinement** ([Ser96, proof of Theorem 3.1], "non-refinable decomposition"): if the group
induced on a block has a system of imprimitivity with `m` blocks, then `G` has one with `k m`
blocks. -/
theorem imp_refine (hS : IsImprimitivitySystem G W) (hG : IsIrreducibleLin G) (i₀ : Fin k)
    {m : ℕ} {Y : Fin m → Submodule F (W i₀)}
    (hY : IsImprimitivitySystem (blockGroup G W i₀) Y) :
    ∃ Z : Fin (k * m) → Submodule F V, IsImprimitivitySystem G Z := by
  set hW := hS.isBlockFamily
  obtain ⟨t, ht⟩ := imp_exists_transversal hS hG i₀
  have htW : ∀ i, (W i₀).map ((t i : V ≃ₗ[F] V) : V →ₗ[F] V) = W i := fun i => by
    rw [hW.map_eq_blockPerm, ht]
  let Z₂ : Fin k × Fin m → Submodule F V := fun p =>
    ((Y p.2).map (W i₀).subtype).map ((t p.1 : V ≃ₗ[F] V) : V →ₗ[F] V)
  have hZle : ∀ i j, Z₂ (i, j) ≤ W i := fun i j => by
    rw [← htW i]
    exact map_mono (map_subtype_le _ _)
  have hsupY : ⨆ j, (Y j).map (W i₀).subtype = W i₀ := by
    rw [← Submodule.map_iSup, hY.sup_eq, map_subtype_top]
  have hsupi : ∀ i, ⨆ j, Z₂ (i, j) = W i := fun i => by
    simp only [Z₂]
    rw [← Submodule.map_iSup, hsupY, htW]
  have hinj : ∀ i, Function.Injective (((t i : V ≃ₗ[F] V) : V →ₗ[F] V).comp (W i₀).subtype) :=
    fun i => (t i : V ≃ₗ[F] V).injective.comp (W i₀).injective_subtype
  have hZ₂ : ∀ p, Z₂ p = (Y p.2).map (((t p.1 : V ≃ₗ[F] V) : V →ₗ[F] V).comp (W i₀).subtype) :=
    fun p => (map_comp _ _ _).symm
  -- independence of the refined family
  have hind : iSupIndep Z₂ := by
    rw [iSupIndep_def]
    rintro ⟨i, j⟩
    set A := ⨆ (j' : Fin m) (_ : j' ≠ j), Z₂ (i, j')
    set B := ⨆ (i' : Fin k) (_ : i' ≠ i), W i'
    have hle : ⨆ (q : Fin k × Fin m) (_ : q ≠ (i, j)), Z₂ q ≤ A ⊔ B := by
      refine iSup₂_le fun q hq => ?_
      obtain ⟨i', j'⟩ := q
      by_cases hi : i' = i
      · subst hi
        exact le_sup_of_le_left (le_iSup₂_of_le j' (fun h => hq (by rw [h])) le_rfl)
      · exact le_sup_of_le_right (le_iSup₂_of_le i' hi (hZle i' j'))
    have h1 : Disjoint (Z₂ (i, j)) A := by
      have hA : A = (⨆ (j' : Fin m) (_ : j' ≠ j), Y j').map
          (((t i : V ≃ₗ[F] V) : V →ₗ[F] V).comp (W i₀).subtype) := by
        simp only [A, hZ₂, Submodule.map_iSup]
      rw [hA, hZ₂]
      exact imp_disjoint_map (hinj i) (iSupIndep_def.mp hY.indep j)
    have h2 : Disjoint (Z₂ (i, j) ⊔ A) B := by
      refine (iSupIndep_def.mp hS.indep i).mono_left (sup_le (hZle i j) ?_)
      exact iSup₂_le fun j' _ => hZle i j'
    exact (h1.disjoint_sup_right_of_disjoint_sup_left h2).mono_right hle
  refine ⟨fun n => Z₂ (finProdFinEquiv.symm n), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact le_trans hS.two_le (Nat.le_mul_of_pos_right k (by have := hY.two_le; omega))
  · intro n h
    rw [hZ₂] at h
    apply hY.ne_bot (finProdFinEquiv.symm n).2
    exact map_injective_of_injective (hinj _) (h.trans (Submodule.map_bot _).symm)
  · exact hind.comp finProdFinEquiv.symm.injective
  · rw [Equiv.iSup_comp (g := Z₂) finProdFinEquiv.symm, iSup_prod]
    simp only [hsupi]
    exact hS.sup_eq
  · intro g hg n
    set i := (finProdFinEquiv.symm n).1
    set j := (finProdFinEquiv.symm n).2
    set i' := hW.blockPerm ⟨g, hg⟩ i
    set h : G := (t i')⁻¹ * ⟨g, hg⟩ * t i with hh
    have hhi : hW.blockPerm h i₀ = i₀ := by
      rw [hh, map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht,
        Equiv.Perm.inv_eq_iff_eq, ht]
    have hstab := hW.mem_blockStab_of_blockPerm hhi
    set ℓ := restrictHom (blockStab G W i₀) (W i₀) (isInvariantLin_blockStab i₀) ⟨_, hstab⟩
    obtain ⟨j', hj'⟩ := hY.perm ℓ ⟨_, rfl⟩ j
    refine ⟨finProdFinEquiv (i', j'), ?_⟩
    simp only [Equiv.symm_apply_apply, Z₂]
    have hg : g * (t i : V ≃ₗ[F] V) = (t i' : V ≃ₗ[F] V) * ((h : G) : V ≃ₗ[F] V) := by
      rw [hh, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [← submodule_map_mul_ws2, hg, submodule_map_mul_ws2]
    congr 1
    rw [imp_map_restrict (isInvariantLin_blockStab i₀) ⟨_, hstab⟩ (Y j)]
    exact congrArg (map (W i₀).subtype) hj'

/-- The number of blocks is at most the dimension. -/
theorem imp_card_le_finrank [FiniteDimensional F V] (hS : IsImprimitivitySystem G W) :
    k ≤ Module.finrank F V := by
  classical
  have := hS.indep.subtype_ne_bot_le_finrank
  rwa [Fintype.card_subtype, Finset.filter_true_of_mem fun i _ => hS.ne_bot i,
    Finset.card_univ, Fintype.card_fin] at this

/-- **A non-refinable system of imprimitivity** ([Ser96, proof of Theorem 3.1]): an irreducible
imprimitive group has a system of imprimitivity whose block group is primitive (take the most
blocks). -/
theorem imp_exists_primitive_block [FiniteDimensional F V] (hG : IsIrreducibleLin G)
    (hnp : ¬ IsPrimitiveLin G) :
    ∃ (k : ℕ) (W : Fin k → Submodule F V) (_ : IsImprimitivitySystem G W) (i₀ : Fin k),
      IsPrimitiveLin (blockGroup G W i₀) := by
  classical
  have hex : ∃ k, ∃ W : Fin k → Submodule F V, IsImprimitivitySystem G W := by
    by_contra h
    push Not at h
    exact hnp ⟨hG, fun k W hW => h k W hW⟩
  let P : ℕ → Prop := fun k => ∃ W : Fin k → Submodule F V, IsImprimitivitySystem G W
  obtain ⟨k₀, W₀, hW₀⟩ := hex
  have hPK : P (Nat.findGreatest P (Module.finrank F V)) :=
    Nat.findGreatest_spec (P := P) (imp_card_le_finrank hW₀) ⟨W₀, hW₀⟩
  obtain ⟨W, hS⟩ := hPK
  have hk := hS.two_le
  refine ⟨_, W, hS, ⟨0, by omega⟩, hS.isBlockFamily.isIrreducibleLin_blockGroup hG _,
    fun m Y hY => ?_⟩
  obtain ⟨Z, hZ⟩ := imp_refine hS hG _ hY
  have hm := hY.two_le
  exact Nat.findGreatest_is_greatest (P := P) (by nlinarith) (imp_card_le_finrank hZ) ⟨Z, hZ⟩

end Refine

/-! ## The base -/

section Base

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {G : Subgroup (V ≃ₗ[F] V)}
  {k : ℕ} {W : Fin k → Submodule F V}

/-- **[Ser96, proof of Theorem 3.1]**: from five pairwise non-equivalent bases `β` of the block
group on `W_{i₀}` and a colouring `c` of the blocks with `5` colours preserved only by the
identity of the block permutation group, `v_j = Σᵢ tᵢ (β_{c(i), j})` is a base of `G`. -/
theorem imp_isBaseLin (hS : IsImprimitivitySystem G W) {i₀ : Fin k} (t : Fin k → G)
    (ht : ∀ i, hS.isBlockFamily.blockPerm (t i) i₀ = i) (β : Fin 5 → Fin 3 → W i₀)
    (hβ : ∀ m, IsBaseLin (blockGroup G W i₀) (β m))
    (hne : Pairwise fun m m' => ¬ AreEquivTuples (blockGroup G W i₀) (β m) (β m'))
    (c : Fin k → Fin 5)
    (hc : ∀ σ ∈ hS.isBlockFamily.blockPerm.range, (∀ i, c (σ • i) = c i) → σ = 1) :
    IsBaseLin G fun j => ∑ i, (t i : V ≃ₗ[F] V) (β (c i) j : V) := by
  intro g hg hfix
  set hW := hS.isBlockFamily
  set σ := hW.blockPerm ⟨g, hg⟩ with hσ
  have htW : ∀ i, (W i₀).map ((t i : V ≃ₗ[F] V) : V →ₗ[F] V) = W i := fun i => by
    rw [hW.map_eq_blockPerm, ht]
  have hmemt : ∀ i (x : W i₀), (t i : V ≃ₗ[F] V) (x : V) ∈ W i := fun i x => by
    rw [← htW i]
    exact mem_map_of_mem x.2
  have hmemg : ∀ i (y : V), y ∈ W i → g y ∈ W (σ i) := fun i y hy => by
    rw [hσ, ← hW.map_eq_blockPerm ⟨g, hg⟩ i]
    exact mem_map_of_mem hy
  -- Comparing components: `g tᵢ β_{c(i)} = t_{σ i} β_{c(σ i)}`.
  have hcomp : ∀ i j, g ((t i : V ≃ₗ[F] V) (β (c i) j : V)) =
      (t (σ i) : V ≃ₗ[F] V) (β (c (σ i)) j : V) := by
    intro i j
    have hsum : ∑ i', g ((t (σ.symm i') : V ≃ₗ[F] V) (β (c (σ.symm i')) j : V)) =
        ∑ i', (t i' : V ≃ₗ[F] V) (β (c i') j : V) := by
      rw [Equiv.sum_comp σ.symm (fun i' => g ((t i' : V ≃ₗ[F] V) (β (c i') j : V))),
        ← map_sum]
      exact hfix j
    have hx : ∀ i', g ((t (σ.symm i') : V ≃ₗ[F] V) (β (c (σ.symm i')) j : V)) ∈ W i' :=
      fun i' => by
        have := hmemg _ _ (hmemt (σ.symm i') (β (c (σ.symm i')) j))
        rwa [Equiv.apply_symm_apply] at this
    have := congrFun (imp_eq_of_sum_eq hS.indep hx (fun i' => hmemt i' _) hsum) (σ i)
    simpa only [Equiv.symm_apply_apply] using this
  -- The element `hᵢ = t_{σ i}⁻¹ g tᵢ` stabilizes `W_{i₀}`.
  have hstab : ∀ i, (((t (σ i))⁻¹ * ⟨g, hg⟩ * t i : G) : V ≃ₗ[F] V) ∈ blockStab G W i₀ := by
    intro i
    refine hW.mem_blockStab_of_blockPerm ?_
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht,
      Equiv.Perm.inv_eq_iff_eq, ht]
  have hrestr : ∀ i j, restrictHom (blockStab G W i₀) (W i₀) (isInvariantLin_blockStab i₀)
      ⟨_, hstab i⟩ (β (c i) j) = β (c (σ i)) j := by
    intro i j
    refine Subtype.ext ?_
    rw [restrictHom_apply]
    change (t (σ i) : V ≃ₗ[F] V)⁻¹ (g ((t i : V ≃ₗ[F] V) (β (c i) j : V))) = _
    rw [hcomp i j]
    exact (t (σ i) : V ≃ₗ[F] V).symm_apply_apply _
  -- Non-equivalence: `c ∘ σ = c`, so `σ = 1`.
  have hcσ : ∀ i, c (σ i) = c i := by
    intro i
    by_contra hne'
    exact hne (Ne.symm hne') ⟨_, ⟨⟨_, hstab i⟩, rfl⟩, hrestr i⟩
  have hσ1 : σ = 1 := hc σ ⟨⟨g, hg⟩, rfl⟩ fun i => hcσ i
  have hσi : ∀ i, σ i = i := fun i => by rw [hσ1, Equiv.Perm.one_apply]
  -- Then `hᵢ` fixes the base `β_{c(i)}`, so `g` is trivial on every block.
  refine imp_eq_one_of_forall hS.sup_eq fun i x hx => ?_
  have hℓ := hβ (c i) _ ⟨⟨_, hstab i⟩, rfl⟩ fun j => by
    rw [hrestr i j, hσi]
  rw [restrictHom_eq_one_iff] at hℓ
  rw [← htW i] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have h1 := hℓ y hy
  change (t (σ i) : V ≃ₗ[F] V)⁻¹ (g ((t i : V ≃ₗ[F] V) y)) = y at h1
  rw [hσi] at h1
  have h2 := congrArg (t i : V ≃ₗ[F] V) h1
  change (t i : V ≃ₗ[F] V) ((t i : V ≃ₗ[F] V).symm (g ((t i : V ≃ₗ[F] V) y))) = _ at h2
  rw [LinearEquiv.apply_symm_apply] at h2
  exact h2

end Base

/-! ## [Ser96, Theorem 1.1] in linear form -/

/-- **[Ser96, Theorems 1.1 and 3.1]** (`SeressIrreducible P`), from [Ser96, Theorem 2.1]
(`SeressPrimitive P`) and [Ser96, Theorem 1.2] (`SeressDistinguishing5`): an irreducible
solvable subgroup of `GL(V)` over `𝔽_p`, `P p`, has a base of size `3`. -/
theorem seressIrreducible_of {P : ℕ → Prop} (hP : SeressPrimitive P)
    (h5 : SeressDistinguishing5) : SeressIrreducible P := by
  intro p _ hp V _ _ _ G hG hirr
  by_cases hprim : IsPrimitiveLin G
  · exact (hP p hp V G hG hprim).exists_isBaseLin_three
  obtain ⟨k, W, hS, i₀, hLprim⟩ := imp_exists_primitive_block hirr hprim
  have hLsolv : Group.IsSolvable (blockGroup G W i₀) := isSolvable_blockGroup i₀
  have hSC := hP p hp (W i₀) (blockGroup G W i₀) hLsolv hLprim
  have : Nontrivial (W i₀) := Submodule.nontrivial_iff_ne_bot.mpr (hS.ne_bot i₀)
  obtain ⟨β, hβ, hne⟩ := imp_exists_five_bases hSC
  have hT : Group.IsSolvable hS.isBlockFamily.blockPerm.range :=
    Group.isSolvable_of_surjective hS.isBlockFamily.blockPerm.rangeRestrict_surjective
  obtain ⟨c, hc⟩ := h5 (Fin k) hS.isBlockFamily.blockPerm.range hT
  obtain ⟨t, ht⟩ := imp_exists_transversal hS hirr i₀
  exact ⟨_, imp_isBaseLin hS t ht β hβ hne c hc⟩

end ShortestVectorLIP.HM16
