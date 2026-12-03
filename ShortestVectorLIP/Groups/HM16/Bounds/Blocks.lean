import ShortestVectorLIP.Groups.HM16.Interfaces

/-!
# [HM16] for solvable groups: block decompositions of linear groups (M5, workstream WS2)

Let `V = W₀ ⊕ ⋯ ⊕ W_{k-1}` with nonzero summands permuted by `G ≤ GL(V)` (a system of
imprimitivity, or a decomposition into invariant irreducible summands). This file proves the
order bound behind [MW93, proof of Theorem 3.5, Steps 1–2]:

* `G` permutes the indices (`IsBlockFamily.blockPerm : G →* Perm (Fin k)`);
* the kernel embeds into `∏ᵢ Hᵢ`, where `Hᵢ ≤ GL(Wᵢ)` is the group induced on `Wᵢ` by its
  stabilizer, so `|G| ≤ (∏ᵢ |Hᵢ|) · |blockPerm(G)|` (`IsBlockFamily.card_le`);
* `|V| = ∏ᵢ |Wᵢ|` (`IsBlockFamily.card_eq_prod`);
* if `G` is irreducible, each `Hᵢ` is irreducible (`IsBlockFamily.isIrreducibleLin_blockGroup`;
  the standard argument: for `0 < U < Wᵢ` invariant under the stabilizer, `∑_g gU` is
  `G`-invariant and meets `Wᵢ` in `U`).

## References

* [MW93] O. Manz and T. R. Wolf, *Representations of Solvable Groups*, LMS Lecture Note Series
  185, Cambridge University Press, 1993 (Theorem 3.5).
-/

namespace ShortestVectorLIP.HM16

section Blocks

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- `W₀, …, W_{k-1}` are nonzero independent subspaces spanning `V` and permuted by `G`. -/
structure IsBlockFamily (G : Subgroup (V ≃ₗ[F] V)) {k : ℕ} (W : Fin k → Submodule F V) :
    Prop where
  ne_bot : ∀ i, W i ≠ ⊥
  indep : iSupIndep W
  sup_eq : ⨆ i, W i = ⊤
  perm : ∀ g ∈ G, ∀ i, ∃ j, (W i).map (g : V →ₗ[F] V) = W j

variable {G : Subgroup (V ≃ₗ[F] V)} {k : ℕ} {W : Fin k → Submodule F V}

theorem IsImprimitivitySystem.isBlockFamily (h : IsImprimitivitySystem G W) :
    IsBlockFamily G W :=
  ⟨h.ne_bot, h.indep, h.sup_eq, h.perm⟩

/-- `map (g h) U = map g (map h U)`. -/
theorem submodule_map_mul_ws2 (g h : V ≃ₗ[F] V) (U : Submodule F V) :
    U.map ((g * h : V ≃ₗ[F] V) : V →ₗ[F] V) =
      (U.map (h : V →ₗ[F] V)).map (g : V →ₗ[F] V) := by
  rw [← Submodule.map_comp]
  rfl

/-- `U` is invariant under `g` iff `map g U = U`, in the finite-dimensional / equality form:
`map g U = U` gives `g v ∈ U ↔ v ∈ U`. -/
theorem mem_iff_of_map_eq_ws2 {g : V ≃ₗ[F] V} {U : Submodule F V}
    (h : U.map (g : V →ₗ[F] V) = U) (v : V) : g v ∈ U ↔ v ∈ U := by
  constructor
  · intro hv
    rw [← h] at hv
    obtain ⟨w, hw, hgw⟩ := hv
    have : w = v := g.injective hgw
    rwa [← this]
  · intro hv
    rw [← h]
    exact ⟨v, hv, rfl⟩

namespace IsBlockFamily

variable (hW : IsBlockFamily G W)
include hW

theorem eq_of_eq {i j : Fin k} (h : W i = W j) : i = j := by
  by_contra hij
  have := hW.indep.pairwiseDisjoint hij
  rw [Function.onFun, h, disjoint_self] at this
  exact hW.ne_bot j this

/-- The index of the block `g Wᵢ`. -/
noncomputable def idx (g : G) (i : Fin k) : Fin k :=
  (hW.perm g g.2 i).choose

theorem map_eq_idx (g : G) (i : Fin k) :
    (W i).map ((g : V ≃ₗ[F] V) : V →ₗ[F] V) = W (hW.idx g i) :=
  (hW.perm g g.2 i).choose_spec

theorem idx_eq_of_map_eq {g : G} {i j : Fin k}
    (h : (W i).map ((g : V ≃ₗ[F] V) : V →ₗ[F] V) = W j) : hW.idx g i = j :=
  hW.eq_of_eq ((hW.map_eq_idx g i).symm.trans h)

theorem idx_mul (g h : G) (i : Fin k) : hW.idx (g * h) i = hW.idx g (hW.idx h i) := by
  apply hW.idx_eq_of_map_eq
  rw [Subgroup.coe_mul, submodule_map_mul_ws2, hW.map_eq_idx h, hW.map_eq_idx g]

theorem idx_one (i : Fin k) : hW.idx 1 i = i := by
  apply hW.idx_eq_of_map_eq
  rw [Subgroup.coe_one]
  exact Submodule.map_id _

/-- **The permutation of the blocks** induced by `G`. -/
noncomputable def blockPerm : G →* Equiv.Perm (Fin k) where
  toFun g :=
    { toFun := hW.idx g
      invFun := hW.idx g⁻¹
      left_inv := fun i => by rw [← hW.idx_mul, inv_mul_cancel, hW.idx_one]
      right_inv := fun i => by rw [← hW.idx_mul, mul_inv_cancel, hW.idx_one] }
  map_one' := Equiv.ext fun i => hW.idx_one i
  map_mul' g h := Equiv.ext fun i => hW.idx_mul g h i

theorem blockPerm_apply (g : G) (i : Fin k) : hW.blockPerm g i = hW.idx g i :=
  rfl

theorem map_eq_blockPerm (g : G) (i : Fin k) :
    (W i).map ((g : V ≃ₗ[F] V) : V →ₗ[F] V) = W (hW.blockPerm g i) :=
  hW.map_eq_idx g i

omit hW in
/-- The stabilizer of `Wᵢ` in `G`. -/
def blockStab (G : Subgroup (V ≃ₗ[F] V)) (W : Fin k → Submodule F V) (i : Fin k) :
    Subgroup (V ≃ₗ[F] V) :=
  G ⊓ submoduleStabilizer (W i)

omit hW in
theorem isInvariantLin_blockStab (i : Fin k) : IsInvariantLin (blockStab G W i) (W i) :=
  fun _ hg v hv => (hg.2 v).mpr hv

omit hW in
/-- **The group induced on `Wᵢ`** by its stabilizer. -/
noncomputable def blockGroup (G : Subgroup (V ≃ₗ[F] V)) (W : Fin k → Submodule F V)
    (i : Fin k) : Subgroup (W i ≃ₗ[F] W i) :=
  restrictGroup (blockStab G W i) (W i) (isInvariantLin_blockStab i)

theorem mem_blockStab_of_blockPerm {g : G} {i : Fin k} (h : hW.blockPerm g i = i) :
    (g : V ≃ₗ[F] V) ∈ blockStab G W i := by
  refine ⟨g.2, fun v => mem_iff_of_map_eq_ws2 ?_ v⟩
  rw [hW.map_eq_blockPerm, h]

/-- **`|V| = ∏ |Wᵢ|`.** -/
theorem card_eq_prod : Nat.card V = ∏ i, Nat.card (W i) := by
  classical
  have hint : DirectSum.IsInternal W :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hW.indep hW.sup_eq
  rw [← Nat.card_congr (Equiv.ofBijective _ hint)]
  exact (Nat.card_congr (DFinsupp.equivFunOnFintype : (Π₀ i, W i) ≃ _)).trans Nat.card_pi

/-- A block is smaller than `V` when there are at least two blocks. -/
theorem card_lt [Finite V] (hk : 2 ≤ k) (i : Fin k) : Nat.card (W i) < Nat.card V := by
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
    by_cases h : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; exact fun h' => by simp [Fin.ext_iff] at h'⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hW.ne_bot j)
  have hxi : x ∉ W i := fun hxi => by
    have hd := hW.indep.pairwiseDisjoint hj
    exact hx0 ((Submodule.disjoint_def.mp hd) x hx hxi)
  exact Finite.card_subtype_lt (p := (· ∈ W i)) hxi

/-- **The order bound** `|G| ≤ (∏ᵢ |Hᵢ|) · |blockPerm(G)|`. -/
theorem card_le [Finite V] :
    Nat.card G ≤ (∏ i, Nat.card (blockGroup G W i)) * Nat.card hW.blockPerm.range := by
  classical
  have hcard : Nat.card G = Nat.card hW.blockPerm.range * Nat.card hW.blockPerm.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup hW.blockPerm.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange hW.blockPerm).toEquiv]
  have hmem : ∀ (g : hW.blockPerm.ker) (i : Fin k),
      ((g : G) : V ≃ₗ[F] V) ∈ blockStab G W i := fun g i => by
    refine hW.mem_blockStab_of_blockPerm ?_
    have := g.2
    rw [MonoidHom.mem_ker] at this
    rw [this, Equiv.Perm.one_apply]
  let φ : hW.blockPerm.ker → ∀ i, blockGroup G W i := fun g i =>
    ⟨restrictHom (blockStab G W i) (W i) (isInvariantLin_blockStab i) ⟨_, hmem g i⟩,
      ⟨_, rfl⟩⟩
  have hφ : Function.Injective φ := by
    intro g g' hgg'
    have heq : ∀ i, ∀ w ∈ W i, ((g : G) : V ≃ₗ[F] V) w = ((g' : G) : V ≃ₗ[F] V) w := by
      intro i w hw
      have := congrArg (fun f : ∀ i, blockGroup G W i =>
        (((f i : W i ≃ₗ[F] W i) ⟨w, hw⟩ : W i) : V)) hgg'
      simpa [φ] using this
    have htop : (⊤ : Submodule F V) ≤ LinearMap.eqLocus
        (((g : G) : V ≃ₗ[F] V) : V →ₗ[F] V) (((g' : G) : V ≃ₗ[F] V) : V →ₗ[F] V) := by
      rw [← hW.sup_eq]
      exact iSup_le fun i w hw => LinearMap.mem_eqLocus.mpr (heq i w hw)
    refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun v => ?_))
    exact LinearMap.mem_eqLocus.mp (htop Submodule.mem_top)
  have : ∀ i, Finite (blockGroup G W i) := fun i =>
    Finite.of_injective (fun g : blockGroup G W i => ((g : W i ≃ₗ[F] W i) : W i → W i))
      fun a b h => Subtype.ext (LinearEquiv.ext (congrFun h))
  have hker : Nat.card hW.blockPerm.ker ≤ ∏ i, Nat.card (blockGroup G W i) := by
    rw [← Nat.card_pi]
    exact Nat.card_le_card_of_injective φ hφ
  rw [hcard, mul_comm]
  exact Nat.mul_le_mul_right _ hker

/-- **The induced groups are irreducible** if `G` is (the argument of Clifford theory: for
`0 < U < Wᵢ` invariant under the stabilizer, `∑_{g ∈ G} gU` is invariant and meets `Wᵢ` in
`U`). -/
theorem isIrreducibleLin_blockGroup (hG : IsIrreducibleLin G) (i : Fin k) :
    IsIrreducibleLin (blockGroup G W i) := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr (hW.ne_bot i), fun U hU => ?_⟩
  set U₀ := U.map (W i).subtype with hU₀
  have hU₀inv : IsInvariantLin (blockStab G W i) U₀ := isInvariantLin_map_subtype _ hU
  have hU₀le : U₀ ≤ W i := Submodule.map_subtype_le (W i) U
  have hinj := Submodule.map_injective_of_injective (W i).injective_subtype
  by_cases hbot : U₀ = ⊥
  · exact Or.inl (hinj (hbot.trans (Submodule.map_bot _).symm))
  refine Or.inr (hinj ?_)
  rw [← hU₀, Submodule.map_subtype_top]
  -- the `G`-span of `U₀`
  let U' : Submodule F V := ⨆ g : G, U₀.map ((g : V ≃ₗ[F] V) : V →ₗ[F] V)
  have hU'inv : IsInvariantLin G U' := by
    intro h hh v hv
    have hle : U'.map ((h : V ≃ₗ[F] V) : V →ₗ[F] V) ≤ U' := by
      rw [Submodule.map_iSup]
      refine iSup_le fun g => ?_
      rw [← submodule_map_mul_ws2]
      exact le_iSup (fun g : G => U₀.map ((g : V ≃ₗ[F] V) : V →ₗ[F] V)) (⟨h, hh⟩ * g)
    exact hle ⟨v, hv, rfl⟩
  have hU'ne : U' ≠ ⊥ := by
    intro h
    apply hbot
    have h1 : U₀.map (((1 : G) : V ≃ₗ[F] V) : V →ₗ[F] V) ≤ U' :=
      le_iSup (fun g : G => U₀.map ((g : V ≃ₗ[F] V) : V →ₗ[F] V)) 1
    have h2 : U₀.map (((1 : G) : V ≃ₗ[F] V) : V →ₗ[F] V) = U₀ := by
      rw [Subgroup.coe_one]
      exact Submodule.map_id _
    rw [h2, h] at h1
    exact eq_bot_iff.mpr h1
  have hU'top : U' = ⊤ := (hG.2 U' hU'inv).resolve_left hU'ne
  -- `U' ≤ U₀ ⊔ ⨆_{j ≠ i} W j`
  have hU'le : U' ≤ U₀ ⊔ ⨆ (j : Fin k) (_ : j ≠ i), W j := by
    refine iSup_le fun g => ?_
    by_cases hgi : hW.blockPerm g i = i
    · refine le_sup_of_le_left ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hU₀inv _ (hW.mem_blockStab_of_blockPerm hgi) u hu
    · refine le_sup_of_le_right ?_
      calc U₀.map ((g : V ≃ₗ[F] V) : V →ₗ[F] V)
          ≤ (W i).map ((g : V ≃ₗ[F] V) : V →ₗ[F] V) := Submodule.map_mono hU₀le
        _ = W (hW.blockPerm g i) := hW.map_eq_blockPerm g i
        _ ≤ ⨆ (j : Fin k) (_ : j ≠ i), W j := le_iSup₂_of_le (hW.blockPerm g i) hgi le_rfl
  have hdisj := iSupIndep_def.mp hW.indep i
  have hX : U₀ ⊔ ⨆ (j : Fin k) (_ : j ≠ i), W j = ⊤ :=
    eq_top_iff.mpr (hU'top.symm.le.trans hU'le)
  refine le_antisymm hU₀le (le_of_eq ?_)
  calc W i = (U₀ ⊔ ⨆ (j : Fin k) (_ : j ≠ i), W j) ⊓ W i := by rw [hX, top_inf_eq]
    _ = U₀ ⊔ (⨆ (j : Fin k) (_ : j ≠ i), W j) ⊓ W i := sup_inf_assoc_of_le _ hU₀le
    _ = U₀ := by rw [inf_comm, hdisj.eq_bot, sup_bot_eq]

omit hW in
/-- The induced groups of a solvable group are solvable. -/
theorem isSolvable_blockGroup [Group.IsSolvable G] (i : Fin k) :
    Group.IsSolvable (blockGroup G W i) := by
  have : Group.IsSolvable (blockStab G W i) :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion inf_le_left)
      (Subgroup.inclusion_injective _)
  exact isSolvable_restrictGroup _

end IsBlockFamily

end Blocks

end ShortestVectorLIP.HM16
