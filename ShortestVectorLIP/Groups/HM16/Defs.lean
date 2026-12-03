import Mathlib
import ShortestVectorLIP.Cited.Structural

/-!
# [HM16] for solvable groups: shared definitions (M5, workstream WS0)

This file fixes the notions in which milestone M5 (a proof of [HM16, Theorem 1.1] for solvable
groups, replacing the cited `HalasiMaroti`) is stated; see `docs/notes/M5-plan.md`, §3.0.
Linear groups are subgroups `G : Subgroup (V ≃ₗ[F] V)` for a field `F` (finite where needed)
and an `F`-vector space `V`. The definitions are generic in `F`.

## Definitions

* `IsInvariantLin G W`: `g W ⊆ W` for all `g ∈ G`.
* `IsIrreducibleLin G`: `V ≠ 0` and the only invariant subspaces are `0` and `V`.
* `IsCompletelyReducibleLin G`: every invariant subspace has an invariant complement ([HM16]:
  "acting completely reducibly").
* `IsIrreducibleSubspace G W`: `W` is a minimal nonzero invariant subspace.
* `IsImprimitivitySystem G W`: `V = W₀ ⊕ ⋯ ⊕ W_{k-1}` with `k ≥ 2` nonzero summands permuted
  by `G`; `IsPrimitiveLin G`: irreducible and without such a system ([Ser96, §2]).
* `IsBaseLin G v` (trivial pointwise stabilizer) and `IsStrongBaseLin G v` (every element
  fixing each line `⟨vᵢ⟩` is a scalar), as in [HM16, §1]; `AreEquivTuples G u w` (some
  `g ∈ G` maps `u` to `w` entrywise; [Ser96, §2], "non-equivalent bases").
* `SeressConclusion G`: the conclusion of [Ser96, Theorem 2.1] (a base of size `2`, or five
  pairwise non-equivalent bases of size `3`).
* `IsMaxSolvablePrimitive G`: primitive, solvable, and maximal among solvable subgroups
  ([Ser96, Lemma 2.2]: "maximal solvable primitive group").
* `fixedSpace g`, `scalarSubgroup F V` (the scalars `Z`), `submoduleStabilizer W`.
* `restrictHom G W hW : G →* (W ≃ₗ[F] W)` and `restrictGroup G W hW` (its image), the action
  of `G` on an invariant subspace.
* `glEquiv ι R : GL ι R ≃* ((ι → R) ≃ₗ[R] (ι → R))` and `mapGL G`, the transport from the
  matrix groups of `Cited/Structural.lean` (`IsBaseGL`, `IsStrongBaseGL`,
  `IsCompletelyReducibleGL`).

## Main results

* Monotonicity: `IsBaseLin.mono`, `IsStrongBaseLin.mono`, `SeressConclusion.mono`,
  `IsIrreducibleLin.mono`, `IsPrimitiveLin.mono`.
* `SeressConclusion.exists_isBaseLin_three`, `isStrongBaseLin_of_isBaseLin_zmod_two`,
  `IsStrongBaseLin.isBaseLin`.
* Scalars: `isInvariantLin_sup_scalarSubgroup_iff`, `isCompletelyReducibleLin_sup_scalarSubgroup`,
  `isSolvable_sup_scalarSubgroup` (`GZ` is solvable and completely reducible with `G`).
* Conjugation: `conjEquiv e` for `e : V ≃ₗ[F] V'`, `SeressConclusion.map_conjEquiv`,
  `SeressConclusion.map_conj` (`SeressConclusion N → SeressConclusion (h N h⁻¹)`).
* `exists_maxSolvable_le`, `exists_isMaxSolvablePrimitive_le` (finite `F`, finite dimension).
* Complete reducibility: `IsCompletelyReducibleLin.exists_compl_of_le` (complements inside an
  invariant subspace), `IsCompletelyReducibleLin.restrict` (to an invariant subspace),
  `IsIrreducibleLin.isCompletelyReducibleLin`, `IsCompletelyReducibleLin.exists_decomposition`
  (a direct sum of irreducible invariant subspaces).
* Restriction: `IsIrreducibleSubspace.isIrreducibleLin_restrictGroup` and its converse
  `isIrreducibleSubspace_of_isIrreducibleLin_restrictGroup`, `isSolvable_restrictGroup`,
  `restrictHom_eq_one_iff`.
* Transport: `isBaseGL_iff_isBaseLin`, `isStrongBaseGL_iff_isStrongBaseLin`,
  `isCompletelyReducibleGL_iff`, `isSolvable_mapGL_iff`.

## References

* [HM16] Z. Halasi and A. Maróti, *The minimal base size for a p-solvable linear group*, Proc.
  Amer. Math. Soc. 144 (2016), 3231–3242; arXiv:1310.5454v3.
* [Ser96] Á. Seress, *The minimal base size of primitive solvable permutation groups*, J. London
  Math. Soc. (2) 53 (1996), 243–255.
-/

namespace ShortestVectorLIP.HM16

open Matrix

section Defs

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- `W` is invariant under the linear group `G`. -/
def IsInvariantLin (G : Subgroup (V ≃ₗ[F] V)) (W : Submodule F V) : Prop :=
  ∀ g ∈ G, ∀ v ∈ W, g v ∈ W

/-- **Irreducibility.** `V ≠ 0`, and `0` and `V` are the only `G`-invariant subspaces. -/
def IsIrreducibleLin (G : Subgroup (V ≃ₗ[F] V)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule F V, IsInvariantLin G W → W = ⊥ ∨ W = ⊤

/-- **Complete reducibility.** Every `G`-invariant subspace has a `G`-invariant complement. -/
def IsCompletelyReducibleLin (G : Subgroup (V ≃ₗ[F] V)) : Prop :=
  ∀ W : Submodule F V, IsInvariantLin G W →
    ∃ W' : Submodule F V, IsInvariantLin G W' ∧ IsCompl W W'

/-- `W` is an irreducible `F G`-submodule: invariant, nonzero, and without invariant subspaces
other than `0` and `W`. -/
def IsIrreducibleSubspace (G : Subgroup (V ≃ₗ[F] V)) (W : Submodule F V) : Prop :=
  IsInvariantLin G W ∧ W ≠ ⊥ ∧ ∀ U : Submodule F V, IsInvariantLin G U → U ≤ W → U = ⊥ ∨ U = W

/-- **System of imprimitivity.** `V = W₀ ⊕ ⋯ ⊕ W_{k-1}` with `k ≥ 2` nonzero summands, and
every `g ∈ G` maps each summand onto a summand. -/
structure IsImprimitivitySystem (G : Subgroup (V ≃ₗ[F] V)) {k : ℕ}
    (W : Fin k → Submodule F V) : Prop where
  two_le : 2 ≤ k
  ne_bot : ∀ i, W i ≠ ⊥
  indep : iSupIndep W
  sup_eq : ⨆ i, W i = ⊤
  perm : ∀ g ∈ G, ∀ i, ∃ j, (W i).map (g : V →ₗ[F] V) = W j

/-- **Primitivity** ([Ser96, §2]): irreducible, with no system of imprimitivity. -/
def IsPrimitiveLin (G : Subgroup (V ≃ₗ[F] V)) : Prop :=
  IsIrreducibleLin G ∧ ∀ (k : ℕ) (W : Fin k → Submodule F V), ¬ IsImprimitivitySystem G W

/-- **Base** ([HM16, §1]): only the identity of `G` fixes every entry of `v`. -/
def IsBaseLin (G : Subgroup (V ≃ₗ[F] V)) {k : ℕ} (v : Fin k → V) : Prop :=
  ∀ g ∈ G, (∀ i, g (v i) = v i) → g = 1

/-- **Strong base** ([HM16, §1], after Liebeck–Shalev): every element of `G` fixing each line
`⟨vᵢ⟩` is a scalar transformation. -/
def IsStrongBaseLin (G : Subgroup (V ≃ₗ[F] V)) {k : ℕ} (v : Fin k → V) : Prop :=
  ∀ g ∈ G, (∀ i, ∃ c : F, g (v i) = c • v i) → ∃ c : F, ∀ x, g x = c • x

/-- Two tuples are **equivalent** under `G` if some `g ∈ G` maps one to the other entrywise
([Ser96, §2]: bases `A`, `B` are non-equivalent if no `g ∈ H` satisfies `αᵢ^g = βᵢ` for all
`i`). -/
def AreEquivTuples (G : Subgroup (V ≃ₗ[F] V)) {k : ℕ} (u w : Fin k → V) : Prop :=
  ∃ g ∈ G, ∀ i, g (u i) = w i

/-- **The conclusion of [Ser96, Theorem 2.1]**: "`H` has a base of size at most 3. Moreover,
when the minimal base size of `H` is 3, `H` has at least five non-equivalent minimal bases."
Stated as: a base of size `2` (entries may repeat or vanish), or five pairwise non-equivalent
bases of size `3`. -/
def SeressConclusion (G : Subgroup (V ≃ₗ[F] V)) : Prop :=
  (∃ v : Fin 2 → V, IsBaseLin G v) ∨
    ∃ B : Fin 5 → Fin 3 → V, (∀ m, IsBaseLin G (B m)) ∧
      Pairwise fun m m' => ¬ AreEquivTuples G (B m) (B m')

/-- **Maximal solvable primitive group** ([Ser96, Lemma 2.2]): primitive, solvable, and not
properly contained in a solvable subgroup. -/
def IsMaxSolvablePrimitive (G : Subgroup (V ≃ₗ[F] V)) : Prop :=
  IsPrimitiveLin G ∧ Group.IsSolvable G ∧
    ∀ H : Subgroup (V ≃ₗ[F] V), G ≤ H → Group.IsSolvable H → H = G

/-- The fixed space `C_V(g)` of `g`. -/
def fixedSpace (g : V ≃ₗ[F] V) : Submodule F V :=
  LinearMap.ker ((g : V →ₗ[F] V) - LinearMap.id)

/-- The group `Z` of scalar transformations of `V`. -/
def scalarSubgroup (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Subgroup (V ≃ₗ[F] V) where
  carrier := {g | ∃ c : F, ∀ x, g x = c • x}
  mul_mem' := by
    rintro g h ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, fun x => ?_⟩
    change g (h x) = (c * d) • x
    rw [hd, map_smul, hc, smul_smul, mul_comm]
  one_mem' := ⟨1, fun x => (one_smul F x).symm⟩
  inv_mem' := by
    rintro g ⟨c, hc⟩
    refine ⟨c⁻¹, fun x => ?_⟩
    by_cases h0 : c = 0
    · have hz : ∀ y : V, y = 0 := fun y => by
        have := hc (g.symm y)
        rwa [LinearEquiv.apply_symm_apply, h0, zero_smul] at this
      exact (hz _).trans (hz _).symm
    · change g.symm x = c⁻¹ • x
      apply g.injective
      rw [LinearEquiv.apply_symm_apply, map_smul, hc, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- The setwise stabilizer `N(W)` of a subspace `W`, as a subgroup. -/
def submoduleStabilizer (W : Submodule F V) : Subgroup (V ≃ₗ[F] V) where
  carrier := {g | ∀ v, g v ∈ W ↔ v ∈ W}
  mul_mem' := by
    intro g h hg hh v
    change g (h v) ∈ W ↔ v ∈ W
    rw [hg, hh]
  one_mem' := fun _ => Iff.rfl
  inv_mem' := by
    intro g hg v
    change g.symm v ∈ W ↔ v ∈ W
    rw [← hg, LinearEquiv.apply_symm_apply]

end Defs

/-! ## Basic API -/

section Basic

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {G H : Subgroup (V ≃ₗ[F] V)}

theorem mem_fixedSpace {g : V ≃ₗ[F] V} {x : V} : x ∈ fixedSpace g ↔ g x = x := by
  rw [fixedSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  rfl

theorem mem_scalarSubgroup {g : V ≃ₗ[F] V} :
    g ∈ scalarSubgroup F V ↔ ∃ c : F, ∀ x, g x = c • x :=
  Iff.rfl

theorem mem_submoduleStabilizer {W : Submodule F V} {g : V ≃ₗ[F] V} :
    g ∈ submoduleStabilizer W ↔ ∀ v, g v ∈ W ↔ v ∈ W :=
  Iff.rfl

/-- Scalars commute with every linear map. -/
theorem commute_of_mem_scalarSubgroup {z : V ≃ₗ[F] V} (hz : z ∈ scalarSubgroup F V)
    (g : V ≃ₗ[F] V) : Commute g z := by
  obtain ⟨c, hc⟩ := hz
  refine LinearEquiv.ext fun x => ?_
  change g (z x) = z (g x)
  rw [hc, hc, map_smul]

theorem IsInvariantLin.mono (hGH : G ≤ H) {W : Submodule F V} (hW : IsInvariantLin H W) :
    IsInvariantLin G W :=
  fun g hg => hW g (hGH hg)

theorem isInvariantLin_bot (G : Subgroup (V ≃ₗ[F] V)) : IsInvariantLin G ⊥ := by
  intro g _ v hv
  rw [Submodule.mem_bot] at hv ⊢
  rw [hv, map_zero]

theorem isInvariantLin_top (G : Subgroup (V ≃ₗ[F] V)) : IsInvariantLin G ⊤ :=
  fun _ _ _ _ => Submodule.mem_top

theorem IsInvariantLin.inf {U W : Submodule F V} (hU : IsInvariantLin G U)
    (hW : IsInvariantLin G W) : IsInvariantLin G (U ⊓ W) :=
  fun g hg _ hv => ⟨hU g hg _ hv.1, hW g hg _ hv.2⟩

theorem IsInvariantLin.sup {U W : Submodule F V} (hU : IsInvariantLin G U)
    (hW : IsInvariantLin G W) : IsInvariantLin G (U ⊔ W) := by
  intro g hg v hv
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.add_mem_sup (hU g hg u hu) (hW g hg w hw)

/-- An invariant subspace is mapped onto itself. -/
theorem IsInvariantLin.map_eq {W : Submodule F V} (hW : IsInvariantLin G W) {g : V ≃ₗ[F] V}
    (hg : g ∈ G) : W.map (g : V →ₗ[F] V) = W := by
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact hW g hg v hv
  · refine ⟨g.symm v, hW g⁻¹ (G.inv_mem hg) v hv, ?_⟩
    exact g.apply_symm_apply v

theorem isInvariantLin_iff_le_submoduleStabilizer {W : Submodule F V} :
    IsInvariantLin G W ↔ G ≤ submoduleStabilizer W := by
  refine ⟨fun hW g hg v => ⟨fun h => ?_, hW g hg v⟩, fun h g hg v hv => (h hg v).2 hv⟩
  have := hW g⁻¹ (G.inv_mem hg) _ h
  rwa [show g⁻¹ (g v) = v from g.symm_apply_apply v] at this

theorem isInvariantLin_scalarSubgroup (W : Submodule F V) :
    IsInvariantLin (scalarSubgroup F V) W := by
  rintro g ⟨c, hc⟩ v hv
  rw [hc]
  exact W.smul_mem c hv

/-- `G` and `GZ` have the same invariant subspaces. -/
theorem isInvariantLin_sup_scalarSubgroup_iff {W : Submodule F V} :
    IsInvariantLin (G ⊔ scalarSubgroup F V) W ↔ IsInvariantLin G W := by
  refine ⟨fun h => h.mono le_sup_left, fun h => ?_⟩
  rw [isInvariantLin_iff_le_submoduleStabilizer] at h ⊢
  exact sup_le h (isInvariantLin_iff_le_submoduleStabilizer.mp (isInvariantLin_scalarSubgroup W))

/-- `GZ` is completely reducible when `G` is. -/
theorem isCompletelyReducibleLin_sup_scalarSubgroup_iff :
    IsCompletelyReducibleLin (G ⊔ scalarSubgroup F V) ↔ IsCompletelyReducibleLin G := by
  simp only [IsCompletelyReducibleLin, isInvariantLin_sup_scalarSubgroup_iff]

/-- `GZ` is solvable when `G` is: it is the image of `G × Z` under multiplication. -/
theorem isSolvable_sup_scalarSubgroup [hG : Group.IsSolvable G] :
    Group.IsSolvable (G ⊔ scalarSubgroup F V : Subgroup (V ≃ₗ[F] V)) := by
  have hZ : Group.IsSolvable (scalarSubgroup F V) :=
    Group.isSolvable_of_comm fun a b =>
      Subtype.ext ((commute_of_mem_scalarSubgroup b.2 (a : V ≃ₗ[F] V)).eq)
  let φ := MonoidHom.noncommCoprod G.subtype (scalarSubgroup F V).subtype
    fun g z => commute_of_mem_scalarSubgroup z.2 g
  have hrange : φ.range = G ⊔ scalarSubgroup F V :=
    (MonoidHom.noncommCoprod_range _ _ _).trans
      (by rw [Subgroup.range_subtype, Subgroup.range_subtype])
  have : Group.IsSolvable φ.range := Group.isSolvable_of_surjective φ.rangeRestrict_surjective
  exact Group.isSolvable_of_surjective (f := (MulEquiv.subgroupCongr hrange).toMonoidHom)
    (MulEquiv.subgroupCongr hrange).surjective

theorem IsBaseLin.mono (hGH : G ≤ H) {k : ℕ} {v : Fin k → V} (hv : IsBaseLin H v) :
    IsBaseLin G v :=
  fun g hg => hv g (hGH hg)

theorem IsStrongBaseLin.mono (hGH : G ≤ H) {k : ℕ} {v : Fin k → V}
    (hv : IsStrongBaseLin H v) : IsStrongBaseLin G v :=
  fun g hg => hv g (hGH hg)

/-- A tuple containing every entry of a base is a base. -/
theorem IsBaseLin.of_forall_exists {k k' : ℕ} {v : Fin k → V} (hv : IsBaseLin G v)
    (w : Fin k' → V) (hw : ∀ i, ∃ j, w j = v i) : IsBaseLin G w := by
  intro g hg hfix
  refine hv g hg fun i => ?_
  obtain ⟨j, hj⟩ := hw i
  rw [← hj]
  exact hfix j

/-- A tuple containing every entry of a strong base is a strong base. -/
theorem IsStrongBaseLin.of_forall_exists {k k' : ℕ} {v : Fin k → V} (hv : IsStrongBaseLin G v)
    (w : Fin k' → V) (hw : ∀ i, ∃ j, w j = v i) : IsStrongBaseLin G w := by
  intro g hg hlines
  refine hv g hg fun i => ?_
  obtain ⟨j, hj⟩ := hw i
  rw [← hj]
  exact hlines j

/-- A strong base with a nonzero entry is a base. -/
theorem IsStrongBaseLin.isBaseLin {k : ℕ} {v : Fin k → V} (hv : IsStrongBaseLin G v)
    {i₀ : Fin k} (hi₀ : v i₀ ≠ 0) : IsBaseLin G v := by
  intro g hg hfix
  obtain ⟨c, hc⟩ := hv g hg fun i => ⟨1, by rw [hfix i, one_smul]⟩
  have h1 : c • v i₀ = v i₀ := (hc (v i₀)).symm.trans (hfix i₀)
  have hc1 : c = 1 := by
    have h0 : (c - 1) • v i₀ = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    rcases smul_eq_zero.mp h0 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hi₀
  refine LinearEquiv.ext fun x => ?_
  rw [hc, hc1, one_smul]
  rfl

/-- **Over `𝔽₂` a base is a strong base**: the only scalars are `0` and `1`, and `g v = 0`
forces `v = 0`. -/
theorem isStrongBaseLin_of_isBaseLin_zmod_two {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {G : Subgroup (W ≃ₗ[ZMod 2] W)} {k : ℕ} {v : Fin k → W} (hv : IsBaseLin G v) :
    IsStrongBaseLin G v := by
  intro g hg hlines
  refine ⟨1, fun x => ?_⟩
  rw [hv g hg fun i => ?_, one_smul]
  · rfl
  obtain ⟨c, hc⟩ := hlines i
  fin_cases c
  · have h0 : g (v i) = g 0 := by rw [hc, map_zero]; exact zero_smul _ _
    rw [g.injective h0, map_zero]
  · rw [hc]
    exact one_smul _ _

theorem SeressConclusion.mono (hGH : G ≤ H) (h : SeressConclusion H) : SeressConclusion G := by
  rcases h with ⟨v, hv⟩ | ⟨B, hB, hne⟩
  · exact Or.inl ⟨v, hv.mono hGH⟩
  · refine Or.inr ⟨B, fun m => (hB m).mono hGH, fun m m' hmm' => ?_⟩
    rintro ⟨g, hg, hgB⟩
    exact hne hmm' ⟨g, hGH hg, hgB⟩

/-- [Ser96, Theorem 2.1] gives a base of size `3`. -/
theorem SeressConclusion.exists_isBaseLin_three (h : SeressConclusion G) :
    ∃ v : Fin 3 → V, IsBaseLin G v := by
  rcases h with ⟨v, hv⟩ | ⟨B, hB, -⟩
  · refine ⟨![v 0, v 1, v 1], hv.of_forall_exists _ fun i => ?_⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · exact ⟨B 0, hB 0⟩

theorem IsIrreducibleLin.mono (hGH : G ≤ H) (hG : IsIrreducibleLin G) : IsIrreducibleLin H :=
  ⟨hG.1, fun W hW => hG.2 W (hW.mono hGH)⟩

theorem IsImprimitivitySystem.mono (hGH : G ≤ H) {k : ℕ} {W : Fin k → Submodule F V}
    (hW : IsImprimitivitySystem H W) : IsImprimitivitySystem G W :=
  ⟨hW.two_le, hW.ne_bot, hW.indep, hW.sup_eq, fun g hg => hW.perm g (hGH hg)⟩

/-- Overgroups of primitive groups are primitive. -/
theorem IsPrimitiveLin.mono (hGH : G ≤ H) (hG : IsPrimitiveLin G) : IsPrimitiveLin H :=
  ⟨hG.1.mono hGH, fun k W hW => hG.2 k W (hW.mono hGH)⟩

theorem IsMaxSolvablePrimitive.isPrimitiveLin (hG : IsMaxSolvablePrimitive G) :
    IsPrimitiveLin G :=
  hG.1

theorem IsMaxSolvablePrimitive.isSolvable (hG : IsMaxSolvablePrimitive G) :
    Group.IsSolvable G :=
  hG.2.1

end Basic

/-! ## Conjugation by a linear equivalence -/

section Conj

variable {F V V' : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V']
  [Module F V'] {G : Subgroup (V ≃ₗ[F] V)}

/-- Conjugation by a linear equivalence `e : V ≃ₗ[F] V'`: `g ↦ e g e⁻¹`. -/
def conjEquiv (e : V ≃ₗ[F] V') : (V ≃ₗ[F] V) ≃* (V' ≃ₗ[F] V') where
  toFun g := e.symm.trans (g.trans e)
  invFun g := e.trans (g.trans e.symm)
  left_inv g := LinearEquiv.ext fun x => by simp
  right_inv g := LinearEquiv.ext fun x => by simp
  map_mul' g h := LinearEquiv.ext fun x => by
    change e (g (h (e.symm x))) = e (g (e.symm (e (h (e.symm x)))))
    rw [e.symm_apply_apply]

theorem conjEquiv_apply (e : V ≃ₗ[F] V') (g : V ≃ₗ[F] V) (x : V') :
    conjEquiv e g x = e (g (e.symm x)) :=
  rfl

theorem conjEquiv_symm_apply (e : V ≃ₗ[F] V') (g : V' ≃ₗ[F] V') (x : V) :
    (conjEquiv e).symm g x = e.symm (g (e x)) :=
  rfl

/-- Inner conjugation is conjugation by a linear equivalence. -/
theorem mulAut_conj_eq_conjEquiv (h : V ≃ₗ[F] V) :
    (MulAut.conj h).toMonoidHom = (conjEquiv h).toMonoidHom :=
  MonoidHom.ext fun _ => LinearEquiv.ext fun _ => rfl

/-- The image of a base under `e` is a base of the conjugate group. -/
theorem IsBaseLin.map_conjEquiv (e : V ≃ₗ[F] V') {k : ℕ} {v : Fin k → V} (hv : IsBaseLin G v) :
    IsBaseLin (G.map (conjEquiv e).toMonoidHom) fun i => e (v i) := by
  intro g hg hfix
  rw [Subgroup.mem_map_equiv] at hg
  have h1 : (conjEquiv e).symm g = 1 := hv _ hg fun i => by
    rw [conjEquiv_symm_apply, hfix i, e.symm_apply_apply]
  rw [← (conjEquiv e).apply_symm_apply g, h1, map_one]

/-- Equivalence of tuples is preserved by conjugation. -/
theorem areEquivTuples_map_conjEquiv_iff (e : V ≃ₗ[F] V') {k : ℕ} {u w : Fin k → V} :
    AreEquivTuples (G.map (conjEquiv e).toMonoidHom) (fun i => e (u i)) (fun i => e (w i)) ↔
      AreEquivTuples G u w := by
  constructor
  · rintro ⟨g, hg, hgu⟩
    rw [Subgroup.mem_map_equiv] at hg
    refine ⟨_, hg, fun i => ?_⟩
    rw [conjEquiv_symm_apply, hgu i, e.symm_apply_apply]
  · rintro ⟨g, hg, hgu⟩
    refine ⟨conjEquiv e g, Subgroup.mem_map_of_mem _ hg, fun i => ?_⟩
    change e (g (e.symm (e (u i)))) = e (w i)
    rw [e.symm_apply_apply, hgu i]

/-- **`SeressConclusion` is invariant under conjugation** by a linear equivalence (the bases are
mapped by `e`). -/
theorem SeressConclusion.map_conjEquiv (e : V ≃ₗ[F] V') (h : SeressConclusion G) :
    SeressConclusion (G.map (conjEquiv e).toMonoidHom) := by
  rcases h with ⟨v, hv⟩ | ⟨B, hB, hne⟩
  · exact Or.inl ⟨_, hv.map_conjEquiv e⟩
  · refine Or.inr ⟨fun m i => e (B m i), fun m => (hB m).map_conjEquiv e, fun m m' hmm' => ?_⟩
    exact fun h' => hne hmm' ((areEquivTuples_map_conjEquiv_iff e).mp h')

/-- `SeressConclusion N` implies `SeressConclusion (h N h⁻¹)`. -/
theorem SeressConclusion.map_conj (h : V ≃ₗ[F] V) (hG : SeressConclusion G) :
    SeressConclusion (G.map (MulAut.conj h).toMonoidHom) := by
  rw [mulAut_conj_eq_conjEquiv]
  exact hG.map_conjEquiv h

end Conj

/-! ## Maximal solvable overgroups -/

section MaxSolvable

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

instance finite_linearEquiv : Finite (V ≃ₗ[F] V) :=
  have : Finite V := Module.finite_of_finite F
  Finite.of_injective (fun g : V ≃ₗ[F] V => (g : V → V)) DFunLike.coe_injective

/-- Every solvable subgroup of the finite group `GL(V)` lies in a maximal solvable one. -/
theorem exists_maxSolvable_le (G : Subgroup (V ≃ₗ[F] V)) (hG : Group.IsSolvable G) :
    ∃ M : Subgroup (V ≃ₗ[F] V), G ≤ M ∧ Group.IsSolvable M ∧
      ∀ H : Subgroup (V ≃ₗ[F] V), M ≤ H → Group.IsSolvable H → H = M := by
  obtain ⟨M, ⟨hGM, hM⟩, hmax⟩ := (wellFounded_gt (α := Subgroup (V ≃ₗ[F] V))).has_min
    {M | G ≤ M ∧ Group.IsSolvable M} ⟨G, le_rfl, hG⟩
  refine ⟨M, hGM, hM, fun H hMH hH => ?_⟩
  by_contra hne
  exact hmax H ⟨hGM.trans hMH, hH⟩ (lt_of_le_of_ne hMH (Ne.symm hne))

/-- A solvable primitive group lies in a maximal solvable primitive group ([Ser96, §2]: "It is
enough to prove Theorem 2.1 in the case when `H` is a maximal primitive solvable linear
group"). -/
theorem exists_isMaxSolvablePrimitive_le (G : Subgroup (V ≃ₗ[F] V)) (hG : Group.IsSolvable G)
    (hprim : IsPrimitiveLin G) : ∃ M : Subgroup (V ≃ₗ[F] V), G ≤ M ∧ IsMaxSolvablePrimitive M := by
  obtain ⟨M, hGM, hM, hmax⟩ := exists_maxSolvable_le G hG
  exact ⟨M, hGM, hprim.mono hGM, hM, hmax⟩

end MaxSolvable

/-! ## Restriction to an invariant subspace -/

section Restrict

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The action of `G` on an invariant subspace `W`. -/
noncomputable def restrictHom (G : Subgroup (V ≃ₗ[F] V)) (W : Submodule F V)
    (hW : IsInvariantLin G W) : G →* (W ≃ₗ[F] W) where
  toFun g := (g : V ≃ₗ[F] V).ofSubmodules W W (hW.map_eq g.2)
  map_one' := by
    refine LinearEquiv.ext fun x => Subtype.ext ?_
    rw [LinearEquiv.ofSubmodules_apply]
    rfl
  map_mul' g h := by
    refine LinearEquiv.ext fun x => Subtype.ext ?_
    rw [LinearEquiv.ofSubmodules_apply]
    change (g : V ≃ₗ[F] V) ((h : V ≃ₗ[F] V) x) = _
    change _ = ((((g : V ≃ₗ[F] V).ofSubmodules W W (hW.map_eq g.2))
      (((h : V ≃ₗ[F] V).ofSubmodules W W (hW.map_eq h.2)) x) : W) : V)
    rw [LinearEquiv.ofSubmodules_apply, LinearEquiv.ofSubmodules_apply]

/-- The image of `G` in `GL(W)`. -/
noncomputable def restrictGroup (G : Subgroup (V ≃ₗ[F] V)) (W : Submodule F V)
    (hW : IsInvariantLin G W) : Subgroup (W ≃ₗ[F] W) :=
  (restrictHom G W hW).range

variable {G : Subgroup (V ≃ₗ[F] V)} {W : Submodule F V}

@[simp]
theorem restrictHom_apply (hW : IsInvariantLin G W) (g : G) (x : W) :
    ((restrictHom G W hW g x : W) : V) = (g : V ≃ₗ[F] V) x :=
  LinearEquiv.ofSubmodules_apply _ _ x

theorem restrictHom_eq_one_iff (hW : IsInvariantLin G W) (g : G) :
    restrictHom G W hW g = 1 ↔ ∀ w ∈ W, (g : V ≃ₗ[F] V) w = w := by
  constructor
  · intro h w hw
    have := congrArg (fun f : W ≃ₗ[F] W => ((f ⟨w, hw⟩ : W) : V)) h
    simpa using this
  · intro h
    exact LinearEquiv.ext fun x => Subtype.ext (by rw [restrictHom_apply]; exact h x x.2)

theorem isSolvable_restrictGroup (hW : IsInvariantLin G W) [Group.IsSolvable G] :
    Group.IsSolvable (restrictGroup G W hW) :=
  Group.isSolvable_of_surjective (restrictHom G W hW).rangeRestrict_surjective

/-- The image of an invariant subspace of `W` under the restricted group is invariant under
`G`. -/
theorem isInvariantLin_map_subtype (hW : IsInvariantLin G W) {U : Submodule F W}
    (hU : IsInvariantLin (restrictGroup G W hW) U) : IsInvariantLin G (U.map W.subtype) := by
  rintro g hg _ ⟨u, hu, rfl⟩
  refine ⟨restrictHom G W hW ⟨g, hg⟩ u, hU _ ⟨⟨g, hg⟩, rfl⟩ u hu, ?_⟩
  simp

/-- An irreducible invariant subspace gives an irreducible restricted group. -/
theorem IsIrreducibleSubspace.isIrreducibleLin_restrictGroup (h : IsIrreducibleSubspace G W) :
    IsIrreducibleLin (restrictGroup G W h.1) := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr h.2.1, fun U hU => ?_⟩
  have hinj := Submodule.map_injective_of_injective W.injective_subtype
  rcases h.2.2 _ (isInvariantLin_map_subtype h.1 hU) (Submodule.map_subtype_le W U) with h0 | h1
  · exact Or.inl (hinj (h0.trans (Submodule.map_bot _).symm))
  · exact Or.inr (hinj (h1.trans (Submodule.map_subtype_top W).symm))

/-- Conversely, an invariant subspace on which `G` acts irreducibly is irreducible. -/
theorem isIrreducibleSubspace_of_isIrreducibleLin_restrictGroup (hW : IsInvariantLin G W)
    (h : IsIrreducibleLin (restrictGroup G W hW)) : IsIrreducibleSubspace G W := by
  refine ⟨hW, Submodule.nontrivial_iff_ne_bot.mp h.1, fun U hU hUW => ?_⟩
  have hU' : IsInvariantLin (restrictGroup G W hW) (U.comap W.subtype) := by
    rintro _ ⟨g, rfl⟩ x hx
    change ((restrictHom G W hW g x : W) : V) ∈ U
    rw [restrictHom_apply]
    exact hU g g.2 _ hx
  rcases h.2 _ hU' with h0 | h1
  · refine Or.inl (eq_bot_iff.mpr fun u hu => ?_)
    have : (⟨u, hUW hu⟩ : W) ∈ U.comap W.subtype := hu
    rw [h0, Submodule.mem_bot] at this
    exact (Submodule.mem_bot F).mpr (congrArg Subtype.val this)
  · refine Or.inr (le_antisymm hUW fun w hw => ?_)
    have : (⟨w, hw⟩ : W) ∈ U.comap W.subtype := by rw [h1]; exact Submodule.mem_top
    exact this

end Restrict

/-! ## Complete reducibility -/

section CompleteReducibility

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {G : Subgroup (V ≃ₗ[F] V)}

/-- In a completely reducible group, an invariant `U ≤ W` has an invariant complement inside
the invariant subspace `W`. -/
theorem IsCompletelyReducibleLin.exists_compl_of_le (hG : IsCompletelyReducibleLin G)
    {U W : Submodule F V} (hU : IsInvariantLin G U) (hW : IsInvariantLin G W) (hUW : U ≤ W) :
    ∃ U' : Submodule F V, IsInvariantLin G U' ∧ U' ≤ W ∧ U ⊓ U' = ⊥ ∧ U ⊔ U' = W := by
  obtain ⟨U'', hU'', hc⟩ := hG U hU
  refine ⟨U'' ⊓ W, hU''.inf hW, inf_le_right, ?_, ?_⟩
  · exact eq_bot_iff.mpr ((inf_le_inf_left U inf_le_left).trans hc.inf_eq_bot.le)
  · rw [← sup_inf_assoc_of_le U'' hUW, hc.sup_eq_top, top_inf_eq]

/-- Irreducible groups are completely reducible. -/
theorem IsIrreducibleLin.isCompletelyReducibleLin (hG : IsIrreducibleLin G) :
    IsCompletelyReducibleLin G := by
  intro W hW
  rcases hG.2 W hW with rfl | rfl
  · exact ⟨⊤, isInvariantLin_top G, isCompl_bot_top⟩
  · exact ⟨⊥, isInvariantLin_bot G, isCompl_top_bot⟩

/-- The action of a completely reducible group on an invariant subspace is completely
reducible. -/
theorem IsCompletelyReducibleLin.restrict (hG : IsCompletelyReducibleLin G)
    {W : Submodule F V} (hW : IsInvariantLin G W) :
    IsCompletelyReducibleLin (restrictGroup G W hW) := by
  intro U hU
  obtain ⟨U', hU', -, hinf, hsup⟩ :=
    hG.exists_compl_of_le (isInvariantLin_map_subtype hW hU) hW (Submodule.map_subtype_le W U)
  refine ⟨U'.comap W.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩ x hx
    change ((restrictHom G W hW g x : W) : V) ∈ U'
    rw [restrictHom_apply]
    exact hU' g g.2 _ hx
  · refine disjoint_iff.mpr (eq_bot_iff.mpr fun x hx => ?_)
    have hx' : (x : V) ∈ U.map W.subtype ⊓ U' := ⟨⟨x, hx.1, rfl⟩, hx.2⟩
    rw [hinf, Submodule.mem_bot] at hx'
    exact (Submodule.mem_bot F).mpr (Subtype.ext hx')
  · refine codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => ?_)
    have hx : (x : V) ∈ U.map W.subtype ⊔ U' := by rw [hsup]; exact x.2
    obtain ⟨_, ⟨u, hu, rfl⟩, u', hu', huu'⟩ := Submodule.mem_sup.mp hx
    have hu'W : u' ∈ W := by
      have : u' = (x : V) - u := by rw [← huu', Submodule.subtype_apply, add_sub_cancel_left]
      rw [this]
      exact W.sub_mem x.2 u.2
    refine Submodule.mem_sup.mpr ⟨u, hu, ⟨u', hu'W⟩, hu', Subtype.ext ?_⟩
    exact huu'

private theorem iSupIndep_fin_cons {α : Type*} [CompleteLattice α] [IsModularLattice α] {k : ℕ}
    {a : α} {f : Fin k → α} (hf : iSupIndep f) (ha : Disjoint a (⨆ i, f i)) :
    iSupIndep (Fin.cons a f : Fin (k + 1) → α) := by
  rw [iSupIndep_def]
  intro i
  refine Fin.cases ?_ (fun m => ?_) i
  · refine ha.mono_right (iSup₂_le fun j hj => ?_)
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
    rw [Fin.cons_succ]
    exact le_iSup f j'
  · rw [Fin.cons_succ]
    have hle : (⨆ (j : Fin (k + 1)) (_ : j ≠ m.succ), (Fin.cons a f : Fin (k + 1) → α) j) ≤
        (⨆ (j : Fin k) (_ : j ≠ m), f j) ⊔ a := by
      refine iSup₂_le fun j hj => ?_
      refine Fin.cases (fun _ => ?_) (fun j' hj' => ?_) j hj
      · rw [Fin.cons_zero]
        exact le_sup_right
      · rw [Fin.cons_succ]
        exact le_sup_of_le_left (le_iSup₂_of_le j' (fun h => hj' (h ▸ rfl)) le_rfl)
    refine Disjoint.mono_right hle (Disjoint.disjoint_sup_right_of_disjoint_sup_left
      (iSupIndep_def.mp hf m) ?_)
    refine ha.symm.mono_left (sup_le (le_iSup f m) (iSup₂_le fun j _ => le_iSup f j))

private theorem iSup_fin_cons {α : Type*} [CompleteLattice α] {k : ℕ} (a : α) (f : Fin k → α) :
    ⨆ i, (Fin.cons a f : Fin (k + 1) → α) i = a ⊔ ⨆ i, f i := by
  refine le_antisymm (iSup_le fun i => ?_) (sup_le ?_ (iSup_le fun j => ?_))
  · refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
      exact le_sup_left
    · rw [Fin.cons_succ]
      exact le_sup_of_le_right (le_iSup f j)
  · refine le_iSup_of_le 0 ?_
    rw [Fin.cons_zero]
  · refine le_iSup_of_le j.succ ?_
    rw [Fin.cons_succ]

/-- Every nonzero invariant subspace contains an irreducible one. -/
theorem exists_isIrreducibleSubspace_le [FiniteDimensional F V] {W : Submodule F V}
    (hW : IsInvariantLin G W) (hne : W ≠ ⊥) : ∃ U, IsIrreducibleSubspace G U ∧ U ≤ W := by
  obtain ⟨U, ⟨hU, hUne, hUW⟩, hmin⟩ :=
    (measure fun U : Submodule F V => Module.finrank F U).wf.has_min
      {U | IsInvariantLin G U ∧ U ≠ ⊥ ∧ U ≤ W} ⟨W, hW, hne, le_rfl⟩
  refine ⟨U, ⟨hU, hUne, fun U₁ hU₁ hU₁U => ?_⟩, hUW⟩
  by_cases h0 : U₁ = ⊥
  · exact Or.inl h0
  · refine Or.inr (by_contra fun hne₁ => hmin U₁ ⟨hU₁, h0, hU₁U.trans hUW⟩ ?_)
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hU₁U hne₁)

/-- **Decomposition into irreducibles.** Every invariant subspace of a completely reducible
group is a direct sum of irreducible invariant subspaces. -/
theorem IsCompletelyReducibleLin.exists_decomposition_of_isInvariantLin [FiniteDimensional F V]
    (hG : IsCompletelyReducibleLin G) {W : Submodule F V} (hW : IsInvariantLin G W) :
    ∃ (k : ℕ) (U : Fin k → Submodule F V), (∀ i, IsIrreducibleSubspace G (U i)) ∧
      iSupIndep U ∧ ⨆ i, U i = W := by
  induction hd : Module.finrank F W using Nat.strong_induction_on generalizing W with
  | _ d ih =>
  by_cases hbot : W = ⊥
  · exact ⟨0, Fin.elim0, fun i => i.elim0, iSupIndep_def.mpr fun i => i.elim0,
      by rw [hbot]; exact iSup_of_empty _⟩
  obtain ⟨U₀, hU₀, hU₀W⟩ := exists_isIrreducibleSubspace_le hW hbot
  obtain ⟨U', hU', hU'W, hinf, hsup⟩ := hG.exists_compl_of_le hU₀.1 hW hU₀W
  have hlt : U' < W := by
    refine lt_of_le_of_ne hU'W fun h => hU₀.2.1 ?_
    rw [← inf_eq_left.mpr hU₀W, ← h, hinf]
  obtain ⟨k, U, hU, hind, hsupU⟩ :=
    ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt hlt) hU' rfl
  refine ⟨k + 1, Fin.cons U₀ U, fun i => ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
      exact hU₀
    · rw [Fin.cons_succ]
      exact hU j
  · refine iSupIndep_fin_cons hind ?_
    rw [hsupU, disjoint_iff]
    exact hinf
  · rw [iSup_fin_cons, hsupU, hsup]

/-- **Decomposition into irreducibles** ([HM16, §4]: "let `V = V₁ ⊕ V₂ ⊕ … ⊕ V_k` be a
decomposition of `V` to irreducible `𝔽_q G`-modules"). -/
theorem IsCompletelyReducibleLin.exists_decomposition [FiniteDimensional F V]
    (hG : IsCompletelyReducibleLin G) :
    ∃ (k : ℕ) (U : Fin k → Submodule F V), (∀ i, IsIrreducibleSubspace G (U i)) ∧
      iSupIndep U ∧ ⨆ i, U i = ⊤ :=
  hG.exists_decomposition_of_isInvariantLin (isInvariantLin_top G)

end CompleteReducibility

/-! ## Transport from matrix groups -/

section Transport

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Invertible matrices as linear automorphisms of `ι → R`, acting by `Matrix.mulVec`. -/
noncomputable def glEquiv (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] :
    GL ι R ≃* ((ι → R) ≃ₗ[R] (ι → R)) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv R _)

@[simp]
theorem glEquiv_apply (g : GL ι R) (v : ι → R) :
    glEquiv ι R g v = (g : Matrix ι ι R) *ᵥ v := by
  rw [glEquiv, MulEquiv.trans_apply, LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
    Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply]

/-- A matrix group as a group of linear automorphisms. -/
noncomputable def mapGL (G : Subgroup (GL ι R)) : Subgroup ((ι → R) ≃ₗ[R] (ι → R)) :=
  G.map (glEquiv ι R).toMonoidHom

theorem mem_mapGL {G : Subgroup (GL ι R)} {f : (ι → R) ≃ₗ[R] (ι → R)} :
    f ∈ mapGL G ↔ (glEquiv ι R).symm f ∈ G :=
  Subgroup.mem_map_equiv

theorem glEquiv_mem_mapGL {G : Subgroup (GL ι R)} {g : GL ι R} :
    glEquiv ι R g ∈ mapGL G ↔ g ∈ G := by
  rw [mem_mapGL, MulEquiv.symm_apply_apply]

theorem matrix_eq_smul_one_iff (g : GL ι R) (c : R) :
    (g : Matrix ι ι R) = c • (1 : Matrix ι ι R) ↔ ∀ x, glEquiv ι R g x = c • x := by
  constructor
  · intro h x
    rw [glEquiv_apply, h, Matrix.smul_mulVec, Matrix.one_mulVec]
  · intro h
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← glEquiv_apply, h]

theorem isSolvable_mapGL_iff (G : Subgroup (GL ι R)) :
    Group.IsSolvable G ↔ Group.IsSolvable (mapGL G) := by
  let e := G.equivMapOfInjective (glEquiv ι R).toMonoidHom (glEquiv ι R).injective
  refine ⟨fun _ => Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective, fun h => ?_⟩
  have : Group.IsSolvable (G.map (glEquiv ι R).toMonoidHom) := h
  exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

variable {n : ℕ} {K : Type*} [Field K]

theorem isBaseGL_iff_isBaseLin (G : Subgroup (GL (Fin n) K)) {k : ℕ} (v : Fin k → Fin n → K) :
    IsBaseGL G v ↔ IsBaseLin (mapGL G) v := by
  constructor
  · intro h f hf hfix
    rw [mem_mapGL] at hf
    have h1 := h _ hf fun i => by rw [← glEquiv_apply, MulEquiv.apply_symm_apply]; exact hfix i
    rw [← MulEquiv.apply_symm_apply (glEquiv (Fin n) K) f, h1, map_one]
  · intro h g hg hfix
    have h1 := h _ (glEquiv_mem_mapGL.mpr hg) fun i => by rw [glEquiv_apply]; exact hfix i
    exact (glEquiv (Fin n) K).injective (h1.trans (map_one _).symm)

theorem isStrongBaseGL_iff_isStrongBaseLin (G : Subgroup (GL (Fin n) K)) {k : ℕ}
    (v : Fin k → Fin n → K) : IsStrongBaseGL G v ↔ IsStrongBaseLin (mapGL G) v := by
  constructor
  · intro h f hf hlines
    rw [mem_mapGL] at hf
    obtain ⟨c, hc⟩ := h _ hf fun i => by
      simpa only [← glEquiv_apply, MulEquiv.apply_symm_apply] using hlines i
    refine ⟨c, fun x => ?_⟩
    have := (matrix_eq_smul_one_iff _ c).mp hc x
    rwa [MulEquiv.apply_symm_apply] at this
  · intro h g hg hlines
    obtain ⟨c, hc⟩ := h _ (glEquiv_mem_mapGL.mpr hg) fun i => by
      simpa only [glEquiv_apply] using hlines i
    exact ⟨c, (matrix_eq_smul_one_iff g c).mpr hc⟩

theorem isInvariantSubspaceGL_iff (G : Subgroup (GL (Fin n) K)) (W : Submodule K (Fin n → K)) :
    IsInvariantSubspaceGL G W ↔ IsInvariantLin (mapGL G) W := by
  constructor
  · intro h f hf v hv
    rw [mem_mapGL] at hf
    have := h _ hf v hv
    rwa [← glEquiv_apply, MulEquiv.apply_symm_apply] at this
  · intro h g hg v hv
    have := h _ (glEquiv_mem_mapGL.mpr hg) v hv
    rwa [glEquiv_apply] at this

theorem isCompletelyReducibleGL_iff (G : Subgroup (GL (Fin n) K)) :
    IsCompletelyReducibleGL G ↔ IsCompletelyReducibleLin (mapGL G) := by
  simp only [IsCompletelyReducibleGL, IsCompletelyReducibleLin, isInvariantSubspaceGL_iff]

end Transport

end ShortestVectorLIP.HM16
