import SingleExponentialLIP.Algorithm.Oracles
import SingleExponentialLIP.Shell.SubspaceDichotomy
import SingleExponentialLIP.Shell.Branch

/-!
# Lemma 7: the least maximizer through shrunk subspaces [FSG23]

The proof of Lemma 7 (*Subspace dichotomy*, §3.2) of the paper computes the least maximizer `W*`
of `f(W) = d Σᵢ dim(Uᵢ ∩ W) − R dim W` (Eq. (10), `Shell/SubspaceDichotomy.lean`) with the
shrunk-subspace algorithm of [FSG23, Thms. 3.14–3.15]. With `P₀ = ⊕ᵢ Uᵢ^{⊕d}`, `Q₀ = V^{⊕R}` and
the space `A` spanned by the block maps with one nonzero block (an inclusion `Uᵢ ↪ V` from one
copy of `Uᵢ` to one copy of `V`), put `W(P) = Σ_{i,j} pr_{i,j}(P)` and `P(W) = ⊕ᵢ (Uᵢ ∩ W)^{⊕d}`;
then the smallest subspace `P*` maximizing `dim P − dim A(P)` satisfies `W(P*) = W*`. This file
proves that reduction and its Level-F implementation.

## The correspondence (11), over any field

* `linImage`, `linShrinkage`, `IsSmallestShrunkMaps`: `A(P)`, `dim P − dim A(P)` and the smallest
  shrunk subspace, for a family of linear maps. The oracle's `matImage`, `shrinkage` and
  `IsSmallestShrunk` (`Algorithm/Oracles.lean`) are the case of matrices over `ℂ`
  (`isSmallestShrunk_iff`).
* `blockCut pr P = W(P)` and `blockLift pr W = P(W)`. For any family of maps,
  `P ⊆ P(W(P))` (`le_blockLift_blockCut`) and `W(P(W)) ⊆ W` (`blockCut_blockLift_le`).
* `IsBlockSystem U pr E`: the dimension identities `dim P(W) = d Σᵢ dim(Uᵢ ∩ W)` and
  `dim A(P) = R dim W(P)`. From them alone follow the two bounds
  `dim P − dim A(P) ≤ f(W(P))` and `f(W) ≤ dim P(W) − dim A(P(W))`
  (`linShrinkage_le_dichotomyObjective`, `dichotomyObjective_le_linShrinkage`), the equality of
  the maxima (`isGreatest_range_linShrinkage`), the correspondence of maximizers
  (`blockLift_blockCut_of_eq`, `dichotomyObjective_blockCut_of_eq`,
  `linShrinkage_blockLift_of_eq`, and `blockCut_blockLift_of_eq`, which needs `R > 0`), and the
  correspondence of the least maximizers: `W(P*) = W*` (`blockCut_eq_leastMaximizer`),
  `P* = P(W*)` (`eq_blockLift_leastMaximizer`), and `P(W*)` is the smallest shrunk subspace
  (`isSmallestShrunkMaps_blockLift`). `comp_equiv` transports the identities along changes of
  coordinates, reindexings and nonzero scalings of the maps.
* The block model `P₀ = Πᵢ Xᵢ^τ`, `Q₀ = V^ρ` for injective inclusions `incᵢ : Xᵢ → V` with range
  `Uᵢ`: `A(P) = W(P)^{⊕ρ}` (`linImage_blockMap`), `W(P(W)) = Σᵢ (Uᵢ ∩ W)`
  (`blockCut_blockLift_blockProj`), which preserves every intersection
  (`inf_blockCut_blockLift_blockProj`), and the identities (`isBlockSystem_blockMap`). The
  construction of the paper (`Xᵢ = Uᵢ`, `τ = Fin d`, `ρ = Fin R`) is `isBlockSystem_paper` and
  `blockCut_paperProj_eq_leastMaximizer`.

## Base change `ℚ → ℂ`

For a field extension `K → L`, `extendSpan L P` is the `L`-span of a subspace `P ≤ K^κ`. It
preserves dimension (`finrank_extendSpan`, from Mathlib's `linearIndependent_algebraMap_comp_iff`),
sums (`extendSpan_iSup`, `extendSpan_sup`) and intersections (`extendSpan_inf`), reflects inclusion
(`extendSpan_le_extendSpan_iff`, `extendVec_mem_extendSpan_iff`), commutes with images under
matrices over `K` (`map_extendSpan`, `linImage_extendSpan`), and so preserves shrinkage
(`linShrinkage_extendSpan`). Hence a `K`-subspace whose `L`-span is the smallest shrunk subspace
over `L` is the smallest shrunk subspace over `K` (`isSmallestShrunkMaps_of_extendSpan`). In
particular, the `ℚ`-span of the columns of the oracle's rational answer is the smallest rational
shrunk subspace (`ShrunkSubspaceOracle.isSmallestShrunkMaps_run`).

## Level F

`dichotomyF F BV Us` takes a basis `BV` of `V` and spanning lists `Us` of the `Uᵢ ≤ V`. It selects
bases `Bᵢ` of the `Uᵢ` (`basisF`, by cslib-frontier's `rationalElim`) and computes their inclusion
matrices `Cᵢ` in `V`-coordinates (`coordsF`, by `ratSolve`). It clears denominators separately in
each inclusion matrix (`inclDen`, `inclInt`) and builds the integer block matrices
(`dichotomyMatrices`). It then calls the oracle and sends the block components of the returned
columns through the inclusions (`blockVec`). Its correctness, `span_dichotomyF`: the output spans
the least maximizer `W*` for the family `Uᵢ` viewed inside `V`. Realized through `realize`, the
output spans the rational cut `ratCut X ρ` and the real cut `realCut X ρ` of Step 2
(`map_span_dichotomyF_eq_ratCut`, `span_realize_dichotomyF_eq_realCut`, `Shell/Branch.lean`).

## Notes

* The hypothesis `R > 0` of Lemma 7 is not needed for the correspondence of the least maximizers.
  It is needed only for `W = W(P(W))` at every maximizer `W` (`blockCut_blockLift_of_eq`).
* The linear independence of `BV` is needed: it makes the number `d` of copies in `P₀` equal to
  `dim V`.
* Heights are not treated here. This covers the denominator bound `exp(O(N⁵ log(2MN)))` of
  [FSG23] and the height bound `(md)^{O(1)} (H + 1)` of Lemma 7.
-/

namespace SingleExponentialLIP

open Submodule Module
open scoped Matrix

/-! ### Images under spans of linear maps, and shrinkage -/

section Maps

variable {K : Type*} [Field K]
variable {P₀ Q₀ : Type*} [AddCommGroup P₀] [Module K P₀] [AddCommGroup Q₀] [Module K Q₀]
variable {γ : Type*}

/-- The image `A(P) = Σ_g E_g(P)` of a subspace `P` under the span `A` of a family of linear
maps `E_g`. -/
def linImage (E : γ → P₀ →ₗ[K] Q₀) (P : Submodule K P₀) : Submodule K Q₀ :=
  ⨆ g, P.map (E g)

/-- The shrinkage `dim P − dim A(P)`. -/
noncomputable def linShrinkage (E : γ → P₀ →ₗ[K] Q₀) (P : Submodule K P₀) : ℤ :=
  (finrank K P : ℤ) - finrank K (linImage E P)

/-- `P` is the smallest subspace of maximal shrinkage (the smallest shrunk subspace of
[FSG23]): its shrinkage is maximal, and it lies in every subspace of maximal shrinkage. -/
def IsSmallestShrunkMaps (E : γ → P₀ →ₗ[K] Q₀) (P : Submodule K P₀) : Prop :=
  (∀ P', linShrinkage E P' ≤ linShrinkage E P) ∧
    ∀ P', linShrinkage E P' = linShrinkage E P → P ≤ P'

/-- `P ↦ A(P)` is monotone. -/
theorem linImage_mono (E : γ → P₀ →ₗ[K] Q₀) : Monotone (linImage E) :=
  fun _ _ h => iSup_mono fun _ => map_mono h

/-- Scaling each map by a nonzero constant does not change the image. -/
theorem linImage_smul (E : γ → P₀ →ₗ[K] Q₀) {c : γ → K} (hc : ∀ g, c g ≠ 0)
    (P : Submodule K P₀) : linImage (fun g => c g • E g) P = linImage E P :=
  iSup_congr fun g => Submodule.map_smul (E g) P (c g) (hc g)

end Maps

/-! ### The correspondence (11) -/

section Correspondence

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {ι : Type*}
variable {P₀ Q₀ : Type*} [AddCommGroup P₀] [Module K P₀] [AddCommGroup Q₀] [Module K Q₀]
variable {τ γ : Type*}

/-- `W(P) = Σ_{i,j} pr_{i,j}(P)`: the span of the block components of `P`, sent into `V`. -/
def blockCut (pr : ι → τ → P₀ →ₗ[K] V) (P : Submodule K P₀) : Submodule K V :=
  ⨆ i, ⨆ j, P.map (pr i j)

/-- `P(W)`: the vectors all of whose block components lie in `W`. -/
def blockLift (pr : ι → τ → P₀ →ₗ[K] V) (W : Submodule K V) : Submodule K P₀ :=
  ⨅ i, ⨅ j, W.comap (pr i j)

/-- `P ↦ W(P)` is monotone. -/
theorem blockCut_mono (pr : ι → τ → P₀ →ₗ[K] V) : Monotone (blockCut pr) :=
  fun _ _ h => iSup_mono fun _ => iSup_mono fun _ => map_mono h

/-- `W ↦ P(W)` is monotone. -/
theorem blockLift_mono (pr : ι → τ → P₀ →ₗ[K] V) : Monotone (blockLift pr) :=
  fun _ _ h => iInf_mono fun _ => iInf_mono fun _ => comap_mono h

/-- Eq. (11), second part: `P ⊆ P(W(P))`. -/
theorem le_blockLift_blockCut (pr : ι → τ → P₀ →ₗ[K] V) (P : Submodule K P₀) :
    P ≤ blockLift pr (blockCut pr P) := by
  intro x hx
  simp only [blockLift, mem_iInf, mem_comap]
  exact fun i j => mem_iSup_of_mem i (mem_iSup_of_mem j (mem_map_of_mem hx))

/-- `W(P(W)) ⊆ W`. -/
theorem blockCut_blockLift_le (pr : ι → τ → P₀ →ₗ[K] V) (W : Submodule K V) :
    blockCut pr (blockLift pr W) ≤ W :=
  iSup_le fun i => iSup_le fun j => map_le_iff_le_comap.2 (iInf_le_of_le i (iInf_le _ j))

variable [Fintype ι]

/-- The dimension identities of the block construction in the proof of Lemma 7:
`dim P(W) = d Σᵢ dim(Uᵢ ∩ W)` and `dim A(P) = R dim W(P)`. They are all that the
correspondence between the two maximization problems uses. -/
structure IsBlockSystem (U : ι → Submodule K V) (pr : ι → τ → P₀ →ₗ[K] V)
    (E : γ → P₀ →ₗ[K] Q₀) : Prop where
  /-- `dim P(W) = d Σᵢ dim(Uᵢ ∩ W)`. -/
  finrank_blockLift : ∀ W, finrank K (blockLift pr W) = finrank K V * ∑ i, finrank K ↥(U i ⊓ W)
  /-- `dim A(P) = R dim W(P)`. -/
  finrank_linImage : ∀ P, finrank K (linImage E P) = totalRank U * finrank K (blockCut pr P)

namespace IsBlockSystem

variable [FiniteDimensional K V] [FiniteDimensional K P₀]
variable {U : ι → Submodule K V} {pr : ι → τ → P₀ →ₗ[K] V} {E : γ → P₀ →ₗ[K] Q₀}

omit [FiniteDimensional K V] in
/-- `dim P − dim A(P) ≤ f(W(P))`. -/
theorem linShrinkage_le_dichotomyObjective (h : IsBlockSystem U pr E) (P : Submodule K P₀) :
    linShrinkage E P ≤ dichotomyObjective U (blockCut pr P) := by
  have h1 : finrank K P ≤ finrank K (blockLift pr (blockCut pr P)) :=
    Submodule.finrank_mono (le_blockLift_blockCut pr P)
  rw [h.finrank_blockLift] at h1
  have h1' : (finrank K P : ℤ) ≤
      (finrank K V : ℤ) * ∑ i, (finrank K ↥(U i ⊓ blockCut pr P) : ℤ) := by exact_mod_cast h1
  unfold linShrinkage dichotomyObjective
  rw [h.finrank_linImage]
  push_cast
  linarith

omit [FiniteDimensional K P₀] in
/-- `f(W) ≤ dim P(W) − dim A(P(W))`. -/
theorem dichotomyObjective_le_linShrinkage (h : IsBlockSystem U pr E) (W : Submodule K V) :
    dichotomyObjective U W ≤ linShrinkage E (blockLift pr W) := by
  have h1 : finrank K (blockCut pr (blockLift pr W)) ≤ finrank K W :=
    Submodule.finrank_mono (blockCut_blockLift_le pr W)
  have h2 : (totalRank U : ℤ) * finrank K (blockCut pr (blockLift pr W)) ≤
      (totalRank U : ℤ) * finrank K W :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (by positivity)
  unfold linShrinkage dichotomyObjective
  rw [h.finrank_blockLift, h.finrank_linImage]
  push_cast
  linarith

/-- Every shrinkage is at most `δ`. -/
theorem linShrinkage_le_dichotomyMax (h : IsBlockSystem U pr E) (P : Submodule K P₀) :
    linShrinkage E P ≤ dichotomyMax U :=
  (h.linShrinkage_le_dichotomyObjective P).trans (dichotomyObjective_le_dichotomyMax U _)

/-- `P(W*)` has shrinkage `δ`. -/
theorem linShrinkage_blockLift_leastMaximizer (h : IsBlockSystem U pr E) :
    linShrinkage E (blockLift pr (leastMaximizer U)) = dichotomyMax U :=
  le_antisymm (h.linShrinkage_le_dichotomyMax _)
    ((dichotomyObjective_leastMaximizer U).symm.le.trans (h.dichotomyObjective_le_linShrinkage _))

/-- **The two maxima coincide**: the maximal shrinkage is `δ = max f`. -/
theorem isGreatest_range_linShrinkage (h : IsBlockSystem U pr E) :
    IsGreatest (Set.range (linShrinkage E)) (dichotomyMax U) :=
  ⟨⟨_, h.linShrinkage_blockLift_leastMaximizer⟩, by
    rintro _ ⟨P, rfl⟩
    exact h.linShrinkage_le_dichotomyMax P⟩

/-- A maximizer `P` of the shrinkage satisfies `P = P(W(P))` (equality in the first bound). -/
theorem blockLift_blockCut_of_eq (h : IsBlockSystem U pr E) {P : Submodule K P₀}
    (hP : linShrinkage E P = dichotomyMax U) : blockLift pr (blockCut pr P) = P := by
  have hle := le_blockLift_blockCut pr P
  have hmono : finrank K P ≤ finrank K (blockLift pr (blockCut pr P)) := Submodule.finrank_mono hle
  have h2 := dichotomyObjective_le_dichotomyMax U (blockCut pr P)
  unfold linShrinkage at hP
  unfold dichotomyObjective at h2
  rw [h.finrank_linImage] at hP
  rw [h.finrank_blockLift] at hmono
  have hmono' : (finrank K P : ℤ) ≤
      (finrank K V : ℤ) * ∑ i, (finrank K ↥(U i ⊓ blockCut pr P) : ℤ) := by exact_mod_cast hmono
  push_cast at hP
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [h.finrank_blockLift]
  have : (finrank K P : ℤ) =
      (finrank K V : ℤ) * ∑ i, (finrank K ↥(U i ⊓ blockCut pr P) : ℤ) := by linarith
  exact_mod_cast this

/-- If `P` maximizes the shrinkage, `W(P)` maximizes the objective of Eq. (10). -/
theorem dichotomyObjective_blockCut_of_eq (h : IsBlockSystem U pr E) {P : Submodule K P₀}
    (hP : linShrinkage E P = dichotomyMax U) :
    dichotomyObjective U (blockCut pr P) = dichotomyMax U :=
  le_antisymm (dichotomyObjective_le_dichotomyMax U _)
    (hP.symm.le.trans (h.linShrinkage_le_dichotomyObjective P))

/-- If `W` maximizes the objective of Eq. (10), `P(W)` maximizes the shrinkage. -/
theorem linShrinkage_blockLift_of_eq (h : IsBlockSystem U pr E) {W : Submodule K V}
    (hW : dichotomyObjective U W = dichotomyMax U) :
    linShrinkage E (blockLift pr W) = dichotomyMax U :=
  le_antisymm (h.linShrinkage_le_dichotomyMax _)
    (hW.symm.le.trans (h.dichotomyObjective_le_linShrinkage W))

/-- A maximizer `W` of the objective satisfies `W = W(P(W))` when `R > 0` (equality in the
second bound). -/
theorem blockCut_blockLift_of_eq (h : IsBlockSystem U pr E) (hR : 0 < totalRank U)
    {W : Submodule K V} (hW : dichotomyObjective U W = dichotomyMax U) :
    blockCut pr (blockLift pr W) = W := by
  refine Submodule.eq_of_le_of_finrank_eq (blockCut_blockLift_le pr W) ?_
  have h1 := h.linShrinkage_blockLift_of_eq hW
  rw [← hW] at h1
  unfold linShrinkage dichotomyObjective at h1
  rw [h.finrank_blockLift, h.finrank_linImage] at h1
  push_cast at h1
  have h2 : (totalRank U : ℤ) * finrank K (blockCut pr (blockLift pr W)) =
      (totalRank U : ℤ) * finrank K W := by linarith
  have hR' : (totalRank U : ℤ) ≠ 0 := by exact_mod_cast hR.ne'
  exact_mod_cast mul_left_cancel₀ hR' h2

/-- The smallest shrunk subspace has shrinkage `δ`. -/
theorem linShrinkage_eq_of_isSmallestShrunkMaps (h : IsBlockSystem U pr E) {P : Submodule K P₀}
    (hP : IsSmallestShrunkMaps E P) : linShrinkage E P = dichotomyMax U :=
  le_antisymm (h.linShrinkage_le_dichotomyMax P)
    (h.linShrinkage_blockLift_leastMaximizer.symm.le.trans (hP.1 _))

/-- **The least maximizers correspond.** For the smallest shrunk subspace `P*`,
`W(P*) = W*` is the least maximizer of the objective of Eq. (10). -/
theorem blockCut_eq_leastMaximizer (h : IsBlockSystem U pr E) {P : Submodule K P₀}
    (hP : IsSmallestShrunkMaps E P) : blockCut pr P = leastMaximizer U := by
  have hδ := h.linShrinkage_eq_of_isSmallestShrunkMaps hP
  apply le_antisymm
  · have hle : P ≤ blockLift pr (leastMaximizer U) :=
      hP.2 _ (by rw [hδ, h.linShrinkage_blockLift_leastMaximizer])
    exact (blockCut_mono pr hle).trans (blockCut_blockLift_le pr _)
  · exact leastMaximizer_le U (h.dichotomyObjective_blockCut_of_eq hδ)

/-- The smallest shrunk subspace is `P(W*)`. -/
theorem eq_blockLift_leastMaximizer (h : IsBlockSystem U pr E) {P : Submodule K P₀}
    (hP : IsSmallestShrunkMaps E P) : P = blockLift pr (leastMaximizer U) := by
  rw [← h.blockCut_eq_leastMaximizer hP,
    h.blockLift_blockCut_of_eq (h.linShrinkage_eq_of_isSmallestShrunkMaps hP)]

/-- `P(W*)` is the smallest shrunk subspace; in particular one exists. -/
theorem isSmallestShrunkMaps_blockLift (h : IsBlockSystem U pr E) :
    IsSmallestShrunkMaps E (blockLift pr (leastMaximizer U)) := by
  refine ⟨fun P' => by
    rw [h.linShrinkage_blockLift_leastMaximizer]
    exact h.linShrinkage_le_dichotomyMax P', fun P' hP' => ?_⟩
  rw [h.linShrinkage_blockLift_leastMaximizer] at hP'
  rw [← h.blockLift_blockCut_of_eq hP']
  exact blockLift_mono pr (leastMaximizer_le U (h.dichotomyObjective_blockCut_of_eq hP'))

omit [FiniteDimensional K V] [FiniteDimensional K P₀] in
/-- Transport of the dimension identities along a change of coordinates: a linear equivalence
`P₀' ≃ P₀` on the input side, an injective map `Q₀' → Q₀` on the output side, a reindexing of the
maps and nonzero scalings of them. -/
theorem comp_equiv {P₀' Q₀' γ' : Type*} [AddCommGroup P₀'] [Module K P₀'] [AddCommGroup Q₀']
    [Module K Q₀'] (h : IsBlockSystem U pr E) (eP : P₀' ≃ₗ[K] P₀) (eQ : Q₀' →ₗ[K] Q₀)
    (heQ : Function.Injective eQ) (E' : γ' → P₀' →ₗ[K] Q₀') (σ : γ' ≃ γ) (c : γ' → K)
    (hc : ∀ g, c g ≠ 0) (hE : ∀ g, eQ ∘ₗ E' g = c g • (E (σ g) ∘ₗ (eP : P₀' →ₗ[K] P₀))) :
    IsBlockSystem U (fun i j => pr i j ∘ₗ (eP : P₀' →ₗ[K] P₀)) E' where
  finrank_blockLift W := by
    have hlift : blockLift (fun i j => pr i j ∘ₗ (eP : P₀' →ₗ[K] P₀)) W =
        (blockLift pr W).comap (eP : P₀' →ₗ[K] P₀) := by
      simp only [blockLift, Submodule.comap_comp, Submodule.comap_iInf]
    rw [hlift, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, h.finrank_blockLift]
  finrank_linImage P' := by
    have hcut : blockCut (fun i j => pr i j ∘ₗ (eP : P₀' →ₗ[K] P₀)) P' =
        blockCut pr (P'.map (eP : P₀' →ₗ[K] P₀)) := by
      simp only [blockCut, Submodule.map_comp]
    have himg : (linImage E' P').map eQ = linImage E (P'.map (eP : P₀' →ₗ[K] P₀)) := by
      unfold linImage
      rw [Submodule.map_iSup]
      have hg : ∀ g, (P'.map (E' g)).map eQ = (P'.map (eP : P₀' →ₗ[K] P₀)).map (E (σ g)) :=
        fun g => by
          rw [← Submodule.map_comp, hE, Submodule.map_smul _ _ _ (hc g), Submodule.map_comp]
      simp_rw [hg]
      exact σ.iSup_comp (g := fun g => (P'.map (eP : P₀' →ₗ[K] P₀)).map (E g))
    rw [hcut, ← h.finrank_linImage, ← himg,
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective eQ heQ _)]

end IsBlockSystem

end Correspondence

/-! ### Dimension of products of subspaces -/

section PiSubmodule

variable {K : Type*} [Field K] {ι : Type*} {φ : ι → Type*} [∀ i, AddCommGroup (φ i)]
  [∀ i, Module K (φ i)]

/-- `Π_{i ∈ univ} pᵢ` is linearly equivalent to the product of the `pᵢ`. -/
def piSubmoduleEquiv (p : (i : ι) → Submodule K (φ i)) :
    ↥(pi Set.univ p) ≃ₗ[K] ((i : ι) → ↥(p i)) where
  toFun x i := ⟨(x : (i : ι) → φ i) i, (mem_pi.1 x.2) i (Set.mem_univ i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨fun i => (y i : φ i), mem_pi.2 fun i _ => (y i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `dim Π_{i} pᵢ = Σᵢ dim pᵢ`. -/
theorem finrank_pi_univ [Fintype ι] [∀ i, FiniteDimensional K (φ i)]
    (p : (i : ι) → Submodule K (φ i)) :
    finrank K (pi Set.univ p) = ∑ i, finrank K (p i) := by
  rw [LinearEquiv.finrank_eq (piSubmoduleEquiv p), Module.finrank_pi_fintype]

end PiSubmodule

/-! ### The block model -/

section BlockModel

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {ι : Type*}
variable {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
variable (inc : (i : ι) → X i →ₗ[K] V) (τ ρ : Type*)

/-- `pr_{i,j}`: the component of block `(i, j)` of `P₀ = Πᵢ Xᵢ^τ`, sent into `V` through the
inclusion `incᵢ`. -/
def blockProj (i : ι) (j : τ) : ((i : ι) → τ → X i) →ₗ[K] V :=
  inc i ∘ₗ (LinearMap.proj j : (τ → X i) →ₗ[K] X i) ∘ₗ
    (LinearMap.proj i : ((i : ι) → τ → X i) →ₗ[K] τ → X i)

/-- The block maps with one nonzero block: block `(i, j)` of `P₀` through `incᵢ` into copy `k`
of `V` in `Q₀ = V^ρ`. -/
def blockMap [DecidableEq ρ] (g : ι × τ × ρ) : ((i : ι) → τ → X i) →ₗ[K] (ρ → V) :=
  LinearMap.single K (fun _ : ρ => V) g.2.2 ∘ₗ blockProj inc τ g.1 g.2.1

variable {inc τ ρ}

/-- `pr_{i,j} x = incᵢ (x_{i,j})`. -/
@[simp] theorem blockProj_apply (i : ι) (j : τ) (x : (i : ι) → τ → X i) :
    blockProj inc τ i j x = inc i (x i j) := rfl

/-- Eq. (11), first part: `A(P) = W(P)^{⊕R}`. Every output copy is used independently. -/
theorem linImage_blockMap [DecidableEq ρ] [Finite ρ] (P : Submodule K ((i : ι) → τ → X i)) :
    linImage (blockMap inc τ ρ) P = pi Set.univ fun _ : ρ => blockCut (blockProj inc τ) P := by
  rw [← iSup_map_single]
  apply le_antisymm
  · refine iSup_le fun g => ?_
    refine le_iSup_of_le g.2.2 ?_
    rw [blockMap, Submodule.map_comp]
    exact map_mono (le_iSup_of_le g.1 (le_iSup_of_le g.2.1 le_rfl))
  · refine iSup_le fun k => ?_
    rw [blockCut, Submodule.map_iSup]
    refine iSup_le fun i => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun j => ?_
    rw [← Submodule.map_comp]
    exact le_iSup_of_le (i, j, k) le_rfl

/-- `dim A(P) = |ρ| dim W(P)`. -/
theorem finrank_linImage_blockMap [FiniteDimensional K V] [DecidableEq ρ] [Fintype ρ]
    (P : Submodule K ((i : ι) → τ → X i)) :
    finrank K (linImage (blockMap inc τ ρ) P) =
      Fintype.card ρ * finrank K (blockCut (blockProj inc τ) P) := by
  rw [linImage_blockMap, finrank_pi_univ, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- `P(W) = Πᵢ (incᵢ⁻¹ W)^τ`. -/
theorem blockLift_blockProj (W : Submodule K V) :
    blockLift (blockProj inc τ) W =
      pi Set.univ fun i => pi Set.univ fun _ : τ => W.comap (inc i) := by
  ext x
  simp only [blockLift, mem_iInf, mem_comap, mem_pi, Set.mem_univ, true_implies, blockProj_apply]

/-- For an injective map, `dim f⁻¹(W) = dim(range f ∩ W)`. -/
theorem finrank_comap_of_injective {Y : Type*} [AddCommGroup Y] [Module K Y] (f : Y →ₗ[K] V)
    (hf : Function.Injective f) (W : Submodule K V) :
    finrank K (W.comap f) = finrank K ↥(LinearMap.range f ⊓ W) := by
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf (W.comap f)), map_comap_eq]

/-- `dim P(W) = |τ| Σᵢ dim(range incᵢ ∩ W)` for injective inclusions. -/
theorem finrank_blockLift_blockProj [Fintype ι] [FiniteDimensional K V] [Fintype τ]
    [∀ i, FiniteDimensional K (X i)] (hinc : ∀ i, Function.Injective (inc i)) (W : Submodule K V) :
    finrank K (blockLift (blockProj inc τ) W) =
      Fintype.card τ * ∑ i, finrank K ↥(LinearMap.range (inc i) ⊓ W) := by
  rw [blockLift_blockProj, finrank_pi_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finrank_pi_univ, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    finrank_comap_of_injective _ (hinc i)]

/-- `W(P(W)) = Σᵢ (Uᵢ ∩ W)` in the block model (with at least one copy). -/
theorem blockCut_blockLift_blockProj [Nonempty τ] {U : ι → Submodule K V}
    (hU : ∀ i, LinearMap.range (inc i) = U i) (W : Submodule K V) :
    blockCut (blockProj inc τ) (blockLift (blockProj inc τ) W) = ⨆ i, U i ⊓ W := by
  classical
  have key : ∀ i j, (blockLift (blockProj inc τ) W).map (blockProj inc τ i j) = U i ⊓ W := by
    intro i j
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [blockLift_blockProj] at hx
      have hxij : x i j ∈ W.comap (inc i) :=
        (mem_pi.1 ((mem_pi.1 hx) i (Set.mem_univ i))) j (Set.mem_univ j)
      rw [blockProj_apply, ← hU i]
      exact ⟨LinearMap.mem_range_self _ _, hxij⟩
    · rintro y ⟨hyU, hyW⟩
      rw [← hU i] at hyU
      obtain ⟨z, rfl⟩ := hyU
      refine ⟨Pi.single i (Pi.single j z), ?_, ?_⟩
      · rw [blockLift_blockProj]
        refine mem_pi.2 fun i' _ => mem_pi.2 fun j' _ => ?_
        by_cases hi : i' = i
        · subst hi
          by_cases hj : j' = j
          · subst hj
            simpa using hyW
          · simp [hj]
        · simp [hi]
      · simp
  simp only [blockCut, key, iSup_const]

/-- Shrinking `W` to `W(P(W))` preserves every intersection `Uᵢ ∩ W`. -/
theorem inf_blockCut_blockLift_blockProj [Nonempty τ] {U : ι → Submodule K V}
    (hU : ∀ i, LinearMap.range (inc i) = U i) (W : Submodule K V) (i : ι) :
    U i ⊓ blockCut (blockProj inc τ) (blockLift (blockProj inc τ) W) = U i ⊓ W := by
  rw [blockCut_blockLift_blockProj hU]
  exact le_antisymm (inf_le_inf_left _ (iSup_le fun _ => inf_le_right))
    (le_inf inf_le_left (le_iSup_of_le i le_rfl))

/-- **The block model satisfies the dimension identities**, when `incᵢ` is injective with range
`Uᵢ`, `|τ| = d` and `|ρ| = R`. -/
theorem isBlockSystem_blockMap [Fintype ι] [FiniteDimensional K V] [Fintype τ] [Fintype ρ]
    [DecidableEq ρ] [∀ i, FiniteDimensional K (X i)] (hinc : ∀ i, Function.Injective (inc i))
    {U : ι → Submodule K V} (hU : ∀ i, LinearMap.range (inc i) = U i)
    (hτ : Fintype.card τ = finrank K V) (hρ : Fintype.card ρ = totalRank U) :
    IsBlockSystem U (blockProj inc τ) (blockMap inc τ ρ) where
  finrank_blockLift W := by
    rw [finrank_blockLift_blockProj hinc, hτ]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [hU i])
  finrank_linImage P := by rw [finrank_linImage_blockMap, hρ]

end BlockModel

/-! ### The paper's construction -/

section Paper

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {ι : Type*} [Fintype ι] (U : ι → Submodule K V)

/-- The block components `pr_{i,j}` of `P₀ = ⊕ᵢ Uᵢ^{⊕d}`, through the inclusions `Uᵢ ↪ V`. -/
noncomputable abbrev paperProj :
    ι → Fin (finrank K V) → ((i : ι) → Fin (finrank K V) → ↥(U i)) →ₗ[K] V :=
  blockProj (fun i => (U i).subtype) (Fin (finrank K V))

/-- The block maps `P₀ = ⊕ᵢ Uᵢ^{⊕d} → Q₀ = V^{⊕R}` with one nonzero block, an inclusion
`Uᵢ ↪ V` from one copy of `Uᵢ` to one copy of `V`. -/
noncomputable abbrev paperMap :
    ι × Fin (finrank K V) × Fin (totalRank U) →
      ((i : ι) → Fin (finrank K V) → ↥(U i)) →ₗ[K] (Fin (totalRank U) → V) :=
  blockMap (fun i => (U i).subtype) (Fin (finrank K V)) (Fin (totalRank U))

/-- **Lemma 7, the reduction to shrunk subspaces.** The construction of the paper satisfies the
dimension identities of `IsBlockSystem`. -/
theorem isBlockSystem_paper : IsBlockSystem U (paperProj U) (paperMap U) :=
  isBlockSystem_blockMap (fun i => (U i).injective_subtype) (fun i => (U i).range_subtype)
    (Fintype.card_fin _) (Fintype.card_fin _)

/-- **Lemma 7 via [FSG23].** In the construction of the paper, the smallest shrunk subspace `P*`
of the space of block maps satisfies `W(P*) = W*`, the least maximizer of Eq. (10). -/
theorem blockCut_paperProj_eq_leastMaximizer
    {P : Submodule K ((i : ι) → Fin (finrank K V) → ↥(U i))}
    (hP : IsSmallestShrunkMaps (paperMap U) P) : blockCut (paperProj U) P = leastMaximizer U :=
  (isBlockSystem_paper U).blockCut_eq_leastMaximizer hP

end Paper

/-! ### Base change of coordinate subspaces along a field extension -/

section BaseChange

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {κ : Type*} [Fintype κ]

variable (L) in
/-- Coordinatewise extension of scalars `K^κ → L^κ`. -/
def extendVec : (κ → K) →ₗ[K] (κ → L) := (Algebra.linearMap K L).compLeft κ

omit [Fintype κ] in
/-- `extendVec` applies `algebraMap K L` to each coordinate. -/
@[simp] theorem extendVec_apply (v : κ → K) (a : κ) :
    extendVec L v a = algebraMap K L (v a) := rfl

variable (L) in
/-- The `L`-span `P ⊗ L` of a `K`-subspace `P ≤ K^κ` inside `L^κ`. -/
def extendSpan (P : Submodule K (κ → K)) : Submodule L (κ → L) :=
  span L (extendVec L '' (P : Set (κ → K)))

omit [Fintype κ] in
/-- The `L`-span of a `K`-span. -/
theorem extendSpan_span (S : Set (κ → K)) :
    extendSpan L (span K S) = span L (extendVec L '' S) := by
  unfold extendSpan
  rw [← Submodule.map_coe, Submodule.map_span, Submodule.span_span_of_tower]

omit [Fintype κ] in
/-- Base change is monotone. -/
theorem extendSpan_mono {P P' : Submodule K (κ → K)} (h : P ≤ P') :
    extendSpan L P ≤ extendSpan L P' :=
  span_mono (Set.image_mono h)

/-- **Base change preserves dimension**: `dim_L (P ⊗ L) = dim_K P`. -/
theorem finrank_extendSpan (P : Submodule K (κ → K)) :
    finrank L (extendSpan L P) = finrank K P := by
  set b := Module.finBasis K P
  set v : Fin (finrank K P) → κ → K := fun i => (b i : κ → K)
  have hv : LinearIndependent K v := b.linearIndependent.map' P.subtype P.ker_subtype
  have hP : P = span K (Set.range v) := by
    have h1 : span K (Set.range v) = (span K (Set.range b)).map P.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [h1, b.span_eq, Submodule.map_subtype_top]
  have hspan : extendSpan L P = span L (Set.range fun i => algebraMap K L ∘ v i) := by
    conv_lhs => rw [hP]
    rw [extendSpan_span, ← Set.range_comp]
    rfl
  rw [hspan, finrank_span_eq_card (linearIndependent_algebraMap_comp_iff.2 hv),
    Fintype.card_fin]

omit [Fintype κ] in
/-- Base change commutes with sums of families of subspaces. -/
theorem extendSpan_iSup {β : Sort*} (P : β → Submodule K (κ → K)) :
    extendSpan L (⨆ b, P b) = ⨆ b, extendSpan L (P b) := by
  rw [Submodule.iSup_eq_span, extendSpan_span, Set.image_iUnion, Submodule.span_iUnion]
  rfl

omit [Fintype κ] in
/-- Base change commutes with sums. -/
theorem extendSpan_sup (P P' : Submodule K (κ → K)) :
    extendSpan L (P ⊔ P') = extendSpan L P ⊔ extendSpan L P' := by
  have h : P ⊔ P' = span K ((P : Set (κ → K)) ∪ P') := by
    rw [Submodule.span_union, span_eq, span_eq]
  rw [h, extendSpan_span, Set.image_union, Submodule.span_union]
  rfl

/-- **Base change reflects inclusion.** -/
theorem extendSpan_le_extendSpan_iff {P P' : Submodule K (κ → K)} :
    extendSpan L P ≤ extendSpan L P' ↔ P ≤ P' := by
  refine ⟨fun h => ?_, extendSpan_mono⟩
  have h1 : extendSpan L (P ⊔ P') = extendSpan L P' := by
    rw [extendSpan_sup, sup_eq_right.2 h]
  have h2 : finrank K ↥(P ⊔ P') = finrank K P' := by
    rw [← finrank_extendSpan (L := L), h1, finrank_extendSpan]
  exact le_sup_left.trans (Submodule.eq_of_le_of_finrank_eq le_sup_right h2.symm).symm.le

/-- Base change is injective on subspaces. -/
theorem extendSpan_injective : Function.Injective (extendSpan (κ := κ) (K := K) L) :=
  fun _ _ h => le_antisymm (extendSpan_le_extendSpan_iff.1 h.le)
    (extendSpan_le_extendSpan_iff.1 h.ge)

/-- **Base change commutes with intersections.** -/
theorem extendSpan_inf (P P' : Submodule K (κ → K)) :
    extendSpan L (P ⊓ P') = extendSpan L P ⊓ extendSpan L P' := by
  apply Submodule.eq_of_le_of_finrank_eq
    (le_inf (extendSpan_mono inf_le_left) (extendSpan_mono inf_le_right))
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (extendSpan L P) (extendSpan L P')
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq P P'
  rw [← extendSpan_sup, finrank_extendSpan, finrank_extendSpan, finrank_extendSpan] at h1
  rw [finrank_extendSpan]
  omega

/-- A rational vector lies in the `L`-span of a `K`-subspace only if it lies in the subspace. -/
theorem extendVec_mem_extendSpan_iff {P : Submodule K (κ → K)} {v : κ → K} :
    extendVec L v ∈ extendSpan L P ↔ v ∈ P := by
  constructor
  · intro h
    have : extendSpan L (span K {v}) ≤ extendSpan L P := by
      rw [extendSpan_span, Set.image_singleton, span_le, Set.singleton_subset_iff]
      exact h
    exact (span_singleton_le_iff_mem v P).1 (extendSpan_le_extendSpan_iff.1 this)
  · intro h
    exact subset_span (Set.mem_image_of_mem _ h)

/-- Extension of scalars commutes with matrix-vector products. -/
theorem mulVec_extendVec {μ : Type*} (M : Matrix μ κ K) (v : κ → K) :
    (M.map (algebraMap K L)) *ᵥ extendVec L v = extendVec L (M *ᵥ v) := by
  funext a
  exact (RingHom.map_mulVec (algebraMap K L) M v a).symm

/-- The image of a base-changed subspace under a base-changed matrix. -/
theorem map_extendSpan {μ : Type*} (M : Matrix μ κ K) (P : Submodule K (κ → K)) :
    (extendSpan L P).map (M.map (algebraMap K L)).mulVecLin =
      extendSpan L (P.map M.mulVecLin) := by
  unfold extendSpan
  rw [Submodule.map_span, Submodule.map_coe, ← Set.image_comp, ← Set.image_comp]
  congr 1
  refine Set.image_congr fun v _ => ?_
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  exact mulVec_extendVec M v

/-- The image under a base-changed space of matrices. -/
theorem linImage_extendSpan {γ μ : Type*} (A : γ → Matrix μ κ K) (P : Submodule K (κ → K)) :
    linImage (fun g => ((A g).map (algebraMap K L)).mulVecLin) (extendSpan L P) =
      extendSpan L (linImage (fun g => (A g).mulVecLin) P) := by
  unfold linImage
  rw [extendSpan_iSup]
  exact iSup_congr fun g => map_extendSpan (A g) P

/-- **Base change preserves shrinkage.** -/
theorem linShrinkage_extendSpan {γ μ : Type*} [Fintype μ] (A : γ → Matrix μ κ K)
    (P : Submodule K (κ → K)) :
    linShrinkage (fun g => ((A g).map (algebraMap K L)).mulVecLin) (extendSpan L P) =
      linShrinkage (fun g => (A g).mulVecLin) P := by
  unfold linShrinkage
  rw [linImage_extendSpan, finrank_extendSpan, finrank_extendSpan]

/-- **Descent of the smallest shrunk subspace.** If the `L`-span of a `K`-subspace `P` is the
smallest shrunk subspace of the base-changed matrix space, then `P` is the smallest shrunk
subspace over `K`. -/
theorem isSmallestShrunkMaps_of_extendSpan {γ μ : Type*} [Fintype μ] (A : γ → Matrix μ κ K)
    {P : Submodule K (κ → K)}
    (h : IsSmallestShrunkMaps (fun g => ((A g).map (algebraMap K L)).mulVecLin)
      (extendSpan L P)) :
    IsSmallestShrunkMaps (fun g => (A g).mulVecLin) P := by
  refine ⟨fun P' => ?_, fun P' hP' => ?_⟩
  · rw [← linShrinkage_extendSpan (L := L) A P', ← linShrinkage_extendSpan (L := L) A P]
    exact h.1 _
  · rw [← extendSpan_le_extendSpan_iff (L := L)]
    apply h.2
    rw [linShrinkage_extendSpan, linShrinkage_extendSpan, hP']

end BaseChange

namespace Algorithm

open Cslib.LinearAlgebra

variable {n : ℕ}

/-- The smallest shrunk subspace of [FSG23] (`Algorithm/Oracles.lean`) is the notion
`IsSmallestShrunkMaps` for the maps `x ↦ Aᵢ x`. -/
theorem isSmallestShrunk_iff {p m n : ℕ} (A : Fin p → Matrix (Fin m) (Fin n) ℂ)
    (U : Submodule ℂ (Fin n → ℂ)) :
    IsSmallestShrunk A U ↔ IsSmallestShrunkMaps (fun i => (A i).mulVecLin) U :=
  Iff.rfl

/-- **The oracle's answer, over `ℚ`.** The `ℚ`-span of the columns of the matrix returned by a
`ShrunkSubspaceOracle` is the smallest shrunk subspace of the rational matrix space: base change
to `ℂ` preserves dimensions, images and shrinkage, and reflects inclusion. -/
theorem ShrunkSubspaceOracle.isSmallestShrunkMaps_run (F : ShrunkSubspaceOracle) {p m n : ℕ}
    (A : Fin p → Matrix (Fin m) (Fin n) ℤ) :
    IsSmallestShrunkMaps (fun g => ((A g).map (Int.cast : ℤ → ℚ)).mulVecLin)
      (Submodule.span ℚ (Set.range fun j => fun i => F.run A i j)) := by
  apply isSmallestShrunkMaps_of_extendSpan (L := ℂ)
  have hA : (fun g => (((A g).map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ ℂ)).mulVecLin) =
      fun g => ((A g).map (Int.cast : ℤ → ℂ)).mulVecLin := by
    funext g
    congr 1
  have hP : extendSpan ℂ (Submodule.span ℚ (Set.range fun j => fun i => F.run A i j)) =
      Submodule.span ℂ (Set.range fun j => fun i => ((F.run A i j : ℚ) : ℂ)) := by
    rw [extendSpan_span, ← Set.range_comp]
    rfl
  rw [hA, hP]
  exact F.spec A


/-! ### Bases and coordinates by Bareiss elimination -/

section BasisCoords

/-- The table whose rows are the vectors of `L`. -/
abbrev rowTable (L : List (Vec n)) : RatTable := ⟨L.length, n, L.map fun v => List.ofFn v⟩

/-- The entries of `rowTable L`. -/
theorem rowTable_entry (L : List (Vec n)) (i : Fin L.length) (j : Fin n) :
    (rowTable L).entry i j = L.get i j := by
  simp [RatTable.entry]

/-- The rows of `rowTable L` are the vectors of `L`. -/
theorem rowTable_toMatrix (L : List (Vec n)) : (rowTable L).toMatrix = L.get := by
  funext i j
  exact rowTable_entry L i j

/-- Linear independence of `List.ofFn f`, as a family, is that of `f`. -/
theorem linearIndependent_get_ofFn_iff {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {m : ℕ} (f : Fin m → M) :
    LinearIndependent R (List.ofFn f).get ↔ LinearIndependent R f := by
  have h : (List.ofFn f).get = f ∘ finCongr List.length_ofFn := by
    funext i
    rw [List.get_ofFn]
    rfl
  rw [h, linearIndependent_equiv]

/-- The rows of `L` selected as pivot rows by cslib-frontier's verified Bareiss elimination
`rationalElim`. -/
def basisFam (L : List (Vec n)) : Fin (rationalElim (rowTable L)).pivotRows.length → Vec n :=
  fun a j => (rowTable L).entry (rationalElim (rowTable L)).pivotRows[a] j

/-- A basis of `span ℚ L` made of vectors of `L`: the pivot rows of `rationalElim`. -/
def basisF (L : List (Vec n)) : List (Vec n) := List.ofFn (basisFam L)

/-- The selected rows are linearly independent (`rationalElim_spec`). -/
theorem linearIndependent_basisF (L : List (Vec n)) : LinearIndependent ℚ (basisF L).get := by
  obtain ⟨-, -, -, -, -, -, -, -, hli, -⟩ := rationalElim_spec (rowTable L)
  rw [basisF, linearIndependent_get_ofFn_iff]
  exact hli

/-- The selected rows span the span of `L` (`rationalElim_spec`). -/
theorem span_basisF (L : List (Vec n)) :
    span ℚ (Set.range (basisF L).get) = span ℚ {x | x ∈ L} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hspan, -⟩ := rationalElim_spec (rowTable L)
  rw [Set.range_list_get, ← Set.range_list_get (l := L), ← rowTable_toMatrix L]
  have h : {x | x ∈ basisF L} = Set.range (basisFam L) := by
    ext x
    simp [basisF, List.mem_ofFn]
  rw [h]
  exact hspan

/-- The table whose columns are the vectors of `BV`: entry `(a, k)` is `BV[k] a`. -/
abbrev colTable (BV : List (Vec n)) : RatTable :=
  ⟨n, BV.length, List.ofFn fun a : Fin n => List.ofFn fun k : Fin BV.length => BV.get k a⟩

/-- The entries of `colTable BV`. -/
theorem colTable_entry (BV : List (Vec n)) (a : Fin n) (k : Fin BV.length) :
    (colTable BV).entry a k = BV.get k a := by
  simp [RatTable.entry]

/-- The coordinates of `u` in the list `BV`: a solution of `Σₖ cₖ BV[k] = u` returned by
cslib-frontier's verified Bareiss solver `ratSolve` (zero if there is none). -/
def coordsF (BV : List (Vec n)) (u : Vec n) : Fin BV.length → ℚ :=
  fun k => ((ratSolve ⟨colTable BV, List.ofFn u⟩).solution.getD []).getD k 0

/-- For `u ∈ ⟨BV⟩`, `coordsF BV u` are coordinates of `u` (`ratSolve_spec`). -/
theorem sum_coordsF_smul (BV : List (Vec n)) {u : Vec n} (hu : u ∈ span ℚ {x | x ∈ BV}) :
    ∑ k, coordsF BV u k • BV.get k = u := by
  obtain ⟨hsol, hnone⟩ := ratSolve_spec ⟨colTable BV, List.ofFn u⟩
  have hrhs : ∀ a : Fin n, (List.ofFn u).getD a.val 0 = u a := fun a => by
    simp
  have hmul : ∀ c : Fin BV.length → ℚ, (colTable BV).toMatrix *ᵥ c = ∑ k, c k • BV.get k := by
    intro c
    funext a
    simp only [Matrix.mulVec, dotProduct, RatTable.toMatrix_apply, colTable_entry,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hex : ∃ x : Fin BV.length → ℚ, (colTable BV).toMatrix *ᵥ x =
      fun a : Fin n => (List.ofFn u).getD a.val 0 := by
    rw [← Set.range_list_get, mem_span_range_iff_exists_fun] at hu
    obtain ⟨c, hc⟩ := hu
    refine ⟨c, ?_⟩
    rw [hmul, hc]
    funext a
    rw [hrhs]
  obtain ⟨x, hx⟩ : ∃ x, (ratSolve ⟨colTable BV, List.ofFn u⟩).solution = some x := by
    rcases h : (ratSolve ⟨colTable BV, List.ofFn u⟩).solution with _ | x
    · exact absurd (hnone.1 h) (not_not.2 hex)
    · exact ⟨x, rfl⟩
  obtain ⟨-, hxsol⟩ := hsol x hx
  have hco : coordsF BV u = fun k : Fin BV.length => x.getD k.val 0 := by
    funext k
    simp only [coordsF, hx, Option.getD_some]
  rw [hco, ← hmul]
  funext a
  rw [congrFun hxsol a, hrhs]

end BasisCoords

/-! ### The Level-F computation of Lemma 7 -/

section Construction

variable (BV : List (Vec n)) (Us : List (List (Vec n)))

/-- The bases `Bᵢ` of the spans `Uᵢ = ⟨Us[i]⟩`, selected by Bareiss elimination. -/
def blockBasis (i : Fin Us.length) : List (Vec n) := basisF (Us.get i)

/-- `rᵢ = dim Uᵢ`. -/
abbrev blockRank (i : Fin Us.length) : ℕ := (blockBasis Us i).length

/-- `R = Σᵢ dim Uᵢ`. -/
abbrev rankSum : ℕ := ∑ i, blockRank Us i

/-- The inclusion matrix `Cᵢ` of `Uᵢ` in `V`-coordinates: entry `(l, t)` is coordinate `l` of
`Bᵢ[t]` in the basis `BV`, solved with `ratSolve`. -/
def inclMat (i : Fin Us.length) (l : Fin BV.length) (t : Fin (blockRank Us i)) : ℚ :=
  coordsF BV ((blockBasis Us i).get t) l

/-- The entries of the inclusion matrix `Cᵢ`. -/
def inclEntries (i : Fin Us.length) : List ℚ :=
  (List.finRange BV.length).flatMap fun l => List.ofFn fun t => inclMat BV Us i l t

/-- The denominator `Dᵢ` cleared from the inclusion matrix `Cᵢ` (the product of the
denominators of its entries, cslib-frontier's `rowDenomProd`). -/
def inclDen (i : Fin Us.length) : ℕ := rowDenomProd (inclEntries BV Us i)

/-- The integer inclusion matrix `Dᵢ Cᵢ`. -/
def inclInt (i : Fin Us.length) (l : Fin BV.length) (t : Fin (blockRank Us i)) : ℤ :=
  (inclMat BV Us i l t).num * Int.ofNat (inclDen BV Us i / (inclMat BV Us i l t).den)

/-- Coordinates of `P₀ = ⊕ᵢ Uᵢ^{⊕d}`: copy `j`, block `i`, basis vector `t` of `Uᵢ`. -/
def inEquiv : Fin BV.length × (Σ i : Fin Us.length, Fin (blockRank Us i)) ≃
    Fin (BV.length * rankSum Us) :=
  (Equiv.prodCongr (Equiv.refl _) finSigmaFinEquiv).trans finProdFinEquiv

/-- Coordinates of `Q₀ = V^{⊕R}`: copy `k`, coordinate `l` in the basis `BV`. -/
def outEquiv : Fin (rankSum Us) × Fin BV.length ≃ Fin (rankSum Us * BV.length) :=
  finProdFinEquiv

/-- Indices `(i, j, k)` of the block maps. -/
def genEquiv : Fin Us.length × Fin BV.length × Fin (rankSum Us) ≃
    Fin (Us.length * (BV.length * rankSum Us)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- The block map `Dᵢ E_{(i,j),k}` in structured coordinates: block `(i, j)` of `P₀` through
the integer inclusion matrix `Dᵢ Cᵢ` into copy `k` of `V` in `Q₀`. -/
def blockMatrix (g : Fin Us.length × Fin BV.length × Fin (rankSum Us)) :
    Matrix (Fin (rankSum Us) × Fin BV.length)
      (Fin BV.length × (Σ i : Fin Us.length, Fin (blockRank Us i))) ℤ :=
  Matrix.of fun row col =>
    if row.1 = g.2.2 ∧ col.1 = g.2.1 ∧ col.2.1 = g.1 then inclInt BV Us col.2.1 row.2 col.2.2
    else 0

/-- The integer matrices passed to the oracle: the block maps, with denominators cleared per
inclusion matrix, in flat coordinates. -/
def dichotomyMatrices (g : Fin (Us.length * (BV.length * rankSum Us))) :
    Matrix (Fin (rankSum Us * BV.length)) (Fin (BV.length * rankSum Us)) ℤ :=
  (blockMatrix BV Us ((genEquiv BV Us).symm g)).submatrix (outEquiv BV Us).symm
    (inEquiv BV Us).symm

/-- Block `(i, j)` of a vector `x` of `P₀`, sent through the inclusion `Uᵢ ↪ ℚⁿ`:
`Σ_t x_{(j,i,t)} Bᵢ[t]`. -/
def blockVec (x : Fin (BV.length * rankSum Us) → ℚ) (i : Fin Us.length) (j : Fin BV.length) :
    Vec n :=
  ∑ t : Fin (blockRank Us i), x (inEquiv BV Us (j, ⟨i, t⟩)) • (blockBasis Us i).get t

end Construction

/-- **Lemma 7, Level F: the least maximizer `W*` via [FSG23].** Given a basis `BV` of `V` and
spanning lists `Us` of subspaces `Uᵢ ≤ V`: compute bases `Bᵢ` of the `Uᵢ` (`rationalElim`),
their inclusion matrices in `V`-coordinates (`ratSolve`), clear denominators per inclusion matrix,
form the block maps of `P₀ = ⊕ᵢ Uᵢ^{⊕d} → Q₀ = V^{⊕R}`, call the shrunk-subspace oracle, and
send the block components of the returned columns through the inclusions. The output spans
`W*` (`span_dichotomyF`). -/
def dichotomyF (F : ShrunkSubspaceOracle) (BV : List (Vec n)) (Us : List (List (Vec n))) :
    List (Vec n) :=
  let M := F.run (dichotomyMatrices BV Us)
  (List.finRange (BV.length * rankSum Us)).flatMap fun c =>
    (List.finRange Us.length).flatMap fun i =>
      (List.finRange BV.length).map fun j => blockVec BV Us (fun r => M r c) i j

/-! ### Correctness -/

section Spec

/-- The span `V = ⟨BV⟩`. -/
abbrev spanV (BV : List (Vec n)) : Submodule ℚ (Vec n) := span ℚ {x | x ∈ BV}

/-- The family `Uᵢ = ⟨Us[i]⟩`, viewed inside `V = ⟨BV⟩`. -/
def subFamily (BV : List (Vec n)) (Us : List (List (Vec n))) (i : Fin Us.length) :
    Submodule ℚ (spanV BV) :=
  (span ℚ {x | x ∈ Us.get i}).comap (spanV BV).subtype

variable {BV : List (Vec n)} {Us : List (List (Vec n))}

/-- The vectors of `BV` lie in `V`. -/
theorem get_mem_spanV (l : Fin BV.length) : BV.get l ∈ spanV BV :=
  subset_span (List.get_mem BV l)

/-- The vectors of `BV`, as elements of `V`. -/
def bvVec (BV : List (Vec n)) (l : Fin BV.length) : spanV BV := ⟨BV.get l, get_mem_spanV l⟩

/-- `dim V = |BV|` for an independent list. -/
theorem finrank_spanV (hBV : LinearIndependent ℚ BV.get) :
    finrank ℚ (spanV BV) = BV.length := by
  rw [spanV, ← Set.range_list_get, finrank_span_eq_card hBV, Fintype.card_fin]

/-- `Bᵢ` spans `Uᵢ`. -/
theorem span_blockBasis (i : Fin Us.length) :
    span ℚ (Set.range (blockBasis Us i).get) = span ℚ {x | x ∈ Us.get i} :=
  span_basisF _

/-- The selected basis vectors of `Uᵢ` lie in `V`. -/
theorem blockBasis_mem (hUV : ∀ i : Fin Us.length, ∀ v ∈ Us.get i, v ∈ spanV BV)
    (i : Fin Us.length) (t : Fin (blockRank Us i)) : (blockBasis Us i).get t ∈ spanV BV := by
  have h1 : (blockBasis Us i).get t ∈ span ℚ (Set.range (blockBasis Us i).get) :=
    subset_span ⟨t, rfl⟩
  rw [span_blockBasis] at h1
  exact span_le.2 (fun v hv => hUV i v hv) h1

/-- The inclusion `ℚ^{rᵢ} → V`, `x ↦ Σ_t x_t Bᵢ[t]`. -/
noncomputable def inclV (hUV : ∀ i : Fin Us.length, ∀ v ∈ Us.get i, v ∈ spanV BV)
    (i : Fin Us.length) : (Fin (blockRank Us i) → ℚ) →ₗ[ℚ] spanV BV :=
  LinearMap.codRestrict (spanV BV) (Fintype.linearCombination ℚ (blockBasis Us i).get)
    fun x => by
      rw [Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (blockBasis_mem hUV i t)

/-- `incᵢ x = Σ_t x_t Bᵢ[t]`. -/
theorem coe_inclV (hUV : ∀ i : Fin Us.length, ∀ v ∈ Us.get i, v ∈ spanV BV)
    (i : Fin Us.length) (x : Fin (blockRank Us i) → ℚ) :
    (inclV hUV i x : Vec n) = ∑ t, x t • (blockBasis Us i).get t := by
  rw [inclV, LinearMap.codRestrict_apply, Fintype.linearCombination_apply]

/-- `incᵢ` is injective, since `Bᵢ` is linearly independent. -/
theorem inclV_injective (hUV : ∀ i : Fin Us.length, ∀ v ∈ Us.get i, v ∈ spanV BV)
    (i : Fin Us.length) : Function.Injective (inclV hUV i) := by
  intro x y hxy
  have h : ∑ t, (x t - y t) • (blockBasis Us i).get t = 0 := by
    have hxy' := congrArg Subtype.val hxy
    simp only [coe_inclV] at hxy'
    simp only [sub_smul, Finset.sum_sub_distrib, hxy', sub_self]
  funext t
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (linearIndependent_basisF _) _ h t)

/-- The range of `incᵢ` is `Uᵢ`. -/
theorem range_inclV (hUV : ∀ i : Fin Us.length, ∀ v ∈ Us.get i, v ∈ spanV BV)
    (i : Fin Us.length) : LinearMap.range (inclV hUV i) = subFamily BV Us i := by
  apply Submodule.map_injective_of_injective (spanV BV).injective_subtype
  have hcomp : (spanV BV).subtype ∘ₗ inclV hUV i =
      Fintype.linearCombination ℚ (blockBasis Us i).get := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, Submodule.subtype_apply, coe_inclV,
      Fintype.linearCombination_apply]
  rw [← LinearMap.range_comp, hcomp, Fintype.range_linearCombination, span_blockBasis,
    subFamily, Submodule.map_comap_subtype]
  exact (inf_eq_right.2 (span_le.2 fun v hv => hUV i v hv)).symm

/-- `dim Uᵢ = rᵢ`. -/
theorem finrank_subFamily (hUV : ∀ i : Fin Us.length, ∀ v ∈ Us.get i, v ∈ spanV BV)
    (i : Fin Us.length) : finrank ℚ (subFamily BV Us i) = blockRank Us i := by
  rw [← range_inclV hUV, LinearMap.finrank_range_of_inj (inclV_injective hUV i),
    Module.finrank_fin_fun]

/-- `R = Σᵢ dim Uᵢ` is the number of selected basis vectors. -/
theorem totalRank_subFamily (hUV : ∀ i : Fin Us.length, ∀ v ∈ Us.get i, v ∈ spanV BV) :
    totalRank (subFamily BV Us) = rankSum Us :=
  Finset.sum_congr rfl fun i _ => finrank_subFamily hUV i

variable (BV Us) in
/-- The flat coordinates of `P₀` against its block structure `Πᵢ (ℚ^{rᵢ})^d`. -/
def inCoords : (Fin (BV.length * rankSum Us) → ℚ) ≃ₗ[ℚ]
    ((i : Fin Us.length) → Fin BV.length → Fin (blockRank Us i) → ℚ) where
  toFun x i j t := x (inEquiv BV Us (j, ⟨i, t⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y c := y ((inEquiv BV Us).symm c).2.1 ((inEquiv BV Us).symm c).1
    ((inEquiv BV Us).symm c).2.2
  left_inv x := by
    funext c
    show x (inEquiv BV Us ((inEquiv BV Us).symm c)) = x c
    rw [Equiv.apply_symm_apply]
  right_inv y := by
    funext i j t
    have key : ∀ s, s = (j, (⟨i, t⟩ : Σ i : Fin Us.length, Fin (blockRank Us i))) →
        y s.2.1 s.1 s.2.2 = y i j t := by
      rintro s rfl
      rfl
    exact key ((inEquiv BV Us).symm (inEquiv BV Us (j, ⟨i, t⟩))) (Equiv.symm_apply_apply _ _)

/-- `inCoords x i j t = x_{(j,i,t)}`. -/
theorem inCoords_apply (x : Fin (BV.length * rankSum Us) → ℚ) (i : Fin Us.length)
    (j : Fin BV.length) (t : Fin (blockRank Us i)) :
    inCoords BV Us x i j t = x (inEquiv BV Us (j, ⟨i, t⟩)) := rfl

variable (BV Us) in
/-- The realization of the flat coordinates of `Q₀` in `V^{⊕R}`. -/
def outCoords : (Fin (rankSum Us * BV.length) → ℚ) →ₗ[ℚ] (Fin (rankSum Us) → spanV BV) where
  toFun q k := ∑ l, q (outEquiv BV Us (k, l)) • bvVec BV l
  map_add' q q' := by
    funext k
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c q := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- The realization of the flat coordinates of `Q₀`, in ambient coordinates. -/
theorem coe_outCoords_apply (q : Fin (rankSum Us * BV.length) → ℚ) (k : Fin (rankSum Us)) :
    (outCoords BV Us q k : Vec n) = ∑ l, q (outEquiv BV Us (k, l)) • BV.get l := by
  simp only [outCoords, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Submodule.coe_smul,
    bvVec]

/-- The realization of `Q₀` is injective, since `BV` is linearly independent. -/
theorem outCoords_injective (hBV : LinearIndependent ℚ BV.get) :
    Function.Injective (outCoords BV Us) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  funext c
  obtain ⟨⟨k, l⟩, rfl⟩ := (outEquiv BV Us).surjective c
  have h := congrArg (fun f => ((f k : spanV BV) : Vec n)) hq
  simp only [coe_outCoords_apply, Pi.zero_apply, ZeroMemClass.coe_zero] at h
  exact Fintype.linearIndependent_iff.1 hBV _ h l

/-- `Dᵢ Cᵢ` is the inclusion matrix scaled by `Dᵢ` (`cast_clearRow_mem`). -/
theorem inclInt_cast (i : Fin Us.length) (l : Fin BV.length) (t : Fin (blockRank Us i)) :
    (inclInt BV Us i l t : ℚ) = inclDen BV Us i * inclMat BV Us i l t := by
  apply cast_clearRow_mem
  simp only [inclEntries, List.mem_flatMap, List.mem_finRange, List.mem_ofFn, true_and]
  exact ⟨l, t, rfl⟩

/-- `Dᵢ ≠ 0`. -/
theorem inclDen_ne_zero (i : Fin Us.length) : (inclDen BV Us i : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.2 (rowDenomProd_pos _).ne'

/-- `rᵢ = dim Uᵢ ≤ d`. -/
theorem blockRank_le (hBV : LinearIndependent ℚ BV.get)
    (hUV : ∀ i : Fin Us.length, ∀ v ∈ Us.get i, v ∈ spanV BV) (i : Fin Us.length) :
    blockRank Us i ≤ BV.length := by
  rw [← finrank_subFamily hUV i, ← finrank_spanV hBV]
  exact Submodule.finrank_le _

/-- `R ≤ m d`, so the oracle receives `m d R ≤ m² d²` matrices of size `R d × d R`, with
`d R ≤ m d²`. -/
theorem rankSum_le (hBV : LinearIndependent ℚ BV.get)
    (hUV : ∀ i : Fin Us.length, ∀ v ∈ Us.get i, v ∈ spanV BV) :
    rankSum Us ≤ Us.length * BV.length := by
  calc rankSum Us = ∑ i, blockRank Us i := rfl
    _ ≤ ∑ _i : Fin Us.length, BV.length := Finset.sum_le_sum fun i _ => blockRank_le hBV hUV i
    _ = Us.length * BV.length := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

/-- The block matrix acts on a structured vector by `Dᵢ Cᵢ` on block `(i, j)`, into copy `k`. -/
theorem blockMatrix_mulVec (g : Fin Us.length × Fin BV.length × Fin (rankSum Us))
    (y : Fin BV.length × (Σ i : Fin Us.length, Fin (blockRank Us i)) → ℚ)
    (k : Fin (rankSum Us)) (l : Fin BV.length) :
    ((blockMatrix BV Us g).map (Int.cast : ℤ → ℚ) *ᵥ y) (k, l) =
      if k = g.2.2 then ∑ t, (inclInt BV Us g.1 l t : ℚ) * y (g.2.1, ⟨g.1, t⟩) else 0 := by
  obtain ⟨i, j, k₀⟩ := g
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, blockMatrix, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  split_ifs with hk
  · rw [Finset.sum_eq_single j]
    · rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp [hk]
      · intro i' _ hi'
        exact Finset.sum_eq_zero fun t _ => by simp [hi']
      · simp
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun col _ => by simp [hj']
    · simp
  · exact Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun col _ => by simp [hk]

/-- **The integer block maps realize the block maps of the abstract construction**, up to the
cleared denominators: `Q₀`-realization ∘ (`Dᵢ Cᵢ` block map) = `Dᵢ · E_{(i,j),k}` ∘ coordinates. -/
theorem outCoords_blockMatrix_mulVec (hUV : ∀ i : Fin Us.length, ∀ v ∈ Us.get i, v ∈ spanV BV)
    (g : Fin Us.length × Fin BV.length × Fin (rankSum Us)) (x : Fin (BV.length * rankSum Us) → ℚ) :
    outCoords BV Us ((((blockMatrix BV Us g).submatrix (outEquiv BV Us).symm
        (inEquiv BV Us).symm).map (Int.cast : ℤ → ℚ)) *ᵥ x) =
      (inclDen BV Us g.1 : ℚ) •
        blockMap (inclV hUV) (Fin BV.length) (Fin (rankSum Us)) g (inCoords BV Us x) := by
  obtain ⟨i, j, k⟩ := g
  rw [← Matrix.submatrix_map, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
  funext k'
  apply Subtype.ext
  rw [coe_outCoords_apply]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, blockMatrix_mulVec, Pi.smul_apply,
    blockMap, LinearMap.comp_apply, blockProj_apply, Submodule.coe_smul]
  by_cases hk : k' = k
  · subst hk
    simp only [↓reduceIte, LinearMap.single_apply, Pi.single_eq_same, coe_inclV, inCoords_apply]
    simp_rw [inclInt_cast, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← sum_coordsF_smul BV (blockBasis_mem hUV i t), Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, smul_smul, inclMat]
    congr 1
    ring
  · simp [hk, LinearMap.single_apply]

/-- **The dimension identities for the Level-F data**: the block components of the flat
coordinates through the inclusions `Uᵢ ↪ V`, and the integer block matrices (cast to `ℚ`). -/
theorem isBlockSystem_dichotomy (hBV : LinearIndependent ℚ BV.get)
    (hUV : ∀ i : Fin Us.length, ∀ v ∈ Us.get i, v ∈ spanV BV) :
    IsBlockSystem (subFamily BV Us)
      (fun i j => blockProj (inclV hUV) (Fin BV.length) i j ∘ₗ
        ((inCoords BV Us : _ ≃ₗ[ℚ] _) : _ →ₗ[ℚ] _))
      (fun g => ((dichotomyMatrices BV Us g).map (Int.cast : ℤ → ℚ)).mulVecLin) := by
  have h0 := isBlockSystem_blockMap (inc := inclV hUV) (τ := Fin BV.length)
    (ρ := Fin (rankSum Us)) (inclV_injective hUV) (range_inclV hUV)
    (by rw [Fintype.card_fin, finrank_spanV hBV])
    (by rw [Fintype.card_fin, totalRank_subFamily hUV])
  refine h0.comp_equiv (inCoords BV Us) (outCoords BV Us) (outCoords_injective hBV) _
    (genEquiv BV Us).symm (fun g => (inclDen BV Us ((genEquiv BV Us).symm g).1 : ℚ))
    (fun g => inclDen_ne_zero _) (fun g => ?_)
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.smul_apply,
    LinearEquiv.coe_coe]
  exact outCoords_blockMatrix_mulVec hUV _ x

/-- The block components of the Level-F data, in ambient coordinates, are `blockVec`. -/
theorem coe_blockProj_inCoords (hUV : ∀ i : Fin Us.length, ∀ v ∈ Us.get i, v ∈ spanV BV)
    (x : Fin (BV.length * rankSum Us) → ℚ) (i : Fin Us.length) (j : Fin BV.length) :
    ((blockProj (inclV hUV) (Fin BV.length) i j ∘ₗ
        ((inCoords BV Us : _ ≃ₗ[ℚ] _) : _ →ₗ[ℚ] _)) x : Vec n) = blockVec BV Us x i j := by
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, blockProj_apply, coe_inclV]
  rfl

/-- The output of `dichotomyF`: the block components of the columns of the oracle's answer, sent
through the inclusions. -/
theorem mem_dichotomyF {F : ShrunkSubspaceOracle} {v : Vec n} :
    v ∈ dichotomyF F BV Us ↔ ∃ c i j,
      blockVec BV Us (fun r => F.run (dichotomyMatrices BV Us) r c) i j = v := by
  simp only [dichotomyF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]

/-- The output has `dR · m d` vectors (one per column of the projector and block). -/
theorem length_dichotomyF (F : ShrunkSubspaceOracle) :
    (dichotomyF F BV Us).length = BV.length * rankSum Us * (Us.length * BV.length) := by
  simp [dichotomyF, List.length_flatMap]

/-- **Lemma 7, Level F (correctness).** For a linearly independent list `BV` spanning `V` and
lists `Us` spanning subspaces `Uᵢ ≤ V`, the output of `dichotomyF` spans (over `ℚ`, in ambient
coordinates) the least maximizer `W*` of the objective of Eq. (10) for the family `Uᵢ` viewed
inside `V`. -/
theorem span_dichotomyF (F : ShrunkSubspaceOracle) (hBV : LinearIndependent ℚ BV.get)
    (hUV : ∀ i : Fin Us.length, ∀ v ∈ Us.get i, v ∈ span ℚ {x | x ∈ BV}) :
    span ℚ {x | x ∈ dichotomyF F BV Us} =
      (leastMaximizer (subFamily BV Us)).map (span ℚ {x | x ∈ BV}).subtype := by
  have hsys := isBlockSystem_dichotomy hBV hUV
  have hP := F.isSmallestShrunkMaps_run (dichotomyMatrices BV Us)
  rw [← hsys.blockCut_eq_leastMaximizer hP]
  apply le_antisymm
  · rw [span_le]
    intro v hv
    obtain ⟨c, i, j, rfl⟩ := mem_dichotomyF.1 hv
    rw [← coe_blockProj_inCoords hUV]
    refine Submodule.mem_map.2 ⟨(blockProj (inclV hUV) (Fin BV.length) i j ∘ₗ
      ((inCoords BV Us : _ ≃ₗ[ℚ] _) : _ →ₗ[ℚ] _))
        (fun r => F.run (dichotomyMatrices BV Us) r c), ?_, rfl⟩
    exact mem_iSup_of_mem i (mem_iSup_of_mem j (mem_map_of_mem (subset_span ⟨c, rfl⟩)))
  · rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun i => iSup_le fun j => ?_
    rw [Submodule.map_le_iff_le_comap, span_le]
    rintro _ ⟨c, rfl⟩
    simp only [SetLike.mem_coe, mem_comap, Submodule.subtype_apply]
    rw [coe_blockProj_inCoords hUV]
    exact subset_span (mem_dichotomyF.2 ⟨c, i, j, rfl⟩)

end Spec

/-! ### The realized cut (Step 2 of `Shell_D`) -/

section Realized

/-- Transport of a subspace through the subtypes of subspaces of two different spaces, along a
linear equivalence induced by a linear map. -/
theorem map_comap_subtype_eq_of_comp {K M M' : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup M'] [Module K M'] {A : Submodule K M} {B : Submodule K M'} (φ : A ≃ₗ[K] B)
    (f : M →ₗ[K] M') (hφ : ∀ x : A, (φ x : M') = f x) {W : Submodule K M} (hW : W ≤ A) :
    (W.comap A.subtype).map (φ : A →ₗ[K] B) = (W.map f).comap B.subtype := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, (hφ a).symm⟩
  · rintro ⟨w, hw, hwy⟩
    refine ⟨⟨w, hW hw⟩, hw, Subtype.ext ?_⟩
    rw [hφ]
    exact hwy

variable {BV : List (Vec n)} {Us : List (List (Vec n))}

/-- **Lemma 7 at Level F, transported.** Through an injective `ℚ`-linear map `f` carrying
`V = ⟨BV⟩` onto `S` and each `⟨Us[i]⟩` onto `Tᵢ ≤ S`, the output of `dichotomyF` spans the least
maximizer of the objective of Eq. (10) for the family `Tᵢ` inside `S`. -/
theorem map_span_dichotomyF (F : ShrunkSubspaceOracle) (hBV : LinearIndependent ℚ BV.get)
    {M : Type*} [AddCommGroup M] [Module ℚ M] (f : Vec n →ₗ[ℚ] M) (hf : Function.Injective f)
    {S : Submodule ℚ M} {T : Fin Us.length → Submodule ℚ M}
    (hS : (span ℚ {x | x ∈ BV}).map f = S)
    (hT : ∀ i, (span ℚ {x | x ∈ Us.get i}).map f = T i) (hTS : ∀ i, T i ≤ S) :
    (span ℚ {x | x ∈ dichotomyF F BV Us}).map f =
      (leastMaximizer fun i => (T i).comap S.subtype).map S.subtype := by
  have hUV : ∀ i : Fin Us.length, ∀ v ∈ Us.get i, v ∈ span ℚ {x | x ∈ BV} := by
    intro i v hv
    have h1 : (span ℚ {x | x ∈ Us.get i}).map f ≤ (span ℚ {x | x ∈ BV}).map f := by
      rw [hS, hT]
      exact hTS i
    exact (Submodule.map_le_map_iff_of_injective hf _ _).1 h1 (subset_span hv)
  let φ : spanV BV ≃ₗ[ℚ] S :=
    (Submodule.equivMapOfInjective f hf (spanV BV)).trans (LinearEquiv.ofEq _ _ hS)
  have hφ : ∀ x : spanV BV, (φ x : M) = f x := fun x => rfl
  have : FiniteDimensional ℚ S := LinearEquiv.finiteDimensional φ
  have hmap : ∀ i, (subFamily BV Us i).map (φ : spanV BV →ₗ[ℚ] S) =
      (fun i => (T i).comap S.subtype) ((Equiv.refl _) i) := by
    intro i
    rw [subFamily, map_comap_subtype_eq_of_comp φ f hφ (span_le.2 fun v hv => hUV i v hv), hT]
    rfl
  rw [span_dichotomyF F hBV hUV, ← Submodule.map_comp,
    ← leastMaximizer_map _ _ φ (Equiv.refl _) hmap, ← Submodule.map_comp]
  congr 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℚ E]
  [IsScalarTower ℚ ℝ E]

/-- The realization `x ↦ Σᵢ xᵢ • bᵢ` (`realize`), as a `ℚ`-linear map. -/
noncomputable def realizeRat (b : Fin n → E) : Vec n →ₗ[ℚ] E where
  toFun := realize b
  map_add' := realize_add b
  map_smul' q x := by
    rw [realize_smul, RingHom.id_apply, Rat.cast_smul_eq_qsmul ℝ]

/-- `realizeRat b` is `realize b`. -/
theorem realizeRat_apply (b : Fin n → E) (x : Vec n) : realizeRat b x = realize b x := rfl

variable [DecidableEq E]

/-- **Lemma 7 at Level F, realized: the rational cut.** If the realizations of `BV` span
`⟨X⟩_ℚ` and those of `Us[i]` span the rational star `⟨{zᵢ} ∪ N_{zᵢ}⟩_ℚ` of the `i`-th eligible
pivot (an enumeration `e` of the eligible pivots `Z`), then the realized output of `dichotomyF`
spans the rational cut `W* = ratCut X ρ` of Step 2 (`Shell/Branch.lean`). -/
theorem map_span_dichotomyF_eq_ratCut (F : ShrunkSubspaceOracle)
    (hBV : LinearIndependent ℚ BV.get) {b : Fin n → E} (hb : LinearIndependent ℝ b)
    {X : Finset E} {ρ : ℝ} (e : Fin Us.length ≃ eligible X ρ)
    (hS : (span ℚ {x | x ∈ BV}).map (realizeRat b) = span ℚ (X : Set E))
    (hT : ∀ i, (span ℚ {x | x ∈ Us.get i}).map (realizeRat b) =
      span ℚ (star X ρ (e i) : Set E)) :
    (span ℚ {x | x ∈ dichotomyF F BV Us}).map (realizeRat b) =
      (ratCut X ρ).map (span ℚ (X : Set E)).subtype := by
  have hTS : ∀ i, span ℚ (star X ρ (e i) : Set E) ≤ span ℚ (X : Set E) := fun i =>
    span_mono (Finset.coe_subset.2 (star_subset (eligible_subset X ρ (e i).2)))
  rw [map_span_dichotomyF F hBV (realizeRat b) (realize_injective hb) hS hT hTS]
  have hU : leastMaximizer (fun i => (span ℚ (star X ρ (e i) : Set E)).comap
      (span ℚ (X : Set E)).subtype) = ratCut X ρ := by
    have h := leastMaximizer_map (fun i => (span ℚ (star X ρ (e i) : Set E)).comap
      (span ℚ (X : Set E)).subtype) (ratStar X ρ) (LinearEquiv.refl ℚ _) e
      (fun i => by rw [LinearEquiv.refl_toLinearMap, Submodule.map_id]; rfl)
    rwa [LinearEquiv.refl_toLinearMap, Submodule.map_id] at h
  rw [hU]

/-- **Lemma 7 at Level F, realized: the real cut.** Under the hypotheses of
`map_span_dichotomyF_eq_ratCut`, the real span of the realized output of `dichotomyF` is the
real cut `W = ⟨W*⟩_ℝ` of Step 2. -/
theorem span_realize_dichotomyF_eq_realCut (F : ShrunkSubspaceOracle)
    (hBV : LinearIndependent ℚ BV.get) {b : Fin n → E} (hb : LinearIndependent ℝ b)
    {X : Finset E} {ρ : ℝ} (e : Fin Us.length ≃ eligible X ρ)
    (hS : (span ℚ {x | x ∈ BV}).map (realizeRat b) = span ℚ (X : Set E))
    (hT : ∀ i, (span ℚ {x | x ∈ Us.get i}).map (realizeRat b) =
      span ℚ (star X ρ (e i) : Set E)) :
    span ℝ (realize b '' {x | x ∈ dichotomyF F BV Us}) = realCut X ρ := by
  rw [realCut, ← map_span_dichotomyF_eq_ratCut F hBV hb e hS hT, Submodule.map_span,
    Submodule.span_span_of_tower]
  rfl

end Realized

end Algorithm

end SingleExponentialLIP
