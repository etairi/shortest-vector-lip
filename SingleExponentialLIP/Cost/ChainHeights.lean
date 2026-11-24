import SingleExponentialLIP.Algorithm.ShellChainF
import SingleExponentialLIP.Algorithm.HermiteUnique
import SingleExponentialLIP.Cost.RelevantBounds

/-!
# Heights along the projection chain (Lemma 20)

Lemma 20 of the paper (*Heights between lattice calls*) bounds the heights of the data of a lattice
call. Its proof recomputes "projections of the original input columns" from the accumulated shell
spans, so that "each basis and projected Gram `Qᵢ` has height `D^{O(1)} (H + 1)` independently of
`i`". The Level-F chain `shellChainF` (`Algorithm/ShellChainF.lean`) iterates `quotientF` instead.
This module proves that both computations agree and bounds the heights, with explicit constants,
uniformly in the level `i`.

## Nested projections (Layer 2)

* `projAway_projAway_of_le`: `π_{V'⊥} (π_{V⊥} K) = π_{V'⊥} K` for `V ≤ V'` (projections onto nested
  complements compose, `starProjection_orthogonal_comp_of_le`), and
  `projAway_projAway_of_le_orthogonal`: `π_{S⊥} (π_{V⊥} K) = π_{(V ⊔ S)⊥} K` for `S ≤ V⊥`.
* `projChain_eq_projAway`: for any chain `L_{i+1} = π_{S_i⊥} L_i` with `S_i ≤ ⟨L_i⟩`, the `i`-th
  lattice is `π_{V_i⊥} L_0` for the accumulated span `V_i = S_0 ⊔ ⋯ ⊔ S_{i-1}` (`accSpan`), each
  `S_i` lies in `V_i⊥` (`projChain_le_orthogonal`), and the `S_i` are pairwise orthogonal
  (`projChain_isOrtho`). For the projection chain of Algorithm 1.1 (`chainLattice`,
  `chainShellSpan`): `chainLattice_eq_projAway`, `chainShellSpan_isOrtho`; its shells and minima
  are the entries of the potential call tree's `shellChain` (`getElem?_shellChain`).

## The Level-F chain (item 2)

* `chainBasisF H O G B i`: the basis `B_i` of `K_i` computed by `shellChainF` (`B₀ = B`,
  `B_{i+1} = quotientF H O G B_i`); `accShellsF H O G B i`: the accumulated shells
  `X(K₀) ++ ⋯ ++ X(K_{i-1})`. The `i`-th entry of `shellChainF` is computed from `B_i`
  (`getElem_shellChainF`), and the accumulated shells are the first `i` listed shells
  (`flatMap_take_shellChainF`).
* `latticeOf_chainBasisF`: `latticeOf b B_i = π_{V_i⊥} (latticeOf b B)`, `V_i` spanned by the
  accumulated shells; the realized shell spans are pairwise orthogonal
  (`isOrtho_span_shellOf_chainBasisF`).
* `chainBasisF_succ_eq_projBasis` (**the recomputation**): with a Hermite normal form oracle `N`,
  `B_{i+1} = projBasis N.toHermiteOracle G B (accShellsF … (i + 1))`, the canonical basis of the
  integer span of the projections of the original basis `B` (canonicity, `HermiteUnique.lean`).

## Heights (item 3)

The proof does not need the Plücker estimate (37) of the paper. Instead of echelon coordinates for
`V_i`, it uses a basis of `V_i` made of lattice vectors of bounded norm:

* `exists_lift_norm_le`: a point `x` of `π_{V⊥} L`, `V` spanned by a finite independent set
  `Z ⊆ L` of vectors of norm at most `N`, lifts to `y ∈ L` with `π_{V⊥} y = x` and
  `‖y‖ ≤ ‖x‖ + dim V · N` (reduce modulo `ℤZ`, as in `exists_reduce`).
* `exists_spanning_set_accSpan`: along a projection chain whose pieces `S_i` are spanned by
  nonzero vectors of `L_i` of norm at most `β`, each `V_i` is spanned by a finite independent set of
  vectors of `L_0` of norm at most `β (D + 1)^{dim V_i}`, `D ≥ rk L_0`. (The norms grow
  geometrically in the number of nontrivial steps, which is at most `D`, so their logarithms, hence
  the heights below, are polynomial.)
* Shortest vectors of `π_{V⊥} ℤ{b₁, …, b_D}` have norm at most `maxⱼ ‖bⱼ‖`
  (`minNorm_projAway_closure_le`).
* Level F: lattice vectors of norm `≤ 2^{e/2}` have integer coordinates of height at most
  `D² + D g + D³ g + e + 2` in the input basis, `g` bounding the heights of its Gram entries
  (`exists_combF_ht_le`, through Theorem 2's Cauchy–Schwarz bound `cᵢ² ≤ (Q⁻¹)ᵢᵢ ‖v‖²` and
  Cramer's rule, `Cost/RelevantBounds.lean`); and the exact projection `projAwayF G W x` depends
  only on the span of `W` (`projAwayF_eq_of_span_eq`), so its heights may be bounded through any
  spanning list (`ht_projAwayF_le_of_length_le`).

With `D = B.length`, `H` bounding the heights of the entries of `G` and `B`, and the explicit
bounds `chainGenHt n D H ≤ 22 D⁴ n² (H + 1)` and `chainProjHt n D H ≤ 500 n⁴ D⁷ (H + 1)`, for
**every level `i`**:

* `ht_projAwayF_accShellsF_le_poly`: the recomputed generators `projAwayF G (accShellsF … i) B[j]`
  have entries of height at most `500 n⁴ D⁷ (H + 1)` (`_of_mul`: `500 (n D)⁷ (H + 1)`);
* `ht_mem_shellOf_chainBasisF_le_poly`, `ht_mem_accShellsF_le_poly`: so do the shell vectors and the
  accumulated shells;
* `ht_mem_chainBasisF_le_poly`: with a Hermite normal form oracle, the chain bases `B_i` have
  entries of height at most `1503 n⁶ D⁹ (H + 1)` (`_of_mul`: `1503 (n D)⁹ (H + 1)`), and their Gram
  matrices `Qᵢ = gramOf G B_i` entries of height at most `4512 n⁸ D⁹ (H + 1)`
  (`ht_gramOf_chainBasisF_le_poly`).

These are of the form `c (n D)^c (H + 1)`. The dimension forms (`ht_projAwayF_accShellsF_le`,
`ht_mem_shellOf_chainBasisF_le`, `ht_mem_accShellsF_le`, `ht_mem_chainBasisF_le`) state the bounds
`chainProjHt n D H` and `3 (D n)² (chainProjHt n D H + 1)` before simplification. Everything holds
for every Hermite and Voronoi oracle meeting their specifications, except that the statements about
the chain bases themselves need a Hermite normal form oracle (canonicity).
-/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace
open Submodule

/-! ### Nested projections -/

section Nested

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Nested complements**: orthogonal projections onto nested complements compose,
`π_{V'⊥} ∘ π_{V⊥} = π_{V'⊥}` for `V ≤ V'`. -/
theorem starProjection_orthogonal_comp_of_le {V V' : Submodule ℝ E} (h : V ≤ V') (x : E) :
    V'ᗮ.starProjection (Vᗮ.starProjection x) = V'ᗮ.starProjection x := by
  have h' := DFunLike.congr_fun (starProjection_comp_starProjection_of_le (orthogonal_le h)) x
  rwa [ContinuousLinearMap.comp_apply] at h'

/-- **Nested projections** (proof of Lemma 20): `π_{V'⊥} (π_{V⊥} K) = π_{V'⊥} K` for `V ≤ V'`. -/
theorem projAway_projAway_of_le {V V' : Submodule ℝ E} (h : V ≤ V') (K : AddSubgroup E) :
    projAway V' (projAway V K) = projAway V' K := by
  ext y
  simp only [mem_projAway]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (starProjection_orthogonal_comp_of_le h x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, starProjection_orthogonal_comp_of_le h x⟩

/-- The span of `π_{V⊥} K` lies in `V⊥`. -/
theorem latticeSpan_projAway_le_orthogonal (V : Submodule ℝ E) (K : AddSubgroup E) :
    latticeSpan (projAway V K) ≤ Vᗮ := by
  refine span_le.2 fun y hy => ?_
  obtain ⟨x, -, rfl⟩ := mem_projAway.1 hy
  exact starProjection_apply_mem _ x

/-- For `S ≤ V⊥` and `y ∈ V⊥`: `π_{(V ⊔ S)⊥} y = π_{S⊥} y`. -/
theorem starProjection_orthogonal_sup_of_mem {V S : Submodule ℝ E} (hS : S ≤ Vᗮ) {y : E}
    (hy : y ∈ Vᗮ) : (V ⊔ S)ᗮ.starProjection y = Sᗮ.starProjection y := by
  have h : (V ⊔ S).starProjection y = S.starProjection y := by
    refine eq_starProjection_of_mem_of_inner_eq_zero
      (mem_sup_right (starProjection_apply_mem S y)) fun w hw => ?_
    obtain ⟨v, hv, s, hs, rfl⟩ := mem_sup.1 hw
    have h₁ : ⟪y, v⟫ = 0 := inner_left_of_mem_orthogonal hv hy
    have h₂ : ⟪S.starProjection y, v⟫ = 0 :=
      inner_left_of_mem_orthogonal hv (hS (starProjection_apply_mem S y))
    have h₃ : ⟪y - S.starProjection y, s⟫ = 0 := starProjection_inner_eq_zero y s hs
    rw [inner_add_right, inner_sub_left, h₁, h₂, h₃, sub_self, add_zero]
  rw [starProjection_orthogonal_val, starProjection_orthogonal_val, h]

/-- **Projections away from orthogonal pieces compose** (proof of Lemma 20): for `S ≤ V⊥`,
`π_{S⊥} (π_{V⊥} K) = π_{(V ⊔ S)⊥} K`. -/
theorem projAway_projAway_of_le_orthogonal {V S : Submodule ℝ E} (hS : S ≤ Vᗮ)
    (K : AddSubgroup E) : projAway S (projAway V K) = projAway (V ⊔ S) K := by
  have key : ∀ x, Sᗮ.starProjection (Vᗮ.starProjection x) = (V ⊔ S)ᗮ.starProjection x := by
    intro x
    rw [← starProjection_orthogonal_sup_of_mem hS (starProjection_apply_mem _ x),
      starProjection_orthogonal_comp_of_le le_sup_left]
  ext y
  simp only [mem_projAway]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (key x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, key x⟩

/-- `π_{0⊥} K = K`. -/
theorem projAway_bot (K : AddSubgroup E) : projAway ⊥ K = K := by
  have key : ∀ x : E, (⊥ : Submodule ℝ E)ᗮ.starProjection x = x := fun x => by
    rw [starProjection_orthogonal_val, starProjection_bot, zero_apply, sub_zero]
  ext y
  rw [mem_projAway]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [key]
  · intro hy
    exact ⟨y, hy, key y⟩

end Nested

/-! ### Projection chains along a sequence of subspaces -/

section AccSpan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The accumulated span `V_i = S_0 ⊔ ⋯ ⊔ S_{i-1}` of a sequence of subspaces (`V_0 = 0`). -/
noncomputable def accSpan (S : ℕ → Submodule ℝ E) : ℕ → Submodule ℝ E
  | 0 => ⊥
  | i + 1 => accSpan S i ⊔ S i

@[simp]
theorem accSpan_zero (S : ℕ → Submodule ℝ E) : accSpan S 0 = ⊥ := rfl

@[simp]
theorem accSpan_succ (S : ℕ → Submodule ℝ E) (i : ℕ) : accSpan S (i + 1) = accSpan S i ⊔ S i :=
  rfl

/-- The accumulated spans increase. -/
theorem accSpan_mono (S : ℕ → Submodule ℝ E) : Monotone (accSpan S) :=
  monotone_nat_of_le_succ fun i => by
    rw [accSpan_succ]
    exact le_sup_left

/-- `S_j ≤ V_i` for `j < i`. -/
theorem le_accSpan (S : ℕ → Submodule ℝ E) {j i : ℕ} (h : j < i) : S j ≤ accSpan S i :=
  (le_sup_right : S j ≤ accSpan S j ⊔ S j).trans (accSpan_mono S h)

end AccSpan

section Chains

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : ℕ → AddSubgroup E} {S : ℕ → Submodule ℝ E}

/-- **Projection chains** (proof of Lemma 20): if `L_{i+1} = π_{S_i⊥} L_i` with `S_i ≤ ⟨L_i⟩` for
all `i`, then `L_i = π_{V_i⊥} L_0` for the accumulated spans `V_i = S_0 ⊔ ⋯ ⊔ S_{i-1}`. -/
theorem projChain_eq_projAway (hL : ∀ i, L (i + 1) = projAway (S i) (L i))
    (hS : ∀ i, S i ≤ latticeSpan (L i)) (i : ℕ) : L i = projAway (accSpan S i) (L 0) := by
  induction i with
  | zero => rw [accSpan_zero, projAway_bot]
  | succ i ih =>
    have hSi : S i ≤ (accSpan S i)ᗮ := by
      refine (hS i).trans ?_
      rw [ih]
      exact latticeSpan_projAway_le_orthogonal _ _
    rw [hL i, ih, projAway_projAway_of_le_orthogonal hSi, accSpan_succ]

/-- In a projection chain, each piece is orthogonal to the accumulated span: `S_i ≤ V_i⊥`. -/
theorem projChain_le_orthogonal (hL : ∀ i, L (i + 1) = projAway (S i) (L i))
    (hS : ∀ i, S i ≤ latticeSpan (L i)) (i : ℕ) : S i ≤ (accSpan S i)ᗮ := by
  refine (hS i).trans ?_
  rw [projChain_eq_projAway hL hS i]
  exact latticeSpan_projAway_le_orthogonal _ _

/-- **Pairwise orthogonality** of the pieces of a projection chain. -/
theorem projChain_isOrtho (hL : ∀ i, L (i + 1) = projAway (S i) (L i))
    (hS : ∀ i, S i ≤ latticeSpan (L i)) {j i : ℕ} (h : j < i) : S j ⟂ S i :=
  (isOrtho_iff_le.2 (projChain_le_orthogonal hL hS i)).symm.mono_left (le_accSpan S h)

end Chains

/-! ### The projection chain of Algorithm 1.1 -/

section ShellChain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The lattices `K_i` of the projection chain of a lattice `K` (Algorithm 1.1, lines 4–14), with
their local finiteness: `K₀ = K`, `K_{i+1} = π_{V(K_i)⊥} K_i` (`shellQuotient`). -/
noncomputable def chainLattice (K : AddSubgroup E) (hK : LocallyFinite K) :
    ℕ → {L : AddSubgroup E // LocallyFinite L}
  | 0 => ⟨K, hK⟩
  | i + 1 => ⟨shellQuotient (chainLattice K hK i).1 (chainLattice K hK i).2,
      locallyFinite_shellQuotient (chainLattice K hK i).2⟩

/-- The shell spans `V(K_i) = ⟨X(K_i)⟩` along the projection chain. -/
noncomputable def chainShellSpan (K : AddSubgroup E) (hK : LocallyFinite K) (i : ℕ) :
    Submodule ℝ E :=
  shellSpan (chainLattice K hK i).1 (chainLattice K hK i).2

/-- One step of the projection chain. -/
theorem chainLattice_succ (K : AddSubgroup E) (hK : LocallyFinite K) (i : ℕ) :
    (chainLattice K hK (i + 1)).1 = projAway (chainShellSpan K hK i) (chainLattice K hK i).1 :=
  rfl

/-- **The lattices of the projection chain** (proof of Lemma 20): `K_i = π_{V_i⊥} K` with `V_i` the
sum of the first `i` shell spans. -/
theorem chainLattice_eq_projAway (K : AddSubgroup E) (hK : LocallyFinite K) (i : ℕ) :
    (chainLattice K hK i).1 = projAway (accSpan (chainShellSpan K hK) i) K :=
  projChain_eq_projAway (L := fun i => (chainLattice K hK i).1) (chainLattice_succ K hK)
    (fun _ => shellSpan_le _ _) i

/-- **The shell spans of the projection chain are pairwise orthogonal.** -/
theorem chainShellSpan_isOrtho (K : AddSubgroup E) (hK : LocallyFinite K) {j i : ℕ} (h : j < i) :
    chainShellSpan K hK j ⟂ chainShellSpan K hK i :=
  projChain_isOrtho (L := fun i => (chainLattice K hK i).1) (chainLattice_succ K hK)
    (fun _ => shellSpan_le _ _) h

/-- The projection chain of `π_{V(K)⊥} K` is the shifted chain of `K`. -/
theorem chainLattice_succ_eq_shift (K : AddSubgroup E) (hK : LocallyFinite K) :
    ∀ i, chainLattice K hK (i + 1) =
      chainLattice (shellQuotient K hK) (locallyFinite_shellQuotient hK) i
  | 0 => rfl
  | i + 1 => Subtype.ext (by
      show shellQuotient (chainLattice K hK (i + 1)).1 (chainLattice K hK (i + 1)).2 =
        shellQuotient (chainLattice (shellQuotient K hK) (locallyFinite_shellQuotient hK) i).1
          (chainLattice (shellQuotient K hK) (locallyFinite_shellQuotient hK) i).2
      rw [chainLattice_succ_eq_shift K hK i])

/-- **The shells of the potential call tree's chain are those of the projection chain**: the `i`-th
entry of `shellChain fuel K` (`Cost/PotentialTree.lean`) is `(X(K_i), λ₁(K_i))` for the lattice
`K_i = chainLattice K hK i`. -/
theorem getElem?_shellChain (fuel : ℕ) (K : AddSubgroup E) (hK : LocallyFinite K) (i : ℕ)
    (hi : i < (shellChain fuel K).length) :
    (shellChain fuel K)[i]? = some (shortestShell (chainLattice K hK i).1 (chainLattice K hK i).2,
      minNorm (chainLattice K hK i).1) := by
  induction fuel generalizing K i with
  | zero => simp [shellChain] at hi
  | succ fuel ih =>
    by_cases hne : ∃ v ∈ K, v ≠ 0
    · rw [Algorithm.shellChain_succ_of_exists fuel hK hne] at hi ⊢
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getElem?_cons_succ, ih (shellQuotient K hK) (locallyFinite_shellQuotient hK) i
          (by simpa using hi), ← chainLattice_succ_eq_shift]
    · rw [Algorithm.shellChain_succ_of_forall fuel fun v hv =>
        Classical.byContradiction fun h => hne ⟨v, hv, h⟩] at hi
      simp at hi

end ShellChain

/-! ### Lifting the accumulated spans with bounded norms -/

section Lifting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lifting with a bounded tangential part**: let `V` be spanned by a finite linearly independent
set `Z ⊆ K` of vectors of norm at most `N`. Every `x ∈ π_{V⊥} K` lifts to `y ∈ K` with
`π_{V⊥} y = x` and `‖y‖ ≤ ‖x‖ + dim V · N` (reduce modulo `ℤZ`, `exists_reduce`). -/
theorem exists_lift_norm_le {K : AddSubgroup E} {Z : Set E} (hZfin : Z.Finite)
    (hZK : Z ⊆ K) (hZ : LinearIndependent ℝ ((↑) : Z → E)) {N : ℝ} (hZN : ∀ z ∈ Z, ‖z‖ ≤ N)
    {x : E} (hx : x ∈ projAway (span ℝ Z) K) :
    ∃ y ∈ K, (span ℝ Z)ᗮ.starProjection y = x ∧
      ‖y‖ ≤ ‖x‖ + Module.finrank ℝ (span ℝ Z) * N := by
  have : Fintype Z := hZfin.fintype
  obtain ⟨y₀, hy₀, rfl⟩ := mem_projAway.1 hx
  obtain ⟨y, hy, c, rfl, hsmall⟩ := exists_reduce ((↑) : Z → E) (fun z => hZK z.2) hZ hy₀
  rw [Subtype.range_coe] at hsmall
  have hsum : ∑ i : Z, ((c i : ℤ) : ℝ) • (i : E) ∈ span ℝ Z :=
    sum_mem fun i _ => smul_mem _ _ (subset_span i.2)
  have hproj : (span ℝ Z)ᗮ.starProjection (y₀ - ∑ i : Z, ((c i : ℤ) : ℝ) • (i : E)) =
      (span ℝ Z)ᗮ.starProjection y₀ := by
    rw [map_sub, starProjection_orthogonal_apply_eq_zero hsum, sub_zero]
  refine ⟨_, hy, hproj, ?_⟩
  have hcard : (∑ i : Z, ‖(i : E)‖) ≤ Module.finrank ℝ (span ℝ Z) * N := by
    have h₁ : ∑ i : Z, ‖(i : E)‖ ≤ ∑ _i : Z, N := Finset.sum_le_sum fun i _ => hZN i i.2
    have h₂ : Module.finrank ℝ (span ℝ Z) = Fintype.card Z := by
      rw [← finrank_span_eq_card hZ, Subtype.range_coe]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h₂] at h₁
    exact h₁
  have hdec := starProjection_add_starProjection_orthogonal (K := span ℝ Z)
    (y₀ - ∑ i : Z, ((c i : ℤ) : ℝ) • (i : E))
  calc ‖y₀ - ∑ i : Z, ((c i : ℤ) : ℝ) • (i : E)‖
      = ‖(span ℝ Z).starProjection (y₀ - ∑ i : Z, ((c i : ℤ) : ℝ) • (i : E)) +
          (span ℝ Z)ᗮ.starProjection (y₀ - ∑ i : Z, ((c i : ℤ) : ℝ) • (i : E))‖ := by
        rw [hdec]
    _ ≤ ‖(span ℝ Z).starProjection (y₀ - ∑ i : Z, ((c i : ℤ) : ℝ) • (i : E))‖ +
          ‖(span ℝ Z)ᗮ.starProjection (y₀ - ∑ i : Z, ((c i : ℤ) : ℝ) • (i : E))‖ :=
        norm_add_le _ _
    _ ≤ Module.finrank ℝ (span ℝ Z) * N + ‖(span ℝ Z)ᗮ.starProjection y₀‖ := by
        rw [hproj]
        exact add_le_add (hsmall.trans hcard) le_rfl
    _ = ‖(span ℝ Z)ᗮ.starProjection y₀‖ + Module.finrank ℝ (span ℝ Z) * N := add_comm _ _

/-- **Spanning the accumulated spans by short lattice vectors** (replacing the Plücker estimate (37)
in the proof of Lemma 20). Let `L_{i+1} = π_{S_i⊥} L_i` be a projection chain whose pieces `S_i`
are spanned by finite sets `X_i ⊆ L_i` of nonzero vectors of norm at most `β`, and let
`rk L_0 ≤ D`. Then every accumulated span `V_i = S_0 ⊔ ⋯ ⊔ S_{i-1}` is spanned by a finite linearly
independent set of vectors of `L_0` of norm at most `β (D + 1)^{dim V_i}`. -/
theorem exists_spanning_set_accSpan {L : ℕ → AddSubgroup E} {S : ℕ → Submodule ℝ E}
    {X : ℕ → Set E} (hL : ∀ i, L (i + 1) = projAway (S i) (L i))
    (hS : ∀ i, S i = span ℝ (X i)) (hXL : ∀ i, X i ⊆ L i) (hXfin : ∀ i, (X i).Finite)
    (hX0 : ∀ i, ∀ x ∈ X i, x ≠ 0) {β : ℝ} (hβ : 0 ≤ β) (hXβ : ∀ i, ∀ x ∈ X i, ‖x‖ ≤ β)
    {D : ℕ} (hD : Module.finrank ℝ (latticeSpan (L 0)) ≤ D) (i : ℕ) :
    ∃ Z : Set E, Z.Finite ∧ Z ⊆ L 0 ∧ LinearIndependent ℝ ((↑) : Z → E) ∧
      span ℝ Z = accSpan S i ∧
        ∀ z ∈ Z, ‖z‖ ≤ β * ((D : ℝ) + 1) ^ Module.finrank ℝ (accSpan S i) := by
  have hSL : ∀ i, S i ≤ latticeSpan (L i) := fun i => by
    rw [hS i]
    exact span_mono (hXL i)
  have hD1 : (1 : ℝ) ≤ (D : ℝ) + 1 := by
    have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    linarith
  induction i with
  | zero =>
    refine ⟨∅, Set.finite_empty, Set.empty_subset _, linearIndependent_empty ℝ E, ?_, ?_⟩
    · rw [span_empty, accSpan_zero]
    · intro z hz
      exact absurd hz (Set.notMem_empty z)
  | succ i ih =>
    obtain ⟨Z, hZfin, hZL, hZli, hZspan, hZN⟩ := ih
    have hLi : L i = projAway (accSpan S i) (L 0) := projChain_eq_projAway hL hSL i
    have hSV : S i ≤ (accSpan S i)ᗮ := projChain_le_orthogonal hL hSL i
    have hdV : Module.finrank ℝ (accSpan S i) ≤ D := by
      refine le_trans (Submodule.finrank_mono ?_) hD
      rw [← hZspan]
      exact span_mono hZL
    have hlift : ∀ x, ∃ y, x ∈ X i → y ∈ L 0 ∧ (accSpan S i)ᗮ.starProjection y = x ∧
        ‖y‖ ≤ ‖x‖ + Module.finrank ℝ (accSpan S i) *
          (β * ((D : ℝ) + 1) ^ Module.finrank ℝ (accSpan S i)) := by
      intro x
      by_cases hx : x ∈ X i
      · have hx' : x ∈ projAway (span ℝ Z) (L 0) := by
          rw [hZspan, ← hLi]
          exact hXL i hx
        obtain ⟨y, hy, hyx, hyn⟩ := exists_lift_norm_le hZfin hZL hZli hZN hx'
        rw [hZspan] at hyx hyn
        exact ⟨y, fun _ => ⟨hy, hyx, hyn⟩⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose lift hlift using hlift
    have hTfin : (Z ∪ lift '' X i).Finite := hZfin.union ((hXfin i).image _)
    have hTL : Z ∪ lift '' X i ⊆ L 0 := by
      refine Set.union_subset hZL ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (hlift x hx).1
    have hdecomp : ∀ x ∈ X i, (accSpan S i).starProjection (lift x) + x = lift x := by
      intro x hx
      have hdec := starProjection_add_starProjection_orthogonal (K := accSpan S i) (lift x)
      rwa [(hlift x hx).2.1] at hdec
    have hTspan : span ℝ (Z ∪ lift '' X i) = accSpan S (i + 1) := by
      rw [accSpan_succ, span_union, hZspan]
      refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
      · rw [span_le]
        rintro _ ⟨x, hx, rfl⟩
        rw [SetLike.mem_coe, ← hdecomp x hx]
        exact add_mem_sup (starProjection_apply_mem _ _) (by rw [hS i]; exact subset_span hx)
      · rw [hS i, span_le]
        intro x hx
        rw [SetLike.mem_coe, eq_sub_of_add_eq' (hdecomp x hx)]
        exact sub_mem (mem_sup_right (subset_span ⟨x, hx, rfl⟩))
          (mem_sup_left (starProjection_apply_mem _ _))
    obtain ⟨t, htT, htspan, htli⟩ := exists_linearIndependent ℝ (Z ∪ lift '' X i)
    refine ⟨t, hTfin.subset htT, htT.trans hTL, htli, htspan.trans hTspan, ?_⟩
    have hle : accSpan S i ≤ accSpan S (i + 1) := by
      rw [accSpan_succ]
      exact le_sup_left
    intro z hz
    rcases htT hz with hzZ | ⟨x, hx, rfl⟩
    · exact (hZN z hzZ).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD1 (Submodule.finrank_mono hle)) hβ)
    · have hlt : Module.finrank ℝ (accSpan S i) < Module.finrank ℝ (accSpan S (i + 1)) := by
        refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun heq => hX0 i x hx ?_)
        have hxS : x ∈ S i := by
          rw [hS i]
          exact subset_span hx
        have hxV : x ∈ accSpan S i := by
          rw [heq, accSpan_succ]
          exact mem_sup_right hxS
        exact inner_self_eq_zero.1 (inner_right_of_mem_orthogonal hxV (hSV hxS))
      have hdD : (Module.finrank ℝ (accSpan S i) : ℝ) ≤ D := by exact_mod_cast hdV
      have hpow : (1 : ℝ) ≤ ((D : ℝ) + 1) ^ Module.finrank ℝ (accSpan S i) := one_le_pow₀ hD1
      have hN0 : 0 ≤ β * ((D : ℝ) + 1) ^ Module.finrank ℝ (accSpan S i) := by positivity
      calc ‖lift x‖ ≤ ‖x‖ + Module.finrank ℝ (accSpan S i) *
            (β * ((D : ℝ) + 1) ^ Module.finrank ℝ (accSpan S i)) := (hlift x hx).2.2
        _ ≤ β * ((D : ℝ) + 1) ^ Module.finrank ℝ (accSpan S i) +
            D * (β * ((D : ℝ) + 1) ^ Module.finrank ℝ (accSpan S i)) :=
          add_le_add ((hXβ i x hx).trans (le_mul_of_one_le_right hβ hpow))
            (mul_le_mul_of_nonneg_right hdD hN0)
        _ = β * ((D : ℝ) + 1) ^ (Module.finrank ℝ (accSpan S i) + 1) := by ring
        _ ≤ β * ((D : ℝ) + 1) ^ Module.finrank ℝ (accSpan S (i + 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD1 (Nat.succ_le_of_lt hlt)) hβ

/-- **Shortest vectors of a projected lattice are short**: if `K` is generated by a set `s` of
vectors of norm at most `β`, then `λ₁(π_{V⊥} K) ≤ β` whenever `π_{V⊥} K ≠ 0` (some projected
generator is nonzero, and projections do not increase norms). -/
theorem minNorm_projAway_closure_le {s : Set E} {β : ℝ} (hs : ∀ v ∈ s, ‖v‖ ≤ β)
    (V : Submodule ℝ E) (hne : ∃ x ∈ projAway V (AddSubgroup.closure s), x ≠ 0) :
    minNorm (projAway V (AddSubgroup.closure s)) ≤ β := by
  obtain ⟨x, hx, hx0⟩ := hne
  obtain ⟨y, hy, rfl⟩ := mem_projAway.1 hx
  by_contra hlt
  have hlt' := not_le.1 hlt
  have hgen : ∀ v ∈ s, Vᗮ.starProjection v = 0 := by
    intro v hv
    by_contra hv0
    have hmem : Vᗮ.starProjection v ∈ projAway V (AddSubgroup.closure s) :=
      mem_projAway.2 ⟨v, AddSubgroup.subset_closure hv, rfl⟩
    have h₁ := minNorm_le hmem hv0
    have h₂ := (Vᗮ.norm_starProjection_apply_le v).trans (hs v hv)
    linarith
  have hy0 : Vᗮ.starProjection y = 0 := by
    clear hx hx0
    induction hy using AddSubgroup.closure_induction with
    | mem v hv => exact hgen v hv
    | zero => exact map_zero _
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | neg u _ hu => rw [map_neg, hu, neg_zero]
  exact hx0 hy0

end Lifting

end SingleExponentialLIP

/-! ### The Level-F chain of bases and the accumulated shells -/

namespace SingleExponentialLIP.Algorithm

open scoped RealInnerProductSpace Matrix
open Submodule

variable {n : ℕ}

/-- **The bases of the projection chain** computed by `shellChainF` (Algorithm 1.1, lines 4–14):
`B₀ = B` and `B_{i+1} = quotientF H O G B_i`, a basis of `K_{i+1} = π_{V(K_i)⊥} K_i`. -/
def chainBasisF (H : HermiteOracle) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (B : List (Vec n)) : ℕ → List (Vec n)
  | 0 => B
  | i + 1 => quotientF H O G (chainBasisF H O G B i)

/-- **The accumulated shells** `X(K₀) ++ ⋯ ++ X(K_{i-1})` of the projection chain, a spanning list
of `V_i`, the sum of the first `i` shell spans. -/
def accShellsF (H : HermiteOracle) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ)
    (B : List (Vec n)) : ℕ → List (Vec n)
  | 0 => []
  | i + 1 => accShellsF H O G B i ++ shellOf O G (chainBasisF H O G B i)

section Defs

variable (H : HermiteOracle) (O : VoronoiOracle) (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n))

@[simp]
theorem chainBasisF_zero : chainBasisF H O G B 0 = B := rfl

theorem chainBasisF_succ (i : ℕ) :
    chainBasisF H O G B (i + 1) = quotientF H O G (chainBasisF H O G B i) := rfl

@[simp]
theorem accShellsF_zero : accShellsF H O G B 0 = [] := rfl

theorem accShellsF_succ (i : ℕ) :
    accShellsF H O G B (i + 1) = accShellsF H O G B i ++ shellOf O G (chainBasisF H O G B i) :=
  rfl

/-- The chain of the projected basis is the shifted chain. -/
theorem chainBasisF_succ_eq_shift (i : ℕ) :
    chainBasisF H O G B (i + 1) = chainBasisF H O G (quotientF H O G B) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    calc chainBasisF H O G B (i + 1 + 1) = quotientF H O G (chainBasisF H O G B (i + 1)) := rfl
      _ = quotientF H O G (chainBasisF H O G (quotientF H O G B) i) := by rw [ih]
      _ = chainBasisF H O G (quotientF H O G B) (i + 1) := rfl

/-- The chain bases have at most `|B|` vectors. -/
theorem length_chainBasisF_le (i : ℕ) : (chainBasisF H O G B i).length ≤ B.length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    refine le_trans ?_ ih
    rw [chainBasisF_succ, quotientF, projBasis]
    exact (length_spanBasis_le H _).trans (le_of_eq (List.length_map _))

/-- **The entries of `shellChainF`** are computed from the chain bases: the `i`-th entry is
`(X(K_i), λ₁(K_i)²)` for the basis `B_i = chainBasisF H O G B i`. -/
theorem getElem?_shellChainF (fuel : ℕ) (B : List (Vec n)) (i : ℕ)
    (hi : i < (shellChainF H O G fuel B).length) :
    (shellChainF H O G fuel B)[i]? =
      some (shellOf O G (chainBasisF H O G B i), sqMinF O G (chainBasisF H O G B i)) := by
  induction fuel generalizing B i with
  | zero => simp at hi
  | succ fuel ih =>
    rcases eq_or_ne B [] with rfl | hB
    · simp at hi
    · rw [shellChainF_succ_of_ne_nil H O G fuel hB] at hi ⊢
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getElem?_cons_succ, ih (quotientF H O G B) i (by simpa using hi),
          ← chainBasisF_succ_eq_shift]

/-- **The entries of `shellChainF`**, indexed form. -/
theorem getElem_shellChainF (fuel : ℕ) (B : List (Vec n)) (i : ℕ)
    (hi : i < (shellChainF H O G fuel B).length) :
    (shellChainF H O G fuel B)[i] =
      (shellOf O G (chainBasisF H O G B i), sqMinF O G (chainBasisF H O G B i)) := by
  have h := getElem?_shellChainF H O G fuel B i hi
  rw [List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

/-- **The accumulated shells are the first `i` shells listed by `shellChainF`.** -/
theorem flatMap_take_shellChainF (fuel : ℕ) (B : List (Vec n)) {i : ℕ}
    (hi : i ≤ (shellChainF H O G fuel B).length) :
    ((shellChainF H O G fuel B).take i).flatMap Prod.fst = accShellsF H O G B i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hlt : i < (shellChainF H O G fuel B).length := hi
    rw [List.take_add_one, List.flatMap_append, ih hlt.le, getElem?_shellChainF H O G fuel B i hlt,
      accShellsF_succ]
    simp

/-- The accumulated shells at level `i` are the shells of the levels `j < i`. -/
theorem mem_accShellsF {i : ℕ} {x : Vec n} :
    x ∈ accShellsF H O G B i ↔ ∃ j < i, x ∈ shellOf O G (chainBasisF H O G B j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [accShellsF_succ, List.mem_append, ih]
    constructor
    · rintro (⟨j, hj, hx⟩ | hx)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hx⟩
      · exact ⟨i, Nat.lt_succ_self i, hx⟩
    · rintro ⟨j, hj, hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Or.inl ⟨j, hj, hx⟩
      · exact Or.inr hx

end Defs

section Realized

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q : Submodule ℚ E} {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ}

/-- The chain bases are linearly independent. -/
theorem linearIndependent_chainBasisF (H : HermiteOracle) (O : VoronoiOracle) {B : List (Vec n)}
    (hB : LinearIndependent ℚ B.get) : ∀ i, LinearIndependent ℚ (chainBasisF H O G B i).get
  | 0 => hB
  | _ + 1 => linearIndependent_quotientF H O G _

/-- One step of the realized chain: `latticeOf b B_{i+1} = π_{S_i⊥} (latticeOf b B_i)` for the
realized shell span `S_i` of `B_i`. -/
theorem latticeOf_chainBasisF_succ (H : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (B : List (Vec n)) (i : ℕ) :
    latticeOf b (chainBasisF H O G B (i + 1)) =
      projAway (span ℝ (realize b '' {x | x ∈ shellOf O G (chainBasisF H O G B i)}))
        (latticeOf b (chainBasisF H O G B i)) :=
  latticeOf_projBasis H hQ hb hbQ _ _

/-- The realized shell span lies in the span of the lattice. -/
theorem span_shellOf_le_latticeSpan (O : VoronoiOracle) (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) :
    span ℝ (realize b '' {x | x ∈ shellOf O G B}) ≤ latticeSpan (latticeOf b B) := by
  rw [image_realize_shellOf O hb hbli hB (locallyFinite_latticeOf hQ hbQ B)]
  exact shellSpan_le _ _

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- The accumulated shells span the accumulated realized shell spans. -/
theorem span_realize_accShellsF (b : Fin n → E) (H : HermiteOracle) (O : VoronoiOracle)
    (G : Matrix (Fin n) (Fin n) ℚ) (B : List (Vec n)) (i : ℕ) :
    span ℝ (realize b '' {x | x ∈ accShellsF H O G B i}) =
      accSpan (fun j => span ℝ (realize b '' {x | x ∈ shellOf O G (chainBasisF H O G B j)})) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [accSpan_succ, ← ih, accShellsF_succ]
    have hset : {x | x ∈ accShellsF H O G B i ++ shellOf O G (chainBasisF H O G B i)} =
        {x | x ∈ accShellsF H O G B i} ∪ {x | x ∈ shellOf O G (chainBasisF H O G B i)} :=
      Set.ext fun x => List.mem_append
    rw [hset, Set.image_union, span_union]

/-- **The lattices of the Level-F chain** (proof of Lemma 20): `latticeOf b B_i = π_{V_i⊥}
(latticeOf b B)`, where `V_i` is spanned by the accumulated shells. -/
theorem latticeOf_chainBasisF (H : HermiteOracle) (O : VoronoiOracle) (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) (i : ℕ) :
    latticeOf b (chainBasisF H O G B i) =
      projAway (span ℝ (realize b '' {x | x ∈ accShellsF H O G B i})) (latticeOf b B) := by
  rw [span_realize_accShellsF]
  exact projChain_eq_projAway (L := fun i => latticeOf b (chainBasisF H O G B i))
    (latticeOf_chainBasisF_succ H O hQ hb hbQ B)
    (fun i => span_shellOf_le_latticeSpan O hQ hb hbQ hbli (linearIndependent_chainBasisF H O hB i))
    i

/-- **The realized shell spans of the Level-F chain are pairwise orthogonal.** -/
theorem isOrtho_span_shellOf_chainBasisF (H : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get)
    {j i : ℕ} (h : j < i) :
    span ℝ (realize b '' {x | x ∈ shellOf O G (chainBasisF H O G B j)}) ⟂
      span ℝ (realize b '' {x | x ∈ shellOf O G (chainBasisF H O G B i)}) :=
  projChain_isOrtho (L := fun i => latticeOf b (chainBasisF H O G B i))
    (latticeOf_chainBasisF_succ H O hQ hb hbQ B)
    (fun i => span_shellOf_le_latticeSpan O hQ hb hbQ hbli (linearIndependent_chainBasisF H O hB i))
    h

/-- **The chain bases are recomputed from the original basis** (Lemma 20's recomputation): with a
Hermite normal form oracle `N`, the basis computed at level `i + 1` of the chain (by `shellChainF`,
through `quotientF`) is `projBasis` of the original basis `B` away from the accumulated shells,
that is, the canonical basis of the integer span of the projections of the original basis. -/
theorem chainBasisF_succ_eq_projBasis (N : HNFOracle) (O : VoronoiOracle) (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) (i : ℕ) :
    chainBasisF N.toHermiteOracle O G B (i + 1) =
      projBasis N.toHermiteOracle G B (accShellsF N.toHermiteOracle O G B (i + 1)) := by
  have h₂ := latticeOf_projBasis N.toHermiteOracle hQ hb hbQ B
    (accShellsF N.toHermiteOracle O G B (i + 1))
  rw [projBasis, latticeOf_spanBasis] at h₂
  have h : projAway
      (span ℝ (realize b '' {x | x ∈ shellOf O G (chainBasisF N.toHermiteOracle O G B i)}))
      (latticeOf b (chainBasisF N.toHermiteOracle O G B i)) =
      latticeOf b (B.map (projAwayF G (accShellsF N.toHermiteOracle O G B (i + 1)))) := by
    rw [← latticeOf_chainBasisF_succ N.toHermiteOracle O hQ hb hbQ B i,
      latticeOf_chainBasisF N.toHermiteOracle O hQ hb hbQ hbli hB (i + 1), h₂]
  exact projBasis_eq_spanBasis_of_latticeOf_eq N hQ hb hbQ hbli h

/-- **The chain bases are recomputed from the original basis**, `spanBasis` form: the basis at level
`i + 1` is the canonical basis of the integer span of the projections `π_{V_{i+1}⊥} B[j]` of the
original basis vectors. -/
theorem chainBasisF_succ_eq_spanBasis (N : HNFOracle) (O : VoronoiOracle) (hQ : IsRationalForm Q)
    (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b)
    {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) (i : ℕ) :
    chainBasisF N.toHermiteOracle O G B (i + 1) =
      spanBasis N.toHermiteOracle
        (B.map (projAwayF G (accShellsF N.toHermiteOracle O G B (i + 1)))) :=
  chainBasisF_succ_eq_projBasis N O hQ hb hbQ hbli hB i

/-- The exact projection `projAwayF G W x` depends only on the span of `W`. -/
theorem projAwayF_eq_of_span_eq (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbQ : ∀ i, b i ∈ Q) (hbli : LinearIndependent ℝ b) {W W' : List (Vec n)}
    (h : span ℝ (realize b '' {y | y ∈ W}) = span ℝ (realize b '' {y | y ∈ W'})) (x : Vec n) :
    projAwayF G W x = projAwayF G W' x :=
  realize_injective hbli (by rw [realize_projAwayF hQ hb hbQ, realize_projAwayF hQ hb hbQ, h])

end Realized

end SingleExponentialLIP.Algorithm

/-! ### Heights along the chain -/

namespace SingleExponentialLIP

open scoped RealInnerProductSpace Matrix
open Algorithm Submodule

/-- The height bound `n² (3 H + 1) + 2` of the Gram entries of the input (`ht_form_le`). -/
def chainGramHt (n H : ℕ) : ℕ := n * n * (3 * H + 1) + 2

/-- The height bound for the integer combinations of the input basis used to span the accumulated
spans and to lift the shells: `D (D² + D g + D³ g + e + 2 + H + 1) + 2 + H`, with `g` the Gram
bound and `e = 2 g + 2 D (D + 1)` (the squared norms are at most `2^e`). -/
def chainGenHt (n D H : ℕ) : ℕ :=
  D * (D * D + D * chainGramHt n H + D * (D * D * chainGramHt n H) +
    (2 * chainGramHt n H + 2 * (D * (D + 1))) + 2 + H + 1) + 2 + H

/-- The height bound of Lemma 20 for the recomputed projections (from `ht_projAwayF_le` with at
most `D` spanning vectors of height at most `chainGenHt n D H`). -/
def chainProjHt (n D H : ℕ) : ℕ :=
  chainGenHt n D H + D * ((D + 1) * (D + (D + 2) * (n * n * (3 * chainGenHt n D H + 1) + 2) + 3) +
    chainGenHt n D H + 4) + 3

section Projections

variable {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ}

/-- **Projection heights through a short spanning list**: if `Y` has at most `D` vectors and all
entries of `G`, `Y` and `x` have height at most `h`, the entries of `projAwayF G Y x` have height
at most `h + D ((D + 1) (D + (D + 2) F + 3) + h + 4) + 3`, `F = n² (3 h + 1) + 2`. -/
theorem ht_projAwayF_le_of_length_le {Y : List (Vec n)} {D h : ℕ} (hY : Y.length ≤ D)
    (hG : ∀ i j, ht (G i j) ≤ h) (hYH : ∀ y ∈ Y, ∀ k, ht (y k) ≤ h) {x : Vec n}
    (hx : ∀ k, ht (x k) ≤ h) (k : Fin n) :
    ht (projAwayF G Y x k) ≤
      h + D * ((D + 1) * (D + (D + 2) * (n * n * (3 * h + 1) + 2) + 3) + h + 4) + 3 := by
  have hF : ∀ v ∈ Y, ∀ u ∈ Y, ht (form G v u) ≤ n * n * (3 * h + 1) + 2 :=
    fun v hv u hu => ht_form_le hG (hYH v hv) (hYH u hu)
  have hFx : ∀ v ∈ Y, ht (form G v x) ≤ n * n * (3 * h + 1) + 2 :=
    fun v hv => ht_form_le hG (hYH v hv) hx
  refine (ht_projAwayF_le hYH hx hF hFx k).trans ?_
  gcongr

end Projections

section ChainHeights

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q : Submodule ℚ E} {n : ℕ} {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ}

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- `‖realize b x‖ ≤ 2 ^ h` when `xᵀ G x` has height at most `h`. -/
theorem norm_realize_le_two_pow (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) {x : Vec n} {h : ℕ}
    (hx : ht (form G x x) ≤ h) : ‖realize b x‖ ≤ 2 ^ h := by
  have h₁ : ‖realize b x‖ ^ 2 ≤ 2 ^ h := by
    rw [norm_sq_realize hb]
    have h₂ : form G x x ≤ (2 : ℚ) ^ h :=
      (le_abs_self _).trans ((abs_le_two_pow_ht _).trans (pow_le_pow_right₀ (by norm_num) hx))
    exact_mod_cast h₂
  rcases le_or_gt ‖realize b x‖ 1 with h₃ | h₃
  · exact h₃.trans (one_le_pow₀ (by norm_num))
  · nlinarith [norm_nonneg (realize b x)]

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **Coordinates of a short lattice vector** (Theorem 2's Cauchy–Schwarz bound with Cramer's
rule): if the Gram entries of `B` have height at most `g` and `‖Σⱼ cⱼ realize b B[j]‖² ≤ 2^e`, then
`|cᵢ| ≤ 2 ^ (D² + D g + D³ g + e)`, `D = B.length`. -/
theorem natAbs_le_of_norm_realize_combF_sq_le (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ))
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {g : ℕ}
    (hQ : ∀ j k, ht (gramOf G B j k) ≤ g) {c : Fin B.length → ℤ} {e : ℕ}
    (hc : ‖realize b (combF B c)‖ ^ 2 ≤ 2 ^ e) (i : Fin B.length) :
    (c i).natAbs ≤
      2 ^ (B.length * B.length + B.length * g + B.length * (B.length * B.length * g) + e) := by
  have hdet : (gramOf G B).det ≠ 0 := (posDef_gramOf hb hbli hB).det_pos.ne'
  have hinv : ((gramOf G B)⁻¹ i i : ℝ) ≤
      2 ^ (B.length * B.length + B.length * g + B.length * (B.length * B.length * g)) := by
    have h := (le_abs_self _).trans (abs_inv_apply_le_two_pow hdet hQ i i)
    exact_mod_cast h
  have h₁ := sq_le_mul_norm_sq_of_mul_gram_eq_one (map_inv_gramOf_mul_gram_eq_one hb hbli hB)
    (fun j => (c j : ℝ)) i
  simp only [Matrix.map_apply, Rat.coe_castHom] at h₁
  rw [← realize_combF] at h₁
  have h₂ : ((c i : ℤ) : ℝ) ^ 2 ≤
      2 ^ (B.length * B.length + B.length * g + B.length * (B.length * B.length * g) + e) := by
    rw [pow_add]
    exact h₁.trans (mul_le_mul hinv hc (sq_nonneg _) (by positivity))
  have h₃ : (c i) ^ 2 ≤
      2 ^ (B.length * B.length + B.length * g + B.length * (B.length * B.length * g) + e) := by
    exact_mod_cast h₂
  have h₄ : ((c i).natAbs : ℤ) ≤ ((c i).natAbs : ℤ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  rw [Int.natAbs_sq] at h₄
  exact_mod_cast h₄.trans h₃

omit [FiniteDimensional ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] in
/-- **Short lattice vectors have integer coordinates of bounded height**: a vector `z` of
`latticeOf b B` with `‖z‖² ≤ 2^e` is `realize b (combF B c)` for integer coordinates `c` such that
the entries of `combF B c` have height at most `D (D² + D g + D³ g + e + 2 + H + 1) + 2`. -/
theorem exists_combF_ht_le (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbli : LinearIndependent ℝ b)
    {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {g : ℕ}
    (hQ : ∀ j k, ht (gramOf G B j k) ≤ g) {H : ℕ} (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) {z : E}
    (hz : z ∈ latticeOf b B) {e : ℕ} (hze : ‖z‖ ^ 2 ≤ 2 ^ e) :
    ∃ c : Fin B.length → ℤ, realize b (combF B c) = z ∧ ∀ k, ht (combF B c k) ≤
      B.length * (B.length * B.length + B.length * g + B.length * (B.length * B.length * g) + e +
        2 + H + 1) + 2 := by
  obtain ⟨c, rfl⟩ := mem_latticeOf_iff.1 hz
  exact ⟨c, rfl, fun k => ht_combF_apply_le hBH
    (fun i => ht_intCast_le_of_natAbs_le
      (natAbs_le_of_norm_realize_combF_sq_le hb hbli hB hQ hze i)) k⟩

/-- `r² ≤ 2^{2a}` from `0 ≤ r ≤ 2^a`. -/
private theorem chainHeights_sq_le_two_pow {r : ℝ} (hr : 0 ≤ r) {a : ℕ} (h : r ≤ 2 ^ a) :
    r ^ 2 ≤ 2 ^ (2 * a) := by
  calc r ^ 2 ≤ (2 ^ a) ^ 2 := pow_le_pow_left₀ hr h 2
    _ = 2 ^ (2 * a) := by rw [← pow_mul, mul_comm]

/-- **The core of Lemma 20's recomputation** (Level F). For every level `i` of the chain there is a
list `Y` of at most `D = |B|` integer combinations of the original basis, with entries of height at
most `chainGenHt n D H`, spanning the same real subspace as the accumulated shells; and every shell
vector at level `i` is the projection `projAwayF G (accShellsF … i)` of an integer combination of
the original basis with entries of height at most `chainGenHt n D H`. -/
theorem exists_spanning_list_accShellsF (HO : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i : ℕ) :
    ∃ Y : List (Vec n),
      span ℝ (realize b '' {y | y ∈ Y}) = span ℝ (realize b '' {y | y ∈ accShellsF HO O G B i}) ∧
      Y.length ≤ B.length ∧ (∀ y ∈ Y, ∀ k, ht (y k) ≤ chainGenHt n B.length H) ∧
      ∀ x ∈ shellOf O G (chainBasisF HO O G B i), ∃ c : Fin B.length → ℤ,
        x = projAwayF G (accShellsF HO O G B i) (combF B c) ∧
          ∀ k, ht (combF B c k) ≤ chainGenHt n B.length H := by
  have hK : ∀ i, LocallyFinite (latticeOf b (chainBasisF HO O G B i)) :=
    fun i => locallyFinite_latticeOf hQ hbQ _
  have hBi : ∀ i, LinearIndependent ℚ (chainBasisF HO O G B i).get :=
    linearIndependent_chainBasisF HO O hB
  have hS : ∀ i, span ℝ (realize b '' {x | x ∈ shellOf O G (chainBasisF HO O G B i)}) =
      span ℝ (shortestShell (latticeOf b (chainBasisF HO O G B i)) (hK i) : Set E) := fun i => by
    rw [image_realize_shellOf O hb hbli (hBi i) (hK i)]
  -- the Gram entries of the input and the norms of the input vectors
  have hQB : ∀ j k, ht (gramOf G B j k) ≤ chainGramHt n H := fun j k => by
    rw [gramOf_apply]
    exact ht_form_le hG (hBH _ (List.getElem_mem _)) (hBH _ (List.getElem_mem _))
  have hgen : ∀ v ∈ realize b '' {x | x ∈ B}, ‖v‖ ≤ (2 : ℝ) ^ chainGramHt n H := by
    rintro _ ⟨x, hx, rfl⟩
    exact norm_realize_le_two_pow hb (ht_form_le hG (hBH x hx) (hBH x hx))
  -- the shell vectors are short
  have hXβ : ∀ i, ∀ x ∈ (shortestShell (latticeOf b (chainBasisF HO O G B i)) (hK i) : Set E),
      ‖x‖ ≤ (2 : ℝ) ^ chainGramHt n H := by
    intro i x hx
    obtain ⟨hxL, hx0, hxn⟩ := mem_shortestShell.1 hx
    rw [hxn]
    rw [latticeOf_chainBasisF HO O hQ hb hbQ hbli hB i] at hxL ⊢
    exact minNorm_projAway_closure_le hgen _ ⟨x, hxL, hx0⟩
  -- the accumulated span is spanned by short lattice vectors
  obtain ⟨Z, hZfin, hZL, hZli, hZspan, hZN⟩ := exists_spanning_set_accSpan
    (L := fun i => latticeOf b (chainBasisF HO O G B i))
    (S := fun i => span ℝ (realize b '' {x | x ∈ shellOf O G (chainBasisF HO O G B i)}))
    (X := fun i => (shortestShell (latticeOf b (chainBasisF HO O G B i)) (hK i) : Set E))
    (latticeOf_chainBasisF_succ HO O hQ hb hbQ B) hS
    (fun i x hx => (mem_shortestShell.1 hx).1) (fun i => Finset.finite_toSet _)
    (fun i x hx => (mem_shortestShell.1 hx).2.1) (by positivity) hXβ
    (le_of_eq (length_eq_finrank hbli hB).symm) i
  rw [← hZspan] at hZN
  -- numerical bounds
  have hdZ : Module.finrank ℝ (span ℝ Z) ≤ B.length := by
    rw [length_eq_finrank hbli hB]
    exact Submodule.finrank_mono (span_mono hZL)
  have hD1 : (1 : ℝ) ≤ (B.length : ℝ) + 1 := by
    have : (0 : ℝ) ≤ B.length := Nat.cast_nonneg _
    linarith
  have hD2 : ((B.length : ℝ) + 1) ^ (B.length + 1) ≤ 2 ^ (B.length * (B.length + 1)) := by
    have h : B.length + 1 ≤ 2 ^ B.length := Nat.lt_two_pow_self
    have h' : (B.length : ℝ) + 1 ≤ 2 ^ B.length := by exact_mod_cast h
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h' _
  have hbig : (2 : ℝ) ^ chainGramHt n H * ((B.length : ℝ) + 1) ^ (B.length + 1) ≤
      2 ^ (chainGramHt n H + B.length * (B.length + 1)) :=
    calc (2 : ℝ) ^ chainGramHt n H * ((B.length : ℝ) + 1) ^ (B.length + 1)
        ≤ 2 ^ chainGramHt n H * 2 ^ (B.length * (B.length + 1)) :=
          mul_le_mul_of_nonneg_left hD2 (by positivity)
      _ = 2 ^ (chainGramHt n H + B.length * (B.length + 1)) := (pow_add _ _ _).symm
  have hZe : ∀ z ∈ Z, ‖z‖ ^ 2 ≤
      2 ^ (2 * chainGramHt n H + 2 * (B.length * (B.length + 1))) := by
    intro z hz
    have h₁ : ‖z‖ ≤ 2 ^ (chainGramHt n H + B.length * (B.length + 1)) := by
      refine (hZN z hz).trans (le_trans ?_ hbig)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD1 (hdZ.trans (Nat.le_succ _)))
        (by positivity)
    have h₂ := chainHeights_sq_le_two_pow (norm_nonneg z) h₁
    rwa [mul_add] at h₂
  -- integer coordinates of the spanning vectors
  have hcoef : ∀ z, ∃ c : Fin B.length → ℤ, z ∈ Z →
      realize b (combF B c) = z ∧ ∀ k, ht (combF B c k) ≤ chainGenHt n B.length H := by
    intro z
    by_cases hz : z ∈ Z
    · obtain ⟨c, hc, hck⟩ := exists_combF_ht_le hb hbli hB hQB hBH (hZL hz) (hZe z hz)
      exact ⟨c, fun _ => ⟨hc, fun k => (hck k).trans (Nat.le_add_right _ _)⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose c hc using hcoef
  have himg : realize b '' {y | y ∈ hZfin.toFinset.toList.map fun z => combF B (c z)} = Z := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [(hc z hz).1]
      exact hz
    · intro hw
      exact ⟨_, ⟨w, hw, rfl⟩, (hc w hw).1⟩
  refine ⟨hZfin.toFinset.toList.map fun z => combF B (c z), ?_, ?_, ?_, ?_⟩
  · rw [himg, hZspan, span_realize_accShellsF]
  · rw [List.length_map, Finset.length_toList, ← Set.ncard_eq_toFinset_card Z hZfin,
      ← finrank_span_set_eq_ncard hZli]
    exact hdZ
  · intro y hy k
    simp only [List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact (hc z hz).2 k
  · intro x hx
    have hxX : realize b x ∈ shortestShell (latticeOf b (chainBasisF HO O G B i)) (hK i) := by
      rw [← Finset.mem_coe, ← image_realize_shellOf O hb hbli (hBi i) (hK i)]
      exact ⟨x, hx, rfl⟩
    have hxβ := hXβ i _ hxX
    have hxL : realize b x ∈ projAway (span ℝ Z) (latticeOf b B) := by
      rw [hZspan, ← span_realize_accShellsF, ← latticeOf_chainBasisF HO O hQ hb hbQ hbli hB i]
      exact (mem_shortestShell.1 hxX).1
    obtain ⟨y, hyL, hyx, hyn⟩ := exists_lift_norm_le hZfin hZL hZli hZN hxL
    have hA : (2 : ℝ) ^ chainGramHt n H * ((B.length : ℝ) + 1) ^ Module.finrank ℝ (span ℝ Z) ≤
        2 ^ chainGramHt n H * ((B.length : ℝ) + 1) ^ B.length :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD1 hdZ) (by positivity)
    have hB1 : (2 : ℝ) ^ chainGramHt n H ≤ 2 ^ chainGramHt n H * ((B.length : ℝ) + 1) ^ B.length :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD1)
    have hdZ' : (Module.finrank ℝ (span ℝ Z) : ℝ) ≤ B.length := by exact_mod_cast hdZ
    have hy₁ : ‖y‖ ≤ 2 ^ (chainGramHt n H + B.length * (B.length + 1)) := by
      calc ‖y‖ ≤ ‖realize b x‖ + Module.finrank ℝ (span ℝ Z) *
            (2 ^ chainGramHt n H * ((B.length : ℝ) + 1) ^ Module.finrank ℝ (span ℝ Z)) := hyn
        _ ≤ 2 ^ chainGramHt n H * ((B.length : ℝ) + 1) ^ B.length +
            B.length * (2 ^ chainGramHt n H * ((B.length : ℝ) + 1) ^ B.length) :=
          add_le_add (hxβ.trans hB1) (mul_le_mul hdZ' hA (by positivity) (by positivity))
        _ = 2 ^ chainGramHt n H * ((B.length : ℝ) + 1) ^ (B.length + 1) := by ring
        _ ≤ _ := hbig
    have hye : ‖y‖ ^ 2 ≤ 2 ^ (2 * chainGramHt n H + 2 * (B.length * (B.length + 1))) := by
      have h₂ := chainHeights_sq_le_two_pow (norm_nonneg y) hy₁
      rwa [mul_add] at h₂
    obtain ⟨cy, hcy, hcyk⟩ := exists_combF_ht_le hb hbli hB hQB hBH hyL hye
    refine ⟨cy, ?_, fun k => (hcyk k).trans (Nat.le_add_right _ _)⟩
    apply realize_injective hbli
    rw [realize_projAwayF hQ hb hbQ, hcy, ← hyx, hZspan, ← span_realize_accShellsF]

/-- `H ≤ chainGenHt n D H`. -/
theorem le_chainGenHt (n D H : ℕ) : H ≤ chainGenHt n D H := Nat.le_add_left _ _

/-- **Lemma 20, recomputed projections** (dimension form, any vector of height at most
`chainGenHt n D H`): for every level `i`, the entries of `projAwayF G (accShellsF … i) x` have
height at most `chainProjHt n D H`, `D = |B|`. -/
theorem ht_projAwayF_accShellsF_le_of_ht_le (HO : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i : ℕ) {x : Vec n}
    (hx : ∀ k, ht (x k) ≤ chainGenHt n B.length H) (k : Fin n) :
    ht (projAwayF G (accShellsF HO O G B i) x k) ≤ chainProjHt n B.length H := by
  obtain ⟨Y, hYspan, hYlen, hYH, -⟩ :=
    exists_spanning_list_accShellsF HO O hQ hb hbQ hbli hB hG hBH i
  rw [projAwayF_eq_of_span_eq hQ hb hbQ hbli hYspan.symm]
  exact ht_projAwayF_le_of_length_le hYlen (fun i j => (hG i j).trans (le_chainGenHt _ _ _)) hYH
    hx k

/-- **Lemma 20, recomputed generators** (dimension form): for every level `i` of the projection
chain, the projection `projAwayF G (accShellsF … i) x` of an original basis vector `x ∈ B` away from
the accumulated shells has entries of height at most `chainProjHt n D H`, `D = |B|`, whatever
`i`. -/
theorem ht_projAwayF_accShellsF_le (HO : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i : ℕ) {x : Vec n}
    (hx : x ∈ B) (k : Fin n) :
    ht (projAwayF G (accShellsF HO O G B i) x k) ≤ chainProjHt n B.length H :=
  ht_projAwayF_accShellsF_le_of_ht_le HO O hQ hb hbQ hbli hB hG hBH i
    (fun k => (hBH x hx k).trans (le_chainGenHt _ _ _)) k

/-- **Lemma 20, shell vectors** (dimension form): for every level `i`, the entries of the shell
vectors `X(K_i)` computed by the chain have height at most `chainProjHt n D H`. -/
theorem ht_mem_shellOf_chainBasisF_le (HO : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i : ℕ) {x : Vec n}
    (hx : x ∈ shellOf O G (chainBasisF HO O G B i)) (k : Fin n) :
    ht (x k) ≤ chainProjHt n B.length H := by
  obtain ⟨Y, hYspan, hYlen, hYH, hsh⟩ :=
    exists_spanning_list_accShellsF HO O hQ hb hbQ hbli hB hG hBH i
  obtain ⟨c, rfl, hc⟩ := hsh x hx
  exact ht_projAwayF_accShellsF_le_of_ht_le HO O hQ hb hbQ hbli hB hG hBH i hc k

/-- **Lemma 20, accumulated shells** (dimension form): the entries of the accumulated shells have
height at most `chainProjHt n D H` at every level. -/
theorem ht_mem_accShellsF_le (HO : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i : ℕ) {x : Vec n}
    (hx : x ∈ accShellsF HO O G B i) (k : Fin n) :
    ht (x k) ≤ chainProjHt n B.length H := by
  obtain ⟨j, -, hxj⟩ := (mem_accShellsF HO O G B).1 hx
  exact ht_mem_shellOf_chainBasisF_le HO O hQ hb hbQ hbli hB hG hBH j hxj k

/-- **Lemma 20, chain bases** (dimension form, with a Hermite normal form oracle): every entry of
every basis `B_i` computed by the chain has height at most `3 (D n)² (chainProjHt n D H + 1)`, by
the recomputation `chainBasisF_succ_eq_spanBasis` and Lemma 1's bound for `spanBasis`. -/
theorem ht_mem_chainBasisF_le (N : HNFOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i : ℕ) {y : Vec n}
    (hy : y ∈ chainBasisF N.toHermiteOracle O G B i) (k : Fin n) :
    ht (y k) ≤ 3 * (B.length * n) ^ 2 * (chainProjHt n B.length H + 1) := by
  cases i with
  | zero =>
    have hD : 1 ≤ B.length := List.length_pos_of_mem hy
    have hn : 1 ≤ n := Fin.pos k
    have hHP : H ≤ chainProjHt n B.length H := by
      have h := le_chainGenHt n B.length H
      unfold chainProjHt
      omega
    have hm : 1 ≤ 3 * (B.length * n) ^ 2 := by
      have h₁ : 1 ≤ B.length * n := Nat.mul_le_mul hD hn
      have h₂ : 1 ≤ (B.length * n) ^ 2 := Nat.one_le_pow _ _ h₁
      omega
    calc ht (y k) ≤ H := hBH y hy k
      _ ≤ chainProjHt n B.length H + 1 := by omega
      _ ≤ 3 * (B.length * n) ^ 2 * (chainProjHt n B.length H + 1) :=
        Nat.le_mul_of_pos_left _ hm
  | succ i =>
    rw [chainBasisF_succ_eq_spanBasis N O hQ hb hbQ hbli hB i] at hy
    refine ht_spanBasis_le_poly N (m := B.length * n) (by rw [List.length_map]) ?_ hy k
    intro x hx j
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    exact ht_projAwayF_accShellsF_le N.toHermiteOracle O hQ hb hbQ hbli hB hG hBH (i + 1) hx' j

/-- A shell vector at any level forces a nonempty basis. -/
theorem one_le_length_of_mem_shellOf_chainBasisF (HO : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {i : ℕ}
    {x : Vec n} (hx : x ∈ shellOf O G (chainBasisF HO O G B i)) : 1 ≤ B.length := by
  have hxX : realize b x ∈
      shortestShell (latticeOf b (chainBasisF HO O G B i)) (locallyFinite_latticeOf hQ hbQ _) := by
    rw [← Finset.mem_coe,
      ← image_realize_shellOf O hb hbli (linearIndependent_chainBasisF HO O hB i)]
    exact ⟨x, hx, rfl⟩
  obtain ⟨hxL, hx0, -⟩ := mem_shortestShell.1 hxX
  have hne : chainBasisF HO O G B i ≠ [] := by
    intro h
    rw [h, latticeOf_nil, AddSubgroup.mem_bot] at hxL
    exact hx0 hxL
  exact (List.length_pos_iff.2 hne).trans_le (length_chainBasisF_le HO O G B i)

end ChainHeights

/-! ### Polynomial forms -/

section Poly

/-- `chainGramHt n H ≤ 3 n² (H + 1)` for `n ≥ 1`. -/
theorem chainGramHt_le {n : ℕ} (hn : 1 ≤ n) (H : ℕ) : chainGramHt n H ≤ 3 * n ^ 2 * (H + 1) := by
  unfold chainGramHt
  have h₁ : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have e₁ : n * n * (3 * H + 1) + 2 = 3 * (n ^ 2 * H) + n ^ 2 + 2 := by ring
  have e₂ : 3 * n ^ 2 * (H + 1) = 3 * (n ^ 2 * H) + 3 * n ^ 2 := by ring
  rw [e₁, e₂]
  omega

/-- `chainGenHt n D H ≤ 22 D⁴ n² (H + 1)` for `n, D ≥ 1`. -/
theorem chainGenHt_le {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (H : ℕ) :
    chainGenHt n D H ≤ 22 * D ^ 4 * n ^ 2 * (H + 1) := by
  have hg := chainGramHt_le hn H
  calc chainGenHt n D H ≤ D * (D * D + D * (3 * n ^ 2 * (H + 1)) +
        D * (D * D * (3 * n ^ 2 * (H + 1))) + (2 * (3 * n ^ 2 * (H + 1)) + 2 * (D * (D + 1))) +
          2 + H + 1) + 2 + H := by
        unfold chainGenHt
        gcongr
    _ ≤ 22 * D ^ 4 * n ^ 2 * (H + 1) := by
        obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        ring_nf
        omega

/-- **Lemma 20's height bound, polynomial form**: `chainProjHt n D H ≤ 500 n⁴ D⁷ (H + 1)` for
`n, D ≥ 1`. -/
theorem chainProjHt_le {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (H : ℕ) :
    chainProjHt n D H ≤ 500 * n ^ 4 * D ^ 7 * (H + 1) := by
  have hY := chainGenHt_le hn hD H
  calc chainProjHt n D H ≤ 22 * D ^ 4 * n ^ 2 * (H + 1) + D * ((D + 1) * (D + (D + 2) *
        (n * n * (3 * (22 * D ^ 4 * n ^ 2 * (H + 1)) + 1) + 2) + 3) +
          22 * D ^ 4 * n ^ 2 * (H + 1) + 4) + 3 := by
        unfold chainProjHt
        gcongr
    _ ≤ 500 * n ^ 4 * D ^ 7 * (H + 1) := by
        obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        ring_nf
        omega

/-- `500 n⁴ D⁷ (H + 1) ≤ 500 (n D)⁷ (H + 1)` for `n ≥ 1`. -/
theorem chain_poly_le_mul_pow {n D : ℕ} (hn : 1 ≤ n) (H : ℕ) :
    500 * n ^ 4 * D ^ 7 * (H + 1) ≤ 500 * (n * D) ^ 7 * (H + 1) :=
  calc 500 * n ^ 4 * D ^ 7 * (H + 1) ≤ 500 * n ^ 7 * D ^ 7 * (H + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by norm_num))))
    _ = 500 * (n * D) ^ 7 * (H + 1) := by ring

end Poly

section PolyBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Module ℚ E] [IsScalarTower ℚ ℝ E] {Q : Submodule ℚ E} {n : ℕ} {b : Fin n → E}
  {G : Matrix (Fin n) (Fin n) ℚ}

/-- **Lemma 20, recomputed generators** (proof of Lemma 20: "Recompute projections of the original
input columns […] Each basis and projected Gram `Qᵢ` has height `D^{O(1)} (H + 1)` independently of
`i`"). Let `G` and the vectors of the independent basis `B` (`D = |B|` vectors of `ℚⁿ`) have entries
of height at most `H`. For **every level `i`** of the projection chain, the projection of every
original basis vector `x ∈ B` away from the accumulated shells has entries of height at most
`500 n⁴ D⁷ (H + 1)`. -/
theorem ht_projAwayF_accShellsF_le_poly (HO : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i : ℕ) {x : Vec n}
    (hx : x ∈ B) (k : Fin n) :
    ht (projAwayF G (accShellsF HO O G B i) x k) ≤ 500 * n ^ 4 * B.length ^ 7 * (H + 1) :=
  (ht_projAwayF_accShellsF_le HO O hQ hb hbQ hbli hB hG hBH i hx k).trans
    (chainProjHt_le (Fin.pos k) (List.length_pos_of_mem hx) H)

/-- **Lemma 20, recomputed generators**, in the form `c (n D)^c (H + 1)`:
`ht ≤ 500 (n D)⁷ (H + 1)` at every level. -/
theorem ht_projAwayF_accShellsF_le_of_mul (HO : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i : ℕ) {x : Vec n}
    (hx : x ∈ B) (k : Fin n) :
    ht (projAwayF G (accShellsF HO O G B i) x k) ≤ 500 * (n * B.length) ^ 7 * (H + 1) :=
  (ht_projAwayF_accShellsF_le_poly HO O hQ hb hbQ hbli hB hG hBH i hx k).trans
    (chain_poly_le_mul_pow (Fin.pos k) H)

/-- **Lemma 20, shell vectors**: at every level `i`, the shell vectors computed by the chain have
entries of height at most `500 n⁴ D⁷ (H + 1)`. -/
theorem ht_mem_shellOf_chainBasisF_le_poly (HO : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i : ℕ) {x : Vec n}
    (hx : x ∈ shellOf O G (chainBasisF HO O G B i)) (k : Fin n) :
    ht (x k) ≤ 500 * n ^ 4 * B.length ^ 7 * (H + 1) :=
  (ht_mem_shellOf_chainBasisF_le HO O hQ hb hbQ hbli hB hG hBH i hx k).trans
    (chainProjHt_le (Fin.pos k)
      (one_le_length_of_mem_shellOf_chainBasisF HO O hQ hb hbQ hbli hB hx) H)

/-- **Lemma 20, accumulated shells**: at every level `i`, the accumulated shells have entries of
height at most `500 n⁴ D⁷ (H + 1)`. -/
theorem ht_mem_accShellsF_le_poly (HO : HermiteOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i : ℕ) {x : Vec n}
    (hx : x ∈ accShellsF HO O G B i) (k : Fin n) :
    ht (x k) ≤ 500 * n ^ 4 * B.length ^ 7 * (H + 1) := by
  obtain ⟨j, -, hxj⟩ := (mem_accShellsF HO O G B).1 hx
  exact ht_mem_shellOf_chainBasisF_le_poly HO O hQ hb hbQ hbli hB hG hBH j hxj k

/-- **Lemma 20, chain bases** (with a Hermite normal form oracle): at every level `i`, every entry
of the basis `B_i` computed by the chain has height at most `1503 n⁶ D⁹ (H + 1)`. -/
theorem ht_mem_chainBasisF_le_poly (N : HNFOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i : ℕ) {y : Vec n}
    (hy : y ∈ chainBasisF N.toHermiteOracle O G B i) (k : Fin n) :
    ht (y k) ≤ 1503 * n ^ 6 * B.length ^ 9 * (H + 1) := by
  have hD : 1 ≤ B.length :=
    (List.length_pos_of_mem hy).trans_le (length_chainBasisF_le N.toHermiteOracle O G B i)
  have hn : 1 ≤ n := Fin.pos k
  have h₁ := chainProjHt_le hn hD H
  have h₂ : 1 ≤ n ^ 4 * B.length ^ 7 * (H + 1) := by
    have a := Nat.one_le_pow 4 n hn
    have c := Nat.one_le_pow 7 B.length hD
    calc 1 = 1 * 1 * 1 := by norm_num
      _ ≤ n ^ 4 * B.length ^ 7 * (H + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul a c) (Nat.le_add_left 1 H)
  refine (ht_mem_chainBasisF_le N O hQ hb hbQ hbli hB hG hBH i hy k).trans ?_
  calc 3 * (B.length * n) ^ 2 * (chainProjHt n B.length H + 1)
      ≤ 3 * (B.length * n) ^ 2 *
          (500 * n ^ 4 * B.length ^ 7 * (H + 1) + n ^ 4 * B.length ^ 7 * (H + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 1503 * n ^ 6 * B.length ^ 9 * (H + 1) := by ring

/-- **Lemma 20, Gram matrices of the chain** (with a Hermite normal form oracle; proof of Lemma 20:
"each basis and projected Gram `Qᵢ` has height `D^{O(1)} (H + 1)` independently of `i`"): at every
level `i`, the Gram matrix of the basis `B_i` computed by the chain has entries of height at most
`4512 n⁸ D⁹ (H + 1)`. -/
theorem ht_gramOf_chainBasisF_le_poly (N : HNFOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i : ℕ)
    (j k : Fin (chainBasisF N.toHermiteOracle O G B i).length) :
    ht (gramOf G (chainBasisF N.toHermiteOracle O G B i) j k) ≤
      4512 * n ^ 8 * B.length ^ 9 * (H + 1) := by
  have hD : 1 ≤ B.length :=
    (Nat.zero_lt_of_lt j.isLt).trans_le (length_chainBasisF_le N.toHermiteOracle O G B i)
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (funext fun l => Fin.elim0 l)
        ((linearIndependent_chainBasisF N.toHermiteOracle O hB i).ne_zero j)
    · exact h
  have hHh : H ≤ 1503 * n ^ 6 * B.length ^ 9 * (H + 1) :=
    calc H ≤ 1 * 1 * 1 * (H + 1) := by omega
      _ ≤ 1503 * n ^ 6 * B.length ^ 9 * (H + 1) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.one_le_pow _ _ hn))
          (Nat.one_le_pow _ _ hD))
  rw [gramOf_apply]
  refine (ht_form_le (H := 1503 * n ^ 6 * B.length ^ 9 * (H + 1)) (fun a c => (hG a c).trans hHh)
    (ht_mem_chainBasisF_le_poly N O hQ hb hbQ hbli hB hG hBH i (List.getElem_mem _))
    (ht_mem_chainBasisF_le_poly N O hQ hb hbQ hbli hB hG hBH i (List.getElem_mem _))).trans ?_
  have hT : 1 ≤ n ^ 8 * B.length ^ 9 * (H + 1) :=
    calc 1 = 1 * 1 * 1 := by norm_num
      _ ≤ n ^ 8 * B.length ^ 9 * (H + 1) := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.one_le_pow _ _ hn) (Nat.one_le_pow _ _ hD)) (Nat.le_add_left 1 H)
  have hnn : n * n ≤ n ^ 8 * B.length ^ 9 * (H + 1) :=
    calc n * n = n ^ 2 * 1 * 1 := by ring
      _ ≤ n ^ 8 * B.length ^ 9 * (H + 1) := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_right hn (by norm_num)) (Nat.one_le_pow _ _ hD))
        (Nat.le_add_left 1 H)
  have e₁ : n * n * (3 * (1503 * n ^ 6 * B.length ^ 9 * (H + 1)) + 1) + 2 =
      4509 * (n ^ 8 * B.length ^ 9 * (H + 1)) + n * n + 2 := by ring
  have e₂ : 4512 * n ^ 8 * B.length ^ 9 * (H + 1) = 4512 * (n ^ 8 * B.length ^ 9 * (H + 1)) := by
    ring
  rw [e₁, e₂]
  omega

/-- **Lemma 20, chain bases**, in the form `c (n D)^c (H + 1)`: `ht ≤ 1503 (n D)⁹ (H + 1)`. -/
theorem ht_mem_chainBasisF_le_of_mul (N : HNFOracle) (O : VoronoiOracle)
    (hQ : IsRationalForm Q) (hb : ∀ i j, ⟪b i, b j⟫ = (G i j : ℝ)) (hbQ : ∀ i, b i ∈ Q)
    (hbli : LinearIndependent ℝ b) {B : List (Vec n)} (hB : LinearIndependent ℚ B.get) {H : ℕ}
    (hG : ∀ i j, ht (G i j) ≤ H) (hBH : ∀ x ∈ B, ∀ j, ht (x j) ≤ H) (i : ℕ) {y : Vec n}
    (hy : y ∈ chainBasisF N.toHermiteOracle O G B i) (k : Fin n) :
    ht (y k) ≤ 1503 * (n * B.length) ^ 9 * (H + 1) := by
  refine (ht_mem_chainBasisF_le_poly N O hQ hb hbQ hbli hB hG hBH i hy k).trans ?_
  calc 1503 * n ^ 6 * B.length ^ 9 * (H + 1) ≤ 1503 * n ^ 9 * B.length ^ 9 * (H + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fin.pos k) (by norm_num))))
    _ = 1503 * (n * B.length) ^ 9 * (H + 1) := by ring

end PolyBounds

end SingleExponentialLIP
